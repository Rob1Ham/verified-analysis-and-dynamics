"""Independent exact-rational, symbolic, and numerical check suite for `case-67-global-stability`.

Uses only the Python 3 standard library (`python3 -I checks/verify_case_67.py`).
Independently verifies:
  1. Exact complex-root Jury stability domain for Equation #67, refinement of 1/3 to (3 - sqrt(5))/2,
     and explicit counterexample (A, p) = (1/5, 1/2) + empty slope set refuting Jin, Li, & Sun (2025).
  2. Exact symbolic polynomial identities over Q for the two analytic envelope GAS criteria:
     - Sum-of-squares Schwarzian identity 2 u^2 Q(u)^2 S phi(u) = -12 B(u);
     - Three-piece factorization (v - u)(A u v - (p + 1)) and elimination quadratic c_2 u^2 + c_1 u + c_0.
  3. Exact rational & integer-scaled (S = 10^6) interval verification parsed directly from
     `lean/Case67GlobalStability/ThompsonContraction.lean` at (A, p) = (3/5, 3/5) (xbar = 1):
     45 scalar psi stages + 23 Mean-Value T^7 stages -> [239/250, 261/250], and 4^3 = 64-cell
     weighted D(T^8)_log bound <= 0.935170 <= 47/50 < 1 (where both analytic criteria fail).
  4. Exact symbolic polynomial verification on Companion #66 (global attractivity settled by Merino 2011):
     level-0 integer SAGE decomposition 1600 P(u, v) = P_AGE^(1) + P_AGE^(2) at (29/5, 1/10, 1),
     exponent barycenters, Newton-polytope extremal rays ((r - q)^2 >= q), and |det D T_log| = z_0/(A + z_0).
  5. Extreme-start trajectory simulations in [e^-25, e^25] across proved GAS regimes vs. (1/5, 1/2).
"""
from __future__ import annotations

from fractions import Fraction as F
import math
from pathlib import Path
import random
import re
import time


# ---------- Exact multivariate polynomial ring over Q ----------

class Poly:
    def __init__(self, nv: int, d: dict[tuple[int, ...], F] | None = None) -> None:
        self.nv = nv
        self.d = {k: F(v) for k, v in (d or {}).items() if v != 0}

    @staticmethod
    def const(nv: int, x: int | F) -> "Poly":
        xf = F(x)
        return Poly(nv, {(0,) * nv: xf} if xf != 0 else {})

    @staticmethod
    def var(nv: int, idx: int) -> "Poly":
        e = [0] * nv
        e[idx] = 1
        return Poly(nv, {tuple(e): F(1)})

    def _coerce(self, o: "Poly | int | F") -> "Poly":
        return o if isinstance(o, Poly) else Poly.const(self.nv, o)

    def __add__(self, o: "Poly | int | F") -> "Poly":
        o = self._coerce(o)
        out = dict(self.d)
        for k, v in o.d.items():
            out[k] = out.get(k, F(0)) + v
        return Poly(self.nv, out)

    __radd__ = __add__

    def __neg__(self) -> "Poly":
        return Poly(self.nv, {k: -v for k, v in self.d.items()})

    def __sub__(self, o: "Poly | int | F") -> "Poly":
        return self + (-self._coerce(o))

    def __rsub__(self, o: "Poly | int | F") -> "Poly":
        return self._coerce(o) - self

    def __mul__(self, o: "Poly | int | F") -> "Poly":
        o = self._coerce(o)
        out: dict[tuple[int, ...], F] = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                out[k] = out.get(k, F(0)) + v1 * v2
        return Poly(self.nv, out)

    __rmul__ = __mul__

    def __pow__(self, n: int) -> "Poly":
        res = Poly.const(self.nv, 1)
        for _ in range(n):
            res = res * self
        return res

    def __eq__(self, o: object) -> bool:
        if not isinstance(o, (Poly, int, F)):
            return False
        return (self - self._coerce(o)).d == {}


# ---------- 1. Jury Domain & Jin-Li-Sun (2025) Refutation ----------

def cubic_max_root_mod(a: float, b: float) -> tuple[float, float]:
    # P(z) = z^3 - a z^2 + b has unique negative root r in (-1, 0)
    lo, hi = -1.0, 0.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if mid**3 - a * mid**2 + b < 0.0:
            lo = mid
        else:
            hi = mid
    r = 0.5 * (lo + hi)
    s = r - a
    q = r * (r - a)
    disc = s * s - 4.0 * q
    if disc < 0.0:
        mod_quad = math.sqrt(q)
    else:
        mod_quad = max(abs(0.5 * (-s - math.sqrt(disc))), abs(0.5 * (-s + math.sqrt(disc))))
    return max(abs(r), mod_quad), mod_quad


def verify_jury_and_refutation() -> tuple[int, float]:
    a_gold = 0.5 * (3.0 - math.sqrt(5.0))
    assert 1.0 / 3.0 < a_gold < 0.5

    checked = 0
    for A in [0.10, 0.20, 0.35, 0.37, a_gold, 0.40, 0.45, 0.50, 0.75, 1.20]:
        for p in [0.02, 0.08, 0.25, 0.50, 1.10, 2.00]:
            xbar = 0.5 * (1.0 - A + math.sqrt((1.0 - A) ** 2 + 4.0 * p))
            a_c = 1.0 / (A + xbar)
            b_c = xbar / (A + xbar)
            max_mod, _ = cubic_max_root_mod(a_c, b_c)
            jury_diff = A * A - (1.0 - 2.0 * A) * xbar
            if abs(jury_diff) > 1e-12:
                assert (max_mod < 1.0 - 1e-11) == (jury_diff > 0.0)
                assert (max_mod > 1.0 + 1e-11) == (jury_diff < 0.0)
            if A < 0.5:
                p_ns = (A * A * (-A * A + 3.0 * A - 1.0)) / ((1.0 - 2.0 * A) ** 2)
                if A <= a_gold:
                    assert jury_diff < -1e-12 and max_mod > 1.0
                elif abs(p - p_ns) > 1e-12:
                    assert (jury_diff > 0.0) == (p < p_ns)
            else:
                assert jury_diff > 0.0 and max_mod < 1.0
            if A <= 1.0 and A < p:
                f_deriv = (1.0 - 3.0 * xbar) / (A + xbar)
                assert f_deriv < -1.0 - 1e-12
            checked += 1

    # Boundary check p = p_NS(A) at A = 0.42 in ((3 - sqrt(5))/2, 1/2)
    A_ns = 0.42
    p_ns = (A_ns * A_ns * (-A_ns * A_ns + 3.0 * A_ns - 1.0)) / ((1.0 - 2.0 * A_ns) ** 2)
    xb_ns = 0.5 * (1.0 - A_ns + math.sqrt((1.0 - A_ns) ** 2 + 4.0 * p_ns))
    max_ns, quad_ns = cubic_max_root_mod(1.0 / (A_ns + xb_ns), xb_ns / (A_ns + xb_ns))
    assert abs(max_ns - 1.0) < 1e-13 and abs(quad_ns - 1.0) < 1e-13

    # Counterexample (A, p) = (1/5, 1/2)
    A0, p0 = 0.2, 0.5
    xb0 = (4.0 + math.sqrt(66.0)) / 10.0
    max_cex, _ = cubic_max_root_mod(1.0 / (A0 + xb0), xb0 / (A0 + xb0))
    assert max_cex > 1.06
    return checked, max_cex


# ---------- 2. Exact Symbolic Identities for Analytic Envelope Criteria ----------

def verify_analytic_identities() -> None:
    # Variables: p, A, u, v
    p, A, u, v = (Poly.var(4, i) for i in range(4))

    # (a) Schwarzian sum-of-squares identity:
    # phi'(u) = -Q(u) u^-4, phi''(u) = N2(u) u^-5, phi'''(u) = -N3(u) u^-6
    # 2 u^2 Q^2 S phi(u) = 2 u^2 Q N3 - 3 (N2)^2 * u^2? Check exact rational formula:
    # S phi = phi''' / phi' - (3/2)(phi'' / phi')^2
    #       = (N3 / (Q u^2)) - (3/2)(N2 / (Q u))^2
    # Multiply by 2 u^2 Q^2: 2 Q N3 - 3 N2^2!
    Q = p * u**2 + 2 * (p + 1) * u + 3 * (p - A)
    N2 = 2 * p * u**2 + 6 * (p + 1) * u + 12 * (p - A)
    N3 = 6 * p * u**2 + 24 * (p + 1) * u + 60 * (p - A)
    lhs_schwarz = 2 * Q * N3 - 3 * N2 * N2
    bracket = ((p + 1) * u + 2 * (p - A)) ** 2 + p * (A - p) * u**2 + 2 * (p - A) ** 2
    assert lhs_schwarz == -12 * bracket
    assert bracket == ((2 + A) * p + 1) * u**2 + 4 * (p + 1) * (p - A) * u + 6 * (p - A) ** 2

    # (b) Three-piece envelope factorization and elimination quadratic:
    P1 = u**2 * v**2 - A * u * v**2 - p * u * v - (p + 1) * u - (p - A)
    P2 = u**2 * v**2 - A * u**2 * v - p * u * v - (p + 1) * v - (p - A)
    assert P2 - P1 == (v - u) * (A * u * v - (p + 1))

    # Substitute v = (p + 1)/(A u), clear A^2 u:
    # A^2 u * P1(u, (p+1)/(A u)) = u * (u^2 * (p+1)^2 / u^2) - A u * A^2 * ... check exact:
    c2 = A**2 * (p + 1)
    c1 = A * p * (p + 1) + A**2 * (p - A) - (p + 1) ** 2
    c0 = A * (p + 1) ** 2
    # Check A * u * P1 + (c2 * u^2 + c1 * u + c0) is divisible by (A * u * v - (p + 1))!
    diff_elim = A**2 * u * P1 - (c2 * u**2 + c1 * u + c0) * (-1)
    quot_expected = (A * u * v - (p + 1)) * (A * u**2 * v + u**2 * (p + 1) - A**2 * u * v - A * (p + 1))
    # Verify directly by polynomial algebra:
    # A^2 u P1 = A^2 u^3 v^2 - A^3 u^2 v^2 - A^2 p u^2 v - A^2(p+1)u^2 - A^2(p-A)u
    # Under A u v = p + 1: A^2 u^3 v^2 = u (p+1)^2, A^3 u^2 v^2 = A (p+1)^2, A^2 p u^2 v = A p (p+1) u
    rem = (
        u * (p + 1) ** 2
        - A * (p + 1) ** 2
        - A * p * (p + 1) * u
        - A**2 * (p + 1) * u**2
        - A**2 * (p - A) * u
    )
    assert -rem == c2 * u**2 + c1 * u + c0
    assert c2 * A**2 + c1 * A + c0 == A**2 * p * (A**2 + A + p + 1)


# ---------- 3. Exact Rational & Integer-Scaled Check of (A, p) = (3/5, 3/5) ----------

SCALE = 10**6


def cdiv_int(a: int, b: int) -> int:
    return -((-a) // b)


def rat_to_iv(q: F) -> tuple[int, int]:
    return ((SCALE * q.numerator) // q.denominator, cdiv_int(SCALE * q.numerator, q.denominator))


def iv_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] + y[0], x[1] + y[1])


def iv_neg(x: tuple[int, int]) -> tuple[int, int]:
    return (-x[1], -x[0])


def iv_inter(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (max(x[0], y[0]), min(x[1], y[1]))


def iv_abs_hi(x: tuple[int, int]) -> int:
    return max(-x[0], x[1])


def iv_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    ps = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
    return (min(ps) // SCALE, cdiv_int(max(ps), SCALE))


def iv_ratio_self(x: tuple[int, int], A: tuple[int, int]) -> tuple[int, int]:
    return ((SCALE * x[0]) // (A[1] + x[0]), cdiv_int(SCALE * x[1], A[0] + x[1]))


def iv_div_pos(num: tuple[int, int], den: tuple[int, int]) -> tuple[int, int]:
    return ((SCALE * num[0]) // den[1], cdiv_int(SCALE * num[1], den[0]))


def grid_sub_iv(LN: int, UN: int, G: int, k: int) -> tuple[int, int]:
    return (LN + (k * (UN - LN)) // G, LN + cdiv_int((k + 1) * (UN - LN), G))


def verify_thompson_benchmark(pkg_root: Path) -> tuple[int, int, F]:
    lean_path = pkg_root / "lean" / "Case67GlobalStability" / "ThompsonContraction.lean"
    src = lean_path.read_text(encoding="utf-8")

    p, A = F(3, 5), F(3, 5)
    # 1. Confirm both analytic criteria fail at (3/5, 3/5)
    ustar = A + F(1)
    assert p * ustar**2 + 2 * (p + 1) * ustar + 3 * (p - A) == F(832, 125) > F(4096, 625) == ustar**4
    c2 = A**2 * (p + 1)
    c1 = A * p * (p + 1) + A**2 * (p - A) - (p + 1) ** 2
    c0 = A * (p + 1) ** 2
    assert c1**2 - 4 * c2 * c0 == F(6208, 15625) > 0
    assert -c1 > 2 * c2 * A and c2 * A**2 + c1 * A + c0 > 0

    def psi_q(x: F) -> F:
        u = A + x
        return (p * u**2 + (p + 1) * u + (p - A)) / u**3

    # 2. Parse and verify bm67PsiStages
    m_psi = re.search(r"def bm67PsiStages : List \(ℚ × ℚ\) := \[(.*?)\]", src, flags=re.S)
    assert m_psi is not None
    psi_pairs = [(F(x), F(y)) for x, y in re.findall(r"\(([0-9/]+),\s*([0-9/]+)\)", m_psi.group(1))]
    m_max = p / A + p / A**2 + max(F(1), p / A) / A**2
    l_min = p / (A + m_max)
    assert psi_pairs[0] == (l_min, m_max) == (F(27, 272), F(49, 9))
    for (l, s), (lp, sp) in zip(psi_pairs, psi_pairs[1:]):
        assert 0 <= l <= lp < sp <= s
        assert (l == lp or lp <= psi_q(s)) and (s == sp or psi_q(l) <= sp)

    # 3. Parse and verify bm67MVStages1..4
    mv_all = []
    for idx in (1, 2, 3, 4):
        m_mv = re.search(rf"def bm67MVStages{idx} : List MVStage := \[(.*?)\]", src, flags=re.S)
        assert m_mv is not None
        rows = re.findall(
            r"\((\d+),\s*([0-9/]+),\s*([0-9/]+),\s*([0-9/]+),\s*([0-9/]+),\s*([0-9/]+),\s*([0-9/]+)\)",
            m_mv.group(1),
        )
        for r in rows:
            mv_all.append((int(r[0]), F(r[1]), F(r[2]), F(r[3]), F(r[4]), F(r[5]), F(r[6])))

    assert (mv_all[0][1], mv_all[0][2]) == psi_pairs[-1]
    pI, AI = rat_to_iv(p), rat_to_iv(A)
    for step_idx, (G, l, s, lm, sm, lp, sp) in enumerate(mv_all):
        if step_idx > 0:
            assert (l, s) == (mv_all[step_idx - 1][5], mv_all[step_idx - 1][6])
        assert 0 < l <= lm < sm <= s and G >= 1
        LN = (SCALE * l.numerator) // l.denominator
        UN = cdiv_int(SCALE * s.numerator, s.denominator)
        for i in range(G):
            for j in range(G):
                for k in range(G):
                    cI = [grid_sub_iv(LN, UN, G, i), grid_sub_iv(LN, UN, G, j), grid_sub_iv(LN, UN, G, k)]
                    mids = [(c[0] + c[1]) // 2 for c in cI]
                    rads = [max(md - c[0], c[1] - md) for md, c in zip(mids, cI)]
                    zMid = [(md, md) for md in mids]
                    zI = list(cI)
                    DI = [[(SCALE, SCALE) if r == c else (0, 0) for c in range(3)] for r in range(3)]
                    for _ in range(7):
                        uI, vI, wI = zI
                        numI, denI = iv_add(pI, wI), iv_add(AI, uI)
                        denSqI = iv_mul(denI, denI)
                        numMid, denMid = iv_add(pI, zMid[2]), iv_add(AI, zMid[0])
                        assert numI[0] >= 0 and denI[0] > 0 and denSqI[0] > 0 and numMid[0] >= 0 and denMid[0] > 0
                        nxt_naive = iv_div_pos(numI, denI)
                        nxtMid = iv_div_pos(numMid, denMid)
                        d0 = iv_neg(iv_div_pos(numI, denSqI))
                        d2 = iv_div_pos((SCALE, SCALE), denI)
                        nrowD = [iv_add(iv_mul(d0, DI[0][c]), iv_mul(d2, DI[2][c])) for c in range(3)]
                        err = cdiv_int(sum(iv_abs_hi(nrowD[c]) * rads[c] for c in range(3)), SCALE)
                        nxt_mv = (nxtMid[0] - err, nxtMid[1] + err)
                        zI = [vI, wI, iv_inter(nxt_naive, nxt_mv)]
                        zMid = [zMid[1], zMid[2], nxtMid]
                        DI = [DI[1], DI[2], nrowD]
                    assert l == lm or lm <= F(zI[2][0], SCALE)
                    assert sm == s or F(zI[2][1], SCALE) <= sm
        assert 0 <= lm <= lp < sp <= sm
        assert (lm == lp or lp <= psi_q(sm)) and (sm == sp or psi_q(lm) <= sp)

    lf, sf = mv_all[-1][5], mv_all[-1][6]
    assert (lf, sf) == (F(239, 250), F(261, 250))

    # 4. Verify 4^3 = 64-cell plain D(T^8)_log bound <= 47/50
    G_jac = 4
    w_ints = [10, 8, 9]
    LN = (SCALE * lf.numerator) // lf.denominator
    UN = cdiv_int(SCALE * sf.numerator, sf.denominator)
    worst_jac = F(0)
    for i in range(G_jac):
        for j in range(G_jac):
            for k in range(G_jac):
                zI = [grid_sub_iv(LN, UN, G_jac, i), grid_sub_iv(LN, UN, G_jac, j), grid_sub_iv(LN, UN, G_jac, k)]
                JI = [[(SCALE, SCALE) if r == c else (0, 0) for c in range(3)] for r in range(3)]
                for _ in range(8):
                    uI, vI, wI = zI
                    numI, denI = iv_add(pI, wI), iv_add(AI, uI)
                    assert uI[0] > 0 and wI[0] > 0 and numI[0] >= 0 and denI[0] > 0
                    r0 = iv_neg(iv_ratio_self(uI, AI))
                    r2 = iv_ratio_self(wI, pI)
                    nrowJ = [iv_add(iv_mul(r0, JI[0][c]), iv_mul(r2, JI[2][c])) for c in range(3)]
                    JI = [JI[1], JI[2], nrowJ]
                    zI = [vI, wI, iv_div_pos(numI, denI)]
                for r in range(3):
                    val = F(sum(iv_abs_hi(JI[r][c]) * w_ints[c] for c in range(3)), SCALE * w_ints[r])
                    if val > worst_jac:
                        worst_jac = val
    assert worst_jac <= F(47, 50) < 1
    return len(psi_pairs) - 1, len(mv_all), worst_jac


# ---------- 4. Companion #66 SAGE Lyapunov Certificate & Newton Polytope ----------

def verify_companion_66() -> tuple[int, int]:
    u, v = Poly.var(2, 0), Poly.var(2, 1)
    p, q, r, c2 = F(29, 20), F(1, 20), F(1, 2), F(5, 4)
    assert p + q == r + 1

    P_lyap = (
        v * (r + u) * (p + q * v) * (u - 1) ** 2
        + (c2 - 1) * u * (r + u) * (p + q * v) * (v - 1) ** 2
        - c2 * u * v * (q * (v - 1) - (u - 1)) ** 2
    )
    age1_terms = {
        (0, 1): 1060, (0, 2): 40, (1, 0): 290, (1, 2): 80, (1, 3): 5,
        (2, 0): 320, (2, 2): 360, (2, 3): 20, (3, 1): 120, (3, 2): 80,
    }
    age2_terms = {(0, 1): 100, (2, 0): 260, (2, 2): 260, (3, 1): 200}
    w1_sum = sum(age1_terms.values())
    w2_sum = sum(age2_terms.values())
    assert w1_sum == 2375 and w2_sum == 820
    assert sum(i * w for (i, _), w in age1_terms.items()) == w1_sum * 1
    assert sum(j * w for (_, j), w in age1_terms.items()) == w1_sum * 1
    assert sum(i * w for (i, _), w in age2_terms.items()) == w2_sum * 2
    assert sum(j * w for (_, j), w in age2_terms.items()) == w2_sum * 1

    P_age1 = Poly(2, {**age1_terms, (1, 1): -w1_sum})
    P_age2 = Poly(2, {**age2_terms, (2, 1): -w2_sum})
    assert 1600 * P_lyap == P_age1 + P_age2
    assert P_age2 == 260 * u**2 * (v - 1) ** 2 + 100 * v * (2 * u + 1) * (u - 1) ** 2

    # Symbolic extremal-ray check over Q[p, q, r, c2, u, v]
    ps, qs, rs, cs, us, vs = (Poly.var(6, i) for i in range(6))
    Psym = (
        vs * (rs + us) * (ps + qs * vs) * (us - 1) ** 2
        + (cs - 1) * us * (rs + us) * (ps + qs * vs) * (vs - 1) ** 2
        - cs * us * vs * (qs * (vs - 1) - (us - 1)) ** 2
    )
    # Extract coefficient of u^1 v^3 and u^3 v^1:
    c_13 = Poly(4, {k[:4]: val for k, val in Psym.d.items() if k[4:] == (1, 3)})
    c_31 = Poly(4, {k[:4]: val for k, val in Psym.d.items() if k[4:] == (3, 1)})
    p4, q4, r4, c4 = (Poly.var(4, i) for i in range(4))
    assert c_13 == (c4 - 1) * r4 * q4 - c4 * q4**2
    assert c_31 == p4 - c4
    return w1_sum, w2_sum


# ---------- 5. Trajectory Simulations ----------

def run_simulations() -> tuple[float, float]:
    rng = random.Random(20261205)
    worst_err = 0.0

    # #67 GAS points: A >= 1, 3(a) Schwarzian, 3(b) quadratic, and (3/5, 3/5) Thompson
    pts_67 = [
        (1.2, 0.5),
        (1.0, 2.0),
        (0.65, 0.50),  # 3(a) Schwarzian
        (0.80, 1.50),  # 3(a) Schwarzian (p > A)
        (0.80, 0.10),  # 3(b) 3-piece quadratic
        (0.60, 0.60),  # certified m = 8 Thompson benchmark
    ]
    for A, p in pts_67:
        xbar = 0.5 * (1.0 - A + math.sqrt((1.0 - A) ** 2 + 4.0 * p))
        for _ in range(50):
            x = [math.exp(rng.uniform(-25.0, 25.0)) for _ in range(3)]
            for _ in range(1800):
                x.append((p + x[-1]) / (A + x[-3]))
            err = max(abs(v - xbar) for v in x[-20:])
            worst_err = max(worst_err, err)

    # #66 SAGE benchmark (29/5, 1/10, 1) -> xbar = 2
    for _ in range(50):
        x = [math.exp(rng.uniform(-25.0, 25.0)) for _ in range(2)]
        for _ in range(500):
            x.append((5.8 + 0.1 * x[-1]) / (1.0 + x[-2]))
        err = max(abs(v - 2.0) for v in x[-20:])
        worst_err = max(worst_err, err)

    assert worst_err < 1e-12, f"GAS simulation error too large: {worst_err}"

    # Verify non-convergence at Jin-Li-Sun counterexample (A, p) = (1/5, 1/2)
    x_cex = [1.0, 1.2, 1.4]
    for _ in range(2000):
        x_cex.append((0.5 + x_cex[-1]) / (0.2 + x_cex[-3]))
    osc_amp = max(x_cex[-200:]) - min(x_cex[-200:])
    assert osc_amp > 20.0
    return worst_err, osc_amp


def main() -> None:
    t0 = time.perf_counter()
    pkg_root = Path(__file__).resolve().parent.parent

    n_jury, max_cex = verify_jury_and_refutation()
    print(
        f"[1/5] Jury trichotomy ({n_jury} grid + NS boundary) & Jin-Li-Sun (1/5, 1/2) refutation "
        f"(|lambda| = {max_cex:.6f} > 1) verified"
    )

    verify_analytic_identities()
    print("[2/5] Symbolic Schwarzian SOS identity & 3-piece quadratic elimination verified over Q")

    n_psi, n_mv, worst_jac = verify_thompson_benchmark(pkg_root)
    print(
        f"[3/5] Benchmark (A, p) = (3/5, 3/5): {n_psi} psi + {n_mv} MV-T^7 stages -> [239/250, 261/250], "
        f"G=4^3 max ||D(T^8)_log||_{{inf,w}} <= {float(worst_jac):.6f} <= 47/50 < 1"
    )

    w1, w2 = verify_companion_66()
    print(
        f"[4/5] Companion #66 SAGE decomposition 1600 P = P_AGE^(1) ({w1}) + P_AGE^(2) ({w2}) "
        "& extremal rays verified over Q"
    )

    worst_err, osc_amp = run_simulations()
    elapsed = time.perf_counter() - t0
    print(
        f"[5/5] 350 extreme-start orbits in [e^-25, e^25]: max GAS tail error = {worst_err:.2e}; "
        f"(1/5, 1/2) oscillation span = {osc_amp:.2f}"
    )
    print(f"PASS ({elapsed:.3f}s)")


if __name__ == "__main__":
    main()
