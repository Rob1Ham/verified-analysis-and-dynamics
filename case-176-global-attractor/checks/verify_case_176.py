"""Independent exact-rational and numerical verification script for `case-176-global-attractor`.

Uses only the Python 3 standard library (`python3 -I checks/verify_case_176.py`).
Independently verifies:
  1. All 4 Handelman polynomial certificates (55 + 43 + 42 + 55 = 195 terms) parsed directly
     from `lean/Case176GlobalAttractor/HardCase.lean`, checking exact polynomial equality
     with G(l, beta, p, q) over Q and positivity of every rational coefficient.
  2. Exact polynomial identities for Lemma U, Lemma S, and Lemma H, together with exact
     rational minima of all 60 quadratics across the 15 stages on C = 2, 0 < beta <= 2.
  3. Exact rational verification of the 3-step Bernstein-(2, 2) box-tightening chains
     (9, 7, 14, and 44 stages) and the 4^3 = 64-cell weighted D(T^6)_log contraction
     bounds (< 1) at all four benchmarks:
       (alpha, beta, C) = (2, 6/5, 1), (1, 3/2, 1), (5, 3/2, 1), and (2, 2, 2).
  4. Trajectory simulations from extreme positive initial conditions in [e^-30, e^30]^3.
"""
from __future__ import annotations

from fractions import Fraction as F
import math
from pathlib import Path
import random
import re
import time


# ---------- 1. Exact multivariate polynomial ring over Q ----------

class Poly:
    def __init__(self, nv: int, d: dict[tuple[int, ...], F] | None = None) -> None:
        self.nv = nv
        self.d = {k: F(v) for k, v in (d or {}).items() if v != 0}

    @staticmethod
    def const(nv: int, x: int | F) -> "Poly":
        x_f = F(x)
        return Poly(nv, {(0,) * nv: x_f} if x_f != 0 else {})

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


def verify_hardcase_lean(pkg_root: Path) -> tuple[int, list[int]]:
    lean_path = pkg_root / "lean" / "Case176GlobalAttractor" / "HardCase.lean"
    text = lean_path.read_text(encoding="utf-8")

    # Variables: l, beta, p, q
    l, beta, p, q = (Poly.var(4, i) for i in range(4))
    u = l + p
    v = 1 + q
    K = F(11, 10)
    tau = 2 + beta * (v - 1) - 2 * u
    sigma = 2 - beta + beta * u - 2 * l * v
    G_target = (
        (2 + v) * (2 * v + u) * (2 * u + l)
        + 2 * beta * (1 - v) * (2 * u + l)
        + beta * beta * tau
        - K * l * ((2 * v + u) * (2 * (2 - beta + beta * v + l) + v * (2 * u + l)))
    )

    blocks = re.findall(
        r"theorem hardG_nonneg_(\d+).*?have key : hardG l β p q =\n(.*?)\s*:= by",
        text,
        flags=re.S,
    )
    assert len(blocks) == 4, f"Expected 4 certificate theorems, found {len(blocks)}"

    piece_bounds = {
        "1": (F(0), F(1, 2), F(0), F(1)),
        "2": (F(0), F(1, 2), F(1), F(3, 2)),
        "3": (F(0), F(1, 4), F(3, 2), F(2)),
        "4": (F(1, 4), F(2, 5), F(3, 2), F(2)),
    }

    counts: list[int] = []
    for idx, body in blocks:
        l_lo, l_hi, b_lo, b_hi = piece_bounds[idx]
        allowed_factors = {
            "l": l,
            "β": beta,
            "p": p,
            "q": q,
            "1": Poly.const(4, 1),
            f"((1/2:ℝ) - l)": F(1, 2) - l,
            f"((1/4:ℝ) - l)": F(1, 4) - l,
            f"((2/5:ℝ) - l)": F(2, 5) - l,
            f"(l - (1/4:ℝ))": l - F(1, 4),
            f"((1:ℝ) - β)": F(1) - beta,
            f"(β - (1:ℝ))": beta - F(1),
            f"((3/2:ℝ) - β)": F(3, 2) - beta,
            f"(β - (3/2:ℝ))": beta - F(3, 2),
            f"((2:ℝ) - β)": F(2) - beta,
            "(2 - β + β * (l + p) - 2 * l * (1 + q))": sigma,
            "(2 + β * q - 2 * (l + p))": tau,
        }
        # Restrict allowed domain factors to those nonnegative on piece `idx`
        valid_keys = {"p", "q", "1",
                      "(2 - β + β * (l + p) - 2 * l * (1 + q))",
                      "(2 + β * q - 2 * (l + p))"}
        if l_lo == 0:
            valid_keys.add("l")
        if l_lo == F(1, 4):
            valid_keys.add("(l - (1/4:ℝ))")
            valid_keys.add("l")
        if l_hi == F(1, 2):
            valid_keys.add("((1/2:ℝ) - l)")
        if l_hi == F(1, 4):
            valid_keys.add("((1/4:ℝ) - l)")
        if l_hi == F(2, 5):
            valid_keys.add("((2/5:ℝ) - l)")
        if b_lo >= 0:
            valid_keys.add("β")
        if b_lo == F(1):
            valid_keys.add("(β - (1:ℝ))")
        if b_lo == F(3, 2):
            valid_keys.add("(β - (3/2:ℝ))")
        if b_hi == F(1):
            valid_keys.add("((1:ℝ) - β)")
        if b_hi == F(3, 2):
            valid_keys.add("((3/2:ℝ) - β)")
        if b_hi == F(2):
            valid_keys.add("((2:ℝ) - β)")

        raw_lines = [ln.strip().rstrip("+").strip() for ln in body.strip().splitlines() if ln.strip()]
        total = Poly.const(4, 0)
        for ln in raw_lines:
            m_const = re.fullmatch(r"\(([0-9/]+):ℝ\)", ln)
            m_scaled = re.fullmatch(r"\(([0-9/]+):ℝ\)\s*\*\s*\((.*)\)", ln)
            if m_const is not None:
                coef = F(m_const.group(1))
                assert coef > 0, f"Non-positive coefficient {coef}"
                total = total + Poly.const(4, coef)
                continue
            elif m_scaled is not None:
                coef = F(m_scaled.group(1))
                prod_str = m_scaled.group(2)
            elif ln.startswith("(") and ln.endswith(")"):
                coef = F(1)
                prod_str = ln[1:-1]
            else:
                raise AssertionError(f"Unparsed certificate line: {ln}")
            assert coef > 0, f"Non-positive coefficient {coef}"
            # Split top-level ` * ` respecting parentheses
            factors: list[str] = []
            depth = 0
            cur: list[str] = []
            i = 0
            while i < len(prod_str):
                ch = prod_str[i]
                if ch == "(":
                    depth += 1
                    cur.append(ch)
                elif ch == ")":
                    depth -= 1
                    cur.append(ch)
                elif depth == 0 and prod_str[i:i + 3] == " * ":
                    factors.append("".join(cur).strip())
                    cur = []
                    i += 3
                    continue
                else:
                    cur.append(ch)
                i += 1
            factors.append("".join(cur).strip())

            term_poly = Poly.const(4, coef)
            for fk in factors:
                assert fk in valid_keys, f"Invalid factor {fk!r} in piece {idx}"
                term_poly = term_poly * allowed_factors[fk]
            total = total + term_poly

        assert total == G_target, f"Polynomial mismatch in piece {idx}"
        counts.append(len(raw_lines))

    return sum(counts), counts


# ---------- 2. Exact check of C = 2 algebraic identities & 15 stages ----------

def quad_min_on_interval(cfun, lo: F, hi: F) -> F:
    y0, y1, y2 = cfun(F(0)), cfun(F(1)), cfun(F(2))
    a2 = (y2 - 2 * y1 + y0) / 2
    a1 = y1 - y0 - a2
    a0 = y0
    cands = [lo, hi]
    if a2 != 0:
        vtx = -a1 / (2 * a2)
        if lo <= vtx <= hi:
            cands.append(vtx)
    return min(a2 * t * t + a1 * t + a0 for t in cands)


def verify_c2_segment() -> F:
    # Verify algebraic identities for Lemma U, Lemma S, and Lemma H
    l, b, p, q, r, u, v, w = (Poly.var(8, i) for i in range(8))
    N2 = lambda U, V, W: (2 + V) * (2 * V + U) + 2 * b * (1 - V) + b * b * (W - 1)
    assert N2(u, v, w) == (2 - b + v) * (2 * v + u) + b * (2 - b + b * w + u)

    cc = b * (2 - b)
    U_, V_, W_ = l + p, l + q, l + r
    lhs_U = (9 * l * l + (1 - l) * (6 * l + cc)) * (2 * W_ + V_) * (2 * V_ + U_) - 9 * l * l * N2(U_, V_, W_)
    rhs_U = (
        (1 - l) * (cc + 6 * l) * p * q
        + 2 * ((1 - l) * cc + 3 * l * l + 6 * l) * p * r
        + 3 * b * l * (2 - b) * (1 - l) * p
        + 2 * (1 - l) * (cc + 6 * l) * q * q
        + 4 * ((1 - l) * cc + 3 * l * l + 6 * l) * q * r
        + 9 * l * (cc + b * b * l + 2 * l * (1 - l)) * q
        + 3 * l * (6 * l * l + 6 * l * (2 - b) + b * (l + 2) * (2 - b)) * r
    )
    assert lhs_U == rhs_U

    stages_15 = [
        (F(2, 5), F(121, 50), F(41, 100)),
        (F(41, 100), F(47, 20), F(43, 100)),
        (F(43, 100), F(223, 100), F(9, 20)),
        (F(9, 20), F(53, 25), F(47, 100)),
        (F(47, 100), F(101, 50), F(1, 2)),
        (F(1, 2), F(189, 100), F(27, 50)),
        (F(27, 50), F(7, 4), F(29, 50)),
        (F(29, 50), F(163, 100), F(31, 50)),
        (F(31, 50), F(38, 25), F(67, 100)),
        (F(67, 100), F(71, 50), F(18, 25)),
        (F(18, 25), F(33, 25), F(77, 100)),
        (F(77, 100), F(5, 4), F(81, 100)),
        (F(81, 100), F(119, 100), F(17, 20)),
        (F(17, 20), F(23, 20), F(22, 25)),
        (F(22, 25), F(111, 100), F(91, 100)),
    ]
    worst_min = F(10**6)
    prev = F(2, 5)
    for lo, s, lp in stages_15:
        assert lo == prev and F(0) < lo <= F(1) < s
        phi_lo = 1 + (1 - lo) * (6 * lo + 1) / (9 * lo * lo)
        assert s >= phi_lo
        c1 = lambda t: (s - 1) * ((2 + t) * (2 * t + lo) - lp * (2 * s + t) * (2 * t + lo)) - (t - 1) ** 2
        c2 = lambda t: (s - 1) * ((2 + t) * (2 * t + s) - lp * (2 * s + t) * (2 * t + s)) - (t - 1) ** 2
        c3 = lambda t: (2 + t) * (2 * t + lo) - lp * (2 * lo + t) * (2 * t + lo) - 4 * (t - lo)
        c4 = lambda t: (2 + t) * (2 * t + s) - lp * (2 * lo + t) * (2 * t + s) - 4 * (t - lo)
        for cf in (c1, c2, c3, c4):
            mval = quad_min_on_interval(cf, lo, s)
            assert mval > 0
            if mval < worst_min:
                worst_min = mval
        prev = lp
    assert prev == F(91, 100)
    phi_final = 1 + (1 - F(91, 100)) * (6 * F(91, 100) + 1) / (9 * F(91, 100) ** 2)
    assert phi_final <= F(27, 25) <= F(2)
    return worst_min


# ---------- 3. Exact Bernstein-(2, 2) & Weighted D(T^6)_log Verification ----------

def bernstein_matrix_coeffs(Cmat: list[list[F]], l: F, s: F) -> list[F]:
    M = [[F(1), l, l * l], [F(2), l + s, 2 * l * s], [F(1), s, s * s]]
    MC = [[sum(M[i][k] * Cmat[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    B = [[sum(MC[i][k] * M[j][k] for k in range(3)) for j in range(3)] for i in range(3)]
    return [B[i][j] for i in range(3) for j in range(3)]


def g3_poly_coeffs(a: F, b: F, C: F, t0: F, m: F, upper: bool) -> list[list[F]]:
    N = [[F(0) for _ in range(3)] for _ in range(3)]
    L = [[a * b, a * C, C], [a + b, F(1), F(0)], [F(0), F(0), F(0)]]
    for i in range(2):
        for j in range(3):
            N[i][j] += L[i][j] * t0
            N[i + 1][j] += L[i][j] * C
    N[0][0] += b * b * (a + t0)
    N[0][1] += b * b * b
    D = [[F(0) for _ in range(3)] for _ in range(3)]
    R00, R01, R11 = C * (a + t0), C * b + t0, C
    D[1][0] += R00
    D[1][1] += R01
    D[2][1] += R11
    D[0][1] += C * R00
    D[0][2] += C * R01
    D[1][2] += C * R11
    if upper:
        return [[m * D[i][j] - N[i][j] for j in range(3)] for i in range(3)]
    return [[N[i][j] - m * D[i][j] for j in range(3)] for i in range(3)]


S_SCALE = 10**6


def cdiv_int(p: int, q: int) -> int:
    return -((-p) // q)


def verify_benchmark(
    a: F, b: F, C: F, stages: list[tuple[F, F]], G: int, w_ints: list[int], kappa_cap: F
) -> tuple[F, F]:
    # 1. Verify initial variant absorbing box [L0, U0]
    dmin = min(C / 2, b / (C * C), F(1))
    u0 = 1 + (a + b) / dmin + (a * b) / (dmin * dmin) + (b * b) / (C * dmin)
    l0 = min((b * b) / (C * (C + 1) * u0), F(1))
    assert stages[0][0] <= l0 and u0 <= stages[0][1]

    # 2. Verify every Bernstein-(2, 2) stage transition in exact Q
    for (lo, hi), (lo_n, hi_n) in zip(stages, stages[1:]):
        assert 0 < lo <= lo_n < hi_n <= hi
        if lo < lo_n:
            assert min(bernstein_matrix_coeffs(g3_poly_coeffs(a, b, C, lo, lo_n, False), lo, hi)) >= 0
            assert min(bernstein_matrix_coeffs(g3_poly_coeffs(a, b, C, hi, lo_n, False), lo, hi)) >= 0
        if hi_n < hi:
            assert min(bernstein_matrix_coeffs(g3_poly_coeffs(a, b, C, lo_n, hi_n, True), lo_n, hi)) >= 0
            assert min(bernstein_matrix_coeffs(g3_poly_coeffs(a, b, C, hi, hi_n, True), lo_n, hi)) >= 0

    lf, uf = stages[-1]

    # 3. Verify integer-scaled (10^6) outward interval bound on D(T^6)_log over G^3 subboxes
    def rat_iv(q: F) -> tuple[int, int]:
        return ((S_SCALE * q.numerator) // q.denominator, cdiv_int(S_SCALE * q.numerator, q.denominator))

    def iv_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return (x[0] + y[0], x[1] + y[1])

    def iv_sub(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return (x[0] - y[1], x[1] - y[0])

    def iv_neg(x: tuple[int, int]) -> tuple[int, int]:
        return (-x[1], -x[0])

    def iv_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        ps = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
        return (min(ps) // S_SCALE, cdiv_int(max(ps), S_SCALE))

    def iv_ratio_self(x: tuple[int, int], A: tuple[int, int]) -> tuple[int, int]:
        return ((S_SCALE * x[0]) // (A[1] + x[0]), cdiv_int(S_SCALE * x[1], A[0] + x[1]))

    def iv_frac_lin(A: tuple[int, int], B: tuple[int, int], u: tuple[int, int]) -> tuple[int, int]:
        lo1 = (S_SCALE * (A[0] + u[0])) // (B[1] + u[0])
        lo2 = (S_SCALE * (A[0] + u[1])) // (B[1] + u[1])
        hi1 = cdiv_int(S_SCALE * (A[1] + u[0]), B[0] + u[0])
        hi2 = cdiv_int(S_SCALE * (A[1] + u[1]), B[0] + u[1])
        return (min(lo1, lo2), max(hi1, hi2))

    aI, bI, CI = rat_iv(a), rat_iv(b), rat_iv(C)
    LN = (S_SCALE * lf.numerator) // lf.denominator
    UN = cdiv_int(S_SCALE * uf.numerator, uf.denominator)
    pts_lo = [LN + (i * (UN - LN)) // G for i in range(G)]
    pts_hi = [LN + cdiv_int((i + 1) * (UN - LN), G) for i in range(G)]

    worst_int = F(0)
    for i in range(G):
        for j in range(G):
            for k in range(G):
                z = [(pts_lo[i], pts_hi[i]), (pts_lo[j], pts_hi[j]), (pts_lo[k], pts_hi[k])]
                J = [[(S_SCALE if r == c else 0, S_SCALE if r == c else 0) for c in range(3)] for r in range(3)]
                for _ in range(6):
                    u, v, w = z[-3], z[-2], z[-1]
                    bw = iv_mul(bI, w)
                    Cv = iv_mul(CI, v)
                    abw = iv_add(aI, bw)
                    au = iv_add(aI, u)
                    assert u[0] > 0 and abw[0] >= 0 and Cv[0] >= 0 and bw[0] >= 0 and au[0] >= 0
                    r0 = iv_sub(iv_ratio_self(u, abw), iv_ratio_self(u, Cv))
                    r1 = iv_neg(iv_ratio_self(Cv, u))
                    r2 = iv_ratio_self(bw, au)
                    nrow = [
                        iv_add(iv_add(iv_mul(r0, J[0][c]), iv_mul(r1, J[1][c])), iv_mul(r2, J[2][c]))
                        for c in range(3)
                    ]
                    J = [J[1], J[2], nrow]
                    z.append(iv_frac_lin(abw, Cv, u))
                for r in range(3):
                    num = sum(max(-J[r][c][0], J[r][c][1]) * w_ints[c] for c in range(3))
                    val = F(num, S_SCALE * w_ints[r])
                    if val > worst_int:
                        worst_int = val

    assert worst_int <= kappa_cap < 1
    return lf, worst_int


def parse_stage_lists_from_lean(pkg_root: Path) -> dict[str, list[tuple[F, F]]]:
    lean_path = pkg_root / "lean" / "Case176GlobalAttractor" / "LogBoxContraction.lean"
    text = lean_path.read_text(encoding="utf-8")
    out: dict[str, list[tuple[F, F]]] = {}
    for name in ("bm1Stages", "bm2Stages", "bm3Stages", "bm4Stages"):
        m = re.search(rf"def {name} : List \(ℚ × ℚ\) := \[(.*?)\]", text, flags=re.S)
        assert m is not None, f"Missing {name}"
        pairs = re.findall(r"\(([0-9/]+),\s*([0-9/]+)\)", m.group(1))
        out[name] = [(F(x), F(y)) for x, y in pairs]
    return out


# ---------- 4. Trajectory simulations from extreme initial data ----------

def run_simulations() -> float:
    rng = random.Random(20261203)
    worst_err = 0.0
    cases = [
        (2.0 - beta, beta, 2.0, 1.0)
        for beta in (1e-4, 0.05, 0.25, 0.75, 1.0, 1.5, 1.99, 2.0)
    ] + [
        (2.0, 1.2, 1.0, (11.0 + math.sqrt(521.0)) / 20.0),
        (1.0, 1.5, 1.0, (5.0 + math.sqrt(57.0)) / 8.0),
        (5.0, 1.5, 1.0, (5.0 + math.sqrt(185.0)) / 8.0),
        (2.0, 2.0, 2.0, (3.0 + math.sqrt(33.0)) / 6.0),
    ]
    for a, b, C, xbar in cases:
        for _ in range(100):
            y = [math.exp(rng.uniform(-30.0, 30.0)) for _ in range(3)]
            for _ in range(450):
                y.append((a + b * y[-1] + y[-3]) / (C * y[-2] + y[-3]))
            err = max(abs(v - xbar) for v in y[-20:])
            if err > worst_err:
                worst_err = err
    assert worst_err < 1e-13, f"Simulation deviation too large: {worst_err}"
    return worst_err


def main() -> None:
    t0 = time.perf_counter()
    pkg_root = Path(__file__).resolve().parent.parent

    total_terms, piece_counts = verify_hardcase_lean(pkg_root)
    print(f"[1/4] HardCase Handelman certificates: {total_terms} terms {piece_counts}, exact over Q")

    worst_c2 = verify_c2_segment()
    print(f"[2/4] Segment C=2 (0 < beta <= 2): Lemmas U/S/H + 60 quadratics verified (min margin = {float(worst_c2):.6f})")

    st_lists = parse_stage_lists_from_lean(pkg_root)
    benchmarks = [
        ("(2, 6/5, 1)", F(2), F(6, 5), F(1), st_lists["bm1Stages"], 4, [10, 9, 9], F(29, 50)),
        ("(1, 3/2, 1)", F(1), F(3, 2), F(1), st_lists["bm2Stages"], 4, [10, 9, 9], F(17, 25)),
        ("(5, 3/2, 1)", F(5), F(3, 2), F(1), st_lists["bm3Stages"], 4, [10, 10, 10], F(19, 25)),
        ("(2, 2, 2)", F(2), F(2), F(2), st_lists["bm4Stages"], 4, [10, 11, 12], F(41, 50)),
    ]
    for label, a, b, C, st, G, w, cap in benchmarks:
        _, worst_k = verify_benchmark(a, b, C, st, G, w, cap)
        print(
            f"[3/4] Benchmark {label}: {len(st)-1:2d} Bernstein stages -> [{st[-1][0]}, {st[-1][1]}], "
            f"G={G}^3 max ||D(T^6)_log||_{{inf,w}} <= {float(worst_k):.6f} <= {cap} < 1"
        )

    worst_sim = run_simulations()
    elapsed = time.perf_counter() - t0
    print(f"[4/4] 1,200 extreme-start simulations in [e^-30, e^30]^3: max tail error = {worst_sim:.2e}")
    print(f"PASS ({elapsed:.3f}s)")


if __name__ == "__main__":
    main()
