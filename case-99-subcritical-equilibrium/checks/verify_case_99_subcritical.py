"""Independent exact-rational and numerical verification script for `case-99-subcritical-equilibrium`.

Uses only the Python 3 standard library (`python3 -I checks/verify_case_99_subcritical.py`).
Independently verifies:
  1. Exact polynomial identity for the cleared-denominator Jury criterion N_{J4}(g, b) over Q[g, b],
     the 0-homogeneity & simplex row-norm identities, the exact b < 1 spurious M-m saddle [g, 1/b],
     and the 5 explicit rational witness points inside the open algebraic GAS domain m_exact(g, b) > g.
  2. Exact integer-scaled (S = 10^6) outward interval verification of:
       - Saddle boundary (g, b) = (1/4, 1/2) (m_exact = 1/4 = g, ybar = 5/6):
         G = 4 T^6 tightening [249/1000, 101/50] -> [3/5, 1] and G = 4 weighted D(T^6)_log <= 1/5 < 1;
       - Strictly below m_exact = g at (g, b) = (2/5, 3/4) (m_exact = 64/225 < 2/5, ybar = 4/5):
         3-stage G = 5 T^6 tightening [7/25, 16/5] -> [71/100, 89/100] and G = 5 weighted D(T^6)_log <= 1/5 < 1;
       - Super-threshold (g, b) = (1/2, 5/2) (b = 5/2 > 1 + sqrt(2), Conjecture 5.99.2 regime (5.99.3), ybar = 3/7):
         G = 6 unweighted D(T^8)_log <= 9/10 < 1 on [8/21, 27/56]^3 = [(3/7)/(9/8), (3/7)*(9/8)]^3.
  3. 1,000 trajectory simulations from extreme initial triples in [e^-25, e^25]^3 (and [8/21, 27/56]^3).
"""
from __future__ import annotations

from fractions import Fraction as F
import math
import random
import time


# ---------- 1. Exact multivariate polynomial ring over Q ----------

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


def m_exact_q(g: F, b: F) -> F:
    s = min(F(1), g / b)
    r = F(1) - (b * g) / (b + 1)
    th = g / (b + 1) + (F(1) - g) / 2
    return min((r * s) / (b + s), (g * s) / b, th)


def phi_lo_q(g: F, b: F, L: F, U: F) -> F:
    return min((g + 1) * L / (b * U + L), (g * L + U) / ((b + 1) * U))


def phi_hi_q(g: F, b: F, L: F, U: F) -> F:
    return max((g * U + L) / ((b + 1) * L), (g + 1) * U / (b * L + U))


def verify_algebra_and_witnesses() -> int:
    # 1a. Cleared-denominator Jury polynomial identity over Q[g, b]
    g, b = Poly.var(2, 0), Poly.var(2, 1)
    gp1 = g + 1
    bp1 = b + 1
    # a1 = b/(b+1), a2 = -g/(g+1), a3 = (g - b)/((g+1)(b+1))
    # (g+1)^2 (b+1)^2 ((1 - a3^2) - (a2 - a1*a3))
    lhs_j4 = (gp1 ** 2) * (bp1 ** 2) - (g - b) ** 2 + g * gp1 * (bp1 ** 2) + b * gp1 * (g - b)
    rhs_j4 = (2 * b ** 2 + 5 * b + 1) * (g ** 2) + (2 * b ** 2 + 9 * b + 3) * g + (1 + 2 * b - b ** 2)
    assert lhs_j4 == rhs_j4, "Jury polynomial identity mismatch"

    # Orlando factorization over Q[r, beta, gamma]:
    # a1 = beta - r, a2 = gamma - r*beta, a3 = -r*gamma
    r_v, beta_v, gamma_v = Poly.var(3, 0), Poly.var(3, 1), Poly.var(3, 2)
    a1_p = beta_v - r_v
    a2_p = gamma_v - r_v * beta_v
    a3_p = -r_v * gamma_v
    assert (1 - a3_p ** 2) - (a2_p - a1_p * a3_p) == (1 - gamma_v) * (1 + r_v * beta_v + (r_v ** 2) * gamma_v)

    # 1b. Spurious M-m saddle [g, 1/b] check: fixed iff b < 1
    for gq in [F(1, 5), F(1, 2), F(3, 4)]:
        for bq in [F(1, 3), F(1, 2), F(4, 5)]:
            assert phi_lo_q(gq, bq, gq, F(1) / bq) == gq
            assert phi_hi_q(gq, bq, gq, F(1) / bq) == F(1) / bq
        for bq in [F(6, 5), F(2, 1)]:
            if gq < F(1) / bq:
                assert phi_hi_q(gq, bq, gq, F(1) / bq) > F(1) / bq

    # 1c. Five explicit rational witnesses in m_exact(g, b) > g
    witnesses = [
        (F(1, 20), F(1, 10)),
        (F(1, 10), F(3, 10)),
        (F(1, 5), F(2, 5)),
        (F(1, 4), F(2, 5)),
        (F(3, 10), F(1, 2)),
    ]
    for gq, bq in witnesses:
        me = m_exact_q(gq, bq)
        assert me > gq, f"Witness {(gq, bq)} failed m_exact > g: {me}"

    # Count grid points in {0.05, ..., 0.95} x {0.10, ..., 2.90} with m_exact(g, b) > g
    cnt = 0
    for gi in range(1, 20):
        for bi in range(1, 30):
            gq, bq = F(gi, 20), F(bi, 10)
            if m_exact_q(gq, bq) > gq:
                cnt += 1
    assert cnt == 57, f"Expected 57 grid points, got {cnt}"
    return cnt


# ---------- 2. Outward Integer-Scaled (S = 10^6) Interval Arithmetic ----------

IVS = 10 ** 6


def cdiv(a: int, d: int) -> int:
    return -((-a) // d)


def iv_add(I: tuple[int, int], J: tuple[int, int]) -> tuple[int, int]:
    return (I[0] + J[0], I[1] + J[1])


def iv_sub(I: tuple[int, int], J: tuple[int, int]) -> tuple[int, int]:
    return (I[0] - J[1], I[1] - J[0])


def iv_neg(I: tuple[int, int]) -> tuple[int, int]:
    return (-I[1], -I[0])


def iv_abs_hi(I: tuple[int, int]) -> int:
    return max(-I[0], I[1])


def iv_mul(I: tuple[int, int], J: tuple[int, int]) -> tuple[int, int]:
    ps = [I[0] * J[0], I[0] * J[1], I[1] * J[0], I[1] * J[1]]
    return (min(ps) // IVS, cdiv(max(ps), IVS))


def iv_ratio_self(xI: tuple[int, int], AI: tuple[int, int]) -> tuple[int, int]:
    return ((IVS * xI[0]) // (AI[1] + xI[0]), cdiv(IVS * xI[1], AI[0] + xI[1]))


def iv_frac_lin(AI: tuple[int, int], BI: tuple[int, int], uI: tuple[int, int]) -> tuple[int, int]:
    lo1 = (IVS * (AI[0] + uI[0])) // (BI[1] + uI[0])
    lo2 = (IVS * (AI[0] + uI[1])) // (BI[1] + uI[1])
    hi1 = cdiv(IVS * (AI[1] + uI[0]), BI[0] + uI[0])
    hi2 = cdiv(IVS * (AI[1] + uI[1]), BI[0] + uI[1])
    return (min(lo1, lo2), max(hi1, hi2))


def rat_to_iv(q: F) -> tuple[int, int]:
    return ((IVS * q.numerator) // q.denominator, cdiv(IVS * q.numerator, q.denominator))


def grid_sub_iv(LN: int, UN: int, G: int, k: int) -> tuple[int, int]:
    return (LN + (k * (UN - LN)) // G, LN + cdiv((k + 1) * (UN - LN), G))


def check_tighten_chain(gq: F, bq: F, G: int, m: int, stages: list[tuple[F, F]]) -> None:
    gI, bI = rat_to_iv(gq), rat_to_iv(bq)
    for idx in range(len(stages) - 1):
        L, U = stages[idx]
        Lp, Up = stages[idx + 1]
        assert 0 < L <= Lp < Up <= U
        LN = (IVS * L.numerator) // L.denominator
        UN = cdiv(IVS * U.numerator, U.denominator)
        for i in range(G):
            zi = grid_sub_iv(LN, UN, G, i)
            for j in range(G):
                zj = grid_sub_iv(LN, UN, G, j)
                for k in range(G):
                    zk = grid_sub_iv(LN, UN, G, k)
                    zI = [zi, zj, zk]
                    for _ in range(m):
                        uI, vI, wI = zI
                        gvI = iv_mul(gI, vI)
                        bwI = iv_mul(bI, wI)
                        assert uI[0] > 0 and gvI[0] >= 0 and bwI[0] >= 0
                        zI = [vI, wI, iv_frac_lin(gvI, bwI, uI)]
                    assert Lp <= F(zI[2][0], IVS) and F(zI[2][1], IVS) <= Up


def max_log_jac_grid(gq: F, bq: F, L: F, U: F, G: int, m: int, w: list[int]) -> F:
    gI, bI = rat_to_iv(gq), rat_to_iv(bq)
    LN = (IVS * L.numerator) // L.denominator
    UN = cdiv(IVS * U.numerator, U.denominator)
    worst = F(0)
    for i in range(G):
        zi = grid_sub_iv(LN, UN, G, i)
        for j in range(G):
            zj = grid_sub_iv(LN, UN, G, j)
            for k in range(G):
                zk = grid_sub_iv(LN, UN, G, k)
                zI = [zi, zj, zk]
                JI = [[(IVS, IVS) if r == c else (0, 0) for c in range(3)] for r in range(3)]
                for _ in range(m):
                    uI, vI, wI = zI
                    gvI = iv_mul(gI, vI)
                    bwI = iv_mul(bI, wI)
                    assert uI[0] > 0 and gvI[0] >= 0 and bwI[0] >= 0
                    p0 = iv_ratio_self(uI, gvI)
                    q0 = iv_ratio_self(uI, bwI)
                    r0 = iv_sub(p0, q0)
                    r1 = iv_ratio_self(gvI, uI)
                    r2 = iv_neg(iv_ratio_self(bwI, uI))
                    nrow = [
                        iv_add(iv_add(iv_mul(r0, JI[0][c]), iv_mul(r1, JI[1][c])), iv_mul(r2, JI[2][c]))
                        for c in range(3)
                    ]
                    zI = [vI, wI, iv_frac_lin(gvI, bwI, uI)]
                    JI = [JI[1], JI[2], nrow]
                for r in range(3):
                    num = sum(iv_abs_hi(JI[r][c]) * w[c] for c in range(3))
                    val = F(num, IVS * w[r])
                    if val > worst:
                        worst = val
    return worst


# ---------- 3. Extreme-Start Trajectory Simulations ----------

def run_simulations() -> float:
    rng = random.Random(20261205)
    global_cases = [
        (0.05, 0.10),
        (0.10, 0.30),
        (0.20, 0.40),
        (0.25, 0.40),
        (0.30, 0.50),
        (0.25, 0.50),  # Saddle boundary m_exact = g
        (0.40, 0.75),  # Strictly below m_exact = g
    ]
    max_err = 0.0
    for g, b in global_cases:
        ybar = (g + 1.0) / (b + 1.0)
        for _ in range(120):
            y0 = math.exp(rng.uniform(-25.0, 25.0))
            y1 = math.exp(rng.uniform(-25.0, 25.0))
            y2 = math.exp(rng.uniform(-25.0, 25.0))
            for _ in range(2500):
                y3 = (g * y1 + y0) / (b * y2 + y0)
                y0, y1, y2 = y1, y2, y3
            err = max(abs(y0 - ybar), abs(y1 - ybar), abs(y2 - ybar))
            if err > max_err:
                max_err = err

    # Local Thompson basin [8/21, 27/56]^3 at super-threshold (1/2, 5/2), ybar = 3/7
    g_st, b_st, ybar_st = 0.5, 2.5, 3.0 / 7.0
    for _ in range(160):
        y0 = rng.uniform(8.0 / 21.0, 27.0 / 56.0)
        y1 = rng.uniform(8.0 / 21.0, 27.0 / 56.0)
        y2 = rng.uniform(8.0 / 21.0, 27.0 / 56.0)
        for _ in range(1000):
            y3 = (g_st * y1 + y0) / (b_st * y2 + y0)
            y0, y1, y2 = y1, y2, y3
        err = max(abs(y0 - ybar_st), abs(y1 - ybar_st), abs(y2 - ybar_st))
        if err > max_err:
            max_err = err

    assert max_err < 1e-13, f"Simulation residual too large: {max_err}"
    return max_err


def main() -> None:
    t0 = time.perf_counter()

    cnt = verify_algebra_and_witnesses()
    print(f"[1/4] Exact Q[g,b] Jury/Orlando identities, spurious saddle [g, 1/b], & {cnt} algebraic GAS grid points verified")

    # (g, b) = (1/4, 1/2)
    assert m_exact_q(F(1, 4), F(1, 2)) == F(1, 4)
    m0_1, U0_1 = F(249, 1000), F(101, 50)
    assert m0_1 < F(1, 4) and (F(3, 2) * m0_1 > F(1, 4))
    assert m0_1 / (F(3, 2) * m0_1 - F(1, 4)) < U0_1
    stages_1 = [(m0_1, U0_1), (F(3, 5), F(1, 1))]
    check_tighten_chain(F(1, 4), F(1, 2), 4, 6, stages_1)
    nrm_1 = max_log_jac_grid(F(1, 4), F(1, 2), F(3, 5), F(1, 1), 4, 6, [10, 5, 4])
    assert nrm_1 <= F(1, 5)
    print(f"[2/4] Saddle boundary (1/4, 1/2) (m_exact = 1/4 = g): 1 tighten stage -> [3/5, 1], G=4^3 max ||D(T^6)_log||_{{inf,w}} <= {float(nrm_1):.6f} <= 1/5 < 1")

    # (g, b) = (2/5, 3/4)
    assert m_exact_q(F(2, 5), F(3, 4)) == F(64, 225) < F(2, 5)
    m0_2, U0_2 = F(7, 25), F(16, 5)
    assert m0_2 < F(64, 225) and (F(7, 4) * m0_2 > F(2, 5))
    assert m0_2 / (F(7, 4) * m0_2 - F(2, 5)) < U0_2
    stages_2 = [(m0_2, U0_2), (F(17, 50), F(47, 20)), (F(53, 100), F(139, 100)), (F(71, 100), F(89, 100))]
    check_tighten_chain(F(2, 5), F(3, 4), 5, 6, stages_2)
    nrm_2 = max_log_jac_grid(F(2, 5), F(3, 4), F(71, 100), F(89, 100), 5, 6, [10, 6, 5])
    assert nrm_2 <= F(1, 5)
    print(f"[2/4] Beyond saddle (2/5, 3/4) (m_exact = 64/225 < 2/5): 3 tighten stages -> [71/100, 89/100], G=5^3 max ||D(T^6)_log||_{{inf,w}} <= {float(nrm_2):.6f} <= 1/5 < 1")

    # (g, b) = (1/2, 5/2)
    g3, b3 = F(1, 2), F(5, 2)
    j4_val = (2 * b3 ** 2 + 5 * b3 + 1) * (g3 ** 2) + (2 * b3 ** 2 + 9 * b3 + 3) * g3 + (1 + 2 * b3 - b3 ** 2)
    assert j4_val == F(101, 4) > 0
    nrm_3 = max_log_jac_grid(g3, b3, F(8, 21), F(27, 56), 6, 8, [1, 1, 1])
    assert nrm_3 <= F(9, 10)
    print(f"[3/4] Super-threshold (1/2, 5/2) (b = 5/2 > 1 + sqrt(2)): [8/21, 27/56]^3 G=6^3 max ||D(T^8)_log||_inf <= {float(nrm_3):.6f} <= 9/10 < 1")

    max_err = run_simulations()
    elapsed = time.perf_counter() - t0
    print(f"[4/4] 1,000 extreme-start & basin simulations: max tail error = {max_err:.2e}")
    print(f"PASS ({elapsed:.3f}s)")


if __name__ == "__main__":
    main()
