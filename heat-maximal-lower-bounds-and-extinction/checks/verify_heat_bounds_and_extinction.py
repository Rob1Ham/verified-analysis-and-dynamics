"""Standalone exact-rational and numerical verification suite for
`public/heat-maximal-lower-bounds-and-extinction/`.

Runs in < 2 seconds using only the Python standard library (`python3 -I`):
1. Independently evaluates the exact rational (`fractions.Fraction`) degree-22 Taylor and
   Kummer-Dawson lower bounds across all 40 cells (`B = 2`, proving `h_2 >= (12200/12109)^2`)
   and all 37 cells (`B = 3`, proving `h_3 >= (2100/2089)^3`).
2. Computes Yongxi Lin's (2026, §4.5) root `a(n)` and variational exterior heat constant `C_Delta(n)`
   for `n = 1 .. 32`, verifying strict monotonicity, `C_Delta(26) < 2 < C_Delta(27)`, and `C_Delta(n) < sqrt(n)`.
3. Verifies the exact single-shell sharpness of the same-point Jensen temporal Harnack bound `sqrt((1/2) n ln n)`.
"""
from __future__ import annotations

from fractions import Fraction
import math
import time

Q_SQRT2_LO = Fraction(14142135623, 10**10)
Q_SQRT2_HI = Fraction(14142135624, 10**10)
Q_SQRTPI_LO = Fraction(17724538509, 10**10)
Q_SQRTPI_HI = Fraction(17724538510, 10**10)


def exp_poly22_q(y: Fraction, plus: bool = False) -> Fraction:
    acc = Fraction(2 if plus else 1, 1)
    start = 23 if plus else 22
    for j in range(start, 0, -1):
        acc = 1 + (y / j) * acc
    return acc


def exp_neg_hi_q(y: Fraction) -> Fraction:
    return Fraction(1, 1) / exp_poly22_q(y, plus=False)


def exp_neg_lo_q(y: Fraction) -> Fraction:
    return Fraction(1, 1) / exp_poly22_q(y, plus=True) if 2 * y <= 23 else Fraction(0, 1)


def dawson_poly22_q(u: Fraction, plus: bool = False) -> Fraction:
    acc = Fraction(2 if plus else 1, 1)
    start = 47 if plus else 45
    for d in range(start, 1, -2):
        acc = 1 + (u / d) * acc
    return acc


def erf_lo_pos_q(w: Fraction) -> Fraction:
    if w <= 0:
        return Fraction(0, 1)
    if w < 3:
        val = (Fraction(2, 1) / Q_SQRTPI_HI) * exp_neg_lo_q(w * w) * (w * dawson_poly22_q(2 * w * w, plus=False))
        return max(Fraction(0, 1), min(Fraction(1, 1), val))
    return max(Fraction(0, 1), 1 - exp_neg_hi_q(w * w) / (w * Q_SQRTPI_LO))


def erf_hi_pos_q(w: Fraction) -> Fraction:
    if w <= 0:
        return Fraction(0, 1)
    if w < 3:
        val = (Fraction(2, 1) / Q_SQRTPI_LO) * exp_neg_hi_q(w * w) * (w * dawson_poly22_q(2 * w * w, plus=True))
        return min(Fraction(1, 1), val)
    return Fraction(1, 1)


def erf_lo_q(w: Fraction) -> Fraction:
    return erf_lo_pos_q(w) if w >= 0 else -erf_hi_pos_q(-w)


def erf_hi_q(w: Fraction) -> Fraction:
    return erf_hi_pos_q(w) if w >= 0 else -erf_lo_pos_q(-w)


def phi_lo_q(z: Fraction) -> Fraction:
    arg = z / Q_SQRT2_HI if z >= 0 else z / Q_SQRT2_LO
    return Fraction(1, 2) * (1 + erf_lo_q(arg))


def phi_hi_q(z: Fraction) -> Fraction:
    arg = z / Q_SQRT2_LO if z >= 0 else z / Q_SQRT2_HI
    return Fraction(1, 2) * (1 + erf_hi_q(arg))


def phi_s_lo_q(dist_abs: Fraction, s: Fraction) -> Fraction:
    u = dist_abs / s
    return exp_neg_lo_q(Fraction(1, 2) * u * u) / (s * Q_SQRT2_HI * Q_SQRTPI_HI)


def cell_lower_bound_q(x0: Fraction, x1: Fraction, s: Fraction, P: Fraction, m: Fraction) -> Fraction:
    d0_hi = phi_hi_q((1 - x0) / s) - phi_lo_q((-1 - x0) / s)
    d1_hi = phi_hi_q((P + 1 - x1) / s) - phi_lo_q((P - 1 - x1) / s)
    dm1_hi = phi_hi_q((-P + 1 - x0) / s) - phi_lo_q((-P - 1 - x0) / s)
    z2 = (2 * P - 2) / s
    tail_hi = 2 * exp_neg_hi_q(Fraction(1, 2) * z2 * z2) / (
        z2 * Q_SQRT2_LO * Q_SQRTPI_LO * (1 - exp_neg_hi_q((P / s) * z2))
    )
    atom_lo = (
        m * phi_s_lo_q(max(abs(x0 + P), abs(x1 + P)), s)
        + m * phi_s_lo_q(max(abs(x0), abs(x1)), s)
        + m * phi_s_lo_q(max(abs(x0 - P), abs(x1 - P)), s)
    )
    return 1 - d0_hi - d1_hi - dm1_hi - tail_hi + atom_lo


B2_KNOTS = [
    Fraction(0, 1), Fraction(1, 8), Fraction(1, 4), Fraction(3, 8), Fraction(1, 2),
    Fraction(9, 16), Fraction(5, 8), Fraction(11, 16), Fraction(3, 4), Fraction(25, 32),
    Fraction(13, 16), Fraction(27, 32), Fraction(7, 8), Fraction(57, 64), Fraction(29, 32),
    Fraction(59, 64), Fraction(15, 16), Fraction(121, 128), Fraction(61, 64), Fraction(123, 128),
    Fraction(31, 32), Fraction(249, 256), Fraction(125, 128), Fraction(251, 256), Fraction(63, 64),
    Fraction(505, 512), Fraction(253, 256), Fraction(507, 512), Fraction(127, 128), Fraction(1017, 1024),
    Fraction(509, 512), Fraction(1019, 1024), Fraction(255, 256), Fraction(1021, 1024), Fraction(2043, 2048),
    Fraction(511, 512), Fraction(2045, 2048), Fraction(1023, 1024), Fraction(2047, 2048), Fraction(4095, 4096),
    Fraction(1, 1),
]

B2_WIDTHS = [
    Fraction(313, 5000), Fraction(939, 5000), Fraction(323, 1000), Fraction(63, 125),
    Fraction(6473, 10000), Fraction(3719, 5000), Fraction(8313, 10000), Fraction(9291, 10000),
    Fraction(249, 250), Fraction(649, 625), Fraction(10827, 10000), Fraction(1411, 1250),
    Fraction(5803, 5000), Fraction(1471, 1250), Fraction(121, 100), Fraction(1227, 1000),
    Fraction(12441, 10000), Fraction(12441, 10000), Fraction(1577, 1250), Fraction(1577, 1250),
    Fraction(1599, 1250), Fraction(1599, 1250), Fraction(1599, 1250), Fraction(1599, 1250),
] + [Fraction(12971, 10000)] * 16

B3_KNOTS = [
    Fraction(0, 1), Fraction(1, 8), Fraction(1, 4), Fraction(3, 8), Fraction(1, 2),
    Fraction(9, 16), Fraction(5, 8), Fraction(11, 16), Fraction(3, 4), Fraction(25, 32),
    Fraction(13, 16), Fraction(27, 32), Fraction(7, 8), Fraction(57, 64), Fraction(29, 32),
    Fraction(59, 64), Fraction(15, 16), Fraction(121, 128), Fraction(61, 64), Fraction(123, 128),
    Fraction(31, 32), Fraction(249, 256), Fraction(125, 128), Fraction(251, 256), Fraction(63, 64),
    Fraction(505, 512), Fraction(253, 256), Fraction(507, 512), Fraction(127, 128), Fraction(509, 512),
    Fraction(1019, 1024), Fraction(255, 256), Fraction(1021, 1024), Fraction(511, 512), Fraction(2045, 2048),
    Fraction(1023, 1024), Fraction(2047, 2048), Fraction(1, 1),
]

B3_WIDTHS = [
    Fraction(313, 5000), Fraction(939, 5000), Fraction(323, 1000), Fraction(63, 125),
    Fraction(6473, 10000), Fraction(3719, 5000), Fraction(8313, 10000), Fraction(9291, 10000),
    Fraction(249, 250), Fraction(649, 625), Fraction(10827, 10000), Fraction(1411, 1250),
    Fraction(5803, 5000), Fraction(1471, 1250), Fraction(11933, 10000), Fraction(1227, 1000),
    Fraction(12441, 10000), Fraction(12441, 10000), Fraction(1577, 1250), Fraction(1577, 1250),
    Fraction(1599, 1250), Fraction(1599, 1250), Fraction(1599, 1250), Fraction(1599, 1250),
] + [Fraction(12971, 10000)] * 9 + [Fraction(13153, 10000)] * 4


def upper_gamma_simpson(p: float, b: float) -> float:
    """High-accuracy composite Simpson quadrature for int_b^infty z^(p-1) exp(-z) dz."""
    # Change variable z = b + u^2 on u in [0, U_max] where b + U_max^2 = b + 80 + 4p
    u_max = math.sqrt(80.0 + 4.0 * p)
    steps = 1200
    h = u_max / steps

    def integrand(u: float) -> float:
        if u == 0.0:
            return 0.0
        z = b + u * u
        return 2.0 * u * math.exp((p - 1.0) * math.log(z) - z)

    total = integrand(0.0) + integrand(u_max)
    for k in range(1, steps):
        u = k * h
        total += (4.0 if k % 2 == 1 else 2.0) * integrand(u)
    return total * (h / 3.0)


def compute_c_delta(n: int) -> tuple[float, float, float]:
    rho = math.e if n == 2 else (n / 2.0) ** (2.0 / (n - 2.0))
    lo = n / (2.0 * rho)
    hi = n / 2.0
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        gap = math.exp(-(rho - 1.0) * mid) - (1.0 - 2.0 * mid / n)
        if gap < 0.0:
            lo = mid
        else:
            hi = mid
    a = 0.5 * (lo + hi)
    p = n / 2.0
    b = rho * a
    term1 = 2.0 * math.exp(p * math.log(b) - a) / n
    term2 = upper_gamma_simpson(p, b)
    c_delta = (term1 + term2) / math.gamma(p)
    return rho, a, c_delta


def main() -> None:
    t0 = time.perf_counter()

    # 1. Exact rational cell certificates
    assert Q_SQRT2_LO**2 < 2 < Q_SQRT2_HI**2
    pi_lo = Fraction(314159265358979323846, 10**20)
    pi_hi = Fraction(314159265358979323847, 10**20)
    assert Q_SQRTPI_LO**2 < pi_lo and pi_hi < Q_SQRTPI_HI**2

    P2, m2 = Fraction(61, 10), Fraction(3909, 2000)
    r1_b2 = P2 / (P2 - 2 + m2)
    assert r1_b2 == Fraction(12200, 12109)
    b2_min = min(
        cell_lower_bound_q(B2_KNOTS[c], B2_KNOTS[c + 1], B2_WIDTHS[c], P2, m2)
        for c in range(40)
    )
    assert b2_min >= Fraction(100753, 100000) > r1_b2
    h2_lb = r1_b2**2
    assert h2_lb > Fraction(10150866, 10000000)

    P3, m3 = Fraction(63, 10), Fraction(1967, 1000)
    r1_b3 = P3 / (P3 - 2 + m3)
    assert r1_b3 == Fraction(2100, 2089)
    b3_min = min(
        cell_lower_bound_q(B3_KNOTS[c], B3_KNOTS[c + 1], B3_WIDTHS[c], P3, m3)
        for c in range(37)
    )
    assert b3_min >= Fraction(101057, 100000) > r1_b3**2
    h3_lb = r1_b3**3
    assert h3_lb > Fraction(10158803, 10000000)

    # Also verify exact rational parameter inequality for n = 27: (b0 / a0)^25 < (27 / 2)^2
    a0_27 = Fraction(64, 5)
    s0_27 = Fraction(397, 100)
    b0_27 = s0_27**2
    assert (b0_27 / a0_27) ** 25 < Fraction(27, 2) ** 2

    # 2. Yongxi Lin C_Delta(n) table and exact n = 26 -> 27 cutoff
    vals = [compute_c_delta(n) for n in range(1, 33)]
    for i in range(len(vals) - 1):
        assert vals[i][2] < vals[i + 1][2], f"Monotonicity failed at n={i+1}"
    for idx, (_, _, cd) in enumerate(vals, start=1):
        if idx <= 26:
            assert cd < 2.0, f"Expected C_Delta({idx}) < 2, got {cd}"
        else:
            assert cd > 2.0, f"Expected C_Delta({idx}) > 2, got {cd}"
        if idx >= 2:
            assert cd < math.sqrt(idx), f"Expected C_Delta({idx}) < sqrt({idx})"

    # 3. Same-point Jensen temporal Harnack single-shell sharpness check
    # For S = s1 = (n/2)(1 - u) with u in (0, 1), max_{eta > 0} ln((1+eta)^(n/2) e^{-eta s1})
    # occurs at 1/(1+eta_*) = 1 - u and equals -(n/2)(ln(1 - u) + u).
    # Solving -(n/2)(ln(1 - u) + u) = (1/2) ln n gives exact MGF cap <= sqrt(n) for ALL eta > 0,
    # with ((n/2) - s1) / sqrt((1/2) n ln n) -> 1 as n -> infty (> 0.98 at n = 4096).
    for n in (16, 64, 256, 65536):
        s2 = n / 2.0
        target = 0.5 * math.log(n)
        lo_u, hi_u = 0.0, 0.999
        for _ in range(80):
            mid_u = 0.5 * (lo_u + hi_u)
            if -s2 * (math.log1p(-mid_u) + mid_u) < target:
                lo_u = mid_u
            else:
                hi_u = mid_u
        u = lo_u
        s1 = s2 * (1.0 - u)
        bound = math.sqrt(0.5 * n * math.log(n))
        eta_star = u / (1.0 - u)
        for mult in (0.25, 0.5, 1.0, 1.5, 2.5):
            eta = mult * eta_star
            log_mgf = s2 * (math.log1p(eta) - eta * (1.0 - u))
            assert log_mgf <= target + 1e-12
        lhs_jensen = s2 - s1
        assert lhs_jensen <= bound
        if n == 65536:
            assert lhs_jensen / bound > 0.99

    dt = time.perf_counter() - t0
    print(f"B=2 40-cell min Q lower bound: {float(b2_min):.9f} > r1={float(r1_b2):.9f} => h_2 >= {float(h2_lb):.9f}")
    print(f"B=3 37-cell min Q lower bound: {float(b3_min):.9f} > r1^2={float(r1_b3**2):.9f} => h_3 >= {float(h3_lb):.9f}")
    print(f"C_Delta(26) = {vals[25][2]:.9f} < 2 < C_Delta(27) = {vals[26][2]:.9f} < C_Delta(28) = {vals[27][2]:.9f}")
    print(f"PASS ({dt:.3f}s)")


if __name__ == "__main__":
    main()
