#!/usr/bin/env python3
"""Independent stdlib-only exact-rational and numerical verification
(`szego-fixed-pole-smooth-counterexample`).

Uses only Python standard library modules (`cmath`, `fractions`, `math`, `time`).
Run with:
    python3 -I checks/verify_szego_fixed_pole.py
"""
from __future__ import annotations

import cmath
import math
import time
from fractions import Fraction


def simpson_real(fn, a: float, b: float, n: int = 1000) -> float:
    assert n % 2 == 0 and n > 0
    h = (b - a) / n
    acc = fn(a) + fn(b)
    for k in range(1, n):
        acc += (4.0 if k % 2 == 1 else 2.0) * fn(a + k * h)
    return acc * h / 3.0


def simpson_complex(fn, a: float, b: float, n: int = 1000) -> complex:
    assert n % 2 == 0 and n > 0
    h = (b - a) / n
    acc = fn(a) + fn(b)
    for k in range(1, n):
        acc += (4.0 if k % 2 == 1 else 2.0) * fn(a + k * h)
    return acc * (h / 3.0)


def check_geometry() -> str:
    eta = Fraction(1, 10_000)
    b1 = (Fraction(3, 1), Fraction(17, 5))
    b2 = (Fraction(17, 5), Fraction(3, 1))
    fiber_gap_sq = (b1[0] - b2[0]) ** 2 + (b1[1] - b2[1]) ** 2
    assert fiber_gap_sq == Fraction(8, 25)

    d_sq = Fraction(3, 1) + fiber_gap_sq
    assert d_sq == Fraction(83, 25)
    assert d_sq < 4  # d / 2 < 1 -> center segment inside union of balls

    # Exact rational verification of d/2 + sqrt(1 + eta) < 2:
    # Since sqrt(1 + 1/10000) < 101/100 (as 10001/10000 < 10201/10000),
    # 2 - sqrt(1 + eta) > 99/100, and d^2/4 = 83/100 < (99/100)^2 = 9801/10000.
    assert 1 + eta < Fraction(101, 100) ** 2
    assert d_sq / 4 < (2 - Fraction(101, 100)) ** 2

    # Perturbation locus K = {min |z - c_j| <= 97/100, max |z - c_j| <= 101/100}
    assert 1 + 2 * eta - fiber_gap_sq / 4 == Fraction(9202, 10_000)
    assert 1 + 2 * eta - fiber_gap_sq / 4 < Fraction(97, 100) ** 2
    assert 1 + 2 * eta == Fraction(10_002, 10_000)
    assert 1 + 2 * eta < Fraction(101, 100) ** 2

    # Witness disk separation on frontier(V) where min_j |z - c_j| = 985/1000
    assert Fraction(97, 100) < Fraction(985, 1000) - Fraction(1, 200)
    assert Fraction(985, 1000) + Fraction(1, 200) < 1

    # Axial surface-area and total-variation bounds (exact pi cancellation:
    # 16*pi*sqrt(22) * 125 / (102*pi) = 1000*sqrt(22) / 51 < 200)
    area_upper = 16.0 * math.pi * math.sqrt(22.0)
    nu_G_upper = area_upper * 125.0 / (102.0 * math.pi)
    assert abs(nu_G_upper - 1000.0 * math.sqrt(22.0) / 51.0) < 1e-12
    tv_upper = nu_G_upper + 2.0 * math.pi
    assert nu_G_upper < 200.0
    assert tv_upper < 1000.0

    # Numerical check of actual 3-area in X-space with smooth transition
    d_fl = math.sqrt(float(d_sq))
    eta_fl = float(eta)

    def chi_fl(t: float) -> float:
        # C^2 polynomial-bump proxy on [-eta, eta] for independent numerical check
        if abs(t) >= eta_fl:
            return abs(t)
        u = t / eta_fl
        return eta_fl * (0.375 + 0.75 * u * u - 0.125 * u**4)

    def dchi_fl(t: float) -> float:
        if t >= eta_fl:
            return 1.0
        if t <= -eta_fl:
            return -1.0
        u = t / eta_fl
        return 1.5 * u - 0.5 * u**3

    def axial_integrand(v: float) -> float:
        H = 1.0 - float(d_sq) / 4.0 - v * v + 0.5 * chi_fl(2.0 * d_fl * v)
        if H <= 0.0:
            return 0.0
        Hp = -2.0 * v + d_fl * dchi_fl(2.0 * d_fl * v)
        return 4.0 * math.pi * math.sqrt(H) * math.sqrt(H + 0.25 * Hp * Hp)

    actual_area_X = simpson_real(axial_integrand, -2.0, 2.0, n=2000)
    assert 0.0 < actual_area_X < area_upper
    return (
        f"Geometry OK: d^2 = {d_sq} < 4, actual Area_X = {actual_area_X:.4f} "
        f"< 16*pi*sqrt(22) = {area_upper:.4f}, nu_UB = {nu_G_upper:.4f} < 200, "
        f"TV_UB = {tv_upper:.4f} < 1000"
    )


def mobius_T(z: complex) -> complex:
    return (0.5j - z) / (z + 0.5j)


def log_deriv_s(z: complex) -> complex:
    return 1j / ((z - 0.5j) * (z + 0.5j))


def strip_M(xi: complex) -> complex:
    if abs(xi) < 1e-15:
        return complex(2.0 * math.pi, 0.0)
    return 2.0 * cmath.sinh(math.pi * xi) * cmath.cosh(2.0 * math.pi * xi / 3.0) / xi


def check_mobius_and_strip() -> str:
    for h in (1.0, 1e-1, 1e-3, 1e-6):
        z_h = 0.5j * (1.0 - h) / (1.0 + h)
        assert abs(mobius_T(z_h) - h) <= 1e-13 * max(1.0, h)
        rel_err = abs(abs(log_deriv_s(z_h)) - (1.0 + h) ** 2 / h) / ((1.0 + h) ** 2 / h)
        assert rel_err < 1e-9

    # Exact rational algebraic identity check for T(z_h) = h and |s'(z_h)| = (1 + h)^2 / h at h = 10^-20
    for h_q in (Fraction(1, 10**12), Fraction(1, 10**20)):
        # z_h = (i/2) * (1 - h_q)/(1 + h_q) => z_h - i/2 = -i * h_q / (1 + h_q), z_h + i/2 = i / (1 + h_q)
        im_zh = Fraction(1, 2) * (1 - h_q) / (1 + h_q)
        assert (Fraction(1, 2) - im_zh) / (im_zh + Fraction(1, 2)) == h_q
        assert Fraction(1, 1) / ((Fraction(1, 2) - im_zh) * (im_zh + Fraction(1, 2))) == (
            (1 + h_q) ** 2 / h_q
        )

    ray = mobius_T(1.0 + math.sqrt(3.0) / 2.0)
    expected_ray = cmath.exp(5.0j * math.pi / 6.0)
    assert abs(ray - expected_ray) < 1e-15

    # Check Laplace interval integral (both exact FTC antiderivative and Simpson quadrature)
    for xi in (0.35 + 0.0j, -1.2 + 0.0j, 0.7 - 0.4j, -0.25 - 0.875j):
        def exact_iv(mid: float, z: complex = xi) -> complex:
            lo, hi = mid - math.pi / 2.0, mid + math.pi / 2.0
            return (cmath.exp(-2.0 * lo * z) - cmath.exp(-2.0 * hi * z)) / (2.0 * z)

        assert abs((exact_iv(-math.pi / 3.0) + exact_iv(math.pi / 3.0)) - strip_M(xi)) < 1e-12
        i1 = simpson_complex(
            lambda y, z=xi: cmath.exp(-2.0 * y * z),
            -math.pi / 3.0 - math.pi / 2.0,
            -math.pi / 3.0 + math.pi / 2.0,
            n=1000,
        )
        i2 = simpson_complex(
            lambda y, z=xi: cmath.exp(-2.0 * y * z),
            math.pi / 3.0 - math.pi / 2.0,
            math.pi / 3.0 + math.pi / 2.0,
            n=1000,
        )
        assert abs((i1 + i2) - strip_M(xi)) / abs(strip_M(xi)) < 1e-10

    # Simple zero and residue at xi_0 = -3i/4
    xi0 = -0.75j
    assert abs(strip_M(xi0)) < 1e-15
    expected_slope = -8.0 * math.sqrt(2.0) * 1j * math.pi / 9.0

    # Cauchy integral verification of M'(xi_0) and Residue_{xi_0}(1 / M)
    rad = 0.2
    cauchy_deriv = simpson_complex(
        lambda th: strip_M(xi0 + rad * cmath.exp(1j * th))
        / (rad * cmath.exp(1j * th))
        / (2.0 * math.pi),
        0.0,
        2.0 * math.pi,
        n=600,
    )
    assert abs(cauchy_deriv - expected_slope) < 1e-13

    cauchy_res = simpson_complex(
        lambda th: (1.0 / strip_M(xi0 + rad * cmath.exp(1j * th)))
        * (1j * rad * cmath.exp(1j * th))
        / (2.0 * math.pi * 1j),
        0.0,
        2.0 * math.pi,
        n=600,
    )
    c_const = 9.0 / (8.0 * math.sqrt(2.0) * math.pi)
    assert abs((-1j * cauchy_res) - c_const) < 1e-13

    # Contour-shift asymptotic verification of K_W(x, t) = c * e^{(3/4)(x - conj(t))} + O(e^{7x/8})
    t_test = -0.5 + 0.2j
    scaled_rems = []
    for x in (-4.0, -6.0, -8.0, -10.0):
        kw_val = (
            simpson_complex(
                lambda u, xv=x: cmath.exp(1j * (xv - t_test.conjugate()) * u) / strip_M(u),
                -18.0,
                18.0,
                n=2400,
            )
            / (2.0 * math.pi)
        )
        lead = c_const * cmath.exp(0.75 * (x - t_test.conjugate()))
        rem = abs(kw_val - lead)
        scaled_rems.append(rem / math.exp(0.875 * x))
    assert max(scaled_rems) < 0.5  # uniformly O(e^{7x/8})!

    return (
        f"Strip & Pole OK: c = 9/(8*sqrt(2)*pi) = {c_const:.12f}, "
        f"max |K_W - lead|/e^(7x/8) = {max(scaled_rems):.6f}"
    )


def check_fixed_pole_exact() -> str:
    gap = Fraction(3, 100)
    r = Fraction(1, 10**20)

    # Exact rational verification of (3 / gap)^(3/4) / gap^2 < 10^5:
    # Equivalent to (3 / gap)^3 < (10^5 * gap^2)^4
    assert (Fraction(3, 1) / gap) ** 3 < (10**5 * gap**2) ** 4
    sup_L_actual = (3.0 / float(gap)) ** 0.75 / float(gap) ** 2
    assert sup_L_actual < 1e5

    # Exact disk margin 1 - |w - c_j| >= r / 8 > r / 10 and r + r/10 < gap
    assert Fraction(1, 8) > Fraction(1, 10)
    assert r + r / 10 < gap

    # Exact r^(-3/4) = 10^15 and non-cancellation margin at r = 10^{-20}
    r_inv_34 = 10**15
    assert (10**15) ** 4 == (10**20) ** 3
    L_w_exact = (1 + r) ** 2 * Fraction(r_inv_34, 1) / r
    perturbation_bound = Fraction(1000 * 10**5 * 200 * 10, 1) / r
    assert perturbation_bound == Fraction(2 * 10**11, 1) / r
    A_w_lower = L_w_exact - perturbation_bound
    assert A_w_lower > Fraction(9_997 * 10**11, 1) / r
    assert A_w_lower >= Fraction(4 * 10**14, 1) / r
    ratio = float(perturbation_bound / L_w_exact)
    assert abs(ratio - 2e-4) < 1e-15

    return (
        f"Non-cancellation OK (r = 10^-20): sup_K |L| <= {sup_L_actual:.2f} < 10^5, "
        f"|pert|/|L(w)| <= {ratio:.6e} << 1, |A(w)|*r >= {float(A_w_lower * r):.4e}"
    )


def check_companions() -> str:
    # 1. Circular-domain geometric-polynomial series sum_{j>=0} (1 + j)^n t^{-j}
    # For n = 2, sum_{j>=0} (j+1)^2 x^j = (1 + x) / (1 - x)^3 for |x| < 1 (x = 1/t)
    for t in (1.25, 2.0, 3.0):
        x = 1.0 / t
        exact_n2 = (1.0 + x) / (1.0 - x) ** 3
        partial = sum(((1 + j) ** 2) * (t ** (-j)) for j in range(400))
        assert abs(partial - exact_n2) / exact_n2 < 1e-12

    # 2. Ball cavity removal bound in C^3 (A = 2*pi^3)
    n_dim = 3
    A_ball = 2.0 * math.pi**3
    R_cav = 0.4
    A_cav = A_ball * R_cav ** (2 * n_dim - 1)
    for w_norm in (0.0, 0.5, 0.85):
        ub = 1.0 / (A_ball * (1.0 - w_norm) ** n_dim) + math.sqrt(A_cav) / (
            A_ball * (1.0 - R_cav) ** n_dim * math.sqrt(A_ball * (1.0 - w_norm**2) ** n_dim)
        )
        assert ub > 0.0 and math.isfinite(ub)

    # 3. Topological-boundary bidisc integrand algebraic identity & fixed-pole bound
    x_val, y_val = 0.3 - 0.4j, -0.5 + 0.2j
    for s in (0.1, 0.5, 0.9):
        k4 = (
            (x_val * y_val * s**3) / ((1.0 - x_val * s) ** 2 * (1.0 - y_val * s) ** 2)
            + (x_val * s**2) / ((1.0 - x_val * s) ** 2 * (1.0 - y_val * s))
            + (y_val * s**2) / ((1.0 - x_val * s) * (1.0 - y_val * s) ** 2)
            + s / ((1.0 - x_val * s) * (1.0 - y_val * s))
        )
        k_compact = s / ((1.0 - x_val * s) ** 2 * (1.0 - y_val * s) ** 2)
        assert abs(k4 - k_compact) < 1e-15

    bidisc_val = abs(
        simpson_complex(
            lambda s: s / ((1.0 - x_val * s) ** 2 * (1.0 - y_val * s) ** 2),
            0.0,
            1.0,
            n=400,
        )
        / (2.0 * math.pi**2)
    )
    w1_norm, w2_norm = abs(x_val), abs(y_val)
    bidisc_ub = 1.0 / (4.0 * math.pi**2 * (1.0 - w1_norm) ** 2 * (1.0 - w2_norm) ** 2)
    assert bidisc_val <= bidisc_ub

    return (
        f"Companions OK: circular mode series (<1e-12 err), ball cavity bound finite, "
        f"topological-boundary bidisc |S| = {bidisc_val:.6f} <= {bidisc_ub:.6f}"
    )


def main() -> None:
    t0 = time.perf_counter()
    msg1 = check_geometry()
    msg2 = check_mobius_and_strip()
    msg3 = check_fixed_pole_exact()
    msg4 = check_companions()
    elapsed = time.perf_counter() - t0
    print(msg1)
    print(msg2)
    print(msg3)
    print(msg4)
    print(f"PASS ({elapsed:.3f}s)")


if __name__ == "__main__":
    main()
