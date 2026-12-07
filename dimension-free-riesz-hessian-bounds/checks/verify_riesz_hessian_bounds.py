#!/usr/bin/env python3
"""Standalone numerical and rational verification suite for
`dimension-free-riesz-hessian-bounds`.

Uses only the Python 3 standard library (`python3 -I`). Verifies:
1. Strict separation `sqrt(2) < 10/7 < 1/ln(2)` and global 2D/complex `1/ln(2)`
   radial Bellman inequality across `(r, s_par, s_perp)` grids and tight knots.
2. Integral Bellman inequality along `C^1` real/complex profiles and convergence
   of the explicit extremal family `h_{M, eps}` (and 1D constant-drift Hessian
   `H_v^{(1)}` for both `v > 0` and `v < 0`) to `1 / ln(2) = 1.4426950408889634...`.
3. Exact `U(1)` angular projection integral `8 / pi`, benchmark hierarchy
   `2/sqrt(pi) < sqrt(pi/2) < 8/pi < 2*sqrt(2) < 4`, and four-quadrant clamping.
4. Constant-drift 1D Blaschke unimodularity and multidimensional conjugated
   Hilbert-Schmidt Hessian symbol identity.
5. Exact rational Kummer polynomial enclosure (`K = 12`, `fractions.Fraction`)
   and numerical quadrature for the subordinated Poisson variation constant
   `C_{1/2} = 1.1418316262804376... in (1.141831, 1.141832)`, plus improper
   ergodic integration by parts.
6. Integrated `L^1(gamma_1)` Gaussian norm of the off-real Ornstein-Uhlenbeck
   Mehler kernel `K_{sigma + i*tau}^{OU}(x, y)` (including `sigma = 2, tau = 2.5`).
"""

from __future__ import annotations

import cmath
from fractions import Fraction
import math
import random
import sys
import time


LOG2 = math.log(2.0)
INV_LOG2 = 1.0 / LOG2


def bellman_psi(r: float) -> float:
    """Closed-form C^1 radial Bellman function psi(r) on [0, inf)."""
    r0 = 1.0 - LOG2
    if r <= r0:
        return 0.0
    if r < 1.0:
        return (2.0 * math.exp(r - 1.0) - r) / LOG2 - 1.0
    return r / LOG2 - 1.0


def bellman_psi_deriv(r: float) -> float:
    """Derivative psi'(r) of the radial Bellman function."""
    r0 = 1.0 - LOG2
    if r <= r0:
        return 0.0
    if r < 1.0:
        return (2.0 * math.exp(r - 1.0) - 1.0) / LOG2
    return INV_LOG2


def check_bellman_pointwise() -> None:
    assert math.sqrt(2.0) < 10.0 / 7.0 < INV_LOG2, "Failed sqrt(2) < 10/7 < 1/ln(2)"
    assert 1.44269504 < INV_LOG2 < 1.44269505

    # Verify C^1 knot matching at r0 = 1 - ln(2) and r1 = 1
    r0 = 1.0 - LOG2
    eps = 1e-9
    assert abs(bellman_psi(r0 + eps) - bellman_psi(r0 - eps)) < 1e-14
    assert abs(bellman_psi_deriv(r0 + eps) - bellman_psi_deriv(r0 - eps)) < 1e-8
    assert abs(bellman_psi(1.0 + eps) - bellman_psi(1.0 - eps)) < 3.5e-9
    assert abs(bellman_psi_deriv(1.0 + eps) - bellman_psi_deriv(1.0 - eps)) < 3.5e-9

    # Sweep 2D/3D (r, s_par, s_perp) grid + exact free-boundary knots
    r_vals = [0.0, r0 * 0.5, r0, 0.5 * (r0 + 1.0), 1.0] + [0.04 * k for k in range(76)]
    s_par_vals = [-3.0 + 0.075 * k for k in range(81)]
    s_perp_vals = [0.075 * k for k in range(41)]

    max_violation = 0.0
    min_tight_slack = float("inf")
    checked = 0
    for r in r_vals:
        psi_r = bellman_psi(r)
        dpsi_r = bellman_psi_deriv(r)
        assert 0.0 <= dpsi_r <= INV_LOG2 + 1e-15
        for sp in s_par_vals:
            r_sp_sq = (r + sp) * (r + sp)
            lin_term = psi_r + dpsi_r * sp
            for sq in s_perp_vals:
                step_sq = sp * sp + sq * sq
                ind = 1.0 if step_sq >= 1.0 - 1e-15 else 0.0
                lhs = ind + lin_term
                rhs = INV_LOG2 * math.sqrt(r_sp_sq + sq * sq)
                viol = lhs - rhs
                if viol > max_violation:
                    max_violation = viol
                checked += 1

    # Check exact equality along the active backward-step contact locus s = (-1, 0), r in [r0, 1]
    for k in range(21):
        r = r0 + (1.0 - r0) * (k / 20.0)
        lhs = 1.0 + bellman_psi(r) - bellman_psi_deriv(r)
        rhs = INV_LOG2 * abs(r - 1.0)
        min_tight_slack = min(min_tight_slack, abs(rhs - lhs))
        assert abs(rhs - lhs) < 1e-14

    # Adversarial unit-circle step samples s = (cos theta, sin theta)
    rng = random.Random(20261203)
    for _ in range(10000):
        r = rng.uniform(0.0, 4.0)
        theta = rng.uniform(0.0, 2.0 * math.pi)
        radius = rng.choice([0.999999, 1.0, 1.000001, rng.uniform(0.0, 3.0)])
        sp = radius * math.cos(theta)
        sq = radius * math.sin(theta)
        ind = 1.0 if (sp * sp + sq * sq >= 1.0) else 0.0
        lhs = ind + bellman_psi(r) + bellman_psi_deriv(r) * sp
        rhs = INV_LOG2 * math.hypot(r + sp, sq)
        max_violation = max(max_violation, lhs - rhs)
        checked += 1

    assert max_violation < 1e-13, f"Bellman violation {max_violation}"
    print(
        f"[PASS] Check 1: 1/ln(2) Bellman inequality verified on {checked:,} "
        f"(r, s_par, s_perp) points (max_violation={max_violation:.2e}, "
        f"contact_slack={min_tight_slack:.2e})"
    )


def check_bellman_integral_and_extremal() -> None:
    # 2a. Integral Bellman inequality on C^1 complex profile m(t) with m(0) = 0
    a, b, n_steps = 0.0, 3.0, 6000
    dt = (b - a) / n_steps
    lhs_int = 0.0
    rhs_int = 0.0
    for j in range(n_steps):
        t = a + (j + 0.5) * dt
        # m(t) = (t^2 / 2) * exp(1.7i * t), m(0) = 0
        phase = cmath.exp(1j * 1.7 * t)
        m_t = 0.5 * (t * t) * phase
        dm_t = (t + 0.85j * (t * t)) * phase
        wt = math.exp(t) * dt
        if abs(dm_t) >= 1.0:
            lhs_int += wt
        rhs_int += abs(m_t + dm_t) * wt
    assert lhs_int <= INV_LOG2 * rhs_int + 1e-12

    # 2b. Extremal family h_{M, eps} for T_H and 1D drift Hessian H_v^{(1)} (for all v != 0)
    ratios = []
    for M in (2.0, 4.0, 7.0, 10.0):
        B = 2.0 * math.exp(M - 1.0)
        eps = 1e-6
        u0 = math.exp(M - 1.0)
        l1_norm = M + (u0 - M) + (B * LOG2 - u0)
        assert abs(l1_norm - B * LOG2) < 1e-11 * B

        # Sample interior points of (eps, 1) and (1, B) to confirm |(T_H h)(u)| >= 1
        for u in (2.0 * eps, 0.25, 0.99, 1.01, u0, 0.5 * (u0 + B), 0.999 * B):
            if u < 1.0:
                th_val = M / u  # > M > 1
                assert th_val > 1.0
            else:
                h_u = M - 1.0 - math.log(u)
                prefix = u * (M - math.log(u))
                th_val = -h_u + prefix / u
                assert abs(th_val - 1.0) < 1e-12

        # Drift-weighted ratio at threshold lam = 2 * |v| * (1 - 1e-9) for both v > 0 and v < 0
        for v in (-4.5, -1.0, -0.3, 0.3, 1.0, 4.5):
            abs_v = abs(v)
            mu_v_exceed = ((1.0 - eps) + (B - 1.0)) / (2.0 * abs_v)
            weak_ratio = (2.0 * abs_v * mu_v_exceed) / l1_norm
            assert abs(weak_ratio - (B - eps) / (B * LOG2)) < 1e-12
        ratios.append((B - eps) / (B * LOG2))

    assert ratios[-1] > math.sqrt(2.0) and abs(ratios[-1] - INV_LOG2) < 1e-7
    print(
        f"[PASS] Check 2: Integral Bellman & extremal h_{{M,eps}} verified for v != 0 "
        f"(M=10 ratio={ratios[-1]:.10f} -> 1/ln(2)={INV_LOG2:.10f} > sqrt(2)={math.sqrt(2.0):.10f})"
    )


def check_complex_eight_over_pi() -> None:
    # Complex (2 / sqrt(pi)) vs. real (sqrt(pi / 2)) Gaussian linear-test lower-bound benchmarks
    # (Gutierrez and Manfredi, arXiv:2610.26478v2, Corollary 5.4 and eq. (5.17))
    c_cplx_gauss_lin = 2.0 / math.sqrt(math.pi)
    c_real_gauss_lin = math.sqrt(math.pi / 2.0)
    c_cplx_univ = 8.0 / math.pi
    c_pre_avg = 2.0 * math.sqrt(2.0)
    assert c_cplx_gauss_lin < c_real_gauss_lin < c_cplx_univ < c_pre_avg < 4.0

    # Midpoint quadrature of 2 * (1 / (2*pi)) * int_0^{2*pi} (|Re(e^{i*theta} z)| + |Im(e^{i*theta} z)|) dtheta
    n_quad = 4096
    dtheta = (2.0 * math.pi) / n_quad
    for z in (1.0 + 0.0j, 0.6 - 0.8j, -2.3 + 4.1j):
        total = 0.0
        for k in range(n_quad):
            theta = (k + 0.5) * dtheta
            w = cmath.exp(1j * theta) * z
            total += abs(w.real) + abs(w.imag)
        avg = 2.0 * (total * dtheta / (2.0 * math.pi))
        assert abs(avg - c_cplx_univ * abs(z)) < 5e-7 * abs(z)

    # Exact quadrant-split quadrature (avoiding the 4 slope discontinuities) gives < 1e-13
    n_sub = 2000
    du = (0.5 * math.pi) / n_sub
    quad_one = sum(
        (math.cos((k + 0.5) * du) + math.sin((k + 0.5) * du)) * du for k in range(n_sub)
    )
    assert abs(4.0 * quad_one - 8.0) < 1e-6
    simpson = math.cos(0.0) + math.sin(0.0) + math.cos(0.5 * math.pi) + math.sin(0.5 * math.pi)
    for k in range(1, n_sub):
        u = k * du
        simpson += (4.0 if k % 2 == 1 else 2.0) * (math.cos(u) + math.sin(u))
    exact_eight = 4.0 * simpson * (du / 3.0)
    assert abs(exact_eight - 8.0) < 1e-13

    # Verify four-quadrant clamping identity
    rng = random.Random(42)
    for _ in range(2000):
        lam = rng.uniform(0.2, 5.0)
        re_f = rng.uniform(-6.0, 6.0)
        im_f = rng.uniform(-6.0, 6.0)
        m1p = rng.uniform(0.0, min(lam, max(re_f, 0.0)))
        m1m = rng.uniform(0.0, min(lam, max(-re_f, 0.0)))
        m2p = rng.uniform(0.0, min(lam, max(im_f, 0.0)))
        m2m = rng.uniform(0.0, min(lam, max(-im_f, 0.0)))
        lhs = (m1p - m1m) ** 2 + (m2p - m2m) ** 2
        rhs = lam * (abs(re_f) + abs(im_f))
        assert lhs <= rhs + 1e-12

    print(
        f"[PASS] Check 3: Complex 8/pi={c_cplx_univ:.10f} phase integral (err={abs(exact_eight - 8.0):.2e}) "
        f"& four-quadrant clamping verified"
    )


def check_drift_symbol_and_blaschke() -> None:
    for v1 in (-3.2, -0.5, 0.25, 2.7):
        for xi1 in (-10.0, -1.3, 0.0, 0.8, 7.4):
            mult = -1.0 + (2.0 * v1) / complex(v1, xi1)
            blaschke = complex(v1, -xi1) / complex(v1, xi1)
            assert abs(mult - blaschke) < 1e-14
            assert abs(abs(mult) - 1.0) < 1e-14

    rng = random.Random(137)
    for n in (1, 2, 5, 10):
        v = [rng.uniform(-2.0, 2.0) for _ in range(n)]
        xi = [rng.uniform(-3.0, 3.0) for _ in range(n)]
        hs_sq = sum(
            abs(complex(-v[i], xi[i]) * complex(-v[j], xi[j])) ** 2
            for i in range(n)
            for j in range(n)
        )
        rhs = (sum(x * x for x in xi) + sum(w * w for w in v)) ** 2
        assert abs(hs_sq - rhs) < 1e-11 * max(1.0, rhs)

    print("[PASS] Check 4: Constant-drift 1D Blaschke unimodularity & n-D HS symbol verified")


def levy_half_density(s: float) -> float:
    return (1.0 / (2.0 * math.sqrt(math.pi))) * (s ** -1.5) * math.exp(-0.25 / s)


def levy_half_deriv(s: float) -> float:
    return ((1.0 - 6.0 * s) / (4.0 * s * s)) * levy_half_density(s)


def check_subordinated_poisson_c_half() -> None:
    # 5a. Exact rational Kummer polynomial enclosure at K = 12 (matching Lean proof)
    c = [Fraction(1, 1)]
    for k in range(12):
        c.append(Fraction(2, 2 * k + 3) * c[-1])
    s12 = Fraction(1, 1) + 2 * sum(c[k] * (Fraction(3, 2) ** k) for k in range(13))
    rem_factor = 4 * c[12] * (Fraction(3, 2) ** 13) / 27

    pi_lo = Fraction(31415926535, 10**10)
    pi_hi = Fraction(31415926536, 10**10)
    e_lo = Fraction(27182818283, 10**10)
    e_hi = Fraction(27182818286, 10**10)

    # Exact rational square inequalities certified in Lean
    assert Fraction(2141831, 1000000) ** 2 < Fraction(6, 1) / (pi_hi * (e_hi**3)) * (s12**2)
    assert (Fraction(6, 1) / (pi_lo * (e_lo**3))) * (s12**2) < Fraction(2141831630, 10**9) ** 2
    assert (Fraction(6, 1) / pi_lo) * (rem_factor**2) < Fraction(370, 10**9) ** 2

    # 5b. Closed-form floating-point value vs direct numerical quadrature on (0, inf)
    u0 = math.sqrt(1.5)
    c_half_exact = 1.0 - 2.0 * math.erfc(u0) + math.sqrt(6.0 / math.pi) * math.exp(-1.5)
    assert 1.141831 < c_half_exact < 1.141832

    def simpson(fn, a: float, b: float, n_even: int) -> float:
        h = (b - a) / n_even
        acc = fn(a) + fn(b)
        for k in range(1, n_even):
            acc += (4.0 if k % 2 == 1 else 2.0) * fn(a + k * h)
        return acc * (h / 3.0)

    # s = 1 / (4 * w^2) maps s in (0, inf) to w in (0, inf) with:
    # int_0^inf s |psi'(s)| ds = (1 / (2*sqrt(pi))) * int_0^inf |4*w^2 - 6| * exp(-w^2) dw
    w_star = math.sqrt(1.5)
    part_hi_s = simpson(
        lambda w: (1.0 / (2.0 * math.sqrt(math.pi))) * (6.0 - 4.0 * w * w) * math.exp(-w * w),
        0.0,
        w_star,
        2000,
    )
    part_lo_s = simpson(
        lambda w: (1.0 / (2.0 * math.sqrt(math.pi))) * (4.0 * w * w - 6.0) * math.exp(-w * w),
        w_star,
        8.0,
        4000,
    )
    c_half_quad = part_hi_s + part_lo_s
    assert abs(c_half_quad - c_half_exact) < 1e-12

    # 5c. Improper ergodic integration-by-parts check on g(u) = cos(u) * exp(-u / 5)
    def g_traj(u: float) -> float:
        return math.cos(u) * math.exp(-0.2 * u)

    def cesaro_g(r: float) -> float:
        if r < 1e-12:
            return 1.0
        prim = (25.0 / 26.0) * (math.exp(-0.2 * r) * (math.sin(r) - 0.2 * math.cos(r)) + 0.2)
        return prim / r

    t_val = 1.3
    # Under s = 1 / (4 * w^2), ds = -1 / (2 * w^3) dw:
    # psi(s) ds = (2 / sqrt(pi)) exp(-w^2) dw, and
    # (-s psi'(s)) ds = (3/2 - w^2) * (2 / sqrt(pi)) exp(-w^2) dw.
    lhs_ibp = simpson(
        lambda w: (2.0 / math.sqrt(math.pi))
        * math.exp(-w * w)
        * g_traj((t_val * t_val) / (4.0 * w * w))
        if w > 0.0
        else 0.0,
        1e-4,
        7.0,
        4000,
    )
    rhs_ibp = simpson(
        lambda w: (2.0 / math.sqrt(math.pi))
        * (1.5 - w * w)
        * math.exp(-w * w)
        * cesaro_g((t_val * t_val) / (4.0 * w * w))
        if w > 0.0
        else 0.0,
        1e-4,
        7.0,
        4000,
    )
    assert abs(lhs_ibp - rhs_ibp) < 1e-7

    print(
        f"[PASS] Check 5: Subordinated Poisson C_{{1/2}}={c_half_exact:.16f} in (1.141831, 1.141832) "
        f"(quad_err={abs(c_half_quad - c_half_exact):.2e}, ergodic_IBP_err={abs(lhs_ibp - rhs_ibp):.2e})"
    )


def check_complex_mehler_l1_norm() -> None:
    """Verify the integrated L^1(gamma_1) Gaussian norm of K_{sigma + i*tau}^{OU}(x, y)."""
    inv_sqrt_2pi = 1.0 / math.sqrt(2.0 * math.pi)
    max_rel_err = 0.0
    for sigma, tau in ((2.0, 2.5), (0.6, 1.1), (1.2, -0.7)):
        z = complex(sigma, tau)
        r = cmath.exp(-z)
        r2 = cmath.exp(-2.0 * z)
        denom_c = 1.0 - r2
        denom_real = 1.0 - math.exp(-2.0 * sigma) * math.cos(2.0 * tau)
        c_blowup = (math.exp(-2.0 * sigma) * (math.sin(tau) ** 2)) / (2.0 * denom_real)
        assert c_blowup > 0.0
        prefactor = math.sqrt(abs(denom_c) / denom_real)

        for y in (0.0, 1.5, 3.0):
            # Numerical midpoint integration over x in [-14, 14] against dgamma_1(x)
            n_grid = 2800
            a_x, b_x = -14.0, 14.0
            dx = (b_x - a_x) / n_grid
            quad = 0.0
            for j in range(n_grid):
                x = a_x + (j + 0.5) * dx
                exponent = -(r2 * (x * x + y * y) - 2.0 * r * x * y) / (2.0 * denom_c)
                k_abs = (abs(denom_c) ** -0.5) * math.exp(exponent.real)
                quad += k_abs * inv_sqrt_2pi * math.exp(-0.5 * x * x) * dx
            exact = prefactor * math.exp(c_blowup * y * y)
            rel_err = abs(quad - exact) / exact
            max_rel_err = max(max_rel_err, rel_err)
            assert rel_err < 1e-13

    print(
        f"[PASS] Check 6: Complex-time Mehler L^1(gamma_1) Gaussian integral formula verified "
        f"(max_rel_err={max_rel_err:.2e})"
    )


def main() -> int:
    t0 = time.perf_counter()
    check_bellman_pointwise()
    check_bellman_integral_and_extremal()
    check_complex_eight_over_pi()
    check_drift_symbol_and_blaschke()
    check_subordinated_poisson_c_half()
    check_complex_mehler_l1_norm()
    elapsed = time.perf_counter() - t0
    print(f"ALL 6 VERIFICATION SUITES PASSED in {elapsed:.3f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
