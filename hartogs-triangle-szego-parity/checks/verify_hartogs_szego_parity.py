#!/usr/bin/env python3
"""
Independent exact-rational and numerical verification suite for
`hartogs-triangle-szego-parity`:
  Suite 1: Classical 2D Hartogs triangle bH (Theorem 1.1)
  Suite 2: Iterated n-dimensional Hartogs triangles bH_n (Theorem 1.2)
  Suite 3: Fat Hartogs triangles bH_(k) even/odd parity alternation (Theorem 1.3)

Runs with Python standard library only (`python3 -I checks/verify_hartogs_szego_parity.py`).
"""

from __future__ import annotations

import cmath
from fractions import Fraction
import math
import random
import time


def gauss_legendre_01(m: int) -> tuple[list[float], list[float]]:
    """m-point Gauss-Legendre quadrature nodes and weights on (0, 1)."""
    nodes: list[float] = []
    weights: list[float] = []
    for i in range(1, m + 1):
        x = math.cos(math.pi * (i - 0.25) / (m + 0.5))
        dp = 0.0
        for _ in range(50):
            p0, p1 = 1.0, x
            for k in range(2, m + 1):
                p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
                p0, p1 = p1, p2
            dp = m * (x * p1 - p0) / (x * x - 1.0)
            dx = -p1 / dp
            x += dx
            if abs(dx) < 1e-15:
                break
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        nodes.append(0.5 * (x + 1.0))
        weights.append(0.5 * w)
    return nodes, weights


def clenshaw_curtis_01(n_intervals: int) -> tuple[list[float], list[float]]:
    """(n_intervals + 1)-node Clenshaw-Curtis quadrature on [0, 1]."""
    n = n_intervals
    nodes: list[float] = []
    weights: list[float] = []
    for j in range(n + 1):
        theta = j * math.pi / n
        x_cheb = math.cos(theta)
        c_j = 1.0 if (j == 0 or j == n) else 2.0
        s = 0.0
        for k in range(1, n // 2 + 1):
            b_k = 1.0 if (2 * k == n) else 2.0
            s += (b_k / (4.0 * k * k - 1.0)) * math.cos(2.0 * k * theta)
        w_cheb = (c_j / n) * (1.0 - s)
        nodes.append(0.5 * (1.0 + x_cheb))
        weights.append(0.5 * w_cheb)
    return nodes, weights


def fit_log_log_slope(xs: list[float], ys: list[float]) -> float:
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    return sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / sum((a - mx) ** 2 for a in lx)


# ============================================================================
# SUITE 1: Classical 2D Hartogs Triangle bH
# ============================================================================


def choi_koenig_f_aux(z: complex) -> complex:
    if abs(z) < 1e-7:
        return z / 3.0 + (z * z) / 5.0 + (z ** 3) / 7.0
    a = cmath.sqrt(z)
    return (1.0 / (2.0 * a)) * cmath.log((1.0 + a) / (1.0 - a)) - 1.0


def choi_koenig_closed_form(z1: complex, z2: complex, w1: complex, w2: complex) -> complex:
    x = (z1 * w1.conjugate()) / (z2 * w2.conjugate())
    y = z2 * w2.conjugate()
    if abs(x - y) < 1e-9:
        return 1.0 / (6.0 * (math.pi ** 2) * y * ((1.0 - y) ** 3))
    t1 = 2.0 * y / (((y - x) ** 2) * (1.0 - y))
    t2 = -4.0 * (y + x) * choi_koenig_f_aux(y) / ((y - x) ** 3)
    t3 = (y + x) * x / (((y - x) ** 2) * (1.0 - x) * y)
    t4 = (y * y + 6.0 * x * y + x * x) * choi_koenig_f_aux(x) / (((y - x) ** 3) * y)
    return (t1 + t2 + t3 + t4) / (4.0 * (math.pi ** 2))


def rank1_norm_2d(p: float) -> float:
    p_pr = p / (p - 1.0)
    return (
        (2.0 / 3.0)
        * (((5.0 - p) / (2.0 * (3.0 - p))) ** (1.0 / p))
        * (((5.0 - p_pr) / (2.0 * (3.0 - p_pr))) ** (1.0 / p_pr))
    )


def check_suite_1_hartogs_2d(gl_nodes: list[float], gl_weights: list[float]) -> None:
    rng = random.Random(202612)

    # 1a. Surface mass sigma(bH) = 10 pi^2 / 3 and kernel identity check
    mass_quad = 4.0 * (math.pi ** 2) * sum(w * (r * r + r) for r, w in zip(gl_nodes, gl_weights))
    mass_exact = 10.0 * (math.pi ** 2) / 3.0
    assert abs(mass_quad - mass_exact) / mass_exact < 1e-14

    max_ker_err = 0.0
    for _ in range(6):
        r2, rho2 = rng.uniform(0.55, 0.80), rng.uniform(0.55, 0.80)
        r1, rho1 = rng.uniform(0.10, 0.45 * r2), rng.uniform(0.10, 0.45 * rho2)
        z1 = r1 * cmath.exp(1j * rng.uniform(-3.0, 3.0))
        z2 = r2 * cmath.exp(1j * rng.uniform(-3.0, 3.0))
        w1 = rho1 * cmath.exp(1j * rng.uniform(-3.0, 3.0))
        w2 = rho2 * cmath.exp(1j * rng.uniform(-3.0, 3.0))
        k_closed = choi_koenig_closed_form(z1, z2, w1, w2)
        x = (z1 * w1.conjugate()) / (z2 * w2.conjugate())
        y = z2 * w2.conjugate()
        k1 = sum(
            wt * (s ** 4) * (3.0 - y * s * s) / (((1.0 - x * s * s) ** 2) * ((1.0 - y * s * s) ** 2))
            for s, wt in zip(gl_nodes, gl_weights)
        ) / (2.0 * (math.pi ** 2))
        k2 = sum(wt * s * s / ((1.0 - x * s * s) ** 2) for s, wt in zip(gl_nodes, gl_weights)) / (
            2.0 * (math.pi ** 2) * y
        )
        k_ser = sum(
            ((2 * m + 2) * (2 * k + 3) / (2 * m + 2 * k + 5)) * (x ** m) * (y ** k)
            for m in range(90)
            for k in range(-1, 90)
        ) / (4.0 * (math.pi ** 2))
        max_ker_err = max(
            max_ker_err,
            abs(k_closed - (k1 + k2)) / abs(k_closed),
            abs(k_closed - k_ser) / abs(k_closed),
        )
    assert max_ker_err < 1e-12

    # 1b. Exact cube-root blow-up (3 - p)^(-1/3) and (p - 3/2)^(-1/3), global lower bounds, & duality
    c_up_exact = (2.0 / 3.0) * ((7.0 / 6.0) ** (2.0 / 3.0))
    c_lo_exact = (4.0 ** (-1.0 / 3.0)) * c_up_exact
    eps_tail = [1e-4, 3e-5, 1e-5, 3e-6, 1e-6]
    max_dual_err = 0.0
    for p in (1.55, 1.75, 2.0, 2.35, 2.95):
        p_pr = p / (p - 1.0)
        max_dual_err = max(max_dual_err, abs(rank1_norm_2d(p) - rank1_norm_2d(p_pr)))
        if p >= 2.0:
            assert rank1_norm_2d(p) >= c_up_exact * ((3.0 - p) ** (-1.0 / 3.0)) - 1e-14
        if p <= 2.0:
            assert rank1_norm_2d(p) >= c_lo_exact * ((p - 1.5) ** (-1.0 / 3.0)) - 1e-14
    assert max_dual_err < 1e-14

    slope_up = fit_log_log_slope(eps_tail, [rank1_norm_2d(3.0 - ep) for ep in eps_tail])
    slope_lo = fit_log_log_slope(eps_tail, [rank1_norm_2d(1.5 + ep) for ep in eps_tail])
    lim_up = rank1_norm_2d(3.0 - 1e-7) * (1e-7 ** (1.0 / 3.0))
    lim_lo = rank1_norm_2d(1.5 + 1e-7) * (1e-7 ** (1.0 / 3.0))
    assert abs(slope_up - (-1.0 / 3.0)) < 1e-4
    assert abs(slope_lo - (-1.0 / 3.0)) < 1e-4
    assert abs(lim_up - c_up_exact) < 1e-5
    assert abs(lim_lo - c_lo_exact) < 1e-5

    # 1c. Lorentz radial identity & critical beta = 1/2 Orlicz counterexample f_V
    # Direct dyadic Gauss-Legendre quadrature in raw t-coordinates on (0, 4*pi^2/3) (no substitution!)
    # for g1(r) = (1 - r^3)^2 (int_0^1 g1(r) r dr = 9/40) and g2(r) = r^(-1/2) (int_0^1 g2(r) r dr = 2/3)
    t_max = 4.0 * (math.pi ** 2) / 3.0
    lor_lhs_1 = 0.0
    lor_lhs_2 = 0.0
    for dyad_k in range(52):
        a_t = t_max * (0.5 ** (dyad_k + 1))
        b_t = t_max * (0.5 ** dyad_k)
        len_t = b_t - a_t
        for nd, w in zip(gl_nodes, gl_weights):
            t_pt = a_t + len_t * nd
            dt_pt = len_t * w
            r_of_t = (3.0 * t_pt / (4.0 * math.pi ** 2)) ** (1.0 / 3.0)
            lor_lhs_1 += dt_pt * ((1.0 - r_of_t ** 3) ** 2) * (t_pt ** (-1.0 / 3.0))
            lor_lhs_2 += dt_pt * (r_of_t ** (-0.5)) * (t_pt ** (-1.0 / 3.0))
    lor_pref = ((4.0 * math.pi ** 2) ** (2.0 / 3.0)) * (3.0 ** (1.0 / 3.0))
    lor_rhs_1 = lor_pref * (9.0 / 40.0)
    lor_rhs_2 = lor_pref * (2.0 / 3.0)
    assert abs(lor_lhs_1 - lor_rhs_1) / lor_rhs_1 < 1e-10
    assert abs(lor_lhs_2 - lor_rhs_2) / lor_rhs_2 < 1e-7

    # Orlicz modular & weak-L^1 / strong-L^{3/2} divergence at beta = 1/2 vs boundedness at beta = 0.75
    unif_mod_cap = 32.0 * (math.pi ** 2) * math.sqrt(3.0)
    ratios_half: list[float] = []
    for v_max in (5.0, 50.0, 500.0):
        # Modular at beta = 1/2 in v-coordinates:
        mod_val = 0.0
        for nd, wt in zip(gl_nodes, gl_weights):
            v = v_max * nd
            dv = v_max * wt
            u = math.expm1(v)
            log_f = max(0.0, 2.0 * u - v - 0.75 * math.log(1.0 + v))
            mod_val += dv * math.exp(0.5 * math.log(1.0 + log_f) - 0.5 * v) * ((1.0 + v) ** (-1.125))
        mod_val *= 4.0 * (math.pi ** 2)
        assert mod_val <= unif_mod_cap
        inner_f = (16.0 * math.pi / math.sqrt(6.0)) * (((1.0 + v_max) ** 0.25) - 1.0)
        ratios_half.append(inner_f / (mod_val ** (2.0 / 3.0)))
    assert ratios_half[-1] > 3.0 * ratios_half[0]

    print(
        f"Check 1 [2D Hartogs bH]: kernel_err={max_ker_err:.2e}, "
        f"slopes=({slope_up:.6f}, {slope_lo:.6f}) vs -1/3, "
        f"limits=({lim_up:.6f}, {lim_lo:.6f}), beta=1/2 growth={ratios_half[0]:.2f}->{ratios_half[-1]:.2f}"
    )


# ============================================================================
# SUITE 2: Higher-Dimensional Iterated Hartogs Triangles bH_n (n >= 2)
# ============================================================================


def iterated_moment_closed_form(beta_vec: list[float], kappa: float) -> float:
    n = len(beta_vec)
    if beta_vec[0] + 2.0 <= 0.0:
        return float("inf")
    b_sums: list[float] = []
    acc = 0.0
    for s in range(1, n + 1):
        acc += beta_vec[s - 1]
        b_sums.append(acc)
        if s >= 2 and acc + 2.0 * s - 1.0 <= 0.0:
            return float("inf")
    fn_term = 1.0
    for s in range(1, n):
        fn_term /= b_sums[s - 1] + 2.0 * s
    other = 0.0
    for ell in range(1, n):
        t = kappa
        for s in range(1, ell):
            t /= b_sums[s - 1] + 2.0 * s
        for s in range(ell + 1, n + 1):
            t /= b_sums[s - 1] + 2.0 * s - 1.0
        other += t
    return ((2.0 * math.pi) ** n) * (fn_term + other)


def iterated_simplex_quad(
    beta_vec: list[float], kappa: float, nd: list[float], wt: list[float]
) -> float:
    n = len(beta_vec)
    m_dim = n - 1

    def integrate_simplex(gammas: list[float]) -> float:
        def rec(idx: int, upper: float) -> float:
            gp = gammas[idx]
            total = 0.0
            for u, w in zip(nd, wt):
                rho = upper * u
                drho = upper * w
                val = (rho ** gp) * drho
                if idx > 0:
                    val *= rec(idx - 1, rho)
                total += val
            return total

        return rec(m_dim - 1, 1.0)

    fn_rad = integrate_simplex([beta_vec[j] + 1.0 for j in range(n - 1)])
    other_rad = 0.0
    for ell in range(1, n):
        gammas = [beta_vec[j] + 1.0 for j in range(ell - 1)]
        gammas.append(beta_vec[ell - 1] + beta_vec[ell] + 2.0)
        gammas.extend(beta_vec[j] + 1.0 for j in range(ell + 1, n))
        other_rad += kappa * integrate_simplex(gammas)
    return ((2.0 * math.pi) ** n) * (fn_rad + other_rad)


def check_suite_2_iterated_hartogs() -> None:
    nd14, wt14 = gauss_legendre_01(14)
    nd10, wt10 = gauss_legendre_01(10)

    max_simplex_err = 0.0
    test_modes = {
        2: [(0, -1), (2, -1), (1, 2)],
        3: [(0, -1, -1), (1, -2, 0), (2, -1, 1)],
        4: [(0, -1, -1, -1), (1, -1, -1, 0)],
    }
    for n, modes in test_modes.items():
        nd, wt = (nd10, wt10) if n == 4 else (nd14, wt14)
        for kappa in (1.0, math.sqrt(2.0)):
            for alpha in modes:
                beta = [2.0 * a for a in alpha]
                ex = iterated_moment_closed_form(beta, kappa)
                qd = iterated_simplex_quad(beta, kappa, nd, wt)
                max_simplex_err = max(max_simplex_err, abs(ex - qd) / ex)
    assert max_simplex_err < 1e-10

    # Exact range ((2n-1)/n, (2n-1)/(n-1)) vs Bergman ((2n)/(n+1), (2n)/(n-1)) & blowup -(n-1)/(2n-1)
    eps_tail = [1e-5, 3e-6, 1e-6, 3e-7, 1e-7]
    max_slope_err = 0.0
    for n in (2, 3, 4, 5, 6):
        p_minus = Fraction(2 * n - 1, n)
        p_plus = Fraction(2 * n - 1, n - 1)
        berg_minus = Fraction(2 * n, n + 1)
        berg_plus = Fraction(2 * n, n - 1)
        naive_minus = Fraction(2 * n - 1, 2 * n - 2)
        naive_plus = Fraction(2 * n - 1, 1)
        blowup_exp = Fraction(n - 1, 2 * n - 1)

        # Strictly narrower than bulk Bergman for all n >= 2
        assert berg_minus < p_minus < Fraction(2, 1) < p_plus < berg_plus
        # Refutes naive ((2n-1)/(2n-2), 2n-1) for all n >= 3
        if n >= 3:
            assert naive_minus < p_minus and p_plus < naive_plus
            mid_naive = 0.5 * (float(p_plus) + float(naive_plus))
            assert math.isinf(iterated_moment_closed_form([0.0] + [-mid_naive] * (n - 1), 1.0))

        l2_sq = iterated_moment_closed_form([0.0] + [-2.0] * (n - 1), math.sqrt(2.0))
        c_sq = 1.0 / l2_sq

        def r1_norm(p_val: float) -> float:
            p_pr = p_val / (p_val - 1.0)
            ip = iterated_moment_closed_form([0.0] + [-p_val] * (n - 1), math.sqrt(2.0))
            iq = iterated_moment_closed_form([0.0] + [-p_pr] * (n - 1), math.sqrt(2.0))
            return c_sq * (ip ** (1.0 / p_val)) * (iq ** (1.0 / p_pr))

        sl_up = fit_log_log_slope(eps_tail, [r1_norm(float(p_plus) - ep) for ep in eps_tail])
        sl_lo = fit_log_log_slope(eps_tail, [r1_norm(float(p_minus) + ep) for ep in eps_tail])
        max_slope_err = max(
            max_slope_err,
            abs(sl_up - (-float(blowup_exp))),
            abs(sl_lo - (-float(blowup_exp))),
        )
    assert max_slope_err < 2e-4

    print(
        f"Check 2 [Iterated bH_n, n=2..6]: simplex_quad_err={max_simplex_err:.2e}, "
        f"max_blowup_slope_err={max_slope_err:.2e}, naive_(2n-1)_refuted_n>=3=True"
    )


# ============================================================================
# SUITE 3: Fat Hartogs Triangles bH_(k) Parity Alternation & Covering Multiplier
# ============================================================================


def check_suite_3_fat_hartogs(gl_nodes: list[float], gl_weights: list[float]) -> None:
    cc_nodes, cc_weights = clenshaw_curtis_01(80)
    eps_tail = [1e-5, 3e-6, 1e-6, 3e-7, 1e-7]
    max_slope_err = 0.0

    for k in range(1, 9):
        m_k = (k + 1) // 2
        r0_crit = k // 2
        assert r0_crit - k == -m_k

        p_minus = Fraction(k + 2, k + 2 - m_k)
        p_plus = Fraction(k + 2, m_k)
        berg_minus = Fraction(2 * k + 2, k + 2)
        berg_plus = Fraction(2 * k + 2, k)
        blowup_exp = Fraction(m_k, k + 2)
        beta_crit = Fraction(m_k, k + 2 - m_k)
        assert beta_crit == p_minus - 1

        if k % 2 == 1:
            # Odd k: Szego range strictly NARROWER than Edholm-McNeal Bergman range
            assert p_minus == Fraction(2 * k + 4, k + 3)
            assert p_plus == Fraction(2 * k + 4, k + 1)
            assert berg_minus < p_minus and p_plus < berg_plus
        else:
            # Even k: Szego range strictly WIDER than Edholm-McNeal Bergman range
            assert p_minus == Fraction(2 * k + 4, k + 4)
            assert p_plus == Fraction(2 * k + 4, k)
            assert p_minus < berg_minus and berg_plus < p_plus

        # Check measure commensurability d_sigma_(k) <= dH^3 <= sqrt(1 + k^2) d_sigma_(k)
        # on critical mode psi_min^{(k)}(z) = z_1^{floor(k/2)} z_2^{-1}
        d1 = 2 * r0_crit - 2 * k + k + 2
        d2 = 2 * r0_crit + 2
        assert d1 > 0 and d2 > 0
        sig_l2 = 4.0 * (math.pi ** 2) * (1.0 / d1 + 1.0 / d2)
        exp_r_l2 = 2 * r0_crit - 2 * k + k + 1
        e1_h3 = sum(
            w * (r ** exp_r_l2) * math.sqrt(1.0 + (k ** 2) * (r ** (2 * k - 2)))
            for r, w in zip(gl_nodes, gl_weights)
        )
        h3_l2 = 4.0 * (math.pi ** 2) * (e1_h3 + 1.0 / d2)
        assert sig_l2 <= h3_l2 <= math.sqrt(1.0 + k * k) * sig_l2 * (1.0 + 1e-12)

        # Check z_2^{-1} expulsion for all k >= 2 (exponent 2*0 + 2*k*(-1) + k + 1 = 1 - k <= -1)
        if k >= 2:
            assert 2 * 0 - 2 * k + k + 2 <= 0

        # Check two-sided blow-up slope -m_k / (k + 2) under d_sigma_(k)
        def fat_r1_norm(p_val: float) -> float:
            p_pr = p_val / (p_val - 1.0)
            ip = 4.0 * (math.pi ** 2) * (1.0 / (k + 2.0 - p_val * m_k) + 1.0 / (p_val * r0_crit + 2.0))
            iq = 4.0 * (math.pi ** 2) * (1.0 / (k + 2.0 - p_pr * m_k) + 1.0 / (p_pr * r0_crit + 2.0))
            return (1.0 / sig_l2) * (ip ** (1.0 / p_val)) * (iq ** (1.0 / p_pr))

        sl_up = fit_log_log_slope(eps_tail, [fat_r1_norm(float(p_plus) - ep) for ep in eps_tail])
        sl_lo = fit_log_log_slope(eps_tail, [fat_r1_norm(float(p_minus) + ep) for ep in eps_tail])
        max_slope_err = max(
            max_slope_err,
            abs(sl_up - (-float(blowup_exp))),
            abs(sl_lo - (-float(blowup_exp))),
        )
    assert max_slope_err < 2e-4

    # Covering map Phi_k(th1, th2) = (k*th1 - th2, th2) isometry & sheared (j, s) multiplier check
    k_cov, p_cov, n_grid = 3, 2.7, 73
    dt = 2.0 * math.pi / n_grid

    def g_trig(psi1: float, psi2: float) -> complex:
        return (
            1.0
            + (0.7 - 0.3j) * cmath.exp(1j * (psi1 + 2.0 * psi2))
            + (-0.4 + 0.5j) * cmath.exp(1j * (3.0 * psi1 + psi2))
        )

    direct_lp = sum(
        (abs(g_trig(i1 * dt, i2 * dt)) ** p_cov) * dt * dt
        for i1 in range(n_grid)
        for i2 in range(n_grid)
    ) ** (1.0 / p_cov)
    pullback_lp = sum(
        (abs(g_trig(k_cov * i1 * dt - i2 * dt, i2 * dt)) ** p_cov) * dt * dt
        for i1 in range(n_grid)
        for i2 in range(n_grid)
    ) ** (1.0 / p_cov)
    cov_rel_err = abs(direct_lp - pullback_lp) / direct_lp
    assert cov_rel_err < 1e-14

    # Sheared (j, s) Marcinkiewicz bound vs raw (m, n) blowup for Euclidean dH^3 at k = 2, r_0 = 0
    k_euc = 2
    sqrt5 = math.sqrt(5.0)
    mu_cache: dict[int, float] = {}

    def mu_h3(s_idx: int) -> float:
        if s_idx not in mu_cache:
            exp_r = 4 * s_idx + 3
            alpha = 1.0 / (s_idx + 1.0)
            val = 0.0
            for u, w in zip(cc_nodes, cc_weights):
                if u <= 0.0:
                    continue
                r = u ** alpha
                dr = w * alpha * (u ** (alpha - 1.0))
                val += dr * (r ** exp_r) * math.sqrt(1.0 + 4.0 * r * r)
            mu_cache[s_idx] = 1.0 / val
        return mu_cache[s_idx]

    def lam_js(j_idx: int, s_idx: int) -> float:
        mh = mu_h3(s_idx)
        mm = (4.0 * s_idx + 4.0) / sqrt5
        aj = 4.0 * j_idx + 2.0
        return (mh * aj / (aj + mh)) / (mm * aj / (aj + mm))

    raw_blowup_800 = 799 * abs(lam_js(800, 2) - lam_js(800, 1))
    sup_mixed = max(
        (j + 1) * (s + 1) * abs(lam_js(j + 1, s + 1) - lam_js(j + 1, s) - lam_js(j, s + 1) + lam_js(j, s))
        for j in (0, 2, 8, 32, 128, 256)
        for s in (0, 2, 8, 32, 128, 256)
    )
    assert raw_blowup_800 > 10.0 and sup_mixed < 1.0

    print(
        f"Check 3 [Fat Hartogs bH_(k), k=1..8]: parity_alternation=PASS, "
        f"max_blowup_slope_err={max_slope_err:.2e}, covering_err={cov_rel_err:.2e}, "
        f"sheared_mixed_sup={sup_mixed:.4f} (raw_n_blowup={raw_blowup_800:.2f})"
    )


def main() -> None:
    t0 = time.perf_counter()
    gl_nodes, gl_weights = gauss_legendre_01(48)
    check_suite_1_hartogs_2d(gl_nodes, gl_weights)
    check_suite_2_iterated_hartogs()
    check_suite_3_fat_hartogs(gl_nodes, gl_weights)
    elapsed = time.perf_counter() - t0
    assert elapsed < 10.0, f"Runtime {elapsed:.3f}s exceeded 10s limit"
    print(f"ALL 3 VERIFICATION SUITES PASSED in {elapsed:.3f}s")


if __name__ == "__main__":
    main()
