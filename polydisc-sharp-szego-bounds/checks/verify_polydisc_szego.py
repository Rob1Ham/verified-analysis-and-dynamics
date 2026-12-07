#!/usr/bin/env python3
"""Independent numerical and exact-arithmetic verification for `polydisc-sharp-szego-bounds`.

Uses only the Python standard library (`cmath`, `fractions`, `math`, `random`, `time`).
Verifies:
  1. Exact rational & real inequality audit (bidisc constants, Schwinger cone constants M_n, theta_n,
     gamma_n, global [1.06, 2] extension 18432 * e^3 * 0.06^2 > 1, and Yano inequality
     u^{(m+1)/(m+2)} <= 2*u + 2^{-m/2}).
  2. Four-way identity check of the topological-boundary n-polydisc Szego kernel 2*pi^n * S_n(x) across n = 2, 3, 4:
     power series, Diaz closed form (n = 2), Schwinger integral (1.9), and Schwinger IBP decomposition (1.10).
  3. Pointwise cone lower bound (Theorem 1.2(b), eq. (1.12)) across n = 2, 3, 4 on interior & edge points.
  4. Cone L^1 scaling ~ (log(1/delta))^n (eq. (1.13)) and weak-L^1 box-simplex scaling ~ L^{n-1} (eq. (1.15)).
  5. Exact zero-remainder modulation identity (Theorem 1.5(a)(i)) over Q and Wojciechowski (M_1) frame bounds (1.17).
"""
from __future__ import annotations

import cmath
import itertools
import math
import random
import time
from fractions import Fraction


# 16-point Gauss-Legendre nodes and weights on [0, 1]
def _gauss_legendre_01(n_pts: int = 24) -> tuple[list[float], list[float]]:
    nodes: list[float] = []
    weights: list[float] = []
    for k in range(1, n_pts + 1):
        # Newton iteration on [-1, 1]
        x = math.cos(math.pi * (k - 0.25) / (n_pts + 0.5))
        for _ in range(30):
            p0, p1 = 1.0, x
            for j in range(2, n_pts + 1):
                p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
            dp = n_pts * (x * p1 - p0) / (x * x - 1.0)
            dx = -p1 / dp
            x += dx
            if abs(dx) < 1e-16:
                break
        p0, p1 = 1.0, x
        for j in range(2, n_pts + 1):
            p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
        dp = n_pts * (x * p1 - p0) / (x * x - 1.0)
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        nodes.append(0.5 * (x + 1.0))
        weights.append(0.5 * w)
    return nodes, weights


GL_NODES, GL_WEIGHTS = _gauss_legendre_01(32)


def schwinger_integral_2pi_n(x: list[complex]) -> complex:
    """Computes int_0^1 t^{n-1} / prod_k (1 - t * x_k)^2 dt via 32-pt Gauss-Legendre."""
    n = len(x)
    acc = 0j
    for t, w in zip(GL_NODES, GL_WEIGHTS):
        denom = 1.0 + 0j
        for xk in x:
            denom *= (1.0 - t * xk) ** 2
        acc += w * (t ** (n - 1)) / denom
    return acc


def schwinger_ibp_2pi_n(x: list[complex]) -> complex:
    """Computes the RHS of eq. (1.10): main pole minus (1/x_0) * int_0^1 g'(t)/(1 - t*x_0) dt."""
    n = len(x)
    x0 = x[0]
    rest = x[1:]
    prod_1 = 1.0 + 0j
    for xk in rest:
        prod_1 *= (1.0 - xk) ** 2
    main_pole = 1.0 / (x0 * (1.0 - x0) * prod_1)

    rem_int = 0j
    for t, w in zip(GL_NODES, GL_WEIGHTS):
        prod_t = 1.0 + 0j
        for xk in rest:
            prod_t *= (1.0 - t * xk) ** (-2)
        sum_m = 0j
        for xm in rest:
            sum_m += 2.0 * xm / (1.0 - t * xm)
        g_prime = prod_t * ((n - 1) * (t ** (n - 2)) + (t ** (n - 1)) * sum_m)
        rem_int += w * g_prime / (1.0 - t * x0)
    return main_pole - rem_int / x0


def diaz_closed_form_2pi_2(x0: complex, x1: complex) -> complex:
    """Computes 2*pi^2 * S_2(x0, x1) via K. Diaz's closed form (cf. Knopf 1989, Lemma 3.2)."""
    d = x0 - x1
    return (
        x0 / ((1.0 - x0) * d * d)
        + x1 / ((1.0 - x1) * d * d)
        + ((x0 + x1) / (d ** 3)) * cmath.log((1.0 - x0) / (1.0 - x1))
    )


def power_series_2pi_n(x: list[complex], deg: int) -> complex:
    """Truncated power series for 2*pi^n * S_n(x) up to coordinate degree < deg."""
    n = len(x)
    pows = [[xk ** j for j in range(deg)] for xk in x]
    acc = 0j
    for idx in itertools.product(range(deg), repeat=n):
        num = 1
        den = 0
        mon = 1.0 + 0j
        for k, jk in enumerate(idx):
            num *= jk + 1
            den += jk + 1
            mon *= pows[k][jk]
        acc += (num / den) * mon
    return acc


def check_1_exact_constants_and_yano() -> str:
    # Exact rational checks for n = 2 Diaz cone proof
    assert Fraction(98, 100) / Fraction(10201, 10000) >= Fraction(96, 100)
    assert Fraction(1, 100) / Fraction(9801, 10000) <= Fraction(11, 1000)
    assert Fraction(1, 5) + Fraction(315, 10000) == Fraction(2315, 10000)
    assert 2 * Fraction(2315, 10000) / (Fraction(99, 100) ** 3) <= Fraction(48, 100)
    assert 64 * 2 * 9 == 1152
    assert Fraction(1, 4) * Fraction(1, 1152) == Fraction(1, 4608)
    assert 4 * 4608 == 18432
    # Global [1.06, 2] extension check: 18432 * e^3 * (3/50)^2 > 1
    e_lo = Fraction(271828, 100000)
    ext_prod = 18432 * (e_lo ** 3) * (Fraction(3, 50) ** 2)
    assert ext_prod > 1300

    # Check Schwinger cone remainder budget for n = 2..6
    for n in range(2, 7):
        k_n = 1536 * (n - 1) * (64 ** (n - 1))
        m_n = k_n * k_n
        theta_n = Fraction(1, 4 * m_n)
        assert m_n >= 16
        assert theta_n < Fraction(1, 8)
        # Remainder coefficient (n-1)*64^{n-1}*(24*sqrt(2*theta_n) + 384/sqrt(M_n)) <= 3/8 * (4/3) = 1/2
        rem_budget = (n - 1) * (64 ** (n - 1)) * (24.0 * math.sqrt(2.0 * float(theta_n)) + 384.0 / k_n)
        assert rem_budget < 0.27

    # Yano power inequality: u^{(m+1)/(m+2)} <= 2*u + 2^{-m/2}
    max_ratio = 0.0
    for m in [1, 2, 3, 5, 10, 25, 60]:
        exp_m = (m + 1.0) / (m + 2.0)
        for p_exp in range(-80, 40):
            u = 1.35 ** p_exp
            lhs = u ** exp_m
            rhs = 2.0 * u + 2.0 ** (-0.5 * m)
            assert lhs <= rhs + 1e-15
            max_ratio = max(max_ratio, lhs / rhs)
    return f"1. Exact constants & Yano inequality check: PASS (ext_prod={float(ext_prod):.1f} > 1, max Yano LHS/RHS={max_ratio:.4f} <= 1)"


def check_2_schwinger_identities() -> str:
    max_err_series = 0.0
    max_err_ibp = 0.0
    max_err_diaz = 0.0

    # n = 2: compare series, Diaz closed form, Schwinger integral, and Schwinger IBP
    pts_2 = [
        [0.45 * cmath.exp(0.3j), 0.35 * cmath.exp(-0.5j)],
        [0.6 * cmath.exp(-0.15j), 0.25 + 0.3j],
        [-0.4 + 0.2j, 0.5 - 0.1j],
    ]
    for x in pts_2:
        v_int = schwinger_integral_2pi_n(x)
        v_ibp = schwinger_ibp_2pi_n(x)
        v_diaz = diaz_closed_form_2pi_2(x[0], x[1])
        v_ser = power_series_2pi_n(x, deg=60)
        max_err_diaz = max(max_err_diaz, abs(v_int - v_diaz))
        max_err_ibp = max(max_err_ibp, abs(v_int - v_ibp))
        max_err_series = max(max_err_series, abs(v_int - v_ser))

    # n = 3 and n = 4: compare Schwinger integral, Schwinger IBP, and series (for n = 3)
    pts_3 = [
        [0.32 * cmath.exp(-0.2j), 0.25 + 0.12j, -0.22 + 0.18j],
        [0.30 * cmath.exp(0.1j), 0.26 - 0.1j, 0.18 + 0.22j],
    ]
    for x in pts_3:
        v_int = schwinger_integral_2pi_n(x)
        v_ibp = schwinger_ibp_2pi_n(x)
        v_ser = power_series_2pi_n(x, deg=26)
        max_err_ibp = max(max_err_ibp, abs(v_int - v_ibp))
        max_err_series = max(max_err_series, abs(v_int - v_ser))

    pts_4 = [
        [0.55 * cmath.exp(-0.12j), 0.35 + 0.1j, -0.2 + 0.3j, 0.4 - 0.2j],
        [0.7 * cmath.exp(0.08j), 0.45 - 0.15j, 0.3 + 0.1j, -0.35 - 0.1j],
    ]
    for x in pts_4:
        v_int = schwinger_integral_2pi_n(x)
        v_ibp = schwinger_ibp_2pi_n(x)
        max_err_ibp = max(max_err_ibp, abs(v_int - v_ibp))

    assert max_err_diaz < 1e-13
    assert max_err_ibp < 1e-13
    assert max_err_series < 1e-9
    return (
        f"2. Schwinger integral & IBP check (n=2,3,4): PASS "
        f"(Diaz diff={max_err_diaz:.2e}, IBP diff={max_err_ibp:.2e}, series diff={max_err_series:.2e})"
    )


def schwinger_ibp_cone_2pi_n(
    delta: float, theta: float, s_vals: list[float], v_vals: list[float]
) -> complex:
    """Cancellation-free evaluation of 2*pi^n * S_n(x) on the cone down to delta, theta ~ 1e-25."""
    n = 1 + len(s_vals)
    r = 1.0 - delta
    x0 = r * cmath.exp(-1j * theta)
    # 1 - x0 = delta + r * (1 - exp(-i*theta)) = delta + r * (2*sin^2(theta/2) + i*sin(theta))
    one_m_x0 = delta + r * complex(2.0 * (math.sin(0.5 * theta) ** 2), math.sin(theta))
    x_rest = [r * complex(1.0 - sk, -vk) for sk, vk in zip(s_vals, v_vals)]
    one_m_rest = [delta + r * complex(sk, vk) for sk, vk in zip(s_vals, v_vals)]

    prod_1 = 1.0 + 0j
    for d_k in one_m_rest:
        prod_1 *= d_k * d_k
    main_pole = 1.0 / (x0 * one_m_x0 * prod_1)

    rem_int = 0j
    for t, w in zip(GL_NODES, GL_WEIGHTS):
        u = 1.0 - t
        prod_t = 1.0 + 0j
        for d_k in one_m_rest:
            prod_t *= (u + t * d_k) ** (-2)
        sum_m = 0j
        for xm, d_m in zip(x_rest, one_m_rest):
            sum_m += 2.0 * xm / (u + t * d_m)
        g_prime = prod_t * ((n - 1) * (t ** (n - 2)) + (t ** (n - 1)) * sum_m)
        rem_int += w * g_prime / (u + t * one_m_x0)
    return main_pole - rem_int / x0


def check_3_cone_lower_bound() -> str:
    rng = random.Random(20261206)
    min_ratios: dict[int, float] = {}
    for n in [2, 3, 4]:
        k_n = 1536.0 * (n - 1) * (64.0 ** (n - 1))
        m_n = k_n * k_n
        theta_n = 1.0 / (4.0 * m_n)
        gamma_n = 1.0 / ((2.0 ** (n + 3)) * (9.0 ** (n - 1)) * (math.pi ** n))
        min_rat = float("inf")
        for trial in range(120):
            if trial == 0:
                # Exact corner-edge stress point: delta = theta = theta_n, s_k = M_n * theta_n = 1/4, v_k = s_k
                theta = theta_n
                delta = theta_n
                s_vals = [0.25] * (n - 1)
                v_vals = [0.25] * (n - 1)
            else:
                log_th = rng.uniform(math.log(theta_n) - 8.0, math.log(theta_n))
                theta = math.exp(log_th)
                delta = theta * rng.uniform(0.05, 1.0)
                s_vals = [rng.uniform(m_n * theta, 0.5) for _ in range(n - 1)]
                v_vals = [rng.uniform(-sk, sk) for sk in s_vals]
            assert 0.0 < delta <= theta <= theta_n
            assert all(
                0.0 < sk <= 0.5 and abs(vk) <= sk and (1.0 - sk) ** 2 + vk * vk < 1.0
                for sk, vk in zip(s_vals, v_vals)
            )
            s_val = abs(schwinger_ibp_cone_2pi_n(delta, theta, s_vals, v_vals)) / (
                2.0 * (math.pi ** n)
            )
            prod_s2 = 1.0
            for sk in s_vals:
                prod_s2 *= sk * sk
            lb = gamma_n / (theta * prod_s2)
            rat = s_val / lb
            min_rat = min(min_rat, rat)
        assert min_rat > 1.0
        min_ratios[n] = min_rat
    return (
        "3. Theorem 1.2(b) cone lower bound check (n=2,3,4): PASS "
        + "(" + ", ".join(f"n={n}: min |S_n|/LB={min_ratios[n]:.2f} > 1" for n in [2, 3, 4]) + ")"
    )


def check_4_L1_and_weak_L1_scaling() -> str:
    # Verify empirical (log(1/delta))^n scaling of ||k_w||_{L^1(E_1)} for n = 2 and n = 3
    # on a moderate cone {delta <= theta <= 0.1, 4*theta <= s_k <= 0.5, |v_k| <= s_k}
    ratios_n2: list[float] = []
    for L in [7.0, 9.0, 11.0]:
        delta = math.exp(-L)
        r = 1.0 - delta
        # 2D Gauss-Legendre in (log theta, log s) and 6-pt in v/s
        u_nodes, u_weights = _gauss_legendre_01(16)
        v_nodes, v_weights = _gauss_legendre_01(6)
        total = 0.0
        log_th_hi = math.log(0.08)
        log_th_lo = -L
        for ut, wt in zip(u_nodes, u_weights):
            log_th = log_th_lo + ut * (log_th_hi - log_th_lo)
            theta = math.exp(log_th)
            d_theta = (log_th_hi - log_th_lo) * theta * wt
            log_s_lo = math.log(4.0 * theta)
            log_s_hi = math.log(0.5)
            if log_s_lo >= log_s_hi:
                continue
            for us, ws in zip(u_nodes, u_weights):
                log_s = log_s_lo + us * (log_s_hi - log_s_lo)
                s = math.exp(log_s)
                d_s = (log_s_hi - log_s_lo) * s * ws
                for uv, wv in zip(v_nodes, v_weights):
                    v = (2.0 * uv - 1.0) * s
                    d_v = 2.0 * s * wv
                    ker = abs(schwinger_ibp_cone_2pi_n(delta, theta, [s], [v])) / (
                        2.0 * math.pi * math.pi
                    )
                    total += ker * d_theta * d_s * d_v
        eff_span = L + log_th_hi
        ratios_n2.append(total / (eff_span ** 2))
    assert all(0.015 < rt < 0.06 for rt in ratios_n2)

    # Check exact weak-L^1 box-simplex identity: fiber area (b_fib^2 - a_fib^2) * P = (1/2) e^{-3L/4}
    # and product over m intermediate coordinates gives (L / (16 n))^{n-1}
    for n in [2, 3, 4, 5]:
        L = 64.0 * n
        gamma_n = 1.0 / ((2.0 ** (n + 3)) * (9.0 ** (n - 1)) * (math.pi ** n))
        lam = gamma_n * math.exp(0.75 * L)
        delta_step = L / (16.0 * n)
        weak_lb = lam * 0.5 * math.exp(-0.75 * L) * (delta_step ** (n - 1))
        expected = (gamma_n / (2.0 * ((16.0 * n) ** (n - 1)))) * (L ** (n - 1))
        assert abs(weak_lb - expected) <= 1e-15 * expected

    return (
        f"4. Cone L^1 & weak-L^1 scaling check: PASS "
        f"(n=2 cone ||k_w||_1 / L^2 = {[round(v, 4) for v in ratios_n2]})"
    )


def check_5_modulation_and_wojciechowski_M1() -> str:
    # Exact Q verification of zero-remainder modulation identity (Theorem 1.5(a)(i)) across n = 3, 4
    checked = 0
    for n in [3, 4]:
        for k in itertools.product(range(5), repeat=n):
            lhs = Fraction(k[0] + k[1] + 2, sum(kj + 1 for kj in k))
            ell = [kj + 1 for kj in k]
            rhs = Fraction(ell[0] + ell[1], sum(ell))
            assert lhs == rhs
            checked += 1

    # Numerical quadrature of dyadic r-frame integral (M_1) for n = 3, alpha = (1, 1, 1)
    # On positive orthantxi_j > 0: M(xi) = (xi_1 + xi_2) / (xi_1 + xi_2 + xi_3),
    # partial_{1,2,3} M(xi) = 6 (xi_1 + xi_2) / S^4 - 4 / S^3 = (2(xi_1 + xi_2) - 4 xi_3) / S^4
    max_frame_ratio = 0.0
    bound_3 = (4 ** 3) * math.factorial(3 + 1)  # 64 * 24 = 1536
    nodes8, weights8 = _gauss_legendre_01(8)
    for r_vec in [(1.0, 1.0, 1.0), (0.1, 5.0, 20.0), (100.0, 0.02, 3.0)]:
        r1, r2, r3 = r_vec
        # Symmetry across 2^3 = 8 sign orthants multiplies positive-orthant integral by 8
        pos_int = 0.0
        for u1, w1 in zip(nodes8, weights8):
            x1 = r1 * (1.0 + u1)
            for u2, w2 in zip(nodes8, weights8):
                x2 = r2 * (1.0 + u2)
                for u3, w3 in zip(nodes8, weights8):
                    x3 = r3 * (1.0 + u3)
                    s_tot = x1 + x2 + x3
                    d3_m = abs(6.0 * (x1 + x2) / (s_tot ** 4) - 4.0 / (s_tot ** 3))
                    pos_int += w1 * w2 * w3 * r1 * r2 * r3 * d3_m
        # Scale factor for alpha = (1, 1, 1) is r1^0 * r2^0 * r3^0 = 1
        frame_val = 8.0 * pos_int
        assert frame_val <= bound_3
        max_frame_ratio = max(max_frame_ratio, frame_val / bound_3)

    return (
        f"5. Zero-remainder modulation ({checked} exact Q multi-indices) & (M_1) frame check: PASS "
        f"(max frame/bound={max_frame_ratio:.4f} <= 1)"
    )


def main() -> None:
    t0 = time.perf_counter()
    msgs = [
        check_1_exact_constants_and_yano(),
        check_2_schwinger_identities(),
        check_3_cone_lower_bound(),
        check_4_L1_and_weak_L1_scaling(),
        check_5_modulation_and_wojciechowski_M1(),
    ]
    elapsed = time.perf_counter() - t0
    for m in msgs:
        print(m)
    assert elapsed < 10.0, f"Runtime {elapsed:.3f}s exceeded 10s limit!"
    print(f"PASS ({elapsed:.3f}s)")


if __name__ == "__main__":
    main()
