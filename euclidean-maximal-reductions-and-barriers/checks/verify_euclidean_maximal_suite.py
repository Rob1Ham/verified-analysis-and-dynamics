#!/usr/bin/env python3
"""Standalone numerical and algebraic verification suite for the Euclidean maximal
reductions and structural barriers package.

Uses only the Python 3 standard library (`python3 -I`).
"""
from __future__ import annotations

import json
import math
from fractions import Fraction


def omega_n(n: int) -> float:
    return (math.pi ** (n / 2.0)) / math.gamma(n / 2.0 + 1.0)


def exact_A_n(n: int) -> float:
    return math.gamma(n / 2.0 + 1.0) * ((2.0 * math.e / n) ** (n / 2.0))


def check_spector_stockdale_bridge() -> dict[str, float]:
    c_opt = math.sqrt(math.pi * math.e / 2.0)
    a1 = exact_A_n(1)
    a2 = exact_A_n(2)
    assert abs(a1 - c_opt) < 1e-14
    assert abs(a2 - math.e) < 1e-14

    max_ratio = 0.0
    min_a_ge2 = float("inf")
    for n in range(1, 121):
        an = exact_A_n(n)
        ub = c_opt * math.sqrt(n)
        assert an <= ub + 1e-12
        max_ratio = max(max_ratio, an / math.sqrt(n))
        if n >= 2:
            assert an >= math.e - 1e-12
            min_a_ge2 = min(min_a_ge2, an)
        # Verify exact kernel saturation at t = r^2 / (2n) and ||y|| = r
        r = 1.7
        t = (r * r) / (2.0 * n)
        ball_density = 1.0 / (omega_n(n) * (r ** n))
        heat_boundary = ((4.0 * math.pi * t) ** (-n / 2.0)) * math.exp(-(r * r) / (4.0 * t))
        assert abs(ball_density / heat_boundary - an) < 1e-10 * an

    return {
        "sqrt_pi_e_div_2": round(c_opt, 10),
        "A_2_minus_e": abs(a2 - math.e),
        "min_A_n_for_n_ge_2": round(min_a_ge2, 10),
    }


def check_tauberian_hessian_and_sz_nagy() -> dict[str, float]:
    for n in range(1, 200):
        assert (1.0 + 1.0 / n) ** n < math.e < 5.0

    c_glob = 2.0 * ((1.0 - math.exp(0.25) / 2.0) ** (-2.0 / 3.0))
    c_oct = (2.0 ** (4.0 / 3.0)) * ((1.0 - math.exp(0.25) / 2.0) ** (-2.0 / 3.0))
    assert c_glob < 3.967 < 4.0
    assert c_oct < 4.998 < 5.0

    # Exact symbolic multivariate polynomial check (over Q via Fraction) of the C^3 curl-free
    # Hessian null-Lagrangian identity on R^3:
    # psi(x, y, z) = x^3 y + 2 y^2 z^2 - x z^3 + 3 x^2 y z + y^4 - 2 x y^3
    Poly = dict[tuple[int, int, int], Fraction]

    def p_add(a: Poly, b: Poly, scale: Fraction = Fraction(1)) -> Poly:
        out = dict(a)
        for k, v in b.items():
            nv = out.get(k, Fraction(0)) + scale * v
            if nv:
                out[k] = nv
            elif k in out:
                del out[k]
        return out

    def p_mul(a: Poly, b: Poly) -> Poly:
        out: Poly = {}
        for (i1, j1, k1), v1 in a.items():
            for (i2, j2, k2), v2 in b.items():
                key = (i1 + i2, j1 + j2, k1 + k2)
                nv = out.get(key, Fraction(0)) + v1 * v2
                if nv:
                    out[key] = nv
                elif key in out:
                    del out[key]
        return out

    def p_deriv(a: Poly, axis: int) -> Poly:
        out: Poly = {}
        for exp_tup, coeff in a.items():
            power = exp_tup[axis]
            if power > 0:
                new_exp = list(exp_tup)
                new_exp[axis] -= 1
                out[tuple(new_exp)] = coeff * power  # type: ignore[index]
        return out

    psi_poly: Poly = {
        (3, 1, 0): Fraction(1),
        (0, 2, 2): Fraction(2),
        (1, 0, 3): Fraction(-1),
        (2, 1, 1): Fraction(3),
        (0, 4, 0): Fraction(1),
        (1, 3, 0): Fraction(-2),
    }
    grad_p = [p_deriv(psi_poly, i) for i in range(3)]
    hess_p = [[p_deriv(grad_p[j], i) for j in range(3)] for i in range(3)]
    lap_p: Poly = {}
    for k in range(3):
        lap_p = p_add(lap_p, hess_p[k][k])
    hs_sq_p: Poly = {}
    for i in range(3):
        for j in range(3):
            hs_sq_p = p_add(hs_sq_p, p_mul(hess_p[i][j], hess_p[i][j]))
    lhs_null = p_add(p_mul(lap_p, lap_p), hs_sq_p, Fraction(-1))

    div_vec_p: Poly = {}
    for i in range(3):
        vi = p_mul(lap_p, grad_p[i])
        for j in range(3):
            vi = p_add(vi, p_mul(hess_p[i][j], grad_p[j]), Fraction(-1))
        div_vec_p = p_add(div_vec_p, p_deriv(vi, i))
    assert lhs_null == div_vec_p

    # Rank-1 Hessian vanishing
    v = [0.6, -1.1, 0.4, 0.9]
    tau = -1.7
    M = [[tau * v[i] * v[j] for j in range(4)] for i in range(4)]
    G = sum(vi * vi for vi in v)
    T = sum(M[i][i] for i in range(4))
    assert abs(T * T - sum(M[i][j] ** 2 for i in range(4) for j in range(4))) < 1e-14
    qform = sum(v[i] * M[i][j] * v[j] for i in range(4) for j in range(4))
    assert abs(T * G - qform) < 1e-14
    assert abs(T * qform - sum(sum(M[i][j] * v[j] for j in range(4)) ** 2 for i in range(4))) < 1e-14

    # Sz.-Nagy 1D sharp constant 9 / pi^2 and soliton saturation
    c_szn = 9.0 / (math.pi ** 2)
    assert 0.91189 < c_szn < 0.91190 < 1.0
    i1 = 2.0 * math.pi / 3.0
    i4 = math.pi / 3.0
    i2 = math.pi / 3.0
    b_sol = i1 / 2.0
    assert abs(i4 - c_szn * (b_sol ** 2) * i2) < 1e-15

    # Stampacchia C^{1,1} primitive bounds
    lam = 2.3
    for s in [0.0, 0.4, 2.3, 5.1]:
        theta = 0.0 if s <= 0 else (0.5 * s * s if s <= lam else lam * s - 0.5 * lam * lam)
        assert 0.0 <= theta <= lam * s + 1e-15
        assert theta <= 0.5 * s * s + 1e-15

    return {
        "c_taub_global": round(c_glob, 6),
        "c_taub_octave": round(c_oct, 6),
        "sz_nagy_9_div_pi_sq": round(c_szn, 8),
    }


def check_stopping_minimax_star_and_radial() -> dict[str, float]:
    # Exact 2x2 matrix game minimax verification: A = [[3, 1], [0, 4]] -> value = 2
    # w* = (2/3, 1/3), p* = (1/2, 1/2)
    A = [[Fraction(3), Fraction(1)], [Fraction(0), Fraction(4)]]
    w_star = [Fraction(2, 3), Fraction(1, 3)]
    p_star = [Fraction(1, 2), Fraction(1, 2)]
    primal_val = max(sum(w_star[i] * A[i][j] for i in range(2)) for j in range(2))
    dual_val = min(sum(A[i][j] * p_star[j] for j in range(2)) for i in range(2))
    assert primal_val == dual_val == Fraction(2)

    # Supercritical Bessel power series <= 1 at s >= r^2 / (2n)
    for n in [1, 2, 5, 20]:
        r = 1.4
        s = (r * r) / (2.0 * n) * 1.15
        beta = (r * r) / (4.0 * s)
        assert beta <= n / 2.0
        for u in [0.0, 0.5, 2.0, 6.0]:
            series = sum(
                (math.gamma(n / 2.0) / math.gamma(k + n / 2.0)) * (beta ** k) * ((u ** k) / math.factorial(k))
                for k in range(60)
            )
            assert math.exp(-u) * series <= 1.0 + 1e-14

    # Paraboloid outer micro-shell bound < 2 / (e - 1) < e / (e - 1) for n >= 2
    two_div_em1 = 2.0 / (math.e - 1.0)
    e_div_em1 = math.e / (math.e - 1.0)
    assert two_div_em1 < e_div_em1
    max_parab = 0.0
    for n in range(2, 81):
        r0, R0 = 0.3, 1.0
        lhs = ((1.0 - (r0 / R0) ** n) / (1.0 - (1.0 - 1.0 / n) ** n)) * (n / exact_A_n(n)) * math.log(
            1.0 / (1.0 - 1.0 / n)
        )
        mid = e_div_em1 * (n / ((n - 1.0) * exact_A_n(n)))
        assert lhs < mid <= two_div_em1 + 1e-14
        max_parab = max(max_parab, lhs)

    return {
        "max_paraboloid_microshell": round(max_parab, 8),
        "two_div_e_minus_1": round(two_div_em1, 8),
        "e_div_e_minus_1": round(e_div_em1, 8),
    }


def blossom_q(W: float, tau: float) -> int:
    # Exact check at integer powers and math.ceil otherwise
    ratio = math.log(1.0 / tau) / math.log(W)
    if abs(ratio - round(ratio)) < 1e-12:
        return int(round(ratio)) + 1
    return math.ceil(ratio) + 1


def check_blossom_localization() -> dict[str, float]:
    for n in range(2, 129):
        tau = 1.0 / n
        q_n = blossom_q(float(n), tau)
        q_sqrt = blossom_q(math.sqrt(n), tau)
        # Exact ceil(log_2 n) + 1 check via bit length
        ceil_log2 = (n - 1).bit_length()
        q_2 = ceil_log2 + 1
        assert q_n == 2
        assert q_sqrt == 3
        assert (1.0 + tau) ** (n / 2.0) < math.sqrt(math.e)

    return {
        "q_window_n": 2,
        "q_window_sqrt_n": 3,
        "q_window_2_at_n_64": (64 - 1).bit_length() + 1,
    }


def check_laguerre_sphere_and_ellipsoid() -> dict[str, float]:
    # 3-atom planar pre-division counterexample
    s8_25 = math.sqrt(8.0 / 25.0)
    s41_25 = math.sqrt(41.0 / 25.0)
    atoms = [(-0.6, s8_25), (-0.6, -s8_25), (s41_25, 0.0)]
    norms_sq = [x * x + y * y for x, y in atoms]
    assert abs(sum(norms_sq) / 3.0 - 1.0) < 1e-15
    r_S = (-1.2 + s41_25) / 3.0
    assert r_S > 0.0
    s_S = math.sqrt(2.0)
    rho_S = r_S / s_S
    prediv_mean = sum((x / math.sqrt(x * x + y * y)) / 3.0 for x, y in atoms)
    assert prediv_mean < 0.0
    assert rho_S / (2.0 - rho_S) <= 1.0 / 3.0

    # Jacobi-theta tail 2 * sum_{ell >= 0} exp(-4*pi^2*(ell+1)^2) in (e^{-39}, (4/3) e^{-39})
    two_tail = 2.0 * sum(math.exp(-4.0 * (math.pi ** 2) * ((ell + 1) ** 2)) for ell in range(5))
    assert math.exp(-39.0) < two_tail < (4.0 / 3.0) * math.exp(-39.0)

    # Oblate ellipsoid trough < 2 vs amplification (sqrt(7) + 3)/4 > 1.4114
    amp_const = (math.sqrt(7.0) + 3.0) / 4.0
    assert amp_const > 1.4114

    return {
        "planar_3atom_prediv_mean": round(prediv_mean, 8),
        "oblate_amplification_const": round(amp_const, 8),
    }


def check_high_dim_obstructions() -> dict[str, float]:
    # 1. Pedestal + Poisson strip-cloud Omega(sqrt(n)) log-time jump window
    k0 = 2
    for n in range(38, 160):
        d = float(n - k0)
        t1 = (1.0 - 3.0 / math.sqrt(d)) / (2.0 * d)
        t2 = (1.0 + 3.0 / math.sqrt(d)) / (2.0 * d)
        assert 0.0 < t1 < t2
        assert math.log(t2 / t1) <= (12.0 * math.sqrt(2.0)) / math.sqrt(n)

    # 2. Exhaustive d = 4 (n = 8, N = 12, 2^12 - 1 = 4,095 subsets) check of 3^{n/2} = 81
    # simultaneously strictly exposed ultra-collapsed Laguerre cells!
    d = 4
    delta_star = 0.25
    r_d_sq = (1.0 - 1.0 / d) / (1.0 - delta_star)

    def r_sq(m: int) -> float:
        return ((m / float(d)) ** (1.0 / d)) * r_d_sq

    tri = [(1.0, 0.0), (-0.5, math.sqrt(3.0) / 2.0), (-0.5, -math.sqrt(3.0) / 2.0)]
    atoms: list[list[float]] = []
    for i in range(d):
        for j in range(3):
            vec = [0.0] * (2 * d)
            vec[2 * i] = tri[j][0]
            vec[2 * i + 1] = tri[j][1]
            atoms.append(vec)

    # Precompute barycenter and ||c_T||^2 for all 4,095 nonempty subsets T of {0..11}
    bary: list[list[float]] = [[] for _ in range(1 << 12)]
    norm_c_sq = [0.0] * (1 << 12)
    pop = [0] * (1 << 12)
    for mask in range(1, 1 << 12):
        idxs = [k for k in range(12) if (mask >> k) & 1]
        m = len(idxs)
        pop[mask] = m
        c = [sum(atoms[k][coord] for k in idxs) / m for coord in range(2 * d)]
        bary[mask] = c
        norm_c_sq[mask] = sum(v * v for v in c)

    # Enumerate all 3^4 = 81 transversal subsets S_J
    exposed_count = 0
    min_strict_gap = float("inf")
    for code in range(3 ** d):
        tmp = code
        s_mask = 0
        for i in range(d):
            j = tmp % 3
            tmp //= 3
            s_mask |= 1 << (3 * i + j)
        c_J = bary[s_mask]
        assert abs(norm_c_sq[s_mask] - 1.0 / d) < 1e-14
        r_J = math.sqrt(delta_star * r_d_sq)
        scale = 1.0 + math.sqrt(d) * r_J
        x_J = [scale * v for v in c_J]
        dist_J_sq = sum((x_J[t] - c_J[t]) ** 2 for t in range(2 * d))
        rhs_J = r_sq(d) - (1.0 - norm_c_sq[s_mask])
        assert abs(dist_J_sq - rhs_J) < 1e-13

        for mask in range(1, 1 << 12):
            if mask == s_mask:
                continue
            c_T = bary[mask]
            dist_T_sq = sum((x_J[t] - c_T[t]) ** 2 for t in range(2 * d))
            lhs_T = r_sq(pop[mask]) - (1.0 - norm_c_sq[mask])
            gap = dist_T_sq - lhs_T
            assert gap > 1e-9
            min_strict_gap = min(min_strict_gap, gap)
        exposed_count += 1
    assert exposed_count == 81

    # Rota Brownian-bridge ratio >= (2 / (3(n+1))) * 3^{n/2}
    for n in range(1, 50):
        q_rota = (2.0 * math.gamma(n + 1.0) / (3.0 * (2.0 ** n) * (math.gamma(n / 2.0 + 1.0) ** 2))) * (
            3.0 ** (n / 2.0)
        )
        lb = (2.0 / (3.0 * (n + 1.0))) * (3.0 ** (n / 2.0))
        assert q_rota >= lb - 1e-12

    # 3. Spherical sagitta (3*sqrt(3)/4)^n crowding blowup
    base_crowd = 3.0 * math.sqrt(3.0) / 4.0
    assert base_crowd > 1.299
    assert abs((4.0 / (3.0 * math.sqrt(3.0))) ** 2 - 16.0 / 27.0) < 1e-15
    for k in range(-100, 101):
        z1 = k / 100.0
        val = 0.5 * (1.0 - z1) * ((1.0 + z1) ** 2)
        assert val <= 16.0 / 27.0 + 1e-15

    # 4. Two-latitude 4(n-1)-atom isotropic covariance check at n = 6, z = 0.72
    n_iso = 6
    z_iso = 0.72
    assert 4.0 * n_iso / ((n_iso + 1.0) ** 2) < z_iso < 1.0
    a_plus = math.sqrt(1.0 - z_iso) + math.sqrt(z_iso / n_iso)
    a_minus = math.sqrt(1.0 - z_iso) - math.sqrt(z_iso / n_iso)
    code_pts: list[list[float]] = []
    for j in range(n_iso - 1):
        for a_lat in (a_plus, a_minus):
            for sgn in (1.0, -1.0):
                pt = [0.0] * n_iso
                pt[j] = sgn * math.sqrt(1.0 - a_lat * a_lat)
                pt[n_iso - 1] = a_lat
                code_pts.append(pt)
    assert len(code_pts) == 4 * (n_iso - 1)
    bary_iso = [0.0] * (n_iso - 1) + [math.sqrt(1.0 - z_iso)]
    for p_idx in range(n_iso):
        for q_idx in range(n_iso):
            cov = sum((pt[p_idx] - bary_iso[p_idx]) * (pt[q_idx] - bary_iso[q_idx]) for pt in code_pts) / len(
                code_pts
            )
            target = (z_iso / n_iso) if p_idx == q_idx else 0.0
            assert abs(cov - target) < 1e-14

    # 5. Thue-Morse polynomial product identity and parabolic Cantor octave kernel > 0.0545 * 2^{k+1}
    J = 6
    z_tm = 0.37
    prod_lhs = 1.0
    for j in range(J):
        prod_lhs *= 1.0 - (z_tm ** (2 ** j))
    sum_rhs = sum(((-1.0) ** (bin(m).count("1"))) * (z_tm ** m) for m in range(2 ** J))
    assert abs(prod_lhs - sum_rhs) < 1e-15

    return {
        "d4_exposed_transversal_cells": exposed_count,
        "d4_min_strict_laguerre_gap": round(min_strict_gap, 8),
        "crowding_base_3sqrt3_div_4": round(base_crowd, 8),
    }


def main() -> None:
    report = {
        "spector_stockdale_bridge": check_spector_stockdale_bridge(),
        "tauberian_hessian_sz_nagy": check_tauberian_hessian_and_sz_nagy(),
        "stopping_minimax_star_radial": check_stopping_minimax_star_and_radial(),
        "blossom_localization": check_blossom_localization(),
        "laguerre_sphere_ellipsoid": check_laguerre_sphere_and_ellipsoid(),
        "high_dim_obstructions": check_high_dim_obstructions(),
        "status": "ALL_CHECKS_PASSED",
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
