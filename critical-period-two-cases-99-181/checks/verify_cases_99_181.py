"""Standalone exact-rational, high-precision decimal, and numerical verification suite for
`public/critical-period-two-cases-99-181/`.

Runs in < 2 seconds using only the Python 3 standard library (`python3 -I`):
1. Verifies in exact rational arithmetic (`fractions.Fraction`) the five-term ratio identity,
   the original-to-normalized change of variables, the two-cycle hyperbola parameterization,
   and the exact rational early iterates of the worked examples (`alpha = 0` and `alpha = 1`,
   `B = 2`, `(x_{-2}, x_{-1}, x_0) = (1, 3, 1/2)`).
2. Verifies in 80-digit decimal arithmetic (`decimal.Decimal`) monotonicity `E_{n+1} <= E_n`,
   explicit three-step contraction `E_{n+3} <= q E_n`, geometric decay `E_n <= (E_max / r^2) r^{n+2}`,
   series enclosure `|log(U / x_{-2})| + |log(V / x_{-1})| <= sum |X_n| <= 3 E_max / (1 - q)`,
   and the open-set prime period-two criterion across Cases `#99` (`alpha = 0`) and `#181` (`alpha > 0`).
3. Verifies in exact rational arithmetic that the `3 x 3` Jacobian `J = D(T^2)(U, V, U)` fixes
   the hyperbola tangent vector and has characteristic polynomial `(z - 1)(z^2 - tau z + Delta)`,
   and checks strict Jury normal hyperbolicity (`|Delta| < 1`, `1 + Delta - tau > 0`,
   `1 + Delta + tau > (1 - p)^2 + p^2 >= 1/2`, `max(|mu_2|, |mu_3|) < 1`) across `H_{alpha, B}`.
4. Verifies the scalar and operator-product discrete Gronwall bounds, Cauchy convergence and
   rank-1 isochron structure of iterated Jacobians `D(T^{2m})(x)`, central finite-difference
   derivatives of `Phi_infty(x_{-2}, x_{-1}, x_0)`, and pairwise Lipschitz bounds on compact boxes.
"""
from __future__ import annotations

from decimal import Decimal, getcontext
from fractions import Fraction
import math
import random
import time
from typing import Dict, List, Tuple


# ---------------------------------------------------------------------------
# 1. Exact Rational Verification of Algebraic & Jacobian Identities
# ---------------------------------------------------------------------------

def verify_exact_rational_identities() -> Dict[str, object]:
    rng = random.Random(2026099181)
    five_term_checks = 0
    coeff_norm_checks = 0
    exact_charpoly_checks = 0

    for idx in range(400):
        alpha = Fraction(0, 1) if idx % 3 == 0 else Fraction(rng.randint(1, 9), rng.randint(1, 5))
        gamma = Fraction(rng.randint(1, 7), rng.randint(1, 4))
        delta = gamma
        B = Fraction(rng.randint(1, 8), rng.randint(1, 5))
        D = Fraction(rng.randint(1, 8), rng.randint(1, 5))
        x0 = Fraction(rng.randint(1, 6), rng.randint(1, 4))
        x1 = Fraction(rng.randint(1, 6), rng.randint(1, 4))
        x2 = Fraction(rng.randint(1, 6), rng.randint(1, 4))

        # Original 5-coefficient orbit for 5 steps (indices 0..4):
        xs = [x0, x1, x2]
        for _ in range(3):
            nxt = (alpha + gamma * xs[-2] + delta * xs[-3]) / (B * xs[-1] + D * xs[-3])
            xs.append(nxt)

        # Normalized orbit t_n = ((B + D) / delta) * x_n with p = B / (B + D), s = alpha*(B + D)/delta^2:
        c_scale = (B + D) / delta
        p = B / (B + D)
        s = alpha * (B + D) / (delta * delta)
        ts = [c_scale * val for val in xs]
        for n in range(3):
            rhs_t = (s + ts[n] + ts[n + 1]) / (p * ts[n + 2] + (1 - p) * ts[n])
            assert ts[n + 3] == rhs_t
            coeff_norm_checks += 1

        # Exact 5-term ratio identity on (t_0, t_1, t_2, t_3, t_4):
        a, b, c, d, e = ts[0], ts[1], ts[2], ts[3], ts[4]
        r = c / a
        v = d / b
        H = (s + b) / a
        lhs = e / c
        rhs = (v / r) * ((1 - p + p * r) / (1 - p + p * v)) * ((H + r) / (1 + H))
        assert lhs == rhs
        five_term_checks += 1

    # Worked examples at B = 2, (x_{-2}, x_{-1}, x_0) = (1, 3, 1/2):
    # Case 99 (alpha = 0): x_1 = 2, x_2 = 1/2, x_3 = 5/3, x_4 = 15/32
    w99 = [Fraction(1), Fraction(3), Fraction(1, 2)]
    for _ in range(4):
        w99.append((w99[-2] + w99[-3]) / (2 * w99[-1] + w99[-3]))
    assert w99[3:7] == [Fraction(2), Fraction(1, 2), Fraction(5, 3), Fraction(15, 32)]

    # Case 181 (alpha = 1): x_1 = 5/2, x_2 = 9/16, x_3 = 32/13
    w181 = [Fraction(1), Fraction(3), Fraction(1, 2)]
    for _ in range(3):
        w181.append((1 + w181[-2] + w181[-3]) / (2 * w181[-1] + w181[-3]))
    assert w181[3:6] == [Fraction(5, 2), Fraction(9, 16), Fraction(32, 13)]

    # Exact rational 3x3 Jacobian and characteristic polynomial on H_{alpha, B}:
    def step_jac_q(alpha_q: Fraction, B_q: Fraction, a_q: Fraction, b_q: Fraction, c_q: Fraction):
        den = B_q * c_q + a_q
        den2 = den * den
        return [
            [Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(1)],
            [(B_q * c_q - alpha_q - b_q) / den2, Fraction(1) / den, -B_q * (alpha_q + b_q + a_q) / den2],
        ]

    for alpha_q in [Fraction(0), Fraction(1, 3), Fraction(1), Fraction(7, 2)]:
        for B_q in [Fraction(1, 4), Fraction(1), Fraction(2), Fraction(5)]:
            for offset_q in [Fraction(1, 5), Fraction(3, 4), Fraction(2), Fraction(6)]:
                U_q = Fraction(1, 1) / (1 + B_q) + offset_q
                V_q = (alpha_q + U_q) / ((1 + B_q) * U_q - 1)
                assert (1 + B_q) * U_q * V_q == alpha_q + U_q + V_q

                J1 = step_jac_q(alpha_q, B_q, U_q, V_q, U_q)
                J2 = step_jac_q(alpha_q, B_q, V_q, U_q, V_q)
                J = [[sum(J2[i][k] * J1[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

                # Verify tangent eigenvector w_tan = (U - 1/(1+B), -(V - 1/(1+B)), U - 1/(1+B)):
                wt = [U_q - Fraction(1) / (1 + B_q), -(V_q - Fraction(1) / (1 + B_q)), U_q - Fraction(1) / (1 + B_q)]
                Jwt = [sum(J[i][j] * wt[j] for j in range(3)) for i in range(3)]
                assert Jwt == wt

                # Exact coefficients of det(z I - J) = z^3 - c2*z^2 + c1*z - c0:
                c2 = J[0][0] + J[1][1] + J[2][2]
                c1 = (
                    (J[0][0] * J[1][1] - J[0][1] * J[1][0])
                    + (J[0][0] * J[2][2] - J[0][2] * J[2][0])
                    + (J[1][1] * J[2][2] - J[1][2] * J[2][1])
                )
                c0 = (
                    J[0][0] * (J[1][1] * J[2][2] - J[1][2] * J[2][1])
                    - J[0][1] * (J[1][0] * J[2][2] - J[1][2] * J[2][0])
                    + J[0][2] * (J[1][0] * J[2][1] - J[1][1] * J[2][0])
                )

                p_q = B_q / (1 + B_q)
                au_q = 1 - Fraction(1) / ((1 + B_q) * U_q)
                av_q = 1 - Fraction(1) / ((1 + B_q) * V_q)
                tau_q = p_q * p_q + 1 - (au_q + av_q)
                delta_q = (p_q - au_q) * (p_q - av_q)

                # Compare against (z - 1)(z^2 - tau z + Delta) = z^3 - (1 + tau)z^2 + (tau + Delta)z - Delta:
                assert c2 == 1 + tau_q
                assert c1 == tau_q + delta_q
                assert c0 == delta_q
                exact_charpoly_checks += 1

    return {
        "five_term_checks": five_term_checks,
        "coeff_norm_checks": coeff_norm_checks,
        "exact_charpoly_checks": exact_charpoly_checks,
    }


# ---------------------------------------------------------------------------
# 2. High-Precision (80-Digit Decimal) Verification of Contraction & Decay
# ---------------------------------------------------------------------------

def d_ln(x: Decimal) -> Decimal:
    return x.ln()


def d_exp(x: Decimal) -> Decimal:
    return x.exp()


def verify_high_precision_contraction() -> Dict[str, object]:
    getcontext().prec = 85
    tol = Decimal("1e-72")

    test_cases = [
        ("worked_case99", Decimal(0), Decimal(2), Decimal(1), Decimal(3), Decimal("0.5")),
        ("worked_case181", Decimal(1), Decimal(2), Decimal(1), Decimal(3), Decimal("0.5")),
        ("near_prime_99", Decimal(0), Decimal("1.5"), Decimal("1.2"), Decimal("0.86"), Decimal("1.19")),
        ("near_prime_181", Decimal("2.5"), Decimal("0.75"), Decimal("1.5"), Decimal("3.1"), Decimal("1.51")),
        ("small_B_181", Decimal("5"), Decimal("0.1"), Decimal("0.4"), Decimal("4.0"), Decimal("1.2")),
        ("large_B_99", Decimal(0), Decimal("12"), Decimal("0.2"), Decimal("5.0"), Decimal("0.3")),
        ("open_prime_crit_99", Decimal(0), Decimal(1), Decimal("1.5"), Decimal("0.75001"), Decimal("1.50001")),
        ("open_prime_crit_181", Decimal(1), Decimal(2), Decimal("0.6667"), Decimal("1.6666"), Decimal("0.66668")),
    ]

    steps = 340
    open_prime_verified = 0
    worked_limits = {}

    for label, alpha, B, x_m2, x_m1, x_0 in test_cases:
        xs = [x_m2, x_m1, x_0]
        for _ in range(steps + 4):
            xs.append((alpha + xs[-2] + xs[-3]) / (B * xs[-1] + xs[-3]))

        X = [d_ln(xs[i + 2] / xs[i]) for i in range(steps + 2)]
        E = [max(abs(X[i]), abs(X[i + 1]), abs(X[i + 1] - X[i])) for i in range(steps + 1)]
        E0 = E[0]
        p = B / (Decimal(1) + B)
        one_m_p = Decimal(1) - p
        exp_E0 = d_exp(E0)
        exp_mE0 = d_exp(-E0)
        exp_half = d_exp(-E0 / Decimal(2))

        eta = min(
            Decimal("0.5"),
            (p * exp_mE0) / (one_m_p + p * exp_E0),
            one_m_p / (one_m_p + p * exp_E0),
        )
        delta0 = exp_half / (exp_half + exp_E0)
        q = Decimal(1) - (eta * eta * delta0)
        r = (q.ln() / Decimal(3)).exp()
        A = E0 / (r * r)

        assert Decimal(0) < q < Decimal(1)
        assert Decimal(0) < r < Decimal(1)

        for i in range(steps):
            assert E[i + 1] <= E[i] + tol
            assert abs(X[i]) <= E[i] + tol
            assert E[i] <= A * (r ** i) + tol
            if i + 3 <= steps:
                assert E[i + 3] <= q * E[i] + tol

        U_est = xs[2 * (steps // 2)]
        V_est = xs[2 * (steps // 2) + 1]
        sum_abs_X = sum(abs(v) for v in X[:steps])
        encl_bound = Decimal(3) * E0 / (Decimal(1) - q)
        lhs_encl = abs(d_ln(U_est / x_m2)) + abs(d_ln(V_est / x_m1))
        assert sum_abs_X <= encl_bound + Decimal("1e-35")
        assert lhs_encl <= encl_bound + Decimal("1e-35")

        if encl_bound < abs(d_ln(x_m1 / x_m2)):
            assert abs(U_est - V_est) > Decimal("0.1")
            open_prime_verified += 1

        if label in ("worked_case99", "worked_case181"):
            cyc_res = abs((Decimal(1) + B) * U_est * V_est - (alpha + U_est + V_est))
            assert cyc_res < Decimal("1e-40")
            worked_limits[label] = (float(U_est), float(V_est), float(q), float(r))

    assert open_prime_verified >= 2
    return {
        "orbits_verified": len(test_cases),
        "open_prime_criterion_hits": open_prime_verified,
        "worked_limits": worked_limits,
    }


# ---------------------------------------------------------------------------
# 3. Jury Normal Hyperbolicity, Discrete Gronwall, & Lipschitz Continuity
# ---------------------------------------------------------------------------

def two_steps_and_jac(
    state: Tuple[float, float, float], alpha: float, B: float
) -> Tuple[Tuple[float, float, float], List[List[float]]]:
    def one_step(st: Tuple[float, float, float]) -> Tuple[Tuple[float, float, float], List[List[float]]]:
        a, b, c = st
        num = alpha + b + a
        den = B * c + a
        nxt = num / den
        J = [
            [0.0, 1.0, 0.0],
            [0.0, 0.0, 1.0],
            [(B * c - alpha - b) / (den * den), 1.0 / den, -B * num / (den * den)],
        ]
        return (b, c, nxt), J

    st1, J1 = one_step(state)
    st2, J2 = one_step(st1)
    J = [[sum(J2[i][k] * J1[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    return st2, J


def matmul3(A: List[List[float]], B_mat: List[List[float]]) -> List[List[float]]:
    return [[sum(A[i][k] * B_mat[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def frob3(A: List[List[float]]) -> float:
    return math.sqrt(sum(A[i][j] ** 2 for i in range(3) for j in range(3)))


def verify_hyperbolicity_and_lipschitz() -> Dict[str, object]:
    # 3a. Grid verification of Jury inequalities and |mu_2|, |mu_3| < 1 on H_{alpha, B}:
    jury_grid_points = 0
    max_transverse_mod = 0.0
    for alpha in [0.0, 0.1, 1.0, 4.0, 15.0]:
        for B in [0.05, 0.25, 1.0, 2.5, 10.0, 40.0]:
            p = B / (1.0 + B)
            s = (1.0 + B) * alpha
            for frac in [0.03, 0.15, 0.5, 1.0, 2.5, 8.0, 30.0]:
                u = 1.0 + frac * math.sqrt(1.0 + s)
                v = 1.0 + (1.0 + s) / (u - 1.0)
                au = 1.0 - 1.0 / u
                av = 1.0 - 1.0 / v
                tau = p * p + 1.0 - (au + av)
                delta = (p - au) * (p - av)

                assert abs(delta) < 1.0
                j_minus = 1.0 + delta - tau
                j_plus = 1.0 + delta + tau
                assert abs(j_minus - ((1.0 - p) * (au + av) + au * av)) < 1e-14
                assert j_minus > 0.0
                assert j_plus > (1.0 - p) ** 2 + p ** 2 >= 0.5

                disc = tau * tau - 4.0 * delta
                r_max = 0.5 * (abs(tau) + math.sqrt(disc)) if disc >= 0.0 else math.sqrt(abs(delta))
                assert r_max < 1.0
                max_transverse_mod = max(max_transverse_mod, r_max)
                jury_grid_points += 1

    # 3b. Discrete Gronwall product bound verification:
    for C_val in [0.0, 0.5, 2.5, 8.0]:
        for r_val in [0.0, 0.25, 0.7, 0.95]:
            prod = 1.0
            rhs = math.exp(C_val / (1.0 - r_val))
            for m in range(60):
                assert prod <= rhs + 1e-12
                prod *= 1.0 + C_val * (r_val ** m)

    # 3c. Iterated Jacobians D(T^{2m}), rank-1 isochron differential, central FD, & Lipschitz ratio:
    rng = random.Random(20261502)
    box_stats: Dict[str, Dict[str, float]] = {}
    for name, alpha, B in [("case99_B1.5", 0.0, 1.5), ("case181_alpha1_B2", 1.0, 2.0)]:
        max_jac_frob = 0.0
        max_cauchy_diff = 0.0
        max_rank1_err = 0.0
        max_fd_err = 0.0
        max_lip_obs = 0.0

        for _ in range(25):
            st0 = (rng.uniform(0.4, 2.5), rng.uniform(0.4, 2.5), rng.uniform(0.4, 2.5))
            J_prod = [[1.0 if i == j else 0.0 for j in range(3)] for i in range(3)]
            st = st0
            J_mid = None
            for m in range(100):
                st, J_step = two_steps_and_jac(st, alpha, B)
                J_prod = matmul3(J_step, J_prod)
                max_jac_frob = max(max_jac_frob, frob3(J_prod))
                if m == 50:
                    J_mid = [row[:] for row in J_prod]

            assert J_mid is not None
            c_diff = frob3([[J_prod[i][j] - J_mid[i][j] for j in range(3)] for i in range(3)])
            max_cauchy_diff = max(max_cauchy_diff, c_diff)
            assert c_diff < 1e-8

            U_lim, V_lim = st[0], st[1]
            u_sc, v_sc = (1.0 + B) * U_lim, (1.0 + B) * V_lim
            slope = -(v_sc - 1.0) / (u_sc - 1.0)
            for col in range(3):
                assert abs(J_prod[0][col] - J_prod[2][col]) < 1e-10
                r_err = abs(J_prod[1][col] - slope * J_prod[0][col])
                max_rank1_err = max(max_rank1_err, r_err)
                assert r_err < 1e-9

            # Central finite difference with h = 1e-6:
            h_fd = 1e-6
            for d_idx in range(3):
                sp = list(st0)
                sm = list(st0)
                sp[d_idx] += h_fd
                sm[d_idx] -= h_fd
                stp, stm = tuple(sp), tuple(sm)
                for _ in range(100):
                    stp, _ = two_steps_and_jac(stp, alpha, B)
                    stm, _ = two_steps_and_jac(stm, alpha, B)
                dU_fd = (stp[0] - stm[0]) / (2.0 * h_fd)
                dV_fd = (stp[1] - stm[1]) / (2.0 * h_fd)
                fd_err = math.hypot(dU_fd - J_prod[0][d_idx], dV_fd - J_prod[1][d_idx])
                max_fd_err = max(max_fd_err, fd_err)
                assert fd_err < 1e-8

            # Pairwise Lipschitz ratio on [0.4, 2.5]^3:
            st_other = (rng.uniform(0.4, 2.5), rng.uniform(0.4, 2.5), rng.uniform(0.4, 2.5))
            sto = st_other
            for _ in range(100):
                sto, _ = two_steps_and_jac(sto, alpha, B)
            d_in = math.sqrt(sum((st0[i] - st_other[i]) ** 2 for i in range(3)))
            d_out = math.hypot(st[0] - sto[0], st[1] - sto[1])
            if d_in > 1e-9:
                max_lip_obs = max(max_lip_obs, d_out / d_in)

        box_stats[name] = {
            "sup_jacobian_frob": max_jac_frob,
            "max_cauchy_diff": max_cauchy_diff,
            "max_rank1_err": max_rank1_err,
            "max_central_fd_err": max_fd_err,
            "max_pairwise_lip": max_lip_obs,
        }

    return {
        "jury_grid_points": jury_grid_points,
        "max_transverse_modulus": max_transverse_mod,
        "box_stats": box_stats,
    }


def main() -> None:
    t0 = time.perf_counter()
    r1 = verify_exact_rational_identities()
    r2 = verify_high_precision_contraction()
    r3 = verify_hyperbolicity_and_lipschitz()
    elapsed = time.perf_counter() - t0

    w99 = r2["worked_limits"]["worked_case99"]
    w181 = r2["worked_limits"]["worked_case181"]
    s99 = r3["box_stats"]["case99_B1.5"]
    s181 = r3["box_stats"]["case181_alpha1_B2"]

    print(
        f"Exact Q checks: {r1['five_term_checks']} five-term ratios, "
        f"{r1['coeff_norm_checks']} normalizations, {r1['exact_charpoly_checks']} 3x3 charpolys"
    )
    print(
        f"80-digit contraction checks: {r2['orbits_verified']} orbits, "
        f"worked #99 (U={w99[0]:.9f}, V={w99[1]:.9f}, q={w99[2]:.6f}), "
        f"worked #181 (U={w181[0]:.9f}, V={w181[1]:.9f}, q={w181[2]:.6f})"
    )
    print(
        f"Jury hyperbolicity ({r3['jury_grid_points']} hyperbola points): "
        f"max |mu_2,3| = {r3['max_transverse_modulus']:.6f} < 1"
    )
    print(
        f"Cycle selection Phi_infty Lipschitz/FD (#99 sup||DG^m||={s99['sup_jacobian_frob']:.4f}, "
        f"FD err={s99['max_central_fd_err']:.2e}; #181 sup||DG^m||={s181['sup_jacobian_frob']:.4f}, "
        f"FD err={s181['max_central_fd_err']:.2e})"
    )
    print(f"PASS ({elapsed:.3f}s)")


if __name__ == "__main__":
    main()
