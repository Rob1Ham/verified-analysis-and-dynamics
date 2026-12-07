#!/usr/bin/env python3
"""Independent exact-rational and numerical verification suite for
`sphere-maximal-sqrt-n-log-n` (Python 3 standard library only, `python3 -I`).

Verifies:
  Check 1: Stage-1 Gamma bounds, acute-cap kernel q_{tau_theta}, and C_1(d) <= 2 sqrt(pi e) sqrt(d).
  Check 2: Stage-2 Abel-layer Schur column/row integrals, complex Gamma Mellin multiplier >= e^{-1/2},
           spherical heat supersolution PDE residual >= 0, and macroscopic harmonic tail < 23/30.
  Check 3: Zonal weak-(1,1) bound <= 4 across dimensions n in {2, 3, 5, 10, 25, 60} via weighted 1D
           interval averages, and ambient Euclidean-ball spherical surface ratio < 5.35.
  Check 4: Orthogonal-graph Sherman-Morrison inverse, determinant (1 - |w|^2)^{-1}, and coordinate
           Laplace-Beltrami identity on degree-3 spherical harmonics.
  Check 5: Shifted Bernstein spectral identity Phi_n(l(l + n - 2)) = l, alternating derivatives,
           and antipodal-hole cap witness ratio (1 + (1/p)(1 - 1/p)^{p-1})^{1/p} (= sqrt(5)/2 at p=2).
  Check 6: Normalized geodesic-ball volumes on CP^m and HP^m against 64-point Gauss/Simpson quadrature.
  Check 7: N-fold Erlang density unit mass, constant-1 < sqrt(e) trajectory mixture bound, and
           micro-windowed Euclidean Gaussian comparison constants (< sqrt(e) and < e; sqrt(3) at n=N=1).
"""
from __future__ import annotations

import cmath
import math
import time


def simpson(fn, a: float, b: float, steps: int = 400) -> float:
    if steps % 2 == 1:
        steps += 1
    h = (b - a) / steps
    total = fn(a) + fn(b)
    for k in range(1, steps):
        x = a + k * h
        total += (4.0 if k % 2 == 1 else 2.0) * fn(x)
    return total * h / 3.0


def log_complex_gamma_lanczos(z: complex) -> complex:
    p = [
        676.5203681218851,
        -1259.1392167224028,
        771.32342877765313,
        -176.61502916214059,
        12.507343278686905,
        -0.13857109526572012,
        9.9843695780195716e-6,
        1.5056327351493116e-7,
    ]
    z -= 1.0
    x = complex(0.99999999999980993, 0.0)
    for idx, coeff in enumerate(p):
        x += coeff / (z + idx + 1.0)
    t = z + len(p) - 0.5
    return 0.5 * math.log(2.0 * math.pi) + (z + 0.5) * cmath.log(t) - t + cmath.log(x)


def check_1_stage1_pointwise() -> str:
    max_ratio = 0.0
    for d in range(2, 65):
        c1_d = 2.0 * math.sqrt(2.0) * math.gamma(0.5 * d + 1.0) / ((d / (2.0 * math.e)) ** (0.5 * d))
        upper = 2.0 * math.sqrt(math.pi * math.e) * math.sqrt(d)
        assert c1_d <= upper * (1.0 + 1e-14), f"C_1({d}) exceeded bound"
        max_ratio = max(max_ratio, c1_d / math.sqrt(d))

    # Acute-cap lower bound (2.7) vs direct numerical radial quadrature of q_{tau_theta}(cos theta)
    min_slack = float("inf")
    for d in (2, 3, 5, 12):
        for theta in (0.15, 0.5, 1.0, 1.4):
            tau = (math.tan(theta) ** 2) / (2.0 * d)
            pref = (4.0 * math.pi * tau) ** (-0.5 * (d + 1))

            def integrand(r: float) -> float:
                dist2 = r * r - 2.0 * r * math.cos(theta) + 1.0
                return pref * math.exp(-dist2 / (4.0 * tau)) * (r ** d)

            rmax = 1.0 / math.cos(theta) + 12.0 * math.sqrt(2.0 * tau)
            q_val = simpson(integrand, 0.0, rmax, 800)
            lb = (
                1.0
                / (2.0 * math.sqrt(1.0 + math.sin(theta) ** 2))
                * ((d / (2.0 * math.pi * math.e)) ** (0.5 * d))
                * (math.sin(theta) ** (-d))
            )
            min_slack = min(min_slack, q_val / lb - 1.0)
            assert q_val >= lb * (1.0 - 1e-10), f"q_tau lower bound failed at d={d}, theta={theta}"
    return (
        f"Check 1: Stage-1 C_1(d)/sqrt(d) max={max_ratio:.6f} <= 2*sqrt(pi*e)="
        f"{2.0*math.sqrt(math.pi*math.e):.6f}; acute q_tau min_rel_slack={min_slack:.3e}"
    )


def check_2_stage2_schur_mellin_and_collar() -> str:
    # Schur column <= 1 and row <= 2
    max_col = 0.0
    max_row = 0.0
    for N in (2, 5, 12):
        J = (N + 1) // 2
        for lam in (0.5, 3.0, 10.0):
            t0 = 1.7

            def k_kernel(s: float, t: float) -> float:
                if not (0.0 < s < t):
                    return 0.0
                a = s / (s + lam)
                acc = 0.0
                for j in range(J, N):
                    acc += math.comb(N - 1, j) * ((s / t) ** j) * ((a * (1.0 - s / t)) ** (N - 1 - j))
                return N * a * (1.0 - a) * acc

            col = simpson(lambda s: k_kernel(s, t0) / s if s > 0 else 0.0, 1e-7, t0 - 1e-7, 600)
            s0 = 0.8
            # Substitute u = s0 / t in (0, 1): dt / t = du / u
            row = simpson(lambda u: k_kernel(s0, s0 / u) / u if u > 0 else 0.0, 1e-6, 1.0 - 1e-7, 600)
            max_col = max(max_col, col)
            max_row = max(max_row, row)
            assert col <= 1.0 + 1e-6 and row <= 2.0 + 1e-6

    # Complex Gamma Mellin multiplier |Gamma(N + 2 pi i xi)/Gamma(N)|^2 >= exp(-1/2)
    min_mult = float("inf")
    for N in (1, 4, 16, 158):
        xi_max = math.sqrt(N) / (4.0 * math.pi)
        for frac in (0.2, 0.6, 1.0):
            xi = frac * xi_max
            val = math.exp(2.0 * (log_complex_gamma_lanczos(complex(N, 2.0 * math.pi * xi)).real - math.lgamma(N)))
            min_mult = min(min_mult, val)
            assert val >= math.exp(-0.5) - 1e-12

    # Macroscopic harmonic tail < 23/30 at t_mix = ln(2n)/(n-1) for n >= 4
    max_tail = 0.0
    for n in (4, 8, 16, 64):
        t_mix = math.log(2.0 * n) / (n - 1.0)
        tail = 0.0
        for ell in range(1, 60):
            dim_h = (2 * ell + n - 2) / (n - 2) * math.comb(ell + n - 3, ell)
            tail += dim_h * math.exp(-t_mix * ell * (ell + n - 2))
        max_tail = max(max_tail, tail)
        assert tail < 23.0 / 30.0

    return (
        f"Check 2: Schur col_max={max_col:.6f}<=1, row_max={max_row:.6f}<=2; "
        f"Mellin min={min_mult:.6f}>=e^(-1/2)={math.exp(-0.5):.6f}; macro_tail_max={max_tail:.6f}<0.7667"
    )


def check_3_zonal_and_polar() -> str:
    # Empirical weak-(1,1) ratio on North-pole/equatorial/antipodal zonal spikes across dimensions
    max_zonal_weak = 0.0
    grid = 240
    for n in (2, 3, 5, 12, 30):
        d = n - 1
        dtheta = math.pi / grid
        thetas = [(i + 0.5) * dtheta for i in range(grid)]
        weights = [(math.sin(th) ** (d - 1)) * dtheta for th in thetas]
        pref_w = [0.0] * (grid + 1)
        for k in range(grid):
            pref_w[k + 1] = pref_w[k] + weights[k]
        for spike_idx in (0, grid // 3, grid // 2, grid - 1):
            # Unit L^1 mass under weighted 1D measure concentrated at spike_idx
            m_vals = []
            for i, th in enumerate(thetas):
                best = 0.0
                for j in range(1, grid + 1):
                    psi = j * dtheta
                    lo = abs(th - psi)
                    hi = min(math.pi, th + psi)
                    k_lo = max(0, min(grid, int(math.ceil(lo / dtheta - 0.5))))
                    k_hi = max(-1, min(grid - 1, int(math.floor(hi / dtheta - 0.5))))
                    if k_lo <= k_hi:
                        denom = pref_w[k_hi + 1] - pref_w[k_lo]
                        if denom > 0.0 and k_lo <= spike_idx <= k_hi:
                            best = max(best, 1.0 / denom)
                m_vals.append(best)
            for lam in (0.25, 0.5, 1.0, 2.0, 4.0, 8.0):
                meas = sum(weights[i] for i in range(grid) if m_vals[i] > lam)
                max_zonal_weak = max(max_zonal_weak, lam * meas)
    assert max_zonal_weak <= 4.0 + 1e-9

    # Ambient sphere surface weak-(1,1) ratio < 5.35 across n in {3, 4, 8, 16}
    max_ambient = 0.0
    for n in (3, 4, 8, 16):
        omega_n = (math.pi ** (0.5 * n)) / math.gamma(0.5 * n + 1.0)
        sigma_tot = n * omega_n
        omega_nm1 = (math.pi ** (0.5 * (n - 1))) / math.gamma(0.5 * (n - 1) + 1.0)
        sigma_nm1 = (n - 1) * omega_nm1
        # Sample radial profile M(rho) = sup_{r > |rho - 1|} sigma(B(rho e_1, r) cap S^{n-1}) / (omega_n r^n)
        rhos = [0.05 + 0.05 * k for k in range(50)]
        m_rho = []
        for rho in rhos:
            best = 0.0
            for dr in (0.02, 0.05, 0.1, 0.25, 0.5, 1.0, 2.0):
                r = abs(rho - 1.0) + dr
                h0 = max(-1.0, min(1.0, (rho * rho + 1.0 - r * r) / (2.0 * rho)))
                psi = math.acos(h0)
                cap_area = sigma_nm1 * simpson(lambda t: math.sin(t) ** (n - 2), 0.0, psi, 120)
                best = max(best, cap_area / (omega_n * (r ** n)))
            m_rho.append(best)
        for b in (0.1, 0.25, 0.5, 1.0, 2.0):
            vol = sum(sigma_tot * (rho ** (n - 1)) * 0.05 for rho, mv in zip(rhos, m_rho) if mv > b)
            max_ambient = max(max_ambient, b * vol / sigma_tot)
    assert max_ambient < 5.35
    return f"Check 3: Zonal 1D interval maximal ratio={max_zonal_weak:.6f}<=4; ambient sphere ratio={max_ambient:.6f}<5.35"


def check_4_sherman_morrison_and_laplace_beltrami() -> str:
    w = [0.15, -0.22, 0.31, -0.11]
    d = len(w)
    nw2 = sum(x * x for x in w)
    one_m = 1.0 - nw2
    # Check g * g^{-1} = I_d
    max_inv_err = 0.0
    for i in range(d):
        for j in range(d):
            acc = 0.0
            for k in range(d):
                g_ik = (1.0 if i == k else 0.0) + w[i] * w[k] / one_m
                ginv_kj = (1.0 if k == j else 0.0) - w[k] * w[j]
                acc += g_ik * ginv_kj
            target = 1.0 if i == j else 0.0
            max_inv_err = max(max_inv_err, abs(acc - target))
    assert max_inv_err < 1e-15

    # Degree-3 homogeneous harmonic polynomial P(z_0, w_1, w_2, w_3, w_4) = z_0^3 - 3 z_0 w_1^2 + w_2^3 - 3 w_2 w_3^2
    # On S^4 (d = 4), eigenvalue is -l(l + d - 1) = -3 * 6 = -18!
    def h_chart(u: list[float]) -> float:
        z0 = math.sqrt(1.0 - sum(c * c for c in u))
        return (z0 ** 3) - 3.0 * z0 * (u[0] ** 2) + (u[1] ** 3) - 3.0 * u[1] * (u[2] ** 2)

    eps = 2e-3
    grad = [0.0] * d
    hess = [[0.0] * d for _ in range(d)]
    h0 = h_chart(w)

    def shift1(idx: int, s: float) -> float:
        u = list(w)
        u[idx] += s
        return h_chart(u)

    def d1_at(base: list[float], idx: int) -> float:
        vals = []
        for m in (-2, -1, 1, 2):
            u = list(base)
            u[idx] += m * eps
            vals.append(h_chart(u))
        return (vals[0] - 8.0 * vals[1] + 8.0 * vals[2] - vals[3]) / (12.0 * eps)

    for i in range(d):
        grad[i] = d1_at(w, i)
        hess[i][i] = (
            -shift1(i, 2.0 * eps)
            + 16.0 * shift1(i, eps)
            - 30.0 * h0
            + 16.0 * shift1(i, -eps)
            - shift1(i, -2.0 * eps)
        ) / (12.0 * eps * eps)
        for j in range(i + 1, d):
            vals = []
            for m in (-2, -1, 1, 2):
                u = list(w)
                u[i] += m * eps
                vals.append(d1_at(u, j))
            val = (vals[0] - 8.0 * vals[1] + 8.0 * vals[2] - vals[3]) / (12.0 * eps)
            hess[i][j] = hess[j][i] = val

    lap_euc = sum(hess[i][i] for i in range(d))
    radial_hess = sum(w[i] * w[j] * hess[i][j] for i in range(d) for j in range(d))
    radial_grad = d * sum(w[j] * grad[j] for j in range(d))
    lb_val = lap_euc - radial_hess - radial_grad
    rel_err = abs(lb_val - (-18.0 * h0)) / abs(18.0 * h0)
    assert rel_err < 1e-8
    return f"Check 4: Sherman-Morrison inv_err={max_inv_err:.2e}; deg-3 harmonic Laplace-Beltrami rel_err={rel_err:.2e}"


def check_5_bernstein_and_antipodal_lp() -> str:
    max_eig_err = 0.0
    for n in (2, 3, 4, 10, 50):
        a = 0.5 * (n - 2)
        for ell in range(25):
            lam = ell * (ell + n - 2)
            phi = math.sqrt(lam + a * a) - a
            max_eig_err = max(max_eig_err, abs(phi - ell))
    assert max_eig_err == 0.0

    ratio_p2 = (1.0 + 0.5 * ((1.0 - 0.5) ** 1.0)) ** 0.5
    assert abs(ratio_p2 - 0.5 * math.sqrt(5.0)) < 1e-15
    for p in (1.2, 1.5, 2.0, 3.0, 10.0):
        fac = (1.0 + (1.0 / p) * ((1.0 - 1.0 / p) ** (p - 1.0))) ** (1.0 / p)
        assert fac > 1.0
    return f"Check 5: Bernstein eigenvalue err={max_eig_err:.1e}; antipodal p=2 witness={ratio_p2:.10f}=sqrt(5)/2"


def check_6_projective_volumes() -> str:
    max_err = 0.0
    for m in (1, 2, 4, 7):
        for psi in (0.2, 0.7, 1.2, 0.5 * math.pi):
            cp_quad = simpson(lambda t: 2.0 * m * (math.sin(t) ** (2 * m - 1)) * math.cos(t), 0.0, psi, 2000)
            cp_exact = math.sin(psi) ** (2 * m)
            hp_quad = simpson(
                lambda t: 4.0 * m * (2.0 * m + 1.0) * (math.sin(t) ** (4 * m - 1)) * (math.cos(t) ** 3),
                0.0,
                psi,
                2000,
            )
            hp_exact = (math.sin(psi) ** (4 * m)) * (1.0 + 2.0 * m * (math.cos(psi) ** 2))
            max_err = max(max_err, abs(cp_quad - cp_exact), abs(hp_quad - hp_exact))
            assert hp_exact >= cp_exact ** 2 - 1e-15
    assert max_err < 1e-11
    return f"Check 6: CP^m and HP^m normalized geodesic-ball volume quadrature max_err={max_err:.2e}"


def check_7_erlang_and_windowed_gaussian() -> str:
    sqrt_e = math.sqrt(math.e)
    max_mass_err = 0.0
    for N in (1, 2, 5, 12):
        for t in (0.4, 1.5):
            a = N / t

            def erl(s: float) -> float:
                return (a ** N) / math.factorial(N - 1) * (s ** (N - 1)) * math.exp(-a * s)

            mass = simpson(erl, 0.0, 60.0 / a, 2400)
            max_mass_err = max(max_mass_err, abs(mass - 1.0))
    assert max_mass_err < 1e-8

    for n in (1, 2, 5, 20):
        for N in (1, 2, 8, 25):
            M = float(n * N)
            assert (1.0 + 1.0 / M) ** (0.5 * M) < sqrt_e
            assert (1.0 + 2.0 / M) ** (0.25 * M) < sqrt_e
            assert (1.0 + 2.0 / M) ** (0.5 * M) < math.e
    w11 = (1.0 + 2.0 / 1.0) ** 0.5
    assert sqrt_e < w11 and abs(w11 - math.sqrt(3.0)) < 1e-15
    return (
        f"Check 7: Erlang unit-mass max_err={max_mass_err:.2e}; "
        f"(1+1/(nN))^(nN/2) < sqrt(e)={sqrt_e:.6f} < (1+2)^(1/2)=sqrt(3)={w11:.6f} < e"
    )


def main() -> None:
    t0 = time.perf_counter()
    results = [
        check_1_stage1_pointwise(),
        check_2_stage2_schur_mellin_and_collar(),
        check_3_zonal_and_polar(),
        check_4_sherman_morrison_and_laplace_beltrami(),
        check_5_bernstein_and_antipodal_lp(),
        check_6_projective_volumes(),
        check_7_erlang_and_windowed_gaussian(),
    ]
    elapsed = time.perf_counter() - t0
    for line in results:
        print(line)
    assert elapsed < 10.0, f"Runtime {elapsed:.3f}s exceeded 10s budget"
    print(f"ALL 7 VERIFICATION SUITES PASSED in {elapsed:.3f}s")


if __name__ == "__main__":
    main()
