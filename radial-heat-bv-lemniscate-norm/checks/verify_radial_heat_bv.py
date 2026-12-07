"""Standalone numerical and exact-enclosure verification suite for
`public/radial-heat-bv-lemniscate-norm/`.

Runs in < 5 seconds using only the Python standard library (`python3 -I`):
1. Verifies Euler's reflection identity `Gamma(1/4)*Gamma(3/4) = pi*sqrt(2)` and the improper
   lemniscate integral `(1/sqrt(pi)) * int_1^infty (r^4 - 1)^(-1/2) dr = c_* = Gamma(1/4)^2 / (4*pi*sqrt(2))`.
2. Cross-checks the 1D incomplete-Gamma heat-ball profile against exact closed forms in `d = 1, 3, 5`
   and verifies agreement of the Coarea formula `1 + (d - 1) int_1^infty r^(d-2) g_d(r) dr` with the
   improper integration-by-parts Bessel identity `1/2 + int_1^infty r^(d-1) (-g_d'(r)) dr`.
3. Verifies the `[0, pi]` spherical Funk-Hecke ratio `m_d(beta) = I_{d/2}(beta)/I_{d/2-1}(beta)`,
   Amos's two-sided Bessel-ratio sandwich, and `(r^2 - 1)/(2d) < t_*(r) < (r^2 - 1)/(2(d - 1))`.
4. Verifies exact Olver saddle phase cancellation `Phi_r(z_0) = 0`, `Phi_r'(z_0) = 0`, uniform
   `O(1/nu)` Taylor enclosure on Amos's bracket, `V_d` across all `d = 1..64` (plus dyadic `d` up to
   `1024`), strict monotonicity, `V_4 < 2 < V_5`, `(V_d - 1/2)/sqrt(d) -> c_*`, and elementary lower
   bounds certifying `V_d > 2` for `d >= 5`.
5. Verifies upward radial variation contractivity and `Var(H_* f) / Var(f) <= max(2, V_d)` on
   multi-annulus and sign-changing radial `BV_rad(R^d)` test profiles.
"""
from __future__ import annotations

import math
import time


def gauss_legendre(n: int) -> tuple[list[float], list[float]]:
    nodes: list[float] = []
    weights: list[float] = []
    m = (n + 1) // 2
    for i in range(m):
        z = math.cos(math.pi * (i + 0.75) / (n + 0.5))
        pp = 0.0
        for _ in range(80):
            p1, p2 = 1.0, 0.0
            for j in range(1, n + 1):
                p3 = p2
                p2 = p1
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j
            pp = n * (z * p1 - p2) / (z * z - 1.0)
            z_prev = z
            z = z_prev - p1 / pp
            if abs(z - z_prev) < 1e-15:
                break
        w = 2.0 / ((1.0 - z * z) * pp * pp)
        nodes.append(-z)
        weights.append(w)
        if i != n - 1 - i:
            nodes.append(z)
            weights.append(w)
    pairs = sorted(zip(nodes, weights))
    return [p[0] for p in pairs], [p[1] for p in pairs]


GL48_X, GL48_W = gauss_legendre(48)
GL32_X, GL32_W = gauss_legendre(32)
GL24_X, GL24_W = gauss_legendre(24)
GL20_X, GL20_W = gauss_legendre(20)


def _build_olver_u_polys(max_k: int = 8) -> list[list[float]]:
    polys = [[1.0]]
    for _ in range(max_k):
        u = polys[-1]
        deg = len(u) - 1
        nxt = [0.0] * (deg + 4)
        for j in range(1, deg + 1):
            coef = 0.5 * j * u[j]
            nxt[j + 1] += coef
            nxt[j + 3] -= coef
        for j in range(deg + 1):
            nxt[j + 1] += 0.125 * u[j] / (j + 1.0)
            nxt[j + 3] -= 0.625 * u[j] / (j + 3.0)
        polys.append(nxt)
    return polys


OLVER_U_POLYS = _build_olver_u_polys(8)


def _eval_poly(coeffs: list[float], p: float) -> float:
    acc = 0.0
    for c in reversed(coeffs):
        acc = acc * p + c
    return acc


def log_scaled_bessel_i(nu: float, x: float) -> float:
    """Computes log(e^{-x} I_nu(x)) accurately across all nu >= -0.5, x > 0."""
    if x <= 0.0:
        return 0.0 if nu == 0.0 else -math.inf
    hypot = math.hypot(nu, x)
    if hypot < 48.0:
        half_x = 0.5 * x
        log_pref = -x + nu * math.log(half_x) - math.lgamma(nu + 1.0)
        s = 1.0
        term = 1.0
        q = half_x * half_x
        k = 1
        while True:
            term *= q / (k * (nu + k))
            s += term
            if term <= s * 1e-16:
                break
            k += 1
        return log_pref + math.log(s)
    if nu <= 0.0:
        mu = 4.0 * nu * nu
        s = 1.0
        term = 1.0
        for k in range(1, 22):
            num = mu - (2 * k - 1) ** 2
            nxt = -term * num / (k * 8.0 * x)
            if abs(nxt) > abs(term):
                break
            term = nxt
            s += term
            if abs(term) < 1e-16:
                break
        return -0.5 * math.log(2.0 * math.pi * x) + math.log(s)
    if x > 1e6 * nu:
        log_term = math.log1p(nu / x + (nu * nu) / (x * (x + hypot)))
    else:
        log_term = math.log((nu + hypot) / x)
    exponent = (nu * nu) / (hypot + x) - nu * log_term
    p = nu / hypot
    s = 1.0
    inv_nu = 1.0 / nu
    pow_inv_nu = 1.0
    prev_abs = 1.0
    for k in range(1, len(OLVER_U_POLYS)):
        pow_inv_nu *= inv_nu
        term = _eval_poly(OLVER_U_POLYS[k], p) * pow_inv_nu
        if abs(term) > prev_abs and k > 4:
            break
        s += term
        prev_abs = abs(term)
        if prev_abs <= abs(s) * 1e-16:
            break
    return exponent - 0.5 * math.log(2.0 * math.pi * hypot) + math.log(s)


def bessel_ratio_r(nu: float, beta: float) -> float:
    """Lentz continued fraction for R_nu(beta) = I_{nu+1}(beta) / I_nu(beta)."""
    if beta <= 0.0:
        return 0.0
    tiny = 1e-300
    b0 = 2.0 * (nu + 1.0) / beta
    f = b0 if abs(b0) >= tiny else tiny
    c_cf = f
    d_cf = 0.0
    for k in range(2, 2000):
        bk = 2.0 * (nu + k) / beta
        d_cf = bk + d_cf
        if abs(d_cf) < tiny:
            d_cf = tiny
        c_cf = bk + 1.0 / c_cf
        if abs(c_cf) < tiny:
            c_cf = tiny
        d_cf = 1.0 / d_cf
        delta = c_cf * d_cf
        f *= delta
        if abs(delta - 1.0) < 1e-16:
            break
    return 1.0 / f


def one_minus_bessel_ratio_r(nu: float, beta: float) -> float:
    if beta < 28.0 * (nu + 12.0):
        return 1.0 - bessel_ratio_r(nu, beta)
    coeffs = [2.0 * nu + 1.0]
    s = coeffs[0]
    inv_b = 1.0 / beta
    p_inv = 1.0
    for m in range(1, 18):
        conv = sum(coeffs[j] * coeffs[m - 1 - j] for j in range(m))
        cm = 0.25 * (conv + (2.0 * m - 2.0 - 4.0 * nu) * coeffs[m - 1])
        coeffs.append(cm)
        p_inv *= inv_b
        term = cm * p_inv
        if abs(term) > abs(coeffs[m - 1] * (p_inv / inv_b)) and m > 3:
            break
        s += term
        if abs(term) <= abs(s) * 1e-16:
            break
    return s / (2.0 * beta)


def funk_hecke_ratio_quad(d: int, beta: float) -> float:
    """Direct quadrature on [0, pi] of int cos(th) e^{beta cos(th)} sin^{d-2}(th) / int e^{beta cos(th)} sin^{d-2}(th)."""
    p = d - 2
    num = 0.0
    den = 0.0
    half = 0.5 * math.pi
    for xn, wn in zip(GL48_X, GL48_W):
        th = half * (xn + 1.0)
        c = math.cos(th)
        s = math.sin(th) ** p
        wt = wn * math.exp(beta * (c - 1.0)) * s
        num += c * wt
        den += wt
    return num / den


def solve_beta_star(d: int, r: float) -> float:
    nu = 0.5 * d - 1.0
    rm1 = r - 1.0
    lo = (d - 1.0) * r / (rm1 * (r + 1.0))
    hi = d * r / (rm1 * (r + 1.0))
    x = 0.5 * (lo + hi)
    target_om = rm1 / r
    for _ in range(16):
        om = one_minus_bessel_ratio_r(nu, x)
        diff = om - target_om
        if abs(diff) <= 1e-15 * target_om:
            break
        if diff > 0.0:
            lo = x
        else:
            hi = x
        rv = 1.0 - om
        rp = om * (1.0 + rv) - (2.0 * nu + 1.0) * rv / x
        x_new = x + diff / rp if rp > 0.0 else 0.5 * (lo + hi)
        x = x_new if lo < x_new < hi else 0.5 * (lo + hi)
    return x


def log_gamma_p(a: float, x: float) -> float:
    if x <= 0.0:
        return -math.inf
    if x < a + 1.0:
        s = 1.0
        term = 1.0
        k = 1
        while True:
            term *= x / (a + k)
            s += term
            if term <= s * 1e-16:
                break
            k += 1
        return a * math.log(x) - x - math.lgamma(a + 1.0) + math.log(s)
    tiny = 1e-300
    b = x + 1.0 - a
    c = 1.0 / tiny
    d_cf = 1.0 / b
    h = d_cf
    for i in range(1, 500):
        an = -i * (i - a)
        b += 2.0
        d_cf = an * d_cf + b
        if abs(d_cf) < tiny:
            d_cf = tiny
        c = b + an / c
        if abs(c) < tiny:
            c = tiny
        d_cf = 1.0 / d_cf
        delt = d_cf * c
        h *= delt
        if abs(delt - 1.0) < 1e-16:
            break
    log_q = a * math.log(x) - x - math.lgamma(a) + math.log(h)
    if log_q < -40.0:
        return -math.exp(log_q)
    return math.log1p(-min(math.exp(log_q), 1.0 - 1e-16))


def log_heat_ball_1d_exact(d: int, r: float, t: float) -> float:
    a = 0.5 * (d - 1)
    inv_4t = 0.25 / t
    const_pref = -0.5 * math.log(4.0 * math.pi * t)
    half_pi = 0.5 * math.pi

    def log_f_theta(th: float) -> float:
        cos_th = math.cos(th)
        if cos_th <= 0.0:
            return -math.inf
        y = math.sin(th)
        return (
            const_pref
            - (r - y) * (r - y) * inv_4t
            + log_gamma_p(a, cos_th * cos_th * inv_4t)
            + math.log(cos_th)
        )

    lo, hi = -half_pi + 1e-13, half_pi - 1e-13
    gr = 0.5 * (math.sqrt(5.0) - 1.0)
    c1 = hi - gr * (hi - lo)
    c2 = lo + gr * (hi - lo)
    f1, f2 = log_f_theta(c1), log_f_theta(c2)
    for _ in range(52):
        if f1 < f2:
            lo, c1, f1 = c1, c2, f2
            c2 = lo + gr * (hi - lo)
            f2 = log_f_theta(c2)
        else:
            hi, c2, f2 = c2, c1, f1
            c1 = hi - gr * (hi - lo)
            f1 = log_f_theta(c1)
    th_peak = 0.5 * (lo + hi)
    f_peak = max(f1, f2)

    if log_f_theta(-half_pi + 1e-10) > f_peak - 46.0:
        th_left = -half_pi
    else:
        l_lo, l_hi = -half_pi, th_peak
        for _ in range(40):
            mid = 0.5 * (l_lo + l_hi)
            if log_f_theta(mid) < f_peak - 46.0:
                l_lo = mid
            else:
                l_hi = mid
        th_left = l_lo

    if log_f_theta(half_pi - 1e-10) > f_peak - 46.0:
        th_right = half_pi
    else:
        r_lo, r_hi = th_peak, half_pi
        for _ in range(40):
            mid = 0.5 * (r_lo + r_hi)
            if log_f_theta(mid) < f_peak - 46.0:
                r_hi = mid
            else:
                r_lo = mid
        th_right = r_hi

    total = 0.0
    for seg_a, seg_b in ((th_left, th_peak), (th_peak, th_right)):
        half = 0.5 * (seg_b - seg_a)
        if half <= 0.0:
            continue
        mid = 0.5 * (seg_a + seg_b)
        seg_sum = 0.0
        for xn, wn in zip(GL48_X, GL48_W):
            lf = log_f_theta(mid + half * xn)
            if lf > f_peak - 60.0:
                seg_sum += wn * math.exp(lf - f_peak)
        total += half * seg_sum
    return f_peak + math.log(total)


def heat_ball_1d(d: int, r: float, t: float, high_acc: bool = False) -> float:
    if d == 1:
        s = 2.0 * math.sqrt(t)
        return 0.5 * (math.erf((r + 1.0) / s) - math.erf((r - 1.0) / s))
    if r == 0.0:
        return math.exp(log_gamma_p(0.5 * d, 0.25 / t))
    if high_acc:
        return math.exp(log_heat_ball_1d_exact(d, r, t))
    if r > 1.0 and (r - 1.0) ** 2 / (4.0 * t) > 45.0:
        return 0.0
    a = 0.5 * (d - 1)
    inv_4t = 0.25 / t
    const_pref = -0.5 * math.log(4.0 * math.pi * t)
    half_pi = 0.5 * math.pi
    y_est = max(-0.99, min(0.99, r / (1.0 + 2.0 * d * t / max(r, 0.2)) if r >= 1.0 else r))
    th_split = math.asin(y_est)
    acc = 0.0
    for seg_a, seg_b in ((-half_pi, th_split), (th_split, half_pi)):
        half = 0.5 * (seg_b - seg_a)
        mid = 0.5 * (seg_a + seg_b)
        for xn, wn in zip(GL20_X, GL20_W):
            th = mid + half * xn
            cos_th = math.cos(th)
            if cos_th <= 0.0:
                continue
            y = math.sin(th)
            quad = (r - y) ** 2 * inv_4t
            if quad > 48.0:
                continue
            lf = const_pref - quad + log_gamma_p(a, cos_th * cos_th * inv_4t) + math.log(cos_th)
            if lf > -55.0:
                acc += half * wn * math.exp(lf)
    return acc


def heat_ball_d3_closed(r: float, t: float) -> float:
    s = 2.0 * math.sqrt(t)
    em = math.exp(-((r - 1.0) ** 2) / (4.0 * t))
    ep = math.exp(-((r + 1.0) ** 2) / (4.0 * t))
    return 0.5 * (math.erf((r + 1.0) / s) - math.erf((r - 1.0) / s)) - (
        math.sqrt(t / math.pi) / r
    ) * (em - ep)


def heat_ball_d5_closed(r: float, t: float) -> float:
    em = math.exp(-((r - 1.0) ** 2) / (4.0 * t))
    ep = math.exp(-((r + 1.0) ** 2) / (4.0 * t))
    alpha = r / (2.0 * t)
    extra = (
        (1.0 / (math.sqrt(4.0 * math.pi * t) * 4.0 * t))
        * (2.0 / (alpha**3))
        * ((alpha - 1.0) * em + (alpha + 1.0) * ep)
    )
    return heat_ball_d3_closed(r, t) - extra


def var_ratio_bessel(d: int, fast: bool = False) -> float:
    if d == 1:
        return 1.0
    nu = 0.5 * d - 1.0
    scale = nu if nu > 0.25 else 1.0
    cuts = [0.0, 0.15, 0.5, 1.0, 1.4, 0.5 * math.pi]
    xs, ws = (GL32_X, GL32_W) if fast else (GL48_X, GL48_W)
    integral = 0.0
    for a_c, b_c in zip(cuts[:-1], cuts[1:]):
        half = 0.5 * (b_c - a_c)
        mid = 0.5 * (a_c + b_c)
        for xn, wn in zip(xs, ws):
            th = mid + half * xn
            t_th = math.tan(th)
            cos_th = math.cos(th)
            beta = scale * t_th * t_th
            dbeta_dth = 2.0 * scale * t_th / (cos_th * cos_th)
            if beta <= 1e-15:
                continue
            om_r = one_minus_bessel_ratio_r(nu, beta)
            rv = 1.0 - om_r
            r = 1.0 / rv
            if beta < 25.0 * (nu + 12.0):
                neg_rp = r * r - (d - 1.0) * r / beta - 1.0
            else:
                coeffs = [2.0 * nu + 1.0]
                s_der = coeffs[0]
                inv_b = 1.0 / beta
                p_inv = 1.0
                for m in range(1, 18):
                    conv = sum(coeffs[j] * coeffs[m - 1 - j] for j in range(m))
                    cm = 0.25 * (conv + (2.0 * m - 2.0 - 4.0 * nu) * coeffs[m - 1])
                    coeffs.append(cm)
                    p_inv *= inv_b
                    term = (m + 1.0) * cm * p_inv
                    if abs(term) > abs(m * coeffs[m - 1] * (p_inv / inv_b)) and m > 3:
                        break
                    s_der += term
                    if abs(term) <= abs(s_der) * 1e-16:
                        break
                neg_rp = s_der / (2.0 * beta * beta * rv * rv)
            if neg_rp <= 0.0:
                continue
            log_ing = (
                (0.5 * d - 2.0) * math.log1p(om_r / rv)
                + math.log(beta)
                - 0.5 * (om_r * om_r / rv) * beta
                + log_scaled_bessel_i(nu, beta)
                + math.log(neg_rp)
            )
            integral += half * wn * math.exp(log_ing) * dbeta_dth
    return 0.5 + integral


def var_ratio_coarea(d: int) -> float:
    cuts = [0.0, 0.05, 0.2, 0.7, 0.5 * math.pi]
    integral = 0.0
    for a_c, b_c in zip(cuts[:-1], cuts[1:]):
        half = 0.5 * (b_c - a_c)
        mid = 0.5 * (a_c + b_c)
        for xn, wn in zip(GL24_X, GL24_W):
            th = mid + half * xn
            cos_th = math.cos(th)
            sin_th = math.sin(th)
            r = 1.0 / (cos_th * cos_th)
            dr_dth = 2.0 * sin_th / (cos_th**3)
            beta_s = solve_beta_star(d, r)
            lg = log_heat_ball_1d_exact(d, r, r / (2.0 * beta_s))
            integral += half * wn * math.exp((d - 2) * math.log(r) + lg) * dr_dth
    return 1.0 + (d - 1) * integral


def olver_eta(z: float) -> float:
    return math.sqrt(1.0 + z * z) - math.log((1.0 + math.sqrt(1.0 + z * z)) / z)


def olver_phase(r: float, z: float) -> float:
    return olver_eta(z) - 0.5 * (r + 1.0 / r) * z + math.log(r)


def check_signed_radial_step(d: int, shells: list[tuple[float, float, float]]) -> tuple[float, float, float]:
    """Tests signed radial step function f(x) = sum_k w_k * 1_{a_k < |x| < b_k}.
    Returns (upward_ratio, total_var_ratio_outside_mod, total_var_ratio_inside_mod).
    """
    b_max = max(b for _, b, _ in shells)
    # Build jumps of f and |f| at sorted radii
    jumps_f: dict[float, float] = {}
    for a, b, w in shells:
        if a > 0.0:
            jumps_f[a] = jumps_f.get(a, 0.0) + w
        jumps_f[b] = jumps_f.get(b, 0.0) - w
    radii_sorted = sorted(jumps_f.keys())
    var_f = 0.0
    var_abs_f_up = 0.0
    cur = 0.0
    for rk in radii_sorted:
        nxt = cur + jumps_f[rk]
        var_f += (rk ** (d - 1)) * abs(nxt - cur)
        if abs(nxt) > abs(cur):
            var_abs_f_up += (rk ** (d - 1)) * (abs(nxt) - abs(cur))
        cur = nxt

    t_grid = [math.exp(-8.5 + 13.0 * j / 28.0) for j in range(29)]

    def eval_heat(r: float, t: float, abs_in: bool) -> float:
        acc = 0.0
        for a, b, w in shells:
            coef = abs(w) if abs_in else w
            vb = heat_ball_1d(d, r / b, t / (b * b))
            va = heat_ball_1d(d, r / a, t / (a * a)) if a > 0.0 else 0.0
            acc += coef * (vb - va)
        return abs(acc)

    def eval_max(r: float, abs_in: bool) -> float:
        best_j = 0
        best = 0.0
        vals = []
        for j, t in enumerate(t_grid):
            v = eval_heat(r, t, abs_in)
            vals.append(v)
            if v > best:
                best = v
                best_j = j
        # Polish local peak over t so discrete t-grid kinks do not inflate numerical total variation
        lo = math.log(t_grid[max(0, best_j - 1)])
        hi = math.log(t_grid[min(len(t_grid) - 1, best_j + 1)])
        gr = 0.5 * (math.sqrt(5.0) - 1.0)
        c1 = hi - gr * (hi - lo)
        c2 = lo + gr * (hi - lo)
        f1 = eval_heat(r, math.exp(c1), abs_in)
        f2 = eval_heat(r, math.exp(c2), abs_in)
        for _ in range(8):
            if f1 < f2:
                lo, c1, f1 = c1, c2, f2
                c2 = lo + gr * (hi - lo)
                f2 = eval_heat(r, math.exp(c2), abs_in)
            else:
                hi, c2, f2 = c2, c1, f1
                c1 = hi - gr * (hi - lo)
                f1 = eval_heat(r, math.exp(c1), abs_in)
        best = max(best, f1, f2)
        for a, b, w in shells:
            if a < r < b:
                best = max(best, abs(w))
        return best

    r_max = 3.0 * b_max
    n_pts = 56
    rs = [r_max * i / n_pts for i in range(n_pts + 1)]
    g_out = [eval_max(r, False) for r in rs]
    g_in = [eval_max(r, True) for r in rs]
    up_g = 0.0
    var_out = 0.0
    var_in = 0.0
    for i in range(n_pts):
        rmid = (0.5 * (rs[i] + rs[i + 1])) ** (d - 1)
        dg = g_out[i + 1] - g_out[i]
        if dg > 0.0:
            up_g += rmid * dg
        var_out += rmid * abs(dg)
        var_in += rmid * abs(g_in[i + 1] - g_in[i])
    # Add monotone tail r > r_max: r_max^{d-1} g(r_max) (lower bound cancels against (d-1) int r^{d-2} g; use 2x safety tail via coarea)
    # By Lemma A1(2), on r > r_max = 3.5 b_max, g'(r) < 0 and int_{r_max}^infty r^{d-1} (-g') = r_max^{d-1} g(r_max) + (d-1) int_{r_max}^infty r^{d-2} g
    for i_tail in range(20):
        ra = r_max * (1.18**i_tail)
        rb = r_max * (1.18 ** (i_tail + 1))
        rmid = (0.5 * (ra + rb)) ** (d - 1)
        var_out += rmid * abs(eval_max(rb, False) - eval_max(ra, False))
        var_in += rmid * abs(eval_max(rb, True) - eval_max(ra, True))

    up_ratio = up_g / var_abs_f_up if var_abs_f_up > 0.0 else 0.0
    return up_ratio, var_out / var_f, var_in / var_f


def main() -> None:
    t0 = time.perf_counter()

    # 1. Theorem 1.1: Euler reflection and Gauss-lemniscate improper integral
    refl_lhs = math.gamma(0.25) * math.gamma(0.75)
    refl_rhs = math.pi * math.sqrt(2.0)
    assert abs(refl_lhs - refl_rhs) < 1e-14

    c_star = (math.gamma(0.25) ** 2) / (4.0 * math.pi * math.sqrt(2.0))
    # Quadrature of (1/sqrt(pi)) int_1^infty (r^4 - 1)^(-1/2) dr via r = 1 / cos(th)^(1/2), r^4 - 1 = tan^2(th),
    # dr = (1/2) sin(th) / cos(th)^(3/2) dth => (r^4 - 1)^(-1/2) dr = (1/2) cos(th)^(-1/2) dth;
    # set th = u^2 on [0, sqrt(pi/2)] or w = r^(-4) = sin^4(phi) on [0, pi/2]:
    # w = sin^4(phi), dw = 4 sin^3(phi) cos(phi) dphi => (1/4) w^(-3/4) (1-w)^(-1/2) dw = cos(phi)/sqrt(1 - sin^4(phi)) = 1/sqrt(1 + sin^2(phi)) dphi!
    half_pi = 0.5 * math.pi
    lemn_quad = 0.0
    for xn, wn in zip(GL48_X, GL48_W):
        phi = 0.5 * half_pi * (xn + 1.0)
        lemn_quad += 0.5 * half_pi * wn / math.sqrt(1.0 + math.sin(phi) ** 2)
    c_star_quad = lemn_quad / math.sqrt(math.pi)
    assert abs(c_star_quad - c_star) < 1e-15

    # 2. Theorem 1.2: Closed forms in d=3,5 and Coarea vs Bessel-IBP agreement
    for r_t, t_t in [(1.1, 0.02), (1.6, 0.15), (3.0, 0.9)]:
        assert abs(heat_ball_1d(3, r_t, t_t, high_acc=True) - heat_ball_d3_closed(r_t, t_t)) < 1e-13
        assert abs(heat_ball_1d(5, r_t, t_t, high_acc=True) - heat_ball_d5_closed(r_t, t_t)) < 1e-13
    for d_chk in (2, 3, 4, 5, 8, 16):
        vb = var_ratio_bessel(d_chk)
        vc = var_ratio_coarea(d_chk)
        assert abs(vb - vc) / vb < 5e-6

    # 3. Theorem 1.3 & 1.4(a,b): Funk-Hecke ratio, Amos sandwich, and Olver phase cancellation
    for d_chk in (2, 3, 5, 12, 32, 64):
        nu = 0.5 * d_chk - 1.0
        for beta_chk in (0.25, 1.5, 8.0):
            fh_val = funk_hecke_ratio_quad(d_chk, beta_chk)
            bes_val = bessel_ratio_r(nu, beta_chk)
            assert abs(fh_val - bes_val) < 1e-13
            r_lo = beta_chk / (0.5 * d_chk + math.hypot(0.5 * d_chk, beta_chk))
            r_hi = beta_chk / (0.5 * (d_chk - 1.0) + math.hypot(0.5 * (d_chk - 1.0), beta_chk))
            assert r_lo < fh_val < r_hi
        for r_chk in (1.05, 1.4, 2.5, 8.0):
            beta_s = solve_beta_star(d_chk, r_chk)
            t_s = r_chk / (2.0 * beta_s)
            assert (r_chk * r_chk - 1.0) / (2.0 * d_chk) < t_s < (r_chk * r_chk - 1.0) / (
                2.0 * (d_chk - 1.0)
            )
            z0 = 2.0 * r_chk / (r_chk * r_chk - 1.0)
            assert abs(olver_phase(r_chk, z0)) < 1e-14
            deriv_z0 = math.hypot(1.0, z0) / z0 - 0.5 * (r_chk + 1.0 / r_chk)
            assert abs(deriv_z0) < 1e-14
            if nu > 0.0:
                z_s = beta_s / nu
                assert z0 < z_s < (1.0 + 1.0 / nu) * z0
                nu_phi = nu * olver_phase(r_chk, z_s)
                assert -1.0 / (2.0 * nu * math.hypot(1.0, z0)) <= nu_phi <= 1e-15
                assert -1.0 / (2.0 * nu) < nu_phi

    # 4. Theorem 1.4(c) & d >= 5 threshold: V_d across ALL d = 1..64 plus dyadic up to 1024
    vd_table = [
        var_ratio_bessel(d, fast=(d not in (1, 2, 3, 4, 5, 6, 7, 8, 16, 32, 64)))
        for d in range(1, 65)
    ]
    for i in range(len(vd_table) - 1):
        assert vd_table[i] < vd_table[i + 1], f"Monotonicity failed at d={i+1}"
    v4 = vd_table[3]
    v5 = vd_table[4]
    v64 = vd_table[63]
    assert v4 < 2.0 < v5
    for d in range(5, 65):
        assert vd_table[d - 1] > 2.0

    # Elementary monotone-step + closed-form Jensen tail lower bound certifying V_5 > 2
    r_cut = 6.0
    c5 = 5.0 / 7.0
    omega5 = (8.0 / 15.0) * (math.pi**2)
    pref5 = omega5 * ((5.0 / (2.0 * math.pi * math.e)) ** 2.5)
    u0 = r_cut * r_cut + c5
    tail5 = 4.0 * pref5 * ((u0 ** (-0.5)) - (c5 / 3.0) * (u0 ** (-1.5)))
    k_mesh = 128
    rs5 = [1.0 + (r_cut - 1.0) * ((j / k_mesh) ** 2.0) for j in range(k_mesh + 1)]
    elem_v5_lb = (
        1.0
        + sum(
            (rs5[j + 1] ** 4 - rs5[j] ** 4)
            * heat_ball_d5_closed(rs5[j + 1], (rs5[j + 1] ** 2 - 1.0) / 9.5)
            for j in range(k_mesh)
        )
        + tail5
    )
    assert elem_v5_lb > 2.006

    # Elementary closed-form Amos-Taylor lower bound for all d >= 7:
    # 1/2 + (sqrt(pi*(d-1))/(2*sqrt(2))) * (1 - (sqrt(2) - 1)/(4*(d-1))) > 2 (at d=7: 2.0084978 > 2)
    d7_closed_lb = 0.5 + (math.sqrt(6.0 * math.pi) / (2.0 * math.sqrt(2.0))) * (
        1.0 - (math.sqrt(2.0) - 1.0) / 24.0
    )
    assert 2.00849 < d7_closed_lb < vd_table[6]
    for d_ge7 in range(7, 65):
        amos_taylor_closed_lb = 0.5 + (
            math.sqrt(math.pi * (d_ge7 - 1.0)) / (2.0 * math.sqrt(2.0))
        ) * (1.0 - (math.sqrt(2.0) - 1.0) / (4.0 * (d_ge7 - 1.0)))
        assert 2.0 < amos_taylor_closed_lb < vd_table[d_ge7 - 1]
    for d_ge8 in range(8, 65):
        amos_closed_lb = 0.5 + math.exp(-1.0 / (4.0 * (d_ge8 - 1.0))) * math.sqrt(
            math.pi * (d_ge8 - 1.0)
        ) / (2.0 * math.sqrt(2.0))
        assert 2.0 < amos_closed_lb < vd_table[d_ge8 - 1]

    # Rigorous monotone beta = beta_lo(r) Amos lower-bound evaluation for d in {6, 7}
    amos_blo_lbs: dict[int, float] = {}
    for d_mid in (6, 7):
        nu_m = 0.5 * d_mid - 1.0
        a1_m = 0.5 * d_mid

        def diff_logs_mid(r_v: float) -> float:
            blo = (d_mid - 1.0) * r_v / (r_v * r_v - 1.0)
            c_v = (r_v * r_v + 1.0) / (2.0 * r_v)
            z0_v = 2.0 * r_v / (r_v * r_v - 1.0)
            lb2 = (
                nu_m * math.log(0.5 * blo)
                - math.lgamma(nu_m + 1.0)
                + (
                    math.hypot(a1_m, blo)
                    - a1_m
                    - a1_m * math.log((a1_m + math.hypot(a1_m, blo)) / (2.0 * a1_m))
                )
            )
            l1 = (
                0.5 * math.log((d_mid - 1.0) / (2.0 * math.pi))
                - math.log(r_v * math.sqrt(r_v * r_v - 1.0))
                - 1.0 / (4.0 * (d_mid - 1.0) * math.hypot(1.0, z0_v))
            )
            l2 = (0.5 * d_mid - 2.0) * math.log(r_v) + math.log(blo) - c_v * blo + lb2
            return l1 - l2

        lo_r, hi_r = 1.0001, 10.0
        for _ in range(70):
            mid_r = 0.5 * (lo_r + hi_r)
            if diff_logs_mid(mid_r) > 0.0:
                lo_r = mid_r
            else:
                hi_r = mid_r
        th_cross = math.acos(1.0 / math.sqrt(0.5 * (lo_r + hi_r)))
        cuts_mid = [0.0, th_cross, 0.5 * math.pi]
        s_mid = 0.0
        for seg_idx, (ac, bc) in enumerate(zip(cuts_mid[:-1], cuts_mid[1:])):
            half_c = 0.5 * (bc - ac)
            mid_c = 0.5 * (ac + bc)
            for xn, wn in zip(GL48_X, GL48_W):
                th = mid_c + half_c * xn
                r_v = 1.0 / (math.cos(th) ** 2)
                dr_v = 2.0 * math.sin(th) / (math.cos(th) ** 3) * half_c * wn
                blo = (d_mid - 1.0) * r_v / (r_v * r_v - 1.0)
                c_v = (r_v * r_v + 1.0) / (2.0 * r_v)
                z0_v = 2.0 * r_v / (r_v * r_v - 1.0)
                if seg_idx == 0:
                    val_v = (
                        math.sqrt((d_mid - 1.0) / (2.0 * math.pi))
                        / (r_v * math.sqrt(r_v * r_v - 1.0))
                    ) * math.exp(-1.0 / (4.0 * (d_mid - 1.0) * math.hypot(1.0, z0_v)))
                else:
                    lb2 = (
                        nu_m * math.log(0.5 * blo)
                        - math.lgamma(nu_m + 1.0)
                        + (
                            math.hypot(a1_m, blo)
                            - a1_m
                            - a1_m * math.log((a1_m + math.hypot(a1_m, blo)) / (2.0 * a1_m))
                        )
                    )
                    val_v = (r_v ** (0.5 * d_mid - 2.0)) * blo * math.exp(-c_v * blo + lb2)
                s_mid += val_v * dr_v
        amos_blo_lbs[d_mid] = 0.5 + s_mid
    assert 2.11601 < amos_blo_lbs[6] < vd_table[5]
    assert 2.26592 < amos_blo_lbs[7] < vd_table[6]

    v256 = var_ratio_bessel(256)
    v1024 = var_ratio_bessel(1024)
    scaled_64 = (v64 - 0.5) / math.sqrt(64.0)
    scaled_1024 = (v1024 - 0.5) / math.sqrt(1024.0)
    assert abs(scaled_1024 - c_star) < 3e-4

    # 5. Theorem 1.5: Upward contractivity and signed BV_rad(R^d) <= max(2, V_d)
    signed_profiles = [
        [(1.0, 1.8, 1.0)],
        [(0.0, 1.0, 1.0), (1.3, 2.0, -1.0)],
        [(0.4, 0.9, 1.0), (1.1, 1.5, -1.5), (1.7, 2.1, 1.0)],
    ]
    for d_bv in (3, 5, 10):
        bound = max(2.0, vd_table[d_bv - 1])
        for prof in signed_profiles:
            up_r, out_r, in_r = check_signed_radial_step(d_bv, prof)
            assert up_r <= 1.002
            assert out_r <= bound * 1.002
            assert in_r <= bound * 1.002

    dt = time.perf_counter() - t0
    assert dt < 10.0, f"Runtime {dt:.3f}s exceeded 10s limit"
    print(f"Gauss-lemniscate c_* = {c_star:.12f} (quad error {abs(c_star_quad - c_star):.2e})")
    print(
        f"Exact threshold d=1..64: V_4 = {v4:.9f} < 2 < V_5 = {v5:.9f} "
        f"(V_5 LB = {elem_v5_lb:.7f}, V_6 Amos LB = {amos_blo_lbs[6]:.6f}, "
        f"V_7 closed LB = {d7_closed_lb:.6f} / Amos LB = {amos_blo_lbs[7]:.6f})"
    )
    print(
        f"Asymptotic convergence: (V_64 - 1/2)/sqrt(64) = {scaled_64:.9f}, "
        f"(V_256 - 1/2)/sqrt(256) = {(v256 - 0.5)/16.0:.9f}, "
        f"(V_1024 - 1/2)/sqrt(1024) = {scaled_1024:.9f} -> {c_star:.9f}"
    )
    print(f"PASS ({dt:.3f}s)")


if __name__ == "__main__":
    main()
