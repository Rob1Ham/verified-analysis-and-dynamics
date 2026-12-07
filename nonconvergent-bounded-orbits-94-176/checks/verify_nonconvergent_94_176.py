"""Standalone exact-arithmetic (`Q(i*sqrt(5))`) and numerical verification suite for
`public/nonconvergent-bounded-orbits-94-176/`.

Runs in < 2 seconds using only the Python standard library (`python3 -I`):
1. Independently verifies over `Q(i*sqrt(5))` (`s^2 = -5`) via THREE distinct algebraic routes
   (Kuznetsov formula (5.54), Kuznetsov (5.53)+(4.28), and direct quadratic center-manifold +
   homological normal-form conjugation avoiding (5.54)) the exact supercritical first Lyapunov
   coefficients:
     * Case #94 at `(alpha, beta, C) = (0, 5, 1/2)`:       `d = -8291 / 1833192`
     * Case #176 at `(alpha, beta, C) = (4/3, 11/3, 1/4)`: `d = -9587 / 2146176`
2. Verifies both implicit-differentiation and 1D real-root-parametrization transversality
   derivatives (`m'(1/2) = -40/207` for #94, `m'(1/4) = -5/18` for #176), exact quartic Taylor
   remainders and bounds on `|x|, |y| <= 1`, and linearized stability boundary quantities.
3. Simulates floating-point trajectories of both #94 and #176 across `C = C*(1 - delta)` and
   `C = C*(1 + delta)`, confirming supercritical invariant-curve square-root amplitude scaling
   and rotation-number convergence to `arccos(2/3) / (2*pi) = 0.13386024`.
"""
from __future__ import annotations

import cmath
from fractions import Fraction as Fr
from itertools import product
import math
import time


# ============================================================================
# 1. Exact Arithmetic in Q(s), s = i * sqrt(5), s^2 = -5
# ============================================================================
class Q5:
    __slots__ = ("a", "b")

    def __init__(self, a: Fr | int = 0, b: Fr | int = 0) -> None:
        self.a = Fr(a)
        self.b = Fr(b)

    @staticmethod
    def of(x: Q5 | Fr | int) -> Q5:
        return x if isinstance(x, Q5) else Q5(x, 0)

    def __add__(self, o: Q5 | Fr | int) -> Q5:
        o = Q5.of(o)
        return Q5(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self) -> Q5:
        return Q5(-self.a, -self.b)

    def __sub__(self, o: Q5 | Fr | int) -> Q5:
        return self + (-Q5.of(o))

    def __rsub__(self, o: Q5 | Fr | int) -> Q5:
        return Q5.of(o) - self

    def __mul__(self, o: Q5 | Fr | int) -> Q5:
        o = Q5.of(o)
        return Q5(self.a * o.a - 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def conj(self) -> Q5:
        return Q5(self.a, -self.b)

    def norm2(self) -> Fr:
        return self.a * self.a + 5 * self.b * self.b

    def inv(self) -> Q5:
        n = self.norm2()
        if n == 0:
            raise ZeroDivisionError("Zero inverse in Q(i*sqrt(5))")
        return Q5(self.a / n, -self.b / n)

    def __truediv__(self, o: Q5 | Fr | int) -> Q5:
        return self * Q5.of(o).inv()

    def __rtruediv__(self, o: Q5 | Fr | int) -> Q5:
        return Q5.of(o) * self.inv()

    def __pow__(self, k: int) -> Q5:
        out = Q5(1)
        for _ in range(k):
            out = out * self
        return out

    def __eq__(self, o: object) -> bool:
        if not isinstance(o, (Q5, Fr, int)):
            return False
        o2 = Q5.of(o)
        return self.a == o2.a and self.b == o2.b

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def to_complex(self) -> complex:
        return complex(float(self.a), float(self.b) * math.sqrt(5.0))

    def __repr__(self) -> str:
        return f"({self.a}) + ({self.b})*i*sqrt(5)"


def solve_q5(mat: list[list[Q5 | Fr | int]], rhs: list[Q5 | Fr | int]) -> list[Q5]:
    n = len(mat)
    aug = [[Q5.of(mat[i][j]) for j in range(n)] + [Q5.of(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if not aug[r][col].is_zero())
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = aug[col][col].inv()
        aug[col] = [e * inv_p for e in aug[col]]
        for r in range(n):
            if r != col and not aug[r][col].is_zero():
                fac = aug[r][col]
                aug[r] = [aug[r][k] - fac * aug[col][k] for k in range(n + 1)]
    return [aug[i][n] for i in range(n)]


def herm(p: list[Q5], x: list[Q5]) -> Q5:
    return sum((p[i].conj() * x[i] for i in range(len(p))), Q5(0))


# ============================================================================
# 2. Truncated Multivariate Polynomials over Q5 (for Route 1, 2, & 3)
# ============================================================================
class Poly:
    def __init__(self, nv: int, d: dict[tuple[int, ...], Q5] | None = None, max_deg: int = 4) -> None:
        self.nv = nv
        self.max_deg = max_deg
        self.d = {k: Q5.of(v) for k, v in (d or {}).items() if not Q5.of(v).is_zero() and sum(k) <= max_deg}

    @staticmethod
    def const(nv: int, val: Q5 | Fr | int, max_deg: int = 4) -> Poly:
        return Poly(nv, {(0,) * nv: Q5.of(val)}, max_deg=max_deg)

    @staticmethod
    def var(nv: int, idx: int, max_deg: int = 4) -> Poly:
        e = [0] * nv
        e[idx] = 1
        return Poly(nv, {tuple(e): Q5(1)}, max_deg=max_deg)

    def __add__(self, o: Poly | Q5 | Fr | int) -> Poly:
        o2 = o if isinstance(o, Poly) else Poly.const(self.nv, o, self.max_deg)
        out = dict(self.d)
        for k, v in o2.d.items():
            out[k] = out.get(k, Q5(0)) + v
        return Poly(self.nv, out, self.max_deg)

    __radd__ = __add__

    def __neg__(self) -> Poly:
        return Poly(self.nv, {k: -v for k, v in self.d.items()}, self.max_deg)

    def __sub__(self, o: Poly | Q5 | Fr | int) -> Poly:
        return self + (-(o if isinstance(o, Poly) else Poly.const(self.nv, o, self.max_deg)))

    def __rsub__(self, o: Poly | Q5 | Fr | int) -> Poly:
        return (-self) + o

    def __mul__(self, o: Poly | Q5 | Fr | int) -> Poly:
        if not isinstance(o, Poly):
            c = Q5.of(o)
            return Poly(self.nv, {k: v * c for k, v in self.d.items()}, self.max_deg)
        deg = min(self.max_deg, o.max_deg)
        out: dict[tuple[int, ...], Q5] = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                if sum(k) <= deg:
                    out[k] = out.get(k, Q5(0)) + v1 * v2
        return Poly(self.nv, out, deg)

    __rmul__ = __mul__

    def coef(self, *e: int) -> Q5:
        return self.d.get(tuple(e), Q5(0))

    def homog(self, deg: int) -> Poly:
        return Poly(self.nv, {k: v for k, v in self.d.items() if sum(k) == deg}, self.max_deg)

    def subst(self, vals: list[Poly]) -> Poly:
        nv2 = vals[0].nv
        deg2 = vals[0].max_deg
        out = Poly.const(nv2, 0, deg2)
        for k, v in self.d.items():
            term = Poly.const(nv2, v, deg2)
            for idx, exp in enumerate(k):
                for _ in range(exp):
                    term = term * vals[idx]
            out = out + term
        return out


def inv_series(den: Poly) -> Poly:
    c0 = den.coef(*([0] * den.nv))
    u = den * c0.inv() - 1
    out = Poly.const(den.nv, 1, den.max_deg)
    term = Poly.const(den.nv, 1, den.max_deg)
    for _ in range(den.max_deg):
        term = term * (-u)
        out = out + term
    return out * c0.inv()


# ============================================================================
# 3. Three-Route Exact Bifurcation Verifier for Any Q(i*sqrt(5)) Boundary Point
# ============================================================================
def verify_exact_case(
    label: str,
    alpha: Fr,
    beta: Fr,
    Cstar: Fr,
    expected_real_root: Fr,
    expected_p: list[Q5],
    expected_h11: Fr,
    expected_h20: list[Q5],
    expected_bracket: Q5,
    expected_d: Fr,
    expected_r4_l1: Fr,
    expected_min_den: Fr,
) -> dict[str, object]:
    xbar = Fr(4)
    assert (Cstar + 1) * xbar * xbar == alpha + (beta + 1) * xbar

    # Expand f(4+x, 4+y, 4+z) to degree 4 directly from N / D
    x_v, y_v, z_v = (Poly.var(3, i, max_deg=4) for i in range(3))
    num = Poly.const(3, alpha, 4) + beta * (xbar + z_v) + (xbar + x_v)
    den = Cstar * (xbar + y_v) + (xbar + x_v)
    fser = num * inv_series(den)
    assert fser.coef(0, 0, 0) == xbar

    fu = fser.coef(1, 0, 0).a
    fv = fser.coef(0, 1, 0).a
    fw = fser.coef(0, 0, 1).a

    # Exact quartic remainder check: N - T3 * D is homogeneous of degree 4
    num_full = Poly(3, d=num.d, max_deg=8)
    den_full = Poly(3, d=den.d, max_deg=8)
    t3_full = Poly(3, d={k: v for k, v in fser.d.items() if sum(k) <= 3}, max_deg=8)
    rem_full = num_full - t3_full * den_full
    assert all(sum(k) == 4 for k in rem_full.d), rem_full.d
    r4_l1 = sum((abs(v.a) for v in rem_full.d.values()), Fr(0))
    assert r4_l1 == expected_r4_l1, (r4_l1, expected_r4_l1)
    min_den = (Cstar + 1) * xbar - 1 - Cstar
    assert min_den == expected_min_den
    assert r4_l1 / min_den < 1

    # Eigenstructure and shared unit-circle root lam = (2 + i*sqrt(5))/3
    lam = Q5(Fr(2, 3), Fr(1, 3))
    lamb = lam.conj()
    assert lam.norm2() == 1
    for z_test in (Q5(expected_real_root), lam, lamb):
        val = z_test**3 - fw * z_test**2 - fv * z_test - fu
        assert val == 0

    # Non-resonance and mod-3 induction check
    a_m, b_m = 2, 1
    for m in range(1, 12):
        assert a_m % 3 == 2 and b_m % 3 == 1
        assert lam**m != 1
        a_m, b_m = 2 * a_m - 5 * b_m, a_m + 2 * b_m

    # Derivative tensors H (order 2) and D3 (order 3)
    def deriv_coef(idx: tuple[int, ...]) -> Fr:
        e = [0, 0, 0]
        for i in idx:
            e[i] += 1
        c = fser.coef(*e).a
        return c * math.factorial(e[0]) * math.factorial(e[1]) * math.factorial(e[2])

    H = [[deriv_coef((i, j)) for j in range(3)] for i in range(3)]
    D3 = [[[deriv_coef((i, j, k)) for k in range(3)] for j in range(3)] for i in range(3)]

    def B_vec(u: list[Q5], v: list[Q5]) -> list[Q5]:
        s = sum((H[j][k] * u[j] * v[k] for j, k in product(range(3), repeat=2)), Q5(0))
        return [Q5(0), Q5(0), s]

    def T_vec(u: list[Q5], v: list[Q5], w: list[Q5]) -> list[Q5]:
        s = sum((D3[j][k][l] * u[j] * v[k] * w[l] for j, k, l in product(range(3), repeat=3)), Q5(0))
        return [Q5(0), Q5(0), s]

    A = [[Fr(0), Fr(1), Fr(0)], [Fr(0), Fr(0), Fr(1)], [fu, fv, fw]]
    q = [Q5(1), lam, lam * lam]
    qb = [c.conj() for c in q]
    p_raw = [Q5(fu) / lamb, lamb - fw, Q5(1)]
    kappa = herm(p_raw, q)
    p = [c / kappa.conj() for c in p_raw]
    assert p == expected_p, (p, expected_p)
    assert herm(p, q) == 1 and herm(p, qb) == 0

    # Route 1: Kuznetsov invariant formula (5.54)
    im_a = [[(Fr(1) if i == j else Fr(0)) - A[i][j] for j in range(3)] for i in range(3)]
    lam2 = lam * lam
    l2m_a = [[(lam2 if i == j else Q5(0)) - A[i][j] for j in range(3)] for i in range(3)]
    b_qq = B_vec(q, q)
    b_qqb = B_vec(q, qb)
    b_qbqb = B_vec(qb, qb)
    h11 = solve_q5(im_a, b_qqb)
    h20 = solve_q5(l2m_a, b_qq)
    assert h11 == [Q5(expected_h11)] * 3
    assert h20 == expected_h20

    t1 = herm(p, T_vec(q, q, qb))
    t2 = 2 * herm(p, B_vec(q, h11))
    t3 = herm(p, B_vec(qb, h20))
    bracket = lamb * (t1 + t2 + t3)
    assert bracket == expected_bracket, (bracket, expected_bracket)
    d_route1 = bracket.a / 2
    assert d_route1 == expected_d

    # Route 2: Kuznetsov (5.53) + planar formula (4.28)
    g20 = herm(p, b_qq)
    g11 = herm(p, b_qqb)
    g02 = herm(p, b_qbqb)
    g21 = (
        t1 + t2 + t3
        + lamb * (1 - 2 * lam) / (1 - lam) * g20 * g11
        - 2 / (1 - lamb) * g11.norm2()
        - lam / (lam**3 - 1) * g02.norm2()
    )
    d_route2 = (
        (lamb * g21).a / 2
        - (((1 - 2 * lam) * lamb * lamb) / (2 * (1 - lam)) * g20 * g11).a
        - g11.norm2() / 2
        - g02.norm2() / 4
    )
    assert d_route2 == expected_d

    # Route 3: Direct quadratic center-manifold + near-identity conjugation (no (5.54))
    mu = Q5(expected_real_root)
    r_vec = [Q5(1), mu, mu * mu]

    def left_eig(nu: Q5) -> list[Q5]:
        raw = [Q5(fu) / nu, nu - fw, Q5(1)]
        norm = sum((raw[i] * ([q, qb, r_vec][[lam, lamb, mu].index(nu)][i]) for i in range(3)), Q5(0))
        return [v / norm for v in raw]

    lq = left_eig(lam)
    lr = left_eig(mu)
    z_p, zb_p = Poly.var(2, 0, max_deg=3), Poly.var(2, 1, max_deg=3)
    nonlin = Poly(3, d={k: v for k, v in fser.d.items() if 2 <= sum(k) <= 3}, max_deg=3)

    def state_poly(w_poly: Poly) -> list[Poly]:
        return [z_p * q[i] + zb_p * qb[i] + w_poly * r_vec[i] for i in range(3)]

    n2 = nonlin.homog(2).subst(state_poly(Poly.const(2, 0, 3)))
    w20 = lr[2] * n2.coef(2, 0) / (lam * lam - mu)
    w11 = lr[2] * n2.coef(1, 1) / (lam * lamb - mu)
    w02 = lr[2] * n2.coef(0, 2) / (lamb * lamb - mu)
    w_cm = z_p * z_p * w20 + z_p * zb_p * w11 + zb_p * zb_p * w02
    g_map = z_p * lam + nonlin.subst(state_poly(w_cm)) * lq[2]

    def conj_poly2(pp: Poly) -> Poly:
        return Poly(2, {(k[1], k[0]): v.conj() for k, v in pp.d.items()}, pp.max_deg)

    h_quad = Poly(2, {}, 3)
    for j, k in ((2, 0), (1, 1), (0, 2)):
        c_jk = g_map.coef(j, k)
        h_quad = h_quad + Poly(2, {(j, k): c_jk / (lam**j * lamb**k - lam)}, 3)
    phi = z_p + h_quad
    hb = conj_poly2(h_quad)
    dz_h = Poly(2, {(j - 1, k): v * j for (j, k), v in h_quad.d.items() if j > 0}, 3)
    dzb_h = Poly(2, {(j, k - 1): v * k for (j, k), v in h_quad.d.items() if k > 0}, 3)
    phi_inv = z_p - h_quad + dz_h * h_quad + dzb_h * hb
    gw = g_map.subst([phi, conj_poly2(phi)])
    conj_map = phi_inv.subst([gw, conj_poly2(gw)])
    assert all(conj_map.coef(*k).is_zero() for k in ((2, 0), (1, 1), (0, 2)))
    c1_nf = conj_map.coef(2, 1)
    d_route3 = (lamb * c1_nf).a
    assert d_route3 == expected_d

    return {
        "label": label,
        "grad": (fu, fv, fw),
        "d": d_route1,
        "r4_ratio": r4_l1 / min_den,
        "pc": [c.to_complex() for c in p],
    }


# ============================================================================
# 4. Exact Transversality Verification (Both Implicit Diff & 1D Real-Root Route)
# ============================================================================
def verify_transversality() -> tuple[Fr, Fr]:
    lam = Q5(Fr(2, 3), Fr(1, 3))
    lamb = lam.conj()

    # Case #94 at (beta, C) = (5, 1/2): P(z, C) = 6(C+1)z^3 - 5(C+1)z^2 + 6Cz + (5-C)
    pz_94 = 27 * lam**2 - 15 * lam + 3
    pc_94 = 6 * lam**3 - 5 * lam**2 + 6 * lam - 1
    dlam_94 = -pc_94 / pz_94
    assert dlam_94 == Q5(Fr(-4, 23), Fr(4, 345))
    dmod_94 = (lamb * dlam_94).a
    dm_94 = 2 * dmod_94
    assert dmod_94 == Fr(-20, 207) and dm_94 == Fr(-40, 207)
    # 1D real-root route: Cpar(-1/2) = 1/2, Cpar'(-1/2) = 23/8 => r'(1/2) = 8/23
    r0_94 = Fr(-1, 2)
    dr_dC_94 = Fr(8, 23)
    dm_route2_94 = -Fr(2, 9) - Fr(2, 3) - dr_dC_94 / r0_94
    assert dm_route2_94 == Fr(-40, 207)

    # Case #176 at (alpha, beta, C) = (4/3, 11/3, 1/4):
    # P3(z, C) = 3(C+1)xbar(C)z^3 - 11z^2 + 3Cxbar(C)z + 3(xbar(C)-1), xbar(1/4) = 4, xbar'(1/4) = -3
    pz_176 = 45 * lam**2 - 22 * lam + 3
    pc_176 = Fr(3, 4) * lam**3 + Fr(39, 4) * lam - 9
    dlam_176 = -pc_176 / pz_176
    assert dlam_176 == Q5(Fr(-1, 4), Fr(1, 60))
    dmod_176 = (lamb * dlam_176).a
    dm_176 = 2 * dmod_176
    assert dmod_176 == Fr(-5, 36) and dm_176 == Fr(-5, 18)
    # 1D real-root quadratic route: r0 = -3/5, x'(r0) = -900/139, C'(r0) = 300/139 => r'(1/4) = 139/300
    r0_176 = Fr(-3, 5)
    dr_dC_176 = Fr(139, 300)
    dx_dC_176 = Fr(-3)
    dm_route2_176 = dx_dC_176 / 3 - Fr(4, 5) - dx_dC_176 / 4 - dr_dC_176 / r0_176
    assert dm_route2_176 == Fr(-5, 18)

    return dm_94, dm_176


# ============================================================================
# 5. Fast Numerical Invariant-Curve Amplitude & Rotation-Number Checks
# ============================================================================
def simulate_orbit(
    alpha: float,
    beta: float,
    Cval: float,
    xbar_val: float,
    pc: list[complex],
    n_burn: int,
    n_meas: int,
) -> tuple[float, float]:
    u, v, w = xbar_val * 1.01, xbar_val, xbar_val * 0.99
    for _ in range(n_burn):
        u, v, w = v, w, (alpha + beta * w + u) / (Cval * v + u)
    lo = hi = w
    total_phase = 0.0
    z_prev = pc[0].conjugate() * (u - xbar_val) + pc[1].conjugate() * (v - xbar_val) + pc[2].conjugate() * (w - xbar_val)
    for _ in range(n_meas):
        u, v, w = v, w, (alpha + beta * w + u) / (Cval * v + u)
        if w < lo:
            lo = w
        if w > hi:
            hi = w
        z_cur = pc[0].conjugate() * (u - xbar_val) + pc[1].conjugate() * (v - xbar_val) + pc[2].conjugate() * (w - xbar_val)
        if abs(z_prev) > 1e-14 and abs(z_cur) > 1e-14:
            total_phase += cmath.phase(z_cur / z_prev)
        z_prev = z_cur
    rel_half_width = (hi - lo) / (2.0 * xbar_val)
    rot_num = total_phase / (2.0 * math.pi * n_meas)
    return rel_half_width, rot_num


def main() -> None:
    t0 = time.perf_counter()

    res94 = verify_exact_case(
        label="Case #94 (0, 5, 1/2)",
        alpha=Fr(0),
        beta=Fr(5),
        Cstar=Fr(1, 2),
        expected_real_root=Fr(-1, 2),
        expected_p=[Q5(Fr(11, 46), Fr(-2, 115)), Q5(Fr(8, 23), Fr(13, 230)), Q5(Fr(-6, 23), Fr(21, 115))],
        expected_h11=Fr(47, 162),
        expected_h20=[Q5(Fr(159, 574), Fr(-3, 287)), Q5(Fr(-13, 1722), Fr(107, 861)), Q5(Fr(-4267, 15498), Fr(-19, 1107))],
        expected_bracket=Q5(Fr(-8291, 916596), Fr(76907, 32080860)),
        expected_d=Fr(-8291, 1833192),
        expected_r4_l1=Fr(5, 32),
        expected_min_den=Fr(9, 2),
    )

    res176 = verify_exact_case(
        label="Case #176 (4/3, 11/3, 1/4)",
        alpha=Fr(4, 3),
        beta=Fr(11, 3),
        Cstar=Fr(1, 4),
        expected_real_root=Fr(-3, 5),
        expected_p=[Q5(Fr(29, 108), Fr(-13, 540)), Q5(Fr(25, 81), Fr(53, 810)), Q5(Fr(-25, 108), Fr(19, 108))],
        expected_h11=Fr(91, 288),
        expected_h20=[Q5(Fr(351, 1288), Fr(-9, 644)), Q5(Fr(1, 1288), Fr(79, 644)), Q5(Fr(-3161, 11592), Fr(-11, 828))],
        expected_bracket=Q5(Fr(-9587, 1073088), Fr(69569, 37558080)),
        expected_d=Fr(-9587, 2146176),
        expected_r4_l1=Fr(23, 192),
        expected_min_den=Fr(15, 4),
    )

    dm_94, dm_176 = verify_transversality()

    theta_lim = math.acos(2.0 / 3.0) / (2.0 * math.pi)
    # Numerical checks at delta = 0.01 (unstable side C < C* vs stable side C > C*)
    delta = 0.01
    c94_un = 0.5 * (1.0 - delta)
    xb94_un = 6.0 / (1.0 + c94_un)
    hw94_un, rot94_un = simulate_orbit(0.0, 5.0, c94_un, xb94_un, res94["pc"], 120000, 20000)  # type: ignore[arg-type]
    pred94 = 0.5 * math.sqrt((10.0 / 207.0) / float(-res94["d"])) * math.sqrt(delta)  # type: ignore[arg-type]
    assert abs(hw94_un - pred94) / pred94 < 0.02
    assert abs(rot94_un - theta_lim) < 2e-4

    c94_st = 0.5 * (1.0 + delta)
    xb94_st = 6.0 / (1.0 + c94_st)
    hw94_st, _ = simulate_orbit(0.0, 5.0, c94_st, xb94_st, res94["pc"], 80000, 5000)  # type: ignore[arg-type]
    assert hw94_st < 1e-10

    c176_un = 0.25 * (1.0 - delta)
    xb176_un = (7.0 + math.sqrt(61.0 + 12.0 * c176_un)) / (3.0 * (1.0 + c176_un))
    hw176_un, rot176_un = simulate_orbit(4.0 / 3.0, 11.0 / 3.0, c176_un, xb176_un, res176["pc"], 120000, 20000)  # type: ignore[arg-type]
    # sigma ~ (5/36)*(0.25*delta) = (5/144)*delta; 2*sqrt(sigma/|d|)/4 = 0.5*sqrt((5/144)/|d|)*sqrt(delta)
    pred176 = 0.5 * math.sqrt((5.0 / 144.0) / float(-res176["d"])) * math.sqrt(delta)  # type: ignore[arg-type]
    assert abs(hw176_un - pred176) / pred176 < 0.02
    assert abs(rot176_un - theta_lim) < 2e-4

    c176_st = 0.25 * (1.0 + delta)
    xb176_st = (7.0 + math.sqrt(61.0 + 12.0 * c176_st)) / (3.0 * (1.0 + c176_st))
    hw176_st, _ = simulate_orbit(4.0 / 3.0, 11.0 / 3.0, c176_st, xb176_st, res176["pc"], 80000, 5000)  # type: ignore[arg-type]
    assert hw176_st < 1e-10

    elapsed = time.perf_counter() - t0
    print(f"Case #94  (0, 5, 1/2):       3-route exact d = {res94['d']} ({float(res94['d']):.9f}), m'(1/2) = {dm_94}, R4 bound = {res94['r4_ratio']}")  # type: ignore[arg-type]
    print(f"Case #176 (4/3, 11/3, 1/4):  3-route exact d = {res176['d']} ({float(res176['d']):.9f}), m'(1/4) = {dm_176}, R4 bound = {res176['r4_ratio']}")  # type: ignore[arg-type]
    print(f"Case #94  at C=0.99*(1/2):   sim half-width = {hw94_un:.5f} vs pred = {pred94:.5f}, rot = {rot94_un:.6f} (lim {theta_lim:.6f})")
    print(f"Case #176 at C=0.99*(1/4):   sim half-width = {hw176_un:.5f} vs pred = {pred176:.5f}, rot = {rot176_un:.6f} (lim {theta_lim:.6f})")
    print(f"PASS ({elapsed:.3f}s)")


if __name__ == "__main__":
    main()
