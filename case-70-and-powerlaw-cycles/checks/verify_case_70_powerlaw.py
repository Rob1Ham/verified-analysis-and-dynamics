#!/usr/bin/env python3
"""Independent stdlib-only verification suite for case-70-and-powerlaw-cycles.

Uses exclusively the Python 3 standard library (`fractions`, `decimal`, `math`, `time`).
Verifies:
  Part I:   Critical surface alpha * C^2 = 1 and Camouzis-Ladas Conjecture 5.70.1
  Part II:  Supercritical #70 (alpha * C^2 > 1) log-volume contraction, compound matrix
            cone threshold, certified local Thompson contraction basin, and corner excursions
  Part III: Tropical Somos-4 periodic max-branch repetition, (Pi - I)^3 = 0, and quadratic growth
  Part IV:  Exact rational polynomial identities, certified fold brackets, 5-regime prime
            two-cycle classification, and two-step multiplier stability for x_{n+2} = x_n^2 + b x_{n+1}^6
"""

from __future__ import annotations

import decimal
from fractions import Fraction
import math
import sys
import time


# ---------------------------------------------------------------------------
# Minimal exact univariate polynomial arithmetic over Q (coeffs low-to-high)
# ---------------------------------------------------------------------------

Poly = list[Fraction]


def poly_trim(p: Poly) -> Poly:
    q = list(p)
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q if q else [Fraction(0)]


def poly_add(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i, c in enumerate(a):
        out[i] += c
    for i, c in enumerate(b):
        out[i] += c
    return poly_trim(out)


def poly_sub(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i, c in enumerate(a):
        out[i] += c
    for i, c in enumerate(b):
        out[i] -= c
    return poly_trim(out)


def poly_mul(a: Poly, b: Poly) -> Poly:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                out[i + j] += ca * cb
    return poly_trim(out)


def poly_pow(a: Poly, k: int) -> Poly:
    res: Poly = [Fraction(1)]
    base = list(a)
    e = k
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def poly_deriv(a: Poly) -> Poly:
    if len(a) <= 1:
        return [Fraction(0)]
    return poly_trim([Fraction(i) * a[i] for i in range(1, len(a))])


def poly_eval(a: Poly, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(a):
        acc = acc * x + c
    return acc


# ---------------------------------------------------------------------------
# Part I: Critical surface alpha * C^2 = 1 and Conjecture 5.70.1
# ---------------------------------------------------------------------------

def check_part1_critical() -> None:
    x: list[Fraction] = [Fraction(2), Fraction(2), Fraction(2)]
    for n in range(17):
        x.append((1 + x[n + 2]) / (x[n + 1] + x[n]))

    assert x[3] == Fraction(3, 4)
    assert x[4] == Fraction(7, 16)
    assert x[5] == Fraction(23, 44)
    assert x[6] == Fraction(268, 209)
    assert x[7] == Fraction(7632, 3211)
    assert x[8] == Fraction(477092, 255021)
    assert x[9] == Fraction(153011617, 195029196)

    # Primality enclosure at n = 1: l_1 in [x_1, x_2 / x_3] = [2, 8/3]
    assert x[1] == Fraction(2)
    assert x[2] / x[3] == Fraction(8, 3)

    # Exact rational enclosures from x_15 .. x_19
    b3 = (x[15], x[16] / x[17])
    b4 = (x[17] / x[18], x[16])
    b5 = (x[17], x[18] / x[19])
    assert b3[0] <= b3[1] and Fraction(784961, 1000000) <= b3[0] and b3[1] <= Fraction(784974, 1000000)
    assert b4[0] <= b4[1] and Fraction(419924, 1000000) <= b4[0] and b4[1] <= Fraction(419929, 1000000)
    assert b5[0] <= b5[1] and Fraction(534959, 1000000) <= b5[0] and b5[1] <= Fraction(534962, 1000000)

    r0 = (1 / b3[1], 1 / b3[0])
    r1 = (1 / b4[1], 1 / b4[0])
    r2 = (1 / b5[1], 1 / b5[0])
    assert Fraction(1273929, 1000000) <= r0[0] and r0[1] <= Fraction(1273949, 1000000)
    assert Fraction(2381358, 1000000) <= r1[0] and r1[1] <= Fraction(2381382, 1000000)
    assert Fraction(1869293, 1000000) <= r2[0] and r2[1] <= Fraction(1869302, 1000000)

    # Float monotonicity check over 30 six-blocks and general alpha * C^2 = 1 six-cycle family
    xf = [2.0, 2.0, 2.0]
    for n in range(180):
        xf.append((1.0 + xf[n + 2]) / (xf[n + 1] + xf[n]))
    for r in range(6):
        seq = [xf[6 * k + r] for k in range(25)]
        if r % 2 == 0:
            assert all(seq[k + 1] <= seq[k] + 1e-15 for k in range(len(seq) - 1))
        else:
            assert all(seq[k + 1] >= seq[k] - 1e-15 for k in range(len(seq) - 1))

    # Exact rational verification of general critical six-cycle family at (alpha, C) = (1/4, 2)
    alpha, C_val = Fraction(1, 4), Fraction(2)
    assert alpha * C_val * C_val == 1
    phi, psi = Fraction(3, 5), Fraction(7, 4)
    cyc = [
        phi,
        psi,
        psi / (C_val * phi),
        1 / (C_val * C_val * phi),
        1 / (C_val * C_val * psi),
        phi / (C_val * psi),
    ]
    cyc12 = cyc * 2
    for n in range(6):
        assert cyc12[n + 3] == (alpha + cyc12[n + 2]) / (C_val * cyc12[n + 1] + cyc12[n])


# ---------------------------------------------------------------------------
# Part II: Supercritical #70 (alpha * C^2 > 1)
# ---------------------------------------------------------------------------

IV_SCALE = 1000000


def cdiv_z(a: int, b: int) -> int:
    return -((-a) // b)


def iv_add(i: tuple[int, int], j: tuple[int, int]) -> tuple[int, int]:
    return (i[0] + j[0], i[1] + j[1])


def iv_neg(i: tuple[int, int]) -> tuple[int, int]:
    return (-i[1], -i[0])


def iv_mul(i: tuple[int, int], j: tuple[int, int]) -> tuple[int, int]:
    prods = (i[0] * j[0], i[0] * j[1], i[1] * j[0], i[1] * j[1])
    return (min(prods) // IV_SCALE, cdiv_z(max(prods), IV_SCALE))


def iv_ratio_self(x_iv: tuple[int, int], a_iv: tuple[int, int]) -> tuple[int, int]:
    return ((IV_SCALE * x_iv[0]) // (a_iv[1] + x_iv[0]), cdiv_z(IV_SCALE * x_iv[1], a_iv[0] + x_iv[1]))


def iv_step70(
    a_iv: tuple[int, int],
    c_iv: tuple[int, int],
    u_iv: tuple[int, int],
    v_iv: tuple[int, int],
    w_iv: tuple[int, int],
) -> tuple[int, int]:
    cv = iv_mul(c_iv, v_iv)
    return (
        (IV_SCALE * (a_iv[0] + w_iv[0])) // (cv[1] + u_iv[1]),
        cdiv_z(IV_SCALE * (a_iv[1] + w_iv[1]), cv[0] + u_iv[0]),
    )


def iv_abs_hi(i: tuple[int, int]) -> int:
    return max(abs(i[0]), abs(i[1]))


def run_iv_box70(alpha: Fraction, c_param: Fraction, lo: Fraction, hi: Fraction, m: int) -> tuple[list[tuple[int, int]], Fraction]:
    a_iv = ((IV_SCALE * alpha.numerator) // alpha.denominator, cdiv_z(IV_SCALE * alpha.numerator, alpha.denominator))
    c_iv = ((IV_SCALE * c_param.numerator) // c_param.denominator, cdiv_z(IV_SCALE * c_param.numerator, c_param.denominator))
    b_iv = ((IV_SCALE * lo.numerator) // lo.denominator, cdiv_z(IV_SCALE * hi.numerator, hi.denominator))
    z_iv = [b_iv, b_iv, b_iv]
    zero = (0, 0)
    one = (IV_SCALE, IV_SCALE)
    j_iv = [[one, zero, zero], [zero, one, zero], [zero, zero, one]]
    for _ in range(m):
        u_iv, v_iv, w_iv = z_iv
        cv = iv_mul(c_iv, v_iv)
        assert u_iv[0] > 0 and cv[0] >= 0 and w_iv[0] >= 0 and a_iv[0] > 0
        r0 = iv_neg(iv_ratio_self(u_iv, cv))
        r1 = iv_neg(iv_ratio_self(cv, u_iv))
        r2 = iv_ratio_self(w_iv, a_iv)
        nrow = [
            iv_add(iv_add(iv_mul(r0, j_iv[0][col]), iv_mul(r1, j_iv[1][col])), iv_mul(r2, j_iv[2][col]))
            for col in range(3)
        ]
        nxt = iv_step70(a_iv, c_iv, u_iv, v_iv, w_iv)
        z_iv = [v_iv, w_iv, nxt]
        j_iv = [j_iv[1], j_iv[2], nrow]
    max_row = max(
        Fraction(sum(iv_abs_hi(j_iv[row][col]) for col in range(3)), IV_SCALE)
        for row in range(3)
    )
    return z_iv, max_row


def check_part2_supercritical() -> None:
    # 1. Exact rational check on log-volume determinant and compound matrix M^3 row sums
    for alpha, c_param in [(Fraction(20), Fraction(1)), (Fraction(1), Fraction(1)), (Fraction(1, 2), Fraction(1))]:
        # Sample arbitrary positive triple z = (2, 3, 5)
        z0, z1, z2 = Fraction(2), Fraction(3), Fraction(5)
        det_j = -z0 / (z0 + c_param * z1)
        assert -1 < det_j < 0
        t2 = c_param * z1 / (z0 + c_param * z1)
        t3 = z2 / (alpha + z2)
        a, b, c = 1 - t2, t2, t3
        m_mat = [
            [Fraction(0), Fraction(0), Fraction(1)],
            [a, Fraction(0), c],
            [Fraction(0), a, b],
        ]
        # Cube M^3
        def mat3_mul(p: list[list[Fraction]], q: list[list[Fraction]]) -> list[list[Fraction]]:
            return [[sum(p[i][k] * q[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

        m3 = mat3_mul(m_mat, mat3_mul(m_mat, m_mat))
        for i in range(3):
            for j in range(3):
                assert m3[i][j] > 0
        assert sum(m3[0]) == 1 - a * (b - c)
        assert sum(m3[1]) == 1 - (b - c) * (1 + a * c)
        assert sum(m3[2]) == 1 - a * (b - c) * (1 + b)

    # Equilibrium compound threshold check
    for alpha_f, c_f in [(20.0, 1.0), (2.0, 1.0), (1.0, 1.0), (0.5, 1.0)]:
        zbar = (1.0 + math.sqrt(1.0 + 4.0 * (c_f + 1.0) * alpha_f)) / (2.0 * (c_f + 1.0))
        t2 = c_f / (c_f + 1.0)
        t3 = 1.0 / ((c_f + 1.0) * zbar)
        a = 1.0 - t2
        r0 = 1.0 - a * (t2 - t3)
        r1 = 1.0 - (t2 - t3) * (1.0 + a * t3)
        r2 = 1.0 - a * (t2 - t3) * (1.0 + t2)
        prod = alpha_f * c_f * c_f
        if prod > 1.0 + 1e-12:
            assert max(r0, r1, r2) < 1.0
        elif abs(prod - 1.0) < 1e-12:
            assert max(abs(r0 - 1.0), abs(r1 - 1.0), abs(r2 - 1.0)) < 1e-14
        else:
            assert min(r0, r1, r2) > 1.0

    # 2. Exact integer-scaled single-box Jacobian certificate matching Supercritical70.lean:
    # B = [67/20, 699/200]^3 = [3.35, 3.495]^3 at (alpha, C) = (20, 1), m = 12, kappa = 19/20
    _, max_norm = run_iv_box70(Fraction(20), Fraction(1), Fraction(67, 20), Fraction(699, 200), 12)
    assert max_norm <= Fraction(19, 20), f"Expected <= 19/20, got {max_norm}"
    # Verify the analytical slope inequalities implying T^12(B) subset B via d_T contraction
    zbar_lo = (Fraction(1) + Fraction(1268857, 100000)) / Fraction(4)
    zbar_hi = (Fraction(1) + Fraction(1268858, 100000)) / Fraction(4)
    lo_b, hi_b, kap = Fraction(67, 20), Fraction(699, 200), Fraction(19, 20)
    assert kap * (hi_b - zbar_lo) <= zbar_lo - lo_b
    assert kap * hi_b * (zbar_hi - lo_b) <= lo_b * (hi_b - zbar_hi)
    # Also check all 8 corners of B directly under T^12
    for c0 in (3.35, 3.495):
        for c1 in (3.35, 3.495):
            for c2 in (3.35, 3.495):
                pt = [c0, c1, c2]
                for _ in range(12):
                    pt = [pt[1], pt[2], (20.0 + pt[2]) / (pt[1] + pt[0])]
                assert all(3.35 <= val <= 3.495 for val in pt)

    # 3. Tropical corner excursion exponents for m = 1 .. 12
    trop = (-1, -1, 1)
    zbar_20 = (1.0 + math.sqrt(161.0)) / 4.0
    rho = 1000.0
    zc = [zbar_20 / rho, zbar_20 / rho, rho * zbar_20]
    for m in range(1, 13):
        trop = (trop[1], trop[2], max(0, trop[2]) - max(trop[1], trop[0]))
        assert 2 in trop or -2 in trop, f"Missing +-2 at m={m}: {trop}"
        zc = [zc[1], zc[2], (20.0 + zc[2]) / (zc[1] + zc[0])]
        max_log_dev = max(abs(math.log(val / zbar_20)) for val in zc)
        assert max_log_dev > 1.5 * math.log(rho)


# ---------------------------------------------------------------------------
# Part III: Tropical Somos-4 and Periodic Pattern Repetition at Unit Spectral Radius
# ---------------------------------------------------------------------------

def check_part3_tropical_somos4() -> None:
    # Companion matrices M_+ and M_-
    m_plus = [
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(-1), Fraction(1), Fraction(0), Fraction(1)],
    ]
    m_minus = [
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(-1), Fraction(0), Fraction(2), Fraction(0)],
    ]

    def mat4_mul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
        return [[sum(a[i][k] * b[k][j] for k in range(4)) for j in range(4)] for i in range(4)]

    # Pattern + - + + - + - - => Pi = M_- M_- M_+ M_- M_+ M_+ M_- M_+
    seq_mats = [m_plus, m_minus, m_plus, m_plus, m_minus, m_plus, m_minus, m_minus]
    pi_mat = [[Fraction(int(i == j)) for j in range(4)] for i in range(4)]
    for mat in seq_mats:
        pi_mat = mat4_mul(mat, pi_mat)

    expected_pi = [
        [Fraction(1), Fraction(-3), Fraction(-2), Fraction(5)],
        [Fraction(1), Fraction(-3), Fraction(-3), Fraction(6)],
        [Fraction(2), Fraction(-5), Fraction(-3), Fraction(7)],
        [Fraction(3), Fraction(-6), Fraction(-5), Fraction(9)],
    ]
    assert pi_mat == expected_pi

    n_mat = [[pi_mat[i][j] - Fraction(int(i == j)) for j in range(4)] for i in range(4)]
    n2 = mat4_mul(n_mat, n_mat)
    n3 = mat4_mul(n_mat, n2)
    assert any(n2[i][j] != 0 for i in range(4) for j in range(4))
    assert all(n3[i][j] == 0 for i in range(4) for j in range(4))

    # Verify charpoly(Pi) = (X - 1)^4 via Faddeev-LeVerrier over Q
    ident = [[Fraction(int(i == j)) for j in range(4)] for i in range(4)]
    b_cur = [row[:] for row in ident]
    coeffs_desc: list[Fraction] = [Fraction(1)]
    for k in range(1, 5):
        pb = mat4_mul(pi_mat, b_cur)
        ck = -sum(pb[i][i] for i in range(4)) / Fraction(k)
        coeffs_desc.append(ck)
        b_cur = [[pb[i][j] + ck * ident[i][j] for j in range(4)] for i in range(4)]
    assert coeffs_desc == [Fraction(1), Fraction(-4), Fraction(6), Fraction(-4), Fraction(1)]

    # Trajectory 1: Strict tie-free seed (0, 2, 3, 7)
    d_strict = [Fraction(0), Fraction(2), Fraction(3), Fraction(7)]
    gaps_expected = [Fraction(3), Fraction(-2), Fraction(1), Fraction(1), Fraction(-2), Fraction(3), Fraction(-1), Fraction(-1)]
    rem_strict = [Fraction(0), Fraction(2), Fraction(3), Fraction(7), Fraction(9), Fraction(12), Fraction(16), Fraction(18)]
    for n in range(120):
        gap = (d_strict[n + 3] + d_strict[n + 1]) - 2 * d_strict[n + 2]
        assert gap != 0 and gap == gaps_expected[n % 8]
        d_strict.append(max(d_strict[n + 3] + d_strict[n + 1], 2 * d_strict[n + 2]) - d_strict[n])
    for n, val in enumerate(d_strict):
        k, r = divmod(n, 8)
        assert val == 8 * k * k + (15 + 2 * r) * k + rem_strict[r]
        assert val >= Fraction(n * n, 8)

    # Trajectory 2: Fordy-Hone cluster seed (0, 0, 0, 1)
    d_cluster = [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    rem_cluster = [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(1), Fraction(2), Fraction(3), Fraction(3)]
    for n in range(120):
        d_cluster.append(max(d_cluster[n + 3] + d_cluster[n + 1], 2 * d_cluster[n + 2]) - d_cluster[n])
    for n, val in enumerate(d_cluster):
        k, r = divmod(n, 8)
        assert val == 4 * k * k + (r + 1) * k + rem_cluster[r]
        assert val >= Fraction(n * n - 4, 16)


# ---------------------------------------------------------------------------
# Part IV: Prime Two-Cycles of x_{n+2} = x_n^2 + b * x_{n+1}^6
# ---------------------------------------------------------------------------

def check_part4_powerlaw() -> None:
    s7: Poly = [Fraction(1)] * 7
    s8: Poly = [Fraction(1)] * 8
    w_poly: Poly = [Fraction(0), Fraction(1)]
    one_minus_w: Poly = [Fraction(1), Fraction(-1)]

    q_poly: Poly = [
        Fraction(1),
        Fraction(2),
        Fraction(2),
        Fraction(0),
        Fraction(-5),
        Fraction(-14),
        Fraction(-28),
        Fraction(-14),
        Fraction(-5),
        Fraction(0),
        Fraction(2),
        Fraction(2),
        Fraction(1),
    ]

    # 1. Exact derivative numerator identity: (S_8 + 4 w S_8') S_7 - 5 w S_8 S_7' == (1 - w) Q(w)
    ds7 = poly_deriv(s7)
    ds8 = poly_deriv(s8)
    lhs_num = poly_sub(
        poly_mul(poly_add(s8, poly_mul([Fraction(0), Fraction(4)], ds8)), s7),
        poly_mul([Fraction(0), Fraction(5)], poly_mul(s8, ds7)),
    )
    rhs_num = poly_mul(one_minus_w, q_poly)
    assert lhs_num == rhs_num

    # 2. Exact Descartes transform (1 + t)^12 * Q(t / (1 + t))
    one_plus_t: Poly = [Fraction(1), Fraction(1)]
    t_poly: Poly = [Fraction(0), Fraction(1)]
    desc_poly: Poly = [Fraction(0)]
    for deg, coeff in enumerate(q_poly):
        if coeff != 0:
            term = poly_mul([coeff], poly_mul(poly_pow(t_poly, deg), poly_pow(one_plus_t, 12 - deg)))
            desc_poly = poly_add(desc_poly, term)
    expected_desc_asc: Poly = [
        Fraction(1),
        Fraction(14),
        Fraction(90),
        Fraction(350),
        Fraction(910),
        Fraction(1638),
        Fraction(2002),
        Fraction(1464),
        Fraction(240),
        Fraction(-700),
        Fraction(-756),
        Fraction(-336),
        Fraction(-56),
    ]
    assert desc_poly == expected_desc_asc
    signs = [1 if c > 0 else -1 for c in reversed(desc_poly) if c != 0]
    sign_changes = sum(1 for i in range(len(signs) - 1) if signs[i] != signs[i + 1])
    assert sign_changes == 1

    # 3. Exact characteristic-polynomial identity at mu = 1:
    # S_8^2 - 2(1 + w) S_7 S_8 - 36 w^7 + 4 w S_7^2 == -(1 - w)^2 Q(w)
    s8_sq = poly_pow(s8, 2)
    term_tr1 = poly_mul([Fraction(2), Fraction(2)], poly_mul(s7, s8))
    term_tr2 = [Fraction(0)] * 7 + [Fraction(36)]
    term_det = poly_mul([Fraction(0), Fraction(4)], poly_pow(s7, 2))
    p1_num = poly_add(poly_sub(poly_sub(s8_sq, term_tr1), term_tr2), term_det)
    expected_p1_num = poly_sub([Fraction(0)], poly_mul(poly_pow(one_minus_w, 2), q_poly))
    assert p1_num == expected_p1_num

    # 4. Certified rational brackets for w_* and b_*
    w_lo = Fraction(5766279415, 10000000000)
    w_hi = Fraction(5766279416, 10000000000)
    assert poly_eval(q_poly, w_lo) > 0
    assert poly_eval(q_poly, w_hi) < 0

    b_lo = w_lo * (poly_eval(s8, w_lo) ** 4) / (poly_eval(s7, w_hi) ** 5)
    b_hi = w_hi * (poly_eval(s8, w_hi) ** 4) / (poly_eval(s7, w_lo) ** 5)
    b0 = Fraction(4096, 16807)
    assert Fraction(25868852, 100000000) < b_lo < b_hi < Fraction(25868854, 100000000)
    assert b0 == poly_eval(w_poly, Fraction(1)) * (poly_eval(s8, Fraction(1)) ** 4) / (poly_eval(s7, Fraction(1)) ** 5)
    assert b0 < b_lo

    # 5. Multiplier classification and super-exponential escape across sample w in (0, 1)
    decimal.getcontext().prec = 60
    # Refine w_* to 50 digits via Newton's method on Q(w) = 0
    w_star_d = decimal.Decimal("0.576627941554829")
    for _ in range(8):
        qw = sum(decimal.Decimal(int(c)) * (w_star_d**deg) for deg, c in enumerate(q_poly))
        dqw = sum(decimal.Decimal(deg * int(c)) * (w_star_d ** (deg - 1)) for deg, c in enumerate(q_poly) if deg > 0)
        w_star_d = w_star_d - qw / dqw
    for wd, expected_type in [
        (decimal.Decimal("0.3"), "saddle"),
        (w_star_d, "fold_near"),
        (decimal.Decimal("0.8"), "repeller"),
    ]:
        s7d = sum(wd**k for k in range(7))
        s8d = sum(wd**k for k in range(8))
        ud = s7d / s8d
        vd = wd * ud
        bd = wd * (s8d**4) / (s7d**5)
        assert abs(ud - (ud**2 + bd * (vd**6))) < decimal.Decimal("1e-50")
        assert abs(vd - (vd**2 + bd * (ud**6))) < decimal.Decimal("1e-50")
        tr = 2 * (ud + vd) + 36 * (bd**2) * ((ud * vd) ** 5)
        det = 4 * ud * vd
        disc = (tr * tr - 4 * det).sqrt()
        mu_small = (tr - disc) / 2
        mu_large = (tr + disc) / 2
        assert 0 < mu_small < mu_large and mu_large > 2 * ud > 1
        if expected_type == "saddle":
            assert mu_small < 1
        elif expected_type == "repeller":
            assert mu_small > 1
        else:
            assert abs(mu_small - 1) < decimal.Decimal("1e-45")
            # Verify super-exponential escape from (1 + eps)(u, v) at the fold
            eps = decimal.Decimal("1e-4")
            x0, x1 = (1 + eps) * ud, (1 + eps) * vd
            for _ in range(18):
                nx0 = x0 * x0 + bd * (x1**6)
                nx1 = x1 * x1 + bd * (nx0**6)
                x0, x1 = nx0, nx1
                if x0 > decimal.Decimal("1e20") and x1 > decimal.Decimal("1e20"):
                    break
            assert x0 > decimal.Decimal("1e20") and x1 > decimal.Decimal("1e20")


def main() -> int:
    t0 = time.perf_counter()
    check_part1_critical()
    check_part2_supercritical()
    check_part3_tropical_somos4()
    check_part4_powerlaw()
    elapsed = time.perf_counter() - t0
    print(f"ALL_CHECKS_OK ({elapsed:.3f}s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
