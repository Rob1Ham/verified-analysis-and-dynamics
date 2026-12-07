"""Independent exact-rational, high-precision decimal, and Monte Carlo checks
for the counterexample to the high-dimensional Hall projection conjecture for
harmonic measure (posed in Knopf, Ark. Mat. 24 (1986), no. 1, 103-118).

Uses Python standard library only (`python3 -I`). Runs in under 2 seconds.
"""
from __future__ import annotations

import decimal
import math
import random
import time
from decimal import Decimal
from fractions import Fraction

decimal.getcontext().prec = 60


def check_scales_exact() -> None:
    """Verify (P1)-(P4) and base dimensions in exact rational arithmetic."""
    # 1. Union-bound scales: K = 2^(2n+8), gamma = 5, d_n = 2^(40n^2 + 162n + 26)
    d1_union_exp = 40 * 1 + 162 * 1 + 26
    assert d1_union_exp == 228, f"Expected 228, got {d1_union_exp}"

    for n in range(1, 5):
        K = 2 ** (2 * n + 8)
        assert K % 16 == 0
        h = [Fraction(1, 16) * Fraction(1, K ** (10 * i)) for i in range(n + 2)]
        L = [4 * (K ** (5 * i + 1)) for i in range(n + 1)]
        assert h[0] == Fraction(1, 16)
        for i in range(n + 1):
            # (P1) L_i^2 * h_i = K^2
            assert Fraction(L[i] ** 2) * h[i] == K ** 2
            # (P2) h_{i+1} = K^(-10) h_i <= h_i / 2
            assert h[i + 1] == h[i] * Fraction(1, K ** 10)
            assert h[i + 1] <= h[i] / 2
            # (P3) h_{i+1} * K^2 * L_i^2 = K^(-6) and 4 L_i K^2 h_{i+1} <= 1
            assert h[i + 1] * (K ** 2) * (L[i] ** 2) == Fraction(1, K ** 6)
            assert 4 * L[i] * (K ** 2) * h[i + 1] <= 1
        # (P4) d_n * h_n^2 = 1024 * K (checked via exponents to avoid 2^1314 allocation)
        exp_dn = 40 * n * n + 162 * n + 26
        exp_hn_sq = -8 - 20 * n * (2 * n + 8)
        assert exp_dn + exp_hn_sq == 10 + (2 * n + 8)

    # 2. Filtration-Riccati scales: K = 64n, gamma = 3, d_n = 2^18 * (64n)^(12n+1)
    d1_ric = (2 ** 18) * ((64 * 1) ** (12 * 1 + 1))
    assert d1_ric == 2 ** 96, f"Expected 2^96, got {d1_ric}"

    for n in range(1, 6):
        K = 64 * n
        assert K % 16 == 0 and K >= 64
        h = [Fraction(1, 16) * Fraction(1, K ** (6 * i)) for i in range(n + 2)]
        L = [4 * (K ** (3 * i + 1)) for i in range(n + 1)]
        d_n = (2 ** 18) * (K ** (12 * n + 1))
        assert h[0] == Fraction(1, 16)
        for i in range(n + 1):
            # (P1) L_i^2 * h_i = K^2
            assert Fraction(L[i] ** 2) * h[i] == K ** 2
            # (P2) h_{i+1} = K^(-6) h_i <= h_i / 64 < h_i / 2
            assert h[i + 1] == h[i] * Fraction(1, K ** 6)
            assert h[i + 1] <= h[i] / 64
            # (P3) h_{i+1} * K^2 * L_i^2 = K^(-2) and 4 L_i K^2 h_{i+1} <= 1
            assert h[i + 1] * (K ** 2) * (L[i] ** 2) == Fraction(1, K ** 2)
            assert 4 * L[i] * (K ** 2) * h[i + 1] <= 1
        # (P4) d_n * h_n^2 = 1024 * K
        assert Fraction(d_n) * (h[n] ** 2) == 1024 * K
        # Conditional variance check: L_i^2 * (h_i - h_{i+1}) / (7/16) > K^2
        for i in range(n):
            cond_var_lb = Fraction(L[i] ** 2) * (h[i] - h[i + 1]) / Fraction(7, 16)
            assert cond_var_lb > K ** 2


def riccati_fraction(p: Fraction, n: int) -> Fraction:
    q = Fraction(1, 1)
    for _ in range(n):
        q = 2 * p * q - (p * q) ** 2
    return q


def riccati_decimal(p: Decimal, n: int) -> Decimal:
    q = Decimal(1)
    for _ in range(n):
        q = 2 * p * q - (p * q) ** 2
    return q


def check_riccati_and_rates() -> tuple[Fraction, Decimal, Decimal]:
    """Verify exact rational Riccati values and 152 log(log d)/log d across n >= 1."""
    # Exact n = 1 check: u(0) <= 1955 / 2048
    p1 = Fraction(1, 2) + Fraction(9, 32)
    q1 = riccati_fraction(p1, 1)
    err1 = Fraction(5, 2048)
    tot1 = q1 + err1
    assert q1 == Fraction(975, 1024)
    assert tot1 == Fraction(1955, 2048)
    assert tot1 < 1

    # Exact rational checks for n = 1..5 (denominators grow doubly-exponentially)
    for n in range(1, 6):
        pn = Fraction(1, 2) + Fraction(9, 32 * n)
        qn = riccati_fraction(pn, n)
        errn = Fraction(5, 2048 * n)
        closed_n = Fraction(4, n + 4) * ((2 * pn) ** n) + errn
        assert qn + errn <= Fraction(1955, 2048)
        assert qn <= Fraction(4, n + 4) * ((2 * pn) ** n)
        assert qn + errn <= closed_n

    # At n = 6: verify sub-1/2 threshold (tot6 = 0.482942... < 0.5) and d_6 < 2^645 in 60-digit Decimal
    p6 = Decimal(1) / Decimal(2) + Decimal(9) / Decimal(32 * 6)
    tot6 = riccati_decimal(p6, 6) + Decimal(5) / Decimal(2048 * 6)
    assert Decimal("0.4829") < tot6 < Decimal("0.4830") < Decimal("0.5")
    d6 = (2 ** 18) * ((64 * 6) ** (12 * 6 + 1))
    assert d6 < 2 ** 645

    # High-precision check across n = 1..600 and large asymptotic n
    max_prefactor_exact = Decimal(0)
    max_prefactor_closed = Decimal(0)
    ln2 = Decimal(2).ln()

    test_ns = list(range(1, 601)) + [1000, 2500, 5000]
    for n in test_ns:
        dn_dec = Decimal(n)
        pn = Decimal("0.5") + Decimal(9) / (Decimal(32) * dn_dec)
        qn = riccati_decimal(pn, n)
        err = Decimal(5) / (Decimal(2048) * dn_dec)
        closed = (Decimal(4) / (dn_dec + Decimal(4))) * ((2 * pn) ** n) + err
        assert qn + err <= closed + Decimal("1e-50")
        assert qn + err <= Decimal(1955) / Decimal(2048)

        # Worst-case d in [d_n, d_{n+1}) is the upper endpoint d_{n+1}
        m = Decimal(n + 1)
        log_d_next = Decimal(18) * ln2 + (Decimal(12) * m + Decimal(1)) * (Decimal(64) * m).ln()
        log_log_d_next = log_d_next.ln()
        ratio = log_d_next / log_log_d_next

        pref_exact = (qn + err) * ratio
        pref_closed = closed * ratio
        if pref_exact > max_prefactor_exact:
            max_prefactor_exact = pref_exact
        if pref_closed > max_prefactor_closed:
            max_prefactor_closed = pref_closed
        assert pref_exact < Decimal(152), f"Exact prefactor exceeded 152 at n={n}: {pref_exact}"
        assert pref_closed < Decimal(152), f"Closed prefactor exceeded 152 at n={n}: {pref_closed}"

    # Check asymptotic constant 27 / (1 - exp(-9/16)) < 63
    asymp_const = Decimal(27) / (Decimal(1) - (-Decimal(9) / Decimal(16)).exp())
    assert Decimal("62.75") < asymp_const < Decimal(63)
    return tot1, max_prefactor_exact, max_prefactor_closed


def check_variational_optimality() -> Decimal:
    """Verify Theorem 1.5 across uniform, geometric, linear, and inverse scale profiles."""
    c0 = Decimal("1.5")
    c1 = Decimal("12.0")
    min_ratio = Decimal("1e9")

    profiles = [
        ("uniform_128", [Decimal(128) * c0] * 40),
        ("linear", [Decimal(40 + 6 * j) * c0 for j in range(50)]),
        ("quadratic", [Decimal(40 + j * j) * c0 for j in range(45)]),
        ("decreasing", [Decimal(40 + (45 - j) * 5) * c0 for j in range(45)]),
        ("geometric", [Decimal(40) * (Decimal("1.06") ** j) * c0 for j in range(45)]),
    ]

    for name, K_list in profiles:
        n = len(K_list)
        assert all(K >= 4 * c0 for K in K_list), name
        p_list = [Decimal("0.5") + c0 / K for K in K_list]
        assert all(Decimal("0.5") < p <= Decimal(1) for p in p_list)
        q = Decimal(1)
        for k in range(n):
            pj = p_list[n - 1 - k]
            q = 2 * pj * q - (pj * q) ** 2
        assert Decimal(0) < q <= Decimal("0.25"), f"{name}: q_n={q} not in (0, 1/4]"
        log_d = c1 * sum((K / (2 * c0)).ln() for K in K_list)
        lower_bound = (Decimal(3) * c1 / (Decimal(16) * q)) * (Decimal(1) / (Decimal(4) * q)).ln()
        assert log_d >= lower_bound, f"Theorem 1.5 violated on {name}: {log_d} < {lower_bound}"
        ratio = log_d / lower_bound
        if ratio < min_ratio:
            min_ratio = ratio

    return min_ratio


def simulate_tree_survival(depth: int, p_open: float, rng: random.Random) -> bool:
    """Recursively sample lazy subtree survival on a binary tree of given depth."""
    if depth == 0:
        return True
    if rng.random() < p_open and simulate_tree_survival(depth - 1, p_open, rng):
        return True
    if rng.random() < p_open and simulate_tree_survival(depth - 1, p_open, rng):
        return True
    return False


def check_monte_carlo_tree() -> list[tuple[int, float, float, float, float]]:
    """Compare critical q_n, exact Riccati q_n^*, Monte Carlo survival, and naive union bound."""
    rng = random.Random(19860104)
    trials = 8000
    rows: list[tuple[int, float, float, float, float]] = []

    for n in range(1, 8):
        p_n = 0.5 + 9.0 / (32.0 * n)
        q_crit = float(riccati_fraction(Fraction(1, 2), n))
        q_ric = float(riccati_decimal(Decimal("0.5") + Decimal(9) / Decimal(32 * n), n))
        hits = sum(1 for _ in range(trials) if simulate_tree_survival(n, p_n, rng))
        mc_est = hits / trials
        # Naive union bound at linear scale K = 64n: q_n + (2^(n+1)-2) * (18 / (64n))
        naive_union = q_crit + ((2 ** (n + 1)) - 2) * (18.0 / (64.0 * n))

        # 5-sigma binomial tolerance check between Monte Carlo and exact Riccati survival
        se = math.sqrt(q_ric * (1.0 - q_ric) / trials)
        assert abs(mc_est - q_ric) <= 5.0 * se, (
            f"MC mismatch at depth {n}: mc={mc_est:.4f}, exact={q_ric:.4f}, se={se:.4f}"
        )
        rows.append((n, q_crit, q_ric, mc_est, naive_union))

    # By depth n = 6, naive union bound at K = 64n exceeds 1 while Riccati drops below 1/2
    assert rows[5][4] > 1.0 and rows[5][2] < 0.50
    return rows


def main() -> None:
    t0 = time.perf_counter()
    check_scales_exact()
    tot1, max_pref_exact, max_pref_closed = check_riccati_and_rates()
    min_opt_ratio = check_variational_optimality()
    mc_rows = check_monte_carlo_tree()
    elapsed = time.perf_counter() - t0

    print("1. Scale hierarchy (P1)-(P4) exact Q check: PASS (d_1^ric = 2^96, d_1^union = 2^228)")
    print(
        f"2. Riccati n=1 bound: {tot1} = {float(tot1):.6f} < 1; "
        f"max exact prefactor = {float(max_pref_exact):.4f} < 152 "
        f"(closed-form max = {float(max_pref_closed):.4f} < 152)"
    )
    print(f"3. Variational optimality (Theorem 1.5) min ratio log(d)/LB = {float(min_opt_ratio):.4f} >= 1.0")
    print("4. Binary tree survival (K = 64n): critical q_n vs Riccati q_n^* vs MC vs naive union:")
    for n, q_crit, q_ric, mc_est, naive_u in mc_rows:
        print(
            f"   n={n}: q_crit={q_crit:.4f}, q_ric={q_ric:.4f}, "
            f"MC={mc_est:.4f}, naive_union_at_64n={naive_u:.4f}"
        )
    print(f"PASS ({elapsed:.3f}s)")


if __name__ == "__main__":
    main()
