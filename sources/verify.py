#!/usr/bin/env python3
"""
Standalone verification script for:
"Complete Pairing-Graph and Minimum-Loop Classification of the Polymer Folding Entropy Rate"

Runs 8 self-contained test suites matching Section 8 of proof.md.
Exits 0 if and only if every assertion passes.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product
import math
import random
import time

import numpy as np
import sympy as sp


# =============================================================================
# Core pairing-graph utilities
# =============================================================================

def exact_invariants(A_list):
    """Exact rational evaluation of Class III pairing-graph invariants."""
    A = sp.Matrix(A_list)
    q = A.rows
    D = int(sum(A))
    assert D > 0 and A == A.T
    rank = A.rank()
    degs = [int(sum(A.row(i))) for i in range(q)]
    b = sp.Rational(sum(degs[i] * (q - degs[i]) for i in range(q)), 2 * D)
    if rank <= 1:
        return dict(q=q, D=D, rank=rank, b=b)
    J = sp.ones(q, q)
    N = J - A
    g2 = sp.Rational(sum(degs[i] * (q - degs[i]) ** 2 for i in range(q)), D)
    r2 = sp.Rational(
        sum((q - degs[v]) * sum(degs[u] for u in range(q) if A[u, v] == 0) for v in range(q)),
        D,
    )
    vN = sp.Matrix([N[i, j] for i in range(q) for j in range(q)])
    Akron = sp.kronecker_product(A, A)
    M = sp.eye(q * q) - Akron / D
    S = (vN.T * M.LUsolve(vN))[0, 0]
    kappa = 2 * g2 + 2 * r2 - 8 * b ** 2 - S
    c_stem = kappa / (16 * b ** 2)
    c4 = c_stem + 2 * (sp.Rational(q, 4 * b)) ** 2
    c3 = c_stem - sp.Rational(9, 2) * (sp.Rational(q, 4 * b)) ** 3
    return dict(q=q, D=D, rank=rank, b=b, g2=g2, r2=r2, S=S, kappa=kappa,
                c_stem=c_stem, c4=c4, c3=c3)


def rel_from_matrix(A_list):
    q = len(A_list)
    return {(i, j) for i in range(q) for j in range(q) if A_list[i][j]}


def blowup(A_list, r):
    q = len(A_list)
    return [[A_list[i // r][j // r] for j in range(q * r)] for i in range(q * r)]


def lcs_table(u, v, R):
    lu, lv = len(u), len(v)
    dp = [[0] * (lv + 1) for _ in range(lu + 1)]
    for i in range(lu):
        ui = u[i]
        row_prev = dp[i]
        row_curr = dp[i + 1]
        for j in range(lv):
            best = row_prev[j + 1]
            if row_curr[j] > best:
                best = row_curr[j]
            if (ui, v[j]) in R and row_prev[j] + 1 > best:
                best = row_prev[j] + 1
            row_curr[j + 1] = best
    return dp


def max_pairs_fold(w, R, ell):
    """Exact DP for max number of non-crossing pairs with min hairpin loop ell."""
    n = len(w)
    if n == 0:
        return 0
    dp = [[0] * n for _ in range(n)]
    for length in range(ell + 2, n + 1):
        for i in range(n - length + 1):
            j = i + length - 1
            best = dp[i + 1][j]
            if dp[i][j - 1] > best:
                best = dp[i][j - 1]
            if (w[i], w[j]) in R:
                val = 1 + (dp[i + 1][j - 1] if i + 1 <= j - 1 else 0)
                if val > best:
                    best = val
            for k in range(i, j):
                val = dp[i][k] + dp[k + 1][j]
                if val > best:
                    best = val
            dp[i][j] = best
    return dp[0][n - 1]


# Standard test graphs
WC = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]
WOB = [[0, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0]]
K2 = [[0, 1], [1, 0]]
UNIV2 = [[1, 1], [1, 0]]  # Universal vertex 0 + edge 0-1 (rank 2, q=2, D=3)
K3 = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
P3 = [[0, 1, 0], [1, 0, 1], [0, 1, 0]]
I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
I4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
K2_ISO3 = [[0, 1, 0], [1, 0, 0], [0, 0, 0]]
K2_ISO4 = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
STAR4 = [[0, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0]]
K4 = [[0 if i == j else 1 for j in range(4)] for i in range(4)]


# =============================================================================
# Suite 1: Exact invariants, closed-form families, and blow-up invariance
# =============================================================================

def test_suite_1():
    print("[Suite 1] Exact invariants, closed-form families, and blow-up invariance...")
    # DNA specializations
    r_wc = exact_invariants(WC)
    assert r_wc["D"] == 4 and r_wc["b"] == sp.Rational(3, 2)
    assert r_wc["S"] == 16 and r_wc["kappa"] == 2
    assert r_wc["c_stem"] == sp.Rational(1, 18)
    assert r_wc["c4"] == sp.Rational(17, 18)
    assert r_wc["c3"] == sp.Rational(-23, 18)
    assert 4 * r_wc["b"] + 2 * 4 == 14

    r_wob = exact_invariants(WOB)
    assert r_wob["D"] == 6 and r_wob["b"] == sp.Rational(7, 6)
    assert r_wob["S"] == sp.Rational(2064, 133)
    assert r_wob["kappa"] == sp.Rational(-3680, 1197)
    assert r_wob["c_stem"] == sp.Rational(-920, 6517)
    assert r_wob["c4"] == sp.Rational(8656, 6517)
    assert r_wob["c3"] == sp.Rational(-19388, 6517)
    assert 4 * r_wob["b"] + 2 * 4 == sp.Rational(38, 3)

    # Involutive (1-regular) pairings A^2 = I_q for q = 2..8
    for q in range(2, 9):
        # Palindrome I_q
        Iq = [[1 if i == j else 0 for j in range(q)] for i in range(q)]
        ri = exact_invariants(Iq)
        c_stem_pred = sp.Rational(q * q - 4 * q + 2, 4 * (q - 1) ** 2)
        c4_pred = sp.Rational(3 * q * q - 4 * q + 2, 4 * (q - 1) ** 2)
        c3_pred = -sp.Rational(5 * q ** 3 + 20 * q ** 2 - 24 * q + 8, 16 * (q - 1) ** 3)
        assert ri["S"] == q * q
        assert ri["c_stem"] == c_stem_pred
        assert ri["c4"] == c4_pred and ri["c4"] > 0
        assert ri["c3"] == c3_pred and ri["c3"] < 0
        if q in (2, 3):
            assert ri["c_stem"] < 0
        else:
            assert ri["c_stem"] > 0
        # Even q: also check (q/2) K_2
        if q % 2 == 0:
            rK2 = [[1 if (i // 2 == j // 2 and i != j) else 0 for j in range(q)] for i in range(q)]
            rk = exact_invariants(rK2)
            assert rk["c_stem"] == c_stem_pred and rk["c4"] == c4_pred and rk["c3"] == c3_pred

    # Complete simple graphs K_q for q = 2..7
    for q in range(2, 8):
        Kq = [[0 if i == j else 1 for j in range(q)] for i in range(q)]
        rk = exact_invariants(Kq)
        S_pred = sp.Rational(q * q * (2 * q - 3), q * q - q - 1)
        c_stem_pred = -sp.Rational(2 * q ** 3 - 5 * q ** 2 + 2 * q + 2, 4 * (q * q - q - 1))
        c4_pred = sp.Rational(2 * q ** 4 - 4 * q ** 3 + 3 * q ** 2 - 2 * q - 2, 4 * (q * q - q - 1))
        c3_pred = -sp.Rational(
            9 * q ** 5 - 9 * q ** 4 - q ** 3 - 20 * q ** 2 + 8 * q + 8,
            16 * (q * q - q - 1),
        )
        assert rk["S"] == S_pred
        assert rk["c_stem"] == c_stem_pred and rk["c_stem"] < 0
        assert rk["c4"] == c4_pred and rk["c4"] > 0
        assert rk["c3"] == c3_pred and rk["c3"] < 0

    # Extra diverse graphs: STAR4, K2_ISO4, UNIV2
    r_star = exact_invariants(STAR4)
    assert r_star["c_stem"] == sp.Rational(-1, 3)
    r_iso = exact_invariants(K2_ISO4)
    assert r_iso["c_stem"] == sp.Rational(1, 6)
    r_u2 = exact_invariants(UNIV2)
    assert r_u2["D"] == 3 and r_u2["b"] == sp.Rational(1, 6) and r_u2["c_stem"] == sp.Rational(-7, 8)

    # Blow-up invariance for r = 2, 3
    for base in (K2, UNIV2, P3):
        rb = exact_invariants(base)
        for r in (2, 3):
            rbu = exact_invariants(blowup(base, r))
            assert rbu["D"] == r * r * rb["D"]
            assert rbu["b"] == r * rb["b"]
            assert rbu["S"] == r * r * rb["S"]
            assert rbu["c_stem"] == rb["c_stem"]
            assert rbu["c4"] == rb["c4"]
            assert rbu["c3"] == rb["c3"]
    # Also blow-up r=2 of Wobble (q=8)
    rbu_wob = exact_invariants(blowup(WOB, 2))
    assert rbu_wob["c_stem"] == r_wob["c_stem"] and rbu_wob["c4"] == r_wob["c4"] and rbu_wob["c3"] == r_wob["c3"]
    print("  PASS")


# =============================================================================
# Suite 2: Zero-gap jump (all q<=4 matrices) and Rank-1 exact sandwich
# =============================================================================

def test_suite_2():
    print("[Suite 2] Zero-gap jump (all nonempty symmetric matrices q<=4) and Rank-1 sandwich...")
    # Over all nonempty symmetric 0-1 matrices: for q=2,3,4 check that Tr(A^4) = D^2 at rank 1 and Tr(A^4) < D^2
    # at rank >= 2; for q=2,3 also check N_{0,R}(2, 0) = 2 D^2 - Tr(A^4) by direct enumeration of four-letter words
    checked_matrices = 0
    for q in (2, 3, 4):
        edges = [(i, j) for i in range(q) for j in range(i, q)]
        for mask in range(1, 1 << len(edges)):
            A = np.zeros((q, q), dtype=int)
            for idx, (i, j) in enumerate(edges):
                if (mask >> idx) & 1:
                    A[i, j] = A[j, i] = 1
            D = int(A.sum())
            trA4 = int(np.trace(A @ A @ A @ A))
            rank = int(np.linalg.matrix_rank(A))
            # For q<=3 also cross-check by brute force word enumeration at n=4
            if q <= 3:
                R = {(i, j) for i in range(q) for j in range(q) if A[i, j]}
                n02 = sum(
                    1 for w in product(range(q), repeat=4)
                    if ((w[0], w[1]) in R and (w[2], w[3]) in R)
                    or ((w[0], w[3]) in R and (w[1], w[2]) in R)
                )
                assert n02 == 2 * D * D - trA4
            if rank == 1:
                assert trA4 == D * D
                assert 2 * D * D - trA4 == D * D
            else:
                assert trA4 < D * D
                assert 2 * D * D - trA4 > D * D
            checked_matrices += 1
    assert checked_matrices == (2 ** 3 - 1) + (2 ** 6 - 1) + (2 ** 10 - 1)

    # Exhaustive Rank-1 sandwich check
    for (q, k, n_max) in [(2, 1, 8), (3, 1, 6), (3, 2, 6)]:
        R = {(i, j) for i in range(k) for j in range(k)}
        for n in range(2, n_max + 1):
            for ell in (0, 1, 2, 3):
                mp_counts = defaultdict(int)
                for w in product(range(q), repeat=n):
                    mp_counts[max_pairs_fold(w, R, ell)] += 1
                for m in range(1, n // 2 + 1):
                    s = n - 2 * m
                    if s < ell:
                        continue
                    N_val = sum(cnt for mp, cnt in mp_counts.items() if mp >= m)
                    lo = sum(math.comb(n, r) * (k ** r) * ((q - k) ** (n - r)) for r in range(2 * m + ell, n + 1))
                    hi = sum(math.comb(n, r) * (k ** r) * ((q - k) ** (n - r)) for r in range(2 * m, n + 1))
                    assert lo <= N_val <= hi, f"Rank-1 sandwich failed: q={q},k={k},n={n},l={ell},m={m}"
    print(f"  PASS ({checked_matrices} matrices checked + Rank-1 exhaustive sandwich)")


# =============================================================================
# Suite 3: Universal spectral two-matching bound (Lemma 1)
# =============================================================================

def test_suite_3():
    print("[Suite 3] Universal spectral two-matching bound (Lemma 1)...")
    graphs = [
        ("WC", WC), ("Wobble", WOB), ("K2", K2), ("UNIV2", UNIV2),
        ("K3", K3), ("K4", K4), ("I4", I4), ("STAR4", STAR4), ("K2_ISO4", K2_ISO4),
    ]
    for name, A_list in graphs:
        A_np = np.array(A_list, dtype=float)
        q = A_np.shape[0]
        D = int(A_np.sum())
        evs = np.linalg.eigvalsh(A_np)
        rho = float(np.max(np.abs(evs)))
        gamma = (rho * rho) / D
        assert gamma < 1.0 - 1e-12
        A_sp = sp.Matrix(A_list)
        ones = sp.ones(q, 1)
        beta1 = sp.Rational(int((ones.T * (A_sp ** 3) * ones)[0, 0]), D * D)
        assert beta1 < 1
        k0 = math.ceil(math.log(q) / math.log(1.0 / gamma)) + 1
        theta = max(math.sqrt(gamma), D / (q * q), float(beta1) ** (1.0 / (2 * k0)))
        assert 0.0 < theta < 1.0

        # Check all four component types in exact rational arithmetic up to k=30
        Apow = sp.eye(q)
        for p in range(1, 62):
            Apow = Apow * A_sp
            if p % 2 == 0:
                k = p // 2
                # Even cycle (k >= 2)
                if k >= 2 and k <= 30:
                    prob = Fraction(int(Apow.trace()), D ** k)
                    assert float(prob) <= theta ** k + 1e-12, f"{name} cycle k={k}"
                # Blue-red path (k >= 1)
                if k <= 30:
                    prob = Fraction(int((ones.T * Apow * ones)[0, 0]), q * (D ** k))
                    assert float(prob) <= theta ** k + 1e-12, f"{name} BR k={k}"
            else:
                # Red-red path: p = 2k - 1 -> k = (p+1)//2
                k_rr = (p + 1) // 2
                if 1 <= k_rr <= 30:
                    prob = Fraction(int((ones.T * Apow * ones)[0, 0]), (q * q) * (D ** (k_rr - 1)))
                    assert float(prob) <= theta ** k_rr + 1e-12, f"{name} RR k={k_rr}"
                # Blue-blue path: p = 2k + 1 -> k = (p-1)//2
                k_bb = (p - 1) // 2
                if 1 <= k_bb <= 30:
                    prob = Fraction(int((ones.T * Apow * ones)[0, 0]), D ** (k_bb + 1))
                    assert float(prob) <= theta ** k_bb + 1e-12, f"{name} BB k={k_bb}"
    print("  PASS")


# =============================================================================
# Suite 4: Minimal-cut factorization (Lemma 2)
# =============================================================================

def test_suite_4():
    print("[Suite 4] Minimal-cut factorization (Lemma 2)...")
    total_tests = 0
    for (name, A_list, max_tot) in [
        ("K2", K2, 6),
        ("UNIV2", UNIV2, 6),
        ("K3", K3, 6),
        ("P3", P3, 6),
        ("I3", I3, 6),
        ("WC", WC, 5),
        ("Wobble", WOB, 5),
    ]:
        q = len(A_list)
        R = rel_from_matrix(A_list)
        # Test all pairs (lu, lv) with 1 <= lu + lv <= max_tot (including (1,5) and (5,1) when max_tot=6!)
        for lu in range(1, max_tot):
            for lv in range(1, max_tot - lu + 1):
                for u in product(range(q), repeat=lu):
                    for v in product(range(q), repeat=lv):
                        dp = lcs_table(u, v, R)
                        m = dp[lu][lv]
                        if m == 0:
                            continue
                        for B in range(1, m + 1):
                            # Find minimal-cut prefix (a, c) with LCS(u[:a], v[:c]) = B and suffix LCS = m - B
                            best_pair = None
                            for a in range(1, lu + 1):
                                for c in range(1, lv + 1):
                                    if dp[a][c] == B:
                                        suf_lcs = lcs_table(u[a:], v[c:], R)[lu - a][lv - c]
                                        if suf_lcs == m - B:
                                            if best_pair is None or (a + c) < (best_pair[0] + best_pair[1]):
                                                best_pair = (a, c)
                            assert best_pair is not None
                            a, c = best_pair
                            # Verify (u[:a], v[:c]) in C_B
                            assert dp[a][c] == B
                            assert dp[a - 1][c] == B - 1
                            assert dp[a][c - 1] == B - 1
                            total_tests += 1
    print(f"  PASS ({total_tests} minimal-cut checks including (1,5) and (5,1))")


# =============================================================================
# Suite 5: Exact C_B counts and band-DP cross-check (Lemma 3)
# =============================================================================

def band_dp_TB(A_list, B_max):
    """Exact DP counting T_B (two-sided e=2 members of C_B) for B = 1..B_max."""
    q = len(A_list)
    R = rel_from_matrix(A_list)
    # State after reading u[0..i-1], v[0..i-1] (length i):
    # (d_diag, d_up, d_left, u_last, v_last) where
    #   d_diag = i - LCS(u[:i], v[:i]) in {0, 1, 2}
    #   d_up   = (i-1) - LCS(u[:i-1], v[:i]) in {0, 1, 2} (for i>=1)
    #   d_left = (i-1) - LCS(u[:i], v[:i-1]) in {0, 1, 2} (for i>=1)
    # Wait: (u, v) of length n = B + 1 is in C_B with e=2 iff:
    #   LCS(u, v) = B (so d_diag = 1),
    #   LCS(u^-, v) = B - 1 (so n-1 - LCS(u^-, v) = 1 -> d_up = 1),
    #   LCS(u, v^-) = B - 1 (so n-1 - LCS(u, v^-) = 1 -> d_left = 1).
    # Note: LCS(u[:i], v[:i]) >= LCS(u[:i-1], v[:i]) >= LCS(u[:i-1], v[:i-1]).
    # Using deficit delta(a, b) = min(a, b) - LCS(u[:a], v[:b]) capped at 2:
    #   diag = i - LCS(i, i), up = (i-1) - LCS(i-1, i), left = (i-1) - LCS(i, i-1).
    # Transition from step i to i+1 upon adding (u_new, v_new):
    #   LCS(i, i+1) = max(LCS(i, i), LCS(i-1, i+1) if? wait: we also need LCS(i-1, i+1)?)
    # Better: standard band-DP on edit distance E(a, b) = a + b - 2 LCS(a, b) <= 2!
    # For |a - b| <= 1, E(i, i) = 2*diag, E(i-1, i) = 2*up + 1, E(i, i-1) = 2*left + 1.
    # For step i -> i+1:
    #   The update min(E(i, i) + 1, E(i, i-1) if (u_new, v_prev) in R else inf) detects E(i+1, i) = 1 exactly.
    #   The full minimum for E(i+1, i) also includes E(i+1, i-1) + 1.
    #   Wait: E(i+1, i) can also come from E(i+1, i-1) + 1, which is >= 2 + 1 = 3!
    #   Since we only care about E(i+1, i) <= 3 (because E(i+1, i+1) = 2 needs E(i+1, i) <= 3!):
    #   Wait: to get E(i+1, i) = 3 we only need to know if E(i+1, i) == 1 or >= 3!
    #   Because E(i+1, i) has odd parity! Its possible values are 1, 3, 5, ...!
    #   Can E(i+1, i) == 1 come from E(i+1, i-1) + 1? NO, because E(i+1, i-1) >= 2 so +1 >= 3!
    #   So E(i+1, i) == 1 iff (E(i, i) == 0) OR (E(i, i-1) == 1 and (u_new, v_prev) in R)!
    #   And E(i+1, i+1) in {0, 2, >=4}:
    #     E(i+1, i+1) == 0 iff E(i, i) == 0 and (u_new, v_new) in R;
    #     E(i+1, i+1) == 2 iff not 0, and ( (E(i, i) == 2 and (u_new, v_new) in R) or E(i+1, i) == 1 or E(i, i+1) == 1 )!
    #   Check condition for C_B at step n = B + 1:
    #     LCS(n, n) = n - 1  <=>  E(n, n) = 2;
    #     LCS(n-1, n) = n - 2  <=>  E(n-1, n) = (2n-1) - 2(n-2) = 3  <=>  E(n-1, n) != 1!
    #     LCS(n, n-1) = n - 2  <=>  E(n, n-1) != 1!
    #   WAIT A SECOND! That's 100% EXACT and tiny!
    # State: (e_diag in {0, 2}, e_up1 in {0, 1}, e_left1 in {0, 1}, u_last, v_last)
    # where e_up1 = 1 means E(i-1, i) == 1, and e_left1 = 1 means E(i, i-1) == 1.
    # Initial (i=0): (0, 0, 0, -1, -1)
    dp = {(0, 0, 0, -1, -1): 1}
    TB_list = []
    for step in range(1, B_max + 2):
        ndp = defaultdict(int)
        for (ed, eu1, el1, ul, vl), cnt in dp.items():
            for un in range(q):
                for vn in range(q):
                    if step == 1:
                        n_el1 = 1  # E(1, 0) = 1
                        n_eu1 = 1  # E(0, 1) = 1
                    else:
                        n_el1 = 1 if (ed == 0 or (el1 == 1 and (un, vl) in R)) else 0
                        n_eu1 = 1 if (ed == 0 or (eu1 == 1 and (ul, vn) in R)) else 0
                    if ed == 0 and (un, vn) in R:
                        n_ed = 0
                    elif (ed == 2 and (un, vn) in R) or n_el1 == 1 or n_eu1 == 1:
                        n_ed = 2
                    else:
                        continue  # E >= 4, cannot recover to E <= 2
                    ndp[(n_ed, n_eu1, n_el1, un, vn)] += cnt
        dp = ndp
        if step >= 2:
            # B = step - 1; C_B requires ed == 2, eu1 == 0, el1 == 0
            tb = sum(cnt for (ed, eu1, el1, _, _), cnt in dp.items() if ed == 2 and eu1 == 0 and el1 == 0)
            TB_list.append(tb)
    return TB_list


def test_suite_5():
    print("[Suite 5] Exact C_B counts and band-DP cross-check (Lemma 3)...")
    # Exhaustive enumeration of y0, y1, y2_one, T_B
    for (name, A_list, B_vals) in [
        ("I3", I3, (1, 2)),
        ("K3", K3, (1, 2)),
        ("K2_ISO3", K2_ISO3, (1, 2)),
        ("P3", P3, (1, 2)),
        ("UNIV2", UNIV2, (1, 2, 3)),
        ("WC", WC, (1,)),
        ("Wobble", WOB, (1,)),
    ]:
        q = len(A_list)
        R = rel_from_matrix(A_list)
        inv = exact_invariants(A_list)
        D, b, g2, r2, S = inv["D"], inv["b"], inv["g2"], inv["r2"], inv["S"]
        A_sp = sp.Matrix(A_list)
        N_sp = sp.ones(q, q) - A_sp
        dp_TB = band_dp_TB(A_list, max(B_vals))

        for B in B_vals:
            y0 = sum(
                1 for u in product(range(q), repeat=B) for v in product(range(q), repeat=B)
                if (dp := lcs_table(u, v, R))[B][B] == B and dp[B - 1][B] == B - 1 and dp[B][B - 1] == B - 1
            )
            y1 = 0
            for lu, lv in [(B + 1, B), (B, B + 1)]:
                for u in product(range(q), repeat=lu):
                    for v in product(range(q), repeat=lv):
                        dp = lcs_table(u, v, R)
                        if dp[lu][lv] == B and dp[lu - 1][lv] == B - 1 and dp[lu][lv - 1] == B - 1:
                            y1 += 1
            y2_one = 0
            for lu, lv in [(B + 2, B), (B, B + 2)]:
                for u in product(range(q), repeat=lu):
                    for v in product(range(q), repeat=lv):
                        dp = lcs_table(u, v, R)
                        if dp[lu][lv] == B and dp[lu - 1][lv] == B - 1 and dp[lu][lv - 1] == B - 1:
                            y2_one += 1
            T_B = sum(
                1 for u in product(range(q), repeat=B + 1) for v in product(range(q), repeat=B + 1)
                if (dp := lcs_table(u, v, R))[B + 1][B + 1] == B
                and dp[B][B + 1] == B - 1 and dp[B + 1][B] == B - 1
            )
            assert y0 == D ** B
            assert y1 == int(4 * b * B * (D ** B))
            assert y2_one == int(2 * (D ** B) * (B * (B - 1) // 2 * 4 * b * b + B * g2))
            assert T_B == dp_TB[B - 1], f"band-DP mismatch for {name} B={B}: {T_B} vs {dp_TB[B - 1]}"
            # Subtract the main term 2*sum|X_c| and the overlap term -|X cap Y| from T_B, and check that the
            # residual Xn_Yn satisfies 0 <= Xn_Yn <= sum_{d=0}^B D^{B-d} (1^T A^d 1)^2, the terminal upper bound
            X_cap_Y = sum(
                (B + 1 - d) * (D ** (B - d)) * int((N_sp * (A_sp ** d) * N_sp * (A_sp ** d)).trace())
                for d in range(B + 1)
            )
            X_main = int(2 * (D ** B) * (B * (B - 1) // 2 * 4 * b * b + B * r2))
            Xn_Yn = T_B - (X_main - X_cap_Y)
            ones_q = sp.ones(q, 1)
            Xn_Yn_bound = sum(
                (D ** (B - d)) * (int((ones_q.T * (A_sp ** d) * ones_q)[0, 0]) ** 2)
                for d in range(B + 1)
            )
            assert 0 <= Xn_Yn <= Xn_Yn_bound, f"{name} B={B}: Xn_Yn={Xn_Yn} > {Xn_Yn_bound}"

    # Band-DP check up to B = 100 for WC, Wobble, K3, UNIV2 verifying linear slope kappa(A)
    for (name, A_list) in [("WC", WC), ("Wobble", WOB), ("K3", K3), ("UNIV2", UNIV2)]:
        inv = exact_invariants(A_list)
        D, b, g2, kappa = inv["D"], inv["b"], inv["g2"], inv["kappa"]
        TB_list = band_dp_TB(A_list, 100)
        # y2(B) / D^B - 8 b^2 B^2 = kappa * B + const + O(gamma^B)
        vals = []
        for B in (99, 100):
            y2_one = 2 * (D ** B) * (B * (B - 1) // 2 * 4 * b * b + B * g2)
            y2 = y2_one + TB_list[B - 1]
            rem = sp.Rational(y2, D ** B) - 8 * b * b * B * B
            vals.append(rem)
        slope_est = float(vals[1] - vals[0])
        assert abs(slope_est - float(kappa)) < 1e-4, f"{name}: slope {slope_est} vs kappa {float(kappa)}"
    print("  PASS")


# =============================================================================
# Suite 6: Chain-tree generating function bound (Lemma 5)
# =============================================================================

def test_suite_6():
    print("[Suite 6] Chain-tree generating function bound (Lemma 5, including n=0)...")
    # Compute exact Z_ell(z, x) = sum_{n=0}^{n_max} sum_{|w|=n} z^{(n - mu)/2} x^{mu}
    # and compare coefficientwise with chain-tree expansion F_tree(z, x) up to total degree n_max!
    for (name, A_list, n_max) in [("K2", K2, 8), ("UNIV2", UNIV2, 8), ("WC", WC, 6), ("Wobble", WOB, 6)]:
        q = len(A_list)
        R = rel_from_matrix(A_list)
        # Precompute chain weight X_{m, e} = #{(u, v) : LCS(u, v) = m, e(u, v) = e} for 2m + e <= n_max, m >= 1
        X_coeff = defaultdict(int)
        for lu in range(1, n_max):
            for lv in range(1, n_max - lu + 1):
                for u in product(range(q), repeat=lu):
                    for v in product(range(q), repeat=lv):
                        m = lcs_table(u, v, R)[lu][lv]
                        if m >= 1:
                            e = lu + lv - 2 * m
                            X_coeff[(m, e)] += 1

        # Helper for truncated bivariate series dict[(m, e)] with 2m + e <= n_max
        def mul(P, Q):
            res = defaultdict(int)
            for (m1, e1), v1 in P.items():
                for (m2, e2), v2 in Q.items():
                    if 2 * (m1 + m2) + (e1 + e2) <= n_max:
                        res[(m1 + m2, e1 + e2)] += v1 * v2
            return res

        def add(P, Q):
            res = defaultdict(int, P)
            for k, v in Q.items():
                res[k] += v
            return res

        o_ser = {(0, e): q ** e for e in range(n_max + 1)}

        for ell in (1, 2, 3, 4):
            # Actual Z_ell coefficients for lengths 0..n_max (explicitly including n=0!)
            Z_actual = defaultdict(int)
            Z_actual[(0, 0)] = 1  # empty word n=0
            for n in range(1, n_max + 1):
                for w in product(range(q), repeat=n):
                    mp = max_pairs_fold(w, R, ell)
                    mu = n - 2 * mp
                    Z_actual[(mp, mu)] += 1

            # Tree GF fixed-point iteration tau = X * (h_ell + sum_{c>=2} o^{c+1} tau^c)
            h_ser = {(0, e): q ** e for e in range(ell, n_max + 1)}
            tau = {}
            for _ in range(n_max + 1):
                # branch = sum_{c>=2} o^{c+1} tau^c
                branch = defaultdict(int)
                if tau:
                    tau_pow = mul(tau, tau)
                    o_pow = mul(o_ser, mul(o_ser, o_ser))
                    for c in range(2, n_max // 2 + 1):
                        if not tau_pow:
                            break
                        branch = add(branch, mul(o_pow, tau_pow))
                        tau_pow = mul(tau_pow, tau)
                        o_pow = mul(o_pow, o_ser)
                tau = mul(X_coeff, add(h_ser, branch))

            # Z_tree = sum_{c0>=0} o^{c0+1} tau^{c0}
            Z_tree = defaultdict(int)
            tau_pow = {(0, 0): 1}
            o_pow = dict(o_ser)
            for c0 in range(0, n_max // 2 + 1):
                Z_tree = add(Z_tree, mul(o_pow, tau_pow))
                tau_pow = mul(tau_pow, tau)
                o_pow = mul(o_pow, o_ser)
                if not tau_pow:
                    break

            # Verify empty-word constant term AND coefficientwise Z_actual <= Z_tree
            assert Z_actual[(0, 0)] == 1 and Z_tree[(0, 0)] == 1
            for (m, e), cnt in Z_actual.items():
                assert cnt <= Z_tree[(m, e)], f"GF bound failed: {name}, l={ell}, (m,e)=({m},{e})"
    print("  PASS")


# =============================================================================
# Suite 7: Exhaustive deterministic rigidity for l=1, 2 (Proposition R)
# =============================================================================

def generate_simple_folds(n, m, ell, K):
    """Enumerate all folds M in F_simple(m, n-2m; ell, K) via exact interval recursion."""
    # A fold in F_simple has outermost pair (1, n), so we enumerate rooted subtrees on [i, j]
    # with stack length >= K, leaf hairpin = ell, binary gaps = 0, single bulges u = 1.
    memo = {}

    def gen_subtree(i, j, rem_m):
        key = (i, j, rem_m)
        if key in memo:
            return memo[key]
        res = []
        length = j - i + 1
        # Stack of length a >= K starting at (i, j): pairs (i+r, j-r) for 0 <= r < a
        for a in range(K, rem_m + 1):
            inner_i = i + a - 1
            inner_j = j - a + 1
            inside_len = inner_j - inner_i - 1
            if inside_len < ell:
                break
            stack_pairs = tuple((i + r, j - r) for r in range(a))
            left_m = rem_m - a
            if left_m == 0:
                # Must be a leaf with exact hairpin size ell
                if inside_len == ell:
                    res.append((stack_pairs, ()))  # (pairs, blocking_pairs)
                continue
            # Single left bulge: unpaired inner_i + 1, child on [inner_i + 2, inner_j - 1]
            if inner_i + 2 < inner_j - 1:
                blk = (inner_i + 1, inner_j)
                for sub_p, sub_b in gen_subtree(inner_i + 2, inner_j - 1, left_m):
                    res.append((stack_pairs + sub_p, (blk,) + sub_b))
            # Single right bulge: unpaired inner_j - 1, child on [inner_i + 1, inner_j - 2]
            if inner_i + 1 < inner_j - 2:
                blk = (inner_i, inner_j - 1)
                for sub_p, sub_b in gen_subtree(inner_i + 1, inner_j - 2, left_m):
                    res.append((stack_pairs + sub_p, (blk,) + sub_b))
            # Binary branching: 0 junction gaps, left child [inner_i + 1, h], right child [h + 1, inner_j - 1]
            min_sub_len = 2 * K + ell
            for h in range(inner_i + min_sub_len, inner_j - min_sub_len):
                for m1 in range(K, left_m - K + 1):
                    m2 = left_m - m1
                    lefts = gen_subtree(inner_i + 1, h, m1)
                    if not lefts:
                        continue
                    rights = gen_subtree(h + 1, inner_j - 1, m2)
                    if not rights:
                        continue
                    for lp, lb in lefts:
                        for rp, rb in rights:
                            res.append((stack_pairs + lp + rp, lb + rb))
        memo[key] = res
        return res

    return gen_subtree(0, n - 1, m)


def test_suite_7():
    print("[Suite 7] Exhaustive deterministic rigidity for l=1, 2 (Proposition R)...")
    total_folds = 0
    for (name, A_list) in [("K2", K2), ("UNIV2", UNIV2)]:
        q = len(A_list)
        R = rel_from_matrix(A_list)
        for (ell, m, s, K) in [(1, 6, 2, 2), (2, 6, 3, 2), (2, 7, 3, 2)]:
            n = 2 * m + s
            folds = generate_simple_folds(n, m, ell, K)
            assert len(folds) >= 2, f"Expected >=2 folds for (l={ell},m={m},s={s},K={K})"
            total_folds += len(folds)
            # Precompute all valid nested runs of length K for each word? Even faster: map word -> fold index
            seen_good = {}
            for idx, (pairs, blks) in enumerate(folds):
                pair_set = set(pairs)
                # Generate all words in W_can(M) by checking valid pairs + blocking
                # Since q=2 and n<=17, enumerate words directly via paired positions (at most D^m * q^s <= 3^7 * 8 = 17496)
                paired_pos = set()
                for x, y in pairs:
                    paired_pos.add(x)
                    paired_pos.add(y)
                unpaired_pos = [p for p in range(n) if p not in paired_pos]
                R_list = sorted(R)
                w = [0] * n
                # Recursive generation over pairs then unpaired
                def check_word():
                    # Check blocking pairs
                    for bx, by in blks:
                        if (w[bx], w[by]) in R:
                            return
                    # Check false runs of length K
                    for p in range(n - 2 * K + 1):
                        for p2 in range(p + 2 * K - 1, n):
                            ok_run = True
                            disjoint = True
                            for r in range(K):
                                x, y = p + r, p2 - r
                                if (w[x], w[y]) not in R:
                                    ok_run = False
                                    break
                                if (x, y) in pair_set:
                                    disjoint = False
                                    break
                            if ok_run and disjoint:
                                return  # in E_bad(M)
                    wt = tuple(w)
                    assert wt not in seen_good, (
                        f"Rigidity collision for {name}, l={ell}, m={m}, s={s}: "
                        f"folds {seen_good[wt]} and {idx} share {wt}"
                    )
                    seen_good[wt] = idx

                def assign_unpaired(pos_i):
                    if pos_i == len(unpaired_pos):
                        check_word()
                        return
                    p = unpaired_pos[pos_i]
                    for ch in range(q):
                        w[p] = ch
                        assign_unpaired(pos_i + 1)

                def assign_pairs(pair_i):
                    if pair_i == len(pairs):
                        assign_unpaired(0)
                        return
                    x, y = pairs[pair_i]
                    for cx, cy in R_list:
                        w[x] = cx
                        w[y] = cy
                        assign_pairs(pair_i + 1)

                assign_pairs(0)
    print(f"  PASS ({total_folds} folds checked exhaustively across l=1, 2 with 0 collisions)")


# =============================================================================
# Suite 8: Cut-decoder event cover verification (Lemma 8)
# =============================================================================

def decode_cut(U, V, B, K, R):
    """Exact implementation of the cut decoder from Section 6.3."""
    cand = []
    for a in range(B, min(len(U), B + 2) + 1):
        for c in range(B, min(len(V), B + 2) + 1):
            if a + c <= 2 * B + 2:
                dp = lcs_table(U[:a], V[:c], R)
                if dp[a][c] == B and dp[a - 1][c] == B - 1 and dp[a][c - 1] == B - 1:
                    cand.append((a, c))
    if len(cand) == 1:
        return cand[0], cand
    passing = []
    for a, c in cand:
        if a + 2 * K <= len(U) and c + 2 * K <= len(V):
            if all((U[a + r], V[c + r]) in R for r in range(2 * K)):
                passing.append((a, c))
    if len(passing) == 1:
        return passing[0], cand
    return (B, B), cand


def has_false_run(U, V, true_align, K, R):
    """Check if (U, V) contains a valid run of length K disjoint from true_align."""
    lu, lv = len(U), len(V)
    for a in range(lu - K + 1):
        for c in range(lv - K + 1):
            ok = True
            for r in range(K):
                if (U[a + r], V[c + r]) not in R or (a + r, c + r) in true_align:
                    ok = False
                    break
            if ok:
                return True
    return False


def _de_bruijn(k, n):
    """Return a De Bruijn sequence B(k, n) of length k^n (all n-mers distinct)."""
    a = [0] * (k * n)
    seq = []

    def db(t, p):
        if t > n:
            if n % p == 0:
                seq.extend(a[1:p + 1])
        else:
            a[t] = a[t - p]
            db(t + 1, p)
            for j in range(a[t - p] + 1, k):
                a[t] = j
                db(t + 1, t)

    db(1, 1)
    return seq


def test_suite_8():
    print("[Suite 8] Cut-decoder event cover verification (Lemma 8)...")
    R_wc = rel_from_matrix(WC)  # 0-1, 2-3
    comp = {0: 1, 1: 0, 2: 3, 3: 2}
    db4 = _de_bruijn(4, 4)

    # 1. Four explicit large-block Watson-Crick witnesses at (B, K) = (43, 4),
    #    satisfying 2K - 4 >= K and B >= 10K + 3, exercising each disjoint branch.
    B, K = 43, 4
    assert 2 * K - 4 >= K and B >= 10 * K + 3

    # Witness 1: (e=1, late skip i'=B, bad next piece, local G TRUE) -> exclusively Case 2
    ub = db4[4:4 + 2 * B]
    vb = [comp[x] for x in ub]
    u1 = ub[:B - 1] + [ub[B], ub[B - 1]]
    v1 = vb[:B]
    u2 = [2] + ub[B:2 * B]
    v2 = vb[B:2 * B]
    dp1 = lcs_table(u1, v1, R_wc)
    dp2 = lcs_table(u2, v2, R_wc)
    assert dp1[B + 1][B] == B and dp1[B][B] == B - 1 and dp1[B + 1][B - 1] == B - 1
    assert dp2[B + 1][B] == B and dp2[B][B] == B - 1 and dp2[B + 1][B - 1] == B - 1
    U, V = u1 + u2, v1 + v2
    true_cut = (B + 1, B)
    true_align = (
        {(r, r) for r in range(B - 1)} | {(B, B - 1)}
        | {(B + 1 + r + 1, B + r) for r in range(B)}
    )
    out, cand = decode_cut(U, V, B, K, R_wc)
    assert out != true_cut and (B + 1, B) in cand and (B, B + 1) in cand
    assert not has_false_run(U, V, true_align, K, R_wc)  # local G is TRUE!
    # e1=1, i'=B (B - i' = 0 < 3K), next piece bad (e2=1, skip=1 <= 2K) -> Case 2 holds, Case 1 false

    # Witness 2: (e=2, bad next piece, local G TRUE) -> exclusively Case 1
    ub = db4[17:17 + 2 * B]
    vb = [comp[x] for x in ub]
    u1 = ub[:B - 1] + [ub[B], 1, ub[B - 1]]
    v1 = vb[:B]
    u2 = [0] + ub[B:2 * B]
    v2 = vb[B:2 * B]
    dp1 = lcs_table(u1, v1, R_wc)
    dp2 = lcs_table(u2, v2, R_wc)
    assert dp1[B + 2][B] == B and dp1[B + 1][B] == B - 1 and dp1[B + 2][B - 1] == B - 1
    assert dp2[B + 1][B] == B and dp2[B][B] == B - 1 and dp2[B + 1][B - 1] == B - 1
    U, V = u1 + u2, v1 + v2
    true_cut = (B + 2, B)
    true_align = (
        {(r, r) for r in range(B - 1)} | {(B + 1, B - 1)}
        | {(B + 2 + r + 1, B + r) for r in range(B)}
    )
    out, cand = decode_cut(U, V, B, K, R_wc)
    assert out != true_cut and (B + 2, B) in cand and (B, B + 1) in cand
    assert not has_false_run(U, V, true_align, K, R_wc)  # local G is TRUE!
    # e1=2, next piece bad (e2=1, skip=1 <= 2K) -> Case 1 holds, Case 2 false

    # Witness 3: (e=1, early skip i'=1 so B - i' >= 3K, bad next piece, local G FALSE) -> exclusively G^c
    u1 = [0 if r % 2 == 0 else 2 for r in range(B + 1)]
    v1 = [3 if r % 2 == 0 else 1 for r in range(B)]
    v2 = [3 if (B + r) % 2 == 0 else 1 for r in range(B)]
    u2_good = [2 if (B + r) % 2 == 0 else 0 for r in range(B)]
    u2_bad = [3] + u2_good
    dp1 = lcs_table(u1, v1, R_wc)
    dp2 = lcs_table(u2_bad, v2, R_wc)
    assert dp1[B + 1][B] == B and dp1[B][B] == B - 1 and dp1[B + 1][B - 1] == B - 1
    assert dp2[B + 1][B] == B and dp2[B][B] == B - 1 and dp2[B + 1][B - 1] == B - 1
    U, V = u1 + u2_bad, v1 + v2
    true_cut = (B + 1, B)
    true_align = {(r + 1, r) for r in range(B)} | {(B + 1 + r + 1, B + r) for r in range(B)}
    out, cand = decode_cut(U, V, B, K, R_wc)
    assert out != true_cut and (B + 1, B) in cand and (B, B + 1) in cand
    assert B - 1 >= 3 * K  # Case 2 is FALSE (early skip); Case 1 is FALSE (e1=1)
    assert has_false_run(U, V, true_align, K, R_wc)  # covered exclusively by G^c

    # Witness 4: (e=1, early skip i'=1, good next piece e2=0, local G FALSE) -> exclusively G^c
    U, V = u1 + u2_good, v1 + v2
    true_align = {(r + 1, r) for r in range(B)} | {(B + 1 + r, B + r) for r in range(B)}
    out, cand = decode_cut(U, V, B, K, R_wc)
    assert out != true_cut and (B + 1, B) in cand and (B, B + 1) in cand
    assert has_false_run(U, V, true_align, K, R_wc)  # covered exclusively by G^c

    # 2. Seeded random local two-piece tests at large-block parameters with disjoint error counters
    rng = random.Random(2026)
    disjoint_counts = {"G_false": 0, "G_true_Case1": 0, "G_true_Case2": 0}
    regimes = [
        ("WC", WC, 43, 4, 100),
        ("Wobble", WOB, 43, 4, 100),
        ("UNIV2", UNIV2, 43, 4, 100),
        ("WC", WC, 83, 8, 100),
    ]
    for (name, A_list, B, K, n_trials) in regimes:
        assert 2 * K - 4 >= K and B >= 10 * K + 3
        q = len(A_list)
        R = rel_from_matrix(A_list)
        R_list = sorted(R)

        def sample_piece(e_target, skip_pos=None):
            """Generate a member of C_B with defect count e_target and return (u, v, align, skip_idx)."""
            for _ in range(50):
                if e_target == 0:
                    pairs = [rng.choice(R_list) for _ in range(B)]
                    u = [p[0] for p in pairs]
                    v = [p[1] for p in pairs]
                    return u, v, {(r, r) for r in range(B)}, None
                elif e_target == 1:
                    side = rng.randint(0, 1)
                    i_skip = skip_pos if skip_pos is not None else rng.randint(1, B)
                    pairs = [rng.choice(R_list) for _ in range(B)]
                    u = [p[0] for p in pairs]
                    v = [p[1] for p in pairs]
                    partner = v[i_skip - 1] if side == 0 else u[i_skip - 1]
                    bad_chars = [ch for ch in range(q) if (ch, partner) not in R]
                    if not bad_chars:
                        continue
                    ins = rng.choice(bad_chars)
                    if side == 0:
                        u.insert(i_skip - 1, ins)
                        align = {(r, r) for r in range(i_skip - 1)} | {(r + 1, r) for r in range(i_skip - 1, B)}
                    else:
                        v.insert(i_skip - 1, ins)
                        align = {(r, r) for r in range(i_skip - 1)} | {(r, r + 1) for r in range(i_skip - 1, B)}
                    dp = lcs_table(u, v, R)
                    if dp[len(u)][len(v)] == B and dp[len(u) - 1][len(v)] == B - 1 and dp[len(u)][len(v) - 1] == B - 1:
                        return u, v, align, i_skip
                else:  # e_target == 2
                    mode = rng.randint(0, 2)
                    pairs = [rng.choice(R_list) for _ in range(B)]
                    u = [p[0] for p in pairs]
                    v = [p[1] for p in pairs]
                    if mode == 0:
                        for _ in range(2):
                            pos = rng.randint(0, len(u) - 1)
                            u.insert(pos, rng.randrange(q))
                    elif mode == 1:
                        for _ in range(2):
                            pos = rng.randint(0, len(v) - 1)
                            v.insert(pos, rng.randrange(q))
                    else:
                        u.insert(rng.randint(0, B - 1), rng.randrange(q))
                        v.insert(rng.randint(0, B - 1), rng.randrange(q))
                    dp = lcs_table(u, v, R)
                    if dp[len(u)][len(v)] == B and dp[len(u) - 1][len(v)] == B - 1 and dp[len(u)][len(v) - 1] == B - 1:
                        al = set()
                        i, j = len(u), len(v)
                        while i > 0 and j > 0:
                            if (u[i - 1], v[j - 1]) in R and dp[i][j] == dp[i - 1][j - 1] + 1:
                                al.add((i - 1, j - 1))
                                i -= 1
                                j -= 1
                            elif dp[i - 1][j] >= dp[i][j - 1]:
                                i -= 1
                            else:
                                j -= 1
                        return u, v, al, None
            return None

        for trial in range(n_trials):
            e1 = rng.choice([1, 1, 2])
            next_bad = rng.choice([True, False])
            p1 = sample_piece(e1, skip_pos=(rng.randint(B - 2, B) if (e1 == 1 and trial % 2 == 0) else None))
            if p1 is None:
                continue
            if next_bad:
                e2 = rng.choice([1, 2])
                p2 = sample_piece(e2, skip_pos=(rng.randint(1, 2 * K) if e2 == 1 else None))
            else:
                e2 = rng.choice([0, 1])
                p2 = sample_piece(e2, skip_pos=(rng.randint(2 * K + 1, B) if e2 == 1 else None))
            if p2 is None:
                continue
            u1, v1, al1, sk1 = p1
            u2, v2, al2, sk2 = p2
            U = u1 + u2
            V = v1 + v2
            true_cut = (len(u1), len(v1))
            true_align = al1 | {(a + len(u1), c + len(v1)) for (a, c) in al2}
            out, cand = decode_cut(U, V, B, K, R)
            if out != true_cut:
                is_next_good = (e2 == 0) or (e2 == 1 and sk2 > 2 * K)
                gc = has_false_run(U, V, true_align, K, R)
                case1 = (e1 == 2) and (not is_next_good)
                case2 = (e1 == 1) and (not is_next_good) and (B - sk1 < 3 * K)
                assert gc or case1 or case2, (
                    f"UNCOVERED ERROR for {name}: e1={e1}, sk1={sk1}, e2={e2}, sk2={sk2}, cand={cand}"
                )
                if gc:
                    disjoint_counts["G_false"] += 1
                elif case1:
                    disjoint_counts["G_true_Case1"] += 1
                elif case2:
                    disjoint_counts["G_true_Case2"] += 1
    assert disjoint_counts["G_false"] > 0 and disjoint_counts["G_true_Case2"] > 0
    print(f"  PASS (4 explicit large-block witnesses + random disjoint counts={disjoint_counts})")


if __name__ == "__main__":
    t0 = time.time()
    test_suite_1()
    test_suite_2()
    test_suite_3()
    test_suite_4()
    test_suite_5()
    test_suite_6()
    test_suite_7()
    test_suite_8()
    print(f"\nALL 8 SUITES PASSED in {time.time() - t0:.2f}s.")
