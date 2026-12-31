"""Exact pairing-graph invariants, matrix census, and band-DP checks."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
import math

from ouropen_emit import Emitter


WC = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]
WOB = [[0, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0]]
K2 = [[0, 1], [1, 0]]
U2 = [[1, 1], [1, 0]]
I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
K3 = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
STAR4 = [[0, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0]]
K2ISO4 = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]


def solve_linear_exact(mat, rhs):
    """Exact Gaussian elimination over Q for square matrix mat and vector rhs."""
    n = len(rhs)
    a = [[Fraction(v) for v in row] + [Fraction(rhs[i])]
         for i, row in enumerate(mat)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        assert piv is not None, "Singular matrix"
        a[col], a[piv] = a[piv], a[col]
        scale = a[col][col]
        for j in range(col, n + 1):
            a[col][j] /= scale
        for r in range(n):
            if r != col and a[r][col] != 0:
                fac = a[r][col]
                for j in range(col, n + 1):
                    a[r][j] -= fac * a[col][j]
    return [a[i][n] for i in range(n)]


def matrix_rank_exact(mat):
    """Exact rank over Q of an integer matrix."""
    m = len(mat)
    n = len(mat[0])
    a = [[Fraction(v) for v in row] for row in mat]
    rank = 0
    for col in range(n):
        piv = None
        for r in range(rank, m):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        a[rank], a[piv] = a[piv], a[rank]
        scale = a[rank][col]
        for j in range(col, n):
            a[rank][j] /= scale
        for r in range(m):
            if r != rank and a[r][col] != 0:
                fac = a[r][col]
                for j in range(col, n):
                    a[r][j] -= fac * a[rank][j]
        rank += 1
    return rank


def exact_invariants(adj):
    """Compute exact Class III invariants in Fraction arithmetic."""
    q = len(adj)
    degs = [sum(row) for row in adj]
    d_tot = sum(degs)
    b = Fraction(sum(degs[i] * (q - degs[i]) for i in range(q)), 2 * d_tot)
    g2 = Fraction(sum(degs[i] * (q - degs[i]) ** 2 for i in range(q)), d_tot)
    r2 = Fraction(
        sum((q - degs[v]) * sum(degs[u] for u in range(q) if adj[u][v] == 0)
            for v in range(q)),
        d_tot,
    )
    n_vec = [Fraction(1 - adj[i][j]) for i in range(q) for j in range(q)]
    size = q * q
    op = [[Fraction(0)] * size for _ in range(size)]
    for i in range(q):
        for j in range(q):
            row_idx = i * q + j
            op[row_idx][row_idx] = Fraction(1)
            for k in range(q):
                if adj[i][k]:
                    for l_idx in range(q):
                        if adj[j][l_idx]:
                            op[row_idx][k * q + l_idx] -= Fraction(1, d_tot)
    sol = solve_linear_exact(op, n_vec)
    s_val = sum(n_vec[idx] * sol[idx] for idx in range(size))
    kappa = 2 * g2 + 2 * r2 - 8 * b * b - s_val
    c_stem = kappa / (16 * b * b)
    ratio = Fraction(q, 4 * b)
    c4 = c_stem + 2 * ratio * ratio
    c3 = c_stem - Fraction(9, 2) * ratio * ratio * ratio
    # Also compute Tr(A^4)
    a2 = [[sum(adj[i][k] * adj[k][j] for k in range(q)) for j in range(q)]
          for i in range(q)]
    tr_a4 = sum(a2[i][k] * a2[k][i] for i in range(q) for k in range(q))
    n02 = 2 * d_tot * d_tot - tr_a4
    return {
        "q": q,
        "D": d_tot,
        "b": b,
        "g2": g2,
        "r2": r2,
        "S": s_val,
        "kappa": kappa,
        "c_stem": c_stem,
        "c4": c4,
        "c3": c3,
        "tr_a4": tr_a4,
        "n02": n02,
        "fug2": 4 * b + 2 * q,
    }


def band_dp_tb(adj, b_max):
    """Exact band-DP for two-sided e=2 members T_B of C_B (B = 1..b_max)."""
    q = len(adj)
    rel = {(i, j) for i in range(q) for j in range(q) if adj[i][j]}
    dp = {(0, 0, 0, -1, -1): 1}
    tb_list = []
    for step in range(1, b_max + 2):
        ndp = defaultdict(int)
        for (ed, eu1, el1, ul, vl), cnt in dp.items():
            for un in range(q):
                for vn in range(q):
                    if step == 1:
                        n_el1 = 1
                        n_eu1 = 1
                    else:
                        n_el1 = 1 if (ed == 0 or (el1 == 1 and (un, vl) in rel)) else 0
                        n_eu1 = 1 if (ed == 0 or (eu1 == 1 and (ul, vn) in rel)) else 0
                    if ed == 0 and (un, vn) in rel:
                        n_ed = 0
                    elif (ed == 2 and (un, vn) in rel) or n_el1 == 1 or n_eu1 == 1:
                        n_ed = 2
                    else:
                        continue
                    ndp[(n_ed, n_eu1, n_el1, un, vn)] += cnt
        dp = ndp
        if step >= 2:
            tb = sum(cnt for (ed, eu1, el1, _, _), cnt in dp.items()
                     if ed == 2 and eu1 == 0 and el1 == 0)
            tb_list.append(tb)
    return tb_list


def matrix_census():
    """Classify all nonempty symmetric 0-1 matrices on q = 2, 3, 4."""
    c1 = c2 = c3 = 0
    brute_checked = 0
    for q in (2, 3, 4):
        edges = [(i, j) for i in range(q) for j in range(i, q)]
        for mask in range(1, 1 << len(edges)):
            adj = [[0] * q for _ in range(q)]
            for idx, (i, j) in enumerate(edges):
                if (mask >> idx) & 1:
                    adj[i][j] = adj[j][i] = 1
            d_tot = sum(sum(r) for r in adj)
            rk = matrix_rank_exact(adj)
            a2 = [[sum(adj[i][k] * adj[k][j] for k in range(q))
                   for j in range(q)] for i in range(q)]
            tr_a4 = sum(a2[i][k] * a2[k][i] for i in range(q) for k in range(q))
            if q <= 3:
                rel = {(i, j) for i in range(q) for j in range(q) if adj[i][j]}
                n02 = sum(
                    1 for w in product(range(q), repeat=4)
                    if ((w[0], w[1]) in rel and (w[2], w[3]) in rel)
                    or ((w[0], w[3]) in rel and (w[1], w[2]) in rel)
                )
                assert n02 == 2 * d_tot * d_tot - tr_a4
                brute_checked += 1
            if d_tot == q * q:
                assert rk == 1 and tr_a4 == d_tot * d_tot
                c1 += 1
            elif rk == 1:
                assert tr_a4 == d_tot * d_tot
                c2 += 1
            else:
                assert rk >= 2 and tr_a4 < d_tot * d_tot
                c3 += 1
    return c1, c2, c3, brute_checked


def emit_frac(e, key, frac, note, auxiliary=False):
    if frac.denominator == 1:
        e.emit(key, int(frac.numerator), note=note, auxiliary=auxiliary)
    else:
        n, d = int(frac.numerator), int(frac.denominator)
        e.emit(key, f"{n}/{d}", tex=f"{n}/{d}", ratio=(n, d), ratio_sep="/",
               note=note, auxiliary=auxiliary)


def main():
    e = Emitter()
    showcase = [
        ("wc", WC),
        ("wob", WOB),
        ("k2", K2),
        ("u2", U2),
        ("i3", I3),
        ("k3", K3),
        ("star4", STAR4),
        ("k2iso4", K2ISO4),
    ]
    invs = {}
    for name, adj in showcase:
        inv = exact_invariants(adj)
        invs[name] = inv
        # The paper prints the values of the two DNA models only.
        aux = name not in ("wc", "wob")
        e.emit(f"{name}_d", inv["D"], note=f"Ordered pair count D for {name}",
               auxiliary=aux)
        emit_frac(e, f"{name}_b", inv["b"],
                  f"Bulge parameter b for {name}", aux)
        emit_frac(e, f"{name}_s", inv["S"],
                  f"Resolvent S(A) for {name}", aux)
        emit_frac(e, f"{name}_kappa", inv["kappa"],
                  f"Defect slope kappa(A) for {name}", aux)
        emit_frac(e, f"{name}_cstem", inv["c_stem"],
                  f"Stem constant c_stem for {name}", aux)
        emit_frac(e, f"{name}_c4", inv["c4"],
                  f"Loop-4 constant c_4 for {name}", aux)
        emit_frac(e, f"{name}_c3", inv["c3"],
                  f"Loop-3 constant c_3 for {name}", aux)
        e.emit(f"{name}_n02", inv["n02"], note=f"Four-letter count N_0(2,0) for {name}",
               auxiliary=aux)

    # Verify exact DNA values and zero-loop jump bounds
    e.check("wc_cstem_exact", invs["wc"]["c_stem"] == Fraction(1, 18))
    e.check("wob_cstem_exact", invs["wob"]["c_stem"] == Fraction(-920, 6517))
    e.emit("wc_jump_lb", round(0.5 * math.log(invs["wc"]["n02"]), 4),
           fmt=".4f", note="Zero-loop lower bound (1/2) log 28 for WC", auxiliary=True)
    e.emit("wc_logd", round(math.log(invs["wc"]["D"]), 4),
           fmt=".4f", note="log 4 baseline for WC", auxiliary=True)
    e.emit("wob_jump_lb", round(0.5 * math.log(invs["wob"]["n02"]), 4),
           fmt=".4f", note="Zero-loop lower bound (1/2) log 58 for wobble", auxiliary=True)
    e.emit("wob_logd", round(math.log(invs["wob"]["D"]), 4),
           fmt=".4f", note="log 6 baseline for wobble", auxiliary=True)

    # Matrix trichotomy census on q = 2, 3, 4
    c1, c2, c3, brute_checked = matrix_census()
    tot = c1 + c2 + c3
    e.emit("census_total", tot, note="Total nonempty symmetric 0-1 matrices on q=2,3,4")
    e.emit("census_c1", c1,
           note="Class I complete matrices on q=2,3,4", auxiliary=True)
    e.emit("census_c2", c2,
           note="Class II proper rank-1 clique matrices on q=2,3,4", auxiliary=True)
    e.emit("census_c3", c3,
           note="Class III rank>=2 matrices on q=2,3,4", auxiliary=True)
    e.emit("census_brute", brute_checked,
           note="Matrices on q=2,3 verified by brute-force word count", auxiliary=True)
    e.check("census_sum", tot == 1093 and brute_checked == 70)

    # Exact band-DP check of slope convergence to kappa(A) at B = 40
    for name, adj in [("wc", WC), ("wob", WOB), ("u2", U2)]:
        inv = invs[name]
        d_tot, b_val, g2, kappa = inv["D"], inv["b"], inv["g2"], inv["kappa"]
        tb_list = band_dp_tb(adj, 40)
        rem = []
        for b_len in (39, 40):
            y2_one = 2 * (d_tot ** b_len) * (
                b_len * (b_len - 1) // 2 * 4 * b_val * b_val + b_len * g2
            )
            y2 = y2_one + tb_list[b_len - 1]
            rem.append(Fraction(y2, d_tot ** b_len) - 8 * b_val * b_val * b_len * b_len)
        slope = rem[1] - rem[0]
        err = abs(float(slope - kappa))
        e.check(f"dp_slope_{name}", err < 1e-2)
        if name == "wc":
            e.check("dp_slope_wc_tight", err < 1e-12)
        if name == "wob":
            e.check("dp_slope_wob_tight", err < 1e-10)
    e.save()


if __name__ == "__main__":
    main()
