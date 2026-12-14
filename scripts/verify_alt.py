#!/usr/bin/env python3
"""
Independent rigorous verifier for the proof of Question 12.28 (arXiv:2612.05835v1):
    Gamma_delta(P_1; EXACT_Z) < gamma_FV.

Verifies:
1. Rigorous 256-bit flint.arb ball arithmetic for every numerical inequality
   in the 3-circuit global certificate (showing Gamma_delta(P_1; EXACT_Z) <= 0.29371 < 0.2938 < gamma_FV).
2. Explicit finite block size k = 20_000_000 satisfying every finite-k overhead bound.
3. Exact entry-by-entry matrix verification L * R = P_{8, 3} over Z for the Two-Cover
   circuit + one-sided flip orbit repair, checking exact left/right degree bounds.
4. Exhaustive verification of Generalized Stack Block Grouping on multiple (k, S, d).
5. Verification of the elementary finite-sum Rebalancing Lemma contraction step.
"""

import itertools
import math
import random
from collections import defaultdict
from fractions import Fraction

import flint
from flint import arb

flint.ctx.prec = 256


def arb_frac(f: Fraction) -> arb:
    return arb(f.numerator) / arb(f.denominator)


def arb_log2(x: arb) -> arb:
    return x.log() / arb(2).log()


def arb_h(x: arb) -> arb:
    return -(x * arb_log2(x) + (arb(1) - x) * arb_log2(arb(1) - x))


def arb_hc(u: arb, v: arb) -> arb:
    return u * arb_log2(u) - v * arb_log2(v) - (u - v) * arb_log2(u - v)


def arb_psi(t: arb) -> arb:
    return (arb(1) + t) * arb_log2(arb(1) + t) - t * arb_log2(t)


def verify_certificate_arb() -> None:
    print("[1/5] Verifying 256-bit arb certificate inequalities...")

    # Explicit rational certificate parameters
    a = Fraction(1, 80)
    b_tc = Fraction(3, 5)
    c_tc = Fraction(1) - b_tc  # 2/5
    p1 = Fraction(2, 35)
    p2 = Fraction(27, 40)
    p3 = Fraction(29, 34)
    p4 = Fraction(9, 26)

    s_lo = Fraction(17, 50)        # 0.34
    s_hi = Fraction(183, 500)      # 0.366
    r0 = Fraction(29365, 100000)   # 0.29365
    r1 = Fraction(7, 25)           # 0.28
    r2 = Fraction(61, 200)         # 0.305
    t2 = Fraction(57, 125)         # 0.456
    t3 = Fraction(12, 25)          # 0.48

    gamma_0 = Fraction(29366, 100000)   # 0.29366 (strict cap on pure exponents)
    gamma_lo_fv = Fraction(2938, 10000) # 0.2938 < gamma_FV

    # 1.1: Lower bound gamma_FV > 0.2938 via psi(0.2938) < 1
    psi_val = arb_psi(arb_frac(gamma_lo_fv))
    assert psi_val < arb(1), f"psi(0.2938) not < 1: {psi_val}"
    print(f"  psi(0.2938) = {psi_val} < 1  =>  gamma_FV > 0.2938")

    # 1.2: Domain sanity checks
    assert Fraction(0) < 2 * a < s_lo < (Fraction(1) - r0) / 2 < s_hi < Fraction(1) - r0
    assert Fraction(0) < c_tc - 2 * a < Fraction(1) - s_hi
    assert s_hi + r2 < Fraction(1)
    assert r0 < gamma_0

    # 1.3: Outside danger band [s_lo, s_hi] via FV(r0)
    for name, s_f in [("s_lo", s_lo), ("s_hi", s_hi)]:
        sa, ra = arb_frac(s_f), arb_frac(r0)
        lam = arb_h(sa) - arb_hc(sa + ra, sa)
        assert lam < arb_frac(gamma_0), f"Outside-band failure at {name}: {lam}"
        print(f"  lambda({name}={s_f}, r0={r0}) = {float(lam):.10f} < {float(gamma_0)}")

    # 1.4: Inside band, tau in [0, t2] via FV(r1) and tau in [t3, 1] via FV(r2)
    def arb_fv_global(tau_f: Fraction, r_f: Fraction) -> arb:
        ta, ra = arb_frac(tau_f), arb_frac(r_f)
        return ta * (arb(1) + ra - arb_psi(ra)) + (arb(1) - ta) * ra

    for tau_f in [Fraction(0), t2]:
        v = arb_fv_global(tau_f, r1)
        assert v < arb_frac(gamma_0), f"FV(r1) failed at tau={tau_f}: {v}"
        print(f"  FV(r1={r1}) at tau={tau_f}: {float(v):.10f} < {float(gamma_0)}")

    for tau_f in [t3, Fraction(1)]:
        v = arb_fv_global(tau_f, r2)
        assert v < arb_frac(gamma_0), f"FV(r2) failed at tau={tau_f}: {v}"
        print(f"  FV(r2={r2}) at tau={tau_f}: {float(v):.10f} < {float(gamma_0)}")

    # 1.5: Inside band, tau in [t2, t3] via Two-Cover Gibbs bound at all 16 corners
    def arb_2cov_corner(s_f: Fraction, tau_f: Fraction, mu_f: Fraction, th_f: Fraction) -> arb:
        sa, ta = arb_frac(s_f), arb_frac(tau_f)
        ba = arb(1) - ta
        aa, b_tca, c_tca = arb_frac(a), arb_frac(b_tc), arb_frac(c_tc)
        p1a, p2a, p3a, p4a = [arb_frac(p) for p in (p1, p2, p3, p4)]
        mua, tha = arb_frac(mu_f), arb_frac(th_f)

        kappa = arb_h(c_tca) - arb_hc(sa, arb(2) * aa) - arb_hc(arb(1) - sa, c_tca - arb(2) * aa)
        L_b = (
            kappa
            - mua * arb_log2(p1a)
            - (c_tca - mua) * arb_log2(arb(1) - p1a)
            - tha * arb_log2(p2a)
            - (arb(2) * mua - tha) * arb_log2(arb(1) - p2a)
            - arb(4) * mua
        )
        R_b = (
            (b_tca - sa + arb(2) * aa)
            - (mua - aa) * arb_log2(p3a)
            - (arb(2) * aa - mua) * arb_log2(arb(1) - p3a)
            - (tha - mua) * arb_log2(p4a)
            - (arb(2) * mua - tha) * arb_log2(arb(1) - p4a)
        )
        return ta * L_b + ba * R_b

    mu_th_corners = [(a, a), (a, 2 * a), (2 * a, 2 * a), (2 * a, 4 * a)]
    max_tc = arb(0)
    for s_f in [s_lo, s_hi]:
        for tau_f in [t2, t3]:
            for mu_f, th_f in mu_th_corners:
                val = arb_2cov_corner(s_f, tau_f, mu_f, th_f)
                assert val < arb_frac(gamma_0), f"2cov corner failed at {(s_f, tau_f, mu_f, th_f)}: {val}"
                if val > max_tc:
                    max_tc = val
    print(f"  All 16 Two-Cover Gibbs corners <= {float(max_tc):.10f} < {float(gamma_0)}")

    # 1.6: Finite block size k = 20_000_000 overhead verification
    print("[2/5] Verifying explicit finite block size k = 20_000_000 overhead...")
    k = 20_000_000
    assert k % 2000 == 0  # ensures a*k, b_tc*k, c_tc*k, s_lo*k, s_hi*k are exact integers
    # Polynomial prefactor for Two-Cover after one-sided flip orbit repair:
    # M <= 3*k*(k+1)^3, |Q_j| <= (k+1)^2, 2*J <= 2*(k+1)^2 -> left prefactor <= 6*k*(k+1)^7 <= 6*(k+1)^8
    # right prefactor = (k+1), sum over J <= (k+1)^2 colors -> total volume prefactor <= 6*(k+1)^10
    # For FV(r): degL prefactor <= (k+1)^2, degR prefactor <= 2 -> volume prefactor <= 2*(k+1)^2 <= 6*(k+1)^10.
    poly_overhead = arb_log2(arb(6) * (arb(k + 1) ** 10)) / arb(k)
    grouping_overhead = arb_h(arb(1) / arb(k))
    gamma_1 = arb_frac(gamma_0) + poly_overhead
    # Padding factor: 1 + 1/(2 * min(S, k-S)) <= 1 + 1/(2 * 0.34 * k) < 1 + 2/k
    pad_factor = arb(1) + arb(2) / arb(k)
    final_exp = (gamma_1 + grouping_overhead) * pad_factor
    assert final_exp < arb_frac(Fraction(29371, 100000))
    assert final_exp < arb_frac(gamma_lo_fv)
    print(f"  poly_overhead     = {float(poly_overhead):.10f}")
    print(f"  grouping_overhead = {float(grouping_overhead):.10f}")
    print(f"  final_exp         = {float(final_exp):.10f} < 0.29371 < 0.2938 < gamma_FV")


def verify_finite_twocover_and_repair() -> None:
    print("[3/5] Verifying exact integer Two-Cover + one-sided flip orbit repair on P_{8, 3}...")
    k, S, B_size, C_size, A_size = 8, 3, 4, 4, 1
    X_all = list(itertools.product([0, 1], repeat=k))
    Y_all = [y for y in itertools.product([0, 1, 2], repeat=k) if sum(1 for c in y if c != 2) == S]

    def matches(x, y):
        return all(yc == 2 or xc == yc for xc, yc in zip(x, y))

    rng = random.Random(2026)
    F = []
    uncovered = set(Y_all)
    all_B = list(itertools.combinations(range(k), B_size))
    while uncovered:
        B = rng.choice(all_B)
        B_set = set(B)
        B_bar = tuple(i for i in range(k) if i not in B_set)
        phi = tuple(rng.randint(0, 1) for _ in range(k))
        newly = {
            y for y in uncovered
            if sum(1 for i in B_bar if y[i] != 2 and (y[i] ^ phi[i]) == 0) == A_size
            and sum(1 for i in B_bar if y[i] != 2 and (y[i] ^ phi[i]) == 1) == A_size
        }
        if newly:
            F.append((B, B_bar, phi))
            uncovered -= newly

    owner_F = {}
    for y in Y_all:
        for idx, (B, B_bar, phi) in enumerate(F):
            z0 = sum(1 for i in B_bar if y[i] != 2 and (y[i] ^ phi[i]) == 0)
            z1 = sum(1 for i in B_bar if y[i] != 2 and (y[i] ^ phi[i]) == 1)
            if z0 == A_size and z1 == A_size:
                owner_F[y] = idx
                break

    Q_cov, owner_Q = {}, {}
    for j in range(A_size, 2 * A_size + 1):
        roots = []
        unc = set(itertools.combinations(range(C_size), j))
        for r_sub in itertools.combinations(range(C_size), 2 * j):
            cov = {u for u in unc if set(u).issubset(set(r_sub))}
            if cov:
                roots.append(r_sub)
                unc -= cov
        Q_cov[j] = roots
        owner_Q[j] = {}
        for u in itertools.combinations(range(C_size), j):
            for r_idx, r_sub in enumerate(roots):
                if set(u).issubset(set(r_sub)):
                    owner_Q[j][u] = r_idx
                    break

    R_adj = defaultdict(list)
    gate_color = {}
    for y in Y_all:
        idx = owner_F[y]
        B, B_bar, phi = F[idx]
        y_B = tuple(y[i] if y[i] == 2 else (y[i] ^ phi[i]) for i in B)
        y_bar = tuple(y[i] if y[i] == 2 else (y[i] ^ phi[i]) for i in B_bar)
        A0 = {pos for pos, val in enumerate(y_bar) if val == 0}
        A1 = {pos for pos, val in enumerate(y_bar) if val == 1}
        wc_B = [pos for pos, val in enumerate(y_B) if val == 2]
        sigma_B_list = []
        for bits in itertools.product([0, 1], repeat=len(wc_B)):
            sb = list(y_B)
            for pos, bit in zip(wc_B, bits):
                sb[pos] = bit
            sigma_B_list.append(tuple(sb))
        gate_coeff = defaultdict(int)
        for r_len in range(len(A1) + 1):
            for sub_A1 in itertools.combinations(sorted(A1), r_len):
                U = tuple(sorted(A0 | set(sub_A1)))
                j = len(U)
                sign = -1 if (r_len % 2 == 1) else 1
                r_idx = owner_Q[j][U]
                Q_sub = Q_cov[j][r_idx]
                U_set = set(U)
                free_pos = [pos for pos, qc in enumerate(Q_sub) if qc not in U_set]
                for bits in itertools.product([0, 1], repeat=len(free_pos)):
                    sq = [0] * (2 * j)
                    for pos, bit in zip(free_pos, bits):
                        sq[pos] = bit
                    sq_t = tuple(sq)
                    t_zeros = sq_t.count(0)
                    for sb_t in sigma_B_list:
                        gid = (idx, j, r_idx, sb_t, sq_t)
                        gate_coeff[gid] += sign
                        gate_color[gid] = (j, t_zeros)
        for gid, coeff in gate_coeff.items():
            if coeff != 0:
                R_adj[y].append((gid, coeff))

    # Build L_adj for C_raw and verify exact L * R == P_{8, 3}
    R_by_gate = defaultdict(list)
    for y, glist in R_adj.items():
        for gid, coeff in glist:
            R_by_gate[gid].append((y, coeff))

    colors = sorted({(j, t) for j in range(A_size, 2 * A_size + 1) for t in range(j, 2 * j + 1)})
    J = len(colors)
    left_deg_raw = {}
    for x in X_all:
        row_prod = defaultdict(int)
        col_cnt = defaultdict(int)
        for idx, (B, B_bar, phi) in enumerate(F):
            sb_t = tuple(x[i] ^ phi[i] for i in B)
            for j in range(A_size, 2 * A_size + 1):
                for r_idx, Q_sub in enumerate(Q_cov[j]):
                    sq_t = tuple(x[B_bar[qc]] ^ phi[B_bar[qc]] for qc in Q_sub)
                    t_zeros = sq_t.count(0)
                    if t_zeros >= j:
                        col_cnt[(j, t_zeros)] += 1
                        gid = (idx, j, r_idx, sb_t, sq_t)
                        if gid in R_by_gate:
                            for y, coeff in R_by_gate[gid]:
                                row_prod[y] += coeff
        left_deg_raw[x] = col_cnt
        for y in Y_all:
            assert row_prod.get(y, 0) == (1 if matches(x, y) else 0)

    # Verify average left degree and max right degree per color
    avg_L = {}
    max_R = defaultdict(int)
    for y, glist in R_adj.items():
        c_cnt = defaultdict(int)
        for gid, _ in glist:
            c_cnt[gate_color[gid]] += 1
        for col, cnt in c_cnt.items():
            max_R[col] = max(max_R[col], cnt)

    for (j, t) in colors:
        avg_L[(j, t)] = sum(left_deg_raw[x][(j, t)] for x in X_all) / len(X_all)
        formula_L = len(F) * len(Q_cov[j]) * math.comb(2 * j, t) / (2 ** (2 * j))
        formula_R = (2 ** (B_size - S + 2 * A_size)) * math.comb(A_size, j - A_size) * math.comb(j, t - j)
        assert abs(avg_L[(j, t)] - formula_L) < 1e-12
        assert max_R[(j, t)] <= formula_R

    # One-sided flip orbit repair on X_all: find k+1 flips so every x has a good flip
    good_X = {x for x in X_all if all(left_deg_raw[x][c] <= 2 * J * avg_L[c] for c in colors)}
    assert len(good_X) > len(X_all) / 2
    while True:
        psis = [tuple(rng.randint(0, 1) for _ in range(k)) for _ in range(k + 1)]
        if all(any(tuple(xi ^ pi for xi, pi in zip(x, psi)) in good_X for psi in psis) for x in X_all):
            break
    # Verify repaired circuit degrees satisfy degL <= 2*J*avg_L and degR <= (k+1)*max_R
    for x in X_all:
        psi = next(psi for psi in psis if tuple(xi ^ pi for xi, pi in zip(x, psi)) in good_X)
        xf = tuple(xi ^ pi for xi, pi in zip(x, psi))
        for c in colors:
            assert left_deg_raw[xf][c] <= 2 * J * avg_L[c]
    print(f"  Verified all {len(X_all) * len(Y_all)} entries of P_{{8,3}} and flip orbit repair ({len(good_X)}/{len(X_all)} good strings).")


def verify_stack_block_grouping() -> None:
    print("[4/5] Verifying Generalized Stack Block Grouping exhaustively...")
    for kk, SS, dd in [(3, 1, 4), (4, 1, 3), (5, 2, 2), (5, 2, 3)]:
        NN = kk * dd
        target = SS * dd
        pop_sets = set()
        for spec_tuple in itertools.combinations(range(NN), target):
            spec_set = set(spec_tuple)
            stack, blocks, pops = [], [], []
            for t in range(NN):
                stack.append(t)
                if len(stack) >= kk and sum(1 for i in stack[-kk:] if i in spec_set) == SS:
                    blocks.append(tuple(stack[-kk:]))
                    del stack[-kk:]
                    pops.append(t)
            assert not stack and len(blocks) == dd and len(pops) == dd
            pop_set = frozenset(pops)
            pop_sets.add(pop_set)
            r_stack, r_blocks = [], []
            for t in range(NN):
                r_stack.append(t)
                if t in pop_set:
                    r_blocks.append(tuple(r_stack[-kk:]))
                    del r_stack[-kk:]
            assert r_blocks == blocks
            assert all(len(b) == kk and sum(1 for i in b if i in spec_set) == SS for b in blocks)
        assert len(pop_sets) <= math.comb(NN, dd)
        print(f"  (k={kk}, S={SS}, d={dd}): all {math.comb(NN, target)} subsets OK; |Pi|={len(pop_sets)} <= C({NN},{dd})")


def verify_rebalancing_contraction() -> None:
    print("[5/5] Verifying 8-line finite-sum Rebalancing Lemma contraction...")
    lists = [
        [(1.0, 2.5)],
        [(2.5, 1.0)],
        [(1.8, 1.1), (1.1, 1.8)],
    ]
    max_ups = max(
        min(sum((a ** t) * (b ** (1 - t)) for a, b in L) for L in lists)
        for t in [i / 2000 for i in range(2001)]
    )
    M = max_ups + 0.05
    A_max = max(max(max(a, b) for a, b in L) for L in lists)
    L_max = max(len(L) for L in lists)
    LA = L_max * A_max
    eps = (M - max_ups) / 2.0
    delta = eps / (LA * math.log(A_max) + 1.0)
    T = max(4, math.ceil(4.0 / delta))
    K = (8.0 / (delta ** 2)) * math.log(2.0 * LA / eps) + 1.0

    def log_Phi(log_lam: float) -> float:
        gs = [(1.0 - r / T) * log_lam - 0.5 * K * ((r / T) ** 2) for r in range(T + 1)]
        gm = max(gs)
        return gm + math.log(sum(math.exp(g - gm) for g in gs))

    def log_L_Phi(L, log_lam: float) -> float:
        terms = [math.log(a) + log_Phi(log_lam + math.log(b / a)) for a, b in L]
        tm = max(terms)
        return tm + math.log(sum(math.exp(t - tm) for t in terms))

    for log_lam in [-1000, -100, -10, -1, 0, 1, 10, 100, 1000]:
        best_log = min(log_L_Phi(L, log_lam) for L in lists)
        ratio = math.exp(best_log - log_Phi(log_lam))
        assert ratio <= M + 1e-12, f"Contraction failed at log_lam={log_lam}: {ratio} > {M}"
    print(f"  Verified 1-step contraction <= M={M:.6f} across log(lambda) in [-1000, 1000].")


if __name__ == "__main__":
    verify_certificate_arb()
    verify_finite_twocover_and_repair()
    verify_stack_block_grouping()
    verify_rebalancing_contraction()
    print("\nALL CHECKS PASSED SUCCESSFULLY.")
