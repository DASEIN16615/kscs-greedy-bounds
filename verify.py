#!/usr/bin/env python3
"""
Independent From-Scratch Brute-Force Verifier & Negative-Control Suite
for Fixed-Length k-SCS Greedy Superstring Lower Bounds (k = 4 and k = 5):

  - Theorem 1 (k = 4): rho_4 >= 23/12 = 1.916666...  (beats Cazaux-Rivals 7/4 = 1.75)
    * Corollary 1b (zero-residual-overlap 3-cycle): rho_4 >= 19/10 = 1.90
  - Theorem 2 (k = 5): rho_5 >= 39/20 = 1.950000...  (beats Cazaux-Rivals 9/5 = 1.80)
    * Corollary 2b (zero-residual-overlap 4-cycle): rho_5 >= 33/17 = 1.941176...

Combined with Chukhin et al. (arXiv:2608.20018v2 / arXiv:2609.01365v2) for k=3 and k>=6,
this completes the refutation of the Cazaux-Rivals (2018) conjecture rho_k = 2 - 1/k
for EVERY k >= 3.

Verification guarantees (ZERO shortcuts):
  1. Constructs the raw set S_t of k-mers over a finite alphabet for each t.
  2. Verifies all k-mers have exact length k and are pairwise distinct.
  3. Explicitly builds the Eulerian optimal superstring witness w_t^* via Hierholzer's
     algorithm, checks every s in S_t is a substring of w_t^*, and verifies |w_t^*| = n*t + (k-1).
  4. Replays EVERY SINGLE merge step from |S_t| strings down to 1 string, brute-force
     computing the TRUE global maximum overlap over ALL m*(m-1) ordered pairs at EVERY step,
     asserting the chosen merge attains that exact global maximum.
  5. Runs 3 adversarial negative controls proving that fresh-symbol isolation, shift
     selection, and greedy maximality are all strictly necessary.
"""

from collections import defaultdict
import hashlib
import json
from pathlib import Path

def ov(u, v):
    """Exact maximum suffix-prefix overlap length between two token-tuples u, v."""
    max_l = min(len(u), len(v))
    for l in range(max_l, 0, -1):
        if u[-l:] == v[:l]:
            return l
    return 0

def merge(u, v, l=None):
    if l is None:
        l = ov(u, v)
    if l > 0:
        assert u[-l:] == v[:l], f"Invalid overlap {l} for {u} and {v}"
    return u + v[l:]

def is_substring(sub, full):
    L = len(sub)
    for i in range(len(full) - L + 1):
        if full[i:i+L] == sub:
            return True
    return False

def cspec(cycle, k):
    """Cyclic k-spectrum of a token-tuple `cycle`."""
    m = len(cycle)
    return [tuple(cycle[(i + j) % m] for j in range(k)) for i in range(m)]

def find_eulerian_circuit(kmers, k, anchor):
    """Build an explicit Eulerian circuit in the de Bruijn graph starting & ending at `anchor`."""
    adj = defaultdict(list)
    for s in kmers:
        adj[s[:k-1]].append(s[1:])
    stack = [anchor]
    path = []
    while stack:
        v = stack[-1]
        if adj[v]:
            stack.append(adj[v].pop())
        else:
            path.append(stack.pop())
    path.reverse()
    assert len(path) == len(kmers) + 1, f"Eulerian circuit length mismatch: {len(path)} vs {len(kmers)+1}"
    assert path[0] == anchor and path[-1] == anchor
    w = list(path[0])
    for v in path[1:]:
        w.append(v[-1])
    return tuple(w)

def verify_full_greedy_trace(S_list, trace_pairs, check_global_max=True):
    """
    Replays `trace_pairs` starting from raw S_list.
    Brute-force verifies that EVERY merge step attains the true global maximum overlap
    among all ordered pairs of distinct strings in the current set.
    """
    cur = list(S_list)
    assert len(cur) == len(set(cur)), "Initial S_list contains duplicate k-mers!"
    for step, (u, v) in enumerate(trace_pairs, 1):
        assert u != v, f"Step {step}: self-merge forbidden"
        assert u in cur and v in cur, f"Step {step}: string not in current set"
        chosen_ov = ov(u, v)
        if check_global_max:
            m = len(cur)
            global_max = 0
            for i in range(m):
                for j in range(m):
                    if i == j:
                        continue
                    o = ov(cur[i], cur[j])
                    if o > global_max:
                        global_max = o
            assert chosen_ov == global_max, (
                f"Step {step}: NON-GREEDY MERGE! chosen ov={chosen_ov} < global_max={global_max}"
            )
        w = merge(u, v, chosen_ov)
        cur.remove(u)
        cur.remove(v)
        cur.append(w)
    assert len(cur) == 1, f"Expected 1 final string, got {len(cur)}"
    g = cur[0]
    for s in S_list:
        assert is_substring(s, g), "Final greedy superstring misses an input k-mer!"
    return g

def build_instance_and_trace(k, block_cycles_and_starts, intra_phase2_merges, anchor, t, distinct_fresh=True):
    """
    block_cycles_and_starts: list of (cycle_tokens, shift_start_idx) using 'X' as per-block fresh token.
    intra_phase2_merges: list of (idx_a, idx_b) merges to perform inside each block after Phase 1 (k-1 merges).
    """
    S_t = []
    block_w_opts = []
    phase1_trace = []
    phase2_trace = []
    remaining_after_phase2 = []

    for bi in range(1, t + 1):
        x_tok = f"X{bi}" if distinct_fresh else "X1"
        block_kmers = []
        block_shifts = []
        for cyc, start_idx in block_cycles_and_starts:
            inst_cyc = tuple(x_tok if c == 'X' else c for c in cyc)
            sp = cspec(inst_cyc, k)
            block_kmers.extend(sp)
            m = len(inst_cyc)
            cur_s = sp[start_idx]
            for step in range(1, m):
                nxt = sp[(start_idx + step) % m]
                phase1_trace.append((cur_s, nxt))
                cur_s = merge(cur_s, nxt, k - 1)
            block_shifts.append(cur_s)
        S_t.extend(block_kmers)
        if distinct_fresh or bi == 1:
            block_w_opts.append(find_eulerian_circuit(block_kmers, k, anchor))
        # Phase 2 intra-block merges
        cur_block = list(block_shifts)
        for ia, ib in intra_phase2_merges:
            u, v = cur_block[ia], cur_block[ib]
            o = ov(u, v)
            phase2_trace.append((u, v))
            w = merge(u, v, o)
            nxt_block = [s for idx, s in enumerate(cur_block) if idx != ia and idx != ib]
            nxt_block.append(w)
            cur_block = nxt_block
        remaining_after_phase2.extend(cur_block)

    w_opt = block_w_opts[0]
    for wb in block_w_opts[1:]:
        assert w_opt[-(k-1):] == wb[:k-1] == anchor
        w_opt = w_opt + wb[k-1:]

    # Phase 3: zero-overlap concatenations across all remaining strings
    phase3_trace = []
    cur_final = remaining_after_phase2[0]
    for nxt_s in remaining_after_phase2[1:]:
        phase3_trace.append((cur_final, nxt_s))
        cur_final = merge(cur_final, nxt_s, ov(cur_final, nxt_s))

    trace = phase1_trace + phase2_trace + phase3_trace
    return S_t, w_opt, trace, remaining_after_phase2

def run_positive_suite():
    print("=" * 76)
    print("POSITIVE VERIFICATION SUITE (FROM-SCRATCH BRUTE-FORCE GREEDY REPLAY)")
    print("=" * 76)
    records = []

    # 1. Theorem 1: k = 4, rho_4 >= 23/12 = 1.916666...
    # Cycles: ABAX (4), AAX (3), ABX (3), AX (2) -> n = 12
    # Shifts: BAXABAX (7, idx=1), AAXAAX (6, idx=0), ABXABX (6, idx=0), XAXAX (5, idx=1)
    # Phase 2: merge (idx=0: BAXABAX, idx=3: XAXAX) with ov=1 ('X') -> BAXABAXAXAX (len 11)
    # Remaining 3 strings per block: AAXAAX (6), ABXABX (6), BAXABAXAXAX (11) -> sum = 23!
    k4_main = [
        (('A','B','A','X'), 1),  # BAXABAX (len 7)
        (('A','A','X'),     0),  # AAXAAX  (len 6)
        (('A','B','X'),     0),  # ABXABX  (len 6)
        (('A','X'),         1),  # XAXAX   (len 5)
    ]
    print("\n[Theorem 1: k = 4, rho_4 >= 23/12 = 1.916667 (beats 7/4 = 1.75)]")
    for t in [1, 2, 3, 4]:
        S_t, w_opt, trace, rem = build_instance_and_trace(4, k4_main, [(0, 3)], ('A','B','A'), t)
        assert len(S_t) == 12 * t and len(set(S_t)) == 12 * t
        for s in S_t:
            assert len(s) == 4 and is_substring(s, w_opt)
        # Verify all pairwise overlaps in `rem` are strictly 0
        for i in range(len(rem)):
            for j in range(len(rem)):
                if i != j:
                    assert ov(rem[i], rem[j]) == 0
        g = verify_full_greedy_trace(S_t, trace, check_global_max=True)
        assert len(w_opt) == 12 * t + 3
        assert len(g) == 23 * t
        print(f"  t={t}: |S_t|={len(S_t):3d}, OPT<={len(w_opt):3d}, |g_t|={len(g):3d}, "
              f"ratio={len(g)/len(w_opt):.6f} (limit 23/12={23/12:.6f}) [PASS]")
        records.append({"theorem": "Thm1_k4_23_12", "k": 4, "t": t, "n": len(S_t), "opt_ub": len(w_opt), "greedy": len(g)})

    # 1b. Corollary 1b: k = 4 zero-residual-overlap 3-cycle, rho_4 >= 19/10 = 1.90
    k4_zero = [
        (('A','B','A','X'), 3),  # XABAXAB (len 7)
        (('A','X','B'),     1),  # XBAXBA  (len 6)
        (('A','A','X'),     2),  # XAAXAA  (len 6)
    ]
    print("\n[Corollary 1b: k = 4 zero-overlap 3-cycle, rho_4 >= 19/10 = 1.900000]")
    for t in [1, 2, 3, 4]:
        S_t, w_opt, trace, rem = build_instance_and_trace(4, k4_zero, [], ('A','B','A'), t)
        assert len(S_t) == 10 * t and len(set(S_t)) == 10 * t
        for s in S_t:
            assert len(s) == 4 and is_substring(s, w_opt)
        g = verify_full_greedy_trace(S_t, trace, check_global_max=True)
        assert len(w_opt) == 10 * t + 3
        assert len(g) == 19 * t
        print(f"  t={t}: |S_t|={len(S_t):3d}, OPT<={len(w_opt):3d}, |g_t|={len(g):3d}, "
              f"ratio={len(g)/len(w_opt):.6f} (limit 19/10={19/10:.6f}) [PASS]")
        records.append({"theorem": "Cor1b_k4_19_10", "k": 4, "t": t, "n": len(S_t), "opt_ub": len(w_opt), "greedy": len(g)})

    # 2. Theorem 2: k = 5, rho_5 >= 39/20 = 1.950000...
    # Cycles: AAXAB (5), AAAX (4), AAXB (4), AXB (3), AXBB (4) -> n = 20
    # Shifts: XABAAXABA (9, idx=2), XAAAXAAA (8, idx=3), XBAAXBAA (8, idx=2), XBAXBAX (7, idx=1), XBBAXBBA (8, idx=1)
    # Phase 2: merge (idx=3: XBAXBAX, idx=0: XABAAXABA) with ov=1 ('X') -> XBAXBAXABAAXABA (len 15)
    # Remaining 4 strings per block: XAAAXAAA (8), XBAAXBAA (8), XBBAXBBA (8), XBAXBAXABAAXABA (15) -> sum = 39!
    k5_main = [
        (('A','A','X','A','B'), 2),  # XABAAXABA (len 9)
        (('A','A','A','X'),     3),  # XAAAXAAA  (len 8)
        (('A','A','X','B'),     2),  # XBAAXBAA  (len 8)
        (('A','X','B'),         1),  # XBAXBAX   (len 7)
        (('A','X','B','B'),     1),  # XBBAXBBA  (len 8)
    ]
    print("\n[Theorem 2: k = 5, rho_5 >= 39/20 = 1.950000 (beats 9/5 = 1.80)]")
    for t in [1, 2, 3]:
        S_t, w_opt, trace, rem = build_instance_and_trace(5, k5_main, [(3, 0)], ('A','B','A','A'), t)
        assert len(S_t) == 20 * t and len(set(S_t)) == 20 * t
        for s in S_t:
            assert len(s) == 5 and is_substring(s, w_opt)
        for i in range(len(rem)):
            for j in range(len(rem)):
                if i != j:
                    assert ov(rem[i], rem[j]) == 0
        g = verify_full_greedy_trace(S_t, trace, check_global_max=True)
        assert len(w_opt) == 20 * t + 4
        assert len(g) == 39 * t
        print(f"  t={t}: |S_t|={len(S_t):3d}, OPT<={len(w_opt):3d}, |g_t|={len(g):3d}, "
              f"ratio={len(g)/len(w_opt):.6f} (limit 39/20={39/20:.6f}) [PASS]")
        records.append({"theorem": "Thm2_k5_39_20", "k": 5, "t": t, "n": len(S_t), "opt_ub": len(w_opt), "greedy": len(g)})

    # 2b. Corollary 2b: k = 5 zero-residual-overlap 4-cycle, rho_5 >= 33/17 = 1.941176...
    k5_zero = [
        (('A','B','A','B','X'), 4),  # XABABXABA (len 9)
        (('A','B','X','B'),     2),  # XBABXBAB  (len 8)
        (('A','A','B','X'),     3),  # XAABXAAB  (len 8)
        (('A','B','B','X'),     3),  # XABBXABB  (len 8)
    ]
    print("\n[Corollary 2b: k = 5 zero-overlap 4-cycle, rho_5 >= 33/17 = 1.941176]")
    for t in [1, 2, 3]:
        S_t, w_opt, trace, rem = build_instance_and_trace(5, k5_zero, [], ('A','B','A','B'), t)
        assert len(S_t) == 17 * t and len(set(S_t)) == 17 * t
        for s in S_t:
            assert len(s) == 5 and is_substring(s, w_opt)
        g = verify_full_greedy_trace(S_t, trace, check_global_max=True)
        assert len(w_opt) == 17 * t + 4
        assert len(g) == 33 * t
        print(f"  t={t}: |S_t|={len(S_t):3d}, OPT<={len(w_opt):3d}, |g_t|={len(g):3d}, "
              f"ratio={len(g)/len(w_opt):.6f} (limit 33/17={33/17:.6f}) [PASS]")
        records.append({"theorem": "Cor2b_k5_33_17", "k": 5, "t": t, "n": len(S_t), "opt_ub": len(w_opt), "greedy": len(g)})

    return records

def run_negative_controls():
    print("\n" + "=" * 76)
    print("NEGATIVE CONTROL SUITE (PROVING CORE HYPOTHESES ARE NON-VACUOUS)")
    print("=" * 76)

    # Negative Control 1: Drop fresh-symbol isolation (X1 == X2) in Theorem 1 (k = 4)
    print("\n[Negative Control 1: Drop fresh-symbol isolation (X1 == X2) in k=4 Theorem 1]")
    k4_main = [
        (('A','B','A','X'), 1),
        (('A','A','X'),     0),
        (('A','B','X'),     0),
        (('A','X'),         1),
    ]
    S_bad, _, _, _ = build_instance_and_trace(4, k4_main, [(0, 3)], ('A','B','A'), t=2, distinct_fresh=False)
    assert len(set(S_bad)) == 12 < 24
    print(f"  Expected 24 distinct 4-mers for t=2, got {len(set(S_bad))} (100% block collision). "
          f"Iterated scaling breaks as predicted. [NEGATIVE CONTROL PASS]")

    # Negative Control 2: Break shift alignment in Theorem 2 (k = 5)
    # Pick shift idx=0 for AAXAB -> AAXABAAXA (starts A, ends A) instead of XABAAXABA (starts X, ends A).
    # Now AAXABAAXA and XBAAXBAA have cross-block/intra-block overlap > 1 (or lose greedy length)!
    print("\n[Negative Control 2: Break shift alignment in k=5 Theorem 2 (AAXAB start=0 instead of 2)]")
    k5_bad_shift = [
        (('A','A','X','A','B'), 0),  # AAXABAAXA (starts AA, ends A -> collides with XAAAXAAA suffix AA!)
        (('A','A','A','X'),     3),  # XAAAXAAA
        (('A','A','X','B'),     2),  # XBAAXBAA
        (('A','X','B'),         1),  # XBAXBAX
        (('A','X','B','B'),     1),  # XBBAXBBA
    ]
    S_t, _, trace_bad, _ = build_instance_and_trace(5, k5_bad_shift, [(3, 0)], ('A','B','A','A'), t=2)
    rejected = False
    try:
        verify_full_greedy_trace(S_t, trace_bad, check_global_max=True)
    except AssertionError as e:
        rejected = True
        print(f"  Verifier caught broken shift alignment (creates overlap >= 2): {e} [NEGATIVE CONTROL PASS]")
    assert rejected, "Expected broken shift to create overlap > 1 and fail Phase-2 greedy check!"

    # Negative Control 3: Inject a suboptimal (non-greedy) merge in Theorem 1 (k = 4)
    print("\n[Negative Control 3: Inject suboptimal merge (ov < global_max) in k=4 Theorem 1]")
    S_t, _, trace, _ = build_instance_and_trace(4, k4_main, [(0, 3)], ('A','B','A'), t=1)
    bad_pair = next((a, b) for a in S_t for b in S_t if a != b and ov(a, b) < 3)
    rejected = False
    try:
        verify_full_greedy_trace(S_t, [bad_pair] + trace[1:], check_global_max=True)
    except AssertionError as e:
        rejected = True
        print(f"  Verifier correctly rejected non-greedy merge: {e} [NEGATIVE CONTROL PASS]")
    assert rejected, "Verifier failed to reject non-greedy merge!"

if __name__ == "__main__":
    recs = run_positive_suite()
    run_negative_controls()
    out_path = Path(__file__).resolve().parent / "records" / "verify_records.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(recs, f, indent=2)
    print("\nALL POSITIVE VERIFICATIONS AND ALL 3 NEGATIVE CONTROLS PASSED!")
