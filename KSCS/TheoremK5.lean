import KSCS.Basic

/-!
# KSCS.TheoremK5

Formal proof of **Theorem 2** (`k = 5`):
For every `t ≥ 1`, there exists an explicit `5`-SCS instance `S5 t` of `20 * t` distinct
length-5 strings over `{A, B, X 0, ..., X (t-1)}` admitting:
1. an explicit common superstring `wOpt5 t` of length `20 * t + 4`, and
2. an explicit `GreedyReachable` output `g` of length `39 * t` (via a verified 3-phase
   greedy execution: overlap-4 cycle merges, overlap-1 intra-block merge, and zero-overlap
   concatenation).

Hence `rho_5 ≥ 39/20 = 1.95`, refuting the Cazaux–Rivals (2018) conjecture `rho_5 = 9/5`.
Combined with Theorem 1 (`k = 4`) and Chukhin et al. (`k = 3` and `k ≥ 6`), this completes
the refutation of the Cazaux–Rivals conjecture `rho_k = 2 - 1/k` for EVERY `k ≥ 3`.
-/

namespace KSCS.K5

open KSCS

/-- The 20 length-5 strings of block `i` (5 cycles: `AAXAB`, `AAAX`, `AAXB`, `AXB`, `AXBB`). -/
def blockKMers5 (i : Nat) : List Str :=
  let a := Sym.A; let b := Sym.B; let x := Sym.X i
  [ [a, a, x, a, b], [a, x, a, b, a], [x, a, b, a, a], [a, b, a, a, x], [b, a, a, x, a], -- AAXAB
    [a, a, a, x, a], [a, a, x, a, a], [a, x, a, a, a], [x, a, a, a, x],                   -- AAAX
    [a, a, x, b, a], [a, x, b, a, a], [x, b, a, a, x], [b, a, a, x, b],                   -- AAXB
    [a, x, b, a, x], [x, b, a, x, b], [b, a, x, b, a],                                     -- AXB
    [a, x, b, b, a], [x, b, b, a, x], [b, b, a, x, b], [b, a, x, b, b] ]                  -- AXBB

/-- Full `5`-SCS instance `S5 t` for `t` blocks (`20 * t` strings). -/
def S5 (t : Nat) : List Str :=
  concatMap blockKMers5 (List.range t)

/-- Explicit 20-symbol Eulerian block body ending in anchor `[A, B, A, A]`. -/
def optBody5 (i : Nat) : Str :=
  let a := Sym.A; let b := Sym.B; let x := Sym.X i
  [x, b, a, x, b, b, a, x, b, a, a, x, a, a, a, x, a, b, a, a]

/-- Explicit common superstring witness `wOpt5 t` of length `20 * t + 4`. -/
def wOpt5 (t : Nat) : Str :=
  [Sym.A, Sym.B, Sym.A, Sym.A] ++ concatMap optBody5 (List.range t)

/-- The 4 post-Phase-2 strings of block `i` (lengths 8, 8, 8, 15; sum = 39), all starting with `X i`. -/
def rem5_a (i : Nat) : Str := [Sym.X i, Sym.A, Sym.A, Sym.A, Sym.X i, Sym.A, Sym.A, Sym.A]
def rem5_b (i : Nat) : Str := [Sym.X i, Sym.B, Sym.A, Sym.A, Sym.X i, Sym.B, Sym.A, Sym.A]
def rem5_c (i : Nat) : Str := [Sym.X i, Sym.B, Sym.B, Sym.A, Sym.X i, Sym.B, Sym.B, Sym.A]
def rem5_d (i : Nat) : Str :=
  [Sym.X i, Sym.B, Sym.A, Sym.X i, Sym.B, Sym.A, Sym.X i, Sym.A, Sym.B, Sym.A, Sym.A, Sym.X i, Sym.A, Sym.B, Sym.A]

/-- Final concatenated block string `B5 i` of length `39`, starting with `X i`. -/
def B5 (i : Nat) : Str := rem5_a i ++ rem5_b i ++ rem5_c i ++ rem5_d i

/-! ### Part 1: Length & Membership Properties -/

theorem blockKMers5_allLen (i : Nat) : AllLen 5 (blockKMers5 i) := by
  intro s hs
  simp only [blockKMers5, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem S5_allLen (t : Nat) : AllLen 5 (S5 t) := by
  intro s hs
  rcases mem_concatMap.mp hs with ⟨i, _, hi⟩
  exact blockKMers5_allLen i s hi

theorem S5_length (t : Nat) : (S5 t).length = 20 * t := by
  unfold S5
  rw [length_concatMap_const blockKMers5 20 (fun _ => rfl), List.length_range]

theorem wOpt5_length (t : Nat) : (wOpt5 t).length = 20 * t + 4 := by
  unfold wOpt5
  rw [List.length_append, length_concatMap_const optBody5 20 (fun _ => rfl), List.length_range]
  simp [Nat.add_comm]

/-! ### Part 2: Explicit OPT Common Superstring Proof -/

theorem blockKMers5_sub_block (i : Nat) :
    ∀ s ∈ blockKMers5 i, IsSubstring s ([Sym.A, Sym.B, Sym.A, Sym.A] ++ optBody5 i) := by
  intro s hs
  let a := Sym.A; let b := Sym.B; let x := Sym.X i
  simp only [blockKMers5, List.mem_cons, List.not_mem_nil, or_false] at hs
  -- Full block string (length 24):
  -- idx: 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23
  -- str: A B A A X B A X B B  A  X  B  A  A  X  A  A  A  X  A  B  A  A
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[a,b,a,a,x,b,a,x,b,b,a,x,b,a,a,x,a], [a,a], rfl⟩             -- AAXAB @ 17
  · exact ⟨[a,b,a,a,x,b,a,x,b,b,a,x,b,a,a,x,a,a], [a], rfl⟩             -- AXABA @ 18
  · exact ⟨[a,b,a,a,x,b,a,x,b,b,a,x,b,a,a,x,a,a,a], [], rfl⟩            -- XABAA @ 19
  · exact ⟨[], [b,a,x,b,b,a,x,b,a,a,x,a,a,a,x,a,b,a,a], rfl⟩            -- ABAAX @ 0
  · exact ⟨[a,b,a,a,x,b,a,x,b,b,a,x], [a,a,x,a,b,a,a], rfl⟩             -- BAAXA @ 12
  · exact ⟨[a,b,a,a,x,b,a,x,b,b,a,x,b,a,a,x], [b,a,a], rfl⟩             -- AAAXA @ 16
  · exact ⟨[a,b,a,a,x,b,a,x,b,b,a,x,b], [a,x,a,b,a,a], rfl⟩             -- AAXAA @ 13
  · exact ⟨[a,b,a,a,x,b,a,x,b,b,a,x,b,a], [x,a,b,a,a], rfl⟩             -- AXAAA @ 14
  · exact ⟨[a,b,a,a,x,b,a,x,b,b,a,x,b,a,a], [a,b,a,a], rfl⟩             -- XAAAX @ 15
  · exact ⟨[a,b], [x,b,b,a,x,b,a,a,x,a,a,a,x,a,b,a,a], rfl⟩             -- AAXBA @ 2
  · exact ⟨[a,b,a,a,x,b,a,x,b,b], [x,a,a,a,x,a,b,a,a], rfl⟩             -- AXBAA @ 10
  · exact ⟨[a,b,a,a,x,b,a,x,b,b,a], [a,a,a,x,a,b,a,a], rfl⟩             -- XBAAX @ 11
  · exact ⟨[a], [a,x,b,b,a,x,b,a,a,x,a,a,a,x,a,b,a,a], rfl⟩             -- BAAXB @ 1
  · exact ⟨[a,b,a], [b,b,a,x,b,a,a,x,a,a,a,x,a,b,a,a], rfl⟩             -- AXBAX @ 3
  · exact ⟨[a,b,a,a], [b,a,x,b,a,a,x,a,a,a,x,a,b,a,a], rfl⟩             -- XBAXB @ 4
  · exact ⟨[a,b,a,a,x,b,a,x,b], [a,x,a,a,a,x,a,b,a,a], rfl⟩             -- BAXBA @ 9
  · exact ⟨[a,b,a,a,x,b], [x,b,a,a,x,a,a,a,x,a,b,a,a], rfl⟩             -- AXBBA @ 6
  · exact ⟨[a,b,a,a,x,b,a], [b,a,a,x,a,a,a,x,a,b,a,a], rfl⟩             -- XBBAX @ 7
  · exact ⟨[a,b,a,a,x,b,a,x], [a,a,x,a,a,a,x,a,b,a,a], rfl⟩             -- BBAXB @ 8
  · exact ⟨[a,b,a,a,x], [a,x,b,a,a,x,a,a,a,x,a,b,a,a], rfl⟩             -- BAXBB @ 5

theorem wOpt5_ends_anchor (t : Nat) :
    ∃ p : Str, wOpt5 t = p ++ [Sym.A, Sym.B, Sym.A, Sym.A] := by
  induction t with
  | zero => exact ⟨[], rfl⟩
  | succ m _ =>
    refine ⟨[Sym.A, Sym.B, Sym.A, Sym.A] ++ concatMap optBody5 (List.range m) ++
      [Sym.X m, Sym.B, Sym.A, Sym.X m, Sym.B, Sym.B, Sym.A, Sym.X m, Sym.B, Sym.A,
       Sym.A, Sym.X m, Sym.A, Sym.A, Sym.A, Sym.X m], ?_⟩
    unfold wOpt5
    rw [List.range_succ]
    have hcm : concatMap optBody5 (List.range m ++ [m]) =
        concatMap optBody5 (List.range m) ++ optBody5 m := by
      rw [concatMap_append]; simp [concatMap]
    rw [hcm]
    simp [optBody5, List.append_assoc]

theorem wOpt5_contains_block (t i : Nat) (hi : i < t) :
    IsSubstring ([Sym.A, Sym.B, Sym.A, Sym.A] ++ optBody5 i) (wOpt5 t) := by
  induction t with
  | zero => omega
  | succ m ih =>
    have hcm : wOpt5 (m + 1) = wOpt5 m ++ optBody5 m := by
      unfold wOpt5
      rw [List.range_succ]
      have haux : concatMap optBody5 (List.range m ++ [m]) =
          concatMap optBody5 (List.range m) ++ optBody5 m := by
        rw [concatMap_append]; simp [concatMap]
      rw [haux, List.append_assoc]
    rw [hcm]
    cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with
    | inl heq =>
      subst heq
      rcases wOpt5_ends_anchor i with ⟨p, hp⟩
      refine ⟨p, [], ?_⟩
      rw [hp]
      simp [List.append_assoc]
    | inr hlt =>
      exact isSubstring_append_right _ _ _ (ih hlt)

/-- **OPT Upper Bound Theorem (`k = 5`)**: `wOpt5 t` is a valid common superstring of `S5 t`
    of length `20 * t + 4`. -/
theorem wOpt5_commonSuperstring (t : Nat) : CommonSuperstring (S5 t) (wOpt5 t) := by
  intro s hs
  rcases mem_concatMap.mp hs with ⟨i, hi_mem, hs_i⟩
  have hi : i < t := List.mem_range.mp hi_mem
  rcases wOpt5_contains_block t i hi with ⟨p1, s1, hw⟩
  rcases blockKMers5_sub_block i s hs_i with ⟨p2, s2, hb⟩
  refine ⟨p1 ++ p2, s2 ++ s1, ?_⟩
  rw [hw, hb]
  simp [List.append_assoc]

/-! ### Part 3: Pairwise Distinctness (`S5_nodup`) & Full End-to-End 3-Phase Greedy Reduction -/

theorem blockKMers5_eq_map_swapX (i : Nat) :
    blockKMers5 i = (blockKMers5 0).map (List.map (swapX i)) := by
  simp [blockKMers5, swapX]

theorem blockKMers5_0_nodup : (blockKMers5 0).Nodup :=
  nodup_of_allDistinct (by rfl)

theorem blockKMers5_nodup (i : Nat) : (blockKMers5 i).Nodup := by
  rw [blockKMers5_eq_map_swapX i]
  exact nodup_map_inj (fun _ _ h => list_map_inj (swapX_inj i) h) blockKMers5_0_nodup

theorem S5_nodup (t : Nat) : (S5 t).Nodup := by
  unfold S5
  refine nodup_concatMap_of_disjoint blockKMers5 blockKMers5_nodup ?_ (List.nodup_range t)
  intro i j hij s hsi hsj
  rw [blockKMers5_eq_map_swapX i] at hsi
  rw [blockKMers5_eq_map_swapX j] at hsj
  rcases List.mem_map.mp hsi with ⟨u0, hu0, rfl⟩
  rcases List.mem_map.mp hsj with ⟨v0, hv0, hveq⟩
  have hu_win : hasXInEveryWindow 5 (Sym.X 0) u0 = true :=
    List.all_eq_true.mp (by rfl : (blockKMers5 0).all (hasXInEveryWindow 5 (Sym.X 0)) = true) u0 hu0
  have hu_len : u0.length = 5 := blockKMers5_allLen 0 u0 hu0
  have hv_abx : onlyABX0 v0 = true :=
    List.all_eq_true.mp (by rfl : (blockKMers5 0).all onlyABX0 = true) v0 hv0
  have hx_in_u0 : Sym.X 0 ∈ u0 :=
    mem_of_hasXInEveryWindow_prefix (k := 5) (by omega) hu_win hu_len (List.append_nil u0).symm
  have hx_in_ui : Sym.X i ∈ u0.map (swapX i) := by
    have hm := List.mem_map_of_mem (swapX i) hx_in_u0
    have hs0 : swapX i (Sym.X 0) = Sym.X i := by simp [swapX]
    rwa [hs0] at hm
  rw [← hveq] at hx_in_ui
  exact not_mem_X_of_onlyABX0 hij hv_abx hx_in_ui

/-- Phase-1 output template for block `0` (5 cycle strings, all starting with `X 0`). -/
def mid5_0 : List Str :=
  let a := Sym.A; let b := Sym.B; let x := Sym.X 0
  [ [x, b, b, a, x, b, b, a],
    [x, b, a, x, b, a, x],
    [x, b, a, a, x, b, a, a],
    [x, a, a, a, x, a, a, a],
    [x, a, b, a, a, x, a, b, a] ]

def mid5 (i : Nat) : List Str := mid5_0.map (List.map (swapX i))

/-- Phase-2 output template for block `0` (4 strings: lengths 15, 8, 8, 8; all starting with `X 0`). -/
def post2_5_0 : List Str := [rem5_d 0, rem5_c 0, rem5_b 0, rem5_a 0]

def post2_5 (i : Nat) : List Str := post2_5_0.map (List.map (swapX i))

theorem B5_eq_map_swapX (i : Nat) : B5 i = (B5 0).map (swapX i) := by
  simp [B5, rem5_a, rem5_b, rem5_c, rem5_d, swapX]

def p5_p1_check (s : Str) : Bool := hasXInEveryWindow 5 (Sym.X 0) s && onlyABX0 s
def p5_p2_check (s : Str) : Bool := startsWithX0 s && onlyABX0 s

theorem local_k5_phase1_0 :
    LocalGreedySteps 4 (fun s => p5_p1_check s = true) (blockKMers5 0) mid5_0 :=
  localGreedySteps_of_checkLocalTrace
    (trace := [(2, 2), (0, 2), (0, 0), (0, 0), (4, 1), (0, 1), (0, 1),
               (4, 4), (0, 2), (0, 2), (4, 4), (0, 3), (5, 5), (0, 5), (0, 4)])
    (by rfl)

theorem local_k5_phase2_0 :
    LocalGreedySteps 1 (fun s => p5_p2_check s = true) mid5_0 post2_5_0 :=
  localGreedySteps_of_checkLocalTrace (trace := [(1, 3)]) (by rfl)

theorem local_k5_phase3_0 :
    LocalGreedySteps 0 (fun s => p5_p2_check s = true) post2_5_0 [B5 0] :=
  localGreedySteps_of_checkLocalTrace (trace := [(3, 2), (0, 1), (0, 0)]) (by rfl)

theorem greedySteps_S5_to_mid5 (t : Nat) :
    ∃ M1, GreedySteps (S5 t) M1 ∧ M1.Perm (concatMap mid5 (List.range t)) := by
  unfold S5
  refine greedySteps_concatMap blockKMers5 mid5 4
    (fun i s => ∃ s0, p5_p1_check s0 = true ∧ s = s0.map (swapX i))
    ?_ ?_ ?_ ?_ ?_ ?_ (List.range t) (List.nodup_range t)
  · intro i
    rw [blockKMers5_eq_map_swapX i]
    exact localGreedySteps_map_swapX i 4 local_k5_phase1_0
  · intro i s hs
    rw [blockKMers5_eq_map_swapX i] at hs
    rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
    exact ⟨s0, List.all_eq_true.mp (by rfl : (blockKMers5 0).all p5_p1_check = true) s0 hs0, rfl⟩
  · intro i s hs
    rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
    exact ⟨s0, List.all_eq_true.mp (by rfl : mid5_0.all p5_p1_check = true) s0 hs0, rfl⟩
  · intro i
    rw [blockKMers5_eq_map_swapX i]
    exact maxOverlap_map_swapX i (maxOverlap_of_allPairsOvLe (by rfl))
  · intro i
    exact maxOverlap_map_swapX i (maxOverlap_of_allPairsOvLe (by rfl))
  · rintro i j hij _ ⟨u0, hu0, rfl⟩ _ ⟨v0, hv0, rfl⟩
    have hu_win := (Bool.and_eq_true _ _ |>.mp hu0).1
    have hv_abx := (Bool.and_eq_true _ _ |>.mp hv0).2
    exact ov_le_pred_of_template_blocks (k := 5) (by omega) hij hu_win hv_abx

theorem greedySteps_mid5_to_post2 (t : Nat) :
    ∃ M2, GreedySteps (concatMap mid5 (List.range t)) M2 ∧ M2.Perm (concatMap post2_5 (List.range t)) := by
  refine greedySteps_concatMap mid5 post2_5 1
    (fun i s => ∃ s0, p5_p2_check s0 = true ∧ s = s0.map (swapX i))
    ?_ ?_ ?_ ?_ ?_ ?_ (List.range t) (List.nodup_range t)
  · intro i
    exact localGreedySteps_map_swapX i 1 local_k5_phase2_0
  · intro i s hs
    rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
    exact ⟨s0, List.all_eq_true.mp (by rfl : mid5_0.all p5_p2_check = true) s0 hs0, rfl⟩
  · intro i s hs
    rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
    exact ⟨s0, List.all_eq_true.mp (by rfl : post2_5_0.all p5_p2_check = true) s0 hs0, rfl⟩
  · intro i
    exact maxOverlap_map_swapX i (maxOverlap_of_allPairsOvLe (by rfl))
  · intro i
    exact maxOverlap_map_swapX i (maxOverlap_of_allPairsOvLe (by rfl))
  · rintro i j hij _ ⟨u0, hu0, rfl⟩ _ ⟨v0, hv0, rfl⟩
    have hu_abx := (Bool.and_eq_true _ _ |>.mp hu0).2
    have hv_start := (Bool.and_eq_true _ _ |>.mp hv0).1
    rw [ov_zero_of_startsWithX0_blocks hij hu_abx hv_start]
    exact Nat.zero_le 1

theorem greedySteps_post2_to_B5 (t : Nat) :
    ∃ M3, GreedySteps (concatMap post2_5 (List.range t)) M3 ∧ M3.Perm ((List.range t).map B5) := by
  have h := greedySteps_concatMap post2_5 (fun i => [B5 i]) 0
    (fun i s => ∃ s0, p5_p2_check s0 = true ∧ s = s0.map (swapX i))
    ?_ ?_ ?_ ?_ ?_ ?_ (List.range t) (List.nodup_range t)
  · rw [concatMap_singleton_eq_map] at h
    exact h
  · intro i
    have hl := localGreedySteps_map_swapX i 0 local_k5_phase3_0
    simpa [post2_5, B5_eq_map_swapX i] using hl
  · intro i s hs
    rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
    exact ⟨s0, List.all_eq_true.mp (by rfl : post2_5_0.all p5_p2_check = true) s0 hs0, rfl⟩
  · intro i s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact ⟨B5 0, by rfl, B5_eq_map_swapX i⟩
  · intro i
    exact maxOverlap_map_swapX i (maxOverlap_of_allPairsOvLe (by rfl))
  · intro i u hu v hv huv
    simp only [List.mem_singleton] at hu hv
    exact False.elim (huv (hu.trans hv.symm))
  · rintro i j hij _ ⟨u0, hu0, rfl⟩ _ ⟨v0, hv0, rfl⟩
    have hu_abx := (Bool.and_eq_true _ _ |>.mp hu0).2
    have hv_start := (Bool.and_eq_true _ _ |>.mp hv0).1
    rw [ov_zero_of_startsWithX0_blocks hij hu_abx hv_start]
    exact Nat.le_refl 0

theorem B5_length (i : Nat) : (B5 i).length = 39 := rfl

theorem B5_starts_X (i : Nat) : ∃ bt, B5 i = Sym.X i :: bt :=
  ⟨[Sym.A, Sym.A, Sym.A, Sym.X i, Sym.A, Sym.A, Sym.A] ++ rem5_b i ++ rem5_c i ++ rem5_d i, rfl⟩

theorem B5_fresh (i j : Nat) (hne : i ≠ j) : Sym.X j ∉ B5 i := by
  intro hmem
  simp only [B5, rem5_a, rem5_b, rem5_c, rem5_d, List.append_assoc, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
                   h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (try cases h)
  all_goals exact hne rfl

/-- Concatenating `B5 0, ..., B5 (t-1)` is `GreedyReachable` with exact length `39 * t`. -/
theorem greedy_B5_blocks (t : Nat) (ht : 1 ≤ t) :
    ∃ g : Str, GreedyReachable ((List.range t).map B5) g ∧ g.length = 39 * t := by
  cases t with
  | zero => omega
  | succ m =>
    have hrange : List.range (m + 1) = 0 :: (List.range m).map (· + 1) :=
      range_succ_eq_cons m
    rw [hrange, List.map_cons]
    have hnodup : ((List.range m).map (· + 1)).Nodup :=
      nodup_map_inj (fun _ _ h => Nat.succ.inj h) (List.nodup_range m)
    have hnot0 : ∀ j ∈ (List.range m).map (· + 1), Sym.X j ∉ B5 0 := by
      intro j hj
      rcases List.mem_map.mp hj with ⟨u, _, rfl⟩
      exact B5_fresh 0 (u + 1) (Nat.zero_ne_add_one u)
    have h0not : ∀ j ∈ (List.range m).map (· + 1), Sym.X 0 ∉ B5 j := by
      intro j hj
      rcases List.mem_map.mp hj with ⟨u, _, rfl⟩
      exact B5_fresh (u + 1) 0 (Nat.succ_ne_zero u)
    rcases greedy_concat_head_X B5 B5_starts_X B5_fresh ((List.range m).map (· + 1)) (B5 0) 0
        (B5_starts_X 0) hnot0 h0not hnodup with ⟨g, hreach, hlen⟩
    refine ⟨g, hreach, ?_⟩
    have htot : ∀ xs : List Nat, totalLength (xs.map B5) = 39 * xs.length := by
      intro xs
      induction xs with
      | nil => simp [totalLength]
      | cons a as ih => simp [totalLength, B5_length, ih, Nat.mul_succ, Nat.add_comm]
    rw [hlen, B5_length, htot, List.length_map, List.length_range]
    omega

/-- **Full End-to-End Greedy Reachability (`k = 5`)**:
    Starting directly from the raw `20 * t` distinct 5-mers `S5 t`, there exists a valid
    global-maximum-overlap greedy execution reaching a single superstring `g` of length `39 * t`. -/
theorem greedy_S5_full (t : Nat) (ht : 1 ≤ t) :
    ∃ g : Str, GreedyReachable (S5 t) g ∧ g.length = 39 * t := by
  rcases greedySteps_S5_to_mid5 t with ⟨M1, h1, hp1⟩
  rcases greedySteps_mid5_to_post2 t with ⟨M2, h2, hp2⟩
  rcases greedySteps_post2_to_B5 t with ⟨M3, h3, hp3⟩
  rcases greedy_B5_blocks t ht with ⟨g, h4, hglen⟩
  rcases greedySteps_of_perm h2 hp1.symm with ⟨M2', h2', hp2'⟩
  rcases greedySteps_of_perm h3 (hp2'.symm.trans hp2).symm with ⟨M3', h3', hp3'⟩
  rcases greedySteps_of_perm h4 (hp3'.symm.trans hp3).symm with ⟨Mend, h4', hp4'⟩
  have hsing : Mend = [g] := List.perm_singleton.mp hp4'.symm
  subst hsing
  exact ⟨g, greedySteps_trans h1 (greedySteps_trans h2' (greedySteps_trans h3' h4')), hglen⟩

/-- **End-to-End Asymptotic Lower Bound Theorem 2 (`k = 5`, `rho_5 ≥ 39/20`)**:
    For every rational threshold `p / q < 39 / 20` (`q > 0, 20 * p < 39 * q`),
    there exists `t ≥ 1` such that `S5 t` consists of `20 * t` pairwise distinct length-5 strings,
    `wOpt5 t` is a valid common superstring of `S5 t`, and there exists an end-to-end
    `GreedyReachable (S5 t) g` output satisfying `q * |g| > p * |wOpt5 t|`. -/
theorem rho5_ge_39_20 (p q : Nat) (_hq : 0 < q) (hlt : 20 * p < 39 * q) :
    ∃ (t : Nat) (g : Str),
      1 ≤ t ∧
      AllLen 5 (S5 t) ∧
      (S5 t).Nodup ∧
      CommonSuperstring (S5 t) (wOpt5 t) ∧
      GreedyReachable (S5 t) g ∧
      p * (wOpt5 t).length < q * g.length := by
  let t : Nat := 4 * p + 1
  have ht : 1 ≤ t := by omega
  rcases greedy_S5_full t ht with ⟨g, hreach, hglen⟩
  refine ⟨t, g, ht, S5_allLen t, S5_nodup t, wOpt5_commonSuperstring t, hreach, ?_⟩
  rw [wOpt5_length t, hglen]
  have hdiff : 1 ≤ 39 * q - 20 * p := by omega
  have hmul : t ≤ (39 * q - 20 * p) * t := by
    calc t = 1 * t := (Nat.one_mul t).symm
      _ ≤ (39 * q - 20 * p) * t := Nat.mul_le_mul_right t hdiff
  have hexp : (39 * q - 20 * p) * t = 39 * q * t - 20 * p * t := Nat.mul_sub_right_distrib _ _ _
  have hle : 20 * p * t ≤ 39 * q * t := Nat.mul_le_mul_right t (Nat.le_of_lt hlt)
  have h1 : p * (20 * t + 4) = 20 * p * t + 4 * p := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm p 20, Nat.mul_comm p 4]
  have h2 : q * (39 * t) = 39 * q * t := by
    rw [← Nat.mul_assoc, Nat.mul_comm q 39]
  rw [h1, h2]
  omega

end KSCS.K5
