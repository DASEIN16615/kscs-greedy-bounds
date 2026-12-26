import KSCS.Basic

/-!
# KSCS.TheoremK4

Formal proof of **Theorem 1** (`k = 4`):
For every `t ≥ 1`, there exists an explicit `4`-SCS instance `S4 t` of `12 * t` distinct
length-4 strings over `{A, B, X 0, ..., X (t-1)}` admitting:
1. an explicit common superstring `wOpt4 t` of length `12 * t + 3`, and
2. an explicit `GreedyReachable` output `g` of length `23 * t` (via a verified 3-phase
   greedy execution: overlap-3 cycle merges, overlap-1 intra-block merge, and zero-overlap
   concatenation).

Hence `rho_4 ≥ 23/12 ≈ 1.916667`, refuting the Cazaux–Rivals (2018) conjecture `rho_4 = 7/4`.
-/

namespace KSCS.K4

open KSCS

/-- The 12 length-4 strings of block `i` (4 cycles: `ABAX`, `AAX`, `ABX`, `AX`). -/
def blockKMers4 (i : Nat) : List Str :=
  let a := Sym.A; let b := Sym.B; let x := Sym.X i
  [ [a, b, a, x], [b, a, x, a], [a, x, a, b], [x, a, b, a],  -- CSpec_4(ABAX)
    [a, a, x, a], [a, x, a, a], [x, a, a, x],                -- CSpec_4(AAX)
    [a, b, x, a], [b, x, a, b], [x, a, b, x],                -- CSpec_4(ABX)
    [a, x, a, x], [x, a, x, a] ]                             -- CSpec_4(AX)

/-- Full `4`-SCS instance `S4 t` for `t` blocks (`12 * t` strings). -/
def S4 (t : Nat) : List Str :=
  concatMap blockKMers4 (List.range t)

/-- Explicit 12-symbol Eulerian block body ending in anchor `[A, B, A]`. -/
def optBody4 (i : Nat) : Str :=
  let a := Sym.A; let b := Sym.B; let x := Sym.X i
  [x, a, x, a, a, x, a, b, x, a, b, a]

/-- Explicit common superstring witness `wOpt4 t` of length `12 * t + 3`. -/
def wOpt4 (t : Nat) : Str :=
  [Sym.A, Sym.B, Sym.A] ++ concatMap optBody4 (List.range t)

/-- The 3 post-Phase-2 strings of block `i` (lengths 6, 6, 11; sum = 23), all ending in `X i`. -/
def rem4_a (i : Nat) : Str := [Sym.A, Sym.A, Sym.X i, Sym.A, Sym.A, Sym.X i]
def rem4_b (i : Nat) : Str := [Sym.A, Sym.B, Sym.X i, Sym.A, Sym.B, Sym.X i]
def rem4_c (i : Nat) : Str :=
  [Sym.B, Sym.A, Sym.X i, Sym.A, Sym.B, Sym.A, Sym.X i, Sym.A, Sym.X i, Sym.A, Sym.X i]

/-- Final concatenated block string `B4 i` of length `23`, ending in `X i`. -/
def B4 (i : Nat) : Str := rem4_a i ++ rem4_b i ++ rem4_c i

/-! ### Part 1: Length & Membership Properties -/

theorem blockKMers4_allLen (i : Nat) : AllLen 4 (blockKMers4 i) := by
  intro s hs
  simp only [blockKMers4, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem S4_allLen (t : Nat) : AllLen 4 (S4 t) := by
  intro s hs
  rcases mem_concatMap.mp hs with ⟨i, _, hi⟩
  exact blockKMers4_allLen i s hi

theorem S4_length (t : Nat) : (S4 t).length = 12 * t := by
  unfold S4
  rw [length_concatMap_const blockKMers4 12 (fun _ => rfl), List.length_range]

theorem wOpt4_length (t : Nat) : (wOpt4 t).length = 12 * t + 3 := by
  unfold wOpt4
  rw [List.length_append, length_concatMap_const optBody4 12 (fun _ => rfl), List.length_range]
  simp [Nat.add_comm]

/-! ### Part 2: Explicit OPT Common Superstring Proof -/

theorem blockKMers4_sub_block (i : Nat) :
    ∀ s ∈ blockKMers4 i, IsSubstring s ([Sym.A, Sym.B, Sym.A] ++ optBody4 i) := by
  intro s hs
  let a := Sym.A; let b := Sym.B; let x := Sym.X i
  simp only [blockKMers4, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[], [a, x, a, a, x, a, b, x, a, b, a], rfl⟩
  · exact ⟨[a], [x, a, a, x, a, b, x, a, b, a], rfl⟩
  · exact ⟨[a, b, a, x, a, x, a], [x, a, b, a], rfl⟩
  · exact ⟨[a, b, a, x, a, x, a, a, x, a, b], [], rfl⟩
  · exact ⟨[a, b, a, x, a, x], [b, x, a, b, a], rfl⟩
  · exact ⟨[a, b, a, x], [x, a, b, x, a, b, a], rfl⟩
  · exact ⟨[a, b, a, x, a], [a, b, x, a, b, a], rfl⟩
  · exact ⟨[a, b, a, x, a, x, a, a, x], [b, a], rfl⟩
  · exact ⟨[a, b, a, x, a, x, a, a, x, a], [a], rfl⟩
  · exact ⟨[a, b, a, x, a, x, a, a], [a, b, a], rfl⟩
  · exact ⟨[a, b], [a, a, x, a, b, x, a, b, a], rfl⟩
  · exact ⟨[a, b, a], [a, x, a, b, x, a, b, a], rfl⟩

theorem wOpt4_ends_anchor (t : Nat) :
    ∃ p : Str, wOpt4 t = p ++ [Sym.A, Sym.B, Sym.A] := by
  induction t with
  | zero => exact ⟨[], rfl⟩
  | succ m _ =>
    refine ⟨[Sym.A, Sym.B, Sym.A] ++ concatMap optBody4 (List.range m) ++
      [Sym.X m, Sym.A, Sym.X m, Sym.A, Sym.A, Sym.X m, Sym.A, Sym.B, Sym.X m], ?_⟩
    unfold wOpt4
    rw [List.range_succ]
    have hcm : concatMap optBody4 (List.range m ++ [m]) =
        concatMap optBody4 (List.range m) ++ optBody4 m := by
      rw [concatMap_append]; simp [concatMap]
    rw [hcm]
    simp [optBody4, List.append_assoc]

theorem wOpt4_contains_block (t i : Nat) (hi : i < t) :
    IsSubstring ([Sym.A, Sym.B, Sym.A] ++ optBody4 i) (wOpt4 t) := by
  induction t with
  | zero => omega
  | succ m ih =>
    have hcm : wOpt4 (m + 1) = wOpt4 m ++ optBody4 m := by
      unfold wOpt4
      rw [List.range_succ]
      have haux : concatMap optBody4 (List.range m ++ [m]) =
          concatMap optBody4 (List.range m) ++ optBody4 m := by
        rw [concatMap_append]; simp [concatMap]
      rw [haux, List.append_assoc]
    rw [hcm]
    cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with
    | inl heq =>
      subst heq
      rcases wOpt4_ends_anchor i with ⟨p, hp⟩
      refine ⟨p, [], ?_⟩
      rw [hp]
      simp [List.append_assoc]
    | inr hlt =>
      exact isSubstring_append_right _ _ _ (ih hlt)

/-- **OPT Upper Bound Theorem (`k = 4`)**: `wOpt4 t` is a valid common superstring of `S4 t`
    of length `12 * t + 3`. -/
theorem wOpt4_commonSuperstring (t : Nat) : CommonSuperstring (S4 t) (wOpt4 t) := by
  intro s hs
  rcases mem_concatMap.mp hs with ⟨i, hi_mem, hs_i⟩
  have hi : i < t := List.mem_range.mp hi_mem
  rcases wOpt4_contains_block t i hi with ⟨p1, s1, hw⟩
  rcases blockKMers4_sub_block i s hs_i with ⟨p2, s2, hb⟩
  refine ⟨p1 ++ p2, s2 ++ s1, ?_⟩
  rw [hw, hb]
  simp [List.append_assoc]

/-! ### Part 3: Pairwise Distinctness (`S4_nodup`) & Full End-to-End 3-Phase Greedy Reduction -/

theorem blockKMers4_eq_map_swapX (i : Nat) :
    blockKMers4 i = (blockKMers4 0).map (List.map (swapX i)) := by
  simp [blockKMers4, swapX]

theorem blockKMers4_0_nodup : (blockKMers4 0).Nodup :=
  nodup_of_allDistinct (by rfl)

theorem blockKMers4_nodup (i : Nat) : (blockKMers4 i).Nodup := by
  rw [blockKMers4_eq_map_swapX i]
  exact nodup_map_inj (fun _ _ h => list_map_inj (swapX_inj i) h) blockKMers4_0_nodup

theorem S4_nodup (t : Nat) : (S4 t).Nodup := by
  unfold S4
  refine nodup_concatMap_of_disjoint blockKMers4 blockKMers4_nodup ?_ (List.nodup_range t)
  intro i j hij s hsi hsj
  rw [blockKMers4_eq_map_swapX i] at hsi
  rw [blockKMers4_eq_map_swapX j] at hsj
  rcases List.mem_map.mp hsi with ⟨u0, hu0, rfl⟩
  rcases List.mem_map.mp hsj with ⟨v0, hv0, hveq⟩
  have hu_win : hasXInEveryWindow 4 (Sym.X 0) u0 = true :=
    List.all_eq_true.mp (by rfl : (blockKMers4 0).all (hasXInEveryWindow 4 (Sym.X 0)) = true) u0 hu0
  have hu_len : u0.length = 4 := blockKMers4_allLen 0 u0 hu0
  have hv_abx : onlyABX0 v0 = true :=
    List.all_eq_true.mp (by rfl : (blockKMers4 0).all onlyABX0 = true) v0 hv0
  have hx_in_u0 : Sym.X 0 ∈ u0 :=
    mem_of_hasXInEveryWindow_prefix (k := 4) (by omega) hu_win hu_len (List.append_nil u0).symm
  have hx_in_ui : Sym.X i ∈ u0.map (swapX i) := by
    have hm := List.mem_map_of_mem (swapX i) hx_in_u0
    have hs0 : swapX i (Sym.X 0) = Sym.X i := by simp [swapX]
    rwa [hs0] at hm
  rw [← hveq] at hx_in_ui
  exact not_mem_X_of_onlyABX0 hij hv_abx hx_in_ui

/-- Phase-1 output template for block `0` (4 cycle strings, all ending in `X 0`). -/
def mid4_0 : List Str :=
  let a := Sym.A; let b := Sym.B; let x := Sym.X 0
  [ [x, a, x, a, x],
    [a, b, x, a, b, x],
    [a, a, x, a, a, x],
    [b, a, x, a, b, a, x] ]

def mid4 (i : Nat) : List Str := mid4_0.map (List.map (swapX i))

/-- Phase-2 output template for block `0` (3 strings: lengths 11, 6, 6; all ending in `X 0`). -/
def post2_4_0 : List Str := [rem4_c 0, rem4_b 0, rem4_a 0]

def post2_4 (i : Nat) : List Str := post2_4_0.map (List.map (swapX i))

theorem B4_eq_map_swapX (i : Nat) : B4 i = (B4 0).map (swapX i) := by
  simp [B4, rem4_a, rem4_b, rem4_c, swapX]

def p4_p1_check (s : Str) : Bool := hasXInEveryWindow 4 (Sym.X 0) s && onlyABX0 s
def p4_p2_check (s : Str) : Bool := endsWithX0 s && onlyABX0 s

theorem local_k4_phase1_0 :
    LocalGreedySteps 3 (fun s => p4_p1_check s = true) (blockKMers4 0) mid4_0 :=
  localGreedySteps_of_checkLocalTrace
    (trace := [(1, 1), (0, 1), (0, 0), (1, 1), (0, 1), (2, 2), (0, 2), (4, 3)])
    (by rfl)

theorem local_k4_phase2_0 :
    LocalGreedySteps 1 (fun s => p4_p2_check s = true) mid4_0 post2_4_0 :=
  localGreedySteps_of_checkLocalTrace (trace := [(3, 0)]) (by rfl)

theorem local_k4_phase3_0 :
    LocalGreedySteps 0 (fun s => p4_p2_check s = true) post2_4_0 [B4 0] :=
  localGreedySteps_of_checkLocalTrace (trace := [(2, 1), (0, 0)]) (by rfl)

theorem greedySteps_S4_to_mid4 (t : Nat) :
    ∃ M1, GreedySteps (S4 t) M1 ∧ M1.Perm (concatMap mid4 (List.range t)) := by
  unfold S4
  refine greedySteps_concatMap blockKMers4 mid4 3
    (fun i s => ∃ s0, p4_p1_check s0 = true ∧ s = s0.map (swapX i))
    ?_ ?_ ?_ ?_ ?_ ?_ (List.range t) (List.nodup_range t)
  · intro i
    rw [blockKMers4_eq_map_swapX i]
    exact localGreedySteps_map_swapX i 3 local_k4_phase1_0
  · intro i s hs
    rw [blockKMers4_eq_map_swapX i] at hs
    rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
    exact ⟨s0, List.all_eq_true.mp (by rfl : (blockKMers4 0).all p4_p1_check = true) s0 hs0, rfl⟩
  · intro i s hs
    rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
    exact ⟨s0, List.all_eq_true.mp (by rfl : mid4_0.all p4_p1_check = true) s0 hs0, rfl⟩
  · intro i
    rw [blockKMers4_eq_map_swapX i]
    exact maxOverlap_map_swapX i (maxOverlap_of_allPairsOvLe (by rfl))
  · intro i
    exact maxOverlap_map_swapX i (maxOverlap_of_allPairsOvLe (by rfl))
  · rintro i j hij _ ⟨u0, hu0, rfl⟩ _ ⟨v0, hv0, rfl⟩
    have hu_win := (Bool.and_eq_true _ _ |>.mp hu0).1
    have hv_abx := (Bool.and_eq_true _ _ |>.mp hv0).2
    exact ov_le_pred_of_template_blocks (k := 4) (by omega) hij hu_win hv_abx

theorem greedySteps_mid4_to_post2 (t : Nat) :
    ∃ M2, GreedySteps (concatMap mid4 (List.range t)) M2 ∧ M2.Perm (concatMap post2_4 (List.range t)) := by
  refine greedySteps_concatMap mid4 post2_4 1
    (fun i s => ∃ s0, p4_p2_check s0 = true ∧ s = s0.map (swapX i))
    ?_ ?_ ?_ ?_ ?_ ?_ (List.range t) (List.nodup_range t)
  · intro i
    exact localGreedySteps_map_swapX i 1 local_k4_phase2_0
  · intro i s hs
    rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
    exact ⟨s0, List.all_eq_true.mp (by rfl : mid4_0.all p4_p2_check = true) s0 hs0, rfl⟩
  · intro i s hs
    rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
    exact ⟨s0, List.all_eq_true.mp (by rfl : post2_4_0.all p4_p2_check = true) s0 hs0, rfl⟩
  · intro i
    exact maxOverlap_map_swapX i (maxOverlap_of_allPairsOvLe (by rfl))
  · intro i
    exact maxOverlap_map_swapX i (maxOverlap_of_allPairsOvLe (by rfl))
  · rintro i j hij _ ⟨u0, hu0, rfl⟩ _ ⟨v0, hv0, rfl⟩
    have hu_end := (Bool.and_eq_true _ _ |>.mp hu0).1
    have hv_abx := (Bool.and_eq_true _ _ |>.mp hv0).2
    rw [ov_zero_of_endsWithX0_blocks hij hu_end hv_abx]
    exact Nat.zero_le 1

theorem greedySteps_post2_to_B4 (t : Nat) :
    ∃ M3, GreedySteps (concatMap post2_4 (List.range t)) M3 ∧ M3.Perm ((List.range t).map B4) := by
  have h := greedySteps_concatMap post2_4 (fun i => [B4 i]) 0
    (fun i s => ∃ s0, p4_p2_check s0 = true ∧ s = s0.map (swapX i))
    ?_ ?_ ?_ ?_ ?_ ?_ (List.range t) (List.nodup_range t)
  · rw [concatMap_singleton_eq_map] at h
    exact h
  · intro i
    have hl := localGreedySteps_map_swapX i 0 local_k4_phase3_0
    simpa [post2_4, B4_eq_map_swapX i] using hl
  · intro i s hs
    rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
    exact ⟨s0, List.all_eq_true.mp (by rfl : post2_4_0.all p4_p2_check = true) s0 hs0, rfl⟩
  · intro i s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact ⟨B4 0, by rfl, B4_eq_map_swapX i⟩
  · intro i
    exact maxOverlap_map_swapX i (maxOverlap_of_allPairsOvLe (by rfl))
  · intro i u hu v hv huv
    simp only [List.mem_singleton] at hu hv
    exact False.elim (huv (hu.trans hv.symm))
  · rintro i j hij _ ⟨u0, hu0, rfl⟩ _ ⟨v0, hv0, rfl⟩
    have hu_end := (Bool.and_eq_true _ _ |>.mp hu0).1
    have hv_abx := (Bool.and_eq_true _ _ |>.mp hv0).2
    rw [ov_zero_of_endsWithX0_blocks hij hu_end hv_abx]
    exact Nat.le_refl 0

theorem B4_length (i : Nat) : (B4 i).length = 23 := rfl

theorem B4_ends_X (i : Nat) : ∃ bp, B4 i = bp ++ [Sym.X i] := by
  refine ⟨rem4_a i ++ rem4_b i ++
    [Sym.B, Sym.A, Sym.X i, Sym.A, Sym.B, Sym.A, Sym.X i, Sym.A, Sym.X i, Sym.A], ?_⟩
  rfl

theorem B4_fresh (i j : Nat) (hne : i ≠ j) : Sym.X j ∉ B4 i := by
  intro hmem
  simp only [B4, rem4_a, rem4_b, rem4_c, List.append_assoc, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (try cases h)
  all_goals exact hne rfl

/-- Concatenating `B4 0, ..., B4 (t-1)` is `GreedyReachable` with exact length `23 * t`. -/
theorem greedy_B4_blocks (t : Nat) (ht : 1 ≤ t) :
    ∃ g : Str, GreedyReachable ((List.range t).map B4) g ∧ g.length = 23 * t := by
  cases t with
  | zero => omega
  | succ m =>
    have hrange : List.range (m + 1) = 0 :: (List.range m).map (· + 1) :=
      range_succ_eq_cons m
    rw [hrange, List.map_cons]
    have hnodup : ((List.range m).map (· + 1)).Nodup :=
      nodup_map_inj (fun _ _ h => Nat.succ.inj h) (List.nodup_range m)
    have hnot0 : ∀ j ∈ (List.range m).map (· + 1), Sym.X j ∉ B4 0 := by
      intro j hj
      rcases List.mem_map.mp hj with ⟨u, _, rfl⟩
      exact B4_fresh 0 (u + 1) (Nat.zero_ne_add_one u)
    have h0not : ∀ j ∈ (List.range m).map (· + 1), Sym.X 0 ∉ B4 j := by
      intro j hj
      rcases List.mem_map.mp hj with ⟨u, _, rfl⟩
      exact B4_fresh (u + 1) 0 (Nat.succ_ne_zero u)
    rcases greedy_concat_last_X B4 B4_ends_X B4_fresh ((List.range m).map (· + 1)) (B4 0) 0
        (B4_ends_X 0) hnot0 h0not hnodup with ⟨g, hreach, hlen⟩
    refine ⟨g, hreach, ?_⟩
    have htot : ∀ xs : List Nat, totalLength (xs.map B4) = 23 * xs.length := by
      intro xs
      induction xs with
      | nil => simp [totalLength]
      | cons a as ih => simp [totalLength, B4_length, ih, Nat.mul_succ, Nat.add_comm]
    rw [hlen, B4_length, htot, List.length_map, List.length_range]
    omega

/-- **Full End-to-End Greedy Reachability (`k = 4`)**:
    Starting directly from the raw `12 * t` distinct 4-mers `S4 t`, there exists a valid
    global-maximum-overlap greedy execution reaching a single superstring `g` of length `23 * t`. -/
theorem greedy_S4_full (t : Nat) (ht : 1 ≤ t) :
    ∃ g : Str, GreedyReachable (S4 t) g ∧ g.length = 23 * t := by
  rcases greedySteps_S4_to_mid4 t with ⟨M1, h1, hp1⟩
  rcases greedySteps_mid4_to_post2 t with ⟨M2, h2, hp2⟩
  rcases greedySteps_post2_to_B4 t with ⟨M3, h3, hp3⟩
  rcases greedy_B4_blocks t ht with ⟨g, h4, hglen⟩
  rcases greedySteps_of_perm h2 hp1.symm with ⟨M2', h2', hp2'⟩
  rcases greedySteps_of_perm h3 (hp2'.symm.trans hp2).symm with ⟨M3', h3', hp3'⟩
  rcases greedySteps_of_perm h4 (hp3'.symm.trans hp3).symm with ⟨Mend, h4', hp4'⟩
  have hsing : Mend = [g] := List.perm_singleton.mp hp4'.symm
  subst hsing
  exact ⟨g, greedySteps_trans h1 (greedySteps_trans h2' (greedySteps_trans h3' h4')), hglen⟩

/-- **End-to-End Asymptotic Lower Bound Theorem 1 (`k = 4`, `rho_4 ≥ 23/12`)**:
    For every rational threshold `p / q < 23 / 12` (`q > 0, 12 * p < 23 * q`),
    there exists `t ≥ 1` such that `S4 t` consists of `12 * t` pairwise distinct length-4 strings,
    `wOpt4 t` is a valid common superstring of `S4 t`, and there exists an end-to-end
    `GreedyReachable (S4 t) g` output satisfying `q * |g| > p * |wOpt4 t|`. -/
theorem rho4_ge_23_12 (p q : Nat) (_hq : 0 < q) (hlt : 12 * p < 23 * q) :
    ∃ (t : Nat) (g : Str),
      1 ≤ t ∧
      AllLen 4 (S4 t) ∧
      (S4 t).Nodup ∧
      CommonSuperstring (S4 t) (wOpt4 t) ∧
      GreedyReachable (S4 t) g ∧
      p * (wOpt4 t).length < q * g.length := by
  let t : Nat := 3 * p + 1
  have ht : 1 ≤ t := by omega
  rcases greedy_S4_full t ht with ⟨g, hreach, hglen⟩
  refine ⟨t, g, ht, S4_allLen t, S4_nodup t, wOpt4_commonSuperstring t, hreach, ?_⟩
  rw [wOpt4_length t, hglen]
  have hdiff : 1 ≤ 23 * q - 12 * p := by omega
  have hmul : t ≤ (23 * q - 12 * p) * t := by
    calc t = 1 * t := (Nat.one_mul t).symm
      _ ≤ (23 * q - 12 * p) * t := Nat.mul_le_mul_right t hdiff
  have hexp : (23 * q - 12 * p) * t = 23 * q * t - 12 * p * t := Nat.mul_sub_right_distrib _ _ _
  have hle : 12 * p * t ≤ 23 * q * t := Nat.mul_le_mul_right t (Nat.le_of_lt hlt)
  have h1 : p * (12 * t + 3) = 12 * p * t + 3 * p := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm p 12, Nat.mul_comm p 3]
  have h2 : q * (23 * t) = 23 * q * t := by
    rw [← Nat.mul_assoc, Nat.mul_comm q 23]
  rw [h1, h2]
  omega

end KSCS.K4
