/-!
# KSCS.Basic

Core formalization of the fixed-length Shortest Common Superstring (`k`-SCS) problem
and the Maximum-Overlap Greedy Superstring Algorithm (`GREEDY`), aligned with
Chukhin et al. (arXiv:2608.20018v2 / arXiv:2609.01365v2).

Built purely on Lean 4 `Init` (`v4.14.0`) with zero external dependencies and zero custom axioms.
-/

namespace KSCS

/-- Finite-parameterized alphabet: base symbols `A`, `B`, and block-indexed fresh symbols `X i`. -/
inductive Sym : Type where
  | A : Sym
  | B : Sym
  | X : Nat → Sym
  deriving DecidableEq, Repr

abbrev Str := List Sym

/-- Version-independent `concatMap` over `List`. -/
def concatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | a :: as => f a ++ concatMap f as

/-- Contiguous substring relation `u ⊑ w`. -/
def IsSubstring (u w : Str) : Prop :=
  ∃ p s : Str, w = p ++ u ++ s

/-- `CommonSuperstring S w` holds iff every string `s ∈ S` is a contiguous substring of `w`. -/
def CommonSuperstring (S : List Str) (w : Str) : Prop :=
  ∀ s ∈ S, IsSubstring s w

/-- `HasOverlap u v l` holds iff the length-`l` suffix of `u` equals the length-`l` prefix of `v`. -/
def HasOverlap (u v : Str) (l : Nat) : Prop :=
  l ≤ u.length ∧ l ≤ v.length ∧ u.drop (u.length - l) = v.take l

/-- Computable maximum overlap length helper searching downward from `n`. -/
def ovAux (u v : Str) : Nat → Nat
  | 0 => 0
  | l + 1 =>
    if u.drop (u.length - (l + 1)) == v.take (l + 1) then l + 1
    else ovAux u v l

/-- Maximum suffix-prefix overlap length `ov(u, v)` between two strings `u` and `v`. -/
def ov (u v : Str) : Nat :=
  ovAux u v (min u.length v.length)

/-- Overlap merge `u ⊙ v`. -/
def merge (u v : Str) : Str :=
  u ++ v.drop (ov u v)

/-- Exact single-element removal from a list (preserves exact multiset multiplicity). -/
inductive RemoveOne {α : Type} : α → List α → List α → Prop where
  | head (x : α) (xs : List α) : RemoveOne x (x :: xs) xs
  | tail (x y : α) {xs ys : List α} : RemoveOne x xs ys → RemoveOne x (y :: xs) (y :: ys)

/-- `MaxOverlap M m` states that every ordered pair of distinct strings in `M` has overlap ≤ `m`. -/
def MaxOverlap (M : List Str) (m : Nat) : Prop :=
  ∀ u ∈ M, ∀ v ∈ M, u ≠ v → ov u v ≤ m

/-- One valid step of the Greedy Superstring Algorithm:
    select two distinct elements `u ≠ v` in `M` whose overlap `ov u v` attains the global
    maximum overlap over all ordered pairs of distinct strings in `M`, remove one occurrence
    of `u` and one of `v`, and insert `merge u v`. -/
inductive GreedyStep : List Str → List Str → Prop where
  | mk {M M1 Mrest : List Str} {u v : Str} :
      RemoveOne u M M1 →
      RemoveOne v M1 Mrest →
      u ≠ v →
      MaxOverlap M (ov u v) →
      GreedyStep M (merge u v :: Mrest)

/-- Multi-step greedy reachability. -/
inductive GreedySteps : List Str → List Str → Prop where
  | refl (M : List Str) : GreedySteps M M
  | step {M M1 M2 : List Str} : GreedyStep M M1 → GreedySteps M1 M2 → GreedySteps M M2

/-- `GreedyReachable S g` means `g ∈ GREEDY(S)`. -/
def GreedyReachable (S : List Str) (g : Str) : Prop :=
  GreedySteps S [g]

/-- All strings in `S` have exact length `k`. -/
def AllLen (k : Nat) (S : List Str) : Prop :=
  ∀ s ∈ S, s.length = k

/-- Total character length of a list of strings. -/
def totalLength : List Str → Nat
  | [] => 0
  | s :: rest => s.length + totalLength rest

/-! ### Core Lemmas -/

theorem mem_concatMap {α β : Type} {f : α → List β} {xs : List α} {b : β} :
    b ∈ concatMap f xs ↔ ∃ a ∈ xs, b ∈ f a := by
  induction xs with
  | nil => simp [concatMap]
  | cons x xt ih =>
    simp [concatMap, List.mem_append, ih]

theorem concatMap_append {α β : Type} (f : α → List β) (xs ys : List α) :
    concatMap f (xs ++ ys) = concatMap f xs ++ concatMap f ys := by
  induction xs with
  | nil => simp [concatMap]
  | cons x xt ih => simp [concatMap, ih, List.append_assoc]

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xt, h => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj (List.nodup_cons.mp h).2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact (List.nodup_cons.mp h).1 (hinj y x hfy ▸ hy)

theorem range_succ_eq_cons (m : Nat) :
    List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
  induction m with
  | zero => rfl
  | succ n ih =>
    calc List.range (n + 2)
        = List.range (n + 1) ++ [n + 1] := List.range_succ (n + 1)
      _ = (0 :: (List.range n).map (· + 1)) ++ [n + 1] := by rw [ih]
      _ = 0 :: ((List.range n).map (· + 1) ++ [n + 1]) := List.cons_append _ _ _
      _ = 0 :: (List.range n ++ [n]).map (· + 1) := by rw [List.map_append]; rfl
      _ = 0 :: (List.range (n + 1)).map (· + 1) := by rw [← List.range_succ n]

theorem length_concatMap_const {α β : Type} (f : α → List β) (c : Nat)
    (h : ∀ a, (f a).length = c) : ∀ xs : List α, (concatMap f xs).length = c * xs.length
  | [] => by simp [concatMap]
  | x :: xt => by
    simp [concatMap, List.length_append, h x, length_concatMap_const f c h xt, Nat.mul_succ, Nat.add_comm]

theorem ovAux_le (u v : Str) : ∀ n, ovAux u v n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    unfold ovAux
    split
    · exact Nat.le_refl (n + 1)
    · exact Nat.le_trans (ovAux_le u v n) (Nat.le_succ n)

theorem ov_le_min (u v : Str) : ov u v ≤ min u.length v.length :=
  ovAux_le u v (min u.length v.length)

theorem ov_le_left (u v : Str) : ov u v ≤ u.length :=
  Nat.le_trans (ov_le_min u v) (Nat.min_le_left _ _)

theorem ov_le_right (u v : Str) : ov u v ≤ v.length :=
  Nat.le_trans (ov_le_min u v) (Nat.min_le_right _ _)

theorem ovAux_hasOverlap (u v : Str) :
    ∀ n, n ≤ min u.length v.length → HasOverlap u v (ovAux u v n)
  | 0, _ => by
    refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    simp [ovAux]
  | n + 1, hn => by
    unfold ovAux
    split
    · rename_i heq
      have hle1 : n + 1 ≤ u.length := Nat.le_trans hn (Nat.min_le_left _ _)
      have hle2 : n + 1 ≤ v.length := Nat.le_trans hn (Nat.min_le_right _ _)
      exact ⟨hle1, hle2, beq_iff_eq.mp heq⟩
    · exact ovAux_hasOverlap u v n (Nat.le_trans (Nat.le_succ n) hn)

theorem ov_hasOverlap (u v : Str) : HasOverlap u v (ov u v) :=
  ovAux_hasOverlap u v (min u.length v.length) (Nat.le_refl _)

theorem ovAux_max (u v : Str) :
    ∀ n l, l ≤ n → HasOverlap u v l → l ≤ ovAux u v n
  | 0, l, hl, _ => by
    have : l = 0 := Nat.le_zero.mp hl
    subst this
    exact Nat.zero_le _
  | n + 1, l, hl, hov => by
    unfold ovAux
    split
    · exact hl
    · rename_i hne
      cases Nat.eq_or_lt_of_le hl with
      | inl heq =>
        subst heq
        have hdrop : u.drop (u.length - (n + 1)) = v.take (n + 1) := hov.2.2
        exact False.elim (hne (beq_iff_eq.mpr hdrop))
      | inr hlt =>
        exact ovAux_max u v n l (Nat.lt_succ_iff.mp hlt) hov

theorem ov_max (u v : Str) (l : Nat) (h : HasOverlap u v l) : l ≤ ov u v := by
  have hle : l ≤ min u.length v.length := Nat.le_min.mpr ⟨h.1, h.2.1⟩
  exact ovAux_max u v (min u.length v.length) l hle h

theorem ov_eq_zero_of_no_pos (u v : Str)
    (h : ∀ l, 1 ≤ l → ¬ HasOverlap u v l) : ov u v = 0 := by
  cases h0 : ov u v with
  | zero => rfl
  | succ m =>
    exfalso
    have hov : HasOverlap u v (m + 1) := h0 ▸ ov_hasOverlap u v
    exact h (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hov

theorem ov_le_of_no_gt (u v : Str) (b : Nat)
    (h : ∀ l, b + 1 ≤ l → ¬ HasOverlap u v l) : ov u v ≤ b := by
  by_cases hle : ov u v ≤ b
  · exact hle
  · exfalso
    have hgt : b + 1 ≤ ov u v := Nat.gt_of_not_le hle
    exact h (ov u v) hgt (ov_hasOverlap u v)

/-- If `v` starts with symbol `c` and `c` does not occur anywhere in `u`, then `ov u v = 0`. -/
theorem ov_eq_zero_of_head_not_mem (u : Str) (c : Sym) (vt : Str)
    (hnot : c ∉ u) : ov u (c :: vt) = 0 := by
  apply ov_eq_zero_of_no_pos
  intro l hl hov
  cases l with
  | zero => omega
  | succ m =>
    have htake : (c :: vt).take (m + 1) = c :: vt.take m := rfl
    have hdrop : u.drop (u.length - (m + 1)) = c :: vt.take m := by
      rw [← htake]
      exact hov.2.2
    have hmem_drop : c ∈ u.drop (u.length - (m + 1)) := by
      rw [hdrop]
      exact List.mem_cons_self _ _
    exact hnot (List.mem_of_mem_drop hmem_drop)

/-- If `u` ends with symbol `c` and `c` does not occur anywhere in `v`, then `ov u v = 0`. -/
theorem ov_eq_zero_of_last_not_mem (up : Str) (c : Sym) (v : Str)
    (hnot : c ∉ v) : ov (up ++ [c]) v = 0 := by
  apply ov_eq_zero_of_no_pos
  intro l hl hov
  cases l with
  | zero => omega
  | succ m =>
    have hmem_drop : c ∈ (up ++ [c]).drop ((up ++ [c]).length - (m + 1)) := by
      have hlen : (up ++ [c]).length = up.length + 1 := by simp
      have hsub : (up ++ [c]).length - (m + 1) ≤ up.length := by omega
      rw [List.drop_append_of_le_length hsub]
      exact List.mem_append_right _ (List.mem_cons_self _ _)
    have hmem_take : c ∈ v.take (m + 1) := by
      rw [← hov.2.2]
      exact hmem_drop
    exact hnot (List.mem_of_mem_take hmem_take)

/-- If `u` and `v` share no contiguous substring of length `k`, then `ov u v ≤ k - 1`. -/
theorem ov_le_pred_of_disjoint_kmers (k : Nat) (hk : 1 ≤ k) (u v : Str)
    (hdisj : ∀ s : Str, s.length = k → IsSubstring s u → ¬ IsSubstring s v) :
    ov u v ≤ k - 1 := by
  apply ov_le_of_no_gt
  intro l hl hov
  have hk_le_l : k ≤ l := by omega
  have h1 : k ≤ u.length := Nat.le_trans hk_le_l hov.1
  have h2 : k ≤ v.length := Nat.le_trans hk_le_l hov.2.1
  let s : Str := v.take k
  have hs_len : s.length = k := by
    simp [s, List.length_take, Nat.min_eq_left h2]
  have hs_in_v : IsSubstring s v := by
    refine ⟨[], v.drop k, ?_⟩
    simp [s]
  have hs_in_u : IsSubstring s u := by
    have htake_eq : (v.take l).take k = v.take k := by
      rw [List.take_take, Nat.min_eq_left hk_le_l]
    have hprefix : (u.drop (u.length - l)).take k = s := by
      rw [hov.2.2, htake_eq]
    refine ⟨u.take (u.length - l), (u.drop (u.length - l)).drop k, ?_⟩
    have hsplit : u = u.take (u.length - l) ++ u.drop (u.length - l) :=
      (List.take_append_drop (u.length - l) u).symm
    have hsplit2 : u.drop (u.length - l) =
        (u.drop (u.length - l)).take k ++ (u.drop (u.length - l)).drop k :=
      (List.take_append_drop k _).symm
    rw [List.append_assoc, ← hprefix, ← hsplit2, ← hsplit]
  exact hdisj s hs_len hs_in_u hs_in_v

theorem merge_length (u v : Str) :
    (merge u v).length = u.length + v.length - ov u v := by
  unfold merge
  rw [List.length_append, List.length_drop]
  have hle : ov u v ≤ v.length := ov_le_right u v
  omega

theorem merge_zero (u v : Str) (h : ov u v = 0) : merge u v = u ++ v := by
  unfold merge
  rw [h]
  simp

theorem isSubstring_append_left (u w p : Str) (h : IsSubstring u w) :
    IsSubstring u (p ++ w) := by
  rcases h with ⟨p0, s0, hw⟩
  refine ⟨p ++ p0, s0, ?_⟩
  rw [hw]
  simp [List.append_assoc]

theorem isSubstring_append_right (u w s : Str) (h : IsSubstring u w) :
    IsSubstring u (w ++ s) := by
  rcases h with ⟨p0, s0, hw⟩
  refine ⟨p0, s0 ++ s, ?_⟩
  rw [hw]
  simp [List.append_assoc]

theorem greedySteps_trans {M1 M2 M3 : List Str}
    (h1 : GreedySteps M1 M2) (h2 : GreedySteps M2 M3) : GreedySteps M1 M3 := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact GreedySteps.step hs (ih h2)

theorem removeOne_append_right {α : Type} {x : α} {xs ys : List α} (zs : List α)
    (h : RemoveOne x xs ys) : RemoveOne x (xs ++ zs) (ys ++ zs) := by
  induction h with
  | head l => exact RemoveOne.head x (l ++ zs)
  | tail b _ ih => exact RemoveOne.tail x b ih

theorem removeOne_append_left {α : Type} {x : α} (ws : List α) {xs ys : List α}
    (h : RemoveOne x xs ys) : RemoveOne x (ws ++ xs) (ws ++ ys) := by
  induction ws with
  | nil => exact h
  | cons w wt ih => exact RemoveOne.tail x w ih

/-- General Zero-Overlap Concatenation Theorem (Head-Marker Version, used for `k = 5`):
    Given a block function `B : Nat → Str` where `B i` starts with `Sym.X i` and contains
    no `Sym.X j` for `j ≠ i`, left-to-right concatenation of `acc` followed by `idx.map B`
    is `GreedyReachable` with total length `acc.length + totalLength (idx.map B)`. -/
theorem greedy_concat_head_X (B : Nat → Str)
    (hhead : ∀ i, ∃ bt, B i = Sym.X i :: bt)
    (hfresh : ∀ i j, i ≠ j → Sym.X j ∉ B i) :
    ∀ (idx : List Nat) (acc : Str) (c : Nat),
      (∃ at_, acc = Sym.X c :: at_) →
      (∀ j ∈ idx, Sym.X j ∉ acc) →
      (∀ j ∈ idx, Sym.X c ∉ B j) →
      idx.Nodup →
      ∃ g : Str, GreedyReachable (acc :: idx.map B) g ∧
        g.length = acc.length + totalLength (idx.map B)
  | [], acc, _, _, _, _, _ =>
    ⟨acc, GreedySteps.refl [acc], by simp [totalLength]⟩
  | i :: rest, acc, c, ⟨at_, hacc⟩, hnotacc, hcnot, hnodup => by
    have hi_not_in_rest : i ∉ rest := (List.nodup_cons.mp hnodup).1
    have hnodup_rest : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hne : acc ≠ B i := by
      intro heq
      rcases hhead i with ⟨bt, hBi⟩
      have hmem : Sym.X i ∈ B i := by rw [hBi]; exact List.mem_cons_self _ _
      rw [← heq] at hmem
      exact hnotacc i (List.mem_cons_self _ _) hmem
    have hov0 : ov acc (B i) = 0 := by
      rcases hhead i with ⟨bt, hBi⟩
      rw [hBi]
      exact ov_eq_zero_of_head_not_mem acc (Sym.X i) bt (hnotacc i (List.mem_cons_self _ _))
    have hmax : MaxOverlap (acc :: (i :: rest).map B) (ov acc (B i)) := by
      rw [hov0]
      intro u hu v hv huv
      cases hu with
      | head =>
        cases hv with
        | head => exact False.elim (huv rfl)
        | tail _ hv' =>
          rcases List.mem_map.mp hv' with ⟨j, hj, rfl⟩
          rcases hhead j with ⟨bt, hBj⟩
          rw [hBj, ov_eq_zero_of_head_not_mem acc (Sym.X j) bt (hnotacc j hj)]
          exact Nat.le_refl 0
      | tail _ hu' =>
        rcases List.mem_map.mp hu' with ⟨j1, hj1, rfl⟩
        cases hv with
        | head =>
          rw [hacc, ov_eq_zero_of_head_not_mem (B j1) (Sym.X c) at_ (hcnot j1 hj1)]
          exact Nat.le_refl 0
        | tail _ hv' =>
          rcases List.mem_map.mp hv' with ⟨j2, hj2, rfl⟩
          have hjne : j1 ≠ j2 := fun heq => huv (by rw [heq])
          rcases hhead j2 with ⟨bt, hBj2⟩
          rw [hBj2, ov_eq_zero_of_head_not_mem (B j1) (Sym.X j2) bt (hfresh j1 j2 hjne)]
          exact Nat.le_refl 0
    have hstep : GreedyStep (acc :: B i :: rest.map B) (merge acc (B i) :: rest.map B) :=
      GreedyStep.mk (RemoveOne.head acc _) (RemoveOne.head (B i) _) hne hmax
    have hmerge : merge acc (B i) = acc ++ B i := merge_zero acc (B i) hov0
    have hacc' : ∃ at', merge acc (B i) = Sym.X c :: at' := by
      refine ⟨at_ ++ B i, ?_⟩
      rw [hmerge, hacc]
      rfl
    have hnotacc' : ∀ j ∈ rest, Sym.X j ∉ merge acc (B i) := by
      intro j hj hmem
      rw [hmerge, List.mem_append] at hmem
      cases hmem with
      | inl h1 => exact hnotacc j (List.mem_cons_of_mem _ hj) h1
      | inr h2 =>
        have hij : i ≠ j := fun heq => hi_not_in_rest (heq ▸ hj)
        exact hfresh i j hij h2
    have hcnot' : ∀ j ∈ rest, Sym.X c ∉ B j :=
      fun j hj => hcnot j (List.mem_cons_of_mem _ hj)
    rcases greedy_concat_head_X B hhead hfresh rest (merge acc (B i)) c hacc' hnotacc' hcnot' hnodup_rest with
      ⟨g, hreach, hlen⟩
    refine ⟨g, GreedySteps.step hstep hreach, ?_⟩
    rw [hlen, hmerge, List.length_append]
    simp [totalLength, Nat.add_assoc]

/-- General Zero-Overlap Concatenation Theorem (Last-Marker Version, used for `k = 4`):
    Given a block function `B : Nat → Str` where `B i` ends with `Sym.X i` and contains
    no `Sym.X j` for `j ≠ i`, left-to-right concatenation is `GreedyReachable` with exact
    total length. -/
theorem greedy_concat_last_X (B : Nat → Str)
    (hlast : ∀ i, ∃ bp, B i = bp ++ [Sym.X i])
    (hfresh : ∀ i j, i ≠ j → Sym.X j ∉ B i) :
    ∀ (idx : List Nat) (acc : Str) (c : Nat),
      (∃ ap, acc = ap ++ [Sym.X c]) →
      (∀ j ∈ idx, Sym.X j ∉ acc) →
      (∀ j ∈ idx, Sym.X c ∉ B j) →
      idx.Nodup →
      ∃ g : Str, GreedyReachable (acc :: idx.map B) g ∧
        g.length = acc.length + totalLength (idx.map B)
  | [], acc, _, _, _, _, _ =>
    ⟨acc, GreedySteps.refl [acc], by simp [totalLength]⟩
  | i :: rest, acc, c, ⟨ap, hacc⟩, hnotacc, hcnot, hnodup => by
    have hi_not_in_rest : i ∉ rest := (List.nodup_cons.mp hnodup).1
    have hnodup_rest : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hne : acc ≠ B i := by
      intro heq
      rcases hlast i with ⟨bp, hBi⟩
      have hmem : Sym.X i ∈ B i := by rw [hBi]; exact List.mem_append_right _ (List.mem_cons_self _ _)
      rw [← heq] at hmem
      exact hnotacc i (List.mem_cons_self _ _) hmem
    have hov0 : ov acc (B i) = 0 := by
      rw [hacc]
      exact ov_eq_zero_of_last_not_mem ap (Sym.X c) (B i) (hcnot i (List.mem_cons_self _ _))
    have hmax : MaxOverlap (acc :: (i :: rest).map B) (ov acc (B i)) := by
      rw [hov0]
      intro u hu v hv huv
      cases hu with
      | head =>
        cases hv with
        | head => exact False.elim (huv rfl)
        | tail _ hv' =>
          rcases List.mem_map.mp hv' with ⟨j, hj, rfl⟩
          rw [hacc, ov_eq_zero_of_last_not_mem ap (Sym.X c) (B j) (hcnot j hj)]
          exact Nat.le_refl 0
      | tail _ hu' =>
        rcases List.mem_map.mp hu' with ⟨j1, hj1, rfl⟩
        cases hv with
        | head =>
          rcases hlast j1 with ⟨bp, hBj1⟩
          rw [hBj1, ov_eq_zero_of_last_not_mem bp (Sym.X j1) acc (hnotacc j1 hj1)]
          exact Nat.le_refl 0
        | tail _ hv' =>
          rcases List.mem_map.mp hv' with ⟨j2, hj2, rfl⟩
          have hjne : j1 ≠ j2 := fun heq => huv (by rw [heq])
          rcases hlast j1 with ⟨bp, hBj1⟩
          rw [hBj1, ov_eq_zero_of_last_not_mem bp (Sym.X j1) (B j2) (hfresh j2 j1 hjne.symm)]
          exact Nat.le_refl 0
    have hstep : GreedyStep (acc :: B i :: rest.map B) (merge acc (B i) :: rest.map B) :=
      GreedyStep.mk (RemoveOne.head acc _) (RemoveOne.head (B i) _) hne hmax
    have hmerge : merge acc (B i) = acc ++ B i := merge_zero acc (B i) hov0
    rcases hlast i with ⟨bp, hBi⟩
    have hacc' : ∃ ap', merge acc (B i) = ap' ++ [Sym.X i] := by
      refine ⟨acc ++ bp, ?_⟩
      rw [hmerge, hBi, List.append_assoc]
    have hnotacc' : ∀ j ∈ rest, Sym.X j ∉ merge acc (B i) := by
      intro j hj hmem
      rw [hmerge, List.mem_append] at hmem
      cases hmem with
      | inl h1 => exact hnotacc j (List.mem_cons_of_mem _ hj) h1
      | inr h2 =>
        have hij : i ≠ j := fun heq => hi_not_in_rest (heq ▸ hj)
        exact hfresh i j hij h2
    have hcnot' : ∀ j ∈ rest, Sym.X i ∉ B j := by
      intro j hj
      have hij : j ≠ i := fun heq => hi_not_in_rest (heq ▸ hj)
      exact hfresh j i hij
    rcases greedy_concat_last_X B hlast hfresh rest (merge acc (B i)) i hacc' hnotacc' hcnot' hnodup_rest with
      ⟨g, hreach, hlen⟩
    refine ⟨g, GreedySteps.step hstep hreach, ?_⟩
    rw [hlen, hmerge, List.length_append]
    simp [totalLength, Nat.add_assoc]


/-! ### End-to-End Block-Lifting & Permutation Infrastructure -/

theorem list_take_map {α β : Type} (f : α → β) :
    ∀ (n : Nat) (xs : List α), (xs.map f).take n = (xs.take n).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xt => by
    simp only [List.map_cons, List.take_succ_cons]
    rw [list_take_map f n xt]

theorem list_drop_map {α β : Type} (f : α → β) :
    ∀ (n : Nat) (xs : List α), (xs.map f).drop n = (xs.drop n).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xt => by
    simp only [List.map_cons, List.drop_succ_cons]
    exact list_drop_map f n xt

theorem elem_eq_true_iff_mem {α : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ {xs : List α}, xs.elem x = true ↔ x ∈ xs
  | [] => by simp [List.elem]
  | y :: yt => by
    unfold List.elem
    cases hxy : (x == y) with
    | true =>
      have heq : x = y := beq_iff_eq.mp hxy
      subst heq
      simp
    | false =>
      have hne : x ≠ y := fun h => by rw [h, beq_self_eq_true] at hxy; cases hxy
      simp [hne, elem_eq_true_iff_mem]

theorem nodup_append_of_disjoint {α : Type} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ x ∈ xs, x ∉ ys) → (xs ++ ys).Nodup
  | [], _, _, hy, _ => hy
  | x :: xt, ys, hx, hy, hdisj => by
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, nodup_append_of_disjoint (List.nodup_cons.mp hx).2 hy (fun z hz => hdisj z (List.mem_cons_of_mem x hz))⟩
    intro hmem
    rw [List.mem_append] at hmem
    cases hmem with
    | inl h1 => exact (List.nodup_cons.mp hx).1 h1
    | inr h2 => exact hdisj x (List.mem_cons_self x xt) h2

/-- Involution swapping `Sym.X 0` and `Sym.X i` while fixing `A`, `B`, and all other `Sym.X n`. -/
def swapX (i : Nat) : Sym → Sym
  | Sym.A => Sym.A
  | Sym.B => Sym.B
  | Sym.X n => if n == 0 then Sym.X i else if n == i then Sym.X 0 else Sym.X n

theorem swapX_involutive (i : Nat) (c : Sym) : swapX i (swapX i c) = c := by
  cases c with
  | A => rfl
  | B => rfl
  | X n =>
    unfold swapX
    by_cases h0 : n = 0
    · subst h0
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    · by_cases hi : n = i
      · subst hi; simp [h0]
      · simp [h0, hi]

theorem swapX_inj (i : Nat) (a b : Sym) (h : swapX i a = swapX i b) : a = b := by
  have h2 := congrArg (swapX i) h
  rw [swapX_involutive, swapX_involutive] at h2
  exact h2

theorem list_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs ys : List α}, xs.map f = ys.map f → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | x :: xt, y :: yt, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hinj x y h.1, list_map_inj hinj h.2]

theorem hasOverlap_map_iff {f : Sym → Sym} (hinj : ∀ a b, f a = f b → a = b)
    (u v : Str) (l : Nat) :
    HasOverlap (u.map f) (v.map f) l ↔ HasOverlap u v l := by
  unfold HasOverlap
  simp only [List.length_map, list_drop_map, list_take_map]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, list_map_inj hinj h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, congrArg (List.map f) h3⟩

theorem ov_map_inj {f : Sym → Sym} (hinj : ∀ a b, f a = f b → a = b) (u v : Str) :
    ov (u.map f) (v.map f) = ov u v := by
  apply Nat.le_antisymm
  · exact ov_max u v (ov (u.map f) (v.map f))
      ((hasOverlap_map_iff hinj u v _).mp (ov_hasOverlap (u.map f) (v.map f)))
  · exact ov_max (u.map f) (v.map f) (ov u v)
      ((hasOverlap_map_iff hinj u v _).mpr (ov_hasOverlap u v))

theorem merge_map_inj {f : Sym → Sym} (hinj : ∀ a b, f a = f b → a = b) (u v : Str) :
    merge (u.map f) (v.map f) = (merge u v).map f := by
  unfold merge
  rw [ov_map_inj hinj u v, List.map_append, list_drop_map]

def isABX0 : Sym → Bool
  | Sym.A => true
  | Sym.B => true
  | Sym.X 0 => true
  | Sym.X _ => false

/-- Boolean checker verifying that a template string uses only `{A, B, X 0}`. -/
def onlyABX0 (s : Str) : Bool := s.all isABX0

theorem not_mem_X_of_onlyABX0 {i j : Nat} (hne : j ≠ i) {s0 : Str} (h : onlyABX0 s0 = true) :
    Sym.X j ∉ s0.map (swapX i) := by
  intro hmem
  rcases List.mem_map.mp hmem with ⟨c, hc, hce⟩
  have hc' : isABX0 c = true := List.all_eq_true.mp h c hc
  cases c with
  | A => cases hce
  | B => cases hce
  | X n =>
    cases n with
    | zero =>
      simp [swapX] at hce
      exact hne hce.symm
    | succ m =>
      simp [isABX0] at hc'

/-- Boolean checker verifying that every contiguous length-`k` window of `s` contains `x`. -/
def hasXInEveryWindow (k : Nat) (x : Sym) : Str → Bool
  | [] => true
  | c :: cs =>
    if (c :: cs).length < k then true
    else ((c :: cs).take k |>.elem x) && hasXInEveryWindow k x cs

theorem mem_of_hasXInEveryWindow_prefix {k : Nat} (hk : 1 ≤ k) {x : Sym} {u s suf : Str}
    (hwin : hasXInEveryWindow k x u = true) (hlen : s.length = k) (hu : u = s ++ suf) :
    x ∈ s := by
  cases u with
  | nil =>
    have : s.length + suf.length = 0 := by rw [← List.length_append, ← hu]; rfl
    omega
  | cons c cs =>
    have hge : ¬ ((c :: cs).length < k) := by
      have : (c :: cs).length = s.length + suf.length := by rw [hu, List.length_append]
      omega
    unfold hasXInEveryWindow at hwin
    rw [if_neg hge] at hwin
    have htake_elem : ((c :: cs).take k).elem x = true := (Bool.and_eq_true _ _ |>.mp hwin).1
    have htake_eq : (c :: cs).take k = s := by
      rw [hu, ← hlen, List.take_left]
    rw [htake_eq] at htake_elem
    exact elem_eq_true_iff_mem.mp htake_elem

theorem hasXInEveryWindow_of_lt {k : Nat} {x : Sym} :
    ∀ {u : Str}, u.length < k → hasXInEveryWindow k x u = true
  | [], _ => rfl
  | c :: cs, hlt => by
    unfold hasXInEveryWindow
    rw [if_pos hlt]

theorem hasXInEveryWindow_tail {k : Nat} {x : Sym} {c : Sym} {cs : Str}
    (h : hasXInEveryWindow k x (c :: cs) = true) : hasXInEveryWindow k x cs = true := by
  unfold hasXInEveryWindow at h
  by_cases hlt : (c :: cs).length < k
  · have hlt2 : cs.length < k := by simp at hlt; omega
    exact hasXInEveryWindow_of_lt hlt2
  · rw [if_neg hlt] at h
    exact (Bool.and_eq_true _ _ |>.mp h).2

theorem hasXInEveryWindow_drop {k : Nat} {x : Sym} :
    ∀ (p rest : Str), hasXInEveryWindow k x (p ++ rest) = true → hasXInEveryWindow k x rest = true
  | [], _, h => h
  | _ :: pt, rest, h => hasXInEveryWindow_drop pt rest (hasXInEveryWindow_tail h)

theorem mem_of_isSubstring_of_hasXInEveryWindow {k : Nat} (hk : 1 ≤ k) {x : Sym} {u s : Str}
    (hwin : hasXInEveryWindow k x u = true) (hlen : s.length = k) (hsub : IsSubstring s u) :
    x ∈ s := by
  rcases hsub with ⟨p, suf, rfl⟩
  have h1 : hasXInEveryWindow k x (s ++ suf) = true := by
    rw [List.append_assoc] at hwin
    exact hasXInEveryWindow_drop p (s ++ suf) hwin
  exact mem_of_hasXInEveryWindow_prefix hk h1 hlen rfl

theorem hasXInEveryWindow_map_swapX (k i : Nat) :
    ∀ (u : Str), hasXInEveryWindow k (Sym.X 0) u = true →
      hasXInEveryWindow k (Sym.X i) (u.map (swapX i)) = true
  | [], _ => rfl
  | c :: cs, h => by
    unfold hasXInEveryWindow at h ⊢
    simp only [List.map_cons, List.length_cons, List.length_map] at h ⊢
    split at h
    · rename_i hlt
      rw [if_pos hlt]
    · rename_i hge
      rw [if_neg hge]
      have h1 := (Bool.and_eq_true _ _ |>.mp h).1
      have h2 := (Bool.and_eq_true _ _ |>.mp h).2
      rw [Bool.and_eq_true]
      refine ⟨?_, hasXInEveryWindow_map_swapX k i cs h2⟩
      have hmem : Sym.X 0 ∈ (c :: cs).take k := elem_eq_true_iff_mem.mp h1
      have hmem_map : swapX i (Sym.X 0) ∈ ((c :: cs).take k).map (swapX i) :=
        List.mem_map_of_mem (swapX i) hmem
      have hswap0 : swapX i (Sym.X 0) = Sym.X i := by simp [swapX]
      rw [hswap0, ← list_take_map] at hmem_map
      exact elem_eq_true_iff_mem.mpr hmem_map

theorem ov_le_pred_of_template_blocks {k i j : Nat} (hk : 1 ≤ k) (hne : i ≠ j)
    {u0 v0 : Str} (hu : hasXInEveryWindow k (Sym.X 0) u0 = true) (hv : onlyABX0 v0 = true) :
    ov (u0.map (swapX i)) (v0.map (swapX j)) ≤ k - 1 := by
  apply ov_le_pred_of_disjoint_kmers k hk
  intro s hlen hsub_u hsub_v
  have hwin_i : hasXInEveryWindow k (Sym.X i) (u0.map (swapX i)) = true :=
    hasXInEveryWindow_map_swapX k i u0 hu
  have hmem_s : Sym.X i ∈ s := mem_of_isSubstring_of_hasXInEveryWindow hk hwin_i hlen hsub_u
  rcases hsub_v with ⟨p, suf, hv_eq⟩
  have hmem_v : Sym.X i ∈ v0.map (swapX j) := by
    rw [hv_eq]
    exact List.mem_append_left suf (List.mem_append_right p hmem_s)
  exact not_mem_X_of_onlyABX0 hne hv hmem_v

/-- Computable checker for `MaxOverlap M m` (verified by pure kernel reduction `rfl`). -/
def allPairsOvLe (M : List Str) (m : Nat) : Bool :=
  M.all (fun u => M.all (fun v => if u == v then true else Nat.ble (ov u v) m))

theorem maxOverlap_of_allPairsOvLe {M : List Str} {m : Nat}
    (h : allPairsOvLe M m = true) : MaxOverlap M m := by
  intro u hu v hv huv
  have h1 := List.all_eq_true.mp h u hu
  have h2 := List.all_eq_true.mp h1 v hv
  have hneq : (u == v) = false := by
    cases hb : (u == v) with
    | false => rfl
    | true => exact False.elim (huv (beq_iff_eq.mp hb))
  rw [hneq] at h2
  exact Nat.le_of_ble_eq_true h2

theorem maxOverlap_map_swapX (i : Nat) {M0 : List Str} {m : Nat}
    (h : MaxOverlap M0 m) : MaxOverlap (M0.map (List.map (swapX i))) m := by
  intro u hu v hv huv
  rcases List.mem_map.mp hu with ⟨u0, hu0, rfl⟩
  rcases List.mem_map.mp hv with ⟨v0, hv0, rfl⟩
  have huv0 : u0 ≠ v0 := fun heq => huv (by rw [heq])
  rw [ov_map_inj (swapX_inj i)]
  exact h u0 hu0 v0 hv0 huv0

/-! ### Permutation Invariance of `RemoveOne`, `GreedyStep`, and `GreedySteps` -/

theorem removeOne_perm {α : Type} {x : α} {xs ys : List α} (h : RemoveOne x xs ys) :
    xs.Perm (x :: ys) := by
  induction h with
  | head xs => exact List.Perm.refl _
  | tail y _ ih =>
    exact (List.Perm.cons y ih).trans (List.Perm.swap x y _)

theorem exists_removeOne_of_mem {α : Type} {x : α} :
    ∀ {xs : List α}, x ∈ xs → ∃ ys, RemoveOne x xs ys
  | [], h => by cases h
  | y :: yt, h => by
    cases h with
    | head => exact ⟨yt, RemoveOne.head x yt⟩
    | tail _ hmem =>
      rcases exists_removeOne_of_mem hmem with ⟨ys, hrem⟩
      exact ⟨y :: ys, RemoveOne.tail x y hrem⟩

theorem removeOne_of_perm {α : Type} {x : α} {xs ys xs' : List α}
    (h : RemoveOne x xs ys) (hp : xs.Perm xs') :
    ∃ ys', RemoveOne x xs' ys' ∧ ys.Perm ys' := by
  have hx_xs : x ∈ xs := (removeOne_perm h).mem_iff.mpr (List.mem_cons_self _ _)
  have hx_xs' : x ∈ xs' := hp.mem_iff.mp hx_xs
  rcases exists_removeOne_of_mem hx_xs' with ⟨ys', h'⟩
  have hcons : (x :: ys).Perm (x :: ys') :=
    ((removeOne_perm h).symm.trans hp).trans (removeOne_perm h')
  exact ⟨ys', h', (List.perm_cons x).mp hcons⟩

theorem maxOverlap_of_perm {M M' : List Str} {m : Nat}
    (hp : M.Perm M') (h : MaxOverlap M m) : MaxOverlap M' m := by
  intro u hu v hv huv
  exact h u (hp.mem_iff.mpr hu) v (hp.mem_iff.mpr hv) huv

theorem greedyStep_of_perm {M1 M2 M1' : List Str}
    (hs : GreedyStep M1 M2) (hp : M1.Perm M1') :
    ∃ M2', GreedyStep M1' M2' ∧ M2.Perm M2' := by
  cases hs with
  | mk hrem1 hrem2 hne hmax =>
    rcases removeOne_of_perm hrem1 hp with ⟨M1a, hrem1', hp1⟩
    rcases removeOne_of_perm hrem2 hp1 with ⟨Mrest', hrem2', hp2⟩
    refine ⟨_, GreedyStep.mk hrem1' hrem2' hne (maxOverlap_of_perm hp hmax), ?_⟩
    exact List.Perm.cons _ hp2

theorem greedySteps_of_perm {M1 M2 M1' : List Str}
    (hs : GreedySteps M1 M2) (hp : M1.Perm M1') :
    ∃ M2', GreedySteps M1' M2' ∧ M2.Perm M2' := by
  induction hs generalizing M1' with
  | refl _ => exact ⟨M1', GreedySteps.refl M1', hp⟩
  | step hstep _ ih =>
    rcases greedyStep_of_perm hstep hp with ⟨M2', hstep', hp2⟩
    rcases ih hp2 with ⟨M3', hsteps', hp3⟩
    exact ⟨M3', GreedySteps.step hstep' hsteps', hp3⟩

/-- Local greedy reduction inside a single block, tracking an invariant `P` and minimum overlap `m`. -/
inductive LocalGreedySteps (m : Nat) (P : Str → Prop) : List Str → List Str → Prop where
  | refl (M : List Str) : LocalGreedySteps m P M M
  | step {M M1 Mrest M' : List Str} {u v : Str} :
      RemoveOne u M M1 →
      RemoveOne v M1 Mrest →
      u ≠ v →
      m ≤ ov u v →
      MaxOverlap M (ov u v) →
      (∀ s ∈ M, P s) →
      LocalGreedySteps m P (merge u v :: Mrest) M' →
      LocalGreedySteps m P M M'

theorem removeOne_map {α β : Type} (f : α → β) {x : α} {xs ys : List α}
    (h : RemoveOne x xs ys) : RemoveOne (f x) (xs.map f) (ys.map f) := by
  induction h with
  | head xs => exact RemoveOne.head (f x) (xs.map f)
  | tail y _ ih => exact RemoveOne.tail (f x) (f y) ih

theorem localGreedySteps_map_swapX (i m : Nat) {P0 : Str → Prop} {M0 G0 : List Str}
    (h : LocalGreedySteps m P0 M0 G0) :
    LocalGreedySteps m (fun s => ∃ s0, P0 s0 ∧ s = s0.map (swapX i))
      (M0.map (List.map (swapX i))) (G0.map (List.map (swapX i))) := by
  induction h with
  | refl _ => exact LocalGreedySteps.refl _
  | @step M M1 Mrest M' u v hrem1 hrem2 hne hov hmax hP _ ih =>
    have hrem1' := removeOne_map (List.map (swapX i)) hrem1
    have hrem2' := removeOne_map (List.map (swapX i)) hrem2
    have hne' : u.map (swapX i) ≠ v.map (swapX i) :=
      fun heq => hne (list_map_inj (swapX_inj i) heq)
    have hov' : m ≤ ov (u.map (swapX i)) (v.map (swapX i)) := by
      rw [ov_map_inj (swapX_inj i)]; exact hov
    have hmax' : MaxOverlap (M.map (List.map (swapX i))) (ov (u.map (swapX i)) (v.map (swapX i))) := by
      rw [ov_map_inj (swapX_inj i)]
      exact maxOverlap_map_swapX i hmax
    have hP' : ∀ s ∈ M.map (List.map (swapX i)), ∃ s0, P0 s0 ∧ s = s0.map (swapX i) := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
      exact ⟨s0, hP s0 hs0, rfl⟩
    rw [List.map_cons, ← merge_map_inj (swapX_inj i)] at ih
    exact LocalGreedySteps.step hrem1' hrem2' hne' hov' hmax' hP' ih

theorem localGreedySteps_append_right {m : Nat} {P : Str → Prop} {M M' R : List Str}
    (hloc : LocalGreedySteps m P M M')
    (hcross : ∀ u, P u → ∀ v ∈ R, ov u v ≤ m ∧ ov v u ≤ m)
    (hR : MaxOverlap R m) :
    GreedySteps (M ++ R) (M' ++ R) := by
  induction hloc with
  | refl _ => exact GreedySteps.refl _
  | @step M M1 Mrest M' u v hrem1 hrem2 hne hov hmax hP _ ih =>
    have hrem1' : RemoveOne u (M ++ R) (M1 ++ R) := removeOne_append_right R hrem1
    have hrem2' : RemoveOne v (M1 ++ R) (Mrest ++ R) := removeOne_append_right R hrem2
    have hmax' : MaxOverlap (M ++ R) (ov u v) := by
      intro a ha b hb hab
      rw [List.mem_append] at ha hb
      cases ha with
      | inl haM =>
        cases hb with
        | inl hbM => exact hmax a haM b hbM hab
        | inr hbR => exact Nat.le_trans (hcross a (hP a haM) b hbR).1 hov
      | inr haR =>
        cases hb with
        | inl hbM => exact Nat.le_trans (hcross b (hP b hbM) a haR).2 hov
        | inr hbR => exact Nat.le_trans (hR a haR b hbR hab) hov
    have hstep : GreedyStep (M ++ R) ((merge u v :: Mrest) ++ R) :=
      GreedyStep.mk hrem1' hrem2' hne hmax'
    exact GreedySteps.step hstep ih

theorem greedySteps_concatMap_aux (F G : Nat → List Str) (m : Nat) (P : Nat → Str → Prop)
    (hloc : ∀ i, LocalGreedySteps m (P i) (F i) (G i))
    (hPF : ∀ i, ∀ s ∈ F i, P i s)
    (hPG : ∀ i, ∀ s ∈ G i, P i s)
    (hMaxF : ∀ i, MaxOverlap (F i) m)
    (hMaxG : ∀ i, MaxOverlap (G i) m)
    (hcross : ∀ i j, i ≠ j → ∀ u, P i u → ∀ v, P j v → ov u v ≤ m) :
    ∀ (xs : List Nat) (Ext : List Str),
      xs.Nodup →
      MaxOverlap Ext m →
      (∀ i ∈ xs, ∀ u, P i u → ∀ v ∈ Ext, ov u v ≤ m ∧ ov v u ≤ m) →
      ∃ M_end, GreedySteps (concatMap F xs ++ Ext) M_end ∧ M_end.Perm (concatMap G xs ++ Ext)
  | [], Ext, _, _, _ => ⟨Ext, GreedySteps.refl Ext, List.Perm.refl Ext⟩
  | i :: rest, Ext, hnodup, hMaxExt, hExtCross => by
    have hi_notin : i ∉ rest := (List.nodup_cons.mp hnodup).1
    have hnodup_rest : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hMaxRestExt : MaxOverlap (concatMap F rest ++ Ext) m := by
      intro a ha b hb hab
      rw [List.mem_append] at ha hb
      cases ha with
      | inl haF =>
        rcases mem_concatMap.mp haF with ⟨j1, hj1, ha1⟩
        cases hb with
        | inl hbF =>
          rcases mem_concatMap.mp hbF with ⟨j2, hj2, hb2⟩
          by_cases heq : j1 = j2
          · subst heq; exact hMaxF j1 a ha1 b hb2 hab
          · exact hcross j1 j2 heq a (hPF j1 a ha1) b (hPF j2 b hb2)
        | inr hbE =>
          exact (hExtCross j1 (List.mem_cons_of_mem i hj1) a (hPF j1 a ha1) b hbE).1
      | inr haE =>
        cases hb with
        | inl hbF =>
          rcases mem_concatMap.mp hbF with ⟨j2, hj2, hb2⟩
          exact (hExtCross j2 (List.mem_cons_of_mem i hj2) b (hPF j2 b hb2) a haE).2
        | inr hbE => exact hMaxExt a haE b hbE hab
    have hCrossI : ∀ u, P i u → ∀ v ∈ concatMap F rest ++ Ext, ov u v ≤ m ∧ ov v u ≤ m := by
      intro u hu v hv
      rw [List.mem_append] at hv
      cases hv with
      | inl hvF =>
        rcases mem_concatMap.mp hvF with ⟨j, hj, hvj⟩
        have hij : i ≠ j := fun heq => hi_notin (heq ▸ hj)
        exact ⟨hcross i j hij u hu v (hPF j v hvj), hcross j i hij.symm v (hPF j v hvj) u hu⟩
      | inr hvE =>
        exact hExtCross i (List.mem_cons_self i rest) u hu v hvE
    have hstep1 : GreedySteps (F i ++ (concatMap F rest ++ Ext)) (G i ++ (concatMap F rest ++ Ext)) :=
      localGreedySteps_append_right (hloc i) hCrossI hMaxRestExt
    have hMaxGiExt : MaxOverlap (G i ++ Ext) m := by
      intro a ha b hb hab
      rw [List.mem_append] at ha hb
      cases ha with
      | inl haG =>
        cases hb with
        | inl hbG => exact hMaxG i a haG b hbG hab
        | inr hbE => exact (hExtCross i (List.mem_cons_self i rest) a (hPG i a haG) b hbE).1
      | inr haE =>
        cases hb with
        | inl hbG => exact (hExtCross i (List.mem_cons_self i rest) b (hPG i b hbG) a haE).2
        | inr hbE => exact hMaxExt a haE b hbE hab
    have hCrossRest : ∀ j ∈ rest, ∀ u, P j u → ∀ v ∈ G i ++ Ext, ov u v ≤ m ∧ ov v u ≤ m := by
      intro j hj u hu v hv
      rw [List.mem_append] at hv
      cases hv with
      | inl hvG =>
        have hji : j ≠ i := fun heq => hi_notin (heq ▸ hj)
        exact ⟨hcross j i hji u hu v (hPG i v hvG), hcross i j hji.symm v (hPG i v hvG) u hu⟩
      | inr hvE =>
        exact hExtCross j (List.mem_cons_of_mem i hj) u hu v hvE
    rcases greedySteps_concatMap_aux F G m P hloc hPF hPG hMaxF hMaxG hcross
        rest (G i ++ Ext) hnodup_rest hMaxGiExt hCrossRest with ⟨M_rest, hsteps_rest, hperm_rest⟩
    have hperm_mid : (concatMap F rest ++ (G i ++ Ext)).Perm (G i ++ (concatMap F rest ++ Ext)) := by
      have hp1 : (concatMap F rest ++ (G i ++ Ext)).Perm ((concatMap F rest ++ G i) ++ Ext) := by
        rw [List.append_assoc]
      have hp2 : ((concatMap F rest ++ G i) ++ Ext).Perm ((G i ++ concatMap F rest) ++ Ext) :=
        List.Perm.append_right Ext List.perm_append_comm
      have hp3 : ((G i ++ concatMap F rest) ++ Ext).Perm (G i ++ (concatMap F rest ++ Ext)) := by
        rw [List.append_assoc]
      exact (hp1.trans hp2).trans hp3
    rcases greedySteps_of_perm hsteps_rest hperm_mid with ⟨M_end, hsteps2, hperm2⟩
    refine ⟨M_end, ?_, ?_⟩
    · simp only [concatMap, List.append_assoc]
      exact greedySteps_trans hstep1 hsteps2
    · have hperm_final : (concatMap G rest ++ (G i ++ Ext)).Perm ((G i ++ concatMap G rest) ++ Ext) := by
        have hp1 : (concatMap G rest ++ (G i ++ Ext)).Perm ((concatMap G rest ++ G i) ++ Ext) := by
          rw [List.append_assoc]
        have hp2 : ((concatMap G rest ++ G i) ++ Ext).Perm ((G i ++ concatMap G rest) ++ Ext) :=
          List.Perm.append_right Ext List.perm_append_comm
        exact hp1.trans hp2
      simp only [concatMap]
      exact (hperm2.symm.trans hperm_rest).trans hperm_final

theorem greedySteps_concatMap (F G : Nat → List Str) (m : Nat) (P : Nat → Str → Prop)
    (hloc : ∀ i, LocalGreedySteps m (P i) (F i) (G i))
    (hPF : ∀ i, ∀ s ∈ F i, P i s)
    (hPG : ∀ i, ∀ s ∈ G i, P i s)
    (hMaxF : ∀ i, MaxOverlap (F i) m)
    (hMaxG : ∀ i, MaxOverlap (G i) m)
    (hcross : ∀ i j, i ≠ j → ∀ u, P i u → ∀ v, P j v → ov u v ≤ m)
    (xs : List Nat) (hnodup : xs.Nodup) :
    ∃ M_end, GreedySteps (concatMap F xs) M_end ∧ M_end.Perm (concatMap G xs) := by
  have h := greedySteps_concatMap_aux F G m P hloc hPF hPG hMaxF hMaxG hcross xs [] hnodup
    (fun _ hu => by cases hu) (fun _ _ _ _ _ hv => by cases hv)
  simpa using h

theorem nodup_concatMap_of_disjoint {α β : Type} (f : α → List β)
    (hloc : ∀ a, (f a).Nodup)
    (hdisj : ∀ a b, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    ∀ {xs : List α}, xs.Nodup → (concatMap f xs).Nodup
  | [], _ => List.nodup_nil
  | a :: at_, h => by
    have ha_notin : a ∉ at_ := (List.nodup_cons.mp h).1
    have hnodup_at : at_.Nodup := (List.nodup_cons.mp h).2
    simp only [concatMap]
    refine nodup_append_of_disjoint (hloc a) (nodup_concatMap_of_disjoint f hloc hdisj hnodup_at) ?_
    intro x hxa hxb
    rcases mem_concatMap.mp hxb with ⟨b, hb, hxb'⟩
    have hab : a ≠ b := fun h' => ha_notin (h' ▸ hb)
    exact hdisj a b hab x hxa hxb'


/-! ### Kernel-Checked Local Trace & Distinctness Validators (Pure `rfl`) -/

def removeAt? {α : Type} : Nat → List α → Option (α × List α)
  | _, [] => none
  | 0, x :: xs => some (x, xs)
  | n + 1, x :: xs =>
    match removeAt? n xs with
    | none => none
    | some (y, ys) => some (y, x :: ys)

theorem removeAt?_sound {α : Type} :
    ∀ {n : Nat} {xs : List α} {x : α} {ys : List α},
      removeAt? n xs = some (x, ys) → RemoveOne x xs ys
  | _, [], _, _, h => by simp [removeAt?] at h
  | 0, a :: as, x, ys, h => by
    simp only [removeAt?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact RemoveOne.head a as
  | n + 1, a :: as, x, ys, h => by
    unfold removeAt? at h
    cases hrec : removeAt? n as with
    | none => rw [hrec] at h; cases h
    | some p =>
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact RemoveOne.tail p.1 a (removeAt?_sound hrec)

def checkLocalTrace (m : Nat) (pCheck : Str → Bool) :
    List Str → List (Nat × Nat) → List Str → Bool
  | cur, [], target => cur == target
  | cur, (i1, i2) :: rest, target =>
    match removeAt? i1 cur with
    | none => false
    | some (u, m1) =>
      match removeAt? i2 m1 with
      | none => false
      | some (v, mrest) =>
        (u != v) && Nat.ble m (ov u v) && allPairsOvLe cur (ov u v) &&
        cur.all pCheck &&
        checkLocalTrace m pCheck (merge u v :: mrest) rest target

theorem localGreedySteps_of_checkLocalTrace {m : Nat} {pCheck : Str → Bool} :
    ∀ {trace : List (Nat × Nat)} {cur target : List Str},
      checkLocalTrace m pCheck cur trace target = true →
      LocalGreedySteps m (fun s => pCheck s = true) cur target
  | [], cur, target, h => by
    unfold checkLocalTrace at h
    have heq : cur = target := beq_iff_eq.mp h
    subst heq
    exact LocalGreedySteps.refl cur
  | (i1, i2) :: rest, cur, target, h => by
    unfold checkLocalTrace at h
    cases hr1 : removeAt? i1 cur with
    | none => rw [hr1] at h; cases h
    | some p1 =>
      rw [hr1] at h
      dsimp only at h
      cases hr2 : removeAt? i2 p1.2 with
      | none => rw [hr2] at h; cases h
      | some p2 =>
        rw [hr2] at h
        dsimp only at h
        have h12 := Bool.and_eq_true _ _ |>.mp h
        have hrest := h12.2
        have h34 := Bool.and_eq_true _ _ |>.mp h12.1
        have hP := h34.2
        have h56 := Bool.and_eq_true _ _ |>.mp h34.1
        have hmax := h56.2
        have h78 := Bool.and_eq_true _ _ |>.mp h56.1
        have hne : p1.1 ≠ p2.1 := by
          intro heq
          have hb := h78.1
          simp [bne, heq] at hb
        have hov : m ≤ ov p1.1 p2.1 := Nat.le_of_ble_eq_true h78.2
        have hP' : ∀ s ∈ cur, pCheck s = true := fun s hs => List.all_eq_true.mp hP s hs
        exact LocalGreedySteps.step (removeAt?_sound hr1) (removeAt?_sound hr2) hne hov
          (maxOverlap_of_allPairsOvLe hmax) hP'
          (localGreedySteps_of_checkLocalTrace hrest)

def allDistinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && allDistinct xs

theorem nodup_of_allDistinct {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, allDistinct xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    unfold allDistinct at h
    have h1 := (Bool.and_eq_true _ _ |>.mp h).1
    have h2 := (Bool.and_eq_true _ _ |>.mp h).2
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_allDistinct h2⟩
    intro hmem
    have helem : xs.elem x = true := elem_eq_true_iff_mem.mpr hmem
    rw [helem] at h1
    cases h1

theorem concatMap_singleton_eq_map {α β : Type} (f : α → β) :
    ∀ (xs : List α), concatMap (fun i => [f i]) xs = xs.map f
  | [] => rfl
  | x :: xt => by
    simp only [concatMap, List.map_cons, List.singleton_append]
    rw [concatMap_singleton_eq_map f xt]


def startsWithX0 : Str → Bool
  | Sym.X 0 :: _ => true
  | _ => false

def endsWithX0 (s : Str) : Bool :=
  match s.reverse with
  | Sym.X 0 :: _ => true
  | _ => false

theorem exists_cons_of_startsWithX0 {s0 : Str} (h : startsWithX0 s0 = true) :
    ∃ t0, s0 = Sym.X 0 :: t0 := by
  cases s0 with
  | nil => cases h
  | cons c cs =>
    cases c with
    | A => cases h
    | B => cases h
    | X n =>
      cases n with
      | zero => exact ⟨cs, rfl⟩
      | succ _ => cases h

theorem exists_append_of_endsWithX0 {s0 : Str} (h : endsWithX0 s0 = true) :
    ∃ p0, s0 = p0 ++ [Sym.X 0] := by
  unfold endsWithX0 at h
  cases hr : s0.reverse with
  | nil => rw [hr] at h; cases h
  | cons c cs =>
    rw [hr] at h
    cases c with
    | A => cases h
    | B => cases h
    | X n =>
      cases n with
      | zero =>
        refine ⟨cs.reverse, ?_⟩
        have h1 : s0.reverse.reverse = (Sym.X 0 :: cs).reverse := congrArg List.reverse hr
        rw [List.reverse_reverse, List.reverse_cons] at h1
        exact h1
      | succ _ => cases h

theorem ov_zero_of_endsWithX0_blocks {i j : Nat} (hne : i ≠ j)
    {u0 v0 : Str} (hu : endsWithX0 u0 = true) (hv : onlyABX0 v0 = true) :
    ov (u0.map (swapX i)) (v0.map (swapX j)) = 0 := by
  rcases exists_append_of_endsWithX0 hu with ⟨p0, rfl⟩
  rw [List.map_append]
  have hswap0 : [Sym.X 0].map (swapX i) = [Sym.X i] := by simp [swapX]
  rw [hswap0]
  exact ov_eq_zero_of_last_not_mem (p0.map (swapX i)) (Sym.X i) (v0.map (swapX j))
    (not_mem_X_of_onlyABX0 hne hv)

theorem ov_zero_of_startsWithX0_blocks {i j : Nat} (hne : i ≠ j)
    {u0 v0 : Str} (hu : onlyABX0 u0 = true) (hv : startsWithX0 v0 = true) :
    ov (u0.map (swapX i)) (v0.map (swapX j)) = 0 := by
  rcases exists_cons_of_startsWithX0 hv with ⟨t0, rfl⟩
  rw [List.map_cons]
  have hswap0 : swapX j (Sym.X 0) = Sym.X j := by simp [swapX]
  rw [hswap0]
  exact ov_eq_zero_of_head_not_mem (u0.map (swapX i)) (Sym.X j) (t0.map (swapX j))
    (not_mem_X_of_onlyABX0 hne.symm hu)

end KSCS
