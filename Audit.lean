import KSCS.Basic
import KSCS.TheoremK4
import KSCS.TheoremK5

/-!
# Audit.lean

Machine-checked signature and dependency audit for fixed-length `k`-SCS Greedy lower bounds.
Run via: `lake env lean -DwarningAsError=true Audit.lean`

Expected dependency output: ONLY Lean 4 standard kernel foundations
(`propext`, `Quot.sound`, optionally `Classical.choice`).
-/

#check @KSCS.ov_hasOverlap
#check @KSCS.ov_max
#check @KSCS.ov_le_pred_of_disjoint_kmers
#check @KSCS.greedy_concat_last_X
#check @KSCS.greedy_concat_head_X
#check @KSCS.greedySteps_concatMap

#check @KSCS.K4.S4_allLen
#check @KSCS.K4.S4_length
#check @KSCS.K4.S4_nodup
#check @KSCS.K4.wOpt4_length
#check @KSCS.K4.wOpt4_commonSuperstring
#check @KSCS.K4.greedy_B4_blocks
#check @KSCS.K4.greedy_S4_full
#check @KSCS.K4.rho4_ge_23_12

#check @KSCS.K5.S5_allLen
#check @KSCS.K5.S5_length
#check @KSCS.K5.S5_nodup
#check @KSCS.K5.wOpt5_length
#check @KSCS.K5.wOpt5_commonSuperstring
#check @KSCS.K5.greedy_B5_blocks
#check @KSCS.K5.greedy_S5_full
#check @KSCS.K5.rho5_ge_39_20

#print axioms KSCS.ov_hasOverlap
#print axioms KSCS.ov_max
#print axioms KSCS.ov_le_pred_of_disjoint_kmers
#print axioms KSCS.K4.S4_nodup
#print axioms KSCS.K4.wOpt4_commonSuperstring
#print axioms KSCS.K4.greedy_B4_blocks
#print axioms KSCS.K4.greedy_S4_full
#print axioms KSCS.K4.rho4_ge_23_12
#print axioms KSCS.K5.S5_nodup
#print axioms KSCS.K5.wOpt5_commonSuperstring
#print axioms KSCS.K5.greedy_B5_blocks
#print axioms KSCS.K5.greedy_S5_full
#print axioms KSCS.K5.rho5_ge_39_20
