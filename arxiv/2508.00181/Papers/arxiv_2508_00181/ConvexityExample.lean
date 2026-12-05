module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Flores, Elisenda Molina, Juan
   Tejada, "Measuring leadership and productivity in an organisational structure",
   arXiv:2508.00181, https://arxiv.org/abs/2508.00181v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00181.Examples

/-!
# Convexity-Necessity Worked Example on the 5-Vertex Digraph

This module formalizes `\label{example-convexity}` (L1083–1108) of Flores–Molina–Tejada:
the superadditive, non-convex 5-player TU game `convexityCounterGame` on `fiveNodeDigraph` that
demonstrates the necessity of convexity for the indirect competition reduction inequality under
deleting arc `(0, 2)` (`(1, 3)` in 1-based indexing).

## Main declarations

- `Papers.arxiv_2508_00181.convexityCounterGame`,
  `Papers.arxiv_2508_00181.convexityCounterGame_apply`,
  `Papers.arxiv_2508_00181.isSuperadditive_convexityCounterGame`,
  `Papers.arxiv_2508_00181.not_isConvex_convexityCounterGame`,
  `Papers.arxiv_2508_00181.convexityCounterGame_marginalContrib_examples`,
  `Papers.arxiv_2508_00181.maximalSpanningOutForestFinset_fiveNodeDigraph_deleteArc_02`,
  `Papers.arxiv_2508_00181.averageForest_fiveNodeDigraph_convexityCounterGame_eq`,
  `Papers.arxiv_2508_00181.averageForest_fiveNodeDigraph_convexityCounterGame_lt`,
  `Papers.arxiv_2508_00181.averageForest_fiveNodeDigraph_convexityCounterGame_gt`

## Source correspondence

Anchored to `Productivity.tex` (`arXiv:2508.00181`,
Section 5, L1083–1108).

## Formalization Notes

None (used additionally in `Errata.lean` to witness the L870 `rawLocalDigraph` arc-set
omission).
-/

@[expose] public section

namespace Papers.arxiv_2508_00181

open Digraph Finset Relation GameTheory

section ConvexityCounterexample

private def convexityWorthNat (S : Finset (Fin 5)) : ℕ :=
  let A := S.filter fun x ↦ x = 0 ∨ x = 1 ∨ x = 3
  if (2 : Fin 5) ∈ S ∧ (4 : Fin 5) ∈ S then
    if A.card = 0 then 5 else 5 + (A.card + 2) ^ 2
  else if (2 : Fin 5) ∈ S ∨ (4 : Fin 5) ∈ S then
    if A.card = 0 then 0 else 3 + (A.card + 1) ^ 2
  else 0

private lemma convexityWorthNat_empty : convexityWorthNat ∅ = 0 := by
  simp [convexityWorthNat]

private lemma worth_bound_one_two (a b : ℕ) :
    (if a = 0 then 0 else 3 + (a + 1) ^ 2) + (if b = 0 then 0 else 3 + (b + 1) ^ 2) ≤
      if a + b = 0 then 5 else 5 + (a + b + 2) ^ 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb <;>
    split_ifs <;> first | omega | nlinarith

private lemma worth_bound_both_zero (a b : ℕ) :
    (if a = 0 then 5 else 5 + (a + 2) ^ 2) + 0 ≤
      if a + b = 0 then 5 else 5 + (a + b + 2) ^ 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb <;>
    split_ifs <;> first | omega | nlinarith

private lemma worth_bound_single_zero (a b : ℕ) :
    (if a = 0 then 0 else 3 + (a + 1) ^ 2) + 0 ≤
      if a + b = 0 then 0 else 3 + (a + b + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb <;>
    split_ifs <;> first | omega | nlinarith

private lemma isSuperadditive_convexityWorthNat (S T : Finset (Fin 5)) (hST : Disjoint S T) :
    convexityWorthNat S + convexityWorthNat T ≤ convexityWorthNat (S ∪ T) := by
  let p : Fin 5 → Prop := fun x ↦ x = 0 ∨ x = 1 ∨ x = 3
  let AS := S.filter p
  let AT := T.filter p
  let AU := (S ∪ T).filter p
  have hAU_eq : AU = AS ∪ AT := Finset.filter_union p S T
  have hA_disj : Disjoint AS AT := Finset.disjoint_filter_filter hST
  have hA_card : AU.card = AS.card + AT.card := hAU_eq ▸ Finset.card_union_of_disjoint hA_disj
  have h2_disj : ¬ ((2 : Fin 5) ∈ S ∧ (2 : Fin 5) ∈ T) :=
    fun ⟨h2S, h2T⟩ ↦ Finset.disjoint_left.mp hST h2S h2T
  have h4_disj : ¬ ((4 : Fin 5) ∈ S ∧ (4 : Fin 5) ∈ T) :=
    fun ⟨h4S, h4T⟩ ↦ Finset.disjoint_left.mp hST h4S h4T
  dsimp only [convexityWorthNat]
  change (if (2 : Fin 5) ∈ S ∧ (4 : Fin 5) ∈ S then
      if AS.card = 0 then 5 else 5 + (AS.card + 2) ^ 2
    else if (2 : Fin 5) ∈ S ∨ (4 : Fin 5) ∈ S then
      if AS.card = 0 then 0 else 3 + (AS.card + 1) ^ 2
    else 0) +
    (if (2 : Fin 5) ∈ T ∧ (4 : Fin 5) ∈ T then
      if AT.card = 0 then 5 else 5 + (AT.card + 2) ^ 2
    else if (2 : Fin 5) ∈ T ∨ (4 : Fin 5) ∈ T then
      if AT.card = 0 then 0 else 3 + (AT.card + 1) ^ 2
    else 0) ≤
    if (2 : Fin 5) ∈ S ∪ T ∧ (4 : Fin 5) ∈ S ∪ T then
      if AU.card = 0 then 5 else 5 + (AU.card + 2) ^ 2
    else if (2 : Fin 5) ∈ S ∪ T ∨ (4 : Fin 5) ∈ S ∪ T then
      if AU.card = 0 then 0 else 3 + (AU.card + 1) ^ 2
    else 0
  simp only [Finset.mem_union, hA_card]
  by_cases h2S : (2 : Fin 5) ∈ S <;> by_cases h4S : (4 : Fin 5) ∈ S <;>
    by_cases h2T : (2 : Fin 5) ∈ T <;> by_cases h4T : (4 : Fin 5) ∈ T
  · exact absurd ⟨h2S, h2T⟩ h2_disj
  · exact absurd ⟨h2S, h2T⟩ h2_disj
  · exact absurd ⟨h4S, h4T⟩ h4_disj
  · simpa [h2S, h4S, h2T, h4T] using worth_bound_both_zero AS.card AT.card
  · exact absurd ⟨h2S, h2T⟩ h2_disj
  · exact absurd ⟨h2S, h2T⟩ h2_disj
  · simpa [h2S, h4S, h2T, h4T] using worth_bound_one_two AS.card AT.card
  · simpa [h2S, h4S, h2T, h4T] using worth_bound_single_zero AS.card AT.card
  · exact absurd ⟨h4S, h4T⟩ h4_disj
  · simpa [h2S, h4S, h2T, h4T, add_comm] using worth_bound_one_two AT.card AS.card
  · exact absurd ⟨h4S, h4T⟩ h4_disj
  · simpa [h2S, h4S, h2T, h4T] using worth_bound_single_zero AS.card AT.card
  · simpa [h2S, h4S, h2T, h4T, add_comm] using worth_bound_both_zero AT.card AS.card
  · simpa [h2S, h4S, h2T, h4T, add_comm] using worth_bound_single_zero AT.card AS.card
  · simpa [h2S, h4S, h2T, h4T, add_comm] using worth_bound_single_zero AT.card AS.card
  · simp [h2S, h4S, h2T, h4T]

/-- The 5-player superadditive non-convex TU game in 0-indexed `Fin 5` (`{0, 1, 3}` for
`{1, 2, 4}`, `2` for `3`, `4` for `5`). -/
def convexityCounterGame : TuGame (Fin 5) ℝ where
  val S :=
    ((let A := S.filter fun x ↦ x = 0 ∨ x = 1 ∨ x = 3
      if (2 : Fin 5) ∈ S ∧ (4 : Fin 5) ∈ S then
        if A.card = 0 then 5 else 5 + (A.card + 2) ^ 2
      else if (2 : Fin 5) ∈ S ∨ (4 : Fin 5) ∈ S then
        if A.card = 0 then 0 else 3 + (A.card + 1) ^ 2
      else 0 : ℕ) : ℝ)
  empty' := by simp

private lemma convexityCounterGame_eq_worthNat (S : Finset (Fin 5)) :
    convexityCounterGame S = (convexityWorthNat S : ℝ) := rfl

/-- Evaluation of `convexityCounterGame`. -/
theorem convexityCounterGame_apply (S : Finset (Fin 5)) :
    convexityCounterGame S =
      ((let A := S.filter fun x ↦ x = 0 ∨ x = 1 ∨ x = 3
        if (2 : Fin 5) ∈ S ∧ (4 : Fin 5) ∈ S then
          if A.card = 0 then 5 else 5 + (A.card + 2) ^ 2
        else if (2 : Fin 5) ∈ S ∨ (4 : Fin 5) ∈ S then
          if A.card = 0 then 0 else 3 + (A.card + 1) ^ 2
        else 0 : ℕ) : ℝ) :=
  rfl

/-- `convexityCounterGame` is superadditive. -/
theorem isSuperadditive_convexityCounterGame : convexityCounterGame.IsSuperadditive := by
  intro S T hST
  simp only [convexityCounterGame_eq_worthNat]
  exact_mod_cast isSuperadditive_convexityWorthNat S T hST

/-- `convexityCounterGame` fails convexity (`marginalContrib 4 {1, 3} = 12 > 9 =
marginalContrib 4 {1, 2, 3}`). -/
theorem not_isConvex_convexityCounterGame : ¬ convexityCounterGame.IsConvex := by
  intro hconv
  have hle := hconv.marginalContrib_mono
    (by decide : ({1, 3} : Finset (Fin 5)) ⊆ {1, 2, 3})
    (by decide : (4 : Fin 5) ∉ ({1, 2, 3} : Finset (Fin 5)))
  have hv413 : convexityCounterGame (insert 4 {1, 3}) = 12 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv13 : convexityCounterGame {1, 3} = 0 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv4123 : convexityCounterGame (insert 4 {1, 2, 3}) = 21 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv123 : convexityCounterGame {1, 2, 3} = 12 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  simp only [TuGame.marginalContrib_apply, hv413, hv13, hv4123, hv123] at hle
  norm_num at hle

/-- Exact marginal contributions of players `3` and `4` in `convexityCounterGame` showing
`marginalContrib 3 {1} = 0 < 5 = marginalContrib 3 {1, 2}` and
`marginalContrib 4 {1, 3} = 12 > 9 = marginalContrib 4 {1, 2, 3}`. -/
theorem convexityCounterGame_marginalContrib_examples :
    convexityCounterGame.marginalContrib 3 {1} = 0 ∧
      convexityCounterGame.marginalContrib 3 {1, 2} = 5 ∧
      convexityCounterGame.marginalContrib 4 {1, 3} = 12 ∧
      convexityCounterGame.marginalContrib 4 {1, 2, 3} = 9 := by
  have hv31 : convexityCounterGame (insert 3 {1}) = 0 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv1 : convexityCounterGame {1} = 0 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv312 : convexityCounterGame (insert 3 {1, 2}) = 12 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv12 : convexityCounterGame {1, 2} = 7 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv413 : convexityCounterGame (insert 4 {1, 3}) = 12 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv13 : convexityCounterGame {1, 3} = 0 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv4123 : convexityCounterGame (insert 4 {1, 2, 3}) = 21 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv123 : convexityCounterGame {1, 2, 3} = 12 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [TuGame.marginalContrib_apply, hv31, hv1, hv312, hv12, hv413, hv13, hv4123, hv123] <;>
    norm_num

private lemma fn_40_closed_4 : (fiveNodeForest 4 0).closedSuccessorsFinset 4 = {4, 3, 1} := by
  ext x; simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  have h43 : (fiveNodeForest 4 0).Adj 4 3 := by simp
  have h31 : (fiveNodeForest 4 0).Adj 3 1 := by simp
  constructor
  · intro h; induction h with
    | refl => exact .inl rfl
    | @tail a b _ hab _ => fin_cases a <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl | rfl)
    · exact .refl
    · exact .single h43
    · exact (ReflTransGen.single h43).tail h31

private lemma fn_40_closed_3 : (fiveNodeForest 4 0).closedSuccessorsFinset 3 = {3, 1} := by
  ext x; simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  have h31 : (fiveNodeForest 4 0).Adj 3 1 := by simp
  constructor
  · intro h; induction h with
    | refl => exact .inl rfl
    | @tail a b _ hab _ => fin_cases a <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl)
    · exact .refl
    · exact .single h31

private lemma fn_41_closed_4 : (fiveNodeForest 4 1).closedSuccessorsFinset 4 = {4, 3, 1, 2} := by
  ext x; simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  have h43 : (fiveNodeForest 4 1).Adj 4 3 := by simp
  have h31 : (fiveNodeForest 4 1).Adj 3 1 := by simp
  have h12 : (fiveNodeForest 4 1).Adj 1 2 := by simp
  constructor
  · intro h; induction h with
    | refl => exact .inl rfl
    | @tail a b _ hab _ => fin_cases a <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl | rfl | rfl)
    · exact .refl
    · exact .single h43
    · exact (ReflTransGen.single h43).tail h31
    · exact ((ReflTransGen.single h43).tail h31).tail h12

private lemma fn_41_closed_3 : (fiveNodeForest 4 1).closedSuccessorsFinset 3 = {3, 1, 2} := by
  ext x; simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  have h31 : (fiveNodeForest 4 1).Adj 3 1 := by simp
  have h12 : (fiveNodeForest 4 1).Adj 1 2 := by simp
  constructor
  · intro h; induction h with
    | refl => exact .inl rfl
    | @tail a b _ hab _ => fin_cases a <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl | rfl)
    · exact .refl
    · exact .single h31
    · exact (ReflTransGen.single h31).tail h12

private lemma fn_43_closed_4 : (fiveNodeForest 4 3).closedSuccessorsFinset 4 = {4, 3, 1, 2} := by
  ext x; simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  have h43 : (fiveNodeForest 4 3).Adj 4 3 := by simp
  have h31 : (fiveNodeForest 4 3).Adj 3 1 := by simp
  have h32 : (fiveNodeForest 4 3).Adj 3 2 := by simp
  constructor
  · intro h; induction h with
    | refl => exact .inl rfl
    | @tail a b _ hab _ => fin_cases a <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl | rfl | rfl)
    · exact .refl
    · exact .single h43
    · exact (ReflTransGen.single h43).tail h31
    · exact (ReflTransGen.single h43).tail h32

private lemma fn_43_closed_3 : (fiveNodeForest 4 3).closedSuccessorsFinset 3 = {3, 1, 2} := by
  ext x; simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  have h31 : (fiveNodeForest 4 3).Adj 3 1 := by simp
  have h32 : (fiveNodeForest 4 3).Adj 3 2 := by simp
  constructor
  · intro h; induction h with
    | refl => exact .inl rfl
    | @tail a b _ hab _ => fin_cases a <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl | rfl)
    · exact .refl
    · exact .single h31
    · exact .single h32

private lemma fn_00_closed_3 : (fiveNodeForest 0 0).closedSuccessorsFinset 3 = {3, 1} := by
  ext x; simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  have h31 : (fiveNodeForest 0 0).Adj 3 1 := by simp
  constructor
  · intro h; induction h with
    | refl => exact .inl rfl
    | @tail a b _ hab _ => fin_cases a <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl)
    · exact .refl
    · exact .single h31

private lemma fn_01_closed_3 : (fiveNodeForest 0 1).closedSuccessorsFinset 3 = {3, 1, 2} := by
  ext x; simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  have h31 : (fiveNodeForest 0 1).Adj 3 1 := by simp
  have h12 : (fiveNodeForest 0 1).Adj 1 2 := by simp
  constructor
  · intro h; induction h with
    | refl => exact .inl rfl
    | @tail a b _ hab _ => fin_cases a <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl | rfl)
    · exact .refl
    · exact .single h31
    · exact (ReflTransGen.single h31).tail h12

private lemma fn_03_closed_3 : (fiveNodeForest 0 3).closedSuccessorsFinset 3 = {3, 1, 2} := by
  ext x; simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  have h31 : (fiveNodeForest 0 3).Adj 3 1 := by simp
  have h32 : (fiveNodeForest 0 3).Adj 3 2 := by simp
  constructor
  · intro h; induction h with
    | refl => exact .inl rfl
    | @tail a b _ hab _ => fin_cases a <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl | rfl)
    · exact .refl
    · exact .single h31
    · exact .single h32

private lemma fn_closed_1 {i : Fin 5} (hi : i = 0 ∨ i = 4) :
    ((fiveNodeForest i 0).closedSuccessorsFinset 1 = {1} ∧
      (fiveNodeForest i 1).closedSuccessorsFinset 1 = {1, 2} ∧
      (fiveNodeForest i 3).closedSuccessorsFinset 1 = {1}) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x; simp only [mem_closedSuccessorsFinset, Finset.mem_singleton]
    constructor
    · intro h; induction h with
      | refl => rfl
      | @tail a b _ hab _ =>
        rcases hi with rfl | rfl <;> fin_cases a <;> fin_cases b <;> simp_all
    · rintro rfl; exact .refl
  · ext x; simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
    have h12 : (fiveNodeForest i 1).Adj 1 2 := by simp
    constructor
    · intro h; induction h with
      | refl => exact .inl rfl
      | @tail a b _ hab _ =>
        rcases hi with rfl | rfl <;> fin_cases a <;> fin_cases b <;> simp_all
    · rintro (rfl | rfl)
      · exact .refl
      · exact .single h12
  · ext x; simp only [mem_closedSuccessorsFinset, Finset.mem_singleton]
    constructor
    · intro h; induction h with
      | refl => rfl
      | @tail a b _ hab _ =>
        rcases hi with rfl | rfl <;> fin_cases a <;> fin_cases b <;> simp_all
    · rintro rfl; exact .refl

private lemma fn_closed_2 {i j : Fin 5} (hi : i = 0 ∨ i = 4) (hj : j = 0 ∨ j = 1 ∨ j = 3) :
    (fiveNodeForest i j).closedSuccessorsFinset 2 = {2} := by
  ext x; simp only [mem_closedSuccessorsFinset, Finset.mem_singleton]
  constructor
  · intro h; induction h with
    | refl => rfl
    | @tail a b _ hab _ =>
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        fin_cases a <;> fin_cases b <;> simp_all
  · rintro rfl; exact .refl

/-- Exact list of the `4` maximal spanning out-forests of `fiveNodeDigraph.deleteArc 0 2`. -/
theorem maximalSpanningOutForestFinset_fiveNodeDigraph_deleteArc_02 :
    let _ := Classical.decEq (Digraph (Fin 5))
    (fiveNodeDigraph.deleteArc 0 2).maximalSpanningOutForestFinset =
      {fiveNodeForest 0 1, fiveNodeForest 0 3, fiveNodeForest 4 1, fiveNodeForest 4 3} := by
  classical
  have hcard : (fiveNodeDigraph.deleteArc 0 2).maximalSpanningOutForestFinset.card = 4 := by
    have hadj : fiveNodeDigraph.Adj 0 2 := by simp
    have hdeg : 2 ≤ fiveNodeDigraph.inDegree 2 := by
      rw [← card_inNeighborsFinset, fiveNodeDigraph_inNeighborsFinset_2]
      decide
    have hmul := card_maximalSpanningOutForestFinset_deleteArc_mul isAcyclic_fiveNodeDigraph
      hadj hdeg
    have hin2 : fiveNodeDigraph.inDegree 2 = 3 := by
      rw [← card_inNeighborsFinset, fiveNodeDigraph_inNeighborsFinset_2]; decide
    rw [hin2, card_maximalSpanningOutForestFinset_fiveNodeDigraph] at hmul
    omega
  have hsub :
      {fiveNodeForest 0 1, fiveNodeForest 0 3, fiveNodeForest 4 1, fiveNodeForest 4 3} ⊆
        (fiveNodeDigraph.deleteArc 0 2).maximalSpanningOutForestFinset := by
    intro F hF
    rw [mem_maximalSpanningOutForestFinset,
      (isAcyclic_fiveNodeDigraph.anti
        (fiveNodeDigraph.deleteArc_le 0 2)).isMaximalSpanningOutForest_iff]
    have hF_orig : F ∈ fiveNodeDigraph.maximalSpanningOutForestFinset := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl | rfl
      · exact fiveNodeForest_mem (.inl rfl) (.inr (.inl rfl))
      · exact fiveNodeForest_mem (.inl rfl) (.inr (.inr rfl))
      · exact fiveNodeForest_mem (.inr rfl) (.inr (.inl rfl))
      · exact fiveNodeForest_mem (.inr rfl) (.inr (.inr rfl))
    have hF_max := mem_maximalSpanningOutForestFinset.mp hF_orig
    have hF_max_iff := isAcyclic_fiveNodeDigraph.isMaximalSpanningOutForest_iff.mp hF_max
    have hF_le : F ≤ fiveNodeDigraph.deleteArc 0 2 := by
      intro u v huv
      rw [deleteArc_adj]
      refine ⟨hF_max.le huv, ?_⟩
      rintro ⟨rfl, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl | rfl <;> simp at huv
    refine ⟨hF_le, hF_max.isOutForest, fun v hv hs ↦ hF_max_iff.2.2 v ?_ hs⟩
    intro hsD
    apply hv
    exact hsD.anti (fiveNodeDigraph.deleteArc_le 0 2)
  have hcardS :
      ({fiveNodeForest 0 1, fiveNodeForest 0 3, fiveNodeForest 4 1,
          fiveNodeForest 4 3} : Finset (Digraph (Fin 5))).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_pair (by simp)]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcardS])).symm

private lemma mc_fiveNode_4 :
    marginalContribVec (fiveNodeForest 0 0) convexityCounterGame 4 = 0 ∧
      marginalContribVec (fiveNodeForest 0 1) convexityCounterGame 4 = 0 ∧
      marginalContribVec (fiveNodeForest 0 3) convexityCounterGame 4 = 0 ∧
      marginalContribVec (fiveNodeForest 4 0) convexityCounterGame 4 = 12 ∧
      marginalContribVec (fiveNodeForest 4 1) convexityCounterGame 4 = 9 ∧
      marginalContribVec (fiveNodeForest 4 3) convexityCounterGame 4 = 9 := by
  have hs00 : (fiveNodeForest 0 0).IsSink 4 := fun w hw ↦ by fin_cases w <;> simp at hw
  have hs01 : (fiveNodeForest 0 1).IsSink 4 := fun w hw ↦ by fin_cases w <;> simp at hw
  have hs03 : (fiveNodeForest 0 3).IsSink 4 := fun w hw ↦ by fin_cases w <;> simp at hw
  have hout40 : (fiveNodeForest 4 0).outNeighborsFinset 4 = {3} := by
    ext x; fin_cases x <;> simp [mem_outNeighborsFinset]
  have hout41 : (fiveNodeForest 4 1).outNeighborsFinset 4 = {3} := by
    ext x; fin_cases x <;> simp [mem_outNeighborsFinset]
  have hout43 : (fiveNodeForest 4 3).outNeighborsFinset 4 = {3} := by
    ext x; fin_cases x <;> simp [mem_outNeighborsFinset]
  have hv4 : convexityCounterGame {4} = 0 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv431 : convexityCounterGame {4, 3, 1} = 12 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv31 : convexityCounterGame {3, 1} = 0 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv4312 : convexityCounterGame {4, 3, 1, 2} = 21 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv312 : convexityCounterGame {3, 1, 2} = 12 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [marginalContribVec_of_isSink _ hs00, hv4]
  · rw [marginalContribVec_of_isSink _ hs01, hv4]
  · rw [marginalContribVec_of_isSink _ hs03, hv4]
  · rw [marginalContribVec_def, fn_40_closed_4, hout40, Finset.sum_singleton, fn_40_closed_3,
      hv431, hv31, sub_zero]
  · rw [marginalContribVec_def, fn_41_closed_4, hout41, Finset.sum_singleton, fn_41_closed_3,
      hv4312, hv312]; norm_num
  · rw [marginalContribVec_def, fn_43_closed_4, hout43, Finset.sum_singleton, fn_43_closed_3,
      hv4312, hv312]; norm_num

private lemma mc_fiveNode_3 :
    marginalContribVec (fiveNodeForest 0 0) convexityCounterGame 3 = 0 ∧
      marginalContribVec (fiveNodeForest 0 1) convexityCounterGame 3 = 5 ∧
      marginalContribVec (fiveNodeForest 0 3) convexityCounterGame 3 = 12 ∧
      marginalContribVec (fiveNodeForest 4 0) convexityCounterGame 3 = 0 ∧
      marginalContribVec (fiveNodeForest 4 1) convexityCounterGame 3 = 5 ∧
      marginalContribVec (fiveNodeForest 4 3) convexityCounterGame 3 = 12 := by
  have hout0 : ∀ {i : Fin 5}, i = 0 ∨ i = 4 → (fiveNodeForest i 0).outNeighborsFinset 3 = {1} := by
    rintro i (rfl | rfl) <;> ext x <;> fin_cases x <;> simp [mem_outNeighborsFinset]
  have hout1 : ∀ {i : Fin 5}, i = 0 ∨ i = 4 → (fiveNodeForest i 1).outNeighborsFinset 3 = {1} := by
    rintro i (rfl | rfl) <;> ext x <;> fin_cases x <;> simp [mem_outNeighborsFinset]
  have hout3 : ∀ {i : Fin 5}, i = 0 ∨ i = 4 →
      (fiveNodeForest i 3).outNeighborsFinset 3 = {1, 2} := by
    rintro i (rfl | rfl) <;> ext x <;> fin_cases x <;> simp [mem_outNeighborsFinset]
  have hv31 : convexityCounterGame {3, 1} = 0 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv1 : convexityCounterGame {1} = 0 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv312 : convexityCounterGame {3, 1, 2} = 12 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv12 : convexityCounterGame {1, 2} = 7 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have hv2 : convexityCounterGame {2} = 0 := by
    rw [convexityCounterGame_eq_worthNat]; norm_cast
  have h40 : marginalContribVec (fiveNodeForest 4 0) convexityCounterGame 3 = 0 := by
    rw [marginalContribVec_def, fn_40_closed_3, hout0 (.inr rfl), Finset.sum_singleton,
      (fn_closed_1 (.inr rfl)).1, hv31, hv1, sub_zero]
  have h41 : marginalContribVec (fiveNodeForest 4 1) convexityCounterGame 3 = 5 := by
    rw [marginalContribVec_def, fn_41_closed_3, hout1 (.inr rfl), Finset.sum_singleton,
      (fn_closed_1 (.inr rfl)).2.1, hv312, hv12]; norm_num
  have h43 : marginalContribVec (fiveNodeForest 4 3) convexityCounterGame 3 = 12 := by
    rw [marginalContribVec_def, fn_43_closed_3, hout3 (.inr rfl),
      Finset.sum_pair (by decide : (1 : Fin 5) ≠ 2), (fn_closed_1 (.inr rfl)).2.2,
      fn_closed_2 (.inr rfl) (.inr (.inr rfl)), hv312, hv1, hv2]; norm_num
  have h00 : marginalContribVec (fiveNodeForest 0 0) convexityCounterGame 3 = 0 := by
    rw [marginalContribVec_def, fn_00_closed_3, hout0 (.inl rfl),
      Finset.sum_singleton, (fn_closed_1 (.inl rfl)).1, hv31, hv1, sub_zero]
  have h01 : marginalContribVec (fiveNodeForest 0 1) convexityCounterGame 3 = 5 := by
    rw [marginalContribVec_def, fn_01_closed_3, hout1 (.inl rfl),
      Finset.sum_singleton, (fn_closed_1 (.inl rfl)).2.1, hv312, hv12]; norm_num
  have h03 : marginalContribVec (fiveNodeForest 0 3) convexityCounterGame 3 = 12 := by
    rw [marginalContribVec_def, fn_03_closed_3, hout3 (.inl rfl),
      Finset.sum_pair (by decide : (1 : Fin 5) ≠ 2), (fn_closed_1 (.inl rfl)).2.2,
      fn_closed_2 (.inl rfl) (.inr (.inr rfl)), hv312, hv1, hv2]; norm_num
  exact ⟨h00, h01, h03, h40, h41, h43⟩

/-- Exact Average Forest values on `fiveNodeDigraph` with `convexityCounterGame`: deleting
`(0, 2)` strictly increases `averageForest` at vertex `3` (`17 / 3 < 17 / 2`) while strictly
decreasing `averageForest` at vertex `4` (`5 > 9 / 2`). -/
theorem averageForest_fiveNodeDigraph_convexityCounterGame_eq :
    averageForest fiveNodeDigraph convexityCounterGame 3 = 17 / 3 ∧
      averageForest (fiveNodeDigraph.deleteArc 0 2) convexityCounterGame 3 = 17 / 2 ∧
      averageForest fiveNodeDigraph convexityCounterGame 4 = 5 ∧
      averageForest (fiveNodeDigraph.deleteArc 0 2) convexityCounterGame 4 = 9 / 2 := by
  classical
  obtain ⟨m3_00, m3_01, m3_03, m3_40, m3_41, m3_43⟩ := mc_fiveNode_3
  obtain ⟨m4_00, m4_01, m4_03, m4_40, m4_41, m4_43⟩ := mc_fiveNode_4
  have hsum6 : ∀ f : Digraph (Fin 5) → ℝ,
      ∑ F ∈ fiveNodeDigraph.maximalSpanningOutForestFinset, f F =
        f (fiveNodeForest 0 0) + f (fiveNodeForest 0 1) + f (fiveNodeForest 0 3) +
          f (fiveNodeForest 4 0) + f (fiveNodeForest 4 1) + f (fiveNodeForest 4 3) := by
    intro f
    rw [maximalSpanningOutForestFinset_fiveNodeDigraph,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_pair (by simp)]
    ring
  have hsum4 : ∀ f : Digraph (Fin 5) → ℝ,
      ∑ F ∈ (fiveNodeDigraph.deleteArc 0 2).maximalSpanningOutForestFinset, f F =
        f (fiveNodeForest 0 1) + f (fiveNodeForest 0 3) +
          f (fiveNodeForest 4 1) + f (fiveNodeForest 4 3) := by
    intro f
    rw [maximalSpanningOutForestFinset_fiveNodeDigraph_deleteArc_02,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_pair (by simp)]
    ring
  have hcard4 : (fiveNodeDigraph.deleteArc 0 2).maximalSpanningOutForestFinset.card = 4 := by
    have h4 := maximalSpanningOutForestFinset_fiveNodeDigraph_deleteArc_02
    rw [h4, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_pair (by simp)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [averageForest_def, card_maximalSpanningOutForestFinset_fiveNodeDigraph, hsum6,
      m3_00, m3_01, m3_03, m3_40, m3_41, m3_43]
    norm_num
  · rw [averageForest_def, hcard4, hsum4, m3_01, m3_03, m3_41, m3_43]
    norm_num
  · rw [averageForest_def, card_maximalSpanningOutForestFinset_fiveNodeDigraph, hsum6,
      m4_00, m4_01, m4_03, m4_40, m4_41, m4_43]
    norm_num
  · rw [averageForest_def, hcard4, hsum4, m4_01, m4_03, m4_41, m4_43]
    norm_num

/-- Strict increase of `averageForest` at vertex `3` on `fiveNodeDigraph` with
`convexityCounterGame` when deleting `(0, 2)`. -/
theorem averageForest_fiveNodeDigraph_convexityCounterGame_lt :
    averageForest fiveNodeDigraph convexityCounterGame 3 <
      averageForest (fiveNodeDigraph.deleteArc 0 2) convexityCounterGame 3 := by
  obtain ⟨h1, h2, -, -⟩ := averageForest_fiveNodeDigraph_convexityCounterGame_eq
  rw [h1, h2]
  norm_num

/-- Strict decrease of `averageForest` at vertex `4` on `fiveNodeDigraph` with
`convexityCounterGame` when deleting `(0, 2)`, witnessing that convexity is necessary for
indirect competition reduction (`averageForest_le_deleteArc_of_mem_indirectCompetitors`). -/
theorem averageForest_fiveNodeDigraph_convexityCounterGame_gt :
    averageForest (fiveNodeDigraph.deleteArc 0 2) convexityCounterGame 4 <
      averageForest fiveNodeDigraph convexityCounterGame 4 := by
  obtain ⟨-, -, h3, h4⟩ := averageForest_fiveNodeDigraph_convexityCounterGame_eq
  rw [h3, h4]
  norm_num

end ConvexityCounterexample

end Papers.arxiv_2508_00181
