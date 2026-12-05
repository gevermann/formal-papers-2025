module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Armbruster, Lars Rohwedder,
   Stefan Weltge, Andreas Wiese, Ruilong Zhang, "Multiplicative assignment with upgrades",
   arXiv:2504.07663 (v1), https://arxiv.org/abs/2504.07663v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Optimization.BipartiteAssignment
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# Multiplicative Assignment with Upgrades: Problem Instances and Greedy Assignment

Formalizes the problem formulation, customer-padding reduction to balanced instances, and greedy
assignment optimality for fixed supplier upgrade sets from Section 2 and Appendix C of
Alexander Armbruster, Lars Rohwedder, Stefan Weltge, Andreas Wiese, and Ruilong Zhang,
*Multiplicative assignment with upgrades* (`arXiv:2504.07663v1`).

## Main declarations

* `Papers.arxiv_2504_07663.AssignmentInstance`: problem instance `(b, c, d, k)` with
  `0 ≤ b_i ≤ c_i`, `0 ≤ d_j`, and `k ≤ Fintype.card I`.
* `Papers.arxiv_2504_07663.AssignmentInstance.effCost`: effective supplier unit cost (`b_i` on
  upgraded suppliers `A`, `c_i` outside `A`).
* `Papers.arxiv_2504_07663.AssignmentInstance.rectAssignmentObj`,
  `Papers.arxiv_2504_07663.AssignmentInstance.rectCost`: injective assignment objective and
  minimum assignment cost for general instances with `|J| ≤ |I|`.
* `Papers.arxiv_2504_07663.AssignmentInstance.matchingObj`,
  `Papers.arxiv_2504_07663.AssignmentInstance.cost`: perfect-matching objective and minimum
  assignment cost for balanced instances (`|I| = |J|`).
* `Papers.arxiv_2504_07663.AssignmentInstance.padCustomers`,
  `Papers.arxiv_2504_07663.AssignmentInstance.padCustomers_cost_eq`: zero-demand customer
  padding preserving optimal assignment costs for all upgrade subsets.
* `Papers.arxiv_2504_07663.greedyEmbedding_isMin`,
  `Papers.arxiv_2504_07663.optMatching_of_sorted`,
  `Papers.arxiv_2504_07663.AssignmentInstance.optMatching`,
  `Papers.arxiv_2504_07663.AssignmentInstance.matchingObj_optMatching`,
  `Papers.arxiv_2504_07663.exists_greedyAssignment_min`: optimality of sorting suppliers
  non-decreasingly by effective cost and customers non-increasingly by demand.

## Source correspondence

* `main.tex`, Section 2 (`\label{secPreliminiaries}`,
  lines 268–313), `\eqref{eq:objective}` (`AssignmentInstance.rectAssignmentObj_eq_split`),
  `\label{lemComputeAssignmentOnly}` (lines 293–298), and Appendix C (lines 1629–1658:
  `greedyEmbedding_isMin`, `optMatching_of_sorted`, `exists_greedyAssignment_min`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2504_07663

open Finset Function

/-! ### Problem instances and assignment objectives -/

section Instances

/-- An instance of the multiplicative assignment problem with upgrades on finite supplier type `I`
and finite customer type `J`: upgraded supplier unit costs `b`, regular supplier unit costs `c`
with `0 ≤ b ≤ c`, nonnegative customer demands `d`, and an upgrade cardinality budget
`k ≤ Fintype.card I`. -/
@[ext]
structure AssignmentInstance (I J : Type*) [Fintype I] [Fintype J] where
  /-- Upgraded per-unit cost `b_i` of supplier `i`. -/
  b : I → ℝ
  /-- Regular per-unit cost `c_i` of supplier `i`. -/
  c : I → ℝ
  /-- Demand `d_j` of customer `j`. -/
  d : J → ℝ
  /-- Maximum number `k` of upgraded suppliers. -/
  k : ℕ
  /-- Upgraded unit costs are nonnegative. -/
  b_nonneg : ∀ i, 0 ≤ b i
  /-- Upgraded unit costs do not exceed regular unit costs. -/
  b_le_c : ∀ i, b i ≤ c i
  /-- Customer demands are nonnegative. -/
  d_nonneg : ∀ j, 0 ≤ d j
  /-- The upgrade budget does not exceed the number of suppliers. -/
  k_le_card : k ≤ Fintype.card I

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Regular supplier unit costs are nonnegative. -/
lemma AssignmentInstance.c_nonneg (inst : AssignmentInstance I J) (i : I) : 0 ≤ inst.c i :=
  (inst.b_nonneg i).trans (inst.b_le_c i)

/-- Effective per-unit cost of supplier `i` when upgrading subset `A ⊆ I`: `b i` if `i ∈ A` and
`c i` otherwise. -/
def AssignmentInstance.effCost (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) (i : I) : ℝ :=
  if i ∈ A then inst.b i else inst.c i

lemma AssignmentInstance.effCost_def (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) (i : I) :
    inst.effCost A i = if i ∈ A then inst.b i else inst.c i := by
  rfl

@[simp]
lemma AssignmentInstance.effCost_of_mem (inst : AssignmentInstance I J) [DecidableEq I]
    {A : Finset I} {i : I} (hi : i ∈ A) :
    inst.effCost A i = inst.b i := by
  simp [effCost, hi]

@[simp]
lemma AssignmentInstance.effCost_of_notMem (inst : AssignmentInstance I J) [DecidableEq I]
    {A : Finset I} {i : I} (hi : i ∉ A) :
    inst.effCost A i = inst.c i := by
  simp [effCost, hi]

lemma AssignmentInstance.effCost_nonneg (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) (i : I) : 0 ≤ inst.effCost A i := by
  by_cases hi : i ∈ A
  · simp [hi, inst.b_nonneg i]
  · simp [hi, inst.c_nonneg i]

lemma AssignmentInstance.effCost_le_c (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) (i : I) : inst.effCost A i ≤ inst.c i := by
  by_cases hi : i ∈ A
  · simp [hi, inst.b_le_c i]
  · simp [hi]

lemma AssignmentInstance.b_le_effCost (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) (i : I) : inst.b i ≤ inst.effCost A i := by
  by_cases hi : i ∈ A
  · simp [hi]
  · simp [hi, inst.b_le_c i]

lemma AssignmentInstance.effCost_le_of_subset (inst : AssignmentInstance I J) [DecidableEq I]
    {A B : Finset I} (hAB : A ⊆ B) (i : I) :
    inst.effCost B i ≤ inst.effCost A i := by
  by_cases hiA : i ∈ A
  · simp [hiA, hAB hiA]
  · by_cases hiB : i ∈ B
    · simp [hiA, hiB, inst.b_le_c i]
    · simp [hiA, hiB]

/-- Total assignment cost of an injective customer-to-supplier map `π : J ↪ I` when upgrading
subset `A ⊆ I`. -/
def AssignmentInstance.rectAssignmentObj (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) (π : J ↪ I) : ℝ :=
  ∑ j : J, inst.effCost A (π j) * inst.d j

lemma AssignmentInstance.rectAssignmentObj_def (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) (π : J ↪ I) :
    inst.rectAssignmentObj A π = ∑ j : J, inst.effCost A (π j) * inst.d j := by
  rfl

/-- Decomposition of `rectAssignmentObj` into upgraded and non-upgraded customer sums. -/
theorem AssignmentInstance.rectAssignmentObj_eq_split (inst : AssignmentInstance I J)
    [DecidableEq I] (A : Finset I) (π : J ↪ I) :
    inst.rectAssignmentObj A π =
      (∑ j ∈ Finset.univ.filter (fun j : J ↦ π j ∈ A), inst.b (π j) * inst.d j) +
      (∑ j ∈ Finset.univ.filter (fun j : J ↦ π j ∉ A), inst.c (π j) * inst.d j) := by
  unfold rectAssignmentObj effCost
  simp_rw [ite_mul]
  rw [Finset.sum_ite]

/-- Minimum assignment cost over all injective assignments `π : J ↪ I` for fixed upgrade set
`A ⊆ I`. -/
noncomputable def AssignmentInstance.rectCost (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) : ℝ :=
  sInf (Set.range (inst.rectAssignmentObj A))

lemma AssignmentInstance.rectCost_def (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) :
    inst.rectCost A = sInf (Set.range (inst.rectAssignmentObj A)) := by
  rfl

lemma AssignmentInstance.exists_isMin_rectAssignmentObj (inst : AssignmentInstance I J)
    [DecidableEq I] (hcard : Fintype.card J ≤ Fintype.card I) (A : Finset I) :
    ∃ π : J ↪ I, ∀ π' : J ↪ I, inst.rectAssignmentObj A π ≤ inst.rectAssignmentObj A π' := by
  classical
  let eJ := Fintype.equivFin J
  let eI := Fintype.equivFin I
  let π₀ : J ↪ I :=
    ⟨fun j ↦ eI.symm ⟨(eJ j).1, lt_of_lt_of_le (eJ j).2 hcard⟩,
      fun a b h ↦ eJ.injective (Fin.ext (Fin.mk.inj (eI.symm.injective h)))⟩
  have hne : (Finset.univ : Finset (J ↪ I)).Nonempty := ⟨π₀, Finset.mem_univ _⟩
  obtain ⟨π, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (J ↪ I)) (inst.rectAssignmentObj A) hne
  exact ⟨π, fun π' ↦ hmin π' (Finset.mem_univ π')⟩

lemma AssignmentInstance.rectCost_le (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) (π : J ↪ I) :
    inst.rectCost A ≤ inst.rectAssignmentObj A π := by
  exact csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨π, rfl⟩

lemma AssignmentInstance.exists_rectAssignmentObj_eq_rectCost (inst : AssignmentInstance I J)
    [DecidableEq I] (hcard : Fintype.card J ≤ Fintype.card I) (A : Finset I) :
    ∃ π : J ↪ I, inst.rectAssignmentObj A π = inst.rectCost A := by
  obtain ⟨π, hmin⟩ := inst.exists_isMin_rectAssignmentObj hcard A
  exact ⟨π, le_antisymm
    (le_csInf ⟨inst.rectAssignmentObj A π, ⟨π, rfl⟩⟩ (by rintro _ ⟨π', rfl⟩; exact hmin π'))
    (inst.rectCost_le A π)⟩

/-- Total cost of a perfect matching `M : I ≃ J` when upgrading subset `A ⊆ I`. -/
def AssignmentInstance.matchingObj (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) (M : I ≃ J) : ℝ :=
  ∑ i : I, inst.effCost A i * inst.d (M i)

lemma AssignmentInstance.matchingObj_def (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) (M : I ≃ J) :
    inst.matchingObj A M = ∑ i : I, inst.effCost A i * inst.d (M i) := by
  rfl

lemma AssignmentInstance.matchingObj_eq_matchingWeight (inst : AssignmentInstance I J)
    [DecidableEq I] (A : Finset I) (M : I ≃ J) :
    inst.matchingObj A M =
      BipartiteAssignment.matchingWeight (fun i j ↦ inst.effCost A i * inst.d j) M := by
  rw [matchingObj_def, BipartiteAssignment.matchingWeight_def]

lemma AssignmentInstance.matchingObj_eq_rectAssignmentObj (inst : AssignmentInstance I J)
    [DecidableEq I] (A : Finset I) (M : I ≃ J) :
    inst.matchingObj A M = inst.rectAssignmentObj A M.symm.toEmbedding := by
  unfold matchingObj rectAssignmentObj
  rw [← Equiv.sum_comp M.symm (fun i : I ↦ inst.effCost A i * inst.d (M i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Minimum perfect-matching cost `cost(A)` when upgrading `A ⊆ I`. -/
noncomputable def AssignmentInstance.cost (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) : ℝ :=
  sInf (Set.range (inst.matchingObj A))

lemma AssignmentInstance.cost_def (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) :
    inst.cost A = sInf (Set.range (inst.matchingObj A)) := by
  rfl

lemma AssignmentInstance.exists_isMin_matchingObj (inst : AssignmentInstance I J) [DecidableEq I]
    (hcard : Fintype.card I = Fintype.card J) (A : Finset I) :
    ∃ M : I ≃ J, ∀ M' : I ≃ J, inst.matchingObj A M ≤ inst.matchingObj A M' := by
  classical
  have _ : Nonempty (I ≃ J) := ⟨Fintype.equivOfCardEq hcard⟩
  obtain ⟨M, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (I ≃ J)) (inst.matchingObj A) Finset.univ_nonempty
  exact ⟨M, fun M' ↦ hmin M' (Finset.mem_univ M')⟩

lemma AssignmentInstance.cost_le (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) (M : I ≃ J) :
    inst.cost A ≤ inst.matchingObj A M := by
  exact csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨M, rfl⟩

lemma AssignmentInstance.le_cost_iff (inst : AssignmentInstance I J) [DecidableEq I]
    (hcard : Fintype.card I = Fintype.card J) (A : Finset I) (r : ℝ) :
    r ≤ inst.cost A ↔ ∀ M : I ≃ J, r ≤ inst.matchingObj A M := by
  refine ⟨fun hr M ↦ hr.trans (inst.cost_le A M), fun h ↦ ?_⟩
  let M₀ : I ≃ J := Fintype.equivOfCardEq hcard
  exact le_csInf ⟨inst.matchingObj A M₀, ⟨M₀, rfl⟩⟩ (by rintro _ ⟨M, rfl⟩; exact h M)

lemma AssignmentInstance.exists_matchingObj_eq_cost (inst : AssignmentInstance I J) [DecidableEq I]
    (hcard : Fintype.card I = Fintype.card J) (A : Finset I) :
    ∃ M : I ≃ J, inst.matchingObj A M = inst.cost A := by
  obtain ⟨M, hmin⟩ := inst.exists_isMin_matchingObj hcard A
  exact ⟨M, le_antisymm
    (le_csInf ⟨inst.matchingObj A M, ⟨M, rfl⟩⟩ (by rintro _ ⟨M', rfl⟩; exact hmin M'))
    (inst.cost_le A M)⟩

lemma AssignmentInstance.cost_eq_rectCost (inst : AssignmentInstance I J) [DecidableEq I]
    (hcard : Fintype.card I = Fintype.card J) (A : Finset I) :
    inst.cost A = inst.rectCost A := by
  obtain ⟨M, hM⟩ := inst.exists_matchingObj_eq_cost hcard A
  obtain ⟨π, hπ⟩ := inst.exists_rectAssignmentObj_eq_rectCost hcard.ge A
  have hbij : Function.Bijective π := (Fintype.bijective_iff_injective_and_card π).mpr
    ⟨π.injective, hcard.symm⟩
  let M' : I ≃ J := (Equiv.ofBijective π hbij).symm
  have h1 : inst.cost A ≤ inst.rectCost A := by
    calc inst.cost A
        ≤ inst.matchingObj A M' := inst.cost_le A M'
      _ = inst.rectAssignmentObj A M'.symm.toEmbedding := inst.matchingObj_eq_rectAssignmentObj A M'
      _ = inst.rectAssignmentObj A π := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [M']
      _ = inst.rectCost A := hπ
  have h2 : inst.rectCost A ≤ inst.cost A := by
    calc inst.rectCost A
        ≤ inst.rectAssignmentObj A M.symm.toEmbedding := inst.rectCost_le A M.symm.toEmbedding
      _ = inst.matchingObj A M := (inst.matchingObj_eq_rectAssignmentObj A M).symm
      _ = inst.cost A := hM
  exact le_antisymm h1 h2

lemma AssignmentInstance.matchingObj_nonneg (inst : AssignmentInstance I J) [DecidableEq I]
    (A : Finset I) (M : I ≃ J) :
    0 ≤ inst.matchingObj A M := by
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (inst.effCost_nonneg A i) (inst.d_nonneg (M i))

lemma AssignmentInstance.cost_nonneg (inst : AssignmentInstance I J) [DecidableEq I]
    (hcard : Fintype.card I = Fintype.card J) (A : Finset I) :
    0 ≤ inst.cost A := by
  obtain ⟨M, hM⟩ := inst.exists_matchingObj_eq_cost hcard A
  exact hM ▸ inst.matchingObj_nonneg A M

lemma AssignmentInstance.cost_mono (inst : AssignmentInstance I J) [DecidableEq I]
    (hcard : Fintype.card I = Fintype.card J) {A B : Finset I} (hAB : A ⊆ B) :
    inst.cost B ≤ inst.cost A := by
  obtain ⟨M, hM⟩ := inst.exists_matchingObj_eq_cost hcard A
  calc inst.cost B
      ≤ inst.matchingObj B M := inst.cost_le B M
    _ ≤ inst.matchingObj A M :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (inst.effCost_le_of_subset hAB i) (inst.d_nonneg (M i))
    _ = inst.cost A := hM

/-- Pads a rectangular instance (`Fintype.card J ≤ Fintype.card I`) with zero-demand dummy
customers to obtain a balanced instance with equal numbers of suppliers and customers. -/
def AssignmentInstance.padCustomers (inst : AssignmentInstance I J)
    (_hcard : Fintype.card J ≤ Fintype.card I) :
    AssignmentInstance I (J ⊕ Fin (Fintype.card I - Fintype.card J)) where
  b := inst.b
  c := inst.c
  d := Sum.elim inst.d (fun _ ↦ 0)
  k := inst.k
  b_nonneg := inst.b_nonneg
  b_le_c := inst.b_le_c
  d_nonneg := Sum.rec inst.d_nonneg (fun _ ↦ le_rfl)
  k_le_card := inst.k_le_card

lemma AssignmentInstance.padCustomers_card_eq (_inst : AssignmentInstance I J)
    (hcard : Fintype.card J ≤ Fintype.card I) :
    Fintype.card I = Fintype.card (J ⊕ Fin (Fintype.card I - Fintype.card J)) := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Adding zero-demand dummy customers preserves the optimal assignment cost for every upgrade
subset `A ⊆ I`. -/
theorem AssignmentInstance.padCustomers_cost_eq (inst : AssignmentInstance I J) [DecidableEq I]
    (hcard : Fintype.card J ≤ Fintype.card I) (A : Finset I) :
    (inst.padCustomers hcard).cost A = inst.rectCost A := by
  classical
  let inst' := inst.padCustomers hcard
  have hcard' := inst.padCustomers_card_eq hcard
  have hmatching_eq (M : I ≃ J ⊕ Fin (Fintype.card I - Fintype.card J)) :
      inst'.matchingObj A M =
        inst.rectAssignmentObj A ⟨fun j ↦ M.symm (Sum.inl j),
          fun j₁ j₂ h ↦ Sum.inl.inj (M.symm.injective h)⟩ := by
    unfold matchingObj rectAssignmentObj
    rw [← Equiv.sum_comp M.symm
      (fun i : I ↦ inst'.effCost A i * inst'.d (M i))]
    simp only [Equiv.apply_symm_apply, Fintype.sum_sum_type, inst', padCustomers,
      Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  obtain ⟨M, hM⟩ := inst'.exists_matchingObj_eq_cost hcard' A
  have hle1 : inst.rectCost A ≤ inst'.cost A := by
    rw [← hM, hmatching_eq M]
    exact inst.rectCost_le A _
  obtain ⟨π, hπ⟩ := inst.exists_rectAssignmentObj_eq_rectCost hcard A
  have hcompl_card : Fintype.card {i : I // i ∉ Finset.univ.image π} =
      Fintype.card (Fin (Fintype.card I - Fintype.card J)) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_image_of_injective _ π.injective,
      Finset.card_univ, Fintype.card_fin]
  let eCompl : {i : I // i ∉ Finset.univ.image π} ≃ Fin (Fintype.card I - Fintype.card J) :=
    Fintype.equivOfCardEq hcompl_card
  let M' : (J ⊕ Fin (Fintype.card I - Fintype.card J)) ≃ I :=
    { toFun := Sum.elim π (fun r ↦ (eCompl.symm r).1)
      invFun := fun i ↦ if hi : i ∈ Finset.univ.image π then
        Sum.inl (Classical.choose (Finset.mem_image.mp hi))
        else Sum.inr (eCompl ⟨i, hi⟩)
      left_inv := by
        rintro (j | r)
        · have hj : π j ∈ Finset.univ.image π := Finset.mem_image_of_mem π (Finset.mem_univ j)
          simp only [Sum.elim_inl, hj, ↓reduceDIte]
          exact congrArg Sum.inl (π.injective
            (Classical.choose_spec (Finset.mem_image.mp hj)).2)
        · have hr : (eCompl.symm r).1 ∉ Finset.univ.image π := (eCompl.symm r).2
          simp [hr]
      right_inv := by
        intro i
        by_cases hi : i ∈ Finset.univ.image π
        · dsimp only
          simp only [hi, ↓reduceDIte, Sum.elim_inl]
          exact (Classical.choose_spec (Finset.mem_image.mp hi)).2
        · simp [hi] }
  have hle2 : inst'.cost A ≤ inst.rectCost A := by
    calc inst'.cost A
        ≤ inst'.matchingObj A M'.symm := inst'.cost_le A M'.symm
      _ = inst.rectAssignmentObj A π := by
          rw [hmatching_eq M'.symm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [M']
      _ = inst.rectCost A := hπ
  exact le_antisymm hle2 hle1

end Instances

/-! ### Greedy assignment optimality -/

section GreedyAssignment

private lemma rect_rearrangement_aux {m n : ℕ} (u : Fin n → ℝ) (v : Fin m → ℝ)
    (hu : Monotone u) (hv : Antitone v) (hv0 : ∀ j, 0 ≤ v j) (hmn : m ≤ n) :
    ∀ k : ℕ, ∀ π : Fin m ↪ Fin n,
      m - (Finset.univ.filter (fun j : Fin m ↦ (π j : ℕ) = (j : ℕ))).card ≤ k →
      ∑ j : Fin m, u ⟨j.1, lt_of_lt_of_le j.2 hmn⟩ * v j ≤ ∑ j : Fin m, u (π j) * v j := by
  intro k
  induction k with
  | zero =>
    intro π hk
    have hcard_eq : (Finset.univ.filter (fun j : Fin m ↦ (π j : ℕ) = (j : ℕ))).card = m := by
      have hle := Finset.card_filter_le (Finset.univ : Finset (Fin m))
        (fun j : Fin m ↦ (π j : ℕ) = (j : ℕ))
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    have hall : ∀ j : Fin m, (π j : ℕ) = (j : ℕ) := by
      have hsub := Finset.eq_of_subset_of_card_le
        (Finset.filter_subset (fun j : Fin m ↦ (π j : ℕ) = (j : ℕ)) Finset.univ)
        (by simp [hcard_eq])
      intro j
      have hjmem : j ∈ Finset.univ.filter (fun j : Fin m ↦ (π j : ℕ) = (j : ℕ)) := by
        rw [hsub]
        exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hjmem).2
    refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 2
    exact Fin.ext (hall j).symm
  | succ k ih =>
    intro π hk
    let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ (π j : ℕ) = (j : ℕ))
    have hSle : S.card ≤ m := (Finset.card_filter_le _ _).trans_eq (by simp)
    by_cases hfull : S.card = m
    · have hk0 : m - S.card ≤ k := by omega
      exact ih π hk0
    · have hex : ∃ j : Fin m, (π j : ℕ) ≠ (j : ℕ) := by
        by_contra hall
        push Not at hall
        have hS : S = Finset.univ := Finset.filter_eq_self.mpr fun j _ ↦ hall j
        have hcard : S.card = m := by simp [hS]
        exact hfull hcard
      let bad : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ (π j : ℕ) ≠ (j : ℕ))
      have hbad : bad.Nonempty := by
        obtain ⟨j, hj⟩ := hex
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let j₁ := bad.min' hbad
      have hj₁_mem : j₁ ∈ bad := Finset.min'_mem bad hbad
      have hj₁_ne : (π j₁ : ℕ) ≠ (j₁ : ℕ) := (Finset.mem_filter.mp hj₁_mem).2
      have hlt_fixed : ∀ j : Fin m, j < j₁ → (π j : ℕ) = (j : ℕ) := by
        intro j hj
        by_contra hne
        have hmem : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        exact (Finset.min'_le bad j hmem).not_gt hj
      let j₁' : Fin n := ⟨j₁.1, lt_of_lt_of_le j₁.2 hmn⟩
      have hj₁_lt : j₁' < π j₁ := by
        have hnot_lt : ¬ (π j₁ : ℕ) < (j₁ : ℕ) := by
          intro hlt
          let j0 : Fin m := ⟨(π j₁).1, lt_trans hlt j₁.2⟩
          have hj0_eq : (π j0 : ℕ) = (j0 : ℕ) := hlt_fixed j0 hlt
          have h1 : (π j0 : ℕ) = (π j₁ : ℕ) := hj0_eq
          have hinj : j0 = j₁ := π.injective (Fin.ext h1)
          exact hj₁_ne (by rw [← hinj]; exact hj0_eq)
        exact Fin.lt_def.mpr (lt_of_le_of_ne (not_lt.mp hnot_lt) (Ne.symm hj₁_ne))
      by_cases himg : ∃ j₂ : Fin m, π j₂ = j₁'
      · obtain ⟨j₂, hj₂⟩ := himg
        have hj₁_lt_j₂ : j₁ < j₂ := by
          by_contra hle
          rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
          · exact hj₁_ne (by simp [hj₂, j₁'])
          · have heq := hlt_fixed j₂ hlt
            have h1 : (j₂ : ℕ) = (j₁ : ℕ) := by rw [← heq, hj₂]
            exact hlt.ne (Fin.ext h1)
        let f' : Fin m → Fin n := fun j ↦ if j = j₁ then j₁' else if j = j₂ then π j₁ else π j
        have hf'_inj : Function.Injective f' := by
          intro a b hab
          by_cases ha1 : a = j₁ <;> by_cases hb1 : b = j₁
          · exact ha1.trans hb1.symm
          · subst ha1
            simp only [f', ↓reduceIte, hb1] at hab
            split_ifs at hab with hb2
            · exact absurd hab hj₁_lt.ne
            · exact absurd (π.injective (hab.symm.trans hj₂.symm)) hb2
          · subst hb1
            simp only [f', ↓reduceIte, ha1] at hab
            split_ifs at hab with ha2
            · exact absurd hab.symm hj₁_lt.ne
            · exact absurd (π.injective (hab.trans hj₂.symm)) ha2
          · simp only [f', ha1, hb1, ↓reduceIte] at hab
            by_cases ha2 : a = j₂ <;> by_cases hb2 : b = j₂
            · exact ha2.trans hb2.symm
            · subst ha2
              simp only [↓reduceIte, hb2] at hab
              exact absurd (π.injective hab).symm hb1
            · subst hb2
              simp only [ha2, ↓reduceIte] at hab
              exact absurd (π.injective hab) ha1
            · simp only [ha2, hb2, ↓reduceIte] at hab
              exact π.injective hab
        let π' : Fin m ↪ Fin n := ⟨f', hf'_inj⟩
        have hπ'1 : π' j₁ = j₁' := by simp [π', f']
        have hπ'2 : π' j₂ = π j₁ := by simp [π', f', hj₁_lt_j₂.ne']
        have hπ'other : ∀ j : Fin m, j ≠ j₁ → j ≠ j₂ → π' j = π j := by
          intro j h1 h2
          simp [π', f', h1, h2]
        have hsum_le : ∑ j : Fin m, u (π' j) * v j ≤ ∑ j : Fin m, u (π j) * v j := by
          have hsub : (∑ j : Fin m, u (π' j) * v j) - (∑ j : Fin m, u (π j) * v j) =
              (u j₁' - u (π j₁)) * (v j₁ - v j₂) := by
            rw [← Finset.sum_sub_distrib]
            have hrest : ∀ j ∈ Finset.univ, j ∉ ({j₁, j₂} : Finset (Fin m)) →
                u (π' j) * v j - u (π j) * v j = 0 := by
              intro j _ hj
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              rw [hπ'other j hj.1 hj.2, sub_self]
            rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin m))) hrest,
              Finset.sum_pair hj₁_lt_j₂.ne, hπ'1, hπ'2, hj₂]
            ring
          have hprod : (u j₁' - u (π j₁)) * (v j₁ - v j₂) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu hj₁_lt.le))
              (sub_nonneg.mpr (hv hj₁_lt_j₂.le))
          linarith
        let S' : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ (π' j : ℕ) = (j : ℕ))
        have hsub_S : insert j₁ S ⊆ S' := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, S, S'] at hj ⊢
          rcases hj with rfl | hjS
          · simp [hπ'1, j₁']
          · have hne1 : j ≠ j₁ := fun h ↦ hj₁_ne (h ▸ hjS)
            by_cases hne2 : j = j₂
            · subst hne2
              have heq12 : j = j₁ := Fin.ext (by rw [← hjS, hj₂])
              exact absurd heq12 hne1
            · rw [hπ'other j hne1 hne2, hjS]
        have hj₁_notMem_S : j₁ ∉ S := by simp [S, hj₁_ne]
        have hle_S' : S'.card ≤ m := (Finset.card_filter_le _ _).trans_eq (by simp)
        have hcard_S' : S.card + 1 ≤ S'.card := by
          rw [← Finset.card_insert_of_notMem hj₁_notMem_S]
          exact Finset.card_le_card hsub_S
        have hk' : m - S.card ≤ k + 1 := hk
        have hk'2 : m - S'.card ≤ k := by omega
        exact (ih π' hk'2).trans hsum_le
      · push Not at himg
        let f' : Fin m → Fin n := fun j ↦ if j = j₁ then j₁' else π j
        have hf'_inj : Function.Injective f' := by
          intro a b hab
          by_cases ha : a = j₁ <;> by_cases hb : b = j₁
          · exact ha.trans hb.symm
          · subst ha
            simp only [f', ↓reduceIte, hb] at hab
            exact absurd hab.symm (himg b)
          · subst hb
            simp only [f', ha, ↓reduceIte] at hab
            exact absurd hab (himg a)
          · simp only [f', ha, hb, ↓reduceIte] at hab
            exact π.injective hab
        let π' : Fin m ↪ Fin n := ⟨f', hf'_inj⟩
        have hπ'1 : π' j₁ = j₁' := by simp [π', f']
        have hπ'other : ∀ j : Fin m, j ≠ j₁ → π' j = π j := by
          intro j hj
          simp [π', f', hj]
        have hsum_le : ∑ j : Fin m, u (π' j) * v j ≤ ∑ j : Fin m, u (π j) * v j := by
          have hsub : (∑ j : Fin m, u (π' j) * v j) - (∑ j : Fin m, u (π j) * v j) =
              (u j₁' - u (π j₁)) * v j₁ := by
            rw [← Finset.sum_sub_distrib]
            have hrest : ∀ j ∈ Finset.univ, j ∉ ({j₁} : Finset (Fin m)) →
                u (π' j) * v j - u (π j) * v j = 0 := by
              intro j _ hj
              simp only [Finset.mem_singleton] at hj
              rw [hπ'other j hj, sub_self]
            rw [← Finset.sum_subset (Finset.subset_univ ({j₁} : Finset (Fin m))) hrest,
              Finset.sum_singleton, hπ'1]
            ring
          have hprod : (u j₁' - u (π j₁)) * v j₁ ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu hj₁_lt.le)) (hv0 j₁)
          linarith
        let S' : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ (π' j : ℕ) = (j : ℕ))
        have hsub_S : insert j₁ S ⊆ S' := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, S, S'] at hj ⊢
          rcases hj with rfl | hjS
          · simp [hπ'1, j₁']
          · have hne1 : j ≠ j₁ := fun h ↦ hj₁_ne (h ▸ hjS)
            rw [hπ'other j hne1, hjS]
        have hj₁_notMem_S : j₁ ∉ S := by simp [S, hj₁_ne]
        have hle_S' : S'.card ≤ m := (Finset.card_filter_le _ _).trans_eq (by simp)
        have hcard_S' : S.card + 1 ≤ S'.card := by
          rw [← Finset.card_insert_of_notMem hj₁_notMem_S]
          exact Finset.card_le_card hsub_S
        have hk' : m - S.card ≤ k + 1 := hk
        have hk'2 : m - S'.card ≤ k := by omega
        exact (ih π' hk'2).trans hsum_le

/-- Sorting suppliers non-decreasingly by effective cost and customers non-increasingly by demand
yields an injective customer-to-supplier assignment achieving `inst.rectCost A`. -/
theorem greedyEmbedding_isMin {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (hcard : Fintype.card J ≤ Fintype.card I)
    (A : Finset I) (σ : Fin (Fintype.card I) ≃ I) (τ : Fin (Fintype.card J) ≃ J)
    (hσ : Monotone (inst.effCost A ∘ σ)) (hτ : Antitone (inst.d ∘ τ)) :
    let π : J ↪ I := τ.symm.toEmbedding.trans
      ⟨fun r ↦ σ ⟨r.1, lt_of_lt_of_le r.2 hcard⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj (σ.injective h))⟩
    inst.rectAssignmentObj A π = inst.rectCost A := by
  intro π
  refine le_antisymm ?_ (inst.rectCost_le A π)
  refine le_csInf ⟨inst.rectAssignmentObj A π, ⟨π, rfl⟩⟩ ?_
  rintro _ ⟨π', rfl⟩
  let u : Fin (Fintype.card I) → ℝ := inst.effCost A ∘ σ
  let v : Fin (Fintype.card J) → ℝ := inst.d ∘ τ
  let ψ : Fin (Fintype.card J) ↪ Fin (Fintype.card I) :=
    τ.toEmbedding.trans (π'.trans σ.symm.toEmbedding)
  have hrearr := rect_rearrangement_aux u v hσ hτ (fun r ↦ inst.d_nonneg (τ r)) hcard
    (Fintype.card J) ψ (Nat.sub_le _ _)
  have h1 : inst.rectAssignmentObj A π =
      ∑ r : Fin (Fintype.card J), u ⟨r.1, lt_of_lt_of_le r.2 hcard⟩ * v r := by
    unfold AssignmentInstance.rectAssignmentObj
    rw [← Equiv.sum_comp τ (fun j ↦ inst.effCost A (π j) * inst.d j)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hπ : π (τ r) = σ ⟨r.1, lt_of_lt_of_le r.2 hcard⟩ := by
      change σ ⟨(τ.symm (τ r)).1, _⟩ = σ ⟨r.1, _⟩
      exact congrArg σ (Fin.ext (by simp))
    rw [hπ]
    rfl
  have h2 : inst.rectAssignmentObj A π' = ∑ r : Fin (Fintype.card J), u (ψ r) * v r := by
    unfold AssignmentInstance.rectAssignmentObj
    rw [← Equiv.sum_comp τ (fun j ↦ inst.effCost A (π' j) * inst.d j)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hψ : u (ψ r) = inst.effCost A (π' (τ r)) := by
      change inst.effCost A (σ (σ.symm (π' (τ r)))) = inst.effCost A (π' (τ r))
      rw [σ.apply_symm_apply]
    rw [hψ]
    rfl
  rw [h1, h2]
  exact hrearr

/-- Existence of a non-decreasing sorting equivalence for any finite real-valued family. -/
lemma exists_monotone_equiv {α : Type*} [Fintype α] (f : α → ℝ) :
    ∃ σ : Fin (Fintype.card α) ≃ α, Monotone (f ∘ σ) := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let σ : Fin (Fintype.card α) ≃ α := (Tuple.sort (f ∘ e.symm)).trans e.symm
  refine ⟨σ, fun i j hij ↦ ?_⟩
  exact Tuple.monotone_sort (f ∘ e.symm) hij

/-- Existence of a non-increasing sorting equivalence for any finite real-valued family. -/
lemma exists_antitone_equiv {α : Type*} [Fintype α] (f : α → ℝ) :
    ∃ τ : Fin (Fintype.card α) ≃ α, Antitone (f ∘ τ) := by
  obtain ⟨τ, hτ⟩ := exists_monotone_equiv (fun x ↦ -f x)
  exact ⟨τ, fun i j hij ↦ neg_le_neg_iff.mp (hτ hij)⟩

/-- In any balanced instance (`Fintype.card I = Fintype.card J`), pairing suppliers sorted
non-decreasingly by effective cost with customers sorted non-increasingly by demand achieves
`inst.cost A`. -/
theorem optMatching_of_sorted {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J)
    (A : Finset I) (σ : Fin (Fintype.card I) ≃ I) (τ : Fin (Fintype.card J) ≃ J)
    (hσ : Monotone (inst.effCost A ∘ σ)) (hτ : Antitone (inst.d ∘ τ)) :
    let eCard : Fin (Fintype.card I) ≃ Fin (Fintype.card J) := finCongr hcard
    inst.matchingObj A (σ.symm.trans (eCard.trans τ)) = inst.cost A := by
  intro eCard
  let M : I ≃ J := σ.symm.trans (eCard.trans τ)
  rw [inst.matchingObj_eq_rectAssignmentObj A M, inst.cost_eq_rectCost hcard A]
  have hgreedy := greedyEmbedding_isMin inst hcard.ge A σ τ hσ hτ
  rw [← hgreedy]
  unfold AssignmentInstance.rectAssignmentObj
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : M.symm.toEmbedding j =
      (τ.symm.toEmbedding.trans ⟨fun r ↦ σ ⟨r.1, lt_of_lt_of_le r.2 hcard.ge⟩,
        fun a b h ↦ Fin.ext (Fin.mk.inj (σ.injective h))⟩) j := by
    change σ (eCard.symm (τ.symm j)) = σ ⟨(τ.symm j).1, _⟩
    exact congrArg σ (Fin.ext rfl)
  rw [hidx]

/-- Canonical optimal perfect matching `M_A` for subset `A ⊆ I` obtained by greedy sorting. -/
noncomputable def AssignmentInstance.optMatching {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J)
    (A : Finset I) : I ≃ J :=
  let σ := Classical.choose (exists_monotone_equiv (inst.effCost A))
  let τ := Classical.choose (exists_antitone_equiv inst.d)
  σ.symm.trans ((finCongr hcard).trans τ)

/-- The canonical greedy matching `inst.optMatching hcard A` achieves `inst.cost A`. -/
theorem AssignmentInstance.matchingObj_optMatching {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J)
    (A : Finset I) :
    inst.matchingObj A (inst.optMatching hcard A) = inst.cost A := by
  exact optMatching_of_sorted inst hcard A
    (Classical.choose (exists_monotone_equiv (inst.effCost A)))
    (Classical.choose (exists_antitone_equiv inst.d))
    (Classical.choose_spec (exists_monotone_equiv (inst.effCost A)))
    (Classical.choose_spec (exists_antitone_equiv inst.d))

/-- For any rectangular instance (`Fintype.card J ≤ Fintype.card I`) and upgrade subset `A ⊆ I`,
greedy sorting yields an injective assignment minimizing `inst.rectAssignmentObj A`. -/
theorem exists_greedyAssignment_min {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (hcard : Fintype.card J ≤ Fintype.card I) (A : Finset I) :
    ∃ π : J ↪ I, inst.rectAssignmentObj A π = inst.rectCost A ∧
      ∀ π' : J ↪ I, inst.rectAssignmentObj A π ≤ inst.rectAssignmentObj A π' := by
  obtain ⟨σ, hσ⟩ := exists_monotone_equiv (inst.effCost A)
  obtain ⟨τ, hτ⟩ := exists_antitone_equiv inst.d
  refine ⟨_, greedyEmbedding_isMin inst hcard A σ τ hσ hτ, fun π' ↦ ?_⟩
  rw [greedyEmbedding_isMin inst hcard A σ τ hσ hτ]
  exact inst.rectCost_le A π'

end GreedyAssignment

end Papers.arxiv_2504_07663
