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

public import Papers.arxiv_2504_07663.VertexDecomposition
public import Papers.arxiv_2504_07663.Redistribution
public import PaperLib.Combinatorics.Optimization.BipartiteAssignment
public import Mathlib.Analysis.Convex.Function

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multiplicative Assignment with Upgrades: Main Integrality Theorem and Combinatorial Algorithm

Formalizes the main LP-vertex integrality theorem combining vertex-edge matching decomposition with
alternating redistribution, together with the fixed-cardinality optimal cost function `h(k')`,
its discrete secant and piecewise-linear convexity on `[0, |I|]`, weakly optimal pairs, the
Lagrangian relaxation `g_{A, B}`, extreme sets, unconstrained penalized bipartite matching
minimization, and the `≤ |I|`-iteration combinatorial algorithm from Sections 3 and 4 of
Alexander Armbruster, Lars Rohwedder, Stefan Weltge, Andreas Wiese, and Ruilong Zhang,
*Multiplicative assignment with upgrades* (`arXiv:2504.07663v1`).

## Main declarations

* `Papers.arxiv_2504_07663.exists_optimal_integral_extremePoint`,
  `Papers.arxiv_2504_07663.exists_subset_card_le_cost_eq_optLPVal`,
  `Papers.arxiv_2504_07663.exists_subset_card_eq_cost_eq_optLPVal`: existence of an optimal
  integral vertex of `lpPolytope inst` and attainment of `optLPVal inst` by an upgrade subset of
  cardinality at most `k` and of exact cardinality `k`.
* `Papers.arxiv_2504_07663.AssignmentInstance.withBudget`,
  `Papers.arxiv_2504_07663.cardOptCost`,
  `Papers.arxiv_2504_07663.cardOptCost_eq_optLPVal_withBudget`,
  `Papers.arxiv_2504_07663.cardOptCost_antitoneOn`: optimal fixed-cardinality cost `h(k')`, its
  identification with `optLPVal` at budget `k'`, and monotonicity in `k'`.
* `Papers.arxiv_2504_07663.cardOptCost_convex_secant`,
  `Papers.arxiv_2504_07663.cardOptCostInterp`,
  `Papers.arxiv_2504_07663.convexOn_cardOptCostInterp`: discrete secant convexity of `cardOptCost`
  and convexity of its piecewise-linear interpolation on `[0, |I|]`.
* `Papers.arxiv_2504_07663.IsWeaklyOptimalPair`,
  `Papers.arxiv_2504_07663.lagrangianPenalty`,
  `Papers.arxiv_2504_07663.lagrangianCost`,
  `Papers.arxiv_2504_07663.IsExtremeSet`,
  `Papers.arxiv_2504_07663.isOptimalPair_of_not_exists_isExtremeSet`: weakly optimal pairs,
  Lagrangian cost `g_{A, B}`, extreme sets, and optimality of `(A, B)` in the absence of extreme
  sets.
* `Papers.arxiv_2504_07663.penalizedEdgeWeight`,
  `Papers.arxiv_2504_07663.penalizedUpgradeSet`,
  `Papers.arxiv_2504_07663.lagrangian_minimizer_via_matching`,
  `Papers.arxiv_2504_07663.cost_le_of_isMin_lagrangianCost_of_card_eq`,
  `Papers.arxiv_2504_07663.combinatorial_pair_step`,
  `Papers.arxiv_2504_07663.combinatorial_opt_pair_or_subset`,
  `Papers.arxiv_2504_07663.combinatorial_opt_pair_or_integral`: unconstrained penalized matching
  characterization of Lagrangian minimizers and iterative combinatorial convergence.
* `Papers.arxiv_2504_07663.redDecreaseInst`,
  `Papers.arxiv_2504_07663.redDecreaseInst_not_lagrangianMin_of_decreasedRedCost`: `2 × 2`
  counterexample showing that decreasing (rather than increasing) red-edge costs by
  `(cost(A) - cost(B)) / (|B| - |A|)` fails to minimize `g_{A, B}`.

## Source correspondence

* `main.tex`, Section 3:
  * Main integrality theorem `\label{thmMain}` (lines 386–390, 644–646):
    `exists_optimal_integral_extremePoint`, `exists_subset_card_le_cost_eq_optLPVal`,
    `exists_subset_card_eq_cost_eq_optLPVal`.
* `main.tex`, Section 4 (`\label{secCombinatorial}`,
  lines 1001–1136):
  * Function `h(k')` and convexity `\label{lem8928916861}` (lines 1012–1032): `cardOptCost`,
    `cardOptCost_antitoneOn`, `cardOptCost_convex_secant`, `cardOptCostInterp`,
    `convexOn_cardOptCostInterp`.
  * Weakly optimal pairs, `g_{A, B}`, equality observation, and `\label{lem:checkXstar}`
    (lines 1033–1090): `IsWeaklyOptimalPair`, `isWeaklyOptimalPair_empty_univ`, `lagrangianCost`,
    `lagrangianCost_self_eq`, `lagrangianCost_le_of_card_le_or_ge`, `IsExtremeSet`,
    `isOptimalPair_of_not_exists_isExtremeSet`.
  * Auxiliary matching `\label{lem4hg893hg9g}`, and `≤ |I|`-step
    convergence (lines 1099–1136): `penalizedEdgeWeight`, `penalizedUpgradeSet`,
    `lagrangian_minimizer_via_matching`, `cost_le_of_isMin_lagrangianCost_of_card_eq`,
    `combinatorial_pair_step`, `combinatorial_opt_pair_or_subset`,
    `combinatorial_opt_pair_or_integral`.

## Formalization Notes

* In `main.tex` (lines 1104–1105, preceding `\label{lem4hg893hg9g}`),
  the construction of the auxiliary weighted bipartite matching instance states that the cost of
  each red edge is *decreased* by `(cost(A) - cost(B)) / (|B| - |A|)`. Because line 1050 defines
  `g_{A, B}(X) := cost(X) + ((cost(A) - cost(B)) / (|B| - |A|)) * |X|` with a nonnegative additive
  penalty per red edge, each red edge cost `b_i * d_j` must be *increased* by
  `(cost(A) - cost(B)) / (|B| - |A|)` (`penalizedEdgeWeight`); decreasing red-edge costs makes red
  edges strictly cheaper than blue edges at every supplier in `redDecreaseInst` (`X = Finset.univ`),
  which does not minimize `g_{A, B}` (`redDecreaseInst_not_lagrangianMin_of_decreasedRedCost`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_07663

open Finset Function

/-! ### Main integrality theorem for `P(k)` -/

section MainIntegrality

/-- For every balanced instance of the multiplicative assignment problem with upgrades, the LP
relaxation polytope `lpPolytope inst` admits an optimal extreme point (vertex) that is
`{0, 1}`-integral. -/
theorem exists_optimal_integral_extremePoint {I J : Type*} [Fintype I] [Fintype J]
    (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) :
    ∃ z ∈ Set.extremePoints ℝ (lpPolytope inst), isIntegralVec z ∧ IsOptimalLP inst z := by
  classical
  obtain ⟨z₀, hz₀_ext, hz₀_opt⟩ := exists_isOptimalLP_extremePoint inst hcard
  by_cases hz₀_int : isIntegralVec z₀
  · exact ⟨z₀, hz₀_ext, hz₀_int, hz₀_opt⟩
  · obtain ⟨A, B, M_A, M_B, t, hAk, hkB, _, ht_eq, hzt, hMA, hMB, _, _⟩ :=
      vertex_edge_matchings inst hcard hz₀_ext hz₀_int hz₀_opt
    have hoptAB : IsOptimalPair inst A B :=
      isOptimalPair_of_vertex_edge_matchings inst hcard hz₀_opt hAk hkB ht_eq hzt hMA hMB
    obtain ⟨S, _, hextS, hLPS⟩ := exists_optimal_integral_of_isOptimalPair inst hcard hoptAB
    exact ⟨chiMatching S (inst.optMatching hcard S), hextS,
      isIntegralVec_chiMatching S (inst.optMatching hcard S), hLPS⟩

/-- In every balanced instance, there exists a supplier subset `S ⊆ I` with `|S| ≤ k` whose optimal
matching cost `inst.cost S` equals the optimal LP relaxation value `optLPVal inst`. -/
theorem exists_subset_card_le_cost_eq_optLPVal {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) :
    ∃ S : Finset I, S.card ≤ inst.k ∧ inst.cost S = optLPVal inst := by
  classical
  obtain ⟨z, hz_ext, hz_int, hz_opt⟩ := exists_optimal_integral_extremePoint inst hcard
  have hz_lp : z ∈ lpPolytope inst := hz_ext.1
  obtain ⟨S, M, rfl⟩ :=
    exists_chiMatching_of_isIntegralVec ((mem_lpPolytope_iff.mp hz_lp).1) hz_int
  have hSk : S.card ≤ inst.k := (chiMatching_mem_lpPolytope_iff inst S M).mp hz_lp
  have hobj_eq : lpObj inst (chiMatching S M) = optLPVal inst :=
    (isOptimalLP_iff_lpObj_eq_optLPVal inst hz_lp).mp hz_opt
  rw [lpObj_chiMatching] at hobj_eq
  refine ⟨S, hSk, le_antisymm ?_ (optLPVal_le_cost inst hcard hSk)⟩
  exact (inst.cost_le S M).trans_eq hobj_eq

/-- In every balanced instance, there exists a supplier subset `S ⊆ I` of exact cardinality
`|S| = k` whose optimal matching cost `inst.cost S` equals `optLPVal inst`. -/
theorem exists_subset_card_eq_cost_eq_optLPVal {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) :
    ∃ S : Finset I, S.card = inst.k ∧ inst.cost S = optLPVal inst := by
  obtain ⟨S₀, hS₀_le, hS₀_cost⟩ := exists_subset_card_le_cost_eq_optLPVal inst hcard
  have hdiff_le : inst.k - S₀.card ≤ (Finset.univ \ S₀).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_univ]
    exact Nat.sub_le_sub_right inst.k_le_card S₀.card
  obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hdiff_le
  let S : Finset I := S₀ ∪ D
  have hdisj : Disjoint S₀ D :=
    Finset.disjoint_of_subset_right hD_sub disjoint_sdiff_self_right
  have hS_card : S.card = inst.k := by
    rw [Finset.card_union_of_disjoint hdisj, hD_card, Nat.add_sub_of_le hS₀_le]
  refine ⟨S, hS_card, le_antisymm ?_ (optLPVal_le_cost inst hcard hS_card.le)⟩
  exact (inst.cost_mono hcard Finset.subset_union_left).trans_eq hS₀_cost

end MainIntegrality

/-! ### Fixed-cardinality optimal cost `h(k')` and convexity -/

section CardOptCostAndConvexity

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Copy of an assignment instance `inst` with its supplier upgrade budget replaced by `k'`
(`k' ≤ Fintype.card I`), keeping all unit costs `b, c` and customer demands `d` unchanged. -/
def AssignmentInstance.withBudget (inst : AssignmentInstance I J) (k' : ℕ)
    (hk' : k' ≤ Fintype.card I) : AssignmentInstance I J where
  b := inst.b
  c := inst.c
  d := inst.d
  k := k'
  b_nonneg := inst.b_nonneg
  b_le_c := inst.b_le_c
  d_nonneg := inst.d_nonneg
  k_le_card := hk'

@[simp]
lemma AssignmentInstance.withBudget_b (inst : AssignmentInstance I J) (k' : ℕ)
    (hk' : k' ≤ Fintype.card I) :
    (inst.withBudget k' hk').b = inst.b := by
  rfl

@[simp]
lemma AssignmentInstance.withBudget_c (inst : AssignmentInstance I J) (k' : ℕ)
    (hk' : k' ≤ Fintype.card I) :
    (inst.withBudget k' hk').c = inst.c := by
  rfl

@[simp]
lemma AssignmentInstance.withBudget_d (inst : AssignmentInstance I J) (k' : ℕ)
    (hk' : k' ≤ Fintype.card I) :
    (inst.withBudget k' hk').d = inst.d := by
  rfl

@[simp]
lemma AssignmentInstance.withBudget_k (inst : AssignmentInstance I J) (k' : ℕ)
    (hk' : k' ≤ Fintype.card I) :
    (inst.withBudget k' hk').k = k' := by
  rfl

@[simp]
lemma AssignmentInstance.withBudget_self (inst : AssignmentInstance I J) :
    inst.withBudget inst.k inst.k_le_card = inst := by
  ext <;> rfl

section WithDecidableEqI

variable [DecidableEq I]

@[simp]
lemma AssignmentInstance.withBudget_effCost (inst : AssignmentInstance I J) (k' : ℕ)
    (hk' : k' ≤ Fintype.card I) (A : Finset I) (i : I) :
    (inst.withBudget k' hk').effCost A i = inst.effCost A i := by
  simp [AssignmentInstance.effCost_def]

@[simp]
lemma AssignmentInstance.withBudget_matchingObj (inst : AssignmentInstance I J) (k' : ℕ)
    (hk' : k' ≤ Fintype.card I) (A : Finset I) (M : I ≃ J) :
    (inst.withBudget k' hk').matchingObj A M = inst.matchingObj A M := by
  simp [AssignmentInstance.matchingObj_def]

@[simp]
lemma AssignmentInstance.withBudget_cost (inst : AssignmentInstance I J) (k' : ℕ)
    (hk' : k' ≤ Fintype.card I) (A : Finset I) :
    (inst.withBudget k' hk').cost A = inst.cost A := by
  rw [AssignmentInstance.cost_def, AssignmentInstance.cost_def]
  congr 2
  ext M
  exact inst.withBudget_matchingObj k' hk' A M

@[simp]
lemma pairInterpCost_withBudget (inst : AssignmentInstance I J) (k' : ℕ)
    (hk' : k' ≤ Fintype.card I) (A B : Finset I) (m : ℕ) :
    pairInterpCost (inst.withBudget k' hk') A B m = pairInterpCost inst A B m := by
  simp [pairInterpCost_def]

/-- Minimum assignment cost `h(k') = min {cost(X) : X ⊆ I, |X| = k'}` over all supplier subsets of
exact cardinality `k'` (taking value `0` when `Fintype.card I < k'`). -/
noncomputable def cardOptCost (inst : AssignmentInstance I J) (k' : ℕ) : ℝ :=
  if hk' : k' ≤ Fintype.card I then
    ((Finset.univ : Finset I).powersetCard k').inf'
      (Finset.powersetCard_nonempty.mpr (by simpa using hk')) inst.cost
  else 0

lemma cardOptCost_def (inst : AssignmentInstance I J) (k' : ℕ) :
    cardOptCost inst k' =
      if hk' : k' ≤ Fintype.card I then
        ((Finset.univ : Finset I).powersetCard k').inf'
          (Finset.powersetCard_nonempty.mpr (by simpa using hk')) inst.cost
      else 0 := by
  rfl

lemma cardOptCost_of_gt (inst : AssignmentInstance I J) {k' : ℕ} (hk' : Fintype.card I < k') :
    cardOptCost inst k' = 0 := by
  have hnot : ¬ k' ≤ Fintype.card I := not_le_of_gt hk'
  rw [cardOptCost_def]
  simp only [hnot, ↓reduceDIte]

/-- Every supplier subset `X ⊆ I` of cardinality `k'` has cost at least `cardOptCost inst k'`. -/
lemma cardOptCost_le_cost (inst : AssignmentInstance I J) {X : Finset I} {k' : ℕ}
    (hX : X.card = k') :
    cardOptCost inst k' ≤ inst.cost X := by
  have hk' : k' ≤ Fintype.card I := hX ▸ Finset.card_le_univ X
  rw [cardOptCost_def]
  simp only [hk', ↓reduceDIte]
  exact Finset.inf'_le inst.cost (Finset.mem_powersetCard_univ.mpr hX)

lemma le_cardOptCost_iff (inst : AssignmentInstance I J) {k' : ℕ} (hk' : k' ≤ Fintype.card I)
    (r : ℝ) :
    r ≤ cardOptCost inst k' ↔ ∀ X : Finset I, X.card = k' → r ≤ inst.cost X := by
  rw [cardOptCost_def]
  simp only [hk', ↓reduceDIte, Finset.le_inf'_iff]
  exact ⟨fun h X hX ↦ h X (Finset.mem_powersetCard_univ.mpr hX),
    fun h X hX ↦ h X (Finset.mem_powersetCard_univ.mp hX)⟩

/-- For every `k' ≤ Fintype.card I`, there exists a supplier subset `X ⊆ I` of cardinality `k'`
attaining `cardOptCost inst k'`. -/
theorem exists_card_eq_cost_eq_cardOptCost (inst : AssignmentInstance I J) {k' : ℕ}
    (hk' : k' ≤ Fintype.card I) :
    ∃ X : Finset I, X.card = k' ∧ inst.cost X = cardOptCost inst k' := by
  rw [cardOptCost_def]
  simp only [hk', ↓reduceDIte]
  have hne : ((Finset.univ : Finset I).powersetCard k').Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk')
  obtain ⟨X, hX_mem, hX_eq⟩ := Finset.exists_mem_eq_inf' hne inst.cost
  exact ⟨X, Finset.mem_powersetCard_univ.mp hX_mem, hX_eq.symm⟩

@[simp]
lemma cardOptCost_zero (inst : AssignmentInstance I J) :
    cardOptCost inst 0 = inst.cost ∅ := by
  obtain ⟨X, hX_card, hX_eq⟩ := exists_card_eq_cost_eq_cardOptCost inst (Nat.zero_le _)
  rw [Finset.card_eq_zero.mp hX_card] at hX_eq
  exact hX_eq.symm

@[simp]
lemma cardOptCost_card_univ (inst : AssignmentInstance I J) :
    cardOptCost inst (Fintype.card I) = inst.cost Finset.univ := by
  obtain ⟨X, hX_card, hX_eq⟩ := exists_card_eq_cost_eq_cardOptCost inst le_rfl
  have hX_univ : X = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ X) (by simp [hX_card])
  rw [hX_univ] at hX_eq
  exact hX_eq.symm

lemma cardOptCost_nonneg (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J)
    (k' : ℕ) :
    0 ≤ cardOptCost inst k' := by
  by_cases hk' : k' ≤ Fintype.card I
  · obtain ⟨X, _, hX_eq⟩ := exists_card_eq_cost_eq_cardOptCost inst hk'
    exact hX_eq ▸ inst.cost_nonneg hcard X
  · rw [cardOptCost_of_gt inst (not_le.mp hk')]

/-- For every `k' ≤ Fintype.card I` in a balanced instance, the fixed-cardinality minimum cost
`cardOptCost inst k'` equals the LP relaxation optimum `optLPVal (inst.withBudget k' hk')`. -/
theorem cardOptCost_eq_optLPVal_withBudget (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {k' : ℕ} (hk' : k' ≤ Fintype.card I) :
    cardOptCost inst k' = optLPVal (inst.withBudget k' hk') := by
  obtain ⟨S, hS_card, hS_cost⟩ :=
    exists_subset_card_eq_cost_eq_optLPVal (inst.withBudget k' hk') hcard
  rw [AssignmentInstance.withBudget_k] at hS_card
  rw [AssignmentInstance.withBudget_cost] at hS_cost
  obtain ⟨X, hX_card, hX_cost⟩ := exists_card_eq_cost_eq_cardOptCost inst hk'
  refine le_antisymm ((cardOptCost_le_cost inst hS_card).trans_eq hS_cost) ?_
  have hle := optLPVal_le_cost (inst.withBudget k' hk') hcard
    (by simpa using hX_card.le)
  rwa [AssignmentInstance.withBudget_cost, hX_cost] at hle

/-- In a balanced instance, `cardOptCost inst inst.k` equals `optLPVal inst`. -/
theorem cardOptCost_eq_optLPVal (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) :
    cardOptCost inst inst.k = optLPVal inst := by
  rw [cardOptCost_eq_optLPVal_withBudget inst hcard inst.k_le_card,
    AssignmentInstance.withBudget_self]

/-- Allowing more supplier upgrades cannot increase the optimal cost: `cardOptCost inst` is
antitone on `{0, ..., Fintype.card I}`. -/
theorem cardOptCost_antitoneOn (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {k₁ k₂ : ℕ}
    (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ Fintype.card I) :
    cardOptCost inst k₂ ≤ cardOptCost inst k₁ := by
  obtain ⟨X₁, hX₁_card, hX₁_cost⟩ := exists_card_eq_cost_eq_cardOptCost inst (hk₁₂.trans hk₂)
  have hdiff_le : k₂ - k₁ ≤ (Finset.univ \ X₁).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X₁), Finset.card_univ, hX₁_card]
    exact Nat.sub_le_sub_right hk₂ k₁
  obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hdiff_le
  let X₂ : Finset I := X₁ ∪ D
  have hdisj : Disjoint X₁ D :=
    Finset.disjoint_of_subset_right hD_sub disjoint_sdiff_self_right
  have hX₂_card : X₂.card = k₂ := by
    rw [Finset.card_union_of_disjoint hdisj, hX₁_card, hD_card, Nat.add_sub_of_le hk₁₂]
  calc cardOptCost inst k₂
      ≤ inst.cost X₂ := cardOptCost_le_cost inst hX₂_card
    _ ≤ inst.cost X₁ := inst.cost_mono hcard Finset.subset_union_left
    _ = cardOptCost inst k₁ := hX₁_cost

/-- Discrete secant convexity of `cardOptCost`: for all integers `0 ≤ k_A < k_B < k_C ≤ |I|` in a
balanced instance, `h(k_B)` is at most the convex combination of `h(k_A)` and `h(k_C)`. -/
theorem cardOptCost_convex_secant (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {k_A k_B k_C : ℕ}
    (hkAB : k_A < k_B) (hkBC : k_B < k_C) (hkC : k_C ≤ Fintype.card I) :
    cardOptCost inst k_B ≤
      (((k_C : ℝ) - k_B) / ((k_C : ℝ) - k_A)) * cardOptCost inst k_A +
      (((k_B : ℝ) - k_A) / ((k_C : ℝ) - k_A)) * cardOptCost inst k_C := by
  have hkB : k_B ≤ Fintype.card I := hkBC.le.trans hkC
  have hkA : k_A ≤ Fintype.card I := hkAB.le.trans hkB
  obtain ⟨A, hA_card, hA_cost⟩ := exists_card_eq_cost_eq_cardOptCost inst hkA
  obtain ⟨C, hC_card, hC_cost⟩ := exists_card_eq_cost_eq_cardOptCost inst hkC
  let instB := inst.withBudget k_B hkB
  have hLP_eq : cardOptCost inst k_B = optLPVal instB :=
    cardOptCost_eq_optLPVal_withBudget inst hcard hkB
  have hLP_le : optLPVal instB ≤ pairInterpCost instB A C k_B :=
    optLPVal_le_pairInterpCost instB hcard (by simpa [instB, hA_card] using hkAB)
      (by simpa [instB, hC_card] using hkBC)
  rw [hLP_eq]
  refine hLP_le.trans_eq ?_
  rw [pairInterpCost_withBudget, pairInterpCost_def, hA_card, hC_card, hA_cost, hC_cost]

/-- Unit-step slopes `h(m + 1) - h(m)` of `cardOptCost` are non-decreasing for `m + 1 ≤ |I|`. -/
lemma cardOptCost_slope_mono (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {m₁ m₂ : ℕ}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ + 1 ≤ Fintype.card I) :
    cardOptCost inst (m₁ + 1) - cardOptCost inst m₁ ≤
      cardOptCost inst (m₂ + 1) - cardOptCost inst m₂ := by
  have hadj : ∀ r : ℕ, r + 2 ≤ Fintype.card I →
      cardOptCost inst (r + 1) - cardOptCost inst r ≤
        cardOptCost inst (r + 2) - cardOptCost inst (r + 1) := by
    intro r hr
    have hsec := cardOptCost_convex_secant inst hcard (Nat.lt_succ_self r)
      (Nat.lt_succ_self (r + 1)) hr
    have h1 : (((r + 2 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ)) / (((r + 2 : ℕ) : ℝ) - (r : ℝ)) = 1 / 2 := by
      push_cast
      ring
    have h2 : (((r + 1 : ℕ) : ℝ) - (r : ℝ)) / (((r + 2 : ℕ) : ℝ) - (r : ℝ)) = 1 / 2 := by
      push_cast
      ring
    rw [h1, h2] at hsec
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm₁₂
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    have hstep := hadj (m₁ + d) (by omega)
    have heq1 : m₁ + (d + 1) = m₁ + d + 1 := by omega
    have heq2 : m₁ + d + 1 + 1 = m₁ + d + 2 := by omega
    rw [heq1, heq2]
    exact hprev.trans hstep

/-- Piecewise-linear interpolation of `cardOptCost inst` across `[0, Fintype.card I]`, affine on
each unit interval `[m, m + 1]` (`0 ≤ m < Fintype.card I`) and agreeing with `cardOptCost inst k'`
at every integer `0 ≤ k' ≤ Fintype.card I`. -/
noncomputable def cardOptCostInterp (inst : AssignmentInstance I J) (x : ℝ) : ℝ :=
  if Fintype.card I ≤ ⌊x⌋₊ then
    cardOptCost inst (Fintype.card I)
  else
    let m := ⌊x⌋₊
    (1 - (x - (m : ℝ))) * cardOptCost inst m + (x - (m : ℝ)) * cardOptCost inst (m + 1)

lemma cardOptCostInterp_def (inst : AssignmentInstance I J) (x : ℝ) :
    cardOptCostInterp inst x =
      if Fintype.card I ≤ ⌊x⌋₊ then
        cardOptCost inst (Fintype.card I)
      else
        let m := ⌊x⌋₊
        (1 - (x - (m : ℝ))) * cardOptCost inst m + (x - (m : ℝ)) * cardOptCost inst (m + 1) := by
  rfl

/-- `cardOptCostInterp inst` agrees with `cardOptCost inst` at every integer `k' ≤ |I|`. -/
@[simp]
lemma cardOptCostInterp_natCast (inst : AssignmentInstance I J) {k' : ℕ}
    (hk' : k' ≤ Fintype.card I) :
    cardOptCostInterp inst (k' : ℝ) = cardOptCost inst k' := by
  rw [cardOptCostInterp_def, Nat.floor_natCast]
  split_ifs with hge
  · exact congrArg (cardOptCost inst) (le_antisymm hk' hge).symm
  · simp

/-- On each unit interval `[m, m + 1]` (`m < Fintype.card I`), `cardOptCostInterp inst` linearly
interpolates between `cardOptCost inst m` and `cardOptCost inst (m + 1)`. -/
lemma cardOptCostInterp_add_of_mem_Icc (inst : AssignmentInstance I J) {m : ℕ}
    (hm : m < Fintype.card I) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cardOptCostInterp inst ((m : ℝ) + t) =
      (1 - t) * cardOptCost inst m + t * cardOptCost inst (m + 1) := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · have hcast : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, cardOptCostInterp_natCast inst hm]
    ring
  · have hnn : 0 ≤ (m : ℝ) + t := add_nonneg (Nat.cast_nonneg m) ht.1
    have hfloor : ⌊(m : ℝ) + t⌋₊ = m :=
      (Nat.floor_eq_iff hnn).mpr ⟨by linarith [ht.1], by linarith⟩
    have hnot : ¬ Fintype.card I ≤ m := not_le_of_gt hm
    rw [cardOptCostInterp_def, hfloor]
    simp only [hnot, ↓reduceIte]
    ring

private lemma telescope_sub_Ico (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (f (r + 1) - f r) = f b - f a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = a + d + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih (by omega)]
    ring

private lemma affinePiece_le_of_slope_mono (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {m₀ m₁ : ℕ}
    (hm₀ : m₀ < Fintype.card I) (hm₁ : m₁ < Fintype.card I) {x : ℝ}
    (hx_lo : (m₁ : ℝ) ≤ x) (hx_hi : x ≤ (m₁ : ℝ) + 1) :
    cardOptCost inst m₀ + (cardOptCost inst (m₀ + 1) - cardOptCost inst m₀) * (x - (m₀ : ℝ)) ≤
      cardOptCost inst m₁ + (cardOptCost inst (m₁ + 1) - cardOptCost inst m₁) * (x - (m₁ : ℝ)) := by
  let h := cardOptCost inst
  let s : ℕ → ℝ := fun r ↦ h (r + 1) - h r
  change h m₀ + s m₀ * (x - (m₀ : ℝ)) ≤ h m₁ + s m₁ * (x - (m₁ : ℝ))
  rcases lt_trichotomy m₀ m₁ with hlt | rfl | hgt
  · have hsum_le : ((m₁ - m₀ : ℕ) : ℝ) * s m₀ ≤ ∑ r ∈ Finset.Ico m₀ m₁, s r := by
      have hcard_Ico : ((Finset.Ico m₀ m₁).card : ℝ) * s m₀ = ∑ _r ∈ Finset.Ico m₀ m₁, s m₀ := by
        simp
      rw [Nat.card_Ico] at hcard_Ico
      rw [hcard_Ico]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hr_mem := Finset.mem_Ico.mp hr
      exact cardOptCost_slope_mono inst hcard hr_mem.1 (by omega)
    rw [telescope_sub_Ico h hlt.le, Nat.cast_sub hlt.le] at hsum_le
    have hsm : s m₀ ≤ s m₁ := cardOptCost_slope_mono inst hcard hlt.le hm₁
    have hmul : s m₀ * (x - (m₁ : ℝ)) ≤ s m₁ * (x - (m₁ : ℝ)) :=
      mul_le_mul_of_nonneg_right hsm (sub_nonneg.mpr hx_lo)
    linarith
  · exact le_rfl
  · have hm₁_succ : m₁ + 1 ≤ m₀ := hgt
    have hsum_ge : ∑ r ∈ Finset.Ico (m₁ + 1) m₀, s r ≤ ((m₀ - (m₁ + 1) : ℕ) : ℝ) * s m₀ := by
      have hcard_Ico :
          ((Finset.Ico (m₁ + 1) m₀).card : ℝ) * s m₀ = ∑ _r ∈ Finset.Ico (m₁ + 1) m₀, s m₀ := by
        simp
      rw [Nat.card_Ico] at hcard_Ico
      rw [hcard_Ico]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hr_mem := Finset.mem_Ico.mp hr
      exact cardOptCost_slope_mono inst hcard hr_mem.2.le hm₀
    rw [telescope_sub_Ico h hm₁_succ, Nat.cast_sub hm₁_succ, Nat.cast_add, Nat.cast_one] at hsum_ge
    have hsm : s m₁ ≤ s m₀ := cardOptCost_slope_mono inst hcard hgt.le hm₀
    have hmul : s m₀ * (x - ((m₁ : ℝ) + 1)) ≤ s m₁ * (x - ((m₁ : ℝ) + 1)) :=
      mul_le_mul_of_nonpos_right hsm (by linarith)
    have hid : h (m₁ + 1) - h m₁ = s m₁ := rfl
    linarith

private lemma cardOptCostInterp_eq_sup_affine (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) (hne : 0 < Fintype.card I)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Fintype.card I : ℝ)) :
    cardOptCostInterp inst x =
      (Finset.range (Fintype.card I)).sup' (Finset.nonempty_range_iff.mpr hne.ne')
        (fun m ↦ cardOptCost inst m +
          (cardOptCost inst (m + 1) - cardOptCost inst m) * (x - (m : ℝ))) := by
  let n := Fintype.card I
  let L : ℕ → ℝ := fun m ↦
    cardOptCost inst m + (cardOptCost inst (m + 1) - cardOptCost inst m) * (x - (m : ℝ))
  by_cases htop : n ≤ ⌊x⌋₊
  · have hx_ge : (n : ℝ) ≤ x := (Nat.cast_le.mpr htop).trans (Nat.floor_le hx.1)
    have hx_eq : x = (n : ℝ) := le_antisymm hx.2 hx_ge
    let m₁ := n - 1
    have hm₁_lt : m₁ < n := Nat.sub_lt hne Nat.one_pos
    have hm₁_succ : m₁ + 1 = n := Nat.sub_add_cancel hne
    have hval : cardOptCostInterp inst x = L m₁ := by
      rw [cardOptCostInterp_def]
      simp only [n, htop, ↓reduceIte]
      dsimp only [L]
      rw [hm₁_succ, hx_eq, Nat.cast_sub hne, Nat.cast_one]
      ring
    rw [hval]
    refine le_antisymm (Finset.le_sup' L (Finset.mem_range.mpr hm₁_lt)) ?_
    rw [Finset.sup'_le_iff]
    intro m₀ hm₀
    refine affinePiece_le_of_slope_mono inst hcard (Finset.mem_range.mp hm₀) hm₁_lt ?_ ?_
    · rw [hx_eq, Nat.cast_sub hne, Nat.cast_one]
      linarith
    · rw [hx_eq, Nat.cast_sub hne, Nat.cast_one]
      linarith
  · have hm₁_lt : ⌊x⌋₊ < n := not_le.mp htop
    let m₁ := ⌊x⌋₊
    have hval : cardOptCostInterp inst x = L m₁ := by
      rw [cardOptCostInterp_def]
      simp only [n, htop, ↓reduceIte]
      dsimp only [L, m₁]
      ring
    rw [hval]
    refine le_antisymm (Finset.le_sup' L (Finset.mem_range.mpr hm₁_lt)) ?_
    rw [Finset.sup'_le_iff]
    intro m₀ hm₀
    exact affinePiece_le_of_slope_mono inst hcard (Finset.mem_range.mp hm₀) hm₁_lt
      (Nat.floor_le hx.1) (Nat.lt_floor_add_one x).le

private lemma convexOn_finset_sup' {α : Type*} {s : Set ℝ} (t : Finset α)
    (ht : t.Nonempty) (f : α → ℝ → ℝ) (hf : ∀ a ∈ t, ConvexOn ℝ s (f a)) :
    ConvexOn ℝ s (fun x ↦ t.sup' ht (fun a ↦ f a x)) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact absurd rfl ht.ne_empty
  | @insert a t hat ih =>
    by_cases ht_ne : t.Nonempty
    · have hhead : ConvexOn ℝ s (f a) := hf a (Finset.mem_insert_self a t)
      have htail : ConvexOn ℝ s (fun x ↦ t.sup' ht_ne (fun b ↦ f b x)) :=
        ih ht_ne (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
      exact (hhead.sup htail).congr fun x _ ↦ (Finset.sup'_insert ht_ne (fun b ↦ f b x)).symm
    · have ht_emp : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht_ne
      subst ht_emp
      exact (hf a (Finset.mem_singleton_self a)).congr fun x _ ↦ by simp

/-- The piecewise-linear interpolation `cardOptCostInterp inst` of `h(k')` is convex on
`[0, Fintype.card I]`. -/
theorem convexOn_cardOptCostInterp (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) (Fintype.card I : ℝ)) (cardOptCostInterp inst) := by
  let S := Set.Icc (0 : ℝ) (Fintype.card I : ℝ)
  by_cases hne : 0 < Fintype.card I
  · have hpiece : ∀ m ∈ Finset.range (Fintype.card I),
        ConvexOn ℝ S (fun x ↦ cardOptCost inst m +
          (cardOptCost inst (m + 1) - cardOptCost inst m) * (x - (m : ℝ))) := by
      intro m _
      refine ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
      simp only [smul_eq_mul]
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    have hsup := convexOn_finset_sup'
      (Finset.range (Fintype.card I)) (Finset.nonempty_range_iff.mpr hne.ne') _ hpiece
    exact hsup.congr fun x hx ↦ (cardOptCostInterp_eq_sup_affine inst hcard hne hx).symm
  · have h0 : Fintype.card I = 0 := Nat.eq_zero_of_not_pos hne
    refine ⟨convex_Icc _ _, fun x hx y hy a b _ _ hab ↦ le_of_eq ?_⟩
    have hx0 : x = 0 := le_antisymm (by simpa [S, h0] using hx.2) hx.1
    have hy0 : y = 0 := le_antisymm (by simpa [S, h0] using hy.2) hy.1
    subst hx0 hy0
    simp only [smul_eq_mul, mul_zero, add_zero]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring

end WithDecidableEqI

end CardOptCostAndConvexity

/-! ### Weakly optimal pairs, Lagrangian relaxation `g_{A, B}`, and extreme sets -/

section WeaklyOptimalAndExtremeSets

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- A pair `(A, B)` of supplier subsets is weakly optimal if `A` attains `cardOptCost inst |A|`
and `B` attains `cardOptCost inst |B|`. -/
def IsWeaklyOptimalPair (inst : AssignmentInstance I J) (A B : Finset I) : Prop :=
  inst.cost A = cardOptCost inst A.card ∧ inst.cost B = cardOptCost inst B.card

@[simp]
lemma isWeaklyOptimalPair_iff (inst : AssignmentInstance I J) (A B : Finset I) :
    IsWeaklyOptimalPair inst A B ↔
      inst.cost A = cardOptCost inst A.card ∧ inst.cost B = cardOptCost inst B.card := by
  rfl

/-- Characterization of weak optimality directly by minimality among equal-cardinality subsets. -/
lemma isWeaklyOptimalPair_iff_forall (inst : AssignmentInstance I J) (A B : Finset I) :
    IsWeaklyOptimalPair inst A B ↔
      (∀ S : Finset I, S.card = A.card → inst.cost A ≤ inst.cost S) ∧
      (∀ S' : Finset I, S'.card = B.card → inst.cost B ≤ inst.cost S') := by
  rw [isWeaklyOptimalPair_iff]
  refine ⟨fun ⟨hA, hB⟩ ↦ ⟨fun S hS ↦ hA ▸ cardOptCost_le_cost inst hS,
    fun S' hS' ↦ hB ▸ cardOptCost_le_cost inst hS'⟩, fun ⟨hA, hB⟩ ↦ ⟨?_, ?_⟩⟩
  · exact le_antisymm
      ((le_cardOptCost_iff inst (Finset.card_le_univ A) _).mpr hA)
      (cardOptCost_le_cost inst rfl)
  · exact le_antisymm
      ((le_cardOptCost_iff inst (Finset.card_le_univ B) _).mpr hB)
      (cardOptCost_le_cost inst rfl)

/-- The initial pair `(∅, Finset.univ)` is always weakly optimal, since `∅` and `Finset.univ` are
the unique subsets of `I` of cardinalities `0` and `Fintype.card I`. -/
theorem isWeaklyOptimalPair_empty_univ (inst : AssignmentInstance I J) :
    IsWeaklyOptimalPair inst ∅ Finset.univ := by
  simp [isWeaklyOptimalPair_iff]

/-- Per-upgrade Lagrangian penalty `(cost(A) - cost(B)) / (|B| - |A|)` associated with `(A, B)`. -/
noncomputable def lagrangianPenalty (inst : AssignmentInstance I J) (A B : Finset I) : ℝ :=
  (inst.cost A - inst.cost B) / ((B.card : ℝ) - A.card)

lemma lagrangianPenalty_def (inst : AssignmentInstance I J) (A B : Finset I) :
    lagrangianPenalty inst A B = (inst.cost A - inst.cost B) / ((B.card : ℝ) - A.card) := by
  rfl

/-- Auxiliary Lagrangian cost function
`g_{A, B}(X) = cost(X) + ((cost(A) - cost(B)) / (|B| - |A|)) * |X|` relaxing the upgrade budget
constraint into a linear cardinality penalty. -/
noncomputable def lagrangianCost (inst : AssignmentInstance I J) (A B X : Finset I) : ℝ :=
  inst.cost X + ((inst.cost A - inst.cost B) / ((B.card : ℝ) - A.card)) * (X.card : ℝ)

lemma lagrangianCost_def (inst : AssignmentInstance I J) (A B X : Finset I) :
    lagrangianCost inst A B X =
      inst.cost X + ((inst.cost A - inst.cost B) / ((B.card : ℝ) - A.card)) * (X.card : ℝ) := by
  rfl

lemma lagrangianCost_eq_add_lagrangianPenalty (inst : AssignmentInstance I J)
    (A B X : Finset I) :
    lagrangianCost inst A B X = inst.cost X + lagrangianPenalty inst A B * (X.card : ℝ) := by
  rfl

/-- Whenever `|A| ≠ |B|`, the Lagrangian costs of `A` and `B` coincide:
`g_{A, B}(A) = g_{A, B}(B)`. -/
theorem lagrangianCost_self_eq (inst : AssignmentInstance I J) {A B : Finset I}
    (hcard_ne : A.card ≠ B.card) :
    lagrangianCost inst A B A = lagrangianCost inst A B B := by
  rw [lagrangianCost_def, lagrangianCost_def]
  have hden : (B.card : ℝ) - A.card ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne hcard_ne.symm)
  field_simp
  ring

/-- For any weakly optimal pair `(A, B)`, `g_{A, B}(A) = g_{A, B}(B)` holds unconditionally. -/
theorem IsWeaklyOptimalPair.lagrangianCost_self_eq {inst : AssignmentInstance I J} {A B : Finset I}
    (hw : IsWeaklyOptimalPair inst A B) :
    lagrangianCost inst A B A = lagrangianCost inst A B B := by
  by_cases hne : A.card = B.card
  · obtain ⟨hA, hB⟩ := (isWeaklyOptimalPair_iff inst A B).mp hw
    have hcost : inst.cost A = inst.cost B := by rw [hA, hne, ← hB]
    simp [lagrangianCost_def, hne, hcost]
  · exact Papers.arxiv_2504_07663.lagrangianCost_self_eq inst hne

/-- Whenever `|A| ≠ |B|`, the difference `g_{A, B}(X) - g_{A, B}(A)` equals the vertical gap
`cost(X) - f_{A, B}(|X|)` between `(X, cost(X))` and the secant line through `(|A|, cost(A))` and
`(|B|, cost(B))`. -/
lemma lagrangianCost_sub_self_eq (inst : AssignmentInstance I J) {A B : Finset I}
    (hcard_ne : A.card ≠ B.card) (X : Finset I) :
    lagrangianCost inst A B X - lagrangianCost inst A B A =
      inst.cost X - pairInterpCost inst A B X.card := by
  rw [lagrangianCost_def, lagrangianCost_def, pairInterpCost_def]
  have hden : (B.card : ℝ) - A.card ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne hcard_ne.symm)
  field_simp
  ring

/-- By convexity of `cardOptCost`, for any weakly optimal pair `(A, B)` with `|A| < |B|` in a
balanced instance, every subset `X ⊆ I` with `|X| ≤ |A|` or `|B| ≤ |X|` satisfies
`g_{A, B}(A) ≤ g_{A, B}(X)`. -/
theorem lagrangianCost_le_of_card_le_or_ge (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B X : Finset I}
    (hw : IsWeaklyOptimalPair inst A B) (hAB : A.card < B.card)
    (hX : X.card ≤ A.card ∨ B.card ≤ X.card) :
    lagrangianCost inst A B A ≤ lagrangianCost inst A B X := by
  obtain ⟨hA_opt, hB_opt⟩ := (isWeaklyOptimalPair_iff inst A B).mp hw
  have hdenAB : (0 : ℝ) < (B.card : ℝ) - A.card := by
    have : (A.card : ℝ) < B.card := Nat.cast_lt.mpr hAB
    linarith
  have hdiff := lagrangianCost_sub_self_eq inst hAB.ne X
  suffices hge : pairInterpCost inst A B X.card ≤ inst.cost X by linarith
  rcases hX with hXA | hBX
  · rcases eq_or_lt_of_le hXA with hXA_eq | hXA_lt
    · rw [pairInterpCost_def, hXA_eq]
      have h1 : (((B.card : ℝ) - A.card) / ((B.card : ℝ) - A.card)) * inst.cost A +
          (((A.card : ℝ) - A.card) / ((B.card : ℝ) - A.card)) * inst.cost B = inst.cost A := by
        field_simp
        ring
      rw [h1, hA_opt]
      exact cardOptCost_le_cost inst hXA_eq
    · have hsec := cardOptCost_convex_secant inst hcard hXA_lt hAB (Finset.card_le_univ B)
      rw [← hA_opt, ← hB_opt] at hsec
      have hX_le : cardOptCost inst X.card ≤ inst.cost X := cardOptCost_le_cost inst rfl
      have hdenXB : (0 : ℝ) < (B.card : ℝ) - X.card := by
        have : (X.card : ℝ) < B.card := Nat.cast_lt.mpr (lt_trans hXA_lt hAB)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hsec hdenXB.le
      have hsimp : ((((B.card : ℝ) - A.card) / ((B.card : ℝ) - X.card)) * cardOptCost inst X.card +
          (((A.card : ℝ) - X.card) / ((B.card : ℝ) - X.card)) * inst.cost B) *
          ((B.card : ℝ) - X.card) =
          ((B.card : ℝ) - A.card) * cardOptCost inst X.card +
          ((A.card : ℝ) - X.card) * inst.cost B := by
        field_simp
      rw [hsimp] at hmul
      have hstep : ((B.card : ℝ) - A.card) * cardOptCost inst X.card ≤
          ((B.card : ℝ) - A.card) * inst.cost X :=
        mul_le_mul_of_nonneg_left hX_le hdenAB.le
      rw [pairInterpCost_def]
      have hgoal : (((B.card : ℝ) - X.card) * inst.cost A +
          ((X.card : ℝ) - A.card) * inst.cost B) / ((B.card : ℝ) - A.card) ≤ inst.cost X := by
        rw [div_le_iff₀ hdenAB]
        linarith
      have hsplit : (((B.card : ℝ) - X.card) * inst.cost A +
          ((X.card : ℝ) - A.card) * inst.cost B) / ((B.card : ℝ) - A.card) =
          (((B.card : ℝ) - X.card) / ((B.card : ℝ) - A.card)) * inst.cost A +
          (((X.card : ℝ) - A.card) / ((B.card : ℝ) - A.card)) * inst.cost B := by
        ring
      linarith
  · rcases eq_or_lt_of_le hBX with hBX_eq | hBX_lt
    · rw [pairInterpCost_def, ← hBX_eq]
      have h1 : (((B.card : ℝ) - B.card) / ((B.card : ℝ) - A.card)) * inst.cost A +
          (((B.card : ℝ) - A.card) / ((B.card : ℝ) - A.card)) * inst.cost B = inst.cost B := by
        field_simp
        ring
      rw [h1, hB_opt]
      exact cardOptCost_le_cost inst hBX_eq.symm
    · have hsec := cardOptCost_convex_secant inst hcard hAB hBX_lt (Finset.card_le_univ X)
      rw [← hA_opt, ← hB_opt] at hsec
      have hX_le : cardOptCost inst X.card ≤ inst.cost X := cardOptCost_le_cost inst rfl
      have hdenXA : (0 : ℝ) < (X.card : ℝ) - A.card := by
        have : (A.card : ℝ) < X.card := Nat.cast_lt.mpr (lt_trans hAB hBX_lt)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hsec hdenXA.le
      have hsimp : ((((X.card : ℝ) - B.card) / ((X.card : ℝ) - A.card)) * inst.cost A +
          (((B.card : ℝ) - A.card) / ((X.card : ℝ) - A.card)) * cardOptCost inst X.card) *
          ((X.card : ℝ) - A.card) =
          ((X.card : ℝ) - B.card) * inst.cost A +
          ((B.card : ℝ) - A.card) * cardOptCost inst X.card := by
        field_simp
      rw [hsimp] at hmul
      have hstep : ((B.card : ℝ) - A.card) * cardOptCost inst X.card ≤
          ((B.card : ℝ) - A.card) * inst.cost X :=
        mul_le_mul_of_nonneg_left hX_le hdenAB.le
      rw [pairInterpCost_def]
      have hgoal : (((B.card : ℝ) - X.card) * inst.cost A +
          ((X.card : ℝ) - A.card) * inst.cost B) / ((B.card : ℝ) - A.card) ≤ inst.cost X := by
        rw [div_le_iff₀ hdenAB]
        linarith
      have hsplit : (((B.card : ℝ) - X.card) * inst.cost A +
          ((X.card : ℝ) - A.card) * inst.cost B) / ((B.card : ℝ) - A.card) =
          (((B.card : ℝ) - X.card) / ((B.card : ℝ) - A.card)) * inst.cost A +
          (((X.card : ℝ) - A.card) / ((B.card : ℝ) - A.card)) * inst.cost B := by
        ring
      linarith

/-- Relative to `(A, B)`, a supplier subset `X ⊆ I` is an extreme set if `|A| < |X| < |B|`,
`cost(X) = cardOptCost inst |X|`, and `( |X|, cost(X) )` lies strictly below the secant line
`g_{A, B}(X) < g_{A, B}(A)`. -/
def IsExtremeSet (inst : AssignmentInstance I J) (A B X : Finset I) : Prop :=
  A.card < X.card ∧ X.card < B.card ∧
    inst.cost X = cardOptCost inst X.card ∧
    lagrangianCost inst A B X < lagrangianCost inst A B A

@[simp]
lemma isExtremeSet_iff (inst : AssignmentInstance I J) (A B X : Finset I) :
    IsExtremeSet inst A B X ↔
      A.card < X.card ∧ X.card < B.card ∧
        inst.cost X = cardOptCost inst X.card ∧
        lagrangianCost inst A B X < lagrangianCost inst A B A := by
  rfl

/-- If `|A| < k < |B|` in a balanced instance and no extreme set `X ⊆ I` exists for `(A, B)`, then
`(A, B)` is an optimal pair. -/
theorem isOptimalPair_of_not_exists_isExtremeSet (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B : Finset I}
    (hAk : A.card < inst.k) (hkB : inst.k < B.card)
    (hno : ¬ ∃ X : Finset I, IsExtremeSet inst A B X) :
    IsOptimalPair inst A B := by
  rw [isOptimalPair_iff]
  refine ⟨hAk, hkB, le_antisymm (optLPVal_le_pairInterpCost inst hcard hAk hkB) ?_⟩
  obtain ⟨S, hS_card, hS_cost⟩ := exists_subset_card_eq_cost_eq_optLPVal inst hcard
  have hS_cardOpt : inst.cost S = cardOptCost inst S.card := by
    rw [hS_card, cardOptCost_eq_optLPVal inst hcard, hS_cost]
  have hnot_lt : ¬ lagrangianCost inst A B S < lagrangianCost inst A B A := fun hlt ↦
    hno ⟨S, hS_card.symm ▸ hAk, hS_card.symm ▸ hkB, hS_cardOpt, hlt⟩
  have hge : lagrangianCost inst A B A ≤ lagrangianCost inst A B S := not_lt.mp hnot_lt
  have hsub := lagrangianCost_sub_self_eq inst (lt_trans hAk hkB).ne S
  rw [hS_card, hS_cost] at hsub
  linarith

end WeaklyOptimalAndExtremeSets

/-! ### Penalized bipartite matching minimization and combinatorial algorithm -/

section CombinatorialAlgorithm

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- Minimum edge weight between supplier `i` and customer `j` in the auxiliary bipartite multigraph
whose red edges have cost `b_i * d_j + lagrangianPenalty inst A B` and whose blue edges have cost
`c_i * d_j`. -/
noncomputable def penalizedEdgeWeight (inst : AssignmentInstance I J) (A B : Finset I)
    (i : I) (j : J) : ℝ :=
  min (inst.b i * inst.d j + lagrangianPenalty inst A B) (inst.c i * inst.d j)

lemma penalizedEdgeWeight_def (inst : AssignmentInstance I J) (A B : Finset I)
    (i : I) (j : J) :
    penalizedEdgeWeight inst A B i j =
      min (inst.b i * inst.d j + lagrangianPenalty inst A B) (inst.c i * inst.d j) := by
  rfl

/-- Upgraded supplier subset extracted from a perfect matching `M : I ≃ J` by selecting the red edge
at supplier `i` whenever `b_i * d_{M(i)} + lagrangianPenalty inst A B ≤ c_i * d_{M(i)}`. -/
noncomputable def penalizedUpgradeSet (inst : AssignmentInstance I J) (A B : Finset I)
    (M : I ≃ J) : Finset I :=
  let _ := Classical.decPred (fun i : I ↦
    inst.b i * inst.d (M i) + lagrangianPenalty inst A B ≤ inst.c i * inst.d (M i))
  Finset.univ.filter (fun i : I ↦
    inst.b i * inst.d (M i) + lagrangianPenalty inst A B ≤ inst.c i * inst.d (M i))

lemma mem_penalizedUpgradeSet_iff (inst : AssignmentInstance I J) (A B : Finset I)
    (M : I ≃ J) (i : I) :
    i ∈ penalizedUpgradeSet inst A B M ↔
      inst.b i * inst.d (M i) + lagrangianPenalty inst A B ≤ inst.c i * inst.d (M i) := by
  simp [penalizedUpgradeSet]

private lemma matchingObj_add_penalty_eq_sum (inst : AssignmentInstance I J) (A B X : Finset I)
    (M : I ≃ J) :
    inst.matchingObj X M + lagrangianPenalty inst A B * (X.card : ℝ) =
      ∑ i : I, (if i ∈ X then inst.b i * inst.d (M i) + lagrangianPenalty inst A B
        else inst.c i * inst.d (M i)) := by
  have hcard_sum : (X.card : ℝ) = ∑ i : I, (if i ∈ X then (1 : ℝ) else 0) := by simp
  rw [AssignmentInstance.matchingObj_def, hcard_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ X <;> simp [hi]

private lemma matchingWeight_penalizedEdgeWeight_le (inst : AssignmentInstance I J)
    (A B X : Finset I) (M : I ≃ J) :
    BipartiteAssignment.matchingWeight (penalizedEdgeWeight inst A B) M ≤
      inst.matchingObj X M + lagrangianPenalty inst A B * (X.card : ℝ) := by
  rw [BipartiteAssignment.matchingWeight_def, matchingObj_add_penalty_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [penalizedEdgeWeight_def]
  by_cases hi : i ∈ X
  · simp [hi]
  · simp [hi]

private lemma matchingWeight_penalizedEdgeWeight_eq (inst : AssignmentInstance I J)
    (A B : Finset I) (M : I ≃ J) :
    BipartiteAssignment.matchingWeight (penalizedEdgeWeight inst A B) M =
      inst.matchingObj (penalizedUpgradeSet inst A B M) M +
        lagrangianPenalty inst A B * ((penalizedUpgradeSet inst A B M).card : ℝ) := by
  rw [BipartiteAssignment.matchingWeight_def, matchingObj_add_penalty_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [penalizedEdgeWeight_def, min_def]
  by_cases hle : inst.b i * inst.d (M i) + lagrangianPenalty inst A B ≤ inst.c i * inst.d (M i)
  · have hi : i ∈ penalizedUpgradeSet inst A B M :=
      (mem_penalizedUpgradeSet_iff inst A B M i).mpr hle
    simp [hle, hi]
  · have hi : i ∉ penalizedUpgradeSet inst A B M :=
      fun hm ↦ hle ((mem_penalizedUpgradeSet_iff inst A B M i).mp hm)
    simp [hle, hi]

/-- Any global minimizer `X_star` of `lagrangianCost inst A B` minimizes `inst.cost` among all
subsets `X ⊆ I` of equal cardinality `|X| = |X_star|`. -/
theorem cost_le_of_isMin_lagrangianCost_of_card_eq (inst : AssignmentInstance I J)
    {A B X_star X : Finset I}
    (hmin : ∀ Y : Finset I, lagrangianCost inst A B X_star ≤ lagrangianCost inst A B Y)
    (hcard_eq : X.card = X_star.card) :
    inst.cost X_star ≤ inst.cost X := by
  have hle := hmin X
  rw [lagrangianCost_eq_add_lagrangianPenalty, lagrangianCost_eq_add_lagrangianPenalty,
    hcard_eq] at hle
  linarith

/-- Any global minimizer `X_star` of `lagrangianCost inst A B` attains
`cardOptCost inst X_star.card`. -/
lemma cost_eq_cardOptCost_of_isMin_lagrangianCost (inst : AssignmentInstance I J)
    {A B X_star : Finset I}
    (hmin : ∀ Y : Finset I, lagrangianCost inst A B X_star ≤ lagrangianCost inst A B Y) :
    inst.cost X_star = cardOptCost inst X_star.card := by
  refine le_antisymm ?_ (cardOptCost_le_cost inst rfl)
  rw [le_cardOptCost_iff inst (Finset.card_le_univ X_star)]
  intro X hX
  exact cost_le_of_isMin_lagrangianCost_of_card_eq inst hmin hX

/-- Existence of an unconstrained minimum-weight perfect matching for `penalizedEdgeWeight inst A B`
in any balanced instance. -/
lemma exists_isMinWeightMatching_penalizedEdgeWeight (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) (A B : Finset I) :
    ∃ M : I ≃ J, BipartiteAssignment.IsMinWeightMatching (fun _ _ ↦ True)
      (penalizedEdgeWeight inst A B) M := by
  exact BipartiteAssignment.exists_isMinWeightMatching_of_exists (penalizedEdgeWeight inst A B)
    ⟨Fintype.equivOfCardEq hcard, fun _ ↦ trivial⟩

/-- For any minimum-weight perfect matching `M : I ≃ J` of `penalizedEdgeWeight inst A B` in a
balanced instance, `penalizedUpgradeSet inst A B M` globally minimizes `lagrangianCost inst A B`
over all `X ⊆ I` and `M` attains `inst.cost (penalizedUpgradeSet inst A B M)`. -/
theorem penalizedUpgradeSet_isMin_lagrangianCost (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B : Finset I} {M : I ≃ J}
    (hM : BipartiteAssignment.IsMinWeightMatching (fun _ _ ↦ True)
      (penalizedEdgeWeight inst A B) M) :
    inst.matchingObj (penalizedUpgradeSet inst A B M) M =
      inst.cost (penalizedUpgradeSet inst A B M) ∧
    ∀ X : Finset I,
      lagrangianCost inst A B (penalizedUpgradeSet inst A B M) ≤
        lagrangianCost inst A B X := by
  let X_star := penalizedUpgradeSet inst A B M
  have hM_cost : inst.matchingObj X_star M = inst.cost X_star := by
    refine le_antisymm ?_ (inst.cost_le X_star M)
    rw [inst.le_cost_iff hcard]
    intro M'
    have h1 : inst.matchingObj X_star M + lagrangianPenalty inst A B * (X_star.card : ℝ) ≤
        inst.matchingObj X_star M' + lagrangianPenalty inst A B * (X_star.card : ℝ) := by
      calc inst.matchingObj X_star M + lagrangianPenalty inst A B * (X_star.card : ℝ)
          = BipartiteAssignment.matchingWeight (penalizedEdgeWeight inst A B) M :=
            (matchingWeight_penalizedEdgeWeight_eq inst A B M).symm
        _ ≤ BipartiteAssignment.matchingWeight (penalizedEdgeWeight inst A B) M' :=
            hM.2 M' (fun _ ↦ trivial)
        _ ≤ inst.matchingObj X_star M' + lagrangianPenalty inst A B * (X_star.card : ℝ) :=
            matchingWeight_penalizedEdgeWeight_le inst A B X_star M'
    linarith
  refine ⟨hM_cost, fun X ↦ ?_⟩
  obtain ⟨M_X, hMX⟩ := inst.exists_matchingObj_eq_cost hcard X
  calc lagrangianCost inst A B X_star
      = inst.matchingObj X_star M + lagrangianPenalty inst A B * (X_star.card : ℝ) := by
        rw [lagrangianCost_eq_add_lagrangianPenalty, hM_cost]
    _ = BipartiteAssignment.matchingWeight (penalizedEdgeWeight inst A B) M :=
        (matchingWeight_penalizedEdgeWeight_eq inst A B M).symm
    _ ≤ BipartiteAssignment.matchingWeight (penalizedEdgeWeight inst A B) M_X :=
        hM.2 M_X (fun _ ↦ trivial)
    _ ≤ inst.matchingObj X M_X + lagrangianPenalty inst A B * (X.card : ℝ) :=
        matchingWeight_penalizedEdgeWeight_le inst A B X M_X
    _ = lagrangianCost inst A B X := by
        rw [lagrangianCost_eq_add_lagrangianPenalty, hMX]

/-- A minimum-weight perfect matching `M` for `penalizedEdgeWeight inst A B` yields a subset
`X_star = penalizedUpgradeSet inst A B M` minimizing `g_{A, B}` over all `X ⊆ I`: when `(A, B)` is
weakly optimal with `|A| < |B|`, `g_{A, B}(X_star) < g_{A, B}(A)` holds if and only if `X_star` is
an extreme set, and otherwise no extreme set exists. -/
theorem lagrangian_minimizer_via_matching (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B : Finset I}
    (hw : IsWeaklyOptimalPair inst A B) (hAB : A.card < B.card) :
    ∃ M : I ≃ J,
      BipartiteAssignment.IsMinWeightMatching (fun _ _ ↦ True)
        (penalizedEdgeWeight inst A B) M ∧
      (∀ X : Finset I,
        lagrangianCost inst A B (penalizedUpgradeSet inst A B M) ≤ lagrangianCost inst A B X) ∧
      (lagrangianCost inst A B (penalizedUpgradeSet inst A B M) < lagrangianCost inst A B A ↔
        IsExtremeSet inst A B (penalizedUpgradeSet inst A B M)) ∧
      (¬ lagrangianCost inst A B (penalizedUpgradeSet inst A B M) < lagrangianCost inst A B A →
        ¬ ∃ X : Finset I, IsExtremeSet inst A B X) := by
  obtain ⟨M, hM⟩ := exists_isMinWeightMatching_penalizedEdgeWeight inst hcard A B
  obtain ⟨_, hmin⟩ := penalizedUpgradeSet_isMin_lagrangianCost inst hcard hM
  let X_star := penalizedUpgradeSet inst A B M
  refine ⟨M, hM, hmin, ⟨fun hlt ↦ ?_, fun hext ↦ hext.2.2.2⟩, fun hnot ⟨X, hext⟩ ↦ ?_⟩
  · have hnot_out : ¬ (X_star.card ≤ A.card ∨ B.card ≤ X_star.card) := fun hout ↦
      (lagrangianCost_le_of_card_le_or_ge inst hcard hw hAB hout).not_gt hlt
    push Not at hnot_out
    exact ⟨hnot_out.1, hnot_out.2, cost_eq_cardOptCost_of_isMin_lagrangianCost inst hmin, hlt⟩
  · have hge : lagrangianCost inst A B A ≤ lagrangianCost inst A B X_star := not_lt.mp hnot
    exact (hge.trans (hmin X)).not_gt hext.2.2.2

/-- Given a weakly optimal pair `(A, B)` with `|A| < k < |B|` in a balanced instance, one penalized
matching step either certifies that `(A, B)` is an optimal pair, produces an optimal size-`k`
upgrade subset directly, or produces a strictly closer weakly optimal pair `(A', B')` with
`|A'| < k < |B'|` and `|B'| - |A'| < |B| - |A|`. -/
theorem combinatorial_pair_step (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B : Finset I}
    (hw : IsWeaklyOptimalPair inst A B) (hAk : A.card < inst.k) (hkB : inst.k < B.card) :
    IsOptimalPair inst A B ∨
    (∃ X_star : Finset I, X_star.card = inst.k ∧ inst.cost X_star = optLPVal inst) ∨
    (∃ A' B' : Finset I, IsWeaklyOptimalPair inst A' B' ∧
      A'.card < inst.k ∧ inst.k < B'.card ∧ B'.card - A'.card < B.card - A.card) := by
  obtain ⟨M, _, _, hiff, hno_of_not⟩ :=
    lagrangian_minimizer_via_matching inst hcard hw (lt_trans hAk hkB)
  let X_star := penalizedUpgradeSet inst A B M
  by_cases hlt : lagrangianCost inst A B X_star < lagrangianCost inst A B A
  · obtain ⟨hAX, hXB, hX_opt, _⟩ := (isExtremeSet_iff inst A B X_star).mp (hiff.mp hlt)
    rcases lt_trichotomy X_star.card inst.k with hXk | hXeq | hkX
    · refine Or.inr (Or.inr ⟨X_star, B, ⟨hX_opt, hw.2⟩, hXk, hkB, ?_⟩)
      omega
    · refine Or.inr (Or.inl ⟨X_star, hXeq, ?_⟩)
      rw [hX_opt, hXeq, cardOptCost_eq_optLPVal inst hcard]
    · refine Or.inr (Or.inr ⟨A, X_star, ⟨hw.1, hX_opt⟩, hAk, hkX, ?_⟩)
      omega
  · exact Or.inl (isOptimalPair_of_not_exists_isExtremeSet inst hcard hAk hkB (hno_of_not hlt))

/-- When `0 < k < |I|` in a balanced instance, starting from the weakly optimal pair
`(∅, Finset.univ)` and applying `combinatorial_pair_step` at most `Fintype.card I` times produces
either a weakly optimal pair `(A, B)` that is also an optimal pair, or directly a subset `X_star`
of cardinality `k` with `inst.cost X_star = optLPVal inst`. -/
theorem combinatorial_opt_pair_or_subset (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J)
    (hk_pos : 0 < inst.k) (hk_lt : inst.k < Fintype.card I) :
    (∃ A B : Finset I, IsWeaklyOptimalPair inst A B ∧ IsOptimalPair inst A B) ∨
    (∃ X_star : Finset I, X_star.card = inst.k ∧ inst.cost X_star = optLPVal inst) := by
  have hiter : ∀ t : ℕ, ∀ A B : Finset I,
      IsWeaklyOptimalPair inst A B → A.card < inst.k → inst.k < B.card →
      B.card - A.card ≤ t →
      (∃ A₀ B₀ : Finset I, IsWeaklyOptimalPair inst A₀ B₀ ∧ IsOptimalPair inst A₀ B₀) ∨
      (∃ X_star : Finset I, X_star.card = inst.k ∧ inst.cost X_star = optLPVal inst) := by
    intro t
    induction t with
    | zero =>
      intro A B _ hAk hkB ht
      omega
    | succ t ih =>
      intro A B hw hAk hkB ht
      rcases combinatorial_pair_step inst hcard hw hAk hkB with
        hopt | hsub | ⟨A', B', hw', hA'k, hkB', hgap⟩
      · exact Or.inl ⟨A, B, hw, hopt⟩
      · exact Or.inr hsub
      · exact ih A' B' hw' hA'k hkB' (by omega)
  exact hiter (Fintype.card I) ∅ Finset.univ (isWeaklyOptimalPair_empty_univ inst)
    (by simpa using hk_pos) (by simpa using hk_lt) (by simp)

/-- Complete combinatorial convergence for any balanced instance: handling the boundary budgets
`k = 0` (`∅`) and `k = |I|` (`Finset.univ`) directly and running `combinatorial_opt_pair_or_subset`
followed by `exists_optimal_integral_of_isOptimalPair` when `0 < k < |I|` produces an upgrade subset
`S` with `|S| ≤ k` whose greedy matching vector `chiMatching S (inst.optMatching hcard S)` is an
optimal integral extreme point of `lpPolytope inst`. -/
theorem combinatorial_opt_pair_or_integral [DecidableEq J] (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) :
    ∃ S : Finset I, S.card ≤ inst.k ∧
      chiMatching S (inst.optMatching hcard S) ∈ Set.extremePoints ℝ (lpPolytope inst) ∧
      IsOptimalLP inst (chiMatching S (inst.optMatching hcard S)) := by
  have hcert : ∀ S : Finset I, S.card ≤ inst.k → inst.cost S = optLPVal inst →
      chiMatching S (inst.optMatching hcard S) ∈ Set.extremePoints ℝ (lpPolytope inst) ∧
      IsOptimalLP inst (chiMatching S (inst.optMatching hcard S)) := by
    intro S hSk hScost
    have hext := chiMatching_mem_extremePoints_lpPolytope inst S (inst.optMatching hcard S) hSk
    have hmem : chiMatching S (inst.optMatching hcard S) ∈ lpPolytope inst := hext.1
    rw [isOptimalLP_iff_lpObj_eq_optLPVal inst hmem, lpObj_chiMatching,
      inst.matchingObj_optMatching]
    exact ⟨hext, hScost⟩
  by_cases hk0 : inst.k = 0
  · have hcost0 : inst.cost ∅ = optLPVal inst := by
      rw [← cardOptCost_zero, ← hk0, cardOptCost_eq_optLPVal inst hcard]
    exact ⟨∅, by simp, hcert ∅ (by simp) hcost0⟩
  · by_cases hkn : inst.k = Fintype.card I
    · have hcostn : inst.cost Finset.univ = optLPVal inst := by
        rw [← cardOptCost_card_univ, ← hkn, cardOptCost_eq_optLPVal inst hcard]
      have hcard_le : (Finset.univ : Finset I).card ≤ inst.k := by simp [hkn]
      exact ⟨Finset.univ, hcard_le, hcert Finset.univ hcard_le hcostn⟩
    · have hk_pos : 0 < inst.k := Nat.pos_of_ne_zero hk0
      have hk_lt : inst.k < Fintype.card I := lt_of_le_of_ne inst.k_le_card hkn
      rcases combinatorial_opt_pair_or_subset inst hcard hk_pos hk_lt with
        ⟨A, B, _, hopt⟩ | ⟨X_star, hXcard, hXcost⟩
      · exact exists_optimal_integral_of_isOptimalPair inst hcard hopt
      · exact ⟨X_star, hXcard.le, hcert X_star hXcard.le hXcost⟩

end CombinatorialAlgorithm

/-! ### Disproof witness for decreasing red-edge costs in the auxiliary matching instance -/

section RedDecreaseDisproof

/-- Balanced `2 × 2` instance with `b = ![0, 2]`, `c = ![4, 3]`, `d = ![1, 1]`, and `k = 1`, where
upgrading supplier `0` alone strictly minimizes `lagrangianCost` relative to `(∅, Finset.univ)`. -/
def redDecreaseInst : AssignmentInstance (Fin 2) (Fin 2) where
  b := ![0, 2]
  c := ![4, 3]
  d := ![1, 1]
  k := 1
  b_nonneg := fun i ↦ by fin_cases i <;> norm_num
  b_le_c := fun i ↦ by fin_cases i <;> norm_num
  d_nonneg := fun j ↦ by fin_cases j <;> norm_num
  k_le_card := by decide

private lemma redDecreaseInst_cost_eq (X : Finset (Fin 2)) :
    redDecreaseInst.cost X = redDecreaseInst.effCost X 0 + redDecreaseInst.effCost X 1 := by
  have hconst : ∀ M : Fin 2 ≃ Fin 2,
      redDecreaseInst.matchingObj X M =
        redDecreaseInst.effCost X 0 + redDecreaseInst.effCost X 1 := by
    intro M
    rw [AssignmentInstance.matchingObj_def, Fin.sum_univ_two]
    have hd : ∀ j : Fin 2, redDecreaseInst.d j = 1 := fun j ↦ by
      fin_cases j <;> rfl
    rw [hd (M 0), hd (M 1), mul_one, mul_one]
  obtain ⟨M, hM⟩ := redDecreaseInst.exists_matchingObj_eq_cost rfl X
  rw [← hM, hconst M]

/-- Decreasing (rather than increasing) red-edge costs by `lagrangianPenalty` on `redDecreaseInst`
for the weakly optimal pair `(∅, Finset.univ)` makes the decreased red-edge cost strictly smaller
than the blue-edge cost at every `(i, j)` (forcing all suppliers to be upgraded, `X = Finset.univ`),
whereas `{0}` achieves a strictly smaller `lagrangianCost` (`11 / 2 < 7`). -/
theorem redDecreaseInst_not_lagrangianMin_of_decreasedRedCost :
    IsWeaklyOptimalPair redDecreaseInst ∅ Finset.univ ∧
    (0 : ℕ) < redDecreaseInst.k ∧ redDecreaseInst.k < Fintype.card (Fin 2) ∧
    (∀ (i j : Fin 2),
      redDecreaseInst.b i * redDecreaseInst.d j -
        lagrangianPenalty redDecreaseInst ∅ Finset.univ <
      redDecreaseInst.c i * redDecreaseInst.d j) ∧
    lagrangianCost redDecreaseInst ∅ Finset.univ ({0} : Finset (Fin 2)) <
      lagrangianCost redDecreaseInst ∅ Finset.univ Finset.univ := by
  have hcost_emp : redDecreaseInst.cost ∅ = 7 := by
    rw [redDecreaseInst_cost_eq]
    simp [redDecreaseInst]
    norm_num
  have hcost_univ : redDecreaseInst.cost Finset.univ = 2 := by
    rw [redDecreaseInst_cost_eq]
    simp [redDecreaseInst]
  have hcost_zero : redDecreaseInst.cost ({0} : Finset (Fin 2)) = 3 := by
    rw [redDecreaseInst_cost_eq]
    simp [redDecreaseInst]
  have hpen : lagrangianPenalty redDecreaseInst ∅ Finset.univ = 5 / 2 := by
    rw [lagrangianPenalty_def, hcost_emp, hcost_univ]
    simp
    norm_num
  refine ⟨isWeaklyOptimalPair_empty_univ redDecreaseInst, by decide, by decide, fun i j ↦ ?_, ?_⟩
  · rw [hpen]
    fin_cases i <;> fin_cases j <;> simp [redDecreaseInst] <;> norm_num
  · rw [lagrangianCost_eq_add_lagrangianPenalty, lagrangianCost_eq_add_lagrangianPenalty,
      hpen, hcost_zero, hcost_univ]
    simp
    norm_num

end RedDecreaseDisproof

end Papers.arxiv_2504_07663
