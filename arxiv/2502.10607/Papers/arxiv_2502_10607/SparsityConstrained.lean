module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kaiwen Shi,
"Time-parameterized Optimal Transport", arXiv:2502.10607,
https://arxiv.org/abs/2502.10607. Original paper copyright (c) 2025 Kaiwen Shi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
Papers/arxiv_2502_10607/README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.SparseEntropic
public import Papers.arxiv_2502_10607.KantorovichScaling

/-!
# Sparsity-Constrained Optimal Transport, `ℓ₁` Convex Relaxation, and Time-Parameterized Coupling

This module formalizes the row-sparsity-constrained optimal transport problem, its geometric `ℓ₁`
convex-hull analysis and degeneracy on transport polytopes, the importance-score support heuristics
(Surrogates 1–4), and the merged time-parameterized capacity-and-sparsity formulation with its
two-stage decomposition from Sections 4, 6, and 7 of Kaiwen Shi, *Time-parameterized Optimal
Transport* (`arXiv:2502.10607`). All declarations are scoped in
`namespace Papers.arxiv_2502_10607`.

## Main declarations

- `rowSupportCard`, `maskRowCard`, `rowSparseTransportSet`, `mongePlan_mem_rowSparseTransportSet`,
  `feasibleSupportMasks`, `exists_midpoint_notMem_rowSparseTransportSet_finTwo`,
  `not_convex_rowSparseTransportSet_finTwo`,
  `rowSparseTransportSet_eq_biUnion_sparseTransportPolytope`, `isCompact_rowSparseTransportSet`,
  `rowSparseKantorovichValue`, `kantorovichValue_le_rowSparseKantorovichValue`,
  `exists_isMinOn_rowSparseTransportSet_iff`,
  `rowSparseKantorovichValue_eq_sInf_feasibleSupportMasks`.
- `l0UnitCross`, `l1ClosedUnitBall`, `l1UnitSphere`, `convexHull_l0UnitCross`,
  `l1ClosedUnitBall_subset_of_convex_of_l0UnitCross_subset`,
  `l1UnitSphere_subset_convexHull_l0UnitCross`,
  `zero_mem_convexHull_l0UnitCross_and_notMem_l1UnitSphere`,
  `convexHull_l0UnitCross_finTwo_ne_l1UnitSphere`.
- `lassoResidualSq`, `isMinOn_lassoResidualSq_of_isMinOn_penalized`, `l1RelaxedTransportSet`,
  `sum_abs_row_eq_of_mem_transportPolytope`, `l1RelaxedTransportSet_eq_empty_of_exists_lt`,
  `l1RelaxedTransportSet_eq_transportPolytope_of_forall_le`, `l1RelaxedTransportSet_dichotomy`.
- `surrogateOneScore`, `surrogateTwoScore`, `IsSurrogateThreeScore`,
  `exists_isSurrogateThreeScore`, `surrogateFourScore`, `surrogateTwoScore_lt_of_cost_lt`,
  `surrogateTwoScore_lt_of_mass_lt`, `exists_surrogateTwoScore_mass_inversion_finTwo`,
  `exampleImportanceScore`, `exampleTopTwoMask`, `exampleImportanceScore_strict_row_min`,
  `sparseTransportPolytope_exampleTopTwoMask_eq`,
  `isMinOn_sparseTransportPolytope_of_support_subset`,
  `isMinOn_rowSparseTransportSet_of_isMinOn_transportPolytope`, `suboptimalHeurCost`,
  `suboptimalHeurMask`, `exists_surrogateTwoScore_topTwo_strictly_suboptimal_finThree`.
- `mergedTimeOTSet`, `isCompact_mergedTimeOTSet`, `exists_isMinOn_mergedTimeOTSet_iff`,
  `mem_mergedTimeOTSet_of_stepwise_rowSparse_of_le`,
  `mem_mergedTimeOTSet_of_stepwise_rowSparse_of_rowSum_le`, `twoStageCounterexampleCap`,
  `twoStageCounterexamplePlan`,
  `exists_stageOne_and_uncapacitated_stageTwo_not_mem_mergedTimeOTSet`.

## Source correspondence

- Section 4 (merged time-parameterized formulation): `mergedTimeOTSet`,
  `isCompact_mergedTimeOTSet`, `exists_isMinOn_mergedTimeOTSet_iff`.
- Section 6 (sparsity-constrained optimal transport, `ℓ₁` relaxation, and importance-score
  surrogates): `rowSupportCard`, `rowSparseTransportSet`,
  `not_convex_rowSparseTransportSet_finTwo`,
  `rowSparseTransportSet_eq_biUnion_sparseTransportPolytope`,
  `rowSparseKantorovichValue_eq_sInf_feasibleSupportMasks`, `convexHull_l0UnitCross`,
  `l1ClosedUnitBall_subset_of_convex_of_l0UnitCross_subset`, `lassoResidualSq`,
  `isMinOn_lassoResidualSq_of_isMinOn_penalized`, `l1RelaxedTransportSet_dichotomy`,
  `surrogateOneScore`, `surrogateTwoScore`, `IsSurrogateThreeScore`,
  `exists_isSurrogateThreeScore`, `surrogateFourScore`, `exampleImportanceScore`,
  `isMinOn_sparseTransportPolytope_of_support_subset`,
  `exists_surrogateTwoScore_topTwo_strictly_suboptimal_finThree`.
- Section 7 (two-stage discussion): `mem_mergedTimeOTSet_of_stepwise_rowSparse_of_le`,
  `mem_mergedTimeOTSet_of_stepwise_rowSparse_of_rowSum_le`,
  `exists_stageOne_and_uncapacitated_stageTwo_not_mem_mergedTimeOTSet`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2502_10607

open Matrix

/-! ### 1. Row `ℓ₀`-sparsity-constrained optimal transport -/

section RowSupportDefs
variable {ι κ : Type*} [Fintype κ]

/-- The row `ℓ₀` support count `‖P_{j,·}‖₀` of row `j` of `P`, counting `{k | P j k ≠ 0}`. -/
def rowSupportCard (P : Matrix ι κ ℝ) (j : ι) : ℕ :=
  by classical exact (Finset.univ.filter fun k ↦ P j k ≠ 0).card

theorem rowSupportCard_def (P : Matrix ι κ ℝ) (j : ι) :
    rowSupportCard P j = by classical exact (Finset.univ.filter fun k ↦ P j k ≠ 0).card := rfl

/-- Expression of `rowSupportCard` under a decidable equality instance on `ℝ`. -/
theorem rowSupportCard_eq_card_filter [DecidableEq ℝ] (P : Matrix ι κ ℝ) (j : ι) :
    rowSupportCard P j = (Finset.univ.filter fun k ↦ P j k ≠ 0).card := by
  rw [rowSupportCard_def]; congr 1; ext k; simp

@[simp, grind =]
theorem rowSupportCard_zero (j : ι) : rowSupportCard (0 : Matrix ι κ ℝ) j = 0 := by
  classical simp [rowSupportCard_def]

/-- Every row of `P : Matrix ι κ ℝ` has at most `Fintype.card κ` nonzero entries. -/
theorem rowSupportCard_le_card (P : Matrix ι κ ℝ) (j : ι) :
    rowSupportCard P j ≤ Fintype.card κ := by
  classical rw [rowSupportCard_def]; exact Finset.card_filter_le _ _

/-- Every row of a deterministic Monge plan `mongePlan a σ` has at most one nonzero entry. -/
theorem rowSupportCard_mongePlan_le_one (a : ι → ℝ) (σ : ι → κ) (j : ι) :
    rowSupportCard (mongePlan a σ) j ≤ 1 := by
  classical
  rw [rowSupportCard_def]
  refine (Finset.card_le_card fun k hk ↦ ?_).trans (Finset.card_singleton (σ j)).le
  rw [Finset.mem_filter] at hk; rw [Finset.mem_singleton]
  by_contra hne; exact hk.2 (mongePlan_apply_ne a σ (Ne.symm hne))

/-- Number of target indices `k` paired with source `j` in a support mask `S : Finset (ι × κ)`. -/
def maskRowCard (S : Finset (ι × κ)) (j : ι) : ℕ :=
  by classical exact (Finset.univ.filter fun k ↦ (j, k) ∈ S).card

theorem maskRowCard_def (S : Finset (ι × κ)) (j : ι) :
    maskRowCard S j = by classical exact (Finset.univ.filter fun k ↦ (j, k) ∈ S).card := rfl

/-- Expression of `maskRowCard` when `ι` and `κ` have decidable equality. -/
theorem maskRowCard_eq_card_filter [DecidableEq ι] [DecidableEq κ] (S : Finset (ι × κ)) (j : ι) :
    maskRowCard S j = (Finset.univ.filter fun k ↦ (j, k) ∈ S).card := by
  rw [maskRowCard_def]; congr 1; ext k; simp
end RowSupportDefs

section RowSparseTransport
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Feasible set of row-sparsity-constrained transport plans between `a` and `b`: plans
`P ∈ Matrix.transportPolytope a b` satisfying `(rowSupportCard P j : ℝ) ≤ s j` for every `j`. -/
def rowSparseTransportSet (s : ι → ℝ) (a : ι → ℝ) (b : κ → ℝ) : Set (Matrix ι κ ℝ) :=
  {P | P ∈ transportPolytope a b ∧ ∀ j, (rowSupportCard P j : ℝ) ≤ s j}

theorem rowSparseTransportSet_def (s : ι → ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    rowSparseTransportSet s a b =
      {P | P ∈ transportPolytope a b ∧ ∀ j, (rowSupportCard P j : ℝ) ≤ s j} := rfl

@[simp, grind =]
theorem mem_rowSparseTransportSet_iff {s : ι → ℝ} {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} :
    P ∈ rowSparseTransportSet s a b ↔
      P ∈ transportPolytope a b ∧ ∀ j, (rowSupportCard P j : ℝ) ≤ s j := Iff.rfl

/-- Every row-sparse transport plan belongs to `Matrix.transportPolytope a b`. -/
theorem rowSparseTransportSet_subset_transportPolytope (s : ι → ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    rowSparseTransportSet s a b ⊆ transportPolytope a b := fun _ hP ↦ hP.1

/-- Every feasible Monge plan belongs to `rowSparseTransportSet s a b` whenever `1 ≤ s j`
for all `j`. -/
theorem mongePlan_mem_rowSparseTransportSet {s : ι → ℝ} {a : ι → ℝ} {b : κ → ℝ} {σ : ι → κ}
    (hmem : mongePlan a σ ∈ transportPolytope a b) (hs : ∀ j, 1 ≤ s j) :
    mongePlan a σ ∈ rowSparseTransportSet s a b :=
  ⟨hmem, fun j ↦ le_trans (by exact_mod_cast rowSupportCard_mongePlan_le_one a σ j) (hs j)⟩
end RowSparseTransport

section FeasibleSupportMasksDefs
variable {ι : Type*} [Fintype ι] (κ : Type*) [Fintype κ]

/-- Finite collection of support masks `S : Finset (ι × κ)` satisfying
`(maskRowCard S j : ℝ) ≤ s j` for every source `j`. -/
def feasibleSupportMasks (s : ι → ℝ) : Finset (Finset (ι × κ)) :=
  by classical exact Finset.univ.filter fun S ↦ ∀ j, (maskRowCard S j : ℝ) ≤ s j

theorem feasibleSupportMasks_def (s : ι → ℝ) :
    feasibleSupportMasks κ s =
      by classical exact Finset.univ.filter fun S ↦ ∀ j, (maskRowCard S j : ℝ) ≤ s j := rfl
end FeasibleSupportMasksDefs

section RowSparseTransportUnion
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

@[simp, grind =]
theorem mem_feasibleSupportMasks_iff {s : ι → ℝ} {S : Finset (ι × κ)} :
    S ∈ feasibleSupportMasks κ s ↔ ∀ j, (maskRowCard S j : ℝ) ≤ s j := by
  classical simp [feasibleSupportMasks_def]

/-- Decomposition of `rowSparseTransportSet s a b` as the finite union of convex
support-restricted polytopes `Matrix.sparseTransportPolytope S a b` over
`S ∈ feasibleSupportMasks κ s`. -/
theorem rowSparseTransportSet_eq_biUnion_sparseTransportPolytope (s : ι → ℝ) (a : ι → ℝ)
    (b : κ → ℝ) :
    rowSparseTransportSet s a b =
      ⋃ S ∈ feasibleSupportMasks κ s, sparseTransportPolytope S a b := by
  classical
  ext P
  simp only [mem_rowSparseTransportSet_iff, mem_transportPolytope, Set.mem_iUnion, exists_prop,
    mem_feasibleSupportMasks_iff, mem_sparseTransportPolytope_iff]
  refine ⟨fun ⟨⟨hP0, hPm⟩, hs⟩ ↦ ?_, fun ⟨S, hS, hP0, hPm, hsupp⟩ ↦ ⟨⟨hP0, hPm⟩, fun j ↦ ?_⟩⟩
  · refine ⟨Finset.univ.filter fun p : ι × κ ↦ P p.1 p.2 ≠ 0, fun j ↦ ?_, hP0, hPm,
      fun i j hij ↦ by simpa [Finset.mem_filter] using hij⟩
    have hcard : maskRowCard (Finset.univ.filter fun p : ι × κ ↦ P p.1 p.2 ≠ 0) j =
        rowSupportCard P j := by rw [maskRowCard_def, rowSupportCard_def]; congr 1; ext k; simp
    exact hcard ▸ hs j
  · have hle : rowSupportCard P j ≤ maskRowCard S j := by
      rw [rowSupportCard_def, maskRowCard_def]; refine Finset.card_le_card fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hkS; exact hk (hsupp j k hkS)
    exact (Nat.cast_le.2 hle).trans (hS j)

/-- The row-sparse transport set `rowSparseTransportSet s a b` is compact. -/
theorem isCompact_rowSparseTransportSet (s : ι → ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    IsCompact (rowSparseTransportSet s a b) := by
  rw [rowSparseTransportSet_eq_biUnion_sparseTransportPolytope]
  exact (feasibleSupportMasks κ s).finite_toSet.isCompact_biUnion fun S _ ↦
    isCompact_sparseTransportPolytope S a b

/-- The row-sparse transport set `rowSparseTransportSet s a b` is closed. -/
theorem isClosed_rowSparseTransportSet (s : ι → ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    IsClosed (rowSparseTransportSet s a b) := (isCompact_rowSparseTransportSet s a b).isClosed

private lemma continuous_frobenius_inner_const_left (C : Matrix ι κ ℝ) :
    Continuous fun P : Matrix ι κ ℝ ↦ ⟪C, P⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul]; fun_prop

/-- The Frobenius transport costs over `rowSparseTransportSet s a b` are bounded below. -/
theorem bddBelow_image_inner_rowSparseTransportSet (C : Matrix ι κ ℝ) (s : ι → ℝ) (a : ι → ℝ)
    (b : κ → ℝ) : BddBelow ((fun P ↦ ⟪C, P⟫_ℝ) '' rowSparseTransportSet s a b) :=
  ((isCompact_rowSparseTransportSet s a b).image (continuous_frobenius_inner_const_left C)).bddBelow

/-- Optimal value of the row-`ℓ₀`-sparsity-constrained transport problem: the infimum of `⟪C, P⟫_ℝ`
over `P ∈ rowSparseTransportSet s a b`. -/
def rowSparseKantorovichValue (C : Matrix ι κ ℝ) (s : ι → ℝ) (a : ι → ℝ) (b : κ → ℝ) : ℝ :=
  sInf ((fun P ↦ ⟪C, P⟫_ℝ) '' rowSparseTransportSet s a b)

theorem rowSparseKantorovichValue_def (C : Matrix ι κ ℝ) (s : ι → ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    rowSparseKantorovichValue C s a b =
      sInf ((fun P ↦ ⟪C, P⟫_ℝ) '' rowSparseTransportSet s a b) := rfl

/-- Every feasible row-sparse plan has Frobenius cost at least
`rowSparseKantorovichValue C s a b`. -/
theorem rowSparseKantorovichValue_le_of_mem (C : Matrix ι κ ℝ) {s : ι → ℝ} {a : ι → ℝ}
    {b : κ → ℝ} {P : Matrix ι κ ℝ} (hP : P ∈ rowSparseTransportSet s a b) :
    rowSparseKantorovichValue C s a b ≤ ⟪C, P⟫_ℝ :=
  csInf_le (bddBelow_image_inner_rowSparseTransportSet C s a b) ⟨P, hP, rfl⟩

/-- If `P ∈ rowSparseTransportSet s a b` minimizes `Q ↦ ⟪C, Q⟫_ℝ` on
`rowSparseTransportSet s a b`, then `rowSparseKantorovichValue C s a b = ⟪C, P⟫_ℝ`. -/
theorem rowSparseKantorovichValue_eq_of_isMinOn {C P : Matrix ι κ ℝ} {s : ι → ℝ} {a : ι → ℝ}
    {b : κ → ℝ} (hP : P ∈ rowSparseTransportSet s a b)
    (hmin : IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (rowSparseTransportSet s a b) P) :
    rowSparseKantorovichValue C s a b = ⟪C, P⟫_ℝ :=
  IsLeast.csInf_eq ⟨⟨P, hP, rfl⟩, fun _ ⟨Q, hQ, hQP⟩ ↦ hQP ▸ isMinOn_iff.1 hmin Q hQ⟩

/-- A minimizer of `Q ↦ ⟪C, Q⟫_ℝ` on `rowSparseTransportSet s a b` exists if and only if
`rowSparseTransportSet s a b` is nonempty. -/
theorem exists_isMinOn_rowSparseTransportSet_iff (C : Matrix ι κ ℝ) (s : ι → ℝ) (a : ι → ℝ)
    (b : κ → ℝ) :
    (∃ P ∈ rowSparseTransportSet s a b,
        IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (rowSparseTransportSet s a b) P) ↔
      (rowSparseTransportSet s a b).Nonempty :=
  ⟨fun ⟨P, hP, _⟩ ↦ ⟨P, hP⟩, fun h ↦ (isCompact_rowSparseTransportSet s a b).exists_isMinOn h
    (continuous_frobenius_inner_const_left C).continuousOn⟩

/-- **Kantorovich relaxation lower bound for row-sparse transport.** Whenever
`rowSparseTransportSet s a b` is nonempty, `kantorovichValue C a b ≤
rowSparseKantorovichValue C s a b`. -/
theorem kantorovichValue_le_rowSparseKantorovichValue (C : Matrix ι κ ℝ) {s : ι → ℝ} {a : ι → ℝ}
    {b : κ → ℝ} (hne : (rowSparseTransportSet s a b).Nonempty) :
    kantorovichValue C a b ≤ rowSparseKantorovichValue C s a b :=
  csInf_le_csInf (bddBelow_image_inner_transportPolytope C a b) (hne.image _)
    (Set.image_mono (rowSparseTransportSet_subset_transportPolytope s a b))

/-- **Combinatorial reduction of row-sparse optimal transport.** Whenever
`rowSparseTransportSet s a b` is nonempty, `rowSparseKantorovichValue C s a b` is the least
element of the finite set of LP values `sInf ((fun P ↦ ⟪C, P⟫_ℝ) '' sparseTransportPolytope S a b)`
over all `S ∈ feasibleSupportMasks κ s` with `(sparseTransportPolytope S a b).Nonempty`. -/
theorem isLeast_feasibleSupportMasks_rowSparseKantorovichValue (C : Matrix ι κ ℝ) {s : ι → ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hne : (rowSparseTransportSet s a b).Nonempty) :
    IsLeast ((fun S ↦ sInf ((fun P ↦ ⟪C, P⟫_ℝ) '' sparseTransportPolytope S a b)) ''
        {S | S ∈ feasibleSupportMasks κ s ∧ (sparseTransportPolytope S a b).Nonempty})
      (rowSparseKantorovichValue C s a b) := by
  obtain ⟨P, hP, hmin⟩ := (exists_isMinOn_rowSparseTransportSet_iff C s a b).2 hne
  have hPval := rowSparseKantorovichValue_eq_of_isMinOn hP hmin
  have hPunion := hP
  rw [rowSparseTransportSet_eq_biUnion_sparseTransportPolytope, Set.mem_iUnion₂] at hPunion
  obtain ⟨S₀, hS₀, hPS₀⟩ := hPunion
  have hsub : ∀ {S : Finset (ι × κ)}, S ∈ feasibleSupportMasks κ s →
      sparseTransportPolytope S a b ⊆ rowSparseTransportSet s a b := fun hS Q hQ ↦ by
    rw [rowSparseTransportSet_eq_biUnion_sparseTransportPolytope]; exact Set.mem_biUnion hS hQ
  refine ⟨⟨S₀, ⟨hS₀, ⟨P, hPS₀⟩⟩, ?_⟩, ?_⟩
  · rw [hPval]
    exact IsLeast.csInf_eq ⟨⟨P, hPS₀, rfl⟩,
      fun _ ⟨Q, hQ, hQP⟩ ↦ hQP ▸ isMinOn_iff.1 hmin Q (hsub hS₀ hQ)⟩
  · rintro _ ⟨S, ⟨hS, hSne⟩, rfl⟩
    exact le_csInf (hSne.image _) fun _ ⟨Q, hQ, hQP⟩ ↦
      hQP ▸ rowSparseKantorovichValue_le_of_mem C (hsub hS hQ)

/-- Unconditional identity expressing `rowSparseKantorovichValue C s a b` as the infimum over
nonempty feasible support masks `S ∈ feasibleSupportMasks κ s` of the support-restricted LP
value `sInf ((fun P ↦ ⟪C, P⟫_ℝ) '' Matrix.sparseTransportPolytope S a b)`. -/
theorem rowSparseKantorovichValue_eq_sInf_feasibleSupportMasks (C : Matrix ι κ ℝ) (s : ι → ℝ)
    (a : ι → ℝ) (b : κ → ℝ) :
    rowSparseKantorovichValue C s a b =
      sInf ((fun S ↦ sInf ((fun P ↦ ⟪C, P⟫_ℝ) '' sparseTransportPolytope S a b)) ''
        {S | S ∈ feasibleSupportMasks κ s ∧ (sparseTransportPolytope S a b).Nonempty}) := by
  by_cases hne : (rowSparseTransportSet s a b).Nonempty
  · exact (isLeast_feasibleSupportMasks_rowSparseKantorovichValue C hne).csInf_eq.symm
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hempty :
        {S | S ∈ feasibleSupportMasks κ s ∧ (sparseTransportPolytope S a b).Nonempty} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro S ⟨hS, Q, hQ⟩
      have hQ' : Q ∈ rowSparseTransportSet s a b := by
        rw [rowSparseTransportSet_eq_biUnion_sparseTransportPolytope]; exact Set.mem_biUnion hS hQ
      exact Set.notMem_empty Q (hne ▸ hQ')
    rw [rowSparseKantorovichValue_def, hne, hempty]; simp

private lemma isWeightVec_half_finTwo :
    MeasureTheory.IsWeightVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
  rw [MeasureTheory.isWeightVec_iff]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- **Non-convexity witness for row-sparse optimal transport.** For uniform probability marginals
`a = b = ![1 / 2, 1 / 2]` on `Fin 2` and one-sparse bound `s = ![1, 1]`, the permutation plans
`![![1 / 2, 0], ![0, 1 / 2]]` and `![![0, 1 / 2], ![1 / 2, 0]]` belong to
`rowSparseTransportSet s a b`, whereas their midpoint does not. -/
theorem exists_midpoint_notMem_rowSparseTransportSet_finTwo :
    MeasureTheory.IsWeightVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
      (of ![![1 / 2, 0], ![0, 1 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) ∈
        rowSparseTransportSet ![1, 1] ![1 / 2, 1 / 2] ![1 / 2, 1 / 2] ∧
      (of ![![0, 1 / 2], ![1 / 2, 0]] : Matrix (Fin 2) (Fin 2) ℝ) ∈
        rowSparseTransportSet ![1, 1] ![1 / 2, 1 / 2] ![1 / 2, 1 / 2] ∧
      (1 / 2 : ℝ) • (of ![![1 / 2, 0], ![0, 1 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 / 2 : ℝ) • (of ![![0, 1 / 2], ![1 / 2, 0]] : Matrix (Fin 2) (Fin 2) ℝ) ∉
        rowSparseTransportSet ![1, 1] ![1 / 2, 1 / 2] ![1 / 2, 1 / 2] := by
  classical
  have hP₀_eq : (of ![![1 / 2, 0], ![0, 1 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) =
      mongePlan (![1 / 2, 1 / 2]) ![(0 : Fin 2), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mongePlan_apply]
  have hP₁_eq : (of ![![0, 1 / 2], ![1 / 2, 0]] : Matrix (Fin 2) (Fin 2) ℝ) =
      mongePlan (![1 / 2, 1 / 2]) ![(1 : Fin 2), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mongePlan_apply]
  refine ⟨isWeightVec_half_finTwo, ?_, ?_, ?_⟩
  · rw [hP₀_eq]
    refine mongePlan_mem_rowSparseTransportSet ?_ fun j ↦ by fin_cases j <;> norm_num
    rw [← hP₀_eq, mem_transportPolytope, hasMarginals_def]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
      ⟨fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two],
        fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_two]⟩⟩
  · rw [hP₁_eq]
    refine mongePlan_mem_rowSparseTransportSet ?_ fun j ↦ by fin_cases j <;> norm_num
    rw [← hP₁_eq, mem_transportPolytope, hasMarginals_def]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
      ⟨fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two],
        fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_two]⟩⟩
  · intro hmid
    have h0 := hmid.2 0
    have hfilt : (Finset.univ.filter fun k : Fin 2 ↦
        (((1 / 2 : ℝ) • (of ![![1 / 2, 0], ![0, 1 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 / 2 : ℝ) • (of ![![0, 1 / 2], ![1 / 2, 0]] : Matrix (Fin 2) (Fin 2) ℝ)) 0 k) ≠ 0) =
        Finset.univ := by
      ext k; fin_cases k <;> simp
    have hcard : rowSupportCard
        ((1 / 2 : ℝ) • (of ![![1 / 2, 0], ![0, 1 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 / 2 : ℝ) • (of ![![0, 1 / 2], ![1 / 2, 0]] : Matrix (Fin 2) (Fin 2) ℝ)) 0 = 2 := by
      rw [rowSupportCard_def, hfilt]; decide
    rw [hcard] at h0; norm_num at h0

/-- The row-sparse transport set `rowSparseTransportSet ![1, 1] ![1 / 2, 1 / 2]
![1 / 2, 1 / 2]` on `Fin 2 × Fin 2` is not convex. -/
theorem not_convex_rowSparseTransportSet_finTwo :
    ¬ Convex ℝ (rowSparseTransportSet (![1, 1] : Fin 2 → ℝ)
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ)) := fun hconv ↦
  let ⟨_, hP₀, hP₁, hmid⟩ := exists_midpoint_notMem_rowSparseTransportSet_finTwo
  hmid (hconv hP₀ hP₁ (by norm_num) (by norm_num) (by norm_num))
end RowSparseTransportUnion

/-! ### 2. Geometric `ℓ₁` convex hull of the `ℓ₀` unit cross -/

section UnitCrossDefs
/-- The `ℓ₀` unit cross `B₀ = ⋃ i, {c : ι → ℝ | (∀ j ≠ i, c j = 0) ∧ |c i| ≤ 1}` of vectors
supported on at most one coordinate with magnitude bounded by `1`. -/
def l0UnitCross (ι : Type*) : Set (ι → ℝ) := {c | ∃ i, (∀ j ≠ i, c j = 0) ∧ |c i| ≤ 1}

theorem l0UnitCross_def (ι : Type*) :
    l0UnitCross ι = {c | ∃ i, (∀ j ≠ i, c j = 0) ∧ |c i| ≤ 1} := rfl

@[simp, grind =]
theorem mem_l0UnitCross_iff {ι : Type*} {c : ι → ℝ} :
    c ∈ l0UnitCross ι ↔ ∃ i, (∀ j ≠ i, c j = 0) ∧ |c i| ≤ 1 := Iff.rfl
end UnitCrossDefs

section L1BallDefs
variable (ι : Type*) [Fintype ι]

/-- The closed `ℓ₁` unit ball `{c : ι → ℝ | ∑ i, |c i| ≤ 1}`. -/
def l1ClosedUnitBall : Set (ι → ℝ) := {c | ∑ i, |c i| ≤ 1}

theorem l1ClosedUnitBall_def : l1ClosedUnitBall ι = {c | ∑ i, |c i| ≤ 1} := rfl

/-- The `ℓ₁` unit sphere `{c : ι → ℝ | ∑ i, |c i| = 1}`. -/
def l1UnitSphere : Set (ι → ℝ) := {c | ∑ i, |c i| = 1}

theorem l1UnitSphere_def : l1UnitSphere ι = {c | ∑ i, |c i| = 1} := rfl
end L1BallDefs

section L1ConvexHull
variable {ι : Type*} [Fintype ι]

@[simp, grind =]
theorem mem_l1ClosedUnitBall_iff {c : ι → ℝ} :
    c ∈ l1ClosedUnitBall ι ↔ ∑ i, |c i| ≤ 1 := Iff.rfl

@[simp, grind =]
theorem mem_l1UnitSphere_iff {c : ι → ℝ} :
    c ∈ l1UnitSphere ι ↔ ∑ i, |c i| = 1 := Iff.rfl

/-- The closed `ℓ₁` unit ball `l1ClosedUnitBall ι` is convex. -/
theorem convex_l1ClosedUnitBall : Convex ℝ (l1ClosedUnitBall ι) := by
  intro x hx y hy a b ha hb hab
  rw [mem_l1ClosedUnitBall_iff] at hx hy ⊢
  calc
    ∑ i, |(a • x + b • y) i|
        ≤ ∑ i, (a * |x i| + b * |y i|) := Finset.sum_le_sum fun i _ ↦ by
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha,
            abs_of_nonneg hb] using abs_add_le (a * x i) (b * y i)
    _ = a * (∑ i, |x i|) + b * (∑ i, |y i|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

/-- Every element of `l0UnitCross ι` belongs to `l1ClosedUnitBall ι`. -/
theorem l0UnitCross_subset_l1ClosedUnitBall : l0UnitCross ι ⊆ l1ClosedUnitBall ι := by
  rintro c ⟨i, h0, hi⟩
  rwa [mem_l1ClosedUnitBall_iff, Finset.sum_eq_single i (fun j _ hj ↦ by simp [h0 j hj]) (by simp)]

/-- **Ramirez–Kreinovich–Argaez convex-hull theorem.** On a nonempty finite index type `ι`, the
convex hull of `l0UnitCross ι` equals `l1ClosedUnitBall ι`. -/
theorem convexHull_l0UnitCross [Nonempty ι] :
    convexHull ℝ (l0UnitCross ι) = l1ClosedUnitBall ι := by
  classical
  refine Set.Subset.antisymm (convexHull_min l0UnitCross_subset_l1ClosedUnitBall
    convex_l1ClosedUnitBall) fun c hc ↦ ?_
  rw [mem_l1ClosedUnitBall_iff] at hc
  set s : ℝ := ∑ i, |c i|
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ abs_nonneg (c i)
  rcases hs0.eq_or_lt with hs_eq | hs_pos
  · have hc0 : ∀ i, c i = 0 := fun i ↦ _root_.abs_eq_zero.1 <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (c j)).1 hs_eq.symm i
        (Finset.mem_univ i)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact subset_convexHull ℝ _ ⟨i₀, fun j _ ↦ hc0 j, by simp [hc0 i₀]⟩
  · let w : ι → ℝ := fun i ↦ |c i| / s
    let z : ι → ι → ℝ := fun i j ↦ if j = i then (if 0 ≤ c i then s else -s) else 0
    have hw0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i :=
      fun i _ ↦ div_nonneg (abs_nonneg (c i)) hs_pos.le
    have hw1 : ∑ i, w i = 1 := by dsimp only [w]; rw [← Finset.sum_div]; exact div_self hs_pos.ne'
    have hz : ∀ i ∈ (Finset.univ : Finset ι), z i ∈ convexHull ℝ (l0UnitCross ι) := fun i _ ↦ by
      refine subset_convexHull ℝ _ ⟨i, fun j hj ↦ by simp [z, hj], ?_⟩
      simp only [z, ↓reduceIte]; split_ifs <;> simp [abs_of_pos hs_pos, hc]
    have hsum : ∑ i, w i • z i = c := by
      ext j; rw [Finset.sum_apply, Finset.sum_eq_single j
        (fun i _ hij ↦ by simp [z, Ne.symm hij]) (by simp)]
      simp only [Pi.smul_apply, smul_eq_mul, w, z, ↓reduceIte]
      split_ifs with hcj
      · rw [abs_of_nonneg hcj, div_mul_cancel₀ _ hs_pos.ne']
      · rw [abs_of_neg (not_le.1 hcj)]; field_simp [hs_pos.ne']
    exact hsum ▸ (convex_convexHull ℝ (l0UnitCross ι)).sum_mem hw0 hw1 hz

/-- **Minimality of the `ℓ₁` relaxation over `B₀`.** On a nonempty finite index type `ι`, every
convex set containing `l0UnitCross ι` also contains `l1ClosedUnitBall ι`. -/
theorem l1ClosedUnitBall_subset_of_convex_of_l0UnitCross_subset [Nonempty ι] {S : Set (ι → ℝ)}
    (hconv : Convex ℝ S) (hsub : l0UnitCross ι ⊆ S) : l1ClosedUnitBall ι ⊆ S := by
  rw [← convexHull_l0UnitCross]; exact convexHull_min hsub hconv

/-- The `ℓ₁` unit sphere `l1UnitSphere ι` is contained in `convexHull ℝ (l0UnitCross ι)` for
every nonempty finite index type `ι`. -/
theorem l1UnitSphere_subset_convexHull_l0UnitCross [Nonempty ι] :
    l1UnitSphere ι ⊆ convexHull ℝ (l0UnitCross ι) := by
  rw [convexHull_l0UnitCross]; exact fun _ hc ↦ hc.le

/-- On any nonempty finite index type `ι`, the zero vector belongs to
`convexHull ℝ (l0UnitCross ι)` while failing to belong to `l1UnitSphere ι`. -/
theorem zero_mem_convexHull_l0UnitCross_and_notMem_l1UnitSphere [Nonempty ι] :
    (0 : ι → ℝ) ∈ convexHull ℝ (l0UnitCross ι) ∧ (0 : ι → ℝ) ∉ l1UnitSphere ι := by
  rw [convexHull_l0UnitCross, mem_l1ClosedUnitBall_iff, mem_l1UnitSphere_iff]; simp

/-- In dimension `2`, `convexHull ℝ (l0UnitCross (Fin 2))` is strictly larger than
`l1UnitSphere (Fin 2)`. -/
theorem convexHull_l0UnitCross_finTwo_ne_l1UnitSphere :
    convexHull ℝ (l0UnitCross (Fin 2)) ≠ l1UnitSphere (Fin 2) := fun heq ↦
  let ⟨h0, hnot⟩ := zero_mem_convexHull_l0UnitCross_and_notMem_l1UnitSphere (ι := Fin 2)
  hnot (heq ▸ h0)
end L1ConvexHull

/-! ### 3. LASSO penalized-to-constrained formulation -/

section Lasso
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Residual sum of squares `∑ i, (y i - α - ∑ j, β j * X i j) ^ 2` for linear regression with
design matrix `X`, response vector `y`, intercept `α`, and coefficient vector `β`. -/
def lassoResidualSq (X : Matrix m n ℝ) (y : m → ℝ) (α : ℝ) (β : n → ℝ) : ℝ :=
  ∑ i, (y i - α - ∑ j, β j * X i j) ^ 2

theorem lassoResidualSq_def (X : Matrix m n ℝ) (y : m → ℝ) (α : ℝ) (β : n → ℝ) :
    lassoResidualSq X y α β = ∑ i, (y i - α - ∑ j, β j * X i j) ^ 2 := rfl

/-- **Penalized-to-constrained LASSO reduction.** For `0 ≤ lam`, if `(αhat, βhat)` minimizes
`(α, β) ↦ lassoResidualSq X y α β + lam * ∑ j, |β j|` over `Set.univ`, then `(αhat, βhat)`
minimizes `lassoResidualSq X y` over `{p : ℝ × (n → ℝ) | ∑ j, |p.2 j| ≤ ∑ j, |βhat j|}`. -/
theorem isMinOn_lassoResidualSq_of_isMinOn_penalized (X : Matrix m n ℝ) (y : m → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {αhat : ℝ} {βhat : n → ℝ}
    (hmin : IsMinOn (fun p : ℝ × (n → ℝ) ↦ lassoResidualSq X y p.1 p.2 + lam * ∑ j, |p.2 j|)
      Set.univ (αhat, βhat)) :
    IsMinOn (fun p : ℝ × (n → ℝ) ↦ lassoResidualSq X y p.1 p.2)
      {p : ℝ × (n → ℝ) | ∑ j, |p.2 j| ≤ ∑ j, |βhat j|} (αhat, βhat) := by
  rw [isMinOn_iff] at hmin ⊢
  intro p hp; linarith [hmin p (Set.mem_univ p), mul_le_mul_of_nonneg_left hp hlam]
end Lasso

/-! ### 4. Degeneracy and collapse of the row-`ℓ₁` relaxation on transport plans -/

section L1Relaxation
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The row-`ℓ₁`-relaxed transport set
`{P ∈ Matrix.transportPolytope a b | ∀ j, ∑ k, |P j k| ≤ s j}`. -/
def l1RelaxedTransportSet (s : ι → ℝ) (a : ι → ℝ) (b : κ → ℝ) : Set (Matrix ι κ ℝ) :=
  {P | P ∈ transportPolytope a b ∧ ∀ j, ∑ k, |P j k| ≤ s j}

theorem l1RelaxedTransportSet_def (s : ι → ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    l1RelaxedTransportSet s a b = {P | P ∈ transportPolytope a b ∧ ∀ j, ∑ k, |P j k| ≤ s j} := rfl

@[simp, grind =]
theorem mem_l1RelaxedTransportSet_iff {s : ι → ℝ} {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} :
    P ∈ l1RelaxedTransportSet s a b ↔
      P ∈ transportPolytope a b ∧ ∀ j, ∑ k, |P j k| ≤ s j := Iff.rfl

/-- For every `P ∈ Matrix.transportPolytope a b`, the `ℓ₁` norm of row `j` equals `a j`. -/
theorem sum_abs_row_eq_of_mem_transportPolytope {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ transportPolytope a b) (j : ι) : ∑ k, |P j k| = a j := by
  obtain ⟨hP0, hPm⟩ := mem_transportPolytope.1 hP
  exact (Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hP0 j k)).trans
    (((hasMarginals_def P a b).1 hPm).1 j)

/-- Whenever `∃ j, s j < a j`, `l1RelaxedTransportSet s a b` is empty. -/
theorem l1RelaxedTransportSet_eq_empty_of_exists_lt {s : ι → ℝ} {a : ι → ℝ} (b : κ → ℝ)
    (hlt : ∃ j, s j < a j) : l1RelaxedTransportSet s a b = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro P ⟨hP, hs⟩; obtain ⟨j, hj⟩ := hlt
  linarith [sum_abs_row_eq_of_mem_transportPolytope hP j, hs j]

/-- Whenever `∀ j, a j ≤ s j`, `l1RelaxedTransportSet s a b` equals
`Matrix.transportPolytope a b`. -/
theorem l1RelaxedTransportSet_eq_transportPolytope_of_forall_le {s : ι → ℝ} {a : ι → ℝ}
    (b : κ → ℝ) (hle : ∀ j, a j ≤ s j) : l1RelaxedTransportSet s a b = transportPolytope a b := by
  ext P; simp only [mem_l1RelaxedTransportSet_iff, and_iff_left_iff_imp]
  intro hP j; rw [sum_abs_row_eq_of_mem_transportPolytope hP j]; exact hle j

/-- Whenever `∀ j, a j ≤ s j`, minimizing `⟪C, ·⟫_ℝ` over `l1RelaxedTransportSet s a b`
reduces identically to `kantorovichValue C a b`. -/
theorem sInf_image_inner_l1RelaxedTransportSet_eq_kantorovichValue (C : Matrix ι κ ℝ) {s : ι → ℝ}
    {a : ι → ℝ} (b : κ → ℝ) (hle : ∀ j, a j ≤ s j) :
    sInf ((fun P ↦ ⟪C, P⟫_ℝ) '' l1RelaxedTransportSet s a b) = kantorovichValue C a b := by
  rw [l1RelaxedTransportSet_eq_transportPolytope_of_forall_le b hle, kantorovichValue_def]

/-- **Complete dichotomy of the row-`ℓ₁` transport relaxation.** Either `∃ j, s j < a j` and
`l1RelaxedTransportSet s a b = ∅`, or `∀ j, a j ≤ s j` and
`l1RelaxedTransportSet s a b = Matrix.transportPolytope a b`. -/
theorem l1RelaxedTransportSet_dichotomy (s : ι → ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    (∃ j, s j < a j) ∧ l1RelaxedTransportSet s a b = ∅ ∨
      (∀ j, a j ≤ s j) ∧ l1RelaxedTransportSet s a b = transportPolytope a b := by
  by_cases h : ∃ j, s j < a j
  · exact Or.inl ⟨h, l1RelaxedTransportSet_eq_empty_of_exists_lt b h⟩
  · push Not at h; exact Or.inr ⟨h, l1RelaxedTransportSet_eq_transportPolytope_of_forall_le b h⟩
end L1Relaxation

/-! ### 5. Importance-score heuristics, Surrogates 1–4, ideal recovery, and suboptimality -/

section SurrogateScores
variable {ι κ : Type*}

/-- Surrogate 1: multiplicative importance-score surrogate `(a ⊗ b) ⊙ C`. -/
def surrogateOneScore (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  vecMulVec a b ⊙ C

theorem surrogateOneScore_def (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    surrogateOneScore a b C = vecMulVec a b ⊙ C := rfl

@[simp, grind =]
theorem surrogateOneScore_apply (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) (j : ι) (k : κ) :
    surrogateOneScore a b C j k = a j * b k * C j k := rfl

/-- Surrogate 2: reciprocal importance-score surrogate with entries `(((a ⊗ b) ⊙ C) j k)⁻¹`. -/
def surrogateTwoScore (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  of fun j k ↦ ((vecMulVec a b ⊙ C) j k)⁻¹

theorem surrogateTwoScore_def (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    surrogateTwoScore a b C = of fun j k ↦ ((vecMulVec a b ⊙ C) j k)⁻¹ := rfl

@[simp, grind =]
theorem surrogateTwoScore_apply (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) (j : ι) (k : κ) :
    surrogateTwoScore a b C j k = (a j * b k * C j k)⁻¹ := rfl

/-- Surrogate 3: predicate characterizing an unconstrained Kantorovich minimizer
`I ∈ argmin_{γ ∈ U(a, b)} ⟪C, γ⟫_ℝ` used as an importance score in Section 6.3. -/
def IsSurrogateThreeScore [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (I : Matrix ι κ ℝ) : Prop :=
  I ∈ transportPolytope a b ∧ IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope a b) I

@[simp, grind =]
theorem isSurrogateThreeScore_iff [Fintype ι] [Fintype κ] {C I : Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} :
    IsSurrogateThreeScore C a b I ↔
      I ∈ transportPolytope a b ∧ IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope a b) I := Iff.rfl

/-- Whenever `Matrix.transportPolytope a b` is nonempty, a Surrogate 3 importance score exists. -/
theorem exists_isSurrogateThreeScore [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ)
    {a : ι → ℝ} {b : κ → ℝ} (hne : (transportPolytope a b).Nonempty) :
    ∃ I : Matrix ι κ ℝ, IsSurrogateThreeScore C a b I :=
  exists_isMinOn_transportPolytope C hne

/-- Surrogate 4: convex-combination importance-score surrogate `lam • (a ⊗ b) + (1 - lam) • C`. -/
def surrogateFourScore (lam : ℝ) (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  lam • vecMulVec a b + (1 - lam) • C

theorem surrogateFourScore_def (lam : ℝ) (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    surrogateFourScore lam a b C = lam • vecMulVec a b + (1 - lam) • C := rfl

@[simp, grind =]
theorem surrogateFourScore_apply (lam : ℝ) (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) (j : ι)
    (k : κ) :
    surrogateFourScore lam a b C j k = lam * (a j * b k) + (1 - lam) * C j k := by
  simp [surrogateFourScore_def, vecMulVec_apply]

/-- **Cost anti-monotonicity of `surrogateTwoScore`.** For `0 < a j`, `0 < b k`, and
`0 < C₁ j k < C₂ j k`, the cheaper entry `C₁ j k` receives a strictly higher score. -/
theorem surrogateTwoScore_lt_of_cost_lt {a : ι → ℝ} {b : κ → ℝ} {C₁ C₂ : Matrix ι κ ℝ}
    {j : ι} {k : κ} (ha : 0 < a j) (hb : 0 < b k) (hC₁ : 0 < C₁ j k) (hC : C₁ j k < C₂ j k) :
    surrogateTwoScore a b C₂ j k < surrogateTwoScore a b C₁ j k := by
  rw [surrogateTwoScore_apply, surrogateTwoScore_apply]
  have hab : 0 < a j * b k := mul_pos ha hb
  exact inv_strictAnti₀ (mul_pos hab hC₁) (mul_lt_mul_of_pos_left hC hab)

/-- **Product-mass anti-monotonicity of `surrogateTwoScore`.** Because `a j * b k` lies in
the denominator `(a j * b k * C j k)⁻¹`, larger positive product mass `a₁ j * b₁ k < a₂ j * b₂ k`
at positive cost `0 < C j k` strictly decreases `surrogateTwoScore`. -/
theorem surrogateTwoScore_lt_of_mass_lt {a₁ a₂ : ι → ℝ} {b₁ b₂ : κ → ℝ} {C : Matrix ι κ ℝ}
    {j : ι} {k : κ} (ha₁ : 0 < a₁ j) (hb₁ : 0 < b₁ k) (hmass : a₁ j * b₁ k < a₂ j * b₂ k)
    (hC : 0 < C j k) :
    surrogateTwoScore a₂ b₂ C j k < surrogateTwoScore a₁ b₁ C j k := by
  rw [surrogateTwoScore_apply, surrogateTwoScore_apply]
  exact inv_strictAnti₀ (mul_pos (mul_pos ha₁ hb₁) hC) (mul_lt_mul_of_pos_right hmass hC)

/-- Explicit `Fin 2 × Fin 2` witness with probability weight vectors `a = ![1 / 4, 3 / 4]`,
`b = ![1 / 2, 1 / 2]`, and uniform positive cost `C = ![![1, 1], ![1, 1]]` where entry `(1, 0)` has
strictly larger expected mass `(a ⊗ b) 1 0 > (a ⊗ b) 0 0` yet strictly smaller
`surrogateTwoScore`. -/
theorem exists_surrogateTwoScore_mass_inversion_finTwo :
    MeasureTheory.IsWeightVec (![1 / 4, 3 / 4] : Fin 2 → ℝ) ∧
      MeasureTheory.IsWeightVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
      (∀ j k : Fin 2, 0 < (of ![![1, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℝ) j k) ∧
      vecMulVec (![1 / 4, 3 / 4] : Fin 2 → ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 0 <
        vecMulVec (![1 / 4, 3 / 4] : Fin 2 → ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 0 ∧
      surrogateTwoScore (![1 / 4, 3 / 4] : Fin 2 → ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ)
          (of ![![1, 1], ![1, 1]]) 1 0 <
        surrogateTwoScore (![1 / 4, 3 / 4] : Fin 2 → ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ)
          (of ![![1, 1], ![1, 1]]) 0 0 := by
  refine ⟨?_, isWeightVec_half_finTwo, fun j k ↦ by fin_cases j <;> fin_cases k <;> norm_num,
    by norm_num [vecMulVec_apply], by norm_num [surrogateTwoScore_apply]⟩
  rw [MeasureTheory.isWeightVec_iff]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

end SurrogateScores

section WorkedExampleAndOptimality
/-- The worked `3 × 3` importance-score matrix
`![![1 / 5, 1 / 2, 3 / 10], ![1 / 10, 3 / 5, 3 / 10], ![2 / 5, 1 / 5, 2 / 5]]`. -/
def exampleImportanceScore : Matrix (Fin 3) (Fin 3) ℝ :=
  of ![![1 / 5, 1 / 2, 3 / 10], ![1 / 10, 3 / 5, 3 / 10], ![2 / 5, 1 / 5, 2 / 5]]

theorem exampleImportanceScore_def :
    exampleImportanceScore =
      of ![![1 / 5, 1 / 2, 3 / 10], ![1 / 10, 3 / 5, 3 / 10], ![2 / 5, 1 / 5, 2 / 5]] := rfl

/-- Support mask on `Fin 3 × Fin 3` retaining the two highest-scoring entries per row of
`exampleImportanceScore`, zeroing `(0, 0)`, `(1, 0)`, and `(2, 1)`. -/
def exampleTopTwoMask : Finset (Fin 3 × Fin 3) := {(0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 2)}

theorem exampleTopTwoMask_def :
    exampleTopTwoMask = {(0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 2)} := rfl

/-- Entries `(0, 0)`, `(1, 0)`, and `(2, 1)` are the unique strict row-wise minima of rows `0`,
`1`, and `2` of `exampleImportanceScore`. -/
theorem exampleImportanceScore_strict_row_min :
    (∀ k : Fin 3, k ≠ 0 → exampleImportanceScore 0 0 < exampleImportanceScore 0 k) ∧
      (∀ k : Fin 3, k ≠ 0 → exampleImportanceScore 1 0 < exampleImportanceScore 1 k) ∧
      (∀ k : Fin 3, k ≠ 1 → exampleImportanceScore 2 1 < exampleImportanceScore 2 k) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;>
    fin_cases k <;> simp_all [exampleImportanceScore_def] <;> norm_num

private lemma mem_feasibleSupportMasks_finThree_two {S : Finset (Fin 3 × Fin 3)}
    (h : ∀ j : Fin 3, (Finset.univ.filter fun k : Fin 3 ↦ (j, k) ∈ S).card ≤ 2) :
    S ∈ feasibleSupportMasks (Fin 3) (![2, 2, 2] : Fin 3 → ℝ) := by
  rw [mem_feasibleSupportMasks_iff]; intro j; rw [maskRowCard_eq_card_filter]
  have hj := h j; fin_cases j <;> simpa using (Nat.cast_le.2 hj : (_ : ℝ) ≤ (2 : ℕ))

/-- The mask `exampleTopTwoMask` belongs to `feasibleSupportMasks (Fin 3) ![2, 2, 2]`. -/
theorem exampleTopTwoMask_mem_feasibleSupportMasks :
    exampleTopTwoMask ∈ feasibleSupportMasks (Fin 3) (![2, 2, 2] : Fin 3 → ℝ) :=
  mem_feasibleSupportMasks_finThree_two fun j ↦ by fin_cases j <;> decide

/-- Restricting `Matrix.transportPolytope a b` to `exampleTopTwoMask` coincides with setting
`P 0 0 = 0`, `P 1 0 = 0`, and `P 2 1 = 0`, and lies inside
`rowSparseTransportSet ![2, 2, 2] a b`. -/
theorem sparseTransportPolytope_exampleTopTwoMask_eq (a b : Fin 3 → ℝ) :
    sparseTransportPolytope exampleTopTwoMask a b =
        {P ∈ transportPolytope a b | P 0 0 = 0 ∧ P 1 0 = 0 ∧ P 2 1 = 0} ∧
      sparseTransportPolytope exampleTopTwoMask a b ⊆
        rowSparseTransportSet (![2, 2, 2] : Fin 3 → ℝ) a b := by
  refine ⟨?_, fun P hP ↦ ?_⟩
  · ext P
    simp only [mem_sparseTransportPolytope_iff, Set.mem_ofPred_eq, mem_transportPolytope, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ ⟨h 0 0 (by decide), h 1 0 (by decide), h 2 1 (by decide)⟩,
        fun ⟨h00, h10, h21⟩ i j hij ↦ by fin_cases i <;> fin_cases j <;>
          simp_all [exampleTopTwoMask_def]⟩
  · rw [rowSparseTransportSet_eq_biUnion_sparseTransportPolytope]
    exact Set.mem_biUnion exampleTopTwoMask_mem_feasibleSupportMasks hP

section IdealScore
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Single-LP optimality under an ideal support mask.** If `Pstar ∈ rowSparseTransportSet s a b`
minimizes `⟪C, ·⟫_ℝ` on `rowSparseTransportSet s a b` and `S ∈ feasibleSupportMasks κ s` covers
every nonzero entry of `Pstar`, then `Pstar` belongs to and minimizes `⟪C, ·⟫_ℝ` on
`Matrix.sparseTransportPolytope S a b`, attaining `rowSparseKantorovichValue C s a b`. -/
theorem isMinOn_sparseTransportPolytope_of_support_subset {C Pstar : Matrix ι κ ℝ} {s : ι → ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hPstar : Pstar ∈ rowSparseTransportSet s a b)
    (hmin : IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (rowSparseTransportSet s a b) Pstar)
    {S : Finset (ι × κ)} (hS : S ∈ feasibleSupportMasks κ s)
    (hsupp : ∀ j k, Pstar j k ≠ 0 → (j, k) ∈ S) :
    Pstar ∈ sparseTransportPolytope S a b ∧
      IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (sparseTransportPolytope S a b) Pstar ∧
      sInf ((fun Q ↦ ⟪C, Q⟫_ℝ) '' sparseTransportPolytope S a b) =
        rowSparseKantorovichValue C s a b := by
  obtain ⟨hP0, hPm⟩ := mem_transportPolytope.1 hPstar.1
  have hPS : Pstar ∈ sparseTransportPolytope S a b :=
    ⟨hP0, hPm, fun j k hnot ↦ by by_contra hne; exact hnot (hsupp j k hne)⟩
  have hsub : sparseTransportPolytope S a b ⊆ rowSparseTransportSet s a b := fun Q hQ ↦ by
    rw [rowSparseTransportSet_eq_biUnion_sparseTransportPolytope]; exact Set.mem_biUnion hS hQ
  have hminS : IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (sparseTransportPolytope S a b) Pstar :=
    hmin.of_subset hsub
  refine ⟨hPS, hminS, ?_⟩
  rw [rowSparseKantorovichValue_eq_of_isMinOn hPstar hmin]
  exact IsLeast.csInf_eq ⟨⟨Pstar, hPS, rfl⟩,
    fun _ ⟨Q, hQ, hQP⟩ ↦ hQP ▸ isMinOn_iff.1 hminS Q hQ⟩

/-- If an unconstrained optimal Kantorovich plan `Pstar` already satisfies the row-sparsity bounds
`s`, then `Pstar` is optimal on `rowSparseTransportSet s a b` and
`rowSparseKantorovichValue C s a b = kantorovichValue C a b`. -/
theorem isMinOn_rowSparseTransportSet_of_isMinOn_transportPolytope {C Pstar : Matrix ι κ ℝ}
    {s : ι → ℝ} {a : ι → ℝ} {b : κ → ℝ} (hPstar : Pstar ∈ rowSparseTransportSet s a b)
    (hmin : IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope a b) Pstar) :
    IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (rowSparseTransportSet s a b) Pstar ∧
      rowSparseKantorovichValue C s a b = kantorovichValue C a b := by
  have hminS : IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (rowSparseTransportSet s a b) Pstar :=
    hmin.of_subset (rowSparseTransportSet_subset_transportPolytope s a b)
  exact ⟨hminS, (rowSparseKantorovichValue_eq_of_isMinOn hPstar hminS).trans
    (kantorovichValue_eq_of_isMinOn hPstar.1 hmin).symm⟩
end IdealScore

/-- Cost matrix `Matrix.of ![![1, 2, 3], ![1, 9, 8], ![9, 1, 8]]` witnessing strict suboptimality
of the top-two `surrogateTwoScore` heuristic on `Fin 3 × Fin 3`. -/
def suboptimalHeurCost : Matrix (Fin 3) (Fin 3) ℝ :=
  of ![![1, 2, 3], ![1, 9, 8], ![9, 1, 8]]

theorem suboptimalHeurCost_def :
    suboptimalHeurCost = of ![![1, 2, 3], ![1, 9, 8], ![9, 1, 8]] := rfl

/-- Support mask on `Fin 3 × Fin 3` selected by retaining the two highest `surrogateTwoScore`
entries per row of `suboptimalHeurCost` under uniform marginals. -/
def suboptimalHeurMask : Finset (Fin 3 × Fin 3) :=
  {(0, 0), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2)}

theorem suboptimalHeurMask_def :
    suboptimalHeurMask = {(0, 0), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2)} := rfl

/-- **Strict suboptimality of the top-`s_j` heuristic with `surrogateTwoScore`.** For uniform
probability marginals `a = b = ![1 / 3, 1 / 3, 1 / 3]` on `Fin 3`, `s = ![2, 2, 2]`, and positive
cost matrix `suboptimalHeurCost`, keeping the top two `surrogateTwoScore` entries per row selects
a feasible nonempty support polytope (`suboptimalHeurMask`) of minimum cost `10 / 3`, whereas
`rowSparseKantorovichValue suboptimalHeurCost s a a = 5 / 3 < 10 / 3`. -/
theorem exists_surrogateTwoScore_topTwo_strictly_suboptimal_finThree :
    MeasureTheory.IsWeightVec (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) ∧
      (∀ j k, 0 < suboptimalHeurCost j k) ∧
      (∀ k : Fin 3, k ≠ 2 →
        surrogateTwoScore ![1 / 3, 1 / 3, 1 / 3] ![1 / 3, 1 / 3, 1 / 3] suboptimalHeurCost 0 2 <
          surrogateTwoScore ![1 / 3, 1 / 3, 1 / 3] ![1 / 3, 1 / 3, 1 / 3] suboptimalHeurCost 0 k) ∧
      (∀ k : Fin 3, k ≠ 1 →
        surrogateTwoScore ![1 / 3, 1 / 3, 1 / 3] ![1 / 3, 1 / 3, 1 / 3] suboptimalHeurCost 1 1 <
          surrogateTwoScore ![1 / 3, 1 / 3, 1 / 3] ![1 / 3, 1 / 3, 1 / 3] suboptimalHeurCost 1 k) ∧
      (∀ k : Fin 3, k ≠ 0 →
        surrogateTwoScore ![1 / 3, 1 / 3, 1 / 3] ![1 / 3, 1 / 3, 1 / 3] suboptimalHeurCost 2 0 <
          surrogateTwoScore ![1 / 3, 1 / 3, 1 / 3] ![1 / 3, 1 / 3, 1 / 3] suboptimalHeurCost 2 k) ∧
      suboptimalHeurMask ∈ feasibleSupportMasks (Fin 3) (![2, 2, 2] : Fin 3 → ℝ) ∧
      (sparseTransportPolytope suboptimalHeurMask
        (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ)).Nonempty ∧
      sInf ((fun Q ↦ ⟪suboptimalHeurCost, Q⟫_ℝ) ''
        sparseTransportPolytope suboptimalHeurMask
          (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ)) = 10 / 3 ∧
      rowSparseKantorovichValue suboptimalHeurCost (![2, 2, 2] : Fin 3 → ℝ)
        (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) = 5 / 3 := by
  set a : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
  set s : Fin 3 → ℝ := ![2, 2, 2]
  have ha : MeasureTheory.IsWeightVec a := by
    rw [MeasureTheory.isWeightVec_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [a], by simp [Fin.sum_univ_three, a]; norm_num⟩
  have hCpos : ∀ j k, 0 < suboptimalHeurCost j k :=
    fun j k ↦ by fin_cases j <;> fin_cases k <;> norm_num [suboptimalHeurCost_def]
  have hS_mem : suboptimalHeurMask ∈ feasibleSupportMasks (Fin 3) s :=
    mem_feasibleSupportMasks_finThree_two fun j ↦ by fin_cases j <;> decide
  let P_heur : Matrix (Fin 3) (Fin 3) ℝ := of ![![1 / 3, 0, 0], ![0, 0, 1 / 3], ![0, 1 / 3, 0]]
  have hP_heur : P_heur ∈ sparseTransportPolytope suboptimalHeurMask a a := by
    rw [mem_sparseTransportPolytope_iff, hasMarginals_def]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P_heur],
      ⟨fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three, P_heur, a],
        fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_three, P_heur, a]⟩,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [suboptimalHeurMask_def, P_heur]⟩
  have hval_heur :
      sInf ((fun Q ↦ ⟪suboptimalHeurCost, Q⟫_ℝ) '' sparseTransportPolytope suboptimalHeurMask a a) =
        10 / 3 := by
    refine IsLeast.csInf_eq ⟨⟨P_heur, hP_heur, ?_⟩, ?_⟩
    · dsimp only; rw [frobenius_real_inner_eq_sum_mul]
      norm_num [Fin.sum_univ_three, suboptimalHeurCost_def, P_heur]
    · rintro _ ⟨Q, hQ, rfl⟩
      dsimp only; rw [mem_sparseTransportPolytope_iff, hasMarginals_def] at hQ
      obtain ⟨hQ0, ⟨hQr, hQc⟩, hQs⟩ := hQ
      have h02 : Q 0 2 = 0 := hQs 0 2 (by decide)
      have h11 : Q 1 1 = 0 := hQs 1 1 (by decide)
      have h20 : Q 2 0 = 0 := hQs 2 0 (by decide)
      have hr0 := hQr 0; have hr1 := hQr 1; have hr2 := hQr 2
      have hc0 := hQc 0; have hc1 := hQc 1
      norm_num [Fin.sum_univ_three, a] at hr0 hr1 hr2 hc0 hc1
      have hQ01 : 0 ≤ Q 0 1 := hQ0 0 1
      rw [frobenius_real_inner_eq_sum_mul]
      norm_num [Fin.sum_univ_three, suboptimalHeurCost_def]; linarith
  let P_opt : Matrix (Fin 3) (Fin 3) ℝ := mongePlan a ![(2 : Fin 3), 0, 1]
  have hP_opt : P_opt ∈ rowSparseTransportSet s a a := by
    refine mongePlan_mem_rowSparseTransportSet ?_ fun j ↦ by fin_cases j <;> norm_num [s]
    rw [mem_transportPolytope, hasMarginals_def]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P_opt, mongePlan_apply, a],
      ⟨fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three, mongePlan_apply, a],
        fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_three, mongePlan_apply, a]⟩⟩
  have hval_opt : rowSparseKantorovichValue suboptimalHeurCost s a a = 5 / 3 := by
    refine IsLeast.csInf_eq ⟨⟨P_opt, hP_opt, ?_⟩, ?_⟩
    · dsimp only [P_opt]; rw [inner_mongePlan]
      norm_num [Fin.sum_univ_three, suboptimalHeurCost_def, a]
    · rintro _ ⟨Q, hQ, rfl⟩
      dsimp only
      obtain ⟨hQ0, hQm⟩ := mem_transportPolytope.1 hQ.1
      obtain ⟨hQr, hQc⟩ := (hasMarginals_def Q a a).1 hQm
      have hr0 := hQr 0; have hr1 := hQr 1; have hr2 := hQr 2
      have hc0 := hQc 0; have hc2 := hQc 2
      norm_num [Fin.sum_univ_three, a] at hr0 hr1 hr2 hc0 hc2
      have h00 := hQ0 0 0; have h11 := hQ0 1 1; have h12 := hQ0 1 2
      have h20 := hQ0 2 0; have h22 := hQ0 2 2
      rw [frobenius_real_inner_eq_sum_mul]
      norm_num [Fin.sum_univ_three, suboptimalHeurCost_def]; linarith
  refine ⟨ha, hCpos,
    fun k hk ↦ by
      fin_cases k <;> (try exact (hk rfl).elim) <;>
        norm_num [surrogateTwoScore_apply, a, suboptimalHeurCost_def],
    fun k hk ↦ by
      fin_cases k <;> (try exact (hk rfl).elim) <;>
        norm_num [surrogateTwoScore_apply, a, suboptimalHeurCost_def],
    fun k hk ↦ by
      fin_cases k <;> (try exact (hk rfl).elim) <;>
        norm_num [surrogateTwoScore_apply, a, suboptimalHeurCost_def],
    hS_mem, ⟨P_heur, hP_heur⟩, hval_heur, hval_opt⟩
end WorkedExampleAndOptimality

/-! ### 6. Merged time-parameterized problem and two-stage decomposition -/

section MergedTimeOT
private lemma isClosed_setOf_rowSupportCard_le {ι κ : Type*} [Fintype κ] (j : ι) (r : ℝ) :
    IsClosed {P : Matrix ι κ ℝ | (rowSupportCard P j : ℝ) ≤ r} := by
  classical
  have heq : {P : Matrix ι κ ℝ | (rowSupportCard P j : ℝ) ≤ r} =
      ⋃ K ∈ Finset.univ.filter (fun K : Finset κ ↦ (K.card : ℝ) ≤ r),
        {P : Matrix ι κ ℝ | ∀ k, k ∉ K → P j k = 0} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    refine ⟨fun h ↦ ⟨Finset.univ.filter fun k ↦ P j k ≠ 0, rowSupportCard_def P j ▸ h,
        fun k hk ↦ by simpa [Finset.mem_filter] using hk⟩, fun ⟨K, hK, hzero⟩ ↦ ?_⟩
    have hle : rowSupportCard P j ≤ K.card := by
      rw [rowSupportCard_def]; refine Finset.card_le_card fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk; by_contra hkK; exact hk.2 (hzero k hkK)
    exact (Nat.cast_le.2 hle).trans hK
  rw [heq]; refine (Finset.finite_toSet _).isClosed_biUnion fun K _ ↦ ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const

variable {τ ι κ : Type*} [Fintype τ] [Fintype ι] [Fintype κ]

/-- Feasible set of the merged time-parameterized optimal transport problem: sequences
`γ : τ → Matrix ι κ ℝ` satisfying `0 ≤ γ t j k ≤ M t j k`,
`(rowSupportCard (γ t) j : ℝ) ≤ s t j`, and `(∑ t, γ t).HasMarginals a b`. -/
def mergedTimeOTSet (M : τ → Matrix ι κ ℝ) (s : τ → ι → ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    Set (τ → Matrix ι κ ℝ) :=
  {γ | (∀ t j k, 0 ≤ γ t j k ∧ γ t j k ≤ M t j k) ∧
    (∀ t j, (rowSupportCard (γ t) j : ℝ) ≤ s t j) ∧ (∑ t, γ t).HasMarginals a b}

theorem mergedTimeOTSet_def (M : τ → Matrix ι κ ℝ) (s : τ → ι → ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    mergedTimeOTSet M s a b =
      {γ | (∀ t j k, 0 ≤ γ t j k ∧ γ t j k ≤ M t j k) ∧
        (∀ t j, (rowSupportCard (γ t) j : ℝ) ≤ s t j) ∧ (∑ t, γ t).HasMarginals a b} := rfl

@[simp, grind =]
theorem mem_mergedTimeOTSet_iff {M : τ → Matrix ι κ ℝ} {s : τ → ι → ℝ} {a : ι → ℝ} {b : κ → ℝ}
    {γ : τ → Matrix ι κ ℝ} :
    γ ∈ mergedTimeOTSet M s a b ↔
      (∀ t j k, 0 ≤ γ t j k ∧ γ t j k ≤ M t j k) ∧
        (∀ t j, (rowSupportCard (γ t) j : ℝ) ≤ s t j) ∧ (∑ t, γ t).HasMarginals a b := Iff.rfl

/-- The merged time-parameterized feasible set `mergedTimeOTSet M s a b` is compact. -/
theorem isCompact_mergedTimeOTSet (M : τ → Matrix ι κ ℝ) (s : τ → ι → ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    IsCompact (mergedTimeOTSet M s a b) := by
  have hbox : IsCompact {γ : τ → Matrix ι κ ℝ | ∀ t j k, 0 ≤ γ t j k ∧ γ t j k ≤ M t j k} := by
    have himg : {γ : τ → Matrix ι κ ℝ | ∀ t j k, 0 ≤ γ t j k ∧ γ t j k ≤ M t j k} =
        (fun f : τ → ι → κ → ℝ ↦ fun t ↦ of (f t)) ''
          (Set.univ.pi fun t ↦ Set.univ.pi fun j ↦ Set.univ.pi fun k ↦ Set.Icc 0 (M t j k)) := by
      ext γ; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨fun t j k ↦ γ t j k, h, rfl⟩, fun ⟨f, hf, hγ⟩ ↦ hγ ▸ hf⟩
    rw [himg]
    exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_Icc).image (by fun_prop)
  have hsplit : mergedTimeOTSet M s a b =
      {γ | ∀ t j k, 0 ≤ γ t j k ∧ γ t j k ≤ M t j k} ∩
        ({γ | ∀ t j, (rowSupportCard (γ t) j : ℝ) ≤ s t j} ∩
          {γ | (∑ t, γ t).HasMarginals a b}) := by
    ext γ; simp only [mergedTimeOTSet_def, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [hsplit]
  refine hbox.inter_right (IsClosed.inter ?_ ?_)
  · simp only [Set.ofPred_forall]; refine isClosed_iInter fun t ↦ isClosed_iInter fun j ↦ ?_
    change IsClosed ((fun γ : τ → Matrix ι κ ℝ ↦ γ t) ⁻¹' {P | (rowSupportCard P j : ℝ) ≤ s t j})
    exact (isClosed_setOf_rowSupportCard_le j (s t j)).preimage (continuous_apply t)
  · simp only [hasMarginals_def, Matrix.sum_apply, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) continuous_const)

/-- A minimizer of `η ↦ ∑ t, ⟪C t, η t⟫_ℝ` on `mergedTimeOTSet M s a b` exists if and only
if `mergedTimeOTSet M s a b` is nonempty. -/
theorem exists_isMinOn_mergedTimeOTSet_iff (C : τ → Matrix ι κ ℝ) (M : τ → Matrix ι κ ℝ)
    (s : τ → ι → ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    (∃ γ ∈ mergedTimeOTSet M s a b,
        IsMinOn (fun η ↦ ∑ t, ⟪C t, η t⟫_ℝ) (mergedTimeOTSet M s a b) γ) ↔
      (mergedTimeOTSet M s a b).Nonempty := by
  refine ⟨fun ⟨γ, hγ, _⟩ ↦ ⟨γ, hγ⟩, fun hne ↦
    (isCompact_mergedTimeOTSet M s a b).exists_isMinOn hne ?_⟩
  simp only [frobenius_real_inner_eq_sum_mul]; fun_prop

/-- **Soundness of two-stage marginal matching when Stage 2 respects capacity bounds.** If `γ₀` has
cumulative marginals `(a, b)`, each `γ t` lies in
`rowSparseTransportSet (s t) (γ₀ t *ᵥ 1) ((γ₀ t)ᵀ *ᵥ 1)`, and `γ t j k ≤ M t j k` holds
entrywise, then `γ ∈ mergedTimeOTSet M s a b`. -/
theorem mem_mergedTimeOTSet_of_stepwise_rowSparse_of_le {M : τ → Matrix ι κ ℝ} {s : τ → ι → ℝ}
    {a : ι → ℝ} {b : κ → ℝ} {γ₀ γ : τ → Matrix ι κ ℝ} (hγ₀ : (∑ t, γ₀ t).HasMarginals a b)
    (hstep : ∀ t, γ t ∈ rowSparseTransportSet (s t) (γ₀ t *ᵥ 1) ((γ₀ t)ᵀ *ᵥ 1))
    (hcap : ∀ t j k, γ t j k ≤ M t j k) : γ ∈ mergedTimeOTSet M s a b := by
  obtain ⟨hγ₀_row, hγ₀_col⟩ := (hasMarginals_def _ a b).1 hγ₀
  rw [mem_mergedTimeOTSet_iff, hasMarginals_def]
  refine ⟨fun t j k ↦ ⟨(mem_transportPolytope.1 (hstep t).1).1 j k, hcap t j k⟩,
    fun t j ↦ (hstep t).2 j, ⟨fun j ↦ ?_, fun k ↦ ?_⟩⟩
  · have hrow_eq : ∀ t, ∑ k, γ t j k = ∑ k, γ₀ t j k := fun t ↦ by
      simpa [mulVec, dotProduct] using
        ((hasMarginals_def _ _ _).1 (mem_transportPolytope.1 (hstep t).1).2).1 j
    calc
      ∑ k, (∑ t, γ t) j k = ∑ t, ∑ k, γ t j k := by
        simp_rw [Matrix.sum_apply]; exact Finset.sum_comm
      _ = ∑ t, ∑ k, γ₀ t j k := Finset.sum_congr rfl fun t _ ↦ hrow_eq t
      _ = ∑ k, (∑ t, γ₀ t) j k := by rw [Finset.sum_comm]; simp_rw [Matrix.sum_apply]
      _ = a j := hγ₀_row j
  · have hcol_eq : ∀ t, ∑ j, γ t j k = ∑ j, γ₀ t j k := fun t ↦ by
      simpa [mulVec, dotProduct] using
        ((hasMarginals_def _ _ _).1 (mem_transportPolytope.1 (hstep t).1).2).2 k
    calc
      ∑ j, (∑ t, γ t) j k = ∑ t, ∑ j, γ t j k := by
        simp_rw [Matrix.sum_apply]; exact Finset.sum_comm
      _ = ∑ t, ∑ j, γ₀ t j k := Finset.sum_congr rfl fun t _ ↦ hcol_eq t
      _ = ∑ j, (∑ t, γ₀ t) j k := by rw [Finset.sum_comm]; simp_rw [Matrix.sum_apply]
      _ = b k := hγ₀_col k

/-- **Automatic capacity preservation under large per-entry capacities.** When
`(γ₀ t *ᵥ 1) j ≤ M t j k` holds entrywise, every uncapacitated Stage-2 solution
`γ t ∈ rowSparseTransportSet (s t) (γ₀ t *ᵥ 1) ((γ₀ t)ᵀ *ᵥ 1)` satisfies
`γ ∈ mergedTimeOTSet M s a b`. -/
theorem mem_mergedTimeOTSet_of_stepwise_rowSparse_of_rowSum_le {M : τ → Matrix ι κ ℝ}
    {s : τ → ι → ℝ} {a : ι → ℝ} {b : κ → ℝ} {γ₀ γ : τ → Matrix ι κ ℝ}
    (hγ₀ : (∑ t, γ₀ t).HasMarginals a b)
    (hstep : ∀ t, γ t ∈ rowSparseTransportSet (s t) (γ₀ t *ᵥ 1) ((γ₀ t)ᵀ *ᵥ 1))
    (hM : ∀ t j k, (γ₀ t *ᵥ 1) j ≤ M t j k) : γ ∈ mergedTimeOTSet M s a b := by
  refine mem_mergedTimeOTSet_of_stepwise_rowSparse_of_le hγ₀ hstep fun t j k ↦ ?_
  obtain ⟨h0, hm⟩ := mem_transportPolytope.1 (hstep t).1
  exact (hm.apply_le h0 j k).1.trans (hM t j k)

/-- Constant per-step capacity `fun _ : Fin 1 ↦ Matrix.of ![![1 / 4, 1 / 4], ![1 / 4, 1 / 4]]`
for the Section 7 two-stage counterexample. -/
def twoStageCounterexampleCap : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ of ![![1 / 4, 1 / 4], ![1 / 4, 1 / 4]]

theorem twoStageCounterexampleCap_def :
    twoStageCounterexampleCap = fun _ ↦ of ![![1 / 4, 1 / 4], ![1 / 4, 1 / 4]] := rfl

/-- Uncapacitated Stage-2 sparse plan `fun _ : Fin 1 ↦ Matrix.of ![![1 / 2, 0], ![0, 1 / 2]]`
for the Section 7 two-stage counterexample. -/
def twoStageCounterexamplePlan : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ of ![![1 / 2, 0], ![0, 1 / 2]]

theorem twoStageCounterexamplePlan_def :
    twoStageCounterexamplePlan = fun _ ↦ of ![![1 / 2, 0], ![0, 1 / 2]] := rfl

/-- **Counterexample to uncapacitated Stage-2 combination.** On `τ = Fin 1` and `ι = κ = Fin 2`
with `a = b = ![1 / 2, 1 / 2]`, capacity `twoStageCounterexampleCap`, and `s 0 = ![1, 1]`, Stage 1
admits `γ₀ = twoStageCounterexampleCap` and uncapacitated Stage 2 admits
`twoStageCounterexamplePlan`, yet `twoStageCounterexamplePlan ∉ mergedTimeOTSet ...` and
`mergedTimeOTSet twoStageCounterexampleCap (fun _ ↦ ![1, 1]) a a = ∅`. -/
theorem exists_stageOne_and_uncapacitated_stageTwo_not_mem_mergedTimeOTSet :
    MeasureTheory.IsWeightVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
      (∀ t j k, 0 ≤ twoStageCounterexampleCap t j k ∧
        twoStageCounterexampleCap t j k ≤ twoStageCounterexampleCap t j k) ∧
      (∑ t, twoStageCounterexampleCap t).HasMarginals
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
      (∀ t, twoStageCounterexamplePlan t ∈
        rowSparseTransportSet (![1, 1] : Fin 2 → ℝ)
          (twoStageCounterexampleCap t *ᵥ 1) ((twoStageCounterexampleCap t)ᵀ *ᵥ 1)) ∧
      twoStageCounterexamplePlan ∉
        mergedTimeOTSet twoStageCounterexampleCap (fun _ : Fin 1 ↦ (![1, 1] : Fin 2 → ℝ))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
      mergedTimeOTSet twoStageCounterexampleCap (fun _ : Fin 1 ↦ (![1, 1] : Fin 2 → ℝ))
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ) = ∅ := by
  classical
  obtain ⟨ha, hP₀, _, _⟩ := exists_midpoint_notMem_rowSparseTransportSet_finTwo
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := of ![![1 / 4, 1 / 4], ![1 / 4, 1 / 4]]
  have hmulVec : M₀ *ᵥ 1 = ![1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [M₀, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hmulVecT : M₀ᵀ *ᵥ 1 = ![1 / 2, 1 / 2] := by
    ext j; fin_cases j <;> simp [M₀, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hempty : mergedTimeOTSet twoStageCounterexampleCap
      (fun _ : Fin 1 ↦ (![1, 1] : Fin 2 → ℝ)) (![1 / 2, 1 / 2]) (![1 / 2, 1 / 2]) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro η ⟨hcap, hsp, hm⟩
    have hrow0 := ((hasMarginals_def _ _ _).1 hm).1 0
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero] at hrow0
    have h00_le := (hcap 0 0 0).2; have h01_le := (hcap 0 0 1).2
    simp only [twoStageCounterexampleCap_def, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h00_le h01_le
    have h00_ne : η 0 0 0 ≠ 0 := by linarith
    have h01_ne : η 0 0 1 ≠ 0 := by linarith
    have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ η 0 0 k ≠ 0) = Finset.univ := by
      ext k; fin_cases k <;> simp [h00_ne, h01_ne]
    have hcard : rowSupportCard (η 0) 0 = 2 := by rw [rowSupportCard_def, hfilt]; decide
    have hsp0 := hsp 0 0; rw [hcard] at hsp0; norm_num at hsp0
  exact ⟨ha,
    fun t j k ↦ by
      fin_cases t; fin_cases j <;> fin_cases k <;> norm_num [twoStageCounterexampleCap_def],
    by rw [hasMarginals_iff_mulVec_one, Fin.sum_univ_one]; exact ⟨hmulVec, hmulVecT⟩,
    fun _ ↦ by
      change (of ![![1 / 2, 0], ![0, 1 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) ∈
        rowSparseTransportSet ![1, 1] (M₀ *ᵥ 1) (M₀ᵀ *ᵥ 1)
      rwa [hmulVec, hmulVecT],
    by rw [hempty]; exact Set.notMem_empty _, hempty⟩
end MergedTimeOT

end Papers.arxiv_2502_10607
