module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Burer, Karthik Natarajan, Rick
   Willemsen, "On the Semidefinite Representability of Continuous Quadratic Submodular
   Minimization With Applications to Pricing and Moment Problems", arXiv:2504.03996v3,
   https://arxiv.org/abs/2504.03996. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03996.CovarianceBounds

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Closed-Form Multivariate Covariance Bounds in Dimension `n`

This module formalizes Section 4.3 (`Closed-form solution in dimension n`,
`main1.tex:1443–1516`) of Burer, Natarajan, and Willemsen
(`arXiv:2504.03996v3`):

1. **All-pairs matrix (`Eq. \label{equ:Adimn}`)**: `allPairsHalfMatrix n = (1/2)(eeᵀ - I)`,
   symmetry `allPairsHalfMatrix_isSymm`, submodularity of `-allPairsHalfMatrix n`
   (`isSubmodularMatrix_neg_allPairsHalfMatrix`), and the pairwise sum identity
   `quadFun_allPairsHalfMatrix_eq_sum`.
2. **Overlap condition (`Eq. \label{conditionfortight}`)**: `marginalsLowerProb`,
   `marginalsUpperProb`, and `MarginalsOverlap n μ σ`, together with its `sup' ≤ inf'`
   characterization `marginalsOverlap_iff_sup'_le_inf'` for `1 ≤ n`.
3. **General pairwise upper bound**: `covarianceProblemOptVal_allPairs_le_sum_min` and
   `covarianceSDPOptVal_allPairs_le_sum_min`.
4. **Proposition 11 (`\label{n-sumofub}`, Eq. `\label{cauchy-general}`)**:
   `exists_comonotone_extremal_measure`, `allPairsCrossMomentOptVal_eq`, and
   `allPairsCrossMomentSDPOptVal_eq`.
5. **Constant-marginal corollary**: `marginalsOverlap_of_const`,
   `allPairsCrossMomentOptVal_eq_of_const`, and `allPairsCrossMomentSDPOptVal_eq_of_const`.
-/

public section

namespace Papers.arxiv_2504_03996

open MeasureTheory
open scoped BigOperators Matrix

section AllPairsMatrix

/-- The symmetric matrix `(1 / 2 : ℝ) * (e eᵀ - I)` whose quadratic form sums all distinct pairs
`ξ_i ξ_j` with `i < j`. -/
@[expose]
noncomputable def allPairsHalfMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)

theorem allPairsHalfMatrix_def (n : ℕ) :
    allPairsHalfMatrix n = Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ) :=
  rfl

theorem allPairsHalfMatrix_apply (n : ℕ) (i j : Fin n) :
    allPairsHalfMatrix n i j = if i = j then 0 else (1 / 2 : ℝ) :=
  rfl

@[simp]
theorem allPairsHalfMatrix_diag (n : ℕ) (i : Fin n) :
    allPairsHalfMatrix n i i = 0 := by
  simp [allPairsHalfMatrix_apply]

theorem allPairsHalfMatrix_two :
    allPairsHalfMatrix 2 = (1 / 2 : ℝ) • !![(0 : ℝ), 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [allPairsHalfMatrix_apply]

/-- Symmetry of `allPairsHalfMatrix n`. -/
theorem allPairsHalfMatrix_isSymm (n : ℕ) : (allPairsHalfMatrix n).IsSymm := by
  ext i j
  simp [allPairsHalfMatrix_apply, Matrix.transpose_apply, eq_comm]

/-- Submodularity of `-allPairsHalfMatrix n` (all off-diagonal entries are `-1/2 ≤ 0`). -/
theorem isSubmodularMatrix_neg_allPairsHalfMatrix (n : ℕ) :
    IsSubmodularMatrix (-allPairsHalfMatrix n) := by
  intro i j hij
  simp [allPairsHalfMatrix_apply, hij]

theorem frobInner_allPairsHalfMatrix_eq_sum {n : ℕ} {Smat : Matrix (Fin n) (Fin n) ℝ}
    (hS : Smat.IsSymm) :
    frobInner (allPairsHalfMatrix n) Smat =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then Smat i j else 0 := by
  rw [frobInner_eq_sum]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, allPairsHalfMatrix n i j * Smat i j) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then (1 / 2 : ℝ) * Smat i j else 0) +
        ∑ i : Fin n, ∑ j : Fin n, if j < i then (1 / 2 : ℝ) * Smat j i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [allPairsHalfMatrix_apply, hij.ne, hij, not_lt_of_gt hij]
    · simp
    · simp [allPairsHalfMatrix_apply, hji.ne', hji, not_lt_of_gt hji, hS.apply i j]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then (1 / 2 : ℝ) * Smat j i else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then (1 / 2 : ℝ) * Smat i j else 0 := by
    rw [Finset.sum_comm]
  rw [hsplit, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Quadratic form of `allPairsHalfMatrix n` equals `∑_{i < j} ξ_i ξ_j`. -/
theorem quadFun_allPairsHalfMatrix_eq_sum (n : ℕ) (ξ : Fin n → ℝ) :
    quadFun (allPairsHalfMatrix n) 0 0 ξ =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then ξ i * ξ j else 0 := by
  rw [← sdpObj_vecMulVec, sdpObj_mk, zero_dotProduct, add_zero, add_zero]
  have hsym : (Matrix.vecMulVec ξ ξ).IsSymm := by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  simpa [Matrix.vecMulVec_apply] using frobInner_allPairsHalfMatrix_eq_sum hsym

end AllPairsMatrix

section OverlapCondition

/-- Lower endpoint `σ² / ((1 - μ)² + σ²)` of the common probability interval for `(μ, σ)`. -/
@[expose]
noncomputable def marginalsLowerProb (μ σ : ℝ) : ℝ :=
  σ ^ 2 / ((1 - μ) ^ 2 + σ ^ 2)

theorem marginalsLowerProb_def :
    marginalsLowerProb = fun μ σ : ℝ ↦ σ ^ 2 / ((1 - μ) ^ 2 + σ ^ 2) :=
  rfl

theorem marginalsLowerProb_apply (μ σ : ℝ) :
    marginalsLowerProb μ σ = σ ^ 2 / ((1 - μ) ^ 2 + σ ^ 2) :=
  rfl

/-- Upper endpoint `μ² / (μ² + σ²)` of the common probability interval for `(μ, σ)`. -/
@[expose]
noncomputable def marginalsUpperProb (μ σ : ℝ) : ℝ :=
  μ ^ 2 / (μ ^ 2 + σ ^ 2)

theorem marginalsUpperProb_def :
    marginalsUpperProb = fun μ σ : ℝ ↦ μ ^ 2 / (μ ^ 2 + σ ^ 2) :=
  rfl

theorem marginalsUpperProb_apply (μ σ : ℝ) :
    marginalsUpperProb μ σ = μ ^ 2 / (μ ^ 2 + σ ^ 2) :=
  rfl

theorem marginalsLowerProb_le_marginalsUpperProb {μ σ : ℝ} (hvar : σ ^ 2 ≤ μ * (1 - μ)) :
    marginalsLowerProb μ σ ≤ marginalsUpperProb μ σ := by
  rw [marginalsLowerProb_apply, marginalsUpperProb_apply]
  by_cases hσ0 : σ = 0
  · subst hσ0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_div]
    positivity
  · have hσ_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ0
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq2 : σ ^ 4 ≤ (μ * (1 - μ)) ^ 2 := by nlinarith [sq_nonneg σ]
    nlinarith [show σ ^ 2 * σ ^ 2 = σ ^ 4 by ring,
      show μ ^ 2 * (1 - μ) ^ 2 = (μ * (1 - μ)) ^ 2 by ring]

/-- Pairwise overlap condition `max_i p̲_i ≤ min_j p̄_j` for marginal intervals
`[marginalsLowerProb (μ i) (σ i), marginalsUpperProb (μ i) (σ i)]`. -/
@[expose]
def MarginalsOverlap (n : ℕ) (μ σ : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, marginalsLowerProb (μ i) (σ i) ≤ marginalsUpperProb (μ j) (σ j)

theorem marginalsOverlap_def (n : ℕ) :
    MarginalsOverlap n = fun μ σ ↦
      ∀ i j : Fin n, marginalsLowerProb (μ i) (σ i) ≤ marginalsUpperProb (μ j) (σ j) :=
  rfl

@[simp]
theorem marginalsOverlap_iff {n : ℕ} {μ σ : Fin n → ℝ} :
    MarginalsOverlap n μ σ ↔
      ∀ i j : Fin n, marginalsLowerProb (μ i) (σ i) ≤ marginalsUpperProb (μ j) (σ j) :=
  Iff.rfl

/-- Equivalence between `MarginalsOverlap n μ σ` and `max_i p̲_i ≤ min_j p̄_j` for `1 ≤ n`. -/
theorem marginalsOverlap_iff_sup'_le_inf' {n : ℕ} (hn : 1 ≤ n) (μ σ : Fin n → ℝ) :
    MarginalsOverlap n μ σ ↔
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ marginalsLowerProb (μ i) (σ i)) ≤
        Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ marginalsUpperProb (μ j) (σ j)) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [marginalsOverlap_iff, Finset.sup'_le_iff (H := hne)]
  refine ⟨fun h i _ ↦ ?_, fun h i j ↦ ?_⟩
  · rw [Finset.le_inf'_iff (H := hne)]
    exact fun j _ ↦ h i j
  · exact (Finset.le_inf'_iff (H := hne) _).mp (h i (Finset.mem_univ i)) j (Finset.mem_univ j)

/-- Constant marginal parameters `(μ₀, σ₀)` automatically satisfy `MarginalsOverlap`. -/
theorem marginalsOverlap_of_const {n : ℕ} {μ₀ σ₀ : ℝ}
    (hfeas : 0 ≤ σ₀ ∧ σ₀ ^ 2 ≤ μ₀ * (1 - μ₀))
    {μ σ : Fin n → ℝ} (hconst : ∀ i : Fin n, μ i = μ₀ ∧ σ i = σ₀) :
    MarginalsOverlap n μ σ := by
  intro i j
  rw [(hconst i).1, (hconst i).2, (hconst j).1, (hconst j).2]
  exact marginalsLowerProb_le_marginalsUpperProb hfeas.2

/-- Non-degenerate witness with distinct strictly positive standard deviations satisfying
feasibility and `MarginalsOverlap 3 μ σ`. -/
theorem nonempty_overlap_nonconst_witness :
    ∃ μ σ : Fin 3 → ℝ,
      (∀ i : Fin 3, 0 < σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i)) ∧ MarginalsOverlap 3 μ σ := by
  refine ⟨![1 / 2, 1 / 2, 1 / 3], ![1 / 4, 1 / 3, 1 / 6], fun i ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> fin_cases j <;>
      simp [marginalsLowerProb_apply, marginalsUpperProb_apply] <;> norm_num

end OverlapCondition

section PairwiseUpperBounds

private lemma integrable_of_unitBox_null {n : ℕ} {ℙ : Measure (Fin n → ℝ)}
    [IsFiniteMeasure ℙ] (hℙ : ℙ (unitBox n)ᶜ = 0)
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) : Integrable g ℙ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hℙ)]
  exact ContinuousOn.integrableOn_compact (isCompact_unitBox n) hg.continuousOn

private lemma integrable_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hint := integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hint, hs]

private lemma mem_unitBox_Icc {n : ℕ} {μ σ : Fin n → ℝ}
    (hvar : ∀ i : Fin n, σ i ^ 2 ≤ μ i * (1 - μ i)) :
    μ ∈ unitBox n := by
  rw [mem_unitBox_iff]
  intro i
  exact ⟨by nlinarith [sq_nonneg (σ i), hvar i], by nlinarith [sq_nonneg (σ i), hvar i]⟩

theorem expected_prod_le_min_bounds_coord {n : ℕ} {μ σ : Fin n → ℝ}
    {ℙ : Measure (Fin n → ℝ)} (hℙ : ℙ ∈ covarianceProblemFeasible n μ σ) (i j : Fin n) :
    ∫ ξ, ξ i * ξ j ∂ℙ ≤ min (μ i) (min (μ j) (μ i * μ j + σ i * σ j)) := by
  rcases hℙ with ⟨hprob, hnull, hσ, hmean, hsec⟩
  let π : (Fin n → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ ![ξ i, ξ j]
  have hπ_meas : Measurable π := by fun_prop
  have hbox2 : MeasurableSet (unitBox 2) := (isCompact_unitBox 2).isClosed.measurableSet
  have hnull2 : (ℙ.map π) (unitBox 2)ᶜ = 0 := by
    rw [Measure.map_apply hπ_meas hbox2.compl]
    refine measure_mono_null (fun ξ hξ ↦ ?_) hnull
    simp only [Set.mem_preimage, Set.mem_compl_iff, mem_unitBox_iff, not_forall] at hξ ⊢
    rcases hξ with ⟨a, ha⟩
    fin_cases a
    · exact ⟨i, ha⟩
    · exact ⟨j, ha⟩
  have hmap_feas : ℙ.map π ∈ covarianceProblemFeasible 2 ![μ i, μ j] ![σ i, σ j] := by
    refine ⟨⟨by rw [Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩, hnull2, fun a ↦ by fin_cases a <;> simp [hσ i, hσ j],
      fun a ↦ ?_, fun a ↦ ?_⟩
    · rw [integral_map hπ_meas.aemeasurable
        (f := fun ξ : Fin 2 → ℝ ↦ ξ a) (continuous_apply a).aestronglyMeasurable]
      fin_cases a <;> simp [π, hmean i, hmean j]
    · rw [integral_map hπ_meas.aemeasurable
        (f := fun ξ : Fin 2 → ℝ ↦ ξ a ^ 2) ((continuous_apply a).pow 2).aestronglyMeasurable]
      fin_cases a <;> simp [π, hsec i, hsec j]
  have h2 := expected_prod_le_min_bounds hmap_feas
  rw [integral_map hπ_meas.aemeasurable
    (f := fun ξ : Fin 2 → ℝ ↦ ξ 0 * ξ 1)
    ((continuous_apply 0).mul (continuous_apply 1)).aestronglyMeasurable] at h2
  simpa [π] using h2

theorem expected_quadFun_allPairs_le_sum_min {n : ℕ} {μ σ : Fin n → ℝ}
    {ℙ : Measure (Fin n → ℝ)} (hℙ : ℙ ∈ covarianceProblemFeasible n μ σ) :
    ∫ ξ, quadFun (allPairsHalfMatrix n) 0 0 ξ ∂ℙ ≤
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then min (μ i) (min (μ j) (μ i * μ j + σ i * σ j)) else 0 := by
  have : IsProbabilityMeasure ℙ := hℙ.1
  have hnull : ℙ (unitBox n)ᶜ = 0 := hℙ.2.1
  have hint : ∀ i j : Fin n,
      Integrable (fun ξ : Fin n → ℝ ↦ if i < j then ξ i * ξ j else 0) ℙ := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      exact integrable_of_unitBox_null hnull ((continuous_apply i).mul (continuous_apply j))
    · simp [hij]
  simp_rw [quadFun_allPairsHalfMatrix_eq_sum]
  rw [integral_finset_sum Finset.univ fun i _ ↦
    integrable_finset_sum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_finset_sum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    exact expected_prod_le_min_bounds_coord hℙ i j
  · simp [hij]

/-- General pairwise sum upper bound `v* ≤ ∑_{i < j} min(μ_i, μ_j, μ_i μ_j + σ_i σ_j)`
for the all-pairs covariance moment problem. -/
theorem covarianceProblemOptVal_allPairs_le_sum_min {n : ℕ} {μ σ : Fin n → ℝ}
    (hfeas : ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i)) :
    covarianceProblemOptVal n (allPairsHalfMatrix n) μ σ ≤
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then min (μ i) (min (μ j) (μ i * μ j + σ i * σ j)) else 0 := by
  have hne := nonempty_covarianceProblemFeasible_iff_sq.mpr hfeas
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨ℙ, hℙ, rfl⟩
  exact expected_quadFun_allPairs_le_sum_min hℙ

private lemma sdp_entry_le_min_bounds {n : ℕ} {μ σ : Fin n → ℝ}
    (hfeas : ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i))
    {Smat : Matrix (Fin n) (Fin n) ℝ} (hS : Smat ∈ covarianceSDPFeasible n μ σ)
    (i j : Fin n) :
    Smat i j ≤ min (μ i) (min (μ j) (μ i * μ j + σ i * σ j)) := by
  rcases hS with ⟨hsym, hdiag, hrlt, hpsd⟩
  let idx : Fin 2 → Fin n := ![i, j]
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Smat.submatrix idx idx
  let μ₂ : Fin 2 → ℝ := ![μ i, μ j]
  let σ₂ : Fin 2 → ℝ := ![σ i, σ j]
  have hsub : borderedMatrix μ₂ S₂ =
      (borderedMatrix μ Smat).submatrix (Sum.map id idx) (Sum.map id idx) := by
    ext a b
    rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b
    · simp
    · fin_cases b <;> simp [μ₂, idx, Matrix.submatrix_apply]
    · fin_cases a <;> simp [μ₂, idx, Matrix.submatrix_apply]
    · simp only [borderedMatrix_apply₂₂, Matrix.submatrix_apply, Sum.map_inr]
      rfl
  have hS₂ : S₂ ∈ covarianceSDPFeasible 2 μ₂ σ₂ := by
    refine ⟨?_, fun a ↦ ?_, fun a b ↦ ?_, hsub ▸ hpsd.submatrix (Sum.map id idx)⟩
    · ext a b; simp [S₂, Matrix.submatrix_apply, hsym.apply (idx a) (idx b)]
    · fin_cases a <;> simp [S₂, μ₂, σ₂, idx, hdiag]
    · fin_cases a <;> fin_cases b <;> simp [S₂, μ₂, idx, hrlt]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![(0 : ℝ), 1; 1, 0]
  have hval : frobInner A₂ S₂ = Smat i j := by
    rw [frobInner_eq_sum]
    simp [A₂, S₂, idx, Fin.sum_univ_two, hsym.apply j i]
    ring
  have hbnd : BddAbove ((fun S ↦ frobInner A₂ S) '' covarianceSDPFeasible 2 μ₂ σ₂) := by
    refine ⟨(1 / 2 : ℝ) * (μ₂ 1 + μ₂ 0), ?_⟩
    rintro _ ⟨S, hS_mem, rfl⟩
    have h01 := hS_mem.2.2.1 0 1
    have h10 := hS_mem.2.2.1 1 0
    simp only [frobInner_eq_sum, A₂, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    linarith
  have hle : Smat i j ≤ covarianceSDPOptVal 2 A₂ μ₂ σ₂ :=
    hval ▸ le_csSup hbnd ⟨S₂, hS₂, rfl⟩
  rw [bivariateCrossMomentSDPOptVal_eq (hfeas i) (hfeas j)] at hle
  simpa [μ₂, σ₂] using hle

theorem frobInner_allPairs_le_sum_min {n : ℕ} {μ σ : Fin n → ℝ}
    (hfeas : ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i))
    {Smat : Matrix (Fin n) (Fin n) ℝ} (hS : Smat ∈ covarianceSDPFeasible n μ σ) :
    frobInner (allPairsHalfMatrix n) Smat ≤
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then min (μ i) (min (μ j) (μ i * μ j + σ i * σ j)) else 0 := by
  rw [frobInner_allPairsHalfMatrix_eq_sum hS.1]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    exact sdp_entry_le_min_bounds hfeas hS i j
  · simp [hij]

theorem nonempty_covarianceSDPFeasible {n : ℕ} {μ σ : Fin n → ℝ}
    (hfeas : ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i)) :
    (covarianceSDPFeasible n μ σ).Nonempty := by
  let Smat : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.vecMulVec μ μ + Matrix.diagonal fun i ↦ σ i ^ 2
  have hsym : Smat.IsSymm := by
    ext i j
    simp only [Smat, Matrix.transpose_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, mul_comm]
  have hμ_box : μ ∈ unitBox n := mem_unitBox_Icc fun i ↦ (hfeas i).2
  refine ⟨Smat, hsym, fun i ↦ by simp [Smat, Matrix.vecMulVec_apply, sq], fun i j ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      simp only [Smat, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply_eq]
      nlinarith [(hfeas i).2]
    · simp only [Smat, Matrix.add_apply, Matrix.vecMulVec_apply,
        Matrix.diagonal_apply_ne _ hij, add_zero]
      have hi := (mem_unitBox_iff.mp hμ_box) i
      have hj := (mem_unitBox_iff.mp hμ_box) j
      nlinarith
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isSymm_borderedMatrix_iff.mpr hsym, fun z ↦ ?_⟩
    set t : ℝ := z (Sum.inl ())
    set v : Fin n → ℝ := fun i ↦ z (Sum.inr i)
    have hquad : star z ⬝ᵥ (borderedMatrix μ Smat *ᵥ z) =
        (t + ∑ i : Fin n, μ i * v i) ^ 2 + ∑ i : Fin n, σ i ^ 2 * v i ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Finset.univ_unique, Finset.sum_singleton, borderedMatrix_apply₁₁,
        borderedMatrix_apply₁₂, borderedMatrix_apply₂₁, borderedMatrix_apply₂₂,
        Smat, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply,
        mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      have hlin1 : (∑ i : Fin n, z (Sum.inl default) * (μ i * v i)) =
          t * ∑ i : Fin n, μ i * v i := by
        rw [Finset.mul_sum]
      have hlin2 : (∑ i : Fin n, v i * (μ i * z (Sum.inl default))) =
          t * ∑ i : Fin n, μ i * v i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsq : (∑ i : Fin n, ∑ j : Fin n, v i * (μ i * μ j * v j)) =
          (∑ i : Fin n, μ i * v i) ^ 2 := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hdiag_sum : (∑ i : Fin n, ∑ j : Fin n,
          v i * ((if i = j then σ i ^ 2 else 0) * v j)) = ∑ i : Fin n, σ i ^ 2 * v i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [Ne.symm hj])]
        simp; ring
      have ht : z (Sum.inl default) * (1 * z (Sum.inl default)) = t ^ 2 := by
        change t * (1 * t) = t ^ 2; ring
      rw [ht, hlin1, hlin2, hsq, hdiag_sum]
      ring
    rw [hquad]
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- General pairwise sum upper bound on the all-pairs SDP relaxation optimal value. -/
theorem covarianceSDPOptVal_allPairs_le_sum_min {n : ℕ} {μ σ : Fin n → ℝ}
    (hfeas : ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i)) :
    covarianceSDPOptVal n (allPairsHalfMatrix n) μ σ ≤
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then min (μ i) (min (μ j) (μ i * μ j + σ i * σ j)) else 0 := by
  refine csSup_le ((nonempty_covarianceSDPFeasible hfeas).image _) ?_
  rintro _ ⟨Smat, hS, rfl⟩
  exact frobInner_allPairs_le_sum_min hfeas hS

end PairwiseUpperBounds

section ComonotoneExtremal

private lemma sqrt_ratio_balance {p : ℝ} (hp0 : 0 < p) (hp1 : 0 < 1 - p) :
    (1 - p) * Real.sqrt (p / (1 - p)) = p * Real.sqrt ((1 - p) / p) := by
  rw [Real.sqrt_div hp0.le (1 - p), Real.sqrt_div hp1.le p]
  have hs1 : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
  have hs2 : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  calc (1 - p) * (Real.sqrt p / Real.sqrt (1 - p))
      = Real.sqrt (1 - p) ^ 2 * (Real.sqrt p / Real.sqrt (1 - p)) := by rw [Real.sq_sqrt hp1.le]
    _ = Real.sqrt p ^ 2 * (Real.sqrt (1 - p) / Real.sqrt p) := by field_simp
    _ = p * (Real.sqrt (1 - p) / Real.sqrt p) := by rw [Real.sq_sqrt hp0.le]

private lemma twoPoint_cross_moment {p : ℝ} (hp0 : 0 < p) (hp1 : 0 < 1 - p)
    (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    (1 - p) * ((μ₁ - σ₁ * Real.sqrt (p / (1 - p))) * (μ₂ - σ₂ * Real.sqrt (p / (1 - p)))) +
      p * ((μ₁ + σ₁ * Real.sqrt ((1 - p) / p)) * (μ₂ + σ₂ * Real.sqrt ((1 - p) / p))) =
      μ₁ * μ₂ + σ₁ * σ₂ := by
  have hsq_prod : (1 - p) * (Real.sqrt (p / (1 - p)) * Real.sqrt (p / (1 - p))) +
      p * (Real.sqrt ((1 - p) / p) * Real.sqrt ((1 - p) / p)) = 1 := by
    rw [← sq, Real.sq_sqrt (div_nonneg hp0.le hp1.le),
      ← sq, Real.sq_sqrt (div_nonneg hp1.le hp0.le),
      mul_div_cancel₀ p hp1.ne', mul_div_cancel₀ (1 - p) hp0.ne']
    ring
  have hcalc : (1 - p) * ((μ₁ - σ₁ * Real.sqrt (p / (1 - p))) *
      (μ₂ - σ₂ * Real.sqrt (p / (1 - p)))) +
      p * ((μ₁ + σ₁ * Real.sqrt ((1 - p) / p)) * (μ₂ + σ₂ * Real.sqrt ((1 - p) / p))) =
      ((1 - p) + p) * (μ₁ * μ₂) +
        (μ₁ * σ₂ + μ₂ * σ₁) *
          (p * Real.sqrt ((1 - p) / p) - (1 - p) * Real.sqrt (p / (1 - p))) +
        σ₁ * σ₂ * ((1 - p) * (Real.sqrt (p / (1 - p)) * Real.sqrt (p / (1 - p))) +
          p * (Real.sqrt ((1 - p) / p) * Real.sqrt ((1 - p) / p))) := by
    ring
  rw [hcalc, sqrt_ratio_balance hp0 hp1, hsq_prod]
  ring

private lemma twoPoint_endpoints_mem_Icc {μ_i σ_i p : ℝ} (hσ_pos : 0 < σ_i)
    (hvar : σ_i ^ 2 ≤ μ_i * (1 - μ_i))
    (hp_lo : marginalsLowerProb μ_i σ_i ≤ p)
    (hp_hi : p ≤ marginalsUpperProb μ_i σ_i) :
    0 < p ∧ p < 1 ∧
      μ_i - σ_i * Real.sqrt (p / (1 - p)) ∈ Set.Icc (0 : ℝ) 1 ∧
      μ_i + σ_i * Real.sqrt ((1 - p) / p) ∈ Set.Icc (0 : ℝ) 1 := by
  have hμ0 : 0 < μ_i := by nlinarith [sq_pos_of_pos hσ_pos]
  have hμ1 : 0 < 1 - μ_i := by nlinarith [sq_pos_of_pos hσ_pos]
  have hd1 : 0 < (1 - μ_i) ^ 2 + σ_i ^ 2 := by positivity
  have hd2 : 0 < μ_i ^ 2 + σ_i ^ 2 := by positivity
  rw [marginalsLowerProb_apply] at hp_lo
  rw [marginalsUpperProb_apply] at hp_hi
  have hp_pos : 0 < p := lt_of_lt_of_le (div_pos (sq_pos_of_pos hσ_pos) hd1) hp_lo
  have hp_lt1 : p < 1 :=
    lt_of_le_of_lt hp_hi ((div_lt_one hd2).mpr (by linarith [sq_pos_of_pos hσ_pos]))
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  refine ⟨hp_pos, hp_lt1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hsq : (σ_i * Real.sqrt (p / (1 - p))) ^ 2 ≤ μ_i ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hp_pos.le hp1_pos.le), ← mul_div_assoc]
      have hp_mul : p * (μ_i ^ 2 + σ_i ^ 2) ≤ μ_i ^ 2 := (le_div_iff₀ hd2).mp hp_hi
      exact (div_le_iff₀ hp1_pos).mpr (by nlinarith)
    nlinarith
  · have hnn : 0 ≤ σ_i * Real.sqrt (p / (1 - p)) := by positivity
    linarith
  · have hnn : 0 ≤ σ_i * Real.sqrt ((1 - p) / p) := by positivity
    positivity
  · have hsq : (σ_i * Real.sqrt ((1 - p) / p)) ^ 2 ≤ (1 - μ_i) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hp1_pos.le hp_pos.le), ← mul_div_assoc]
      have hp_mul : σ_i ^ 2 ≤ p * ((1 - μ_i) ^ 2 + σ_i ^ 2) := (div_le_iff₀ hd1).mp hp_lo
      exact (div_le_iff₀ hp_pos).mpr (by nlinarith)
    nlinarith

private lemma dirac_compl_eq_zero {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) {x : α} (hx : x ∈ s) : (Measure.dirac x) sᶜ = 0 := by
  rw [Measure.dirac_apply' x hs.compl, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]

private lemma integral_twoPoint {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {w1 w2 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (x1 x2 : α) (g : α → ℝ) :
    ∫ x, g x ∂(ENNReal.ofReal w1 • Measure.dirac x1 + ENNReal.ofReal w2 • Measure.dirac x2) =
      w1 * g x1 + w2 * g x2 := by
  rw [integral_add_measure
      (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top)
      (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hw1, ENNReal.toReal_ofReal hw2, smul_eq_mul, smul_eq_mul]

/-- **Proposition 11 (`\label{n-sumofub}`, Eq. `\label{cauchy-general}`)**: Under feasibility and
`MarginalsOverlap n μ σ`, there exists a comonotone extremal probability measure attaining all
pairwise cross-moments `μ i * μ j + σ i * σ j` simultaneously. -/
theorem exists_comonotone_extremal_measure {n : ℕ} {μ σ : Fin n → ℝ}
    (hfeas : ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i))
    (hoverlap : MarginalsOverlap n μ σ) :
    ∃ ℙ ∈ covarianceProblemFeasible n μ σ,
      (∀ i j : Fin n, ∫ ξ, ξ i * ξ j ∂ℙ = μ i * μ j + σ i * σ j) ∧
      ∫ ξ, quadFun (allPairsHalfMatrix n) 0 0 ξ ∂ℙ =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then (μ i * μ j + σ i * σ j) else 0 := by
  have hbox_meas : MeasurableSet (unitBox n) := (isCompact_unitBox n).isClosed.measurableSet
  by_cases hzero : ∀ i : Fin n, σ i = 0
  · have hμ_box : μ ∈ unitBox n := mem_unitBox_Icc fun i ↦ (hfeas i).2
    refine ⟨Measure.dirac μ, ⟨inferInstance, dirac_compl_eq_zero hbox_meas hμ_box,
      fun i ↦ (hfeas i).1, fun i ↦ integral_dirac (fun ξ : Fin n → ℝ ↦ ξ i) μ,
      fun i ↦ by rw [integral_dirac (fun ξ : Fin n → ℝ ↦ ξ i ^ 2) μ, hzero i]; ring⟩,
      fun i j ↦ ?_, ?_⟩
    · rw [integral_dirac (fun ξ : Fin n → ℝ ↦ ξ i * ξ j) μ, hzero i]
      ring
    · rw [integral_dirac (quadFun (allPairsHalfMatrix n) 0 0) μ,
        quadFun_allPairsHalfMatrix_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · rw [hzero i]; ring
      · rfl
  · push Not at hzero
    obtain ⟨i₀, hi₀_ne⟩ := hzero
    have hi₀_pos : 0 < σ i₀ := lt_of_le_of_ne (hfeas i₀).1 (Ne.symm hi₀_ne)
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < σ i
    have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_pos⟩⟩
    let p : ℝ := S.sup' hS (fun i ↦ marginalsLowerProb (μ i) (σ i))
    have hi₀_le : marginalsLowerProb (μ i₀) (σ i₀) ≤ p :=
      Finset.le_sup' (fun i ↦ marginalsLowerProb (μ i) (σ i))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_pos⟩)
    have hp_le_hi : ∀ j : Fin n, p ≤ marginalsUpperProb (μ j) (σ j) := fun j ↦
      (Finset.sup'_le_iff hS _).mpr fun i _ ↦ hoverlap i j
    have hp_pos : 0 < p := by
      have hd : 0 < (1 - μ i₀) ^ 2 + σ i₀ ^ 2 := by positivity
      have hl_pos : 0 < marginalsLowerProb (μ i₀) (σ i₀) := by
        rw [marginalsLowerProb_apply]
        exact div_pos (sq_pos_of_pos hi₀_pos) hd
      exact lt_of_lt_of_le hl_pos hi₀_le
    have hp_lt1 : p < 1 := by
      have hd : 0 < μ i₀ ^ 2 + σ i₀ ^ 2 := by positivity
      have hu_lt1 : marginalsUpperProb (μ i₀) (σ i₀) < 1 := by
        rw [marginalsUpperProb_apply, div_lt_one hd]
        linarith [sq_pos_of_pos hi₀_pos]
      exact lt_of_le_of_lt (hp_le_hi i₀) hu_lt1
    have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
    let a : Fin n → ℝ := fun i ↦ μ i - σ i * Real.sqrt (p / (1 - p))
    let b : Fin n → ℝ := fun i ↦ μ i + σ i * Real.sqrt ((1 - p) / p)
    have hab_mem : ∀ i : Fin n, a i ∈ Set.Icc (0 : ℝ) 1 ∧ b i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      rcases eq_or_lt_of_le (hfeas i).1 with hσ0 | hσ_pos
      · have hμi := (mem_unitBox_iff.mp (mem_unitBox_Icc fun k ↦ (hfeas k).2)) i
        simp only [a, b, ← hσ0, zero_mul, sub_zero, add_zero]
        exact ⟨hμi, hμi⟩
      · have hp_lo : marginalsLowerProb (μ i) (σ i) ≤ p :=
          Finset.le_sup' (fun k ↦ marginalsLowerProb (μ k) (σ k))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hσ_pos⟩)
        have h := twoPoint_endpoints_mem_Icc hσ_pos (hfeas i).2 hp_lo (hp_le_hi i)
        exact ⟨h.2.2.1, h.2.2.2⟩
    have ha_box : a ∈ unitBox n := mem_unitBox_iff.mpr fun i ↦ (hab_mem i).1
    have hb_box : b ∈ unitBox n := mem_unitBox_iff.mpr fun i ↦ (hab_mem i).2
    let ℙ : Measure (Fin n → ℝ) :=
      ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b
    have hprob : IsProbabilityMeasure ℙ := ⟨by
      simp only [ℙ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add hp1_pos.le hp_pos.le, sub_add_cancel, ENNReal.ofReal_one]⟩
    have hnull : ℙ (unitBox n)ᶜ = 0 := by
      simp only [ℙ, add_apply, smul_apply, smul_eq_mul,
        dirac_compl_eq_zero hbox_meas ha_box, dirac_compl_eq_zero hbox_meas hb_box,
        mul_zero, add_zero]
    have hcross : ∀ i j : Fin n, ∫ ξ, ξ i * ξ j ∂ℙ = μ i * μ j + σ i * σ j := by
      intro i j
      rw [integral_twoPoint hp1_pos.le hp_pos.le]
      exact twoPoint_cross_moment hp_pos hp1_pos (μ i) (σ i) (μ j) (σ j)
    refine ⟨ℙ, ⟨hprob, hnull, fun i ↦ (hfeas i).1, fun i ↦ ?_, fun i ↦ ?_⟩, hcross, ?_⟩
    · rw [integral_twoPoint hp1_pos.le hp_pos.le]
      have hbal := sqrt_ratio_balance hp_pos hp1_pos
      have heq : (1 - p) * a i + p * b i =
          ((1 - p) + p) * μ i + σ i * (p * Real.sqrt ((1 - p) / p) -
            (1 - p) * Real.sqrt (p / (1 - p))) := by
        dsimp [a, b]; ring
      rw [heq, hbal]; ring
    · have hsq := hcross i i
      simpa [sq] using hsq
    · rw [integral_twoPoint hp1_pos.le hp_pos.le, quadFun_allPairsHalfMatrix_eq_sum,
        quadFun_allPairsHalfMatrix_eq_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · exact twoPoint_cross_moment hp_pos hp1_pos (μ i) (σ i) (μ j) (σ j)
      · simp

theorem min_bounds_eq_mul_add_of_overlap {μ₀ σ₀ μ₁ σ₁ : ℝ}
    (h0 : 0 ≤ σ₀ ∧ σ₀ ^ 2 ≤ μ₀ * (1 - μ₀))
    (h1 : 0 ≤ σ₁ ∧ σ₁ ^ 2 ≤ μ₁ * (1 - μ₁))
    (h01 : marginalsLowerProb μ₀ σ₀ ≤ marginalsUpperProb μ₁ σ₁)
    (h10 : marginalsLowerProb μ₁ σ₁ ≤ marginalsUpperProb μ₀ σ₀) :
    min μ₀ (min μ₁ (μ₀ * μ₁ + σ₀ * σ₁)) = μ₀ * μ₁ + σ₀ * σ₁ := by
  have hμ₀_nn : 0 ≤ μ₀ := by nlinarith [sq_nonneg σ₀, h0.2]
  have hμ₀_le1 : μ₀ ≤ 1 := by nlinarith [sq_nonneg σ₀, h0.2]
  have hμ₁_nn : 0 ≤ μ₁ := by nlinarith [sq_nonneg σ₁, h1.2]
  have hμ₁_le1 : μ₁ ≤ 1 := by nlinarith [sq_nonneg σ₁, h1.2]
  by_cases hzero : σ₀ = 0 ∨ σ₁ = 0
  · have hσ : σ₀ * σ₁ = 0 := by rcases hzero with rfl | rfl <;> simp
    rw [hσ, add_zero, min_eq_right (mul_le_of_le_one_left hμ₁_nn hμ₀_le1),
      min_eq_right (mul_le_of_le_one_right hμ₀_nn hμ₁_le1)]
  · push Not at hzero
    have hσ₀_pos : 0 < σ₀ := lt_of_le_of_ne h0.1 (Ne.symm hzero.1)
    have hσ₁_pos : 0 < σ₁ := lt_of_le_of_ne h1.1 (Ne.symm hzero.2)
    have hμ₀_pos : 0 < μ₀ := by nlinarith [sq_pos_of_pos hσ₀_pos, h0.2]
    have hμ₀_lt1 : 0 < 1 - μ₀ := by nlinarith [sq_pos_of_pos hσ₀_pos, h0.2]
    have hμ₁_pos : 0 < μ₁ := by nlinarith [sq_pos_of_pos hσ₁_pos, h1.2]
    have hμ₁_lt1 : 0 < 1 - μ₁ := by nlinarith [sq_pos_of_pos hσ₁_pos, h1.2]
    rw [marginalsLowerProb_apply] at h01 h10
    rw [marginalsUpperProb_apply] at h01 h10
    have hle₀ : μ₀ * μ₁ + σ₀ * σ₁ ≤ μ₀ := by
      have hmul := (div_le_div_iff₀ (by positivity) (by positivity)).mp h10
      nlinarith [mul_nonneg hμ₀_pos.le hμ₁_lt1.le, mul_nonneg hσ₀_pos.le hσ₁_pos.le]
    have hle₁ : μ₀ * μ₁ + σ₀ * σ₁ ≤ μ₁ := by
      have hmul := (div_le_div_iff₀ (by positivity) (by positivity)).mp h01
      nlinarith [mul_nonneg hμ₁_pos.le hμ₀_lt1.le, mul_nonneg hσ₁_pos.le hσ₀_pos.le]
    rw [min_eq_right hle₁, min_eq_right hle₀]

private lemma sum_min_eq_sum_mul_add_of_overlap {n : ℕ} {μ σ : Fin n → ℝ}
    (hfeas : ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i))
    (hoverlap : MarginalsOverlap n μ σ) :
    (∑ i : Fin n, ∑ j : Fin n,
        if i < j then min (μ i) (min (μ j) (μ i * μ j + σ i * σ j)) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then (μ i * μ j + σ i * σ j) else 0 := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · exact min_bounds_eq_mul_add_of_overlap (hfeas i) (hfeas j) (hoverlap i j) (hoverlap j i)
  · rfl

/-- **Proposition 11 (`\label{n-sumofub}`, Eq. `\label{cauchy-general}`)**: Under feasibility and
`MarginalsOverlap n μ σ`, the optimal value of the all-pairs cross-moment problem equals
`∑_{i < j} (μ i * μ j + σ i * σ j)`. -/
theorem allPairsCrossMomentOptVal_eq {n : ℕ} {μ σ : Fin n → ℝ}
    (hfeas : ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i))
    (hoverlap : MarginalsOverlap n μ σ) :
    covarianceProblemOptVal n (allPairsHalfMatrix n) μ σ =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then (μ i * μ j + σ i * σ j) else 0 := by
  refine le_antisymm ?_ ?_
  · exact (covarianceProblemOptVal_allPairs_le_sum_min hfeas).trans_eq
      (sum_min_eq_sum_mul_add_of_overlap hfeas hoverlap)
  · obtain ⟨ℙstar, hℙstar, _, hval⟩ := exists_comonotone_extremal_measure hfeas hoverlap
    rw [← hval]
    have hbnd : BddAbove ((fun ℙ ↦ ∫ ξ, quadFun (allPairsHalfMatrix n) 0 0 ξ ∂ℙ) ''
        covarianceProblemFeasible n μ σ) :=
      ⟨_, Set.forall_mem_image.mpr fun ℙ hℙ ↦ expected_quadFun_allPairs_le_sum_min hℙ⟩
    exact le_csSup hbnd ⟨ℙstar, hℙstar, rfl⟩

/-- Exactness of the SDP relaxation for `allPairsHalfMatrix n` in every dimension `n` under
`MarginalsOverlap n μ σ`. -/
theorem allPairsCrossMomentSDPOptVal_eq {n : ℕ} {μ σ : Fin n → ℝ}
    (hfeas : ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i))
    (hoverlap : MarginalsOverlap n μ σ) :
    covarianceSDPOptVal n (allPairsHalfMatrix n) μ σ =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then (μ i * μ j + σ i * σ j) else 0 := by
  refine le_antisymm ?_ ?_
  · exact (covarianceSDPOptVal_allPairs_le_sum_min hfeas).trans_eq
      (sum_min_eq_sum_mul_add_of_overlap hfeas hoverlap)
  · rw [← allPairsCrossMomentOptVal_eq hfeas hoverlap]
    exact covarianceProblemOptVal_le_sdpOptVal (allPairsHalfMatrix n)
      (nonempty_covarianceProblemFeasible_iff_sq.mpr hfeas)

theorem allPairsCrossMomentOptVal_eq_sdpOptVal_of_le_three {n : ℕ} (hn : n ≤ 3)
    {μ σ : Fin n → ℝ} (hfeas : ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i)) :
    covarianceProblemOptVal n (allPairsHalfMatrix n) μ σ =
      covarianceSDPOptVal n (allPairsHalfMatrix n) μ σ :=
  covarianceProblemOptVal_eq_sdpOptVal_of_le_three hn (allPairsHalfMatrix n) hfeas
    (isSubmodularMatrix_neg_allPairsHalfMatrix n)

end ComonotoneExtremal

section ConstMarginalsCorollary

theorem sum_fin_lt_const (n : ℕ) (c : ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then c else 0) = (↑(n.choose 2) : ℝ) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (∑ j : Fin (n + 1), if Fin.last n < j then c else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [not_lt_of_ge (Fin.le_last j)]
    have hcast : (∑ i : Fin n, ∑ j : Fin (n + 1), if i.castSucc < j then c else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i < j then c else 0) + (↑n : ℝ) * c := by
      have hrow : ∀ i : Fin n,
          (∑ j : Fin (n + 1), if i.castSucc < j then c else 0) =
            (∑ j : Fin n, if i < j then c else 0) + c := fun i ↦ by
        rw [Fin.sum_univ_castSucc]
        simp [Fin.castSucc_lt_last]
      simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hlast, add_zero, hcast, ih, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
    ring

/-- Sum form of the constant-marginal corollary for `allPairsHalfMatrix n`. -/
theorem allPairsCrossMomentOptVal_eq_of_const_sum {n : ℕ} {μ₀ σ₀ : ℝ}
    (hfeas : 0 ≤ σ₀ ∧ σ₀ ^ 2 ≤ μ₀ * (1 - μ₀))
    {μ σ : Fin n → ℝ} (hconst : ∀ i : Fin n, μ i = μ₀ ∧ σ i = σ₀) :
    covarianceProblemOptVal n (allPairsHalfMatrix n) μ σ =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then (μ₀ ^ 2 + σ₀ ^ 2) else 0 := by
  have hfeas_vec : ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i) := fun i ↦ by
    simpa [(hconst i).1, (hconst i).2] using hfeas
  rw [allPairsCrossMomentOptVal_eq hfeas_vec (marginalsOverlap_of_const hfeas hconst)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [(hconst i).1, (hconst i).2, (hconst j).1, (hconst j).2]; ring
  · rfl

/-- Constant-marginal corollary: when all marginals share `(μ₀, σ₀)` with
`0 ≤ σ₀` and `σ₀² ≤ μ₀ (1 - μ₀)`, the all-pairs optimal value is `C(n, 2) * (μ₀² + σ₀²)`. -/
theorem allPairsCrossMomentOptVal_eq_of_const {n : ℕ} {μ₀ σ₀ : ℝ}
    (hfeas : 0 ≤ σ₀ ∧ σ₀ ^ 2 ≤ μ₀ * (1 - μ₀))
    {μ σ : Fin n → ℝ} (hconst : ∀ i : Fin n, μ i = μ₀ ∧ σ i = σ₀) :
    covarianceProblemOptVal n (allPairsHalfMatrix n) μ σ =
      (↑(n.choose 2) : ℝ) * (μ₀ ^ 2 + σ₀ ^ 2) := by
  rw [allPairsCrossMomentOptVal_eq_of_const_sum hfeas hconst, sum_fin_lt_const]

/-- Constant-marginal corollary for the SDP relaxation: when all marginals share `(μ₀, σ₀)` with
`0 ≤ σ₀` and `σ₀² ≤ μ₀ (1 - μ₀)`, the all-pairs SDP optimal value is `C(n, 2) * (μ₀² + σ₀²)`. -/
theorem allPairsCrossMomentSDPOptVal_eq_of_const {n : ℕ} {μ₀ σ₀ : ℝ}
    (hfeas : 0 ≤ σ₀ ∧ σ₀ ^ 2 ≤ μ₀ * (1 - μ₀))
    {μ σ : Fin n → ℝ} (hconst : ∀ i : Fin n, μ i = μ₀ ∧ σ i = σ₀) :
    covarianceSDPOptVal n (allPairsHalfMatrix n) μ σ =
      (↑(n.choose 2) : ℝ) * (μ₀ ^ 2 + σ₀ ^ 2) := by
  have hfeas_vec : ∀ i : Fin n, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i) := fun i ↦ by
    simpa [(hconst i).1, (hconst i).2] using hfeas
  rw [allPairsCrossMomentSDPOptVal_eq hfeas_vec (marginalsOverlap_of_const hfeas hconst),
    ← sum_fin_lt_const]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [(hconst i).1, (hconst i).2, (hconst j).1, (hconst j).2]; ring
  · rfl

end ConstMarginalsCorollary

end Papers.arxiv_2504_03996
