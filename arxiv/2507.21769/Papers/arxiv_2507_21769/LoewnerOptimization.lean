/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Amorino, Arnaud Gloter,
   "Factorization by extremal privacy mechanisms: new insights into efficiency",
   arXiv:2507.21769 (v2), https://arxiv.org/abs/2507.21769v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21769.ContinuousFisher
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Convex.ChoquetOrder
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Multidimensional Loewner Convex Optimization over Extremal Mechanisms

Formalization of Proposition 2 (`\label{prop : maximisation pb convex multidim}`,
`FactorizationFisher.tex:1263–1285`, proof at `L2541–2668`) from Amorino and Gloter
(`arXiv:2507.21769v2`):

1. **Admissible measures and Loewner predicates**: `IsAdmissibleHyperrectMeasure` for Radon
   sub-probability measures on `hyperrectSet 𝒳 α` satisfying `extremalContNormalized 𝒳 α μ`,
   `IsLoewnerConvexOn` for matrix-valued maps on convex subsets ordered by the positive
   semidefinite cone `{ M : Matrix ι ι ℝ | M.PosSemidef }`, `IsLoewnerIncreasing` for functionals
   monotone on `{ M | M.PosSemidef }`, and entrywise `matrixIntegral`.
2. **Multidimensional Loewner Proposition 2**:
   - `exists_maximizer_loewner_convex_extremal`: existence of an admissible extremal measure
     `μ_opt` attaining the supremum of `ℓ (matrixIntegral μ j)` over
     `IsAdmissibleExtremalMeasure 𝒳 α`.
   - `loewner_convex_extremal_sup_eq`: equality of the suprema over
     `IsAdmissibleExtremalMeasure 𝒳 α` and `IsAdmissibleHyperrectMeasure 𝒳 α`.
3. **Scalar Part 2 and non-vacuity witness**: `scalar_convex_extremal_sup_eq` and the
   unconditional witness `exists_loewner_optimization_witness` on `unitDomainIoo` with `ι = Fin 2`.

All declarations in this module are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators Topology Matrix

namespace Papers.arxiv_2507_21769

/-! ### 1. Admissible Measures, Loewner Order Predicates, and Matrix Integrals -/

section LoewnerDefinitions

/-- Admissible sub-probability measures concentrated on `hyperrectSet 𝒳 α` satisfying the
normalization condition `extremalContNormalized 𝒳 α μ`. -/
@[expose] def IsAdmissibleHyperrectMeasure {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) : Prop :=
  μ Set.univ ≤ 1 ∧ (∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) ∧ extremalContNormalized 𝒳 α μ

/-- Definitional unfolding of `IsAdmissibleHyperrectMeasure`. -/
lemma isAdmissibleHyperrectMeasure_def {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) :
    IsAdmissibleHyperrectMeasure 𝒳 α μ =
      (μ Set.univ ≤ 1 ∧ (∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) ∧
        extremalContNormalized 𝒳 α μ) := rfl

/-- Characterization of `IsAdmissibleHyperrectMeasure`. -/
lemma isAdmissibleHyperrectMeasure_iff {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} :
    IsAdmissibleHyperrectMeasure 𝒳 α μ ↔
      μ Set.univ ≤ 1 ∧ (∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) ∧
        extremalContNormalized 𝒳 α μ := Iff.rfl

/-- Every admissible measure concentrated on `extremalSet 𝒳 α` is also an admissible measure
concentrated on `hyperrectSet 𝒳 α`. -/
lemma IsAdmissibleExtremalMeasure.isAdmissibleHyperrectMeasure {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} (hμ : IsAdmissibleExtremalMeasure 𝒳 α μ) :
    IsAdmissibleHyperrectMeasure 𝒳 α μ :=
  ⟨hμ.1, hμ.2.1.mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr, hμ.2.2⟩

/-- A matrix-valued map `j : E → Matrix ι ι ℝ` is Loewner-convex on `K : Set E` when `K` is
convex and `(a • j x + b • j y - j (a • x + b • y)).PosSemidef` for all `x, y ∈ K` and
`0 ≤ a, b` with `a + b = 1`. -/
@[expose] def IsLoewnerConvexOn {E ι : Type*} [AddCommMonoid E] [SMul ℝ E]
    (K : Set E) (j : E → Matrix ι ι ℝ) : Prop :=
  Convex ℝ K ∧
    ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a • j x + b • j y - j (a • x + b • y)).PosSemidef

/-- Definitional unfolding of `IsLoewnerConvexOn`. -/
lemma isLoewnerConvexOn_def {E ι : Type*} [AddCommMonoid E] [SMul ℝ E]
    (K : Set E) (j : E → Matrix ι ι ℝ) :
    IsLoewnerConvexOn K j =
      (Convex ℝ K ∧
        ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          (a • j x + b • j y - j (a • x + b • y)).PosSemidef) := rfl

/-- Characterization of `IsLoewnerConvexOn`. -/
lemma isLoewnerConvexOn_iff {E ι : Type*} [AddCommMonoid E] [SMul ℝ E]
    {K : Set E} {j : E → Matrix ι ι ℝ} :
    IsLoewnerConvexOn K j ↔
      Convex ℝ K ∧
        ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          (a • j x + b • j y - j (a • x + b • y)).PosSemidef := Iff.rfl

private lemma dotProduct_mulVec_linear_comb {ι : Type*} [Fintype ι]
    (A B C : Matrix ι ι ℝ) (a b : ℝ) (u : ι → ℝ) :
    star u ⬝ᵥ ((a • A + b • B - C) *ᵥ u) =
      a * (star u ⬝ᵥ (A *ᵥ u)) + b * (star u ⬝ᵥ (B *ᵥ u)) - star u ⬝ᵥ (C *ᵥ u) := by
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- Every directional quadratic form `r ↦ star u ⬝ᵥ (j r *ᵥ u)` of a Loewner-convex matrix map
is convex on `K`. -/
theorem IsLoewnerConvexOn.convexOn_dotProduct_mulVec {E ι : Type*} [AddCommMonoid E] [SMul ℝ E]
    [Fintype ι] {K : Set E} {j : E → Matrix ι ι ℝ} (hj : IsLoewnerConvexOn K j) (u : ι → ℝ) :
    ConvexOn ℝ K (fun r ↦ star u ⬝ᵥ (j r *ᵥ u)) := by
  refine ⟨hj.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hnn := (hj.2 hx hy ha hb hab).dotProduct_mulVec_nonneg u
  rw [dotProduct_mulVec_linear_comb] at hnn
  simp only [smul_eq_mul]
  linarith

/-- Characterization of `IsLoewnerConvexOn` via quadratic forms when `j` takes symmetric values
on `K`. -/
theorem isLoewnerConvexOn_iff_convexOn_dotProduct_mulVec {E ι : Type*} [AddCommMonoid E]
    [SMul ℝ E] [Fintype ι] {K : Set E} {j : E → Matrix ι ι ℝ}
    (hj_herm : ∀ r ∈ K, (j r).IsHermitian) :
    IsLoewnerConvexOn K j ↔
      Convex ℝ K ∧ ∀ u : ι → ℝ, ConvexOn ℝ K (fun r ↦ star u ⬝ᵥ (j r *ᵥ u)) := by
  refine ⟨fun h ↦ ⟨h.1, h.convexOn_dotProduct_mulVec⟩, fun ⟨hK, hu⟩ ↦ ⟨hK, ?_⟩⟩
  intro x hx y hy a b ha hb hab
  have hmem : a • x + b • y ∈ K := hK hx hy ha hb hab
  have hherm : (a • j x + b • j y - j (a • x + b • y)).IsHermitian := by
    ext i k
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, star_trivial]
    have hxik := (hj_herm x hx).apply i k
    have hyik := (hj_herm y hy).apply i k
    have hzik := (hj_herm _ hmem).apply i k
    simp only [star_trivial] at hxik hyik hzik
    rw [hxik, hyik, hzik]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun u ↦ ?_
  rw [dotProduct_mulVec_linear_comb]
  have hconv := (hu u).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hconv
  linarith

/-- A functional `ℓ : Matrix ι ι ℝ → ℝ` is Loewner-increasing on the positive semidefinite cone
`{ M | M.PosSemidef }` if `ℓ A ≤ ℓ B` whenever `A.PosSemidef`, `B.PosSemidef`, and
`(B - A).PosSemidef`. -/
@[expose] def IsLoewnerIncreasing {ι : Type*} (ℓ : Matrix ι ι ℝ → ℝ) : Prop :=
  ∀ ⦃A B : Matrix ι ι ℝ⦄, A.PosSemidef → B.PosSemidef → (B - A).PosSemidef → ℓ A ≤ ℓ B

/-- Definitional unfolding of `IsLoewnerIncreasing`. -/
lemma isLoewnerIncreasing_def {ι : Type*} (ℓ : Matrix ι ι ℝ → ℝ) :
    IsLoewnerIncreasing ℓ =
      (∀ ⦃A B : Matrix ι ι ℝ⦄,
        A.PosSemidef → B.PosSemidef → (B - A).PosSemidef → ℓ A ≤ ℓ B) := rfl

/-- Characterization of `IsLoewnerIncreasing`. -/
lemma isLoewnerIncreasing_iff {ι : Type*} {ℓ : Matrix ι ι ℝ → ℝ} :
    IsLoewnerIncreasing ℓ ↔
      ∀ ⦃A B : Matrix ι ι ℝ⦄,
        A.PosSemidef → B.PosSemidef → (B - A).PosSemidef → ℓ A ≤ ℓ B := Iff.rfl

/-- Matrix trace is Loewner-increasing on `{ M | M.PosSemidef }`. -/
theorem isLoewnerIncreasing_trace {ι : Type*} [Fintype ι] :
    IsLoewnerIncreasing (Matrix.trace : Matrix ι ι ℝ → ℝ) := by
  intro A B _ _ hBA
  have htr : 0 ≤ (B - A).trace := hBA.trace_nonneg
  rw [Matrix.trace_sub] at htr
  linarith

/-- Entrywise Bochner integral `\int_S j(r)\,\mu(dr)` of a matrix-valued map
`j : E → Matrix ι ι ℝ` against a measure `μ` on a subset `S : Set E`. -/
@[expose] noncomputable def matrixIntegral {E ι : Type*} {S : Set E} [MeasurableSpace S]
    (μ : Measure S) (j : E → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦ ∫ r : S, j r.1 a b ∂μ

/-- Definitional unfolding of `matrixIntegral`. -/
lemma matrixIntegral_def {E ι : Type*} {S : Set E} [MeasurableSpace S]
    (μ : Measure S) (j : E → Matrix ι ι ℝ) :
    matrixIntegral μ j = Matrix.of fun a b ↦ ∫ r : S, j r.1 a b ∂μ := rfl

/-- Entrywise evaluation of `matrixIntegral`. -/
@[simp]
lemma matrixIntegral_apply {E ι : Type*} {S : Set E} [MeasurableSpace S]
    (μ : Measure S) (j : E → Matrix ι ι ℝ) (a b : ι) :
    matrixIntegral μ j a b = ∫ r : S, j r.1 a b ∂μ := rfl

/-- Linearity of quadratic forms under entrywise matrix integration. -/
theorem dotProduct_mulVec_matrixIntegral {E ι : Type*} {S : Set E} [MeasurableSpace S]
    [Fintype ι] {μ : Measure S} {j : E → Matrix ι ι ℝ}
    (hint : ∀ a b : ι, Integrable (fun r : S ↦ j r.1 a b) μ) (u : ι → ℝ) :
    star u ⬝ᵥ (matrixIntegral μ j *ᵥ u) = ∫ r : S, star u ⬝ᵥ (j r.1 *ᵥ u) ∂μ := by
  have hinner_int : ∀ a : ι, Integrable (fun r : S ↦ ∑ b : ι, j r.1 a b * u b) μ :=
    fun a ↦ integrable_finsetSum _ fun b _ ↦ (hint a b).mul_const (u b)
  have hterm_int : ∀ a : ι, Integrable (fun r : S ↦ star u a * ∑ b : ι, j r.1 a b * u b) μ :=
    fun a ↦ (hinner_int a).const_mul (star u a)
  simp only [dotProduct, Matrix.mulVec, matrixIntegral_apply]
  trans ∑ a : ι, ∫ r : S, star u a * (∑ b : ι, j r.1 a b * u b) ∂μ
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum _ fun b _ ↦ (hint a b).mul_const (u b)]
    exact Finset.sum_congr rfl fun b _ ↦ (integral_mul_const _ _).symm
  · exact (integral_finsetSum _ fun a _ ↦ hterm_int a).symm

/-- Entrywise integration preserves positive semidefiniteness. -/
theorem posSemidef_matrixIntegral {E ι : Type*} {S : Set E} [MeasurableSpace S]
    [Finite ι] {μ : Measure S} {j : E → Matrix ι ι ℝ}
    (hint : ∀ a b : ι, Integrable (fun r : S ↦ j r.1 a b) μ)
    (hpsd : ∀ᵐ r ∂μ, (j r.1).PosSemidef) :
    (matrixIntegral μ j).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · ext a b
    rw [Matrix.conjTranspose_apply, star_trivial, matrixIntegral_apply, matrixIntegral_apply]
    exact integral_congr_ae (hpsd.mono fun r hr ↦ by simpa using hr.isHermitian.apply a b)
  · rw [dotProduct_mulVec_matrixIntegral hint u]
    exact integral_nonneg_of_ae (hpsd.mono fun r hr ↦ hr.dotProduct_mulVec_nonneg u)

/-- Entrywise integration of a continuous matrix-valued map on a compact subset `K` is
continuous in the weak topology on `FiniteMeasure K`. -/
theorem continuous_matrixIntegral {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {K : Set E} (hK_comp : IsCompact K)
    {j : E → Matrix ι ι ℝ} (hj_cont : ContinuousOn j K) :
    Continuous (fun μ : FiniteMeasure K ↦ matrixIntegral (μ : Measure K) j) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  refine continuous_matrix fun a b ↦ ?_
  let f : C(K, ℝ) := ⟨fun r : K ↦ j r.1 a b,
    ((continuous_apply_apply a b).comp (continuousOn_iff_continuous_domRestrict.mp hj_cont))⟩
  simpa [f, matrixIntegral_apply] using FiniteMeasure.continuous_integral_continuousMap f

end LoewnerDefinitions

/-! ### 2. Choquet Dilation Helpers and Matrix Integral Bounds -/

section ChoquetAndMeasureHelpers

private lemma aestronglyMeasurable_entry_of_continuousOn_hyperrect {d : ℕ} {ι : Type*}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → Matrix ι ι ℝ}
    (hj_cont : ContinuousOn j (hyperrectSet 𝒳 α))
    {μ : Measure (closedBallSet 𝒳 α)} (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) (a b : ι) :
    AEStronglyMeasurable (fun r : closedBallSet 𝒳 α ↦ j r.1 a b) μ := by
  have hj_ab : ContinuousOn (fun r ↦ j r a b) (hyperrectSet 𝒳 α) :=
    (continuous_apply_apply a b).comp_continuousOn hj_cont
  let S : Set (closedBallSet 𝒳 α) := { r : closedBallSet 𝒳 α | r.1 ∈ hyperrectSet 𝒳 α }
  have hcomp : ContinuousOn (fun r : closedBallSet 𝒳 α ↦ j r.1 a b) S :=
    hj_ab.comp (continuous_subtype_val.continuousOn (s := S)) fun _ hr ↦ hr
  have haesm := hcomp.aestronglyMeasurable
    ((isClosed_hyperrectSet 𝒳 α).preimage continuous_subtype_val).measurableSet (μ := μ)
  rwa [Measure.restrict_eq_self_of_ae_mem hsupp] at haesm

private lemma integrable_entry_finiteMeasure_hyperrect {d : ℕ} {ι : Type*}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → Matrix ι ι ℝ}
    (hj_cont : ContinuousOn j (hyperrectSet 𝒳 α))
    (μ : FiniteMeasure (hyperrectSet 𝒳 α)) (a b : ι) :
    Integrable (fun r : hyperrectSet 𝒳 α ↦ j r.1 a b) (μ : Measure (hyperrectSet 𝒳 α)) := by
  have : CompactSpace (hyperrectSet 𝒳 α) := compactSpace_hyperrectSet 𝒳 α
  have hcont : Continuous fun r : hyperrectSet 𝒳 α ↦ j r.1 a b :=
    (continuous_apply_apply a b).comp (continuousOn_iff_continuous_domRestrict.mp hj_cont)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma posSemidef_matrixIntegral_finiteMeasure {d : ℕ} {ι : Type*} [Finite ι]
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → Matrix ι ι ℝ}
    (hj_psd : ∀ r ∈ hyperrectSet 𝒳 α, (j r).PosSemidef)
    (hj_cont : ContinuousOn j (hyperrectSet 𝒳 α))
    (μ : FiniteMeasure (hyperrectSet 𝒳 α)) :
    (matrixIntegral (μ : Measure (hyperrectSet 𝒳 α)) j).PosSemidef :=
  posSemidef_matrixIntegral (integrable_entry_finiteMeasure_hyperrect hj_cont μ)
    (.of_forall fun r ↦ hj_psd r.1 r.2)

private lemma posSemidef_matrixIntegral_sub_of_choquetLe {d : ℕ} {ι : Type*} [Finite ι]
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → Matrix ι ι ℝ}
    (hj_psd : ∀ r ∈ hyperrectSet 𝒳 α, (j r).PosSemidef)
    (hj_cont : ContinuousOn j (hyperrectSet 𝒳 α))
    (hj_conv : IsLoewnerConvexOn (hyperrectSet 𝒳 α) j)
    {μ₁ μ₂ : FiniteMeasure (hyperrectSet 𝒳 α)}
    (hchoq : Convex.choquetLe (hyperrectSet 𝒳 α) μ₁ μ₂) :
    (matrixIntegral (μ₂ : Measure (hyperrectSet 𝒳 α)) j -
      matrixIntegral (μ₁ : Measure (hyperrectSet 𝒳 α)) j).PosSemidef := by
  have := Fintype.ofFinite ι
  let K := hyperrectSet 𝒳 α
  have hM₁ : (matrixIntegral (μ₁ : Measure K) j).PosSemidef :=
    posSemidef_matrixIntegral_finiteMeasure hj_psd hj_cont μ₁
  have hM₂ : (matrixIntegral (μ₂ : Measure K) j).PosSemidef :=
    posSemidef_matrixIntegral_finiteMeasure hj_psd hj_cont μ₂
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hM₂.isHermitian.sub hM₁.isHermitian)
    fun u ↦ ?_
  let f_u : C(K, ℝ) :=
    ⟨fun r : K ↦ star u ⬝ᵥ (j r.1 *ᵥ u),
      continuous_const.dotProduct
        ((continuousOn_iff_continuous_domRestrict.mp hj_cont).matrix_mulVec continuous_const)⟩
  have hf_conv : Convex.ConvexOnSubtype K f_u :=
    Convex.ConvexOnSubtype.of_convexOn (hj_conv.convexOn_dotProduct_mulVec u)
  have hle := Convex.choquetLe_integral_le_of_convex hchoq hf_conv
  have h1 :=
    dotProduct_mulVec_matrixIntegral (integrable_entry_finiteMeasure_hyperrect hj_cont μ₁) u
  have h2 :=
    dotProduct_mulVec_matrixIntegral (integrable_entry_finiteMeasure_hyperrect hj_cont μ₂) u
  dsimp only [f_u, ContinuousMap.coe_mk] at hle
  rw [Matrix.sub_mulVec, dotProduct_sub]
  linarith

private lemma weakDual_indicatorConstLp_eq_setIntegral'' {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_top : domainMeasure 𝒳 S ≠ ∞) :
    r (indicatorConstLp 1 hS hS_top (1 : ℝ)) =
      ∫ x in S, ofLpWeakDual 𝒳 r x ∂(domainMeasure 𝒳) := by
  rw [weakDual_apply_eq_integral, ← integral_indicator hS]
  exact integral_congr_ae ((indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := domainMeasure 𝒳)
    (hs := hS) (hμs := hS_top) (c := (1 : ℝ))).mono fun x hx ↦ by
    dsimp only; rw [hx]; by_cases hxS : x ∈ S <;> simp [Set.indicator, hxS])

private lemma integral_weakDual_eval_eq_of_normalized' {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} (hμ_le : μ Set.univ ≤ 1)
    (hnorm : extremalContNormalized 𝒳 α μ) (φ : Lp ℝ 1 (domainMeasure 𝒳)) :
    ∫ r : closedBallSet 𝒳 α, r.1 φ ∂μ = ∫ x, φ x ∂(domainMeasure 𝒳) := by
  have : IsFiniteMeasure μ := ⟨hμ_le.trans_lt (by norm_num)⟩
  have hgi :=
    gelfandIntegral_apply (isWeakStarScalarlyIntegrable_of_closedBallSet μ measurable_id) φ
  dsimp only [id] at hgi; rw [← hgi, weakDual_apply_eq_integral]
  exact integral_congr_ae ((evalOp_gelfandIntegral_ae_eq h𝒳 μ hμ_le).mp
    (((extremalContNormalized_iff 𝒳 α).mp hnorm).mono fun _ hx3 ⟨hx1, hx2⟩ ↦ by
      dsimp only; rw [hx1, hx2, hx3, one_mul]))

private lemma extremalContNormalized_of_forall_eval_eq {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ] (hμ_le : μ Set.univ ≤ 1)
    (heval : ∀ φ : Lp ℝ 1 (domainMeasure 𝒳),
      ∫ r : closedBallSet 𝒳 α, r.1 φ ∂μ = ∫ x, φ x ∂(domainMeasure 𝒳)) :
    extremalContNormalized 𝒳 α μ := by
  rw [extremalContNormalized_iff]
  have hsc := isWeakStarScalarlyIntegrable_of_closedBallSet μ measurable_id
  let b := gelfandIntegral μ (fun r : closedBallSet 𝒳 α ↦ r.1)
  have hb_one : (ofLpWeakDual 𝒳 b : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[domainMeasure 𝒳]
      fun _ ↦ (1 : ℝ) :=
    MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := domainMeasure 𝒳)
      (fun S _ hStop ↦ by
        have : IsFiniteMeasure ((domainMeasure 𝒳).restrict S) :=
          ⟨by rwa [Measure.restrict_apply_univ]⟩
        exact (((Lp.memLp (ofLpWeakDual 𝒳 b)).restrict S).mono_exponent
          (by simp : (1 : ℝ≥0∞) ≤ ∞)).integrable (by simp))
      (fun _ _ hStop ↦ integrableOn_const hStop.ne) fun S hS hStop ↦ by
        have hgi := gelfandIntegral_apply hsc (indicatorConstLp 1 hS hStop.ne (1 : ℝ))
        dsimp only [id] at hgi
        rw [← weakDual_indicatorConstLp_eq_setIntegral'' 𝒳 b hS hStop.ne]
        dsimp only [b]
        rw [hgi, heval _, integral_congr_ae indicatorConstLp_coeFn, integral_indicator hS]
  filter_upwards [evalOp_gelfandIntegral_ae_eq h𝒳 μ hμ_le, hb_one] with x ⟨hx1, hx2⟩ hx3
  rw [← hx2, ← hx1, hx3]

private lemma diracOne_isAdmissibleExtremalMeasure {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    ∃ μ₀ : Measure (closedBallSet 𝒳 α),
      IsFiniteMeasure μ₀ ∧ IsAdmissibleExtremalMeasure 𝒳 α μ₀ := by
  let hf1 := memLp_top_const (μ := domainMeasure 𝒳) (1 : ℝ)
  let r₀ : closedBallSet 𝒳 α := ⟨toLpWeakDual 𝒳 hf1.toLp,
    hyperrectSet_subset_closedBallSet 𝒳 hα (mem_hyperrectSet_iff.mpr
      (hf1.coeFn_toLp.mono fun _ hx ↦ by
        rw [ofLpWeakDual_toLpWeakDual, hx]; exact ⟨le_rfl, Real.one_le_exp hα⟩))⟩
  have hr₀_ext : r₀.1 ∈ extremalSet 𝒳 α := ⟨hf1.coeFn_toLp.mono fun _ hx ↦
    by rw [ofLpWeakDual_toLpWeakDual, hx]; exact ⟨le_rfl, Real.one_le_exp hα⟩,
    hf1.coeFn_toLp.mono fun _ hx ↦ by rw [ofLpWeakDual_toLpWeakDual, hx]; exact Or.inl rfl⟩
  refine ⟨Measure.dirac r₀, inferInstance, by simp, by simp [hr₀_ext],
    (extremalContNormalized_iff 𝒳 α).mpr ?_⟩
  filter_upwards [evalOp_ae_eq_ofLpWeakDual h𝒳 r₀.1, hf1.coeFn_toLp] with x hx1 hx2
  have hm : StronglyMeasurable fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x :=
    ((measurable_evalOp h𝒳 α).comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
  rw [integral_dirac' _ _ hm, hx1]
  change ofLpWeakDual 𝒳 (toLpWeakDual 𝒳 _) x = 1; rw [ofLpWeakDual_toLpWeakDual, hx2]

private lemma isClosedEmbedding_hyperrect_to_closedBall {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) {α : ℝ} (hα : 0 ≤ α) :
    let ιKB : hyperrectSet 𝒳 α → closedBallSet 𝒳 α :=
      fun r ↦ ⟨r.1, hyperrectSet_subset_closedBallSet 𝒳 hα r.2⟩
    IsClosedEmbedding ιKB := by
  intro ιKB
  have hrange : Set.range ιKB = { r : closedBallSet 𝒳 α | r.1 ∈ hyperrectSet 𝒳 α } :=
    Set.ext fun r ↦ ⟨fun ⟨⟨_, hy⟩, hyr⟩ ↦ hyr ▸ hy, fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩⟩
  exact ⟨IsEmbedding.subtypeVal.codRestrict _ _,
    hrange ▸ (isClosed_hyperrectSet 𝒳 α).preimage continuous_subtype_val⟩

private lemma exists_pullback_finiteMeasure_hyperrect {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} (hμ : IsAdmissibleHyperrectMeasure 𝒳 α μ) :
    let ιKB : hyperrectSet 𝒳 α → closedBallSet 𝒳 α :=
      fun r ↦ ⟨r.1, hyperrectSet_subset_closedBallSet 𝒳 hα r.2⟩
    ∃ p : FiniteMeasure (hyperrectSet 𝒳 α),
      p.mass ≤ 1 ∧ (p : Measure (hyperrectSet 𝒳 α)).map ιKB = μ ∧
      (∀ φ : Lp ℝ 1 (domainMeasure 𝒳),
        ∫ r : hyperrectSet 𝒳 α, r.1 φ ∂p = ∫ x, φ x ∂(domainMeasure 𝒳)) := by
  intro ιKB
  have hι := isClosedEmbedding_hyperrect_to_closedBall 𝒳 hα
  have hrange : Set.range ιKB = { r : closedBallSet 𝒳 α | r.1 ∈ hyperrectSet 𝒳 α } :=
    Set.ext fun r ↦ ⟨fun ⟨⟨_, hy⟩, hyr⟩ ↦ hyr ▸ hy, fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩⟩
  have hmap : ((μ.comap ιKB).map ιKB) = μ :=
    (hι.measurableEmbedding.map_comap μ).trans (hrange ▸ Measure.restrict_eq_self_of_ae_mem hμ.2.1)
  have huniv_le : (μ.comap ιKB) Set.univ ≤ 1 := by
    rw [← Set.preimage_univ (f := ιKB),
      ← Measure.map_apply hι.continuous.measurable MeasurableSet.univ, hmap]
    exact hμ.1
  let p : FiniteMeasure (hyperrectSet 𝒳 α) := ⟨μ.comap ιKB, ⟨huniv_le.trans_lt (by norm_num)⟩⟩
  have hmass : p.mass ≤ 1 := by
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, ENNReal.coe_one]
    exact huniv_le
  refine ⟨p, hmass, hmap, fun φ ↦ ?_⟩
  rw [← integral_weakDual_eval_eq_of_normalized' h𝒳 hμ.1 hμ.2.2 φ, ← hmap]
  exact (integral_map hι.continuous.aemeasurable
    ((WeakDual.eval_continuous φ).comp continuous_subtype_val).aestronglyMeasurable).symm

private lemma exists_extremal_choquet_dominator {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (p : FiniteMeasure (hyperrectSet 𝒳 α)) (hp_mass : p.mass ≤ 1)
    (hp_eval : ∀ φ : Lp ℝ 1 (domainMeasure 𝒳),
      ∫ r : hyperrectSet 𝒳 α, r.1 φ ∂p = ∫ x, φ x ∂(domainMeasure 𝒳)) :
    let ιKB : hyperrectSet 𝒳 α → closedBallSet 𝒳 α :=
      fun r ↦ ⟨r.1, hyperrectSet_subset_closedBallSet 𝒳 hα r.2⟩
    ∃ (ν : FiniteMeasure (hyperrectSet 𝒳 α)) (μ_ext : Measure (closedBallSet 𝒳 α)),
      IsFiniteMeasure μ_ext ∧ IsAdmissibleExtremalMeasure 𝒳 α μ_ext ∧
      Convex.choquetLe (hyperrectSet 𝒳 α) p ν ∧
      μ_ext = (ν : Measure (hyperrectSet 𝒳 α)).map ιKB := by
  intro ιKB
  let E := WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))
  let K : Set E := hyperrectSet 𝒳 α
  have hK_conv := convex_hyperrectSet 𝒳 α
  have hK_comp := isCompact_hyperrectSet 𝒳 α
  have : CompactSpace K := compactSpace_hyperrectSet 𝒳 α
  have : SecondCountableTopology K := secondCountableTopology_hyperrectSet 𝒳 α
  have hι := isClosedEmbedding_hyperrect_to_closedBall 𝒳 hα
  obtain ⟨ν, hchoq, -, -, hν_compl, _⟩ :=
    Convex.exists_maximal_choquetLe_extremePoints hK_conv hK_comp p
  let μ_ext : Measure (closedBallSet 𝒳 α) := (ν : Measure K).map ιKB
  have hμ_le : μ_ext Set.univ ≤ 1 := by
    rw [Measure.map_apply hι.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, ← FiniteMeasure.ennreal_mass, ENNReal.coe_le_one_iff]
    exact (Convex.choquetLe_mass_eq hchoq) ▸ hp_mass
  have hμ_fin : IsFiniteMeasure μ_ext := ⟨hμ_le.trans_lt (by norm_num)⟩
  have hμ_ext : ∀ᵐ r ∂μ_ext, r.1 ∈ extremalSet 𝒳 α := by
    rw [ae_iff, show { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } =
      (Subtype.val ⁻¹' extremalSet 𝒳 α)ᶜ from rfl,
      Measure.map_apply hι.continuous.measurable
        ((measurableSet_extremalSet 𝒳 α).preimage continuous_subtype_val.measurable).compl,
      show ιKB ⁻¹' (Subtype.val ⁻¹' extremalSet 𝒳 α)ᶜ =
        ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ)ᶜ from by
        ext r; dsimp only [K, ιKB]; rw [extremePoints_hyperrectSet]; rfl]
    exact hν_compl
  have hμ_eval : ∀ φ : Lp ℝ 1 (domainMeasure 𝒳),
      ∫ r : closedBallSet 𝒳 α, r.1 φ ∂μ_ext = ∫ x, φ x ∂(domainMeasure 𝒳) := fun φ ↦
    (integral_map (f := fun r : closedBallSet 𝒳 α ↦ r.1 φ) hι.continuous.aemeasurable
      ((WeakDual.eval_continuous φ).comp continuous_subtype_val).aestronglyMeasurable).trans
      (((Convex.choquetLe_integral_strongDual_eq hchoq) (WeakDual.eval φ)).symm.trans
        (hp_eval φ))
  have hμ_norm : extremalContNormalized 𝒳 α μ_ext :=
    extremalContNormalized_of_forall_eval_eq h𝒳 hμ_le hμ_eval
  exact ⟨ν, μ_ext, hμ_fin, ⟨hμ_le, hμ_ext, hμ_norm⟩, hchoq, rfl⟩

private lemma matrixIntegral_map_eq {d : ℕ} {ι : Type*}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → Matrix ι ι ℝ}
    (hj_cont : ContinuousOn j (hyperrectSet 𝒳 α))
    (ν : FiniteMeasure (hyperrectSet 𝒳 α)) :
    let ιKB : hyperrectSet 𝒳 α → closedBallSet 𝒳 α :=
      fun r ↦ ⟨r.1, hyperrectSet_subset_closedBallSet 𝒳 hα r.2⟩
    matrixIntegral ((ν : Measure (hyperrectSet 𝒳 α)).map ιKB) j =
      matrixIntegral (ν : Measure (hyperrectSet 𝒳 α)) j := by
  intro ιKB
  have hι := isClosedEmbedding_hyperrect_to_closedBall 𝒳 hα
  have hsupp : ∀ᵐ r ∂((ν : Measure (hyperrectSet 𝒳 α)).map ιKB), r.1 ∈ hyperrectSet 𝒳 α := by
    rw [ae_iff, show { r : closedBallSet 𝒳 α | r.1 ∉ hyperrectSet 𝒳 α } =
      (Subtype.val ⁻¹' hyperrectSet 𝒳 α)ᶜ from rfl,
      Measure.map_apply hι.continuous.measurable
        ((isClosed_hyperrectSet 𝒳 α).preimage continuous_subtype_val).measurableSet.compl]
    have hpre : ιKB ⁻¹' (Subtype.val ⁻¹' hyperrectSet 𝒳 α)ᶜ = ∅ := by
      ext r; simp [ιKB]
    rw [hpre, measure_empty]
  ext a b
  rw [matrixIntegral_apply, matrixIntegral_apply]
  exact integral_map hι.continuous.aemeasurable
    (aestronglyMeasurable_entry_of_continuousOn_hyperrect hj_cont hsupp a b)

private lemma bddAbove_loewner_hyperrect {d : ℕ} {ι : Type*} [Finite ι]
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → Matrix ι ι ℝ}
    (hj_psd : ∀ r ∈ hyperrectSet 𝒳 α, (j r).PosSemidef)
    (hj_cont : ContinuousOn j (hyperrectSet 𝒳 α))
    {ℓ : Matrix ι ι ℝ → ℝ}
    (hℓ_cont : ContinuousOn ℓ { M : Matrix ι ι ℝ | M.PosSemidef }) :
    BddAbove { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
      IsAdmissibleHyperrectMeasure 𝒳 α μ ∧ v = ℓ (matrixIntegral μ j) } := by
  have := Fintype.ofFinite ι
  let K := hyperrectSet 𝒳 α
  have hK_comp := isCompact_hyperrectSet 𝒳 α
  have : CompactSpace K := compactSpace_hyperrectSet 𝒳 α
  let Φ : FiniteMeasure K → ℝ := fun μ ↦ ℓ (matrixIntegral (μ : Measure K) j)
  have hΦ_cont : Continuous Φ :=
    hℓ_cont.comp_continuous (continuous_matrixIntegral hK_comp hj_cont)
      fun μ ↦ posSemidef_matrixIntegral_finiteMeasure hj_psd hj_cont μ
  have hS_comp : IsCompact { μ : FiniteMeasure K | μ.mass ≤ (1 : ℝ≥0) } :=
    isCompact_setOfPred_finiteMeasure_le_of_compactSpace K 1
  obtain ⟨M, hM_bd⟩ := (hS_comp.image hΦ_cont).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨μ, hμ_adm, rfl⟩
  obtain ⟨p, hp_mass, hp_map, _⟩ := exists_pullback_finiteMeasure_hyperrect h𝒳 hα hμ_adm
  have heq : matrixIntegral μ j = matrixIntegral (p : Measure K) j := by
    rw [← hp_map]
    exact matrixIntegral_map_eq hα hj_cont p
  rw [heq]
  exact hM_bd ⟨p, hp_mass, rfl⟩

end ChoquetAndMeasureHelpers

/-! ### 3. Multidimensional Loewner Proposition 2 and Scalar Part 2 -/

section LoewnerMaximization

/-- **Proposition 2, Part 2 (`prop : maximisation pb convex multidim`,
`FactorizationFisher.tex:1265–1285, 2541–2668`)**: maximizing `ℓ (∫ j dμ)` over admissible
measures concentrated on `extremalSet 𝒳 α` yields the same supremum as maximizing over all
admissible measures concentrated on `hyperrectSet 𝒳 α`. -/
theorem loewner_convex_extremal_sup_eq {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {ι : Type*} [Finite ι]
    {j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → Matrix ι ι ℝ}
    (hj_psd : ∀ r ∈ hyperrectSet 𝒳 α, (j r).PosSemidef)
    (hj_cont : ContinuousOn j (hyperrectSet 𝒳 α))
    (hj_conv : IsLoewnerConvexOn (hyperrectSet 𝒳 α) j)
    {ℓ : Matrix ι ι ℝ → ℝ}
    (hℓ_cont : ContinuousOn ℓ { M : Matrix ι ι ℝ | M.PosSemidef })
    (hℓ_mono : IsLoewnerIncreasing ℓ) :
    sSup { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
        IsAdmissibleExtremalMeasure 𝒳 α μ ∧ v = ℓ (matrixIntegral μ j) } =
      sSup { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
        IsAdmissibleHyperrectMeasure 𝒳 α μ ∧ v = ℓ (matrixIntegral μ j) } := by
  have := Fintype.ofFinite ι
  let S_ext : Set ℝ := { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
    IsAdmissibleExtremalMeasure 𝒳 α μ ∧ v = ℓ (matrixIntegral μ j) }
  let S_hyp : Set ℝ := { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
    IsAdmissibleHyperrectMeasure 𝒳 α μ ∧ v = ℓ (matrixIntegral μ j) }
  obtain ⟨μ₀, -, hμ₀_adm⟩ := diracOne_isAdmissibleExtremalMeasure h𝒳 (α := α) hα
  have hS_ext_ne : S_ext.Nonempty := ⟨_, μ₀, hμ₀_adm, rfl⟩
  have hS_hyp_ne : S_hyp.Nonempty := ⟨_, μ₀, hμ₀_adm.isAdmissibleHyperrectMeasure, rfl⟩
  have hS_hyp_bdd : BddAbove S_hyp := bddAbove_loewner_hyperrect h𝒳 hα hj_psd hj_cont hℓ_cont
  have hS_ext_bdd : BddAbove S_ext := hS_hyp_bdd.mono (by
    rintro _ ⟨μ, hμ, hv⟩; exact ⟨μ, hμ.isAdmissibleHyperrectMeasure, hv⟩)
  refine le_antisymm (csSup_le_csSup hS_hyp_bdd hS_ext_ne (by
    rintro _ ⟨μ, hμ, hv⟩; exact ⟨μ, hμ.isAdmissibleHyperrectMeasure, hv⟩))
    (csSup_le hS_hyp_ne ?_)
  rintro _ ⟨μ, hμ_adm, rfl⟩
  obtain ⟨p, hp_mass, hp_map, hp_eval⟩ := exists_pullback_finiteMeasure_hyperrect h𝒳 hα hμ_adm
  obtain ⟨ν, μ_ext, _, hμ_ext_adm, hchoq, hmap_ext⟩ :=
    exists_extremal_choquet_dominator h𝒳 hα p hp_mass hp_eval
  have hdiff_psd := posSemidef_matrixIntegral_sub_of_choquetLe hj_psd hj_cont hj_conv hchoq
  have hp_psd := posSemidef_matrixIntegral_finiteMeasure hj_psd hj_cont p
  have hν_psd := posSemidef_matrixIntegral_finiteMeasure hj_psd hj_cont ν
  have hle_ℓ : ℓ (matrixIntegral (p : Measure (hyperrectSet 𝒳 α)) j) ≤
      ℓ (matrixIntegral (ν : Measure (hyperrectSet 𝒳 α)) j) :=
    hℓ_mono hp_psd hν_psd hdiff_psd
  have hμ_eq : matrixIntegral μ j = matrixIntegral (p : Measure (hyperrectSet 𝒳 α)) j := by
    rw [← hp_map]; exact matrixIntegral_map_eq hα hj_cont p
  have hμ_ext_eq : matrixIntegral μ_ext j = matrixIntegral (ν : Measure (hyperrectSet 𝒳 α)) j := by
    rw [hmap_ext]; exact matrixIntegral_map_eq hα hj_cont ν
  rw [hμ_eq]
  exact (hμ_ext_eq ▸ hle_ℓ).trans (le_csSup hS_ext_bdd ⟨μ_ext, hμ_ext_adm, rfl⟩)

/-- **Proposition 2, Part 1 (`prop : maximisation pb convex multidim`,
`FactorizationFisher.tex:1265–1285, 2541–2668`)**: for any continuous Loewner-convex PSD map
`j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → Matrix ι ι ℝ` on `hyperrectSet 𝒳 α` (`0 ≤ α`) and
continuous Loewner-increasing `ℓ : Matrix ι ι ℝ → ℝ` on `{ M | M.PosSemidef }`, there exists an
admissible extremal measure `μ_opt` attaining the supremum of `ℓ (matrixIntegral μ j)`. -/
theorem exists_maximizer_loewner_convex_extremal {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {ι : Type*} [Finite ι]
    {j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → Matrix ι ι ℝ}
    (hj_psd : ∀ r ∈ hyperrectSet 𝒳 α, (j r).PosSemidef)
    (hj_cont : ContinuousOn j (hyperrectSet 𝒳 α))
    (hj_conv : IsLoewnerConvexOn (hyperrectSet 𝒳 α) j)
    {ℓ : Matrix ι ι ℝ → ℝ}
    (hℓ_cont : ContinuousOn ℓ { M : Matrix ι ι ℝ | M.PosSemidef })
    (hℓ_mono : IsLoewnerIncreasing ℓ) :
    ∃ μ_opt : Measure (closedBallSet 𝒳 α),
      IsFiniteMeasure μ_opt ∧ IsAdmissibleExtremalMeasure 𝒳 α μ_opt ∧
      sSup { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
          IsAdmissibleExtremalMeasure 𝒳 α μ ∧ v = ℓ (matrixIntegral μ j) } =
        ℓ (matrixIntegral μ_opt j) := by
  have := Fintype.ofFinite ι
  let E := WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))
  let K : Set E := hyperrectSet 𝒳 α
  have hK_comp := isCompact_hyperrectSet 𝒳 α
  have : CompactSpace K := compactSpace_hyperrectSet 𝒳 α
  let S_ext : Set ℝ := { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
    IsAdmissibleExtremalMeasure 𝒳 α μ ∧ v = ℓ (matrixIntegral μ j) }
  obtain ⟨μ₀, -, hμ₀_adm⟩ := diracOne_isAdmissibleExtremalMeasure h𝒳 (α := α) hα
  have hS_ext_ne : S_ext.Nonempty := ⟨_, μ₀, hμ₀_adm, rfl⟩
  have hS_ext_bdd : BddAbove S_ext := (bddAbove_loewner_hyperrect h𝒳 hα hj_psd hj_cont hℓ_cont).mono
    (by rintro _ ⟨μ, hμ, hv⟩; exact ⟨μ, hμ.isAdmissibleHyperrectMeasure, hv⟩)
  let J_star : ℝ := sSup S_ext
  have hseq_ex : ∀ n : ℕ, ∃ μ : Measure (closedBallSet 𝒳 α),
      IsAdmissibleExtremalMeasure 𝒳 α μ ∧
      J_star - 1 / ((n : ℝ) + 1) < ℓ (matrixIntegral μ j) := fun n ↦
    let ⟨_, ⟨μ, hμ_adm, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hS_ext_ne
      (sub_lt_self J_star (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    ⟨μ, hμ_adm, hv⟩
  choose μseq hμseq_adm hμseq_lo using hseq_ex
  have hlo_lim : Tendsto (fun n : ℕ ↦ J_star - 1 / ((n : ℝ) + 1)) atTop (𝓝 J_star) := by
    simpa only [one_div, sub_zero] using
      (tendsto_const_nhds (x := J_star)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim_seq : Tendsto (fun n ↦ ℓ (matrixIntegral (μseq n) j)) atTop (𝓝 J_star) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds
      (fun n ↦ (hμseq_lo n).le) fun n ↦ le_csSup hS_ext_bdd ⟨μseq n, hμseq_adm n, rfl⟩
  have hp_ex : ∀ n : ℕ, ∃ p : FiniteMeasure K, p.mass ≤ 1 ∧
      (p : Measure K).map (fun r ↦ ⟨r.1, hyperrectSet_subset_closedBallSet 𝒳 hα r.2⟩ :
        K → closedBallSet 𝒳 α) = μseq n ∧
      (∀ φ : Lp ℝ 1 (domainMeasure 𝒳),
        ∫ r : K, r.1 φ ∂p = ∫ x, φ x ∂(domainMeasure 𝒳)) :=
    fun n ↦ exists_pullback_finiteMeasure_hyperrect h𝒳 hα (hμseq_adm n).isAdmissibleHyperrectMeasure
  choose pseq hpseq_mass hpseq_map hpseq_eval using hp_ex
  obtain ⟨p_star, hp_star_mem, hp_star_cl⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace K 1).exists_clusterPt
      (f := Filter.map pseq atTop) (le_principal_iff.mpr (Filter.mem_map.mpr
        (Filter.Eventually.of_forall fun n ↦ hpseq_mass n)))
  let Φ : FiniteMeasure K → ℝ := fun μ ↦ ℓ (matrixIntegral (μ : Measure K) j)
  have hΦ_cont : Continuous Φ :=
    hℓ_cont.comp_continuous (continuous_matrixIntegral hK_comp hj_cont)
      fun μ ↦ posSemidef_matrixIntegral_finiteMeasure hj_psd hj_cont μ
  have hΦ_eq_J : Φ p_star = J_star := eq_of_nhds_neBot
    ((MapClusterPt.continuousAt_comp hΦ_cont.continuousAt hp_star_cl).clusterPt.mono
      (hlim_seq.congr fun n ↦ by
        dsimp only [Φ, Function.comp_apply]
        rw [← hpseq_map n, matrixIntegral_map_eq hα hj_cont (pseq n)]))
  have hp_star_eval : ∀ φ : Lp ℝ 1 (domainMeasure 𝒳),
      ∫ r : K, r.1 φ ∂p_star = ∫ x, φ x ∂(domainMeasure 𝒳) := fun φ ↦ by
    let φK : C(K, ℝ) :=
      ⟨fun r : K ↦ r.1 φ, (WeakDual.eval_continuous φ).comp continuous_subtype_val⟩
    exact eq_of_nhds_neBot ((MapClusterPt.continuousAt_comp
      (FiniteMeasure.continuous_integral_continuousMap φK).continuousAt
      hp_star_cl).clusterPt.mono (tendsto_const_nhds.congr fun n ↦ (hpseq_eval n φ).symm))
  obtain ⟨ν, μ_opt, hμ_opt_fin, hμ_opt_adm, hchoq, hmap_opt⟩ :=
    exists_extremal_choquet_dominator h𝒳 hα p_star hp_star_mem hp_star_eval
  have hle_ℓ : Φ p_star ≤ ℓ (matrixIntegral μ_opt j) := by
    have hdiff := posSemidef_matrixIntegral_sub_of_choquetLe hj_psd hj_cont hj_conv hchoq
    have hp_psd := posSemidef_matrixIntegral_finiteMeasure hj_psd hj_cont p_star
    have hν_psd := posSemidef_matrixIntegral_finiteMeasure hj_psd hj_cont ν
    have h1 := hℓ_mono hp_psd hν_psd hdiff
    rwa [← matrixIntegral_map_eq hα hj_cont ν, ← hmap_opt] at h1
  have hJ_le : J_star ≤ ℓ (matrixIntegral μ_opt j) := hΦ_eq_J ▸ hle_ℓ
  exact ⟨μ_opt, hμ_opt_fin, hμ_opt_adm,
    le_antisymm hJ_le (le_csSup hS_ext_bdd ⟨μ_opt, hμ_opt_adm, rfl⟩)⟩

/-- Scalar Part 2 (`prop : maximisation pb convex`, `FactorizationFisher.tex:1281`): for any
continuous convex functional `j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → ℝ` on
`hyperrectSet 𝒳 α` (`0 ≤ α`), the supremum over `IsAdmissibleExtremalMeasure 𝒳 α` equals the
supremum over `IsAdmissibleHyperrectMeasure 𝒳 α`. -/
theorem scalar_convex_extremal_sup_eq {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → ℝ}
    (hj_cont : ContinuousOn j (hyperrectSet 𝒳 α))
    (hj_conv : ConvexOn ℝ (hyperrectSet 𝒳 α) j) :
    sSup { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
        IsAdmissibleExtremalMeasure 𝒳 α μ ∧ v = ∫ r : closedBallSet 𝒳 α, j r.1 ∂μ } =
      sSup { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
        IsAdmissibleHyperrectMeasure 𝒳 α μ ∧ v = ∫ r : closedBallSet 𝒳 α, j r.1 ∂μ } := by
  let K := hyperrectSet 𝒳 α
  have : CompactSpace K := compactSpace_hyperrectSet 𝒳 α
  let S_ext : Set ℝ := { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
    IsAdmissibleExtremalMeasure 𝒳 α μ ∧ v = ∫ r : closedBallSet 𝒳 α, j r.1 ∂μ }
  let S_hyp : Set ℝ := { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
    IsAdmissibleHyperrectMeasure 𝒳 α μ ∧ v = ∫ r : closedBallSet 𝒳 α, j r.1 ∂μ }
  obtain ⟨μ₀, -, hμ₀_adm⟩ := diracOne_isAdmissibleExtremalMeasure h𝒳 (α := α) hα
  have hS_ext_ne : S_ext.Nonempty := ⟨_, μ₀, hμ₀_adm, rfl⟩
  have hS_hyp_ne : S_hyp.Nonempty := ⟨_, μ₀, hμ₀_adm.isAdmissibleHyperrectMeasure, rfl⟩
  have hS_hyp_bdd : BddAbove S_hyp := by
    let Φ : FiniteMeasure K → ℝ := fun μ ↦ ∫ r : K, j r.1 ∂μ
    let jK : C(K, ℝ) := ⟨fun r : K ↦ j r.1, continuousOn_iff_continuous_domRestrict.mp hj_cont⟩
    have hΦ_cont : Continuous Φ := FiniteMeasure.continuous_integral_continuousMap jK
    obtain ⟨M, hM_bd⟩ :=
      ((isCompact_setOfPred_finiteMeasure_le_of_compactSpace K 1).image hΦ_cont).bddAbove
    refine ⟨M, ?_⟩
    rintro _ ⟨μ, hμ_adm, rfl⟩
    obtain ⟨p, hp_mass, hp_map, _⟩ := exists_pullback_finiteMeasure_hyperrect h𝒳 hα hμ_adm
    have hι := isClosedEmbedding_hyperrect_to_closedBall 𝒳 hα
    have haesm := (hj_cont.comp (continuous_subtype_val.continuousOn
        (s := { r : closedBallSet 𝒳 α | r.1 ∈ hyperrectSet 𝒳 α }))
      fun _ hr ↦ hr).aestronglyMeasurable
      ((isClosed_hyperrectSet 𝒳 α).preimage continuous_subtype_val).measurableSet (μ := μ)
    rw [Measure.restrict_eq_self_of_ae_mem hμ_adm.2.1] at haesm
    have heq : ∫ r : closedBallSet 𝒳 α, j r.1 ∂μ = Φ p := by
      dsimp only [Φ]; conv_lhs => rw [← hp_map]
      rw [← hp_map] at haesm
      exact integral_map hι.continuous.aemeasurable haesm
    rw [heq]
    exact hM_bd ⟨p, hp_mass, rfl⟩
  have hS_ext_bdd : BddAbove S_ext := hS_hyp_bdd.mono (by
    rintro _ ⟨μ, hμ, hv⟩; exact ⟨μ, hμ.isAdmissibleHyperrectMeasure, hv⟩)
  refine le_antisymm (csSup_le_csSup hS_hyp_bdd hS_ext_ne (by
    rintro _ ⟨μ, hμ, hv⟩; exact ⟨μ, hμ.isAdmissibleHyperrectMeasure, hv⟩))
    (csSup_le hS_hyp_ne ?_)
  rintro _ ⟨μ, hμ_adm, rfl⟩
  obtain ⟨p, hp_mass, hp_map, hp_eval⟩ := exists_pullback_finiteMeasure_hyperrect h𝒳 hα hμ_adm
  obtain ⟨ν, μ_ext, _, hμ_ext_adm, hchoq, hmap_ext⟩ :=
    exists_extremal_choquet_dominator h𝒳 hα p hp_mass hp_eval
  have hι := isClosedEmbedding_hyperrect_to_closedBall 𝒳 hα
  let jK : C(K, ℝ) := ⟨fun r : K ↦ j r.1, continuousOn_iff_continuous_domRestrict.mp hj_cont⟩
  have hj_le : ∫ r : K, jK r ∂(p : Measure K) ≤ ∫ r : K, jK r ∂(ν : Measure K) :=
    Convex.choquetLe_integral_le_of_convex (f := jK) hchoq
      (Convex.ConvexOnSubtype.of_convexOn hj_conv)
  have haesm_μ : AEStronglyMeasurable (fun r : closedBallSet 𝒳 α ↦ j r.1) μ := by
    have haesm := (hj_cont.comp (continuous_subtype_val.continuousOn
        (s := { r : closedBallSet 𝒳 α | r.1 ∈ hyperrectSet 𝒳 α }))
      fun _ hr ↦ hr).aestronglyMeasurable
      ((isClosed_hyperrectSet 𝒳 α).preimage continuous_subtype_val).measurableSet (μ := μ)
    rwa [Measure.restrict_eq_self_of_ae_mem hμ_adm.2.1] at haesm
  have haesm_ext : AEStronglyMeasurable (fun r : closedBallSet 𝒳 α ↦ j r.1) μ_ext := by
    have hK_ext : ∀ᵐ r ∂μ_ext, r.1 ∈ hyperrectSet 𝒳 α :=
      hμ_ext_adm.2.1.mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
    have haesm := (hj_cont.comp (continuous_subtype_val.continuousOn
        (s := { r : closedBallSet 𝒳 α | r.1 ∈ hyperrectSet 𝒳 α }))
      fun _ hr ↦ hr).aestronglyMeasurable
      ((isClosed_hyperrectSet 𝒳 α).preimage continuous_subtype_val).measurableSet (μ := μ_ext)
    rwa [Measure.restrict_eq_self_of_ae_mem hK_ext] at haesm
  have h1 : ∫ r : closedBallSet 𝒳 α, j r.1 ∂μ = ∫ r : K, jK r ∂(p : Measure K) := by
    conv_lhs => rw [← hp_map]
    rw [← hp_map] at haesm_μ
    exact integral_map hι.continuous.aemeasurable haesm_μ
  have h2 : ∫ r : closedBallSet 𝒳 α, j r.1 ∂μ_ext = ∫ r : K, jK r ∂(ν : Measure K) := by
    conv_lhs => rw [hmap_ext]
    rw [hmap_ext] at haesm_ext
    exact integral_map hι.continuous.aemeasurable haesm_ext
  rw [← h1, ← h2] at hj_le
  exact hj_le.trans (le_csSup hS_ext_bdd ⟨μ_ext, hμ_ext_adm, rfl⟩)

end LoewnerMaximization

/-! ### 4. Unconditional Non-Vacuity Witness -/

section LoewnerWitness

private lemma posSemidef_smul_vecMulVec_self {ι : Type*} [Finite ι] {c : ℝ} (hc : 0 ≤ c)
    (a : ι → ℝ) : (c • Matrix.vecMulVec a a).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · have hquad : star u ⬝ᵥ ((c • Matrix.vecMulVec a a) *ᵥ u) = c * (u ⬝ᵥ a) ^ 2 :=
      calc star u ⬝ᵥ ((c • Matrix.vecMulVec a a) *ᵥ u)
          = ∑ i : ι, u i * ∑ k : ι, (c * (a i * a k)) * u k := by
              simp [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, smul_eq_mul]
        _ = ∑ i : ι, ∑ k : ι, c * (u i * a i * (u k * a k)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = c * (u ⬝ᵥ a) ^ 2 := by
              simp only [dotProduct, sq]
              rw [Finset.sum_mul]
              simp_rw [Finset.mul_sum]
    rw [hquad]
    exact mul_nonneg hc (sq_nonneg _)

private lemma isFiniteMeasure_domainMeasure_unitDomainIoo :
    IsFiniteMeasure (domainMeasure unitDomainIoo) := by
  have hsub : unitDomainIoo ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact ⟨by
    rw [domainMeasure_def, Measure.restrict_apply_univ]
    exact (measure_mono hsub).trans_lt (Metric.isBounded_closedBall.measure_lt_top)⟩

/-- **Non-vacuity witness**: on `unitDomainIoo` with `α = 1`, `ι = Fin 2`, the rank-1 matrix
map `j r = (tildeP 𝒳 p₀ r)⁻¹ • vecMulVec (v r) (v r)` with `v r 0 = ∫ s₀ r p₀`,
`v r 1 = tildeP 𝒳 p₀ r`, and `ℓ M = M.trace` jointly satisfy every hypothesis of
`exists_maximizer_loewner_convex_extremal` and `loewner_convex_extremal_sup_eq` with strictly
positive optimal value. -/
theorem exists_loewner_optimization_witness :
    ∃ (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (α : ℝ)
      (_ : MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))))
      (_ : BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))))
      (j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → Matrix (Fin 2) (Fin 2) ℝ)
      (ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ),
      MeasurableSet 𝒳 ∧ IsOpen 𝒳 ∧ 𝒳.Nonempty ∧ 0 < α ∧
      (∀ r ∈ hyperrectSet 𝒳 α, (j r).PosSemidef) ∧
      ContinuousOn j (hyperrectSet 𝒳 α) ∧
      IsLoewnerConvexOn (hyperrectSet 𝒳 α) j ∧
      ContinuousOn ℓ { M : Matrix (Fin 2) (Fin 2) ℝ | M.PosSemidef } ∧
      IsLoewnerIncreasing ℓ ∧
      (∃ μ_opt : Measure (closedBallSet 𝒳 α),
        IsFiniteMeasure μ_opt ∧ IsAdmissibleExtremalMeasure 𝒳 α μ_opt ∧
        0 < ℓ (matrixIntegral μ_opt j) ∧
        sSup { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
            IsAdmissibleExtremalMeasure 𝒳 α μ ∧ v = ℓ (matrixIntegral μ j) } =
          ℓ (matrixIntegral μ_opt j) ∧
        sSup { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
            IsAdmissibleExtremalMeasure 𝒳 α μ ∧ v = ℓ (matrixIntegral μ j) } =
          sSup { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
            IsAdmissibleHyperrectMeasure 𝒳 α μ ∧ v = ℓ (matrixIntegral μ j) }) := by
  let 𝒳 := unitDomainIoo
  let _m : MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) := borel _
  have _b : BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) := ⟨rfl⟩
  have h𝒳_open : IsOpen 𝒳 := isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have h𝒳_meas : MeasurableSet 𝒳 := h𝒳_open.measurableSet
  let x_wit : EuclideanSpace ℝ (Fin 1) :=
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm (1 / 2 : ℝ)
  have h𝒳_ne : 𝒳.Nonempty := ⟨x_wit, by change x_wit 0 ∈ Set.Ioo (0 : ℝ) 1; simp [x_wit]; norm_num⟩
  have : IsFiniteMeasure (domainMeasure 𝒳) := isFiniteMeasure_domainMeasure_unitDomainIoo
  have h𝒳_pos : 0 < (domainMeasure 𝒳).real Set.univ := by
    rw [measureReal_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro h0
    exact domainMeasure_ne_zero_of_isOpen_nonempty h𝒳_open h𝒳_ne
      (Measure.measure_univ_eq_zero.mp h0)
  let c₀ : ℝ := ((domainMeasure 𝒳).real Set.univ)⁻¹
  let p₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ c₀
  have hp₀_int : Integrable p₀ (domainMeasure 𝒳) := integrable_const c₀
  have hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x := .of_forall fun _ ↦ by positivity
  have hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1 := by
    simp only [p₀, integral_const, smul_eq_mul, c₀]
    exact mul_inv_cancel₀ h𝒳_pos.ne'
  let s : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun i x ↦ if i = 0 then (if x 0 < 1 / 2 then -1 else 1) else 1
  have h0m : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hs_int : ∀ i : Fin 2, Integrable (fun x ↦ s i x * p₀ x) (domainMeasure 𝒳) := fun i ↦ by
    refine hp₀_int.norm.mono' ?_ (.of_forall fun x ↦ ?_)
    · fin_cases i
      · exact ((Measurable.ite (measurableSet_lt h0m measurable_const) measurable_const
          measurable_const).mul measurable_const).aestronglyMeasurable
      · exact (measurable_const.mul measurable_const).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      fin_cases i <;> dsimp only [s, p₀] <;> split_ifs <;> simp
  let v : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → Fin 2 → ℝ :=
    fun r i ↦ ∫ x, s i x * ofLpWeakDual 𝒳 r x * p₀ x ∂(domainMeasure 𝒳)
  let j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun r ↦ (tildeP 𝒳 p₀ r)⁻¹ • Matrix.vecMulVec (v r) (v r)
  let ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ := Matrix.trace
  have hj_psd : ∀ r ∈ hyperrectSet 𝒳 1, (j r).PosSemidef := fun r hr ↦ by
    have htp : 1 ≤ tildeP 𝒳 p₀ r :=
      (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one hr).1
    have hinv_nn : 0 ≤ (tildeP 𝒳 p₀ r)⁻¹ := by positivity
    exact posSemidef_smul_vecMulVec_self hinv_nn (v r)
  have hv_cont : Continuous v := by
    refine continuous_pi fun i ↦ ?_
    simpa [v] using (continuous_contPublicScore_num (hs_int i))
  have hj_cont : ContinuousOn j (hyperrectSet 𝒳 1) :=
    ((continuous_tildeP hp₀_int).continuousOn.inv₀ fun r hr ↦ by
      linarith [(tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one hr).1]).smul
      (hv_cont.matrix_vecMulVec hv_cont).continuousOn
  have hj_quad : ∀ (u : Fin 2 → ℝ) {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))},
      r ∈ hyperrectSet 𝒳 1 →
      star u ⬝ᵥ (j r *ᵥ u) = contFisherObj 𝒳 p₀ (fun x ↦ ∑ i : Fin 2, u i * s i x) r := by
    intro u r hr
    have hhr := mem_hyperrectSet_iff.mp hr
    have hint_i : ∀ i : Fin 2,
        Integrable (fun x ↦ u i * (s i x * ofLpWeakDual 𝒳 r x * p₀ x)) (domainMeasure 𝒳) :=
      fun i ↦ ((hs_int i).bdd_mul (Lp.aestronglyMeasurable (ofLpWeakDual 𝒳 r))
        (hhr.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]; exact hx.2)).congr
        (.of_forall fun x ↦ by dsimp only; ring) |>.const_mul (u i)
    have hsum_v : (∑ i : Fin 2, u i * v r i) =
        ∫ x, (∑ i : Fin 2, u i * s i x) * ofLpWeakDual 𝒳 r x * p₀ x ∂(domainMeasure 𝒳) := by
      dsimp only [v]
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun i _ ↦ hint_i i]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hquad :
        star u ⬝ᵥ (Matrix.vecMulVec (v r) (v r) *ᵥ u) = (∑ i : Fin 2, u i * v r i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, star_trivial, sq]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [show j r = (tildeP 𝒳 p₀ r)⁻¹ • Matrix.vecMulVec (v r) (v r) from rfl,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad, hsum_v, contFisherObj_apply,
      div_eq_inv_mul]
  have hj_conv : IsLoewnerConvexOn (hyperrectSet 𝒳 1) j := by
    refine (isLoewnerConvexOn_iff_convexOn_dotProduct_mulVec fun r hr ↦
      (hj_psd r hr).isHermitian).mpr ⟨convex_hyperrectSet 𝒳 1, fun u ↦ ?_⟩
    let s_u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ∑ i : Fin 2, u i * s i x
    have hsu_int : Integrable (fun x ↦ s_u x * p₀ x) (domainMeasure 𝒳) := by
      have hsum_eq : (fun x ↦ s_u x * p₀ x) = fun x ↦ ∑ i : Fin 2, u i * (s i x * p₀ x) := by
        ext x; simp only [s_u, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_eq]
      exact integrable_finsetSum _ fun i _ ↦ (hs_int i).const_mul (u i)
    have hconv_u := convexOn_contFisherObj_hyperrectSet (α := 1) hp₀_int hp₀_nn hp₀_one hsu_int
    refine ⟨convex_hyperrectSet 𝒳 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hmem := (convex_hyperrectSet 𝒳 1) hx hy ha hb hab
    dsimp only
    rw [hj_quad u hx, hj_quad u hy, hj_quad u hmem]
    exact hconv_u.2 hx hy ha hb hab
  have hℓ_cont : ContinuousOn ℓ { M : Matrix (Fin 2) (Fin 2) ℝ | M.PosSemidef } :=
    continuous_id.matrix_trace.continuousOn
  have hℓ_mono : IsLoewnerIncreasing ℓ := isLoewnerIncreasing_trace
  obtain ⟨μ_opt, hμ_opt_fin, hμ_opt_adm, hsup_eq⟩ :=
    exists_maximizer_loewner_convex_extremal h𝒳_meas zero_le_one hj_psd hj_cont hj_conv hℓ_cont
      hℓ_mono
  have hpart2 := loewner_convex_extremal_sup_eq h𝒳_meas zero_le_one hj_psd hj_cont hj_conv hℓ_cont
    hℓ_mono
  let hf1 := memLp_top_const (μ := domainMeasure 𝒳) (1 : ℝ)
  let r₀ : closedBallSet 𝒳 1 := ⟨toLpWeakDual 𝒳 hf1.toLp,
    hyperrectSet_subset_closedBallSet 𝒳 zero_le_one (mem_hyperrectSet_iff.mpr
      (hf1.coeFn_toLp.mono fun _ hx ↦ by
        rw [ofLpWeakDual_toLpWeakDual, hx]; exact ⟨le_rfl, Real.one_le_exp zero_le_one⟩))⟩
  have hr₀_ext : r₀.1 ∈ extremalSet 𝒳 1 := ⟨hf1.coeFn_toLp.mono fun _ hx ↦
    by rw [ofLpWeakDual_toLpWeakDual, hx]; exact ⟨le_rfl, Real.one_le_exp zero_le_one⟩,
    hf1.coeFn_toLp.mono fun _ hx ↦ by rw [ofLpWeakDual_toLpWeakDual, hx]; exact Or.inl rfl⟩
  have hdirac_adm : IsAdmissibleExtremalMeasure 𝒳 1 (Measure.dirac r₀) := by
    refine ⟨by simp, by simp [hr₀_ext], (extremalContNormalized_iff 𝒳 1).mpr ?_⟩
    filter_upwards [evalOp_ae_eq_ofLpWeakDual h𝒳_meas r₀.1, hf1.coeFn_toLp] with x hx1 hx2
    have hm : StronglyMeasurable fun r : closedBallSet 𝒳 1 ↦ evalOp 𝒳 r.1 x :=
      ((measurable_evalOp h𝒳_meas 1).comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable
    rw [integral_dirac' _ _ hm, hx1]
    change ofLpWeakDual 𝒳 (toLpWeakDual 𝒳 _) x = 1; rw [ofLpWeakDual_toLpWeakDual, hx2]
  have hr₀_tp : tildeP 𝒳 p₀ r₀.1 = 1 := by
    rw [tildeP_apply]
    have hae : (fun x ↦ ofLpWeakDual 𝒳 r₀.1 x * p₀ x) =ᵐ[domainMeasure 𝒳] p₀ :=
      hf1.coeFn_toLp.mono fun x hx ↦ by
        change ofLpWeakDual 𝒳 (toLpWeakDual 𝒳 _) x * p₀ x = p₀ x
        rw [ofLpWeakDual_toLpWeakDual, hx, one_mul]
    rw [integral_congr_ae hae, hp₀_one]
  have hr₀_v1 : v r₀.1 1 = 1 := by
    dsimp only [v]
    have hae : (fun x ↦ s 1 x * ofLpWeakDual 𝒳 r₀.1 x * p₀ x) =ᵐ[domainMeasure 𝒳] p₀ :=
      hf1.coeFn_toLp.mono fun x hx ↦ by
        change s 1 x * ofLpWeakDual 𝒳 (toLpWeakDual 𝒳 _) x * p₀ x = p₀ x
        rw [ofLpWeakDual_toLpWeakDual, hx]; simp [s]
    rw [integral_congr_ae hae, hp₀_one]
  have hj_meas : ∀ a b : Fin 2, Measurable fun r ↦ j r a b := fun a b ↦ by
    have hv_ab : Measurable fun r ↦ v r a * v r b :=
      ((continuous_apply a).comp hv_cont).measurable.mul
        ((continuous_apply b).comp hv_cont).measurable
    exact (continuous_tildeP hp₀_int).measurable.inv.mul hv_ab
  have hdirac_int : matrixIntegral (Measure.dirac r₀) j = j r₀.1 := by
    ext a b
    have hm : StronglyMeasurable fun r : closedBallSet 𝒳 1 ↦ j r.1 a b :=
      ((hj_meas a b).comp continuous_subtype_val.measurable).stronglyMeasurable
    rw [matrixIntegral_apply, integral_dirac' _ _ hm]
  have hdirac_pos : 0 < ℓ (matrixIntegral (Measure.dirac r₀) j) := by
    rw [hdirac_int]
    dsimp only [ℓ, Matrix.trace]
    rw [Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
    have hj_r₀ := hj_psd r₀.1 (extremalSet_subset_hyperrectSet 𝒳 1 hr₀_ext)
    have h00 : 0 ≤ j r₀.1 0 0 := hj_r₀.diag_nonneg
    have h11 : j r₀.1 1 1 = 1 := by
      dsimp only [j]
      rw [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hr₀_tp, hr₀_v1]
      norm_num
    linarith
  have hS_ext_bdd : BddAbove { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 1),
      IsAdmissibleExtremalMeasure 𝒳 1 μ ∧ v = ℓ (matrixIntegral μ j) } :=
    (bddAbove_loewner_hyperrect h𝒳_meas zero_le_one hj_psd hj_cont hℓ_cont).mono
      (by rintro _ ⟨μ, hμ, hv⟩; exact ⟨μ, hμ.isAdmissibleHyperrectMeasure, hv⟩)
  have hopt_pos : 0 < ℓ (matrixIntegral μ_opt j) :=
    hdirac_pos.trans_le (hsup_eq ▸ le_csSup hS_ext_bdd ⟨Measure.dirac r₀, hdirac_adm, rfl⟩)
  exact ⟨𝒳, 1, _m, _b, j, ℓ, h𝒳_meas, h𝒳_open, h𝒳_ne, one_pos, hj_psd, hj_cont, hj_conv,
    hℓ_cont, hℓ_mono, μ_opt, hμ_opt_fin, hμ_opt_adm, hopt_pos, hsup_eq, hpart2⟩

end LoewnerWitness

end Papers.arxiv_2507_21769
