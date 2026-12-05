module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Izzo, Sebastien Origer, Giacomo
   Acciarini, Francesco Biscani, "High-order expansion of Neural Ordinary Differential Equations
   flows", arXiv:2504.08769 (v1), https://arxiv.org/abs/2504.08769v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2504_08769.MultiIndexTaylor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.Moments.Variance

/-!
# Polynomial Uncertainty Propagation and Moment Extraction for ETT Expansions

This module formalizes the propagation of arbitrary (including non-Gaussian and bounded uniform)
uncertainties through Event Transition Tensor (ETT) Taylor expansions and multivariate
moment-generating functions (MGFs), under standard Lean axioms.

1. **Joint raw moments and ETT variations** (`jointMoment`, `ettPolyVariation`): raw joint moments
   `E[Z^α]`, norm-power and exponential-moment integrability, and `mvTaylorPoly k F z₀ δz - F z₀`.
2. **Cauchy convolution and moment propagation** (`multiIndexRangeSet`, `ettPolyPowCoeff`,
   `centralSecondMoment`): exact expansion of `(ettPolyVariation k c δz)^r` and exact `m₁`,
   `r`-th raw moment, and central second moment (`m₂`) propagation formulas.
3. **Bivariate second-order moment propagation** (`bivariateDeg2To4Set`, `bivariateSqCoeff`):
   specialization to `n = 1` state and `|θ| = 1` parameter at order `k = 2`.
4. **Multivariate MGF and moment extraction** (`mvMgf`): bridge to `ProbabilityTheory.mgf`,
   bounded-box exponential integrability, real analyticity (`ContDiffOn ℝ ⊤`) on `Metric.ball 0 R`,
   and exact moment extraction `multiIndexPartial α (mvMgf μ Z) 0 = jointMoment μ Z α`.

## Main declarations

* `Papers.arxiv_2504_08769.jointMoment`,
  `Papers.arxiv_2504_08769.integrable_multiIndexMonomial_of_norm_pow`,
  `Papers.arxiv_2504_08769.ettPolyVariation`,
  `Papers.arxiv_2504_08769.mvTaylorPoly_sub_eq_ettPolyVariation`.
* `Papers.arxiv_2504_08769.multiIndexRangeSet`,
  `Papers.arxiv_2504_08769.ettPolyPowCoeff`,
  `Papers.arxiv_2504_08769.ettPolyVariation_pow_eq_sum`,
  `Papers.arxiv_2504_08769.integral_ettPolyVariation_eq`,
  `Papers.arxiv_2504_08769.integral_ettPolyVariation_pow_eq`,
  `Papers.arxiv_2504_08769.centralSecondMoment`,
  `Papers.arxiv_2504_08769.centralSecondMoment_eq_sq_sub_sq_mean`,
  `Papers.arxiv_2504_08769.centralSecondMoment_ettPolyVariation_eq`.
* `Papers.arxiv_2504_08769.bivariateDeg2To4Set`, `Papers.arxiv_2504_08769.bivariateSqCoeff`,
  `Papers.arxiv_2504_08769.bivariate_ett_expansion`,
  `Papers.arxiv_2504_08769.bivariate_ett_sq_eq`,
  `Papers.arxiv_2504_08769.bivariate_ett_second_central_moment_eq`.
* `Papers.arxiv_2504_08769.mvMgf`, `Papers.arxiv_2504_08769.mvMgf_smul_single_eq_mgf`,
  `Papers.arxiv_2504_08769.analyticOnNhd_mvMgf`, `Papers.arxiv_2504_08769.contDiffOn_mvMgf`,
  `Papers.arxiv_2504_08769.coordinateDeriv_mvMgf_eq`,
  `Papers.arxiv_2504_08769.multiIndexPartial_mvMgf_zero_eq_jointMoment`.

## Source correspondence

From `main.tex` (`arXiv:2504.08769v1`):

* Lines 225, 251, 281, 301: `mvMgf`, `integrable_exp_mul_norm_of_ae_mem_Icc`,
  `multiIndexPartial_mvMgf_zero_eq_jointMoment`.
* Lines 366–384: `ettPolyVariation`, `ettPolyPowCoeff`, `ettPolyVariation_pow_eq_sum`,
  `centralSecondMoment_ettPolyVariation_eq`, `bivariate_ett_expansion` (with corrected mixed
  partial `\partial^2 x_e / (\partial x_0 \partial \theta)` from
  `MultiIndexTaylor.mvTaylorPoly_two_bivariate_sub`), `bivariate_ett_second_central_moment_eq`,
  `centralSecondMoment_ettPolyVariation_eq_mvMgf`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Nat InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2504_08769

/-! ### 1. Multivariate Joint Raw Moments and Polynomial Perturbation Models -/

section JointMoments

/-- Multivariate raw joint moment `E[Z^α] = ∫ ω, multiIndexMonomial (Z ω) α ∂μ`. -/
noncomputable def jointMoment {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) (Z : Ω → TauCeti.CoordinateSpace d) (α : Fin d → ℕ) : ℝ :=
  ∫ ω, multiIndexMonomial (Z ω) α ∂μ

lemma jointMoment_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) (Z : Ω → TauCeti.CoordinateSpace d) (α : Fin d → ℕ) :
    jointMoment μ Z α = ∫ ω, multiIndexMonomial (Z ω) α ∂μ := by rw [jointMoment]

lemma jointMoment_zero' {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) (Z : Ω → TauCeti.CoordinateSpace d) :
    jointMoment μ Z 0 = μ.real Set.univ := by simp [jointMoment_def]

@[simp, grind =] lemma jointMoment_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (Z : Ω → TauCeti.CoordinateSpace d) : jointMoment μ Z 0 = 1 := by simp [jointMoment_def]

@[simp, grind =] lemma jointMoment_single {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) (Z : Ω → TauCeti.CoordinateSpace d) (i : Fin d) (k : ℕ) :
    jointMoment μ Z (Pi.single i k) = ∫ ω, (Z ω i) ^ k ∂μ := by simp [jointMoment_def]

/-- Any multivariate monomial composed with an `AEMeasurable` coordinate vector is
`AEStronglyMeasurable`. -/
lemma aestronglyMeasurable_multiIndexMonomial {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} {Z : Ω → TauCeti.CoordinateSpace d}
    (hZ : AEMeasurable Z μ) (α : Fin d → ℕ) :
    AEStronglyMeasurable (fun ω ↦ multiIndexMonomial (Z ω) α) μ :=
  ((contDiff_multiIndexMonomial (k := 0) α).continuous.measurable.comp_aemeasurable
    hZ).aestronglyMeasurable

/-- Monomial integrability under exact-degree norm-power integrability. -/
theorem integrable_multiIndexMonomial_of_norm_pow_deg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} {Z : Ω → TauCeti.CoordinateSpace d}
    (hZ : AEMeasurable Z μ) (α : Fin d → ℕ)
    (hpow : MeasureTheory.Integrable (fun ω ↦ ‖Z ω‖ ^ multiIndexDeg α) μ) :
    MeasureTheory.Integrable (fun ω ↦ multiIndexMonomial (Z ω) α) μ :=
  hpow.mono' (aestronglyMeasurable_multiIndexMonomial hZ α) <| ae_of_all _ fun ω ↦ by
    simpa only [Real.norm_eq_abs] using abs_multiIndexMonomial_le (Z ω) α

/-- Monomial integrability on a finite measure space from `m`-th norm-power integrability. -/
theorem integrable_multiIndexMonomial_of_norm_pow {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    {Z : Ω → TauCeti.CoordinateSpace d} (hZ : AEMeasurable Z μ) {m : ℕ}
    (hm : MeasureTheory.Integrable (fun ω ↦ ‖Z ω‖ ^ m) μ)
    (α : Fin d → ℕ) (hα : multiIndexDeg α ≤ m) :
    MeasureTheory.Integrable (fun ω ↦ multiIndexMonomial (Z ω) α) μ := by
  refine ((integrable_const (1 : ℝ)).add hm).mono'
    (aestronglyMeasurable_multiIndexMonomial hZ α) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; refine (abs_multiIndexMonomial_le (Z ω) α).trans ?_
  rcases le_total ‖Z ω‖ 1 with hle | hge
  · exact (pow_le_one₀ (norm_nonneg _) hle).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ hge hα).trans (le_add_of_nonneg_left zero_le_one)

/-- Monomial integrability on a finite measure space for a.e.-bounded random vectors. -/
theorem integrable_multiIndexMonomial_of_ae_norm_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    {Z : Ω → TauCeti.CoordinateSpace d} (hZ : AEMeasurable Z μ) {R : ℝ}
    (hR : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ R) (α : Fin d → ℕ) :
    MeasureTheory.Integrable (fun ω ↦ multiIndexMonomial (Z ω) α) μ := by
  refine (integrable_const ((max R 0) ^ multiIndexDeg α)).mono'
    (aestronglyMeasurable_multiIndexMonomial hZ α) ?_
  filter_upwards [hR] with ω hω
  rw [Real.norm_eq_abs]
  exact (abs_multiIndexMonomial_le (Z ω) α).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hω.trans (le_max_left R 0)) _)

private lemma norm_pow_mul_exp_le_of_lt {m : ℕ} {r R x : ℝ} (hx : 0 ≤ x) (hr : r < R) :
    x ^ m * Real.exp (r * x) ≤ ((m : ℝ) / (R - r)) ^ m * Real.exp (R * x) := by
  have hδ : 0 < R - r := sub_pos.mpr hr
  have hbound : x ^ m ≤ ((m : ℝ) / (R - r)) ^ m * Real.exp ((R - r) * x) := by
    simpa only [abs_of_nonneg hx, abs_of_pos hδ, Real.rpow_natCast] using
      ProbabilityTheory.rpow_abs_le_mul_exp_abs x (p := (m : ℝ)) (Nat.cast_nonneg m) hδ.ne'
  refine (mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, ← add_mul, sub_add_cancel]

/-- Exponential integrability of `Real.exp (r * ‖Z ω‖)` for `0 < r` implies finite `‖Z ω‖^m`. -/
theorem integrable_norm_pow_of_integrable_exp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} {Z : Ω → TauCeti.CoordinateSpace d}
    (hZ : AEMeasurable Z μ) {r : ℝ} (hr : 0 < r)
    (hexp : MeasureTheory.Integrable (fun ω ↦ Real.exp (r * ‖Z ω‖)) μ) (m : ℕ) :
    MeasureTheory.Integrable (fun ω ↦ ‖Z ω‖ ^ m) μ := by
  refine (hexp.const_mul (((m : ℝ) / r) ^ m)).mono'
    ((continuous_norm.pow m).measurable.comp_aemeasurable hZ).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]
  simpa using norm_pow_mul_exp_le_of_lt (m := m) (r := 0) (R := r) (norm_nonneg (Z ω)) hr

/-- Exponential integrability of `Real.exp (r * ‖Z ω‖)` for `0 < r` implies integrability of every
multivariate monomial `multiIndexMonomial (Z ω) α`. -/
theorem integrable_multiIndexMonomial_of_integrable_exp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} {Z : Ω → TauCeti.CoordinateSpace d}
    (hZ : AEMeasurable Z μ) {r : ℝ} (hr : 0 < r)
    (hexp : MeasureTheory.Integrable (fun ω ↦ Real.exp (r * ‖Z ω‖)) μ) (α : Fin d → ℕ) :
    MeasureTheory.Integrable (fun ω ↦ multiIndexMonomial (Z ω) α) μ :=
  integrable_multiIndexMonomial_of_norm_pow_deg hZ α
    (integrable_norm_pow_of_integrable_exp hZ hr hexp (multiIndexDeg α))

/-- Zero-constant-term order-`k` polynomial perturbation model `∑_{1 ≤ |α| ≤ k} c α * δz^α`. -/
noncomputable def ettPolyVariation {d : ℕ} (k : ℕ) (c : (Fin d → ℕ) → ℝ)
    (δz : TauCeti.CoordinateSpace d) : ℝ :=
  ∑ α ∈ ettMultiIndexSet d k, c α * multiIndexMonomial δz α

lemma ettPolyVariation_def {d : ℕ} (k : ℕ) (c : (Fin d → ℕ) → ℝ)
    (δz : TauCeti.CoordinateSpace d) :
    ettPolyVariation k c δz = ∑ α ∈ ettMultiIndexSet d k, c α * multiIndexMonomial δz α := by
  rw [ettPolyVariation]

@[simp, grind =] lemma ettPolyVariation_zero_order {d : ℕ} (c : (Fin d → ℕ) → ℝ)
    (δz : TauCeti.CoordinateSpace d) : ettPolyVariation 0 c δz = 0 := by
  simp [ettPolyVariation_def, ettMultiIndexSet_def]

@[simp, grind =] lemma ettPolyVariation_at_zero {d : ℕ} (k : ℕ) (c : (Fin d → ℕ) → ℝ) :
    ettPolyVariation k c 0 = 0 := by
  rw [ettPolyVariation_def]; refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hne : α ≠ 0 := fun h0 ↦ zero_notMem_ettMultiIndexSet d k (h0 ▸ hα)
  rw [multiIndexMonomial_zero_left, ite_eq_right hne, mul_zero]

/-- `mvTaylorPoly k F_j z₀ δz - F_j z₀` equals `ettPolyVariation` on Taylor coefficients. -/
theorem mvTaylorPoly_sub_eq_ettPolyVariation {d : ℕ} (k : ℕ)
    (F_j : TauCeti.CoordinateSpace d → ℝ) (z₀ δz : TauCeti.CoordinateSpace d) :
    mvTaylorPoly k F_j z₀ δz - F_j z₀ =
      ettPolyVariation k (fun α ↦ mvTaylorCoeff α F_j z₀) δz := by
  rw [mvTaylorPoly_def, ettPolyVariation_def]; ring

/-- Every `ettPolyVariation k c` is smooth of arbitrary order `m`. -/
theorem contDiff_ettPolyVariation {d : ℕ} {m : WithTop ℕ∞} (k : ℕ) (c : (Fin d → ℕ) → ℝ) :
    ContDiff ℝ m (ettPolyVariation k c) := by
  rw [show ettPolyVariation k c =
      fun δz ↦ ∑ α ∈ ettMultiIndexSet d k, c α * multiIndexMonomial δz α from
    funext fun δz ↦ ettPolyVariation_def k c δz]
  exact ContDiff.sum fun α _ ↦ contDiff_const.mul (contDiff_multiIndexMonomial α)

/-- Integrability of `ettPolyVariation k c (Z ω)` from degree `1 ≤ |α| ≤ k` monomials. -/
theorem integrable_ettPolyVariation {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} (k : ℕ) (c : (Fin d → ℕ) → ℝ)
    {Z : Ω → TauCeti.CoordinateSpace d}
    (hInt : ∀ α ∈ ettMultiIndexSet d k,
      MeasureTheory.Integrable (fun ω ↦ multiIndexMonomial (Z ω) α) μ) :
    MeasureTheory.Integrable (fun ω ↦ ettPolyVariation k c (Z ω)) μ := by
  rw [show (fun ω ↦ ettPolyVariation k c (Z ω)) =
      fun ω ↦ ∑ α ∈ ettMultiIndexSet d k, c α * multiIndexMonomial (Z ω) α from
    funext fun ω ↦ ettPolyVariation_def k c (Z ω)]
  exact integrable_finsetSum _ fun α hα ↦ (hInt α hα).const_mul (c α)

/-- Exact first-moment propagation: `E[ettPolyVariation k c Z] = ∑_{1 ≤ |α| ≤ k} c α * E[Z^α]`. -/
theorem integral_ettPolyVariation_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} (k : ℕ) (c : (Fin d → ℕ) → ℝ)
    {Z : Ω → TauCeti.CoordinateSpace d}
    (hInt : ∀ α ∈ ettMultiIndexSet d k,
      MeasureTheory.Integrable (fun ω ↦ multiIndexMonomial (Z ω) α) μ) :
    ∫ ω, ettPolyVariation k c (Z ω) ∂μ =
      ∑ α ∈ ettMultiIndexSet d k, c α * jointMoment μ Z α := by
  simp_rw [ettPolyVariation_def]
  rw [integral_finsetSum _ fun α hα ↦ (hInt α hα).const_mul (c α)]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [integral_const_mul, jointMoment_def]

end JointMoments

/-! ### 2. Cauchy Multi-Index Convolution and Arbitrary-Order Moment Propagation -/

section CauchyConvolution

/-- Finite set of all multi-indices `γ : Fin d → ℕ` with total degree `lo ≤ |γ| ≤ hi`. -/
def multiIndexRangeSet (d lo hi : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.Icc lo hi).biUnion (multiIndexExactSet d)

lemma multiIndexRangeSet_def (d lo hi : ℕ) :
    multiIndexRangeSet d lo hi = (Finset.Icc lo hi).biUnion (multiIndexExactSet d) := by
  rw [multiIndexRangeSet]

@[simp, grind =] lemma mem_multiIndexRangeSet {d lo hi : ℕ} {γ : Fin d → ℕ} :
    γ ∈ multiIndexRangeSet d lo hi ↔ lo ≤ multiIndexDeg γ ∧ multiIndexDeg γ ≤ hi := by
  simp [multiIndexRangeSet_def]

lemma multiIndexRangeSet_zero_zero (d : ℕ) :
    multiIndexRangeSet d 0 0 = {(0 : Fin d → ℕ)} := by ext γ; simp [multiIndexDeg_eq_zero_iff]

lemma multiIndexRangeSet_one (d k : ℕ) :
    multiIndexRangeSet d 1 k = ettMultiIndexSet d k := by ext γ; simp

/-- Recursive `r`-fold Cauchy multi-index convolution coefficients of `ettPolyVariation k c`,
depending solely on the ETT coefficients `c`. -/
noncomputable def ettPolyPowCoeff (d k : ℕ) (c : (Fin d → ℕ) → ℝ) : ℕ → (Fin d → ℕ) → ℝ
  | 0, γ => if γ = 0 then 1 else 0
  | r + 1, γ =>
      ∑ p ∈ (ettMultiIndexSet d k ×ˢ multiIndexRangeSet d r (r * k)).filter
          (fun p ↦ p.1 + p.2 = γ),
        c p.1 * ettPolyPowCoeff d k c r p.2

@[simp, grind =] lemma ettPolyPowCoeff_zero (d k : ℕ) (c : (Fin d → ℕ) → ℝ) (γ : Fin d → ℕ) :
    ettPolyPowCoeff d k c 0 γ = if γ = 0 then 1 else 0 := by rw [ettPolyPowCoeff]

lemma ettPolyPowCoeff_succ (d k : ℕ) (c : (Fin d → ℕ) → ℝ) (r : ℕ) (γ : Fin d → ℕ) :
    ettPolyPowCoeff d k c (r + 1) γ =
      ∑ p ∈ (ettMultiIndexSet d k ×ˢ multiIndexRangeSet d r (r * k)).filter
          (fun p ↦ p.1 + p.2 = γ),
        c p.1 * ettPolyPowCoeff d k c r p.2 := by rw [ettPolyPowCoeff]

lemma ettPolyPowCoeff_one (d k : ℕ) (c : (Fin d → ℕ) → ℝ) (γ : Fin d → ℕ) :
    ettPolyPowCoeff d k c 1 γ = if γ ∈ ettMultiIndexSet d k then c γ else 0 := by
  rw [ettPolyPowCoeff_succ, Nat.zero_mul, multiIndexRangeSet_zero_zero]
  by_cases hγ : γ ∈ ettMultiIndexSet d k
  · have hfilt : ((ettMultiIndexSet d k ×ˢ {(0 : Fin d → ℕ)}).filter
        (fun p ↦ p.1 + p.2 = γ)) = {(γ, (0 : Fin d → ℕ))} := by
      ext ⟨α, β⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨⟨_, hβ⟩, hsum⟩ ↦ ⟨by rwa [hβ, add_zero] at hsum, hβ⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1 ▸ hγ, h2⟩, by rw [h1, h2, add_zero]⟩⟩
    rw [ite_eq_left hγ, hfilt, Finset.sum_singleton, ettPolyPowCoeff_zero]; simp
  · have hfilt : ((ettMultiIndexSet d k ×ˢ {(0 : Fin d → ℕ)}).filter
        (fun p ↦ p.1 + p.2 = γ)) = ∅ := by
      ext ⟨α, β⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hα, hβ⟩ hsum; rw [hβ, add_zero] at hsum; exact hγ (hsum ▸ hα)
    rw [ite_eq_right hγ, hfilt, Finset.sum_empty]

/-- Exact algebraic `r`-th power expansion of `ettPolyVariation k c δz` via Cauchy convolution. -/
theorem ettPolyVariation_pow_eq_sum {d : ℕ} (k : ℕ) (c : (Fin d → ℕ) → ℝ)
    (r : ℕ) (δz : TauCeti.CoordinateSpace d) :
    (ettPolyVariation k c δz) ^ r =
      ∑ γ ∈ multiIndexRangeSet d r (r * k),
        ettPolyPowCoeff d k c r γ * multiIndexMonomial δz γ := by
  induction r with
  | zero =>
    rw [pow_zero, Nat.zero_mul, multiIndexRangeSet_zero_zero, Finset.sum_singleton,
      ettPolyPowCoeff_zero, ite_eq_left rfl, one_mul, multiIndexMonomial_zero_right]
  | succ r ih =>
    rw [pow_succ', ih, ettPolyVariation_def, Finset.sum_mul_sum, ← Finset.sum_product']
    have hmaps : ∀ p ∈ ettMultiIndexSet d k ×ˢ multiIndexRangeSet d r (r * k),
        p.1 + p.2 ∈ multiIndexRangeSet d (r + 1) ((r + 1) * k) := fun p hp ↦ by
      rw [Finset.mem_product, mem_ettMultiIndexSet, mem_multiIndexRangeSet] at hp
      rw [mem_multiIndexRangeSet, multiIndexDeg_add]
      exact ⟨by omega, (Nat.add_le_add hp.1.2 hp.2.2).trans_eq (by ring)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [ettPolyPowCoeff_succ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [← (Finset.mem_filter.mp hp).2, multiIndexMonomial_add]; ring

/-- Integrability of `(ettPolyVariation k c (Z ω)) ^ r` under degree `r ≤ |γ| ≤ r * k`. -/
theorem integrable_ettPolyVariation_pow {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} (k r : ℕ) (c : (Fin d → ℕ) → ℝ)
    {Z : Ω → TauCeti.CoordinateSpace d}
    (hInt : ∀ γ ∈ multiIndexRangeSet d r (r * k),
      MeasureTheory.Integrable (fun ω ↦ multiIndexMonomial (Z ω) γ) μ) :
    MeasureTheory.Integrable (fun ω ↦ (ettPolyVariation k c (Z ω)) ^ r) μ := by
  rw [show (fun ω ↦ (ettPolyVariation k c (Z ω)) ^ r) =
      fun ω ↦ ∑ γ ∈ multiIndexRangeSet d r (r * k),
        ettPolyPowCoeff d k c r γ * multiIndexMonomial (Z ω) γ from
    funext fun ω ↦ ettPolyVariation_pow_eq_sum k c r (Z ω)]
  exact integrable_finsetSum _ fun γ hγ ↦ (hInt γ hγ).const_mul (ettPolyPowCoeff d k c r γ)

/-- Exact `r`-th raw moment propagation through an order-`k` ETT polynomial variation. -/
theorem integral_ettPolyVariation_pow_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} (k r : ℕ) (c : (Fin d → ℕ) → ℝ)
    {Z : Ω → TauCeti.CoordinateSpace d}
    (hInt : ∀ γ ∈ multiIndexRangeSet d r (r * k),
      MeasureTheory.Integrable (fun ω ↦ multiIndexMonomial (Z ω) γ) μ) :
    ∫ ω, (ettPolyVariation k c (Z ω)) ^ r ∂μ =
      ∑ γ ∈ multiIndexRangeSet d r (r * k),
        ettPolyPowCoeff d k c r γ * jointMoment μ Z γ := by
  simp_rw [ettPolyVariation_pow_eq_sum]
  rw [integral_finsetSum _ fun γ hγ ↦ (hInt γ hγ).const_mul (ettPolyPowCoeff d k c r γ)]
  exact Finset.sum_congr rfl fun γ _ ↦ by rw [integral_const_mul, jointMoment_def]

/-- Exact `r`-th raw moment propagation from finite `(r * k)`-th norm-moment integrability. -/
theorem integral_ettPolyVariation_pow_eq_of_norm_pow {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ] (k r : ℕ)
    (c : (Fin d → ℕ) → ℝ) {Z : Ω → TauCeti.CoordinateSpace d} (hZ : AEMeasurable Z μ)
    (hm : MeasureTheory.Integrable (fun ω ↦ ‖Z ω‖ ^ (r * k)) μ) :
    ∫ ω, (ettPolyVariation k c (Z ω)) ^ r ∂μ =
      ∑ γ ∈ multiIndexRangeSet d r (r * k),
        ettPolyPowCoeff d k c r γ * jointMoment μ Z γ :=
  integral_ettPolyVariation_pow_eq k r c fun γ hγ ↦
    integrable_multiIndexMonomial_of_norm_pow hZ hm γ (mem_multiIndexRangeSet.mp hγ).2

/-- Central second moment `m₂(Y) = E[(Y - E[Y])^2]` of a scalar random variable `Y`. -/
noncomputable def centralSecondMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (Y : Ω → ℝ) : ℝ :=
  ∫ ω, (Y ω - ∫ ω', Y ω' ∂μ) ^ 2 ∂μ

lemma centralSecondMoment_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (Y : Ω → ℝ) :
    centralSecondMoment μ Y = ∫ ω, (Y ω - ∫ ω', Y ω' ∂μ) ^ 2 ∂μ := by rw [centralSecondMoment]

/-- Bridge between `centralSecondMoment` and Mathlib's `ProbabilityTheory.variance`. -/
lemma centralSecondMoment_eq_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    centralSecondMoment μ Y = ProbabilityTheory.variance Y μ := by
  rw [centralSecondMoment_def, ProbabilityTheory.variance_eq_integral hY]

/-- Variance decomposition `E[(Y - E[Y])^2] = E[Y^2] - (E[Y])^2` on any probability space. -/
theorem centralSecondMoment_eq_sq_sub_sq_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY1 : MeasureTheory.Integrable Y μ)
    (hY2 : MeasureTheory.Integrable (fun ω ↦ Y ω ^ 2) μ) :
    centralSecondMoment μ Y = (∫ ω, Y ω ^ 2 ∂μ) - (∫ ω, Y ω ∂μ) ^ 2 := by
  rw [centralSecondMoment_def]; set m : ℝ := ∫ ω', Y ω' ∂μ
  have hsub : (fun ω ↦ (Y ω - m) ^ 2) = fun ω ↦ (Y ω ^ 2 - (2 * m) * Y ω) + m ^ 2 := by
    ext ω; ring
  rw [hsub, integral_add (f := fun ω ↦ Y ω ^ 2 - (2 * m) * Y ω) (g := fun _ ↦ m ^ 2)
    (hY2.sub (hY1.const_mul (2 * m))) (integrable_const (m ^ 2)),
    integral_sub hY2 (hY1.const_mul (2 * m)), integral_const_mul, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]; ring

/-- Exact central second moment (`m₂`) propagation through an order-`k` ETT variation. -/
theorem centralSecondMoment_ettPolyVariation_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] (k : ℕ)
    (c : (Fin d → ℕ) → ℝ) {Z : Ω → TauCeti.CoordinateSpace d}
    (hInt : ∀ α ∈ ettMultiIndexSet d (2 * k),
      MeasureTheory.Integrable (fun ω ↦ multiIndexMonomial (Z ω) α) μ) :
    centralSecondMoment μ (fun ω ↦ ettPolyVariation k c (Z ω)) =
      (∑ γ ∈ multiIndexRangeSet d 2 (2 * k),
        ettPolyPowCoeff d k c 2 γ * jointMoment μ Z γ) -
      (∑ α ∈ ettMultiIndexSet d k, c α * jointMoment μ Z α) ^ 2 := by
  have hInt1 : ∀ α ∈ ettMultiIndexSet d k, Integrable (fun ω ↦ multiIndexMonomial (Z ω) α) μ :=
    fun α hα ↦ hInt α (mem_ettMultiIndexSet.mpr
      ⟨(mem_ettMultiIndexSet.mp hα).1, (mem_ettMultiIndexSet.mp hα).2.trans (by omega)⟩)
  have hInt2 : ∀ γ ∈ multiIndexRangeSet d 2 (2 * k),
      Integrable (fun ω ↦ multiIndexMonomial (Z ω) γ) μ := fun γ hγ ↦
    hInt γ (mem_ettMultiIndexSet.mpr ⟨by have := (mem_multiIndexRangeSet.mp hγ).1; omega,
      (mem_multiIndexRangeSet.mp hγ).2⟩)
  rw [centralSecondMoment_eq_sq_sub_sq_mean μ (integrable_ettPolyVariation k c hInt1)
    (integrable_ettPolyVariation_pow k 2 c hInt2),
    integral_ettPolyVariation_pow_eq k 2 c hInt2, integral_ettPolyVariation_eq k c hInt1]

/-- Exact central second moment (`m₂`) propagation from `(2 * k)`-th norm-moment integrability. -/
theorem centralSecondMoment_ettPolyVariation_eq_of_norm_pow {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] (k : ℕ)
    (c : (Fin d → ℕ) → ℝ) {Z : Ω → TauCeti.CoordinateSpace d} (hZ : AEMeasurable Z μ)
    (hm : MeasureTheory.Integrable (fun ω ↦ ‖Z ω‖ ^ (2 * k)) μ) :
    centralSecondMoment μ (fun ω ↦ ettPolyVariation k c (Z ω)) =
      (∑ γ ∈ multiIndexRangeSet d 2 (2 * k),
        ettPolyPowCoeff d k c 2 γ * jointMoment μ Z γ) -
      (∑ α ∈ ettMultiIndexSet d k, c α * jointMoment μ Z α) ^ 2 :=
  centralSecondMoment_ettPolyVariation_eq k c fun α hα ↦
    integrable_multiIndexMonomial_of_norm_pow hZ hm α (mem_ettMultiIndexSet.mp hα).2

end CauchyConvolution

/-! ### 3. Explicit Bivariate (`n = 1, |θ| = 1`) Second-Order ETT Moment Propagation -/

section BivariateSecondOrder

/-- Finite set of exponent pairs `(a, b) : ℕ × ℕ` with total degree `2 ≤ a + b ≤ 4`. -/
def bivariateDeg2To4Set : Finset (ℕ × ℕ) :=
  (Finset.range 5 ×ˢ Finset.range 5).filter fun ab ↦ 2 ≤ ab.1 + ab.2 ∧ ab.1 + ab.2 ≤ 4

lemma bivariateDeg2To4Set_def :
    bivariateDeg2To4Set =
      (Finset.range 5 ×ˢ Finset.range 5).filter fun ab ↦ 2 ≤ ab.1 + ab.2 ∧ ab.1 + ab.2 ≤ 4 := by
  rw [bivariateDeg2To4Set]

@[simp, grind =] lemma mem_bivariateDeg2To4Set {ab : ℕ × ℕ} :
    ab ∈ bivariateDeg2To4Set ↔ 2 ≤ ab.1 + ab.2 ∧ ab.1 + ab.2 ≤ 4 := by
  rw [bivariateDeg2To4Set_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_range]; omega

private lemma bivariateDeg2To4Set_eq_explicit :
    bivariateDeg2To4Set =
      {(2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3),
       (4, 0), (3, 1), (2, 2), (1, 3), (0, 4)} := by decide

/-- Explicit coefficients `a_{ab}` of the squared bivariate quadratic polynomial
`(c10 * u + c01 * v + c20 * u^2 + c11 * u * v + c02 * v^2)^2`. -/
def bivariateSqCoeff (c10 c01 c20 c11 c02 : ℝ) (ab : ℕ × ℕ) : ℝ :=
  if ab = (2, 0) then c10 ^ 2 else if ab = (1, 1) then 2 * c10 * c01
  else if ab = (0, 2) then c01 ^ 2 else if ab = (3, 0) then 2 * c10 * c20
  else if ab = (2, 1) then 2 * c10 * c11 + 2 * c01 * c20
  else if ab = (1, 2) then 2 * c10 * c02 + 2 * c01 * c11
  else if ab = (0, 3) then 2 * c01 * c02 else if ab = (4, 0) then c20 ^ 2
  else if ab = (3, 1) then 2 * c20 * c11 else if ab = (2, 2) then c11 ^ 2 + 2 * c20 * c02
  else if ab = (1, 3) then 2 * c11 * c02 else if ab = (0, 4) then c02 ^ 2 else 0

lemma bivariateSqCoeff_def (c10 c01 c20 c11 c02 : ℝ) (ab : ℕ × ℕ) :
    bivariateSqCoeff c10 c01 c20 c11 c02 ab =
      if ab = (2, 0) then c10 ^ 2 else if ab = (1, 1) then 2 * c10 * c01
      else if ab = (0, 2) then c01 ^ 2 else if ab = (3, 0) then 2 * c10 * c20
      else if ab = (2, 1) then 2 * c10 * c11 + 2 * c01 * c20
      else if ab = (1, 2) then 2 * c10 * c02 + 2 * c01 * c11
      else if ab = (0, 3) then 2 * c01 * c02 else if ab = (4, 0) then c20 ^ 2
      else if ab = (3, 1) then 2 * c20 * c11 else if ab = (2, 2) then c11 ^ 2 + 2 * c20 * c02
      else if ab = (1, 3) then 2 * c11 * c02 else if ab = (0, 4) then c02 ^ 2 else 0 := by
  rw [bivariateSqCoeff]

/-- Exact algebraic identity expanding the square of the 5-term bivariate quadratic polynomial. -/
theorem bivariate_poly_sq_eq (c10 c01 c20 c11 c02 u v : ℝ) :
    (c10 * u + c01 * v + c20 * u ^ 2 + c11 * (u * v) + c02 * v ^ 2) ^ 2 =
      ∑ ab ∈ bivariateDeg2To4Set,
        bivariateSqCoeff c10 c01 c20 c11 c02 ab * u ^ ab.1 * v ^ ab.2 := by
  rw [bivariateDeg2To4Set_eq_explicit, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]; simp [bivariateSqCoeff_def]; ring

/-- Identification of the 2-fold Cauchy convolution coefficients with `bivariateSqCoeff`. -/
theorem ettPolyPowCoeff_bivariate_two_eq (c : (Fin 2 → ℕ) → ℝ)
    {ab : ℕ × ℕ} (hab : ab ∈ bivariateDeg2To4Set) :
    ettPolyPowCoeff 2 2 c 2 ![ab.1, ab.2] =
      bivariateSqCoeff (c ![1, 0]) (c ![0, 1]) (c ![2, 0]) (c ![1, 1]) (c ![0, 2]) ab := by
  have hpoly : ∀ δz : TauCeti.CoordinateSpace 2,
      ∑ γ ∈ multiIndexRangeSet 2 2 4, ettPolyPowCoeff 2 2 c 2 γ * multiIndexMonomial δz γ =
      ∑ γ ∈ multiIndexRangeSet 2 2 4, bivariateSqCoeff (c ![1, 0]) (c ![0, 1])
        (c ![2, 0]) (c ![1, 1]) (c ![0, 2]) (γ 0, γ 1) * multiIndexMonomial δz γ := by
    intro δz
    have hett_eq : ettMultiIndexSet 2 2 = {![1, 0], ![0, 1], ![2, 0], ![1, 1], ![0, 2]} := by
      ext α; simp only [mem_ettMultiIndexSet, multiIndexDeg_def, Fin.sum_univ_two,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hlo, hhi⟩
        have h0 : α 0 ≤ 2 := by omega
        have h1 : α 1 ≤ 2 := by omega
        interval_cases hα0 : α 0 <;> interval_cases hα1 : α 1 <;>
          simp_all [funext_iff, Fin.forall_fin_two]
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide
    have hvar : ettPolyVariation 2 c δz = c ![1, 0] * δz 0 + c ![0, 1] * δz 1 +
        c ![2, 0] * (δz 0) ^ 2 + c ![1, 1] * (δz 0 * δz 1) + c ![0, 2] * (δz 1) ^ 2 := by
      rw [ettPolyVariation_def, hett_eq, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      simp only [multiIndexMonomial_def, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, pow_one, pow_zero, mul_one, one_mul]; ring
    have hpow := ettPolyVariation_pow_eq_sum 2 c 2 δz
    rw [show 2 * 2 = 4 by norm_num] at hpow; rw [← hpow, hvar, bivariate_poly_sq_eq]; symm
    refine Finset.sum_bij (fun γ _ ↦ (γ 0, γ 1))
      (fun γ hγ ↦ mem_bivariateDeg2To4Set.mpr <| by
        simpa [mem_multiIndexRangeSet, multiIndexDeg_def, Fin.sum_univ_two] using hγ)
      (fun γ₁ _ γ₂ _ heq ↦ by
        ext i; fin_cases i <;> [exact congrArg Prod.fst heq; exact congrArg Prod.snd heq])
      (fun p hp ↦ ⟨![p.1, p.2], by
        simpa [mem_multiIndexRangeSet, multiIndexDeg_def, Fin.sum_univ_two] using
          mem_bivariateDeg2To4Set.mp hp, rfl⟩)
      (fun γ _ ↦ by rw [multiIndexMonomial_def, Fin.prod_univ_two]; ring)
  have hfilt : (multiIndexLeSet 2 4).filter (fun γ ↦ 2 ≤ multiIndexDeg γ) =
      multiIndexRangeSet 2 2 4 := by
    ext γ; simp only [Finset.mem_filter, mem_multiIndexLeSet, mem_multiIndexRangeSet, and_comm]
  have hzero_fn : (fun δz : TauCeti.CoordinateSpace 2 ↦
      ∑ γ ∈ multiIndexLeSet 2 4, (if 2 ≤ multiIndexDeg γ then
        ettPolyPowCoeff 2 2 c 2 γ - bivariateSqCoeff (c ![1, 0]) (c ![0, 1]) (c ![2, 0])
          (c ![1, 1]) (c ![0, 2]) (γ 0, γ 1) else 0) * multiIndexMonomial δz γ) = 0 := by
    ext δz; simp_rw [ite_mul, zero_mul, ← Finset.sum_filter, hfilt, sub_mul,
      Finset.sum_sub_distrib, hpoly δz, sub_self, Pi.zero_apply]
  have hlo : (fun δz : TauCeti.CoordinateSpace 2 ↦
      ∑ γ ∈ multiIndexLeSet 2 4, (if 2 ≤ multiIndexDeg γ then
        ettPolyPowCoeff 2 2 c 2 γ - bivariateSqCoeff (c ![1, 0]) (c ![0, 1]) (c ![2, 0])
          (c ![1, 1]) (c ![0, 2]) (γ 0, γ 1) else 0) * multiIndexMonomial δz γ) =o[𝓝 0]
      fun δz ↦ ‖δz‖ ^ 4 := by rw [hzero_fn]; exact Asymptotics.isLittleO_zero _ _
  have hzero := eq_zero_of_sum_multiIndexLeSet_isLittleO hlo ![ab.1, ab.2]
    (by simpa [mem_multiIndexLeSet, multiIndexDeg_def, Fin.sum_univ_two] using
      (mem_bivariateDeg2To4Set.mp hab).2)
  have hge2 : 2 ≤ multiIndexDeg (![ab.1, ab.2] : Fin 2 → ℕ) := by
    simpa [multiIndexDeg_def, Fin.sum_univ_two] using (mem_bivariateDeg2To4Set.mp hab).1
  rw [ite_eq_left hge2] at hzero; simpa using sub_eq_zero.mp hzero

/-- Exact 5-term second-order ETT expansion for a bivariate (`n = 1, |θ| = 1`) event map. -/
theorem bivariate_ett_expansion {F_scalar : TauCeti.CoordinateSpace 2 → ℝ}
    {x₀ θ : TauCeti.CoordinateSpace 1}
    (hg : ContDiffAt ℝ 2 F_scalar (stateParamEquiv 1 1 (x₀, θ)))
    (δx₀ δθ : TauCeti.CoordinateSpace 1) :
    mvTaylorPoly 2 F_scalar (stateParamEquiv 1 1 (x₀, θ)) (stateParamEquiv 1 1 (δx₀, δθ)) -
        F_scalar (stateParamEquiv 1 1 (x₀, θ)) =
      TauCeti.coordinateDeriv [0] F_scalar (stateParamEquiv 1 1 (x₀, θ)) * δx₀ 0 +
      TauCeti.coordinateDeriv [1] F_scalar (stateParamEquiv 1 1 (x₀, θ)) * δθ 0 +
      (1 / 2 : ℝ) * (TauCeti.coordinateDeriv [0, 0] F_scalar (stateParamEquiv 1 1 (x₀, θ)) *
        (δx₀ 0) ^ 2) +
      TauCeti.coordinateDeriv [0, 1] F_scalar (stateParamEquiv 1 1 (x₀, θ)) * (δx₀ 0 * δθ 0) +
      (1 / 2 : ℝ) * (TauCeti.coordinateDeriv [1, 1] F_scalar (stateParamEquiv 1 1 (x₀, θ)) *
        (δθ 0) ^ 2) := by
  have h := mvTaylorPoly_two_bivariate_sub hg (stateParamEquiv 1 1 (δx₀, δθ))
  have h0 : stateParamEquiv 1 1 (δx₀, δθ) (0 : Fin 2) = δx₀ 0 :=
    stateParamEquiv_apply_castAdd 1 1 δx₀ δθ 0
  have h1 : stateParamEquiv 1 1 (δx₀, δθ) (1 : Fin 2) = δθ 0 :=
    stateParamEquiv_apply_natAdd 1 1 δx₀ δθ 0
  rwa [h0, h1] at h

/-- Degree-`2`-to-`4` polynomial expansion of the squared bivariate second-order ETT variation. -/
theorem bivariate_ett_sq_eq {F_scalar : TauCeti.CoordinateSpace 2 → ℝ}
    {x₀ θ : TauCeti.CoordinateSpace 1}
    (hg : ContDiffAt ℝ 2 F_scalar (stateParamEquiv 1 1 (x₀, θ)))
    (δx₀ δθ : TauCeti.CoordinateSpace 1) :
    (mvTaylorPoly 2 F_scalar (stateParamEquiv 1 1 (x₀, θ)) (stateParamEquiv 1 1 (δx₀, δθ)) -
        F_scalar (stateParamEquiv 1 1 (x₀, θ))) ^ 2 =
      ∑ ab ∈ bivariateDeg2To4Set,
        bivariateSqCoeff
          (TauCeti.coordinateDeriv [0] F_scalar (stateParamEquiv 1 1 (x₀, θ)))
          (TauCeti.coordinateDeriv [1] F_scalar (stateParamEquiv 1 1 (x₀, θ)))
          ((1 / 2 : ℝ) * TauCeti.coordinateDeriv [0, 0] F_scalar (stateParamEquiv 1 1 (x₀, θ)))
          (TauCeti.coordinateDeriv [0, 1] F_scalar (stateParamEquiv 1 1 (x₀, θ)))
          ((1 / 2 : ℝ) * TauCeti.coordinateDeriv [1, 1] F_scalar (stateParamEquiv 1 1 (x₀, θ)))
          ab * (δx₀ 0) ^ ab.1 * (δθ 0) ^ ab.2 := by
  rw [bivariate_ett_expansion hg δx₀ δθ, ← bivariate_poly_sq_eq]; ring

/-- Exact bivariate second-order central moment (`m₂`) propagation formula for `n = 1` state and
`|θ| = 1` parameter perturbations. -/
theorem bivariate_ett_second_central_moment_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {F_scalar : TauCeti.CoordinateSpace 2 → ℝ} {x₀ θ : TauCeti.CoordinateSpace 1}
    (hg : ContDiffAt ℝ 2 F_scalar (stateParamEquiv 1 1 (x₀, θ)))
    (δx₀ δθ : Ω → TauCeti.CoordinateSpace 1)
    (hInt : ∀ a b : ℕ, 1 ≤ a + b → a + b ≤ 4 →
      MeasureTheory.Integrable (fun ω ↦ (δx₀ ω 0) ^ a * (δθ ω 0) ^ b) μ) :
    centralSecondMoment μ
        (fun ω ↦ mvTaylorPoly 2 F_scalar (stateParamEquiv 1 1 (x₀, θ))
          (stateParamEquiv 1 1 (δx₀ ω, δθ ω)) - F_scalar (stateParamEquiv 1 1 (x₀, θ))) =
      (∑ ab ∈ bivariateDeg2To4Set,
        bivariateSqCoeff
          (TauCeti.coordinateDeriv [0] F_scalar (stateParamEquiv 1 1 (x₀, θ)))
          (TauCeti.coordinateDeriv [1] F_scalar (stateParamEquiv 1 1 (x₀, θ)))
          ((1 / 2 : ℝ) * TauCeti.coordinateDeriv [0, 0] F_scalar (stateParamEquiv 1 1 (x₀, θ)))
          (TauCeti.coordinateDeriv [0, 1] F_scalar (stateParamEquiv 1 1 (x₀, θ)))
          ((1 / 2 : ℝ) * TauCeti.coordinateDeriv [1, 1] F_scalar (stateParamEquiv 1 1 (x₀, θ)))
          ab * ∫ ω, (δx₀ ω 0) ^ ab.1 * (δθ ω 0) ^ ab.2 ∂μ) -
      (∫ ω, (mvTaylorPoly 2 F_scalar (stateParamEquiv 1 1 (x₀, θ))
          (stateParamEquiv 1 1 (δx₀ ω, δθ ω)) -
        F_scalar (stateParamEquiv 1 1 (x₀, θ))) ∂μ) ^ 2 := by
  have hInt_xe : MeasureTheory.Integrable (fun ω ↦
      mvTaylorPoly 2 F_scalar (stateParamEquiv 1 1 (x₀, θ)) (stateParamEquiv 1 1 (δx₀ ω, δθ ω)) -
        F_scalar (stateParamEquiv 1 1 (x₀, θ))) μ := by
    simp_rw [bivariate_ett_expansion hg]
    have h10 : Integrable (fun ω ↦ δx₀ ω 0) μ := by simpa using hInt 1 0 (by omega) (by omega)
    have h01 : Integrable (fun ω ↦ δθ ω 0) μ := by simpa using hInt 0 1 (by omega) (by omega)
    have h20 : Integrable (fun ω ↦ (δx₀ ω 0) ^ 2) μ := by simpa using hInt 2 0 (by omega) (by omega)
    have h11 : Integrable (fun ω ↦ δx₀ ω 0 * δθ ω 0) μ := by
      simpa using hInt 1 1 (by omega) (by omega)
    have h02 : Integrable (fun ω ↦ (δθ ω 0) ^ 2) μ := by simpa using hInt 0 2 (by omega) (by omega)
    exact (((((h10.const_mul _).add (h01.const_mul _)).add
      ((h20.const_mul _).const_mul _)).add (h11.const_mul _)).add ((h02.const_mul _).const_mul _))
  have hInt_term : ∀ ab ∈ bivariateDeg2To4Set, MeasureTheory.Integrable (fun ω ↦
      bivariateSqCoeff (TauCeti.coordinateDeriv [0] F_scalar (stateParamEquiv 1 1 (x₀, θ)))
        (TauCeti.coordinateDeriv [1] F_scalar (stateParamEquiv 1 1 (x₀, θ)))
        ((1 / 2 : ℝ) * TauCeti.coordinateDeriv [0, 0] F_scalar (stateParamEquiv 1 1 (x₀, θ)))
        (TauCeti.coordinateDeriv [0, 1] F_scalar (stateParamEquiv 1 1 (x₀, θ)))
        ((1 / 2 : ℝ) * TauCeti.coordinateDeriv [1, 1] F_scalar (stateParamEquiv 1 1 (x₀, θ))) ab *
        (δx₀ ω 0) ^ ab.1 * (δθ ω 0) ^ ab.2) μ := fun ab hab ↦ by
    have hdeg := mem_bivariateDeg2To4Set.mp hab
    simpa only [mul_assoc] using (hInt ab.1 ab.2 (by omega) hdeg.2).const_mul _
  have hInt_xe2 : MeasureTheory.Integrable (fun ω ↦
      (mvTaylorPoly 2 F_scalar (stateParamEquiv 1 1 (x₀, θ)) (stateParamEquiv 1 1 (δx₀ ω, δθ ω)) -
        F_scalar (stateParamEquiv 1 1 (x₀, θ))) ^ 2) μ := by
    simp_rw [bivariate_ett_sq_eq hg]; exact integrable_finsetSum _ hInt_term
  rw [centralSecondMoment_eq_sq_sub_sq_mean μ hInt_xe hInt_xe2]; congr 1
  simp_rw [bivariate_ett_sq_eq hg]; rw [integral_finsetSum _ hInt_term]
  exact Finset.sum_congr rfl fun ab _ ↦ by simp_rw [mul_assoc, integral_const_mul]

/-- Scalar-perturbation specialization of `bivariate_ett_second_central_moment_eq` for
real-valued random perturbations `δx₀, δθ : Ω → ℝ`. -/
theorem bivariate_ett_second_central_moment_real_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {F_scalar : TauCeti.CoordinateSpace 2 → ℝ} {x₀ θ : ℝ}
    (hg : ContDiffAt ℝ 2 F_scalar
      (stateParamEquiv 1 1 (WithLp.toLp 2 (fun _ ↦ x₀), WithLp.toLp 2 (fun _ ↦ θ))))
    (δx₀ δθ : Ω → ℝ)
    (hInt : ∀ a b : ℕ, 1 ≤ a + b → a + b ≤ 4 →
      MeasureTheory.Integrable (fun ω ↦ (δx₀ ω) ^ a * (δθ ω) ^ b) μ) :
    let z₀ := stateParamEquiv 1 1 (WithLp.toLp 2 (fun _ ↦ x₀), WithLp.toLp 2 (fun _ ↦ θ))
    let δx_e : Ω → ℝ := fun ω ↦
      mvTaylorPoly 2 F_scalar z₀
        (stateParamEquiv 1 1 (WithLp.toLp 2 (fun _ ↦ δx₀ ω), WithLp.toLp 2 (fun _ ↦ δθ ω))) -
        F_scalar z₀
    centralSecondMoment μ δx_e =
      (∑ ab ∈ bivariateDeg2To4Set, bivariateSqCoeff
          (TauCeti.coordinateDeriv [0] F_scalar z₀) (TauCeti.coordinateDeriv [1] F_scalar z₀)
          ((1 / 2 : ℝ) * TauCeti.coordinateDeriv [0, 0] F_scalar z₀)
          (TauCeti.coordinateDeriv [0, 1] F_scalar z₀)
          ((1 / 2 : ℝ) * TauCeti.coordinateDeriv [1, 1] F_scalar z₀) ab *
        ∫ ω, (δx₀ ω) ^ ab.1 * (δθ ω) ^ ab.2 ∂μ) - (∫ ω, δx_e ω ∂μ) ^ 2 := by
  have h := bivariate_ett_second_central_moment_eq μ hg
    (fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ δx₀ ω))
    (fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ δθ ω))
    (by simpa [PiLp.toLp_apply] using hInt)
  simpa [PiLp.toLp_apply] using h

end BivariateSecondOrder

/-! ### 4. Multivariate Moment-Generating Function (MGF) and Moment Extraction -/

section MultivariateMGF

/-- Multivariate moment-generating function `M_Z(t) = ∫ ω, exp ⟪t, Z ω⟫_ℝ ∂μ`. -/
noncomputable def mvMgf {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) (Z : Ω → TauCeti.CoordinateSpace d)
    (t : TauCeti.CoordinateSpace d) : ℝ :=
  ∫ ω, Real.exp ⟪t, Z ω⟫_ℝ ∂μ

lemma mvMgf_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) (Z : Ω → TauCeti.CoordinateSpace d)
    (t : TauCeti.CoordinateSpace d) : mvMgf μ Z t = ∫ ω, Real.exp ⟪t, Z ω⟫_ℝ ∂μ := by rw [mvMgf]

lemma mvMgf_zero' {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) (Z : Ω → TauCeti.CoordinateSpace d) :
    mvMgf μ Z 0 = μ.real Set.univ := by simp [mvMgf_def]

@[simp, grind =] lemma mvMgf_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (Z : Ω → TauCeti.CoordinateSpace d) : mvMgf μ Z 0 = 1 := by simp [mvMgf_def]

lemma mvMgf_nonneg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) (Z : Ω → TauCeti.CoordinateSpace d)
    (t : TauCeti.CoordinateSpace d) : 0 ≤ mvMgf μ Z t := by
  rw [mvMgf_def]; exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Along coordinate axis `i : Fin d`, `mvMgf` reduces to `ProbabilityTheory.mgf`. -/
@[simp, grind =] theorem mvMgf_smul_single_eq_mgf {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) (Z : Ω → TauCeti.CoordinateSpace d) (i : Fin d) (s : ℝ) :
    mvMgf μ Z (s • EuclideanSpace.single i 1) = ProbabilityTheory.mgf (fun ω ↦ Z ω i) μ s := by
  rw [mvMgf_def, ProbabilityTheory.mgf]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [inner_smul_left, EuclideanSpace.inner_single_left]

/-- Every a.e.-bounded random vector on a finite measure space satisfies exponential integrability
for all `R : ℝ`. -/
theorem integrable_exp_mul_norm_of_ae_norm_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    {Z : Ω → TauCeti.CoordinateSpace d} (hZ : AEMeasurable Z μ) {B : ℝ}
    (hB : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ B) (R : ℝ) :
    MeasureTheory.Integrable (fun ω ↦ Real.exp (R * ‖Z ω‖)) μ := by
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (R * ‖Z ω‖)) μ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).measurable.comp_aemeasurable
      hZ).aestronglyMeasurable
  refine (integrable_const (Real.exp (|R| * max B 0))).mono' hm ?_
  filter_upwards [hB] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (hω.trans (le_max_left B 0)) (abs_nonneg R))

/-- Every random vector taking values a.e. in a compact coordinate box `∏ i, [a i, b i]` satisfies
exponential moment integrability for all `R : ℝ`. -/
theorem integrable_exp_mul_norm_of_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    {Z : Ω → TauCeti.CoordinateSpace d} (hZ : AEMeasurable Z μ) {a b : Fin d → ℝ}
    (hab : ∀ᵐ ω ∂μ, ∀ i : Fin d, Z ω i ∈ Set.Icc (a i) (b i)) (R : ℝ) :
    MeasureTheory.Integrable (fun ω ↦ Real.exp (R * ‖Z ω‖)) μ := by
  refine integrable_exp_mul_norm_of_ae_norm_le hZ (B := ∑ i : Fin d, max |a i| |b i|) ?_ R
  filter_upwards [hab] with ω hω
  have hle : ∀ i : Fin d, |Z ω i| ≤ max |a i| |b i| := fun i ↦ abs_le.mpr
    ⟨by linarith [(hω i).1, neg_le_abs (a i), le_max_left |a i| |b i|],
     by linarith [(hω i).2, le_abs_self (b i), le_max_right |a i| |b i|]⟩
  calc ‖Z ω‖ = ‖∑ i : Fin d, Z ω i • EuclideanSpace.single i (1 : ℝ)‖ := by
        congr 1; conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (Z ω)]; simp
    _ ≤ ∑ i : Fin d, ‖Z ω i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, |Z ω i| := Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    _ ≤ ∑ i : Fin d, max |a i| |b i| := Finset.sum_le_sum fun i _ ↦ hle i

private noncomputable def mgfSeriesTerm {d : ℕ} (t₀ z : TauCeti.CoordinateSpace d) (n : ℕ) :
    (TauCeti.CoordinateSpace d) [×n]→L[ℝ] ℝ :=
  ((n ! : ℝ)⁻¹ * Real.exp ⟪t₀, z⟫_ℝ) •
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (1 : ℝ)).compContinuousLinearMap
      (fun _ ↦ innerSL ℝ z)

private lemma mgfSeriesTerm_apply {d : ℕ} (t₀ z : TauCeti.CoordinateSpace d) (n : ℕ)
    (v : Fin n → TauCeti.CoordinateSpace d) :
    mgfSeriesTerm t₀ z n v = ((n ! : ℝ)⁻¹ * Real.exp ⟪t₀, z⟫_ℝ) * ∏ j : Fin n, ⟪z, v j⟫_ℝ := by
  simp [mgfSeriesTerm, smul_eq_mul]

private lemma norm_mgfSeriesTerm_le {d : ℕ} (t₀ z : TauCeti.CoordinateSpace d) (n : ℕ) :
    ‖mgfSeriesTerm t₀ z n‖ ≤ (n ! : ℝ)⁻¹ * Real.exp (‖t₀‖ * ‖z‖) * ‖z‖ ^ n := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [mgfSeriesTerm_apply, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), abs_of_pos (Real.exp_pos _),
    Finset.abs_prod]
  have hexp : Real.exp ⟪t₀, z⟫_ℝ ≤ Real.exp (‖t₀‖ * ‖z‖) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_real_inner_le_norm t₀ z))
  have hprod : (∏ j : Fin n, |⟪z, v j⟫_ℝ|) ≤ ‖z‖ ^ n * ∏ j : Fin n, ‖v j‖ := by
    calc (∏ j : Fin n, |⟪z, v j⟫_ℝ|)
        ≤ ∏ j : Fin n, (‖z‖ * ‖v j‖) := by gcongr with j; exact abs_real_inner_le_norm z (v j)
      _ = ‖z‖ ^ n * ∏ j : Fin n, ‖v j‖ := by simp [Finset.prod_mul_distrib, Finset.prod_const]
  calc (n ! : ℝ)⁻¹ * Real.exp ⟪t₀, z⟫_ℝ * ∏ j : Fin n, |⟪z, v j⟫_ℝ|
      ≤ ((n ! : ℝ)⁻¹ * Real.exp (‖t₀‖ * ‖z‖)) * (‖z‖ ^ n * ∏ j : Fin n, ‖v j‖) := by gcongr
    _ = (n ! : ℝ)⁻¹ * Real.exp (‖t₀‖ * ‖z‖) * ‖z‖ ^ n * ∏ j : Fin n, ‖v j‖ := by ring

private lemma continuous_mgfSeriesTerm {d : ℕ} (t₀ : TauCeti.CoordinateSpace d) (n : ℕ) :
    Continuous (fun z : TauCeti.CoordinateSpace d ↦ mgfSeriesTerm t₀ z n) :=
  (continuous_const.mul (Real.continuous_exp.comp (continuous_const.inner continuous_id))).smul
    ((ContinuousMultilinearMap.compContinuousLinearMapLRight
      (E := fun _ : Fin n ↦ TauCeti.CoordinateSpace d)
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (1 : ℝ))).cont.comp
      (continuous_pi fun _ ↦ (innerSL ℝ).continuous))

private lemma integrable_mgf_bound_mul {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} {Z : Ω → TauCeti.CoordinateSpace d}
    (hZ : AEMeasurable Z μ) {R : ℝ}
    (hexp : MeasureTheory.Integrable (fun ω ↦ Real.exp (R * ‖Z ω‖)) μ)
    {t₀ : TauCeti.CoordinateSpace d} (ht₀ : ‖t₀‖ < R) (c : ℝ) (n : ℕ) :
    MeasureTheory.Integrable (fun ω ↦ c * Real.exp (‖t₀‖ * ‖Z ω‖) * ‖Z ω‖ ^ n) μ := by
  have hm : AEStronglyMeasurable (fun ω ↦ c * Real.exp (‖t₀‖ * ‖Z ω‖) * ‖Z ω‖ ^ n) μ :=
    ((by fun_prop : Continuous fun z : TauCeti.CoordinateSpace d ↦
      c * Real.exp (‖t₀‖ * ‖z‖) * ‖z‖ ^ n).comp_aestronglyMeasurable hZ.aestronglyMeasurable)
  refine (hexp.const_mul (|c| * ((n : ℝ) / (R - ‖t₀‖)) ^ n)).mono' hm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (pow_nonneg (norm_nonneg _) n)]
  have hpow := norm_pow_mul_exp_le_of_lt (m := n) (r := ‖t₀‖) (R := R) (norm_nonneg (Z ω)) ht₀
  calc |c| * Real.exp (‖t₀‖ * ‖Z ω‖) * ‖Z ω‖ ^ n
      = |c| * (‖Z ω‖ ^ n * Real.exp (‖t₀‖ * ‖Z ω‖)) := by ring
    _ ≤ |c| * (((n : ℝ) / (R - ‖t₀‖)) ^ n * Real.exp (R * ‖Z ω‖)) :=
        mul_le_mul_of_nonneg_left hpow (abs_nonneg c)
    _ = |c| * ((n : ℝ) / (R - ‖t₀‖)) ^ n * Real.exp (R * ‖Z ω‖) := by ring

private lemma exp_r_mul_exp_inner_le {d : ℕ} {t₀ z : TauCeti.CoordinateSpace d} {r R : ℝ}
    (hlt : ‖t₀‖ + r < R) :
    Real.exp (r * ‖z‖) * Real.exp ⟪t₀, z⟫_ℝ ≤ Real.exp (R * ‖z‖) := by
  have h1 : Real.exp ⟪t₀, z⟫_ℝ ≤ Real.exp (‖t₀‖ * ‖z‖) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_real_inner_le_norm t₀ z))
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← add_mul, add_comm r]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlt.le (norm_nonneg z))

/-- Real analyticity of the multivariate MGF on `Metric.ball 0 R` when `Real.exp (R * ‖Z ω‖)` is
integrable. -/
theorem analyticOnNhd_mvMgf {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} {Z : Ω → TauCeti.CoordinateSpace d}
    (hZ : AEMeasurable Z μ) {R : ℝ}
    (hexp : MeasureTheory.Integrable (fun ω ↦ Real.exp (R * ‖Z ω‖)) μ) :
    AnalyticOnNhd ℝ (mvMgf μ Z) (Metric.ball 0 R) := by
  intro t₀ ht₀; rw [Metric.mem_ball, dist_zero_right] at ht₀
  let r : ℝ := (R - ‖t₀‖) / 2
  have hr_pos : 0 < r := half_pos (sub_pos.mpr ht₀)
  let r_nn : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hlt : ‖t₀‖ + r < R := by simp [r]; linarith
  have hT_int : ∀ n : ℕ, Integrable (fun ω ↦ mgfSeriesTerm t₀ (Z ω) n) μ := fun n ↦
    (integrable_mgf_bound_mul hZ hexp ht₀ (n ! : ℝ)⁻¹ n).mono'
      ((continuous_mgfSeriesTerm t₀ n).comp_aestronglyMeasurable hZ.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ norm_mgfSeriesTerm_le t₀ (Z ω) n)
  let p : FormalMultilinearSeries ℝ (TauCeti.CoordinateSpace d) ℝ :=
    fun n ↦ ∫ ω, mgfSeriesTerm t₀ (Z ω) n ∂μ
  have hsum_norm : Summable fun n ↦ ‖p n‖ * (r_nn : ℝ) ^ n := by
    refine summable_of_sum_range_le (c := ∫ ω, Real.exp (R * ‖Z ω‖) ∂μ) (fun _ ↦ by positivity) ?_
    intro N
    let f_n : ℕ → Ω → ℝ := fun n ω ↦ (n ! : ℝ)⁻¹ * r ^ n * Real.exp (‖t₀‖ * ‖Z ω‖) * ‖Z ω‖ ^ n
    have h_int_n : ∀ n, Integrable (f_n n) μ :=
      fun n ↦ integrable_mgf_bound_mul hZ hexp ht₀ ((n ! : ℝ)⁻¹ * r ^ n) n
    have hterm_le : ∀ n : ℕ, ‖p n‖ * (r_nn : ℝ) ^ n ≤ ∫ ω, f_n n ω ∂μ := fun n ↦ by
      have hnorm : ‖p n‖ ≤ ∫ ω, ((n ! : ℝ)⁻¹ * Real.exp (‖t₀‖ * ‖Z ω‖) * ‖Z ω‖ ^ n) ∂μ :=
        (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_mgf_bound_mul hZ hexp ht₀ (n ! : ℝ)⁻¹ n)
          (ae_of_all _ fun ω ↦ norm_mgfSeriesTerm_le _ _ _))
      refine (mul_le_mul_of_nonneg_right hnorm (pow_nonneg hr_pos.le n)).trans_eq ?_
      rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp [f_n]; ring)
    refine (Finset.sum_le_sum fun n _ ↦ hterm_le n).trans_eq
      (integral_finsetSum _ fun n _ ↦ h_int_n n).symm |>.trans ?_
    refine integral_mono (integrable_finsetSum _ fun n _ ↦ h_int_n n) hexp fun ω ↦ ?_
    have hsum_eq : ∑ n ∈ Finset.range N, f_n n ω =
        (∑ n ∈ Finset.range N, (n ! : ℝ)⁻¹ * (r * ‖Z ω‖) ^ n) * Real.exp (‖t₀‖ * ‖Z ω‖) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp [f_n]; rw [mul_pow]; ring
    have hsum_le : ∑ n ∈ Finset.range N, (n ! : ℝ)⁻¹ * (r * ‖Z ω‖) ^ n ≤ Real.exp (r * ‖Z ω‖) := by
      simpa [div_eq_inv_mul, mul_comm] using
        Real.sum_le_exp_of_nonneg (mul_nonneg hr_pos.le (norm_nonneg (Z ω))) N
    rw [hsum_eq]; refine (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← add_mul, add_comm r]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlt.le (norm_nonneg (Z ω)))
  have hhas : ∀ {y : TauCeti.CoordinateSpace d},
      y ∈ Metric.eball (0 : TauCeti.CoordinateSpace d) (r_nn : ℝ≥0∞) →
      HasSum (fun n : ℕ ↦ p n fun _ : Fin n ↦ y) (mvMgf μ Z (t₀ + y)) := by
    intro y hy; rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] at hy
    have hy_norm : ‖y‖ < r := NNReal.coe_lt_coe.mpr hy
    have h_term_int : ∀ n : ℕ, Integrable
        (fun ω ↦ (n ! : ℝ)⁻¹ * ⟪y, Z ω⟫_ℝ ^ n * Real.exp ⟪t₀, Z ω⟫_ℝ) μ := fun n ↦ by
      refine (integrable_mgf_bound_mul hZ hexp ht₀ ((n ! : ℝ)⁻¹ * r ^ n) n).mono'
        ((by fun_prop : Continuous fun z : TauCeti.CoordinateSpace d ↦
          (n ! : ℝ)⁻¹ * ⟪y, z⟫_ℝ ^ n * Real.exp ⟪t₀, z⟫_ℝ).comp_aestronglyMeasurable
            hZ.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
        abs_pow, abs_of_pos (Real.exp_pos _)]
      have h1 : |⟪y, Z ω⟫_ℝ| ^ n ≤ (r * ‖Z ω‖) ^ n := pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm y (Z ω)).trans
          (mul_le_mul_of_nonneg_right hy_norm.le (norm_nonneg _))) n
      have h2 : Real.exp ⟪t₀, Z ω⟫_ℝ ≤ Real.exp (‖t₀‖ * ‖Z ω‖) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_real_inner_le_norm t₀ (Z ω)))
      exact (by gcongr : (n ! : ℝ)⁻¹ * |⟪y, Z ω⟫_ℝ| ^ n * Real.exp ⟪t₀, Z ω⟫_ℝ ≤
        (n ! : ℝ)⁻¹ * (r * ‖Z ω‖) ^ n * Real.exp (‖t₀‖ * ‖Z ω‖)).trans_eq (by rw [mul_pow]; ring)
    have hp_eval : ∀ n : ℕ, p n (fun _ : Fin n ↦ y) =
        ∫ ω, ((n ! : ℝ)⁻¹ * ⟪y, Z ω⟫_ℝ ^ n * Real.exp ⟪t₀, Z ω⟫_ℝ) ∂μ := fun n ↦ by
      have happ := ContinuousMultilinearMap.integral_apply (hT_int n) (fun _ : Fin n ↦ y)
      change p n (fun _ : Fin n ↦ y) = _ at happ
      rw [happ]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
      rw [mgfSeriesTerm_apply, Finset.prod_const, Finset.card_fin, real_inner_comm (Z ω) y]; ring
    have hs_summable : Summable (fun n : ℕ ↦ p n fun _ : Fin n ↦ y) :=
      Summable.of_norm_bounded hsum_norm fun n ↦
        ((ContinuousMultilinearMap.le_opNorm _ _).trans_eq (by simp [Finset.prod_const])).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg y) hy_norm.le n) (norm_nonneg _))
    rw [hs_summable.hasSum_iff_tendsto_nat]
    have hF_sum : ∀ N : ℕ, ∑ n ∈ Finset.range N, p n (fun _ : Fin n ↦ y) =
        ∫ ω, (∑ n ∈ Finset.range N, (n ! : ℝ)⁻¹ * ⟪y, Z ω⟫_ℝ ^ n * Real.exp ⟪t₀, Z ω⟫_ℝ) ∂μ :=
      fun N ↦ by simp_rw [hp_eval]; exact (integral_finsetSum _ fun n _ ↦ h_term_int n).symm
    simp_rw [hF_sum, mvMgf_def]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ Real.exp (R * ‖Z ω‖))
      (fun N ↦ (by fun_prop : Continuous fun z : TauCeti.CoordinateSpace d ↦
        ∑ n ∈ Finset.range N, (n ! : ℝ)⁻¹ * ⟪y, z⟫_ℝ ^ n *
          Real.exp ⟪t₀, z⟫_ℝ).comp_aestronglyMeasurable hZ.aestronglyMeasurable) hexp ?_ ?_
    · intro N; refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_eq_abs, ← Finset.sum_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hsum_abs : |∑ n ∈ Finset.range N, (n ! : ℝ)⁻¹ * ⟪y, Z ω⟫_ℝ ^ n| ≤
          Real.exp (r * ‖Z ω‖) := by
        calc |∑ n ∈ Finset.range N, (n ! : ℝ)⁻¹ * ⟪y, Z ω⟫_ℝ ^ n|
            ≤ ∑ n ∈ Finset.range N, |(n ! : ℝ)⁻¹ * ⟪y, Z ω⟫_ℝ ^ n| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.range N, (n ! : ℝ)⁻¹ * (r * ‖Z ω‖) ^ n := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), abs_pow]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
                ((abs_real_inner_le_norm y (Z ω)).trans (mul_le_mul_of_nonneg_right hy_norm.le
                  (norm_nonneg _))) n) (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ ≤ Real.exp (r * ‖Z ω‖) := by
              simpa [div_eq_inv_mul, mul_comm] using
                Real.sum_le_exp_of_nonneg (mul_nonneg hr_pos.le (norm_nonneg (Z ω))) N
      exact (mul_le_mul_of_nonneg_right hsum_abs (Real.exp_pos _).le).trans
        (exp_r_mul_exp_inner_le hlt)
    · refine ae_of_all _ fun ω ↦ ?_
      have hexp_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (n ! : ℝ)⁻¹ * ⟪y, Z ω⟫_ℝ ^ n)
          atTop (𝓝 (Real.exp ⟪y, Z ω⟫_ℝ)) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        simpa [div_eq_inv_mul, mul_comm] using
          (NormedSpace.expSeries_div_summable ⟪y, Z ω⟫_ℝ).hasSum.tendsto_sum_nat
      simpa only [Finset.sum_mul, ← Real.exp_add, inner_add_left, add_comm ⟪y, Z ω⟫_ℝ] using
        hexp_sum.mul_const (Real.exp ⟪t₀, Z ω⟫_ℝ)
  exact ⟨p, ⟨r_nn, p.le_radius_of_summable hsum_norm, by exact_mod_cast hr_pos, hhas⟩⟩

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `mvMgf μ Z` on `Metric.ball 0 R`. -/
theorem contDiffOn_mvMgf {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} {Z : Ω → TauCeti.CoordinateSpace d}
    (hZ : AEMeasurable Z μ) {R : ℝ}
    (hexp : MeasureTheory.Integrable (fun ω ↦ Real.exp (R * ‖Z ω‖)) μ) :
    ContDiffOn ℝ ⊤ (mvMgf μ Z) (Metric.ball 0 R) :=
  (analyticOnNhd_mvMgf hZ hexp).contDiffOn_of_completeSpace

/-- Local `C^m` regularity of `mvMgf μ Z` at the origin for every order `m : WithTop ℕ∞`. -/
theorem contDiffAt_mvMgf_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} {Z : Ω → TauCeti.CoordinateSpace d}
    (hZ : AEMeasurable Z μ) {R : ℝ} (hR : 0 < R)
    (hexp : MeasureTheory.Integrable (fun ω ↦ Real.exp (R * ‖Z ω‖)) μ) (m : WithTop ℕ∞) :
    ContDiffAt ℝ m (mvMgf μ Z) 0 :=
  ((contDiffOn_mvMgf hZ hexp).contDiffAt (Metric.ball_mem_nhds 0 hR)).of_le le_top

private lemma abs_list_map_prod_le {d : ℕ} (z : TauCeti.CoordinateSpace d) (l : List (Fin d)) :
    |(l.map fun j ↦ z j).prod| ≤ ‖z‖ ^ l.length := by
  induction l with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, abs_mul]
    exact (mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z j) ih
      (abs_nonneg _) (norm_nonneg z)).trans_eq (by rw [pow_succ'])

private lemma continuous_list_map_prod {d : ℕ} (l : List (Fin d)) :
    Continuous (fun z : TauCeti.CoordinateSpace d ↦ (l.map fun j ↦ z j).prod) := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; exact continuous_const
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons]; exact (EuclideanSpace.proj j).continuous.mul ih

private lemma integrable_list_prod_mul_exp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} {Z : Ω → TauCeti.CoordinateSpace d}
    (hZ : AEMeasurable Z μ) {R : ℝ}
    (hexp : MeasureTheory.Integrable (fun ω ↦ Real.exp (R * ‖Z ω‖)) μ)
    (l : List (Fin d)) {t : TauCeti.CoordinateSpace d} (ht : ‖t‖ < R) :
    MeasureTheory.Integrable (fun ω ↦ (l.map fun j ↦ Z ω j).prod * Real.exp ⟪t, Z ω⟫_ℝ) μ := by
  have hcont : Continuous fun z : TauCeti.CoordinateSpace d ↦
      (l.map fun j ↦ z j).prod * Real.exp ⟪t, z⟫_ℝ :=
    (continuous_list_map_prod l).mul
      (Real.continuous_exp.comp (continuous_const.inner continuous_id))
  refine (hexp.const_mul (((l.length : ℝ) / (R - ‖t‖)) ^ l.length)).mono'
    (hcont.measurable.comp_aemeasurable hZ).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h2 : Real.exp ⟪t, Z ω⟫_ℝ ≤ Real.exp (‖t‖ * ‖Z ω‖) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_real_inner_le_norm t (Z ω)))
  exact (mul_le_mul (abs_list_map_prod_le (Z ω) l) h2 (Real.exp_pos _).le
    (pow_nonneg (norm_nonneg _) _)).trans (norm_pow_mul_exp_le_of_lt (norm_nonneg (Z ω)) ht)

/-- Exact differentiation under the integral sign for iterated coordinate derivatives of `mvMgf`. -/
theorem coordinateDeriv_mvMgf_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} {Z : Ω → TauCeti.CoordinateSpace d}
    (hZ : AEMeasurable Z μ) {R : ℝ}
    (hexp : MeasureTheory.Integrable (fun ω ↦ Real.exp (R * ‖Z ω‖)) μ)
    (l : List (Fin d)) {t : TauCeti.CoordinateSpace d} (ht : t ∈ Metric.ball 0 R) :
    TauCeti.coordinateDeriv l (mvMgf μ Z) t =
      ∫ ω, (l.map fun j ↦ Z ω j).prod * Real.exp ⟪t, Z ω⟫_ℝ ∂μ := by
  induction l generalizing t with
  | nil => simp [mvMgf_def]
  | cons j js ih =>
    rw [TauCeti.coordinateDeriv_cons]
    let I : TauCeti.CoordinateSpace d → ℝ := fun x ↦
      ∫ ω, (js.map fun i ↦ Z ω i).prod * Real.exp ⟪x, Z ω⟫_ℝ ∂μ
    have hev : TauCeti.coordinateDeriv js (mvMgf μ Z) =ᶠ[𝓝 t] I := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with x hx; exact ih hx
    have ht_norm : ‖t‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using ht
    let r : ℝ := (‖t‖ + R) / 2
    have htr : ‖t‖ < r := by simp [r]; linarith
    have hrR : r < R := by simp [r]; linarith
    have hball_mem : Metric.ball (0 : TauCeti.CoordinateSpace d) r ∈ 𝓝 t :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using htr)
    let F : TauCeti.CoordinateSpace d → Ω → ℝ := fun x ω ↦
      (js.map fun i ↦ Z ω i).prod * Real.exp ⟪x, Z ω⟫_ℝ
    let F' : TauCeti.CoordinateSpace d → Ω → (TauCeti.CoordinateSpace d →L[ℝ] ℝ) := fun x ω ↦
      F x ω • innerSL ℝ (Z ω)
    let bound : Ω → ℝ := fun ω ↦
      (((js.length + 1 : ℕ) : ℝ) / (R - r)) ^ (js.length + 1) * Real.exp (R * ‖Z ω‖)
    have hF_meas : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (F x) μ := by
      filter_upwards [hball_mem] with x hx
      have hx_norm : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
      exact (integrable_list_prod_mul_exp hZ hexp js (hx_norm.trans hrR)).aestronglyMeasurable
    have hF_int : Integrable (F t) μ := integrable_list_prod_mul_exp hZ hexp js ht_norm
    have hF'_meas : AEStronglyMeasurable (F' t) μ :=
      (((continuous_list_map_prod js).mul (Real.continuous_exp.comp
        (continuous_const.inner continuous_id))).smul
        (innerSL ℝ).continuous).comp_aestronglyMeasurable hZ.aestronglyMeasurable
    have h_bound : ∀ᵐ ω ∂μ, ∀ x ∈ Metric.ball (0 : TauCeti.CoordinateSpace d) r,
        ‖F' x ω‖ ≤ bound ω := ae_of_all _ fun ω x hx ↦ by
      have hx_norm : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have h1 := abs_list_map_prod_le (Z ω) js
      have h2 : Real.exp ⟪x, Z ω⟫_ℝ ≤ Real.exp (r * ‖Z ω‖) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm x (Z ω)).trans
          (mul_le_mul_of_nonneg_right hx_norm.le (norm_nonneg _))))
      calc ‖F' x ω‖ = |(js.map fun i ↦ Z ω i).prod| * Real.exp ⟪x, Z ω⟫_ℝ * ‖Z ω‖ := by
            rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
              abs_of_pos (Real.exp_pos _)]
        _ ≤ ‖Z ω‖ ^ (js.length + 1) * Real.exp (r * ‖Z ω‖) := by
            have hstep : |(js.map fun i ↦ Z ω i).prod| * Real.exp ⟪x, Z ω⟫_ℝ * ‖Z ω‖ ≤
                ‖Z ω‖ ^ js.length * Real.exp (r * ‖Z ω‖) * ‖Z ω‖ := by gcongr
            rw [pow_succ]; exact hstep.trans_eq (by ring)
        _ ≤ bound ω := norm_pow_mul_exp_le_of_lt (norm_nonneg (Z ω)) hrR
    have bound_int : Integrable bound μ := hexp.const_mul _
    have h_diff : ∀ᵐ ω ∂μ, ∀ x ∈ Metric.ball (0 : TauCeti.CoordinateSpace d) r,
        HasFDerivAt (F · ω) (F' x ω) x := ae_of_all _ fun ω x _ ↦ by
      have hlin : HasFDerivAt (fun y ↦ ⟪y, Z ω⟫_ℝ) (innerSL ℝ (Z ω)) x := by
        rw [show (fun y ↦ ⟪y, Z ω⟫_ℝ) = (innerSL ℝ (Z ω)) from
          funext fun y ↦ real_inner_comm (Z ω) y]
        exact (innerSL ℝ (Z ω)).hasFDerivAt
      simpa [F, F', mul_smul, Function.comp_def, real_inner_comm] using
        ((Real.hasDerivAt_exp ⟪x, Z ω⟫_ℝ).comp_hasFDerivAt x hlin).const_mul
          ((js.map fun i ↦ Z ω i).prod)
    have hfd_I := hasFDerivAt_integral_of_dominated_of_fderiv_le
      hball_mem hF_meas hF_int hF'_meas h_bound bound_int h_diff
    rw [(hfd_I.congr_of_eventuallyEq hev).fderiv]
    have hF't_int : Integrable (F' t) μ :=
      bound_int.mono' hF'_meas (h_bound.mono fun ω hω ↦ hω t (mem_of_mem_nhds hball_mem))
    rw [ContinuousLinearMap.integral_apply hF't_int (EuclideanSpace.single j (1 : ℝ))]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [F', F, smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, RCLike.conj_to_real, List.map_cons, List.prod_cons]; ring

private lemma list_prod_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).prod = (l.map fun a ↦ (f a).prod).prod := by
  induction l with | nil => simp | cons a as ih => simp [List.flatMap_cons, List.prod_append, ih]

private lemma list_prod_multiIndexToWord {d : ℕ} (z : TauCeti.CoordinateSpace d)
    (α : Fin d → ℕ) : ((multiIndexToWord α).map fun j ↦ z j).prod = multiIndexMonomial z α := by
  rw [multiIndexToWord_def, List.map_flatMap, list_prod_flatMap, multiIndexMonomial_def]
  have hmap : ((List.finRange d).map fun i ↦
      (List.map (fun j ↦ z j) (List.replicate (α i) i)).prod) =
      (List.finRange d).map fun i ↦ (z i) ^ (α i) :=
    List.map_congr_left fun i _ ↦ by simp [List.map_replicate, List.prod_replicate]
  rw [hmap, ← Fin.prod_univ_def]

/-- Multi-index partial derivatives of `mvMgf μ Z` inside `Metric.ball 0 R`:
`∂^α M_Z(t) = ∫ ω, (Z ω)^α * exp ⟪t, Z ω⟫_ℝ ∂μ`. -/
theorem multiIndexPartial_mvMgf_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} {Z : Ω → TauCeti.CoordinateSpace d}
    (hZ : AEMeasurable Z μ) {R : ℝ}
    (hexp : MeasureTheory.Integrable (fun ω ↦ Real.exp (R * ‖Z ω‖)) μ)
    (α : Fin d → ℕ) {t : TauCeti.CoordinateSpace d} (ht : t ∈ Metric.ball 0 R) :
    multiIndexPartial α (mvMgf μ Z) t =
      ∫ ω, multiIndexMonomial (Z ω) α * Real.exp ⟪t, Z ω⟫_ℝ ∂μ := by
  rw [multiIndexPartial_def, coordinateDeriv_mvMgf_eq hZ hexp (multiIndexToWord α) ht]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [list_prod_multiIndexToWord])

/-- **Exact MGF moment extraction**: if `AEMeasurable Z μ` and `Real.exp (R * ‖Z ω‖)` is
integrable for `R > 0`, then `multiIndexPartial α (mvMgf μ Z) 0 = jointMoment μ Z α`. -/
theorem multiIndexPartial_mvMgf_zero_eq_jointMoment {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} {Z : Ω → TauCeti.CoordinateSpace d}
    (hZ : AEMeasurable Z μ) {R : ℝ} (hR : 0 < R)
    (hexp : MeasureTheory.Integrable (fun ω ↦ Real.exp (R * ‖Z ω‖)) μ)
    (α : Fin d → ℕ) : multiIndexPartial α (mvMgf μ Z) 0 = jointMoment μ Z α := by
  simpa [jointMoment_def] using multiIndexPartial_mvMgf_eq hZ hexp α (Metric.mem_ball_self hR)

/-- MGF moment extraction for any a.e.-bounded random vector on a finite measure space. -/
theorem multiIndexPartial_mvMgf_zero_eq_jointMoment_of_ae_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    {Z : Ω → TauCeti.CoordinateSpace d} (hZ : AEMeasurable Z μ) {B : ℝ}
    (hB : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ B) (α : Fin d → ℕ) :
    multiIndexPartial α (mvMgf μ Z) 0 = jointMoment μ Z α :=
  multiIndexPartial_mvMgf_zero_eq_jointMoment hZ one_pos
    (integrable_exp_mul_norm_of_ae_norm_le hZ hB 1) α

/-- First-moment propagation through `ettPolyVariation k c` via MGF partial derivatives at `0`. -/
theorem integral_ettPolyVariation_eq_mvMgf {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} (k : ℕ) (c : (Fin d → ℕ) → ℝ)
    {Z : Ω → TauCeti.CoordinateSpace d} (hZ : AEMeasurable Z μ) {R : ℝ} (hR : 0 < R)
    (hexp : MeasureTheory.Integrable (fun ω ↦ Real.exp (R * ‖Z ω‖)) μ) :
    ∫ ω, ettPolyVariation k c (Z ω) ∂μ =
      ∑ α ∈ ettMultiIndexSet d k, c α * multiIndexPartial α (mvMgf μ Z) 0 := by
  rw [integral_ettPolyVariation_eq k c fun α _ ↦
    integrable_multiIndexMonomial_of_integrable_exp hZ hR hexp α]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [multiIndexPartial_mvMgf_zero_eq_jointMoment hZ hR hexp α]

/-- Arbitrary-order raw moment propagation through `ettPolyVariation k c` via MGF derivatives. -/
theorem integral_ettPolyVariation_pow_eq_mvMgf {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} (k r : ℕ) (c : (Fin d → ℕ) → ℝ)
    {Z : Ω → TauCeti.CoordinateSpace d} (hZ : AEMeasurable Z μ) {R : ℝ} (hR : 0 < R)
    (hexp : MeasureTheory.Integrable (fun ω ↦ Real.exp (R * ‖Z ω‖)) μ) :
    ∫ ω, (ettPolyVariation k c (Z ω)) ^ r ∂μ =
      ∑ γ ∈ multiIndexRangeSet d r (r * k),
        ettPolyPowCoeff d k c r γ * multiIndexPartial γ (mvMgf μ Z) 0 := by
  rw [integral_ettPolyVariation_pow_eq k r c fun γ _ ↦
    integrable_multiIndexMonomial_of_integrable_exp hZ hR hexp γ]
  exact Finset.sum_congr rfl fun γ _ ↦ by
    rw [multiIndexPartial_mvMgf_zero_eq_jointMoment hZ hR hexp γ]

/-- Central second moment (`m₂`) propagation via ETT coefficients `c` and MGF derivatives at `0`. -/
theorem centralSecondMoment_ettPolyVariation_eq_mvMgf {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] (k : ℕ)
    (c : (Fin d → ℕ) → ℝ) {Z : Ω → TauCeti.CoordinateSpace d} (hZ : AEMeasurable Z μ)
    {R : ℝ} (hR : 0 < R)
    (hexp : MeasureTheory.Integrable (fun ω ↦ Real.exp (R * ‖Z ω‖)) μ) :
    centralSecondMoment μ (fun ω ↦ ettPolyVariation k c (Z ω)) =
      (∑ γ ∈ multiIndexRangeSet d 2 (2 * k),
        ettPolyPowCoeff d k c 2 γ * multiIndexPartial γ (mvMgf μ Z) 0) -
      (∑ α ∈ ettMultiIndexSet d k, c α * multiIndexPartial α (mvMgf μ Z) 0) ^ 2 := by
  rw [centralSecondMoment_ettPolyVariation_eq k c fun α _ ↦
    integrable_multiIndexMonomial_of_integrable_exp hZ hR hexp α]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun γ _ ↦ ?_)
    (congrArg (· ^ 2) (Finset.sum_congr rfl fun α _ ↦ ?_))
  · rw [multiIndexPartial_mvMgf_zero_eq_jointMoment hZ hR hexp γ]
  · rw [multiIndexPartial_mvMgf_zero_eq_jointMoment hZ hR hexp α]

private lemma multiIndexMonomial_stateParamEquiv {x θ : TauCeti.CoordinateSpace 1} (a b : ℕ) :
    multiIndexMonomial (stateParamEquiv 1 1 (x, θ)) ![a, b] = x 0 ^ a * θ 0 ^ b := by
  have h0 : stateParamEquiv 1 1 (x, θ) (0 : Fin 2) = x 0 :=
    stateParamEquiv_apply_castAdd 1 1 x θ 0
  have h1 : stateParamEquiv 1 1 (x, θ) (1 : Fin 2) = θ 0 :=
    stateParamEquiv_apply_natAdd 1 1 x θ 0
  rw [multiIndexMonomial_def, Fin.prod_univ_two]; simp [h0, h1]

/-- Bivariate second-order central moment propagation via MGF mixed partials at `0`. -/
theorem bivariate_ett_second_central_moment_eq_mvMgf {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {F_scalar : TauCeti.CoordinateSpace 2 → ℝ} {x₀ θ : TauCeti.CoordinateSpace 1}
    (hg : ContDiffAt ℝ 2 F_scalar (stateParamEquiv 1 1 (x₀, θ)))
    (δx₀ δθ : Ω → TauCeti.CoordinateSpace 1)
    (hZ : AEMeasurable (fun ω ↦ stateParamEquiv 1 1 (δx₀ ω, δθ ω)) μ)
    {R : ℝ} (hR : 0 < R)
    (hexp : MeasureTheory.Integrable
      (fun ω ↦ Real.exp (R * ‖stateParamEquiv 1 1 (δx₀ ω, δθ ω)‖)) μ) :
    let Z : Ω → TauCeti.CoordinateSpace 2 := fun ω ↦ stateParamEquiv 1 1 (δx₀ ω, δθ ω)
    let z₀ := stateParamEquiv 1 1 (x₀, θ)
    centralSecondMoment μ (fun ω ↦ mvTaylorPoly 2 F_scalar z₀ (Z ω) - F_scalar z₀) =
      (∑ ab ∈ bivariateDeg2To4Set,
        bivariateSqCoeff (TauCeti.coordinateDeriv [0] F_scalar z₀)
          (TauCeti.coordinateDeriv [1] F_scalar z₀)
          ((1 / 2 : ℝ) * TauCeti.coordinateDeriv [0, 0] F_scalar z₀)
          (TauCeti.coordinateDeriv [0, 1] F_scalar z₀)
          ((1 / 2 : ℝ) * TauCeti.coordinateDeriv [1, 1] F_scalar z₀) ab *
        multiIndexPartial ![ab.1, ab.2] (mvMgf μ Z) 0) -
      (∫ ω, (mvTaylorPoly 2 F_scalar z₀ (Z ω) - F_scalar z₀) ∂μ) ^ 2 := by
  dsimp only
  have hmono : ∀ a b : ℕ, Integrable (fun ω ↦ (δx₀ ω 0) ^ a * (δθ ω 0) ^ b) μ := fun a b ↦ by
    simpa only [multiIndexMonomial_stateParamEquiv] using
      integrable_multiIndexMonomial_of_integrable_exp hZ hR hexp ![a, b]
  rw [bivariate_ett_second_central_moment_eq μ hg δx₀ δθ fun a b _ _ ↦ hmono a b]
  refine congrArg (· - _) (Finset.sum_congr rfl fun ab _ ↦ ?_)
  rw [multiIndexPartial_mvMgf_zero_eq_jointMoment hZ hR hexp ![ab.1, ab.2], jointMoment_def]
  simp_rw [multiIndexMonomial_stateParamEquiv]

end MultivariateMGF

/-! ### 5. Benchmark Sanity Check on a Discrete 2D Uncertainty Distribution -/

section BenchmarkSanity

private noncomputable def rademacherMeasure : MeasureTheory.Measure (Bool × Bool) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac (true, true) + Measure.dirac (true, false) +
    Measure.dirac (false, true) + Measure.dirac (false, false))

private lemma isProbabilityMeasure_rademacher : IsProbabilityMeasure rademacherMeasure := by
  constructor; simp only [rademacherMeasure, smul_apply, add_apply, Measure.dirac_apply,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, one_div]
  rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma contDiff_rademacher_F :
    ContDiff ℝ 2 (fun z : TauCeti.CoordinateSpace 2 ↦ z 0 + z 0 * z 1) :=
  (EuclideanSpace.proj (0 : Fin 2) : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ).contDiff.add
    ((EuclideanSpace.proj (0 : Fin 2) : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ).contDiff.mul
      (EuclideanSpace.proj (1 : Fin 2) : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ).contDiff)

private lemma rademacher_integrable (f : Bool × Bool → ℝ) : Integrable f rademacherMeasure :=
  (((((integrable_dirac (by norm_num)).add_measure (integrable_dirac (by norm_num))).add_measure
    (integrable_dirac (by norm_num))).add_measure (integrable_dirac (by norm_num))).smul_measure
    (by norm_num))

private lemma rademacher_integral_eq (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂rademacherMeasure =
      (1 / 4 : ℝ) * (f (true, true) + f (true, false) + f (false, true) + f (false, false)) := by
  have hd : ∀ p, Integrable f (Measure.dirac p) := fun _ ↦ integrable_dirac (by norm_num)
  have h12 := (hd (true, true)).add_measure (hd (true, false))
  simp only [rademacherMeasure, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul]
  rw [integral_add_measure (h12.add_measure (hd (false, true))) (hd _),
    integral_add_measure h12 (hd _), integral_add_measure (hd _) (hd _),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]

private lemma rademacher_mvTaylorPoly (δz : TauCeti.CoordinateSpace 2) :
    mvTaylorPoly 2 (fun z : TauCeti.CoordinateSpace 2 ↦ z 0 + z 0 * z 1) 0 δz =
      δz 0 + δz 0 * δz 1 := by
  let c : (Fin 2 → ℕ) → ℝ := fun α ↦ if α = ![1, 0] ∨ α = ![1, 1] then 1 else 0
  have hsum : ∀ d : TauCeti.CoordinateSpace 2,
      ∑ α ∈ multiIndexLeSet 2 2, c α * multiIndexMonomial d α = d 0 + d 0 * d 1 := fun d ↦ by
    have hset : multiIndexLeSet 2 2 = {![0, 0], ![1, 0], ![0, 1], ![2, 0], ![1, 1], ![0, 2]} := by
      ext α; simp only [mem_multiIndexLeSet, multiIndexDeg_def, Fin.sum_univ_two,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hle
        have h0 : α 0 ≤ 2 := by omega
        have h1 : α 1 ≤ 2 := by omega
        interval_cases hα0 : α 0 <;> interval_cases hα1 : α 1 <;>
          simp_all [funext_iff, Fin.forall_fin_two]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [c, multiIndexMonomial_def, Fin.prod_univ_two]
  have hlo : (fun d : TauCeti.CoordinateSpace 2 ↦
      (0 + d) 0 + (0 + d) 0 * (0 + d) 1 -
        ∑ α ∈ multiIndexLeSet 2 2, c α * multiIndexMonomial d α) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
    rw [show (fun d : TauCeti.CoordinateSpace 2 ↦ (0 + d) 0 + (0 + d) 0 * (0 + d) 1 -
        ∑ α ∈ multiIndexLeSet 2 2, c α * multiIndexMonomial d α) = 0 from by
      ext d; simp [hsum d]]
    exact Asymptotics.isLittleO_zero _ _
  rw [← eq_mvTaylorPoly_of_isLittleO contDiff_rademacher_F.contDiffAt hlo δz, hsum δz]

/-- Concrete non-degenerate sanity check on a symmetric 4-point perturbation `(±1, ±1)` in state
and parameter: for `F(z₀, z₁) = z₀ + z₀ * z₁`, the order-2 ETT central second moment equals `2`. -/
theorem bivariate_ett_benchmark_rademacher :
    let Ω := Bool × Bool
    let μ : MeasureTheory.Measure Ω :=
      (1 / 4 : ℝ≥0∞) • (MeasureTheory.Measure.dirac (true, true) +
        MeasureTheory.Measure.dirac (true, false) +
        MeasureTheory.Measure.dirac (false, true) +
        MeasureTheory.Measure.dirac (false, false))
    let δx₀ : Ω → TauCeti.CoordinateSpace 1 :=
      fun ω ↦ WithLp.toLp 2 (fun _ ↦ if ω.1 then 1 else -1)
    let δθ : Ω → TauCeti.CoordinateSpace 1 :=
      fun ω ↦ WithLp.toLp 2 (fun _ ↦ if ω.2 then 1 else -1)
    let F_scalar : TauCeti.CoordinateSpace 2 → ℝ := fun z ↦ z 0 + z 0 * z 1
    let z₀ : TauCeti.CoordinateSpace 2 := 0
    centralSecondMoment μ
        (fun ω ↦ mvTaylorPoly 2 F_scalar z₀ (stateParamEquiv 1 1 (δx₀ ω, δθ ω)) - F_scalar z₀) =
      2 := by
  intro Ω μ δx₀ δθ F_scalar z₀
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_rademacher
  let Y : Ω → ℝ := fun ω ↦
    mvTaylorPoly 2 F_scalar z₀ (stateParamEquiv 1 1 (δx₀ ω, δθ ω)) - F_scalar z₀
  have hY : ∀ ω : Ω, Y ω = (if ω.1 then (1 : ℝ) else -1) +
      (if ω.1 then (1 : ℝ) else -1) * (if ω.2 then (1 : ℝ) else -1) := fun ω ↦ by
    have h0 : stateParamEquiv 1 1 (δx₀ ω, δθ ω) (0 : Fin 2) = if ω.1 then 1 else -1 := by
      simpa [δx₀, PiLp.toLp_apply] using stateParamEquiv_apply_castAdd 1 1 (δx₀ ω) (δθ ω) 0
    have h1 : stateParamEquiv 1 1 (δx₀ ω, δθ ω) (1 : Fin 2) = if ω.2 then 1 else -1 := by
      simpa [δθ, PiLp.toLp_apply] using stateParamEquiv_apply_natAdd 1 1 (δx₀ ω) (δθ ω) 0
    simp [Y, F_scalar, z₀, rademacher_mvTaylorPoly, h0, h1]
  change centralSecondMoment μ Y = 2
  rw [centralSecondMoment_eq_sq_sub_sq_mean μ (rademacher_integrable Y)
    (rademacher_integrable (fun ω ↦ Y ω ^ 2))]
  change (∫ ω, Y ω ^ 2 ∂rademacherMeasure) - (∫ ω, Y ω ∂rademacherMeasure) ^ 2 = 2
  rw [rademacher_integral_eq Y, rademacher_integral_eq (fun ω ↦ Y ω ^ 2)]; simp only [hY]; norm_num

/-- Non-degenerate MGF verification on the 4-point Rademacher benchmark, showing that
`bivariate_ett_second_central_moment_eq_mvMgf` applies and recovers `m₂ = 2`. -/
theorem bivariate_ett_benchmark_rademacher_mvMgf :
    let Ω := Bool × Bool
    let μ : MeasureTheory.Measure Ω :=
      (1 / 4 : ℝ≥0∞) • (MeasureTheory.Measure.dirac (true, true) +
        MeasureTheory.Measure.dirac (true, false) +
        MeasureTheory.Measure.dirac (false, true) +
        MeasureTheory.Measure.dirac (false, false))
    let δx₀ : Ω → TauCeti.CoordinateSpace 1 :=
      fun ω ↦ WithLp.toLp 2 (fun _ ↦ if ω.1 then 1 else -1)
    let δθ : Ω → TauCeti.CoordinateSpace 1 :=
      fun ω ↦ WithLp.toLp 2 (fun _ ↦ if ω.2 then 1 else -1)
    let Z : Ω → TauCeti.CoordinateSpace 2 := fun ω ↦ stateParamEquiv 1 1 (δx₀ ω, δθ ω)
    let F_scalar : TauCeti.CoordinateSpace 2 → ℝ := fun z ↦ z 0 + z 0 * z 1
    let z₀ : TauCeti.CoordinateSpace 2 := 0
    (∑ ab ∈ bivariateDeg2To4Set, bivariateSqCoeff
        (TauCeti.coordinateDeriv [0] F_scalar z₀) (TauCeti.coordinateDeriv [1] F_scalar z₀)
        ((1 / 2 : ℝ) * TauCeti.coordinateDeriv [0, 0] F_scalar z₀)
        (TauCeti.coordinateDeriv [0, 1] F_scalar z₀)
        ((1 / 2 : ℝ) * TauCeti.coordinateDeriv [1, 1] F_scalar z₀) ab *
      multiIndexPartial ![ab.1, ab.2] (mvMgf μ Z) 0) -
    (∫ ω, (mvTaylorPoly 2 F_scalar z₀ (Z ω) - F_scalar z₀) ∂μ) ^ 2 = 2 := by
  intro Ω μ δx₀ δθ Z F_scalar z₀
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_rademacher
  have hZ : AEMeasurable Z μ := (measurable_of_countable Z).aemeasurable
  have hnorm : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 2 := ae_of_all _ fun ω ↦ by
    rw [PiLp.norm_eq_of_L2, Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    have h0 : Z ω 0 = if ω.1 then 1 else -1 := by
      simpa [Z, δx₀, PiLp.toLp_apply] using stateParamEquiv_apply_castAdd 1 1 (δx₀ ω) (δθ ω) 0
    have h1 : Z ω 1 = if ω.2 then 1 else -1 := by
      simpa [Z, δθ, PiLp.toLp_apply] using stateParamEquiv_apply_natAdd 1 1 (δx₀ ω) (δθ ω) 0
    rw [Fin.sum_univ_two, h0, h1]; split_ifs <;> norm_num
  have hexp : Integrable (fun ω ↦ Real.exp (1 * ‖Z ω‖)) μ :=
    integrable_exp_mul_norm_of_ae_norm_le hZ hnorm 1
  have hz0 : z₀ =
      stateParamEquiv 1 1 ((0 : TauCeti.CoordinateSpace 1), (0 : TauCeti.CoordinateSpace 1)) :=
    (map_zero _).symm
  dsimp only [Z]
  rw [hz0, ← bivariate_ett_second_central_moment_eq_mvMgf μ (hz0 ▸ contDiff_rademacher_F.contDiffAt)
    δx₀ δθ hZ one_pos hexp, ← hz0]
  exact bivariate_ett_benchmark_rademacher

end BenchmarkSanity

end Papers.arxiv_2504_08769
