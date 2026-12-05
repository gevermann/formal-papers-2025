module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Calvetti, N. Hyvönen, V. Kolehmainen, E.
   Somersalo, "Spotlight Inversion by Orthogonal Projections", arXiv:2509.15512v2,
   https://arxiv.org/abs/2509.15512v2, DOI: https://doi.org/10.1137/25m1807150. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2509_15512.PartialProjection
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Clutter-to-Noise Ratio and Gaussian Expected Residual Norms

Formalization of the Gaussian second-moment identities, expected squared norms of partially
projected clutter and whitened observation noise, clutter-to-noise ratio curve $R_r$, truncation
criterion $R_r < 1$, minimizer existence, and concrete witnesses from Section 3.3 of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512` (`ProjectionPaperRevision.tex`).

For the rank-$r$ partial SVD orthogonal projectors `partialClutterProj`, `partialSpotlightProj`,
complete SVD left-singular basis extension, and Frobenius tail identity, see
`Papers.«arxiv-2509.15512».PartialProjection`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2509.15512»` and rely strictly on standard Lean
axioms.

- **Gaussian expected squared norms**:
  - `integral_norm_sq_toEuclideanLin_multivariateGaussian`,
    `integral_norm_sq_toEuclideanLin_of_hasLaw`,
    `integral_norm_sq_toEuclideanLin_multivariateGaussian_eq_frobenius_sq`,
    `integral_norm_sq_toEuclideanLin_eq_frobenius_sq_of_hasLaw`:
    expected squared Euclidean norm $\mathbb{E}[\|M X\|^2] = \mathrm{tr}(M S M^\top) =
    \|M S^{1/2}\|_F^2$ for $X \sim \mathcal{N}(0, S)$.
- **Clutter tail sum and clutter-to-noise ratio curve $R_r$**:
  - `clutterTailSqSum`, `clutterTailSqSum_def`, `clutterTailSqSum_nonneg`,
    `clutterTailSqSum_anti`, `clutterTailSqSum_eq_zero_of_rank_le`,
    `clutterTailSqSum_eq_zero_of_card_le`, `clutterTailSqSum_eq_sum_fin`,
    `clutterTailSqSum_eq_min`.
  - `clutterNoiseRatio`, `clutterNoiseRatio_def`, `clutterNoiseRatio_nonneg`,
    `clutterSNR`, `clutterSNR_def`, `clutterNoiseRatio_lt_one_iff`,
    `clutterNoiseRatio_eq_zero_of_rank_le`, `exists_min_clutterNoiseRatio_lt_one_of_rank_lt`,
    `exists_min_clutterNoiseRatio_lt_one_of_card_lt`, `exists_isMinOn_clutterNoiseRatio`.
- **Projected clutter and noise expectations**:
  - `integral_norm_sq_partialSpotlightProj_clutter_eq`,
    `integral_norm_sq_partialSpotlightProj_clutter_le`,
    `integral_norm_sq_partialSpotlightProj_noise`, `integral_norm_sq_noise`,
    `integral_clutter_lt_integral_noise_of_clutterNoiseRatio_lt_one`,
    `clutterSNR_le_clutterNoiseRatio_zero`.
- **Concrete witnesses**:
  - `clutterNoiseRatio_fin_three_two_witness`, `clutterNoiseRatio_square_sharpness_witness`.

## Source correspondence

- `ProjectionPaperRevision.tex` (Section 3.3, lines 544–593):
  - Lines 544–568: `integral_norm_sq_toEuclideanLin_multivariateGaussian`,
    `integral_norm_sq_toEuclideanLin_of_hasLaw`,
    `integral_norm_sq_toEuclideanLin_multivariateGaussian_eq_frobenius_sq`,
    `integral_norm_sq_toEuclideanLin_eq_frobenius_sq_of_hasLaw`,
    `integral_norm_sq_partialSpotlightProj_clutter_eq`,
    `integral_norm_sq_partialSpotlightProj_clutter_le`,
    `integral_norm_sq_partialSpotlightProj_noise`, `integral_norm_sq_noise`.
  - Lines 570–593 (`\label{r ineq}`, `\label{eq:Rcurve}`, `\label{eq:Rcriterion}`):
    `clutterTailSqSum`, `clutterNoiseRatio`, `clutterSNR`, `clutterNoiseRatio_lt_one_iff`,
    `integral_clutter_lt_integral_noise_of_clutterNoiseRatio_lt_one`,
    `clutterSNR_le_clutterNoiseRatio_zero`, `clutterNoiseRatio_eq_zero_of_rank_le`,
    `exists_min_clutterNoiseRatio_lt_one_of_rank_lt`,
    `exists_min_clutterNoiseRatio_lt_one_of_card_lt`, `exists_isMinOn_clutterNoiseRatio`,
    `clutterNoiseRatio_fin_three_two_witness`, `clutterNoiseRatio_square_sharpness_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open MeasureTheory
open ProbabilityTheory (multivariateGaussian HasLaw IsGaussian)
open scoped Matrix MatrixOrder RealInnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Gaussian Expected Squared Norms -/

section GaussianNormSq
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]

/-- For `X ~ N(0, S)` with `hS : S.PosSemidef` and `M : Matrix m k ℝ`,
`E[‖M X‖²] = trace (M * S * Mᵀ)`. -/
theorem integral_norm_sq_toEuclideanLin_multivariateGaussian (M : Matrix m k ℝ)
    {S : Matrix k k ℝ} (hS : S.PosSemidef) :
    ∫ x, ‖M.toEuclideanLin x‖ ^ 2 ∂multivariateGaussian 0 S = (M * S * Mᵀ).trace := by
  classical
  have hmap : (multivariateGaussian 0 S).map M.toEuclideanLin =
      multivariateGaussian 0 (M * S * Mᵀ) := by
    simpa only [map_zero, add_zero] using
      TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ k) hS M 0
  have hMSM : (M * S * Mᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same M
  have hint : ∫ x, ‖M.toEuclideanLin x‖ ^ 2 ∂multivariateGaussian 0 S =
      ∫ y, ‖y‖ ^ 2 ∂multivariateGaussian 0 (M * S * Mᵀ) := by
    have hae : AEStronglyMeasurable (fun y : EuclideanSpace ℝ m ↦ ‖y‖ ^ 2)
        ((multivariateGaussian 0 S).map M.toEuclideanLin) := by fun_prop
    have hm : AEMeasurable M.toEuclideanLin (multivariateGaussian 0 S) :=
      M.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable
    rw [← hmap, integral_map hm hae]
  rw [hint]
  have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian 0 (M * S * Mᵀ)) IsGaussian.memLp_two_id 0
  simpa only [sub_zero, ProbabilityTheory.integral_id_multivariateGaussian, norm_zero,
    zero_pow two_ne_zero, zero_add,
    TauCeti.Probability.covMatrix_multivariateGaussian (0 : EuclideanSpace ℝ m) hMSM] using hcov

/-- For `X` with `HasLaw X (multivariateGaussian 0 S) P` (`hS : S.PosSemidef`),
`E[‖M X‖²] = trace (M * S * Mᵀ)`. -/
theorem integral_norm_sq_toEuclideanLin_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ k} {S : Matrix k k ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef) (M : Matrix m k ℝ) :
    ∫ ω, ‖M.toEuclideanLin (X ω)‖ ^ 2 ∂P = (M * S * Mᵀ).trace := by
  have hcomp := hX.integral_comp (f := fun x : EuclideanSpace ℝ k ↦ ‖M.toEuclideanLin x‖ ^ 2)
    (by fun_prop)
  simpa only [Function.comp_def, integral_norm_sq_toEuclideanLin_multivariateGaussian M hS]
    using hcomp

/-- Frobenius-norm form: `∫ x, ‖M x‖² ∂N(0, S) = ‖M * CFC.sqrt S‖_F²`. -/
theorem integral_norm_sq_toEuclideanLin_multivariateGaussian_eq_frobenius_sq (M : Matrix m k ℝ)
    {S : Matrix k k ℝ} (hS : S.PosSemidef) :
    ∫ x, ‖M.toEuclideanLin x‖ ^ 2 ∂multivariateGaussian 0 S = ‖M * CFC.sqrt S‖ ^ 2 := by
  rw [integral_norm_sq_toEuclideanLin_multivariateGaussian M hS,
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm (M * CFC.sqrt S)ᵀ,
    Matrix.transpose_mul]
  congr 1
  calc M * S * Mᵀ = M * (CFC.sqrt S * (CFC.sqrt S)ᵀ) * Mᵀ := by rw [hS.sqrt_mul_transpose_sqrt]
    _ = M * CFC.sqrt S * ((CFC.sqrt S)ᵀ * Mᵀ) := by simp only [Matrix.mul_assoc]

/-- Frobenius-norm form for `HasLaw X (multivariateGaussian 0 S) P`:
`E[‖M X‖²] = ‖M * CFC.sqrt S‖_F²`. -/
theorem integral_norm_sq_toEuclideanLin_eq_frobenius_sq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ k} {S : Matrix k k ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef) (M : Matrix m k ℝ) :
    ∫ ω, ‖M.toEuclideanLin (X ω)‖ ^ 2 ∂P = ‖M * CFC.sqrt S‖ ^ 2 := by
  have hcomp := hX.integral_comp (f := fun x : EuclideanSpace ℝ k ↦ ‖M.toEuclideanLin x‖ ^ 2)
    (by fun_prop)
  simpa only [Function.comp_def,
    integral_norm_sq_toEuclideanLin_multivariateGaussian_eq_frobenius_sq M hS] using hcomp

end GaussianNormSq

/-! ### 2. Clutter Tail Sum and Clutter-to-Noise Ratio Curve `R_r` -/

section ClutterTailAndRatio
variable {m n₂ : Type*} [Fintype m] [Fintype n₂] [DecidableEq n₂]

/-- Tail sum of squared singular values `∑_{j ∈ [r, card n₂)} σ_j(A₂)^2`. -/
noncomputable def clutterTailSqSum (A₂ : Matrix m n₂ ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico r (Fintype.card n₂), (A₂.toEuclideanLin.singularValues j) ^ 2

/-- Definitional formula for `clutterTailSqSum`. -/
theorem clutterTailSqSum_def (A₂ : Matrix m n₂ ℝ) (r : ℕ) :
    clutterTailSqSum A₂ r =
      ∑ j ∈ Finset.Ico r (Fintype.card n₂), (A₂.toEuclideanLin.singularValues j) ^ 2 := rfl

/-- `clutterTailSqSum A₂ r` is always nonnegative. -/
theorem clutterTailSqSum_nonneg (A₂ : Matrix m n₂ ℝ) (r : ℕ) : 0 ≤ clutterTailSqSum A₂ r :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `clutterTailSqSum A₂` is antitone in the truncation rank `r`. -/
theorem clutterTailSqSum_anti (A₂ : Matrix m n₂ ℝ) : Antitone (clutterTailSqSum A₂) :=
  fun _ _ hr ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hr)
    fun _ _ _ ↦ sq_nonneg _

/-- `clutterTailSqSum A₂ r` vanishes whenever `A₂.rank ≤ r`. -/
theorem clutterTailSqSum_eq_zero_of_rank_le (A₂ : Matrix m n₂ ℝ) {r : ℕ} (hr : A₂.rank ≤ r) :
    clutterTailSqSum A₂ r = 0 := by
  rw [clutterTailSqSum_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hle : Module.finrank ℝ (LinearMap.range A₂.toEuclideanLin) ≤ j := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]; exact hr.trans (Finset.mem_Ico.mp hj).1
  rw [A₂.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr hle, zero_pow two_ne_zero]

/-- `clutterTailSqSum A₂ r` vanishes whenever `Fintype.card n₂ ≤ r`. -/
theorem clutterTailSqSum_eq_zero_of_card_le (A₂ : Matrix m n₂ ℝ) {r : ℕ}
    (hr : Fintype.card n₂ ≤ r) : clutterTailSqSum A₂ r = 0 :=
  clutterTailSqSum_eq_zero_of_rank_le A₂ (A₂.rank_le_card_width.trans hr)

/-- `clutterTailSqSum A₂ r` as a filtered sum over `Fin (Fintype.card n₂)`. -/
theorem clutterTailSqSum_eq_sum_fin (A₂ : Matrix m n₂ ℝ) (r : ℕ) :
    clutterTailSqSum A₂ r =
      ∑ j : Fin (Fintype.card n₂) with r ≤ j.1, (A₂.toEuclideanLin.singularValues j.1) ^ 2 := by
  rw [clutterTailSqSum_def]
  refine (Finset.sum_bij (fun (j : Fin (Fintype.card n₂)) _ ↦ j.1)
    (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- `clutterTailSqSum A₂ r` equals the sum up to `min (card m) (card n₂)`. -/
theorem clutterTailSqSum_eq_min (A₂ : Matrix m n₂ ℝ) (r : ℕ) :
    clutterTailSqSum A₂ r =
      ∑ j ∈ Finset.Ico r (min (Fintype.card m) (Fintype.card n₂)),
        (A₂.toEuclideanLin.singularValues j) ^ 2 := by
  rw [clutterTailSqSum_def]; symm
  refine Finset.sum_subset (Finset.Ico_subset_Ico_right (min_le_right _ _)) fun j hj hnot ↦ ?_
  have hge : Module.finrank ℝ (EuclideanSpace ℝ m) ≤ j := by
    rw [finrank_euclideanSpace]; simp only [Finset.mem_Ico] at hj hnot; omega
  rw [A₂.toEuclideanLin.singularValues_of_finrank_le_right hge, zero_pow two_ne_zero]

/-- Clutter-to-noise ratio `R_r = (‖C₂₂‖_2 * clutterTailSqSum A₂ r) / (card m - r)`. -/
noncomputable def clutterNoiseRatio (A₂ : Matrix m n₂ ℝ) (C₂₂ : Matrix n₂ n₂ ℝ) (r : ℕ) : ℝ :=
  (‖Matrix.toEuclideanCLM (𝕜 := ℝ) C₂₂‖ * clutterTailSqSum A₂ r) / ((Fintype.card m : ℝ) - r)

/-- Definitional formula for `clutterNoiseRatio`. -/
theorem clutterNoiseRatio_def (A₂ : Matrix m n₂ ℝ) (C₂₂ : Matrix n₂ n₂ ℝ) (r : ℕ) :
    clutterNoiseRatio A₂ C₂₂ r =
      (‖Matrix.toEuclideanCLM (𝕜 := ℝ) C₂₂‖ * clutterTailSqSum A₂ r) /
        ((Fintype.card m : ℝ) - r) := rfl

/-- `clutterNoiseRatio A₂ C₂₂ r` is nonnegative whenever `r < Fintype.card m`. -/
theorem clutterNoiseRatio_nonneg (A₂ : Matrix m n₂ ℝ) (C₂₂ : Matrix n₂ n₂ ℝ)
    {r : ℕ} (hr : r < Fintype.card m) : 0 ≤ clutterNoiseRatio A₂ C₂₂ r := by
  rw [clutterNoiseRatio_def]
  exact div_nonneg (mul_nonneg (norm_nonneg _) (clutterTailSqSum_nonneg A₂ r))
    (sub_pos.mpr (by exact_mod_cast hr)).le

/-- Clutter signal-to-noise ratio `cSNR = E[‖A₂ X₂‖²] / E[‖E‖²]`. -/
noncomputable def clutterSNR {Ω : Type*} [MeasurableSpace Ω] (A₂ : Matrix m n₂ ℝ)
    (X₂ : Ω → EuclideanSpace ℝ n₂) (E : Ω → EuclideanSpace ℝ m) (P : Measure Ω) : ℝ :=
  (∫ ω, ‖A₂.toEuclideanLin (X₂ ω)‖ ^ 2 ∂P) / (∫ ω, ‖E ω‖ ^ 2 ∂P)

/-- Definitional formula for `clutterSNR`. -/
theorem clutterSNR_def {Ω : Type*} [MeasurableSpace Ω] (A₂ : Matrix m n₂ ℝ)
    (X₂ : Ω → EuclideanSpace ℝ n₂) (E : Ω → EuclideanSpace ℝ m) (P : Measure Ω) :
    clutterSNR A₂ X₂ E P =
      (∫ ω, ‖A₂.toEuclideanLin (X₂ ω)‖ ^ 2 ∂P) / (∫ ω, ‖E ω‖ ^ 2 ∂P) := rfl

/-- **Truncation inequality equivalence**: for `r < card m`,
`clutterNoiseRatio A₂ C₂₂ r < 1 ↔ ‖C₂₂‖_2 * clutterTailSqSum A₂ r < card m - r`. -/
theorem clutterNoiseRatio_lt_one_iff (A₂ : Matrix m n₂ ℝ) (C₂₂ : Matrix n₂ n₂ ℝ)
    {r : ℕ} (hr : r < Fintype.card m) :
    clutterNoiseRatio A₂ C₂₂ r < 1 ↔
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) C₂₂‖ * clutterTailSqSum A₂ r <
        (Fintype.card m : ℝ) - r := by
  rw [clutterNoiseRatio_def, div_lt_one (sub_pos.mpr (by exact_mod_cast hr))]

/-- When `A₂.rank ≤ r`, `clutterNoiseRatio A₂ C₂₂ r = 0`. -/
theorem clutterNoiseRatio_eq_zero_of_rank_le (A₂ : Matrix m n₂ ℝ) (C₂₂ : Matrix n₂ n₂ ℝ)
    {r : ℕ} (hr : A₂.rank ≤ r) : clutterNoiseRatio A₂ C₂₂ r = 0 := by
  rw [clutterNoiseRatio_def, clutterTailSqSum_eq_zero_of_rank_le A₂ hr, mul_zero, zero_div]

/-- **Existence of a minimal feasible truncation rank**: when `A₂.rank < card m`, there exists a
smallest `r < card m` with `R_r < 1`, satisfying `r ≤ A₂.rank`. -/
theorem exists_min_clutterNoiseRatio_lt_one_of_rank_lt (A₂ : Matrix m n₂ ℝ) (C₂₂ : Matrix n₂ n₂ ℝ)
    (hrank : A₂.rank < Fintype.card m) :
    ∃ r : ℕ, r < Fintype.card m ∧ r ≤ A₂.rank ∧ clutterNoiseRatio A₂ C₂₂ r < 1 ∧
      ∀ k : ℕ, k < r → 1 ≤ clutterNoiseRatio A₂ C₂₂ k := by
  classical
  have hex : ∃ r : ℕ, r < Fintype.card m ∧ clutterNoiseRatio A₂ C₂₂ r < 1 :=
    ⟨A₂.rank, hrank, by rw [clutterNoiseRatio_eq_zero_of_rank_le A₂ C₂₂ le_rfl]; norm_num⟩
  let r₀ := Nat.find hex
  have hr₀ := Nat.find_spec hex
  refine ⟨r₀, hr₀.1, Nat.find_min' hex ⟨hrank, by
    rw [clutterNoiseRatio_eq_zero_of_rank_le A₂ C₂₂ le_rfl]; norm_num⟩, hr₀.2, fun k hk ↦ ?_⟩
  have hnot := Nat.find_min hex hk; push Not at hnot; exact hnot (hk.trans hr₀.1)

/-- Corollary of `exists_min_clutterNoiseRatio_lt_one_of_rank_lt` when `card n₂ < card m`. -/
theorem exists_min_clutterNoiseRatio_lt_one_of_card_lt (A₂ : Matrix m n₂ ℝ) (C₂₂ : Matrix n₂ n₂ ℝ)
    (hcard : Fintype.card n₂ < Fintype.card m) :
    ∃ r : ℕ, r < Fintype.card m ∧ r ≤ Fintype.card n₂ ∧ clutterNoiseRatio A₂ C₂₂ r < 1 ∧
      ∀ k : ℕ, k < r → 1 ≤ clutterNoiseRatio A₂ C₂₂ k := by
  obtain ⟨r, hrm, hr_rank, hlt, hmin⟩ := exists_min_clutterNoiseRatio_lt_one_of_rank_lt A₂ C₂₂
    (A₂.rank_le_card_width.trans_lt hcard)
  exact ⟨r, hrm, hr_rank.trans A₂.rank_le_card_width, hlt, hmin⟩

/-- **Attainment of optimal clutter reduction**: for `0 < card m`, `R_r` attains a global minimum
on `{ r : ℕ | r < Fintype.card m }`. -/
theorem exists_isMinOn_clutterNoiseRatio (A₂ : Matrix m n₂ ℝ) (C₂₂ : Matrix n₂ n₂ ℝ)
    (hm : 0 < Fintype.card m) :
    ∃ r₀ ∈ { r : ℕ | r < Fintype.card m },
      IsMinOn (clutterNoiseRatio A₂ C₂₂) { r : ℕ | r < Fintype.card m } r₀ := by
  obtain ⟨r₀, hr₀, hmin⟩ := Finset.exists_min_image (Finset.range (Fintype.card m))
    (clutterNoiseRatio A₂ C₂₂) ⟨0, Finset.mem_range.mpr hm⟩
  exact ⟨r₀, Finset.mem_range.mp hr₀, fun r hr ↦ hmin r (Finset.mem_range.mpr hr)⟩

end ClutterTailAndRatio

/-! ### 3. Expected Residual Clutter and Whitened Noise Powers -/

section ProjectedExpectations
variable {m n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₂] [DecidableEq n₂]

/-- **Exact expected squared norm of partially projected clutter**:
`E[‖P_r^⊥ A₂ X₂‖²] = ∑_{j ≥ r} σ_j^2 ‖C₂₂^{1/2} v_j‖^2` for `X₂ ~ N(0, C₂₂)`. -/
theorem integral_norm_sq_partialSpotlightProj_clutter_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₂ : Ω → EuclideanSpace ℝ n₂} {C₂₂ : Matrix n₂ n₂ ℝ}
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 C₂₂) P) (hC₂₂ : C₂₂.PosSemidef) (A₂ : Matrix m n₂ ℝ)
    {u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)}
    (hu : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) (j : Fin (Fintype.card m)),
      (i : ℕ) = j → A₂.toEuclideanLin.singularValues i ≠ 0 →
        u j = A₂.toEuclideanLin.leftSingularVector i) (r : ℕ) :
    let v := A₂.toEuclideanLin.rightSingularBasis.reindex
      (finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := n₂)))
    ∫ ω, ‖(partialSpotlightProj u r * A₂).toEuclideanLin (X₂ ω)‖ ^ 2 ∂P =
      ∑ j : Fin (Fintype.card n₂) with r ≤ j.1,
        (A₂.toEuclideanLin.singularValues j.1) ^ 2 *
          ‖(CFC.sqrt C₂₂).toEuclideanLin (v j)‖ ^ 2 := by
  rw [integral_norm_sq_toEuclideanLin_eq_frobenius_sq_of_hasLaw hX₂ hC₂₂]
  exact frobenius_norm_sq_partialSpotlightProj_mul_sqrt A₂ hu r C₂₂

omit [Fintype m] [DecidableEq m] in
private lemma norm_sq_sqrt_toEuclideanLin_le {C₂₂ : Matrix n₂ n₂ ℝ} (hC₂₂ : C₂₂.PosSemidef)
    (w : EuclideanSpace ℝ n₂) :
    ‖(CFC.sqrt C₂₂).toEuclideanLin w‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) C₂₂‖ * ‖w‖ ^ 2 := by
  have hsqrt_symm : (CFC.sqrt C₂₂)ᴴ = CFC.sqrt C₂₂ :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C₂₂)).isHermitian.eq
  have hinner : ‖(CFC.sqrt C₂₂).toEuclideanLin w‖ ^ 2 =
      ⟪w, (Matrix.toEuclideanCLM (𝕜 := ℝ) C₂₂) w⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hsqrt_symm, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, CFC.sqrt_mul_sqrt_self C₂₂ hC₂₂.nonneg,
      Matrix.toEuclideanCLM_apply]
  rw [hinner]
  calc ⟪w, (Matrix.toEuclideanCLM (𝕜 := ℝ) C₂₂) w⟫ ≤
        ‖w‖ * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) C₂₂) w‖ := real_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) C₂₂‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg w)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) C₂₂‖ * ‖w‖ ^ 2 := by ring

/-- **Operator-norm upper bound on expected squared residual clutter**:
`E[‖P_r^⊥ A₂ X₂‖²] ≤ ‖C₂₂‖_2 * clutterTailSqSum A₂ r`. -/
theorem integral_norm_sq_partialSpotlightProj_clutter_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₂ : Ω → EuclideanSpace ℝ n₂} {C₂₂ : Matrix n₂ n₂ ℝ}
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 C₂₂) P) (hC₂₂ : C₂₂.PosSemidef) (A₂ : Matrix m n₂ ℝ)
    {u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)}
    (hu : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) (j : Fin (Fintype.card m)),
      (i : ℕ) = j → A₂.toEuclideanLin.singularValues i ≠ 0 →
        u j = A₂.toEuclideanLin.leftSingularVector i) (r : ℕ) :
    ∫ ω, ‖(partialSpotlightProj u r * A₂).toEuclideanLin (X₂ ω)‖ ^ 2 ∂P ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) C₂₂‖ * clutterTailSqSum A₂ r := by
  rw [integral_norm_sq_partialSpotlightProj_clutter_eq hX₂ hC₂₂ A₂ hu r,
    clutterTailSqSum_eq_sum_fin, Finset.mul_sum]
  let v := A₂.toEuclideanLin.rightSingularBasis.reindex
    (finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := n₂)))
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hle := norm_sq_sqrt_toEuclideanLin_le hC₂₂ (v j)
  rw [v.orthonormal.1 j, one_pow, mul_one] at hle
  calc (A₂.toEuclideanLin.singularValues j.1) ^ 2 * ‖(CFC.sqrt C₂₂).toEuclideanLin (v j)‖ ^ 2 ≤
        (A₂.toEuclideanLin.singularValues j.1) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) C₂₂‖ :=
      mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) C₂₂‖ * (A₂.toEuclideanLin.singularValues j.1) ^ 2 :=
      mul_comm _ _

/-- **Expected squared norm of partially projected whitened noise**: `E[‖P_r^⊥ E‖²] = card m - r`.
-/
theorem integral_norm_sq_partialSpotlightProj_noise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Ω → EuclideanSpace ℝ m}
    (hE : HasLaw E (multivariateGaussian 0 (1 : Matrix m m ℝ)) P)
    (u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m))
    {r : ℕ} (hr : r ≤ Fintype.card m) :
    ∫ ω, ‖(partialSpotlightProj u r).toEuclideanLin (E ω)‖ ^ 2 ∂P =
      (Fintype.card m : ℝ) - r := by
  rw [integral_norm_sq_toEuclideanLin_of_hasLaw hE Matrix.PosSemidef.one, Matrix.mul_one,
    ← Matrix.conjTranspose_eq_transpose_of_trivial,
    (isHermitian_partialSpotlightProj u r).eq,
    (isIdempotentElem_partialSpotlightProj u r).eq, trace_partialSpotlightProj u hr]

/-- Expected squared norm of unprojected whitened noise `E ~ N(0, I_m)` equals `card m`. -/
theorem integral_norm_sq_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → EuclideanSpace ℝ m}
    (hE : HasLaw E (multivariateGaussian 0 (1 : Matrix m m ℝ)) P) :
    ∫ ω, ‖E ω‖ ^ 2 ∂P = (Fintype.card m : ℝ) := by
  simpa only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.one_mul, Matrix.transpose_one,
    Matrix.trace_one] using
    integral_norm_sq_toEuclideanLin_of_hasLaw hE Matrix.PosSemidef.one (1 : Matrix m m ℝ)

/-- **Residual clutter domination by projected noise**: when `r < card m` and `R_r < 1`,
`E[‖P_r^⊥ A₂ X₂‖²] < E[‖P_r^⊥ E‖²]`. -/
theorem integral_clutter_lt_integral_noise_of_clutterNoiseRatio_lt_one {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {X₂ : Ω → EuclideanSpace ℝ n₂} {E : Ω → EuclideanSpace ℝ m} {C₂₂ : Matrix n₂ n₂ ℝ}
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 C₂₂) P) (hC₂₂ : C₂₂.PosSemidef)
    (hE : HasLaw E (multivariateGaussian 0 (1 : Matrix m m ℝ)) P) (A₂ : Matrix m n₂ ℝ)
    {u : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)}
    (hu : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) (j : Fin (Fintype.card m)),
      (i : ℕ) = j → A₂.toEuclideanLin.singularValues i ≠ 0 →
        u j = A₂.toEuclideanLin.leftSingularVector i)
    {r : ℕ} (hr : r < Fintype.card m) (hR : clutterNoiseRatio A₂ C₂₂ r < 1) :
    ∫ ω, ‖(partialSpotlightProj u r * A₂).toEuclideanLin (X₂ ω)‖ ^ 2 ∂P <
      ∫ ω, ‖(partialSpotlightProj u r).toEuclideanLin (E ω)‖ ^ 2 ∂P := by
  rw [integral_norm_sq_partialSpotlightProj_noise hE u hr.le]
  exact (integral_norm_sq_partialSpotlightProj_clutter_le hX₂ hC₂₂ A₂ hu r).trans_lt
    ((clutterNoiseRatio_lt_one_iff A₂ C₂₂ hr).mp hR)

/-- **Clutter SNR upper bound**: for `0 < Fintype.card m`, `clutterSNR A₂ X₂ E P ≤ R_0`. -/
theorem clutterSNR_le_clutterNoiseRatio_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₂ : Ω → EuclideanSpace ℝ n₂} {E : Ω → EuclideanSpace ℝ m} {C₂₂ : Matrix n₂ n₂ ℝ}
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 C₂₂) P) (hC₂₂ : C₂₂.PosSemidef)
    (hE : HasLaw E (multivariateGaussian 0 (1 : Matrix m m ℝ)) P)
    (A₂ : Matrix m n₂ ℝ) (hm : 0 < Fintype.card m) :
    clutterSNR A₂ X₂ E P ≤ clutterNoiseRatio A₂ C₂₂ 0 := by
  obtain ⟨u, hu⟩ := exists_complete_svd_orthonormalBasis A₂
  have hclutter := integral_norm_sq_partialSpotlightProj_clutter_le hX₂ hC₂₂ A₂ hu 0
  rw [partialSpotlightProj_zero, Matrix.one_mul] at hclutter
  rw [clutterSNR_def, clutterNoiseRatio_def, integral_norm_sq_noise hE, Nat.cast_zero, sub_zero]
  exact div_le_div_of_nonneg_right hclutter (by positivity)

end ProjectedExpectations

/-! ### 4. Concrete Witnesses -/

section Witnesses

private lemma norm_toEuclideanCLM_one_fin {n : ℕ} [NeZero n] :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
  rw [map_one]; exact ContinuousLinearMap.norm_id

/-- **Positive `Fin 3 × Fin 2` witness**: for `A₂` with singular values `3` and `1/2` and
`C₂₂ = 1`, we have `R_0 = 37/12 > 1`, `R_1 = 1/8 < 1`, and `R_2 = 0`. -/
theorem clutterNoiseRatio_fin_three_two_witness :
    let A₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i, j with | 0, 0 => 3 | 1, 1 => (1 / 2 : ℝ) | _, _ => 0
    let C₂₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    A₂.toEuclideanLin.singularValues 0 = 3 ∧ A₂.toEuclideanLin.singularValues 1 = 1 / 2 ∧
      clutterNoiseRatio A₂ C₂₂ 0 = 37 / 12 ∧ 1 < clutterNoiseRatio A₂ C₂₂ 0 ∧
      clutterNoiseRatio A₂ C₂₂ 1 = 1 / 8 ∧ clutterNoiseRatio A₂ C₂₂ 1 < 1 ∧
      clutterNoiseRatio A₂ C₂₂ 2 = 0 := by
  intro A₂ C₂₂
  let e := EuclideanSpace.basisFun (Fin 2) ℝ; let μ : Fin 2 → ℝ := ![9, (1 / 4 : ℝ)]
  have hμ : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢; norm_num
  have hgram : ∀ i : Fin 2,
      (LinearMap.adjoint A₂.toEuclideanLin ∘ₗ A₂.toEuclideanLin) (e i) = (μ i) • e i := fun i ↦ by
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    ext k; fin_cases i <;> fin_cases k <;>
      simp [e, A₂, μ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Function.swap] <;>
      norm_num
  have hσ0 : A₂.toEuclideanLin.singularValues 0 = 3 := by
    have hsq : A₂.toEuclideanLin.singularValues 0 ^ 2 = 9 := by
      simpa [μ] using A₂.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
        e hμ hgram 0
    nlinarith [A₂.toEuclideanLin.singularValues_nonneg 0]
  have hσ1 : A₂.toEuclideanLin.singularValues 1 = 1 / 2 := by
    have hsq : A₂.toEuclideanLin.singularValues 1 ^ 2 = 1 / 4 := by
      simpa [μ] using A₂.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
        e hμ hgram 1
    nlinarith [A₂.toEuclideanLin.singularValues_nonneg 1]
  have hC : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) C₂₂‖ = 1 := norm_toEuclideanCLM_one_fin
  have hR0 : clutterNoiseRatio A₂ C₂₂ 0 = 37 / 12 := by
    rw [clutterNoiseRatio_def, clutterTailSqSum_def, hC, Fintype.card_fin, Fintype.card_fin,
      show Finset.Ico 0 2 = ({0, 1} : Finset ℕ) by decide,
      Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), hσ0, hσ1]; norm_num
  have hR1 : clutterNoiseRatio A₂ C₂₂ 1 = 1 / 8 := by
    rw [clutterNoiseRatio_def, clutterTailSqSum_def, hC, Fintype.card_fin, Fintype.card_fin,
      show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide, Finset.sum_singleton, hσ1]; norm_num
  have hR2 : clutterNoiseRatio A₂ C₂₂ 2 = 0 := by
    rw [clutterNoiseRatio_def, clutterTailSqSum_eq_zero_of_card_le A₂ (by simp), mul_zero,
      zero_div]
  exact ⟨hσ0, hσ1, hR0, by linarith, hR1, by linarith, hR2⟩

/-- **Square sharpness witness** (`m = n₂ = 2`): for `A₂ = 2 • 1` and `C₂₂ = 1`, we have
`1 ≤ R_r` for every `r < 2`. -/
theorem clutterNoiseRatio_square_sharpness_witness :
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let C₂₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∀ r : ℕ, r < Fintype.card (Fin 2) → 1 ≤ clutterNoiseRatio A₂ C₂₂ r := by
  intro A₂ C₂₂ r hr
  let e := EuclideanSpace.basisFun (Fin 2) ℝ; let μ : Fin 2 → ℝ := fun _ ↦ 4
  have hgram : ∀ i : Fin 2,
      (LinearMap.adjoint A₂.toEuclideanLin ∘ₗ A₂.toEuclideanLin) (e i) = (μ i) • e i := fun i ↦ by
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    ext k; fin_cases i <;> fin_cases k <;> simp [e, A₂, μ] <;> norm_num
  have hsq0 : A₂.toEuclideanLin.singularValues 0 ^ 2 = 4 := by
    simpa [μ] using A₂.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      e (fun _ _ _ ↦ le_rfl) hgram 0
  have hsq1 : A₂.toEuclideanLin.singularValues 1 ^ 2 = 4 := by
    simpa [μ] using A₂.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      e (fun _ _ _ ↦ le_rfl) hgram 1
  have hC : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) C₂₂‖ = 1 := norm_toEuclideanCLM_one_fin
  rw [Fintype.card_fin] at hr
  interval_cases r
  · rw [clutterNoiseRatio_def, clutterTailSqSum_def, hC, Fintype.card_fin,
      show Finset.Ico 0 2 = ({0, 1} : Finset ℕ) by decide,
      Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), hsq0, hsq1]; norm_num
  · rw [clutterNoiseRatio_def, clutterTailSqSum_def, hC, Fintype.card_fin,
      show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide, Finset.sum_singleton, hsq1]; norm_num

end Witnesses

end Papers.arxiv_2509_15512
