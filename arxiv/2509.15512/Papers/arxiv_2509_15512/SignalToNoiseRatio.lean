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

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2509_15512.ForwardSpotlight
public import Papers.arxiv_2509_15512.SubspaceAngle
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Effect of Spotlight Projection on the Signal-to-Noise Ratio

Formalization of the Gaussian signal, clutter, and noise expected powers, full and spotlight
signal-to-noise ratios (`fullSNR`, `spotlightSNR`), Theorem 3.3 SNR comparison inequality, ideal
orthogonal SNR amplification, and concrete and sharpness witnesses from Section 3.4 of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512`
> (`ProjectionPaperRevision.tex`, lines 605–683).

For the subspace cosine angle `subspaceCosAngle`, orthogonal preservation
`spotlightProj A₂ * A₁ = A₁`, and columnwise Frobenius signal-power lower bound
`sq_mul_frobenius_norm_sq_le_spotlightProj_mul`, see `Papers.«arxiv-2509.15512».SubspaceAngle`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2509.15512»` and rely strictly on standard Lean
axioms.

- **Gaussian signal, clutter, and noise powers**: `integral_norm_sq_signal`,
  `integral_norm_sq_clutter_add_noise`, `integral_norm_sq_spotlightProj_signal`,
  `integral_norm_sq_spotlightProj_scaledNoise`.
- **Signal-to-noise ratios and comparison theorems**: `fullSNR` (`_def`, `_nonneg`, `_zero_left`,
  `_eq`), `spotlightSNR` (`_def`, `_nonneg`, `_zero_left`, `_eq`),
  `spotlightSNR_ge_div_scaledNoise`, `spotlightSNR_ge_mul_fullSNR`,
  `spotlightSNR_ge_mul_fullSNR_of_eq`, `spotlightSNR_eq_of_isOrtho`,
  `fullSNR_le_spotlightSNR_of_isOrtho`.
- **Concrete and sharpness witnesses**: `spotlightSNR_nonortho_fin_two_witness`,
  `spotlightSNR_ortho_fin_two_witness`, `clutter_noise_power_erratum_fin_two_witness`,
  `spotlightSNR_delta_le_one_sharpness_witness`.

## Source correspondence

- `ProjectionPaperRevision.tex` (Section 3.4):
  - Lines 607–608: `spotlightSNR_eq_of_isOrtho`, `fullSNR_le_spotlightSNR_of_isOrtho`.
  - Lines 613–628: `integral_norm_sq_signal`, `integral_norm_sq_clutter_add_noise`, `fullSNR`,
    `fullSNR_eq`.
  - Lines 653–673: `integral_norm_sq_spotlightProj_signal`,
    `integral_norm_sq_spotlightProj_scaledNoise`, `spotlightSNR`, `spotlightSNR_eq`,
    `spotlightSNR_ge_div_scaledNoise`.
  - Lines 675–682 (Theorem 3.3): `spotlightSNR_ge_mul_fullSNR`,
    `spotlightSNR_ge_mul_fullSNR_of_eq`.

## Formalization notes

- The SNR comparison theorems `spotlightSNR_ge_mul_fullSNR` and
  `spotlightSNR_ge_mul_fullSNR_of_eq` explicitly record the standing assumptions
  $\mathrm{rank}(A_2) < m$, $\sigma \neq 0$, independence of $X_2$ and $E$, and $0 < \delta \le 1$
  (since $\cos\theta = \sqrt{1 - \delta^2}$ presupposes $1 - \delta^2 \ge 0$). The formalization
  sharpness witness `spotlightSNR_delta_le_one_sharpness_witness` confirms that the explicit
  `δ ≤ 1` bound is required under totalized `Real.sqrt`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open MeasureTheory
open ProbabilityTheory (multivariateGaussian HasLaw IsGaussian IndepFun)
open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Gaussian Signal, Clutter, and Noise Expected Powers -/

section PowerIdentities

variable {Ω m n n₁ n₂ : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma trace_spotlightProj_eq_card_sub_rank [Fintype m] [DecidableEq m] [Fintype n₂]
    [DecidableEq n₂] (A₂ : Matrix m n₂ ℝ) :
    (spotlightProj A₂).trace = (Fintype.card m : ℝ) - (A₂.rank : ℝ) := by
  let W := LinearMap.range A₂.toEuclideanLin
  obtain ⟨hQ, hP⟩ := W.starProjectionMatrix_eq_conjTranspose_mul_of_orthonormalBasis
    (stdOrthonormalBasis ℝ W)
  have hclut : (clutterProj A₂).trace = (A₂.rank : ℝ) := by
    change W.starProjectionMatrix.trace = _
    rw [hP, Matrix.trace_mul_comm, hQ, Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast (Matrix.rank_eq_finrank_range_toEuclideanLin A₂).symm
  rw [spotlightProj_eq_one_sub_clutterProj, Matrix.trace_sub, Matrix.trace_one, hclut]

private lemma integral_norm_sq_multivariateGaussian_zero [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.PosSemidef) :
    ∫ x, ‖x‖ ^ 2 ∂multivariateGaussian 0 S = S.trace := by
  have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian 0 S) IsGaussian.memLp_two_id 0
  simpa only [sub_zero, ProbabilityTheory.integral_id_multivariateGaussian, norm_zero,
    zero_pow two_ne_zero, zero_add,
    TauCeti.Probability.covMatrix_multivariateGaussian _ hS] using h

private lemma integral_norm_sq_toEuclideanLin_of_hasLaw [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.PosSemidef)
    {X : Ω → EuclideanSpace ℝ n} (hX : HasLaw X (multivariateGaussian 0 D) P) :
    ∫ ω, ‖M.toEuclideanLin (X ω)‖ ^ 2 ∂P = (M * D * Mᵀ).trace := by
  classical
  have hmap : (multivariateGaussian 0 D).map (fun x ↦ M.toEuclideanLin x) =
      multivariateGaussian 0 (M * D * Mᵀ) := by
    simpa only [add_zero, map_zero] using
      TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ n) hD M 0
  have hMDM : (M * D * Mᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD.mul_mul_conjTranspose_same M
  have hlin_meas : Measurable (fun x : EuclideanSpace ℝ n ↦ M.toEuclideanLin x) :=
    M.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hnorm_meas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ m ↦ ‖y‖ ^ 2)
      ((multivariateGaussian 0 D).map (fun x ↦ M.toEuclideanLin x)) := by fun_prop
  calc ∫ ω, ‖M.toEuclideanLin (X ω)‖ ^ 2 ∂P
      = ∫ x, ‖M.toEuclideanLin x‖ ^ 2 ∂multivariateGaussian 0 D :=
        hX.integral_comp (f := fun x ↦ ‖M.toEuclideanLin x‖ ^ 2) (by fun_prop)
    _ = ∫ y, ‖y‖ ^ 2 ∂((multivariateGaussian 0 D).map (fun x ↦ M.toEuclideanLin x)) :=
        (integral_map hlin_meas.aemeasurable hnorm_meas).symm
    _ = (M * D * Mᵀ).trace := by rw [hmap, integral_norm_sq_multivariateGaussian_zero hMDM]

/-- Expected squared norm (power) of the Gaussian signal `A₁ X₁`: when `X₁ ~ N(0, D₁)` with
`D₁.PosSemidef`, `∫ ω, ‖A₁.toEuclideanLin (X₁ ω)‖ ^ 2 ∂P = ‖A₁ * CFC.sqrt D₁‖ ^ 2`. -/
theorem integral_norm_sq_signal [Fintype m] [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix m n₁ ℝ) {D₁ : Matrix n₁ n₁ ℝ} (hD₁ : D₁.PosSemidef)
    {X₁ : Ω → EuclideanSpace ℝ n₁} (hX₁ : HasLaw X₁ (multivariateGaussian 0 D₁) P) :
    ∫ ω, ‖A₁.toEuclideanLin (X₁ ω)‖ ^ 2 ∂P = ‖A₁ * CFC.sqrt D₁‖ ^ 2 := by
  rw [integral_norm_sq_toEuclideanLin_of_hasLaw A₁ hD₁ hX₁]
  have hfac : A₁ * D₁ * A₁ᵀ = (A₁ * CFC.sqrt D₁) * (A₁ * CFC.sqrt D₁)ᵀ := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A₁ (CFC.sqrt D₁),
      hD₁.sqrt_mul_transpose_sqrt]
  rw [hfac, Matrix.trace_mul_comm, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]

/-- Expected squared norm (power) of the combined clutter and scaled white observation noise
`A₂ X₂ + E`: when `X₂ ~ N(0, D₂)` (`D₂.PosSemidef`) and `E ~ N(0, σ² I)` are independent,
`∫ ω, ‖A₂.toEuclideanLin (X₂ ω) + E ω‖ ^ 2 ∂P = ‖A₂ * CFC.sqrt D₂‖ ^ 2 + card m * σ ^ 2`. -/
theorem integral_norm_sq_clutter_add_noise [Fintype m] [DecidableEq m] [Fintype n₂]
    [DecidableEq n₂] (A₂ : Matrix m n₂ ℝ) {D₂ : Matrix n₂ n₂ ℝ} (hD₂ : D₂.PosSemidef) (σ : ℝ)
    {X₂ : Ω → EuclideanSpace ℝ n₂} {E : Ω → EuclideanSpace ℝ m}
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 D₂) P)
    (hE : HasLaw E (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix m m ℝ))) P)
    (hIndep : IndepFun X₂ E P) :
    ∫ ω, ‖A₂.toEuclideanLin (X₂ ω) + E ω‖ ^ 2 ∂P =
      ‖A₂ * CFC.sqrt D₂‖ ^ 2 + (Fintype.card m : ℝ) * σ ^ 2 := by
  have hmap : HasLaw (fun x ↦ A₂.toEuclideanLin x)
      (multivariateGaussian 0 (A₂ * D₂ * A₂ᵀ)) (multivariateGaussian 0 D₂) :=
    ⟨by fun_prop, by
      simpa only [add_zero, map_zero] using
        TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ n₂) hD₂ A₂ 0⟩
  have hIndep' := hIndep.comp (by fun_prop : Measurable fun x ↦ A₂.toEuclideanLin x) measurable_id
  have hA₂D₂ : (A₂ * D₂ * A₂ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD₂.mul_mul_conjTranspose_same A₂
  have hσI : ((σ ^ 2) • (1 : Matrix m m ℝ)).PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hsumLaw : HasLaw (fun ω ↦ A₂.toEuclideanLin (X₂ ω) + E ω)
      (multivariateGaussian 0 (A₂ * D₂ * A₂ᵀ + (σ ^ 2) • (1 : Matrix m m ℝ))) P := by
    have hconv := hIndep'.hasLaw_fun_add (hmap.fun_comp hX₂) hE
    rwa [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hA₂D₂ hσI,
      add_zero] at hconv
  have htr : (A₂ * D₂ * A₂ᵀ).trace = ‖A₂ * CFC.sqrt D₂‖ ^ 2 := by
    rw [← integral_norm_sq_toEuclideanLin_of_hasLaw A₂ hD₂ hX₂,
      integral_norm_sq_signal A₂ hD₂ hX₂]
  have hint : ∫ ω, ‖A₂.toEuclideanLin (X₂ ω) + E ω‖ ^ 2 ∂P =
      ∫ y, ‖y‖ ^ 2 ∂multivariateGaussian 0 (A₂ * D₂ * A₂ᵀ + (σ ^ 2) • (1 : Matrix m m ℝ)) :=
    hsumLaw.integral_comp (f := fun y ↦ ‖y‖ ^ 2) (by fun_prop)
  rw [hint, integral_norm_sq_multivariateGaussian_zero (hA₂D₂.add hσI), Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, htr, Matrix.trace_one, mul_comm]

/-- Expected squared norm (power) of the spotlight-projected Gaussian signal
`(spotlightProj A₂ * A₁) X₁`: when `X₁ ~ N(0, D₁)` (`D₁.PosSemidef`), it equals
`‖(spotlightProj A₂ * A₁) * CFC.sqrt D₁‖ ^ 2`. -/
theorem integral_norm_sq_spotlightProj_signal [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ) {D₁ : Matrix n₁ n₁ ℝ} (hD₁ : D₁.PosSemidef)
    {X₁ : Ω → EuclideanSpace ℝ n₁} (hX₁ : HasLaw X₁ (multivariateGaussian 0 D₁) P) :
    ∫ ω, ‖(spotlightProj A₂ * A₁).toEuclideanLin (X₁ ω)‖ ^ 2 ∂P =
      ‖(spotlightProj A₂ * A₁) * CFC.sqrt D₁‖ ^ 2 :=
  integral_norm_sq_signal (spotlightProj A₂ * A₁) hD₁ hX₁

/-- Expected squared norm (power) of the spotlight-projected scaled white noise `P^\perp E`:
when `E ~ N(0, σ² I)`,
`∫ ω, ‖(spotlightProj A₂).toEuclideanLin (E ω)‖ ^ 2 ∂P = σ ^ 2 * (card m - rank A₂)`. -/
theorem integral_norm_sq_spotlightProj_scaledNoise [Fintype m] [DecidableEq m]
    [Fintype n₂] [DecidableEq n₂] (A₂ : Matrix m n₂ ℝ) (σ : ℝ)
    {E : Ω → EuclideanSpace ℝ m}
    (hE : HasLaw E (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix m m ℝ))) P) :
    ∫ ω, ‖(spotlightProj A₂).toEuclideanLin (E ω)‖ ^ 2 ∂P =
      σ ^ 2 * ((Fintype.card m : ℝ) - A₂.rank) := by
  have hσI : ((σ ^ 2) • (1 : Matrix m m ℝ)).PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hsymm : (spotlightProj A₂)ᵀ = spotlightProj A₂ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isHermitian_spotlightProj A₂).eq
  rw [integral_norm_sq_toEuclideanLin_of_hasLaw (spotlightProj A₂) hσI hE, hsymm, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, (isIdempotentElem_spotlightProj A₂).eq, Matrix.trace_smul,
    smul_eq_mul, trace_spotlightProj_eq_card_sub_rank]

end PowerIdentities

/-! ### 2. Signal-to-Noise Ratios and Comparison Theorem -/

section SignalToNoiseRatio

section FullSNR

variable {Ω m n₁ n₂ : Type*} [MeasurableSpace Ω] [Fintype m]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- Signal-to-noise ratio of the original full observation model `b = A₁ X₁ + (A₂ X₂ + E)`,
defined as the ratio of expected signal power to expected combined clutter-and-noise power. -/
noncomputable def fullSNR (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (X₁ : Ω → EuclideanSpace ℝ n₁) (X₂ : Ω → EuclideanSpace ℝ n₂)
    (E : Ω → EuclideanSpace ℝ m) (P : Measure Ω) : ℝ :=
  (∫ ω, ‖A₁.toEuclideanLin (X₁ ω)‖ ^ 2 ∂P) / (∫ ω, ‖A₂.toEuclideanLin (X₂ ω) + E ω‖ ^ 2 ∂P)

/-- Definitional formula for `fullSNR`. -/
theorem fullSNR_def (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (X₁ : Ω → EuclideanSpace ℝ n₁) (X₂ : Ω → EuclideanSpace ℝ n₂)
    (E : Ω → EuclideanSpace ℝ m) (P : Measure Ω) :
    fullSNR A₁ A₂ X₁ X₂ E P =
      (∫ ω, ‖A₁.toEuclideanLin (X₁ ω)‖ ^ 2 ∂P) /
        (∫ ω, ‖A₂.toEuclideanLin (X₂ ω) + E ω‖ ^ 2 ∂P) := rfl

/-- `fullSNR` is always nonnegative. -/
theorem fullSNR_nonneg (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (X₁ : Ω → EuclideanSpace ℝ n₁) (X₂ : Ω → EuclideanSpace ℝ n₂)
    (E : Ω → EuclideanSpace ℝ m) (P : Measure Ω) : 0 ≤ fullSNR A₁ A₂ X₁ X₂ E P :=
  div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

@[simp, grind =]
theorem fullSNR_zero_left (A₂ : Matrix m n₂ ℝ) (X₁ : Ω → EuclideanSpace ℝ n₁)
    (X₂ : Ω → EuclideanSpace ℝ n₂) (E : Ω → EuclideanSpace ℝ m) (P : Measure Ω) :
    fullSNR (0 : Matrix m n₁ ℝ) A₂ X₁ X₂ E P = 0 := by simp [fullSNR_def]

end FullSNR

section SpotlightSNR

variable {Ω m n₁ n₂ : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- Signal-to-noise ratio of the spotlight-projected observation model
`b' = (P^\perp A₁) X₁ + P^\perp E`, defined as the ratio of expected projected signal power to
expected projected noise power. -/
noncomputable def spotlightSNR (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (X₁ : Ω → EuclideanSpace ℝ n₁) (E : Ω → EuclideanSpace ℝ m) (P : Measure Ω) : ℝ :=
  (∫ ω, ‖(spotlightProj A₂ * A₁).toEuclideanLin (X₁ ω)‖ ^ 2 ∂P) /
    (∫ ω, ‖(spotlightProj A₂).toEuclideanLin (E ω)‖ ^ 2 ∂P)

/-- Definitional formula for `spotlightSNR`. -/
theorem spotlightSNR_def (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (X₁ : Ω → EuclideanSpace ℝ n₁) (E : Ω → EuclideanSpace ℝ m) (P : Measure Ω) :
    spotlightSNR A₁ A₂ X₁ E P =
      (∫ ω, ‖(spotlightProj A₂ * A₁).toEuclideanLin (X₁ ω)‖ ^ 2 ∂P) /
        (∫ ω, ‖(spotlightProj A₂).toEuclideanLin (E ω)‖ ^ 2 ∂P) := rfl

/-- `spotlightSNR` is always nonnegative. -/
theorem spotlightSNR_nonneg (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (X₁ : Ω → EuclideanSpace ℝ n₁) (E : Ω → EuclideanSpace ℝ m) (P : Measure Ω) :
    0 ≤ spotlightSNR A₁ A₂ X₁ E P :=
  div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

@[simp, grind =]
theorem spotlightSNR_zero_left (A₂ : Matrix m n₂ ℝ)
    (X₁ : Ω → EuclideanSpace ℝ n₁) (E : Ω → EuclideanSpace ℝ m) (P : Measure Ω) :
    spotlightSNR (0 : Matrix m n₁ ℝ) A₂ X₁ E P = 0 := by simp [spotlightSNR_def]

section SpotlightGaussian

variable {A₁ : Matrix m n₁ ℝ} {A₂ : Matrix m n₂ ℝ} {D₁ : Matrix n₁ n₁ ℝ} {D₂ : Matrix n₂ n₂ ℝ}
  {σ : ℝ} {P : Measure Ω} {X₁ : Ω → EuclideanSpace ℝ n₁} {X₂ : Ω → EuclideanSpace ℝ n₂}
  {E : Ω → EuclideanSpace ℝ m}

/-- Closed form of `fullSNR` for centered Gaussian signal `X₁ ~ N(0, D₁)`, Gaussian nuisance
`X₂ ~ N(0, D₂)`, and independent scaled white noise `E ~ N(0, σ² I)`. -/
theorem fullSNR_eq (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ) (hD₁ : D₁.PosSemidef)
    (hD₂ : D₂.PosSemidef) (σ : ℝ) (hX₁ : HasLaw X₁ (multivariateGaussian 0 D₁) P)
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 D₂) P)
    (hE : HasLaw E (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix m m ℝ))) P)
    (hIndep : IndepFun X₂ E P) :
    fullSNR A₁ A₂ X₁ X₂ E P =
      ‖A₁ * CFC.sqrt D₁‖ ^ 2 / (‖A₂ * CFC.sqrt D₂‖ ^ 2 + (Fintype.card m : ℝ) * σ ^ 2) := by
  rw [fullSNR_def, integral_norm_sq_signal A₁ hD₁ hX₁,
    integral_norm_sq_clutter_add_noise A₂ hD₂ σ hX₂ hE hIndep]

/-- Closed form of `spotlightSNR` for centered Gaussian signal `X₁ ~ N(0, D₁)` and scaled white
observation noise `E ~ N(0, σ² I)`. -/
theorem spotlightSNR_eq (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ) (hD₁ : D₁.PosSemidef) (σ : ℝ)
    (hX₁ : HasLaw X₁ (multivariateGaussian 0 D₁) P)
    (hE : HasLaw E (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix m m ℝ))) P) :
    spotlightSNR A₁ A₂ X₁ E P =
      ‖(spotlightProj A₂ * A₁) * CFC.sqrt D₁‖ ^ 2 /
        (σ ^ 2 * ((Fintype.card m : ℝ) - A₂.rank)) := by
  rw [spotlightSNR_def, integral_norm_sq_spotlightProj_signal A₁ A₂ hD₁ hX₁,
    integral_norm_sq_spotlightProj_scaledNoise A₂ σ hE]

/-- Lower bound on `spotlightSNR` in terms of the subspace angle parameter `δ` and the unprojected
signal power `‖A₁ * CFC.sqrt D₁‖ ^ 2`. -/
theorem spotlightSNR_ge_div_scaledNoise (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (hD₁ : D₁.PosSemidef) (σ : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hcos : subspaceCosAngle (LinearMap.range A₁.toEuclideanLin)
      (LinearMap.range A₂.toEuclideanLin) ≤ √(1 - δ ^ 2))
    (hrank : A₂.rank < Fintype.card m) (hσ : σ ≠ 0)
    (hX₁ : HasLaw X₁ (multivariateGaussian 0 D₁) P)
    (hE : HasLaw E (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix m m ℝ))) P) :
    δ ^ 2 * (‖A₁ * CFC.sqrt D₁‖ ^ 2 / (σ ^ 2 * ((Fintype.card m : ℝ) - A₂.rank))) ≤
      spotlightSNR A₁ A₂ X₁ E P := by
  rw [spotlightSNR_eq A₁ A₂ hD₁ σ hX₁ hE, mul_div_assoc']
  have hmr : (0 : ℝ) < (Fintype.card m : ℝ) - A₂.rank := sub_pos.mpr (by exact_mod_cast hrank)
  exact div_le_div_of_nonneg_right
    (sq_mul_frobenius_norm_sq_le_spotlightProj_mul A₁ A₂ (CFC.sqrt D₁) hδ0 hδ1 hcos)
    (mul_pos (sq_pos_of_ne_zero hσ) hmr).le

private lemma snr_ratio_pos {r k : ℕ} {c σ : ℝ} (hc : 0 ≤ c) (hr : r < k) (hσ : σ ≠ 0) :
    0 < c + (k : ℝ) * σ ^ 2 ∧ 0 < (k : ℝ) - r ∧ 0 < σ ^ 2 := by
  have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  exact ⟨add_pos_of_nonneg_of_pos hc (mul_pos hk hσ2), sub_pos.mpr (by exact_mod_cast hr), hσ2⟩

/-- **Spotlight SNR comparison inequality**: if `0 < δ ≤ 1` and the subspace cosine angle between
`\mathrm{range}(A_1)` and `\mathrm{range}(A_2)` is at most `√(1 - δ ^ 2)`, with
`A₂.rank < card m`, `σ ≠ 0`, positive-semidefinite prior covariances `D₁, D₂`, centered Gaussian
laws `X₁ ~ N(0, D₁)`, `X₂ ~ N(0, D₂)`, `E ~ N(0, σ² I)`, and `IndepFun X₂ E P`, then
`δ ^ 2 * ((‖A₂ * CFC.sqrt D₂‖ ^ 2 + card m * σ ^ 2) / ((card m - A₂.rank) * σ ^ 2)) * fullSNR ≤
spotlightSNR`. -/
theorem spotlightSNR_ge_mul_fullSNR (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (hD₁ : D₁.PosSemidef) (hD₂ : D₂.PosSemidef) (σ : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcos : subspaceCosAngle (LinearMap.range A₁.toEuclideanLin)
      (LinearMap.range A₂.toEuclideanLin) ≤ √(1 - δ ^ 2))
    (hrank : A₂.rank < Fintype.card m) (hσ : σ ≠ 0)
    (hX₁ : HasLaw X₁ (multivariateGaussian 0 D₁) P)
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 D₂) P)
    (hE : HasLaw E (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix m m ℝ))) P)
    (hIndep : IndepFun X₂ E P) :
    δ ^ 2 * ((‖A₂ * CFC.sqrt D₂‖ ^ 2 + (Fintype.card m : ℝ) * σ ^ 2) /
        (((Fintype.card m : ℝ) - A₂.rank) * σ ^ 2)) *
      fullSNR A₁ A₂ X₁ X₂ E P ≤ spotlightSNR A₁ A₂ X₁ E P := by
  obtain ⟨hden, hmr, hσ2⟩ := snr_ratio_pos (sq_nonneg ‖A₂ * CFC.sqrt D₂‖) hrank hσ
  have hlb := spotlightSNR_ge_div_scaledNoise A₁ A₂ hD₁ σ hδ0.le hδ1 hcos hrank hσ hX₁ hE
  rw [fullSNR_eq A₁ A₂ hD₁ hD₂ σ hX₁ hX₂ hE hIndep]
  have heq :
      δ ^ 2 * ((‖A₂ * CFC.sqrt D₂‖ ^ 2 + (Fintype.card m : ℝ) * σ ^ 2) /
          (((Fintype.card m : ℝ) - A₂.rank) * σ ^ 2)) *
        (‖A₁ * CFC.sqrt D₁‖ ^ 2 / (‖A₂ * CFC.sqrt D₂‖ ^ 2 + (Fintype.card m : ℝ) * σ ^ 2)) =
        δ ^ 2 * (‖A₁ * CFC.sqrt D₁‖ ^ 2 / (σ ^ 2 * ((Fintype.card m : ℝ) - A₂.rank))) := by
    field_simp [hden.ne', hmr.ne', hσ2.ne']
  rwa [heq]

/-- Corollary of `spotlightSNR_ge_mul_fullSNR` stated with exact equality
`subspaceCosAngle = √(1 - δ ^ 2)`. -/
theorem spotlightSNR_ge_mul_fullSNR_of_eq (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (hD₁ : D₁.PosSemidef) (hD₂ : D₂.PosSemidef) (σ : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcos : subspaceCosAngle (LinearMap.range A₁.toEuclideanLin)
      (LinearMap.range A₂.toEuclideanLin) = √(1 - δ ^ 2))
    (hrank : A₂.rank < Fintype.card m) (hσ : σ ≠ 0)
    (hX₁ : HasLaw X₁ (multivariateGaussian 0 D₁) P)
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 D₂) P)
    (hE : HasLaw E (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix m m ℝ))) P)
    (hIndep : IndepFun X₂ E P) :
    δ ^ 2 * ((‖A₂ * CFC.sqrt D₂‖ ^ 2 + (Fintype.card m : ℝ) * σ ^ 2) /
        (((Fintype.card m : ℝ) - A₂.rank) * σ ^ 2)) *
      fullSNR A₁ A₂ X₁ X₂ E P ≤ spotlightSNR A₁ A₂ X₁ E P :=
  spotlightSNR_ge_mul_fullSNR A₁ A₂ hD₁ hD₂ σ hδ0 hδ1 hcos.le hrank hσ hX₁ hX₂ hE hIndep

/-- **Ideal orthogonal case**: when `\mathrm{range}(A_1) \perp \mathrm{range}(A_2)`,
spotlight projection preserves the full signal and amplifies the SNR by the exact factor
`(‖A₂ * CFC.sqrt D₂‖ ^ 2 + card m * σ ^ 2) / ((card m - A₂.rank) * σ ^ 2)`. -/
theorem spotlightSNR_eq_of_isOrtho
    (hortho : LinearMap.range A₁.toEuclideanLin ⟂ LinearMap.range A₂.toEuclideanLin)
    (hD₁ : D₁.PosSemidef) (hD₂ : D₂.PosSemidef) (σ : ℝ) (hrank : A₂.rank < Fintype.card m)
    (hσ : σ ≠ 0) (hX₁ : HasLaw X₁ (multivariateGaussian 0 D₁) P)
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 D₂) P)
    (hE : HasLaw E (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix m m ℝ))) P)
    (hIndep : IndepFun X₂ E P) :
    spotlightSNR A₁ A₂ X₁ E P =
      ((‖A₂ * CFC.sqrt D₂‖ ^ 2 + (Fintype.card m : ℝ) * σ ^ 2) /
        (((Fintype.card m : ℝ) - A₂.rank) * σ ^ 2)) * fullSNR A₁ A₂ X₁ X₂ E P := by
  obtain ⟨hden, hmr, hσ2⟩ := snr_ratio_pos (sq_nonneg ‖A₂ * CFC.sqrt D₂‖) hrank hσ
  rw [spotlightSNR_eq A₁ A₂ hD₁ σ hX₁ hE, fullSNR_eq A₁ A₂ hD₁ hD₂ σ hX₁ hX₂ hE hIndep,
    spotlightProj_mul_eq_self_of_isOrtho hortho]
  have hden' : ‖A₂ * CFC.sqrt D₂‖ ^ 2 + (Fintype.card m : ℝ) * σ ^ 2 ≠ 0 := hden.ne'
  field_simp [hden', hmr.ne', hσ2.ne']
  rw [mul_div_cancel_right₀ _ (by rw [mul_comm]; exact hden')]

/-- In the ideal orthogonal case `\mathrm{range}(A_1) \perp \mathrm{range}(A_2)`, spotlight
projection never decreases the SNR: `fullSNR ≤ spotlightSNR`. -/
theorem fullSNR_le_spotlightSNR_of_isOrtho
    (hortho : LinearMap.range A₁.toEuclideanLin ⟂ LinearMap.range A₂.toEuclideanLin)
    (hD₁ : D₁.PosSemidef) (hD₂ : D₂.PosSemidef) (σ : ℝ) (hrank : A₂.rank < Fintype.card m)
    (hσ : σ ≠ 0) (hX₁ : HasLaw X₁ (multivariateGaussian 0 D₁) P)
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 D₂) P)
    (hE : HasLaw E (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix m m ℝ))) P)
    (hIndep : IndepFun X₂ E P) :
    fullSNR A₁ A₂ X₁ X₂ E P ≤ spotlightSNR A₁ A₂ X₁ E P := by
  rw [spotlightSNR_eq_of_isOrtho hortho hD₁ hD₂ σ hrank hσ hX₁ hX₂ hE hIndep]
  obtain ⟨_, hmr, hσ2⟩ := snr_ratio_pos (sq_nonneg ‖A₂ * CFC.sqrt D₂‖) hrank hσ
  have hge1 : 1 ≤ (‖A₂ * CFC.sqrt D₂‖ ^ 2 + (Fintype.card m : ℝ) * σ ^ 2) /
      (((Fintype.card m : ℝ) - A₂.rank) * σ ^ 2) := by
    rw [one_le_div (mul_pos hmr hσ2)]
    have hnn : 0 ≤ ‖A₂ * CFC.sqrt D₂‖ ^ 2 + (A₂.rank : ℝ) * σ ^ 2 := by positivity
    linarith
  exact (one_mul _).symm.trans_le
    (mul_le_mul_of_nonneg_right hge1 (fullSNR_nonneg A₁ A₂ X₁ X₂ E P))

end SpotlightGaussian

end SpotlightSNR

end SignalToNoiseRatio

/-! ### 3. Concrete and Sharpness Witnesses -/

section Witnesses

private lemma fin_two_vec_norm_sq (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma fin_two_vec_norm_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
  have hsq : ‖w‖ ^ 2 = 1 := by rw [fin_two_vec_norm_sq, h]
  nlinarith [norm_nonneg w]

private lemma frobenius_norm_sq_col_smul_one (a b c : ℝ) (hc : 0 ≤ c) :
    ‖(Matrix.of ![![a], ![b]] : Matrix (Fin 2) (Fin 1) ℝ) *
      CFC.sqrt (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))‖ ^ 2 = c * (a ^ 2 + b ^ 2) := by
  set M : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![a], ![b]]
  set S : Matrix (Fin 1) (Fin 1) ℝ := c • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul hc
  have hid : HasLaw id (multivariateGaussian 0 S) (multivariateGaussian 0 S) := HasLaw.id
  have htr : (M * S * Mᵀ).trace = ‖M * CFC.sqrt S‖ ^ 2 := by
    rw [← integral_norm_sq_toEuclideanLin_of_hasLaw M hS hid, integral_norm_sq_signal M hS hid]
  rw [← htr]
  simp only [M, S, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
    Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one]; ring

private lemma fin_two_product_model (D₁ D₂ : Matrix (Fin 1) (Fin 1) ℝ) (σ : ℝ) :
    let P := (multivariateGaussian 0 D₁).prod ((multivariateGaussian 0 D₂).prod
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))))
    HasLaw Prod.fst (multivariateGaussian 0 D₁) P ∧
      HasLaw (Prod.fst ∘ Prod.snd) (multivariateGaussian 0 D₂) P ∧
      HasLaw (Prod.snd ∘ Prod.snd)
        (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P ∧
      IndepFun (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P := by
  intro P
  have : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hX₂ : HasLaw (Prod.fst ∘ Prod.snd) (multivariateGaussian 0 D₂) P :=
    (MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_snd).hasLaw
  have hE : HasLaw (Prod.snd ∘ Prod.snd)
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P :=
    (MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd).hasLaw
  exact ⟨MeasureTheory.measurePreserving_fst.hasLaw, hX₂, hE,
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hX₂ hE).mpr
      MeasureTheory.measurePreserving_snd.hasLaw⟩

private lemma rank_col_fin_two {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (Matrix.of ![![a], ![b]] : Matrix (Fin 2) (Fin 1) ℝ).rank = 1 := by
  have hinj : Function.Injective (Matrix.of ![![a], ![b]] : Matrix (Fin 2) (Fin 1) ℝ).mulVec := by
    intro v w hvw; ext j; fin_cases j
    rcases hab with ha | hb
    · have h0 := congrFun hvw 0
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one,
        Matrix.cons_val_zero] at h0; exact mul_left_cancel₀ ha h0
    · have h1 := congrFun hvw 1
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one,
        Matrix.cons_val_one, Matrix.cons_val_zero] at h1; exact mul_left_cancel₀ hb h1
  simpa only [Fintype.card_fin] using (Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj

/-- Concrete non-orthogonal `Fin 2` witness (`A₁ = [1; 0]`, `A₂ = [1; 1]`, `D₁ = 1`, `D₂ = 4 • 1`,
`σ = 1`, `δ = 1 / √2`): verifies `subspaceCosAngle = 1 / √2 = √(1 - δ ^ 2)`, `rank A₂ = 1`,
`fullSNR = 1 / 10`, `spotlightSNR = 1 / 2`, the SNR comparison inequality, and strict SNR
improvement `fullSNR < spotlightSNR`. -/
theorem spotlightSNR_nonortho_fin_two_witness :
    let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let A₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let D₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D₂ : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
    let σ : ℝ := 1
    let δ : ℝ := 1 / √2
    let P := (multivariateGaussian 0 D₁).prod ((multivariateGaussian 0 D₂).prod
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))))
    subspaceCosAngle (LinearMap.range A₁.toEuclideanLin)
        (LinearMap.range A₂.toEuclideanLin) = 1 / √2 ∧
      1 / √2 = √(1 - δ ^ 2) ∧ A₂.rank = 1 ∧
      fullSNR A₁ A₂ Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P = 1 / 10 ∧
      spotlightSNR A₁ A₂ Prod.fst (Prod.snd ∘ Prod.snd) P = 1 / 2 ∧
      δ ^ 2 * ((‖A₂ * CFC.sqrt D₂‖ ^ 2 + (Fintype.card (Fin 2) : ℝ) * σ ^ 2) /
          (((Fintype.card (Fin 2) : ℝ) - A₂.rank) * σ ^ 2)) *
        fullSNR A₁ A₂ Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P ≤
        spotlightSNR A₁ A₂ Prod.fst (Prod.snd ∘ Prod.snd) P ∧
      fullSNR A₁ A₂ Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P <
        spotlightSNR A₁ A₂ Prod.fst (Prod.snd ∘ Prod.snd) P := by
  intro A₁ A₂ D₁ D₂ σ δ P
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hA₁_app (x : EuclideanSpace ℝ (Fin 1)) :
      A₁.toEuclideanLin x = WithLp.toLp 2 ![x 0, 0] := by
    ext i; fin_cases i <;> simp [A₁, Matrix.toLpLin_apply, dotProduct]
  have hA₂_app (y : EuclideanSpace ℝ (Fin 1)) :
      A₂.toEuclideanLin y = WithLp.toLp 2 ![y 0, y 0] := by
    ext i; fin_cases i <;> simp [A₂, Matrix.toLpLin_apply, dotProduct]
  have hcos : subspaceCosAngle (LinearMap.range A₁.toEuclideanLin)
      (LinearMap.range A₂.toEuclideanLin) = 1 / √2 := by
    rw [subspaceCosAngle_def]
    have hset : { r : ℝ | ∃ u ∈ LinearMap.range A₁.toEuclideanLin,
        ∃ v ∈ LinearMap.range A₂.toEuclideanLin,
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ r = |⟪u, v⟫_ℝ| } = {1 / √2} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hnu, hnv, rfl⟩
        have h1 : ‖A₁.toEuclideanLin x‖ ^ 2 = 1 := by rw [hnu, one_pow]
        have h2 : ‖A₂.toEuclideanLin y‖ ^ 2 = 1 := by rw [hnv, one_pow]
        rw [hA₁_app, fin_two_vec_norm_sq] at h1; rw [hA₂_app, fin_two_vec_norm_sq] at h2
        have hinner : ⟪A₁.toEuclideanLin x, A₂.toEuclideanLin y⟫_ℝ = x 0 * y 0 := by
          rw [hA₁_app, hA₂_app, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
        rw [hinner]
        have hsq : |x 0 * y 0| ^ 2 = (1 / √2) ^ 2 := by
          rw [sq_abs, mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two]; nlinarith
        nlinarith [sq_nonneg (|x 0 * y 0| - 1 / √2), abs_nonneg (x 0 * y 0),
          div_nonneg zero_le_one hsqrt2_pos.le]
      · rintro rfl
        refine ⟨A₁.toEuclideanLin (WithLp.toLp 2 ![1]), LinearMap.mem_range_self _ _,
          A₂.toEuclideanLin (WithLp.toLp 2 ![1 / √2]), LinearMap.mem_range_self _ _, ?_, ?_, ?_⟩
        · rw [hA₁_app]; exact fin_two_vec_norm_eq_one (by norm_num)
        · rw [hA₂_app]; apply fin_two_vec_norm_eq_one
          simp only [Matrix.cons_val_zero]
          rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
        · rw [hA₁_app, hA₂_app, PiLp.inner_apply, Fin.sum_univ_two]
          simp [abs_of_pos hsqrt2_pos]
    rw [hset, csSup_singleton]
  have hδ_eq : 1 / √2 = √(1 - δ ^ 2) := by
    have hrad : 1 - δ ^ 2 = (1 / √2) ^ 2 := by
      dsimp only [δ]; rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
    rw [hrad, Real.sqrt_sq (by positivity)]
  have hrank : A₂.rank = 1 := rank_col_fin_two (Or.inl one_ne_zero)
  have hD₁ : D₁.PosSemidef := Matrix.PosSemidef.one
  have hD₂ : D₂.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 4)
  obtain ⟨hX₁, hX₂, hE, hIndep⟩ := fin_two_product_model D₁ D₂ σ
  have hsig : ‖A₁ * CFC.sqrt D₁‖ ^ 2 = 1 := by
    simpa [A₁, D₁] using frobenius_norm_sq_col_smul_one 1 0 1 zero_le_one
  have hclut : ‖A₂ * CFC.sqrt D₂‖ ^ 2 = 8 := by
    simpa [A₂, D₂] using (frobenius_norm_sq_col_smul_one 1 1 4 (by norm_num)).trans (by norm_num)
  have hA₂_inj : Function.Injective A₂.mulVec := by
    intro v w hvw; ext j; fin_cases j
    simpa [A₂, Matrix.mulVec, dotProduct] using congrFun hvw 0
  have hA₂g_inv : (A₂ᴴ * A₂)⁻¹ = Matrix.of ![![(1 / 2 : ℝ)]] := by
    have hg : A₂ᴴ * A₂ = Matrix.of ![![(2 : ℝ)]] := by
      ext i j; fin_cases i; fin_cases j; simp [A₂, Matrix.mul_apply]; norm_num
    rw [hg, Matrix.inv_def, Matrix.det_fin_one_of]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.adjugate_fin_one]
  have hP : clutterProj A₂ = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := by
    rw [clutterProj_eq_of_mulVec_injective hA₂_inj, hA₂g_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, Matrix.mul_apply]
  have hPperp : spotlightProj A₂ = Matrix.of ![![(1 / 2 : ℝ), -1 / 2], ![-1 / 2, 1 / 2]] := by
    rw [spotlightProj_eq_one_sub_clutterProj, hP]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hsp : spotlightProj A₂ * A₁ = Matrix.of ![![(1 / 2 : ℝ)], ![-1 / 2]] := by
    rw [hPperp]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hpsig : ‖(spotlightProj A₂ * A₁) * CFC.sqrt D₁‖ ^ 2 = 1 / 2 := by
    rw [hsp]
    simpa [D₁] using
      (frobenius_norm_sq_col_smul_one (1 / 2) (-1 / 2) 1 zero_le_one).trans (by norm_num)
  have hfull :
      fullSNR A₁ A₂ Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P = 1 / 10 := by
    rw [fullSNR_eq A₁ A₂ hD₁ hD₂ σ hX₁ hX₂ hE hIndep, hsig, hclut]; simp [σ]; norm_num
  have hspot : spotlightSNR A₁ A₂ Prod.fst (Prod.snd ∘ Prod.snd) P = 1 / 2 := by
    rw [spotlightSNR_eq A₁ A₂ hD₁ σ hX₁ hE, hpsig, hrank]; simp [σ]; norm_num
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]; rw [div_le_one hsqrt2_pos, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hthm := spotlightSNR_ge_mul_fullSNR_of_eq A₁ A₂ hD₁ hD₂ σ (by positivity) hδ1
    (hcos.trans hδ_eq) (by rw [hrank]; simp) one_ne_zero hX₁ hX₂ hE hIndep
  exact ⟨hcos, hδ_eq, hrank, hfull, hspot, hthm, by rw [hfull, hspot]; norm_num⟩

/-- Concrete orthogonal `Fin 2` witness (`A₁ = [1; 0]`, `A₂ = [0; 1]`, `D₁ = 1`, `D₂ = 4 • 1`,
`σ = 1`, `δ = 1`): verifies orthogonality, `subspaceCosAngle = 0`, `spotlightProj A₂ * A₁ = A₁`,
`fullSNR = 1 / 6`, `spotlightSNR = 1`, and strict SNR improvement. -/
theorem spotlightSNR_ortho_fin_two_witness :
    let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let A₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let D₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D₂ : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
    let σ : ℝ := 1
    let P := (multivariateGaussian 0 D₁).prod ((multivariateGaussian 0 D₂).prod
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))))
    LinearMap.range A₁.toEuclideanLin ⟂ LinearMap.range A₂.toEuclideanLin ∧
      subspaceCosAngle (LinearMap.range A₁.toEuclideanLin)
        (LinearMap.range A₂.toEuclideanLin) = 0 ∧ spotlightProj A₂ * A₁ = A₁ ∧
      fullSNR A₁ A₂ Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P = 1 / 6 ∧
      spotlightSNR A₁ A₂ Prod.fst (Prod.snd ∘ Prod.snd) P = 1 ∧
      fullSNR A₁ A₂ Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P <
        spotlightSNR A₁ A₂ Prod.fst (Prod.snd ∘ Prod.snd) P := by
  intro A₁ A₂ D₁ D₂ σ P
  have hortho : LinearMap.range A₁.toEuclideanLin ⟂ LinearMap.range A₂.toEuclideanLin := by
    rw [Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [A₁, A₂, Matrix.toLpLin_apply, dotProduct]
  have hrank : A₂.rank = 1 := rank_col_fin_two (Or.inr one_ne_zero)
  have hD₁ : D₁.PosSemidef := Matrix.PosSemidef.one
  have hD₂ : D₂.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 4)
  obtain ⟨hX₁, hX₂, hE, hIndep⟩ := fin_two_product_model D₁ D₂ σ
  have hsig : ‖A₁ * CFC.sqrt D₁‖ ^ 2 = 1 := by
    simpa [A₁, D₁] using frobenius_norm_sq_col_smul_one 1 0 1 zero_le_one
  have hclut : ‖A₂ * CFC.sqrt D₂‖ ^ 2 = 4 := by
    simpa [A₂, D₂] using (frobenius_norm_sq_col_smul_one 0 1 4 (by norm_num)).trans (by norm_num)
  have hfull :
      fullSNR A₁ A₂ Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P = 1 / 6 := by
    rw [fullSNR_eq A₁ A₂ hD₁ hD₂ σ hX₁ hX₂ hE hIndep, hsig, hclut]; simp [σ]; norm_num
  have hspot : spotlightSNR A₁ A₂ Prod.fst (Prod.snd ∘ Prod.snd) P = 1 := by
    rw [spotlightSNR_eq_of_isOrtho hortho hD₁ hD₂ σ (by rw [hrank]; simp) one_ne_zero
        hX₁ hX₂ hE hIndep, hclut, hrank, hfull]; simp [σ]; norm_num
  exact ⟨hortho, (subspaceCosAngle_eq_zero_iff _ _).mpr hortho,
    spotlightProj_mul_eq_self_of_isOrtho hortho, hfull, hspot,
    by rw [hfull, hspot]; norm_num⟩

/-- Compiling witness refuting the missing square root in the clutter-plus-noise power formula
(Section 3.4, line 621): for `A₂ = 1`, `D₂ = 4 • 1` on `Fin 2`, and `σ = 1`,
`‖A₂ * D₂‖ ^ 2 = 32 ≠ 8 = ‖A₂ * CFC.sqrt D₂‖ ^ 2`, and the true expected power `10` differs
from `‖A₂ * D₂‖ ^ 2 + 2 * σ ^ 2 = 34`. -/
theorem clutter_noise_power_erratum_fin_two_witness :
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D₂ : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
    let σ : ℝ := 1
    let P := (multivariateGaussian 0 D₂).prod
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    D₂.PosSemidef ∧ ‖A₂ * D₂‖ ^ 2 = 32 ∧ ‖A₂ * CFC.sqrt D₂‖ ^ 2 = 8 ∧
      ‖A₂ * D₂‖ ^ 2 ≠ ‖A₂ * CFC.sqrt D₂‖ ^ 2 ∧
      ∫ ω, ‖A₂.toEuclideanLin (Prod.fst ω) + Prod.snd ω‖ ^ 2 ∂P = 10 ∧
      ∫ ω, ‖A₂.toEuclideanLin (Prod.fst ω) + Prod.snd ω‖ ^ 2 ∂P ≠
        ‖A₂ * D₂‖ ^ 2 + (Fintype.card (Fin 2) : ℝ) * σ ^ 2 := by
  intro A₂ D₂ σ P
  have hD₂ : D₂.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 4)
  have hAD₂ : ‖A₂ * D₂‖ ^ 2 = 32 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [A₂, D₂, Fin.sum_univ_two]; norm_num
  have hX₂ : HasLaw Prod.fst (multivariateGaussian 0 D₂) P :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hE : HasLaw Prod.snd
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hAsqrt : ‖A₂ * CFC.sqrt D₂‖ ^ 2 = 8 := by
    rw [← integral_norm_sq_signal A₂ hD₂ hX₂,
      integral_norm_sq_toEuclideanLin_of_hasLaw A₂ hD₂ hX₂]
    simp [A₂, D₂, Matrix.trace]; norm_num
  have hIndep : IndepFun Prod.fst Prod.snd P :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hX₂ hE).mpr HasLaw.id
  have hint : ∫ ω, ‖A₂.toEuclideanLin (Prod.fst ω) + Prod.snd ω‖ ^ 2 ∂P = 10 := by
    rw [integral_norm_sq_clutter_add_noise A₂ hD₂ σ hX₂ hE hIndep, hAsqrt]; simp [σ]; norm_num
  exact ⟨hD₂, hAD₂, hAsqrt, by rw [hAD₂, hAsqrt]; norm_num, hint,
    by rw [hint, hAD₂]; simp [σ]; norm_num⟩

/-- Formalization sharpness and non-vacuity witness for the explicit `δ ≤ 1` hypothesis in Lean
when writing `cos θ = √(1 - δ ^ 2)`: on orthogonal `Fin 2` subspaces with `δ = 2 > 0`,
`√(1 - 2 ^ 2) = 0 = cos θ` holds under totalized `Real.sqrt`, while both the projection lower
bound and the spotlight SNR comparison inequality fail. -/
theorem spotlightSNR_delta_le_one_sharpness_witness :
    let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let A₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let D₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let σ : ℝ := 1
    let δ : ℝ := 2
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let P := (multivariateGaussian 0 D₁).prod ((multivariateGaussian 0 D₂).prod
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))))
    0 < δ ∧ √(1 - δ ^ 2) = 0 ∧
      subspaceCosAngle (LinearMap.range A₁.toEuclideanLin)
        (LinearMap.range A₂.toEuclideanLin) = √(1 - δ ^ 2) ∧
      A₂.rank < Fintype.card (Fin 2) ∧ u ∈ LinearMap.range A₁.toEuclideanLin ∧
      ¬ (δ ^ 2 * ‖u‖ ^ 2 ≤ ‖(LinearMap.range A₂.toEuclideanLin)ᗮ.starProjection u‖ ^ 2) ∧
      ¬ (δ ^ 2 * ((‖A₂ * CFC.sqrt D₂‖ ^ 2 + (Fintype.card (Fin 2) : ℝ) * σ ^ 2) /
            (((Fintype.card (Fin 2) : ℝ) - A₂.rank) * σ ^ 2)) *
          fullSNR A₁ A₂ Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P ≤
          spotlightSNR A₁ A₂ Prod.fst (Prod.snd ∘ Prod.snd) P) := by
  intro A₁ A₂ D₁ D₂ σ δ u P
  have hsqrt : √(1 - δ ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num [δ])
  have hortho : LinearMap.range A₁.toEuclideanLin ⟂ LinearMap.range A₂.toEuclideanLin :=
    spotlightSNR_ortho_fin_two_witness.1
  have hrank : A₂.rank = 1 := rank_col_fin_two (Or.inr one_ne_zero)
  have hu_mem : u ∈ LinearMap.range A₁.toEuclideanLin :=
    ⟨WithLp.toLp 2 ![1], by ext i; fin_cases i <;> simp [A₁, u, Matrix.toLpLin_apply]⟩
  have hu_proj : (LinearMap.range A₂.toEuclideanLin)ᗮ.starProjection u = u :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.isOrtho_iff_le.mp hortho hu_mem)
  have hnot_geom : ¬ (δ ^ 2 * ‖u‖ ^ 2 ≤
      ‖(LinearMap.range A₂.toEuclideanLin)ᗮ.starProjection u‖ ^ 2) := by
    rw [hu_proj, fin_two_vec_norm_sq]; norm_num [δ]
  obtain ⟨hX₁, hX₂, hE, hIndep⟩ := fin_two_product_model D₁ D₂ σ
  have hsig : ‖A₁ * CFC.sqrt D₁‖ ^ 2 = 1 := by
    simpa [A₁, D₁] using frobenius_norm_sq_col_smul_one 1 0 1 zero_le_one
  have hclut : ‖A₂ * CFC.sqrt D₂‖ ^ 2 = 1 := by
    simpa [A₂, D₂] using frobenius_norm_sq_col_smul_one 0 1 1 zero_le_one
  have hfull :
      fullSNR A₁ A₂ Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P = 1 / 3 := by
    rw [fullSNR_eq A₁ A₂ Matrix.PosSemidef.one Matrix.PosSemidef.one σ hX₁ hX₂ hE hIndep,
      hsig, hclut]; simp [σ]; norm_num
  have hspot : spotlightSNR A₁ A₂ Prod.fst (Prod.snd ∘ Prod.snd) P = 1 := by
    rw [spotlightSNR_eq_of_isOrtho hortho Matrix.PosSemidef.one Matrix.PosSemidef.one σ
        (by rw [hrank]; simp) one_ne_zero hX₁ hX₂ hE hIndep, hclut, hrank, hfull]
    simp [σ]; norm_num
  refine ⟨by norm_num [δ], hsqrt,
    by rw [hsqrt, (subspaceCosAngle_eq_zero_iff _ _).mpr hortho],
    by rw [hrank]; simp, hu_mem, hnot_geom, ?_⟩
  rw [hclut, hrank, hfull, hspot]; simp [δ, σ]; norm_num

end Witnesses

end Papers.arxiv_2509_15512
