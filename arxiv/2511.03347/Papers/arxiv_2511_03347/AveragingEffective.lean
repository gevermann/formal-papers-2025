module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03347.NoiseConversion
public import Papers.arxiv_2511_03347.OneDimLangevin

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2511_03347.SymmetricFlux

/-!
# Slow-Fast Langevin Averaging and Effective 1D Coefficients

This module formalizes the two-dimensional slow-fast Klimontovich Langevin system and the
one-dimensional effective averaging coefficients and their Klimontovich reformulation from Sections
4.1 and 4.2 of Ayala, Dirr, Pavliotis, and Zimmer (`arXiv:2511.03347v1`) under standard Lean
axioms.

## Main declarations

* Section 4.1 (`main.tex:724-755`): `Papers.arxiv_2511_03347.slowFast2DVol`,
  `Papers.arxiv_2511_03347.slowFast2DDrift`, `Papers.arxiv_2511_03347.slowFast2DGenerator`,
  `Papers.arxiv_2511_03347.euclideanRowDiv_diffusionMatrix_slowFast2DVol`,
  `Papers.arxiv_2511_03347.isReversibleFor_langevin_klimontovich_of_cond`,
  `Papers.arxiv_2511_03347.isReversibleFor_slowFast2DGenerator`,
  `Papers.arxiv_2511_03347.IsSlowFastConfining`,
  `Papers.arxiv_2511_03347.isReversibleFor_fastLangevin1D`.
* Section 4.2 (`\label{sec:slow-fast-gen}`, `main.tex:756-786`): `marginalPartitionZ`,
  `effectiveSigmaSq`, `effectiveSigma`, `effectiveDrift`, `deriv_effectiveSigmaSq`,
  `effectiveItoGenerator_eq_langevin1D_klimontovich`, `isReversibleFor_effective_langevin1D`,
  `not_deriv_effectiveSigmaSq_add_paper_eq`, `not_neg_klimontovich_drift_paper_eq`
  (in `Papers.arxiv_2511_03347`).

## Source correspondence

Corresponds to `main.tex` lines `724-786` (§4.1–§4.2).

## Formalization Notes

Two Case-1 sign errors in `arXiv:2511.03347v1` are repaired and disproved on the smooth uniformly
elliptic confining Gaussian witness ($V(x,y) = \frac{1}{2}(x^2+y^2)$, $\sigma_1 \equiv 1$):
1. `main.tex:773`: $\partial_x (\bar{\sigma}_1^2) = \bar{b} - \bar{\sigma}_1^2 (\partial_x Z_V /
   Z_V)$ (`deriv_effectiveSigmaSq`, disproved `+` at $x=1$ in
   `not_deriv_effectiveSigmaSq_add_paper_eq`).
2. `main.tex:777`: effective Klimontovich drift is $+\bar{\sigma}_1^2 \partial_x \ln Z_V$
   (`effectiveItoGenerator_eq_langevin1D_klimontovich`, disproved `-` in
   `not_neg_klimontovich_drift_paper_eq`).
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Matrix Set ProbabilityTheory
open scoped ContDiff

/-! ### Private analytic and algebraic helpers -/

private lemma hasDerivAt_update_coord {d : ℕ} {F : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (i : Fin d) (hF : DifferentiableAt ℝ F x) :
    HasDerivAt (fun t ↦ F (Function.update x i t)) (coordPartial i F x) (x i) := by
  rw [coordPartial_eq_deriv_update]
  have hFx : DifferentiableAt ℝ F (Function.update x i (x i)) := by rwa [Function.update_eq_self]
  exact (hFx.comp (x i) (differentiable_update_coord x i (x i))).hasDerivAt

private lemma coordPartial_sq {d : ℕ} (i : Fin d) {F : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F x) :
    coordPartial i (fun y ↦ F y ^ 2) x = 2 * F x * coordPartial i F x := by
  rw [coordPartial_eq_deriv_update]
  simpa [two_mul, pow_one, mul_assoc] using ((hasDerivAt_update_coord i hF).fun_pow 2).deriv

private lemma symmetricFluxGenerator_const_mul_density {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (p : (Fin d → ℝ) → ℝ) (hp : ∀ x, p x ≠ 0)
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    symmetricFluxGenerator (fun y ↦ c * p y) M f x = symmetricFluxGenerator p M f x := by
  simp only [symmetricFluxGenerator_apply, vecDiv_apply]
  have hterm : ∀ i : Fin d,
      coordPartial i (fun y ↦ (c * p y) * ∑ j : Fin d, M y i j * coordPartial j f y) x =
        c * coordPartial i (fun y ↦ p y * ∑ j : Fin d, M y i j * coordPartial j f y) x := fun i ↦ by
    have hfn : (fun y ↦ (c * p y) * ∑ j : Fin d, M y i j * coordPartial j f y) =
        fun y ↦ c * (p y * ∑ j : Fin d, M y i j * coordPartial j f y) := funext fun _ ↦ by ring
    rw [hfn, coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
    exact deriv_const_mul_field c
  simp_rw [hterm, ← Finset.mul_sum, mul_inv]; have hpx := hp x; field_simp [hc, hpx]

private lemma langevinLambdaGenerator_klimontovich_eq_symmetricFluxGenerator {d m : ℕ}
    {V : (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hV : ContDiff ℝ 1 V)
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), ContDiff ℝ 1 (fun y ↦ σ y i ℓ)) (hf : ContDiff ℝ 2 f)
    (hklim : euclideanRowDiv (diffusionMatrix σ) x =
      (2 : ℝ) • (σ x *ᵥ euclideanRowDiv (fun y ↦ (σ y).transpose) x)) :
    langevinLambdaGenerator 1 V σ f x =
      symmetricFluxGenerator (fun y ↦ Real.exp (-V y)) (diffusionMatrix σ) f x := by
  have hdV := hV.differentiable one_ne_zero; have hdf := hf.differentiable two_ne_zero
  have hdp : Differentiable ℝ (fun y ↦ Real.exp (-V y)) := Real.differentiable_exp.comp hdV.neg
  have hdM : ∀ i j : Fin d, Differentiable ℝ (fun y ↦ diffusionMatrix σ y i j) := fun i j ↦ by
    have heq : (fun y ↦ diffusionMatrix σ y i j) = fun y ↦ ∑ ℓ : Fin m, σ y i ℓ * σ y j ℓ :=
      funext fun y ↦ diffusionMatrix_entry σ y i j
    rw [heq]; exact Differentiable.fun_sum fun ℓ _ ↦
      ((hσ i ℓ).differentiable one_ne_zero).mul ((hσ j ℓ).differentiable one_ne_zero)
  have hcp_p : ∀ i : Fin d, coordPartial i (fun y ↦ Real.exp (-V y)) x =
      -coordPartial i V x * Real.exp (-V x) := fun i ↦ by
    rw [coordPartial_eq_deriv_update]
    simpa [mul_comm] using (HasDerivAt.exp (hasDerivAt_update_coord i (hdV x)).neg).deriv
  have hdj : ∀ j : Fin d, Differentiable ℝ (coordPartial j f) := fun j ↦ by
    have heq : coordPartial j f =
        fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) (fderiv ℝ f y) :=
      funext fun y ↦ by rw [coordPartial_apply, (hdf y).lineDeriv_eq_fderiv]; rfl
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).differentiable.comp
      ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero)
  have hcp_term : ∀ i : Fin d, coordPartial i (fun y ↦ Real.exp (-V y) *
      ∑ j : Fin d, diffusionMatrix σ y i j * coordPartial j f y) x = Real.exp (-V x) *
        ((-coordPartial i V x) * (∑ j : Fin d, diffusionMatrix σ x i j * coordPartial j f x) +
          ∑ j : Fin d, (coordPartial i (fun y ↦ diffusionMatrix σ y i j) x * coordPartial j f x +
            diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x)) := fun i ↦ by
    rw [coordPartial_eq_deriv_update]
    have hsum_d : HasDerivAt (fun t ↦ ∑ j : Fin d,
          diffusionMatrix σ (Function.update x i t) i j * coordPartial j f (Function.update x i t))
        (∑ j : Fin d, (coordPartial i (fun y ↦ diffusionMatrix σ y i j) x * coordPartial j f x +
          diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x)) (x i) :=
      HasDerivAt.fun_sum fun j _ ↦ by simpa only [Function.update_eq_self] using
        (hasDerivAt_update_coord i (hdM i j x)).fun_mul (hasDerivAt_update_coord i (hdj j x))
    rw [((hasDerivAt_update_coord i (hdp x)).fun_mul hsum_d).deriv]
    simp only [Function.update_eq_self, hcp_p i]; ring
  rw [symmetricFluxGenerator_apply, vecDiv_apply]; simp_rw [hcp_term, ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul,
    langevinLambdaGenerator_eq_coord_sum]
  have hdrift : ∀ j : Fin d, langevinLambdaDrift 1 V σ x j =
      -(diffusionMatrix σ x *ᵥ euclidGrad V x) j + euclideanRowDiv (diffusionMatrix σ) x j :=
    fun j ↦ by
      simp only [langevinLambdaDrift_apply, noiseConvertedDrift_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, noiseDriftCorrection_apply, Pi.sub_apply, Pi.neg_apply]
      have hklim_j := congrFun hklim j; simp only [Pi.smul_apply, smul_eq_mul] at hklim_j
      rw [hklim_j]; ring
  have hsym : ∀ i j : Fin d, diffusionMatrix σ x i j = diffusionMatrix σ x j i := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (diffusionMatrix_isSymm σ x) j) i
  have hgrad_sum : (∑ j : Fin d, -(diffusionMatrix σ x *ᵥ euclidGrad V x) j * coordPartial j f x) =
      ∑ i : Fin d, -coordPartial i V x *
        ∑ j : Fin d, diffusionMatrix σ x i j * coordPartial j f x := by
    have hL : (∑ j : Fin d, -(diffusionMatrix σ x *ᵥ euclidGrad V x) j * coordPartial j f x) =
        ∑ j : Fin d, ∑ i : Fin d, -(diffusionMatrix σ x j i * coordPartial i V x *
          coordPartial j f x) := Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.mulVec, dotProduct, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [euclidGrad_apply]
    rw [hL, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hsym i j]; ring
  have hdiv_sum : (∑ j : Fin d, euclideanRowDiv (diffusionMatrix σ) x j * coordPartial j f x) =
      ∑ i : Fin d, ∑ j : Fin d,
        coordPartial i (fun y ↦ diffusionMatrix σ y i j) x * coordPartial j f x := by
    simp only [euclideanRowDiv_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hM_eq : (fun y ↦ diffusionMatrix σ y j i) = fun y ↦ diffusionMatrix σ y i j :=
      funext fun y ↦ by
        simpa [Matrix.transpose_apply] using congrFun (congrFun (diffusionMatrix_isSymm σ y) i) j
    rw [hM_eq]
  simp only [hdrift, add_mul, Finset.sum_add_distrib, hgrad_sum, hdiv_sum]; ring

/-- Multivariate Euclidean flat-Gibbs reversibility criterion for the Klimontovich generator
($\lambda = 1$): if $\nabla \cdot (\sigma \sigma^\top) = 2\sigma (\nabla \cdot \sigma^\top)$
everywhere, then `langevinLambdaGenerator 1 V σ` is reversible on $C_c^\infty(\mathbb{R}^d)$ with
respect to $Z_V^{-1} e^{-V(x)}\,\mathrm{d}x$. -/
theorem isReversibleFor_langevin_klimontovich_of_cond {d m : ℕ} {Z_V : ℝ}
    (hZ : 0 < Z_V) {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 1 V)
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), ContDiff ℝ 1 (fun y ↦ σ y i ℓ))
    (hklim : ∀ x : Fin d → ℝ, euclideanRowDiv (diffusionMatrix σ) x =
      (2 : ℝ) • (σ x *ᵥ euclideanRowDiv (fun y ↦ (σ y).transpose) x)) :
    IsReversibleFor (langevinLambdaGenerator 1 V σ) (smoothCompactSupport d)
      (volume.withDensity (fun y ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V y)))) := by
  have hM_c1 : ∀ i j : Fin d, ContDiff ℝ 1 (fun y ↦ diffusionMatrix σ y i j) := fun i j ↦ by
    have heq : (fun y ↦ diffusionMatrix σ y i j) = fun y ↦ ∑ ℓ : Fin m, σ y i ℓ * σ y j ℓ :=
      funext fun y ↦ diffusionMatrix_entry σ y i j
    rw [heq]; exact ContDiff.sum fun ℓ _ ↦ (hσ i ℓ).mul (hσ j ℓ)
  have hp_c1 : ContDiff ℝ 1 (fun y ↦ Z_V⁻¹ * Real.exp (-V y)) :=
    contDiff_const.mul (Real.contDiff_exp.comp hV.neg)
  have hrev := isReversibleFor_symmetricFluxGenerator hp_c1
    (fun _ ↦ mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)) hM_c1 (diffusionMatrix_isSymm σ)
  have heq : ∀ f ∈ smoothCompactSupport d, ∀ x : Fin d → ℝ, langevinLambdaGenerator 1 V σ f x =
      symmetricFluxGenerator (fun y ↦ Z_V⁻¹ * Real.exp (-V y)) (diffusionMatrix σ) f x :=
    fun f hf x ↦ by
      rw [langevinLambdaGenerator_klimontovich_eq_symmetricFluxGenerator hV hσ
        ((mem_smoothCompactSupport_iff.mp hf).1.of_le (by decide)) (hklim x),
        symmetricFluxGenerator_const_mul_density (inv_ne_zero hZ.ne') (fun y ↦ Real.exp (-V y))
          (fun _ ↦ (Real.exp_pos _).ne')]
  rw [isReversibleFor_iff] at hrev ⊢
  refine ⟨fun f hf g hg ↦ (hrev.1 f hf g hg).congr (Filter.Eventually.of_forall fun x ↦
    congrArg (f x * ·) (heq g hg x).symm), fun f hf g hg ↦ ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ congrArg (f x * ·) (heq g hg x)),
    hrev.2 f hf g hg]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun x ↦ congrArg (g x * ·) (heq f hf x).symm)

private lemma hasDerivAt_integral_partition_and_ratio {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {V W : ℝ → Y → ℝ} {x₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x₀)
    (hV_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun y ↦ Real.exp (-V x y)) μ)
    (hW_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun y ↦ W x y ^ 2 * Real.exp (-V x y)) μ)
    (hV_int : Integrable (fun y ↦ Real.exp (-V x₀ y)) μ)
    (hW_int : Integrable (fun y ↦ W x₀ y ^ 2 * Real.exp (-V x₀ y)) μ)
    (hV'_meas : AEStronglyMeasurable
      (fun y ↦ -deriv (fun z ↦ V z y) x₀ * Real.exp (-V x₀ y)) μ)
    (hW'_meas : AEStronglyMeasurable (fun y ↦ (deriv (fun z ↦ W z y ^ 2) x₀ -
      W x₀ y ^ 2 * deriv (fun z ↦ V z y) x₀) * Real.exp (-V x₀ y)) μ)
    (hV_diff : ∀ y, ∀ x ∈ s, DifferentiableAt ℝ (fun z ↦ V z y) x)
    (hW_diff : ∀ y, ∀ x ∈ s, DifferentiableAt ℝ (fun z ↦ W z y) x)
    {bZ bI : Y → ℝ} (hbZ_int : Integrable bZ μ) (hbI_int : Integrable bI μ)
    (hbZ : ∀ y, ∀ x ∈ s, ‖-deriv (fun z ↦ V z y) x * Real.exp (-V x y)‖ ≤ bZ y)
    (hbI : ∀ y, ∀ x ∈ s, ‖(deriv (fun z ↦ W z y ^ 2) x -
      W x y ^ 2 * deriv (fun z ↦ V z y) x) * Real.exp (-V x y)‖ ≤ bI y)
    (hZ_ne : (∫ y, Real.exp (-V x₀ y) ∂μ) ≠ 0) :
    let Z : ℝ → ℝ := fun x ↦ ∫ y, Real.exp (-V x y) ∂μ
    let I : ℝ → ℝ := fun x ↦ ∫ y, W x y ^ 2 * Real.exp (-V x y) ∂μ
    HasDerivAt Z (∫ y, -deriv (fun z ↦ V z y) x₀ * Real.exp (-V x₀ y) ∂μ) x₀ ∧
      HasDerivAt I (∫ y, (deriv (fun z ↦ W z y ^ 2) x₀ - W x₀ y ^ 2 * deriv (fun z ↦ V z y) x₀) *
        Real.exp (-V x₀ y) ∂μ) x₀ ∧
      HasDerivAt (fun x ↦ (Z x)⁻¹ * I x)
        ((Z x₀)⁻¹ * (∫ y, (deriv (fun z ↦ W z y ^ 2) x₀ - W x₀ y ^ 2 * deriv (fun z ↦ V z y) x₀) *
          Real.exp (-V x₀ y) ∂μ) - ((Z x₀)⁻¹ * I x₀) *
          ((∫ y, -deriv (fun z ↦ V z y) x₀ * Real.exp (-V x₀ y) ∂μ) / Z x₀)) x₀ := by
  intro Z I
  have hZ_pt : ∀ y, ∀ x ∈ s, HasDerivAt (fun z ↦ Real.exp (-V z y))
      (-deriv (fun z ↦ V z y) x * Real.exp (-V x y)) x := fun y x hx ↦ by
    have hd : HasDerivAt (fun z ↦ -V z y) (-deriv (fun z ↦ V z y) x) x :=
      (hV_diff y x hx).hasDerivAt.neg
    convert HasDerivAt.exp hd using 1; ring
  have hI_pt : ∀ y, ∀ x ∈ s, HasDerivAt (fun z ↦ W z y ^ 2 * Real.exp (-V z y))
      ((deriv (fun z ↦ W z y ^ 2) x - W x y ^ 2 * deriv (fun z ↦ V z y) x) *
        Real.exp (-V x y)) x := fun y x hx ↦ by
    have hdW2 : HasDerivAt (fun z ↦ W z y ^ 2) (deriv (fun z ↦ W z y ^ 2) x) x :=
      ((hW_diff y x hx).pow 2).hasDerivAt
    convert hdW2.fun_mul (hZ_pt y x hx) using 1; ring
  have hZ_der := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hV_meas hV_int hV'_meas
    (Filter.Eventually.of_forall hbZ) hbZ_int (Filter.Eventually.of_forall hZ_pt)).2
  have hI_der := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hW_meas hW_int hW'_meas
    (Filter.Eventually.of_forall hbI) hbI_int (Filter.Eventually.of_forall hI_pt)).2
  refine ⟨hZ_der, hI_der, ?_⟩
  convert (HasDerivAt.fun_inv hZ_der hZ_ne).fun_mul hI_der using 1
  dsimp only [Z, I]; field_simp [hZ_ne]; ring

private lemma integral_sq_mul_exp_neg_half_sq :
    ∫ y : ℝ, Real.exp (-(1 / 2 : ℝ) * y ^ 2) = Real.sqrt (2 * Real.pi) := by
  rw [integral_gaussian (1 / 2 : ℝ)]; congr 1; ring

private lemma integrable_exp_neg_half_sq_fun :
    Integrable (fun y : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * y ^ 2)) volume :=
  integrable_exp_neg_mul_sq (by norm_num)

/-! ### Section 4.1: Slow-fast 2D system and confining assumptions -/

/-- Two-dimensional slow-fast diagonal volatility matrix
$\sigma_n(x, y) = \mathrm{diag}(\sigma_1(x, y), \sqrt{n}\,\sigma_2(x, y))$. -/
noncomputable def slowFast2DVol (σ₁ σ₂ : (Fin 2 → ℝ) → ℝ) (n : ℕ) (x : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![σ₁ x, Real.sqrt (n : ℝ) * σ₂ x]

/-- Definitional function equality for `slowFast2DVol`. -/
theorem slowFast2DVol_def (σ₁ σ₂ : (Fin 2 → ℝ) → ℝ) (n : ℕ) :
    slowFast2DVol σ₁ σ₂ n = fun x ↦ Matrix.diagonal ![σ₁ x, Real.sqrt (n : ℝ) * σ₂ x] := by rfl

/-- Pointwise evaluation of `slowFast2DVol`. -/
@[simp, grind =] theorem slowFast2DVol_apply (σ₁ σ₂ : (Fin 2 → ℝ) → ℝ) (n : ℕ) (x : Fin 2 → ℝ) :
    slowFast2DVol σ₁ σ₂ n x = Matrix.diagonal ![σ₁ x, Real.sqrt (n : ℝ) * σ₂ x] := by rfl

/-- `slowFast2DVol` is symmetric, hence equals its own transpose. -/
theorem slowFast2DVol_transpose (σ₁ σ₂ : (Fin 2 → ℝ) → ℝ) (n : ℕ) (x : Fin 2 → ℝ) :
    (slowFast2DVol σ₁ σ₂ n x).transpose = slowFast2DVol σ₁ σ₂ n x := by simp [slowFast2DVol_apply]

/-- Diffusion tensor $M_n(x, y) = \mathrm{diag}(\sigma_1(x, y)^2, n\,\sigma_2(x, y)^2)$. -/
theorem diffusionMatrix_slowFast2DVol (σ₁ σ₂ : (Fin 2 → ℝ) → ℝ) (n : ℕ) (x : Fin 2 → ℝ) :
    diffusionMatrix (slowFast2DVol σ₁ σ₂ n) x =
      Matrix.diagonal ![σ₁ x ^ 2, (n : ℝ) * σ₂ x ^ 2] := by
  rw [diffusionMatrix_apply, slowFast2DVol_transpose, slowFast2DVol_apply,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i
  · simp [sq]
  · dsimp; rw [mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg n), sq]

/-- For $n \ge 1$ and positive lower-bounded $\sigma_1, \sigma_2$, `slowFast2DVol` is uniformly
elliptic on $\mathbb{R}^2$. -/
theorem isUniformlyElliptic_slowFast2DVol {σ₁ σ₂ : (Fin 2 → ℝ) → ℝ} {n : ℕ} (hn : 0 < n)
    {c : ℝ} (hc : 0 < c) (hbd : ∀ x : Fin 2 → ℝ, c ≤ |σ₁ x| ∧ c ≤ |σ₂ x|) :
    IsUniformlyElliptic (slowFast2DVol σ₁ σ₂ n) := by
  rw [isUniformlyElliptic_iff]; refine ⟨c ^ 2, sq_pos_of_ne_zero hc.ne', fun x ξ ↦ ?_⟩
  have hM : diffusionMatrix (slowFast2DVol σ₁ σ₂ n) x *ᵥ ξ =
      ![σ₁ x ^ 2 * ξ 0, (n : ℝ) * σ₂ x ^ 2 * ξ 1] := by
    rw [diffusionMatrix_slowFast2DVol]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hM, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  have h1 : c ^ 2 ≤ σ₁ x ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_pos hc]; exact (hbd x).1)
  have h2 : c ^ 2 ≤ σ₂ x ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_pos hc]; exact (hbd x).2)
  have h2n : c ^ 2 ≤ (n : ℝ) * σ₂ x ^ 2 :=
    le_trans h2 (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hn))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]

/-- Equivalent Itô drift of the 2D slow-fast Klimontovich Langevin SDE ($\lambda = 1$). -/
noncomputable def slowFast2DDrift (V σ₁ σ₂ : (Fin 2 → ℝ) → ℝ) (n : ℕ) : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  langevinLambdaDrift 1 V (slowFast2DVol σ₁ σ₂ n)

/-- Definitional function equality for `slowFast2DDrift`. -/
theorem slowFast2DDrift_def (V σ₁ σ₂ : (Fin 2 → ℝ) → ℝ) (n : ℕ) :
    slowFast2DDrift V σ₁ σ₂ n = langevinLambdaDrift 1 V (slowFast2DVol σ₁ σ₂ n) := by rfl

/-- Pointwise evaluation of `slowFast2DDrift`. -/
@[simp, grind =] theorem slowFast2DDrift_apply (V σ₁ σ₂ : (Fin 2 → ℝ) → ℝ) (n : ℕ)
    (x : Fin 2 → ℝ) :
    slowFast2DDrift V σ₁ σ₂ n x = langevinLambdaDrift 1 V (slowFast2DVol σ₁ σ₂ n) x := by rfl

/-- Infinitesimal generator of the 2D slow-fast Klimontovich Langevin SDE. -/
noncomputable def slowFast2DGenerator (V σ₁ σ₂ : (Fin 2 → ℝ) → ℝ) (n : ℕ) :
    ((Fin 2 → ℝ) → ℝ) → (Fin 2 → ℝ) → ℝ := langevinLambdaGenerator 1 V (slowFast2DVol σ₁ σ₂ n)

/-- Definitional function equality for `slowFast2DGenerator`. -/
theorem slowFast2DGenerator_def (V σ₁ σ₂ : (Fin 2 → ℝ) → ℝ) (n : ℕ) (f : (Fin 2 → ℝ) → ℝ) :
    slowFast2DGenerator V σ₁ σ₂ n f =
      langevinLambdaGenerator 1 V (slowFast2DVol σ₁ σ₂ n) f := by rfl

/-- Pointwise evaluation of `slowFast2DGenerator`. -/
@[simp, grind =] theorem slowFast2DGenerator_apply (V σ₁ σ₂ : (Fin 2 → ℝ) → ℝ) (n : ℕ)
    (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : slowFast2DGenerator V σ₁ σ₂ n f x =
    langevinLambdaGenerator 1 V (slowFast2DVol σ₁ σ₂ n) f x := by rfl

/-- `slowFast2DGenerator` annihilates constant observables. -/
@[simp] theorem slowFast2DGenerator_const (V σ₁ σ₂ : (Fin 2 → ℝ) → ℝ) (n : ℕ) (c : ℝ) :
    slowFast2DGenerator V σ₁ σ₂ n (fun _ ↦ c) = 0 :=
  langevinLambdaGenerator_const 1 V (slowFast2DVol σ₁ σ₂ n) c

/-- Uniform-in-$n$ Euclidean Klimontovich cancellation for the diagonal 2D slow-fast volatility:
$\nabla \cdot (\sigma_n \sigma_n^\top) = 2 \sigma_n (\nabla \cdot \sigma_n^\top)$ for every
$n \in \mathbb{N}$. -/
theorem euclideanRowDiv_diffusionMatrix_slowFast2DVol {σ₁ σ₂ : (Fin 2 → ℝ) → ℝ}
    (hσ₁ : ContDiff ℝ 1 σ₁) (hσ₂ : ContDiff ℝ 1 σ₂) (n : ℕ) (x : Fin 2 → ℝ) :
    euclideanRowDiv (diffusionMatrix (slowFast2DVol σ₁ σ₂ n)) x =
      (2 : ℝ) • (slowFast2DVol σ₁ σ₂ n x *ᵥ
        euclideanRowDiv (fun y ↦ (slowFast2DVol σ₁ σ₂ n y).transpose) x) := by
  have hcp0 := coordPartial_sq 0 (hσ₁.differentiable one_ne_zero x)
  have hcp1_sq : coordPartial 1 (fun y ↦ (n : ℝ) * σ₂ y ^ 2) x =
      (n : ℝ) * (2 * σ₂ x * coordPartial 1 σ₂ x) := by
    rw [coordPartial_eq_deriv_update]
    have hd := ((hasDerivAt_update_coord 1 (hσ₂.differentiable one_ne_zero x)).fun_pow 2).const_mul
      (n : ℝ)
    simpa [two_mul, pow_one, mul_assoc] using hd.deriv
  have hcp1_s : coordPartial 1 (fun y ↦ Real.sqrt (n : ℝ) * σ₂ y) x =
      Real.sqrt (n : ℝ) * coordPartial 1 σ₂ x := by
    rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
    exact deriv_const_mul_field (Real.sqrt (n : ℝ))
  have hm0 : (fun y : Fin 2 → ℝ ↦ diffusionMatrix (slowFast2DVol σ₁ σ₂ n) y 0 0) =
      fun y ↦ σ₁ y ^ 2 := funext fun y ↦ by rw [diffusionMatrix_slowFast2DVol]; simp
  have hm1 : (fun y : Fin 2 → ℝ ↦ diffusionMatrix (slowFast2DVol σ₁ σ₂ n) y 1 1) =
      fun y ↦ (n : ℝ) * σ₂ y ^ 2 := funext fun y ↦ by rw [diffusionMatrix_slowFast2DVol]; simp
  have hmoff : ∀ i j : Fin 2, i ≠ j →
      (fun y : Fin 2 → ℝ ↦ diffusionMatrix (slowFast2DVol σ₁ σ₂ n) y i j) = fun _ ↦ 0 :=
    fun i j hij ↦ funext fun y ↦ by rw [diffusionMatrix_slowFast2DVol]; simp [hij]
  have h00 : slowFast2DVol σ₁ σ₂ n x 0 0 = σ₁ x := by simp
  have h01 : slowFast2DVol σ₁ σ₂ n x 0 1 = 0 := by simp
  have h10 : slowFast2DVol σ₁ σ₂ n x 1 0 = 0 := by simp
  have h11 : slowFast2DVol σ₁ σ₂ n x 1 1 = Real.sqrt (n : ℝ) * σ₂ x := by simp
  ext j; fin_cases j
  · have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hs00 : (fun y : Fin 2 → ℝ ↦ (slowFast2DVol σ₁ σ₂ n y).transpose 0 0) = σ₁ :=
      funext fun y ↦ by simp
    have hs01 : (fun y : Fin 2 → ℝ ↦ (slowFast2DVol σ₁ σ₂ n y).transpose 0 1) = fun _ ↦ 0 :=
      funext fun y ↦ by simp
    dsimp only; rw [h0, euclideanRowDiv_apply, Fin.sum_univ_two, hm0, hmoff 0 1 (by decide),
      coordPartial_const, add_zero, hcp0, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, h00, h01, zero_mul, add_zero, euclideanRowDiv_apply, Fin.sum_univ_two,
      hs00, hs01, coordPartial_const, add_zero]; ring
  · have h1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    have hs10 : (fun y : Fin 2 → ℝ ↦ (slowFast2DVol σ₁ σ₂ n y).transpose 1 0) = fun _ ↦ 0 :=
      funext fun y ↦ by simp
    have hs11 : (fun y : Fin 2 → ℝ ↦ (slowFast2DVol σ₁ σ₂ n y).transpose 1 1) =
        fun y ↦ Real.sqrt (n : ℝ) * σ₂ y := funext fun y ↦ by simp
    dsimp only; rw [h1, euclideanRowDiv_apply, Fin.sum_univ_two, hmoff 1 0 (by decide), hm1,
      coordPartial_const, zero_add, hcp1_sq, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, h10, h11, zero_mul, zero_add, euclideanRowDiv_apply, Fin.sum_univ_two,
      hs10, hs11, coordPartial_const, zero_add, hcp1_s]
    calc (n : ℝ) * (2 * σ₂ x * coordPartial 1 σ₂ x)
        = 2 * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (σ₂ x * coordPartial 1 σ₂ x)) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]; ring
      _ = 2 * (Real.sqrt (n : ℝ) * σ₂ x * (Real.sqrt (n : ℝ) * coordPartial 1 σ₂ x)) := by ring

/-- The slow coordinate of `slowFast2DDrift` is independent of the fast scale parameter $n$ and
fast volatility $\sigma_2$. -/
theorem slowFast2DDrift_apply_zero (V : (Fin 2 → ℝ) → ℝ) {σ₁ : (Fin 2 → ℝ) → ℝ}
    (σ₂ : (Fin 2 → ℝ) → ℝ) (hσ₁ : ContDiff ℝ 1 σ₁) (hσ₂ : ContDiff ℝ 1 σ₂)
    (n : ℕ) (x : Fin 2 → ℝ) :
    slowFast2DDrift V σ₁ σ₂ n x 0 =
      -σ₁ x ^ 2 * coordPartial 0 V x + 2 * σ₁ x * coordPartial 0 σ₁ x := by
  have hklim := congrFun (euclideanRowDiv_diffusionMatrix_slowFast2DVol hσ₁ hσ₂ n x) 0
  simp only [Pi.smul_apply, smul_eq_mul] at hklim
  have hdrift : slowFast2DDrift V σ₁ σ₂ n x 0 =
      -(diffusionMatrix (slowFast2DVol σ₁ σ₂ n) x *ᵥ euclidGrad V x) 0 +
        euclideanRowDiv (diffusionMatrix (slowFast2DVol σ₁ σ₂ n)) x 0 := by
    simp only [slowFast2DDrift_apply, langevinLambdaDrift_apply, noiseConvertedDrift_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, noiseDriftCorrection_apply, Pi.sub_apply,
      Pi.neg_apply]; rw [hklim]; ring
  have hm00 : (fun y : Fin 2 → ℝ ↦ diffusionMatrix (slowFast2DVol σ₁ σ₂ n) y 0 0) =
      fun y ↦ σ₁ y ^ 2 := funext fun y ↦ by rw [diffusionMatrix_slowFast2DVol]; simp
  have hm01 : (fun y : Fin 2 → ℝ ↦ diffusionMatrix (slowFast2DVol σ₁ σ₂ n) y 0 1) =
      fun _ ↦ (0 : ℝ) := funext fun y ↦ by rw [diffusionMatrix_slowFast2DVol]; simp
  rw [hdrift, diffusionMatrix_slowFast2DVol, euclideanRowDiv_apply, Fin.sum_univ_two, hm00, hm01,
    coordPartial_const, add_zero, coordPartial_sq 0 (hσ₁.differentiable one_ne_zero x)]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.cons_val_zero, zero_mul, add_zero, euclidGrad_apply]; ring

/-- Uniform-in-$n$ detailed balance of `slowFast2DGenerator` on $C_c^\infty(\mathbb{R}^2)$ with
respect to the 2D flat Gibbs measure $Z_V^{-1} e^{-V(x, y)}\,dx\,dy$. -/
theorem isReversibleFor_slowFast2DGenerator {Z_V : ℝ} {V σ₁ σ₂ : (Fin 2 → ℝ) → ℝ}
    (hZ : 0 < Z_V) (hV : ContDiff ℝ 2 V) (hσ₁ : ContDiff ℝ 2 σ₁) (hσ₂ : ContDiff ℝ 2 σ₂)
    (n : ℕ) : IsReversibleFor (slowFast2DGenerator V σ₁ σ₂ n) (smoothCompactSupport 2)
      (volume.withDensity (fun y ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V y)))) := by
  have hle1 : (1 : ℕ∞ω) ≤ 2 := by decide
  have hσ_c1 : ∀ i j : Fin 2, ContDiff ℝ 1 (fun y ↦ slowFast2DVol σ₁ σ₂ n y i j) := by
    intro i j; fin_cases i <;> fin_cases j
    · exact hσ₁.of_le hle1
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const.mul (hσ₂.of_le hle1)
  exact isReversibleFor_langevin_klimontovich_of_cond hZ (hV.of_le hle1) hσ_c1
    (euclideanRowDiv_diffusionMatrix_slowFast2DVol (hσ₁.of_le hle1) (hσ₂.of_le hle1) n)

/-- Marginal partition function $Z_V(x) := \int_{\mathbb{R}} \exp(-V(x, y))\,dy$. -/
noncomputable def marginalPartitionZ (V : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := ∫ y : ℝ, Real.exp (-V x y)

/-- Definitional function equality for `marginalPartitionZ`. -/
theorem marginalPartitionZ_def (V : ℝ → ℝ → ℝ) :
    marginalPartitionZ V = fun x ↦ ∫ y : ℝ, Real.exp (-V x y) := by rfl

/-- Pointwise evaluation of `marginalPartitionZ`. -/
@[simp, grind =] theorem marginalPartitionZ_apply (V : ℝ → ℝ → ℝ) (x : ℝ) :
    marginalPartitionZ V x = ∫ y : ℝ, Real.exp (-V x y) := by rfl

/-- `marginalPartitionZ` is always nonnegative. -/
theorem marginalPartitionZ_nonneg (V : ℝ → ℝ → ℝ) (x : ℝ) : 0 ≤ marginalPartitionZ V x :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Whenever $y \mapsto \exp(-V(x, y))$ is continuous and integrable, $Z_V(x) > 0$. -/
theorem marginalPartitionZ_pos_of_integrable {V : ℝ → ℝ → ℝ} {x : ℝ}
    (hcont : Continuous (fun y ↦ V x y))
    (hint : Integrable (fun y : ℝ ↦ Real.exp (-V x y)) volume) :
    0 < marginalPartitionZ V x :=
  integral_pos_of_integrable_nonneg_ne_zero (Real.continuous_exp.comp hcont.neg) hint
    (fun _ ↦ (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'

/-- Standing confining and fast-marginal normalization assumption for $V : \mathbb{R}^2 \to
\mathbb{R}$: $V \in C^2$, $Z_{V,\beta} < \infty$ for $\beta > 0$, and every slice $e^{-V(x,\cdot)}$
is integrable. -/
def IsSlowFastConfining (V : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ V p.1 p.2) ∧ (∀ β : ℝ, 0 < β →
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-β * V p.1 p.2)) (volume : Measure (ℝ × ℝ))) ∧
    (∀ x : ℝ, Integrable (fun y : ℝ ↦ Real.exp (-V x y)) (volume : Measure ℝ))

/-- Definitional proposition equality for `IsSlowFastConfining`. -/
theorem isSlowFastConfining_def (V : ℝ → ℝ → ℝ) : IsSlowFastConfining V =
    (ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ V p.1 p.2) ∧ (∀ β : ℝ, 0 < β →
      Integrable (fun p : ℝ × ℝ ↦ Real.exp (-β * V p.1 p.2)) (volume : Measure (ℝ × ℝ))) ∧
      (∀ x : ℝ, Integrable (fun y : ℝ ↦ Real.exp (-V x y)) (volume : Measure ℝ))) := by rfl

/-- Logical characterization of `IsSlowFastConfining`. -/
@[simp, grind =] theorem isSlowFastConfining_iff (V : ℝ → ℝ → ℝ) : IsSlowFastConfining V ↔
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ V p.1 p.2) ∧ (∀ β : ℝ, 0 < β →
      Integrable (fun p : ℝ × ℝ ↦ Real.exp (-β * V p.1 p.2)) (volume : Measure (ℝ × ℝ))) ∧
      (∀ x : ℝ, Integrable (fun y : ℝ ↦ Real.exp (-V x y)) (volume : Measure ℝ)) := by rfl

/-- Under `IsSlowFastConfining V`, the global partition function $Z_{V,\beta}$ is positive. -/
theorem IsSlowFastConfining.globalPartitionZ_pos {V : ℝ → ℝ → ℝ} (hV : IsSlowFastConfining V)
    {β : ℝ} (hβ : 0 < β) : 0 < ∫ p : ℝ × ℝ, Real.exp (-β * V p.1 p.2) := by
  rw [isSlowFastConfining_iff] at hV
  exact integral_pos_of_integrable_nonneg_ne_zero
    (Real.continuous_exp.comp (continuous_const.mul hV.1.continuous)) (hV.2.1 β hβ)
    (fun _ ↦ (Real.exp_pos _).le) (x := (0, 0)) (Real.exp_pos _).ne'

/-- Under `IsSlowFastConfining V`, $Z_V(x) > 0$ for every $x \in \mathbb{R}$. -/
theorem IsSlowFastConfining.marginalPartitionZ_pos {V : ℝ → ℝ → ℝ} (hV : IsSlowFastConfining V)
    (x : ℝ) : 0 < marginalPartitionZ V x := by
  rw [isSlowFastConfining_iff] at hV
  exact marginalPartitionZ_pos_of_integrable
    (hV.1.continuous.comp (continuous_const.prodMk continuous_id)) (hV.2.2 x)

/-- Joint $L^1(\mathbb{R}^2)$ integrability of $e^{-V}$ implies slice integrability and
positivity of $Z_V(x)$ almost everywhere. -/
theorem ae_integrable_and_marginalPartitionZ_pos_of_integrable_prod {V : ℝ → ℝ → ℝ}
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2))
    (hV_int : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-V p.1 p.2)) (volume : Measure (ℝ × ℝ))) :
    ∀ᵐ x : ℝ, Integrable (fun y : ℝ ↦ Real.exp (-V x y)) volume ∧
      0 < marginalPartitionZ V x := by
  rw [Measure.volume_eq_prod] at hV_int
  filter_upwards [((MeasureTheory.integrable_prod_iff
    (Real.continuous_exp.comp hV_cont.neg).aestronglyMeasurable).mp hV_int).1] with x hx
  exact ⟨hx, marginalPartitionZ_pos_of_integrable
    (hV_cont.comp (continuous_const.prodMk continuous_id)) hx⟩

/-- For each fixed $x \in \mathbb{R}$, the frozen fast Klimontovich generator is reversible on
$C_c^\infty(\mathbb{R})$ with respect to $Z_V(x)^{-1} \exp(-V(x, y))\,dy$. -/
theorem isReversibleFor_fastLangevin1D {V σ₂ : ℝ → ℝ → ℝ} (hV : IsSlowFastConfining V)
    (hσ₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ σ₂ p.1 p.2))
    (hσ₂_pos : ∀ x y, 0 < σ₂ x y) (x : ℝ) :
    IsReversibleFor (langevin1DGenerator 1 (V x) (σ₂ x))
      {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f}
      (volume.withDensity
        (fun y ↦ ENNReal.ofReal ((marginalPartitionZ V x)⁻¹ * Real.exp (-V x y)))) := by
  have hZ := hV.marginalPartitionZ_pos x; rw [isSlowFastConfining_iff] at hV
  exact isReversibleFor_langevin1DGenerator_klimontovich hZ
    (hV.1.comp (contDiff_const.prodMk contDiff_id))
    (hσ₂.comp (contDiff_const.prodMk contDiff_id)) (hσ₂_pos x)

/-- The harmonic quadratic potential $V(x, y) = \frac{1}{2}(x^2 + y^2)$ satisfies
`IsSlowFastConfining`. -/
theorem isSlowFastConfining_quadratic :
    IsSlowFastConfining (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2) := by
  rw [isSlowFastConfining_iff]
  refine ⟨(((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div_const 2), fun β hβ ↦ ?_,
    fun x ↦ ?_⟩
  · rw [Measure.volume_eq_prod]; have h1 := integrable_exp_neg_mul_sq (half_pos hβ)
    have hmul : (fun p : ℝ × ℝ ↦ Real.exp (-β * ((p.1 ^ 2 + p.2 ^ 2) / 2))) =
        fun p : ℝ × ℝ ↦ Real.exp (-(β / 2) * p.1 ^ 2) * Real.exp (-(β / 2) * p.2 ^ 2) :=
      funext fun p ↦ by rw [← Real.exp_add]; congr 1; ring
    rw [hmul]; exact h1.mul_prod h1
  · have hfn : (fun y : ℝ ↦ Real.exp (-((x ^ 2 + y ^ 2) / 2))) =
        fun y ↦ Real.exp (-x ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) :=
      funext fun y ↦ by rw [← Real.exp_add]; congr 1; ring
    rw [hfn]; exact integrable_exp_neg_half_sq_fun.const_mul _

/-! ### Section 4.2: Effective averaging coefficients, sharp repair, and Case-1 disproofs -/

/-- Effective squared volatility $\bar{\sigma}_1^2(x) = Z_V(x)^{-1} \int_{\mathbb{R}}
\sigma_1(x, y)^2 e^{-V(x, y)}\,dy$. -/
noncomputable def effectiveSigmaSq (V σ₁ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (marginalPartitionZ V x)⁻¹ * ∫ y : ℝ, σ₁ x y ^ 2 * Real.exp (-V x y)

/-- Definitional function equality for `effectiveSigmaSq`. -/
theorem effectiveSigmaSq_def (V σ₁ : ℝ → ℝ → ℝ) : effectiveSigmaSq V σ₁ = fun x ↦
    (marginalPartitionZ V x)⁻¹ * ∫ y : ℝ, σ₁ x y ^ 2 * Real.exp (-V x y) := by rfl

/-- Pointwise evaluation of `effectiveSigmaSq`. -/
@[simp, grind =] theorem effectiveSigmaSq_apply (V σ₁ : ℝ → ℝ → ℝ) (x : ℝ) :
    effectiveSigmaSq V σ₁ x =
      (marginalPartitionZ V x)⁻¹ * ∫ y : ℝ, σ₁ x y ^ 2 * Real.exp (-V x y) := by rfl

/-- `effectiveSigmaSq` is unconditionally nonnegative. -/
theorem effectiveSigmaSq_nonneg (V σ₁ : ℝ → ℝ → ℝ) (x : ℝ) : 0 ≤ effectiveSigmaSq V σ₁ x :=
  mul_nonneg (inv_nonneg.mpr (marginalPartitionZ_nonneg V x))
    (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

/-- Under integrability, positive $Z_V(x)$, and nonzero $\sigma_1$, `effectiveSigmaSq` is > 0. -/
theorem effectiveSigmaSq_pos {V σ₁ : ℝ → ℝ → ℝ} {x : ℝ} (hZ : 0 < marginalPartitionZ V x)
    (hcont : Continuous (fun y ↦ σ₁ x y ^ 2 * Real.exp (-V x y)))
    (hint : Integrable (fun y : ℝ ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hσ_pos : ∀ y, σ₁ x y ≠ 0) : 0 < effectiveSigmaSq V σ₁ x :=
  mul_pos (inv_pos.mpr hZ) (integral_pos_of_integrable_nonneg_ne_zero hcont hint
    (fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (x := 0)
    (mul_ne_zero (pow_ne_zero 2 (hσ_pos 0)) (Real.exp_pos _).ne'))

/-- Effective volatility $\bar{\sigma}_1(x) = \sqrt{\bar{\sigma}_1^2(x)}$. -/
noncomputable def effectiveSigma (V σ₁ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (effectiveSigmaSq V σ₁ x)

/-- Definitional function equality for `effectiveSigma`. -/
theorem effectiveSigma_def (V σ₁ : ℝ → ℝ → ℝ) :
    effectiveSigma V σ₁ = fun x ↦ Real.sqrt (effectiveSigmaSq V σ₁ x) := by rfl

/-- Pointwise evaluation of `effectiveSigma`. -/
@[simp, grind =] theorem effectiveSigma_apply (V σ₁ : ℝ → ℝ → ℝ) (x : ℝ) :
    effectiveSigma V σ₁ x = Real.sqrt (effectiveSigmaSq V σ₁ x) := by rfl

/-- `effectiveSigma` is unconditionally nonnegative. -/
theorem effectiveSigma_nonneg (V σ₁ : ℝ → ℝ → ℝ) (x : ℝ) : 0 ≤ effectiveSigma V σ₁ x :=
  Real.sqrt_nonneg _

/-- Squaring `effectiveSigma` recovers `effectiveSigmaSq`. -/
theorem effectiveSigma_sq (V σ₁ : ℝ → ℝ → ℝ) (x : ℝ) :
    effectiveSigma V σ₁ x ^ 2 = effectiveSigmaSq V σ₁ x :=
  Real.sq_sqrt (effectiveSigmaSq_nonneg V σ₁ x)

/-- Effective Itô drift $\bar{b}(x) = Z_V(x)^{-1} \int_{\mathbb{R}}
(\partial_x \sigma_1^2(x,y) - \sigma_1^2(x,y)\,\partial_x V(x,y)) e^{-V(x,y)}\,dy$. -/
noncomputable def effectiveDrift (V σ₁ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := (marginalPartitionZ V x)⁻¹ *
  ∫ y : ℝ, (deriv (fun z ↦ σ₁ z y ^ 2) x - σ₁ x y ^ 2 * deriv (fun z ↦ V z y) x) *
    Real.exp (-V x y)

/-- Definitional function equality for `effectiveDrift`. -/
theorem effectiveDrift_def (V σ₁ : ℝ → ℝ → ℝ) : effectiveDrift V σ₁ = fun x ↦
    (marginalPartitionZ V x)⁻¹ * ∫ y : ℝ, (deriv (fun z ↦ σ₁ z y ^ 2) x -
      σ₁ x y ^ 2 * deriv (fun z ↦ V z y) x) * Real.exp (-V x y) := by rfl

/-- Pointwise evaluation of `effectiveDrift`. -/
@[simp, grind =] theorem effectiveDrift_apply (V σ₁ : ℝ → ℝ → ℝ) (x : ℝ) :
    effectiveDrift V σ₁ x = (marginalPartitionZ V x)⁻¹ * ∫ y : ℝ,
      (deriv (fun z ↦ σ₁ z y ^ 2) x - σ₁ x y ^ 2 * deriv (fun z ↦ V z y) x) *
        Real.exp (-V x y) := by rfl

/-- Sharp repair of `main.tex:773`: under dominated-convergence Leibniz differentiation hypotheses,
$\partial_x (\bar{\sigma}_1^2(x)) = \bar{b}(x) - \bar{\sigma}_1^2(x) \frac{\partial_x Z_V(x)}
{Z_V(x)}$ (with a minus sign on the quotient term). -/
theorem deriv_effectiveSigmaSq {V σ₁ : ℝ → ℝ → ℝ} {x₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x₀)
    (hV_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun y ↦ Real.exp (-V x y)) volume)
    (hσ_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun y ↦ σ₁ x y ^ 2 * Real.exp (-V x y)) volume)
    (hV_int : Integrable (fun y ↦ Real.exp (-V x₀ y)) volume)
    (hσ_int : Integrable (fun y ↦ σ₁ x₀ y ^ 2 * Real.exp (-V x₀ y)) volume)
    (hV'_meas : AEStronglyMeasurable
      (fun y ↦ -deriv (fun z ↦ V z y) x₀ * Real.exp (-V x₀ y)) volume)
    (hσ'_meas : AEStronglyMeasurable (fun y ↦ (deriv (fun z ↦ σ₁ z y ^ 2) x₀ -
      σ₁ x₀ y ^ 2 * deriv (fun z ↦ V z y) x₀) * Real.exp (-V x₀ y)) volume)
    (hV_diff : ∀ y, ∀ x ∈ s, DifferentiableAt ℝ (fun z ↦ V z y) x)
    (hσ_diff : ∀ y, ∀ x ∈ s, DifferentiableAt ℝ (fun z ↦ σ₁ z y) x)
    {bZ bI : ℝ → ℝ} (hbZ_int : Integrable bZ volume) (hbI_int : Integrable bI volume)
    (hbZ : ∀ y, ∀ x ∈ s, ‖-deriv (fun z ↦ V z y) x * Real.exp (-V x y)‖ ≤ bZ y)
    (hbI : ∀ y, ∀ x ∈ s, ‖(deriv (fun z ↦ σ₁ z y ^ 2) x -
      σ₁ x y ^ 2 * deriv (fun z ↦ V z y) x) * Real.exp (-V x y)‖ ≤ bI y)
    (hZ_ne : marginalPartitionZ V x₀ ≠ 0) :
    HasDerivAt (effectiveSigmaSq V σ₁)
      (effectiveDrift V σ₁ x₀ - effectiveSigmaSq V σ₁ x₀ *
        (deriv (marginalPartitionZ V) x₀ / marginalPartitionZ V x₀)) x₀ ∧
      deriv (effectiveSigmaSq V σ₁) x₀ = effectiveDrift V σ₁ x₀ - effectiveSigmaSq V σ₁ x₀ *
        (deriv (marginalPartitionZ V) x₀ / marginalPartitionZ V x₀) := by
  obtain ⟨hZ_der, _, hratio⟩ := hasDerivAt_integral_partition_and_ratio hs hV_meas hσ_meas
    hV_int hσ_int hV'_meas hσ'_meas hV_diff hσ_diff hbZ_int hbI_int hbZ hbI hZ_ne
  have hratio' : HasDerivAt (effectiveSigmaSq V σ₁) (effectiveDrift V σ₁ x₀ -
      effectiveSigmaSq V σ₁ x₀ *
        (deriv (marginalPartitionZ V) x₀ / marginalPartitionZ V x₀)) x₀ := by
    rw [marginalPartitionZ_def, hZ_der.deriv]
    simpa [effectiveSigmaSq_def, effectiveDrift_apply, marginalPartitionZ_apply] using hratio
  exact ⟨hratio', hratio'.deriv⟩

/-- Exact Klimontovich reformulation of the effective 1D Itô generator (`main.tex:777` repaired):
the effective Itô generator with drift $\bar{b}$ and diffusion variance $2\bar{\sigma}_1^2$ equals
the 1D Klimontovich Langevin generator (`lam = 1`) for effective potential $-\ln Z_V(x)$ and
volatility $\bar{\sigma}_1(x)$. -/
theorem effectiveItoGenerator_eq_langevin1D_klimontovich {V σ₁ : ℝ → ℝ → ℝ} {x : ℝ}
    (hZ_pos : 0 < marginalPartitionZ V x) (hσ_pos : 0 < effectiveSigmaSq V σ₁ x)
    (hZ_diff : DifferentiableAt ℝ (marginalPartitionZ V) x)
    (hσ_diff : DifferentiableAt ℝ (effectiveSigmaSq V σ₁) x)
    (hrep : deriv (effectiveSigmaSq V σ₁) x = effectiveDrift V σ₁ x -
      effectiveSigmaSq V σ₁ x * (deriv (marginalPartitionZ V) x / marginalPartitionZ V x))
    (f : ℝ → ℝ) :
    diffusionGenerator (effectiveDrift V σ₁) (fun z ↦ 2 * effectiveSigma V σ₁ z ^ 2) f x =
      langevin1DGenerator 1 (fun z ↦ -Real.log (marginalPartitionZ V z))
        (effectiveSigma V σ₁) f x := by
  have hd_log : HasDerivAt (fun z ↦ -Real.log (marginalPartitionZ V z))
      (-(deriv (marginalPartitionZ V) x / marginalPartitionZ V x)) x :=
    (HasDerivAt.log hZ_diff.hasDerivAt hZ_pos.ne').neg
  have hd_sqrt : HasDerivAt (effectiveSigma V σ₁)
      (deriv (effectiveSigmaSq V σ₁) x / (2 * effectiveSigma V σ₁ x)) x :=
    HasDerivAt.sqrt hσ_diff.hasDerivAt hσ_pos.ne'
  have hσ_s_ne : effectiveSigma V σ₁ x ≠ 0 := by
    rw [effectiveSigma_apply]; exact (Real.sqrt_pos.mpr hσ_pos).ne'
  rw [diffusionGenerator_apply, langevin1DGenerator_apply, effectiveSigma_sq, hd_log.deriv,
    hd_sqrt.deriv]
  have hdrift_eq : -effectiveSigmaSq V σ₁ x *
      -(deriv (marginalPartitionZ V) x / marginalPartitionZ V x) + 2 * 1 * effectiveSigma V σ₁ x *
        (deriv (effectiveSigmaSq V σ₁) x / (2 * effectiveSigma V σ₁ x)) =
      effectiveDrift V σ₁ x := by
    rw [hrep]; field_simp [hσ_s_ne, hZ_pos.ne']; ring
  rw [hdrift_eq]; simp

/-- Drift-level Klimontovich form of the effective 1D SDE (`main.tex:777` repaired): the Itô drift
equals $+\bar{\sigma}_1^2(x)\,\partial_x \ln Z_V(x) + \partial_x(\bar{\sigma}_1^2(x))$. -/
theorem effectiveDrift_eq_langevin1D_klimontovich {V σ₁ : ℝ → ℝ → ℝ} {x : ℝ}
    (hZ_pos : 0 < marginalPartitionZ V x) (hZ_diff : DifferentiableAt ℝ (marginalPartitionZ V) x)
    (hrep : deriv (effectiveSigmaSq V σ₁) x = effectiveDrift V σ₁ x -
      effectiveSigmaSq V σ₁ x * (deriv (marginalPartitionZ V) x / marginalPartitionZ V x)) :
    effectiveSigmaSq V σ₁ x * deriv (fun z ↦ Real.log (marginalPartitionZ V z)) x +
      deriv (effectiveSigmaSq V σ₁) x = effectiveDrift V σ₁ x := by
  rw [(HasDerivAt.log hZ_diff.hasDerivAt hZ_pos.ne').deriv, hrep]; ring

/-- Under smooth positive marginal coefficients, the effective 1D Klimontovich Langevin generator is
reversible on $C_c^\infty(\mathbb{R})$ with respect to $Z_{\mathrm{eff}}^{-1} Z_V(x)\,dx$. -/
theorem isReversibleFor_effective_langevin1D {Z_eff : ℝ} {V σ₁ : ℝ → ℝ → ℝ}
    (hZ_eff : 0 < Z_eff) (hZ_pos : ∀ x, 0 < marginalPartitionZ V x)
    (hZ_c2 : ContDiff ℝ 2 (fun x ↦ -Real.log (marginalPartitionZ V x)))
    (hσ_c2 : ContDiff ℝ 2 (effectiveSigma V σ₁)) (hσ_pos : ∀ x, 0 < effectiveSigma V σ₁ x) :
    IsReversibleFor
      (langevin1DGenerator 1 (fun x ↦ -Real.log (marginalPartitionZ V x)) (effectiveSigma V σ₁))
      {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f}
      (volume.withDensity (fun x ↦ ENNReal.ofReal (Z_eff⁻¹ * marginalPartitionZ V x))) := by
  have heq : (fun x ↦ ENNReal.ofReal (Z_eff⁻¹ * marginalPartitionZ V x)) =
      fun x ↦ ENNReal.ofReal (Z_eff⁻¹ * Real.exp (-(-Real.log (marginalPartitionZ V x)))) :=
    funext fun x ↦ by rw [neg_neg, Real.exp_log (hZ_pos x)]
  rw [heq]; exact isReversibleFor_langevin1DGenerator_klimontovich hZ_eff hZ_c2 hσ_c2 hσ_pos

/-- Closed-form marginal partition function $Z_V(x) = \sqrt{2\pi}\,\exp(-x^2/2)$ for
$V(x, y) = \frac{1}{2}(x^2 + y^2)$. -/
theorem marginalPartitionZ_quadratic (x : ℝ) :
    marginalPartitionZ (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2) x =
      Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2) := by
  rw [marginalPartitionZ_apply]
  have hfn : (fun y : ℝ ↦ Real.exp (-((x ^ 2 + y ^ 2) / 2))) =
      fun y ↦ Real.exp (-x ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) :=
    funext fun y ↦ by rw [← Real.exp_add]; congr 1; ring
  rw [hfn, integral_const_mul, integral_sq_mul_exp_neg_half_sq, mul_comm]

/-- Closed-form effective squared volatility for $V(x, y) = \frac{1}{2}(x^2 + y^2)$,
$\sigma_1 \equiv 1$. -/
theorem effectiveSigmaSq_quadratic (x : ℝ) :
    effectiveSigmaSq (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2) (fun _ _ ↦ 1) x = 1 := by
  have hZ := (isSlowFastConfining_quadratic.marginalPartitionZ_pos x).ne'
  have hcongr : (fun y : ℝ ↦ (1 : ℝ) ^ 2 * Real.exp (-((x ^ 2 + y ^ 2) / 2))) =
      fun y ↦ Real.exp (-((x ^ 2 + y ^ 2) / 2)) := funext fun _ ↦ by norm_num
  rw [effectiveSigmaSq_apply, hcongr, ← marginalPartitionZ_apply (fun a b ↦ (a ^ 2 + b ^ 2) / 2) x,
    inv_mul_cancel₀ hZ]

/-- Closed-form effective drift $\bar{b}(x) = -x$ for $V(x, y) = \frac{1}{2}(x^2 + y^2)$,
$\sigma_1 \equiv 1$. -/
theorem effectiveDrift_quadratic (x : ℝ) :
    effectiveDrift (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2) (fun _ _ ↦ 1) x = -x := by
  have hZ := (isSlowFastConfining_quadratic.marginalPartitionZ_pos x).ne'
  have hdV : ∀ y : ℝ, deriv (fun z : ℝ ↦ (z ^ 2 + y ^ 2) / 2) x = x := fun y ↦
    (by convert (((hasDerivAt_pow 2 x).add_const (y ^ 2)).div_const 2) using 1; ring :
      HasDerivAt (fun z : ℝ ↦ (z ^ 2 + y ^ 2) / 2) x x).deriv
  have hcongr : (fun y : ℝ ↦ (deriv (fun _ : ℝ ↦ (1 : ℝ) ^ 2) x -
      1 ^ 2 * deriv (fun z ↦ (z ^ 2 + y ^ 2) / 2) x) * Real.exp (-((x ^ 2 + y ^ 2) / 2))) =
      fun y ↦ (-x) * Real.exp (-((x ^ 2 + y ^ 2) / 2)) :=
    funext fun y ↦ by rw [deriv_const x ((1 : ℝ) ^ 2), hdV y]; ring
  rw [effectiveDrift_apply, hcongr, integral_const_mul,
    ← marginalPartitionZ_apply (fun a b ↦ (a ^ 2 + b ^ 2) / 2) x]
  field_simp [hZ]

private lemma hasDerivAt_marginalPartitionZ_quadratic (x : ℝ) :
    HasDerivAt (marginalPartitionZ (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2))
      (-x * marginalPartitionZ (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2) x) x := by
  have heq : marginalPartitionZ (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2) =
      fun z ↦ Real.sqrt (2 * Real.pi) * Real.exp (-z ^ 2 / 2) :=
    funext marginalPartitionZ_quadratic
  rw [heq]
  have hd_pow : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / 2) (-x) x := by
    convert (((hasDerivAt_pow 2 x).neg).div_const 2) using 1; ring
  convert (HasDerivAt.exp hd_pow).const_mul (Real.sqrt (2 * Real.pi)) using 1; ring

/-- Case-1 disproof of `main.tex:773`: on the smooth uniformly elliptic confining quadratic witness
$V(x, y) = \frac{1}{2}(x^2 + y^2)$, $\sigma_1 \equiv 1$, $\sigma_2 \equiv 1$, the paper's positive
quotient-rule sign fails at $x = 1$ (LHS is $0$, RHS is $-2$). -/
theorem not_deriv_effectiveSigmaSq_add_paper_eq :
    let V : ℝ → ℝ → ℝ := fun x y ↦ (x ^ 2 + y ^ 2) / 2
    let σ₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    IsSlowFastConfining V ∧
      IsUniformlyElliptic (slowFast2DVol (fun _ ↦ 1) (fun _ ↦ 1) 1) ∧
      deriv (effectiveSigmaSq V σ₁) 1 ≠ effectiveDrift V σ₁ 1 + effectiveSigmaSq V σ₁ 1 *
        (deriv (marginalPartitionZ V) 1 / marginalPartitionZ V 1) := by
  refine ⟨isSlowFastConfining_quadratic,
    isUniformlyElliptic_slowFast2DVol Nat.one_pos zero_lt_one (fun _ ↦ by norm_num), ?_⟩
  have hσ_eq : effectiveSigmaSq (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2) (fun _ _ ↦ 1) =
      fun _ ↦ (1 : ℝ) := funext effectiveSigmaSq_quadratic
  have hZ_pos := isSlowFastConfining_quadratic.marginalPartitionZ_pos 1
  rw [hσ_eq, deriv_const, effectiveDrift_quadratic,
    (hasDerivAt_marginalPartitionZ_quadratic 1).deriv]
  field_simp [hZ_pos.ne']; norm_num

/-- Case-1 disproof of `main.tex:777`: on the same smooth uniformly elliptic confining quadratic
witness at $x = 1$, the paper's effective Klimontovich drift $-\bar{\sigma}_1^2 \partial_x \ln Z_V$
gives the wrong drift $+1 \neq -1 = \bar{b}(1)$. -/
theorem not_neg_klimontovich_drift_paper_eq :
    let V : ℝ → ℝ → ℝ := fun x y ↦ (x ^ 2 + y ^ 2) / 2
    let σ₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    IsSlowFastConfining V ∧
      IsUniformlyElliptic (slowFast2DVol (fun _ ↦ 1) (fun _ ↦ 1) 1) ∧
      -effectiveSigmaSq V σ₁ 1 * deriv (fun z ↦ Real.log (marginalPartitionZ V z)) 1 +
          deriv (effectiveSigmaSq V σ₁) 1 ≠ effectiveDrift V σ₁ 1 := by
  refine ⟨isSlowFastConfining_quadratic,
    isUniformlyElliptic_slowFast2DVol Nat.one_pos zero_lt_one (fun _ ↦ by norm_num), ?_⟩
  have hσ_eq : effectiveSigmaSq (fun x y : ℝ ↦ (x ^ 2 + y ^ 2) / 2) (fun _ _ ↦ 1) =
      fun _ ↦ (1 : ℝ) := funext effectiveSigmaSq_quadratic
  have hZ_pos := isSlowFastConfining_quadratic.marginalPartitionZ_pos 1
  have hd_log := HasDerivAt.log (hasDerivAt_marginalPartitionZ_quadratic 1) hZ_pos.ne'
  rw [hσ_eq, deriv_const, effectiveDrift_quadratic, hd_log.deriv]
  field_simp [hZ_pos.ne']; norm_num

/-- Non-vacuity and sharpness on the quadratic witness: the repaired identities
`deriv_effectiveSigmaSq`, `effectiveItoGenerator_eq_langevin1D_klimontovich`, and marginal Gibbs
reversibility all hold on $V(x, y) = \frac{1}{2}(x^2 + y^2)$, $\sigma_1 \equiv 1$. -/
theorem effective_quadratic_repaired_and_reversible (x : ℝ) :
    let V : ℝ → ℝ → ℝ := fun x y ↦ (x ^ 2 + y ^ 2) / 2
    let σ₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    deriv (effectiveSigmaSq V σ₁) x = effectiveDrift V σ₁ x - effectiveSigmaSq V σ₁ x *
        (deriv (marginalPartitionZ V) x / marginalPartitionZ V x) ∧
      (∀ f : ℝ → ℝ, diffusionGenerator (effectiveDrift V σ₁)
          (fun z ↦ 2 * effectiveSigma V σ₁ z ^ 2) f x =
        langevin1DGenerator 1 (fun z ↦ -Real.log (marginalPartitionZ V z))
          (effectiveSigma V σ₁) f x) ∧
      IsReversibleFor (langevin1DGenerator 1 (fun z ↦ -Real.log (marginalPartitionZ V z))
          (effectiveSigma V σ₁)) {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f}
        (volume.withDensity
          (fun z ↦ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * marginalPartitionZ V z))) := by
  dsimp only; have hZ_pos := isSlowFastConfining_quadratic.marginalPartitionZ_pos
  have hσ_eq : effectiveSigmaSq (fun a b : ℝ ↦ (a ^ 2 + b ^ 2) / 2) (fun _ _ ↦ 1) =
      fun _ ↦ (1 : ℝ) := funext effectiveSigmaSq_quadratic
  have hrep : ∀ z, deriv (effectiveSigmaSq (fun a b : ℝ ↦ (a ^ 2 + b ^ 2) / 2) (fun _ _ ↦ 1)) z =
      effectiveDrift (fun a b : ℝ ↦ (a ^ 2 + b ^ 2) / 2) (fun _ _ ↦ 1) z -
        effectiveSigmaSq (fun a b : ℝ ↦ (a ^ 2 + b ^ 2) / 2) (fun _ _ ↦ 1) z *
          (deriv (marginalPartitionZ (fun a b : ℝ ↦ (a ^ 2 + b ^ 2) / 2)) z /
            marginalPartitionZ (fun a b : ℝ ↦ (a ^ 2 + b ^ 2) / 2) z) := fun z ↦ by
    rw [hσ_eq, deriv_const, effectiveDrift_quadratic,
      (hasDerivAt_marginalPartitionZ_quadratic z).deriv]
    dsimp only; rw [one_mul, mul_div_assoc, div_self (hZ_pos z).ne']; ring
  have hZ_c2 : ContDiff ℝ 2
      (fun z ↦ -Real.log (marginalPartitionZ (fun a b : ℝ ↦ (a ^ 2 + b ^ 2) / 2) z)) := by
    have heq : (fun z ↦ -Real.log (marginalPartitionZ (fun a b : ℝ ↦ (a ^ 2 + b ^ 2) / 2) z)) =
        fun z ↦ z ^ 2 / 2 - Real.log (Real.sqrt (2 * Real.pi)) := funext fun z ↦ by
      rw [marginalPartitionZ_quadratic,
        Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [heq]; exact ((contDiff_id.pow 2).div_const 2).sub contDiff_const
  have hσ_s_eq : effectiveSigma (fun a b : ℝ ↦ (a ^ 2 + b ^ 2) / 2) (fun _ _ ↦ 1) =
      fun _ ↦ (1 : ℝ) := funext fun z ↦ by rw [effectiveSigma_apply, hσ_eq, Real.sqrt_one]
  refine ⟨hrep x, fun f ↦ effectiveItoGenerator_eq_langevin1D_klimontovich (hZ_pos x)
    (by rw [hσ_eq]; exact zero_lt_one) (hasDerivAt_marginalPartitionZ_quadratic x).differentiableAt
    (by rw [hσ_eq]; exact differentiableAt_const _) (hrep x) f, ?_⟩
  exact isReversibleFor_effective_langevin1D (Real.sqrt_pos.mpr (by positivity)) hZ_pos hZ_c2
    (by rw [hσ_s_eq]; exact contDiff_const) fun z ↦ by rw [hσ_s_eq]; exact zero_lt_one

end Papers.arxiv_2511_03347
end
