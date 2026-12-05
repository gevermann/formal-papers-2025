module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon van den Akker, Bas J. M. Werker, Bo
   Zhou, "Local Asymptotic Normality for Multi-Armed Bandits", arXiv:2512.12192,
   https://arxiv.org/abs/2512.12192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12192.LocalAsymptoticNormality

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.StrongLaw

/-!
# Concrete Gaussian Location-Shift Bandit Witness (Remarks 1 and 3)

Constructs a concrete $2$-armed linear-Gaussian location-shift bandit experiment on
$\Theta = \mathbb{R}^2$ with unit variance, arm mean functions $\mu_0(\vartheta) = \vartheta_0 +
\vartheta_1$ and $\mu_1(\vartheta) = \vartheta_1$, reference parameter $\theta_0 = (1, 0)$ (unique
optimal arm $k^* = 0$ with $\mu_0(\theta_0) = 1 > 0 = \mu_1(\theta_0)$), and uniform random
exploration policy $\pi$ (Remarks 1 and 3 of van den Akker, Werker, and Zhou, `arXiv:2512.12192`),
proving jointly that:

1. Assumption 1(a) (`IsDifferentiableInQuadraticMean`), Assumption 1(b)
   (`HasZeroScoreInvariance`), and Assumption 1(c) (`HasUniqueOptimalArm`) hold;
2. Assumption 2($b^*$) (`IsValidSamplingScheme` under `.linear` with $C_0(\theta_0) = C_1(\theta_0)
   = 1/2$) holds via the Strong Law of Large Numbers;
3. $\boldsymbol{J}_{\theta_0, 0} = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ (strictly
   positive diagonal), $\boldsymbol{J}_{\theta_0, 1} = \begin{pmatrix} 0 & 0 \\ 0 & 1
   \end{pmatrix}$, and $\boldsymbol{\mathcal{J}} = \begin{pmatrix} 1/2 & 1/2 \\ 1/2 & 1
   \end{pmatrix}$;
4. `ProbabilityTheory.HasLAN` holds at $\theta_0$ with rate $\sqrt{T}$
   (`hasLAN_gaussianBanditModel`).

## Main declarations

* `Papers.«arxiv-2512.12192».gaussianBanditFeature`
* `Papers.«arxiv-2512.12192».gaussianBanditModel`
* `Papers.«arxiv-2512.12192».gaussianBanditTheta0`
* `Papers.«arxiv-2512.12192».uniformBanditPolicy`
* `Papers.«arxiv-2512.12192».isDifferentiableInQuadraticMean_gaussianBanditModel`
* `Papers.«arxiv-2512.12192».hasZeroScoreInvariance_gaussianBanditModel`
* `Papers.«arxiv-2512.12192».hasUniqueOptimalArm_gaussianBanditModel`
* `Papers.«arxiv-2512.12192».isValidSamplingScheme_uniformBanditPolicy`
* `Papers.«arxiv-2512.12192».hasLAN_gaussianBanditModel`

## Source correspondence

Corresponds to `banditlimit_LAN.tex` (Remarks 1 and 3, lines
331–333 and 373–377).
-/

public section

open Filter Finset Matrix MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2512_12192

/-- Feature vector $\alpha_k \in \mathbb{R}^2$ for the $2$-armed linear-Gaussian witness:
$\alpha_0 = (1, 1)$ and $\alpha_1 = (0, 1)$. -/
@[expose] noncomputable def gaussianBanditFeature (k : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if k = 0 then WithLp.toLp 2 ![1, 1] else WithLp.toLp 2 ![0, 1]

/-- Two-armed linear-Gaussian location-shift parametric arm model on $\Theta = \mathbb{R}^2$ with
$f_k(z \mid \vartheta) = \varphi(z - \langle \alpha_k, \vartheta \rangle)$ (Remarks 1 and 3). -/
@[expose] noncomputable def gaussianBanditModel : ArmParamModel 2 2 where
  Θ := Set.univ
  isOpen_Θ := isOpen_univ
  ν := volume
  sigmaFinite_ν := inferInstance
  f k ϑ z := gaussianPDFReal ⟪gaussianBanditFeature k, ϑ⟫ 1 z
  measurable_f k ϑ _ := measurable_gaussianPDFReal ⟪gaussianBanditFeature k, ϑ⟫ 1
  pos_f k ϑ _ z := gaussianPDFReal_pos ⟪gaussianBanditFeature k, ϑ⟫ 1 z one_ne_zero
  integrable_f k ϑ _ := integrable_gaussianPDFReal ⟪gaussianBanditFeature k, ϑ⟫ 1
  integral_f_eq_one k ϑ _ :=
    integral_gaussianPDFReal_eq_one ⟪gaussianBanditFeature k, ϑ⟫ one_ne_zero

/-- Reference parameter $\theta_0 = (1, 0) \in \mathbb{R}^2$, making arm $0$ uniquely optimal. -/
@[expose] noncomputable def gaussianBanditTheta0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

theorem gaussianBanditTheta0_mem : gaussianBanditTheta0 ∈ gaussianBanditModel.Θ :=
  Set.mem_univ _

/-- Score function $\dot{\ell}_{\theta_0, k}(z) = (z - \langle \alpha_k, \theta_0 \rangle)
\alpha_k$ for the $2$-armed linear-Gaussian model. -/
@[expose] noncomputable def gaussianBanditScore (k : Fin 2) (z : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (z - ⟪gaussianBanditFeature k, gaussianBanditTheta0⟫) • gaussianBanditFeature k

/-- Quadratic-mean remainder $r_k(\omega, z)$ for the $2$-armed linear-Gaussian model. -/
@[expose] noncomputable def gaussianBanditRem (k : Fin 2)
    (ω : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  2 * (Real.exp ((z - ⟪gaussianBanditFeature k, gaussianBanditTheta0⟫) *
      ⟪gaussianBanditFeature k, ω⟫ / 2 - ⟪gaussianBanditFeature k, ω⟫ ^ 2 / 4) - 1 -
    (z - ⟪gaussianBanditFeature k, gaussianBanditTheta0⟫) *
      ⟪gaussianBanditFeature k, ω⟫ / 2)

/-- Uniform probability distribution on `Fin 2` assigning mass $1/2$ to each arm. -/
@[expose] noncomputable def uniformArmMeasure : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

scoped instance isProbabilityMeasure_uniformArmMeasure :
    IsProbabilityMeasure uniformArmMeasure where
  measure_univ := by
    simp only [uniformArmMeasure, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      measure_univ, smul_eq_mul, one_div]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- Uniform random exploration policy $\pi$ selecting each arm $k \in \{0, 1\}$ independently with
probability $1/2$ at every round (Remark 3). -/
@[expose] noncomputable def uniformBanditPolicy : BanditPolicy 2 where
  initDist := uniformArmMeasure
  isProbabilityMeasure_initDist := inferInstance
  stepKernel _ := Kernel.const _ uniformArmMeasure
  isMarkovKernel_stepKernel _ := inferInstance

private lemma armMeasure_gaussianBanditModel (k : Fin 2)
    (ϑ : EuclideanSpace ℝ (Fin 2)) :
    armMeasure gaussianBanditModel k ϑ = gaussianReal ⟪gaussianBanditFeature k, ϑ⟫ 1 := by
  rw [armMeasure_def, gaussianReal_of_var_ne_zero ⟪gaussianBanditFeature k, ϑ⟫ one_ne_zero]
  rfl

private lemma inner_feature_theta0 (k : Fin 2) :
    ⟪gaussianBanditFeature k, gaussianBanditTheta0⟫ = if k = 0 then 1 else 0 := by
  fin_cases k <;>
    simp [gaussianBanditFeature, gaussianBanditTheta0, PiLp.inner_apply, Fin.sum_univ_two]

private lemma norm_sq_feature_le_two (k : Fin 2) :
    ‖gaussianBanditFeature k‖ ^ 2 ≤ 2 := by
  fin_cases k <;>
    simp [gaussianBanditFeature, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num

/-- **Assumption 1(c)** for `gaussianBanditModel`: arm $0$ has mean $1 > 0 = \mu_1(\theta_0)$. -/
theorem hasUniqueOptimalArm_gaussianBanditModel :
    HasUniqueOptimalArm gaussianBanditModel gaussianBanditTheta0 0 := by
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
  · rw [armMeasure_gaussianBanditModel]
    exact (memLp_id_gaussianReal 1).integrable le_rfl
  · fin_cases k
    · exact absurd rfl hk
    · simp [armMeasure_gaussianBanditModel, integral_id_gaussianReal, inner_feature_theta0]

private lemma gaussianPDFReal_unit_mul_exp (t x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (t * x - t ^ 2 / 2) = gaussianPDFReal t 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma integral_gaussianRem_sq_eq (μ δ : ℝ) :
    ∫ z, (2 * (Real.exp ((z - μ) * δ / 2 - δ ^ 2 / 4) - 1 - (z - μ) * δ / 2)) ^ 2
      ∂gaussianReal μ 1 =
      4 * (2 + (δ / 2) ^ 2 - 2 * (1 + (δ / 2) ^ 2) * Real.exp (-((δ / 2) ^ 2) / 2)) := by
  have hmap : (gaussianReal μ 1).map (fun z : ℝ ↦ z - μ) = gaussianReal 0 1 := by
    simp only [gaussianReal_map_sub_const, sub_self]
  let t : ℝ := δ / 2
  have hsub : ∫ z, (2 * (Real.exp ((z - μ) * δ / 2 - δ ^ 2 / 4) - 1 - (z - μ) * δ / 2)) ^ 2
      ∂gaussianReal μ 1 =
      4 * ∫ x, (Real.exp (t * x - t ^ 2) - 1 - t * x) ^ 2 ∂gaussianReal 0 1 := by
    rw [← hmap, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
    congr 1; ext z
    have harg : (z - μ) * δ / 2 - δ ^ 2 / 4 = t * (z - μ) - t ^ 2 := by
      dsimp only [t]; ring
    rw [harg]; ring
  rw [hsub]
  congr 1
  have h_e2 : Integrable (fun x ↦ Real.exp (2 * t * x - 2 * t ^ 2)) (gaussianReal 0 1) := by
    have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * t)).const_mul
      (Real.exp (-2 * t ^ 2))
    refine h.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    ring_nf
  have h_e1 : Integrable (fun x ↦ Real.exp (t * x - t ^ 2)) (gaussianReal 0 1) := by
    have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t).const_mul (Real.exp (-t ^ 2))
    refine h.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    ring_nf
  have h_x : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h_x2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp (memLp_id_gaussianReal 2)
  have h_xe1 : Integrable (fun x ↦ x * Real.exp (t * x - t ^ 2)) (gaussianReal 0 1) := by
    have h_lp1 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    have h_lp2 : MemLp (fun x ↦ Real.exp (t * x - t ^ 2)) 2 (gaussianReal 0 1) := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      refine h_e2.congr (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← Real.exp_nat_mul]
      ring_nf
    exact h_lp1.integrable_mul h_lp2
  have hexp_sq (x : ℝ) : (Real.exp (t * x - t ^ 2) - 1 - t * x) ^ 2 =
      Real.exp (2 * t * x - 2 * t ^ 2) - 2 * Real.exp (t * x - t ^ 2) -
        2 * t * (x * Real.exp (t * x - t ^ 2)) + 1 + 2 * t * x + t ^ 2 * x ^ 2 := by
    have hsq : (Real.exp (t * x - t ^ 2)) ^ 2 = Real.exp (2 * t * x - 2 * t ^ 2) := by
      rw [← Real.exp_nat_mul]; ring_nf
    linear_combination hsq
  simp_rw [hexp_sq]
  have hi1 : Integrable (fun x ↦
      Real.exp (2 * t * x - 2 * t ^ 2) - 2 * Real.exp (t * x - t ^ 2)) (gaussianReal 0 1) :=
    h_e2.sub (h_e1.const_mul 2)
  have hi2 : Integrable (fun x ↦
      Real.exp (2 * t * x - 2 * t ^ 2) - 2 * Real.exp (t * x - t ^ 2) -
        2 * t * (x * Real.exp (t * x - t ^ 2))) (gaussianReal 0 1) :=
    hi1.sub (h_xe1.const_mul (2 * t))
  have hi3 : Integrable (fun x ↦
      Real.exp (2 * t * x - 2 * t ^ 2) - 2 * Real.exp (t * x - t ^ 2) -
        2 * t * (x * Real.exp (t * x - t ^ 2)) + 1) (gaussianReal 0 1) :=
    hi2.add (integrable_const (1 : ℝ))
  have hi4 : Integrable (fun x ↦
      Real.exp (2 * t * x - 2 * t ^ 2) - 2 * Real.exp (t * x - t ^ 2) -
        2 * t * (x * Real.exp (t * x - t ^ 2)) + 1 + 2 * t * x) (gaussianReal 0 1) :=
    hi3.add (h_x.const_mul (2 * t))
  rw [integral_add hi4 (h_x2.const_mul (t ^ 2)),
    integral_add hi3 (h_x.const_mul (2 * t)),
    integral_add hi2 (integrable_const (1 : ℝ)),
    integral_sub hi1 (h_xe1.const_mul (2 * t)),
    integral_sub h_e2 (h_e1.const_mul 2)]
  have hi_e2 : ∫ x, Real.exp (2 * t * x - 2 * t ^ 2) ∂gaussianReal 0 1 = 1 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have heq : (fun x ↦ gaussianPDFReal 0 1 x • Real.exp (2 * t * x - 2 * t ^ 2)) =
        gaussianPDFReal (2 * t) 1 := by
      ext x
      simp only [smul_eq_mul]
      have h := gaussianPDFReal_unit_mul_exp (2 * t) x
      convert h using 3
      ring
    rw [heq, integral_gaussianPDFReal_eq_one (2 * t) one_ne_zero]
  have hi_e1 : ∫ x, Real.exp (t * x - t ^ 2) ∂gaussianReal 0 1 = Real.exp (-t ^ 2 / 2) := by
    have hfac : (fun x ↦ Real.exp (t * x - t ^ 2)) =
        fun x ↦ Real.exp (-t ^ 2 / 2) * Real.exp (t * x - t ^ 2 / 2) := by
      ext x; rw [← Real.exp_add]; ring_nf
    rw [hfac, integral_const_mul, integral_gaussianReal_eq_integral_smul one_ne_zero]
    have heq : (fun x ↦ gaussianPDFReal 0 1 x • Real.exp (t * x - t ^ 2 / 2)) =
        gaussianPDFReal t 1 := by
      ext x
      simp only [smul_eq_mul]
      exact gaussianPDFReal_unit_mul_exp t x
    rw [heq, integral_gaussianPDFReal_eq_one t one_ne_zero, mul_one]
  have hi_xe1 : ∫ x, x * Real.exp (t * x - t ^ 2) ∂gaussianReal 0 1 =
      t * Real.exp (-t ^ 2 / 2) := by
    have hfac : (fun x ↦ x * Real.exp (t * x - t ^ 2)) =
        fun x ↦ Real.exp (-t ^ 2 / 2) * (x * Real.exp (t * x - t ^ 2 / 2)) := by
      ext x
      rw [mul_left_comm, ← Real.exp_add]
      ring_nf
    rw [hfac, integral_const_mul, integral_gaussianReal_eq_integral_smul one_ne_zero]
    have heq : (fun x ↦ gaussianPDFReal 0 1 x • (x * Real.exp (t * x - t ^ 2 / 2))) =
        fun x ↦ gaussianPDFReal t 1 x • x := by
      ext x
      simp only [smul_eq_mul]
      rw [← mul_assoc, mul_comm _ x, mul_assoc, gaussianPDFReal_unit_mul_exp t x, mul_comm]
    rw [heq, ← integral_gaussianReal_eq_integral_smul one_ne_zero, integral_id_gaussianReal]
    ring
  have hi_x2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa using hv
  rw [integral_const_mul, integral_const_mul, integral_const, integral_const_mul,
    integral_const_mul, hi_e2, hi_e1, hi_xe1, integral_id_gaussianReal, hi_x2]
  simp only [probReal_univ, one_smul]
  ring

/-- **Assumption 1(a)** (`IsDifferentiableInQuadraticMean`) for `gaussianBanditModel`. -/
theorem isDifferentiableInQuadraticMean_gaussianBanditModel :
    IsDifferentiableInQuadraticMean gaussianBanditModel gaussianBanditTheta0
      gaussianBanditScore gaussianBanditRem := by
  intro k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (measurable_id.sub measurable_const).smul_const (gaussianBanditFeature k)
  · intro ω
    unfold gaussianBanditRem
    fun_prop
  · rw [armMeasure_gaussianBanditModel]
    exact (ContinuousLinearMap.toSpanSingleton ℝ (gaussianBanditFeature k)).comp_memLp'
      ((memLp_id_gaussianReal 2).sub (memLp_const _))
  · rw [armMeasure_gaussianBanditModel]
    have hnorm_eq (z : ℝ) : ‖gaussianBanditScore k z‖ ^ 2 =
        (z - ⟪gaussianBanditFeature k, gaussianBanditTheta0⟫) ^ 2 *
          ‖gaussianBanditFeature k‖ ^ 2 := by
      rw [gaussianBanditScore, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hnorm_eq, integral_mul_const]
    have hv := variance_fun_id_gaussianReal (μ := ⟪gaussianBanditFeature k, gaussianBanditTheta0⟫)
      (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simp only [NNReal.coe_one] at hv
    rw [hv, one_mul]
    fin_cases k <;>
      simp [gaussianBanditFeature, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  · intro ω _ z
    dsimp only [gaussianBanditModel, gaussianBanditScore, gaussianBanditRem, gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, inner_add_right, inner_smul_left, conj_trivial]
    have h_pos_c : 0 < (√(2 * Real.pi))⁻¹ := by positivity
    rw [Real.sqrt_mul h_pos_c.le, Real.sqrt_mul h_pos_c.le,
      mul_div_mul_left _ _ (Real.sqrt_pos.mpr h_pos_c).ne',
      ← Real.sqrt_div (Real.exp_nonneg _), ← Real.exp_sub, Real.sqrt_eq_rpow,
      ← Real.exp_mul]
    have hring :
        1 + (1 / 2 : ℝ) *
          ((z - ⟪gaussianBanditFeature k, gaussianBanditTheta0⟫) *
              ⟪gaussianBanditFeature k, ω⟫ +
            2 * (Real.exp ((z - ⟪gaussianBanditFeature k, gaussianBanditTheta0⟫) *
                ⟪gaussianBanditFeature k, ω⟫ / 2 -
              ⟪gaussianBanditFeature k, ω⟫ ^ 2 / 4) - 1 -
              (z - ⟪gaussianBanditFeature k, gaussianBanditTheta0⟫) *
                ⟪gaussianBanditFeature k, ω⟫ / 2)) =
        Real.exp ((z - ⟪gaussianBanditFeature k, gaussianBanditTheta0⟫) *
            ⟪gaussianBanditFeature k, ω⟫ / 2 -
          ⟪gaussianBanditFeature k, ω⟫ ^ 2 / 4) := by
      ring
    rw [hring]
    congr 1
    ring
  · rw [armMeasure_gaussianBanditModel]
    have hbnd (ω : EuclideanSpace ℝ (Fin 2)) (hω : ω ≠ 0) :
        (∫ z, (gaussianBanditRem k ω z) ^ 2
            ∂gaussianReal ⟪gaussianBanditFeature k, gaussianBanditTheta0⟫ 1) / ‖ω‖ ^ 2 ≤
          ‖ω‖ ^ 2 := by
      dsimp only [gaussianBanditRem]
      rw [integral_gaussianRem_sq_eq]
      let δ : ℝ := ⟪gaussianBanditFeature k, ω⟫
      let t : ℝ := δ / 2
      have hexp_ge : 1 - t ^ 2 / 2 ≤ Real.exp (-t ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (-t ^ 2 / 2)]
      have hnum_le : 4 * (2 + t ^ 2 - 2 * (1 + t ^ 2) * Real.exp (-t ^ 2 / 2)) ≤ 4 * t ^ 4 := by
        nlinarith [sq_nonneg t]
      have hcs : δ ^ 2 ≤ 2 * ‖ω‖ ^ 2 := by
        have h1 : |δ| ≤ ‖gaussianBanditFeature k‖ * ‖ω‖ := abs_real_inner_le_norm _ _
        have h2 : δ ^ 2 ≤ (‖gaussianBanditFeature k‖ * ‖ω‖) ^ 2 := by
          rw [← sq_abs δ]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        calc δ ^ 2 ≤ ‖gaussianBanditFeature k‖ ^ 2 * ‖ω‖ ^ 2 := by
              simpa [mul_pow] using h2
          _ ≤ 2 * ‖ω‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (norm_sq_feature_le_two k) (sq_nonneg _)
      have ht4_le : 4 * t ^ 4 ≤ ‖ω‖ ^ 4 := by
        have h4 : δ ^ 4 ≤ 4 * ‖ω‖ ^ 4 := by
          nlinarith [sq_nonneg (δ ^ 2), sq_nonneg (‖ω‖ ^ 2)]
        dsimp only [t]
        linarith
      have hω_pos : 0 < ‖ω‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hω)
      rw [div_le_iff₀ hω_pos]
      have hcomb : 4 * (2 + t ^ 2 - 2 * (1 + t ^ 2) * Real.exp (-t ^ 2 / 2)) ≤ ‖ω‖ ^ 4 :=
        hnum_le.trans ht4_le
      dsimp only [t, δ] at hcomb
      linarith
    refine squeeze_zero_norm' (a := fun ω : EuclideanSpace ℝ (Fin 2) ↦ ‖ω‖ ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ω hω
      rw [Real.norm_of_nonneg (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))]
      exact hbnd ω hω
    · have hcont : Continuous (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ‖ω‖ ^ 2) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Explicit Fisher information matrices
$\boldsymbol{J}_{\theta_0, k} = \alpha_k \alpha_k^\top$. -/
theorem fisherInfoMatrix_gaussianBanditModel (k l m : Fin 2) :
    fisherInfoMatrix gaussianBanditModel gaussianBanditTheta0 gaussianBanditScore k l m =
      gaussianBanditFeature k l * gaussianBanditFeature k m := by
  rw [fisherInfoMatrix_apply, armMeasure_gaussianBanditModel]
  have hintegrand (z : ℝ) :
      gaussianBanditScore k z l * gaussianBanditScore k z m =
        (gaussianBanditFeature k l * gaussianBanditFeature k m) *
          (z - ⟪gaussianBanditFeature k, gaussianBanditTheta0⟫) ^ 2 := by
    dsimp only [gaussianBanditScore]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  simp_rw [hintegrand, integral_const_mul]
  have hv := variance_fun_id_gaussianReal (μ := ⟪gaussianBanditFeature k, gaussianBanditTheta0⟫)
    (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simp only [NNReal.coe_one] at hv
  rw [hv, mul_one]

/-- **Assumption 1(b)** (`HasZeroScoreInvariance`) for `gaussianBanditModel`. -/
theorem hasZeroScoreInvariance_gaussianBanditModel :
    HasZeroScoreInvariance gaussianBanditModel gaussianBanditTheta0 gaussianBanditScore := by
  intro k
  refine ⟨1, zero_lt_one, fun ϑ₁ _ ϑ₂ _ _ _ hagree ↦ ?_⟩
  have hk_not_zero (j : Fin 2) (hj : gaussianBanditFeature k j ≠ 0) :
      ¬ ∀ᵐ z ∂armMeasure gaussianBanditModel k gaussianBanditTheta0,
        gaussianBanditScore k z j = 0 := by
    intro hae
    have hJ0 : fisherInfoMatrix gaussianBanditModel gaussianBanditTheta0
        gaussianBanditScore k j j = 0 := by
      rw [fisherInfoMatrix_apply]
      exact integral_eq_zero_of_ae (hae.mono fun z hz ↦ by simp [hz])
    rw [fisherInfoMatrix_gaussianBanditModel] at hJ0
    exact mul_self_ne_zero.mpr hj hJ0
  have hinner : ⟪gaussianBanditFeature k, ϑ₁⟫ = ⟪gaussianBanditFeature k, ϑ₂⟫ := by
    fin_cases k
    · have h0 : ϑ₁ 0 = ϑ₂ 0 :=
        (hagree 0).resolve_left (hk_not_zero 0 (by simp [gaussianBanditFeature]))
      have h1 : ϑ₁ 1 = ϑ₂ 1 :=
        (hagree 1).resolve_left (hk_not_zero 1 (by simp [gaussianBanditFeature]))
      simp [PiLp.inner_apply, Fin.sum_univ_two, h0, h1]
    · have h1 : ϑ₁ 1 = ϑ₂ 1 :=
        (hagree 1).resolve_left (hk_not_zero 1 (by simp [gaussianBanditFeature]))
      simp [gaussianBanditFeature, PiLp.inner_apply, Fin.sum_univ_two, h1]
  ext z
  dsimp [gaussianBanditModel]
  rw [hinner]

/-- **Assumption 2($b^*$)** (`IsValidSamplingScheme`) for `uniformBanditPolicy` under `.linear`
with asymptotic allocation $C_0(\theta_0) = C_1(\theta_0) = 1/2$. -/
theorem isValidSamplingScheme_uniformBanditPolicy :
    IsValidSamplingScheme gaussianBanditModel uniformBanditPolicy gaussianBanditTheta0_mem
      0 .linear (fun _ ↦ 1 / 2) := by
  let P := banditInfiniteMeasure gaussianBanditModel uniformBanditPolicy gaussianBanditTheta0_mem
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_banditInfiniteMeasure gaussianBanditModel uniformBanditPolicy
      gaussianBanditTheta0_mem
  have : ∀ n, IsMarkovKernel
      (banditStepKernel gaussianBanditModel uniformBanditPolicy gaussianBanditTheta0 n) :=
    fun n ↦ isMarkovKernel_banditStepKernel gaussianBanditModel uniformBanditPolicy
      gaussianBanditTheta0_mem n
  have : IsProbabilityMeasure
      (banditInitMeasure gaussianBanditModel uniformBanditPolicy gaussianBanditTheta0) :=
    isProbabilityMeasure_banditInitMeasure gaussianBanditModel uniformBanditPolicy
      gaussianBanditTheta0_mem
  let μ_step : Measure (Fin 2 × ℝ) :=
    (armStepKernel gaussianBanditModel gaussianBanditTheta0) ∘ₘ uniformArmMeasure
  have : IsProbabilityMeasure μ_step :=
    isProbabilityMeasure_banditInitMeasure gaussianBanditModel uniformBanditPolicy
      gaussianBanditTheta0_mem
  have hκ_eq (n : ℕ) :
      banditStepKernel gaussianBanditModel uniformBanditPolicy gaussianBanditTheta0 n =
        Kernel.const _ μ_step := by
    ext x s hs
    simp [banditStepKernel_def, uniformBanditPolicy, μ_step]
  have hinit_eq :
      banditInitMeasure gaussianBanditModel uniformBanditPolicy gaussianBanditTheta0 = μ_step := rfl
  have hlaw_coord (n : ℕ) : P.map (fun ω : ℕ → Fin 2 × ℝ ↦ ω n) = μ_step := by
    induction n with
    | zero =>
      let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin 2 × ℝ)
      have h0 : (fun ω : ℕ → Fin 2 × ℝ ↦ ω 0) = e ∘ frestrictLe 0 :=
        funext fun _ ↦ rfl
      rw [h0, ← Measure.map_map e.measurable (measurable_frestrictLe 0)]
      dsimp only [P]
      rw [banditInfiniteMeasure_def]
      dsimp only [Kernel.trajMeasure]
      rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
        Kernel.partialTraj_self]
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply e.measurable hs,
        Measure.bind_apply (e.measurable hs) Kernel.id.aemeasurable]
      simp only [Kernel.id_apply, Measure.dirac_apply' _ (e.measurable hs)]
      rw [lintegral_indicator_one (e.measurable hs),
        Measure.map_apply (MeasurableEquiv.measurable _) (e.measurable hs), hinit_eq]
      have hpre : (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ Fin 2 × ℝ).symm ⁻¹'
          (e ⁻¹' s) = s := by
        ext x; simp [e]
      rw [hpre]
    | succ m _ =>
      have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ ↦ Fin 2 × ℝ)
        (μ₀ := banditInitMeasure gaussianBanditModel uniformBanditPolicy gaussianBanditTheta0)
        (κ := banditStepKernel gaussianBanditModel uniformBanditPolicy gaussianBanditTheta0)
        (a := m)
      have h_indep : P.map (fun ω : ℕ → Fin 2 × ℝ ↦ (frestrictLe m ω, ω (m + 1))) =
          (P.map (frestrictLe m)).prod μ_step := by
        dsimp only [P]
        rw [banditInfiniteMeasure_def]
        simpa [hκ_eq m, Measure.compProd_const] using hcomp.symm
      calc P.map (fun ω : ℕ → Fin 2 × ℝ ↦ ω (m + 1))
          = (P.map (fun ω : ℕ → Fin 2 × ℝ ↦ (frestrictLe m ω, ω (m + 1)))).map Prod.snd :=
            (Measure.map_map measurable_snd ((measurable_frestrictLe m).prodMk
              (measurable_pi_apply (m + 1)))).symm
        _ = ((P.map (frestrictLe m)).prod μ_step).map Prod.snd := by rw [h_indep]
        _ = μ_step := Measure.snd_prod
  have hindep_step (m : ℕ) :
      IndepFun (frestrictLe m) (fun ω : ℕ → Fin 2 × ℝ ↦ ω (m + 1)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_frestrictLe m).aemeasurable
      (measurable_pi_apply (m + 1)).aemeasurable]
    have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ ↦ Fin 2 × ℝ)
      (μ₀ := banditInitMeasure gaussianBanditModel uniformBanditPolicy gaussianBanditTheta0)
      (κ := banditStepKernel gaussianBanditModel uniformBanditPolicy gaussianBanditTheta0)
      (a := m)
    rw [hlaw_coord (m + 1)]
    dsimp only [P]
    rw [banditInfiniteMeasure_def]
    simpa [hκ_eq m, Measure.compProd_const] using hcomp.symm
  have hindep_pair :
      Pairwise (fun i j ↦
        (fun ω : ℕ → Fin 2 × ℝ ↦ ω i) ⟂ᵢ[P] (fun ω : ℕ → Fin 2 × ℝ ↦ ω j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp hlt
      have hproj : (fun ω : ℕ → Fin 2 × ℝ ↦ ω i) =
          (fun x : Π s : Finset.Iic m, Fin 2 × ℝ ↦ x ⟨i, Finset.mem_Iic.mpr hi_le⟩) ∘
            frestrictLe m := funext fun _ ↦ rfl
      rw [hproj]
      exact (hindep_step m).comp (measurable_pi_apply _) measurable_id
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp hgt
      have hproj : (fun ω : ℕ → Fin 2 × ℝ ↦ ω j) =
          (fun x : Π s : Finset.Iic m, Fin 2 × ℝ ↦ x ⟨j, Finset.mem_Iic.mpr hj_le⟩) ∘
            frestrictLe m := funext fun _ ↦ rfl
      rw [hproj]
      exact ((hindep_step m).comp (measurable_pi_apply _) measurable_id).symm
  intro k
  refine ⟨by norm_num, by norm_num, ?_⟩
  let ind_k : Fin 2 × ℝ → ℝ := fun z ↦ if z.1 = k then 1 else 0
  have hind_meas : Measurable ind_k :=
    Measurable.ite ((MeasurableSet.singleton k).preimage measurable_fst)
      measurable_const measurable_const
  let X : ℕ → (ℕ → Fin 2 × ℝ) → ℝ := fun n ω ↦ ind_k (ω n)
  have hX_meas (n : ℕ) : Measurable (X n) := hind_meas.comp (measurable_pi_apply n)
  have hX_int : Integrable (X 0) P :=
    Integrable.of_bound (hX_meas 0).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      dsimp [X, ind_k]; split_ifs <;> norm_num)
  have hX_indep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j) :=
    fun i j hij ↦ (hindep_pair hij).comp hind_meas hind_meas
  have hX_ident (n : ℕ) : IdentDistrib (X n) (X 0) P P := by
    refine ⟨(hX_meas n).aemeasurable, (hX_meas 0).aemeasurable, ?_⟩
    have hcomp (m : ℕ) : X m = ind_k ∘ fun ω : ℕ → Fin 2 × ℝ ↦ ω m := rfl
    rw [hcomp n, hcomp 0, ← Measure.map_map hind_meas (measurable_pi_apply n),
      ← Measure.map_map hind_meas (measurable_pi_apply 0), hlaw_coord n, hlaw_coord 0]
  have hmean : P[X 0] = 1 / 2 := by
    change ∫ ω, ind_k (ω 0) ∂P = 1 / 2
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hind_meas.aestronglyMeasurable,
      hlaw_coord 0]
    have hμ_step : μ_step =
        (1 / 2 : ℝ≥0∞) • (armStepKernel gaussianBanditModel gaussianBanditTheta0 0) +
        (1 / 2 : ℝ≥0∞) • (armStepKernel gaussianBanditModel gaussianBanditTheta0 1) := by
      refine Measure.ext fun s hs ↦ ?_
      dsimp only [μ_step, uniformArmMeasure]
      rw [Measure.bind_apply hs
          (armStepKernel gaussianBanditModel gaussianBanditTheta0).aemeasurable,
        lintegral_smul_measure, lintegral_add_measure,
        lintegral_dirac' _
          ((armStepKernel gaussianBanditModel gaussianBanditTheta0).measurable_coe hs),
        lintegral_dirac' _
          ((armStepKernel gaussianBanditModel gaussianBanditTheta0).measurable_coe hs)]
      simp only [add_apply, smul_apply, smul_eq_mul, mul_add]
    have hfin (a : Fin 2) :
        IsFiniteMeasure (armStepKernel gaussianBanditModel gaussianBanditTheta0 a) := by
      rw [armStepKernel_def]
      have := isProbabilityMeasure_armMeasure gaussianBanditModel a gaussianBanditTheta0_mem
      infer_instance
    have hint_arm (a : Fin 2) :
        Integrable ind_k (armStepKernel gaussianBanditModel gaussianBanditTheta0 a) :=
      Integrable.of_bound hind_meas.aestronglyMeasurable 1
        (.of_forall fun _ ↦ by dsimp [ind_k]; split_ifs <;> norm_num)
    have hprob_arm (a : Fin 2) :
        (armMeasure gaussianBanditModel a gaussianBanditTheta0).real Set.univ = 1 := by
      have h_univ := (isProbabilityMeasure_armMeasure gaussianBanditModel a
        gaussianBanditTheta0_mem).measure_univ
      simp only [Measure.real, h_univ, ENNReal.toReal_one]
    have hint_arm_val (a : Fin 2) :
        ∫ z, ind_k z ∂(armStepKernel gaussianBanditModel gaussianBanditTheta0 a) =
          if a = k then 1 else 0 := by
      rw [armStepKernel_def,
        integral_map measurable_prodMk_left.aemeasurable hind_meas.aestronglyMeasurable]
      dsimp only [ind_k]
      rw [integral_const (if a = k then (1 : ℝ) else 0)]
      simp only [hprob_arm, smul_eq_mul, one_mul]
    rw [hμ_step, integral_add_measure ((hint_arm 0).smul_measure (by norm_num))
      ((hint_arm 1).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, hint_arm_val 0, hint_arm_val 1]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    fin_cases k <;> norm_num
  change ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ (infPullCount k T ω : ℝ) / (T : ℝ)) atTop (𝓝 (1 / 2))
  filter_upwards [strong_law_ae X hX_int hX_indep hX_ident] with ω hω
  rw [hmean] at hω
  refine hω.congr fun T ↦ ?_
  simp only [infPullCount_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, X, ind_k, smul_eq_mul, div_eq_inv_mul]

/-- Limiting Fisher information matrix $\boldsymbol{\mathcal{J}} = \frac{1}{2}
\begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$. -/
theorem limitFisherInfoMatrix_gaussianBanditModel :
    limitFisherInfoMatrix gaussianBanditModel gaussianBanditTheta0 gaussianBanditScore
      0 .linear (fun _ ↦ 1 / 2) =
      Matrix.of fun l m : Fin 2 ↦ (1 / 2 : ℝ) * (1 + if l = 1 ∧ m = 1 then 1 else 0) := by
  ext l m
  simp only [limitFisherInfoMatrix_def, Matrix.of_apply, fisherInfoMatrix_gaussianBanditModel,
    gaussianBanditFeature, Fin.sum_univ_two]
  fin_cases l <;> fin_cases m <;> norm_num

/-- **Joint non-vacuity witness for `ProbabilityTheory.HasLAN` and Propositions 1–2**:
the $2$-armed linear-Gaussian bandit under uniform random exploration satisfies
`ProbabilityTheory.HasLAN` at $\theta_0 = (1, 0)$ with rate $\sqrt{T}$ and nonsingular limit
Fisher information $\boldsymbol{\mathcal{J}} = \frac{1}{2}\begin{pmatrix} 1 & 1 \\ 1 & 2
\end{pmatrix}$. -/
theorem hasLAN_gaussianBanditModel :
    HasLAN atTop (banditExperimentMeasure gaussianBanditModel uniformBanditPolicy
      gaussianBanditTheta0_mem) gaussianBanditTheta0
      (fun T : ℕ ↦ Real.sqrt (T : ℝ))
      (totalCentralSeq gaussianBanditModel gaussianBanditTheta0 gaussianBanditScore 0 .linear)
      (banditExperimentLogLikRatio gaussianBanditModel gaussianBanditTheta0)
      (limitFisherInfoMatrix gaussianBanditModel gaussianBanditTheta0 gaussianBanditScore
        0 .linear (fun _ ↦ 1 / 2)) := by
  refine hasLAN_of_pos_fisherInfoMatrix_optArm gaussianBanditModel uniformBanditPolicy
    gaussianBanditTheta0_mem isDifferentiableInQuadraticMean_gaussianBanditModel
    hasZeroScoreInvariance_gaussianBanditModel 0 isValidSamplingScheme_uniformBanditPolicy ?_
  intro j
  rw [fisherInfoMatrix_gaussianBanditModel]
  fin_cases j <;> simp [gaussianBanditFeature]

end Papers.arxiv_2512_12192
