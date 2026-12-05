module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikil Foss, Andrew Lamperski, "A Neural
   Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds",
   arXiv:2510.05386 (v1), https://arxiv.org/abs/2510.05386. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05386.NormalizationTracking
public import Papers.arxiv_2510_05386.OptimizationConstants

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Convex Optimization Analysis for Random-Feature KL Divergence Estimation

This module establishes Lemma 12 (`lem:cvx`) from Foss and Lamperski (`arXiv:2510.05386v1`),
proving convexity and continuity of the variational KL objective $f(\theta)$, existence of a
constrained minimizer $\theta^\star \in \Theta$, and the expected excess risk bound for the
Cesàro average $\overline{\theta}_T$.

## Main declarations

- `exactGrad`, `klObjective_sub_le_inner_exactGrad`, `convexOn_klObjective`,
  `continuous_klObjective`, `exists_minimizer_klObjective`: exact gradient, first-order
  convexity inequality, convexity, continuity, and existence of a constrained minimizer.
- `expected_klObjective_algAvgTheta_sub_le`, `expected_klObjective_algAvgTheta_sub_sInf_le`:
  expected regret and excess risk bounds for the Cesàro average $\overline{\theta}_T$.

## Source correspondence

- `mainProof.tex` (`\label{lem:cvx}`, `\label{eq:convexSumExpand}`).

## Formalization notes

Because `lem:zError` (`mainProof.tex`) inadvertently carries an extra factor of $\alpha$ in the
normalization-tracking drift term, substituting `lem:zError` into `lem:cvx` yields
$r L_F L_z D_\Theta G$ rather than $\alpha r L_F L_z D_\Theta G$ in
`expected_klObjective_algAvgTheta_sub_le` and `expected_klObjective_algAvgTheta_sub_sInf_le`.
-/

namespace Papers.arxiv_2510_05386

open MeasureTheory Set
open scoped ENNReal

public section

/-! ### Convex Optimization Analysis -/

/-- Exact gradient $\nabla_\theta f(\theta) = -\mathbb{E}_{\mathbb{P}}[\phi(x)] +
\frac{1}{z^\star(\theta)} \mathbb{E}_{\mathbb{Q}}[e^{\phi(y)^\top \theta} \phi(y)]$ of the
variational objective $f(\theta)$. -/
noncomputable def exactGrad {n m : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin n)))
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  -(∫ x, randomFeature w b x ∂P) +
    (zStar Q w b θ)⁻¹ • ∫ y, Real.exp (rfNet w b θ y) • randomFeature w b y ∂Q

lemma exactGrad_def {n m : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin n)))
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    exactGrad P Q w b θ =
      -(∫ x, randomFeature w b x ∂P) +
        (zStar Q w b θ)⁻¹ • ∫ y, Real.exp (rfNet w b θ y) • randomFeature w b y ∂Q := by
  unfold exactGrad; rfl

private lemma zStar_pos {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hR : 0 ≤ R)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R) (θ : EuclideanSpace ℝ (Fin m)) :
    0 < zStar Q w b θ := by
  have := hsupp.isProbability_right
  rw [zStar_def]
  have hint := integrable_exp_rfNet hsupp hR hw hb θ
  have hlow : Real.exp (-(2 * R * Real.sqrt m * ‖θ‖)) ≤ ∫ y, Real.exp (rfNet w b θ y) ∂Q := by
    calc
      Real.exp (-(2 * R * Real.sqrt m * ‖θ‖))
        = ∫ _y, Real.exp (-(2 * R * Real.sqrt m * ‖θ‖)) ∂Q := by simp
      _ ≤ ∫ y, Real.exp (rfNet w b θ y) ∂Q := by
          refine integral_mono_ae (integrable_const _) hint ?_
          filter_upwards [ae_mem_closedBall_right hsupp] with y hy
          refine Real.exp_le_exp.mpr ?_
          have habs : |rfNet w b θ y| ≤ 2 * R * Real.sqrt m * ‖θ‖ := by
            rw [rfNet_def]
            calc
              |inner ℝ (randomFeature w b y) θ|
                ≤ ‖randomFeature w b y‖ * ‖θ‖ := abs_real_inner_le_norm _ _
              _ ≤ 2 * R * Real.sqrt m * ‖θ‖ :=
                  mul_le_mul_of_nonneg_right (norm_randomFeature_le hR hw hb hy) (norm_nonneg θ)
          linarith [(abs_le.mp habs).1]
  exact lt_of_lt_of_le (Real.exp_pos _) hlow

private lemma integrable_randomFeature_left {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hR : 0 ≤ R)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R) :
    Integrable (randomFeature w b) P := by
  have := hsupp.isProbability_left
  refine Integrable.of_bound (continuous_randomFeature w b).aestronglyMeasurable
    (2 * R * Real.sqrt m) ?_
  filter_upwards [ae_mem_closedBall_left hsupp] with x hx
  exact norm_randomFeature_le hR hw hb hx

private lemma integrable_rfNet_left {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hR : 0 ≤ R)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R) (θ : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun x ↦ rfNet w b θ x) P := by
  have := hsupp.isProbability_left
  refine Integrable.of_bound (continuous_rfNet_right w b θ).aestronglyMeasurable
    (2 * R * Real.sqrt m * ‖θ‖) ?_
  filter_upwards [ae_mem_closedBall_left hsupp] with x hx
  rw [Real.norm_eq_abs, rfNet_def]
  calc
    |inner ℝ (randomFeature w b x) θ|
      ≤ ‖randomFeature w b x‖ * ‖θ‖ := abs_real_inner_le_norm _ _
    _ ≤ 2 * R * Real.sqrt m * ‖θ‖ :=
        mul_le_mul_of_nonneg_right (norm_randomFeature_le hR hw hb hx) (norm_nonneg θ)

private lemma integrable_exp_smul_randomFeature {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hR : 0 ≤ R)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R) (θ : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y ↦ Real.exp (rfNet w b θ y) • randomFeature w b y) Q := by
  have := hsupp.isProbability_right
  refine Integrable.of_bound
    ((Real.continuous_exp.comp (continuous_rfNet_right w b θ)).smul
      (continuous_randomFeature w b)).aestronglyMeasurable
    (Real.exp (2 * R * Real.sqrt m * ‖θ‖) * (2 * R * Real.sqrt m)) ?_
  filter_upwards [ae_mem_closedBall_right hsupp] with y hy
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (rfNet w b θ y) ≤ Real.exp (2 * R * Real.sqrt m * ‖θ‖) := by
    refine Real.exp_le_exp.mpr ?_
    rw [rfNet_def]
    calc
      inner ℝ (randomFeature w b y) θ ≤ |inner ℝ (randomFeature w b y) θ| := le_abs_self _
      _ ≤ ‖randomFeature w b y‖ * ‖θ‖ := abs_real_inner_le_norm _ _
      _ ≤ 2 * R * Real.sqrt m * ‖θ‖ :=
          mul_le_mul_of_nonneg_right (norm_randomFeature_le hR hw hb hy) (norm_nonneg θ)
  exact mul_le_mul hexp (norm_randomFeature_le hR hw hb hy) (norm_nonneg _) (Real.exp_pos _).le

private lemma measurable_exactGrad {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hR : 0 ≤ R)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R) :
    Measurable (exactGrad P Q w b) := by
  have := hsupp.isProbability_right
  have heq : exactGrad P Q w b =
      fun θ' ↦ -(∫ x, randomFeature w b x ∂P) +
        (zStar Q w b θ')⁻¹ •
          ∫ y, Real.exp (rfNet w b θ' y) • randomFeature w b y ∂Q := by
    ext θ'; rw [exactGrad_def]
  rw [heq]
  have hPhi_y : Measurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
        Real.exp (rfNet w b p.1 p.2) • randomFeature w b p.2) := by
    have heq_y : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
        Real.exp (rfNet w b p.1 p.2) • randomFeature w b p.2) =
        fun p ↦ Real.exp (inner ℝ (randomFeature w b p.2) p.1) • randomFeature w b p.2 := by
      ext p; rw [rfNet_def]
    rw [heq_y]
    have hφ : Measurable
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
          randomFeature w b p.2) :=
      (continuous_randomFeature w b).measurable.comp measurable_snd
    have hexp := Real.measurable_exp.comp
      (continuous_inner.measurable.comp (hφ.prodMk measurable_fst))
    exact hexp.smul hφ
  have hint_y : StronglyMeasurable
      (fun θ' ↦ ∫ y, Real.exp (rfNet w b θ' y) • randomFeature w b y ∂Q) :=
    hPhi_y.stronglyMeasurable.integral_prod_right'
  exact measurable_const.add
    (((continuous_zStar hsupp hR hw hb).measurable.inv).smul hint_y.measurable)

private lemma norm_exactGrad_le {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R CΘ : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hm : 1 ≤ m) (hR : 0 ≤ R) (hC : 0 ≤ CΘ)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ paramBox m CΘ) :
    ‖exactGrad P Q w b θ‖ ≤
      2 * R * Real.sqrt m +
        Real.exp (2 * R * CΘ) * (Real.exp (2 * R * CΘ) * (2 * R * Real.sqrt m)) := by
  have := hsupp.isProbability_left
  have := hsupp.isProbability_right
  rw [exactGrad_def]
  have hP_le : ‖∫ x, randomFeature w b x ∂P‖ ≤ 2 * R * Real.sqrt m := by
    calc
      ‖∫ x, randomFeature w b x ∂P‖ ≤ ∫ x, ‖randomFeature w b x‖ ∂P :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _x, 2 * R * Real.sqrt m ∂P :=
        integral_mono_ae (integrable_randomFeature_left hsupp hR hw hb).norm
          (integrable_const _) (by
            filter_upwards [ae_mem_closedBall_left hsupp] with x hx
            exact norm_randomFeature_le hR hw hb hx)
      _ = 2 * R * Real.sqrt m := by simp
  have hQ_le : ‖∫ y, Real.exp (rfNet w b θ y) • randomFeature w b y ∂Q‖ ≤
      Real.exp (2 * R * CΘ) * (2 * R * Real.sqrt m) := by
    calc
      ‖∫ y, Real.exp (rfNet w b θ y) • randomFeature w b y ∂Q‖
        ≤ ∫ y, ‖Real.exp (rfNet w b θ y) • randomFeature w b y‖ ∂Q :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _y, Real.exp (2 * R * CΘ) * (2 * R * Real.sqrt m) ∂Q :=
          integral_mono_ae (integrable_exp_smul_randomFeature hsupp hR hw hb θ).norm
            (integrable_const _) (by
              filter_upwards [ae_mem_closedBall_right hsupp] with y hy
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              have hexp : Real.exp (rfNet w b θ y) ≤ Real.exp (2 * R * CΘ) :=
                Real.exp_le_exp.mpr
                  ((le_abs_self _).trans (abs_rfNet_le hm hR hC hw hb hy hθ))
              exact mul_le_mul hexp (norm_randomFeature_le hR hw hb hy)
                (norm_nonneg _) (Real.exp_pos _).le)
      _ = Real.exp (2 * R * CΘ) * (2 * R * Real.sqrt m) := by simp
  have hz_inv : (zStar Q w b θ)⁻¹ ≤ Real.exp (2 * R * CΘ) := by
    have hzStar_mem := zStar_mem_zInterval hsupp hm hR hC hw hb hθ
    rw [zInterval_def, mem_Icc] at hzStar_mem
    calc
      (zStar Q w b θ)⁻¹ ≤ (Real.exp (-2 * R * CΘ))⁻¹ :=
        inv_anti₀ (Real.exp_pos _) hzStar_mem.1
      _ = Real.exp (2 * R * CΘ) := by rw [← Real.exp_neg]; ring_nf
  have hQ_term :
      ‖(zStar Q w b θ)⁻¹ • ∫ y, Real.exp (rfNet w b θ y) • randomFeature w b y ∂Q‖ ≤
        Real.exp (2 * R * CΘ) * (Real.exp (2 * R * CΘ) * (2 * R * Real.sqrt m)) := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (zStar_pos hsupp hR hw hb θ))]
    exact mul_le_mul hz_inv hQ_le (norm_nonneg _) (Real.exp_pos _).le
  calc
    ‖-(∫ x, randomFeature w b x ∂P) +
        (zStar Q w b θ)⁻¹ • ∫ y, Real.exp (rfNet w b θ y) • randomFeature w b y ∂Q‖
      ≤ ‖-(∫ x, randomFeature w b x ∂P)‖ +
          ‖(zStar Q w b θ)⁻¹ • ∫ y, Real.exp (rfNet w b θ y) • randomFeature w b y ∂Q‖ :=
        norm_add_le _ _
    _ ≤ 2 * R * Real.sqrt m +
          Real.exp (2 * R * CΘ) * (Real.exp (2 * R * CΘ) * (2 * R * Real.sqrt m)) := by
        rw [norm_neg]
        exact add_le_add hP_le hQ_term

/-- First-order gradient supporting inequality for the convex Donsker–Varadhan objective:
$f(\theta) - f(\theta') \le \langle \nabla_\theta f(\theta), \theta - \theta' \rangle$. -/
theorem klObjective_sub_le_inner_exactGrad {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hR : 0 ≤ R)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    (θ θ' : EuclideanSpace ℝ (Fin m)) :
    klObjective P Q w b θ - klObjective P Q w b θ' ≤
      inner ℝ (exactGrad P Q w b θ) (θ - θ') := by
  have := hsupp.isProbability_left
  have := hsupp.isProbability_right
  have hz_pos : 0 < zStar Q w b θ := zStar_pos hsupp hR hw hb θ
  have hz'_pos : 0 < zStar Q w b θ' := zStar_pos hsupp hR hw hb θ'
  let wDens : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ Real.exp (rfNet w b θ y) / zStar Q w b θ
  have hw_nonneg : ∀ y, 0 ≤ wDens y := fun y ↦ div_nonneg (Real.exp_pos _).le hz_pos.le
  have hw_int : Integrable wDens Q :=
    (integrable_exp_rfNet hsupp hR hw hb θ).div_const _
  let Qt : Measure (EuclideanSpace ℝ (Fin n)) :=
    Q.withDensity (fun y ↦ ENNReal.ofReal (wDens y))
  have hw_meas : Measurable (fun y ↦ ENNReal.ofReal (wDens y)) :=
    ((Real.continuous_exp.comp
      (continuous_rfNet_right w b θ)).div_const _).measurable.ennreal_ofReal
  have hw_lt_top : ∀ᵐ y ∂Q, ENNReal.ofReal (wDens y) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hQt_prob : IsProbabilityMeasure Qt := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all _ hw_nonneg)]
    have hsum1 : ∫ y, wDens y ∂Q = 1 := by
      dsimp only [wDens]
      rw [integral_div, ← zStar_def, div_self hz_pos.ne']
    rw [hsum1, ENNReal.ofReal_one]
  let fDiff : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ rfNet w b (θ' - θ) y
  have hf_int : Integrable fDiff Qt := by
    rw [integrable_withDensity_iff hw_meas hw_lt_top]
    have heq : (fun y ↦ fDiff y * (ENNReal.ofReal (wDens y)).toReal) =
        fun y ↦ (zStar Q w b θ)⁻¹ *
          inner ℝ (θ' - θ) (Real.exp (rfNet w b θ y) • randomFeature w b y) := by
      ext y
      rw [ENNReal.toReal_ofReal (hw_nonneg y), real_inner_comm, inner_smul_left,
        RCLike.conj_to_real]
      dsimp only [wDens, fDiff]
      rw [rfNet_def, rfNet_def]
      ring
    have hint_in : Integrable
        (fun y ↦ inner ℝ (θ' - θ) (Real.exp (rfNet w b θ y) • randomFeature w b y)) Q := by
      refine Integrable.of_bound
        ((continuous_const.inner ((Real.continuous_exp.comp (continuous_rfNet_right w b θ)).smul
          (continuous_randomFeature w b))).aestronglyMeasurable)
        (‖θ' - θ‖ * (Real.exp (2 * R * Real.sqrt m * ‖θ‖) * (2 * R * Real.sqrt m))) ?_
      filter_upwards [ae_mem_closedBall_right hsupp] with y hy
      rw [Real.norm_eq_abs]
      have habs : rfNet w b θ y ≤ 2 * R * Real.sqrt m * ‖θ‖ := by
        rw [rfNet_def]
        exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_randomFeature_le hR hw hb hy) (norm_nonneg θ)))
      have hterm : ‖Real.exp (rfNet w b θ y) • randomFeature w b y‖ ≤
          Real.exp (2 * R * Real.sqrt m * ‖θ‖) * (2 * R * Real.sqrt m) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.mpr habs) (norm_randomFeature_le hR hw hb hy)
          (norm_nonneg _) (Real.exp_pos _).le
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hterm (norm_nonneg _))
    rw [heq]
    exact hint_in.const_mul _
  have hexp_f_int : Integrable (fun y ↦ Real.exp (fDiff y)) Qt := by
    rw [integrable_withDensity_iff hw_meas hw_lt_top]
    have heq : (fun y ↦ Real.exp (fDiff y) * (ENNReal.ofReal (wDens y)).toReal) =
        fun y ↦ (zStar Q w b θ)⁻¹ * Real.exp (rfNet w b θ' y) := by
      ext y
      rw [ENNReal.toReal_ofReal (hw_nonneg y)]
      dsimp only [wDens, fDiff]
      have hsum : rfNet w b θ y + rfNet w b (θ' - θ) y = rfNet w b θ' y := by
        rw [rfNet_def, rfNet_def, rfNet_def, ← inner_add_right]
        congr 1; abel
      rw [div_eq_mul_inv, ← mul_assoc, mul_comm (Real.exp (rfNet w b (θ' - θ) y)),
        ← Real.exp_add, hsum, mul_comm]
    rw [heq]
    exact (integrable_exp_rfNet hsupp hR hw hb θ').const_mul _
  have hjensen : Real.exp (∫ y, fDiff y ∂Qt) ≤ ∫ y, Real.exp (fDiff y) ∂Qt :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) hf_int hexp_f_int
  have hQt_f : ∫ y, fDiff y ∂Qt =
      inner ℝ ((zStar Q w b θ)⁻¹ •
        ∫ y, Real.exp (rfNet w b θ y) • randomFeature w b y ∂Q) (θ' - θ) := by
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt_top]
    have heq : (fun y ↦ (ENNReal.ofReal (wDens y)).toReal • fDiff y) =
        fun y ↦ (zStar Q w b θ)⁻¹ *
          inner ℝ (θ' - θ) (Real.exp (rfNet w b θ y) • randomFeature w b y) := by
      ext y
      dsimp only [wDens, fDiff]
      rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hz_pos.le), smul_eq_mul,
        real_inner_comm, inner_smul_left, RCLike.conj_to_real, rfNet_def, rfNet_def]
      ring
    rw [heq, integral_const_mul,
      integral_inner (integrable_exp_smul_randomFeature hsupp hR hw hb θ) (θ' - θ),
      real_inner_comm, inner_smul_left, RCLike.conj_to_real]
  have hQt_exp : ∫ y, Real.exp (fDiff y) ∂Qt = zStar Q w b θ' / zStar Q w b θ := by
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt_top]
    have heq : (fun y ↦ (ENNReal.ofReal (wDens y)).toReal • Real.exp (fDiff y)) =
        fun y ↦ (zStar Q w b θ)⁻¹ * Real.exp (rfNet w b θ' y) := by
      ext y
      rw [ENNReal.toReal_ofReal (hw_nonneg y), smul_eq_mul]
      dsimp only [wDens, fDiff]
      have hsum : rfNet w b θ y + rfNet w b (θ' - θ) y = rfNet w b θ' y := by
        rw [rfNet_def, rfNet_def, rfNet_def, ← inner_add_right]
        congr 1; abel
      rw [div_eq_mul_inv, mul_comm _ (zStar Q w b θ)⁻¹, mul_assoc, ← Real.exp_add, hsum]
    rw [heq, integral_const_mul, ← zStar_def, div_eq_mul_inv, mul_comm]
  have hlog_bound :
      inner ℝ ((zStar Q w b θ)⁻¹ •
        ∫ y, Real.exp (rfNet w b θ y) • randomFeature w b y ∂Q) (θ' - θ) ≤
        Real.log (zStar Q w b θ') - Real.log (zStar Q w b θ) := by
    rw [← hQt_f]
    have hlog := Real.log_le_log (Real.exp_pos _) hjensen
    rw [Real.log_exp, hQt_exp, Real.log_div hz'_pos.ne' hz_pos.ne'] at hlog
    exact hlog
  have hP_diff : -(∫ x, rfNet w b θ x ∂P) - (-(∫ x, rfNet w b θ' x ∂P)) =
      inner ℝ (∫ x, randomFeature w b x ∂P) (θ' - θ) := by
    have hsub : (fun x ↦ rfNet w b θ' x - rfNet w b θ x) =
        fun x ↦ inner ℝ (θ' - θ) (randomFeature w b x) := by
      ext x
      rw [rfNet_def, rfNet_def, ← inner_sub_right, real_inner_comm]
    calc
      -(∫ x, rfNet w b θ x ∂P) - (-(∫ x, rfNet w b θ' x ∂P))
        = (∫ x, rfNet w b θ' x ∂P) - (∫ x, rfNet w b θ x ∂P) := by ring
      _ = ∫ x, (rfNet w b θ' x - rfNet w b θ x) ∂P :=
          (integral_sub (integrable_rfNet_left hsupp hR hw hb θ')
            (integrable_rfNet_left hsupp hR hw hb θ)).symm
      _ = ∫ x, inner ℝ (θ' - θ) (randomFeature w b x) ∂P := by rw [hsub]
      _ = inner ℝ (θ' - θ) (∫ x, randomFeature w b x ∂P) :=
          integral_inner (integrable_randomFeature_left hsupp hR hw hb) (θ' - θ)
      _ = inner ℝ (∫ x, randomFeature w b x ∂P) (θ' - θ) := real_inner_comm _ _
  rw [klObjective_def, klObjective_def, ← zStar_def, ← zStar_def, exactGrad_def]
  have hgrad_id : inner ℝ (-(∫ x, randomFeature w b x ∂P) +
      (zStar Q w b θ)⁻¹ • ∫ y, Real.exp (rfNet w b θ y) • randomFeature w b y ∂Q) (θ - θ') =
      inner ℝ (∫ x, randomFeature w b x ∂P) (θ' - θ) -
        inner ℝ ((zStar Q w b θ)⁻¹ •
          ∫ y, Real.exp (rfNet w b θ y) • randomFeature w b y ∂Q) (θ' - θ) := by
    have hneg : θ - θ' = -(θ' - θ) := (neg_sub θ' θ).symm
    rw [hneg, inner_add_left, inner_neg_left, inner_neg_right, inner_neg_right]
    ring
  linarith

/-- The negated Donsker–Varadhan variational objective $f(\theta)$ is convex on $\mathbb{R}^m$. -/
theorem convexOn_klObjective {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hR : 0 ≤ R)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R) :
    ConvexOn ℝ Set.univ (klObjective P Q w b) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b' ha hb' hab ↦ ?_⟩
  let θ : EuclideanSpace ℝ (Fin m) := a • θ₁ + b' • θ₂
  have h1 := klObjective_sub_le_inner_exactGrad hsupp hR hw hb θ θ₁
  have h2 := klObjective_sub_le_inner_exactGrad hsupp hR hw hb θ θ₂
  have ha1 : a * a + b' * a = a := by linear_combination a * hab
  have hb1 : a * b' + b' * b' = b' := by linear_combination b' * hab
  have hcomb : a • (θ - θ₁) + b' • (θ - θ₂) = 0 := by
    dsimp only [θ]
    calc
      a • (a • θ₁ + b' • θ₂ - θ₁) + b' • (a • θ₁ + b' • θ₂ - θ₂)
        = (a • (a • θ₁) + a • (b' • θ₂) - a • θ₁) +
            (b' • (a • θ₁) + b' • (b' • θ₂) - b' • θ₂) := by
          simp only [smul_add, smul_sub]
      _ = ((a • (a • θ₁) + b' • (a • θ₁)) - a • θ₁) +
            ((a • (b' • θ₂) + b' • (b' • θ₂)) - b' • θ₂) := by abel
      _ = ((a * a + b' * a) • θ₁ - a • θ₁) +
            ((a * b' + b' * b') • θ₂ - b' • θ₂) := by
          simp only [smul_smul, ← add_smul]
      _ = 0 := by
          rw [ha1, hb1, sub_self, sub_self, add_zero]
  have hlin : a * inner ℝ (exactGrad P Q w b θ) (θ - θ₁) +
      b' * inner ℝ (exactGrad P Q w b θ) (θ - θ₂) = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hcomb, inner_zero_right]
  have hsum : a * (klObjective P Q w b θ - klObjective P Q w b θ₁) +
      b' * (klObjective P Q w b θ - klObjective P Q w b θ₂) ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb']
  have hlhs : a * (klObjective P Q w b θ - klObjective P Q w b θ₁) +
      b' * (klObjective P Q w b θ - klObjective P Q w b θ₂) =
      klObjective P Q w b θ - (a * klObjective P Q w b θ₁ + b' * klObjective P Q w b θ₂) := by
    linear_combination klObjective P Q w b θ * hab
  simp only [smul_eq_mul] at *
  linarith

/-- The variational objective $f(\theta)$ is continuous on $\mathbb{R}^m$. -/
theorem continuous_klObjective {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hR : 0 ≤ R)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R) :
    Continuous (klObjective P Q w b) := by
  have heq : klObjective P Q w b =
      fun θ ↦ -(inner ℝ (∫ x, randomFeature w b x ∂P) θ) + Real.log (zStar Q w b θ) := by
    ext θ
    rw [klObjective_def, ← zStar_def]
    congr 2
    have hrew : (fun x ↦ rfNet w b θ x) = fun x ↦ inner ℝ θ (randomFeature w b x) := by
      ext x; rw [rfNet_def, real_inner_comm]
    rw [hrew, integral_inner (integrable_randomFeature_left hsupp hR hw hb) θ, real_inner_comm]
  rw [heq]
  exact ((continuous_const.inner continuous_id).neg).add
    ((continuous_zStar hsupp hR hw hb).log fun θ ↦ (zStar_pos hsupp hR hw hb θ).ne')

/-- There exists a global minimizer $\theta^\star \in \Theta$ of $f(\theta)$ over $\Theta$. -/
theorem exists_minimizer_klObjective {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R CΘ : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hR : 0 ≤ R) (hC : 0 ≤ CΘ)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R) :
    ∃ θStar ∈ paramBox m CΘ, ∀ θ ∈ paramBox m CΘ,
      klObjective P Q w b θStar ≤ klObjective P Q w b θ :=
  (isCompact_paramBox m CΘ).exists_isMinOn (nonempty_paramBox hC)
    (continuous_klObjective hsupp hR hw hb).continuousOn

/-- Expected regret bound for the Cesàro average $\overline{\theta}_T$: for all $T \ge 1$,
$\alpha \in (0, 1)$, $r > 0$, and any reference parameter $\theta^\star \in \Theta$,
$\mathbb{E}[f(\overline{\theta}_T)] - f(\theta^\star) \le
\frac{L_F D_\Theta D_{\mathcal{Z}}}{\alpha T} + \frac{D_\Theta^2}{2 \alpha r T} +
r L_F L_z D_\Theta G + \frac{\alpha r G^2}{2} + \sqrt{\alpha}\nu L_F D_\Theta$. -/
theorem expected_klObjective_algAvgTheta_sub_le {n m T : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R CΘ α r : ℝ}
    (hsupp : HasBallSupport P Q Ω R)
    (hm : 1 ≤ m) (hT : 1 ≤ T) (hR : 0 ≤ R) (hC : 0 ≤ CΘ)
    (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {θ₀ θStar : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ}
    (hθ₀ : θ₀ ∈ paramBox m CΘ) (hz₀ : z₀ ∈ zInterval R CΘ)
    (hθStar : θStar ∈ paramBox m CΘ) :
    ∫ ζ, klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) ∂(trajMeasure P Q) -
      klObjective P Q w b θStar ≤
      (lipF m R CΘ * diamTheta m CΘ * diamZ R CΘ) / (α * (T : ℝ)) +
        (diamTheta m CΘ) ^ 2 / (2 * α * r * (T : ℝ)) +
        r * lipF m R CΘ * lipZ m R CΘ * diamTheta m CΘ * gradBoundG m R CΘ +
        α * r * ((gradBoundG m R CΘ) ^ 2 / 2) +
        Real.sqrt α * varBoundNu R CΘ * lipF m R CΘ * diamTheta m CΘ := by
  have := hsupp.isProbability_left
  have := hsupp.isProbability_right
  have : IsProbabilityMeasure (trajMeasure P Q) := by
    rw [trajMeasure_def]; infer_instance
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLF_nonneg : 0 ≤ lipF m R CΘ := by rw [lipF_def]; positivity
  have hD_nonneg : 0 ≤ diamTheta m CΘ := by rw [diamTheta_def]; positivity
  have hLz_nonneg : 0 ≤ lipZ m R CΘ := by rw [lipZ_def]; positivity
  have hG_nonneg : 0 ≤ gradBoundG m R CΘ := by rw [gradBoundG_def]; positivity
  have hnu_nonneg : 0 ≤ varBoundNu R CΘ := by rw [varBoundNu_def]; positivity
  have hdZ_nonneg : 0 ≤ diamZ R CΘ := by rw [diamZ_def]; positivity
  let θ : ℕ → (ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) :=
    fun k ζ ↦ (algIter CΘ α r w b θ₀ z₀ ζ k).1
  let z : ℕ → (ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun k ζ ↦ (algIter CΘ α r w b θ₀ z₀ ζ k).2
  have hcvx := convexOn_klObjective hsupp hR hw hb
  have hjensen_pt : ∀ ζ,
      klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) - klObjective P Q w b θStar ≤
        (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
          inner ℝ (exactGrad P Q w b (θ k ζ)) (θ k ζ - θStar) := by
    intro ζ
    have hsum_weights : ∑ _k ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
      simp [mul_inv_cancel₀ hT_pos.ne']
    have havg : algAvgTheta CΘ α r w b θ₀ z₀ ζ T =
        ∑ k ∈ Finset.range T, (T : ℝ)⁻¹ • θ k ζ := by
      rw [algAvgTheta_def, Finset.smul_sum]
    rw [havg]
    have hmap := hcvx.map_sum_le (p := fun k ↦ θ k ζ) (fun _ _ ↦ inv_nonneg.mpr hT_pos.le)
      hsum_weights (fun _ _ ↦ mem_univ _)
    have hsub_id : ∑ k ∈ Finset.range T, (T : ℝ)⁻¹ * klObjective P Q w b (θ k ζ) -
        klObjective P Q w b θStar =
        (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
          (klObjective P Q w b (θ k ζ) - klObjective P Q w b θStar) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul]
    calc
      klObjective P Q w b (∑ k ∈ Finset.range T, (T : ℝ)⁻¹ • θ k ζ) - klObjective P Q w b θStar
        ≤ (∑ k ∈ Finset.range T, (T : ℝ)⁻¹ * klObjective P Q w b (θ k ζ)) -
            klObjective P Q w b θStar := sub_le_sub_right hmap _
      _ = (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
            (klObjective P Q w b (θ k ζ) - klObjective P Q w b θStar) := hsub_id
      _ ≤ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
            inner ℝ (exactGrad P Q w b (θ k ζ)) (θ k ζ - θStar) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ ↦
              klObjective_sub_le_inner_exactGrad hsupp hR hw hb (θ k ζ) θStar)
            (inv_nonneg.mpr hT_pos.le)
  let T1 : (ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun ζ ↦ - ∑ k ∈ Finset.range T,
      inner ℝ (algGradEst w b (θ k ζ) (z k ζ) (ζ k)) (θ k ζ - θStar)
  let T2 : ℕ → (ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun k ζ ↦ inner ℝ (algGradEst w b (θ k ζ) (z k ζ) (ζ k) -
      algGradEst w b (θ k ζ) (zStar Q w b (θ k ζ)) (ζ k)) (θ k ζ - θStar)
  let T3 : ℕ → (ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun k ζ ↦ inner ℝ (algGradEst w b (θ k ζ) (zStar Q w b (θ k ζ)) (ζ k) +
      exactGrad P Q w b (θ k ζ)) (θ k ζ - θStar)
  have hexpand_sum : ∀ ζ,
      ∑ k ∈ Finset.range T, inner ℝ (exactGrad P Q w b (θ k ζ)) (θ k ζ - θStar) =
        T1 ζ + ∑ k ∈ Finset.range T, T2 k ζ + ∑ k ∈ Finset.range T, T3 k ζ := by
    intro ζ
    dsimp only [T1, T2, T3]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sub_left, inner_add_left]
    ring
  have hT1_bound : ∀ᵐ ζ ∂(trajMeasure P Q),
      T1 ζ ≤ (diamTheta m CΘ) ^ 2 / (2 * α * r) +
        (T : ℝ) * (α * r * ((gradBoundG m R CΘ) ^ 2 / 2)) := by
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    have hstep_sq : ∀ k : ℕ,
        - inner ℝ (algGradEst w b (θ k ζ) (z k ζ) (ζ k)) (θ k ζ - θStar) ≤
          (‖θ k ζ - θStar‖ ^ 2 - ‖θ (k + 1) ζ - θStar‖ ^ 2) / (2 * α * r) +
            α * r * ((gradBoundG m R CΘ) ^ 2 / 2) := by
      intro k
      have hinvk := algIter_mem_invariantSet (r := r) hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ k
      have hnonexp : ‖θ (k + 1) ζ - θStar‖ ≤
          ‖(θ k ζ - θStar) + (α * r) • algGradEst w b (θ k ζ) (z k ζ) (ζ k)‖ := by
        have heq1 : θ (k + 1) ζ - θStar =
            boxProj (CΘ / (m : ℝ)) (θ k ζ + (α * r) • algGradEst w b (θ k ζ) (z k ζ) (ζ k)) -
              boxProj (CΘ / (m : ℝ)) θStar := by
          dsimp only [θ, z]
          rw [algIter_succ, algStepTheta_def, boxProj_eq_self_of_mem_paramBox hθStar]
        have heq2 : θ k ζ + (α * r) • algGradEst w b (θ k ζ) (z k ζ) (ζ k) - θStar =
            (θ k ζ - θStar) + (α * r) • algGradEst w b (θ k ζ) (z k ζ) (ζ k) := by abel
        rw [heq1, ← heq2]
        exact norm_boxProj_sub_le _ _ _
      have hsq1 : ‖θ (k + 1) ζ - θStar‖ ^ 2 ≤
          ‖(θ k ζ - θStar) + (α * r) • algGradEst w b (θ k ζ) (z k ζ) (ζ k)‖ ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
          exact hnonexp)
      rw [norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hα0.le hr.le)] at hsq1
      have hF_sq : ‖algGradEst w b (θ k ζ) (z k ζ) (ζ k)‖ ^ 2 ≤ (gradBoundG m R CΘ) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hG_nonneg]
          exact norm_algGradEst_le hm hR hC hw hb hinvk.1 hinvk.2 (hζ k))
      have h2αr : 0 < 2 * α * r := by positivity
      have hmul : (2 * α * r) *
          (- inner ℝ (algGradEst w b (θ k ζ) (z k ζ) (ζ k)) (θ k ζ - θStar)) ≤
          (‖θ k ζ - θStar‖ ^ 2 - ‖θ (k + 1) ζ - θStar‖ ^ 2) +
            (2 * α * r) * (α * r * ((gradBoundG m R CΘ) ^ 2 / 2)) := by
        nlinarith [sq_nonneg (α * r)]
      calc
        - inner ℝ (algGradEst w b (θ k ζ) (z k ζ) (ζ k)) (θ k ζ - θStar)
          = ((2 * α * r) *
              (- inner ℝ (algGradEst w b (θ k ζ) (z k ζ) (ζ k)) (θ k ζ - θStar))) /
              (2 * α * r) := by
            field_simp [h2αr.ne']
        _ ≤ ((‖θ k ζ - θStar‖ ^ 2 - ‖θ (k + 1) ζ - θStar‖ ^ 2) +
              (2 * α * r) * (α * r * ((gradBoundG m R CΘ) ^ 2 / 2))) / (2 * α * r) :=
            div_le_div_of_nonneg_right hmul h2αr.le
        _ = (‖θ k ζ - θStar‖ ^ 2 - ‖θ (k + 1) ζ - θStar‖ ^ 2) / (2 * α * r) +
              α * r * ((gradBoundG m R CΘ) ^ 2 / 2) := by
            field_simp [h2αr.ne']
    dsimp only [T1]
    rw [← Finset.sum_neg_distrib]
    calc
      ∑ k ∈ Finset.range T,
          (- inner ℝ (algGradEst w b (θ k ζ) (z k ζ) (ζ k)) (θ k ζ - θStar))
        ≤ ∑ k ∈ Finset.range T,
            ((‖θ k ζ - θStar‖ ^ 2 - ‖θ (k + 1) ζ - θStar‖ ^ 2) / (2 * α * r) +
              α * r * ((gradBoundG m R CΘ) ^ 2 / 2)) :=
          Finset.sum_le_sum fun k _ ↦ hstep_sq k
      _ = (∑ k ∈ Finset.range T,
            (‖θ k ζ - θStar‖ ^ 2 - ‖θ (k + 1) ζ - θStar‖ ^ 2)) / (2 * α * r) +
            (T : ℝ) * (α * r * ((gradBoundG m R CΘ) ^ 2 / 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
      _ = (‖θ 0 ζ - θStar‖ ^ 2 - ‖θ T ζ - θStar‖ ^ 2) / (2 * α * r) +
            (T : ℝ) * (α * r * ((gradBoundG m R CΘ) ^ 2 / 2)) := by
          rw [Finset.sum_range_sub' (fun k ↦ ‖θ k ζ - θStar‖ ^ 2) T]
      _ ≤ (diamTheta m CΘ) ^ 2 / (2 * α * r) +
            (T : ℝ) * (α * r * ((gradBoundG m R CΘ) ^ 2 / 2)) := by
          gcongr
          have h0 : ‖θ 0 ζ - θStar‖ ≤ diamTheta m CΘ := by
            simpa [θ, algIter_zero, dist_eq_norm] using
              dist_le_diamTheta_of_mem_paramBox hm hC hθ₀ hθStar
          have h0sq : ‖θ 0 ζ - θStar‖ ^ 2 ≤ (diamTheta m CΘ) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hD_nonneg]; exact h0)
          nlinarith [sq_nonneg (‖θ T ζ - θStar‖)]
  have hT2_pt : ∀ k, ∀ᵐ ζ ∂(trajMeasure P Q),
      T2 k ζ ≤ lipF m R CΘ * diamTheta m CΘ * |z k ζ - zStar Q w b (θ k ζ)| := by
    intro k
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    have hinvk := algIter_mem_invariantSet (r := r) hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ k
    have hlip := (lipschitzOnWith_algGradEst_z hm hR hC hw hb hinvk.1 (hζ k)).dist_le_mul
      (z k ζ) hinvk.2 (zStar Q w b (θ k ζ))
      (zStar_mem_zInterval hsupp hm hR hC hw hb hinvk.1)
    rw [Real.coe_toNNReal _ hLF_nonneg, dist_eq_norm, Real.dist_eq] at hlip
    have hθ_dist : ‖θ k ζ - θStar‖ ≤ diamTheta m CΘ := by
      simpa [dist_eq_norm] using dist_le_diamTheta_of_mem_paramBox hm hC hinvk.1 hθStar
    dsimp only [T2]
    calc
      inner ℝ (algGradEst w b (θ k ζ) (z k ζ) (ζ k) -
          algGradEst w b (θ k ζ) (zStar Q w b (θ k ζ)) (ζ k)) (θ k ζ - θStar)
        ≤ |inner ℝ (algGradEst w b (θ k ζ) (z k ζ) (ζ k) -
            algGradEst w b (θ k ζ) (zStar Q w b (θ k ζ)) (ζ k)) (θ k ζ - θStar)| :=
          le_abs_self _
      _ ≤ ‖algGradEst w b (θ k ζ) (z k ζ) (ζ k) -
            algGradEst w b (θ k ζ) (zStar Q w b (θ k ζ)) (ζ k)‖ * ‖θ k ζ - θStar‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (lipF m R CΘ * |z k ζ - zStar Q w b (θ k ζ)|) * diamTheta m CΘ :=
          mul_le_mul hlip hθ_dist (norm_nonneg _) (by positivity)
      _ = lipF m R CΘ * diamTheta m CΘ * |z k ζ - zStar Q w b (θ k ζ)| := by ring
  let B3 := (gradBoundG m R CΘ + (2 * R * Real.sqrt m +
    Real.exp (2 * R * CΘ) * (Real.exp (2 * R * CΘ) * (2 * R * Real.sqrt m)))) * diamTheta m CΘ
  have hT3_zero : ∀ k, ∫ ζ, T3 k ζ ∂(trajMeasure P Q) = 0 := by
    intro k
    let Φ : EuclideanSpace ℝ (Fin m) →
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun θ' u ↦ inner ℝ (algGradEst w b θ' (zStar Q w b θ') u + exactGrad P Q w b θ')
        (θ' - θStar)
    have hPhi_meas : Measurable (Function.uncurry Φ) := by
      have heq_Φ : Function.uncurry Φ =
          fun p : EuclideanSpace ℝ (Fin m) ×
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
            inner ℝ (algGradEst w b p.1 (zStar Q w b p.1) p.2 + exactGrad P Q w b p.1)
              (p.1 - θStar) := rfl
      rw [heq_Φ]
      have h1 := (measurable_algGradEst w b).comp
        (measurable_fst.prodMk
          (((continuous_zStar hsupp hR hw hb).measurable.comp measurable_fst).prodMk
            measurable_snd))
      have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin m) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
          exactGrad P Q w b p.1) :=
        (measurable_exactGrad hsupp hR hw hb).comp measurable_fst
      exact continuous_inner.measurable.comp
        ((h1.add h2).prodMk (measurable_fst.sub measurable_const))
    have hstep := integral_traj_past_mul_step hsupp hR CΘ α r w b θ₀ z₀ k
      (Ψ := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ _ ↦ rfl)
      (Φ := Φ) hPhi_meas
      (fun ζ u hζ hu ↦ by
        have hinvk := algIter_mem_invariantSet (r := r) hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ k
        let θ' := (algIter CΘ α r w b θ₀ z₀ ζ k).1
        have hF_le := norm_algGradEst_le hm hR hC hw hb hinvk.1
          (zStar_mem_zInterval hsupp hm hR hC hw hb hinvk.1) hu
        have hexact_le := norm_exactGrad_le hsupp hm hR hC hw hb hinvk.1
        have hθ_le : ‖θ' - θStar‖ ≤ diamTheta m CΘ := by
          simpa [dist_eq_norm] using dist_le_diamTheta_of_mem_paramBox hm hC hinvk.1 hθStar
        dsimp only [Φ]
        rw [one_mul]
        calc
          |inner ℝ (algGradEst w b θ' (zStar Q w b θ') u + exactGrad P Q w b θ') (θ' - θStar)|
            ≤ ‖algGradEst w b θ' (zStar Q w b θ') u + exactGrad P Q w b θ'‖ * ‖θ' - θStar‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖algGradEst w b θ' (zStar Q w b θ') u‖ + ‖exactGrad P Q w b θ'‖) *
                ‖θ' - θStar‖ :=
              mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
          _ ≤ B3 :=
              mul_le_mul (add_le_add hF_le hexact_le) hθ_le (norm_nonneg _) (by positivity))
    have heq_T3 : ∫ ζ, T3 k ζ ∂(trajMeasure P Q) =
        ∫ ζ, (1 : ℝ) * Φ (algIter CΘ α r w b θ₀ z₀ ζ k).1 (ζ k) ∂(trajMeasure P Q) := by
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      simp [T3, Φ, θ]
    rw [heq_T3, hstep]
    have hzero : ∀ θ', ∫ u, Φ θ' u ∂(P.prod Q) = 0 := by
      intro θ'
      dsimp only [Φ]
      have hint1 : Integrable (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          randomFeature w b u.1) (P.prod Q) :=
        (integrable_randomFeature_left hsupp hR hw hb).comp_fst Q
      have hint2_base : Integrable (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Real.exp (rfNet w b θ' u.2) • randomFeature w b u.2) (P.prod Q) :=
        (integrable_exp_smul_randomFeature hsupp hR hw hb θ').comp_snd P
      have hint_F : Integrable (fun u ↦ algGradEst w b θ' (zStar Q w b θ') u) (P.prod Q) := by
        have heq : (fun u ↦ algGradEst w b θ' (zStar Q w b θ') u) =
            fun u ↦ randomFeature w b u.1 -
              (zStar Q w b θ')⁻¹ • (Real.exp (rfNet w b θ' u.2) • randomFeature w b u.2) := by
          ext u; rw [algGradEst_def, mul_smul]
        rw [heq]
        exact hint1.sub (hint2_base.smul (zStar Q w b θ')⁻¹)
      have hrew_inner : (fun u ↦
          inner ℝ (algGradEst w b θ' (zStar Q w b θ') u + exactGrad P Q w b θ')
            (θ' - θStar)) =
          fun u ↦ inner ℝ (θ' - θStar)
            (algGradEst w b θ' (zStar Q w b θ') u + exactGrad P Q w b θ') := by
        ext u; rw [real_inner_comm]
      have hint_sum : Integrable (fun u ↦
          algGradEst w b θ' (zStar Q w b θ') u + exactGrad P Q w b θ') (P.prod Q) :=
        hint_F.add (integrable_const _)
      rw [hrew_inner, integral_inner hint_sum (θ' - θStar),
        integral_add hint_F (integrable_const _), integral_const, probReal_univ, one_smul]
      have hF_mean : ∫ u, algGradEst w b θ' (zStar Q w b θ') u ∂(P.prod Q) =
          -exactGrad P Q w b θ' := by
        have heq : (fun u ↦ algGradEst w b θ' (zStar Q w b θ') u) =
            fun u ↦ randomFeature w b u.1 -
              ((zStar Q w b θ')⁻¹ • fun u ↦
                Real.exp (rfNet w b θ' u.2) • randomFeature w b u.2) u := by
          ext u; rw [algGradEst_def, mul_smul]; rfl
        rw [heq, integral_sub hint1 (hint2_base.smul (zStar Q w b θ')⁻¹)]
        simp only [Pi.smul_apply]
        rw [integral_prod _ hint1, integral_smul, integral_prod _ hint2_base]
        simp only [integral_const, probReal_univ, one_smul, exactGrad_def]
        abel
      rw [hF_mean, neg_add_cancel, inner_zero_right]
    simp [hzero]
  have hT1_int : Integrable T1 (trajMeasure P Q) := by
    have hmeas : Measurable T1 := by
      refine (Finset.measurable_sum _ fun k _ ↦ ?_).neg
      have hθk := (measurable_algIter CΘ α r w b θ₀ z₀ k).fst
      have hzk := (measurable_algIter CΘ α r w b θ₀ z₀ k).snd
      have hζk : Measurable (fun ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ζ k) := measurable_pi_apply k
      have hFk := (measurable_algGradEst w b).comp (hθk.prodMk (hzk.prodMk hζk))
      exact continuous_inner.measurable.comp (hFk.prodMk (hθk.sub measurable_const))
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      ((T : ℝ) * (gradBoundG m R CΘ * diamTheta m CΘ)) ?_
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    dsimp only [T1]
    rw [Real.norm_eq_abs, abs_neg]
    calc
      |∑ k ∈ Finset.range T, inner ℝ (algGradEst w b (θ k ζ) (z k ζ) (ζ k)) (θ k ζ - θStar)|
        ≤ ∑ k ∈ Finset.range T,
            |inner ℝ (algGradEst w b (θ k ζ) (z k ζ) (ζ k)) (θ k ζ - θStar)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range T, gradBoundG m R CΘ * diamTheta m CΘ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hinvk := algIter_mem_invariantSet (r := r) hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ k
          have hθ_dist : ‖θ k ζ - θStar‖ ≤ diamTheta m CΘ := by
            simpa [dist_eq_norm] using dist_le_diamTheta_of_mem_paramBox hm hC hinvk.1 hθStar
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
            (norm_algGradEst_le hm hR hC hw hb hinvk.1 hinvk.2 (hζ k))
            hθ_dist (norm_nonneg _) hG_nonneg)
      _ = (T : ℝ) * (gradBoundG m R CΘ * diamTheta m CΘ) := by simp
  have hT2_int : ∀ k, Integrable (T2 k) (trajMeasure P Q) := by
    intro k
    have hmeas : Measurable (T2 k) := by
      have hθk := (measurable_algIter CΘ α r w b θ₀ z₀ k).fst
      have hzk := (measurable_algIter CΘ α r w b θ₀ z₀ k).snd
      have hζk : Measurable (fun ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ζ k) := measurable_pi_apply k
      have hF1 := (measurable_algGradEst w b).comp (hθk.prodMk (hzk.prodMk hζk))
      have hF2 := (measurable_algGradEst w b).comp
        (hθk.prodMk (((continuous_zStar hsupp hR hw hb).measurable.comp hθk).prodMk hζk))
      exact continuous_inner.measurable.comp ((hF1.sub hF2).prodMk (hθk.sub measurable_const))
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (lipF m R CΘ * diamTheta m CΘ * (2 * diamZ R CΘ)) ?_
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    have hinvk := algIter_mem_invariantSet (r := r) hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ k
    have hzStar_mem := zStar_mem_zInterval hsupp hm hR hC hw hb hinvk.1
    have hlip := (lipschitzOnWith_algGradEst_z hm hR hC hw hb hinvk.1 (hζ k)).dist_le_mul
      (z k ζ) hinvk.2 (zStar Q w b (θ k ζ)) hzStar_mem
    rw [Real.coe_toNNReal _ hLF_nonneg, dist_eq_norm, Real.dist_eq] at hlip
    have hθ_dist : ‖θ k ζ - θStar‖ ≤ diamTheta m CΘ := by
      simpa [dist_eq_norm] using dist_le_diamTheta_of_mem_paramBox hm hC hinvk.1 hθStar
    have hzd := zInterval_diam_le hinvk.2 hzStar_mem
    dsimp only [T2]
    rw [Real.norm_eq_abs]
    calc
      |inner ℝ (algGradEst w b (θ k ζ) (z k ζ) (ζ k) -
          algGradEst w b (θ k ζ) (zStar Q w b (θ k ζ)) (ζ k)) (θ k ζ - θStar)|
        ≤ ‖algGradEst w b (θ k ζ) (z k ζ) (ζ k) -
            algGradEst w b (θ k ζ) (zStar Q w b (θ k ζ)) (ζ k)‖ * ‖θ k ζ - θStar‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (lipF m R CΘ * |z k ζ - zStar Q w b (θ k ζ)|) * diamTheta m CΘ :=
          mul_le_mul hlip hθ_dist (norm_nonneg _) (by positivity)
      _ ≤ (lipF m R CΘ * (2 * diamZ R CΘ)) * diamTheta m CΘ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hLF_nonneg) hD_nonneg
      _ = lipF m R CΘ * diamTheta m CΘ * (2 * diamZ R CΘ) := by ring
  have hT3_int : ∀ k, Integrable (T3 k) (trajMeasure P Q) := by
    intro k
    have hmeas : Measurable (T3 k) := by
      have hθk := (measurable_algIter CΘ α r w b θ₀ z₀ k).fst
      have hζk : Measurable (fun ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ζ k) := measurable_pi_apply k
      have hF2 := (measurable_algGradEst w b).comp
        (hθk.prodMk (((continuous_zStar hsupp hR hw hb).measurable.comp hθk).prodMk hζk))
      exact continuous_inner.measurable.comp
        ((hF2.add ((measurable_exactGrad hsupp hR hw hb).comp hθk)).prodMk
          (hθk.sub measurable_const))
    refine Integrable.of_bound hmeas.aestronglyMeasurable B3 ?_
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    have hinvk := algIter_mem_invariantSet (r := r) hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ k
    have hF_le := norm_algGradEst_le hm hR hC hw hb hinvk.1
      (zStar_mem_zInterval hsupp hm hR hC hw hb hinvk.1) (hζ k)
    have hexact_le := norm_exactGrad_le hsupp hm hR hC hw hb hinvk.1
    have hθ_le : ‖θ k ζ - θStar‖ ≤ diamTheta m CΘ := by
      simpa [dist_eq_norm] using dist_le_diamTheta_of_mem_paramBox hm hC hinvk.1 hθStar
    dsimp only [T3]
    rw [Real.norm_eq_abs]
    calc
      |inner ℝ (algGradEst w b (θ k ζ) (zStar Q w b (θ k ζ)) (ζ k) +
          exactGrad P Q w b (θ k ζ)) (θ k ζ - θStar)|
        ≤ ‖algGradEst w b (θ k ζ) (zStar Q w b (θ k ζ)) (ζ k) +
            exactGrad P Q w b (θ k ζ)‖ * ‖θ k ζ - θStar‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖algGradEst w b (θ k ζ) (zStar Q w b (θ k ζ)) (ζ k)‖ +
            ‖exactGrad P Q w b (θ k ζ)‖) * ‖θ k ζ - θStar‖ :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ ≤ B3 := mul_le_mul (add_le_add hF_le hexact_le) hθ_le (norm_nonneg _) (by positivity)
  have havg_meas : Measurable (fun ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      algAvgTheta CΘ α r w b θ₀ z₀ ζ T) := by
    simp only [algAvgTheta_def]
    exact (Finset.measurable_sum _ fun k _ ↦
      (measurable_algIter CΘ α r w b θ₀ z₀ k).fst).const_smul (T : ℝ)⁻¹
  have hobj_int : Integrable
      (fun ζ ↦ klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) -
        klObjective P Q w b θStar) (trajMeasure P Q) := by
    have hcont : Continuous (fun v ↦ klObjective P Q w b v - klObjective P Q w b θStar) :=
      (continuous_klObjective hsupp hR hw hb).sub continuous_const
    refine Integrable.of_bound
      (hcont.measurable.comp havg_meas).aestronglyMeasurable
      (2 * (2 * R * CΘ + 2 * R * CΘ)) ?_
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    have havg_mem : algAvgTheta CΘ α r w b θ₀ z₀ ζ T ∈ paramBox m CΘ := by
      rw [algAvgTheta_def, Finset.smul_sum]
      have hsum_w : ∑ _k ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
        simp [mul_inv_cancel₀ hT_pos.ne']
      exact (convex_paramBox m CΘ).sum_mem (z := fun k ↦ (algIter CΘ α r w b θ₀ z₀ ζ k).1)
        (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) hsum_w
        (fun k _ ↦ (algIter_mem_invariantSet (r := r) hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ k).1)
    have hbnd_box : ∀ v ∈ paramBox m CΘ, |klObjective P Q w b v| ≤ 2 * R * CΘ + 2 * R * CΘ := by
      intro v hv
      rw [klObjective_def, ← zStar_def]
      have h1 : |∫ x, rfNet w b v x ∂P| ≤ 2 * R * CΘ := by
        calc
          |∫ x, rfNet w b v x ∂P| ≤ ∫ x, |rfNet w b v x| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ _x, 2 * R * CΘ ∂P :=
              integral_mono_ae (integrable_rfNet_left hsupp hR hw hb v).abs (integrable_const _) (by
                filter_upwards [ae_mem_closedBall_left hsupp] with x hx
                exact abs_rfNet_le hm hR hC hw hb hx hv)
          _ = 2 * R * CΘ := by simp
      have h2 : |Real.log (zStar Q w b v)| ≤ 2 * R * CΘ := by
        have hz_mem := zStar_mem_zInterval hsupp hm hR hC hw hb hv
        rw [zInterval_def, mem_Icc] at hz_mem
        rw [abs_le]
        constructor
        · have hlog := Real.log_le_log (Real.exp_pos _) hz_mem.1
          rw [Real.log_exp] at hlog
          linarith
        · have hlog := Real.log_le_log (zStar_pos hsupp hR hw hb v) hz_mem.2
          rwa [Real.log_exp] at hlog
      calc
        |-(∫ x, rfNet w b v x ∂P) + Real.log (zStar Q w b v)|
          ≤ |-(∫ x, rfNet w b v x ∂P)| + |Real.log (zStar Q w b v)| := abs_add_le _ _
        _ ≤ 2 * R * CΘ + 2 * R * CΘ := by rw [abs_neg]; exact add_le_add h1 h2
    rw [Real.norm_eq_abs]
    calc
      |klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) - klObjective P Q w b θStar|
        ≤ |klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T)| +
            |klObjective P Q w b θStar| := abs_sub _ _
      _ ≤ (2 * R * CΘ + 2 * R * CΘ) + (2 * R * CΘ + 2 * R * CΘ) :=
          add_le_add (hbnd_box _ havg_mem) (hbnd_box _ hθStar)
      _ = 2 * (2 * R * CΘ + 2 * R * CΘ) := by ring
  have hT2_sum_bound :
      ∫ ζ, ∑ k ∈ Finset.range T, T2 k ζ ∂(trajMeasure P Q) ≤
        lipF m R CΘ * diamTheta m CΘ *
          (diamZ R CΘ / α + (T : ℝ) * (r * lipZ m R CΘ * gradBoundG m R CΘ) +
            (T : ℝ) * (Real.sqrt α * varBoundNu R CΘ)) := by
    rw [integral_sum_range T2 T (fun k _ ↦ hT2_int k)]
    have hzk_int : ∀ k, Integrable (fun ζ ↦
        lipF m R CΘ * diamTheta m CΘ * |z k ζ - zStar Q w b (θ k ζ)|) (trajMeasure P Q) := by
      intro k
      have hmeas : Measurable (fun ζ ↦ |z k ζ - zStar Q w b (θ k ζ)|) := by
        have hsub : Measurable (fun ζ ↦ z k ζ - zStar Q w b (θ k ζ)) :=
          (measurable_algIter CΘ α r w b θ₀ z₀ k).snd.sub
            ((continuous_zStar hsupp hR hw hb).measurable.comp
              (measurable_algIter CΘ α r w b θ₀ z₀ k).fst)
        simpa [Real.norm_eq_abs] using hsub.norm
      refine (Integrable.of_bound hmeas.aestronglyMeasurable (2 * diamZ R CΘ) ?_).const_mul _
      filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
      have hinv := algIter_mem_invariantSet (r := r) hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ k
      have hd := zInterval_diam_le hinv.2 (zStar_mem_zInterval hsupp hm hR hC hw hb hinv.1)
      rw [Real.norm_eq_abs, abs_abs]
      linarith
    have hstep_k : ∀ k ∈ Finset.range T,
        ∫ ζ, T2 k ζ ∂(trajMeasure P Q) ≤
          lipF m R CΘ * diamTheta m CΘ *
            ((1 - α) ^ k * diamZ R CΘ + r * lipZ m R CΘ * gradBoundG m R CΘ +
              Real.sqrt α * varBoundNu R CΘ) := by
      intro k _
      calc
        ∫ ζ, T2 k ζ ∂(trajMeasure P Q)
          ≤ ∫ ζ, lipF m R CΘ * diamTheta m CΘ * |z k ζ - zStar Q w b (θ k ζ)|
              ∂(trajMeasure P Q) :=
            integral_mono_ae (hT2_int k) (hzk_int k) (hT2_pt k)
        _ = lipF m R CΘ * diamTheta m CΘ *
              ∫ ζ, |z k ζ - zStar Q w b (θ k ζ)| ∂(trajMeasure P Q) :=
            integral_const_mul _ _
        _ ≤ lipF m R CΘ * diamTheta m CΘ *
              ((1 - α) ^ k * diamZ R CΘ + r * lipZ m R CΘ * gradBoundG m R CΘ +
                Real.sqrt α * varBoundNu R CΘ) :=
            mul_le_mul_of_nonneg_left
              (expected_abs_z_sub_zStar_le hsupp hm hR hC hα0 hα1 hr hw hb hθ₀ hz₀ k)
              (by positivity)
    have hgeom_T : ∑ k ∈ Finset.range T, (1 - α) ^ k ≤ α⁻¹ := by
      rw [← Finset.sum_range_reflect (fun i ↦ (1 - α) ^ i) T]
      exact geom_sum_one_sub_le hα0 hα1.le T
    calc
      ∑ k ∈ Finset.range T, ∫ ζ, T2 k ζ ∂(trajMeasure P Q)
        ≤ ∑ k ∈ Finset.range T, lipF m R CΘ * diamTheta m CΘ *
            ((1 - α) ^ k * diamZ R CΘ + r * lipZ m R CΘ * gradBoundG m R CΘ +
              Real.sqrt α * varBoundNu R CΘ) := Finset.sum_le_sum hstep_k
      _ = lipF m R CΘ * diamTheta m CΘ *
            ((∑ k ∈ Finset.range T, (1 - α) ^ k) * diamZ R CΘ +
              (T : ℝ) * (r * lipZ m R CΘ * gradBoundG m R CΘ) +
              (T : ℝ) * (Real.sqrt α * varBoundNu R CΘ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul, Finset.sum_const, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ lipF m R CΘ * diamTheta m CΘ *
            (diamZ R CΘ / α + (T : ℝ) * (r * lipZ m R CΘ * gradBoundG m R CΘ) +
              (T : ℝ) * (Real.sqrt α * varBoundNu R CΘ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : (∑ k ∈ Finset.range T, (1 - α) ^ k) * diamZ R CΘ ≤ diamZ R CΘ / α := by
            rw [div_eq_mul_inv, mul_comm (diamZ R CΘ)]
            exact mul_le_mul_of_nonneg_right hgeom_T hdZ_nonneg
          linarith
  have hT1_int_bound : ∫ ζ, T1 ζ ∂(trajMeasure P Q) ≤
      (diamTheta m CΘ) ^ 2 / (2 * α * r) +
        (T : ℝ) * (α * r * ((gradBoundG m R CΘ) ^ 2 / 2)) := by
    calc
      ∫ ζ, T1 ζ ∂(trajMeasure P Q)
        ≤ ∫ _ζ, ((diamTheta m CΘ) ^ 2 / (2 * α * r) +
            (T : ℝ) * (α * r * ((gradBoundG m R CΘ) ^ 2 / 2))) ∂(trajMeasure P Q) :=
          integral_mono_ae hT1_int (integrable_const _) hT1_bound
      _ = (diamTheta m CΘ) ^ 2 / (2 * α * r) +
            (T : ℝ) * (α * r * ((gradBoundG m R CΘ) ^ 2 / 2)) := by simp
  have hT3_sum_zero : ∫ ζ, ∑ k ∈ Finset.range T, T3 k ζ ∂(trajMeasure P Q) = 0 := by
    rw [integral_sum_range T3 T (fun k _ ↦ hT3_int k)]
    simp [hT3_zero]
  have hsum_int : Integrable (fun ζ ↦
      T1 ζ + ∑ k ∈ Finset.range T, T2 k ζ + ∑ k ∈ Finset.range T, T3 k ζ) (trajMeasure P Q) :=
    (hT1_int.add (integrable_sum_range T2 T fun k _ ↦ hT2_int k)).add
      (integrable_sum_range T3 T fun k _ ↦ hT3_int k)
  have hobj_sub : ∫ ζ, (klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) -
      klObjective P Q w b θStar) ∂(trajMeasure P Q) =
      (∫ ζ, klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) ∂(trajMeasure P Q)) -
        klObjective P Q w b θStar := by
    have h1 := hobj_int.add (integrable_const (klObjective P Q w b θStar))
    have heq1 : ((fun ζ ↦ klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) -
        klObjective P Q w b θStar) + fun _ ↦ klObjective P Q w b θStar) =
        fun ζ ↦ klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) := by
      ext ζ; dsimp only [Pi.add_apply]; ring
    rw [heq1] at h1
    rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul]
  have htotal : ∫ ζ, (klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) -
      klObjective P Q w b θStar) ∂(trajMeasure P Q) ≤
      (T : ℝ)⁻¹ * (((diamTheta m CΘ) ^ 2 / (2 * α * r) +
        (T : ℝ) * (α * r * ((gradBoundG m R CΘ) ^ 2 / 2))) +
        lipF m R CΘ * diamTheta m CΘ *
          (diamZ R CΘ / α + (T : ℝ) * (r * lipZ m R CΘ * gradBoundG m R CΘ) +
            (T : ℝ) * (Real.sqrt α * varBoundNu R CΘ))) := by
    calc
      ∫ ζ, (klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) -
          klObjective P Q w b θStar) ∂(trajMeasure P Q)
        ≤ ∫ ζ, ((T : ℝ)⁻¹ * (T1 ζ + ∑ k ∈ Finset.range T, T2 k ζ +
            ∑ k ∈ Finset.range T, T3 k ζ)) ∂(trajMeasure P Q) :=
          integral_mono_ae hobj_int (hsum_int.const_mul _)
            (ae_of_all _ fun ζ ↦ by have h := hjensen_pt ζ; rw [hexpand_sum ζ] at h; exact h)
      _ = (T : ℝ)⁻¹ * ∫ ζ, (T1 ζ + ∑ k ∈ Finset.range T, T2 k ζ +
            ∑ k ∈ Finset.range T, T3 k ζ) ∂(trajMeasure P Q) :=
          integral_const_mul _ _
      _ = (T : ℝ)⁻¹ * ((∫ ζ, T1 ζ ∂(trajMeasure P Q)) +
            (∫ ζ, ∑ k ∈ Finset.range T, T2 k ζ ∂(trajMeasure P Q)) +
            (∫ ζ, ∑ k ∈ Finset.range T, T3 k ζ ∂(trajMeasure P Q))) := by
          have hint12 : Integrable
              (fun ζ ↦ T1 ζ + ∑ k ∈ Finset.range T, T2 k ζ) (trajMeasure P Q) :=
            hT1_int.add (integrable_sum_range T2 T fun k _ ↦ hT2_int k)
          rw [integral_add hint12 (integrable_sum_range T3 T fun k _ ↦ hT3_int k),
            integral_add hT1_int (integrable_sum_range T2 T fun k _ ↦ hT2_int k)]
      _ ≤ (T : ℝ)⁻¹ * (((diamTheta m CΘ) ^ 2 / (2 * α * r) +
            (T : ℝ) * (α * r * ((gradBoundG m R CΘ) ^ 2 / 2))) +
            lipF m R CΘ * diamTheta m CΘ *
              (diamZ R CΘ / α + (T : ℝ) * (r * lipZ m R CΘ * gradBoundG m R CΘ) +
                (T : ℝ) * (Real.sqrt α * varBoundNu R CΘ))) := by
          rw [hT3_sum_zero]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT_pos.le)
          linarith
  rw [← hobj_sub]
  refine htotal.trans (le_of_eq ?_)
  field_simp [hT_pos.ne', hα0.ne', hr.ne']
  ring

/-- Expected excess risk bound over the parameter box $\Theta$ (Lemma 12, `lem:cvx`):
for all $T \ge 1$, $\alpha \in (0, 1)$, and $r > 0$,
$\mathbb{E}[f(\overline{\theta}_T)] - \inf_{\theta \in \Theta} f(\theta) \le
\frac{L_F D_\Theta D_{\mathcal{Z}}}{\alpha T} + \frac{D_\Theta^2}{2 \alpha r T} +
r L_F L_z D_\Theta G + \frac{\alpha r G^2}{2} + \sqrt{\alpha}\nu L_F D_\Theta$. -/
theorem expected_klObjective_algAvgTheta_sub_sInf_le {n m T : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R CΘ α r : ℝ}
    (hsupp : HasBallSupport P Q Ω R)
    (hm : 1 ≤ m) (hT : 1 ≤ T) (hR : 0 ≤ R) (hC : 0 ≤ CΘ)
    (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ}
    (hθ₀ : θ₀ ∈ paramBox m CΘ) (hz₀ : z₀ ∈ zInterval R CΘ) :
    ∫ ζ, klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) ∂(trajMeasure P Q) -
      sInf (klObjective P Q w b '' paramBox m CΘ) ≤
      (lipF m R CΘ * diamTheta m CΘ * diamZ R CΘ) / (α * (T : ℝ)) +
        (diamTheta m CΘ) ^ 2 / (2 * α * r * (T : ℝ)) +
        r * lipF m R CΘ * lipZ m R CΘ * diamTheta m CΘ * gradBoundG m R CΘ +
        α * r * ((gradBoundG m R CΘ) ^ 2 / 2) +
        Real.sqrt α * varBoundNu R CΘ * lipF m R CΘ * diamTheta m CΘ := by
  obtain ⟨θStar, hθStar, hmin⟩ := exists_minimizer_klObjective hsupp hR hC hw hb
  have hleast : IsLeast (klObjective P Q w b '' paramBox m CΘ) (klObjective P Q w b θStar) :=
    ⟨⟨θStar, hθStar, rfl⟩, by rintro _ ⟨θ, hθ, rfl⟩; exact hmin θ hθ⟩
  rw [hleast.csInf_eq]
  exact expected_klObjective_algAvgTheta_sub_le hsupp hm hT hR hC hα0 hα1 hr hw hb hθ₀ hz₀ hθStar


end

end Papers.arxiv_2510_05386
