module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03560.ImportanceSampling

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Mean Translation, Laplace Quantile Estimation, and Mixture Importance Sampling

Mean-translation importance sampling (Lemma 3.4), Laplace quantile estimation and its source-typo
counterexample (Example 3.5), and mixture-model importance sampling on the probability simplex and
positive orthant (Lemma 3.6) (`arXiv:2504.03560`, Sections 3.2–3.3) under standard Lean axioms.
-/

public section
open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2504_03560
attribute [local simp] activeMatrix_apply toEuclideanLin_activeMatrix_apply activeRhs_apply
  inactiveMatrix_apply inactiveRhs_apply mem_polyhedron_iff mem_activeFinset_iff
  mem_inactiveFinset_iff mem_activeNullspace_iff activeProjector_comp_self
  activeProjector_apply_idem activeProjector_comp_adjoint_activeMatrix
  toEuclideanLin_activeProjectorMatrix expectedObj_apply stochGrad_apply hessianLin_apply
  toEuclideanLin_hessianMatrix rmSAIter_zero rmSAIter_succ prSAIter_zero prSAIter_succ
  ndaAvg_apply ndaProxObj_apply ndaStep_univ ndaIter_zero ndaIter_succ projHessian_apply
  toEuclideanLin_projHessianPseudoInvMatrix rnISStochGrad_apply paramISStochGrad_apply
  expTiltCgf_apply expTiltRatio_apply expTiltMeasure_apply_eq nqeObj_apply
local notation:1024 "EucV" n:1024 => EuclideanSpace ℝ (Fin n)
variable {r I : ℕ}

private lemma hasGradientAt_inner_left {n : ℕ} (v x : EucV n) :
    HasGradientAt (fun u ↦ ⟪v, u⟫) v x :=
  hasGradientAt_iff_isLittleO.mpr (by simp [← inner_sub_right])

private lemma hasGradientAt_comp {n : ℕ} {f : ℝ → ℝ} {f' : ℝ} {g : EucV n → ℝ} {g' x : EucV n}
    (hg : HasGradientAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasGradientAt (fun u ↦ f (g u)) (f' • g') x :=
  HasDerivAt.comp_hasGradientAt (g := g) (x := x) hf hg

/-! ### 1. Mean Translation and Laplace Quantile Estimation -/
section MeanTrans
variable (p_dens : EucV r → ℝ) (x μ : EucV r)
/-- Mean-translation likelihood ratio `ℓ_MT(x, μ) = p(x) / p(x - μ)`. -/
noncomputable def meanTransRatio : ℝ := p_dens x / p_dens (x - μ)
theorem meanTransRatio_def :
    meanTransRatio p_dens = fun x μ ↦ p_dens x / p_dens (x - μ) := by rfl
@[local simp] theorem meanTransRatio_apply :
    meanTransRatio p_dens x μ = p_dens x / p_dens (x - μ) := by rfl
end MeanTrans
attribute [local simp] meanTransRatio_apply

theorem hasGradientAt_meanTransRatio {p_dens : EucV r → ℝ} (hp_pos : ∀ x, 0 < p_dens x)
    (hdiff : Differentiable ℝ p_dens) (x μ : EucV r) :
    HasGradientAt (fun μ' ↦ meanTransRatio p_dens x μ')
      ((meanTransRatio p_dens x μ / p_dens (x - μ)) • gradient p_dens (x - μ)) μ := by
  have hg : HasGradientAt (fun μ' ↦ p_dens (x - μ')) (-gradient p_dens (x - μ)) μ := by
    rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    have h0 := Asymptotics.isLittleO_iff.mp <|
      (hasGradientAt_iff_isLittleO.mp (hdiff (x - μ)).hasGradientAt).comp_tendsto
        ((continuous_const.sub continuous_id).continuousAt (x := μ))
    intro c hc
    refine (h0 hc).mono fun μ' hμ' ↦ ?_
    simp only [Function.comp_def, Pi.sub_apply, id_eq] at hμ'
    rwa [show x - μ' - (x - μ) = -(μ' - μ) by abel, inner_neg_right, ← inner_neg_left,
      norm_neg] at hμ'
  have hinv := hasGradientAt_comp hg (hasDerivAt_inv (hp_pos (x - μ)).ne')
  have hmul : HasGradientAt (fun μ' ↦ p_dens x * (p_dens (x - μ'))⁻¹)
      (p_dens x • (-((p_dens (x - μ)) ^ 2)⁻¹ • -gradient p_dens (x - μ))) μ :=
    hasGradientAt_iff_hasFDerivAt.mpr
      (by rw [map_smul]; exact hinv.hasFDerivAt.const_mul (p_dens x))
  have hfun : (fun μ' ↦ meanTransRatio p_dens x μ') =
      fun μ' ↦ p_dens x * (p_dens (x - μ'))⁻¹ := by ext μ'; exact div_eq_mul_inv _ _
  rw [hfun, show (meanTransRatio p_dens x μ / p_dens (x - μ)) • gradient p_dens (x - μ) =
      p_dens x • (-((p_dens (x - μ)) ^ 2)⁻¹ • -gradient p_dens (x - μ)) by
    rw [smul_neg, neg_smul, neg_neg, smul_smul, meanTransRatio_apply]
    congr 1; field_simp [(hp_pos (x - μ)).ne']]
  exact hmul

theorem gradient_meanTransRatio {p_dens : EucV r → ℝ} (hp_pos : ∀ x, 0 < p_dens x)
    (hdiff : Differentiable ℝ p_dens) (x μ : EucV r) :
    gradient (fun μ' ↦ meanTransRatio p_dens x μ') μ =
      (meanTransRatio p_dens x μ / p_dens (x - μ)) • gradient p_dens (x - μ) :=
  (hasGradientAt_meanTransRatio hp_pos hdiff x μ).gradient

/-- Mean translation of any positive log-concave differentiable density satisfies
`AssumptionISClass` on `Set.univ`. -/
theorem meanTrans_assumptionISClass {p_dens : EucV r → ℝ} (hp_pos : ∀ x, 0 < p_dens x)
    (hlog : ConvexOn ℝ Set.univ (fun x ↦ -Real.log (p_dens x)))
    (hdiff : Differentiable ℝ p_dens) :
    AssumptionISClass Set.univ (meanTransRatio p_dens) := by
  refine ⟨convex_univ, fun x μ _ ↦ div_pos (hp_pos x) (hp_pos (x - μ)), fun x ↦ ?_,
    fun x μ _ ↦ (hasGradientAt_meanTransRatio hp_pos hdiff x μ).differentiableAt⟩
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have haff : x - (a • u + b • v) = a • (x - u) + b • (x - v) := by
    calc x - (a • u + b • v) = (a + b) • x - (a • u + b • v) := by rw [hab, one_smul]
      _ = a • (x - u) + b • (x - v) := by module
  have hl := hlog.2 (mem_univ (x - u)) (mem_univ (x - v)) ha hb hab
  simp only [meanTransRatio_apply, smul_eq_mul] at hl ⊢
  rw [Real.log_div (hp_pos x).ne' (hp_pos _).ne', Real.log_div (hp_pos x).ne' (hp_pos _).ne',
    Real.log_div (hp_pos x).ne' (hp_pos _).ne', haff]
  have h1 : a * Real.log (p_dens x) + b * Real.log (p_dens x) = Real.log (p_dens x) := by
    linear_combination Real.log (p_dens x) * hab
  linarith

/-- Standard Laplace density `p(x) = (1 / 2) exp(-|x|)`. -/
noncomputable def laplaceDensity (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.exp (-|x|)
theorem laplaceDensity_def : laplaceDensity = fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-|x|) := by rfl
@[local simp] theorem laplaceDensity_apply (x : ℝ) :
    laplaceDensity x = (1 / 2 : ℝ) * Real.exp (-|x|) := by rfl

/-- Typo Laplace objective `θ ↦ ∫ (α x + max(x - θ, 0)) p(x) dx` with `α x` in place of `α θ`. -/
noncomputable def laplaceTypoObj (α θ : ℝ) : ℝ :=
    ∫ x : ℝ, (α * x + max (x - θ) 0) * laplaceDensity x
theorem laplaceTypoObj_def (α : ℝ) :
    laplaceTypoObj α = fun θ ↦ ∫ x : ℝ, (α * x + max (x - θ) 0) * laplaceDensity x := by rfl
@[local simp] theorem laplaceTypoObj_apply (α θ : ℝ) :
    laplaceTypoObj α θ = ∫ x : ℝ, (α * x + max (x - θ) 0) * laplaceDensity x := by rfl

/-- Repaired Laplace quantile objective `f(θ) = ∫ (α θ + max(x - θ, 0)) p(x) dx`. -/
noncomputable def eqeObj (α θ : ℝ) : ℝ := ∫ x : ℝ, (α * θ + max (x - θ) 0) * laplaceDensity x
theorem eqeObj_def (α : ℝ) :
    eqeObj α = fun θ ↦ ∫ x : ℝ, (α * θ + max (x - θ) 0) * laplaceDensity x := by rfl
@[local simp] theorem eqeObj_apply (α θ : ℝ) :
    eqeObj α θ = ∫ x : ℝ, (α * θ + max (x - θ) 0) * laplaceDensity x := by rfl

private lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (∫ x in Set.Ioi a, Real.exp (-c * x) = Real.exp (-c * a) / c) ∧
      IntegrableOn (fun x ↦ Real.exp (-c * x)) (Set.Ioi a) := by
  have hlim : Tendsto (fun x : ℝ ↦ -Real.exp (-c * x) / c) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))).neg.div_const c
  have hderiv (x : ℝ) : HasDerivAt (fun t ↦ -Real.exp (-c * t) / c) (Real.exp (-c * x)) x :=
    (((((hasDerivAt_id' x).const_mul (-c)).exp).fun_neg).div_const c).congr_deriv
      (by field_simp [hc.ne'])
  have hint := integrableOn_Ioi_deriv_of_nonneg (hderiv a).continuousAt.continuousWithinAt
    (fun x _ ↦ hderiv x) (fun _ _ ↦ Real.exp_nonneg _) hlim
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x) hint hlim
  exact ⟨by rw [hval]; ring, hint⟩

private lemma integral_Ioi_sub_mul_exp_neg (a : ℝ) :
    ∫ x in Set.Ioi a, (x - a) * Real.exp (-x) = Real.exp (-a) ∧
      IntegrableOn (fun x ↦ (x - a) * Real.exp (-x)) (Set.Ioi a) := by
  let F (x : ℝ) : ℝ := -(x - a + 1) * Real.exp (-x)
  have hderiv (x : ℝ) : HasDerivAt F ((x - a) * Real.exp (-x)) x :=
    (((((hasDerivAt_id' x).sub_const a).add_const 1).fun_neg).fun_mul
      ((hasDerivAt_id' x).fun_neg.exp)).congr_deriv (by ring)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hsum := ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (a - 1)).sub
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    simp only [mul_zero, sub_zero, pow_one] at hsum; exact hsum.congr fun x ↦ by dsimp [F]; ring
  have hint := integrableOn_Ioi_deriv_of_nonneg (hderiv a).continuousAt.continuousWithinAt
    (fun x _ ↦ hderiv x)
    (fun x hx ↦ mul_nonneg (sub_nonneg.mpr (Set.mem_Ioi.mp hx).le) (Real.exp_nonneg _)) hlim
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x) hint hlim
  exact ⟨by dsimp only [F] at hval; linarith, hint⟩

private lemma integrable_laplace_base :
    Integrable laplaceDensity ∧ Integrable (fun x : ℝ ↦ x * laplaceDensity x) ∧
      ∫ x : ℝ, laplaceDensity x = 1 ∧ ∫ x : ℝ, x * laplaceDensity x = 0 := by
  have hneg_ioi {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi 0)) :
      IntegrableOn (fun x ↦ g (-x)) (Set.Iic 0) := by
    have hio := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hg
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext x; simp] at hio
    exact hio.congr_set_ae Iio_ae_eq_Iic.symm
  obtain ⟨hI1_val, hI1⟩ := integral_Ioi_exp_neg_mul zero_lt_one 0
  have hIic : IntegrableOn (fun x : ℝ ↦ Real.exp x) (Set.Iic 0) :=
    IntegrableOn.congr_fun (hneg_ioi hI1) (fun x _ ↦ by congr 1; ring) measurableSet_Iic
  have hp_int : Integrable laplaceDensity := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨IntegrableOn.congr_fun (hIic.const_mul (1 / 2 : ℝ))
      (fun x hx ↦ by simp [laplaceDensity_apply, abs_of_nonpos hx]) measurableSet_Iic,
      IntegrableOn.congr_fun (hI1.const_mul (1 / 2 : ℝ))
        (fun x hx ↦ by simp [laplaceDensity_apply, abs_of_pos (Set.mem_Ioi.mp hx)])
        measurableSet_Ioi⟩
  have hxp_pos : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x)) (Set.Ioi 0) := by
    simpa using (integral_Ioi_sub_mul_exp_neg 0).2
  have hxp_neg : IntegrableOn (fun x : ℝ ↦ x * Real.exp x) (Set.Iic 0) :=
    IntegrableOn.congr_fun (hneg_ioi hxp_pos).neg (fun x _ ↦ by simp) measurableSet_Iic
  have hxp_int : Integrable (fun x : ℝ ↦ x * laplaceDensity x) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨IntegrableOn.congr_fun (hxp_neg.const_mul (1 / 2 : ℝ))
      (fun x hx ↦ by simp [laplaceDensity_apply, abs_of_nonpos hx]; ring) measurableSet_Iic,
      IntegrableOn.congr_fun (hxp_pos.const_mul (1 / 2 : ℝ))
        (fun x hx ↦ by simp [laplaceDensity_apply, abs_of_pos (Set.mem_Ioi.mp hx)]; ring)
        measurableSet_Ioi⟩
  have hp_one : ∫ x : ℝ, laplaceDensity x = 1 := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hp_int.integrableOn
        hp_int.integrableOn]
    have hpos_eq : ∫ x in Set.Ioi (0 : ℝ), laplaceDensity x = 1 / 2 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ show laplaceDensity x =
        (1 / 2 : ℝ) * Real.exp (-1 * x) by
          simp [laplaceDensity_apply, abs_of_pos (Set.mem_Ioi.mp hx)]),
        integral_const_mul, hI1_val]; norm_num
    have hneg_eq : ∫ x in Set.Iic (0 : ℝ), laplaceDensity x = 1 / 2 := by
      rw [← setIntegral_congr_set Iio_ae_eq_Iic, ← integral_indicator measurableSet_Iio,
        ← integral_neg_eq_self, show (fun x : ℝ ↦ Set.indicator (Set.Iio 0) laplaceDensity (-x)) =
          Set.indicator (Set.Ioi 0) laplaceDensity by
            ext x; simp [Set.indicator_apply, laplaceDensity_apply],
        integral_indicator measurableSet_Ioi]
      exact hpos_eq
    linarith
  have hodd := integral_neg_eq_self (fun x : ℝ ↦ x * laplaceDensity x) (μ := volume)
  rw [show (fun x : ℝ ↦ -x * laplaceDensity (-x)) = fun x ↦ -(x * laplaceDensity x) by
    ext x; simp [laplaceDensity_apply], integral_neg] at hodd
  exact ⟨hp_int, hxp_int, hp_one, by linarith⟩

private lemma integral_max_laplace_eq (θ : ℝ) :
    Integrable (fun x : ℝ ↦ max (x - θ) 0 * laplaceDensity x) ∧
      ∫ x : ℝ, max (x - θ) 0 * laplaceDensity x =
        if 0 ≤ θ then (1 / 2 : ℝ) * Real.exp (-θ) else (1 / 2 : ℝ) * Real.exp θ - θ := by
  obtain ⟨hp_int, hxp_int, _, _⟩ := integrable_laplace_base
  have hmax_int : Integrable (fun x : ℝ ↦ max (x - θ) 0 * laplaceDensity x) := by
    refine ((hxp_int.norm).add ((hp_int.const_mul |θ|).norm)).mono' (by fun_prop)
      (Eventually.of_forall fun x ↦ ?_)
    have hp_nn : 0 ≤ laplaceDensity x := by rw [laplaceDensity_apply]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) hp_nn)]
    calc max (x - θ) 0 * laplaceDensity x
      _ ≤ (|x| + |θ|) * laplaceDensity x :=
        mul_le_mul_of_nonneg_right (max_le ((le_abs_self _).trans (abs_sub x θ)) (by positivity))
          hp_nn
      _ = ‖x * laplaceDensity x‖ + ‖|θ| * laplaceDensity x‖ := by
        simp [Real.norm_eq_abs, add_mul]
  refine ⟨hmax_int, ?_⟩
  have hind : (fun x : ℝ ↦ max (x - θ) 0 * laplaceDensity x) =
      Set.indicator (Set.Ioi θ) (fun x ↦ (x - θ) * laplaceDensity x) := by
    ext x; simp only [Set.indicator_apply, Set.mem_Ioi]
    split_ifs with hx
    · rw [max_eq_left (sub_pos.mpr hx).le]
    · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hx)), zero_mul]
  rw [hind, integral_indicator measurableSet_Ioi]
  split_ifs with hθ
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ show (x - θ) * laplaceDensity x =
      (1 / 2 : ℝ) * ((x - θ) * Real.exp (-x)) by
        simp [laplaceDensity_apply, abs_of_pos (hθ.trans_lt (Set.mem_Ioi.mp hx))]; ring),
      integral_const_mul, (integral_Ioi_sub_mul_exp_neg θ).1]
  · push Not at hθ
    have h_int_on : IntegrableOn (fun x ↦ (x - θ) * laplaceDensity x) (Set.Ioi θ) := by
      rwa [← integrable_indicator_iff measurableSet_Ioi, ← hind]
    rw [(Set.Ioc_union_Ioi_eq_Ioi hθ.le).symm, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (h_int_on.mono_set Set.Ioc_subset_Ioi_self)
      (h_int_on.mono_set (Set.Ioi_subset_Ioi hθ.le))]
    have h1 : ∫ x in Set.Ioc θ 0, (x - θ) * laplaceDensity x =
        (1 / 2 : ℝ) * (-θ - 1 + Real.exp θ) := by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ show (x - θ) * laplaceDensity x =
        (1 / 2 : ℝ) * ((x - θ) * Real.exp x) by
          simp [laplaceDensity_apply, abs_of_nonpos hx.2]; ring),
        ← intervalIntegral.integral_of_le hθ.le]
      have hd : ∀ x ∈ Set.uIcc θ 0,
          HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ((t - θ - 1) * Real.exp t))
            ((1 / 2 : ℝ) * ((x - θ) * Real.exp x)) x := fun x _ ↦
        (((((hasDerivAt_id' x).sub_const θ).sub_const 1).fun_mul
          (Real.hasDerivAt_exp x)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _), Real.exp_zero]; ring
    have h2 : ∫ x in Set.Ioi (0 : ℝ), (x - θ) * laplaceDensity x = (1 / 2 : ℝ) * (1 - θ) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ show (x - θ) * laplaceDensity x =
        (1 / 2 : ℝ) * ((x - 0) * Real.exp (-x) - θ * Real.exp (-1 * x)) by
          simp [laplaceDensity_apply, abs_of_pos (Set.mem_Ioi.mp hx)]; ring),
        integral_const_mul, integral_sub (integral_Ioi_sub_mul_exp_neg 0).2
          ((integral_Ioi_exp_neg_mul zero_lt_one 0).2.const_mul θ),
        (integral_Ioi_sub_mul_exp_neg 0).1, integral_const_mul,
        (integral_Ioi_exp_neg_mul zero_lt_one 0).1]; norm_num
    linarith

/-- Counterexample: the typo objective `laplaceTypoObj α` is strictly decreasing on `ℝ` and hence
admits no minimizer on `ℝ`. -/
theorem laplace_typo_obj_no_minimizer_counterexample (α : ℝ) :
    StrictAnti (laplaceTypoObj α) ∧ ¬ ∃ θStar : ℝ, IsMinOn (laplaceTypoObj α) Set.univ θStar := by
  obtain ⟨_, hxp_int, _, hxp_zero⟩ := integrable_laplace_base
  have heq (θ : ℝ) : laplaceTypoObj α θ =
      if 0 ≤ θ then (1 / 2 : ℝ) * Real.exp (-θ) else (1 / 2 : ℝ) * Real.exp θ - θ := by
    obtain ⟨hm_int, hm_val⟩ := integral_max_laplace_eq θ
    rw [laplaceTypoObj_apply, show (fun x : ℝ ↦ (α * x + max (x - θ) 0) * laplaceDensity x) =
      fun x ↦ α * (x * laplaceDensity x) + max (x - θ) 0 * laplaceDensity x by ext x; ring,
      integral_add (hxp_int.const_mul α) hm_int, integral_const_mul, hxp_zero, mul_zero, zero_add,
      hm_val]
  have hanti : StrictAnti (laplaceTypoObj α) := fun a b hab ↦ by
    rw [heq a, heq b]
    rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
    · simp only [ha, hb, ↓reduceIte]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hab)) (by norm_num)
    · exfalso; linarith
    · simp only [ha.not_ge, hb, ↓reduceIte]
      nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb), Real.add_one_le_exp a,
        Real.exp_pos a]
    · simp only [ha.not_ge, hb.not_ge, ↓reduceIte]
      have hle := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a - b)) (Real.exp_nonneg b)
      rw [← Real.exp_add, sub_add_cancel, add_mul, one_mul] at hle
      nlinarith [mul_lt_of_lt_one_right (by linarith : 0 < b - a) (Real.exp_lt_one_iff.mpr hb)]
  exact ⟨hanti, fun ⟨θStar, hmin⟩ ↦ (hanti (lt_add_one θStar)).not_ge (hmin (mem_univ _))⟩

/-- Closed-form evaluation of the Laplace quantile objective `eqeObj α`. -/
theorem eqeObj_eq_closed_form (α θ : ℝ) : eqeObj α θ = α * θ +
    if 0 ≤ θ then (1 / 2 : ℝ) * Real.exp (-θ) else (1 / 2 : ℝ) * Real.exp θ - θ := by
  obtain ⟨hp_int, _, hp_one, _⟩ := integrable_laplace_base
  obtain ⟨hm_int, hm_val⟩ := integral_max_laplace_eq θ
  rw [eqeObj_apply, show (fun x : ℝ ↦ (α * θ + max (x - θ) 0) * laplaceDensity x) =
    fun x ↦ (α * θ) * laplaceDensity x + max (x - θ) 0 * laplaceDensity x by ext x; ring,
    integral_add (hp_int.const_mul _) hm_int, integral_const_mul, hp_one, mul_one, hm_val]

/-- Unique minimizer, tail optimality, Hessian, and nominal asymptotic variance bound
for `eqeObj`. -/
theorem eqe_unique_minimizer_hessian_and_nominal_var {α : ℝ} (hα_pos : 0 < α)
    (hα_lt : α < 1 / 2) :
    let θStar := Real.log (1 / (2 * α))
    0 < θStar ∧ ∫ x in Set.Ici θStar, laplaceDensity x = α ∧
      (∀ θ ≠ θStar, eqeObj α θStar < eqeObj α θ) ∧
      deriv (deriv (eqeObj α)) θStar = laplaceDensity θStar ∧
      Real.exp θStar ≤ (α * (1 - α)) / (laplaceDensity θStar) ^ 2 := by
  dsimp only; set θStar := Real.log (1 / (2 * α))
  have hθ_pos : 0 < θStar := Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
  have hexp_neg : Real.exp (-θStar) = 2 * α := by
    rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  have htail : ∫ x in Set.Ici θStar, laplaceDensity x = α := by
    rw [← setIntegral_congr_set Ioi_ae_eq_Ici, setIntegral_congr_fun measurableSet_Ioi
      (fun x hx ↦ show laplaceDensity x = (1 / 2 : ℝ) * Real.exp (-1 * x) by
        simp [laplaceDensity_apply, abs_of_pos (hθ_pos.trans (Set.mem_Ioi.mp hx))]),
      integral_const_mul, (integral_Ioi_exp_neg_mul zero_lt_one θStar).1]; simp [hexp_neg]
  have hcf_nn {θ : ℝ} (hθ : 0 ≤ θ) : eqeObj α θ = α * θ + (1 / 2 : ℝ) * Real.exp (-θ) := by
    rw [eqeObj_eq_closed_form]; simp [hθ]
  have hopt_val : eqeObj α θStar = α * (θStar + 1) := by rw [hcf_nn hθ_pos.le, hexp_neg]; ring
  have huniq : ∀ θ ≠ θStar, eqeObj α θStar < eqeObj α θ := by
    have hgt_nn : ∀ θ, 0 ≤ θ → θ ≠ θStar → eqeObj α θStar < eqeObj α θ := fun θ hθ hne ↦ by
      rw [hopt_val, hcf_nn hθ, show Real.exp (-θ) = 2 * α * Real.exp (θStar - θ) by
        rw [← hexp_neg, ← Real.exp_add]; congr 1; ring]
      nlinarith [Real.add_one_lt_exp (sub_ne_zero.mpr (Ne.symm hne))]
    intro θ hne; rcases le_or_gt 0 θ with hθ | hθ
    · exact hgt_nn θ hθ hne
    · refine (hgt_nn 0 le_rfl hθ_pos.ne).trans ?_
      rw [hcf_nn le_rfl, eqeObj_eq_closed_form]; simp [hθ.not_ge]
      nlinarith [Real.add_one_le_exp θ]
  have hhess : deriv (deriv (eqeObj α)) θStar = laplaceDensity θStar := by
    have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝 θStar := isOpen_Ioi.mem_nhds hθ_pos
    have hd1_all (t : ℝ) : HasDerivAt (fun u ↦ α * u + (1 / 2 : ℝ) * Real.exp (-u))
        (α - (1 / 2 : ℝ) * Real.exp (-t)) t :=
      (((hasDerivAt_id' t).const_mul α).fun_add
        (((hasDerivAt_id' t).fun_neg.exp).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
    have hd_ev : deriv (eqeObj α) =ᶠ[𝓝 θStar] fun t ↦ α - (1 / 2 : ℝ) * Real.exp (-t) := by
      filter_upwards [hnhds] with t ht
      have hloc : eqeObj α =ᶠ[𝓝 t] fun u ↦ α * u + (1 / 2 : ℝ) * Real.exp (-u) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu using hcf_nn (Set.mem_Ioi.mp hu).le
      rw [hloc.deriv_eq, (hd1_all t).deriv]
    have hd2 : HasDerivAt (fun t ↦ α - (1 / 2 : ℝ) * Real.exp (-t))
        ((1 / 2 : ℝ) * Real.exp (-θStar)) θStar :=
      ((hasDerivAt_const θStar α).fun_sub
        (((hasDerivAt_id' θStar).fun_neg.exp).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
    rw [hd_ev.deriv_eq, hd2.deriv, laplaceDensity_apply, abs_of_pos hθ_pos]
  have hvar : Real.exp θStar ≤ (α * (1 - α)) / (laplaceDensity θStar) ^ 2 := by
    rw [laplaceDensity_apply, abs_of_pos hθ_pos, hexp_neg]
    refine (show Real.exp θStar ≤ 2 * (1 - α) * Real.exp θStar by
      nlinarith [Real.exp_pos θStar]).trans_eq ?_
    rw [Real.exp_log (by positivity)]; field_simp [hα_pos.ne']
  exact ⟨hθ_pos, htail, huniq, hhess, hvar⟩

/-- Mean-translation tilted tail bound, asymptotic variance bound, and exact minimum `6 ^ (1 / 3)`
attained at `μ = θ* + log 6 / 3`. -/
theorem eqe_meanTrans_var_bound_and_min {α θStar : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / 2)
    (hθ : θStar = Real.log (1 / (2 * α))) :
    (∀ μ : ℝ, ∫ x in Set.Ici θStar, (1 / 2 : ℝ) * Real.exp (-2 * |x| + |x - μ|) ≤
      (1 / 2 : ℝ) * (Real.exp (μ - 3 * θStar) / 3 + Real.exp (-2 * μ))) ∧
    (∀ μ : ℝ, ((∫ x in Set.Ici θStar, (1 / 2 : ℝ) * Real.exp (-2 * |x| + |x - μ|)) - α ^ 2) /
        (laplaceDensity θStar) ^ 2 ≤
      2 * (Real.exp (μ - θStar) / 3 + Real.exp (2 * (θStar - μ)))) ∧
    2 * (Real.exp ((θStar + Real.log 6 / 3) - θStar) / 3 +
        Real.exp (2 * (θStar - (θStar + Real.log 6 / 3)))) = (6 : ℝ) ^ ((1 : ℝ) / 3) ∧
    ∀ μ : ℝ, (6 : ℝ) ^ ((1 : ℝ) / 3) ≤
      2 * (Real.exp (μ - θStar) / 3 + Real.exp (2 * (θStar - μ))) := by
  have hθ_pos : 0 < θStar := hθ ▸ Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
  have htail_bound (μ : ℝ) : ∫ x in Set.Ici θStar, (1 / 2 : ℝ) * Real.exp (-2 * |x| + |x - μ|) ≤
      (1 / 2 : ℝ) * (Real.exp (μ - 3 * θStar) / 3 + Real.exp (-2 * μ)) := by
    rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
    rcases le_or_gt μ θStar with hμ | hμ
    · have hc : Set.EqOn (fun x ↦ (1 / 2 : ℝ) * Real.exp (-2 * |x| + |x - μ|))
          (fun x ↦ ((1 / 2 : ℝ) * Real.exp (-μ)) * Real.exp (-1 * x)) (Set.Ioi θStar) :=
        fun x hx ↦ by
          dsimp only; rw [abs_of_pos (hθ_pos.trans (Set.mem_Ioi.mp hx)),
            abs_of_nonneg (by linarith [Set.mem_Ioi.mp hx]), mul_assoc, ← Real.exp_add]
          congr 2; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hc, integral_const_mul,
        (integral_Ioi_exp_neg_mul zero_lt_one θStar).1, mul_assoc,
        show Real.exp (-μ) * (Real.exp (-1 * θStar) / 1) = Real.exp (-θStar - μ) by
          rw [div_one, ← Real.exp_add]; congr 1; ring]
      linarith [Real.exp_le_exp.mpr (by linarith : -θStar - μ ≤ -2 * μ),
        Real.exp_pos (μ - 3 * θStar)]
    · have hc1 : Set.EqOn (fun x ↦ (1 / 2 : ℝ) * Real.exp (-2 * |x| + |x - μ|))
          (fun x ↦ ((1 / 2 : ℝ) * Real.exp μ) * Real.exp (-3 * x)) (Set.Ioc θStar μ) :=
        fun x hx ↦ by
          dsimp only; rw [abs_of_pos (hθ_pos.trans hx.1), abs_of_nonpos (sub_nonpos.mpr hx.2),
            mul_assoc, ← Real.exp_add]; congr 2; ring
      have hc2 : Set.EqOn (fun x ↦ (1 / 2 : ℝ) * Real.exp (-2 * |x| + |x - μ|))
          (fun x ↦ ((1 / 2 : ℝ) * Real.exp (-μ)) * Real.exp (-1 * x)) (Set.Ioi μ) :=
        fun x hx ↦ by
          dsimp only; have hx_gt := Set.mem_Ioi.mp hx
          rw [abs_of_pos (hθ_pos.trans (hμ.trans hx_gt)), abs_of_pos (sub_pos.mpr hx_gt),
            mul_assoc, ← Real.exp_add]; congr 2; ring
      have hi1 : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * Real.exp (-2 * |x| + |x - μ|))
          (Set.Ioc θStar μ) := IntegrableOn.congr_fun
        (((integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 3) θStar).2.mono_set
          Set.Ioc_subset_Ioi_self).const_mul _) hc1.symm measurableSet_Ioc
      have hi2 : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * Real.exp (-2 * |x| + |x - μ|))
          (Set.Ioi μ) := IntegrableOn.congr_fun
        ((integral_Ioi_exp_neg_mul zero_lt_one μ).2.const_mul _) hc2.symm measurableSet_Ioi
      rw [(Set.Ioc_union_Ioi_eq_Ioi hμ.le).symm, setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi hi1 hi2, setIntegral_congr_fun measurableSet_Ioc hc1,
        setIntegral_congr_fun measurableSet_Ioi hc2, integral_const_mul, integral_const_mul,
        (integral_Ioi_exp_neg_mul zero_lt_one μ).1]
      have hsub : ∫ x in Set.Ioc θStar μ, Real.exp (-3 * x) ≤ Real.exp (-3 * θStar) / 3 := by
        rw [← (integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 3) θStar).1]
        exact setIntegral_mono_set (integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 3) θStar).2
          (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) (Eventually.of_forall fun _ hx ↦ hx.1)
      have hmul := mul_le_mul_of_nonneg_left hsub
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.exp_nonneg μ))
      have he1 : ((1 / 2 : ℝ) * Real.exp μ) * (Real.exp (-3 * θStar) / 3) =
          (1 / 2 : ℝ) * (Real.exp (μ - 3 * θStar) / 3) := by
        rw [mul_assoc, ← mul_div_assoc, ← Real.exp_add]; congr 2; ring
      have he2 : ((1 / 2 : ℝ) * Real.exp (-μ)) * (Real.exp (-1 * μ) / 1) =
          (1 / 2 : ℝ) * Real.exp (-2 * μ) := by
        rw [div_one, mul_assoc, ← Real.exp_add]; congr 2; ring
      linarith
  have hvar_bound (μ : ℝ) :
      ((∫ x in Set.Ici θStar, (1 / 2 : ℝ) * Real.exp (-2 * |x| + |x - μ|)) - α ^ 2) /
          (laplaceDensity θStar) ^ 2 ≤
        2 * (Real.exp (μ - θStar) / 3 + Real.exp (2 * (θStar - μ))) := by
    refine (div_le_div_of_nonneg_right
      (by linarith [htail_bound μ, sq_nonneg α] :
        (∫ x in Set.Ici θStar, (1 / 2 : ℝ) * Real.exp (-2 * |x| + |x - μ|)) - α ^ 2 ≤
          (1 / 2 : ℝ) * (Real.exp (μ - 3 * θStar) / 3 + Real.exp (-2 * μ)))
      (sq_nonneg _)).trans_eq ?_
    rw [laplaceDensity_apply, abs_of_pos hθ_pos, mul_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * -θStar = -2 * θStar by push_cast; ring,
      div_eq_iff (mul_ne_zero (by norm_num) (Real.exp_ne_zero (-2 * θStar)))]
    have ha : Real.exp (μ - θStar) * Real.exp (-2 * θStar) = Real.exp (μ - 3 * θStar) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb : Real.exp (2 * (θStar - μ)) * Real.exp (-2 * θStar) = Real.exp (-2 * μ) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (1 / 6 : ℝ) * ha.symm + (1 / 2 : ℝ) * hb.symm
  set c : ℝ := (6 : ℝ) ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc_cube : c ^ 3 = 6 := by
    rw [← Real.rpow_natCast c 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
  have hmin_eq : 2 * (Real.exp ((θStar + Real.log 6 / 3) - θStar) / 3 +
      Real.exp (2 * (θStar - (θStar + Real.log 6 / 3)))) = c := by
    have hu1 : Real.exp ((θStar + Real.log 6 / 3) - θStar) = c := by
      dsimp only [c]; rw [add_sub_cancel_left, div_eq_mul_inv, mul_comm, ← one_div,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 6), mul_comm]
    have hu2 : Real.exp (2 * (θStar - (θStar + Real.log 6 / 3))) = (c ^ 2)⁻¹ := by
      rw [show 2 * (θStar - (θStar + Real.log 6 / 3)) =
        -((θStar + Real.log 6 / 3 - θStar) + (θStar + Real.log 6 / 3 - θStar)) by ring,
        Real.exp_neg, Real.exp_add, hu1, sq]
    rw [hu1, hu2]; field_simp [hc_pos.ne']; linear_combination -hc_cube
  refine ⟨htail_bound, hvar_bound, hmin_eq, fun μ ↦ ?_⟩
  set u := Real.exp (μ - θStar); have hu_pos : 0 < u := Real.exp_pos _
  rw [show Real.exp (2 * (θStar - μ)) = (u ^ 2)⁻¹ by
    rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring, ← sub_nonneg,
    show 2 * (u / 3 + (u ^ 2)⁻¹) - c = (2 * u ^ 3 - 3 * c * u ^ 2 + 6) / (3 * u ^ 2) by
      field_simp [hu_pos.ne']; ring,
    show 2 * u ^ 3 - 3 * c * u ^ 2 + 6 = (u - c) ^ 2 * (2 * u + c) by
      linear_combination -hc_cube]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (by positivity)

/-! ### 2. Mixture Models -/
section Mixture
variable (ℓ_comp : Fin I → EucV r → ℝ) (x : EucV r) (μ : EucV I)
/-- Mixture-model likelihood ratio `ℓ_MM(x, μ) = (∑_i μ_i ℓ_i(x)⁻¹)⁻¹`. -/
noncomputable def mixtureRatio : ℝ := (∑ i : Fin I, μ i * (ℓ_comp i x)⁻¹)⁻¹
theorem mixtureRatio_def :
    mixtureRatio ℓ_comp = fun x μ ↦ (∑ i : Fin I, μ i * (ℓ_comp i x)⁻¹)⁻¹ := by rfl
@[local simp] theorem mixtureRatio_apply :
    mixtureRatio ℓ_comp x μ = (∑ i : Fin I, μ i * (ℓ_comp i x)⁻¹)⁻¹ := by rfl
end Mixture
attribute [local simp] mixtureRatio_apply

/-- Probability simplex `{μ ∈ ℝ^I | (∀ i, 0 ≤ μ_i) ∧ ∑_i μ_i = 1}` of mixture weights. -/
def probSimplex (I : ℕ) : Set (EucV I) := {μ | (∀ i, 0 ≤ μ i) ∧ ∑ i : Fin I, μ i = 1}
theorem probSimplex_def (I : ℕ) :
    probSimplex I = {μ | (∀ i, 0 ≤ μ i) ∧ ∑ i : Fin I, μ i = 1} := by rfl
@[local simp] theorem mem_probSimplex_iff {μ : EucV I} :
    μ ∈ probSimplex I ↔ (∀ i, 0 ≤ μ i) ∧ ∑ i : Fin I, μ i = 1 := by rfl

theorem convex_probSimplex (I : ℕ) : Convex ℝ (probSimplex I) :=
  fun u ⟨hu_nn, hu_sum⟩ v ⟨hv_nn, hv_sum⟩ a b ha hb hab ↦
    ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu_nn i)) (mul_nonneg hb (hv_nn i)), by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hu_sum, hv_sum, mul_one, hab]⟩

/-- Open positive orthant `{μ ∈ ℝ^I | ∀ i, 0 < μ_i}` of strictly positive mixture weights. -/
def posOrthant (I : ℕ) : Set (EucV I) := {μ | ∀ i : Fin I, 0 < μ i}
theorem posOrthant_def (I : ℕ) : posOrthant I = {μ | ∀ i : Fin I, 0 < μ i} := by rfl
@[local simp] theorem mem_posOrthant_iff {μ : EucV I} :
    μ ∈ posOrthant I ↔ ∀ i : Fin I, 0 < μ i := by rfl

theorem isOpen_posOrthant (I : ℕ) : IsOpen (posOrthant I) := by
  rw [show posOrthant I = ⋂ i : Fin I, {μ : EucV I | 0 < μ i} by ext; simp]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (EuclideanSpace.proj i).continuous

theorem convex_posOrthant (I : ℕ) : Convex ℝ (posOrthant I) :=
  fun u hu v hv a b ha hb hab i ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp [hv i]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hu i)) (mul_nonneg hb (hv i).le)

private lemma sum_mixture_inv_pos_of_mem_simplex {ℓ_comp : Fin I → EucV r → ℝ}
    (hpos : ∀ i x, 0 < ℓ_comp i x) (x : EucV r) {μ : EucV I} (hμ : μ ∈ probSimplex I) :
    0 < ∑ i : Fin I, μ i * (ℓ_comp i x)⁻¹ := by
  obtain ⟨hnn, hsum⟩ := hμ
  obtain ⟨i₀, _, hi₀⟩ : ∃ i₀ ∈ Finset.univ, 0 < μ i₀ := by
    by_contra! hall; linarith [Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall i hi) (hnn i)]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hnn i) (inv_nonneg.mpr (hpos i x).le))
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (inv_pos.mpr (hpos i₀ x))⟩

theorem hasGradientAt_mixtureRatio {ℓ_comp : Fin I → EucV r → ℝ} {x : EucV r} {μ : EucV I}
    (hsum : 0 < ∑ i : Fin I, μ i * (ℓ_comp i x)⁻¹) :
    HasGradientAt (fun μ' ↦ mixtureRatio ℓ_comp x μ')
      (-((∑ i : Fin I, μ i * (ℓ_comp i x)⁻¹) ^ 2)⁻¹ • toLp 2 (fun i ↦ (ℓ_comp i x)⁻¹)) μ := by
  let w : EucV I := toLp 2 (fun i ↦ (ℓ_comp i x)⁻¹)
  have hlin : HasGradientAt (fun μ' : EucV I ↦ ∑ i : Fin I, μ' i * (ℓ_comp i x)⁻¹) w μ := by
    rw [show (fun μ' : EucV I ↦ ∑ i : Fin I, μ' i * (ℓ_comp i x)⁻¹) = fun μ' ↦ ⟪w, μ'⟫ by
      ext μ'; simp [w, PiLp.inner_apply, mul_comm]]
    exact hasGradientAt_inner_left w μ
  simpa [Function.comp_def, mixtureRatio_apply, w, neg_smul] using
    hasGradientAt_comp hlin (hasDerivAt_inv hsum.ne')

theorem gradient_mixtureRatio {ℓ_comp : Fin I → EucV r → ℝ} {x : EucV r} {μ : EucV I}
    (hsum : 0 < ∑ i : Fin I, μ i * (ℓ_comp i x)⁻¹) :
    gradient (fun μ' ↦ mixtureRatio ℓ_comp x μ') μ =
      (-((∑ i : Fin I, μ i * (ℓ_comp i x)⁻¹) ^ 2)⁻¹) • toLp 2 (fun i ↦ (ℓ_comp i x)⁻¹) :=
  (hasGradientAt_mixtureRatio hsum).gradient

theorem gradient_mixtureRatio_of_mem_probSimplex {ℓ_comp : Fin I → EucV r → ℝ}
    (hpos : ∀ i x, 0 < ℓ_comp i x) (x : EucV r) {μ : EucV I} (hμ : μ ∈ probSimplex I) :
    gradient (fun μ' ↦ mixtureRatio ℓ_comp x μ') μ =
      (-((∑ i : Fin I, μ i * (ℓ_comp i x)⁻¹) ^ 2)⁻¹) • toLp 2 (fun i ↦ (ℓ_comp i x)⁻¹) :=
  gradient_mixtureRatio (sum_mixture_inv_pos_of_mem_simplex hpos x hμ)

private lemma mixture_assumptionISClass_of_sum_pos {U : Set (EucV I)} (hconv : Convex ℝ U)
    {ℓ_comp : Fin I → EucV r → ℝ}
    (hsum : ∀ x, ∀ μ ∈ U, 0 < ∑ i : Fin I, μ i * (ℓ_comp i x)⁻¹) :
    AssumptionISClass U (mixtureRatio ℓ_comp) := by
  refine ⟨hconv, fun x μ hμ ↦ inv_pos.mpr (hsum x μ hμ), fun x ↦ ?_,
    fun x μ hμ ↦ (hasGradientAt_mixtureRatio (hsum x μ hμ)).differentiableAt⟩
  refine ⟨hconv, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (hsum x u hu) (hsum x v hv) ha hb hab
  simp only [mixtureRatio_apply, Real.log_inv, smul_eq_mul] at hconc ⊢
  rw [show ∑ i : Fin I, (a • u + b • v) i * (ℓ_comp i x)⁻¹ =
    a * ∑ i : Fin I, u i * (ℓ_comp i x)⁻¹ + b * ∑ i : Fin I, v i * (ℓ_comp i x)⁻¹ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]]; linarith

/-- Mixture-model likelihood ratio satisfies `AssumptionISClass` on `probSimplex I`. -/
theorem mixture_assumptionISClass_probSimplex {ℓ_comp : Fin I → EucV r → ℝ}
    (hpos : ∀ i x, 0 < ℓ_comp i x) :
    AssumptionISClass (probSimplex I) (mixtureRatio ℓ_comp) :=
  mixture_assumptionISClass_of_sum_pos (convex_probSimplex I) fun x _ hμ ↦
    sum_mixture_inv_pos_of_mem_simplex hpos x hμ

/-- Mixture-model likelihood ratio satisfies `AssumptionISClass` on the open `posOrthant I`. -/
theorem mixture_assumptionISClass_posOrthant [NeZero I] {ℓ_comp : Fin I → EucV r → ℝ}
    (hpos : ∀ i x, 0 < ℓ_comp i x) :
    AssumptionISClass (posOrthant I) (mixtureRatio ℓ_comp) :=
  mixture_assumptionISClass_of_sum_pos (convex_posOrthant I) fun x _ hμ ↦
    Finset.sum_pos (fun i _ ↦ mul_pos (hμ i) (inv_pos.mpr (hpos i x))) Finset.univ_nonempty

end Papers.arxiv_2504_03560
