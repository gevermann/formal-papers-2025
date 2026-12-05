module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Makin, "On a necessary condition
   of convergence of spectral expansions corresponding to the Dirac operators",
   arXiv:2506.17102, https://arxiv.org/abs/2506.17102v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2506_17102.BoundaryExample

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Completeness of Eigenfunctions and Theorem 1 Hypotheses for the Concrete Dirac BVP

This module completes the spectral analysis of the concrete non-selfadjoint Dirac boundary value
problem on $(0, \pi)$ from Remark 1 of Alexander Makin, *"On a necessary condition of convergence
of spectral expansions corresponding to the Dirac operators"* (`arXiv:2506.17102v1`):

* Completeness of the eigenfunction system $\{\mathbf{y}_n\}_{n \in \mathbb{N}}$ (`bvpEigenvec`)
  in $\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$ (`bvpEigenvec_isComplete`), proved via the entire
  function $\Psi(\mu)$ orthogonal to all roots of $\Delta(\mu) = \sin(\pi\mu) - 2\pi\mu$,
  removable singularities for $H(\mu) = \Psi(\mu)/\Delta(\mu)$ and $Q(\mu) = (H(\mu) - H(0))/\mu$,
  square-contour lower bounds for $\Delta(\mu)$, Liouville's theorem, asymptotics along the
  imaginary axis, and odd trigonometric completeness on $(0, \pi)$.
* Verification of all four hypotheses of Theorem 1 (and two-point boundary conditions `(31)`) for
  this concrete Dirac BVP (`exists_concrete_dirac_bvp_theorem1_hypotheses`).

## Main declarations

* `bvpEigenvec_isComplete`: completeness of `bvpEigenvec` in `DiracHilbert`.
* `exists_concrete_dirac_bvp_theorem1_hypotheses`: verification of all hypotheses of Theorem 1
  for `bvpPotP`, `bvpPotQ`, `bvpBoundaryConds`, `bvpEigenval`, `bvpEigenvec`, and
  `bvpAdjointEigenvec`.

## Source correspondence

* `Makin_arXiv-25.tex`, Section 2, Remark 1 (lines 567–575):
  completeness and spectral properties of the concrete non-selfadjoint Dirac BVP satisfying all
  conditions of Theorem 1.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2506_17102

/-! ### Integrability, Laplace integrals, and entire quotient construction -/

private lemma isFiniteMeasure_diracMeasure : IsFiniteMeasure diracMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma integrable_l2Dirac (g : L2Dirac) : Integrable (g : ℝ → ℂ) diracMeasure := by
  have : IsFiniteMeasure diracMeasure := isFiniteMeasure_diracMeasure
  exact (Lp.memLp g).integrable one_le_two

private lemma intervalIntegrable_l2Dirac (g : L2Dirac) :
    IntervalIntegrable (g : ℝ → ℂ) volume 0 Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le, IntegrableOn,
    ← diracMeasure_eq_restrict_Ioc]
  exact integrable_l2Dirac g

private lemma intervalIntegrable_star_l2Dirac_mul {g : L2Dirac} {φ : ℝ → ℂ} (hφ : Continuous φ) :
    IntervalIntegrable (fun x ↦ star ((g : ℝ → ℂ) x) * φ x) volume 0 Real.pi := by
  have hg : IntervalIntegrable (fun x ↦ star ((g : ℝ → ℂ) x)) volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le, IntegrableOn,
      ← diracMeasure_eq_restrict_Ioc]
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_l2Dirac g)
  exact hg.mul_continuousOn hφ.continuousOn

private lemma sin_eq_sub_exp_mul (z : ℂ) :
    Complex.sin z =
      (Complex.exp (Complex.I * z) - Complex.exp (-Complex.I * z)) / (2 * Complex.I) := by
  change (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2 = _
  rw [show -z * Complex.I = -Complex.I * z by ring, show z * Complex.I = Complex.I * z by ring]
  field_simp [Complex.I_ne_zero]; ring_nf; simp

private def laplace0Pi (g : L2Dirac) (c μ : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..Real.pi, star ((g : ℝ → ℂ) x) * Complex.exp (c * μ * x)

private lemma hasDerivAt_laplace0Pi (g : L2Dirac) (c μ₀ : ℂ) :
    HasDerivAt (laplace0Pi g c)
      (∫ x in (0 : ℝ)..Real.pi,
        star ((g : ℝ → ℂ) x) * (c * (x : ℂ) * Complex.exp (c * μ₀ * x))) μ₀ := by
  let F : ℂ → ℝ → ℂ := fun μ x ↦ star ((g : ℝ → ℂ) x) * Complex.exp (c * μ * x)
  let F' : ℂ → ℝ → ℂ := fun μ x ↦ star ((g : ℝ → ℂ) x) * (c * x * Complex.exp (c * μ * x))
  let B : ℝ := ‖c‖ * Real.pi * Real.exp (‖c‖ * (‖μ₀‖ + 1) * Real.pi)
  have hmeas : ∀ {φ : ℝ → ℂ}, Continuous φ →
      AEStronglyMeasurable (fun x ↦ star ((g : ℝ → ℂ) x) * φ x)
        (volume.restrict (uIoc 0 Real.pi)) := fun hφ ↦ by
    rw [uIoc_of_le Real.pi_pos.le]
    exact (intervalIntegrable_star_l2Dirac_mul hφ).1.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, x ∈ uIoc 0 Real.pi →
      ∀ μ ∈ Metric.ball μ₀ 1, ‖F' μ x‖ ≤ ‖(g : ℝ → ℂ) x‖ * B :=
    Eventually.of_forall fun x hx μ hμ ↦ by
      rw [uIoc_of_le Real.pi_pos.le] at hx
      have hμ_le : ‖μ‖ ≤ ‖μ₀‖ + 1 := by
        have hd : ‖μ - μ₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hμ
        linarith [norm_sub_norm_le μ μ₀]
      have hre : (c * μ * (x : ℂ)).re ≤ ‖c‖ * (‖μ₀‖ + 1) * Real.pi := by
        calc (c * μ * (x : ℂ)).re ≤ ‖c‖ * ‖μ‖ * x := by
              simpa [Complex.norm_real, abs_of_nonneg hx.1.le] using
                Complex.re_le_norm (c * μ * (x : ℂ))
          _ ≤ ‖c‖ * (‖μ₀‖ + 1) * Real.pi :=
              mul_le_mul (mul_le_mul_of_nonneg_left hμ_le (norm_nonneg c)) hx.2 hx.1.le
                (by positivity)
      have hexp : ‖Complex.exp (c * μ * (x : ℂ))‖ ≤ Real.exp (‖c‖ * (‖μ₀‖ + 1) * Real.pi) := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hre
      have hcx : ‖c * (x : ℂ)‖ ≤ ‖c‖ * Real.pi := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1.le]
        exact mul_le_mul_of_nonneg_left hx.2 (norm_nonneg c)
      calc ‖F' μ x‖ = ‖(g : ℝ → ℂ) x‖ * (‖c * (x : ℂ)‖ * ‖Complex.exp (c * μ * (x : ℂ))‖) := by
            simp [F', mul_assoc]
        _ ≤ ‖(g : ℝ → ℂ) x‖ * B :=
            mul_le_mul_of_nonneg_left (mul_le_mul hcx hexp (norm_nonneg _) (by positivity))
              (norm_nonneg _)
  have h_diff : ∀ᵐ x ∂volume, x ∈ uIoc 0 Real.pi →
      ∀ μ ∈ Metric.ball μ₀ 1, HasDerivAt (fun w ↦ F w x) (F' μ x) μ :=
    Eventually.of_forall fun x _ μ _ ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ c * w * (x : ℂ)) (c * (x : ℂ)) μ := by
        simpa [mul_assoc, mul_comm] using ((hasDerivAt_id μ).const_mul c).mul_const (x : ℂ)
      exact (((Complex.hasDerivAt_exp (c * μ * x)).comp μ h1).const_mul
        (star ((g : ℝ → ℂ) x))).congr_deriv (by ring)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds μ₀ one_pos)
    (Eventually.of_forall fun μ ↦ hmeas (by fun_prop))
    (intervalIntegrable_star_l2Dirac_mul (by fun_prop))
    (hmeas (by fun_prop)) h_bound
    ((intervalIntegrable_l2Dirac g).norm.mul_const B) h_diff).2

private lemma differentiable_laplace0Pi (g : L2Dirac) (c : ℂ) :
    Differentiable ℂ (laplace0Pi g c) :=
  fun μ ↦ (hasDerivAt_laplace0Pi g c μ).differentiableAt

private def orthogPsi (f : DiracHilbert) (μ : ℂ) : ℂ :=
  μ * laplace0Pi (f.ofLp 0) Complex.I μ +
    ∫ x in (0 : ℝ)..Real.pi, star ((f.ofLp 1 : ℝ → ℂ) x) * Complex.sin (μ * x)

private lemma differentiable_orthogPsi (f : DiracHilbert) : Differentiable ℂ (orthogPsi f) := by
  have heq : orthogPsi f = fun μ ↦ μ * laplace0Pi (f.ofLp 0) Complex.I μ +
      (laplace0Pi (f.ofLp 1) Complex.I μ -
        laplace0Pi (f.ofLp 1) (-Complex.I) μ) / (2 * Complex.I) := by
    ext μ; unfold orthogPsi laplace0Pi
    rw [← intervalIntegral.integral_sub
        (intervalIntegrable_star_l2Dirac_mul (by fun_prop))
        (intervalIntegrable_star_l2Dirac_mul (by fun_prop)),
      ← intervalIntegral.integral_div]
    congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ ↦ ?_)
    rw [sin_eq_sub_exp_mul]; ring_nf
  rw [heq]
  exact (differentiable_id.mul (differentiable_laplace0Pi _ _)).add
    (((differentiable_laplace0Pi _ _).sub (differentiable_laplace0Pi _ _)).div_const _)

private lemma orthogPsi_eq_zero_of_bvpCharDet_eq_zero {f : DiracHilbert}
    (hf : ∀ n, diracInner f (bvpEigenvec n) = 0) {μ : ℂ} (hdet : bvpCharDet μ = 0) :
    orthogPsi f μ = 0 := by
  by_cases hμ : μ = 0
  · subst hμ; simp [orthogPsi]
  · obtain ⟨n, hn⟩ := exists_bvpEigenval_eq hμ hdet
    have hdir : diracInner f (bvpEigenVec μ) = 0 := by
      have hfn := hf n; rwa [bvpEigenvec_def, hn] at hfn
    have hbvpVec : bvpEigenVec μ =
        ofContinuousOn (bvpEigenFun μ) (continuousOn_bvpEigenFun μ) := rfl
    have hinner : diracInner f (bvpEigenVec μ) = ∫ x in (0 : ℝ)..Real.pi,
        ((f.ofLp 0 : ℝ → ℂ) x * star (bvpEigenFun μ 0 x) +
          (f.ofLp 1 : ℝ → ℂ) x * star (bvpEigenFun μ 1 x)) := by
      rw [diracInner_eq_integral, hbvpVec, ← integral_diracMeasure_eq_intervalIntegral,
        ← integral_diracMeasure_eq_intervalIntegral]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_ofContinuousOn (bvpEigenFun μ) (continuousOn_bvpEigenFun μ) 0,
        coeFn_ofContinuousOn (bvpEigenFun μ) (continuousOn_bvpEigenFun μ) 1] with x h0 h1
      rw [h0, h1]
    have hint : IntervalIntegrable
        (fun x : ℝ ↦ (f.ofLp 0 : ℝ → ℂ) x * star (bvpEigenFun μ 0 x) +
          (f.ofLp 1 : ℝ → ℂ) x * star (bvpEigenFun μ 1 x)) volume 0 Real.pi :=
      ((intervalIntegrable_l2Dirac (f.ofLp 0)).mul_continuousOn (uIcc_of_le Real.pi_pos.le ▸
        continuous_star.comp_continuousOn (continuousOn_bvpEigenFun μ 0))).add
        ((intervalIntegrable_l2Dirac (f.ofLp 1)).mul_continuousOn (uIcc_of_le Real.pi_pos.le ▸
          continuous_star.comp_continuousOn (continuousOn_bvpEigenFun μ 1)))
    have hstar : star (diracInner f (bvpEigenVec μ)) =
        ∫ x in (0 : ℝ)..Real.pi,
          (star ((f.ofLp 0 : ℝ → ℂ) x) * Complex.exp (Complex.I * μ * x) +
            star ((f.ofLp 1 : ℝ → ℂ) x) * (Complex.sin (μ * x) / μ)) := by
      have hc := (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint).symm
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← Complex.star_def] at hc
      rw [hinner, hc]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ ↦ ?_)
      simp
    have hpsi : orthogPsi f μ = μ * star (diracInner f (bvpEigenVec μ)) := by
      rw [hstar, ← intervalIntegral.integral_const_mul, orthogPsi, laplace0Pi,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
          ((intervalIntegrable_star_l2Dirac_mul (by fun_prop)).const_mul μ)
          (intervalIntegrable_star_l2Dirac_mul (by fun_prop))]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ ↦ ?_)
      field_simp [hμ]
    rw [hpsi, hdir, star_zero, mul_zero]

private lemma differentiable_bvpCharDet : Differentiable ℂ bvpCharDet := by
  have heq : bvpCharDet = fun lam ↦ Complex.sin (Real.pi * lam) - 2 * Real.pi * lam :=
    funext bvpCharDet_def
  rw [heq]; fun_prop

private lemma hasDerivAt_bvpCharDet (μ : ℂ) :
    HasDerivAt bvpCharDet (Real.pi * (Complex.cos (Real.pi * μ) - 2)) μ := by
  have heq : bvpCharDet = fun lam ↦ Complex.sin (Real.pi * lam) - 2 * Real.pi * lam :=
    funext bvpCharDet_def
  rw [heq]
  have hsin := (Complex.hasDerivAt_sin (Real.pi * μ)).comp μ
    (by simpa using (hasDerivAt_id μ).const_mul (Real.pi : ℂ))
  have hlin : HasDerivAt (fun w : ℂ ↦ 2 * (Real.pi : ℂ) * w) (2 * Real.pi) μ := by
    simpa [mul_assoc] using (hasDerivAt_id μ).const_mul (2 * (Real.pi : ℂ))
  exact (hsin.sub hlin).congr_deriv (by ring)

private lemma bvpCharDet_eventually_ne_zero (μ : ℂ) : ∀ᶠ w in 𝓝[≠] μ, bvpCharDet w ≠ 0 := by
  have hana : AnalyticOnNhd ℂ bvpCharDet univ := fun z _ ↦ differentiable_bvpCharDet.analyticAt z
  rcases (hana μ (mem_univ μ)).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    have hhalf := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ μ) (eventually_nhdsWithin_of_eventually_nhds hzero).frequently
      (mem_univ (1 / 2 : ℂ))
    simp only [bvpCharDet_def, Pi.zero_apply] at hhalf
    have hsin : Complex.sin ((Real.pi : ℂ) * (1 / 2 : ℂ)) = 1 := by
      rw [show (Real.pi : ℂ) * (1 / 2 : ℂ) = (Real.pi : ℂ) / 2 by ring, Complex.sin_pi_div_two]
    rw [hsin] at hhalf
    have hreal : (1 : ℝ) - 2 * Real.pi * (1 / 2) = 0 :=
      Complex.ofReal_inj.mp (by push_cast at hhalf ⊢; exact hhalf)
    linarith [Real.pi_gt_three]
  · exact hne

private def orthogH (f : DiracHilbert) (μ : ℂ) : ℂ :=
  if bvpCharDet μ = 0 then
    deriv (orthogPsi f) μ / (Real.pi * (Complex.cos (Real.pi * μ) - 2))
  else
    orthogPsi f μ / bvpCharDet μ

private lemma orthogH_mul_bvpCharDet (f : DiracHilbert)
    (hf_zero : ∀ μ, bvpCharDet μ = 0 → orthogPsi f μ = 0) (μ : ℂ) :
    orthogH f μ * bvpCharDet μ = orthogPsi f μ := by
  unfold orthogH; split_ifs with hdet
  · rw [hdet, mul_zero, (hf_zero μ hdet).symm]
  · exact div_mul_cancel₀ _ hdet

private lemma differentiable_orthogH (f : DiracHilbert)
    (hf_zero : ∀ μ, bvpCharDet μ = 0 → orthogPsi f μ = 0) :
    Differentiable ℂ (orthogH f) := by
  have hdiff_ne : ∀ z, bvpCharDet z ≠ 0 → DifferentiableAt ℂ (orthogH f) z := fun z hz ↦
    ((differentiable_orthogPsi f z).div (differentiable_bvpCharDet z) hz).congr_of_eventuallyEq
      (eventually_of_mem ((isOpen_ne.preimage differentiable_bvpCharDet.continuous).mem_nhds hz)
        fun w hw ↦ by simp [orthogH, show bvpCharDet w ≠ 0 from hw])
  intro μ
  by_cases hdet : bvpCharDet μ ≠ 0
  · exact hdiff_ne μ hdet
  · rw [not_not] at hdet
    have hne := bvpCharDet_eventually_ne_zero μ
    have hderiv_ne : Real.pi * (Complex.cos (Real.pi * μ) - 2) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (sub_ne_zero.mpr (bvp_charDet_root_ne_two_cos hdet))
    have ht0 : Tendsto (fun w : ℂ ↦ w - μ) (𝓝 μ) (𝓝 0) := by
      simpa using (continuous_sub_right μ).tendsto μ
    have ht : Tendsto (fun w : ℂ ↦ w - μ) (𝓝[≠] μ) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht0.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun w hw ↦ sub_ne_zero.mpr hw)
    have hsub : ∀ w : ℂ, μ + (w - μ) = w := fun w ↦ by ring
    have hnum : Tendsto (fun w ↦ (w - μ)⁻¹ * (orthogPsi f w - orthogPsi f μ))
        (𝓝[≠] μ) (𝓝 (deriv (orthogPsi f) μ)) := by
      simpa [Function.comp_def, hsub] using
        ((differentiable_orthogPsi f μ).hasDerivAt.tendsto_slope_zero).comp ht
    have hden : Tendsto (fun w ↦ (w - μ)⁻¹ * (bvpCharDet w - bvpCharDet μ))
        (𝓝[≠] μ) (𝓝 (Real.pi * (Complex.cos (Real.pi * μ) - 2))) := by
      simpa [Function.comp_def, hsub] using ((hasDerivAt_bvpCharDet μ).tendsto_slope_zero).comp ht
    have hlim : Tendsto (orthogH f) (𝓝[≠] μ) (𝓝 (orthogH f μ)) := by
      have hdiv := hnum.div hden hderiv_ne
      rw [show deriv (orthogPsi f) μ / (Real.pi * (Complex.cos (Real.pi * μ) - 2)) =
          orthogH f μ by simp [orthogH, hdet]] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hne, self_mem_nhdsWithin] with w hw hne_w
      have hwsub : w - μ ≠ 0 := sub_ne_zero.mpr hne_w
      dsimp only [Pi.div_apply]
      simp only [orthogH, hw, ↓reduceIte, hf_zero μ hdet, hdet, sub_zero]
      field_simp [hwsub]
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (hne.mono hdiff_ne) (continuousWithinAt_compl_self.mp hlim)).differentiableAt

private def orthogQ (f : DiracHilbert) : ℂ → ℂ := dslope (orthogH f) 0

private lemma differentiable_orthogQ (f : DiracHilbert)
    (hf_zero : ∀ μ, bvpCharDet μ = 0 → orthogPsi f μ = 0) : Differentiable ℂ (orthogQ f) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (univ_mem : (univ : Set ℂ) ∈ 𝓝 (0 : ℂ))).mpr
    (differentiable_orthogH f hf_zero).differentiableOn

private lemma orthogH_eq_add_mul_orthogQ (f : DiracHilbert) (μ : ℂ) :
    orthogH f μ = orthogH f 0 + μ * orthogQ f μ := by
  by_cases hμ : μ = 0
  · subst hμ; simp
  · simp only [orthogQ, dslope_of_ne _ hμ, slope_def_module, sub_zero, smul_eq_mul]
    field_simp [hμ]; ring

/-! ### Square-contour lower bounds on `bvpCharDet`, growth of `Ψ`, and Liouville reduction -/

private def openSquare (R : ℝ) : Set ℂ := {μ : ℂ | |μ.re| < R ∧ |μ.im| < R}

private lemma isOpen_openSquare (R : ℝ) : IsOpen (openSquare R) :=
  (isOpen_Iio.preimage (continuous_abs.comp Complex.continuous_re)).inter
    (isOpen_Iio.preimage (continuous_abs.comp Complex.continuous_im))

private lemma isBounded_openSquare (R : ℝ) : Bornology.IsBounded (openSquare R) := by
  refine Metric.isBounded_iff.mpr ⟨4 * |R| + 1, fun x hx y hy ↦ ?_⟩
  have hnorm : ∀ z ∈ openSquare R, ‖z‖ ≤ 2 * |R| := fun z hz ↦ by
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    have h2 := le_abs_self R
    linarith [hz.1, hz.2]
  linarith [dist_le_norm_add_norm x y, hnorm x hx, hnorm y hy]

private lemma mem_frontier_openSquare {R : ℝ} {μ : ℂ} (hμ : μ ∈ frontier (openSquare R)) :
    (|μ.re| = R ∧ |μ.im| ≤ R) ∨ (|μ.im| = R ∧ |μ.re| ≤ R) := by
  have hcl : closure (openSquare R) ⊆ {z : ℂ | |z.re| ≤ R ∧ |z.im| ≤ R} :=
    closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  rw [(isOpen_openSquare R).frontier_eq] at hμ
  obtain ⟨hre, him⟩ := hcl hμ.1
  by_cases h1 : |μ.re| = R
  · exact Or.inl ⟨h1, him⟩
  · exact Or.inr ⟨le_antisymm him (not_lt.mp fun h2 ↦ hμ.2 ⟨lt_of_le_of_ne hre h1, h2⟩), hre⟩

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]

private lemma quarter_exp_le_sinh {t : ℝ} (ht : 3 ≤ t) :
    (1 / 4 : ℝ) * Real.exp t ≤ Real.sinh t := by
  have hexp4 : 4 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hinv : Real.exp (-t) ≤ (1 / 2 : ℝ) * Real.exp t := by
    rw [Real.exp_neg]
    linarith [inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 1 / 4)
      (by linarith : (1 / 4 : ℝ)⁻¹ ≤ Real.exp t)]
  rw [Real.sinh_eq]; linarith

private lemma sinh_abs_im_le_norm_sin (z : ℂ) : Real.sinh |z.im| ≤ ‖Complex.sin z‖ := by
  have hsq_sin : ‖Complex.sin z‖ ^ 2 =
      (Real.sin z.re * Real.cosh z.im) ^ 2 + (Real.cos z.re * Real.sinh z.im) ^ 2 := by
    have hz : Complex.sin z = ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
        ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I := by
      rw [Complex.sin_eq]; push_cast; rfl
    rw [hz, Complex.sq_norm, Complex.normSq_add_mul_I]
  have habs_sq : Real.sinh |z.im| ^ 2 = Real.sinh z.im ^ 2 := by
    rcases le_total 0 z.im with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_nonpos hy, Real.sinh_neg, neg_sq]
  have hsq : Real.sinh |z.im| ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    rw [habs_sq, hsq_sin]
    nlinarith [Real.cosh_sq_sub_sinh_sq z.im, Real.sin_sq_add_cos_sq z.re,
      sq_nonneg (Real.sin z.re), sq_nonneg (Real.sinh z.im)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

private lemma norm_bvpCharDet_frontier_ge {N : ℕ} (hN : 10 ≤ N)
    {μ : ℂ} (hμ : μ ∈ frontier (openSquare (2 * (N : ℝ) + 1))) :
    (1 / 4 : ℝ) * Real.exp (Real.pi * |μ.im|) ≤ ‖bvpCharDet μ‖ ∧
      2 * (N : ℝ) + 1 ≤ ‖μ‖ := by
  set R : ℝ := 2 * (N : ℝ) + 1
  have hR_nat : R = ((2 * N + 1 : ℕ) : ℝ) := by dsimp [R]; push_cast; ring
  have hR21 : (21 : ℝ) ≤ R := by
    have hN' : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp [R]; linarith
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hfront := mem_frontier_openSquare hμ
  refine ⟨?_, hfront.elim (fun h ↦ h.1 ▸ Complex.abs_re_le_norm μ)
    (fun h ↦ h.1 ▸ Complex.abs_im_le_norm μ)⟩
  rcases hfront with ⟨hre, him⟩ | ⟨him, hre⟩
  · have hodd : Odd (2 * N + 1) := ⟨N, by ring⟩
    have hsin_re : Real.sin (Real.pi * μ.re) = 0 := by
      rcases eq_or_eq_neg_of_abs_eq hre with h | h <;> rw [h, hR_nat]
      · rw [mul_comm]; exact Real.sin_nat_mul_pi (2 * N + 1)
      · rw [mul_neg, Real.sin_neg, mul_comm, Real.sin_nat_mul_pi, neg_zero]
    have hcos_re : Real.cos (Real.pi * μ.re) = -1 := by
      rcases eq_or_eq_neg_of_abs_eq hre with h | h <;> rw [h, hR_nat]
      · rw [mul_comm, Real.cos_nat_mul_pi, hodd.neg_one_pow]
      · rw [mul_neg, Real.cos_neg, mul_comm, Real.cos_nat_mul_pi, hodd.neg_one_pow]
    have hsin_c : Complex.sin (Real.pi * μ) =
        -((Real.sinh (Real.pi * μ.im) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.sin_eq, show (Real.pi * μ).re = Real.pi * μ.re by simp,
        show (Real.pi * μ).im = Real.pi * μ.im by simp, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, hsin_re, hcos_re]
      push_cast; ring
    have hdet_re : (bvpCharDet μ).re = -2 * Real.pi * μ.re := by
      rw [bvpCharDet_def, hsin_c]; simp [-Complex.ofReal_sinh]
    have hdet_im : (bvpCharDet μ).im = -(Real.sinh (Real.pi * μ.im) + 2 * Real.pi * μ.im) := by
      rw [bvpCharDet_def, hsin_c]; simp [-Complex.ofReal_sinh]; ring
    by_cases hy : |μ.im| ≤ 1
    · have hexp_le : Real.exp (Real.pi * |μ.im|) ≤ 81 := by
        have h2 : Real.exp 4 = (Real.exp 1) ^ 4 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        calc Real.exp (Real.pi * |μ.im|) ≤ Real.exp 4 := Real.exp_le_exp.mpr (by nlinarith)
          _ = (Real.exp 1) ^ 4 := h2
          _ ≤ 3 ^ 4 := by gcongr
          _ = 81 := by norm_num
      have hre_abs : |(bvpCharDet μ).re| = 2 * Real.pi * R := by
        rw [hdet_re, show -2 * Real.pi * μ.re = -(2 * Real.pi) * μ.re by ring, abs_mul, abs_neg,
          abs_of_pos (by positivity), hre]
      have hre_norm := Complex.abs_re_le_norm (bvpCharDet μ)
      nlinarith
    · rw [not_le] at hy
      have hsinh_le_im : Real.sinh (Real.pi * |μ.im|) ≤ |(bvpCharDet μ).im| := by
        rw [hdet_im, abs_neg]
        rcases le_total 0 μ.im with hy0 | hy0
        · rw [abs_of_nonneg hy0]
          have hs0 := sinh_nonneg_of_nonneg (mul_nonneg Real.pi_pos.le hy0)
          exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * Real.pi * μ.im)).trans
            (le_abs_self _)
        · rw [abs_of_nonpos hy0]
          have hs0 := sinh_nonneg_of_nonneg (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr hy0))
          have hsneg : Real.sinh (Real.pi * μ.im) = -Real.sinh (Real.pi * -μ.im) := by
            rw [show Real.pi * μ.im = -(Real.pi * -μ.im) by ring, Real.sinh_neg]
          have hy_neg : 2 * Real.pi * μ.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hy0
          rw [hsneg, abs_of_nonpos (by linarith)]; linarith
      exact (quarter_exp_le_sinh (by nlinarith)).trans
        (hsinh_le_im.trans (Complex.abs_im_le_norm _))
  · set t : ℝ := Real.pi * R
    have ht63 : 63 ≤ t := by dsimp [t]; nlinarith
    have hsin_ge : Real.sinh t ≤ ‖Complex.sin (Real.pi * μ)‖ := by
      have him_eq : |(Real.pi * μ).im| = t := by simp [t, abs_mul, abs_of_pos Real.pi_pos, him]
      exact him_eq ▸ sinh_abs_im_le_norm_sin (Real.pi * μ)
    have hsinh_ge : (3 / 8 : ℝ) * Real.exp t ≤ Real.sinh t := by
      have hexp64 : 64 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have hinv : Real.exp (-t) ≤ (1 / 4 : ℝ) * Real.exp t := by
        rw [Real.exp_neg]; linarith [inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 1 / 64)
          (by linarith : (1 / 64 : ℝ)⁻¹ ≤ Real.exp t)]
      rw [Real.sinh_eq]; linarith
    have hpow3 : t ^ 3 / 6 ≤ Real.exp t := by
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp t (by linarith) 3
    have hlin_le : 4 * t ≤ (1 / 8 : ℝ) * Real.exp t := by
      have ht2 : (63 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith
    have h2pi_le : ‖2 * (Real.pi : ℂ) * μ‖ ≤ 4 * t := by
      have hμ_le : ‖μ‖ ≤ 2 * R :=
        (Complex.norm_le_abs_re_add_abs_im μ).trans (by linarith [hre, him])
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      dsimp [t]; nlinarith
    have htri := bvpCharDet_def μ ▸ norm_sub_norm_le (Complex.sin (Real.pi * μ)) (2 * Real.pi * μ)
    rw [show Real.pi * |μ.im| = t by rw [him]]; linarith

private lemma norm_integral_star_mul_le (g : L2Dirac) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Icc 0 Real.pi)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Icc (0 : ℝ) Real.pi, ‖φ x‖ ≤ M) :
    ‖∫ x in (0 : ℝ)..Real.pi, star ((g : ℝ → ℂ) x) * φ x‖ ≤
      M * Real.sqrt Real.pi * ‖g‖ := by
  let H : L2Dirac := ofContinuousOn1 φ hφ
  have hH_sq : ‖H‖ ^ 2 ≤ (M * Real.sqrt Real.pi) ^ 2 := by
    rw [norm_ofContinuousOn1_sq φ hφ]
    have hint : IntervalIntegrable (fun x : ℝ ↦ ‖φ x‖ ^ 2) volume 0 Real.pi :=
      (hφ.norm.pow 2).intervalIntegrable_of_Icc Real.pi_pos.le
    have hmono : (∫ x in (0 : ℝ)..Real.pi, ‖φ x‖ ^ 2) ≤ ∫ _ in (0 : ℝ)..Real.pi, M ^ 2 :=
      intervalIntegral.integral_mono_on Real.pi_pos.le hint intervalIntegrable_const
        fun x hx ↦ by nlinarith [hM x hx, norm_nonneg (φ x)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; linarith
  have hH : ‖H‖ ≤ M * Real.sqrt Real.pi :=
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hM0 (Real.sqrt_nonneg _)) hH_sq
  have hinner : ⟪g, H⟫_ℂ = ∫ x in (0 : ℝ)..Real.pi, star ((g : ℝ → ℂ) x) * φ x := by
    rw [L2.inner_def, ← integral_diracMeasure_eq_intervalIntegral]
    refine integral_congr_ae ((coeFn_ofContinuousOn1 φ hφ).mono fun x hx ↦ ?_)
    simp [H, hx, mul_comm]
  rw [← hinner]
  calc ‖⟪g, H⟫_ℂ‖ ≤ ‖g‖ * ‖H‖ := norm_inner_le_norm g H
    _ ≤ M * Real.sqrt Real.pi * ‖g‖ := by nlinarith [norm_nonneg g]

private lemma norm_orthogPsi_le (f : DiracHilbert) (μ : ℂ) :
    ‖orthogPsi f μ‖ ≤
      (‖μ‖ + 1) * Real.sqrt Real.pi * (‖f.ofLp 0‖ + ‖f.ofLp 1‖) *
        Real.exp (Real.pi * |μ.im|) := by
  have hexp_le : ∀ x ∈ Icc (0 : ℝ) Real.pi,
      ‖Complex.exp (Complex.I * μ * (x : ℂ))‖ ≤ Real.exp (Real.pi * |μ.im|) := fun x hx ↦ by
    rw [Complex.norm_exp, show (Complex.I * μ * (x : ℂ)).re = -μ.im * x by simp]
    exact Real.exp_le_exp.mpr (by nlinarith [neg_le_abs μ.im, abs_nonneg μ.im, hx.1, hx.2])
  have hsin_le : ∀ x ∈ Icc (0 : ℝ) Real.pi,
      ‖Complex.sin (μ * (x : ℂ))‖ ≤ Real.exp (Real.pi * |μ.im|) := fun x hx ↦ by
    rw [sin_eq_sub_exp_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have h1 : ‖Complex.exp (Complex.I * (μ * (x : ℂ)))‖ ≤ Real.exp (Real.pi * |μ.im|) := by
      simpa [mul_assoc] using hexp_le x hx
    have h2 : ‖Complex.exp (-Complex.I * (μ * (x : ℂ)))‖ ≤ Real.exp (Real.pi * |μ.im|) := by
      rw [Complex.norm_exp, show (-Complex.I * (μ * (x : ℂ))).re = μ.im * x by simp]
      exact Real.exp_le_exp.mpr (by nlinarith [le_abs_self μ.im, abs_nonneg μ.im, hx.1, hx.2])
    linarith [norm_sub_le (Complex.exp (Complex.I * (μ * (x : ℂ))))
      (Complex.exp (-Complex.I * (μ * (x : ℂ))))]
  have hI0 := norm_integral_star_mul_le (f.ofLp 0)
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * μ * x)).continuousOn
    (Real.exp_pos _).le hexp_le
  have hI1 := norm_integral_star_mul_le (f.ofLp 1)
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.sin (μ * x)).continuousOn
    (Real.exp_pos _).le hsin_le
  have hadd : ‖orthogPsi f μ‖ ≤
      ‖μ‖ * ‖laplace0Pi (f.ofLp 0) Complex.I μ‖ +
        ‖∫ x in (0 : ℝ)..Real.pi, star ((f.ofLp 1 : ℝ → ℂ) x) * Complex.sin (μ * x)‖ := by
    rw [orthogPsi, ← norm_mul]; exact norm_add_le _ _
  unfold laplace0Pi at hadd
  have h0 := mul_le_mul_of_nonneg_left hI0 (norm_nonneg μ)
  linarith [show 0 ≤ ‖μ‖ * (Real.exp (Real.pi * |μ.im|) * Real.sqrt Real.pi * ‖f.ofLp 1‖) by
      positivity,
    show 0 ≤ Real.exp (Real.pi * |μ.im|) * Real.sqrt Real.pi * ‖f.ofLp 0‖ by positivity]

private lemma orthogQ_eq_const (f : DiracHilbert)
    (hf_zero : ∀ μ, bvpCharDet μ = 0 → orthogPsi f μ = 0) :
    ∃ B : ℂ, ∀ μ : ℂ, orthogQ f μ = B := by
  let C₀ : ℝ := 8 * Real.sqrt Real.pi * (‖f.ofLp 0‖ + ‖f.ofLp 1‖) + ‖orthogH f 0‖
  have hdiffQ := differentiable_orthogQ f hf_zero
  have hbound : ∀ μ : ℂ, ‖orthogQ f μ‖ ≤ C₀ := fun μ ↦ by
    let M : ℕ := max 10 (Nat.ceil (max |μ.re| |μ.im|) + 1)
    have hM10 : 10 ≤ M := le_max_left _ _
    have hM_lt : ∀ a : ℝ, a ≤ max |μ.re| |μ.im| → a < 2 * (M : ℝ) + 1 := fun a ha ↦ by
      have h1 : a ≤ (Nat.ceil (max |μ.re| |μ.im|) : ℝ) := ha.trans (Nat.le_ceil _)
      have h2 : (Nat.ceil (max |μ.re| |μ.im|) : ℝ) + 1 ≤ (M : ℝ) := by
        exact_mod_cast le_max_right 10 (Nat.ceil (max |μ.re| |μ.im|) + 1)
      linarith
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_openSquare (2 * (M : ℝ) + 1)) hdiffQ.diffContOnCl (fun z hz ↦ ?_)
      (subset_closure ⟨hM_lt _ (le_max_left _ _), hM_lt _ (le_max_right _ _)⟩)
    obtain ⟨hdet_ge, hz_ge⟩ := norm_bvpCharDet_frontier_ge hM10 hz
    have hz_ge21 : (21 : ℝ) ≤ ‖z‖ := by
      have hM' : (10 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM10
      linarith
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hdet_ne : bvpCharDet z ≠ 0 := norm_pos_iff.mp (by
      have := Real.exp_pos (Real.pi * |z.im|); linarith)
    have hH_le : ‖orthogH f z‖ ≤
        4 * (‖z‖ + 1) * Real.sqrt Real.pi * (‖f.ofLp 0‖ + ‖f.ofLp 1‖) := by
      rw [show orthogH f z = orthogPsi f z / bvpCharDet z by simp [orthogH, hdet_ne], norm_div]
      refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) ?_
      have hpsi := norm_orthogPsi_le f z
      have hcoeff : 0 ≤ 4 * (‖z‖ + 1) * Real.sqrt Real.pi * (‖f.ofLp 0‖ + ‖f.ofLp 1‖) := by
        positivity
      nlinarith
    rw [show orthogQ f z = (orthogH f z - orthogH f 0) / z by
      simp [orthogQ, dslope_of_ne _ hz_ne, slope_def_module, smul_eq_mul, div_eq_inv_mul], norm_div]
    refine div_le_of_le_mul₀ (norm_nonneg z) (by positivity) ?_
    have hsub := norm_sub_le (orthogH f z) (orthogH f 0)
    have hrest : 0 ≤ Real.sqrt Real.pi * (‖f.ofLp 0‖ + ‖f.ofLp 1‖) := by positivity
    dsimp [C₀]; nlinarith [norm_nonneg (orthogH f 0)]
  exact hdiffQ.exists_const_forall_eq_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨C₀, forall_mem_range.mpr hbound⟩)

/-! ### Imaginary-axis asymptotics and trigonometric completeness on $(0, \pi)$ -/

private lemma tendsto_mul_exp_neg_pi :
    Tendsto (fun y : ℝ ↦ y * Real.exp (-Real.pi * y)) atTop (𝓝 0) := by
  have hcomp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul Real.pi⁻¹
  rw [mul_zero] at hcomp
  refine hcomp.congr fun y ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rw [pow_one, neg_mul]; field_simp [Real.pi_ne_zero]

private lemma tendsto_bvpCharDet_I_mul_exp :
    Tendsto (fun y : ℝ ↦ bvpCharDet (Complex.I * y) * (Real.exp (-Real.pi * y) : ℂ))
      atTop (𝓝 (Complex.I / 2)) := by
  have heq : ∀ y : ℝ,
      bvpCharDet (Complex.I * y) * (Real.exp (-Real.pi * y) : ℂ) =
        Complex.I * (((1 - Real.exp (-2 * Real.pi * y)) / 2 : ℝ) : ℂ) -
          ((2 * Real.pi * y * Real.exp (-Real.pi * y) : ℝ) : ℂ) * Complex.I := fun y ↦ by
    rw [bvpCharDet_def]
    have hsin : Complex.sin ((Real.pi : ℂ) * (Complex.I * y)) =
        Complex.I * ((Real.sinh (Real.pi * y) : ℝ) : ℂ) := by
      rw [show (Real.pi : ℂ) * (Complex.I * y) = ((Real.pi * y : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.sin_mul_I, ← Complex.ofReal_sinh]
      ring
    rw [hsin, Real.sinh_eq, show -(Real.pi * y) = -Real.pi * y by ring]
    have hexp_mul : Real.exp (Real.pi * y) * Real.exp (-Real.pi * y) = 1 := by
      rw [← Real.exp_add, show Real.pi * y + -Real.pi * y = 0 by ring, Real.exp_zero]
    have hexp_sq :
        Real.exp (-Real.pi * y) * Real.exp (-Real.pi * y) = Real.exp (-2 * Real.pi * y) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Complex.I * (((Real.exp (Real.pi * y) - Real.exp (-Real.pi * y)) / 2 : ℝ) : ℂ) -
            2 * (Real.pi : ℂ) * (Complex.I * (y : ℂ))) * (Real.exp (-Real.pi * y) : ℂ)
        = Complex.I * (((Real.exp (Real.pi * y) * Real.exp (-Real.pi * y) -
              Real.exp (-Real.pi * y) * Real.exp (-Real.pi * y)) / 2 : ℝ) : ℂ) -
            ((2 * Real.pi * y * Real.exp (-Real.pi * y) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
      _ = _ := by rw [hexp_mul, hexp_sq]
  simp_rw [heq]
  have hexp2 : Tendsto (fun y : ℝ ↦ Real.exp (-2 * Real.pi * y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
  have h1 : Tendsto (fun y : ℝ ↦ Complex.I * (((1 - Real.exp (-2 * Real.pi * y)) / 2 : ℝ) : ℂ))
      atTop (𝓝 (Complex.I * (((1 - 0) / 2 : ℝ) : ℂ))) :=
    tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto ((1 - 0) / 2)).comp
      ((tendsto_const_nhds.sub hexp2).div_const 2))
  have h2 : Tendsto (fun y : ℝ ↦ ((2 * Real.pi * y * Real.exp (-Real.pi * y) : ℝ) : ℂ) * Complex.I)
      atTop (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto 0).comp
      (by simpa [mul_assoc] using tendsto_mul_exp_neg_pi.const_mul (2 * Real.pi))).mul
        tendsto_const_nhds
  simpa [div_eq_mul_inv] using h1.sub h2

private lemma tendsto_orthogPsi_I_mul_exp_zero (f : DiracHilbert) :
    Tendsto (fun y : ℝ ↦ orthogPsi f (Complex.I * y) * (Real.exp (-Real.pi * y) : ℂ))
      atTop (𝓝 0) := by
  have hterm1 : Tendsto (fun y : ℝ ↦
      (Complex.I * y) * laplace0Pi (f.ofLp 0) Complex.I (Complex.I * y) *
        (Real.exp (-Real.pi * y) : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_mul_exp_neg_pi.const_mul (Real.sqrt Real.pi * ‖f.ofLp 0‖))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨0, fun y hy ↦ ?_⟩)
    have hI0 := norm_integral_star_mul_le (f.ofLp 0)
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (Complex.I * (Complex.I * y) * x)).continuousOn zero_le_one fun x hx ↦ by
      rw [Complex.norm_exp, show (Complex.I * (Complex.I * (y : ℂ)) * (x : ℂ)).re =
        -(y * x) by simp]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
    rw [norm_mul, norm_mul, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hy, Real.norm_of_nonneg (Real.exp_pos _).le,
      laplace0Pi, neg_mul]
    calc y * ‖∫ x in (0 : ℝ)..Real.pi,
          star ((f.ofLp 0 : ℝ → ℂ) x) * Complex.exp (Complex.I * (Complex.I * y) * x)‖ *
          Real.exp (-(Real.pi * y))
        ≤ y * (1 * Real.sqrt Real.pi * ‖f.ofLp 0‖) * Real.exp (-(Real.pi * y)) := by gcongr
      _ = Real.sqrt Real.pi * ‖f.ofLp 0‖ * (y * Real.exp (-(Real.pi * y))) := by ring
  have hterm2 : Tendsto (fun y : ℝ ↦
      (Real.exp (-Real.pi * y) : ℂ) *
        ∫ x in (0 : ℝ)..Real.pi, star ((f.ofLp 1 : ℝ → ℂ) x) * Complex.sin (Complex.I * y * x))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := ‖f.ofLp 1‖)).div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop two_pos)))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1, fun y hy ↦ ?_⟩)
    have hy0 : 0 < y := by linarith
    let φ : ℝ → ℂ := fun x ↦ (Real.exp (-Real.pi * y) : ℂ) * Complex.sin (Complex.I * y * x)
    have hφ_cont : ContinuousOn φ (Icc 0 Real.pi) := (by fun_prop : Continuous φ).continuousOn
    let H : L2Dirac := ofContinuousOn1 φ hφ_cont
    have hH_sq : ‖H‖ ^ 2 ≤ (1 / Real.sqrt (2 * y)) ^ 2 := by
      rw [norm_ofContinuousOn1_sq φ hφ_cont]
      have hint2 : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-2 * y * (Real.pi - x)))
          volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
      have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le
        ((hφ_cont.norm.pow 2).intervalIntegrable_of_Icc Real.pi_pos.le) hint2 fun x hx ↦ by
        have hsin : Complex.sin (Complex.I * (y : ℂ) * (x : ℂ)) =
            Complex.I * ((Real.sinh (y * x) : ℝ) : ℂ) := by
          rw [show Complex.I * (y : ℂ) * (x : ℂ) = ((y * x : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.sin_mul_I, ← Complex.ofReal_sinh]
          ring
        have hsinh_le : |Real.sinh (y * x)| ≤ Real.exp (y * x) := by
          rw [abs_of_nonneg (sinh_nonneg_of_nonneg (mul_nonneg hy0.le hx.1)), Real.sinh_eq]
          linarith [Real.exp_pos (y * x), Real.exp_pos (-(y * x))]
        have hnorm_φ : ‖φ x‖ ≤ Real.exp (-y * (Real.pi - x)) := by
          dsimp [φ]
          rw [hsin, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            show -y * (Real.pi - x) = -Real.pi * y + y * x by ring, Real.exp_add]
          exact mul_le_mul_of_nonneg_left hsinh_le (Real.exp_pos _).le
        have hsq : ‖φ x‖ ^ 2 ≤ (Real.exp (-y * (Real.pi - x))) ^ 2 := by
          nlinarith [norm_nonneg (φ x), Real.exp_pos (-y * (Real.pi - x))]
        rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-y * (Real.pi - x)) =
          -2 * y * (Real.pi - x) by push_cast; ring] at hsq
      dsimp only [Pi.pow_apply] at hmono
      have hprim : ∀ x ∈ uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * y * (Real.pi - t)) / (2 * y))
            (Real.exp (-2 * y * (Real.pi - x))) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ -2 * y * (Real.pi - t)) (2 * y) x := by
          simpa using (((hasDerivAt_id x).const_sub Real.pi).const_mul (-2 * y)).congr_deriv
            (by ring)
        exact (((Real.hasDerivAt_exp _).comp x h1).div_const (2 * y)).congr_deriv
          (by field_simp [hy0.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint2] at hmono
      simp only [sub_self, mul_zero, Real.exp_zero, sub_zero] at hmono
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have hpos : 0 ≤ Real.exp (-2 * y * Real.pi) / (2 * y) := by positivity
      linarith
    have hH : ‖H‖ ≤ 1 / Real.sqrt (2 * y) :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hH_sq
    have hinner : ⟪f.ofLp 1, H⟫_ℂ = (Real.exp (-Real.pi * y) : ℂ) * ∫ x in (0 : ℝ)..Real.pi,
        star ((f.ofLp 1 : ℝ → ℂ) x) * Complex.sin (Complex.I * y * x) := by
      rw [L2.inner_def, ← integral_diracMeasure_eq_intervalIntegral, ← integral_const_mul]
      refine integral_congr_ae ((coeFn_ofContinuousOn1 φ hφ_cont).mono fun x hx ↦ ?_)
      simp only [H, hx, φ, RCLike.inner_apply, Complex.star_def]; ring
    rw [← hinner]
    calc ‖⟪f.ofLp 1, H⟫_ℂ‖ ≤ ‖f.ofLp 1‖ * ‖H‖ := norm_inner_le_norm (f.ofLp 1) H
      _ ≤ ‖f.ofLp 1‖ / Real.sqrt (2 * y) := by
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hH (norm_nonneg _)
  simpa only [add_zero] using (hterm1.add hterm2).congr' (Eventually.of_forall fun y ↦ by
    rw [orthogPsi, add_mul, mul_comm (∫ x in (0 : ℝ)..Real.pi, _)])

private lemma orthogPsi_eq_zero_all {f : DiracHilbert}
    (hf_zero : ∀ μ, bvpCharDet μ = 0 → orthogPsi f μ = 0) :
    ∀ μ : ℂ, orthogPsi f μ = 0 := by
  obtain ⟨B, hB⟩ := orthogQ_eq_const f hf_zero
  let A : ℂ := orthogH f 0
  have hPsi_form : ∀ μ : ℂ, orthogPsi f μ = (A + B * μ) * bvpCharDet μ := fun μ ↦ by
    rw [← orthogH_mul_bvpCharDet f hf_zero μ, orthogH_eq_add_mul_orthogQ, hB μ]; dsimp [A]; ring
  have hPsi_lim := tendsto_orthogPsi_I_mul_exp_zero f
  have hDet_lim := tendsto_bvpCharDet_I_mul_exp
  have hdiv_y : Tendsto (fun y : ℝ ↦
      (orthogPsi f (Complex.I * y) * (Real.exp (-Real.pi * y) : ℂ)) / (y : ℂ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_zero_iff_norm_tendsto_zero.mp hPsi_lim)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1, fun y hy ↦ by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact div_le_self (norm_nonneg _) hy⟩))
  have hA_lim : Tendsto (fun y : ℝ ↦ A / (y : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact tendsto_const_nhds.div_atTop tendsto_abs_atTop_atTop
  have hrhs_B : Tendsto (fun y : ℝ ↦ ((A + B * (Complex.I * y)) * bvpCharDet (Complex.I * y) *
      (Real.exp (-Real.pi * y) : ℂ)) / (y : ℂ))
      atTop (𝓝 ((0 + B * Complex.I) * (Complex.I / 2))) := by
    refine ((hA_lim.add_const (B * Complex.I)).mul hDet_lim).congr'
      (eventually_atTop.mpr ⟨1, fun y hy ↦ ?_⟩)
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    field_simp [hyc]
  have hI2 : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
  have hB0 : B = 0 := by
    have heq : (fun y : ℝ ↦ (orthogPsi f (Complex.I * y) * (Real.exp (-Real.pi * y) : ℂ)) /
        (y : ℂ)) = fun y : ℝ ↦ ((A + B * (Complex.I * y)) * bvpCharDet (Complex.I * y) *
        (Real.exp (-Real.pi * y) : ℂ)) / (y : ℂ) := by ext y; rw [hPsi_form]
    have hval := tendsto_nhds_unique hdiv_y (heq ▸ hrhs_B)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp
      (by simpa using hval.symm)).resolve_right hI2)).resolve_right Complex.I_ne_zero
  have hA0 : A = 0 := by
    have heq : (fun y : ℝ ↦ orthogPsi f (Complex.I * y) * (Real.exp (-Real.pi * y) : ℂ)) =
        fun y : ℝ ↦ A * (bvpCharDet (Complex.I * y) * (Real.exp (-Real.pi * y) : ℂ)) := by
      ext y; rw [hPsi_form, hB0, zero_mul, add_zero, mul_assoc]
    exact (mul_eq_zero.mp
      (tendsto_nhds_unique hPsi_lim (heq ▸ hDet_lim.const_mul A)).symm).resolve_right hI2
  intro μ; rw [hPsi_form μ, hA0, hB0, zero_mul, add_zero, zero_mul]

private lemma eq_zero_of_forall_integral_mul_sin_eq_zero (g : L2Dirac)
    (hg : ∀ n : ℕ, 1 ≤ n →
      ∫ x in (0 : ℝ)..Real.pi, (g : ℝ → ℂ) x * Complex.sin (n * x) = 0) :
    g = 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let gOdd : ℝ → ℂ := fun x ↦
    if 0 < x then (g : ℝ → ℂ) x else if x < 0 then -(g : ℝ → ℂ) (-x) else 0
  have hmem_pos : MemLp gOdd 2 (volume.restrict (Ioc 0 Real.pi)) := by
    rw [← diracMeasure_eq_restrict_Ioc]
    exact (Lp.memLp g).ae_eq ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
      simp [gOdd, hx.1])
  have hmem_neg : MemLp gOdd 2 (volume.restrict (Ioc (-Real.pi) 0)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioo 0 Real.pi = Ioo (-Real.pi) 0 := by ext x; simp [neg_lt]
    have hmp : MeasurePreserving (fun x : ℝ ↦ -x)
        (volume.restrict (Ioo (-Real.pi) 0)) diracMeasure :=
      hpre ▸ (Measure.measurePreserving_neg volume).restrict_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (Ioo 0 Real.pi)
    refine ((Lp.memLp g).comp_measurePreserving hmp).neg.ae_eq
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_)
    have h1 : ¬(0 < x) := not_lt.mpr hx.2.le
    simp [gOdd, h1, hx.2]
  have hmem_Ioc : MemLp gOdd 2 (volume.restrict (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))) := by
    have hsub : Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) ⊆ Ioc (-Real.pi) 0 ∪ Ioc 0 Real.pi := by
      intro x hx; rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hx
      exact (le_or_gt x 0).elim (fun h ↦ Or.inl ⟨hx.1, h⟩) (fun h ↦ Or.inr ⟨h, hx.2⟩)
    exact (hmem_neg.add_measure hmem_pos).mono_measure
      ((Measure.restrict_mono hsub le_rfl).trans (Measure.restrict_union_le _ _))
  have hmemCircle : MemLp (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) gOdd) 2
      AddCircle.haarAddCircle := hmem_Ioc.memLp_liftIoc.haarAddCircle
  let G : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) _) := hmemCircle.toLp _
  have hint_pos : IntervalIntegrable gOdd volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le, IntegrableOn]
    have : IsFiniteMeasure (volume.restrict (Ioc 0 Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact hmem_pos.integrable one_le_two
  have hint_neg : IntervalIntegrable gOdd volume (-Real.pi) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_nonpos.mpr Real.pi_pos.le),
      IntegrableOn]
    have : IsFiniteMeasure (volume.restrict (Ioc (-Real.pi) 0)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact hmem_neg.integrable one_le_two
  have hcoeff : ∀ k : ℤ, fourierBasis.repr G k = 0 := fun k ↦ by
    rw [fourierBasis_repr, fourierCoeff_congr_ae hmemCircle.coeFn_toLp,
      fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral,
      show -Real.pi + 2 * Real.pi - (-Real.pi) = 2 * Real.pi by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring, one_div, Complex.real_smul]
    have hfun : ∀ x : ℝ,
        fourier (-k) (x : AddCircle (2 * Real.pi)) • gOdd x =
          Complex.exp (-Complex.I * (k : ℂ) * x) * gOdd x := fun x ↦ by
      rw [smul_eq_mul, fourier_coe_apply]; congr 2
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      push_cast; field_simp [h2pi]
    simp_rw [hfun]
    have hce : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * k * x) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_neg.continuousOn_mul hce.continuousOn) (hint_pos.continuousOn_mul hce.continuousOn)]
    have hneg_int : (∫ x in (-Real.pi)..0, Complex.exp (-Complex.I * (k : ℂ) * x) * gOdd x) =
        ∫ x in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * x) * (-(g : ℝ → ℂ) x) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * x) * gOdd x) (a := 0) (b := Real.pi)
      simp only [neg_zero] at hcomp; rw [← hcomp]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
      rw [uIoc_of_le Real.pi_pos.le] at hx
      simp only [gOdd, not_lt.mpr (neg_nonpos.mpr hx.1.le), ↓reduceIte, neg_neg_iff_pos.mpr hx.1,
        neg_neg, Complex.ofReal_neg]
      congr 1; ring_nf
    have hpos_int : (∫ x in (0 : ℝ)..Real.pi, Complex.exp (-Complex.I * (k : ℂ) * x) * gOdd x) =
        ∫ x in (0 : ℝ)..Real.pi, Complex.exp (-Complex.I * (k : ℂ) * x) * (g : ℝ → ℂ) x :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
        rw [uIoc_of_le Real.pi_pos.le] at hx; simp [gOdd, hx.1])
    have hint_g1 : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * x) * -(g : ℝ → ℂ) x) volume 0 Real.pi :=
      (intervalIntegrable_l2Dirac g).neg.continuousOn_mul (by fun_prop : Continuous _).continuousOn
    have hint_g2 : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * x) * (g : ℝ → ℂ) x) volume 0 Real.pi :=
      (intervalIntegrable_l2Dirac g).continuousOn_mul (by fun_prop : Continuous _).continuousOn
    rw [hneg_int, hpos_int, ← intervalIntegral.integral_add hint_g1 hint_g2]
    have hsin_eq : (∫ x in (0 : ℝ)..Real.pi,
          (Complex.exp (Complex.I * (k : ℂ) * x) * -(g : ℝ → ℂ) x +
            Complex.exp (-Complex.I * (k : ℂ) * x) * (g : ℝ → ℂ) x)) =
        (-2 * Complex.I) *
          ∫ x in (0 : ℝ)..Real.pi, (g : ℝ → ℂ) x * Complex.sin ((k : ℂ) * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ ↦ ?_)
      rw [sin_eq_sub_exp_mul]; field_simp [Complex.I_ne_zero]; ring
    rw [hsin_eq]
    have hzero_k : (∫ x in (0 : ℝ)..Real.pi, (g : ℝ → ℂ) x * Complex.sin ((k : ℂ) * x)) = 0 := by
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hk.le)
        have hk_eq : (k : ℂ) = -(n : ℂ) := by
          have : k = -(n : ℤ) := by omega
          rw [this]; push_cast; ring
        simp_rw [hk_eq, neg_mul, Complex.sin_neg, mul_neg]
        rw [intervalIntegral.integral_neg, hg n (by omega), neg_zero]
      · simp
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk.le
        have hk_eq : (k : ℂ) = (n : ℂ) := by exact_mod_cast hn
        simp_rw [hk_eq]; exact hg n (by omega)
    rw [hzero_k, mul_zero, mul_zero]
  have hG0 : G = 0 := fourierBasis.repr.injective (by ext k; simp [hcoeff k])
  have hintG : ‖G‖ ^ 2 = ∫ t : AddCircle (2 * Real.pi),
      ‖(G : AddCircle (2 * Real.pi) → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle := by
    have hre := (RCLike.ext_iff.mp (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) G)).1
    rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) G G)] at hre
    simpa [inner_self_eq_norm_sq, ← Complex.ofReal_pow] using hre.symm
  have hcongr_circle : (∫ t : AddCircle (2 * Real.pi),
        ‖(G : AddCircle (2 * Real.pi) → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, ‖gOdd x‖ ^ 2 := by
    have h1 : (∫ t : AddCircle (2 * Real.pi),
          ‖(G : AddCircle (2 * Real.pi) → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle) =
        ∫ t : AddCircle (2 * Real.pi),
          AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun x ↦ ‖gOdd x‖ ^ 2) t
          ∂AddCircle.haarAddCircle :=
      integral_congr_ae (hmemCircle.coeFn_toLp.mono fun t ht ↦ by
        change ‖(G : AddCircle (2 * Real.pi) → ℂ) t‖ ^ 2 =
          ‖AddCircle.liftIoc (2 * Real.pi) (-Real.pi) gOdd t‖ ^ 2
        rw [ht])
    rw [h1, AddCircle.integral_haarAddCircle, smul_eq_mul,
      AddCircle.integral_liftIoc_eq_intervalIntegral,
      show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hfull_zero : ∫ x in (-Real.pi)..Real.pi, ‖gOdd x‖ ^ 2 = 0 := by
    have hL2 : ‖G‖ ^ 2 = 0 := by simp [hG0]
    exact (mul_eq_zero.mp (by linarith [hL2, hintG, hcongr_circle])).resolve_left
      (inv_ne_zero (by positivity [Real.pi_ne_zero]))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_nonpos.mpr Real.pi_pos.le)).mpr
      hmem_neg.norm.integrable_sq)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr
      hmem_pos.norm.integrable_sq)).symm
  have hpos_zero : ∫ x in (0 : ℝ)..Real.pi, ‖gOdd x‖ ^ 2 = 0 := by
    have h1 : 0 ≤ ∫ x in (-Real.pi)..0, ‖gOdd x‖ ^ 2 :=
      intervalIntegral.integral_nonneg (neg_nonpos.mpr Real.pi_pos.le) fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x in (0 : ℝ)..Real.pi, ‖gOdd x‖ ^ 2 :=
      intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ sq_nonneg _
    linarith
  have hgnorm : ‖g‖ ^ 2 = 0 := by
    rw [norm_sq_l2Dirac_eq_integral]
    refine (intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)).trans hpos_zero
    rw [uIoc_of_le Real.pi_pos.le] at hx; simp [gOdd, hx.1]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hgnorm)

private lemma eq_zero_of_forall_integral_star_mul_sin_eq_zero (g : L2Dirac)
    (hg : ∀ n : ℕ, 1 ≤ n →
      ∫ x in (0 : ℝ)..Real.pi, star ((g : ℝ → ℂ) x) * Complex.sin (n * x) = 0) :
    g = 0 := by
  have hconj : conjSwapL2 g = 0 := eq_zero_of_forall_integral_mul_sin_eq_zero _ fun n hn ↦ by
    rw [← hg n hn, ← integral_diracMeasure_eq_intervalIntegral,
      ← integral_diracMeasure_eq_intervalIntegral]
    exact integral_congr_ae ((coeFn_conjSwapL2 g).mono fun x hx ↦ by dsimp only; rw [hx])
  exact norm_eq_zero.mp (by rw [← norm_conjSwapL2, hconj, norm_zero])

/-! ### Main theorems: completeness and Theorem 1 hypotheses -/

/-- Completeness of the eigenfunction system $\{\mathbf{y}_n\}_{n \in \mathbb{N}}$
(`bvpEigenvec`) of the concrete non-selfadjoint Dirac BVP in $\mathbb{H} = L_2(0, \pi) \oplus
L_2(0, \pi)$. -/
theorem bvpEigenvec_isComplete : IsCompleteSystem bvpEigenvec := by
  rw [isCompleteSystem_iff_forall_diracInner_eq_zero]
  intro f hf
  have hPsi0 := orthogPsi_eq_zero_all (fun μ hdet ↦ orthogPsi_eq_zero_of_bvpCharDet_eq_zero hf hdet)
  have hf0 : f.ofLp 0 = 0 := eq_zero_of_forall_integral_star_mul_sin_eq_zero _ fun n hn ↦ by
    have hsin_p : (2 * Complex.I * (n : ℂ)) *
        ∫ x in (0 : ℝ)..Real.pi, star ((f.ofLp 0 : ℝ → ℂ) x) * Complex.sin (n * x) =
        orthogPsi f (n : ℂ) + orthogPsi f (-(n : ℂ)) := by
      simp only [orthogPsi, laplace0Pi, neg_mul, Complex.sin_neg, mul_neg,
        intervalIntegral.integral_neg]
      rw [← intervalIntegral.integral_const_mul]
      have hlhs : (∫ x in (0 : ℝ)..Real.pi, (2 * Complex.I * (n : ℂ)) *
            (star ((f.ofLp 0 : ℝ → ℂ) x) * Complex.sin (n * x))) =
          (n : ℂ) * ∫ x in (0 : ℝ)..Real.pi,
            (star ((f.ofLp 0 : ℝ → ℂ) x) * Complex.exp (Complex.I * n * x) -
              star ((f.ofLp 0 : ℝ → ℂ) x) * Complex.exp (Complex.I * (-(n : ℂ)) * x)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ ↦ ?_)
        rw [sin_eq_sub_exp_mul, show Complex.I * (-(n : ℂ)) * x = -Complex.I * (n * x) by ring,
          show Complex.I * (n : ℂ) * x = Complex.I * (n * x) by ring]
        field_simp [Complex.I_ne_zero]
      rw [hlhs, intervalIntegral.integral_sub
        (intervalIntegrable_star_l2Dirac_mul (by fun_prop))
        (intervalIntegrable_star_l2Dirac_mul (by fun_prop))]; ring
    rw [hPsi0 (n : ℂ), hPsi0 (-(n : ℂ)), add_zero] at hsin_p
    have hn_ne : (2 * Complex.I * (n : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp hsin_p).resolve_left hn_ne
  have hf1 : f.ofLp 1 = 0 := eq_zero_of_forall_integral_star_mul_sin_eq_zero _ fun n _ ↦ by
    have hp := hPsi0 (n : ℂ)
    have hlap0 : laplace0Pi (f.ofLp 0) Complex.I (n : ℂ) = 0 := by
      unfold laplace0Pi; rw [← integral_diracMeasure_eq_intervalIntegral]
      have hae0 : (f.ofLp 0 : ℝ → ℂ) =ᵐ[diracMeasure] 0 := hf0 ▸ Lp.coeFn_zero ℂ 2 diracMeasure
      simpa using (integral_congr_ae (hae0.mono fun x hx ↦ by simp [hx])).trans
        (integral_zero ℝ ℂ)
    rw [orthogPsi, hlap0, mul_zero, zero_add] at hp
    exact hp
  ext i : 1; fin_cases i; exacts [hf0, hf1]

/-- Verification of all hypotheses of Theorem 1 (and two-point boundary conditions `(31)`) for the
concrete non-selfadjoint Dirac BVP on $(0, \pi)$ with $P(x) = 0$, $Q(x) = -i$, and boundary
conditions $y_2(0) = 0$, $2\pi y_1(0) - y_2(\pi) = 0$. -/
theorem exists_concrete_dirac_bvp_theorem1_hypotheses :
    (IntegrableOn bvpPotP (Ioo 0 Real.pi) ∧ IntegrableOn bvpPotQ (Ioo 0 Real.pi)) ∧
      (IsCompleteSystem bvpEigenvec ∧ IsMinimalSystem bvpEigenvec) ∧
      (∀ n, IsEigenfunction bvpPotP bvpPotQ (bvpEigenval n) (bvpEigenvec n)) ∧
      (∀ n, SatisfiesTwoPointBoundaryConds bvpPotP bvpPotQ bvpBoundaryConds (bvpEigenvec n)) ∧
      IsBiorthogonalSystem bvpEigenvec bvpAdjointEigenvec ∧
      (∀ n, IsAdjointEigenfunction bvpPotP bvpPotQ (bvpEigenval n) (bvpAdjointEigenvec n)) ∧
      (∀ lam w, ¬ IsTwoPointBvpAssociatedFunction bvpPotP bvpPotQ bvpBoundaryConds lam w) ∧
      {n : ℕ | IsAssociatedFunction bvpPotP bvpPotQ (bvpEigenval n) (bvpEigenvec n)}.Finite ∧
      {n : ℕ | IsAdjointAssociatedFunction bvpPotP bvpPotQ (bvpEigenval n)
        (bvpAdjointEigenvec n)}.Finite ∧
      Filter.limsup (fun n ↦ ((|Complex.im (bvpEigenval n)| : ℝ) : EReal)) atTop = ⊤ :=
  ⟨⟨integrableOn_const (by simp), integrableOn_const (by simp)⟩,
    ⟨bvpEigenvec_isComplete, bvpEigenvec_isMinimal⟩,
    bvpEigenvec_isEigenfunction, bvpEigenvec_satisfiesBoundaryConds,
    bvpEigenvec_isBiorthogonal, bvpAdjointEigenvec_isAdjointEigenfunction,
    not_isTwoPointBvpAssociatedFunction_bvp,
    Set.eq_empty_of_forall_notMem
      (s := {n : ℕ | IsAssociatedFunction bvpPotP bvpPotQ (bvpEigenval n) (bvpEigenvec n)})
      (fun n hn ↦ hn.not_isEigenfunction (bvpEigenval n) (bvpEigenvec_isEigenfunction n)) ▸
      Set.finite_empty,
    Set.eq_empty_of_forall_notMem
      (s := {n : ℕ |
        IsAdjointAssociatedFunction bvpPotP bvpPotQ (bvpEigenval n) (bvpAdjointEigenvec n)})
      (fun n hn ↦ hn.not_isEigenfunction (star (bvpEigenval n))
        (bvpAdjointEigenvec_isAdjointEigenfunction n)) ▸ Set.finite_empty,
    bvpEigenval_limsup_im_eq_top⟩

end Papers.arxiv_2506_17102
