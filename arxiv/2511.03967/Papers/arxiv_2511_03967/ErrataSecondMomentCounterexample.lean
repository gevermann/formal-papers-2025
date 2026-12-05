module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Sean Moushegian, Vahid Tarokh,
   Taposh Banerjee, "Score-Based Quickest Change Detection and Fault Identification for
   Multi-Stream Signals", arXiv:2511.03967 (v1), https://arxiv.org/abs/2511.03967. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.GaussianHyvarinen
public import PaperLib.InformationTheory.FisherInformation.HyvarinenScore
public import Papers.arxiv_2511_03967.Defs
public import Papers.arxiv_2511_03967.ProblemFormulation
public import Papers.arxiv_2511_03967.DelayAnalysis

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2511_03967.FalseAlarm

/-!
# Second-Moment Tail Erratum Counterexample for arXiv:2511.03967v1 (Lorden Bounds)

This module constructs a concrete 1D change-point model on `EuclideanSpace ℝ (Fin 1)` with
standard normal pre-change density `stdNormalPreFamily` (`𝓝(0, 1)`) and squared-Cauchy post-change
density `cauchySqPostFamily` (`(2 / π) / (1 + x^2)^2`), verifies every standing assumption of Chen,
Moushegian, Tarokh, and Banerjee (`arXiv:2511.03967v1`) including existence of a positive SCUSUM
multiplier `λ > 0` with `E_∞[exp(λ U)] = 1`, and proves under standard Lean axioms that
`(U_j^+)^2 ∉ L¹(P_j)` (with extended integral `⊤`), falsifying both literal `(eq:E_j_sigma_j)` and
literal `(eq:lorder_excess_bound)` (`main.tex:1418-1435, 1675`) at `b = min (λ D_F(g ‖ f) / 2) 1`.

See `Papers.arxiv_2511_03967.ErrataTailCounterexamples` for the companion Lemma 1(a) erratum
disproof (Erratum 4).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_03967

section Helpers1D

private lemma continuous_coord0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

private lemma norm_sq_euclid1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]; simp [sq]

private lemma norm_euclid1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_euclid1, Real.sqrt_sq_eq_abs]

private lemma isotropicGaussianDensity_euclid1 (σ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.isotropicGaussianDensity 0 σ x =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(x 0) ^ 2 / (2 * σ ^ 2)) := by
  rw [InformationTheory.isotropicGaussianDensity_def, sub_zero, norm_sq_euclid1, Nat.cast_one,
    zpow_neg_one]

private noncomputable def euclid1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma euclid1Equiv_apply (x : EuclideanSpace ℝ (Fin 1)) : euclid1Equiv x = x 0 := by
  simp [euclid1Equiv]

private lemma measurePreserving_euclid1Equiv :
    MeasurePreserving euclid1Equiv (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma volume_ray_euclid1 (R : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) {x | R ≤ x 0} = ⊤ := by
  rw [show ({x : EuclideanSpace ℝ (Fin 1) | R ≤ x 0}) = euclid1Equiv ⁻¹' Set.Ici R from by
      ext x; simp [euclid1Equiv_apply],
    measurePreserving_euclid1Equiv.measure_preimage measurableSet_Ici.nullMeasurableSet,
    Real.volume_Ici]

private lemma tendsto_inv_one_add_abs_cocompact :
    Tendsto (fun t : ℝ ↦ (1 + |t|)⁻¹) (cocompact ℝ) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left zero_le_one) tendsto_norm_cocompact_atTop)

private lemma tendsto_inv_one_add_abs_coord0_cocompact :
    Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 + |x 0|)⁻¹) (cocompact _) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left zero_le_one)
    (by simpa only [← norm_euclid1] using tendsto_norm_cocompact_atTop))

private lemma tendsto_exp_neg_div_cocompact {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(x 0) ^ 2 / c)) (cocompact _) (𝓝 0) := by
  have hn : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) (cocompact _) atTop := by
    simpa only [← norm_euclid1] using tendsto_norm_cocompact_atTop
  have hsq : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 / c) (cocompact _) atTop :=
    ((hn.atTop_mul_atTop₀ hn).const_mul_atTop (inv_pos.mpr hc)).congr fun x ↦ by
      rw [← sq, sq_abs, div_eq_inv_mul]
  exact Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp hsq).congr fun x ↦ by
    simp [neg_div])

private noncomputable def proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0

private lemma fderiv_comp_coord0 {φ φ' : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x (InformationTheory.coordVec 0) =
      φ' (x 0) := by
  have hd := (hφ (x 0)).comp_hasFDerivAt x proj0.hasFDerivAt
  rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) = φ ∘ ⇑proj0 from rfl, hd.fderiv]
  simp [proj0, InformationTheory.coordVec_apply]

private lemma hasDerivAt_log_of_mul {p1 dp1 : ℝ → ℝ} (hp_pos : ∀ t, 0 < p1 t)
    (hp_deriv : ∀ t, HasDerivAt p1 (dp1 t * p1 t) t) (t : ℝ) :
    HasDerivAt (fun u ↦ Real.log (p1 u)) (dp1 t) t :=
  ((hp_deriv t).log (hp_pos t).ne').congr_deriv (mul_div_cancel_right₀ (dp1 t) (hp_pos t).ne')

private lemma gradLogDensity_of_coord0 {q : EuclideanSpace ℝ (Fin 1) → ℝ} {q1 dq1 : ℝ → ℝ}
    (hq_eq : ∀ x, q x = q1 (x 0)) (hq_pos : ∀ t, 0 < q1 t)
    (hq_deriv : ∀ t, HasDerivAt q1 (dq1 t * q1 t) t) (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.gradLogDensity q x = dq1 (x 0) • InformationTheory.coordVec 0 := by
  ext k; obtain rfl : k = 0 := Subsingleton.elim k 0
  rw [InformationTheory.gradLogDensity_apply, show (fun y ↦ Real.log (q y)) = fun y ↦
      Real.log (q1 (y 0)) from funext fun y ↦ by rw [hq_eq],
    fderiv_comp_coord0 (hasDerivAt_log_of_mul hq_pos hq_deriv) x]
  simp [InformationTheory.coordVec_apply]

private lemma hyvarinenScore_of_coord0 {q : EuclideanSpace ℝ (Fin 1) → ℝ} {q1 dq1 dq2 : ℝ → ℝ}
    (hq_eq : ∀ x, q x = q1 (x 0)) (hq_pos : ∀ t, 0 < q1 t)
    (hq_deriv : ∀ t, HasDerivAt q1 (dq1 t * q1 t) t)
    (hdq1 : ∀ t, HasDerivAt dq1 (dq2 t) t) (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.hyvarinenScore q x = (1 / 2 : ℝ) * (dq1 (x 0)) ^ 2 + dq2 (x 0) := by
  have hlog := hasDerivAt_log_of_mul hq_pos hq_deriv
  have hlap : InformationTheory.laplacianLogDensity q x = dq2 (x 0) := by
    rw [InformationTheory.laplacianLogDensity_def, Fin.sum_univ_one,
      show (fun y : EuclideanSpace ℝ (Fin 1) ↦ fderiv ℝ (fun z ↦ Real.log (q z)) y
        (InformationTheory.coordVec 0)) = fun y ↦ dq1 (y 0) from funext fun y ↦ by
        rw [show (fun z ↦ Real.log (q z)) = fun z ↦ Real.log (q1 (z 0)) from
          funext fun z ↦ by rw [hq_eq], fderiv_comp_coord0 hlog y]]
    exact fderiv_comp_coord0 hdq1 x
  rw [InformationTheory.hyvarinenScore_def, gradLogDensity_of_coord0 hq_eq hq_pos hq_deriv x,
    hlap, norm_smul, Real.norm_eq_abs, InformationTheory.norm_coordVec, mul_one, sq_abs]

private lemma hasHyvarinenRegularity_of_coord0
    {p q : EuclideanSpace ℝ (Fin 1) → ℝ} {p1 dp1 q1 dq1 dq2 : ℝ → ℝ}
    (hp_eq : ∀ x, p x = p1 (x 0)) (hq_eq : ∀ x, q x = q1 (x 0))
    (hp_pos : ∀ t, 0 < p1 t) (hq_pos : ∀ t, 0 < q1 t) (hp_c2 : ContDiff ℝ 2 p1)
    (hq_diff : Differentiable ℝ q1) (hp_deriv : ∀ t, HasDerivAt p1 (dp1 t * p1 t) t)
    (hq_deriv : ∀ t, HasDerivAt q1 (dq1 t * q1 t) t) (hdq1 : ∀ t, HasDerivAt dq1 (dq2 t) t)
    (hint_dp : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (dp1 (x 0)) ^ 2 * p1 (x 0)))
    (hint_dq : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (dq1 (x 0)) ^ 2 * p1 (x 0)))
    (hint_lap : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ dq2 (x 0) * p1 (x 0)))
    (hint_flux : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (dp1 (x 0) * dq1 (x 0) + dq2 (x 0)) * p1 (x 0)))
    (htend : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ |p1 (x 0) * dq1 (x 0)|)
      (cocompact _) (𝓝 0)) : InformationTheory.HasHyvarinenRegularity p q where
  pos_p x := hp_eq x ▸ hp_pos (x 0)
  pos_q x := hq_eq x ▸ hq_pos (x 0)
  contDiff_p := (show p = fun x ↦ p1 (proj0 x) from funext hp_eq) ▸ hp_c2.comp proj0.contDiff
  differentiable_q :=
    (show q = fun x ↦ q1 (proj0 x) from funext hq_eq) ▸ hq_diff.comp proj0.differentiable
  differentiable_gradLog_q := by
    rw [show InformationTheory.gradLogDensity q = fun x ↦
        dq1 (proj0 x) • InformationTheory.coordVec 0 from
      funext (gradLogDensity_of_coord0 hq_eq hq_pos hq_deriv)]
    exact (Differentiable.comp (fun t ↦ (hdq1 t).differentiableAt) proj0.differentiable).smul
      (differentiable_const _)
  integrable_sqNorm_gradLog_p := by
    have h : ∀ x, ‖InformationTheory.gradLogDensity p x‖ ^ 2 * p x =
        (dp1 (x 0)) ^ 2 * p1 (x 0) := fun x ↦ by
      rw [gradLogDensity_of_coord0 hp_eq hp_pos hp_deriv x, norm_smul, Real.norm_eq_abs,
        InformationTheory.norm_coordVec, mul_one, sq_abs, hp_eq]
    simpa only [h] using hint_dp
  integrable_sqNorm_gradLog_q := by
    have h : ∀ x, ‖InformationTheory.gradLogDensity q x‖ ^ 2 * p x =
        (dq1 (x 0)) ^ 2 * p1 (x 0) := fun x ↦ by
      rw [gradLogDensity_of_coord0 hq_eq hq_pos hq_deriv x, norm_smul, Real.norm_eq_abs,
        InformationTheory.norm_coordVec, mul_one, sq_abs, hp_eq]
    simpa only [h] using hint_dq
  integrable_laplacianLog_q := by
    have hlog := hasDerivAt_log_of_mul hq_pos hq_deriv
    have h : ∀ x, InformationTheory.laplacianLogDensity q x * p x = dq2 (x 0) * p1 (x 0) :=
      fun x ↦ by
        rw [InformationTheory.laplacianLogDensity_def, Fin.sum_univ_one,
          show (fun y : EuclideanSpace ℝ (Fin 1) ↦ fderiv ℝ (fun z ↦ Real.log (q z)) y
            (InformationTheory.coordVec 0)) = fun y ↦ dq1 (y 0) from funext fun y ↦ by
            rw [show (fun z ↦ Real.log (q z)) = fun z ↦ Real.log (q1 (z 0)) from
              funext fun z ↦ by rw [hq_eq], fderiv_comp_coord0 hlog y],
          fderiv_comp_coord0 hdq1 x, hp_eq]
    simpa only [h] using hint_lap
  integrable_fluxDeriv k := by
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have hlog := hasDerivAt_log_of_mul hq_pos hq_deriv
    have hprod : ∀ t, HasDerivAt (fun u ↦ p1 u * dq1 u) ((dp1 t * dq1 t + dq2 t) * p1 t) t :=
      fun t ↦ ((hp_deriv t).mul (hdq1 t)).congr_deriv (by ring)
    have h : ∀ x : EuclideanSpace ℝ (Fin 1),
        fderiv ℝ (fun y ↦ p y * fderiv ℝ (fun z ↦ Real.log (q z)) y
          (InformationTheory.coordVec 0)) x (InformationTheory.coordVec 0) =
          (dp1 (x 0) * dq1 (x 0) + dq2 (x 0)) * p1 (x 0) := fun x ↦ by
      rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ p y * fderiv ℝ (fun z ↦ Real.log (q z)) y
            (InformationTheory.coordVec 0)) = fun y ↦ (fun u ↦ p1 u * dq1 u) (y 0) from
          funext fun y ↦ by
            rw [hp_eq, show (fun z ↦ Real.log (q z)) = fun z ↦ Real.log (q1 (z 0)) from
              funext fun z ↦ by rw [hq_eq], fderiv_comp_coord0 hlog y],
        fderiv_comp_coord0 hprod x]
    simpa only [h] using hint_flux
  tendsto_boundaryFlux := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h : ∀ x : EuclideanSpace ℝ (Fin 1),
        ‖p x • InformationTheory.gradLogDensity q x‖ = |p1 (x 0) * dq1 (x 0)| := fun x ↦ by
      rw [hp_eq, gradLogDensity_of_coord0 hq_eq hq_pos hq_deriv x, smul_smul, norm_smul,
        Real.norm_eq_abs, InformationTheory.norm_coordVec, mul_one]
    simpa only [h] using htend

private lemma fisherDivergence_pos_of_open {p q : EuclideanSpace ℝ (Fin 1) → ℝ}
    {p1 dp1 : ℝ → ℝ} (hreg : InformationTheory.HasHyvarinenRegularity p q)
    (hp_eq : ∀ x, p x = p1 (x 0)) (hp_pos : ∀ t, 0 < p1 t)
    (hp_deriv : ∀ t, HasDerivAt p1 (dp1 t * p1 t) t) (hdp1 : Continuous dp1)
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hneq : ∀ x ∈ U,
      InformationTheory.gradLogDensity p x ≠ InformationTheory.gradLogDensity q x) :
    0 < InformationTheory.fisherDivergence p q := by
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    (1 / 2 : ℝ) * ‖InformationTheory.gradLogDensity p x -
      InformationTheory.gradLogDensity q x‖ ^ 2 * p x
  have hlogp_cont : Continuous (InformationTheory.gradLogDensity p) := by
    rw [show InformationTheory.gradLogDensity p =
        fun x ↦ dp1 (x 0) • InformationTheory.coordVec 0 from
      funext (gradLogDensity_of_coord0 hp_eq hp_pos hp_deriv)]
    exact (hdp1.comp continuous_coord0).smul continuous_const
  have hφ_cont : Continuous φ :=
    (continuous_const.mul ((hlogp_cont.sub hreg.differentiable_gradLog_q.continuous).norm.pow
      2)).mul hreg.contDiff_p.continuous
  have hφ_int : Integrable φ := by
    refine (hreg.integrable_sqNorm_gradLog_p.add hreg.integrable_sqNorm_gradLog_q).mono
      hφ_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hp_nn : 0 ≤ p x := (hreg.pos_p x).le
    have h2 : ‖InformationTheory.gradLogDensity p x - InformationTheory.gradLogDensity q x‖ ^ 2 ≤
        2 * (‖InformationTheory.gradLogDensity p x‖ ^ 2 +
          ‖InformationTheory.gradLogDensity q x‖ ^ 2) := by
      have htri := norm_sub_le (InformationTheory.gradLogDensity p x)
        (InformationTheory.gradLogDensity q x)
      nlinarith [sq_nonneg (‖InformationTheory.gradLogDensity p x‖ -
        ‖InformationTheory.gradLogDensity q x‖), norm_nonneg (InformationTheory.gradLogDensity p x -
        InformationTheory.gradLogDensity q x)]
    dsimp only [φ, Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hp_nn),
      Real.norm_of_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hp_nn)
        (mul_nonneg (sq_nonneg _) hp_nn))]
    nlinarith [mul_le_mul_of_nonneg_right h2 hp_nn]
  have hsub : U ⊆ Function.support φ := fun x hx ↦ by
    simp only [Function.mem_support, φ, ne_eq, mul_eq_zero, one_div, inv_eq_zero,
      OfNat.ofNat_ne_zero, false_or, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
    rintro (h | h) <;> [exact hneq x hx h; exact (hreg.pos_p x).ne' h]
  rw [InformationTheory.fisherDivergence_def, integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x ↦ mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (hreg.pos_p x).le) hφ_int]
  exact lt_of_lt_of_le (hU_open.measure_pos volume hU_ne) (measure_mono hsub)

private noncomputable def stdNormal1 (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)

private lemma stdNormal1_pos (t : ℝ) : 0 < stdNormal1 t := by
  dsimp [stdNormal1]; positivity [Real.pi_pos]

private lemma stdNormal_eq_stdNormal1 (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.isotropicGaussianDensity 0 1 x = stdNormal1 (x 0) := by
  rw [isotropicGaussianDensity_euclid1, stdNormal1, mul_one, one_pow, mul_one]

private lemma hasDerivAt_stdNormal1 (t : ℝ) : HasDerivAt stdNormal1 ((-t) * stdNormal1 t) t := by
  refine ((((hasDerivAt_id t).pow 2).neg.div_const 2).exp.const_mul
    (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv ?_
  dsimp only [stdNormal1]; simp; ring

private lemma contDiff_stdNormal1 : ContDiff ℝ 2 stdNormal1 :=
  contDiff_const.mul (Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2))

private lemma abs_pow_mul_stdNormal1_le {k : ℕ} (hk : k ≤ 2) (t : ℝ) :
    |t| ^ k * stdNormal1 t ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 4 * Real.exp (-t ^ 2 / 8) := by
  have hpow : |t| ^ k ≤ 1 + t ^ 2 := by
    rcases le_or_gt |t| 1 with h | h
    · exact (pow_le_one₀ (abs_nonneg t) h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h.le hk).trans
        (by rw [sq_abs]; exact le_add_of_nonneg_left zero_le_one)
  have h1t2 : 1 + t ^ 2 ≤ 4 * Real.exp ((3 / 8 : ℝ) * t ^ 2) := by
    nlinarith [Real.add_one_le_exp ((3 / 8 : ℝ) * t ^ 2), sq_nonneg t]
  have hexp : Real.exp ((3 / 8 : ℝ) * t ^ 2) * Real.exp (-t ^ 2 / 2) = Real.exp (-t ^ 2 / 8) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |t| ^ k * stdNormal1 t
      ≤ (4 * Real.exp ((3 / 8 : ℝ) * t ^ 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right (hpow.trans h1t2) (stdNormal1_pos t).le
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * 4 * Real.exp (-t ^ 2 / 8) := by rw [← hexp]; ring

private lemma integrable_abs_pow_mul_stdNormal1 {k : ℕ} (hk : k ≤ 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0| ^ k * stdNormal1 (x 0)) := by
  let M : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * 4 * (Real.sqrt (2 * Real.pi) * 2)
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0| ^ k * stdNormal1 (x 0)) :=
    ((continuous_abs.comp continuous_coord0).pow k).measurable.mul
      (contDiff_stdNormal1.continuous.comp continuous_coord0).measurable
  refine ((InformationTheory.integrable_isotropicGaussianDensity (by norm_num : (0 : ℝ) < 2)
    0).const_mul M).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (stdNormal1_pos _).le),
    isotropicGaussianDensity_euclid1]
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne'
  refine (abs_pow_mul_stdNormal1_le hk (x 0)).trans_eq ?_
  dsimp [M]; field_simp [hsqrt]; ring_nf

private lemma integrable_mul_stdNormal1_deg2 {φ : ℝ → ℝ} {C : ℝ}
    (hb : ∀ t, |φ t| ≤ C * (1 + t ^ 2)) (hφ : Continuous φ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0) * stdNormal1 (x 0)) := by
  refine (((integrable_abs_pow_mul_stdNormal1 (by decide : 0 ≤ 2)).add
    (integrable_abs_pow_mul_stdNormal1 (by decide : 2 ≤ 2))).const_mul C).mono'
    ((hφ.comp continuous_coord0).mul
      (contDiff_stdNormal1.continuous.comp continuous_coord0)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (stdNormal1_pos _).le]
  calc |φ (x 0)| * stdNormal1 (x 0) ≤ C * (1 + (x 0) ^ 2) * stdNormal1 (x 0) :=
        mul_le_mul_of_nonneg_right (hb _) (stdNormal1_pos _).le
    _ = C * ((fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0| ^ 0 * stdNormal1 (y 0)) +
          fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0| ^ 2 * stdNormal1 (y 0)) x := by
        simp only [Pi.add_apply, pow_zero, one_mul, sq_abs]; ring

end Helpers1D

/-! ### Erratum 5 (`main.tex:1418-1435`, `1675`): Lorden Bounds Without `U_j^+ ∈ L²(P_j)` -/

section Erratum5

/-- Single-channel standard normal pre-change density family `𝓝(0, 1)`. -/
noncomputable def stdNormalPreFamily : Unit → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ ↦ InformationTheory.isotropicGaussianDensity 0 1
/-- Definitional formula for `stdNormalPreFamily`. -/
theorem stdNormalPreFamily_def :
    stdNormalPreFamily = fun _ ↦ InformationTheory.isotropicGaussianDensity 0 1 := by rfl
/-- Pointwise evaluation of `stdNormalPreFamily`. -/
@[simp] theorem stdNormalPreFamily_apply (i : Unit) (x : EuclideanSpace ℝ (Fin 1)) :
    stdNormalPreFamily i x = InformationTheory.isotropicGaussianDensity 0 1 x := by rfl

/-- Normalized squared-Cauchy probability density `(2 / π) / (1 + (x 0)^2)^2`. -/
noncomputable def cauchySqDensity (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (2 / Real.pi) / (1 + (x 0) ^ 2) ^ 2
/-- Definitional formula for `cauchySqDensity`. -/
theorem cauchySqDensity_def :
    cauchySqDensity = fun x : EuclideanSpace ℝ (Fin 1) ↦ (2 / Real.pi) / (1 + (x 0) ^ 2) ^ 2 := by
  rfl
/-- Pointwise evaluation of `cauchySqDensity`. -/
@[simp] theorem cauchySqDensity_apply (x : EuclideanSpace ℝ (Fin 1)) :
    cauchySqDensity x = (2 / Real.pi) / (1 + (x 0) ^ 2) ^ 2 := by rfl

/-- Single-channel squared-Cauchy post-change density family. -/
noncomputable def cauchySqPostFamily : Unit → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ ↦ cauchySqDensity
/-- Definitional formula for `cauchySqPostFamily`. -/
theorem cauchySqPostFamily_def : cauchySqPostFamily = fun _ ↦ cauchySqDensity := by rfl
/-- Pointwise evaluation of `cauchySqPostFamily`. -/
@[simp] theorem cauchySqPostFamily_apply (i : Unit) (x : EuclideanSpace ℝ (Fin 1)) :
    cauchySqPostFamily i x = cauchySqDensity x := by rfl

private noncomputable def cauchySq1 (t : ℝ) : ℝ := (2 / Real.pi) / (1 + t ^ 2) ^ 2
private noncomputable def dq1Cauchy (t : ℝ) : ℝ := -4 * t / (1 + t ^ 2)
private noncomputable def dq2Cauchy (t : ℝ) : ℝ := (4 * t ^ 2 - 4) / (1 + t ^ 2) ^ 2
private lemma cauchySq1_pos (t : ℝ) : 0 < cauchySq1 t := by
  dsimp [cauchySq1]; positivity [Real.pi_pos]
private lemma cauchySqPost_eq_cauchySq1 (x : EuclideanSpace ℝ (Fin 1)) :
    cauchySqPostFamily () x = cauchySq1 (x 0) := rfl

private lemma continuous_dq1Cauchy : Continuous dq1Cauchy :=
  (continuous_const.mul continuous_id).div (continuous_const.add (continuous_pow 2))
    fun t ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2)

private lemma continuous_dq2Cauchy : Continuous dq2Cauchy :=
  ((continuous_const.mul (continuous_pow 2)).sub continuous_const).div
    ((continuous_const.add (continuous_pow 2)).pow 2)
    fun t ↦ ne_of_gt (by positivity : (0 : ℝ) < (1 + t ^ 2) ^ 2)

private lemma hasDerivAt_cauchySq1 (t : ℝ) :
    HasDerivAt cauchySq1 (dq1Cauchy t * cauchySq1 t) t := by
  have hden := ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)).pow 2
  refine ((hasDerivAt_const t (2 / Real.pi)).div hden
    (ne_of_gt (by positivity : (0 : ℝ) < (1 + t ^ 2) ^ 2))).congr_deriv ?_
  dsimp only [cauchySq1, dq1Cauchy]
  have hpos : (1 + t ^ 2) ≠ 0 := (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  simp; field_simp [hpos]; ring

private lemma contDiff_cauchySq1 : ContDiff ℝ 2 cauchySq1 :=
  contDiff_const.div ((contDiff_const.add (contDiff_id.pow 2)).pow 2)
    (fun t ↦ (by positivity : (0 : ℝ) < (1 + t ^ 2) ^ 2).ne')

private lemma hasDerivAt_dq1Cauchy (t : ℝ) : HasDerivAt dq1Cauchy (dq2Cauchy t) t := by
  have hnum := (hasDerivAt_id t).const_mul (-4 : ℝ)
  have hden := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)
  refine (hnum.div hden (ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2))).congr_deriv ?_
  dsimp only [dq1Cauchy, dq2Cauchy]
  have hpos : (1 + t ^ 2) ≠ 0 := (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  simp; field_simp [hpos]; ring

private lemma abs_dq1Cauchy_le_two (t : ℝ) : |dq1Cauchy t| ≤ 2 := by
  have h1 : 4 * |t| ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  rw [dq1Cauchy, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2),
    div_le_iff₀ (by positivity)]
  simpa using h1

private lemma sq_dq1Cauchy_le_four (t : ℝ) : dq1Cauchy t ^ 2 ≤ 4 := by
  nlinarith [sq_abs (dq1Cauchy t), abs_nonneg (dq1Cauchy t), abs_dq1Cauchy_le_two t]

private lemma abs_dq2Cauchy_le_four (t : ℝ) : |dq2Cauchy t| ≤ 4 := by
  have hpos : (0 : ℝ) < (1 + t ^ 2) ^ 2 := by positivity
  rw [dq2Cauchy, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_le]
  constructor <;> nlinarith [sq_nonneg t]

private lemma integrable_inv_one_add_sq_euclid1 :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 + (x 0) ^ 2)⁻¹) := by
  have h := (measurePreserving_euclid1Equiv.integrable_comp_emb
    euclid1Equiv.measurableEmbedding).mpr integrable_inv_one_add_sq
  simpa only [Function.comp_def, euclid1Equiv_apply] using h

private lemma integrable_mul_cauchySq1_of_bound {φ : ℝ → ℝ} {C : ℝ}
    (hbdd : ∀ t, |φ t| ≤ C) (hφ : Continuous φ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0) * cauchySq1 (x 0)) := by
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ cauchySq1 (x 0)) := by
    refine (integrable_inv_one_add_sq_euclid1.const_mul (2 / Real.pi)).mono'
      (contDiff_cauchySq1.continuous.comp continuous_coord0).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (cauchySq1_pos _).le, cauchySq1]
    calc (2 / Real.pi) / (1 + (x 0) ^ 2) ^ 2 ≤ (2 / Real.pi) / (1 + (x 0) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) (by positivity)
            (by nlinarith [sq_nonneg (x 0)])
      _ = (2 / Real.pi) * (1 + (x 0) ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hmeas :=
    (hφ.comp continuous_coord0).mul (contDiff_cauchySq1.continuous.comp continuous_coord0)
  refine (h1.const_mul C).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (cauchySq1_pos _).le]
  exact mul_le_mul_of_nonneg_right (hbdd _) (cauchySq1_pos _).le

private lemma integrable_sq_mul_cauchySq1 :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 * cauchySq1 (x 0)) := by
  have hmeas := (continuous_coord0.pow 2).mul (contDiff_cauchySq1.continuous.comp continuous_coord0)
  refine (integrable_inv_one_add_sq_euclid1.const_mul (2 / Real.pi)).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (cauchySq1_pos _).le), cauchySq1]
  have hpos : (0 : ℝ) < 1 + (x 0) ^ 2 := by positivity
  calc (x 0) ^ 2 * ((2 / Real.pi) / (1 + (x 0) ^ 2) ^ 2)
      ≤ (1 + (x 0) ^ 2) * ((2 / Real.pi) / (1 + (x 0) ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity [Real.pi_pos])
    _ = (2 / Real.pi) * (1 + (x 0) ^ 2)⁻¹ := by field_simp [hpos.ne']

/-- The squared-Cauchy density `cauchySqDensity` integrates to `1` over `EuclideanSpace ℝ (Fin 1)`.
-/
theorem integral_cauchySqDensity : ∫ x : EuclideanSpace ℝ (Fin 1), cauchySqDensity x = 1 := by
  let F : ℝ → ℝ := fun t ↦ t / (2 * (1 + t ^ 2)) + (1 / 2) * Real.arctan t
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (1 / (1 + t ^ 2) ^ 2) t := fun t ↦ by
    have hden := ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)).const_mul 2
    refine (((hasDerivAt_id t).div hden
      (ne_of_gt (by positivity : (0 : ℝ) < 2 * (1 + t ^ 2)))).add
      ((Real.hasDerivAt_arctan t).const_mul (1 / 2 : ℝ))).congr_deriv ?_
    have hpos : (1 + t ^ 2) ≠ 0 := (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
    simp; field_simp [hpos]; ring
  have hbase_int : Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2) ^ 2) := by
    refine integrable_inv_one_add_sq.mono'
      ((continuous_const.div ((continuous_const.add (continuous_pow 2)).pow 2)
        fun t ↦ ne_of_gt (by positivity : (0 : ℝ) < (1 + t ^ 2) ^ 2)).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (one_div_le_one_div_of_le (by positivity)
      (by nlinarith [sq_nonneg t] : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ 2)).trans_eq (one_div _)
  have hterm1 : Tendsto (fun t : ℝ ↦ t / (2 * (1 + t ^ 2))) (cocompact ℝ) (𝓝 0) := by
    refine squeeze_zero_norm (fun t ↦ ?_) tendsto_inv_one_add_abs_cocompact
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 + t ^ 2)),
      ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith [sq_nonneg (|t| - 1 / 2), sq_abs t]
  have hbot : Tendsto F atBot (𝓝 (-(Real.pi / 4))) := by
    convert (hterm1.mono_left atBot_le_cocompact).add
      ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_mul (1 / 2 : ℝ)) using 2
    ring
  have htop : Tendsto F atTop (𝓝 (Real.pi / 4)) := by
    convert (hterm1.mono_left atTop_le_cocompact).add
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul (1 / 2 : ℝ)) using 2
    ring
  have hint1 : ∫ t : ℝ, 1 / (1 + t ^ 2) ^ 2 = Real.pi / 2 := by
    rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hF_deriv hbase_int hbot htop]; ring
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ cauchySqDensity x) =
      fun x ↦ (2 / Real.pi) * (1 / (1 + (euclid1Equiv x) ^ 2) ^ 2) := by
    ext x; rw [cauchySqDensity_apply, euclid1Equiv_apply]; ring
  rw [heq, integral_const_mul, measurePreserving_euclid1Equiv.integral_comp'
    (fun t : ℝ ↦ 1 / (1 + t ^ 2) ^ 2), hint1]
  field_simp [Real.pi_pos.ne']

/-- The normal/squared-Cauchy pair `(stdNormalPreFamily, cauchySqPostFamily)` realizes
`IsChangePointFamily`. -/
theorem isChangePointFamily_cauchySq :
    IsChangePointFamily stdNormalPreFamily cauchySqPostFamily canonicalObs
      (canonicalPreChangeMeasure stdNormalPreFamily)
      (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) :=
  isChangePointFamily_canonical
    (fun _ ↦ (InformationTheory.contDiff_isotropicGaussianDensity zero_lt_one 0
      (n := 0)).continuous.measurable)
    (fun _ x ↦ InformationTheory.isotropicGaussianDensity_nonneg zero_lt_one 0 x)
    (fun _ ↦ InformationTheory.integral_isotropicGaussianDensity zero_lt_one 0)
    (fun _ ↦ (contDiff_cauchySq1.continuous.comp continuous_coord0).measurable)
    (fun _ x ↦ (cauchySq1_pos (x 0)).le) (fun _ ↦ integral_cauchySqDensity)

/-- Hyvärinen regularity holds for `(stdNormalPreFamily (), stdNormalPreFamily ())`. -/
theorem hasHyvarinenRegularity_cauchySq_ff :
    InformationTheory.HasHyvarinenRegularity (stdNormalPreFamily ()) (stdNormalPreFamily ()) :=
  InformationTheory.hasHyvarinenRegularity_isotropicGaussianDensity zero_lt_one zero_lt_one 0 0

/-- Hyvärinen regularity holds for `(stdNormalPreFamily (), cauchySqPostFamily ())`. -/
theorem hasHyvarinenRegularity_cauchySq_fg :
    InformationTheory.HasHyvarinenRegularity (stdNormalPreFamily ()) (cauchySqPostFamily ()) := by
  refine hasHyvarinenRegularity_of_coord0 stdNormal_eq_stdNormal1 cauchySqPost_eq_cauchySq1
    stdNormal1_pos cauchySq1_pos contDiff_stdNormal1 (contDiff_cauchySq1.differentiable (by decide))
    hasDerivAt_stdNormal1 hasDerivAt_cauchySq1 hasDerivAt_dq1Cauchy
    (integrable_mul_stdNormal1_deg2 (φ := fun t : ℝ ↦ (-t) ^ 2) (C := 1) (fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _), neg_sq, one_mul]; exact le_add_of_nonneg_left zero_le_one)
      (by fun_prop))
    (integrable_mul_stdNormal1_deg2 (φ := fun t : ℝ ↦ dq1Cauchy t ^ 2) (C := 4)
      (fun t ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        linarith [sq_dq1Cauchy_le_four t, sq_nonneg t]) (continuous_dq1Cauchy.pow 2))
    (integrable_mul_stdNormal1_deg2 (φ := dq2Cauchy) (C := 4) (fun t ↦
      (abs_dq2Cauchy_le_four t).trans (by linarith [sq_nonneg t])) continuous_dq2Cauchy)
    (integrable_mul_stdNormal1_deg2 (φ := fun t : ℝ ↦ (-t) * dq1Cauchy t + dq2Cauchy t) (C := 6)
      (fun t ↦ by
        have h1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1 / 2), sq_abs t]
        have hmul : |(-t) * dq1Cauchy t| ≤ 2 * |t| := by
          rw [abs_mul, abs_neg]
          simpa [mul_comm] using mul_le_mul_of_nonneg_left (abs_dq1Cauchy_le_two t) (abs_nonneg t)
        linarith [abs_add_le ((-t) * dq1Cauchy t) (dq2Cauchy t), abs_dq2Cauchy_le_four t,
          sq_nonneg t])
      ((continuous_id.neg.mul continuous_dq1Cauchy).add continuous_dq2Cauchy))
    (by
      have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦
          2 * ((Real.sqrt (2 * Real.pi))⁻¹ * 4 * Real.exp (-(x 0) ^ 2 / 8)))
          (cocompact _) (𝓝 0) := by
        simpa only [mul_assoc, mul_zero] using
          (tendsto_exp_neg_div_cocompact (by norm_num : (0 : ℝ) < 8)).const_mul
            (2 * ((Real.sqrt (2 * Real.pi))⁻¹ * 4))
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun x ↦ ?_) hlim
      rw [abs_mul, abs_of_pos (stdNormal1_pos _), mul_comm (2 : ℝ)]
      have h2 := abs_pow_mul_stdNormal1_le (by decide : 0 ≤ 2) (x 0)
      rw [pow_zero, one_mul] at h2
      exact (mul_le_mul_of_nonneg_left (abs_dq1Cauchy_le_two _) (stdNormal1_pos _).le).trans
        (by nlinarith))

/-- Hyvärinen regularity holds for `(cauchySqPostFamily (), stdNormalPreFamily ())`. -/
theorem hasHyvarinenRegularity_cauchySq_gf :
    InformationTheory.HasHyvarinenRegularity (cauchySqPostFamily ()) (stdNormalPreFamily ()) := by
  refine hasHyvarinenRegularity_of_coord0 cauchySqPost_eq_cauchySq1 stdNormal_eq_stdNormal1
    cauchySq1_pos stdNormal1_pos contDiff_cauchySq1 (contDiff_stdNormal1.differentiable (by decide))
    hasDerivAt_cauchySq1 hasDerivAt_stdNormal1
    (fun t ↦ ((hasDerivAt_id t).neg : HasDerivAt (fun u : ℝ ↦ -u) (-1) t))
    (integrable_mul_cauchySq1_of_bound (φ := fun t : ℝ ↦ dq1Cauchy t ^ 2) (C := 4) (fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_dq1Cauchy_le_four t) (continuous_dq1Cauchy.pow 2))
    (integrable_sq_mul_cauchySq1.congr (Eventually.of_forall fun x ↦ by dsimp only; rw [neg_sq]))
    (integrable_mul_cauchySq1_of_bound (φ := fun _ : ℝ ↦ (-1 : ℝ)) (C := 1) (fun _ ↦ by norm_num)
      continuous_const)
    (integrable_mul_cauchySq1_of_bound (φ := fun t : ℝ ↦ dq1Cauchy t * -t + -1) (C := 4)
      (fun t ↦ by
        have h4le : 4 * t ^ 2 / (1 + t ^ 2) ≤ 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
        have h0 : 0 ≤ 4 * t ^ 2 / (1 + t ^ 2) := by positivity
        rw [show dq1Cauchy t * -t + -1 = 4 * t ^ 2 / (1 + t ^ 2) - 1 from by
          dsimp [dq1Cauchy]; ring, abs_le]; constructor <;> linarith)
      ((continuous_dq1Cauchy.mul continuous_id.neg).add continuous_const))
    (by
      have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ (4 / Real.pi) * (1 + |x 0|)⁻¹)
          (cocompact _) (𝓝 0) := by
        simpa using tendsto_inv_one_add_abs_coord0_cocompact.const_mul (4 / Real.pi)
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun x ↦ ?_) hlim
      rw [abs_mul, abs_of_pos (cauchySq1_pos _), abs_neg, cauchySq1]
      have hpos1 : (0 : ℝ) < 1 + (x 0) ^ 2 := by positivity
      have hinv : |x 0| / (1 + (x 0) ^ 2) ≤ 2 / (1 + |x 0|) := by
        rw [div_le_div_iff₀ hpos1 (by positivity)]
        nlinarith [sq_nonneg (|x 0| - 1 / 2), sq_abs (x 0)]
      calc (2 / Real.pi) / (1 + (x 0) ^ 2) ^ 2 * |x 0|
          ≤ (2 / Real.pi) / (1 + (x 0) ^ 2) * |x 0| :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity [Real.pi_pos])
              hpos1 (by nlinarith [sq_nonneg (x 0)])) (abs_nonneg _)
        _ = (2 / Real.pi) * (|x 0| / (1 + (x 0) ^ 2)) := by ring
        _ ≤ (2 / Real.pi) * (2 / (1 + |x 0|)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity [Real.pi_pos])
        _ = (4 / Real.pi) * (1 + |x 0|)⁻¹ := by ring)

/-- Hyvärinen regularity holds for `(cauchySqPostFamily (), cauchySqPostFamily ())`. -/
theorem hasHyvarinenRegularity_cauchySq_gg :
    InformationTheory.HasHyvarinenRegularity (cauchySqPostFamily ()) (cauchySqPostFamily ()) := by
  refine hasHyvarinenRegularity_of_coord0 cauchySqPost_eq_cauchySq1 cauchySqPost_eq_cauchySq1
    cauchySq1_pos cauchySq1_pos contDiff_cauchySq1 (contDiff_cauchySq1.differentiable (by decide))
    hasDerivAt_cauchySq1 hasDerivAt_cauchySq1 hasDerivAt_dq1Cauchy
    (integrable_mul_cauchySq1_of_bound (C := 4) (fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_dq1Cauchy_le_four t) (continuous_dq1Cauchy.pow 2))
    (integrable_mul_cauchySq1_of_bound (C := 4) (fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_dq1Cauchy_le_four t) (continuous_dq1Cauchy.pow 2))
    (integrable_mul_cauchySq1_of_bound (C := 4) abs_dq2Cauchy_le_four continuous_dq2Cauchy)
    (integrable_mul_cauchySq1_of_bound (C := 8) (fun t ↦ by
      calc |dq1Cauchy t * dq1Cauchy t + dq2Cauchy t|
          ≤ |dq1Cauchy t| * |dq1Cauchy t| + |dq2Cauchy t| := by
            simpa only [abs_mul] using abs_add_le (dq1Cauchy t * dq1Cauchy t) (dq2Cauchy t)
        _ ≤ 2 * 2 + 4 := add_le_add (mul_le_mul (abs_dq1Cauchy_le_two t)
            (abs_dq1Cauchy_le_two t) (abs_nonneg _) (by norm_num)) (abs_dq2Cauchy_le_four t)
        _ = 8 := by norm_num)
      ((continuous_dq1Cauchy.mul continuous_dq1Cauchy).add continuous_dq2Cauchy))
    (by
      have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ (8 / Real.pi) * (1 + |x 0|)⁻¹)
          (cocompact _) (𝓝 0) := by
        simpa using tendsto_inv_one_add_abs_coord0_cocompact.const_mul (8 / Real.pi)
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun x ↦ ?_) hlim
      rw [abs_mul, abs_of_pos (cauchySq1_pos _), cauchySq1]
      have hpos1 : (0 : ℝ) < 1 + (x 0) ^ 2 := by positivity
      have hinv : 1 / (1 + (x 0) ^ 2) ≤ 2 / (1 + |x 0|) := by
        rw [div_le_div_iff₀ hpos1 (by positivity)]
        nlinarith [sq_nonneg (|x 0| - 1 / 2), sq_abs (x 0)]
      calc (2 / Real.pi) / (1 + (x 0) ^ 2) ^ 2 * |dq1Cauchy (x 0)|
          ≤ (2 / Real.pi) / (1 + (x 0) ^ 2) * 2 :=
            mul_le_mul (div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) hpos1
              (by nlinarith [sq_nonneg (x 0)])) (abs_dq1Cauchy_le_two _) (abs_nonneg _)
              (by positivity [Real.pi_pos])
        _ = (4 / Real.pi) * (1 / (1 + (x 0) ^ 2)) := by ring
        _ ≤ (4 / Real.pi) * (2 / (1 + |x 0|)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity [Real.pi_pos])
        _ = (8 / Real.pi) * (1 + |x 0|)⁻¹ := by ring)

/-- Explicit Hyvärinen score of `stdNormalPreFamily ()` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem hyvarinenScore_stdNormalPre (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.hyvarinenScore (stdNormalPreFamily ()) x = (x 0) ^ 2 / 2 - 1 := by
  rw [stdNormalPreFamily_def,
    InformationTheory.hyvarinenScore_isotropicGaussianDensity zero_lt_one 0 x, sub_zero,
    norm_sq_euclid1]; ring

/-- Explicit Hyvärinen score of `cauchySqPostFamily ()` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem hyvarinenScore_cauchySqPost (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.hyvarinenScore (cauchySqPostFamily ()) x =
      (12 * (x 0) ^ 2 - 4) / (1 + (x 0) ^ 2) ^ 2 := by
  rw [hyvarinenScore_of_coord0 cauchySqPost_eq_cauchySq1 cauchySq1_pos hasDerivAt_cauchySq1
    hasDerivAt_dq1Cauchy x]
  dsimp only [dq1Cauchy, dq2Cauchy]
  have hpos : (1 + (x 0) ^ 2) ≠ 0 := (by positivity : (0 : ℝ) < 1 + (x 0) ^ 2).ne'
  field_simp [hpos]; ring

/-- Closed-form score difference `U(x) = (x 0)^2 / 2 - 1 - (12 (x 0)^2 - 4) / (1 + (x 0)^2)^2`. -/
theorem scoreDiff_cauchySq (x : EuclideanSpace ℝ (Fin 1)) :
    scoreDiff stdNormalPreFamily cauchySqPostFamily () x =
      (x 0) ^ 2 / 2 - 1 - (12 * (x 0) ^ 2 - 4) / (1 + (x 0) ^ 2) ^ 2 := by
  rw [scoreDiff_apply, hyvarinenScore_stdNormalPre, hyvarinenScore_cauchySqPost]

private lemma gradLog_cauchySq_ne_of_gt_two {x : EuclideanSpace ℝ (Fin 1)} (hx : 2 < x 0) :
    InformationTheory.gradLogDensity (stdNormalPreFamily ()) x ≠
      InformationTheory.gradLogDensity (cauchySqPostFamily ()) x := by
  intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  rw [stdNormalPreFamily_def,
    gradLogDensity_of_coord0 stdNormal_eq_stdNormal1 stdNormal1_pos hasDerivAt_stdNormal1 x,
    gradLogDensity_of_coord0 cauchySqPost_eq_cauchySq1 cauchySq1_pos hasDerivAt_cauchySq1 x] at h0
  simp only [PiLp.smul_apply, smul_eq_mul, InformationTheory.coordVec_apply, ↓reduceIte,
    mul_one, dq1Cauchy] at h0
  have hpos : (0 : ℝ) < 1 + (x 0) ^ 2 := by positivity
  rw [eq_div_iff hpos.ne'] at h0; nlinarith

/-- Strict positivity of `D_F(stdNormalPreFamily () ‖ cauchySqPostFamily ())`. -/
theorem fisherDivergence_cauchySq_fg_pos :
    0 < InformationTheory.fisherDivergence (stdNormalPreFamily ()) (cauchySqPostFamily ()) :=
  fisherDivergence_pos_of_open hasHyvarinenRegularity_cauchySq_fg
    (fun x ↦ by rw [stdNormalPreFamily_def]; exact stdNormal_eq_stdNormal1 x) stdNormal1_pos
    hasDerivAt_stdNormal1 continuous_id.neg (isOpen_lt continuous_const continuous_coord0)
    ⟨(3 : ℝ) • InformationTheory.coordVec 0, by simp [InformationTheory.coordVec_apply]; norm_num⟩
    fun _ hx ↦ gradLog_cauchySq_ne_of_gt_two hx

/-- Strict positivity of `D_F(cauchySqPostFamily () ‖ stdNormalPreFamily ())`. -/
theorem fisherDivergence_cauchySq_gf_pos :
    0 < InformationTheory.fisherDivergence (cauchySqPostFamily ()) (stdNormalPreFamily ()) :=
  fisherDivergence_pos_of_open hasHyvarinenRegularity_cauchySq_gf cauchySqPost_eq_cauchySq1
    cauchySq1_pos hasDerivAt_cauchySq1 continuous_dq1Cauchy
    (isOpen_lt continuous_const continuous_coord0)
    ⟨(3 : ℝ) • InformationTheory.coordVec 0, by simp [InformationTheory.coordVec_apply]; norm_num⟩
    fun _ hx h ↦ gradLog_cauchySq_ne_of_gt_two hx h.symm

/-- Existence of a positive SCUSUM multiplier `lam : Unit → ℝ` satisfying `E_∞[exp(Y_0)] = 1`. -/
theorem exists_cauchySq_scusumMultiplier :
    ∃ lam : Unit → ℝ, 0 < lam () ∧
      Integrable (fun ω ↦ Real.exp (channelIncrement stdNormalPreFamily cauchySqPostFamily lam
        canonicalObs () 0 ω)) (canonicalPreChangeMeasure stdNormalPreFamily) ∧
      ∫ ω, Real.exp (channelIncrement stdNormalPreFamily cauchySqPostFamily lam
        canonicalObs () 0 ω) ∂(canonicalPreChangeMeasure stdNormalPreFamily) = 1 := by
  let hM := isChangePointFamily_cauchySq
  let P_inf := canonicalPreChangeMeasure stdNormalPreFamily
  let t₀ : ℝ := 9999 / 10000
  have ht₀_pos : 0 < t₀ := by norm_num
  have hmeas_e : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (t₀ * scoreDiff stdNormalPreFamily cauchySqPostFamily () x)) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_scoreDiff stdNormalPreFamily cauchySqPostFamily ()))
  have hpre_meas : Measurable (stdNormalPreFamily ()) :=
    (InformationTheory.contDiff_isotropicGaussianDensity zero_lt_one 0
      (n := 0)).continuous.measurable
  have hpre_nn : ∀ x, 0 ≤ stdNormalPreFamily () x := fun x ↦
    InformationTheory.isotropicGaussianDensity_nonneg zero_lt_one 0 x
  have hdens_int : Integrable (fun x ↦
      Real.exp (t₀ * scoreDiff stdNormalPreFamily cauchySqPostFamily () x))
      (densityMeasure (stdNormalPreFamily ())) := by
    rw [integrable_densityMeasure_iff hpre_meas hpre_nn]
    let M : ℝ := 100 * Real.exp (29997 / 10000)
    refine ((InformationTheory.integrable_isotropicGaussianDensity (by norm_num : (0 : ℝ) < 100)
      0).const_mul M).mono' (hmeas_e.mul hpre_meas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hpre_nn x)),
      stdNormalPreFamily_apply, isotropicGaussianDensity_euclid1,
      isotropicGaussianDensity_euclid1, mul_one, one_pow, mul_one]
    have hlow : -4 ≤ (12 * (x 0) ^ 2 - 4) / (1 + (x 0) ^ 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (x 0), sq_nonneg ((x 0) ^ 2)]
    have hU_le : scoreDiff stdNormalPreFamily cauchySqPostFamily () x ≤ (x 0) ^ 2 / 2 + 3 := by
      rw [scoreDiff_cauchySq]; linarith
    have hprod : Real.exp (t₀ * scoreDiff stdNormalPreFamily cauchySqPostFamily () x) *
        Real.exp (-(x 0) ^ 2 / 2) ≤
        Real.exp (29997 / 10000) * Real.exp (-(x 0) ^ 2 / (2 * 100 ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by dsimp [t₀]; linarith)
    have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
    calc Real.exp (t₀ * scoreDiff stdNormalPreFamily cauchySqPostFamily () x) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x 0) ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (t₀ * scoreDiff stdNormalPreFamily cauchySqPostFamily () x) *
              Real.exp (-(x 0) ^ 2 / 2)) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (29997 / 10000) * Real.exp (-(x 0) ^ 2 / (2 * 100 ^ 2))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = M * ((Real.sqrt (2 * Real.pi) * 100)⁻¹ * Real.exp (-(x 0) ^ 2 / (2 * 100 ^ 2))) := by
          dsimp [M]; field_simp [hsqrt.ne']
  have hmap_int : Integrable (fun x ↦
      Real.exp (t₀ * scoreDiff stdNormalPreFamily cauchySqPostFamily () x))
      (P_inf.map (canonicalObs () 0)) := (hM.map_inf () 0).symm ▸ hdens_int
  have ht0_int := (integrable_map_measure hmap_int.aestronglyMeasurable
    (hM.measurable_obs () 0).aemeasurable).mp hmap_int
  have ht0_ge : 1 ≤ ∫ ω, Real.exp (t₀ * scoreDiff stdNormalPreFamily cauchySqPostFamily ()
      (canonicalObs () 0 ω)) ∂P_inf := by
    let E : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (10 : ℝ) 100}
    have hE_meas : MeasurableSet E := measurableSet_Icc.preimage continuous_coord0.measurable
    have hvol_E : (volume : Measure (EuclideanSpace ℝ (Fin 1))) E = ENNReal.ofReal 90 := by
      rw [show E = euclid1Equiv ⁻¹' Set.Icc (10 : ℝ) 100 from by
          ext x; simp [E, euclid1Equiv_apply],
        measurePreserving_euclid1Equiv.measure_preimage measurableSet_Icc.nullMeasurableSet,
        Real.volume_Icc]; congr 1; norm_num
    have hpt_low : ∀ x ∈ E, (1 / 27 : ℝ) ≤
        Real.exp (t₀ * scoreDiff stdNormalPreFamily cauchySqPostFamily () x) *
          stdNormalPreFamily () x := fun x hx ↦ by
      have hx10 : 10 ≤ x 0 := hx.1; have hx100 : x 0 ≤ 100 := hx.2
      have hsq_ge : 100 ≤ (x 0) ^ 2 := by nlinarith
      have hsq_le : (x 0) ^ 2 ≤ 10000 := by nlinarith
      have hfrac_le : (12 * (x 0) ^ 2 - 4) / (1 + (x 0) ^ 2) ^ 2 ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (x 0), sq_nonneg ((x 0) ^ 2)]
      have hexp_arg : -2 ≤ t₀ * scoreDiff stdNormalPreFamily cauchySqPostFamily () x -
          (x 0) ^ 2 / 2 := by rw [scoreDiff_cauchySq]; dsimp [t₀]; linarith
      have hexp_ge : (1 / 9 : ℝ) ≤
          Real.exp (t₀ * scoreDiff stdNormalPreFamily cauchySqPostFamily () x) *
            Real.exp (-(x 0) ^ 2 / 2) := by
        have h9 : Real.exp 2 ≤ 9 := by
          have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
        have h2 : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
          rw [Real.exp_neg]
          exact (one_div_le_one_div_of_le (Real.exp_pos 2) h9).trans_eq (one_div _)
        rw [← Real.exp_add]; exact h2.trans (Real.exp_le_exp.mpr (by linarith))
      have hsqrt_le : Real.sqrt (2 * Real.pi) ≤ 3 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
      have hconst_ge : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])) hsqrt_le
      rw [stdNormalPreFamily_apply, isotropicGaussianDensity_euclid1, mul_one, one_pow, mul_one]
      calc (1 / 27 : ℝ) = (1 / 3) * (1 / 9) := by norm_num
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (t₀ * scoreDiff stdNormalPreFamily cauchySqPostFamily () x) *
                Real.exp (-(x 0) ^ 2 / 2)) :=
            mul_le_mul hconst_ge hexp_ge (by norm_num) (by positivity)
        _ = _ := by ring
    have hdens_mul_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (t₀ * scoreDiff stdNormalPreFamily cauchySqPostFamily () x) *
          stdNormalPreFamily () x) :=
      (integrable_densityMeasure_iff hpre_meas hpre_nn).mp hdens_int
    have hset_ge : (90 / 27 : ℝ) ≤ ∫ x in E,
        Real.exp (t₀ * scoreDiff stdNormalPreFamily cauchySqPostFamily () x) *
          stdNormalPreFamily () x := by
      have hmono := setIntegral_mono_on (integrableOn_const (hs := by rw [hvol_E]; simp))
        hdens_mul_int.integrableOn hE_meas hpt_low
      rw [setIntegral_const, measureReal_def, hvol_E, ENNReal.toReal_ofReal (by norm_num),
        smul_eq_mul] at hmono; linarith
    rw [← integral_map (hM.measurable_obs () 0).aemeasurable hmeas_e.aestronglyMeasurable,
      hM.map_inf () 0, integral_densityMeasure hpre_meas hpre_nn]
    have hle := setIntegral_le_integral (s := E) hdens_mul_int
      (Eventually.of_forall fun x ↦ mul_nonneg (Real.exp_pos _).le (hpre_nn x))
    linarith
  obtain ⟨lam₀, hlam₀_pos, hlam₀_int, hlam₀_eq⟩ := exists_scusumMultiplier_of_mgf_ge_one hM
    hasHyvarinenRegularity_cauchySq_ff hasHyvarinenRegularity_cauchySq_fg
    fisherDivergence_cauchySq_fg_pos ht₀_pos ht0_int ht0_ge
  exact ⟨fun _ ↦ lam₀, hlam₀_pos,
    by simpa only [channelIncrement_apply, scusumIncrement_apply] using hlam₀_int,
    by simpa only [channelIncrement_apply, scusumIncrement_apply] using hlam₀_eq⟩

/-- Under `P_j`, the extended second moment of the positive part `U_j^+` diverges to `⊤`. -/
theorem lintegral_posPart_sq_scoreDiff_eq_top_cauchySq :
    ∫⁻ ω, ENNReal.ofReal
        ((max (scoreDiff stdNormalPreFamily cauchySqPostFamily () (canonicalObs () 0 ω)) 0) ^ 2)
      ∂(postChangeMeasure
        (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ()) = ⊤ := by
  let hM := isChangePointFamily_cauchySq
  let P_j := postChangeMeasure
    (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ()
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | (4 : ℝ) ≤ x 0}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const continuous_coord0.measurable
  have hφ_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (max (scoreDiff stdNormalPreFamily cauchySqPostFamily () x) 0) ^ 2) :=
    ((measurable_scoreDiff stdNormalPreFamily cauchySqPostFamily ()).max
      measurable_const).pow_const 2
  have hg_meas : Measurable (cauchySqPostFamily ()) :=
    (contDiff_cauchySq1.continuous.comp continuous_coord0).measurable
  have hmap_eq : ∫⁻ ω, ENNReal.ofReal ((max (scoreDiff stdNormalPreFamily cauchySqPostFamily ()
      (canonicalObs () 0 ω)) 0) ^ 2) ∂P_j =
      ∫⁻ x, ENNReal.ofReal ((max (scoreDiff stdNormalPreFamily cauchySqPostFamily () x) 0) ^ 2 *
        cauchySqPostFamily () x) := by
    rw [← lintegral_map hφ_meas.ennreal_ofReal (hM.measurable_obs () 0),
      hM.map_postChange_self () 0, densityMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ hg_meas.ennreal_ofReal
        hφ_meas.ennreal_ofReal]
    refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply]
    rw [cauchySqPost_eq_cauchySq1, ← ENNReal.ofReal_mul (cauchySq1_pos (x 0)).le, mul_comm]
  have hpt : ∀ x ∈ S, ENNReal.ofReal (1 / (8 * Real.pi)) ≤
      ENNReal.ofReal ((max (scoreDiff stdNormalPreFamily cauchySqPostFamily () x) 0) ^ 2 *
        cauchySqPostFamily () x) := fun x hx ↦ ENNReal.ofReal_le_ofReal <| by
    have hx4 : 4 ≤ x 0 := hx
    have hx_sq : 16 ≤ (x 0) ^ 2 := by nlinarith
    have hfrac_le : (12 * (x 0) ^ 2 - 4) / (1 + (x 0) ^ 2) ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (x 0), sq_nonneg ((x 0) ^ 2)]
    have hU_ge : (1 + (x 0) ^ 2) / 4 ≤ scoreDiff stdNormalPreFamily cauchySqPostFamily () x := by
      rw [scoreDiff_cauchySq]; linarith
    have hsq_ge : ((1 + (x 0) ^ 2) / 4) ^ 2 ≤
        (max (scoreDiff stdNormalPreFamily cauchySqPostFamily () x) 0) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hU_ge.trans (le_max_left _ _)) 2
    have hpos1 : (1 + (x 0) ^ 2) ≠ 0 := (by positivity : (0 : ℝ) < 1 + (x 0) ^ 2).ne'
    calc (1 / (8 * Real.pi) : ℝ)
        = ((1 + (x 0) ^ 2) / 4) ^ 2 * ((2 / Real.pi) / (1 + (x 0) ^ 2) ^ 2) := by
          field_simp [Real.pi_pos.ne', hpos1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq_ge (cauchySq1_pos _).le
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ENNReal.ofReal (1 / (8 * Real.pi)) * volume S := by
        rw [volume_ray_euclid1 4, ENNReal.mul_top
          (ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos])).ne']
    _ = ∫⁻ _ in S, ENNReal.ofReal (1 / (8 * Real.pi)) := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in S, ENNReal.ofReal ((max (scoreDiff stdNormalPreFamily cauchySqPostFamily () x)
          0) ^ 2 * cauchySqPostFamily () x) := setLIntegral_mono' hS_meas hpt
    _ ≤ ∫⁻ x, ENNReal.ofReal ((max (scoreDiff stdNormalPreFamily cauchySqPostFamily () x)
          0) ^ 2 * cauchySqPostFamily () x) := setLIntegral_le_lintegral _ _
    _ = _ := hmap_eq.symm

/-- Under `P_j`, `(U_j^+)^2` is not integrable on the normal/squared-Cauchy model. -/
theorem not_integrable_posPart_sq_scoreDiff_cauchySq :
    ¬ Integrable (fun ω ↦ (max (scoreDiff stdNormalPreFamily cauchySqPostFamily ()
        (canonicalObs () 0 ω)) 0) ^ 2)
      (postChangeMeasure
        (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ()) := fun hint ↦
  hint.2.ne <| by
    have hnn : ∀ ω, 0 ≤ (max (scoreDiff stdNormalPreFamily cauchySqPostFamily ()
        (canonicalObs () 0 ω)) 0) ^ 2 := fun _ ↦ sq_nonneg _
    simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn _)] using
      lintegral_posPart_sq_scoreDiff_eq_top_cauchySq

private lemma one_le_integral_untopA_cauchySq (lam : Unit → ℝ) (hlam : 0 < lam ()) (b : ℝ) :
    1 ≤ ∫ ω, (((channelStoppingTime stdNormalPreFamily cauchySqPostFamily lam canonicalObs () b
        ω).untopA : ℕ) : ℝ)
      ∂(postChangeMeasure
        (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ()) := by
  let hM := isChangePointFamily_cauchySq; have := hM.prob_postChange ()
  have hae_fin := ae_channelStoppingTime_postChange_self_ne_top hM
    hasHyvarinenRegularity_cauchySq_gf hasHyvarinenRegularity_cauchySq_gg hlam
    fisherDivergence_cauchySq_gf_pos b
  have hT_int := integrable_untopA_channelStoppingTime_postChange_self hM
    hasHyvarinenRegularity_cauchySq_gf hasHyvarinenRegularity_cauchySq_gg hlam
    fisherDivergence_cauchySq_gf_pos b
  have hae_le : (fun _ ↦ (1 : ℝ)) ≤ᵐ[postChangeMeasure
      (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ()] fun ω ↦
      (((channelStoppingTime stdNormalPreFamily cauchySqPostFamily lam canonicalObs () b
        ω).untopA : ℕ) : ℝ) := by
    filter_upwards [hae_fin] with ω hfin
    lift channelStoppingTime stdNormalPreFamily cauchySqPostFamily lam canonicalObs () b ω
      to ℕ using hfin with k hk
    have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp (hk ▸ one_le_channelStoppingTime _ _ _ _ () b ω)
    change (1 : ℝ) ≤ (k : ℝ); exact_mod_cast hk1
  simpa using integral_mono_ae (integrable_const (1 : ℝ)) hT_int hae_le

/-- At `b = min (lam () * D_F(g ‖ f) / 2) 1`, literal `(eq:E_j_sigma_j)` fails without
`U_j^+ ∈ L²(P_j)`. -/
theorem lorden_stoppingTime_without_L2_false_cauchySq (lam : Unit → ℝ) (hlam : 0 < lam ()) :
    ¬ (∫ ω, (((channelStoppingTime stdNormalPreFamily cauchySqPostFamily lam canonicalObs ()
        (min (lam () *
          InformationTheory.fisherDivergence (cauchySqPostFamily ()) (stdNormalPreFamily ()) / 2)
          1) ω).untopA : ℕ) : ℝ)
        ∂(postChangeMeasure
          (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ()) ≤
      min (lam () *
            InformationTheory.fisherDivergence (cauchySqPostFamily ()) (stdNormalPreFamily ()) /
              2) 1 /
        (lam () *
          InformationTheory.fisherDivergence (cauchySqPostFamily ()) (stdNormalPreFamily ())) +
      (∫ ω, (max (scoreDiff stdNormalPreFamily cauchySqPostFamily () (canonicalObs () 0 ω)) 0) ^ 2
        ∂(postChangeMeasure
          (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ())) /
      InformationTheory.fisherDivergence (cauchySqPostFamily ()) (stdNormalPreFamily ()) ^ 2) :=
  by
  let P_j := postChangeMeasure
    (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ()
  let I_j := InformationTheory.fisherDivergence (cauchySqPostFamily ()) (stdNormalPreFamily ())
  let b := min (lam () * I_j / 2) 1
  have hlhs := one_le_integral_untopA_cauchySq lam hlam b
  have hundef : ∫ ω, (max (scoreDiff stdNormalPreFamily cauchySqPostFamily ()
      (canonicalObs () 0 ω)) 0) ^ 2 ∂P_j = 0 :=
    integral_undef not_integrable_posPart_sq_scoreDiff_cauchySq
  have hI_ne : I_j ≠ 0 := fisherDivergence_cauchySq_gf_pos.ne'
  have hden : 0 < lam () * I_j := mul_pos hlam fisherDivergence_cauchySq_gf_pos
  have hrhs_le : b / (lam () * I_j) + (∫ ω, (max (scoreDiff stdNormalPreFamily cauchySqPostFamily ()
      (canonicalObs () 0 ω)) 0) ^ 2 ∂P_j) / I_j ^ 2 ≤ 1 / 2 := by
    rw [hundef, zero_div, add_zero]
    calc b / (lam () * I_j) ≤ (lam () * I_j / 2) / (lam () * I_j) :=
          div_le_div_of_nonneg_right (min_le_left _ _) hden.le
      _ = 1 / 2 := by field_simp [hlam.ne', hI_ne]
  linarith

/-- At `b = min (lam () * D_F(g ‖ f) / 2) 1`, literal `(eq:lorder_excess_bound)` fails without
`U_j^+ ∈ L²(P_j)`. -/
theorem lorden_overshoot_without_L2_false_cauchySq (lam : Unit → ℝ) (hlam : 0 < lam ()) :
    ¬ (∫ ω, (stoppedValue
          (scusumRandomWalk stdNormalPreFamily cauchySqPostFamily lam canonicalObs ())
        (channelStoppingTime stdNormalPreFamily cauchySqPostFamily lam canonicalObs ()
          (min (lam () *
            InformationTheory.fisherDivergence (cauchySqPostFamily ()) (stdNormalPreFamily ()) / 2)
            1)) ω -
        min (lam () *
          InformationTheory.fisherDivergence (cauchySqPostFamily ()) (stdNormalPreFamily ()) / 2) 1)
        ∂(postChangeMeasure
          (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ()) ≤
      (∫ ω, (lam () *
          max (scoreDiff stdNormalPreFamily cauchySqPostFamily () (canonicalObs () 0 ω)) 0) ^ 2
        ∂(postChangeMeasure
          (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ())) /
      (lam () *
        InformationTheory.fisherDivergence (cauchySqPostFamily ()) (stdNormalPreFamily ()))) := by
  let hM := isChangePointFamily_cauchySq; have := hM.prob_postChange ()
  let P_j := postChangeMeasure
    (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ()
  let Z := channelIncrement stdNormalPreFamily cauchySqPostFamily lam canonicalObs ()
  let I_j := InformationTheory.fisherDivergence (cauchySqPostFamily ()) (stdNormalPreFamily ())
  let b := min (lam () * I_j / 2) 1
  let τ := channelStoppingTime stdNormalPreFamily cauchySqPostFamily lam canonicalObs () b
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ by
    dsimp [Z]; rw [channelIncrement_def]
    exact (measurable_scusumIncrement stdNormalPreFamily cauchySqPostFamily lam ()).comp
      (hM.measurable_obs () k)
  have hZ_indep : iIndepFun Z P_j := by
    rw [show Z = fun k ↦ scusumIncrement stdNormalPreFamily cauchySqPostFamily lam () ∘
        canonicalObs () k from funext fun k ↦ channelIncrement_def _ _ _ _ () k]
    exact (hM.iIndepFun_channel_postChange () ()).comp _ fun _ ↦
      measurable_scusumIncrement _ _ lam ()
  have hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P_j P_j := fun k ↦ by
    simp only [Z, channelIncrement_def]
    exact (hM.identDistrib_channel_postChange () () k).comp (measurable_scusumIncrement _ _ lam ())
  have hZ0_int := integrable_channelIncrement_postChange_self hM lam
    hasHyvarinenRegularity_cauchySq_gf hasHyvarinenRegularity_cauchySq_gg 0
  have hτ_st : IsStoppingTime (prefixFiltration Z hZ_meas) τ := by
    rw [show τ = cusumPosStoppingTime Z b from
      channelStoppingTime_eq_cusumPosStoppingTime _ _ _ _ () b]
    exact isStoppingTime_cusumPosStoppingTime
      (fun k ↦ (measurable_prefixFiltration_succ Z hZ_meas k).stronglyMeasurable) b
  have hτ_fin := lintegral_channelStoppingTime_postChange_self_ne_top hM
    hasHyvarinenRegularity_cauchySq_gf hasHyvarinenRegularity_cauchySq_gg hlam
    fisherDivergence_cauchySq_gf_pos b
  have hover_eq : ∫ ω, (stoppedValue
      (scusumRandomWalk stdNormalPreFamily cauchySqPostFamily lam canonicalObs ()) τ ω - b)
      ∂P_j = (lam () * I_j) * (∫ ω, (((τ ω).untopA : ℕ) : ℝ) ∂P_j) - b := by
    have hS_int := integrable_stoppedValue_partialSumProcess_of_iIndepFun hZ_meas hZ_indep hZ_ident
      hZ0_int hτ_st hτ_fin
    have hwald := integral_stoppedValue_partialSumProcess_of_iIndepFun hZ_meas hZ_indep hZ_ident
      hZ0_int hτ_st hτ_fin
    have hdrift := integral_channelIncrement_postChange_self hM lam
      hasHyvarinenRegularity_cauchySq_gf hasHyvarinenRegularity_cauchySq_gg 0
    have hT_int := integrable_untopA_channelStoppingTime_postChange_self hM
      hasHyvarinenRegularity_cauchySq_gf hasHyvarinenRegularity_cauchySq_gg hlam
      fisherDivergence_cauchySq_gf_pos b
    have hae := ae_channelStoppingTime_postChange_self_ne_top hM
      hasHyvarinenRegularity_cauchySq_gf hasHyvarinenRegularity_cauchySq_gg hlam
      fisherDivergence_cauchySq_gf_pos b
    have hut : ∫ ω, (((τ ω).untopA : ℕ) : ℝ) ∂P_j = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P_j).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
        hT_int.aestronglyMeasurable]
      congr 1; refine lintegral_congr_ae (hae.mono fun ω hfin ↦ ?_)
      cases ht : τ ω with
      | top => exact absurd ht hfin
      | coe k =>
        change ENNReal.ofReal (((τ ω).untopA : ℕ) : ℝ) = ENat.toENNReal (τ ω)
        have hu : (τ ω).untopA = k := by rw [ht]; rfl
        rw [hu, ENNReal.ofReal_natCast, ht]
        exact (ENat.toENNReal_coe k).symm
    rw [scusumRandomWalk_def, integral_sub hS_int (integrable_const b), integral_const,
      probReal_univ, smul_eq_mul, one_mul, hwald, hdrift, hut]
  have hT_ge1 := one_le_integral_untopA_cauchySq lam hlam b
  have hmul_pos : 0 < lam () * I_j := mul_pos hlam fisherDivergence_cauchySq_gf_pos
  have hlhs_pos : 0 < ∫ ω, (stoppedValue
      (scusumRandomWalk stdNormalPreFamily cauchySqPostFamily lam canonicalObs ()) τ ω - b)
      ∂P_j := by
    rw [hover_eq]; have h1 := le_mul_of_one_le_right hmul_pos.le hT_ge1
    have hb_le : b ≤ lam () * I_j / 2 := min_le_left _ _; linarith
  have hnot_int : ¬ Integrable (fun ω ↦ (lam () *
      max (scoreDiff stdNormalPreFamily cauchySqPostFamily () (canonicalObs () 0 ω)) 0) ^ 2)
      P_j := fun h ↦ not_integrable_posPart_sq_scoreDiff_cauchySq <| by
    have heq : (fun ω ↦ (max (scoreDiff stdNormalPreFamily cauchySqPostFamily ()
        (canonicalObs () 0 ω)) 0) ^ 2) = fun ω ↦ (lam () ^ 2)⁻¹ *
        (lam () * max (scoreDiff stdNormalPreFamily cauchySqPostFamily ()
          (canonicalObs () 0 ω)) 0) ^ 2 := by
      ext ω; rw [mul_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hlam.ne')]
    exact heq ▸ h.const_mul _
  have hrhs0 : (∫ ω, (lam () *
      max (scoreDiff stdNormalPreFamily cauchySqPostFamily () (canonicalObs () 0 ω)) 0) ^ 2
      ∂P_j) / (lam () * I_j) = 0 := by rw [integral_undef hnot_int, zero_div]
  linarith

/-- **Erratum 5 (`main.tex:1418-1435`, `1675`)**: On the 1D standard-normal / squared-Cauchy model,
all standing assumptions hold (`IsChangePointFamily`, all four `HasHyvarinenRegularity` pairs,
strict positivity of both Fisher divergences, and existence of a valid SCUSUM multiplier `lam > 0`
with `E_∞[exp(λ U)] = 1`), yet `(U_j^+)^2 ∉ L¹(P_j)` (with extended integral `⊤`), falsifying both
literal `(eq:E_j_sigma_j)` and literal `(eq:lorder_excess_bound)` at
`b = min (lam () * D_F(g ‖ f) / 2) 1`. -/
theorem literal_lorden_without_L2_false_cauchySq :
    IsChangePointFamily stdNormalPreFamily cauchySqPostFamily canonicalObs
      (canonicalPreChangeMeasure stdNormalPreFamily)
      (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ∧
      InformationTheory.HasHyvarinenRegularity (stdNormalPreFamily ()) (stdNormalPreFamily ()) ∧
      InformationTheory.HasHyvarinenRegularity (stdNormalPreFamily ()) (cauchySqPostFamily ()) ∧
      InformationTheory.HasHyvarinenRegularity (cauchySqPostFamily ()) (stdNormalPreFamily ()) ∧
      InformationTheory.HasHyvarinenRegularity (cauchySqPostFamily ()) (cauchySqPostFamily ()) ∧
      0 < InformationTheory.fisherDivergence (stdNormalPreFamily ()) (cauchySqPostFamily ()) ∧
      0 < InformationTheory.fisherDivergence (cauchySqPostFamily ()) (stdNormalPreFamily ()) ∧
      ∃ lam : Unit → ℝ, 0 < lam () ∧
        Integrable (fun ω ↦ Real.exp (channelIncrement stdNormalPreFamily cauchySqPostFamily lam
          canonicalObs () 0 ω)) (canonicalPreChangeMeasure stdNormalPreFamily) ∧
        (∫ ω, Real.exp (channelIncrement stdNormalPreFamily cauchySqPostFamily lam
          canonicalObs () 0 ω) ∂(canonicalPreChangeMeasure stdNormalPreFamily) = 1) ∧
        ¬ Integrable (fun ω ↦ (max (scoreDiff stdNormalPreFamily cauchySqPostFamily ()
          (canonicalObs () 0 ω)) 0) ^ 2)
          (postChangeMeasure
            (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ()) ∧
        (∫⁻ ω, ENNReal.ofReal ((max (scoreDiff stdNormalPreFamily cauchySqPostFamily ()
          (canonicalObs () 0 ω)) 0) ^ 2)
          ∂(postChangeMeasure
            (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ()) = ⊤) ∧
        0 < min (lam () *
          InformationTheory.fisherDivergence (cauchySqPostFamily ()) (stdNormalPreFamily ()) / 2)
          1 ∧
        ¬ (∫ ω, (((channelStoppingTime stdNormalPreFamily cauchySqPostFamily lam canonicalObs ()
            (min (lam () * InformationTheory.fisherDivergence (cauchySqPostFamily ())
              (stdNormalPreFamily ()) / 2) 1) ω).untopA : ℕ) : ℝ)
            ∂(postChangeMeasure
              (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ()) ≤
          min (lam () * InformationTheory.fisherDivergence (cauchySqPostFamily ())
            (stdNormalPreFamily ()) / 2) 1 /
            (lam () * InformationTheory.fisherDivergence (cauchySqPostFamily ())
              (stdNormalPreFamily ())) +
          (∫ ω, (max (scoreDiff stdNormalPreFamily cauchySqPostFamily ()
            (canonicalObs () 0 ω)) 0) ^ 2
            ∂(postChangeMeasure
              (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ())) /
          (InformationTheory.fisherDivergence (cauchySqPostFamily ())
            (stdNormalPreFamily ())) ^ 2) ∧
        ¬ (∫ ω, (stoppedValue
              (scusumRandomWalk stdNormalPreFamily cauchySqPostFamily lam canonicalObs ())
            (channelStoppingTime stdNormalPreFamily cauchySqPostFamily lam canonicalObs ()
              (min (lam () * InformationTheory.fisherDivergence (cauchySqPostFamily ())
                (stdNormalPreFamily ()) / 2) 1)) ω -
            min (lam () * InformationTheory.fisherDivergence (cauchySqPostFamily ())
              (stdNormalPreFamily ()) / 2) 1)
            ∂(postChangeMeasure
              (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ()) ≤
          (∫ ω, (lam () * max (scoreDiff stdNormalPreFamily cauchySqPostFamily ()
            (canonicalObs () 0 ω)) 0) ^ 2
            ∂(postChangeMeasure
              (canonicalChangePointMeasure stdNormalPreFamily cauchySqPostFamily) ())) /
          (lam () * InformationTheory.fisherDivergence (cauchySqPostFamily ())
            (stdNormalPreFamily ()))) := by
  obtain ⟨lam, hlam_pos, hlam_int, hlam_eq⟩ := exists_cauchySq_scusumMultiplier
  exact ⟨isChangePointFamily_cauchySq, hasHyvarinenRegularity_cauchySq_ff,
    hasHyvarinenRegularity_cauchySq_fg, hasHyvarinenRegularity_cauchySq_gf,
    hasHyvarinenRegularity_cauchySq_gg, fisherDivergence_cauchySq_fg_pos,
    fisherDivergence_cauchySq_gf_pos, lam, hlam_pos, hlam_int, hlam_eq,
    not_integrable_posPart_sq_scoreDiff_cauchySq, lintegral_posPart_sq_scoreDiff_eq_top_cauchySq,
    lt_min (div_pos (mul_pos hlam_pos fisherDivergence_cauchySq_gf_pos) zero_lt_two) zero_lt_one,
    lorden_stoppingTime_without_L2_false_cauchySq lam hlam_pos,
    lorden_overshoot_without_L2_false_cauchySq lam hlam_pos⟩

end Erratum5

end Papers.arxiv_2511_03967
