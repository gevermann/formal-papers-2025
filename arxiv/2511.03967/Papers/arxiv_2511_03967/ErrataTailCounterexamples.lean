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

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Tail-Decay Erratum Counterexample for arXiv:2511.03967v1 (Lemma 1(a))

This module constructs a concrete 1D change-point model on `EuclideanSpace ℝ (Fin 1)` with
quartic-exponential pre-change density `quarticPreFamily` (`∝ exp(-x^4 / 4)`) and standard normal
post-change density `stdNormalPostFamily` (`𝓝(0, 1)`), verifies every standing assumption of
Chen, Moushegian, Tarokh, and Banerjee (`arXiv:2511.03967v1`) (`IsChangePointFamily`, all four
`HasHyvarinenRegularity` pairs, `0 < D_F(f ‖ g)`, `0 < D_F(g ‖ f)`, and `P_∞{U ≤ 0} < 1`), and
proves under standard Lean axioms that literal `lem:exist_lambda` part (a) (`main.tex:930-934`)
fails for every `λ > 0`: `exp(λ U)` has extended integral `⊤`, is not `P_∞`-integrable, and has
Bochner integral `0 ≠ 1`.

See `Papers.arxiv_2511_03967.ErrataSecondMomentCounterexample` for the companion second-moment
erratum disproof (Erratum 5).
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

private lemma densityMeasure_pos_of_isOpen {q : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hq_meas : Measurable q) (hq_pos : ∀ x, 0 < q x) {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) : 0 < densityMeasure q U := by
  rw [densityMeasure_def, withDensity_apply _ hU_open.measurableSet]
  by_contra h0
  have hae : (fun x ↦ ENNReal.ofReal (q x)) =ᵐ[volume.restrict U] 0 :=
    (lintegral_eq_zero_iff hq_meas.ennreal_ofReal).mp (nonpos_iff_eq_zero.mp (not_lt.mp h0))
  have hfalse : ∀ᵐ x ∂(volume.restrict U), False :=
    hae.mono fun x hx ↦ (ENNReal.ofReal_pos.mpr (hq_pos x)).ne' hx
  exact (hU_open.measure_pos volume hU_ne).ne'
    (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hfalse)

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

private lemma abs_pow_le_one_add {k n : ℕ} (hk : k ≤ n) (t : ℝ) : |t| ^ k ≤ 1 + |t| ^ n := by
  rcases le_or_gt |t| 1 with h | h
  · exact (pow_le_one₀ (abs_nonneg t) h).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ h.le hk).trans (le_add_of_nonneg_left zero_le_one)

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

private lemma abs_pow_mul_stdNormal1_le {k : ℕ} (hk : k ≤ 6) (t : ℝ) :
    |t| ^ k * stdNormal1 t ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (1 + 6 * (8 / 3 : ℝ) ^ 3) * Real.exp (-t ^ 2 / 8) := by
  let y : ℝ := (3 / 8 : ℝ) * t ^ 2
  have hy_nn : 0 ≤ y := by dsimp [y]; positivity
  have hsum := Real.sum_le_exp_of_nonneg hy_nn 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat, show (3 : ℕ).factorial = 6 from rfl] at hsum
  have hpow : |t| ^ k ≤ 1 + t ^ 6 :=
    (abs_pow_le_one_add hk t).trans_eq (by rw [show |t| ^ 6 = (|t| ^ 2) ^ 3 by ring, sq_abs]; ring)
  have h1t6 : 1 + t ^ 6 ≤ (1 + 6 * (8 / 3 : ℝ) ^ 3) * Real.exp y := by
    have ht6 : t ^ 6 = 6 * (8 / 3 : ℝ) ^ 3 * (y ^ 3 / 6) := by dsimp [y]; ring
    nlinarith [Real.one_le_exp hy_nn, show 0 ≤ 1 + y + y ^ 2 / 2 by positivity]
  have hexp : Real.exp y * Real.exp (-t ^ 2 / 2) = Real.exp (-t ^ 2 / 8) := by
    rw [← Real.exp_add]; congr 1; dsimp [y]; ring
  calc |t| ^ k * stdNormal1 t
      ≤ ((1 + 6 * (8 / 3 : ℝ) ^ 3) * Real.exp y) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right (hpow.trans h1t6) (stdNormal1_pos t).le
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (1 + 6 * (8 / 3 : ℝ) ^ 3) * Real.exp (-t ^ 2 / 8) := by
        rw [← hexp]; ring

private lemma integrable_abs_pow_mul_stdNormal1 {k : ℕ} (hk : k ≤ 6) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0| ^ k * stdNormal1 (x 0)) := by
  let c2 : ℝ := (Real.sqrt (2 * Real.pi) * 2)⁻¹
  let M : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (1 + 6 * (8 / 3 : ℝ) ^ 3) / c2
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
  dsimp [M, c2]; field_simp [hsqrt]; ring_nf

private lemma integrable_mul_stdNormal1 {φ : ℝ → ℝ} {C : ℝ}
    (hb : ∀ t, |φ t| ≤ C * (1 + |t| ^ 6)) (hφ : Continuous φ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0) * stdNormal1 (x 0)) := by
  refine (((integrable_abs_pow_mul_stdNormal1 (by decide : 0 ≤ 6)).add
    (integrable_abs_pow_mul_stdNormal1 (by decide : 6 ≤ 6))).const_mul C).mono'
    ((hφ.comp continuous_coord0).mul
      (contDiff_stdNormal1.continuous.comp continuous_coord0)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (stdNormal1_pos _).le]
  calc |φ (x 0)| * stdNormal1 (x 0) ≤ C * (1 + |x 0| ^ 6) * stdNormal1 (x 0) :=
        mul_le_mul_of_nonneg_right (hb _) (stdNormal1_pos _).le
    _ = C * ((fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0| ^ 0 * stdNormal1 (y 0)) +
          fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0| ^ 6 * stdNormal1 (y 0)) x := by
        simp only [Pi.add_apply, pow_zero, one_mul]; ring

private lemma tendsto_abs_pow_mul_stdNormal1 {k : ℕ} (hk : k ≤ 6) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0| ^ k * stdNormal1 (x 0))
      (cocompact _) (𝓝 0) := by
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (Real.sqrt (2 * Real.pi))⁻¹ * (1 + 6 * (8 / 3 : ℝ) ^ 3) * Real.exp (-(x 0) ^ 2 / 8))
      (cocompact _) (𝓝 0) := by
    simpa using (tendsto_exp_neg_div_cocompact (by norm_num : (0 : ℝ) < 8)).const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ * (1 + 6 * (8 / 3 : ℝ) ^ 3))
  exact squeeze_zero (fun _ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (stdNormal1_pos _).le)
    (fun x ↦ abs_pow_mul_stdNormal1_le hk (x 0)) hlim

end Helpers1D

/-! ### Erratum 4 (`main.tex:930-934`): Literal Lemma 1(a) Fails for Quartic Exponential -/

section Erratum4

/-- Unnormalized quartic-exponential pre-change density `exp(-(x 0)^4 / 4)`. -/
noncomputable def quarticRaw (x : EuclideanSpace ℝ (Fin 1)) : ℝ := Real.exp (-(x 0) ^ 4 / 4)
/-- Definitional formula for `quarticRaw`. -/
theorem quarticRaw_def :
    quarticRaw = fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(x 0) ^ 4 / 4) := by rfl
/-- Pointwise evaluation of `quarticRaw`. -/
@[simp] theorem quarticRaw_apply (x : EuclideanSpace ℝ (Fin 1)) :
    quarticRaw x = Real.exp (-(x 0) ^ 4 / 4) := by rfl

private lemma quarticRaw_pos (x : EuclideanSpace ℝ (Fin 1)) : 0 < quarticRaw x := Real.exp_pos _

private lemma quarticRaw_le_mul_stdNormal1 (t : ℝ) :
    Real.exp (-t ^ 4 / 4) ≤ (Real.exp (1 / 4) * Real.sqrt (2 * Real.pi)) * stdNormal1 t := by
  have hexp := (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t ^ 2 - 1)] :
    -t ^ 4 / 4 ≤ -t ^ 2 / 2 + 1 / 4)).trans_eq (Real.exp_add _ _)
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  calc Real.exp (-t ^ 4 / 4) ≤ Real.exp (-t ^ 2 / 2) * Real.exp (1 / 4) := hexp
    _ = (Real.exp (1 / 4) * Real.sqrt (2 * Real.pi)) * stdNormal1 t := by
        dsimp [stdNormal1]; field_simp [hsqrt.ne']

private lemma integrable_quarticRaw : Integrable quarticRaw := by
  let C : ℝ := Real.exp (1 / 4) * Real.sqrt (2 * Real.pi)
  have hcont : Continuous quarticRaw :=
    Real.continuous_exp.comp (((continuous_coord0.pow 4).neg).div_const 4)
  refine ((integrable_abs_pow_mul_stdNormal1 (by decide : 0 ≤ 6)).const_mul C).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (quarticRaw_pos x).le, quarticRaw_apply, pow_zero, one_mul]
  exact quarticRaw_le_mul_stdNormal1 (x 0)

private lemma integral_quarticRaw_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 1), quarticRaw x := by
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x ↦ (quarticRaw_pos x).le)
    integrable_quarticRaw, show Function.support quarticRaw = Set.univ from by ext x; simp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- Normalizing constant `(∫ x, quarticRaw x)⁻¹` for the quartic-exponential density. -/
noncomputable def quarticNormConst : ℝ := (∫ x : EuclideanSpace ℝ (Fin 1), quarticRaw x)⁻¹
/-- Definitional formula for `quarticNormConst`. -/
theorem quarticNormConst_def :
    quarticNormConst = (∫ x : EuclideanSpace ℝ (Fin 1), quarticRaw x)⁻¹ := by rfl
private lemma quarticNormConst_pos : 0 < quarticNormConst := inv_pos.mpr integral_quarticRaw_pos

/-- Normalized quartic-exponential probability density on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def quarticPreDensity (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  quarticNormConst * quarticRaw x
/-- Definitional formula for `quarticPreDensity`. -/
theorem quarticPreDensity_def :
    quarticPreDensity = fun x ↦ quarticNormConst * quarticRaw x := by rfl
/-- Pointwise evaluation of `quarticPreDensity`. -/
@[simp] theorem quarticPreDensity_apply (x : EuclideanSpace ℝ (Fin 1)) :
    quarticPreDensity x = quarticNormConst * quarticRaw x := by rfl

/-- Single-channel pre-change quartic-exponential density family. -/
noncomputable def quarticPreFamily : Unit → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ ↦ quarticPreDensity
/-- Definitional formula for `quarticPreFamily`. -/
theorem quarticPreFamily_def : quarticPreFamily = fun _ ↦ quarticPreDensity := by rfl
/-- Pointwise evaluation of `quarticPreFamily`. -/
@[simp] theorem quarticPreFamily_apply (i : Unit) (x : EuclideanSpace ℝ (Fin 1)) :
    quarticPreFamily i x = quarticPreDensity x := by rfl

/-- Single-channel standard normal post-change density family `𝓝(0, 1)`. -/
noncomputable def stdNormalPostFamily : Unit → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ ↦ InformationTheory.isotropicGaussianDensity 0 1
/-- Definitional formula for `stdNormalPostFamily`. -/
theorem stdNormalPostFamily_def :
    stdNormalPostFamily = fun _ ↦ InformationTheory.isotropicGaussianDensity 0 1 := by rfl
/-- Pointwise evaluation of `stdNormalPostFamily`. -/
@[simp] theorem stdNormalPostFamily_apply (i : Unit) (x : EuclideanSpace ℝ (Fin 1)) :
    stdNormalPostFamily i x = InformationTheory.isotropicGaussianDensity 0 1 x := by rfl

private noncomputable def quartic1 (t : ℝ) : ℝ := quarticNormConst * Real.exp (-t ^ 4 / 4)
private lemma quartic1_pos (t : ℝ) : 0 < quartic1 t := mul_pos quarticNormConst_pos (Real.exp_pos _)
private lemma quarticPre_eq_quartic1 (x : EuclideanSpace ℝ (Fin 1)) :
    quarticPreFamily () x = quartic1 (x 0) := rfl

private lemma hasDerivAt_quartic1 (t : ℝ) : HasDerivAt quartic1 ((-t ^ 3) * quartic1 t) t := by
  refine ((((hasDerivAt_id t).pow 4).neg.div_const 4).exp.const_mul
    quarticNormConst).congr_deriv ?_
  dsimp only [quartic1]; simp; ring

private lemma hasDerivAt_dq1_quartic (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -u ^ 3) (-3 * t ^ 2) t :=
  (((hasDerivAt_id t).pow 3).neg).congr_deriv (by simp)

private lemma contDiff_quartic1 : ContDiff ℝ 2 quartic1 :=
  contDiff_const.mul (Real.contDiff_exp.comp (((contDiff_id.pow 4).neg).div_const 4))

private lemma integrable_mul_quartic1 {φ : ℝ → ℝ} {C : ℝ}
    (hb : ∀ t, |φ t| ≤ C * (1 + |t| ^ 6)) (hφ : Continuous φ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0) * quartic1 (x 0)) := by
  let K : ℝ := quarticNormConst * Real.exp (1 / 4) * Real.sqrt (2 * Real.pi)
  have hK : 0 ≤ K := by positivity [quarticNormConst_pos, Real.pi_pos]
  refine ((integrable_mul_stdNormal1 (φ := fun t ↦ K * φ t) (C := K * C)
    (fun t ↦ by
      rw [abs_mul, abs_of_nonneg hK]
      exact (mul_le_mul_of_nonneg_left (hb t) hK).trans_eq (mul_assoc K C (1 + |t| ^ 6)).symm)
      (continuous_const.mul hφ)).mono
    ((hφ.comp continuous_coord0).mul (contDiff_quartic1.continuous.comp
      continuous_coord0)).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (quartic1_pos _).le,
    norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (stdNormal1_pos _).le]
  calc |φ (x 0)| * quartic1 (x 0)
      = |φ (x 0)| * (quarticNormConst * Real.exp (-(x 0) ^ 4 / 4)) := rfl
    _ ≤ |φ (x 0)| * (quarticNormConst * ((Real.exp (1 / 4) * Real.sqrt (2 * Real.pi)) *
          stdNormal1 (x 0))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (quarticRaw_le_mul_stdNormal1 (x 0)) quarticNormConst_pos.le)
          (abs_nonneg _)
    _ = |K * φ (x 0)| * stdNormal1 (x 0) := by
        rw [abs_mul, abs_of_nonneg hK]; dsimp [K]; ring

private lemma tendsto_abs_pow_mul_quartic1 {k : ℕ} (hk : k ≤ 6) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0| ^ k * quartic1 (x 0))
      (cocompact _) (𝓝 0) := by
  let K : ℝ := quarticNormConst * Real.exp (1 / 4) * Real.sqrt (2 * Real.pi)
  refine squeeze_zero (fun _ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (quartic1_pos _).le)
    (fun x ↦ ?_)
    (by simpa only [mul_zero] using (tendsto_abs_pow_mul_stdNormal1 hk).const_mul K)
  calc |x 0| ^ k * quartic1 (x 0)
      ≤ |x 0| ^ k * (quarticNormConst * ((Real.exp (1 / 4) * Real.sqrt (2 * Real.pi)) *
          stdNormal1 (x 0))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (quarticRaw_le_mul_stdNormal1 (x 0)) quarticNormConst_pos.le)
          (pow_nonneg (abs_nonneg _) _)
    _ = K * (|x 0| ^ k * stdNormal1 (x 0)) := by dsimp [K]; ring

/-- The quartic/normal pair `(quarticPreFamily, stdNormalPostFamily)` realizes
`IsChangePointFamily` on `canonicalObs`. -/
theorem isChangePointFamily_quartic :
    IsChangePointFamily quarticPreFamily stdNormalPostFamily canonicalObs
      (canonicalPreChangeMeasure quarticPreFamily)
      (canonicalChangePointMeasure quarticPreFamily stdNormalPostFamily) := by
  refine isChangePointFamily_canonical (fun _ ↦ (contDiff_quartic1.continuous.comp
      continuous_coord0).measurable)
    (fun _ x ↦ mul_nonneg quarticNormConst_pos.le (quarticRaw_pos x).le) (fun _ ↦ ?_)
    (fun _ ↦ (InformationTheory.contDiff_isotropicGaussianDensity zero_lt_one 0
      (n := 0)).continuous.measurable)
    (fun _ x ↦ InformationTheory.isotropicGaussianDensity_nonneg zero_lt_one 0 x)
    (fun _ ↦ InformationTheory.integral_isotropicGaussianDensity zero_lt_one 0)
  rw [quarticPreFamily_def, quarticPreDensity_def, integral_const_mul, quarticNormConst_def,
    inv_mul_cancel₀ integral_quarticRaw_pos.ne']

/-- Hyvärinen regularity holds for `(quarticPreFamily (), quarticPreFamily ())`. -/
theorem hasHyvarinenRegularity_quartic_ff :
    InformationTheory.HasHyvarinenRegularity (quarticPreFamily ()) (quarticPreFamily ()) := by
  refine hasHyvarinenRegularity_of_coord0 quarticPre_eq_quartic1 quarticPre_eq_quartic1
    quartic1_pos quartic1_pos contDiff_quartic1 (contDiff_quartic1.differentiable (by decide))
    hasDerivAt_quartic1 hasDerivAt_quartic1 hasDerivAt_dq1_quartic
    (integrable_mul_quartic1 (φ := fun t : ℝ ↦ (-t ^ 3) ^ 2) (C := 1) (fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _), show (-t ^ 3) ^ 2 = |t| ^ 6 by
        rw [neg_sq, show |t| ^ 6 = (|t| ^ 2) ^ 3 by ring, sq_abs]; ring, one_mul]
      exact le_add_of_nonneg_left zero_le_one) (by fun_prop))
    (integrable_mul_quartic1 (φ := fun t : ℝ ↦ (-t ^ 3) ^ 2) (C := 1) (fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _), show (-t ^ 3) ^ 2 = |t| ^ 6 by
        rw [neg_sq, show |t| ^ 6 = (|t| ^ 2) ^ 3 by ring, sq_abs]; ring, one_mul]
      exact le_add_of_nonneg_left zero_le_one) (by fun_prop))
    (integrable_mul_quartic1 (φ := fun t : ℝ ↦ -3 * t ^ 2) (C := 3) (fun t ↦ by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_pow]
      exact mul_le_mul_of_nonneg_left (abs_pow_le_one_add (by decide : 2 ≤ 6) t) (by norm_num))
      (by fun_prop))
    (integrable_mul_quartic1 (φ := fun t : ℝ ↦ (-t ^ 3) * (-t ^ 3) + -3 * t ^ 2) (C := 4)
      (fun t ↦ by
        have h6 : |(-t ^ 3) * (-t ^ 3)| ≤ 1 + |t| ^ 6 := by
          rw [abs_mul, abs_neg, abs_pow, ← pow_add]
          exact le_add_of_nonneg_left zero_le_one
        have h2 : |-3 * t ^ 2| ≤ 3 * (1 + |t| ^ 6) := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_pow]
          exact mul_le_mul_of_nonneg_left (abs_pow_le_one_add (by decide : 2 ≤ 6) t)
            (by norm_num)
        linarith [abs_add_le ((-t ^ 3) * (-t ^ 3)) (-3 * t ^ 2)]) (by fun_prop))
    (by simpa only [abs_mul, abs_of_pos (quartic1_pos _), abs_neg, abs_pow,
      mul_comm (quartic1 _)] using tendsto_abs_pow_mul_quartic1 (by decide : 3 ≤ 6))

/-- Hyvärinen regularity holds for `(quarticPreFamily (), stdNormalPostFamily ())`. -/
theorem hasHyvarinenRegularity_quartic_fg :
    InformationTheory.HasHyvarinenRegularity (quarticPreFamily ()) (stdNormalPostFamily ()) := by
  refine hasHyvarinenRegularity_of_coord0 quarticPre_eq_quartic1 stdNormal_eq_stdNormal1
    quartic1_pos stdNormal1_pos contDiff_quartic1 (contDiff_stdNormal1.differentiable (by decide))
    hasDerivAt_quartic1 hasDerivAt_stdNormal1
    (fun t ↦ ((hasDerivAt_id t).neg : HasDerivAt (fun u : ℝ ↦ -u) (-1) t))
    (integrable_mul_quartic1 (φ := fun t : ℝ ↦ (-t ^ 3) ^ 2) (C := 1) (fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _), show (-t ^ 3) ^ 2 = |t| ^ 6 by
        rw [neg_sq, show |t| ^ 6 = (|t| ^ 2) ^ 3 by ring, sq_abs]; ring, one_mul]
      exact le_add_of_nonneg_left zero_le_one) (by fun_prop))
    (integrable_mul_quartic1 (φ := fun t : ℝ ↦ (-t) ^ 2) (C := 1) (fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _), neg_sq, ← sq_abs, one_mul]
      exact abs_pow_le_one_add (by decide : 2 ≤ 6) t) (by fun_prop))
    (integrable_mul_quartic1 (φ := fun _ : ℝ ↦ (-1 : ℝ)) (C := 1) (fun t ↦ by
      rw [abs_neg, abs_one, one_mul]; exact le_add_of_nonneg_right (by positivity))
      continuous_const)
    (integrable_mul_quartic1 (φ := fun t : ℝ ↦ (-t ^ 3) * (-t) + (-1)) (C := 2) (fun t ↦ by
        have h4 : |(-t ^ 3) * (-t)| ≤ 1 + |t| ^ 6 := by
          simp only [abs_mul, abs_neg, abs_pow, ← pow_succ]
          exact abs_pow_le_one_add (by decide : 4 ≤ 6) t
        have h0 : |(-1 : ℝ)| ≤ 1 + |t| ^ 6 := by
          rw [abs_neg, abs_one]; exact le_add_of_nonneg_right (by positivity)
        linarith [abs_add_le ((-t ^ 3) * (-t)) (-1)]) (by fun_prop))
    (by simpa only [abs_mul, abs_of_pos (quartic1_pos _), abs_neg, mul_comm (quartic1 _),
      pow_one] using tendsto_abs_pow_mul_quartic1 (by decide : 1 ≤ 6))

/-- Hyvärinen regularity holds for `(stdNormalPostFamily (), quarticPreFamily ())`. -/
theorem hasHyvarinenRegularity_quartic_gf :
    InformationTheory.HasHyvarinenRegularity (stdNormalPostFamily ()) (quarticPreFamily ()) := by
  refine hasHyvarinenRegularity_of_coord0 stdNormal_eq_stdNormal1 quarticPre_eq_quartic1
    stdNormal1_pos quartic1_pos contDiff_stdNormal1 (contDiff_quartic1.differentiable (by decide))
    hasDerivAt_stdNormal1 hasDerivAt_quartic1 hasDerivAt_dq1_quartic
    (integrable_mul_stdNormal1 (φ := fun t : ℝ ↦ (-t) ^ 2) (C := 1) (fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _), neg_sq, ← sq_abs, one_mul]
      exact abs_pow_le_one_add (by decide : 2 ≤ 6) t) (by fun_prop))
    (integrable_mul_stdNormal1 (φ := fun t : ℝ ↦ (-t ^ 3) ^ 2) (C := 1) (fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _), show (-t ^ 3) ^ 2 = |t| ^ 6 by
        rw [neg_sq, show |t| ^ 6 = (|t| ^ 2) ^ 3 by ring, sq_abs]; ring, one_mul]
      exact le_add_of_nonneg_left zero_le_one) (by fun_prop))
    (integrable_mul_stdNormal1 (φ := fun t : ℝ ↦ -3 * t ^ 2) (C := 3) (fun t ↦ by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_pow]
      exact mul_le_mul_of_nonneg_left (abs_pow_le_one_add (by decide : 2 ≤ 6) t) (by norm_num))
      (by fun_prop))
    (integrable_mul_stdNormal1 (φ := fun t : ℝ ↦ (-t) * (-t ^ 3) + -3 * t ^ 2) (C := 4)
      (fun t ↦ by
        have h4 : |(-t) * (-t ^ 3)| ≤ 1 + |t| ^ 6 := by
          simp only [abs_mul, abs_neg, abs_pow, ← pow_succ']
          exact abs_pow_le_one_add (by decide : 4 ≤ 6) t
        have h2 : |-3 * t ^ 2| ≤ 3 * (1 + |t| ^ 6) := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_pow]
          exact mul_le_mul_of_nonneg_left (abs_pow_le_one_add (by decide : 2 ≤ 6) t)
            (by norm_num)
        linarith [abs_add_le ((-t) * (-t ^ 3)) (-3 * t ^ 2)]) (by fun_prop))
    (by simpa only [abs_mul, abs_of_pos (stdNormal1_pos _), abs_neg, abs_pow,
      mul_comm (stdNormal1 _)] using tendsto_abs_pow_mul_stdNormal1 (by decide : 3 ≤ 6))

/-- Hyvärinen regularity holds for `(stdNormalPostFamily (), stdNormalPostFamily ())`. -/
theorem hasHyvarinenRegularity_quartic_gg :
    InformationTheory.HasHyvarinenRegularity (stdNormalPostFamily ()) (stdNormalPostFamily ()) :=
  InformationTheory.hasHyvarinenRegularity_isotropicGaussianDensity zero_lt_one zero_lt_one 0 0

/-- Explicit Hyvärinen score of `quarticPreFamily ()` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem hyvarinenScore_quarticPre (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.hyvarinenScore (quarticPreFamily ()) x =
      (1 / 2 : ℝ) * (x 0) ^ 6 - 3 * (x 0) ^ 2 := by
  rw [hyvarinenScore_of_coord0 quarticPre_eq_quartic1 quartic1_pos hasDerivAt_quartic1
    hasDerivAt_dq1_quartic x]; ring

/-- Explicit Hyvärinen score of `stdNormalPostFamily ()` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem hyvarinenScore_stdNormalPost (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.hyvarinenScore (stdNormalPostFamily ()) x = (1 / 2 : ℝ) * (x 0) ^ 2 - 1 := by
  rw [stdNormalPostFamily_def,
    InformationTheory.hyvarinenScore_isotropicGaussianDensity zero_lt_one 0 x, sub_zero,
    norm_sq_euclid1]; ring

/-- Closed-form score difference `U(x) = (1 / 2) * (x 0)^6 - (7 / 2) * (x 0)^2 + 1`. -/
theorem scoreDiff_quartic (x : EuclideanSpace ℝ (Fin 1)) :
    scoreDiff quarticPreFamily stdNormalPostFamily () x =
      (1 / 2 : ℝ) * (x 0) ^ 6 - (7 / 2 : ℝ) * (x 0) ^ 2 + 1 := by
  rw [scoreDiff_apply, hyvarinenScore_quarticPre, hyvarinenScore_stdNormalPost]; ring

private lemma gradLog_quartic_ne_of_gt_one {x : EuclideanSpace ℝ (Fin 1)} (hx : 1 < x 0) :
    InformationTheory.gradLogDensity (quarticPreFamily ()) x ≠
      InformationTheory.gradLogDensity (stdNormalPostFamily ()) x := by
  intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  rw [gradLogDensity_of_coord0 quarticPre_eq_quartic1 quartic1_pos hasDerivAt_quartic1 x,
    stdNormalPostFamily_def,
    gradLogDensity_of_coord0 stdNormal_eq_stdNormal1 stdNormal1_pos hasDerivAt_stdNormal1 x] at h0
  simp only [PiLp.smul_apply, smul_eq_mul, InformationTheory.coordVec_apply, ↓reduceIte,
    mul_one] at h0
  have hsq : 1 < (x 0) ^ 2 := by nlinarith
  nlinarith

/-- Strict positivity of `D_F(quarticPreFamily () ‖ stdNormalPostFamily ())`. -/
theorem fisherDivergence_quartic_fg_pos :
    0 < InformationTheory.fisherDivergence (quarticPreFamily ()) (stdNormalPostFamily ()) :=
  fisherDivergence_pos_of_open hasHyvarinenRegularity_quartic_fg quarticPre_eq_quartic1
    quartic1_pos hasDerivAt_quartic1 (continuous_pow 3).neg
    (isOpen_lt continuous_const continuous_coord0)
    ⟨(2 : ℝ) • InformationTheory.coordVec 0, by simp [InformationTheory.coordVec_apply]⟩
    fun _ hx ↦ gradLog_quartic_ne_of_gt_one hx

/-- Strict positivity of `D_F(stdNormalPostFamily () ‖ quarticPreFamily ())`. -/
theorem fisherDivergence_quartic_gf_pos :
    0 < InformationTheory.fisherDivergence (stdNormalPostFamily ()) (quarticPreFamily ()) :=
  fisherDivergence_pos_of_open hasHyvarinenRegularity_quartic_gf
    (fun x ↦ by rw [stdNormalPostFamily_def]; exact stdNormal_eq_stdNormal1 x) stdNormal1_pos
    hasDerivAt_stdNormal1 continuous_id.neg (isOpen_lt continuous_const continuous_coord0)
    ⟨(2 : ℝ) • InformationTheory.coordVec 0, by simp [InformationTheory.coordVec_apply]⟩
    fun _ hx h ↦ gradLog_quartic_ne_of_gt_one hx h.symm

/-- For the quartic/normal model, `P_∞{U ≤ 0} < 1` holds strictly since `U(0) = 1 > 0`. -/
theorem prob_scoreDiff_le_zero_lt_one_quartic :
    canonicalPreChangeMeasure quarticPreFamily
      {ω | scoreDiff quarticPreFamily stdNormalPostFamily () (canonicalObs () 0 ω) ≤ 0} < 1 := by
  let hM := isChangePointFamily_quartic; have := hM.prob_inf
  let U_open : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x | 0 < scoreDiff quarticPreFamily stdNormalPostFamily () x}
  have hscore_cont : Continuous (scoreDiff quarticPreFamily stdNormalPostFamily ()) := by
    rw [show scoreDiff quarticPreFamily stdNormalPostFamily () = fun x : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * (x 0) ^ 6 - (7 / 2 : ℝ) * (x 0) ^ 2 + 1 from funext scoreDiff_quartic]
    exact (((continuous_const.mul (continuous_coord0.pow 6)).sub
      (continuous_const.mul (continuous_coord0.pow 2))).add continuous_const)
  have hpos : 0 < canonicalPreChangeMeasure quarticPreFamily (canonicalObs () 0 ⁻¹' U_open) := by
    rw [← Measure.map_apply (hM.measurable_obs () 0)
        (isOpen_lt continuous_const hscore_cont).measurableSet, hM.map_inf () 0]
    exact densityMeasure_pos_of_isOpen
      (contDiff_quartic1.continuous.comp continuous_coord0).measurable
      (fun x ↦ quartic1_pos (x 0)) (isOpen_lt continuous_const hscore_cont)
      ⟨0, by dsimp [U_open]; rw [scoreDiff_quartic]; norm_num⟩
  have hS_meas : MeasurableSet
      {ω | scoreDiff quarticPreFamily stdNormalPostFamily () (canonicalObs () 0 ω) ≤ 0} :=
    ((measurable_scoreDiff quarticPreFamily stdNormalPostFamily ()).comp
      (hM.measurable_obs () 0)) measurableSet_Iic
  have hcompl : {ω | scoreDiff quarticPreFamily stdNormalPostFamily () (canonicalObs () 0 ω) ≤ 0}ᶜ =
      canonicalObs () 0 ⁻¹' U_open := by ext ω; simp [U_open]
  rw [← compl_compl {ω | scoreDiff quarticPreFamily stdNormalPostFamily ()
      (canonicalObs () 0 ω) ≤ 0}, prob_compl_eq_one_sub hS_meas.compl, hcompl]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'

/-- For every `lam > 0`, the extended MGF `∫⁻ ENNReal.ofReal (exp (lam * U)) ∂P_∞` is `⊤`. -/
theorem lintegral_exp_mul_scoreDiff_eq_top_quartic {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * scoreDiff quarticPreFamily stdNormalPostFamily ()
      (canonicalObs () 0 ω))) ∂(canonicalPreChangeMeasure quarticPreFamily) = ⊤ := by
  let hM := isChangePointFamily_quartic
  let R : ℝ := max 3 (1 / lam + 1)
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | R ≤ x 0}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const continuous_coord0.measurable
  have hφ_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (lam * scoreDiff quarticPreFamily stdNormalPostFamily () x)) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_scoreDiff quarticPreFamily stdNormalPostFamily ()))
  have hf_meas : Measurable (quarticPreFamily ()) :=
    (contDiff_quartic1.continuous.comp continuous_coord0).measurable
  have hmap_eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam *
      scoreDiff quarticPreFamily stdNormalPostFamily () (canonicalObs () 0 ω)))
      ∂(canonicalPreChangeMeasure quarticPreFamily) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (lam *
        scoreDiff quarticPreFamily stdNormalPostFamily () x) * quarticPreFamily () x) := by
    rw [← lintegral_map hφ_meas.ennreal_ofReal (hM.measurable_obs () 0), hM.map_inf () 0,
      densityMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hf_meas.ennreal_ofReal
        hφ_meas.ennreal_ofReal]
    refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply]
    rw [quarticPre_eq_quartic1, ← ENNReal.ofReal_mul (quartic1_pos (x 0)).le, mul_comm]
  have hpt : ∀ x ∈ S, ENNReal.ofReal quarticNormConst ≤
      ENNReal.ofReal (Real.exp (lam * scoreDiff quarticPreFamily stdNormalPostFamily () x) *
        quarticPreFamily () x) := fun x hx ↦ ENNReal.ofReal_le_ofReal <| by
    have hxR : R ≤ x 0 := hx
    have hx3 : 3 ≤ x 0 := (le_max_left 3 _).trans hxR
    have hx_lam : 1 / lam ≤ x 0 := by
      linarith [(le_max_right (3 : ℝ) (1 / lam + 1)).trans hxR]
    have hx_sq : 9 ≤ (x 0) ^ 2 := by nlinarith
    have hU : (1 / 4 : ℝ) * (x 0) ^ 6 ≤ scoreDiff quarticPreFamily stdNormalPostFamily () x := by
      rw [scoreDiff_quartic]; have : 14 ≤ (x 0) ^ 4 := by nlinarith
      nlinarith [sq_nonneg (x 0)]
    have hlam_sq : 1 ≤ lam * (x 0) ^ 2 := by
      have h1 : 1 ≤ lam * x 0 := (div_le_iff₀' hlam).mp hx_lam
      nlinarith [sq_nonneg (x 0)]
    have hexp_ge0 : 0 ≤ lam * scoreDiff quarticPreFamily stdNormalPostFamily () x -
        (x 0) ^ 4 / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hU hlam.le
      nlinarith [show 0 ≤ (x 0) ^ 4 / 4 by positivity]
    have hmul : quarticNormConst * Real.exp (lam *
        scoreDiff quarticPreFamily stdNormalPostFamily () x - (x 0) ^ 4 / 4) =
        Real.exp (lam * scoreDiff quarticPreFamily stdNormalPostFamily () x) *
          quarticPreFamily () x := by
      rw [quarticPreFamily_apply, quarticPreDensity_apply, quarticRaw_apply, sub_eq_add_neg,
        neg_div, Real.exp_add]; ring
    rw [← hmul]; exact le_mul_of_one_le_right quarticNormConst_pos.le (Real.one_le_exp hexp_ge0)
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ENNReal.ofReal quarticNormConst * volume S := by
        rw [volume_ray_euclid1 R, ENNReal.mul_top (ENNReal.ofReal_pos.mpr quarticNormConst_pos).ne']
    _ = ∫⁻ _ in S, ENNReal.ofReal quarticNormConst := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in S, ENNReal.ofReal (Real.exp (lam *
          scoreDiff quarticPreFamily stdNormalPostFamily () x) * quarticPreFamily () x) :=
        setLIntegral_mono' hS_meas hpt
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (lam *
          scoreDiff quarticPreFamily stdNormalPostFamily () x) * quarticPreFamily () x) :=
        setLIntegral_le_lintegral _ _
    _ = _ := hmap_eq.symm

/-- For every `lam > 0`, `exp (lam * U(X₀))` is not `P_∞`-integrable on the quartic/normal model.
-/
theorem not_integrable_exp_mul_scoreDiff_quartic {lam : ℝ} (hlam : 0 < lam) :
    ¬ Integrable (fun ω ↦ Real.exp (lam * scoreDiff quarticPreFamily stdNormalPostFamily ()
      (canonicalObs () 0 ω))) (canonicalPreChangeMeasure quarticPreFamily) := fun hint ↦
  hint.2.ne <| by simpa only [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using
    lintegral_exp_mul_scoreDiff_eq_top_quartic hlam

/-- Under Lean's Bochner integral, `∫ exp (lam * U(X₀)) ∂P_∞ = 0` for every `lam > 0`. -/
theorem integral_exp_mul_scoreDiff_eq_zero_quartic {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, Real.exp (lam * scoreDiff quarticPreFamily stdNormalPostFamily ()
      (canonicalObs () 0 ω)) ∂(canonicalPreChangeMeasure quarticPreFamily) = 0 :=
  integral_undef (not_integrable_exp_mul_scoreDiff_quartic hlam)

/-- **Erratum 4 (`main.tex:930-934`, literal `lem:exist_lambda` part (a))**: On the 1D
quartic-exponential / normal model, all standing assumptions hold (`IsChangePointFamily`, all four
`HasHyvarinenRegularity` pairs, strict positivity of both Fisher divergences, and `P_∞{U ≤ 0} < 1`),
yet for every `lam > 0`, `exp (lam * U)` fails to be `P_∞`-integrable (extended integral `⊤`) and
its Bochner expectation is `0 ≠ 1`. -/
theorem literal_existLambda_a_false_quartic :
    IsChangePointFamily quarticPreFamily stdNormalPostFamily canonicalObs
      (canonicalPreChangeMeasure quarticPreFamily)
      (canonicalChangePointMeasure quarticPreFamily stdNormalPostFamily) ∧
      InformationTheory.HasHyvarinenRegularity (quarticPreFamily ()) (quarticPreFamily ()) ∧
      InformationTheory.HasHyvarinenRegularity (quarticPreFamily ()) (stdNormalPostFamily ()) ∧
      InformationTheory.HasHyvarinenRegularity (stdNormalPostFamily ()) (quarticPreFamily ()) ∧
      InformationTheory.HasHyvarinenRegularity (stdNormalPostFamily ()) (stdNormalPostFamily ()) ∧
      0 < InformationTheory.fisherDivergence (quarticPreFamily ()) (stdNormalPostFamily ()) ∧
      0 < InformationTheory.fisherDivergence (stdNormalPostFamily ()) (quarticPreFamily ()) ∧
      canonicalPreChangeMeasure quarticPreFamily
        {ω | scoreDiff quarticPreFamily stdNormalPostFamily () (canonicalObs () 0 ω) ≤ 0} < 1 ∧
      ∀ lam : ℝ, 0 < lam →
        ¬ Integrable (fun ω ↦ Real.exp (lam * scoreDiff quarticPreFamily stdNormalPostFamily ()
          (canonicalObs () 0 ω))) (canonicalPreChangeMeasure quarticPreFamily) ∧
        (∫ ω, Real.exp (lam * scoreDiff quarticPreFamily stdNormalPostFamily ()
          (canonicalObs () 0 ω)) ∂(canonicalPreChangeMeasure quarticPreFamily) = 0) ∧
        (∫ ω, Real.exp (lam * scoreDiff quarticPreFamily stdNormalPostFamily ()
          (canonicalObs () 0 ω)) ∂(canonicalPreChangeMeasure quarticPreFamily) ≠ 1) ∧
        (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * scoreDiff quarticPreFamily stdNormalPostFamily ()
          (canonicalObs () 0 ω))) ∂(canonicalPreChangeMeasure quarticPreFamily) = ⊤) :=
  ⟨isChangePointFamily_quartic, hasHyvarinenRegularity_quartic_ff,
    hasHyvarinenRegularity_quartic_fg, hasHyvarinenRegularity_quartic_gf,
    hasHyvarinenRegularity_quartic_gg, fisherDivergence_quartic_fg_pos,
    fisherDivergence_quartic_gf_pos, prob_scoreDiff_le_zero_lt_one_quartic, fun _ hlam ↦
    ⟨not_integrable_exp_mul_scoreDiff_quartic hlam,
      integral_exp_mul_scoreDiff_eq_zero_quartic hlam,
      by rw [integral_exp_mul_scoreDiff_eq_zero_quartic hlam]; exact zero_ne_one,
      lintegral_exp_mul_scoreDiff_eq_top_quartic hlam⟩⟩

end Erratum4

end Papers.arxiv_2511_03967
