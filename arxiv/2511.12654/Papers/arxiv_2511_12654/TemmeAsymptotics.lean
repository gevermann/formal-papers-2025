module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.TemmeCoefficients

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Uniform Temme Asymptotic Expansion of `Q(a, z)`

This module formalizes Appendix A, Lemma `Q representation` (`GinibreOvercrowdingRMTA2.tex`,
lines 940–950) of Offer Kopelevitch, *The Ginibre Ensemble Conditioned on an Overcrowding Event*
(`arXiv:2511.12654`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

In the source preprint (line 943), Lemma `Q representation` writes
$$Q(a, z) = \frac{1}{2}\mathrm{erfc}\bigl(-\eta\sqrt{a/2}\bigr) - R_a(\eta)$$
with $\eta = (\lambda - 1)\sqrt{2(\lambda - 1 - \log\lambda)/(\lambda - 1)^2}$ and $\lambda =
z / a$. For $\lambda > 1$ (where $\eta > 0$), $\frac{1}{2}\mathrm{erfc}(-\eta\sqrt{a/2})
\to 1$ while $Q(a, z) \to 0$ as $a \to \infty$ (witnessed by
`q_temme_sign_erratum_counterexample`). With the corrected signs (`+η√(a/2)` and `+ R_a(η)`),
we establish the uniform-in-`z ∈ (0, ∞)` asymptotic expansion of `R_a(η)` to every truncation
order `M : ℕ` in terms of the globally bounded smooth coefficients `temmeCoeff j : ℝ → ℝ`, together
with the `z → 0⁺` boundary limit.

## Main declarations

* `Papers.arxiv_2511_12654.q_temme_asymptotic_expansion`: uniform-in-`z ∈ (0, ∞)` asymptotic
  expansion of `temmeRemainder a z` to every truncation order `M : ℕ`.
* `Papers.arxiv_2511_12654.abs_temmeRemainder_uniform_le`: uniform `O(e^{-aη^2/2} / √a)`
  leading bound across all `z ∈ (0, ∞)` and `a ≥ 1`.
* `Papers.arxiv_2511_12654.q_temme_tendsto_zero`: boundary limit as `z → 0⁺`.
* `Papers.arxiv_2511_12654.q_temme_sign_erratum_counterexample`: finite and asymptotic
  counterexamples refuting the literal `-η√(a/2)` sign in `GinibreOvercrowdingRMTA2.tex:943`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open scoped BigOperators Interval

namespace Papers.arxiv_2511_12654

/-! ### 1. Change of Variables to Gaussian Integrals -/

private lemma integrable_exp_mul_linear_bound {h : ℝ → ℝ} (hc : Continuous h) {B a : ℝ}
    (ha : 0 < a) (hbd : ∀ s : ℝ, |h s| ≤ B * (1 + |s|)) :
    Integrable (fun s : ℝ ↦ Real.exp (-(1 / 2) * a * s ^ 2) * h s) := by
  have hb : 0 < a / 2 := by linarith
  have hmaj := ((integrable_exp_neg_mul_sq hb).add
    (integrable_mul_exp_neg_mul_sq hb).abs).const_mul |B|
  refine hmaj.mono' ((by fun_prop : Continuous fun s : ℝ ↦
      Real.exp (-(1 / 2) * a * s ^ 2) * h s).aestronglyMeasurable) (ae_of_all _ fun s ↦ ?_)
  have hle : B * (1 + |s|) ≤ |B| * (1 + |s|) :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
    abs_of_pos (Real.exp_pos _), show -(1 / 2 : ℝ) * a * s ^ 2 = -(a / 2) * s ^ 2 by ring]
  calc Real.exp (-(a / 2) * s ^ 2) * |h s|
      ≤ Real.exp (-(a / 2) * s ^ 2) * (|B| * (1 + |s|)) :=
        mul_le_mul_of_nonneg_left ((hbd s).trans hle) (Real.exp_pos _).le
    _ = |B| * (Real.exp (-(a / 2) * s ^ 2) + |s| * Real.exp (-(a / 2) * s ^ 2)) := by ring

private lemma temme_cov_Ioi {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    Real.upperIncompleteGamma a z =
      a ^ a * Real.exp (-a) *
        ∫ s in Ioi (temmeEta (z / a)), Real.exp (-(1 / 2) * a * s ^ 2) * temmeF 0 s := by
  have hza : 0 < z / a := div_pos hz ha
  have h1 :
      ∫ u in Ioi (Real.log (z / a)), Real.exp (-a * (Real.exp u - 1 - u)) =
        ∫ s in Ioi (temmeEta (z / a)), Real.exp (-(1 / 2) * a * s ^ 2) * temmeF 0 s := by
    rw [← temmeLogT_image_Ioi_temmeEta hza,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun s _ ↦ (hasDerivAt_temmeLogT s).hasDerivWithinAt) injective_temmeLogT.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [smul_eq_mul, abs_of_pos (temmeF_zero_pos s), temmeT_sub_one_sub_log s,
      show -a * ((1 / 2) * s ^ 2) = -(1 / 2) * a * s ^ 2 by ring, mul_comm]
  have himg2 : (fun u : ℝ ↦ Real.log a + u) '' Ioi (Real.log (z / a)) = Ioi (Real.log z) := by
    ext v; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_Ioi] at hu ⊢
      rw [Real.log_div hz.ne' ha.ne'] at hu
      linarith
    · intro hv
      refine ⟨v - Real.log a, ?_, by ring⟩
      rw [mem_Ioi] at hv ⊢
      rw [Real.log_div hz.ne' ha.ne']
      linarith
  have h2 :
      ∫ v in Ioi (Real.log z), Real.exp (a * v - Real.exp v) =
        a ^ a * Real.exp (-a) *
          ∫ u in Ioi (Real.log (z / a)), Real.exp (-a * (Real.exp u - 1 - u)) := by
    rw [← himg2, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ ((hasDerivAt_id' u).const_add (Real.log a)).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ add_left_cancel h), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [abs_of_pos one_pos, smul_eq_mul, one_mul, Real.exp_add, Real.exp_log ha,
      show a * (Real.log a + u) - a * Real.exp u =
        a * Real.log a + (-a) + (-a * (Real.exp u - 1 - u)) by ring,
      Real.exp_add, Real.exp_add, mul_comm a (Real.log a), ← Real.rpow_def_of_pos ha]
  have himg3 : Real.exp '' Ioi (Real.log z) = Ioi z := by
    ext x; constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_Ioi] at hv ⊢
      simpa [Real.exp_log hz] using Real.exp_lt_exp.mpr hv
    · intro hx
      rw [mem_Ioi] at hx
      refine ⟨Real.log x, ?_, Real.exp_log (hz.trans hx)⟩
      rw [mem_Ioi]
      exact Real.log_lt_log hz hx
  have h3 :
      Real.upperIncompleteGamma a z = ∫ v in Ioi (Real.log z), Real.exp (a * v - Real.exp v) := by
    rw [Real.upperIncompleteGamma_eq_integral hz.le, ← himg3,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun v _ ↦ (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [abs_of_pos (Real.exp_pos v), smul_eq_mul,
      Real.rpow_def_of_pos (Real.exp_pos v), Real.log_exp, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [h3, h2, h1]

private lemma temme_cov_univ {a : ℝ} (ha : 0 < a) :
    Real.Gamma a =
      a ^ a * Real.exp (-a) * ∫ s : ℝ, Real.exp (-(1 / 2) * a * s ^ 2) * temmeF 0 s := by
  have h1 :
      ∫ u : ℝ, Real.exp (-a * (Real.exp u - 1 - u)) =
        ∫ s : ℝ, Real.exp (-(1 / 2) * a * s ^ 2) * temmeF 0 s := by
    conv_lhs =>
      rw [← Measure.restrict_univ (μ := volume), ← temmeLogT_image_univ,
        integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
          (fun s _ ↦ (hasDerivAt_temmeLogT s).hasDerivWithinAt) injective_temmeLogT.injOn,
        Measure.restrict_univ]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    rw [smul_eq_mul, abs_of_pos (temmeF_zero_pos s), temmeT_sub_one_sub_log s,
      show -a * ((1 / 2) * s ^ 2) = -(1 / 2) * a * s ^ 2 by ring, mul_comm]
  have himg2 : (fun u : ℝ ↦ Real.log a + u) '' univ = univ := by
    ext v; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨v - Real.log a, trivial, by ring⟩⟩
  have h2 :
      ∫ v : ℝ, Real.exp (a * v - Real.exp v) =
        a ^ a * Real.exp (-a) * ∫ u : ℝ, Real.exp (-a * (Real.exp u - 1 - u)) := by
    conv_lhs =>
      rw [← Measure.restrict_univ (μ := volume), ← himg2,
        integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
          (fun u _ ↦ ((hasDerivAt_id' u).const_add (Real.log a)).hasDerivWithinAt)
          (fun _ _ _ _ h ↦ add_left_cancel h),
        Measure.restrict_univ]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [abs_of_pos one_pos, smul_eq_mul, one_mul, Real.exp_add, Real.exp_log ha,
      show a * (Real.log a + u) - a * Real.exp u =
        a * Real.log a + (-a) + (-a * (Real.exp u - 1 - u)) by ring,
      Real.exp_add, Real.exp_add, mul_comm a (Real.log a), ← Real.rpow_def_of_pos ha]
  have himg3 : Real.exp '' univ = Ioi (0 : ℝ) := Set.image_univ.trans Real.range_exp
  have h3 : Real.Gamma a = ∫ v : ℝ, Real.exp (a * v - Real.exp v) := by
    rw [← Real.upperIncompleteGamma_zero_right ha, Real.upperIncompleteGamma_eq_integral le_rfl,
      ← himg3, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun v _ ↦ (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn,
      Measure.restrict_univ]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [abs_of_pos (Real.exp_pos v), smul_eq_mul,
      Real.rpow_def_of_pos (Real.exp_pos v), Real.log_exp, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [h3, h2, h1]

/-! ### 2. Repeated Integration by Parts on Half-Lines and `ℝ` -/

private def temmeJPlus (f : ℝ → ℝ) (η a : ℝ) : ℝ :=
  Real.sqrt (a / (2 * Real.pi)) * ∫ s in Ioi η, Real.exp (-(1 / 2) * a * s ^ 2) * f s

private def temmeJMinus (f : ℝ → ℝ) (η a : ℝ) : ℝ :=
  Real.sqrt (a / (2 * Real.pi)) * ∫ s in Iio η, Real.exp (-(1 / 2) * a * s ^ 2) * f s

private def temmeJFull (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  Real.sqrt (a / (2 * Real.pi)) * ∫ s : ℝ, Real.exp (-(1 / 2) * a * s ^ 2) * f s

private def temmePhi (η a : ℝ) : ℝ :=
  (1 / 2 : ℝ) * TauCeti.Real.erfc (η * Real.sqrt (a / 2))

private def temmeGammaStar (a : ℝ) : ℝ :=
  temmeJFull (temmeF 0) a

private lemma temmeGammaStar_eq {a : ℝ} (ha : 0 < a) :
    temmeGammaStar a =
      Real.Gamma a / (Real.sqrt (2 * Real.pi) * a ^ (a - 1 / 2) * Real.exp (-a)) := by
  have hG := temme_cov_univ ha
  have hsqrt_eq : Real.sqrt (a / (2 * Real.pi)) = a / (Real.sqrt (2 * Real.pi) * Real.sqrt a) := by
    rw [Real.sqrt_div ha.le, Real.sqrt_mul zero_le_two]
    have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    field_simp [hsa]
    rw [Real.sq_sqrt ha.le]
  have hapow : a ^ a = a ^ (a - 1 / 2) * Real.sqrt a := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha]
    congr 1; ring
  dsimp only [temmeGammaStar, temmeJFull]
  rw [hG, hsqrt_eq, hapow]
  have hne1 : a ^ (a - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hne2 : Real.exp (-a) ≠ 0 := (Real.exp_pos _).ne'
  have hne3 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hne4 : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  field_simp [ha.ne', hne1, hne2, hne3, hne4]
  rw [Real.sq_sqrt ha.le]

private lemma one_lt_temmeGammaStar {a : ℝ} (ha : 0 < a) : 1 < temmeGammaStar a := by
  rw [temmeGammaStar_eq ha, one_lt_div (by positivity)]
  exact Real.sqrt_two_pi_mul_rpow_lt_Gamma ha

private lemma temmePhi_eq_JPlus {a : ℝ} (ha : 0 < a) (η : ℝ) :
    temmeJPlus (fun _ ↦ 1) η a = temmePhi η a := by
  have hsqrt : 0 < Real.sqrt (a / 2) := Real.sqrt_pos.mpr (by positivity)
  have hcov :
      ∫ t in Ioi (η * Real.sqrt (a / 2)), Real.exp (-t ^ 2) =
        Real.sqrt (a / 2) * ∫ s in Ioi η, Real.exp (-(1 / 2) * a * s ^ 2) := by
    have h := integral_comp_mul_right_Ioi (fun t : ℝ ↦ Real.exp (-t ^ 2)) η hsqrt
    rw [smul_eq_mul] at h
    have hcongr : (fun s : ℝ ↦ Real.exp (-(s * Real.sqrt (a / 2)) ^ 2)) =
        fun s ↦ Real.exp (-(1 / 2) * a * s ^ 2) := by
      ext s; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring_nf
    rw [hcongr] at h
    have h1 := congrArg (Real.sqrt (a / 2) * ·) h
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul] at h1
    exact h1.symm
  have hIoi := TauCeti.Real.integral_Ioi_exp_neg_sq (η * Real.sqrt (a / 2))
  rw [hcov] at hIoi
  have hmul : Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (a / 2) = 1 / Real.sqrt Real.pi := by
    rw [← Real.sqrt_div (by positivity),
      show a / (2 * Real.pi) / (a / 2) = Real.pi⁻¹ by field_simp [ha.ne', Real.pi_ne_zero],
      Real.sqrt_inv, one_div]
  dsimp only [temmeJPlus, temmePhi]
  simp_rw [mul_one]
  calc Real.sqrt (a / (2 * Real.pi)) * ∫ s in Ioi η, Real.exp (-(1 / 2) * a * s ^ 2)
      = (Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (a / 2)) *
          (Real.sqrt (a / 2) * ∫ s in Ioi η, Real.exp (-(1 / 2) * a * s ^ 2)) := by
        field_simp [hsqrt.ne']
    _ = (1 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2 *
          TauCeti.Real.erfc (η * Real.sqrt (a / 2))) := by
        rw [hmul, hIoi]
    _ = (1 / 2 : ℝ) * TauCeti.Real.erfc (η * Real.sqrt (a / 2)) := by
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma gaussian_full_norm {a : ℝ} (ha : 0 < a) : temmeJFull (fun _ ↦ 1) a = 1 := by
  dsimp only [temmeJFull]
  simp_rw [mul_one, show ∀ s : ℝ, -(1 / 2 : ℝ) * a * s ^ 2 = -(a / 2) * s ^ 2 by
    intro s; ring]
  rw [integral_gaussian (a / 2), ← Real.sqrt_mul (by positivity),
    show a / (2 * Real.pi) * (Real.pi / (a / 2)) = 1 by field_simp [ha.ne', Real.pi_ne_zero],
    Real.sqrt_one]

private lemma temmeJPlus_add_temmeJMinus {f : ℝ → ℝ} (hf : Continuous f) {B a : ℝ}
    (ha : 0 < a) (hbd : ∀ s : ℝ, |f s| ≤ B * (1 + |s|)) (η : ℝ) :
    temmeJPlus f η a + temmeJMinus f η a = temmeJFull f a := by
  have hint := integrable_exp_mul_linear_bound hf ha hbd
  have hdisj : Disjoint (Iio η) (Ioi η) :=
    disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr (mem_Iio.mp hx1).le (mem_Ioi.mp hx2)
  have hunion := setIntegral_union hdisj measurableSet_Ioi
    hint.integrableOn hint.integrableOn
  have hcompl : Iio η ∪ Ioi η = ({η} : Set ℝ)ᶜ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  rw [hcompl, restrict_compl_singleton] at hunion
  dsimp only [temmeJPlus, temmeJMinus, temmeJFull]
  rw [hunion]
  ring

private lemma one_sub_temmePhi_eq_JMinus {a : ℝ} (ha : 0 < a) (η : ℝ) :
    temmeJMinus (fun _ ↦ 1) η a = 1 - temmePhi η a := by
  have hadd := temmeJPlus_add_temmeJMinus continuous_const ha (B := 1)
    (fun s ↦ by rw [abs_one]; linarith [abs_nonneg s]) η
  rw [temmePhi_eq_JPlus ha η, gaussian_full_norm ha] at hadd
  linarith

private lemma q_eq_inv_gammaStar_mul_JPlus {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    Real.regularizedUpperGamma a z =
      (temmeGammaStar a)⁻¹ * temmeJPlus (temmeF 0) (temmeEta (z / a)) a := by
  have hQ := Real.regularizedUpperGamma_of_pos_left ha z
  have hcov := temme_cov_Ioi ha hz
  have hG := temme_cov_univ ha
  have hne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hgs_ne : temmeGammaStar a ≠ 0 := (zero_lt_one.trans (one_lt_temmeGammaStar ha)).ne'
  have hsqrt_ne : Real.sqrt (a / (2 * Real.pi)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpow_ne : a ^ a * Real.exp (-a) ≠ 0 := by positivity
  rw [hQ, hcov]
  dsimp only [temmeGammaStar, temmeJPlus, temmeJFull] at hgs_ne ⊢
  rw [hG] at hne ⊢
  field_simp [hsqrt_ne, hpow_ne]

private lemma one_sub_q_eq_inv_gammaStar_mul_JMinus {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    1 - Real.regularizedUpperGamma a z =
      (temmeGammaStar a)⁻¹ * temmeJMinus (temmeF 0) (temmeEta (z / a)) a := by
  obtain ⟨B, _, hbd⟩ := temmeF_linear_bound 0
  have hadd := temmeJPlus_add_temmeJMinus (contDiff_temmeF 0).continuous ha hbd
    (temmeEta (z / a))
  have hgs_ne : temmeGammaStar a ≠ 0 := (zero_lt_one.trans (one_lt_temmeGammaStar ha)).ne'
  rw [q_eq_inv_gammaStar_mul_JPlus ha hz]
  change _ = (temmeGammaStar a)⁻¹ * temmeJMinus (temmeF 0) (temmeEta (z / a)) a
  have h1 : temmeJFull (temmeF 0) a = temmeGammaStar a := rfl
  rw [h1] at hadd
  field_simp [hgs_ne]
  linarith

private lemma temme_ibp_Ioi {k : ℕ} {a : ℝ} (ha : 0 < a) (η : ℝ) :
    temmeJPlus (temmeF k) η a =
      temmeF k 0 * temmePhi η a +
        (Real.exp (-(1 / 2) * a * η ^ 2) / Real.sqrt (2 * Real.pi * a)) * temmeG k η +
        (1 / a) * temmeJPlus (temmeF (k + 1)) η a := by
  obtain ⟨Bf, _, hBfd⟩ := temmeF_linear_bound (k + 1)
  obtain ⟨Bg, hBg, hBgd⟩ := temmeG_bounded k
  let u : ℝ → ℝ := fun s ↦ -Real.exp (-(1 / 2) * a * s ^ 2) / a
  let u' : ℝ → ℝ := fun s ↦ s * Real.exp (-(1 / 2) * a * s ^ 2)
  let v : ℝ → ℝ := temmeG k
  let v' : ℝ → ℝ := temmeF (k + 1)
  have hu : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦
    (((hasDerivAt_pow 2 s).const_mul (-(1 / 2 : ℝ) * a)).exp.neg.div_const a).congr_deriv
      (by dsimp only [u']; field_simp [ha.ne']; ring)
  have hv : ∀ s : ℝ, HasDerivAt v (v' s) s := hasDerivAt_temmeG k
  have huv'_int : IntegrableOn (u * v') (Ioi η) := by
    have h1 := (integrable_exp_mul_linear_bound (contDiff_temmeF (k + 1)).continuous ha
      hBfd).const_mul (-1 / a)
    exact (h1.congr (ae_of_all _ fun s ↦ by dsimp only [Pi.mul_apply, u, v']; ring)).integrableOn
  have hu'v_int : IntegrableOn (u' * v) (Ioi η) := by
    have hb : 0 < a / 2 := by linarith
    refine ((integrable_mul_exp_neg_mul_sq hb).abs.const_mul Bg).integrableOn.mono'
      (((by fun_prop : Continuous u').mul
        (contDiff_temmeG k).continuous).aestronglyMeasurable.restrict)
      (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, mul_comm Bg]
    dsimp only [u', v]
    rw [show -(1 / 2 : ℝ) * a * s ^ 2 = -(a / 2) * s ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (hBgd s) (abs_nonneg _)
  have huv_top : Tendsto (u * v) atTop (𝓝 0) := by
    have hsq : Tendsto (fun s : ℝ ↦ s ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hlim : Tendsto (fun s : ℝ ↦ (Bg / a) * Real.exp (-(a / 2) * s ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (hsq.const_mul_atTop_of_neg (by linarith : -(a / 2) < 0))).const_mul (Bg / a)
    refine squeeze_zero_norm (fun s ↦ ?_) hlim
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    dsimp only [u, v]
    rw [abs_div, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos ha,
      show -(1 / 2 : ℝ) * a * s ^ 2 = -(a / 2) * s ^ 2 by ring]
    calc Real.exp (-(a / 2) * s ^ 2) / a * |temmeG k s|
        ≤ Real.exp (-(a / 2) * s ^ 2) / a * Bg := by gcongr; exact hBgd s
      _ = Bg / a * Real.exp (-(a / 2) * s ^ 2) := by ring
  have huv_lim : Tendsto (u * v) (𝓝[>] η) (𝓝 (u η * v η)) :=
    (((by fun_prop : Continuous u).mul (contDiff_temmeG k).continuous).continuousAt (x := η)
      ).tendsto.mono_left nhdsWithin_le_nhds
  have hIBP := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul
    (fun s _ ↦ hu s) (fun s _ ↦ hv s) huv'_int hu'v_int huv_lim huv_top
  have hpt : ∀ s : ℝ, Real.exp (-(1 / 2) * a * s ^ 2) * temmeF k s =
      temmeF k 0 * Real.exp (-(1 / 2) * a * s ^ 2) + u' s * v s := fun s ↦ by
    have hm := mul_temmeG_eq k s
    dsimp only [u', v]
    linear_combination -Real.exp (-(1 / 2) * a * s ^ 2) * hm
  have hG_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-(1 / 2) * a * s ^ 2)) (Ioi η) :=
    ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).congr
      (ae_of_all _ fun s ↦ by ring_nf)).integrableOn
  have hF_Ioi :
      ∫ s in Ioi η, Real.exp (-(1 / 2) * a * s ^ 2) * temmeF k s =
        (temmeF k 0 * ∫ s in Ioi η, Real.exp (-(1 / 2) * a * s ^ 2)) +
          ∫ s in Ioi η, u' s * v s := by
    have hu'v_int' : IntegrableOn (fun s ↦ u' s * v s) (Ioi η) := hu'v_int
    rw [setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ hpt s,
      integral_add (hG_int.const_mul (temmeF k 0)) hu'v_int', integral_const_mul]
  have hIoi_u : ∫ s in Ioi η, u s * v' s =
      -(1 / a) * ∫ s in Ioi η, Real.exp (-(1 / 2) * a * s ^ 2) * temmeF (k + 1) s := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by dsimp only [u, v']; ring
  have hsqrt_div : Real.sqrt (a / (2 * Real.pi)) / a = 1 / Real.sqrt (2 * Real.pi * a) := by
    nth_rw 2 [← Real.sqrt_sq ha.le]
    rw [← Real.sqrt_div (by positivity), div_div,
      show a / (2 * Real.pi * a ^ 2) = 1 / (2 * Real.pi * a) by
        field_simp [ha.ne', Real.pi_ne_zero],
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  dsimp only [temmeJPlus]
  rw [hF_Ioi, mul_add]
  change _ = _
  rw [show Real.sqrt (a / (2 * Real.pi)) *
      (temmeF k 0 * ∫ s in Ioi η, Real.exp (-(1 / 2) * a * s ^ 2)) =
      temmeF k 0 * temmePhi η a by
    rw [← temmePhi_eq_JPlus ha η, temmeJPlus]; simp_rw [mul_one]; ring]
  change ∫ s in Ioi η, u s * v' s = 0 - u η * v η - ∫ s in Ioi η, u' s * v s at hIBP
  have h_u'v : Real.sqrt (a / (2 * Real.pi)) * ∫ s in Ioi η, u' s * v s =
      Real.sqrt (a / (2 * Real.pi)) * (-(u η * v η)) -
        Real.sqrt (a / (2 * Real.pi)) * ∫ s in Ioi η, u s * v' s := by
    linear_combination Real.sqrt (a / (2 * Real.pi)) * hIBP
  rw [h_u'v, hIoi_u]
  dsimp only [u, v]
  rw [show Real.sqrt (a / (2 * Real.pi)) * -(-Real.exp (-(1 / 2) * a * η ^ 2) / a * temmeG k η) =
      (Real.sqrt (a / (2 * Real.pi)) / a) * Real.exp (-(1 / 2) * a * η ^ 2) * temmeG k η by ring,
    hsqrt_div]
  ring

private lemma temme_ibp_Iio {k : ℕ} {a : ℝ} (ha : 0 < a) (η : ℝ) :
    temmeJMinus (temmeF k) η a =
      temmeF k 0 * (1 - temmePhi η a) -
        (Real.exp (-(1 / 2) * a * η ^ 2) / Real.sqrt (2 * Real.pi * a)) * temmeG k η +
        (1 / a) * temmeJMinus (temmeF (k + 1)) η a := by
  obtain ⟨Bf, _, hBfd⟩ := temmeF_linear_bound (k + 1)
  obtain ⟨Bg, hBg, hBgd⟩ := temmeG_bounded k
  let u : ℝ → ℝ := fun s ↦ -Real.exp (-(1 / 2) * a * s ^ 2) / a
  let u' : ℝ → ℝ := fun s ↦ s * Real.exp (-(1 / 2) * a * s ^ 2)
  let v : ℝ → ℝ := temmeG k
  let v' : ℝ → ℝ := temmeF (k + 1)
  have hu : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦
    (((hasDerivAt_pow 2 s).const_mul (-(1 / 2 : ℝ) * a)).exp.neg.div_const a).congr_deriv
      (by dsimp only [u']; field_simp [ha.ne']; ring)
  have hv : ∀ s : ℝ, HasDerivAt v (v' s) s := hasDerivAt_temmeG k
  have huv'_int : IntegrableOn (u * v') (Iic η) := by
    have h1 := (integrable_exp_mul_linear_bound (contDiff_temmeF (k + 1)).continuous ha
      hBfd).const_mul (-1 / a)
    exact (h1.congr (ae_of_all _ fun s ↦ by dsimp only [Pi.mul_apply, u, v']; ring)).integrableOn
  have hu'v_int : IntegrableOn (u' * v) (Iic η) := by
    have hb : 0 < a / 2 := by linarith
    refine ((integrable_mul_exp_neg_mul_sq hb).abs.const_mul Bg).integrableOn.mono'
      (((by fun_prop : Continuous u').mul
        (contDiff_temmeG k).continuous).aestronglyMeasurable.restrict)
      (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, mul_comm Bg]
    dsimp only [u', v]
    rw [show -(1 / 2 : ℝ) * a * s ^ 2 = -(a / 2) * s ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (hBgd s) (abs_nonneg _)
  have huv_bot : Tendsto (u * v) atBot (𝓝 0) := by
    have hsq : Tendsto (fun s : ℝ ↦ s ^ 2) atBot atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop).congr fun s ↦ by simp
    have hlim : Tendsto (fun s : ℝ ↦ (Bg / a) * Real.exp (-(a / 2) * s ^ 2)) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (hsq.const_mul_atTop_of_neg (by linarith : -(a / 2) < 0))).const_mul (Bg / a)
    refine squeeze_zero_norm (fun s ↦ ?_) hlim
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    dsimp only [u, v]
    rw [abs_div, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos ha,
      show -(1 / 2 : ℝ) * a * s ^ 2 = -(a / 2) * s ^ 2 by ring]
    calc Real.exp (-(a / 2) * s ^ 2) / a * |temmeG k s|
        ≤ Real.exp (-(a / 2) * s ^ 2) / a * Bg := by gcongr; exact hBgd s
      _ = Bg / a * Real.exp (-(a / 2) * s ^ 2) := by ring
  have huv_lim : Tendsto (u * v) (𝓝[<] η) (𝓝 (u η * v η)) :=
    (((by fun_prop : Continuous u).mul (contDiff_temmeG k).continuous).continuousAt (x := η)
      ).tendsto.mono_left nhdsWithin_le_nhds
  have hIBP := MeasureTheory.integral_Iic_mul_deriv_eq_deriv_mul
    (fun s _ ↦ hu s) (fun s _ ↦ hv s) huv'_int hu'v_int huv_lim huv_bot
  have hpt : ∀ s : ℝ, Real.exp (-(1 / 2) * a * s ^ 2) * temmeF k s =
      temmeF k 0 * Real.exp (-(1 / 2) * a * s ^ 2) + u' s * v s := fun s ↦ by
    have hm := mul_temmeG_eq k s
    dsimp only [u', v]
    linear_combination -Real.exp (-(1 / 2) * a * s ^ 2) * hm
  have hG_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-(1 / 2) * a * s ^ 2)) (Iic η) :=
    ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).congr
      (ae_of_all _ fun s ↦ by ring_nf)).integrableOn
  have hF_Iic :
      ∫ s in Iic η, Real.exp (-(1 / 2) * a * s ^ 2) * temmeF k s =
        (temmeF k 0 * ∫ s in Iic η, Real.exp (-(1 / 2) * a * s ^ 2)) +
          ∫ s in Iic η, u' s * v s := by
    have hu'v_int' : IntegrableOn (fun s ↦ u' s * v s) (Iic η) := hu'v_int
    rw [setIntegral_congr_fun measurableSet_Iic fun s _ ↦ hpt s,
      integral_add (hG_int.const_mul (temmeF k 0)) hu'v_int', integral_const_mul]
  have hIic_u : ∫ s in Iic η, u s * v' s =
      -(1 / a) * ∫ s in Iic η, Real.exp (-(1 / 2) * a * s ^ 2) * temmeF (k + 1) s := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by dsimp only [u, v']; ring
  have hsqrt_div : Real.sqrt (a / (2 * Real.pi)) / a = 1 / Real.sqrt (2 * Real.pi * a) := by
    nth_rw 2 [← Real.sqrt_sq ha.le]
    rw [← Real.sqrt_div (by positivity), div_div,
      show a / (2 * Real.pi * a ^ 2) = 1 / (2 * Real.pi * a) by
        field_simp [ha.ne', Real.pi_ne_zero],
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  dsimp only [temmeJMinus]
  rw [setIntegral_congr_set Iio_ae_eq_Iic, setIntegral_congr_set Iio_ae_eq_Iic, hF_Iic, mul_add]
  have hphi :
      Real.sqrt (a / (2 * Real.pi)) *
        (temmeF k 0 * ∫ s in Iic η, Real.exp (-(1 / 2) * a * s ^ 2)) =
      temmeF k 0 * (1 - temmePhi η a) := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic, ← one_sub_temmePhi_eq_JMinus ha η, temmeJMinus]
    simp_rw [mul_one]; ring
  rw [hphi]
  change ∫ s in Iic η, u s * v' s = u η * v η - 0 - ∫ s in Iic η, u' s * v s at hIBP
  have h_u'v : Real.sqrt (a / (2 * Real.pi)) * ∫ s in Iic η, u' s * v s =
      Real.sqrt (a / (2 * Real.pi)) * (u η * v η) -
        Real.sqrt (a / (2 * Real.pi)) * ∫ s in Iic η, u s * v' s := by
    linear_combination Real.sqrt (a / (2 * Real.pi)) * hIBP
  rw [h_u'v, hIic_u]
  dsimp only [u, v]
  rw [show Real.sqrt (a / (2 * Real.pi)) * (-Real.exp (-(1 / 2) * a * η ^ 2) / a * temmeG k η) =
      -(Real.sqrt (a / (2 * Real.pi)) / a) * Real.exp (-(1 / 2) * a * η ^ 2) * temmeG k η by ring,
    hsqrt_div]
  ring

private lemma temme_ibp_full {k : ℕ} {a : ℝ} (ha : 0 < a) :
    temmeJFull (temmeF k) a = temmeF k 0 + (1 / a) * temmeJFull (temmeF (k + 1)) a := by
  obtain ⟨Bf, _, hBfd⟩ := temmeF_linear_bound k
  obtain ⟨Bf1, _, hBf1d⟩ := temmeF_linear_bound (k + 1)
  have h1 := temme_ibp_Ioi ha 0 (k := k)
  have h2 := temme_ibp_Iio ha 0 (k := k)
  have hadd0 := temmeJPlus_add_temmeJMinus (contDiff_temmeF k).continuous ha hBfd 0
  have hadd1 := temmeJPlus_add_temmeJMinus (contDiff_temmeF (k + 1)).continuous ha hBf1d 0
  calc temmeJFull (temmeF k) a
      = temmeJPlus (temmeF k) 0 a + temmeJMinus (temmeF k) 0 a := hadd0.symm
    _ = temmeF k 0 + (1 / a) * (temmeJPlus (temmeF (k + 1)) 0 a +
          temmeJMinus (temmeF (k + 1)) 0 a) := by rw [h1, h2]; ring
    _ = temmeF k 0 + (1 / a) * temmeJFull (temmeF (k + 1)) a := by rw [hadd1]

private lemma temme_expand_Ioi (K : ℕ) {a : ℝ} (ha : 0 < a) (η : ℝ) :
    temmeJPlus (temmeF 0) η a =
      (∑ k ∈ Finset.range K, temmeF k 0 / a ^ k) * temmePhi η a +
        (Real.exp (-(1 / 2) * a * η ^ 2) / Real.sqrt (2 * Real.pi * a)) *
          (∑ k ∈ Finset.range K, temmeG k η / a ^ k) +
        (1 / a ^ K) * temmeJPlus (temmeF K) η a := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih, temme_ibp_Ioi ha η (k := K), Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
    field_simp [ha.ne']
    ring

private lemma temme_expand_Iio (K : ℕ) {a : ℝ} (ha : 0 < a) (η : ℝ) :
    temmeJMinus (temmeF 0) η a =
      (∑ k ∈ Finset.range K, temmeF k 0 / a ^ k) * (1 - temmePhi η a) -
        (Real.exp (-(1 / 2) * a * η ^ 2) / Real.sqrt (2 * Real.pi * a)) *
          (∑ k ∈ Finset.range K, temmeG k η / a ^ k) +
        (1 / a ^ K) * temmeJMinus (temmeF K) η a := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih, temme_ibp_Iio ha η (k := K), Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
    field_simp [ha.ne']
    ring

private lemma temme_expand_full (K : ℕ) {a : ℝ} (ha : 0 < a) :
    temmeGammaStar a =
      ∑ k ∈ Finset.range K, temmeF k 0 / a ^ k + (1 / a ^ K) * temmeJFull (temmeF K) a := by
  change temmeJFull (temmeF 0) a = _
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih, temme_ibp_full ha (k := K), Finset.sum_range_succ, pow_succ]
    field_simp [ha.ne']
    ring

/-! ### 3. Tail Gaussian Bounds and Truncation Algebra -/

private lemma temmePhi_le_half_exp {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η) :
    0 ≤ temmePhi η a ∧ temmePhi η a ≤ (1 / 2) * Real.exp (-(1 / 2) * a * η ^ 2) := by
  refine ⟨mul_nonneg (by norm_num) (TauCeti.Real.erfc_pos _).le, ?_⟩
  rw [← temmePhi_eq_JPlus ha η, temmeJPlus]
  have himg : (fun t : ℝ ↦ η + t) '' Ioi 0 = Ioi η := by
    ext s; constructor
    · rintro ⟨t, ht, rfl⟩; rw [mem_Ioi] at ht ⊢; linarith
    · intro hs; rw [mem_Ioi] at hs; exact ⟨s - η, by rw [mem_Ioi]; linarith, by ring⟩
  have hshift :
      ∫ s in Ioi η, Real.exp (-(1 / 2) * a * s ^ 2) * 1 =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2) * a * (η + t) ^ 2) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ ((hasDerivAt_id' t).const_add η).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ add_left_cancel h)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp
  have hmono :
      ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2) * a * (η + t) ^ 2) ≤
        Real.exp (-(1 / 2) * a * η ^ 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2) * a * t ^ 2) := by
    have hb : 0 < a / 2 := by linarith
    have hint2 : IntegrableOn
        (fun t : ℝ ↦ Real.exp (-(1 / 2) * a * η ^ 2) * Real.exp (-(1 / 2) * a * t ^ 2))
        (Ioi 0) :=
      (((integrable_exp_neg_mul_sq hb).congr
        (ae_of_all _ fun s ↦ by ring_nf)).integrableOn).const_mul _
    have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 / 2) * a * (η + t) ^ 2)) (Ioi 0) := by
      refine hint2.mono' ((by fun_prop : Continuous fun t : ℝ ↦
          Real.exp (-(1 / 2) * a * (η + t) ^ 2)).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ha.le (mul_nonneg hη ht.le)])
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ha.le (mul_nonneg hη ht.le)])
  have hIoi : Real.sqrt (a / (2 * Real.pi)) * ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2) * a * t ^ 2) =
      1 / 2 := by
    rw [show (∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2) * a * t ^ 2)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(a / 2) * t ^ 2) by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf,
      integral_gaussian_Ioi (a / 2), mul_div_assoc', ← Real.sqrt_mul (by positivity),
      show a / (2 * Real.pi) * (Real.pi / (a / 2)) = 1 by field_simp [ha.ne', Real.pi_ne_zero],
      Real.sqrt_one]
  calc Real.sqrt (a / (2 * Real.pi)) * ∫ s in Ioi η, Real.exp (-(1 / 2) * a * s ^ 2) * 1
      = Real.sqrt (a / (2 * Real.pi)) *
          ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2) * a * (η + t) ^ 2) := by rw [hshift]
    _ ≤ Real.sqrt (a / (2 * Real.pi)) *
          (Real.exp (-(1 / 2) * a * η ^ 2) *
            ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2) * a * t ^ 2)) :=
        mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg _)
    _ = Real.exp (-(1 / 2) * a * η ^ 2) *
          (Real.sqrt (a / (2 * Real.pi)) *
            ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2) * a * t ^ 2)) := by ring
    _ = (1 / 2) * Real.exp (-(1 / 2) * a * η ^ 2) := by rw [hIoi]; ring

private lemma one_sub_temmePhi_le_half_exp {a η : ℝ} (ha : 0 < a) (hη : η ≤ 0) :
    0 ≤ 1 - temmePhi η a ∧ 1 - temmePhi η a ≤ (1 / 2) * Real.exp (-(1 / 2) * a * η ^ 2) := by
  have h := temmePhi_le_half_exp ha (neg_nonneg.mpr hη)
  have heq : 1 - temmePhi η a = temmePhi (-η) a := by
    dsimp only [temmePhi]
    rw [neg_mul, TauCeti.Real.erfc_neg]
    ring
  rw [heq]
  simpa [neg_sq] using h

private lemma abs_setIntegral_exp_mul_le_of_bounded {f : ℝ → ℝ} (hf : Continuous f) {B a : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hbd : ∀ s : ℝ, |f s| ≤ B) {S : Set ℝ} (hS : MeasurableSet S) :
    |∫ s in S, Real.exp (-(1 / 2) * a * s ^ 2) * f s| ≤
      B * ∫ s in S, Real.exp (-(1 / 2) * a * s ^ 2) := by
  have hint_f : Integrable (fun s : ℝ ↦ Real.exp (-(1 / 2) * a * s ^ 2) * f s) :=
    integrable_exp_mul_linear_bound hf ha fun s ↦ (hbd s).trans (by nlinarith [abs_nonneg s])
  have hint_g : Integrable (fun s : ℝ ↦ Real.exp (-(1 / 2) * a * s ^ 2)) :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).congr
      (ae_of_all _ fun s ↦ by ring_nf)
  calc |∫ s in S, Real.exp (-(1 / 2) * a * s ^ 2) * f s|
      ≤ ∫ s in S, ‖Real.exp (-(1 / 2) * a * s ^ 2) * f s‖ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun s : ℝ ↦ Real.exp (-(1 / 2) * a * s ^ 2) * f s)
    _ ≤ ∫ s in S, B * Real.exp (-(1 / 2) * a * s ^ 2) := by
        refine setIntegral_mono_on hint_f.norm.integrableOn (hint_g.const_mul B).integrableOn
          hS fun s _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm B]
        exact mul_le_mul_of_nonneg_left (hbd s) (Real.exp_pos _).le
    _ = B * ∫ s in S, Real.exp (-(1 / 2) * a * s ^ 2) := integral_const_mul _ _

private lemma abs_temmeJPlus_le_of_bounded {f : ℝ → ℝ} (hf : Continuous f) {B a : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hbd : ∀ s : ℝ, |f s| ≤ B) (η : ℝ) :
    |temmeJPlus f η a| ≤ B * temmePhi η a := by
  have hle := abs_setIntegral_exp_mul_le_of_bounded hf ha hB hbd measurableSet_Ioi (S := Ioi η)
  rw [temmeJPlus, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← temmePhi_eq_JPlus ha η,
    temmeJPlus]
  simp_rw [mul_one]
  calc Real.sqrt (a / (2 * Real.pi)) * |∫ s in Ioi η, Real.exp (-(1 / 2) * a * s ^ 2) * f s|
      ≤ Real.sqrt (a / (2 * Real.pi)) *
          (B * ∫ s in Ioi η, Real.exp (-(1 / 2) * a * s ^ 2)) :=
        mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
    _ = B * (Real.sqrt (a / (2 * Real.pi)) * ∫ s in Ioi η, Real.exp (-(1 / 2) * a * s ^ 2)) := by
        ring

private lemma abs_temmeJMinus_le_of_bounded {f : ℝ → ℝ} (hf : Continuous f) {B a : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hbd : ∀ s : ℝ, |f s| ≤ B) (η : ℝ) :
    |temmeJMinus f η a| ≤ B * (1 - temmePhi η a) := by
  have hle := abs_setIntegral_exp_mul_le_of_bounded hf ha hB hbd measurableSet_Iio (S := Iio η)
  rw [temmeJMinus, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← one_sub_temmePhi_eq_JMinus ha η,
    temmeJMinus]
  simp_rw [mul_one]
  calc Real.sqrt (a / (2 * Real.pi)) * |∫ s in Iio η, Real.exp (-(1 / 2) * a * s ^ 2) * f s|
      ≤ Real.sqrt (a / (2 * Real.pi)) *
          (B * ∫ s in Iio η, Real.exp (-(1 / 2) * a * s ^ 2)) :=
        mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
    _ = B * (Real.sqrt (a / (2 * Real.pi)) * ∫ s in Iio η, Real.exp (-(1 / 2) * a * s ^ 2)) := by
        ring

private lemma abs_temmeJFull_le_of_bounded {f : ℝ → ℝ} (hf : Continuous f) {B a : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hbd : ∀ s : ℝ, |f s| ≤ B) :
    |temmeJFull f a| ≤ B := by
  have hle : |∫ s : ℝ, Real.exp (-(1 / 2) * a * s ^ 2) * f s| ≤
      B * ∫ s : ℝ, Real.exp (-(1 / 2) * a * s ^ 2) := by
    simpa only [setIntegral_univ] using
      abs_setIntegral_exp_mul_le_of_bounded hf ha hB hbd MeasurableSet.univ
  have hfull : Real.sqrt (a / (2 * Real.pi)) * ∫ s : ℝ, Real.exp (-(1 / 2) * a * s ^ 2) = 1 := by
    have h := gaussian_full_norm ha
    dsimp only [temmeJFull] at h
    simpa only [mul_one] using h
  rw [temmeJFull, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (a / (2 * Real.pi)) * |∫ s : ℝ, Real.exp (-(1 / 2) * a * s ^ 2) * f s|
      ≤ Real.sqrt (a / (2 * Real.pi)) * (B * ∫ s : ℝ, Real.exp (-(1 / 2) * a * s ^ 2)) :=
        mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
    _ = B * (Real.sqrt (a / (2 * Real.pi)) * ∫ s : ℝ, Real.exp (-(1 / 2) * a * s ^ 2)) := by
        ring
    _ = B := by rw [hfull, mul_one]

private lemma sum_coeff_cauchy (n : ℕ) (η : ℝ) :
    ∑ k ∈ Finset.range (n + 1), temmeF k 0 * temmeCoeff (n - k) η = temmeG n η := by
  let T : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p ↦ p.1 + p.2 ≤ n
  have h1 :
      (∑ k ∈ Finset.range (n + 1), temmeF k 0 * temmeCoeff (n - k) η) =
        ∑ p ∈ T, temmeF p.1 0 * (temmeInvGammaCoeff p.2 * temmeG (n - p.1 - p.2) η) := by
    simp_rw [temmeCoeff_def, Finset.mul_sum]
    have hsig :
        (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
          temmeF k 0 * (temmeInvGammaCoeff j * temmeG (n - k - j) η)) =
          ∑ x ∈ (Finset.range (n + 1)).sigma (fun k ↦ Finset.range (n - k + 1)),
            temmeF x.1 0 * (temmeInvGammaCoeff x.2 * temmeG (n - x.1 - x.2) η) :=
      Finset.sum_sigma' (Finset.range (n + 1)) (fun k ↦ Finset.range (n - k + 1))
        (fun k j ↦ temmeF k 0 * (temmeInvGammaCoeff j * temmeG (n - k - j) η))
    rw [hsig]
    refine Finset.sum_nbij' (fun x ↦ (x.1, x.2)) (fun p ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hx.1, by omega⟩, by omega⟩
    · intro p hp
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨hp.1.1, by omega⟩
    · intro x _; rfl
    · intro p _; rfl
    · intro x _; simp only [Nat.sub_sub]
  have h2 :
      (∑ l ∈ Finset.range (n + 1),
        (∑ k ∈ Finset.range (n - l + 1), temmeF k 0 * temmeInvGammaCoeff (n - l - k)) *
          temmeG l η) =
        ∑ p ∈ T, temmeF p.1 0 * (temmeInvGammaCoeff p.2 * temmeG (n - p.1 - p.2) η) := by
    simp_rw [Finset.sum_mul]
    have hsig :
        (∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - l + 1),
          temmeF k 0 * temmeInvGammaCoeff (n - l - k) * temmeG l η) =
          ∑ x ∈ (Finset.range (n + 1)).sigma (fun l ↦ Finset.range (n - l + 1)),
            temmeF x.2 0 * temmeInvGammaCoeff (n - x.1 - x.2) * temmeG x.1 η :=
      Finset.sum_sigma' (Finset.range (n + 1)) (fun l ↦ Finset.range (n - l + 1))
        (fun l k ↦ temmeF k 0 * temmeInvGammaCoeff (n - l - k) * temmeG l η)
    rw [hsig]
    refine Finset.sum_nbij' (fun x ↦ (x.2, n - x.1 - x.2))
      (fun p ↦ ⟨n - p.1 - p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro p hp
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · rintro ⟨l, k⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      have hl : n - k - (n - l - k) = l := by omega
      simp [hl]
    · intro p hp
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact Prod.ext rfl (by dsimp only; omega)
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      have hl : n - x.2 - (n - x.1 - x.2) = x.1 := by omega
      dsimp only
      rw [hl]
      ring
  rw [h1, ← h2]
  have h3 :
      (∑ l ∈ Finset.range (n + 1),
        (∑ k ∈ Finset.range (n - l + 1), temmeF k 0 * temmeInvGammaCoeff (n - l - k)) *
          temmeG l η) =
        ∑ l ∈ Finset.range (n + 1), (if l = n then temmeG l η else 0) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    rw [temmeInvGammaCoeff_cauchy]
    by_cases hln : l = n
    · simp [hln]
    · have hne : n - l ≠ 0 := by omega
      simp [hln, hne]
  rw [h3, Finset.sum_ite_eq']
  simp

private lemma temme_trunc_algebra (M : ℕ) (a η : ℝ) :
    (∑ k ∈ Finset.range (M + 1), temmeG k η / a ^ k) -
      (∑ k ∈ Finset.range (M + 1), temmeF k 0 / a ^ k) *
        (∑ j ∈ Finset.range M, temmeCoeff j η / a ^ j) =
      temmeG M η / a ^ M -
        ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range M).filter (fun p ↦ M ≤ p.1 + p.2),
          (temmeF p.1 0 * temmeCoeff p.2 η) / a ^ (p.1 + p.2) := by
  have hprod :
      (∑ k ∈ Finset.range (M + 1), temmeF k 0 / a ^ k) *
        (∑ j ∈ Finset.range M, temmeCoeff j η / a ^ j) =
        ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range M,
          (temmeF p.1 0 * temmeCoeff p.2 η) / a ^ (p.1 + p.2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [div_mul_div_comm, ← pow_add]
  have hsplit :
      (∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range M,
        (temmeF p.1 0 * temmeCoeff p.2 η) / a ^ (p.1 + p.2)) =
        (∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range M).filter (fun p ↦ p.1 + p.2 < M),
          (temmeF p.1 0 * temmeCoeff p.2 η) / a ^ (p.1 + p.2)) +
        ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range M).filter (fun p ↦ M ≤ p.1 + p.2),
          (temmeF p.1 0 * temmeCoeff p.2 η) / a ^ (p.1 + p.2) := by
    simpa only [not_lt] using
      (Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1) ×ˢ Finset.range M)
        (fun p ↦ p.1 + p.2 < M)
        (fun p ↦ (temmeF p.1 0 * temmeCoeff p.2 η) / a ^ (p.1 + p.2))).symm
  have hlow :
      (∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range M).filter (fun p ↦ p.1 + p.2 < M),
        (temmeF p.1 0 * temmeCoeff p.2 η) / a ^ (p.1 + p.2)) =
        ∑ n ∈ Finset.range M, temmeG n η / a ^ n := by
    have hsum :
        (∑ n ∈ Finset.range M, temmeG n η / a ^ n) =
          ∑ n ∈ Finset.range M,
            ∑ k ∈ Finset.range (n + 1), (temmeF k 0 * temmeCoeff (n - k) η) / a ^ n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← sum_coeff_cauchy n η, Finset.sum_div]
    have hsig :
        (∑ n ∈ Finset.range M, ∑ k ∈ Finset.range (n + 1),
          (temmeF k 0 * temmeCoeff (n - k) η) / a ^ n) =
          ∑ x ∈ (Finset.range M).sigma (fun n ↦ Finset.range (n + 1)),
            (temmeF x.2 0 * temmeCoeff (x.1 - x.2) η) / a ^ x.1 :=
      Finset.sum_sigma' (Finset.range M) (fun n ↦ Finset.range (n + 1))
        (fun n k ↦ (temmeF k 0 * temmeCoeff (n - k) η) / a ^ n)
    rw [hsum, hsig]
    refine (Finset.sum_nbij' (fun x ↦ (x.2, x.1 - x.2)) (fun p ↦ ⟨p.1 + p.2, p.1⟩)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨hp.2, by omega⟩
    · rintro ⟨n, k⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      have h : k + (n - k) = n := by omega
      simp [h]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact Prod.ext rfl (by dsimp only; omega)
    · rintro ⟨n, k⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      dsimp only
      rw [show k + (n - k) = n by omega]
  rw [hprod, hsplit, hlow, Finset.sum_range_succ (fun k ↦ temmeG k η / a ^ k) M]
  ring

/-! ### 4. Uniform Asymptotic Expansion, `z → 0⁺` Limit, and Sign Erratum Witness -/

/-- Uniform-in-`z ∈ (0, ∞)` Temme asymptotic expansion of `temmeRemainder a z` to every
truncation order `M : ℕ` (`GinibreOvercrowdingRMTA2.tex`, Appendix A, Lemma `Q representation`).
-/
theorem q_temme_asymptotic_expansion (M : ℕ) :
    ∃ C > 0, ∀ {a z : ℝ}, 1 ≤ a → 0 < z →
      let η : ℝ := temmeEta (z / a)
      |temmeRemainder a z -
        (Real.exp (-(1 / 2) * a * η ^ 2) / Real.sqrt (2 * Real.pi * a)) *
          ∑ j ∈ Finset.range M, temmeCoeff j η / a ^ j| ≤
        C * Real.exp (-(1 / 2) * a * η ^ 2) / a ^ ((M : ℝ) + 1 / 2) := by
  obtain ⟨B_F, hB_F, hB_F_bd⟩ := temmeF_succ_bounded M
  obtain ⟨B_G, hB_G, hB_G_bd⟩ := temmeG_bounded M
  let C_j : ℕ → ℝ := fun j ↦ Classical.choose (temmeCoeff_bounded j)
  have hC_j_nn : ∀ j : ℕ, 0 ≤ C_j j := fun j ↦ (Classical.choose_spec (temmeCoeff_bounded j)).1.le
  have hC_j_bd : ∀ (j : ℕ) (η : ℝ), |temmeCoeff j η| ≤ C_j j := fun j η ↦
    (Classical.choose_spec (temmeCoeff_bounded j)).2 η
  let S_coeff : ℝ := ∑ j ∈ Finset.range M, C_j j
  let T_tail := (Finset.range (M + 1) ×ˢ Finset.range M).filter fun p ↦ M ≤ p.1 + p.2
  let C_tail : ℝ := ∑ p ∈ T_tail, |temmeF p.1 0| * C_j p.2
  have hS_coeff_nn : 0 ≤ S_coeff := Finset.sum_nonneg fun j _ ↦ hC_j_nn j
  have hC_tail_nn : 0 ≤ C_tail :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (abs_nonneg _) (hC_j_nn p.2)
  refine ⟨(B_G + C_tail) + B_F * (1 + S_coeff) + 1, by positivity, fun {a z} ha1 hz ↦ ?_⟩
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  let η : ℝ := temmeEta (z / a)
  let E : ℝ := Real.exp (-(1 / 2) * a * η ^ 2)
  let E_fac : ℝ := E / Real.sqrt (2 * Real.pi * a)
  let S_F : ℝ := ∑ k ∈ Finset.range (M + 1), temmeF k 0 / a ^ k
  let S_G : ℝ := ∑ k ∈ Finset.range (M + 1), temmeG k η / a ^ k
  let S_C : ℝ := ∑ j ∈ Finset.range M, temmeCoeff j η / a ^ j
  let G_star : ℝ := temmeGammaStar a
  let J_full : ℝ := temmeJFull (temmeF (M + 1)) a
  let Rem : ℝ :=
    if 0 ≤ η then temmeJPlus (temmeF (M + 1)) η a - J_full * temmePhi η a
    else J_full * (1 - temmePhi η a) - temmeJMinus (temmeF (M + 1)) η a
  have hG_gt : 1 < G_star := one_lt_temmeGammaStar ha_pos
  have hRem_id : G_star * temmeRemainder a z = E_fac * S_G + (1 / a ^ (M + 1)) * Rem := by
    have hfull := temme_expand_full (M + 1) ha_pos
    change G_star = S_F + (1 / a ^ (M + 1)) * J_full at hfull
    by_cases hη : 0 ≤ η
    · have hQ := q_eq_inv_gammaStar_mul_JPlus ha_pos hz
      have hplus := temme_expand_Ioi (M + 1) ha_pos η
      have hGs_ne : G_star ≠ 0 := (zero_lt_one.trans hG_gt).ne'
      have hJQ : temmeJPlus (temmeF 0) η a = G_star * Real.regularizedUpperGamma a z := by
        rw [hQ]; change temmeJPlus (temmeF 0) η a = G_star * (G_star⁻¹ * temmeJPlus (temmeF 0) η a)
        field_simp [hGs_ne]
      dsimp only [Rem]; split_ifs
      rw [temmeRemainder_def]
      change G_star * (Real.regularizedUpperGamma a z - temmePhi η a) = _
      rw [mul_sub, ← hJQ, hplus, hfull]
      ring
    · have hQ := one_sub_q_eq_inv_gammaStar_mul_JMinus ha_pos hz
      have hminus := temme_expand_Iio (M + 1) ha_pos η
      have hGs_ne : G_star ≠ 0 := (zero_lt_one.trans hG_gt).ne'
      have hJQ : temmeJMinus (temmeF 0) η a = G_star * (1 - Real.regularizedUpperGamma a z) := by
        rw [hQ]; change temmeJMinus (temmeF 0) η a =
          G_star * (G_star⁻¹ * temmeJMinus (temmeF 0) η a)
        field_simp [hGs_ne]
      dsimp only [Rem]; split_ifs
      rw [temmeRemainder_def]
      change G_star * (Real.regularizedUpperGamma a z - temmePhi η a) = _
      have hid : G_star * (Real.regularizedUpperGamma a z - temmePhi η a) =
          G_star * (1 - temmePhi η a) - G_star * (1 - Real.regularizedUpperGamma a z) := by ring
      rw [hid, ← hJQ, hminus, hfull]
      ring
  have hJ_full_bd : |J_full| ≤ B_F :=
    abs_temmeJFull_le_of_bounded (contDiff_temmeF (M + 1)).continuous ha_pos hB_F.le hB_F_bd
  have hRem_bd : |Rem| ≤ B_F * E := by
    by_cases hη : 0 ≤ η
    · have hPhi := temmePhi_le_half_exp ha_pos hη
      have hp1 : |temmeJPlus (temmeF (M + 1)) η a| ≤ (B_F / 2) * E := by
        calc |temmeJPlus (temmeF (M + 1)) η a|
            ≤ B_F * temmePhi η a :=
              abs_temmeJPlus_le_of_bounded (contDiff_temmeF (M + 1)).continuous ha_pos
                hB_F.le hB_F_bd η
          _ ≤ B_F * ((1 / 2) * E) := mul_le_mul_of_nonneg_left hPhi.2 hB_F.le
          _ = (B_F / 2) * E := by ring
      have hp2 : |J_full * temmePhi η a| ≤ (B_F / 2) * E := by
        rw [abs_mul, abs_of_nonneg hPhi.1]
        calc |J_full| * temmePhi η a ≤ B_F * ((1 / 2) * E) :=
              mul_le_mul hJ_full_bd hPhi.2 hPhi.1 hB_F.le
          _ = (B_F / 2) * E := by ring
      dsimp only [Rem]; split_ifs
      exact (abs_sub _ _).trans (by linarith)
    · have hPhi := one_sub_temmePhi_le_half_exp ha_pos (le_of_not_ge hη)
      have hp1 : |J_full * (1 - temmePhi η a)| ≤ (B_F / 2) * E := by
        rw [abs_mul, abs_of_nonneg hPhi.1]
        calc |J_full| * (1 - temmePhi η a) ≤ B_F * ((1 / 2) * E) :=
              mul_le_mul hJ_full_bd hPhi.2 hPhi.1 hB_F.le
          _ = (B_F / 2) * E := by ring
      have hp2 : |temmeJMinus (temmeF (M + 1)) η a| ≤ (B_F / 2) * E := by
        calc |temmeJMinus (temmeF (M + 1)) η a|
            ≤ B_F * (1 - temmePhi η a) :=
              abs_temmeJMinus_le_of_bounded (contDiff_temmeF (M + 1)).continuous ha_pos
                hB_F.le hB_F_bd η
          _ ≤ B_F * ((1 / 2) * E) := mul_le_mul_of_nonneg_left hPhi.2 hB_F.le
          _ = (B_F / 2) * E := by ring
      dsimp only [Rem]; split_ifs
      exact (abs_sub _ _).trans (by linarith)
  have hmain_id :
      G_star * (temmeRemainder a z - E_fac * S_C) =
        E_fac * (S_G - S_F * S_C) + (1 / a ^ (M + 1)) * (Rem - J_full * E_fac * S_C) := by
    have hfull := temme_expand_full (M + 1) ha_pos
    change G_star = S_F + (1 / a ^ (M + 1)) * J_full at hfull
    calc G_star * (temmeRemainder a z - E_fac * S_C)
        = G_star * temmeRemainder a z - G_star * (E_fac * S_C) := by ring
      _ = (E_fac * S_G + (1 / a ^ (M + 1)) * Rem) -
            (S_F + (1 / a ^ (M + 1)) * J_full) * (E_fac * S_C) := by rw [hRem_id, ← hfull]
      _ = E_fac * (S_G - S_F * S_C) + (1 / a ^ (M + 1)) * (Rem - J_full * E_fac * S_C) := by ring
  have h1le_sqrt : 1 ≤ Real.sqrt (2 * Real.pi * a) := by
    refine Real.one_le_sqrt.mpr ?_
    nlinarith [Real.two_le_pi]
  have hE_fac_nn : 0 ≤ E_fac := div_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)
  have hE_fac_le_E : E_fac ≤ E := div_le_self (Real.exp_nonneg _) h1le_sqrt
  have hE_fac_le_sqrt : E_fac ≤ E / Real.sqrt a := by
    have hle : Real.sqrt a ≤ Real.sqrt (2 * Real.pi * a) := by
      refine Real.sqrt_le_sqrt ?_
      nlinarith [Real.two_le_pi]
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.sqrt_pos.mpr ha_pos) hle
  have haM_pos : 0 < a ^ M := pow_pos ha_pos M
  have hpow_half : Real.sqrt a * a ^ M = a ^ ((M : ℝ) + 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast a M, ← Real.rpow_add ha_pos]
    congr 1; ring
  have hterm1 : |E_fac * (S_G - S_F * S_C)| ≤
      (B_G + C_tail) * E / a ^ ((M : ℝ) + 1 / 2) := by
    have halg : S_G - S_F * S_C =
        temmeG M η / a ^ M -
          ∑ p ∈ T_tail, (temmeF p.1 0 * temmeCoeff p.2 η) / a ^ (p.1 + p.2) :=
      temme_trunc_algebra M a η
    have hdiff_le : |S_G - S_F * S_C| ≤ (B_G + C_tail) / a ^ M := by
      rw [halg]
      have hgM : |temmeG M η / a ^ M| ≤ B_G / a ^ M := by
        rw [abs_div, abs_of_pos haM_pos]
        exact div_le_div_of_nonneg_right (hB_G_bd η) haM_pos.le
      have htail_le :
          |∑ p ∈ T_tail, (temmeF p.1 0 * temmeCoeff p.2 η) / a ^ (p.1 + p.2)| ≤ C_tail / a ^ M := by
        rw [Finset.sum_div]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
        have hMp : M ≤ p.1 + p.2 := (Finset.mem_filter.mp hp).2
        have hp_pos : 0 < a ^ (p.1 + p.2) := pow_pos ha_pos _
        have hpow_le : a ^ M ≤ a ^ (p.1 + p.2) := pow_le_pow_right₀ ha1 hMp
        rw [abs_div, abs_of_pos hp_pos, abs_mul]
        calc |temmeF p.1 0| * |temmeCoeff p.2 η| / a ^ (p.1 + p.2)
            ≤ |temmeF p.1 0| * C_j p.2 / a ^ (p.1 + p.2) := by
              gcongr; exact hC_j_bd p.2 η
          _ ≤ |temmeF p.1 0| * C_j p.2 / a ^ M :=
              div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (hC_j_nn p.2)) haM_pos hpow_le
      calc |temmeG M η / a ^ M -
              ∑ p ∈ T_tail, (temmeF p.1 0 * temmeCoeff p.2 η) / a ^ (p.1 + p.2)|
          ≤ |temmeG M η / a ^ M| +
              |∑ p ∈ T_tail, (temmeF p.1 0 * temmeCoeff p.2 η) / a ^ (p.1 + p.2)| := abs_sub _ _
        _ ≤ B_G / a ^ M + C_tail / a ^ M := add_le_add hgM htail_le
        _ = (B_G + C_tail) / a ^ M := (add_div _ _ _).symm
    rw [abs_mul, abs_of_nonneg hE_fac_nn]
    calc E_fac * |S_G - S_F * S_C|
        ≤ (E / Real.sqrt a) * ((B_G + C_tail) / a ^ M) :=
          mul_le_mul hE_fac_le_sqrt hdiff_le (abs_nonneg _) (by positivity)
      _ = (B_G + C_tail) * E / (Real.sqrt a * a ^ M) := by ring
      _ = (B_G + C_tail) * E / a ^ ((M : ℝ) + 1 / 2) := by rw [hpow_half]
  have hS_C_bd : |S_C| ≤ S_coeff := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have haj : 1 ≤ a ^ j := one_le_pow₀ ha1
    rw [abs_div, abs_of_pos (pow_pos ha_pos j)]
    exact (div_le_self (abs_nonneg _) haj).trans (hC_j_bd j η)
  have hterm2 :
      |(1 / a ^ (M + 1)) * (Rem - J_full * E_fac * S_C)| ≤
        (B_F * (1 + S_coeff)) * E / a ^ ((M : ℝ) + 1 / 2) := by
    have hrpow_le : a ^ ((M : ℝ) + 1 / 2) ≤ a ^ (M + 1) := by
      rw [← Real.rpow_natCast a (M + 1), Nat.cast_add, Nat.cast_one]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
    have hrem_tot : |Rem - J_full * E_fac * S_C| ≤ B_F * (1 + S_coeff) * E := by
      have hprod : |J_full * E_fac * S_C| ≤ B_F * E * S_coeff := by
        rw [abs_mul, abs_mul, abs_of_nonneg hE_fac_nn]
        calc |J_full| * E_fac * |S_C| ≤ (B_F * E) * S_coeff :=
              mul_le_mul (mul_le_mul hJ_full_bd hE_fac_le_E hE_fac_nn hB_F.le) hS_C_bd
                (abs_nonneg _) (by positivity)
          _ = B_F * E * S_coeff := rfl
      calc |Rem - J_full * E_fac * S_C|
          ≤ |Rem| + |J_full * E_fac * S_C| := abs_sub _ _
        _ ≤ B_F * E + B_F * E * S_coeff := add_le_add hRem_bd hprod
        _ = B_F * (1 + S_coeff) * E := by ring
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / a ^ (M + 1))]
    calc (1 / a ^ (M + 1)) * |Rem - J_full * E_fac * S_C|
        ≤ (1 / a ^ (M + 1)) * (B_F * (1 + S_coeff) * E) :=
          mul_le_mul_of_nonneg_left hrem_tot (by positivity)
      _ = B_F * (1 + S_coeff) * E / a ^ (M + 1) := by ring
      _ ≤ B_F * (1 + S_coeff) * E / a ^ ((M : ℝ) + 1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos ha_pos _) hrpow_le
  have hG_bd : |temmeRemainder a z - E_fac * S_C| ≤
      |G_star * (temmeRemainder a z - E_fac * S_C)| := by
    rw [abs_mul, abs_of_pos (zero_lt_one.trans hG_gt)]
    exact le_mul_of_one_le_left (abs_nonneg _) hG_gt.le
  calc |temmeRemainder a z - E_fac * S_C|
      ≤ |E_fac * (S_G - S_F * S_C) + (1 / a ^ (M + 1)) * (Rem - J_full * E_fac * S_C)| := by
        rw [← hmain_id]; exact hG_bd
    _ ≤ |E_fac * (S_G - S_F * S_C)| + |(1 / a ^ (M + 1)) * (Rem - J_full * E_fac * S_C)| :=
        abs_add_le _ _
    _ ≤ (B_G + C_tail) * E / a ^ ((M : ℝ) + 1 / 2) +
          B_F * (1 + S_coeff) * E / a ^ ((M : ℝ) + 1 / 2) := add_le_add hterm1 hterm2
    _ ≤ ((B_G + C_tail) + B_F * (1 + S_coeff) + 1) * E / a ^ ((M : ℝ) + 1 / 2) := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos ha_pos _).le
        nlinarith [Real.exp_pos (-(1 / 2) * a * η ^ 2)]

/-- Leading uniform bound `|temmeRemainder a z| ≤ C * exp (-a η^2 / 2) / √a` valid uniformly
for all `a ≥ 1` and `z > 0`. -/
theorem abs_temmeRemainder_uniform_le :
    ∃ C > 0, ∀ {a z : ℝ}, 1 ≤ a → 0 < z →
      |temmeRemainder a z| ≤
        C * Real.exp (-(1 / 2) * a * (temmeEta (z / a)) ^ 2) / Real.sqrt a := by
  obtain ⟨C, hC, hbd⟩ := q_temme_asymptotic_expansion 0
  refine ⟨C, hC, fun {a z} ha1 hz ↦ ?_⟩
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  have h := hbd ha1 hz
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, Nat.cast_zero, zero_add] at h
  rwa [← Real.sqrt_eq_rpow] at h

/-- Boundary behavior as `z → 0⁺` for fixed `a > 0`:
`Q(a, z) → 1`, `(1 / 2) * erfc (η * √(a / 2)) → 1`, and `temmeRemainder a z → 0`. -/
theorem q_temme_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (Real.regularizedUpperGamma a) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun z : ℝ ↦ (1 / 2 : ℝ) * TauCeti.Real.erfc (temmeEta (z / a) * Real.sqrt (a / 2)))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (temmeRemainder a) (𝓝[>] 0) (𝓝 0) := by
  have hQ : Tendsto (Real.regularizedUpperGamma a) (𝓝[>] 0) (𝓝 1) := by
    rw [← Real.regularizedUpperGamma_zero_right ha]
    exact (Real.continuous_regularizedUpperGamma a).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hdiv : Tendsto (fun z : ℝ ↦ z / a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [zero_div] using ((continuous_id.div_const a).continuousAt (x := (0 : ℝ))
        ).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      exact div_pos hz ha
  have hneg_log : Tendsto (fun z : ℝ ↦ -Real.log (z / a)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hdiv)
  have hkl : Tendsto (fun z : ℝ ↦ 2 * (z / a - 1 - Real.log (z / a))) (𝓝[>] 0) atTop := by
    have hsub : Tendsto (fun z : ℝ ↦ z / a - 1) (𝓝[>] 0) (𝓝 (-1)) := by
      simpa using (hdiv.mono_right nhdsWithin_le_nhds).sub_const (1 : ℝ)
    exact (hsub.add_atTop hneg_log).const_mul_atTop two_pos
  have hsqrt : Tendsto (fun z : ℝ ↦ Real.sqrt (2 * (z / a - 1 - Real.log (z / a))))
      (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro B
    filter_upwards [hkl.eventually (eventually_ge_atTop (max B 0 ^ 2))] with z hz
    exact (le_max_left B 0).trans (Real.le_sqrt_of_sq_le hz)
  have hneg_sqrt : Tendsto (fun z : ℝ ↦ -Real.sqrt (2 * (z / a - 1 - Real.log (z / a))))
      (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp hsqrt
  have hη : Tendsto (fun z : ℝ ↦ temmeEta (z / a)) (𝓝[>] 0) atBot := by
    refine hneg_sqrt.congr' ?_
    have hlt1 : ∀ᶠ z : ℝ in 𝓝[>] 0, z / a < 1 :=
      (hdiv.mono_right nhdsWithin_le_nhds) (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hlt1] with z hz hlt
    exact (temmeEta_eq_neg_sqrt_of_le_one (div_pos hz ha) hlt.le).symm
  have harg : Tendsto (fun z : ℝ ↦ temmeEta (z / a) * Real.sqrt (a / 2)) (𝓝[>] 0) atBot :=
    hη.atBot_mul_const (Real.sqrt_pos.mpr (by positivity))
  have herfc : Tendsto
      (fun z : ℝ ↦ (1 / 2 : ℝ) * TauCeti.Real.erfc (temmeEta (z / a) * Real.sqrt (a / 2)))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 := (TauCeti.Real.tendsto_erfc_atBot.comp harg).const_mul (1 / 2 : ℝ)
    simpa [one_div] using h1
  have hrem : Tendsto (temmeRemainder a) (𝓝[>] 0) (𝓝 0) := by
    have hfun : temmeRemainder a = fun z : ℝ ↦ Real.regularizedUpperGamma a z -
        (1 / 2 : ℝ) * TauCeti.Real.erfc (temmeEta (z / a) * Real.sqrt (a / 2)) := by
      ext z; exact temmeRemainder_def a z
    simpa [hfun] using hQ.sub herfc
  exact ⟨hQ, herfc, hrem⟩

/-- Finite and asymptotic counterexamples refuting the literal `-η√(a/2)` sign in
`GinibreOvercrowdingRMTA2.tex:943` (`Q(a, z) = (1/2) erfc (-η√(a/2)) - R_a(η)`):
1. At `a = 1, z = 2`, `Q(1, 2) = e^{-2} < 1 / 2 < (1/2) erfc (-η(2)√(1/2))`.
2. Along `z = 2a` (`λ = 2 > 1`), `(1/2) erfc (-η(2)√(a/2)) - Q(a, 2a) → 1` as `a → ∞`. -/
theorem q_temme_sign_erratum_counterexample :
    (Real.regularizedUpperGamma 1 2 < 1 / 2 ∧
      1 / 2 < (1 / 2 : ℝ) * TauCeti.Real.erfc (-(temmeEta (2 / 1) * Real.sqrt (1 / 2)))) ∧
    Tendsto (fun a : ℝ ↦
      (1 / 2 : ℝ) * TauCeti.Real.erfc (-(temmeEta ((2 * a) / a) * Real.sqrt (a / 2))) -
        Real.regularizedUpperGamma a (2 * a)) atTop (𝓝 1) := by
  have hQ12 : Real.regularizedUpperGamma 1 2 < 1 / 2 := by
    rw [Real.regularizedUpperGamma_one_left (by norm_num : (0 : ℝ) ≤ 2), Real.exp_neg, one_div]
    have hexp : (2 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    exact inv_strictAnti₀ two_pos hexp
  have herfc12 :
      1 / 2 < (1 / 2 : ℝ) * TauCeti.Real.erfc (-(temmeEta (2 / 1) * Real.sqrt (1 / 2))) := by
    have hη2 : 0 < temmeEta (2 / 1) := temmeEta_pos_of_one_lt (by norm_num)
    have hneg : -(temmeEta (2 / 1) * Real.sqrt (1 / 2)) < 0 :=
      neg_neg_of_pos (mul_pos hη2 (Real.sqrt_pos.mpr (by norm_num)))
    have hlt : 1 < TauCeti.Real.erfc (-(temmeEta (2 / 1) * Real.sqrt (1 / 2))) := by
      calc (1 : ℝ) = TauCeti.Real.erfc 0 := TauCeti.Real.erfc_zero.symm
        _ < TauCeti.Real.erfc (-(temmeEta (2 / 1) * Real.sqrt (1 / 2))) :=
          TauCeti.Real.strictAnti_erfc hneg
    linarith
  have hcη : 0 < temmeEta 2 := temmeEta_pos_of_one_lt (by norm_num)
  have hsqrt_half : Tendsto (fun a : ℝ ↦ Real.sqrt (a / 2)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨2 * max B 0 ^ 2, fun a ha ↦
      (le_max_left B 0).trans (Real.le_sqrt_of_sq_le (by linarith))⟩
  have harg : Tendsto (fun a : ℝ ↦ temmeEta 2 * Real.sqrt (a / 2)) atTop atTop :=
    hsqrt_half.const_mul_atTop hcη
  have herfc_top :
      Tendsto (fun a : ℝ ↦ (1 / 2 : ℝ) * TauCeti.Real.erfc (temmeEta 2 * Real.sqrt (a / 2)))
        atTop (𝓝 0) := by
    simpa using (TauCeti.Real.tendsto_erfc_atTop.comp harg).const_mul (1 / 2 : ℝ)
  have hfirst :
      Tendsto (fun a : ℝ ↦
        (1 / 2 : ℝ) * TauCeti.Real.erfc (-(temmeEta ((2 * a) / a) * Real.sqrt (a / 2))))
        atTop (𝓝 1) := by
    have hlim :
        Tendsto (fun a : ℝ ↦
          (1 / 2 : ℝ) * (2 - TauCeti.Real.erfc (temmeEta 2 * Real.sqrt (a / 2)))) atTop (𝓝 1) := by
      have h1 := ((tendsto_const_nhds (x := (2 : ℝ))).sub
        (TauCeti.Real.tendsto_erfc_atTop.comp harg)).const_mul (1 / 2 : ℝ)
      simpa using h1
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [mul_div_cancel_right₀ (2 : ℝ) ha.ne', TauCeti.Real.erfc_neg]
  obtain ⟨C, hC, hbd⟩ := abs_temmeRemainder_uniform_le
  have hsqrt_a : Tendsto Real.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨max B 0 ^ 2, fun a ha ↦ (le_max_left B 0).trans (Real.le_sqrt_of_sq_le ha)⟩
  have hrem_zero : Tendsto (fun a : ℝ ↦ temmeRemainder a (2 * a)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hsqrt_a :
      Tendsto (fun a : ℝ ↦ C / Real.sqrt a) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha1
    have ha_pos : 0 < a := zero_lt_one.trans_le ha1
    have hexp_le : Real.exp (-(1 / 2) * a * (temmeEta ((2 * a) / a)) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (temmeEta ((2 * a) / a))])
    rw [Real.norm_eq_abs]
    calc |temmeRemainder a (2 * a)|
        ≤ C * Real.exp (-(1 / 2) * a * (temmeEta ((2 * a) / a)) ^ 2) / Real.sqrt a :=
          hbd ha1 (by linarith)
      _ ≤ C * 1 / Real.sqrt a := by gcongr
      _ = C / Real.sqrt a := by ring
  have hQ_zero : Tendsto (fun a : ℝ ↦ Real.regularizedUpperGamma a (2 * a)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun a : ℝ ↦
        (1 / 2 : ℝ) * TauCeti.Real.erfc (temmeEta 2 * Real.sqrt (a / 2)) +
          temmeRemainder a (2 * a)) atTop (𝓝 0) := by
      simpa using herfc_top.add hrem_zero
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [q_temme_representation a (2 * a), mul_div_cancel_right₀ (2 : ℝ) ha.ne']
  exact ⟨⟨hQ12, herfc12⟩, by simpa using hfirst.sub hQ_zero⟩

end Papers.arxiv_2511_12654

end
