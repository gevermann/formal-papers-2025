module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Gjokaj, David Kalaj, Djordjije
   Vujadinovic, "On generalized M. Riesz conjugate function theorem for harmonic mappings",
   arXiv:2511.01084, https://arxiv.org/abs/2511.01084. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit
public import PaperLib.Analysis.HarmonicMapping.Elliptic
public import Papers.arxiv_2511_01084.Defs

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-!
# Sharpness and Extremal Limiting Mappings for `arXiv:2511.01084`

This module proves the sharpness of the optimal constant `a_const p c` in Theorem 1.1
(`KVGJ.tex`, Section 2.2) for all `p ≥ 2` and `c > 0`, constructs the minimizing harmonic
Hardy-space family `(sharpG p c γ, sharpH p c γ)` (`0 < γ < 1 / p`), and establishes all
properties of the limiting harmonic mapping `limitF p c`:

1. Pointwise convergence on `Metric.ball (0 : ℂ) 1` (`tendsto_sharpF_limitF`) and harmonicity
   (`harmonicOnNhd_limitF`).
2. Real-valuedness when `c = 1` (`limitF_real_of_eq_one`), `K`-quasiconformal harmonicity when
   `0 < c < 1` (`limitF_quasiconformal_of_lt_one`), and `K`-quasiconformal harmonicity of the
   conjugate when `1 < c` (`limitF_conj_quasiconformal_of_gt_one`).
3. Non-membership in the harmonic Hardy space `h^p` (`not_satisfiesHardyBound_limitF`).
4. Sharpness of `a_const p c` (`tendsto_sharp_ratio`, `theorem_kao_sharpness`).

All proofs use standard Lean axioms.
-/

namespace Papers.arxiv_2511_01084

open Real Complex Set Metric Filter MeasureTheory Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate

public section

/-! ### Section 1: Conformal Slit-Sector Power Map `extPow` -/

/-- Conformal slit-sector power map $z \mapsto ((1 - z) / (1 + z))^\gamma$ on the unit disk. -/
noncomputable def extPow (γ : ℝ) (z : ℂ) : ℂ := ((1 - z) / (1 + z)) ^ (γ : ℂ)

/-- Defining equation for `extPow`. -/
lemma extPow_def (γ : ℝ) (z : ℂ) : extPow γ z = ((1 - z) / (1 + z)) ^ (γ : ℂ) := by rfl

/-- `extPow γ 0 = 1` for every `γ : ℝ`. -/
@[simp] lemma extPow_zero (γ : ℝ) : extPow γ 0 = 1 := by simp [extPow_def]

private lemma one_add_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (1 : ℂ) + z ≠ 0 :=
  fun h ↦ by
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_right h
    rw [mem_ball_zero_iff, hz1, norm_neg, norm_one] at hz; exact lt_irrefl 1 hz

private lemma cayley_re_pos_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < ((1 - z) / (1 + z)).re := by
  have h1z := one_add_ne_zero_of_mem_ball hz
  rw [mem_ball_zero_iff] at hz; rw [Complex.div_re, ← add_div]
  have hnum : (1 - z).re * (1 + z).re + (1 - z).im * (1 + z).im = 1 - ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.sub_im, Complex.one_im,
      Complex.add_im, zero_sub, zero_add]; ring
  rw [hnum]; exact div_pos (by nlinarith [norm_nonneg z]) (Complex.normSq_pos.mpr h1z)

private lemma cayley_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - z) / (1 + z) ∈ Complex.slitPlane := Or.inl (cayley_re_pos_of_mem_ball hz)

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_circleChar,
    mul_one]; exact hr1

private lemma mul_exp_I_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1

/-- `extPow γ` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
lemma differentiableOn_extPow (γ : ℝ) : DifferentiableOn ℂ (extPow γ) (ball (0 : ℂ) 1) := by
  rw [show extPow γ = fun z ↦ ((1 - z) / (1 + z)) ^ (γ : ℂ) from funext (extPow_def γ)]
  exact (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).div
    ((differentiableOn_const (1 : ℂ)).add differentiableOn_id)
    (fun _ hz ↦ one_add_ne_zero_of_mem_ball hz)).cpow_const
    (fun _ hz ↦ cayley_mem_slitPlane_of_mem_ball hz)

private lemma hasDerivAt_extPow (γ : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (extPow γ)
      ((γ : ℂ) * ((1 - z) / (1 + z)) ^ ((γ : ℂ) - 1) * (-2 / (1 + z) ^ 2)) z := by
  rw [show extPow γ = fun w ↦ ((1 - w) / (1 + w)) ^ (γ : ℂ) from funext (extPow_def γ)]
  have hdiv : HasDerivAt (fun w : ℂ ↦ (1 - w) / (1 + w)) (-2 / (1 + z) ^ 2) z := by
    have hd := ((hasDerivAt_id' z).const_sub (1 : ℂ)).div ((hasDerivAt_id' z).const_add (1 : ℂ))
      (one_add_ne_zero_of_mem_ball hz)
    rwa [show (-1 * (1 + z) - (1 - z) * 1) / (1 + z) ^ 2 = -2 / (1 + z) ^ 2 by ring] at hd
  simpa [mul_assoc] using
    HasDerivAt.cpow_const hdiv (cayley_mem_slitPlane_of_mem_ball hz) (c := (γ : ℂ))

private lemma deriv_extPow_ne_zero {γ : ℝ} (hγ : γ ≠ 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (extPow γ) z ≠ 0 := by
  rw [(hasDerivAt_extPow γ hz).deriv]
  have hpow : ((1 - z) / (1 + z)) ^ ((γ : ℂ) - 1) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero
      (Complex.slitPlane_ne_zero (cayley_mem_slitPlane_of_mem_ball hz))]
    exact Complex.exp_ne_zero _
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hγ) hpow)
    (div_ne_zero (by norm_num) (pow_ne_zero 2 (one_add_ne_zero_of_mem_ball hz)))

private lemma circleChar_half : circleChar ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = -1 := by
  rw [circleChar_coe_real, show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
    (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

/-- For `1 ≤ p` and `0 < γ < 1 / p`, `extPow γ` satisfies `SatisfiesHardyBound p`. -/
lemma satisfiesHardyBound_extPow {p γ : ℝ} (hp : 1 ≤ p) (hγ0 : 0 < γ) (hγ1 : γ < 1 / p) :
    DiskHardySpace.SatisfiesHardyBound p (extPow γ) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set h12 : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  set qH := DiskHardySpace.powerSubOne p (γ : ℂ) (by simpa using hγ1)
  refine (DiskHardySpace.satisfiesHardyBound_iff p _).mpr ⟨(2 : ℝ) ^ (γ * p) * ‖qH‖ ^ p, ?_⟩
  intro r hr
  rw [DiskHardySpace.radialMean_def]
  have hint_l : Integrable (fun θ ↦ ‖extPow γ ((r : ℂ) * circleChar θ)‖ ^ p) unitCircleMeasure :=
    (((differentiableOn_extPow γ).continuousOn.comp_continuous
      (continuous_const.mul continuous_circleChar)
      (mul_circleChar_mem_ball hr.1 hr.2)).norm.rpow_const
      fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_r : Integrable (fun θ ↦ (2 : ℝ) ^ (γ * p) *
      ‖qH ((r : ℂ) * circleChar (h12 + θ))‖ ^ p) unitCircleMeasure :=
    (((qH.continuousOn.comp_continuous (continuous_const.mul (continuous_circleChar.comp
      (continuous_const.add continuous_id))) fun θ ↦ mul_circleChar_mem_ball hr.1 hr.2 _).norm
      |>.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
  have hmono : ∫ θ, ‖extPow γ ((r : ℂ) * circleChar θ)‖ ^ p ∂unitCircleMeasure ≤
      ∫ θ, (2 : ℝ) ^ (γ * p) *
        ‖qH ((r : ℂ) * circleChar (h12 + θ))‖ ^ p ∂unitCircleMeasure := by
    refine integral_mono hint_l hint_r fun θ ↦ ?_
    set z : ℂ := (r : ℂ) * circleChar θ
    have hz := mul_circleChar_mem_ball hr.1 hr.2 θ
    have hneg : -z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.mp hz
    rw [show (r : ℂ) * circleChar (h12 + θ) = -z by
        rw [circleChar_add, circleChar_half]; dsimp [z]; ring,
      DiskHardySpace.powerSubOne_apply_of_mem (γ : ℂ) (by simpa using hγ1) hneg,
      show (1 : ℂ) - (-z) = 1 + z by ring, extPow_def, Complex.norm_cpow_real, norm_div,
      Real.div_rpow (norm_nonneg _) (norm_nonneg _), div_eq_mul_inv,
      ← Real.rpow_neg (norm_nonneg _), ← Complex.ofReal_neg, Complex.norm_cpow_real,
      Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _)]
    have h1sub : ‖(1 : ℂ) - z‖ ≤ 2 :=
      (norm_sub_le (1 : ℂ) z).trans (by rw [norm_one]; linarith [mem_ball_zero_iff.mp hz])
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) h1sub (mul_nonneg hγ0.le hp0.le))
      (Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _)
  refine hmono.trans ?_
  rw [integral_const_mul]
  have hmp : MeasurePreserving (fun θ : AddCircle (1 : ℝ) ↦ h12 + θ)
      unitCircleMeasure unitCircleMeasure := by
    rw [unitCircleMeasure_def]
    exact MeasureTheory.measurePreserving_add_left (AddCircle.haarAddCircle (T := (1 : ℝ))) _
  rw [hmp.integral_comp (Homeomorph.addLeft h12).measurableEmbedding
    (fun θ ↦ ‖qH ((r : ℂ) * circleChar θ)‖ ^ p)]
  exact mul_le_mul_of_nonneg_left (DiskHardySpace.radialMean_le_norm_rpow qH hr) (by positivity)

/-- `extPow γ` packaged as an element of `Complex.DiskHardySpace p` for `1 ≤ p`, `0 < γ < 1 / p`. -/
noncomputable def extPowHardy (p : ℝ) (hp : 1 ≤ p) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / p) :
    DiskHardySpace p :=
  DiskHardySpace.mkOfDifferentiableOn (extPow γ) (differentiableOn_extPow γ)
    (satisfiesHardyBound_extPow hp hγ0 hγ1)

@[simp]
lemma extPowHardy_apply_of_mem {p : ℝ} (hp : 1 ≤ p) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / p)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : extPowHardy p hp γ hγ0 hγ1 z = extPow γ z :=
  DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

/-! ### Boundary values of `extPow` on the unit circle -/

private lemma cayley_exp_I_eq {t : ℝ} (ht_lo : -Real.pi < t) (ht_hi : t < Real.pi) :
    (1 - Complex.exp (Complex.I * (t : ℂ))) / (1 + Complex.exp (Complex.I * (t : ℂ))) =
      -Complex.I * (Real.tan (t / 2) : ℂ) := by
  have hcos_ne : (Real.cos (t / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  set e : ℂ := Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I)
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have he2 : e * e = Complex.exp (Complex.I * (t : ℂ)) := by
    dsimp [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he_inv : Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I) * e = 1 := by
    dsimp [e]; rw [← Complex.exp_add, show (((-(t / 2) : ℝ) : ℂ) * Complex.I +
      ((t / 2 : ℝ) : ℂ) * Complex.I) = 0 by push_cast; ring, Complex.exp_zero]
  have hnum : 1 - Complex.exp (Complex.I * (t : ℂ)) =
      -2 * Complex.I * (Real.sin (t / 2) : ℂ) * e := by
    rw [← he2, show (1 : ℂ) - e * e =
      (Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I) - e) * e by rw [sub_mul, he_inv]]
    dsimp [e]; rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have hden : 1 + Complex.exp (Complex.I * (t : ℂ)) = 2 * (Real.cos (t / 2) : ℂ) * e := by
    rw [← he2, show (1 : ℂ) + e * e =
      (Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I) + e) * e by rw [add_mul, he_inv]]
    dsimp [e]; rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  rw [hnum, hden, Real.tan_eq_sin_div_cos, Complex.ofReal_div]; field_simp [hcos_ne, he_ne]

private lemma extPow_exp_I_of_pos (γ : ℝ) {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) :
    extPow γ (Complex.exp (Complex.I * (t : ℂ))) =
      ((Real.tan (t / 2) ^ γ : ℝ) : ℂ) *
        Complex.exp (-((γ * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  have htan := Real.tan_pos_of_pos_of_lt_pi_div_two (x := t / 2) (by linarith) (by linarith)
  rw [extPow_def, cayley_exp_I_eq (by linarith [Real.pi_pos]) htpi]
  set u : ℝ := Real.tan (t / 2)
  have hz : -Complex.I * (u : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr htan.ne')
  rw [Complex.cpow_def_of_ne_zero hz, Complex.log,
    show ‖-Complex.I * (u : ℂ)‖ = u by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg htan.le],
    Complex.arg_eq_neg_pi_div_two_iff.mpr (by simp [htan]),
    show ((Real.log u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) * (γ : ℂ) =
      ((Real.log u * γ : ℝ) : ℂ) + (-((γ * Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos htan]

private lemma extPow_exp_I_of_neg (γ : ℝ) {t : ℝ} (htpi : -Real.pi < t) (ht0 : t < 0) :
    extPow γ (Complex.exp (Complex.I * (t : ℂ))) =
      (((-Real.tan (t / 2)) ^ γ : ℝ) : ℂ) *
        Complex.exp (((γ * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  have htan_neg : Real.tan (t / 2) < 0 := by
    have hpos := Real.tan_pos_of_pos_of_lt_pi_div_two (x := -(t / 2)) (by linarith) (by linarith)
    rw [Real.tan_neg] at hpos; linarith
  set u : ℝ := -Real.tan (t / 2)
  have hu : 0 < u := neg_pos.mpr htan_neg
  rw [extPow_def, cayley_exp_I_eq htpi (by linarith [Real.pi_pos]),
    show -Complex.I * (Real.tan (t / 2) : ℂ) = Complex.I * (u : ℂ) by dsimp [u]; push_cast; ring]
  have hz : Complex.I * (u : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne')
  rw [Complex.cpow_def_of_ne_zero hz, Complex.log,
    show ‖Complex.I * (u : ℂ)‖ = u by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hu.le],
    Complex.arg_eq_pi_div_two_iff.mpr (by simp [hu]),
    show ((Real.log u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * (γ : ℂ) =
      ((Real.log u * γ : ℝ) : ℂ) + (((γ * Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos hu]

private lemma norm_extPow_exp_I (γ : ℝ) {t : ℝ} (ht_lo : -Real.pi < t) (ht_hi : t < Real.pi)
    (ht0 : t ≠ 0) :
    ‖extPow γ (Complex.exp (Complex.I * (t : ℂ)))‖ = |Real.tan (t / 2)| ^ γ := by
  rcases lt_or_gt_of_ne ht0 with hlt | hgt
  · have htan_neg : Real.tan (t / 2) < 0 := by
      have hpos := Real.tan_pos_of_pos_of_lt_pi_div_two (x := -(t / 2)) (by linarith) (by linarith)
      rw [Real.tan_neg] at hpos; linarith
    rw [extPow_exp_I_of_neg γ ht_lo hlt, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      abs_of_neg htan_neg]
  · have htan := Real.tan_pos_of_pos_of_lt_pi_div_two (x := t / 2) (by linarith) (by linarith)
    rw [extPow_exp_I_of_pos γ hgt ht_hi, norm_mul,
      show -((γ * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
        ((-(γ * Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg htan.le _), abs_of_pos htan]

private lemma continuousAt_extPow_exp_I (γ : ℝ) {t : ℝ} (ht_lo : -Real.pi < t)
    (ht_hi : t < Real.pi) (ht0 : t ≠ 0) :
    ContinuousAt (extPow γ) (Complex.exp (Complex.I * (t : ℂ))) := by
  rw [show extPow γ = fun z ↦ ((1 - z) / (1 + z)) ^ (γ : ℂ) from funext (extPow_def γ)]
  have h1e_ne : (1 : ℂ) + Complex.exp (Complex.I * (t : ℂ)) ≠ 0 := fun h ↦ by
    have hcos_pos := Real.cos_pos_of_mem_Ioo (x := t / 2) ⟨by linarith, by linarith⟩
    have h1 : (1 : ℝ) + Real.cos t = 0 := by
      have hre : ((1 : ℂ) + Complex.exp (Complex.I * (t : ℂ))).re = 0 := by rw [h]; simp
      simpa [mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re] using hre
    have h2 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
      conv_lhs => rw [show t = 2 * (t / 2) by ring]
      exact Real.cos_two_mul (t / 2)
    nlinarith [sq_pos_of_pos hcos_pos]
  have hslit : (1 - Complex.exp (Complex.I * (t : ℂ))) /
      (1 + Complex.exp (Complex.I * (t : ℂ))) ∈ Complex.slitPlane := by
    rw [cayley_exp_I_eq ht_lo ht_hi]; right
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.neg_im, Complex.I_im, Complex.ofReal_re, neg_mul, one_mul, zero_add, neg_ne_zero]
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · have hpos := Real.tan_pos_of_pos_of_lt_pi_div_two (x := -(t / 2)) (by linarith) (by linarith)
      rw [Real.tan_neg] at hpos; linarith
    · exact (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)).ne'
  exact (((continuousAt_const.sub continuousAt_id).div
    (continuousAt_const.add continuousAt_id) h1e_ne).cpow continuousAt_const hslit)

private lemma tendsto_extPow_radial (γ : ℝ) {t : ℝ} (ht_lo : -Real.pi < t)
    (ht_hi : t < Real.pi) (ht0 : t ≠ 0) :
    Tendsto (fun r : ℝ ↦ extPow γ ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
      (𝓝[<] (1 : ℝ)) (𝓝 (extPow γ (Complex.exp (Complex.I * (t : ℂ))))) :=
  (continuousAt_extPow_exp_I γ ht_lo ht_hi ht0).tendsto.comp (by
    simpa [one_mul] using ((Complex.continuous_ofReal.tendsto 1).mul_const
      (Complex.exp (Complex.I * (t : ℂ)))).mono_left nhdsWithin_le_nhds)

private lemma limUnder_extPowHardy_exp_I {p : ℝ} (hp : 1 ≤ p) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1 / p) {t : ℝ} (ht_lo : -Real.pi < t) (ht_hi : t < Real.pi) (ht0 : t ≠ 0) :
    limUnder (𝓝[<] (1 : ℝ))
        (fun r : ℝ ↦ extPowHardy p hp γ hγ0 hγ1 ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) =
      extPow γ (Complex.exp (Complex.I * (t : ℂ))) := by
  refine ((tendsto_extPow_radial γ ht_lo ht_hi ht0).congr' ?_).limUnder_eq
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  exact (extPowHardy_apply_of_mem hp hγ0 hγ1 (mul_exp_I_mem_ball hr.1 hr.2 t)).symm

/-! ### Section 2: `L^p(T)` Norm Blow-Up of `extPowHardy` as `γ → (1 / p)⁻` -/

private lemma inv_pi_sub_le_tan_half {t : ℝ} (ht_lo : Real.pi / 2 ≤ t) (ht_hi : t < Real.pi) :
    (Real.pi - t)⁻¹ ≤ Real.tan (t / 2) := by
  have hcos_pos := Real.cos_pos_of_mem_Ioo (x := t / 2) ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin (t / 2) := by
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
      (x := Real.pi / 4) (y := t / 2) (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    rw [Real.sin_pi_div_four] at hmono
    linarith [Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)]
  have hcos_le : Real.cos (t / 2) ≤ (Real.pi - t) / 2 := by
    rw [← Real.sin_pi_div_two_sub, show Real.pi / 2 - t / 2 = (Real.pi - t) / 2 by ring]
    exact Real.sin_le (by linarith)
  rw [Real.tan_eq_sin_div_cos, inv_eq_one_div, div_le_div_iff₀ (by linarith) hcos_pos]; nlinarith

/-- Quantitative `L^p(T)` lower bound `(2 * π * (1 - p * γ))⁻¹ ≤ ‖extPowHardy p γ‖ ^ p`. -/
lemma inv_le_norm_extPowHardy_rpow {p : ℝ} (hp : 1 ≤ p) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / p) :
    (2 * Real.pi * (1 - p * γ))⁻¹ ≤
      let _ : Fact (1 ≤ p) := ⟨hp⟩
      ‖extPowHardy p hp γ hγ0 hγ1‖ ^ p := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one hp⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpg_lt1 : p * γ < 1 := by
    have h := (mul_lt_mul_iff_of_pos_left hp0).mpr hγ1; rwa [mul_one_div_cancel hp0.ne'] at h
  set f : ℝ → ℝ := fun t ↦
    ‖limUnder (𝓝[<] (1 : ℝ))
      (fun r : ℝ ↦ extPowHardy p hp γ hγ0 hγ1 ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))))‖ ^ p
  have hf_int02 :=
    DiskHardySpace.intervalIntegrable_norm_radialLimit_rpow (extPowHardy p hp γ hγ0 hγ1)
  have hf_per : Function.Periodic f (2 * Real.pi) := fun t ↦ by
    dsimp [f]
    rw [show Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ)) by
      rw [show Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (t : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]]
  have hf_int_pp : IntervalIntegrable f volume (-Real.pi) Real.pi := by
    have hpi : Real.pi ∈ uIcc (0 : ℝ) (2 * Real.pi) := by
      rw [uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    have hshift : IntervalIntegrable f volume (-Real.pi) 0 := by
      have hcomp := (hf_int02.mono_set (uIcc_subset_uIcc hpi right_mem_uIcc)).comp_add_right
        (2 * Real.pi)
      rw [show Real.pi - 2 * Real.pi = -Real.pi by ring,
        show 2 * Real.pi - 2 * Real.pi = 0 by ring] at hcomp
      exact hcomp.congr fun x _ ↦ hf_per x
    exact hshift.trans (hf_int02.mono_set (uIcc_subset_uIcc left_mem_uIcc hpi))
  have hpi1 : Real.pi - 1 ∈ uIcc (-Real.pi) Real.pi := by
    rw [uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨by linarith [Real.two_le_pi], by linarith⟩
  have hf_int_sub := hf_int_pp.mono_set (uIcc_subset_uIcc hpi1 right_mem_uIcc)
  have hlow_int : IntervalIntegrable (fun t : ℝ ↦ (Real.pi - t) ^ (-(p * γ))) volume
      (Real.pi - 1) Real.pi := by
    have hr := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(p * γ))
      (by linarith)
    simpa [sub_self] using (hr.comp_sub_left Real.pi).symm
  have hlow_eval : ∫ t in (Real.pi - 1)..Real.pi, (Real.pi - t) ^ (-(p * γ)) = (1 - p * γ)⁻¹ := by
    have hcomp := intervalIntegral.integral_comp_sub_left (f := fun s : ℝ ↦ s ^ (-(p * γ)))
      (a := Real.pi - 1) (b := Real.pi) Real.pi
    rw [sub_self, show Real.pi - (Real.pi - 1) = 1 by ring] at hcomp
    rw [hcomp, integral_rpow (Or.inl (by linarith)), Real.one_rpow,
      Real.zero_rpow (by linarith), sub_zero, show -(p * γ) + 1 = 1 - p * γ by ring, one_div]
  have hmono_sub : ∫ t in (Real.pi - 1)..Real.pi, (Real.pi - t) ^ (-(p * γ)) ≤
      ∫ t in (Real.pi - 1)..Real.pi, f t := by
    refine intervalIntegral.integral_mono_ae_restrict (by linarith) hlow_int hf_int_sub ?_
    have hne : ∀ᵐ t ∂volume.restrict (Icc (Real.pi - 1) Real.pi), t ≠ Real.pi :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with t ht ht_ne
    have ht_lt : t < Real.pi := lt_of_le_of_ne ht.2 ht_ne
    have ht_pos : 0 < t := by linarith [ht.1, Real.two_le_pi]
    have hf_eq : f t = |Real.tan (t / 2)| ^ (p * γ) := by
      dsimp [f]
      rw [limUnder_extPowHardy_exp_I hp hγ0 hγ1 (by linarith [Real.pi_pos]) ht_lt ht_pos.ne',
        norm_extPow_exp_I γ (by linarith [Real.pi_pos]) ht_lt ht_pos.ne',
        ← Real.rpow_mul (abs_nonneg _), mul_comm γ p]
    rw [hf_eq]
    have htan_ge := inv_pi_sub_le_tan_half (by linarith [ht.1, Real.two_le_pi]) ht_lt
    rw [abs_of_pos (lt_of_lt_of_le (inv_pos.mpr (by linarith)) htan_ge),
      Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith)]
    exact Real.rpow_le_rpow (inv_nonneg.mpr (by linarith)) htan_ge (mul_pos hp0 hγ0).le
  have hsub_le_all : ∫ t in (Real.pi - 1)..Real.pi, f t ≤ ∫ t in (-Real.pi)..Real.pi, f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_int_pp.mono_set (uIcc_subset_uIcc left_mem_uIcc hpi1)) hf_int_sub]
    linarith [intervalIntegral.integral_nonneg (f := f) (a := -Real.pi) (b := Real.pi - 1)
      (μ := volume) (by linarith [Real.two_le_pi]) (fun t _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  rw [DiskHardySpace.norm_rpow_eq_intervalIntegral_neg_pi_pi_radialLimit]
  change (2 * Real.pi * (1 - p * γ))⁻¹ ≤ (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, f t
  rw [mul_inv]
  exact mul_le_mul_of_nonneg_left (hlow_eval ▸ hmono_sub.trans hsub_le_all)
    (inv_nonneg.mpr Real.two_pi_pos.le)

/-! ### Section 3: Minimizing Family `(sharpG, sharpH)` and Sharpness of `a_const p c` -/

/-- Effective holomorphic coefficient in the minimizing family (`KVGJ.tex`, Section 2.2). -/
noncomputable def sharpCoeffG (p c : ℝ) : ℂ :=
  if 2 < p then Complex.I * (R_const p c : ℂ)
  else if c < 1 then 1 else if 1 < c then 0 else Complex.I

/-- Defining equation for `sharpCoeffG`. -/
lemma sharpCoeffG_def (p c : ℝ) :
    sharpCoeffG p c = if 2 < p then Complex.I * (R_const p c : ℂ)
      else if c < 1 then 1 else if 1 < c then 0 else Complex.I := by rfl

/-- Effective co-analytic coefficient in the minimizing family (`KVGJ.tex`, Section 2.2). -/
noncomputable def sharpCoeffH (p c : ℝ) : ℂ :=
  if 2 < p then Complex.I else if c < 1 then 0 else if 1 < c then 1 else Complex.I

/-- Defining equation for `sharpCoeffH`. -/
lemma sharpCoeffH_def (p c : ℝ) :
    sharpCoeffH p c = if 2 < p then Complex.I
      else if c < 1 then 0 else if 1 < c then 1 else Complex.I := by rfl

/-- Holomorphic part of the minimizing sequence for Theorem 1.1. -/
noncomputable def sharpG (p c γ : ℝ) (z : ℂ) : ℂ := sharpCoeffG p c * (extPow γ z - 1)

/-- Defining equation for `sharpG`. -/
lemma sharpG_def (p c γ : ℝ) (z : ℂ) :
    sharpG p c γ z = sharpCoeffG p c * (extPow γ z - 1) := by rfl

/-- Co-analytic part of the minimizing sequence for Theorem 1.1. -/
noncomputable def sharpH (p c γ : ℝ) (z : ℂ) : ℂ := sharpCoeffH p c * (extPow γ z - 1)

/-- Defining equation for `sharpH`. -/
lemma sharpH_def (p c γ : ℝ) (z : ℂ) :
    sharpH p c γ z = sharpCoeffH p c * (extPow γ z - 1) := by rfl

/-- Minimizing harmonic mapping $f_\gamma = g_\gamma + \overline{h_\gamma}$ for Theorem 1.1. -/
noncomputable def sharpF (p c γ : ℝ) (z : ℂ) : ℂ := sharpG p c γ z + star (sharpH p c γ z)

/-- Defining equation for `sharpF`. -/
lemma sharpF_def (p c γ : ℝ) (z : ℂ) :
    sharpF p c γ z = sharpG p c γ z + star (sharpH p c γ z) := by rfl

/-- Limiting extremal harmonic mapping $f = f_{1/p}$ for Theorem 1.1. -/
noncomputable def limitF (p c : ℝ) (z : ℂ) : ℂ := sharpF p c (1 / p) z

/-- Defining equation for `limitF`. -/
lemma limitF_def (p c : ℝ) (z : ℂ) : limitF p c z = sharpF p c (1 / p) z := by rfl

/-- `sharpG p c γ 0 = 0`. -/
@[simp] lemma sharpG_zero (p c γ : ℝ) : sharpG p c γ 0 = 0 := by simp [sharpG_def]

/-- `sharpH p c γ 0 = 0`. -/
@[simp] lemma sharpH_zero (p c γ : ℝ) : sharpH p c γ 0 = 0 := by simp [sharpH_def]

/-- `sharpG p c γ` as an element of `Complex.DiskHardySpace p`. -/
noncomputable def sharpGHardy (p : ℝ) (hp : 1 ≤ p) (c γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / p) :
    DiskHardySpace p :=
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  sharpCoeffG p c • (extPowHardy p hp γ hγ0 hγ1 - DiskHardySpace.monomial p 0)

/-- `sharpH p c γ` as an element of `Complex.DiskHardySpace p`. -/
noncomputable def sharpHHardy (p : ℝ) (hp : 1 ≤ p) (c γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / p) :
    DiskHardySpace p :=
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  sharpCoeffH p c • (extPowHardy p hp γ hγ0 hγ1 - DiskHardySpace.monomial p 0)

lemma sharpGHardy_apply_of_mem {p : ℝ} (hp : 1 ≤ p) (c : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1 / p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    sharpGHardy p hp c γ hγ0 hγ1 z = sharpG p c γ z := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩; simp [sharpGHardy, sharpG_def, hz]

lemma sharpHHardy_apply_of_mem {p : ℝ} (hp : 1 ≤ p) (c : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1 / p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    sharpHHardy p hp c γ hγ0 hγ1 z = sharpH p c γ z := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩; simp [sharpHHardy, sharpH_def, hz]

/-- Every `(sharpG p c γ, sharpH p c γ)` (`0 < γ < 1 / p`) lies in `MemHarmonicHardySpace p`. -/
lemma memHarmonicHardySpace_sharp {p c γ : ℝ} (hp : 1 ≤ p) (hγ0 : 0 < γ) (hγ1 : γ < 1 / p) :
    MemHarmonicHardySpace p (sharpG p c γ) (sharpH p c γ) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [memHarmonicHardySpace_iff]
  have hg_diff : DifferentiableOn ℂ (sharpG p c γ) (ball (0 : ℂ) 1) := by
    rw [show sharpG p c γ = fun z ↦ sharpCoeffG p c * (extPow γ z - 1) from
      funext (sharpG_def p c γ)]
    exact (differentiableOn_const _).mul
      ((differentiableOn_extPow γ).sub (differentiableOn_const 1))
  have hh_diff : DifferentiableOn ℂ (sharpH p c γ) (ball (0 : ℂ) 1) := by
    rw [show sharpH p c γ = fun z ↦ sharpCoeffH p c * (extPow γ z - 1) from
      funext (sharpH_def p c γ)]
    exact (differentiableOn_const _).mul
      ((differentiableOn_extPow γ).sub (differentiableOn_const 1))
  refine ⟨hg_diff, hh_diff, ?_⟩
  set wH := extPowHardy p hp γ hγ0 hγ1 - DiskHardySpace.monomial p 0
  set C : ℝ := ‖sharpCoeffG p c‖ + ‖sharpCoeffH p c‖
  refine (DiskHardySpace.satisfiesHardyBound_iff p _).mpr ⟨C ^ p * ‖wH‖ ^ p, fun r hr ↦ ?_⟩
  rw [DiskHardySpace.radialMean_def]
  have hint_l : Integrable (fun θ ↦ ‖sharpG p c γ ((r : ℂ) * circleChar θ) +
      star (sharpH p c γ ((r : ℂ) * circleChar θ))‖ ^ p) unitCircleMeasure :=
    (((hg_diff.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
      (mul_circleChar_mem_ball hr.1 hr.2)).add
      (continuous_star.comp (hh_diff.continuousOn.comp_continuous
        (continuous_const.mul continuous_circleChar)
        (mul_circleChar_mem_ball hr.1 hr.2)))).norm
      |>.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_r : Integrable (fun θ ↦ C ^ p * ‖wH ((r : ℂ) * circleChar θ)‖ ^ p) unitCircleMeasure :=
    (((wH.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
      (mul_circleChar_mem_ball hr.1 hr.2)).norm.rpow_const fun _ ↦ Or.inr hp0.le)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  calc ∫ θ, ‖sharpG p c γ ((r : ℂ) * circleChar θ) +
          star (sharpH p c γ ((r : ℂ) * circleChar θ))‖ ^ p ∂unitCircleMeasure
      ≤ ∫ θ, C ^ p * ‖wH ((r : ℂ) * circleChar θ)‖ ^ p ∂unitCircleMeasure := by
        refine integral_mono hint_l hint_r fun θ ↦ ?_
        set z : ℂ := (r : ℂ) * circleChar θ
        have hz : z ∈ ball (0 : ℂ) 1 := mul_circleChar_mem_ball hr.1 hr.2 θ
        have htri : ‖sharpG p c γ z + star (sharpH p c γ z)‖ ≤ C * ‖wH z‖ := by
          rw [sharpG_def, sharpH_def, show wH z = extPow γ z - 1 by
            dsimp only [wH]
            rw [DiskHardySpace.sub_apply, extPowHardy_apply_of_mem hp hγ0 hγ1 hz,
              DiskHardySpace.monomial_apply_of_mem 0 hz, pow_zero]]
          exact (norm_add_le _ _).trans_eq (by rw [norm_star, norm_mul, norm_mul]; ring)
        rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) htri hp0.le
    _ = C ^ p * DiskHardySpace.radialMean p wH r := by
        rw [integral_const_mul, DiskHardySpace.radialMean_def]
    _ ≤ C ^ p * ‖wH‖ ^ p := mul_le_mul_of_nonneg_left (DiskHardySpace.radialMean_le_norm_rpow wH hr)
        (Real.rpow_nonneg (by positivity) _)

private noncomputable def sharpNumCoeff (p c : ℝ) : ℝ :=
  Real.sqrt (‖sharpCoeffG p c‖ ^ 2 + c * ‖sharpCoeffH p c‖ ^ 2)

private lemma sharpNumCoeff_nonneg (p c : ℝ) : 0 ≤ sharpNumCoeff p c := Real.sqrt_nonneg _

private noncomputable def sharpDenCoeff (p c γ : ℝ) : ℝ :=
  if 2 < p then Real.sqrt (1 + R_const p c ^ 2 - 2 * R_const p c * Real.cos (γ * Real.pi))
  else if c < 1 ∨ 1 < c then 1
  else Real.sqrt (2 - 2 * Real.cos (γ * Real.pi))

private lemma norm_mul_exp_sub_exp (R α : ℝ) :
    ‖(R : ℂ) * Complex.exp (-((α : ℂ) * Complex.I)) - Complex.exp ((α : ℂ) * Complex.I)‖ =
      Real.sqrt (1 + R ^ 2 - 2 * R * Real.cos (2 * α)) := by
  have h1 : Complex.exp (-((α : ℂ) * Complex.I)) =
      Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  have hsq :
      ‖(R : ℂ) * Complex.exp (-((α : ℂ) * Complex.I)) - Complex.exp ((α : ℂ) * Complex.I)‖ ^ 2 =
        1 + R ^ 2 - 2 * R * Real.cos (2 * α) := by
    rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero,
      Complex.sub_im, Complex.mul_im, add_zero, Real.cos_neg, Real.sin_neg]
    linear_combination (R ^ 2 + 2 * R + 1) * Real.sin_sq_add_cos_sq α + 2 * R * Real.cos_two_mul α
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_sharpLead_exp_I (p c γ : ℝ) {t : ℝ} (ht_lo : -Real.pi < t)
    (ht_hi : t < Real.pi) (ht0 : t ≠ 0) :
    ‖sharpCoeffG p c * extPow γ (Complex.exp (Complex.I * (t : ℂ))) +
        star (sharpCoeffH p c * extPow γ (Complex.exp (Complex.I * (t : ℂ))))‖ =
      sharpDenCoeff p c γ * ‖extPow γ (Complex.exp (Complex.I * (t : ℂ)))‖ := by
  have hnorm_e := norm_extPow_exp_I γ ht_lo ht_hi ht0
  set e : ℂ := extPow γ (Complex.exp (Complex.I * (t : ℂ)))
  have hlin : ∀ R : ℝ, ‖Complex.I * (R : ℂ) * e + star (Complex.I * e)‖ =
      Real.sqrt (1 + R ^ 2 - 2 * R * Real.cos (γ * Real.pi)) * ‖e‖ := fun R ↦ by
    rw [show Complex.I * (R : ℂ) * e + star (Complex.I * e) = Complex.I * ((R : ℂ) * e - star e) by
        rw [star_mul, Complex.star_def, Complex.conj_I]; ring,
      norm_mul, Complex.norm_I, one_mul]
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · have htan_neg : Real.tan (t / 2) < 0 := by
        have hpos :=
          Real.tan_pos_of_pos_of_lt_pi_div_two (x := -(t / 2)) (by linarith) (by linarith)
        rw [Real.tan_neg] at hpos; linarith
      set u : ℝ := (-Real.tan (t / 2)) ^ γ
      have he_eq : e = (u : ℂ) * Complex.exp (((γ * Real.pi / 2 : ℝ) : ℂ) * Complex.I) :=
        extPow_exp_I_of_neg γ ht_lo hlt
      have hstar_e :
          star e = (u : ℂ) * Complex.exp (-(((γ * Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
        rw [he_eq, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
          map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]; ring
      have hsub : (R : ℂ) * e - star e = (u : ℂ) * star ((R : ℂ) *
          Complex.exp (-(((γ * Real.pi / 2 : ℝ) : ℂ) * Complex.I)) -
          Complex.exp (((γ * Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
        rw [hstar_e, he_eq, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal,
          ← Complex.exp_conj, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal,
          Complex.conj_I, mul_neg, neg_neg]; ring
      rw [hsub, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
        norm_mul_exp_sub_exp R (γ * Real.pi / 2), show 2 * (γ * Real.pi / 2) = γ * Real.pi by ring,
        hnorm_e, abs_of_neg htan_neg]; ring
    · have htan := Real.tan_pos_of_pos_of_lt_pi_div_two (x := t / 2) (by linarith) (by linarith)
      set u : ℝ := Real.tan (t / 2) ^ γ
      have he_eq : e = (u : ℂ) * Complex.exp (-((γ * Real.pi / 2 : ℝ) : ℂ) * Complex.I) :=
        extPow_exp_I_of_pos γ hgt ht_hi
      have hstar_e : star e = (u : ℂ) * Complex.exp (((γ * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [he_eq, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
          map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg, neg_neg]; ring
      have hsub : (R : ℂ) * e - star e = (u : ℂ) * ((R : ℂ) *
          Complex.exp (-(((γ * Real.pi / 2 : ℝ) : ℂ) * Complex.I)) -
          Complex.exp (((γ * Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
        rw [hstar_e, he_eq, neg_mul]; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg htan.le _),
        norm_mul_exp_sub_exp R (γ * Real.pi / 2), show 2 * (γ * Real.pi / 2) = γ * Real.pi by ring,
        hnorm_e, abs_of_pos htan]; ring
  rw [sharpCoeffG_def, sharpCoeffH_def, sharpDenCoeff]
  by_cases hp2 : 2 < p
  · simp only [hp2, ↓reduceIte]; exact hlin (R_const p c)
  · rcases lt_trichotomy c 1 with hc1 | rfl | hc2
    · simp [hp2, hc1]
    · simp only [hp2, lt_irrefl, ↓reduceIte, or_self]
      rw [show (2 : ℝ) - 2 * Real.cos (γ * Real.pi) =
        1 + 1 ^ 2 - 2 * 1 * Real.cos (γ * Real.pi) by ring]
      simpa using hlin 1
    · simp [hp2, not_lt.mpr hc2.le, hc2]

private lemma sharpDenCoeff_pos_at_inv {p c : ℝ} (hp : 2 ≤ p) : 0 < sharpDenCoeff p c (1 / p) := by
  rw [sharpDenCoeff]
  split_ifs with hp2 _
  · apply Real.sqrt_pos.mpr
    have hsin : 0 < Real.sin (Real.pi / p) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
        (by rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos])
    rw [show 1 / p * Real.pi = Real.pi / p by ring,
      show 1 + R_const p c ^ 2 - 2 * R_const p c * Real.cos (Real.pi / p) =
        (R_const p c - Real.cos (Real.pi / p)) ^ 2 + Real.sin (Real.pi / p) ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi / p)]]; positivity
  · exact zero_lt_one
  · rw [le_antisymm (not_lt.mp hp2) hp, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring,
      Real.cos_pi_div_two]; norm_num

private lemma sharpDenCoeff_nonneg (p c γ : ℝ) : 0 ≤ sharpDenCoeff p c γ := by
  rw [sharpDenCoeff]; split_ifs <;> positivity

private lemma continuous_sharpDenCoeff (p c : ℝ) : Continuous (sharpDenCoeff p c) := by
  unfold sharpDenCoeff
  split_ifs
  · exact Real.continuous_sqrt.comp (continuous_const.sub
      (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))))
  · exact continuous_const
  · exact Real.continuous_sqrt.comp (continuous_const.sub
      (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))))

private lemma sharpNumCoeff_div_sharpDenCoeff_eq {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c) :
    sharpNumCoeff p c / sharpDenCoeff p c (1 / p) = a_const p c := by
  have ha_pos := a_const_pos hp hc
  by_cases hp2 : 2 < p
  · set q : ℝ := Real.pi / p; set R : ℝ := R_const p c
    have hRcos : 0 < R - Real.cos q := sub_pos.mpr (R_const_bounds hp2 hc).1
    have hRpos : 0 < R := R_const_pos hp2 hc
    have hnum_eq : sharpNumCoeff p c = Real.sqrt (R ^ 2 + c) := by
      rw [sharpNumCoeff, sharpCoeffG_def, sharpCoeffH_def]
      simp only [hp2, ↓reduceIte, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, one_pow,
        mul_one]
      rw [Real.norm_of_nonneg (R_const_pos hp2 hc).le]
    have hden_eq : sharpDenCoeff p c (1 / p) = Real.sqrt (1 + R ^ 2 - 2 * R * Real.cos q) := by
      rw [sharpDenCoeff]
      simp only [hp2, ↓reduceIte, show 1 / p * Real.pi = q by dsimp [q]; ring]; rfl
    have hquad_pos : 0 < 1 + R ^ 2 - 2 * R * Real.cos q := by
      have hsin : 0 < Real.sin q :=
        Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
          (by rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos])
      rw [show 1 + R ^ 2 - 2 * R * Real.cos q = (R - Real.cos q) ^ 2 + Real.sin q ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq q]]; positivity
    have hrat : (R ^ 2 + c) / (1 + R ^ 2 - 2 * R * Real.cos q) = R / (R - Real.cos q) := by
      have hcR := (eq_div_iff hRcos.ne').mp (c_eq_of_R_const hp2 hc)
      rw [div_eq_div_iff hquad_pos.ne' hRcos.ne']; nlinarith
    have ha_sq : a_const p c ^ 2 = R / (R - Real.cos q) := by
      have h1 : (a_const p c ^ 2) ^ (p / 2) = (R / (R - Real.cos q)) ^ (p / 2) := by
        rw [← Real.rpow_natCast (a_const p c) 2, ← Real.rpow_mul ha_pos.le,
          show (2 : ℕ) * (p / 2) = p by push_cast; ring, a_const_rpow_eq_A_const hc,
          A_const_eq_of_R_const hp2 hc]
      have h2 := congrArg (fun x : ℝ ↦ x ^ (2 / p)) h1
      rw [← Real.rpow_mul (sq_nonneg _), ← Real.rpow_mul (div_nonneg hRpos.le hRcos.le),
        show p / 2 * (2 / p) = 1 by field_simp [show p ≠ 0 by linarith],
        Real.rpow_one, Real.rpow_one] at h2; exact h2
    rw [hnum_eq, hden_eq, ← Real.sqrt_div (by positivity), hrat, ← ha_sq, Real.sqrt_sq ha_pos.le]
  · have hp_eq : p = 2 := le_antisymm (not_lt.mp hp2) hp; subst hp_eq
    have ha2 : a_const 2 c = Real.sqrt (max 1 c) := by
      have h := a_const_rpow_eq_A_const (p := (2 : ℝ)) hc
      rw [A_const_two, Real.rpow_two] at h; rw [← h, Real.sqrt_sq ha_pos.le]
    rw [sharpNumCoeff, sharpDenCoeff, sharpCoeffG_def, sharpCoeffH_def, ha2]
    rcases lt_trichotomy c 1 with hc1 | rfl | hc2
    · simp [hc1, max_eq_left hc1.le]
    · rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]; simp; norm_num
    · simp [not_lt.mpr hc2.le, hc2, max_eq_right hc2.le]

private lemma ae_circleChar_exp_I :
    ∀ᵐ θ : AddCircle (1 : ℝ) ∂unitCircleMeasure,
      ∃ t : ℝ, -Real.pi < t ∧ t < Real.pi ∧ t ≠ 0 ∧
        circleChar θ = Complex.exp (Complex.I * (t : ℂ)) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set h12 : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  have hsing : ∀ a : AddCircle (1 : ℝ),
      (volume : Measure (AddCircle (1 : ℝ))) ({a} : Set (AddCircle (1 : ℝ))) = 0 :=
    fun a ↦ by rw [← closedBall_zero, AddCircle.volume_closedBall]; simp
  have hnull :
      unitCircleMeasure ({(0 : AddCircle (1 : ℝ)), h12} : Set (AddCircle (1 : ℝ))) = 0 := by
    rw [unitCircleMeasure_def, show (AddCircle.haarAddCircle (T := (1 : ℝ))) = volume by
      simp [AddCircle.volume_eq_smul_haarAddCircle], Set.insert_eq]
    exact measure_union_null (hsing _) (hsing _)
  have hae : ∀ᵐ θ : AddCircle (1 : ℝ) ∂unitCircleMeasure, θ ≠ 0 ∧ θ ≠ h12 := by
    rw [ae_iff]
    exact measure_mono_null (fun θ hθ ↦ by
      simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hθ; exact hθ) hnull
  filter_upwards [hae] with θ ⟨hθ0, hθh⟩
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective θ
  set x : ℝ := toIocMod zero_lt_one (-(1 / 2 : ℝ)) u
  have hx_mem := toIocMod_mem_Ioc zero_lt_one (-(1 / 2 : ℝ)) u
  have hx_coe : (x : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ)) := by
    change QuotientAddGroup.mk x = QuotientAddGroup.mk u
    refine (QuotientAddGroup.eq).mpr ?_
    rw [show -x + u = -(x - u) by ring, toIocMod_sub_self zero_lt_one (-(1 / 2 : ℝ)) u]
    exact ⟨toIocDiv zero_lt_one (-(1 / 2 : ℝ)) u, by simp⟩
  have hx_ne0 : x ≠ 0 := fun h0 ↦ hθ0 (by rw [← hx_coe, h0]; rfl)
  have hx_lt : x < 1 / 2 :=
    lt_of_le_of_ne (by linarith [hx_mem.2]) (fun hh ↦ hθh (by rw [← hx_coe, hh]))
  refine ⟨2 * Real.pi * x, by nlinarith [hx_mem.1, Real.pi_pos],
    by nlinarith [hx_lt, Real.pi_pos], mul_ne_zero Real.two_pi_pos.ne' hx_ne0, ?_⟩
  rw [← hx_coe, circleChar_coe_real]; congr 1; push_cast; ring

private lemma radialLimit_sharp_of_circleChar {p c γ : ℝ} (hp : 1 ≤ p) (hγ0 : 0 < γ)
    (hγ1 : γ < 1 / p) {θ : AddCircle (1 : ℝ)} {t : ℝ} (ht_lo : -Real.pi < t)
    (ht_hi : t < Real.pi) (ht0 : t ≠ 0)
    (hch : circleChar θ = Complex.exp (Complex.I * (t : ℂ))) :
    let _ : Fact (1 ≤ p) := ⟨hp⟩
    DiskHardySpace.radialLimit (extPowHardy p hp γ hγ0 hγ1) θ =
        extPow γ (Complex.exp (Complex.I * (t : ℂ))) ∧
      DiskHardySpace.radialLimit
          (extPowHardy p hp γ hγ0 hγ1 - DiskHardySpace.monomial p 0) θ =
        extPow γ (Complex.exp (Complex.I * (t : ℂ))) - 1 ∧
      DiskHardySpace.radialLimit (sharpGHardy p hp c γ hγ0 hγ1) θ =
        sharpCoeffG p c * (extPow γ (Complex.exp (Complex.I * (t : ℂ))) - 1) ∧
      DiskHardySpace.radialLimit (sharpHHardy p hp c γ hγ0 hγ1) θ =
        sharpCoeffH p c * (extPow γ (Complex.exp (Complex.I * (t : ℂ))) - 1) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hlim_e : Tendsto (fun r : ℝ ↦ extPowHardy p hp γ hγ0 hγ1 ((r : ℂ) * circleChar θ))
      (𝓝[<] (1 : ℝ)) (𝓝 (extPow γ (Complex.exp (Complex.I * (t : ℂ))))) := by
    refine (tendsto_extPow_radial γ ht_lo ht_hi ht0).congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    rw [extPowHardy_apply_of_mem hp hγ0 hγ1 (mul_circleChar_mem_ball hr.1 hr.2 θ), hch]
  refine ⟨DiskHardySpace.radialLimit_eq_of_tendsto hlim_e,
    DiskHardySpace.radialLimit_eq_of_tendsto ((hlim_e.sub tendsto_const_nhds).congr'
      (by filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
          simp [mul_circleChar_mem_ball hr.1 hr.2 θ])),
    DiskHardySpace.radialLimit_eq_of_tendsto
      (((hlim_e.sub tendsto_const_nhds).const_mul (sharpCoeffG p c)).congr'
        (by filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
            simp [sharpGHardy, mul_circleChar_mem_ball hr.1 hr.2 θ])),
    DiskHardySpace.radialLimit_eq_of_tendsto
      (((hlim_e.sub tendsto_const_nhds).const_mul (sharpCoeffH p c)).congr'
        (by filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
            simp [sharpHHardy, mul_circleChar_mem_ball hr.1 hr.2 θ]))⟩

private lemma toReal_eLpNorm_eq_integral_rpow {p : ℝ} (hp : 0 < p) {w : AddCircle (1 : ℝ) → ℂ}
    (hw : MemLp w (ENNReal.ofReal p) unitCircleMeasure) :
    (eLpNorm w (ENNReal.ofReal p) unitCircleMeasure).toReal =
      (∫ θ, ‖w θ‖ ^ p ∂unitCircleMeasure) ^ (1 / p) := by
  have hi : Integrable (fun θ ↦ ‖w θ‖ ^ p) unitCircleMeasure := by
    have h := hw.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp.le] at h
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hw.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow,
    show ∫⁻ θ, ‖w θ‖ₑ ^ p ∂unitCircleMeasure =
        ENNReal.ofReal (∫ θ, ‖w θ‖ ^ p ∂unitCircleMeasure) by
      rw [ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact lintegral_congr fun θ ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le],
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

private lemma sharp_num_integral_eq {p c γ : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (hγ0 : 0 < γ)
    (hγ1 : γ < 1 / p) :
    (∫ θ, (‖DiskHardySpace.radialLimit (sharpGHardy p hp c γ hγ0 hγ1) θ‖ ^ 2 +
        c * ‖DiskHardySpace.radialLimit (sharpHHardy p hp c γ hγ0 hγ1) θ‖ ^ 2) ^ (p / 2)
        ∂unitCircleMeasure) ^ (1 / p) =
      let _ : Fact (1 ≤ p) := ⟨hp⟩
      sharpNumCoeff p c * ‖extPowHardy p hp γ hγ0 hγ1 - DiskHardySpace.monomial p 0‖ := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one hp⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set wH := extPowHardy p hp γ hγ0 hγ1 - DiskHardySpace.monomial p 0
  have hae : ∀ᵐ θ ∂unitCircleMeasure,
      (‖DiskHardySpace.radialLimit (sharpGHardy p hp c γ hγ0 hγ1) θ‖ ^ 2 +
        c * ‖DiskHardySpace.radialLimit (sharpHHardy p hp c γ hγ0 hγ1) θ‖ ^ 2) ^ (p / 2) =
      sharpNumCoeff p c ^ p * ‖DiskHardySpace.radialLimit wH θ‖ ^ p := by
    filter_upwards [ae_circleChar_exp_I] with θ ⟨t, ht_lo, ht_hi, ht0, hch⟩
    obtain ⟨_, hlim_w, hlim_g, hlim_h⟩ :=
      radialLimit_sharp_of_circleChar (c := c) hp hγ0 hγ1 ht_lo ht_hi ht0 hch
    rw [hlim_g, hlim_h, hlim_w, norm_mul, norm_mul,
      show (‖sharpCoeffG p c‖ * ‖extPow γ (Complex.exp (Complex.I * (t : ℂ))) - 1‖) ^ 2 +
          c * (‖sharpCoeffH p c‖ * ‖extPow γ (Complex.exp (Complex.I * (t : ℂ))) - 1‖) ^ 2 =
          sharpNumCoeff p c ^ 2 * ‖extPow γ (Complex.exp (Complex.I * (t : ℂ))) - 1‖ ^ 2 by
        rw [sharpNumCoeff, Real.sq_sqrt (by positivity)]; ring,
      Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_natCast (sharpNumCoeff p c) 2,
      ← Real.rpow_natCast (‖_‖) 2, ← Real.rpow_mul (sharpNumCoeff_nonneg p c),
      ← Real.rpow_mul (norm_nonneg _)]
    simp only [Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [integral_congr_ae hae, integral_const_mul,
    ← DiskHardySpace.norm_rpow_eq_integral_radialLimit wH,
    Real.mul_rpow (Real.rpow_nonneg (sharpNumCoeff_nonneg p c) _)
      (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (sharpNumCoeff_nonneg p c), ← Real.rpow_mul (norm_nonneg _),
    mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one]

private lemma sharp_den_integral_approx {p c γ : ℝ} (hp : 1 ≤ p) (hγ0 : 0 < γ) (hγ1 : γ < 1 / p) :
    let _ : Fact (1 ≤ p) := ⟨hp⟩
    |(∫ θ, ‖DiskHardySpace.radialLimit (sharpGHardy p hp c γ hγ0 hγ1) θ +
          star (DiskHardySpace.radialLimit (sharpHHardy p hp c γ hγ0 hγ1) θ)‖ ^ p
          ∂unitCircleMeasure) ^ (1 / p) -
        sharpDenCoeff p c γ * ‖extPowHardy p hp γ hγ0 hγ1‖| ≤
      ‖sharpCoeffG p c + star (sharpCoeffH p c)‖ := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one hp⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set μ := unitCircleMeasure; set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp
  set eH := extPowHardy p hp γ hγ0 hγ1
  set f_bdy : AddCircle (1 : ℝ) → ℂ := fun θ ↦
    DiskHardySpace.radialLimit (sharpGHardy p hp c γ hγ0 hγ1) θ +
      star (DiskHardySpace.radialLimit (sharpHHardy p hp c γ hγ0 hγ1) θ)
  set u : AddCircle (1 : ℝ) → ℂ := fun θ ↦
    sharpCoeffG p c * DiskHardySpace.radialLimit eH θ +
      star (sharpCoeffH p c * DiskHardySpace.radialLimit eH θ)
  set c0 : ℂ := sharpCoeffG p c + star (sharpCoeffH p c)
  set v : AddCircle (1 : ℝ) → ℂ := fun _ ↦ c0
  have he_mem := DiskHardySpace.memLp_radialLimit eH
  have hstar_mem : MemLp (fun θ ↦ star (sharpCoeffH p c * DiskHardySpace.radialLimit eH θ)) q μ :=
    ((he_mem.const_mul (sharpCoeffH p c)).norm).mono'
      (continuous_star.comp_aestronglyMeasurable
        (he_mem.const_mul (sharpCoeffH p c)).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by simp)
  have hu_mem : MemLp u q μ := (he_mem.const_mul (sharpCoeffG p c)).add hstar_mem
  have hv_mem : MemLp v q μ := memLp_const c0
  have hae_eq : f_bdy =ᵐ[μ] (u - v) := by
    filter_upwards [ae_circleChar_exp_I] with θ ⟨t, ht_lo, ht_hi, ht0, hch⟩
    obtain ⟨hre, _, hrg, hrh⟩ :=
      radialLimit_sharp_of_circleChar (c := c) hp hγ0 hγ1 ht_lo ht_hi ht0 hch
    change f_bdy θ = u θ - v θ; dsimp only [f_bdy, u, v, c0]
    rw [hrg, hrh, hre, mul_sub, mul_one, mul_sub, mul_one, star_sub]; ring
  have hf_mem : MemLp f_bdy q μ := (hu_mem.sub hv_mem).ae_eq hae_eq.symm
  have hu_norm : (eLpNorm u q μ).toReal = sharpDenCoeff p c γ * ‖eH‖ := by
    rw [toReal_eLpNorm_eq_integral_rpow hp0 hu_mem]
    have hae_u : ∀ᵐ θ ∂μ, ‖u θ‖ ^ p =
        sharpDenCoeff p c γ ^ p * ‖DiskHardySpace.radialLimit eH θ‖ ^ p := by
      filter_upwards [ae_circleChar_exp_I] with θ ⟨t, ht_lo, ht_hi, ht0, hch⟩
      obtain ⟨hre, _, _, _⟩ :=
        radialLimit_sharp_of_circleChar (c := c) hp hγ0 hγ1 ht_lo ht_hi ht0 hch
      dsimp only [u]; rw [hre, norm_sharpLead_exp_I p c γ ht_lo ht_hi ht0,
        Real.mul_rpow (sharpDenCoeff_nonneg p c γ) (norm_nonneg _)]
    rw [integral_congr_ae hae_u, integral_const_mul,
      ← DiskHardySpace.norm_rpow_eq_integral_radialLimit eH,
      Real.mul_rpow (Real.rpow_nonneg (sharpDenCoeff_nonneg p c γ) _)
        (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (sharpDenCoeff_nonneg p c γ), ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one]
  have hv_norm : (eLpNorm v q μ).toReal = ‖c0‖ := by
    rw [toReal_eLpNorm_eq_integral_rpow hp0 hv_mem]
    simp only [v, integral_const, probReal_univ, one_smul, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hle1 : (eLpNorm f_bdy q μ).toReal ≤ (eLpNorm u q μ).toReal + (eLpNorm v q μ).toReal := by
    rw [eLpNorm_congr_ae hae_eq]
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu_mem.eLpNorm_lt_top.ne,
      hv_mem.eLpNorm_lt_top.ne⟩) (eLpNorm_sub_le (f := u) (g := v) (μ := μ) hq1)).trans_eq
      (ENNReal.toReal_add hu_mem.eLpNorm_lt_top.ne hv_mem.eLpNorm_lt_top.ne)
  have hle2 : (eLpNorm u q μ).toReal ≤ (eLpNorm f_bdy q μ).toReal + (eLpNorm v q μ).toReal := by
    have hae_u' : u =ᵐ[μ] f_bdy + v := hae_eq.mono fun θ hθ ↦ by
      have hθ' : f_bdy θ = u θ - v θ := hθ
      change u θ = f_bdy θ + v θ; rw [hθ']; ring
    rw [eLpNorm_congr_ae hae_u']
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_mem.eLpNorm_lt_top.ne,
      hv_mem.eLpNorm_lt_top.ne⟩) (eLpNorm_add_le (f := f_bdy) (g := v) (μ := μ) hq1)).trans_eq
      (ENNReal.toReal_add hf_mem.eLpNorm_lt_top.ne hv_mem.eLpNorm_lt_top.ne)
  rw [toReal_eLpNorm_eq_integral_rpow hp0 hf_mem, hu_norm, hv_norm] at hle1 hle2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The boundary `L^p(T)` norm ratio of the minimizing family `(sharpG p c γ, sharpH p c γ)`
converges to the optimal constant `a_const p c` as `γ → (1 / p)⁻`. -/
theorem tendsto_sharp_ratio {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c) :
    Tendsto
      (fun γ : ℝ ↦
        if h : 0 < γ ∧ γ < 1 / p then
          (∫ θ, (‖DiskHardySpace.radialLimit (sharpGHardy p (by linarith) c γ h.1 h.2) θ‖ ^ 2 +
            c * ‖DiskHardySpace.radialLimit (sharpHHardy p (by linarith) c γ h.1 h.2) θ‖ ^ 2) ^
              (p / 2) ∂unitCircleMeasure) ^ (1 / p) /
          (∫ θ, ‖DiskHardySpace.radialLimit (sharpGHardy p (by linarith) c γ h.1 h.2) θ +
            star (DiskHardySpace.radialLimit (sharpHHardy p (by linarith) c γ h.1 h.2) θ)‖ ^ p
            ∂unitCircleMeasure) ^ (1 / p)
        else 0)
      (𝓝[<] (1 / p)) (𝓝 (a_const p c)) := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  set Nnorm : ℝ → ℝ := fun γ ↦
    if h : 0 < γ ∧ γ < 1 / p then ‖extPowHardy p hp1 γ h.1 h.2‖ else 1
  have hNnorm_top : Tendsto Nnorm (𝓝[<] (1 / p)) atTop := by
    rw [Filter.tendsto_atTop]; intro B
    set M : ℝ := max B 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    set δ : ℝ := (2 * Real.pi * M ^ p * p)⁻¹
    filter_upwards [Ioo_mem_nhdsLT (max_lt (div_pos zero_lt_one hp0)
      (sub_lt_self _ (by positivity : 0 < δ)))] with γ ⟨hlo, hhi⟩
    have hγ0 : 0 < γ := lt_of_le_of_lt (le_max_left _ _) hlo
    have h1pg_pos : 0 < 1 - p * γ := by
      have h := (mul_lt_mul_iff_of_pos_left hp0).mpr hhi; rw [mul_one_div_cancel hp0.ne'] at h
      linarith
    have h1pg_lt : 1 - p * γ < (2 * Real.pi * M ^ p)⁻¹ := by
      have h2 := (mul_lt_mul_iff_of_pos_left hp0).mpr
        (by linarith [lt_of_le_of_lt (le_max_right _ _) hlo] : 1 / p - γ < δ)
      rw [mul_sub, mul_one_div_cancel hp0.ne'] at h2
      have h3 : p * δ = (2 * Real.pi * M ^ p)⁻¹ := by
        dsimp [δ]; field_simp [hp0.ne', Real.pi_ne_zero]
      linarith
    have hinv_ge : M ^ p ≤ (2 * Real.pi * (1 - p * γ))⁻¹ := by
      rw [le_inv_comm₀ (by positivity) (by positivity)]
      have h := (mul_lt_mul_iff_of_pos_left Real.two_pi_pos).mpr h1pg_lt
      have hrhs : 2 * Real.pi * (2 * Real.pi * M ^ p)⁻¹ = (M ^ p)⁻¹ := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hnorm_ge : M ≤ ‖extPowHardy p hp1 γ hγ0 hhi‖ := by
      calc M = (M ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ ≤ (‖extPowHardy p hp1 γ hγ0 hhi‖ ^ p) ^ (1 / p) := Real.rpow_le_rpow (by positivity)
            (hinv_ge.trans (inv_le_norm_extPowHardy_rpow hp1 hγ0 hhi)) (by positivity)
        _ = ‖extPowHardy p hp1 γ hγ0 hhi‖ := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    dsimp only [Nnorm]; split_ifs with h'
    · exact (le_max_left B 1).trans hnorm_ge
    · exact absurd ⟨hγ0, hhi⟩ h'
  have hinv_zero : Tendsto (fun γ ↦ (Nnorm γ)⁻¹) (𝓝[<] (1 / p)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hNnorm_top
  set NumScaled : ℝ → ℝ := fun γ ↦
    if h : 0 < γ ∧ γ < 1 / p then
      (∫ θ, (‖DiskHardySpace.radialLimit (sharpGHardy p hp1 c γ h.1 h.2) θ‖ ^ 2 +
        c * ‖DiskHardySpace.radialLimit (sharpHHardy p hp1 c γ h.1 h.2) θ‖ ^ 2) ^ (p / 2)
        ∂unitCircleMeasure) ^ (1 / p) / Nnorm γ
    else 0
  set DenScaled : ℝ → ℝ := fun γ ↦
    if h : 0 < γ ∧ γ < 1 / p then
      (∫ θ, ‖DiskHardySpace.radialLimit (sharpGHardy p hp1 c γ h.1 h.2) θ +
        star (DiskHardySpace.radialLimit (sharpHHardy p hp1 c γ h.1 h.2) θ)‖ ^ p
        ∂unitCircleMeasure) ^ (1 / p) / Nnorm γ
    else 0
  have hNnorm_pos : ∀ᶠ γ in 𝓝[<] (1 / p), 0 < Nnorm γ := hNnorm_top.eventually_gt_atTop 0
  have hγ_mem : ∀ᶠ γ in 𝓝[<] (1 / p), 0 < γ ∧ γ < 1 / p := Ioo_mem_nhdsLT (div_pos zero_lt_one hp0)
  have hNum_lim : Tendsto NumScaled (𝓝[<] (1 / p)) (𝓝 (sharpNumCoeff p c)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa [mul_zero] using hinv_zero.const_mul (sharpNumCoeff p c))
    filter_upwards [hγ_mem, hNnorm_pos] with γ h hpos
    have hNn : Nnorm γ = ‖extPowHardy p hp1 γ h.1 h.2‖ := by dsimp only [Nnorm]; split_ifs; rfl
    have hpos' : 0 < ‖extPowHardy p hp1 γ h.1 h.2‖ := hNn ▸ hpos
    rw [Real.norm_eq_abs]; dsimp only [NumScaled]; split_ifs
    rw [sharp_num_integral_eq hp1 hc h.1 h.2, hNn]; dsimp only
    rw [show sharpNumCoeff p c * ‖extPowHardy p hp1 γ h.1 h.2 - DiskHardySpace.monomial p 0‖ /
        ‖extPowHardy p hp1 γ h.1 h.2‖ - sharpNumCoeff p c =
        sharpNumCoeff p c * ((‖extPowHardy p hp1 γ h.1 h.2 - DiskHardySpace.monomial p 0‖ -
          ‖extPowHardy p hp1 γ h.1 h.2‖) / ‖extPowHardy p hp1 γ h.1 h.2‖) by
      field_simp [hpos'.ne'],
      abs_mul, abs_of_nonneg (sharpNumCoeff_nonneg p c), abs_div, abs_of_pos hpos',
      div_eq_mul_inv, ← mul_assoc]
    have htri : |‖extPowHardy p hp1 γ h.1 h.2 - DiskHardySpace.monomial p 0‖ -
        ‖extPowHardy p hp1 γ h.1 h.2‖| ≤ 1 := by
      simpa [sub_sub_cancel_left, norm_neg, DiskHardySpace.norm_monomial] using
        abs_norm_sub_norm_le
          (extPowHardy p hp1 γ h.1 h.2 - DiskHardySpace.monomial p 0)
          (extPowHardy p hp1 γ h.1 h.2)
    have hmul := mul_le_mul_of_nonneg_left htri (sharpNumCoeff_nonneg p c)
    rw [mul_one] at hmul; exact mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hpos'.le)
  have hDen_lim : Tendsto DenScaled (𝓝[<] (1 / p)) (𝓝 (sharpDenCoeff p c (1 / p))) := by
    have hdiff_zero : Tendsto (fun γ ↦ DenScaled γ - sharpDenCoeff p c γ) (𝓝[<] (1 / p)) (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa [mul_zero] using hinv_zero.const_mul ‖sharpCoeffG p c + star (sharpCoeffH p c)‖)
      filter_upwards [hγ_mem, hNnorm_pos] with γ h hpos
      have hNn : Nnorm γ = ‖extPowHardy p hp1 γ h.1 h.2‖ := by dsimp only [Nnorm]; split_ifs; rfl
      have hpos' : 0 < ‖extPowHardy p hp1 γ h.1 h.2‖ := hNn ▸ hpos
      rw [sub_zero, Real.norm_eq_abs]; dsimp only [DenScaled]; split_ifs
      rw [hNn, show (∫ θ, ‖DiskHardySpace.radialLimit (sharpGHardy p hp1 c γ h.1 h.2) θ +
          star (DiskHardySpace.radialLimit (sharpHHardy p hp1 c γ h.1 h.2) θ)‖ ^ p
          ∂unitCircleMeasure) ^ (1 / p) / ‖extPowHardy p hp1 γ h.1 h.2‖ -
        sharpDenCoeff p c γ =
        ((∫ θ, ‖DiskHardySpace.radialLimit (sharpGHardy p hp1 c γ h.1 h.2) θ +
          star (DiskHardySpace.radialLimit (sharpHHardy p hp1 c γ h.1 h.2) θ)‖ ^ p
          ∂unitCircleMeasure) ^ (1 / p) -
          sharpDenCoeff p c γ * ‖extPowHardy p hp1 γ h.1 h.2‖) /
        ‖extPowHardy p hp1 γ h.1 h.2‖ by field_simp [hpos'.ne'],
        abs_div, abs_of_pos hpos', div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (sharp_den_integral_approx hp1 h.1 h.2)
        (inv_nonneg.mpr hpos'.le)
    simpa using hdiff_zero.add
      (((continuous_sharpDenCoeff p c).tendsto (1 / p)).mono_left nhdsWithin_le_nhds)
  have hdiv := hNum_lim.div hDen_lim (sharpDenCoeff_pos_at_inv hp).ne'
  rw [sharpNumCoeff_div_sharpDenCoeff_eq hp hc] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hγ_mem, hNnorm_pos] with γ h hpos
  dsimp only [NumScaled, DenScaled, Pi.div_apply]; split_ifs
  exact div_div_div_cancel_right₀ hpos.ne' _ _

/-- **Sharpness of Theorem 1.1 (`KVGJ.tex`, Section 2.2)**: for every `p ≥ 2`, `c > 0`, and `ε > 0`,
there exist `g, h` in `MemHarmonicHardySpace p g h` with `(g 0 * h 0).re = 0` (and
`SatisfiesAngleCond p (g 0 * h 0)`) whose boundary `L^p(T)` norm ratio strictly exceeds
`a_const p c - ε`. -/
theorem theorem_kao_sharpness {p c ε : ℝ} (hp : 2 ≤ p) (hc : 0 < c) (hε : 0 < ε) :
    ∃ (g h : ℂ → ℂ) (gH hH : DiskHardySpace p),
      MemHarmonicHardySpace p g h ∧
      (g 0 * h 0).re = 0 ∧
      SatisfiesAngleCond p (g 0 * h 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, gH z = g z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, hH z = h z) ∧
      0 < (∫ θ, ‖DiskHardySpace.radialLimit gH θ +
            star (DiskHardySpace.radialLimit hH θ)‖ ^ p ∂unitCircleMeasure) ^ (1 / p) ∧
      a_const p c - ε <
        (∫ θ, (‖DiskHardySpace.radialLimit gH θ‖ ^ 2 +
            c * ‖DiskHardySpace.radialLimit hH θ‖ ^ 2) ^ (p / 2) ∂unitCircleMeasure) ^ (1 / p) /
        (∫ θ, ‖DiskHardySpace.radialLimit gH θ +
            star (DiskHardySpace.radialLimit hH θ)‖ ^ p ∂unitCircleMeasure) ^ (1 / p) := by
  have hp1 : 1 ≤ p := by linarith
  have hlim := tendsto_sharp_ratio hp hc
  have hev_mem : ∀ᶠ γ in 𝓝[<] (1 / p), 0 < γ ∧ γ < 1 / p :=
    Ioo_mem_nhdsLT (div_pos zero_lt_one (by linarith))
  obtain ⟨γ, ⟨hγ0, hγ1⟩, hrat, hpos⟩ := (hev_mem.and
    ((hlim.eventually (lt_mem_nhds (by linarith : a_const p c - ε < a_const p c))).and
      (hlim.eventually (lt_mem_nhds (a_const_pos hp hc))))).exists
  simp only [hγ0, hγ1, and_self, ↓reduceDIte] at hrat hpos
  have hden_pos : 0 < (∫ θ, ‖DiskHardySpace.radialLimit (sharpGHardy p hp1 c γ hγ0 hγ1) θ +
      star (DiskHardySpace.radialLimit (sharpHHardy p hp1 c γ hγ0 hγ1) θ)‖ ^ p
      ∂unitCircleMeasure) ^ (1 / p) := by
    have hnn : 0 ≤ (∫ θ, ‖DiskHardySpace.radialLimit (sharpGHardy p hp1 c γ hγ0 hγ1) θ +
        star (DiskHardySpace.radialLimit (sharpHHardy p hp1 c γ hγ0 hγ1) θ)‖ ^ p
        ∂unitCircleMeasure) ^ (1 / p) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
    rcases eq_or_lt_of_le hnn with h0 | hlt
    · rw [← h0, div_zero] at hpos; exact absurd hpos (lt_irrefl 0)
    · exact hlt
  refine ⟨sharpG p c γ, sharpH p c γ, sharpGHardy p hp1 c γ hγ0 hγ1,
    sharpHHardy p hp1 c γ hγ0 hγ1, memHarmonicHardySpace_sharp hp1 hγ0 hγ1,
    by simp, satisfiesAngleCond_of_re_eq_zero hp (by simp),
    fun z hz ↦ sharpGHardy_apply_of_mem hp1 c hγ0 hγ1 hz,
    fun z hz ↦ sharpHHardy_apply_of_mem hp1 c hγ0 hγ1 hz, hden_pos, hrat⟩

/-! ### Section 4: Limiting Harmonic Mapping `limitF` and Quasiconformality -/

/-- Pointwise convergence `sharpF p c γ z → limitF p c z` as `γ → (1 / p)⁻` on the unit disk. -/
theorem tendsto_sharpF_limitF {p c : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun γ : ℝ ↦ sharpF p c γ z) (𝓝[<] (1 / p)) (𝓝 (limitF p c z)) := by
  have hcont_e : ContinuousAt (fun γ : ℝ ↦ extPow γ z) (1 / p) := by
    rw [show (fun γ : ℝ ↦ extPow γ z) = fun γ : ℝ ↦ ((1 - z) / (1 + z)) ^ (γ : ℂ) from
      funext fun γ ↦ extPow_def γ z]
    exact continuousAt_const.cpow Complex.continuous_ofReal.continuousAt
      (cayley_mem_slitPlane_of_mem_ball hz)
  have hcont_f : ContinuousAt (fun γ : ℝ ↦ sharpF p c γ z) (1 / p) := by
    rw [show (fun γ : ℝ ↦ sharpF p c γ z) = fun γ : ℝ ↦
        sharpCoeffG p c * (extPow γ z - 1) + star (sharpCoeffH p c * (extPow γ z - 1)) from
      funext fun γ ↦ by rw [sharpF_def, sharpG_def, sharpH_def]]
    exact (continuousAt_const.mul (hcont_e.sub continuousAt_const)).add
      (continuous_star.continuousAt.comp (continuousAt_const.mul (hcont_e.sub continuousAt_const)))
  rw [limitF_def]; exact hcont_f.tendsto.mono_left nhdsWithin_le_nhds

/-- The limiting mapping `limitF p c` is harmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_limitF (p c : ℝ) :
    InnerProductSpace.HarmonicOnNhd (limitF p c) (ball (0 : ℂ) 1) := by
  have hg_an : AnalyticOnNhd ℂ (sharpG p c (1 / p)) (ball (0 : ℂ) 1) := by
    have hd : DifferentiableOn ℂ (sharpG p c (1 / p)) (ball (0 : ℂ) 1) := by
      rw [show sharpG p c (1 / p) = fun z ↦ sharpCoeffG p c * (extPow (1 / p) z - 1) from
        funext (sharpG_def p c (1 / p))]
      exact (differentiableOn_const _).mul
        ((differentiableOn_extPow (1 / p)).sub (differentiableOn_const 1))
    exact fun z hz ↦ hd.analyticAt (isOpen_ball.mem_nhds hz)
  have hh_an : AnalyticOnNhd ℂ (sharpH p c (1 / p)) (ball (0 : ℂ) 1) := by
    have hd : DifferentiableOn ℂ (sharpH p c (1 / p)) (ball (0 : ℂ) 1) := by
      rw [show sharpH p c (1 / p) = fun z ↦ sharpCoeffH p c * (extPow (1 / p) z - 1) from
        funext (sharpH_def p c (1 / p))]
      exact (differentiableOn_const _).mul
        ((differentiableOn_extPow (1 / p)).sub (differentiableOn_const 1))
    exact fun z hz ↦ hd.analyticAt (isOpen_ball.mem_nhds hz)
  rw [show limitF p c = fun z ↦ sharpG p c (1 / p) z + conj (sharpH p c (1 / p) z) from
    funext fun z ↦ by rw [limitF_def, sharpF_def, Complex.star_def]]
  exact Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hg_an hh_an

/-- When `c = 1`, the limiting harmonic mapping `limitF p 1` is real-valued. -/
theorem limitF_real_of_eq_one (p : ℝ) (z : ℂ) :
    (limitF p 1 z).im = 0 := by
  have hEq : sharpCoeffG p 1 = sharpCoeffH p 1 := by
    rw [sharpCoeffG_def, sharpCoeffH_def]
    by_cases hp2 : 2 < p <;> simp [hp2, R_const_one]
  rw [limitF_def, sharpF_def, sharpG_def, sharpH_def, hEq]; simp; ring

private noncomputable def extPowInv (γ : ℝ) (u : ℂ) : ℂ :=
  (1 - u ^ ((γ⁻¹ : ℝ) : ℂ)) / (1 + u ^ ((γ⁻¹ : ℝ) : ℂ))

private lemma abs_arg_lt_pi_div_two_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    |Complex.arg w| < Real.pi / 2 := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  by_contra hge; push Not at hge
  have hcos : Real.cos (Complex.arg w) ≤ 0 := by
    rw [← Real.cos_abs]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hge
      ((Complex.abs_arg_le_pi w).trans (by linarith [Real.pi_pos]))
  have hre : w.re = ‖w‖ * Real.cos (Complex.arg w) := by
    rw [Complex.cos_arg hw_ne, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw_ne)]
  linarith [hre ▸ mul_nonpos_of_nonneg_of_nonpos (norm_nonneg w) hcos]

private lemma extPow_re_pos_and_left_inv {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (extPow γ z).re ∧ extPowInv γ (extPow γ z) = z ∧
      1 + (extPow γ z) ^ ((γ⁻¹ : ℝ) : ℂ) ≠ 0 := by
  set w : ℂ := (1 - z) / (1 + z)
  have hw_re : 0 < w.re := cayley_re_pos_of_mem_ball hz
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
  have harg_w := abs_arg_lt_pi_div_two_of_re_pos hw_re
  set x : ℂ := Complex.log w * (γ : ℂ)
  have hx_abs : |x.im| < Real.pi / 2 := by
    rw [show x.im = Complex.arg w * γ by simp [x, Complex.log_im], abs_mul, abs_of_pos hγ0]
    nlinarith [abs_nonneg (Complex.arg w)]
  have hu_eq : extPow γ z = Complex.exp x := by rw [extPow_def, Complex.cpow_def_of_ne_zero hw_ne]
  have hu_re : 0 < (extPow γ z).re := by
    rw [hu_eq, Complex.exp_re]
    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hx_abs).1], (abs_lt.mp hx_abs).2⟩)
  have hu_ne : extPow γ z ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hu_re; exact lt_irrefl 0 hu_re
  have hpow_back : (extPow γ z) ^ ((γ⁻¹ : ℝ) : ℂ) = w := by
    rw [Complex.cpow_def_of_ne_zero hu_ne, hu_eq,
      Complex.log_exp (by linarith [(abs_lt.mp hx_abs).1, Real.pi_pos])
        (by linarith [(abs_lt.mp hx_abs).2, Real.pi_pos]),
      show x * ((γ⁻¹ : ℝ) : ℂ) = Complex.log w by
        dsimp [x]
        rw [mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hγ0.ne', Complex.ofReal_one, mul_one],
      Complex.exp_log hw_ne]
  have h1z := one_add_ne_zero_of_mem_ball hz
  have h1w_ne : (1 : ℂ) + w ≠ 0 := by
    rw [show (1 : ℂ) + w = 2 / (1 + z) by dsimp [w]; field_simp [h1z]; ring]
    exact div_ne_zero two_ne_zero h1z
  exact ⟨hu_re, by rw [extPowInv, hpow_back]; dsimp [w]; field_simp [h1z]; ring,
    hpow_back.symm ▸ h1w_ne⟩

private lemma isQuasiconformalHarmonicOn_linear_extPow {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {a b : ℂ} (hab : ‖b‖ < ‖a‖) :
    IsQuasiconformalHarmonicOn ((‖a‖ + ‖b‖) / (‖a‖ - ‖b‖))
      (fun z ↦ a * (extPow γ z - 1) + star (b * (extPow γ z - 1))) (ball (0 : ℂ) 1)
      ((fun z ↦ a * (extPow γ z - 1) + star (b * (extPow γ z - 1))) '' ball (0 : ℂ) 1) := by
  set f : ℂ → ℂ := fun z ↦ a * (extPow γ z - 1) + star (b * (extPow γ z - 1))
  set gH : ℂ → ℂ := fun z ↦ a * (extPow γ z - 1)
  set hH : ℂ → ℂ := fun z ↦ b * (extPow γ z - 1)
  have hsub_pos : 0 < ‖a‖ - ‖b‖ := sub_pos.mpr hab
  have hg_diff : DifferentiableOn ℂ gH (ball (0 : ℂ) 1) :=
    (differentiableOn_const a).mul ((differentiableOn_extPow γ).sub (differentiableOn_const 1))
  have hh_diff : DifferentiableOn ℂ hH (ball (0 : ℂ) 1) :=
    (differentiableOn_const b).mul ((differentiableOn_extPow γ).sub (differentiableOn_const 1))
  have hf_eq : f = fun z ↦ gH z + conj (hH z) := funext fun z ↦ by simp [f, gH, hH]
  have hharm : InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1) := by
    rw [hf_eq]
    exact harmonicOnNhd_add_conj_of_analyticOnNhd
      (fun z hz ↦ hg_diff.analyticAt (isOpen_ball.mem_nhds hz))
      (fun z hz ↦ hh_diff.analyticAt (isOpen_ball.mem_nhds hz))
  have hdg : ∀ z ∈ ball (0 : ℂ) 1, deriv gH z = a * deriv (extPow γ) z := fun z hz ↦ by
    rw [(((hasDerivAt_extPow γ hz).sub_const (1 : ℂ)).const_mul a).deriv,
      (hasDerivAt_extPow γ hz).deriv]
  have hdh : ∀ z ∈ ball (0 : ℂ) 1, deriv hH z = b * deriv (extPow γ) z := fun z hz ↦ by
    rw [(((hasDerivAt_extPow γ hz).sub_const (1 : ℂ)).const_mul b).deriv,
      (hasDerivAt_extPow γ hz).deriv]
  have hsense : IsSensePreservingOn f (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hgd := hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hhd := hh_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    rw [hf_eq, planarWirtingerDeriv_add_conj hgd hhd, planarWirtingerDerivBar_add_conj hgd hhd,
      norm_conj, hdg z hz, hdh z hz, norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_right hab (norm_pos_iff.mpr (deriv_extPow_ne_zero hγ0.ne' hz))
  have hqr : IsQuasiregularHarmonicOn ((‖a‖ + ‖b‖) / (‖a‖ - ‖b‖)) f (ball (0 : ℂ) 1) := by
    refine ⟨by rw [le_div_iff₀ hsub_pos]; linarith [norm_nonneg b], hsense, hharm, fun z hz ↦ ?_⟩
    have hgd := hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hhd := hh_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    rw [hf_eq, maxDirectionalStretch_add_conj hgd hhd, minDirectionalStretch_add_conj hgd hhd,
      hdg z hz, hdh z hz, norm_mul, norm_mul, ← add_mul, ← sub_mul,
      abs_of_pos (mul_pos hsub_pos (norm_pos_iff.mpr (deriv_extPow_ne_zero hγ0.ne' hz)))]
    field_simp [hsub_pos.ne']; exact le_rfl
  refine ⟨hqr, ?_⟩
  set Δ : ℝ := ‖a‖ ^ 2 - ‖b‖ ^ 2
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; nlinarith [norm_nonneg b]
  set Linv : ℂ → ℂ := fun v ↦ ((Δ : ℝ) : ℂ)⁻¹ * (star a * v - star b * star v) + 1
  have hLinv_cont : Continuous Linv :=
    (continuous_const.mul ((continuous_const.mul continuous_id).sub
      (continuous_const.mul continuous_star))).add continuous_const
  have hLinv_eq : ∀ z : ℂ, Linv (f z) = extPow γ z := fun z ↦ by
    set u : ℂ := extPow γ z - 1
    have hnum : star a * f z - star b * star (f z) = ((Δ : ℝ) : ℂ) * u := by
      change star a * (a * u + star (b * u)) - star b * star (a * u + star (b * u)) =
        ((Δ : ℝ) : ℂ) * u
      rw [star_add, star_star, star_mul, star_mul]
      calc star a * (a * u + star u * star b) - star b * (star u * star a + b * u)
          = (star a * a - star b * b) * u := by ring
        _ = ((Δ : ℝ) : ℂ) * u := by
            rw [Complex.star_def, mul_comm (conj a) a, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              mul_comm (conj b) b, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            dsimp [Δ]; push_cast; ring
    change ((Δ : ℝ) : ℂ)⁻¹ * (star a * f z - star b * star (f z)) + 1 = extPow γ z
    rw [hnum, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hΔ_pos.ne')]; dsimp [u]; ring
  set finv : ℂ → ℂ := fun v ↦ extPowInv γ (Linv v)
  have hfinv_left : ∀ z ∈ ball (0 : ℂ) 1, finv (f z) = z := fun z hz ↦ by
    dsimp only [finv]; rw [hLinv_eq z]; exact (extPow_re_pos_and_left_inv hγ0 hγ1 hz).2.1
  have hf_cont : ContinuousOn f (ball (0 : ℂ) 1) :=
    hg_diff.continuousOn.add (continuous_star.comp_continuousOn hh_diff.continuousOn)
  have hfinv_cont : ContinuousOn finv (f '' ball (0 : ℂ) 1) := by
    rintro v ⟨z, hz, rfl⟩
    have hprops := extPow_re_pos_and_left_inv hγ0 hγ1 hz
    have hcpow := continuousAt_id.cpow (f := id) (g := fun _ ↦ ((γ⁻¹ : ℝ) : ℂ))
      continuousAt_const (Or.inl hprops.1)
    have hinv_at : ContinuousAt (extPowInv γ) (Linv (f z)) := by
      rw [hLinv_eq z]
      exact (continuousAt_const.sub hcpow).div (continuousAt_const.add hcpow) hprops.2.2
    exact (hinv_at.comp hLinv_cont.continuousAt).continuousWithinAt
  have hfinv_maps : ∀ w : f '' ball (0 : ℂ) 1, finv w.1 ∈ ball (0 : ℂ) 1 := by
    rintro ⟨v, z, hz, rfl⟩; rw [hfinv_left z hz]; exact hz
  exact ⟨{
    toFun := fun z ↦ ⟨f z.1, mem_image_of_mem f z.2⟩
    invFun := fun w ↦ ⟨finv w.1, hfinv_maps w⟩
    left_inv := fun z ↦ Subtype.ext (hfinv_left z.1 z.2)
    right_inv := fun w ↦ Subtype.ext (by
      rcases w.2 with ⟨z, hz, hfz⟩; change f (finv w.1) = w.1; rw [← hfz, hfinv_left z hz])
    continuous_toFun := (hf_cont.comp_continuous continuous_subtype_val fun z ↦ z.2).subtype_mk _
    continuous_invFun :=
      (hfinv_cont.comp_continuous continuous_subtype_val fun w ↦ w.2).subtype_mk _
  }, fun _ ↦ rfl⟩

/-- When `0 < c < 1`, `limitF p c` is a `K`-quasiconformal harmonic mapping on `ball (0 : ℂ) 1`. -/
theorem limitF_quasiconformal_of_lt_one {p c : ℝ} (hp : 2 ≤ p) (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ IsQuasiconformalHarmonicOn K (limitF p c)
      (ball (0 : ℂ) 1) (limitF p c '' ball (0 : ℂ) 1) := by
  have hab : ‖sharpCoeffH p c‖ < ‖sharpCoeffG p c‖ := by
    rw [sharpCoeffG_def, sharpCoeffH_def]
    by_cases hp2 : 2 < p
    · have hR := R_const_gt_one_of_lt_one hp2 hc0 hc1
      simp only [hp2, ↓reduceIte, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      rwa [Real.norm_of_nonneg (by linarith : 0 ≤ R_const p c)]
    · simp only [hp2, ↓reduceIte, hc1, norm_one, norm_zero, zero_lt_one]
  refine ⟨(‖sharpCoeffG p c‖ + ‖sharpCoeffH p c‖) / (‖sharpCoeffG p c‖ - ‖sharpCoeffH p c‖),
    by rw [le_div_iff₀ (sub_pos.mpr hab)]; linarith [norm_nonneg (sharpCoeffH p c)], ?_⟩
  rw [show limitF p c = fun z ↦ sharpCoeffG p c * (extPow (1 / p) z - 1) +
      star (sharpCoeffH p c * (extPow (1 / p) z - 1)) from
    funext fun z ↦ by rw [limitF_def, sharpF_def, sharpG_def, sharpH_def]]
  exact isQuasiconformalHarmonicOn_linear_extPow (div_pos zero_lt_one (by linarith))
    (by rw [div_le_one (by linarith)]; linarith) hab

/-- When `1 < c`, `z ↦ star (limitF p c z)` is a `K`-quasiconformal harmonic mapping on
`ball (0 : ℂ) 1`. -/
theorem limitF_conj_quasiconformal_of_gt_one {p c : ℝ} (hp : 2 ≤ p) (hc1 : 1 < c) :
    ∃ K : ℝ, 1 ≤ K ∧ IsQuasiconformalHarmonicOn K (fun z ↦ star (limitF p c z))
      (ball (0 : ℂ) 1) ((fun z ↦ star (limitF p c z)) '' ball (0 : ℂ) 1) := by
  have hab : ‖sharpCoeffG p c‖ < ‖sharpCoeffH p c‖ := by
    rw [sharpCoeffG_def, sharpCoeffH_def]
    by_cases hp2 : 2 < p
    · have hR0 := R_const_pos hp2 (by linarith : 0 < c)
      have hR1 := R_const_lt_one_of_gt_one hp2 hc1
      simp only [hp2, ↓reduceIte, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      rwa [Real.norm_of_nonneg hR0.le]
    · simp only [hp2, ↓reduceIte, not_lt.mpr hc1.le, hc1, norm_zero, norm_one, zero_lt_one]
  refine ⟨(‖sharpCoeffH p c‖ + ‖sharpCoeffG p c‖) / (‖sharpCoeffH p c‖ - ‖sharpCoeffG p c‖),
    by rw [le_div_iff₀ (sub_pos.mpr hab)]; linarith [norm_nonneg (sharpCoeffG p c)], ?_⟩
  rw [show (fun z ↦ star (limitF p c z)) = fun z ↦ sharpCoeffH p c * (extPow (1 / p) z - 1) +
      star (sharpCoeffG p c * (extPow (1 / p) z - 1)) from
    funext fun z ↦ by
      rw [limitF_def, sharpF_def, sharpG_def, sharpH_def, star_add, star_star, add_comm]]
  exact isQuasiconformalHarmonicOn_linear_extPow (div_pos zero_lt_one (by linarith))
    (by rw [div_le_one (by linarith)]; linarith) hab

/-! ### Section 5: Non-Membership of `limitF p c` in the Harmonic Hardy Space `h^p` -/

private lemma continuousOn_limitF_polar_rpow {p c ε0 δ : ℝ} (hp : 2 ≤ p) (hδ : 0 < δ)
    (hε0 : ε0 ≤ 1 / 2) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ ‖limitF p c ((q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ)))‖ ^ p)
      (Icc 0 1 ×ˢ Icc (Real.pi - ε0) (Real.pi - δ)) := by
  have hp0 : 0 < p := by linarith
  have h_ext : ContinuousOn
      (fun q : ℝ × ℝ ↦ extPow (1 / p) ((q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ))))
      (Icc 0 1 ×ˢ Icc (Real.pi - ε0) (Real.pi - δ)) := by
    intro ⟨r, t⟩ ⟨⟨hr0, hr1⟩, ⟨ht0, ht1⟩⟩
    have ht_lo : 0 < t := by linarith [Real.two_le_pi]
    have ht_hi : t < Real.pi := by linarith
    have harg : ContinuousAt
        (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ))) (r, t) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousAt.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousAt
    have he : ContinuousAt (extPow (1 / p)) ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
      rcases eq_or_lt_of_le hr1 with rfl | hr_lt
      · simpa using continuousAt_extPow_exp_I (1 / p) (by linarith [Real.pi_pos]) ht_hi ht_lo.ne'
      · exact (differentiableOn_extPow (1 / p)).continuousOn.continuousAt
          (isOpen_ball.mem_nhds (mul_exp_I_mem_ball hr0 hr_lt t))
    exact (ContinuousAt.comp (g := extPow (1 / p))
      (f := fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ)))
      he harg).continuousWithinAt
  have hf : ContinuousOn
      (fun q : ℝ × ℝ ↦ limitF p c ((q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ))))
      (Icc 0 1 ×ˢ Icc (Real.pi - ε0) (Real.pi - δ)) := by
    rw [show (fun q : ℝ × ℝ ↦ limitF p c ((q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ)))) =
        fun q : ℝ × ℝ ↦ sharpCoeffG p c * (extPow (1 / p) ((q.1 : ℂ) *
          Complex.exp (Complex.I * (q.2 : ℂ))) - 1) + star (sharpCoeffH p c * (extPow (1 / p)
          ((q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ))) - 1)) from
      funext fun q ↦ by rw [limitF_def, sharpF_def, sharpG_def, sharpH_def]]
    exact (continuousOn_const.mul (h_ext.sub continuousOn_const)).add
      (continuous_star.comp_continuousOn (continuousOn_const.mul (h_ext.sub continuousOn_const)))
  exact (continuous_norm.comp_continuousOn hf).rpow_const fun _ _ ↦ Or.inr hp0.le

private lemma bdy_integral_limitF_le {p c M ε0 δ : ℝ} (hp : 2 ≤ p) (hδ : 0 < δ) (hδε : δ < ε0)
    (hε0 : ε0 ≤ 1 / 2)
    (hM : ∀ r : ℝ, r ∈ Ico (0 : ℝ) 1 → DiskHardySpace.radialMean p (limitF p c) r ≤ M) :
    ∫ t in (Real.pi - ε0)..(Real.pi - δ),
      ‖limitF p c (Complex.exp (Complex.I * (t : ℂ)))‖ ^ p ≤ 2 * Real.pi * M := by
  have hp0 : 0 < p := by linarith
  have hsub_le : Real.pi - ε0 ≤ Real.pi - δ := by linarith
  have hcont := continuousOn_limitF_polar_rpow (c := c) hp hδ hε0
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  have hlim : Tendsto (fun r : ℝ ↦ ∫ t in (Real.pi - ε0)..(Real.pi - δ),
        ‖limitF p c ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ p) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ t in (Real.pi - ε0)..(Real.pi - δ),
        ‖limitF p c (Complex.exp (Complex.I * (t : ℂ)))‖ ^ p)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ B) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      exact (hcont.comp (continuousOn_const.prodMk continuousOn_id) (by
        rw [uIoc_of_le hsub_le]; exact fun t ht ↦ ⟨⟨hr.1, hr.2.le⟩, ⟨ht.1.le, ht.2⟩⟩))
        |>.aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le hsub_le] at ht; exact hB (r, t) ⟨⟨hr.1, hr.2.le⟩, ⟨ht.1.le, ht.2⟩⟩
    · refine Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le hsub_le] at ht
      have ht_pos : 0 < t := by linarith [ht.1, Real.two_le_pi]
      have hlim_e := tendsto_extPow_radial (1 / p) (by linarith [Real.pi_pos])
        (by linarith [ht.2]) ht_pos.ne'
      have hlim_f : Tendsto (fun r : ℝ ↦ limitF p c ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
          (𝓝[<] (1 : ℝ)) (𝓝 (limitF p c (Complex.exp (Complex.I * (t : ℂ))))) := by
        simp_rw [limitF_def, sharpF_def, sharpG_def, sharpH_def]
        exact ((hlim_e.sub tendsto_const_nhds).const_mul _).add
          ((continuous_star.tendsto _).comp ((hlim_e.sub tendsto_const_nhds).const_mul _))
      exact ((Real.continuous_rpow_const hp0.le).tendsto _).comp hlim_f.norm
  refine le_of_tendsto hlim ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  have hMr' : ∫ t in (0 : ℝ)..(2 * Real.pi),
      ‖limitF p c ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ p ≤ 2 * Real.pi * M := by
    have hMr := hM r hr; rw [DiskHardySpace.radialMean_eq_intervalIntegral] at hMr
    have hmul := mul_le_mul_of_nonneg_left hMr Real.two_pi_pos.le
    rwa [mul_inv_cancel_left₀ Real.two_pi_pos.ne'] at hmul
  set gr : ℝ → ℝ := fun t ↦ ‖limitF p c ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ p
  have hcont_all : Continuous gr := by
    have hf_cont : ContinuousOn (limitF p c) (ball (0 : ℂ) 1) :=
      fun z hz ↦ ((harmonicOnNhd_limitF p c z hz).1.continuousAt).continuousWithinAt
    exact ((hf_cont.comp_continuous (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))) (mul_exp_I_mem_ball hr.1 hr.2)).norm)
      |>.rpow_const fun _ ↦ Or.inr hp0.le
  have h1 : ∫ t in (0 : ℝ)..(Real.pi - δ), gr t ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), gr t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_all.intervalIntegrable (0 : ℝ) (Real.pi - δ))
      (hcont_all.intervalIntegrable (Real.pi - δ) (2 * Real.pi))]
    linarith [intervalIntegral.integral_nonneg (f := gr) (a := Real.pi - δ) (b := 2 * Real.pi)
      (μ := volume) (by linarith [Real.pi_pos]) (fun t _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  have h2 : ∫ t in (Real.pi - ε0)..(Real.pi - δ), gr t ≤ ∫ t in (0 : ℝ)..(Real.pi - δ), gr t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_all.intervalIntegrable (0 : ℝ) (Real.pi - ε0))
      (hcont_all.intervalIntegrable (Real.pi - ε0) (Real.pi - δ))]
    linarith [intervalIntegral.integral_nonneg (f := gr) (a := (0 : ℝ)) (b := Real.pi - ε0)
      (μ := volume) (by linarith [Real.two_le_pi]) (fun t _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  exact (h2.trans h1).trans hMr'

/-- For every `p ≥ 2` and `c : ℝ`, the limiting extremal mapping `limitF p c` does not lie in
the harmonic Hardy space `h^p` (`¬ SatisfiesHardyBound p (limitF p c)`). -/
theorem not_satisfiesHardyBound_limitF {p : ℝ} (hp : 2 ≤ p) (c : ℝ) :
    ¬ DiskHardySpace.SatisfiesHardyBound p (limitF p c) := by
  have hp0 : 0 < p := by linarith
  rintro ⟨M, hM⟩
  set C : ℝ := sharpDenCoeff p c (1 / p)
  have hC_pos : 0 < C := sharpDenCoeff_pos_at_inv hp
  set D : ℝ := ‖sharpCoeffG p c + star (sharpCoeffH p c)‖
  set ε0 : ℝ := min (1 / 2) ((C / (2 * (D + 1))) ^ p)
  have hε0_pos : 0 < ε0 :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hC_pos (by positivity)) p)
  have hε0_half : ε0 ≤ 1 / 2 := min_le_left _ _
  set K0 : ℝ := 2 * Real.pi * max M 0 / (C / 2) ^ p + 1
  set δ : ℝ := ε0 * Real.exp (-K0)
  have hK0_pos : 0 < K0 := by
    have : 0 ≤ 2 * Real.pi * max M 0 / (C / 2) ^ p :=
      div_nonneg (mul_nonneg Real.two_pi_pos.le (le_max_right M 0)) (by positivity)
    linarith
  have hδ_pos : 0 < δ := mul_pos hε0_pos (Real.exp_pos _)
  have hδ_lt_ε0 : δ < ε0 := by
    have hexp : Real.exp (-K0) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    nlinarith
  have hsub_le : Real.pi - ε0 ≤ Real.pi - δ := by linarith
  have hle_bdy := bdy_integral_limitF_le hp hδ_pos hδ_lt_ε0 hε0_half hM
  have hlow_pt : ∀ t ∈ Icc (Real.pi - ε0) (Real.pi - δ),
      (C / 2) ^ p * (Real.pi - t)⁻¹ ≤
        ‖limitF p c (Complex.exp (Complex.I * (t : ℂ)))‖ ^ p := fun t ht ↦ by
    have ht_lo : Real.pi / 2 ≤ t := by linarith [ht.1, Real.two_le_pi]
    have ht_hi : t < Real.pi := by linarith [ht.2]
    have ht_pos : 0 < t := by linarith [Real.pi_pos]
    have htan_ge := inv_pi_sub_le_tan_half ht_lo ht_hi
    have htan_pos : 0 < Real.tan (t / 2) := lt_of_lt_of_le (inv_pos.mpr (by linarith)) htan_ge
    have hrev : C * Real.tan (t / 2) ^ (1 / p) - D ≤
        ‖limitF p c (Complex.exp (Complex.I * (t : ℂ)))‖ := by
      have hlead : ‖sharpCoeffG p c * extPow (1 / p) (Complex.exp (Complex.I * (t : ℂ))) +
          star (sharpCoeffH p c * extPow (1 / p) (Complex.exp (Complex.I * (t : ℂ))))‖ =
          C * Real.tan (t / 2) ^ (1 / p) := by
        rw [norm_sharpLead_exp_I p c (1 / p) (by linarith [Real.pi_pos]) ht_hi ht_pos.ne',
          norm_extPow_exp_I (1 / p) (by linarith [Real.pi_pos]) ht_hi ht_pos.ne',
          abs_of_pos htan_pos]
      rw [show limitF p c (Complex.exp (Complex.I * (t : ℂ))) =
          (sharpCoeffG p c * extPow (1 / p) (Complex.exp (Complex.I * (t : ℂ))) +
            star (sharpCoeffH p c * extPow (1 / p) (Complex.exp (Complex.I * (t : ℂ))))) -
          (sharpCoeffG p c + star (sharpCoeffH p c)) by
        rw [limitF_def, sharpF_def, sharpG_def, sharpH_def, mul_sub, mul_one, mul_sub, mul_one,
          star_sub]; ring, ← hlead]
      exact norm_sub_norm_le _ _
    have hsmall : (Real.pi - t) ^ (1 / p) ≤ C / (2 * (D + 1)) := by
      calc (Real.pi - t) ^ (1 / p)
          ≤ ε0 ^ (1 / p) := Real.rpow_le_rpow (by linarith) (by linarith [ht.1]) (by positivity)
        _ ≤ ((C / (2 * (D + 1))) ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow hε0_pos.le (min_le_right _ _) (by positivity)
        _ = C / (2 * (D + 1)) := by
            rw [← Real.rpow_mul (div_nonneg hC_pos.le (by positivity)),
              mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hbig : 2 * (D + 1) / C ≤ (Real.pi - t)⁻¹ ^ (1 / p) := by
      rw [Real.inv_rpow (by linarith),
        le_inv_comm₀ (div_pos (by positivity) hC_pos) (Real.rpow_pos_of_pos (by linarith) _),
        inv_div]
      exact hsmall
    have hCD : D ≤ (C / 2) * (Real.pi - t)⁻¹ ^ (1 / p) := by
      have hmul := mul_le_mul_of_nonneg_left hbig (by positivity : (0 : ℝ) ≤ C / 2)
      have hlhs : C / 2 * (2 * (D + 1) / C) = D + 1 := by field_simp [hC_pos.ne']
      linarith
    have hC_ge : C * (Real.pi - t)⁻¹ ^ (1 / p) ≤ C * Real.tan (t / 2) ^ (1 / p) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (inv_nonneg.mpr (by linarith)) htan_ge (by positivity)) hC_pos.le
    have hlb : (C / 2) * (Real.pi - t)⁻¹ ^ (1 / p) ≤
        ‖limitF p c (Complex.exp (Complex.I * (t : ℂ)))‖ := by linarith
    calc (C / 2) ^ p * (Real.pi - t)⁻¹
        = ((C / 2) * (Real.pi - t)⁻¹ ^ (1 / p)) ^ p := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (inv_nonneg.mpr (by linarith)) _),
            ← Real.rpow_mul (inv_nonneg.mpr (by linarith)), one_div_mul_cancel hp0.ne',
            Real.rpow_one]
      _ ≤ ‖limitF p c (Complex.exp (Complex.I * (t : ℂ)))‖ ^ p :=
          Real.rpow_le_rpow (by positivity) hlb hp0.le
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (C / 2) ^ p * (Real.pi - t)⁻¹)
      (uIcc (Real.pi - ε0) (Real.pi - δ)) := by
    rw [uIcc_of_le hsub_le]
    exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ by
      change Real.pi - t ≠ 0; linarith [ht.2])
  have hcont_bdy : ContinuousOn
      (fun t : ℝ ↦ ‖limitF p c (Complex.exp (Complex.I * (t : ℂ)))‖ ^ p)
      (uIcc (Real.pi - ε0) (Real.pi - δ)) := by
    rw [uIcc_of_le hsub_le]
    exact ((continuousOn_limitF_polar_rpow (c := c) hp hδ_pos hε0_half).comp
      (continuousOn_const (c := (1 : ℝ)).prodMk continuousOn_id)
      (fun t ht ↦ ⟨⟨zero_le_one, le_rfl⟩, ht⟩)).congr fun t _ ↦ by simp
  have hmono_log := intervalIntegral.integral_mono_on (μ := volume) hsub_le
    hcont_inv.intervalIntegrable hcont_bdy.intervalIntegrable hlow_pt
  have hlog_eval : ∫ t in (Real.pi - ε0)..(Real.pi - δ), (C / 2) ^ p * (Real.pi - t)⁻¹ =
      (C / 2) ^ p * K0 := by
    rw [intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_sub_left (f := fun s : ℝ ↦ s⁻¹)
      (a := Real.pi - ε0) (b := Real.pi - δ) Real.pi
    rw [show Real.pi - (Real.pi - δ) = δ by ring,
      show Real.pi - (Real.pi - ε0) = ε0 by ring] at hcomp
    rw [hcomp, integral_inv_of_pos hδ_pos hε0_pos,
      show ε0 / δ = Real.exp K0 by
        dsimp [δ]; rw [Real.exp_neg]; field_simp [hε0_pos.ne'],
      Real.log_exp]
  have hcomb : (C / 2) ^ p * K0 ≤ 2 * Real.pi * M := hlog_eval ▸ hmono_log.trans hle_bdy
  have hK0_expand : (C / 2) ^ p * K0 = 2 * Real.pi * max M 0 + (C / 2) ^ p := by
    dsimp [K0]; field_simp [(Real.rpow_pos_of_pos (by positivity) p).ne']
  have hC2_pos : 0 < (C / 2) ^ p := Real.rpow_pos_of_pos (by positivity) p
  have hM_le : 2 * Real.pi * M ≤ 2 * Real.pi * max M 0 :=
    mul_le_mul_of_nonneg_left (le_max_left M 0) Real.two_pi_pos.le
  linarith

end

end Papers.arxiv_2511_01084
