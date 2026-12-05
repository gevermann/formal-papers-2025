/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thanh Tung, Le Xuan Truong, Tan Duc
   Do, Nguyen Ngoc Trong, "Blow-up and blow-up-time estimates for a singular pseudo-parabolic
   equation with a space-time variable exponent", arXiv:2506.04498 (v3),
   https://arxiv.org/abs/2506.04498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04498.LocalWellPosedness
public import Papers.arxiv_2506_04498.UpperBounds
public import Papers.arxiv_2506_04498.LowerBounds

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Singular Pseudo-Parabolic Equation: Intended-Domain Non-Vacuity Witnesses

Formal verification under standard Lean axioms of joint non-vacuity for the standing hypotheses,
energy regimes, finite-time blow-up maximal weak solutions, and upper/lower blow-up-time
estimates (Proposition 2.3 and Theorems 1.3--1.5 of `arXiv:2506.04498v3`,
`manuscript_v1.3.tex`) on the concrete 3-dimensional bounded open
domain $\Omega = B(0, 1) \subset \mathbb{R}^3$ with space-time variable exponent
$p(x, t) = \frac{5}{2} + \frac{1}{4}\frac{\|x\|^2}{1 + \|x\|^2} + \frac{1}{4}\frac{t}{1 + t}$
and time-dependent coefficient $k_c(t) = c(2 - (1 + t)^{-1})$.

## Main declarations

- `Papers.arxiv_2506_04498.unitBall3`
- `Papers.arxiv_2506_04498.unitBall3_nonempty`
- `Papers.arxiv_2506_04498.unitBall3_isBounded`
- `Papers.arxiv_2506_04498.witnessExponent`
- `Papers.arxiv_2506_04498.witnessCoeff`
- `Papers.arxiv_2506_04498.witnessCoeff_scaled`
- `Papers.arxiv_2506_04498.isAdmissibleExponent_witnessExponent`
- `Papers.arxiv_2506_04498.isAdmissibleCoeff_witnessCoeff_scaled`
- `Papers.arxiv_2506_04498.isAdmissibleCoeff_witnessCoeff`
- `Papers.arxiv_2506_04498.joint_intended_domain_nonvacuous`
- `Papers.arxiv_2506_04498.blowup_lower_bound_witness_pos`
-/

public section

noncomputable section

namespace Papers.arxiv_2506_04498

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Concrete 3D domain, admissible exponent, and admissible coefficient witnesses -/

/-- The open unit ball $B(0, 1) \subset \mathbb{R}^3$, a genuine bounded open domain in
dimension $n = 3$. -/
@[expose] def unitBall3 : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩

/-- Nonemptiness of `unitBall3`. -/
lemma unitBall3_nonempty : (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))).Nonempty :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

/-- Boundedness of `unitBall3`. -/
lemma unitBall3_isBounded : Bornology.IsBounded (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))) :=
  Metric.isBounded_ball

/-- Space-time variable exponent
$p(x, t) = \frac{5}{2} + \frac{1}{4}\frac{\|x\|^2}{1 + \|x\|^2} + \frac{1}{4}\frac{t}{1 + t}$
taking values in $[5/2, 3]$ with $\partial_t p(x, t) = \frac{1}{4(1 + t)^2} > 0$. -/
@[expose] def witnessExponent (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  5 / 2 + (1 / 4) * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)) + (1 / 4) * (t / (1 + t))

/-- Time-dependent source coefficient $k(t) = 2 - \frac{1}{1 + t}$ on $[0, \infty)$. -/
@[expose] def witnessCoeff (t : ℝ) : ℝ :=
  2 - 1 / (1 + t)

/-- Scaled time-dependent source coefficient $k_c(t) = c\left(2 - \frac{1}{1 + t}\right)$
with $c > 0$ and $\lim_{t\to\infty} k_c(t) = 2c$. -/
@[expose] def witnessCoeff_scaled (c : ℝ) (t : ℝ) : ℝ :=
  c * witnessCoeff t

private lemma hasDerivAt_div_one_add {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ ↦ s / (1 + s)) (1 / (1 + t) ^ 2) t := by
  have ht_den : 1 + t ≠ 0 := by linarith
  have h1 := (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) ht_den
  refine h1.congr_deriv ?_
  dsimp only [id_eq]
  field_simp
  ring

/-- Verification that `witnessExponent` satisfies all conditions of `IsAdmissibleExponent` on
`unitBall3` with $p^- = 5/2$ and $p^+ = 3 < 2^* = 6$. -/
theorem isAdmissibleExponent_witnessExponent :
    IsAdmissibleExponent unitBall3 witnessExponent (5 / 2) 3 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sobolevStar_def]; norm_num
  · intro x _ t ht
    have hx_nn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hx_den : 0 < 1 + ‖x‖ ^ 2 := by linarith
    have ht_den : 0 < 1 + t := by linarith
    have hx_frac : 0 ≤ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ∧ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤ 1 :=
      ⟨div_nonneg hx_nn hx_den.le, (div_le_one hx_den).mpr (by linarith)⟩
    have ht_frac : 0 ≤ t / (1 + t) ∧ t / (1 + t) ≤ 1 :=
      ⟨div_nonneg ht ht_den.le, (div_le_one ht_den).mpr (by linarith)⟩
    dsimp [witnessExponent]
    constructor <;> linarith
  · intro t _
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ witnessExponent x t := by
      unfold witnessExponent
      refine (continuous_const.add (continuous_const.mul
        ((continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 2))
          fun x ↦ by
            dsimp only [Pi.add_apply, Pi.pow_apply]
            have : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
            linarith))).add continuous_const
    exact hcont.measurable
  · unfold witnessExponent
    refine ((continuousOn_const.add (continuousOn_const.mul
      (((continuous_norm.comp continuous_fst).pow 2).continuousOn.div
        (continuousOn_const.add ((continuous_norm.comp continuous_fst).pow 2).continuousOn)
        fun z _ ↦ by
          dsimp only [Pi.add_apply, Pi.pow_apply, Function.comp_apply]
          have : 0 ≤ ‖z.1‖ ^ 2 := sq_nonneg _
          linarith))).add
      (continuousOn_const.mul
        (continuous_snd.continuousOn.div (continuousOn_const.add continuous_snd.continuousOn)
          fun z hz ↦ by have : 0 ≤ z.2 := hz.2; linarith)))
  · intro x _ t ht
    unfold witnessExponent
    have hc : HasDerivAt (fun _ : ℝ ↦ 5 / 2 + (1 / 4) * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))) 0 t :=
      hasDerivAt_const t _
    exact (hc.add ((hasDerivAt_div_one_add ht).const_mul (1 / 4))).differentiableAt
  · have h_deriv_eq : ∀ z ∈ (closure (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ Ici (0 : ℝ)),
        deriv (witnessExponent z.1) z.2 = (1 / 4) * (1 / (1 + z.2) ^ 2) := by
      intro z hz
      have hc : HasDerivAt (fun _ : ℝ ↦ 5 / 2 + (1 / 4) * (‖z.1‖ ^ 2 / (1 + ‖z.1‖ ^ 2))) 0 z.2 :=
        hasDerivAt_const z.2 _
      have hd := hc.add ((hasDerivAt_div_one_add hz.2).const_mul (1 / 4))
      have hfun : ((fun _ : ℝ ↦ 5 / 2 + (1 / 4) * (‖z.1‖ ^ 2 / (1 + ‖z.1‖ ^ 2))) +
          fun s : ℝ ↦ (1 / 4) * (s / (1 + s))) = witnessExponent z.1 := by
        ext s; rfl
      rw [hfun] at hd
      simpa using hd.deriv
    refine ContinuousOn.congr ?_ h_deriv_eq
    refine continuousOn_const.mul (continuousOn_const.div
      ((continuousOn_const.add continuous_snd.continuousOn).pow 2) fun z hz ↦ ?_)
    have : 0 ≤ z.2 := hz.2
    positivity
  · intro x _ t ht
    have hc : HasDerivAt (fun _ : ℝ ↦ 5 / 2 + (1 / 4) * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))) 0 t :=
      hasDerivAt_const t _
    have hd := hc.add ((hasDerivAt_div_one_add ht).const_mul (1 / 4))
    have hfun : ((fun _ : ℝ ↦ 5 / 2 + (1 / 4) * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))) +
        fun s : ℝ ↦ (1 / 4) * (s / (1 + s))) = witnessExponent x := by
      ext s; rfl
    rw [hfun] at hd
    rw [hd.deriv]
    positivity

/-- Verification that `witnessCoeff_scaled c` satisfies `IsAdmissibleCoeff _ (2 * c)` for any
$c > 0$. -/
theorem isAdmissibleCoeff_witnessCoeff_scaled {c : ℝ} (hc : 0 < c) :
    IsAdmissibleCoeff (witnessCoeff_scaled c) (2 * c) := by
  have hd_fun : ∀ t ≥ 0, HasDerivAt (witnessCoeff_scaled c) (c / (1 + t) ^ 2) t := by
    intro t ht
    have hden : 1 + t ≠ 0 := by linarith
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-((1 + t) ^ 2)⁻¹) t := by
      have h0 := ((hasDerivAt_id t).const_add 1).inv hden
      exact h0.congr_deriv (by dsimp only [id_eq]; ring)
    have hsub_d : HasDerivAt (fun s : ℝ ↦ 2 - 1 / (1 + s)) (0 - -((1 + t) ^ 2)⁻¹) t := by
      have h0 := (hasDerivAt_const t (2 : ℝ)).sub h1
      convert h0 using 1
      ext s
      simp [one_div]
    have hmul_d : HasDerivAt (witnessCoeff_scaled c) (c * (0 - -((1 + t) ^ 2)⁻¹)) t :=
      hsub_d.const_mul c
    refine hmul_d.congr_deriv ?_
    ring
  refine ⟨fun t ht ↦ (hd_fun t ht).differentiableAt, ?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.congr ?_ fun t ht ↦ (hd_fun t ht).deriv
    refine continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) fun t ht ↦ ?_
    have : 0 ≤ t := ht
    positivity
  · unfold witnessCoeff_scaled witnessCoeff; norm_num; linarith
  · intro t ht
    rw [(hd_fun t ht).deriv]
    positivity
  · unfold witnessCoeff_scaled witnessCoeff
    have h_inv_tend : Tendsto (fun t : ℝ ↦ 1 / (1 + t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    have h_sub : Tendsto (fun t : ℝ ↦ 2 - 1 / (1 + t)) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub h_inv_tend
    simpa [sub_zero, mul_comm] using h_sub.const_mul c

/-- Verification that `witnessCoeff` satisfies `IsAdmissibleCoeff witnessCoeff 2`. -/
theorem isAdmissibleCoeff_witnessCoeff : IsAdmissibleCoeff witnessCoeff 2 := by
  have h := isAdmissibleCoeff_witnessCoeff_scaled zero_lt_one
  have heq : witnessCoeff_scaled 1 = witnessCoeff := by
    ext t; simp [witnessCoeff_scaled]
  rw [heq, mul_one] at h
  exact h

/-! ### Joint non-vacuity of standing and energy-regime hypotheses on `unitBall3` -/

private lemma integral_witness_rpow_pos {u₀ : W1p0 volume unitBall3 2}
    (hu₀_val : W1p.value (u₀ : W1p volume unitBall3 2) ≠ 0) :
    0 < ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
      (1 / witnessExponent x 0) *
        |W1p.value (u₀ : W1p volume unitBall3 2) x| ^ witnessExponent x 0 := by
  obtain ⟨_, _, _, hp_bounds, hp_meas, _, _, _, _⟩ := isAdmissibleExponent_witnessExponent
  have hstar_lt : (3 : ℝ) < sobolevStar 3 := by
    rw [sobolevStar_def]; norm_num
  have hi_rpow := integrable_abs_value_rpow_of_bounds (by norm_num : 3 ≤ 3) u₀ (hp_meas 0 le_rfl)
    (by norm_num) hstar_lt fun x hx ↦ hp_bounds x (subset_closure hx) 0 le_rfl
  have hi_term : IntegrableOn (fun x ↦
      (1 / witnessExponent x 0) * |W1p.value (u₀ : W1p volume unitBall3 2) x| ^ witnessExponent x 0)
      (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine (hi_rpow.const_mul (1 / (5 / 2 : ℝ))).mono'
      (((hp_meas 0 le_rfl).const_div (1 : ℝ)).aestronglyMeasurable.mul
        hi_rpow.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem unitBall3.isOpen.measurableSet] with x hx
    have hxb := hp_bounds x (subset_closure hx) 0 le_rfl
    have hpx : 0 < witnessExponent x 0 := by linarith [hxb.1]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _))]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by linarith) hxb.1)
      (Real.rpow_nonneg (abs_nonneg _) _)
  by_contra hle
  push Not at hle
  have h0 : (∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
      (1 / witnessExponent x 0) *
        |W1p.value (u₀ : W1p volume unitBall3 2) x| ^ witnessExponent x 0) = 0 :=
    le_antisymm hle (setIntegral_nonneg unitBall3.isOpen.measurableSet fun x hx ↦ by
      have hpx : 0 < witnessExponent x 0 := by
        linarith [(hp_bounds x (subset_closure hx) 0 le_rfl).1]
      positivity)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ by
      have hpx : 0 < witnessExponent x 0 := by
        have hx_nn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
        have hx_den : 0 < 1 + ‖x‖ ^ 2 := by linarith
        dsimp [witnessExponent]; positivity
      positivity) hi_term).mp h0
  apply hu₀_val
  apply Lp.ext
  filter_upwards [hae, Lp.coeFn_zero ℝ 2
    (volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))))] with x hx hzero_x
  rw [Pi.zero_apply] at hx
  rw [hzero_x]
  have hpx : 0 < witnessExponent x 0 := by
    have hx_nn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hx_den : 0 < 1 + ‖x‖ ^ 2 := by linarith
    dsimp [witnessExponent]; positivity
  rcases mul_eq_zero.mp hx with hinv | hpow
  · have hpos_inv : 0 < 1 / witnessExponent x 0 := by positivity
    linarith
  · rcases (abs_nonneg (W1p.value (u₀ : W1p volume unitBall3 2) x)).eq_or_lt with habs | habs
    · exact abs_eq_zero.mp habs.symm
    · exfalso; exact (Real.rpow_pos_of_pos habs _).ne' hpow

private noncomputable def witnessScale (w : W1p0 volume unitBall3 2) (lam : ℝ) :
    W1p0 volume unitBall3 2 :=
  ⟨lam • (w : W1p volume unitBall3 2), (W1p0 volume unitBall3 2).smul_mem lam w.2⟩

private lemma witness_scale_grad (w : W1p0 volume unitBall3 2) (lam : ℝ) :
    (∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
      ‖W1p.gradient ((witnessScale w lam : W1p0 volume unitBall3 2) :
        W1p volume unitBall3 2) x‖ ^ 2) =
      lam ^ 2 * ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
        ‖W1p.gradient (w : W1p volume unitBall3 2) x‖ ^ 2 := by
  rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  have hsmul : W1p.gradient (lam • (w : W1p volume unitBall3 2)) =
      lam • W1p.gradient (w : W1p volume unitBall3 2) := by
    rw [← W1p.gradientL_apply, ← W1p.gradientL_apply, map_smul]
  change ‖W1p.gradient (lam • (w : W1p volume unitBall3 2))‖ ^ 2 =
    lam ^ 2 * ‖W1p.gradient (w : W1p volume unitBall3 2)‖ ^ 2
  rw [hsmul]
  let g : Lp (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (unitBall3 : Set (EuclideanSpace ℝ (Fin 3)))) :=
    W1p.gradient (w : W1p volume unitBall3 2)
  change ‖lam • g‖ ^ 2 = lam ^ 2 * ‖g‖ ^ 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private lemma integrable_witness_term (u : W1p0 volume unitBall3 2) :
    IntegrableOn (fun x ↦
      (1 / witnessExponent x 0) * |W1p.value (u : W1p volume unitBall3 2) x| ^ witnessExponent x 0)
      (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  have ⟨_, _, _, hp_bounds, hp_meas, _⟩ := isAdmissibleExponent_witnessExponent
  have hstar_lt : (3 : ℝ) < sobolevStar 3 := by
    rw [sobolevStar_def]; norm_num
  have hi := integrable_abs_value_rpow_of_bounds (by norm_num : 3 ≤ 3) u (hp_meas 0 le_rfl)
    (by norm_num) hstar_lt fun x hx ↦ hp_bounds x (subset_closure hx) 0 le_rfl
  refine (hi.const_mul (1 / (5 / 2 : ℝ))).mono'
    (((hp_meas 0 le_rfl).const_div (1 : ℝ)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem unitBall3.isOpen.measurableSet] with x hx
  have hxb := hp_bounds x (subset_closure hx) 0 le_rfl
  have hpx : 0 < witnessExponent x 0 := by linarith [hxb.1]
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _))]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by linarith) hxb.1)
    (Real.rpow_nonneg (abs_nonneg _) _)

private lemma witness_scale_rpow_of_eq (u v : W1p0 volume unitBall3 2) {lam : ℝ} (hlam : 1 ≤ lam)
    (huv : W1p.value (v : W1p volume unitBall3 2) = lam • W1p.value (u : W1p volume unitBall3 2)) :
    lam ^ (5 / 2 : ℝ) *
      (∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
        (1 / witnessExponent x 0) *
          |W1p.value (u : W1p volume unitBall3 2) x| ^ witnessExponent x 0) ≤
      ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
        (1 / witnessExponent x 0) *
          |W1p.value (v : W1p volume unitBall3 2) x| ^ witnessExponent x 0 := by
  have ⟨_, _, _, hp_bounds, _⟩ := isAdmissibleExponent_witnessExponent
  rw [← integral_const_mul]
  refine integral_mono_ae ((integrable_witness_term u).const_mul (lam ^ (5 / 2 : ℝ)))
    (integrable_witness_term v) ?_
  filter_upwards [ae_restrict_mem unitBall3.isOpen.measurableSet,
    Lp.coeFn_smul lam (W1p.value (u : W1p volume unitBall3 2))] with x hx hsmul_x
  have hxb := hp_bounds x (subset_closure hx) 0 le_rfl
  have hpx : 0 < witnessExponent x 0 := by linarith [hxb.1]
  have hval_eq : W1p.value (v : W1p volume unitBall3 2) x =
      lam * W1p.value (u : W1p volume unitBall3 2) x := by
    rw [huv]
    exact hsmul_x
  rw [hval_eq, abs_mul, abs_of_pos (show 0 < lam by linarith),
    Real.mul_rpow (show 0 ≤ lam by linarith) (abs_nonneg _)]
  have hlam_pow : lam ^ (5 / 2 : ℝ) ≤ lam ^ witnessExponent x 0 :=
    Real.rpow_le_rpow_of_exponent_le hlam hxb.1
  have h_alg : lam ^ (5 / 2 : ℝ) * ((1 / witnessExponent x 0) *
      |W1p.value (u : W1p volume unitBall3 2) x| ^ witnessExponent x 0) =
      (1 / witnessExponent x 0) * (lam ^ (5 / 2 : ℝ) *
        |W1p.value (u : W1p volume unitBall3 2) x| ^ witnessExponent x 0) := by ring
  rw [h_alg]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hlam_pow (Real.rpow_nonneg (abs_nonneg _) _))
    (by positivity)

private lemma witness_value_smul (w : W1p0 volume unitBall3 2) (lam : ℝ) :
    W1p.value ((witnessScale w lam : W1p0 volume unitBall3 2) : W1p volume unitBall3 2) =
      lam • W1p.value (w : W1p volume unitBall3 2) := by
  change W1p.value (lam • (w : W1p volume unitBall3 2)) =
    lam • W1p.value (w : W1p volume unitBall3 2)
  rw [← W1p.valueL_apply, ← W1p.valueL_apply, map_smul]

private lemma witness_scale_ne_zero {w : W1p0 volume unitBall3 2}
    (hw_val : W1p.value (w : W1p volume unitBall3 2) ≠ 0) {lam : ℝ} (hlam : lam ≠ 0) :
    witnessScale w lam ≠ 0 := by
  intro hzero
  have hval0 : W1p.value ((witnessScale w lam : W1p0 volume unitBall3 2) :
      W1p volume unitBall3 2) = 0 := by
    rw [hzero, Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
  rw [witness_value_smul] at hval0
  rcases smul_eq_zero.mp hval0 with rfl | hw0
  · exact hlam rfl
  · exact hw_val hw0

private lemma exists_witness_large_scale (w : W1p0 volume unitBall3 2)
    (hw_val : W1p.value (w : W1p volume unitBall3 2) ≠ 0) :
    ∃ (lam : ℝ) (u₁ : W1p0 volume unitBall3 2),
      2 ≤ lam ∧
      u₁ = witnessScale w lam ∧
      u₁ ≠ 0 ∧
      modifiedEnergy witnessExponent witnessCoeff 2 u₁ 0 < 0 ∧
      2 * (∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))), 1 / witnessExponent x 0) <
        ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
          (1 / witnessExponent x 0) *
            |W1p.value (u₁ : W1p volume unitBall3 2) x| ^ witnessExponent x 0 := by
  have hIp_pos : 0 < ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
      (1 / witnessExponent x 0) *
        |W1p.value (w : W1p volume unitBall3 2) x| ^ witnessExponent x 0 :=
    integral_witness_rpow_pos hw_val
  let G₀ : ℝ := ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
    ‖W1p.gradient (w : W1p volume unitBall3 2) x‖ ^ 2
  let Ip₀ : ℝ := ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
    (1 / witnessExponent x 0) * |W1p.value (w : W1p volume unitBall3 2) x| ^ witnessExponent x 0
  let Iinv₀ : ℝ := ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
    1 / witnessExponent x 0
  have hG₀_nn : 0 ≤ G₀ :=
    setIntegral_nonneg unitBall3.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  have hIinv₀_nn : 0 ≤ Iinv₀ :=
    setIntegral_nonneg unitBall3.isOpen.measurableSet fun x _ ↦ by
      have : 0 < witnessExponent x 0 := by
        have : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
        have : 0 < 1 + ‖x‖ ^ 2 := by linarith
        dsimp [witnessExponent]; positivity
      positivity
  let q0 : ℝ := (G₀ + 2 * Iinv₀ + 1) / Ip₀ + 1
  have hq0_pos : 0 < q0 := by dsimp [q0]; positivity
  let lam : ℝ := max 2 (q0 ^ (2 : ℝ))
  have hlam_ge2 : 2 ≤ lam := le_max_left _ _
  have hlam_ge1 : 1 ≤ lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hlam_pow_gt : (G₀ + 2 * Iinv₀ + 1) / Ip₀ < lam ^ (1 / 2 : ℝ) := by
    have h1 : q0 ^ (2 : ℝ) ≤ lam := le_max_right _ _
    have h2 : q0 ≤ lam ^ (1 / 2 : ℝ) := by
      calc q0 = (q0 ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_mul hq0_pos.le]; norm_num
        _ ≤ lam ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    dsimp [q0] at h2
    linarith
  have hlam_52 : lam ^ (5 / 2 : ℝ) = lam ^ 2 * lam ^ (1 / 2 : ℝ) := by
    conv_lhs => rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
      Real.rpow_add hlam_pos, Real.rpow_two]
  have hIp_prod : (G₀ + 2 * Iinv₀ + 1) < lam ^ (1 / 2 : ℝ) * Ip₀ := by
    rwa [div_lt_iff₀ hIp_pos] at hlam_pow_gt
  have h_key : lam ^ 2 * (G₀ + 2 * Iinv₀ + 1) < lam ^ (5 / 2 : ℝ) * Ip₀ := by
    rw [hlam_52, mul_assoc]
    exact mul_lt_mul_of_pos_left hIp_prod (sq_pos_of_pos hlam_pos)
  let u₁ : W1p0 volume unitBall3 2 := witnessScale w lam
  have hIp_lam : lam ^ (5 / 2 : ℝ) * Ip₀ ≤
      ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
        (1 / witnessExponent x 0) *
          |W1p.value (u₁ : W1p volume unitBall3 2) x| ^ witnessExponent x 0 :=
    witness_scale_rpow_of_eq w u₁ hlam_ge1 (witness_value_smul w lam)
  have hlam2_ge1 : 1 ≤ lam ^ 2 := by nlinarith
  have hE_neg : modifiedEnergy witnessExponent witnessCoeff 2 u₁ 0 < 0 := by
    dsimp only [u₁]
    rw [modifiedEnergy_def, energyFunctional_def, witness_scale_grad w lam]
    have hk0 : witnessCoeff 0 = 1 := by unfold witnessCoeff; norm_num
    rw [hk0, one_mul]
    change (1 / 2 : ℝ) * (lam ^ 2 * G₀) - _ + 2 * Iinv₀ < 0
    nlinarith
  refine ⟨lam, u₁, hlam_ge2, rfl, witness_scale_ne_zero hw_val hlam_pos.ne', hE_neg, ?_⟩
  change 2 * Iinv₀ < _
  nlinarith

private lemma pos_witness_c_eq {G₀ Ip_lam Iinv₀ lam : ℝ} (hden : Ip_lam - 2 * Iinv₀ ≠ 0) :
    (1 / 2 : ℝ) * (lam ^ 2 * G₀) -
      (((1 / 2 : ℝ) * (lam ^ 2 * G₀)) / (Ip_lam - 2 * Iinv₀)) * Ip_lam +
      2 * (((1 / 2 : ℝ) * (lam ^ 2 * G₀)) / (Ip_lam - 2 * Iinv₀)) * Iinv₀ = 0 := by
  field_simp
  ring

private lemma grad_norm_sq_pos_of_value_ne_zero {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (w : W1p0 volume Ω 2)
    (hw_val : W1p.value (w : W1p volume Ω 2) ≠ 0) :
    0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2 := by
  have hw_ne : w ≠ 0 := by
    rintro rfl
    apply hw_val
    change W1p.value (0 : W1p volume Ω 2) = 0
    rw [← W1p.valueL_apply, map_zero]
  have hL_pos : 0 < normEnergyFunctional hn w :=
    normEnergyFunctional_pos_of_ne_zero hn hΩ hw_ne
  have h_hardy := norm_hardyL_sq_le hn w
  have hL_le : normEnergyFunctional hn w ≤
      (1 / 2 : ℝ) * ((hardyConst n + 1) * ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2) := by
    rw [normEnergyFunctional_def]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [add_mul, one_mul]
    exact add_le_add h_hardy le_rfl
  have hC_pos : 0 < (1 / 2 : ℝ) * (hardyConst n + 1) := by
    have := hardyConst_pos hn
    linarith
  have hgrad_pos : 0 < ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 := by
    rw [← mul_assoc] at hL_le
    exact pos_of_mul_pos_right (hL_pos.trans_le hL_le) hC_pos.le
  rwa [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]

private lemma witness_grad_norm_sq_pos (w : W1p0 volume unitBall3 2)
    (hw_val : W1p.value (w : W1p volume unitBall3 2) ≠ 0) :
    0 < ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
      ‖W1p.gradient (w : W1p volume unitBall3 2) x‖ ^ 2 :=
  grad_norm_sq_pos_of_value_ne_zero le_rfl unitBall3_isBounded w hw_val

private lemma exists_pos_energy_witness (w u₁ : W1p0 volume unitBall3 2)
    {lam G₀ Ip_lam Iinv₀ : ℝ} (hlam : 2 ≤ lam) (hG₀_pos : 0 < G₀)
    (hu₁_eq : u₁ = witnessScale w lam) (hu₁_ne : u₁ ≠ 0)
    (hG₀ : G₀ = ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
      ‖W1p.gradient (w : W1p volume unitBall3 2) x‖ ^ 2)
    (hIp_lam : Ip_lam = ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
      (1 / witnessExponent x 0) *
        |W1p.value (u₁ : W1p volume unitBall3 2) x| ^ witnessExponent x 0)
    (hIinv₀ : Iinv₀ = ∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
      1 / witnessExponent x 0)
    (hIp_lam_gt : 2 * Iinv₀ < Ip_lam) :
    ∃ (c : ℝ) (u₀ : W1p0 volume unitBall3 2),
      0 < c ∧
      IsAdmissibleCoeff (witnessCoeff_scaled c) (2 * c) ∧
      u₀ ≠ 0 ∧
      0 ≤ modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₀ 0 ∧
      posEnergyC1 3 (5 / 2) *
        modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₀ 0 <
        normEnergyFunctional (by norm_num : 3 ≤ 3) u₀ := by
  have hlam_pos : 0 < lam := by linarith
  have hden_pos : 0 < Ip_lam - 2 * Iinv₀ := sub_pos.mpr hIp_lam_gt
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((1 / 2 : ℝ) * (lam ^ 2 * G₀)) / (Ip_lam - 2 * Iinv₀) :=
    ⟨_, rfl⟩
  have hc_pos : 0 < c := hc ▸ div_pos (by positivity) hden_pos
  have hgrad_u₁ : (∫ x in (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))),
      ‖W1p.gradient (u₁ : W1p volume unitBall3 2) x‖ ^ 2) = lam ^ 2 * G₀ := by
    rw [hu₁_eq, hG₀]
    exact witness_scale_grad w lam
  have hE_zero :
      modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₁ 0 = 0 := by
    rw [modifiedEnergy_def, energyFunctional_def, hgrad_u₁, ← hIp_lam, ← hIinv₀]
    have hkc0 : witnessCoeff_scaled c 0 = c := by unfold witnessCoeff_scaled witnessCoeff; norm_num
    rw [hkc0, hc]
    exact pos_witness_c_eq hden_pos.ne'
  refine ⟨c, u₁, hc_pos, isAdmissibleCoeff_witnessCoeff_scaled hc_pos, hu₁_ne,
    hE_zero.ge, ?_⟩
  rw [hE_zero, mul_zero]
  exact normEnergyFunctional_pos_of_ne_zero (by norm_num) unitBall3_isBounded hu₁_ne

private lemma le_ofReal_of_forall_lt {Tstar : ℝ≥0∞} {B : ℝ}
    (hB_bound : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tstar → T ≤ B) :
    Tstar ≤ ENNReal.ofReal B := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_ne Tstar ⊤ with rfl | hne
  · have h1 := hB_bound (max B 0 + 1) (by positivity) ENNReal.ofReal_lt_top
    linarith [le_max_left B 0]
  · have hpos : 0 < Tstar := zero_le.trans_lt hlt
    have hTstar_pos : 0 < Tstar.toReal := ENNReal.toReal_pos hpos.ne' hne
    have hB_lt : B < Tstar.toReal := by
      by_contra hle
      push Not at hle
      have h_le_enn : Tstar ≤ ENNReal.ofReal B := by
        rw [← ENNReal.ofReal_toReal hne]
        exact ENNReal.ofReal_le_ofReal hle
      exact not_le.mpr hlt h_le_enn
    let T : ℝ := (max B 0 + Tstar.toReal) / 2
    have hT_pos : 0 < T := by
      have : 0 ≤ max B 0 := le_max_right B 0
      dsimp [T]; linarith
    have hT_lt : T < Tstar.toReal := by
      have : max B 0 < Tstar.toReal := max_lt hB_lt hTstar_pos
      dsimp [T]; linarith
    have hT_enn : ENNReal.ofReal T < Tstar :=
      lt_of_lt_of_eq ((ENNReal.ofReal_lt_ofReal_iff hTstar_pos).mpr hT_lt)
        (ENNReal.ofReal_toReal hne)
    have hle := hB_bound T hT_pos hT_enn
    have : B < T := by
      have : B ≤ max B 0 := le_max_left B 0
      dsimp [T]; linarith
    linarith

private lemma exists_neg_energy_witness :
    ∃ u₀ : W1p0 volume unitBall3 2,
      u₀ ≠ 0 ∧
      0 < normEnergyFunctional (by norm_num : 3 ≤ 3) u₀ ∧
      modifiedEnergy witnessExponent witnessCoeff 2 u₀ 0 < 0 := by
  obtain ⟨w, hw_val⟩ := W1p0.exists_value_ne_zero
    (mu := volume) (Omega := unitBall3) (p := 2) unitBall3_nonempty
  obtain ⟨_, u₁, _, _, hu₁_ne, hE_neg, _⟩ :=
    exists_witness_large_scale w hw_val
  exact ⟨u₁, hu₁_ne, normEnergyFunctional_pos_of_ne_zero (by norm_num)
    unitBall3_isBounded hu₁_ne, hE_neg⟩

private lemma exists_pos_energy_witness_full :
    ∃ (c : ℝ) (u₀ : W1p0 volume unitBall3 2),
      0 < c ∧
      IsAdmissibleCoeff (witnessCoeff_scaled c) (2 * c) ∧
      u₀ ≠ 0 ∧
      0 ≤ modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₀ 0 ∧
      posEnergyC1 3 (5 / 2) *
        modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₀ 0 <
        normEnergyFunctional (by norm_num : 3 ≤ 3) u₀ := by
  obtain ⟨w, hw_val⟩ := W1p0.exists_value_ne_zero
    (mu := volume) (Omega := unitBall3) (p := 2) unitBall3_nonempty
  obtain ⟨lam, u₁, hlam_ge2, hu₁_eq, hu₁_ne, _, hIp_lam_gt⟩ :=
    exists_witness_large_scale w hw_val
  exact exists_pos_energy_witness w u₁ hlam_ge2 (witness_grad_norm_sq_pos w hw_val)
    hu₁_eq hu₁_ne rfl rfl rfl hIp_lam_gt

private lemma neg_energy_upper_bound_on_lt {u₀ : W1p0 volume unitBall3 2} (hu₀_ne : u₀ ≠ 0)
    (hE_neg : modifiedEnergy witnessExponent witnessCoeff 2 u₀ 0 < 0)
    {Tstar : ℝ≥0∞} {u : ℝ → W1p0 volume unitBall3 2}
    (hmax : IsMaximalWeakSolution unitBall3 witnessExponent witnessCoeff u₀ u Tstar)
    {T : ℝ} (hT : 0 < T) (hTT : ENNReal.ofReal T < Tstar) :
    T ≤ 2 * normEnergyFunctional (by norm_num : 3 ≤ 3) u₀ /
      ((5 / 2 : ℝ) * (2 - 5 / 2) * modifiedEnergy witnessExponent witnessCoeff 2 u₀ 0) := by
  obtain ⟨_, u_t, _, hws⟩ := weakSolutionIco_c1_on_lt (by norm_num : 3 ≤ 3)
    unitBall3_isBounded isAdmissibleExponent_witnessExponent isAdmissibleCoeff_witnessCoeff
    hmax.1 hT hTT
  exact blowup_upper_bound_neg_energy (by norm_num : 3 ≤ 3) unitBall3_isBounded
    isAdmissibleExponent_witnessExponent isAdmissibleCoeff_witnessCoeff hu₀_ne hE_neg hws

private lemma neg_energy_max_of_initial {u₀ : W1p0 volume unitBall3 2} (hu₀_ne : u₀ ≠ 0)
    (hE_neg : modifiedEnergy witnessExponent witnessCoeff 2 u₀ 0 < 0) :
    ∃ (Tstar : ℝ≥0∞) (u : ℝ → W1p0 volume unitBall3 2),
      IsMaximalWeakSolution unitBall3 witnessExponent witnessCoeff u₀ u Tstar ∧
      Tstar < ⊤ ∧
      BlowsUpAt (by norm_num : 3 ≤ 3) u Tstar.toReal := by
  obtain ⟨Tstar, u, hmax⟩ := exists_maximalWeakSolution (by norm_num : 3 ≤ 3)
    unitBall3_isBounded isAdmissibleExponent_witnessExponent isAdmissibleCoeff_witnessCoeff u₀
  have hTstar_le : Tstar ≤ ENNReal.ofReal
      (2 * normEnergyFunctional (by norm_num : 3 ≤ 3) u₀ /
        ((5 / 2 : ℝ) * (2 - 5 / 2) * modifiedEnergy witnessExponent witnessCoeff 2 u₀ 0)) :=
    le_ofReal_of_forall_lt fun _ hT hTT ↦
      neg_energy_upper_bound_on_lt hu₀_ne hE_neg hmax hT hTT
  have hfin : Tstar < ⊤ := lt_of_le_of_lt hTstar_le ENNReal.ofReal_lt_top
  have hblow := maximalWeakSolution_blowsUp_of_lt_top (by norm_num : 3 ≤ 3)
    unitBall3_isBounded isAdmissibleExponent_witnessExponent isAdmissibleCoeff_witnessCoeff
    hmax hfin
  exact ⟨Tstar, u, hmax, hfin, hblow⟩

private lemma exists_neg_energy_max_witness :
    ∃ u₀ : W1p0 volume unitBall3 2,
      u₀ ≠ 0 ∧
      0 < normEnergyFunctional (by norm_num : 3 ≤ 3) u₀ ∧
      modifiedEnergy witnessExponent witnessCoeff 2 u₀ 0 < 0 ∧
      ∃ (Tstar : ℝ≥0∞) (u : ℝ → W1p0 volume unitBall3 2),
        IsMaximalWeakSolution unitBall3 witnessExponent witnessCoeff u₀ u Tstar ∧
        Tstar < ⊤ ∧
        BlowsUpAt (by norm_num : 3 ≤ 3) u Tstar.toReal := by
  obtain ⟨u₀, h₀⟩ := exists_neg_energy_witness
  exact ⟨u₀, h₀.1, h₀.2.1, h₀.2.2, neg_energy_max_of_initial h₀.1 h₀.2.2⟩

private lemma pos_energy_upper_bound_on_lt {c : ℝ}
    (hc_adm : IsAdmissibleCoeff (witnessCoeff_scaled c) (2 * c))
    {u₀ : W1p0 volume unitBall3 2}
    (hE0_nn : 0 ≤ modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₀ 0)
    (hE0_lt : posEnergyC1 3 (5 / 2) *
      modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₀ 0 <
      normEnergyFunctional (by norm_num : 3 ≤ 3) u₀)
    {Tstar : ℝ≥0∞} {u : ℝ → W1p0 volume unitBall3 2}
    (hmax : IsMaximalWeakSolution unitBall3 witnessExponent (witnessCoeff_scaled c) u₀ u Tstar)
    {T : ℝ} (hT : 0 < T) (hTT : ENNReal.ofReal T < Tstar) :
    T ≤ 8 * ((5 / 2 : ℝ) - 1) * posEnergyC1 3 (5 / 2) *
        normEnergyFunctional (by norm_num : 3 ≤ 3) u₀ /
      ((5 / 2 : ℝ) * ((5 / 2 : ℝ) - 2) ^ 2 *
        (normEnergyFunctional (by norm_num : 3 ≤ 3) u₀ -
          posEnergyC1 3 (5 / 2) *
            modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₀ 0)) := by
  have hC1_pos : 0 < posEnergyC1 3 (5 / 2) :=
    posEnergyC1_pos (by norm_num : 3 ≤ 3) (by norm_num : (2 : ℝ) < 5 / 2)
  have hC1E0_nn : 0 ≤ posEnergyC1 3 (5 / 2) *
      modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₀ 0 :=
    mul_nonneg hC1_pos.le hE0_nn
  obtain ⟨_, u_t, _, hws⟩ := weakSolutionIco_c1_on_lt (by norm_num : 3 ≤ 3)
    unitBall3_isBounded isAdmissibleExponent_witnessExponent hc_adm hmax.1 hT hTT
  exact blowup_upper_bound_pos_energy (by norm_num : 3 ≤ 3) unitBall3_isBounded
    isAdmissibleExponent_witnessExponent hc_adm hC1E0_nn hE0_lt hws

private lemma pos_energy_max_of_initial {c : ℝ}
    (hc_adm : IsAdmissibleCoeff (witnessCoeff_scaled c) (2 * c))
    {u₀ : W1p0 volume unitBall3 2}
    (hE0_nn : 0 ≤ modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₀ 0)
    (hE0_lt : posEnergyC1 3 (5 / 2) *
      modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₀ 0 <
      normEnergyFunctional (by norm_num : 3 ≤ 3) u₀) :
    ∃ (Tstar : ℝ≥0∞) (u : ℝ → W1p0 volume unitBall3 2),
      IsMaximalWeakSolution unitBall3 witnessExponent (witnessCoeff_scaled c) u₀ u Tstar ∧
      Tstar < ⊤ ∧
      BlowsUpAt (by norm_num : 3 ≤ 3) u Tstar.toReal := by
  obtain ⟨Tstar, u, hmax⟩ := exists_maximalWeakSolution (by norm_num : 3 ≤ 3)
    unitBall3_isBounded isAdmissibleExponent_witnessExponent hc_adm u₀
  have hTstar_le : Tstar ≤ ENNReal.ofReal
      (8 * ((5 / 2 : ℝ) - 1) * posEnergyC1 3 (5 / 2) *
          normEnergyFunctional (by norm_num : 3 ≤ 3) u₀ /
        ((5 / 2 : ℝ) * ((5 / 2 : ℝ) - 2) ^ 2 *
          (normEnergyFunctional (by norm_num : 3 ≤ 3) u₀ -
            posEnergyC1 3 (5 / 2) *
              modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₀ 0))) :=
    le_ofReal_of_forall_lt fun _ hT hTT ↦
      pos_energy_upper_bound_on_lt hc_adm hE0_nn hE0_lt hmax hT hTT
  have hfin : Tstar < ⊤ := lt_of_le_of_lt hTstar_le ENNReal.ofReal_lt_top
  have hblow := maximalWeakSolution_blowsUp_of_lt_top (by norm_num : 3 ≤ 3)
    unitBall3_isBounded isAdmissibleExponent_witnessExponent hc_adm hmax hfin
  exact ⟨Tstar, u, hmax, hfin, hblow⟩

private lemma exists_pos_energy_max_witness :
    ∃ (c : ℝ) (u₀ : W1p0 volume unitBall3 2),
      0 < c ∧
      IsAdmissibleCoeff (witnessCoeff_scaled c) (2 * c) ∧
      u₀ ≠ 0 ∧
      0 ≤ modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₀ 0 ∧
      posEnergyC1 3 (5 / 2) *
        modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₀ 0 <
        normEnergyFunctional (by norm_num : 3 ≤ 3) u₀ ∧
      ∃ (Tstar : ℝ≥0∞) (u : ℝ → W1p0 volume unitBall3 2),
        IsMaximalWeakSolution unitBall3 witnessExponent (witnessCoeff_scaled c) u₀ u Tstar ∧
        Tstar < ⊤ ∧
        BlowsUpAt (by norm_num : 3 ≤ 3) u Tstar.toReal := by
  obtain ⟨c, u₀, hc_pos, hc_adm, hu₀_ne, hE0_nn, hE0_lt⟩ := exists_pos_energy_witness_full
  exact ⟨c, u₀, hc_pos, hc_adm, hu₀_ne, hE0_nn, hE0_lt,
    pos_energy_max_of_initial hc_adm hE0_nn hE0_lt⟩

/-- **Joint Non-Vacuity Theorem**: on the genuine 3-dimensional domain `unitBall3` with
`witnessExponent` and `witnessCoeff`, there exist nonzero initial data $u_0 \in W^{1,2}_0(B(0,1))$
inhabiting all standing hypotheses simultaneously together with genuine finite-time blowing-up
maximal weak solutions (Proposition 2.3) in both the negative initial energy regime of Theorem 1.3
($E(u_0, 0) < 0$) and the nonnegative subcritical initial energy regime of Theorem 1.4
($0 \le C_1 E(u_0, 0) < L(0)$). -/
theorem joint_intended_domain_nonvacuous :
    (∃ u₀ : W1p0 volume unitBall3 2,
      u₀ ≠ 0 ∧
      0 < normEnergyFunctional (by norm_num : 3 ≤ 3) u₀ ∧
      modifiedEnergy witnessExponent witnessCoeff 2 u₀ 0 < 0 ∧
      ∃ (Tstar : ℝ≥0∞) (u : ℝ → W1p0 volume unitBall3 2),
        IsMaximalWeakSolution unitBall3 witnessExponent witnessCoeff u₀ u Tstar ∧
        Tstar < ⊤ ∧
        BlowsUpAt (by norm_num : 3 ≤ 3) u Tstar.toReal) ∧
    (∃ (c : ℝ) (u₀ : W1p0 volume unitBall3 2),
      0 < c ∧
      IsAdmissibleCoeff (witnessCoeff_scaled c) (2 * c) ∧
      u₀ ≠ 0 ∧
      0 ≤ modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₀ 0 ∧
      posEnergyC1 3 (5 / 2) *
        modifiedEnergy witnessExponent (witnessCoeff_scaled c) (2 * c) u₀ 0 <
        normEnergyFunctional (by norm_num : 3 ≤ 3) u₀ ∧
      ∃ (Tstar : ℝ≥0∞) (u : ℝ → W1p0 volume unitBall3 2),
        IsMaximalWeakSolution unitBall3 witnessExponent (witnessCoeff_scaled c) u₀ u Tstar ∧
        Tstar < ⊤ ∧
        BlowsUpAt (by norm_num : 3 ≤ 3) u Tstar.toReal) :=
  ⟨exists_neg_energy_max_witness, exists_pos_energy_max_witness⟩

private lemma c1_blowup_of_maximal {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    {p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {Tstar : ℝ≥0∞} {u : ℝ → W1p0 volume Ω 2}
    (hmax : IsMaximalWeakSolution Ω p k u₀ u Tstar)
    (hfin : Tstar < ⊤) (hblow : BlowsUpAt (by norm_num : 3 ≤ 3) u Tstar.toReal) :
    ∃ ũ u_t : ℝ → W1p0 volume Ω 2,
      IsWeakSolution Ω p k u₀ ũ u_t Tstar.toReal ∧
      BlowsUpAt (by norm_num : 3 ≤ 3) ũ Tstar.toReal := by
  obtain ⟨ũ, u_t, heq, hws⟩ :=
    weakSolutionIco_exists_c1_on_Ico (by norm_num : 3 ≤ 3) hΩ hp hk hmax.1 hfin
  refine ⟨ũ, u_t, hws, hblow.1, ?_⟩
  rw [← hblow.2]
  refine Filter.limsup_congr ?_
  have hmem : Ioo 0 Tstar.toReal ∈ nhdsWithin Tstar.toReal (Iio Tstar.toReal) :=
    mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hblow.1, fun s hs ↦ ⟨hs.1, hs.2⟩⟩
  filter_upwards [hmem] with t ht
  rw [heq ⟨ht.1.le, ht.2⟩]

private lemma exists_neg_energy_c1_blowup_witness :
    ∃ (u₀ : W1p0 volume unitBall3 2) (ũ u_t : ℝ → W1p0 volume unitBall3 2) (T : ℝ),
      u₀ ≠ 0 ∧
      IsWeakSolution unitBall3 witnessExponent witnessCoeff u₀ ũ u_t T ∧
      BlowsUpAt (by norm_num : 3 ≤ 3) ũ T := by
  let u₀ := exists_neg_energy_witness.choose
  have h₀ := exists_neg_energy_witness.choose_spec
  let hex := neg_energy_max_of_initial h₀.1 h₀.2.2
  let Tstar := hex.choose
  have hT := hex.choose_spec
  let u := hT.choose
  have hu := hT.choose_spec
  have hc1 := c1_blowup_of_maximal unitBall3_isBounded isAdmissibleExponent_witnessExponent
    isAdmissibleCoeff_witnessCoeff hu.1 hu.2.1 hu.2.2
  let ũ := hc1.choose
  have hũ := hc1.choose_spec
  let u_t := hũ.choose
  have hu_t := hũ.choose_spec
  exact ⟨u₀, ũ, u_t, Tstar.toReal, h₀.1, hu_t.1, hu_t.2⟩

private lemma lower_bound_witness_pos_of_ne {Cstar : ℝ} (hCstar_pos : 0 < Cstar)
    {u₀ : W1p0 volume unitBall3 2} (hu₀ : u₀ ≠ 0) :
    0 < (1 / Cstar) *
      (∫ s in Ioi (normEnergyFunctional (by norm_num : 3 ≤ 3) u₀),
        (s ^ lowerBoundGamma 3 + s ^ lowerBoundGamma (5 / 2))⁻¹) := by
  have hL0_pos := normEnergyFunctional_pos_of_ne_zero (by norm_num : 3 ≤ 3)
    unitBall3_isBounded hu₀
  have hγ3 : 1 < lowerBoundGamma 3 := lowerBoundGamma_gt_one (by norm_num : (2 : ℝ) < 3)
  have hγ52 : 0 ≤ lowerBoundGamma (5 / 2) :=
    (zero_lt_one.trans (lowerBoundGamma_gt_one (by norm_num : (2 : ℝ) < 5 / 2))).le
  exact mul_pos (one_div_pos.mpr hCstar_pos) (integral_Ioi_inv_rpow_add_pos hL0_pos hγ3 hγ52)

/-- **Theorem 1.5 Uniform Lower-Bound Witness**: on `unitBall3` with $p^- = 5/2$, $p^+ = 3$, and
$k_\infty = 2$, `blowup_lower_bound` yields a uniform constant $C^* > 0$ (independent of the
initial datum and weak solution) such that for every nonzero $u_0 \in W^{1,2}_0(B(0, 1))$, the
explicit initial-datum lower bound on $T^*$ is strictly positive and bounds every blow-up time,
and moreover Theorem 1.5's hypotheses are explicitly witnessed to be non-empty by a concrete
$C^1([0, T); W^{1,2}_0(B(0, 1)))$ blowing-up weak solution. -/
theorem blowup_lower_bound_witness_pos :
    ∃ Cstar > 0,
      (∀ {u₀ : W1p0 volume unitBall3 2}, u₀ ≠ 0 →
        0 < (1 / Cstar) *
          (∫ s in Ioi (normEnergyFunctional (by norm_num : 3 ≤ 3) u₀),
            (s ^ lowerBoundGamma 3 + s ^ lowerBoundGamma (5 / 2))⁻¹)) ∧
      (∀ {u₀ : W1p0 volume unitBall3 2} {u u_t : ℝ → W1p0 volume unitBall3 2} {Tstar : ℝ},
        IsWeakSolution unitBall3 witnessExponent witnessCoeff u₀ u u_t Tstar →
        BlowsUpAt (by norm_num : 3 ≤ 3) u Tstar →
        (1 / Cstar) *
          (∫ s in Ioi (normEnergyFunctional (by norm_num : 3 ≤ 3) u₀),
            (s ^ lowerBoundGamma 3 + s ^ lowerBoundGamma (5 / 2))⁻¹) ≤ Tstar) ∧
      (∃ (u₀ : W1p0 volume unitBall3 2) (ũ u_t : ℝ → W1p0 volume unitBall3 2) (T : ℝ),
        IsWeakSolution unitBall3 witnessExponent witnessCoeff u₀ ũ u_t T ∧
        BlowsUpAt (by norm_num : 3 ≤ 3) ũ T ∧
        0 < (1 / Cstar) *
          (∫ s in Ioi (normEnergyFunctional (by norm_num : 3 ≤ 3) u₀),
            (s ^ lowerBoundGamma 3 + s ^ lowerBoundGamma (5 / 2))⁻¹) ∧
        (1 / Cstar) *
          (∫ s in Ioi (normEnergyFunctional (by norm_num : 3 ≤ 3) u₀),
            (s ^ lowerBoundGamma 3 + s ^ lowerBoundGamma (5 / 2))⁻¹) ≤ T) := by
  have hlb := blowup_lower_bound (by norm_num : 3 ≤ 3) unitBall3_isBounded (5 / 2) 3 2
  let Cstar := hlb.choose
  have hC := hlb.choose_spec
  have hCstar_pos : 0 < Cstar := hC.1
  have hle_of_sol :
      ∀ {u₀ : W1p0 volume unitBall3 2} {u u_t : ℝ → W1p0 volume unitBall3 2} {Tstar : ℝ},
        IsWeakSolution unitBall3 witnessExponent witnessCoeff u₀ u u_t Tstar →
        BlowsUpAt (by norm_num : 3 ≤ 3) u Tstar →
        (1 / Cstar) *
          (∫ s in Ioi (normEnergyFunctional (by norm_num : 3 ≤ 3) u₀),
            (s ^ lowerBoundGamma 3 + s ^ lowerBoundGamma (5 / 2))⁻¹) ≤ Tstar := by
    intro u₀ u u_t Tstar hu hblow
    have h1 :
        (1 / Cstar) *
          (∫ s in Ioi (normEnergyFunctional (by norm_num : 3 ≤ 3) u₀),
            (s ^ lowerBoundGamma (5 / 2) + s ^ lowerBoundGamma 3)⁻¹) ≤ Tstar :=
      (hC.2 isAdmissibleExponent_witnessExponent isAdmissibleCoeff_witnessCoeff hu hblow).1
    have h_int_eq :
        (∫ s in Ioi (normEnergyFunctional (by norm_num : 3 ≤ 3) u₀),
          (s ^ lowerBoundGamma (5 / 2) + s ^ lowerBoundGamma 3)⁻¹) =
        (∫ s in Ioi (normEnergyFunctional (by norm_num : 3 ≤ 3) u₀),
          (s ^ lowerBoundGamma 3 + s ^ lowerBoundGamma (5 / 2))⁻¹) :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [add_comm])
    rw [h_int_eq] at h1
    exact h1
  have hcw := exists_neg_energy_c1_blowup_witness
  let u₀ := hcw.choose
  have hc1 := hcw.choose_spec
  let ũ := hc1.choose
  have hc2 := hc1.choose_spec
  let u_t := hc2.choose
  have hc3 := hc2.choose_spec
  let T := hc3.choose
  have hc4 := hc3.choose_spec
  exact ⟨Cstar, hCstar_pos, fun hu₀ ↦ lower_bound_witness_pos_of_ne hCstar_pos hu₀, hle_of_sol,
    u₀, ũ, u_t, T, hc4.2.1, hc4.2.2, lower_bound_witness_pos_of_ne hCstar_pos hc4.1,
    hle_of_sol hc4.2.1 hc4.2.2⟩

end Papers.arxiv_2506_04498
