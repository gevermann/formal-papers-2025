module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09818.FunctionSpaces

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2503_09818.RadialModel

/-!
# Common Radial ODE Calculus & Integrating-Factor Infrastructure

This helper module provides shared radial lifting, integrating-factor differential equation,
weighted derivative-to-value integration, spherical-mean profile extraction, and bounded-linear
right-inverse infrastructure for the `k = 0` radial solvers and `t = 0` Euler mode solvers in
`Papers.arxiv-2503.09818.RadialModes`.

## Main declarations

- `Papers.arxiv_2503_09818.posWeight`, `Papers.arxiv_2503_09818.transitionRadius`,
  `Papers.arxiv_2503_09818.radialZeroModePos`: explicit integrating factor, transition radius,
  and radial (`k = 0`) solution formula for `L_t^+`.
- `Papers.arxiv_2503_09818.negWeight`, `Papers.arxiv_2503_09818.radialZeroModeNeg`:
  explicit integrating factor and radial (`k = 0`) solution formula for `L_t^-`.
- `Papers.arxiv_2503_09818.eulerRootPos`, `Papers.arxiv_2503_09818.eulerRootNeg`,
  `Papers.arxiv_2503_09818.eulerModeZeroT`: characteristic Euler roots and
  variation-of-parameters mode formula at `t = 0`.
- `Papers.arxiv_2503_09818.radialZeroSolverPos`,
  `Papers.arxiv_2503_09818.radialZeroSolverNeg`: bounded linear radial right-inverses from
  `WeightedC0Space N p` to `WeightedC1ZeroSpace N p`.

## Source correspondence

Internal infrastructure supporting `\label{zeromode_lemma}`, and
`\label{k=0 mode lemma}` in `main.tex` (re-exported and proved in
`Papers/arxiv_2503_09818/RadialModes.lean`).

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff ENNReal Gradient Interval RealInnerProductSpace

namespace Papers.arxiv_2503_09818

/-! ### 1. Unified Integrating-Factor & Radial Lifting Helpers -/

private lemma rpow_sub_one_mul_self {r a : ℝ} (hr : 0 < r) : r ^ (a - 1) * r = r ^ a := by
  rw [← Real.rpow_add_one hr.ne', sub_add_cancel]

lemma intervalIntegrable_of_continuousOn_Ioo_bounded {f : ℝ → ℝ} {a b C : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (hf_cont : ContinuousOn f (Ioo 0 1))
    (hf_bdd : ∀ τ ∈ Ioo (0 : ℝ) 1, a ≤ τ → τ ≤ b → |f τ| ≤ C) :
    IntervalIntegrable f volume a b ∧ IntervalIntegrable (fun τ ↦ |f τ|) volume a b := by
  have h_sub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun τ hτ ↦ ⟨ha.trans hτ.1, hτ.2.trans_le hb⟩
  have h_meas : AEStronglyMeasurable f (volume.restrict (Ioo a b)) :=
    (hf_cont.mono h_sub).aestronglyMeasurable measurableSet_Ioo
  have h_int_Ioo : IntegrableOn f (Ioo a b) volume := by
    refine ⟨h_meas, HasFiniteIntegral.restrict_of_bounded (C := C) measure_Ioo_lt_top ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    simpa [Real.norm_eq_abs] using hf_bdd τ (h_sub hτ) hτ.1.le hτ.2.le
  have h_int : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr h_int_Ioo
  exact ⟨h_int, h_int.abs⟩

lemma continuousOn_radial_integral_from_right {f : ℝ → ℝ}
    (hf_int : ∀ r ∈ Ioc (0 : ℝ) 1, IntervalIntegrable f volume r 1) :
    ContinuousOn (fun r ↦ ∫ s in r..1, f s) (Ioc 0 1) := fun r₀ hr₀ ↦ by
  have hle : r₀ / 2 ≤ 1 := by linarith [hr₀.2]
  have h_int_sub : IntegrableOn f (uIcc (r₀ / 2) 1) volume := by
    rw [uIcc_of_le hle, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
      (hf_int (r₀ / 2) ⟨by linarith [hr₀.1], hle⟩)
  have hcont_left := intervalIntegral.continuousOn_primitive_interval_left h_int_sub
  have hr₀_mem : r₀ ∈ uIcc (r₀ / 2) 1 := by
    rw [uIcc_of_le hle]; exact ⟨by linarith [hr₀.1], hr₀.2⟩
  have hsub : Ioc (0 : ℝ) 1 ∩ Ioo (r₀ / 2) 2 ⊆ uIcc (r₀ / 2) 1 := fun s hs ↦ by
    rw [uIcc_of_le hle]; exact ⟨hs.2.1.le, hs.1.2⟩
  have hnhds : Ioo (r₀ / 2) 2 ∈ 𝓝 r₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  exact (continuousWithinAt_inter hnhds).mp ((hcont_left r₀ hr₀_mem).mono hsub)

lemma contDiffOn_two_of_deriv_eqOn {a g : ℝ → ℝ}
    (ha_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt a (g r) r)
    (hg_c1 : ContDiffOn ℝ 1 g (Ioo 0 1)) : ContDiffOn ℝ 2 a (Ioo 0 1) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun r hr ↦ (ha_deriv r hr).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), hg_c1.congr fun r hr ↦ (ha_deriv r hr).deriv⟩

lemma contDiffOn_one_of_hasDerivAt_continuous {G G' : ℝ → ℝ}
    (hG : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' r) r) (hG' : ContinuousOn G' (Ioo 0 1)) :
    ContDiffOn ℝ 1 G (Ioo 0 1) := by
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by simp,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun r hr ↦ (hG r hr).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), contDiffOn_zero.mpr (hG'.congr fun r hr ↦ (hG r hr).deriv)⟩

lemma radial_value_bound_from_deriv_bound {p C M : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hC : 0 ≤ C) (hM : 0 ≤ M) (a : ℝ → ℝ)
    (hc1 : ContDiffOn ℝ 1 a (Ioo 0 1)) (hcont : ContinuousOn a (Ioc 0 1)) (ha1 : a 1 = 0)
    (hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 1) * |deriv a r| ≤ C * M) :
    ∀ r ∈ Ioo (0 : ℝ) 1, r ^ sigmaParam p * |a r| ≤ (C / sigmaParam p) * M := fun r hr ↦ by
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp2
  set B : ℝ → ℝ := fun s ↦ (C * M / sigmaParam p) * (s ^ (-sigmaParam p) - 1)
  have ha_cont : ContinuousOn a (Icc r 1) := hcont.mono fun s hs ↦ ⟨hr.1.trans_le hs.1, hs.2⟩
  have hB_cont : ContinuousOn B (Icc r 1) := continuousOn_const.mul
    (((continuousOn_id' (Icc r 1)).rpow_const fun s hs ↦ Or.inl (hr.1.trans_le hs.1).ne').sub
      continuousOn_const)
  have hstep : ∀ s ∈ Ioo r 1, HasDerivAt a (deriv a s) s ∧
      HasDerivAt B (-(C * M) * s ^ (-(sigmaParam p + 1))) s ∧
      |deriv a s| ≤ C * M * s ^ (-(sigmaParam p + 1)) := fun s hs ↦ by
    have hs0 : 0 < s := hr.1.trans hs.1
    have hsm : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, hs.2⟩
    have hda := ((hc1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hsm)).hasDerivAt
    have hdB : HasDerivAt B (-(C * M) * s ^ (-(sigmaParam p + 1))) s := by
      refine (((Real.hasDerivAt_rpow_const (p := -sigmaParam p)
        (Or.inl hs0.ne')).sub_const 1).const_mul (C * M / sigmaParam p)).congr_deriv ?_
      rw [show -sigmaParam p - 1 = -(sigmaParam p + 1) by ring]; field_simp [hσ.ne']
    have h2 : |deriv a s| ≤ C * M * s ^ (-(sigmaParam p + 1)) := by
      calc |deriv a s|
          ≤ C * M / s ^ (sigmaParam p + 1) :=
            (le_div_iff₀' (Real.rpow_pos_of_pos hs0 _)).mpr (hderiv s hsm)
        _ = C * M * s ^ (-(sigmaParam p + 1)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hs0.le]
    exact ⟨hda, hdB, h2⟩
  have hmono_pos : MonotoneOn (fun s ↦ a s - B s) (Icc r 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r 1) (ha_cont.sub hB_cont)
      (fun s hs ↦ by
        rw [interior_Icc] at hs; exact ((hstep s hs).1.sub (hstep s hs).2.1).hasDerivWithinAt)
      (fun s hs ↦ by rw [interior_Icc] at hs; linarith [(abs_le.mp (hstep s hs).2.2).1])
  have hmono_neg : MonotoneOn (fun s ↦ -a s - B s) (Icc r 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r 1) (ha_cont.neg.sub hB_cont)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact ((hstep s hs).1.neg.sub (hstep s hs).2.1).hasDerivWithinAt)
      (fun s hs ↦ by rw [interior_Icc] at hs; linarith [(abs_le.mp (hstep s hs).2.2).2])
  have hup := hmono_pos ⟨le_rfl, hr.2.le⟩ ⟨hr.2.le, le_rfl⟩ hr.2.le
  have hlo := hmono_neg ⟨le_rfl, hr.2.le⟩ ⟨hr.2.le, le_rfl⟩ hr.2.le
  dsimp only [B] at hup hlo
  rw [ha1, Real.one_rpow, sub_self, mul_zero, sub_zero] at hup hlo
  rw [neg_zero] at hlo
  have h_cm : 0 ≤ C * M / sigmaParam p := div_nonneg (mul_nonneg hC hM) hσ.le
  have habs : |a r| ≤ (C * M / sigmaParam p) * r ^ (-sigmaParam p) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc r ^ sigmaParam p * |a r|
      ≤ r ^ sigmaParam p * ((C * M / sigmaParam p) * r ^ (-sigmaParam p)) :=
        mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg hr.1.le _)
    _ = (C / sigmaParam p) * M := by
        rw [mul_left_comm, ← Real.rpow_add hr.1, add_neg_cancel, Real.rpow_zero, mul_one]; ring

lemma radial_weighted_C1_of_ODE {N : ℕ} {p t κ C : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (a b : ℝ → ℝ)
    (hc2 : ContDiffOn ℝ 2 a (Ioo 0 1)) (hcont : ContinuousOn a (Ioc 0 1)) (ha1 : a 1 = 0)
    (hode : ∀ r ∈ Ioo (0 : ℝ) 1,
      -deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r +
        κ * deriv a r / (betaParam N p * r + t * r ^ xiParam N p) = b r)
    (hbdd : ∀ r ∈ Ioo (0 : ℝ) 1,
      r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤ C)
    (hb_cont : ContinuousOn b (Ioo 0 1)) :
    let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ a ‖x‖
    let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ b ‖x‖
    ContinuousOn u (puncturedClosedBall N 1) ∧ ContDiffOn ℝ 1 u (puncturedBall N 1) ∧
    (∀ x ∈ Metric.sphere 0 1, u x = 0) ∧
    (∀ x ∈ puncturedBall N 1,
      ‖x‖ ^ sigmaParam p * |u x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ u x‖ ≤ C) ∧
    solvesLt N p t κ u g := by
  intro u g
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hc1 : ContDiffOn ℝ 1 a (Ioo 0 1) := hc2.of_le one_le_two
  have hu2 : ContDiffOn ℝ 2 u (puncturedBallOpens N 1) := by
    rw [coe_puncturedBallOpens]; exact contDiffOn_comp_norm_puncturedBall hc2
  have hu1 : ContDiffOn ℝ 1 u (puncturedBall N 1) :=
    (contDiffOn_comp_norm_puncturedBall hc2).of_le one_le_two
  have hu_cont : ContinuousOn u (puncturedClosedBall N 1) :=
    hcont.comp continuous_norm.continuousOn fun x hx ↦
      ⟨norm_pos_iff.mpr (mem_puncturedClosedBall_iff.mp hx).2,
        (mem_puncturedClosedBall_iff.mp hx).1⟩
  have hu_bdry : ∀ x ∈ Metric.sphere 0 1, u x = 0 := fun x hx ↦ by
    have hx1 : ‖x‖ = 1 := by simpa using hx
    simp [u, hx1, ha1]
  have hu_bdd : ∀ x ∈ puncturedBall N 1,
      ‖x‖ ^ sigmaParam p * |u x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ u x‖ ≤ C := fun x hx ↦ by
    obtain ⟨hx1, hx0⟩ := mem_puncturedBall_iff.mp hx
    rw [norm_gradient_comp_norm_of_mem_puncturedBall hc1 hx]
    exact hbdd ‖x‖ ⟨norm_pos_iff.mpr hx0, hx1⟩
  have hg_cont : ContinuousOn g (puncturedBallOpens N 1) := by
    rw [coe_puncturedBallOpens]
    exact hb_cont.comp continuous_norm.continuousOn fun x hx ↦
      ⟨norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx).2, (mem_puncturedBall_iff.mp hx).1⟩
  have hdrift_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦
        g x - (κ / (t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) * (⟪x, ∇ u x⟫_ℝ / ‖x‖ ^ 2))
      (puncturedBallOpens N 1) := by
    have hfd := hu2.continuousOn_fderiv_of_isOpen (puncturedBallOpens N 1).isOpen one_le_two
    have hgrad_cont : ContinuousOn (∇ u) (puncturedBallOpens N 1) :=
      (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn hfd
    have hden1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦
        t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p) (puncturedBallOpens N 1) :=
      (continuousOn_const.mul (ContinuousOn.rpow_const continuous_norm.continuousOn fun x hx ↦
        Or.inl (norm_pos_iff.mpr (mem_puncturedBallOpens_iff.mp hx).2).ne')).add
        continuousOn_const
    refine hg_cont.sub ((continuousOn_const.div hden1 fun x hx ↦ by
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr (mem_puncturedBallOpens_iff.mp hx).2
      linarith [mul_nonneg ht (Real.rpow_nonneg hx0.le (xiParam N p - 1))]).mul
      ((continuousOn_id.inner hgrad_cont).div (continuous_norm.continuousOn.pow 2)
        fun x hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (mem_puncturedBallOpens_iff.mp hx).2)))
  refine ⟨hu_cont, hu1, hu_bdry, hu_bdd, ?_⟩
  rw [solvesLt_def, solvesNegLaplacianOn_iff_classical hu2 hdrift_cont]
  intro x hx
  have hx' : x ∈ puncturedBall N 1 := mem_puncturedBall_iff.mpr (mem_puncturedBallOpens_iff.mp hx)
  obtain ⟨hx1, hx0⟩ := mem_puncturedBall_iff.mp hx'
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  rw [neg_laplacian_comp_norm_of_mem_puncturedBall hc2 hx',
    inner_gradient_comp_norm_of_mem_puncturedBall hc1 hx']
  have hfact : betaParam N p * ‖x‖ + t * ‖x‖ ^ xiParam N p =
      ‖x‖ * (t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p) := by
    rw [← rpow_sub_one_mul_self hr]; ring
  have hden : t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p ≠ 0 := by
    linarith [mul_nonneg ht (Real.rpow_nonneg hr.le (xiParam N p - 1))]
  have hr_ne : ‖x‖ ≠ 0 := hr.ne'
  have hdrift : (κ / (t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) *
      (‖x‖ * deriv a ‖x‖ / ‖x‖ ^ 2) =
      κ * deriv a ‖x‖ / (betaParam N p * ‖x‖ + t * ‖x‖ ^ xiParam N p) := by
    rw [hfact]; field_simp [hr_ne, hden]
  rw [hdrift]
  have hode_r := hode ‖x‖ ⟨hr, hx1⟩
  dsimp only [g]
  calc -deriv (deriv a) ‖x‖ - ((N : ℝ) - 1) / ‖x‖ * deriv a ‖x‖
      = -deriv (deriv a) ‖x‖ - ((N : ℝ) - 1) * deriv a ‖x‖ / ‖x‖ := by ring
    _ = b ‖x‖ - κ * deriv a ‖x‖ / (betaParam N p * ‖x‖ + t * ‖x‖ ^ xiParam N p) := by
        linear_combination hode_r

lemma linear_radial_ODE_of_integrating_factor {N : ℕ} {p t κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t)
    (a b w : ℝ → ℝ) (r : ℝ) (hr : 0 < r) (hw_pos : 0 < w r)
    (hw_deriv : HasDerivAt w
      (((N : ℝ) - 1) / r * w r - κ / (betaParam N p * r + t * r ^ xiParam N p) * w r) r)
    (ha'_deriv : HasDerivAt (deriv a) (deriv (deriv a) r) r)
    (hprod : deriv (fun τ ↦ w τ * deriv a τ) r = -(w r * b r)) :
    -deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r +
      κ * deriv a r / (betaParam N p * r + t * r ^ xiParam N p) = b r := by
  have h_eq := (hw_deriv.mul ha'_deriv).deriv.symm.trans hprod
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hden : betaParam N p * r + t * r ^ xiParam N p ≠ 0 := by
    linarith [mul_pos hβ hr, mul_nonneg ht (Real.rpow_nonneg hr.le (xiParam N p))]
  exact mul_left_cancel₀ hw_pos.ne' (by linear_combination -h_eq)

/-- Shared integrating factor `w(r) = r ^ (N - 1 - c / β) * (t * r ^ (ξ - 1) + β) ^ (c / (p - 1))`
unifying `posWeight` (`c = p`) and `negWeight` (`c = -p`). -/
noncomputable def radialWeight (N : ℕ) (p c t r : ℝ) : ℝ :=
  r ^ ((N : ℝ) - 1 - c / betaParam N p) *
    (t * r ^ (xiParam N p - 1) + betaParam N p) ^ (c / (p - 1))

lemma radialWeight_pos {N : ℕ} {p c t r : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hr : 0 < r) :
    0 < radialWeight N p c t r := by
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hbase : 0 < t * r ^ (xiParam N p - 1) + betaParam N p := by
    linarith [mul_nonneg ht (Real.rpow_nonneg hr.le (xiParam N p - 1))]
  exact mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hbase _)

lemma contDiffAt_radialWeight {N : ℕ} {p c t r : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hr : 0 < r) :
    ContDiffAt ℝ 1 (radialWeight N p c t) r := by
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hbase : 0 < t * r ^ (xiParam N p - 1) + betaParam N p := by
    linarith [mul_nonneg ht (Real.rpow_nonneg hr.le (xiParam N p - 1))]
  have hbase_cd : ContDiffAt ℝ 1 (fun z : ℝ ↦ t * z ^ (xiParam N p - 1) + betaParam N p) r :=
    (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hr.ne')).add contDiffAt_const
  exact (contDiffAt_id.rpow_const_of_ne hr.ne').mul (hbase_cd.rpow_const_of_ne hbase.ne')

lemma hasDerivAt_radialWeight {N : ℕ} {p c t r : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hr : 0 < r) :
    HasDerivAt (radialWeight N p c t)
      (((N : ℝ) - 1) / r * radialWeight N p c t r -
        c / (betaParam N p * r + t * r ^ xiParam N p) * radialWeight N p c t r) r := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr (one_lt_p_of_div_lt hN hp_lo)).ne'
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hxi1 : xiParam N p - 1 ≠ 0 := (xiParam_sub_one_pos hN hp_lo).ne'
  set A : ℝ → ℝ := fun z ↦ t * z ^ (xiParam N p - 1) + betaParam N p
  have hAr_pos : 0 < A r := by
    linarith [mul_nonneg ht (Real.rpow_nonneg hr.le (xiParam N p - 1))]
  have hdA : HasDerivAt A (t * (xiParam N p - 1) * r ^ (xiParam N p - 1 - 1)) r :=
    (((Real.hasDerivAt_rpow_const (p := xiParam N p - 1) (Or.inl hr.ne')).const_mul t).add_const
      (betaParam N p)).congr_deriv (by ring)
  have hd_left : HasDerivAt (fun z : ℝ ↦ z ^ ((N : ℝ) - 1 - c / betaParam N p))
      (((N : ℝ) - 1 - c / betaParam N p) * r ^ ((N : ℝ) - 1 - c / betaParam N p - 1)) r := by
    simpa using Real.hasDerivAt_rpow_const (p := (N : ℝ) - 1 - c / betaParam N p) (Or.inl hr.ne')
  have hd_right : HasDerivAt (fun z : ℝ ↦ (A z) ^ (c / (p - 1)))
      ((c / (p - 1)) * (A r) ^ (c / (p - 1) - 1) *
        (t * (xiParam N p - 1) * r ^ (xiParam N p - 1 - 1))) r :=
    (Real.hasDerivAt_rpow_const (p := c / (p - 1)) (Or.inl hAr_pos.ne')).comp r hdA
  refine (hd_left.mul hd_right).congr_deriv ?_
  have hr_left : r ^ ((N : ℝ) - 1 - c / betaParam N p - 1) =
      r ^ ((N : ℝ) - 1 - c / betaParam N p) / r := by rw [← Real.rpow_sub_one hr.ne']
  have hAr_right : (A r) ^ (c / (p - 1) - 1) = (A r) ^ (c / (p - 1)) / A r := by
    rw [← Real.rpow_sub_one hAr_pos.ne']
  have hr_xi : r ^ (xiParam N p - 1 - 1) = r ^ (xiParam N p - 1) / r := by
    rw [← Real.rpow_sub_one hr.ne']
  have hden_eq : betaParam N p * r + t * r ^ xiParam N p = r * A r := by
    dsimp only [A]; rw [← rpow_sub_one_mul_self hr]; ring
  have h_coeff : c / (p - 1) * (xiParam N p - 1) = c / betaParam N p := by
    rw [betaParam_def]; field_simp [hp1, hxi1]
  rw [radialWeight, hr_left, hAr_right, hr_xi, hden_eq]
  change ((N : ℝ) - 1 - c / betaParam N p) * (r ^ ((N : ℝ) - 1 - c / betaParam N p) / r) *
      (A r) ^ (c / (p - 1)) +
      r ^ ((N : ℝ) - 1 - c / betaParam N p) *
        (c / (p - 1) * ((A r) ^ (c / (p - 1)) / A r) *
          (t * (xiParam N p - 1) * (r ^ (xiParam N p - 1) / r))) =
    ((N : ℝ) - 1) / r * (r ^ ((N : ℝ) - 1 - c / betaParam N p) * (A r) ^ (c / (p - 1))) -
      c / (r * A r) * (r ^ ((N : ℝ) - 1 - c / betaParam N p) * (A r) ^ (c / (p - 1)))
  have hr_ne : r ≠ 0 := hr.ne'
  have hAr_ne : A r ≠ 0 := hAr_pos.ne'
  have hβ_ne : betaParam N p ≠ 0 := hβ.ne'
  have h_term : c / (p - 1) * (t * (xiParam N p - 1) * r ^ (xiParam N p - 1)) =
      (c / betaParam N p) * (A r - betaParam N p) := by
    dsimp only [A]
    calc c / (p - 1) * (t * (xiParam N p - 1) * r ^ (xiParam N p - 1))
        = (c / (p - 1) * (xiParam N p - 1)) * (t * r ^ (xiParam N p - 1)) := by ring
      _ = (c / betaParam N p) * (t * r ^ (xiParam N p - 1) + betaParam N p - betaParam N p) := by
          rw [h_coeff]; ring
  calc ((N : ℝ) - 1 - c / betaParam N p) * (r ^ ((N : ℝ) - 1 - c / betaParam N p) / r) *
          (A r) ^ (c / (p - 1)) +
        r ^ ((N : ℝ) - 1 - c / betaParam N p) *
          (c / (p - 1) * ((A r) ^ (c / (p - 1)) / A r) *
            (t * (xiParam N p - 1) * (r ^ (xiParam N p - 1) / r)))
      = (r ^ ((N : ℝ) - 1 - c / betaParam N p) * (A r) ^ (c / (p - 1)) / r) *
          (((N : ℝ) - 1 - c / betaParam N p) +
            (c / (p - 1) * (t * (xiParam N p - 1) * r ^ (xiParam N p - 1))) / A r) := by ring
    _ = (r ^ ((N : ℝ) - 1 - c / betaParam N p) * (A r) ^ (c / (p - 1)) / r) *
          (((N : ℝ) - 1 - c / betaParam N p) +
            ((c / betaParam N p) * (A r - betaParam N p)) / A r) := by rw [h_term]
    _ = ((N : ℝ) - 1) / r * (r ^ ((N : ℝ) - 1 - c / betaParam N p) * (A r) ^ (c / (p - 1))) -
          c / (r * A r) * (r ^ ((N : ℝ) - 1 - c / betaParam N p) * (A r) ^ (c / (p - 1))) := by
        field_simp [hr_ne, hAr_ne, hβ_ne]; ring

lemma radialMode_core_of_integrating_factor {N : ℕ} {p t c R₀ K M : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (ht : 0 ≤ t) (hK : 0 < K) (hM : 0 ≤ M) (b : ℝ → ℝ) (hb_cont : ContinuousOn b (Ioo 0 1))
    (hint_w : ∀ s ∈ Ioc (0 : ℝ) 1,
      IntervalIntegrable (fun τ ↦ radialWeight N p c t τ * b τ) volume R₀ s)
    (h_deriv_bd : ∀ r ∈ Ioo (0 : ℝ) 1,
      r ^ (sigmaParam p + 1) *
        |(radialWeight N p c t r)⁻¹ * (∫ τ in R₀..r, radialWeight N p c t τ * b τ)| ≤ K * M) :
    let a : ℝ → ℝ := fun r ↦
      ∫ s in r..1, (radialWeight N p c t s)⁻¹ * (∫ τ in R₀..s, radialWeight N p c t τ * b τ)
    ContDiffOn ℝ 2 a (Ioo 0 1) ∧ ContinuousOn a (Ioc 0 1) ∧ a 1 = 0 ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        -deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r +
          c * deriv a r / (betaParam N p * r + t * r ^ xiParam N p) = b r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤
          ((1 + 1 / sigmaParam p) * K) * M) := by
  intro a
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  set G : ℝ → ℝ := fun s ↦ ∫ τ in R₀..s, radialWeight N p c t τ * b τ
  set f : ℝ → ℝ := fun s ↦ (radialWeight N p c t s)⁻¹ * G s
  have hw_cont : ContinuousOn (radialWeight N p c t) (Ioo 0 1) := fun τ hτ ↦
    (contDiffAt_radialWeight hN hp_lo ht hτ.1).continuousAt.continuousWithinAt
  have hG_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt G (radialWeight N p c t r * b r) r :=
    fun r hr ↦ by
    have hcont_at : ContinuousAt (fun τ ↦ radialWeight N p c t τ * b τ) r :=
      ((contDiffAt_radialWeight hN hp_lo ht hr.1).continuousAt).mul
        (hb_cont.continuousAt (isOpen_Ioo.mem_nhds hr))
    have hmeas :
        StronglyMeasurableAtFilter (fun τ ↦ radialWeight N p c t τ * b τ) (𝓝 r) volume :=
      ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hr,
        (hw_cont.mul hb_cont).aestronglyMeasurable measurableSet_Ioo⟩
    exact intervalIntegral.integral_hasDerivAt_right (hint_w r ⟨hr.1, hr.2.le⟩) hmeas hcont_at
  have hG_c1 : ContDiffOn ℝ 1 G (Ioo 0 1) :=
    contDiffOn_one_of_hasDerivAt_continuous hG_deriv (hw_cont.mul hb_cont)
  have hf_cont : ContinuousOn f (Ioo 0 1) := by
    have hw_inv : ContinuousOn (fun s ↦ (radialWeight N p c t s)⁻¹) (Ioo 0 1) := fun s hs ↦
      ((contDiffAt_radialWeight (c := c) hN hp_lo ht hs.1).continuousAt.inv₀
        (radialWeight_pos (c := c) hN hp_lo ht hs.1).ne').continuousWithinAt
    exact hw_inv.mul hG_c1.continuousOn
  have hf_c1 : ContDiffOn ℝ 1 f (Ioo 0 1) := by
    have hw_inv_c1 : ContDiffOn ℝ 1 (fun s ↦ (radialWeight N p c t s)⁻¹) (Ioo 0 1) := fun s hs ↦
      ((contDiffAt_radialWeight (c := c) hN hp_lo ht hs.1).inv
        (radialWeight_pos (c := c) hN hp_lo ht hs.1).ne').contDiffWithinAt
    exact hw_inv_c1.mul hG_c1
  have hf_int : ∀ r ∈ Ioc (0 : ℝ) 1, IntervalIntegrable f volume r 1 := fun r hr ↦ by
    refine (intervalIntegrable_of_continuousOn_Ioo_bounded (C := K * M * r ^ (-(sigmaParam p + 1)))
      hr.1 hr.2 le_rfl hf_cont fun s hs hrs _ ↦ ?_).1
    have hs_pow : r ^ (sigmaParam p + 1) ≤ s ^ (sigmaParam p + 1) :=
      Real.rpow_le_rpow hr.1.le hrs (by positivity)
    have h1 : |f s| ≤ K * M / s ^ (sigmaParam p + 1) :=
      (le_div_iff₀' (Real.rpow_pos_of_pos hs.1 _)).mpr (h_deriv_bd s hs)
    calc |f s| ≤ K * M / s ^ (sigmaParam p + 1) := h1
      _ ≤ K * M / r ^ (sigmaParam p + 1) :=
          div_le_div_of_nonneg_left (mul_nonneg hK.le hM) (Real.rpow_pos_of_pos hr.1 _) hs_pow
      _ = K * M * r ^ (-(sigmaParam p + 1)) := by rw [div_eq_mul_inv, Real.rpow_neg hr.1.le]
  have ha_cont : ContinuousOn a (Ioc 0 1) := continuousOn_radial_integral_from_right hf_int
  have ha_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt a (-f r) r := fun r hr ↦ by
    have hmeas : StronglyMeasurableAtFilter f (𝓝 r) volume :=
      ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hr, hf_cont.aestronglyMeasurable measurableSet_Ioo⟩
    exact intervalIntegral.integral_hasDerivAt_left (hf_int r ⟨hr.1, hr.2.le⟩) hmeas
      (hf_cont.continuousAt (isOpen_Ioo.mem_nhds hr))
  have ha_c2 : ContDiffOn ℝ 2 a (Ioo 0 1) := contDiffOn_two_of_deriv_eqOn ha_deriv hf_c1.neg
  have ha1 : a 1 = 0 := intervalIntegral.integral_same
  have hode : ∀ r ∈ Ioo (0 : ℝ) 1,
      -deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r +
        c * deriv a r / (betaParam N p * r + t * r ^ xiParam N p) = b r := fun r hr ↦ by
    have ha'_deriv : HasDerivAt (deriv a) (deriv (deriv a) r) r :=
      (((ha_c2.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    have hprod_eq : (fun τ ↦ radialWeight N p c t τ * deriv a τ) =ᶠ[𝓝 r] (-G) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with τ hτ
      have hda := (ha_deriv τ hτ).deriv
      have hw_ne : radialWeight N p c t τ ≠ 0 := (radialWeight_pos hN hp_lo ht hτ.1).ne'
      dsimp only [f, Pi.neg_apply] at hda ⊢
      rw [hda, mul_neg, ← mul_assoc, mul_inv_cancel₀ hw_ne, one_mul]
    have hprod : deriv (fun τ ↦ radialWeight N p c t τ * deriv a τ) r =
        -(radialWeight N p c t r * b r) := by
      rw [hprod_eq.deriv_eq, (hG_deriv r hr).neg.deriv]
    exact linear_radial_ODE_of_integrating_factor hN hp_lo ht a b (radialWeight N p c t) r
      hr.1 (radialWeight_pos hN hp_lo ht hr.1) (hasDerivAt_radialWeight hN hp_lo ht hr.1)
      ha'_deriv hprod
  have h_deriv_norm : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 1) * |deriv a r| ≤ K * M :=
    fun r hr ↦ by rw [(ha_deriv r hr).deriv, abs_neg]; exact h_deriv_bd r hr
  have h_val_norm := radial_value_bound_from_deriv_bound hp1 hp_hi hK.le hM a
    (ha_c2.of_le one_le_two) ha_cont ha1 h_deriv_norm
  refine ⟨ha_c2, ha_cont, ha1, hode, fun r hr ↦ ?_⟩
  calc r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r|
      ≤ (K / sigmaParam p) * M + K * M := add_le_add (h_val_norm r hr) (h_deriv_norm r hr)
    _ = ((1 + 1 / sigmaParam p) * K) * M := by ring

lemma radialMeanC0_radial_profile {N : ℕ} {p : ℝ} (hN : 3 ≤ N)
    (f : WeightedC0Space N p) :
    let b : ℝ → ℝ := fun r ↦ TauCeti.sphericalMean (f : EuclideanSpace ℝ (Fin N) → ℝ) r 0
    ContinuousOn b (Ioo 0 1) ∧
    (∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ ‖radialMeanC0 f‖) ∧
    (∀ x ∈ puncturedBall N 1, b ‖x‖ = radialMeanC0 f x) := by
  intro b
  have hN1 : 1 ≤ N := by omega
  let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN1⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have h_eq : ∀ r ∈ Ioo (0 : ℝ) 1, b r = radialMeanC0 f (r • e) := fun r hr ↦ by
    have hn : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.1.le]
    have hmem : r • e ∈ puncturedBall N 1 :=
      mem_puncturedBall_iff.mpr ⟨hn.trans_lt hr.2, norm_ne_zero_iff.mp (by rw [hn]; exact hr.1.ne')⟩
    rw [radialMeanC0_apply_of_mem_puncturedBall f hmem, hn]
  have hb_cont : ContinuousOn b (Ioo 0 1) :=
    ((radialMeanC0 f).continuousOn_puncturedBall.comp
      (continuous_id.smul continuous_const).continuousOn fun r hr ↦ by
        have hn : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.1.le]
        exact mem_puncturedBall_iff.mpr
          ⟨hn.trans_lt hr.2, norm_ne_zero_iff.mp (by dsimp; rw [hn]; exact hr.1.ne')⟩).congr
      h_eq
  have hb_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ ‖radialMeanC0 f‖ :=
    fun r hr ↦ by
      have hn : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.1.le]
      have hmem : r • e ∈ puncturedBall N 1 :=
        mem_puncturedBall_iff.mpr
          ⟨hn.trans_lt hr.2, norm_ne_zero_iff.mp (by rw [hn]; exact hr.1.ne')⟩
      rw [h_eq r hr]
      simpa [hn] using (radialMeanC0 f).le_norm_of_mem_puncturedBall hmem
  exact ⟨hb_cont, hb_bdd, fun x hx ↦ (radialMeanC0_apply_of_mem_puncturedBall f hx).symm⟩

lemma radialMeanC0_add_profile {N : ℕ} {p : ℝ} (hN : 3 ≤ N)
    (f₁ f₂ : WeightedC0Space N p) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    TauCeti.sphericalMean ((f₁ + f₂ : WeightedC0Space N p) : EuclideanSpace ℝ (Fin N) → ℝ) r 0 =
      TauCeti.sphericalMean (f₁ : EuclideanSpace ℝ (Fin N) → ℝ) r 0 +
      TauCeti.sphericalMean (f₂ : EuclideanSpace ℝ (Fin N) → ℝ) r 0 := by
  have h1 := radialMeanC0_radial_profile hN f₁
  have h2 := radialMeanC0_radial_profile hN f₂
  have h12 := radialMeanC0_radial_profile hN (f₁ + f₂)
  have hN1 : 1 ≤ N := by omega
  let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN1⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hn : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.1.le]
  have hmem : r • e ∈ puncturedBall N 1 :=
    mem_puncturedBall_iff.mpr ⟨hn.trans_lt hr.2, norm_ne_zero_iff.mp (by rw [hn]; exact hr.1.ne')⟩
  have e1 := h1.2.2 (r • e) hmem
  have e2 := h2.2.2 (r • e) hmem
  have e12 := h12.2.2 (r • e) hmem
  dsimp only at e1 e2 e12
  rw [hn] at e1 e2 e12
  rw [e12, e1, e2, map_add, WeightedC0Space.add_apply]

lemma radialMeanC0_smul_profile {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (c : ℝ)
    (f : WeightedC0Space N p) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    TauCeti.sphericalMean ((c • f : WeightedC0Space N p) : EuclideanSpace ℝ (Fin N) → ℝ) r 0 =
      c * TauCeti.sphericalMean (f : EuclideanSpace ℝ (Fin N) → ℝ) r 0 := by
  have h1 := radialMeanC0_radial_profile hN f
  have h1c := radialMeanC0_radial_profile hN (c • f)
  have hN1 : 1 ≤ N := by omega
  let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN1⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hn : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.1.le]
  have hmem : r • e ∈ puncturedBall N 1 :=
    mem_puncturedBall_iff.mpr ⟨hn.trans_lt hr.2, norm_ne_zero_iff.mp (by rw [hn]; exact hr.1.ne')⟩
  have e1 := h1.2.2 (r • e) hmem
  have e1c := h1c.2.2 (r • e) hmem
  dsimp only at e1 e1c
  rw [hn] at e1 e1c
  change TauCeti.sphericalMean (⇑(c • f)) r 0 = c * TauCeti.sphericalMean (⇑f) r 0
  rw [e1c, e1, ContinuousLinearMap.map_smul_of_tower, WeightedC0Space.smul_apply]

/-! ### 2. Radial Mode Definitions (`posWeight`, `negWeight`, `eulerModeZeroT`) -/

/-- Explicit integrating factor for the radial (`k = 0`) mode of `L_t^+`:
`posWeight N p t r = r ^ (N - 1 - p / β) * (t * r ^ (ξ - 1) + β) ^ (p / (p - 1))`. -/
noncomputable def posWeight (N : ℕ) (p t r : ℝ) : ℝ :=
  r ^ ((N : ℝ) - 1 - p / betaParam N p) *
    (t * r ^ (xiParam N p - 1) + betaParam N p) ^ (p / (p - 1))

/-- Definitional expansion of `posWeight`. -/
theorem posWeight_def (N : ℕ) (p t r : ℝ) :
    posWeight N p t r =
      r ^ ((N : ℝ) - 1 - p / betaParam N p) *
        (t * r ^ (xiParam N p - 1) + betaParam N p) ^ (p / (p - 1)) := by rfl

lemma posWeight_eq_radialWeight (N : ℕ) (p t r : ℝ) :
    posWeight N p t r = radialWeight N p p t r := by
  rw [posWeight_def, radialWeight]

lemma posWeight_pos {N : ℕ} {p t r : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hr : 0 < r) :
    0 < posWeight N p t r := by
  rw [posWeight_eq_radialWeight]; exact radialWeight_pos hN hp_lo ht hr

lemma contDiffAt_posWeight {N : ℕ} {p t r : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hr : 0 < r) :
    ContDiffAt ℝ 1 (posWeight N p t) r := by
  have h1 : ContDiffAt ℝ 1 (radialWeight N p p t) r := contDiffAt_radialWeight hN hp_lo ht hr
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ posWeight_eq_radialWeight N p t z)

/-- Transition radius `R_t` separating the inner (`r ≤ R_t`) and outer (`R_t < r`) regimes in the
`L_t^+` radial mode estimate: `1` for `t ≤ 1`, and `t ^ (-(1 / (ξ - 1)))` for `t > 1`. -/
noncomputable def transitionRadius (N : ℕ) (p t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else t ^ (-(1 / (xiParam N p - 1)))

/-- Definitional expansion of `transitionRadius`. -/
theorem transitionRadius_def (N : ℕ) (p t : ℝ) :
    transitionRadius N p t = if t ≤ 1 then 1 else t ^ (-(1 / (xiParam N p - 1))) := by rfl

/-- Explicit integrating-factor solution for the `k = 0` radial ODE of `L_t^+` with homogeneous
boundary value at `r = 1`. -/
noncomputable def radialZeroModePos (N : ℕ) (p t : ℝ) (b : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in r..1, (posWeight N p t s)⁻¹ *
    (∫ τ in transitionRadius N p t..s, posWeight N p t τ * b τ)

/-- Definitional expansion of `radialZeroModePos`. -/
theorem radialZeroModePos_def (N : ℕ) (p t : ℝ) (b : ℝ → ℝ) (r : ℝ) :
    radialZeroModePos N p t b r =
      ∫ s in r..1, (posWeight N p t s)⁻¹ *
        (∫ τ in transitionRadius N p t..s, posWeight N p t τ * b τ) := by rfl

@[simp, grind =]
theorem radialZeroModePos_one (N : ℕ) (p t : ℝ) (b : ℝ → ℝ) :
    radialZeroModePos N p t b 1 = 0 := by simp [radialZeroModePos]

/-- Explicit integrating factor for the radial (`k = 0`) mode of `L_t^-`:
`negWeight N p t r = r ^ (N - 1 + p / β) * (t * r ^ (ξ - 1) + β) ^ (-(p / (p - 1)))`. -/
noncomputable def negWeight (N : ℕ) (p t r : ℝ) : ℝ :=
  r ^ ((N : ℝ) - 1 + p / betaParam N p) *
    (t * r ^ (xiParam N p - 1) + betaParam N p) ^ (-(p / (p - 1)))

/-- Definitional expansion of `negWeight`. -/
theorem negWeight_def (N : ℕ) (p t r : ℝ) :
    negWeight N p t r =
      r ^ ((N : ℝ) - 1 + p / betaParam N p) *
        (t * r ^ (xiParam N p - 1) + betaParam N p) ^ (-(p / (p - 1))) := by rfl

lemma negWeight_eq_radialWeight (N : ℕ) (p t r : ℝ) :
    negWeight N p t r = radialWeight N p (-p) t r := by
  rw [negWeight_def, radialWeight, neg_div, sub_neg_eq_add, neg_div]

lemma negWeight_pos {N : ℕ} {p t r : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hr : 0 < r) :
    0 < negWeight N p t r := by
  rw [negWeight_eq_radialWeight]; exact radialWeight_pos hN hp_lo ht hr

lemma contDiffAt_negWeight {N : ℕ} {p t r : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hr : 0 < r) :
    ContDiffAt ℝ 1 (negWeight N p t) r := by
  have h1 : ContDiffAt ℝ 1 (radialWeight N p (-p) t) r := contDiffAt_radialWeight hN hp_lo ht hr
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ negWeight_eq_radialWeight N p t z)

/-- Explicit integrating-factor solution for the `k = 0` radial ODE of `L_t^-` with homogeneous
boundary value at `r = 1`. -/
noncomputable def radialZeroModeNeg (N : ℕ) (p t : ℝ) (b : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in r..1, (negWeight N p t s)⁻¹ * (∫ τ in (0 : ℝ)..s, negWeight N p t τ * b τ)

/-- Definitional expansion of `radialZeroModeNeg`. -/
theorem radialZeroModeNeg_def (N : ℕ) (p t : ℝ) (b : ℝ → ℝ) (r : ℝ) :
    radialZeroModeNeg N p t b r =
      ∫ s in r..1, (negWeight N p t s)⁻¹ * (∫ τ in (0 : ℝ)..s, negWeight N p t τ * b τ) := by rfl

@[simp, grind =]
theorem radialZeroModeNeg_one (N : ℕ) (p t : ℝ) (b : ℝ → ℝ) :
    radialZeroModeNeg N p t b 1 = 0 := by simp [radialZeroModeNeg]

/-- Upper characteristic Euler root `γ^+` of
`γ^2 + ((N : ℝ) - 2 - κ / betaParam N p) * γ - μ = 0`. -/
noncomputable def eulerRootPos (N : ℕ) (p κ μ : ℝ) : ℝ :=
  (-(((N : ℝ) - 2) - κ / betaParam N p) +
    Real.sqrt ((((N : ℝ) - 2) - κ / betaParam N p) ^ 2 + 4 * μ)) / 2

/-- Definitional expansion of `eulerRootPos`. -/
theorem eulerRootPos_def (N : ℕ) (p κ μ : ℝ) :
    eulerRootPos N p κ μ =
      (-(((N : ℝ) - 2) - κ / betaParam N p) +
        Real.sqrt ((((N : ℝ) - 2) - κ / betaParam N p) ^ 2 + 4 * μ)) / 2 := by rfl

/-- Lower characteristic Euler root `γ^-` of
`γ^2 + ((N : ℝ) - 2 - κ / betaParam N p) * γ - μ = 0`. -/
noncomputable def eulerRootNeg (N : ℕ) (p κ μ : ℝ) : ℝ :=
  (-(((N : ℝ) - 2) - κ / betaParam N p) -
    Real.sqrt ((((N : ℝ) - 2) - κ / betaParam N p) ^ 2 + 4 * μ)) / 2

/-- Definitional expansion of `eulerRootNeg`. -/
theorem eulerRootNeg_def (N : ℕ) (p κ μ : ℝ) :
    eulerRootNeg N p κ μ =
      (-(((N : ℝ) - 2) - κ / betaParam N p) -
        Real.sqrt ((((N : ℝ) - 2) - κ / betaParam N p) ^ 2 + 4 * μ)) / 2 := by rfl

/-- Explicit linear variation-of-parameters Euler mode solution at `t = 0` for eigenvalue `μ` and
sign `κ` satisfying `a(1) = 0`. -/
noncomputable def eulerModeZeroT (N : ℕ) (p κ μ : ℝ) (b : ℝ → ℝ) (r : ℝ) : ℝ :=
  let gp := eulerRootPos N p κ μ
  let gm := eulerRootNeg N p κ μ
  (r ^ gp / (gm - gp)) * (∫ τ in (0 : ℝ)..1, τ ^ (1 - gm) * b τ) +
    (r ^ gp / (gm - gp)) * (∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b τ) -
    (r ^ gm / (gm - gp)) * (∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * b τ)

/-- Definitional expansion of `eulerModeZeroT`. -/
theorem eulerModeZeroT_def (N : ℕ) (p κ μ : ℝ) (b : ℝ → ℝ) (r : ℝ) :
    eulerModeZeroT N p κ μ b r =
      let gp := eulerRootPos N p κ μ
      let gm := eulerRootNeg N p κ μ
      (r ^ gp / (gm - gp)) * (∫ τ in (0 : ℝ)..1, τ ^ (1 - gm) * b τ) +
        (r ^ gp / (gm - gp)) * (∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b τ) -
        (r ^ gm / (gm - gp)) * (∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * b τ) := by rfl

@[simp, grind =]
theorem eulerModeZeroT_one (N : ℕ) (p κ μ : ℝ) (b : ℝ → ℝ) :
    eulerModeZeroT N p κ μ b 1 = 0 := by simp [eulerModeZeroT]

end Papers.arxiv_2503_09818
