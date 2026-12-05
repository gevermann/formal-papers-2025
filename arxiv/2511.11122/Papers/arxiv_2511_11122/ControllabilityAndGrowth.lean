module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Huang, Dante Kalise, Hicham
   Kouhkouh, "Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
   Rates", arXiv:2511.11122, https://arxiv.org/abs/2511.11122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2511_11122.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2511_11122.BellmanProps
import Papers.arxiv_2511_11122.CostAndLipschitz
import Papers.arxiv_2511_11122.VariationalConvergence

/-!
# Controllability and Linear Growth Criteria

Section 4.4 of Yuyang Huang, Dante Kalise, and Hicham Kouhkouh, *Non-Convex Global Optimization as
an Optimal Stabilization Problem: Convergence Rates* (`arXiv:2511.11122`,
`main.tex:1518-1612`), verified under standard Lean axioms:
1. Small-time controllability: `exists_ctrl_reach_minimizer_of_isClosed`,
   `exists_ctrl_reach_minimizer_of_isNiceObj`, `small_time_controllability_of_isClosed`,
   `small_time_controllability_of_isNiceObj`.
2. Minimum controllability implies `(B)`:
   `hasShiftedValuePL_of_isMinControllable`, `hasValuePL_of_isMinControllable_of_nonpos`, and
   witnesses `exists_isNiceObj_isMinControllable_not_hasValuePL` and
   `exists_unbounded_isMinControllable_not_valuePL`.
3. Equivalence of `(E)` and global `(F)`:
   `IsMinControllable.hasGlobalLinearGrowth`, `HasGlobalLinearGrowth.isMinControllable`,
   `isMinControllable_iff_hasGlobalLinearGrowth`, and
   `exists_isNiceObj_hasEnergyGap_hasLinearGrowth_not_controllable_not_valuePL`.
4. Global linear growth implies `(B)` and variational convergence:
   `hasShiftedValuePL_of_hasGlobalLinearGrowth`, `hasValuePL_of_hasGlobalLinearGrowth_of_nonpos`,
   `hasShiftedValuePL_opt_of_hasGlobalLinearGrowth`, `variational_conv_of_isMinControllable`, and
   `variational_conv_of_hasGlobalLinearGrowth`.
5. Incompatibility of `(D)` and `(F)`: `not_hasLinearGrowth_of_hasQuadGrowth`,
   `periodicSin_hasLinearGrowth_not_hasQuadGrowth`.

## Formalization notes
- **`main.tex:1545, 1563`**: yields `HasShiftedValuePL` (unshifted
  `HasValuePL` fails when `0 < globalMinVal f`) and requires `(A1)` upper boundedness.
- **`main.tex:1575, 1597, 1609`**:
  holds for global `HasGlobalLinearGrowth`, whereas local `HasLinearGrowth` does not suffice.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal

namespace Papers.arxiv_2511_11122

variable {n : ℕ}

private lemma exists_mem_dist_eq_infDist {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSne : S.Nonempty) (hScl : IsClosed S) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar ∈ S, dist x xStar = Metric.infDist x S := by
  obtain ⟨y, hyS, hy_lt⟩ := (Metric.infDist_lt_iff hSne).1 (lt_add_one (Metric.infDist x S))
  obtain ⟨xStar, hxStar, hmin⟩ := ((isCompact_closedBall x (Metric.infDist x S + 1)).inter_right
    hScl).exists_isMinOn ⟨y, mem_closedBall'.2 hy_lt.le, hyS⟩
    (continuous_const.dist continuous_id).continuousOn
  refine ⟨xStar, hxStar.2, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hxStar.2)⟩
  refine (Metric.le_infDist hSne).2 fun z hzS ↦ ?_
  by_cases hzK : dist x z ≤ Metric.infDist x S + 1
  · exact hmin ⟨mem_closedBall'.2 hzK, hzS⟩
  · exact (mem_closedBall'.1 hxStar.1).trans (not_le.1 hzK).le

private lemma integral_interval_exp_neg_mul {lam T : ℝ} (hlam : 0 < lam) :
    ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) = (1 - Real.exp (-lam * T)) / lam := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r ↦ Real.exp (-lam * r) / (-lam)) (Real.exp (-lam * s)) s := fun s _ ↦ by
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ (neg_ne_zero.2 hlam.ne')] using
      ((hasDerivAt_id s).const_mul (-lam)).exp.div_const (-lam)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 T), mul_zero, Real.exp_zero]
  have hne := hlam.ne'; field_simp; ring

private lemma norm_fin1_eq_abs (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma norm_fin1_smul_single {r : ℝ} (hr : 0 ≤ r) :
    ‖r • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = r := by
  rw [norm_fin1_eq_abs, PiLp.smul_apply, smul_eq_mul]; simp [abs_of_nonneg hr]

private lemma norm_sub_ctrlTrajectory_le {M s : ℝ} (x : EuclideanSpace ℝ (Fin n))
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsAdmissibleCtrl M α) (hs : 0 ≤ s) :
    ‖x‖ - M * s ≤ ‖ctrlTrajectory x α s‖ := by
  have hnb := norm_ctrlTrajectory_sub_le x hα le_rfl hs
  rw [ctrlTrajectory_zero, sub_zero, abs_of_nonneg hs] at hnb
  have htri := norm_sub_norm_le x (x - ctrlTrajectory x α s)
  rw [sub_sub_cancel, norm_sub_rev x (ctrlTrajectory x α s)] at htri; linarith

private lemma pi_lt_four : Real.pi < 4 := by
  by_contra! h4
  have hle := Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith : 2 ≤ Real.pi / 2)
  rw [Real.cos_pi_div_two] at hle; linarith [Real.cos_two_neg]

private lemma periodic_sin_nearest_zero (z : EuclideanSpace ℝ (Fin 1)) :
    ∃ zStar : EuclideanSpace ℝ (Fin 1),
      Real.sin (zStar 0) = 0 ∧ dist z zStar ≤ (Real.pi / 2) * |Real.sin (z 0)| := by
  let k : ℤ := Int.floor (z 0 / Real.pi + 1 / 2)
  let u : ℝ := z 0 - (k : ℝ) * Real.pi
  have hu_le : |z 0 / Real.pi - (k : ℝ)| ≤ 1 / 2 := abs_le.2
    ⟨by linarith [Int.floor_le (z 0 / Real.pi + 1 / 2)],
      by linarith [Int.lt_floor_add_one (z 0 / Real.pi + 1 / 2)]⟩
  have hd_le : |u| ≤ Real.pi / 2 := by
    rw [show u = (z 0 / Real.pi - (k : ℝ)) * Real.pi by dsimp [u]; field_simp [Real.pi_pos.ne'],
      abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  have hsin_eq : |Real.sin (z 0)| = Real.sin |u| := by
    rw [show z 0 = u + (k : ℝ) * Real.pi by dsimp [u]; ring, Real.sin_add_int_mul_pi, abs_mul,
      show |((-1 : ℝ) ^ k)| = 1 by simp [abs_zpow], one_mul]
    have hdu_pi : |u| ≤ Real.pi := hd_le.trans (by linarith [Real.pi_pos])
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu0
        (abs_of_nonneg hu0 ▸ hdu_pi))]
    · rw [abs_of_nonpos hu0, show Real.sin u = -Real.sin (-u) by rw [Real.sin_neg, neg_neg],
        abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 hu0)
          (abs_of_nonpos hu0 ▸ hdu_pi))]
  let zStar : EuclideanSpace ℝ (Fin 1) := ((k : ℝ) * Real.pi) • EuclideanSpace.single 0 1
  have hzStar0 : zStar 0 = (k : ℝ) * Real.pi := by simp [zStar]
  refine ⟨zStar, hzStar0 ▸ Real.sin_int_mul_pi k, ?_⟩
  have hdist : dist z zStar = |u| := by rw [dist_eq_norm, norm_fin1_eq_abs, PiLp.sub_apply, hzStar0]
  have h1 := mul_le_mul_of_nonneg_left (hsin_eq ▸ Real.mul_le_sin (abs_nonneg u) hd_le)
    (half_pos Real.pi_pos).le
  rw [← mul_assoc, show (Real.pi / 2) * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'],
    one_mul] at h1
  exact hdist.le.trans h1

private lemma exp_window_const {lam K : ℝ} (hlam : 0 < lam) (hK : lam < K) :
    let T := Real.log (2 * K / (K - lam)) / lam
    0 < T ∧ K * ((1 - Real.exp (-lam * T)) / lam) = (K + lam) / (2 * lam) ∧
      1 < (K + lam) / (2 * lam) := by
  let T := Real.log (2 * K / (K - lam)) / lam
  have h2K_gt : 1 < 2 * K / (K - lam) := by rw [one_lt_div (sub_pos.2 hK)]; linarith
  have hexp_T : Real.exp (-lam * T) = (K - lam) / (2 * K) := by
    rw [neg_mul, Real.exp_neg, mul_div_cancel₀ _ hlam.ne', Real.exp_log (by positivity), inv_div]
  refine ⟨div_pos (Real.log_pos h2K_gt) hlam, ?_, ?_⟩
  · rw [hexp_T]; field_simp [hlam.ne', (hlam.trans hK).ne']; ring
  · rw [one_lt_div (by positivity)]; linarith

private lemma valueFun_ge_of_Ioc_lower_bound {lam M T c : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hlam : 0 < lam) (hM : 0 ≤ M) (hT : 0 ≤ T) (hf_nn : ∀ z, 0 ≤ f z)
    (hInt_all : ∀ α, IsAdmissibleCtrl M α → IntegrableOn
      (fun s ↦ ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s))
      (Ioi 0))
    (hIoc_lb : ∀ α, IsAdmissibleCtrl M α → ∀ s ∈ Ioc (0 : ℝ) T, c ≤ f (ctrlTrajectory x α s)) :
    c * ((1 - Real.exp (-lam * T)) / lam) ≤ valueFun lam M f x := by
  refine le_valueFun_of_forall hM fun α hα ↦ ?_
  let g : ℝ → ℝ := fun s ↦ ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) *
    Real.exp (-lam * s)
  have hInt := hInt_all α hα
  have hsub : ∫ s in Ioc (0 : ℝ) T, g s ≤ ∫ s in Ioi (0 : ℝ), g s :=
    setIntegral_mono_set hInt (Eventually.of_forall fun s ↦ mul_nonneg
      (add_nonneg (by positivity) (hf_nn _)) (Real.exp_pos _).le)
      Ioc_subset_Ioi_self.eventuallySubset
  have hlhs : ∫ s in Ioc (0 : ℝ) T, c * Real.exp (-lam * s) ≤ ∫ s in Ioc (0 : ℝ) T, g s :=
    setIntegral_mono_on (IntegrableOn.mono_set ((exp_neg_integrableOn_Ioi 0 hlam).const_mul c)
      Ioc_subset_Ioi_self) (hInt.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun s hs ↦
      mul_le_mul_of_nonneg_right (by linarith [hIoc_lb α hα s hs, sq_nonneg ‖α s‖])
        (Real.exp_pos _).le
  have heval : ∫ s in Ioc (0 : ℝ) T, c * Real.exp (-lam * s) =
      c * ((1 - Real.exp (-lam * T)) / lam) := by
    rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_const_mul,
      integral_interval_exp_neg_mul hlam]
  rw [costFunctional_apply]; exact (heval ▸ hlhs).trans hsub

private lemma not_hasShiftedValuePL_of_globalMinVal_zero {lam M K : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_min : globalMinVal f = 0)
    (hnot : ¬ HasValuePL lam M K f) : ¬ HasShiftedValuePL lam M K f := by
  intro hsh
  have hsh_eq : shiftedObj f = f := by ext z; simp [shiftedObj_apply, hf_min]
  rw [hasShiftedValuePL_iff] at hsh
  refine hnot (hasValuePL_iff.2 ⟨hsh.1, hsh.2.1, fun x ↦ ?_⟩)
  have hx := hsh.2.2 x; rwa [shiftedValueFun_def, hsh_eq] at hx

private lemma exp_half_poly_bound {lam s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s) :
    1 ≤ Real.exp ((lam / 2) * s) ∧ s ≤ (4 / lam) * Real.exp ((lam / 2) * s) ∧
    s ^ 2 ≤ (16 / lam ^ 2) * Real.exp ((lam / 2) * s) := by
  have h1 := Real.add_one_le_exp ((lam / 4) * s)
  have h2 : Real.exp ((lam / 4) * s) ≤ Real.exp ((lam / 2) * s) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hsq : ((lam / 4) * s) ^ 2 ≤ Real.exp ((lam / 2) * s) := by
    have hsq1 := sq_le_sq' (by nlinarith [Real.exp_pos ((lam / 4) * s)])
      (by linarith : (lam / 4) * s ≤ Real.exp ((lam / 4) * s))
    rw [← Real.exp_nat_mul] at hsq1
    rwa [show ((2 : ℕ) : ℝ) * ((lam / 4) * s) = (lam / 2) * s by ring] at hsq1
  refine ⟨Real.one_le_exp (mul_nonneg (half_pos hlam).le hs), ?_, ?_⟩
  · calc s = (4 / lam) * ((lam / 4) * s) := by field_simp [hlam.ne']
      _ ≤ (4 / lam) * Real.exp ((lam / 2) * s) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · calc s ^ 2 = (16 / lam ^ 2) * ((lam / 4) * s) ^ 2 := by field_simp [hlam.ne']; ring
      _ ≤ (16 / lam ^ 2) * Real.exp ((lam / 2) * s) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

/-! ### Small-time controllability -/

/-- When `globalMinimizers f` is nonempty and closed, for every speed `M > 0` and state `x`,
there exists an `M`-admissible straight-line control steering `x` to a nearest global minimizer
in time `Metric.infDist x (globalMinimizers f) / M`. -/
theorem exists_ctrl_reach_minimizer_of_isClosed {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hM : 0 < M) (hmin : HasMinimizer f) (hcl : IsClosed (globalMinimizers f))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ α, IsAdmissibleCtrl M α ∧
      let T := Metric.infDist x (globalMinimizers f) / M
      0 ≤ T ∧ ctrlTrajectory x α T ∈ globalMinimizers f := by
  obtain ⟨xStar, hxStar, hdist⟩ := exists_mem_dist_eq_infDist (hasMinimizer_iff.1 hmin) hcl x
  let d : ℝ := Metric.infDist x (globalMinimizers f)
  let T : ℝ := d / M
  have hT_nn : 0 ≤ T := div_nonneg Metric.infDist_nonneg hM.le
  let w : EuclideanSpace ℝ (Fin n) := if x = xStar then 0 else (M / d) • (xStar - x)
  have hw_norm : ‖w‖ ≤ M := by
    dsimp only [w]; split_ifs with hxz
    · simpa using hM.le
    · have hd_pos : 0 < d := by dsimp [d]; rw [← hdist]; exact dist_pos.2 hxz
      have hdx : ‖xStar - x‖ = d := by rw [← dist_eq_norm, dist_comm, hdist]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM.le hd_pos.le), hdx,
        div_mul_cancel₀ _ hd_pos.ne']
  let α : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ if s < T then w else 0
  refine ⟨α, (IsAdmissibleCtrl.const hw_norm).piecewise (IsAdmissibleCtrl.zero hM.le) (T := T),
    hT_nn, ?_⟩
  by_cases hxz : x = xStar
  · have hT0 : Metric.infDist x (globalMinimizers f) / M = 0 := by
      rw [← hdist, hxz, dist_self, zero_div]
    rw [hT0, ctrlTrajectory_zero]; exact hxz ▸ hxStar
  · have hd_pos : 0 < d := by dsimp [d]; rw [← hdist]; exact dist_pos.2 hxz
    have hpw := ctrlTrajectory_piecewise_left (α₂ := fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin n)))
      x (IsAdmissibleCtrl.const hw_norm) hT_nn le_rfl (T := T)
    change ctrlTrajectory x α T = ctrlTrajectory x (fun _ ↦ w) T at hpw
    rw [hpw, ctrlTrajectory_const]; simp only [w, hxz, ↓reduceIte, T, smul_smul]
    rw [show d / M * (M / d) = 1 by field_simp [hM.ne', hd_pos.ne'], one_smul, add_sub_cancel]
    exact hxStar

/-- Specialization of `exists_ctrl_reach_minimizer_of_isClosed` under `IsNiceObj`. -/
theorem exists_ctrl_reach_minimizer_of_isNiceObj {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {fLow fHigh M : ℝ} (hf : IsNiceObj f fLow fHigh) (hM : 0 < M) (hmin : HasMinimizer f)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ α, IsAdmissibleCtrl M α ∧
      let T := Metric.infDist x (globalMinimizers f) / M
      0 ≤ T ∧ ctrlTrajectory x α T ∈ globalMinimizers f :=
  exists_ctrl_reach_minimizer_of_isClosed hM hmin (isClosed_globalMinimizers hf.continuous) x

/-- Small-time controllability when `globalMinimizers f` is nonempty and closed: for every state
`x` and time horizon `ε > 0`, choosing a sufficiently large speed bound `M > 0` yields an
`M`-admissible control reaching `globalMinimizers f` in time `t ≤ ε`. -/
theorem small_time_controllability_of_isClosed {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcl : IsClosed (globalMinimizers f)) (hmin : HasMinimizer f)
    (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∃ α, IsAdmissibleCtrl M α ∧ ∃ t ≥ 0,
      t ≤ ε ∧ ctrlTrajectory x α t ∈ globalMinimizers f := by
  let M : ℝ := Metric.infDist x (globalMinimizers f) / ε + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (div_nonneg Metric.infDist_nonneg hε.le) zero_lt_one
  obtain ⟨α, hα, ht_nn, hreach⟩ := exists_ctrl_reach_minimizer_of_isClosed hM hmin hcl x
  have hmul : Metric.infDist x (globalMinimizers f) ≤ ε * M := by
    linarith [(div_lt_iff₀ hε).1 (lt_add_one (Metric.infDist x (globalMinimizers f) / ε)),
      mul_comm M ε]
  exact ⟨M, hM, α, hα, Metric.infDist x (globalMinimizers f) / M, ht_nn,
    (div_le_iff₀ hM).2 hmul, hreach⟩

/-- Small-time controllability under `IsNiceObj` and `HasMinimizer`. -/
theorem small_time_controllability_of_isNiceObj {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {fLow fHigh : ℝ} (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f)
    (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∃ α, IsAdmissibleCtrl M α ∧ ∃ t ≥ 0,
      t ≤ ε ∧ ctrlTrajectory x α t ∈ globalMinimizers f :=
  small_time_controllability_of_isClosed (isClosed_globalMinimizers hf.continuous) hmin x hε

/-! ### Minimum controllability implies `(B)` -/

/-- Under `(A1)` (`IsNiceObj`), `(A2)` (`HasMinimizer`), and `(E)` (`IsMinControllable M β f`),
`HasShiftedValuePL lam M K f` holds with `K = (β * ((1 / 2) * M ^ 2 + (fHigh - fLow)))⁻¹` for every
`0 < lam < K`. -/
theorem hasShiftedValuePL_of_isMinControllable {lam M β fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (_hmin : HasMinimizer f) (hE : IsMinControllable M β f)
    (hlam : 0 < lam)
    (hlam_lt : lam < (β * ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)))⁻¹) :
    HasShiftedValuePL lam M ((β * ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)))⁻¹) f := by
  let A : ℝ := (1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)
  let K : ℝ := (β * A)⁻¹
  have hK_pos : 0 < K := hlam.trans hlam_lt
  have hβA_pos : 0 < β * A := inv_pos.1 hK_pos
  have hA_nn : 0 ≤ A := add_nonneg (by positivity) (sub_nonneg.2 hf.low_le_high)
  rw [hasShiftedValuePL_iff]; refine ⟨hlam, hlam_lt, fun x ↦ ?_⟩
  obtain ⟨α, hα, t, ht0, ht_le, hreach⟩ := (isMinControllable_iff.1 hE).2 x
  have hM : 0 ≤ M := hα.nonneg_bound
  have hpw := costFunctional_piecewise hlam ht0 hf.shiftedObj x hα (IsAdmissibleCtrl.zero hM)
    (T := t)
  rw [costFunctional_zero_ctrl hlam, shiftedObj_eq_zero_iff.2 hreach, zero_div, mul_zero,
    add_zero] at hpw
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).2
    ((hα.costFunctional_integrableOn hlam hf.shiftedObj x).mono_set
      (Ioc_subset_Ioi_self : Ioc 0 t ⊆ Ioi 0))
  have hconst := intervalIntegral.integral_const (a := (0 : ℝ)) (b := t) A
  simp only [sub_zero, smul_eq_mul, mul_comm t A] at hconst
  have hhead : ∫ s in (0 : ℝ)..t, ((1 / 2 : ℝ) * ‖α s‖ ^ 2 +
      shiftedObj f (ctrlTrajectory x α s)) * Real.exp (-lam * s) ≤ A * t := by
    rw [← hconst]; refine intervalIntegral.integral_mono_on ht0 hI intervalIntegrable_const
      fun s hs ↦ ?_
    have hnorm := sq_le_sq' (by linarith [norm_nonneg (α s), hM]) (hα.norm_le hs.1)
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s) :=
      add_nonneg (by positivity) (hf.shiftedObj.le_apply _)
    have hexp : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
    have hbd : (1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s) ≤ A := by
      dsimp [A]; linarith [hf.shiftedObj.apply_le (ctrlTrajectory x α s)]
    nlinarith [Real.exp_pos (-lam * s)]
  have hval_le : shiftedValueFun lam M f x ≤ A * t := by
    have h1 := valueFun_le_costFunctional hlam hf.shiftedObj (x := x)
      (hα.piecewise (IsAdmissibleCtrl.zero hM) (T := t))
    rw [← shiftedValueFun_def] at h1; exact h1.trans (hpw ▸ hhead)
  have hAt_le : A * t ≤ (β * A) * shiftedObj f x := by
    rw [shiftedObj_apply]; exact (mul_le_mul_of_nonneg_left ht_le hA_nn).trans_eq (by ring)
  calc K * shiftedValueFun lam M f x ≤ K * ((β * A) * shiftedObj f x) :=
      mul_le_mul_of_nonneg_left (hval_le.trans hAt_le) hK_pos.le
    _ = shiftedObj f x := by dsimp [K]; rw [← mul_assoc, inv_mul_cancel₀ hβA_pos.ne', one_mul]

/-- When `fLow ≤ 0`, `HasShiftedValuePL` implies unshifted `HasValuePL` with the same rate `K`. -/
lemma HasShiftedValuePL.to_unshifted {lam M K fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsNiceObj f fLow fHigh) (hfLow : fLow ≤ 0)
    (hM : 0 ≤ M) (hB : HasShiftedValuePL lam M K f) : HasValuePL lam M K f := by
  rw [hasValuePL_iff]; refine ⟨hB.lam_pos, hB.lam_lt_K, fun x ↦ ?_⟩
  have h1 := hB.le_shiftedObj x
  rw [shiftedValueFun_eq_valueFun_sub hB.lam_pos hM hf x, shiftedObj_apply,
    ← hf.low_eq_globalMinVal] at h1
  have h2 : fLow = lam * (fLow / lam) := by field_simp [hB.lam_pos.ne']
  nlinarith [hB.lam_lt_K.le, div_nonpos_of_nonpos_of_nonneg hfLow hB.lam_pos.le]

/-- Unshifted `HasValuePL` specialization of `hasShiftedValuePL_of_isMinControllable` when
`fLow ≤ 0`. -/
theorem hasValuePL_of_isMinControllable_of_nonpos {lam M β fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hfLow : fLow ≤ 0) (hmin : HasMinimizer f)
    (hE : IsMinControllable M β f) (hlam : 0 < lam)
    (hlam_lt : lam < (β * ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)))⁻¹) :
    HasValuePL lam M ((β * ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)))⁻¹) f := by
  obtain ⟨_, hα, _⟩ := (isMinControllable_iff.1 hE).2 0
  exact (hasShiftedValuePL_of_isMinControllable hf hmin hE hlam hlam_lt).to_unshifted
    hf hfLow hα.nonneg_bound

/-- Counterexample: when `0 < fLow`, a nice objective can satisfy `HasMinimizer` and
`IsMinControllable 1 1 f` yet fail unshifted `HasValuePL lam 1 K f` for every `0 < lam < K`. -/
theorem exists_isNiceObj_isMinControllable_not_hasValuePL :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (fLow fHigh : ℝ),
      IsNiceObj f fLow fHigh ∧ 0 < fLow ∧ HasMinimizer f ∧ IsMinControllable 1 1 f ∧
      ∀ lam > 0, ∀ K > lam, ¬ HasValuePL lam 1 K f := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ 1 + 2 * |Real.sin (z 0)|
  have hf_nice : IsNiceObj f 1 3 := by
    have hb : ∀ z, 1 ≤ f z ∧ f z ≤ 3 := fun z ↦
      ⟨by linarith [abs_nonneg (Real.sin (z 0))], by linarith [Real.abs_sin_le_one (z 0)]⟩
    exact isNiceObj_iff.2 ⟨by fun_prop, hb, le_antisymm (le_globalMinVal fun z ↦ (hb z).1)
      (by simpa [f] using globalMinVal_le ⟨1, fun _ ⟨z, hz⟩ ↦ hz ▸ (hb z).1⟩ 0)⟩
  have hf_min : globalMinVal f = 1 := hf_nice.low_eq_globalMinVal.symm
  have hmin : HasMinimizer f :=
    hasMinimizer_iff.2 ⟨0, mem_globalMinimizers_iff.2 (by simp [f, hf_min])⟩
  have hE : IsMinControllable 1 1 f := by
    rw [isMinControllable_iff]; refine ⟨one_pos, fun z ↦ ?_⟩
    obtain ⟨zStar, hsin0, hdist_le⟩ := periodic_sin_nearest_zero z
    have hzStar_mem : zStar ∈ globalMinimizers f := by
      rw [mem_globalMinimizers_iff, hf_min]; simp [f, hsin0]
    let d : ℝ := ‖zStar - z‖
    have hd_le_f : d ≤ 1 * (f z - globalMinVal f) := by
      rw [hf_min, one_mul, show f z - 1 = 2 * |Real.sin (z 0)| by dsimp [f]; ring,
        show d = dist z zStar from by rw [dist_eq_norm, norm_sub_rev]]
      have hpi2 : Real.pi / 2 ≤ 2 := by linarith [pi_lt_four]
      nlinarith [abs_nonneg (Real.sin (z 0))]
    by_cases hzz : z = zStar
    · exact ⟨fun _ ↦ 0, IsAdmissibleCtrl.zero zero_le_one, 0, le_rfl,
        by rw [hf_min, one_mul]; exact sub_nonneg.2 (hf_nice.le_apply z),
        by rw [ctrlTrajectory_zero, hzz]; exact hzStar_mem⟩
    · have hd_pos : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzz))
      have hw_norm : ‖(1 / d) • (zStar - z)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hd_pos.le),
          show ‖zStar - z‖ = d from rfl, div_mul_cancel₀ _ hd_pos.ne']
      refine ⟨fun _ ↦ (1 / d) • (zStar - z), IsAdmissibleCtrl.const hw_norm, d, hd_pos.le,
        hd_le_f, ?_⟩
      rw [ctrlTrajectory_const, smul_smul, mul_one_div_cancel hd_pos.ne', one_smul, add_sub_cancel]
      exact hzStar_mem
  refine ⟨f, 1, 3, hf_nice, one_pos, hmin, hE, fun lam hlam K hK hPL ↦ ?_⟩
  have hv0 : valueFun lam 1 f 0 = 1 / lam := le_antisymm
    (by simpa [f] using valueFun_le_div hlam zero_le_one hf_nice 0)
    (le_valueFun hlam zero_le_one hf_nice 0)
  have hle0 := hPL.le_obj 0
  rw [hv0, show f 0 = 1 by simp [f], mul_one_div] at hle0; linarith [(div_le_one hlam).1 hle0]

/-- Counterexample: without `(A1)` (boundedness from above), `f(z) = ‖z‖ + ‖z‖ ^ 2` on
`EuclideanSpace ℝ (Fin 1)` is continuous, nonnegative, attains `0`, and satisfies
`IsMinControllable 1 1 f`, yet fails both `HasValuePL` and `HasShiftedValuePL` for all
`0 < lam < K`. -/
theorem exists_unbounded_isMinControllable_not_valuePL :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      Continuous f ∧ (∀ z, 0 ≤ f z) ∧ HasMinimizer f ∧ globalMinVal f = 0 ∧
      IsMinControllable 1 1 f ∧
      ∀ lam > 0, ∀ K > lam, ¬ HasValuePL lam 1 K f ∧ ¬ HasShiftedValuePL lam 1 K f := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z‖ + ‖z‖ ^ 2
  have hf_cont : Continuous f := continuous_norm.add (continuous_norm.pow 2)
  have hf_nn : ∀ z, 0 ≤ f z := fun z ↦ add_nonneg (norm_nonneg z) (sq_nonneg ‖z‖)
  have hf_min : globalMinVal f = 0 := le_antisymm
    ((show f 0 = 0 by simp [f]) ▸ globalMinVal_le ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ hf_nn z⟩ 0)
    (le_globalMinVal hf_nn)
  have hmin : HasMinimizer f :=
    hasMinimizer_iff.2 ⟨0, mem_globalMinimizers_iff.2 (by simp [f, hf_min])⟩
  have hE : IsMinControllable 1 1 f := by
    rw [isMinControllable_iff]; refine ⟨one_pos, fun z ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; exact ⟨fun _ ↦ 0, IsAdmissibleCtrl.zero zero_le_one, 0, le_rfl,
        by simp [f, hf_min], mem_globalMinimizers_iff.2 (by simp [f, hf_min])⟩
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hw_norm : ‖(1 / ‖z‖) • (-z)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hz_pos.le), norm_neg,
          div_mul_cancel₀ _ hz_pos.ne']
      refine ⟨fun _ ↦ (1 / ‖z‖) • (-z), IsAdmissibleCtrl.const hw_norm, ‖z‖, hz_pos.le,
        by rw [hf_min, sub_zero, one_mul]; exact le_add_of_nonneg_right (sq_nonneg _), ?_⟩
      rw [ctrlTrajectory_const, mem_globalMinimizers_iff, hf_min]; dsimp [f]
      rw [smul_smul, mul_one_div_cancel hz_pos.ne', one_smul, add_neg_cancel, norm_zero]; norm_num
  refine ⟨f, hf_cont, hf_nn, hmin, hf_min, hE, fun lam hlam K hK ↦ ?_⟩
  have h_not_pl : ¬ HasValuePL lam 1 K f := by
    intro hPL
    obtain ⟨hT_pos, hK_mul, hq_gt⟩ := exp_window_const hlam hK
    set T := Real.log (2 * K / (K - lam)) / lam; set q := (K + lam) / (2 * lam)
    let R : ℝ := max (T + 1) ((2 * q * T + 2) / (q - 1))
    have hRT_pos : 0 ≤ R - T := by linarith [le_max_left (T + 1) ((2 * q * T + 2) / (q - 1))]
    have hR_gt : (2 * q * T + 2) / (q - 1) ≤ R := le_max_right _ _
    have hR_pos : 0 < R := by linarith
    let x : EuclideanSpace ℝ (Fin 1) := R • (EuclideanSpace.single 0 1)
    have hx_norm : ‖x‖ = R := norm_fin1_smul_single hR_pos.le
    have hInt_all : ∀ α, IsAdmissibleCtrl 1 α →
        IntegrableOn (fun s ↦ ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) *
          Real.exp (-lam * s)) (Ioi 0) := fun α hα ↦ by
      have hmeas : AEStronglyMeasurable (fun s ↦ ((1 / 2 : ℝ) * ‖α s‖ ^ 2 +
          f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) (volume.restrict (Ioi 0)) :=
        (((hα.measurable.norm.pow_const 2).const_mul (1 / 2 : ℝ)).aestronglyMeasurable.add
          ((hf_cont.comp_continuousOn ((ctrlTrajectory_continuousOn x hα).mono
            Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)).mul
          (Continuous.measurable (by fun_prop)).aestronglyMeasurable
      let C : ℝ := (1 / 2 + R + R ^ 2) + (1 + 2 * R) * (4 / lam) + 16 / lam ^ 2
      refine ((exp_neg_integrableOn_Ioi 0 (half_pos hlam)).const_mul C).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 ≤ s := hs.out.le
      have htr_norm : ‖ctrlTrajectory x α s‖ ≤ R + s := by
        have hnb := norm_ctrlTrajectory_sub_le x hα le_rfl hs0
        rw [ctrlTrajectory_zero, sub_zero, abs_of_nonneg hs0, one_mul] at hnb
        have htri := norm_sub_le (ctrlTrajectory x α s - x) (-x)
        rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hx_norm] at htri; linarith
      have hf_ub : f (ctrlTrajectory x α s) ≤ R + s + (R + s) ^ 2 := add_le_add htr_norm
        (sq_le_sq' (by linarith [norm_nonneg (ctrlTrajectory x α s)]) htr_norm)
      have hα_ub : (1 / 2 : ℝ) * ‖α s‖ ^ 2 ≤ 1 / 2 := by
        linarith [sq_le_sq' (by linarith [norm_nonneg (α s)]) (hα.norm_le hs0)]
      obtain ⟨hexp1, hexp_s, hexp_s2⟩ := exp_half_poly_bound hlam hs0
      have hpoly : (1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s) ≤
          C * Real.exp ((lam / 2) * s) := by
        have hsum : (1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s) ≤
            (1 / 2 + R + R ^ 2) * 1 + (1 + 2 * R) * s + s ^ 2 := by linarith
        linarith [mul_le_mul_of_nonneg_left hexp1 (by nlinarith : 0 ≤ 1 / 2 + R + R ^ 2),
          mul_le_mul_of_nonneg_left hexp_s (by linarith : 0 ≤ 1 + 2 * R),
          show (1 / 2 + R + R ^ 2) * Real.exp ((lam / 2) * s) +
            (1 + 2 * R) * ((4 / lam) * Real.exp ((lam / 2) * s)) +
            (16 / lam ^ 2) * Real.exp ((lam / 2) * s) = C * Real.exp ((lam / 2) * s) by
              dsimp [C]; ring]
      rw [Real.norm_of_nonneg
        (mul_nonneg (add_nonneg (by positivity) (hf_nn _)) (Real.exp_pos _).le)]
      calc ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)
          ≤ (C * Real.exp ((lam / 2) * s)) * Real.exp (-lam * s) :=
            mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
        _ = C * Real.exp (-(lam / 2) * s) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hval_lb := valueFun_ge_of_Ioc_lower_bound hlam zero_le_one hT_pos.le hf_nn hInt_all
      fun α hα s hs ↦ (pow_le_pow_left₀ hRT_pos (by
        have := norm_sub_ctrlTrajectory_le x hα hs.1.le
        rw [hx_norm, one_mul] at this; linarith [hs.2]) 2).trans
        (le_add_of_nonneg_left (norm_nonneg _))
    have h1 := (div_le_iff₀ (sub_pos.2 hq_gt)).1 hR_gt
    have h3 := mul_lt_mul_of_pos_right (by linarith : 2 * q * T + 1 < (q - 1) * R) hR_pos
    have h4 : 0 ≤ q * T ^ 2 := mul_nonneg (by positivity) (sq_nonneg T)
    have hfx : f x = R + R ^ 2 := by dsimp [f]; rw [hx_norm]
    have hK_le := mul_le_mul_of_nonneg_left hval_lb (hlam.trans hK).le
    have hK_eq : K * ((R - T) ^ 2 * ((1 - Real.exp (-lam * T)) / lam)) = q * (R - T) ^ 2 := by
      rw [← mul_assoc, mul_comm K, mul_assoc, hK_mul]; ring
    linarith [hPL.le_obj x]
  exact ⟨h_not_pl, not_hasShiftedValuePL_of_globalMinVal_zero hf_min h_not_pl⟩

/-! ### Equivalence of `(E)` and global `(F)` -/

/-- Assumption `(E)` (`IsMinControllable M β f`) with `M > 0` implies global linear growth
`HasGlobalLinearGrowth f (β * M)`. -/
theorem IsMinControllable.hasGlobalLinearGrowth {M β : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : 0 < M) (hE : IsMinControllable M β f) : HasGlobalLinearGrowth f (β * M) := by
  obtain ⟨hβ, hreach⟩ := isMinControllable_iff.1 hE
  refine hasGlobalLinearGrowth_iff.2 ⟨mul_pos hβ hM, fun x ↦ ?_⟩
  obtain ⟨α, hα, t, ht0, ht_le, hxStar⟩ := hreach x
  calc Metric.infDist x (globalMinimizers f) ≤ dist x (ctrlTrajectory x α t) :=
      Metric.infDist_le_dist_of_mem hxStar
    _ = ‖ctrlTrajectory x α t - x‖ := by rw [dist_comm, dist_eq_norm]
    _ ≤ M * t := by
      have hnb := norm_ctrlTrajectory_sub_le x hα le_rfl ht0
      rwa [ctrlTrajectory_zero, sub_zero, abs_of_nonneg ht0] at hnb
    _ ≤ M * (β * (f x - globalMinVal f)) := mul_le_mul_of_nonneg_left ht_le hM.le
    _ = (β * M) * (f x - globalMinVal f) := by ring

/-- Global linear growth `HasGlobalLinearGrowth f C` together with closed nonempty
`globalMinimizers f` implies `IsMinControllable M (C / M) f` for every `M > 0`. -/
theorem HasGlobalLinearGrowth.isMinControllable {C M : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcl : IsClosed (globalMinimizers f)) (hmin : HasMinimizer f) (hM : 0 < M)
    (hF : HasGlobalLinearGrowth f C) : IsMinControllable M (C / M) f := by
  obtain ⟨hC, hlin⟩ := hasGlobalLinearGrowth_iff.1 hF
  refine isMinControllable_iff.2 ⟨div_pos hC hM, fun x ↦ ?_⟩
  obtain ⟨α, hα, ht0, hreach⟩ := exists_ctrl_reach_minimizer_of_isClosed hM hmin hcl x
  refine ⟨α, hα, Metric.infDist x (globalMinimizers f) / M, ht0, ?_, hreach⟩
  have h1 := div_le_div_of_nonneg_right (hlin x) hM.le; rwa [mul_div_right_comm] at h1

/-- Equivalence between `IsMinControllable M β f` and `HasGlobalLinearGrowth f (β * M)` when
`f` is continuous, attains its global minimum, and `M > 0`. -/
theorem isMinControllable_iff_hasGlobalLinearGrowth {M β : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) (hmin : HasMinimizer f) (hM : 0 < M) :
    IsMinControllable M β f ↔ HasGlobalLinearGrowth f (β * M) := by
  refine ⟨fun hE ↦ hE.hasGlobalLinearGrowth hM, fun hF ↦ ?_⟩
  have hE := hF.isMinControllable (isClosed_globalMinimizers hf) hmin hM
  rwa [mul_div_cancel_right₀ β hM.ne'] at hE

/-- Counterexample for local `(F)`: `f(z) = min ‖z‖ 1` on `EuclideanSpace ℝ (Fin 1)` satisfies
`IsNiceObj f 0 1`, `HasMinimizer f`, `IsCompact (globalMinimizers f)`, `HasEnergyGap`, and local
`HasLinearGrowth f 1 1`, yet fails `IsMinControllable M β f`, `HasValuePL lam M K f`, and
`HasShiftedValuePL lam M K f` for all `M > 0`, `β > 0`, and `0 < lam < K`. -/
theorem exists_isNiceObj_hasEnergyGap_hasLinearGrowth_not_controllable_not_valuePL :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (γ : ℝ → ℝ),
      IsNiceObj f 0 1 ∧ HasMinimizer f ∧ IsCompact (globalMinimizers f) ∧
      HasEnergyGap f γ ∧ HasLinearGrowth f 1 1 ∧
      (∀ M > 0, ∀ β > 0, ¬ IsMinControllable M β f) ∧
      ∀ lam > 0, ∀ K > lam, ∀ M > 0,
        ¬ HasValuePL lam M K f ∧ ¬ HasShiftedValuePL lam M K f := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ min ‖z‖ 1
  have hb : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z ↦ ⟨le_min (norm_nonneg z) zero_le_one, min_le_right _ _⟩
  have hf_nice : IsNiceObj f 0 1 := isNiceObj_iff.2 ⟨continuous_norm.min continuous_const, hb,
    le_antisymm (le_globalMinVal fun z ↦ (hb z).1)
      (by simpa [f] using globalMinVal_le ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ (hb z).1⟩ 0)⟩
  have hf_min : globalMinVal f = 0 := hf_nice.low_eq_globalMinVal.symm
  have hM_set : globalMinimizers f = {0} := by
    ext z; rw [mem_globalMinimizers_iff, hf_min, mem_singleton_iff]; dsimp [f]
    exact ⟨fun h ↦ by cases min_choice ‖z‖ 1 with
      | inl h1 => exact norm_eq_zero.1 (h1 ▸ h) | inr h1 => linarith, fun h ↦ by simp [h]⟩
  have hinf : ∀ z, Metric.infDist z (globalMinimizers f) = ‖z‖ := fun z ↦ by
    rw [hM_set, Metric.infDist_singleton, dist_zero_right]
  refine ⟨f, fun δ ↦ min δ 1, hf_nice, hasMinimizer_iff.2 ⟨0, by simp [hM_set]⟩,
    hM_set ▸ isCompact_singleton, ?_, ?_, ?_, ?_⟩
  · rw [hasEnergyGap_iff]; intro δ hδ; refine ⟨lt_min hδ zero_lt_one, fun z hz ↦ ?_⟩
    rw [hinf] at hz; rw [hf_min, sub_zero]; exact min_le_min hz.le le_rfl
  · rw [hasLinearGrowth_iff]; refine ⟨one_pos, one_pos, fun z hz ↦ ?_⟩
    rw [hinf] at hz ⊢; rw [hf_min, sub_zero, one_mul]; exact le_min le_rfl hz
  · intro M hM β hβ hE
    let x : EuclideanSpace ℝ (Fin 1) := (M * β + 2) • EuclideanSpace.single 0 1
    have hx_norm : ‖x‖ = M * β + 2 := norm_fin1_smul_single (by positivity)
    obtain ⟨α, hα, t, ht0, ht_le, hreach⟩ := (isMinControllable_iff.1 hE).2 x
    rw [hM_set, mem_singleton_iff] at hreach
    have ht_ub : t ≤ β := ht_le.trans (mul_le_of_le_one_right hβ.le
      (by rw [hf_min, sub_zero]; exact hf_nice.apply_le x))
    have hnb := norm_ctrlTrajectory_sub_le x hα le_rfl ht0
    rw [ctrlTrajectory_zero, hreach, zero_sub, norm_neg, sub_zero, abs_of_nonneg ht0, hx_norm]
      at hnb
    linarith [mul_le_mul_of_nonneg_left ht_ub hM.le]
  · intro lam hlam K hK M hM
    have hnot : ¬ HasValuePL lam M K f := by
      intro hPL
      obtain ⟨hT_pos, hK_mul, hK_gt_one⟩ := exp_window_const hlam hK
      set T := Real.log (2 * K / (K - lam)) / lam
      let x : EuclideanSpace ℝ (Fin 1) := (M * T + 1) • EuclideanSpace.single 0 1
      have hx_norm : ‖x‖ = M * T + 1 := norm_fin1_smul_single (by positivity)
      have hfx : f x = 1 := by
        dsimp [f]; rw [hx_norm, min_eq_right (by linarith [mul_pos hM hT_pos])]
      have hval_lb := valueFun_ge_of_Ioc_lower_bound (f := f) (x := x) hlam hM.le hT_pos.le
        hf_nice.le_apply (fun α hα ↦ hα.costFunctional_integrableOn hlam hf_nice x)
        fun α hα s hs ↦ le_min (by
          have h1 := norm_sub_ctrlTrajectory_le x hα hs.1.le
          have h2 := mul_le_mul_of_nonneg_left hs.2 hM.le
          rw [hx_norm] at h1; linarith) le_rfl
      have hK_le := mul_le_mul_of_nonneg_left hval_lb (hlam.trans hK).le
      rw [one_mul] at hK_le; linarith [hPL.le_obj x]
    exact ⟨hnot, not_hasShiftedValuePL_of_globalMinVal_zero hf_min hnot⟩

/-! ### Global linear growth implies `(B)` and variational convergence -/

/-- Under `(A1)` (`IsNiceObj`), `(A2)` (`HasMinimizer`), and global `(F)`
(`HasGlobalLinearGrowth f C`), `HasShiftedValuePL lam M K f` holds for any `M > 0` with
`K = ((C / M) * ((1 / 2) * M ^ 2 + (fHigh - fLow)))⁻¹` whenever `0 < lam < K`. -/
theorem hasShiftedValuePL_of_hasGlobalLinearGrowth {lam M C fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f)
    (hF : HasGlobalLinearGrowth f C) (hM : 0 < M) (hlam : 0 < lam)
    (hlam_lt : lam < ((C / M) * ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)))⁻¹) :
    HasShiftedValuePL lam M (((C / M) * ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)))⁻¹) f :=
  hasShiftedValuePL_of_isMinControllable hf hmin
    (hF.isMinControllable (isClosed_globalMinimizers hf.continuous) hmin hM) hlam hlam_lt

/-- Unshifted `HasValuePL` specialization of `hasShiftedValuePL_of_hasGlobalLinearGrowth` when
`fLow ≤ 0`. -/
theorem hasValuePL_of_hasGlobalLinearGrowth_of_nonpos {lam M C fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsNiceObj f fLow fHigh) (hfLow : fLow ≤ 0)
    (hmin : HasMinimizer f) (hF : HasGlobalLinearGrowth f C) (hM : 0 < M) (hlam : 0 < lam)
    (hlam_lt : lam < ((C / M) * ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)))⁻¹) :
    HasValuePL lam M (((C / M) * ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)))⁻¹) f :=
  (hasShiftedValuePL_of_hasGlobalLinearGrowth hf hmin hF hM hlam hlam_lt).to_unshifted
    hf hfLow hM.le

/-- Optimized speed choice `M = √(2 * (fHigh - fLow))` (when `fLow < fHigh`) in
`hasShiftedValuePL_of_hasGlobalLinearGrowth`, yielding the maximal rate
`K = (C * √(2 * (fHigh - fLow)))⁻¹`. -/
theorem hasShiftedValuePL_opt_of_hasGlobalLinearGrowth {lam C fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsNiceObj f fLow fHigh) (hflt : fLow < fHigh)
    (hmin : HasMinimizer f) (hF : HasGlobalLinearGrowth f C) (hlam : 0 < lam)
    (hlam_lt : lam < (C * √(2 * (fHigh - fLow)))⁻¹) :
    HasShiftedValuePL lam (√(2 * (fHigh - fLow))) (C * √(2 * (fHigh - fLow)))⁻¹ f := by
  let M : ℝ := √(2 * (fHigh - fLow))
  have hM : 0 < M := Real.sqrt_pos.2 (by linarith)
  have h2f : (1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow) = M ^ 2 := by
    linarith [Real.sq_sqrt (by linarith : 0 ≤ 2 * (fHigh - fLow))]
  have heq : (C / M) * ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)) = C * M := by
    rw [h2f, sq, ← mul_assoc, div_mul_cancel₀ _ hM.ne']
  simpa only [heq] using
    hasShiftedValuePL_of_hasGlobalLinearGrowth hf hmin hF hM hlam (heq ▸ hlam_lt)

/-- Under `(A1)` (`IsNiceObj`), `(A2)` (`HasMinimizer`), and `(E)` (`IsMinControllable M β f`), the
exponential variational convergence results for optimal, quasi-optimal, and sampled
quasi-optimal trajectories hold. -/
theorem variational_conv_of_isMinControllable {lam M β fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f)
    (hE : IsMinControllable M β f) (hlam : 0 < lam)
    (hlam_lt : lam < (β * ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)))⁻¹) :
    let K := (β * ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)))⁻¹
    HasShiftedValuePL lam M K f ∧
    (∀ {x α}, IsOptimalCtrl lam M f x α → (∀ t ≥ 0,
      0 ≤ shiftedValueFun lam M f (ctrlTrajectory x α t) ∧ shiftedValueFun lam M f
        (ctrlTrajectory x α t) ≤ Real.exp (-(K - lam) * t) * shiftedValueFun lam M f x) ∧
      Tendsto (fun t ↦ lam * valueFun lam M f (ctrlTrajectory x α t)) atTop (𝓝 (globalMinVal f))) ∧
    (∀ {x α η ε₀}, IsQuasiOptCtrl lam M f x α η ε₀ →
      (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal < 1 - lam / K →
      let C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
      let δ := (1 - C_eta) * K - lam
      0 < δ ∧ (∀ t ≥ 0, 0 ≤ shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
        shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
          (1 + C_eta) * Real.exp (-δ * t) * shiftedValueFun lam M f x + ε₀ * (1 + K * δ⁻¹)) ∧
      0 ≤ limsup (fun t ↦ shiftedValueFun lam M f (ctrlTrajectory x α t)) atTop ∧
      limsup (fun t ↦ shiftedValueFun lam M f (ctrlTrajectory x α t)) atTop ≤
        (1 + K * δ⁻¹) * ε₀) ∧
    (∀ {x α τ Δmin Δmax σ}, IsSampledQuasiOptCtrl lam M K f x α τ Δmin Δmax σ →
      (∀ᵐ t ∂volume.restrict (Ici 0), shiftedCostFunctional lam f (ctrlTrajectory x α t)
        (fun r ↦ α (r + t)) ≤ (1 + (σ / 2) * Real.exp (-K * Δmax)) *
          shiftedValueFun lam M f (ctrlTrajectory x α t)) →
      let c := (σ / 2) * Real.exp (-K * Δmax)
      let θ := K - lam - K * c - Real.log (1 + c) / Δmin
      (∀ t ≥ 0, 0 ≤ shiftedValueFun lam M f (ctrlTrajectory x α t) ∧ shiftedValueFun lam M f
        (ctrlTrajectory x α t) ≤ (1 + c) * Real.exp (-θ * t) * shiftedValueFun lam M f x) ∧
      (0 < θ → Tendsto (fun t ↦ lam * valueFun lam M f (ctrlTrajectory x α t)) atTop
        (𝓝 (globalMinVal f)))) := by
  have hB := hasShiftedValuePL_of_isMinControllable hf hmin hE hlam hlam_lt
  exact ⟨hB, fun hopt ↦ shiftedValueFun_le_exp_of_isOptimalCtrl hf hB hopt,
    fun hq hη ↦ shiftedValueFun_le_exp_add_of_isQuasiOptCtrl hf hB hq hη,
    fun hs hae ↦ ⟨shiftedValueFun_le_exp_of_isSampledQuasiOptCtrl_and_ae_quasiOpt hf hB hs hae,
      fun hθ ↦ tendsto_lam_mul_valueFun_of_isSampledQuasiOptCtrl_and_ae_quasiOpt hf hB hs hae hθ⟩⟩

/-- Under `(A1)` (`IsNiceObj`), `(A2)` (`HasMinimizer`), and global `(F)`
(`HasGlobalLinearGrowth f C`), the exponential variational convergence results for optimal,
quasi-optimal, and sampled quasi-optimal trajectories hold. -/
theorem variational_conv_of_hasGlobalLinearGrowth {lam M C fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f)
    (hF : HasGlobalLinearGrowth f C) (hM : 0 < M) (hlam : 0 < lam)
    (hlam_lt : lam < ((C / M) * ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)))⁻¹) :
    let K := ((C / M) * ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)))⁻¹
    HasShiftedValuePL lam M K f ∧
    (∀ {x α}, IsOptimalCtrl lam M f x α → (∀ t ≥ 0,
      0 ≤ shiftedValueFun lam M f (ctrlTrajectory x α t) ∧ shiftedValueFun lam M f
        (ctrlTrajectory x α t) ≤ Real.exp (-(K - lam) * t) * shiftedValueFun lam M f x) ∧
      Tendsto (fun t ↦ lam * valueFun lam M f (ctrlTrajectory x α t)) atTop (𝓝 (globalMinVal f))) ∧
    (∀ {x α η ε₀}, IsQuasiOptCtrl lam M f x α η ε₀ →
      (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal < 1 - lam / K →
      let C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
      let δ := (1 - C_eta) * K - lam
      0 < δ ∧ (∀ t ≥ 0, 0 ≤ shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
        shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
          (1 + C_eta) * Real.exp (-δ * t) * shiftedValueFun lam M f x + ε₀ * (1 + K * δ⁻¹)) ∧
      0 ≤ limsup (fun t ↦ shiftedValueFun lam M f (ctrlTrajectory x α t)) atTop ∧
      limsup (fun t ↦ shiftedValueFun lam M f (ctrlTrajectory x α t)) atTop ≤
        (1 + K * δ⁻¹) * ε₀) ∧
    (∀ {x α τ Δmin Δmax σ}, IsSampledQuasiOptCtrl lam M K f x α τ Δmin Δmax σ →
      (∀ᵐ t ∂volume.restrict (Ici 0), shiftedCostFunctional lam f (ctrlTrajectory x α t)
        (fun r ↦ α (r + t)) ≤ (1 + (σ / 2) * Real.exp (-K * Δmax)) *
          shiftedValueFun lam M f (ctrlTrajectory x α t)) →
      let c := (σ / 2) * Real.exp (-K * Δmax)
      let θ := K - lam - K * c - Real.log (1 + c) / Δmin
      (∀ t ≥ 0, 0 ≤ shiftedValueFun lam M f (ctrlTrajectory x α t) ∧ shiftedValueFun lam M f
        (ctrlTrajectory x α t) ≤ (1 + c) * Real.exp (-θ * t) * shiftedValueFun lam M f x) ∧
      (0 < θ → Tendsto (fun t ↦ lam * valueFun lam M f (ctrlTrajectory x α t)) atTop
        (𝓝 (globalMinVal f)))) :=
  variational_conv_of_isMinControllable hf hmin
    (hF.isMinControllable (isClosed_globalMinimizers hf.continuous) hmin hM) hlam hlam_lt

/-! ### Structural comparison of `(D)` and `(F)` -/

/-- Whenever `globalMinimizers f` is nonempty, closed, and proper (`≠ Set.univ`), local quadratic
growth `HasQuadGrowth` is incompatible with local linear growth `HasLinearGrowth`. -/
theorem not_hasLinearGrowth_of_hasQuadGrowth {f : EuclideanSpace ℝ (Fin n) → ℝ} {r c₁ c₂ : ℝ}
    (hmin : HasMinimizer f) (hcl : IsClosed (globalMinimizers f))
    (hQG : HasQuadGrowth f r c₁ c₂) (hne : globalMinimizers f ≠ Set.univ) (r' C : ℝ) :
    ¬ HasLinearGrowth f r' C := by
  intro hLG
  obtain ⟨hr, hc₁, hc₁₂, hq⟩ := hasQuadGrowth_iff.1 hQG
  obtain ⟨hr', hC, hlin⟩ := hasLinearGrowth_iff.1 hLG
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  obtain ⟨x, hx⟩ : ∃ x, x ∉ globalMinimizers f := by
    by_contra h; push Not at h; exact hne (eq_univ_of_forall h)
  obtain ⟨m, hm, hdist⟩ := exists_mem_dist_eq_infDist (hasMinimizer_iff.1 hmin) hcl x
  let d₀ : ℝ := Metric.infDist x (globalMinimizers f)
  have hd₀_pos : 0 < d₀ := by dsimp [d₀]; rw [← hdist]; exact dist_pos.2 fun hxm ↦ hx (hxm ▸ hm)
  let ρ : ℝ := min (min r r') (min (1 / (C * c₂)) d₀)
  have hρ_pos : 0 < ρ := lt_min (lt_min hr hr') (lt_min (div_pos one_pos (mul_pos hC hc₂)) hd₀_pos)
  let t : ℝ := ρ / d₀
  have ht_pos : 0 < t := div_pos hρ_pos hd₀_pos
  have ht_le_one : t ≤ 1 := (div_le_one hd₀_pos).2 (min_le_right _ _ |>.trans (min_le_right _ _))
  let z : EuclideanSpace ℝ (Fin n) := m + t • (x - m)
  have hzm : dist z m = ρ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
      ← dist_eq_norm x m, hdist]; exact div_mul_cancel₀ ρ hd₀_pos.ne'
  have hxz : dist x z = d₀ - ρ := by
    rw [dist_eq_norm, show x - z = (1 - t) • (x - m) by dsimp [z]; module, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 ht_le_one), ← dist_eq_norm x m, hdist, sub_mul, one_mul,
      div_mul_cancel₀ ρ hd₀_pos.ne']
  have hinf_z : Metric.infDist z (globalMinimizers f) = ρ := by
    refine le_antisymm (hzm ▸ Metric.infDist_le_dist_of_mem hm) ?_
    refine (Metric.le_infDist (hasMinimizer_iff.1 hmin)).2 fun w hw ↦ ?_
    have h1 : d₀ ≤ dist x w := by dsimp [d₀]; exact Metric.infDist_le_dist_of_mem hw
    linarith [dist_triangle x z w]
  have hq_z := (hq z (hinf_z.symm ▸ (min_le_left _ _ |>.trans (min_le_left _ _)))).2
  have hlin_z := hlin z (hinf_z.symm ▸ (min_le_left _ _ |>.trans (min_le_right _ _)))
  rw [hinf_z] at hq_z hlin_z
  have hCρ : C * c₂ * ρ ≤ 1 :=
    (le_div_iff₀' (mul_pos hC hc₂)).1 (min_le_right _ _ |>.trans (min_le_left _ _))
  nlinarith

/-- Periodic witness `f(z) = |Real.sin (z 0)|` on `EuclideanSpace ℝ (Fin 1)`: satisfies `(A1)`,
`(A2)`, global linear growth `(F)` with `C = Real.pi / 2`, and `HasValuePL (1 / 4) 1 (1 / 3) f`,
yet fails quadratic growth `(D)` for every `r, c₁, c₂`. -/
theorem periodicSin_hasLinearGrowth_not_hasQuadGrowth :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ |Real.sin (z 0)|
    IsNiceObj f 0 1 ∧ HasMinimizer f ∧ HasGlobalLinearGrowth f (Real.pi / 2) ∧
    HasValuePL (1 / 4) 1 (1 / 3) f ∧ ∀ r c₁ c₂, ¬ HasQuadGrowth f r c₁ c₂ := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ |Real.sin (z 0)|
  have hf_nice : IsNiceObj f 0 1 := by
    have hb : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z ↦ ⟨abs_nonneg _, Real.abs_sin_le_one (z 0)⟩
    exact isNiceObj_iff.2 ⟨by fun_prop, hb, le_antisymm (le_globalMinVal fun z ↦ (hb z).1)
      (by simpa [f] using globalMinVal_le ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ (hb z).1⟩ 0)⟩
  have hf_min : globalMinVal f = 0 := hf_nice.low_eq_globalMinVal.symm
  have hmin : HasMinimizer f :=
    hasMinimizer_iff.2 ⟨0, mem_globalMinimizers_iff.2 (by simp [f, hf_min])⟩
  have hF : HasGlobalLinearGrowth f (Real.pi / 2) := by
    rw [hasGlobalLinearGrowth_iff]; refine ⟨half_pos Real.pi_pos, fun z ↦ ?_⟩
    obtain ⟨zStar, hsin0, hdist_le⟩ := periodic_sin_nearest_zero z
    have hzStar_mem : zStar ∈ globalMinimizers f := by
      rw [mem_globalMinimizers_iff, hf_min]; simp [f, hsin0]
    exact (Metric.infDist_le_dist_of_mem hzStar_mem).trans
      (by simpa [f, hf_min, sub_zero] using hdist_le)
  have hPL : HasValuePL (1 / 4) 1 (1 / 3) f := by
    have hpos : 0 < (Real.pi / 2 / 1) * ((1 / 2 : ℝ) * 1 ^ 2 + (1 - 0)) := by
      have := Real.pi_pos; positivity
    have hK_lt : (1 / 3 : ℝ) < ((Real.pi / 2 / 1) * ((1 / 2 : ℝ) * 1 ^ 2 + (1 - 0)))⁻¹ :=
      (lt_inv_comm₀ (by norm_num) hpos).2 (by linarith [pi_lt_four])
    have hPL_raw := hasValuePL_of_hasGlobalLinearGrowth_of_nonpos (M := 1) (lam := 1 / 4)
      hf_nice le_rfl hmin hF one_pos (by norm_num) (by linarith)
    rw [hasValuePL_iff] at hPL_raw ⊢
    refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
    have hv_nn : 0 ≤ valueFun (1 / 4) 1 f x := by
      simpa [zero_div] using le_valueFun (M := 1) (by norm_num) zero_le_one hf_nice x
    exact (mul_le_mul_of_nonneg_right hK_lt.le hv_nn).trans (hPL_raw.2.2 x)
  have hne : globalMinimizers f ≠ Set.univ := by
    intro huniv
    have hm : ((Real.pi / 2) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ∈
        globalMinimizers f := huniv ▸ mem_univ _
    rw [mem_globalMinimizers_iff, hf_min] at hm
    simp [f, Real.sin_pi_div_two] at hm
  exact ⟨hf_nice, hmin, hF, hPL, fun r c₁ c₂ hQG ↦
    not_hasLinearGrowth_of_hasQuadGrowth hmin (isClosed_globalMinimizers hf_nice.continuous) hQG
      hne 1 (Real.pi / 2) (hF.hasLinearGrowth one_pos)⟩

end Papers.arxiv_2511_11122
end
