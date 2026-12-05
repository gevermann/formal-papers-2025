module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio Diaz, Jesus Ildefonso Diaz, "A
   bang-bang optimal control for a nonlinear system modeling the Gate Control Theory of Pain",
   arXiv:2501.14821, https://arxiv.org/abs/2501.14821. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_14821/README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2501_14821.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gate Control Theory of Pain: Stationary States and Local Exponential Stability

This module formalizes Section 3 (`eq:Ve`, `eq:Veinfinito`, `theo:phaseplain`, the Routh–Hurwitz
and Poincaré–Lyapunov stability theorem, the asymptotic exponential decay remark, and convergence
under time-dependent frequencies `x_s^v(t) → x_s`) of Gregorio Díaz and Jesús Ildefonso Díaz, *"A
bang-bang optimal control for a nonlinear system modeling the Gate Control Theory of Pain"*
(`arXiv:2501.14821`), in Lean under standard Lean axioms.

## Main declarations

* `statVE`, `gateTrajectory_zero_const`, `tendsto_gateTrajectory_zero_of_tendsto`: explicit
  closed-form excitatory trajectory under constant short-fiber frequency `x_s` and asymptotic
  limit `V_E(∞) = V_{E0} + g_{sE}(x_s)` for convergent controls.
* `continuous_responseE`, `continuous_responseI`, `continuous_responseT`, `statEquilibriumMap`,
  `strictMono_statEquilibriumMap`, `existsUnique_statVT`, `statVT`, `statVI`, `statState`,
  `gateField_statState_eq_zero`, `eq_statState_of_gateField_eq_zero`, `existsUnique_statState`:
  existence and uniqueness of the stationary state `V(∞) = (V_E(∞), V_I(∞), V_T(∞))`.
* `statVT_ge_threshold_iff`, `statVI_ge_threshold_iff`, `statState_ge_threshold`: exact threshold
  equivalences and sufficient conditions for `V_{uk} ≤ V_k(∞)`.
* `hasDerivAt_responseE_of_ne`, `hasDerivAt_responseI_of_ne`, `hasDerivAt_responseT_of_ne`,
  `gateJacobianMatrix`, `charpoly_gateJacobianMatrix`, `isHurwitzStable_gateJacobianMatrix`,
  `gateJacobianCLM`, `isHurwitzStable_gateJacobianCLM`, `hasFDerivAt_gateField`,
  `exists_ball_localExpDecay_statState`, `exists_localExpDecay_statState`,
  `exists_ball_localExpDecay_gateTrajectory_statState`,
  `exists_localExpDecay_gateTrajectory_statState`: Jacobian factorization, cubic Routh–Hurwitz
  stability, and Poincaré–Lyapunov local exponential stability of `V(∞)` away from firing
  thresholds.
* `exists_ball_tendsto_statState_of_tendsto_control`,
  `exists_ball_tendsto_gateTrajectory_statState_of_tendsto_control`: 3D local ball invariance
  and convergence `V(t) → statState p xs_lim` for convergent time-dependent inputs `x_s^v(t) →
  xs_lim` away from firing thresholds.

## Source correspondence

* Section 3 (`eq:Ve`, `eq:Veinfinito`, lines 326–340):
  `statVE`, `gateTrajectory_zero_const`, `tendsto_gateTrajectory_zero_of_tendsto`.
* Theorem 2 (`theo:phaseplain`, lines 351–390):
  `statEquilibriumMap`, `strictMono_statEquilibriumMap`, `existsUnique_statVT`, `statVT`,
  `statVI`, `statState`, `gateField_statState_eq_zero`, `eq_statState_of_gateField_eq_zero`,
  `existsUnique_statState`, `statVT_ge_threshold_iff`, `statVI_ge_threshold_iff`,
  `statState_ge_threshold`.
* Theorem 3 (`\cite{BS}`, lines 402–428) and Remark on asymptotic exponential decay
  (lines 429–434):
  `hasDerivAt_responseE_of_ne`, `hasDerivAt_responseI_of_ne`, `hasDerivAt_responseT_of_ne`,
  `gateJacobianMatrix`, `charpoly_gateJacobianMatrix`, `isHurwitzStable_gateJacobianMatrix`,
  `gateJacobianCLM`, `isHurwitzStable_gateJacobianCLM`, `hasFDerivAt_gateField`,
  `exists_ball_localExpDecay_statState`, `exists_localExpDecay_statState`,
  `exists_ball_localExpDecay_gateTrajectory_statState`,
  `exists_localExpDecay_gateTrajectory_statState`.
* Variable-frequency stationary-state remark (`eq:xsvariableinfinito`, lines 723–725):
  `exists_ball_tendsto_statState_of_tendsto_control`,
  `exists_ball_tendsto_gateTrajectory_statState_of_tendsto_control`.

## Formalization Notes

See `Papers/arxiv_2501_14821/README.md` for threshold inequalities (`statState_ge_threshold`),
threshold-avoidance hypotheses (`statState p xs k ≠ p.vu_k`) and `LipschitzWith` trajectory
regularity in Theorem 3, and the `∃ α > 0` exponential decay rate vs the literal sign and
defective Jordan-block failure in lines 429–434.
-/

public section

open Filter Function MeasureTheory Polynomial Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2501_14821

/-! ### 1. Constant-frequency excitatory trajectory and asymptotic limit -/

section ExcitatoryLimit

/-- Stationary excitatory potential `V_E(∞) = V_{E0} + g_{sE}(x_s)` associated with a constant
short-fiber firing frequency `x_s`. -/
@[expose] def statVE (p : GateControlSystem) (xs : ℝ) : ℝ :=
  p.vE0 + p.gSE xs

/-- Definitional unfolding of `statVE`. -/
theorem statVE_def (p : GateControlSystem) (xs : ℝ) :
    statVE p xs = p.vE0 + p.gSE xs := rfl

/-- Evaluation formula for `statVE`. -/
@[simp, grind =]
theorem statVE_apply (p : GateControlSystem) (xs : ℝ) :
    statVE p xs = p.vE0 + p.gSE xs := rfl

/-- Explicit closed-form trajectory of the excitatory potential `V_E(t)` under a constant
short-fiber frequency `x_s`. -/
theorem gateTrajectory_zero_const (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    {tf : ℝ} (htf : 0 ≤ tf) (xs : ℝ)
    (hxs_m : AEStronglyMeasurable (fun _ : ℝ ↦ xs) (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ (fun _ : ℝ ↦ xs) t)
    (v₀ : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    gateTrajectory p hE hI hT htf (fun _ ↦ xs) hxs_m hxs_nn v₀ t 0 =
      (v₀ 0 - statVE p xs) * Real.exp (-t / p.tauE) + statVE p xs := by
  let proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let V := gateTrajectory p hE hI hT htf (fun _ ↦ xs) hxs_m hxs_nn v₀
  have hVE_ac : AbsolutelyContinuousOnInterval (fun s ↦ V s 0) 0 tf :=
    proj.lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_gateTrajectory p hE hI hT htf (fun _ ↦ xs) hxs_m hxs_nn v₀)
  have hVE_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 tf),
      HasDerivAt (fun r ↦ V r 0) ((-(V s 0 - p.vE0) + p.gSE xs) / p.tauE) s := by
    filter_upwards [ae_hasDerivAt_gateTrajectory p hE hI hT htf (fun _ ↦ xs) hxs_m hxs_nn v₀]
      with s hs
    have hd : HasDerivAt (fun r ↦ V r 0) (proj (gateField p xs (V s))) s :=
      proj.hasFDerivAt.comp_hasDerivAt s hs
    have hval : proj (gateField p xs (V s)) = (-(V s 0 - p.vE0) + p.gSE xs) / p.tauE :=
      gateField_zero p xs (V s)
    rwa [hval] at hd
  have hsol := eq_const_excitatory_of_deriv hp.tauE_pos htf hVE_ac hVE_deriv t ht
  have hV0 : V 0 0 = v₀ 0 := by
    dsimp only [V]
    rw [gateTrajectory_zero p hE hI hT htf (fun _ ↦ xs) hxs_m hxs_nn v₀]
  simpa only [V, hV0, statVE_apply] using hsol

/-- Asymptotic convergence `V_E(t) → V_{E0} + g_{sE}(x_s)` as `t → ∞` for any global Carathéodory
solution whose nonnegative short-fiber control `x_s(t)` converges to `x_s`. -/
theorem tendsto_gateTrajectory_zero_of_tendsto (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {V : ℝ → EuclideanSpace ℝ (Fin 3)}
    {xs : ℝ → ℝ} {xs_lim : ℝ}
    (hxs_m : ∀ tf ≥ 0, AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
    (hxs_nn : ∀ t ≥ 0, 0 ≤ xs t) (hxs_lim : Tendsto xs atTop (𝓝 xs_lim))
    (hV_ac : ∀ tf ≥ 0, AbsolutelyContinuousOnInterval V 0 tf)
    (hV_deriv : ∀ tf ≥ 0, ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt V (gateField p (xs t) (V t)) t) :
    Tendsto (fun t ↦ V t 0) atTop (𝓝 (statVE p xs_lim)) := by
  let proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  have hVE_ac : ∀ tf ≥ 0, AbsolutelyContinuousOnInterval (fun t ↦ V t 0) 0 tf := fun tf htf ↦
    proj.lipschitzWith.comp_absolutelyContinuousOnInterval (hV_ac tf htf)
  have hVE_deriv : ∀ tf ≥ 0, ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt (fun r ↦ V r 0) ((-(V t 0 - p.vE0) + p.gSE (xs t)) / p.tauE) t := by
    intro tf htf
    filter_upwards [hV_deriv tf htf] with t ht
    have hd : HasDerivAt (fun r ↦ V r 0) (proj (gateField p (xs t) (V t))) t :=
      proj.hasFDerivAt.comp_hasDerivAt t ht
    have hval : proj (gateField p (xs t) (V t)) = (-(V t 0 - p.vE0) + p.gSE (xs t)) / p.tauE :=
      gateField_zero p (xs t) (V t)
    rwa [hval] at hd
  have hxs_int : ∀ tf ≥ 0, IntegrableOn (fun t ↦ p.gSE (xs t)) (Icc 0 tf) := by
    intro tf htf
    obtain ⟨MSE, _, hMSE⟩ := hp.gSE_adm.exists_nonneg_bound
    have hgSE_cont : Continuous (fun x ↦ p.gSE (max x 0)) :=
      hp.gSE_adm.contDiffOn.continuousOn.comp_continuous (by fun_prop) (fun x ↦ le_max_right x 0)
    have hmeas : AEStronglyMeasurable (fun t ↦ p.gSE (xs t)) (volume.restrict (Icc 0 tf)) := by
      refine (hgSE_cont.comp_aestronglyMeasurable (hxs_m tf htf)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [max_eq_left (hxs_nn t ht.1)]
    refine (integrableOn_const (C := MSE) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hp.gSE_adm.nonneg _ (hxs_nn t ht.1))]
    exact hMSE _ (hxs_nn t ht.1)
  simpa only [statVE_apply] using
    tendsto_excitatory_of_tendsto_control p hxs_nn hxs_lim hVE_ac hxs_int hVE_deriv

end ExcitatoryLimit

/-! ### 2. Stationary equilibrium existence, uniqueness, and threshold conditions -/

section StationaryEquilibrium

/-- Global continuity of the composite excitatory-to-T response `G_E`. -/
theorem continuous_responseE (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    Continuous (responseE p) := by
  have hcomp : Continuous (fun v ↦ p.gET (p.fE v)) :=
    hp.gET_adm.contDiffOn.continuousOn.comp_continuous hp.fE_adm.continuous hp.fE_adm.nonneg
  simpa only [funext (responseE_apply p)] using hcomp

/-- Global continuity of the composite inhibitory-to-T response `G_I`. -/
theorem continuous_responseI (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    Continuous (responseI p) := by
  have hcomp : Continuous (fun v ↦ p.gIT (p.fI v)) :=
    hp.gIT_adm.contDiffOn.continuousOn.comp_continuous hp.fI_adm.continuous hp.fI_adm.nonneg
  simpa only [funext (responseI_apply p)] using hcomp

/-- Global continuity of the composite T-to-inhibitory response `G_T`. -/
theorem continuous_responseT (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    Continuous (responseT p) := by
  have hcomp : Continuous (fun v ↦ p.gDI (p.varphi (p.fT v))) :=
    hp.gDI_adm.contDiffOn.continuousOn.comp_continuous
      (hp.varphi_adm.contDiff.continuous.comp hp.fT_adm.continuous)
      (fun v ↦ hp.varphi_adm.nonneg_of_nonneg (hp.fT_adm.nonneg v))
  simpa only [funext (responseT_apply p)] using hcomp

/-- Scalar equilibrium map `v_T ↦ v_T + G_I(C_I + G_T(v_T))` characterizing the stationary
T-cell potential. -/
@[expose] def statEquilibriumMap (p : GateControlSystem) (_xs vT : ℝ) : ℝ :=
  vT + responseI p (constCI p + responseT p vT)

/-- Definitional unfolding of `statEquilibriumMap`. -/
theorem statEquilibriumMap_def (p : GateControlSystem) (xs vT : ℝ) :
    statEquilibriumMap p xs vT = vT + responseI p (constCI p + responseT p vT) := rfl

/-- Evaluation formula for `statEquilibriumMap`. -/
@[simp, grind =]
theorem statEquilibriumMap_apply (p : GateControlSystem) (xs vT : ℝ) :
    statEquilibriumMap p xs vT = vT + responseI p (constCI p + responseT p vT) := rfl

/-- Strict monotonicity of `statEquilibriumMap p xs` on `ℝ`. -/
theorem strictMono_statEquilibriumMap (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (xs : ℝ) : StrictMono (statEquilibriumMap p xs) := by
  intro v₁ v₂ hv
  simp only [statEquilibriumMap_apply]
  have hT : responseT p v₁ ≤ responseT p v₂ := monotone_responseT p hv.le
  have hI : responseI p (constCI p + responseT p v₁) ≤
      responseI p (constCI p + responseT p v₂) :=
    monotone_responseI p (add_le_add_right hT (constCI p))
  exact add_lt_add_of_lt_of_le hv hI

/-- Existence and uniqueness of the stationary T-cell potential solving
`v_T + G_I(C_I + G_T(v_T)) = C_T(x_s) + G_E(V_E(∞))`. -/
theorem existsUnique_statVT (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (xs : ℝ) :
    ∃! vT : ℝ, statEquilibriumMap p xs vT = constCT p xs + responseE p (statVE p xs) := by
  let target : ℝ := constCT p xs + responseE p (statVE p xs)
  obtain ⟨MI, hMI_nn, hMI⟩ := exists_nonneg_bound_responseI p
  let a : ℝ := target - MI - 1
  let b : ℝ := target + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hcont : ContinuousOn (statEquilibriumMap p xs) (Icc a b) :=
    (continuous_id.add ((continuous_responseI p).comp
      (continuous_const.add (continuous_responseT p)))).continuousOn
  have ha_le : statEquilibriumMap p xs a ≤ target := by
    rw [statEquilibriumMap_apply]
    have h1 := hMI (constCI p + responseT p a)
    dsimp [a, target] at *
    linarith
  have hb_ge : target ≤ statEquilibriumMap p xs b := by
    rw [statEquilibriumMap_apply]
    have h1 := responseI_nonneg p (constCI p + responseT p b)
    dsimp [b, target] at *
    linarith
  obtain ⟨vT, _, hvT⟩ := intermediate_value_Icc hab hcont ⟨ha_le, hb_ge⟩
  exact ⟨vT, hvT, fun w hw ↦ (strictMono_statEquilibriumMap p xs).injective (hw.trans hvT.symm)⟩

/-- Unique stationary T-cell potential `V_T(∞)` for constant short-fiber frequency `x_s`. -/
@[expose] noncomputable def statVT (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (xs : ℝ) : ℝ :=
  Classical.choose (existsUnique_statVT p xs).exists

/-- Definitional unfolding of `statVT`. -/
theorem statVT_def (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (xs : ℝ) :
    statVT p xs = Classical.choose (existsUnique_statVT p xs).exists := rfl

/-- Defining scalar equilibrium identity satisfied by `statVT p xs`. -/
theorem statVT_spec (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (xs : ℝ) :
    statEquilibriumMap p xs (statVT p xs) = constCT p xs + responseE p (statVE p xs) :=
  Classical.choose_spec (existsUnique_statVT p xs).exists

/-- Expanded scalar equilibrium identity satisfied by `statVT p xs`. -/
theorem statVT_add_responseI (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (xs : ℝ) :
    statVT p xs + responseI p (constCI p + responseT p (statVT p xs)) =
      constCT p xs + responseE p (statVE p xs) := by
  simpa only [statEquilibriumMap_apply] using statVT_spec p xs

/-- Unique stationary inhibitory SG potential `V_I(∞) = C_I + G_T(V_T(∞))`. -/
@[expose] noncomputable def statVI (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (xs : ℝ) : ℝ :=
  constCI p + responseT p (statVT p xs)

/-- Definitional unfolding of `statVI`. -/
theorem statVI_def (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (xs : ℝ) :
    statVI p xs = constCI p + responseT p (statVT p xs) := rfl

/-- Evaluation formula for `statVI`. -/
@[simp, grind =]
theorem statVI_apply (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (xs : ℝ) :
    statVI p xs = constCI p + responseT p (statVT p xs) := rfl

/-- Unique stationary state vector `V(∞) = (V_E(∞), V_I(∞), V_T(∞))` in
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def statState (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (xs : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![statVE p xs, statVI p xs, statVT p xs]

/-- Definitional unfolding of `statState`. -/
theorem statState_def (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (xs : ℝ) :
    statState p xs = WithLp.toLp 2 ![statVE p xs, statVI p xs, statVT p xs] := rfl

/-- Excitatory coordinate `0` of `statState p xs`. -/
@[simp, grind =]
theorem statState_zero (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (xs : ℝ) :
    statState p xs 0 = statVE p xs := rfl

/-- Inhibitory coordinate `1` of `statState p xs`. -/
@[simp, grind =]
theorem statState_one (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (xs : ℝ) :
    statState p xs 1 = statVI p xs := rfl

/-- T-cell coordinate `2` of `statState p xs`. -/
@[simp, grind =]
theorem statState_two (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (xs : ℝ) :
    statState p xs 2 = statVT p xs := rfl

/-- The vector field `gateField p xs` vanishes at `statState p xs`. -/
theorem gateField_statState_eq_zero (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (xs : ℝ) : gateField p xs (statState p xs) = 0 := by
  ext i
  fin_cases i
  · change gateField p xs (statState p xs) 0 = 0
    rw [gateField_zero, statState_zero, statVE_apply]
    ring
  · change gateField p xs (statState p xs) 1 = 0
    rw [gateField_one_eq_constCI, statState_one, statState_two, statVI_apply]
    ring
  · change gateField p xs (statState p xs) 2 = 0
    rw [gateField_two_eq_constCT, statState_zero, statState_one, statState_two, statVI_apply]
    have hspec := statVT_add_responseI p xs
    rw [show constCT p xs - statVT p xs + responseE p (statVE p xs) -
      responseI p (constCI p + responseT p (statVT p xs)) = 0 by linarith, zero_div]

/-- Any equilibrium of `gateField p xs` equals `statState p xs`. -/
theorem eq_statState_of_gateField_eq_zero (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {xs : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hv : gateField p xs v = 0) :
    v = statState p xs := by
  have hv0 : v 0 = statVE p xs := by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hv
    rw [PiLp.zero_apply, gateField_zero, div_eq_zero_iff] at h0
    rcases h0 with hnum | htau
    · rw [statVE_apply]; linarith
    · exact absurd htau hp.tauE_pos.ne'
  have hv1 : v 1 = constCI p + responseT p (v 2) := by
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hv
    rw [PiLp.zero_apply, gateField_one_eq_constCI, div_eq_zero_iff] at h1
    rcases h1 with hnum | htau
    · linarith
    · exact absurd htau hp.tauI_pos.ne'
  have hv2 : v 2 = statVT p xs := by
    have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hv
    rw [PiLp.zero_apply, gateField_two_eq_constCT, div_eq_zero_iff] at h2
    rcases h2 with hnum | htau
    · have heq : statEquilibriumMap p xs (v 2) = statEquilibriumMap p xs (statVT p xs) := by
        rw [statEquilibriumMap_apply, ← hv1, statVT_spec, ← hv0]
        linarith
      exact (strictMono_statEquilibriumMap p xs).injective heq
    · exact absurd htau hp.tauT_pos.ne'
  have hv1' : v 1 = statVI p xs := by rw [hv1, hv2, statVI_apply]
  ext i
  fin_cases i
  · exact hv0
  · exact hv1'
  · exact hv2

/-- Existence and uniqueness of the stationary state `V(∞)` of `gateField p xs`. -/
theorem existsUnique_statState (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (xs : ℝ) :
    ∃! v : EuclideanSpace ℝ (Fin 3), gateField p xs v = 0 :=
  ⟨statState p xs, gateField_statState_eq_zero p xs,
    fun _ hv ↦ eq_statState_of_gateField_eq_zero p hv⟩

/-- Necessary and sufficient condition for the stationary T-cell potential `V_T(∞)` to meet or
exceed the firing threshold `V_{uT}`. -/
theorem statVT_ge_threshold_iff (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (xs : ℝ) :
    p.vuT ≤ statVT p xs ↔
      p.vuT + responseI p (constCI p + responseT p p.vuT) ≤
        constCT p xs + responseE p (statVE p xs) := by
  have hmono := (strictMono_statEquilibriumMap p xs).le_iff_le (a := p.vuT) (b := statVT p xs)
  simpa only [statEquilibriumMap_apply, statVT_add_responseI] using hmono.symm

/-- Necessary and sufficient condition for the stationary inhibitory potential `V_I(∞)` to meet
or exceed the firing threshold `V_{uI}`. -/
theorem statVI_ge_threshold_iff (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (xs : ℝ) :
    p.vuI ≤ statVI p xs ↔ p.vuI ≤ constCI p + responseT p (statVT p xs) := by
  rw [statVI_apply]

/-- Sufficient threshold conditions ensuring `V_{uk} ≤ V_k(∞)` for all three components
`k ∈ {E, I, T}`. -/
theorem statState_ge_threshold (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (xs : ℝ)
    (hE : p.vuE ≤ p.vE0 + p.gSE xs)
    (hI : p.vuI ≤ constCI p + responseT p p.vuT)
    (hT : p.vuT + responseI p (constCI p + responseT p p.vuT) ≤
      constCT p xs + responseE p (statVE p xs)) :
    p.vuE ≤ statState p xs 0 ∧ p.vuI ≤ statState p xs 1 ∧ p.vuT ≤ statState p xs 2 := by
  have hVT : p.vuT ≤ statVT p xs := (statVT_ge_threshold_iff p xs).mpr hT
  have hVI : p.vuI ≤ statVI p xs := by
    rw [statVI_apply]
    exact hI.trans (add_le_add_right (monotone_responseT p hVT) (constCI p))
  exact ⟨by simpa only [statState_zero, statVE_apply] using hE,
    by simpa only [statState_one] using hVI,
    by simpa only [statState_two] using hVT⟩

end StationaryEquilibrium

/-! ### 3. Linearization, Routh–Hurwitz stability, and local exponential decay -/

section LinearizationAndStability

private lemma deriv_nonneg_of_hasDerivAt_of_gt {f : ℝ → ℝ} {d v : ℝ}
    (hd : HasDerivAt f d v) (hmono : ∀ y, v < y → f v ≤ f y) : 0 ≤ d := by
  have htend := hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Set.Ioi v))
  have hne : (𝓝[Ioi v \ {v}] v).NeBot := by
    rw [Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl)]
    exact nhdsGT_neBot v
  refine ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun y hy ↦ ?_))
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmono y hy.1)) (sub_pos.mpr hy.1).le

private lemma hasDerivAt_firingRate_of_gt {f : ℝ → ℝ} {vu v : ℝ}
    [hf : IsAdmissibleFiringRate f vu] (hv : vu < v) :
    HasDerivAt f (deriv f v) v ∧ 0 ≤ deriv f v := by
  have hdiff : DifferentiableAt ℝ f v :=
    (hf.contDiffOn.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hv)
  have hd : HasDerivAt f (deriv f v) v := hdiff.hasDerivAt
  exact ⟨hd, deriv_nonneg_of_hasDerivAt_of_gt hd fun y hy ↦ hf.monotone hy.le⟩

private lemma hasDerivAt_synapticGain_of_pos {g : ℝ → ℝ} {x : ℝ}
    [hg : IsAdmissibleSynapticGain g] (hx : 0 < x) :
    HasDerivAt g (deriv g x) x ∧ 0 ≤ deriv g x := by
  have hdiff : DifferentiableAt ℝ g x :=
    ((hg.contDiffOn.mono Ioi_subset_Ici_self).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds hx)
  have hd : HasDerivAt g (deriv g x) x := hdiff.hasDerivAt
  exact ⟨hd, deriv_nonneg_of_hasDerivAt_of_gt hd fun y hy ↦
    hg.monotoneOn hx.le (hx.le.trans hy.le) hy.le⟩

private lemma hasDerivAt_gain_comp_firingRate_of_ne {g f : ℝ → ℝ} {vu v : ℝ}
    [hg : IsAdmissibleSynapticGain g] [hf : IsAdmissibleFiringRate f vu] (hv : v ≠ vu) :
    HasDerivAt (fun x ↦ g (f x)) (deriv (fun x ↦ g (f x)) v) v ∧
      0 ≤ deriv (fun x ↦ g (f x)) v := by
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · have hev : (fun x ↦ g (f x)) =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx
      rw [hf.zero_of_le (le_of_lt hx), hg.zero_at_zero]
    have hd : HasDerivAt (fun x ↦ g (f x)) 0 v :=
      (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq hev
    rw [hd.deriv]
    exact ⟨hd, le_rfl⟩
  · obtain ⟨hf_d, hf_nn⟩ := hasDerivAt_firingRate_of_gt (hf := hf) hgt
    obtain ⟨hg_d, hg_nn⟩ := hasDerivAt_synapticGain_of_pos (hg := hg) (hf.pos_of_gt hgt)
    have hd : HasDerivAt (fun x ↦ g (f x)) (deriv g (f v) * deriv f v) v := hg_d.comp v hf_d
    rw [hd.deriv]
    exact ⟨hd, mul_nonneg hg_nn hf_nn⟩

/-- Differentiability and nonnegativity of the derivative of `responseE p` away from `p.vuE`. -/
theorem hasDerivAt_responseE_of_ne (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {v : ℝ} (hv : v ≠ p.vuE) :
    HasDerivAt (responseE p) (deriv (responseE p) v) v ∧ 0 ≤ deriv (responseE p) v := by
  rw [show responseE p = fun x ↦ p.gET (p.fE x) from funext (responseE_apply p)]
  exact hasDerivAt_gain_comp_firingRate_of_ne (g := p.gET) (f := p.fE) hv

/-- Differentiability and nonnegativity of the derivative of `responseI p` away from `p.vuI`. -/
theorem hasDerivAt_responseI_of_ne (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {v : ℝ} (hv : v ≠ p.vuI) :
    HasDerivAt (responseI p) (deriv (responseI p) v) v ∧ 0 ≤ deriv (responseI p) v := by
  rw [show responseI p = fun x ↦ p.gIT (p.fI x) from funext (responseI_apply p)]
  exact hasDerivAt_gain_comp_firingRate_of_ne (g := p.gIT) (f := p.fI) hv

/-- Differentiability and nonnegativity of the derivative of `responseT p` away from `p.vuT`. -/
theorem hasDerivAt_responseT_of_ne (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {v : ℝ} (hv : v ≠ p.vuT) :
    HasDerivAt (responseT p) (deriv (responseT p) v) v ∧ 0 ≤ deriv (responseT p) v := by
  rw [show responseT p = fun x ↦ p.gDI (p.varphi (p.fT x)) from funext (responseT_apply p)]
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · have hev : (fun x ↦ p.gDI (p.varphi (p.fT x))) =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx
      rw [hp.fT_adm.zero_of_le (le_of_lt hx), hp.varphi_adm.zero_at_zero, hp.gDI_adm.zero_at_zero]
    have hd : HasDerivAt (fun x ↦ p.gDI (p.varphi (p.fT x))) 0 v :=
      (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq hev
    rw [hd.deriv]
    exact ⟨hd, le_rfl⟩
  · obtain ⟨hf_d, hf_nn⟩ := hasDerivAt_firingRate_of_gt (hf := hp.fT_adm) hgt
    have hφ_d : HasDerivAt p.varphi (deriv p.varphi (p.fT v)) (p.fT v) :=
      (hp.varphi_adm.contDiff.differentiable one_ne_zero (p.fT v)).hasDerivAt
    have hφ_nn : 0 ≤ deriv p.varphi (p.fT v) :=
      deriv_nonneg_of_hasDerivAt_of_gt hφ_d fun y hy ↦ hp.varphi_adm.strictMono.monotone hy.le
    obtain ⟨hg_d, hg_nn⟩ := hasDerivAt_synapticGain_of_pos (hg := hp.gDI_adm)
      (hp.varphi_adm.pos_of_pos (hp.fT_adm.pos_of_gt hgt))
    have hd : HasDerivAt (fun x ↦ p.gDI (p.varphi (p.fT x)))
        (deriv p.gDI (p.varphi (p.fT v)) * (deriv p.varphi (p.fT v) * deriv p.fT v)) v :=
      hg_d.comp v (hφ_d.comp v hf_d)
    rw [hd.deriv]
    exact ⟨hd, mul_nonneg hg_nn (mul_nonneg hφ_nn hf_nn)⟩

/-- Jacobian matrix of `gateField p xs` with response derivatives `(dE, dI, dT)`. -/
@[expose] noncomputable def gateJacobianMatrix (p : GateControlSystem) (dE dI dT : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ![ ![-1 / p.tauE, 0, 0],
     ![0, -1 / p.tauI, dT / p.tauI],
     ![dE / p.tauT, -dI / p.tauT, -1 / p.tauT] ]

/-- Definitional unfolding of `gateJacobianMatrix`. -/
theorem gateJacobianMatrix_def (p : GateControlSystem) (dE dI dT : ℝ) :
    gateJacobianMatrix p dE dI dT =
      ![ ![-1 / p.tauE, 0, 0],
         ![0, -1 / p.tauI, dT / p.tauI],
         ![dE / p.tauT, -dI / p.tauT, -1 / p.tauT] ] := rfl

/-- Evaluation formula for `gateJacobianMatrix`. -/
@[simp, grind =]
theorem gateJacobianMatrix_apply (p : GateControlSystem) (dE dI dT : ℝ) :
    gateJacobianMatrix p dE dI dT =
      ![ ![-1 / p.tauE, 0, 0],
         ![0, -1 / p.tauI, dT / p.tauI],
         ![dE / p.tauT, -dI / p.tauT, -1 / p.tauT] ] := rfl

private lemma gateJacobianMatrix_block_det (p : GateControlSystem) (dI dT : ℝ) :
    (-1 / p.tauI) * (-1 / p.tauT) - (dT / p.tauI) * (-dI / p.tauT) =
      (1 + dI * dT) / (p.tauI * p.tauT) := by
  rw [div_mul_div_comm, div_mul_div_comm, sub_eq_add_neg, ← neg_div, ← add_div]
  congr 1
  ring

/-- Explicit factored characteristic polynomial of `gateJacobianMatrix p dE dI dT`. -/
theorem charpoly_gateJacobianMatrix (p : GateControlSystem) (dE dI dT : ℝ) :
    (gateJacobianMatrix p dE dI dT).charpoly =
      (X + C (1 / p.tauE)) *
        (X ^ 2 + C (1 / p.tauI + 1 / p.tauT) * X +
          C ((1 + dI * dT) / (p.tauI * p.tauT))) := by
  set M := gateJacobianMatrix p dE dI dT
  have h00 : M 0 0 = -1 / p.tauE := rfl
  have h01 : M 0 1 = 0 := rfl
  have h02 : M 0 2 = 0 := rfl
  have h10 : M 1 0 = 0 := rfl
  have h11 : M 1 1 = -1 / p.tauI := rfl
  have h12 : M 1 2 = dT / p.tauI := rfl
  have h20 : M 2 0 = dE / p.tauT := rfl
  have h21 : M 2 1 = -dI / p.tauT := rfl
  have h22 : M 2 2 = -1 / p.tauT := rfl
  rw [Matrix.charpoly_fin_three_eq M, Matrix.trace_fin_three M, Matrix.det_fin_three M,
    h00, h01, h02, h10, h11, h12, h20, h21, h22]
  have hblk := gateJacobianMatrix_block_det p dI dT
  have hminor :
      ((-1 / p.tauE) * (-1 / p.tauI) - 0 * 0) +
        ((-1 / p.tauE) * (-1 / p.tauT) - 0 * (dE / p.tauT)) +
        ((-1 / p.tauI) * (-1 / p.tauT) - (dT / p.tauI) * (-dI / p.tauT)) =
      (1 / p.tauE) * (1 / p.tauI + 1 / p.tauT) + (1 + dI * dT) / (p.tauI * p.tauT) := by
    rw [hblk]; ring
  have hdet :
      (-1 / p.tauE) * (-1 / p.tauI) * (-1 / p.tauT) -
          (-1 / p.tauE) * (dT / p.tauI) * (-dI / p.tauT) -
          0 * 0 * (-1 / p.tauT) + 0 * (dT / p.tauI) * (dE / p.tauT) +
          0 * 0 * (-dI / p.tauT) - 0 * (-1 / p.tauI) * (dE / p.tauT) =
      -((1 / p.tauE) * ((1 + dI * dT) / (p.tauI * p.tauT))) := by
    calc (-1 / p.tauE) * (-1 / p.tauI) * (-1 / p.tauT) -
            (-1 / p.tauE) * (dT / p.tauI) * (-dI / p.tauT) -
            0 * 0 * (-1 / p.tauT) + 0 * (dT / p.tauI) * (dE / p.tauT) +
            0 * 0 * (-dI / p.tauT) - 0 * (-1 / p.tauI) * (dE / p.tauT)
      _ = (-1 / p.tauE) * ((-1 / p.tauI) * (-1 / p.tauT) - (dT / p.tauI) * (-dI / p.tauT)) := by
          ring
      _ = -((1 / p.tauE) * ((1 + dI * dT) / (p.tauI * p.tauT))) := by
          rw [hblk]; ring
  have htr :
      -1 / p.tauE + -1 / p.tauI + -1 / p.tauT = -(1 / p.tauE + (1 / p.tauI + 1 / p.tauT)) := by
    ring
  rw [hminor, hdet, htr]
  simp only [map_neg, map_add, map_mul]
  ring

/-- Hurwitz stability of `gateJacobianMatrix p dE dI dT` for nonnegative response derivatives. -/
theorem isHurwitzStable_gateJacobianMatrix (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {dE dI dT : ℝ} (hdI : 0 ≤ dI) (hdT : 0 ≤ dT) :
    (gateJacobianMatrix p dE dI dT).IsHurwitzStable := by
  set M := gateJacobianMatrix p dE dI dT
  have h00 : M 0 0 = -1 / p.tauE := rfl
  have h01 : M 0 1 = 0 := rfl
  have h02 : M 0 2 = 0 := rfl
  have h10 : M 1 0 = 0 := rfl
  have h11 : M 1 1 = -1 / p.tauI := rfl
  have h12 : M 1 2 = dT / p.tauI := rfl
  have h20 : M 2 0 = dE / p.tauT := rfl
  have h21 : M 2 1 = -dI / p.tauT := rfl
  have h22 : M 2 2 = -1 / p.tauT := rfl
  rw [Matrix.isHurwitzStable_fin_three_iff_entries M, Matrix.trace_fin_three M,
    Matrix.det_fin_three M, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  have hblk : (-1 / p.tauI) * (-1 / p.tauT) - (dT / p.tauI) * (-dI / p.tauT) =
      (1 + dI * dT) / (p.tauI * p.tauT) := gateJacobianMatrix_block_det p dI dT
  have ha : 0 < 1 / p.tauE := div_pos zero_lt_one hp.tauE_pos
  have hb : 0 < 1 / p.tauI := div_pos zero_lt_one hp.tauI_pos
  have hc : 0 < 1 / p.tauT := div_pos zero_lt_one hp.tauT_pos
  have hk : 0 < (1 + dI * dT) / (p.tauI * p.tauT) :=
    div_pos (by nlinarith) (mul_pos hp.tauI_pos hp.tauT_pos)
  have htr_eq : -1 / p.tauE + -1 / p.tauI + -1 / p.tauT =
      -(1 / p.tauE + 1 / p.tauI + 1 / p.tauT) := by ring
  have hm2_eq : ((-1 / p.tauE) * (-1 / p.tauI) - 0 * 0) +
      ((-1 / p.tauE) * (-1 / p.tauT) - 0 * (dE / p.tauT)) +
      ((-1 / p.tauI) * (-1 / p.tauT) - (dT / p.tauI) * (-dI / p.tauT)) =
      (1 / p.tauE) * (1 / p.tauI + 1 / p.tauT) + (1 + dI * dT) / (p.tauI * p.tauT) := by
    rw [hblk]; ring
  have hdet_eq :
      (-1 / p.tauE) * (-1 / p.tauI) * (-1 / p.tauT) -
          (-1 / p.tauE) * (dT / p.tauI) * (-dI / p.tauT) -
          0 * 0 * (-1 / p.tauT) + 0 * (dT / p.tauI) * (dE / p.tauT) +
          0 * 0 * (-dI / p.tauT) - 0 * (-1 / p.tauI) * (dE / p.tauT) =
      -((1 / p.tauE) * ((1 + dI * dT) / (p.tauI * p.tauT))) := by
    calc (-1 / p.tauE) * (-1 / p.tauI) * (-1 / p.tauT) -
            (-1 / p.tauE) * (dT / p.tauI) * (-dI / p.tauT) -
            0 * 0 * (-1 / p.tauT) + 0 * (dT / p.tauI) * (dE / p.tauT) +
            0 * 0 * (-dI / p.tauT) - 0 * (-1 / p.tauI) * (dE / p.tauT)
      _ = (-1 / p.tauE) * ((-1 / p.tauI) * (-1 / p.tauT) - (dT / p.tauI) * (-dI / p.tauT)) := by
          ring
      _ = -((1 / p.tauE) * ((1 + dI * dT) / (p.tauI * p.tauT))) := by
          rw [hblk]; ring
  rw [htr_eq, hm2_eq, hdet_eq]
  have h4 : -(1 / p.tauE + 1 / p.tauI + 1 / p.tauT) *
      (1 / p.tauE * (1 / p.tauI + 1 / p.tauT) + (1 + dI * dT) / (p.tauI * p.tauT)) <
      -(1 / p.tauE * ((1 + dI * dT) / (p.tauI * p.tauT))) := by
    have hprod1 : 0 < (1 / p.tauI + 1 / p.tauT) *
        (1 / p.tauE * (1 / p.tauI + 1 / p.tauT) + (1 + dI * dT) / (p.tauI * p.tauT)) :=
      mul_pos (add_pos hb hc) (add_pos (mul_pos ha (add_pos hb hc)) hk)
    have hprod2 : 0 < (1 / p.tauE) * ((1 / p.tauE) * (1 / p.tauI + 1 / p.tauT)) :=
      mul_pos ha (mul_pos ha (add_pos hb hc))
    have hid : -(1 / p.tauE + 1 / p.tauI + 1 / p.tauT) *
        (1 / p.tauE * (1 / p.tauI + 1 / p.tauT) + (1 + dI * dT) / (p.tauI * p.tauT)) =
      -(1 / p.tauE * ((1 + dI * dT) / (p.tauI * p.tauT))) -
        (1 / p.tauE) * ((1 / p.tauE) * (1 / p.tauI + 1 / p.tauT)) -
        (1 / p.tauI + 1 / p.tauT) *
          (1 / p.tauE * (1 / p.tauI + 1 / p.tauT) + (1 + dI * dT) / (p.tauI * p.tauT)) := by
      ring
    linarith
  exact ⟨by linarith, by nlinarith, by nlinarith, h4⟩

/-- Linearized operator of `gateField p xs` on `EuclideanSpace ℝ (Fin 3)` with response
derivatives `(dE, dI, dT)`. -/
@[expose] noncomputable def gateJacobianCLM (p : GateControlSystem) (dE dI dT : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let eLp : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  (eLp.symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
    ((LinearMap.toContinuousLinearMap (gateJacobianMatrix p dE dI dT).mulVecLin).comp
      (eLp : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ)))

/-- Definitional unfolding of `gateJacobianCLM`. -/
theorem gateJacobianCLM_def (p : GateControlSystem) (dE dI dT : ℝ) :
    gateJacobianCLM p dE dI dT =
      let eLp : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
      (eLp.symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        ((LinearMap.toContinuousLinearMap (gateJacobianMatrix p dE dI dT).mulVecLin).comp
          (eLp : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))) := rfl

/-- Coordinate action of `gateJacobianCLM p dE dI dT` on `EuclideanSpace ℝ (Fin 3)`. -/
@[simp, grind =]
theorem gateJacobianCLM_apply (p : GateControlSystem) (dE dI dT : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    gateJacobianCLM p dE dI dT w = WithLp.toLp 2
      ![ (-1 / p.tauE) * w 0,
         (-1 / p.tauI) * w 1 + (dT / p.tauI) * w 2,
         (dE / p.tauT) * w 0 + (-dI / p.tauT) * w 1 + (-1 / p.tauT) * w 2 ] := by
  ext i
  fin_cases i
  · change (gateJacobianMatrix p dE dI dT).mulVec w.ofLp 0 = (-1 / p.tauE) * w 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change (-1 / p.tauE) * w 0 + 0 * w 1 + 0 * w 2 = (-1 / p.tauE) * w 0
    ring
  · change (gateJacobianMatrix p dE dI dT).mulVec w.ofLp 1 =
      (-1 / p.tauI) * w 1 + (dT / p.tauI) * w 2
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change 0 * w 0 + (-1 / p.tauI) * w 1 + (dT / p.tauI) * w 2 =
      (-1 / p.tauI) * w 1 + (dT / p.tauI) * w 2
    ring
  · change (gateJacobianMatrix p dE dI dT).mulVec w.ofLp 2 =
      (dE / p.tauT) * w 0 + (-dI / p.tauT) * w 1 + (-1 / p.tauT) * w 2
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change (dE / p.tauT) * w 0 + (-dI / p.tauT) * w 1 + (-1 / p.tauT) * w 2 =
      (dE / p.tauT) * w 0 + (-dI / p.tauT) * w 1 + (-1 / p.tauT) * w 2
    ring

/-- Hurwitz stability of `gateJacobianCLM p dE dI dT` for nonnegative response derivatives. -/
theorem isHurwitzStable_gateJacobianCLM (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {dE dI dT : ℝ} (hdI : 0 ≤ dI) (hdT : 0 ≤ dT) :
    (gateJacobianCLM p dE dI dT).IsHurwitzStable := by
  let eLp : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  have hconj :
      gateJacobianCLM p dE dI dT =
        (eLp.symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
          ((LinearMap.toContinuousLinearMap (gateJacobianMatrix p dE dI dT).mulVecLin).comp
            ((eLp.symm).symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))) := rfl
  rw [hconj, ContinuousLinearMap.isHurwitzStable_conj_iff,
    Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff]
  exact isHurwitzStable_gateJacobianMatrix p hdI hdT

/-- Fréchet differentiability of `gateField p xs` at any state `v` where `responseE`, `responseI`,
and `responseT` are differentiable. -/
theorem hasFDerivAt_gateField (p : GateControlSystem) (xs : ℝ)
    {v : EuclideanSpace ℝ (Fin 3)} {dE dI dT : ℝ}
    (hdE : HasDerivAt (responseE p) dE (v 0))
    (hdI : HasDerivAt (responseI p) dI (v 1))
    (hdT : HasDerivAt (responseT p) dT (v 2)) :
    HasFDerivAt (gateField p xs) (gateJacobianCLM p dE dI dT) v := by
  let eLp : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  let proj : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun j ↦ PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j
  have hproj : ∀ j : Fin 3, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u j) (proj j) v :=
    fun j ↦ (proj j).hasFDerivAt
  let F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun u ↦
    ![ (-(u 0 - p.vE0) + p.gSE xs) / p.tauE,
       (-(u 1 - p.vI0) + p.gLI p.xl + responseT p (u 2) + p.alphaCI * p.gCI (p.psi p.xl)) /
         p.tauI,
       (-(u 2 - p.vT0) + p.gST xs + p.gLT p.xl + responseE p (u 0) - responseI p (u 1)) /
         p.tauT ]
  let L0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (-1 / p.tauE) • proj 0
  let L1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (-1 / p.tauI) • proj 1 + (dT / p.tauI) • proj 2
  let L2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (dE / p.tauT) • proj 0 + (-dI / p.tauT) • proj 1 + (-1 / p.tauT) • proj 2
  let L : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := ![L0, L1, L2]
  have hF0 : HasFDerivAt (fun u ↦ F u 0) (L 0) v := by
    have hnum : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ -(u 0 - p.vE0) + p.gSE xs)
        (-(proj 0)) v :=
      (((hproj 0).sub_const p.vE0).neg).add_const (p.gSE xs)
    have hdiv : (fun u ↦ F u 0) = fun u ↦ (-(u 0 - p.vE0) + p.gSE xs) * p.tauE⁻¹ := by
      ext u; simp [F, div_eq_mul_inv]
    rw [hdiv]
    refine (hnum.mul_const p.tauE⁻¹).congr_fderiv ?_
    ext h
    simp [L, L0, proj]
    ring
  have hF1 : HasFDerivAt (fun u ↦ F u 1) (L 1) v := by
    have hT_comp : HasFDerivAt (responseT p ∘ fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2)
        ((ContinuousLinearMap.toSpanSingleton ℝ dT).comp (proj 2)) v :=
      hdT.hasFDerivAt.comp v (hproj 2)
    have hnum : HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin 3) ↦ -(u 1 - p.vI0) + p.gLI p.xl + responseT p (u 2) +
          p.alphaCI * p.gCI (p.psi p.xl))
        (-(proj 1) + (ContinuousLinearMap.toSpanSingleton ℝ dT).comp (proj 2)) v :=
      ((((hproj 1).sub_const p.vI0).neg.add_const (p.gLI p.xl)).add hT_comp).add_const
        (p.alphaCI * p.gCI (p.psi p.xl))
    have hdiv : (fun u ↦ F u 1) = fun u ↦ (-(u 1 - p.vI0) + p.gLI p.xl + responseT p (u 2) +
        p.alphaCI * p.gCI (p.psi p.xl)) * p.tauI⁻¹ := by
      ext u; simp [F, div_eq_mul_inv]
    rw [hdiv]
    refine (hnum.mul_const p.tauI⁻¹).congr_fderiv ?_
    ext h
    simp [L, L1, proj]
    ring
  have hF2 : HasFDerivAt (fun u ↦ F u 2) (L 2) v := by
    have hE_comp : HasFDerivAt (responseE p ∘ fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0)
        ((ContinuousLinearMap.toSpanSingleton ℝ dE).comp (proj 0)) v :=
      hdE.hasFDerivAt.comp v (hproj 0)
    have hI_comp : HasFDerivAt (responseI p ∘ fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1)
        ((ContinuousLinearMap.toSpanSingleton ℝ dI).comp (proj 1)) v :=
      hdI.hasFDerivAt.comp v (hproj 1)
    have hnum : HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin 3) ↦ -(u 2 - p.vT0) + p.gST xs + p.gLT p.xl +
          responseE p (u 0) - responseI p (u 1))
        ((-(proj 2) + (ContinuousLinearMap.toSpanSingleton ℝ dE).comp (proj 0)) -
          (ContinuousLinearMap.toSpanSingleton ℝ dI).comp (proj 1)) v :=
      (((((hproj 2).sub_const p.vT0).neg.add_const (p.gST xs)).add_const
        (p.gLT p.xl)).add hE_comp).sub hI_comp
    have hdiv : (fun u ↦ F u 2) = fun u ↦ (-(u 2 - p.vT0) + p.gST xs + p.gLT p.xl +
        responseE p (u 0) - responseI p (u 1)) * p.tauT⁻¹ := by
      ext u; simp [F, div_eq_mul_inv]
    rw [hdiv]
    refine (hnum.mul_const p.tauT⁻¹).congr_fderiv ?_
    ext h
    simp [L, L2, proj]
    ring
  have hF : HasFDerivAt F (ContinuousLinearMap.pi L) v := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hF0
    · exact hF1
    · exact hF2
  have hcomp := (eLp.symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp v hF
  have hfield : ((eLp.symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ F) =
      gateField p xs := by
    ext u i
    fin_cases i <;> rfl
  have hclm : (eLp.symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      (ContinuousLinearMap.pi L) = gateJacobianCLM p dE dI dT := by
    ext h i
    fin_cases i <;> simp [eLp, L, L0, L1, L2, proj]
  rwa [hfield, hclm] at hcomp

/-- **Local exponential stability and ball invariance around `statState p xs`**: for any
prescribed radius `r > 0`, solutions starting sufficiently close to `statState p xs` stay in
`B(statState p xs, r)` and decay exponentially to `statState p xs` whenever none of the three
stationary potentials sits at a firing threshold. -/
theorem exists_ball_localExpDecay_statState (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] (xs : ℝ) (hE : statState p xs 0 ≠ p.vuE)
    (hI : statState p xs 1 ≠ p.vuI) (hT : statState p xs 2 ≠ p.vuT) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ V : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn V (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (gateField p xs (V t)) (Set.Ici 0) t) →
        ‖V 0 - statState p xs‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖V t - statState p xs‖ < r ∧
          ‖V t - statState p xs‖ ≤ K * Real.exp (-α * t) * ‖V 0 - statState p xs‖ := by
  obtain ⟨hdE, _⟩ := hasDerivAt_responseE_of_ne p hE
  obtain ⟨hdI, hdI_nn⟩ := hasDerivAt_responseI_of_ne p hI
  obtain ⟨hdT, hdT_nn⟩ := hasDerivAt_responseT_of_ne p hT
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
    (gateField_statState_eq_zero p xs) (hasFDerivAt_gateField p xs hdE hdI hdT)
    (isHurwitzStable_gateJacobianCLM p hdI_nn hdT_nn)

/-- **Local exponential decay to `statState p xs`**: solutions on `[0, ∞)` starting sufficiently
close to `statState p xs` decay exponentially to `statState p xs` whenever none of the three
stationary potentials sits at a firing threshold. -/
theorem exists_localExpDecay_statState (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (xs : ℝ) (hE : statState p xs 0 ≠ p.vuE) (hI : statState p xs 1 ≠ p.vuI)
    (hT : statState p xs 2 ≠ p.vuT) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ V : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn V (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (gateField p xs (V t)) (Set.Ici 0) t) →
        ‖V 0 - statState p xs‖ < δ →
        ∀ t ≥ (0 : ℝ),
          ‖V t - statState p xs‖ ≤ K * Real.exp (-α * t) * ‖V 0 - statState p xs‖ := by
  obtain ⟨hdE, _⟩ := hasDerivAt_responseE_of_ne p hE
  obtain ⟨hdI, hdI_nn⟩ := hasDerivAt_responseI_of_ne p hI
  obtain ⟨hdT, hdT_nn⟩ := hasDerivAt_responseT_of_ne p hT
  exact ODE.exists_localExpDecay_of_hasFDerivAt_isHurwitzStable
    (gateField_statState_eq_zero p xs) (hasFDerivAt_gateField p xs hdE hdI hdT)
    (isHurwitzStable_gateJacobianCLM p hdI_nn hdT_nn)

private lemma exists_global_sol_extending_gateTrajectory (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE_lip : LipschitzWith KE (responseE p)) (hI_lip : LipschitzWith KI (responseI p))
    (hT_lip : LipschitzWith KT (responseT p)) {xs : ℝ} (hxs : 0 ≤ xs)
    (v₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ V : ℝ → EuclideanSpace ℝ (Fin 3),
      V 0 = v₀ ∧ ContinuousOn V (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (gateField p xs (V t)) (Set.Ici 0) t) ∧
      ∀ {tf : ℝ} (htf : 0 ≤ tf)
        (hxs_m : AEStronglyMeasurable (fun _ : ℝ ↦ xs) (volume.restrict (Icc 0 tf)))
        (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ (fun _ : ℝ ↦ xs) t),
        EqOn (gateTrajectory p hE_lip hI_lip hT_lip htf (fun _ ↦ xs) hxs_m hxs_nn v₀) V
          (Icc 0 tf) := by
  let sol : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) := fun n ↦
    gateTrajectory p hE_lip hI_lip hT_lip (Nat.cast_nonneg n) (fun _ ↦ xs)
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ hxs) v₀
  have hcar (n : ℕ) := isCaratheodoryLipschitzOn_gateField p hE_lip hI_lip hT_lip
    (Nat.cast_nonneg n) (fun _ ↦ xs) aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ hxs)
  have hsol_agree : ∀ m n : ℕ, m ≤ n → EqOn (sol n) (sol m) (Icc 0 m) := by
    intro m n hmn
    refine (hcar m).eqOn_forwardSol_of_eq_add_intervalIntegral
      ((continuousOn_gateTrajectory p hE_lip hI_lip hT_lip (Nat.cast_nonneg n) (fun _ ↦ xs)
        aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ hxs) v₀).mono
        (Icc_subset_Icc_right (Nat.cast_le.mpr hmn)))
      fun t ht ↦ ?_
    exact gateTrajectory_eq_add_intervalIntegral p hE_lip hI_lip hT_lip (Nat.cast_nonneg n)
      (fun _ ↦ xs) aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ hxs) v₀
      ⟨ht.1, ht.2.trans (Nat.cast_le.mpr hmn)⟩
  let V : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ sol (Nat.ceil t) t
  have hV_eq_sol : ∀ N : ℕ, EqOn V (sol N) (Icc 0 N) := fun N t ht ↦
    (hsol_agree (Nat.ceil t) N (Nat.ceil_le.mpr ht.2) ⟨ht.1, Nat.le_ceil t⟩).symm
  have hV_cont_Icc : ∀ N : ℕ, ContinuousOn V (Icc 0 N) := fun N ↦
    (continuousOn_gateTrajectory p hE_lip hI_lip hT_lip (Nat.cast_nonneg N) (fun _ ↦ xs)
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ hxs) v₀).congr (hV_eq_sol N)
  have hmem_Ici : ∀ (N : ℕ) {t : ℝ}, 0 ≤ t → t < N → Icc 0 (N : ℝ) ∈ 𝓝[Ici 0] t := by
    intro N t ht hN
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact Icc_mem_nhdsGE hN
    · exact nhdsWithin_le_nhds (Icc_mem_nhds ht_pos hN)
  have hV_cont : ContinuousOn V (Set.Ici 0) := by
    intro t ht
    obtain ⟨N, hN⟩ := exists_nat_gt t
    exact ((hV_cont_Icc N) t ⟨ht, hN.le⟩).mono_of_mem_nhdsWithin (hmem_Ici N ht hN)
  have hV_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt V (gateField p xs (V t)) (Set.Ici 0) t := by
    intro t ht
    obtain ⟨N, hN⟩ := exists_nat_gt t
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    let q : ℝ → ℝ := fun s ↦ max 0 (min (N : ℝ) s)
    have hq_cont : Continuous q := continuous_const.max (continuous_const.min continuous_id)
    have hq_mem : ∀ s : ℝ, q s ∈ Icc 0 (N : ℝ) := fun s ↦
      ⟨le_max_left _ _, max_le hN0 (min_le_left _ _)⟩
    have hq_eq : ∀ {r : ℝ}, r ∈ Icc 0 (N : ℝ) → q r = r := fun {r} hr ↦ by
      dsimp only [q]
      rw [min_eq_right hr.2, max_eq_right hr.1]
    let gExt : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ gateField p xs (V (q s))
    have hgExt_cont : Continuous gExt :=
      (lipschitzWith_gateField p hE_lip hI_lip hT_lip xs).continuous.comp
        ((hV_cont_Icc N).comp_continuous hq_cont hq_mem)
    have hprim := intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 t)
      (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgExt_cont.continuousAt
    have hgExt_t : gExt t = gateField p xs (V t) := by
      dsimp only [gExt]
      rw [hq_eq ⟨ht, hN.le⟩]
    rw [hgExt_t] at hprim
    have heq_Icc : ∀ s ∈ Icc 0 (N : ℝ), v₀ + ∫ r in (0 : ℝ)..s, gExt r = V s := by
      intro s hs
      rw [hV_eq_sol N hs]
      dsimp only [sol]
      rw [gateTrajectory_eq_add_intervalIntegral p hE_lip hI_lip hT_lip hN0
        (fun _ ↦ xs) aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ hxs) v₀ hs]
      congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hs.1] at hr
      have hrN : r ∈ Icc 0 (N : ℝ) := ⟨hr.1, hr.2.trans hs.2⟩
      dsimp only [gExt]
      rw [hq_eq hrN]
      exact congrArg (gateField p xs) (hV_eq_sol N hrN)
    have hIcc_mem : Icc 0 (N : ℝ) ∈ 𝓝[Ici 0] t := hmem_Ici N ht hN
    have hcongr : V =ᶠ[𝓝[Ici 0] t] fun s ↦ v₀ + ∫ r in (0 : ℝ)..s, gExt r := by
      filter_upwards [hIcc_mem] with s hs
      exact (heq_Icc s hs).symm
    exact (hprim.const_add v₀).hasDerivWithinAt.congr_of_eventuallyEq hcongr
      (heq_Icc t ⟨ht, hN.le⟩).symm
  refine ⟨V, by simp [V, sol], hV_cont, hV_deriv, fun {tf} htf hxs_m hxs_nn t ht ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge tf
  have hcar_tf := isCaratheodoryLipschitzOn_gateField p hE_lip hI_lip hT_lip htf (fun _ ↦ xs)
    hxs_m hxs_nn
  refine (hcar_tf.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((hV_cont_Icc N).mono (Icc_subset_Icc_right hN)) (fun s hs ↦ ?_)).symm ht
  have hsN : s ∈ Icc 0 (N : ℝ) := ⟨hs.1, hs.2.trans hN⟩
  rw [hV_eq_sol N hsN]
  dsimp only [sol]
  rw [gateTrajectory_eq_add_intervalIntegral p hE_lip hI_lip hT_lip
    (Nat.cast_nonneg N) (fun _ ↦ xs) aestronglyMeasurable_const
    (Eventually.of_forall fun _ ↦ hxs) v₀ hsN]
  congr 1
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hs.1] at hr
  exact congrArg (gateField p xs) (hV_eq_sol N ⟨hr.1, hr.2.trans hsN.2⟩).symm

/-- **Local exponential stability and ball invariance for `gateTrajectory` on `[0, t_f]`**:
for any `r > 0`, Carathéodory trajectories with constant nonnegative frequency `x_s` starting
within `δ` of `statState p xs` stay within `r` and decay exponentially on every `[0, t_f]`. -/
theorem exists_ball_localExpDecay_gateTrajectory_statState (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE_lip : LipschitzWith KE (responseE p)) (hI_lip : LipschitzWith KI (responseI p))
    (hT_lip : LipschitzWith KT (responseT p)) {xs : ℝ} (hxs : 0 ≤ xs)
    (hE : statState p xs 0 ≠ p.vuE) (hI : statState p xs 1 ≠ p.vuI)
    (hT : statState p xs 2 ≠ p.vuT) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ v₀ : EuclideanSpace ℝ (Fin 3), ‖v₀ - statState p xs‖ < δ →
        ∀ {tf : ℝ} (htf : 0 ≤ tf)
          (hxs_m : AEStronglyMeasurable (fun _ : ℝ ↦ xs) (volume.restrict (Icc 0 tf)))
          (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ (fun _ : ℝ ↦ xs) t)
          {t : ℝ}, t ∈ Icc 0 tf →
          ‖gateTrajectory p hE_lip hI_lip hT_lip htf (fun _ ↦ xs) hxs_m hxs_nn v₀ t -
              statState p xs‖ < r ∧
            ‖gateTrajectory p hE_lip hI_lip hT_lip htf (fun _ ↦ xs) hxs_m hxs_nn v₀ t -
              statState p xs‖ ≤ K * Real.exp (-α * t) * ‖v₀ - statState p xs‖ := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ :=
    exists_ball_localExpDecay_statState p xs hE hI hT hr
  refine ⟨δ, hδ, K, hK, α, hα, fun v₀ hv₀ {tf} htf hxs_m hxs_nn {t} ht ↦ ?_⟩
  obtain ⟨V, hV0, hV_cont, hV_deriv, hV_eq⟩ :=
    exists_global_sol_extending_gateTrajectory p hE_lip hI_lip hT_lip hxs v₀
  rw [hV_eq htf hxs_m hxs_nn ht]
  simpa only [hV0] using hdec V hV_cont hV_deriv (by rwa [hV0]) t ht.1

/-- **Local exponential decay for `gateTrajectory` on `[0, t_f]`**: Carathéodory trajectories
with constant nonnegative frequency `x_s` starting sufficiently close to `statState p xs` decay
exponentially on every `[0, t_f]`. -/
theorem exists_localExpDecay_gateTrajectory_statState (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE_lip : LipschitzWith KE (responseE p)) (hI_lip : LipschitzWith KI (responseI p))
    (hT_lip : LipschitzWith KT (responseT p)) {xs : ℝ} (hxs : 0 ≤ xs)
    (hE : statState p xs 0 ≠ p.vuE) (hI : statState p xs 1 ≠ p.vuI)
    (hT : statState p xs 2 ≠ p.vuT) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ v₀ : EuclideanSpace ℝ (Fin 3), ‖v₀ - statState p xs‖ < δ →
        ∀ {tf : ℝ} (htf : 0 ≤ tf)
          (hxs_m : AEStronglyMeasurable (fun _ : ℝ ↦ xs) (volume.restrict (Icc 0 tf)))
          (hxs_nn : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ (fun _ : ℝ ↦ xs) t)
          {t : ℝ}, t ∈ Icc 0 tf →
          ‖gateTrajectory p hE_lip hI_lip hT_lip htf (fun _ ↦ xs) hxs_m hxs_nn v₀ t -
              statState p xs‖ ≤ K * Real.exp (-α * t) * ‖v₀ - statState p xs‖ := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ :=
    exists_ball_localExpDecay_gateTrajectory_statState p hE_lip hI_lip hT_lip hxs hE hI hT one_pos
  exact ⟨δ, hδ.1, K, hK, α, hα, fun v₀ hv₀ {tf} htf hxs_m hxs_nn {t} ht ↦
    (hdec v₀ hv₀ htf hxs_m hxs_nn ht).2⟩

end LinearizationAndStability

/-! ### 4. Local 3D convergence under convergent time-dependent controls -/

section TimeDependentStability

private lemma norm_gateField_sub_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (x₁ x₂ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖gateField p x₁ v - gateField p x₂ v‖ ≤
      |p.gSE x₁ - p.gSE x₂| / p.tauE + |p.gST x₁ - p.gST x₂| / p.tauT := by
  let w := gateField p x₁ v - gateField p x₂ v
  have hw0 : |w 0| = |p.gSE x₁ - p.gSE x₂| / p.tauE := by
    change |gateField p x₁ v 0 - gateField p x₂ v 0| = _
    rw [gateField_zero, gateField_zero,
      show (-(v 0 - p.vE0) + p.gSE x₁) / p.tauE - (-(v 0 - p.vE0) + p.gSE x₂) / p.tauE =
        (p.gSE x₁ - p.gSE x₂) / p.tauE by ring,
      abs_div, abs_of_pos hp.tauE_pos]
  have hw1 : w 1 = 0 := by
    change gateField p x₁ v 1 - gateField p x₂ v 1 = 0
    rw [gateField_one, gateField_one, sub_self]
  have hw2 : |w 2| = |p.gST x₁ - p.gST x₂| / p.tauT := by
    change |gateField p x₁ v 2 - gateField p x₂ v 2| = _
    rw [gateField_two, gateField_two,
      show (-(v 2 - p.vT0) + p.gST x₁ + p.gLT p.xl + responseE p (v 0) -
          responseI p (v 1)) / p.tauT -
        (-(v 2 - p.vT0) + p.gST x₂ + p.gLT p.xl + responseE p (v 0) -
          responseI p (v 1)) / p.tauT = (p.gST x₁ - p.gST x₂) / p.tauT by ring,
      abs_div, abs_of_pos hp.tauT_pos]
  have hsq : ‖w‖ ^ 2 ≤ (|w 0| + |w 2|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hw1, zero_pow two_ne_zero, add_zero,
      ← sq_abs (w 0), ← sq_abs (w 2)]
    nlinarith [abs_nonneg (w 0), abs_nonneg (w 2)]
  have hnorm : ‖w‖ ≤ |w 0| + |w 2| := (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp hsq
  simpa only [hw0, hw2] using hnorm

private lemma ac_lyapunovQuadratic_sub
    (B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (hB : B.IsHurwitzStable)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {V : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ}
    (hV : AbsolutelyContinuousOnInterval V a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ B.lyapunovQuadratic (V t - x₀)) a b := by
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hlip_sub : LipschitzWith 1 (fun u : EuclideanSpace ℝ (Fin 3) ↦ u - x₀) :=
    lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by simp [dist_eq_norm]
  have hsub_ac : AbsolutelyContinuousOnInterval (fun t ↦ V t - x₀) a b :=
    hlip_sub.comp_absolutelyContinuousOnInterval hV
  obtain ⟨R, hR⟩ := isCompact_uIcc.exists_bound_of_continuousOn hsub_ac.continuousOn
  set R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hquad_diff : ∀ u v : EuclideanSpace ℝ (Fin 3),
      B.lyapunovQuadratic u - B.lyapunovQuadratic v = B.lyapunovBilinForm (u + (-1 : ℝ) • v)
        (u + v) := fun u v ↦ by
    simp only [ContinuousLinearMap.lyapunovQuadratic_def, hB.lyapunovBilinForm_add_left,
      hB.lyapunovBilinForm_add_right, ContinuousLinearMap.lyapunovBilinForm_smul_left]
    rw [ContinuousLinearMap.lyapunovBilinForm_symm B v u]; ring
  have hlipOn : LipschitzOnWith ⟨2 * c₂ * R₀, by positivity⟩ B.lyapunovQuadratic
      (Metric.closedBall 0 R₀) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hu hv
    rw [Real.dist_eq, hquad_diff,
      show u + (-1 : ℝ) • v = u - v by simp [sub_eq_add_neg]]
    have hnorm_sum : ‖u + v‖ ≤ 2 * R₀ := (norm_add_le u v).trans (by linarith)
    calc |B.lyapunovBilinForm (u - v) (u + v)|
      _ ≤ c₂ * ‖u - v‖ * ‖u + v‖ := hub (u - v) (u + v)
      _ ≤ c₂ * ‖u - v‖ * (2 * R₀) := mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
      _ = (2 * c₂ * R₀) * dist u v := by rw [dist_eq_norm]; ring
  have hmap : MapsTo (fun t ↦ V t - x₀) (uIcc a b) (Metric.closedBall 0 R₀) := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hR t ht).trans (le_max_left R 0)
  exact hlipOn.comp_absolutelyContinuousOnInterval hmap hsub_ac

private lemma ac_exp_mul (μ a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (μ * s)) a b :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id) :
    ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (μ * s))).contDiffOn.absolutelyContinuousOnInterval

/-- **Local 3D stability and convergence for time-dependent controls `x_s^v(t) → x_s` (remark,
lines 723–725)**: for any prescribed radius `r > 0`, when `statState p xs_lim` avoids all three
firing thresholds, there exist `δ ∈ (0, r)` and `δ_xs > 0` such that any global Carathéodory
solution `V` entering the `δ`-ball at some `T₀ ≥ 0` after which `xs(t) ≥ 0`, `|xs(t) - xs_lim|
< δ_xs`, and `xs(t) → xs_lim` remains inside the open `r`-ball around `statState p xs_lim` for
all `t ≥ T₀` and satisfies `Tendsto V atTop (𝓝 (statState p xs_lim))`. -/
theorem exists_ball_tendsto_statState_of_tendsto_control (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {xs_lim : ℝ} (hxs_lim_nn : 0 ≤ xs_lim)
    (hE : statState p xs_lim 0 ≠ p.vuE) (hI : statState p xs_lim 1 ≠ p.vuI)
    (hT : statState p xs_lim 2 ≠ p.vuT) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ δ_xs > (0 : ℝ),
      ∀ (xs : ℝ → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin 3)) {T₀ : ℝ}, 0 ≤ T₀ →
        (∀ t ≥ T₀, 0 ≤ xs t) → Tendsto xs atTop (𝓝 xs_lim) →
        (∀ tf ≥ T₀, AbsolutelyContinuousOnInterval V T₀ tf) →
        (∀ tf ≥ T₀, ∀ᵐ t ∂volume.restrict (Icc T₀ tf),
          HasDerivAt V (gateField p (xs t) (V t)) t) →
        ‖V T₀ - statState p xs_lim‖ < δ → (∀ t ≥ T₀, |xs t - xs_lim| < δ_xs) →
        (∀ t ≥ T₀, ‖V t - statState p xs_lim‖ < r) ∧
          Tendsto V atTop (𝓝 (statState p xs_lim)) := by
  let x₀ := statState p xs_lim
  obtain ⟨hdE, _⟩ := hasDerivAt_responseE_of_ne p hE
  obtain ⟨hdI, hdI_nn⟩ := hasDerivAt_responseI_of_ne p hI
  obtain ⟨hdT, hdT_nn⟩ := hasDerivAt_responseT_of_ne p hT
  let B := gateJacobianCLM p (deriv (responseE p) (x₀ 0)) (deriv (responseI p) (x₀ 1))
    (deriv (responseT p) (x₀ 2))
  have hf0 : gateField p xs_lim x₀ = 0 := gateField_statState_eq_zero p xs_lim
  have hfderiv : HasFDerivAt (gateField p xs_lim) B x₀ :=
    hasFDerivAt_gateField p xs_lim hdE hdI hdT
  have hB : B.IsHurwitzStable := isHurwitzStable_gateJacobianCLM p hdI_nn hdT_nn
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u : EuclideanSpace ℝ (Fin 3), c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u :=
    hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : EuclideanSpace ℝ (Fin 3), B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦ by
    calc B.lyapunovQuadratic u ≤ |B.lyapunovBilinForm u u| := le_abs_self _
      _ ≤ c₂ * ‖u‖ * ‖u‖ := hub u u
      _ = c₂ * ‖u‖ ^ 2 := by ring
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  let ρ : ℝ := min r ρ₁; have hρ : 0 < ρ := lt_min hr hρ₁
  let Bbar : ℝ := c₁ * (ρ / 2) ^ 2; have hBbar : 0 < Bbar := by positivity
  let μ : ℝ := 1 / (4 * c₂); have hμ : 0 < μ := by positivity
  let Cq : ℝ := 4 * c₂ ^ 2; have hCq : 0 < Cq := by positivity
  let η : ℝ := Real.sqrt (μ * Bbar / (4 * Cq)); have hη : 0 < η := by positivity
  let diffXS : ℝ → ℝ := fun x ↦
    |p.gSE x - p.gSE xs_lim| / p.tauE + |p.gST x - p.gST xs_lim| / p.tauT
  have hdiff_nn : ∀ x : ℝ, 0 ≤ diffXS x := fun x ↦
    add_nonneg (div_nonneg (abs_nonneg _) hp.tauE_pos.le)
      (div_nonneg (abs_nonneg _) hp.tauT_pos.le)
  have hdiff_cont : ContinuousWithinAt diffXS (Set.Ici 0) xs_lim := by
    have hE_c : ContinuousWithinAt p.gSE (Set.Ici 0) xs_lim :=
      hp.gSE_adm.contDiffOn.continuousOn xs_lim hxs_lim_nn
    have hT_c : ContinuousWithinAt p.gST (Set.Ici 0) xs_lim :=
      hp.gST_adm.contDiffOn.continuousOn xs_lim hxs_lim_nn
    exact (((hE_c.sub continuousWithinAt_const).abs.div_const p.tauE).add
      ((hT_c.sub continuousWithinAt_const).abs.div_const p.tauT))
  have hdiff0 : diffXS xs_lim = 0 := by simp [diffXS]
  obtain ⟨δ_xs, hδ_xs, hxs_eta⟩ := Metric.continuousWithinAt_iff.mp hdiff_cont η hη
  let δ : ℝ := min (r / 2) (Real.sqrt (Bbar / (2 * c₂)))
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (Real.sqrt_pos.mpr (by positivity))
  have hδ_lt : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, δ_xs, hδ_xs,
    fun xs V {T₀} hT₀ hxs_nn hxs_tend hV_ac hV_deriv hVT₀ hxs_close ↦ ?_⟩
  let W : ℝ → ℝ := fun t ↦ B.lyapunovQuadratic (V t - x₀)
  have hW_ac : ∀ tf ≥ T₀, AbsolutelyContinuousOnInterval W T₀ tf := fun tf htf ↦
    ac_lyapunovQuadratic_sub B hB x₀ (hV_ac tf htf)
  have hW_deriv_pt : ∀ s : ℝ, ∀ v' : EuclideanSpace ℝ (Fin 3),
      HasDerivAt V v' s → HasDerivAt W (2 * B.lyapunovBilinForm (V s - x₀) v') s :=
    fun s v' hd ↦ by
      obtain ⟨L, hL, hL_eq⟩ := hB.exists_hasFDerivAt_lyapunovQuadratic (V s - x₀)
      simpa only [W, Function.comp_def, hL_eq] using hL.comp_hasDerivAt s (hd.sub_const x₀)
  have hW_ineq : ∀ s : ℝ, W s ≤ Bbar →
      HasDerivAt V (gateField p (xs s) (V s)) s →
      deriv W s ≤ -μ * W s + Cq * diffXS (xs s) ^ 2 := fun s hWs hd ↦ by
    rw [(hW_deriv_pt s _ hd).deriv]
    set u : EuclideanSpace ℝ (Fin 3) := V s - x₀
    have hu_norm : ‖u‖ ≤ ρ / 2 :=
      le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hWs) hc₁) (by positivity)
    have hu_lt : dist (V s) x₀ < ρ₁ := by
      rw [dist_eq_norm]
      exact hu_norm.trans_lt ((half_lt_self hρ).trans_le (min_le_right r ρ₁))
    set wnl : EuclideanSpace ℝ (Fin 3) := gateField p xs_lim (V s) - B u
    set q : EuclideanSpace ℝ (Fin 3) := gateField p (xs s) (V s) - gateField p xs_lim (V s)
    have hwnl : ‖wnl‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
      simpa only [wnl, hf0, sub_zero, u] using hrem hu_lt
    have hq : ‖q‖ ≤ diffXS (xs s) := norm_gateField_sub_le p (xs s) xs_lim (V s)
    have hW'_eq : 2 * B.lyapunovBilinForm u (gateField p (xs s) (V s)) =
        -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u wnl + 2 * B.lyapunovBilinForm u q := by
      rw [show gateField p (xs s) (V s) = B u + (wnl + q) by simp [wnl, q],
        hB.lyapunovBilinForm_add_right, hB.lyapunovBilinForm_add_right, mul_add, mul_add,
        hB.two_mul_lyapunovBilinForm_apply]
      ring
    have h1 : 2 * B.lyapunovBilinForm u wnl ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      calc 2 * B.lyapunovBilinForm u wnl ≤ 2 * (c₂ * ‖u‖ * ‖wnl‖) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hub u wnl)) (by norm_num)
        _ ≤ 2 * (c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖)) := by gcongr
        _ = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by field_simp [hc₂.ne']; ring
    have h2 : 2 * B.lyapunovBilinForm u q ≤ (1 / 4 : ℝ) * ‖u‖ ^ 2 + Cq * diffXS (xs s) ^ 2 := by
      have hbd : 2 * B.lyapunovBilinForm u q ≤ 2 * c₂ * ‖u‖ * diffXS (xs s) := by
        calc 2 * B.lyapunovBilinForm u q ≤ 2 * (c₂ * ‖u‖ * ‖q‖) :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hub u q)) (by norm_num)
          _ ≤ 2 * (c₂ * ‖u‖ * diffXS (xs s)) := by gcongr
          _ = 2 * c₂ * ‖u‖ * diffXS (xs s) := by ring
      have hsq : 0 ≤ (‖u‖ / 2 - 2 * c₂ * diffXS (xs s)) ^ 2 := sq_nonneg _
      dsimp only [Cq]; nlinarith
    have h3 : μ * W s ≤ (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
      have hdiv : W s / c₂ ≤ ‖u‖ ^ 2 := (div_le_iff₀ hc₂).mpr (by rw [mul_comm]; exact hup u)
      dsimp only [W, μ]; rw [show 1 / (4 * c₂) * B.lyapunovQuadratic u =
        (1 / 4) * (B.lyapunovQuadratic u / c₂) by ring]; linarith
    linarith
  have hWT₀ : W T₀ < Bbar / 2 := by
    have hsq : ‖V T₀ - x₀‖ ^ 2 < Bbar / (2 * c₂) := by
      have hlt := pow_lt_pow_left₀ (hVT₀.trans_le (min_le_right _ _)) (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hlt
    have hmul : c₂ * ‖V T₀ - x₀‖ ^ 2 < c₂ * (Bbar / (2 * c₂)) :=
      mul_lt_mul_of_pos_left hsq hc₂
    rw [show c₂ * (Bbar / (2 * c₂)) = Bbar / 2 by field_simp [hc₂.ne']] at hmul
    exact (hup (V T₀ - x₀)).trans_lt hmul
  have hW_lt_bar : ∀ t ≥ T₀, W t < Bbar := by
    intro t ht
    by_contra hnot
    have hge : Bbar ≤ W t := not_lt.mp hnot
    have hT₀_lt_t : T₀ < t := lt_of_le_of_ne ht fun heq ↦ by linarith [heq ▸ hWT₀]
    have hW_cont : ContinuousOn W (Icc T₀ t) :=
      (uIcc_of_le ht) ▸ (hW_ac t ht).continuousOn
    let S : Set ℝ := {s ∈ Icc T₀ t | Bbar ≤ W s}
    have hS_closed : IsClosed S := hW_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t_star := sInf S
    have hmem : t_star ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hge⟩ ⟨T₀, fun _ hs ↦ hs.1.1⟩
    have hT₀_lt_ts : T₀ < t_star :=
      lt_of_le_of_ne hmem.1.1 fun heq ↦ by linarith [heq ▸ hWT₀, hmem.2]
    have hlt_ts : ∀ s ∈ Ico T₀ t_star, W s < Bbar := fun s hs ↦ by
      by_contra hns
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨T₀, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hns⟩)
    have hts_le_bar : W t_star ≤ Bbar := by
      have hc : ContinuousWithinAt W (Ico T₀ t_star) t_star :=
        (hW_cont t_star hmem.1).mono fun s hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩
      have hne : (𝓝[Ico T₀ t_star] t_star).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hT₀_lt_ts]; infer_instance
      exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_ts s hs).le)
    have hWts_eq : W t_star = Bbar := le_antisymm hts_le_bar hmem.2
    obtain ⟨d, hd_pos, hWd⟩ := Metric.continuousWithinAt_iff.mp
      (hW_cont t_star hmem.1) (Bbar / 4) (by positivity)
    let a : ℝ := max T₀ (t_star - d / 2)
    have ha_T₀ : T₀ ≤ a := le_max_left _ _
    have ha_lt_ts : a < t_star := max_lt hT₀_lt_ts (by linarith)
    have ha_ge_half : ∀ s ∈ Icc a t_star, Bbar / 2 ≤ W s := fun s hs ↦ by
      have hs_Icc : s ∈ Icc T₀ t := ⟨ha_T₀.trans hs.1, hs.2.trans hmem.1.2⟩
      have hs_dist : dist s t_star < d := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
        linarith [hs.1, le_max_right T₀ (t_star - d / 2)]
      have hdist := hWd hs_Icc hs_dist
      rw [Real.dist_eq, hWts_eq] at hdist
      linarith [(abs_lt.mp hdist).1]
    have hsub_ac : AbsolutelyContinuousOnInterval W a t_star :=
      (hW_ac t ht).mono (by
        rw [uIcc_of_le ha_lt_ts.le, uIcc_of_le ht]
        exact fun s hs ↦ ⟨ha_T₀.trans hs.1, hs.2.trans hmem.1.2⟩)
    have hderiv_nonpos : ∀ᵐ s ∂volume.restrict (Icc a t_star), deriv W s ≤ 0 := by
      have hsub_ae := ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc ha_T₀ hmem.1.2) (hV_deriv t ht)
      filter_upwards [hsub_ae, ae_restrict_mem measurableSet_Icc] with s hs_d hs_m
      have hs_T₀ : T₀ ≤ s := ha_T₀.trans hs_m.1
      have hdiff_lt : diffXS (xs s) < η := by
        have h1 := hxs_eta (hxs_nn s hs_T₀) (by simpa only [Real.dist_eq] using hxs_close s hs_T₀)
        rw [Real.dist_eq, hdiff0, sub_zero, abs_of_nonneg (hdiff_nn (xs s))] at h1
        exact h1
      have hCq_le : Cq * diffXS (xs s) ^ 2 ≤ μ * Bbar / 4 := by
        have hsq := pow_le_pow_left₀ (hdiff_nn (xs s)) hdiff_lt.le 2
        rw [Real.sq_sqrt (by positivity)] at hsq
        calc Cq * diffXS (xs s) ^ 2 ≤ Cq * (μ * Bbar / (4 * Cq)) :=
              mul_le_mul_of_nonneg_left hsq hCq.le
          _ = μ * Bbar / 4 := by field_simp [hCq.ne']
      have hWs_le : W s ≤ Bbar :=
        hs_m.2.eq_or_lt.elim (fun heq ↦ heq ▸ hWts_eq.le)
          fun hlt ↦ (hlt_ts s ⟨hs_T₀, hlt⟩).le
      have hneg_le : -μ * W s ≤ -(μ * Bbar / 2) := by
        have hm := mul_le_mul_of_nonpos_left (ha_ge_half s hs_m) (neg_nonpos.mpr hμ.le)
        linarith
      linarith [hW_ineq s hWs_le hs_d, hneg_le, hCq_le, mul_pos hμ hBbar]
    have hint : W t_star - W a ≤ 0 := by
      rw [← AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hsub_ac,
        ← intervalIntegral.integral_zero (a := a) (b := t_star)]
      exact intervalIntegral.integral_mono_ae_restrict ha_lt_ts.le
        (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hsub_ac)
        intervalIntegrable_const hderiv_nonpos
    linarith [hlt_ts a ⟨ha_T₀, ha_lt_ts⟩, hWts_eq]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hnorm_lt : ‖V t - x₀‖ < ρ / 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity)
        (lt_of_mul_lt_mul_left ((hlow _).trans_lt (hW_lt_bar t ht)) hc₁.le)
    exact hnorm_lt.trans_le ((half_le_self hρ.le).trans (min_le_left r ρ₁))
  · have hdiff_tend : Tendsto (fun t ↦ diffXS (xs t)) atTop (𝓝 0) := by
      have hmem : ∀ᶠ t in atTop, xs t ∈ Set.Ici 0 :=
        (eventually_ge_atTop T₀).mono fun t ht ↦ hxs_nn t ht
      have hc := hdiff_cont.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxs_tend hmem)
      simpa only [Function.comp_def, hdiff0] using hc
    have hW_tend : Tendsto W atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let η₁ : ℝ := Real.sqrt (μ * (ε / 2) / Cq)
      have hη₁ : 0 < η₁ := by positivity
      obtain ⟨T₁_raw, hT₁_raw⟩ := Metric.tendsto_atTop.mp hdiff_tend η₁ hη₁
      let T₁ : ℝ := max T₀ T₁_raw
      have hT₁_T₀ : T₀ ≤ T₁ := le_max_left _ _
      have hexp_tend : Tendsto (fun t : ℝ ↦ Real.exp (-μ * (t - T₁)) * Bbar) atTop (𝓝 0) := by
        have hsub_top : Tendsto (fun t : ℝ ↦ t - T₁) atTop atTop :=
          tendsto_atTop_add_const_right _ (-T₁) tendsto_id
        have hneg_bot : Tendsto (fun t : ℝ ↦ -μ * (t - T₁)) atTop atBot :=
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ)).comp hsub_top
        simpa only [Function.comp_def, zero_mul] using
          (Real.tendsto_exp_atBot.comp hneg_bot).mul_const Bbar
      obtain ⟨T₂_raw, hT₂_raw⟩ := Metric.tendsto_atTop.mp hexp_tend (ε / 2) (half_pos hε)
      refine ⟨max T₁ T₂_raw, fun t ht ↦ ?_⟩
      have ht_T₁ : T₁ ≤ t := (le_max_left _ _).trans ht
      have ht_T₀ : T₀ ≤ t := hT₁_T₀.trans ht_T₁
      have hW_ac_sub : AbsolutelyContinuousOnInterval W T₁ t :=
        (hW_ac t ht_T₀).mono (by
          rw [uIcc_of_le ht_T₁, uIcc_of_le ht_T₀]
          exact Icc_subset_Icc_left hT₁_T₀)
      let Φ : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * W s
      have hΦ_ac : AbsolutelyContinuousOnInterval Φ T₁ t :=
        (ac_exp_mul μ T₁ t).mul hW_ac_sub
      have hΦ_deriv_le : ∀ᵐ s ∂volume.restrict (Icc T₁ t),
          deriv Φ s ≤ Real.exp (μ * s) * (μ * (ε / 2)) := by
        have hsub_ae := ae_restrict_of_ae_restrict_of_subset
          (Icc_subset_Icc_left hT₁_T₀) (hV_deriv t ht_T₀)
        filter_upwards [hsub_ae, ae_restrict_mem measurableSet_Icc] with s hs_d hs_m
        have hs_T₁ : T₁ ≤ s := hs_m.1
        have hs_T₀ : T₀ ≤ s := hT₁_T₀.trans hs_T₁
        have hdiff_lt : diffXS (xs s) < η₁ := by
          have hd := hT₁_raw s ((le_max_right T₀ T₁_raw).trans hs_T₁)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hdiff_nn (xs s))] at hd
          exact hd
        have hCq_le : Cq * diffXS (xs s) ^ 2 ≤ μ * (ε / 2) := by
          have hsq := pow_le_pow_left₀ (hdiff_nn (xs s)) hdiff_lt.le 2
          rw [Real.sq_sqrt (by positivity)] at hsq
          calc Cq * diffXS (xs s) ^ 2 ≤ Cq * (μ * (ε / 2) / Cq) :=
                mul_le_mul_of_nonneg_left hsq hCq.le
            _ = μ * (ε / 2) := by field_simp [hCq.ne']
        have hW_d := hW_deriv_pt s _ hs_d
        have hW_der : HasDerivAt W (deriv W s) s := by rwa [← hW_d.deriv] at hW_d
        have hExp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (μ * r)) (μ * Real.exp (μ * s)) s := by
          have hc := (Real.hasDerivAt_exp (μ * s)).comp s ((hasDerivAt_id s).const_mul μ)
          exact hc.congr_deriv (by simp; ring)
        have hΦ_d : HasDerivAt Φ (Real.exp (μ * s) * (deriv W s + μ * W s)) s :=
          (hExp_d.mul hW_der).congr_deriv (by ring)
        rw [hΦ_d.deriv]
        have hineq := hW_ineq s (hW_lt_bar s hs_T₀).le hs_d
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      have hrhs_int :
          IntervalIntegrable (fun s : ℝ ↦ Real.exp (μ * s) * (μ * (ε / 2))) volume T₁ t :=
        ((Real.continuous_exp.comp (by fun_prop)).mul_const (μ * (ε / 2))).intervalIntegrable
          T₁ t
      have hint_rhs : (∫ s in T₁..t, Real.exp (μ * s) * (μ * (ε / 2))) =
          (ε / 2) * Real.exp (μ * t) - (ε / 2) * Real.exp (μ * T₁) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ ↦ (ε / 2) * Real.exp (μ * s)) (fun s _ ↦ ?_) hrhs_int
        have hc := ((Real.hasDerivAt_exp (μ * s)).comp s
          ((hasDerivAt_id s).const_mul μ)).const_mul (ε / 2)
        exact hc.congr_deriv (by simp; ring)
      have h_int_Φ : Φ t - Φ T₁ ≤ (ε / 2) * Real.exp (μ * t) := by
        have hmono := intervalIntegral.integral_mono_ae_restrict ht_T₁
          (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hΦ_ac) hrhs_int hΦ_deriv_le
        rw [AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hΦ_ac, hint_rhs] at hmono
        linarith [mul_pos (half_pos hε) (Real.exp_pos (μ * T₁))]
      have hΦ_le : Real.exp (μ * t) * W t ≤
          Real.exp (μ * T₁) * Bbar + (ε / 2) * Real.exp (μ * t) := by
        have hWT₁_le : W T₁ ≤ Bbar := (hW_lt_bar T₁ hT₁_T₀).le
        have h1 : Real.exp (μ * T₁) * W T₁ ≤ Real.exp (μ * T₁) * Bbar :=
          mul_le_mul_of_nonneg_left hWT₁_le (Real.exp_pos _).le
        dsimp only [Φ] at h_int_Φ
        linarith
      have hWt_le : W t ≤ Real.exp (-μ * (t - T₁)) * Bbar + ε / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hΦ_le (Real.exp_pos (-(μ * t))).le
        have he1 : Real.exp (-(μ * t)) * (Real.exp (μ * t) * W t) = W t := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        have he2 : Real.exp (-(μ * t)) * (Real.exp (μ * T₁) * Bbar +
            (ε / 2) * Real.exp (μ * t)) =
            Real.exp (-μ * (t - T₁)) * Bbar + ε / 2 := by
          rw [mul_add, ← mul_assoc, ← Real.exp_add,
            show -(μ * t) + μ * T₁ = -μ * (t - T₁) by ring]
          congr 1; rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        rwa [he1, he2] at hmul
      have hexp_lt : Real.exp (-μ * (t - T₁)) * Bbar < ε / 2 := by
        have h2 := hT₂_raw t ((le_max_right T₁ T₂_raw).trans ht)
        simpa only [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (Real.exp_pos _) hBbar)] using h2
      have hWt_nn : 0 ≤ W t := ContinuousLinearMap.lyapunovQuadratic_nonneg B (V t - x₀)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hWt_nn]
      linarith
    have hnorm_sq_tend : Tendsto (fun t ↦ ‖V t - x₀‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun t ↦ sq_nonneg _)
        (fun t ↦ (le_div_iff₀' hc₁).mpr (hlow (V t - x₀)))
        (by simpa only [zero_div] using hW_tend.div_const c₁)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hnorm_sq_tend (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hsq := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hsq
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq

/-- **Local 3D stability and convergence for `gateTrajectory` under `x_s^v(t) → x_s` (remark,
lines 723–725)**: when `statState p xs_lim` avoids all firing thresholds, trajectories of `p`
starting within `δ` of `statState p xs_lim` under nonnegative measurable inputs `x_s^v(t) → xs_lim`
satisfying `|x_s^v(t) - xs_lim| < δ_xs` remain in the open `r`-ball on every `[0, t_f]` and
converge globally to `statState p xs_lim`. -/
theorem exists_ball_tendsto_gateTrajectory_statState_of_tendsto_control (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE_lip : LipschitzWith KE (responseE p)) (hI_lip : LipschitzWith KI (responseI p))
    (hT_lip : LipschitzWith KT (responseT p)) {xs_lim : ℝ} (hxs_lim_nn : 0 ≤ xs_lim)
    (hE : statState p xs_lim 0 ≠ p.vuE) (hI : statState p xs_lim 1 ≠ p.vuI)
    (hT : statState p xs_lim 2 ≠ p.vuT) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ δ_xs > (0 : ℝ),
      ∀ (xs : ℝ → ℝ), (∀ tf ≥ 0, AEStronglyMeasurable xs (volume.restrict (Icc 0 tf))) →
        (∀ t ≥ 0, 0 ≤ xs t) → Tendsto xs atTop (𝓝 xs_lim) →
        (∀ t ≥ 0, |xs t - xs_lim| < δ_xs) →
        ∀ v₀ : EuclideanSpace ℝ (Fin 3), ‖v₀ - statState p xs_lim‖ < δ →
          ∃ V : ℝ → EuclideanSpace ℝ (Fin 3),
            V 0 = v₀ ∧
            (∀ {tf : ℝ} (htf : 0 ≤ tf)
              (hxs_mf : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
              (hxs_nnf : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t),
              EqOn (gateTrajectory p hE_lip hI_lip hT_lip htf xs hxs_mf hxs_nnf v₀) V
                (Icc 0 tf)) ∧
            (∀ t ≥ 0, ‖V t - statState p xs_lim‖ < r) ∧
            Tendsto V atTop (𝓝 (statState p xs_lim)) := by
  obtain ⟨δ, hδ, δ_xs, hδ_xs, hstab⟩ :=
    exists_ball_tendsto_statState_of_tendsto_control p hxs_lim_nn hE hI hT hr
  refine ⟨δ, hδ, δ_xs, hδ_xs, fun xs hxs_m hxs_nn hxs_tend hxs_close v₀ hv₀ ↦ ?_⟩
  have hxs_ae : ∀ tf ≥ 0, ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t := fun tf _ ↦
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ hxs_nn t ht.1)
  let sol : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) := fun N ↦
    gateTrajectory p hE_lip hI_lip hT_lip (Nat.cast_nonneg N) xs
      (hxs_m N (Nat.cast_nonneg N)) (hxs_ae N (Nat.cast_nonneg N)) v₀
  have hcar (N : ℕ) := isCaratheodoryLipschitzOn_gateField p hE_lip hI_lip hT_lip
    (Nat.cast_nonneg N) xs (hxs_m N (Nat.cast_nonneg N)) (hxs_ae N (Nat.cast_nonneg N))
  have hsol_agree : ∀ m n : ℕ, m ≤ n → EqOn (sol n) (sol m) (Icc 0 m) := by
    intro m n hmn
    refine (hcar m).eqOn_forwardSol_of_eq_add_intervalIntegral
      ((continuousOn_gateTrajectory p hE_lip hI_lip hT_lip (Nat.cast_nonneg n) xs
        (hxs_m n (Nat.cast_nonneg n)) _ v₀).mono (Icc_subset_Icc_right (Nat.cast_le.mpr hmn)))
      fun t ht ↦ ?_
    exact gateTrajectory_eq_add_intervalIntegral p hE_lip hI_lip hT_lip (Nat.cast_nonneg n)
      xs (hxs_m n (Nat.cast_nonneg n)) _ v₀ ⟨ht.1, ht.2.trans (Nat.cast_le.mpr hmn)⟩
  let V : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ sol (Nat.ceil t) t
  have hV_eq_sol : ∀ N : ℕ, EqOn V (sol N) (Icc 0 N) := fun N t ht ↦
    (hsol_agree (Nat.ceil t) N (Nat.ceil_le.mpr ht.2) ⟨ht.1, Nat.le_ceil t⟩).symm
  have hV_eq_gate : ∀ {tf : ℝ} (htf : 0 ≤ tf)
      (hxs_mf : AEStronglyMeasurable xs (volume.restrict (Icc 0 tf)))
      (hxs_nnf : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ xs t),
      EqOn (gateTrajectory p hE_lip hI_lip hT_lip htf xs hxs_mf hxs_nnf v₀) V (Icc 0 tf) := by
    intro tf htf hxs_mf hxs_nnf
    obtain ⟨N, hN⟩ := exists_nat_ge tf
    have hcar_tf := isCaratheodoryLipschitzOn_gateField p hE_lip hI_lip hT_lip htf xs hxs_mf hxs_nnf
    have hV_cont_tf : ContinuousOn V (Icc 0 tf) :=
      (continuousOn_gateTrajectory p hE_lip hI_lip hT_lip (Nat.cast_nonneg N) xs
        (hxs_m N (Nat.cast_nonneg N)) _ v₀).congr (hV_eq_sol N) |>.mono (Icc_subset_Icc_right hN)
    refine ((hcar_tf.eqOn_forwardSol_of_eq_add_intervalIntegral hV_cont_tf fun s hs ↦ ?_).symm)
    have hsN : s ∈ Icc 0 (N : ℝ) := ⟨hs.1, hs.2.trans hN⟩
    rw [hV_eq_sol N hsN]
    dsimp only [sol]
    rw [gateTrajectory_eq_add_intervalIntegral p hE_lip hI_lip hT_lip (Nat.cast_nonneg N) xs
      (hxs_m N (Nat.cast_nonneg N)) _ v₀ hsN]
    congr 1
    refine intervalIntegral.integral_congr fun r hr_mem ↦ ?_
    rw [uIcc_of_le hs.1] at hr_mem
    exact congrArg (fun u ↦ gateField p (xs r) u)
      (hV_eq_sol N ⟨hr_mem.1, hr_mem.2.trans hsN.2⟩).symm
  have hV_pair : ∀ tf ≥ 0, AbsolutelyContinuousOnInterval V 0 tf ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 tf), HasDerivAt V (gateField p (xs t) (V t)) t := by
    intro tf htf
    have hcar_tf := isCaratheodoryLipschitzOn_gateField p hE_lip hI_lip hT_lip htf xs
      (hxs_m tf htf) (hxs_ae tf htf)
    have hV_cont_tf : ContinuousOn V (Icc 0 tf) :=
      (continuousOn_gateTrajectory p hE_lip hI_lip hT_lip htf xs
        (hxs_m tf htf) (hxs_ae tf htf) v₀).congr
        (hV_eq_gate htf (hxs_m tf htf) (hxs_ae tf htf)).symm
    have hg_int := hcar_tf.integrableOn_comp hV_cont_tf
    refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      htf hg_int).mpr fun s hs ↦ ?_
    have heq := (hV_eq_gate htf (hxs_m tf htf) (hxs_ae tf htf) hs).symm
    rw [heq, gateTrajectory_eq_add_intervalIntegral p hE_lip hI_lip hT_lip htf xs
      (hxs_m tf htf) (hxs_ae tf htf) v₀ hs,
      show V 0 = v₀ by simp [V, sol]]
    congr 1
    refine intervalIntegral.integral_congr fun r hr_mem ↦ ?_
    rw [uIcc_of_le hs.1] at hr_mem
    exact congrArg (fun u ↦ gateField p (xs r) u)
      (hV_eq_gate htf (hxs_m tf htf) (hxs_ae tf htf) ⟨hr_mem.1, hr_mem.2.trans hs.2⟩)
  have hV0 : V 0 = v₀ := by simp [V, sol]
  obtain ⟨hball, htend⟩ := hstab xs V le_rfl hxs_nn hxs_tend
    (fun tf htf ↦ (hV_pair tf htf).1) (fun tf htf ↦ (hV_pair tf htf).2)
    (by rwa [hV0]) hxs_close
  exact ⟨V, hV0, fun {tf} htf hxs_mf hxs_nnf ↦ hV_eq_gate htf hxs_mf hxs_nnf, hball, htend⟩

end TimeDependentStability

end Papers.arxiv_2501_14821
