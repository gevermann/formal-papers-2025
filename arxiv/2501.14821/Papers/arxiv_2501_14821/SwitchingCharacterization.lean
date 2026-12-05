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

public import Papers.arxiv_2501_14821.PontryaginBangBang

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Gate Control Theory of Pain: Switching Time Characterization and Excitatory Profile

Formalizes Section 4 (`eq:uniqueotimalcontrolcontrol2`, Theorem
`teo:caracterizacioninstanteotimocambio` / `eq:characterizationoptimaltimechange`, and the
explicit piecewise-exponential formula for `V_E*(t)`, lines 1074–1142) of Gregorio Díaz and
Jesús Ildefonso Díaz, *"A bang-bang optimal control for a nonlinear system modeling the Gate
Control Theory of Pain"* (`arXiv:2501.14821`), under standard Lean axioms.

## Main declarations

* `bangBangControl`, `bangBangControl_def`, `bangBangControl_of_lt`, `bangBangControl_of_le`,
  `bangBangControl_eq_sign_of_ne`, `isAdmissibleControl_bangBangControl`: two-level bang-bang
  switching control family `x_s^*(\cdot; t_*)` and its `Real.sign` form
  (`eq:uniqueotimalcontrolcontrol2`).
* `bangBangTrajectory`, `bangBangCost`, `integral_mul_gST_bangBangControl`,
  `bangBangCost_eq_sub_affine`, `hasDerivAt_neg_Q_integral_bangBang`: switched state trajectory,
  closed-form control-reward splitting, and derivative of `-Q ∫ g_{sT}(x_s)` with the repaired
  `+Q (g_{sT}(\overline{x_s}) - g_{sT}(\underline{x_s}))` sign.
* `characterization_optimalSwitchingTime_of_hasDerivAt`: derivative-based optimality condition.
* `existsUnique_bangBangVariation`, `bangBangVariation`,
  `hasDerivAt_bangBangTrajectory_of_contDiff`, `hasDerivAt_bangBangIntegralSq_of_contDiff`,
  `characterization_optimalSwitchingTime`, `optimalControl_switching_characterization`:
  rigorous sensitivity ODE proof of Theorem 6 (`teo:caracterizacioninstanteotimocambio`) under
  `ContDiff ℝ 1` responses, and combined Theorem 5 + Theorem 6 characterization.
* `bangBangTrajectory_zero_piecewise`, `bangBangTrajectory_zero_piecewise_rest`: explicit
  piecewise-exponential formula for `V_E*(t)` on `[0, t_*]` and `(t_*, t_f]`.

## Formalization Notes

See `Papers/arxiv_2501_14821/README.md` on `eq:characterizationoptimaltimechange`, branch order in
`eq:bangbangcasioptimo`, and explicit `ContDiff ℝ 1` / `LipschitzWith` regularity hypotheses.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2501_14821

/-! ### 1. Bang-bang switching family and closed-form cost splitting -/

section SwitchingFamily

/-- Two-level bang-bang control switching from `obj.xsMin` on `(-∞, tStar)` to `obj.xsMax` on
`[tStar, ∞)` (`eq:uniqueoptimalcontrolcontrol`). -/
@[expose] noncomputable def bangBangControl (obj : PainControlObjective) (tStar t : ℝ) : ℝ :=
  if t < tStar then obj.xsMin else obj.xsMax

/-- Definitional unfolding of `bangBangControl`. -/
theorem bangBangControl_def (obj : PainControlObjective) (tStar t : ℝ) :
    bangBangControl obj tStar t = if t < tStar then obj.xsMin else obj.xsMax := rfl

/-- Evaluation of `bangBangControl` strictly before the switching time `tStar`. -/
@[simp, grind =]
theorem bangBangControl_of_lt (obj : PainControlObjective) {tStar t : ℝ} (h : t < tStar) :
    bangBangControl obj tStar t = obj.xsMin := by
  rw [bangBangControl_def, ite_eq_left_iff]; exact fun hnot ↦ absurd h hnot

/-- Evaluation of `bangBangControl` at or after the switching time `tStar`. -/
@[simp, grind =]
theorem bangBangControl_of_le (obj : PainControlObjective) {tStar t : ℝ} (h : tStar ≤ t) :
    bangBangControl obj tStar t = obj.xsMax := by
  rw [bangBangControl_def, ite_eq_right_iff]; exact fun hlt ↦ absurd hlt (not_lt.mpr h)

/-- Alternative `Real.sign` representation of `bangBangControl` away from `tStar`
(`eq:uniqueotimalcontrolcontrol2`). -/
theorem bangBangControl_eq_sign_of_ne (obj : PainControlObjective) {tStar t : ℝ}
    (hne : t ≠ tStar) :
    bangBangControl obj tStar t =
      ((obj.xsMax - obj.xsMin) / 2) * (1 + Real.sign (t - tStar)) + obj.xsMin := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [bangBangControl_of_lt obj hlt, Real.sign_of_neg (sub_neg.mpr hlt)]; ring
  · rw [bangBangControl_of_le obj hgt.le, Real.sign_of_pos (sub_pos.mpr hgt)]; ring

/-- Every bang-bang switching control `bangBangControl obj tStar` is admissible. -/
theorem isAdmissibleControl_bangBangControl (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (tStar : ℝ) :
    IsAdmissibleControl obj (bangBangControl obj tStar) := by
  rw [isAdmissibleControl_iff]
  refine ⟨?_, Eventually.of_forall fun t ↦ ?_⟩
  · have hmeas : Measurable (bangBangControl obj tStar) := by
      rw [show bangBangControl obj tStar = fun t ↦ if t < tStar then obj.xsMin else obj.xsMax
        from funext (bangBangControl_def obj tStar)]
      exact Measurable.ite measurableSet_Iio measurable_const measurable_const
    exact hmeas.aestronglyMeasurable
  · by_cases ht : t < tStar
    · rw [bangBangControl_of_lt obj ht]; exact ⟨le_rfl, hobj.xs_le⟩
    · rw [bangBangControl_of_le obj (not_lt.mp ht)]; exact ⟨hobj.xs_le, le_rfl⟩

/-- State trajectory driven by `bangBangControl obj tStar`. -/
@[expose] noncomputable def bangBangTrajectory (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3))
    (tStar : ℝ) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  controlledTrajectory p hE hI hT obj v₀ (bangBangControl obj tStar)
    (isAdmissibleControl_bangBangControl obj tStar)

/-- Definitional unfolding of `bangBangTrajectory`. -/
theorem bangBangTrajectory_def (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) (tStar : ℝ) :
    bangBangTrajectory p hE hI hT obj v₀ tStar =
      controlledTrajectory p hE hI hT obj v₀ (bangBangControl obj tStar)
        (isAdmissibleControl_bangBangControl obj tStar) := rfl

/-- Evaluation formula for `bangBangTrajectory`. -/
@[simp, grind =]
theorem bangBangTrajectory_apply (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) (tStar t : ℝ) :
    bangBangTrajectory p hE hI hT obj v₀ tStar t =
      controlledTrajectory p hE hI hT obj v₀ (bangBangControl obj tStar)
        (isAdmissibleControl_bangBangControl obj tStar) t := rfl

/-- Objective cost `\mathbb{J}_{V_0}(x_s^*(\cdot; t_*))` along a bang-bang control. -/
@[expose] noncomputable def bangBangCost (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3))
    (tStar : ℝ) : ℝ :=
  painCost p hE hI hT obj v₀ (bangBangControl obj tStar)
    (isAdmissibleControl_bangBangControl obj tStar)

/-- Definitional unfolding of `bangBangCost`. -/
theorem bangBangCost_def (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) (tStar : ℝ) :
    bangBangCost p hE hI hT obj v₀ tStar =
      painCost p hE hI hT obj v₀ (bangBangControl obj tStar)
        (isAdmissibleControl_bangBangControl obj tStar) := rfl

/-- Evaluation formula for `bangBangCost` in `simp`-normal form. -/
@[simp, grind =]
theorem bangBangCost_apply (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) (tStar : ℝ) :
    bangBangCost p hE hI hT obj v₀ tStar =
      (∫ σ in (0 : ℝ)..obj.tf,
          (2 : ℝ)⁻¹ * (controlledTrajectory p hE hI hT obj v₀ (bangBangControl obj tStar)
            (isAdmissibleControl_bangBangControl obj tStar) σ 2) ^ 2 -
            obj.Q * p.gST (bangBangControl obj tStar σ)) +
        obj.S (controlledTrajectory p hE hI hT obj v₀ (bangBangControl obj tStar)
          (isAdmissibleControl_bangBangControl obj tStar) obj.tf 2) := by
  rw [bangBangCost_def, painCost_apply, painCostFromTraj_apply]

private lemma ae_ne_singleton (t₀ : ℝ) : ∀ᵐ r : ℝ, r ≠ t₀ := by
  simp [ae_iff, measure_singleton]

private lemma intervalIntegrable_gST_bangBang (p : GateControlSystem)
    (obj : PainControlObjective) {tStar : ℝ} (htStar : tStar ∈ Icc 0 obj.tf) :
    IntervalIntegrable (fun σ ↦ obj.Q * p.gST (bangBangControl obj tStar σ)) volume 0 obj.tf ∧
    IntervalIntegrable (fun σ ↦ obj.Q * p.gST (bangBangControl obj tStar σ)) volume 0 tStar ∧
    IntervalIntegrable (fun σ ↦ obj.Q * p.gST (bangBangControl obj tStar σ))
      volume tStar obj.tf := by
  have hi1 : IntervalIntegrable
      (fun σ ↦ obj.Q * p.gST (bangBangControl obj tStar σ)) volume 0 tStar :=
    (intervalIntegrable_const (c := obj.Q * p.gST obj.xsMin)).congr_ae <| by
      filter_upwards [ae_restrict_of_ae (ae_ne_singleton tStar),
        ae_restrict_mem measurableSet_uIoc] with σ hne hmem
      rw [uIoc_of_le htStar.1] at hmem
      exact congrArg (obj.Q * p.gST ·)
        (bangBangControl_of_lt obj (lt_of_le_of_ne hmem.2 hne)).symm
  have hi2 : IntervalIntegrable
      (fun σ ↦ obj.Q * p.gST (bangBangControl obj tStar σ)) volume tStar obj.tf :=
    (intervalIntegrable_const (c := obj.Q * p.gST obj.xsMax)).congr fun σ hmem ↦ by
      rw [uIoc_of_le htStar.2] at hmem
      exact congrArg (obj.Q * p.gST ·) (bangBangControl_of_le obj hmem.1.le).symm
  exact ⟨hi1.trans hi2, hi1, hi2⟩

/-- Closed-form evaluation of the control-reward integral along `bangBangControl obj tStar`
for `tStar ∈ [0, obj.tf]`. -/
theorem integral_mul_gST_bangBangControl (p : GateControlSystem) (obj : PainControlObjective)
    {tStar : ℝ} (htStar : tStar ∈ Icc 0 obj.tf) :
    (∫ σ in (0 : ℝ)..obj.tf, obj.Q * p.gST (bangBangControl obj tStar σ)) =
      obj.Q * obj.tf * p.gST obj.xsMax -
        obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) * tStar := by
  obtain ⟨_, hi1, hi2⟩ := intervalIntegrable_gST_bangBang p obj htStar
  have h1 : (∫ σ in (0 : ℝ)..tStar, obj.Q * p.gST (bangBangControl obj tStar σ)) =
      tStar * (obj.Q * p.gST obj.xsMin) := by
    refine (intervalIntegral.integral_congr_ae (g := fun _ ↦ obj.Q * p.gST obj.xsMin) ?_).trans
      (by simp; ring)
    filter_upwards [ae_ne_singleton tStar] with σ hne hm
    rw [uIoc_of_le htStar.1] at hm; rw [bangBangControl_of_lt obj (lt_of_le_of_ne hm.2 hne)]
  have h2 : (∫ σ in tStar..obj.tf, obj.Q * p.gST (bangBangControl obj tStar σ)) =
      (obj.tf - tStar) * (obj.Q * p.gST obj.xsMax) := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ obj.Q * p.gST obj.xsMax)
      fun σ hm ↦ ?_).trans (by rw [intervalIntegral.integral_const, smul_eq_mul])
    rw [uIcc_of_le htStar.2] at hm; rw [bangBangControl_of_le obj hm.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2]; ring

/-- Exact splitting of `bangBangCost` into state quadratic cost, affine switching-time term,
constant terminal-horizon term, and terminal penalty `S(V_T(t_f))`. -/
theorem bangBangCost_eq_sub_affine (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) {tStar : ℝ} (htStar : tStar ∈ Icc 0 obj.tf) :
    bangBangCost p hE hI hT obj v₀ tStar =
      (∫ σ in (0 : ℝ)..obj.tf,
          (1 / 2 : ℝ) * (bangBangTrajectory p hE hI hT obj v₀ tStar σ 2) ^ 2) +
        obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) * tStar -
        obj.Q * obj.tf * p.gST obj.xsMax +
        obj.S (bangBangTrajectory p hE hI hT obj v₀ tStar obj.tf 2) := by
  have hV_cont : ContinuousOn (bangBangTrajectory p hE hI hT obj v₀ tStar) (Icc 0 obj.tf) := by
    rw [bangBangTrajectory_def, controlledTrajectory_def]
    exact continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le _
      (isAdmissibleControl_bangBangControl obj tStar).1
      (isAdmissibleControl_bangBangControl obj tStar).ae_nonneg v₀
  have hsq_int : IntervalIntegrable
      (fun σ ↦ (1 / 2 : ℝ) * (bangBangTrajectory p hE hI hT obj v₀ tStar σ 2) ^ 2)
      volume 0 obj.tf :=
    (continuousOn_const.mul (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp_continuousOn
      hV_cont).pow 2)).intervalIntegrable_of_Icc hobj.tf_pos.le
  obtain ⟨hg_int, _, _⟩ := intervalIntegrable_gST_bangBang p obj htStar
  rw [bangBangCost_def, painCost_def, painCostFromTraj_def]
  change (∫ σ in (0 : ℝ)..obj.tf,
      (1 / 2 : ℝ) * (bangBangTrajectory p hE hI hT obj v₀ tStar σ 2) ^ 2 -
        obj.Q * p.gST (bangBangControl obj tStar σ)) +
      obj.S (bangBangTrajectory p hE hI hT obj v₀ tStar obj.tf 2) = _
  rw [intervalIntegral.integral_sub hsq_int hg_int, integral_mul_gST_bangBangControl p obj htStar]
  ring

/-- Derivative of the negated control-reward integral wrt switching time `s` on `(0, obj.tf)`,
establishing the repaired `+ Q (g_{sT}(\overline{x_s}) - g_{sT}(\underline{x_s}))` sign. -/
theorem hasDerivAt_neg_Q_integral_bangBang (p : GateControlSystem) (obj : PainControlObjective)
    {tStar : ℝ} (htStar : tStar ∈ Set.Ioo 0 obj.tf) :
    HasDerivAt (fun s ↦ -∫ σ in (0 : ℝ)..obj.tf, obj.Q * p.gST (bangBangControl obj s σ))
      (obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin)) tStar := by
  let c : ℝ := obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin)
  have hd : HasDerivAt (fun s ↦ -(obj.Q * obj.tf * p.gST obj.xsMax) + c * s) c tStar := by
    simpa only [zero_add, mul_one] using
      (hasDerivAt_const tStar (-(obj.Q * obj.tf * p.gST obj.xsMax))).fun_add
        ((hasDerivAt_id' tStar).const_mul c)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds htStar] with s hs
  rw [integral_mul_gST_bangBangControl p obj ⟨hs.1.le, hs.2.le⟩]; ring

end SwitchingFamily

/-! ### 2. Derivative-based characterization and gate-field Jacobian -/

section DerivativeCharacterization

/-- Switching-time stationarity (`eq:characterizationoptimaltimechange`, with repaired sign) given
differentiability of the state quadratic integral and terminal `V_T(t_f)`. -/
theorem characterization_optimalSwitchingTime_of_hasDerivAt (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3))
    {t_star dState dVT : ℝ} (ht_star : t_star ∈ Set.Ioo 0 obj.tf)
    (hmin : IsMinOn (bangBangCost p hE hI hT obj v₀) (Icc 0 obj.tf) t_star)
    (hdState : HasDerivAt
      (fun s ↦ ∫ σ in (0 : ℝ)..obj.tf,
        (1 / 2 : ℝ) * (bangBangTrajectory p hE hI hT obj v₀ s σ 2) ^ 2)
      dState t_star)
    (hdVT : HasDerivAt
      (fun s ↦ bangBangTrajectory p hE hI hT obj v₀ s obj.tf 2) dVT t_star) :
    dState + obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) +
      deriv obj.S (bangBangTrajectory p hE hI hT obj v₀ t_star obj.tf 2) * dVT = 0 := by
  have hloc : IsLocalMin (bangBangCost p hE hI hT obj v₀) t_star :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_star) fun _ hs ↦ hmin ⟨hs.1.le, hs.2.le⟩
  have hdS : HasDerivAt (fun s ↦ obj.S (bangBangTrajectory p hE hI hT obj v₀ s obj.tf 2))
      (deriv obj.S (bangBangTrajectory p hE hI hT obj v₀ t_star obj.tf 2) * dVT) t_star :=
    ((hobj.S_contDiff.differentiable one_ne_zero _).hasDerivAt).comp t_star hdVT
  have hdaff : HasDerivAt
      (fun s ↦ obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) * s -
        obj.Q * obj.tf * p.gST obj.xsMax)
      (obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin)) t_star := by
    simpa only [mul_one, sub_zero] using
      ((hasDerivAt_id' t_star).const_mul (obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin))).sub_const
        (obj.Q * obj.tf * p.gST obj.xsMax)
  have hdcost : HasDerivAt (bangBangCost p hE hI hT obj v₀)
      (dState + obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) +
        deriv obj.S (bangBangTrajectory p hE hI hT obj v₀ t_star obj.tf 2) * dVT) t_star := by
    refine ((hdState.fun_add hdaff).fun_add hdS).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht_star] with s hs
    linarith [bangBangCost_eq_sub_affine p hE hI hT obj v₀ ⟨hs.1.le, hs.2.le⟩]
  exact hloc.hasDerivAt_eq_zero hdcost

private noncomputable def e3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Pi.single i 1)

private noncomputable def proj3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i

private noncomputable def gateFieldJacobian (p : GateControlSystem)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  -(1 / p.tauE) • (proj3 0).smulRight (e3 0) -
    (1 / p.tauI) • (proj3 1).smulRight (e3 1) +
    (deriv (responseT p) (v 2) / p.tauI) • (proj3 2).smulRight (e3 1) +
    (deriv (responseE p) (v 0) / p.tauT) • (proj3 0).smulRight (e3 2) -
    (deriv (responseI p) (v 1) / p.tauT) • (proj3 1).smulRight (e3 2) -
    (1 / p.tauT) • (proj3 2).smulRight (e3 2)

private lemma hasFDerivAt_gateField_of_contDiff (p : GateControlSystem)
    (hE_cd : ContDiff ℝ 1 (responseE p)) (hI_cd : ContDiff ℝ 1 (responseI p))
    (hT_cd : ContDiff ℝ 1 (responseT p)) (xs : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (gateField p xs) (gateFieldJacobian p v) v := by
  have hgf : gateField p xs = fun u ↦
      ((-(u 0 - p.vE0) + p.gSE xs) * p.tauE⁻¹) • e3 0 +
      ((-(u 1 - p.vI0) + p.gLI p.xl + responseT p (u 2) +
          p.alphaCI * p.gCI (p.psi p.xl)) * p.tauI⁻¹) • e3 1 +
      ((-(u 2 - p.vT0) + p.gST xs + p.gLT p.xl + responseE p (u 0) -
          responseI p (u 1)) * p.tauT⁻¹) • e3 2 := by
    ext u i; rw [gateField_def]; fin_cases i <;> simp [e3, div_eq_mul_inv]
  have hcomp (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (k : Fin 3) :=
    ((hg.differentiable one_ne_zero (v k)).hasDerivAt).comp_hasFDerivAt v (proj3 k).hasFDerivAt
  let hp (k : Fin 3) : HasFDerivAt (proj3 k) (proj3 k) v := (proj3 k).hasFDerivAt
  have hd0 := (((hp 0).sub_const p.vE0).neg.add_const (p.gSE xs)).mul_const p.tauE⁻¹
  have hd1 := (((((hp 1).sub_const p.vI0).neg.add_const (p.gLI p.xl)).add
    (hcomp _ hT_cd 2)).add_const (p.alphaCI * p.gCI (p.psi p.xl))).mul_const p.tauI⁻¹
  have hd2 := ((((((hp 2).sub_const p.vT0).neg.add_const (p.gST xs)).add_const
    (p.gLT p.xl)).add (hcomp _ hE_cd 0)).sub (hcomp _ hI_cd 1)).mul_const p.tauT⁻¹
  rw [hgf]
  refine (((hd0.smul_const (e3 0)).add (hd1.smul_const (e3 1))).add
    (hd2.smul_const (e3 2))).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  ext i; fin_cases i <;> simp [gateFieldJacobian, e3, proj3, div_eq_mul_inv] <;> ring

private lemma continuous_fderiv_gateField (p : GateControlSystem)
    (hE_cd : ContDiff ℝ 1 (responseE p)) (hI_cd : ContDiff ℝ 1 (responseI p))
    (hT_cd : ContDiff ℝ 1 (responseT p)) (xs : ℝ) :
    Continuous (fderiv ℝ (gateField p xs)) := by
  rw [show fderiv ℝ (gateField p xs) = gateFieldJacobian p from
    funext fun v ↦ (hasFDerivAt_gateField_of_contDiff p hE_cd hI_cd hT_cd xs v).fderiv]
  have hc {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (k : Fin 3) :=
    hg.continuous_deriv_one.comp (proj3 k).continuous
  exact (((((continuous_const.sub continuous_const).add (((hc hT_cd 2).div_const _).smul
    continuous_const)).add (((hc hE_cd 0).div_const _).smul continuous_const)).sub
    (((hc hI_cd 1).div_const _).smul continuous_const)).sub continuous_const)

end DerivativeCharacterization

/-! ### 3. Variational ODE sensitivity and full Theorem 6 proof -/

section SensitivityAndTheorem6

private lemma intervalIntegrable_gateField_const (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    {tf xs a b : ℝ} {V : ℝ → EuclideanSpace ℝ (Fin 3)} (hab : a ≤ b) (ha : 0 ≤ a)
    (hb : b ≤ tf) (hV : ContinuousOn V (Icc 0 tf)) :
    IntervalIntegrable (fun r ↦ gateField p xs (V r)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    ((lipschitzWith_gateField p hE hI hT xs).continuous.comp_continuousOn
      (hV.mono (Icc_subset_Icc ha hb))).integrableOn_Icc

section SensitivityHelpers

variable (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
  (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
  (hT : LipschitzWith KT (responseT p)) (obj : PainControlObjective)
  [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3))

private lemma continuousOn_bangBangTrajectory (s : ℝ) :
    ContinuousOn (bangBangTrajectory p hE hI hT obj v₀ s) (Icc 0 obj.tf) := by
  rw [bangBangTrajectory_def, controlledTrajectory_def]
  exact continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le _
    (isAdmissibleControl_bangBangControl obj s).1
    (isAdmissibleControl_bangBangControl obj s).ae_nonneg v₀

private lemma bangBangTrajectory_eq_add_intervalIntegral (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 obj.tf) :
    bangBangTrajectory p hE hI hT obj v₀ s t = v₀ + ∫ r in (0 : ℝ)..t,
      gateField p (bangBangControl obj s r) (bangBangTrajectory p hE hI hT obj v₀ s r) := by
  rw [bangBangTrajectory_def, controlledTrajectory_def]
  exact gateTrajectory_eq_add_intervalIntegral p hE hI hT hobj.tf_pos.le _
    (isAdmissibleControl_bangBangControl obj s).1
    (isAdmissibleControl_bangBangControl obj s).ae_nonneg v₀ ht

private lemma integrableOn_gateField_bangBang (s : ℝ) :
    IntegrableOn (fun r ↦
      gateField p (bangBangControl obj s r) (bangBangTrajectory p hE hI hT obj v₀ s r))
      (Icc 0 obj.tf) :=
  (isCaratheodoryLipschitzOn_gateField p hE hI hT hobj.tf_pos.le _
    (isAdmissibleControl_bangBangControl obj s).1
    (isAdmissibleControl_bangBangControl obj s).ae_nonneg).integrableOn_comp
    (continuousOn_bangBangTrajectory p hE hI hT obj v₀ s)

private lemma bangBangTrajectory_sub_eq_integral {s a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbt : b ≤ obj.tf) :
    bangBangTrajectory p hE hI hT obj v₀ s b - bangBangTrajectory p hE hI hT obj v₀ s a =
      ∫ r in a..b,
        gateField p (bangBangControl obj s r) (bangBangTrajectory p hE hI hT obj v₀ s r) := by
  have hint := integrableOn_gateField_bangBang p hE hI hT obj v₀ s
  have hia := (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
    (hint.mono_set (Icc_subset_Icc_right (hab.trans hbt)))
  have hib := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (hint.mono_set (Icc_subset_Icc ha hbt))
  rw [bangBangTrajectory_eq_add_intervalIntegral p hE hI hT obj v₀ s ⟨ha.trans hab, hbt⟩,
    bangBangTrajectory_eq_add_intervalIntegral p hE hI hT obj v₀ s ⟨ha, hab.trans hbt⟩,
    ← intervalIntegral.integral_add_adjacent_intervals hia hib]
  abel

private lemma bangBangTrajectory_sub_eq_xsMin {s a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbs : b ≤ s) (hbt : b ≤ obj.tf) :
    bangBangTrajectory p hE hI hT obj v₀ s b - bangBangTrajectory p hE hI hT obj v₀ s a =
      ∫ r in a..b, gateField p obj.xsMin (bangBangTrajectory p hE hI hT obj v₀ s r) := by
  rw [bangBangTrajectory_sub_eq_integral p hE hI hT obj v₀ ha hab hbt]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_singleton s] with r hne hm
  rw [uIoc_of_le hab] at hm; rw [bangBangControl_of_lt obj (lt_of_le_of_ne (hm.2.trans hbs) hne)]

private lemma bangBangTrajectory_sub_eq_xsMax {s a b : ℝ} (ha : 0 ≤ a) (hsa : s ≤ a)
    (hab : a ≤ b) (hbt : b ≤ obj.tf) :
    bangBangTrajectory p hE hI hT obj v₀ s b - bangBangTrajectory p hE hI hT obj v₀ s a =
      ∫ r in a..b, gateField p obj.xsMax (bangBangTrajectory p hE hI hT obj v₀ s r) := by
  rw [bangBangTrajectory_sub_eq_integral p hE hI hT obj v₀ ha hab hbt]
  refine intervalIntegral.integral_congr fun r hm ↦ ?_
  rw [uIcc_of_le hab] at hm
  exact congrArg (fun a ↦ gateField p a (bangBangTrajectory p hE hI hT obj v₀ s r))
    (bangBangControl_of_le obj (hsa.trans hm.1))

private noncomputable def jumpField (p : GateControlSystem)
    (obj : PainControlObjective) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(p.gSE obj.xsMin - p.gSE obj.xsMax) / p.tauE, 0,
    (p.gST obj.xsMin - p.gST obj.xsMax) / p.tauT]

private lemma gateField_xsMin_sub_xsMax (p : GateControlSystem) (obj : PainControlObjective)
    (v : EuclideanSpace ℝ (Fin 3)) :
    gateField p obj.xsMin v - gateField p obj.xsMax v = jumpField p obj := by
  ext i; fin_cases i <;> simp [gateField_zero, gateField_one, gateField_two, jumpField] <;> ring

private lemma norm_gateField_bangBang_sub_le (p : GateControlSystem) (obj : PainControlObjective)
    (s s₀ r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖gateField p (bangBangControl obj s r) v - gateField p (bangBangControl obj s₀ r) v‖ ≤
      ‖jumpField p obj‖ := by
  by_cases h1 : r < s <;> by_cases h2 : r < s₀
  · simp [bangBangControl_of_lt obj h1, bangBangControl_of_lt obj h2]
  · rw [bangBangControl_of_lt obj h1, bangBangControl_of_le obj (not_lt.mp h2),
      gateField_xsMin_sub_xsMax]
  · rw [bangBangControl_of_le obj (not_lt.mp h1), bangBangControl_of_lt obj h2,
      ← neg_sub (gateField p obj.xsMin v), norm_neg, gateField_xsMin_sub_xsMax]
  · simp [bangBangControl_of_le obj (not_lt.mp h1), bangBangControl_of_le obj (not_lt.mp h2)]

private lemma bangBangTrajectory_gronwall (s s₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 obj.tf) :
    ‖bangBangTrajectory p hE hI hT obj v₀ s t -
        bangBangTrajectory p hE hI hT obj v₀ s₀ t‖ ≤
      (∫ r in (0 : ℝ)..t,
        ‖gateField p (bangBangControl obj s r) (bangBangTrajectory p hE hI hT obj v₀ s₀ r) -
          gateField p (bangBangControl obj s₀ r) (bangBangTrajectory p hE hI hT obj v₀ s₀ r)‖) *
        Real.exp (∫ _ in (0 : ℝ)..t, (gateLipschitzConst p KE KI KT : ℝ)) := by
  have heq (r : ℝ) : ∀ u ∈ Icc 0 obj.tf, bangBangTrajectory p hE hI hT obj v₀ r u =
      bangBangTrajectory p hE hI hT obj v₀ r 0 + ∫ σ in (0 : ℝ)..u,
        gateField p (bangBangControl obj r σ) (bangBangTrajectory p hE hI hT obj v₀ r σ) :=
    fun u hu ↦ by
      have h0 : bangBangTrajectory p hE hI hT obj v₀ r 0 = v₀ := by
        simp [controlledTrajectory_zero]
      rw [h0]
      exact bangBangTrajectory_eq_add_intervalIntegral p hE hI hT obj v₀ r hu
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (isCaratheodoryLipschitzOn_gateField p hE hI hT hobj.tf_pos.le (bangBangControl obj s)
      (isAdmissibleControl_bangBangControl obj s).1
      (isAdmissibleControl_bangBangControl obj s).ae_nonneg)
    (continuousOn_bangBangTrajectory p hE hI hT obj v₀ s)
    (continuousOn_bangBangTrajectory p hE hI hT obj v₀ s₀)
    (integrableOn_gateField_bangBang p hE hI hT obj v₀ s₀) (heq s) (heq s₀) t ht
  have h0 : bangBangTrajectory p hE hI hT obj v₀ s 0 -
      bangBangTrajectory p hE hI hT obj v₀ s₀ 0 = 0 := by simp [controlledTrajectory_zero]
  rwa [h0, norm_zero, zero_add] at hgr

private lemma bangBangTrajectory_eqOn_min {s s₀ : ℝ} (hs : s ∈ Icc 0 obj.tf) :
    EqOn (bangBangTrajectory p hE hI hT obj v₀ s) (bangBangTrajectory p hE hI hT obj v₀ s₀)
      (Icc 0 (min s s₀)) := by
  intro t ht
  have hgr := bangBangTrajectory_gronwall p hE hI hT obj v₀ s s₀
    ⟨ht.1, ht.2.trans ((min_le_left s s₀).trans hs.2)⟩
  have hint0 : (∫ r in (0 : ℝ)..t,
      ‖gateField p (bangBangControl obj s r) (bangBangTrajectory p hE hI hT obj v₀ s₀ r) -
        gateField p (bangBangControl obj s₀ r)
          (bangBangTrajectory p hE hI hT obj v₀ s₀ r)‖) = 0 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [ae_ne_singleton (min s s₀)] with r hne hm
    rw [uIoc_of_le ht.1] at hm; have hlt := lt_of_le_of_ne (hm.2.trans ht.2) hne
    rw [bangBangControl_of_lt obj (lt_of_lt_of_le hlt (min_le_left _ _)),
      bangBangControl_of_lt obj (lt_of_lt_of_le hlt (min_le_right _ _)), sub_self, norm_zero]
  rw [hint0, zero_mul] at hgr; exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

private lemma norm_bangBangTrajectory_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 obj.tf, ∀ s₀ ∈ Icc 0 obj.tf, ∀ t ∈ Icc 0 obj.tf,
      ‖bangBangTrajectory p hE hI hT obj v₀ s t -
        bangBangTrajectory p hE hI hT obj v₀ s₀ t‖ ≤ C * |s - s₀| := by
  let Lg : ℝ := gateLipschitzConst p KE KI KT
  refine ⟨‖jumpField p obj‖ * Real.exp (Lg * obj.tf), by positivity, fun s hs s₀ hs₀ t ht ↦ ?_⟩
  let g : ℝ → ℝ := fun r ↦
    ‖gateField p (bangBangControl obj s r) (bangBangTrajectory p hE hI hT obj v₀ s₀ r) -
      gateField p (bangBangControl obj s₀ r) (bangBangTrajectory p hE hI hT obj v₀ s₀ r)‖
  have hg_int : IntegrableOn g (Icc 0 obj.tf) :=
    (((isCaratheodoryLipschitzOn_gateField p hE hI hT hobj.tf_pos.le (bangBangControl obj s)
      (isAdmissibleControl_bangBangControl obj s).1
      (isAdmissibleControl_bangBangControl obj s).ae_nonneg).integrableOn_comp
      (continuousOn_bangBangTrajectory p hE hI hT obj v₀ s₀)).sub
      (integrableOn_gateField_bangBang p hE hI hT obj v₀ s₀)).norm
  let lo := min s s₀; let hi := max s s₀
  have hlo0 : 0 ≤ lo := le_min hs.1 hs₀.1
  have hlohi : lo ≤ hi := min_le_max
  have hhitf : hi ≤ obj.tf := max_le hs.2 hs₀.2
  have hg_ii {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ obj.tf) :
      IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hg_int.mono_set (Icc_subset_Icc ha hb))
  have hint_t := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (hg_ii le_rfl hobj.tf_pos.le le_rfl)
  have hint0 : (∫ r in (0 : ℝ)..lo, g r) = 0 :=
    (intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_ne_singleton lo] with r hne hm
      rw [uIoc_of_le hlo0] at hm; have hlt := lt_of_le_of_ne hm.2 hne; dsimp only [g]
      rw [bangBangControl_of_lt obj (lt_of_lt_of_le hlt (min_le_left _ _)),
        bangBangControl_of_lt obj (lt_of_lt_of_le hlt (min_le_right _ _)),
        sub_self, norm_zero])).trans intervalIntegral.integral_zero
  have hint_mid : (∫ r in lo..hi, g r) ≤ (hi - lo) * ‖jumpField p obj‖ := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hlohi (hg_ii hlo0 hlohi hhitf)
        intervalIntegrable_const fun r _ ↦ norm_gateField_bangBang_sub_le p obj s s₀ r _
  have hint_hi : (∫ r in hi..obj.tf, g r) = 0 :=
    (intervalIntegral.integral_congr fun r hm ↦ by
      rw [uIcc_of_le hhitf] at hm; dsimp only [g]
      rw [bangBangControl_of_le obj ((le_max_left s s₀).trans hm.1),
        bangBangControl_of_le obj ((le_max_right s s₀).trans hm.1),
        sub_self, norm_zero]).trans intervalIntegral.integral_zero
  have hint_tf : (∫ r in (0 : ℝ)..obj.tf, g r) ≤ ‖jumpField p obj‖ * |s - s₀| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_ii le_rfl (hlo0.trans hlohi) hhitf) (hg_ii (hlo0.trans hlohi) hhitf le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (hg_ii le_rfl hlo0 (hlohi.trans hhitf))
        (hg_ii hlo0 hlohi hhitf), hint0, hint_hi, zero_add, add_zero]
    exact hint_mid.trans_eq (by rw [max_sub_min_eq_abs, abs_sub_comm, mul_comm])
  have hexp_le : Real.exp (∫ _ in (0 : ℝ)..t, Lg) ≤ Real.exp (Lg * obj.tf) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    exact Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right ht.2 (NNReal.coe_nonneg _)).trans_eq (mul_comm _ _))
  exact (bangBangTrajectory_gronwall p hE hI hT obj v₀ s s₀ ht).trans <|
    (mul_le_mul (hint_t.trans hint_tf) hexp_le (Real.exp_pos _).le
      (mul_nonneg (norm_nonneg _) (abs_nonneg _))).trans_eq (by ring)

private noncomputable def clampedGateFDeriv (tStar r : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (gateField p obj.xsMax)
    (bangBangTrajectory p hE hI hT obj v₀ tStar (max 0 (min r obj.tf)))

private lemma continuous_clampedGateFDeriv (hE_cd : ContDiff ℝ 1 (responseE p))
    (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p)) (tStar : ℝ) :
    Continuous (clampedGateFDeriv p hE hI hT obj v₀ tStar) :=
  (continuous_fderiv_gateField p hE_cd hI_cd hT_cd obj.xsMax).comp
    ((continuousOn_bangBangTrajectory p hE hI hT obj v₀ tStar).comp_continuous
      (continuous_const.max (continuous_id.min continuous_const))
      fun _ ↦ ⟨le_max_left _ _, max_le hobj.tf_pos.le (min_le_right _ _)⟩)

end SensitivityHelpers

/-- **Existence and uniqueness of the bang-bang variational sensitivity trajectory `z`**:
on `[tStar, obj.tf]`, `z` solves `z'(t) = D_v f(V*(t), \overline{x_s}) z(t)` with jump initial
condition `z(tStar) = f(V*(tStar), \underline{x_s}) - f(V*(tStar), \overline{x_s})`, while
`z(t) = 0` for `t < tStar`. -/
theorem existsUnique_bangBangVariation (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (hE_cd : ContDiff ℝ 1 (responseE p)) (hI_cd : ContDiff ℝ 1 (responseI p))
    (hT_cd : ContDiff ℝ 1 (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3)) (tStar : ℝ) :
    let V := bangBangTrajectory p hE hI hT obj v₀ tStar
    let z₀ := gateField p obj.xsMin (V tStar) - gateField p obj.xsMax (V tStar)
    ∃ z : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t < tStar, z t = 0) ∧ z tStar = z₀ ∧
      (tStar ∈ Icc 0 obj.tf →
        ContinuousOn z (Icc tStar obj.tf) ∧
        AbsolutelyContinuousOnInterval z tStar obj.tf ∧
        (∀ t ∈ Icc tStar obj.tf,
          z t = z₀ + ∫ r in tStar..t, fderiv ℝ (gateField p obj.xsMax) (V r) (z r)) ∧
        (∀ t ∈ Set.Ioo tStar obj.tf,
          HasDerivAt z (fderiv ℝ (gateField p obj.xsMax) (V t) (z t)) t) ∧
        ∀ w : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn w (Icc tStar obj.tf) →
          (∀ t ∈ Icc tStar obj.tf,
            w t = z₀ + ∫ r in tStar..t, fderiv ℝ (gateField p obj.xsMax) (V r) (w r)) →
          EqOn w z (Icc tStar obj.tf)) := by
  intro V z₀
  let A := clampedGateFDeriv p hE hI hT obj v₀ tStar
  have hA_cont := continuous_clampedGateFDeriv p hE hI hT obj v₀ hE_cd hI_cd hT_cd tStar
  let b : ℝ := max tStar obj.tf
  have hlin := ODE.isCaratheodoryLipschitzOn_linear (le_max_left tStar obj.tf : tStar ≤ b)
    hA_cont.aestronglyMeasurable hA_cont.continuousOn.norm.integrableOn_Icc integrableOn_zero
  let sol := hlin.forwardSol z₀
  let z : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ if t < tStar then 0 else sol t
  have hz_lt : ∀ t < tStar, z t = 0 := fun t ht ↦ ite_eq_left_iff.mpr fun hn ↦ absurd ht hn
  have hz_ge : ∀ t, tStar ≤ t → z t = sol t :=
    fun t ht ↦ ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr ht)
  refine ⟨z, hz_lt, by rw [hz_ge tStar le_rfl]; exact hlin.forwardSol_initial z₀, fun htStar ↦ ?_⟩
  have hsub_b : Icc tStar obj.tf ⊆ Icc tStar b := Icc_subset_Icc_right (le_max_right _ _)
  have hA_eq : ∀ r ∈ Icc tStar obj.tf,
      A r = fderiv ℝ (gateField p obj.xsMax) (V r) := fun r hr ↦ by
    dsimp only [A, clampedGateFDeriv]; rw [min_eq_left hr.2, max_eq_right (htStar.1.trans hr.1)]
  have hz_cont : ContinuousOn z (Icc tStar obj.tf) :=
    ((hlin.continuousOn_forwardSol z₀).mono hsub_b).congr fun t ht ↦ hz_ge t ht.1
  have hz_ac : AbsolutelyContinuousOnInterval z tStar obj.tf :=
    ((hlin.absolutelyContinuousOnInterval_forwardSol z₀).mono
      (by rw [uIcc_of_le htStar.2, uIcc_of_le (le_max_left tStar obj.tf)]; exact hsub_b)).congr
      fun t ht ↦ by rw [uIcc_of_le htStar.2] at ht; exact (hz_ge t ht.1).symm
  have hz_int : ∀ t ∈ Icc tStar obj.tf,
      z t = z₀ + ∫ r in tStar..t, fderiv ℝ (gateField p obj.xsMax) (V r) (z r) := fun t ht ↦ by
    rw [hz_ge t ht.1]; dsimp only [A, sol]
    rw [hlin.forwardSol_eq_add_intervalIntegral z₀ t (hsub_b ht)]
    congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht.1] at hr
    rw [add_zero, show clampedGateFDeriv p hE hI hT obj v₀ tStar r = A r from rfl,
      hA_eq r ⟨hr.1, hr.2.trans ht.2⟩, hz_ge r hr.1]
  have hz_deriv : ∀ t ∈ Set.Ioo tStar obj.tf,
      HasDerivAt z (fderiv ℝ (gateField p obj.xsMax) (V t) (z t)) t := fun t ht ↦ by
    let zExt := IccExtend htStar.2 ((Icc tStar obj.tf).domRestrict z)
    let F_ext : ℝ → EuclideanSpace ℝ (Fin 3) := fun r ↦ A r (zExt r)
    have hF_cont : Continuous F_ext :=
      hA_cont.clm_apply (Continuous.Icc_extend' hz_cont.domRestrict)
    have hd := (intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable tStar t)
      (hF_cont.stronglyMeasurableAtFilter _ (𝓝 t)) hF_cont.continuousAt).const_add z₀
    have hF_eq {r : ℝ} (hrm : r ∈ Icc tStar obj.tf) :
        F_ext r = fderiv ℝ (gateField p obj.xsMax) (V r) (z r) := by
      dsimp only [F_ext, zExt]
      rw [IccExtend_of_mem htStar.2 ((Icc tStar obj.tf).domRestrict z) hrm, hA_eq r hrm]; rfl
    have hev : z =ᶠ[𝓝 t] fun r ↦ z₀ + ∫ s in tStar..r, F_ext s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      rw [hz_int r ⟨hr.1.le, hr.2.le⟩]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1.le] at hs; exact (hF_eq ⟨hs.1, hs.2.trans hr.2.le⟩).symm
    exact hF_eq ⟨ht.1.le, ht.2.le⟩ ▸ hd.congr_of_eventuallyEq hev
  refine ⟨hz_cont, hz_ac, hz_int, hz_deriv, fun w hw_cont hw_eq t ht ↦ ?_⟩
  have hlin_sub := ODE.isCaratheodoryLipschitzOn_linear htStar.2
    (hA_cont.aestronglyMeasurable.mono_set hsub_b)
    (hA_cont.continuousOn.norm.integrableOn_Icc.mono_set hsub_b) integrableOn_zero
  have hsol_rw {u : ℝ → EuclideanSpace ℝ (Fin 3)}
      (hu : ∀ r ∈ Icc tStar obj.tf,
        u r = z₀ + ∫ s in tStar..r, fderiv ℝ (gateField p obj.xsMax) (V s) (u s)) :
      ∀ r ∈ Icc tStar obj.tf, u r = z₀ + ∫ s in tStar..r, (A s (u s) + 0) := fun r hr ↦ by
    rw [hu r hr]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs; rw [hA_eq s ⟨hs.1, hs.2.trans hr.2⟩, add_zero]
  exact (hlin_sub.eqOn_forwardSol_of_eq_add_intervalIntegral hw_cont (hsol_rw hw_eq) ht).trans
    (hlin_sub.eqOn_forwardSol_of_eq_add_intervalIntegral hz_cont (hsol_rw hz_int) ht).symm

/-- Canonical variational sensitivity trajectory `z(t) = ∂V*(t; t_*)/∂t_*` for
`bangBangTrajectory`. -/
noncomputable def bangBangVariation (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (hE_cd : ContDiff ℝ 1 (responseE p)) (hI_cd : ContDiff ℝ 1 (responseI p))
    (hT_cd : ContDiff ℝ 1 (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3))
    (tStar : ℝ) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  Classical.choose (existsUnique_bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ tStar)

/-- Vanishing of `bangBangVariation` strictly before the switching time `tStar`. -/
theorem bangBangVariation_lt (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (hE_cd : ContDiff ℝ 1 (responseE p)) (hI_cd : ContDiff ℝ 1 (responseI p))
    (hT_cd : ContDiff ℝ 1 (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3))
    {tStar t : ℝ} (ht : t < tStar) :
    bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ tStar t = 0 :=
  (Classical.choose_spec
    (existsUnique_bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ tStar)).1 t ht

/-- Jump initial value of `bangBangVariation` at `tStar`. -/
theorem bangBangVariation_tStar (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (hE_cd : ContDiff ℝ 1 (responseE p)) (hI_cd : ContDiff ℝ 1 (responseI p))
    (hT_cd : ContDiff ℝ 1 (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3)) (tStar : ℝ) :
    bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ tStar tStar =
      gateField p obj.xsMin (bangBangTrajectory p hE hI hT obj v₀ tStar tStar) -
        gateField p obj.xsMax (bangBangTrajectory p hE hI hT obj v₀ tStar tStar) :=
  (Classical.choose_spec
    (existsUnique_bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ tStar)).2.1

/-- Continuity of `bangBangVariation` on `[tStar, obj.tf]`. -/
theorem continuousOn_bangBangVariation (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (hE_cd : ContDiff ℝ 1 (responseE p)) (hI_cd : ContDiff ℝ 1 (responseI p))
    (hT_cd : ContDiff ℝ 1 (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3))
    {tStar : ℝ} (htStar : tStar ∈ Icc 0 obj.tf) :
    ContinuousOn (bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ tStar)
      (Icc tStar obj.tf) :=
  ((Classical.choose_spec
    (existsUnique_bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ tStar)).2.2 htStar).1

/-- Integral equation satisfied by `bangBangVariation` on `[tStar, obj.tf]`. -/
theorem bangBangVariation_eq_add_intervalIntegral (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (hE_cd : ContDiff ℝ 1 (responseE p))
    (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) {tStar : ℝ} (htStar : tStar ∈ Icc 0 obj.tf)
    {t : ℝ} (ht : t ∈ Icc tStar obj.tf) :
    bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ tStar t =
      (gateField p obj.xsMin (bangBangTrajectory p hE hI hT obj v₀ tStar tStar) -
        gateField p obj.xsMax (bangBangTrajectory p hE hI hT obj v₀ tStar tStar)) +
        ∫ r in tStar..t, fderiv ℝ (gateField p obj.xsMax)
          (bangBangTrajectory p hE hI hT obj v₀ tStar r)
          (bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ tStar r) :=
  ((Classical.choose_spec
    (existsUnique_bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀
      tStar)).2.2 htStar).2.2.1 t ht

/-- Linearized ODE solved by `bangBangVariation` on `(tStar, obj.tf)`. -/
theorem hasDerivAt_bangBangVariation (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (hE_cd : ContDiff ℝ 1 (responseE p)) (hI_cd : ContDiff ℝ 1 (responseI p))
    (hT_cd : ContDiff ℝ 1 (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3))
    {tStar : ℝ} (htStar : tStar ∈ Icc 0 obj.tf) {t : ℝ} (ht : t ∈ Set.Ioo tStar obj.tf) :
    HasDerivAt (bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ tStar)
      (fderiv ℝ (gateField p obj.xsMax) (bangBangTrajectory p hE hI hT obj v₀ tStar t)
        (bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ tStar t)) t :=
  ((Classical.choose_spec
    (existsUnique_bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀
      tStar)).2.2 htStar).2.2.2.1 t ht

private lemma norm_gateField_sub_fderiv_le (p : GateControlSystem)
    (hE_cd : ContDiff ℝ 1 (responseE p)) (hI_cd : ContDiff ℝ 1 (responseI p))
    (hT_cd : ContDiff ℝ 1 (responseT p)) (obj : PainControlObjective)
    {V_star : ℝ → EuclideanSpace ℝ (Fin 3)} (hV_cont : ContinuousOn V_star (Icc 0 obj.tf))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ V : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ r ∈ Icc 0 obj.tf, ‖V r - V_star r‖ < min δ 1) →
      ∀ r ∈ Icc 0 obj.tf,
        ‖gateField p obj.xsMax (V r) - gateField p obj.xsMax (V_star r) -
          fderiv ℝ (gateField p obj.xsMax) (V_star r) (V r - V_star r)‖ ≤
          ε * ‖V r - V_star r‖ := by
  obtain ⟨RV, hRV⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_cont
  let K : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 (RV + 1)
  have hK_unif := (isCompact_closedBall 0 (RV + 1)).uniformContinuousOn_of_continuous
    (continuous_fderiv_gateField p hE_cd hI_cd hT_cd obj.xsMax).continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hK_unif ε hε
  refine ⟨δ, hδ_pos, fun V hV r hr ↦ ?_⟩
  let A := fderiv ℝ (gateField p obj.xsMax) (V_star r)
  have hdiff : ∀ y ∈ segment ℝ (V_star r) (V r),
      HasFDerivWithinAt (fun y ↦ gateField p obj.xsMax y - A y)
        (fderiv ℝ (gateField p obj.xsMax) y - A) (segment ℝ (V_star r) (V r)) y := fun y _ ↦
    ((hasFDerivAt_gateField_of_contDiff p hE_cd hI_cd hT_cd obj.xsMax y).congr_fderiv
      (hasFDerivAt_gateField_of_contDiff p hE_cd hI_cd hT_cd obj.xsMax y).fderiv.symm).sub
      A.hasFDerivAt |>.hasFDerivWithinAt
  have hbound : ∀ y ∈ segment ℝ (V_star r) (V r),
      ‖fderiv ℝ (gateField p obj.xsMax) y - A‖ ≤ ε := fun y hy ↦ by
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := (segment_eq_image' ℝ (V_star r) (V r)) ▸ hy
    have hθ_le : |θ| ≤ 1 := abs_le.mpr ⟨by linarith, hθ1⟩
    have hy_dist : dist (V_star r + θ • (V r - V_star r)) (V_star r) < min δ 1 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hθ_le (norm_nonneg _)).trans_lt (by simpa using hV r hr)
    have hV_mem : V_star r ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [hRV r hr]
    have hy_mem : V_star r + θ • (V r - V_star r) ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖θ • (V r - V_star r)‖ ≤ 1 := by
        rw [← add_sub_cancel_left (V_star r) (θ • (V r - V_star r)), ← dist_eq_norm]
        exact hy_dist.le.trans (min_le_right _ _)
      exact (norm_add_le _ _).trans (add_le_add (hRV r hr) h1)
    have hdist := hδ _ hy_mem _ hV_mem (hy_dist.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at hdist; exact hdist.le
  simpa only [map_sub, sub_sub_sub_comm] using
    (convex_segment (V_star r) (V r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hdiff hbound (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

private lemma norm_bangBang_linear_gronwall (p : GateControlSystem)
    (hE_cd : ContDiff ℝ 1 (responseE p)) (hI_cd : ContDiff ℝ 1 (responseI p))
    (hT_cd : ContDiff ℝ 1 (responseT p)) (obj : PainControlObjective)
    {V_star E R_fn : ℝ → EuclideanSpace ℝ (Fin 3)} {a t : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t)
    (htf : t ≤ obj.tf) (hV_cont : ContinuousOn V_star (Icc 0 obj.tf))
    (hE_cont : ContinuousOn E (Icc a t)) (hR_int : IntegrableOn R_fn (Icc a t))
    (hE_eq : ∀ u ∈ Icc a t,
      E u = E a + ∫ r in a..u, (fderiv ℝ (gateField p obj.xsMax) (V_star r) (E r) + R_fn r)) :
    ‖E t‖ ≤ (‖E a‖ + ∫ r in a..t, ‖R_fn r‖) *
      Real.exp (∫ r in a..t, ‖fderiv ℝ (gateField p obj.xsMax) (V_star r)‖) := by
  let A := fun r ↦ fderiv ℝ (gateField p obj.xsMax) (V_star r)
  have hA_cont : ContinuousOn A (Icc a t) :=
    (continuous_fderiv_gateField p hE_cd hI_cd hT_cd obj.xsMax).comp_continuousOn
      (hV_cont.mono (Icc_subset_Icc ha0 htf))
  have hlin := ODE.isCaratheodoryLipschitzOn_linear hat
    (hA_cont.aestronglyMeasurable measurableSet_Icc) hA_cont.norm.integrableOn_Icc hR_int
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₂ := fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 3))) (x₂ := fun _ ↦ 0)
    hlin hE_cont continuousOn_const integrableOn_zero hE_eq
    (fun _ _ ↦ by simp only [intervalIntegral.integral_zero, add_zero]) t ⟨hat, le_rfl⟩
  simpa only [sub_zero, map_zero, zero_add] using hgr

/-- **Pointwise differentiability of `bangBangTrajectory` wrt switching time `t_star`**:
under `ContDiff ℝ 1` responses, for every `t ∈ (t_star, obj.tf]`,
`HasDerivAt (fun s ↦ bangBangTrajectory ... s t) (z t) t_star`. -/
theorem hasDerivAt_bangBangTrajectory_of_contDiff (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (hE_cd : ContDiff ℝ 1 (responseE p))
    (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) {t_star t : ℝ} (ht_star : t_star ∈ Set.Ioo 0 obj.tf)
    (ht : t ∈ Set.Ioc t_star obj.tf) :
    HasDerivAt (fun s ↦ bangBangTrajectory p hE hI hT obj v₀ s t)
      (bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star t) t_star := by
  let V : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ bangBangTrajectory p hE hI hT obj v₀ s
  let V_star := V t_star
  let z := bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star
  let A := fun r ↦ fderiv ℝ (gateField p obj.xsMax) (V_star r)
  let Lg : ℝ := gateLipschitzConst p KE KI KT
  have htf_nn : 0 ≤ obj.tf := hobj.tf_pos.le
  have hLg_nn : 0 ≤ Lg := NNReal.coe_nonneg _
  have hV_cont := continuousOn_bangBangTrajectory p hE hI hT obj v₀ t_star
  have hz_cont := continuousOn_bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀
    ⟨ht_star.1.le, ht_star.2.le⟩
  have hA_cont : ContinuousOn A (Icc 0 obj.tf) :=
    (continuous_fderiv_gateField p hE_cd hI_cd hT_cd obj.xsMax).comp_continuousOn hV_cont
  have hAz_cont : ContinuousOn (fun r ↦ A r (z r)) (Icc t_star obj.tf) :=
    (hA_cont.mono (Icc_subset_Icc_left ht_star.1.le)).clm_apply hz_cont
  obtain ⟨MA, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  obtain ⟨MAz, hMAz⟩ := isCompact_Icc.exists_bound_of_continuousOn hAz_cont
  have hMAz_nn : 0 ≤ MAz := (norm_nonneg _).trans (hMAz t_star ⟨le_rfl, ht_star.2.le⟩)
  obtain ⟨Clip, hClip_nn, hClip⟩ := norm_bangBangTrajectory_sub_le p hE hI hT obj v₀
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let G_exp : ℝ := Real.exp (MA * obj.tf)
  let denom : ℝ := (1 + MAz + Clip * obj.tf) * G_exp
  have hpos_sum : 0 < 1 + MAz + Clip * obj.tf := by positivity
  have hdenom_pos : 0 < denom := mul_pos hpos_sum (Real.exp_pos _)
  let η : ℝ := min 1 ((ε / 2) / denom)
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos (half_pos hε) hdenom_pos)
  obtain ⟨δ_mv, hδ_mv_pos, hδ_mv⟩ :=
    norm_gateField_sub_fderiv_le p hE_cd hI_cd hT_cd obj hV_cont hη_pos
  let δ₀ : ℝ := min (t_star / 2) ((t - t_star) / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos ht_star.1) (half_pos (sub_pos.mpr ht.1))
  obtain ⟨δ_V, hδ_V_pos, hδ_V⟩ := Metric.continuousAt_iff.mp
    (hV_cont.continuousAt (Icc_mem_nhds ht_star.1 ht_star.2)) (η / (4 * (Lg + 1)))
    (div_pos hη_pos (by positivity))
  let δ_lip : ℝ := min (min δ_mv 1 / (Clip + 1)) (η / (2 * (Lg + 1) * (Clip + 1)))
  have hδ_lip_pos : 0 < δ_lip := by have := lt_min hδ_mv_pos zero_lt_one; positivity
  refine ⟨min δ₀ (min δ_V δ_lip), lt_min hδ₀_pos (lt_min hδ_V_pos hδ_lip_pos),
    fun s hne hs_dist ↦ ?_⟩
  rw [Real.dist_eq] at hs_dist
  have hs_abs_lt0 := hs_dist.trans_le (min_le_left _ _)
  have hs_abs_ltV := hs_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs_abs_ltLip := hs_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs_ioo : s ∈ Set.Ioo 0 t := by
    have h1 := (abs_lt.mp hs_abs_lt0).1; have h2 := (abs_lt.mp hs_abs_lt0).2
    exact ⟨by linarith [ht_star.1, show δ₀ ≤ t_star / 2 from min_le_left _ _],
      by linarith [ht.1, show δ₀ ≤ (t - t_star) / 2 from min_le_right _ _]⟩
  have hs_icc : s ∈ Icc 0 obj.tf := ⟨hs_ioo.1.le, hs_ioo.2.le.trans ht.2⟩
  have hV_close : ∀ r ∈ Icc 0 obj.tf, ‖V s r - V_star r‖ < min δ_mv 1 := fun r hr ↦ by
    have h1 := (hClip s hs_icc t_star ⟨ht_star.1.le, ht_star.2.le⟩ r hr).trans
      (mul_le_mul_of_nonneg_left (hs_abs_ltLip.le.trans (min_le_left _ _)) hClip_nn)
    have h2 : Clip * (min δ_mv 1 / (Clip + 1)) = (Clip / (Clip + 1)) * min δ_mv 1 := by ring
    exact (h1.trans_eq h2).trans_lt (mul_lt_of_lt_one_left (lt_min hδ_mv_pos zero_lt_one)
      ((div_lt_one (by positivity)).mpr (lt_add_one _)))
  have hVs_cont := continuousOn_bangBangTrajectory p hE hI hT obj v₀ s
  let R_fn : ℝ → EuclideanSpace ℝ (Fin 3) := fun r ↦
    gateField p obj.xsMax (V s r) - gateField p obj.xsMax (V_star r) - A r (V s r - V_star r)
  have hR_pt : ∀ r ∈ Icc 0 obj.tf, ‖R_fn r‖ ≤ η * (Clip * |s - t_star|) := fun r hr ↦
    (hδ_mv (V s) hV_close r hr).trans (mul_le_mul_of_nonneg_left
      (hClip s hs_icc t_star ⟨ht_star.1.le, ht_star.2.le⟩ r hr) hη_pos.le)
  have hR_int : IntegrableOn R_fn (Icc 0 obj.tf) :=
    (((lipschitzWith_gateField p hE hI hT obj.xsMax).continuous.comp_continuousOn hVs_cont).sub
      ((lipschitzWith_gateField p hE hI hT obj.xsMax).continuous.comp_continuousOn hV_cont) |>.sub
      (hA_cont.clm_apply (hVs_cont.sub hV_cont))).integrableOn_Icc
  have hswitch_pt (a_ctrl b_ctrl : ℝ) {r : ℝ} (hr : r ∈ uIcc t_star s) :
      ‖(gateField p a_ctrl (V s r) - gateField p a_ctrl (V_star t_star)) -
        (gateField p b_ctrl (V_star r) - gateField p b_ctrl (V_star t_star))‖ ≤ η := by
    have hr_icc : r ∈ Icc 0 obj.tf := by
      rcases le_total t_star s with hle | hle
      · rw [uIcc_of_le hle] at hr; exact ⟨ht_star.1.le.trans hr.1, hr.2.trans hs_icc.2⟩
      · rw [uIcc_of_ge hle] at hr; exact ⟨hs_icc.1.trans hr.1, hr.2.trans ht_star.2.le⟩
    have hr_dist : |r - t_star| < δ_V := by
      refine lt_of_le_of_lt ?_ hs_abs_ltV
      rcases le_total t_star s with hle | hle
      · rw [uIcc_of_le hle] at hr; rw [abs_of_nonneg (sub_nonneg.mpr hr.1),
          abs_of_nonneg (sub_nonneg.mpr hle)]; linarith [hr.2]
      · rw [uIcc_of_ge hle] at hr; rw [abs_of_nonpos (sub_nonpos.mpr hr.2),
          abs_of_nonpos (sub_nonpos.mpr hle)]; linarith [hr.1]
    have hV_r : ‖V_star r - V_star t_star‖ ≤ η / (4 * (Lg + 1)) := by
      simpa only [dist_eq_norm] using (hδ_V (Real.dist_eq r t_star ▸ hr_dist)).le
    have hLip (c_ctrl : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
        ‖gateField p c_ctrl u - gateField p c_ctrl v‖ ≤ Lg * ‖u - v‖ := by
      simpa only [dist_eq_norm, Lg] using
        (lipschitzWith_gateField p hE hI hT c_ctrl).dist_le_mul u v
    have h1 := (hLip a_ctrl (V s r) (V_star t_star)).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le_norm_sub_add_norm_sub _ (V_star r) _).trans (add_le_add
        (hClip s hs_icc t_star ⟨ht_star.1.le, ht_star.2.le⟩ r hr_icc) le_rfl)) hLg_nn)
    have hLg1 : Lg + 1 ≠ 0 := by positivity
    have hClip1 : Clip + 1 ≠ 0 := by positivity
    have hClip_t : Lg * (Clip * |s - t_star|) ≤ η / 2 := by
      calc Lg * (Clip * |s - t_star|)
          ≤ (Lg + 1) * ((Clip + 1) * (η / (2 * (Lg + 1) * (Clip + 1)))) := by
            gcongr; exacts [by linarith, by linarith, hs_abs_ltLip.le.trans (min_le_right _ _)]
        _ = η / 2 := by field_simp [hLg1, hClip1]
    have hVr_t : 2 * (Lg * ‖V_star r - V_star t_star‖) ≤ η / 2 := by
      calc 2 * (Lg * ‖V_star r - V_star t_star‖)
          ≤ 2 * ((Lg + 1) * (η / (4 * (Lg + 1)))) := by gcongr; linarith
        _ = η / 2 := by field_simp [hLg1]; norm_num
    exact (norm_sub_le _ _).trans <| (add_le_add h1 (hLip b_ctrl _ _)).trans (by linarith)
  let E : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦ (V s u - V_star u) - (s - t_star) • z u
  have hEu_eq (a : ℝ) (hsa : s ≤ a) (hta : t_star ≤ a) (hat : a ≤ t) :
      ∀ u ∈ Icc a t, E u = E a + ∫ r in a..u, (A r (E r) + R_fn r) := fun u hu ↦ by
    have ha0 : 0 ≤ a := ht_star.1.le.trans hta; have hut := hu.2.trans ht.2
    have hi_ta : IntervalIntegrable (fun r ↦ A r (z r)) volume t_star a :=
      (hAz_cont.mono (Icc_subset_Icc_right (hu.1.trans hut))).intervalIntegrable_of_Icc hta
    have hi_au : IntervalIntegrable (fun r ↦ A r (z r)) volume a u :=
      (hAz_cont.mono (Icc_subset_Icc hta hut)).intervalIntegrable_of_Icc hu.1
    have hz_sub : (s - t_star) • z u - (s - t_star) • z a =
        ∫ r in a..u, A r ((s - t_star) • z r) := by
      dsimp only [z]
      rw [← smul_sub, bangBangVariation_eq_add_intervalIntegral p hE hI hT hE_cd hI_cd hT_cd
          obj v₀ ⟨ht_star.1.le, ht_star.2.le⟩ ⟨hta.trans hu.1, hut⟩,
        bangBangVariation_eq_add_intervalIntegral p hE hI hT hE_cd hI_cd hT_cd obj v₀
          ⟨ht_star.1.le, ht_star.2.le⟩ ⟨hta, hu.1.trans hut⟩,
        add_sub_add_left_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals hi_ta hi_au,
        add_sub_cancel_left, ← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun r _ ↦ (map_smul (A r) _ _).symm
    have hi1 := intervalIntegrable_gateField_const p hE hI hT (xs := obj.xsMax) hu.1 ha0 hut
      hVs_cont
    have hi2 := intervalIntegrable_gateField_const p hE hI hT (xs := obj.xsMax) hu.1 ha0 hut
      hV_cont
    have hi3 : IntervalIntegrable (fun r ↦ A r ((s - t_star) • z r)) volume a u :=
      ((hA_cont.mono (Icc_subset_Icc ha0 hut)).clm_apply ((hz_cont.mono
        (Icc_subset_Icc hta hut)).const_smul (s - t_star))).intervalIntegrable_of_Icc hu.1
    have hsub : E u - E a = ∫ r in a..u, (A r (E r) + R_fn r) :=
      calc E u - E a
        _ = (V s u - V s a) - (V_star u - V_star a) -
            ((s - t_star) • z u - (s - t_star) • z a) := by dsimp only [E]; abel
        _ = (∫ r in a..u, gateField p obj.xsMax (V s r)) -
            (∫ r in a..u, gateField p obj.xsMax (V_star r)) -
            ∫ r in a..u, A r ((s - t_star) • z r) := by
            rw [bangBangTrajectory_sub_eq_xsMax p hE hI hT obj v₀ ha0 hsa hu.1 hut,
              bangBangTrajectory_sub_eq_xsMax p hE hI hT obj v₀ ha0 hta hu.1 hut, hz_sub]
        _ = ∫ r in a..u, (A r (E r) + R_fn r) := by
            rw [← intervalIntegral.integral_sub hi1 hi2,
              ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
            exact intervalIntegral.integral_congr fun r _ ↦ by
              dsimp only [E, R_fn]; rw [map_sub]; abel
    rw [← hsub]; abel
  have htail {a : ℝ} (ha0 : 0 ≤ a) (hsa : s ≤ a) (hta : t_star ≤ a) (hat : a ≤ t)
      (hEa : ‖E a‖ ≤ (1 + MAz) * η * |s - t_star|) : ‖E t‖ ≤ (ε / 2) * |s - t_star| := by
    have hE_cont : ContinuousOn E (Icc a t) :=
      ((hVs_cont.mono (Icc_subset_Icc ha0 ht.2)).sub (hV_cont.mono (Icc_subset_Icc ha0 ht.2))).sub
        ((hz_cont.mono (Icc_subset_Icc hta ht.2)).const_smul (s - t_star))
    have hgr := norm_bangBang_linear_gronwall p hE_cd hI_cd hT_cd obj ha0 hat ht.2 hV_cont hE_cont
      (hR_int.mono_set (Icc_subset_Icc ha0 ht.2)) (hEu_eq a hsa hta hat)
    have hexp : Real.exp (∫ r in a..t, ‖A r‖) ≤ G_exp := by
      have hiA : IntervalIntegrable (fun r ↦ ‖A r‖) volume a t :=
        (hA_cont.mono (Icc_subset_Icc ha0 ht.2)).norm.intervalIntegrable_of_Icc hat
      have hm := intervalIntegral.integral_mono_on hat hiA intervalIntegrable_const fun r hr ↦
        hMA r ⟨ha0.trans hr.1, hr.2.trans ht.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have hMA_nn : 0 ≤ MA := (norm_nonneg _).trans (hMA 0 ⟨le_rfl, htf_nn⟩)
      exact Real.exp_le_exp.mpr <| hm.trans <|
        ((mul_le_mul_of_nonneg_right (by linarith [ht.2]) hMA_nn).trans_eq (mul_comm _ _))
    have hR : (∫ r in a..t, ‖R_fn r‖) ≤ η * Clip * obj.tf * |s - t_star| := by
      have hiR : IntervalIntegrable (fun r ↦ ‖R_fn r‖) volume a t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mpr
          (hR_int.mono_set (Icc_subset_Icc ha0 ht.2)).norm
      have hm := intervalIntegral.integral_mono_on hat hiR intervalIntegrable_const fun r hr ↦
        hR_pt r ⟨ha0.trans hr.1, hr.2.trans ht.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      exact hm.trans (by nlinarith [show t - a ≤ obj.tf by linarith [ht.2],
        show 0 ≤ η * (Clip * |s - t_star|) by positivity])
    refine hgr.trans <| (mul_le_mul (add_le_add hEa hR) hexp (Real.exp_pos _).le
      (by positivity)).trans <| (le_of_eq (show ((1 + MAz) * η * |s - t_star| +
        η * Clip * obj.tf * |s - t_star|) * G_exp = denom * η * |s - t_star| by
        dsimp only [denom]; ring)).trans ?_
    gcongr; exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hdenom_pos.le).trans_eq
      (mul_div_cancel₀ _ hdenom_pos.ne')
  have hswitch_int {a b a_c b_c : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a) (hb : b ≤ obj.tf)
      (hsub : V s b - V_star b = (V s b - V s a) - (V_star b - V_star a))
      (hVs : V s b - V s a = ∫ r in a..b, gateField p a_c (V s r))
      (hVst : V_star b - V_star a = ∫ r in a..b, gateField p b_c (V_star r))
      (hz : (s - t_star) • z t_star =
        ∫ _ in a..b, (gateField p a_c (V_star t_star) - gateField p b_c (V_star t_star)))
      (hab_sub : Ioc a b ⊆ uIcc t_star s) (hb_abs : b - a = |s - t_star|) :
      ‖(V s b - V_star b) - (s - t_star) • z t_star‖ ≤ η * |s - t_star| := by
    have h1 := intervalIntegrable_gateField_const p hE hI hT (xs := a_c) hab ha0 hb hVs_cont
    have h2 := intervalIntegrable_gateField_const p hE hI hT (xs := b_c) hab ha0 hb hV_cont
    have hEq : (V s b - V_star b) - (s - t_star) • z t_star = ∫ r in a..b,
        ((gateField p a_c (V s r) - gateField p a_c (V_star t_star)) -
          (gateField p b_c (V_star r) - gateField p b_c (V_star t_star))) := by
      rw [hsub, hVs, hVst, hz, ← intervalIntegral.integral_sub h1 h2,
        ← intervalIntegral.integral_sub (h1.sub h2) intervalIntegrable_const]
      exact intervalIntegral.integral_congr fun r _ ↦ by abel
    rw [hEq]
    refine (intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall fun r hr ↦
      hswitch_pt a_c b_c (hab_sub hr)) intervalIntegrable_const).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hb_abs, mul_comm]
  have hE_goal : ‖E t‖ ≤ (ε / 2) * |s - t_star| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hEtstar := hswitch_int hlt.le hs_ioo.1.le ht_star.2.le
        (by dsimp only [V, V_star]; rw [bangBangTrajectory_eqOn_min p hE hI hT obj v₀ hs_icc
              ⟨hs_ioo.1.le, by rw [min_eq_left hlt.le]⟩]; abel)
        (bangBangTrajectory_sub_eq_xsMax p hE hI hT obj v₀ hs_ioo.1.le le_rfl hlt.le ht_star.2.le)
        (bangBangTrajectory_sub_eq_xsMin p hE hI hT obj v₀ hs_ioo.1.le hlt.le le_rfl ht_star.2.le)
        (by dsimp only [z]; rw [intervalIntegral.integral_const,
              bangBangVariation_tStar p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star,
              ← neg_sub (gateField p obj.xsMin (V_star t_star)), smul_neg, ← neg_smul, neg_sub])
        (fun r hr ↦ by rw [uIcc_of_ge hlt.le]; exact ⟨hr.1.le, hr.2⟩)
        (by rw [abs_of_neg (sub_neg.mpr hlt)]; ring)
      exact htail ht_star.1.le hlt.le le_rfl ht.1.le (hEtstar.trans (by
        nlinarith [mul_nonneg hMAz_nn (mul_nonneg hη_pos.le (abs_nonneg (s - t_star)))]))
    · have h_base := hswitch_int hgt.le ht_star.1.le hs_icc.2
        (by dsimp only [V, V_star]; rw [bangBangTrajectory_eqOn_min p hE hI hT obj v₀ hs_icc
              ⟨ht_star.1.le, by rw [min_eq_right hgt.le]⟩]; abel)
        (bangBangTrajectory_sub_eq_xsMin p hE hI hT obj v₀ ht_star.1.le hgt.le le_rfl hs_icc.2)
        (bangBangTrajectory_sub_eq_xsMax p hE hI hT obj v₀ ht_star.1.le le_rfl hgt.le hs_icc.2)
        (by dsimp only [z]; rw [intervalIntegral.integral_const,
              bangBangVariation_tStar p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star])
        (fun r hr ↦ by rw [uIcc_of_le hgt.le]; exact ⟨hr.1.le, hr.2⟩)
        (abs_of_pos (sub_pos.mpr hgt)).symm
      have hz_s_sub : (s - t_star) • z s - (s - t_star) • z t_star =
          (s - t_star) • ∫ r in t_star..s, A r (z r) := by
        dsimp only [z]
        rw [← smul_sub, bangBangVariation_eq_add_intervalIntegral p hE hI hT hE_cd hI_cd hT_cd
            obj v₀ ⟨ht_star.1.le, ht_star.2.le⟩ ⟨hgt.le, hs_icc.2⟩,
          bangBangVariation_tStar p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star, add_sub_cancel_left]
      have hint : ‖∫ r in t_star..s, A r (z r)‖ ≤ (s - t_star) * MAz := by
        refine (intervalIntegral.norm_integral_le_of_norm_le hgt.le
          (Eventually.of_forall fun r hr ↦ hMAz r ⟨hr.1.le, hr.2.trans hs_icc.2⟩)
          intervalIntegrable_const).trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
      have hsη : s - t_star ≤ η := (le_abs_self _).trans <|
        hs_abs_ltLip.le.trans ((min_le_right _ _).trans (div_le_self hη_pos.le (by nlinarith)))
      have h_int_Az : ‖(s - t_star) • ∫ r in t_star..s, A r (z r)‖ ≤ MAz * η * |s - t_star| := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left hint (abs_nonneg _)).trans <|
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsη hMAz_nn)
            (abs_nonneg _)).trans_eq (by ring)
      have hEs : ‖E s‖ ≤ (1 + MAz) * η * |s - t_star| := by
        have htri := norm_sub_le ((V s s - V_star s) - (s - t_star) • z t_star)
          ((s - t_star) • z s - (s - t_star) • z t_star)
        rw [show ((V s s - V_star s) - (s - t_star) • z t_star) -
            ((s - t_star) • z s - (s - t_star) • z t_star) = E s by dsimp only [E]; abel] at htri
        exact htri.trans ((add_le_add h_base (hz_s_sub ▸ h_int_Az)).trans_eq (by ring))
      exact htail hs_ioo.1.le le_rfl hgt.le hs_ioo.2.le hEs
  have hst_ne : s - t_star ≠ 0 := sub_ne_zero.mpr hne
  have hdist : dist (slope (fun r ↦ V r t) t_star s) (z t) ≤ ε / 2 := by
    rw [dist_eq_norm, slope_def_module,
      show (s - t_star)⁻¹ • (V s t - V t_star t) - z t = (s - t_star)⁻¹ • E t by
        dsimp only [E, V_star]
        rw [smul_sub (s - t_star)⁻¹ (V s t - V t_star t) ((s - t_star) • z t),
          smul_smul, inv_mul_cancel₀ hst_ne, one_smul],
      norm_smul, Real.norm_eq_abs, abs_inv]
    exact (mul_le_mul_of_nonneg_left hE_goal (inv_nonneg.mpr (abs_nonneg _))).trans_eq
      (by field_simp [abs_ne_zero.mpr hst_ne])
  exact hdist.trans_lt (half_lt_self hε)

/-- **Terminal T-cell potential derivative wrt switching time**:
`HasDerivAt (fun s ↦ bangBangTrajectory ... s obj.tf 2) (z obj.tf 2) t_star`. -/
theorem hasDerivAt_bangBangTrajectory_tf_two_of_contDiff (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (hE_cd : ContDiff ℝ 1 (responseE p))
    (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) {t_star : ℝ} (ht_star : t_star ∈ Set.Ioo 0 obj.tf) :
    HasDerivAt (fun s ↦ bangBangTrajectory p hE hI hT obj v₀ s obj.tf 2)
      (bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star obj.tf 2) t_star :=
  (proj3 2).hasFDerivAt.comp_hasDerivAt t_star
    (hasDerivAt_bangBangTrajectory_of_contDiff p hE hI hT hE_cd hI_cd hT_cd obj v₀ ht_star
      ⟨ht_star.2, le_rfl⟩)

/-- **Differentiability of the running state quadratic integral wrt switching time `t_star`**:
`HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..obj.tf, (V_s(σ) 2)^2)
  (∫ σ in t_star..obj.tf, V*(σ) 2 * z(σ) 2) t_star`. -/
theorem hasDerivAt_bangBangIntegralSq_of_contDiff (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (hE_cd : ContDiff ℝ 1 (responseE p))
    (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) {t_star : ℝ} (ht_star : t_star ∈ Set.Ioo 0 obj.tf) :
    let V_star := bangBangTrajectory p hE hI hT obj v₀ t_star
    let z := bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) *
        ∫ σ in (0 : ℝ)..obj.tf, (bangBangTrajectory p hE hI hT obj v₀ s σ 2) ^ 2)
      (∫ σ in t_star..obj.tf, V_star σ 2 * z σ 2) t_star := by
  intro V_star z
  let V : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ bangBangTrajectory p hE hI hT obj v₀ s
  have hV_cont := continuousOn_bangBangTrajectory p hE hI hT obj v₀ t_star
  have hz_cont := continuousOn_bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀
    ⟨ht_star.1.le, ht_star.2.le⟩
  obtain ⟨RT, hRT_nn, hRT⟩ := controlledTrajectory_abs_T_le p hE hI hT obj v₀
  obtain ⟨Clip, hClip_nn, hClip⟩ := norm_bangBangTrajectory_sub_le p hE hI hT obj v₀
  let F : ℝ → ℝ → ℝ := fun s σ ↦
    (s - t_star)⁻¹ * ((1 / 2 : ℝ) * (V s σ 2) ^ 2 - (1 / 2 : ℝ) * (V_star σ 2) ^ 2)
  let f : ℝ → ℝ := fun σ ↦ V_star σ 2 * z σ 2
  let μ : Measure ℝ := volume.restrict (Ioc 0 obj.tf)
  have hF_meas : ∀ᶠ s in 𝓝[≠] t_star, AEStronglyMeasurable (F s) μ :=
    Eventually.of_forall fun s ↦
      ((continuousOn_const.mul ((continuousOn_const.mul (((proj3 2).continuous.comp_continuousOn
        (continuousOn_bangBangTrajectory p hE hI hT obj v₀ s)).pow 2)).sub
        (continuousOn_const.mul (((proj3 2).continuous.comp_continuousOn hV_cont).pow 2)))).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_bound : ∀ᶠ s in 𝓝[≠] t_star, ∀ᵐ σ ∂μ, ‖F s σ‖ ≤ RT * Clip := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht_star), self_mem_nhdsWithin]
      with s hs_ioo hne
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
    have hσ_icc : σ ∈ Icc 0 obj.tf := Ioc_subset_Icc_self hσ
    have hVs_bd : |V s σ 2| ≤ RT := by
      simpa only [V, bangBangTrajectory_apply] using
        hRT (bangBangControl obj s) (isAdmissibleControl_bangBangControl obj s) σ hσ_icc
    have hVstar_bd : |V_star σ 2| ≤ RT := by
      simpa only [V_star, V, bangBangTrajectory_apply] using
        hRT (bangBangControl obj t_star) (isAdmissibleControl_bangBangControl obj t_star) σ hσ_icc
    have hdiff_bd : |V s σ 2 - V_star σ 2| ≤ Clip * |s - t_star| :=
      (PiLp.norm_apply_le (V s σ - V_star σ) 2).trans
        (hClip s ⟨hs_ioo.1.le, hs_ioo.2.le⟩ t_star ⟨ht_star.1.le, ht_star.2.le⟩ σ hσ_icc)
    have hsum_bd : |V s σ 2 + V_star σ 2| ≤ 2 * RT := (abs_add_le _ _).trans (by linarith)
    have hne' : |s - t_star| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    rw [Real.norm_eq_abs, show F s σ =
        (s - t_star)⁻¹ * ((1 / 2 : ℝ) * (V s σ 2 + V_star σ 2) * (V s σ 2 - V_star σ 2)) by
          dsimp only [F]; ring,
      abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc |s - t_star|⁻¹ * ((1 / 2 : ℝ) * |V s σ 2 + V_star σ 2| * |V s σ 2 - V_star σ 2|)
      _ ≤ |s - t_star|⁻¹ * ((1 / 2 : ℝ) * (2 * RT) * (Clip * |s - t_star|)) := by gcongr
      _ = RT * Clip := by field_simp [hne']
  have h_lim : ∀ᵐ σ ∂μ, Tendsto (fun s ↦ F s σ) (𝓝[≠] t_star) (𝓝 (f σ)) := by
    filter_upwards [ae_restrict_of_ae (ae_ne_singleton t_star),
      ae_restrict_mem measurableSet_Ioc] with σ hne hσ
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hf0 : f σ = 0 := by
        dsimp only [f, z]; rw [bangBangVariation_lt p hE hI hT hE_cd hI_cd hT_cd obj v₀ hlt]; simp
      have hev : (fun s ↦ F s σ) =ᶠ[𝓝[≠] t_star] fun _ ↦ (0 : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds
          (show t_star ∈ Set.Ioo σ obj.tf from ⟨hlt, ht_star.2⟩))] with s hs
        have h_eq := bangBangTrajectory_eqOn_min p hE hI hT obj v₀
          ⟨hσ.1.le.trans hs.1.le, hs.2.le⟩ ⟨hσ.1.le, le_min hs.1.le hlt.le⟩
        dsimp only [F, V_star, V]; rw [h_eq]; simp
      exact hf0 ▸ tendsto_const_nhds.congr' hev.symm
    · have hd_V : HasDerivAt (fun s ↦ V s σ 2) (z σ 2) t_star :=
        (proj3 2).hasFDerivAt.comp_hasDerivAt t_star
          (hasDerivAt_bangBangTrajectory_of_contDiff p hE hI hT hE_cd hI_cd hT_cd obj v₀ ht_star
            ⟨hgt, hσ.2⟩)
      have hd_sq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (V s σ 2) ^ 2) (f σ) t_star :=
        (((hd_V.fun_mul hd_V).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by dsimp only [f, V_star, V]; ring)
      refine (hasDerivAt_iff_tendsto_slope.mp hd_sq).congr fun s ↦ ?_
      dsimp only [F, V_star, V]; rw [slope_def_field]; ring
  have htend := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ RT * Clip)
    hF_meas hF_bound (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_lim
  have hf_zero : ∀ᵐ σ ∂volume, σ ∈ uIoc 0 t_star → f σ = 0 := by
    filter_upwards [ae_ne_singleton t_star] with σ hne hm
    rw [uIoc_of_le ht_star.1.le] at hm; dsimp only [f, z]
    rw [bangBangVariation_lt p hE hI hT hE_cd hI_cd hT_cd obj v₀ (lt_of_le_of_ne hm.2 hne)]; simp
  have hf_0ts : IntervalIntegrable f volume 0 t_star :=
    (intervalIntegrable_const (c := 0)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hf_zero.mono fun _ h hm ↦ (h hm).symm))
  have hf_tstf : IntervalIntegrable f volume t_star obj.tf :=
    (((proj3 2).continuous.comp_continuousOn
      (hV_cont.mono (Icc_subset_Icc_left ht_star.1.le))).mul
      ((proj3 2).continuous.comp_continuousOn hz_cont)).intervalIntegrable_of_Icc ht_star.2.le
  rw [← intervalIntegral.integral_of_le hobj.tf_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals hf_0ts hf_tstf,
    (intervalIntegral.integral_congr_ae hf_zero).trans intervalIntegral.integral_zero,
    zero_add] at htend
  rw [hasDerivAt_iff_tendsto_slope]
  refine htend.congr' (Eventually.of_forall fun s ↦ ?_)
  have hIsq (r : ℝ) : IntervalIntegrable
      (fun σ ↦ (bangBangTrajectory p hE hI hT obj v₀ r σ 2) ^ 2) volume 0 obj.tf :=
    (((proj3 2).continuous.comp_continuousOn
      (continuousOn_bangBangTrajectory p hE hI hT obj v₀ r)).pow 2).intervalIntegrable_of_Icc
      hobj.tf_pos.le
  rw [slope_def_field, div_eq_inv_mul, ← mul_sub,
    ← intervalIntegral.integral_sub (hIsq s) (hIsq t_star),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hobj.tf_pos.le]
  exact integral_congr_ae (Eventually.of_forall fun σ ↦ by dsimp only [F, V_star, V]; ring)

/-- **Theorem 6 (`teo:caracterizacioninstanteotimocambio`, with repaired sign)**:
if `t_star ∈ (0, t_f)` minimizes `bangBangCost` on `[0, t_f]` and the response functions are
`C^1`, then `t_star` satisfies the exact variational stationarity equation
`∫_{t_*}^{t_f} V_T*(σ) z_T(σ) dσ + Q(g_{sT}(\overline{x_s}) - g_{sT}(\underline{x_s})) +
S'(V_T*(t_f)) z_T(t_f) = 0`. -/
theorem characterization_optimalSwitchingTime (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (hE_cd : ContDiff ℝ 1 (responseE p))
    (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) {t_star : ℝ} (ht_star : t_star ∈ Set.Ioo 0 obj.tf)
    (hmin : IsMinOn (bangBangCost p hE hI hT obj v₀) (Icc 0 obj.tf) t_star) :
    let V_star := bangBangTrajectory p hE hI hT obj v₀ t_star
    let z := bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star
    (∫ σ in t_star..obj.tf, V_star σ 2 * z σ 2) +
      obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) +
      deriv obj.S (V_star obj.tf 2) * z obj.tf 2 = 0 := by
  have hd_int' : HasDerivAt
      (fun s ↦ ∫ σ in (0 : ℝ)..obj.tf,
        (1 / 2 : ℝ) * (bangBangTrajectory p hE hI hT obj v₀ s σ 2) ^ 2)
      (∫ σ in t_star..obj.tf, bangBangTrajectory p hE hI hT obj v₀ t_star σ 2 *
        bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star σ 2) t_star :=
    (hasDerivAt_bangBangIntegralSq_of_contDiff p hE hI hT hE_cd hI_cd hT_cd obj v₀
      ht_star).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [intervalIntegral.integral_const_mul])
  exact characterization_optimalSwitchingTime_of_hasDerivAt p hE hI hT obj v₀ ht_star hmin hd_int'
    (hasDerivAt_bangBangTrajectory_tf_two_of_contDiff p hE hI hT hE_cd hI_cd hT_cd obj v₀ ht_star)

private lemma painCost_eq_of_ae_eq (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) {xs₁ xs₂ : ℝ → ℝ}
    (hxs₁ : IsAdmissibleControl obj xs₁) (hxs₂ : IsAdmissibleControl obj xs₂)
    (hae : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), xs₁ t = xs₂ t) :
    EqOn (controlledTrajectory p hE hI hT obj v₀ xs₁ hxs₁)
      (controlledTrajectory p hE hI hT obj v₀ xs₂ hxs₂) (Icc 0 obj.tf) ∧
    painCost p hE hI hT obj v₀ xs₁ hxs₁ = painCost p hE hI hT obj v₀ xs₂ hxs₂ := by
  let V₁ := controlledTrajectory p hE hI hT obj v₀ xs₁ hxs₁
  let V₂ := controlledTrajectory p hE hI hT obj v₀ xs₂ hxs₂
  have hVc {xs : ℝ → ℝ} (hxs : IsAdmissibleControl obj xs) :
      ContinuousOn (controlledTrajectory p hE hI hT obj v₀ xs hxs) (Icc 0 obj.tf) :=
    controlledTrajectory_def p hE hI hT obj v₀ xs hxs ▸
      continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs hxs.1 hxs.ae_nonneg v₀
  have hVeq {xs : ℝ → ℝ} (hxs : IsAdmissibleControl obj xs) :
      ∀ t ∈ Icc 0 obj.tf, controlledTrajectory p hE hI hT obj v₀ xs hxs t =
        controlledTrajectory p hE hI hT obj v₀ xs hxs 0 + ∫ r in (0 : ℝ)..t,
          gateField p (xs r) (controlledTrajectory p hE hI hT obj v₀ xs hxs r) := fun t ht ↦
    (controlledTrajectory_zero p hE hI hT obj v₀ xs hxs).symm ▸
      gateTrajectory_eq_add_intervalIntegral p hE hI hT hobj.tf_pos.le xs hxs.1 hxs.ae_nonneg v₀ ht
  have hf₂_int := (isCaratheodoryLipschitzOn_gateField p hE hI hT hobj.tf_pos.le xs₂ hxs₂.1
    hxs₂.ae_nonneg).integrableOn_comp (hVc hxs₂)
  have hEq : EqOn V₁ V₂ (Icc 0 obj.tf) := fun t ht ↦ by
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (isCaratheodoryLipschitzOn_gateField p hE hI hT hobj.tf_pos.le xs₁ hxs₁.1 hxs₁.ae_nonneg)
      (hVc hxs₁) (hVc hxs₂) hf₂_int (hVeq hxs₁) (hVeq hxs₂) t ht
    have hint0 : (∫ r in (0 : ℝ)..t,
        ‖gateField p (xs₁ r) (V₂ r) - gateField p (xs₂ r) (V₂ r)‖) = 0 :=
      (intervalIntegral.integral_congr_ae (by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with r hr hm
        rw [uIoc_of_le ht.1] at hm
        rw [hr ⟨hm.1.le, hm.2.trans ht.2⟩, sub_self, norm_zero])).trans
        intervalIntegral.integral_zero
    have h0 : V₁ 0 - V₂ 0 = 0 := by simp [V₁, V₂]
    rwa [h0, norm_zero, hint0, add_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hgr
  refine ⟨hEq, ?_⟩
  rw [painCost_def, painCost_def, painCostFromTraj_def, painCostFromTraj_def]
  change (∫ σ in (0 : ℝ)..obj.tf, (1 / 2 : ℝ) * (V₁ σ 2) ^ 2 - obj.Q * p.gST (xs₁ σ)) +
      obj.S (V₁ obj.tf 2) = (∫ σ in (0 : ℝ)..obj.tf,
      (1 / 2 : ℝ) * (V₂ σ 2) ^ 2 - obj.Q * p.gST (xs₂ σ)) + obj.S (V₂ obj.tf 2)
  rw [hEq (right_mem_Icc.mpr hobj.tf_pos.le)]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with σ hσ hm
  rw [uIoc_of_le hobj.tf_pos.le] at hm
  have hm' : σ ∈ Icc 0 obj.tf := Ioc_subset_Icc_self hm; rw [hEq hm', hσ hm']

/-- **Combined Theorem 5 + Theorem 6 characterization**: under the Theorem 5 switching
hypotheses, any global optimal control `xs_star` switches at a unique `t_star ∈ (tHat, t_f)`
which satisfies both `P_T*(t_star) = -τ_T Q` and the variational equation of Theorem 6. -/
theorem optimalControl_switching_characterization (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (hE_cd : ContDiff ℝ 1 (responseE p))
    (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (hfinal : obj.dSMax < p.tauT * obj.Q) (v₀ : EuclideanSpace ℝ (Fin 3)) (xs_star : ℝ → ℝ)
    (hxs_star : IsAdmissibleControl obj xs_star)
    (hopt : ∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
      painCost p hE hI hT obj v₀ xs_star hxs_star ≤ painCost p hE hI hT obj v₀ xs hxs)
    (hE_zero : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
      deriv (responseE p) (controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star t 0) = 0)
    {K : ℝ} (hKQ : p.tauT * obj.Q < K)
    (hKexp : (p.tauT * obj.Q * Real.exp (obj.tf / p.tauT) - obj.dSMin) /
      (Real.exp (obj.tf / p.tauT) - 1) < K)
    (hK_upper : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
      let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
      let P := painAdjoint p hE_cd hI_cd hT_cd obj V_star
        (continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs_star hxs_star.1
          hxs_star.ae_nonneg v₀)
      K < p.tauT * V_star t 2 - (p.tauT / p.tauI) * deriv (responseT p) (V_star t 2) * P t 1) :
    let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
    let P := painAdjoint p hE_cd hI_cd hT_cd obj V_star
      (continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs_star hxs_star.1
        hxs_star.ae_nonneg v₀)
    ∃ t_star ∈ Set.Ioo 0 obj.tf,
      P t_star 2 = -p.tauT * obj.Q ∧
      tHat p.tauT obj.Q obj.dSMin obj.tf K < t_star ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), xs_star t = bangBangControl obj t_star t) ∧
      EqOn V_star (bangBangTrajectory p hE hI hT obj v₀ t_star) (Icc 0 obj.tf) ∧
      IsMinOn (bangBangCost p hE hI hT obj v₀) (Icc 0 obj.tf) t_star ∧
      (∫ σ in t_star..obj.tf,
          bangBangTrajectory p hE hI hT obj v₀ t_star σ 2 *
            bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star σ 2) +
        obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) +
        deriv obj.S (bangBangTrajectory p hE hI hT obj v₀ t_star obj.tf 2) *
          bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star obj.tf 2 = 0 := by
  intro V_star P
  obtain ⟨t_star, hts_ioo, hPT_ts, hth_lt, _, _, _, hsign⟩ :=
    bangBang_optimalControl_unique_switching p hE hI hT hE_cd hI_cd hT_cd obj hfinal v₀ xs_star
      hxs_star hopt hE_zero hKQ hKexp hK_upper
  have hae : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), xs_star t = bangBangControl obj t_star t := by
    filter_upwards [hsign, ae_restrict_of_ae (ae_ne_singleton t_star)] with t ht hne
    rw [ht, bangBangControl_eq_sign_of_ne obj hne]
  obtain ⟨hEq, hcost_eq⟩ := painCost_eq_of_ae_eq p hE hI hT obj v₀ hxs_star
    (isAdmissibleControl_bangBangControl obj t_star) hae
  have hmin : IsMinOn (bangBangCost p hE hI hT obj v₀) (Icc 0 obj.tf) t_star := fun s _ ↦ by
    change bangBangCost p hE hI hT obj v₀ t_star ≤ bangBangCost p hE hI hT obj v₀ s
    rw [bangBangCost_def, bangBangCost_def, ← hcost_eq]; exact hopt _ _
  exact ⟨t_star, hts_ioo, hPT_ts, hth_lt, hae, hEq, hmin,
    characterization_optimalSwitchingTime p hE hI hT hE_cd hI_cd hT_cd obj v₀ hts_ioo hmin⟩

end SensitivityAndTheorem6

/-! ### 4. Explicit piecewise-exponential formula for `V_E*(t)` and non-vacuity witness -/

section ExcitatoryPiecewiseFormula

/-- Explicit piecewise-exponential formula for the excitatory component `V_E*(t)` along a
bang-bang control switching at `tStar ∈ [0, obj.tf]` (lines 1124–1142). -/
theorem bangBangTrajectory_zero_piecewise (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) {tStar : ℝ} (htStar : tStar ∈ Icc 0 obj.tf) :
    let V := bangBangTrajectory p hE hI hT obj v₀ tStar
    (∀ t ∈ Icc 0 tStar, V t 0 =
      (v₀ 0 - p.vE0) * Real.exp (-t / p.tauE) + p.vE0 +
        p.gSE obj.xsMin * (1 - Real.exp (-t / p.tauE))) ∧
    (∀ t ∈ Set.Ioc tStar obj.tf, V t 0 =
      (p.vE0 + p.gSE obj.xsMax) * (1 - Real.exp (-(t - tStar) / p.tauE)) +
        V tStar 0 * Real.exp (-(t - tStar) / p.tauE)) := by
  intro V; have hV_cont := continuousOn_bangBangTrajectory p hE hI hT obj v₀ tStar
  have hV_ac : AbsolutelyContinuousOnInterval V 0 obj.tf := by
    dsimp only [V]; rw [bangBangTrajectory_def, controlledTrajectory_def]
    exact absolutelyContinuousOnInterval_gateTrajectory p hE hI hT hobj.tf_pos.le _
      (isAdmissibleControl_bangBangControl obj tStar).1
      (isAdmissibleControl_bangBangControl obj tStar).ae_nonneg v₀
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hVE_ac : AbsolutelyContinuousOnInterval (fun s ↦ V s 0) 0 tStar :=
      (proj3 0).lipschitzWith.comp_absolutelyContinuousOnInterval (hV_ac.mono (by
        rw [uIcc_of_le htStar.1, uIcc_of_le hobj.tf_pos.le]; exact Icc_subset_Icc_right htStar.2))
    have hV_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 obj.tf),
        HasDerivAt V (gateField p (bangBangControl obj tStar s) (V s)) s := by
      dsimp only [V]; rw [bangBangTrajectory_def, controlledTrajectory_def]
      exact ae_hasDerivAt_gateTrajectory p hE hI hT hobj.tf_pos.le _
        (isAdmissibleControl_bangBangControl obj tStar).1
        (isAdmissibleControl_bangBangControl obj tStar).ae_nonneg v₀
    have hVE_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 tStar),
        HasDerivAt (fun r ↦ V r 0) ((-(V s 0 - p.vE0) + p.gSE obj.xsMin) / p.tauE) s := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right htStar.2)
          hV_deriv, ae_restrict_of_ae (ae_ne_singleton tStar),
        ae_restrict_mem measurableSet_Icc] with s hs hne hsm
      have hd := (proj3 0).hasFDerivAt.comp_hasDerivAt s hs
      have hval : (proj3 0) (gateField p (bangBangControl obj tStar s) (V s)) =
          (-(V s 0 - p.vE0) + p.gSE obj.xsMin) / p.tauE := by
        change gateField p (bangBangControl obj tStar s) (V s) 0 = _
        rw [gateField_zero, bangBangControl_of_lt obj (lt_of_le_of_ne hsm.2 hne)]
      rwa [hval] at hd
    rw [eq_const_excitatory_of_deriv hp.tauE_pos htStar.1 hVE_ac hVE_deriv t ht]; simp [V]; ring
  · let T : ℝ := obj.tf - tStar; have hT_nn : 0 ≤ T := sub_nonneg.mpr htStar.2
    let VE_shift : ℝ → ℝ := fun s ↦ V (tStar + s) 0
    let g_shift : ℝ → ℝ := fun s ↦ (-(VE_shift s - p.vE0) + p.gSE obj.xsMax) / p.tauE
    have hVE_shift_cont : ContinuousOn VE_shift (Icc 0 T) :=
      ((proj3 0).continuous.comp_continuousOn hV_cont).comp
        (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ ⟨htStar.1.trans (by linarith [hs.1]), by dsimp [T] at hs; linarith [hs.2]⟩
    have hg_shift_int : IntegrableOn g_shift (Icc 0 T) :=
      (((hVE_shift_cont.sub continuousOn_const).neg.add continuousOn_const).div_const
        p.tauE).integrableOn_Icc
    have hVE_shift_eq : ∀ s ∈ Icc 0 T,
        VE_shift s = VE_shift 0 + ∫ u in (0 : ℝ)..s, g_shift u := fun s hs ↦ by
      have hts_le : tStar + s ≤ obj.tf := by dsimp [T] at hs; linarith [hs.2]
      have hV_sub := bangBangTrajectory_sub_eq_xsMax p hE hI hT obj v₀ htStar.1 le_rfl
        (le_add_of_nonneg_right hs.1) hts_le
      have hi := intervalIntegrable_gateField_const p hE hI hT (xs := obj.xsMax)
        (le_add_of_nonneg_right hs.1) htStar.1 hts_le hV_cont
      have h0 := congrArg (proj3 0) hV_sub
      rw [map_sub, ← (proj3 0).intervalIntegral_comp_comm hi] at h0
      have hcomp : (∫ r in tStar..(tStar + s), gateField p obj.xsMax (V r) 0) =
          ∫ u in (0 : ℝ)..s, g_shift u := by
        simpa only [add_zero, gateField_zero, VE_shift, g_shift] using
          (intervalIntegral.integral_comp_add_left (fun r ↦ (-(V r 0 - p.vE0) + p.gSE obj.xsMax) /
            p.tauE) tStar (a := 0) (b := s)).symm
      change V (tStar + s) 0 - V tStar 0 =
        ∫ r in tStar..(tStar + s), gateField p obj.xsMax (V r) 0 at h0
      dsimp only [VE_shift]; rw [add_zero]; linarith [hcomp]
    obtain ⟨hshift_ac, hshift_deriv⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT_nn hg_shift_int).mpr hVE_shift_eq
    have hsol := eq_const_excitatory_of_deriv hp.tauE_pos hT_nn hshift_ac hshift_deriv (t - tStar)
      ⟨sub_nonneg.mpr ht.1.le, sub_le_sub_right ht.2 tStar⟩
    rw [show VE_shift (t - tStar) = V t 0 by dsimp [VE_shift]; ring_nf,
      show VE_shift 0 = V tStar 0 by dsimp [VE_shift]; rw [add_zero]] at hsol
    rw [hsol]; ring

/-- Specialization of `bangBangTrajectory_zero_piecewise` to rest initial condition
`v₀ 0 = p.vE0` (lines 1136–1139). -/
theorem bangBangTrajectory_zero_piecewise_rest (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3))
    (hv0 : v₀ 0 = p.vE0) {tStar : ℝ} (htStar : tStar ∈ Icc 0 obj.tf) :
    let V := bangBangTrajectory p hE hI hT obj v₀ tStar
    (∀ t ∈ Icc 0 tStar, V t 0 = p.gSE obj.xsMin * (1 - Real.exp (-t / p.tauE)) + p.vE0) ∧
    (∀ t ∈ Set.Ioc tStar obj.tf, V t 0 =
      (p.vE0 + p.gSE obj.xsMax) * (1 - Real.exp (-(t - tStar) / p.tauE)) +
        (p.gSE obj.xsMin * (1 - Real.exp (-tStar / p.tauE)) + p.vE0) *
          Real.exp (-(t - tStar) / p.tauE)) := by
  intro V; obtain ⟨h1, h2⟩ := bangBangTrajectory_zero_piecewise p hE hI hT obj v₀ htStar
  exact ⟨fun t ht ↦ by rw [h1 t ht, hv0]; ring,
    fun t ht ↦ by rw [h2 t ht, h1 tStar (right_mem_Icc.mpr htStar.1), hv0]; ring⟩

/-- **Intended-domain non-vacuity witness for Theorem 6 and the piecewise `V_E*` formula**:
there exist an admissible `C^1` Gate Control system, an admissible pain objective, a global
optimal control `x_s^*`, and a switching time `t_* ∈ (\hat{t}, t_f) \subseteq (0, t_f)` satisfying
all hypotheses and conclusions of Theorems 5–6 (`optimalControl_switching_characterization`)
simultaneously under standard Lean axioms. -/
theorem exists_optimalSwitchingTime_characterization_witness :
    ∃ (p : GateControlSystem) (_hp : IsAdmissibleGateSystem p) (KE KI KT : ℝ≥0)
      (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
      (hT : LipschitzWith KT (responseT p)) (hE_cd : ContDiff ℝ 1 (responseE p))
      (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
      (obj : PainControlObjective) (_hobj : IsAdmissiblePainObjective obj)
      (v₀ : EuclideanSpace ℝ (Fin 3)) (xs_star : ℝ → ℝ)
      (hxs_star : IsAdmissibleControl obj xs_star) (K t_star : ℝ),
      let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
      let P := painAdjoint p hE_cd hI_cd hT_cd obj V_star
        (continuousOn_gateTrajectory p hE hI hT _hobj.tf_pos.le xs_star hxs_star.1
          hxs_star.ae_nonneg v₀)
      obj.xsMin < obj.xsMax ∧ obj.dSMax < p.tauT * obj.Q ∧ p.tauT * obj.Q < K ∧
      (p.tauT * obj.Q * Real.exp (obj.tf / p.tauT) - obj.dSMin) /
        (Real.exp (obj.tf / p.tauT) - 1) < K ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
        K < p.tauT * V_star t 2 - (p.tauT / p.tauI) * deriv (responseT p) (V_star t 2) * P t 1) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), deriv (responseE p) (V_star t 0) = 0) ∧
      (∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
        painCost p hE hI hT obj v₀ xs_star hxs_star ≤ painCost p hE hI hT obj v₀ xs hxs) ∧
      t_star ∈ Set.Ioo 0 obj.tf ∧ P t_star 2 = -p.tauT * obj.Q ∧
      tHat p.tauT obj.Q obj.dSMin obj.tf K < t_star ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), xs_star t = bangBangControl obj t_star t) ∧
      EqOn V_star (bangBangTrajectory p hE hI hT obj v₀ t_star) (Icc 0 obj.tf) ∧
      IsMinOn (bangBangCost p hE hI hT obj v₀) (Icc 0 obj.tf) t_star ∧
      (∫ σ in t_star..obj.tf,
          bangBangTrajectory p hE hI hT obj v₀ t_star σ 2 *
            bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star σ 2) +
        obj.Q * (p.gST obj.xsMax - p.gST obj.xsMin) +
        deriv obj.S (bangBangTrajectory p hE hI hT obj v₀ t_star obj.tf 2) *
          bangBangVariation p hE hI hT hE_cd hI_cd hT_cd obj v₀ t_star obj.tf 2 = 0 := by
  obtain ⟨p, hp, KE, KI, KT, hE, hI, hT, hE_cd, hI_cd, hT_cd, obj, hobj, v₀, xs_star, hxs_star,
    K, _, hxs_lt, hfinal, hKQ, hKexp, hK_upper, hE_zero, hopt, _, _, _, _, _, _⟩ :=
    exists_bangBang_switching_witness
  obtain ⟨t_star, hts_ioo, hPT_ts, hth_lt, hae, hEq, hmin, hchar⟩ :=
    optimalControl_switching_characterization p hE hI hT hE_cd hI_cd hT_cd obj hfinal v₀ xs_star
      hxs_star hopt hE_zero hKQ hKexp hK_upper
  exact ⟨p, hp, KE, KI, KT, hE, hI, hT, hE_cd, hI_cd, hT_cd, obj, hobj, v₀, xs_star, hxs_star,
    K, t_star, hxs_lt, hfinal, hKQ, hKexp, hK_upper, hE_zero, hopt, hts_ioo, hPT_ts, hth_lt,
    hae, hEq, hmin, hchar⟩

end ExcitatoryPiecewiseFormula

end Papers.arxiv_2501_14821
