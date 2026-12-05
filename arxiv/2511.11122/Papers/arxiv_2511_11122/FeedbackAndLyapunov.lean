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
public import Papers.arxiv_2511_11122.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Papers.arxiv_2511_11122.BellmanProps
import Papers.arxiv_2511_11122.CostAndLipschitz
import Papers.arxiv_2511_11122.OptimalFeedback
import Papers.arxiv_2511_11122.RiccatiBounds

/-!
# Closed-Loop Optimal Feedback Law and Value-Function Lyapunov Stability

Formalization of Theorem `\ref{thm: opt cont}` (Section 2 and Appendix B) and the Section 3.1
Lyapunov stability proposition of Yuyang Huang, Dante Kalise, and Hicham Kouhkouh,
*Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence Rates*
(`arXiv:2511.11122`), verified under standard Lean axioms:

1. **Optimal feedback control law**: differentiability with zero
   gradient at global minimizers (`M > 0`), Appendix B necessity of the feedback relation
   `α t = -gradient (valueFun lam M f) (y t)` at differentiability points alongside the
   unconditional a.e. speed identity `(1/2) ‖α t‖² = f(y t) - lam u_λ(y t)`, closed-loop
   feedback verification, and a `Fin 1` ridge counterexample showing necessity of differentiability.
2. **Lyapunov stability** (Section 3.1): unconditional monotone decrease of `shiftedValueFun` along
   optimal trajectories, full Lyapunov derivative identity `\eqref{Lyapunov ineq}`, metric Lyapunov
   stability of `globalMinimizers f` under `(A1)`--`(A3)`, strict decrease and exponential decay
   under `(B)`, and a `Fin 1` counterexample under `(A1)`--`(A3)` alone where `ũ` has flat spots
   outside `globalMinimizers f` and optimal trajectories stay bounded away from
   `globalMinimizers f`.

## Source correspondence
- Section 2 and Appendix B (`Proof of Theorem \ref{thm: opt cont}`).
- Section 3.1 (`\eqref{Lyapunov ineq}`, Lyapunov stability proposition).

## Formalization notes
- **Section 2**: the closed-loop equation `\dot{y}(t) = -Du_\lambda(y(t))`
  characterizes optimal controls when `u_\lambda` is differentiable a.e. along the trajectory
  (`isOptimalCtrl_of_ae_eq_neg_gradient`); without differentiability, a stationary curve `y ≡ 0`
  at a concave ridge where `fderiv` defaults to `0` satisfies `-gradient u_\lambda(y t) = 0`
  everywhere while failing optimality (`exists_neg_gradient_flow_not_isOptimalCtrl`).
- **Section 3.1**: under `(A1)`--`(A3)` alone, `shiftedValueFun` is a Lyapunov function
  (`isLyapunovFun_shiftedValueFun`) and `globalMinimizers f` is Lyapunov stable
  (`metric_lyapunov_stability_of_hasEnergyGap`), but strict decrease outside `globalMinimizers f`
  and asymptotic stability fail without an additional growth/PL hypothesis such as `(B)`
  (`exists_isNiceObj_not_strict_lyapunov_outside_minimizers`).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2511_11122
variable {n : ℕ}

/-! ### Private Calculus and Shifting Helpers -/

private lemma integral_interval_exp_neg_mul {lam T : ℝ} (hlam : 0 < lam) :
    ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) = (1 - Real.exp (-lam * T)) / lam := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r ↦ Real.exp (-lam * r) / (-lam)) (Real.exp (-lam * s)) s := fun s _ ↦ by
    have h1 := ((hasDerivAt_id s).const_mul (-lam)).exp.div_const (-lam)
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ (neg_ne_zero.2 hlam.ne')] using h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 T), mul_zero, Real.exp_zero]
  have hne := hlam.ne'; field_simp; ring

private lemma integral_interval_exp_pos_mul {lam T : ℝ} (hlam : 0 < lam) :
    ∫ s in (0 : ℝ)..T, Real.exp (lam * s) = (Real.exp (lam * T) - 1) / lam := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r ↦ Real.exp (lam * r) / lam) (Real.exp (lam * s)) s := fun s _ ↦ by
    have h1 := ((hasDerivAt_id s).const_mul lam).exp.div_const lam
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hlam.ne'] using h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 T), mul_zero, Real.exp_zero]
  have hne := hlam.ne'; field_simp

private lemma exp_mul_absolutelyContinuousOnInterval (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (c * s)) a b :=
  ((Real.contDiff_exp (n := (1 : ℕ))).comp
    (contDiff_const.mul contDiff_id)).contDiffOn.absolutelyContinuousOnInterval

private lemma differentiableAt_shiftedValueFun_iff {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hf : IsNiceObj f fLow fHigh) (z : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (shiftedValueFun lam M f) z ↔ DifferentiableAt ℝ (valueFun lam M f) z := by
  have hEq : shiftedValueFun lam M f = fun w ↦ valueFun lam M f w - globalMinVal f / lam :=
    funext fun w ↦ shiftedValueFun_eq_valueFun_sub hlam hM hf w
  have hEq' : valueFun lam M f = fun w ↦ shiftedValueFun lam M f w + globalMinVal f / lam := by
    ext w; rw [hEq]; ring
  exact ⟨fun h ↦ by rw [hEq']; exact h.add_const _, fun h ↦ by rw [hEq]; exact h.sub_const _⟩

private lemma gradient_shiftedValueFun_eq {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hf : IsNiceObj f fLow fHigh) (z : EuclideanSpace ℝ (Fin n)) :
    gradient (shiftedValueFun lam M f) z = gradient (valueFun lam M f) z := by
  have hEq : shiftedValueFun lam M f = fun w ↦ valueFun lam M f w - globalMinVal f / lam :=
    funext fun w ↦ shiftedValueFun_eq_valueFun_sub hlam hM hf w
  rw [hEq]
  simp only [gradient, fderiv_sub_const]

private lemma isOptimalCtrl_shift {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hopt : IsOptimalCtrl lam M f x α) {t : ℝ} (ht : 0 ≤ t) :
    IsOptimalCtrl lam M f (ctrlTrajectory x α t) (fun r ↦ α (r + t)) := by
  rw [isOptimalCtrl_iff]
  refine ⟨hopt.admissible.shift ht, ?_⟩
  have hcon := (bellmanMonotoneFun_const_iff_isOptimalCtrl hlam hf x hopt.admissible).2
    hopt 0 le_rfl t ht
  rw [bellmanMonotoneFun_zero, bellmanMonotoneFun_apply] at hcon
  have hIoo : (∫ s in Ioo (0 : ℝ) t,
      ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) =
      ∫ s in (0 : ℝ)..t,
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s) := by
    rw [intervalIntegral.integral_of_le ht, setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [hIoo] at hcon
  have hsp := costFunctional_split hlam ht hf x hopt.admissible
  exact mul_left_cancel₀ (Real.exp_pos (-lam * t)).ne' (by linarith [hopt.cost_eq])

private lemma ae_hasDerivAt_integral_cost {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsAdmissibleCtrl M α) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r,
          ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s))
        (((1 / 2 : ℝ) * ‖α t‖ ^ 2 + f (ctrlTrajectory x α t)) * Real.exp (-lam * t)) t := by
  let φ : ℝ → ℝ := fun s ↦
    ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)
  have hN : ∀ k : ℕ, ∀ᵐ t, t ∈ uIcc (0 : ℝ) ((k : ℝ) + 1) →
      HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, φ s) (φ t) t := fun k ↦ by
    have hk_int : IntervalIntegrable φ volume 0 ((k : ℝ) + 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ k + 1)).2
        ((hα.costFunctional_integrableOn hlam hf x).mono_set Ioc_subset_Ioi_self)
    filter_upwards [hk_int.ae_hasDerivAt_integral] with t ht hmem
    exact ht hmem 0 left_mem_uIcc
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.2 hN] with t ht ht0
  obtain ⟨k, hk⟩ := exists_nat_gt t
  exact ht k (uIcc_of_le (by positivity : (0 : ℝ) ≤ k + 1) ▸
    ⟨ht0.out.le, hk.le.trans (by linarith)⟩)

private lemma ae_hasDerivAt_valueFun_ctrlTrajectory_of_isOptimalCtrl {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt (fun r ↦ valueFun lam M f (ctrlTrajectory x α r))
        (lam * valueFun lam M f (ctrlTrajectory x α t) -
          ((1 / 2 : ℝ) * ‖α t‖ ^ 2 + f (ctrlTrajectory x α t))) t := by
  let φ : ℝ → ℝ := fun s ↦
    ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)
  let F : ℝ → ℝ := fun r ↦ Real.exp (lam * r) * (valueFun lam M f x - ∫ s in (0 : ℝ)..r, φ s)
  have hEq : ∀ r ≥ 0, valueFun lam M f (ctrlTrajectory x α r) = F r := fun r hr ↦ by
    have hcon := (bellmanMonotoneFun_const_iff_isOptimalCtrl hlam hf x hopt.admissible).2
      hopt 0 le_rfl r hr
    rw [bellmanMonotoneFun_zero, bellmanMonotoneFun_apply,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr] at hcon
    have hmul : Real.exp (-lam * r) * valueFun lam M f (ctrlTrajectory x α r) =
        valueFun lam M f x - ∫ s in (0 : ℝ)..r, φ s := by linarith
    dsimp only [F]
    calc valueFun lam M f (ctrlTrajectory x α r)
        = (Real.exp (lam * r) * Real.exp (-lam * r)) *
            valueFun lam M f (ctrlTrajectory x α r) := by
          rw [← Real.exp_add, show lam * r + -lam * r = 0 by ring, Real.exp_zero, one_mul]
      _ = Real.exp (lam * r) * (valueFun lam M f x - ∫ s in (0 : ℝ)..r, φ s) := by
          rw [mul_assoc, hmul]
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1
      (ae_hasDerivAt_integral_cost hlam hf x hopt.admissible)] with t htI ht0
  have hIt : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, φ s) (φ t) t := htI ht0
  have hexp : HasDerivAt (fun r ↦ Real.exp (lam * r)) (lam * Real.exp (lam * t)) t := by
    convert ((hasDerivAt_id' t).const_mul lam).exp using 1; ring
  have hF : HasDerivAt F
      (lam * Real.exp (lam * t) * (valueFun lam M f x - ∫ s in (0 : ℝ)..t, φ s) +
        Real.exp (lam * t) * (-φ t)) t :=
    hexp.mul ((hasDerivAt_const t (valueFun lam M f x)).sub hIt |>.congr_deriv (by simp))
  have hF_eq : (fun r ↦ valueFun lam M f (ctrlTrajectory x α r)) =ᶠ[𝓝 t] F :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht0) fun r hr ↦ hEq r hr.le
  have hderiv_val :
      lam * Real.exp (lam * t) * (valueFun lam M f x - ∫ s in (0 : ℝ)..t, φ s) +
          Real.exp (lam * t) * (-φ t) =
        lam * valueFun lam M f (ctrlTrajectory x α t) -
          ((1 / 2 : ℝ) * ‖α t‖ ^ 2 + f (ctrlTrajectory x α t)) := by
    have ht_eq := hEq t ht0.le
    dsimp only [F] at ht_eq
    have hexp_cancel : Real.exp (lam * t) * (-φ t) =
        -((1 / 2 : ℝ) * ‖α t‖ ^ 2 + f (ctrlTrajectory x α t)) := by
      dsimp only [φ]
      calc Real.exp (lam * t) *
            -(((1 / 2 : ℝ) * ‖α t‖ ^ 2 + f (ctrlTrajectory x α t)) * Real.exp (-lam * t))
          = -(((1 / 2 : ℝ) * ‖α t‖ ^ 2 + f (ctrlTrajectory x α t)) *
              (Real.exp (lam * t) * Real.exp (-lam * t))) := by ring
        _ = -((1 / 2 : ℝ) * ‖α t‖ ^ 2 + f (ctrlTrajectory x α t)) := by
            rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero, mul_one]
    rw [mul_assoc, ← ht_eq, hexp_cancel, sub_eq_add_neg]
  rw [hderiv_val] at hF
  exact hF.congr_of_eventuallyEq hF_eq

private lemma restrict_Ici_of_restrict_Ioi {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), P t) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), P t := by
  rwa [← Measure.restrict_congr_set Ioi_ae_eq_Ici]

private def optShiftedExpAux (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) (r : ℝ) : ℝ :=
  Real.exp (lam * r) * (shiftedValueFun lam M f x -
    ∫ s in (0 : ℝ)..r, ((1 / 2 : ℝ) * ‖α s‖ ^ 2 +
      shiftedObj f (ctrlTrajectory x α s)) * Real.exp (-lam * s))

private lemma optShiftedExpAux_zero (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) :
    optShiftedExpAux lam M f x α 0 = shiftedValueFun lam M f x := by
  simp [optShiftedExpAux]

private lemma shiftedValueFun_ctrlTrajectory_eq_optShiftedExpAux {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) {r : ℝ} (hr : 0 ≤ r) :
    shiftedValueFun lam M f (ctrlTrajectory x α r) = optShiftedExpAux lam M f x α r := by
  have hopt_sh : IsOptimalCtrl lam M (shiftedObj f) x α :=
    (isOptimalCtrl_shiftedObj_iff hlam hf).2 hopt
  have hcon := (bellmanMonotoneFun_const_iff_isOptimalCtrl hlam hf.shiftedObj x
    hopt.admissible).2 hopt_sh 0 le_rfl r hr
  rw [bellmanMonotoneFun_zero, bellmanMonotoneFun_apply, ← shiftedValueFun_def,
    ← shiftedValueFun_def, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hr] at hcon
  have hmul : Real.exp (-lam * r) * shiftedValueFun lam M f (ctrlTrajectory x α r) =
      shiftedValueFun lam M f x - ∫ s in (0 : ℝ)..r,
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s)) *
          Real.exp (-lam * s) := by linarith
  dsimp only [optShiftedExpAux]
  calc shiftedValueFun lam M f (ctrlTrajectory x α r)
      = (Real.exp (lam * r) * Real.exp (-lam * r)) *
          shiftedValueFun lam M f (ctrlTrajectory x α r) := by
        rw [← Real.exp_add, show lam * r + -lam * r = 0 by ring, Real.exp_zero, one_mul]
    _ = Real.exp (lam * r) * (shiftedValueFun lam M f x - ∫ s in (0 : ℝ)..r,
          ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s)) *
            Real.exp (-lam * s)) := by
        rw [mul_assoc, hmul]

private lemma optShiftedExpAux_absolutelyContinuousOnInterval {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα : IsAdmissibleCtrl M α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    AbsolutelyContinuousOnInterval (optShiftedExpAux lam M f x α) a b := by
  let φ : ℝ → ℝ := fun s ↦
    ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s)) * Real.exp (-lam * s)
  let T : ℝ := max a b
  have hT : 0 ≤ T := ha.trans (le_max_left a b)
  have hI : IntervalIntegrable φ volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
      ((hα.costFunctional_integrableOn hlam hf.shiftedObj x).mono_set Ioc_subset_Ioi_self)
  have hAC_T : AbsolutelyContinuousOnInterval (optShiftedExpAux lam M f x α) 0 T :=
    (exp_mul_absolutelyContinuousOnInterval lam 0 T).mul
      (((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval).sub
        (hI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc))
  have hsub : uIcc a b ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT]
    rcases le_total a b with hab | hba
    · rw [uIcc_of_le hab]; exact Icc_subset_Icc ha (le_max_right a b)
    · rw [uIcc_of_ge hba]; exact Icc_subset_Icc hb (le_max_left a b)
  exact hAC_T.mono hsub

private lemma optShiftedExpAux_ae_hasDerivAt {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα : IsAdmissibleCtrl M α) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt (optShiftedExpAux lam M f x α)
        (lam * optShiftedExpAux lam M f x α s -
          ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s))) s := by
  let φ : ℝ → ℝ := fun s ↦
    ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s)) * Real.exp (-lam * s)
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1
      (ae_hasDerivAt_integral_cost hlam hf.shiftedObj x hα)] with s hsI hs0
  have hIs : HasDerivAt (fun r ↦ ∫ r' in (0 : ℝ)..r, φ r') (φ s) s := hsI hs0
  have hexp : HasDerivAt (fun r ↦ Real.exp (lam * r)) (lam * Real.exp (lam * s)) s := by
    convert ((hasDerivAt_id' s).const_mul lam).exp using 1; ring
  have hF : HasDerivAt (optShiftedExpAux lam M f x α)
      (lam * Real.exp (lam * s) * (shiftedValueFun lam M f x - ∫ r in (0 : ℝ)..s, φ r) +
        Real.exp (lam * s) * (-φ s)) s :=
    hexp.mul ((hasDerivAt_const s (shiftedValueFun lam M f x)).sub hIs |>.congr_deriv
      (by simp))
  have hexp_cancel : Real.exp (lam * s) * (-φ s) =
      -((1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s)) := by
    dsimp only [φ]
    calc Real.exp (lam * s) *
          -(((1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s)) *
            Real.exp (-lam * s))
        = -(((1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s)) *
            (Real.exp (lam * s) * Real.exp (-lam * s))) := by ring
      _ = -((1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s)) := by
          rw [← Real.exp_add, show lam * s + -lam * s = 0 by ring, Real.exp_zero, mul_one]
  have hEq_d : lam * Real.exp (lam * s) * (shiftedValueFun lam M f x - ∫ r in (0 : ℝ)..s, φ r) +
        Real.exp (lam * s) * (-φ s) =
      lam * optShiftedExpAux lam M f x α s -
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s)) := by
    dsimp only [optShiftedExpAux]
    rw [mul_assoc, hexp_cancel]; ring
  rwa [hEq_d] at hF

/-! ### 1. Theorem 2.5 — Optimal Feedback Control Law -/

section OptimalFeedbackLaw

/-- For `M > 0`, the value function `valueFun lam M f` has zero gradient at every global
minimizer `z ∈ globalMinimizers f`. -/
theorem hasGradientAt_zero_valueFun_of_mem_globalMinimizers {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hM : 0 < M)
    (hf : IsNiceObj f fLow fHigh) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ globalMinimizers f) :
    HasGradientAt (valueFun lam M f) 0 z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_zero, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set v : ℝ := min M (ε / 2)
  have hv_pos : 0 < v := lt_min hM (half_pos hε)
  have hv_M : v ≤ M := min_le_left _ _
  have hv_eps : v ≤ ε / 2 := min_le_right _ _
  set ω : ℝ := (ε * v) / 2
  have hω_pos : 0 < ω := by positivity
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.1 hf.continuous.continuousAt ω hω_pos
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
  have hval_z : valueFun lam M f z = fLow / lam := by
    have h := (lam_mul_valueFun_eq_iff hf hlam hM.le z).2 hz
    exact (eq_div_iff hlam.ne').2 (by linarith)
  have hval_diff : valueFun lam M f y - valueFun lam M f z = shiftedValueFun lam M f y := by
    rw [shiftedValueFun_eq_valueFun_sub hlam hM.le hf y, hval_z, hf.low_eq_globalMinVal]
  simp only [zero_apply, sub_zero, Real.norm_eq_abs, hval_diff]
  rw [abs_of_nonneg (shiftedValueFun_nonneg hlam hM.le hf y)]
  rcases eq_or_ne y z with rfl | hyz
  · rw [(shiftedValueFun_eq_zero_iff hf hlam hM.le y).2 hz, sub_self, norm_zero, mul_zero]
  · set d : ℝ := ‖y - z‖
    have hd_pos : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hyz)
    set T : ℝ := d / v
    have hT_nn : 0 ≤ T := div_nonneg hd_pos.le hv_pos.le
    set w : EuclideanSpace ℝ (Fin n) := (v / d) • (z - y)
    have hw_norm : ‖w‖ = v := by
      simp only [w, norm_smul, Real.norm_of_nonneg (div_nonneg hv_pos.le hd_pos.le),
        norm_sub_rev z y]
      exact div_mul_cancel₀ v hd_pos.ne'
    have hα_adm : IsAdmissibleCtrl M (fun s ↦ if s < T then w else 0) :=
      (IsAdmissibleCtrl.const (hw_norm.le.trans hv_M)).piecewise
        (IsAdmissibleCtrl.zero hM.le) (T := T)
    have hreach : ctrlTrajectory y (fun _ ↦ w) T = z := by
      rw [ctrlTrajectory_const]; simp only [T, w, smul_smul]
      rw [show d / v * (v / d) = 1 by field_simp, one_smul, add_sub_cancel]
    have hpw := costFunctional_piecewise hlam hT_nn hf.shiftedObj y
      (IsAdmissibleCtrl.const (hw_norm.le.trans hv_M)) (IsAdmissibleCtrl.zero hM.le) (T := T)
    rw [hreach, costFunctional_zero_ctrl hlam (shiftedObj f) z,
      shiftedObj_eq_zero_iff.2 hz, zero_div, mul_zero, add_zero] at hpw
    have hle_val := valueFun_le_costFunctional hlam hf.shiftedObj (x := y) hα_adm
    rw [← shiftedValueFun_def, hpw] at hle_val
    have hseg_mem : ∀ s ∈ Icc (0 : ℝ) T, dist (ctrlTrajectory y (fun _ ↦ w) s) z < δ := by
      intro s hs
      have hdiff : ctrlTrajectory y (fun _ ↦ w) s - z = (1 - s / T) • (y - z) := by
        rw [ctrlTrajectory_const]
        dsimp only [T, w]
        have heq : s / (d / v) = s * (v / d) := by rw [div_div_eq_mul_div, mul_div_assoc]
        rw [heq]
        module
      have h1_nn : 0 ≤ 1 - s / T := sub_nonneg.2 ((div_le_one (div_pos hd_pos hv_pos)).2 hs.2)
      have h1_le : 1 - s / T ≤ 1 := sub_le_self 1 (div_nonneg hs.1 hT_nn)
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg h1_nn]
      exact (mul_le_of_le_one_left hd_pos.le h1_le).trans_lt (by simpa [dist_eq_norm] using hy)
    have hf_seg : ∀ s ∈ Icc (0 : ℝ) T,
        shiftedObj f (ctrlTrajectory y (fun _ ↦ w) s) ≤ ω := fun s hs ↦ by
      have hfs := hball (hseg_mem s hs)
      rw [Real.dist_eq] at hfs
      rw [shiftedObj_apply, ← mem_globalMinimizers_iff.1 hz]
      exact (le_abs_self _).trans hfs.le
    have hfn : Continuous fun s : ℝ ↦ ((1 / 2 : ℝ) * ‖w‖ ^ 2 +
        shiftedObj f (ctrlTrajectory y (fun _ ↦ w) s)) * Real.exp (-lam * s) := by
      simp_rw [ctrlTrajectory_const]
      exact (continuous_const.add (hf.shiftedObj.continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const)))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hconst := intervalIntegral.integral_const (a := (0 : ℝ)) (b := T)
      ((1 / 2 : ℝ) * v ^ 2 + ω)
    simp only [sub_zero, smul_eq_mul, mul_comm T _] at hconst
    have hhead_le : ∫ s in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖w‖ ^ 2 +
        shiftedObj f (ctrlTrajectory y (fun _ ↦ w) s)) * Real.exp (-lam * s) ≤
        ((1 / 2 : ℝ) * v ^ 2 + ω) * T := by
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hT_nn (hfn.intervalIntegrable 0 T)
        intervalIntegrable_const fun s hs ↦ ?_
      have h1 : 0 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 + shiftedObj f (ctrlTrajectory y (fun _ ↦ w) s) := by
        linarith [sq_nonneg ‖w‖, hf.shiftedObj.le_apply (ctrlTrajectory y (fun _ ↦ w) s)]
      have h2 : (1 / 2 : ℝ) * ‖w‖ ^ 2 + shiftedObj f (ctrlTrajectory y (fun _ ↦ w) s) ≤
          (1 / 2 : ℝ) * v ^ 2 + ω := by
        rw [hw_norm]; linarith [hf_seg s hs]
      have hexp1 : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
      nlinarith [Real.exp_pos (-lam * s)]
    have halg : ((1 / 2 : ℝ) * v ^ 2 + ω) * T = ((1 / 2 : ℝ) * v + ω / v) * d := by
      dsimp only [T]; field_simp
    have hrate : (1 / 2 : ℝ) * v + ω / v ≤ ε := by
      have h1 : (1 / 2 : ℝ) * v ≤ ε / 4 := by linarith
      have h2 : ω / v = ε / 2 := by dsimp only [ω]; field_simp
      linarith
    calc shiftedValueFun lam M f y ≤ ((1 / 2 : ℝ) * v ^ 2 + ω) * T := hle_val.trans hhead_le
      _ = ((1 / 2 : ℝ) * v + ω / v) * d := halg
      _ ≤ ε * d := mul_le_mul_of_nonneg_right hrate hd_pos.le

/-- For `M > 0`, `valueFun lam M f` is differentiable at every global minimizer
`z ∈ globalMinimizers f` with `gradient (valueFun lam M f) z = 0`. -/
theorem valueFun_differentiableAt_and_gradient_eq_zero_of_mem_globalMinimizers
    {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hM : 0 < M)
    (hf : IsNiceObj f fLow fHigh) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ globalMinimizers f) :
    DifferentiableAt ℝ (valueFun lam M f) z ∧ gradient (valueFun lam M f) z = 0 := by
  have hg := hasGradientAt_zero_valueFun_of_mem_globalMinimizers hlam hM hf hz
  exact ⟨hg.differentiableAt, hg.gradient⟩

/-- Appendix B necessity: along any optimal trajectory, at almost every
`t ≥ 0` where `valueFun lam M f` is differentiable at `ctrlTrajectory x α t`, the optimal control
satisfies `α t = -gradient (valueFun lam M f) (ctrlTrajectory x α t)`. -/
theorem ae_eq_neg_gradient_valueFun_of_isOptimalCtrl {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hopt : IsOptimalCtrl lam M f x α) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      DifferentiableAt ℝ (valueFun lam M f) (ctrlTrajectory x α t) →
        α t = -gradient (valueFun lam M f) (ctrlTrajectory x α t) := by
  have hval_der := restrict_Ici_of_restrict_Ioi
    (ae_hasDerivAt_valueFun_ctrlTrajectory_of_isOptimalCtrl hlam hf hopt)
  have hy_der := ctrlTrajectory_ae_hasDerivAt x hopt.admissible
  filter_upwards [hval_der, hy_der] with t hvt hyt hdiff
  have hchain : HasDerivAt (fun r ↦ valueFun lam M f (ctrlTrajectory x α r))
      ⟪gradient (valueFun lam M f) (ctrlTrajectory x α t), α t⟫_ℝ t := by
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t hyt
    simpa only [Function.comp_def, inner_gradient_left] using hcomp
  have hderiv_eq : ⟪gradient (valueFun lam M f) (ctrlTrajectory x α t), α t⟫_ℝ =
      lam * valueFun lam M f (ctrlTrajectory x α t) -
        ((1 / 2 : ℝ) * ‖α t‖ ^ 2 + f (ctrlTrajectory x α t)) :=
    hchain.unique hvt
  have hhjb := lam_mul_valueFun_add_half_sq_gradient_eq hlam hf hM hdiff
  have hnorm_sq : ‖α t + gradient (valueFun lam M f) (ctrlTrajectory x α t)‖ ^ 2 = 0 := by
    rw [norm_add_sq_real]
    linarith [real_inner_comm (α t) (gradient (valueFun lam M f) (ctrlTrajectory x α t))]
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq))

private lemma valueFun_sub_le_steering_near {lam M fLow fHigh v ε : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hv : 0 < v) (hvM : v ≤ M) (hε : 0 < ε) (z z' : EuclideanSpace ℝ (Fin n))
    (hf_ball : ∀ w ∈ closedBall z ‖z - z'‖, f w ≤ f z + ε)
    (hu_close : valueFun lam M f z - ε ≤ valueFun lam M f z') :
    valueFun lam M f z - valueFun lam M f z' ≤
      ((1 / 2 : ℝ) * v + (f z - lam * valueFun lam M f z + (1 + lam) * ε) / v) * ‖z' - z‖ := by
  have hM0 : 0 ≤ M := hv.le.trans hvM
  rcases eq_or_ne z z' with rfl | hzz'
  · simp
  set d : ℝ := ‖z - z'‖
  have hd_pos : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hzz')
  set τ : ℝ := d / v
  have hτ_pos : 0 < τ := div_pos hd_pos hv
  set w : EuclideanSpace ℝ (Fin n) := (v / d) • (z' - z)
  have hw_norm : ‖w‖ = v := by
    simp only [w, norm_smul, Real.norm_of_nonneg (div_nonneg hv.le hd_pos.le),
      norm_sub_rev z' z]
    exact div_mul_cancel₀ v hd_pos.ne'
  have hreach : ctrlTrajectory z (fun _ ↦ w) τ = z' := by
    rw [ctrlTrajectory_const]; simp only [τ, w, smul_smul]
    rw [show d / v * (v / d) = 1 by field_simp, one_smul, add_sub_cancel]
  have hdpp := valueFun_dpp hlam hM0 hτ_pos.le hf z
  have hbd : BddBelow {r | ∃ β, IsAdmissibleCtrl M β ∧
      r = (∫ s in (0 : ℝ)..τ, ((1 / 2 : ℝ) * ‖β s‖ ^ 2 + f (ctrlTrajectory z β s)) *
        Real.exp (-lam * s)) + Real.exp (-lam * τ) * valueFun lam M f (ctrlTrajectory z β τ)} := by
    refine ⟨fLow / lam, ?_⟩; rintro _ ⟨β, hβ, rfl⟩
    have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ_pos.le).2
      ((hβ.costFunctional_integrableOn hlam hf z).mono_set Ioc_subset_Ioi_self)
    have hc : Continuous fun s : ℝ ↦ fLow * Real.exp (-lam * s) := by fun_prop
    have h1 := intervalIntegral.integral_mono_on hτ_pos.le (hc.intervalIntegrable 0 τ) hI
      fun s _ ↦ mul_le_mul_of_nonneg_right
        (by linarith [sq_nonneg ‖β s‖, hf.le_apply (ctrlTrajectory z β s)]) (Real.exp_pos _).le
    rw [intervalIntegral.integral_const_mul, integral_interval_exp_neg_mul hlam] at h1
    linarith [mul_le_mul_of_nonneg_left (le_valueFun hlam hM0 hf (ctrlTrajectory z β τ))
      (Real.exp_pos (-lam * τ)).le,
      show fLow / lam = fLow * ((1 - Real.exp (-lam * τ)) / lam) +
        Real.exp (-lam * τ) * (fLow / lam) by ring]
  have hcs := csInf_le hbd ⟨fun _ ↦ w, IsAdmissibleCtrl.const (hw_norm.le.trans hvM), rfl⟩
  rw [← hdpp, hreach] at hcs
  have hfn : Continuous fun s : ℝ ↦ ((1 / 2 : ℝ) * ‖w‖ ^ 2 +
      f (ctrlTrajectory z (fun _ ↦ w) s)) * Real.exp (-lam * s) := by
    simp_rw [ctrlTrajectory_const]
    exact (continuous_const.add (hf.continuous.comp (continuous_const.add
      (continuous_id.smul continuous_const)))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hc_int : IntervalIntegrable (fun s ↦ ((1 / 2 : ℝ) * v ^ 2 + (f z + ε)) *
      Real.exp (-lam * s)) volume 0 τ :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hseg_le : ∫ s in (0 : ℝ)..τ, ((1 / 2 : ℝ) * ‖w‖ ^ 2 +
      f (ctrlTrajectory z (fun _ ↦ w) s)) * Real.exp (-lam * s) ≤
      ((1 / 2 : ℝ) * v ^ 2 + (f z + ε)) * ((1 - Real.exp (-lam * τ)) / lam) := by
    have hm := intervalIntegral.integral_mono_on hτ_pos.le (hfn.intervalIntegrable 0 τ) hc_int
      fun s hs ↦ ?_
    · rw [intervalIntegral.integral_const_mul, integral_interval_exp_neg_mul hlam] at hm
      exact hm
    · have hmem : ctrlTrajectory z (fun _ ↦ w) s ∈ closedBall z d := by
        rw [mem_closedBall, dist_eq_norm, ctrlTrajectory_const, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hs.1, hw_norm]
        exact (mul_le_mul_of_nonneg_right hs.2 hv.le).trans_eq (div_mul_cancel₀ d hv.ne')
      have hfs := hf_ball _ hmem
      rw [hw_norm]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have h1_sub_nn : 0 ≤ 1 - Real.exp (-lam * τ) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))
  have htail_le : -(1 - Real.exp (-lam * τ)) * valueFun lam M f z' ≤
      -(1 - Real.exp (-lam * τ)) * (valueFun lam M f z - ε) := by
    nlinarith
  have hcomb : valueFun lam M f z - valueFun lam M f z' ≤
      ((1 / 2 : ℝ) * v ^ 2 + (f z - lam * valueFun lam M f z + (1 + lam) * ε)) *
        ((1 - Real.exp (-lam * τ)) / lam) := by
    have heq : ((1 / 2 : ℝ) * v ^ 2 + (f z + ε)) * ((1 - Real.exp (-lam * τ)) / lam) -
        (1 - Real.exp (-lam * τ)) * (valueFun lam M f z - ε) =
        ((1 / 2 : ℝ) * v ^ 2 + (f z - lam * valueFun lam M f z + (1 + lam) * ε)) *
          ((1 - Real.exp (-lam * τ)) / lam) := by
      field_simp [hlam.ne']; ring
    linarith
  have hle_tau : (1 - Real.exp (-lam * τ)) / lam ≤ τ := by
    have h1 : 1 - lam * τ ≤ Real.exp (-lam * τ) := by linarith [Real.add_one_le_exp (-lam * τ)]
    exact (div_le_iff₀ hlam).2 (by linarith)
  have hAz : 0 ≤ f z - lam * valueFun lam M f z := by
    have h := mul_le_mul_of_nonneg_left (valueFun_le_div hlam hM0 hf z) hlam.le
    rw [mul_div_cancel₀ _ hlam.ne'] at h
    linarith
  have hfac_nn : 0 ≤ (1 / 2 : ℝ) * v ^ 2 + (f z - lam * valueFun lam M f z + (1 + lam) * ε) := by
    positivity
  have hfin := hcomb.trans (mul_le_mul_of_nonneg_left hle_tau hfac_nn)
  have halg : ((1 / 2 : ℝ) * v ^ 2 + (f z - lam * valueFun lam M f z + (1 + lam) * ε)) * τ =
      ((1 / 2 : ℝ) * v + (f z - lam * valueFun lam M f z + (1 + lam) * ε) / v) * ‖z' - z‖ := by
    dsimp only [τ, d]; rw [norm_sub_rev z z']; field_simp [hv.ne']
  linarith

/-- Unconditional a.e. speed identity along any optimal trajectory when
`√(2 * (fHigh - fLow)) ≤ M`:
`(1 / 2) * ‖α t‖² = f (ctrlTrajectory x α t) - lam * valueFun lam M f (ctrlTrajectory x α t)`
for almost every `t ≥ 0`, without requiring differentiability of `valueFun`. -/
theorem ae_norm_sq_eq_of_isOptimalCtrl {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hopt : IsOptimalCtrl lam M f x α) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      (1 / 2 : ℝ) * ‖α t‖ ^ 2 =
        f (ctrlTrajectory x α t) - lam * valueFun lam M f (ctrlTrajectory x α t) := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  have hval_der := restrict_Ici_of_restrict_Ioi
    (ae_hasDerivAt_valueFun_ctrlTrajectory_of_isOptimalCtrl hlam hf hopt)
  have hy_der := ctrlTrajectory_ae_hasDerivAt x hopt.admissible
  rw [ae_restrict_iff' measurableSet_Ici] at hval_der hy_der ⊢
  filter_upwards [hval_der, hy_der] with t hvt hyt ht0
  have hvt' := hvt ht0
  have hyt' := hyt ht0
  set y := ctrlTrajectory x α
  set u := valueFun lam M f
  set A : ℝ := f (y t) - lam * u (y t)
  have hA_nn : 0 ≤ A := by
    have h := mul_le_mul_of_nonneg_left (valueFun_le_div hlam hM0 hf (y t)) hlam.le
    rw [mul_div_cancel₀ _ hlam.ne'] at h
    dsimp only [A, u]; linarith
  have hA_le : A ≤ fHigh - fLow := by
    have h1 := hf.apply_le (y t)
    have h2 := lam_mul_valueFun_ge hf hlam hM0 (y t)
    dsimp only [A, u]; linarith
  rcases hM0.eq_or_lt with rfl | hMpos
  · have hα0 : α t = 0 := norm_le_zero_iff.1 (hopt.admissible.norm_le ht0)
    have hsqrt0 : √(2 * (fHigh - fLow)) = 0 := le_antisymm hM (Real.sqrt_nonneg _)
    have hfl : fHigh - fLow ≤ 0 := by
      have hsq : (√(2 * (fHigh - fLow))) ^ 2 = 0 := by rw [hsqrt0]; norm_num
      rw [Real.sq_sqrt (by linarith [hf.low_le_high])] at hsq
      linarith
    have hA0 : A = 0 := le_antisymm (hA_le.trans hfl) hA_nn
    rw [hα0, norm_zero]; dsimp only [A, u] at hA0; linarith
  · have hv_ineq : ∀ {v : ℝ}, 0 < v → v ≤ M →
        (1 / 2 : ℝ) * ‖α t‖ ^ 2 + A ≤ ((1 / 2 : ℝ) * v + A / v) * ‖α t‖ := by
      intro v hv hvM
      refine le_of_forall_pos_le_add fun ε₀ hε₀ ↦ ?_
      set ε : ℝ := ε₀ / ((1 + lam) * (‖α t‖ + 1) / v + 1)
      have hε_pos : 0 < ε := by positivity
      obtain ⟨δf, hδf, hball_f⟩ := Metric.continuousAt_iff.1 hf.continuous.continuousAt ε hε_pos
      obtain ⟨δu, hδu, hball_u⟩ :=
        Metric.continuousAt_iff.1 (continuous_valueFun hlam hM0 hf).continuousAt ε hε_pos
      have hy_cont : ContinuousAt y t := hyt'.continuousAt
      obtain ⟨δt, hδt, hball_t⟩ :=
        Metric.continuousAt_iff.1 hy_cont (min δf δu) (lt_min hδf hδu)
      have hlim_lhs : Tendsto (fun h : ℝ ↦ h⁻¹ * (u (y t) - u (y (t + h)))) (𝓝[>] 0)
          (𝓝 ((1 / 2 : ℝ) * ‖α t‖ ^ 2 + A)) := by
        have hs := (hvt'.neg).tendsto_slope_zero_right
        have heq : (fun h : ℝ ↦ h⁻¹ * (u (y t) - u (y (t + h)))) =
            fun h : ℝ ↦ h⁻¹ • (-u (y (t + h)) - -u (y t)) := by
          ext h; rw [smul_eq_mul]; ring
        rw [heq]
        simpa [A, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hs
      have hlim_rhs : Tendsto (fun h : ℝ ↦
          ((1 / 2 : ℝ) * v + (A + (1 + lam) * ε) / v) * ‖h⁻¹ • (y (t + h) - y t)‖) (𝓝[>] 0)
          (𝓝 (((1 / 2 : ℝ) * v + (A + (1 + lam) * ε) / v) * ‖α t‖)) :=
        tendsto_const_nhds.mul hyt'.tendsto_slope_zero_right.norm
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          h⁻¹ * (u (y t) - u (y (t + h))) ≤
            ((1 / 2 : ℝ) * v + (A + (1 + lam) * ε) / v) * ‖h⁻¹ • (y (t + h) - y t)‖ := by
        filter_upwards [Ioo_mem_nhdsGT hδt] with h hh
        have hh_pos : 0 < h := hh.1
        have hdist_th : dist (t + h) t < δt := by
          simpa [Real.dist_eq, abs_of_pos hh_pos] using hh.2
        have hdy : dist (y (t + h)) (y t) < min δf δu := hball_t hdist_th
        have hst := valueFun_sub_le_steering_near hlam hf hv hvM hε_pos (y t) (y (t + h))
          (fun w hw ↦ by
            have hwf : dist w (y t) < δf := by
              refine (mem_closedBall.1 hw).trans_lt ?_
              rw [← dist_eq_norm, dist_comm]
              exact hdy.trans_le (min_le_left _ _)
            have hfb := hball_f hwf
            rw [Real.dist_eq] at hfb
            linarith [(abs_lt.1 hfb).2])
          (by
            have hdu : dist (y (t + h)) (y t) < δu := hdy.trans_le (min_le_right _ _)
            have hub := hball_u hdu
            rw [Real.dist_eq] at hub
            linarith [(abs_lt.1 hub).1])
        have hnorm_eq : h⁻¹ * ‖y (t + h) - y t‖ = ‖h⁻¹ • (y (t + h) - y t)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh_pos.le)]
        calc h⁻¹ * (u (y t) - u (y (t + h)))
            ≤ h⁻¹ * (((1 / 2 : ℝ) * v + (A + (1 + lam) * ε) / v) * ‖y (t + h) - y t‖) :=
              mul_le_mul_of_nonneg_left hst (inv_nonneg.2 hh_pos.le)
          _ = ((1 / 2 : ℝ) * v + (A + (1 + lam) * ε) / v) * ‖h⁻¹ • (y (t + h) - y t)‖ := by
              rw [← hnorm_eq]; ring
      have hlim_ineq := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
      have herr_le : ((1 + lam) * ε / v) * ‖α t‖ ≤ ε₀ := by
        have hden_pos : 0 < (1 + lam) * (‖α t‖ + 1) / v + 1 := by positivity
        have hnum_le : (1 + lam) * ‖α t‖ / v ≤ (1 + lam) * (‖α t‖ + 1) / v + 1 := by
          have h1 : (1 + lam) * ‖α t‖ / v ≤ (1 + lam) * (‖α t‖ + 1) / v := by
            gcongr; linarith
          linarith
        calc ((1 + lam) * ε / v) * ‖α t‖
            = ε₀ * (((1 + lam) * ‖α t‖ / v) / ((1 + lam) * (‖α t‖ + 1) / v + 1)) := by
              dsimp only [ε]; ring
          _ ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden_pos).2 hnum_le) hε₀.le
          _ = ε₀ := mul_one _
      have halg : ((1 / 2 : ℝ) * v + (A + (1 + lam) * ε) / v) * ‖α t‖ =
          ((1 / 2 : ℝ) * v + A / v) * ‖α t‖ + ((1 + lam) * ε / v) * ‖α t‖ := by ring
      linarith
    rcases hA_nn.eq_or_lt with hA0 | hA_pos
    · have hhalf : (1 / 2 : ℝ) * ‖α t‖ ^ 2 ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        set δ : ℝ := min M (ε / (‖α t‖ + 1))
        have hδ_pos : 0 < δ := lt_min hMpos (div_pos hε (by positivity))
        have hi := hv_ineq hδ_pos (min_le_left _ _)
        rw [← hA0, zero_div, add_zero] at hi
        have h1 : ((1 / 2 : ℝ) * δ) * ‖α t‖ ≤ ε := by
          have hδ_le : δ ≤ ε / (‖α t‖ + 1) := min_le_right _ _
          have h2 : δ * ‖α t‖ ≤ ε := by
            calc δ * ‖α t‖ ≤ (ε / (‖α t‖ + 1)) * (‖α t‖ + 1) :=
                  mul_le_mul hδ_le (by linarith) (norm_nonneg _) (by positivity)
              _ = ε := div_mul_cancel₀ ε (by positivity)
          linarith
        linarith
      have hsq0 : ‖α t‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      rw [hsq0, mul_zero, ← hA0]
    · set v : ℝ := √(2 * A)
      have hv_pos : 0 < v := Real.sqrt_pos.2 (by linarith)
      have hv_M : v ≤ M := (Real.sqrt_le_sqrt (by linarith)).trans hM
      have hi := hv_ineq hv_pos hv_M
      have hv_sq : v * v = 2 * A := Real.mul_self_sqrt (by linarith)
      have hmid : (1 / 2 : ℝ) * v + A / v = v := by
        field_simp [hv_pos.ne']; nlinarith
      rw [hmid] at hi
      have hdiff_sq : (1 / 2 : ℝ) * (‖α t‖ - v) ^ 2 ≤ 0 := by
        have hv2 : v ^ 2 = 2 * A := by rw [sq, hv_sq]
        linarith
      have heq_sq : (‖α t‖ - v) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      have hnorm : ‖α t‖ = v := sub_eq_zero.1 (sq_eq_zero_iff.1 heq_sq)
      rw [hnorm, sq, hv_sq]
      linarith

/-- Closed-loop feedback sufficiency / verification: if `α` is
`M`-admissible and satisfies `DifferentiableAt ℝ (valueFun lam M f) (ctrlTrajectory x α t) ∧
α t = -gradient (valueFun lam M f) (ctrlTrajectory x α t)` a.e. on `[0, ∞)`, then
`IsOptimalCtrl lam M f x α`. -/
theorem isOptimalCtrl_of_ae_eq_neg_gradient {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsAdmissibleCtrl M α)
    (hgrad : ∀ᵐ t ∂volume.restrict (Ici 0),
      DifferentiableAt ℝ (valueFun lam M f) (ctrlTrajectory x α t) ∧
        α t = -gradient (valueFun lam M f) (ctrlTrajectory x α t)) :
    IsOptimalCtrl lam M f x α := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  rw [← bellmanMonotoneFun_const_iff_isOptimalCtrl hlam hf x hα]
  suffices h0 : ∀ t ≥ 0, bellmanMonotoneFun lam M f x α t = bellmanMonotoneFun lam M f x α 0 by
    intro t₁ ht₁ t₂ ht₂; rw [h0 t₁ ht₁, h0 t₂ ht₂]
  intro t ht
  let φ : ℝ → ℝ := fun s ↦
    ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)
  let h : ℝ → ℝ := fun s ↦
    (∫ r in (0 : ℝ)..s, φ r) + Real.exp (-lam * s) * valueFun lam M f (ctrlTrajectory x α s)
  have hI : IntervalIntegrable φ volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
      ((hα.costFunctional_integrableOn hlam hf x).mono_set Ioc_subset_Ioi_self)
  have hI_ac : AbsolutelyContinuousOnInterval (fun s ↦ ∫ r in (0 : ℝ)..s, φ r) 0 t :=
    hI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hexp_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (-lam * s)) 0 t :=
    exp_mul_absolutelyContinuousOnInterval (-lam) 0 t
  have huy_ac : AbsolutelyContinuousOnInterval (fun s ↦ valueFun lam M f (ctrlTrajectory x α s))
      0 t :=
    (lipschitzWith_valueFun hlam hf hM).comp_absolutelyContinuousOnInterval
      (ctrlTrajectory_absolutelyContinuousOnInterval x hα le_rfl ht)
  have hh_ac : AbsolutelyContinuousOnInterval h 0 t := hI_ac.add (hexp_ac.mul huy_ac)
  have hder_int : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t),
      HasDerivAt (fun r ↦ ∫ r' in (0 : ℝ)..r, φ r') (φ s) s :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioi_self : Ioc 0 t ⊆ Ioi 0) le_rfl)
      (ae_hasDerivAt_integral_cost hlam hf x hα)
  have hy_der : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t),
      HasDerivAt (ctrlTrajectory x α) (α s) s :=
    ae_mono (Measure.restrict_mono (show Ioc (0 : ℝ) t ⊆ Ici 0 from fun _ hs ↦ hs.1.le) le_rfl)
      (ctrlTrajectory_ae_hasDerivAt x hα)
  have hgrad_loc : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t),
      DifferentiableAt ℝ (valueFun lam M f) (ctrlTrajectory x α s) ∧
        α s = -gradient (valueFun lam M f) (ctrlTrajectory x α s) :=
    ae_mono (Measure.restrict_mono (show Ioc (0 : ℝ) t ⊆ Ici 0 from fun _ hs ↦ hs.1.le) le_rfl)
      hgrad
  have hder_zero : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), deriv h s = 0 := by
    filter_upwards [hder_int, hy_der, hgrad_loc] with s hsI hsy ⟨hdiff, hαeq⟩
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-lam * r)) (-lam * Real.exp (-lam * s)) s := by
      convert ((hasDerivAt_id' s).const_mul (-lam)).exp using 1; ring
    have huy_d : HasDerivAt (fun r ↦ valueFun lam M f (ctrlTrajectory x α r))
        ⟪gradient (valueFun lam M f) (ctrlTrajectory x α s), α s⟫_ℝ s := by
      have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt s hsy
      simpa only [Function.comp_def, inner_gradient_left] using hcomp
    have hprod_d := hexp_d.mul huy_d
    have hh_d : HasDerivAt h (φ s + (-lam * Real.exp (-lam * s) *
        valueFun lam M f (ctrlTrajectory x α s) + Real.exp (-lam * s) *
          ⟪gradient (valueFun lam M f) (ctrlTrajectory x α s), α s⟫_ℝ)) s :=
      hsI.add hprod_d
    rw [hh_d.deriv]
    have hhjb := lam_mul_valueFun_add_half_sq_gradient_eq hlam hf hM hdiff
    dsimp only [φ]
    rw [hαeq, norm_neg, inner_neg_right, real_inner_self_eq_norm_sq]
    have hval0 : ((1 / 2 : ℝ) * ‖gradient (valueFun lam M f) (ctrlTrajectory x α s)‖ ^ 2 +
        f (ctrlTrajectory x α s)) -
        lam * valueFun lam M f (ctrlTrajectory x α s) -
        ‖gradient (valueFun lam M f) (ctrlTrajectory x α s)‖ ^ 2 = 0 := by linarith
    calc ((1 / 2 : ℝ) * ‖gradient (valueFun lam M f) (ctrlTrajectory x α s)‖ ^ 2 +
          f (ctrlTrajectory x α s)) * Real.exp (-lam * s) +
          (-lam * Real.exp (-lam * s) * valueFun lam M f (ctrlTrajectory x α s) +
          Real.exp (-lam * s) *
            -(‖gradient (valueFun lam M f) (ctrlTrajectory x α s)‖ ^ 2))
        = (((1 / 2 : ℝ) * ‖gradient (valueFun lam M f) (ctrlTrajectory x α s)‖ ^ 2 +
            f (ctrlTrajectory x α s)) -
            lam * valueFun lam M f (ctrlTrajectory x α s) -
            ‖gradient (valueFun lam M f) (ctrlTrajectory x α s)‖ ^ 2) * Real.exp (-lam * s) := by
          ring
      _ = 0 := by rw [hval0, zero_mul]
  have hftc := hh_ac.integral_deriv_eq_sub
  have hint_zero : ∫ s in (0 : ℝ)..t, deriv h s = 0 := by
    rw [intervalIntegral.integral_of_le ht]
    rw [integral_congr_ae hder_zero, integral_zero]
  have heq : h t = h 0 := by linarith
  have hbell_t : bellmanMonotoneFun lam M f x α t = h t := by
    rw [bellmanMonotoneFun_apply, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le ht]
  have hbell_0 : bellmanMonotoneFun lam M f x α 0 = h 0 := by
    simp [h]
  rw [hbell_t, hbell_0, heq]

/-- Closed-loop feedback verification assuming `Measurable α`, `α t = -gradient u (y t)` for all
`t ≥ 0`, and a.e. differentiability along the trajectory (`IsAdmissibleCtrl` is derived
automatically via `norm_gradient_valueFun_le`). -/
theorem isOptimalCtrl_of_eq_neg_gradient_of_ae_differentiableAt {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα_meas : Measurable α)
    (hgrad : ∀ t ≥ 0, α t = -gradient (valueFun lam M f) (ctrlTrajectory x α t))
    (hdiff : ∀ᵐ t ∂volume.restrict (Ici 0),
      DifferentiableAt ℝ (valueFun lam M f) (ctrlTrajectory x α t)) :
    IsOptimalCtrl lam M f x α := by
  have hα_adm : IsAdmissibleCtrl M α := isAdmissibleCtrl_iff.2 ⟨hα_meas, fun t ht ↦ by
    rw [hgrad t ht, norm_neg]
    exact (norm_gradient_valueFun_le hlam hf hM).trans hM⟩
  refine isOptimalCtrl_of_ae_eq_neg_gradient hlam hf hM hα_adm ?_
  rw [ae_restrict_iff' measurableSet_Ici] at hdiff ⊢
  filter_upwards [hdiff] with t ht ht0
  exact ⟨ht ht0, hgrad t ht0⟩

/-- Closed-loop feedback verification assuming `Measurable α` and everywhere differentiability +
feedback relation `α t = -gradient (valueFun lam M f) (ctrlTrajectory x α t)` on `[0, ∞)`. -/
theorem isOptimalCtrl_of_forall_eq_neg_gradient {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα_meas : Measurable α)
    (hgrad : ∀ t ≥ 0,
      DifferentiableAt ℝ (valueFun lam M f) (ctrlTrajectory x α t) ∧
        α t = -gradient (valueFun lam M f) (ctrlTrajectory x α t)) :
    IsOptimalCtrl lam M f x α :=
  isOptimalCtrl_of_eq_neg_gradient_of_ae_differentiableAt hlam hf hM hα_meas
    (fun t ht ↦ (hgrad t ht).2)
    ((ae_restrict_iff' measurableSet_Ici).2 (.of_forall fun t ht ↦ (hgrad t ht).1))

/-- Complete equivalence when `valueFun lam M f` is a.e.
differentiable along `ctrlTrajectory x α`: `α` is optimal iff `α t = -gradient u (y t)` a.e. -/
theorem isOptimalCtrl_iff_ae_eq_neg_gradient_of_ae_differentiableAt {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsAdmissibleCtrl M α)
    (hdiff : ∀ᵐ t ∂volume.restrict (Ici 0),
      DifferentiableAt ℝ (valueFun lam M f) (ctrlTrajectory x α t)) :
    IsOptimalCtrl lam M f x α ↔
      ∀ᵐ t ∂volume.restrict (Ici 0),
        α t = -gradient (valueFun lam M f) (ctrlTrajectory x α t) := by
  refine ⟨fun hopt ↦ ?_, fun hgrad ↦ ?_⟩
  · filter_upwards [ae_eq_neg_gradient_valueFun_of_isOptimalCtrl hlam hf hM hopt, hdiff]
      with t h1 h2
    exact h1 h2
  · refine isOptimalCtrl_of_ae_eq_neg_gradient hlam hf hM hα ?_
    filter_upwards [hdiff, hgrad] with t h1 h2
    exact ⟨h1, h2⟩

/-- **Ridge non-sufficiency counterexample**: for
`f(z) = 1 - min ‖z‖ 1` on `EuclideanSpace ℝ (Fin 1)` with `lam = 1/4` and `M = 10`
(`√(2(fHigh - fLow)) = √2 ≤ 10`), `valueFun (1/4) 10 f` is even and NOT differentiable at the
concave ridge `0`. Because `fderiv` defaults to `0` at non-differentiability points, the
stationary control `α = 0` satisfies `α t = -gradient (valueFun (1/4) 10 f) (ctrlTrajectory 0 α t)`
everywhere, yet `¬ IsOptimalCtrl (1/4) 10 f 0 0`. -/
theorem exists_neg_gradient_flow_not_isOptimalCtrl :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsNiceObj f 0 1 ∧
      ¬ DifferentiableAt ℝ (valueFun (1 / 4) 10 f) 0 ∧
      IsAdmissibleCtrl 10 (0 : ℝ → EuclideanSpace ℝ (Fin 1)) ∧
      (∀ t : ℝ, (0 : ℝ → EuclideanSpace ℝ (Fin 1)) t =
        -gradient (valueFun (1 / 4) 10 f) (ctrlTrajectory 0 0 t)) ∧
      ¬ IsOptimalCtrl (1 / 4) 10 f 0 0 := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ 1 - min ‖z‖ 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hf_nice : IsNiceObj f 0 1 := by
    have hb : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z ↦
      ⟨by linarith [min_le_right ‖z‖ (1 : ℝ)], by linarith [le_min (norm_nonneg z) zero_le_one]⟩
    have hfe0 : f e₀ = 0 := by simp [f, he₀_norm]
    exact isNiceObj_iff.2 ⟨continuous_const.sub (continuous_norm.min continuous_const), hb,
      le_antisymm (le_globalMinVal fun z ↦ (hb z).1)
        (hfe0 ▸ globalMinVal_le ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ (hb z).1⟩ e₀)⟩
  have hM_bound : √(2 * ((1 : ℝ) - 0)) ≤ (10 : ℝ) := by
    have : √(2 * ((1 : ℝ) - 0)) ≤ √100 := Real.sqrt_le_sqrt (by norm_num)
    simpa [show (100 : ℝ) = 10 ^ 2 by norm_num] using this
  have hu_even : ∀ z, valueFun (1 / 4) 10 f (-z) = valueFun (1 / 4) 10 f z := by
    have hle : ∀ w, valueFun (1 / 4) 10 f (-w) ≤ valueFun (1 / 4) 10 f w := fun w ↦ by
      refine le_valueFun_of_forall (by norm_num) fun α hα ↦ ?_
      let α' : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ -α s
      have hα' : IsAdmissibleCtrl 10 α' := isAdmissibleCtrl_iff.2 ⟨hα.measurable.neg, fun s hs ↦ by
        simpa [α', norm_neg] using hα.norm_le hs⟩
      have hcost_eq : costFunctional (1 / 4) f w α = costFunctional (1 / 4) f (-w) α' := by
        simp only [costFunctional_apply, α', norm_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        have htraj_eq : ctrlTrajectory w α s = -ctrlTrajectory (-w) α' s := by
          simp only [ctrlTrajectory_apply, α', intervalIntegral.integral_neg]; abel
        have hf_even : f (-ctrlTrajectory (-w) α' s) = f (ctrlTrajectory (-w) α' s) := by
          dsimp only [f]; rw [norm_neg]
        rw [htraj_eq, hf_even]
      rw [hcost_eq]
      exact valueFun_le_costFunctional (by norm_num) hf_nice hα'
    intro z
    exact le_antisymm (hle z) (by simpa using hle (-z))
  have hu_lt : valueFun (1 / 4) 10 f 0 ≤ 3 / 2 := by
    let β : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ if s < 1 then e₀ else 0
    have hβ_adm : IsAdmissibleCtrl 10 β :=
      (IsAdmissibleCtrl.const (by rw [he₀_norm]; norm_num)).piecewise
        (IsAdmissibleCtrl.zero (by norm_num)) (T := 1)
    have hval_le := valueFun_le_costFunctional (lam := 1 / 4) (M := 10)
      (by norm_num) hf_nice (x := 0) hβ_adm
    have hpw := costFunctional_piecewise (lam := 1 / 4) (M := 10) (by norm_num) zero_le_one
      hf_nice 0 (IsAdmissibleCtrl.const (by rw [he₀_norm]; norm_num : ‖e₀‖ ≤ 10))
      (IsAdmissibleCtrl.zero (by norm_num)) (T := 1)
    have hreach : ctrlTrajectory 0 (fun _ ↦ e₀) 1 = e₀ := by simp
    have hfe0 : f e₀ = 0 := by simp [f, he₀_norm]
    rw [hreach, costFunctional_zero_ctrl (by norm_num), hfe0, zero_div, mul_zero, add_zero] at hpw
    have hfn : Continuous fun s : ℝ ↦ ((1 / 2 : ℝ) * ‖e₀‖ ^ 2 +
        f (ctrlTrajectory 0 (fun _ ↦ e₀) s)) * Real.exp (-(1 / 4 : ℝ) * s) := by
      simp_rw [ctrlTrajectory_const]
      exact (continuous_const.add (hf_nice.continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const)))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hhead : ∫ s in (0 : ℝ)..1, ((1 / 2 : ℝ) * ‖e₀‖ ^ 2 +
        f (ctrlTrajectory 0 (fun _ ↦ e₀) s)) * Real.exp (-(1 / 4 : ℝ) * s) ≤ 3 / 2 := by
      have hc := intervalIntegral.integral_const (a := (0 : ℝ)) (b := 1) (3 / 2 : ℝ)
      simp only [sub_zero, smul_eq_mul, one_mul] at hc
      rw [← hc]
      refine intervalIntegral.integral_mono_on zero_le_one (hfn.intervalIntegrable 0 1)
        intervalIntegrable_const fun s hs ↦ ?_
      have h1 : 0 ≤ (1 / 2 : ℝ) * ‖e₀‖ ^ 2 + f (ctrlTrajectory 0 (fun _ ↦ e₀) s) := by
        linarith [sq_nonneg ‖e₀‖, hf_nice.le_apply (ctrlTrajectory 0 (fun _ ↦ e₀) s)]
      have h2 : (1 / 2 : ℝ) * ‖e₀‖ ^ 2 + f (ctrlTrajectory 0 (fun _ ↦ e₀) s) ≤ 3 / 2 := by
        rw [he₀_norm]; linarith [hf_nice.apply_le (ctrlTrajectory 0 (fun _ ↦ e₀) s)]
      have hexp1 : Real.exp (-(1 / 4 : ℝ) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
      nlinarith [Real.exp_pos (-(1 / 4 : ℝ) * s)]
    refine hval_le.trans ?_
    change costFunctional (1 / 4) f 0 (fun s ↦ if s < 1 then e₀ else 0) ≤ 3 / 2
    rw [hpw]; exact hhead
  have hnot_diff : ¬ DifferentiableAt ℝ (valueFun (1 / 4) 10 f) 0 := by
    intro hdiff
    have hcomp : HasFDerivAt (fun z ↦ valueFun (1 / 4) 10 f (-z))
        (-(fderiv ℝ (valueFun (1 / 4) 10 f) 0)) 0 := by
      have hneg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -z)
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) 0 :=
        (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 1))).neg
      have h0 : HasFDerivAt (valueFun (1 / 4) 10 f) (fderiv ℝ (valueFun (1 / 4) 10 f) 0)
          (-(0 : EuclideanSpace ℝ (Fin 1))) := by
        rw [neg_zero]; exact hdiff.hasFDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.comp_neg,
        ContinuousLinearMap.comp_id] using h0.comp (0 : EuclideanSpace ℝ (Fin 1)) hneg
    have hsym : (fun z ↦ valueFun (1 / 4) 10 f (-z)) = valueFun (1 / 4) 10 f :=
      funext hu_even
    rw [hsym] at hcomp
    have hfd_eq : fderiv ℝ (valueFun (1 / 4) 10 f) 0 =
        -(fderiv ℝ (valueFun (1 / 4) 10 f) 0) :=
      hdiff.hasFDerivAt.unique hcomp
    have hfd0 : fderiv ℝ (valueFun (1 / 4) 10 f) 0 = 0 := by
      have h2 : (2 : ℝ) • fderiv ℝ (valueFun (1 / 4) 10 f) 0 = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.2 hfd_eq
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have hgrad0 : gradient (valueFun (1 / 4) 10 f) 0 = 0 := by
      rw [gradient, hfd0, map_zero]
    have hhjb := lam_mul_valueFun_add_half_sq_gradient_eq (by norm_num) hf_nice hM_bound hdiff
    rw [hgrad0, norm_zero] at hhjb
    have hf0 : f 0 = 1 := by simp [f]
    linarith
  have hgrad_zero : gradient (valueFun (1 / 4) 10 f) 0 = 0 := by
    rw [gradient, fderiv_zero_of_not_differentiableAt hnot_diff, map_zero]
  refine ⟨f, hf_nice, hnot_diff, IsAdmissibleCtrl.zero (by norm_num), fun t ↦ ?_, fun hopt ↦ ?_⟩
  · have htr : ctrlTrajectory (0 : EuclideanSpace ℝ (Fin 1)) 0 t = 0 := by
      simp [ctrlTrajectory_apply]
    rw [htr, hgrad_zero, neg_zero]
    rfl
  · have hcost0 : costFunctional (1 / 4) f 0 0 = 4 := by
      have h0 := costFunctional_zero_ctrl (n := 1) (by norm_num : (0 : ℝ) < 1 / 4) f 0
      have hf0 : f 0 = 1 := by simp [f]
      rw [show (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) = 0 from rfl] at h0
      rw [h0, hf0]; norm_num
    linarith [hopt.cost_eq]

end OptimalFeedbackLaw

/-! ### 2. Section 3.1 Lyapunov Stability Proposition (`main.tex:480-509`) -/

section LyapunovStability

/-- Unconditional monotone nonincrease of `shiftedValueFun lam M f` along every optimal trajectory
under `(A1)` alone. -/
theorem shiftedValueFun_antitoneOn_of_isOptimalCtrl {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) :
    AntitoneOn (fun t ↦ shiftedValueFun lam M f (ctrlTrajectory x α t)) (Ici 0) := by
  have hM0 : 0 ≤ M := hopt.admissible.nonneg_bound
  let F := optShiftedExpAux lam M f x α
  have hEq {r : ℝ} (hr : 0 ≤ r) :
      shiftedValueFun lam M f (ctrlTrajectory x α r) = F r :=
    shiftedValueFun_ctrlTrajectory_eq_optShiftedExpAux hlam hf hopt hr
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₁_nn : 0 ≤ t₁ := ht₁
  have ht₂_nn : 0 ≤ t₂ := ht₂
  have hF_ac : AbsolutelyContinuousOnInterval F t₁ t₂ :=
    optShiftedExpAux_absolutelyContinuousOnInterval hlam hf x hopt.admissible ht₁_nn ht₂_nn
  have hF_der : ∀ᵐ s ∂volume.restrict (Ioc t₁ t₂), HasDerivAt F
      (lam * F s - ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s))) s :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ht₁_nn)) le_rfl)
      (optShiftedExpAux_ae_hasDerivAt hlam hf x hopt.admissible)
  have hder_nonpos : ∀ᵐ s ∂volume.restrict (Ioc t₁ t₂), deriv F s ≤ 0 := by
    filter_upwards [hF_der, ae_restrict_mem measurableSet_Ioc] with s hs_d hsIoc
    have hs0 : 0 ≤ s := ht₁_nn.trans hsIoc.1.le
    have hval_le : lam * shiftedValueFun lam M f (ctrlTrajectory x α s) ≤
        shiftedObj f (ctrlTrajectory x α s) := by
      have h1 := mul_le_mul_of_nonneg_left
        (shiftedValueFun_le_div hlam hM0 hf (ctrlTrajectory x α s)) hlam.le
      rw [mul_div_cancel₀ _ hlam.ne', hf.low_eq_globalMinVal] at h1
      simpa [shiftedObj_apply] using h1
    rw [hs_d.deriv, ← hEq hs0]
    linarith [sq_nonneg ‖α s‖]
  have hftc := hF_ac.integral_deriv_eq_sub
  have hint_le : ∫ s in t₁..t₂, deriv F s ≤ 0 := by
    have hm := intervalIntegral.integral_mono_ae_restrict hle hF_ac.intervalIntegrable_deriv
      intervalIntegrable_const
      (by rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact hder_nonpos)
    simpa using hm
  dsimp only
  rw [hEq ht₁_nn, hEq ht₂_nn]
  linarith

/-- Almost-everywhere Lyapunov derivative identity `\eqref{Lyapunov ineq}` along any optimal
trajectory at differentiability points of `shiftedValueFun`. -/
theorem ae_hasDerivAt_shiftedValueFun_of_isOptimalCtrl {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hopt : IsOptimalCtrl lam M f x α) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      DifferentiableAt ℝ (shiftedValueFun lam M f) (ctrlTrajectory x α t) →
        HasDerivAt (fun s ↦ shiftedValueFun lam M f (ctrlTrajectory x α s))
          (-‖gradient (shiftedValueFun lam M f) (ctrlTrajectory x α t)‖ ^ 2) t ∧
          -‖gradient (shiftedValueFun lam M f) (ctrlTrajectory x α t)‖ ^ 2 ≤ 0 := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  have hgrad := ae_eq_neg_gradient_valueFun_of_isOptimalCtrl hlam hf hM hopt
  have hy_der := ctrlTrajectory_ae_hasDerivAt x hopt.admissible
  filter_upwards [hgrad, hy_der] with t hgt hyt hdiff
  have hdiff_u : DifferentiableAt ℝ (valueFun lam M f) (ctrlTrajectory x α t) :=
    (differentiableAt_shiftedValueFun_iff hlam hM0 hf _).1 hdiff
  have hα_eq : α t = -gradient (shiftedValueFun lam M f) (ctrlTrajectory x α t) := by
    rw [gradient_shiftedValueFun_eq hlam hM0 hf]; exact hgt hdiff_u
  have hchain : HasDerivAt (fun s ↦ shiftedValueFun lam M f (ctrlTrajectory x α s))
      ⟪gradient (shiftedValueFun lam M f) (ctrlTrajectory x α t), α t⟫_ℝ t := by
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t hyt
    simpa only [Function.comp_def, inner_gradient_left] using hcomp
  rw [hα_eq, inner_neg_right, real_inner_self_eq_norm_sq] at hchain
  exact ⟨hchain, neg_nonpos.2 (sq_nonneg _)⟩

/-- **Section 3.1 Lyapunov Function Proposition** (`\eqref{Lyapunov ineq}`):
under `(A1)`, `0 < lam`, and `√(2(fHigh - fLow)) ≤ M`, `shiftedValueFun lam M f` is nonnegative
with zero locus `globalMinimizers f`, is nonincreasing along every optimal trajectory, and
satisfies `\frac{d}{dt} \tilde{u}_\lambda(y^*(t)) = -‖\nabla \tilde{u}_\lambda(y^*(t))‖^2 ≤ 0`
almost everywhere at differentiability points. -/
theorem isLyapunovFun_shiftedValueFun {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) :
    (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ shiftedValueFun lam M f x ∧
      (shiftedValueFun lam M f x = 0 ↔ x ∈ globalMinimizers f)) ∧
    ∀ {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)},
      IsOptimalCtrl lam M f x α →
        AntitoneOn (fun t ↦ shiftedValueFun lam M f (ctrlTrajectory x α t)) (Ici 0) ∧
        ∀ᵐ t ∂volume.restrict (Ici 0),
          DifferentiableAt ℝ (shiftedValueFun lam M f) (ctrlTrajectory x α t) →
            HasDerivAt (fun s ↦ shiftedValueFun lam M f (ctrlTrajectory x α s))
              (-‖gradient (shiftedValueFun lam M f) (ctrlTrajectory x α t)‖ ^ 2) t ∧
              -‖gradient (shiftedValueFun lam M f) (ctrlTrajectory x α t)‖ ^ 2 ≤ 0 := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  refine ⟨fun x ↦ ⟨shiftedValueFun_nonneg hlam hM0 hf x, shiftedValueFun_eq_zero_iff hf hlam hM0 x⟩,
    fun {x α} hopt ↦ ⟨shiftedValueFun_antitoneOn_of_isOptimalCtrl hlam hf hopt,
      ae_hasDerivAt_shiftedValueFun_of_isOptimalCtrl hlam hf hM hopt⟩⟩

/-- **Metric Lyapunov stability of `globalMinimizers f`**:
under `(A1)` (`IsNiceObj`), `(A2)` (`HasMinimizer`), `(A3)` (`HasEnergyGap`), `0 < lam`, and
`0 < M`, trajectories of optimal controls starting sufficiently close to `globalMinimizers f`
remain arbitrarily close to `globalMinimizers f` for all `t ≥ 0`. -/
theorem metric_lyapunov_stability_of_hasEnergyGap {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ} (hlam : 0 < lam) (hM : 0 < M)
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      Metric.infDist x (globalMinimizers f) < δ →
      ∀ α : ℝ → EuclideanSpace ℝ (Fin n), IsOptimalCtrl lam M f x α →
      ∀ t ≥ 0, Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) < ε := by
  intro ε hε
  set T : ℝ := (ε / 2) / (M + 1)
  have hT_pos : 0 < T := by positivity
  have hγ_pos : 0 < γ (ε / 3) := ((hasEnergyGap_iff.1 hgap) (ε / 3) (by positivity)).1
  set c_lb : ℝ := γ (ε / 3) * (1 - Real.exp (-lam * T)) / lam
  have hexp_lt : Real.exp (-lam * T) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hc_pos : 0 < c_lb := div_pos (mul_pos hγ_pos (sub_pos.2 hexp_lt)) hlam
  set C_M : ℝ := (1 / 2 : ℝ) * M + (fHigh - fLow) / M
  have hCM_pos : 0 < C_M :=
    add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (sub_nonneg.2 hf.low_le_high) hM.le)
  have hfar_lb : ∀ z : EuclideanSpace ℝ (Fin n),
      ε ≤ Metric.infDist z (globalMinimizers f) → c_lb ≤ shiftedValueFun lam M f z := by
    intro z hz
    rw [shiftedValueFun_def]
    refine le_valueFun_of_forall hM.le fun β hβ ↦ ?_
    have hsp := costFunctional_split hlam hT_pos.le hf.shiftedObj z hβ
    have htail_nn : 0 ≤ Real.exp (-lam * T) *
        costFunctional lam (shiftedObj f) (ctrlTrajectory z β T) (fun s ↦ β (s + T)) :=
      mul_nonneg (Real.exp_pos _).le
        (by simpa [zero_div] using le_costFunctional hlam hf.shiftedObj _ (hβ.shift hT_pos.le))
    have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).2
      ((hβ.costFunctional_integrableOn hlam hf.shiftedObj z).mono_set Ioc_subset_Ioi_self)
    have hc_int : IntervalIntegrable (fun s ↦ γ (ε / 3) * Real.exp (-lam * s)) volume 0 T :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hT_pos.le hc_int hI fun s hs ↦ by
      have hnb := norm_ctrlTrajectory_sub_le z hβ le_rfl hs.1
      rw [ctrlTrajectory_zero, sub_zero, abs_of_nonneg hs.1] at hnb
      have hdist_z : dist z (ctrlTrajectory z β s) < ε / 2 := by
        rw [dist_comm, dist_eq_norm]
        calc ‖ctrlTrajectory z β s - z‖ ≤ M * s := hnb
          _ ≤ M * T := mul_le_mul_of_nonneg_left hs.2 hM.le
          _ < (M + 1) * T := by nlinarith
          _ = ε / 2 := by dsimp only [T]; field_simp
      have htri := Metric.infDist_le_infDist_add_dist (x := z)
        (y := ctrlTrajectory z β s) (s := globalMinimizers f)
      have hgap_s := ((hasEnergyGap_iff.1 hgap) (ε / 3) (by positivity)).2
        (ctrlTrajectory z β s) (by linarith)
      rw [shiftedObj_apply]
      exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖β s‖]) (Real.exp_pos _).le
    rw [intervalIntegral.integral_const_mul, integral_interval_exp_neg_mul hlam] at hmono
    dsimp only [c_lb]
    linarith [show γ (ε / 3) * ((1 - Real.exp (-lam * T)) / lam) =
      γ (ε / 3) * (1 - Real.exp (-lam * T)) / lam by ring]
  refine ⟨c_lb / C_M, div_pos hc_pos hCM_pos, fun x hx α hopt t ht ↦ ?_⟩
  have hanti := shiftedValueFun_antitoneOn_of_isOptimalCtrl hlam hf hopt le_rfl ht ht
  dsimp only at hanti
  rw [ctrlTrajectory_zero] at hanti
  have hub := shiftedValueFun_le_mul_infDist hlam hM hf hmin x
  have hlt_lb : shiftedValueFun lam M f (ctrlTrajectory x α t) < c_lb := by
    calc shiftedValueFun lam M f (ctrlTrajectory x α t)
        ≤ shiftedValueFun lam M f x := hanti
      _ ≤ C_M * Metric.infDist x (globalMinimizers f) := hub
      _ < C_M * (c_lb / C_M) := mul_lt_mul_of_pos_left hx hCM_pos
      _ = c_lb := mul_div_cancel₀ c_lb hCM_pos.ne'
  by_contra hge
  exact hlt_lb.not_ge (hfar_lb _ (not_lt.1 hge))

/-- **Strict Lyapunov decrease and exponential decay under shifted `(B)`**:
under `(A1)`, `HasShiftedValuePL lam M K f`, and `√(2(fHigh - fLow)) ≤ M`,
`-‖gradient (shiftedValueFun lam M f) z‖² < 0` at every differentiability point
`z ∉ globalMinimizers f`, and every optimal trajectory decays strictly exponentially outside
`globalMinimizers f`. -/
theorem shiftedValueFun_strict_lyapunov_of_hasShiftedValuePL {lam M K fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsNiceObj f fLow fHigh)
    (hB : HasShiftedValuePL lam M K f) (hM : √(2 * (fHigh - fLow)) ≤ M) :
    (∀ z : EuclideanSpace ℝ (Fin n), z ∉ globalMinimizers f →
      DifferentiableAt ℝ (shiftedValueFun lam M f) z →
      -‖gradient (shiftedValueFun lam M f) z‖ ^ 2 < 0) ∧
    ∀ {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)},
      IsOptimalCtrl lam M f x α →
        (∀ t ≥ 0, shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
          Real.exp (-(K - lam) * t) * shiftedValueFun lam M f x) ∧
        ∀ t ≥ 0, ctrlTrajectory x α t ∉ globalMinimizers f →
          ∀ s > t, shiftedValueFun lam M f (ctrlTrajectory x α s) ≤
            Real.exp (-(K - lam) * (s - t)) * shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
            shiftedValueFun lam M f (ctrlTrajectory x α s) <
              shiftedValueFun lam M f (ctrlTrajectory x α t) := by
  have hlam : 0 < lam := hB.lam_pos
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  have hK : 0 < K - lam := sub_pos.2 hB.lam_lt_K
  have hdecay : ∀ {z : EuclideanSpace ℝ (Fin n)} {β : ℝ → EuclideanSpace ℝ (Fin n)},
      IsOptimalCtrl lam M f z β → ∀ t ≥ 0,
        shiftedValueFun lam M f (ctrlTrajectory z β t) ≤
          Real.exp (-(K - lam) * t) * shiftedValueFun lam M f z := by
    intro z β hopt t ht
    let F := optShiftedExpAux lam M f z β
    have hEq {r : ℝ} (hr : 0 ≤ r) :
        shiftedValueFun lam M f (ctrlTrajectory z β r) = F r :=
      shiftedValueFun_ctrlTrajectory_eq_optShiftedExpAux hlam hf hopt hr
    have hF_ac : AbsolutelyContinuousOnInterval F 0 t :=
      optShiftedExpAux_absolutelyContinuousOnInterval hlam hf z hopt.admissible le_rfl ht
    let G : ℝ → ℝ := fun r ↦ Real.exp ((K - lam) * r) * F r
    have hG_ac : AbsolutelyContinuousOnInterval G 0 t :=
      (exp_mul_absolutelyContinuousOnInterval (K - lam) 0 t).mul hF_ac
    have hF_der : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), HasDerivAt F
        (lam * F s - ((1 / 2 : ℝ) * ‖β s‖ ^ 2 + shiftedObj f (ctrlTrajectory z β s))) s :=
      ae_mono (Measure.restrict_mono (Ioc_subset_Ioi_self : Ioc 0 t ⊆ Ioi 0) le_rfl)
        (optShiftedExpAux_ae_hasDerivAt hlam hf z hopt.admissible)
    have hder_nonpos : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), deriv G s ≤ 0 := by
      filter_upwards [hF_der, ae_restrict_mem measurableSet_Ioc] with s hs_d hsIoc
      have hs0 : 0 ≤ s := hsIoc.1.le
      have hexpK_d : HasDerivAt (fun r ↦ Real.exp ((K - lam) * r))
          ((K - lam) * Real.exp ((K - lam) * s)) s := by
        convert ((hasDerivAt_id' s).const_mul (K - lam)).exp using 1; ring
      have hG_d : HasDerivAt G
          ((K - lam) * Real.exp ((K - lam) * s) * F s +
            Real.exp ((K - lam) * s) * (lam * F s -
              ((1 / 2 : ℝ) * ‖β s‖ ^ 2 + shiftedObj f (ctrlTrajectory z β s)))) s :=
        hexpK_d.mul hs_d
      rw [hG_d.deriv, ← hEq hs0]
      have hpl := hB.le_shiftedObj (ctrlTrajectory z β s)
      have hineq : (K - lam) * shiftedValueFun lam M f (ctrlTrajectory z β s) +
          (lam * shiftedValueFun lam M f (ctrlTrajectory z β s) -
            ((1 / 2 : ℝ) * ‖β s‖ ^ 2 + shiftedObj f (ctrlTrajectory z β s))) ≤ 0 := by
        linarith [sq_nonneg ‖β s‖]
      have hfact : (K - lam) * Real.exp ((K - lam) * s) *
            shiftedValueFun lam M f (ctrlTrajectory z β s) +
          Real.exp ((K - lam) * s) * (lam * shiftedValueFun lam M f (ctrlTrajectory z β s) -
            ((1 / 2 : ℝ) * ‖β s‖ ^ 2 + shiftedObj f (ctrlTrajectory z β s))) =
          Real.exp ((K - lam) * s) *
            ((K - lam) * shiftedValueFun lam M f (ctrlTrajectory z β s) +
              (lam * shiftedValueFun lam M f (ctrlTrajectory z β s) -
                ((1 / 2 : ℝ) * ‖β s‖ ^ 2 + shiftedObj f (ctrlTrajectory z β s)))) := by ring
      rw [hfact]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hineq
    have hftc := hG_ac.integral_deriv_eq_sub
    have hint_le : ∫ s in (0 : ℝ)..t, deriv G s ≤ 0 := by
      have hm := intervalIntegral.integral_mono_ae_restrict ht hG_ac.intervalIntegrable_deriv
        intervalIntegrable_const
        (by rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact hder_nonpos)
      simpa using hm
    have hGt_le : G t ≤ G 0 := by linarith
    have hG0 : G 0 = shiftedValueFun lam M f z := by
      dsimp only [G, F]
      rw [mul_zero, Real.exp_zero, one_mul, optShiftedExpAux_zero]
    have hGt :
        G t = Real.exp ((K - lam) * t) * shiftedValueFun lam M f (ctrlTrajectory z β t) := by
      dsimp only [G]; rw [← hEq ht]
    rw [hGt, hG0] at hGt_le
    calc shiftedValueFun lam M f (ctrlTrajectory z β t)
        = Real.exp (-(K - lam) * t) *
            (Real.exp ((K - lam) * t) * shiftedValueFun lam M f (ctrlTrajectory z β t)) := by
          rw [← mul_assoc, ← Real.exp_add,
            show -(K - lam) * t + (K - lam) * t = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(K - lam) * t) * shiftedValueFun lam M f z :=
          mul_le_mul_of_nonneg_left hGt_le (Real.exp_pos _).le
  refine ⟨fun z hz hdiff ↦ ?_, fun {x α} hopt ↦ ⟨hdecay hopt, fun t ht hnot s hts ↦ ?_⟩⟩
  · have hdiff_u := (differentiableAt_shiftedValueFun_iff hlam hM0 hf z).1 hdiff
    have hhjb := lam_mul_valueFun_add_half_sq_gradient_eq hlam hf hM hdiff_u
    have hsh_eq : shiftedValueFun lam M f z = valueFun lam M f z - globalMinVal f / lam :=
      shiftedValueFun_eq_valueFun_sub hlam hM0 hf z
    have hsh_hjb : lam * shiftedValueFun lam M f z +
        (1 / 2 : ℝ) * ‖gradient (shiftedValueFun lam M f) z‖ ^ 2 = shiftedObj f z := by
      rw [gradient_shiftedValueFun_eq hlam hM0 hf, hsh_eq, shiftedObj_apply]
      have hm : lam * (globalMinVal f / lam) = globalMinVal f := mul_div_cancel₀ _ hlam.ne'
      linarith
    have hpl_grad : (K - lam) * shiftedValueFun lam M f z ≤
        (1 / 2 : ℝ) * ‖gradient (shiftedValueFun lam M f) z‖ ^ 2 := by
      linarith [hB.le_shiftedObj z]
    have hne : shiftedValueFun lam M f z ≠ 0 :=
      fun heq ↦ hz ((shiftedValueFun_eq_zero_iff hf hlam hM0 z).1 heq)
    have hu_pos : 0 < shiftedValueFun lam M f z :=
      lt_of_le_of_ne (shiftedValueFun_nonneg hlam hM0 hf z) hne.symm
    have hkl : 0 < (K - lam) * shiftedValueFun lam M f z := mul_pos hK hu_pos
    linarith
  · have hst_nn : 0 ≤ s - t := sub_nonneg.2 hts.le
    have hopt_t := isOptimalCtrl_shift hlam hf hopt ht
    have hdec := hdecay hopt_t (s - t) hst_nn
    rw [ctrlTrajectory_shift x hopt.admissible ht hst_nn, sub_add_cancel] at hdec
    have hne : shiftedValueFun lam M f (ctrlTrajectory x α t) ≠ 0 :=
      fun heq ↦ hnot ((shiftedValueFun_eq_zero_iff hf hlam hM0 _).1 heq)
    have hu_pos : 0 < shiftedValueFun lam M f (ctrlTrajectory x α t) :=
      lt_of_le_of_ne (shiftedValueFun_nonneg hlam hM0 hf _) hne.symm
    have hexp_lt : Real.exp (-(K - lam) * (s - t)) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith [sub_pos.2 hts])
    refine ⟨hdec, hdec.trans_lt ?_⟩
    simpa only [one_mul] using mul_lt_mul_of_pos_right hexp_lt hu_pos

/-- Unshifted `HasValuePL` specialization of `shiftedValueFun_strict_lyapunov_of_hasShiftedValuePL`
when `0 ≤ fLow`. -/
theorem shiftedValueFun_strict_lyapunov_of_hasValuePL {lam M K fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsNiceObj f fLow fHigh) (hfLow : 0 ≤ fLow)
    (hPL : HasValuePL lam M K f) (hM : √(2 * (fHigh - fLow)) ≤ M) :
    (∀ z : EuclideanSpace ℝ (Fin n), z ∉ globalMinimizers f →
      DifferentiableAt ℝ (shiftedValueFun lam M f) z →
      -‖gradient (shiftedValueFun lam M f) z‖ ^ 2 < 0) ∧
    ∀ {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)},
      IsOptimalCtrl lam M f x α →
        (∀ t ≥ 0, shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
          Real.exp (-(K - lam) * t) * shiftedValueFun lam M f x) ∧
        ∀ t ≥ 0, ctrlTrajectory x α t ∉ globalMinimizers f →
          ∀ s > t, shiftedValueFun lam M f (ctrlTrajectory x α s) ≤
            Real.exp (-(K - lam) * (s - t)) * shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
            shiftedValueFun lam M f (ctrlTrajectory x α s) <
              shiftedValueFun lam M f (ctrlTrajectory x α t) :=
  shiftedValueFun_strict_lyapunov_of_hasShiftedValuePL hf
    (hPL.to_shifted hf hfLow ((Real.sqrt_nonneg _).trans hM)) hM

/-- **Counterexample to strict Lyapunov decrease and asymptotic stability under `(A1)`--`(A3)`**:
for `f(z) = min (‖z‖²) 1` on `EuclideanSpace ℝ (Fin 1)` (satisfying `(A1)`, `(A2)` with compact
`globalMinimizers f = {0}`, and `(A3)` `HasEnergyGap`) with `lam = 1` and `M = 10 ≥ √2`,
`valueFun 1 10 f` is identically `1` on `ball (4 • e₀) (1/2)`. Hence at `x = 4 • e₀ ∉ {0}`,
`shiftedValueFun 1 10 f` is differentiable with zero gradient, `α = 0` is optimal, and the
constant trajectory `ctrlTrajectory x 0 t = x` remains at constant energy `1` and distance `4`. -/
theorem exists_isNiceObj_not_strict_lyapunov_outside_minimizers :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (γ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      IsNiceObj f 0 1 ∧ HasMinimizer f ∧ IsCompact (globalMinimizers f) ∧ HasEnergyGap f γ ∧
      x ∉ globalMinimizers f ∧
      DifferentiableAt ℝ (shiftedValueFun 1 10 f) x ∧
      gradient (shiftedValueFun 1 10 f) x = 0 ∧
      IsOptimalCtrl 1 10 f x 0 ∧
      ∀ t ≥ 0, shiftedValueFun 1 10 f (ctrlTrajectory x 0 t) = shiftedValueFun 1 10 f x ∧
        Metric.infDist (ctrlTrajectory x 0 t) (globalMinimizers f) = 4 := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ min (‖z‖ ^ 2) 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let x : EuclideanSpace ℝ (Fin 1) := (4 : ℝ) • e₀
  have hx_norm : ‖x‖ = 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  have hf_nice : IsNiceObj f 0 1 := by
    have hb : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z ↦
      ⟨le_min (sq_nonneg _) zero_le_one, min_le_right _ _⟩
    exact isNiceObj_iff.2 ⟨(continuous_norm.pow 2).min continuous_const, hb,
      le_antisymm (le_globalMinVal fun z ↦ (hb z).1)
        (by simpa [f] using globalMinVal_le ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ (hb z).1⟩ 0)⟩
  have hmin_eq : globalMinimizers f = {0} := by
    ext z; rw [mem_globalMinimizers_iff, ← hf_nice.low_eq_globalMinVal, mem_singleton_iff]
    exact ⟨fun hz ↦ by
      by_contra hne
      have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
      linarith [lt_min hpos one_pos],
      by rintro rfl; simp [f]⟩
  have hmin : HasMinimizer f := hasMinimizer_iff.2 (hmin_eq ▸ singleton_nonempty 0)
  have hcomp : IsCompact (globalMinimizers f) := hmin_eq ▸ isCompact_singleton
  have hgap : HasEnergyGap f (fun δ ↦ min (δ ^ 2) 1) := hasEnergyGap_iff.2 fun δ hδ ↦
    ⟨lt_min (sq_pos_of_pos hδ) one_pos, fun z hz ↦ by
      rw [hmin_eq, Metric.infDist_singleton, dist_zero_right] at hz
      rw [← hf_nice.low_eq_globalMinVal, sub_zero]
      exact min_le_min_right 1 (sq_le_sq' (by linarith) hz.le)⟩
  have hval_const : ∀ z ∈ Metric.ball x (1 / 2 : ℝ), valueFun 1 10 f z = 1 := by
    intro z hz
    have hz_gt3 : 3 < ‖z‖ := by
      rw [mem_ball, dist_eq_norm] at hz
      have htri := norm_sub_norm_le x z
      rw [norm_sub_rev x z] at htri
      linarith
    have hfz : f z = 1 := by
      dsimp only [f]; exact min_eq_right (by nlinarith)
    refine le_antisymm ?_ (le_valueFun_of_forall (by norm_num) fun α hα ↦ ?_)
    · simpa [hfz] using valueFun_le_div (lam := 1) (M := 10) one_pos (by norm_num) hf_nice z
    · let y := ctrlTrajectory z α
      by_cases hall : ∀ s ≥ 0, 1 ≤ ‖y s‖
      · rw [costFunctional_apply]
        have hI : IntegrableOn (fun s : ℝ ↦ (1 : ℝ) * Real.exp (-1 * s)) (Ioi 0) :=
          (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 1
        have hmono := setIntegral_mono_on hI
          (hα.costFunctional_integrableOn one_pos hf_nice z) measurableSet_Ioi fun s hs ↦ by
          have hf_s : f (y s) = 1 := min_eq_right (by nlinarith [hall s hs.out.le])
          rw [hf_s]
          exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖α s‖]) (Real.exp_pos _).le
        rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num) 0] at hmono
        simpa using hmono
      · push Not at hall
        obtain ⟨T_hit, hT_hit_nn, hT_hit_lt⟩ := hall
        let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ‖y t‖ ≤ 1}
        have hS_ne : S.Nonempty := ⟨T_hit, hT_hit_nn, hT_hit_lt.le⟩
        have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
        have hy_cont : ContinuousOn (fun t ↦ ‖y t‖) (Ici 0) :=
          (ctrlTrajectory_continuousOn z hα).norm
        have hS_closed : IsClosed S := isSeqClosed_iff_isClosed.1 fun seq t₀ hseq hlim ↦ by
          have ht₀ : 0 ≤ t₀ := isClosed_Ici.mem_of_tendsto hlim (.of_forall fun k ↦ (hseq k).1)
          have hw := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
            (.of_forall fun k ↦ mem_Ici.2 (hseq k).1)
          exact ⟨ht₀, le_of_tendsto ((hy_cont t₀ ht₀).tendsto.comp hw)
            (.of_forall fun k ↦ (hseq k).2)⟩
        set T₁ : ℝ := sInf S
        have hT₁_mem : T₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
        have hT₁_nn : 0 ≤ T₁ := hT₁_mem.1
        have hT₁_norm : ‖y T₁‖ ≤ 1 := hT₁_mem.2
        have hT₁_pos : 0 < T₁ := lt_of_le_of_ne hT₁_nn fun h0 ↦ by
          have hy0 : y 0 = z := ctrlTrajectory_zero z α
          rw [← h0, hy0] at hT₁_norm
          linarith
        have hf_on : ∀ s ∈ Ico 0 T₁, f (y s) = 1 := fun s hs ↦ by
          have hs_not : s ∉ S := fun hsS ↦ (not_le.2 hs.2) (csInf_le hS_bdd hsS)
          have hgt1 : 1 < ‖y s‖ := not_le.1 fun hle ↦ hs_not ⟨hs.1, hle⟩
          exact min_eq_right (by nlinarith)
        have hsp := costFunctional_split one_pos hT₁_nn hf_nice z hα
        have htail_nn : 0 ≤ Real.exp (-1 * T₁) *
            costFunctional 1 f (y T₁) (fun s ↦ α (s + T₁)) :=
          mul_nonneg (Real.exp_pos _).le
            (by simpa [zero_div] using le_costFunctional one_pos hf_nice _ (hα.shift hT₁_nn))
        have hdisp : 2 < ∫ s in (0 : ℝ)..T₁, ‖α s‖ := by
          have hsub : y T₁ - z = ∫ s in (0 : ℝ)..T₁, α s := by
            simp [y, ctrlTrajectory_apply]
          have htri : 2 < ‖y T₁ - z‖ := by
            have h1 := norm_sub_norm_le z (y T₁)
            rw [norm_sub_rev] at h1
            linarith
          have hni : ‖∫ s in (0 : ℝ)..T₁, α s‖ ≤ ∫ s in (0 : ℝ)..T₁, ‖α s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hT₁_nn
          linarith [hsub ▸ htri]
        have hcs := (hα.isUnboundedCtrl one_pos).integral_norm_le_sqrt_mul hT₁_nn
        have hexp_pos_int : ∫ s in (0 : ℝ)..T₁, Real.exp ((1 : ℝ) * s) = Real.exp T₁ - 1 := by
          have h0 := integral_interval_exp_pos_mul (T := T₁) one_pos
          rwa [div_one, one_mul] at h0
        rw [hexp_pos_int] at hcs
        have hsq_lt : 4 < (∫ s in (0 : ℝ)..T₁, ‖α s‖ ^ 2 * Real.exp (-1 * s)) *
            (Real.exp T₁ - 1) := by
          have hI1_nn : 0 ≤ ∫ s in (0 : ℝ)..T₁, ‖α s‖ ^ 2 * Real.exp (-1 * s) :=
            intervalIntegral.integral_nonneg hT₁_nn fun s _ ↦
              mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
          have hI2_pos : 0 < Real.exp T₁ - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hT₁_pos)
          have h4_lt : 4 < (∫ s in (0 : ℝ)..T₁, ‖α s‖) ^ 2 := by nlinarith
          have hcs_sq := pow_le_pow_left₀ (by linarith) hcs 2
          rw [mul_pow, Real.sq_sqrt hI1_nn, Real.sq_sqrt hI2_pos.le] at hcs_sq
          exact h4_lt.trans_le hcs_sq
        have hI1_gt : 2 / (Real.exp T₁ - 1) <
            (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..T₁, ‖α s‖ ^ 2 * Real.exp (-1 * s) := by
          have hI2_pos : 0 < Real.exp T₁ - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hT₁_pos)
          rw [div_lt_iff₀ hI2_pos]
          linarith
        have hexp_neg_int : ∫ s in (0 : ℝ)..T₁, (1 : ℝ) * Real.exp (-1 * s) =
            1 - Real.exp (-T₁) := by
          rw [intervalIntegral.integral_const_mul, integral_interval_exp_neg_mul one_pos]
          simp
        have hhead_ge : (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..T₁, ‖α s‖ ^ 2 * Real.exp (-1 * s)) +
            (1 - Real.exp (-T₁)) ≤
            ∫ s in (0 : ℝ)..T₁, ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (y s)) * Real.exp (-1 * s) := by
          have hI_sq : IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) * (‖α s‖ ^ 2 * Real.exp (-1 * s)))
              volume 0 T₁ :=
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₁_nn).2
              ((hα.isUnboundedCtrl one_pos).integrableOn_sq_mul_exp.mono_set
                Ioc_subset_Ioi_self)).const_mul _
          have hI_1 : IntervalIntegrable (fun s ↦ (1 : ℝ) * Real.exp (-1 * s)) volume 0 T₁ :=
            Continuous.intervalIntegrable (by fun_prop) 0 T₁
          have hI_run : IntervalIntegrable (fun s ↦
              ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (y s)) * Real.exp (-1 * s)) volume 0 T₁ :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hT₁_nn).2
              ((hα.costFunctional_integrableOn one_pos hf_nice z).mono_set Ioc_subset_Ioi_self)
          rw [← intervalIntegral.integral_const_mul, ← hexp_neg_int,
            ← intervalIntegral.integral_add hI_sq hI_1]
          refine intervalIntegral.integral_mono_ae_restrict hT₁_nn (hI_sq.add hI_1) hI_run ?_
          rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
          have hne : ∀ᵐ s ∂volume.restrict (Ioc 0 T₁), s ≠ T₁ :=
            ae_restrict_of_ae (volume.ae_ne T₁)
          filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with s hsne hsIoc
          have hs_mem : s ∈ Ico 0 T₁ := ⟨hsIoc.1.le, lt_of_le_of_ne hsIoc.2 hsne⟩
          rw [hf_on s hs_mem]
          exact le_of_eq (by ring)
        have hpos_excess : 1 < 2 / (Real.exp T₁ - 1) + (1 - Real.exp (-T₁)) := by
          have he_gt1 : 1 < Real.exp T₁ := Real.one_lt_exp_iff.2 hT₁_pos
          have he_pos : 0 < Real.exp T₁ := Real.exp_pos T₁
          have he_sub : 0 < Real.exp T₁ - 1 := sub_pos.2 he_gt1
          rw [Real.exp_neg, ← one_div]
          have halg : 2 / (Real.exp T₁ - 1) + (1 - 1 / Real.exp T₁) - 1 =
              (Real.exp T₁ + 1) / (Real.exp T₁ * (Real.exp T₁ - 1)) := by
            field_simp [he_pos.ne', he_sub.ne']; ring
          have hfrac : 0 < (Real.exp T₁ + 1) / (Real.exp T₁ * (Real.exp T₁ - 1)) := by positivity
          linarith
        linarith
  have hsh_const : ∀ z ∈ Metric.ball x (1 / 2 : ℝ), shiftedValueFun 1 10 f z = 1 := fun z hz ↦ by
    rw [shiftedValueFun_eq_valueFun_sub one_pos (by norm_num) hf_nice z, hval_const z hz,
      ← hf_nice.low_eq_globalMinVal]
    norm_num
  have hsh_ev : shiftedValueFun 1 10 f =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)) hsh_const
  have hfd : HasFDerivAt (shiftedValueFun 1 10 f) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq hsh_ev
  have hx_not : x ∉ globalMinimizers f := fun hx_mem ↦ by
    rw [hmin_eq, mem_singleton_iff] at hx_mem
    have h4 : (4 : ℝ) = 0 := by rw [← hx_norm, hx_mem, norm_zero]
    norm_num at h4
  have hopt0 : IsOptimalCtrl 1 10 f x 0 := by
    rw [isOptimalCtrl_iff]
    refine ⟨IsAdmissibleCtrl.zero (by norm_num), ?_⟩
    have hfx : f x = 1 := by dsimp only [f]; rw [hx_norm]; norm_num
    have hcost : costFunctional 1 f x 0 = 1 := by
      have h0 := costFunctional_zero_ctrl (n := 1) one_pos f x
      rw [show (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) = 0 from rfl] at h0
      rw [h0, hfx, div_one]
    rw [hcost, hval_const x (Metric.mem_ball_self (by norm_num))]
  refine ⟨f, fun δ ↦ min (δ ^ 2) 1, x, hf_nice, hmin, hcomp, hgap, hx_not, hfd.differentiableAt,
    by simp [gradient, hfd.fderiv], hopt0, fun t _ ↦ ?_⟩
  have htr : ctrlTrajectory x (0 : ℝ → EuclideanSpace ℝ (Fin 1)) t = x := by
    simp [ctrlTrajectory_apply]
  rw [htr, hmin_eq, Metric.infDist_singleton, dist_zero_right, hx_norm]
  exact ⟨rfl, rfl⟩

end LyapunovStability
end Papers.arxiv_2511_11122
end
