module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.PiecewiseSpaces

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Order.Interval.Finite
import Papers.arxiv_2503_07134.LinearHalfLineODE

/-!
# Retarded Optimal Control Problems, Time-Shift Identities, and Backward Adjoints

This module provides the core problem setup, time-shift integral identities (`Zeitshift`),
almost-piecewise-continuous helper API, backward existence and uniqueness of the retarded adjoint
trajectory (`SatzRetPMP1`–`SatzRetPMP2`), and tube/variational helper lemmas for Sections 4.0, 4.2,
and 4.3 (`4-0-RetardierteSysteme.tex`, `4-2-PMP.tex`, and `4-3-Beweis.tex`) of Nico Tauchnitz's
monograph *Optimal control problems with free right end point* (`arXiv:2503.07134v1`) under
standard Lean axioms. The proof of Pontryagin's Maximum Principle
(`retarded_pontryagin_maximum_principle`) lives in `Papers/arxiv-2503.07134/RetardedSystems.lean`.

## Main declarations

* `intervalIntegral_indicator_shift_eq`, `intervalIntegral_indicator_shift_mul`,
  `intervalIntegral_indicator_shift_inner`: indicator time-shift integral identities (`Zeitshift`).
* `RetardedControlProblem`, `RetardedControlProblem.delayedState`,
  `RetardedControlProblem.delayedControl`, `RetardedControlProblem.objective`,
  `RetardedControlProblem.IsAdmissible`, `RetardedControlProblem.IsStrongLocalMin`,
  `RetardedControlProblem.IsLipRegularWith`, `RetardedControlProblem.IsLipRegular`: canonical
  problem structure, pre-initial extensions, admissibility, optimality, and tube regularity.
* `RetardedControlProblem.retardedPontryagin`, `RetardedControlProblem.retardedAdjointRHS`,
  `RetardedControlProblem.IsRetardedPMPMaximum`,
  `RetardedControlProblem.IsRetardedPMPMaximum.sSup_eq`,
  `RetardedControlProblem.hasGradientAt_retardedPontryagin_x`,
  `RetardedControlProblem.hasGradientAt_retardedPontryagin_y`.
* `IsAlmostPiecewiseContinuousOn` and its composition, integrability, and linear ODE helpers.
* `intervalIntegral_deriv_eq_sub_pc1`, `intervalIntegral_inner_deriv_eq_sub_pc1`,
  `RetardedControlProblem.IsAdmissible.integral_eq`, `existsUnique_retarded_adjoint`.
* `exists_bound_and_equicont_on_tube`, `norm_sub_le_of_mem_segment`,
  `norm_image_sub_le_of_segment`, `norm_sub_fderiv_le_of_segment`, `tendsto_needle_avg_nhdsGT`,
  `exists_slab_retarded_step`, `IsPiecewiseContinuousOn.continuousAt_compl`.

## Source correspondence

* `4-0-RetardierteSysteme.tex` & `4-2-PMP.tex` (`Ret1`–`Ret3`, lines 1–51):
  `RetardedControlProblem`, `delayedState`, `delayedControl`, `objective`, `IsAdmissible`,
  `IsStrongLocalMin`, `IsLipRegularWith`, `IsLipRegular`, `retardedPontryagin`.
* `4-3-Beweis.tex` (`Zeitshift`, lines 5–7): `intervalIntegral_indicator_shift_eq`,
  `intervalIntegral_indicator_shift_mul`, `intervalIntegral_indicator_shift_inner`.
* `4-2-PMP.tex` (`SatzRetPMP1`–`SatzRetPMP2`, lines 24, 59–68, 91–93) & `4-3-Beweis.tex`
  (lines 8–10): `existsUnique_retarded_adjoint`.

## Formalization notes

None in Sections 4.0–4.3.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Indicator Time-Shift Integral Identities -/

section TimeShift

private lemma intervalIntegral_indicator_Icc_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v)
    (hsub : Icc u v ⊆ Icc a b) (h : ℝ → F) :
    ∫ t in a..b, (Icc u v).indicator h t = ∫ t in u..v, h t := by
  have hau : a ≤ u := (hsub (left_mem_Icc.mpr huv)).1
  have hvb : v ≤ b := (hsub (right_mem_Icc.mpr huv)).2
  have hae : (Icc u v).indicator h =ᵐ[volume] (Ioc u v).indicator h := by
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ u by simp [ae_iff, measure_singleton]] with t htu
    by_cases hmem : t ∈ Icc u v
    · simp [hmem, show t ∈ Ioc u v from ⟨hmem.1.lt_of_ne' htu, hmem.2⟩]
    · simp [hmem, show t ∉ Ioc u v from fun h' ↦ hmem (Ioc_subset_Icc_self h')]
  rw [intervalIntegral.integral_congr_ae (hae.mono fun _ ht _ ↦ ht),
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le huv,
    MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc hau hvb)]

/-- **Indicator time-shift identity**: for `a ≤ b` and `c, d, Δ : ℝ` with
`Icc (c + Δ) d ⊆ Icc a b` and `Icc c (d - Δ) ⊆ Icc a b`, shifting the integration variable by `Δ`
identifies the Bochner interval integrals of `(Icc (c + Δ) d).indicator h` and
`(Icc c (d - Δ)).indicator (fun s ↦ h (s + Δ))`. -/
theorem intervalIntegral_indicator_shift_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b c d Δ : ℝ} (hab : a ≤ b)
    (hsub₁ : Icc (c + Δ) d ⊆ Icc a b) (hsub₂ : Icc c (d - Δ) ⊆ Icc a b) (h : ℝ → F) :
    ∫ t in a..b, (Icc (c + Δ) d).indicator h t =
      ∫ t in a..b, (Icc c (d - Δ)).indicator (fun s ↦ h (s + Δ)) t := by
  rcases le_or_gt (c + Δ) d with hle | hgt
  · rw [intervalIntegral_indicator_Icc_eq hab hle hsub₁ h,
      intervalIntegral_indicator_Icc_eq hab (by linarith) hsub₂ (fun s ↦ h (s + Δ)),
      intervalIntegral.integral_comp_add_right]
    simp [sub_add_cancel]
  · simp [Icc_eq_empty_of_lt hgt, Icc_eq_empty_of_lt (by linarith : d - Δ < c)]

/-- Scalar product form of the indicator time-shift integral identity. -/
theorem intervalIntegral_indicator_shift_mul {a b c d Δ : ℝ} (hab : a ≤ b)
    (hsub₁ : Icc (c + Δ) d ⊆ Icc a b) (hsub₂ : Icc c (d - Δ) ⊆ Icc a b) (f g : ℝ → ℝ) :
    ∫ t in a..b, (Icc (c + Δ) d).indicator (fun s ↦ f s * g (s - Δ)) t =
      ∫ t in a..b, (Icc c (d - Δ)).indicator (fun s ↦ f (s + Δ) * g s) t := by
  simpa [add_sub_cancel_right] using
    intervalIntegral_indicator_shift_eq hab hsub₁ hsub₂ (fun s ↦ f s * g (s - Δ))

/-- Real inner-product form of the indicator time-shift integral identity. -/
theorem intervalIntegral_indicator_shift_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b c d Δ : ℝ} (hab : a ≤ b)
    (hsub₁ : Icc (c + Δ) d ⊆ Icc a b) (hsub₂ : Icc c (d - Δ) ⊆ Icc a b) (f g : ℝ → E) :
    ∫ t in a..b, (Icc (c + Δ) d).indicator (fun s ↦ ⟪f s, g (s - Δ)⟫) t =
      ∫ t in a..b, (Icc c (d - Δ)).indicator (fun s ↦ ⟪f (s + Δ), g s⟫) t := by
  simpa [add_sub_cancel_right] using
    intervalIntegral_indicator_shift_eq hab hsub₁ hsub₂ (fun s ↦ ⟪f s, g (s - Δ)⟫)

end TimeShift

/-! ### Retarded Control Problem and Core Predicates -/

section ProblemSetup

/-- Data of a finite-horizon optimal control problem with constant delay `Δ` in both state and
control, state space `E`, and control space `X`. -/
structure RetardedControlProblem (E X : Type*) where
  /-- Initial time `t₀`. -/
  t₀ : ℝ
  /-- Terminal time `t₁`. -/
  t₁ : ℝ
  /-- Time delay `Δ`. -/
  Δ : ℝ
  /-- Pre-initial and initial state `x₀` on `[t₀ - Δ, t₀]`. -/
  x₀ : E
  /-- Pre-initial control `u₀` on `[t₀ - Δ, t₀)`. -/
  u₀ : X
  /-- Admissible control constraint set `U ⊆ X`. -/
  U : Set X
  /-- Running cost integrand `f(t, x, y, u, v)`. -/
  f : ℝ → E → E → X → X → ℝ
  /-- Delayed state dynamics right-hand side `φ(t, x, y, u, v)`. -/
  φ : ℝ → E → E → X → X → E
  /-- Terminal salvage / cost functional `S(x(t₁))`. -/
  S : E → ℝ

namespace RetardedControlProblem

section BasicAPI

variable {E X : Type*} (P : RetardedControlProblem E X)

/-- Canonical pre-initial extension of a state trajectory `x` (`P.x₀` on `(-∞, P.t₀]`). -/
noncomputable def delayedState (x : ℝ → E) (s : ℝ) : E := if s ≤ P.t₀ then P.x₀ else x s

lemma delayedState_def (x : ℝ → E) :
    P.delayedState x = fun s ↦ if s ≤ P.t₀ then P.x₀ else x s := by rfl

@[simp, grind =]
lemma delayedState_apply (x : ℝ → E) (s : ℝ) :
    P.delayedState x s = if s ≤ P.t₀ then P.x₀ else x s := by rfl

/-- Evaluation of `delayedState` on the pre-initial region `s ≤ P.t₀`. -/
lemma delayedState_of_le {x : ℝ → E} {s : ℝ} (hs : s ≤ P.t₀) : P.delayedState x s = P.x₀ := by
  rw [delayedState_apply, ite_eq_left hs]

/-- Evaluation of `delayedState` for `P.t₀ < s`. -/
lemma delayedState_of_gt {x : ℝ → E} {s : ℝ} (hs : P.t₀ < s) : P.delayedState x s = x s := by
  rw [delayedState_apply, ite_eq_right hs.not_ge]

/-- Whenever `x P.t₀ = P.x₀`, `P.delayedState x s = x s` for every `s ≥ P.t₀`. -/
lemma delayedState_eq_of_ge {x : ℝ → E} (hx₀ : x P.t₀ = P.x₀) {s : ℝ} (hs : P.t₀ ≤ s) :
    P.delayedState x s = x s := by
  rcases hs.eq_or_lt with rfl | hlt; · simp [hx₀]
  exact P.delayedState_of_gt hlt

/-- Canonical pre-initial extension of a control trajectory `u` (`P.u₀` on `(-∞, P.t₀)`). -/
noncomputable def delayedControl (u : ℝ → X) (s : ℝ) : X := if s < P.t₀ then P.u₀ else u s

lemma delayedControl_def (u : ℝ → X) :
    P.delayedControl u = fun s ↦ if s < P.t₀ then P.u₀ else u s := by rfl

@[simp, grind =]
lemma delayedControl_apply (u : ℝ → X) (s : ℝ) :
    P.delayedControl u s = if s < P.t₀ then P.u₀ else u s := by rfl

/-- Evaluation of `delayedControl` on the pre-initial region `s < P.t₀`. -/
lemma delayedControl_of_lt {u : ℝ → X} {s : ℝ} (hs : s < P.t₀) : P.delayedControl u s = P.u₀ := by
  rw [delayedControl_apply, ite_eq_left hs]

/-- Evaluation of `delayedControl` for `P.t₀ ≤ s`. -/
lemma delayedControl_of_ge {u : ℝ → X} {s : ℝ} (hs : P.t₀ ≤ s) : P.delayedControl u s = u s := by
  rw [delayedControl_apply, ite_eq_right hs.not_gt]

/-- Delayed control values remain in `P.U` for `t ∈ [P.t₀, P.t₁]` when `0 ≤ P.Δ`. -/
lemma delayedControl_mem_U {u : ℝ → X} (hu : MapsTo u (Icc P.t₀ P.t₁) P.U) (hu₀ : P.u₀ ∈ P.U)
    (hΔ : 0 ≤ P.Δ) {t : ℝ} (ht : t ∈ Icc P.t₀ P.t₁) :
    P.delayedControl u (t - P.Δ) ∈ P.U := by
  by_cases hlt : t - P.Δ < P.t₀
  · rw [P.delayedControl_of_lt hlt]; exact hu₀
  · rw [P.delayedControl_of_ge (not_lt.mp hlt)]; exact hu ⟨not_lt.mp hlt, by linarith [ht.2]⟩

/-- Objective functional `J(x, u) = ∫ t in t₀..t₁, f(t, x(t), x(t - Δ), u(t), u(t - Δ)) dt +
S(x(t₁))`. -/
noncomputable def objective (x : ℝ → E) (u : ℝ → X) : ℝ :=
  (∫ t in P.t₀..P.t₁,
    P.f t (x t) (P.delayedState x (t - P.Δ)) (u t) (P.delayedControl u (t - P.Δ))) + P.S (x P.t₁)

lemma objective_def (x : ℝ → E) (u : ℝ → X) :
    P.objective x u = (∫ t in P.t₀..P.t₁,
      P.f t (x t) (P.delayedState x (t - P.Δ)) (u t) (P.delayedControl u (t - P.Δ))) +
      P.S (x P.t₁) := by rfl

@[simp, grind =]
lemma objective_apply (x : ℝ → E) (u : ℝ → X) :
    P.objective x u = (∫ t in P.t₀..P.t₁,
      P.f t (x t) (P.delayedState x (t - P.Δ)) (u t) (P.delayedControl u (t - P.Δ))) +
      P.S (x P.t₁) := by rfl

end BasicAPI

section TubeGeometry

variable {E X : Type*} [SeminormedAddCommGroup E] (P : RetardedControlProblem E X)

/-- Product open state ball `U_γ(t) = B(x(t), γ) × B(delayedState P x (t - Δ), γ)`. -/
noncomputable def delayedBallProd (x : ℝ → E) (γ t : ℝ) : Set (E × E) :=
  Metric.ball (x t) γ ×ˢ Metric.ball (P.delayedState x (t - P.Δ)) γ

lemma delayedBallProd_def (x : ℝ → E) (γ t : ℝ) :
    P.delayedBallProd x γ t =
      Metric.ball (x t) γ ×ˢ Metric.ball (P.delayedState x (t - P.Δ)) γ := by rfl

@[simp, grind =]
lemma mem_delayedBallProd_iff {x : ℝ → E} {γ t : ℝ} {xy : E × E} :
    xy ∈ P.delayedBallProd x γ t ↔
      ‖xy.1 - x t‖ < γ ∧ ‖xy.2 - P.delayedState x (t - P.Δ)‖ < γ := by
  simp [delayedBallProd, Metric.mem_ball, dist_eq_norm]

/-- Open neighborhood tube in `ℝ × E × E × X × X` of radius `γ` around `(x(t), x(t - Δ))` over
`t ∈ [t₀, t₁]`. -/
noncomputable def lipTube (x : ℝ → E) (γ : ℝ) : Set (ℝ × E × E × X × X) :=
  {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x q.1‖ < γ ∧ ‖q.2.2.1 - P.delayedState x (q.1 - P.Δ)‖ < γ}

lemma lipTube_def (x : ℝ → E) (γ : ℝ) :
    P.lipTube x γ = {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x q.1‖ < γ ∧
      ‖q.2.2.1 - P.delayedState x (q.1 - P.Δ)‖ < γ} := by rfl

@[simp, grind =]
lemma mem_lipTube_iff {x : ℝ → E} {γ : ℝ} {q : ℝ × E × E × X × X} :
    q ∈ P.lipTube x γ ↔ q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x q.1‖ < γ ∧
      ‖q.2.2.1 - P.delayedState x (q.1 - P.Δ)‖ < γ := by rfl

end TubeGeometry

section AdmissibilityAndRegularity

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  (P : RetardedControlProblem E X)

omit [NormedSpace ℝ E] [TopologicalSpace X] in
/-- Pre-initial extension `P.delayedState x` is continuous on `(-∞, b]` whenever `x` is continuous
on `[P.t₀, b]` with `x P.t₀ = P.x₀`. -/
theorem continuousOn_delayedState_Iic {x : ℝ → E} {b : ℝ}
    (hx : ContinuousOn x (Icc P.t₀ b)) (hx₀ : x P.t₀ = P.x₀) :
    ContinuousOn (P.delayedState x) (Iic b) := fun s hs ↦ by
  rcases lt_or_ge s P.t₀ with hlt | hge
  · exact continuousWithinAt_const.congr_of_eventuallyEq
      (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with r hr
          exact P.delayedState_of_le hr.le) (P.delayedState_of_le hlt.le)
  · rcases hge.eq_or_lt with heq | hgt
    · rw [← heq] at hs ⊢
      have hunion : Iic b = Iic P.t₀ ∪ Icc P.t₀ b := by
        ext r; simp only [mem_Iic, mem_union, mem_Icc]
        exact ⟨fun hr ↦ (le_total r P.t₀).imp id fun hsr ↦ ⟨hsr, hr⟩,
          fun hr ↦ hr.elim (fun hrs ↦ hrs.trans hs) And.right⟩
      rw [ContinuousWithinAt, hunion, nhdsWithin_union, tendsto_sup]
      exact ⟨continuousWithinAt_const.congr (fun r hr ↦ P.delayedState_of_le hr)
          (P.delayedState_of_le le_rfl),
        (hx P.t₀ ⟨le_rfl, hs⟩).congr (fun r hr ↦ P.delayedState_eq_of_ge hx₀ hr.1)
          (P.delayedState_eq_of_ge hx₀ le_rfl)⟩
    · refine ((hx s ⟨hgt.le, hs⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
        (P.delayedState_of_gt hgt)
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with r h₁ h₂
        exact ⟨h₁.le, h₂⟩
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with r hr
        exact P.delayedState_of_gt hr

omit [NormedSpace ℝ E] [TopologicalSpace X] in
/-- Whenever `x` is continuous on `[t₀, t₁]` with `x t₀ = x₀` and `0 ≤ Δ`, the delayed state
trajectory `t ↦ delayedState P x (t - Δ)` is continuous on `[t₀, t₁]`. -/
theorem continuousOn_delayedState_sub {x : ℝ → E} (hx : ContinuousOn x (Icc P.t₀ P.t₁))
    (hx₀ : x P.t₀ = P.x₀) (hΔ : 0 ≤ P.Δ) :
    ContinuousOn (fun t ↦ P.delayedState x (t - P.Δ)) (Icc P.t₀ P.t₁) :=
  (P.continuousOn_delayedState_Iic hx hx₀).comp (continuous_id.sub continuous_const).continuousOn
    fun _ ht ↦ mem_Iic.mpr (by linarith [ht.2])

/-- A control process `(x, u)` is **admissible** if `x ∈ PC₁([t₀, t₁], E)`, `u ∈ PC([t₀, t₁], X)`
takes values in `U` with `u₀ ∈ U`, `x(t₀) = x₀`, and `x` satisfies the delayed state differential
equation outside finitely many points in `(t₀, t₁)`. -/
def IsAdmissible (x : ℝ → E) (u : ℝ → X) : Prop :=
  TauCeti.IsPiecewiseC1On x P.t₀ P.t₁ ∧ IsPiecewiseContinuousOn u P.t₀ P.t₁ ∧
  MapsTo u (Icc P.t₀ P.t₁) P.U ∧ P.u₀ ∈ P.U ∧ x P.t₀ = P.x₀ ∧
  ∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo P.t₀ P.t₁ ∧ ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
    HasDerivAt x (P.φ t (x t) (P.delayedState x (t - P.Δ)) (u t) (P.delayedControl u (t - P.Δ))) t

@[simp, grind =]
lemma isAdmissible_iff (x : ℝ → E) (u : ℝ → X) :
    P.IsAdmissible x u ↔
      TauCeti.IsPiecewiseC1On x P.t₀ P.t₁ ∧ IsPiecewiseContinuousOn u P.t₀ P.t₁ ∧
      MapsTo u (Icc P.t₀ P.t₁) P.U ∧ P.u₀ ∈ P.U ∧ x P.t₀ = P.x₀ ∧
      ∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo P.t₀ P.t₁ ∧ ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
        HasDerivAt x
          (P.φ t (x t) (P.delayedState x (t - P.Δ)) (u t) (P.delayedControl u (t - P.Δ))) t := by
  rfl

/-- An admissible process `(xStar, uStar)` is a **strong local minimum** if there exists `ε > 0`
such that `J(xStar, uStar) ≤ J(x, u)` for every admissible `(x, u)` with
`‖x t - xStar t‖ < ε` for all `t ∈ [t₀, t₁]`. -/
def IsStrongLocalMin (xStar : ℝ → E) (uStar : ℝ → X) : Prop :=
  P.IsAdmissible xStar uStar ∧ ∃ ε > 0, ∀ x : ℝ → E, ∀ u : ℝ → X, P.IsAdmissible x u →
    (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - xStar t‖ < ε) → P.objective xStar uStar ≤ P.objective x u

@[simp, grind =]
lemma isStrongLocalMin_iff (xStar : ℝ → E) (uStar : ℝ → X) :
    P.IsStrongLocalMin xStar uStar ↔
      P.IsAdmissible xStar uStar ∧ ∃ ε > 0, ∀ x : ℝ → E, ∀ u : ℝ → X, P.IsAdmissible x u →
        (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - xStar t‖ < ε) → P.objective xStar uStar ≤ P.objective x u := by
  rfl

/-- Tube regularity of `P` with radius `γ > 0` around a state trajectory `x` (`𝒜^Z_Lip` with
explicit radius `γ`). -/
def IsLipRegularWith (x : ℝ → E) (γ : ℝ) : Prop :=
  0 < γ ∧
  ContinuousOn (fun q : ℝ × E × E × X × X ↦ P.f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    (P.lipTube x γ) ∧
  ContinuousOn (fun q : ℝ × E × E × X × X ↦ P.φ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    (P.lipTube x γ) ∧
  (∀ t ∈ Icc P.t₀ P.t₁, ∀ x' y' : E,
    ‖x' - x t‖ < γ → ‖y' - P.delayedState x (t - P.Δ)‖ < γ → ∀ u' v' : X,
      DifferentiableAt ℝ (fun z ↦ P.f t z y' u' v') x' ∧
      DifferentiableAt ℝ (fun z ↦ P.f t x' z u' v') y' ∧
      DifferentiableAt ℝ (fun z ↦ P.φ t z y' u' v') x' ∧
      DifferentiableAt ℝ (fun z ↦ P.φ t x' z u' v') y') ∧
  ContinuousOn (fun q : ℝ × E × E × X × X ↦
    fderiv ℝ (fun z ↦ P.f q.1 z q.2.2.1 q.2.2.2.1 q.2.2.2.2) q.2.1) (P.lipTube x γ) ∧
  ContinuousOn (fun q : ℝ × E × E × X × X ↦
    fderiv ℝ (fun z ↦ P.f q.1 q.2.1 z q.2.2.2.1 q.2.2.2.2) q.2.2.1) (P.lipTube x γ) ∧
  ContinuousOn (fun q : ℝ × E × E × X × X ↦
    fderiv ℝ (fun z ↦ P.φ q.1 z q.2.2.1 q.2.2.2.1 q.2.2.2.2) q.2.1) (P.lipTube x γ) ∧
  ContinuousOn (fun q : ℝ × E × E × X × X ↦
    fderiv ℝ (fun z ↦ P.φ q.1 q.2.1 z q.2.2.2.1 q.2.2.2.2) q.2.2.1) (P.lipTube x γ) ∧
  DifferentiableAt ℝ P.S (x P.t₁)

@[simp, grind =]
lemma isLipRegularWith_iff (x : ℝ → E) (γ : ℝ) :
    P.IsLipRegularWith x γ ↔
      0 < γ ∧
      ContinuousOn (fun q : ℝ × E × E × X × X ↦ P.f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
        (P.lipTube x γ) ∧
      ContinuousOn (fun q : ℝ × E × E × X × X ↦ P.φ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
        (P.lipTube x γ) ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ∀ x' y' : E,
        ‖x' - x t‖ < γ → ‖y' - P.delayedState x (t - P.Δ)‖ < γ → ∀ u' v' : X,
          DifferentiableAt ℝ (fun z ↦ P.f t z y' u' v') x' ∧
          DifferentiableAt ℝ (fun z ↦ P.f t x' z u' v') y' ∧
          DifferentiableAt ℝ (fun z ↦ P.φ t z y' u' v') x' ∧
          DifferentiableAt ℝ (fun z ↦ P.φ t x' z u' v') y') ∧
      ContinuousOn (fun q : ℝ × E × E × X × X ↦
        fderiv ℝ (fun z ↦ P.f q.1 z q.2.2.1 q.2.2.2.1 q.2.2.2.2) q.2.1) (P.lipTube x γ) ∧
      ContinuousOn (fun q : ℝ × E × E × X × X ↦
        fderiv ℝ (fun z ↦ P.f q.1 q.2.1 z q.2.2.2.1 q.2.2.2.2) q.2.2.1) (P.lipTube x γ) ∧
      ContinuousOn (fun q : ℝ × E × E × X × X ↦
        fderiv ℝ (fun z ↦ P.φ q.1 z q.2.2.1 q.2.2.2.1 q.2.2.2.2) q.2.1) (P.lipTube x γ) ∧
      ContinuousOn (fun q : ℝ × E × E × X × X ↦
        fderiv ℝ (fun z ↦ P.φ q.1 q.2.1 z q.2.2.2.1 q.2.2.2.2) q.2.2.1) (P.lipTube x γ) ∧
      DifferentiableAt ℝ P.S (x P.t₁) := by rfl

/-- Existential tube regularity predicate `𝒜^Z_Lip` around `x`. -/
def IsLipRegular (x : ℝ → E) : Prop := ∃ γ : ℝ, P.IsLipRegularWith x γ

@[simp, grind =]
lemma isLipRegular_iff (x : ℝ → E) : P.IsLipRegular x ↔ ∃ γ : ℝ, P.IsLipRegularWith x γ := by rfl

end AdmissibilityAndRegularity

section PontryaginAndAdjointDefs

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : RetardedControlProblem E X)

/-- Delayed Pontryagin function
`H^Z(t, x, y, u, v, p) = ⟪p, φ(t, x, y, u, v)⟫ - f(t, x, y, u, v)`. -/
noncomputable def retardedPontryagin (t : ℝ) (x y : E) (u v : X) (p : E) : ℝ :=
  ⟪p, P.φ t x y u v⟫ - P.f t x y u v

lemma retardedPontryagin_def (t : ℝ) (x y : E) (u v : X) (p : E) :
    P.retardedPontryagin t x y u v p = ⟪p, P.φ t x y u v⟫ - P.f t x y u v := by rfl

@[simp, grind =]
lemma retardedPontryagin_apply (t : ℝ) (x y : E) (u v : X) (p : E) :
    P.retardedPontryagin t x y u v p = ⟪p, P.φ t x y u v⟫ - P.f t x y u v := by rfl

/-- Right-hand side `-H^Z_x[t] - χ_{[t₀, t₁ - Δ]}(t) • H^Z_y[t + Δ]` of the retarded adjoint
differential equation along `(x, u, p)`. -/
noncomputable def retardedAdjointRHS [CompleteSpace E]
    (x : ℝ → E) (u : ℝ → X) (p : ℝ → E) (t : ℝ) : E :=
  -gradient (fun z ↦ P.retardedPontryagin t z (P.delayedState x (t - P.Δ))
      (u t) (P.delayedControl u (t - P.Δ)) (p t)) (x t) -
    (Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦ gradient (fun y ↦
      P.retardedPontryagin (s + P.Δ) (x (s + P.Δ)) y (u (s + P.Δ)) (u s) (p (s + P.Δ))) (x s)) t

lemma retardedAdjointRHS_def [CompleteSpace E] (x : ℝ → E) (u : ℝ → X) (p : ℝ → E) :
    P.retardedAdjointRHS x u p = fun t ↦
      -gradient (fun z ↦ P.retardedPontryagin t z (P.delayedState x (t - P.Δ))
          (u t) (P.delayedControl u (t - P.Δ)) (p t)) (x t) -
        (Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦ gradient (fun y ↦
          P.retardedPontryagin (s + P.Δ) (x (s + P.Δ)) y (u (s + P.Δ)) (u s) (p (s + P.Δ)))
          (x s)) t := by rfl

@[simp, grind =]
lemma retardedAdjointRHS_apply [CompleteSpace E] (x : ℝ → E) (u : ℝ → X) (p : ℝ → E) (t : ℝ) :
    P.retardedAdjointRHS x u p t =
      -gradient (fun z ↦ P.retardedPontryagin t z (P.delayedState x (t - P.Δ))
          (u t) (P.delayedControl u (t - P.Δ)) (p t)) (x t) -
        (Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦ gradient (fun y ↦
          P.retardedPontryagin (s + P.Δ) (x (s + P.Δ)) y (u (s + P.Δ)) (u s) (p (s + P.Δ)))
          (x s)) t := by rfl

/-- Coupled Pontryagin maximum condition at time `t` along `(xStar, uStar, p)`. -/
def IsRetardedPMPMaximum (xStar : ℝ → E) (uStar : ℝ → X) (p : ℝ → E) (t : ℝ) : Prop :=
  ∀ u ∈ P.U,
    P.retardedPontryagin t (xStar t) (P.delayedState xStar (t - P.Δ))
        u (P.delayedControl uStar (t - P.Δ)) (p t) +
      (Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦
        P.retardedPontryagin (s + P.Δ) (xStar (s + P.Δ)) (xStar s)
          (uStar (s + P.Δ)) u (p (s + P.Δ))) t ≤
    P.retardedPontryagin t (xStar t) (P.delayedState xStar (t - P.Δ))
        (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t) +
      (Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦
        P.retardedPontryagin (s + P.Δ) (xStar (s + P.Δ)) (xStar s)
          (uStar (s + P.Δ)) (uStar s) (p (s + P.Δ))) t

@[simp, grind =]
lemma isRetardedPMPMaximum_iff (xStar : ℝ → E) (uStar : ℝ → X) (p : ℝ → E) (t : ℝ) :
    P.IsRetardedPMPMaximum xStar uStar p t ↔
      ∀ u ∈ P.U,
        P.retardedPontryagin t (xStar t) (P.delayedState xStar (t - P.Δ))
            u (P.delayedControl uStar (t - P.Δ)) (p t) +
          (Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦
            P.retardedPontryagin (s + P.Δ) (xStar (s + P.Δ)) (xStar s)
              (uStar (s + P.Δ)) u (p (s + P.Δ))) t ≤
        P.retardedPontryagin t (xStar t) (P.delayedState xStar (t - P.Δ))
            (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t) +
          (Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦
            P.retardedPontryagin (s + P.Δ) (xStar (s + P.Δ)) (xStar s)
              (uStar (s + P.Δ)) (uStar s) (p (s + P.Δ))) t := by rfl

/-- When `uStar(t) ∈ U`, `IsRetardedPMPMaximum` implies the `sSup` maximum equation over `u ∈ U`. -/
theorem IsRetardedPMPMaximum.sSup_eq {xStar : ℝ → E} {uStar : ℝ → X} {p : ℝ → E} {t : ℝ}
    (hmax : P.IsRetardedPMPMaximum xStar uStar p t) (hu : uStar t ∈ P.U) :
    P.retardedPontryagin t (xStar t) (P.delayedState xStar (t - P.Δ))
        (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t) +
      (Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦
        P.retardedPontryagin (s + P.Δ) (xStar (s + P.Δ)) (xStar s)
          (uStar (s + P.Δ)) (uStar s) (p (s + P.Δ))) t =
    sSup ((fun u ↦
      P.retardedPontryagin t (xStar t) (P.delayedState xStar (t - P.Δ))
          u (P.delayedControl uStar (t - P.Δ)) (p t) +
        (Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦
          P.retardedPontryagin (s + P.Δ) (xStar (s + P.Δ)) (xStar s)
            (uStar (s + P.Δ)) u (p (s + P.Δ))) t) '' P.U) := by
  symm
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨uStar t, hu, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨u, huU, rfl⟩; exact hmax u huU
  · intro w hw; exact ⟨_, ⟨uStar t, hu, rfl⟩, hw⟩

/-- Explicit gradient formula for `z ↦ retardedPontryagin P t z y u v p` via the Hilbert adjoint
of `fderiv ℝ (fun z ↦ P.φ t z y u v) x` and `(toDual ℝ E).symm`. -/
theorem hasGradientAt_retardedPontryagin_x [CompleteSpace E] {t : ℝ} {x y : E} {u v : X} {p : E}
    (hf : DifferentiableAt ℝ (fun z ↦ P.f t z y u v) x)
    (hφ : DifferentiableAt ℝ (fun z ↦ P.φ t z y u v) x) :
    HasGradientAt (fun z ↦ P.retardedPontryagin t z y u v p)
      ((fderiv ℝ (fun z ↦ P.φ t z y u v) x).adjoint p -
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z ↦ P.f t z y u v) x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub, LinearIsometryEquiv.apply_symm_apply]
  exact (((hasFDerivAt_const p x).inner ℝ hφ.hasFDerivAt).congr_fderiv
    (by ext h; simp [ContinuousLinearMap.adjoint_inner_left])).sub hf.hasFDerivAt

/-- Explicit gradient formula for `z ↦ retardedPontryagin P t x z u v p` in the delayed state
variable. -/
theorem hasGradientAt_retardedPontryagin_y [CompleteSpace E] {t : ℝ} {x y : E} {u v : X} {p : E}
    (hf : DifferentiableAt ℝ (fun z ↦ P.f t x z u v) y)
    (hφ : DifferentiableAt ℝ (fun z ↦ P.φ t x z u v) y) :
    HasGradientAt (fun z ↦ P.retardedPontryagin t x z u v p)
      ((fderiv ℝ (fun z ↦ P.φ t x z u v) y).adjoint p -
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z ↦ P.f t x z u v) y)) y := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub, LinearIsometryEquiv.apply_symm_apply]
  exact (((hasFDerivAt_const p y).inner ℝ hφ.hasFDerivAt).congr_fderiv
    (by ext h; simp [ContinuousLinearMap.adjoint_inner_left])).sub hf.hasFDerivAt

end PontryaginAndAdjointDefs
end RetardedControlProblem
end ProblemSetup

/-! ### Piecewise-Continuous Shift Plumbing and Backward Adjoint Existence -/

section AdjointExistence

/-- A function `g : ℝ → F` is **almost piecewise continuous** on `[a, b]` if it agrees on `[a, b)`
with a `IsPiecewiseContinuousOn gRep a b` representative `gRep`. -/
def IsAlmostPiecewiseContinuousOn {F : Type*} [TopologicalSpace F]
    (g : ℝ → F) (a b : ℝ) : Prop :=
  ∃ gRep : ℝ → F, IsPiecewiseContinuousOn gRep a b ∧ EqOn g gRep (Ico a b)

lemma isAlmostPiecewiseContinuousOn_def {F : Type*} [TopologicalSpace F]
    (g : ℝ → F) (a b : ℝ) :
    IsAlmostPiecewiseContinuousOn g a b =
      (∃ gRep : ℝ → F, IsPiecewiseContinuousOn gRep a b ∧ EqOn g gRep (Ico a b)) := by rfl

@[simp, grind =]
lemma isAlmostPiecewiseContinuousOn_iff {F : Type*} [TopologicalSpace F]
    (g : ℝ → F) (a b : ℝ) :
    IsAlmostPiecewiseContinuousOn g a b ↔
      ∃ gRep : ℝ → F, IsPiecewiseContinuousOn gRep a b ∧ EqOn g gRep (Ico a b) := by rfl

/-- Every piecewise-continuous function on `[a, b]` is almost piecewise continuous on `[a, b]`. -/
theorem isAlmostPiecewiseContinuousOn_of_pc {F : Type*} [TopologicalSpace F]
    {g : ℝ → F} {a b : ℝ} (hg : IsPiecewiseContinuousOn g a b) :
    IsAlmostPiecewiseContinuousOn g a b := ⟨g, hg, eqOn_refl _ _⟩

/-- Every constant function on `[a, b]` is almost piecewise continuous on `[a, b]`. -/
theorem isAlmostPiecewiseContinuousOn_const {F : Type*} [TopologicalSpace F]
    (c : F) (a b : ℝ) : IsAlmostPiecewiseContinuousOn (fun _ ↦ c) a b :=
  ⟨fun _ ↦ c, isPiecewiseContinuousOn_of_continuousOn continuousOn_const, eqOn_refl _ _⟩

private lemma IsPiecewiseContinuousOn.exists_tendsto_nhdsLT {F : Type*} [TopologicalSpace F]
    {g : ℝ → F} {a b d : ℝ} (hg : IsPiecewiseContinuousOn g a b) (hd : d ∈ Ioc a b) :
    ∃ l : F, Tendsto g (𝓝[<] d) (𝓝 l) := by
  classical
  obtain ⟨S, hS, hcont, hjump⟩ := hg
  have hincl : Tendsto id (𝓝[<] d) (𝓝[Icc a d] d) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
      (tendsto_id.mono_left nhdsWithin_le_nhds) (by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hd.1), self_mem_nhdsWithin] with t h₁ h₂
        exact ⟨h₁.le, h₂.le⟩)
  rcases hd.2.eq_or_lt with rfl | hlt
  · exact ⟨g d, (hcont d ⟨right_mem_Icc.mpr hd.1.le, fun h ↦ (hS h).2.ne rfl⟩).tendsto.comp hincl⟩
  · by_cases hdS : d ∈ S
    · exact (hjump d hdS).2
    · exact ⟨g d, ((hcont d ⟨⟨hd.1.le, hlt.le⟩, hdS⟩).mono
        (Icc_subset_Icc_right hlt.le)).tendsto.comp hincl⟩

/-- Restricting an almost piecewise-continuous function on `[a, b]` to `[c, d] ⊆ [a, b]` (`c < d`)
preserves almost piecewise continuity. -/
theorem IsAlmostPiecewiseContinuousOn.mono {F : Type*} [TopologicalSpace F]
    {g : ℝ → F} {a b c d : ℝ} (hg : IsAlmostPiecewiseContinuousOn g a b)
    (hcd : c < d) (hsub : Icc c d ⊆ Icc a b) : IsAlmostPiecewiseContinuousOn g c d := by
  classical
  obtain ⟨gRep, hgRep, heq⟩ := hg
  have hac : a ≤ c := (hsub (left_mem_Icc.mpr hcd.le)).1
  have hdb : d ≤ b := (hsub (right_mem_Icc.mpr hcd.le)).2
  obtain ⟨l, hl⟩ := hgRep.exists_tendsto_nhdsLT ⟨hac.trans_lt hcd, hdb⟩
  let h : ℝ → F := fun t ↦ if t < d then gRep t else l
  have hh_Iic : ContinuousWithinAt h (Iic d) d := by
    rw [ContinuousWithinAt, ← insert_Iio, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds _ _, (show h d = l by simp [h]) ▸ hl.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht; exact (ite_eq_left ht).symm
  obtain ⟨S, hS, hcont, hjump⟩ := hgRep
  refine ⟨h, ⟨S.filter (· ∈ Ioo c d), fun x hx ↦ (Finset.mem_filter.mp hx).2,
    fun t ht ↦ ?_, fun s hs ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rcases ht.1.2.eq_or_lt with rfl | htd
    · exact hh_Iic.mono Icc_subset_Iic_self
    · refine ContinuousWithinAt.congr_of_eventuallyEq ?_
        (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htd)] with u hu; exact ite_eq_left hu)
        (ite_eq_left htd)
      by_cases htS : t ∈ S
      · have htc : t = c := by_contra fun hne ↦
          ht.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨htS, ht.1.1.lt_of_ne' hne, htd⟩))
        exact htc ▸ (hjump t htS).1.mono Icc_subset_Ici_self
      · exact (hcont t ⟨hsub ht.1, htS⟩).mono hsub
  · obtain ⟨hsS, hscd⟩ := Finset.mem_filter.mp hs; obtain ⟨hR, ls, hL⟩ := hjump s hsS
    exact ⟨hR.congr_of_eventuallyEq
      (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hscd.2)] with u hu; exact ite_eq_left hu)
      (ite_eq_left hscd.2), ls, hL.congr'
      (by filter_upwards [self_mem_nhdsWithin] with u hu
          exact (ite_eq_left (hu.trans hscd.2)).symm)⟩
  · dsimp only [h]; rw [ite_eq_left ht.2]; exact heq ⟨hac.trans ht.1, ht.2.trans_le hdb⟩

private lemma IsPiecewiseContinuousOn.comp_add_const {F : Type*} [TopologicalSpace F]
    {g : ℝ → F} {a b Δ : ℝ} (hg : IsPiecewiseContinuousOn g a b) :
    IsPiecewiseContinuousOn (fun t ↦ g (t + Δ)) (a - Δ) (b - Δ) := by
  classical
  obtain ⟨S, hS, hcont, hjump⟩ := hg
  have hsh : Continuous (fun u : ℝ ↦ u + Δ) := by fun_prop
  refine ⟨S.image (· - Δ), fun x hx ↦ ?_, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨s, hsS, rfl⟩
    exact ⟨sub_lt_sub_right (hS hsS).1 Δ, sub_lt_sub_right (hS hsS).2 Δ⟩
  · exact (hcont (t + Δ) ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩,
      fun hm ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t + Δ, hm, by ring⟩))⟩).comp
      (f := fun u ↦ u + Δ) hsh.continuousWithinAt
      fun u (hu : u ∈ Icc (a - Δ) (b - Δ)) ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rcases Finset.mem_image.mp hs with ⟨r, hrS, rfl⟩; obtain ⟨hR, l, hL⟩ := hjump r hrS
    refine ⟨(show ContinuousWithinAt g (Ici r) ((r - Δ) + Δ) by rwa [sub_add_cancel]).comp
        (f := fun u ↦ u + Δ) hsh.continuousWithinAt
        fun u (hu : u ∈ Ici (r - Δ)) ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hu]),
      l, hL.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun u ↦ u + Δ)
        ((show Tendsto (fun u : ℝ ↦ u + Δ) (𝓝 (r - Δ)) (𝓝 r) by
          simpa [sub_add_cancel] using hsh.tendsto (r - Δ)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with u (hu : u < r - Δ)
            change u + Δ < r; linarith))⟩

/-- For any piecewise-continuous control `u` on `[t₀, t₁]`, its pre-initial shifted extension
`t ↦ delayedControl P u (t - Δ)` is almost piecewise continuous on `[t₀, t₁]`. -/
theorem isAlmostPiecewiseContinuousOn_delayedControl {E X : Type*} [TopologicalSpace X]
    (P : RetardedControlProblem E X) {u : ℝ → X}
    (hu : IsPiecewiseContinuousOn u P.t₀ P.t₁) (_ht : P.t₀ < P.t₁) (_hΔ : 0 < P.Δ) :
    IsAlmostPiecewiseContinuousOn (fun t ↦ P.delayedControl u (t - P.Δ)) P.t₀ P.t₁ := by
  rcases le_or_gt P.t₁ (P.t₀ + P.Δ) with hshort | hlong
  · exact ⟨fun _ ↦ P.u₀, isPiecewiseContinuousOn_of_continuousOn continuousOn_const,
      fun t ht_mem ↦ P.delayedControl_of_lt (by linarith [ht_mem.2])⟩
  · have hshift₀ := hu.comp_add_const (Δ := -P.Δ)
    have hshift : IsPiecewiseContinuousOn (fun t ↦ u (t - P.Δ)) (P.t₀ + P.Δ) (P.t₁ + P.Δ) := by
      rw [sub_neg_eq_add, sub_neg_eq_add] at hshift₀
      exact hshift₀.congr fun t _ ↦ by simp [sub_eq_add_neg]
    obtain ⟨g₂, hg₂_pc, hg₂_eq⟩ := (isAlmostPiecewiseContinuousOn_of_pc hshift).mono hlong
      (Icc_subset_Icc_right (by linarith))
    refine ⟨fun t ↦ if t < P.t₀ + P.Δ then P.u₀ else g₂ t,
      (isPiecewiseContinuousOn_of_continuousOn continuousOn_const).piecewise_lt_split
        hg₂_pc ⟨by linarith, hlong⟩, fun t ht_mem ↦ ?_⟩
    dsimp only; by_cases hlt : t < P.t₀ + P.Δ
    · rw [ite_eq_left hlt, P.delayedControl_of_lt (by linarith)]
    · rw [ite_eq_right hlt, P.delayedControl_of_ge (by linarith),
        ← hg₂_eq ⟨not_lt.mp hlt, ht_mem.2⟩]

private lemma IsPiecewiseContinuousOn.prodMk {F₁ F₂ : Type*}
    [TopologicalSpace F₁] [TopologicalSpace F₂] {f₁ : ℝ → F₁} {f₂ : ℝ → F₂} {a b : ℝ}
    (h₁ : IsPiecewiseContinuousOn f₁ a b) (h₂ : IsPiecewiseContinuousOn f₂ a b) :
    IsPiecewiseContinuousOn (fun t ↦ (f₁ t, f₂ t)) a b := by
  classical
  obtain ⟨S₁, hS₁, hc₁, hj₁⟩ := h₁; obtain ⟨S₂, hS₂, hc₂, hj₂⟩ := h₂
  have hf₁ : IsPiecewiseContinuousOn f₁ a b := ⟨S₁, hS₁, hc₁, hj₁⟩
  have hf₂ : IsPiecewiseContinuousOn f₂ a b := ⟨S₂, hS₂, hc₂, hj₂⟩
  refine ⟨S₁ ∪ S₂, by simpa using union_subset hS₁ hS₂, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · simp only [Finset.coe_union, Set.mem_sdiff, mem_union, not_or] at ht
    exact (hc₁ t ⟨ht.1, ht.2.1⟩).prodMk (hc₂ t ⟨ht.1, ht.2.2⟩)
  · have hs_mem : s ∈ Ioo a b := (union_subset hS₁ hS₂) (by simpa using hs)
    have hIci : Icc a b ∈ 𝓝[Ici s] s := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs_mem.2), self_mem_nhdsWithin]
        with u hu₁ hu₂; exact ⟨hs_mem.1.le.trans hu₂, hu₁.le⟩
    have hR₁ := if hs₁ : s ∈ S₁ then (hj₁ s hs₁).1
      else (hc₁ s ⟨Ioo_subset_Icc_self hs_mem, hs₁⟩).mono_of_mem_nhdsWithin hIci
    have hR₂ := if hs₂ : s ∈ S₂ then (hj₂ s hs₂).1
      else (hc₂ s ⟨Ioo_subset_Icc_self hs_mem, hs₂⟩).mono_of_mem_nhdsWithin hIci
    obtain ⟨l₁, hL₁⟩ := hf₁.exists_tendsto_nhdsLT ⟨hs_mem.1, hs_mem.2.le⟩
    obtain ⟨l₂, hL₂⟩ := hf₂.exists_tendsto_nhdsLT ⟨hs_mem.1, hs_mem.2.le⟩
    exact ⟨hR₁.prodMk hR₂, (l₁, l₂), hL₁.prodMk_nhds hL₂⟩

/-- Pairing two almost piecewise-continuous functions preserves almost piecewise continuity. -/
theorem IsAlmostPiecewiseContinuousOn.prodMk {F₁ F₂ : Type*}
    [TopologicalSpace F₁] [TopologicalSpace F₂] {g₁ : ℝ → F₁} {g₂ : ℝ → F₂} {a b : ℝ}
    (h₁ : IsAlmostPiecewiseContinuousOn g₁ a b) (h₂ : IsAlmostPiecewiseContinuousOn g₂ a b) :
    IsAlmostPiecewiseContinuousOn (fun t ↦ (g₁ t, g₂ t)) a b := by
  obtain ⟨f₁, hf₁, heq₁⟩ := h₁; obtain ⟨f₂, hf₂, heq₂⟩ := h₂
  exact ⟨fun t ↦ (f₁ t, f₂ t), hf₁.prodMk hf₂, fun t ht ↦ by dsimp; rw [heq₁ ht, heq₂ ht]⟩

/-- Pointwise sum of two almost piecewise-continuous functions is almost piecewise continuous. -/
theorem IsAlmostPiecewiseContinuousOn.add {F : Type*} [TopologicalSpace F]
    [Add F] [ContinuousAdd F] {g₁ g₂ : ℝ → F} {a b : ℝ}
    (h₁ : IsAlmostPiecewiseContinuousOn g₁ a b) (h₂ : IsAlmostPiecewiseContinuousOn g₂ a b) :
    IsAlmostPiecewiseContinuousOn (fun t ↦ g₁ t + g₂ t) a b := by
  obtain ⟨f₁, hf₁, heq₁⟩ := h₁; obtain ⟨f₂, hf₂, heq₂⟩ := h₂
  exact ⟨fun t ↦ f₁ t + f₂ t, hf₁.add hf₂, fun t ht ↦ by dsimp; rw [heq₁ ht, heq₂ ht]⟩

/-- Postcomposing an almost piecewise-continuous function with a continuous map preserves almost
piecewise continuity. -/
theorem IsAlmostPiecewiseContinuousOn.comp_continuous {F₁ F₂ : Type*}
    [TopologicalSpace F₁] [TopologicalSpace F₂] {g : ℝ → F₁} {φ : F₁ → F₂} {a b : ℝ}
    (hg : IsAlmostPiecewiseContinuousOn g a b) (hφ : Continuous φ) :
    IsAlmostPiecewiseContinuousOn (fun t ↦ φ (g t)) a b := by
  obtain ⟨f, hf, heq⟩ := hg
  exact ⟨φ ∘ f, hf.comp_continuous hφ, fun t ht ↦ by dsimp; rw [heq ht]⟩

/-- Composition of a continuous state curve into `V` and an almost piecewise-continuous control
curve with a map continuous on `V ×ˢ univ` is almost piecewise continuous on `[a, b]`. -/
theorem isAlmostPiecewiseContinuousOn_comp_tube {Z W F : Type*}
    [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace F]
    {z : ℝ → Z} {w : ℝ → W} {V : Set Z} {φ : Z × W → F} {a b : ℝ}
    (hz : ContinuousOn z (Icc a b)) (hzV : MapsTo z (Icc a b) V)
    (hw : IsAlmostPiecewiseContinuousOn w a b)
    (hφ : ContinuousOn φ (V ×ˢ (univ : Set W))) :
    IsAlmostPiecewiseContinuousOn (fun t ↦ φ (z t, w t)) a b := by
  obtain ⟨f, ⟨S, hS, hcont, hjump⟩, heq⟩ := hw
  refine ⟨fun t ↦ φ (z t, f t), ⟨S, hS, fun t ht ↦ ?_, fun s hs ↦ ?_⟩,
    fun t ht ↦ by dsimp; rw [heq ht]⟩
  · exact ContinuousWithinAt.comp (g := φ) (f := fun u ↦ (z u, f u))
      (s := Icc a b) (t := V ×ˢ (univ : Set W)) (hφ (z t, f t) ⟨hzV ht.1, trivial⟩)
      ((hz t ht.1).prodMk (hcont t ht)) fun u hu ↦ ⟨hzV hu, trivial⟩
  · have hs_mem : s ∈ Ioo a b := hS hs
    obtain ⟨hR, l, hL⟩ := hjump s hs
    refine ⟨(ContinuousWithinAt.comp (g := φ) (f := fun u ↦ (z u, f u))
          (s := Icc s b) (t := V ×ˢ (univ : Set W))
          (hφ (z s, f s) ⟨hzV (Ioo_subset_Icc_self hs_mem), trivial⟩)
          (((hz s (Ioo_subset_Icc_self hs_mem)).mono (Icc_subset_Icc_left hs_mem.1.le)).prodMk
            (hR.mono Icc_subset_Ici_self))
          fun u (hu : u ∈ Icc s b) ↦
            ⟨hzV ⟨hs_mem.1.le.trans hu.1, hu.2⟩, trivial⟩).mono_of_mem_nhdsWithin
        (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs_mem.2), self_mem_nhdsWithin]
              with u hu₁ hu₂; exact ⟨hu₂, hu₁.le⟩),
      φ (z s, l), (hφ (z s, l) ⟨hzV (Ioo_subset_Icc_self hs_mem), trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          (fun u ↦ (z u, f u)) (((hz s (Ioo_subset_Icc_self hs_mem)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
              (tendsto_id.mono_left nhdsWithin_le_nhds) (by
                filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs_mem.1), self_mem_nhdsWithin]
                  with u hu₁ hu₂; exact ⟨hu₁.le, hu₂.le.trans hs_mem.2.le⟩))).prodMk_nhds hL) (by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs_mem.1), self_mem_nhdsWithin]
              with u hu₁ hu₂; exact ⟨hzV ⟨hu₁.le, hu₂.le.trans hs_mem.2.le⟩, trivial⟩))⟩

/-- Pointwise evaluation of an almost piecewise-continuous linear operator family on an almost
piecewise-continuous curve is almost piecewise continuous. -/
theorem IsAlmostPiecewiseContinuousOn.clm_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → E →L[ℝ] F} {g : ℝ → E} {a b : ℝ}
    (hA : IsAlmostPiecewiseContinuousOn A a b) (hg : IsAlmostPiecewiseContinuousOn g a b) :
    IsAlmostPiecewiseContinuousOn (fun t ↦ A t (g t)) a b := by
  obtain ⟨A₀, hA₀, heqA⟩ := hA; obtain ⟨g₀, hg₀, heqg⟩ := hg
  exact ⟨fun t ↦ A₀ t (g₀ t), hA₀.clm_apply hg₀, fun t ht ↦ by dsimp; rw [heqA ht, heqg ht]⟩

/-- Composition of a tube-continuous map `Ψ` with continuous trajectories `(x, y)` inside `lipTube`
and almost piecewise-continuous controls `w` is almost piecewise continuous on `[a, b]`. -/
theorem isAlmostPiecewiseContinuousOn_lipTube_comp {E X F : Type*}
    [NormedAddCommGroup E] [TopologicalSpace X] [TopologicalSpace F]
    (P : RetardedControlProblem E X) {xStar x y : ℝ → E} {w : ℝ → X × X} {γ a b : ℝ}
    {Ψ : ℝ × E × E × X × X → F} (hΨ : ContinuousOn Ψ (P.lipTube xStar γ))
    (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hw : IsAlmostPiecewiseContinuousOn w a b)
    (hmap : ∀ t ∈ Icc a b, t ∈ Icc P.t₀ P.t₁ ∧
      ‖x t - xStar t‖ < γ ∧ ‖y t - P.delayedState xStar (t - P.Δ)‖ < γ) :
    IsAlmostPiecewiseContinuousOn (fun t ↦ Ψ (t, x t, y t, (w t).1, (w t).2)) a b := by
  let V : Set (ℝ × E × E) := {z | z.1 ∈ Icc P.t₀ P.t₁ ∧ ‖z.2.1 - xStar z.1‖ < γ ∧
    ‖z.2.2 - P.delayedState xStar (z.1 - P.Δ)‖ < γ}
  let reord : (ℝ × E × E) × (X × X) → ℝ × E × E × X × X :=
    fun r ↦ (r.1.1, r.1.2.1, r.1.2.2, r.2.1, r.2.2)
  exact isAlmostPiecewiseContinuousOn_comp_tube (V := V) (continuousOn_id.prodMk (hx.prodMk hy))
    hmap hw (hΨ.comp (by fun_prop : Continuous reord).continuousOn
      fun r hr ↦ P.mem_lipTube_iff.mpr ⟨hr.1.1, hr.1.2.1, hr.1.2.2⟩)

/-- Every almost piecewise-continuous function on `[a, b]` (`a ≤ b`) into a Banach space is
interval-integrable on `a..b`. -/
theorem IsAlmostPiecewiseContinuousOn.intervalIntegrable {F : Type*} [NormedAddCommGroup F]
    {g : ℝ → F} {a b : ℝ} (hg : IsAlmostPiecewiseContinuousOn g a b) (hab : a ≤ b) :
    IntervalIntegrable g volume a b := by
  obtain ⟨gRep, hgRep, heq⟩ := hg
  refine (hgRep.intervalIntegrable hab).congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
  filter_upwards [show ∀ᵐ t ∂volume, t ≠ b by simp [ae_iff, measure_singleton]] with t htb ht
  exact (heq ⟨ht.1.le, ht.2.lt_of_ne htb⟩).symm

/-- Existence and uniqueness of a piecewise-`C¹` solution to a linear ODE with almost
piecewise-continuous coefficients `A, a` on `[c, d]` (`c ≤ d`). -/
theorem existsUnique_isPiecewiseC1On_linearODE_almost {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {a : ℝ → E} {c d τ : ℝ}
    (hcd : c ≤ d) (hA : IsAlmostPiecewiseContinuousOn A c d)
    (ha : IsAlmostPiecewiseContinuousOn a c d) (ζ : E) (hτ : τ ∈ Icc c d) :
    ∃ x : ℝ → E, TauCeti.IsPiecewiseC1On x c d ∧ x τ = ζ ∧
      (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo c d ∧
        ∀ t ∈ Ioo c d \ (F : Set ℝ), HasDerivAt x (A t (x t) + a t) t) ∧
      (∀ y : ℝ → E, TauCeti.IsPiecewiseC1On y c d → y τ = ζ →
        (∃ F : Finset ℝ, ∀ t ∈ Ioo c d \ (F : Set ℝ), HasDerivAt y (A t (y t) + a t) t) →
        EqOn y x (Icc c d)) := by
  obtain ⟨A₀, hA₀, heqA⟩ := hA; obtain ⟨a₀, ha₀, heqa⟩ := ha
  obtain ⟨x, hx_pc1, hxτ, ⟨F, hF_sub, hF_ode⟩, hx_uniq⟩ :=
    existsUnique_isPiecewiseC1On_linearODE_of_le hcd hA₀ ha₀ ζ hτ
  refine ⟨x, hx_pc1, hxτ, ⟨F, hF_sub, fun t ht ↦ ?_⟩, fun y hy_pc1 hyτ ⟨Fy, hFy⟩ ↦ ?_⟩
  · rw [heqA ⟨ht.1.1.le, ht.1.2⟩, heqa ⟨ht.1.1.le, ht.1.2⟩]; exact hF_ode t ht
  · refine hx_uniq y hy_pc1 hyτ ⟨Fy, fun t ht ↦ ?_⟩
    rw [← heqA ⟨ht.1.1.le, ht.1.2⟩, ← heqa ⟨ht.1.1.le, ht.1.2⟩]; exact hFy t ht

/-- Fundamental theorem of calculus on `[u, v] ⊆ [a, b]` for a piecewise-`C¹` curve `y` on
`[a, b]`. -/
theorem intervalIntegral_deriv_eq_sub_pc1 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {y : ℝ → E} {a b u v : ℝ}
    (hy : TauCeti.IsPiecewiseC1On y a b) (hab : a ≤ b) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ∫ s in u..v, deriv y s = y v - y u := by
  wlog huv : u ≤ v generalizing u v
  · rw [intervalIntegral.integral_symm, this hv hu (le_of_not_ge huv), neg_sub]
  obtain ⟨p, _, hC1⟩ := hy.exists_breakpoints
  rw [uIcc_of_le hab] at hC1
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := p) (s := Icc a b)
    (Q := fun c d ↦ ∫ s in c..d, deriv y s = y d - y c)
    (fun c d hcd hsub hdisj ↦ ?_) (fun c m d hcm hmd hsub h1 h2 ↦ ?_) huv (Icc_subset_Icc hu.1 hv.2)
  · have hC1_cd := hC1 c d hsub hdisj
    exact intervalIntegral.integral_deriv_eq_sub_uIoo (uIcc_of_le hcd ▸ hC1_cd.continuousOn)
      (fun s hs ↦ (hC1_cd.differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds (uIoo_of_le hcd ▸ hs).1 (uIoo_of_le hcd ▸ hs).2))
      (hy.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
        (uIcc_of_le hab ▸ hsub (left_mem_Icc.mpr hcd))
        (uIcc_of_le hab ▸ hsub (right_mem_Icc.mpr hcd))))
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hy.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
        (uIcc_of_le hab ▸ hsub (left_mem_Icc.mpr (hcm.trans hmd)))
        (uIcc_of_le hab ▸ hsub ⟨hcm, hmd⟩)))
      (hy.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
        (uIcc_of_le hab ▸ hsub ⟨hcm, hmd⟩)
        (uIcc_of_le hab ▸ hsub (right_mem_Icc.mpr (hcm.trans hmd))))), h1, h2]
    abel

/-- Integration by parts / product rule for the real inner product of two piecewise-`C¹` curves on
`[a, b]` (`a ≤ b`). -/
theorem intervalIntegral_inner_deriv_eq_sub_pc1 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p y dp dy : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hp : TauCeti.IsPiecewiseC1On p a b) (hy : TauCeti.IsPiecewiseC1On y a b)
    (hdp : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt p (dp t) t)
    (hdy : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (dy t) t) :
    ∫ t in a..b, (⟪dp t, y t⟫ + ⟪p t, dy t⟫) = ⟪p b, y b⟫ - ⟪p a, y a⟫ := by
  classical
  obtain ⟨p₁, hp₁, hc₁⟩ := hp.exists_breakpoints
  obtain ⟨p₂, hp₂, hc₂⟩ := hy.exists_breakpoints
  have hpc1 : TauCeti.IsPiecewiseC1On (fun t ↦ ⟪p t, y t⟫) a b :=
    TauCeti.IsPiecewiseC1On.of_breakpoints (hp.continuousOn.inner hy.continuousOn) (p₁ ∪ p₂)
      (by simpa using union_subset hp₁ hp₂) fun c d hsub hdisj ↦
      (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).contDiff.comp_contDiffOn
        ((hc₁ c d hsub (hdisj.mono_left (by simp))).prodMk
          (hc₂ c d hsub (hdisj.mono_left (by simp))))
  rw [← intervalIntegral_deriv_eq_sub_pc1 hpc1 hab (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)]
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at hdp hdy
  filter_upwards [hdp, hdy] with t hpt hyt ht_mem
  rw [uIoc_of_le hab] at ht_mem; rw [add_comm]
  exact ((hpt ⟨ht_mem.1.le, ht_mem.2⟩).inner ℝ (hyt ⟨ht_mem.1.le, ht_mem.2⟩)).deriv.symm

/-- Any admissible trajectory of `P` on `[t₀, t₁]` satisfies the delayed integral equation
`x(t) = x₀ + ∫ s in t₀..t, φ(s, x(s), x(s - Δ), u(s), u(s - Δ))` for all `t ∈ [t₀, t₁]`. -/
theorem RetardedControlProblem.IsAdmissible.integral_eq {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : RetardedControlProblem E X} {x : ℝ → E} {u : ℝ → X}
    (hadm : P.IsAdmissible x u) (ht : P.t₀ ≤ P.t₁) :
    ∀ t ∈ Icc P.t₀ P.t₁, x t = P.x₀ + ∫ s in P.t₀..t,
      P.φ s (x s) (P.delayedState x (s - P.Δ)) (u s) (P.delayedControl u (s - P.Δ)) := by
  obtain ⟨hx_pc1, _, _, _, hx₀, F, _, hF⟩ := hadm
  intro t ht_mem
  have hderiv := intervalIntegral_deriv_eq_sub_pc1 hx_pc1 ht (left_mem_Icc.mpr ht) ht_mem
  have hcongr : ∫ s in P.t₀..t,
      P.φ s (x s) (P.delayedState x (s - P.Δ)) (u s) (P.delayedControl u (s - P.Δ)) =
      ∫ s in P.t₀..t, deriv x s := by
    refine intervalIntegral.integral_congr_ae ?_
    have hzero : volume ((F : Set ℝ) ∪ ({P.t₀, P.t₁} : Set ℝ)) = 0 :=
      (F.finite_toSet.union (Set.toFinite {P.t₀, P.t₁})).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hzero] with s hs hs_mem
    rw [uIoc_of_le ht_mem.1] at hs_mem
    exact ((hF s ⟨⟨hs_mem.1, (hs_mem.2.trans ht_mem.2).lt_of_ne
      fun h ↦ hs (Or.inr (by simp [h]))⟩, fun h ↦ hs (Or.inl h)⟩).deriv).symm
  rw [hcongr, hderiv, hx₀]; abel

/-- **Step-by-step backward existence and uniqueness of the retarded adjoint**: for `t₀ < t₁`,
`0 < Δ`, and an admissible Lipschitz-regular process `(xStar, uStar)`, there exists a piecewise `C¹`
trajectory `p` on `[t₀, t₁]` satisfying `p(t₁) = -∇ S(xStar(t₁))` and the retarded adjoint equation
outside finitely many points in `(t₀, t₁)` (and hence almost everywhere on `[t₀, t₁]`), uniquely
determined on `[t₀, t₁]` among all such piecewise `C¹` solutions. -/
theorem existsUnique_retarded_adjoint {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    (P : RetardedControlProblem E X) (ht : P.t₀ < P.t₁) (hΔ : 0 < P.Δ)
    {xStar : ℝ → E} {uStar : ℝ → X} (hadm : P.IsAdmissible xStar uStar)
    (hlip : P.IsLipRegular xStar) :
    ∃ p : ℝ → E, TauCeti.IsPiecewiseC1On p P.t₀ P.t₁ ∧ p P.t₁ = -gradient P.S (xStar P.t₁) ∧
      (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo P.t₀ P.t₁ ∧ ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
        HasDerivAt p (P.retardedAdjointRHS xStar uStar p t) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc P.t₀ P.t₁), deriv p t = P.retardedAdjointRHS xStar uStar p t) ∧
      (∀ q : ℝ → E, TauCeti.IsPiecewiseC1On q P.t₀ P.t₁ → q P.t₁ = -gradient P.S (xStar P.t₁) →
        (∃ F : Finset ℝ, ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
          HasDerivAt q (P.retardedAdjointRHS xStar uStar q t) t) →
        EqOn q p (Icc P.t₀ P.t₁)) := by
  classical
  obtain ⟨hx_pc1, hu_pc, _, _, hx₀, _⟩ := hadm
  obtain ⟨γ, hγ, _, _, hdiff, hfx_cont, hfy_cont, hφx_cont, hφy_cont, _⟩ := hlip
  have hx_cont : ContinuousOn xStar (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hx_pc1.continuousOn
  have hy_cont := P.continuousOn_delayedState_sub hx_cont hx₀ hΔ.le
  have hw_apc := (isAlmostPiecewiseContinuousOn_of_pc hu_pc).prodMk
    (isAlmostPiecewiseContinuousOn_delayedControl P hu_pc ht hΔ)
  let adjMap : (E →L[ℝ] E) → (E →L[ℝ] E) := ContinuousLinearMap.adjoint
  have hadj_cont : Continuous adjMap :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous
  let dualSymm : (E →L[ℝ] ℝ) → E := (InnerProductSpace.toDual ℝ E).symm
  have hdual_cont : Continuous dualSymm := (InnerProductSpace.toDual ℝ E).symm.continuous
  let A_main : ℝ → E →L[ℝ] E := fun t ↦ -adjMap (fderiv ℝ (fun z ↦ P.φ t z
    (P.delayedState xStar (t - P.Δ)) (uStar t) (P.delayedControl uStar (t - P.Δ))) (xStar t))
  let a_main : ℝ → E := fun t ↦ dualSymm (fderiv ℝ (fun z ↦ P.f t z
    (P.delayedState xStar (t - P.Δ)) (uStar t) (P.delayedControl uStar (t - P.Δ))) (xStar t))
  have hA_apc : IsAlmostPiecewiseContinuousOn A_main P.t₀ P.t₁ :=
    (isAlmostPiecewiseContinuousOn_lipTube_comp P hφx_cont hx_cont hy_cont hw_apc
      fun _ ht_m ↦ ⟨ht_m, by simp [hγ], by simp [hγ]⟩).comp_continuous
      (continuous_neg.comp hadj_cont)
  have ha_apc : IsAlmostPiecewiseContinuousOn a_main P.t₀ P.t₁ :=
    (isAlmostPiecewiseContinuousOn_lipTube_comp P hfx_cont hx_cont hy_cont hw_apc
      fun _ ht_m ↦ ⟨ht_m, by simp [hγ], by simp [hγ]⟩).comp_continuous hdual_cont
  have hgrad_x : ∀ t ∈ Icc P.t₀ P.t₁, ∀ pv : E,
      -gradient (fun z ↦ P.retardedPontryagin t z (P.delayedState xStar (t - P.Δ))
        (uStar t) (P.delayedControl uStar (t - P.Δ)) pv) (xStar t) = A_main t pv + a_main t := by
    intro t ht_mem pv
    obtain ⟨hf_d, _, hφ_d, _⟩ := hdiff t ht_mem (xStar t) (P.delayedState xStar (t - P.Δ))
      (by simp [hγ]) (by simp [hγ]) (uStar t) (P.delayedControl uStar (t - P.Δ))
    rw [(P.hasGradientAt_retardedPontryagin_x hf_d hφ_d).gradient]
    simp only [A_main, a_main, adjMap, dualSymm, neg_apply]; abel
  have hgrad_y : ∀ s ∈ Icc P.t₀ (P.t₁ - P.Δ), ∀ pv : E,
      -gradient (fun y ↦ P.retardedPontryagin (s + P.Δ) (xStar (s + P.Δ)) y
        (uStar (s + P.Δ)) (uStar s) pv) (xStar s) =
      -adjMap (fderiv ℝ (fun y ↦ P.φ (s + P.Δ) (xStar (s + P.Δ)) y
        (uStar (s + P.Δ)) (uStar s)) (xStar s)) pv +
      dualSymm (fderiv ℝ (fun y ↦ P.f (s + P.Δ) (xStar (s + P.Δ)) y
        (uStar (s + P.Δ)) (uStar s)) (xStar s)) := by
    intro s hs_mem pv
    have hdel_s : P.delayedState xStar ((s + P.Δ) - P.Δ) = xStar s := by
      rw [add_sub_cancel_right]; exact P.delayedState_eq_of_ge hx₀ hs_mem.1
    obtain ⟨_, hf_y, _, hφ_y⟩ := hdiff (s + P.Δ) ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
      (xStar (s + P.Δ)) (xStar s) (by simp [hγ]) (by rw [hdel_s]; simp [hγ])
      (uStar (s + P.Δ)) (uStar s)
    rw [(P.hasGradientAt_retardedPontryagin_y hf_y hφ_y).gradient]
    simp only [adjMap, dualSymm]; abel
  let b : ℕ → ℝ := fun m ↦ max P.t₀ (P.t₁ - (m : ℝ) * P.Δ)
  have hb0 : b 0 = P.t₁ := by simp [b, max_eq_right ht.le]
  have hb_ge : ∀ m, P.t₀ ≤ b m := fun m ↦ le_max_left _ _
  have hb_le : ∀ m, b m ≤ P.t₁ := fun m ↦ max_le ht.le (sub_le_self P.t₁ (by positivity))
  have hb_anti : ∀ m, b (m + 1) ≤ b m := fun m ↦ max_le_max le_rfl (by push_cast; linarith)
  have hstep_ind : ∀ m : ℕ, ∃ p_m : ℝ → E, TauCeti.IsPiecewiseC1On p_m (b m) P.t₁ ∧
      p_m P.t₁ = -gradient P.S (xStar P.t₁) ∧
      (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo (b m) P.t₁ ∧ ∀ t ∈ Ioo (b m) P.t₁ \ (F : Set ℝ),
        HasDerivAt p_m (P.retardedAdjointRHS xStar uStar p_m t) t) ∧
      (∀ q : ℝ → E, TauCeti.IsPiecewiseC1On q (b m) P.t₁ → q P.t₁ = -gradient P.S (xStar P.t₁) →
        (∃ F : Finset ℝ, ∀ t ∈ Ioo (b m) P.t₁ \ (F : Set ℝ),
          HasDerivAt q (P.retardedAdjointRHS xStar uStar q t) t) →
        EqOn q p_m (Icc (b m) P.t₁)) := by
    intro m; induction m with
    | zero =>
      rw [hb0]
      exact ⟨fun _ ↦ -gradient P.S (xStar P.t₁),
        TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const, rfl,
        ⟨∅, by simp, fun t ht_mem ↦ by simp at ht_mem⟩,
        fun q _ hqt₁ _ t ht_mem ↦ (le_antisymm ht_mem.2 ht_mem.1) ▸ hqt₁⟩
    | succ m ih =>
      obtain ⟨p_m, hp_pc1, hp_t₁, ⟨F_m, hFm_sub, hFm_ode⟩, hp_uniq⟩ := ih
      rcases (hb_anti m).eq_or_lt with hbeq | hblt
      · rw [hbeq]; exact ⟨p_m, hp_pc1, hp_t₁, ⟨F_m, hFm_sub, hFm_ode⟩, hp_uniq⟩
      · have hbm_gt : P.t₀ < b m := (hb_ge (m + 1)).trans_lt hblt
        have hbm_eq : b m = P.t₁ - (m : ℝ) * P.Δ :=
          max_eq_right (le_of_not_ge fun hle ↦ hbm_gt.not_ge (max_eq_left hle ▸ le_rfl))
        have hsub_step : Icc (b (m + 1)) (b m) ⊆ Icc P.t₀ P.t₁ :=
          Icc_subset_Icc (hb_ge (m + 1)) (hb_le m)
        have ha_delay_ex : ∃ a_del : ℝ → E,
            IsAlmostPiecewiseContinuousOn a_del (b (m + 1)) (b m) ∧
            ∀ t ∈ Ioo (b (m + 1)) (b m), a_del t = -(Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦
              gradient (fun y ↦ P.retardedPontryagin (s + P.Δ) (xStar (s + P.Δ)) y
                (uStar (s + P.Δ)) (uStar s) (p_m (s + P.Δ))) (xStar s)) t := by
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · refine ⟨fun _ ↦ 0, isAlmostPiecewiseContinuousOn_const 0 _ _, fun t ht_mem ↦ ?_⟩
            have hle1 : P.t₁ - ((0 + 1 : ℕ) : ℝ) * P.Δ < t :=
              (le_max_right P.t₀ _).trans_lt ht_mem.1
            push_cast at hle1; simp [show t ∉ Icc P.t₀ (P.t₁ - P.Δ) from fun h ↦ by linarith [h.2]]
          · have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
            have hbm_le_del : b m ≤ P.t₁ - P.Δ := by rw [hbm_eq]; nlinarith
            have hshift_sub : ∀ t ∈ Icc (b (m + 1)) (b m), t + P.Δ ∈ Icc (b m) P.t₁ := fun t hm ↦ by
              have h1 : P.t₁ - ((m + 1 : ℕ) : ℝ) * P.Δ ≤ t := (le_max_right P.t₀ _).trans hm.1
              rw [hbm_eq]; push_cast at h1; exact ⟨by linarith, by linarith [hm.2, hbm_le_del]⟩
            have hp_shift_apc := isAlmostPiecewiseContinuousOn_of_pc
              (isPiecewiseContinuousOn_of_continuousOn
                ((uIcc_of_le (hb_le m) ▸ hp_pc1.continuousOn).comp
                  (continuous_id.add continuous_const).continuousOn hshift_sub))
            have hw_del_apc := ((isAlmostPiecewiseContinuousOn_of_pc hu_pc.comp_add_const).mono hblt
              (Icc_subset_Icc (by linarith [hb_ge (m + 1)]) hbm_le_del)).prodMk
              ((isAlmostPiecewiseContinuousOn_of_pc hu_pc).mono hblt hsub_step)
            have hx_shift : ContinuousOn (fun s ↦ xStar (s + P.Δ)) (Icc (b (m + 1)) (b m)) :=
              hx_cont.comp (continuous_id.add continuous_const).continuousOn
                fun s hs ↦ (Icc_subset_Icc_left (hb_ge m)) (hshift_sub s hs)
            have hmap_del : ∀ s ∈ Icc (b (m + 1)) (b m), s + P.Δ ∈ Icc P.t₀ P.t₁ ∧
                ‖xStar (s + P.Δ) - xStar (s + P.Δ)‖ < γ ∧
                ‖xStar s - P.delayedState xStar ((s + P.Δ) - P.Δ)‖ < γ := fun s hs ↦ by
              have hdel_s : P.delayedState xStar ((s + P.Δ) - P.Δ) = xStar s := by
                rw [add_sub_cancel_right]; exact P.delayedState_eq_of_ge hx₀ (hsub_step hs).1
              exact ⟨(Icc_subset_Icc_left (hb_ge m)) (hshift_sub s hs), by simp [hγ],
                by rw [hdel_s]; simp [hγ]⟩
            have hV : MapsTo (fun s ↦ (s + P.Δ, xStar (s + P.Δ), xStar s))
                (Icc (b (m + 1)) (b m))
                {z | z.1 ∈ Icc P.t₀ P.t₁ ∧ ‖z.2.1 - xStar z.1‖ < γ ∧
                  ‖z.2.2 - P.delayedState xStar (z.1 - P.Δ)‖ < γ} := hmap_del
            let reord : (ℝ × E × E) × (X × X) → ℝ × E × E × X × X :=
              fun r ↦ (r.1.1, r.1.2.1, r.1.2.2, r.2.1, r.2.2)
            have hrm : MapsTo reord
                ({z | z.1 ∈ Icc P.t₀ P.t₁ ∧ ‖z.2.1 - xStar z.1‖ < γ ∧
                  ‖z.2.2 - P.delayedState xStar (z.1 - P.Δ)‖ < γ} ×ˢ (univ : Set (X × X)))
                (P.lipTube xStar γ) := fun r hr ↦ P.mem_lipTube_iff.mpr ⟨hr.1.1, hr.1.2.1, hr.1.2.2⟩
            have hz_del : ContinuousOn (fun s ↦ (s + P.Δ, xStar (s + P.Δ), xStar s))
                (Icc (b (m + 1)) (b m)) :=
              (continuous_id.add continuous_const).continuousOn.prodMk
                (hx_shift.prodMk (hx_cont.mono hsub_step))
            refine ⟨_, (((isAlmostPiecewiseContinuousOn_comp_tube hz_del hV hw_del_apc
              (hφy_cont.comp (by fun_prop : Continuous reord).continuousOn hrm)).comp_continuous
              (continuous_neg.comp hadj_cont)).clm_apply hp_shift_apc).add
              ((isAlmostPiecewiseContinuousOn_comp_tube hz_del hV hw_del_apc
                (hfy_cont.comp (by fun_prop : Continuous reord).continuousOn hrm)).comp_continuous
                hdual_cont), fun t ht_mem ↦ ?_⟩
            have ht_ind : t ∈ Icc P.t₀ (P.t₁ - P.Δ) :=
              ⟨(hb_ge (m + 1)).trans ht_mem.1.le, ht_mem.2.le.trans hbm_le_del⟩
            rw [indicator_of_mem ht_ind]; exact (hgrad_y t ht_ind (p_m (t + P.Δ))).symm
        obtain ⟨a_del, ha_del_apc, ha_del_eq⟩ := ha_delay_ex
        obtain ⟨q_step, hq_pc1, hq_bm, ⟨F_q, hFq_sub, hFq_ode⟩, hq_uniq⟩ :=
          existsUnique_isPiecewiseC1On_linearODE_almost hblt.le (hA_apc.mono hblt hsub_step)
            ((ha_apc.mono hblt hsub_step).add ha_del_apc) (p_m (b m)) (right_mem_Icc.mpr hblt.le)
        let p_next : ℝ → E := fun t ↦ if t ≤ b m then q_step t else p_m t
        let F_next : Finset ℝ :=
          if b m ∈ Ioo (b (m + 1)) P.t₁ then insert (b m) (F_q ∪ F_m) else F_q ∪ F_m
        have hshift_gt_bm : ∀ {t : ℝ}, b (m + 1) < t → t ∈ Icc P.t₀ (P.t₁ - P.Δ) →
            b m < t + P.Δ := by
          intro t ht_gt ht_ind; rcases Nat.eq_zero_or_pos m with rfl | _
          · exfalso
            have h1 : P.t₁ - ((0 + 1 : ℕ) : ℝ) * P.Δ < t := (le_max_right P.t₀ _).trans_lt ht_gt
            push_cast at h1; linarith [ht_ind.2]
          · have h1 : P.t₁ - ((m + 1 : ℕ) : ℝ) * P.Δ < t := (le_max_right P.t₀ _).trans_lt ht_gt
            rw [hbm_eq]; push_cast at h1; linarith
        refine ⟨p_next, hq_pc1.if_le hp_pc1 hblt.le (hb_le m) hq_bm, ?_,
          ⟨F_next, ?_, fun t hm ↦ ?_⟩, fun r hr_pc1 hr_t₁ ⟨Fr, hFr⟩ ↦ ?_⟩
        · dsimp only [p_next]; rcases (hb_le m).eq_or_lt with hbm_t₁ | hbm_lt
          · rw [ite_eq_left hbm_t₁.ge, ← hbm_t₁, hq_bm, hbm_t₁, hp_t₁]
          · rw [ite_eq_right hbm_lt.not_ge, hp_t₁]
        · intro x hx; dsimp only [F_next] at hx; split_ifs at hx with hbm_in
          · rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hbm_in
            · exact (Finset.mem_union.mp hx').elim
                (fun h1 ↦ ⟨(hFq_sub h1).1, (hFq_sub h1).2.trans_le (hb_le m)⟩)
                (fun h2 ↦ ⟨hblt.trans (hFm_sub h2).1, (hFm_sub h2).2⟩)
          · exact (Finset.mem_union.mp hx).elim
              (fun h1 ↦ ⟨(hFq_sub h1).1, (hFq_sub h1).2.trans_le (hb_le m)⟩)
              (fun h2 ↦ ⟨hblt.trans (hFm_sub h2).1, (hFm_sub h2).2⟩)
        · have ht_ne_bm : t ≠ b m := fun h_eq ↦ hm.2 (by
            have hbm_in : b m ∈ Ioo (b (m + 1)) P.t₁ := h_eq ▸ hm.1
            simp [F_next, hbm_in, h_eq])
          rcases lt_or_gt_of_ne ht_ne_bm with hlt_bm | hgt_bm
          · have hderiv_q := hFq_ode t ⟨⟨hm.1.1, hlt_bm⟩, fun hq ↦
              hm.2 (by dsimp only [F_next]; split_ifs <;> simp [hq])⟩
            have hrhs_eq : A_main t (q_step t) + (a_main t + a_del t) =
                P.retardedAdjointRHS xStar uStar p_next t := by
              rw [← add_assoc, ← hgrad_x t (hsub_step ⟨hm.1.1.le, hlt_bm.le⟩) (q_step t),
                ha_del_eq t ⟨hm.1.1, hlt_bm⟩, ← sub_eq_add_neg,
                show q_step t = p_next t from (ite_eq_left hlt_bm.le).symm,
                RetardedControlProblem.retardedAdjointRHS_apply]
              congr 1; by_cases ht_ind : t ∈ Icc P.t₀ (P.t₁ - P.Δ)
              · simp [ht_ind, p_next, ite_eq_right (hshift_gt_bm hm.1.1 ht_ind).not_ge]
              · simp [ht_ind]
            rw [hrhs_eq] at hderiv_q
            exact hderiv_q.congr_of_eventuallyEq (by
              filter_upwards [Iio_mem_nhds hlt_bm] with u hu; exact ite_eq_left hu.le)
          · have hderiv_m := hFm_ode t ⟨⟨hgt_bm, hm.1.2⟩, fun hm' ↦
              hm.2 (by dsimp only [F_next]; split_ifs <;> simp [hm'])⟩
            have hrhs_eq : P.retardedAdjointRHS xStar uStar p_m t =
                P.retardedAdjointRHS xStar uStar p_next t := by
              simp only [RetardedControlProblem.retardedAdjointRHS_apply]
              have hp_eq_t : p_next t = p_m t := ite_eq_right hgt_bm.not_ge
              have hp_eq_s : p_next (t + P.Δ) = p_m (t + P.Δ) :=
                ite_eq_right (by linarith : ¬t + P.Δ ≤ b m)
              rw [hp_eq_t]; congr 1
              by_cases ht_ind : t ∈ Icc P.t₀ (P.t₁ - P.Δ)
              · simp [ht_ind, hp_eq_s]
              · simp [ht_ind]
            rw [hrhs_eq] at hderiv_m
            exact hderiv_m.congr_of_eventuallyEq (by
              filter_upwards [Ioi_mem_nhds hgt_bm] with u hu; exact ite_eq_right hu.not_ge)
        · have hr_bm_t₁ : EqOn r p_m (Icc (b m) P.t₁) :=
            hp_uniq r (hr_pc1.mono (by
              rw [uIcc_of_le (hb_le m), uIcc_of_le (hb_le (m + 1))]
              exact Icc_subset_Icc_left (hb_anti m)))
              hr_t₁ ⟨Fr, fun t hm ↦ hFr t ⟨⟨hblt.trans hm.1.1, hm.1.2⟩, hm.2⟩⟩
          have hr_q : EqOn r q_step (Icc (b (m + 1)) (b m)) := by
            refine hq_uniq r (hr_pc1.mono (by
              rw [uIcc_of_le hblt.le, uIcc_of_le (hb_le (m + 1))]
              exact Icc_subset_Icc_right (hb_le m)))
              (hr_bm_t₁ (left_mem_Icc.mpr (hb_le m))) ⟨Fr, fun t hm ↦ ?_⟩
            have hdr := hFr t ⟨⟨hm.1.1, hm.1.2.trans_le (hb_le m)⟩, hm.2⟩
            have hrhs_r : P.retardedAdjointRHS xStar uStar r t =
                A_main t (r t) + (a_main t + a_del t) := by
              rw [← add_assoc, ← hgrad_x t (hsub_step (Ioo_subset_Icc_self hm.1)) (r t),
                ha_del_eq t hm.1, ← sub_eq_add_neg, RetardedControlProblem.retardedAdjointRHS_apply]
              congr 1; by_cases ht_ind : t ∈ Icc P.t₀ (P.t₁ - P.Δ)
              · simp [ht_ind, hr_bm_t₁ ⟨(hshift_gt_bm hm.1.1 ht_ind).le, by linarith [ht_ind.2]⟩]
              · simp [ht_ind]
            rwa [hrhs_r] at hdr
          intro t hm; dsimp only [p_next]; by_cases hle_bm : t ≤ b m
          · rw [ite_eq_left hle_bm]; exact hr_q ⟨hm.1, hle_bm⟩
          · rw [ite_eq_right hle_bm]; exact hr_bm_t₁ ⟨le_of_not_ge hle_bm, hm.2⟩
  obtain ⟨M_steps, hM_steps⟩ := exists_nat_gt ((P.t₁ - P.t₀) / P.Δ)
  have hbM : b M_steps = P.t₀ := max_eq_left (by have := (div_lt_iff₀ hΔ).mp hM_steps; linarith)
  obtain ⟨p, hp_pc1, hp_t₁, ⟨F, hF_sub, hF_ode⟩, hp_uniq⟩ := hstep_ind M_steps
  rw [hbM] at hp_pc1 hF_sub hF_ode hp_uniq
  have hae : ∀ᵐ t ∂volume.restrict (Icc P.t₀ P.t₁),
      deriv p t = P.retardedAdjointRHS xStar uStar p t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hzero : volume ((F : Set ℝ) ∪ ({P.t₀, P.t₁} : Set ℝ)) = 0 :=
      (F.finite_toSet.union (Set.toFinite {P.t₀, P.t₁})).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hzero] with t ht_not ht_mem
    exact (hF_ode t ⟨⟨ht_mem.1.lt_of_ne' fun h ↦ ht_not (Or.inr (by simp [h])),
      ht_mem.2.lt_of_ne fun h ↦ ht_not (Or.inr (by simp [h]))⟩,
      fun h ↦ ht_not (Or.inl h)⟩).deriv
  exact ⟨p, hp_pc1, hp_t₁, ⟨F, hF_sub, hF_ode⟩, hae, hp_uniq⟩

end AdjointExistence

/-! ### Tube, Mean-Value, Needle-Average, and Slab Contraction Helpers -/

section VariationalHelpers

/-- Uniform boundedness and state-equicontinuity on `[t₀, t₁)` along a tube around `xStar` and
an almost piecewise-continuous control pair `w`. -/
theorem exists_bound_and_equicont_on_tube {E X F : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [TopologicalSpace X] [NormedAddCommGroup F]
    (P : RetardedControlProblem E X) {xStar : ℝ → E} {γ γ₀ : ℝ}
    (ht : P.t₀ < P.t₁) (hΔ : 0 < P.Δ) (hx : ContinuousOn xStar (Icc P.t₀ P.t₁))
    (hx₀ : xStar P.t₀ = P.x₀) (hγ : γ₀ < γ)
    {w : ℝ → X × X} (hw : IsAlmostPiecewiseContinuousOn w P.t₀ P.t₁)
    {Ψ : ℝ × E × E × X × X → F} (hΨ : ContinuousOn Ψ (P.lipTube xStar γ)) :
    (∃ B > 0, ∀ s ∈ Ico P.t₀ P.t₁, ∀ x y : E,
      ‖x - xStar s‖ ≤ γ₀ → ‖y - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
      ‖Ψ (s, x, y, (w s).1, (w s).2)‖ ≤ B) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ico P.t₀ P.t₁, ∀ x₁ y₁ x₂ y₂ : E,
      ‖x₁ - xStar s‖ ≤ γ₀ → ‖y₁ - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
      ‖x₂ - xStar s‖ ≤ γ₀ → ‖y₂ - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
      ‖x₁ - x₂‖ < δ → ‖y₁ - y₂‖ < δ →
      ‖Ψ (s, x₁, y₁, (w s).1, (w s).2) - Ψ (s, x₂, y₂, (w s).1, (w s).2)‖ < ε) := by
  classical
  obtain ⟨wRep, hwRep, heq_w⟩ := (isAlmostPiecewiseContinuousOn_iff _ _ _).mp hw
  obtain ⟨N, s, g, hs_mono, hs0, hslast, hg_cont, hg_eq, _⟩ :=
    hwRep.exists_continuousExtension_pieces ht
  have hs_sub : ∀ i : Fin (N + 1), Icc (s i.castSucc) (s i.succ) ⊆ Icc P.t₀ P.t₁ := fun i r hr ↦
    ⟨hs0 ▸ (hs_mono.monotone (Fin.zero_le _)).trans hr.1,
     hr.2.trans (hslast ▸ hs_mono.monotone (Fin.le_last _))⟩
  let yStar : ℝ → E := fun r ↦ P.delayedState xStar (r - P.Δ)
  have hy_cont := P.continuousOn_delayedState_sub hx hx₀ hΔ.le
  let D : Fin (N + 1) → Set (ℝ × (E × E)) :=
    fun i ↦ Icc (s i.castSucc) (s i.succ) ×ˢ Metric.closedBall (0 : E × E) γ₀
  have hD_comp : ∀ i, IsCompact (D i) := fun _ ↦ isCompact_Icc.prod (isCompact_closedBall 0 γ₀)
  let Θ : Fin (N + 1) → ℝ × (E × E) → ℝ × E × E × X × X :=
    fun i q ↦ (q.1, xStar q.1 + q.2.1, yStar q.1 + q.2.2, (g i q.1).1, (g i q.1).2)
  have hΘ_cont : ∀ i, ContinuousOn (Ψ ∘ Θ i) (D i) := fun i ↦ by
    have hgi : ContinuousOn (fun q : ℝ × (E × E) ↦ g i q.1) (D i) :=
      (hg_cont i).comp continuous_fst.continuousOn fun _ (hq : _ ∈ D i) ↦ hq.1
    have hxi : ContinuousOn (fun q : ℝ × (E × E) ↦ xStar q.1 + q.2.1) (D i) :=
      ((hx.mono (hs_sub i)).comp continuous_fst.continuousOn fun _ (hq : _ ∈ D i) ↦ hq.1).add
        continuous_snd.fst.continuousOn
    have hyi : ContinuousOn (fun q : ℝ × (E × E) ↦ yStar q.1 + q.2.2) (D i) :=
      ((hy_cont.mono (hs_sub i)).comp continuous_fst.continuousOn fun _ (hq : _ ∈ D i) ↦ hq.1).add
        continuous_snd.snd.continuousOn
    refine hΨ.comp (continuous_fst.continuousOn.prodMk
      (hxi.prodMk (hyi.prodMk (hgi.fst.prodMk hgi.snd)))) fun q hq ↦ ?_
    have hd : ‖q.2.1‖ ≤ γ₀ ∧ ‖q.2.2‖ ≤ γ₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] using hq.2
    exact (P.mem_lipTube_iff).mpr ⟨hs_sub i hq.1,
      by simpa [Θ] using hd.1.trans_lt hγ, by simpa [Θ, yStar] using hd.2.trans_lt hγ⟩
  have hfind : ∀ r ∈ Ico P.t₀ P.t₁, ∃ i : Fin (N + 1), r ∈ Ico (s i.castSucc) (s i.succ) := by
    intro r hr
    let S : Finset (Fin (N + 2)) := Finset.univ.filter fun j ↦ s j ≤ r
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0 ▸ hr.1⟩⟩
    set j := S.max' hS
    have hj : s j ≤ r := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hjlast : j ≠ Fin.last (N + 1) := fun h ↦ by rw [h, hslast] at hj; exact hj.not_gt hr.2
    refine ⟨j.castPred hjlast, by simpa only [Fin.castSucc_castPred] using hj, ?_⟩
    by_contra! hle
    have hlt_j : j < (j.castPred hjlast).succ := by
      simpa only [Fin.castSucc_castPred] using @Fin.castSucc_lt_succ (N + 1) (j.castPred hjlast)
    exact (S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)).not_gt hlt_j
  have hmem_ball : ∀ {r : ℝ} {x y : E}, ‖x - xStar r‖ ≤ γ₀ → ‖y - yStar r‖ ≤ γ₀ →
      (x - xStar r, y - yStar r) ∈ Metric.closedBall (0 : E × E) γ₀ := fun hx_le hy_le ↦ by
    simp [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, hx_le, hy_le]
  constructor
  · choose Bi hBi using fun i ↦
      ((hD_comp i).image_of_continuousOn (continuous_norm.comp_continuousOn (hΘ_cont i))).bddAbove
    let B := max 1 (Finset.univ.sup' Finset.univ_nonempty Bi)
    refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r hr x y hx_le hy_le ↦ ?_⟩
    obtain ⟨i, hi⟩ := hfind r hr
    have hw_eq : w r = g i r := (heq_w hr).trans (hg_eq i hi).symm
    have hval : ‖Ψ (r, x, y, (w r).1, (w r).2)‖ ≤ Bi i := by
      simpa [Θ, hw_eq] using hBi i ⟨(r, (x - xStar r, y - yStar r)),
        ⟨Ico_subset_Icc_self hi, hmem_ball hx_le hy_le⟩, rfl⟩
    exact hval.trans ((Finset.le_sup' Bi (Finset.mem_univ i)).trans (le_max_right _ _))
  · intro ε hε
    choose δi hδi0 hδi using fun i ↦ Metric.uniformContinuousOn_iff.mp
      ((hD_comp i).uniformContinuousOn_of_continuous (hΘ_cont i)) ε hε
    let δ := Finset.univ.inf' Finset.univ_nonempty δi
    refine ⟨δ, (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδi0 i,
      fun r hr x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hdx hdy ↦ ?_⟩
    obtain ⟨i, hi⟩ := hfind r hr
    have hw_eq : w r = g i r := (heq_w hr).trans (hg_eq i hi).symm
    have hdist_q : dist (r, (x₁ - xStar r, y₁ - yStar r))
        (r, (x₂ - xStar r, y₂ - yStar r)) < δi i := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Prod.dist_eq, max_lt_iff]
      have hle_i := Finset.inf'_le δi (Finset.mem_univ i)
      exact ⟨(by simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hdx :
          dist (x₁ - xStar r) (x₂ - xStar r) < δ).trans_le hle_i,
        (by simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hdy :
          dist (y₁ - yStar r) (y₂ - yStar r) < δ).trans_le hle_i⟩
    simpa [Θ, hw_eq, dist_eq_norm] using hδi i _ ⟨Ico_subset_Icc_self hi, hmem_ball hx₁ hy₁⟩
      _ ⟨Ico_subset_Icc_self hi, hmem_ball hx₂ hy₂⟩ hdist_q

/-- Points on the segment `[x₂, x₁]` satisfy `‖z - x₂‖ ≤ ‖x₁ - x₂‖`. -/
theorem norm_sub_le_of_mem_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₂ x₁ z : E} (hz : z ∈ segment ℝ x₂ x₁) : ‖z - x₂‖ ≤ ‖x₁ - x₂‖ := by
  rcases hz with ⟨a, b, _, hb, hab, rfl⟩
  have heq : a • x₂ + b • x₁ - x₂ = b • (x₁ - x₂) := by
    calc a • x₂ + b • x₁ - x₂ = a • x₂ + b • x₁ - (a + b) • x₂ := by rw [hab, one_smul]
      _ = b • (x₁ - x₂) := by rw [add_smul, smul_sub]; abel
  rw [heq, norm_smul, Real.norm_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- Mean value inequality on a segment when `‖fderiv ℝ g z‖ ≤ C`. -/
theorem norm_image_sub_le_of_segment {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {x₁ x₂ : E} {C : ℝ}
    (h : ∀ z ∈ segment ℝ x₂ x₁, DifferentiableAt ℝ g z ∧ ‖fderiv ℝ g z‖ ≤ C) :
    ‖g x₁ - g x₂‖ ≤ C * ‖x₁ - x₂‖ :=
  (convex_segment x₂ x₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (h z hz).1.hasFDerivAt.hasFDerivWithinAt) (fun z hz ↦ (h z hz).2)
    (left_mem_segment ℝ x₂ x₁) (right_mem_segment ℝ x₂ x₁)

/-- First-order remainder bound on a segment relative to a linear approximation `A`. -/
theorem norm_sub_fderiv_le_of_segment {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {A : E →L[ℝ] F} {x₁ x₂ : E} {ε : ℝ}
    (h : ∀ z ∈ segment ℝ x₂ x₁, DifferentiableAt ℝ g z ∧ ‖fderiv ℝ g z - A‖ ≤ ε) :
    ‖g x₁ - g x₂ - A (x₁ - x₂)‖ ≤ ε * ‖x₁ - x₂‖ := by
  have h1 := norm_image_sub_le_of_segment (g := fun z ↦ g z - A z) (x₁ := x₁) (x₂ := x₂) (C := ε)
    fun z hz ↦ by
      have hfd : HasFDerivAt (fun w ↦ g w - A w) (fderiv ℝ g z - A) z :=
        (h z hz).1.hasFDerivAt.sub A.hasFDerivAt
      exact ⟨hfd.differentiableAt, hfd.fderiv.symm ▸ (h z hz).2⟩
  have heq : g x₁ - A x₁ - (g x₂ - A x₂) = g x₁ - g x₂ - A (x₁ - x₂) := by rw [map_sub]; abel
  rwa [heq] at h1

/-- Left-moving needle-average convergence `lam⁻¹ • ∫ s in (c - lam)..c, g_lam lam s → v₀` along
`𝓝[>] 0`. -/
theorem tendsto_needle_avg_nhdsGT {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g_lam : ℝ → ℝ → F} {c : ℝ} {v₀ : F}
    (hint : ∃ δ₀ > 0, ∀ lam ∈ Ioo 0 δ₀, IntervalIntegrable (g_lam lam) volume (c - lam) c)
    (hlim : ∀ ε > 0, ∃ δ > 0, ∀ lam ∈ Ioo 0 δ, ∀ s ∈ Ico (c - lam) c, ‖g_lam lam s - v₀‖ ≤ ε) :
    Tendsto (fun lam : ℝ ↦ lam⁻¹ • ∫ s in (c - lam)..c, g_lam lam s) (𝓝[>] 0) (𝓝 v₀) := by
  obtain ⟨δ₀, hδ₀, hint₀⟩ := hint
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁, hbd⟩ := hlim (ε / 2) (half_pos hε)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun lam hlam_pos hlam_dist ↦ ?_⟩
  have h0 : 0 < lam := mem_Ioi.mp hlam_pos
  have hlt : lam < min δ₀ δ₁ := by simpa [Real.dist_eq, abs_of_pos h0] using hlam_dist
  have hconst : lam⁻¹ • ∫ _ in (c - lam)..c, v₀ = v₀ := by
    rw [intervalIntegral.integral_const, sub_sub_cancel, smul_smul,
      inv_mul_cancel₀ h0.ne', one_smul]
  have hdiff : (lam⁻¹ • ∫ s in (c - lam)..c, g_lam lam s) - v₀ =
      lam⁻¹ • ∫ s in (c - lam)..c, (g_lam lam s - v₀) := by
    conv_lhs => rw [← hconst]
    rw [← smul_sub, intervalIntegral.integral_sub
      (hint₀ lam ⟨h0, hlt.trans_le (min_le_left _ _)⟩) intervalIntegrable_const]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h0.le)]
  have hint_le : ‖∫ s in (c - lam)..c, (g_lam lam s - v₀)‖ ≤ ∫ _ in (c - lam)..c, (ε / 2) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ intervalIntegrable_const
    filter_upwards [show ∀ᵐ s ∂volume, s ≠ c by simp [ae_iff, measure_singleton]] with s hsc hs
    exact hbd lam ⟨h0, hlt.trans_le (min_le_right _ _)⟩ s ⟨hs.1.le, hs.2.lt_of_ne hsc⟩
  have hcalc : lam⁻¹ * ‖∫ s in (c - lam)..c, (g_lam lam s - v₀)‖ ≤ ε / 2 := by
    calc lam⁻¹ * ‖∫ s in (c - lam)..c, (g_lam lam s - v₀)‖
        ≤ lam⁻¹ * ∫ _ in (c - lam)..c, (ε / 2) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ε / 2 := by rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul]; field_simp
  linarith

/-- Banach contraction step on a short time slab `[c, d]` for the retarded state ODE with fixed
delayed input `y_in`. -/
theorem exists_slab_retarded_step {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace X] (P : RetardedControlProblem E X)
    {xStar : ℝ → E} {uStar : ℝ → X} {γ γ₀ L ρ c d B_err : ℝ}
    (hcd : c < d) (hsub : Icc c d ⊆ Icc P.t₀ P.t₁) (hγ₀ : 0 < γ₀) (hγ : γ₀ < γ)
    (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ γ₀) (hL : 0 < L) (hhL : (d - c) * L ≤ 1 / 2)
    (hx_cont : ContinuousOn xStar (Icc P.t₀ P.t₁))
    (href_int : ∀ t ∈ Icc c d, xStar t = xStar c +
      ∫ s in c..t, P.φ s (xStar s) (P.delayedState xStar (s - P.Δ))
        (uStar s) (P.delayedControl uStar (s - P.Δ)))
    (href_rhs_int : IntervalIntegrable (fun s ↦ P.φ s (xStar s) (P.delayedState xStar (s - P.Δ))
      (uStar s) (P.delayedControl uStar (s - P.Δ))) volume c d)
    (hφ_cont : ContinuousOn (fun q : ℝ × E × E × X × X ↦ P.φ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (P.lipTube xStar γ))
    {y_in : ℝ → E} (hy_cont : ContinuousOn y_in (Icc c d))
    (hy_bd : ∀ s ∈ Icc c d, ‖y_in s - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀)
    {w : ℝ → X × X} (hw_apc : IsAlmostPiecewiseContinuousOn w c d)
    (hlip_x : ∀ s ∈ Ico c d, ∀ x₁ x₂ : E, ‖x₁ - xStar s‖ ≤ γ₀ → ‖x₂ - xStar s‖ ≤ γ₀ →
      ‖P.φ s x₁ (y_in s) (w s).1 (w s).2 - P.φ s x₂ (y_in s) (w s).1 (w s).2‖ ≤ L * ‖x₁ - x₂‖)
    {z₀ : E} (hself : ‖z₀ - xStar c‖ + B_err ≤ ρ / 2)
    (herr_int : ∫ s in c..d, ‖P.φ s (xStar s) (y_in s) (w s).1 (w s).2 -
      P.φ s (xStar s) (P.delayedState xStar (s - P.Δ))
        (uStar s) (P.delayedControl uStar (s - P.Δ))‖ ≤ B_err) :
    ∃ x_step : ℝ → E, TauCeti.IsPiecewiseC1On x_step c d ∧ x_step c = z₀ ∧
      (∀ t ∈ Icc c d, ‖x_step t - xStar t‖ ≤ ρ) ∧
      (∀ t ∈ Icc c d, x_step t = z₀ + ∫ s in c..t, P.φ s (x_step s) (y_in s) (w s).1 (w s).2) ∧
      (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo c d ∧ ∀ s ∈ Ioo c d \ (F : Set ℝ),
        HasDerivAt x_step (P.φ s (x_step s) (y_in s) (w s).1 (w s).2) s) := by
  classical
  let V_tube : Set (ℝ × E × E) := {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - xStar q.1‖ < γ ∧
    ‖q.2.2 - P.delayedState xStar (q.1 - P.Δ)‖ < γ}
  let reord : (ℝ × E × E) × (X × X) → ℝ × E × E × X × X :=
    fun r ↦ (r.1.1, r.1.2.1, r.1.2.2, r.2.1, r.2.2)
  have hreord_cont : Continuous reord := by fun_prop
  have hreord_maps : MapsTo reord (V_tube ×ˢ (univ : Set (X × X))) (P.lipTube xStar γ) :=
    fun r hr ↦ (P.mem_lipTube_iff).mpr ⟨hr.1.1, hr.1.2.1, hr.1.2.2⟩
  have hrhs_apc : ∀ {z : ℝ → E}, ContinuousOn z (Icc c d) →
      (∀ s ∈ Icc c d, ‖z s - xStar s‖ ≤ γ₀) →
      IsAlmostPiecewiseContinuousOn (fun s ↦ P.φ s (z s) (y_in s) (w s).1 (w s).2) c d :=
    fun hz hz_bd ↦ isAlmostPiecewiseContinuousOn_comp_tube (V := V_tube)
      (continuousOn_id.prodMk (hz.prodMk hy_cont))
      (fun s hs ↦ ⟨hsub hs, (hz_bd s hs).trans_lt hγ, (hy_bd s hs).trans_lt hγ⟩)
      hw_apc (hφ_cont.comp hreord_cont.continuousOn hreord_maps)
  have hsub_u : ∀ {u : ℝ}, u ∈ Icc c d → uIcc c u ⊆ uIcc c d := fun hu ↦ by
    rw [uIcc_of_le hu.1, uIcc_of_le hcd.le]; exact Icc_subset_Icc_right hu.2
  let S_ball : Set C(Icc c d, E) := {z | ∀ t : Icc c d, ‖z t - xStar t.1‖ ≤ ρ}
  have hS_closed : IsClosed S_ball := by
    rw [show S_ball = ⋂ t : Icc c d, {z : C(Icc c d, E) | ‖z t - xStar t.1‖ ≤ ρ} by
      ext z; simp [S_ball]]
    refine isClosed_iInter fun t ↦ isClosed_le ((LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
      simpa using ContinuousMap.dist_apply_le_dist (f := f) (g := g) t).continuous.sub
      continuous_const).norm continuous_const
  let _ : CompleteSpace S_ball := hS_closed.completeSpace_coe
  let _ : Nonempty S_ball := ⟨⟨⟨fun t ↦ xStar t.1,
    continuousOn_iff_continuous_domRestrict.mp (hx_cont.mono hsub)⟩,
    fun t ↦ show ‖xStar t.1 - xStar t.1‖ ≤ ρ by simpa using hρ0⟩⟩
  have h_ext_cont : ∀ z : C(Icc c d, E), ContinuousOn (Set.IccExtend hcd.le z) (Icc c d) :=
    fun z ↦ z.continuous.comp_continuousOn continuous_projIcc.continuousOn
  have h_ext_bd : ∀ z : S_ball, ∀ s ∈ Icc c d, ‖Set.IccExtend hcd.le z.1 s - xStar s‖ ≤ ρ :=
    fun z s hs ↦ by rw [Set.IccExtend_of_mem hcd.le z.1 hs]; exact z.2 ⟨s, hs⟩
  let g_xStar : ℝ → E := fun s ↦ P.φ s (xStar s) (y_in s) (w s).1 (w s).2
  have hgx_int : IntervalIntegrable g_xStar volume c d :=
    (hrhs_apc (hx_cont.mono hsub) fun s _ ↦ by simp [hγ₀.le]).intervalIntegrable hcd.le
  let T_raw : S_ball → C(Icc c d, E) := fun z ↦
    let gz : ℝ → E := fun s ↦ P.φ s (Set.IccExtend hcd.le z.1 s) (y_in s) (w s).1 (w s).2
    have hgz_int :=
      (hrhs_apc (h_ext_cont z.1) fun s hs ↦
        (h_ext_bd z s hs).trans hρ_le).intervalIntegrable hcd.le
    have hprim : ContinuousOn (fun u ↦ z₀ + ∫ s in c..u, gz s) (Icc c d) :=
      continuousOn_const.add (uIcc_of_le hcd.le ▸ intervalIntegral.continuousOn_primitive_interval'
        hgz_int (uIcc_of_le hcd.le ▸ left_mem_Icc.mpr hcd.le))
    ⟨fun t ↦ z₀ + ∫ s in c..t.1, gz s, continuousOn_iff_continuous_domRestrict.mp hprim⟩
  have hT_mem : ∀ z : S_ball, T_raw z ∈ S_ball := by
    intro z t
    let gz : ℝ → E := fun s ↦ P.φ s (Set.IccExtend hcd.le z.1 s) (y_in s) (w s).1 (w s).2
    let gref : ℝ → E := fun s ↦ P.φ s (xStar s) (P.delayedState xStar (s - P.Δ))
      (uStar s) (P.delayedControl uStar (s - P.Δ))
    have hgz_t := ((hrhs_apc (h_ext_cont z.1) fun s hs ↦
      (h_ext_bd z s hs).trans hρ_le).intervalIntegrable hcd.le).mono_set (hsub_u t.2)
    have hdecomp : T_raw z t - xStar t.1 = (z₀ - xStar c) +
        (∫ s in c..t.1, (gz s - g_xStar s)) + (∫ s in c..t.1, (g_xStar s - gref s)) := by
      change (z₀ + ∫ s in c..t.1, gz s) - xStar t.1 = _
      rw [href_int t.1 t.2, show (∫ s in c..t.1, P.φ s (xStar s) (P.delayedState xStar (s - P.Δ))
          (uStar s) (P.delayedControl uStar (s - P.Δ))) = ∫ s in c..t.1, gref s from rfl,
        intervalIntegral.integral_sub hgz_t (hgx_int.mono_set (hsub_u t.2)),
        intervalIntegral.integral_sub (hgx_int.mono_set (hsub_u t.2))
          (href_rhs_int.mono_set (hsub_u t.2))]
      abel
    have h1 : ‖∫ s in c..t.1, (gz s - g_xStar s)‖ ≤ (1 / 2) * ρ := by
      have hle1 : ‖∫ s in c..t.1, (gz s - g_xStar s)‖ ≤ ∫ _ in c..t.1, (L * ρ) := by
        refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 ?_ intervalIntegrable_const
        filter_upwards [show ∀ᵐ s ∂volume, s ≠ d by simp [ae_iff, measure_singleton]] with s hsd hs
        have hs_cd : s ∈ Icc c d := ⟨hs.1.le, hs.2.trans t.2.2⟩
        exact (hlip_x s ⟨hs_cd.1, hs_cd.2.lt_of_ne hsd⟩ _ _ ((h_ext_bd z s hs_cd).trans hρ_le)
          (by simp [hγ₀.le])).trans (mul_le_mul_of_nonneg_left (h_ext_bd z s hs_cd) hL.le)
      calc ‖∫ s in c..t.1, (gz s - g_xStar s)‖ ≤ ∫ _ in c..t.1, (L * ρ) := hle1
        _ = ((t.1 - c) * L) * ρ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_assoc]
        _ ≤ ((d - c) * L) * ρ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (sub_le_sub_right t.2.2 c) hL.le) hρ0
        _ ≤ (1 / 2) * ρ := mul_le_mul_of_nonneg_right hhL hρ0
    have h2 : ‖∫ s in c..t.1, (g_xStar s - gref s)‖ ≤ B_err :=
      (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans
        ((intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hgx_int.sub href_rhs_int).norm).trans herr_int)
    have htri : ‖T_raw z t - xStar t.1‖ ≤ ‖z₀ - xStar c‖ +
        ‖∫ s in c..t.1, (gz s - g_xStar s)‖ + ‖∫ s in c..t.1, (g_xStar s - gref s)‖ := by
      rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  let T : S_ball → S_ball := fun z ↦ ⟨T_raw z, hT_mem z⟩
  let K_half : NNReal := ⟨1 / 2, by norm_num⟩
  have hT_contr : ContractingWith K_half T := by
    refine ⟨Subtype.mk_lt_mk.mpr (by norm_num), LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    change dist (T_raw z₁) (T_raw z₂) ≤ (1 / 2 : ℝ) * dist z₁.1 z₂.1
    refine (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ ?_
    let g₁ : ℝ → E := fun s ↦ P.φ s (Set.IccExtend hcd.le z₁.1 s) (y_in s) (w s).1 (w s).2
    let g₂ : ℝ → E := fun s ↦ P.φ s (Set.IccExtend hcd.le z₂.1 s) (y_in s) (w s).1 (w s).2
    have hg₁_t := ((hrhs_apc (h_ext_cont z₁.1) fun s hs ↦
      (h_ext_bd z₁ s hs).trans hρ_le).intervalIntegrable hcd.le).mono_set (hsub_u t.2)
    have hg₂_t := ((hrhs_apc (h_ext_cont z₂.1) fun s hs ↦
      (h_ext_bd z₂ s hs).trans hρ_le).intervalIntegrable hcd.le).mono_set (hsub_u t.2)
    rw [dist_eq_norm, show T_raw z₁ t - T_raw z₂ t = ∫ s in c..t.1, (g₁ s - g₂ s) by
      change (z₀ + ∫ s in c..t.1, g₁ s) - (z₀ + ∫ s in c..t.1, g₂ s) = _
      rw [add_sub_add_left_eq_sub, intervalIntegral.integral_sub hg₁_t hg₂_t]]
    have hle : ‖∫ s in c..t.1, (g₁ s - g₂ s)‖ ≤ ∫ _ in c..t.1, (L * dist z₁.1 z₂.1) := by
      refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 ?_ intervalIntegrable_const
      filter_upwards [show ∀ᵐ s ∂volume, s ≠ d by simp [ae_iff, measure_singleton]] with s hsd hs
      have hs_cd : s ∈ Icc c d := ⟨hs.1.le, hs.2.trans t.2.2⟩
      have hd_le : ‖Set.IccExtend hcd.le z₁.1 s - Set.IccExtend hcd.le z₂.1 s‖ ≤
          dist z₁.1 z₂.1 := by
        rw [Set.IccExtend_of_mem hcd.le z₁.1 hs_cd, Set.IccExtend_of_mem hcd.le z₂.1 hs_cd,
          ← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist (f := z₁.1) (g := z₂.1) ⟨s, hs_cd⟩
      exact (hlip_x s ⟨hs_cd.1, hs_cd.2.lt_of_ne hsd⟩ _ _ ((h_ext_bd z₁ s hs_cd).trans hρ_le)
        ((h_ext_bd z₂ s hs_cd).trans hρ_le)).trans (mul_le_mul_of_nonneg_left hd_le hL.le)
    calc ‖∫ s in c..t.1, (g₁ s - g₂ s)‖ ≤ ∫ _ in c..t.1, (L * dist z₁.1 z₂.1) := hle
      _ = ((t.1 - c) * L) * dist z₁.1 z₂.1 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_assoc]
      _ ≤ ((d - c) * L) * dist z₁.1 z₂.1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sub_le_sub_right t.2.2 c) hL.le) dist_nonneg
      _ ≤ (1 / 2 : ℝ) * dist z₁.1 z₂.1 := mul_le_mul_of_nonneg_right hhL dist_nonneg
  let z_fix : S_ball := ContractingWith.fixedPoint T hT_contr
  have hz_fix_eq : T_raw z_fix = z_fix.1 := congrArg Subtype.val hT_contr.fixedPoint_isFixedPt.eq
  let x_step : ℝ → E := Set.IccExtend hcd.le z_fix.1
  have hx_int : ∀ t ∈ Icc c d, x_step t = z₀ +
      ∫ s in c..t, P.φ s (x_step s) (y_in s) (w s).1 (w s).2 := fun t ht_mem ↦ by
    have hval := DFunLike.congr_fun hz_fix_eq ⟨t, ht_mem⟩
    rw [show x_step t = z_fix.1 ⟨t, ht_mem⟩ from Set.IccExtend_of_mem hcd.le z_fix.1 ht_mem,
      ← hval]
    rfl
  have hx_bd : ∀ t ∈ Icc c d, ‖x_step t - xStar t‖ ≤ ρ := h_ext_bd z_fix
  obtain ⟨gRep, hgRep, heq_g⟩ :=
    (isAlmostPiecewiseContinuousOn_iff _ _ _).mp
      (hrhs_apc (h_ext_cont z_fix.1) fun s hs ↦ (hx_bd s hs).trans hρ_le)
  have hx_eq_rep : EqOn x_step (fun u ↦ z₀ + ∫ s in c..u, gRep s) (Icc c d) := fun t ht_mem ↦ by
    rw [hx_int t ht_mem]; refine congrArg (z₀ + ·) (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [show ∀ᵐ s ∂volume, s ≠ d by simp [ae_iff, measure_singleton]] with s hsd hs
    rw [uIoc_of_le ht_mem.1] at hs; exact heq_g ⟨hs.1.le, (hs.2.trans ht_mem.2).lt_of_ne hsd⟩
  have hpc1 : TauCeti.IsPiecewiseC1On x_step c d :=
    ((TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const).add
      (intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hgRep hcd.le)).congr
      (uIcc_of_le hcd.le ▸ hx_eq_rep)
  obtain ⟨S_g, hSg_sub, hSg_cont, hSg_jump⟩ := hgRep
  have hgRep_pc : IsPiecewiseContinuousOn gRep c d := ⟨S_g, hSg_sub, hSg_cont, hSg_jump⟩
  refine ⟨x_step, hpc1, by simpa using hx_int c (left_mem_Icc.mpr hcd.le), hx_bd, hx_int,
    ⟨S_g, hSg_sub, fun s hs ↦ ?_⟩⟩
  have h_ftc : HasDerivAt (fun u ↦ z₀ + ∫ r in c..u, gRep r) (gRep s) s :=
    (intervalIntegral.integral_hasDerivAt_right
      ((hgRep_pc.intervalIntegrable hcd.le).mono_set (hsub_u (Ioo_subset_Icc_self hs.1)))
      ⟨Icc c d, Icc_mem_nhds hs.1.1 hs.1.2, hgRep_pc.aestronglyMeasurable⟩
      ((hSg_cont s ⟨Ioo_subset_Icc_self hs.1, hs.2⟩).continuousAt
        (Icc_mem_nhds hs.1.1 hs.1.2))).const_add z₀
  rw [show gRep s = P.φ s (x_step s) (y_in s) (w s).1 (w s).2 from
    (heq_g ⟨hs.1.1.le, hs.1.2⟩).symm] at h_ftc
  exact h_ftc.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hs.1.1 hs.1.2] with u hu; exact hx_eq_rep (Ioo_subset_Icc_self hu))

/-- Continuity of a piecewise-continuous function at any interior point outside its finite jump
set `hg.choose`. -/
theorem IsPiecewiseContinuousOn.continuousAt_compl {F : Type*} [TopologicalSpace F]
    {g : ℝ → F} {a b s : ℝ} (hg : IsPiecewiseContinuousOn g a b) (hs : s ∈ Ioo a b)
    (hnot : s ∉ hg.choose) : ContinuousAt g s :=
  (hg.choose_spec.2.1 s ⟨Ioo_subset_Icc_self hs, hnot⟩).continuousAt (Icc_mem_nhds hs.1 hs.2)

end VariationalHelpers

end Papers.arxiv_2503_07134
