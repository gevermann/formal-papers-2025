module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Proximal aiming in weak
   KAM theory with nonsmooth Lagrangian", arXiv:2506.21373, https://arxiv.org/abs/2506.21373v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21373.Feedback
public import Papers.arxiv_2506_21373.LowerBound

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Viscosity Solution Existence and Nonsmooth Weak KAM Theorem

This module formalizes Lions–Papanicolaou–Varadhan existence of periodic Hamilton–Jacobi viscosity
solutions, uniqueness of the Mañé critical value, the nonsmooth weak KAM theorem for the forward
Lax–Oleinik semigroup and proximal aiming feedback trajectories, long-time averaged action
convergence, and a non-degenerate nonsmooth model Lagrangian witness on `UnitAddTorus (Fin d)`,
under standard Lean axioms:

- **Forward Lax–Oleinik semigroup**: totalization-free `EReal` value `laxOleinikEReal` and real
  value `laxOleinik`, finiteness for bounded-below potentials under continuous superlinear
  Lagrangians, and exact reduction to integrable controlled processes.
- **Nonsmooth weak KAM theorem**: fixed-point identity `laxOleinik L r φ = fun y ↦ φ y - r * H_bar`
  for any viscosity solution `(φ, H_bar)` and mesh-refinement upper bound `feedback_limsup_le` (in
  both `EReal` and `ℝ`) along Krasovskii–Subbotin proximal aiming trajectories.
- **Long-time averaged action asymptotics**: minimal averaged action `minimalAvgActionEReal` and
  `minimalAvgAction`, convergence `Tendsto (fun r ↦ minimalAvgAction L r y) atTop (𝓝 (-H_bar))`,
  iterated upper-limit bound `limsup_atTop_feedback_avg_action_le` for proximal aiming strategies,
  and finite-horizon trajectory selection corollaries.
- **Mañé critical value uniqueness and viscosity existence**: `IsManeCriticalValue`, comparison
  `le_of_isSubsolution_isSupersolution`, uniqueness `eq_of_isViscositySolution`, periodic Perron
  and vanishing-discount existence `exists_periodicViscosityCellSolution_of_coercive` and
  `exists_isViscositySolution`, and unique existence `exists_unique_isManeCriticalValue`.
- **Nonsmooth model Lagrangian witness**: `nonsmoothModelLagrangian` on `UnitAddTorus (Fin d)`
  (`[NeZero d]`), jointly continuous, superlinear, non-differentiable in both velocity and
  configuration, and admitting a non-constant Lipschitz viscosity solution at critical value `0`.

## Main declarations

- `laxOleinikEReal`, `laxOleinik`, `coe_laxOleinik_eq_laxOleinikEReal`,
  `laxOleinik_eq_sInf_integrableOn`
- `laxOleinik_eq_sub_mul`, `feedback_limsup_le`, `feedback_limsup_real_le`, `weak_kam_nonsmooth`
- `minimalAvgActionEReal`, `minimalAvgAction`, `tendsto_minimalAvgAction`,
  `limsup_atTop_feedback_avg_action_le`
- `IsManeCriticalValue`, `eq_of_isViscositySolution`,
  `exists_periodicViscosityCellSolution_of_coercive`, `exists_isViscositySolution`,
  `exists_unique_isManeCriticalValue`
- `nonsmoothModelLagrangian`, `nonsmoothModelLagrangian_joint_witness`

## Source correspondence

From `th49_aiming_weak_KAM_en_ba.tex`:
- `\label{notation:cond:H_coercitivity}` (lines 90–93): `IsManeCriticalValue`,
  `le_of_isSubsolution_isSupersolution`, `eq_of_isViscositySolution`,
  `exists_periodicViscosityCellSolution_of_coercive`, `exists_isViscositySolution`,
  `exists_unique_isManeCriticalValue`
- `\label{sect:weak_KAM}` (lines 430–434): `laxOleinikEReal`, `laxOleinik`,
  `coe_laxOleinik_eq_laxOleinikEReal`, `laxOleinik_eq_sInf_integrableOn`
- `\label{weak:th:main}`: `laxOleinikEReal_eq_sub_mul`, `laxOleinik_eq_sub_mul`,
  `feedback_limsup_le`, `feedback_limsup_real_le`, `weak_kam_nonsmooth`
- `\label{weak:corollary:averaged}`: `minimalAvgActionEReal`, `minimalAvgAction`,
  `tendsto_minimalAvgAction`, `limsup_atTop_feedback_avg_action_le`,
  `exists_min_pt_feedback_avg_action_le`, `exists_feedback_avg_action_le_supNorm`,
  `exists_horizon_feedback_avg_action_le`

## Formalization notes

- In `\label{weak:corollary:averaged}` (`arXiv:2506.21373v2`, line 451), the outer operation as
  `r \to +\infty` is printed as `\lim_{r \to +\infty}` rather than `\limsup_{r \to +\infty}`; for a
  fixed parameter `\varkappa > 0`, dividing `\label{weak:th:main}` by `r` bounds the upper limit as
  `r \to +\infty` (`Filter.limsup ... atTop` in `limsup_atTop_feedback_avg_action_le`), whereas the
  limit as `r \to +\infty` need not exist (see `exists_feedback_avg_action_not_tendsto`).
-/

@[expose] public section

namespace Papers.arxiv_2506_21373

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

private local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### Forward Lax–Oleinik semigroup on `UnitAddTorus (Fin d)` -/

section LaxOleinikSemigroup

variable {d : ℕ}

/-- Extended-real forward Lax–Oleinik semigroup
`T⁺_r φ(y) = inf_{(x, v)} (φ(x(r)) + ∫_0^r L(x(t), v(t)) dt)` over admissible controlled processes
starting at `x(0) = y`. -/
noncomputable def laxOleinikEReal
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d)) : EReal :=
  sInf {a : EReal | ∃ x v, IsControlledProcess r x v ∧ x 0 = y ∧
    a = (φ (x r) : EReal) + curveActionEReal L r x v}

lemma laxOleinikEReal_def (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) :
    laxOleinikEReal L r φ = fun y ↦ sInf {a : EReal | ∃ x v, IsControlledProcess r x v ∧
      x 0 = y ∧ a = (φ (x r) : EReal) + curveActionEReal L r x v} := rfl

@[simp, grind =]
lemma laxOleinikEReal_apply (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d)) :
    laxOleinikEReal L r φ y = sInf {a : EReal | ∃ x v, IsControlledProcess r x v ∧ x 0 = y ∧
      a = (φ (x r) : EReal) + curveActionEReal L r x v} := rfl

/-- Real-valued forward Lax–Oleinik semigroup `T⁺_r φ(y)` obtained from `laxOleinikEReal`. -/
noncomputable def laxOleinik
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d)) : ℝ :=
  (laxOleinikEReal L r φ y).toReal

lemma laxOleinik_def (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) :
    laxOleinik L r φ = fun y ↦ (laxOleinikEReal L r φ y).toReal := rfl

@[simp, grind =]
lemma laxOleinik_apply (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d)) :
    laxOleinik L r φ y = (laxOleinikEReal L r φ y).toReal := rfl

private lemma isControlledProcess_const (r : ℝ) (y : UnitAddTorus (Fin d)) :
    IsControlledProcess r (fun _ ↦ y) (fun _ ↦ 0) :=
  isControlledProcess_iff.mpr ⟨integrableOn_zero, continuousOn_const, fun _ _ ↦ by simp⟩

private lemma laxOleinikEReal_le_const_zero
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (φ : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d)) :
    laxOleinikEReal L r φ y ≤ ((φ y + r * L (y, 0) : ℝ) : EReal) := by
  rw [laxOleinikEReal_apply]; apply sInf_le
  refine ⟨fun _ ↦ y, fun _ ↦ 0, isControlledProcess_const r y, rfl, ?_⟩
  rw [curveActionEReal_eq_intervalIntegral hr (integrableOn_const (hs := measure_Icc_lt_top.ne)),
    ← EReal.coe_add]
  congr 1; simp [intervalIntegral.integral_const, smul_eq_mul]

/-- Pointwise upper bound `laxOleinikEReal L r φ (x 0) ≤ φ (x r) + curveActionEReal L r x v` along
any admissible controlled process. -/
theorem laxOleinikEReal_le_of_isControlledProcess
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) {x : ℝ → UnitAddTorus (Fin d)}
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hproc : IsControlledProcess r x v) :
    laxOleinikEReal L r φ (x 0) ≤ (φ (x r) : EReal) + curveActionEReal L r x v := by
  rw [laxOleinikEReal_apply]; exact sInf_le ⟨x, v, hproc, rfl, rfl⟩

private lemma lower_bound_integral_on {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {r m_L : ℝ} {x : ℝ → UnitAddTorus (Fin d)} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hr : 0 ≤ r) (hm_L : ∀ z u, m_L ≤ L (z, u))
    (hint : IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume) :
    m_L * r ≤ ∫ t in (0 : ℝ)..r, L (x t, v t) := by
  have hL_ivl : IntervalIntegrable (fun t ↦ L (x t, v t)) volume 0 r :=
    intervalIntegrable_iff.mpr (by rw [uIoc_of_le hr]; exact hint.mono_set Ioc_subset_Icc_self)
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm r m_L] using
    intervalIntegral.integral_mono_on hr intervalIntegrable_const hL_ivl
      (fun t _ ↦ hm_L (x t) (v t))

/-- When `L` is continuous and superlinear, `φ` is bounded below, and `0 ≤ r`, the extended-real
value `laxOleinikEReal L r φ y` is finite and equals `(laxOleinik L r φ y : EReal)`. -/
theorem coe_laxOleinik_eq_laxOleinikEReal
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {r : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ_bdd : BddBelow (Set.range φ)) (hr : 0 ≤ r) (y : UnitAddTorus (Fin d)) :
    ((laxOleinik L r φ y : ℝ) : EReal) = laxOleinikEReal L r φ y := by
  rw [laxOleinik_apply]
  have hne_top : laxOleinikEReal L r φ y ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (laxOleinikEReal_le_const_zero L hr φ y)
  obtain ⟨m_φ, hm_φ⟩ := hφ_bdd
  obtain ⟨m_L, _, hm_L⟩ := hL_sup.exists_lower_bound hL_cont
  have hlow : ((m_φ + m_L * r : ℝ) : EReal) ≤ laxOleinikEReal L r φ y := by
    rw [laxOleinikEReal_apply]; refine le_sInf ?_
    rintro _ ⟨x, v, hproc, -, rfl⟩
    by_cases hint : IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume
    · rw [curveActionEReal_eq_intervalIntegral hr hint, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [hm_φ ⟨x r, rfl⟩, lower_bound_integral_on hr hm_L hint]
    · rw [curveActionEReal_eq_top_of_not_integrableOn hL_cont ⟨m_L, fun z ↦ hm_L z.1 z.2⟩ hproc
          hint, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  exact EReal.coe_toReal hne_top (ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hlow))

/-- Under continuity and superlinearity of `L` and boundedness below of `φ`, `laxOleinik L r φ y`
coincides for `0 ≤ r` with the real infimum over controlled processes with integrable action. -/
theorem laxOleinik_eq_sInf_integrableOn
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {r : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ_bdd : BddBelow (Set.range φ)) (hr : 0 ≤ r) (y : UnitAddTorus (Fin d)) :
    laxOleinik L r φ y = sInf {b : ℝ | ∃ x v, IsControlledProcess r x v ∧ x 0 = y ∧
      IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume ∧
      b = φ (x r) + ∫ t in (0 : ℝ)..r, L (x t, v t)} := by
  set S : Set ℝ := {b : ℝ | ∃ x v, IsControlledProcess r x v ∧ x 0 = y ∧
    IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume ∧
    b = φ (x r) + ∫ t in (0 : ℝ)..r, L (x t, v t)}
  have hS_ne : S.Nonempty := ⟨φ y + ∫ _t in (0 : ℝ)..r, L (y, 0), fun _ ↦ y, fun _ ↦ 0,
    isControlledProcess_const r y, rfl, integrableOn_const (hs := measure_Icc_lt_top.ne), rfl⟩
  obtain ⟨m_φ, hm_φ⟩ := hφ_bdd
  obtain ⟨m_L, _, hm_L⟩ := hL_sup.exists_lower_bound hL_cont
  have hS_bdd : BddBelow S := ⟨m_φ + m_L * r, by
    rintro _ ⟨x, v, -, -, hint, rfl⟩
    linarith [hm_φ ⟨x r, rfl⟩, lower_bound_integral_on hr hm_L hint]⟩
  have hcoe := coe_laxOleinik_eq_laxOleinikEReal hL_cont hL_sup ⟨m_φ, hm_φ⟩ hr y
  apply le_antisymm
  · refine le_csInf hS_ne ?_; rintro _ ⟨x, v, hproc, rfl, hint, rfl⟩
    rw [← EReal.coe_le_coe_iff, hcoe, EReal.coe_add, ← curveActionEReal_eq_intervalIntegral hr hint]
    exact laxOleinikEReal_le_of_isControlledProcess L r φ hproc
  · rw [← EReal.coe_le_coe_iff, hcoe, laxOleinikEReal_apply]; refine le_sInf ?_
    rintro _ ⟨x, v, hproc, hy0, rfl⟩
    by_cases hint : IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume
    · rw [curveActionEReal_eq_intervalIntegral hr hint, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact csInf_le hS_bdd ⟨x, v, hproc, hy0, hint, rfl⟩
    · rw [curveActionEReal_eq_top_of_not_integrableOn hL_cont ⟨m_L, fun z ↦ hm_L z.1 z.2⟩ hproc
          hint, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- At horizon `r = 0`, `laxOleinik L 0 φ = φ` for any continuous superlinear Lagrangian `L` and
bounded-below `φ`. -/
theorem laxOleinik_zero
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ_bdd : BddBelow (Set.range φ)) : laxOleinik L 0 φ = φ := by
  ext y; rw [laxOleinik_eq_sInf_integrableOn hL_cont hL_sup hφ_bdd le_rfl y]
  have hmem : φ y ∈ {b : ℝ | ∃ x v, IsControlledProcess 0 x v ∧ x 0 = y ∧
      IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 0) volume ∧
      b = φ (x 0) + ∫ t in (0 : ℝ)..0, L (x t, v t)} :=
    ⟨fun _ ↦ y, fun _ ↦ 0, isControlledProcess_const 0 y, rfl,
      integrableOn_const (hs := measure_Icc_lt_top.ne), by simp⟩
  exact le_antisymm
    (csInf_le ⟨φ y, by rintro _ ⟨_, _, _, rfl, _, rfl⟩; simp⟩ hmem)
    (le_csInf ⟨φ y, hmem⟩ (by rintro _ ⟨_, _, _, rfl, _, rfl⟩; simp))

end LaxOleinikSemigroup

/-! ### Nonsmooth weak KAM theorem and proximal aiming near-optimality -/

section WeakKAMTheorem

variable {d : ℕ}

/-- Extended-real Lax–Oleinik fixed-point identity for a viscosity solution `(φ, H_bar)` on
`UnitAddTorus (Fin d)` for `0 < r`. -/
theorem laxOleinikEReal_eq_sub_mul
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar r : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsol : IsViscositySolution L φ H_bar) (hr : 0 < r) (y : UnitAddTorus (Fin d)) :
    laxOleinikEReal L r φ y = ((φ y - r * H_bar : ℝ) : EReal) := by
  obtain ⟨hφ_cont, hsub, hsuper⟩ := isViscositySolution_iff.mp hsol
  obtain ⟨K, _, hφ_lip⟩ := exists_isTorusLipschitz_of_isSubsolution hL_cont hL_sup hφ_cont hsub
  have hcoe :=
    coe_laxOleinik_eq_laxOleinikEReal hL_cont hL_sup (isCompact_range hφ_cont).bddBelow hr.le y
  rw [← hcoe, EReal.coe_eq_coe_iff]; apply le_antisymm
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set ε : ℝ := η / (r + 1)
    obtain ⟨κ₀, hκ₀, δ, hδ_pos, hup⟩ := feedback_upper_estimate_ereal hL_cont hL_sup hφ_lip hsuper
      (div_pos hη (by positivity) : 0 < ε)
    obtain ⟨Δ, hΔ⟩ := exists_timePartition_fineness_le hr (hδ_pos κ₀ ⟨hκ₀, le_rfl⟩)
    have hproc := isControlledProcess_feedback L φ y κ₀ hr Δ
    have hy0 := feedbackTrajectory_zero L φ y κ₀ r Δ
    have hle : ((laxOleinik L r φ y : ℝ) : EReal) ≤
        ((φ y - H_bar * r + (r + 1) * ε : ℝ) : EReal) := by
      rw [hcoe, ← hy0]
      exact (laxOleinikEReal_le_of_isControlledProcess L r φ hproc).trans
        (by rw [hy0]; exact hup r hr κ₀ ⟨hκ₀, le_rfl⟩ Δ hΔ y)
    linarith [EReal.coe_le_coe_iff.mp hle, mul_div_cancel₀ η (by positivity : (r + 1 : ℝ) ≠ 0)]
  · rw [← EReal.coe_le_coe_iff, hcoe, laxOleinikEReal_apply]; refine le_sInf ?_
    rintro _ ⟨x, v, hproc, rfl, rfl⟩
    rw [show φ (x 0) - r * H_bar = φ (x 0) - H_bar * r by ring]
    exact subsolution_lower_estimate_ereal hL_cont hL_sup hsub hφ_lip hr hproc

/-- Nonsmooth weak KAM fixed-point identity: if `(φ, H_bar)` is a viscosity solution on
`UnitAddTorus (Fin d)`, then `laxOleinik L r φ = fun y ↦ φ y - r * H_bar` for every `r > 0`. -/
theorem laxOleinik_eq_sub_mul
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar r : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsol : IsViscositySolution L φ H_bar) (hr : 0 < r) :
    laxOleinik L r φ = fun y ↦ φ y - r * H_bar := by
  ext y
  rw [laxOleinik_apply, laxOleinikEReal_eq_sub_mul hL_cont hL_sup hsol hr y, EReal.toReal_coe]

/-- Nonnegative-horizon weak KAM semigroup identity: `laxOleinik L r φ = fun y ↦ φ y - r * H_bar`
for all `0 ≤ r`. -/
theorem laxOleinik_eq_sub_mul_of_nonneg
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar r : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsol : IsViscositySolution L φ H_bar) (hr : 0 ≤ r) :
    laxOleinik L r φ = fun y ↦ φ y - r * H_bar := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simpa using
      laxOleinik_zero hL_cont hL_sup (isCompact_range (isViscositySolution_iff.mp hsol).1).bddBelow
  · exact laxOleinik_eq_sub_mul hL_cont hL_sup hsol hr_pos

/-- Extended-real mesh-refinement upper limit estimate for proximal aiming feedback trajectories
generated from a viscosity solution `(φ, H_bar)`. -/
theorem feedback_limsup_le
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {H_bar ε : ℝ} (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsol : IsViscositySolution L φ H_bar) (hε : 0 < ε) :
    ∃ κ₀ > 0, ∀ κ ∈ Set.Ioc 0 κ₀, ∀ r > 0, ∀ y : UnitAddTorus (Fin d),
      Filter.limsup (fun Δ : TimePartition r ↦ ((φ (feedbackTrajectory L φ y κ r Δ r) +
        ∫ t in (0 : ℝ)..r,
          L (feedbackTrajectory L φ y κ r Δ t, feedbackControl L φ y κ r Δ t) : ℝ) : EReal))
        (finenessFilter r) ≤ ((φ y - H_bar * r + (r + 1) * ε : ℝ) : EReal) := by
  obtain ⟨hφ_cont, hsub, hsuper⟩ := isViscositySolution_iff.mp hsol
  obtain ⟨K, _, hφ_lip⟩ := exists_isTorusLipschitz_of_isSubsolution hL_cont hL_sup hφ_cont hsub
  obtain ⟨κ₀, hκ₀, δ, hδ_pos, hup⟩ := feedback_upper_estimate hL_cont hL_sup hφ_lip hsuper hε
  refine ⟨κ₀, hκ₀, fun κ hκ r hr y ↦ ?_⟩
  rw [Filter.limsup_eq]; apply sInf_le
  filter_upwards [eventually_fineness_le (r := r) (hδ_pos κ hκ)] with Δ hΔ
  exact EReal.coe_le_coe_iff.mpr (hup r hr κ hκ Δ hΔ y)

/-- Real-valued mesh-refinement upper limit estimate for proximal aiming feedback trajectories
generated from a viscosity solution `(φ, H_bar)`. -/
theorem feedback_limsup_real_le
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {H_bar ε : ℝ} (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsol : IsViscositySolution L φ H_bar) (hε : 0 < ε) :
    ∃ κ₀ > 0, ∀ κ ∈ Set.Ioc 0 κ₀, ∀ r > 0, ∀ y : UnitAddTorus (Fin d),
      Filter.limsup (fun Δ : TimePartition r ↦ φ (feedbackTrajectory L φ y κ r Δ r) +
        ∫ t in (0 : ℝ)..r, L (feedbackTrajectory L φ y κ r Δ t, feedbackControl L φ y κ r Δ t))
        (finenessFilter r) ≤ φ y - H_bar * r + (r + 1) * ε := by
  obtain ⟨hφ_cont, hsub, hsuper⟩ := isViscositySolution_iff.mp hsol
  obtain ⟨K, _, hφ_lip⟩ := exists_isTorusLipschitz_of_isSubsolution hL_cont hL_sup hφ_cont hsub
  obtain ⟨κ₀, hκ₀, δ, hδ_pos, hup⟩ := feedback_upper_estimate hL_cont hL_sup hφ_lip hsuper hε
  refine ⟨κ₀, hκ₀, fun κ hκ r hr y ↦ ?_⟩
  have _hne : (finenessFilter r).NeBot := finenessFilter_neBot hr
  let J : TimePartition r → ℝ := fun Δ ↦ φ (feedbackTrajectory L φ y κ r Δ r) +
    ∫ t in (0 : ℝ)..r, L (feedbackTrajectory L φ y κ r Δ t, feedbackControl L φ y κ r Δ t)
  have hlow : ∀ Δ : TimePartition r, φ y - H_bar * r ≤ J Δ := fun Δ ↦ by
    have h := subsolution_lower_estimate hL_cont hL_sup hsub hφ_lip hr.le
      (isControlledProcess_feedback L φ y κ hr Δ)
      (integrableOn_lagrangian_feedback hL_cont φ y κ hr Δ)
    rwa [feedbackTrajectory_zero] at h
  refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le (finenessFilter r) hlow) ?_
  filter_upwards [eventually_fineness_le (r := r) (hδ_pos κ hκ)] with Δ hΔ
  exact hup r hr κ hκ Δ hΔ y

/-- Combined nonsmooth weak KAM theorem: for any viscosity solution `(φ, H_bar)` of a continuous
superlinear Lagrangian `L`, `T⁺_r φ = φ - r H_bar` for every `r > 0`, and proximal aiming
trajectories achieve the value within `(r + 1) ε` as the partition mesh tends to zero. -/
theorem weak_kam_nonsmooth
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {H_bar : ℝ} (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsol : IsViscositySolution L φ H_bar) :
    (∀ r > 0, laxOleinik L r φ = fun y ↦ φ y - r * H_bar) ∧
      ∀ ε > 0, ∃ κ₀ > 0, ∀ κ ∈ Set.Ioc 0 κ₀, ∀ r > 0, ∀ y : UnitAddTorus (Fin d),
        Filter.limsup (fun Δ : TimePartition r ↦ ((φ (feedbackTrajectory L φ y κ r Δ r) +
          ∫ t in (0 : ℝ)..r,
            L (feedbackTrajectory L φ y κ r Δ t, feedbackControl L φ y κ r Δ t) : ℝ) : EReal))
          (finenessFilter r) ≤ ((φ y - H_bar * r + (r + 1) * ε : ℝ) : EReal) :=
  ⟨fun _ hr ↦ laxOleinik_eq_sub_mul hL_cont hL_sup hsol hr,
    fun _ hε ↦ feedback_limsup_le hL_cont hL_sup hsol hε⟩

end WeakKAMTheorem

/-! ### Long-time averaged payoff asymptotics -/

section AveragedPayoff

variable {d : ℕ}

/-- Extended-real minimal averaged action
`inf_{(x, v)} (1 / r) ∫_0^r L(x(t), v(t)) dt` over admissible controlled processes starting at
`x(0) = y`. -/
noncomputable def minimalAvgActionEReal
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (y : UnitAddTorus (Fin d)) : EReal :=
  sInf {a : EReal | ∃ x v, IsControlledProcess r x v ∧ x 0 = y ∧
    a = curveActionEReal L r x v / (r : EReal)}

lemma minimalAvgActionEReal_def
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    minimalAvgActionEReal L r = fun y ↦ sInf {a : EReal | ∃ x v, IsControlledProcess r x v ∧
      x 0 = y ∧ a = curveActionEReal L r x v / (r : EReal)} := rfl

@[simp, grind =]
lemma minimalAvgActionEReal_apply (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (r : ℝ) (y : UnitAddTorus (Fin d)) : minimalAvgActionEReal L r y =
      sInf {a : EReal | ∃ x v, IsControlledProcess r x v ∧ x 0 = y ∧
        a = curveActionEReal L r x v / (r : EReal)} := rfl

/-- Real-valued minimal averaged action `(minimalAvgActionEReal L r y).toReal`. -/
noncomputable def minimalAvgAction (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (r : ℝ) (y : UnitAddTorus (Fin d)) : ℝ := (minimalAvgActionEReal L r y).toReal

lemma minimalAvgAction_def (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    minimalAvgAction L r = fun y ↦ (minimalAvgActionEReal L r y).toReal := rfl

@[simp, grind =]
lemma minimalAvgAction_apply (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (y : UnitAddTorus (Fin d)) :
    minimalAvgAction L r y = (minimalAvgActionEReal L r y).toReal := rfl

/-- When `L` is continuous and superlinear and `0 < r`, `minimalAvgActionEReal L r y` is finite
and equals `(minimalAvgAction L r y : EReal)`. -/
theorem coe_minimalAvgAction_eq {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L) (hr : 0 < r)
    (y : UnitAddTorus (Fin d)) :
    ((minimalAvgAction L r y : ℝ) : EReal) = minimalAvgActionEReal L r y := by
  rw [minimalAvgAction_apply]
  have hup : minimalAvgActionEReal L r y ≤ (L (y, 0) : EReal) := by
    rw [minimalAvgActionEReal_apply]; apply sInf_le
    refine ⟨fun _ ↦ y, fun _ ↦ 0, isControlledProcess_const r y, rfl, ?_⟩
    rw [curveActionEReal_eq_intervalIntegral hr.le
        (integrableOn_const (hs := measure_Icc_lt_top.ne)), ← EReal.coe_div, EReal.coe_eq_coe_iff]
    simp [intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel_left₀ _ hr.ne']
  obtain ⟨m_L, _, hm_L⟩ := hL_sup.exists_lower_bound hL_cont
  have hlow : (m_L : EReal) ≤ minimalAvgActionEReal L r y := by
    rw [minimalAvgActionEReal_apply]; refine le_sInf ?_; rintro _ ⟨x, v, hproc, -, rfl⟩
    by_cases hint : IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume
    · rw [curveActionEReal_eq_intervalIntegral hr.le hint, ← EReal.coe_div, EReal.coe_le_coe_iff,
        le_div_iff₀ hr]
      exact lower_bound_integral_on hr.le hm_L hint
    · rw [curveActionEReal_eq_top_of_not_integrableOn hL_cont ⟨m_L, fun z ↦ hm_L z.1 z.2⟩ hproc
          hint, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hr) (EReal.coe_ne_top r)]
      exact le_top
  exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hup)
    (ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hlow))

/-- For `0 < r`, `minimalAvgAction L r y` equals the real infimum of `(1 / r) ∫_0^r L(x(t), v(t))`
over admissible controlled processes with integrable Lagrangian action. -/
theorem minimalAvgAction_eq_sInf_integrableOn
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hr : 0 < r) (y : UnitAddTorus (Fin d)) :
    minimalAvgAction L r y = sInf {b : ℝ | ∃ x v, IsControlledProcess r x v ∧ x 0 = y ∧
      IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume ∧
      b = (1 / r) * ∫ t in (0 : ℝ)..r, L (x t, v t)} := by
  set S : Set ℝ := {b : ℝ | ∃ x v, IsControlledProcess r x v ∧ x 0 = y ∧
    IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume ∧
    b = (1 / r) * ∫ t in (0 : ℝ)..r, L (x t, v t)}
  have hS_ne : S.Nonempty := ⟨(1 / r) * ∫ _t in (0 : ℝ)..r, L (y, 0), fun _ ↦ y, fun _ ↦ 0,
    isControlledProcess_const r y, rfl, integrableOn_const (hs := measure_Icc_lt_top.ne), rfl⟩
  obtain ⟨m_L, _, hm_L⟩ := hL_sup.exists_lower_bound hL_cont
  have hS_bdd : BddBelow S := ⟨m_L, by
    rintro _ ⟨x, v, -, -, hint, rfl⟩
    rw [one_div_mul_eq_div, le_div_iff₀ hr]; exact lower_bound_integral_on hr.le hm_L hint⟩
  have hcoe := coe_minimalAvgAction_eq hL_cont hL_sup hr y
  apply le_antisymm
  · refine le_csInf hS_ne ?_; rintro _ ⟨x, v, hproc, rfl, hint, rfl⟩
    rw [← EReal.coe_le_coe_iff, hcoe, one_div_mul_eq_div, EReal.coe_div,
      ← curveActionEReal_eq_intervalIntegral hr.le hint, minimalAvgActionEReal_apply]
    exact sInf_le ⟨x, v, hproc, rfl, rfl⟩
  · rw [← EReal.coe_le_coe_iff, hcoe, minimalAvgActionEReal_apply]; refine le_sInf ?_
    rintro _ ⟨x, v, hproc, hy0, rfl⟩
    by_cases hint : IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume
    · rw [curveActionEReal_eq_intervalIntegral hr.le hint, ← EReal.coe_div, EReal.coe_le_coe_iff,
        ← one_div_mul_eq_div]
      exact csInf_le hS_bdd ⟨x, v, hproc, hy0, hint, rfl⟩
    · rw [curveActionEReal_eq_top_of_not_integrableOn hL_cont ⟨m_L, fun z ↦ hm_L z.1 z.2⟩ hproc
          hint, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hr) (EReal.coe_ne_top r)]
      exact le_top

/-- Long-time convergence of the minimal averaged action to `-H_bar` for every initial point
`y : UnitAddTorus (Fin d)`. -/
theorem tendsto_minimalAvgAction
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {H_bar : ℝ} (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsol : IsViscositySolution L φ H_bar) (y : UnitAddTorus (Fin d)) :
    Tendsto (fun r : ℝ ↦ minimalAvgAction L r y) atTop (𝓝 (-H_bar)) := by
  have hφ_cont : Continuous φ := (isViscositySolution_iff.mp hsol).1
  have hbdd_φ : BddBelow (Set.range φ) := (isCompact_range hφ_cont).bddBelow
  obtain ⟨m_L, _, hm_L⟩ := hL_sup.exists_lower_bound hL_cont
  have hbounds : ∀ {r : ℝ}, 0 < r →
      -H_bar + (φ y - supNorm φ) / r ≤ minimalAvgAction L r y ∧
        minimalAvgAction L r y ≤ -H_bar + (φ y + supNorm φ) / r := fun {r} hr ↦ by
    have hkam : laxOleinik L r φ y = φ y - r * H_bar := by
      simpa using congr_fun (laxOleinik_eq_sub_mul hL_cont hL_sup hsol hr) y
    rw [minimalAvgAction_eq_sInf_integrableOn hL_cont hL_sup hr y]
    set S_avg : Set ℝ := {b : ℝ | ∃ x v, IsControlledProcess r x v ∧ x 0 = y ∧
      IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume ∧
      b = (1 / r) * ∫ t in (0 : ℝ)..r, L (x t, v t)}
    have hS_ne : S_avg.Nonempty := ⟨(1 / r) * ∫ _t in (0 : ℝ)..r, L (y, 0), fun _ ↦ y, fun _ ↦ 0,
      isControlledProcess_const r y, rfl, integrableOn_const (hs := measure_Icc_lt_top.ne), rfl⟩
    have hS_bdd : BddBelow S_avg := ⟨m_L, by
      rintro _ ⟨x, v, -, -, hint, rfl⟩
      rw [one_div_mul_eq_div, le_div_iff₀ hr]; exact lower_bound_integral_on hr.le hm_L hint⟩
    refine ⟨le_csInf hS_ne ?_, ?_⟩
    · rintro _ ⟨x, v, hproc, hy0, hint, rfl⟩
      have hlo_le : laxOleinik L r φ y ≤ φ (x r) + ∫ t in (0 : ℝ)..r, L (x t, v t) := by
        rw [← EReal.coe_le_coe_iff,
          coe_laxOleinik_eq_laxOleinikEReal hL_cont hL_sup hbdd_φ hr.le y,
          EReal.coe_add, ← curveActionEReal_eq_intervalIntegral hr.le hint, ← hy0]
        exact laxOleinikEReal_le_of_isControlledProcess L r φ hproc
      rw [hkam] at hlo_le
      rw [show -H_bar + (φ y - supNorm φ) / r = (φ y - r * H_bar - supNorm φ) / r by
          field_simp [hr.ne']; ring, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (by linarith [(le_abs_self _).trans (abs_le_supNorm_of_continuous hφ_cont (x r))]) hr.le
    · have hle_lo : r * sInf S_avg - supNorm φ ≤ laxOleinik L r φ y := by
        rw [laxOleinik_eq_sInf_integrableOn hL_cont hL_sup hbdd_φ hr.le y]
        refine le_csInf ⟨φ y + ∫ _t in (0 : ℝ)..r, L (y, 0), fun _ ↦ y, fun _ ↦ 0,
          isControlledProcess_const r y, rfl, integrableOn_const (hs := measure_Icc_lt_top.ne),
          rfl⟩ ?_
        rintro _ ⟨x, v, hproc, hy0, hint, rfl⟩
        have hm := mul_le_mul_of_nonneg_left (csInf_le hS_bdd ⟨x, v, hproc, hy0, hint, rfl⟩) hr.le
        rw [← mul_assoc, mul_one_div_cancel hr.ne', one_mul] at hm
        linarith [(abs_le.mp (abs_le_supNorm_of_continuous hφ_cont (x r))).1]
      rw [hkam] at hle_lo
      rw [show -H_bar + (φ y + supNorm φ) / r = (φ y - r * H_bar + supNorm φ) / r by
          field_simp [hr.ne']; ring, le_div_iff₀ hr]
      linarith
  have htend_shift : ∀ c : ℝ, Tendsto (fun r : ℝ ↦ -H_bar + c / r) atTop (𝓝 (-H_bar)) := fun c ↦ by
    simpa only [add_zero, id_eq] using
      (tendsto_const_nhds (x := -H_bar)).add ((tendsto_const_nhds (x := c)).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (htend_shift (φ y - supNorm φ)) (htend_shift (φ y + supNorm φ)) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr using (hbounds hr).1
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr using (hbounds hr).2

/-- Extended-real formulation of `tendsto_minimalAvgAction`. -/
theorem tendsto_minimalAvgActionEReal
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {H_bar : ℝ} (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsol : IsViscositySolution L φ H_bar) (y : UnitAddTorus (Fin d)) :
    Tendsto (fun r : ℝ ↦ minimalAvgActionEReal L r y) atTop (𝓝 ((-H_bar : ℝ) : EReal)) := by
  refine (EReal.tendsto_coe.mpr (tendsto_minimalAvgAction hL_cont hL_sup hsol y)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  exact coe_minimalAvgAction_eq hL_cont hL_sup hr y

/-- Asymptotic near-optimality of the proximal aiming feedback strategy for the long-time averaged
action: for every `ε > 0`, there exists `κ₀ > 0` such that for all `κ ∈ (0, κ₀]` and
`y : UnitAddTorus (Fin d)`, the iterated `limsup` as `d(Δ) ↓ 0` and `r → +∞` is at most
`-H_bar + ε`. -/
theorem limsup_atTop_feedback_avg_action_le
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {H_bar ε : ℝ} (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsol : IsViscositySolution L φ H_bar) (hε : 0 < ε) :
    ∃ κ₀ > 0, ∀ κ ∈ Set.Ioc 0 κ₀, ∀ y : UnitAddTorus (Fin d),
      Filter.limsup (fun r : ℝ ↦ Filter.limsup (fun Δ : TimePartition r ↦
        (((1 / r) * ∫ t in (0 : ℝ)..r,
          L (feedbackTrajectory L φ y κ r Δ t, feedbackControl L φ y κ r Δ t) : ℝ) : EReal))
        (finenessFilter r)) atTop ≤ ((-H_bar + ε : ℝ) : EReal) := by
  obtain ⟨hφ_cont, hsub, hsuper⟩ := isViscositySolution_iff.mp hsol
  obtain ⟨K, _, hφ_lip⟩ := exists_isTorusLipschitz_of_isSubsolution hL_cont hL_sup hφ_cont hsub
  obtain ⟨κ₀, hκ₀, δ, hδ_pos, hup⟩ :=
    feedback_upper_estimate hL_cont hL_sup hφ_lip hsuper (half_pos hε)
  refine ⟨κ₀, hκ₀, fun κ hκ y ↦ ?_⟩
  set R₀ : ℝ := max 1 ((2 * supNorm φ + ε / 2) / (ε / 2))
  rw [Filter.limsup_eq]; apply sInf_le
  filter_upwards [Filter.eventually_ge_atTop R₀] with r hr_R₀
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hr_R₀)
  rw [Filter.limsup_eq]; apply sInf_le
  filter_upwards [eventually_fineness_le (r := r) (hδ_pos κ hκ)] with Δ hΔ
  rw [EReal.coe_le_coe_iff, one_div_mul_eq_div, div_le_iff₀ hr_pos]
  have htail : 2 * supNorm φ + ε / 2 ≤ (ε / 2) * r := by
    have hm := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hr_R₀) (half_pos hε).le
    rwa [mul_div_cancel₀ _ (half_pos hε).ne'] at hm
  linarith [hup r hr_pos κ hκ Δ hΔ y,
    (le_abs_self _).trans (abs_le_supNorm_of_continuous hφ_cont y),
    (abs_le.mp (abs_le_supNorm_of_continuous hφ_cont (feedbackTrajectory L φ y κ r Δ r))).1]

/-- Starting at a minimum point `y` of a viscosity solution `φ`, for every integer horizon `N > 0`
there exist `κ > 0` and a partition `Δ` of `[0, N]` whose averaged feedback action is at most
`-H_bar + 1 / N`. -/
theorem exists_min_pt_feedback_avg_action_le
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {H_bar : ℝ} (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsol : IsViscositySolution L φ H_bar) :
    ∃ y : UnitAddTorus (Fin d), ∀ {N : ℕ}, 0 < N → ∃ κ > 0, ∃ Δ : TimePartition (N : ℝ),
      (1 / (N : ℝ)) * (∫ t in (0 : ℝ)..(N : ℝ),
        L (feedbackTrajectory L φ y κ (N : ℝ) Δ t, feedbackControl L φ y κ (N : ℝ) Δ t)) ≤
      -H_bar + 1 / (N : ℝ) := by
  obtain ⟨hφ_cont, hsub, hsuper⟩ := isViscositySolution_iff.mp hsol
  obtain ⟨K, _, hφ_lip⟩ := exists_isTorusLipschitz_of_isSubsolution hL_cont hL_sup hφ_cont hsub
  obtain ⟨y, -, hy_min⟩ :=
    isCompact_univ.exists_isMinOn (univ_nonempty (α := UnitAddTorus (Fin d))) hφ_cont.continuousOn
  refine ⟨y, fun {N} hN ↦ ?_⟩
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  set ε : ℝ := 1 / ((N : ℝ) + 1)
  obtain ⟨κ₀, hκ₀, δ, hδ_pos, hup⟩ :=
    feedback_upper_estimate hL_cont hL_sup hφ_lip hsuper (by positivity : 0 < ε)
  obtain ⟨Δ, hΔ⟩ := exists_timePartition_fineness_le hN_pos (hδ_pos κ₀ ⟨hκ₀, le_rfl⟩)
  refine ⟨κ₀, hκ₀, Δ, ?_⟩
  have hy_le : φ y ≤ φ (feedbackTrajectory L φ y κ₀ (N : ℝ) Δ (N : ℝ)) := hy_min (mem_univ _)
  rw [one_div_mul_eq_div, div_le_iff₀ hN_pos]
  have hadd : (-H_bar + 1 / (N : ℝ)) * (N : ℝ) = -H_bar * (N : ℝ) + 1 := by field_simp [hN_pos.ne']
  linarith [hup (N : ℝ) hN_pos κ₀ ⟨hκ₀, le_rfl⟩ Δ hΔ y,
    (mul_one_div_cancel (by positivity : ((N : ℝ) + 1) ≠ 0) : ((N : ℝ) + 1) * ε = 1)]

/-- From any initial point `y` on `[0, N]` (`N > 0`), there exist `κ > 0` and a partition `Δ` of
`[0, N]` whose averaged feedback action is at most `-H_bar + (2 * supNorm φ + 1) / N`. -/
theorem exists_feedback_avg_action_le_supNorm
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {H_bar : ℝ} (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsol : IsViscositySolution L φ H_bar) (y : UnitAddTorus (Fin d)) {N : ℕ} (hN : 0 < N) :
    ∃ κ > 0, ∃ Δ : TimePartition (N : ℝ),
      (1 / (N : ℝ)) * (∫ t in (0 : ℝ)..(N : ℝ),
        L (feedbackTrajectory L φ y κ (N : ℝ) Δ t, feedbackControl L φ y κ (N : ℝ) Δ t)) ≤
      -H_bar + (2 * supNorm φ + 1) / (N : ℝ) := by
  obtain ⟨hφ_cont, hsub, hsuper⟩ := isViscositySolution_iff.mp hsol
  obtain ⟨K, _, hφ_lip⟩ := exists_isTorusLipschitz_of_isSubsolution hL_cont hL_sup hφ_cont hsub
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  set ε : ℝ := 1 / ((N : ℝ) + 1)
  obtain ⟨κ₀, hκ₀, δ, hδ_pos, hup⟩ :=
    feedback_upper_estimate hL_cont hL_sup hφ_lip hsuper (by positivity : 0 < ε)
  obtain ⟨Δ, hΔ⟩ := exists_timePartition_fineness_le hN_pos (hδ_pos κ₀ ⟨hκ₀, le_rfl⟩)
  refine ⟨κ₀, hκ₀, Δ, ?_⟩
  rw [one_div_mul_eq_div, div_le_iff₀ hN_pos]
  have hadd : (-H_bar + (2 * supNorm φ + 1) / (N : ℝ)) * (N : ℝ) =
      -H_bar * (N : ℝ) + 2 * supNorm φ + 1 := by field_simp [hN_pos.ne']; ring
  linarith [hup (N : ℝ) hN_pos κ₀ ⟨hκ₀, le_rfl⟩ Δ hΔ y,
    (le_abs_self _).trans (abs_le_supNorm_of_continuous hφ_cont y),
    (abs_le.mp (abs_le_supNorm_of_continuous hφ_cont
      (feedbackTrajectory L φ y κ₀ (N : ℝ) Δ (N : ℝ)))).1,
    (mul_one_div_cancel (by positivity : ((N : ℝ) + 1) ≠ 0) : ((N : ℝ) + 1) * ε = 1)]

/-- From any initial point `y` and `N > 0`, there exists an integer horizon `M ≥ N` together with
`κ > 0` and a partition `Δ` of `[0, M]` whose averaged feedback action is at most
`-H_bar + 1 / N`. -/
theorem exists_horizon_feedback_avg_action_le
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {H_bar : ℝ} (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsol : IsViscositySolution L φ H_bar) (y : UnitAddTorus (Fin d)) {N : ℕ} (hN : 0 < N) :
    ∃ M : ℕ, N ≤ M ∧ ∃ κ > 0, ∃ Δ : TimePartition (M : ℝ),
      (1 / (M : ℝ)) * (∫ t in (0 : ℝ)..(M : ℝ),
        L (feedbackTrajectory L φ y κ (M : ℝ) Δ t, feedbackControl L φ y κ (M : ℝ) Δ t)) ≤
      -H_bar + 1 / (N : ℝ) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((2 * supNorm φ + 1) * (N : ℝ))
  set M : ℕ := max N (M₀ + 1); have hNM : N ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le hN hNM
  obtain ⟨κ, hκ, Δ, hΔ⟩ := exists_feedback_avg_action_le_supNorm hL_cont hL_sup hsol y hM_pos
  refine ⟨M, hNM, κ, hκ, Δ, hΔ.trans ?_⟩
  have h1 : (M₀ : ℝ) < (M : ℝ) := by
    exact_mod_cast (Nat.lt_succ_self M₀).trans_le (le_max_right N (M₀ + 1))
  have hdiv : (2 * supNorm φ + 1) / (M : ℝ) ≤ 1 / (N : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hM_pos) hN_pos, one_mul]; linarith
  linarith

end AveragedPayoff

/-! ### Mañé critical value uniqueness and Lions–Papanicolaou–Varadhan existence -/

section ViscosityExistenceAndUniqueness

variable {d : ℕ}

/-- `H_bar` is a Mañé critical value (effective Hamiltonian) for `L` on `UnitAddTorus (Fin d)` if
there exists a continuous viscosity solution `(φ, H_bar)` of `H(x, -∇φ) = H_bar`. -/
def IsManeCriticalValue
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (H_bar : ℝ) : Prop :=
  ∃ φ : UnitAddTorus (Fin d) → ℝ, IsViscositySolution L φ H_bar

lemma isManeCriticalValue_def
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (H_bar : ℝ) :
    IsManeCriticalValue L H_bar =
      ∃ φ : UnitAddTorus (Fin d) → ℝ, IsViscositySolution L φ H_bar := rfl

@[simp, grind =]
lemma isManeCriticalValue_iff
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {H_bar : ℝ} :
    IsManeCriticalValue L H_bar ↔
      ∃ φ : UnitAddTorus (Fin d) → ℝ, IsViscositySolution L φ H_bar := Iff.rfl

/-- Comparison of Hamilton–Jacobi constants: for any continuous viscosity subsolution `(φ₁, H₁)`
and Lipschitz viscosity supersolution `(φ₂, H₂)`, `H₂ ≤ H₁`. -/
theorem le_of_isSubsolution_isSupersolution
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ₁ φ₂ : UnitAddTorus (Fin d) → ℝ}
    {H₁ H₂ K : ℝ} (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ₁_cont : Continuous φ₁) (hsub : IsSubsolution L φ₁ H₁)
    (hφ₂_lip : IsTorusLipschitz K φ₂) (hsuper : IsSupersolution L φ₂ H₂) : H₂ ≤ H₁ := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set ε : ℝ := η / 2
  obtain ⟨κ₀, hκ₀, δ, hδ_pos, hup⟩ :=
    feedback_upper_estimate hL_cont hL_sup hφ₂_lip hsuper (half_pos hη : 0 < ε)
  set B : ℝ := 2 * supNorm φ₁ + 2 * supNorm φ₂ + 1
  have hB_pos : 0 < B := by have := supNorm_nonneg φ₁; have := supNorm_nonneg φ₂; positivity
  set r : ℝ := (B + ε) / (η / 2)
  have hr_pos : 0 < r := div_pos (by have := half_pos hη; positivity) (half_pos hη)
  obtain ⟨Δ, hΔ⟩ := exists_timePartition_fineness_le hr_pos (hδ_pos κ₀ ⟨hκ₀, le_rfl⟩)
  have h1 := hup r hr_pos κ₀ ⟨hκ₀, le_rfl⟩ Δ hΔ 0
  have h2 := subsolution_lower_estimate_of_continuous hL_cont hL_sup hφ₁_cont hsub hr_pos.le
    (isControlledProcess_feedback L φ₂ 0 κ₀ hr_pos Δ)
    (integrableOn_lagrangian_feedback hL_cont φ₂ 0 κ₀ hr_pos Δ)
  rw [feedbackTrajectory_zero] at h2
  have hr_eq : (η / 2) * r = B + ε := mul_div_cancel₀ (B + ε) (half_pos hη).ne'
  have hmul_η : (H₂ - H₁) * r ≤ η * r := by
    dsimp only [B, ε] at h1 h2 hr_eq ⊢
    linarith [(abs_le.mp (abs_le_supNorm_of_continuous hφ₁_cont 0)).1,
      (abs_le.mp (abs_le_supNorm_of_continuous hφ₁_cont (feedbackTrajectory L φ₂ 0 κ₀ r Δ r))).2,
      (abs_le.mp (abs_le_supNorm_of_continuous hφ₂_lip.continuous 0)).2,
      (abs_le.mp (abs_le_supNorm_of_continuous hφ₂_lip.continuous
        (feedbackTrajectory L φ₂ 0 κ₀ r Δ r))).1]
  linarith [le_of_mul_le_mul_right hmul_η hr_pos]

/-- Uniqueness of the Mañé critical value across any two viscosity solutions `(φ₁, H₁)` and
`(φ₂, H₂)`. -/
theorem eq_of_isViscositySolution
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {φ₁ φ₂ : UnitAddTorus (Fin d) → ℝ}
    {H₁ H₂ : ℝ} (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsol₁ : IsViscositySolution L φ₁ H₁) (hsol₂ : IsViscositySolution L φ₂ H₂) : H₁ = H₂ :=
  neg_injective (tendsto_nhds_unique (tendsto_minimalAvgAction hL_cont hL_sup hsol₁ 0)
    (tendsto_minimalAvgAction hL_cont hL_sup hsol₂ 0))

/-- Uniqueness of `IsManeCriticalValue`. -/
theorem eq_of_isManeCriticalValue
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {H₁ H₂ : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (h₁ : IsManeCriticalValue L H₁) (h₂ : IsManeCriticalValue L H₂) : H₁ = H₂ := by
  obtain ⟨φ₁, hsol₁⟩ := isManeCriticalValue_iff.mp h₁
  obtain ⟨φ₂, hsol₂⟩ := isManeCriticalValue_iff.mp h₂
  exact eq_of_isViscositySolution hL_cont hL_sup hsol₁ hsol₂

private def perronSet
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (δ M₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {w | Continuous w ∧ Dynamics.IsLatticePeriodic w ∧
    Dynamics.IsDiscountedHJSubsolution H δ 0 w ∧
    ∀ x : EuclideanSpace ℝ (Fin d), |w x| ≤ M₀ / δ}

private lemma const_neg_mem_perronSet
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {δ M₀ : ℝ}
    (hδ : 0 < δ) (hM₀_pos : 0 < M₀)
    (hH0 : ∀ x : EuclideanSpace ℝ (Fin d), |H (x, 0)| ≤ M₀ - 1) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ -M₀ / δ) ∈ perronSet H δ M₀ := by
  refine ⟨continuous_const, Dynamics.isLatticePeriodic_const _, ?_, fun _ ↦ ?_⟩
  · rw [Dynamics.isDiscountedHJSubsolution_iff]; intro x₀ φ _ hmax
    have hmin : IsLocalMin φ x₀ := hmax.mono fun x hx ↦ by dsimp only at hx; linarith
    have hg0 : gradient φ x₀ = 0 := by simp [gradient, hmin.fderiv_eq_zero]
    simp only [Pi.zero_apply, hg0]
    linarith [mul_div_cancel₀ (-M₀) hδ.ne', (abs_le.mp (hH0 x₀)).2]
  · rw [neg_div, abs_neg, abs_of_pos (div_pos hM₀_pos hδ)]

private lemma hasGradientAt_sqrt_bump {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (c₀ : ℝ) (p : E) (c : ℝ) {η : ℝ} (hη : 0 < η) (d₀ : ℝ) (x₀ z : E) :
    HasFDerivAt
        (fun q : E ↦ c₀ + ⟪p, q - x₀⟫_ℝ + c * Real.sqrt (‖q - x₀‖ ^ 2 + η ^ 2) + d₀)
        (toDual ℝ E (p + (c / Real.sqrt (‖z - x₀‖ ^ 2 + η ^ 2)) • (z - x₀))) z ∧
      gradient (fun q : E ↦ c₀ + ⟪p, q - x₀⟫_ℝ + c * Real.sqrt (‖q - x₀‖ ^ 2 + η ^ 2) + d₀) z =
        p + (c / Real.sqrt (‖z - x₀‖ ^ 2 + η ^ 2)) • (z - x₀) := by
  have hs : 0 < ‖z - x₀‖ ^ 2 + η ^ 2 := by positivity
  have hsq : HasFDerivAt (fun q : E ↦ ‖q - x₀‖ ^ 2) (2 • innerSL ℝ (z - x₀)) z := by
    simpa [Function.comp_def] using
      (hasStrictFDerivAt_norm_sq (z - x₀)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x₀)
  have hrad : HasFDerivAt (fun q : E ↦ c * Real.sqrt (‖q - x₀‖ ^ 2 + η ^ 2))
      (toDual ℝ E ((c / Real.sqrt (‖z - x₀‖ ^ 2 + η ^ 2)) • (z - x₀))) z := by
    have hd := (((Real.hasStrictDerivAt_sqrt hs.ne').hasDerivAt.comp (‖z - x₀‖ ^ 2)
      ((hasDerivAt_id _).add_const (η ^ 2))).const_mul c).comp_hasFDerivAt z hsq
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply, toDual_apply_apply,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    field_simp [(Real.sqrt_pos.mpr hs).ne']; ring
  have hlin : HasFDerivAt (fun q : E ↦ c₀ + ⟪p, q - x₀⟫_ℝ) (toDual ℝ E p) z := by
    have h1 : HasFDerivAt (fun q : E ↦ ⟪p, q - x₀⟫_ℝ) (toDual ℝ E p) z := by
      simpa [Function.comp_def, toDual_apply_apply] using
        (toDual ℝ E p).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x₀)
    simpa using h1.const_add c₀
  have htot : HasFDerivAt
      (fun q : E ↦ c₀ + ⟪p, q - x₀⟫_ℝ + c * Real.sqrt (‖q - x₀‖ ^ 2 + η ^ 2) + d₀)
      (toDual ℝ E (p + (c / Real.sqrt (‖z - x₀‖ ^ 2 + η ^ 2)) • (z - x₀))) z := by
    simpa [map_add] using (hlin.add hrad).add_const d₀
  exact ⟨htot, by simpa using htot.hasGradientAt.gradient⟩

private lemma intShift_neg_sub (k : Fin d → ℤ) (z x₀ : EuclideanSpace ℝ (Fin d)) :
    Dynamics.intShift (-k) z - x₀ = z - Dynamics.intShift k x₀ := by
  rw [Dynamics.intShift_def, Dynamics.intShift_def, Dynamics.intLatticeVec_neg]; abel

private lemma intShift_sub_add (m k : Fin d → ℤ) (z x₀ : EuclideanSpace ℝ (Fin d)) :
    Dynamics.intShift m z - Dynamics.intShift (k + m) x₀ = z - Dynamics.intShift k x₀ := by
  rw [Dynamics.intShift_def, Dynamics.intShift_def, Dynamics.intShift_def,
    Dynamics.intLatticeVec_add]
  abel

private lemma eq_of_mem_shifted_balls {x₀ z : EuclideanSpace ℝ (Fin d)} {r₁ : ℝ}
    (hr₁ : r₁ < 1 / 4) {k₁ k₂ : Fin d → ℤ}
    (h₁ : z ∈ Metric.ball (Dynamics.intShift k₁ x₀) r₁)
    (h₂ : z ∈ Metric.ball (Dynamics.intShift k₂ x₀) r₁) : k₁ = k₂ := by
  funext i
  have hdist : ‖Dynamics.intShift k₁ x₀ - Dynamics.intShift k₂ x₀‖ < 1 / 2 := by
    have d₁ : ‖z - Dynamics.intShift k₁ x₀‖ < r₁ := by simpa [mem_ball, dist_eq_norm] using h₁
    have d₂ : ‖z - Dynamics.intShift k₂ x₀‖ < r₁ := by simpa [mem_ball, dist_eq_norm] using h₂
    have htri : ‖Dynamics.intShift k₁ x₀ - Dynamics.intShift k₂ x₀‖ ≤
        ‖z - Dynamics.intShift k₁ x₀‖ + ‖z - Dynamics.intShift k₂ x₀‖ := by
      rw [norm_sub_rev z]
      simpa using norm_add_le (Dynamics.intShift k₁ x₀ - z) (z - Dynamics.intShift k₂ x₀)
    linarith
  have hcoord : |(k₁ i : ℝ) - (k₂ i : ℝ)| < 1 / 2 := by
    let w := Dynamics.intShift k₁ x₀ - Dynamics.intShift k₂ x₀
    have hsq : ‖w i‖ ^ 2 ≤ ∑ j : Fin d, ‖w j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖w j‖) (Finset.mem_univ i)
    have hle := Real.sqrt_le_sqrt hsq
    rw [Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _), ← EuclideanSpace.norm_eq] at hle
    have hw : w i = (k₁ i : ℝ) - (k₂ i : ℝ) := by
      simp [w, PiLp.sub_apply, Dynamics.intShift_apply]
    linarith [hw ▸ hle]
  rw [abs_lt] at hcoord
  have hlo : (-1 : ℤ) < k₁ i - k₂ i := by exact_mod_cast (by linarith : (-1 : ℝ) < k₁ i - k₂ i)
  have hhi : k₁ i - k₂ i < (1 : ℤ) := by exact_mod_cast (by linarith : (k₁ i : ℝ) - k₂ i < 1)
  omega

private lemma exists_isPeriodicDiscountedViscositySolution_of_coercive
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {δ M₀ K : ℝ}
    (hH_cont : Continuous H) (hH_per : Dynamics.IsPhaseLatticePeriodic H)
    (hδ : 0 < δ) (hM₀_pos : 0 < M₀) (hK_pos : 0 < K)
    (hH0 : ∀ x : EuclideanSpace ℝ (Fin d), |H (x, 0)| ≤ M₀ - 1)
    (hcoerc_K : ∀ x p : EuclideanSpace ℝ (Fin d), K ≤ ‖p‖ → M₀ + 1 ≤ H (x, p)) :
    ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
      Dynamics.IsPeriodicDiscountedViscositySolution H δ u ∧
      (∀ x, |u x| ≤ M₀ / δ) ∧ (∀ x y, |u x - u y| ≤ K * ‖x - y‖) := by
  set F_set : Set (EuclideanSpace ℝ (Fin d) → ℝ) := perronSet H δ M₀
  have hw_low : (fun _ : EuclideanSpace ℝ (Fin d) ↦ -M₀ / δ) ∈ F_set :=
    const_neg_mem_perronSet hδ hM₀_pos hH0
  have hF_lip : ∀ w ∈ F_set, ∀ x y, |w x - w y| ≤ K * ‖x - y‖ := fun w hw x y ↦
    Dynamics.lipschitz_of_isDiscountedHJSubsolution hw.1 hw.2.2.2 hK_pos
      (fun q p hp ↦ by rw [abs_of_pos hδ, mul_div_cancel₀ M₀ hδ.ne']; linarith [hcoerc_K q p hp])
      hw.2.2.1 x y
  have hne : ∀ x, ((fun w : EuclideanSpace ℝ (Fin d) → ℝ ↦ w x) '' F_set).Nonempty :=
    fun _ ↦ ⟨-M₀ / δ, fun _ ↦ -M₀ / δ, hw_low, rfl⟩
  have hbdd : ∀ x, BddAbove ((fun w : EuclideanSpace ℝ (Fin d) → ℝ ↦ w x) '' F_set) :=
    fun x ↦ ⟨M₀ / δ, by rintro _ ⟨w, hw, rfl⟩; exact (le_abs_self _).trans (hw.2.2.2 x)⟩
  let u_δ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ sSup ((fun w ↦ w x) '' F_set)
  have hu_bdd : ∀ x, |u_δ x| ≤ M₀ / δ := fun x ↦ abs_le.mpr
    ⟨(neg_div δ M₀).symm.trans_le (le_csSup (hbdd x) ⟨fun _ ↦ -M₀ / δ, hw_low, rfl⟩),
      csSup_le (hne x) (by rintro _ ⟨w, hw, rfl⟩; exact (le_abs_self _).trans (hw.2.2.2 x))⟩
  have hu_per : Dynamics.IsLatticePeriodic u_δ := Dynamics.isLatticePeriodic_iff.mpr fun x k ↦ by
    dsimp only [u_δ]; congr 1; ext a; simp only [Set.mem_image]
    exact ⟨fun ⟨w, hw, ha⟩ ↦ ⟨w, hw, by rwa [Dynamics.isLatticePeriodic_iff.mp hw.2.1 x k] at ha⟩,
      fun ⟨w, hw, ha⟩ ↦ ⟨w, hw, by rwa [Dynamics.isLatticePeriodic_iff.mp hw.2.1 x k]⟩⟩
  have hu_lip : ∀ x y, |u_δ x - u_δ y| ≤ K * ‖x - y‖ := by
    suffices hdir : ∀ x y, u_δ x - u_δ y ≤ K * ‖x - y‖ from
      fun x y ↦ abs_sub_le_iff.mpr ⟨hdir x y, by simpa only [norm_sub_rev] using hdir y x⟩
    intro x y; rw [sub_le_iff_le_add']; refine csSup_le (hne x) ?_
    rintro _ ⟨w, hw, rfl⟩
    linarith [le_csSup (hbdd y) ⟨w, hw, rfl⟩, (abs_le.mp (hF_lip w hw x y)).2]
  have hu_cont : Continuous u_δ := Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε / (K + 1), div_pos hε (by positivity), fun y hy ↦ by
      rw [Real.dist_eq]; rw [dist_eq_norm] at hy
      calc
        |u_δ y - u_δ x| ≤ (K + 1) * ‖y - x‖ :=
          (hu_lip y x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)⟩
  have hu_sub : Dynamics.IsDiscountedHJSubsolution H δ 0 u_δ := by
    rw [Dynamics.isDiscountedHJSubsolution_iff]; intro x₀ φ hφ hmax; simp only [Pi.zero_apply]
    set p := gradient φ x₀; refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    obtain ⟨r₀, hr₀, hHr₀⟩ := Metric.continuousAt_iff.mp (hH_cont.continuousAt (x := (x₀, p)))
      (ε / 2) (half_pos hε)
    set η : ℝ := r₀ / 2; have hη : 0 < η := half_pos hr₀
    obtain ⟨δ₁, hδ₁, hφδ₁⟩ := Metric.eventually_nhds_iff.mp
      ((by simpa only [p, toDual_gradient] using hφ.hasFDerivAt :
        HasFDerivAt φ (toDual ℝ (EuclideanSpace ℝ (Fin d)) p) x₀).isLittleO.bound (half_pos hη))
    obtain ⟨δ₂, hδ₂, hmaxδ₂⟩ := Metric.eventually_nhds_iff.mp hmax
    set ρ : ℝ := min (min (r₀ / 2) (δ₁ / 2)) (min (δ₂ / 2) (ε / (6 * δ * (‖p‖ + η + 1))))
    have hρ : 0 < ρ :=
      lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
    set α : ℝ := ρ / 8; have hα : 0 < α := by positivity
    set σ : ℝ := min (η * ρ / 4) (ε / (6 * δ))
    have hσ : 0 < σ := lt_min (by positivity) (by positivity)
    obtain ⟨_, ⟨w, hw_mem, rfl⟩, hw_gt⟩ :=
      exists_lt_of_lt_csSup (hne x₀) (by linarith : u_δ x₀ - σ < u_δ x₀)
    dsimp only at hw_gt
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ (0 : ℝ) + ⟪p, q - x₀⟫_ℝ + η * Real.sqrt (‖q - x₀‖ ^ 2 + α ^ 2) + 0
    obtain ⟨x_w, hx_w_ball, hx_w_max⟩ := (isCompact_closedBall x₀ ρ).exists_isMaxOn
      ⟨x₀, mem_closedBall_self hρ.le⟩ (hw_mem.1.sub (by fun_prop : Continuous ψ)).continuousOn
    have hx_w_in : x_w ∈ Metric.ball x₀ ρ := by
      rw [mem_ball]; refine lt_of_le_of_ne (mem_closedBall.mp hx_w_ball) fun heq ↦ ?_
      have hnorm : ‖x_w - x₀‖ = ρ := by simpa only [dist_eq_norm] using heq
      have hd₁ : dist x_w x₀ < δ₁ := by
        rw [heq]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₁)
      have hd₂ : dist x_w x₀ < δ₂ := by
        rw [heq]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₂)
      have hφ_err : |φ x_w - φ x₀ - ⟪p, x_w - x₀⟫_ℝ| ≤ (η / 2) * ρ := by
        have herr := hφδ₁ hd₁; rwa [Real.norm_eq_abs, toDual_apply_apply, hnorm] at herr
      have hu_loc : u_δ x_w - φ x_w ≤ u_δ x₀ - φ x₀ := hmaxδ₂ hd₂
      have hw_le_u : w x_w ≤ u_δ x_w := le_csSup (hbdd x_w) ⟨w, hw_mem, rfl⟩
      have hmax0 : w x₀ - ψ x₀ ≤ w x_w - ψ x_w := hx_w_max (mem_closedBall_self hρ.le)
      have hψ_0 : ψ x₀ = η * (ρ / 8) := by simp [ψ, α, Real.sqrt_sq hα.le]
      have hψ_xw : ⟪p, x_w - x₀⟫_ℝ + η * ρ ≤ ψ x_w := by
        dsimp only [ψ]
        have hsqrt : ρ ≤ Real.sqrt (‖x_w - x₀‖ ^ 2 + α ^ 2) := by
          rw [hnorm]; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg α])
        linarith [mul_le_mul_of_nonneg_left hsqrt hη.le]
      linarith [min_le_left (η * ρ / 4) (ε / (6 * δ)), mul_pos hη hρ, (abs_le.mp hφ_err).2]
    have hloc : IsLocalMax (fun q ↦ w q - ψ q) x_w := Filter.eventually_of_mem
      (isOpen_ball.mem_nhds hx_w_in) fun _ hq ↦ hx_w_max (ball_subset_closedBall hq)
    have hgrad := hasGradientAt_sqrt_bump 0 p η hα 0 x₀ x_w
    have hpde := (Dynamics.isDiscountedHJSubsolution_iff.mp hw_mem.2.2.1) x_w ψ
      hgrad.1.differentiableAt hloc
    have hg_eq : gradient ψ x_w = p + (η / Real.sqrt (‖x_w - x₀‖ ^ 2 + α ^ 2)) • (x_w - x₀) :=
      hgrad.2
    simp only [Pi.zero_apply, hg_eq] at hpde
    have hx_w_norm : ‖x_w - x₀‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hx_w_in
    have hgnorm : ‖(p + (η / Real.sqrt (‖x_w - x₀‖ ^ 2 + α ^ 2)) • (x_w - x₀)) - p‖ < r₀ := by
      rw [add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hη.le (Real.sqrt_nonneg _)), div_mul_eq_mul_div]
      have hle : η * ‖x_w - x₀‖ / Real.sqrt (‖x_w - x₀‖ ^ 2 + α ^ 2) ≤ η :=
        (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
          (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg α])) hη.le)
      dsimp only [η] at hle; linarith
    have hH_close : |H (x_w, p + (η / Real.sqrt (‖x_w - x₀‖ ^ 2 + α ^ 2)) • (x_w - x₀)) -
        H (x₀, p)| < ε / 2 := by
      simpa only [Real.dist_eq] using hHr₀ (by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff]
        exact ⟨lt_of_lt_of_le hx_w_norm
          (((min_le_left _ _).trans (min_le_left _ _)).trans (half_lt_self hr₀).le), hgnorm⟩)
    have hmax0 : w x₀ - ψ x₀ ≤ w x_w - ψ x_w := hx_w_max (mem_closedBall_self hρ.le)
    have hψ_0 : ψ x₀ = η * α := by simp [ψ, Real.sqrt_sq hα.le]
    have hψ_xw_low : -‖p‖ * ρ ≤ ψ x_w := by
      dsimp only [ψ]
      have hcs : -‖p‖ * ‖x_w - x₀‖ ≤ ⟪p, x_w - x₀⟫_ℝ := by
        linarith [neg_abs_le ⟪p, x_w - x₀⟫_ℝ, abs_real_inner_le_norm p (x_w - x₀)]
      linarith [mul_le_mul_of_nonneg_left hx_w_norm.le (norm_nonneg p),
        show 0 ≤ η * Real.sqrt (‖x_w - x₀‖ ^ 2 + α ^ 2) by positivity]
    have hρ_small : (‖p‖ + η + 1) * ρ ≤ ε / (6 * δ) :=
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        (by positivity)).trans_eq (by field_simp [show (‖p‖ + η + 1 : ℝ) ≠ 0 by positivity])
    have hw_diff : u_δ x₀ - w x_w ≤ σ + (‖p‖ + η + 1) * ρ := by
      have : η * α ≤ η * ρ := mul_le_mul_of_nonneg_left (by dsimp only [α]; linarith) hη.le
      nlinarith [hρ.le]
    have hδ_diff : δ * u_δ x₀ - δ * w x_w ≤ ε / 2 := by
      have hσ_le : σ ≤ ε / (6 * δ) := min_le_right _ _
      calc
        δ * u_δ x₀ - δ * w x_w = δ * (u_δ x₀ - w x_w) := by ring
        _ ≤ δ * (ε / (6 * δ) + ε / (6 * δ)) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
        _ = ε / 3 := by field_simp [hδ.ne']; ring
        _ ≤ ε / 2 := by linarith
    linarith [(abs_lt.mp hH_close).1]
  have hu_sup : Dynamics.IsDiscountedHJSupersolution H δ 0 u_δ := by
    rw [Dynamics.isDiscountedHJSupersolution_iff]; by_contra hnot; push Not at hnot
    obtain ⟨x₀, ψ, hψ, hmin, hneg⟩ := hnot; simp only [Pi.zero_apply] at hneg
    set p := gradient ψ x₀; set γ : ℝ := -(δ * u_δ x₀ + H (x₀, p))
    have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
    have hu_lt_top : u_δ x₀ < M₀ / δ := by
      refine lt_of_le_of_ne (abs_le.mp (hu_bdd x₀)).2 fun heq ↦ ?_
      have hloc_max_ψ : IsLocalMax ψ x₀ := hmin.mono fun z hz ↦ by
        have huz : u_δ z ≤ u_δ x₀ := heq ▸ (abs_le.mp (hu_bdd z)).2
        dsimp only at hz; linarith
      have hp0 : p = 0 := by simp [p, gradient, hloc_max_ψ.fderiv_eq_zero]
      have hmul : δ * u_δ x₀ = M₀ := by rw [heq, mul_div_cancel₀ M₀ hδ.ne']
      rw [hp0] at hneg; linarith [(abs_le.mp (hH0 x₀)).1]
    set gap_top : ℝ := M₀ / δ - u_δ x₀; have hgap_pos : 0 < gap_top := sub_pos.mpr hu_lt_top
    obtain ⟨r_H, hr_H, hHr_H⟩ := Metric.continuousAt_iff.mp (hH_cont.continuousAt (x := (x₀, p)))
      (γ / 2) (half_pos hγ_pos)
    set ε : ℝ := r_H / 4; have hε : 0 < ε := by positivity
    obtain ⟨δ₁, hδ₁, hψδ₁⟩ := Metric.eventually_nhds_iff.mp
      ((by simpa only [p, toDual_gradient] using hψ.hasFDerivAt :
        HasFDerivAt ψ (toDual ℝ (EuclideanSpace ℝ (Fin d)) p) x₀).isLittleO.bound hε)
    obtain ⟨δ₂, hδ₂, hminδ₂⟩ := Metric.eventually_nhds_iff.mp hmin
    set r₁ : ℝ := min (min (1 / 8) (r_H / 2))
      (min (min (δ₁ / 2) (δ₂ / 2)) (min gap_top (γ / (2 * δ)) / (2 * (‖p‖ + 3 * ε + 1))))
    have hr₁_pos : 0 < r₁ := lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
    have hr₁_lt_quarter : r₁ < 1 / 4 :=
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    set η : ℝ := r₁ / 8; have hη_pos : 0 < η := by positivity
    let χ : EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      u_δ x₀ + ⟪p, q - x₀⟫_ℝ + (-2 * ε) * Real.sqrt (‖q - x₀‖ ^ 2 + η ^ 2) + (5 / 2 : ℝ) * ε * η
    have hχ_cont : Continuous χ := by fun_prop
    have hχ_annulus : ∀ z, r₁ / 2 ≤ ‖z - x₀‖ → ‖z - x₀‖ ≤ r₁ → χ z < u_δ z := fun z hz_lo hz_hi ↦ by
      have hd₁ : dist z x₀ < δ₁ := by
        rw [dist_eq_norm]; exact lt_of_le_of_lt hz_hi
          (lt_of_le_of_lt (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
            (half_lt_self hδ₁))
      have hd₂ : dist z x₀ < δ₂ := by
        rw [dist_eq_norm]; exact lt_of_le_of_lt hz_hi
          (lt_of_le_of_lt (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
            (half_lt_self hδ₂))
      have hψ_err : |ψ z - ψ x₀ - ⟪p, z - x₀⟫_ℝ| ≤ ε * ‖z - x₀‖ := by
        have herr := hψδ₁ hd₁; rwa [Real.norm_eq_abs, toDual_apply_apply] at herr
      have hlow_u : u_δ x₀ + ⟪p, z - x₀⟫_ℝ - ε * ‖z - x₀‖ ≤ u_δ z := by
        linarith [hminδ₂ hd₂, (abs_le.mp hψ_err).1]
      have hsqrt_ge : ‖z - x₀‖ ≤ Real.sqrt (‖z - x₀‖ ^ 2 + η ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith [sq_nonneg η])
      dsimp only [χ, η]; nlinarith
    have hr₁_margin : (‖p‖ + 3 * ε + 1) * r₁ < min gap_top (γ / (2 * δ)) := lt_of_le_of_lt
      ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        (by positivity)).trans_eq (by field_simp [show (‖p‖ + 3 * ε + 1 : ℝ) ≠ 0 by positivity]))
      (half_lt_self (lt_min hgap_pos (by positivity)))
    have hχ_upper_ball : ∀ y₀ ∈ Metric.ball x₀ r₁,
        χ y₀ < M₀ / δ ∧ δ * χ y₀ + H (y₀, gradient χ y₀) ≤ 0 := fun y₀ hy₀ ↦ by
      have hy₀_norm : ‖y₀ - x₀‖ < r₁ := by simpa [mem_ball, dist_eq_norm] using hy₀
      have hχ_le : χ y₀ ≤ u_δ x₀ + (‖p‖ + 3 * ε + 1) * r₁ := by
        dsimp only [χ, η]
        have hcs : ⟪p, y₀ - x₀⟫_ℝ ≤ ‖p‖ * r₁ :=
          (le_abs_self _).trans ((abs_real_inner_le_norm p (y₀ - x₀)).trans
            (mul_le_mul_of_nonneg_left hy₀_norm.le (norm_nonneg p)))
        nlinarith [Real.sqrt_nonneg (‖y₀ - x₀‖ ^ 2 + (r₁ / 8) ^ 2)]
      have hχ_top : χ y₀ < M₀ / δ := by
        have hm1 : (‖p‖ + 3 * ε + 1) * r₁ < gap_top := lt_of_lt_of_le hr₁_margin (min_le_left _ _)
        dsimp only [gap_top] at hm1; linarith
      have hδχ : δ * χ y₀ < δ * u_δ x₀ + γ / 2 := by
        have hm2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp
          (lt_of_lt_of_le hr₁_margin (min_le_right _ _))
        nlinarith
      have hgχ := hasGradientAt_sqrt_bump (u_δ x₀) p (-2 * ε) hη_pos ((5 / 2 : ℝ) * ε * η) x₀ y₀
      have hgχ_eq : gradient χ y₀ =
          p + (-2 * ε / Real.sqrt (‖y₀ - x₀‖ ^ 2 + η ^ 2)) • (y₀ - x₀) := hgχ.2
      have hgnorm : ‖gradient χ y₀ - p‖ < r_H := by
        have habs_2ε : |-2 * ε| = 2 * ε := by
          rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_pos hε]; ring
        rw [hgχ_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, habs_2ε,
          abs_of_pos (Real.sqrt_pos.mpr (by positivity)), div_mul_eq_mul_div]
        have hle : 2 * ε * ‖y₀ - x₀‖ / Real.sqrt (‖y₀ - x₀‖ ^ 2 + η ^ 2) ≤ 2 * ε :=
          (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
            (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg η]))
              (by positivity))
        dsimp only [ε] at hle; linarith
      have hy₀_rH : ‖y₀ - x₀‖ < r_H := lt_trans hy₀_norm
        (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hr_H))
      have hH_close : |H (y₀, gradient χ y₀) - H (x₀, p)| < γ / 2 := by
        simpa only [Real.dist_eq] using hHr_H
          (by rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff]; exact ⟨hy₀_rH, hgnorm⟩)
      refine ⟨hχ_top, ?_⟩; dsimp only [γ] at hδχ hH_close; linarith [(abs_lt.mp hH_close).2]
    classical
    let w_bump : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      if h : ∃ k : Fin d → ℤ, z ∈ Metric.ball (Dynamics.intShift k x₀) r₁ then
        max (u_δ z) (χ (Dynamics.intShift (-h.choose) z)) else u_δ z
    have hw_on_ball : ∀ (k : Fin d → ℤ) {z}, z ∈ Metric.ball (Dynamics.intShift k x₀) r₁ →
        w_bump z = max (u_δ z) (χ (Dynamics.intShift (-k) z)) := fun k z hz ↦ by
      dsimp only [w_bump]; split_ifs with hex
      · rw [eq_of_mem_shifted_balls hr₁_lt_quarter hex.choose_spec hz]
      · exact False.elim (hex ⟨k, hz⟩)
    have hw_outside_inner : ∀ {z₀},
        (∀ k : Fin d → ℤ, z₀ ∉ Metric.ball (Dynamics.intShift k x₀) (3 * r₁ / 4)) →
        ∀ z ∈ Metric.ball z₀ (r₁ / 4), w_bump z = u_δ z := fun {z₀} hz₀ z hz ↦ by
      dsimp only [w_bump]; split_ifs with hex
      · let k := hex.choose
        have hk : z ∈ Metric.ball (Dynamics.intShift k x₀) r₁ := hex.choose_spec
        have hge_34 : 3 * r₁ / 4 ≤ ‖z₀ - Dynamics.intShift k x₀‖ := by
          simpa [mem_ball, dist_eq_norm, not_lt] using hz₀ k
        have hlt_14 : ‖z - z₀‖ < r₁ / 4 := by simpa [mem_ball, dist_eq_norm] using hz
        have htri : ‖z₀ - Dynamics.intShift k x₀‖ ≤ ‖z - z₀‖ + ‖z - Dynamics.intShift k x₀‖ := by
          rw [norm_sub_rev z z₀]; simpa using norm_add_le (z₀ - z) (z - Dynamics.intShift k x₀)
        have hlo_half : r₁ / 2 ≤ ‖Dynamics.intShift (-k) z - x₀‖ := by
          rw [intShift_neg_sub]; linarith
        have hhi_r₁ : ‖Dynamics.intShift (-k) z - x₀‖ ≤ r₁ := by
          rw [intShift_neg_sub]; exact le_of_lt (by simpa [mem_ball, dist_eq_norm] using hk)
        exact max_eq_left ((hχ_annulus (Dynamics.intShift (-k) z) hlo_half hhi_r₁).le.trans_eq
          (Dynamics.isLatticePeriodic_iff.mp hu_per z (-k)))
      · rfl
    have hw_ge_u : ∀ z, u_δ z ≤ w_bump z := fun z ↦ by dsimp only [w_bump]; split_ifs <;> simp
    have hw_cont : Continuous w_bump := continuous_iff_continuousAt.mpr fun z₀ ↦ by
      by_cases hex : ∃ k : Fin d → ℤ, z₀ ∈ Metric.ball (Dynamics.intShift k x₀) r₁
      · obtain ⟨k, hk⟩ := hex
        refine (hu_cont.max (hχ_cont.comp
          (Dynamics.continuous_intShift (-k)))).continuousAt.congr ?_
        filter_upwards [isOpen_ball.mem_nhds hk] with z hz using (hw_on_ball k hz).symm
      · push Not at hex
        have hex_34 : ∀ k : Fin d → ℤ, z₀ ∉ Metric.ball (Dynamics.intShift k x₀) (3 * r₁ / 4) :=
          fun k hk ↦ hex k (Metric.ball_subset_ball (by linarith) hk)
        refine hu_cont.continuousAt.congr ?_
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < r₁ / 4))] with z hz
          using (hw_outside_inner hex_34 z hz).symm
    have hw_per : Dynamics.IsLatticePeriodic w_bump := Dynamics.isLatticePeriodic_iff.mpr
      fun z m ↦ by
        by_cases hex : ∃ k : Fin d → ℤ, z ∈ Metric.ball (Dynamics.intShift k x₀) r₁
        · obtain ⟨k, hk⟩ := hex
          have hsm : Dynamics.intShift m z ∈ Metric.ball (Dynamics.intShift (k + m) x₀) r₁ := by
            rw [mem_ball, dist_eq_norm] at hk ⊢; rwa [intShift_sub_add]
          rw [hw_on_ball (k + m) hsm, hw_on_ball k hk, Dynamics.isLatticePeriodic_iff.mp hu_per z m,
            show Dynamics.intShift (-(k + m)) (Dynamics.intShift m z) = Dynamics.intShift (-k) z by
              ext i; simp [Dynamics.intShift_apply]]
        · have hnot_m : ¬ ∃ k : Fin d → ℤ,
              Dynamics.intShift m z ∈ Metric.ball (Dynamics.intShift k x₀) r₁ := by
            rintro ⟨k, hk⟩; apply hex ⟨k - m, ?_⟩; rw [mem_ball, dist_eq_norm] at hk ⊢
            have heq := intShift_sub_add m (k - m) z x₀; rw [sub_add_cancel] at heq; rwa [← heq]
          dsimp only [w_bump]; split_ifs; exact Dynamics.isLatticePeriodic_iff.mp hu_per z m
    have hw_bdd : ∀ z, |w_bump z| ≤ M₀ / δ := fun z ↦ by
      refine abs_le.mpr ⟨(abs_le.mp (hu_bdd z)).1.trans (hw_ge_u z), ?_⟩
      dsimp only [w_bump]; split_ifs with hex
      · refine max_le (abs_le.mp (hu_bdd z)).2 (hχ_upper_ball _ ?_).1.le
        have hk := hex.choose_spec; rw [mem_ball, dist_eq_norm] at hk ⊢; rwa [intShift_neg_sub]
      · exact (abs_le.mp (hu_bdd z)).2
    have hw_sub : Dynamics.IsDiscountedHJSubsolution H δ 0 w_bump := by
      rw [Dynamics.isDiscountedHJSubsolution_iff]; intro z₀ φ hφ hmax; simp only [Pi.zero_apply]
      by_cases hex : ∃ k : Fin d → ℤ, z₀ ∈ Metric.ball (Dynamics.intShift k x₀) r₁
      · obtain ⟨k, hk⟩ := hex; have hz₀_eq := hw_on_ball k hk
        rcases le_total (χ (Dynamics.intShift (-k) z₀)) (u_δ z₀) with hle_u | hle_χ
        · have hw_z₀ : w_bump z₀ = u_δ z₀ := hz₀_eq.trans (max_eq_left hle_u)
          have hpde := (Dynamics.isDiscountedHJSubsolution_iff.mp hu_sub) z₀ φ hφ
            (hmax.mono fun z hz ↦ by
              change w_bump z - φ z ≤ w_bump z₀ - φ z₀ at hz; linarith [hw_ge_u z])
          simp only [Pi.zero_apply] at hpde; rwa [hw_z₀]
        · set y₀ := Dynamics.intShift (-k) z₀
          have hw_z₀ : w_bump z₀ = χ y₀ := hz₀_eq.trans (max_eq_right hle_χ)
          have hloc_χ : IsLocalMax (fun z ↦ χ (Dynamics.intShift (-k) z) - φ z) z₀ := by
            filter_upwards [isOpen_ball.mem_nhds hk, hmax] with z hz hmz
            have hge : χ (Dynamics.intShift (-k) z) ≤ w_bump z := by
              rw [hw_on_ball k hz]; exact le_max_right _ _
            change w_bump z - φ z ≤ w_bump z₀ - φ z₀ at hmz; linarith
          have hgχ := hasGradientAt_sqrt_bump (u_δ x₀) p (-2 * ε) hη_pos ((5 / 2 : ℝ) * ε * η) x₀ y₀
          have hgχ_fd : HasFDerivAt χ (toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient χ y₀)) y₀ :=
            hgχ.1.congr_fderiv (by rw [show gradient χ y₀ = _ from hgχ.2])
          have hshift_fd : HasFDerivAt (Dynamics.intShift (-k))
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) z₀ := by
            rw [show Dynamics.intShift (-k) = fun z ↦ z + Dynamics.intLatticeVec (-k) from
              funext fun z ↦ Dynamics.intShift_def (-k) z]
            exact (hasFDerivAt_id z₀).add_const _
          have hcomp_fd : HasFDerivAt (fun z ↦ χ (Dynamics.intShift (-k) z))
              (toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient χ y₀)) z₀ := by
            simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
              hgχ_fd.comp z₀ hshift_fd
          have hfd_eq : fderiv ℝ φ z₀ = toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient χ y₀) :=
            (sub_eq_zero.mp
              (((hcomp_fd.sub hφ.hasFDerivAt).fderiv).symm.trans hloc_χ.fderiv_eq_zero)).symm
          have hgrad_φ : gradient φ z₀ = gradient χ y₀ := by
            rw [gradient, hfd_eq, LinearIsometryEquiv.symm_apply_apply]
          have hy₀_mem : y₀ ∈ Metric.ball x₀ r₁ := by
            rw [mem_ball, dist_eq_norm] at hk ⊢; rwa [intShift_neg_sub]
          have hz₀_shift : z₀ = Dynamics.intShift k y₀ := by
            ext i; simp [y₀, Dynamics.intShift_apply]
          have hHz₀ : H (z₀, gradient χ y₀) = H (y₀, gradient χ y₀) := by
            conv_lhs => rw [hz₀_shift]
            exact Dynamics.isPhaseLatticePeriodic_iff.mp hH_per y₀ (gradient χ y₀) k
          rw [hw_z₀, hgrad_φ, hHz₀]; exact (hχ_upper_ball y₀ hy₀_mem).2
      · push Not at hex
        have hex_34 : ∀ k : Fin d → ℤ, z₀ ∉ Metric.ball (Dynamics.intShift k x₀) (3 * r₁ / 4) :=
          fun k hk ↦ hex k (Metric.ball_subset_ball (by linarith) hk)
        have hw_z₀ : w_bump z₀ = u_δ z₀ :=
          hw_outside_inner hex_34 z₀ (mem_ball_self (by positivity))
        have hloc_u : IsLocalMax (fun z ↦ u_δ z - φ z) z₀ := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < r₁ / 4)), hmax]
            with z hz hmz
          have hzeq := hw_outside_inner hex_34 z hz
          change w_bump z - φ z ≤ w_bump z₀ - φ z₀ at hmz; linarith
        have hpde := (Dynamics.isDiscountedHJSubsolution_iff.mp hu_sub) z₀ φ hφ hloc_u
        simp only [Pi.zero_apply] at hpde; rwa [hw_z₀]
    have hw_le_u_x₀ : w_bump x₀ ≤ u_δ x₀ :=
      le_csSup (hbdd x₀) ⟨w_bump, ⟨hw_cont, hw_per, hw_sub, hw_bdd⟩, rfl⟩
    have hx₀_ball : x₀ ∈ Metric.ball (Dynamics.intShift 0 x₀) r₁ := by simp [mem_ball, hr₁_pos]
    have hw_gt_u_x₀ : u_δ x₀ < w_bump x₀ := by
      rw [hw_on_ball 0 hx₀_ball, show Dynamics.intShift (-0) x₀ = x₀ by simp]
      have hχ_x₀ : χ x₀ = u_δ x₀ + (1 / 2 : ℝ) * ε * η := by
        simp [χ, Real.sqrt_sq hη_pos.le]; ring
      exact lt_max_of_lt_right (by rw [hχ_x₀]; linarith [mul_pos hε hη_pos])
    linarith
  exact ⟨u_δ, Dynamics.isPeriodicDiscountedViscositySolution_iff.mpr
    ⟨hu_cont, hu_per, hu_sub, hu_sup⟩, hu_bdd, hu_lip⟩

/-- Lions–Papanicolaou–Varadhan existence theorem: every continuous, `ℤ^d`-periodic,
momentum-coercive Hamiltonian on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` admits a
continuous periodic viscosity cell solution `(u, c)`. -/
theorem exists_periodicViscosityCellSolution_of_coercive
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cont : Continuous H) (hH_per : Dynamics.IsPhaseLatticePeriodic H)
    (hH_coerc : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ x p : EuclideanSpace ℝ (Fin d), R ≤ ‖p‖ → M ≤ H (x, p)) :
    ∃ (u : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ),
      Dynamics.IsPeriodicViscosityCellSolution H u c := by
  have hH0_per : Dynamics.IsLatticePeriodic (fun x : EuclideanSpace ℝ (Fin d) ↦ H (x, 0)) :=
    Dynamics.isLatticePeriodic_iff.mpr fun x k ↦ Dynamics.isPhaseLatticePeriodic_iff.mp hH_per x 0 k
  obtain ⟨M₀', hM₀'_nn, hH0⟩ :=
    hH0_per.exists_abs_le (hH_cont.comp (continuous_id.prodMk continuous_const))
  set M₀ : ℝ := M₀' + 1; have hM₀_pos : 0 < M₀ := by positivity
  obtain ⟨K, hK_pos, hcoerc_K⟩ := hH_coerc (M₀ + 1)
  let δ_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n : ℕ, 0 < δ_seq n := fun _ ↦ by dsimp only [δ_seq]; positivity
  choose u_seq hu_sol hu_bdd hu_lip using fun n : ℕ ↦
    exists_isPeriodicDiscountedViscositySolution_of_coercive hH_cont hH_per
      (hδ_pos n) hM₀_pos hK_pos (fun x ↦ by dsimp only [M₀]; linarith [hH0 x]) hcoerc_K
  let v_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ u_seq n x - u_seq n 0
  let c_seq : ℕ → ℝ := fun n ↦ -δ_seq n * u_seq n 0
  have hv_per : ∀ n, Dynamics.IsLatticePeriodic (v_seq n) := fun n ↦
    (Dynamics.isPeriodicDiscountedViscositySolution_iff.mp (hu_sol n)).2.1.sub
      (Dynamics.isLatticePeriodic_const _)
  have hv_lip : ∀ n x y, |v_seq n x - v_seq n y| ≤ K * ‖x - y‖ := fun n x y ↦ by
    simpa [v_seq] using hu_lip n x y
  have hv_bdd : ∀ n x, |v_seq n x| ≤ K * Real.sqrt d := fun n x ↦ by
    simpa [v_seq] using Dynamics.abs_sub_le_of_isLatticePeriodic_lipschitz
      (Dynamics.isPeriodicDiscountedViscositySolution_iff.mp (hu_sol n)).2.1 hK_pos.le
      (hu_lip n) x 0
  have hc_mem : ∀ n, c_seq n ∈ Set.Icc (-M₀) M₀ := fun n ↦ by
    rw [mem_Icc, ← abs_le]; dsimp only [c_seq]; rw [abs_mul, abs_neg, abs_of_pos (hδ_pos n)]
    exact (mul_le_mul_of_nonneg_left (hu_bdd n 0) (hδ_pos n).le).trans_eq
      (mul_div_cancel₀ M₀ (hδ_pos n).ne')
  obtain ⟨σ₁, u, hσ₁_mono, hu_per, hu_cont, _, hu_unif⟩ :=
    Dynamics.exists_subseq_tendstoUniformly_of_isLatticePeriodic_lipschitz hv_per hv_bdd hv_lip
  obtain ⟨c, _, σ₂, hσ₂_mono, hc_tendsto⟩ := isCompact_Icc.tendsto_subseq (fun k ↦ hc_mem (σ₁ k))
  let σ : ℕ → ℕ := fun j ↦ σ₁ (σ₂ j)
  have hσ_mono : StrictMono σ := hσ₁_mono.comp hσ₂_mono
  have hv_unif_σ : TendstoUniformly (fun j ↦ v_seq (σ j)) u atTop :=
    Metric.tendstoUniformly_iff.mpr fun ε hε ↦
      hσ₂_mono.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.mp hu_unif ε hε)
  have hδ_tendsto : Tendsto (fun j ↦ δ_seq (σ j)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_mono.tendsto_atTop
  have hc_up_tendsto :
      Tendsto (fun j ↦ c_seq (σ j) + δ_seq (σ j) * (K * Real.sqrt d)) atTop (𝓝 c) := by
    simpa only [Function.comp_def, zero_mul, add_zero] using
      hc_tendsto.add (hδ_tendsto.mul_const (K * Real.sqrt d))
  have hc_lo_tendsto :
      Tendsto (fun j ↦ c_seq (σ j) - δ_seq (σ j) * (K * Real.sqrt d)) atTop (𝓝 c) := by
    simpa only [Function.comp_def, zero_mul, sub_zero] using
      hc_tendsto.sub (hδ_tendsto.mul_const (K * Real.sqrt d))
  have hv_cont_σ : ∀ j, Continuous (v_seq (σ j)) := fun j ↦
    (Dynamics.isPeriodicDiscountedViscositySolution_iff.mp (hu_sol (σ j))).1.sub continuous_const
  have hsub_u : Dynamics.IsHJViscositySubsolution (Dynamics.hamToDual H) Set.univ u c :=
    Dynamics.isHJViscositySubsolution_of_tendstoUniformly hH_cont hv_cont_σ hv_unif_σ
      hc_up_tendsto fun j ↦ Dynamics.isHJViscositySubsolution_hamToDual_iff.mpr
        fun x₀ _ φ hφ hmax ↦ by
          have hpde := (Dynamics.isDiscountedHJSubsolution_iff.mp
            (Dynamics.isPeriodicDiscountedViscositySolution_iff.mp (hu_sol (σ j))).2.2.1) x₀ φ hφ
            (hmax.mono fun x hx ↦ by dsimp only [v_seq] at hx; linarith)
          simp only [Pi.zero_apply] at hpde
          have hm := mul_le_mul_of_nonneg_left (abs_le.mp (hv_bdd (σ j) x₀)).1 (hδ_pos (σ j)).le
          have hid : δ_seq (σ j) * u_seq (σ j) x₀ = δ_seq (σ j) * v_seq (σ j) x₀ - c_seq (σ j) := by
            dsimp only [v_seq, c_seq]; ring
          linarith
  have hsup_u : Dynamics.IsHJViscositySupersolution (Dynamics.hamToDual H) Set.univ u c :=
    Dynamics.isHJViscositySupersolution_of_tendstoUniformly hH_cont hv_cont_σ hv_unif_σ
      hc_lo_tendsto fun j ↦ Dynamics.isHJViscositySupersolution_hamToDual_iff.mpr
        fun x₀ _ ψ hψ hmin ↦ by
          have hpde := (Dynamics.isDiscountedHJSupersolution_iff.mp
            (Dynamics.isPeriodicDiscountedViscositySolution_iff.mp (hu_sol (σ j))).2.2.2) x₀ ψ hψ
            (hmin.mono fun x hx ↦ by dsimp only [v_seq] at hx; linarith)
          simp only [Pi.zero_apply] at hpde
          have hm := mul_le_mul_of_nonneg_left (abs_le.mp (hv_bdd (σ j) x₀)).2 (hδ_pos (σ j)).le
          have hid : δ_seq (σ j) * u_seq (σ j) x₀ = δ_seq (σ j) * v_seq (σ j) x₀ - c_seq (σ j) := by
            dsimp only [v_seq, c_seq]; ring
          linarith
  exact ⟨u, c, Dynamics.isPeriodicViscosityCellSolution_iff.mpr
    ⟨hu_cont, hu_per, Dynamics.isHJViscositySolution_iff.mpr ⟨hsub_u, hsup_u⟩⟩⟩

/-- Existence of a continuous viscosity solution `(φ, H_bar)` on `UnitAddTorus (Fin d)` for every
continuous superlinear Lagrangian `L`. -/
theorem exists_isViscositySolution
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L) :
    ∃ (φ : UnitAddTorus (Fin d) → ℝ) (H_bar : ℝ), IsViscositySolution L φ H_bar := by
  let H_tor : UnitAddTorus (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ :=
    fun xp ↦ legendreHamiltonian L xp.1 xp.2
  have hH_tor_cont : Continuous H_tor := continuous_legendreHamiltonian hL_cont hL_sup
  let H_eucl : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun xp ↦ H_tor (Dynamics.toUnitAddTorus xp.1, rowVec (-xp.2))
  have hrow_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) ↦ rowVec (-p)) := by
    simp_rw [rowVec_def]; exact (toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp continuous_neg
  have hH_eucl_cont : Continuous H_eucl := hH_tor_cont.comp
    ((Dynamics.continuous_toUnitAddTorus.comp continuous_fst).prodMk
      (hrow_cont.comp continuous_snd))
  have hH_eucl_per : Dynamics.IsPhaseLatticePeriodic H_eucl :=
    Dynamics.isPhaseLatticePeriodic_iff.mpr fun x p k ↦ by
      dsimp only [H_eucl]; rw [Dynamics.toUnitAddTorus_intShift]
  have hH_eucl_coerc : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ x p : EuclideanSpace ℝ (Fin d), R ≤ ‖p‖ → M ≤ H_eucl (x, p) := fun M ↦ by
    obtain ⟨R₀, _, hco⟩ := isCoercive_legendreHamiltonian hL_cont hL_sup (max M 0)
    refine ⟨max R₀ 1, by positivity, fun x p hp ↦ ?_⟩
    have hnorm : ‖rowVec (-p)‖ = ‖p‖ := by rw [norm_rowVec, norm_neg]
    have h1 := hco (Dynamics.toUnitAddTorus x) (rowVec (-p))
      (by rw [hnorm]; exact (le_max_left _ _).trans hp)
    rw [hnorm] at h1
    exact (calc
      M ≤ max M 0 * 1 := by rw [mul_one]; exact le_max_left M 0
      _ ≤ max M 0 * ‖p‖ :=
        mul_le_mul_of_nonneg_left ((le_max_right R₀ 1).trans hp) (le_max_right M 0)).trans h1
  obtain ⟨u, H_bar, hcell⟩ :=
    exists_periodicViscosityCellSolution_of_coercive hH_eucl_cont hH_eucl_per hH_eucl_coerc
  obtain ⟨hu_cont, hu_per, hsol_u⟩ := Dynamics.isPeriodicViscosityCellSolution_iff.mp hcell
  obtain ⟨hsub_u, hsup_u⟩ := Dynamics.isHJViscositySolution_iff.mp hsol_u
  let φ : UnitAddTorus (Fin d) → ℝ := Dynamics.descendLatticePeriodic u
  have hφ_cont : Continuous φ := hu_per.continuous_descendLatticePeriodic hu_cont
  have hcomp : φ ∘ Dynamics.toUnitAddTorus = u :=
    funext hu_per.descendLatticePeriodic_toUnitAddTorus
  exact ⟨φ, H_bar, isViscositySolution_iff.mpr ⟨hφ_cont,
    isSubsolution_iff.mpr ⟨hφ_cont.upperSemicontinuous,
      (hadamardSuperdiff_le_iff_isHJViscositySub (H := H_tor) hH_tor_cont hφ_cont).mpr
        (by rwa [hcomp])⟩,
    isSupersolution_iff.mpr ⟨hφ_cont.lowerSemicontinuous,
      (hadamardSubdiff_ge_iff_isHJViscositySuper (H := H_tor) hH_tor_cont hφ_cont).mpr
        (by rwa [hcomp])⟩⟩⟩

/-- Every continuous superlinear Lagrangian on `UnitAddTorus (Fin d)` admits a unique Mañé critical
value. -/
theorem exists_unique_isManeCriticalValue
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L) :
    ∃! H_bar : ℝ, IsManeCriticalValue L H_bar := by
  obtain ⟨φ, H_bar, hsol⟩ := exists_isViscositySolution hL_cont hL_sup
  exact ⟨H_bar, isManeCriticalValue_iff.mpr ⟨φ, hsol⟩,
    fun H' hH' ↦ (eq_of_isManeCriticalValue hL_cont hL_sup
      (isManeCriticalValue_iff.mpr ⟨φ, hsol⟩) hH').symm⟩

end ViscosityExistenceAndUniqueness

/-! ### Non-degenerate nonsmooth intended-domain model Lagrangian witness -/

section NonsmoothWitness

variable {d : ℕ}

/-- Nonsmooth superlinear model Lagrangian
`L(x, v) = (1 / 2) ‖v‖² + ‖v‖ + torusDist x 0` on `UnitAddTorus (Fin d) × ℝ^d`, featuring both
a velocity norm corner at `v = 0` and a configuration distance corner at `x = 0` (and antipodal
points) whenever `d ≠ 0`. -/
noncomputable def nonsmoothModelLagrangian (d : ℕ) :
    UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
  fun xv ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2 + ‖xv.2‖ + torusDist xv.1 0

lemma nonsmoothModelLagrangian_def (d : ℕ) :
    nonsmoothModelLagrangian d =
      fun xv ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2 + ‖xv.2‖ + torusDist xv.1 0 := rfl

@[simp, grind =]
lemma nonsmoothModelLagrangian_apply (d : ℕ)
    (xv : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :
    nonsmoothModelLagrangian d xv =
      (1 / 2 : ℝ) * ‖xv.2‖ ^ 2 + ‖xv.2‖ + torusDist xv.1 0 := rfl

/-- Joint continuity of `nonsmoothModelLagrangian d`. -/
theorem continuous_nonsmoothModelLagrangian : Continuous (nonsmoothModelLagrangian d) := by
  rw [nonsmoothModelLagrangian_def]
  exact ((continuous_const.mul (continuous_norm.comp continuous_snd |>.pow 2)).add
    (continuous_norm.comp continuous_snd)).add
    (continuous_torusDist.comp (continuous_fst.prodMk continuous_const))

/-- Uniform superlinearity of `nonsmoothModelLagrangian d`. -/
theorem isSuperlinearLagrangian_nonsmoothModelLagrangian :
    IsSuperlinearLagrangian (nonsmoothModelLagrangian d) := by
  rw [isSuperlinearLagrangian_iff]; intro M
  refine ⟨2 * max M 0 + 1, by positivity, fun x v hv ↦ ?_⟩
  simp only [nonsmoothModelLagrangian_apply]
  have hsq : max M 0 * ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  nlinarith [torusDist_nonneg x 0, norm_nonneg v, le_max_left M 0]

private lemma not_differentiableAt_abs_zero_aux : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
  intro habs
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp habs.hasDerivAt
  have h0_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0_tend,
      Eventually.of_forall fun _ ↦ (by positivity : (0 : ℝ) < 1 / (_ + 1)).ne'⟩
  have hneg : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [neg_zero] using h0_tend.neg,
      Eventually.of_forall fun _ ↦ neg_ne_zero.mpr (by positivity : (0 : ℝ) < 1 / (_ + 1)).ne'⟩
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (deriv (fun t : ℝ ↦ |t|) 0)) :=
    (hslope.comp hpos).congr fun n ↦ by
      have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [Function.comp_apply, zero_add, abs_zero, sub_zero, smul_eq_mul, one_div, inv_inv,
        abs_inv, abs_of_pos hp, mul_inv_cancel₀ hp.ne']
  have h2 : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 (deriv (fun t : ℝ ↦ |t|) 0)) :=
    (hslope.comp hneg).congr fun n ↦ by
      have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [Function.comp_apply, zero_add, abs_zero, sub_zero, smul_eq_mul, one_div, neg_inv,
        inv_inv, abs_neg, abs_inv, abs_of_pos hp]
      field_simp [hp.ne']
  linarith [tendsto_nhds_unique h1 tendsto_const_nhds, tendsto_nhds_unique h2 tendsto_const_nhds]

/-- For `d ≠ 0` and any `x : UnitAddTorus (Fin d)`, `v ↦ nonsmoothModelLagrangian d (x, v)` is not
differentiable at `v = 0`. -/
theorem not_differentiableAt_vel_nonsmoothModelLagrangian [NeZero d] (x : UnitAddTorus (Fin d)) :
    ¬ DifferentiableAt ℝ
        (fun v : EuclideanSpace ℝ (Fin d) ↦ nonsmoothModelLagrangian d (x, v)) 0 := by
  intro hdiff
  have hsmooth : DifferentiableAt ℝ
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 + torusDist x 0) 0 :=
    (((hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin d))).hasFDerivAt.differentiableAt
      |>.const_mul (1 / 2 : ℝ)).add (differentiableAt_const _))
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have hnorm0 : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖) ((0 : ℝ) • e₀) := by
    rw [zero_smul]
    exact (hdiff.sub hsmooth).congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by
      simp only [Pi.sub_apply, nonsmoothModelLagrangian_apply]; ring)
  have hline : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
  have h1d : DifferentiableAt ℝ (fun t : ℝ ↦ ‖t • e₀‖) 0 :=
    (hnorm0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).differentiableAt
  exact not_differentiableAt_abs_zero_aux (h1d.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp [norm_smul, e₀]))

/-- For `d ≠ 0` and any `v : EuclideanSpace ℝ (Fin d)`, the lifted configuration map
`z ↦ nonsmoothModelLagrangian d (toUnitAddTorus z, v)` is not differentiable at `z = 0`. -/
theorem not_differentiableAt_pos_nonsmoothModelLagrangian [NeZero d]
    (v : EuclideanSpace ℝ (Fin d)) :
    ¬ DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
        nonsmoothModelLagrangian d (Dynamics.toUnitAddTorus z, v)) 0 := by
  intro hdiff
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have hdiff0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
      nonsmoothModelLagrangian d (Dynamics.toUnitAddTorus z, v)) ((0 : ℝ) • e₀) := by
    rwa [zero_smul]
  have hline : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
  have h1d : DifferentiableAt ℝ ((fun z : EuclideanSpace ℝ (Fin d) ↦
      nonsmoothModelLagrangian d (Dynamics.toUnitAddTorus z, v)) ∘ fun t : ℝ ↦ t • e₀) 0 :=
    (hdiff0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).differentiableAt
  have hsub := h1d.sub (differentiableAt_const ((1 / 2 : ℝ) * ‖v‖ ^ 2 + ‖v‖))
  refine not_differentiableAt_abs_zero_aux (hsub.congr_of_eventuallyEq ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
  have ht_abs : |t| ≤ 1 / 2 := by rw [mem_ball, Real.dist_eq, sub_zero] at ht; linarith
  simp only [Pi.sub_apply, Function.comp_apply, nonsmoothModelLagrangian_apply]
  have htd : torusDist (Dynamics.toUnitAddTorus (t • e₀)) 0 = |t| := by
    rw [torusDist_eq_sqrt_sum_dist_sq]
    have hsum : (∑ i : Fin d, dist (Dynamics.toUnitAddTorus (t • e₀) i)
        ((0 : UnitAddTorus (Fin d)) i) ^ 2) = |t| ^ 2 := by
      rw [Fintype.sum_eq_single (0 : Fin d)]
      · have he₀0 : (t • e₀) 0 = t := by simp [e₀, EuclideanSpace.single]
        simp only [Dynamics.toUnitAddTorus_apply, Pi.zero_apply, dist_zero_right, he₀0]
        rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using ht_abs)]
      · intro i hi; simp [Dynamics.toUnitAddTorus_apply, e₀, EuclideanSpace.single, hi]
    rw [hsum, Real.sqrt_sq (abs_nonneg t)]
  linarith

/-- The unique Mañé critical value of `nonsmoothModelLagrangian d` is `0`. -/
theorem isManeCriticalValue_zero_nonsmoothModelLagrangian :
    IsManeCriticalValue (nonsmoothModelLagrangian d) 0 := by
  have hcont := continuous_nonsmoothModelLagrangian (d := d)
  have hsup := isSuperlinearLagrangian_nonsmoothModelLagrangian (d := d)
  obtain ⟨φ, H_bar, hsol⟩ := exists_isViscositySolution hcont hsup
  have hH_zero : H_bar = 0 := by
    have htend := tendsto_minimalAvgAction hcont hsup hsol 0
    have hzero_avg : ∀ {r : ℝ}, 0 < r → minimalAvgAction (nonsmoothModelLagrangian d) r 0 = 0 := by
      intro r hr; rw [minimalAvgAction_eq_sInf_integrableOn hcont hsup hr 0]
      set S₀ : Set ℝ := {b : ℝ | ∃ x v, IsControlledProcess r x v ∧ x 0 = 0 ∧
        IntegrableOn (fun t ↦ nonsmoothModelLagrangian d (x t, v t)) (Set.Icc 0 r) volume ∧
        b = (1 / r) * ∫ t in (0 : ℝ)..r, nonsmoothModelLagrangian d (x t, v t)}
      have h0_mem : (0 : ℝ) ∈ S₀ := ⟨fun _ ↦ 0, fun _ ↦ 0, isControlledProcess_const r 0, rfl,
        integrableOn_const (hs := measure_Icc_lt_top.ne), by simp⟩
      have hnn_set : ∀ b ∈ S₀, 0 ≤ b := by
        rintro _ ⟨x, v, -, -, _, rfl⟩
        have hnn : 0 ≤ ∫ t in (0 : ℝ)..r, nonsmoothModelLagrangian d (x t, v t) :=
          intervalIntegral.integral_nonneg hr.le fun t _ ↦ by
            simp only [nonsmoothModelLagrangian_apply]; have := torusDist_nonneg (x t) 0; positivity
        positivity
      exact le_antisymm (csInf_le ⟨0, hnn_set⟩ h0_mem) (le_csInf ⟨0, h0_mem⟩ hnn_set)
    have htend0 : Tendsto (fun r : ℝ ↦ minimalAvgAction (nonsmoothModelLagrangian d) r 0)
        atTop (𝓝 0) := tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr using (hzero_avg hr).symm)
    linarith [tendsto_nhds_unique htend htend0]
  exact isManeCriticalValue_iff.mpr ⟨φ, hH_zero ▸ hsol⟩

/-- Joint intended-domain witness for `nonsmoothModelLagrangian d` (`d ≠ 0`): `L` is continuous,
uniformly superlinear, non-differentiable in both velocity and configuration, and admits a
non-constant Lipschitz viscosity solution `(φ, 0)` satisfying the weak KAM semigroup identity and
long-time averaged action convergence. -/
theorem nonsmoothModelLagrangian_joint_witness [NeZero d] :
    let L := nonsmoothModelLagrangian d
    Continuous L ∧ IsSuperlinearLagrangian L ∧
      ¬ DifferentiableAt ℝ (fun v ↦ L (0, v)) 0 ∧
      ¬ DifferentiableAt ℝ (fun z ↦ L (Dynamics.toUnitAddTorus z, 0)) 0 ∧
      ∃ (φ : UnitAddTorus (Fin d) → ℝ) (K : ℝ),
        0 < K ∧ IsTorusLipschitz K φ ∧ (∃ x y, φ x ≠ φ y) ∧ IsViscositySolution L φ 0 ∧
        (∀ r > 0, laxOleinik L r φ = φ) ∧
        (∀ y, Tendsto (fun r : ℝ ↦ minimalAvgAction L r y) atTop (𝓝 0)) := by
  intro L
  have hcont : Continuous L := continuous_nonsmoothModelLagrangian
  have hsup : IsSuperlinearLagrangian L := isSuperlinearLagrangian_nonsmoothModelLagrangian
  obtain ⟨φ, hsol⟩ := isManeCriticalValue_iff.mp isManeCriticalValue_zero_nonsmoothModelLagrangian
  obtain ⟨hφ_cont, hsub, hsuper⟩ := isViscositySolution_iff.mp hsol
  obtain ⟨K, hK, hφ_lip⟩ := exists_isTorusLipschitz_of_isSubsolution hcont hsup hφ_cont hsub
  have hnonconst : ∃ x y : UnitAddTorus (Fin d), φ x ≠ φ y := by
    by_contra hconst; push Not at hconst
    let x_half : UnitAddTorus (Fin d) := fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)
    have hx_ne : x_half ≠ 0 := fun heq ↦ by
      rcases (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congr_fun heq 0) with ⟨n, hn⟩
      rw [zsmul_one] at hn
      have hlo : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
      have hhi : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 1)
      omega
    have htd_pos : 0 < torusDist x_half 0 := lt_of_le_of_ne (torusDist_nonneg x_half 0)
      (fun h ↦ hx_ne (torusDist_eq_zero_iff.mp h.symm))
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∈ hadamardSubdiff φ x_half := by
      rw [mem_hadamardSubdiff_iff]; intro w
      simp only [zero_apply, EReal.coe_zero, hadamardLowerDeriv_def]
      have hzero_quot : (fun hw : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (((φ (torusShift x_half (hw.1 • hw.2)) - φ x_half) / hw.1 : ℝ) : EReal)) = fun _ ↦ 0 :=
        funext fun _ ↦ by rw [hconst _ x_half, sub_self, zero_div, EReal.coe_zero]
      have _hne : ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w).NeBot :=
        Filter.prod_neBot.mpr ⟨inferInstance, inferInstance⟩
      rw [hzero_quot]; simp
    have hH_ge := (isSupersolution_iff.mp hsuper).2 x_half 0 h0_mem
    rw [neg_zero, legendreHamiltonian_apply] at hH_ge
    have hH_le : sSup (Set.range fun v : EuclideanSpace ℝ (Fin d) ↦
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) v - L (x_half, v)) ≤ -torusDist x_half 0 := by
      refine csSup_le ⟨_, 0, rfl⟩ ?_; rintro _ ⟨v, rfl⟩
      simp only [zero_apply, zero_sub, neg_le_neg_iff, L, nonsmoothModelLagrangian_apply]
      exact le_add_of_nonneg_left (by positivity)
    linarith
  exact ⟨hcont, hsup, not_differentiableAt_vel_nonsmoothModelLagrangian 0,
    not_differentiableAt_pos_nonsmoothModelLagrangian 0, φ, K, hK, hφ_lip, hnonconst, hsol,
    fun r hr ↦ by simpa using laxOleinik_eq_sub_mul hcont hsup hsol hr,
    fun y ↦ by simpa using tendsto_minimalAvgAction hcont hsup hsol y⟩

end NonsmoothWitness

end Papers.arxiv_2506_21373
