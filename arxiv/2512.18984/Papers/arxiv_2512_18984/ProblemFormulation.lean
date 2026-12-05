module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Basic

/-!
# Problem Formulation and Bi-Level Missed-Thrust Optimal Control

Formalizes the missed-thrust design problem on the normalized horizon $[0, 1]$ from
`arXiv:2512.18984v1` (Section 2 and Section 3.1):

* Piecewise-continuous control spaces (`IsPiecewiseContinuousOn`) and nominal reference integral
  dynamics (`IsRefTrajectory`, `IsRefAdmissible`) with continuity and Bochner
  interval-integrability guards.
* Single and multi-event missed-thrust schedules (`singleOutageSet`, `multiOutageSet`,
  `availSet`) with piecewise realization dynamics (`IsSingleMTERealizationTrajectory`,
  `IsMultiMTERealizationTrajectory`) enforcing timing orderings (`0 ≤ τ₁ ≤ τ₂`, `0 ≤ τ 1`,
  `StrictMonoOn τ (Ici 1)`).
* Equivalence of the reference dynamics with the zero-outage realization case `1 < τ₁ ω`,
  pre-outage coincidence on `[0, τ₁ ω]`, and piecewise ODE characterization on `(0, τ₁ ω)`,
  `(τ₁ ω, τ₂ ω)` (natural drift), and `(τ₂ ω, 1)` (recovery).
* Genuine partition structure for quantized uncertainty schedules (`IsQuantizedMTESchedule`) and
  bi-level optimal control feasibility and optimality (`IsFollowerMTEFeasible`,
  `IsBilevelMTEFeasible`, `IsBilevelMTEOptimal`) enforcing outage zero-control `uω = 0` on
  `[τ₁, τ₂)` and Bochner integrability of running costs, together with nontrivial witnesses
  (`exists_ref_and_singleMTE_realization_witness`, `exists_quantizedMTESchedule_witness`,
  `exists_bilevelMTE_controlled_witness`).

## Source correspondence

* `sections/problem_formulation.tex`: Eq. `eq:robust MTD`–`eq:robust MTD realization dynamics
  equation`, quantized event schedule.
* `sections/methodology.tex`: Eq. `eq:mte bi-level optimal control problem`, outage/availability
  sets in Eq. `eq:mte feedback_law`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2512_18984

section PiecewiseContinuous

/-- Piecewise continuity off a finite set of discontinuity breakpoints (`PC(S; U)`). -/
def IsPiecewiseContinuousOn {U : Type*} [TopologicalSpace U] (u : ℝ → U) (S : Set ℝ) : Prop :=
  ∃ F : Finset ℝ, ContinuousOn u (S \ (F : Set ℝ))

/-- Definitional characterization of `IsPiecewiseContinuousOn`. -/
theorem isPiecewiseContinuousOn_def {U : Type*} [TopologicalSpace U] (u : ℝ → U) (S : Set ℝ) :
    IsPiecewiseContinuousOn u S = ∃ F : Finset ℝ, ContinuousOn u (S \ (F : Set ℝ)) := rfl

/-- Unfolding equivalence for `IsPiecewiseContinuousOn`. -/
@[simp, grind =]
theorem isPiecewiseContinuousOn_iff {U : Type*} [TopologicalSpace U] (u : ℝ → U) (S : Set ℝ) :
    IsPiecewiseContinuousOn u S ↔ ∃ F : Finset ℝ, ContinuousOn u (S \ (F : Set ℝ)) := Iff.rfl

/-- Every continuous-on function is piecewise continuous. -/
theorem isPiecewiseContinuousOn_of_continuousOn {U : Type*} [TopologicalSpace U] {u : ℝ → U}
    {S : Set ℝ} (hu : ContinuousOn u S) : IsPiecewiseContinuousOn u S :=
  ⟨∅, by simpa using hu⟩

/-- Subset restriction preserves `IsPiecewiseContinuousOn`. -/
theorem IsPiecewiseContinuousOn.mono {U : Type*} [TopologicalSpace U] {u : ℝ → U} {S₁ S₂ : Set ℝ}
    (hu : IsPiecewiseContinuousOn u S₂) (hsub : S₁ ⊆ S₂) : IsPiecewiseContinuousOn u S₁ :=
  let ⟨F, hF⟩ := hu
  ⟨F, hF.mono (sdiff_subset_sdiff_left hsub)⟩

end PiecewiseContinuous

section ReferenceAndRealizationDynamics

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nominal reference trajectory integral equation on `[0, 1]`, requiring continuity of `ξ`,
interval-integrability of drift `f` and control forcing `g`, and
`ξ t = ξ₀ + (∫ s in 0..t, f s (ξ s)) + ∫ s in 0..t, g s (ξ s) (u s)` for all `t ∈ [0, 1]`. -/
def IsRefTrajectory (f : ℝ → E → E) (g : ℝ → E → U → E) (ξ₀ : E)
    (ξ : ℝ → E) (u : ℝ → U) : Prop :=
  ContinuousOn ξ (Icc (0 : ℝ) 1) ∧
  IntervalIntegrable (fun s ↦ f s (ξ s)) volume 0 1 ∧
  IntervalIntegrable (fun s ↦ g s (ξ s) (u s)) volume 0 1 ∧
  ∀ t ∈ Icc (0 : ℝ) 1,
    ξ t = ξ₀ + (∫ s in (0 : ℝ)..t, f s (ξ s)) + ∫ s in (0 : ℝ)..t, g s (ξ s) (u s)

/-- Definitional characterization of `IsRefTrajectory`. -/
theorem isRefTrajectory_def (f : ℝ → E → E) (g : ℝ → E → U → E) (ξ₀ : E)
    (ξ : ℝ → E) (u : ℝ → U) :
    IsRefTrajectory f g ξ₀ ξ u =
      (ContinuousOn ξ (Icc (0 : ℝ) 1) ∧
      IntervalIntegrable (fun s ↦ f s (ξ s)) volume 0 1 ∧
      IntervalIntegrable (fun s ↦ g s (ξ s) (u s)) volume 0 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ξ t = ξ₀ + (∫ s in (0 : ℝ)..t, f s (ξ s)) + ∫ s in (0 : ℝ)..t, g s (ξ s) (u s)) :=
  rfl

/-- Evaluation of a reference trajectory at `t = 0`. -/
theorem isRefTrajectory_zero {f : ℝ → E → E} {g : ℝ → E → U → E} {ξ₀ : E}
    {ξ : ℝ → E} {u : ℝ → U} (hξ : IsRefTrajectory f g ξ₀ ξ u) :
    ξ 0 = ξ₀ := by
  simpa using hξ.2.2.2 0 ⟨le_rfl, zero_le_one⟩

/-- Admissible reference trajectory satisfying initial/terminal constraints `Ξ₀`, `Ξ₁`, control
membership `u t ∈ Uadm` on `[0, 1]`, and piecewise continuity `u ∈ PC([0, 1]; U)`. -/
def IsRefAdmissible [TopologicalSpace U] (f : ℝ → E → E) (g : ℝ → E → U → E)
    (Ξ₀ Ξ₁ : Set E) (Uadm : Set U) (ξ : ℝ → E) (u : ℝ → U) : Prop :=
  ξ 0 ∈ Ξ₀ ∧ ξ 1 ∈ Ξ₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Uadm) ∧
    IsPiecewiseContinuousOn u (Icc (0 : ℝ) 1) ∧ IsRefTrajectory f g (ξ 0) ξ u

/-- Definitional characterization of `IsRefAdmissible`. -/
theorem isRefAdmissible_def [TopologicalSpace U] (f : ℝ → E → E) (g : ℝ → E → U → E)
    (Ξ₀ Ξ₁ : Set E) (Uadm : Set U) (ξ : ℝ → E) (u : ℝ → U) :
    IsRefAdmissible f g Ξ₀ Ξ₁ Uadm ξ u =
      (ξ 0 ∈ Ξ₀ ∧ ξ 1 ∈ Ξ₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Uadm) ∧
        IsPiecewiseContinuousOn u (Icc (0 : ℝ) 1) ∧ IsRefTrajectory f g (ξ 0) ξ u) :=
  rfl

/-- Single missed-thrust outage interval `[τ₁ ω, τ₂ ω)` for realization `ω`. -/
def singleOutageSet {Ω : Type*} (τ₁ τ₂ : Ω → ℝ) (ω : Ω) : Set ℝ :=
  Ico (τ₁ ω) (τ₂ ω)

/-- Multi-event missed-thrust outage union `⋃ i : ℕ, [τ (2*i + 1) ω, τ (2*i + 2) ω)` for an
increasing schedule `τ : ℕ → Ω → ℝ`. -/
def multiOutageSet {Ω : Type*} (τ : ℕ → Ω → ℝ) (ω : Ω) : Set ℝ :=
  ⋃ i : ℕ, Ico (τ (2 * i + 1) ω) (τ (2 * i + 2) ω)

/-- Active thrust availability set `[0, 1] \ outageSet` on the normalized horizon `[0, 1]`. -/
def availSet (outage : Set ℝ) : Set ℝ :=
  Icc (0 : ℝ) 1 \ outage

/-- Definitional characterization of `singleOutageSet`. -/
theorem singleOutageSet_def {Ω : Type*} (τ₁ τ₂ : Ω → ℝ) (ω : Ω) :
    singleOutageSet τ₁ τ₂ ω = Ico (τ₁ ω) (τ₂ ω) :=
  rfl

/-- Definitional characterization of `multiOutageSet`. -/
theorem multiOutageSet_def {Ω : Type*} (τ : ℕ → Ω → ℝ) (ω : Ω) :
    multiOutageSet τ ω = ⋃ i : ℕ, Ico (τ (2 * i + 1) ω) (τ (2 * i + 2) ω) :=
  rfl

/-- Definitional characterization of `availSet`. -/
theorem availSet_def (outage : Set ℝ) : availSet outage = Icc (0 : ℝ) 1 \ outage := rfl

@[simp, grind =]
theorem mem_singleOutageSet_iff {Ω : Type*} (τ₁ τ₂ : Ω → ℝ) (ω : Ω) (t : ℝ) :
    t ∈ singleOutageSet τ₁ τ₂ ω ↔ τ₁ ω ≤ t ∧ t < τ₂ ω :=
  Iff.rfl

@[simp, grind =]
theorem mem_multiOutageSet_iff {Ω : Type*} (τ : ℕ → Ω → ℝ) (ω : Ω) (t : ℝ) :
    t ∈ multiOutageSet τ ω ↔ ∃ i : ℕ, τ (2 * i + 1) ω ≤ t ∧ t < τ (2 * i + 2) ω := by
  simp [multiOutageSet]

@[simp, grind =]
theorem mem_availSet_iff (outage : Set ℝ) (t : ℝ) :
    t ∈ availSet outage ↔ t ∈ Icc (0 : ℝ) 1 ∧ t ∉ outage :=
  Iff.rfl

/-- Single-MTE realization integral equation on `[0, 1]`: enforces `0 ≤ τ₁ ≤ τ₂`, state
continuity, Bochner integrability of drift and forcing terms on `[0, 1]`, nominal thrust `uRef` up
to `τ₁`, natural drift on `[τ₁, τ₂]`, and recovery thrust `uω` on `[τ₂, 1]`. -/
def IsSingleMTERealizationTrajectory (f : ℝ → E → E) (g : ℝ → E → U → E) (ξ₀ : E)
    (τ₁ τ₂ : ℝ) (uRef uω : ℝ → U) (ξω : ℝ → E) : Prop :=
  0 ≤ τ₁ ∧ τ₁ ≤ τ₂ ∧
  ContinuousOn ξω (Icc (0 : ℝ) 1) ∧
  IntervalIntegrable (fun s ↦ f s (ξω s)) volume 0 1 ∧
  IntervalIntegrable (fun s ↦ g s (ξω s) (uRef s)) volume 0 1 ∧
  IntervalIntegrable (fun s ↦ g s (ξω s) (uω s)) volume 0 1 ∧
  ∀ t ∈ Icc (0 : ℝ) 1,
    ξω t = ξ₀ + (∫ s in (0 : ℝ)..t, f s (ξω s)) +
      (∫ s in (0 : ℝ)..min τ₁ t, g s (ξω s) (uRef s)) +
      ∫ s in min τ₂ t..t, g s (ξω s) (uω s)

/-- Multi-MTE realization integral equation over finitely many active post-outage intervals
`i < K`, with `0 ≤ τ 1` and strictly increasing `τ` on `Ici 1`. -/
def IsMultiMTERealizationTrajectory (f : ℝ → E → E) (g : ℝ → E → U → E) (ξ₀ : E)
    (τ : ℕ → ℝ) (K : ℕ) (uRef uω : ℝ → U) (ξω : ℝ → E) : Prop :=
  0 ≤ τ 1 ∧ StrictMonoOn τ (Ici 1) ∧
  ContinuousOn ξω (Icc (0 : ℝ) 1) ∧
  IntervalIntegrable (fun s ↦ f s (ξω s)) volume 0 1 ∧
  IntervalIntegrable (fun s ↦ g s (ξω s) (uRef s)) volume 0 1 ∧
  IntervalIntegrable (fun s ↦ g s (ξω s) (uω s)) volume 0 1 ∧
  ∀ t ∈ Icc (0 : ℝ) 1,
    ξω t = ξ₀ + (∫ s in (0 : ℝ)..t, f s (ξω s)) +
      (∫ s in (0 : ℝ)..min (τ 1) t, g s (ξω s) (uRef s)) +
      ∑ i ∈ Finset.range K,
        ∫ s in min (τ (2 * (i + 1))) t..min (τ (2 * (i + 1) + 1)) t, g s (ξω s) (uω s)

/-- Definitional characterization of `IsSingleMTERealizationTrajectory`. -/
theorem isSingleMTERealizationTrajectory_def (f : ℝ → E → E) (g : ℝ → E → U → E) (ξ₀ : E)
    (τ₁ τ₂ : ℝ) (uRef uω : ℝ → U) (ξω : ℝ → E) :
    IsSingleMTERealizationTrajectory f g ξ₀ τ₁ τ₂ uRef uω ξω =
      (0 ≤ τ₁ ∧ τ₁ ≤ τ₂ ∧
      ContinuousOn ξω (Icc (0 : ℝ) 1) ∧
      IntervalIntegrable (fun s ↦ f s (ξω s)) volume 0 1 ∧
      IntervalIntegrable (fun s ↦ g s (ξω s) (uRef s)) volume 0 1 ∧
      IntervalIntegrable (fun s ↦ g s (ξω s) (uω s)) volume 0 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ξω t = ξ₀ + (∫ s in (0 : ℝ)..t, f s (ξω s)) +
          (∫ s in (0 : ℝ)..min τ₁ t, g s (ξω s) (uRef s)) +
          ∫ s in min τ₂ t..t, g s (ξω s) (uω s)) :=
  rfl

/-- Evaluation of a single-MTE realization trajectory at `t = 0`. -/
theorem isSingleMTERealizationTrajectory_zero {f : ℝ → E → E} {g : ℝ → E → U → E} {ξ₀ : E}
    {τ₁ τ₂ : ℝ} {uRef uω : ℝ → U} {ξω : ℝ → E}
    (hξ : IsSingleMTERealizationTrajectory f g ξ₀ τ₁ τ₂ uRef uω ξω) :
    ξω 0 = ξ₀ := by
  have hτ₁ : 0 ≤ τ₁ := hξ.1
  have hτ₁₂ : τ₁ ≤ τ₂ := hξ.2.1
  have h0 := hξ.2.2.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩
  rw [min_eq_right hτ₁, min_eq_right (hτ₁.trans hτ₁₂)] at h0
  simpa using h0

/-- When there is a single MTE (`K = 1` and `1 ≤ τ 3`, matching `τ₃ ω > 1` in Section 2), and
`0 ≤ τ 1` with `StrictMonoOn τ (Ici 1)`, `IsMultiMTERealizationTrajectory` coincides with
`IsSingleMTERealizationTrajectory`. -/
theorem isMultiMTERealizationTrajectory_one_iff {f : ℝ → E → E} {g : ℝ → E → U → E} {ξ₀ : E}
    {τ : ℕ → ℝ} (hτ₁ : 0 ≤ τ 1) (hτ_mono : StrictMonoOn τ (Ici 1)) (hτ₃ : 1 ≤ τ 3)
    (uRef uω : ℝ → U) (ξω : ℝ → E) :
    IsMultiMTERealizationTrajectory f g ξ₀ τ 1 uRef uω ξω ↔
      IsSingleMTERealizationTrajectory f g ξ₀ (τ 1) (τ 2) uRef uω ξω := by
  have hτ₁₂ : τ 1 ≤ τ 2 := (hτ_mono (by simp) (by simp) (by norm_num)).le
  constructor
  · intro h
    refine ⟨h.1, hτ₁₂, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun t ht ↦ ?_⟩
    simpa [Finset.sum_range_one, min_eq_right (ht.2.trans hτ₃)] using h.2.2.2.2.2.2 t ht
  · intro h
    refine ⟨hτ₁, hτ_mono, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun t ht ↦ ?_⟩
    simpa [Finset.sum_range_one, min_eq_right (ht.2.trans hτ₃)] using h.2.2.2.2.2.2 t ht

/-- When the MTE starts strictly after the horizon (`1 < τ₁` and `τ₁ ≤ τ₂`, representing the
nominal realizations `ω ∈ {0, 1}`), and `g (·) (ξ ·) (uω ·)` is interval-integrable on `[0, 1]`,
the single-MTE realization integral equation coincides with the reference integral equation. -/
theorem isSingleMTERealizationTrajectory_iff_isRefTrajectory_of_one_lt
    {f : ℝ → E → E} {g : ℝ → E → U → E} {ξ₀ : E} {τ₁ τ₂ : ℝ}
    (hτ₁ : 1 < τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (uRef uω : ℝ → U) (ξ : ℝ → E)
    (hgω_int : IntervalIntegrable (fun s ↦ g s (ξ s) (uω s)) volume 0 1) :
    IsSingleMTERealizationTrajectory f g ξ₀ τ₁ τ₂ uRef uω ξ ↔
      IsRefTrajectory f g ξ₀ ξ uRef := by
  constructor
  · intro h
    refine ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun t ht ↦ ?_⟩
    have ht1 : t < τ₁ := lt_of_le_of_lt ht.2 hτ₁
    have ht2 : t < τ₂ := lt_of_lt_of_le ht1 hτ₁₂
    simpa [min_eq_right ht1.le, min_eq_right ht2.le] using h.2.2.2.2.2.2 t ht
  · intro h
    refine ⟨(zero_le_one.trans hτ₁.le), hτ₁₂, h.1, h.2.1, h.2.2.1, hgω_int, fun t ht ↦ ?_⟩
    have ht1 : t < τ₁ := lt_of_le_of_lt ht.2 hτ₁
    have ht2 : t < τ₂ := lt_of_lt_of_le ht1 hτ₁₂
    simpa [min_eq_right ht1.le, min_eq_right ht2.le] using h.2.2.2 t ht

/-- On `[0, min 1 τ₁]`, a single-MTE realization trajectory agrees with the reference integral
equation driven by `uRef`. -/
theorem isSingleMTERealizationTrajectory_pre_outage
    {f : ℝ → E → E} {g : ℝ → E → U → E} {ξ₀ : E} {τ₁ τ₂ : ℝ}
    {uRef uω : ℝ → U} {ξω : ℝ → E}
    (hξ : IsSingleMTERealizationTrajectory f g ξ₀ τ₁ τ₂ uRef uω ξω)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (htτ₁ : t ≤ τ₁) :
    ξω t = ξ₀ + (∫ s in (0 : ℝ)..t, f s (ξω s)) + ∫ s in (0 : ℝ)..t, g s (ξω s) (uRef s) := by
  have h := hξ.2.2.2.2.2.2 t ⟨ht0, ht1⟩
  have htτ₂ : t ≤ τ₂ := htτ₁.trans hξ.2.1
  simpa [min_eq_right htτ₁, min_eq_right htτ₂] using h

/-- Derivative of a reference trajectory at any interior point `t ∈ (0, 1)` inside an open
continuity subinterval `s_open ⊆ (0, 1)` where `f (·) (ξ ·)` and `g (·) (ξ ·) (u ·)` are
continuous. -/
theorem hasDerivAt_refTrajectory [CompleteSpace E] {f : ℝ → E → E} {g : ℝ → E → U → E} {ξ₀ : E}
    {ξ : ℝ → E} {u : ℝ → U} (hξ : IsRefTrajectory f g ξ₀ ξ u)
    {s_open : Set ℝ} (hs_open : IsOpen s_open) (hs_sub : s_open ⊆ Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ s_open)
    (hf_cont : ContinuousOn (fun s ↦ f s (ξ s)) s_open)
    (hg_cont : ContinuousOn (fun s ↦ g s (ξ s) (u s)) s_open) :
    HasDerivAt ξ (f t (ξ t) + g t (ξ t) (u t)) t := by
  have hf_int := hξ.2.1
  have hg_int := hξ.2.2.1
  have hf_meas : StronglyMeasurableAtFilter (fun s ↦ f s (ξ s)) (𝓝 t) volume :=
    hf_cont.stronglyMeasurableAtFilter hs_open t ht
  have hg_meas : StronglyMeasurableAtFilter (fun s ↦ g s (ξ s) (u s)) (𝓝 t) volume :=
    hg_cont.stronglyMeasurableAtFilter hs_open t ht
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := hs_sub ht
  have ht_uIcc : t ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht01
  have hdf : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, f r (ξ r)) (f t (ξ t)) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hf_int.mono_set (uIcc_subset_uIcc_left ht_uIcc)) hf_meas
      (hf_cont.continuousAt (hs_open.mem_nhds ht))
  have hdg : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, g r (ξ r) (u r)) (g t (ξ t) (u t)) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hg_int.mono_set (uIcc_subset_uIcc_left ht_uIcc)) hg_meas
      (hg_cont.continuousAt (hs_open.mem_nhds ht))
  have hsum : HasDerivAt
      (fun s ↦ ξ₀ + (∫ r in (0 : ℝ)..s, f r (ξ r)) + ∫ r in (0 : ℝ)..s, g r (ξ r) (u r))
      (f t (ξ t) + g t (ξ t) (u t)) t :=
    (hdf.const_add ξ₀).add hdg
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht01.1 ht01.2] with s hs
  exact hξ.2.2.2 s (Ioo_subset_Icc_self hs)

/-- During the outage interval `(τ₁, τ₂) ∩ (0, 1)`, a single-MTE realization trajectory evolves
strictly under the natural drift dynamics `f t (ξω t)` with zero control forcing. -/
theorem hasDerivAt_singleMTERealization_outage [CompleteSpace E]
    {f : ℝ → E → E} {g : ℝ → E → U → E} {ξ₀ : E} {τ₁ τ₂ : ℝ}
    {uRef uω : ℝ → U} {ξω : ℝ → E}
    (hξ : IsSingleMTERealizationTrajectory f g ξ₀ τ₁ τ₂ uRef uω ξω)
    {t : ℝ} (ht01 : t ∈ Ioo (0 : ℝ) 1) (ht_out : t ∈ Ioo τ₁ τ₂)
    (hf_cont : ContinuousOn (fun s ↦ f s (ξω s)) (Ioo (0 : ℝ) 1)) :
    HasDerivAt ξω (f t (ξω t)) t := by
  have hf_int := hξ.2.2.2.1
  have hf_meas : StronglyMeasurableAtFilter (fun s ↦ f s (ξω s)) (𝓝 t) volume :=
    hf_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht01
  have ht_uIcc : t ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht01
  have hdf : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, f r (ξω r)) (f t (ξω t)) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hf_int.mono_set (uIcc_subset_uIcc_left ht_uIcc)) hf_meas
      (hf_cont.continuousAt (isOpen_Ioo.mem_nhds ht01))
  let c : E := ξ₀ + ∫ r in (0 : ℝ)..τ₁, g r (ξω r) (uRef r)
  have hsum : HasDerivAt (fun s ↦ c + ∫ r in (0 : ℝ)..s, f r (ξω r)) (f t (ξω t)) t :=
    hdf.const_add c
  refine hsum.congr_of_eventuallyEq ?_
  have hinter : Ioo (0 : ℝ) 1 ∩ Ioo τ₁ τ₂ ∈ 𝓝 t :=
    Filter.inter_mem (Ioo_mem_nhds ht01.1 ht01.2) (Ioo_mem_nhds ht_out.1 ht_out.2)
  filter_upwards [hinter] with s hs
  have hs_eq := hξ.2.2.2.2.2.2 s (Ioo_subset_Icc_self hs.1)
  rw [min_eq_left hs.2.1.le, min_eq_right hs.2.2.le] at hs_eq
  simp only [intervalIntegral.integral_same, add_zero] at hs_eq
  rw [hs_eq]
  dsimp [c]
  abel

/-- After the outage ends, at any interior point `t ∈ (τ₂, 1) ∩ (0, 1)` where `f` is continuous
on `(0, 1)` and `g` is continuous on `(0, 1) ∩ (τ₂, ∞)` along `(ξω, uω)`, the single-MTE
realization trajectory evolves under `f t (ξω t) + g t (ξω t) (uω t)`. -/
theorem hasDerivAt_singleMTERealization_recovery [CompleteSpace E]
    {f : ℝ → E → E} {g : ℝ → E → U → E} {ξ₀ : E} {τ₁ τ₂ : ℝ}
    {uRef uω : ℝ → U} {ξω : ℝ → E}
    (hξ : IsSingleMTERealizationTrajectory f g ξ₀ τ₁ τ₂ uRef uω ξω)
    {t : ℝ} (ht01 : t ∈ Ioo (0 : ℝ) 1) (ht_rec : τ₂ < t)
    (hf_cont : ContinuousOn (fun s ↦ f s (ξω s)) (Ioo (0 : ℝ) 1))
    (hg_cont : ContinuousOn (fun s ↦ g s (ξω s) (uω s)) (Ioo (0 : ℝ) 1 ∩ Ioi τ₂)) :
    HasDerivAt ξω (f t (ξω t) + g t (ξω t) (uω t)) t := by
  have hτ₁₂ : τ₁ ≤ τ₂ := hξ.2.1
  have hτ₂ : 0 ≤ τ₂ := hξ.1.trans hτ₁₂
  have hf_int := hξ.2.2.2.1
  have hg_int := hξ.2.2.2.2.2.1
  have hf_meas : StronglyMeasurableAtFilter (fun s ↦ f s (ξω s)) (𝓝 t) volume :=
    hf_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht01
  have hg_meas : StronglyMeasurableAtFilter (fun s ↦ g s (ξω s) (uω s)) (𝓝 t) volume :=
    hg_cont.stronglyMeasurableAtFilter (isOpen_Ioo.inter isOpen_Ioi) t ⟨ht01, ht_rec⟩
  have ht_uIcc : t ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht01
  have hdf : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, f r (ξω r)) (f t (ξω t)) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hf_int.mono_set (uIcc_subset_uIcc_left ht_uIcc)) hf_meas
      (hf_cont.continuousAt (isOpen_Ioo.mem_nhds ht01))
  have hτ₂1 : τ₂ ≤ 1 := ht_rec.le.trans ht01.2.le
  have hτ₂_uIcc : τ₂ ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact ⟨hτ₂, hτ₂1⟩
  have hg_int_rec : IntervalIntegrable (fun s ↦ g s (ξω s) (uω s)) volume τ₂ t :=
    hg_int.mono_set (uIcc_subset_uIcc hτ₂_uIcc ht_uIcc)
  have hdg : HasDerivAt (fun s ↦ ∫ r in τ₂..s, g r (ξω r) (uω r)) (g t (ξω t) (uω t)) t :=
    intervalIntegral.integral_hasDerivAt_right hg_int_rec hg_meas
      (hg_cont.continuousAt ((isOpen_Ioo.inter isOpen_Ioi).mem_nhds ⟨ht01, ht_rec⟩))
  let c : E := ξ₀ + ∫ r in (0 : ℝ)..τ₁, g r (ξω r) (uRef r)
  have hsum : HasDerivAt
      (fun s ↦ c + (∫ r in (0 : ℝ)..s, f r (ξω r)) + ∫ r in τ₂..s, g r (ξω r) (uω r))
      (f t (ξω t) + g t (ξω t) (uω t)) t :=
    (hdf.const_add c).add hdg
  refine hsum.congr_of_eventuallyEq ?_
  have hinter : Ioo (0 : ℝ) 1 ∩ Ioi τ₂ ∈ 𝓝 t :=
    Filter.inter_mem (Ioo_mem_nhds ht01.1 ht01.2) (Ioi_mem_nhds ht_rec)
  filter_upwards [hinter] with s hs
  have hs1 : τ₁ ≤ s := hτ₁₂.trans hs.2.le
  have hs_eq := hξ.2.2.2.2.2.2 s (Ioo_subset_Icc_self hs.1)
  rw [min_eq_left hs1, min_eq_left hs.2.le] at hs_eq
  rw [hs_eq]
  dsimp [c]
  abel

end ReferenceAndRealizationDynamics

section SegmentedUncertaintyAndBilevel

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quantized missed-thrust partition schedule over `N > 0` initiation intervals `E_i` and `M > 0`
quantized duration sub-intervals `E_{i,j}` partitioning `Ωact`: cells are pairwise disjoint,
nonempty, and cover `Ωact`, every pair in `E_i = ⋃ j, E_{i,j}` shares initiation time `τ₁ ≥ 0`,
and every `ω ∈ E_{i,j}` has duration `τ₂ ω - τ₁ ω = (j + 1) * (τS ω / Nω)` and `1 < τ₃ ω`. -/
def IsQuantizedMTESchedule {Ω : Type*} (N M : ℕ) (Ωact : Set Ω) (Epart : Fin N → Fin M → Set Ω)
    (τ₁ τ₂ τ₃ τS : Ω → ℝ) (Nω : Ω → ℕ) : Prop :=
  0 < N ∧ 0 < M ∧
  Pairwise (fun p q : Fin N × Fin M ↦ Disjoint (Epart p.1 p.2) (Epart q.1 q.2)) ∧
  (⋃ i : Fin N, ⋃ j : Fin M, Epart i j) = Ωact ∧
  (∀ i j, (Epart i j).Nonempty) ∧
  (∀ i j₁ j₂, ∀ ω₀ ∈ Epart i j₁, ∀ ω₁ ∈ Epart i j₂, τ₁ ω₀ = τ₁ ω₁) ∧
  (∀ i j, ∀ ω ∈ Epart i j, 0 ≤ τ₁ ω ∧ 0 < τS ω ∧ 0 < Nω ω ∧
    τ₂ ω - τ₁ ω = ((j.1 + 1 : ℕ) : ℝ) * (τS ω / (Nω ω : ℝ)) ∧ 1 < τ₃ ω)

/-- Definitional characterization of `IsQuantizedMTESchedule`. -/
theorem isQuantizedMTESchedule_def {Ω : Type*} (N M : ℕ) (Ωact : Set Ω)
    (Epart : Fin N → Fin M → Set Ω) (τ₁ τ₂ τ₃ τS : Ω → ℝ) (Nω : Ω → ℕ) :
    IsQuantizedMTESchedule N M Ωact Epart τ₁ τ₂ τ₃ τS Nω =
      (0 < N ∧ 0 < M ∧
      Pairwise (fun p q : Fin N × Fin M ↦ Disjoint (Epart p.1 p.2) (Epart q.1 q.2)) ∧
      (⋃ i : Fin N, ⋃ j : Fin M, Epart i j) = Ωact ∧
      (∀ i j, (Epart i j).Nonempty) ∧
      (∀ i j₁ j₂, ∀ ω₀ ∈ Epart i j₁, ∀ ω₁ ∈ Epart i j₂, τ₁ ω₀ = τ₁ ω₁) ∧
      (∀ i j, ∀ ω ∈ Epart i j, 0 ≤ τ₁ ω ∧ 0 < τS ω ∧ 0 < Nω ω ∧
        τ₂ ω - τ₁ ω = ((j.1 + 1 : ℕ) : ℝ) * (τS ω / (Nω ω : ℝ)) ∧ 1 < τ₃ ω)) :=
  rfl

/-- Under `IsQuantizedMTESchedule`, every realization `ω ∈ Epart i j` experiences a strictly
positive missed-thrust duration `τ₂ ω - τ₁ ω > 0`. -/
theorem mte_duration_pos_of_isQuantizedMTESchedule {Ω : Type*} {N M : ℕ} {Ωact : Set Ω}
    {Epart : Fin N → Fin M → Set Ω} {τ₁ τ₂ τ₃ τS : Ω → ℝ} {Nω : Ω → ℕ}
    (hsched : IsQuantizedMTESchedule N M Ωact Epart τ₁ τ₂ τ₃ τS Nω)
    {i : Fin N} {j : Fin M} {ω : Ω} (hω : ω ∈ Epart i j) :
    0 < τ₂ ω - τ₁ ω := by
  obtain ⟨-, hτS, hN, hdur, -⟩ := hsched.2.2.2.2.2.2 i j ω hω
  rw [hdur]
  positivity

/-- Lower-level feasibility of a realization pair `(ξω, uω)` given a nominal control `uRef`
and MTE times `(τ₁, τ₂)` on `[0, 1]`, enforcing boundary constraints, piecewise-continuous
admissible control, zero thruster output during outage `[τ₁, τ₂)`, and single-MTE dynamics. -/
def IsFollowerMTEFeasible [TopologicalSpace U] [Zero U]
    (f : ℝ → E → E) (g : ℝ → E → U → E) (Ξ₀ Ξ₁ : Set E) (Uω : Set U)
    (ξ₀ : E) (τ₁ τ₂ : ℝ) (uRef : ℝ → U) (ξω : ℝ → E) (uω : ℝ → U) : Prop :=
  ξω 0 ∈ Ξ₀ ∧ ξω 1 ∈ Ξ₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, uω t ∈ Uω) ∧
    IsPiecewiseContinuousOn uω (Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Ico τ₁ τ₂, uω t = 0) ∧
    IsSingleMTERealizationTrajectory f g ξ₀ τ₁ τ₂ uRef uω ξω

/-- Definitional characterization of `IsFollowerMTEFeasible`. -/
theorem isFollowerMTEFeasible_def [TopologicalSpace U] [Zero U]
    (f : ℝ → E → E) (g : ℝ → E → U → E) (Ξ₀ Ξ₁ : Set E)
    (Uω : Set U) (ξ₀ : E) (τ₁ τ₂ : ℝ) (uRef : ℝ → U) (ξω : ℝ → E) (uω : ℝ → U) :
    IsFollowerMTEFeasible f g Ξ₀ Ξ₁ Uω ξ₀ τ₁ τ₂ uRef ξω uω =
      (ξω 0 ∈ Ξ₀ ∧ ξω 1 ∈ Ξ₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, uω t ∈ Uω) ∧
        IsPiecewiseContinuousOn uω (Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Ico τ₁ τ₂, uω t = 0) ∧
        IsSingleMTERealizationTrajectory f g ξ₀ τ₁ τ₂ uRef uω ξω) :=
  rfl

/-- Bi-level missed-thrust optimal control feasibility (`eq:mte bi-level optimal control problem`):
`(ξRef, uRef)` is an admissible nominal reference trajectory, and for each realization `ω ∈ Ω`,
`(ξω ω, uω ω)` is an integrable follower-feasible recovery pair minimizing the follower Bolza cost
`Dynamics.bolzaCost (Lω ξRef uRef) (φω (ξRef 1)) 0 1` over all integrable follower-feasible pairs.
-/
def IsBilevelMTEFeasible {Ω : Type*} [TopologicalSpace U] [Zero U]
    (f : ℝ → E → E) (g : ℝ → E → U → E) (Ξ₀ Ξ₁ : Set E) (Uref : Set U) (Uω : Ω → Set U)
    (τ₁ τ₂ : Ω → ℝ) (Lω : (ℝ → E) → (ℝ → U) → ℝ → E → U → ℝ) (φω : E → E → ℝ)
    (ξRef : ℝ → E) (uRef : ℝ → U) (ξω : Ω → ℝ → E) (uω : Ω → ℝ → U) : Prop :=
  IsRefAdmissible f g Ξ₀ Ξ₁ Uref ξRef uRef ∧
    ∀ ω : Ω, IsFollowerMTEFeasible f g Ξ₀ Ξ₁ (Uω ω) (ξRef 0) (τ₁ ω) (τ₂ ω) uRef (ξω ω) (uω ω) ∧
      IntervalIntegrable (fun s ↦ Lω ξRef uRef s (ξω ω s) (uω ω s)) volume 0 1 ∧
      ∀ ξ' u', IsFollowerMTEFeasible f g Ξ₀ Ξ₁ (Uω ω) (ξRef 0) (τ₁ ω) (τ₂ ω) uRef ξ' u' →
        IntervalIntegrable (fun s ↦ Lω ξRef uRef s (ξ' s) (u' s)) volume 0 1 →
        Dynamics.bolzaCost (Lω ξRef uRef) (φω (ξRef 1)) 0 1 (ξω ω) (uω ω) ≤
          Dynamics.bolzaCost (Lω ξRef uRef) (φω (ξRef 1)) 0 1 ξ' u'

/-- Global bi-level optimality of `(ξRef, uRef, ξω, uω)` minimizing the integrable upper-level
Bolza cost `Dynamics.bolzaCost Lref φref 0 1 ξRef uRef` over all integrable bi-level feasible
solutions. -/
def IsBilevelMTEOptimal {Ω : Type*} [TopologicalSpace U] [Zero U]
    (f : ℝ → E → E) (g : ℝ → E → U → E) (Ξ₀ Ξ₁ : Set E) (Uref : Set U) (Uω : Ω → Set U)
    (τ₁ τ₂ : Ω → ℝ) (Lref : ℝ → E → U → ℝ) (φref : E → ℝ)
    (Lω : (ℝ → E) → (ℝ → U) → ℝ → E → U → ℝ) (φω : E → E → ℝ)
    (ξRef : ℝ → E) (uRef : ℝ → U) (ξω : Ω → ℝ → E) (uω : Ω → ℝ → U) : Prop :=
  IsBilevelMTEFeasible f g Ξ₀ Ξ₁ Uref Uω τ₁ τ₂ Lω φω ξRef uRef ξω uω ∧
    IntervalIntegrable (fun s ↦ Lref s (ξRef s) (uRef s)) volume 0 1 ∧
    ∀ ξRef' uRef' ξω' uω',
      IsBilevelMTEFeasible f g Ξ₀ Ξ₁ Uref Uω τ₁ τ₂ Lω φω ξRef' uRef' ξω' uω' →
        IntervalIntegrable (fun s ↦ Lref s (ξRef' s) (uRef' s)) volume 0 1 →
        Dynamics.bolzaCost Lref φref 0 1 ξRef uRef ≤
          Dynamics.bolzaCost Lref φref 0 1 ξRef' uRef'

/-- Concrete non-vacuity witness on `ℝ` showing joint satisfiability of `IsRefTrajectory` and
`IsSingleMTERealizationTrajectory` with `f s x = 0`, `g s x u = u`, constant nominal thrust
`uRef = 1`, outage `[1/4, 1/2)`, and recovery thrust `uω = 3/2` restoring `ξω 1 = ξRef 1 = 1`. -/
theorem exists_ref_and_singleMTE_realization_witness :
    ∃ (ξRef ξω : ℝ → ℝ) (uRef uω : ℝ → ℝ),
      IsRefTrajectory (fun _ _ ↦ 0) (fun _ _ u ↦ u) 0 ξRef uRef ∧
      IsSingleMTERealizationTrajectory (fun _ _ ↦ 0) (fun _ _ u ↦ u) 0 (1 / 4) (1 / 2)
        uRef uω ξω ∧
      ξRef 1 = 1 ∧ ξω 1 = 1 ∧ ξω (1 / 2) = 1 / 4 := by
  let ξRef : ℝ → ℝ := fun t ↦ t
  let uRef : ℝ → ℝ := fun _ ↦ 1
  let uω : ℝ → ℝ := fun _ ↦ 3 / 2
  let ξω : ℝ → ℝ := fun t ↦ min (1 / 4) t + (3 / 2) * (t - min (1 / 2) t)
  have hξ_cont : ContinuousOn ξω (Icc (0 : ℝ) 1) :=
    ((continuous_const.min continuous_id).add
      (continuous_const.mul (continuous_id.sub (continuous_const.min continuous_id)))).continuousOn
  refine ⟨ξRef, ξω, uRef, uω, ?_, ?_, rfl, ?_, ?_⟩
  · refine ⟨continuousOn_id, intervalIntegrable_const, intervalIntegrable_const, fun t _ ↦ ?_⟩
    simp [ξRef, uRef]
  · refine ⟨by norm_num, by norm_num, hξ_cont, intervalIntegrable_const,
      intervalIntegrable_const, intervalIntegrable_const, fun t _ ↦ ?_⟩
    simp only [ξω, uRef, uω, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      zero_add]
    ring
  · dsimp [ξω]; norm_num
  · dsimp [ξω]; norm_num

/-- Non-vacuity witness for `IsQuantizedMTESchedule` partitioning `(0, 1) ⊂ ℝ` into `2 × 2`
disjoint nonempty cells `E_{i,j}` with shared initiation time `τ₁` on `E_i` and quantized duration
`(j + 1) * (1 / 8)`. -/
theorem exists_quantizedMTESchedule_witness :
    let Epart : Fin 2 → Fin 2 → Set ℝ := fun i j ↦
      if i = 0 then (if j = 0 then Ioo 0 (1 / 4) else Ico (1 / 4) (1 / 2))
      else (if j = 0 then Ico (1 / 2) (3 / 4) else Ico (3 / 4) 1)
    let τ₁ : ℝ → ℝ := fun ω ↦ if ω < 1 / 2 then 1 / 8 else 3 / 8
    let τ₂ : ℝ → ℝ := fun ω ↦
      τ₁ ω + (if ω ∈ Ioo 0 (1 / 4) ∪ Ico (1 / 2) (3 / 4) then 1 / 8 else 1 / 4)
    IsQuantizedMTESchedule 2 2 (Ioo (0 : ℝ) 1) Epart τ₁ τ₂ (fun _ ↦ 2) (fun _ ↦ 1 / 4)
      (fun _ ↦ 2) := by
  intro Epart τ₁ τ₂
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hE00 : Epart 0 0 = Ioo 0 (1 / 4) := rfl
  have hE01 : Epart 0 1 = Ico (1 / 4) (1 / 2) := rfl
  have hE10 : Epart 1 0 = Ico (1 / 2) (3 / 4) := rfl
  have hE11 : Epart 1 1 = Ico (3 / 4) 1 := rfl
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    rw [disjoint_left]
    intro ω hωp hωq
    rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
    rcases hfin2 i₁ with rfl | rfl <;> rcases hfin2 j₁ with rfl | rfl <;>
      rcases hfin2 i₂ with rfl | rfl <;> rcases hfin2 j₂ with rfl | rfl
    all_goals
      try exact hpq rfl
    all_goals
      rw [hE00, hE01, hE10, hE11] at *
    all_goals
      simp only [mem_Ioo, mem_Ico] at hωp hωq
      linarith
  · ext ω
    simp only [mem_iUnion, mem_Ioo]
    constructor
    · rintro ⟨i, j, h⟩
      rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
      · rw [hE00, mem_Ioo] at h; exact ⟨h.1, by linarith [h.2]⟩
      · rw [hE01, mem_Ico] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · rw [hE10, mem_Ico] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · rw [hE11, mem_Ico] at h; exact ⟨by linarith [h.1], h.2⟩
    · rintro ⟨h0, h1⟩
      rcases lt_or_ge ω (1 / 4) with hq | hq
      · refine ⟨0, 0, ?_⟩; rw [hE00]; exact ⟨h0, hq⟩
      · rcases lt_or_ge ω (1 / 2) with hh | hh
        · refine ⟨0, 1, ?_⟩; rw [hE01]; exact ⟨hq, hh⟩
        · rcases lt_or_ge ω (3 / 4) with ht | ht
          · refine ⟨1, 0, ?_⟩; rw [hE10]; exact ⟨hh, ht⟩
          · refine ⟨1, 1, ?_⟩; rw [hE11]; exact ⟨ht, h1⟩
  · intro i j
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · rw [hE00]; exact ⟨1 / 8, by norm_num⟩
    · rw [hE01]; exact ⟨1 / 4, by norm_num⟩
    · rw [hE10]; exact ⟨1 / 2, by norm_num⟩
    · rw [hE11]; exact ⟨3 / 4, by norm_num⟩
  · intro i j₁ j₂ ω₀ h₀ ω₁ h₁
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j₁ with rfl | rfl <;>
      rcases hfin2 j₂ with rfl | rfl
    · rw [hE00, mem_Ioo] at h₀ h₁; dsimp [τ₁]; split_ifs <;> linarith
    · rw [hE00, mem_Ioo] at h₀; rw [hE01, mem_Ico] at h₁; dsimp [τ₁]; split_ifs <;> linarith
    · rw [hE01, mem_Ico] at h₀; rw [hE00, mem_Ioo] at h₁; dsimp [τ₁]; split_ifs <;> linarith
    · rw [hE01, mem_Ico] at h₀ h₁; dsimp [τ₁]; split_ifs <;> linarith
    · rw [hE10, mem_Ico] at h₀ h₁; dsimp [τ₁]; split_ifs <;> linarith
    · rw [hE10, mem_Ico] at h₀; rw [hE11, mem_Ico] at h₁; dsimp [τ₁]; split_ifs <;> linarith
    · rw [hE11, mem_Ico] at h₀; rw [hE10, mem_Ico] at h₁; dsimp [τ₁]; split_ifs <;> linarith
    · rw [hE11, mem_Ico] at h₀ h₁; dsimp [τ₁]; split_ifs <;> linarith
  · intro i j ω h
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · rw [hE00, mem_Ioo] at h
      refine ⟨by dsimp [τ₁]; split_ifs <;> linarith, by norm_num, by norm_num, ?_, by norm_num⟩
      dsimp [τ₂]; split_ifs with hm
      · ring
      · exact absurd (Or.inl h) hm
    · rw [hE01, mem_Ico] at h
      refine ⟨by dsimp [τ₁]; split_ifs <;> linarith, by norm_num, by norm_num, ?_, by norm_num⟩
      dsimp [τ₂]; split_ifs with hm
      · exfalso; rcases hm with hm | hm <;> linarith [hm.1, hm.2]
      · ring
    · rw [hE10, mem_Ico] at h
      refine ⟨by dsimp [τ₁]; split_ifs <;> linarith, by norm_num, by norm_num, ?_, by norm_num⟩
      dsimp [τ₂]; split_ifs with hm
      · ring
      · exact absurd (Or.inr h) hm
    · rw [hE11, mem_Ico] at h
      refine ⟨by dsimp [τ₁]; split_ifs <;> linarith, by norm_num, by norm_num, ?_, by norm_num⟩
      dsimp [τ₂]; split_ifs with hm
      · exfalso; rcases hm with hm | hm <;> linarith [hm.1, hm.2]
      · ring

/-- **Joint intended-domain controlled witness for `IsBilevelMTEOptimal`**: on `[0, 1]` with nonzero
exponential drift `f s x = x`, `g s x u = u`, initial state `Ξ₀ = {0}`, target `Ξ₁ = Ici 1`,
unconstrained admissible control `Uref = Uω = univ`, single outage `[1/4, 1/2)`, upper cost
`(u - 1)²`, and lower tracking cost `(u - uRef)²`, the constant nominal burn `uRef = 1`
(`ξRef t = exp t - 1`) together with `uω = 0` on `[1/4, 1/2)` and `uω = 1` elsewhere satisfies
`IsBilevelMTEOptimal` and strictly diverges at `t = 1/2`. -/
theorem exists_bilevelMTE_controlled_witness :
    let f : ℝ → ℝ → ℝ := fun _ x ↦ x
    let g : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ u
    let Ξ₀ : Set ℝ := {0}
    let Ξ₁ : Set ℝ := Ici 1
    let Lref : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ (u - 1) ^ 2
    let Lω : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ := fun _ uRef' t _ u ↦ (u - uRef' t) ^ 2
    let τ₁ : PUnit → ℝ := fun _ ↦ 1 / 4
    let τ₂ : PUnit → ℝ := fun _ ↦ 1 / 2
    let ξRef : ℝ → ℝ := fun t ↦ Real.exp t - 1
    let uRef : ℝ → ℝ := fun _ ↦ 1
    let uω : PUnit → ℝ → ℝ := fun _ t ↦ if t ∈ Ico (1 / 4 : ℝ) (1 / 2) then 0 else 1
    let ξω : PUnit → ℝ → ℝ := fun _ t ↦
      if t < 1 / 4 then Real.exp t - 1
      else if t < 1 / 2 then (Real.exp (1 / 4) - 1) * Real.exp (t - 1 / 4)
      else (Real.exp (1 / 4) - 1) * Real.exp (t - 1 / 4) + (Real.exp (t - 1 / 2) - 1)
    IsBilevelMTEOptimal f g Ξ₀ Ξ₁ Set.univ (fun _ ↦ Set.univ) τ₁ τ₂ Lref (fun _ ↦ 0)
        Lω (fun _ _ ↦ 0) ξRef uRef ξω uω ∧
      ξω PUnit.unit (1 / 2) < ξRef (1 / 2) := by
  intro f g Ξ₀ Ξ₁ Lref Lω τ₁ τ₂ ξRef uRef uω ξω
  have hRef_eq : ∀ t : ℝ, ξRef t =
      0 + (∫ s in (0 : ℝ)..t, f s (ξRef s)) + ∫ s in (0 : ℝ)..t, g s (ξRef s) (uRef s) := by
    intro t
    have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt ξRef (Real.exp s) s := fun s _ ↦ by
      simpa [ξRef] using (Real.hasDerivAt_exp s).sub_const 1
    have hint1 : IntervalIntegrable (fun s ↦ f s (ξRef s)) volume 0 t :=
      (Real.continuous_exp.sub continuous_const).intervalIntegrable 0 t
    have hint2 : IntervalIntegrable (fun s ↦ g s (ξRef s) (uRef s)) volume 0 t :=
      intervalIntegrable_const
    have hftc : ∫ s in (0 : ℝ)..t, Real.exp s = ξRef t - 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Real.continuous_exp.intervalIntegrable 0 t)]
      simp [ξRef]
    have hsum : (∫ s in (0 : ℝ)..t, f s (ξRef s)) + ∫ s in (0 : ℝ)..t, g s (ξRef s) (uRef s) =
        ∫ s in (0 : ℝ)..t, Real.exp s := by
      rw [← intervalIntegral.integral_add hint1 hint2]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [f, g, ξRef, uRef]
    linarith
  have hRef_traj : IsRefTrajectory f g (ξRef 0) ξRef uRef := by
    have h0 : ξRef 0 = 0 := by simp [ξRef]
    rw [h0]
    exact ⟨(Real.continuous_exp.sub continuous_const).continuousOn,
      (Real.continuous_exp.sub continuous_const).intervalIntegrable 0 1,
      intervalIntegrable_const, fun t _ ↦ hRef_eq t⟩
  have hRef_mem1 : ξRef 1 ∈ Ξ₁ := by
    change 1 ≤ Real.exp 1 - 1
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hRef_adm : IsRefAdmissible f g Ξ₀ Ξ₁ Set.univ ξRef uRef :=
    ⟨by simp [Ξ₀, ξRef], hRef_mem1, fun _ _ ↦ trivial,
      isPiecewiseContinuousOn_of_continuousOn continuousOn_const, hRef_traj⟩
  let c₁ : ℝ := Real.exp (1 / 4) - 1
  let fMid0 : ℝ → ℝ := fun t ↦ Real.exp t - 1
  let fMid1 : ℝ → ℝ := fun t ↦ c₁ * Real.exp (t - 1 / 4)
  let fMid2 : ℝ → ℝ := fun t ↦ c₁ * Real.exp (t - 1 / 4) + (Real.exp (t - 1 / 2) - 1)
  have hfMid0_cont : Continuous fMid0 := Real.continuous_exp.sub continuous_const
  have hfMid1_cont : Continuous fMid1 :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.sub continuous_const))
  have hfMid2_cont : Continuous fMid2 :=
    hfMid1_cont.add ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).sub
      continuous_const)
  have hω_cont_mid : Continuous (fun t : ℝ ↦ if t < 1 / 2 then fMid1 t else fMid2 t) := by
    rw [← continuousOn_univ, ← Iic_union_Ici (a := (1 / 2 : ℝ))]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · refine hfMid1_cont.continuousOn.congr fun t ht ↦ ?_
      split_ifs with hlt
      · rfl
      · have heq : t = 1 / 2 := le_antisymm (mem_Iic.mp ht) (not_lt.mp hlt)
        simp [heq, fMid1, fMid2]
    · refine hfMid2_cont.continuousOn.congr fun t ht ↦ ?_
      exact ite_eq_right_iff.mpr fun hlt ↦ absurd (mem_Ici.mp ht) (not_le.mpr hlt)
  have hω_cont : Continuous (ξω PUnit.unit) := by
    change Continuous (fun t : ℝ ↦
      if t < 1 / 4 then fMid0 t
      else if t < 1 / 2 then fMid1 t else fMid2 t)
    rw [← continuousOn_univ, ← Iic_union_Ici (a := (1 / 4 : ℝ))]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · refine hfMid0_cont.continuousOn.congr fun t ht ↦ ?_
      split_ifs with hlt₁ hlt₂
      · rfl
      · have heq : t = 1 / 4 := le_antisymm (mem_Iic.mp ht) (not_lt.mp hlt₁)
        simp [heq, fMid0, fMid1, c₁]
      · exfalso; linarith [mem_Iic.mp ht]
    · refine hω_cont_mid.continuousOn.congr fun t ht ↦ ?_
      exact ite_eq_right_iff.mpr fun hlt ↦ absurd (mem_Ici.mp ht) (not_le.mpr hlt)
  have hω_deriv_fun : ∀ s : ℝ,
      s ∉ ({1 / 4, 1 / 2} : Finset ℝ) →
      HasDerivAt (ξω PUnit.unit) (f s (ξω PUnit.unit s) +
        (if s < 1 / 4 then 1 else if s < 1 / 2 then 0 else 1)) s := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rcases lt_or_gt_of_ne hs.1 with hs1 | hs1
    · have hd : HasDerivAt (fun r ↦ Real.exp r - 1) (Real.exp s) s :=
        (Real.hasDerivAt_exp s).sub_const 1
      refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Iio_mem_nhds hs1] with r hr
        dsimp [ξω]; split_ifs <;> linarith [mem_Iio.mp hr]
      · dsimp [f, ξω]; split_ifs <;> linarith
    · rcases lt_or_gt_of_ne hs.2 with hs2 | hs2
      · have hd : HasDerivAt (fun r ↦ c₁ * Real.exp (r - 1 / 4)) (c₁ * Real.exp (s - 1 / 4)) s := by
          simpa using ((Real.hasDerivAt_exp (s - 1 / 4)).comp s
            ((hasDerivAt_id s).sub_const (1 / 4))).const_mul c₁
        refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [Ioo_mem_nhds hs1 hs2] with r hr
          dsimp [ξω, c₁]; split_ifs <;> linarith [hr.1, hr.2]
        · dsimp [f, ξω, c₁]; split_ifs <;> linarith
      · have hd1 : HasDerivAt (fun r ↦ c₁ * Real.exp (r - 1 / 4))
            (c₁ * Real.exp (s - 1 / 4)) s := by
          simpa using ((Real.hasDerivAt_exp (s - 1 / 4)).comp s
            ((hasDerivAt_id s).sub_const (1 / 4))).const_mul c₁
        have hd2 : HasDerivAt (fun r ↦ Real.exp (r - 1 / 2) - 1) (Real.exp (s - 1 / 2)) s := by
          simpa using ((Real.hasDerivAt_exp (s - 1 / 2)).comp s
            ((hasDerivAt_id s).sub_const (1 / 2))).sub_const 1
        refine ((hd1.add hd2).congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [Ioi_mem_nhds hs2] with r hr
          dsimp [ξω, c₁]; split_ifs <;> linarith [mem_Ioi.mp hr]
        · dsimp [f, ξω, c₁]; split_ifs <;> linarith
  let step : ℝ → ℝ := fun s ↦ if s < 1 / 4 then 1 else if s < 1 / 2 then 0 else 1
  have hstep_meas : Measurable step :=
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hstep_int : ∀ a b : ℝ, IntervalIntegrable step volume a b :=
    fun a b ↦ (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      hstep_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ by
        dsimp [step]; split_ifs <;> norm_num)
  have huω_meas : Measurable (uω PUnit.unit) :=
    Measurable.ite measurableSet_Ico measurable_const measurable_const
  have huω_int : ∀ a b : ℝ, IntervalIntegrable (uω PUnit.unit) volume a b :=
    fun a b ↦ (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      huω_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ by
        dsimp [uω]; split_ifs <;> norm_num)
  have hω_int_rhs : ∀ t : ℝ, IntervalIntegrable (fun s ↦
      f s (ξω PUnit.unit s) + step s) volume 0 t :=
    fun t ↦ (hω_cont.intervalIntegrable 0 t).add (hstep_int 0 t)
  have hω_ftc : ∀ t ∈ Icc (0 : ℝ) 1,
      ξω PUnit.unit t = (∫ s in (0 : ℝ)..t, f s (ξω PUnit.unit s)) +
        ∫ s in (0 : ℝ)..t, step s := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
      (F := ({1 / 4, 1 / 2} : Finset ℝ)) hω_cont.continuousOn (fun s hs ↦ hω_deriv_fun s hs.2)
      (hω_int_rhs t)
    have h0 : ξω PUnit.unit 0 = 0 := by simp [ξω]
    rw [h0, sub_zero,
      intervalIntegral.integral_add (hω_cont.intervalIntegrable 0 t) (hstep_int 0 t)] at hftc
    exact hftc.symm
  have hstep_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..t, step s) =
        (∫ s in (0 : ℝ)..min (1 / 4) t, (1 : ℝ)) +
          ∫ s in min (1 / 2) t..t, uω PUnit.unit s := by
    intro t ht
    have h14_sub : ∫ s in (0 : ℝ)..min (1 / 4) t, step s =
        ∫ s in (0 : ℝ)..min (1 / 4) t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hmin : 0 ≤ min (1 / 4 : ℝ) t := le_min (by norm_num) ht.1
      rw [uIoc_of_le hmin]
      have hne : ∀ᵐ s : ℝ, s ≠ min (1 / 4 : ℝ) t := by simp [ae_iff]
      filter_upwards [hne] with s hne hs
      have hlt : s < 1 / 4 := (hs.2.lt_of_ne hne).trans_le (min_le_left _ _)
      dsimp [step]; exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    have h24_sub : ∫ s in min (1 / 4) t..min (1 / 2) t, step s = 0 := by
      rcases le_or_gt t (1 / 4) with ht14 | ht14
      · have hmin1 : min (1 / 4 : ℝ) t = t := min_eq_right ht14
        have hmin2 : min (1 / 2 : ℝ) t = t := min_eq_right (ht14.trans (by norm_num))
        rw [hmin1, hmin2, intervalIntegral.integral_same]
      · have hmin1 : min (1 / 4 : ℝ) t = 1 / 4 := min_eq_left ht14.le
        have hmin12 : min (1 / 4 : ℝ) t ≤ min (1 / 2 : ℝ) t := min_le_min_right t (by norm_num)
        rw [← intervalIntegral.integral_zero (a := min (1 / 4) t) (b := min (1 / 2) t)]
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hmin12]
        have hne : ∀ᵐ s : ℝ, s ≠ min (1 / 2 : ℝ) t := by simp [ae_iff]
        filter_upwards [hne] with s hne hs
        have hgt : 1 / 4 < s := hmin1 ▸ hs.1
        have hlt : s < 1 / 2 := (hs.2.lt_of_ne hne).trans_le (min_le_left _ _)
        dsimp [step]
        split_ifs <;> linarith
    have hrec_sub : ∫ s in min (1 / 2) t..t, step s = ∫ s in min (1 / 2) t..t, uω PUnit.unit s := by
      rcases le_or_gt t (1 / 2) with ht12 | ht12
      · rw [min_eq_right ht12, intervalIntegral.integral_same, intervalIntegral.integral_same]
      · refine intervalIntegral.integral_congr ?_
        intro s hs
        rw [uIcc_of_le (min_le_right _ _), min_eq_left ht12.le] at hs
        have h2 : ¬ s < 1 / 2 := by linarith [hs.1]
        dsimp [step, uω]
        split_ifs with ha hb hc <;> first | rfl | linarith | exact absurd hc.2 h2
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hstep_int 0 (min (1 / 4) t)) (hstep_int (min (1 / 4) t) (min (1 / 2) t))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hstep_int 0 (min (1 / 2) t)) (hstep_int (min (1 / 2) t) t)
    linarith
  have hω_mem1 : ξω PUnit.unit 1 ∈ Ξ₁ := by
    have hexp_gt : (5 / 4 : ℝ) < Real.exp (1 / 4) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 4 : ℝ) ≠ 0)]
    have h12 : (Real.exp (1 / 4)) ^ 2 = Real.exp (1 / 2) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h34 : (Real.exp (1 / 4)) ^ 3 = Real.exp (3 / 4) := by
      rw [← Real.exp_nat_mul]; norm_num
    change (1 : ℝ) ≤ ξω PUnit.unit 1
    dsimp [ξω]
    split_ifs
    · linarith
    · linarith
    · have h12_gt : (25 / 16 : ℝ) < Real.exp (1 / 2) := by rw [← h12]; nlinarith
      have h34_gt : (125 / 64 : ℝ) < Real.exp (3 / 4) := by
        rw [← h34]
        nlinarith [Real.exp_pos (1 / 4)]
      have hexp14 : (1 / 4 : ℝ) < Real.exp (1 / 4) - 1 := by linarith
      have hmul : (1 / 4 : ℝ) * (125 / 64) < (Real.exp (1 / 4) - 1) * Real.exp (3 / 4) := by
        nlinarith [Real.exp_pos (3 / 4)]
      norm_num [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hmul ⊢
      linarith
  have huω_pc : IsPiecewiseContinuousOn (uω PUnit.unit) (Icc (0 : ℝ) 1) := by
    refine ⟨({1 / 4, 1 / 2} : Finset ℝ), fun t ht ↦ ?_⟩
    simp only [mem_sdiff, mem_Icc, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      not_or] at ht
    rcases lt_or_gt_of_ne ht.2.1 with h14 | h14
    · have hev : (fun r : ℝ ↦ if r ∈ Ico (1 / 4 : ℝ) (1 / 2) then (0 : ℝ) else 1) =ᶠ[𝓝 t]
          fun _ ↦ 1 := by
        filter_upwards [Iio_mem_nhds h14] with r hr
        split_ifs with hm
        · linarith [hm.1, mem_Iio.mp hr]
        · rfl
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · rcases lt_or_gt_of_ne ht.2.2 with h12 | h12
      · have hev : (fun r : ℝ ↦ if r ∈ Ico (1 / 4 : ℝ) (1 / 2) then (0 : ℝ) else 1) =ᶠ[𝓝 t]
            fun _ ↦ 0 := by
          filter_upwards [Ioo_mem_nhds h14 h12] with r hr
          split_ifs with hm
          · rfl
          · exfalso; exact hm ⟨hr.1.le, hr.2⟩
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
      · have hev : (fun r : ℝ ↦ if r ∈ Ico (1 / 4 : ℝ) (1 / 2) then (0 : ℝ) else 1) =ᶠ[𝓝 t]
            fun _ ↦ 1 := by
          filter_upwards [Ioi_mem_nhds h12] with r hr
          split_ifs with hm
          · linarith [hm.2, mem_Ioi.mp hr]
          · rfl
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hω_traj : IsSingleMTERealizationTrajectory f g 0 (1 / 4) (1 / 2) uRef
      (uω PUnit.unit) (ξω PUnit.unit) := by
    refine ⟨by norm_num, by norm_num, hω_cont.continuousOn,
      hω_cont.intervalIntegrable 0 1, intervalIntegrable_const, huω_int 0 1, fun t ht ↦ ?_⟩
    rw [hω_ftc t ht, hstep_eq t ht]
    simp [g, uRef, zero_add, add_assoc]
  have hω_feas : IsFollowerMTEFeasible f g Ξ₀ Ξ₁ Set.univ (ξRef 0) (1 / 4) (1 / 2) uRef
      (ξω PUnit.unit) (uω PUnit.unit) := by
    have h0 : ξRef 0 = 0 := by simp [ξRef]
    rw [h0]
    refine ⟨by simp [Ξ₀, ξω], hω_mem1, fun _ _ ↦ trivial, huω_pc, fun t ht ↦ ?_, hω_traj⟩
    dsimp [uω]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hLω_int : IntervalIntegrable
      (fun s ↦ Lω ξRef uRef s (ξω PUnit.unit s) (uω PUnit.unit s)) volume 0 1 := by
    have hmeas : Measurable (fun s ↦ Lω ξRef uRef s (ξω PUnit.unit s) (uω PUnit.unit s)) :=
      ((huω_meas.sub measurable_const).pow_const 2)
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp [Lω, uω, uRef]
    split_ifs <;> norm_num
  have hbi_feas : IsBilevelMTEFeasible f g Ξ₀ Ξ₁ Set.univ (fun _ ↦ Set.univ) τ₁ τ₂
      Lω (fun _ _ ↦ 0) ξRef uRef ξω uω := by
    refine ⟨hRef_adm, fun ⟨⟩ ↦ ⟨hω_feas, hLω_int, fun ξ' u' h' h'int ↦ ?_⟩⟩
    simp only [Dynamics.bolzaCost_apply, add_zero]
    refine intervalIntegral.integral_mono_on zero_le_one hLω_int h'int fun s _ ↦ ?_
    dsimp [Lω, uω, uRef]
    split_ifs with hs
    · rw [h'.2.2.2.2.1 s hs]
    · have hz : (1 - 1 : ℝ) ^ 2 = 0 := by norm_num
      rw [hz]; exact sq_nonneg _
  have hLref_int : IntervalIntegrable (fun s ↦ Lref s (ξRef s) (uRef s)) volume 0 1 := by
    have heq : (fun s ↦ Lref s (ξRef s) (uRef s)) = fun _ ↦ (0 : ℝ) := by
      ext s; simp [Lref, uRef]
    rw [heq]
    exact intervalIntegrable_const
  have hbi_opt : IsBilevelMTEOptimal f g Ξ₀ Ξ₁ Set.univ (fun _ ↦ Set.univ) τ₁ τ₂ Lref
      (fun _ ↦ 0) Lω (fun _ _ ↦ 0) ξRef uRef ξω uω := by
    refine ⟨hbi_feas, hLref_int, fun ξRef' uRef' _ _ _ h'int ↦ ?_⟩
    simp only [Dynamics.bolzaCost_apply, add_zero]
    have h0 : (∫ s in (0 : ℝ)..1, Lref s (ξRef s) (uRef s)) = 0 := by
      simp [Lref, uRef]
    rw [h0]
    exact intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg _
  refine ⟨hbi_opt, ?_⟩
  dsimp [ξω, ξRef]
  split_ifs
  · linarith
  · linarith
  · have hexp_gt1 : (1 : ℝ) < Real.exp (1 / 4) := Real.one_lt_exp_iff.mpr (by norm_num)
    have hprod : (Real.exp (1 / 4) - 1) * Real.exp (1 / 2 - 1 / 4) =
        Real.exp (1 / 2) - Real.exp (1 / 4) := by
      rw [show (1 / 2 - 1 / 4 : ℝ) = 1 / 4 by norm_num, sub_mul, ← Real.exp_add,
        show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num, one_mul]
    rw [hprod, sub_self, Real.exp_zero, sub_self, add_zero]
    linarith

end SegmentedUncertaintyAndBilevel

end Papers.arxiv_2512_18984
