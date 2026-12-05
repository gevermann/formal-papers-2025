module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Scott, Tianshi Xu, Ziyuan Tang,
   Alexandra Pichette-Emmons, Qiang Ye, Yousef Saad, Yuanzhe Xi, "Design Criteria for SGD
   Preconditioners: Local Conditioning, Noise Floors, and Basin Stability", arXiv:2511.19716,
   https://arxiv.org/abs/2511.19716. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2511_19716.LocalBasin
public import Papers.arxiv_2511_19716.PSGDProcess

import PaperLib.Analysis.Matrix.MetricEquivalence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# Local Basin Stopping Times, Stochastic Gradient Assumptions, and One-Step Containment

This module formalizes the stochastic basin-stability hypotheses, exit stopping times, and
one-step containment probability bounds for preconditioned stochastic gradient descent (PSGD) in a
local `M`-metric neighborhood of a local minimizer set:

1. **Basin exit stopping time and finite-horizon survival event (`basinExitTime`,
   `survivalEvent`)**: first exit time `τ = inf {k ≥ 1 | w_k ∉ N_r}` defined via
   `MeasureTheory.hittingAfter`, stopping-time adaptedness, characterization of `{k < τ}` and
   `{τ ≤ T}`, and measurability of the finite-horizon survival event `Ω_T = {T < τ}`.
2. **Local stochastic gradient moment conditions (`HasLocalMMomentBounds`)**: indicator-guarded
   first-moment alignment and second-moment growth on `N_r` with respect to `sampleFiltration`,
   together with a constructor `HasLocalMMomentBounds.of_iIndepFun` under mutually independent
   sampling.
3. **Conditional moment bounds on the survival event (`HasCondLocalMMomentBounds`)**: first- and
   second-moment inequalities under the conditional probability measure
   `ProbabilityTheory.cond P Ω_T`, and transfer from `HasLocalMMomentBounds` when `Ω_T` holds
   almost everywhere.
4. **Controlled one-step overshoot and containment probability (`HasControlledOneStepOvershoot`,
   `overshootEvent`, `noOvershootPrefix`)**: local overshoot control from `N_r` to the enlarged
   neighborhood `N_{r_+}`, derivation from `HasLocalMMomentBounds` and local `M`-Lipschitz
   smoothness, conditional overshoot and containment bounds, unconditional overshoot probability
   bound, and finite-horizon union bound on `(noOvershootPrefix ... T)ᶜ`.

All declarations are proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.19716».basinExitTime`, `Papers.«arxiv-2511.19716».basinExitTime_def`,
  `Papers.«arxiv-2511.19716».basinExitTime_apply`, `Papers.«arxiv-2511.19716».one_le_basinExitTime`,
  `Papers.«arxiv-2511.19716».lt_basinExitTime_iff`,
  `Papers.«arxiv-2511.19716».basinExitTime_le_iff`,
  `Papers.«arxiv-2511.19716».one_le_of_basinExitTime_eq_coe`,
  `Papers.«arxiv-2511.19716».notMem_of_basinExitTime_eq_coe`,
  `Papers.«arxiv-2511.19716».mem_of_lt_of_basinExitTime_eq_coe`,
  `Papers.«arxiv-2511.19716».isStoppingTime_basinExitTime`.
- `Papers.«arxiv-2511.19716».survivalEvent`, `Papers.«arxiv-2511.19716».survivalEvent_def`,
  `Papers.«arxiv-2511.19716».mem_survivalEvent_iff`,
  `Papers.«arxiv-2511.19716».survivalEvent_eq_biInter`,
  `Papers.«arxiv-2511.19716».measurableSet_survivalEvent`,
  `Papers.«arxiv-2511.19716».Adapted.measurableSet_survivalEvent`.
- `Papers.«arxiv-2511.19716».HasLocalMMomentBounds`,
  `Papers.«arxiv-2511.19716».hasLocalMMomentBounds_def`,
  `Papers.«arxiv-2511.19716».hasLocalMMomentBounds_iff`,
  `Papers.«arxiv-2511.19716».HasLocalMMomentBounds.of_iIndepFun`.
- `Papers.«arxiv-2511.19716».HasCondLocalMMomentBounds`,
  `Papers.«arxiv-2511.19716».hasCondLocalMMomentBounds_def`,
  `Papers.«arxiv-2511.19716».hasCondLocalMMomentBounds_iff`,
  `Papers.«arxiv-2511.19716».HasLocalMMomentBounds.hasCondLocalMMomentBounds_of_ae_mem`.
- `Papers.«arxiv-2511.19716».HasControlledOneStepOvershoot`,
  `Papers.«arxiv-2511.19716».hasControlledOneStepOvershoot_def`,
  `Papers.«arxiv-2511.19716».hasControlledOneStepOvershoot_iff`,
  `Papers.«arxiv-2511.19716».HasControlledOneStepOvershoot.of_hasLocalMMomentBounds`.
- `Papers.«arxiv-2511.19716».overshootEvent`, `Papers.«arxiv-2511.19716».noOvershootPrefix`,
  `Papers.«arxiv-2511.19716».measurableSet_noOvershootPrefix`,
  `Papers.«arxiv-2511.19716».condExp_overshoot_le_of_hasControlledOneStepOvershoot`,
  `Papers.«arxiv-2511.19716».condExp_containment_ge_of_hasControlledOneStepOvershoot`,
  `Papers.«arxiv-2511.19716».measureReal_overshootEvent_le`,
  `Papers.«arxiv-2511.19716».measureReal_compl_noOvershootPrefix_le`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.19716`):
- `\label{sec:local}`, `\label{thm:3rdmainthm}`, `\label{thm:4thmainthm}` (exit time `τ` and
  survival event `Ω_T`): `basinExitTime`, `lt_basinExitTime_iff`, `basinExitTime_le_iff`,
  `isStoppingTime_basinExitTime`, `survivalEvent`, `mem_survivalEvent_iff`,
  `measurableSet_survivalEvent`, `HasCondLocalMMomentBounds`,
  `HasLocalMMomentBounds.hasCondLocalMMomentBounds_of_ae_mem`.
- `\label{assumption:localNoise-PL}`: `HasLocalMMomentBounds`,
  `HasLocalMMomentBounds.of_iIndepFun`.
- `\label{assumption:onestep}`: `HasControlledOneStepOvershoot`,
  `HasControlledOneStepOvershoot.of_hasLocalMMomentBounds`.
- `\label{lem:onestep}`, `\label{eq:ETc-fixed}`: `overshootEvent`, `noOvershootPrefix`,
  `measurableSet_noOvershootPrefix`, `condExp_overshoot_le_of_hasControlledOneStepOvershoot`,
  `condExp_containment_ge_of_hasControlledOneStepOvershoot`, `measureReal_overshootEvent_le`,
  `measureReal_compl_noOvershootPrefix_le`.

-/

public section

namespace Papers.arxiv_2511_19716

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace Topology

/-! ### Section 1: Basin Exit Stopping Time and Finite-Horizon Survival Event -/

section BasinExitAndSurvival

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- First exit time `inf {k ≥ 1 | w k ω ∉ metricBasin M (localMinSet U F) r}` of an iterate
process `w` from the `M`-metric basin `metricBasin M (localMinSet U F) r`, valued in
`WithTop ℕ` via `MeasureTheory.hittingAfter`. -/
noncomputable def basinExitTime (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (w : ℕ → Ω → EuclideanSpace ℝ ι) : Ω → WithTop ℕ :=
  hittingAfter w (metricBasin M (localMinSet U F) r)ᶜ 1

/-- Unfolded definition of `basinExitTime` in terms of `MeasureTheory.hittingAfter`. -/
theorem basinExitTime_def (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (w : ℕ → Ω → EuclideanSpace ℝ ι) :
    basinExitTime M U r F w = hittingAfter w (metricBasin M (localMinSet U F) r)ᶜ 1 := by
  rfl

/-- Pointwise evaluation of `basinExitTime` as `MeasureTheory.hittingAfter`. -/
@[simp, grind =]
theorem basinExitTime_apply (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (w : ℕ → Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    basinExitTime M U r F w ω = hittingAfter w (metricBasin M (localMinSet U F) r)ᶜ 1 ω := by
  rfl

/-- Lower bound `1 ≤ basinExitTime M U r F w ω` at every sample point `ω`. -/
theorem one_le_basinExitTime (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (w : ℕ → Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    (1 : WithTop ℕ) ≤ basinExitTime M U r F w ω := by
  simpa only [basinExitTime_apply, WithTop.coe_one] using
    le_hittingAfter (u := w) (s := (metricBasin M (localMinSet U F) r)ᶜ) (n := 1) ω

/-- Characterization of `{basinExitTime ≤ T}`: the process exits `metricBasin M (localMinSet U F) r`
at some step `1 ≤ j ≤ T`. -/
theorem basinExitTime_le_iff {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {w : ℕ → Ω → EuclideanSpace ℝ ι} {T : ℕ} {ω : Ω} :
    basinExitTime M U r F w ω ≤ (T : WithTop ℕ) ↔
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ T ∧ w j ω ∉ metricBasin M (localMinSet U F) r := by
  rw [basinExitTime_apply, Nat.cast_withTop, hittingAfter_le_iff]
  simp only [Set.mem_Icc, Set.mem_compl_iff, and_assoc]

/-- Characterization of `{k < basinExitTime}`: all iterates `w j ω` for `1 ≤ j ≤ k` remain inside
`metricBasin M (localMinSet U F) r`. -/
theorem lt_basinExitTime_iff {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {w : ℕ → Ω → EuclideanSpace ℝ ι} {k : ℕ} {ω : Ω} :
    (k : WithTop ℕ) < basinExitTime M U r F w ω ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ k → w j ω ∈ metricBasin M (localMinSet U F) r := by
  rw [← not_le, basinExitTime_le_iff]
  push Not
  rfl

/-- If `basinExitTime M U r F w ω = (m : WithTop ℕ)`, then `1 ≤ m`. -/
theorem one_le_of_basinExitTime_eq_coe {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {w : ℕ → Ω → EuclideanSpace ℝ ι} {m : ℕ} {ω : Ω}
    (hτ : basinExitTime M U r F w ω = (m : WithTop ℕ)) :
    1 ≤ m := by
  have hle : ((1 : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ) := by
    simpa only [Nat.cast_one, hτ] using one_le_basinExitTime M U r F w ω
  exact WithTop.coe_le_coe.mp hle

/-- At a finite exit time `basinExitTime M U r F w ω = (m : WithTop ℕ)`, the iterate `w m ω` lies
outside `metricBasin M (localMinSet U F) r`. -/
theorem notMem_of_basinExitTime_eq_coe {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {w : ℕ → Ω → EuclideanSpace ℝ ι} {m : ℕ} {ω : Ω}
    (hτ : basinExitTime M U r F w ω = (m : WithTop ℕ)) :
    w m ω ∉ metricBasin M (localMinSet U F) r := by
  obtain ⟨j, hj1, hjm, hj_out⟩ := basinExitTime_le_iff.mp hτ.le
  rcases eq_or_lt_of_le hjm with rfl | hj_lt
  · exact hj_out
  · exact absurd (lt_basinExitTime_iff.mp (hτ ▸ WithTop.coe_lt_coe.mpr hj_lt) j hj1 le_rfl) hj_out

/-- Strictly before a finite exit time `basinExitTime M U r F w ω = (m : WithTop ℕ)`, every iterate
`w j ω` (`1 ≤ j < m`) belongs to `metricBasin M (localMinSet U F) r`. -/
theorem mem_of_lt_of_basinExitTime_eq_coe {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)}
    {r : ℝ} {F : EuclideanSpace ℝ ι → ℝ} {w : ℕ → Ω → EuclideanSpace ℝ ι} {m j : ℕ} {ω : Ω}
    (hτ : basinExitTime M U r F w ω = (m : WithTop ℕ)) (hj1 : 1 ≤ j) (hjm : j < m) :
    w j ω ∈ metricBasin M (localMinSet U F) r := by
  have hlt : (j : WithTop ℕ) < hittingAfter w (metricBasin M (localMinSet U F) r)ᶜ 1 ω := by
    rw [← basinExitTime_apply, hτ]
    exact WithTop.coe_lt_coe.mpr hjm
  exact Set.notMem_compl_iff.mp (notMem_of_lt_hittingAfter hlt hj1)

/-- `basinExitTime` is a stopping time with respect to any filtration `ℱ` to which `w` is adapted,
provided `localMinSet U F` is nonempty and `M` is positive semidefinite. -/
theorem isStoppingTime_basinExitTime {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {w : ℕ → Ω → EuclideanSpace ℝ ι} (hS : (localMinSet U F).Nonempty) (hM : M.PosSemidef)
    (hw : Adapted ℱ w) :
    IsStoppingTime ℱ (basinExitTime M U r F w) := by
  rw [basinExitTime_def]
  exact hw.isStoppingTime_hittingAfter (measurableSet_metricBasin hS hM r).compl

/-- Finite-horizon basin survival event `{ω | (T : WithTop ℕ) < basinExitTime M U r F w ω}`, on
which the iterate trajectory stays inside `metricBasin M (localMinSet U F) r` through step `T`. -/
def survivalEvent (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (w : ℕ → Ω → EuclideanSpace ℝ ι) (T : ℕ) : Set Ω :=
  {ω | (T : WithTop ℕ) < basinExitTime M U r F w ω}

/-- Unfolded definition of `survivalEvent`. -/
theorem survivalEvent_def (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (w : ℕ → Ω → EuclideanSpace ℝ ι) (T : ℕ) :
    survivalEvent M U r F w T = {ω | (T : WithTop ℕ) < basinExitTime M U r F w ω} := by
  rfl

/-- Membership in `survivalEvent M U r F w T` holds iff `w k ω ∈ metricBasin M (localMinSet U F) r`
for all `1 ≤ k ≤ T`. -/
@[simp, grind =]
theorem mem_survivalEvent_iff {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {w : ℕ → Ω → EuclideanSpace ℝ ι} {T : ℕ} {ω : Ω} :
    ω ∈ survivalEvent M U r F w T ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ T → w k ω ∈ metricBasin M (localMinSet U F) r := by
  rw [survivalEvent_def, Set.mem_ofPred, lt_basinExitTime_iff]

/-- Representation of `survivalEvent` as the finite intersection over `k ∈ Finset.Icc 1 T` of
`{ω | w k ω ∈ metricBasin M (localMinSet U F) r}`. -/
theorem survivalEvent_eq_biInter (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (w : ℕ → Ω → EuclideanSpace ℝ ι) (T : ℕ) :
    survivalEvent M U r F w T =
      ⋂ k ∈ Finset.Icc 1 T, {ω | w k ω ∈ metricBasin M (localMinSet U F) r} := by
  ext ω
  simp only [mem_survivalEvent_iff, Set.mem_iInter, Finset.mem_Icc, Set.mem_ofPred, and_imp]

/-- `ℱ T`-measurability of `survivalEvent M U r F w T` when `w` is adapted to `ℱ`,
`localMinSet U F` is nonempty, and `M` is positive semidefinite. -/
theorem Adapted.measurableSet_survivalEvent {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {w : ℕ → Ω → EuclideanSpace ℝ ι} (hw : Adapted ℱ w) (hS : (localMinSet U F).Nonempty)
    (hM : M.PosSemidef) (T : ℕ) :
    MeasurableSet[ℱ T] (survivalEvent M U r F w T) := by
  have hcompl : survivalEvent M U r F w T = {ω | basinExitTime M U r F w ω ≤ (T : WithTop ℕ)}ᶜ := by
    ext ω; simp [survivalEvent_def]
  rw [hcompl]
  exact ((isStoppingTime_basinExitTime hS hM hw).measurableSet_le T).compl

/-- Ambient measurability of `survivalEvent M U r F w T` when each `w k` is measurable,
`localMinSet U F` is nonempty, and `M` is positive semidefinite. -/
theorem measurableSet_survivalEvent {mΩ : MeasurableSpace Ω} {M : Matrix ι ι ℝ}
    {U : Set (EuclideanSpace ℝ ι)} {r : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {w : ℕ → Ω → EuclideanSpace ℝ ι} (hw : ∀ k, Measurable (w k))
    (hS : (localMinSet U F).Nonempty) (hM : M.PosSemidef) (T : ℕ) :
    MeasurableSet (survivalEvent M U r F w T) := by
  rw [survivalEvent_eq_biInter]
  exact Finset.measurableSet_biInter _ fun k _ ↦ hw k (measurableSet_metricBasin hS hM r)

end BasinExitAndSurvival

/-! ### Section 2: Local Stochastic Gradient Moment Bounds on `N_r` -/

section LocalMomentBounds

variable {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι]

private lemma continuous_weightedNorm (W : Matrix ι ι ℝ) :
    Continuous (Matrix.weightedNorm W) := by
  have hfn : Matrix.weightedNorm W =
      fun u : EuclideanSpace ℝ ι ↦ Real.sqrt ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) W u⟫_ℝ := by
    ext1 u
    rw [Matrix.weightedNorm_def, Matrix.toEuclideanCLM_apply]
  rw [hfn]
  exact Real.continuous_sqrt.comp
    (continuous_id.inner (ContinuousLinearMap.continuous (Matrix.toEuclideanCLM (𝕜 := ℝ) W)))

/-- Local stochastic gradient first- and second-moment conditions on
`metricBasin M (localMinSet U F) r` with respect to `sampleFiltration ξ hξ_meas`, guarded by the
basin indicator so no moment assumptions are imposed outside `metricBasin M (localMinSet U F) r`. -/
def HasLocalMMomentBounds {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    (P : Measure Ω) (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι)
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ j, Measurable (ξ j))
    (w : ℕ → Ω → EuclideanSpace ℝ ι) (μ KG K : ℝ) : Prop :=
  0 < μ ∧ μ ≤ 1 ∧ 0 ≤ KG ∧ 0 ≤ K ∧ Measurable (Function.uncurry g) ∧
    (∀ k : ℕ, 1 ≤ k →
      Integrable (Set.indicator {ω | w k ω ∈ metricBasin M (localMinSet U F) r}
        (fun ω ↦ g (w k ω) (ξ k ω))) P ∧
      Integrable (Set.indicator {ω | w k ω ∈ metricBasin M (localMinSet U F) r}
        (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2)) P) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ᵐ ω ∂P,
      w k ω ∈ metricBasin M (localMinSet U F) r →
        μ * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 ≤
          Matrix.weightedInner M⁻¹ (gradient F (w k ω))
            (P[Set.indicator {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r}
              (fun ω' ↦ g (w k ω') (ξ k ω')) | sampleFiltration ξ hξ_meas k] ω) ∧
        P[Set.indicator {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r}
            (fun ω' ↦ Matrix.weightedNorm M⁻¹ (g (w k ω') (ξ k ω')) ^ 2) |
          sampleFiltration ξ hξ_meas k] ω ≤
          KG * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 + K

/-- Unfolded definition of `HasLocalMMomentBounds`. -/
theorem hasLocalMMomentBounds_def {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    (P : Measure Ω) (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι)
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ j, Measurable (ξ j))
    (w : ℕ → Ω → EuclideanSpace ℝ ι) (μ KG K : ℝ) :
    HasLocalMMomentBounds P M U r F g hξ_meas w μ KG K =
      (0 < μ ∧ μ ≤ 1 ∧ 0 ≤ KG ∧ 0 ≤ K ∧ Measurable (Function.uncurry g) ∧
        (∀ k : ℕ, 1 ≤ k →
          Integrable (Set.indicator {ω | w k ω ∈ metricBasin M (localMinSet U F) r}
            (fun ω ↦ g (w k ω) (ξ k ω))) P ∧
          Integrable (Set.indicator {ω | w k ω ∈ metricBasin M (localMinSet U F) r}
            (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2)) P) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ᵐ ω ∂P,
          w k ω ∈ metricBasin M (localMinSet U F) r →
            μ * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 ≤
              Matrix.weightedInner M⁻¹ (gradient F (w k ω))
                (P[Set.indicator {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r}
                  (fun ω' ↦ g (w k ω') (ξ k ω')) | sampleFiltration ξ hξ_meas k] ω) ∧
            P[Set.indicator {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r}
                (fun ω' ↦ Matrix.weightedNorm M⁻¹ (g (w k ω') (ξ k ω')) ^ 2) |
              sampleFiltration ξ hξ_meas k] ω ≤
              KG * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 + K) := by
  rfl

/-- Equivalence characterization of `HasLocalMMomentBounds`. -/
@[grind =]
theorem hasLocalMMomentBounds_iff {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    {ξ : ℕ → Ω → Ξ} {hξ_meas : ∀ j, Measurable (ξ j)}
    {w : ℕ → Ω → EuclideanSpace ℝ ι} {μ KG K : ℝ} :
    HasLocalMMomentBounds P M U r F g hξ_meas w μ KG K ↔
      0 < μ ∧ μ ≤ 1 ∧ 0 ≤ KG ∧ 0 ≤ K ∧ Measurable (Function.uncurry g) ∧
        (∀ k : ℕ, 1 ≤ k →
          Integrable (Set.indicator {ω | w k ω ∈ metricBasin M (localMinSet U F) r}
            (fun ω ↦ g (w k ω) (ξ k ω))) P ∧
          Integrable (Set.indicator {ω | w k ω ∈ metricBasin M (localMinSet U F) r}
            (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2)) P) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ᵐ ω ∂P,
          w k ω ∈ metricBasin M (localMinSet U F) r →
            μ * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 ≤
              Matrix.weightedInner M⁻¹ (gradient F (w k ω))
                (P[Set.indicator {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r}
                  (fun ω' ↦ g (w k ω') (ξ k ω')) | sampleFiltration ξ hξ_meas k] ω) ∧
            P[Set.indicator {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r}
                (fun ω' ↦ Matrix.weightedNorm M⁻¹ (g (w k ω') (ξ k ω')) ^ 2) |
              sampleFiltration ξ hξ_meas k] ω ≤
              KG * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 + K := by
  rw [hasLocalMMomentBounds_def]

/-- Constructor for `HasLocalMMomentBounds` along `psgdIterates M α w₁ g ξ` from mutually
independent sampling `iIndepFun ξ P` and pointwise moment bounds for
`x ∈ metricBasin M (localMinSet U F) r`. -/
theorem HasLocalMMomentBounds.of_iIndepFun {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Matrix ι ι ℝ}
    {U V : Set (EuclideanSpace ℝ ι)} {r L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (α : ℕ → ℝ) (w₁ : EuclideanSpace ℝ ι)
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ j, Measurable (ξ j)) {μ KG K : ℝ}
    (hM : M.PosDef) (hS : (localMinSet U F).Nonempty) (hr : 0 ≤ r)
    (hsub : metricBasin M (localMinSet U F) r ⊆ V) (hVU : V ⊆ U)
    (hL : HasLocalMLipschitzGradOn M V L F) (hξ_indep : iIndepFun ξ P)
    (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1) (hKG : 0 ≤ KG) (hK : 0 ≤ K)
    (hg : Measurable (Function.uncurry g))
    (hmem : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ metricBasin M (localMinSet U F) r,
      MemLp (fun ω' ↦ g x (ξ k ω')) 2 P)
    (hinner : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ metricBasin M (localMinSet U F) r,
      μ * Matrix.weightedNorm M⁻¹ (gradient F x) ^ 2 ≤
        Matrix.weightedInner M⁻¹ (gradient F x) (∫ ω', g x (ξ k ω') ∂P))
    (hsq : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ metricBasin M (localMinSet U F) r,
      ∫ ω', Matrix.weightedNorm M⁻¹ (g x (ξ k ω')) ^ 2 ∂P ≤
        KG * Matrix.weightedNorm M⁻¹ (gradient F x) ^ 2 + K) :
    HasLocalMMomentBounds P M U r F g hξ_meas (psgdIterates M α w₁ g ξ) μ KG K := by
  set B := metricBasin M (localMinSet U F) r
  set w := psgdIterates M α w₁ g ξ
  have hB_meas : MeasurableSet B := measurableSet_metricBasin hS hM.posSemidef r
  let f₁ : EuclideanSpace ℝ ι × Ξ → EuclideanSpace ℝ ι :=
    (B ×ˢ (Set.univ : Set Ξ)).indicator (Function.uncurry g)
  let f₂ : EuclideanSpace ℝ ι × Ξ → ℝ :=
    (B ×ˢ (Set.univ : Set Ξ)).indicator
      (fun p ↦ Matrix.weightedNorm M⁻¹ (g p.1 p.2) ^ 2)
  have hf₁_sm : StronglyMeasurable f₁ :=
    (hg.indicator (hB_meas.prod MeasurableSet.univ)).stronglyMeasurable
  have hf₂_meas : Measurable f₂ :=
    (((continuous_pow 2).comp (continuous_weightedNorm M⁻¹)).measurable.comp hg).indicator
      (hB_meas.prod MeasurableSet.univ)
  have hf₂_sm : StronglyMeasurable f₂ := hf₂_meas.stronglyMeasurable
  have hf₁_eq (k : ℕ) : Set.indicator {ω | w k ω ∈ B} (fun ω ↦ g (w k ω) (ξ k ω)) =
      fun ω ↦ f₁ (w k ω, ξ k ω) := by
    ext1 ω
    by_cases hω : w k ω ∈ B
    · simp [f₁, hω]
    · simp [f₁, hω]
  have hf₂_eq (k : ℕ) :
      Set.indicator {ω | w k ω ∈ B} (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2) =
      fun ω ↦ f₂ (w k ω, ξ k ω) := by
    ext1 ω
    by_cases hω : w k ω ∈ B
    · simp [f₂, hω]
    · simp [f₂, hω]
  have hint_both : ∀ k : ℕ, 1 ≤ k →
      Integrable (Set.indicator {ω | w k ω ∈ B} (fun ω ↦ g (w k ω) (ξ k ω))) P ∧
      Integrable (Set.indicator {ω | w k ω ∈ B}
        (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2)) P := fun k hk ↦ by
    have hX_filt : Measurable[sampleFiltration ξ hξ_meas k] (w k) :=
      adapted_psgdIterates M α w₁ hg hξ_meas k
    have hX_meas : Measurable (w k) := measurable_psgdIterates M α w₁ hg hξ_meas k
    have hY_meas : Measurable (ξ k) := hξ_meas k
    have hprod : P.map (fun ω ↦ (w k ω, ξ k ω)) = (P.map (w k)).prod (P.map (ξ k)) := by
      simpa only [Measure.restrict_univ] using
        TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
          ((sampleFiltration ξ hξ_meas).le k) hX_filt hY_meas
          (indep_sample_sampleFiltration hξ_meas hξ_indep hk) MeasurableSet.univ
    have hprobX : IsProbabilityMeasure (P.map (w k)) :=
      (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
    have hprobY : IsProbabilityMeasure (P.map (ξ k)) :=
      (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
    have hint_f₂_prod : Integrable f₂ ((P.map (w k)).prod (P.map (ξ k))) := by
      rw [integrable_prod_iff hf₂_sm.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
      · by_cases hx : x ∈ B
        · have hx_eq : (fun y ↦ f₂ (x, y)) = fun y ↦ Matrix.weightedNorm M⁻¹ (g x y) ^ 2 := by
            ext1 y; simp [f₂, hx]
          rw [hx_eq]
          have hg_meas_x : Measurable (fun y ↦ Matrix.weightedNorm M⁻¹ (g x y) ^ 2) :=
            ((continuous_pow 2).comp (continuous_weightedNorm M⁻¹)).measurable.comp
              (hg.comp (measurable_const.prodMk measurable_id))
          rw [integrable_map_measure hg_meas_x.aestronglyMeasurable hY_meas.aemeasurable]
          have hZ2 : Integrable (fun ω' ↦ ‖g x (ξ k ω')‖ ^ 2) P :=
            (hmem k hk x hx).integrable_norm_pow (by norm_num)
          refine (hZ2.const_mul ‖M⁻¹‖).mono' (hg_meas_x.comp hY_meas).aestronglyMeasurable
            (Eventually.of_forall fun ω' ↦ ?_)
          dsimp only [Function.comp_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq hM.inv.posSemidef _
        · have hx_eq : (fun y ↦ f₂ (x, y)) = 0 := by ext1 y; simp [f₂, hx]
          rw [hx_eq]
          exact integrable_zero _ _ _
      · refine Integrable.of_bound hf₂_sm.norm.integral_prod_right'.aestronglyMeasurable
          (KG * (L * r) ^ 2 + K) (Eventually.of_forall fun x ↦ ?_)
        have hnn : 0 ≤ ∫ y, ‖f₂ (x, y)‖ ∂(P.map (ξ k)) :=
          integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_of_nonneg hnn]
        by_cases hx : x ∈ B
        · have hx_eq : (fun y ↦ ‖f₂ (x, y)‖) = fun y ↦ Matrix.weightedNorm M⁻¹ (g x y) ^ 2 := by
            ext1 y
            simp only [f₂, Set.mem_prod, hx, Set.mem_univ, and_self, Set.indicator_of_mem,
              Real.norm_of_nonneg (sq_nonneg _)]
          have hg_meas_x : Measurable (fun y ↦ Matrix.weightedNorm M⁻¹ (g x y) ^ 2) :=
            ((continuous_pow 2).comp (continuous_weightedNorm M⁻¹)).measurable.comp
              (hg.comp (measurable_const.prodMk measurable_id))
          rw [hx_eq, integral_map hY_meas.aemeasurable hg_meas_x.aestronglyMeasurable]
          have hgrad_le :=
            (hL.weightedNorm_inv_grad_le_of_mem_metricBasin hS hr hsub hVU hx).2
          have hgrad_sq : Matrix.weightedNorm M⁻¹ (gradient F x) ^ 2 ≤ (L * r) ^ 2 :=
            pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) hgrad_le 2
          exact (hsq k hk x hx).trans (by nlinarith)
        · have hx_eq : (fun y ↦ ‖f₂ (x, y)‖) = 0 := by ext1 y; simp [f₂, hx]
          rw [hx_eq, Pi.zero_def, integral_zero]
          positivity
    have hint₂ : Integrable (Set.indicator {ω | w k ω ∈ B}
        (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2)) P := by
      rw [hf₂_eq k]
      exact (integrable_map_measure hf₂_sm.aestronglyMeasurable
        (hX_meas.prodMk hY_meas).aemeasurable).mp (hprod.symm ▸ hint_f₂_prod)
    have hint₁ : Integrable (Set.indicator {ω | w k ω ∈ B}
        (fun ω ↦ g (w k ω) (ξ k ω))) P := by
      have hSk_meas : MeasurableSet {ω | w k ω ∈ B} := hX_meas hB_meas
      have hmaj : Integrable (fun ω ↦ Set.indicator {ω | w k ω ∈ B} (1 : Ω → ℝ) ω +
          ‖(M⁻¹)⁻¹‖ * Set.indicator {ω | w k ω ∈ B}
            (fun ω' ↦ Matrix.weightedNorm M⁻¹ (g (w k ω') (ξ k ω')) ^ 2) ω) P :=
        ((integrable_const (1 : ℝ)).indicator hSk_meas).add (hint₂.const_mul ‖(M⁻¹)⁻¹‖)
      rw [hf₁_eq k]
      refine hmaj.mono' (hf₁_sm.comp_measurable (hX_meas.prodMk hY_meas)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : w k ω ∈ B
      · have hmem : ω ∈ {ω' | w k ω' ∈ B} := hω
        simp only [f₁, Set.mem_prod, hω, Set.mem_univ, and_self, Set.indicator_of_mem, hmem,
          Function.uncurry_apply_pair, Pi.one_apply]
        have hu := Matrix.norm_sq_le_l2_opNorm_inv_mul_weightedNorm_sq hM.inv (g (w k ω) (ξ k ω))
        have h1 : ‖g (w k ω) (ξ k ω)‖ ≤ 1 + ‖g (w k ω) (ξ k ω)‖ ^ 2 := by
          nlinarith [sq_nonneg (‖g (w k ω) (ξ k ω)‖ - 1), norm_nonneg (g (w k ω) (ξ k ω))]
        linarith
      · have hnot : ω ∉ {ω' | w k ω' ∈ B} := hω
        simp [f₁, hω, hnot]
    exact ⟨hint₁, hint₂⟩
  refine ⟨hμ_pos, hμ_le, hKG, hK, hg, hint_both, fun k hk ↦ ?_⟩
  obtain ⟨hint₁, hint₂⟩ := hint_both k hk
  have hX_filt : Measurable[sampleFiltration ξ hξ_meas k] (w k) :=
    adapted_psgdIterates M α w₁ hg hξ_meas k
  have hint₁' : Integrable (fun ω ↦ f₁ (w k ω, ξ k ω)) P := (hf₁_eq k) ▸ hint₁
  have hint₂' : Integrable (fun ω ↦ f₂ (w k ω, ξ k ω)) P := (hf₂_eq k) ▸ hint₂
  have hce₁ := condExp_comp_sampleFiltration_ae_eq hξ_meas hξ_indep hk hX_filt hf₁_sm hint₁'
  have hce₂ := condExp_comp_sampleFiltration_ae_eq hξ_meas hξ_indep hk hX_filt hf₂_sm hint₂'
  rw [hf₁_eq k, hf₂_eq k]
  filter_upwards [hce₁, hce₂] with ω hω₁ hω₂ hωB
  have heval₁ : (∫ ω', f₁ (w k ω, ξ k ω') ∂P) = ∫ ω', g (w k ω) (ξ k ω') ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_)
    have hmemB : (w k ω, ξ k ω') ∈ B ×ˢ (Set.univ : Set Ξ) := ⟨hωB, Set.mem_univ _⟩
    exact Set.indicator_of_mem hmemB (Function.uncurry g)
  have heval₂ : (∫ ω', f₂ (w k ω, ξ k ω') ∂P) =
      ∫ ω', Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω')) ^ 2 ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_)
    have hmemB : (w k ω, ξ k ω') ∈ B ×ˢ (Set.univ : Set Ξ) := ⟨hωB, Set.mem_univ _⟩
    exact Set.indicator_of_mem hmemB
      (fun p : EuclideanSpace ℝ ι × Ξ ↦ Matrix.weightedNorm M⁻¹ (g p.1 p.2) ^ 2)
  rw [hω₁, hω₂, heval₁, heval₂]
  exact ⟨hinner k hk (w k ω) hωB, hsq k hk (w k ω) hωB⟩

end LocalMomentBounds

/-! ### Section 3: Conditional Moment Bounds on the Survival Event -/

section ConditionalLocalMomentBounds

variable {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι]

/-- Conditional local stochastic gradient moment bounds on the finite-horizon survival event
`survivalEvent M U r F w T` under the conditional probability measure
`ProbabilityTheory.cond P (survivalEvent M U r F w T)`. -/
def HasCondLocalMMomentBounds {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    (P : Measure Ω) (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι)
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ j, Measurable (ξ j))
    (w : ℕ → Ω → EuclideanSpace ℝ ι) (T : ℕ) (μ KG K : ℝ) : Prop :=
  let P_T := ProbabilityTheory.cond P (survivalEvent M U r F w T)
  P (survivalEvent M U r F w T) ≠ 0 →
    ∀ k : ℕ, 1 ≤ k → k ≤ T - 1 →
      Integrable (fun ω ↦ g (w k ω) (ξ k ω)) P_T ∧
      Integrable (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2) P_T ∧
      (∀ᵐ ω ∂P_T,
        μ * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 ≤
          Matrix.weightedInner M⁻¹ (gradient F (w k ω))
            (P_T[fun ω' ↦ g (w k ω') (ξ k ω') | sampleFiltration ξ hξ_meas k] ω) ∧
        P_T[fun ω' ↦ Matrix.weightedNorm M⁻¹ (g (w k ω') (ξ k ω')) ^ 2 |
            sampleFiltration ξ hξ_meas k] ω ≤
          KG * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 + K)

/-- Unfolded definition of `HasCondLocalMMomentBounds`. -/
theorem hasCondLocalMMomentBounds_def {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    (P : Measure Ω) (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι)
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ j, Measurable (ξ j))
    (w : ℕ → Ω → EuclideanSpace ℝ ι) (T : ℕ) (μ KG K : ℝ) :
    HasCondLocalMMomentBounds P M U r F g hξ_meas w T μ KG K =
      (let P_T := ProbabilityTheory.cond P (survivalEvent M U r F w T)
      P (survivalEvent M U r F w T) ≠ 0 →
        ∀ k : ℕ, 1 ≤ k → k ≤ T - 1 →
          Integrable (fun ω ↦ g (w k ω) (ξ k ω)) P_T ∧
          Integrable (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2) P_T ∧
          (∀ᵐ ω ∂P_T,
            μ * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 ≤
              Matrix.weightedInner M⁻¹ (gradient F (w k ω))
                (P_T[fun ω' ↦ g (w k ω') (ξ k ω') | sampleFiltration ξ hξ_meas k] ω) ∧
            P_T[fun ω' ↦ Matrix.weightedNorm M⁻¹ (g (w k ω') (ξ k ω')) ^ 2 |
                sampleFiltration ξ hξ_meas k] ω ≤
              KG * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 + K)) := by
  rfl

/-- Equivalence characterization of `HasCondLocalMMomentBounds`. -/
@[grind =]
theorem hasCondLocalMMomentBounds_iff {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    {ξ : ℕ → Ω → Ξ} {hξ_meas : ∀ j, Measurable (ξ j)}
    {w : ℕ → Ω → EuclideanSpace ℝ ι} {T : ℕ} {μ KG K : ℝ} :
    HasCondLocalMMomentBounds P M U r F g hξ_meas w T μ KG K ↔
      let P_T := ProbabilityTheory.cond P (survivalEvent M U r F w T)
      P (survivalEvent M U r F w T) ≠ 0 →
        ∀ k : ℕ, 1 ≤ k → k ≤ T - 1 →
          Integrable (fun ω ↦ g (w k ω) (ξ k ω)) P_T ∧
          Integrable (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2) P_T ∧
          (∀ᵐ ω ∂P_T,
            μ * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 ≤
              Matrix.weightedInner M⁻¹ (gradient F (w k ω))
                (P_T[fun ω' ↦ g (w k ω') (ξ k ω') | sampleFiltration ξ hξ_meas k] ω) ∧
            P_T[fun ω' ↦ Matrix.weightedNorm M⁻¹ (g (w k ω') (ξ k ω')) ^ 2 |
                sampleFiltration ξ hξ_meas k] ω ≤
              KG * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 + K) := by
  rw [hasCondLocalMMomentBounds_def]

/-- When `survivalEvent M U r F w T` holds `P`-almost everywhere on a probability space,
`ProbabilityTheory.cond P (survivalEvent M U r F w T) = P`, and `HasLocalMMomentBounds` directly
implies `HasCondLocalMMomentBounds`. -/
theorem HasLocalMMomentBounds.hasCondLocalMMomentBounds_of_ae_mem
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    {ξ : ℕ → Ω → Ξ} {hξ_meas : ∀ j, Measurable (ξ j)}
    {w : ℕ → Ω → EuclideanSpace ℝ ι} {T : ℕ} {μ KG K : ℝ}
    (hmom : HasLocalMMomentBounds P M U r F g hξ_meas w μ KG K)
    (hae : ∀ᵐ ω ∂P, ω ∈ survivalEvent M U r F w T) :
    HasCondLocalMMomentBounds P M U r F g hξ_meas w T μ KG K := by
  rw [hasCondLocalMMomentBounds_iff]
  set s := survivalEvent M U r F w T
  have hs_univ : (s : Set Ω) =ᵐ[P] Set.univ := by
    filter_upwards [hae] with ω hω
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ hω⟩
  have hPs : P s = 1 := (measure_congr hs_univ).trans measure_univ
  have hPT : ProbabilityTheory.cond P s = P := by
    ext t ht
    rw [ProbabilityTheory.cond_apply' ht P, hPs, inv_one, one_mul]
    have hst : (s ∩ t : Set Ω) =ᵐ[P] t := by
      filter_upwards [hae] with ω hω
      exact ⟨fun h ↦ h.2, fun hωt ↦ ⟨hω, hωt⟩⟩
    exact measure_congr hst
  dsimp only
  rw [hPT]
  intro _ k hk1 hkT1
  have hkT : k ≤ T := by omega
  rcases hasLocalMMomentBounds_iff.mp hmom with ⟨_, _, _, _, _, hint, hbd⟩
  obtain ⟨hint₁, hint₂⟩ := hint k hk1
  have hae_Bk : ∀ᵐ ω ∂P, w k ω ∈ metricBasin M (localMinSet U F) r := by
    filter_upwards [hae] with ω hω
    exact mem_survivalEvent_iff.mp hω k hk1 hkT
  have hae_eq₁ :
      Set.indicator {ω | w k ω ∈ metricBasin M (localMinSet U F) r}
        (fun ω ↦ g (w k ω) (ξ k ω)) =ᵐ[P] fun ω ↦ g (w k ω) (ξ k ω) := by
    filter_upwards [hae_Bk] with ω hω
    have hmem : ω ∈ {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r} := hω
    exact Set.indicator_of_mem hmem _
  have hae_eq₂ :
      Set.indicator {ω | w k ω ∈ metricBasin M (localMinSet U F) r}
        (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2) =ᵐ[P]
        fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2 := by
    filter_upwards [hae_Bk] with ω hω
    have hmem : ω ∈ {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r} := hω
    exact Set.indicator_of_mem hmem _
  have hce₁ := condExp_congr_ae (m := sampleFiltration ξ hξ_meas k) hae_eq₁
  have hce₂ := condExp_congr_ae (m := sampleFiltration ξ hξ_meas k) hae_eq₂
  refine ⟨hint₁.congr hae_eq₁, hint₂.congr hae_eq₂, ?_⟩
  filter_upwards [hae_Bk, hbd k hk1, hce₁, hce₂] with ω hωB hω_bd hω_ce₁ hω_ce₂
  obtain ⟨h1, h2⟩ := hω_bd hωB
  rw [hω_ce₁] at h1
  rw [hω_ce₂] at h2
  exact ⟨h1, h2⟩

end ConditionalLocalMomentBounds

/-! ### Section 4: Controlled One-Step Overshoot and Containment Probability Bounds -/

section ControlledOvershoot

variable {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι]

/-- One-step overshoot event from the inner basin `metricBasin M (localMinSet U F) r` at step `k`
to the exterior of the enlarged basin `metricBasin M (localMinSet U F) r_plus` at step `k + 1`. -/
def overshootEvent (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r r_plus : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (w : ℕ → Ω → EuclideanSpace ℝ ι) (k : ℕ) : Set Ω :=
  {ω | w k ω ∈ metricBasin M (localMinSet U F) r ∧
    w (k + 1) ω ∉ metricBasin M (localMinSet U F) r_plus}

/-- Unfolded definition of `overshootEvent`. -/
theorem overshootEvent_def (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r r_plus : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (w : ℕ → Ω → EuclideanSpace ℝ ι) (k : ℕ) :
    overshootEvent M U r r_plus F w k =
      {ω | w k ω ∈ metricBasin M (localMinSet U F) r ∧
        w (k + 1) ω ∉ metricBasin M (localMinSet U F) r_plus} := by
  rfl

/-- Membership characterization for `overshootEvent`. -/
@[simp, grind =]
theorem mem_overshootEvent_iff {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r r_plus : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {w : ℕ → Ω → EuclideanSpace ℝ ι} {k : ℕ} {ω : Ω} :
    ω ∈ overshootEvent M U r r_plus F w k ↔
      w k ω ∈ metricBasin M (localMinSet U F) r ∧
        w (k + 1) ω ∉ metricBasin M (localMinSet U F) r_plus := by
  rw [overshootEvent_def]; rfl

/-- Prefix no-overshoot event `⋂ j ∈ Finset.Icc 1 (k - 1), (overshootEvent M U r r_plus F w j)ᶜ`,
asserting that no transition `w j → w (j + 1)` (`1 ≤ j ≤ k - 1`) overshoots from `N_r` to outside
`N_{r_+}`. -/
def noOvershootPrefix (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r r_plus : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (w : ℕ → Ω → EuclideanSpace ℝ ι) (k : ℕ) : Set Ω :=
  ⋂ j ∈ Finset.Icc 1 (k - 1), (overshootEvent M U r r_plus F w j)ᶜ

/-- Unfolded definition of `noOvershootPrefix`. -/
theorem noOvershootPrefix_def (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r r_plus : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (w : ℕ → Ω → EuclideanSpace ℝ ι) (k : ℕ) :
    noOvershootPrefix M U r r_plus F w k =
      ⋂ j ∈ Finset.Icc 1 (k - 1), (overshootEvent M U r r_plus F w j)ᶜ := by
  rfl

/-- Membership characterization for `noOvershootPrefix`. -/
@[simp, grind =]
theorem mem_noOvershootPrefix_iff {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)}
    {r r_plus : ℝ} {F : EuclideanSpace ℝ ι → ℝ} {w : ℕ → Ω → EuclideanSpace ℝ ι} {k : ℕ}
    {ω : Ω} :
    ω ∈ noOvershootPrefix M U r r_plus F w k ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 → w j ω ∈ metricBasin M (localMinSet U F) r →
        w (j + 1) ω ∈ metricBasin M (localMinSet U F) r_plus := by
  classical
  rw [noOvershootPrefix_def]
  simp only [Set.mem_iInter, Finset.mem_Icc, Set.mem_compl_iff, mem_overshootEvent_iff,
    not_and, not_not, and_imp]

/-- Antitonicity of `noOvershootPrefix` in the horizon index `k`. -/
theorem noOvershootPrefix_anti (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r r_plus : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (w : ℕ → Ω → EuclideanSpace ℝ ι) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    noOvershootPrefix M U r r_plus F w k₂ ⊆ noOvershootPrefix M U r r_plus F w k₁ := by
  intro ω hω
  rw [mem_noOvershootPrefix_iff] at hω ⊢
  exact fun j hj1 hjk₁ ↦ hω j hj1 (hjk₁.trans (Nat.sub_le_sub_right hk 1))

/-- On `noOvershootPrefix ... T`, if `w 1 ω` starts inside `metricBasin M (localMinSet U F) r` and
`basinExitTime` occurs at a step `m ≤ T`, then the exit iterate `w m ω` still lies inside the
enlarged basin `metricBasin M (localMinSet U F) r_plus`. -/
theorem mem_metricBasin_r_plus_of_basinExitTime_eq_coe {M : Matrix ι ι ℝ}
    {U : Set (EuclideanSpace ℝ ι)} {r r_plus : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {w : ℕ → Ω → EuclideanSpace ℝ ι} {T m : ℕ} {ω : Ω}
    (hw₁ : w 1 ω ∈ metricBasin M (localMinSet U F) r)
    (hno : ω ∈ noOvershootPrefix M U r r_plus F w T)
    (hτ : basinExitTime M U r F w ω = (m : WithTop ℕ)) (hmT : m ≤ T) :
    w m ω ∈ metricBasin M (localMinSet U F) r_plus := by
  have hm1 : 1 ≤ m := one_le_of_basinExitTime_eq_coe hτ
  have hw_out : w m ω ∉ metricBasin M (localMinSet U F) r := notMem_of_basinExitTime_eq_coe hτ
  have hm_ne1 : m ≠ 1 := fun h ↦ hw_out (h ▸ hw₁)
  have hm2 : 2 ≤ m := by omega
  have hprev : w (m - 1) ω ∈ metricBasin M (localMinSet U F) r :=
    mem_of_lt_of_basinExitTime_eq_coe hτ (by omega) (by omega)
  have hstep := mem_noOvershootPrefix_iff.mp hno (m - 1) (by omega) (by omega) hprev
  rwa [show m - 1 + 1 = m by omega] at hstep

/-- `ℱ k`-measurability of `noOvershootPrefix M U r r_plus F w k` for any `ℱ`-adapted process `w`
when `localMinSet U F` is nonempty and `M` is positive semidefinite. -/
theorem Adapted.measurableSet_noOvershootPrefix {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r r_plus : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {w : ℕ → Ω → EuclideanSpace ℝ ι} (hw : Adapted ℱ w)
    (hS : (localMinSet U F).Nonempty) (hM : M.PosSemidef) (k : ℕ) :
    MeasurableSet[ℱ k] (noOvershootPrefix M U r r_plus F w k) := by
  rw [noOvershootPrefix_def]
  refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  have hwj : Measurable[ℱ k] (w j) := (hw j).mono (ℱ.mono (by omega)) le_rfl
  have hwj1 : Measurable[ℱ k] (w (j + 1)) := (hw (j + 1)).mono (ℱ.mono (by omega)) le_rfl
  have h1 : MeasurableSet[ℱ k] {ω | w j ω ∈ metricBasin M (localMinSet U F) r} :=
    hwj (measurableSet_metricBasin hS hM r)
  have h2 : MeasurableSet[ℱ k] {ω | w (j + 1) ω ∉ metricBasin M (localMinSet U F) r_plus} :=
    hwj1 (measurableSet_metricBasin hS hM r_plus).compl
  exact (h1.inter h2).compl

/-- `sampleFiltration ξ hξ_meas k`-measurability of `noOvershootPrefix` along
`psgdIterates M α w₁ g ξ`. -/
theorem measurableSet_noOvershootPrefix {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r r_plus : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (α : ℕ → ℝ) (w₁ : EuclideanSpace ℝ ι)
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (hg : Measurable (Function.uncurry g)) (hξ_meas : ∀ j, Measurable (ξ j))
    (hS : (localMinSet U F).Nonempty) (hM : M.PosSemidef) (k : ℕ) :
    MeasurableSet[sampleFiltration ξ hξ_meas k]
      (noOvershootPrefix M U r r_plus F (psgdIterates M α w₁ g ξ) k) :=
  Adapted.measurableSet_noOvershootPrefix (adapted_psgdIterates M α w₁ hg hξ_meas) hS hM k

/-- Controlled one-step overshoot assumption on `metricBasin M (localMinSet U F) r` up to horizon
`T` with failure probabilities `δ k ∈ [0, 1)` for `1 ≤ k ≤ T - 1`. -/
def HasControlledOneStepOvershoot {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    (P : Measure Ω) (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r r_plus : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (α : ℕ → ℝ)
    (g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι)
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ j, Measurable (ξ j))
    (w : ℕ → Ω → EuclideanSpace ℝ ι) (T : ℕ) (δ : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → k ≤ T - 1 → 0 ≤ δ k ∧ δ k < 1) ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ T - 1 →
    Integrable (Set.indicator {ω | w k ω ∈ metricBasin M (localMinSet U F) r}
      (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2)) P ∧
    (∀ᵐ ω ∂P,
      (Set.indicator {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r} (1 : Ω → ℝ) ω) *
        (α k) ^ 2 *
        P[Set.indicator {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r}
            (fun ω' ↦ Matrix.weightedNorm M⁻¹ (g (w k ω') (ξ k ω')) ^ 2) |
          sampleFiltration ξ hξ_meas k] ω ≤
        δ k * (r_plus - r) ^ 2))

/-- Unfolded definition of `HasControlledOneStepOvershoot`. -/
theorem hasControlledOneStepOvershoot_def {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    (P : Measure Ω) (M : Matrix ι ι ℝ) (U : Set (EuclideanSpace ℝ ι)) (r r_plus : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (α : ℕ → ℝ)
    (g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι)
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ j, Measurable (ξ j))
    (w : ℕ → Ω → EuclideanSpace ℝ ι) (T : ℕ) (δ : ℕ → ℝ) :
    HasControlledOneStepOvershoot P M U r r_plus F α g hξ_meas w T δ =
      ((∀ k : ℕ, 1 ≤ k → k ≤ T - 1 → 0 ≤ δ k ∧ δ k < 1) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ T - 1 →
        Integrable (Set.indicator {ω | w k ω ∈ metricBasin M (localMinSet U F) r}
          (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2)) P ∧
        (∀ᵐ ω ∂P,
          (Set.indicator {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r} (1 : Ω → ℝ) ω) *
            (α k) ^ 2 *
            P[Set.indicator {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r}
                (fun ω' ↦ Matrix.weightedNorm M⁻¹ (g (w k ω') (ξ k ω')) ^ 2) |
              sampleFiltration ξ hξ_meas k] ω ≤
            δ k * (r_plus - r) ^ 2))) := by
  rfl

/-- Equivalence characterization of `HasControlledOneStepOvershoot`. -/
@[grind =]
theorem hasControlledOneStepOvershoot_iff {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r r_plus : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {α : ℕ → ℝ}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    {ξ : ℕ → Ω → Ξ} {hξ_meas : ∀ j, Measurable (ξ j)}
    {w : ℕ → Ω → EuclideanSpace ℝ ι} {T : ℕ} {δ : ℕ → ℝ} :
    HasControlledOneStepOvershoot P M U r r_plus F α g hξ_meas w T δ ↔
      (∀ k : ℕ, 1 ≤ k → k ≤ T - 1 → 0 ≤ δ k ∧ δ k < 1) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ T - 1 →
        Integrable (Set.indicator {ω | w k ω ∈ metricBasin M (localMinSet U F) r}
          (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2)) P ∧
        (∀ᵐ ω ∂P,
          (Set.indicator {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r} (1 : Ω → ℝ) ω) *
            (α k) ^ 2 *
            P[Set.indicator {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r}
                (fun ω' ↦ Matrix.weightedNorm M⁻¹ (g (w k ω') (ξ k ω')) ^ 2) |
              sampleFiltration ξ hξ_meas k] ω ≤
            δ k * (r_plus - r) ^ 2)) := by
  rw [hasControlledOneStepOvershoot_def]

/-- Derivation of `HasControlledOneStepOvershoot` from `HasLocalMMomentBounds` and local
`M`-Lipschitz gradient smoothness when
`(α k) ^ 2 * (KG * (L * r) ^ 2 + K) / (r_plus - r) ^ 2 ≤ δ k < 1` for `1 ≤ k ≤ T - 1`. -/
theorem HasControlledOneStepOvershoot.of_hasLocalMMomentBounds
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {P : Measure Ω} {M : Matrix ι ι ℝ}
    {U V : Set (EuclideanSpace ℝ ι)} {r r_plus L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {α : ℕ → ℝ} {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    {ξ : ℕ → Ω → Ξ} {hξ_meas : ∀ j, Measurable (ξ j)}
    {w : ℕ → Ω → EuclideanSpace ℝ ι} {T : ℕ} {μ KG K : ℝ} {δ : ℕ → ℝ}
    (hr : 0 ≤ r) (hrr : r < r_plus) (hS : (localMinSet U F).Nonempty)
    (hsub : metricBasin M (localMinSet U F) r ⊆ V) (hVU : V ⊆ U)
    (hL : HasLocalMLipschitzGradOn M V L F)
    (hmom : HasLocalMMomentBounds P M U r F g hξ_meas w μ KG K)
    (hδ_ge : ∀ k : ℕ, 1 ≤ k → k ≤ T - 1 →
      (α k) ^ 2 * (KG * (L * r) ^ 2 + K) / (r_plus - r) ^ 2 ≤ δ k)
    (hδ_lt : ∀ k : ℕ, 1 ≤ k → k ≤ T - 1 → δ k < 1) :
    HasControlledOneStepOvershoot P M U r r_plus F α g hξ_meas w T δ := by
  rcases hasLocalMMomentBounds_iff.mp hmom with ⟨_, _, hKG, hK, _, hint, hbd⟩
  have hΔ_pos : 0 < (r_plus - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hrr)
  have hδ_nn : ∀ k : ℕ, 1 ≤ k → k ≤ T - 1 → 0 ≤ δ k := fun k hk1 hkT1 ↦
    (div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) hΔ_pos.le).trans (hδ_ge k hk1 hkT1)
  refine ⟨fun k hk1 hkT1 ↦ ⟨hδ_nn k hk1 hkT1, hδ_lt k hk1 hkT1⟩, fun k hk1 hkT1 ↦ ?_⟩
  refine ⟨(hint k hk1).2, ?_⟩
  filter_upwards [hbd k hk1] with ω hω
  by_cases hωB : w k ω ∈ metricBasin M (localMinSet U F) r
  · have hmem : ω ∈ {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r} := hωB
    rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
    have hce_le := (hω hωB).2
    have hgrad_le :=
      (hL.weightedNorm_inv_grad_le_of_mem_metricBasin hS hr hsub hVU hωB).2
    have hgrad_sq : Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 ≤ (L * r) ^ 2 :=
      pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) hgrad_le 2
    have hstep1 : (α k) ^ 2 *
        P[Set.indicator {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r}
            (fun ω' ↦ Matrix.weightedNorm M⁻¹ (g (w k ω') (ξ k ω')) ^ 2) |
          sampleFiltration ξ hξ_meas k] ω ≤
        (α k) ^ 2 * (KG * (L * r) ^ 2 + K) :=
      mul_le_mul_of_nonneg_left (hce_le.trans (by nlinarith)) (sq_nonneg _)
    exact hstep1.trans ((div_le_iff₀ hΔ_pos).mp (hδ_ge k hk1 hkT1))
  · have hnot : ω ∉ {ω' | w k ω' ∈ metricBasin M (localMinSet U F) r} := hωB
    rw [Set.indicator_of_notMem hnot, zero_mul, zero_mul]
    exact mul_nonneg (hδ_nn k hk1 hkT1) hΔ_pos.le

/-- Conditional one-step overshoot upper bound: under `HasControlledOneStepOvershoot`, for
`1 ≤ k ≤ T - 1` along `psgdIterates M α w₁ g ξ`, almost everywhere on
`w k ω ∈ metricBasin M (localMinSet U F) r` the conditional probability of exiting
`metricBasin M (localMinSet U F) r_plus` at step `k + 1` is at most `δ k`. -/
theorem condExp_overshoot_le_of_hasControlledOneStepOvershoot
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r r_plus : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {α : ℕ → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    {ξ : ℕ → Ω → Ξ} {hξ_meas : ∀ j, Measurable (ξ j)} {T : ℕ} {δ : ℕ → ℝ}
    (hM : M.PosDef) (hS : (localMinSet U F).Nonempty) (hrr : r < r_plus)
    (hg : Measurable (Function.uncurry g))
    (hov : HasControlledOneStepOvershoot P M U r r_plus F α g hξ_meas
      (psgdIterates M α w₁ g ξ) T δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T - 1) :
    ∀ᵐ ω ∂P,
      psgdIterates M α w₁ g ξ k ω ∈ metricBasin M (localMinSet U F) r →
        P[Set.indicator
            {ω' | psgdIterates M α w₁ g ξ (k + 1) ω' ∉ metricBasin M (localMinSet U F) r_plus}
            (1 : Ω → ℝ) | sampleFiltration ξ hξ_meas k] ω ≤ δ k := by
  set w := psgdIterates M α w₁ g ξ
  let ℱ := sampleFiltration ξ hξ_meas
  set Bk : Set Ω := {ω | w k ω ∈ metricBasin M (localMinSet U F) r}
  set Eout : Set Ω := {ω | w (k + 1) ω ∉ metricBasin M (localMinSet U F) r_plus}
  set Δ := r_plus - r
  have hm : ℱ k ≤ mΩ := ℱ.le k
  have hΔ : 0 < Δ := sub_pos.mpr hrr
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  have hBk_filt : MeasurableSet[ℱ k] Bk :=
    adapted_psgdIterates M α w₁ hg hξ_meas k (measurableSet_metricBasin hS hM.posSemidef r)
  have hBk_meas : MeasurableSet Bk := hm Bk hBk_filt
  have hEout_meas : MeasurableSet Eout :=
    measurable_psgdIterates M α w₁ hg hξ_meas (k + 1)
      (measurableSet_metricBasin hS hM.posSemidef r_plus).compl
  rcases (hasControlledOneStepOvershoot_iff.mp hov).2 k hk1 hkT with ⟨hint_sq, hov_ae⟩
  let Y : Ω → ℝ := Bk.indicator fun ω ↦ |α k| * Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω))
  have hY_meas : Measurable Y := by
    have hwk : Measurable (w k) := measurable_psgdIterates M α w₁ hg hξ_meas k
    exact ((continuous_const.mul (continuous_weightedNorm M⁻¹)).measurable.comp
      (hg.comp (hwk.prodMk (hξ_meas k)))).indicator hBk_meas
  have hY2_eq : (fun ω ↦ Y ω ^ 2) =
      (α k) ^ 2 • Bk.indicator
        (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2) := by
    ext1 ω
    by_cases hω : ω ∈ Bk
    · simp only [Y, hω, Set.indicator_of_mem, Pi.smul_apply, smul_eq_mul, mul_pow, sq_abs]
    · simp [Y, hω]
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) P := by
    rw [hY2_eq]
    exact hint_sq.smul ((α k) ^ 2)
  have hpt_le : ∀ ω : Ω, Bk.indicator (Eout.indicator (1 : Ω → ℝ)) ω ≤
      Set.indicator {ω' | Δ < Y ω'} (1 : Ω → ℝ) ω := fun ω ↦ by
    by_cases hωB : ω ∈ Bk
    · rw [Set.indicator_of_mem hωB]
      by_cases hωE : ω ∈ Eout
      · have hgt : Δ < Y ω := by
          have hdist := sub_lt_weightedNorm_of_mem_of_notMem_metricBasin
            hS hM.posSemidef hωB hωE
          have hw_succ : w (k + 1) ω = psgdStep M (α k) (w k ω) (g (w k ω) (ξ k ω)) :=
            psgdIterates_succ M α w₁ g ξ hk1 ω
          rw [hw_succ,
            weightedNorm_psgdStep_sub hM (α k) (w k ω) (g (w k ω) (ξ k ω))] at hdist
          simpa only [Y, hωB, Set.indicator_of_mem] using hdist
        have hmemY : ω ∈ {ω' | Δ < Y ω'} := hgt
        rw [Set.indicator_of_mem hωE, Set.indicator_of_mem hmemY]
      · rw [Set.indicator_of_notMem hωE]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    · rw [Set.indicator_of_notMem hωB]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hEout_int : Integrable (Eout.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hEout_meas
  have hce_pull : P[Bk.indicator (Eout.indicator (1 : Ω → ℝ)) | ℱ k] =ᵐ[P]
      Bk.indicator (P[Eout.indicator (1 : Ω → ℝ) | ℱ k]) :=
    MeasureTheory.condExp_indicator hEout_int hBk_filt
  have hce_mono : P[Bk.indicator (Eout.indicator (1 : Ω → ℝ)) | ℱ k] ≤ᵐ[P]
      P[Set.indicator {ω' | Δ < Y ω'} (1 : Ω → ℝ) | ℱ k] :=
    condExp_mono (hEout_int.indicator hBk_meas)
      ((integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const hY_meas))
      (Eventually.of_forall hpt_le)
  have hmarkov := condExp_indicator_gt_le_div_sq hm hΔ hY_meas hY2_int
  have hY2_ce : P[fun ω' ↦ Y ω' ^ 2 | ℱ k] =ᵐ[P]
      (α k) ^ 2 • P[Bk.indicator
        (fun ω' ↦ Matrix.weightedNorm M⁻¹ (g (w k ω') (ξ k ω')) ^ 2) | ℱ k] := by
    rw [hY2_eq]
    exact condExp_smul ((α k) ^ 2) _ (ℱ k)
  filter_upwards [hce_pull, hce_mono, hmarkov, hY2_ce, hov_ae] with
    ω hω_pull hω_mono hω_mk hω_Y2 hω_ov hωB
  have hmem : ω ∈ Bk := hωB
  have hlhs : P[Eout.indicator (1 : Ω → ℝ) | ℱ k] ω =
      P[Bk.indicator (Eout.indicator (1 : Ω → ℝ)) | ℱ k] ω := by
    rw [hω_pull, Set.indicator_of_mem hmem]
  rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul] at hω_ov
  rw [hlhs]
  refine (hω_mono.trans hω_mk).trans ?_
  rw [hω_Y2, Pi.smul_apply, smul_eq_mul, div_le_iff₀ hΔ2]
  exact hω_ov

/-- Conditional one-step containment probability lower bound: under
`HasControlledOneStepOvershoot`, for `1 ≤ k ≤ T - 1` along `psgdIterates M α w₁ g ξ`, almost
everywhere on `w k ω ∈ metricBasin M (localMinSet U F) r` the conditional probability that
`w (k + 1) ω' ∈ metricBasin M (localMinSet U F) r_plus` given `sampleFiltration ξ hξ_meas k` is at
least `1 - δ k`. -/
theorem condExp_containment_ge_of_hasControlledOneStepOvershoot
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r r_plus : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {α : ℕ → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    {ξ : ℕ → Ω → Ξ} {hξ_meas : ∀ j, Measurable (ξ j)} {T : ℕ} {δ : ℕ → ℝ}
    (hM : M.PosDef) (hS : (localMinSet U F).Nonempty) (hrr : r < r_plus)
    (hg : Measurable (Function.uncurry g))
    (hov : HasControlledOneStepOvershoot P M U r r_plus F α g hξ_meas
      (psgdIterates M α w₁ g ξ) T δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T - 1) :
    ∀ᵐ ω ∂P,
      psgdIterates M α w₁ g ξ k ω ∈ metricBasin M (localMinSet U F) r →
        1 - δ k ≤ P[Set.indicator
            {ω' | psgdIterates M α w₁ g ξ (k + 1) ω' ∈ metricBasin M (localMinSet U F) r_plus}
            (1 : Ω → ℝ) | sampleFiltration ξ hξ_meas k] ω := by
  set w := psgdIterates M α w₁ g ξ
  let ℱ := sampleFiltration ξ hξ_meas
  set Ein : Set Ω := {ω' | w (k + 1) ω' ∈ metricBasin M (localMinSet U F) r_plus}
  set Eout : Set Ω := {ω' | w (k + 1) ω' ∉ metricBasin M (localMinSet U F) r_plus}
  have hm : ℱ k ≤ mΩ := ℱ.le k
  have hEout_meas : MeasurableSet Eout :=
    measurable_psgdIterates M α w₁ hg hξ_meas (k + 1)
      (measurableSet_metricBasin hS hM.posSemidef r_plus).compl
  have hcompl : Ein.indicator (1 : Ω → ℝ) = (1 : Ω → ℝ) - Eout.indicator (1 : Ω → ℝ) := by
    ext1 ω
    by_cases hω : w (k + 1) ω ∈ metricBasin M (localMinSet U F) r_plus
    · have h1 : ω ∈ Ein := hω
      have h2 : ω ∉ Eout := not_not.mpr hω
      simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    · have h1 : ω ∉ Ein := hω
      have h2 : ω ∈ Eout := hω
      simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
  have hsub : P[(1 : Ω → ℝ) - Eout.indicator (1 : Ω → ℝ) | ℱ k] =ᵐ[P]
      P[(1 : Ω → ℝ) | ℱ k] - P[Eout.indicator (1 : Ω → ℝ) | ℱ k] :=
    condExp_sub (integrable_const (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator hEout_meas) (ℱ k)
  have hconst : P[(1 : Ω → ℝ) | ℱ k] = (1 : Ω → ℝ) := condExp_const hm (1 : ℝ)
  have hov_le := condExp_overshoot_le_of_hasControlledOneStepOvershoot hM hS hrr hg hov hk1 hkT
  rw [hcompl]
  filter_upwards [hsub, hov_le] with ω hω_sub hω_ov hωB
  rw [hω_sub, Pi.sub_apply, hconst, Pi.one_apply]
  linarith [hω_ov hωB]

/-- Unconditional one-step overshoot probability upper bound
`P.real (overshootEvent M U r r_plus F (psgdIterates M α w₁ g ξ) k) ≤ δ k` for `1 ≤ k ≤ T - 1`. -/
theorem measureReal_overshootEvent_le
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r r_plus : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {α : ℕ → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    {ξ : ℕ → Ω → Ξ} {hξ_meas : ∀ j, Measurable (ξ j)} {T : ℕ} {δ : ℕ → ℝ}
    (hM : M.PosDef) (hS : (localMinSet U F).Nonempty) (hrr : r < r_plus)
    (hg : Measurable (Function.uncurry g))
    (hov : HasControlledOneStepOvershoot P M U r r_plus F α g hξ_meas
      (psgdIterates M α w₁ g ξ) T δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T - 1) :
    P.real (overshootEvent M U r r_plus F (psgdIterates M α w₁ g ξ) k) ≤ δ k := by
  set w := psgdIterates M α w₁ g ξ
  let ℱ := sampleFiltration ξ hξ_meas
  set Bk : Set Ω := {ω | w k ω ∈ metricBasin M (localMinSet U F) r}
  set Eout : Set Ω := {ω | w (k + 1) ω ∉ metricBasin M (localMinSet U F) r_plus}
  have hm : ℱ k ≤ mΩ := ℱ.le k
  have hδ_nn : 0 ≤ δ k := ((hasControlledOneStepOvershoot_iff.mp hov).1 k hk1 hkT).1
  have hBk_filt : MeasurableSet[ℱ k] Bk :=
    adapted_psgdIterates M α w₁ hg hξ_meas k (measurableSet_metricBasin hS hM.posSemidef r)
  have hBk_meas : MeasurableSet Bk := hm Bk hBk_filt
  have hEout_meas : MeasurableSet Eout :=
    measurable_psgdIterates M α w₁ hg hξ_meas (k + 1)
      (measurableSet_metricBasin hS hM.posSemidef r_plus).compl
  have hov_eq : overshootEvent M U r r_plus F w k = Bk ∩ Eout := by
    ext ω; rw [mem_overshootEvent_iff]; rfl
  have hind_eq :
      (Bk ∩ Eout).indicator (1 : Ω → ℝ) = Bk.indicator (Eout.indicator (1 : Ω → ℝ)) := by
    ext1 ω
    by_cases hB : ω ∈ Bk <;> by_cases hE : ω ∈ Eout <;> simp [hB, hE]
  have hEout_int : Integrable (Eout.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hEout_meas
  have hce_pull : P[Bk.indicator (Eout.indicator (1 : Ω → ℝ)) | ℱ k] =ᵐ[P]
      Bk.indicator (P[Eout.indicator (1 : Ω → ℝ) | ℱ k]) :=
    MeasureTheory.condExp_indicator hEout_int hBk_filt
  have hov_le := condExp_overshoot_le_of_hasControlledOneStepOvershoot hM hS hrr hg hov hk1 hkT
  have hae_le : Bk.indicator (P[Eout.indicator (1 : Ω → ℝ) | ℱ k]) ≤ᵐ[P] fun _ ↦ δ k := by
    filter_upwards [hov_le] with ω hω
    by_cases hωB : ω ∈ Bk
    · rw [Set.indicator_of_mem hωB]
      exact hω hωB
    · rw [Set.indicator_of_notMem hωB]
      exact hδ_nn
  rw [hov_eq, ← integral_indicator_one (hBk_meas.inter hEout_meas), hind_eq,
    ← integral_condExp hm, integral_congr_ae hce_pull]
  calc ∫ ω, Bk.indicator (P[Eout.indicator (1 : Ω → ℝ) | ℱ k]) ω ∂P
      ≤ ∫ _, δ k ∂P :=
        integral_mono_ae (integrable_condExp.indicator hBk_meas) (integrable_const (δ k)) hae_le
    _ = δ k := by simp

/-- Finite-horizon union bound on the complement of `noOvershootPrefix`:
`P.real (noOvershootPrefix M U r r_plus F (psgdIterates M α w₁ g ξ) T)ᶜ ≤`
`∑ k ∈ Finset.Icc 1 (T - 1), δ k`. -/
theorem measureReal_compl_noOvershootPrefix_le
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} {r r_plus : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {α : ℕ → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    {ξ : ℕ → Ω → Ξ} {hξ_meas : ∀ j, Measurable (ξ j)} {T : ℕ} {δ : ℕ → ℝ}
    (hM : M.PosDef) (hS : (localMinSet U F).Nonempty) (hrr : r < r_plus)
    (hg : Measurable (Function.uncurry g))
    (hov : HasControlledOneStepOvershoot P M U r r_plus F α g hξ_meas
      (psgdIterates M α w₁ g ξ) T δ) :
    P.real (noOvershootPrefix M U r r_plus F (psgdIterates M α w₁ g ξ) T)ᶜ ≤
      ∑ k ∈ Finset.Icc 1 (T - 1), δ k := by
  rw [noOvershootPrefix_def]
  exact measureReal_compl_biInter_Icc_le_sum fun k hk ↦
    measureReal_overshootEvent_le hM hS hrr hg hov
      (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

end ControlledOvershoot

end Papers.arxiv_2511_19716
