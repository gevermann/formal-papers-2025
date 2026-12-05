module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Fiedler, Alessandro Scagliotti,
   "Towards optimal control of ensembles of discrete-time systems", arXiv:2511.04230,
   https://arxiv.org/abs/2511.04230. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04230.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Topology.Semicontinuity.GammaConvergence

/-!
# Measurability, $\mathcal{K}_\infty$-Continuity Bounds, and Coercivity Properties

This module formalizes Section 2.2–2.3 of Fiedler and Scagliotti, *Towards optimal control of
ensembles of discrete-time systems* (`arXiv:2511.04230`):

1. **Measurability and well-definedness of average costs**: measurability of state trajectories,
stage
   costs, terminal costs, and total costs in the ensemble parameter $\theta \in \Theta$.
2. **Comparison-function continuity of trajectories and costs**: Kellett's
   weak triangle inequality for class-$\mathcal{K}$ functions, inductive
   $\mathcal{K}_\infty$-bounds on state trajectories, and induced $\mathcal{K}_\infty$-bounds on
   stage and terminal costs (over `Fin M`, i.e., `0 ≤ m < M`).
3. **Variational preliminaries**:
   metric-space characterization of `TauCeti.TendstoGamma`, sequential lower semicontinuity,
   equivalence of strict sublevel precompactness (`IsPaperCoercive`) with
   `TauCeti.IsCoerciveFunctional`, sum and lower-bound coercivity inheritance, and
   distance-power coercivity on proper metric spaces (including `PiLp` and $\mathbb{R}^d$).

## Main declarations

* `Papers.arxiv_2511_04230.measurable_stateTrajectory`,
  `Papers.arxiv_2511_04230.measurable_stageCost_of_measurabilityAssump`,
  `Papers.arxiv_2511_04230.measurable_terminalCost_of_measurabilityAssump`,
  `Papers.arxiv_2511_04230.measurable_totalCost_of_measurabilityAssump`,
  `Papers.arxiv_2511_04230.measurable_ennreal_ofReal_totalCost_of_measurabilityAssump`: trajectory
  and cost measurability.
* `Papers.arxiv_2511_04230.stateTrajectorySeq_dist_le_sum`,
  `Papers.arxiv_2511_04230.stateTrajectory_dist_le_sum`: trajectory continuity bounds.
* `Papers.arxiv_2511_04230.stageCost_dist_le_sum`,
  `Papers.arxiv_2511_04230.terminalCost_dist_le_sum`: stage and terminal cost continuity bounds.
* `Papers.arxiv_2511_04230.IsPaperCoercive`,
  `Papers.arxiv_2511_04230.isPaperCoercive_iff_isCoerciveFunctional`,
  `Papers.arxiv_2511_04230.isCoerciveFunctional_ofReal_mul_dist_rpow`,
  `Papers.arxiv_2511_04230.isCoerciveFunctional_ofReal_mul_norm_rpow_piLp`: coercivity
  characterization and `ProperSpace` / `PiLp` examples.

## Source correspondence

* `main.tex` (`arXiv:2511.04230`):
  - `\label{lem:dteoc:ecc:functionalWelldefined}`: `measurable_stateTrajectory`,
    `measurable_stageCost_of_measurabilityAssump`, `measurable_terminalCost_of_measurabilityAssump`,
    `measurable_totalCost_of_measurabilityAssump`,
    `measurable_ennreal_ofReal_totalCost_of_measurabilityAssump`,
    `avgCost_eq_lintegral_finalCost_add_sum_of_measurabilityAssump`
  - `\label{lem:dteoc:continuityOfStates}`: `stateTrajectorySeq_dist_le_sum`,
    `stateTrajectory_dist_le_sum`
  - `\label{lem:dteoc:ecc:continuityCosts}`,
    `\label{eq:ecc:continuityFinalCost}`: `stageCost_dist_le_sum`, `terminalCost_dist_le_sum`
  - `\label{def:Gamma-conv}`: `tendstoGamma_iff_dist`
  - `\label{ex:dteco:ecc:coercivity}`: `isCoerciveFunctional_ofReal_mul_dist_rpow`,
    `isCoerciveFunctional_ofReal_mul_norm_rpow_piLp`,
    `isCoerciveFunctional_ofReal_mul_lpSum_rpow`

## Formalization Notes

* In `Example 1` (`\label{ex:dteco:ecc:coercivity}`, `main.tex:334-338`), the paper asserts
  coercivity of `z ↦ C * dist z z₀ ^ q` for every locally compact metric space `Z`, which fails on
  non-proper locally compact metric spaces (see `Papers/arxiv_2511_04230/Errata.lean` and
  `README.md#formalization-notes`); `isCoerciveFunctional_ofReal_mul_dist_rpow` establishes the
  valid version under `[ProperSpace Z]`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04230

/-! ### Measurability and Well-Definedness of Ensemble Average Costs -/

section WellDefined

variable {X U Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- Measurability of `θ ↦ stateTrajectorySeq f u (xBar₀ θ) θ n` when each step map
`p : X × Θ ↦ f p.1 (u k) p.2` and `xBar₀` are measurable. -/
theorem measurable_stateTrajectorySeq {f : X → U → Θ → X}
    (hf : ∀ v : U, Measurable (fun p : X × Θ ↦ f p.1 v p.2)) {xBar₀ : Θ → X}
    (hx₀ : Measurable xBar₀) (u : ℕ → U) (n : ℕ) :
    Measurable (fun θ ↦ stateTrajectorySeq f u (xBar₀ θ) θ n) := by
  induction n with
  | zero => exact hx₀
  | succ k ih => exact (hf (u k)).comp (ih.prodMk measurable_id)

/-- Measurability of the finite-horizon state trajectory `θ ↦ stateTrajectory hN f u (xBar₀ θ) θ n`
under `MeasurabilityAssump` and measurable initial state map `xBar₀`. -/
theorem measurable_stateTrajectory {N : ℕ} (hN : 0 < N) {f : X → U → Θ → X}
    {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ} (hm : MeasurabilityAssump f ℓ₀ F_N)
    {xBar₀ : Θ → X} (hx₀ : Measurable xBar₀) (u : Fin N → U) (n : ℕ) :
    Measurable (fun θ ↦ stateTrajectory hN f u (xBar₀ θ) θ n) :=
  measurable_stateTrajectorySeq hm.1 hx₀ (extendControl hN u) n

/-- Measurability of the stage cost `θ ↦ ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ`
under `MeasurabilityAssump` and measurable `xBar₀`. -/
theorem measurable_stageCost_of_measurabilityAssump {N : ℕ} (hN : 0 < N) {f : X → U → Θ → X}
    {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ} (hm : MeasurabilityAssump f ℓ₀ F_N)
    {xBar₀ : Θ → X} (hx₀ : Measurable xBar₀) (u : Fin N → U) (n : Fin N) :
    Measurable (fun θ ↦ ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ) :=
  (hm.2.1 (u n)).comp ((measurable_stateTrajectory hN hm hx₀ u n).prodMk measurable_id)

/-- Measurability of the terminal cost `θ ↦ F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ`
under `MeasurabilityAssump` and measurable `xBar₀`. -/
theorem measurable_terminalCost_of_measurabilityAssump {N : ℕ} (hN : 0 < N) {f : X → U → Θ → X}
    {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ} (hm : MeasurabilityAssump f ℓ₀ F_N)
    {xBar₀ : Θ → X} (hx₀ : Measurable xBar₀) (u : Fin N → U) :
    Measurable (fun θ ↦ F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ) :=
  hm.2.2.comp ((measurable_stateTrajectory hN hm hx₀ u N).prodMk measurable_id)

/-- Measurability of `θ ↦ totalCost0 hN f ℓ₀ F_N u (xBar₀ θ) θ` under `MeasurabilityAssump` and
measurable `xBar₀`. -/
theorem measurable_totalCost0_of_measurabilityAssump {N : ℕ} (hN : 0 < N) {f : X → U → Θ → X}
    {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ} (hm : MeasurabilityAssump f ℓ₀ F_N)
    {xBar₀ : Θ → X} (hx₀ : Measurable xBar₀) (u : Fin N → U) :
    Measurable (fun θ ↦ totalCost0 hN f ℓ₀ F_N u (xBar₀ θ) θ) := by
  have hsum :
      Measurable (fun θ ↦ ∑ n : Fin N, ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ) :=
    Finset.measurable_sum Finset.univ fun n _ ↦
      measurable_stageCost_of_measurabilityAssump hN hm hx₀ u n
  have hadd :
      Measurable (fun θ ↦
        (∑ n : Fin N, ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ) +
          F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ) :=
    hsum.add (measurable_terminalCost_of_measurabilityAssump hN hm hx₀ u)
  simpa only [totalCost0_def] using hadd

/-- Measurability of `θ ↦ totalCost hN f ℓ₀ ℓu F_N u (xBar₀ θ) θ` under `MeasurabilityAssump`
and measurable `xBar₀`. -/
theorem measurable_totalCost_of_measurabilityAssump {N : ℕ} (hN : 0 < N) {f : X → U → Θ → X}
    {ℓ₀ : X → U → Θ → ℝ} (ℓu : U → ℝ) {F_N : X → Θ → ℝ} (hm : MeasurabilityAssump f ℓ₀ F_N)
    {xBar₀ : Θ → X} (hx₀ : Measurable xBar₀) (u : Fin N → U) :
    Measurable (fun θ ↦ totalCost hN f ℓ₀ ℓu F_N u (xBar₀ θ) θ) := by
  have hEq :
      (fun θ ↦ totalCost hN f ℓ₀ ℓu F_N u (xBar₀ θ) θ) =
        fun θ ↦ (∑ n : Fin N, ℓu (u n)) + totalCost0 hN f ℓ₀ F_N u (xBar₀ θ) θ :=
    funext fun θ ↦ totalCost_eq_sum_add_totalCost0 hN f ℓ₀ ℓu F_N u (xBar₀ θ) θ
  rw [hEq]
  exact (measurable_totalCost0_of_measurabilityAssump hN hm hx₀ u).const_add _

/-- Measurability of the `[0, ∞]`-valued integrand
`θ ↦ ENNReal.ofReal (totalCost hN f ℓ₀ ℓu F_N u (xBar₀ θ) θ)` defining `avgCost`. -/
theorem measurable_ennreal_ofReal_totalCost_of_measurabilityAssump {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} (ℓu : U → ℝ) {F_N : X → Θ → ℝ}
    (hm : MeasurabilityAssump f ℓ₀ F_N) {xBar₀ : Θ → X} (hx₀ : Measurable xBar₀)
    (u : Fin N → U) :
    Measurable (fun θ ↦ ENNReal.ofReal (totalCost hN f ℓ₀ ℓu F_N u (xBar₀ θ) θ)) :=
  (measurable_totalCost_of_measurabilityAssump hN ℓu hm hx₀ u).ennreal_ofReal

/-- Additive decomposition of `avgCost` under `MeasurabilityAssump`, measurable `xBar₀`, and
nonnegative `ℓ₀`, `ℓu`, and `F_N`. -/
theorem avgCost_eq_lintegral_finalCost_add_sum_of_measurabilityAssump {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ}
    (hm : MeasurabilityAssump f ℓ₀ F_N) {xBar₀ : Θ → X} (hx₀ : Measurable xBar₀)
    (hℓ₀_nonneg : ∀ x u θ, 0 ≤ ℓ₀ x u θ) (hℓu_nonneg : ∀ u, 0 ≤ ℓu u)
    (hF_nonneg : ∀ x θ, 0 ≤ F_N x θ) (u : Fin N → U) (μ : ProbabilityMeasure Θ) :
    avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ =
      (∫⁻ θ, ENNReal.ofReal (F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ) ∂(μ : Measure Θ)) +
        (∑ n : Fin N, ENNReal.ofReal (ℓu (u n))) +
        ∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
          (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ) ∂(μ : Measure Θ) :=
  avgCost_eq_lintegral_finalCost_add_sum hN f xBar₀ hℓ₀_nonneg hℓu_nonneg hF_nonneg
    (measurable_stageCost_of_measurabilityAssump hN hm hx₀) u μ

end WellDefined

/-! ### Comparison-Function Inequalities and Continuity of Trajectories and Costs -/

section ComparisonBounds

/-- Kellett's weak triangle inequality for class-$\mathcal{K}$ comparison functions:
`α (s + t) ≤ α (2 * s) + α (2 * t)` for all `0 ≤ s, t`
(`\cite[Equation~(8)]{kellett2014compendium}`). -/
theorem isClassK_weak_triangle {α : ℝ → ℝ} (hα : ODE.IsClassK α) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    α (s + t) ≤ α (2 * s) + α (2 * t) := by
  have h2s : 0 ≤ 2 * s := by linarith
  have h2t : 0 ≤ 2 * t := by linarith
  rcases le_total s t with hst | hts
  · have hle : s + t ≤ 2 * t := by linarith
    exact (hα.monotoneOn (add_nonneg hs ht) h2t hle).trans
      (le_add_of_nonneg_of_le (hα.nonneg h2s) le_rfl)
  · have hle : s + t ≤ 2 * s := by linarith
    exact (hα.monotoneOn (add_nonneg hs ht) h2s hle).trans
      (le_add_of_nonneg_right (hα.nonneg h2t))

/-- Iterated weak triangle inequality for a finite sum `∑ i : Fin k, x i` of nonnegative terms. -/
theorem isClassK_apply_finset_sum_le {α : ℝ → ℝ} (hα : ODE.IsClassK α) :
    ∀ {k : ℕ} {x : Fin k → ℝ}, (∀ i, 0 ≤ x i) →
      α (∑ i : Fin k, x i) ≤ ∑ i : Fin k, α ((2 : ℝ) ^ (i.1 + 1) * x i)
  | 0, x, _ => by simp [hα.map_zero]
  | k + 1, x, hx => by
    rw [Fin.sum_univ_succ]
    have hsum_nonneg : 0 ≤ ∑ i : Fin k, x i.succ := Finset.sum_nonneg fun i _ ↦ hx i.succ
    have h1 := isClassK_weak_triangle hα (hx 0) hsum_nonneg
    have h2 : α (2 * ∑ i : Fin k, x i.succ) ≤
        ∑ i : Fin k, α ((2 : ℝ) ^ (i.1 + 1) * (2 * x i.succ)) := by
      rw [Finset.mul_sum]
      exact isClassK_apply_finset_sum_le hα fun i ↦ mul_nonneg (by positivity) (hx i.succ)
    calc
      α (x 0 + ∑ i : Fin k, x i.succ)
          ≤ α (2 * x 0) + α (2 * ∑ i : Fin k, x i.succ) := h1
      _ ≤ α (2 * x 0) + ∑ i : Fin k, α ((2 : ℝ) ^ (i.1 + 1) * (2 * x i.succ)) :=
          add_le_add_right h2 _
      _ = ∑ i : Fin (k + 1), α ((2 : ℝ) ^ (i.1 + 1) * x i) := by
          rw [Fin.sum_univ_succ]
          congr 1
          · simp
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            simp only [Fin.val_succ, pow_succ]
            ring

/-- Inner positive scaling `r ↦ α (c * r)` (`0 < c`) preserves class $\mathcal{K}_\infty$. -/
theorem isClassKInf_comp_const_mul {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {c : ℝ} (hc : 0 < c) :
    ODE.IsClassKInf (fun r ↦ α (c * r)) := by
  have hlin : ODE.IsClassKInf (fun r ↦ c * r) := ODE.isClassKInf_mul_left hc
  simpa only [Function.comp_def] using hα.comp hlin

/-- Composition `r ↦ α₁ (c * α₂ r)` (`0 < c`) preserves class $\mathcal{K}_\infty$. -/
theorem isClassKInf_comp_const_mul_comp {α₁ α₂ : ℝ → ℝ} (hα₁ : ODE.IsClassKInf α₁)
    (hα₂ : ODE.IsClassKInf α₂) {c : ℝ} (hc : 0 < c) :
    ODE.IsClassKInf (fun r ↦ α₁ (c * α₂ r)) :=
  (isClassKInf_comp_const_mul hα₁ hc).comp hα₂

end ComparisonBounds

section TrajectoryAndCostContinuity

variable {X U Θ : Type*} [MetricSpace X] [MetricSpace U]

/-- **Trajectory continuity** (`\label{lem:dteoc:continuityOfStates}`, sequence form): under
`TransitionContinuityAssump f`, for every `0 < M` there exist `α : Fin M → (ℝ → ℝ)` in
$\mathcal{K}_\infty$ bounding
`dist (stateTrajectorySeq f u x₀ θ M) (stateTrajectorySeq f u' x₀ θ M)`
by `∑ m : Fin M, α m (dist (u m) (u' m))`. -/
theorem stateTrajectorySeq_dist_le_sum {f : X → U → Θ → X} (hf : TransitionContinuityAssump f)
    {M : ℕ} (hM : 0 < M) :
    ∃ α : Fin M → (ℝ → ℝ), (∀ m, ODE.IsClassKInf (α m)) ∧
      ∀ (x₀ : X) (θ : Θ) (u u' : ℕ → U),
        dist (stateTrajectorySeq f u x₀ θ M) (stateTrajectorySeq f u' x₀ θ M) ≤
          ∑ m : Fin M, α m (dist (u m) (u' m)) := by
  obtain ⟨α_x, α_u, hαx, hαu, hstep⟩ := hf
  induction M, hM using Nat.le_induction with
  | base =>
    refine ⟨fun _ ↦ α_u, fun _ ↦ hαu, fun x₀ θ u u' ↦ ?_⟩
    simp only [stateTrajectorySeq_succ, stateTrajectorySeq_zero, Fin.sum_univ_one, Fin.val_zero]
    calc
      dist (f x₀ (u 0) θ) (f x₀ (u' 0) θ)
          ≤ α_x (dist x₀ x₀) + α_u (dist (u 0) (u' 0)) := hstep x₀ x₀ (u 0) (u' 0) θ
      _ = α_u (dist (u 0) (u' 0)) := by simp [hαx.isClassK.map_zero]
  | succ k hk ih =>
    obtain ⟨α_prev, hα_prev, hbound_prev⟩ := ih
    let α : Fin (k + 1) → (ℝ → ℝ) :=
      Fin.snoc (fun m : Fin k ↦ fun r ↦ α_x ((2 : ℝ) ^ (m.1 + 1) * α_prev m r)) α_u
    refine ⟨α, fun m ↦ ?_, fun x₀ θ u u' ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) m
      · simpa only [α, Fin.snoc_last] using hαu
      · simpa only [α, Fin.snoc_castSucc] using
          isClassKInf_comp_const_mul_comp hαx (hα_prev j) (by positivity)
    · rw [Fin.sum_univ_castSucc]
      simp only [α, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
        stateTrajectorySeq_succ]
      have h1 := hstep (stateTrajectorySeq f u x₀ θ k) (stateTrajectorySeq f u' x₀ θ k)
        (u k) (u' k) θ
      have h2 := hαx.isClassK.monotoneOn dist_nonneg
        (Finset.sum_nonneg fun m _ ↦ (hα_prev m).isClassK.nonneg dist_nonneg)
        (hbound_prev x₀ θ u u')
      have h3 := isClassK_apply_finset_sum_le hαx.isClassK
        (x := fun m : Fin k ↦ α_prev m (dist (u m) (u' m)))
        fun m ↦ (hα_prev m).isClassK.nonneg dist_nonneg
      linarith

/-- **Trajectory continuity** (`\label{lem:dteoc:continuityOfStates}`, finite-horizon form for
`0 < M ≤ N`): bounds `dist (stateTrajectory hN f u x₀ θ M) (stateTrajectory hN f u' x₀ θ M)` for
`u u' : Fin N → U`. -/
theorem stateTrajectory_dist_le_sum {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hMN : M ≤ N)
    {f : X → U → Θ → X} (hf : TransitionContinuityAssump f) :
    ∃ α : Fin M → (ℝ → ℝ), (∀ m, ODE.IsClassKInf (α m)) ∧
      ∀ (x₀ : X) (θ : Θ) (u u' : Fin N → U),
        dist (stateTrajectory hN f u x₀ θ M) (stateTrajectory hN f u' x₀ θ M) ≤
          ∑ m : Fin M,
            α m (dist (u ⟨m.1, lt_of_lt_of_le m.2 hMN⟩) (u' ⟨m.1, lt_of_lt_of_le m.2 hMN⟩)) := by
  obtain ⟨α, hα, hseq⟩ := stateTrajectorySeq_dist_le_sum hf hM
  refine ⟨α, hα, fun x₀ θ u u' ↦ ?_⟩
  rw [stateTrajectory_def, stateTrajectory_def]
  refine (hseq x₀ θ (extendControl hN u) (extendControl hN u')).trans_eq ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmN : m.1 < N := lt_of_lt_of_le m.2 hMN
  simp [extendControl_of_lt hN u hmN, extendControl_of_lt hN u' hmN]

/-- **Stage-cost continuity** (`\label{eq:ecc:continuityStageCosts}` in
`\label{lem:dteoc:ecc:continuityCosts}`, general step `n < N`): for any `n : Fin N`, the
difference `|ℓ₀ (ϕ_u(n), u(n), θ) - ℓ₀ (ϕ_{u'}(n), u'(n), θ)|` is bounded by a
$\mathcal{K}_\infty$-sum over the first `n + 1` inputs `0 ≤ m ≤ n`. -/
theorem stageCost_dist_le_sum_of_lt {N : ℕ} (hN : 0 < N) {f : X → U → Θ → X}
    {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ}
    (hf : TransitionContinuityAssump f) (hℓ : LossContinuityAssump ℓ₀ ℓu F_N) (n : Fin N) :
    ∃ α : Fin (n.1 + 1) → (ℝ → ℝ), (∀ m, ODE.IsClassKInf (α m)) ∧
      ∀ (x₀ : X) (θ : Θ) (u u' : Fin N → U),
        |ℓ₀ (stateTrajectory hN f u x₀ θ n) (u n) θ -
          ℓ₀ (stateTrajectory hN f u' x₀ θ n) (u' n) θ| ≤
            ∑ m : Fin (n.1 + 1),
              α m (dist (u ⟨m.1, Nat.lt_of_lt_of_le m.2 n.2⟩)
                (u' ⟨m.1, Nat.lt_of_lt_of_le m.2 n.2⟩)) := by
  obtain ⟨⟨γ_x, γ_u, hγx, hγu, hℓ₀_step⟩, -, -⟩ := hℓ
  rcases Nat.eq_zero_or_pos n.1 with hn0 | hn_pos
  · have hn_eq : n = ⟨0, hN⟩ := Fin.ext hn0
    subst hn_eq
    refine ⟨fun _ ↦ γ_u, fun _ ↦ hγu, fun x₀ θ u u' ↦ ?_⟩
    simp only [stateTrajectory_zero]
    calc
      |ℓ₀ x₀ (u ⟨0, hN⟩) θ - ℓ₀ x₀ (u' ⟨0, hN⟩) θ|
          ≤ γ_x (dist x₀ x₀) + γ_u (dist (u ⟨0, hN⟩) (u' ⟨0, hN⟩)) :=
            hℓ₀_step x₀ x₀ (u ⟨0, hN⟩) (u' ⟨0, hN⟩) θ
      _ = γ_u (dist (u ⟨0, hN⟩) (u' ⟨0, hN⟩)) := by simp [hγx.isClassK.map_zero]
      _ ≤ ∑ m : Fin ((⟨0, hN⟩ : Fin N).1 + 1),
            γ_u (dist (u ⟨m.1, Nat.lt_of_lt_of_le m.2 (⟨0, hN⟩ : Fin N).2⟩)
              (u' ⟨m.1, Nat.lt_of_lt_of_le m.2 (⟨0, hN⟩ : Fin N).2⟩)) :=
        Finset.single_le_sum (fun _ _ ↦ hγu.isClassK.nonneg dist_nonneg)
          (Finset.mem_univ (⟨0, Nat.zero_lt_succ _⟩ : Fin ((⟨0, hN⟩ : Fin N).1 + 1)))
  · obtain ⟨k, hk_succ⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hk_pos : 0 < k + 1 := Nat.succ_pos k
    have hk_le : k + 1 ≤ N := by omega
    obtain ⟨β, hβ, htraj⟩ := stateTrajectory_dist_le_sum hN hk_pos hk_le hf
    let α' : Fin (k + 2) → (ℝ → ℝ) :=
      Fin.snoc (fun m : Fin (k + 1) ↦ fun r ↦ γ_x ((2 : ℝ) ^ (m.1 + 1) * β m r)) γ_u
    have hα' : ∀ i : Fin (k + 2), ODE.IsClassKInf (α' i) := by
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [α', Fin.snoc_last] using hγu
      · simpa only [α', Fin.snoc_castSucc] using
          isClassKInf_comp_const_mul_comp hγx (hβ j) (by positivity)
    let e : Fin (n.1 + 1) ≃ Fin (k + 2) := finCongr (by omega)
    refine ⟨fun m ↦ α' (e m), fun m ↦ hα' (e m), fun x₀ θ u u' ↦ ?_⟩
    have hsum_eq :
        (∑ m : Fin (n.1 + 1),
          α' (e m) (dist (u ⟨m.1, Nat.lt_of_lt_of_le m.2 n.2⟩)
            (u' ⟨m.1, Nat.lt_of_lt_of_le m.2 n.2⟩))) =
        ∑ i : Fin (k + 2),
          α' i (dist (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩)
            (u' ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩)) := by
      refine Equiv.sum_comp e fun i ↦
        α' i (dist (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩)
          (u' ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩))
    rw [hsum_eq, Fin.sum_univ_castSucc]
    simp only [α', Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    have h1 := hℓ₀_step (stateTrajectory hN f u x₀ θ n) (stateTrajectory hN f u' x₀ θ n)
      (u n) (u' n) θ
    have htraj' :
        dist (stateTrajectory hN f u x₀ θ n) (stateTrajectory hN f u' x₀ θ n) ≤
          ∑ m : Fin (k + 1),
            β m (dist (u ⟨m.1, lt_of_lt_of_le m.2 hk_le⟩)
              (u' ⟨m.1, lt_of_lt_of_le m.2 hk_le⟩)) := by
      simpa only [hk_succ] using htraj x₀ θ u u'
    have h2 := hγx.isClassK.monotoneOn dist_nonneg
      (Finset.sum_nonneg fun m _ ↦ (hβ m).isClassK.nonneg dist_nonneg) htraj'
    have h3 := isClassK_apply_finset_sum_le hγx.isClassK
      (x := fun m : Fin (k + 1) ↦
        β m (dist (u ⟨m.1, lt_of_lt_of_le m.2 hk_le⟩) (u' ⟨m.1, lt_of_lt_of_le m.2 hk_le⟩)))
      fun m ↦ (hβ m).isClassK.nonneg dist_nonneg
    have hlast_idx :
        (⟨k + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self (k + 1)) (by omega)⟩ : Fin N) = n :=
      Fin.ext hk_succ.symm
    rw [hlast_idx]
    linarith

/-- **Stage-cost continuity** (`\label{eq:ecc:continuityStageCosts}` in
`\label{lem:dteoc:ecc:continuityCosts}`, step `M - 1` for `u, u' : Fin M → U`): bounds
`|ℓ₀ (ϕ_u(M - 1), u(M - 1), θ) - ℓ₀ (ϕ_{u'}(M - 1), u'(M - 1), θ)|` over `Fin M`. -/
theorem stageCost_dist_le_sum {M : ℕ} (hM : 0 < M) {f : X → U → Θ → X}
    {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ}
    (hf : TransitionContinuityAssump f) (hℓ : LossContinuityAssump ℓ₀ ℓu F_N) :
    ∃ α : Fin M → (ℝ → ℝ), (∀ m, ODE.IsClassKInf (α m)) ∧
      ∀ (x₀ : X) (θ : Θ) (u u' : Fin M → U),
        |ℓ₀ (stateTrajectory hM f u x₀ θ (M - 1)) (u ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩) θ -
          ℓ₀ (stateTrajectory hM f u' x₀ θ (M - 1)) (u' ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩) θ| ≤
            ∑ m : Fin M, α m (dist (u m) (u' m)) := by
  have hsub_lt : M - 1 < M := Nat.sub_lt hM Nat.one_pos
  have hsub_succ : M - 1 + 1 = M := Nat.sub_add_cancel hM
  obtain ⟨α', hα', hbound⟩ := stageCost_dist_le_sum_of_lt hM hf hℓ ⟨M - 1, hsub_lt⟩
  let e : Fin M ≃ Fin (M - 1 + 1) := finCongr hsub_succ.symm
  refine ⟨fun m ↦ α' (e m), fun m ↦ hα' (e m), fun x₀ θ u u' ↦ ?_⟩
  refine (hbound x₀ θ u u').trans_eq ?_
  rw [← Equiv.sum_comp e]
  rfl

/-- **Terminal-cost continuity** (`\label{eq:ecc:continuityFinalCost}` in
`\label{lem:dteoc:ecc:continuityCosts}`): under Assumptions 1 and 2, for every `0 < M` there
exist `γ : Fin M → (ℝ → ℝ)` in $\mathcal{K}_\infty$ bounding
`|F_N (ϕ_u(M), θ) - F_N (ϕ_{u'}(M), θ)|` by `∑ m : Fin M, γ m (dist (u m) (u' m))`
(`0 ≤ m < M`). -/
theorem terminalCost_dist_le_sum {M : ℕ} (hM : 0 < M) {f : X → U → Θ → X}
    {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ}
    (hf : TransitionContinuityAssump f) (hℓ : LossContinuityAssump ℓ₀ ℓu F_N) :
    ∃ γ : Fin M → (ℝ → ℝ), (∀ m, ODE.IsClassKInf (γ m)) ∧
      ∀ (x₀ : X) (θ : Θ) (u u' : Fin M → U),
        |F_N (stateTrajectory hM f u x₀ θ M) θ - F_N (stateTrajectory hM f u' x₀ θ M) θ| ≤
          ∑ m : Fin M, γ m (dist (u m) (u' m)) := by
  obtain ⟨-, -, γ_N, hγN, hFN_step⟩ := hℓ
  obtain ⟨β, hβ, htraj⟩ := stateTrajectory_dist_le_sum hM hM le_rfl hf
  refine ⟨fun m r ↦ γ_N ((2 : ℝ) ^ (m.1 + 1) * β m r),
    fun m ↦ isClassKInf_comp_const_mul_comp hγN (hβ m) (by positivity), fun x₀ θ u u' ↦ ?_⟩
  have h1 := hFN_step (stateTrajectory hM f u x₀ θ M) (stateTrajectory hM f u' x₀ θ M) θ
  have h2 := hγN.isClassK.monotoneOn dist_nonneg
    (Finset.sum_nonneg fun m _ ↦ (hβ m).isClassK.nonneg dist_nonneg) (htraj x₀ θ u u')
  have h3 := isClassK_apply_finset_sum_le hγN.isClassK
    (x := fun m : Fin M ↦ β m (dist (u m) (u' m)))
    fun m ↦ (hβ m).isClassK.nonneg dist_nonneg
  exact h1.trans (h2.trans h3)

end TrajectoryAndCostContinuity

/-! ### Variational Background: Metric $\Gamma$-Convergence, Semicontinuity, and Coercivity -/

section VariationalPreliminaries

/-- Metric-space equivalence between `TauCeti.TendstoGamma` and the paper's distance-convergence
definition (`\label{def:Gamma-conv}`, `main.tex:301-315`). -/
theorem tendstoGamma_iff_dist {Z : Type*} [PseudoMetricSpace Z] (F : ℕ → Z → EReal)
    (f : Z → EReal) :
    TauCeti.TendstoGamma F f ↔
      (∀ (z : Z) (z_seq : ℕ → Z),
        Tendsto (fun k ↦ dist (z_seq k) z) atTop (𝓝 0) →
          f z ≤ liminf (fun k ↦ F k (z_seq k)) atTop) ∧
      (∀ z : Z, ∃ z_seq : ℕ → Z,
        Tendsto (fun k ↦ dist (z_seq k) z) atTop (𝓝 0) ∧
          limsup (fun k ↦ F k (z_seq k)) atTop ≤ f z) := by
  simp_rw [← tendsto_iff_dist_tendsto_zero]
  exact ⟨fun h ↦ ⟨fun _ _ hu ↦ h.le_liminf hu, h.exists_tendsto_limsup_le⟩,
    fun h ↦ ⟨fun _ _ hu ↦ h.1 _ _ hu, h.2⟩⟩

/-- Sequential characterization of lower semicontinuity on first-countable spaces
(`main.tex:318-324`). -/
theorem lowerSemicontinuous_iff_seq {Z β : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    [CompleteLinearOrder β] {g : Z → β} :
    LowerSemicontinuous g ↔
      ∀ (z_seq : ℕ → Z) (z : Z), Tendsto z_seq atTop (𝓝 z) → g z ≤ liminf (g ∘ z_seq) atTop := by
  refine ⟨fun hg z_seq z hz ↦ ?_, fun hseq ↦ ?_⟩
  · exact (lowerSemicontinuous_iff_le_liminf.mp hg z).trans (hz.liminf_le_liminf_comp (u := g))
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    rw [← isSeqClosed_iff_isClosed]
    intro u z hu hz
    have hle : liminf (g ∘ u) atTop ≤ y := liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (hu n)
    exact (hseq u z hz).trans hle

/-- Strict-threshold precompactness definition of coercivity (`main.tex:327-330`) for
`[0, ∞]`-valued functionals: for every `t : ℝ`, the sublevel `{z | g z < ENNReal.ofReal t}` has
compact closure. -/
@[expose] def IsPaperCoercive {Z : Type*} [TopologicalSpace Z] (g : Z → ℝ≥0∞) : Prop :=
  ∀ t : ℝ, IsCompact (closure {z : Z | g z < ENNReal.ofReal t})

/-- Definitional unfolding of `IsPaperCoercive`. -/
theorem isPaperCoercive_def {Z : Type*} [TopologicalSpace Z] (g : Z → ℝ≥0∞) :
    IsPaperCoercive g = ∀ t : ℝ, IsCompact (closure {z : Z | g z < ENNReal.ofReal t}) :=
  rfl

/-- Characterization of `IsPaperCoercive`. -/
@[simp]
theorem isPaperCoercive_iff {Z : Type*} [TopologicalSpace Z] {g : Z → ℝ≥0∞} :
    IsPaperCoercive g ↔ ∀ t : ℝ, IsCompact (closure {z : Z | g z < ENNReal.ofReal t}) :=
  Iff.rfl

/-- Equivalence between strict-sublevel coercivity (`IsPaperCoercive`, `main.tex:327-330`) and
closed-sublevel coercivity (`TauCeti.IsCoerciveFunctional`) on arbitrary topological spaces. -/
theorem isPaperCoercive_iff_isCoerciveFunctional {Z : Type*} [TopologicalSpace Z]
    {g : Z → ℝ≥0∞} :
    IsPaperCoercive g ↔ TauCeti.IsCoerciveFunctional g := by
  rw [isPaperCoercive_iff, TauCeti.isCoerciveFunctional_iff]
  constructor
  · intro h t ht
    have hsub : {z : Z | g z ≤ t} ⊆ {z : Z | g z < ENNReal.ofReal (t.toReal + 1)} := by
      intro z hz
      rw [Set.mem_ofPred_eq] at hz ⊢
      calc
        g z ≤ t := hz
        _ = ENNReal.ofReal t.toReal := (ENNReal.ofReal_toReal ht).symm
        _ < ENNReal.ofReal (t.toReal + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one t.toReal)
    exact (h (t.toReal + 1)).of_isClosed_subset isClosed_closure (closure_mono hsub)
  · intro h t
    by_cases ht : 0 < t
    · have hsub : {z : Z | g z < ENNReal.ofReal t} ⊆ {z : Z | g z ≤ ENNReal.ofReal t} :=
        fun _ hz ↦ le_of_lt (show g _ < ENNReal.ofReal t from hz)
      exact (h (ENNReal.ofReal t) ENNReal.ofReal_ne_top).of_isClosed_subset isClosed_closure
        (closure_mono hsub)
    · have hempty : {z : Z | g z < ENNReal.ofReal t} = ∅ := by
        ext z
        rw [Set.mem_ofPred_eq]
        simp only [mem_empty_iff_false, iff_false, not_lt]
        rw [ENNReal.ofReal_of_nonpos (not_lt.mp ht)]
        exact zero_le
      simp [hempty]

/-- If `g₁ ≤ g₂` pointwise and `g₁` is coercive, then `g₂` is coercive (`main.tex:332`). -/
theorem isCoerciveFunctional_of_le {Z : Type*} [TopologicalSpace Z] {g₁ g₂ : Z → ℝ≥0∞}
    (h₁ : TauCeti.IsCoerciveFunctional g₁) (hle : ∀ z, g₁ z ≤ g₂ z) :
    TauCeti.IsCoerciveFunctional g₂ := by
  rw [TauCeti.isCoerciveFunctional_iff] at h₁ ⊢
  intro t ht
  have hsub : {z : Z | g₂ z ≤ t} ⊆ {z : Z | g₁ z ≤ t} := fun z hz ↦ (hle z).trans hz
  exact (h₁ t ht).of_isClosed_subset isClosed_closure (closure_mono hsub)

/-- The pointwise sum of two coercive `[0, ∞]`-valued functionals is coercive (`main.tex:331`). -/
theorem isCoerciveFunctional_add {Z : Type*} [TopologicalSpace Z] {g₁ g₂ : Z → ℝ≥0∞}
    (h₁ : TauCeti.IsCoerciveFunctional g₁) (_h₂ : TauCeti.IsCoerciveFunctional g₂) :
    TauCeti.IsCoerciveFunctional (fun z ↦ g₁ z + g₂ z) := by
  rw [TauCeti.isCoerciveFunctional_iff] at h₁ ⊢
  intro t ht
  have hsub : {z : Z | g₁ z + g₂ z ≤ t} ⊆ {z : Z | g₁ z ≤ t} :=
    fun z hz ↦ (le_add_of_nonneg_right (zero_le (a := g₂ z))).trans hz
  exact (h₁ t ht).of_isClosed_subset isClosed_closure (closure_mono hsub)

/-- **Repaired Example 1 (`\label{ex:dteco:ecc:coercivity}`, general proper metric space)**: on a
`ProperSpace` metric space `(Z, d_Z)`, `z ↦ C * (dist z z₀) ^ q` is coercive for all `0 < C, q`. -/
theorem isCoerciveFunctional_ofReal_mul_dist_rpow {Z : Type*} [PseudoMetricSpace Z]
    [ProperSpace Z] (z₀ : Z) {C q : ℝ} (hC : 0 < C) (hq : 0 < q) :
    TauCeti.IsCoerciveFunctional (fun z ↦ ENNReal.ofReal (C * dist z z₀ ^ q)) := by
  rw [TauCeti.isCoerciveFunctional_iff_exists_isCompact]
  intro t
  let R : ℝ := ((t : ℝ) / C) ^ ((1 : ℝ) / q)
  refine ⟨Metric.closedBall z₀ R, isCompact_closedBall z₀ R, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall]
  have h1 : C * dist z z₀ ^ q ≤ (t : ℝ) := by
    have h := (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hz
    simpa only [ENNReal.coe_toReal] using h
  have h2 : dist z z₀ ^ q ≤ (t : ℝ) / C := (le_div_iff₀' hC).mpr h1
  have h3 : (dist z z₀ ^ q) ^ ((1 : ℝ) / q) ≤ ((t : ℝ) / C) ^ ((1 : ℝ) / q) :=
    Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg q) h2 (by positivity)
  rwa [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hq.ne', Real.rpow_one] at h3

/-- **Example 1 (`\label{ex:dteco:ecc:coercivity}`, `PiLp` / `ℝ^d` specialization for
`1 ≤ p < ∞`)**: on `PiLp p (fun _ : Fin d ↦ ℝ)` with `[Fact (1 ≤ p)]` and `p ≠ ⊤`,
`z ↦ C * ‖z‖ ^ q` is coercive for all `0 < C, q`. -/
theorem isCoerciveFunctional_ofReal_mul_norm_rpow_piLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (d : ℕ)
    {C q : ℝ} (hC : 0 < C) (hq : 0 < q) :
    TauCeti.IsCoerciveFunctional
      (fun z : PiLp p (fun _ : Fin d ↦ ℝ) ↦ ENNReal.ofReal (C * ‖z‖ ^ q)) := by
  simpa only [dist_zero_right] using
    isCoerciveFunctional_ofReal_mul_dist_rpow (0 : PiLp p (fun _ : Fin d ↦ ℝ)) hC hq

/-- **Example 1 (`\label{ex:dteco:ecc:coercivity}`, coordinate `p`-power formula for all `0 < p`)**:
on `Fin d → ℝ`, `z ↦ C * ((∑ i : Fin d, |z i| ^ p) ^ (1 / p)) ^ q` is coercive for all
`0 < C, q, p` (covering `0 < p < 1` as well as `1 ≤ p`). -/
theorem isCoerciveFunctional_ofReal_mul_lpSum_rpow (d : ℕ) {C q p : ℝ} (hC : 0 < C) (hq : 0 < q)
    (hp : 0 < p) :
    TauCeti.IsCoerciveFunctional
      (fun z : Fin d → ℝ ↦ ENNReal.ofReal (C * ((∑ i : Fin d, |z i| ^ p) ^ (1 / p)) ^ q)) := by
  rw [TauCeti.isCoerciveFunctional_iff_exists_isCompact]
  intro t
  let R : ℝ := ((t : ℝ) / C) ^ ((1 : ℝ) / q)
  refine ⟨Set.pi univ fun _ : Fin d ↦ Set.Icc (-R) R,
    isCompact_univ_pi fun _ ↦ isCompact_Icc, fun z hz i _ ↦ ?_⟩
  rw [Set.mem_Icc, ← abs_le]
  have hsum_nonneg : 0 ≤ ∑ j : Fin d, |z j| ^ p :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have h1 : C * ((∑ j : Fin d, |z j| ^ p) ^ (1 / p)) ^ q ≤ (t : ℝ) := by
    have h := (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hz
    simpa only [ENNReal.coe_toReal] using h
  have h2 : ((∑ j : Fin d, |z j| ^ p) ^ (1 / p)) ^ q ≤ (t : ℝ) / C := (le_div_iff₀' hC).mpr h1
  have h3 : (((∑ j : Fin d, |z j| ^ p) ^ (1 / p)) ^ q) ^ ((1 : ℝ) / q) ≤
      ((t : ℝ) / C) ^ ((1 : ℝ) / q) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (Real.rpow_nonneg hsum_nonneg _) _) h2 (by positivity)
  rw [← Real.rpow_mul (Real.rpow_nonneg hsum_nonneg _), mul_one_div_cancel hq.ne',
    Real.rpow_one] at h3
  have hi_le : |z i| ^ p ≤ ∑ j : Fin d, |z j| ^ p :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i)
  have hi_rpow : (|z i| ^ p) ^ (1 / p) ≤ (∑ j : Fin d, |z j| ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hi_le (by positivity)
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hi_rpow
  exact hi_rpow.trans h3

end VariationalPreliminaries

end Papers.arxiv_2511_04230
