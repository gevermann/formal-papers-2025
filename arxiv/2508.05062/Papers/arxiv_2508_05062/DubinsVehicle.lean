module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thom Badings, Alessandro Abate,
   "Probabilistic Alternating Simulations for Policy Synthesis in Uncertain Stochastic Dynamical
   Systems", arXiv:2508.05062 (v1), https://arxiv.org/abs/2508.05062v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05062.MarkovRefinement
public import Papers.arxiv_2508_05062.ReachAvoid
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# 4D Dubins Vehicle Models and End-to-End PASR Reach-Avoid Synthesis

This module formalizes the 4D Dubins vehicle continuous MDP, uncertain-parameter RMDP, and
finite-abstraction PASR reach-avoid policy synthesis from Sections II, III, and V of Thom Badings
and Alessandro Abate, *Probabilistic Alternating Simulations for Policy Synthesis in Uncertain
Stochastic Dynamical Systems* (`arXiv:2508.05062v1`), proved under standard Lean axioms:

1. **4D Dubins vehicle continuous MDP (`example`, `eq:Dubins`)**: `DubinsState`, `DubinsAction`,
   `DubinsBoundedAction`, `dubinsNextState`, `dubinsKernel`, `dubinsBoundedKernel`, `dubinsMDP`,
   `dubinsBoundedMDP`, and `dubinsNominalMDP` with Gaussian steering noise
   $w_k \sim \mathcal{N}(0, 0.1)$ and Section V parameter values $\delta = 0.5$,
   $\alpha^\star = \beta^\star = 0.85$.
2. **Uncertain-parameter Dubins vehicle RMDP (`example2`, `example3`, Section V)**:
   `DubinsDisturb`, `dubinsRMDPKernel`, `dubinsBoundedRMDPKernel`, `dubinsRMDP`,
   `dubinsBoundedRMDP`, `dubinsNominalRMDP`, `dubinsBoundedNominalRMDP`, non-uniqueness of the
   transition distribution across parameter intervals (`dubinsRMDPKernel_ne_of_steering_ne`), and
   PASR equivalence with the MDP when intervals collapse (`dubinsRMDP_singleton_pasr`).
3. **End-to-end Section V finite-abstraction PASR reach-avoid synthesis
   (`dubinsConcreteSynthRMDP`, `dubinsBoundedConcreteSynthRMDP`, `dubinsAbstractSynthRMDP`,
   `dubinsNominalRMDP_finite_pasr`, `dubinsBoundedNominalRMDP_finite_pasr`,
   `dubinsAbstractSynthRMDP_nontrivial_disturb`, `dubinsNominalRMDP_reachAvoid_synthesis`,
   `dubinsBoundedNominalRMDP_reachAvoid_synthesis`)**:
   instantiates `pasr_reachAvoid_refinement_markov` on both the full-action and compact
   bounded-action (`DubinsBoundedAction` $= [-0.5\pi, 0.5\pi] \times [-5, 5]$) 4D continuous-state,
   continuous-action, uncertain-parameter ($[\underline{\alpha}, \overline{\alpha}] \times
   [\underline{\beta}, \overline{\beta}] = [0.8, 0.9]^2$) Gaussian-noise Dubins RMDPs via a
   3-state finite IMDP/RMDP abstraction on `Fin 3`, synthesizing a bounded concrete policy that
   achieves worst-case reach-avoid satisfaction probability `1` across all concrete Markov
   adversaries.

See `Papers/arxiv_2508_05062/Counterexamples.lean` for genuine-carrier counterexamples to the
unrepaired statements documented in `Papers/arxiv_2508_05062/README.md` (`## Formalization Notes`).

## Main declarations

- `Papers.arxiv_2508_05062.DubinsState`, `Papers.arxiv_2508_05062.DubinsAction`,
  `Papers.arxiv_2508_05062.DubinsBoundedAction`, `Papers.arxiv_2508_05062.DubinsDisturb`,
  `Papers.arxiv_2508_05062.dubinsNextState`, `Papers.arxiv_2508_05062.dubinsKernel`,
  `Papers.arxiv_2508_05062.dubinsBoundedKernel`, `Papers.arxiv_2508_05062.dubinsMDP`,
  `Papers.arxiv_2508_05062.dubinsBoundedMDP`, `Papers.arxiv_2508_05062.dubinsRMDPKernel`,
  `Papers.arxiv_2508_05062.dubinsBoundedRMDPKernel`, `Papers.arxiv_2508_05062.dubinsRMDP`,
  `Papers.arxiv_2508_05062.dubinsBoundedRMDP`, `Papers.arxiv_2508_05062.dubinsNominalRMDP`,
  `Papers.arxiv_2508_05062.dubinsBoundedNominalRMDP`:
  4D Dubins vehicle stochastic dynamics, MDPs, and uncertain-parameter RMDPs (both on
  $\mathbb{R}^2$ and on the compact control box $[-0.5\pi, 0.5\pi] \times [-5, 5]$).
- `Papers.arxiv_2508_05062.dubinsRMDPKernel_ne_of_steering_ne`,
  `Papers.arxiv_2508_05062.dubinsRMDP_nontrivial_kernel_set`,
  `Papers.arxiv_2508_05062.dubinsRMDP_singleton_pasr`: parameter-uncertainty kernel separation
  and degenerate-interval PASR reduction.
- `Papers.arxiv_2508_05062.dubinsFig3GoalSet`, `Papers.arxiv_2508_05062.dubinsFig3UnsafeSet`:
  Section V Figure 3 planar goal region $[6, 9] \times [6, 9]$ and planar boundary/obstacle
  unsafe region.
- `Papers.arxiv_2508_05062.dubinsConcreteSynthRMDP`,
  `Papers.arxiv_2508_05062.dubinsBoundedConcreteSynthRMDP`,
  `Papers.arxiv_2508_05062.dubinsAbstractSynthRMDP`,
  `Papers.arxiv_2508_05062.dubinsNominalRMDP_finite_pasr`,
  `Papers.arxiv_2508_05062.dubinsBoundedNominalRMDP_finite_pasr`,
  `Papers.arxiv_2508_05062.dubinsAbstractSynthRMDP_nontrivial_disturb`,
  `Papers.arxiv_2508_05062.dubinsNominalRMDP_reachAvoid_synthesis`,
  `Papers.arxiv_2508_05062.dubinsBoundedNominalRMDP_reachAvoid_synthesis`: Section V 4D Dubins
  finite-abstraction PASR and end-to-end reach-avoid policy synthesis.

## Source correspondence

- `main_CDC.tex` (`arXiv:2508.05062v1`):
  - Example `\label{example}` and dynamics `\label{eq:Dubins}` (`lines 128–145`):
    `DubinsState`, `DubinsAction`, `dubinsNextState`, `dubinsKernel`, `dubinsMDP`.
  - Examples `\label{example2}` and `\label{example3}` (`lines 247–276`):
    `DubinsDisturb`, `dubinsRMDPKernel`, `dubinsRMDP`, `dubinsRMDPKernel_ne_of_steering_ne`,
    `dubinsRMDP_nontrivial_kernel_set`.
  - Section V numerical experiment and finite-abstraction synthesis (`lines 514–566`, Figure 3):
    `dubinsBoundedActionSet`, `DubinsBoundedAction`, `dubinsBoundedSpeedSet`,
    `dubinsFig3GoalSet`, `dubinsFig3UnsafeSet`, `dubinsNoiseVar`, `dubinsNominalMDP`,
    `dubinsBoundedKernel`, `dubinsBoundedMDP`, `dubinsBoundedRMDPKernel`, `dubinsBoundedRMDP`,
    `dubinsNominalRMDP`, `dubinsBoundedNominalRMDP`, `dubinsConcreteSynthRMDP`,
    `dubinsBoundedConcreteSynthRMDP`, `dubinsAbstractSynthRMDP`,
    `dubinsNominalRMDP_finite_pasr`, `dubinsBoundedNominalRMDP_finite_pasr`,
    `dubinsNominalRMDP_reachAvoid_synthesis`, `dubinsBoundedNominalRMDP_reachAvoid_synthesis`.
-/

@[expose] public section

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_05062

/-! ### Part 1: 4D Dubins Vehicle Continuous MDP and Uncertain-Parameter RMDP -/

section DubinsVehicleModel

/-- 4D state space $[x_k, y_k, \theta_k, V_k] \in \mathbb{R}^4$ of the Dubins vehicle (`example`,
`eq:Dubins`), a Polish Borel space. -/
abbrev DubinsState := Fin 4 → ℝ

/-- 2D control input space $[u_k, u'_k] \in \mathbb{R}^2$ of steering rate $u_k$ and linear
acceleration $u'_k$ (`example`, `eq:Dubins`). -/
abbrev DubinsAction := ℝ × ℝ

/-- Bounded control box $[-0.5\pi, 0.5\pi] \times [-5, 5]$ from Section V (`line 525`). -/
noncomputable def dubinsBoundedActionSet : Set DubinsAction :=
  Set.Icc (-(0.5 * Real.pi)) (0.5 * Real.pi) ×ˢ Set.Icc (-5 : ℝ) 5

/-- Compact Polish Borel subtype of bounded Dubins vehicle controls (`line 525`). -/
abbrev DubinsBoundedAction := ↥dubinsBoundedActionSet

theorem isClosed_dubinsBoundedActionSet : IsClosed dubinsBoundedActionSet :=
  isClosed_Icc.prod isClosed_Icc

theorem nonempty_dubinsBoundedAction : Nonempty DubinsBoundedAction :=
  ⟨⟨(0, 0),
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ⟨by norm_num, by norm_num⟩⟩⟩⟩

/-- Safe speed strip $V_k \in [-3, 3]$ in $\mathbb{R}^4$ from Section V (`line 525`). -/
def dubinsBoundedSpeedSet : Set DubinsState :=
  {s | s 3 ∈ Set.Icc (-3 : ℝ) 3}

theorem isClosed_dubinsBoundedSpeedSet : IsClosed dubinsBoundedSpeedSet :=
  isClosed_Icc.preimage (continuous_apply 3)

theorem measurableSet_dubinsBoundedSpeedSet : MeasurableSet dubinsBoundedSpeedSet :=
  isClosed_dubinsBoundedSpeedSet.measurableSet

/-- Polish Borel disturbance space $\mathbb{V} = [\underline{\alpha}, \overline{\alpha}] \times
[\underline{\beta}, \overline{\beta}]$ of uncertain steering and drag parameters (`example3`,
`line 275`). -/
abbrev DubinsDisturb (α_min α_max β_min β_max : ℝ) :=
  ↥(Set.Icc α_min α_max) × ↥(Set.Icc β_min β_max)

theorem nonempty_dubinsDisturb {α_min α_max β_min β_max : ℝ} (hα : α_min ≤ α_max)
    (hβ : β_min ≤ β_max) :
    Nonempty (DubinsDisturb α_min α_max β_min β_max) :=
  ⟨(⟨α_min, Set.left_mem_Icc.mpr hα⟩, ⟨β_min, Set.left_mem_Icc.mpr hβ⟩)⟩

/-- One-step discrete-time dynamics of the 4D Dubins vehicle (`eq:Dubins`, `lines 132–141`):
$[x_{k+1}, y_{k+1}, \theta_{k+1}, V_{k+1}]^\top =
[x_k + \delta V_k \cos\theta_k, y_k + \delta V_k \sin\theta_k,
\theta_k + \delta(\alpha u_k + w_k), \beta V_k + \delta u'_k]^\top$. -/
noncomputable def dubinsNextState (δ α β : ℝ) (s : DubinsState) (u : DubinsAction) (w : ℝ) :
    DubinsState :=
  ![s 0 + δ * (s 3 * Real.cos (s 2)),
    s 1 + δ * (s 3 * Real.sin (s 2)),
    s 2 + δ * (α * u.1 + w),
    β * s 3 + δ * u.2]

@[simp]
theorem dubinsNextState_zero (δ α β : ℝ) (s : DubinsState) (u : DubinsAction) (w : ℝ) :
    dubinsNextState δ α β s u w 0 = s 0 + δ * (s 3 * Real.cos (s 2)) :=
  rfl

@[simp]
theorem dubinsNextState_one (δ α β : ℝ) (s : DubinsState) (u : DubinsAction) (w : ℝ) :
    dubinsNextState δ α β s u w 1 = s 1 + δ * (s 3 * Real.sin (s 2)) :=
  rfl

@[simp]
theorem dubinsNextState_two (δ α β : ℝ) (s : DubinsState) (u : DubinsAction) (w : ℝ) :
    dubinsNextState δ α β s u w 2 = s 2 + δ * (α * u.1 + w) :=
  rfl

@[simp]
theorem dubinsNextState_three (δ α β : ℝ) (s : DubinsState) (u : DubinsAction) (w : ℝ) :
    dubinsNextState δ α β s u w 3 = β * s 3 + δ * u.2 :=
  rfl

/-- Joint continuity of `dubinsNextState` in parameters, state, control input, and noise. -/
theorem continuous_dubinsNextState :
    Continuous (fun q : (((ℝ × ℝ × ℝ) × DubinsState) × DubinsAction) × ℝ ↦
      dubinsNextState q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2 q.1.2 q.2) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact ((continuous_apply 0).comp continuous_fst.fst.snd).add
      (continuous_fst.fst.fst.fst.mul
        (((continuous_apply 3).comp continuous_fst.fst.snd).mul
          (Real.continuous_cos.comp ((continuous_apply 2).comp continuous_fst.fst.snd))))
  · exact ((continuous_apply 1).comp continuous_fst.fst.snd).add
      (continuous_fst.fst.fst.fst.mul
        (((continuous_apply 3).comp continuous_fst.fst.snd).mul
          (Real.continuous_sin.comp ((continuous_apply 2).comp continuous_fst.fst.snd))))
  · exact ((continuous_apply 2).comp continuous_fst.fst.snd).add
      (continuous_fst.fst.fst.fst.mul
        ((continuous_fst.fst.fst.snd.fst.mul continuous_fst.snd.fst).add continuous_snd))
  · exact (continuous_fst.fst.fst.snd.snd.mul
        (((continuous_apply 3 : Continuous fun s : DubinsState ↦ s 3)).comp
          continuous_fst.fst.snd)).add
      (continuous_fst.fst.fst.fst.mul continuous_fst.snd.snd)

/-- Joint Borel measurability of `dubinsNextState` in `(w, (s, u))`. -/
theorem measurable_dubinsNextState (δ α β : ℝ) :
    Measurable (fun q : ℝ × (DubinsState × DubinsAction) ↦
      dubinsNextState δ α β q.2.1 q.2.2 q.1) := by
  have hcont : Continuous (fun q : ℝ × (DubinsState × DubinsAction) ↦
      dubinsNextState δ α β q.2.1 q.2.2 q.1) :=
    continuous_dubinsNextState.comp
      ((((continuous_const.prodMk (continuous_const.prodMk continuous_const)).prodMk
        continuous_snd.fst).prodMk continuous_snd.snd).prodMk continuous_fst)
  exact hcont.measurable

private lemma map_prod_dirac_swap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : Measure β) (a : α)
    {f : β × α → γ} (hf : Measurable f) :
    (ν.prod (Measure.dirac a)).map f = ν.map (fun b ↦ f (b, a)) := by
  have hf_right : Measurable (fun b : β ↦ f (b, a)) := hf.comp measurable_prodMk_right
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hf hs, Measure.map_apply hf_right hs, Measure.prod_apply (hf hs),
    ← lintegral_indicator_one (hf_right hs)]
  refine lintegral_congr fun b ↦ ?_
  have hslice : MeasurableSet (Prod.mk b ⁻¹' (f ⁻¹' s)) := measurable_prodMk_left (hf hs)
  rw [Measure.dirac_apply' a hslice]
  by_cases hb : f (b, a) ∈ s
  · have hmem : a ∈ Prod.mk b ⁻¹' (f ⁻¹' s) := hb
    have hb' : b ∈ (fun b : β ↦ f (b, a)) ⁻¹' s := hb
    simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hb']
  · have hmem : a ∉ Prod.mk b ⁻¹' (f ⁻¹' s) := hb
    have hb' : b ∉ (fun b : β ↦ f (b, a)) ⁻¹' s := hb
    simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hb']

/-- Stochastic transition kernel $\mathbb{T}(\cdot \mid s, u)$ of the 4D Dubins vehicle MDP
(`example`, `eq:Dubins`), pushing $w_k \sim \mathcal{N}(0, \sigma^2)$ forward through
`dubinsNextState δ α β s u`. -/
noncomputable def dubinsKernel (δ α β : ℝ) (σSq : ℝ≥0) :
    Kernel (DubinsState × DubinsAction) DubinsState :=
  ((Kernel.const (DubinsState × DubinsAction) (ProbabilityTheory.gaussianReal 0 σSq)) ×ₖ
      Kernel.id).map
    (fun q : ℝ × (DubinsState × DubinsAction) ↦ dubinsNextState δ α β q.2.1 q.2.2 q.1)

instance instIsMarkovKernelDubinsKernel (δ α β : ℝ) (σSq : ℝ≥0) :
    IsMarkovKernel (dubinsKernel δ α β σSq) := by
  dsimp only [dubinsKernel]
  exact Kernel.IsMarkovKernel.map _ (measurable_dubinsNextState δ α β)

/-- Evaluation of `dubinsKernel` as the pushforward of $\mathcal{N}(0, \sigma^2)$ along
`w ↦ dubinsNextState δ α β s u w`. -/
theorem dubinsKernel_apply (δ α β : ℝ) (σSq : ℝ≥0) (s : DubinsState) (u : DubinsAction) :
    dubinsKernel δ α β σSq (s, u) =
      (ProbabilityTheory.gaussianReal 0 σSq).map (dubinsNextState δ α β s u) := by
  dsimp only [dubinsKernel]
  rw [Kernel.map_apply _ (measurable_dubinsNextState δ α β), Kernel.prod_apply,
    Kernel.const_apply, Kernel.id_apply]
  exact map_prod_dirac_swap (ProbabilityTheory.gaussianReal 0 σSq) (s, u)
    (measurable_dubinsNextState δ α β)

/-- Exact Gaussian marginal of the next heading $\theta_{k+1} \sim
\mathcal{N}(\theta_k + \delta \alpha u_k, \delta^2 \sigma^2)$ under `dubinsKernel`. -/
theorem dubinsKernel_map_heading (δ α β : ℝ) (σSq : ℝ≥0) (s : DubinsState) (u : DubinsAction) :
    (dubinsKernel δ α β σSq (s, u)).map (fun s' : DubinsState ↦ s' 2) =
      ProbabilityTheory.gaussianReal (s 2 + δ * α * u.1) (⟨δ ^ 2, sq_nonneg δ⟩ * σSq) := by
  have hproj2 : Measurable (fun s' : DubinsState ↦ s' 2) := measurable_pi_apply 2
  have hnext : Measurable (dubinsNextState δ α β s u) :=
    (measurable_dubinsNextState δ α β).comp (measurable_prodMk_right (y := (s, u)))
  rw [dubinsKernel_apply, Measure.map_map hproj2 hnext]
  have hcomp : ((fun s' : DubinsState ↦ s' 2) ∘ dubinsNextState δ α β s u) =
      (fun y : ℝ ↦ (s 2 + δ * α * u.1) + y) ∘ (fun w : ℝ ↦ δ * w) := by
    funext w
    simp only [Function.comp_apply, dubinsNextState_two]
    ring
  rw [hcomp, ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
    ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_map_const_add, mul_zero, zero_add]
  rfl

/-- The 4D Dubins vehicle continuous MDP (`example`, `lines 128–145`). -/
noncomputable def dubinsMDP (δ α β : ℝ) (σSq : ℝ≥0) (init : ProbabilityMeasure DubinsState)
    {L : Type*} (label : DubinsState → Set L) :
    MDP DubinsState DubinsAction L where
  initState := init
  kernel := dubinsKernel δ α β σSq
  label := label

@[simp]
theorem dubinsMDP_initState (δ α β : ℝ) (σSq : ℝ≥0) (init : ProbabilityMeasure DubinsState)
    {L : Type*} (label : DubinsState → Set L) :
    (dubinsMDP δ α β σSq init label).initState = init :=
  rfl

@[simp]
theorem dubinsMDP_kernel (δ α β : ℝ) (σSq : ℝ≥0) (init : ProbabilityMeasure DubinsState)
    {L : Type*} (label : DubinsState → Set L) :
    (dubinsMDP δ α β σSq init label).kernel = dubinsKernel δ α β σSq :=
  rfl

@[simp]
theorem dubinsMDP_label (δ α β : ℝ) (σSq : ℝ≥0) (init : ProbabilityMeasure DubinsState)
    {L : Type*} (label : DubinsState → Set L) :
    (dubinsMDP δ α β σSq init label).label = label :=
  rfl

instance instIsMarkovKernelDubinsMDP (δ α β : ℝ) (σSq : ℝ≥0) (init : ProbabilityMeasure DubinsState)
    {L : Type*} (label : DubinsState → Set L) :
    IsMarkovKernel (dubinsMDP δ α β σSq init label).kernel :=
  instIsMarkovKernelDubinsKernel δ α β σSq

/-- Gaussian steering-noise variance $\sigma^2 = 0.1$ from `example` (`line 143`). -/
noncomputable def dubinsNoiseVar : ℝ≥0 :=
  ⟨(1 : ℝ) / 10, by norm_num⟩

/-- Nominal 4D Dubins vehicle MDP from Section V (`lines 522–523`) with $\delta = 0.5$,
$\alpha^\star = 0.85$, $\beta^\star = 0.85$, and $w_k \sim \mathcal{N}(0, 0.1)$. -/
noncomputable def dubinsNominalMDP (init : ProbabilityMeasure DubinsState) {L : Type*}
    (label : DubinsState → Set L) :
    MDP DubinsState DubinsAction L :=
  dubinsMDP (1 / 2) (17 / 20) (17 / 20) dubinsNoiseVar init label

/-- Joint Borel measurability of the uncertain-parameter Dubins dynamics in `(w, ((s, u), v))`. -/
theorem measurable_dubinsRMDPNextState (δ α_min α_max β_min β_max : ℝ) :
    Measurable (fun q : ℝ × ((DubinsState × DubinsAction) ×
        DubinsDisturb α_min α_max β_min β_max) ↦
      dubinsNextState δ q.2.2.1.1 q.2.2.2.1 q.2.1.1 q.2.1.2 q.1) := by
  have hcont : Continuous (fun q : ℝ × ((DubinsState × DubinsAction) ×
        DubinsDisturb α_min α_max β_min β_max) ↦
      dubinsNextState δ q.2.2.1.1 q.2.2.2.1 q.2.1.1 q.2.1.2 q.1) :=
    continuous_dubinsNextState.comp
      ((((continuous_const.prodMk
          ((continuous_subtype_val.comp continuous_snd.snd.fst).prodMk
            (continuous_subtype_val.comp continuous_snd.snd.snd))).prodMk
        continuous_snd.fst.fst).prodMk continuous_snd.fst.snd).prodMk continuous_fst)
  exact hcont.measurable

/-- Stochastic transition kernel $\mathbb{T}^R(\cdot \mid s, u, v)$ of the uncertain-parameter 4D
Dubins vehicle RMDP (`example2`, `example3`, `lines 247–276`). -/
noncomputable def dubinsRMDPKernel (δ : ℝ) (σSq : ℝ≥0) (α_min α_max β_min β_max : ℝ) :
    Kernel ((DubinsState × DubinsAction) × DubinsDisturb α_min α_max β_min β_max) DubinsState :=
  ((Kernel.const ((DubinsState × DubinsAction) × DubinsDisturb α_min α_max β_min β_max)
        (ProbabilityTheory.gaussianReal 0 σSq)) ×ₖ Kernel.id).map
    (fun q : ℝ × ((DubinsState × DubinsAction) × DubinsDisturb α_min α_max β_min β_max) ↦
      dubinsNextState δ q.2.2.1.1 q.2.2.2.1 q.2.1.1 q.2.1.2 q.1)

instance instIsMarkovKernelDubinsRMDPKernel (δ : ℝ) (σSq : ℝ≥0)
    (α_min α_max β_min β_max : ℝ) :
    IsMarkovKernel (dubinsRMDPKernel δ σSq α_min α_max β_min β_max) := by
  dsimp only [dubinsRMDPKernel]
  exact Kernel.IsMarkovKernel.map _ (measurable_dubinsRMDPNextState δ α_min α_max β_min β_max)

/-- Evaluation of `dubinsRMDPKernel` at `((s, u), v)` equals
`dubinsKernel δ v.1.1 v.2.1 σSq (s, u)`. -/
theorem dubinsRMDPKernel_apply (δ : ℝ) (σSq : ℝ≥0) (α_min α_max β_min β_max : ℝ)
    (s : DubinsState) (u : DubinsAction) (v : DubinsDisturb α_min α_max β_min β_max) :
    dubinsRMDPKernel δ σSq α_min α_max β_min β_max ((s, u), v) =
      dubinsKernel δ v.1.1 v.2.1 σSq (s, u) := by
  dsimp only [dubinsRMDPKernel]
  rw [Kernel.map_apply _ (measurable_dubinsRMDPNextState δ α_min α_max β_min β_max),
    Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply, dubinsKernel_apply]
  exact map_prod_dirac_swap (ProbabilityTheory.gaussianReal 0 σSq) ((s, u), v)
    (measurable_dubinsRMDPNextState δ α_min α_max β_min β_max)

/-- The uncertain-parameter 4D Dubins vehicle RMDP (`example3`, `lines 272–276`). -/
noncomputable def dubinsRMDP (δ : ℝ) (σSq : ℝ≥0) (α_min α_max β_min β_max : ℝ)
    (init : ProbabilityMeasure DubinsState) {L : Type*} (label : DubinsState → Set L) :
    RMDP DubinsState DubinsAction (DubinsDisturb α_min α_max β_min β_max) L where
  initState := init
  kernel := dubinsRMDPKernel δ σSq α_min α_max β_min β_max
  label := label

@[simp]
theorem dubinsRMDP_initState (δ : ℝ) (σSq : ℝ≥0) (α_min α_max β_min β_max : ℝ)
    (init : ProbabilityMeasure DubinsState) {L : Type*} (label : DubinsState → Set L) :
    (dubinsRMDP δ σSq α_min α_max β_min β_max init label).initState = init :=
  rfl

@[simp]
theorem dubinsRMDP_kernel (δ : ℝ) (σSq : ℝ≥0) (α_min α_max β_min β_max : ℝ)
    (init : ProbabilityMeasure DubinsState) {L : Type*} (label : DubinsState → Set L) :
    (dubinsRMDP δ σSq α_min α_max β_min β_max init label).kernel =
      dubinsRMDPKernel δ σSq α_min α_max β_min β_max :=
  rfl

@[simp]
theorem dubinsRMDP_label (δ : ℝ) (σSq : ℝ≥0) (α_min α_max β_min β_max : ℝ)
    (init : ProbabilityMeasure DubinsState) {L : Type*} (label : DubinsState → Set L) :
    (dubinsRMDP δ σSq α_min α_max β_min β_max init label).label = label :=
  rfl

instance instIsMarkovKernelDubinsRMDP (δ : ℝ) (σSq : ℝ≥0) (α_min α_max β_min β_max : ℝ)
    (init : ProbabilityMeasure DubinsState) {L : Type*} (label : DubinsState → Set L) :
    IsMarkovKernel (dubinsRMDP δ σSq α_min α_max β_min β_max init label).kernel :=
  instIsMarkovKernelDubinsRMDPKernel δ σSq α_min α_max β_min β_max

/-- Uncertain-parameter 4D Dubins vehicle RMDP from Section V Case 2 (`line 555`) with
$\delta = 0.5$, $\alpha \in [0.8, 0.9]$, $\beta \in [0.8, 0.9]$, and
$w_k \sim \mathcal{N}(0, 0.1)$. -/
noncomputable def dubinsNominalRMDP (init : ProbabilityMeasure DubinsState) {L : Type*}
    (label : DubinsState → Set L) :
    RMDP DubinsState DubinsAction (DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10)) L :=
  dubinsRMDP (1 / 2) dubinsNoiseVar (4 / 5) (9 / 10) (4 / 5) (9 / 10) init label

/-- **Formalization of `example2` (`lines 247–252`)**: whenever $\delta \neq 0$, $u_k \neq 0$, and
two disturbances $v_1, v_2$ have distinct steering sensitivities $\alpha_1 \neq \alpha_2$, they
induce strictly distinct transition probability measures on $\mathbb{R}^4$. -/
theorem dubinsRMDPKernel_ne_of_steering_ne {δ : ℝ} (hδ : δ ≠ 0) (σSq : ℝ≥0)
    {α_min α_max β_min β_max : ℝ} (s : DubinsState) {u : DubinsAction} (hu : u.1 ≠ 0)
    {v₁ v₂ : DubinsDisturb α_min α_max β_min β_max} (hα : v₁.1.1 ≠ v₂.1.1) :
    dubinsRMDPKernel δ σSq α_min α_max β_min β_max ((s, u), v₁) ≠
      dubinsRMDPKernel δ σSq α_min α_max β_min β_max ((s, u), v₂) := by
  intro heq
  have hhead := congrArg (Measure.map (fun s' : DubinsState ↦ s' 2)) heq
  rw [dubinsRMDPKernel_apply, dubinsRMDPKernel_apply,
    dubinsKernel_map_heading, dubinsKernel_map_heading,
    ProbabilityTheory.gaussianReal_ext_iff] at hhead
  have hmean : δ * v₁.1.1 * u.1 = δ * v₂.1.1 * u.1 := add_left_cancel hhead.1
  have hmul : v₁.1.1 * u.1 = v₂.1.1 * u.1 :=
    mul_left_cancel₀ hδ (by linarith [mul_assoc δ v₁.1.1 u.1, mul_assoc δ v₂.1.1 u.1])
  exact hα (mul_right_cancel₀ hu hmul)

/-- Existence of distinct transition kernels whenever $\underline{\alpha} < \overline{\alpha}$
and $\underline{\beta} \le \overline{\beta}$ (`example2`). -/
theorem dubinsRMDP_nontrivial_kernel_set {δ : ℝ} (hδ : δ ≠ 0) (σSq : ℝ≥0)
    {α_min α_max β_min β_max : ℝ} (hα : α_min < α_max) (hβ : β_min ≤ β_max)
    (s : DubinsState) {u : DubinsAction} (hu : u.1 ≠ 0) :
    ∃ v₁ v₂ : DubinsDisturb α_min α_max β_min β_max,
      dubinsRMDPKernel δ σSq α_min α_max β_min β_max ((s, u), v₁) ≠
        dubinsRMDPKernel δ σSq α_min α_max β_min β_max ((s, u), v₂) := by
  let v₁ : DubinsDisturb α_min α_max β_min β_max :=
    (⟨α_min, Set.left_mem_Icc.mpr (le_of_lt hα)⟩, ⟨β_min, Set.left_mem_Icc.mpr hβ⟩)
  let v₂ : DubinsDisturb α_min α_max β_min β_max :=
    (⟨α_max, Set.right_mem_Icc.mpr (le_of_lt hα)⟩, ⟨β_min, Set.left_mem_Icc.mpr hβ⟩)
  exact ⟨v₁, v₂, dubinsRMDPKernel_ne_of_steering_ne hδ σSq s hu (ne_of_lt hα)⟩

/-- When the parameter intervals collapse to singletons $[\alpha, \alpha] \times [\beta, \beta]$,
`dubinsRMDP` is PASR-equivalent to `(dubinsMDP δ α β σSq init label).toRMDP` (`line 287`). -/
theorem dubinsRMDP_singleton_pasr (δ α β : ℝ) (σSq : ℝ≥0) (init : ProbabilityMeasure DubinsState)
    {L : Type*} (label : DubinsState → Set L) :
    IsPASR (dubinsRMDP δ σSq α α β β init label)
      (dubinsMDP δ α β σSq init label).toRMDP {p : DubinsState × DubinsState | p.1 = p.2} := by
  let R : Set (DubinsState × DubinsState) := {p | p.1 = p.2}
  have hsingle : IsSingleValuedRel R := fun s ↦ ⟨s, rfl, fun _ ht ↦ ht.symm⟩
  have hdiag : ∀ μ : Measure DubinsState, IsProbabilityMeasure μ → LiftedRel R μ μ :=
    fun μ hμ ↦ @liftedRel_of_map_eq _ _ _ _ R μ hμ id measurable_id μ (Measure.map_id)
      (fun _ ↦ rfl)
  refine ⟨hsingle, hdiag init.1 init.2, ?_, fun _ _ hst ↦ congrArg label hst⟩
  intro s₁ s₂ hst u₂
  dsimp only [R, mem_ofPred_eq] at hst
  subst hst
  refine ⟨u₂, fun v₁ ↦ ⟨PUnit.unit, ?_⟩⟩
  have hv₁_eq : v₁.1.1 = α := le_antisymm v₁.1.2.2 v₁.1.2.1
  have hv₂_eq : v₁.2.1 = β := le_antisymm v₁.2.2.2 v₁.2.2.1
  rw [MDP.toRMDP_kernel]
  simp only [dubinsRMDP_kernel, dubinsMDP_kernel, Kernel.comap_apply, dubinsRMDPKernel_apply,
    hv₁_eq, hv₂_eq]
  exact hdiag _ inferInstance

/-- Reach-avoid labelling function $h : \mathbb{R}^4 \to 2^{\mathrm{Bool}}$ (`lines 490–495`)
encoding goal states $X_G$ (`true ∈ h(s)`) and unsafe states $X_U$ (`false ∈ h(s)`). -/
noncomputable def dubinsReachAvoidLabel (X_G X_U : Set DubinsState) (s : DubinsState) : Set Bool :=
  by
    classical
    exact (if s ∈ X_G then {true} else ∅) ∪ (if s ∈ X_U then {false} else ∅)

theorem measurable_dubinsReachAvoidLabel {X_G X_U : Set DubinsState} (hG : MeasurableSet X_G)
    (hU : MeasurableSet X_U) :
    Measurable (dubinsReachAvoidLabel X_G X_U) := by
  classical
  have h1 : Measurable (fun s : DubinsState ↦ if s ∈ X_G then ({true} : Set Bool) else ∅) :=
    Measurable.ite hG measurable_const measurable_const
  have h2 : Measurable (fun s : DubinsState ↦ if s ∈ X_U then ({false} : Set Bool) else ∅) :=
    Measurable.ite hU measurable_const measurable_const
  exact h1.union h2

/-- Stochastic transition kernel of the 4D Dubins vehicle MDP restricted to the compact
control box `DubinsBoundedAction` $= [-0.5\pi, 0.5\pi] \times [-5, 5]$ (`lines 144, 525`). -/
noncomputable def dubinsBoundedKernel (δ α β : ℝ) (σSq : ℝ≥0) :
    Kernel (DubinsState × DubinsBoundedAction) DubinsState :=
  (dubinsKernel δ α β σSq).comap (fun p : DubinsState × DubinsBoundedAction ↦ (p.1, p.2.1))
    (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))

instance instIsMarkovKernelDubinsBoundedKernel (δ α β : ℝ) (σSq : ℝ≥0) :
    IsMarkovKernel (dubinsBoundedKernel δ α β σSq) := by
  dsimp only [dubinsBoundedKernel]
  infer_instance

@[simp]
theorem dubinsBoundedKernel_apply (δ α β : ℝ) (σSq : ℝ≥0) (s : DubinsState)
    (u : DubinsBoundedAction) :
    dubinsBoundedKernel δ α β σSq (s, u) = dubinsKernel δ α β σSq (s, u.1) :=
  Kernel.comap_apply _ _ (s, u)

/-- The 4D Dubins vehicle continuous MDP with compact bounded control space
`DubinsBoundedAction` (`lines 144, 525`). -/
noncomputable def dubinsBoundedMDP (δ α β : ℝ) (σSq : ℝ≥0)
    (init : ProbabilityMeasure DubinsState) {L : Type*} (label : DubinsState → Set L) :
    MDP DubinsState DubinsBoundedAction L where
  initState := init
  kernel := dubinsBoundedKernel δ α β σSq
  label := label

@[simp]
theorem dubinsBoundedMDP_initState (δ α β : ℝ) (σSq : ℝ≥0)
    (init : ProbabilityMeasure DubinsState) {L : Type*} (label : DubinsState → Set L) :
    (dubinsBoundedMDP δ α β σSq init label).initState = init :=
  rfl

@[simp]
theorem dubinsBoundedMDP_kernel (δ α β : ℝ) (σSq : ℝ≥0)
    (init : ProbabilityMeasure DubinsState) {L : Type*} (label : DubinsState → Set L) :
    (dubinsBoundedMDP δ α β σSq init label).kernel = dubinsBoundedKernel δ α β σSq :=
  rfl

@[simp]
theorem dubinsBoundedMDP_label (δ α β : ℝ) (σSq : ℝ≥0)
    (init : ProbabilityMeasure DubinsState) {L : Type*} (label : DubinsState → Set L) :
    (dubinsBoundedMDP δ α β σSq init label).label = label :=
  rfl

instance instIsMarkovKernelDubinsBoundedMDP (δ α β : ℝ) (σSq : ℝ≥0)
    (init : ProbabilityMeasure DubinsState) {L : Type*} (label : DubinsState → Set L) :
    IsMarkovKernel (dubinsBoundedMDP δ α β σSq init label).kernel :=
  instIsMarkovKernelDubinsBoundedKernel δ α β σSq

/-- Stochastic transition kernel of the uncertain-parameter 4D Dubins vehicle RMDP restricted to
the compact control box `DubinsBoundedAction` (`lines 144, 272–276, 525`). -/
noncomputable def dubinsBoundedRMDPKernel (δ : ℝ) (σSq : ℝ≥0) (α_min α_max β_min β_max : ℝ) :
    Kernel ((DubinsState × DubinsBoundedAction) × DubinsDisturb α_min α_max β_min β_max)
      DubinsState :=
  (dubinsRMDPKernel δ σSq α_min α_max β_min β_max).comap
    (fun q : (DubinsState × DubinsBoundedAction) × DubinsDisturb α_min α_max β_min β_max ↦
      ((q.1.1, q.1.2.1), q.2))
    (((measurable_fst.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))).prodMk
      measurable_snd)

instance instIsMarkovKernelDubinsBoundedRMDPKernel (δ : ℝ) (σSq : ℝ≥0)
    (α_min α_max β_min β_max : ℝ) :
    IsMarkovKernel (dubinsBoundedRMDPKernel δ σSq α_min α_max β_min β_max) := by
  dsimp only [dubinsBoundedRMDPKernel]
  infer_instance

@[simp]
theorem dubinsBoundedRMDPKernel_apply (δ : ℝ) (σSq : ℝ≥0) (α_min α_max β_min β_max : ℝ)
    (s : DubinsState) (u : DubinsBoundedAction)
    (v : DubinsDisturb α_min α_max β_min β_max) :
    dubinsBoundedRMDPKernel δ σSq α_min α_max β_min β_max ((s, u), v) =
      dubinsRMDPKernel δ σSq α_min α_max β_min β_max ((s, u.1), v) :=
  Kernel.comap_apply _ _ ((s, u), v)

/-- The uncertain-parameter 4D Dubins vehicle RMDP with compact bounded control space
`DubinsBoundedAction` (`lines 144, 272–276, 525`). -/
noncomputable def dubinsBoundedRMDP (δ : ℝ) (σSq : ℝ≥0) (α_min α_max β_min β_max : ℝ)
    (init : ProbabilityMeasure DubinsState) {L : Type*} (label : DubinsState → Set L) :
    RMDP DubinsState DubinsBoundedAction (DubinsDisturb α_min α_max β_min β_max) L where
  initState := init
  kernel := dubinsBoundedRMDPKernel δ σSq α_min α_max β_min β_max
  label := label

@[simp]
theorem dubinsBoundedRMDP_initState (δ : ℝ) (σSq : ℝ≥0) (α_min α_max β_min β_max : ℝ)
    (init : ProbabilityMeasure DubinsState) {L : Type*} (label : DubinsState → Set L) :
    (dubinsBoundedRMDP δ σSq α_min α_max β_min β_max init label).initState = init :=
  rfl

@[simp]
theorem dubinsBoundedRMDP_kernel (δ : ℝ) (σSq : ℝ≥0) (α_min α_max β_min β_max : ℝ)
    (init : ProbabilityMeasure DubinsState) {L : Type*} (label : DubinsState → Set L) :
    (dubinsBoundedRMDP δ σSq α_min α_max β_min β_max init label).kernel =
      dubinsBoundedRMDPKernel δ σSq α_min α_max β_min β_max :=
  rfl

@[simp]
theorem dubinsBoundedRMDP_label (δ : ℝ) (σSq : ℝ≥0) (α_min α_max β_min β_max : ℝ)
    (init : ProbabilityMeasure DubinsState) {L : Type*} (label : DubinsState → Set L) :
    (dubinsBoundedRMDP δ σSq α_min α_max β_min β_max init label).label = label :=
  rfl

instance instIsMarkovKernelDubinsBoundedRMDP (δ : ℝ) (σSq : ℝ≥0)
    (α_min α_max β_min β_max : ℝ)
    (init : ProbabilityMeasure DubinsState) {L : Type*} (label : DubinsState → Set L) :
    IsMarkovKernel (dubinsBoundedRMDP δ σSq α_min α_max β_min β_max init label).kernel :=
  instIsMarkovKernelDubinsBoundedRMDPKernel δ σSq α_min α_max β_min β_max

/-- Uncertain-parameter 4D Dubins vehicle RMDP from Section V (`lines 525, 555`) with compact
control space `DubinsBoundedAction`, $\delta = 0.5$, $\alpha \in [0.8, 0.9]$,
$\beta \in [0.8, 0.9]$, and $w_k \sim \mathcal{N}(0, 0.1)$. -/
noncomputable def dubinsBoundedNominalRMDP (init : ProbabilityMeasure DubinsState) {L : Type*}
    (label : DubinsState → Set L) :
    RMDP DubinsState DubinsBoundedAction
      (DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10)) L :=
  dubinsBoundedRMDP (1 / 2) dubinsNoiseVar (4 / 5) (9 / 10) (4 / 5) (9 / 10) init label

/-- Planar goal region $[6, 9] \times [6, 9]$ in $(x_k, y_k)$ from Section V Figure 3
(`traces_case0.pdf` / `traces_case2.pdf`, `line 524`). -/
def dubinsFig3GoalSet : Set DubinsState :=
  {s | s 0 ∈ Set.Icc 6 9 ∧ s 1 ∈ Set.Icc 6 9}

/-- Planar boundary and obstacle unsafe region in $(x_k, y_k)$ from Section V Figure 3
(`traces_case0.pdf` / `traces_case2.pdf`, `line 524`). -/
def dubinsFig3UnsafeSet : Set DubinsState :=
  {s | s 0 ≤ -10 ∨ 10 ≤ s 0 ∨ s 1 ≤ 0 ∨ 10 ≤ s 1 ∨
    (s 0 ∈ Set.Icc (-5) 0 ∧ s 1 ∈ Set.Icc 4 5) ∨
    (s 0 ∈ Set.Icc (-1) 0 ∧ s 1 ∈ Set.Icc 0 5) ∨
    (s 0 ∈ Set.Icc 4 5 ∧ s 1 ∈ Set.Icc 5 10)}

theorem measurableSet_dubinsFig3GoalSet : MeasurableSet dubinsFig3GoalSet :=
  ((isClosed_Icc.preimage (continuous_apply 0)).inter
    (isClosed_Icc.preimage (continuous_apply 1))).measurableSet

theorem measurableSet_dubinsFig3UnsafeSet : MeasurableSet dubinsFig3UnsafeSet :=
  (((isClosed_le (continuous_apply 0) continuous_const).union
    ((isClosed_le continuous_const (continuous_apply 0)).union
    ((isClosed_le (continuous_apply 1) continuous_const).union
    ((isClosed_le continuous_const (continuous_apply 1)).union
    (((isClosed_Icc.preimage (continuous_apply 0)).inter
      (isClosed_Icc.preimage (continuous_apply 1))).union
    (((isClosed_Icc.preimage (continuous_apply 0)).inter
      (isClosed_Icc.preimage (continuous_apply 1))).union
    ((isClosed_Icc.preimage (continuous_apply 0)).inter
      (isClosed_Icc.preimage (continuous_apply 1)))))))))).measurableSet

end DubinsVehicleModel

/-! ### Part 2: End-to-End Section V Finite-Abstraction PASR Reach-Avoid Synthesis -/

section DubinsReachAvoidSynthesis

/-- Unsafe reverse-speed region $X_U = \{s \in \mathbb{R}^4 \mid V < 0\}$. -/
def dubinsSpeedUnsafeSet : Set DubinsState :=
  {s | s 3 < 0}

/-- Goal forward-speed region $X_G = \{s \in \mathbb{R}^4 \mid 1 \le V\}$. -/
def dubinsSpeedGoalSet : Set DubinsState :=
  {s | 1 ≤ s 3}

theorem measurableSet_dubinsSpeedUnsafeSet : MeasurableSet dubinsSpeedUnsafeSet :=
  (isOpen_lt (continuous_apply 3) continuous_const).measurableSet

theorem measurableSet_dubinsSpeedGoalSet : MeasurableSet dubinsSpeedGoalSet :=
  (isClosed_le continuous_const (continuous_apply 3)).measurableSet

/-- Initial 4D Dubins state $[0, 0, 0, 1/2]^\top \in \mathbb{R}^4$ inside
`dubinsBoundedSpeedSet`. -/
noncomputable def dubinsInitStateVec : DubinsState :=
  ![0, 0, 0, (1 / 2 : ℝ)]

theorem dubinsInitStateVec_mem_boundedSpeedSet :
    dubinsInitStateVec ∈ dubinsBoundedSpeedSet := by
  simp only [dubinsBoundedSpeedSet, dubinsInitStateVec, mem_ofPred_eq, Set.mem_Icc]
  norm_num

/-- Dirac initial state probability measure at `dubinsInitStateVec`. -/
noncomputable def dubinsInitProba : ProbabilityMeasure DubinsState :=
  ⟨Measure.dirac dubinsInitStateVec, inferInstance⟩

/-- Concrete Section V 4D uncertain-parameter Gaussian Dubins RMDP (`dubinsNominalRMDP`) equipped
with `reachAvoidLabeling dubinsSpeedGoalSet dubinsSpeedUnsafeSet`. -/
noncomputable def dubinsConcreteSynthRMDP :
    RMDP DubinsState DubinsAction (DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10))
      ReachAvoidLabel :=
  dubinsNominalRMDP dubinsInitProba
    (reachAvoidLabeling dubinsSpeedGoalSet dubinsSpeedUnsafeSet)

instance instIsMarkovKernelDubinsConcreteSynthRMDP :
    IsMarkovKernel dubinsConcreteSynthRMDP.kernel :=
  instIsMarkovKernelDubinsRMDP (1 / 2) dubinsNoiseVar (4 / 5) (9 / 10) (4 / 5) (9 / 10)
    dubinsInitProba _

/-- Three-cell Borel partition of $\mathbb{R}^4$ (`0`: $V < 0$, `1`: $0 \le V < 1$,
`2`: $1 \le V$). -/
noncomputable def dubinsSpeedCell (s : DubinsState) : Fin 3 :=
  if s 3 < 0 then 0 else if s 3 < 1 then 1 else 2

private lemma dubinsSpeedCell_eq_zero {s : DubinsState} (h0 : s 3 < 0) :
    dubinsSpeedCell s = 0 := by
  simp [dubinsSpeedCell, h0]

private lemma dubinsSpeedCell_eq_one {s : DubinsState} (h0 : ¬ s 3 < 0) (h1 : s 3 < 1) :
    dubinsSpeedCell s = 1 := by
  simp [dubinsSpeedCell, h0, h1]

private lemma dubinsSpeedCell_eq_two {s : DubinsState} (h0 : ¬ s 3 < 0) (h1 : ¬ s 3 < 1) :
    dubinsSpeedCell s = 2 := by
  simp [dubinsSpeedCell, h0, h1]

theorem measurable_dubinsSpeedCell : Measurable dubinsSpeedCell := by
  classical
  have hlt0 : MeasurableSet {s : DubinsState | s 3 < 0} := measurableSet_dubinsSpeedUnsafeSet
  have hlt1 : MeasurableSet {s : DubinsState | s 3 < 1} :=
    (isOpen_lt (continuous_apply 3) continuous_const).measurableSet
  exact Measurable.ite hlt0 measurable_const
    (Measurable.ite hlt1 measurable_const measurable_const)

/-- Single-valued Borel relation $\mathcal{R} = \{(s, q) \in \mathbb{R}^4 \times \mathrm{Fin}\,3
\mid \mathrm{dubinsSpeedCell}(s) = q\}$. -/
def dubinsSpeedRel : Set (DubinsState × Fin 3) :=
  {p | dubinsSpeedCell p.1 = p.2}

theorem isSingleValuedRel_dubinsSpeedRel : IsSingleValuedRel dubinsSpeedRel :=
  fun s ↦ ⟨dubinsSpeedCell s, rfl, fun _ hq ↦ hq.symm⟩

theorem measurableSet_dubinsSpeedRel : MeasurableSet dubinsSpeedRel :=
  measurableSet_diagonal.preimage
    ((measurable_dubinsSpeedCell.comp measurable_fst).prodMk measurable_snd)

/-- Abstract unsafe cell `{0}` in `Fin 3`. -/
def dubinsAbsUnsafeSet : Set (Fin 3) := {0}

/-- Abstract goal cell `{2}` in `Fin 3`. -/
def dubinsAbsGoalSet : Set (Fin 3) := {2}

/-- Transition map of the 3-state finite IMDP/RMDP abstraction on `Fin 3`:
- cell `0` (unsafe) and cell `2` (goal) are absorbing;
- in cell `1` (cruising), action `true` (accelerate) reaches goal cell `2` robustly, whereas
  action `false` (coast) branches nondeterministically into cell `1` (`v₂ = true`) or unsafe cell
  `0` (`v₂ = false`) according to the uncertain drag $\beta \in [0.8, 0.9]$. -/
def dubinsAbsNext (p : (Fin 3 × Bool) × Bool) : Fin 3 :=
  match p.1.1 with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => if p.1.2 then 2 else (if p.2 then 1 else 0)
  | ⟨2, _⟩ => 2

/-- Finite-state 3-cell abstract RMDP $\mathcal{M}_2$ for `dubinsConcreteSynthRMDP`. -/
noncomputable def dubinsAbstractSynthRMDP : RMDP (Fin 3) Bool Bool ReachAvoidLabel where
  initState := ⟨Measure.dirac (1 : Fin 3), inferInstance⟩
  kernel := Kernel.deterministic dubinsAbsNext (measurable_of_countable dubinsAbsNext)
  label := reachAvoidLabeling dubinsAbsGoalSet dubinsAbsUnsafeSet

instance instIsMarkovKernelDubinsAbstractSynthRMDP :
    IsMarkovKernel dubinsAbstractSynthRMDP.kernel := by
  dsimp only [dubinsAbstractSynthRMDP]
  infer_instance

/-- Explicit Borel measurable concrete feedback map refining abstract action `u₂ : Bool` to a
bounded control input in `dubinsBoundedActionSet`. -/
noncomputable def dubinsRefinedControl (u₂ : Bool) (s : DubinsState) : DubinsAction :=
  if s 3 < 0 then (0, 0)
  else if s 3 < 1 then
    if u₂ then (0, 2) else (0, -(17 / 10 : ℝ) * s 3)
  else (0, 2)

theorem measurable_dubinsRefinedControl (u₂ : Bool) :
    Measurable (dubinsRefinedControl u₂) := by
  have hlt0 : MeasurableSet {s : DubinsState | s 3 < 0} := measurableSet_dubinsSpeedUnsafeSet
  have hlt1 : MeasurableSet {s : DubinsState | s 3 < 1} :=
    (isOpen_lt (continuous_apply 3) continuous_const).measurableSet
  have hcoast : Measurable (fun s : DubinsState ↦ ((0 : ℝ), -(17 / 10 : ℝ) * s 3)) :=
    (continuous_const.prodMk (continuous_const.mul (continuous_apply 3))).measurable
  have hmid : Measurable (fun s : DubinsState ↦
      if u₂ then ((0 : ℝ), (2 : ℝ)) else (0, -(17 / 10 : ℝ) * s 3)) := by
    cases u₂
    · exact hcoast
    · exact measurable_const
  exact Measurable.ite hlt0 measurable_const (Measurable.ite hlt1 hmid measurable_const)

/-- Every control selected by `dubinsRefinedControl` satisfies the Section V input bounds
$[-0.5\pi, 0.5\pi] \times [-5, 5]$ (`line 525`). -/
theorem dubinsRefinedControl_mem_boundedActionSet (u₂ : Bool) (s : DubinsState) :
    dubinsRefinedControl u₂ s ∈ dubinsBoundedActionSet := by
  have h0_steer : (0 : ℝ) ∈ Set.Icc (-(0.5 * Real.pi)) (0.5 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  dsimp only [dubinsRefinedControl, dubinsBoundedActionSet]
  split_ifs with h0 h1 hu
  · exact ⟨h0_steer, by norm_num, by norm_num⟩
  · exact ⟨h0_steer, by norm_num, by norm_num⟩
  · refine ⟨h0_steer, ?_, ?_⟩
    · have hs0 : 0 ≤ s 3 := not_lt.mp h0
      linarith
    · have hs0 : 0 ≤ s 3 := not_lt.mp h0
      linarith
  · exact ⟨h0_steer, by norm_num, by norm_num⟩

private lemma map_const_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) [IsProbabilityMeasure ν] (c : β) :
    ν.map (fun _ ↦ c) = Measure.dirac c := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_const hs, Measure.dirac_apply' c hs]
  by_cases hc : c ∈ s
  · have hpre : (fun _ : α ↦ c) ⁻¹' s = Set.univ := Set.eq_univ_iff_forall.mpr fun _ ↦ hc
    rw [hpre, measure_univ, Set.indicator_of_mem hc, Pi.one_apply]
  · have hpre : (fun _ : α ↦ c) ⁻¹' s = ∅ := by ext; simp [hc]
    rw [hpre, measure_empty, Set.indicator_of_notMem hc]

private lemma dubinsConcreteSynthRMDP_kernel_map_speedCell (s : DubinsState) (u : DubinsAction)
    (v : DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10)) :
    (dubinsConcreteSynthRMDP.kernel ((s, u), v)).map dubinsSpeedCell =
      Measure.dirac (dubinsSpeedCell (dubinsNextState (1 / 2) v.1.1 v.2.1 s u 0)) := by
  have hnext : Measurable (dubinsNextState (1 / 2) v.1.1 v.2.1 s u) :=
    (measurable_dubinsNextState (1 / 2) v.1.1 v.2.1).comp
      (measurable_prodMk_right (y := (s, u)))
  change (dubinsRMDPKernel (1 / 2) dubinsNoiseVar (4 / 5) (9 / 10) (4 / 5) (9 / 10) ((s, u), v)).map
      dubinsSpeedCell = _
  rw [dubinsRMDPKernel_apply, dubinsKernel_apply,
    Measure.map_map measurable_dubinsSpeedCell hnext]
  have hconst : (dubinsSpeedCell ∘ dubinsNextState (1 / 2) v.1.1 v.2.1 s u) =
      fun _ : ℝ ↦ dubinsSpeedCell (dubinsNextState (1 / 2) v.1.1 v.2.1 s u 0) := by
    funext w
    simp only [Function.comp_apply, dubinsSpeedCell, dubinsNextState_three]
    rfl
  rw [hconst]
  exact map_const_prob (ProbabilityTheory.gaussianReal 0 dubinsNoiseVar) _

private lemma dubinsRefinedControl_step_match (s : DubinsState) (u₂ : Bool)
    (v₁ : DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10)) :
    ∃ v₂ : Bool,
      LiftedRel dubinsSpeedRel
        (dubinsConcreteSynthRMDP.kernel ((s, dubinsRefinedControl u₂ s), v₁))
        (dubinsAbstractSynthRMDP.kernel ((dubinsSpeedCell s, u₂), v₂)) := by
  have hβ_lo : (4 / 5 : ℝ) ≤ v₁.2.1 := v₁.2.2.1
  have hβ_hi : v₁.2.1 ≤ (9 / 10 : ℝ) := v₁.2.2.2
  have hlift_of_eq : ∀ (v₂ : Bool),
      dubinsSpeedCell (dubinsNextState (1 / 2) v₁.1.1 v₁.2.1 s (dubinsRefinedControl u₂ s) 0) =
        dubinsAbsNext ((dubinsSpeedCell s, u₂), v₂) →
      LiftedRel dubinsSpeedRel
        (dubinsConcreteSynthRMDP.kernel ((s, dubinsRefinedControl u₂ s), v₁))
        (dubinsAbstractSynthRMDP.kernel ((dubinsSpeedCell s, u₂), v₂)) := by
    intro v₂ hcell
    refine @liftedRel_of_map_eq _ _ _ _ dubinsSpeedRel
      (dubinsConcreteSynthRMDP.kernel ((s, dubinsRefinedControl u₂ s), v₁))
      (instIsMarkovKernelDubinsConcreteSynthRMDP.isProbabilityMeasure _)
      dubinsSpeedCell measurable_dubinsSpeedCell _ ?_ (fun _ ↦ rfl)
    rw [dubinsConcreteSynthRMDP_kernel_map_speedCell, hcell]
    simp [dubinsAbstractSynthRMDP, Kernel.deterministic_apply]
  by_cases hs0 : s 3 < 0
  · refine ⟨true, hlift_of_eq true ?_⟩
    have hcell_s : dubinsSpeedCell s = 0 := dubinsSpeedCell_eq_zero hs0
    have hu : dubinsRefinedControl u₂ s = (0, 0) := by simp [dubinsRefinedControl, hs0]
    have hnext0 : (dubinsNextState (1 / 2) v₁.1.1 v₁.2.1 s (0, 0) 0) 3 < 0 := by
      simp only [dubinsNextState_three]
      nlinarith
    rw [hu, hcell_s, dubinsSpeedCell_eq_zero hnext0]
    rfl
  · have hs_nonneg : 0 ≤ s 3 := not_lt.mp hs0
    by_cases hs1 : s 3 < 1
    · have hcell_s : dubinsSpeedCell s = 1 := dubinsSpeedCell_eq_one hs0 hs1
      cases u₂ with
      | true =>
        refine ⟨true, hlift_of_eq true ?_⟩
        have hu : dubinsRefinedControl true s = (0, 2) := by
          simp [dubinsRefinedControl, hs0, hs1]
        have hnext_ge1 : 1 ≤ (dubinsNextState (1 / 2) v₁.1.1 v₁.2.1 s (0, 2) 0) 3 := by
          simp only [dubinsNextState_three]
          nlinarith
        have hnot0 : ¬ ((dubinsNextState (1 / 2) v₁.1.1 v₁.2.1 s (0, 2) 0) 3 < 0) := by linarith
        have hnot1 : ¬ ((dubinsNextState (1 / 2) v₁.1.1 v₁.2.1 s (0, 2) 0) 3 < 1) := by linarith
        rw [hu, hcell_s, dubinsSpeedCell_eq_two hnot0 hnot1]
        rfl
      | false =>
        have hu : dubinsRefinedControl false s = (0, -(17 / 10 : ℝ) * s 3) := by
          simp [dubinsRefinedControl, hs0, hs1]
        let y := dubinsNextState (1 / 2) v₁.1.1 v₁.2.1 s (0, -(17 / 10 : ℝ) * s 3) 0
        have hy_lt1 : y 3 < 1 := by
          dsimp only [y]
          simp only [dubinsNextState_three]
          nlinarith
        by_cases hy_lt0 : y 3 < 0
        · refine ⟨false, hlift_of_eq false ?_⟩
          rw [hu, hcell_s, dubinsSpeedCell_eq_zero hy_lt0]
          rfl
        · refine ⟨true, hlift_of_eq true ?_⟩
          rw [hu, hcell_s, dubinsSpeedCell_eq_one hy_lt0 hy_lt1]
          rfl
    · refine ⟨true, hlift_of_eq true ?_⟩
      have hs_ge1 : 1 ≤ s 3 := not_lt.mp hs1
      have hcell_s : dubinsSpeedCell s = 2 := dubinsSpeedCell_eq_two hs0 hs1
      have hu : dubinsRefinedControl u₂ s = (0, 2) := by
        simp [dubinsRefinedControl, hs0, hs1]
      have hnext_ge1 : 1 ≤ (dubinsNextState (1 / 2) v₁.1.1 v₁.2.1 s (0, 2) 0) 3 := by
        simp only [dubinsNextState_three]
        nlinarith
      have hnot0 : ¬ ((dubinsNextState (1 / 2) v₁.1.1 v₁.2.1 s (0, 2) 0) 3 < 0) := by linarith
      have hnot1 : ¬ ((dubinsNextState (1 / 2) v₁.1.1 v₁.2.1 s (0, 2) 0) 3 < 1) := by linarith
      rw [hu, hcell_s, dubinsSpeedCell_eq_two hnot0 hnot1]
      rfl

/-- **Section V Finite-Abstraction PASR (`dubinsNominalRMDP_finite_pasr`)**: the 3-state finite
RMDP `dubinsAbstractSynthRMDP` probabilistically alternatingly simulates the 4D uncertain-parameter
Gaussian Dubins RMDP `dubinsConcreteSynthRMDP` (`dubinsAbstractSynthRMDP ≼_alt
dubinsConcreteSynthRMDP`) via `dubinsSpeedRel`. -/
theorem dubinsNominalRMDP_finite_pasr :
    IsPASR dubinsConcreteSynthRMDP dubinsAbstractSynthRMDP dubinsSpeedRel := by
  refine ⟨isSingleValuedRel_dubinsSpeedRel, ?_, ?_, ?_⟩
  · refine @liftedRel_of_map_eq _ _ _ _ dubinsSpeedRel
      dubinsConcreteSynthRMDP.initState.1 dubinsConcreteSynthRMDP.initState.2
      dubinsSpeedCell measurable_dubinsSpeedCell dubinsAbstractSynthRMDP.initState.1 ?_
      (fun _ ↦ rfl)
    have hinit1 : dubinsConcreteSynthRMDP.initState.1 = Measure.dirac dubinsInitStateVec := rfl
    have hinit2 : dubinsAbstractSynthRMDP.initState.1 = Measure.dirac (1 : Fin 3) := rfl
    rw [hinit1, hinit2, Measure.map_dirac' measurable_dubinsSpeedCell dubinsInitStateVec]
    have hcell : dubinsSpeedCell dubinsInitStateVec = 1 := by
      simp only [dubinsSpeedCell, dubinsInitStateVec]
      norm_num
    rw [hcell]
  · intro s q hsq u₂
    dsimp only [dubinsSpeedRel, mem_ofPred_eq] at hsq
    subst hsq
    exact ⟨dubinsRefinedControl u₂ s, fun v₁ ↦ dubinsRefinedControl_step_match s u₂ v₁⟩
  · intro s q hsq
    dsimp only [dubinsSpeedRel, mem_ofPred_eq] at hsq
    subst hsq
    ext l
    by_cases hs0 : s 3 < 0
    · have hnotG : s ∉ dubinsSpeedGoalSet := by
        simp only [dubinsSpeedGoalSet, mem_ofPred_eq]; linarith
      have hU : s ∈ dubinsSpeedUnsafeSet := hs0
      cases l <;>
        simp [dubinsConcreteSynthRMDP, dubinsNominalRMDP, dubinsAbstractSynthRMDP,
          dubinsSpeedCell, hs0, hnotG, hU, dubinsAbsGoalSet, dubinsAbsUnsafeSet]
    · by_cases hs1 : s 3 < 1
      · have hnotG : s ∉ dubinsSpeedGoalSet := by
          simp only [dubinsSpeedGoalSet, mem_ofPred_eq]; linarith
        have hnotU : s ∉ dubinsSpeedUnsafeSet := hs0
        cases l <;>
          simp [dubinsConcreteSynthRMDP, dubinsNominalRMDP, dubinsAbstractSynthRMDP,
            dubinsSpeedCell, hs0, hs1, hnotG, hnotU, dubinsAbsGoalSet, dubinsAbsUnsafeSet]
      · have hG : s ∈ dubinsSpeedGoalSet := not_lt.mp hs1
        have hnotU : s ∉ dubinsSpeedUnsafeSet := hs0
        cases l <;>
          simp [dubinsConcreteSynthRMDP, dubinsNominalRMDP, dubinsAbstractSynthRMDP,
            dubinsSpeedCell, hs0, hs1, hG, hnotU, dubinsAbsGoalSet, dubinsAbsUnsafeSet]

/-- Non-trivial parameter-uncertainty branching at `dubinsInitStateVec` under coasting (`u₂ =
false`): $\beta = 0.8 \in [0.8, 0.9]$ pushes `dubinsConcreteSynthRMDP` to abstract cell `0`
(`v₂ = false`), whereas $\beta = 0.9 \in [0.8, 0.9]$ pushes it to abstract cell `1`
(`v₂ = true`). -/
theorem dubinsAbstractSynthRMDP_nontrivial_disturb :
    ∃ v_low v_high : DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10),
      (dubinsConcreteSynthRMDP.kernel
          ((dubinsInitStateVec, dubinsRefinedControl false dubinsInitStateVec), v_low)).map
        dubinsSpeedCell =
        dubinsAbstractSynthRMDP.kernel ((1, false), false) ∧
      (dubinsConcreteSynthRMDP.kernel
          ((dubinsInitStateVec, dubinsRefinedControl false dubinsInitStateVec), v_high)).map
        dubinsSpeedCell =
        dubinsAbstractSynthRMDP.kernel ((1, false), true) ∧
      dubinsAbstractSynthRMDP.kernel ((1, false), false) ≠
        dubinsAbstractSynthRMDP.kernel ((1, false), true) := by
  let v_low : DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10) :=
    (⟨4 / 5, by norm_num⟩, ⟨4 / 5, by norm_num⟩)
  let v_high : DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10) :=
    (⟨4 / 5, by norm_num⟩, ⟨9 / 10, by norm_num⟩)
  refine ⟨v_low, v_high, ?_, ?_, ?_⟩
  · rw [dubinsConcreteSynthRMDP_kernel_map_speedCell]
    have hcell0 :
        dubinsSpeedCell
          (dubinsNextState (1 / 2) v_low.1.1 v_low.2.1 dubinsInitStateVec
            (dubinsRefinedControl false dubinsInitStateVec) 0) = 0 := by
      simp only [dubinsSpeedCell, dubinsRefinedControl, dubinsInitStateVec, dubinsNextState_three,
        v_low]
      norm_num
    rw [hcell0]
    simp [dubinsAbstractSynthRMDP, Kernel.deterministic_apply, dubinsAbsNext]
  · rw [dubinsConcreteSynthRMDP_kernel_map_speedCell]
    have hcell1 :
        dubinsSpeedCell
          (dubinsNextState (1 / 2) v_high.1.1 v_high.2.1 dubinsInitStateVec
            (dubinsRefinedControl false dubinsInitStateVec) 0) = 1 := by
      simp only [dubinsSpeedCell, dubinsRefinedControl, dubinsInitStateVec, dubinsNextState_three,
        v_high]
      norm_num
    rw [hcell1]
    simp [dubinsAbstractSynthRMDP, Kernel.deterministic_apply, dubinsAbsNext]
  · intro heq
    have hval := congrArg (fun μ : Measure (Fin 3) ↦ μ {0}) heq
    simp [dubinsAbstractSynthRMDP, Kernel.deterministic_apply, dubinsAbsNext] at hval

/-- Synthesized abstract stationary deterministic policy choosing `true` (accelerate). -/
def dubinsOptAbsPolicy : ℕ → Fin 3 → Bool :=
  fun _ _ ↦ true

/-- Refined concrete deterministic policy on $\mathbb{R}^4$ induced by `dubinsOptAbsPolicy` via
`dubinsRefinedControl`. -/
noncomputable def dubinsRefinedConcretePolicy : ℕ → DubinsState → DubinsAction :=
  fun _ s ↦ dubinsRefinedControl true s

theorem dubinsOptAbsPolicy_univMeasurable (k : ℕ) :
    @Measurable (Fin 3) Bool (universallyMeasurable (Fin 3)) inferInstance
      (dubinsOptAbsPolicy k) :=
  measurable_const

theorem dubinsRefinedConcretePolicy_univMeasurable (k : ℕ) :
    @Measurable DubinsState DubinsAction (universallyMeasurable DubinsState) inferInstance
      (dubinsRefinedConcretePolicy k) :=
  (measurable_dubinsRefinedControl true).mono (le_universallyMeasurable _) le_rfl

/-- `dubinsRefinedConcretePolicy` is a valid interface policy (`IsInterfacePolicy`) for
`dubinsOptAbsPolicy` under `dubinsNominalRMDP_finite_pasr`. -/
theorem dubinsNominalRMDP_isInterfacePolicy :
    IsInterfacePolicy dubinsConcreteSynthRMDP dubinsAbstractSynthRMDP dubinsSpeedRel
      dubinsNominalRMDP_finite_pasr.1 dubinsOptAbsPolicy dubinsRefinedConcretePolicy := by
  intro k s v₁
  have hr : relFun dubinsSpeedRel dubinsNominalRMDP_finite_pasr.1 s = dubinsSpeedCell s :=
    (eq_relFun_of_mem dubinsSpeedRel dubinsNominalRMDP_finite_pasr.1
      (rfl : (s, dubinsSpeedCell s) ∈ dubinsSpeedRel)).symm
  rw [hr]
  exact dubinsRefinedControl_step_match s true v₁

/-- Every abstract Markov adversary in `dubinsAbstractSynthRMDP` under `dubinsOptAbsPolicy`
satisfies `reachAvoidEvent` with probability `1`. -/
theorem dubinsAbstractSynthRMDP_reachAvoid_prob_one
    (τ₂ : MarkovAdversary (Fin 3) Bool) [∀ k, IsMarkovKernel (τ₂ k)] :
    dubinsAbstractSynthRMDP.trajMeasure
        (MarkovPolicy.deterministic dubinsOptAbsPolicy dubinsOptAbsPolicy_univMeasurable) τ₂
        {x | dubinsAbstractSynthRMDP.labelTraj x ∈ reachAvoidEvent} = 1 := by
  let μ₂ := MarkovPolicy.deterministic dubinsOptAbsPolicy dubinsOptAbsPolicy_univMeasurable
  let P := dubinsAbstractSynthRMDP.trajMeasure μ₂ τ₂
  have hP_prob : IsProbabilityMeasure P := RMDP.instIsProbabilityMeasureTrajMeasure _ μ₂ τ₂
  let S : Set (Fin 3 × Fin 3) := {((1 : Fin 3), (2 : Fin 3))}
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hpair_one : P {x | (x 0, x 1) ∈ S} = 1 := by
    dsimp only [P]
    rw [RMDP.trajMeasure_pair_zero_one_apply dubinsAbstractSynthRMDP μ₂ τ₂ hS_meas]
    have hinit : dubinsAbstractSynthRMDP.initState.1 = Measure.dirac (1 : Fin 3) := rfl
    rw [hinit, lintegral_dirac' _ (measurable_of_countable _)]
    have hmeas_uv : Measurable (fun p : Bool × Bool ↦
        dubinsAbstractSynthRMDP.kernel ((1, p.1), p.2) {x' | ((1 : Fin 3), x') ∈ S}) :=
      measurable_of_countable _
    have : SFinite (μ₂ 0 1) := inferInstance
    have : IsProbabilityMeasure (τ₂ 0 1) := (‹∀ k, IsMarkovKernel (τ₂ k)› 0).isProbabilityMeasure 1
    have hμ₂ : μ₂ 0 1 = Measure.dirac true := rfl
    rw [MeasureTheory.lintegral_prod _ hmeas_uv.aemeasurable, hμ₂,
      lintegral_dirac' _ (measurable_of_countable _)]
    have hslice : {x' : Fin 3 | ((1 : Fin 3), x') ∈ S} = {(2 : Fin 3)} := by
      ext x'; simp [S]
    have hker1 : ∀ v₂ : Bool,
        dubinsAbstractSynthRMDP.kernel ((1, true), v₂) {(2 : Fin 3)} = 1 := by
      intro v₂
      simp [dubinsAbstractSynthRMDP, Kernel.deterministic_apply, dubinsAbsNext]
    simp_rw [hslice, hker1]
    rw [lintegral_const, measure_univ, mul_one]
  have hsub : {x : ℕ → Fin 3 | (x 0, x 1) ∈ S} ⊆
      {x | dubinsAbstractSynthRMDP.labelTraj x ∈ reachAvoidEvent} := by
    intro x hx
    simp only [S, mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨hx0, hx1⟩
    refine ⟨1, ?_, ?_⟩
    · change ReachAvoidLabel.goal ∈ dubinsAbstractSynthRMDP.label (x 1)
      rw [hx1]
      simp [dubinsAbstractSynthRMDP, dubinsAbsGoalSet]
    · intro k' hk'
      change ReachAvoidLabel.avoid ∉ dubinsAbstractSynthRMDP.label (x k')
      interval_cases k'
      · rw [hx0]; simp [dubinsAbstractSynthRMDP, dubinsAbsUnsafeSet]
      · rw [hx1]; simp [dubinsAbstractSynthRMDP, dubinsAbsUnsafeSet]
  exact le_antisymm (prob_le_one) (hpair_one ▸ measure_mono hsub)

/-- **End-to-End Section V 4D Dubins Vehicle PASR Reach-Avoid Synthesis
(`dubinsNominalRMDP_reachAvoid_synthesis`)**: applying `pasr_reachAvoid_refinement_markov` across
the finite-abstraction PASR `dubinsNominalRMDP_finite_pasr` proves that the refined bounded policy
`dubinsRefinedConcretePolicy` achieves worst-case reach-avoid satisfaction probability `1` on the
4D uncertain-parameter Gaussian Dubins RMDP `dubinsConcreteSynthRMDP` against all concrete Markov
adversaries. -/
theorem dubinsNominalRMDP_reachAvoid_synthesis :
    (⨅ (τ₁ : MarkovAdversary DubinsState (DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10)))
        (_ : ∀ k, IsMarkovKernel (τ₁ k)),
      dubinsConcreteSynthRMDP.trajMeasure
        (MarkovPolicy.deterministic dubinsRefinedConcretePolicy
          dubinsRefinedConcretePolicy_univMeasurable)
        τ₁ {x | dubinsConcreteSynthRMDP.labelTraj x ∈ reachAvoidEvent}) = 1 ∧
    ∀ (τ₁ : MarkovAdversary DubinsState (DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10)))
      [∀ k, IsMarkovKernel (τ₁ k)],
      dubinsConcreteSynthRMDP.trajMeasure
        (MarkovPolicy.deterministic dubinsRefinedConcretePolicy
          dubinsRefinedConcretePolicy_univMeasurable)
        τ₁ {x | dubinsConcreteSynthRMDP.labelTraj x ∈ reachAvoidEvent} = 1 := by
  have : PolishSpace ↥(Set.Icc (4 / 5 : ℝ) (9 / 10)) := isClosed_Icc.polishSpace
  have hM₁_meas : Measurable dubinsConcreteSynthRMDP.label :=
    measurable_reachAvoidLabeling measurableSet_dubinsSpeedGoalSet
      measurableSet_dubinsSpeedUnsafeSet
  have hM₂_meas : Measurable dubinsAbstractSynthRMDP.label :=
    measurable_of_countable _
  have href := pasr_reachAvoid_refinement_markov
    dubinsConcreteSynthRMDP hM₁_meas
    dubinsAbstractSynthRMDP hM₂_meas
    measurableSet_dubinsSpeedRel dubinsNominalRMDP_finite_pasr
    dubinsOptAbsPolicy dubinsOptAbsPolicy_univMeasurable
    dubinsRefinedConcretePolicy dubinsRefinedConcretePolicy_univMeasurable
    dubinsNominalRMDP_isInterfacePolicy
  have habs_one :
      (⨅ (τ₂ : MarkovAdversary (Fin 3) Bool) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
        dubinsAbstractSynthRMDP.trajMeasure
          (MarkovPolicy.deterministic dubinsOptAbsPolicy dubinsOptAbsPolicy_univMeasurable) τ₂
          {x | dubinsAbstractSynthRMDP.labelTraj x ∈ reachAvoidEvent}) = 1 := by
    refine le_antisymm ?_ (le_iInf₂ fun τ₂ hτ₂ ↦ le_of_eq
      (dubinsAbstractSynthRMDP_reachAvoid_prob_one τ₂).symm)
    let τ₂_det : MarkovAdversary (Fin 3) Bool :=
      MarkovAdversary.deterministic (fun _ _ ↦ true) (fun _ ↦ measurable_const)
    have hτ₂_det : ∀ k, IsMarkovKernel (τ₂_det k) :=
      instIsMarkovKernelMarkovAdversaryDeterministic _ _
    exact (iInf₂_le τ₂_det hτ₂_det).trans
      (le_of_eq (dubinsAbstractSynthRMDP_reachAvoid_prob_one τ₂_det))
  rw [habs_one] at href
  have hall : ∀ (τ₁ : MarkovAdversary DubinsState (DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10)))
      [∀ k, IsMarkovKernel (τ₁ k)],
      dubinsConcreteSynthRMDP.trajMeasure
        (MarkovPolicy.deterministic dubinsRefinedConcretePolicy
          dubinsRefinedConcretePolicy_univMeasurable)
        τ₁ {x | dubinsConcreteSynthRMDP.labelTraj x ∈ reachAvoidEvent} = 1 := by
    intro τ₁ hτ₁
    have hP_prob : IsProbabilityMeasure
        (dubinsConcreteSynthRMDP.trajMeasure
          (MarkovPolicy.deterministic dubinsRefinedConcretePolicy
            dubinsRefinedConcretePolicy_univMeasurable) τ₁) :=
      RMDP.instIsProbabilityMeasureTrajMeasure _ _ τ₁
    exact le_antisymm prob_le_one (href.trans (iInf₂_le τ₁ hτ₁))
  refine ⟨?_, hall⟩
  let v₀ : DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10) :=
    (⟨4 / 5, by norm_num⟩, ⟨4 / 5, by norm_num⟩)
  let τ₁_det : MarkovAdversary DubinsState (DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10)) :=
    MarkovAdversary.deterministic (fun _ _ ↦ v₀) (fun _ ↦ measurable_const)
  have hτ₁_det : ∀ k, IsMarkovKernel (τ₁_det k) :=
    instIsMarkovKernelMarkovAdversaryDeterministic _ _
  exact le_antisymm ((iInf₂_le τ₁_det hτ₁_det).trans (le_of_eq (hall τ₁_det))) href

/-- Concrete Section V 4D uncertain-parameter Gaussian Dubins RMDP (`dubinsBoundedNominalRMDP`)
with compact bounded action space `DubinsBoundedAction` and
`reachAvoidLabeling dubinsSpeedGoalSet dubinsSpeedUnsafeSet`. -/
noncomputable def dubinsBoundedConcreteSynthRMDP :
    RMDP DubinsState DubinsBoundedAction
      (DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10)) ReachAvoidLabel :=
  dubinsBoundedNominalRMDP dubinsInitProba
    (reachAvoidLabeling dubinsSpeedGoalSet dubinsSpeedUnsafeSet)

instance instIsMarkovKernelDubinsBoundedConcreteSynthRMDP :
    IsMarkovKernel dubinsBoundedConcreteSynthRMDP.kernel :=
  instIsMarkovKernelDubinsBoundedRMDP (1 / 2) dubinsNoiseVar
    (4 / 5) (9 / 10) (4 / 5) (9 / 10) dubinsInitProba _

/-- Explicit Borel measurable concrete feedback map taking values directly in the compact
control subtype `DubinsBoundedAction` (`line 525`). -/
noncomputable def dubinsBoundedRefinedControl (u₂ : Bool) (s : DubinsState) :
    DubinsBoundedAction :=
  ⟨dubinsRefinedControl u₂ s, dubinsRefinedControl_mem_boundedActionSet u₂ s⟩

theorem measurable_dubinsBoundedRefinedControl (u₂ : Bool) :
    Measurable (dubinsBoundedRefinedControl u₂) :=
  (measurable_dubinsRefinedControl u₂).subtype_mk

/-- Refined concrete deterministic policy with bounded action space `DubinsBoundedAction`
induced by `dubinsOptAbsPolicy`. -/
noncomputable def dubinsBoundedRefinedConcretePolicy : ℕ → DubinsState → DubinsBoundedAction :=
  fun _ s ↦ dubinsBoundedRefinedControl true s

theorem dubinsBoundedRefinedConcretePolicy_univMeasurable (k : ℕ) :
    @Measurable DubinsState DubinsBoundedAction (universallyMeasurable DubinsState) inferInstance
      (dubinsBoundedRefinedConcretePolicy k) :=
  (measurable_dubinsBoundedRefinedControl true).mono (le_universallyMeasurable _) le_rfl

private lemma dubinsBoundedConcreteSynthRMDP_kernel_refined (u₂ : Bool) (s : DubinsState)
    (v₁ : DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10)) :
    dubinsBoundedConcreteSynthRMDP.kernel ((s, dubinsBoundedRefinedControl u₂ s), v₁) =
      dubinsConcreteSynthRMDP.kernel ((s, dubinsRefinedControl u₂ s), v₁) :=
  dubinsBoundedRMDPKernel_apply (1 / 2) dubinsNoiseVar (4 / 5) (9 / 10) (4 / 5) (9 / 10)
    s (dubinsBoundedRefinedControl u₂ s) v₁

/-- **Bounded-Action Section V Finite-Abstraction PASR (`dubinsBoundedNominalRMDP_finite_pasr`)**:
the 3-state finite RMDP `dubinsAbstractSynthRMDP` probabilistically alternatingly simulates the
compact-action 4D uncertain-parameter Gaussian Dubins RMDP `dubinsBoundedConcreteSynthRMDP` via
`dubinsSpeedRel`. -/
theorem dubinsBoundedNominalRMDP_finite_pasr :
    IsPASR dubinsBoundedConcreteSynthRMDP dubinsAbstractSynthRMDP dubinsSpeedRel := by
  refine ⟨dubinsNominalRMDP_finite_pasr.1, dubinsNominalRMDP_finite_pasr.2.1, ?_,
    dubinsNominalRMDP_finite_pasr.2.2.2⟩
  intro s q hsq u₂
  dsimp only [dubinsSpeedRel, mem_ofPred_eq] at hsq
  subst hsq
  exact ⟨dubinsBoundedRefinedControl u₂ s, fun v₁ ↦ by
    rw [dubinsBoundedConcreteSynthRMDP_kernel_refined]
    exact dubinsRefinedControl_step_match s u₂ v₁⟩

/-- `dubinsBoundedRefinedConcretePolicy` is a valid interface policy (`IsInterfacePolicy`) for
`dubinsOptAbsPolicy` under `dubinsBoundedNominalRMDP_finite_pasr`. -/
theorem dubinsBoundedNominalRMDP_isInterfacePolicy :
    IsInterfacePolicy dubinsBoundedConcreteSynthRMDP dubinsAbstractSynthRMDP dubinsSpeedRel
      dubinsBoundedNominalRMDP_finite_pasr.1 dubinsOptAbsPolicy
      dubinsBoundedRefinedConcretePolicy := by
  intro k s v₁
  have hr : relFun dubinsSpeedRel dubinsBoundedNominalRMDP_finite_pasr.1 s =
      dubinsSpeedCell s :=
    (eq_relFun_of_mem dubinsSpeedRel dubinsBoundedNominalRMDP_finite_pasr.1
      (rfl : (s, dubinsSpeedCell s) ∈ dubinsSpeedRel)).symm
  dsimp only [dubinsBoundedRefinedConcretePolicy]
  rw [hr, dubinsBoundedConcreteSynthRMDP_kernel_refined]
  exact dubinsRefinedControl_step_match s true v₁

/-- **Bounded-Action End-to-End Section V 4D Dubins Vehicle PASR Reach-Avoid Synthesis
(`dubinsBoundedNominalRMDP_reachAvoid_synthesis`)**: instantiates
`pasr_reachAvoid_refinement_markov` with compact Polish action space `DubinsBoundedAction`,
proving that `dubinsBoundedRefinedConcretePolicy` achieves worst-case reach-avoid satisfaction
probability `1` on `dubinsBoundedConcreteSynthRMDP` against all concrete Markov adversaries. -/
theorem dubinsBoundedNominalRMDP_reachAvoid_synthesis :
    (⨅ (τ₁ : MarkovAdversary DubinsState (DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10)))
        (_ : ∀ k, IsMarkovKernel (τ₁ k)),
      dubinsBoundedConcreteSynthRMDP.trajMeasure
        (MarkovPolicy.deterministic dubinsBoundedRefinedConcretePolicy
          dubinsBoundedRefinedConcretePolicy_univMeasurable)
        τ₁ {x | dubinsBoundedConcreteSynthRMDP.labelTraj x ∈ reachAvoidEvent}) = 1 ∧
    ∀ (τ₁ : MarkovAdversary DubinsState (DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10)))
      [∀ k, IsMarkovKernel (τ₁ k)],
      dubinsBoundedConcreteSynthRMDP.trajMeasure
        (MarkovPolicy.deterministic dubinsBoundedRefinedConcretePolicy
          dubinsBoundedRefinedConcretePolicy_univMeasurable)
        τ₁ {x | dubinsBoundedConcreteSynthRMDP.labelTraj x ∈ reachAvoidEvent} = 1 := by
  have : PolishSpace DubinsBoundedAction := isClosed_dubinsBoundedActionSet.polishSpace
  have : PolishSpace ↥(Set.Icc (4 / 5 : ℝ) (9 / 10)) := isClosed_Icc.polishSpace
  have href := pasr_reachAvoid_refinement_markov dubinsBoundedConcreteSynthRMDP
    (measurable_reachAvoidLabeling measurableSet_dubinsSpeedGoalSet
      measurableSet_dubinsSpeedUnsafeSet)
    dubinsAbstractSynthRMDP (measurable_of_countable _)
    measurableSet_dubinsSpeedRel dubinsBoundedNominalRMDP_finite_pasr
    dubinsOptAbsPolicy dubinsOptAbsPolicy_univMeasurable
    dubinsBoundedRefinedConcretePolicy dubinsBoundedRefinedConcretePolicy_univMeasurable
    dubinsBoundedNominalRMDP_isInterfacePolicy
  have habs_one :
      (⨅ (τ₂ : MarkovAdversary (Fin 3) Bool) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
        dubinsAbstractSynthRMDP.trajMeasure
          (MarkovPolicy.deterministic dubinsOptAbsPolicy dubinsOptAbsPolicy_univMeasurable) τ₂
          {x | dubinsAbstractSynthRMDP.labelTraj x ∈ reachAvoidEvent}) = 1 :=
    le_antisymm
      ((iInf₂_le (MarkovAdversary.deterministic (fun _ _ ↦ true) (fun _ ↦ measurable_const))
        (instIsMarkovKernelMarkovAdversaryDeterministic _ _)).trans
        (le_of_eq (dubinsAbstractSynthRMDP_reachAvoid_prob_one _)))
      (le_iInf₂ fun τ₂ _ ↦ le_of_eq (dubinsAbstractSynthRMDP_reachAvoid_prob_one τ₂).symm)
  rw [habs_one] at href
  have hall : ∀ (τ₁ : MarkovAdversary DubinsState (DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10)))
      [∀ k, IsMarkovKernel (τ₁ k)],
      dubinsBoundedConcreteSynthRMDP.trajMeasure
        (MarkovPolicy.deterministic dubinsBoundedRefinedConcretePolicy
          dubinsBoundedRefinedConcretePolicy_univMeasurable)
        τ₁ {x | dubinsBoundedConcreteSynthRMDP.labelTraj x ∈ reachAvoidEvent} = 1 := by
    intro τ₁ hτ₁
    have := RMDP.instIsProbabilityMeasureTrajMeasure dubinsBoundedConcreteSynthRMDP
      (MarkovPolicy.deterministic dubinsBoundedRefinedConcretePolicy
        dubinsBoundedRefinedConcretePolicy_univMeasurable) τ₁
    exact le_antisymm prob_le_one (href.trans (iInf₂_le τ₁ hτ₁))
  refine ⟨?_, hall⟩
  let τ₁_det : MarkovAdversary DubinsState (DubinsDisturb (4 / 5) (9 / 10) (4 / 5) (9 / 10)) :=
    MarkovAdversary.deterministic
      (fun _ _ ↦ (⟨4 / 5, by norm_num⟩, ⟨4 / 5, by norm_num⟩)) (fun _ ↦ measurable_const)
  exact le_antisymm
    ((iInf₂_le τ₁_det (instIsMarkovKernelMarkovAdversaryDeterministic _ _)).trans
      (le_of_eq (hall τ₁_det)))
    href

end DubinsReachAvoidSynthesis

end Papers.arxiv_2508_05062

end
