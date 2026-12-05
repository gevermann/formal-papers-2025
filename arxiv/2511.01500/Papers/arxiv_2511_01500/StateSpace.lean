module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Le Corre, Adrien Séguret, Ana Bušić, "Mean Field Control of Thermostatically Controlled
Loads as Piecewise Deterministic Markov Processes", arXiv:2511.01500 (2025-11-03),
https://arxiv.org/abs/2511.01500. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Separable

/-!
# State Space, Control Space, Characteristic Flow, and $L^2([0,T])$ Preliminaries

This module formalizes the mathematical preliminaries (under standard Lean axioms) for mean-field
control of Piecewise Deterministic Markov Processes (PDMPs) applied to Thermostatically
Controlled Loads (TCLs).

## Main declarations

- `MeanFieldPDMP.ControlMap`, `MeanFieldPDMP.abs_controlMap_le_norm`,
  `MeanFieldPDMP.norm_controlMap_le`, `MeanFieldPDMP.norm_controlMap_le_iff`,
  `MeanFieldPDMP.norm_controlMap_eq_iSup`: bounded continuous jump-intensity fields on
  `[0, T] × ℝ` valued in mode transition matrices `I → I → ℝ`, equipped with the supremum norm.
- `MeanFieldPDMP.admissibleControlSet`, `MeanFieldPDMP.admissibleControlSet_def`,
  `MeanFieldPDMP.mem_admissibleControlSet_iff`, `MeanFieldPDMP.controlMap_nonneg`,
  `MeanFieldPDMP.controlMap_diag`, `MeanFieldPDMP.zero_mem_admissibleControlSet`,
  `MeanFieldPDMP.add_mem_admissibleControlSet`, `MeanFieldPDMP.smul_mem_admissibleControlSet`,
  `MeanFieldPDMP.convex_admissibleControlSet`, `MeanFieldPDMP.isClosed_admissibleControlSet`:
  the closed convex cone of nonnegative off-diagonal jump intensities vanishing on the diagonal.
- `MeanFieldPDMP.DiscreteIdx`, `MeanFieldPDMP.equivDiscreteIdx`,
  `MeanFieldPDMP.equivDiscreteIdx_def`, `MeanFieldPDMP.WassersteinState`,
  `MeanFieldPDMP.FlowLawPath`, `MeanFieldPDMP.dist_flowLawPath_eq_iSup`,
  `MeanFieldPDMP.hasFiniteMoment_one_of_ae_mem_Icc`,
  `MeanFieldPDMP.wassersteinStateOfAeMemIcc`, `MeanFieldPDMP.coe_wassersteinStateOfAeMemIcc`,
  `MeanFieldPDMP.abs_integral_sub_le_dist_wassersteinState`: discrete-metric index wrapper for
  the mode space `I`, the `1`-Wasserstein space on `DiscreteIdx I × ℝ`, continuous law paths
  under the uniform Wasserstein metric, finite-moment criterion for bounded supports, and
  Kantorovich–Rubinstein expectation bounds.
- `MeanFieldPDMP.IsDriftField`, `MeanFieldPDMP.isDriftField_def`,
  `MeanFieldPDMP.isDriftField_iff`, `MeanFieldPDMP.charFlow`, `MeanFieldPDMP.charFlow_def`,
  `MeanFieldPDMP.charFlow_init`, `MeanFieldPDMP.continuousOn_charFlow`,
  `MeanFieldPDMP.charFlow_eq_integral`, `MeanFieldPDMP.hasDerivWithinAt_charFlow`,
  `MeanFieldPDMP.hasDerivAt_charFlow`, `MeanFieldPDMP.eq_charFlow_of_hasDerivAt`,
  `MeanFieldPDMP.eq_charFlow_of_hasDerivWithinAt`, `MeanFieldPDMP.charFlow_comp`,
  `MeanFieldPDMP.charFlow_inv`, `MeanFieldPDMP.dist_charFlow_self_le`,
  `MeanFieldPDMP.continuousOn_charFlow_triple`, `MeanFieldPDMP.charFlow_ge_of_nonneg`,
  `MeanFieldPDMP.charFlow_le_of_nonpos`, `MeanFieldPDMP.charFlow_mem_Icc`: nonautonomous
  globally Lipschitz drift fields, characteristic ODE flows, joint continuity in `(τ, t, θ)`, and
  forward invariance on `[θ₀, θ₁]`.
- `MeanFieldPDMP.L2Interval`, `MeanFieldPDMP.secondCountableTopology_l2Interval`,
  `MeanFieldPDMP.separableSpace_l2Interval`, `MeanFieldPDMP.memLp_two_Icc_of_bdd`,
  `MeanFieldPDMP.norm_toLp_Icc_le`, `MeanFieldPDMP.continuousMapToLpIcc`,
  `MeanFieldPDMP.continuousMapToLpIcc_ae_eq`, `MeanFieldPDMP.norm_continuousMapToLpIcc_apply_le`,
  `MeanFieldPDMP.norm_continuousMapToLpIcc_le`: the Hilbert space `L²([0, T])`, separability,
  boundedness criteria, and continuous embedding of `C([0, T], ℝ)`.
- `MeanFieldPDMP.isDriftField_affine`, `MeanFieldPDMP.charFlow_mem_Icc_affine`,
  `MeanFieldPDMP.isDriftField_affine_witness`, `MeanFieldPDMP.charFlow_mem_Icc_witness`:
  non-vacuity witnesses for affine cooling/heating water-heater dynamics.

## Source correspondence

- `main.tex`, Section II (`\label{s:Pre}`, L124–163): state space
  `\mathcal{X} := I \times \mathbb{R}`, control space `C_0([0,T]\times\mathcal{X}, \mathbb{R}^d_+)`
  and admissible control set `A`, Wasserstein space `\mathcal{P}_1(\mathcal{X})` and
  `C([0,T], \mathcal{P}_1(\mathcal{X}))`, deterministic drift `b`, and characteristic flow
  `\phi_{\tau,\theta}(j, t)`.
- `main.tex`, Section III (`\label{s:Prob}`, L224–291, L432):
  boundedness domain `[\theta_0, \theta_\infty]`, `L^2(0,T)` carrier for dual multipliers, and
  affine water-heater drift.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_01500.MeanFieldPDMP

/-! ### 1. Control Space and Admissible Control Set -/

section ControlSpace

/-- The normed space of bounded continuous jump-intensity fields `α : [0, T] × ℝ → (I → I → ℝ)`
equipped with the supremum norm, where `α (t, θ) i j` denotes the transition intensity from mode
`i` to mode `j` at time `t` and continuous state `θ`. -/
abbrev ControlMap (I : Type*) [Fintype I] (T : ℝ) :=
  BoundedContinuousFunction (Set.Icc (0 : ℝ) T × ℝ) (I → I → ℝ)

/-- The admissible control set `A`: bounded continuous jump-intensity fields on `[0, T] × ℝ`
taking nonnegative values everywhere and vanishing on the diagonal `i = j`. -/
def admissibleControlSet (I : Type*) [Fintype I] (T : ℝ) : Set (ControlMap I T) :=
  {α | (∀ p i j, 0 ≤ α p i j) ∧ (∀ p i, α p i i = 0)}

/-- Defining equality for `admissibleControlSet`. -/
theorem admissibleControlSet_def (I : Type*) [Fintype I] (T : ℝ) :
    admissibleControlSet I T = {α | (∀ p i j, 0 ≤ α p i j) ∧ (∀ p i, α p i i = 0)} := rfl

variable {I : Type*} [Fintype I] {T : ℝ}

/-- Every entry `|α p i j|` of a bounded continuous control map is bounded by its supremum norm. -/
theorem abs_controlMap_le_norm (α : ControlMap I T) (p : Set.Icc (0 : ℝ) T × ℝ) (i j : I) :
    |α p i j| ≤ ‖α‖ := by
  have h1 : |α p i j| ≤ ‖α p i‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (α p i) j
  have h2 : ‖α p i‖ ≤ ‖α p‖ := norm_le_pi_norm (α p) i
  exact (h1.trans h2).trans (BoundedContinuousFunction.norm_coe_le_norm α p)

/-- Equivalence characterizing `‖α‖ ≤ C` for `0 ≤ C` in terms of entrywise absolute bounds. -/
theorem norm_controlMap_le_iff {α : ControlMap I T} {C : ℝ} (hC : 0 ≤ C) :
    ‖α‖ ≤ C ↔ ∀ p i j, |α p i j| ≤ C := by
  constructor
  · intro hα p i j
    exact (abs_controlMap_le_norm α p i j).trans hα
  · intro h
    refine (BoundedContinuousFunction.norm_le hC).2 fun p ↦ ?_
    refine (pi_norm_le_iff_of_nonneg hC).2 fun i ↦ ?_
    refine (pi_norm_le_iff_of_nonneg hC).2 fun j ↦ ?_
    simpa only [Real.norm_eq_abs] using h p i j

/-- If every entry `|α p i j|` is bounded by `C ≥ 0`, then `‖α‖ ≤ C`. -/
theorem norm_controlMap_le {α : ControlMap I T} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p i j, |α p i j| ≤ C) : ‖α‖ ≤ C :=
  (norm_controlMap_le_iff hC).2 h

/-- Supremum-norm formula for `ControlMap I T` matching
`‖f‖_∞ = sup_{(i, t, j, θ)} |f_j(t, i, θ)|`. -/
theorem norm_controlMap_eq_iSup [Nonempty I] (α : ControlMap I T) :
    ‖α‖ = ⨆ p : Set.Icc (0 : ℝ) T × ℝ, ⨆ i : I, ⨆ j : I, |α p i j| := by
  rcases isEmpty_or_nonempty (Set.Icc (0 : ℝ) T × ℝ) with hEmpty | hNonempty
  · rw [BoundedContinuousFunction.norm_eq_zero_of_empty]
    simp
  · have : Nonempty (Set.Icc (0 : ℝ) T × ℝ) := hNonempty
    obtain ⟨p₀⟩ := hNonempty
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have hbdd_j (p : Set.Icc (0 : ℝ) T × ℝ) (i : I) :
        BddAbove (Set.range fun j : I ↦ |α p i j|) :=
      ⟨‖α‖, by rintro _ ⟨j, rfl⟩; exact abs_controlMap_le_norm α p i j⟩
    have hbdd_i (p : Set.Icc (0 : ℝ) T × ℝ) :
        BddAbove (Set.range fun i : I ↦ ⨆ j : I, |α p i j|) :=
      ⟨‖α‖, by rintro _ ⟨i, rfl⟩; exact ciSup_le fun j ↦ abs_controlMap_le_norm α p i j⟩
    have hbdd_p :
        BddAbove (Set.range fun p : Set.Icc (0 : ℝ) T × ℝ ↦ ⨆ i : I, ⨆ j : I, |α p i j|) :=
      ⟨‖α‖, by
        rintro _ ⟨p, rfl⟩
        exact ciSup_le fun i ↦ ciSup_le fun j ↦ abs_controlMap_le_norm α p i j⟩
    have hnn : 0 ≤ ⨆ p : Set.Icc (0 : ℝ) T × ℝ, ⨆ i : I, ⨆ j : I, |α p i j| := by
      refine le_trans (abs_nonneg (α p₀ i₀ i₀)) ?_
      exact (le_ciSup (hbdd_j p₀ i₀) i₀).trans
        ((le_ciSup (hbdd_i p₀) i₀).trans (le_ciSup hbdd_p p₀))
    refine le_antisymm ?_ ?_
    · refine norm_controlMap_le hnn fun p i j ↦ ?_
      exact (le_ciSup (hbdd_j p i) j).trans
        ((le_ciSup (hbdd_i p) i).trans (le_ciSup hbdd_p p))
    · exact ciSup_le fun p ↦ ciSup_le fun i ↦ ciSup_le fun j ↦ abs_controlMap_le_norm α p i j

@[simp, grind =]
theorem mem_admissibleControlSet_iff (α : ControlMap I T) :
    α ∈ admissibleControlSet I T ↔ (∀ p i j, 0 ≤ α p i j) ∧ (∀ p i, α p i i = 0) :=
  Iff.rfl

/-- An admissible control has nonnegative jump intensities everywhere. -/
theorem controlMap_nonneg {α : ControlMap I T} (hα : α ∈ admissibleControlSet I T)
    (p : Set.Icc (0 : ℝ) T × ℝ) (i j : I) : 0 ≤ α p i j :=
  ((mem_admissibleControlSet_iff α).1 hα).1 p i j

/-- An admissible control vanishes on diagonal transitions `i = i`. -/
theorem controlMap_diag {α : ControlMap I T} (hα : α ∈ admissibleControlSet I T)
    (p : Set.Icc (0 : ℝ) T × ℝ) (i : I) : α p i i = 0 :=
  ((mem_admissibleControlSet_iff α).1 hα).2 p i

/-- The zero control belongs to `admissibleControlSet I T`. -/
theorem zero_mem_admissibleControlSet : (0 : ControlMap I T) ∈ admissibleControlSet I T :=
  (mem_admissibleControlSet_iff _).2 ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩

/-- `admissibleControlSet I T` is closed under addition. -/
theorem add_mem_admissibleControlSet {α β : ControlMap I T}
    (hα : α ∈ admissibleControlSet I T) (hβ : β ∈ admissibleControlSet I T) :
    α + β ∈ admissibleControlSet I T :=
  (mem_admissibleControlSet_iff _).2
    ⟨fun p i j ↦ add_nonneg (controlMap_nonneg hα p i j) (controlMap_nonneg hβ p i j),
     fun p i ↦ by simp [controlMap_diag hα p i, controlMap_diag hβ p i]⟩

/-- `admissibleControlSet I T` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_admissibleControlSet {c : ℝ} (hc : 0 ≤ c) {α : ControlMap I T}
    (hα : α ∈ admissibleControlSet I T) : c • α ∈ admissibleControlSet I T :=
  (mem_admissibleControlSet_iff _).2
    ⟨fun p i j ↦ mul_nonneg hc (controlMap_nonneg hα p i j),
     fun p i ↦ by simp [controlMap_diag hα p i]⟩

/-- `admissibleControlSet I T` is convex in `ControlMap I T`. -/
theorem convex_admissibleControlSet : Convex ℝ (admissibleControlSet I T) := by
  intro α hα β hβ a b ha hb _
  exact add_mem_admissibleControlSet
    (smul_mem_admissibleControlSet ha hα) (smul_mem_admissibleControlSet hb hβ)

/-- `admissibleControlSet I T` is a closed subset of `ControlMap I T`. -/
theorem isClosed_admissibleControlSet : IsClosed (admissibleControlSet I T) := by
  have heval (p : Set.Icc (0 : ℝ) T × ℝ) (i j : I) :
      Continuous (fun α : ControlMap I T ↦ α p i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      ((continuous_apply p).comp BoundedContinuousFunction.continuous_coe))
  have hset : admissibleControlSet I T =
      (⋂ (p : Set.Icc (0 : ℝ) T × ℝ) (i : I) (j : I), {α : ControlMap I T | 0 ≤ α p i j}) ∩
      (⋂ (p : Set.Icc (0 : ℝ) T × ℝ) (i : I), {α : ControlMap I T | α p i i = 0}) := by
    ext α
    simp
  rw [hset]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun p ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (heval p i j)
  · exact isClosed_iInter fun p ↦ isClosed_iInter fun i ↦
      isClosed_eq (heval p i i) continuous_const

end ControlSpace

/-! ### 2. Discrete Mode Space, State Space, and Wasserstein Space -/

section StateSpace

/-- Type wrapper equipping an arbitrary discrete mode index type `I` with the discrete topology,
the top measurable space, and the `0`/`1` discrete metric without polluting instances on `I`. -/
def DiscreteIdx (I : Type*) : Type _ := I

/-- Canonical equivalence identifying `I` with `DiscreteIdx I`. -/
def equivDiscreteIdx (I : Type*) : I ≃ DiscreteIdx I := Equiv.refl I

/-- Defining equality for `equivDiscreteIdx`. -/
theorem equivDiscreteIdx_def (I : Type*) : equivDiscreteIdx I = Equiv.refl I := rfl

/-- Transfer `Fintype` structure from `I` to `DiscreteIdx I`. -/
instance instFintypeDiscreteIdx {I : Type*} [Fintype I] : Fintype (DiscreteIdx I) :=
  inferInstanceAs (Fintype I)

/-- Transfer `Countable` from `I` to `DiscreteIdx I`. -/
instance instCountableDiscreteIdx {I : Type*} [Countable I] : Countable (DiscreteIdx I) :=
  inferInstanceAs (Countable I)

/-- Transfer `DecidableEq` structure from `I` to `DiscreteIdx I`. -/
instance instDecidableEqDiscreteIdx {I : Type*} [DecidableEq I] : DecidableEq (DiscreteIdx I) :=
  inferInstanceAs (DecidableEq I)

/-- Transfer `Nonempty` from `I` to `DiscreteIdx I`. -/
instance instNonemptyDiscreteIdx {I : Type*} [Nonempty I] : Nonempty (DiscreteIdx I) :=
  inferInstanceAs (Nonempty I)

/-- Transfer `Inhabited` from `I` to `DiscreteIdx I`. -/
instance instInhabitedDiscreteIdx {I : Type*} [Inhabited I] : Inhabited (DiscreteIdx I) :=
  inferInstanceAs (Inhabited I)

/-- Discrete topology `⊥` on `DiscreteIdx I`. -/
instance instTopologicalSpaceDiscreteIdx {I : Type*} : TopologicalSpace (DiscreteIdx I) := ⊥

/-- Witness that `DiscreteIdx I` carries the discrete topology. -/
instance instDiscreteTopologyDiscreteIdx {I : Type*} : DiscreteTopology (DiscreteIdx I) := ⟨rfl⟩

/-- Top measurable space `⊤` on `DiscreteIdx I`. -/
instance instMeasurableSpaceDiscreteIdx {I : Type*} : MeasurableSpace (DiscreteIdx I) := ⊤

/-- Every subset of `DiscreteIdx I` is measurable. -/
instance instDiscreteMeasurableSpaceDiscreteIdx {I : Type*} :
    DiscreteMeasurableSpace (DiscreteIdx I) :=
  ⟨fun _ ↦ trivial⟩

/-- Discrete `0`/`1` metric space structure on `DiscreteIdx I`, compatible with its discrete
topology. -/
noncomputable instance instMetricSpaceDiscreteIdx {I : Type*} [DecidableEq I] :
    MetricSpace (DiscreteIdx I) :=
  MetricSpace.ofDistTopology
    (fun x y : DiscreteIdx I ↦ if x = y then 0 else 1)
    (fun x ↦ by simp)
    (fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm])
    (fun x y z ↦ by
      by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all)
    (fun s ↦ by
      refine ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩, fun _ ↦ isOpen_discrete s⟩
      split_ifs at hy with h
      · exact h ▸ hx
      · linarith)
    (fun x y h ↦ by
      split_ifs at h with heq
      · exact heq
      · linarith)

/-- `DiscreteIdx I` carries the discrete uniformity, hence is complete. -/
instance instDiscreteUniformityDiscreteIdx {I : Type*} [DecidableEq I] :
    DiscreteUniformity (DiscreteIdx I) := by
  rw [discreteUniformity_iff_setRelId_mem_uniformity, Metric.mem_uniformity_dist]
  refine ⟨1, zero_lt_one, fun {x y} hxy ↦ ?_⟩
  change (if x = y then (0 : ℝ) else 1) < 1 at hxy
  split_ifs at hxy with h
  · exact h
  · linarith

@[simp]
theorem dist_discreteIdx {I : Type*} [DecidableEq I] (x y : DiscreteIdx I) :
    dist x y = if x = y then 0 else 1 := rfl

@[simp]
theorem edist_discreteIdx {I : Type*} [DecidableEq I] (x y : DiscreteIdx I) :
    edist x y = if x = y then 0 else 1 := by
  rw [edist_dist, dist_discreteIdx]; split_ifs <;> simp

@[simp]
theorem nndist_discreteIdx {I : Type*} [DecidableEq I] (x y : DiscreteIdx I) :
    nndist x y = if x = y then 0 else 1 := by
  apply NNReal.eq; rw [← dist_nndist, dist_discreteIdx]; split_ifs <;> simp

@[simp]
theorem equivDiscreteIdx_forall {I : Type*} {P : DiscreteIdx I → Prop} :
    (∀ x, P x) ↔ ∀ i, P (equivDiscreteIdx I i) :=
  Iff.rfl

@[simp]
theorem equivDiscreteIdx_exists {I : Type*} {P : DiscreteIdx I → Prop} :
    (∃ x, P x) ↔ ∃ i, P (equivDiscreteIdx I i) :=
  Iff.rfl

/-- `DiscreteIdx I` is bounded since every two points are at distance at most `1`. -/
instance instBoundedSpaceDiscreteIdx {I : Type*} [DecidableEq I] :
    BoundedSpace (DiscreteIdx I) where
  bounded_univ := Metric.isBounded_iff.2 ⟨1, fun x _ y _ ↦ by
    rw [dist_discreteIdx]; split_ifs <;> norm_num⟩

/-- The `1`-Wasserstein space `\mathcal{P}_1(\mathcal{X})` on the state space
`\mathcal{X} = \mathrm{DiscreteIdx}\,I \times \mathbb{R}`. -/
abbrev WassersteinState (I : Type*) [DecidableEq I] :=
  TauCeti.WassersteinSpace 1 (DiscreteIdx I × ℝ)

/-- Separability of `WassersteinState I` for countable (in particular finite) discrete mode
space `I`. -/
instance instSeparableSpaceWassersteinState (I : Type*) [Countable I] [DecidableEq I] :
    TopologicalSpace.SeparableSpace (WassersteinState I) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  exact inferInstance

/-- Continuous paths `[0, T] → \mathcal{P}_1(\mathcal{X})` equipped with the uniform
Wasserstein metric `W_{‖·‖_∞}(m₁, m₂) = sup_{t ∈ [0, T]} W₁(m₁(t), m₂(t))`. -/
abbrev FlowLawPath (I : Type*) (T : ℝ) [Countable I] [DecidableEq I] :=
  ContinuousMap (Set.Icc (0 : ℝ) T) (WassersteinState I)

/-- The distance on `FlowLawPath I T` equals `⨆ t : Set.Icc (0 : ℝ) T, dist (m₁ t) (m₂ t)`. -/
theorem dist_flowLawPath_eq_iSup {I : Type*} [Countable I] [DecidableEq I] {T : ℝ}
    (m₁ m₂ : FlowLawPath I T) :
    dist m₁ m₂ = ⨆ t : Set.Icc (0 : ℝ) T, dist (m₁ t) (m₂ t) :=
  ContinuousMap.dist_eq_iSup

/-- Any probability measure on `DiscreteIdx I × ℝ` whose continuous coordinate stays a.e. inside
a closed bounded interval `[θ₀, θ₁]` has finite `1`-moment. -/
theorem hasFiniteMoment_one_of_ae_mem_Icc {I : Type*} [DecidableEq I]
    {μ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)} {θ₀ θ₁ : ℝ}
    (hμ : ∀ᵐ x ∂(μ : MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁) :
    TauCeti.HasFiniteMoment 1 (μ : MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
  obtain ⟨x₀⟩ :=
    MeasureTheory.nonempty_of_isProbabilityMeasure (μ : MeasureTheory.Measure (DiscreteIdx I × ℝ))
  have hbdd : Bornology.IsBounded ((Set.univ : Set (DiscreteIdx I)) ×ˢ Set.Icc θ₀ θ₁) :=
    (Bornology.IsBounded.all _).prod (Metric.isBounded_Icc θ₀ θ₁)
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hbdd
    (hμ.mono fun x hx ↦ ⟨Set.mem_univ _, hx⟩)

/-- Constructs an element of `WassersteinState I` from a probability measure on `DiscreteIdx I × ℝ`
whose continuous coordinate stays a.e. in `[θ₀, θ₁]`. -/
noncomputable def wassersteinStateOfAeMemIcc {I : Type*} [DecidableEq I]
    (μ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) {θ₀ θ₁ : ℝ}
    (hμ : ∀ᵐ x ∂(μ : MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁) :
    WassersteinState I :=
  TauCeti.WassersteinSpace.mk μ (hasFiniteMoment_one_of_ae_mem_Icc hμ)

@[simp]
theorem coe_wassersteinStateOfAeMemIcc {I : Type*} [DecidableEq I]
    (μ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) {θ₀ θ₁ : ℝ}
    (hμ : ∀ᵐ x ∂(μ : MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁) :
    (wassersteinStateOfAeMemIcc μ hμ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) = μ :=
  TauCeti.WassersteinSpace.coe_mk _ _

/-- Kantorovich–Rubinstein expectation bound on `WassersteinState I`: for any `K`-Lipschitz
function `h : DiscreteIdx I × ℝ → ℝ` with `0 ≤ K`, the difference of expectations under `μ` and `ν`
is bounded by `K * dist μ ν`. -/
theorem abs_integral_sub_le_dist_wassersteinState {I : Type*} [Countable I] [DecidableEq I]
    (μ ν : WassersteinState I) {h : DiscreteIdx I × ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hh : ∀ x y, |h x - h y| ≤ K * dist x y) :
    |∫ x, h x ∂((μ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) -
      ∫ x, h x ∂((ν : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))| ≤ K * dist μ ν := by
  let mμ : MeasureTheory.Measure (DiscreteIdx I × ℝ) :=
    ((μ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
      MeasureTheory.Measure (DiscreteIdx I × ℝ))
  let mν : MeasureTheory.Measure (DiscreteIdx I × ℝ) :=
    ((ν : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
      MeasureTheory.Measure (DiscreteIdx I × ℝ))
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · obtain ⟨x₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure mμ
    have hconst : ∀ x, h x = h x₀ := fun x ↦ by
      have h0 : |h x - h x₀| ≤ 0 := by simpa using hh x x₀
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
    simp [hconst]
  · let g : DiscreteIdx I × ℝ → ℝ := fun x ↦ K⁻¹ * h x
    have hg_lip : LipschitzWith 1 g := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      calc |K⁻¹ * h x - K⁻¹ * h y|
          = K⁻¹ * |h x - h y| := by rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 hK)]
        _ ≤ K⁻¹ * (K * dist x y) := mul_le_mul_of_nonneg_left (hh x y) (inv_nonneg.2 hK)
        _ = dist x y := by field_simp [hK_pos.ne']
    have hgμ : Integrable g mμ := μ.hasFiniteMoment.integrable_of_lipschitzWith hg_lip
    have hgν : Integrable g mν := ν.hasFiniteMoment.integrable_of_lipschitzWith hg_lip
    have hW_eq : TauCeti.wassersteinEDist 1 mμ mν = ENNReal.ofReal (dist μ ν) := by
      rw [← TauCeti.WassersteinSpace.edist_def, edist_dist]
    have hpos_diff : ∫ x, g x ∂mμ - ∫ x, g x ∂mν ≤ dist μ ν := by
      have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip hgμ hgν
      rw [hW_eq] at h1
      exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 h1
    have hneg_diff : ∫ x, g x ∂mν - ∫ x, g x ∂mμ ≤ dist μ ν := by
      have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        hg_lip.neg hgμ.neg hgν.neg
      simp only [Pi.neg_apply, integral_neg, neg_sub_neg] at h1
      rw [hW_eq] at h1
      exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 h1
    have habs_g : |∫ x, g x ∂mμ - ∫ x, g x ∂mν| ≤ dist μ ν :=
      abs_sub_le_iff.2 ⟨hpos_diff, hneg_diff⟩
    have hg_eq : ∫ x, g x ∂mμ - ∫ x, g x ∂mν = K⁻¹ * (∫ x, h x ∂mμ - ∫ x, h x ∂mν) := by
      simp only [g, integral_const_mul, ← mul_sub]
    rw [hg_eq, abs_mul, abs_of_nonneg (inv_nonneg.2 hK)] at habs_g
    calc |∫ x, h x ∂mμ - ∫ x, h x ∂mν|
        = K * (K⁻¹ * |∫ x, h x ∂mμ - ∫ x, h x ∂mν|) := by field_simp [hK_pos.ne']
      _ ≤ K * dist μ ν := mul_le_mul_of_nonneg_left habs_g hK

end StateSpace

/-! ### 3. Deterministic Drift Field and Characteristic ODE Flow -/

section DriftAndFlow

/-- A deterministic drift field `b : ℝ → I → ℝ → ℝ` on `[0, T]` with Lipschitz constant `K_b`:
`K_b ≥ 0`, `(t, θ) ↦ b t i θ` is jointly continuous on `[0, T] × ℝ` for every mode `i`, and
`θ ↦ b t i θ` is globally `K_b`-Lipschitz uniformly in `(t, i) ∈ [0, T] × I`. -/
def IsDriftField {I : Type*} (b : ℝ → I → ℝ → ℝ) (T K_b : ℝ) : Prop :=
  0 ≤ K_b ∧
  (∀ i, ContinuousOn (fun p : ℝ × ℝ ↦ b p.1 i p.2) (Set.Icc 0 T ×ˢ Set.univ)) ∧
  ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ θ₁ θ₂, |b t i θ₁ - b t i θ₂| ≤ K_b * |θ₁ - θ₂|

/-- Defining equality for `IsDriftField`. -/
theorem isDriftField_def {I : Type*} (b : ℝ → I → ℝ → ℝ) (T K_b : ℝ) :
    IsDriftField b T K_b =
      (0 ≤ K_b ∧
      (∀ i, ContinuousOn (fun p : ℝ × ℝ ↦ b p.1 i p.2) (Set.Icc 0 T ×ˢ Set.univ)) ∧
      ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ θ₁ θ₂, |b t i θ₁ - b t i θ₂| ≤ K_b * |θ₁ - θ₂|) := rfl

@[simp, grind =]
theorem isDriftField_iff {I : Type*} (b : ℝ → I → ℝ → ℝ) (T K_b : ℝ) :
    IsDriftField b T K_b ↔
      0 ≤ K_b ∧
      (∀ i, ContinuousOn (fun p : ℝ × ℝ ↦ b p.1 i p.2) (Set.Icc 0 T ×ˢ Set.univ)) ∧
      ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ θ₁ θ₂, |b t i θ₁ - b t i θ₂| ≤ K_b * |θ₁ - θ₂| :=
  Iff.rfl

/-- Nonnegativity of the Lipschitz constant of a drift field. -/
theorem IsDriftField.nonneg {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) : 0 ≤ K_b :=
  hb.1

/-- Joint continuity of `(t, θ) ↦ b t i θ` on `[0, T] × ℝ` for each mode `i`. -/
theorem IsDriftField.continuousOn {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) (i : I) :
    ContinuousOn (fun p : ℝ × ℝ ↦ b p.1 i p.2) (Set.Icc 0 T ×ˢ Set.univ) :=
  hb.2.1 i

/-- Uniform spatial Lipschitz bound for a drift field on `[0, T]`. -/
theorem IsDriftField.lipschitz {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) (i : I) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (θ₁ θ₂ : ℝ) :
    |b t i θ₁ - b t i θ₂| ≤ K_b * |θ₁ - θ₂| :=
  hb.2.2 i t ht θ₁ θ₂

/-- Norm-form spatial Lipschitz bound for a drift field on `[0, T]`. -/
private theorem IsDriftField.norm_lipschitz {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) (i : I) :
    ∀ t ∈ Set.Icc 0 T, ∀ x y : ℝ, ‖b t i x - b t i y‖ ≤ K_b * ‖x - y‖ := fun t ht x y ↦ by
  simpa only [Real.norm_eq_abs] using hb.lipschitz i ht x y

/-- Canonical characteristic ODE flow `ϕ_{τ, θ}(i, t)` solving `∂_t ϕ_{τ, θ}(i, t) = b t i (...)`
on `[0, T]` with initial condition `ϕ_{τ, θ}(i, τ) = θ`. -/
noncomputable def charFlow {I : Type*} (b : ℝ → I → ℝ → ℝ) (T : ℝ) (i : I) (τ θ t : ℝ) : ℝ :=
  ODE.nonautFlow (fun s x ↦ b s i x) 0 T τ θ t

/-- Defining equality for `charFlow`. -/
theorem charFlow_def {I : Type*} (b : ℝ → I → ℝ → ℝ) (T : ℝ) (i : I) (τ θ t : ℝ) :
    charFlow b T i τ θ t = ODE.nonautFlow (fun s x ↦ b s i x) 0 T τ θ t := rfl

@[simp, grind =]
theorem charFlow_init {I : Type*} (b : ℝ → I → ℝ → ℝ) {T τ : ℝ} (hτ : τ ∈ Set.Icc 0 T)
    (i : I) (θ : ℝ) : charFlow b T i τ θ τ = θ :=
  ODE.nonautFlow_init (fun s x ↦ b s i x) hτ θ

/-- Continuity of `t ↦ charFlow b T i τ θ t` on `[0, T]`. -/
theorem continuousOn_charFlow {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) (i : I) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) (θ : ℝ) :
    ContinuousOn (charFlow b T i τ θ) (Set.Icc 0 T) :=
  ODE.continuousOn_nonautFlow hτ (hb.continuousOn i) (hb.norm_lipschitz i) θ

/-- Picard integral equation for `charFlow b T i τ θ` on `[0, T]`. -/
theorem charFlow_eq_integral {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) (i : I) {τ t : ℝ} (hτ : τ ∈ Set.Icc 0 T)
    (ht : t ∈ Set.Icc 0 T) (θ : ℝ) :
    charFlow b T i τ θ t = θ + ∫ s in τ..t, b s i (charFlow b T i τ θ s) :=
  ODE.nonautFlow_eq_integral hτ (hb.continuousOn i) (hb.norm_lipschitz i) θ ht

/-- Within-interval derivative of `charFlow b T i τ θ` at every `t ∈ [0, T]`. -/
theorem hasDerivWithinAt_charFlow {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) (i : I) {τ t : ℝ} (hτ : τ ∈ Set.Icc 0 T)
    (ht : t ∈ Set.Icc 0 T) (θ : ℝ) :
    HasDerivWithinAt (charFlow b T i τ θ) (b t i (charFlow b T i τ θ t)) (Set.Icc 0 T) t :=
  ODE.hasDerivWithinAt_nonautFlow hτ (hb.continuousOn i) (hb.norm_lipschitz i) θ ht

/-- Interior derivative of `charFlow b T i τ θ` at every `t ∈ (0, T)`. -/
theorem hasDerivAt_charFlow {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) (i : I) {τ t : ℝ} (hτ : τ ∈ Set.Icc 0 T)
    (ht : t ∈ Set.Ioo 0 T) (θ : ℝ) :
    HasDerivAt (charFlow b T i τ θ) (b t i (charFlow b T i τ θ t)) t :=
  ODE.hasDerivAt_nonautFlow hτ (hb.continuousOn i) (hb.norm_lipschitz i) θ ht

/-- Uniqueness of characteristic curves from interior derivatives on `(0, T)`. -/
theorem eq_charFlow_of_hasDerivAt {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) (i : I) {τ θ : ℝ} (hτ : τ ∈ Set.Icc 0 T) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 T)) (hγ_init : γ τ = θ)
    (hγ_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt γ (b t i (γ t)) t) :
    Set.EqOn γ (charFlow b T i τ θ) (Set.Icc 0 T) :=
  ODE.eq_nonautFlow_of_hasDerivAt hτ (hb.continuousOn i) (hb.norm_lipschitz i)
    hγ_cont hγ_init hγ_deriv

/-- Uniqueness of characteristic curves from within-interval derivatives on `[0, T]`. -/
theorem eq_charFlow_of_hasDerivWithinAt {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) (i : I) {τ θ : ℝ} (hτ : τ ∈ Set.Icc 0 T) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 T)) (hγ_init : γ τ = θ)
    (hγ_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ (b t i (γ t)) (Set.Icc 0 T) t) :
    Set.EqOn γ (charFlow b T i τ θ) (Set.Icc 0 T) :=
  ODE.eq_nonautFlow_of_hasDerivWithinAt hτ (hb.continuousOn i) (hb.norm_lipschitz i)
    hγ_cont hγ_init hγ_deriv

/-- Flow cocycle property: `ϕ_{s, ϕ_{τ, θ}(i, s)}(i, t) = ϕ_{τ, θ}(i, t)` on `[0, T]`. -/
theorem charFlow_comp {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) (i : I) {τ s t : ℝ} (hτ : τ ∈ Set.Icc 0 T)
    (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (θ : ℝ) :
    charFlow b T i s (charFlow b T i τ θ s) t = charFlow b T i τ θ t :=
  ODE.nonautFlow_comp hτ hs ht (hb.continuousOn i) (hb.norm_lipschitz i) θ

/-- Inverse flow property: `ϕ_{s, ϕ_{τ, θ}(i, s)}(i, τ) = θ` on `[0, T]`. -/
theorem charFlow_inv {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) (i : I) {τ s : ℝ} (hτ : τ ∈ Set.Icc 0 T)
    (hs : s ∈ Set.Icc 0 T) (θ : ℝ) :
    charFlow b T i s (charFlow b T i τ θ s) τ = θ :=
  ODE.nonautFlow_inv hτ hs (hb.continuousOn i) (hb.norm_lipschitz i) θ

/-- Grönwall Lipschitz estimate for `charFlow` with respect to initial state `θ`. -/
theorem dist_charFlow_self_le {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) (i : I) {τ t : ℝ} (hτ : τ ∈ Set.Icc 0 T)
    (ht : t ∈ Set.Icc 0 T) (θ₁ θ₂ : ℝ) :
    dist (charFlow b T i τ θ₁ t) (charFlow b T i τ θ₂ t) ≤
      dist θ₁ θ₂ * Real.exp (K_b * |t - τ|) :=
  ODE.dist_nonautFlow_self_le hτ ht (hb.continuousOn i) (hb.norm_lipschitz i) θ₁ θ₂

/-- Joint continuity of `((τ, t), θ) ↦ charFlow b T i τ θ t` on `([0, T] × [0, T]) × ℝ`. -/
theorem continuousOn_charFlow_triple {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b : ℝ}
    (hb : IsDriftField b T K_b) (i : I) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ charFlow b T i p.1.1 p.2 p.1.2)
      ((Set.Icc 0 T ×ˢ Set.Icc 0 T) ×ˢ Set.univ) := by
  rintro ⟨⟨τ₀, t₀⟩, θ₀⟩ ⟨⟨hτ₀, ht₀⟩, _⟩
  have hT : 0 ≤ T := hτ₀.1.trans hτ₀.2
  have hb_cont_t : ContinuousOn (fun s : ℝ ↦ b s i θ₀) (Set.Icc 0 T) :=
    (hb.continuousOn i).comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hs, Set.mem_univ _⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hb_cont_t
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hM_bound : ∀ s ∈ Set.Icc 0 T, |b s i θ₀| ≤ M := fun s hs ↦
    le_trans (by simpa only [Real.norm_eq_abs] using hM₀ s hs) (le_max_left M₀ 0)
  have hbase_bound : ∀ τ ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      |charFlow b T i τ θ₀ s - θ₀| ≤ Real.exp ((M + K_b) * T) := fun τ hτ s hs ↦ by
    have hgr := TauCeti.norm_le_exp_of_affine_deriv_bound
      (f := fun r ↦ charFlow b T i τ θ₀ r - θ₀) (a := 0) (b := T) (t₀ := τ)
      (C := M) (K := K_b) (D := 0) hτ
      ((continuousOn_charFlow hb i hτ θ₀).sub continuousOn_const)
      (fun r hr ↦ ((hasDerivAt_charFlow hb i hτ hr θ₀).sub_const θ₀).differentiableAt)
      hM hb.nonneg (by simp [charFlow_init b hτ])
      (fun r hr ↦ by
        have hderiv : deriv (fun u ↦ charFlow b T i τ θ₀ u - θ₀) r =
            b r i (charFlow b T i τ θ₀ r) :=
          ((hasDerivAt_charFlow hb i hτ hr θ₀).sub_const θ₀).deriv
        rw [hderiv, Real.norm_eq_abs, Real.norm_eq_abs]
        have hrIcc := Ioo_subset_Icc_self hr
        calc |b r i (charFlow b T i τ θ₀ r)|
            = |(b r i (charFlow b T i τ θ₀ r) - b r i θ₀) + b r i θ₀| := by ring_nf
          _ ≤ |b r i (charFlow b T i τ θ₀ r) - b r i θ₀| + |b r i θ₀| := abs_add_le _ _
          _ ≤ K_b * |charFlow b T i τ θ₀ r - θ₀| + M :=
              add_le_add (hb.lipschitz i hrIcc _ _) (hM_bound r hrIcc)
          _ = M + K_b * |charFlow b T i τ θ₀ r - θ₀| := add_comm _ _)
      s hs
    rw [max_eq_right zero_le_one, one_mul, Real.norm_eq_abs] at hgr
    refine hgr.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (add_nonneg hM hb.nonneg)))
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, hτ.1, hτ.2]
  set R : ℝ := Real.exp (K_b * T) + Real.exp ((M + K_b) * T)
  set B : ℝ := K_b * R + M
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hb.nonneg (by positivity)) hM
  have hflow_bound : ∀ τ ∈ Set.Icc 0 T, ∀ θ, |θ - θ₀| ≤ 1 →
      ∀ s ∈ Set.Icc 0 T, |b s i (charFlow b T i τ θ s)| ≤ B := fun τ hτ θ hθ s hs ↦ by
    have hdiff1 : |charFlow b T i τ θ s - charFlow b T i τ θ₀ s| ≤ Real.exp (K_b * T) := by
      have hd := dist_charFlow_self_le hb i hτ hs θ θ₀
      simp only [Real.dist_eq] at hd
      refine hd.trans ?_
      calc |θ - θ₀| * Real.exp (K_b * |s - τ|)
          ≤ 1 * Real.exp (K_b * T) := by
            refine mul_le_mul hθ (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hb.nonneg))
              (Real.exp_pos _).le zero_le_one
            rw [abs_le]
            constructor <;> linarith [hs.1, hs.2, hτ.1, hτ.2]
        _ = Real.exp (K_b * T) := one_mul _
    have hdiff : |charFlow b T i τ θ s - θ₀| ≤ R := by
      have htri := abs_add_le (charFlow b T i τ θ s - charFlow b T i τ θ₀ s)
        (charFlow b T i τ θ₀ s - θ₀)
      rw [sub_add_sub_cancel] at htri
      linarith [hbase_bound τ hτ s hs]
    have htri := abs_add_le (b s i (charFlow b T i τ θ s) - b s i θ₀) (b s i θ₀)
    rw [sub_add_cancel] at htri
    have hlip := hb.lipschitz i hs (charFlow b T i τ θ s) θ₀
    have hm := hM_bound s hs
    have hk := mul_le_mul_of_nonneg_left hdiff hb.nonneg
    linarith
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δt, hδt_pos, hδt⟩ := Metric.continuousWithinAt_iff.1
    ((continuousOn_charFlow hb i hτ₀ θ₀).continuousWithinAt ht₀) (ε / 2) (half_pos hε)
  set C_lip : ℝ := (B + 1) * Real.exp (K_b * T)
  have hC_lip_pos : 0 < C_lip := mul_pos (add_pos_of_nonneg_of_pos hB zero_lt_one) (Real.exp_pos _)
  set δ : ℝ := min 1 (min δt (ε / (2 * C_lip)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδt_pos (div_pos hε (by positivity)))
  refine ⟨δ, hδ_pos, fun {p} hp hdist ↦ ?_⟩
  rcases p with ⟨⟨τ, t⟩, θ⟩
  have hτ : τ ∈ Set.Icc 0 T := hp.1.1
  have ht : t ∈ Set.Icc 0 T := hp.1.2
  have hdist_τ : |τ - τ₀| < δ := by
    simpa only [Real.dist_eq] using
      ((le_max_left (dist τ τ₀) (dist t t₀)).trans (le_max_left _ (dist θ θ₀))).trans_lt hdist
  have hdist_t : dist t t₀ < δt :=
    ((le_max_right (dist τ τ₀) (dist t t₀)).trans (le_max_left _ (dist θ θ₀))).trans_lt
      (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hdist_θ : |θ - θ₀| < δ := by
    simpa only [Real.dist_eq] using (le_max_right (dist (τ, t) (τ₀, t₀)) (dist θ θ₀)).trans_lt hdist
  have hθ_one : |θ - θ₀| ≤ 1 := hdist_θ.le.trans (min_le_left _ _)
  have hint_bound : |charFlow b T i τ θ τ₀ - θ| ≤ B * |τ₀ - τ| := by
    rw [charFlow_eq_integral hb i hτ hτ₀ θ, add_sub_cancel_left]
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ b s i (charFlow b T i τ θ s)) (a := τ) (b := τ₀) (C := B) fun s hs ↦ by
        simpa only [Real.norm_eq_abs] using
          hflow_bound τ hτ θ hθ_one s (Set.uIcc_subset_Icc hτ hτ₀ (Set.uIoc_subset_uIcc hs))
  have htermA : |charFlow b T i τ θ t - charFlow b T i τ₀ θ₀ t| ≤ C_lip * δ := by
    rw [← charFlow_comp hb i hτ hτ₀ ht θ]
    have hd := dist_charFlow_self_le hb i hτ₀ ht (charFlow b T i τ θ τ₀) θ₀
    simp only [Real.dist_eq] at hd
    have hexp_le : Real.exp (K_b * |t - τ₀|) ≤ Real.exp (K_b * T) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hb.nonneg)
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hτ₀.1, hτ₀.2]
    have hinit_diff : |charFlow b T i τ θ τ₀ - θ₀| ≤ (B + 1) * δ := by
      have htri := abs_add_le (charFlow b T i τ θ τ₀ - θ) (θ - θ₀)
      rw [sub_add_sub_cancel] at htri
      rw [abs_sub_comm τ₀ τ] at hint_bound
      linarith [mul_le_mul_of_nonneg_left hdist_τ.le hB]
    calc |charFlow b T i τ₀ (charFlow b T i τ θ τ₀) t - charFlow b T i τ₀ θ₀ t|
        ≤ |charFlow b T i τ θ τ₀ - θ₀| * Real.exp (K_b * |t - τ₀|) := hd
      _ ≤ ((B + 1) * δ) * Real.exp (K_b * T) :=
          mul_le_mul hinit_diff hexp_le (Real.exp_pos _).le (mul_nonneg (by positivity) hδ_pos.le)
      _ = C_lip * δ := by simp only [C_lip]; ring
  have htermA_half : |charFlow b T i τ θ t - charFlow b T i τ₀ θ₀ t| ≤ ε / 2 := by
    have hδ_eps : δ ≤ ε / (2 * C_lip) := (min_le_right _ _).trans (min_le_right _ _)
    calc |charFlow b T i τ θ t - charFlow b T i τ₀ θ₀ t| ≤ C_lip * δ := htermA
      _ ≤ C_lip * (ε / (2 * C_lip)) := mul_le_mul_of_nonneg_left hδ_eps hC_lip_pos.le
      _ = ε / 2 := by field_simp [hC_lip_pos.ne']
  have htermB : |charFlow b T i τ₀ θ₀ t - charFlow b T i τ₀ θ₀ t₀| < ε / 2 := by
    simpa only [Real.dist_eq] using hδt ht hdist_t
  rw [Real.dist_eq]
  have htri := abs_add_le (charFlow b T i τ θ t - charFlow b T i τ₀ θ₀ t)
    (charFlow b T i τ₀ θ₀ t - charFlow b T i τ₀ θ₀ t₀)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- Lower-barrier comparison for `charFlow`: if `0 ≤ b s i θ₀` on `[0, T]` and `θ₀ ≤ θ`, then
`θ₀ ≤ charFlow b T i τ θ t` for all `τ ≤ t` in `[0, T]`. -/
theorem charFlow_ge_of_nonneg {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b θ₀ : ℝ}
    (hb : IsDriftField b T K_b) (i : I) (hbdry : ∀ s ∈ Set.Icc 0 T, 0 ≤ b s i θ₀)
    {τ t θ : ℝ} (hτ : τ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (hτt : τ ≤ t) (hθ : θ₀ ≤ θ) :
    θ₀ ≤ charFlow b T i τ θ t := by
  have hbarrier : ∀ ε > 0, ∀ s ∈ Set.Icc τ T,
      θ₀ - ε * Real.exp ((K_b + 1) * (s - τ)) < charFlow b T i τ θ s := by
    intro ε hε
    let ψ : ℝ → ℝ := fun s ↦ θ₀ - ε * Real.exp ((K_b + 1) * (s - τ))
    let γ : ℝ → ℝ := charFlow b T i τ θ
    let S : Set ℝ := {s ∈ Set.Icc τ T | γ s ≤ ψ s}
    have hS_closed : IsClosed S := by
      have hsub : Set.Icc τ T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hτ.1 le_rfl
      have hdiff_cont : ContinuousOn (fun s ↦ γ s - ψ s) (Set.Icc τ T) :=
        ((continuousOn_charFlow hb i hτ θ).mono hsub).sub (by fun_prop)
      have hS_eq : S = Set.Icc τ T ∩ (fun s ↦ γ s - ψ s) ⁻¹' Set.Iic 0 := by ext s; simp [S]
      rw [hS_eq]; exact hdiff_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    by_contra hnot
    push Not at hnot
    obtain ⟨s₁, hs₁, hγs₁⟩ := hnot
    set s₀ : ℝ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem ⟨s₁, hs₁, hγs₁⟩ ⟨τ, fun _ h ↦ h.1.1⟩
    have hs₀_Icc : s₀ ∈ Set.Icc τ T := hs₀_mem.1
    have hγs₀_le : γ s₀ ≤ ψ s₀ := hs₀_mem.2
    have hs₀_ne_τ : s₀ ≠ τ := fun hs₀_eq ↦ by
      rw [hs₀_eq] at hγs₀_le
      have hinit : γ τ = θ := charFlow_init b hτ i θ
      have hψτ : ψ τ = θ₀ - ε := by simp [ψ]
      linarith
    have hτ_lt_s₀ : τ < s₀ := lt_of_le_of_ne hs₀_Icc.1 (Ne.symm hs₀_ne_τ)
    have hlt_before : ∀ s ∈ Set.Ico τ s₀, ψ s < γ s := fun s hs ↦ by
      by_contra hle; push Not at hle
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨τ, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hs₀_Icc.2⟩, hle⟩)
    have hγs₀_ge : ψ s₀ ≤ γ s₀ := by
      have hs₀_cl : s₀ ∈ closure (Set.Ico τ s₀) := by
        rw [closure_Ico hτ_lt_s₀.ne]; exact ⟨hτ_lt_s₀.le, le_rfl⟩
      have hγ_cont : ContinuousWithinAt γ (Set.Ico τ s₀) s₀ :=
        ((continuousOn_charFlow hb i hτ θ).continuousWithinAt
          ⟨hτ.1.trans hs₀_Icc.1, hs₀_Icc.2⟩).mono
          (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc hτ.1 hs₀_Icc.2))
      exact ContinuousWithinAt.closure_le hs₀_cl (by fun_prop) hγ_cont
        fun s hs ↦ (hlt_before s hs).le
    have hγs₀_eq : γ s₀ = ψ s₀ := le_antisymm hγs₀_le hγs₀_ge
    have hs₀_0T : s₀ ∈ Set.Icc 0 T := ⟨hτ.1.trans hs₀_Icc.1, hs₀_Icc.2⟩
    have hψ_deriv : HasDerivAt ψ (-(K_b + 1) * ε * Real.exp ((K_b + 1) * (s₀ - τ))) s₀ := by
      have h1 : HasDerivAt (fun s ↦ (K_b + 1) * (s - τ)) (K_b + 1) s₀ := by
        simpa using ((hasDerivAt_id s₀).sub_const τ).const_mul (K_b + 1)
      convert (h1.exp.const_mul ε).const_sub θ₀ using 1; ring
    have hdiff_deriv : HasDerivWithinAt (fun s ↦ γ s - ψ s)
        (b s₀ i (γ s₀) - (-(K_b + 1) * ε * Real.exp ((K_b + 1) * (s₀ - τ))))
        (Set.Ioo τ s₀) s₀ :=
      ((hasDerivWithinAt_charFlow hb i hτ hs₀_0T θ).sub hψ_deriv.hasDerivWithinAt).mono
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hτ.1 hs₀_0T.2))
    have hslope_tend : Tendsto (slope (fun s ↦ γ s - ψ s) s₀) (𝓝[<] s₀)
        (𝓝 (b s₀ i (γ s₀) - (-(K_b + 1) * ε * Real.exp ((K_b + 1) * (s₀ - τ))))) := by
      have hmem : Set.Ioo τ s₀ \ {s₀} ∈ 𝓝[<] s₀ :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT hτ_lt_s₀) fun s hs ↦ ⟨hs, hs.2.ne⟩
      exact (hasDerivWithinAt_iff_tendsto_slope.1 hdiff_deriv).mono_left (nhdsWithin_le_iff.2 hmem)
    have hslope_nonpos : ∀ᶠ s in 𝓝[<] s₀, slope (fun s ↦ γ s - ψ s) s₀ s ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT hτ_lt_s₀] with s hs
      have hs_pos : 0 < γ s - ψ s := sub_pos.2 (hlt_before s (Set.Ioo_subset_Ico_self hs))
      rw [slope_def_field, sub_eq_zero.2 hγs₀_eq, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos hs_pos.le (sub_neg.2 hs.2).le
    have hd_nonpos := le_of_tendsto hslope_tend hslope_nonpos
    have hbd_lip : |b s₀ i (ψ s₀) - b s₀ i θ₀| ≤ K_b * (ε * Real.exp ((K_b + 1) * (s₀ - τ))) := by
      have hl := hb.lipschitz i hs₀_0T (ψ s₀) θ₀
      have hdist : |ψ s₀ - θ₀| = ε * Real.exp ((K_b + 1) * (s₀ - τ)) := by
        simp only [ψ, sub_sub_cancel_left, abs_neg]
        exact abs_of_pos (mul_pos hε (Real.exp_pos _))
      rwa [hdist] at hl
    have hb_lower : -(K_b * (ε * Real.exp ((K_b + 1) * (s₀ - τ)))) ≤ b s₀ i (ψ s₀) := by
      have h0 : 0 ≤ b s₀ i θ₀ := hbdry s₀ hs₀_0T
      linarith [(abs_le.1 hbd_lip).1]
    rw [hγs₀_eq] at hd_nonpos
    linarith [mul_pos hε (Real.exp_pos ((K_b + 1) * (s₀ - τ)))]
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (θ₀ - charFlow b T i τ θ t) / (2 * Real.exp ((K_b + 1) * (t - τ)))
  have hε : 0 < ε := div_pos (sub_pos.2 hlt) (by positivity)
  have h1 := hbarrier ε hε t ⟨hτt, ht.2⟩
  have h2 : θ₀ - ε * Real.exp ((K_b + 1) * (t - τ)) = (θ₀ + charFlow b T i τ θ t) / 2 := by
    simp only [ε]
    have hexp : Real.exp ((K_b + 1) * (t - τ)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexp]; ring
  linarith

/-- Upper-barrier comparison for `charFlow`: if `b s i θ₁ ≤ 0` on `[0, T]` and `θ ≤ θ₁`, then
`charFlow b T i τ θ t ≤ θ₁` for all `τ ≤ t` in `[0, T]`. -/
theorem charFlow_le_of_nonpos {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b θ₁ : ℝ}
    (hb : IsDriftField b T K_b) (i : I) (hbdry : ∀ s ∈ Set.Icc 0 T, b s i θ₁ ≤ 0)
    {τ t θ : ℝ} (hτ : τ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (hτt : τ ≤ t) (hθ : θ ≤ θ₁) :
    charFlow b T i τ θ t ≤ θ₁ := by
  let b' : ℝ → I → ℝ → ℝ := fun s j x ↦ -b s j (-x)
  have hb' : IsDriftField b' T K_b := by
    refine (isDriftField_iff b' T K_b).2 ⟨hb.nonneg, fun j ↦ ?_, fun j s hs x y ↦ ?_⟩
    · have hc : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, -p.2)) (Set.Icc 0 T ×ˢ Set.univ) :=
        continuousOn_fst.prodMk continuousOn_snd.neg
      exact ((hb.continuousOn j).comp hc (fun p (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ) ↦
        ⟨hp.1, Set.mem_univ _⟩)).neg
    · simp only [b', neg_sub_neg]
      rw [abs_sub_comm (b s j (-y)) (b s j (-x))]
      simpa only [neg_sub_neg, abs_sub_comm y x] using hb.lipschitz j hs (-x) (-y)
  have hbdry' : ∀ s ∈ Set.Icc 0 T, 0 ≤ b' s i (-θ₁) := fun s hs ↦ by
    simpa [b'] using neg_nonneg.2 (hbdry s hs)
  have hge := charFlow_ge_of_nonneg hb' i hbdry' hτ ht hτt (neg_le_neg hθ)
  have heq : Set.EqOn (fun s ↦ -charFlow b T i τ θ s) (charFlow b' T i τ (-θ)) (Set.Icc 0 T) :=
    eq_charFlow_of_hasDerivAt hb' i hτ ((continuousOn_charFlow hb i hτ θ).neg)
      (by simp [charFlow_init b hτ])
      (fun s hs ↦ by
        have hd : HasDerivAt (fun r ↦ -charFlow b T i τ θ r)
            (-b s i (charFlow b T i τ θ s)) s :=
          (hasDerivAt_charFlow hb i hτ hs θ).neg
        simpa [b'] using hd)
  rw [← heq ht] at hge
  exact neg_le_neg_iff.1 hge

/-- **Forward invariance of `[θ₀, θ₁]`** under the characteristic flow: if `b` is a drift field
pointing inward at the endpoints (`0 ≤ b t i θ₀` and `b t i θ₁ ≤ 0` for all `t ∈ [0, T]`), then
any characteristic trajectory starting at `θ ∈ [θ₀, θ₁]` at time `τ ∈ [0, T]` remains in
`[θ₀, θ₁]` for all `t ∈ [τ, T]`. -/
theorem charFlow_mem_Icc {I : Type*} {b : ℝ → I → ℝ → ℝ} {T K_b θ₀ θ₁ : ℝ}
    (hb : IsDriftField b T K_b) (i : I)
    (hbdry : ∀ t ∈ Set.Icc 0 T, 0 ≤ b t i θ₀ ∧ b t i θ₁ ≤ 0)
    {τ t θ : ℝ} (hτ : τ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (hτt : τ ≤ t)
    (hθ : θ ∈ Set.Icc θ₀ θ₁) :
    charFlow b T i τ θ t ∈ Set.Icc θ₀ θ₁ :=
  ⟨charFlow_ge_of_nonneg hb i (fun s hs ↦ (hbdry s hs).1) hτ ht hτt hθ.1,
   charFlow_le_of_nonpos hb i (fun s hs ↦ (hbdry s hs).2) hτ ht hτt hθ.2⟩

end DriftAndFlow

/-! ### 4. $L^2([0, T])$ Space Carrier -/

section L2Space

/-- The real Hilbert space `L²([0, T])` with respect to Lebesgue measure restricted to `[0, T]`. -/
abbrev L2Interval (T : ℝ) :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T))

/-- `L2Interval T` has a second-countable topology. -/
noncomputable instance instSecondCountableTopologyL2Interval (T : ℝ) :
    SecondCountableTopology (L2Interval T) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  exact inferInstance

/-- `L2Interval T` is a separable space. -/
noncomputable instance instSeparableSpaceL2Interval (T : ℝ) :
    TopologicalSpace.SeparableSpace (L2Interval T) :=
  inferInstance

/-- `L2Interval T` has a second-countable topology. -/
theorem secondCountableTopology_l2Interval (T : ℝ) :
    SecondCountableTopology (L2Interval T) :=
  inferInstance

/-- `L2Interval T` is a separable Hilbert space. -/
theorem separableSpace_l2Interval (T : ℝ) :
    TopologicalSpace.SeparableSpace (L2Interval T) :=
  inferInstance

/-- Any a.e. strongly measurable function `g : ℝ → ℝ` uniformly bounded on `[0, T]` belongs to
`L²([0, T])`. -/
theorem memLp_two_Icc_of_bdd {T C : ℝ} {g : ℝ → ℝ}
    (hg_meas : MeasureTheory.AEStronglyMeasurable g
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)))
    (hg_bdd : ∀ t ∈ Set.Icc 0 T, |g t| ≤ C) :
    MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)) := by
  refine MeasureTheory.MemLp.of_bound hg_meas C ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
  simpa only [Real.norm_eq_abs] using hg_bdd t ht

/-- Helper converting a uniform a.e. bound on `L2Interval T` into `‖u‖ ≤ √(max T 0) * C`. -/
private theorem norm_l2Interval_le_of_ae_bound {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    {u : L2Interval T} (hu : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)), ‖u t‖ ≤ C) :
    ‖u‖ ≤ Real.sqrt (max T 0) * C := by
  have hbound := MeasureTheory.Lp.norm_le_of_ae_bound hC hu
  have hmeas :
      (MeasureTheory.measureUnivNNReal
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)) : ℝ) = max T 0 := by
    rw [MeasureTheory.measureUnivNNReal, ENNReal.coe_toNNReal_eq_toReal,
      MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hT, max_eq_left hT]
  rwa [hmeas, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at hbound

/-- `L²([0, T])` norm bound for an a.e. strongly measurable function uniformly bounded by `C` on
`[0, T]`: `‖hg.toLp g‖ ≤ √(max T 0) * C`. -/
theorem norm_toLp_Icc_le {T C : ℝ} {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)))
    (hg_bdd : ∀ t ∈ Set.Icc 0 T, |g t| ≤ C) :
    ‖hg.toLp g‖ ≤ Real.sqrt (max T 0) * C := by
  rcases le_or_gt T 0 with hT | hT
  · have hvol : MeasureTheory.volume (Set.Icc (0 : ℝ) T) = 0 := by
      rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero]; exact hT
    have hnorm0 : ‖hg.toLp g‖ = 0 := by
      rw [MeasureTheory.Lp.norm_toLp, MeasureTheory.Measure.restrict_eq_zero.2 hvol]; simp
    rw [hnorm0, max_eq_right hT, Real.sqrt_zero, zero_mul]
  · have hC : 0 ≤ C := (abs_nonneg (g 0)).trans (hg_bdd 0 ⟨le_rfl, hT.le⟩)
    refine norm_l2Interval_le_of_ae_bound hT.le hC ?_
    filter_upwards [hg.coeFn_toLp, MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht hmem
    rw [ht, Real.norm_eq_abs]; exact hg_bdd t hmem

/-- Continuous linear embedding of `C([0, T], ℝ)` into `L²([0, T])`, extending each continuous
function off `[0, T]` via `Set.projIcc` when `0 ≤ T` and returning `0` when `T < 0`. -/
noncomputable def continuousMapToLpIcc (T : ℝ) : C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] L2Interval T :=
  if hT : 0 ≤ T then
    (BoundedContinuousFunction.toLp 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)) ℝ).comp
      ((BoundedContinuousFunction.compContinuousCLM ℝ ℝ
        ⟨Set.projIcc 0 T hT, continuous_projIcc⟩).comp
        (ContinuousMap.linearIsometryBoundedOfCompact
          (Set.Icc (0 : ℝ) T) ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap)
  else 0

/-- Almost-everywhere evaluation of `continuousMapToLpIcc T f` on `[0, T]`. -/
theorem continuousMapToLpIcc_ae_eq {T : ℝ} (hT : 0 ≤ T) (f : C(Set.Icc (0 : ℝ) T, ℝ)) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      continuousMapToLpIcc T f t = f (Set.projIcc 0 T hT t) := by
  let g : BoundedContinuousFunction ℝ ℝ :=
    (BoundedContinuousFunction.compContinuousCLM ℝ ℝ ⟨Set.projIcc 0 T hT, continuous_projIcc⟩)
      ((ContinuousMap.linearIsometryBoundedOfCompact
        (Set.Icc (0 : ℝ) T) ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap f)
  simp only [continuousMapToLpIcc, dite_eq_left hT, ContinuousLinearMap.comp_apply]
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)) ℝ g] with t ht
  simpa [g] using ht

/-- `L²([0, T])` norm bound for `continuousMapToLpIcc T f`. -/
theorem norm_continuousMapToLpIcc_apply_le (T : ℝ) (f : C(Set.Icc (0 : ℝ) T, ℝ)) :
    ‖continuousMapToLpIcc T f‖ ≤ Real.sqrt (max T 0) * ‖f‖ := by
  by_cases hT : 0 ≤ T
  · refine norm_l2Interval_le_of_ae_bound hT (norm_nonneg f) ?_
    filter_upwards [continuousMapToLpIcc_ae_eq hT f] with t ht
    rw [ht, Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm f _
  · simp only [continuousMapToLpIcc, dite_eq_right hT, zero_apply, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)

/-- Operator norm bound for `continuousMapToLpIcc T`. -/
theorem norm_continuousMapToLpIcc_le (T : ℝ) :
    ‖continuousMapToLpIcc T‖ ≤ Real.sqrt (max T 0) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    (fun f ↦ norm_continuousMapToLpIcc_apply_le T f)

end L2Space

/-! ### 5. Non-Vacuity Witnesses (Affine Water-Heater Drift) -/

section AffineWitness

/-- An affine cooling/heating drift `b t i θ = heat i - ρ * (θ - θ_amb)` with `0 ≤ ρ` defines
a valid drift field on `[0, T]` with Lipschitz constant `ρ`. -/
theorem isDriftField_affine {I : Type*} (heat : I → ℝ) {ρ θ_amb T : ℝ} (hρ : 0 ≤ ρ) :
    IsDriftField (fun _ i θ ↦ heat i - ρ * (θ - θ_amb)) T ρ := by
  refine (isDriftField_iff _ T ρ).2 ⟨hρ, fun i ↦ ?_, fun i _ _ θ₁ θ₂ ↦ ?_⟩
  · exact (continuous_const.sub (continuous_const.mul (continuous_snd.sub continuous_const)))
      |>.continuousOn
  · have hdiff : (heat i - ρ * (θ₁ - θ_amb)) - (heat i - ρ * (θ₂ - θ_amb)) =
        -(ρ * (θ₁ - θ₂)) := by ring
    rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hρ]

/-- Forward invariance of `[θ₀, θ₁]` for an affine cooling/heating drift when `θ₀ ≤ θ_amb` and
`0 ≤ heat i ≤ ρ * (θ₁ - θ_amb)` for all modes `i`. -/
theorem charFlow_mem_Icc_affine {I : Type*} (heat : I → ℝ) {ρ θ_amb θ₀ θ₁ T : ℝ}
    (hρ : 0 ≤ ρ) (hθ_amb : θ₀ ≤ θ_amb)
    (hheat : ∀ i, 0 ≤ heat i ∧ heat i ≤ ρ * (θ₁ - θ_amb)) (i : I)
    {τ t θ : ℝ} (hτ : τ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (hτt : τ ≤ t)
    (hθ : θ ∈ Set.Icc θ₀ θ₁) :
    charFlow (fun _ j x ↦ heat j - ρ * (x - θ_amb)) T i τ θ t ∈ Set.Icc θ₀ θ₁ := by
  refine charFlow_mem_Icc (isDriftField_affine heat hρ) i (fun _ _ ↦ ⟨?_, ?_⟩) hτ ht hτt hθ
  · have h1 : 0 ≤ (θ_amb - θ₀) * ρ := mul_nonneg (sub_nonneg.2 hθ_amb) hρ
    linarith [(hheat i).1]
  · linarith [(hheat i).2]

/-- Concrete non-degenerate drift-field witness for a two-mode (`Bool`) ON/OFF water heater
with cooling rate `ρ = 1 / 2`, ambient temperature `20`, heating power `15` when ON, and time
horizon `T = 24`. -/
theorem isDriftField_affine_witness :
    IsDriftField (fun (_ : ℝ) (i : Bool) (θ : ℝ) ↦ cond i (15 : ℝ) 0 -
      (1 / 2 : ℝ) * (θ - 20)) 24 (1 / 2) :=
  isDriftField_affine (fun i ↦ cond i (15 : ℝ) 0) (by norm_num)

/-- Concrete forward-invariance witness on `[20, 65]` over `[0, 24]` for the two-mode water-heater
drift field. -/
theorem charFlow_mem_Icc_witness (i : Bool) {τ t θ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 24) (ht : t ∈ Set.Icc (0 : ℝ) 24) (hτt : τ ≤ t)
    (hθ : θ ∈ Set.Icc (20 : ℝ) 65) :
    charFlow (fun (_ : ℝ) (j : Bool) (x : ℝ) ↦ cond j (15 : ℝ) 0 -
      (1 / 2 : ℝ) * (x - 20)) 24 i τ θ t ∈ Set.Icc (20 : ℝ) 65 :=
  charFlow_mem_Icc_affine (fun j ↦ cond j (15 : ℝ) 0) (by norm_num) (by norm_num)
    (fun j ↦ by cases j <;> norm_num) i hτ ht hτt hθ

end AffineWitness

end Papers.arxiv_2511_01500.MeanFieldPDMP
