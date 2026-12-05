module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Metric Dynamical Systems, Random Dynamical Systems, and Random Inertial Manifolds

Formalizes Section 2.1 and Section 2.2 of Wu and Shu (`arXiv:2511.18461v1`): metric dynamical
systems, measurable and $C^1$ random dynamical systems (cocycles), random closed sets, forward
invariant random sets, Lipschitz and $C^1$ random inertial manifolds, and the asymptotic
completeness property implying exponential attraction.

## Main declarations

- `IsMetricDynamicalSystem`: Definition 2.1 (`Def:2.1`) — measurable two-sided measure-preserving
  flow $\theta : \mathbb{R} \times \Omega \to \Omega$ on a probability space.
- `IsRandomDynamicalSystem`, `IsC1RandomDynamicalSystem`: Definition 2.2 (`Def:2.2`) — measurable
  (and $C^1$-smooth) cocycle $\phi : \mathbb{R}_{\ge 0} \times \Omega \times H \to H$ over a
  metric dynamical system.
- `IsRandomSet`: Definition 2.3 (`Def:2.3`) — multifunction $M(\omega) \subseteq H$ of nonempty
  closed sets whose point-to-set distance $\omega \mapsto \mathrm{dist}(x, M(\omega))$ is
  measurable for every $x \in H$.
- `IsInvariantRandomSet`: Definition 2.4 (`Def:2.4`) — forward invariance
  $\phi(t, \omega, M(\omega)) \subseteq M(\theta_t \omega)$ for all $t \ge 0$.
- `IsLipschitzInertialManifold`, `IsC1InertialManifold`: Definition 2.5 (`Def:2.5`) — invariant
  random graph over a finite-dimensional direct-sum splitting $H = H_1 \oplus H_2$ that is
  exponentially attracting.
- `HasAsymptoticCompleteness`: asymptotic completeness property and proof
  `HasAsymptoticCompleteness.isExponentiallyAttracting` that it implies exponential attraction.
- `expConjugateFlow`, `isRandomDynamicalSystem_expConjugateFlow`,
  `isC1RandomDynamicalSystem_expConjugateFlow`: conjugacy of random dynamical systems under
  multiplicative scaling $T(\omega, x) = e^{-z(\omega)} x$.

## Source correspondence

- `inertial_manifolds251010.tex` (`arXiv:2511.18461v1`):
  - `\label{Def:2.1}`: `IsMetricDynamicalSystem`, `isMetricDynamicalSystem_iff`.
  - `\label{Def:2.2}`: `IsRandomDynamicalSystem`, `IsC1RandomDynamicalSystem`,
    `isRandomDynamicalSystem_iff`, `isC1RandomDynamicalSystem_iff`.
  - `\label{Def:2.3}`: `IsRandomSet`, `isRandomSet_iff`, `infDist_eq_sInf_norm_sub`.
  - `\label{Def:2.4}`: `IsInvariantRandomSet`, `isInvariantRandomSet_iff`.
  - `\label{Def:2.5}`: `IsLipschitzInertialManifold`, `IsC1InertialManifold`,
    `IsExponentiallyAttractingRandomSet`.
  - Unlabelled asymptotic completeness remark (Section 2.2): `HasAsymptoticCompleteness`,
    `HasAsymptoticCompleteness.isExponentiallyAttracting`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 1. Metric Dynamical Systems (Definition 2.1) -/

section MetricDynamicalSystem

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A metric dynamical system $(\Omega, \mathcal{F}, \mathbb{P}, \{\theta_t\}_{t \in \mathbb{R}})$
consists of a probability measure $\mathbb{P}$ and a jointly measurable two-sided flow
$\theta : \mathbb{R} \times \Omega \to \Omega$ satisfying $\theta_0 = \mathrm{id}$,
$\theta_{t+s} = \theta_t \circ \theta_s$, and $\theta_t{}_\# \mathbb{P} = \mathbb{P}$ for all
$t, s \in \mathbb{R}$. -/
structure IsMetricDynamicalSystem (P : Measure Ω) (θ : ℝ → Ω → Ω) : Prop where
  /-- The underlying measure is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The flow map `(t, ω) ↦ θ t ω` is jointly measurable. -/
  measurable_uncurry : Measurable (Function.uncurry θ)
  /-- Flow identity at time `0`: `θ 0 = id`. -/
  map_zero : ∀ ω, θ 0 ω = ω
  /-- Two-sided group flow law: `θ (t + s) ω = θ t (θ s ω)`. -/
  map_add : ∀ t s ω, θ (t + s) ω = θ t (θ s ω)
  /-- Each time-`t` shift preserves `P`. -/
  measurePreserving : ∀ t, MeasurePreserving (θ t) P P

lemma isMetricDynamicalSystem_iff {P : Measure Ω} {θ : ℝ → Ω → Ω} :
    IsMetricDynamicalSystem P θ ↔
      IsProbabilityMeasure P ∧ Measurable (Function.uncurry θ) ∧
        (∀ ω, θ 0 ω = ω) ∧ (∀ t s ω, θ (t + s) ω = θ t (θ s ω)) ∧
        (∀ t, MeasurePreserving (θ t) P P) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Measurability of the time-`t` shift `θ t` of a metric dynamical system. -/
lemma IsMetricDynamicalSystem.measurable_apply {P : Measure Ω} {θ : ℝ → Ω → Ω}
    (hθ : IsMetricDynamicalSystem P θ) (t : ℝ) : Measurable (θ t) :=
  hθ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)

/-- The inverse shift `θ (-t)` undoes `θ t` pointwise. -/
lemma IsMetricDynamicalSystem.neg_comp {P : Measure Ω} {θ : ℝ → Ω → Ω}
    (hθ : IsMetricDynamicalSystem P θ) (t : ℝ) (ω : Ω) : θ (-t) (θ t ω) = ω := by
  rw [← hθ.map_add, neg_add_cancel, hθ.map_zero]

/-- Applying `θ t` after `θ (-t)` recovers `ω`. -/
lemma IsMetricDynamicalSystem.comp_neg {P : Measure Ω} {θ : ℝ → Ω → Ω}
    (hθ : IsMetricDynamicalSystem P θ) (t : ℝ) (ω : Ω) : θ t (θ (-t) ω) = ω := by
  rw [← hθ.map_add, add_neg_cancel, hθ.map_zero]

/-- Pointwise measurability of `t ↦ θ t ω` for fixed `ω`. -/
lemma IsMetricDynamicalSystem.measurable_time {P : Measure Ω} {θ : ℝ → Ω → Ω}
    (hθ : IsMetricDynamicalSystem P θ) (ω : Ω) : Measurable (fun t ↦ θ t ω) :=
  hθ.measurable_uncurry.comp (measurable_id.prodMk measurable_const)

end MetricDynamicalSystem

/-! ### 2. Random Dynamical Systems (Definition 2.2) -/

section RandomDynamicalSystemDef

variable {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]

/-- A random dynamical system $\phi : \mathbb{R}_{\ge 0} \times \Omega \times H \to H$ over a
metric dynamical system $(\Omega, \mathcal{F}, \mathbb{P}, \theta)$ is a jointly measurable
cocycle satisfying $\phi(0, \omega, x) = x$ and
$\phi(t + s, \omega, x) = \phi(t, \theta_s \omega, \phi(s, \omega, x))$ for all
$s, t \ge 0$, $\omega \in \Omega$, and $x \in H$. -/
structure IsRandomDynamicalSystem (P : Measure Ω) (θ : ℝ → Ω → Ω)
    (φ : ℝ≥0 → Ω → H → H) : Prop where
  /-- The base is a metric dynamical system. -/
  base : IsMetricDynamicalSystem P θ
  /-- Joint measurability of `((t, ω), x) ↦ φ t ω x`. -/
  measurable_uncurry : Measurable (fun p : (ℝ≥0 × Ω) × H ↦ φ p.1.1 p.1.2 p.2)
  /-- Cocycle identity at `t = 0`. -/
  map_zero : ∀ ω x, φ 0 ω x = x
  /-- Cocycle property over `θ`: `φ (t + s) ω x = φ t (θ s ω) (φ s ω x)`. -/
  cocycle : ∀ t s ω x, φ (t + s) ω x = φ t (θ (s : ℝ) ω) (φ s ω x)

lemma isRandomDynamicalSystem_iff {P : Measure Ω} {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H} :
    IsRandomDynamicalSystem P θ φ ↔
      IsMetricDynamicalSystem P θ ∧
        Measurable (fun p : (ℝ≥0 × Ω) × H ↦ φ p.1.1 p.1.2 p.2) ∧
        (∀ ω x, φ 0 ω x = x) ∧
        (∀ t s ω x, φ (t + s) ω x = φ t (θ (s : ℝ) ω) (φ s ω x)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

end RandomDynamicalSystemDef

section C1RandomDynamicalSystem

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace H]

/-- A $C^1$ smooth random dynamical system is a random dynamical system such that for every
$(t, \omega) \in \mathbb{R}_{\ge 0} \times \Omega$, the spatial map $x \mapsto \phi(t, \omega, x)$
is continuously Fréchet differentiable (`ContDiff ℝ 1`). -/
structure IsC1RandomDynamicalSystem (P : Measure Ω) (θ : ℝ → Ω → Ω)
    (φ : ℝ≥0 → Ω → H → H) : Prop extends IsRandomDynamicalSystem P θ φ where
  /-- Each time-`(t, ω)` flow map is $C^1$ in the state variable. -/
  contDiff_state : ∀ t ω, ContDiff ℝ 1 (φ t ω)

lemma isC1RandomDynamicalSystem_iff {P : Measure Ω} {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H} :
    IsC1RandomDynamicalSystem P θ φ ↔
      IsRandomDynamicalSystem P θ φ ∧ ∀ t ω, ContDiff ℝ 1 (φ t ω) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

end C1RandomDynamicalSystem

section ExpConjugateFlow

variable {Ω H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Multiplicative scalar conjugacy $T^{-1}(\theta_t \omega) \circ \phi(t, \omega) \circ T(\omega)$
with $T(\omega, x) = e^{-z(\omega)} x$. -/
noncomputable def expConjugateFlow (z : Ω → ℝ) (φ : ℝ≥0 → Ω → H → H) (θ : ℝ → Ω → Ω)
    (t : ℝ≥0) (ω : Ω) (x : H) : H :=
  Real.exp (z (θ (t : ℝ) ω)) • φ t ω (Real.exp (-z ω) • x)

lemma expConjugateFlow_def (z : Ω → ℝ) (φ : ℝ≥0 → Ω → H → H) (θ : ℝ → Ω → Ω)
    (t : ℝ≥0) (ω : Ω) (x : H) :
    expConjugateFlow z φ θ t ω x =
      Real.exp (z (θ (t : ℝ) ω)) • φ t ω (Real.exp (-z ω) • x) := by rfl

@[simp]
lemma expConjugateFlow_zero (z : Ω → ℝ) (φ : ℝ≥0 → Ω → H → H) (θ : ℝ → Ω → Ω)
    (hθ : ∀ ω, θ 0 ω = ω) (hφ : ∀ ω x, φ 0 ω x = x) (ω : Ω) (x : H) :
    expConjugateFlow z φ θ 0 ω x = x := by
  simp [expConjugateFlow_def, hθ, hφ, smul_smul, ← Real.exp_add]

variable [MeasurableSpace Ω] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Conjugating a random dynamical system by the measurable scalar transformation
$T(\omega, x) = e^{-z(\omega)} x$ yields a random dynamical system. -/
theorem isRandomDynamicalSystem_expConjugateFlow
    {P : Measure Ω} {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H} {z : Ω → ℝ}
    (hφ : IsRandomDynamicalSystem P θ φ) (hz : Measurable z) :
    IsRandomDynamicalSystem P θ (expConjugateFlow z φ θ) where
  base := hφ.base
  measurable_uncurry := by
    have hθ_meas : Measurable (fun p : (ℝ≥0 × Ω) × H ↦ θ (p.1.1 : ℝ) p.1.2) :=
      hφ.base.measurable_uncurry.comp
        ((NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst))
    have h_exp1 : Measurable (fun p : (ℝ≥0 × Ω) × H ↦ Real.exp (z (θ (p.1.1 : ℝ) p.1.2))) :=
      Real.continuous_exp.measurable.comp (hz.comp hθ_meas)
    have h_exp2 : Measurable (fun p : (ℝ≥0 × Ω) × H ↦ Real.exp (-z p.1.2)) :=
      Real.continuous_exp.measurable.comp (hz.comp (measurable_snd.comp measurable_fst)).neg
    have h_scaled : Measurable (fun p : (ℝ≥0 × Ω) × H ↦ Real.exp (-z p.1.2) • p.2) :=
      h_exp2.smul measurable_snd
    have h_arg : Measurable (fun p : (ℝ≥0 × Ω) × H ↦ (p.1, Real.exp (-z p.1.2) • p.2)) :=
      measurable_fst.prodMk h_scaled
    exact h_exp1.smul (hφ.measurable_uncurry.comp h_arg)
  map_zero ω x := by
    simp only [expConjugateFlow_def, NNReal.coe_zero, hφ.base.map_zero, hφ.map_zero,
      smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  cocycle t s ω x := by
    simp only [expConjugateFlow_def, NNReal.coe_add, hφ.base.map_add, hφ.cocycle,
      smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- Conjugating a $C^1$ random dynamical system by $T(\omega, x) = e^{-z(\omega)} x$ preserves
$C^1$ smoothness in the state variable. -/
theorem isC1RandomDynamicalSystem_expConjugateFlow
    {P : Measure Ω} {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H} {z : Ω → ℝ}
    (hφ : IsC1RandomDynamicalSystem P θ φ) (hz : Measurable z) :
    IsC1RandomDynamicalSystem P θ (expConjugateFlow z φ θ) where
  toIsRandomDynamicalSystem :=
    isRandomDynamicalSystem_expConjugateFlow hφ.toIsRandomDynamicalSystem hz
  contDiff_state t ω := by
    have h_in : ContDiff ℝ 1 (fun x : H ↦ Real.exp (-z ω) • x) :=
      contDiff_const.smul contDiff_id
    exact contDiff_const.smul ((hφ.contDiff_state t ω).comp h_in)

end ExpConjugateFlow

/-! ### 3. Random Sets, Invariance, Inertial Manifolds, and Asymptotic Completeness -/

section RandomGraph

variable {Ω H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Graph set $\{\xi + m(\omega, \xi) \mid \xi \in H_1\}$ of a map $m(\omega, \cdot) : H_1 \to H_2$
associated with a complementary subspace splitting $H = H_1 \oplus H_2$. -/
def randomGraphSet {H₁ H₂ : Submodule ℝ H} (m : Ω → H₁ → H₂) (ω : Ω) : Set H :=
  {y : H | ∃ ξ : H₁, y = (ξ : H) + (m ω ξ : H)}

lemma randomGraphSet_def {H₁ H₂ : Submodule ℝ H} (m : Ω → H₁ → H₂) (ω : Ω) :
    randomGraphSet m ω = {y : H | ∃ ξ : H₁, y = (ξ : H) + (m ω ξ : H)} := by rfl

@[simp]
lemma mem_randomGraphSet_iff {H₁ H₂ : Submodule ℝ H} {m : Ω → H₁ → H₂} {ω : Ω} {y : H} :
    y ∈ randomGraphSet m ω ↔ ∃ ξ : H₁, y = (ξ : H) + (m ω ξ : H) := by rfl

/-- Nonemptiness of any `randomGraphSet m ω` (witnessed at `ξ = 0`). -/
theorem nonempty_randomGraphSet {H₁ H₂ : Submodule ℝ H} (m : Ω → H₁ → H₂) (ω : Ω) :
    (randomGraphSet m ω).Nonempty :=
  ⟨(0 : H₁) + (m ω 0 : H), 0, rfl⟩

/-- Every continuous graph over a closed subspace with bounded continuous projection defines a
closed nonempty subset of $H$. -/
theorem isClosed_randomGraphSet {H₁ H₂ : Submodule ℝ H}
    (P : H →L[ℝ] H₁) (hP₁ : ∀ ξ : H₁, P (ξ : H) = ξ) (hP₂ : ∀ η : H₂, P (η : H) = 0)
    {m : Ω → H₁ → H₂} (hm : ∀ ω, Continuous (m ω)) (ω : Ω) :
    IsClosed (randomGraphSet m ω) := by
  have heq : randomGraphSet m ω = {y : H | y = (P y : H) + (m ω (P y) : H)} := by
    ext y
    simp only [mem_randomGraphSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ξ, rfl⟩
      have hPy : P ((ξ : H) + (m ω ξ : H)) = ξ := by
        rw [map_add, hP₁, hP₂, add_zero]
      rw [hPy]
    · intro hy
      exact ⟨P y, hy⟩
  rw [heq]
  exact isClosed_eq continuous_id
    ((continuous_subtype_val.comp P.continuous).add
      (continuous_subtype_val.comp ((hm ω).comp P.continuous)))

end RandomGraph

section RandomSetsBasic

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]

/-- On any nonempty set $s \subseteq H$, `Metric.infDist x s` agrees with the norm infimum
$\inf_{y \in s} \|x - y\|$ of Definition 2.3. -/
theorem infDist_eq_sInf_norm_sub (x : H) {s : Set H} (hs : s.Nonempty) :
    Metric.infDist x s = sInf ((fun y ↦ ‖x - y‖) '' s) := by
  have _ : Nonempty s := hs.to_subtype
  have h_bdd_sub : BddBelow (range fun y : s ↦ ‖x - (y : H)‖) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩
  have h_bdd_img : BddBelow ((fun y ↦ ‖x - y‖) '' s) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _⟩
  rw [Metric.infDist_eq_iInf]
  have h_eq : (fun y : s ↦ dist x y) = fun y : s ↦ ‖x - (y : H)‖ := by
    ext y; exact dist_eq_norm x y
  rw [h_eq]
  apply le_antisymm
  · refine le_csInf (hs.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ciInf_le h_bdd_sub ⟨y, hy⟩
  · refine le_ciInf fun y ↦ ?_
    exact csInf_le h_bdd_img ⟨y.1, y.2, rfl⟩

/-- A multifunction $M : \Omega \to \mathcal{P}(H)$ of nonempty closed subsets of $H$ is a
random set if $\omega \mapsto \mathrm{dist}(x, M(\omega)) = \inf_{y \in M(\omega)} \|x - y\|$ is
measurable for every $x \in H$ (Definition 2.3). -/
structure IsRandomSet (M : Ω → Set H) : Prop where
  /-- Every fiber `M ω` is nonempty. -/
  nonempty : ∀ ω, (M ω).Nonempty
  /-- Every fiber `M ω` is closed in `H`. -/
  isClosed : ∀ ω, IsClosed (M ω)
  /-- Point-to-set distance `ω ↦ infDist x (M ω)` is measurable for every `x ∈ H`. -/
  measurable_infDist : ∀ x : H, Measurable (fun ω ↦ Metric.infDist x (M ω))

lemma isRandomSet_iff {M : Ω → Set H} :
    IsRandomSet M ↔
      (∀ ω, (M ω).Nonempty) ∧ (∀ ω, IsClosed (M ω)) ∧
        (∀ x : H, Measurable (fun ω ↦ Metric.infDist x (M ω))) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A random set $M$ is forward invariant for a random dynamical system $\phi$ over $\theta$ if
$\phi(t, \omega, M(\omega)) \subseteq M(\theta_t \omega)$ for all $t \ge 0$ and $\omega \in \Omega$
(Definition 2.4). -/
structure IsInvariantRandomSet (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → H → H) (M : Ω → Set H) : Prop
    extends IsRandomSet M where
  /-- Forward invariance under `φ`: `φ t ω '' M ω ⊆ M (θ t ω)`. -/
  forward_invariant : ∀ t : ℝ≥0, ∀ ω : Ω, ∀ x ∈ M ω, φ t ω x ∈ M (θ (t : ℝ) ω)

lemma isInvariantRandomSet_iff {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H} {M : Ω → Set H} :
    IsInvariantRandomSet θ φ M ↔
      IsRandomSet M ∧ ∀ t : ℝ≥0, ∀ ω : Ω, ∀ x ∈ M ω, φ t ω x ∈ M (θ (t : ℝ) ω) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Exponential attraction of a random set $M$ under $\phi$ over $\theta$ (Definition 2.5(ii)):
there exists $b > 0$ such that for every $x \in H$, there is a measurable random variable
$K(\cdot, x) : \Omega \to \mathbb{R}$ satisfying
$\mathrm{dist}(\phi(t, \omega, x), M(\theta_t \omega)) \le K(\omega, x) e^{-b t}$ for all
$t \ge 0$ and $\omega \in \Omega$. -/
def IsExponentiallyAttractingRandomSet (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → H → H)
    (M : Ω → Set H) : Prop :=
  ∃ b > 0, ∀ x : H, ∃ K : Ω → ℝ, Measurable K ∧ ∀ (t : ℝ≥0) (ω : Ω),
    Metric.infDist (φ t ω x) (M (θ (t : ℝ) ω)) ≤ K ω * Real.exp (-b * (t : ℝ))

lemma isExponentiallyAttractingRandomSet_iff {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    {M : Ω → Set H} :
    IsExponentiallyAttractingRandomSet θ φ M ↔
      ∃ b > 0, ∀ x : H, ∃ K : Ω → ℝ, Measurable K ∧ ∀ (t : ℝ≥0) (ω : Ω),
        Metric.infDist (φ t ω x) (M (θ (t : ℝ) ω)) ≤ K ω * Real.exp (-b * (t : ℝ)) := by
  rfl

/-- Asymptotic completeness of a forward-invariant random set $M$ (Section 2.2): there exists a
rate $b > 0$ and a positive measurable random variable $C : \Omega \to \mathbb{R}$ such that for
every $u_0 \in H$ and $\omega \in \Omega$, there exists $\tilde{u}_0(\omega) \in M(\omega)$ (with
$\omega \mapsto \|u_0 - \tilde{u}_0(\omega)\|$ measurable) satisfying
$\|\phi(t, \omega, u_0) - \phi(t, \omega, \tilde{u}_0(\omega))\| \le
C(\omega) e^{-b t} \|u_0 - \tilde{u}_0(\omega)\|$ for all $t \ge 0$. -/
def HasAsymptoticCompleteness (φ : ℝ≥0 → Ω → H → H) (M : Ω → Set H) : Prop :=
  ∃ b > 0, ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 < C ω) ∧ ∀ u₀ : H, ∃ u_tilde : Ω → H,
    (∀ ω, u_tilde ω ∈ M ω) ∧
    Measurable (fun ω ↦ ‖u₀ - u_tilde ω‖) ∧
    ∀ (t : ℝ≥0) (ω : Ω),
      ‖φ t ω u₀ - φ t ω (u_tilde ω)‖ ≤ C ω * Real.exp (-b * (t : ℝ)) * ‖u₀ - u_tilde ω‖

lemma hasAsymptoticCompleteness_iff {φ : ℝ≥0 → Ω → H → H} {M : Ω → Set H} :
    HasAsymptoticCompleteness φ M ↔
      ∃ b > 0, ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 < C ω) ∧ ∀ u₀ : H, ∃ u_tilde : Ω → H,
        (∀ ω, u_tilde ω ∈ M ω) ∧
        Measurable (fun ω ↦ ‖u₀ - u_tilde ω‖) ∧
        ∀ (t : ℝ≥0) (ω : Ω),
          ‖φ t ω u₀ - φ t ω (u_tilde ω)‖ ≤ C ω * Real.exp (-b * (t : ℝ)) * ‖u₀ - u_tilde ω‖ := by
  rfl

/-- Asymptotic completeness of a forward-invariant random set $M$ implies exponential attraction
(Section 2.2). -/
theorem HasAsymptoticCompleteness.isExponentiallyAttracting {θ : ℝ → Ω → Ω}
    {φ : ℝ≥0 → Ω → H → H} {M : Ω → Set H}
    (hinv : IsInvariantRandomSet θ φ M)
    (hac : HasAsymptoticCompleteness φ M) :
    IsExponentiallyAttractingRandomSet θ φ M := by
  rcases hac with ⟨b, hb, C, hC_meas, _, h_track⟩
  refine ⟨b, hb, fun x ↦ ?_⟩
  rcases h_track x with ⟨u_tilde, hu_mem, hnorm_meas, hbound⟩
  refine ⟨fun ω ↦ C ω * ‖x - u_tilde ω‖, hC_meas.mul hnorm_meas, fun t ω ↦ ?_⟩
  have hmem : φ t ω (u_tilde ω) ∈ M (θ (t : ℝ) ω) :=
    hinv.forward_invariant t ω (u_tilde ω) (hu_mem ω)
  calc Metric.infDist (φ t ω x) (M (θ (t : ℝ) ω))
      ≤ dist (φ t ω x) (φ t ω (u_tilde ω)) := Metric.infDist_le_dist_of_mem hmem
    _ = ‖φ t ω x - φ t ω (u_tilde ω)‖ := dist_eq_norm _ _
    _ ≤ C ω * Real.exp (-b * (t : ℝ)) * ‖x - u_tilde ω‖ := hbound t ω
    _ = C ω * ‖x - u_tilde ω‖ * Real.exp (-b * (t : ℝ)) := by ring

end RandomSetsBasic

section RandomInertialManifolds

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- An invariant random set $M$ is a Lipschitz inertial manifold for $\phi$ (Definition 2.5) if
$M(\omega)$ is the graph of a Lipschitz map $m(\omega, \cdot) : H_1 \to H_2$ over a
finite-dimensional subspace $H_1$ with $H = H_1 \oplus H_2$ (`IsCompl H₁ H₂`), and $M$ is
exponentially attracting. -/
structure IsLipschitzInertialManifold (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → H → H)
    (M : Ω → Set H) : Prop extends IsInvariantRandomSet θ φ M where
  /-- Existence of a finite-dimensional direct-sum splitting and Lipschitz graph representation. -/
  isLipschitzGraph : ∃ (H₁ H₂ : Submodule ℝ H) (_ : FiniteDimensional ℝ H₁) (_ : IsCompl H₁ H₂)
    (m : Ω → H₁ → H₂), (∀ ω, M ω = randomGraphSet m ω) ∧
      ∀ ω, ∃ K : ℝ≥0, LipschitzWith K (m ω)
  /-- Exponential attraction of `M`. -/
  exp_attracting : IsExponentiallyAttractingRandomSet θ φ M

lemma isLipschitzInertialManifold_iff {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H} {M : Ω → Set H} :
    IsLipschitzInertialManifold θ φ M ↔
      IsInvariantRandomSet θ φ M ∧
        (∃ (H₁ H₂ : Submodule ℝ H) (_ : FiniteDimensional ℝ H₁) (_ : IsCompl H₁ H₂)
          (m : Ω → H₁ → H₂), (∀ ω, M ω = randomGraphSet m ω) ∧
            ∀ ω, ∃ K : ℝ≥0, LipschitzWith K (m ω)) ∧
        IsExponentiallyAttractingRandomSet θ φ M :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- An invariant random set $M$ is a $C^1$ inertial manifold for $\phi$ (Definition 2.5) if
$M(\omega)$ is the graph of a $C^1$ map $m(\omega, \cdot) : H_1 \to H_2$ over a
finite-dimensional direct-sum splitting $H = H_1 \oplus H_2$ and $M$ is exponentially attracting. -/
structure IsC1InertialManifold (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → H → H)
    (M : Ω → Set H) : Prop extends IsInvariantRandomSet θ φ M where
  /-- Existence of a finite-dimensional direct-sum splitting and $C^1$ graph representation. -/
  isC1Graph : ∃ (H₁ H₂ : Submodule ℝ H) (_ : FiniteDimensional ℝ H₁) (_ : IsCompl H₁ H₂)
    (m : Ω → H₁ → H₂), (∀ ω, M ω = randomGraphSet m ω) ∧
      ∀ ω, ContDiff ℝ 1 (m ω)
  /-- Exponential attraction of `M`. -/
  exp_attracting : IsExponentiallyAttractingRandomSet θ φ M

lemma isC1InertialManifold_iff {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H} {M : Ω → Set H} :
    IsC1InertialManifold θ φ M ↔
      IsInvariantRandomSet θ φ M ∧
        (∃ (H₁ H₂ : Submodule ℝ H) (_ : FiniteDimensional ℝ H₁) (_ : IsCompl H₁ H₂)
          (m : Ω → H₁ → H₂), (∀ ω, M ω = randomGraphSet m ω) ∧
            ∀ ω, ContDiff ℝ 1 (m ω)) ∧
        IsExponentiallyAttractingRandomSet θ φ M :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Separability characterization of measurability for a random graph set (Step 2 of Theorem 4.1,
using countable density instead of Castaing–Valadier): if $H_1$ is separable and
$\omega \mapsto m(\omega, \xi)$ is measurable for every $\xi \in H_1$ with $m(\omega, \cdot)$
continuous, then $\omega \mapsto \mathrm{dist}(x, \mathrm{graph}(m(\omega, \cdot)))$ is
measurable for every $x \in H$. -/
theorem measurable_infDist_randomGraphSet {H₁ H₂ : Submodule ℝ H}
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [TopologicalSpace.SeparableSpace H₁]
    {m : Ω → H₁ → H₂} (hm_cont : ∀ ω, Continuous (m ω))
    (hm_meas : ∀ ξ : H₁, Measurable (fun ω ↦ (m ω ξ : H))) (x : H) :
    Measurable (fun ω ↦ Metric.infDist x (randomGraphSet m ω)) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H₁
  have hD_nonempty : D.Nonempty := hD_dense.nonempty
  let e : ℕ → H₁ := fun n ↦ (hD_count.exists_surjective hD_nonempty).choose n
  have he_surj : Function.Surjective (fun n : ℕ ↦ (⟨e n,
      (hD_count.exists_surjective hD_nonempty).choose n |>.2⟩ : D)) := by
    intro ⟨d, hd⟩
    exact (hD_count.exists_surjective hD_nonempty).choose_spec ⟨d, hd⟩
  -- Rewrite infDist as countable infimum over the dense sequence `e`.
  have h_eq : ∀ ω, Metric.infDist x (randomGraphSet m ω) =
      ⨅ n : ℕ, ‖x - ((e n : H) + (m ω (e n) : H))‖ := by
    intro ω
    have h_bdd : BddBelow (range fun n : ℕ ↦ ‖x - ((e n : H) + (m ω (e n) : H))‖) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
    apply le_antisymm
    · refine le_ciInf fun n ↦ ?_
      have hmem : ((e n : H) + (m ω (e n) : H)) ∈ randomGraphSet m ω := ⟨e n, rfl⟩
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hmem
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h_ne : (randomGraphSet m ω).Nonempty := nonempty_randomGraphSet m ω
      obtain ⟨y, hy_mem, hy_lt⟩ := (Metric.infDist_lt_iff h_ne).mp
        (lt_add_of_pos_right (Metric.infDist x (randomGraphSet m ω)) (half_pos hε))
      rcases hy_mem with ⟨ξ, rfl⟩
      have hcont_g : Continuous (fun ζ : H₁ ↦ ‖x - ((ζ : H) + (m ω ζ : H))‖) :=
        (continuous_const.sub
          (continuous_subtype_val.add (continuous_subtype_val.comp (hm_cont ω)))).norm
      have hopen : IsOpen {ζ : H₁ | ‖x - ((ζ : H) + (m ω ζ : H))‖ <
          ‖x - ((ξ : H) + (m ω ξ : H))‖ + ε / 2} :=
        isOpen_lt hcont_g continuous_const
      have hξ_mem : ξ ∈ {ζ : H₁ | ‖x - ((ζ : H) + (m ω ζ : H))‖ <
          ‖x - ((ξ : H) + (m ω ξ : H))‖ + ε / 2} := by
        simp [half_pos hε]
      obtain ⟨d, hd_ball, hd_D⟩ := hD_dense.inter_open_nonempty _ hopen ⟨ξ, hξ_mem⟩
      obtain ⟨n, hn⟩ := he_surj ⟨d, hd_D⟩
      have hen : e n = d := congrArg Subtype.val hn
      calc ⨅ k : ℕ, ‖x - ((e k : H) + (m ω (e k) : H))‖
          ≤ ‖x - ((e n : H) + (m ω (e n) : H))‖ := ciInf_le h_bdd n
        _ = ‖x - ((d : H) + (m ω d : H))‖ := by rw [hen]
        _ ≤ ‖x - ((ξ : H) + (m ω ξ : H))‖ + ε / 2 := le_of_lt hd_ball
        _ = dist x ((ξ : H) + (m ω ξ : H)) + ε / 2 := by rw [dist_eq_norm]
        _ ≤ (Metric.infDist x (randomGraphSet m ω) + ε / 2) + ε / 2 := by linarith
        _ = Metric.infDist x (randomGraphSet m ω) + ε := by ring
  have hfun : (fun ω ↦ Metric.infDist x (randomGraphSet m ω)) =
      fun ω ↦ ⨅ n : ℕ, ‖x - ((e n : H) + (m ω (e n) : H))‖ := funext h_eq
  rw [hfun]
  -- Use `ENNReal.ofReal` to take countable `iInf` measurability cleanly, then `ENNReal.toReal`.
  have h_enn : ∀ ω, (⨅ n : ℕ, ‖x - ((e n : H) + (m ω (e n) : H))‖) =
      (⨅ n : ℕ, ENNReal.ofReal ‖x - ((e n : H) + (m ω (e n) : H))‖).toReal := by
    intro ω
    have h_bdd : BddBelow (range fun n : ℕ ↦ ‖x - ((e n : H) + (m ω (e n) : H))‖) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
    have h_ne_top : (⨅ n : ℕ, ENNReal.ofReal ‖x - ((e n : H) + (m ω (e n) : H))‖) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ 0)
    have h_of : ENNReal.ofReal (⨅ n : ℕ, ‖x - ((e n : H) + (m ω (e n) : H))‖) =
        ⨅ n : ℕ, ENNReal.ofReal ‖x - ((e n : H) + (m ω (e n) : H))‖ := by
      apply le_antisymm
      · exact le_iInf fun n ↦ ENNReal.ofReal_le_ofReal (ciInf_le h_bdd n)
      · rw [ENNReal.le_ofReal_iff_toReal_le h_ne_top (le_ciInf fun n ↦ norm_nonneg _)]
        refine le_ciInf fun n ↦ ?_
        have hle := iInf_le (fun k : ℕ ↦ ENNReal.ofReal ‖x - ((e k : H) + (m ω (e k) : H))‖) n
        calc (⨅ k : ℕ, ENNReal.ofReal ‖x - ((e k : H) + (m ω (e k) : H))‖).toReal
            ≤ (ENNReal.ofReal ‖x - ((e n : H) + (m ω (e n) : H))‖).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
          _ = ‖x - ((e n : H) + (m ω (e n) : H))‖ := ENNReal.toReal_ofReal (norm_nonneg _)
    rw [← h_of, ENNReal.toReal_ofReal (le_ciInf fun n ↦ norm_nonneg _)]
  simp_rw [h_enn]
  refine Measurable.ennreal_toReal (Measurable.iInf fun n ↦ ENNReal.measurable_ofReal.comp ?_)
  exact continuous_norm.measurable.comp
    (measurable_const.sub (measurable_const.add (hm_meas (e n))))

end RandomInertialManifolds

end Papers.arxiv_2511_18461
