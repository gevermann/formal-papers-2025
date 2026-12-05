module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubashan Pathirana, Jeffrey Schenker,
   "Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics",
   arXiv:2509.08924 (v1), https://arxiv.org/abs/2509.08924. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Order.Filter.CountableSeparatingOn
public import Papers.arxiv_2509_08924.ProjectiveMetric

/-!
# Stationary Environments, Random Dynamical Propagators, and Strict-Positivity Stopping Times

Formalizes Sections 1.1, 2.1, and 2.3 of Pathirana and Schenker (`arXiv:2509.08924v1`):
probability-preserving transformation groups, weak vs. strong ergodicity, stationary environments
on standard Borel spaces, random quantum dynamical propagators $\varphi_{s,t}^\omega$, the
positivity/faithfulness and strict-positivity stopping-time assumptions, and the equivalence of
finite forward and backward strict-positivity thresholds.

## Main declarations

* `Papers.«arxiv-2509.08924».IsMeasurePreservingGroup`, `IsWeaklyErgodicFamily`,
  `IsStronglyErgodicFamily`, `isWeaklyErgodicFamily_iff_isStronglyErgodicFamily`: ergodicity
  notions and countable-group equivalence.
* `Papers.«arxiv-2509.08924».StationaryEnvironment`, `StationaryEnvironment.IsErgodic`,
  `StationaryEnvironment.exists_const_ae_eq_of_isErgodic`: standard Borel probability space with a
  probability-preserving $\mathbb{R}$-flow $\{\theta_h\}_{h \in \mathbb{R}}$.
* `Papers.«arxiv-2509.08924».DynamicalPropagator`, `DynamicalPropagator.SatisfiesAssumption1`,
  `DynamicalPropagator.tauPlus`, `DynamicalPropagator.tauMinus`,
  `DynamicalPropagator.SatisfiesAssumption2`, `DynamicalPropagator.strictPositivity_beyond_tau`,
  `DynamicalPropagator.tauPlus_lt_top_ae_eq_bot_lt_tauMinus`,
  `DynamicalPropagator.measure_tauPlus_lt_top_eq`.

## Source correspondence

Corresponds to `Sections/1_intro.tex`
(`\label{dfn:random_interaction_model}`, `\label{assumption:1}`, `\label{eq:tau+}`,
`\label{eq:tau-}`, `\label{assumption:2}`) and
`Sections/2_prelim.tex` (Section 2.1, Section 2.3,
`\label{prop:strict_positivity_starting_at_0}`, and `\label{lemma:tau}`).

-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_08924

/-! ### 1. Section 2.1: Probability-preserving groups and stationary environments -/

/-- A group $G$ acting on $(\Omega, \mathcal{F}, \mathbb{P})$ by measure-preserving maps
$\{\theta_g\}_{g \in G}$. -/
def IsMeasurePreservingGroup {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    (θ : G → Ω → Ω) (ℙ : Measure Ω) : Prop :=
  (∀ g₁ g₂, θ (g₁ * g₂) = θ g₁ ∘ θ g₂) ∧ (∀ ω, θ 1 ω = ω) ∧
    (∀ g, MeasurePreserving (θ g) ℙ ℙ)

lemma isMeasurePreservingGroup_def {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    (θ : G → Ω → Ω) (ℙ : Measure Ω) :
    IsMeasurePreservingGroup θ ℙ =
      ((∀ g₁ g₂, θ (g₁ * g₂) = θ g₁ ∘ θ g₂) ∧ (∀ ω, θ 1 ω = ω) ∧
        (∀ g, MeasurePreserving (θ g) ℙ ℙ)) := by rfl

/-- Each element of a measure-preserving group action is a measurable equivalence. -/
def IsMeasurePreservingGroup.measurableEquiv {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    {θ : G → Ω → Ω} {ℙ : Measure Ω} (hθ : IsMeasurePreservingGroup θ ℙ) (g : G) : Ω ≃ᵐ Ω where
  toFun := θ g
  invFun := θ g⁻¹
  left_inv ω := by
    have h := congrFun (hθ.1 g⁻¹ g) ω
    simp only [inv_mul_cancel, Function.comp_apply, hθ.2.1 ω] at h; exact h.symm
  right_inv ω := by
    have h := congrFun (hθ.1 g g⁻¹) ω
    simp only [mul_inv_cancel, Function.comp_apply, hθ.2.1 ω] at h; exact h.symm
  measurable_toFun := (hθ.2.2 g).measurable
  measurable_invFun := (hθ.2.2 g⁻¹).measurable

lemma IsMeasurePreservingGroup.bijective {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    {θ : G → Ω → Ω} {ℙ : Measure Ω} (hθ : IsMeasurePreservingGroup θ ℙ) (g : G) :
    Function.Bijective (θ g) := (hθ.measurableEquiv g).bijective

/-- Essential invariance $\theta^{-1}(E) = E \pmod{\mathbb{P}}$ of a set under $T$. -/
def IsEssentiallyInvariantSet {Ω : Type*} [MeasurableSpace Ω] (T : Ω → Ω) (ℙ : Measure Ω)
    (E : Set Ω) : Prop := (T ⁻¹' E : Set Ω) =ᵐ[ℙ] E

lemma isEssentiallyInvariantSet_def {Ω : Type*} [MeasurableSpace Ω] (T : Ω → Ω) (ℙ : Measure Ω)
    (E : Set Ω) : IsEssentiallyInvariantSet T ℙ E = ((T ⁻¹' E : Set Ω) =ᵐ[ℙ] E) := by rfl

/-- Weak ergodicity: every essentially invariant measurable set has measure $0$ or $1$. -/
def IsWeaklyErgodicFamily {G Ω : Type*} [MeasurableSpace Ω] (θ : G → Ω → Ω) (ℙ : Measure Ω) :
    Prop :=
  ∀ E : Set Ω, MeasurableSet E → (∀ g : G, IsEssentiallyInvariantSet (θ g) ℙ E) →
    ℙ E = 0 ∨ ℙ E = 1

lemma isWeaklyErgodicFamily_def {G Ω : Type*} [MeasurableSpace Ω] (θ : G → Ω → Ω)
    (ℙ : Measure Ω) : IsWeaklyErgodicFamily θ ℙ =
      (∀ E : Set Ω, MeasurableSet E → (∀ g : G, IsEssentiallyInvariantSet (θ g) ℙ E) →
        ℙ E = 0 ∨ ℙ E = 1) := by rfl

/-- Strong ergodicity: every strictly invariant measurable set has measure $0$ or $1$. -/
def IsStronglyErgodicFamily {G Ω : Type*} [MeasurableSpace Ω] (θ : G → Ω → Ω) (ℙ : Measure Ω) :
    Prop := ∀ E : Set Ω, MeasurableSet E → (∀ g : G, θ g ⁻¹' E = E) → ℙ E = 0 ∨ ℙ E = 1

lemma isStronglyErgodicFamily_def {G Ω : Type*} [MeasurableSpace Ω] (θ : G → Ω → Ω)
    (ℙ : Measure Ω) : IsStronglyErgodicFamily θ ℙ =
      (∀ E : Set Ω, MeasurableSet E → (∀ g : G, θ g ⁻¹' E = E) → ℙ E = 0 ∨ ℙ E = 1) := by rfl

/-- Weak ergodicity implies strong ergodicity. -/
theorem IsWeaklyErgodicFamily.isStronglyErgodicFamily {G Ω : Type*} [MeasurableSpace Ω]
    {θ : G → Ω → Ω} {ℙ : Measure Ω} (hw : IsWeaklyErgodicFamily θ ℙ) :
    IsStronglyErgodicFamily θ ℙ :=
  fun E hE hinv ↦ hw E hE fun g ↦ by rw [IsEssentiallyInvariantSet, hinv g]

/-- For a countable measure-preserving group action, weak and strong ergodicity coincide. -/
theorem isWeaklyErgodicFamily_iff_isStronglyErgodicFamily {G Ω : Type*} [Group G] [Countable G]
    [MeasurableSpace Ω] {θ : G → Ω → Ω} {ℙ : Measure Ω} (hθ : IsMeasurePreservingGroup θ ℙ) :
    IsWeaklyErgodicFamily θ ℙ ↔ IsStronglyErgodicFamily θ ℙ := by
  refine ⟨IsWeaklyErgodicFamily.isStronglyErgodicFamily, fun hs E hE hinv ↦ ?_⟩
  let F : Set Ω := ⋂ g : G, θ g ⁻¹' E
  have hF_meas : MeasurableSet F := MeasurableSet.iInter fun g ↦ (hθ.2.2 g).measurable hE
  have hF_inv : ∀ h : G, θ h ⁻¹' F = F := fun h ↦ by
    ext ω; simp only [F, mem_preimage, mem_iInter]
    refine ⟨fun hω g ↦ ?_, fun hω g ↦ ?_⟩
    · have hmul := congrFun (hθ.1 (g * h⁻¹) h) ω
      simp only [inv_mul_cancel_right, Function.comp_apply] at hmul
      rw [hmul]; exact hω (g * h⁻¹)
    · have hmul := congrFun (hθ.1 g h) ω
      simp only [Function.comp_apply] at hmul
      have h1 := hω (g * h); rwa [hmul] at h1
  have hFE : F =ᵐ[ℙ] E := by
    filter_upwards [ae_all_iff.mpr hinv] with ω hω
    exact ⟨fun hF ↦ (hω 1).mp (mem_iInter.mp hF 1),
      fun hEω ↦ mem_iInter.mpr fun g ↦ (hω g).mpr hEω⟩
  rw [← measure_congr hFE]; exact hs F hF_meas hF_inv

/-- Fixed standard Borel probability space $(\Omega, \mathcal{F}, \mathbb{P})$ equipped with a
probability-preserving $\mathbb{R}$-flow $\{\theta_h : h \in \mathbb{R}\}$. -/
structure StationaryEnvironment (Ω : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω] where
  /-- Ambient probability measure $\mathbb{P}$. -/
  ℙ : Measure Ω
  /-- Proof that $\mathbb{P}(\Omega) = 1$. -/
  isProb : IsProbabilityMeasure ℙ
  /-- Time-translation flow $(h, \omega) \mapsto \theta_h(\omega)$. -/
  θ : ℝ → Ω → Ω
  /-- Identity action $\theta_0 = \mathrm{id}$. -/
  θ_zero : ∀ ω, θ 0 ω = ω
  /-- Group law $\theta_{h_1 + h_2} = \theta_{h_1} \circ \theta_{h_2}$. -/
  θ_add : ∀ h₁ h₂ ω, θ (h₁ + h₂) ω = θ h₁ (θ h₂ ω)
  /-- Probability preservation $\theta_h^* \mathbb{P} = \mathbb{P}$ for each $h \in \mathbb{R}$. -/
  measurePreserving : ∀ h : ℝ, MeasurePreserving (θ h) ℙ ℙ

section EnvironmentAPI

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]

instance (env : StationaryEnvironment Ω) : IsProbabilityMeasure env.ℙ := env.isProb

/-- Time shift $\theta_h$ as a measurable equivalence with inverse $\theta_{-h}$. -/
@[expose]
def StationaryEnvironment.shiftEquiv (env : StationaryEnvironment Ω) (h : ℝ) : Ω ≃ᵐ Ω where
  toFun := env.θ h
  invFun := env.θ (-h)
  left_inv ω := by rw [← env.θ_add, neg_add_cancel, env.θ_zero]
  right_inv ω := by rw [← env.θ_add, add_neg_cancel, env.θ_zero]
  measurable_toFun := (env.measurePreserving h).measurable
  measurable_invFun := (env.measurePreserving (-h)).measurable

@[simp, grind =]
lemma StationaryEnvironment.shiftEquiv_apply (env : StationaryEnvironment Ω) (h : ℝ) (ω : Ω) :
    env.shiftEquiv h ω = env.θ h ω := by rfl

@[simp, grind =]
lemma StationaryEnvironment.shiftEquiv_symm_apply (env : StationaryEnvironment Ω) (h : ℝ)
    (ω : Ω) : (env.shiftEquiv h).symm ω = env.θ (-h) ω := by rfl

lemma StationaryEnvironment.measurePreserving_shiftEquiv (env : StationaryEnvironment Ω) (h : ℝ) :
    MeasurePreserving (env.shiftEquiv h) env.ℙ env.ℙ := env.measurePreserving h

lemma StationaryEnvironment.iterate_shiftEquiv_one (env : StationaryEnvironment Ω) (n : ℕ)
    (ω : Ω) : (env.shiftEquiv 1)^[n] ω = env.θ (n : ℝ) ω := by
  induction n generalizing ω with
  | zero => simp [env.θ_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, shiftEquiv_apply, ih, ← env.θ_add, Nat.cast_succ, add_comm]

lemma StationaryEnvironment.iterate_shiftEquiv_one_symm (env : StationaryEnvironment Ω) (n : ℕ)
    (ω : Ω) : (env.shiftEquiv 1).symm^[n] ω = env.θ (-(n : ℝ)) ω := by
  induction n generalizing ω with
  | zero => simp [env.θ_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, shiftEquiv_symm_apply, ih, ← env.θ_add, Nat.cast_succ]; ring_nf

/-- Ergodicity of a stationary environment in the weak sense. -/
def StationaryEnvironment.IsErgodic (env : StationaryEnvironment Ω) : Prop :=
  IsWeaklyErgodicFamily env.θ env.ℙ

lemma StationaryEnvironment.isErgodic_def (env : StationaryEnvironment Ω) :
    env.IsErgodic = IsWeaklyErgodicFamily env.θ env.ℙ := by rfl

/-- Essential shift invariance $f \circ \theta_h = f$ $\mathbb{P}$-almost surely for every shift
$h \in \mathbb{R}$. -/
@[expose]
def IsEssentiallyInvariantFun (env : StationaryEnvironment Ω) {α : Type*} (f : Ω → α) : Prop :=
  ∀ h : ℝ, (fun ω ↦ f (env.θ h ω)) =ᵐ[env.ℙ] f

lemma isEssentiallyInvariantFun_def (env : StationaryEnvironment Ω) {α : Type*} (f : Ω → α) :
    IsEssentiallyInvariantFun env f = ∀ h : ℝ, (fun ω ↦ f (env.θ h ω)) =ᵐ[env.ℙ] f := by rfl

/-- On an ergodic stationary environment, any measurable essentially shift-invariant observable into
a countably separated space is $\mathbb{P}$-almost surely constant. -/
theorem StationaryEnvironment.exists_const_ae_eq_of_isErgodic {X : Type*}
    {env : StationaryEnvironment Ω} (herg : env.IsErgodic) [Nonempty X] [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {f : Ω → X} (hf : Measurable f)
    (hinv : IsEssentiallyInvariantFun env f) :
    ∃ c : X, f =ᵐ[env.ℙ] Function.const Ω c := by
  have : (ae env.ℙ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero env.ℙ)
  refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ ?_
  have hEU : ∀ h : ℝ, IsEssentiallyInvariantSet (env.θ h) env.ℙ (f ⁻¹' U) := fun h ↦
    (hinv h).mono fun _ hω ↦ iff_of_eq (congrArg (· ∈ U) hω)
  rcases herg (f ⁻¹' U) (hf hU) hEU with h0 | h1
  · refine Or.inr (ae_iff.mpr ?_)
    have heq : {ω : Ω | ¬ f ω ∉ U} = f ⁻¹' U := by ext ω; simp
    rwa [heq]
  · refine Or.inl (ae_iff.mpr ?_)
    change env.ℙ (f ⁻¹' U)ᶜ = 0
    rw [measure_compl (hf hU) (measure_ne_top env.ℙ _), measure_univ, h1, tsub_self]

end EnvironmentAPI

/-! ### 2. Sections 1.1 & 2.3: Dynamical propagators, Assumptions 1–2, Prop. 2.6 & Lemma 2.7 -/

/-- Family of random time-inhomogeneous Markovian quantum dynamical propagators
$\varphi_{s,t}^\omega$ in a stationary environment. -/
structure DynamicalPropagator {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (env : StationaryEnvironment Ω) (D : ℕ) where
  /-- Two-parameter propagator $(s, t, \omega) \mapsto \varphi_{s,t}(\omega)$. -/
  φ : ℝ → ℝ → Ω → SuperOp D
  /-- Borel measurability of $\omega \mapsto \varphi_{s,t}(\omega)$ for every $s \le t$. -/
  measurable_φ : ∀ ⦃s t : ℝ⦄, s ≤ t → Measurable (φ s t)
  /-- Almost-sure positivity, cocycle composition $\varphi_{s,t} \circ \varphi_{r,s} =
  \varphi_{r,t}$, and shift covariance $\varphi_{s+h,t+h}(\omega) = \varphi_{s,t}(\theta_h \omega)$
  simultaneously for all $r \le s \le t$ and $h \in \mathbb{R}$. -/
  ae_valid : ∀ᵐ ω ∂env.ℙ,
    (∀ ⦃s t : ℝ⦄, s ≤ t → IsPositiveSuperOp (φ s t ω)) ∧
    (∀ ⦃r s t : ℝ⦄, r ≤ s → s ≤ t → (φ s t ω).comp (φ r s ω) = φ r t ω) ∧
    (∀ ⦃s t : ℝ⦄ (h : ℝ), s ≤ t → φ (s + h) (t + h) ω = φ s t (env.θ h ω))

section PropagatorResults

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {env : StationaryEnvironment Ω} {D : ℕ}

private lemma bothCone_left {φ : SuperOp D} (h : φ ∈ BothPosFaithfulCone D) :
    InPosFaithfulCone φ := ((mem_bothPosFaithfulCone_iff φ).mp h).1

private lemma bothCone_right {φ : SuperOp D} (h : φ ∈ BothPosFaithfulCone D) :
    InPosFaithfulCone (superOpAdjoint φ) := ((mem_bothPosFaithfulCone_iff φ).mp h).2

private lemma contractionCoeff_comp_le_of_both {φ ψ : SuperOp D}
    (hφ : φ ∈ BothPosFaithfulCone D) (hψ : ψ ∈ BothPosFaithfulCone D) :
    contractionCoeff (φ.comp ψ) ≤ contractionCoeff φ * contractionCoeff ψ :=
  contractionCoeff_comp_le (bothCone_left hφ) (bothCone_left hψ)

/-- Almost-sure positivity and faithfulness of both $\varphi_{s,t}^\omega$ and its Hilbert–Schmidt
adjoint $(\varphi_{s,t}^\omega)^\dagger$ on $\mathbb{S}_D$ for all $s \le t$. -/
@[expose]
def DynamicalPropagator.SatisfiesAssumption1 (prop : DynamicalPropagator env D) : Prop :=
  ∀ᵐ ω ∂env.ℙ, ∀ ⦃s t : ℝ⦄, s ≤ t → prop.φ s t ω ∈ BothPosFaithfulCone D

lemma DynamicalPropagator.satisfiesAssumption1_def (prop : DynamicalPropagator env D) :
    prop.SatisfiesAssumption1 =
      (∀ᵐ ω ∂env.ℙ, ∀ ⦃s t : ℝ⦄, s ≤ t → prop.φ s t ω ∈ BothPosFaithfulCone D) := by rfl

/-- Forward strict-positivity threshold $\tau^+(\omega) = \inf \{t > 0 : \varphi_{0,t}^\omega
\text{ is strictly positive}\} \in [0, \infty]$. -/
noncomputable def DynamicalPropagator.tauPlus (prop : DynamicalPropagator env D) (ω : Ω) :
    EReal :=
  sInf {x : EReal | ∃ t₀ : ℝ, 0 < t₀ ∧ x = (t₀ : EReal) ∧
    IsStrictlyPositiveSuperOp (prop.φ 0 t₀ ω)}

/-- Backward strict-positivity threshold $\tau^-(\omega) = \sup \{s < 0 : \varphi_{s,0}^\omega
\text{ is strictly positive}\} \in [-\infty, 0]$. -/
noncomputable def DynamicalPropagator.tauMinus (prop : DynamicalPropagator env D) (ω : Ω) :
    EReal :=
  sSup {x : EReal | ∃ s₀ : ℝ, s₀ < 0 ∧ x = (s₀ : EReal) ∧
    IsStrictlyPositiveSuperOp (prop.φ s₀ 0 ω)}

lemma DynamicalPropagator.tauPlus_def (prop : DynamicalPropagator env D) (ω : Ω) :
    prop.tauPlus ω = sInf {x : EReal | ∃ t₀ : ℝ, 0 < t₀ ∧ x = (t₀ : EReal) ∧
      IsStrictlyPositiveSuperOp (prop.φ 0 t₀ ω)} := by rfl

lemma DynamicalPropagator.tauMinus_def (prop : DynamicalPropagator env D) (ω : Ω) :
    prop.tauMinus ω = sSup {x : EReal | ∃ s₀ : ℝ, s₀ < 0 ∧ x = (s₀ : EReal) ∧
      IsStrictlyPositiveSuperOp (prop.φ s₀ 0 ω)} := by rfl

lemma DynamicalPropagator.exists_nat_gt_of_tauPlus_lt_top (prop : DynamicalPropagator env D)
    {ω : Ω} (htau : prop.tauPlus ω < ⊤) :
    ∃ N : ℕ, 1 ≤ N ∧ prop.tauPlus ω < ((N : ℝ) : EReal) := by
  obtain ⟨x, hmem, _⟩ := sInf_lt_iff.mp htau
  have htau_le : prop.tauPlus ω ≤ x := sInf_le hmem
  rcases hmem with ⟨t₀, _, rfl, _⟩
  refine ⟨Nat.ceil t₀ + 1, by omega, htau_le.trans_lt ?_⟩
  exact EReal.coe_lt_coe_iff.mpr (by push_cast; linarith [Nat.le_ceil t₀])

lemma DynamicalPropagator.tauPlus_nonneg (prop : DynamicalPropagator env D) (ω : Ω) :
    0 ≤ prop.tauPlus ω := by
  refine le_sInf ?_; rintro _ ⟨t₀, ht₀, rfl, _⟩; exact EReal.coe_nonneg.mpr ht₀.le

lemma DynamicalPropagator.tauMinus_nonpos (prop : DynamicalPropagator env D) (ω : Ω) :
    prop.tauMinus ω ≤ 0 := by
  refine sSup_le ?_; rintro _ ⟨s₀, hs₀, rfl, _⟩; exact EReal.coe_nonpos.mpr hs₀.le

/-- Almost-sure finiteness of both strict-positivity thresholds $\tau^+(\omega) < \infty$ and
$\tau^-(\omega) > -\infty$. -/
@[expose]
def DynamicalPropagator.SatisfiesAssumption2 (prop : DynamicalPropagator env D) : Prop :=
  ∀ᵐ ω ∂env.ℙ, prop.tauPlus ω < ⊤ ∧ ⊥ < prop.tauMinus ω

lemma DynamicalPropagator.satisfiesAssumption2_def (prop : DynamicalPropagator env D) :
    prop.SatisfiesAssumption2 =
      (∀ᵐ ω ∂env.ℙ, prop.tauPlus ω < ⊤ ∧ ⊥ < prop.tauMinus ω) := by rfl

/-- Under `SatisfiesAssumption1`, almost surely $\varphi_{s,0}^\omega$ is strictly positive for all
$s < \tau^-(\omega)$ and $\varphi_{0,t}^\omega$ is strictly positive for all
$t > \tau^+(\omega)$. -/
theorem DynamicalPropagator.strictPositivity_beyond_tau (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) :
    ∀ᵐ ω ∂env.ℙ,
      (∀ s : ℝ, (s : EReal) < prop.tauMinus ω → IsStrictlyPositiveSuperOp (prop.φ s 0 ω)) ∧
      (∀ t : ℝ, prop.tauPlus ω < (t : EReal) → IsStrictlyPositiveSuperOp (prop.φ 0 t ω)) := by
  filter_upwards [prop.ae_valid, h1] with ω ⟨_, hcoc, _⟩ hcone
  refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨_, hmem, hlt⟩ := lt_sSup_iff.mp hs
    rcases hmem with ⟨s₀, hs₀_neg, rfl, hsp⟩
    have hss₀ : s ≤ s₀ := (EReal.coe_lt_coe_iff.mp hlt).le
    rw [← hcoc hss₀ hs₀_neg.le]
    exact hsp.comp_inPosFaithfulCone (bothCone_left (hcone hss₀))
  · obtain ⟨_, hmem, hlt⟩ := sInf_lt_iff.mp ht
    rcases hmem with ⟨t₀, ht₀_pos, rfl, hsp⟩
    have ht₀t : t₀ ≤ t := (EReal.coe_lt_coe_iff.mp hlt).le
    rw [← hcoc ht₀_pos.le ht₀t]
    exact InPosFaithfulCone.comp_isStrictlyPositiveSuperOp (bothCone_right (hcone ht₀t)) hsp

private lemma preimage_neg_ae_eq_of_ae_imp (env : StationaryEnvironment Ω) {A : Set Ω}
    (hA : MeasurableSet A) (h : ℝ) (himp : ∀ᵐ ω ∂env.ℙ, ω ∈ env.θ h ⁻¹' A → ω ∈ A) :
    (env.θ (-h) ⁻¹' A : Set Ω) =ᵐ[env.ℙ] A := by
  let B : Set Ω := env.θ h ⁻¹' A
  have hB : MeasurableSet B := (env.measurePreserving h).measurable hA
  have hBA : env.ℙ (B \ A) = 0 := MeasureTheory.ae_subset.mp himp
  have hmeq : env.ℙ B = env.ℙ A :=
    (env.measurePreserving h).measure_preimage hA.nullMeasurableSet
  have hunion : env.ℙ (A ∪ B) = env.ℙ A := by
    have heq : A ∪ B = A ∪ (B \ A) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
    rw [heq, measure_union disjoint_sdiff_self_right (hB.diff hA), hBA, add_zero]
  have hAB : env.ℙ (A \ B) = 0 := by
    have heq : A ∪ B = B ∪ (A \ B) := by ext x; by_cases hx : x ∈ B <;> simp [hx]
    have h1 : env.ℙ (B ∪ (A \ B)) = env.ℙ B + env.ℙ (A \ B) :=
      measure_union disjoint_sdiff_self_right (hA.diff hB)
    rw [← heq, hunion, hmeq] at h1
    exact (ENNReal.add_right_inj (measure_ne_top env.ℙ A)).mp (by simpa [add_zero] using h1.symm)
  have hdiff1 : env.θ (-h) ⁻¹' A \ A = env.θ (-h) ⁻¹' (A \ B) := by
    ext ω; simp [B, ← env.θ_add, env.θ_zero]
  have hdiff2 : A \ env.θ (-h) ⁻¹' A = env.θ (-h) ⁻¹' (B \ A) := by
    ext ω; simp [B, ← env.θ_add, env.θ_zero]
  refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
  · rw [hdiff1, (env.measurePreserving (-h)).measure_preimage (hA.diff hB).nullMeasurableSet, hAB]
  · rw [hdiff2, (env.measurePreserving (-h)).measure_preimage (hB.diff hA).nullMeasurableSet, hBA]

/-- Under `SatisfiesAssumption1`, the events $\{\tau^+ < \infty\}$ and $\{\tau^- > -\infty\}$
coincide up to a $\mathbb{P}$-null set. -/
theorem DynamicalPropagator.tauPlus_lt_top_ae_eq_bot_lt_tauMinus
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1) :
    ({ω : Ω | prop.tauPlus ω < ⊤} : Set Ω) =ᵐ[env.ℙ] {ω : Ω | ⊥ < prop.tauMinus ω} := by
  let Upos : Set Ω := ⋃ n : ℕ, {ω | IsStrictlyPositiveSuperOp (prop.φ 0 ((n + 1 : ℕ) : ℝ) ω)}
  let Uneg : Set Ω := ⋃ n : ℕ, {ω | IsStrictlyPositiveSuperOp (prop.φ (-((n + 1 : ℕ) : ℝ)) 0 ω)}
  have hUpos_m : MeasurableSet Upos := MeasurableSet.iUnion fun n ↦
    (prop.measurable_φ (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)))
      (measurableSet_isStrictlyPositiveSuperOp D)
  have hUneg_m : MeasurableSet Uneg := MeasurableSet.iUnion fun n ↦
    (prop.measurable_φ (neg_nonpos.mpr (by positivity))) (measurableSet_isStrictlyPositiveSuperOp D)
  have hSpos : ({ω : Ω | prop.tauPlus ω < ⊤} : Set Ω) =ᵐ[env.ℙ] Upos := by
    filter_upwards [prop.strictPositivity_beyond_tau h1] with ω ⟨_, hpos⟩
    refine ⟨fun hlt ↦ ?_, fun hmem ↦ ?_⟩
    · obtain ⟨x, hmem, _⟩ := sInf_lt_iff.mp hlt
      have htau_le : prop.tauPlus ω ≤ x := sInf_le hmem
      rcases hmem with ⟨t₀, _, rfl, _⟩
      have ht₀_lt : prop.tauPlus ω < (((Nat.ceil t₀ + 1 : ℕ) : ℝ) : EReal) :=
        htau_le.trans_lt
          (EReal.coe_lt_coe_iff.mpr (by push_cast; linarith [Nat.le_ceil t₀]))
      exact mem_iUnion.mpr ⟨Nat.ceil t₀, hpos _ ht₀_lt⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
      have hmem_n : (((n + 1 : ℕ) : ℝ) : EReal) ∈
          {x : EReal | ∃ t₀ : ℝ, 0 < t₀ ∧ x = (t₀ : EReal) ∧
            IsStrictlyPositiveSuperOp (prop.φ 0 t₀ ω)} :=
        ⟨((n + 1 : ℕ) : ℝ), by positivity, rfl, hn⟩
      exact (sInf_le hmem_n).trans_lt (EReal.coe_lt_top _)
  have hSneg : ({ω : Ω | ⊥ < prop.tauMinus ω} : Set Ω) =ᵐ[env.ℙ] Uneg := by
    filter_upwards [prop.strictPositivity_beyond_tau h1] with ω ⟨hneg, _⟩
    refine ⟨fun hlt ↦ ?_, fun hmem ↦ ?_⟩
    · obtain ⟨_, hmem, _⟩ := lt_sSup_iff.mp hlt
      rcases hmem with ⟨s₀, hs₀, rfl, hsp₀⟩
      have hs₀_gt : ((-((Nat.ceil (-s₀) + 1 : ℕ) : ℝ) : ℝ) : EReal) < prop.tauMinus ω :=
        (EReal.coe_lt_coe_iff.mpr (by push_cast; linarith [Nat.le_ceil (-s₀)])).trans_le
          (le_sSup ⟨s₀, hs₀, rfl, hsp₀⟩)
      exact mem_iUnion.mpr ⟨Nat.ceil (-s₀), hneg _ hs₀_gt⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
      exact (EReal.bot_lt_coe _).trans_le
        (le_sSup ⟨-((n + 1 : ℕ) : ℝ), neg_neg_of_pos (by positivity), rfl, hn⟩)
  have hUpos_neg : ∀ k : ℕ, (env.θ (-((k + 1 : ℕ) : ℝ)) ⁻¹' Upos : Set Ω) =ᵐ[env.ℙ] Upos :=
    fun k ↦ preimage_neg_ae_eq_of_ae_imp env hUpos_m ((k + 1 : ℕ) : ℝ) <| by
      filter_upwards [prop.ae_valid, h1] with ω ⟨_, hcoc, hcov⟩ hcone hmem
      obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
      change IsStrictlyPositiveSuperOp
        (prop.φ 0 ((n + 1 : ℕ) : ℝ) (env.θ ((k + 1 : ℕ) : ℝ) ω)) at hn
      rw [← hcov ((k + 1 : ℕ) : ℝ) (by positivity), zero_add,
        show ((n + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = ((n + k + 1 + 1 : ℕ) : ℝ) by
          push_cast; ring] at hn
      refine mem_iUnion.mpr ⟨n + k + 1, ?_⟩
      change IsStrictlyPositiveSuperOp (prop.φ 0 ((n + k + 1 + 1 : ℕ) : ℝ) ω)
      rw [← hcoc (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) (by push_cast; linarith)]
      exact hn.comp_inPosFaithfulCone (bothCone_left (hcone (by positivity)))
  have hUneg_pos : ∀ k : ℕ, (env.θ ((k + 1 : ℕ) : ℝ) ⁻¹' Uneg : Set Ω) =ᵐ[env.ℙ] Uneg := fun k ↦ by
    simpa only [neg_neg] using preimage_neg_ae_eq_of_ae_imp env hUneg_m (-((k + 1 : ℕ) : ℝ)) <| by
      filter_upwards [prop.ae_valid, h1] with ω ⟨_, hcoc, hcov⟩ hcone hmem
      obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
      change IsStrictlyPositiveSuperOp
        (prop.φ (-((n + 1 : ℕ) : ℝ)) 0 (env.θ (-((k + 1 : ℕ) : ℝ)) ω)) at hn
      rw [← hcov (-((k + 1 : ℕ) : ℝ)) (neg_nonpos.mpr (by positivity)), zero_add,
        show -((n + 1 : ℕ) : ℝ) + -((k + 1 : ℕ) : ℝ) = -((n + k + 1 + 1 : ℕ) : ℝ) by
          push_cast; ring] at hn
      refine mem_iUnion.mpr ⟨n + k + 1, ?_⟩
      change IsStrictlyPositiveSuperOp (prop.φ (-((n + k + 1 + 1 : ℕ) : ℝ)) 0 ω)
      have hk_np : -((k + 1 : ℕ) : ℝ) ≤ 0 := neg_nonpos.mpr (by positivity)
      rw [← hcoc (by push_cast; linarith : -((n + k + 1 + 1 : ℕ) : ℝ) ≤ -((k + 1 : ℕ) : ℝ)) hk_np]
      exact InPosFaithfulCone.comp_isStrictlyPositiveSuperOp (bothCone_right (hcone hk_np)) hn
  have hneg_le_pos : Uneg ≤ᵐ[env.ℙ] Upos := by
    filter_upwards [prop.ae_valid, ae_all_iff.mpr hUpos_neg] with ω ⟨_, _, hcov⟩ hω hmem
    obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
    change IsStrictlyPositiveSuperOp (prop.φ (-((n + 1 : ℕ) : ℝ)) 0 ω) at hn
    have hsh := hcov (-((n + 1 : ℕ) : ℝ)) (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
    simp only [zero_add, add_neg_cancel] at hsh; rw [hsh] at hn
    exact (hω n).mp (mem_iUnion.mpr ⟨n, hn⟩)
  have hpos_le_neg : Upos ≤ᵐ[env.ℙ] Uneg := by
    filter_upwards [prop.ae_valid, ae_all_iff.mpr hUneg_pos] with ω ⟨_, _, hcov⟩ hω hmem
    obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
    change IsStrictlyPositiveSuperOp (prop.φ 0 ((n + 1 : ℕ) : ℝ) ω) at hn
    have hsh := hcov ((n + 1 : ℕ) : ℝ) (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ)))
    simp only [neg_add_cancel, zero_add] at hsh; rw [hsh] at hn
    exact (hω n).mp (mem_iUnion.mpr ⟨n, hn⟩)
  exact hSpos.trans ((MeasureTheory.ae_eq_set.mpr
    ⟨MeasureTheory.ae_subset.mp hpos_le_neg, MeasureTheory.ae_subset.mp hneg_le_pos⟩).trans
    hSneg.symm)

/-- Under `SatisfiesAssumption1`, $\mathbb{P}\{\tau^+ < \infty\} =
\mathbb{P}\{\tau^- > -\infty\}$. -/
theorem DynamicalPropagator.measure_tauPlus_lt_top_eq (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) :
    env.ℙ {ω : Ω | prop.tauPlus ω < ⊤} = env.ℙ {ω : Ω | ⊥ < prop.tauMinus ω} :=
  measure_congr (prop.tauPlus_lt_top_ae_eq_bot_lt_tauMinus h1)

end PropagatorResults

end Papers.arxiv_2509_08924
