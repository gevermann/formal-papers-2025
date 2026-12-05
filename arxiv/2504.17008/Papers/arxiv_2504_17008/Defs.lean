module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kobayashi, "Relationship between
   Hölder Divergence and Functional Density Power Divergence: Intersection and Generalization",
   arXiv:2504.17008 (v1), https://arxiv.org/abs/2504.17008. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Salicru
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 2: Notation, Composite Scoring Rules, Equivalence, and Affine Invariance

This module formalizes Section 2 (`\label{sec:notation}`) of Masahiro Kobayashi,
*Relationship between Hölder Divergence and Functional Density Power Divergence: Intersection and
Generalization* (`arXiv:2504.17008v1`).

## Main definitions and results

- `expectIntegral`, `powerIntegral`, `crossPowerIntegral`, `logCrossIntegral`,
  `relEntropyIntegral`, and bridge `relEntropyIntegral_eq_densityRelEntropy`.
- `NonnegFunctionClass` ($\mathcal{L}_0$), `PowerIntegrableClass` ($\mathcal{F}_\gamma$),
  `ProbDistClass` ($\mathcal{P}$), `PowerProbDistClass` ($\mathcal{P}_\gamma$), strict positivity
  `powerIntegral_pos`, and bridge `mem_powerProbDistClass_zero_iff_isProbDensity`.
- **Definition 1 (`\label{def:divergence}`)**: `compositeScore`, `IsStrictlyProperScore`,
  `scoreDivergence`, nonnegativity `IsStrictlyProperScore.scoreDivergence_nonneg`,
  `IsStrictlyProperScore.isStochasticDivergenceOn`, and almost-everywhere identifiability
  `IsStrictlyProperScore.scoreDivergence_eq_zero_iff`.
- **Definition 2**: `ScoreEquivalentOn`, restriction to probability distributions
  `ScoreEquivalentOn.mono`, reflexivity, transitivity, and invariance of strict properness
  `ScoreEquivalentOn.isStrictlyProperScore_iff`.
- **Definition 3 (`\label{def:affine_invariance}`)**: `affineTransform`,
  `unnormalizedAffineTransform`, Lebesgue change-of-variables formula `integral_comp_mulVec_add`,
  integral scaling laws `expectIntegral_affineTransform`, `powerIntegral_affineTransform`,
  `crossPowerIntegral_affineTransform`, `relEntropyIntegral_affineTransform`, and predicates
  `IsAffineInvariantWith`, `IsAffineInvariant`.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_17008

/-! ### Section 2: Measure-theoretic integrals and function spaces -/

section NotationAndSpaces

variable {X : Type*} [MeasurableSpace X]

/-- The integral pairing $\langle f \rangle = \int_X f(x) \, d\nu(x)$ from Section 2. -/
noncomputable def expectIntegral (ν : Measure X) (f : X → ℝ) : ℝ :=
  ∫ x, f x ∂ν

theorem expectIntegral_def (ν : Measure X) (f : X → ℝ) :
    expectIntegral ν f = ∫ x, f x ∂ν :=
  rfl

/-- The $(1+\gamma)$-power integral
$\langle f^{1+\gamma} \rangle = \int_X f(x)^{1+\gamma} \, d\nu(x)$. -/
noncomputable def powerIntegral (ν : Measure X) (γ : ℝ) (f : X → ℝ) : ℝ :=
  ∫ x, f x ^ (1 + γ) ∂ν

theorem powerIntegral_def (ν : Measure X) (γ : ℝ) (f : X → ℝ) :
    powerIntegral ν γ f = ∫ x, f x ^ (1 + γ) ∂ν :=
  rfl

/-- The cross power integral $\langle g f^\gamma \rangle = \int_X g(x) f(x)^\gamma \, d\nu(x)$. -/
noncomputable def crossPowerIntegral (ν : Measure X) (γ : ℝ) (g f : X → ℝ) : ℝ :=
  ∫ x, g x * f x ^ γ ∂ν

theorem crossPowerIntegral_def (ν : Measure X) (γ : ℝ) (g f : X → ℝ) :
    crossPowerIntegral ν γ g f = ∫ x, g x * f x ^ γ ∂ν :=
  rfl

/-- The logarithmic cross integral $\langle g \log f \rangle = \int_X g(x) \log f(x) \, d\nu(x)$. -/
noncomputable def logCrossIntegral (ν : Measure X) (g f : X → ℝ) : ℝ :=
  ∫ x, g x * Real.log (f x) ∂ν

theorem logCrossIntegral_def (ν : Measure X) (g f : X → ℝ) :
    logCrossIntegral ν g f = ∫ x, g x * Real.log (f x) ∂ν :=
  rfl

/-- The relative-entropy integral
$\left\langle g \log \frac{g}{f} \right\rangle =
\int_X g(x) \log \frac{g(x)}{f(x)} \, d\nu(x)$. -/
noncomputable def relEntropyIntegral (ν : Measure X) (g f : X → ℝ) : ℝ :=
  ∫ x, g x * Real.log (g x / f x) ∂ν

theorem relEntropyIntegral_def (ν : Measure X) (g f : X → ℝ) :
    relEntropyIntegral ν g f = ∫ x, g x * Real.log (g x / f x) ∂ν :=
  rfl

/-- `relEntropyIntegral` coincides with `InformationTheory.densityRelEntropy`. -/
theorem relEntropyIntegral_eq_densityRelEntropy (ν : Measure X) (g f : X → ℝ) :
    relEntropyIntegral ν g f = InformationTheory.densityRelEntropy ν g f := by
  rw [relEntropyIntegral_def, InformationTheory.densityRelEntropy_def]

@[simp]
theorem powerIntegral_zero (ν : Measure X) {f : X → ℝ} (hf : ∀ᵐ x ∂ν, 0 ≤ f x) :
    powerIntegral ν 0 f = expectIntegral ν f := by
  rw [powerIntegral_def, expectIntegral_def]
  refine integral_congr_ae (hf.mono fun x hx ↦ ?_)
  dsimp only
  rw [add_zero, Real.rpow_one]

@[simp]
theorem crossPowerIntegral_self (ν : Measure X) {γ : ℝ} (hγ : 0 ≤ γ) {f : X → ℝ}
    (hf : ∀ᵐ x ∂ν, 0 ≤ f x) :
    crossPowerIntegral ν γ f f = powerIntegral ν γ f := by
  rw [crossPowerIntegral_def, powerIntegral_def]
  refine integral_congr_ae (hf.mono fun x hx ↦ ?_)
  dsimp only
  have h1 : f x * f x ^ γ = f x ^ (1 : ℝ) * f x ^ γ := by rw [Real.rpow_one]
  rw [h1, ← Real.rpow_add_of_nonneg hx zero_le_one hγ]

/-- The class $\mathcal{L}_0$ of measurable, $\nu$-a.e. nonnegative, non-null functions
$f : X \to \mathbb{R}$ from Section 2:
$\mathcal{L}_0 = \{f : X \to \mathbb{R} \mid f \text{ measurable}, f \ge 0, f \neq 0\}$. -/
def NonnegFunctionClass (ν : Measure X) : Set (X → ℝ) :=
  {f | AEMeasurable f ν ∧ (∀ᵐ x ∂ν, 0 ≤ f x) ∧ ¬ (f =ᵐ[ν] fun _ ↦ (0 : ℝ))}

theorem mem_nonnegFunctionClass_iff {ν : Measure X} {f : X → ℝ} :
    f ∈ NonnegFunctionClass ν ↔
      AEMeasurable f ν ∧ (∀ᵐ x ∂ν, 0 ≤ f x) ∧ ¬ (f =ᵐ[ν] fun _ ↦ (0 : ℝ)) :=
  Iff.rfl

/-- The class
$\mathcal{F}_\gamma = \{f \in \mathcal{L}_0 \mid \langle f^{1+\gamma} \rangle < \infty\}$
of $(1+\gamma)$-integrable nonnegative non-null functions from Section 2. -/
def PowerIntegrableClass (ν : Measure X) (γ : ℝ) : Set (X → ℝ) :=
  {f | f ∈ NonnegFunctionClass ν ∧ Integrable (fun x ↦ f x ^ (1 + γ)) ν}

theorem mem_powerIntegrableClass_iff {ν : Measure X} {γ : ℝ} {f : X → ℝ} :
    f ∈ PowerIntegrableClass ν γ ↔
      f ∈ NonnegFunctionClass ν ∧ Integrable (fun x ↦ f x ^ (1 + γ)) ν :=
  Iff.rfl

/-- For any $\gamma \in \mathbb{R}$ and $f \in \mathcal{F}_\gamma(\nu)$, the $(1+\gamma)$-power
integral $\langle f^{1+\gamma} \rangle$ is strictly positive. -/
theorem powerIntegral_pos {ν : Measure X} {γ : ℝ} {f : X → ℝ}
    (hf : f ∈ PowerIntegrableClass ν γ) :
    0 < powerIntegral ν γ f := by
  have hnn : ∀ᵐ x ∂ν, 0 ≤ f x ^ (1 + γ) :=
    hf.1.2.1.mono fun x hx ↦ Real.rpow_nonneg hx (1 + γ)
  have hge : 0 ≤ powerIntegral ν γ f := integral_nonneg_of_ae hnn
  refine lt_of_le_of_ne hge fun h0 ↦ hf.1.2.2 ?_
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hf.2).1 h0.symm
  filter_upwards [hae0, hf.1.2.1] with x hx hx_nn
  by_contra hne
  have hpos : 0 < f x := lt_of_le_of_ne hx_nn (Ne.symm hne)
  exact (Real.rpow_pos_of_pos hpos (1 + γ)).ne' hx

/-- The set of probability distributions
$\mathcal{P} = \{p \in \mathcal{F} \mid \langle p \rangle = 1\}$
associated with a function class $\mathcal{F} \subseteq \mathcal{L}_0$. -/
def ProbDistClass (ν : Measure X) (F : Set (X → ℝ)) : Set (X → ℝ) :=
  {p | p ∈ F ∧ expectIntegral ν p = 1}

theorem mem_probDistClass_iff {ν : Measure X} {F : Set (X → ℝ)} {p : X → ℝ} :
    p ∈ ProbDistClass ν F ↔ p ∈ F ∧ expectIntegral ν p = 1 :=
  Iff.rfl

theorem probDistClass_subset (ν : Measure X) (F : Set (X → ℝ)) :
    ProbDistClass ν F ⊆ F :=
  fun _ hp ↦ hp.1

/-- The set of $(1+\gamma)$-integrable probability densities
$\mathcal{P}_\gamma = \{p \in \mathcal{F}_\gamma \mid \langle p \rangle = 1\}$. -/
def PowerProbDistClass (ν : Measure X) (γ : ℝ) : Set (X → ℝ) :=
  ProbDistClass ν (PowerIntegrableClass ν γ)

theorem mem_powerProbDistClass_iff {ν : Measure X} {γ : ℝ} {p : X → ℝ} :
    p ∈ PowerProbDistClass ν γ ↔
      p ∈ PowerIntegrableClass ν γ ∧ expectIntegral ν p = 1 :=
  Iff.rfl

/-- At $\gamma = 0$, membership in `PowerProbDistClass ν 0` is equivalent to the canonical
`InformationTheory.IsProbDensity ν p` predicate. -/
theorem mem_powerProbDistClass_zero_iff_isProbDensity {ν : Measure X} {p : X → ℝ} :
    p ∈ PowerProbDistClass ν 0 ↔ InformationTheory.IsProbDensity ν p := by
  rw [mem_powerProbDistClass_iff, mem_powerIntegrableClass_iff, mem_nonnegFunctionClass_iff,
    InformationTheory.isProbDensity_iff, expectIntegral_def]
  constructor
  · rintro ⟨⟨⟨hmeas, hnn, _⟩, hint⟩, hone⟩
    have hint' : Integrable p ν := by
      refine hint.congr (hnn.mono fun x hx ↦ ?_)
      dsimp only
      rw [add_zero, Real.rpow_one]
    exact ⟨hmeas, hnn, hint', hone⟩
  · rintro ⟨hmeas, hnn, hint, hone⟩
    have hnot0 : ¬ (p =ᵐ[ν] fun _ ↦ (0 : ℝ)) := by
      intro h0
      have h1 := hone
      rw [integral_congr_ae h0, integral_zero] at h1
      exact zero_ne_one h1
    have hint' : Integrable (fun x ↦ p x ^ (1 + (0 : ℝ))) ν := by
      refine hint.congr (hnn.mono fun x hx ↦ ?_)
      dsimp only
      rw [add_zero, Real.rpow_one]
    exact ⟨⟨⟨hmeas, hnn, hnot0⟩, hint'⟩, hone⟩

end NotationAndSpaces

/-! ### Section 2: Definition 1 (Composite scoring rule & divergence) & Definition 2 -/

section CompositeScoringRules

variable {X : Type*}

/-- **Definition 1 (`\label{def:divergence}`, Divergence induced by a scoring rule)**:
$D(g, f) = S(g, f) - S(g, g)$. -/
def scoreDivergence (S : (X → ℝ) → (X → ℝ) → ℝ) (g f : X → ℝ) : ℝ :=
  S g f - S g g

theorem scoreDivergence_def (S : (X → ℝ) → (X → ℝ) → ℝ) (g f : X → ℝ) :
    scoreDivergence S g f = S g f - S g g :=
  rfl

@[simp]
theorem scoreDivergence_self (S : (X → ℝ) → (X → ℝ) → ℝ) (g : X → ℝ) :
    scoreDivergence S g g = 0 :=
  sub_self (S g g)

/-- **Definition 2 (Equivalence of composite scoring rules)**:
Two scoring rules $\tilde{S}$ and $S$ are equivalent on $\mathcal{F}$ if and only if there exists
a strictly increasing function $\tau : \mathbb{R} \to \mathbb{R}$ such that
$\tilde{S}(g, f) = \tau(S(g, f))$ for all $g, f \in \mathcal{F}$. -/
def ScoreEquivalentOn (F : Set (X → ℝ)) (S₁ S₂ : (X → ℝ) → (X → ℝ) → ℝ) : Prop :=
  ∃ τ : ℝ → ℝ, StrictMono τ ∧ ∀ g ∈ F, ∀ f ∈ F, S₁ g f = τ (S₂ g f)

theorem scoreEquivalentOn_def (F : Set (X → ℝ)) (S₁ S₂ : (X → ℝ) → (X → ℝ) → ℝ) :
    ScoreEquivalentOn F S₁ S₂ ↔
      ∃ τ : ℝ → ℝ, StrictMono τ ∧ ∀ g ∈ F, ∀ f ∈ F, S₁ g f = τ (S₂ g f) :=
  Iff.rfl

/-- Equivalence of scoring rules on $\mathcal{F}$ restricts to any subset
$\mathcal{P} \subseteq \mathcal{F}$ (in particular, to probability distributions, as stated in
Definition 2). -/
theorem ScoreEquivalentOn.mono {F P : Set (X → ℝ)} {S₁ S₂ : (X → ℝ) → (X → ℝ) → ℝ}
    (h : ScoreEquivalentOn F S₁ S₂) (hPF : P ⊆ F) :
    ScoreEquivalentOn P S₁ S₂ := by
  rcases h with ⟨τ, hτ, hEq⟩
  exact ⟨τ, hτ, fun g hg f hf ↦ hEq g (hPF hg) f (hPF hf)⟩

theorem ScoreEquivalentOn.refl (F : Set (X → ℝ)) (S : (X → ℝ) → (X → ℝ) → ℝ) :
    ScoreEquivalentOn F S S :=
  ⟨id, strictMono_id, fun _ _ _ _ ↦ rfl⟩

theorem ScoreEquivalentOn.trans {F : Set (X → ℝ)} {S₁ S₂ S₃ : (X → ℝ) → (X → ℝ) → ℝ}
    (h₁₂ : ScoreEquivalentOn F S₁ S₂) (h₂₃ : ScoreEquivalentOn F S₂ S₃) :
    ScoreEquivalentOn F S₁ S₃ := by
  rcases h₁₂ with ⟨τ₁, hτ₁, hEq₁⟩
  rcases h₂₃ with ⟨τ₂, hτ₂, hEq₂⟩
  refine ⟨τ₁ ∘ τ₂, hτ₁.comp hτ₂, fun g hg f hf ↦ ?_⟩
  rw [Function.comp_apply, ← hEq₂ g hg f hf, hEq₁ g hg f hf]

variable [MeasurableSpace X]

/-- **Definition 1 (`\label{def:divergence}`, Composite scoring rule)**:
Given $U, V : \mathbb{R} \to \mathbb{R}$ and $T : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$,
the composite scoring rule is $S(g, f) = T(\langle g U(f) \rangle, \langle V(f) \rangle)$. -/
noncomputable def compositeScore (ν : Measure X) (U V : ℝ → ℝ) (T : ℝ → ℝ → ℝ)
    (g f : X → ℝ) : ℝ :=
  T (∫ x, g x * U (f x) ∂ν) (∫ x, V (f x) ∂ν)

theorem compositeScore_def (ν : Measure X) (U V : ℝ → ℝ) (T : ℝ → ℝ → ℝ)
    (g f : X → ℝ) :
    compositeScore ν U V T g f = T (∫ x, g x * U (f x) ∂ν) (∫ x, V (f x) ∂ν) :=
  rfl

/-- **Definition 1 (`\label{def:divergence}`, Strictly proper composite scoring rule)**:
$S$ is strictly proper on $(\mathcal{F}, \mathcal{P})$ if and only if
(1) $\forall g, f \in \mathcal{F},\; S(g, f) \ge S(g, g)$, and
(2) $\forall q, p \in \mathcal{P},\; S(q, p) = S(q, q) \iff q = p$ almost everywhere. -/
def IsStrictlyProperScore (ν : Measure X) (F P : Set (X → ℝ))
    (S : (X → ℝ) → (X → ℝ) → ℝ) : Prop :=
  (∀ g ∈ F, ∀ f ∈ F, S g g ≤ S g f) ∧
    (∀ q ∈ P, ∀ p ∈ P, S q p = S q q ↔ q =ᵐ[ν] p)

theorem isStrictlyProperScore_def (ν : Measure X) (F P : Set (X → ℝ))
    (S : (X → ℝ) → (X → ℝ) → ℝ) :
    IsStrictlyProperScore ν F P S ↔
      (∀ g ∈ F, ∀ f ∈ F, S g g ≤ S g f) ∧
        (∀ q ∈ P, ∀ p ∈ P, S q p = S q q ↔ q =ᵐ[ν] p) :=
  Iff.rfl

/-- From Definition 1: if $S$ is strictly proper on $(\mathcal{F}, \mathcal{P})$, then the induced
divergence $D(g, f) = S(g, f) - S(g, g)$ is nonnegative for all $g, f \in \mathcal{F}$. -/
theorem IsStrictlyProperScore.scoreDivergence_nonneg {ν : Measure X} {F P : Set (X → ℝ)}
    {S : (X → ℝ) → (X → ℝ) → ℝ} (hS : IsStrictlyProperScore ν F P S)
    {g f : X → ℝ} (hg : g ∈ F) (hf : f ∈ F) :
    0 ≤ scoreDivergence S g f :=
  sub_nonneg.2 (hS.1 g hg f hf)

/-- Bridge to `InformationTheory.IsStochasticDivergenceOn`: the divergence induced by a strictly
proper scoring rule on $(\mathcal{F}, \mathcal{P})$ is a stochastic divergence on $\mathcal{F}$. -/
theorem IsStrictlyProperScore.isStochasticDivergenceOn {ν : Measure X} {F P : Set (X → ℝ)}
    {S : (X → ℝ) → (X → ℝ) → ℝ} (hS : IsStrictlyProperScore ν F P S) :
    InformationTheory.IsStochasticDivergenceOn F (scoreDivergence S) :=
  InformationTheory.isStochasticDivergenceOn_iff.2
    ⟨fun _ hg _ hf ↦ hS.scoreDivergence_nonneg hg hf, fun g _ ↦ scoreDivergence_self S g⟩

/-- From Definition 1: if $S$ is strictly proper on $(\mathcal{F}, \mathcal{P})$, then for all
$q, p \in \mathcal{P}$, $D(q, p) = 0 \iff q = p$ almost everywhere. -/
theorem IsStrictlyProperScore.scoreDivergence_eq_zero_iff {ν : Measure X} {F P : Set (X → ℝ)}
    {S : (X → ℝ) → (X → ℝ) → ℝ} (hS : IsStrictlyProperScore ν F P S)
    {q p : X → ℝ} (hq : q ∈ P) (hp : p ∈ P) :
    scoreDivergence S q p = 0 ↔ q =ᵐ[ν] p := by
  rw [scoreDivergence_def, sub_eq_zero, hS.2 q hq p hp]

/-- Equivalent composite scoring rules on $\mathcal{F}$ (with $\mathcal{P} \subseteq \mathcal{F}$)
have identical strict properness. -/
theorem ScoreEquivalentOn.isStrictlyProperScore_iff {ν : Measure X} {F P : Set (X → ℝ)}
    {S₁ S₂ : (X → ℝ) → (X → ℝ) → ℝ} (hEq : ScoreEquivalentOn F S₁ S₂) (hPF : P ⊆ F) :
    IsStrictlyProperScore ν F P S₁ ↔ IsStrictlyProperScore ν F P S₂ := by
  rcases hEq with ⟨τ, hτ, hS⟩
  constructor
  · rintro ⟨hmin, heq⟩
    refine ⟨fun g hg f hf ↦ ?_, fun q hq p hp ↦ ?_⟩
    · have hle := hmin g hg f hf
      rw [hS g hg g hg, hS g hg f hf] at hle
      exact hτ.le_iff_le.1 hle
    · have hiff := heq q hq p hp
      rw [hS q (hPF hq) p (hPF hp), hS q (hPF hq) q (hPF hq), hτ.injective.eq_iff] at hiff
      exact hiff
  · rintro ⟨hmin, heq⟩
    refine ⟨fun g hg f hf ↦ ?_, fun q hq p hp ↦ ?_⟩
    · rw [hS g hg g hg, hS g hg f hf]
      exact hτ.monotone (hmin g hg f hf)
    · rw [hS q (hPF hq) p (hPF hp), hS q (hPF hq) q (hPF hq), hτ.injective.eq_iff]
      exact heq q hq p hp

end CompositeScoringRules

/-! ### Section 2: Definition 3 (Affine transformation and affine invariant divergence) -/

section AffineInvariance

variable {d : ℕ}

/-- The density-normalized affine transformation of a function $q : \mathbb{R}^d \to \mathbb{R}$
from Section 2:
$q_{\bm{\Sigma}, \bm{\mu}}(\bm{x}) = |\det \bm{\Sigma}| \, q(\bm{\Sigma}\bm{x} + \bm{\mu})$. -/
noncomputable def affineTransform (M : Matrix (Fin d) (Fin d) ℝ) (μ : Fin d → ℝ)
    (q : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  |M.det| * q (M.mulVec x + μ)

theorem affineTransform_def (M : Matrix (Fin d) (Fin d) ℝ) (μ : Fin d → ℝ)
    (q : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    affineTransform M μ q x = |M.det| * q (M.mulVec x + μ) :=
  rfl

/-- The unnormalized coordinate affine transformation
$\tilde{q}_{\bm{\Sigma}, \bm{\mu}}(\bm{x}) = q(\bm{\Sigma}\bm{x} + \bm{\mu})$. -/
def unnormalizedAffineTransform (M : Matrix (Fin d) (Fin d) ℝ) (μ : Fin d → ℝ)
    (q : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  q (M.mulVec x + μ)

theorem unnormalizedAffineTransform_def (M : Matrix (Fin d) (Fin d) ℝ) (μ : Fin d → ℝ)
    (q : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    unnormalizedAffineTransform M μ q x = q (M.mulVec x + μ) :=
  rfl

private noncomputable def affineMeasurableEquiv {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (μ : Fin d → ℝ) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
  let hU : IsUnit M.det := isUnit_iff_ne_zero.2 hM
  let eL : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { Matrix.toLin' M with
      invFun := Matrix.toLin' M⁻¹
      left_inv := fun x ↦ by
        change (Matrix.toLin' M⁻¹) ((Matrix.toLin' M) x) = x
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul,
          Matrix.nonsing_inv_mul M hU, Matrix.toLin'_one, LinearMap.id_apply]
      right_inv := fun x ↦ by
        change (Matrix.toLin' M) ((Matrix.toLin' M⁻¹) x) = x
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul,
          Matrix.mul_nonsing_inv M hU, Matrix.toLin'_one, LinearMap.id_apply] }
  eL.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addRight μ)

private lemma map_affineMeasurableEquiv_volume {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (μ : Fin d → ℝ) :
    Measure.map (affineMeasurableEquiv hM μ) (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal |(M.det)⁻¹| • (volume : Measure (Fin d → ℝ)) := by
  have hcomp : (affineMeasurableEquiv hM μ : (Fin d → ℝ) → (Fin d → ℝ)) =
      (fun y ↦ y + μ) ∘ (Matrix.toLin' M) := rfl
  rw [hcomp, ← Measure.map_map (measurable_add_const μ)
      (Matrix.toLin' M).continuous_of_finiteDimensional.measurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hM, Measure.map_smul, map_add_right_eq_self]
  exact (measurable_add_const μ).aemeasurable

/-- An invertible affine map $x \mapsto M x + \mu$ preserves almost-everywhere properties with
respect to Lebesgue measure on $\mathbb{R}^d$. -/
theorem ae_comp_mulVec_add_iff {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (μ : Fin d → ℝ) {P : (Fin d → ℝ) → Prop} :
    (∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), P (M.mulVec x + μ)) ↔
      ∀ᵐ y ∂(volume : Measure (Fin d → ℝ)), P y := by
  let e := affineMeasurableEquiv hM μ
  have hmap : Measure.map e (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal |(M.det)⁻¹| • (volume : Measure (Fin d → ℝ)) :=
    map_affineMeasurableEquiv_volume hM μ
  have hqmp : QuasiMeasurePreserving e (volume : Measure (Fin d → ℝ)) volume :=
    ⟨e.measurable.aemeasurable, by rw [hmap]; exact Measure.AbsolutelyContinuous.smul_left .rfl _⟩
  have hsymm_map : Measure.map e.symm (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal |M.det| • (volume : Measure (Fin d → ℝ)) := by
    have hmul : ENNReal.ofReal |M.det| * ENNReal.ofReal |(M.det)⁻¹| = 1 := by
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hM, abs_one,
        ENNReal.ofReal_one]
    have h1 : Measure.map e.symm (Measure.map e (volume : Measure (Fin d → ℝ))) = volume := by
      rw [Measure.map_map e.symm.measurable e.measurable]
      simp
    rw [hmap, Measure.map_smul] at h1
    · have h2 := congrArg (ENNReal.ofReal |M.det| • ·) h1
      rw [smul_smul, hmul, one_smul] at h2
      exact h2
    · exact e.symm.measurable.aemeasurable
  have hqmp_symm : QuasiMeasurePreserving e.symm (volume : Measure (Fin d → ℝ)) volume :=
    ⟨e.symm.measurable.aemeasurable, by
      rw [hsymm_map]; exact Measure.AbsolutelyContinuous.smul_left .rfl _⟩
  constructor
  · intro h
    filter_upwards [hqmp_symm.ae h] with y hy
    have he : M.mulVec (e.symm y) + μ = y := e.apply_symm_apply y
    rwa [he] at hy
  · intro h
    exact hqmp.ae h

/-- **Lebesgue change-of-variables formula for invertible affine transformations**:
for any invertible matrix $\bm{\Sigma} \in \mathbb{R}^{d \times d}$ ($\det \bm{\Sigma} \neq 0$),
translation vector $\bm{\mu} \in \mathbb{R}^d$, and function $F : \mathbb{R}^d \to \mathbb{R}$,
$\int_{\mathbb{R}^d} F(\bm{\Sigma}\bm{x} + \bm{\mu}) \, d\bm{x} =
|\det \bm{\Sigma}|^{-1} \int_{\mathbb{R}^d} F(\bm{y}) \, d\bm{y}$. -/
theorem integral_comp_mulVec_add {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (μ : Fin d → ℝ) (F : (Fin d → ℝ) → ℝ) :
    (∫ x : Fin d → ℝ, F (M.mulVec x + μ)) = |M.det|⁻¹ * ∫ y : Fin d → ℝ, F y := by
  have happly : ∀ x, M.mulVec x + μ = affineMeasurableEquiv hM μ x := fun _ ↦ rfl
  simp_rw [happly]
  rw [(integral_map_equiv (affineMeasurableEquiv hM μ) F).symm,
    map_affineMeasurableEquiv_volume hM μ, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv]

/-- Under $g_{\bm{\Sigma}, \bm{\mu}}(\bm{x}) = |\det \bm{\Sigma}| g(\bm{\Sigma}\bm{x} + \bm{\mu})$,
the total integral is preserved: $\langle g_{\bm{\Sigma}, \bm{\mu}} \rangle = \langle g \rangle$. -/
theorem expectIntegral_affineTransform {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (μ : Fin d → ℝ) (g : (Fin d → ℝ) → ℝ) :
    expectIntegral volume (affineTransform M μ g) = expectIntegral volume g := by
  have habs : |M.det| ≠ 0 := abs_ne_zero.2 hM
  rw [expectIntegral_def, expectIntegral_def]
  simp only [affineTransform_def]
  rw [integral_const_mul, integral_comp_mulVec_add hM μ g, ← mul_assoc,
    mul_inv_cancel₀ habs, one_mul]

/-- Under $g_{\bm{\Sigma}, \bm{\mu}}(\bm{x}) = |\det \bm{\Sigma}| g(\bm{\Sigma}\bm{x} + \bm{\mu})$,
the $(1+\gamma)$-power integral scales by $|\det \bm{\Sigma}|^\gamma$:
$\langle g_{\bm{\Sigma}, \bm{\mu}}^{1+\gamma} \rangle =
|\det \bm{\Sigma}|^\gamma \langle g^{1+\gamma} \rangle$. -/
theorem powerIntegral_affineTransform {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (μ : Fin d → ℝ) (γ : ℝ) {g : (Fin d → ℝ) → ℝ} (hg : ∀ᵐ x ∂volume, 0 ≤ g x) :
    powerIntegral volume γ (affineTransform M μ g) =
      |M.det| ^ γ * powerIntegral volume γ g := by
  have habs_pos : 0 < |M.det| := abs_pos.2 hM
  rw [powerIntegral_def, powerIntegral_def]
  have hfun : (fun x ↦ (affineTransform M μ g x) ^ (1 + γ)) =ᵐ[volume]
      fun x ↦ |M.det| ^ (1 + γ) * (g (M.mulVec x + μ)) ^ (1 + γ) := by
    filter_upwards [(ae_comp_mulVec_add_iff hM μ).2 hg] with x hx
    rw [affineTransform_def, Real.mul_rpow habs_pos.le hx]
  rw [integral_congr_ae hfun, integral_const_mul,
    integral_comp_mulVec_add hM μ (fun y ↦ g y ^ (1 + γ)), ← mul_assoc]
  congr 1
  rw [Real.rpow_add habs_pos 1 γ, Real.rpow_one, mul_comm (|M.det| : ℝ), mul_assoc,
    mul_inv_cancel₀ habs_pos.ne', mul_one]

/-- Under $g_{\bm{\Sigma}, \bm{\mu}}$ and $f_{\bm{\Sigma}, \bm{\mu}}$, the cross power integral
scales by $|\det \bm{\Sigma}|^\gamma$:
$\langle g_{\bm{\Sigma}, \bm{\mu}} f_{\bm{\Sigma}, \bm{\mu}}^\gamma \rangle =
|\det \bm{\Sigma}|^\gamma \langle g f^\gamma \rangle$. -/
theorem crossPowerIntegral_affineTransform {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (μ : Fin d → ℝ) (γ : ℝ) (g : (Fin d → ℝ) → ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ᵐ x ∂volume, 0 ≤ f x) :
    crossPowerIntegral volume γ (affineTransform M μ g) (affineTransform M μ f) =
      |M.det| ^ γ * crossPowerIntegral volume γ g f := by
  have habs_pos : 0 < |M.det| := abs_pos.2 hM
  rw [crossPowerIntegral_def, crossPowerIntegral_def]
  have hfun : (fun x ↦ affineTransform M μ g x * (affineTransform M μ f x) ^ γ) =ᵐ[volume]
      fun x ↦ (|M.det| * |M.det| ^ γ) * (g (M.mulVec x + μ) * f (M.mulVec x + μ) ^ γ) := by
    filter_upwards [(ae_comp_mulVec_add_iff hM μ).2 hf] with x hx
    rw [affineTransform_def, affineTransform_def, Real.mul_rpow habs_pos.le hx]
    ring
  rw [integral_congr_ae hfun, integral_const_mul,
    integral_comp_mulVec_add hM μ (fun y ↦ g y * f y ^ γ), ← mul_assoc]
  congr 1
  rw [mul_comm (|M.det| : ℝ), mul_assoc, mul_inv_cancel₀ habs_pos.ne', mul_one]

/-- Under $g_{\bm{\Sigma}, \bm{\mu}}$ and $f_{\bm{\Sigma}, \bm{\mu}}$, the relative-entropy integral
is invariant:
$\left\langle g_{\bm{\Sigma}, \bm{\mu}} \log
\frac{g_{\bm{\Sigma}, \bm{\mu}}}{f_{\bm{\Sigma}, \bm{\mu}}} \right\rangle =
\left\langle g \log \frac{g}{f} \right\rangle$. -/
theorem relEntropyIntegral_affineTransform {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (μ : Fin d → ℝ) (g f : (Fin d → ℝ) → ℝ) :
    relEntropyIntegral volume (affineTransform M μ g) (affineTransform M μ f) =
      relEntropyIntegral volume g f := by
  have habs : |M.det| ≠ 0 := abs_ne_zero.2 hM
  rw [relEntropyIntegral_def, relEntropyIntegral_def]
  have hfun : (fun x ↦ affineTransform M μ g x *
        Real.log (affineTransform M μ g x / affineTransform M μ f x)) =
      fun x ↦ |M.det| * (g (M.mulVec x + μ) *
        Real.log (g (M.mulVec x + μ) / f (M.mulVec x + μ))) := by
    ext x
    rw [affineTransform_def, affineTransform_def, mul_div_mul_left _ _ habs, mul_assoc]
  rw [hfun, integral_const_mul,
    integral_comp_mulVec_add hM μ (fun y ↦ g y * Real.log (g y / f y)),
    ← mul_assoc, mul_inv_cancel₀ habs, one_mul]

/-- Under the unnormalized coordinate transformation
$\tilde{g}(\bm{x}) = g(\bm{\Sigma}\bm{x} + \bm{\mu})$,
$\langle \tilde{g} \rangle = |\det \bm{\Sigma}|^{-1} \langle g \rangle$. -/
theorem expectIntegral_unnormalizedAffineTransform {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (μ : Fin d → ℝ) (g : (Fin d → ℝ) → ℝ) :
    expectIntegral volume (unnormalizedAffineTransform M μ g) =
      |M.det|⁻¹ * expectIntegral volume g :=
  integral_comp_mulVec_add hM μ g

/-- Under the unnormalized coordinate transformation
$\tilde{g}(\bm{x}) = g(\bm{\Sigma}\bm{x} + \bm{\mu})$,
$\left\langle \tilde{g} \log \frac{\tilde{g}}{\tilde{f}} \right\rangle =
|\det \bm{\Sigma}|^{-1} \left\langle g \log \frac{g}{f} \right\rangle$. -/
theorem relEntropyIntegral_unnormalizedAffineTransform {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.det ≠ 0) (μ : Fin d → ℝ) (g f : (Fin d → ℝ) → ℝ) :
    relEntropyIntegral volume (unnormalizedAffineTransform M μ g)
      (unnormalizedAffineTransform M μ f) =
      |M.det|⁻¹ * relEntropyIntegral volume g f :=
  integral_comp_mulVec_add hM μ (fun y ↦ g y * Real.log (g y / f y))

/-- **Definition 3 (`\label{def:affine_invariance}`, Affine invariant divergence with scale $h$)**:
A divergence $D$ on a function class $\mathcal{F}$ on $\mathbb{R}^d$ is affine invariant with scale
function $h$ if
$h(\bm{\Sigma}, \bm{\mu}) D(g_{\bm{\Sigma}, \bm{\mu}}, f_{\bm{\Sigma}, \bm{\mu}}) = D(g, f)$
for all $g, f \in \mathcal{F}$, all invertible $\bm{\Sigma} \in \mathbb{R}^{d \times d}$, and all
$\bm{\mu} \in \mathbb{R}^d$. -/
def IsAffineInvariantWith (F : Set ((Fin d → ℝ) → ℝ))
    (D : ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ) → ℝ)
    (h : Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ g ∈ F, ∀ f ∈ F, ∀ M : Matrix (Fin d) (Fin d) ℝ, M.det ≠ 0 → ∀ μ : Fin d → ℝ,
    h M μ * D (affineTransform M μ g) (affineTransform M μ f) = D g f

/-- **Definition 3 (`\label{def:affine_invariance}`, Affine invariant divergence)**:
$D$ is affine invariant on $\mathcal{F}$ if there exists a scale function $h$ such that
`IsAffineInvariantWith F D h` holds. -/
def IsAffineInvariant (F : Set ((Fin d → ℝ) → ℝ))
    (D : ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ) → ℝ) : Prop :=
  ∃ h : Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) → ℝ, IsAffineInvariantWith F D h

end AffineInvariance

end Papers.arxiv_2504_17008
