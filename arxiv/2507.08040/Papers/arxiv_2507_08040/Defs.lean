module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Dukhovny,
"Conditional Probability formula as a consequence of the Insufficient Reason Principle",
arXiv:2507.08040 (v1), https://arxiv.org/abs/2507.08040v1.
Original paper copyright (c) 2025 Alexander Dukhovny, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2507_08040/README.md.
-/

public import PaperLib.InformationTheory.Divergence.ChainShannonEntropy
public import PaperLib.InformationTheory.Divergence.MaxRelativeDivergence

/-!
# Core Definitions for Conditional Probability via Maximum Relative Divergence

Paper-scoped recalls of the grading-function, chain relative divergence, and Maximum Relative
Divergence Principle (MRDP) definitions from `PaperLib.InformationTheory.Divergence`, together
with the three-event inclusion chain $W = \{\emptyset, A \cap B, A\}$, prior and candidate
conditional grading functions, and two-step relative-divergence objective for arXiv:2507.08040 (v1).
All results use standard Lean axioms.
-/

public section

open InformationTheory MeasureTheory
open scoped ProbabilityTheory ENNReal

namespace Papers.arxiv_2507_08040

/-! ### Grading functions, chain relative divergence, and MRDP recalls -/

/-- Order-comonotonic grading function on a type with `<`. -/
abbrev IsGradingFunction {W : Type*} [LT W] (F : W → ℝ) : Prop :=
  InformationTheory.IsGradingFunction F

/-- Natural $\mathbb{Z}$-indexing grading function $I(w_k) = k$. -/
abbrev intIndexingGrading {W : Type*} [LE W] (w : ℤ ≃o W) : W → ℝ :=
  InformationTheory.intIndexingGrading w

/-- Natural finite indexing grading function $I(w_k) = k$ along `Fin n ≃o W`. -/
abbrev finIndexingGrading {W : Type*} [LE W] {n : ℕ} (w : Fin n ≃o W) : W → ℝ :=
  InformationTheory.finIndexingGrading w

/-- Increment $F(y) - F(x)$ across a covering step $x \lessdot y$. -/
abbrev covStepIncrement {W : Type*} [Preorder W] (F : W → ℝ)
    (e : {p : W × W // p.1 ⋖ p.2}) : ℝ :=
  InformationTheory.covStepIncrement F e

/-- Intrinsic covering-step relative divergence $\mathcal{D}(F \Vert G)\vert_W$. -/
noncomputable abbrev chainRelDiv {W : Type*} [Preorder W] (F G : W → ℝ) : ℝ :=
  InformationTheory.chainRelDiv F G

/-- Summability guard for the covering-step series defining `chainRelDiv F G`. -/
abbrev SummableChainRelDiv {W : Type*} [Preorder W] (F G : W → ℝ) : Prop :=
  InformationTheory.SummableChainRelDiv F G

/-- $\mathbb{Z}$-indexed step increment $\Delta_k F = F(w_k) - F(w_{k - 1})$. -/
abbrev intChainIncrement {W : Type*} (w : ℤ → W) (F : W → ℝ) (k : ℤ) : ℝ :=
  InformationTheory.intChainIncrement w F k

/-- $\mathbb{Z}$-indexed chain relative divergence along $w : \mathbb{Z} \to W$. -/
noncomputable abbrev intChainRelDiv {W : Type*} (w : ℤ → W) (F G : W → ℝ) : ℝ :=
  InformationTheory.intChainRelDiv w F G

/-- Cumulative distribution function $F_\mu(x) = \mu_{\mathbb{R}}((-\infty, x])$. -/
noncomputable abbrev chainCDF {W : Type*} [Preorder W] [MeasurableSpace W] (μ : Measure W)
    (x : W) : ℝ :=
  InformationTheory.chainCDF μ x

/-- Finite-chain cumulative distribution function associated with `p : PMF (Fin n)`. -/
noncomputable abbrev finChainCDF {W : Type*} [LE W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (p : PMF (Fin n)) (x : W) : ℝ :=
  InformationTheory.finChainCDF w p x

/-- Grading functions on $W$ with greatest lower bound $a$ and least upper bound $b$. -/
abbrev gradingFunctionsWithBounds (W : Type*) [Preorder W] (a b : ℝ) : Set (W → ℝ) :=
  InformationTheory.gradingFunctionsWithBounds W a b

/-- Maximum Relative Divergence Principle (MRDP) optimality predicate on `𝒜`. -/
abbrev IsMaxRelDivGrading {W : Type*} [Preorder W] (G : W → ℝ) (a b : ℝ) (𝒜 : Set (W → ℝ))
    (F : W → ℝ) : Prop :=
  InformationTheory.IsMaxRelDivGrading G a b 𝒜 F

/-- Canonical affine-rescaled grading function matching endpoint bounds $[a, b]$. -/
noncomputable abbrev rescaledGrading {W : Type*} [LE W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (G : W → ℝ) (a b : ℝ) (x : W) : ℝ :=
  InformationTheory.rescaledGrading w G a b x

/-! ### Three-event inclusion chain $W = \{\emptyset, A \cap B, A\}$ -/

/-- Three-event inclusion chain $W = \{\emptyset, A \cap B, A\}$ associated with $A, B$. -/
def eventChain {Ω : Type*} (A B : Set Ω) : Set (Set Ω) :=
  {∅, A ∩ B, A}

/-- Definitional unfolding of `eventChain`. -/
theorem eventChain_def {Ω : Type*} (A B : Set Ω) :
    eventChain A B = {∅, A ∩ B, A} := by
  rfl

@[simp, grind =]
theorem mem_eventChain_iff {Ω : Type*} {A B S : Set Ω} :
    S ∈ eventChain A B ↔ S = ∅ ∨ S = A ∩ B ∨ S = A := by
  simp [eventChain_def]

/-- For any subsets $A, B \subseteq \Omega$, `eventChain A B` is a chain under `⊆`. -/
theorem isChain_eventChain {Ω : Type*} (A B : Set Ω) :
    IsChain (· ⊆ ·) (eventChain A B) := by
  intro X hX Y hY _
  rcases mem_eventChain_iff.1 hX with rfl | rfl | rfl <;>
    rcases mem_eventChain_iff.1 hY with rfl | rfl | rfl
  all_goals simp [Set.empty_subset]

/-- The bottom element $\emptyset$ of `eventChain A B`. -/
def emptyEvent {Ω : Type*} (A B : Set Ω) : eventChain A B :=
  ⟨∅, by simp⟩

/-- Definitional unfolding of `emptyEvent`. -/
theorem emptyEvent_def {Ω : Type*} (A B : Set Ω) :
    emptyEvent A B = ⟨∅, by simp⟩ := by rfl

@[simp, grind =]
theorem coe_emptyEvent {Ω : Type*} (A B : Set Ω) :
    (emptyEvent A B : Set Ω) = ∅ := by rfl

/-- The middle element $A \cap B$ of `eventChain A B`. -/
def interEvent {Ω : Type*} (A B : Set Ω) : eventChain A B :=
  ⟨A ∩ B, by simp⟩

/-- Definitional unfolding of `interEvent`. -/
theorem interEvent_def {Ω : Type*} (A B : Set Ω) :
    interEvent A B = ⟨A ∩ B, by simp⟩ := by rfl

@[simp, grind =]
theorem coe_interEvent {Ω : Type*} (A B : Set Ω) :
    (interEvent A B : Set Ω) = A ∩ B := by rfl

/-- The top element $A$ of `eventChain A B`. -/
def baseEvent {Ω : Type*} (A B : Set Ω) : eventChain A B :=
  ⟨A, by simp⟩

/-- Definitional unfolding of `baseEvent`. -/
theorem baseEvent_def {Ω : Type*} (A B : Set Ω) :
    baseEvent A B = ⟨A, by simp⟩ := by rfl

@[simp, grind =]
theorem coe_baseEvent {Ω : Type*} (A B : Set Ω) :
    (baseEvent A B : Set Ω) = A := by rfl

/-- Every element of `eventChain A B` is `emptyEvent`, `interEvent`, or `baseEvent`. -/
theorem eq_emptyEvent_or_interEvent_or_baseEvent {Ω : Type*} {A B : Set Ω}
    (S : eventChain A B) :
    S = emptyEvent A B ∨ S = interEvent A B ∨ S = baseEvent A B := by
  rcases S with ⟨S, hS⟩
  rcases mem_eventChain_iff.1 hS with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-! ### Prior grading, candidate conditional grading, and two-step objective -/

/-- Prior ("null") grading function $G(S) = \mu_{\mathbb{R}}(S)$ on `eventChain A B`. -/
noncomputable def priorEventGrading {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Set Ω) (S : eventChain A B) : ℝ :=
  μ.real (S : Set Ω)

/-- Definitional unfolding of `priorEventGrading`. -/
theorem priorEventGrading_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A B : Set Ω) :
    priorEventGrading μ A B = fun S : eventChain A B ↦ μ.real (S : Set Ω) := by rfl

@[simp, grind =]
theorem priorEventGrading_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Set Ω) (S : eventChain A B) :
    priorEventGrading μ A B S = μ.real (S : Set Ω) := by rfl

@[grind =]
theorem priorEventGrading_emptyEvent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Set Ω) :
    priorEventGrading μ A B (emptyEvent A B) = 0 := by simp

@[grind =]
theorem priorEventGrading_interEvent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Set Ω) :
    priorEventGrading μ A B (interEvent A B) = μ.real (A ∩ B) := by simp

@[grind =]
theorem priorEventGrading_baseEvent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Set Ω) :
    priorEventGrading μ A B (baseEvent A B) = μ.real A := by simp

/-- Candidate conditional grading function $F_x$ assigning $0$ to $\emptyset$, $x$ to $A \cap B$,
and $1$ to $A$. -/
noncomputable def condCandidateGrading {Ω : Type*} (A B : Set Ω) (x : ℝ)
    (S : eventChain A B) : ℝ := by
  classical
  exact if (S : Set Ω) = ∅ then 0 else if (S : Set Ω) = A ∩ B then x else 1

/-- Definitional unfolding of `condCandidateGrading`. -/
theorem condCandidateGrading_def {Ω : Type*} (A B : Set Ω) (x : ℝ) (S : eventChain A B) :
    condCandidateGrading A B x S = by
      classical
      exact if (S : Set Ω) = ∅ then 0 else if (S : Set Ω) = A ∩ B then x else 1 := by rfl

@[simp, grind =]
theorem condCandidateGrading_emptyEvent {Ω : Type*} (A B : Set Ω) (x : ℝ) :
    condCandidateGrading A B x (emptyEvent A B) = 0 := by
  rw [condCandidateGrading_def]; simp

@[simp, grind =]
theorem condCandidateGrading_interEvent {Ω : Type*} {A B : Set Ω}
    (h₁ : (∅ : Set Ω) ⊂ A ∩ B) (x : ℝ) :
    condCandidateGrading A B x (interEvent A B) = x := by
  rw [condCandidateGrading_def]; simp [h₁.ne']

@[simp, grind =]
theorem condCandidateGrading_baseEvent {Ω : Type*} {A B : Set Ω}
    (h₁ : (∅ : Set Ω) ⊂ A ∩ B) (h₂ : A ∩ B ⊂ A) (x : ℝ) :
    condCandidateGrading A B x (baseEvent A B) = 1 := by
  rw [condCandidateGrading_def]; simp [(h₁.trans h₂).ne', h₂.ne']

@[simp, grind =]
theorem condCandidateGrading_inj_iff {Ω : Type*} {A B : Set Ω}
    (h₁ : (∅ : Set Ω) ⊂ A ∩ B) {x y : ℝ} :
    condCandidateGrading A B x = condCandidateGrading A B y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hval := congrFun h (interEvent A B)
  rwa [condCandidateGrading_interEvent h₁, condCandidateGrading_interEvent h₁] at hval

/-- Explicit two-step relative divergence objective
$q(x) = -x \log(x / p_1) - (1 - x) \log((1 - x) / (p_2 - p_1))$. -/
noncomputable def cpObjective (p₁ p₂ x : ℝ) : ℝ :=
  - x * Real.log (x / p₁) - (1 - x) * Real.log ((1 - x) / (p₂ - p₁))

/-- Definitional unfolding of `cpObjective`. -/
theorem cpObjective_def (p₁ p₂ : ℝ) :
    cpObjective p₁ p₂ =
      fun x ↦ - x * Real.log (x / p₁) - (1 - x) * Real.log ((1 - x) / (p₂ - p₁)) := by rfl

@[simp, grind =]
theorem cpObjective_apply (p₁ p₂ x : ℝ) :
    cpObjective p₁ p₂ x =
      - x * Real.log (x / p₁) - (1 - x) * Real.log ((1 - x) / (p₂ - p₁)) := by rfl

end Papers.arxiv_2507_08040
