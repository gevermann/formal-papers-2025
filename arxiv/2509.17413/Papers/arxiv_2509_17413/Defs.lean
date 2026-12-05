module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Distributionally Robust
   Safety Verification of Neural Networks via Worst-Case CVaR", arXiv:2509.17413 (v1),
   https://arxiv.org/abs/2509.17413. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.ResNet
public import PaperLib.Optimization.Conic.WorstCaseCvar

/-!
# Core Definitions for Risk-Aware Neural Network Safety Verification

Core predicates, homogeneous augmented vectors, block-stacking operators, and unrolled RNN
structure for Masako Kishida, *"Distributionally Robust Safety Verification of Neural Networks via
Worst-Case CVaR"*, `arXiv:2509.17413v1`, built on canonical `PaperLib` carriers.
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2509_17413

/-! ### Canonical Upstream Carrier Recalls -/

/-- Second-order moment ambiguity set `𝒫(μ, Σ)` (`Section II`). -/
abbrev momentAmbiguitySet := @ProbabilityTheory.momentAmbiguitySet

/-- Augmented second-order moment matrix `Ω(μ, Σ)` (`\eqref{eq:omega}`). -/
abbrev augmentedMomentMatrix := @ProbabilityTheory.augmentedMomentMatrix

/-- Conditional Value-at-Risk `ℙ-CVaR_ε` (`Definition II.1`). -/
abbrev cvar := @ProbabilityTheory.cvar

/-- Worst-Case Conditional Value-at-Risk `WC-CVaR_{ℱ, ε}` (`Definition II.1`). -/
abbrev wcCvar := @ProbabilityTheory.wcCvar

/-- Scalar ReLU activation `φ(t) = max t 0` (`Appendix A`). -/
abbrev relu := NeuralNetwork.relu

/-- Quadratic ellipsoid `{x | (x - c)ᵀ P⁻¹ (x - c) ≤ 1}` (`Section III.G`, `Lemma IV.1`). -/
abbrev quadraticEllipsoid := @Matrix.quadraticEllipsoid

/-! ### Risk-Aware and Activation Quadratic Constraints -/

section QuadraticConstraints

/-- Augmented homogeneous vector `[xᵀ  1]ᵀ ∈ ℝ^{ι ⊕ Unit}`. -/
def augVec {ι : Type*} (x : ι → ℝ) : ι ⊕ Unit → ℝ :=
  Sum.elim x (fun _ ↦ 1)

theorem augVec_def {ι : Type*} (x : ι → ℝ) : augVec x = Sum.elim x (fun _ ↦ 1) := by
  unfold augVec; rfl

@[simp]
theorem augVec_inl {ι : Type*} (x : ι → ℝ) (i : ι) : augVec x (Sum.inl i) = x i := by
  unfold augVec; rfl

@[simp]
theorem augVec_inr {ι : Type*} (x : ι → ℝ) (u : Unit) : augVec x (Sum.inr u) = 1 := by
  unfold augVec; rfl

/-- Homogeneous augmented quadratic form `[xᵀ  1] H [xᵀ  1]ᵀ`. -/
def augQuadForm {ι : Type*} [Fintype ι] (H : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) (x : ι → ℝ) : ℝ :=
  augVec x ⬝ᵥ H *ᵥ augVec x

theorem augQuadForm_def {ι : Type*} [Fintype ι]
    (H : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) (x : ι → ℝ) :
    augQuadForm H x = augVec x ⬝ᵥ H *ᵥ augVec x := by
  unfold augQuadForm; rfl

@[simp]
theorem augQuadForm_neg {ι : Type*} [Fintype ι]
    (H : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) (x : ι → ℝ) :
    augQuadForm (-H) x = -augQuadForm H x := by
  simp only [augQuadForm_def, neg_mulVec, dotProduct_neg]

/-- Risk-aware quadratic constraint (`Definition III.1`, `\eqref{eq:QC}`): `H.IsSymm` and
`WC-CVaR_{ℱ, ε}([xᵀ  1] H [xᵀ  1]ᵀ) ≤ 0`. -/
def SatisfiesRiskAwareQC {ι : Type*} [Fintype ι]
    (ℱ : Set (Measure (EuclideanSpace ℝ ι))) (ε : ℝ)
    (H : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) : Prop :=
  H.IsSymm ∧
    ProbabilityTheory.wcCvar ℱ ε (fun x : EuclideanSpace ℝ ι ↦ augQuadForm H x.ofLp) ≤ 0

@[simp]
theorem satisfiesRiskAwareQC_iff {ι : Type*} [Fintype ι]
    {ℱ : Set (Measure (EuclideanSpace ℝ ι))} {ε : ℝ}
    {H : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} :
    SatisfiesRiskAwareQC ℱ ε H ↔
      H.IsSymm ∧
        ProbabilityTheory.wcCvar ℱ ε (fun x : EuclideanSpace ℝ ι ↦ augQuadForm H x.ofLp) ≤ 0 := by
  unfold SatisfiesRiskAwareQC; exact Iff.rfl

/-- Ambiguity set `ℱ` satisfies the risk-aware QC defined by `ℋ` (`Definition III.1`,
`\eqref{eq:input}`). -/
def SatisfiesRiskAwareQCSet {ι : Type*} [Fintype ι]
    (ℱ : Set (Measure (EuclideanSpace ℝ ι))) (ε : ℝ)
    (ℋ : Set (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ)) : Prop :=
  ∀ H ∈ ℋ, SatisfiesRiskAwareQC ℱ ε H

@[simp]
theorem satisfiesRiskAwareQCSet_iff {ι : Type*} [Fintype ι]
    {ℱ : Set (Measure (EuclideanSpace ℝ ι))} {ε : ℝ}
    {ℋ : Set (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ)} :
    SatisfiesRiskAwareQCSet ℱ ε ℋ ↔ ∀ H ∈ ℋ, SatisfiesRiskAwareQC ℱ ε H := by
  unfold SatisfiesRiskAwareQCSet; exact Iff.rfl

/-- Augmented activation vector `[zᵀ  φ(z)ᵀ  1]ᵀ ∈ ℝ^{(α ⊕ α) ⊕ Unit}`. -/
def actAugVec {α : Type*} (φ : ℝ → ℝ) (z : α → ℝ) : (α ⊕ α) ⊕ Unit → ℝ :=
  Sum.elim (Sum.elim z (fun i ↦ φ (z i))) (fun _ ↦ 1)

theorem actAugVec_def {α : Type*} (φ : ℝ → ℝ) (z : α → ℝ) :
    actAugVec φ z = Sum.elim (Sum.elim z (fun i ↦ φ (z i))) (fun _ ↦ 1) := by
  unfold actAugVec; rfl

@[simp]
theorem actAugVec_inl_inl {α : Type*} (φ : ℝ → ℝ) (z : α → ℝ) (i : α) :
    actAugVec φ z (Sum.inl (Sum.inl i)) = z i := by
  unfold actAugVec; rfl

@[simp]
theorem actAugVec_inl_inr {α : Type*} (φ : ℝ → ℝ) (z : α → ℝ) (i : α) :
    actAugVec φ z (Sum.inl (Sum.inr i)) = φ (z i) := by
  unfold actAugVec; rfl

@[simp]
theorem actAugVec_inr {α : Type*} (φ : ℝ → ℝ) (z : α → ℝ) (u : Unit) :
    actAugVec φ z (Sum.inr u) = 1 := by
  unfold actAugVec; rfl

/-- Coordinatewise activation `φ` satisfies the deterministic QC defined by `𝒬`
(`\eqref{eq:Q}`). -/
def SatisfiesActivationQC {α : Type*} [Fintype α] (φ : ℝ → ℝ)
    (𝒬 : Set (Matrix ((α ⊕ α) ⊕ Unit) ((α ⊕ α) ⊕ Unit) ℝ)) : Prop :=
  ∀ Q ∈ 𝒬, Q.IsSymm ∧ ∀ z : α → ℝ, 0 ≤ actAugVec φ z ⬝ᵥ Q *ᵥ actAugVec φ z

@[simp]
theorem satisfiesActivationQC_iff {α : Type*} [Fintype α] {φ : ℝ → ℝ}
    {𝒬 : Set (Matrix ((α ⊕ α) ⊕ Unit) ((α ⊕ α) ⊕ Unit) ℝ)} :
    SatisfiesActivationQC φ 𝒬 ↔
      ∀ Q ∈ 𝒬, Q.IsSymm ∧ ∀ z : α → ℝ, 0 ≤ actAugVec φ z ⬝ᵥ Q *ᵥ actAugVec φ z := by
  unfold SatisfiesActivationQC; exact Iff.rfl

/-- Input-output augmented vector `[xᵀ  yᵀ  1]ᵀ ∈ ℝ^{(α ⊕ β) ⊕ Unit}`. -/
def outputAugVec {α β : Type*} (x : α → ℝ) (y : β → ℝ) : (α ⊕ β) ⊕ Unit → ℝ :=
  Sum.elim (Sum.elim x y) (fun _ ↦ 1)

theorem outputAugVec_def {α β : Type*} (x : α → ℝ) (y : β → ℝ) :
    outputAugVec x y = Sum.elim (Sum.elim x y) (fun _ ↦ 1) := by
  unfold outputAugVec; rfl

@[simp]
theorem outputAugVec_inl_inl {α β : Type*} (x : α → ℝ) (y : β → ℝ) (i : α) :
    outputAugVec x y (Sum.inl (Sum.inl i)) = x i := by
  unfold outputAugVec; rfl

@[simp]
theorem outputAugVec_inl_inr {α β : Type*} (x : α → ℝ) (y : β → ℝ) (j : β) :
    outputAugVec x y (Sum.inl (Sum.inr j)) = y j := by
  unfold outputAugVec; rfl

@[simp]
theorem outputAugVec_inr {α β : Type*} (x : α → ℝ) (y : β → ℝ) (u : Unit) :
    outputAugVec x y (Sum.inr u) = 1 := by
  unfold outputAugVec; rfl

/-- Map `f` satisfies the output risk-aware QC defined by `S` (`\eqref{eq:output}`) at risk
level `ε` over `ℱ`. -/
def SatisfiesOutputRiskAwareQC {α β : Type*} [Fintype α] [Fintype β]
    (ℱ : Set (Measure (EuclideanSpace ℝ α))) (ε : ℝ) (f : (α → ℝ) → (β → ℝ))
    (S : Matrix ((α ⊕ β) ⊕ Unit) ((α ⊕ β) ⊕ Unit) ℝ) : Prop :=
  S.IsSymm ∧
    ProbabilityTheory.wcCvar ℱ ε
      (fun x : EuclideanSpace ℝ α ↦
        outputAugVec x.ofLp (f x.ofLp) ⬝ᵥ S *ᵥ outputAugVec x.ofLp (f x.ofLp)) ≤ 0

@[simp]
theorem satisfiesOutputRiskAwareQC_iff {α β : Type*} [Fintype α] [Fintype β]
    {ℱ : Set (Measure (EuclideanSpace ℝ α))} {ε : ℝ} {f : (α → ℝ) → (β → ℝ)}
    {S : Matrix ((α ⊕ β) ⊕ Unit) ((α ⊕ β) ⊕ Unit) ℝ} :
    SatisfiesOutputRiskAwareQC ℱ ε f S ↔
      S.IsSymm ∧
        ProbabilityTheory.wcCvar ℱ ε
          (fun x : EuclideanSpace ℝ α ↦
            outputAugVec x.ofLp (f x.ofLp) ⬝ᵥ S *ᵥ outputAugVec x.ofLp (f x.ofLp)) ≤ 0 := by
  unfold SatisfiesOutputRiskAwareQC; exact Iff.rfl

end QuadraticConstraints

/-! ### Block Row Stacking and Time-Unrolled RNN Structure -/

section StackingAndRNN

/-- Vertical block concatenation `[A; B]` of two matrices sharing the column index type `n`. -/
def stackRows {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    Matrix (m₁ ⊕ m₂) n ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl i => A i c
    | Sum.inr j => B j c

theorem stackRows_def {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    stackRows A B = Matrix.of fun r c ↦ match r with
      | Sum.inl i => A i c
      | Sum.inr j => B j c := by
  unfold stackRows; rfl

@[simp]
theorem stackRows_inl {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ)
    (i : m₁) (c : n) : stackRows A B (Sum.inl i) c = A i c := by
  unfold stackRows; rfl

@[simp]
theorem stackRows_inr {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ)
    (j : m₂) (c : n) : stackRows A B (Sum.inr j) c = B j c := by
  unfold stackRows; rfl

@[simp]
theorem stackRows_mulVec_inl {m₁ m₂ n : Type*} [Fintype n]
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) (v : n → ℝ) (i : m₁) :
    (stackRows A B *ᵥ v) (Sum.inl i) = (A *ᵥ v) i := by
  unfold stackRows; rfl

@[simp]
theorem stackRows_mulVec_inr {m₁ m₂ n : Type*} [Fintype n]
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) (v : n → ℝ) (j : m₂) :
    (stackRows A B *ᵥ v) (Sum.inr j) = (B *ᵥ v) j := by
  unfold stackRows; rfl

/-- A recurrent neural network unrolled over a finite horizon `T` (`Section III.I`). -/
@[ext]
structure UnrolledRNN (T dX dH dY : ℕ) where
  /-- Input-to-hidden weight matrix `W_x` at each time step. -/
  inputWeight : Matrix (Fin dH) (Fin dX) ℝ
  /-- Recurrent hidden-to-hidden weight matrix `W_h`. -/
  hiddenWeight : Matrix (Fin dH) (Fin dH) ℝ
  /-- Hidden-layer bias vector `b_h`. -/
  bias : Fin dH → ℝ
  /-- Hidden-to-output weight matrix `W_y`. -/
  outWeight : Matrix (Fin dY) (Fin dH) ℝ
  /-- Output-layer bias vector `b_y`. -/
  outBias : Fin dY → ℝ
  /-- Scalar activation function applied entrywise at each recurrent step. -/
  act : ℝ → ℝ

end StackingAndRNN

end Papers.arxiv_2509_17413

end
