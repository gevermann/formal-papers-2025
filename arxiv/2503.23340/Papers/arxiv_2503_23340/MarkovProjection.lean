module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Lai, Michael C. H. Choi,
   "Information-theoretic coordinate subset and partition selection of multivariate Markov
   chains via submodular optimization", arXiv:2503.23340, https://arxiv.org/abs/2503.23340, DOI:
   https://doi.org/10.1007/s10878-026-01417-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Tsallis

/-!
# Multivariate Markov Chain Product Spaces, Marginals, and Projections

This module formalizes finite product coordinate state spaces, full-support and product-form
probability distributions and transition kernels, binary and coordinate-wise tensor products of
distributions and stochastic matrices, coordinate marginals, and keep-$S$-in / leave-$S$-out
projected transition matrices under standard Lean axioms.

## Main declarations

- `CoordSpace`, `SubCoordSpace`, `IsFullSupportProbDist`, `IsProductProbDist`,
  `IsProductTransitionMatrix`: product state spaces, full-support distributions, and product-form
  distributions and transition kernels.
- `tensorDist`, `tensorMatrix`, `coordTensorMatrix`, `subCoordCongr`, `subCoordUnivEquiv`,
  `subCoordSingletonEquiv`, `subCoordTowerEquiv`, `subCoordUnionEquiv`, `coordSplitEquiv`,
  `disjointTensorMatrix`, `bipartiteTensorMatrix`: binary, coordinate-wise, disjoint-subset, and
  bipartite tensor products and coordinate equivalences.
- `marginalDist`, `marginalDistCoord`, `keepInMatrix`, `leaveOutMatrix`: coordinate marginals and
  keep-$S$-in / leave-$S$-out projected transition matrices with stochasticity, stationarity,
  positivity, tower, stationary-projection, and coordinate-tensor laws, together with modular
  marginal Shannon entropy additivity `finiteShannonEntropy_marginalDist_of_isProductProbDist`.

## Source correspondence

Source file: `submodular_untracked.tex` (`arXiv:2503.23340`):

- `\label{sec:prelim}`, `\label{subsec:infotheoryMC}`: `CoordSpace`, `SubCoordSpace`,
  `IsFullSupportProbDist`, `IsProductProbDist`, `tensorDist`, `tensorMatrix`, `coordTensorMatrix`,
  `IsProductTransitionMatrix`, `subCoordUnionEquiv`, `coordSplitEquiv`, `disjointTensorMatrix`,
  `bipartiteTensorMatrix`, `marginalDist`, `marginalDistCoord`, `keepInMatrix`, `leaveOutMatrix`,
  `keepInMatrix_eq_leaveOutMatrix_compl`, `keepInMatrix_apply_eq_coordSplit`,
  `leaveOutMatrix_apply_eq_coordSplit`, `keepInMatrix_empty`, `leaveOutMatrix_univ`,
  `keepInMatrix_univ`, `isStochasticMatrix_keepInMatrix`, `isStochasticMatrix_leaveOutMatrix`,
  `isStationaryMeasure_keepInMatrix`, `isStationaryMeasure_leaveOutMatrix`, `keepInMatrix_tower`,
  `keepInMatrix_stationaryProj`, `keepInMatrix_coordTensorMatrix`.
- `\label{lem:dist2stationarity}`: `marginalDist_eq_prod_of_isProductProbDist`,
  `finiteShannonEntropy_marginalDist_of_isProductProbDist`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_23340

open Finset Matrix ProbabilityTheory InformationTheory
open scoped BigOperators

/-! ### 1. Product State Spaces, Full-Support & Product Distributions, and Tensor Products -/

section ProductSpaces

/-- Full product coordinate state space $\mathcal{X} = \prod_{i \in I} \mathcal{X}^{(i)}$. -/
abbrev CoordSpace {I : Type*} (X : I → Type*) : Type _ := ∀ i : I, X i

/-- Projected coordinate state space $\mathcal{X}^{(S)} = \prod_{i \in S} \mathcal{X}^{(i)}$. -/
abbrev SubCoordSpace {I : Type*} (X : I → Type*) (S : Finset I) : Type _ := ∀ i : ↥S, X i

/-- A real-valued function $\pi : \alpha \to \mathbb{R}$ is a full-support probability
distribution if `IsProbDist π` and $\pi(x) > 0$ for all $x$. -/
def IsFullSupportProbDist {α : Type*} [Fintype α] (π : α → ℝ) : Prop :=
  IsProbDist π ∧ ∀ x, 0 < π x

lemma isFullSupportProbDist_def {α : Type*} [Fintype α] (π : α → ℝ) :
    IsFullSupportProbDist π = (IsProbDist π ∧ ∀ x, 0 < π x) := rfl

@[simp, grind =] lemma isFullSupportProbDist_iff {α : Type*} [Fintype α] {π : α → ℝ} :
    IsFullSupportProbDist π ↔ IsProbDist π ∧ ∀ x, 0 < π x := Iff.rfl

/-- Every full-support probability distribution is a probability distribution. -/
lemma IsFullSupportProbDist.isProbDist {α : Type*} [Fintype α] {π : α → ℝ}
    (hπ : IsFullSupportProbDist π) : IsProbDist π := hπ.1

/-- Every point has strictly positive mass under a full-support probability distribution. -/
lemma IsFullSupportProbDist.pos {α : Type*} [Fintype α] {π : α → ℝ}
    (hπ : IsFullSupportProbDist π) (x : α) : 0 < π x := hπ.2 x

/-- Every point has nonzero mass under a full-support probability distribution. -/
lemma IsFullSupportProbDist.ne_zero {α : Type*} [Fintype α] {π : α → ℝ}
    (hπ : IsFullSupportProbDist π) (x : α) : π x ≠ 0 := (hπ.pos x).ne'

/-- A finite type carrying a full-support probability distribution is nonempty. -/
lemma IsFullSupportProbDist.nonempty {α : Type*} [Fintype α] {π : α → ℝ}
    (hπ : IsFullSupportProbDist π) : Nonempty α := hπ.isProbDist.nonempty

/-- Invariance of `IsFullSupportProbDist` under precomposition by an equivalence. -/
lemma isFullSupportProbDist_comp_equiv_iff {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {π : β → ℝ} : IsFullSupportProbDist (π ∘ e) ↔ IsFullSupportProbDist π := by
  rw [isFullSupportProbDist_iff, isFullSupportProbDist_iff, isProbDist_comp_equiv_iff e]
  exact and_congr_right' ⟨fun h y ↦ by simpa using h (e.symm y), fun h x ↦ h (e x)⟩

/-- Precomposition of a full-support probability distribution with an equivalence preserves full
support. -/
lemma IsFullSupportProbDist.comp_equiv {α β : Type*} [Fintype α] [Fintype β] {π : β → ℝ}
    (hπ : IsFullSupportProbDist π) (e : α ≃ β) : IsFullSupportProbDist (π ∘ e) :=
  (isFullSupportProbDist_comp_equiv_iff e).mpr hπ

/-- The coordinate-wise product of finite probability distributions is a probability
distribution on `CoordSpace X`. -/
theorem isProbDist_coordProd {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] {ν : ∀ i : I, X i → ℝ} (hν : ∀ i, IsProbDist (ν i)) :
    IsProbDist (fun x : CoordSpace X ↦ ∏ i, ν i (x i)) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ Finset.prod_nonneg fun i _ ↦ (hν i).nonneg (x i), ?_⟩
  simp_rw [← Fintype.prod_sum, (hν _).sum_eq_one, Finset.prod_const_one]

/-- The coordinate-wise product of full-support finite probability distributions has full support
on `CoordSpace X`. -/
theorem isFullSupportProbDist_coordProd {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] {ν : ∀ i : I, X i → ℝ} (hν : ∀ i, IsFullSupportProbDist (ν i)) :
    IsFullSupportProbDist (fun x : CoordSpace X ↦ ∏ i, ν i (x i)) :=
  ⟨isProbDist_coordProd fun i ↦ (hν i).isProbDist,
    fun x ↦ Finset.prod_pos fun i _ ↦ (hν i).pos (x i)⟩

/-- A function $\pi : \prod_i X_i \to \mathbb{R}$ has product form if $\pi(x) = \prod_i \nu_i(x_i)$
for coordinate probability distributions $\nu_i$. -/
def IsProductProbDist {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
    (π : CoordSpace X → ℝ) : Prop :=
  ∃ ν : ∀ i : I, X i → ℝ, (∀ i, IsProbDist (ν i)) ∧ ∀ x, π x = ∏ i, ν i (x i)

lemma isProductProbDist_def {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
    (π : CoordSpace X → ℝ) :
    IsProductProbDist π =
      (∃ ν : ∀ i : I, X i → ℝ, (∀ i, IsProbDist (ν i)) ∧ ∀ x, π x = ∏ i, ν i (x i)) := rfl

@[simp, grind =] lemma isProductProbDist_iff {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, Fintype (X i)] {π : CoordSpace X → ℝ} :
    IsProductProbDist π ↔
      ∃ ν : ∀ i : I, X i → ℝ, (∀ i, IsProbDist (ν i)) ∧ ∀ x, π x = ∏ i, ν i (x i) := Iff.rfl

/-- Every product probability distribution on `CoordSpace X` satisfies `IsProbDist`. -/
theorem IsProductProbDist.isProbDist {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] {π : CoordSpace X → ℝ} (hπ : IsProductProbDist π) : IsProbDist π := by
  obtain ⟨ν, hν, hπ_eq⟩ := hπ
  simpa [funext hπ_eq] using isProbDist_coordProd hν

/-- Binary tensor product $(\pi_1 \otimes \pi_2)(x_1, x_2) = \pi_1(x_1)\,\pi_2(x_2)$. -/
def tensorDist {α β : Type*} (π₁ : α → ℝ) (π₂ : β → ℝ) : α × β → ℝ := fun p ↦ π₁ p.1 * π₂ p.2

lemma tensorDist_def {α β : Type*} (π₁ : α → ℝ) (π₂ : β → ℝ) :
    tensorDist π₁ π₂ = fun p ↦ π₁ p.1 * π₂ p.2 := rfl

@[simp, grind =] lemma tensorDist_apply {α β : Type*} (π₁ : α → ℝ) (π₂ : β → ℝ) (p : α × β) :
    tensorDist π₁ π₂ p = π₁ p.1 * π₂ p.2 := rfl

/-- The binary tensor product of two probability distributions is a probability distribution. -/
theorem isProbDist_tensorDist {α β : Type*} [Fintype α] [Fintype β] {π₁ : α → ℝ} {π₂ : β → ℝ}
    (h₁ : IsProbDist π₁) (h₂ : IsProbDist π₂) :
    IsProbDist (tensorDist π₁ π₂) := by
  refine isProbDist_iff.mpr ⟨fun p ↦ mul_nonneg (h₁.nonneg p.1) (h₂.nonneg p.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [tensorDist_apply, ← Finset.mul_sum, h₂.sum_eq_one, mul_one, h₁.sum_eq_one]

/-- The binary tensor product of two full-support probability distributions has full support. -/
theorem IsFullSupportProbDist.tensorDist {α β : Type*} [Fintype α] [Fintype β]
    {π₁ : α → ℝ} {π₂ : β → ℝ} (h₁ : IsFullSupportProbDist π₁) (h₂ : IsFullSupportProbDist π₂) :
    IsFullSupportProbDist (Papers.arxiv_2503_23340.tensorDist π₁ π₂) :=
  ⟨isProbDist_tensorDist h₁.isProbDist h₂.isProbDist, fun p ↦ mul_pos (h₁.pos p.1) (h₂.pos p.2)⟩

/-- Binary tensor product $(M_1 \otimes M_2)(p, q) = M_1(p_1, q_1)\,M_2(p_2, q_2)$. -/
def tensorMatrix {α β : Type*} (M₁ : Matrix α α ℝ) (M₂ : Matrix β β ℝ) :
    Matrix (α × β) (α × β) ℝ := Matrix.of fun p q ↦ M₁ p.1 q.1 * M₂ p.2 q.2

lemma tensorMatrix_def {α β : Type*} (M₁ : Matrix α α ℝ) (M₂ : Matrix β β ℝ) :
    tensorMatrix M₁ M₂ = Matrix.of fun p q ↦ M₁ p.1 q.1 * M₂ p.2 q.2 := rfl

@[simp, grind =] lemma tensorMatrix_apply {α β : Type*} (M₁ : Matrix α α ℝ) (M₂ : Matrix β β ℝ)
    (p q : α × β) : tensorMatrix M₁ M₂ p q = M₁ p.1 q.1 * M₂ p.2 q.2 := rfl

/-- The binary tensor product of two row-stochastic matrices is row-stochastic. -/
theorem isStochasticMatrix_tensorMatrix {α β : Type*} [Fintype α] [Fintype β]
    {M₁ : Matrix α α ℝ} {M₂ : Matrix β β ℝ} (h₁ : IsStochasticMatrix M₁)
    (h₂ : IsStochasticMatrix M₂) : IsStochasticMatrix (tensorMatrix M₁ M₂) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun p q ↦ mul_nonneg (h₁.nonneg p.1 q.1) (h₂.nonneg p.2 q.2), fun p ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [tensorMatrix_apply, ← Finset.mul_sum, h₂.row_sum p.2, mul_one, h₁.row_sum p.1]

/-- `tensorDist π₁ π₂` is stationary for `tensorMatrix M₁ M₂` when `π₁, π₂` are stationary. -/
theorem isStationaryMeasure_tensorMatrix {α β : Type*} [Fintype α] [Fintype β]
    {M₁ : Matrix α α ℝ} {M₂ : Matrix β β ℝ} {π₁ : α → ℝ} {π₂ : β → ℝ}
    (h₁ : IsStationaryMeasure M₁ π₁) (h₂ : IsStationaryMeasure M₂ π₂) :
    IsStationaryMeasure (tensorMatrix M₁ M₂) (tensorDist π₁ π₂) := by
  rw [isStationaryMeasure_iff] at h₁ h₂ ⊢
  ext ⟨y₁, y₂⟩
  have hy₁ : ∑ x₁, π₁ x₁ * M₁ x₁ y₁ = π₁ y₁ :=
    by simpa [vecMul, dotProduct] using congr_fun h₁ y₁
  have hy₂ : ∑ x₂, π₂ x₂ * M₂ x₂ y₂ = π₂ y₂ :=
    by simpa [vecMul, dotProduct] using congr_fun h₂ y₂
  simp only [vecMul, dotProduct, Fintype.sum_prod_type, tensorDist_apply, tensorMatrix_apply]
  have hmul : ∀ x₁, (∑ x₂, π₁ x₁ * π₂ x₂ * (M₁ x₁ y₁ * M₂ x₂ y₂)) =
      (π₁ x₁ * M₁ x₁ y₁) * ∑ x₂, π₂ x₂ * M₂ x₂ y₂ :=
    fun x₁ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hmul, hy₂, ← Finset.sum_mul, hy₁]

/-- Coordinate-wise tensor product $(\bigotimes_{i \in I} M_i)(x, y) = \prod_i M_i(x_i, y_i)$. -/
def coordTensorMatrix {I : Type*} [Fintype I] {X : I → Type*}
    (M : ∀ i : I, Matrix (X i) (X i) ℝ) : Matrix (CoordSpace X) (CoordSpace X) ℝ :=
  Matrix.of fun x y ↦ ∏ i, M i (x i) (y i)

lemma coordTensorMatrix_def {I : Type*} [Fintype I] {X : I → Type*}
    (M : ∀ i : I, Matrix (X i) (X i) ℝ) :
    coordTensorMatrix M = Matrix.of fun x y ↦ ∏ i, M i (x i) (y i) := rfl

@[simp, grind =] lemma coordTensorMatrix_apply {I : Type*} [Fintype I] {X : I → Type*}
    (M : ∀ i : I, Matrix (X i) (X i) ℝ) (x y : CoordSpace X) :
    coordTensorMatrix M x y = ∏ i, M i (x i) (y i) := rfl

/-- If every coordinate matrix $M_i$ is row-stochastic, then `coordTensorMatrix M` is
row-stochastic. -/
theorem isStochasticMatrix_coordTensorMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] {M : ∀ i : I, Matrix (X i) (X i) ℝ}
    (hM : ∀ i, IsStochasticMatrix (M i)) : IsStochasticMatrix (coordTensorMatrix M) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ Finset.prod_nonneg fun i _ ↦ (hM i).nonneg (x i) (y i), fun x ↦ ?_⟩
  simp_rw [coordTensorMatrix_apply, ← Fintype.prod_sum, (hM _).row_sum, Finset.prod_const_one]

/-- If $\nu_i$ is stationary for $M_i$, then $x \mapsto \prod_i \nu_i(x_i)$ is stationary for
`coordTensorMatrix M`. -/
theorem isStationaryMeasure_coordTensorMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] {M : ∀ i : I, Matrix (X i) (X i) ℝ}
    {ν : ∀ i : I, X i → ℝ} (hstat : ∀ i, IsStationaryMeasure (M i) (ν i)) :
    IsStationaryMeasure (coordTensorMatrix M) (fun x ↦ ∏ i, ν i (x i)) := by
  rw [isStationaryMeasure_iff]
  ext y
  simp only [vecMul, dotProduct, coordTensorMatrix_apply, ← Finset.prod_mul_distrib]
  trans ∏ i : I, ∑ u : X i, ν i u * M i u (y i)
  · exact (Fintype.prod_sum (fun i (u : X i) ↦ ν i u * M i u (y i))).symm
  · exact Finset.prod_congr rfl fun i _ ↦ by
      simpa [vecMul, dotProduct] using
        congr_fun ((isStationaryMeasure_iff (M i) (ν i)).mp (hstat i)) (y i)

/-- A transition matrix $P$ on `CoordSpace X` has product form if $P = \bigotimes_i M_i$ for
row-stochastic matrices $(M_i)_{i \in I}$. -/
def IsProductTransitionMatrix {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) : Prop :=
  ∃ M : ∀ i : I, Matrix (X i) (X i) ℝ, (∀ i, IsStochasticMatrix (M i)) ∧ P = coordTensorMatrix M

lemma isProductTransitionMatrix_def {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) :
    IsProductTransitionMatrix P =
      (∃ M : ∀ i : I, Matrix (X i) (X i) ℝ,
        (∀ i, IsStochasticMatrix (M i)) ∧ P = coordTensorMatrix M) := rfl

@[simp, grind =] lemma isProductTransitionMatrix_iff {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, Fintype (X i)] {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} :
    IsProductTransitionMatrix P ↔
      ∃ M : ∀ i : I, Matrix (X i) (X i) ℝ,
        (∀ i, IsStochasticMatrix (M i)) ∧ P = coordTensorMatrix M := Iff.rfl

/-- Every product-form transition matrix on `CoordSpace X` is row-stochastic. -/
theorem IsProductTransitionMatrix.isStochasticMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsProductTransitionMatrix P) : IsStochasticMatrix P := by
  obtain ⟨M, hM, rfl⟩ := hP; exact isStochasticMatrix_coordTensorMatrix hM

/-- Canonical coordinate equivalence between `SubCoordSpace X S₁` and `SubCoordSpace X S₂` along
`S₁ = S₂`. -/
def subCoordCongr {I : Type*} {X : I → Type*} {S₁ S₂ : Finset I} (h : S₁ = S₂) :
    SubCoordSpace X S₁ ≃ SubCoordSpace X S₂ where
  toFun x i := x ⟨i.1, h.symm ▸ i.2⟩
  invFun x i := x ⟨i.1, h ▸ i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma subCoordCongr_apply {I : Type*} {X : I → Type*} {S₁ S₂ : Finset I}
    (h : S₁ = S₂) (x : SubCoordSpace X S₁) (i : ↥S₂) :
    subCoordCongr h x i = x ⟨i.1, h.symm ▸ i.2⟩ := rfl

@[simp, grind =] lemma subCoordCongr_symm_apply {I : Type*} {X : I → Type*} {S₁ S₂ : Finset I}
    (h : S₁ = S₂) (x : SubCoordSpace X S₂) (i : ↥S₁) :
    (subCoordCongr h).symm x i = x ⟨i.1, h ▸ i.2⟩ := rfl

/-- Canonical equivalence between `CoordSpace X` and `SubCoordSpace X Finset.univ`. -/
def subCoordUnivEquiv {I : Type*} [Fintype I] {X : I → Type*} :
    CoordSpace X ≃ SubCoordSpace X Finset.univ where
  toFun := Finset.univ.restrict
  invFun x i := x ⟨i, Finset.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma subCoordUnivEquiv_apply {I : Type*} [Fintype I] {X : I → Type*}
    (x : CoordSpace X) : subCoordUnivEquiv x = Finset.univ.restrict x := rfl

@[simp, grind =] lemma subCoordUnivEquiv_symm_apply {I : Type*} [Fintype I] {X : I → Type*}
    (x : SubCoordSpace X Finset.univ) (i : I) :
    subCoordUnivEquiv.symm x i = x ⟨i, Finset.mem_univ i⟩ := rfl

/-- Canonical equivalence between `SubCoordSpace X {i}` and `X i`. -/
def subCoordSingletonEquiv {I : Type*} {X : I → Type*} (i : I) : SubCoordSpace X {i} ≃ X i where
  toFun x := x ⟨i, Finset.mem_singleton_self i⟩
  invFun xi j := (Finset.mem_singleton.mp j.2).symm ▸ xi
  left_inv x := by ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl
  right_inv _ := rfl

@[simp, grind =] lemma subCoordSingletonEquiv_apply {I : Type*} {X : I → Type*} (i : I)
    (x : SubCoordSpace X {i}) :
    subCoordSingletonEquiv i x = x ⟨i, Finset.mem_singleton_self i⟩ := rfl

/-- Restricting `x : CoordSpace X` to `{i}` agrees with `(subCoordSingletonEquiv i).symm (x i)`. -/
lemma subCoordSingletonEquiv_restrict {I : Type*} {X : I → Type*} (i : I) (x : CoordSpace X) :
    (subCoordSingletonEquiv i).symm (x i) = ({i} : Finset I).restrict x := by
  ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl

/-- Canonical tower equivalence identifying `{j : ↥T | j.1 ∈ S}` for `S ⊆ T` with
`SubCoordSpace X S`. -/
def subCoordTowerEquiv {I : Type*} [DecidableEq I] {X : I → Type*} {S T : Finset I}
    (hST : S ⊆ T) :
    SubCoordSpace (fun j : ↥T ↦ X j.1) (Finset.univ.filter fun j : ↥T ↦ j.1 ∈ S) ≃
      SubCoordSpace X S where
  toFun x i := x ⟨⟨i.1, hST i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
  invFun y j := y ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `subCoordTowerEquiv`. -/
@[grind =] lemma subCoordTowerEquiv_apply {I : Type*} [DecidableEq I] {X : I → Type*}
    {S T : Finset I} (hST : S ⊆ T)
    (x : SubCoordSpace (fun j : ↥T ↦ X j.1) (Finset.univ.filter fun j : ↥T ↦ j.1 ∈ S)) (i : ↥S) :
    subCoordTowerEquiv hST x i =
      x ⟨⟨i.1, hST i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩ := rfl

/-- Inverse evaluation of `subCoordTowerEquiv`. -/
@[grind =] lemma subCoordTowerEquiv_symm_apply {I : Type*} [DecidableEq I] {X : I → Type*}
    {S T : Finset I} (hST : S ⊆ T) (y : SubCoordSpace X S)
    (j : ↥(Finset.univ.filter fun j : ↥T ↦ j.1 ∈ S)) :
    (subCoordTowerEquiv hST).symm y j = y ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩ := rfl

/-- Coordinate splitting equivalence $\mathcal{X}^{(S \cup T)} \simeq \mathcal{X}^{(S)} \times
\mathcal{X}^{(T)}$ for disjoint coordinate subsets $S$ and $T$. -/
def subCoordUnionEquiv {I : Type*} [DecidableEq I] {X : I → Type*} {S T : Finset I}
    (hST : Disjoint S T) : SubCoordSpace X (S ∪ T) ≃ SubCoordSpace X S × SubCoordSpace X T where
  toFun x := (fun i : ↥S ↦ x ⟨i.1, Finset.mem_union_left T i.2⟩,
    fun i : ↥T ↦ x ⟨i.1, Finset.mem_union_right S i.2⟩)
  invFun p i := if hi : i.1 ∈ S then p.1 ⟨i.1, hi⟩
    else p.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hi⟩
  left_inv x := by ext ⟨i, _⟩; by_cases hS : i ∈ S <;> simp [hS]
  right_inv := fun ⟨_, _⟩ ↦ by
    ext1
    · ext ⟨i, hi⟩; simp [hi]
    · ext ⟨i, hi⟩; simp [Finset.disjoint_right.mp hST hi]

@[simp, grind =] lemma subCoordUnionEquiv_apply {I : Type*} [DecidableEq I] {X : I → Type*}
    {S T : Finset I} (hST : Disjoint S T) (x : SubCoordSpace X (S ∪ T)) :
    subCoordUnionEquiv hST x =
      (fun i : ↥S ↦ x ⟨i.1, Finset.mem_union_left T i.2⟩,
        fun i : ↥T ↦ x ⟨i.1, Finset.mem_union_right S i.2⟩) := rfl

@[simp, grind =] lemma subCoordUnionEquiv_symm_apply_of_mem_left {I : Type*} [DecidableEq I]
    {X : I → Type*} {S T : Finset I} (hST : Disjoint S T)
    (p : SubCoordSpace X S × SubCoordSpace X T) (i : ↥(S ∪ T)) (hi : i.1 ∈ S) :
    (subCoordUnionEquiv hST).symm p i = p.1 ⟨i.1, hi⟩ := by simp [subCoordUnionEquiv, hi]

@[simp, grind =] lemma subCoordUnionEquiv_symm_apply_of_mem_right {I : Type*} [DecidableEq I]
    {X : I → Type*} {S T : Finset I} (hST : Disjoint S T)
    (p : SubCoordSpace X S × SubCoordSpace X T) (i : ↥(S ∪ T)) (hi : i.1 ∈ T) :
    (subCoordUnionEquiv hST).symm p i = p.2 ⟨i.1, hi⟩ := by
  simp [subCoordUnionEquiv, Finset.disjoint_right.mp hST hi]

/-- Bipartite coordinate splitting equivalence $\mathcal{X} \simeq \mathcal{X}^{(S)} \times
\mathcal{X}^{(-S)}$ separating $S$ from `Finset.univ \ S`. -/
def coordSplitEquiv {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*} (S : Finset I) :
    CoordSpace X ≃ SubCoordSpace X S × SubCoordSpace X (Finset.univ \ S) where
  toFun x := (S.restrict x, (Finset.univ \ S).restrict x)
  invFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩
    else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  left_inv x := by ext i; by_cases hi : i ∈ S <;> simp [hi]
  right_inv := fun ⟨_, _⟩ ↦ by
    ext1
    · ext ⟨i, hi⟩; simp [hi]
    · ext ⟨i, hi⟩; simp [(Finset.mem_sdiff.mp hi).2]

@[simp, grind =] lemma coordSplitEquiv_apply {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} (S : Finset I) (x : CoordSpace X) :
    coordSplitEquiv S x = (S.restrict x, (Finset.univ \ S).restrict x) := rfl

@[simp, grind =] lemma restrict_coordSplitEquiv_symm_left {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} (S : Finset I) (p : SubCoordSpace X S × SubCoordSpace X (Finset.univ \ S)) :
    S.restrict ((coordSplitEquiv S).symm p) = p.1 :=
  congrArg Prod.fst ((coordSplitEquiv S).apply_symm_apply p)

@[simp, grind =] lemma restrict_coordSplitEquiv_symm_right {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} (S : Finset I) (p : SubCoordSpace X S × SubCoordSpace X (Finset.univ \ S)) :
    (Finset.univ \ S).restrict ((coordSplitEquiv S).symm p) = p.2 :=
  congrArg Prod.snd ((coordSplitEquiv S).apply_symm_apply p)

private lemma prod_coordSplit_eq {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    (ν : ∀ i : I, X i → ℝ) (S : Finset I) (xS : SubCoordSpace X S)
    (xSc : SubCoordSpace X (Finset.univ \ S)) :
    (∏ i : I, ν i ((coordSplitEquiv S).symm (xS, xSc) i)) =
      (∏ j : ↥S, ν j.1 (xS j)) * ∏ k : ↥(Finset.univ \ S), ν k.1 (xSc k) := by
  rw [← Finset.prod_compl_mul_prod S (fun i ↦ ν i ((coordSplitEquiv S).symm (xS, xSc) i)), mul_comm]
  congr 1
  · rw [← Finset.prod_coe_sort S]
    exact Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦
      congrArg (ν j) (congr_fun (restrict_coordSplitEquiv_symm_left S (xS, xSc)) ⟨j, hj⟩)
  · have hc : Sᶜ = Finset.univ \ S := by ext i; simp
    rw [hc, ← Finset.prod_coe_sort (Finset.univ \ S)]
    exact Finset.prod_congr rfl fun ⟨k, hk⟩ _ ↦
      congrArg (ν k) (congr_fun (restrict_coordSplitEquiv_symm_right S (xS, xSc)) ⟨k, hk⟩)

/-- Reindexing a row-stochastic matrix along an equivalence preserves row-stochasticity. -/
lemma isStochasticMatrix_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {M : Matrix α α ℝ} (hM : IsStochasticMatrix M) :
    IsStochasticMatrix (Matrix.reindex e e M) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ hM.nonneg (e.symm x) (e.symm y), fun x ↦ ?_⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp e.symm (fun y ↦ M (e.symm x) y)]; exact hM.row_sum (e.symm x)

/-- Reindexing a matrix along an equivalence transports stationary measures by `e.symm`. -/
lemma isStationaryMeasure_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {M : Matrix α α ℝ} {π : α → ℝ} (hstat : IsStationaryMeasure M π) :
    IsStationaryMeasure (Matrix.reindex e e M) (π ∘ e.symm) := by
  rw [isStationaryMeasure_iff] at hstat ⊢
  ext y
  simp only [vecMul, dotProduct, Function.comp_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp e.symm (fun x ↦ π x * M x (e.symm y))]
  simpa [vecMul, dotProduct] using congr_fun hstat (e.symm y)

/-- Reindexed tensor product $M_1 \otimes M_2$ on `SubCoordSpace X (S ∪ T)` for disjoint $S, T$. -/
def disjointTensorMatrix {I : Type*} [DecidableEq I] {X : I → Type*} {S T : Finset I}
    (hST : Disjoint S T) (M₁ : Matrix (SubCoordSpace X S) (SubCoordSpace X S) ℝ)
    (M₂ : Matrix (SubCoordSpace X T) (SubCoordSpace X T) ℝ) :
    Matrix (SubCoordSpace X (S ∪ T)) (SubCoordSpace X (S ∪ T)) ℝ :=
  Matrix.reindex (subCoordUnionEquiv hST).symm (subCoordUnionEquiv hST).symm (tensorMatrix M₁ M₂)

lemma disjointTensorMatrix_def {I : Type*} [DecidableEq I] {X : I → Type*} {S T : Finset I}
    (hST : Disjoint S T) (M₁ : Matrix (SubCoordSpace X S) (SubCoordSpace X S) ℝ)
    (M₂ : Matrix (SubCoordSpace X T) (SubCoordSpace X T) ℝ) :
    disjointTensorMatrix hST M₁ M₂ =
      Matrix.reindex (subCoordUnionEquiv hST).symm (subCoordUnionEquiv hST).symm
        (tensorMatrix M₁ M₂) := rfl

@[simp, grind =] lemma disjointTensorMatrix_apply {I : Type*} [DecidableEq I] {X : I → Type*}
    {S T : Finset I} (hST : Disjoint S T) (M₁ : Matrix (SubCoordSpace X S) (SubCoordSpace X S) ℝ)
    (M₂ : Matrix (SubCoordSpace X T) (SubCoordSpace X T) ℝ) (x y : SubCoordSpace X (S ∪ T)) :
    disjointTensorMatrix hST M₁ M₂ x y =
      M₁ (fun i : ↥S ↦ x ⟨i.1, Finset.mem_union_left T i.2⟩)
          (fun i : ↥S ↦ y ⟨i.1, Finset.mem_union_left T i.2⟩) *
        M₂ (fun i : ↥T ↦ x ⟨i.1, Finset.mem_union_right S i.2⟩)
          (fun i : ↥T ↦ y ⟨i.1, Finset.mem_union_right S i.2⟩) := rfl

/-- `disjointTensorMatrix` preserves row-stochasticity. -/
theorem isStochasticMatrix_disjointTensorMatrix {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] {S T : Finset I} (hST : Disjoint S T)
    {M₁ : Matrix (SubCoordSpace X S) (SubCoordSpace X S) ℝ}
    {M₂ : Matrix (SubCoordSpace X T) (SubCoordSpace X T) ℝ}
    (h₁ : IsStochasticMatrix M₁) (h₂ : IsStochasticMatrix M₂) :
    IsStochasticMatrix (disjointTensorMatrix hST M₁ M₂) :=
  isStochasticMatrix_reindex (subCoordUnionEquiv hST).symm (isStochasticMatrix_tensorMatrix h₁ h₂)

/-- `disjointTensorMatrix` preserves stationary distributions along `subCoordUnionEquiv`. -/
theorem isStationaryMeasure_disjointTensorMatrix {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] {S T : Finset I} (hST : Disjoint S T)
    {M₁ : Matrix (SubCoordSpace X S) (SubCoordSpace X S) ℝ}
    {M₂ : Matrix (SubCoordSpace X T) (SubCoordSpace X T) ℝ}
    {π₁ : SubCoordSpace X S → ℝ} {π₂ : SubCoordSpace X T → ℝ}
    (h₁ : IsStationaryMeasure M₁ π₁) (h₂ : IsStationaryMeasure M₂ π₂) :
    IsStationaryMeasure (disjointTensorMatrix hST M₁ M₂)
      (tensorDist π₁ π₂ ∘ subCoordUnionEquiv hST) :=
  isStationaryMeasure_reindex (subCoordUnionEquiv hST).symm (isStationaryMeasure_tensorMatrix h₁ h₂)

/-- Reindexed bipartite tensor product $M_1 \otimes M_2$ on `CoordSpace X` along $(S, I \setminus
S)$, modeling $P^{(S)} \otimes P^{(-S)}$. -/
def bipartiteTensorMatrix {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*} (S : Finset I)
    (M₁ : Matrix (SubCoordSpace X S) (SubCoordSpace X S) ℝ)
    (M₂ : Matrix (SubCoordSpace X (Finset.univ \ S)) (SubCoordSpace X (Finset.univ \ S)) ℝ) :
    Matrix (CoordSpace X) (CoordSpace X) ℝ :=
  Matrix.reindex (coordSplitEquiv S).symm (coordSplitEquiv S).symm (tensorMatrix M₁ M₂)

lemma bipartiteTensorMatrix_def {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    (S : Finset I) (M₁ : Matrix (SubCoordSpace X S) (SubCoordSpace X S) ℝ)
    (M₂ : Matrix (SubCoordSpace X (Finset.univ \ S)) (SubCoordSpace X (Finset.univ \ S)) ℝ) :
    bipartiteTensorMatrix S M₁ M₂ =
      Matrix.reindex (coordSplitEquiv S).symm (coordSplitEquiv S).symm (tensorMatrix M₁ M₂) := rfl

@[simp, grind =] lemma bipartiteTensorMatrix_apply {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} (S : Finset I) (M₁ : Matrix (SubCoordSpace X S) (SubCoordSpace X S) ℝ)
    (M₂ : Matrix (SubCoordSpace X (Finset.univ \ S)) (SubCoordSpace X (Finset.univ \ S)) ℝ)
    (x y : CoordSpace X) :
    bipartiteTensorMatrix S M₁ M₂ x y =
      M₁ (S.restrict x) (S.restrict y) *
        M₂ ((Finset.univ \ S).restrict x) ((Finset.univ \ S).restrict y) := rfl

/-- `bipartiteTensorMatrix` preserves row-stochasticity. -/
theorem isStochasticMatrix_bipartiteTensorMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (S : Finset I)
    {M₁ : Matrix (SubCoordSpace X S) (SubCoordSpace X S) ℝ}
    {M₂ : Matrix (SubCoordSpace X (Finset.univ \ S)) (SubCoordSpace X (Finset.univ \ S)) ℝ}
    (h₁ : IsStochasticMatrix M₁) (h₂ : IsStochasticMatrix M₂) :
    IsStochasticMatrix (bipartiteTensorMatrix S M₁ M₂) :=
  isStochasticMatrix_reindex (coordSplitEquiv S).symm (isStochasticMatrix_tensorMatrix h₁ h₂)

/-- `bipartiteTensorMatrix` preserves stationary distributions reindexed along `coordSplitEquiv`. -/
theorem isStationaryMeasure_bipartiteTensorMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (S : Finset I)
    {M₁ : Matrix (SubCoordSpace X S) (SubCoordSpace X S) ℝ}
    {M₂ : Matrix (SubCoordSpace X (Finset.univ \ S)) (SubCoordSpace X (Finset.univ \ S)) ℝ}
    {π₁ : SubCoordSpace X S → ℝ} {π₂ : SubCoordSpace X (Finset.univ \ S) → ℝ}
    (h₁ : IsStationaryMeasure M₁ π₁) (h₂ : IsStationaryMeasure M₂ π₂) :
    IsStationaryMeasure (bipartiteTensorMatrix S M₁ M₂) (tensorDist π₁ π₂ ∘ coordSplitEquiv S) :=
  isStationaryMeasure_reindex (coordSplitEquiv S).symm (isStationaryMeasure_tensorMatrix h₁ h₂)

end ProductSpaces

/-! ### 2. Coordinate Marginals, Keep-$S$-In, and Leave-$S$-Out Transition Matrices -/

noncomputable section MarginalsAndProjections

private lemma prod_mul_log_prod_eq {α : Type*} [Fintype α] (f : α → ℝ) :
    (∏ a : α, f a) * Real.log (∏ a : α, f a) = ∑ a₀ : α, (∏ a : α, f a) * Real.log (f a₀) := by
  by_cases hzero : ∏ a : α, f a = 0
  · simp [hzero]
  · rw [Real.log_prod fun a _ ha ↦ hzero (Finset.prod_eq_zero (Finset.mem_univ a) ha),
      Finset.mul_sum]

private lemma finiteShannonEntropy_prod {J : Type*} [Fintype J] [DecidableEq J] {Y : J → Type*}
    [∀ j, Fintype (Y j)] {μ : ∀ j : J, Y j → ℝ} (hμ : ∀ j, IsProbDist (μ j)) :
    finiteShannonEntropy (fun y : CoordSpace Y ↦ ∏ j, μ j (y j)) =
      ∑ j : J, finiteShannonEntropy (μ j) := by
  rw [finiteShannonEntropy_def, ← Finset.sum_neg_distrib]
  simp_rw [prod_mul_log_prod_eq, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  rw [finiteShannonEntropy_def, ← Finset.sum_neg_distrib]
  have hsplit : ∀ y : CoordSpace Y, -((∏ j : J, μ j (y j)) * Real.log (μ j₀ (y j₀))) =
      (-(μ j₀ (y j₀) * Real.log (μ j₀ (y j₀)))) * ∏ j ∈ Finset.univ.erase j₀, μ j (y j) :=
    fun y ↦ by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ μ j (y j)) (Finset.mem_univ j₀)]; ring
  simp_rw [hsplit]
  let e : CoordSpace Y ≃ Y j₀ × ∀ j : ↥(Finset.univ.erase j₀), Y j.1 :=
    (coordSplitEquiv ({j₀} : Finset J)).trans
      (Equiv.prodCongr (subCoordSingletonEquiv j₀) (subCoordCongr (by ext j; simp [eq_comm])))
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfst : ∀ w, e.symm (u, w) j₀ = u := fun w ↦
    congr_fun (restrict_coordSplitEquiv_symm_left ({j₀} : Finset J)
      ((subCoordSingletonEquiv j₀).symm u,
        (subCoordCongr (by ext j; simp [eq_comm])).symm w)) ⟨j₀, Finset.mem_singleton_self j₀⟩
  have hsnd : ∀ (w : ∀ j : ↥(Finset.univ.erase j₀), Y j.1) (j : J)
      (hj : j ∈ Finset.univ.erase j₀), e.symm (u, w) j = w ⟨j, hj⟩ := fun w j hj ↦
    congr_fun (restrict_coordSplitEquiv_symm_right ({j₀} : Finset J)
      ((subCoordSingletonEquiv j₀).symm u,
        (subCoordCongr (by ext k; simp [eq_comm])).symm w))
      ⟨j, by simpa [Finset.mem_erase] using hj⟩
  have hinner : (∑ w : ∀ j : ↥(Finset.univ.erase j₀), Y j.1,
      (-(μ j₀ (e.symm (u, w) j₀) * Real.log (μ j₀ (e.symm (u, w) j₀)))) *
        ∏ j ∈ Finset.univ.erase j₀, μ j (e.symm (u, w) j)) =
      (-(μ j₀ u * Real.log (μ j₀ u))) *
        ∑ w : ∀ j : ↥(Finset.univ.erase j₀), Y j.1,
          ∏ j : ↥(Finset.univ.erase j₀), μ j.1 (w j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hfst w, ← Finset.prod_coe_sort (Finset.univ.erase j₀)]
    exact congrArg _ (Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ congrArg (μ j) (hsnd w j hj))
  rw [hinner, ← Fintype.prod_sum]
  simp [(hμ _).sum_eq_one]

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Coordinate marginal distribution $\pi^{(S)}(x^{(S)}) = \sum_{x : x|_S = x^{(S)}} \pi(x)$. -/
def marginalDist (π : CoordSpace X → ℝ) (S : Finset I) : SubCoordSpace X S → ℝ :=
  fun xS ↦ ∑ x : CoordSpace X with S.restrict x = xS, π x

lemma marginalDist_def (π : CoordSpace X → ℝ) (S : Finset I) :
    marginalDist π S = fun xS ↦ ∑ x : CoordSpace X with S.restrict x = xS, π x := rfl

@[simp, grind =] lemma marginalDist_apply (π : CoordSpace X → ℝ) (S : Finset I)
    (xS : SubCoordSpace X S) :
    marginalDist π S xS = ∑ x : CoordSpace X with S.restrict x = xS, π x := rfl

private lemma sum_filter_restrict_eq_sum_compl (f : CoordSpace X → ℝ) (S : Finset I)
    (xS : SubCoordSpace X S) :
    (∑ x : CoordSpace X with S.restrict x = xS, f x) =
      ∑ xSc : SubCoordSpace X (Finset.univ \ S), f ((coordSplitEquiv S).symm (xS, xSc)) := by
  refine Finset.sum_bij (fun x _ ↦ (Finset.univ \ S).restrict x)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ hSc ↦ (coordSplitEquiv S).injective
      (Prod.ext ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) hSc))
    (fun xSc _ ↦ ⟨(coordSplitEquiv S).symm (xS, xSc),
      by simp [restrict_coordSplitEquiv_symm_left],
      restrict_coordSplitEquiv_symm_right S (xS, xSc)⟩)
    (fun x hx ↦ congrArg f (by
      rw [(coordSplitEquiv S).eq_symm_apply]; exact Prod.ext (Finset.mem_filter.mp hx).2 rfl))

private lemma sum_filter_compl_restrict_eq_sum (f : CoordSpace X → ℝ) (S : Finset I)
    (xSc : SubCoordSpace X (Finset.univ \ S)) :
    (∑ x : CoordSpace X with (Finset.univ \ S).restrict x = xSc, f x) =
      ∑ xS : SubCoordSpace X S, f ((coordSplitEquiv S).symm (xS, xSc)) := by
  refine Finset.sum_bij (fun x _ ↦ S.restrict x)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ hS ↦ (coordSplitEquiv S).injective
      (Prod.ext hS ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)))
    (fun xS _ ↦ ⟨(coordSplitEquiv S).symm (xS, xSc),
      by simp [restrict_coordSplitEquiv_symm_right],
      restrict_coordSplitEquiv_symm_left S (xS, xSc)⟩)
    (fun x hx ↦ congrArg f (by
      rw [(coordSplitEquiv S).eq_symm_apply]; exact Prod.ext rfl (Finset.mem_filter.mp hx).2))

/-- Expression of `marginalDist π S xS` by summing over `SubCoordSpace X (Finset.univ \ S)`. -/
theorem marginalDist_eq_sum_compl (π : CoordSpace X → ℝ) (S : Finset I) (xS : SubCoordSpace X S) :
    marginalDist π S xS =
      ∑ xSc : SubCoordSpace X (Finset.univ \ S), π ((coordSplitEquiv S).symm (xS, xSc)) :=
  sum_filter_restrict_eq_sum_compl π S xS

/-- Coordinate marginalization preserves `IsProbDist`. -/
theorem isProbDist_marginalDist {π : CoordSpace X → ℝ} (hπ : IsProbDist π) (S : Finset I) :
    IsProbDist (marginalDist π S) := by
  refine isProbDist_iff.mpr ⟨fun xS ↦ Finset.sum_nonneg fun x _ ↦ hπ.nonneg x, ?_⟩
  simp_rw [marginalDist_apply]
  rw [Finset.sum_fiberwise_of_maps_to (fun x _ ↦ Finset.mem_univ (S.restrict x)), hπ.sum_eq_one]

/-- Coordinate marginalization preserves `IsFullSupportProbDist`. -/
theorem IsFullSupportProbDist.marginalDist {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (S : Finset I) : IsFullSupportProbDist (Papers.arxiv_2503_23340.marginalDist π S) := by
  refine ⟨isProbDist_marginalDist hπ.isProbDist S, fun xS ↦ ?_⟩
  obtain ⟨x₀⟩ := hπ.nonempty; rw [marginalDist_eq_sum_compl]
  exact (hπ.pos _).trans_le (Finset.single_le_sum (fun _ _ ↦ hπ.isProbDist.nonneg _)
    (Finset.mem_univ ((Finset.univ \ S).restrict x₀)))

/-- On `∅`, `marginalDist π ∅` evaluates everywhere to $\sum_x \pi(x)$. -/
theorem marginalDist_empty (π : CoordSpace X → ℝ) (x₀ : SubCoordSpace X ∅) :
    marginalDist π ∅ x₀ = ∑ x : CoordSpace X, π x := by
  rw [marginalDist_apply]
  exact Finset.sum_congr (by ext x; simp [Subsingleton.elim ((∅ : Finset I).restrict x) x₀])
    fun _ _ ↦ rfl

/-- On `∅`, the marginal of a probability distribution evaluates everywhere to `1`. -/
theorem marginalDist_empty_of_isProbDist {π : CoordSpace X → ℝ} (hπ : IsProbDist π)
    (x₀ : SubCoordSpace X ∅) : marginalDist π ∅ x₀ = 1 := by
  rw [marginalDist_empty, hπ.sum_eq_one]

/-- On `Finset.univ`, `marginalDist` recovers `π` along `subCoordUnivEquiv`. -/
@[grind =] theorem marginalDist_univ (π : CoordSpace X → ℝ)
    (x : SubCoordSpace X Finset.univ) :
    marginalDist π Finset.univ x = π (subCoordUnivEquiv.symm x) := by
  rw [marginalDist_apply, Finset.sum_eq_single (subCoordUnivEquiv.symm x)]
  · intro y hy hne
    exact False.elim (hne (subCoordUnivEquiv.injective (by simp [(Finset.mem_filter.mp hy).2])))
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      subCoordUnivEquiv.apply_symm_apply x⟩))

/-- Tower summation law for coordinate marginals: summing `marginalDist π T` over $x_T$ extending
$x_S$ recovers `marginalDist π S xS`. -/
theorem marginalDist_tower_sum (π : CoordSpace X → ℝ) {S T : Finset I} (hST : S ⊆ T)
    (xS : SubCoordSpace X S) :
    (∑ xT : SubCoordSpace X T with Finset.restrict₂ hST xT = xS, marginalDist π T xT) =
      marginalDist π S xS := by
  simp_rw [marginalDist_apply]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨xT, hxT, hTx⟩ ↦ by rw [← hxT, ← hTx]; rfl, fun hxS ↦ ⟨T.restrict x, hxS, rfl⟩⟩
  · intro xT₁ _ xT₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

/-- Iterated marginalization `(marginalDist π T)` onto `{j : ↥T | j.1 ∈ S}` for `S ⊆ T` coincides
with `marginalDist π S` along `subCoordTowerEquiv hST`. -/
theorem marginalDist_keepIn_tower (π : CoordSpace X → ℝ) {S T : Finset I} (hST : S ⊆ T)
    (xS' : SubCoordSpace (fun j : ↥T ↦ X j.1) (Finset.univ.filter fun j : ↥T ↦ j.1 ∈ S)) :
    marginalDist (marginalDist π T) (Finset.univ.filter fun j : ↥T ↦ j.1 ∈ S) xS' =
      marginalDist π S (subCoordTowerEquiv hST xS') := by
  rw [← marginalDist_tower_sum π hST (subCoordTowerEquiv hST xS'), marginalDist_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext xT; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ funext fun ⟨i, hiS⟩ ↦
      congr_fun h ⟨⟨i, hST hiS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩⟩,
    fun h ↦ funext fun ⟨⟨i, _⟩, hiF⟩ ↦ congr_fun h ⟨i, (Finset.mem_filter.mp hiF).2⟩⟩

/-- Single-coordinate marginal distribution $\pi^{(i)} : X_i \to \mathbb{R}$. -/
def marginalDistCoord (π : CoordSpace X → ℝ) (i : I) : X i → ℝ :=
  marginalDist π {i} ∘ (subCoordSingletonEquiv i).symm

lemma marginalDistCoord_def (π : CoordSpace X → ℝ) (i : I) :
    marginalDistCoord π i = marginalDist π {i} ∘ (subCoordSingletonEquiv i).symm := rfl

@[simp, grind =] lemma marginalDistCoord_apply (π : CoordSpace X → ℝ) (i : I) (u : X i) :
    marginalDistCoord π i u = marginalDist π {i} ((subCoordSingletonEquiv i).symm u) := rfl

/-- Explicit coordinate-fiber sum formula $\pi^{(i)}(u) = \sum_{x : x_i = u} \pi(x)$. -/
theorem marginalDistCoord_eq_sum (π : CoordSpace X → ℝ) (i : I) (u : X i) :
    marginalDistCoord π i u = ∑ x : CoordSpace X with x i = u, π x := by
  rw [marginalDistCoord_apply, marginalDist_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ by simpa using congrArg (subCoordSingletonEquiv i) h,
    fun h ↦ by rw [← h, subCoordSingletonEquiv_restrict]⟩

/-- Single-coordinate marginalization preserves `IsProbDist`. -/
theorem isProbDist_marginalDistCoord {π : CoordSpace X → ℝ} (hπ : IsProbDist π) (i : I) :
    IsProbDist (marginalDistCoord π i) :=
  (isProbDist_marginalDist hπ {i}).comp_equiv (subCoordSingletonEquiv i).symm

/-- Single-coordinate marginalization preserves `IsFullSupportProbDist`. -/
theorem IsFullSupportProbDist.marginalDistCoord {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (i : I) :
    IsFullSupportProbDist (Papers.arxiv_2503_23340.marginalDistCoord π i) :=
  (hπ.marginalDist {i}).comp_equiv (subCoordSingletonEquiv i).symm

/-- Single-coordinate marginal of a subset marginal equals the single-coordinate marginal of `π`. -/
@[simp, grind =] theorem marginalDistCoord_tower (π : CoordSpace X → ℝ) (S : Finset I) (j : ↥S) :
    marginalDistCoord (marginalDist π S) j = marginalDistCoord π j.1 := by
  ext u; rw [marginalDistCoord_eq_sum, marginalDistCoord_eq_sum]; simp_rw [marginalDist_apply]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨xS, hxS, hSx⟩ ↦ by rw [← hxS, ← hSx]; rfl, fun hxj ↦ ⟨S.restrict x, hxj, rfl⟩⟩
  · intro xS₁ _ xS₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

private lemma marginalDist_prod_eq {ν : ∀ i : I, X i → ℝ} (hν : ∀ i, IsProbDist (ν i))
    (S : Finset I) (xS : SubCoordSpace X S) :
    marginalDist (fun x ↦ ∏ i, ν i (x i)) S xS = ∏ j : ↥S, ν j.1 (xS j) := by
  rw [marginalDist_eq_sum_compl]
  simp_rw [prod_coordSplit_eq ν S xS, ← Finset.mul_sum, ← Fintype.prod_sum,
    (hν _).sum_eq_one, Finset.prod_const_one, mul_one]

/-- For a product probability distribution $\pi$, $\pi^{(S)}$ is the product of singleton
marginals. -/
theorem marginalDist_eq_prod_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hprod : IsProductProbDist π) (S : Finset I) (xS : SubCoordSpace X S) :
    marginalDist π S xS =
      ∏ j : ↥S, marginalDist π {j.1} ((subCoordSingletonEquiv j.1).symm (xS j)) := by
  obtain ⟨ν, hν, hπ_eq⟩ := hprod
  have hfun : π = fun x ↦ ∏ i, ν i (x i) := funext hπ_eq
  rw [hfun, marginalDist_prod_eq hν S xS]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [marginalDist_prod_eq hν {j.1} ((subCoordSingletonEquiv j.1).symm (xS j))]
  let j₀ : ↥({j.1} : Finset I) := ⟨j.1, Finset.mem_singleton_self j.1⟩
  rw [Finset.prod_eq_single j₀]
  · exact congrArg (ν j.1) ((subCoordSingletonEquiv j.1).apply_symm_apply (xS j)).symm
  · exact fun k _ hk ↦ False.elim (hk (Subtype.ext (Finset.mem_singleton.mp k.2)))
  · exact fun hj₀ ↦ False.elim (hj₀ (Finset.mem_univ j₀))

/-- For a product probability distribution $\pi$, $H(\pi^{(S)}) = \sum_{i \in S}
H(\pi^{(\{i\})})$. -/
theorem finiteShannonEntropy_marginalDist_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hprod : IsProductProbDist π) (S : Finset I) :
    finiteShannonEntropy (marginalDist π S) =
      ∑ i ∈ S, finiteShannonEntropy (marginalDist π {i}) := by
  have hfun : marginalDist π S = fun xS ↦ ∏ j : ↥S, marginalDistCoord π j.1 (xS j) :=
    funext fun xS ↦ marginalDist_eq_prod_of_isProductProbDist hprod S xS
  rw [hfun, finiteShannonEntropy_prod (fun j ↦ isProbDist_marginalDistCoord hprod.isProbDist j.1),
    Finset.sum_coe_sort S (fun i ↦ finiteShannonEntropy (marginalDistCoord π i))]
  exact Finset.sum_congr rfl fun i _ ↦
    finiteShannonEntropy_comp_equiv (subCoordSingletonEquiv i).symm (marginalDist π {i})

/-- Keep-$S$-in transition matrix $P_\pi^{(S)}$ on `SubCoordSpace X S`. -/
def keepInMatrix (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) : Matrix (SubCoordSpace X S) (SubCoordSpace X S) ℝ :=
  Matrix.of fun xS yS ↦
    (∑ x : CoordSpace X with S.restrict x = xS,
      ∑ y : CoordSpace X with S.restrict y = yS, π x * P x y) / marginalDist π S xS

lemma keepInMatrix_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) : keepInMatrix π P S = Matrix.of fun xS yS ↦
      (∑ x : CoordSpace X with S.restrict x = xS,
        ∑ y : CoordSpace X with S.restrict y = yS, π x * P x y) / marginalDist π S xS := rfl

@[simp, grind =] lemma keepInMatrix_apply (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : Finset I) (xS yS : SubCoordSpace X S) :
    keepInMatrix π P S xS yS = (∑ x : CoordSpace X with S.restrict x = xS,
      ∑ y : CoordSpace X with S.restrict y = yS, π x * P x y) / marginalDist π S xS := rfl

/-- Leave-$S$-out transition matrix $P_\pi^{(-S)} := P_\pi^{(I \setminus S)}$. -/
def leaveOutMatrix (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) :
    Matrix (SubCoordSpace X (Finset.univ \ S)) (SubCoordSpace X (Finset.univ \ S)) ℝ :=
  keepInMatrix π P (Finset.univ \ S)

lemma leaveOutMatrix_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) : leaveOutMatrix π P S = keepInMatrix π P (Finset.univ \ S) := rfl

@[simp, grind =] lemma leaveOutMatrix_apply (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : Finset I)
    (xSc ySc : SubCoordSpace X (Finset.univ \ S)) :
    leaveOutMatrix π P S xSc ySc = keepInMatrix π P (Finset.univ \ S) xSc ySc := rfl

private lemma keepInMatrix_congr (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) {S₁ S₂ : Finset I} (h : S₁ = S₂) :
    keepInMatrix π P S₂ =
      Matrix.reindex (subCoordCongr h) (subCoordCongr h) (keepInMatrix π P S₁) := by
  subst h; ext x y; rfl

/-- Duality $P_\pi^{(S)} = P_\pi^{(-(I \setminus S))}$ along `subCoordCongr`. -/
theorem keepInMatrix_eq_leaveOutMatrix_compl (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : Finset I) :
    keepInMatrix π P S =
      Matrix.reindex (subCoordCongr (Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)))
        (subCoordCongr (Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)))
        (leaveOutMatrix π P (Finset.univ \ S)) :=
  keepInMatrix_congr π P (Finset.sdiff_sdiff_eq_self (Finset.subset_univ S))

/-- Explicit coordinate-pair summation formula for `keepInMatrix` via `coordSplitEquiv S`. -/
theorem keepInMatrix_apply_eq_coordSplit (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : Finset I) (xS yS : SubCoordSpace X S) :
    keepInMatrix π P S xS yS =
      (∑ p : SubCoordSpace X (Finset.univ \ S) × SubCoordSpace X (Finset.univ \ S),
        π ((coordSplitEquiv S).symm (xS, p.1)) *
          P ((coordSplitEquiv S).symm (xS, p.1)) ((coordSplitEquiv S).symm (yS, p.2))) /
      (∑ xSc : SubCoordSpace X (Finset.univ \ S), π ((coordSplitEquiv S).symm (xS, xSc))) := by
  rw [keepInMatrix_apply, marginalDist_eq_sum_compl, sum_filter_restrict_eq_sum_compl,
    Fintype.sum_prod_type]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ sum_filter_restrict_eq_sum_compl _ S yS)

/-- Explicit coordinate-pair summation formula for `leaveOutMatrix` over
`SubCoordSpace X S × SubCoordSpace X S` via `coordSplitEquiv S`. -/
theorem leaveOutMatrix_apply_eq_coordSplit (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : Finset I)
    (xSc ySc : SubCoordSpace X (Finset.univ \ S)) :
    leaveOutMatrix π P S xSc ySc =
      (∑ p : SubCoordSpace X S × SubCoordSpace X S,
        π ((coordSplitEquiv S).symm (p.1, xSc)) *
          P ((coordSplitEquiv S).symm (p.1, xSc)) ((coordSplitEquiv S).symm (p.2, ySc))) /
      (∑ xS : SubCoordSpace X S, π ((coordSplitEquiv S).symm (xS, xSc))) := by
  rw [leaveOutMatrix_apply, keepInMatrix_apply, marginalDist_apply,
    sum_filter_compl_restrict_eq_sum, sum_filter_compl_restrict_eq_sum, Fintype.sum_prod_type]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ sum_filter_compl_restrict_eq_sum _ S ySc)

/-- For full-support $\pi$ and row-stochastic $P$, `keepInMatrix π P ∅ = 1`. -/
theorem keepInMatrix_empty {π : CoordSpace X → ℝ} {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hπ : IsFullSupportProbDist π) (hP : IsStochasticMatrix P) : keepInMatrix π P ∅ = 1 := by
  ext x₀ y₀
  rw [keepInMatrix_apply, marginalDist_empty_of_isProbDist hπ.isProbDist x₀, div_one,
    Subsingleton.elim x₀ y₀, Matrix.one_apply_eq]
  have hall : ∀ z : SubCoordSpace X ∅,
      (Finset.univ.filter fun x : CoordSpace X ↦ (∅ : Finset I).restrict x = z) = Finset.univ :=
    fun z ↦ by ext x; simp [Subsingleton.elim ((∅ : Finset I).restrict x) z]
  rw [hall y₀]; simp_rw [← Finset.mul_sum, hP.row_sum, mul_one, hπ.isProbDist.sum_eq_one]

/-- For full-support $\pi$ and row-stochastic $P$, `leaveOutMatrix π P Finset.univ = 1`. -/
theorem leaveOutMatrix_univ {π : CoordSpace X → ℝ} {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hπ : IsFullSupportProbDist π) (hP : IsStochasticMatrix P) :
    leaveOutMatrix π P Finset.univ = 1 := by
  have hempty : (Finset.univ : Finset I) \ Finset.univ = ∅ := Finset.sdiff_self Finset.univ
  have hsub : Subsingleton (SubCoordSpace X (Finset.univ \ Finset.univ)) :=
    ⟨fun _ _ ↦ funext fun ⟨_, hi⟩ ↦ by simp at hi⟩
  rw [leaveOutMatrix_def, keepInMatrix_congr π P hempty.symm, keepInMatrix_empty hπ hP]
  ext x₀ y₀; simp [Matrix.one_apply, hsub.elim x₀ y₀]

/-- On `Finset.univ`, `keepInMatrix π P Finset.univ` recovers $P$ up to `subCoordUnivEquiv`. -/
theorem keepInMatrix_univ {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) :
    keepInMatrix π P Finset.univ = Matrix.reindex subCoordUnivEquiv subCoordUnivEquiv P := by
  ext x y; rw [keepInMatrix_apply, marginalDist_univ]
  have hfilt : ∀ z : SubCoordSpace X Finset.univ,
      (Finset.univ.filter fun u : CoordSpace X ↦ Finset.univ.restrict u = z) =
        {subCoordUnivEquiv.symm z} := fun z ↦ by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ subCoordUnivEquiv.injective (by simpa using h),
      fun h ↦ by subst h; exact subCoordUnivEquiv.apply_symm_apply z⟩
  rw [hfilt x, hfilt y, Finset.sum_singleton, Finset.sum_singleton,
    mul_div_cancel_left₀ _ (hπ.ne_zero _)]; rfl

/-- For full-support $\pi$ and row-stochastic $P$, `keepInMatrix π P S` is row-stochastic. -/
theorem isStochasticMatrix_keepInMatrix {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hP : IsStochasticMatrix P) (S : Finset I) : IsStochasticMatrix (keepInMatrix π P S) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun xS yS ↦ div_nonneg (Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (hπ.isProbDist.nonneg x) (hP.nonneg x y))
    ((hπ.marginalDist S).isProbDist.nonneg xS), fun xS ↦ ?_⟩
  simp_rw [keepInMatrix_apply, ← Finset.sum_div]; rw [Finset.sum_comm]
  have hsum : (∑ x : CoordSpace X with S.restrict x = xS,
      ∑ yS : SubCoordSpace X S, ∑ y : CoordSpace X with S.restrict y = yS, π x * P x y) =
      marginalDist π S xS := by
    rw [marginalDist_apply]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_fiberwise_of_maps_to (fun y _ ↦ Finset.mem_univ (S.restrict y)),
      ← Finset.mul_sum, hP.row_sum x, mul_one]
  rw [hsum, div_self ((hπ.marginalDist S).ne_zero xS)]

/-- For full-support $\pi$ and row-stochastic $P$, `leaveOutMatrix π P S` is row-stochastic. -/
theorem isStochasticMatrix_leaveOutMatrix {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hP : IsStochasticMatrix P) (S : Finset I) : IsStochasticMatrix (leaveOutMatrix π P S) :=
  isStochasticMatrix_keepInMatrix hπ hP (Finset.univ \ S)

/-- If $\pi$ has full support and is stationary for $P$, then `marginalDist π S` is stationary for
`keepInMatrix π P S`. -/
theorem isStationaryMeasure_keepInMatrix {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hstat : IsStationaryMeasure P π) (S : Finset I) :
    IsStationaryMeasure (keepInMatrix π P S) (marginalDist π S) := by
  rw [isStationaryMeasure_iff] at hstat ⊢; ext yS
  simp only [vecMul, dotProduct, keepInMatrix_apply]
  simp_rw [mul_div_cancel₀ _ ((hπ.marginalDist S).ne_zero _)]
  rw [Finset.sum_fiberwise_of_maps_to (fun x _ ↦ Finset.mem_univ (S.restrict x)),
    Finset.sum_comm, marginalDist_apply]
  exact Finset.sum_congr rfl fun y _ ↦ by simpa [vecMul, dotProduct] using congr_fun hstat y

/-- If $\pi$ has full support and is stationary for $P$, then `marginalDist π (Finset.univ \ S)`
is stationary for `leaveOutMatrix π P S`. -/
theorem isStationaryMeasure_leaveOutMatrix {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hstat : IsStationaryMeasure P π) (S : Finset I) :
    IsStationaryMeasure (leaveOutMatrix π P S) (marginalDist π (Finset.univ \ S)) :=
  isStationaryMeasure_keepInMatrix hπ hstat (Finset.univ \ S)

/-- Strict positivity inheritance: if $P(x, y) > 0$, then $P_\pi^{(S)}(x|_S, y|_S) > 0$. -/
theorem keepInMatrix_pos_of_pos {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hP : IsStochasticMatrix P) (S : Finset I) {x y : CoordSpace X} (hxy : 0 < P x y) :
    0 < keepInMatrix π P S (S.restrict x) (S.restrict y) := by
  rw [keepInMatrix_apply]; refine div_pos ?_ ((hπ.marginalDist S).pos (S.restrict x))
  have hy_le : π x * P x y ≤ ∑ y' : CoordSpace X with S.restrict y' = S.restrict y, π x * P x y' :=
    Finset.single_le_sum (fun y' _ ↦ mul_nonneg (hπ.isProbDist.nonneg x) (hP.nonneg x y'))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩)
  have hx_le : (∑ y' : CoordSpace X with S.restrict y' = S.restrict y, π x * P x y') ≤
      ∑ x' : CoordSpace X with S.restrict x' = S.restrict x,
        ∑ y' : CoordSpace X with S.restrict y' = S.restrict y, π x' * P x' y' :=
    Finset.single_le_sum (fun x' _ ↦ Finset.sum_nonneg fun y' _ ↦
      mul_nonneg (hπ.isProbDist.nonneg x') (hP.nonneg x' y'))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
  exact (mul_pos (hπ.pos x) hxy).trans_le (hy_le.trans hx_le)

/-- For full-support $\pi$ and row-stochastic $P$, `keepInMatrix π P S xS yS = 0` iff $P(x, y) = 0$
whenever $x|_S = x_S$ and $y|_S = y_S$. -/
theorem keepInMatrix_eq_zero_iff {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hP : IsStochasticMatrix P) (S : Finset I) (xS yS : SubCoordSpace X S) :
    keepInMatrix π P S xS yS = 0 ↔
      ∀ x y : CoordSpace X, S.restrict x = xS → S.restrict y = yS → P x y = 0 := by
  rw [keepInMatrix_apply, div_eq_zero_iff, or_iff_left ((hπ.marginalDist S).ne_zero xS),
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hπ.isProbDist.nonneg x) (hP.nonneg x y))]
  refine ⟨fun h x y hx hy ↦ ?_, fun h x hx ↦ Finset.sum_eq_zero fun y hy ↦ by
    rw [h x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2, mul_zero]⟩
  have hx' := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦
    mul_nonneg (hπ.isProbDist.nonneg x) (hP.nonneg x y')).mp
    (h x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
    y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
  exact (mul_eq_zero.mp hx').resolve_left (hπ.ne_zero x)

/-- Tower law $(P_\pi^{(T)})_{\pi^{(T)}}^{(S)} = P_\pi^{(S)}$ for $S \subseteq T$ along
`subCoordTowerEquiv hST`. -/
theorem keepInMatrix_tower {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) {S T : Finset I} (hST : S ⊆ T) :
    keepInMatrix (marginalDist π T) (keepInMatrix π P T)
        (Finset.univ.filter fun j : ↥T ↦ j.1 ∈ S) =
      Matrix.reindex (subCoordTowerEquiv hST).symm (subCoordTowerEquiv hST).symm
        (keepInMatrix π P S) := by
  let S' : Finset ↥T := Finset.univ.filter fun j : ↥T ↦ j.1 ∈ S
  change keepInMatrix (marginalDist π T) (keepInMatrix π P T) S' = _
  ext xS' yS'; let xS := subCoordTowerEquiv hST xS'; let yS := subCoordTowerEquiv hST yS'
  rw [keepInMatrix_apply, marginalDist_keepIn_tower π hST xS', Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, keepInMatrix_apply]
  congr 1
  have hcancel : ∀ xT yT : SubCoordSpace X T,
      marginalDist π T xT * keepInMatrix π P T xT yT =
        ∑ x : CoordSpace X with T.restrict x = xT,
          ∑ y : CoordSpace X with T.restrict y = yT, π x * P x y :=
    fun xT _ ↦ mul_div_cancel₀ _ ((hπ.marginalDist T).ne_zero xT)
  simp_rw [hcancel]
  have hmem : ∀ (zT : SubCoordSpace X T) (zS' : SubCoordSpace (fun j : ↥T ↦ X j.1) S'),
      S'.restrict zT = zS' ↔ Finset.restrict₂ hST zT = subCoordTowerEquiv hST zS' :=
    fun zT zS' ↦ ⟨fun h ↦ funext fun ⟨i, hiS⟩ ↦
        congr_fun h ⟨⟨i, hST hiS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩⟩,
      fun h ↦ funext fun ⟨⟨i, _⟩, hiF⟩ ↦ congr_fun h ⟨i, (Finset.mem_filter.mp hiF).2⟩⟩
  have hbiU_y : ∀ x : CoordSpace X,
      (∑ yT : SubCoordSpace X T with S'.restrict yT = yS',
        ∑ y : CoordSpace X with T.restrict y = yT, π x * P x y) =
      ∑ y : CoordSpace X with S.restrict y = yS, π x * P x y := fun x ↦ by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hmem]
      exact ⟨fun ⟨yT, hyT, hTy⟩ ↦ by
          change Finset.restrict₂ hST (T.restrict y) = yS; rw [hTy, hyT],
        fun hyS ↦ ⟨T.restrict y, hyS, rfl⟩⟩
    · intro yT₁ _ yT₂ _ hne
      exact Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦
        hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
  have hswap : ∀ xT : SubCoordSpace X T,
      (∑ yT : SubCoordSpace X T with S'.restrict yT = yS',
        ∑ x : CoordSpace X with T.restrict x = xT,
          ∑ y : CoordSpace X with T.restrict y = yT, π x * P x y) =
      ∑ x : CoordSpace X with T.restrict x = xT,
        ∑ y : CoordSpace X with S.restrict y = yS, π x * P x y :=
    fun _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ ↦ hbiU_y x)
  simp_rw [hswap]; rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hmem]
    exact ⟨fun ⟨xT, hxT, hTx⟩ ↦ by
        change Finset.restrict₂ hST (T.restrict x) = xS; rw [hTx, hxT],
      fun hxS ↦ ⟨T.restrict x, hxS, rfl⟩⟩
  · intro xT₁ _ xT₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

/-- Keep-$S$-in projection of `stationaryProj π` equals `stationaryProj (marginalDist π S)`. -/
@[grind =] theorem keepInMatrix_stationaryProj {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (S : Finset I) :
    keepInMatrix π (stationaryProj π) S = stationaryProj (marginalDist π S) := by
  ext xS yS; rw [keepInMatrix_apply, stationaryProj_apply]
  have hnum : (∑ x : CoordSpace X with S.restrict x = xS,
      ∑ y : CoordSpace X with S.restrict y = yS, π x * stationaryProj π x y) =
      marginalDist π S xS * marginalDist π S yS := by
    simp_rw [stationaryProj_apply, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
  rw [hnum, mul_div_cancel_left₀ _ ((hπ.marginalDist S).ne_zero xS)]

/-- Keep-$S$-in projection of `coordTensorMatrix L` of row-stochastic matrices equals
`coordTensorMatrix (fun j : ↥S ↦ L j.1)` for any full-support $\pi$. -/
theorem keepInMatrix_coordTensorMatrix {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {L : ∀ i : I, Matrix (X i) (X i) ℝ} (hL : ∀ i, IsStochasticMatrix (L i)) (S : Finset I) :
    keepInMatrix π (coordTensorMatrix L) S = coordTensorMatrix (fun j : ↥S ↦ L j.1) := by
  ext xS yS; rw [keepInMatrix_apply, coordTensorMatrix_apply]
  have hinner : ∀ x : CoordSpace X, S.restrict x = xS →
      (∑ y : CoordSpace X with S.restrict y = yS, π x * coordTensorMatrix L x y) =
        π x * ∏ j : ↥S, L j.1 (xS j) (yS j) := fun x hx ↦ by
    rw [sum_filter_restrict_eq_sum_compl, ← Finset.mul_sum]; congr 1
    have hsplit : ∀ ySc : SubCoordSpace X (Finset.univ \ S),
        coordTensorMatrix L x ((coordSplitEquiv S).symm (yS, ySc)) =
          (∏ j : ↥S, L j.1 (xS j) (yS j)) *
            ∏ k : ↥(Finset.univ \ S), L k.1 (x k.1) (ySc k) := fun ySc ↦ by
      rw [coordTensorMatrix_apply, prod_coordSplit_eq (fun i yi ↦ L i (x i) yi) S yS ySc]
      exact congrArg (· * _) (Finset.prod_congr rfl fun j _ ↦ by
        have hxj : x j.1 = xS j := congr_fun hx j; rw [hxj])
    simp_rw [hsplit, ← Finset.mul_sum, ← Fintype.prod_sum, (hL _).row_sum, Finset.prod_const_one,
      mul_one]
  have hsum : (∑ x : CoordSpace X with S.restrict x = xS,
      ∑ y : CoordSpace X with S.restrict y = yS, π x * coordTensorMatrix L x y) =
      marginalDist π S xS * ∏ j : ↥S, L j.1 (xS j) (yS j) := by
    rw [marginalDist_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ hinner x (Finset.mem_filter.mp hx).2
  rw [hsum, mul_div_cancel_left₀ _ ((hπ.marginalDist S).ne_zero xS)]

end MarginalsAndProjections

end Papers.arxiv_2503_23340
