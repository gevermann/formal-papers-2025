module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Yu. Osipenko, "Exact inequalities and
   optimal recovery by inaccurate information", arXiv:2504.09139,
   https://arxiv.org/abs/2504.09139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Abstract Optimal Recovery, Exact Inequalities, and Weighted $L_p(\mathbb{R}^d)$ Spaces

This module formalizes the foundational definitions and abstract results for optimal recovery of
linear operators from inaccurate information, abstract exact inequalities for tuples of linear
operators, and weighted $L_p(\mathbb{R}^d)$ multiplier spaces and operators in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2504_09139.constraintSet`: the class $W = \{x \in X : \|\Lambda_j x\| \le
  \delta_j,\ j = m + 1, \ldots, N\}$ of elements satisfying the tail operator norm constraints.
* `Papers.arxiv_2504_09139.methodError`: worst-case error $e(\Lambda_0, W, \delta, \Phi)$ of a
  recovery method $\Phi$ valued in $\mathbb{R}_{\ge 0}^\infty$.
* `Papers.arxiv_2504_09139.optimalError`: optimal recovery error $E(\Lambda_0, W, \delta)$ over
  all recovery methods.
* `Papers.arxiv_2504_09139.IsOptimalMethod`: optimality predicate $e(\Lambda_0, W, \delta, \Phi)
  = E(\Lambda_0, W, \delta)$ for a recovery method $\Phi$.
* `Papers.arxiv_2504_09139.norm_target_le_optimalError` and
  `Papers.arxiv_2504_09139.iSup_norm_target_le_optimalError`: general symmetric-class lower
  bound $\|\Lambda_0 x\| \le E(\Lambda_0, W, \delta)$ for admissible $x \in W$ with $-x \in W$.
* `Papers.arxiv_2504_09139.opNormTuple`, `Papers.arxiv_2504_09139.supTargetNorm`,
  `Papers.arxiv_2504_09139.IsExactInequality`, and
  `Papers.arxiv_2504_09139.IsExactInequalityReal`: abstract exact inequalities for operator norm
  tuples, together with `Papers.arxiv_2504_09139.isExactInequality_supTargetNorm` establishing
  that the extremal envelope $\kappa(\delta) = \sup_{\|\Lambda_j x\| \le \delta_j} \|\Lambda_0 x\|$
  yields an exact inequality.
* `Papers.arxiv_2504_09139.weightProd`, `Papers.arxiv_2504_09139.weightAbsProd`, and
  `Papers.arxiv_2504_09139.HasFullModulusRange`: complex multi-weight power products
  $\varphi^\alpha(\xi)$, modulus products $|\varphi(\xi)|^\alpha$, and the full positive modulus
  range condition.
* `Papers.arxiv_2504_09139.WeightedDomain`, `Papers.arxiv_2504_09139.WeightedClass`,
  `Papers.arxiv_2504_09139.weightOp`, `Papers.arxiv_2504_09139.weightTargetOp`, and
  `Papers.arxiv_2504_09139.linearWeightMethod`: the weighted space
  $\mathcal{W}_p^{\mathcal{A}}(\mathbb{R}^d)$, its norm-constrained class
  $W_p^{\mathcal{A}}(\mathbb{R}^d, \bar{\delta})$, the multiplier operators $\Lambda_j$ and
  $\Lambda_0$, and linear multiplier recovery methods $\Phi(y) = \sum_{j \in M} a_j y_j$.

## Source correspondence

* Section 1 (`lines 79–113` of `main.tex`): abstract optimal recovery problem, method error,
  optimal recovery method, optimal recovery error, multi-weight power products, weighted domain
  $\mathcal{W}_p^{\mathcal{A}}(\mathbb{R}^d)$, multiplier operators $\Lambda_j$, and constrained
  class $W_p^{\mathcal{A}}(\mathbb{R}^d, \bar{\delta})$.
* Section 2 (`lines 138, 143–145, 164–177` of `main.tex`): full positive modulus range hypothesis,
  linear multiplier recovery methods, and the general symmetric-class lower bound.
* Section 3 (`lines 398–422` of `main.tex`): definition of an exact inequality for linear operators
  and Proposition 1 proving exactness of the extremal supremum envelope.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_09139

/-! ### Section 1: Abstract Optimal Recovery Problem -/

section AbstractRecovery

variable {𝕜 : Type*} [Semiring 𝕜]
variable {X Y₀ : Type*} [AddCommGroup X] [Module 𝕜 X] [SeminormedAddCommGroup Y₀] [Module 𝕜 Y₀]

/-- Given $N$ linear operators $\Lambda_j : X \to Y_j$ and tolerance vector $\delta$, the class
$W = \{x \in X : \|\Lambda_j x\| \le \delta_j \text{ for all } m \le j < N\}$ of elements
satisfying the tail operator norm bounds. When $m \ge N$ (in particular when $m = N$), this set
is the entire space $X$. -/
def constraintSet {N : ℕ} {Y : Fin N → Type*} [∀ j, SeminormedAddCommGroup (Y j)]
    [∀ j, Module 𝕜 (Y j)] (m : ℕ) (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) (δ : Fin N → ℝ) : Set X :=
  {x : X | ∀ j : Fin N, m ≤ j.1 → ‖Λ j x‖ ≤ δ j}

/-- Definitional expansion of `constraintSet`. -/
theorem constraintSet_def {N : ℕ} {Y : Fin N → Type*} [∀ j, SeminormedAddCommGroup (Y j)]
    [∀ j, Module 𝕜 (Y j)] (m : ℕ) (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) (δ : Fin N → ℝ) :
    constraintSet m Λ δ = {x : X | ∀ j : Fin N, m ≤ j.1 → ‖Λ j x‖ ≤ δ j} :=
  rfl

/-- Membership characterization for `constraintSet`. -/
@[simp, grind =]
theorem mem_constraintSet_iff {N : ℕ} {Y : Fin N → Type*} [∀ j, SeminormedAddCommGroup (Y j)]
    [∀ j, Module 𝕜 (Y j)] {m : ℕ} {Λ : (j : Fin N) → X →ₗ[𝕜] Y j} {δ : Fin N → ℝ} {x : X} :
    x ∈ constraintSet m Λ δ ↔ ∀ j : Fin N, m ≤ j.1 → ‖Λ j x‖ ≤ δ j :=
  Iff.rfl

/-- When $N \le m$, there are no tail constraints and `constraintSet m Λ δ` is `Set.univ`. -/
@[simp]
theorem constraintSet_eq_univ_of_le {N m : ℕ} {Y : Fin N → Type*}
    [∀ j, SeminormedAddCommGroup (Y j)] [∀ j, Module 𝕜 (Y j)]
    (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) (δ : Fin N → ℝ) (h : N ≤ m) :
    constraintSet m Λ δ = Set.univ := by
  ext x
  simp only [mem_constraintSet_iff, Set.mem_univ, iff_true]
  intro j hj
  omega

/-- When $m = N$, `constraintSet N Λ δ` equals the whole space `Set.univ`. -/
theorem constraintSet_self {N : ℕ} {Y : Fin N → Type*} [∀ j, SeminormedAddCommGroup (Y j)]
    [∀ j, Module 𝕜 (Y j)] (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) (δ : Fin N → ℝ) :
    constraintSet N Λ δ = Set.univ :=
  constraintSet_eq_univ_of_le Λ δ le_rfl

/-- Symmetry of `constraintSet` under negation. -/
theorem neg_mem_constraintSet {N : ℕ} {Y : Fin N → Type*} [∀ j, SeminormedAddCommGroup (Y j)]
    [∀ j, Module 𝕜 (Y j)] {m : ℕ} {Λ : (j : Fin N) → X →ₗ[𝕜] Y j} {δ : Fin N → ℝ} {x : X}
    (hx : x ∈ constraintSet m Λ δ) : -x ∈ constraintSet m Λ δ := by
  intro j hj
  rw [map_neg, norm_neg]
  exact hx j hj

/-- Negation invariance of membership in `constraintSet`. -/
theorem neg_mem_constraintSet_iff {N : ℕ} {Y : Fin N → Type*} [∀ j, SeminormedAddCommGroup (Y j)]
    [∀ j, Module 𝕜 (Y j)] {m : ℕ} {Λ : (j : Fin N) → X →ₗ[𝕜] Y j} {δ : Fin N → ℝ} {x : X} :
    -x ∈ constraintSet m Λ δ ↔ x ∈ constraintSet m Λ δ :=
  ⟨fun h ↦ neg_neg x ▸ neg_mem_constraintSet h, neg_mem_constraintSet⟩

/-- Zero belongs to `constraintSet m Λ δ` whenever the tail tolerances are nonnegative. -/
theorem zero_mem_constraintSet {N : ℕ} {Y : Fin N → Type*} [∀ j, SeminormedAddCommGroup (Y j)]
    [∀ j, Module 𝕜 (Y j)] {m : ℕ} (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) {δ : Fin N → ℝ}
    (hδ : ∀ j : Fin N, m ≤ j.1 → 0 ≤ δ j) : (0 : X) ∈ constraintSet m Λ δ := by
  intro j hj
  simpa using hδ j hj

/-- Restriction of a family of operators indexed by `Fin N` to the first `m` observed indices
via `Fin.castLE`. -/
def obsOp {N m : ℕ} {Y : Fin N → Type*} (hm : m ≤ N) (Λ : (j : Fin N) → Y j) :
    (i : Fin m) → Y (Fin.castLE hm i) :=
  fun i ↦ Λ (Fin.castLE hm i)

/-- Evaluation of `obsOp` at an observed index `i : Fin m`. -/
@[simp, grind =]
theorem obsOp_apply {N m : ℕ} {Y : Fin N → Type*} (hm : m ≤ N) (Λ : (j : Fin N) → Y j)
    (i : Fin m) : obsOp hm Λ i = Λ (Fin.castLE hm i) :=
  rfl

/-- Restriction of a tolerance vector `δ : Fin N → ℝ` to the first `m` observed tolerances. -/
def obsDelta {N m : ℕ} (hm : m ≤ N) (δ : Fin N → ℝ) : Fin m → ℝ :=
  fun i ↦ δ (Fin.castLE hm i)

/-- Evaluation of `obsDelta` at an observed index `i : Fin m`. -/
@[simp, grind =]
theorem obsDelta_apply {N m : ℕ} (hm : m ≤ N) (δ : Fin N → ℝ) (i : Fin m) :
    obsDelta hm δ i = δ (Fin.castLE hm i) :=
  rfl

/-- Splitting all `N` operator norm bounds into the tail class `constraintSet m Λ δ` and the first
`m` observed operator bounds. -/
theorem mem_constraintSet_and_obs_iff {N m : ℕ} {Y : Fin N → Type*}
    [∀ j, SeminormedAddCommGroup (Y j)] [∀ j, Module 𝕜 (Y j)] (hm : m ≤ N)
    {Λ : (j : Fin N) → X →ₗ[𝕜] Y j} {δ : Fin N → ℝ} {x : X} :
    (x ∈ constraintSet m Λ δ ∧ ∀ i : Fin m, ‖obsOp hm Λ i x‖ ≤ obsDelta hm δ i) ↔
      ∀ j : Fin N, ‖Λ j x‖ ≤ δ j := by
  constructor
  · rintro ⟨htail, hobs⟩ j
    by_cases hj : j.1 < m
    · exact hobs ⟨j.1, hj⟩
    · exact htail j (Nat.le_of_not_lt hj)
  · intro hall
    refine ⟨fun j _ ↦ hall j, fun i ↦ hall (Fin.castLE hm i)⟩

/-- Worst-case error $e(\Lambda_0, W, \delta, \Phi) \in \mathbb{R}_{\ge 0}^\infty$ of a recovery
method $\Phi : (\prod_{i \in I} Y_i) \to Y_0$ for recovering $\Lambda_0 x$ on $x \in W$ from
inaccurate observations $y_i \in Y_i$ satisfying $\|\Lambda_i x - y_i\| \le \delta_i$. Taking
values in $\mathbb{R}_{\ge 0}^\infty$ faithfully represents unbounded error on unconstrained
methods without real-supremum junk values. -/
def methodError {I : Type*} {Y : I → Type*} [∀ i, SeminormedAddCommGroup (Y i)]
    [∀ i, Module 𝕜 (Y i)] (Λ₀ : X →ₗ[𝕜] Y₀) (W : Set X) (Λ : (i : I) → X →ₗ[𝕜] Y i)
    (δ : I → ℝ) (Φ : ((i : I) → Y i) → Y₀) : ℝ≥0∞ :=
  ⨆ (x ∈ W) (y : (i : I) → Y i) (_ : ∀ i, ‖Λ i x - y i‖ ≤ δ i), ENNReal.ofReal ‖Λ₀ x - Φ y‖

/-- Definitional expansion of `methodError`. -/
theorem methodError_def {I : Type*} {Y : I → Type*} [∀ i, SeminormedAddCommGroup (Y i)]
    [∀ i, Module 𝕜 (Y i)] (Λ₀ : X →ₗ[𝕜] Y₀) (W : Set X) (Λ : (i : I) → X →ₗ[𝕜] Y i)
    (δ : I → ℝ) (Φ : ((i : I) → Y i) → Y₀) :
    methodError Λ₀ W Λ δ Φ =
      ⨆ (x ∈ W) (y : (i : I) → Y i) (_ : ∀ i, ‖Λ i x - y i‖ ≤ δ i),
        ENNReal.ofReal ‖Λ₀ x - Φ y‖ :=
  rfl

/-- Error of optimal recovery $E(\Lambda_0, W, \delta) = \inf_{\Phi} e(\Lambda_0, W, \delta, \Phi)$
valued in $\mathbb{R}_{\ge 0}^\infty$. -/
def optimalError {I : Type*} {Y : I → Type*} [∀ i, SeminormedAddCommGroup (Y i)]
    [∀ i, Module 𝕜 (Y i)] (Λ₀ : X →ₗ[𝕜] Y₀) (W : Set X) (Λ : (i : I) → X →ₗ[𝕜] Y i)
    (δ : I → ℝ) : ℝ≥0∞ :=
  ⨅ Φ : ((i : I) → Y i) → Y₀, methodError Λ₀ W Λ δ Φ

/-- Definitional expansion of `optimalError`. -/
theorem optimalError_def {I : Type*} {Y : I → Type*} [∀ i, SeminormedAddCommGroup (Y i)]
    [∀ i, Module 𝕜 (Y i)] (Λ₀ : X →ₗ[𝕜] Y₀) (W : Set X) (Λ : (i : I) → X →ₗ[𝕜] Y i)
    (δ : I → ℝ) :
    optimalError Λ₀ W Λ δ = ⨅ Φ : ((i : I) → Y i) → Y₀, methodError Λ₀ W Λ δ Φ :=
  rfl

/-- A recovery method $\Phi$ is optimal if its worst-case error equals the optimal recovery error
$E(\Lambda_0, W, \delta)$. -/
def IsOptimalMethod {I : Type*} {Y : I → Type*} [∀ i, SeminormedAddCommGroup (Y i)]
    [∀ i, Module 𝕜 (Y i)] (Λ₀ : X →ₗ[𝕜] Y₀) (W : Set X) (Λ : (i : I) → X →ₗ[𝕜] Y i)
    (δ : I → ℝ) (Φ : ((i : I) → Y i) → Y₀) : Prop :=
  methodError Λ₀ W Λ δ Φ = optimalError Λ₀ W Λ δ

/-- Definitional expansion of `IsOptimalMethod`. -/
theorem isOptimalMethod_def {I : Type*} {Y : I → Type*} [∀ i, SeminormedAddCommGroup (Y i)]
    [∀ i, Module 𝕜 (Y i)] (Λ₀ : X →ₗ[𝕜] Y₀) (W : Set X) (Λ : (i : I) → X →ₗ[𝕜] Y i)
    (δ : I → ℝ) (Φ : ((i : I) → Y i) → Y₀) :
    IsOptimalMethod Λ₀ W Λ δ Φ ↔ methodError Λ₀ W Λ δ Φ = optimalError Λ₀ W Λ δ :=
  Iff.rfl

/-- The optimal recovery error is bounded above by the error of any recovery method. -/
theorem optimalError_le_methodError {I : Type*} {Y : I → Type*}
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, Module 𝕜 (Y i)]
    (Λ₀ : X →ₗ[𝕜] Y₀) (W : Set X) (Λ : (i : I) → X →ₗ[𝕜] Y i) (δ : I → ℝ)
    (Φ : ((i : I) → Y i) → Y₀) :
    optimalError Λ₀ W Λ δ ≤ methodError Λ₀ W Λ δ Φ :=
  iInf_le _ Φ

/-- A recovery method is optimal if and only if its error does not exceed `optimalError`. -/
@[simp, grind =]
theorem isOptimalMethod_iff_methodError_le {I : Type*} {Y : I → Type*}
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, Module 𝕜 (Y i)]
    {Λ₀ : X →ₗ[𝕜] Y₀} {W : Set X} {Λ : (i : I) → X →ₗ[𝕜] Y i} {δ : I → ℝ}
    {Φ : ((i : I) → Y i) → Y₀} :
    IsOptimalMethod Λ₀ W Λ δ Φ ↔ methodError Λ₀ W Λ δ Φ ≤ optimalError Λ₀ W Λ δ :=
  ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (optimalError_le_methodError Λ₀ W Λ δ Φ)⟩

/-- Any admissible pair `(x, y)` bounds `methodError` from below by `‖Λ₀ x - Φ y‖`. -/
theorem le_methodError_of_admissible {I : Type*} {Y : I → Type*}
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, Module 𝕜 (Y i)]
    {Λ₀ : X →ₗ[𝕜] Y₀} {W : Set X} {Λ : (i : I) → X →ₗ[𝕜] Y i} {δ : I → ℝ}
    (Φ : ((i : I) → Y i) → Y₀) {x : X} (hx : x ∈ W) {y : (i : I) → Y i}
    (hy : ∀ i, ‖Λ i x - y i‖ ≤ δ i) :
    ENNReal.ofReal ‖Λ₀ x - Φ y‖ ≤ methodError Λ₀ W Λ δ Φ :=
  le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

/-- Universal upper-bound characterization of `methodError`. -/
theorem methodError_le_iff {I : Type*} {Y : I → Type*}
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, Module 𝕜 (Y i)]
    {Λ₀ : X →ₗ[𝕜] Y₀} {W : Set X} {Λ : (i : I) → X →ₗ[𝕜] Y i} {δ : I → ℝ}
    {Φ : ((i : I) → Y i) → Y₀} {B : ℝ≥0∞} :
    methodError Λ₀ W Λ δ Φ ≤ B ↔
      ∀ x ∈ W, ∀ y : (i : I) → Y i, (∀ i, ‖Λ i x - y i‖ ≤ δ i) →
        ENNReal.ofReal ‖Λ₀ x - Φ y‖ ≤ B := by
  simp [methodError]

/-- Pointwise real upper bound criterion for `methodError`. -/
theorem methodError_le_ofReal {I : Type*} {Y : I → Type*}
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, Module 𝕜 (Y i)]
    {Λ₀ : X →ₗ[𝕜] Y₀} {W : Set X} {Λ : (i : I) → X →ₗ[𝕜] Y i} {δ : I → ℝ}
    {Φ : ((i : I) → Y i) → Y₀} {C : ℝ}
    (h : ∀ x ∈ W, ∀ y : (i : I) → Y i, (∀ i, ‖Λ i x - y i‖ ≤ δ i) → ‖Λ₀ x - Φ y‖ ≤ C) :
    methodError Λ₀ W Λ δ Φ ≤ ENNReal.ofReal C := by
  rw [methodError_le_iff]
  intro x hx y hy
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- General symmetric-element lower bound for any recovery method $\Phi$ into a normed space
$Y_0$: if both $x$ and $-x$ belong to $W$ and $\|\Lambda_i x\| \le \delta_i$ for all $i$, then the
zero observation $y = 0$ is admissible for both $x$ and $-x$, forcing
$\|\Lambda_0 x\| \le e(\Lambda_0, W, \delta, \Phi)$. -/
theorem norm_target_le_methodError [NormedSpace ℝ Y₀] {I : Type*} {Y : I → Type*}
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, Module 𝕜 (Y i)]
    {Λ₀ : X →ₗ[𝕜] Y₀} {W : Set X} {Λ : (i : I) → X →ₗ[𝕜] Y i} {δ : I → ℝ}
    (Φ : ((i : I) → Y i) → Y₀) {x : X} (hx : x ∈ W) (hnx : -x ∈ W)
    (hΛ : ∀ i, ‖Λ i x‖ ≤ δ i) :
    ENNReal.ofReal ‖Λ₀ x‖ ≤ methodError Λ₀ W Λ δ Φ := by
  have hy_pos : ∀ i, ‖Λ i x - (0 : (i : I) → Y i) i‖ ≤ δ i := by simpa using hΛ
  have hy_neg : ∀ i, ‖Λ i (-x) - (0 : (i : I) → Y i) i‖ ≤ δ i := by
    intro i
    simpa [map_neg, norm_neg] using hΛ i
  have h1 := le_methodError_of_admissible (Λ₀ := Λ₀) Φ hx hy_pos
  have h2 := le_methodError_of_admissible (Λ₀ := Λ₀) Φ hnx hy_neg
  have htri : 2 * ‖Λ₀ x‖ ≤ ‖Λ₀ x - Φ 0‖ + ‖Λ₀ (-x) - Φ 0‖ := by
    calc
      2 * ‖Λ₀ x‖ = ‖(2 : ℝ) • Λ₀ x‖ := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      _ = ‖(Λ₀ x - Φ 0) - (Λ₀ (-x) - Φ 0)‖ := by
        rw [two_smul, map_neg, sub_sub_sub_cancel_right, sub_neg_eq_add]
      _ ≤ ‖Λ₀ x - Φ 0‖ + ‖Λ₀ (-x) - Φ 0‖ := norm_sub_le _ _
  have h2_enn : (2 : ℝ≥0∞) * ENNReal.ofReal ‖Λ₀ x‖ ≤
      (2 : ℝ≥0∞) * methodError Λ₀ W Λ δ Φ := by
    calc
      (2 : ℝ≥0∞) * ENNReal.ofReal ‖Λ₀ x‖ = ENNReal.ofReal (2 * ‖Λ₀ x‖) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (‖Λ₀ x - Φ 0‖ + ‖Λ₀ (-x) - Φ 0‖) := ENNReal.ofReal_le_ofReal htri
      _ = ENNReal.ofReal ‖Λ₀ x - Φ 0‖ + ENNReal.ofReal ‖Λ₀ (-x) - Φ 0‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
      _ ≤ methodError Λ₀ W Λ δ Φ + methodError Λ₀ W Λ δ Φ := add_le_add h1 h2
      _ = (2 : ℝ≥0∞) * methodError Λ₀ W Λ δ Φ := (two_mul _).symm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2_enn

/-- General symmetric-element lower bound for the optimal recovery error: if $x \in W$, $-x \in W$,
and $\|\Lambda_i x\| \le \delta_i$ for all $i$, then
$\|\Lambda_0 x\| \le E(\Lambda_0, W, \delta)$. -/
theorem norm_target_le_optimalError [NormedSpace ℝ Y₀] {I : Type*} {Y : I → Type*}
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, Module 𝕜 (Y i)]
    {Λ₀ : X →ₗ[𝕜] Y₀} {W : Set X} {Λ : (i : I) → X →ₗ[𝕜] Y i} {δ : I → ℝ}
    {x : X} (hx : x ∈ W) (hnx : -x ∈ W) (hΛ : ∀ i, ‖Λ i x‖ ≤ δ i) :
    ENNReal.ofReal ‖Λ₀ x‖ ≤ optimalError Λ₀ W Λ δ :=
  le_iInf fun Φ ↦ norm_target_le_methodError Φ hx hnx hΛ

/-- Supremum lower bound for optimal recovery on any balanced/symmetric class $W$:
$\sup_{x \in W,\ \|\Lambda_i x\| \le \delta_i} \|\Lambda_0 x\| \le E(\Lambda_0, W, \delta)$. -/
theorem iSup_norm_target_le_optimalError [NormedSpace ℝ Y₀] {I : Type*} {Y : I → Type*}
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, Module 𝕜 (Y i)]
    (Λ₀ : X →ₗ[𝕜] Y₀) {W : Set X} (hW : ∀ x ∈ W, -x ∈ W)
    (Λ : (i : I) → X →ₗ[𝕜] Y i) (δ : I → ℝ) :
    (⨆ (x ∈ W) (_ : ∀ i, ‖Λ i x‖ ≤ δ i), ENNReal.ofReal ‖Λ₀ x‖) ≤
      optimalError Λ₀ W Λ δ :=
  iSup₂_le fun x hx ↦ iSup_le fun hΛ ↦ norm_target_le_optimalError hx (hW x hx) hΛ

/-- Specialization of the symmetric-class lower bound to `W = constraintSet m Λ δ` and the first
`m` observed operators (`m ≤ N`): the optimal recovery error dominates the extremal value
$\sup_{\|\Lambda_j x\| \le \delta_j,\ 1 \le j \le N} \|\Lambda_0 x\|$. -/
theorem iSup_norm_target_le_optimalError_constraintSet [NormedSpace ℝ Y₀] {N m : ℕ}
    {Y : Fin N → Type*} [∀ j, SeminormedAddCommGroup (Y j)] [∀ j, Module 𝕜 (Y j)] (hm : m ≤ N)
    (Λ₀ : X →ₗ[𝕜] Y₀) (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) (δ : Fin N → ℝ) :
    (⨆ (x : X) (_ : ∀ j : Fin N, ‖Λ j x‖ ≤ δ j), ENNReal.ofReal ‖Λ₀ x‖) ≤
      optimalError Λ₀ (constraintSet m Λ δ) (obsOp hm Λ) (obsDelta hm δ) := by
  refine iSup₂_le fun x hall ↦ ?_
  obtain ⟨hxW, hobs⟩ := (mem_constraintSet_and_obs_iff hm).mpr hall
  exact norm_target_le_optimalError hxW (neg_mem_constraintSet hxW) hobs

/-- Criterion for simultaneous identification of optimal recovery error and optimality of a
recovery method $\Phi$: if $B \le E(\Lambda_0, W, \delta)$ and $e(\Lambda_0, W, \delta, \Phi) \le
B$, then $E(\Lambda_0, W, \delta) = B$ and $\Phi$ is optimal. -/
theorem optimalError_eq_and_isOptimalMethod_of_bounds {I : Type*} {Y : I → Type*}
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, Module 𝕜 (Y i)]
    {Λ₀ : X →ₗ[𝕜] Y₀} {W : Set X} {Λ : (i : I) → X →ₗ[𝕜] Y i} {δ : I → ℝ}
    {Φ : ((i : I) → Y i) → Y₀} {B : ℝ≥0∞}
    (hlow : B ≤ optimalError Λ₀ W Λ δ) (hup : methodError Λ₀ W Λ δ Φ ≤ B) :
    optimalError Λ₀ W Λ δ = B ∧ IsOptimalMethod Λ₀ W Λ δ Φ := by
  have hopt_le : optimalError Λ₀ W Λ δ ≤ B :=
    (optimalError_le_methodError Λ₀ W Λ δ Φ).trans hup
  have heq : optimalError Λ₀ W Λ δ = B := le_antisymm hopt_le hlow
  exact ⟨heq, isOptimalMethod_iff_methodError_le.mpr (hup.trans hlow)⟩

end AbstractRecovery

/-! ### Section 3: Abstract Exact Inequalities and Extremal Envelope -/

section ExactInequalities

variable {𝕜 : Type*} [Semiring 𝕜]
variable {X Y₀ : Type*} [AddCommGroup X] [Module 𝕜 X] [SeminormedAddCommGroup Y₀] [Module 𝕜 Y₀]
variable {N : ℕ} {Y : Fin N → Type*} [∀ j, SeminormedAddCommGroup (Y j)] [∀ j, Module 𝕜 (Y j)]

/-- Tuple of operator norms $\Lambda x = (\|\Lambda_1 x\|_{Y_1}, \ldots, \|\Lambda_N x\|_{Y_N})$
associated with $x \in X$. -/
def opNormTuple (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) (x : X) : Fin N → ℝ :=
  fun j ↦ ‖Λ j x‖

/-- Evaluation of `opNormTuple` at coordinate `j`. -/
@[simp, grind =]
theorem opNormTuple_apply (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) (x : X) (j : Fin N) :
    opNormTuple Λ x j = ‖Λ j x‖ :=
  rfl

/-- Every coordinate of `opNormTuple Λ x` is nonnegative. -/
theorem opNormTuple_nonneg (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) (x : X) (j : Fin N) :
    0 ≤ opNormTuple Λ x j :=
  norm_nonneg _

/-- The operator norm tuple of `0` is `0`. -/
@[simp]
theorem opNormTuple_zero (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) :
    opNormTuple Λ 0 = 0 := by
  ext j
  simp [opNormTuple]

/-- Evenness of `opNormTuple` under negation. -/
@[simp]
theorem opNormTuple_neg (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) (x : X) :
    opNormTuple Λ (-x) = opNormTuple Λ x := by
  ext j
  simp [opNormTuple]

/-- Extremal target norm $\sup_{x \in X,\ \|\Lambda_j x\| \le \delta_j} \|\Lambda_0 x\|_{Y_0}$
valued in $\mathbb{R}_{\ge 0}^\infty$. -/
def supTargetNorm (Λ₀ : X →ₗ[𝕜] Y₀) (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) (δ : Fin N → ℝ) : ℝ≥0∞ :=
  ⨆ (x : X) (_ : ∀ j : Fin N, ‖Λ j x‖ ≤ δ j), ENNReal.ofReal ‖Λ₀ x‖

/-- Definitional expansion of `supTargetNorm`. -/
theorem supTargetNorm_def (Λ₀ : X →ₗ[𝕜] Y₀) (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) (δ : Fin N → ℝ) :
    supTargetNorm Λ₀ Λ δ = ⨆ (x : X) (_ : ∀ j : Fin N, ‖Λ j x‖ ≤ δ j), ENNReal.ofReal ‖Λ₀ x‖ :=
  rfl

/-- Any element satisfying `∀ j, ‖Λ j x‖ ≤ δ j` bounds `supTargetNorm Λ₀ Λ δ` below. -/
theorem le_supTargetNorm_of_le (Λ₀ : X →ₗ[𝕜] Y₀) (Λ : (j : Fin N) → X →ₗ[𝕜] Y j)
    {δ : Fin N → ℝ} {x : X} (hx : ∀ j : Fin N, ‖Λ j x‖ ≤ δ j) :
    ENNReal.ofReal ‖Λ₀ x‖ ≤ supTargetNorm Λ₀ Λ δ :=
  le_iSup₂_of_le x hx le_rfl

/-- Tautological lower bound `‖Λ₀ x‖ ≤ supTargetNorm Λ₀ Λ (opNormTuple Λ x)`. -/
theorem le_supTargetNorm_opNormTuple (Λ₀ : X →ₗ[𝕜] Y₀) (Λ : (j : Fin N) → X →ₗ[𝕜] Y j)
    (x : X) : ENNReal.ofReal ‖Λ₀ x‖ ≤ supTargetNorm Λ₀ Λ (opNormTuple Λ x) :=
  le_supTargetNorm_of_le Λ₀ Λ fun _ ↦ le_rfl

/-- Coordinatewise monotonicity of `supTargetNorm`. -/
theorem supTargetNorm_mono (Λ₀ : X →ₗ[𝕜] Y₀) (Λ : (j : Fin N) → X →ₗ[𝕜] Y j)
    {δ₁ δ₂ : Fin N → ℝ} (hδ : ∀ j, δ₁ j ≤ δ₂ j) :
    supTargetNorm Λ₀ Λ δ₁ ≤ supTargetNorm Λ₀ Λ δ₂ :=
  iSup₂_le fun _ hx ↦ le_supTargetNorm_of_le Λ₀ Λ fun j ↦ (hx j).trans (hδ j)

/-- `supTargetNorm` is bounded above by the optimal recovery error on `constraintSet m Λ δ`. -/
theorem supTargetNorm_le_optimalError_constraintSet [NormedSpace ℝ Y₀] {m : ℕ} (hm : m ≤ N)
    (Λ₀ : X →ₗ[𝕜] Y₀) (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) (δ : Fin N → ℝ) :
    supTargetNorm Λ₀ Λ δ ≤
      optimalError Λ₀ (constraintSet m Λ δ) (obsOp hm Λ) (obsDelta hm δ) :=
  iSup_norm_target_le_optimalError_constraintSet hm Λ₀ Λ δ

/-- An inequality $\|\Lambda_0 x\|_{Y_0} \le \kappa(\Lambda x)$ with $\mathbb{R}_{\ge 0}^\infty$-
valued envelope $\kappa$ is exact if it holds for every $x \in X$ and there is no $x_0 \in X$ for
which $\sup_{\|\Lambda_j x\| \le \|\Lambda_j x_0\|} \|\Lambda_0 x\|_{Y_0} < \kappa(\Lambda x_0)$. -/
def IsExactInequality (Λ₀ : X →ₗ[𝕜] Y₀) (Λ : (j : Fin N) → X →ₗ[𝕜] Y j)
    (κ : (Fin N → ℝ) → ℝ≥0∞) : Prop :=
  (∀ x : X, ENNReal.ofReal ‖Λ₀ x‖ ≤ κ (opNormTuple Λ x)) ∧
    ¬∃ x₀ : X, supTargetNorm Λ₀ Λ (opNormTuple Λ x₀) < κ (opNormTuple Λ x₀)

/-- Definitional expansion of `IsExactInequality`. -/
theorem isExactInequality_def (Λ₀ : X →ₗ[𝕜] Y₀) (Λ : (j : Fin N) → X →ₗ[𝕜] Y j)
    (κ : (Fin N → ℝ) → ℝ≥0∞) :
    IsExactInequality Λ₀ Λ κ ↔
      (∀ x : X, ENNReal.ofReal ‖Λ₀ x‖ ≤ κ (opNormTuple Λ x)) ∧
        ¬∃ x₀ : X, supTargetNorm Λ₀ Λ (opNormTuple Λ x₀) < κ (opNormTuple Λ x₀) :=
  Iff.rfl

/-- Real-valued formulation of an exact inequality $\|\Lambda_0 x\|_{Y_0} \le \kappa(\Lambda x)$
for $\kappa : \mathbb{R}^N \to \mathbb{R}$: the bound holds for every $x \in X$ and there is no
$x_0 \in X$ whose extremal target norm is strictly smaller than $\kappa(\Lambda x_0)$. Using
`supTargetNorm` in $\mathbb{R}_{\ge 0}^\infty$ prevents unbounded sets from collapsing to `0` under
totalized real suprema. -/
def IsExactInequalityReal (Λ₀ : X →ₗ[𝕜] Y₀) (Λ : (j : Fin N) → X →ₗ[𝕜] Y j)
    (κ : (Fin N → ℝ) → ℝ) : Prop :=
  (∀ x : X, ‖Λ₀ x‖ ≤ κ (opNormTuple Λ x)) ∧
    ¬∃ x₀ : X, supTargetNorm Λ₀ Λ (opNormTuple Λ x₀) < ENNReal.ofReal (κ (opNormTuple Λ x₀))

/-- Definitional expansion of `IsExactInequalityReal`. -/
theorem isExactInequalityReal_def (Λ₀ : X →ₗ[𝕜] Y₀) (Λ : (j : Fin N) → X →ₗ[𝕜] Y j)
    (κ : (Fin N → ℝ) → ℝ) :
    IsExactInequalityReal Λ₀ Λ κ ↔
      (∀ x : X, ‖Λ₀ x‖ ≤ κ (opNormTuple Λ x)) ∧
        ¬∃ x₀ : X, supTargetNorm Λ₀ Λ (opNormTuple Λ x₀) < ENNReal.ofReal (κ (opNormTuple Λ x₀)) :=
  Iff.rfl

/-- Setting $\kappa(\delta) = \sup_{\|\Lambda_j x\| \le \delta_j} \|\Lambda_0 x\|_{Y_0}$ always
yields an exact inequality for any linear space $X$ and any linear operators
$\Lambda_0, \Lambda_1, \ldots, \Lambda_N$. -/
theorem isExactInequality_supTargetNorm (Λ₀ : X →ₗ[𝕜] Y₀) (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) :
    IsExactInequality Λ₀ Λ (supTargetNorm Λ₀ Λ) := by
  refine ⟨le_supTargetNorm_opNormTuple Λ₀ Λ, ?_⟩
  rintro ⟨x₀, hx₀⟩
  exact lt_irrefl _ hx₀

/-- Whenever a nonnegative real envelope $\kappa$ agrees on all operator norm tuples $\Lambda x$
with `supTargetNorm Λ₀ Λ`, the real inequality $\|\Lambda_0 x\| \le \kappa(\Lambda x)$ is exact. -/
theorem isExactInequalityReal_of_supTargetNorm_eq (Λ₀ : X →ₗ[𝕜] Y₀)
    (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) {κ : (Fin N → ℝ) → ℝ}
    (hκ_nonneg : ∀ x : X, 0 ≤ κ (opNormTuple Λ x))
    (hκ_eq : ∀ x : X, supTargetNorm Λ₀ Λ (opNormTuple Λ x) =
      ENNReal.ofReal (κ (opNormTuple Λ x))) :
    IsExactInequalityReal Λ₀ Λ κ := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · have hle : ENNReal.ofReal ‖Λ₀ x‖ ≤ ENNReal.ofReal (κ (opNormTuple Λ x)) :=
      hκ_eq x ▸ le_supTargetNorm_opNormTuple Λ₀ Λ x
    exact (ENNReal.ofReal_le_ofReal_iff (hκ_nonneg x)).mp hle
  · rintro ⟨x₀, hx₀⟩
    rw [hκ_eq x₀] at hx₀
    exact lt_irrefl _ hx₀

/-- If $\kappa$ satisfies $\|\Lambda_0 x\| \le \kappa(\Lambda x)$ for all $x \in X$ and is
coordinatewise monotone on nonnegative tuples, then `IsExactInequalityReal Λ₀ Λ κ` holds if and
only if $\kappa(\Lambda x) = \sup_{\|\Lambda_j z\| \le \|\Lambda_j x\|} \|\Lambda_0 z\|$ for every
$x \in X$. -/
theorem isExactInequalityReal_iff_supTargetNorm_eq (Λ₀ : X →ₗ[𝕜] Y₀)
    (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) {κ : (Fin N → ℝ) → ℝ}
    (hmono : ∀ ⦃δ₁ δ₂ : Fin N → ℝ⦄, (∀ j, 0 ≤ δ₁ j) → (∀ j, δ₁ j ≤ δ₂ j) → κ δ₁ ≤ κ δ₂) :
    IsExactInequalityReal Λ₀ Λ κ ↔
      (∀ x : X, 0 ≤ κ (opNormTuple Λ x)) ∧
        ∀ x : X, supTargetNorm Λ₀ Λ (opNormTuple Λ x) =
          ENNReal.ofReal (κ (opNormTuple Λ x)) := by
  constructor
  · rintro ⟨hbound, hno⟩
    have hnonneg : ∀ x : X, 0 ≤ κ (opNormTuple Λ x) :=
      fun x ↦ (norm_nonneg _).trans (hbound x)
    refine ⟨hnonneg, fun x₀ ↦ ?_⟩
    apply le_antisymm
    · refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
      exact (hbound x).trans (hmono (opNormTuple_nonneg Λ x) hx)
    · exact not_lt.mp fun hlt ↦ hno ⟨x₀, hlt⟩
  · rintro ⟨hnonneg, heq⟩
    exact isExactInequalityReal_of_supTargetNorm_eq Λ₀ Λ hnonneg heq

/-- Bridge between `supTargetNorm` in $\mathbb{R}_{\ge 0}^\infty$ and the real supremum over the
nonempty admissible subtype `{x : X // ∀ j, ‖Λ j x‖ ≤ δ j}` when $\delta \ge 0$ and the extremal
value is finite. -/
theorem supTargetNorm_eq_ofReal_iSup {δ : Fin N → ℝ} (Λ₀ : X →ₗ[𝕜] Y₀)
    (Λ : (j : Fin N) → X →ₗ[𝕜] Y j) (hδ : ∀ j, 0 ≤ δ j)
    (hfin : supTargetNorm Λ₀ Λ δ ≠ ⊤) :
    supTargetNorm Λ₀ Λ δ =
      ENNReal.ofReal (⨆ x : {x : X // ∀ j, ‖Λ j x‖ ≤ δ j}, ‖Λ₀ x.1‖) := by
  have h0 : ∀ j, ‖Λ j (0 : X)‖ ≤ δ j := fun j ↦ by simpa using hδ j
  have : Nonempty {x : X // ∀ j, ‖Λ j x‖ ≤ δ j} := ⟨⟨0, h0⟩⟩
  have hbdd : BddAbove (Set.range fun x : {x : X // ∀ j, ‖Λ j x‖ ≤ δ j} ↦ ‖Λ₀ x.1‖) := by
    refine ⟨(supTargetNorm Λ₀ Λ δ).toReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx : ENNReal.ofReal ‖Λ₀ x.1‖ ≤ supTargetNorm Λ₀ Λ δ :=
      le_supTargetNorm_of_le Λ₀ Λ x.2
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hx
  apply le_antisymm
  · refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    exact le_ciSup hbdd ⟨x, hx⟩
  · rw [ENNReal.ofReal_le_iff_le_toReal hfin]
    refine ciSup_le fun x ↦ ?_
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (le_supTargetNorm_of_le Λ₀ Λ x.2)

end ExactInequalities

/-! ### Section 1: Multi-Weight Power Products and Full Modulus Range -/

section WeightProducts

/-- Complex multi-weight power product
$\varphi^\alpha(\xi) = \prod_{s=1}^k \varphi_s(\xi)^{\alpha_s}$ on $\mathbb{R}^d$. -/
def weightProd {k d : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin k → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∏ s : Fin k, φ s ξ ^ (α s : ℂ)

/-- Definitional expansion of `weightProd`. -/
theorem weightProd_def {k d : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin k → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    weightProd φ α ξ = ∏ s : Fin k, φ s ξ ^ (α s : ℂ) :=
  rfl

/-- Nonnegative real modulus multi-weight product
$|\varphi(\xi)|^\alpha = \prod_{s=1}^k |\varphi_s(\xi)|^{\alpha_s}$ on $\mathbb{R}^d$. -/
def weightAbsProd {k d : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin k → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ s : Fin k, ‖φ s ξ‖ ^ α s

/-- Definitional expansion of `weightAbsProd`. -/
theorem weightAbsProd_def {k d : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin k → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    weightAbsProd φ α ξ = ∏ s : Fin k, ‖φ s ξ‖ ^ α s :=
  rfl

/-- The complex modulus of `weightProd φ α ξ` equals `weightAbsProd φ α ξ`. -/
@[simp, grind =]
theorem norm_weightProd {k d : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin k → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖weightProd φ α ξ‖ = weightAbsProd φ α ξ := by
  simp [weightProd, weightAbsProd, norm_prod, Complex.norm_cpow_real]

/-- Nonnegativity of `weightAbsProd`. -/
theorem weightAbsProd_nonneg {k d : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin k → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ weightAbsProd φ α ξ :=
  Finset.prod_nonneg fun s _ ↦ Real.rpow_nonneg (norm_nonneg (φ s ξ)) (α s)

/-- Strict positivity of `weightAbsProd` when every weight factor is nonzero at `ξ`. -/
theorem weightAbsProd_pos_of_pos {k d : ℕ} {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ}
    (α : Fin k → ℝ) {ξ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ s, 0 < ‖φ s ξ‖) :
    0 < weightAbsProd φ α ξ :=
  Finset.prod_pos fun s _ ↦ Real.rpow_pos_of_pos (hφ s) (α s)

/-- `weightProd` at zero exponent equals `1`. -/
@[simp]
theorem weightProd_zero {k d : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    weightProd φ 0 ξ = 1 := by
  simp [weightProd]

/-- `weightAbsProd` at zero exponent equals `1`. -/
@[simp]
theorem weightAbsProd_zero {k d : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    weightAbsProd φ 0 ξ = 1 := by
  simp [weightAbsProd]

/-- Multiplicativity of `weightAbsProd` under addition of nonnegative exponent tuples. -/
theorem weightAbsProd_add {k d : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    {α β : Fin k → ℝ} (hα : ∀ s, 0 ≤ α s) (hβ : ∀ s, 0 ≤ β s)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    weightAbsProd φ (α + β) ξ = weightAbsProd φ α ξ * weightAbsProd φ β ξ := by
  simp only [weightAbsProd, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  exact Real.rpow_add_of_nonneg (norm_nonneg _) (hα s) (hβ s)

/-- Real power law `(|\varphi(\xi)|^\alpha)^c = |\varphi(\xi)|^{c \alpha}`. -/
theorem weightAbsProd_rpow {k d : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin k → ℝ) (c : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    weightAbsProd φ α ξ ^ c = weightAbsProd φ (c • α) ξ := by
  rw [weightAbsProd,
    ← Real.finsetProd_rpow Finset.univ (fun s ↦ ‖φ s ξ‖ ^ α s)
      (fun s _ ↦ Real.rpow_nonneg (norm_nonneg _) _) c,
    weightAbsProd]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, Real.rpow_mul (norm_nonneg _)]

/-- Multiplicativity of `weightAbsProd` over finite sums of nonnegative exponent tuples. -/
theorem weightAbsProd_sum {ι : Type*} {k d : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (S : Finset ι) {β : ι → Fin k → ℝ} (hβ : ∀ i ∈ S, ∀ s, 0 ≤ β i s)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    weightAbsProd φ (∑ i ∈ S, β i) ξ = ∏ i ∈ S, weightAbsProd φ (β i) ξ := by
  simp only [weightAbsProd, Finset.sum_apply]
  trans ∏ s : Fin k, ∏ i ∈ S, ‖φ s ξ‖ ^ β i s
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    exact Real.rpow_sum_of_nonneg (norm_nonneg _) fun i hi ↦ hβ i hi s
  · exact Finset.prod_comm

/-- Pointwise weighted AM-GM bound for multi-weight modulus products: for any convex combination
$\alpha^0 = \sum_{j \in S} \theta_j \alpha^j$ of nonnegative exponent tuples,
$|\varphi(\xi)|^{\alpha^0} \le \sum_{j \in S} \theta_j |\varphi(\xi)|^{\alpha^j}$ holds at every
point $\xi \in \mathbb{R}^d$ (including zeros of $\varphi_s$). -/
theorem weightAbsProd_convex_combination_le {ι : Type*} {k d : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ) (S : Finset ι)
    {θ : ι → ℝ} (hθ : ∀ i ∈ S, 0 ≤ θ i) (hsum : ∑ i ∈ S, θ i = 1)
    {α : ι → Fin k → ℝ} (hα : ∀ i ∈ S, ∀ s, 0 ≤ α i s)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    weightAbsProd φ (∑ i ∈ S, θ i • α i) ξ ≤ ∑ i ∈ S, θ i * weightAbsProd φ (α i) ξ := by
  have hnonneg : ∀ i ∈ S, ∀ s, 0 ≤ (θ i • α i) s :=
    fun i hi s ↦ mul_nonneg (hθ i hi) (hα i hi s)
  calc
    weightAbsProd φ (∑ i ∈ S, θ i • α i) ξ
        = ∏ i ∈ S, weightAbsProd φ (θ i • α i) ξ := weightAbsProd_sum φ S hnonneg ξ
    _ = ∏ i ∈ S, weightAbsProd φ (α i) ξ ^ θ i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [weightAbsProd_rpow]
    _ ≤ ∑ i ∈ S, θ i * weightAbsProd φ (α i) ξ :=
        Real.geom_mean_le_arith_mean_weighted S θ (fun i ↦ weightAbsProd φ (α i) ξ) hθ hsum
          fun i _ ↦ weightAbsProd_nonneg φ (α i) ξ

/-- Continuity of `weightAbsProd φ α` on $\mathbb{R}^d$ for continuous $\varphi_s$ and nonnegative
exponents $\alpha_s \ge 0$. -/
theorem continuous_weightAbsProd {k d : ℕ} {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : ∀ s, Continuous (φ s)) {α : Fin k → ℝ} (hα : ∀ s, 0 ≤ α s) :
    Continuous (weightAbsProd φ α) := by
  have hfactor : ∀ s : Fin k, Continuous (fun ξ ↦ ‖φ s ξ‖ ^ α s) :=
    fun s ↦ ((hφ s).norm).rpow_const fun _ ↦ Or.inr (hα s)
  have hprod : ∀ S : Finset (Fin k), Continuous (fun ξ ↦ ∏ s ∈ S, ‖φ s ξ‖ ^ α s) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons s S hs ih =>
      have heq : (fun ξ ↦ ∏ t ∈ Finset.cons s S hs, ‖φ t ξ‖ ^ α t) =
          fun ξ ↦ ‖φ s ξ‖ ^ α s * ∏ t ∈ S, ‖φ t ξ‖ ^ α t := by
        ext ξ
        exact Finset.prod_cons hs
      rw [heq]
      exact (hfactor s).mul ih
  exact hprod Finset.univ

/-- Borel measurability of `weightProd φ α` when each $\varphi_s$ is measurable. -/
theorem measurable_weightProd {k d : ℕ} {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : ∀ s, Measurable (φ s)) (α : Fin k → ℝ) :
    Measurable (weightProd φ α) := by
  unfold weightProd
  refine Finset.measurable_prod _ fun s _ ↦ ?_
  exact (hφ s).pow_const (α s : ℂ)

/-- Almost-everywhere strong measurability of `weightProd φ α` when each $\varphi_s$ is
continuous. -/
theorem aestronglyMeasurable_weightProd {k d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : ∀ s, Continuous (φ s)) (α : Fin k → ℝ) :
    AEStronglyMeasurable (weightProd φ α) μ :=
  (measurable_weightProd (fun s ↦ (hφ s).measurable) α).aestronglyMeasurable

/-- Full positive modulus range hypothesis on $\varphi = (\varphi_1, \ldots, \varphi_k)$: for every
positive tuple $a = (a_1, \ldots, a_k) \in (0, \infty)^k$, there exists $\hat{\xi} \in \mathbb{R}^d$
with $|\varphi_s(\hat{\xi})| = a_s$ for all $s = 1, \ldots, k$. -/
def HasFullModulusRange {k d : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ a : Fin k → ℝ, (∀ s, 0 < a s) → ∃ ξ : EuclideanSpace ℝ (Fin d), ∀ s, ‖φ s ξ‖ = a s

/-- Definitional expansion of `HasFullModulusRange`. -/
theorem hasFullModulusRange_def {k d : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ) :
    HasFullModulusRange φ ↔
      ∀ a : Fin k → ℝ, (∀ s, 0 < a s) → ∃ ξ : EuclideanSpace ℝ (Fin d), ∀ s, ‖φ s ξ‖ = a s :=
  Iff.rfl

/-- Equivalence characterization of `HasFullModulusRange`. -/
@[simp, grind =]
theorem hasFullModulusRange_iff {k d : ℕ} {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} :
    HasFullModulusRange φ ↔
      ∀ a : Fin k → ℝ, (∀ s, 0 < a s) → ∃ ξ : EuclideanSpace ℝ (Fin d), ∀ s, ‖φ s ξ‖ = a s :=
  Iff.rfl

/-- Realization of exponential modulus profiles $|\varphi_s(\hat{\xi})| = e^{-\eta_s}$ from
`HasFullModulusRange`. -/
theorem exists_eq_exp_neg_of_hasFullModulusRange {k d : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : HasFullModulusRange φ)
    (η : Fin k → ℝ) :
    ∃ ξ : EuclideanSpace ℝ (Fin d), ∀ s, ‖φ s ξ‖ = Real.exp (-η s) :=
  hφ (fun s ↦ Real.exp (-η s)) fun _ ↦ Real.exp_pos _

end WeightProducts

/-! ### Section 1: Weighted $L_p(\mathbb{R}^d)$ Domain, Operators, and Recovery Methods -/

section WeightedLpSpaces

/-- Ambient space $L_p(\mathbb{R}^d)$ of complex-valued $p$-integrable equivalence classes with
respect to Lebesgue measure on $\mathbb{R}^d$. -/
abbrev LpRd (p : ℝ≥0∞) (d : ℕ) : Type :=
  Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- The weighted domain
$\mathcal{W}_p^{\mathcal{A}}(\mathbb{R}^d) = \{x \in L_p(\mathbb{R}^d) : \varphi^{\alpha^j} x \in
L_p(\mathbb{R}^d),\ j = 1, \ldots, N\}$, realized as a $\mathbb{C}$-linear subspace of
$L_p(\mathbb{R}^d)$. -/
def WeightedDomain (p : ℝ≥0∞) {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) : Submodule ℂ (LpRd p d) where
  carrier := {x : LpRd p d |
    ∀ j : Fin N, MemLp (fun ξ ↦ weightProd φ (α j) ξ * x ξ) p volume}
  zero_mem' j := by
    refine (MemLp.zero (p := p) (μ := volume)).ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))] with ξ hξ
    rw [Pi.zero_apply, hξ, Pi.zero_apply, mul_zero]
  add_mem' {x y} hx hy j := by
    refine ((hx j).add (hy j)).ae_eq ?_
    filter_upwards [Lp.coeFn_add x y] with ξ hξ
    change weightProd φ (α j) ξ * x ξ + weightProd φ (α j) ξ * y ξ =
      weightProd φ (α j) ξ * (x + y : LpRd p d) ξ
    rw [hξ, Pi.add_apply, mul_add]
  smul_mem' c x hx j := by
    refine ((hx j).const_smul c).ae_eq ?_
    filter_upwards [Lp.coeFn_smul c x] with ξ hξ
    change c * (weightProd φ (α j) ξ * x ξ) = weightProd φ (α j) ξ * (c • x : LpRd p d) ξ
    rw [hξ, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Membership characterization for `WeightedDomain`. -/
@[simp, grind =]
theorem mem_weightedDomain_iff {p : ℝ≥0∞} {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} {α : Fin N → Fin k → ℝ} {x : LpRd p d} :
    x ∈ WeightedDomain p φ α ↔
      ∀ j : Fin N, MemLp (fun ξ ↦ weightProd φ (α j) ξ * x ξ) p volume :=
  Iff.rfl

/-- Whenever $\alpha^0 \in \mathrm{co}\{\alpha^1, \ldots, \alpha^N\}$ and the weight functions
$\varphi_s$ are continuous with nonnegative exponent tuples $\alpha^j \in \mathbb{R}_+^k$, every
$x \in \mathcal{W}_p^{\mathcal{A}}(\mathbb{R}^d)$ automatically satisfies
$\varphi^{\alpha^0} x \in L_p(\mathbb{R}^d)$. -/
theorem memLp_weightProd_of_mem_convexHull {p : ℝ≥0∞} {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ s, Continuous (φ s))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (x : WeightedDomain p φ α) :
    MemLp (fun ξ ↦ weightProd φ α₀ ξ * (x : LpRd p d) ξ) p volume := by
  rw [convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq] at hα₀
  obtain ⟨S, θ, hθ, hsum, hcomb⟩ := hα₀
  rw [Finset.affineCombination_eq_linear_combination S α θ hsum] at hcomb
  have hdom : MemLp (fun ξ ↦ ∑ j ∈ S, θ j * ‖weightProd φ (α j) ξ * (x : LpRd p d) ξ‖)
      p volume := by
    refine memLp_finsetSum S fun j _ ↦ ?_
    exact (x.2 j).norm.const_mul (θ j)
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ weightProd φ α₀ ξ * (x : LpRd p d) ξ) volume :=
    (aestronglyMeasurable_weightProd hφ α₀).mul (Lp.aestronglyMeasurable (x : LpRd p d))
  refine hdom.of_le_mul (c := 1) hmeas (Eventually.of_forall fun ξ ↦ ?_)
  rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun j hj ↦
    mul_nonneg (hθ j hj) (norm_nonneg _))]
  calc
    ‖weightProd φ α₀ ξ * (x : LpRd p d) ξ‖
        = weightAbsProd φ α₀ ξ * ‖(x : LpRd p d) ξ‖ := by
          rw [norm_mul, norm_weightProd]
    _ = weightAbsProd φ (∑ j ∈ S, θ j • α j) ξ * ‖(x : LpRd p d) ξ‖ := by rw [hcomb]
    _ ≤ (∑ j ∈ S, θ j * weightAbsProd φ (α j) ξ) * ‖(x : LpRd p d) ξ‖ := by
          gcongr
          exact weightAbsProd_convex_combination_le φ S hθ hsum (fun j _ s ↦ hα j s) ξ
    _ = ∑ j ∈ S, θ j * ‖weightProd φ (α j) ξ * (x : LpRd p d) ξ‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_weightProd, mul_assoc]

/-- The $j$-th weighted multiplier operator
$\Lambda_j : \mathcal{W}_p^{\mathcal{A}}(\mathbb{R}^d) \to L_p(\mathbb{R}^d)$ sending $x$ to
$\varphi^{\alpha^j} x$ for $j \in \{1, \ldots, N\}$. -/
def weightOp (p : ℝ≥0∞) {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (j : Fin N) : WeightedDomain p φ α →ₗ[ℂ] LpRd p d where
  toFun x := (x.2 j).toLp (fun ξ ↦ weightProd φ (α j) ξ * (x : LpRd p d) ξ)
  map_add' x y := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add (x : LpRd p d) (y : LpRd p d)] with ξ hξ
    change weightProd φ (α j) ξ * ((x : LpRd p d) + (y : LpRd p d)) ξ =
      weightProd φ (α j) ξ * (x : LpRd p d) ξ + weightProd φ (α j) ξ * (y : LpRd p d) ξ
    rw [hξ, Pi.add_apply, mul_add]
  map_smul' c x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c (x : LpRd p d)] with ξ hξ
    change weightProd φ (α j) ξ * (c • (x : LpRd p d)) ξ =
      c * (weightProd φ (α j) ξ * (x : LpRd p d) ξ)
    rw [hξ, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Almost-everywhere pointwise formula for `weightOp p φ α j x`. -/
theorem coeFn_weightOp (p : ℝ≥0∞) {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (j : Fin N) (x : WeightedDomain p φ α) :
    (weightOp p φ α j x : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ weightProd φ (α j) ξ * (x : LpRd p d) ξ :=
  MemLp.coeFn_toLp (x.2 j)

/-- Target weighted multiplier operator
$\Lambda_0 : \mathcal{W}_p^{\mathcal{A}}(\mathbb{R}^d) \to L_p(\mathbb{R}^d)$ sending $x$ to
$\varphi^{\alpha^0} x$ when $\alpha^0 \in \mathrm{co}\{\alpha^1, \ldots, \alpha^N\}$. -/
def weightTargetOp (p : ℝ≥0∞) {k d N : ℕ} {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : ∀ s, Continuous (φ s)) {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    WeightedDomain p φ α →ₗ[ℂ] LpRd p d where
  toFun x := (memLp_weightProd_of_mem_convexHull hφ hα hα₀ x).toLp
    (fun ξ ↦ weightProd φ α₀ ξ * (x : LpRd p d) ξ)
  map_add' x y := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add (x : LpRd p d) (y : LpRd p d)] with ξ hξ
    change weightProd φ α₀ ξ * ((x : LpRd p d) + (y : LpRd p d)) ξ =
      weightProd φ α₀ ξ * (x : LpRd p d) ξ + weightProd φ α₀ ξ * (y : LpRd p d) ξ
    rw [hξ, Pi.add_apply, mul_add]
  map_smul' c x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c (x : LpRd p d)] with ξ hξ
    change weightProd φ α₀ ξ * (c • (x : LpRd p d)) ξ =
      c * (weightProd φ α₀ ξ * (x : LpRd p d) ξ)
    rw [hξ, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Almost-everywhere pointwise formula for `weightTargetOp`. -/
theorem coeFn_weightTargetOp (p : ℝ≥0∞) {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ s, Continuous (φ s))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (x : WeightedDomain p φ α) :
    (weightTargetOp p hφ hα hα₀ x : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ weightProd φ α₀ ξ * (x : LpRd p d) ξ :=
  MemLp.coeFn_toLp (memLp_weightProd_of_mem_convexHull hφ hα hα₀ x)

/-- The constrained class
$W_p^{\mathcal{A}}(\mathbb{R}^d, \bar{\delta}) = \{x \in \mathcal{W}_p^{\mathcal{A}}(\mathbb{R}^d) :
\|\Lambda_j x\|_{L_p(\mathbb{R}^d)} \le \delta_j,\ j = m + 1, \ldots, N\}$
for $1 \le p \le \infty$. -/
def WeightedClass (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (m : ℕ) (δ : Fin N → ℝ) : Set (WeightedDomain p φ α) :=
  constraintSet m (weightOp p φ α) δ

/-- Definitional expansion of `WeightedClass`. -/
theorem weightedClass_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (m : ℕ) (δ : Fin N → ℝ) :
    WeightedClass p φ α m δ = constraintSet m (weightOp p φ α) δ :=
  rfl

/-- Membership characterization for `WeightedClass`. -/
@[simp, grind =]
theorem mem_weightedClass_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} {α : Fin N → Fin k → ℝ}
    {m : ℕ} {δ : Fin N → ℝ} {x : WeightedDomain p φ α} :
    x ∈ WeightedClass p φ α m δ ↔ ∀ j : Fin N, m ≤ j.1 → ‖weightOp p φ α j x‖ ≤ δ j :=
  Iff.rfl

/-- When $m = N$, `WeightedClass p φ α N δ` is the entire domain `Set.univ`. -/
@[simp]
theorem weightedClass_self (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) :
    WeightedClass p φ α N δ = Set.univ :=
  constraintSet_self (weightOp p φ α) δ

/-- Linear multiplier recovery method $\Phi(y)(\xi) = \sum_{i \in M} a_i(\xi) y_i(\xi)$ on
$(L_p(\mathbb{R}^d))^m \to L_p(\mathbb{R}^d)$ induced by essentially bounded measurable multiplier
weights $a_i \in L_\infty(\mathbb{R}^d)$ for $i \in M$. When $M = \emptyset$, this is the zero
recovery method. -/
def linearWeightMethod (p : ℝ≥0∞) {d m : ℕ} (M : Finset (Fin m))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i ∈ M, MemLp (a i) ∞ volume) :
    (Fin m → LpRd p d) → LpRd p d :=
  fun y ↦ ∑ i ∈ M.attach,
    ((ha i.1 i.2).mul (r := p) (Lp.memLp (y i.1))).toLp (fun ξ ↦ a i.1 ξ * y i.1 ξ)

/-- For $M = \emptyset$, `linearWeightMethod` reduces to the zero recovery method. -/
@[simp]
theorem linearWeightMethod_empty (p : ℝ≥0∞) {d m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i ∈ (∅ : Finset (Fin m)), MemLp (a i) ∞ volume) :
    linearWeightMethod p ∅ a ha = 0 := by
  ext y : 1
  simp [linearWeightMethod]

/-- `linearWeightMethod` maps the zero observation tuple `0` to `0`. -/
theorem linearWeightMethod_zero_apply (p : ℝ≥0∞) {d m : ℕ} (M : Finset (Fin m))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i ∈ M, MemLp (a i) ∞ volume) :
    linearWeightMethod p M a ha 0 = 0 := by
  unfold linearWeightMethod
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  ext1
  have hmem : MemLp (fun ξ ↦ a i.1 ξ * ((0 : Fin m → LpRd p d) i.1) ξ) p volume :=
    (ha i.1 i.2).mul (r := p) (Lp.memLp ((0 : Fin m → LpRd p d) i.1))
  filter_upwards [MemLp.coeFn_toLp hmem,
    Lp.coeFn_zero ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))] with ξ h1 h0
  rw [h1]
  change a i.1 ξ * (0 : LpRd p d) ξ = (0 : LpRd p d) ξ
  rw [h0, Pi.zero_apply, mul_zero]

/-- Almost-everywhere pointwise formula for `linearWeightMethod p M a ha y`. -/
theorem coeFn_linearWeightMethod (p : ℝ≥0∞) {d m : ℕ} (M : Finset (Fin m))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i ∈ M, MemLp (a i) ∞ volume) (y : Fin m → LpRd p d) :
    (linearWeightMethod p M a ha y : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ∑ i ∈ M, a i ξ * y i ξ := by
  unfold linearWeightMethod
  have hsum := Lp.coeFn_fun_finsetSum M.attach
    (fun i : {i // i ∈ M} ↦
      ((ha i.1 i.2).mul (r := p) (Lp.memLp (y i.1))).toLp (fun ξ ↦ a i.1 ξ * y i.1 ξ))
  have hall : ∀ᵐ ξ ∂volume, ∀ i : {i // i ∈ M},
      (((ha i.1 i.2).mul (r := p) (Lp.memLp (y i.1))).toLp
        (fun ζ ↦ a i.1 ζ * y i.1 ζ)) ξ = a i.1 ξ * y i.1 ξ :=
    eventually_all.mpr fun i ↦
      MemLp.coeFn_toLp ((ha i.1 i.2).mul (r := p) (Lp.memLp (y i.1)))
  filter_upwards [hsum, hall] with ξ hξ hallξ
  rw [hξ]
  calc
    ∑ i ∈ M.attach,
        (((ha i.1 i.2).mul (r := p) (Lp.memLp (y i.1))).toLp
          (fun ζ ↦ a i.1 ζ * y i.1 ζ)) ξ
        = ∑ i ∈ M.attach, a i.1 ξ * y i.1 ξ :=
          Finset.sum_congr rfl fun i _ ↦ hallξ i
    _ = ∑ i ∈ M, a i ξ * y i ξ := Finset.sum_attach M fun i ↦ a i ξ * y i ξ

end WeightedLpSpaces

end Papers.arxiv_2504_09139
