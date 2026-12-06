module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxin Xiong, Xi Gao, Linxin Yang, Jiang
   Xue, Xiaodong Luo, Akang Wang, "Solving Quadratic Programs via Deep Unrolled Douglas-Rachford
   Splitting", arXiv:2508.11869v1, https://arxiv.org/abs/2508.11869. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11869.ConicQP
public import Mathlib.Data.Matrix.Block

/-!
# Bounded Quadratic Programs (`eq:qp`) and Factor Portfolio Optimization

Formalization of Section 5 (Equation (`eq:qp`) and the Markowitz-type factor portfolio optimization
problem) of Xiong et al., *Solving Quadratic Programs via Deep Unrolled Douglas-Rachford Splitting*
(`arXiv:2508.11869v1`):

1. **Bounded QPs (`eq:qp`, `main.tex:446-456`)**: transformation of equality, inequality, and box
   constraints into standard conic QP form (`eq:qcp`) over `ProperCone.nonnegOrthant`.
2. **Factor portfolio optimization (`main.tex:430-443`)**: objective, feasibility, block Hessian
   positive semidefiniteness (`D.PosSemidef`, including nonnegative diagonal `D`), and exact
   reductions to (`eq:qp`) and (`eq:qcp`).

## Main declarations

- `Papers.arxiv_2508_11869.IsBoundedQPFeasible`, `IsBoundedQPPrimalOpt`,
  `boundedQPConstraintMatrix`, `boundedQPRhs`, `boundedQPFeasible_iff_conicQPFeasible`,
  `boundedQPConicDim`, `boundedQPRowEquiv`, `boundedQPConicMatrix`, `boundedQPConicRhs`,
  `boundedQPFeasible_iff_isConicQPFeasible`, `boundedQPPrimalOpt_iff_isConicQPPrimalOpt`.
- `Papers.arxiv_2508_11869.portfolioObjective`, `portfolioObjective_eq`,
  `IsPortfolioFeasible`, `IsPortfolioPrimalOpt`, `portfolioHessian`, `portfolioLinearCost`,
  `portfolioJointVec`, `portfolioLeft`, `portfolioRight`, `portfolioObjective_eq_qpObjective`,
  `posSemidef_portfolioHessian`, `posSemidef_portfolioHessian_diagonal`, `portfolioEqMatrix`,
  `portfolioEqRhs`, `portfolioLowerBound`, `portfolioUpperBound`,
  `isPortfolioFeasible_iff_boundedQPFeasible`, `isPortfolioPrimalOpt_iff_boundedQPPrimalOpt`,
  `isPortfolioPrimalOpt_iff_isConicQPPrimalOpt`.

## Source correspondence

- `main.tex`, Section 5 (`eq:qp`, lines 430–456).
-/

public section

open Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2508_11869

private lemma euclidean_inner_eq_dotProduct {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) : ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma toEuclideanLin_apply_coord {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (i : κ) :
    (Matrix.toEuclideanLin M x) i = ∑ j, M i j * x j := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_ofLp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanLin M x).ofLp = M *ᵥ x.ofLp := rfl

/-! ### Bounded QP (`eq:qp`, `main.tex:446-456`) -/

section BoundedQP

/-- Feasibility for the bounded QP (`eq:qp`, `main.tex:446-456`):
$A x = b$, $G x \le h$, and $l \le x \le u$. -/
@[expose, nolint defsWithUnderscore]
def IsBoundedQPFeasible {n m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m₁)) (G : Matrix (Fin m₂) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin m₂)) (l u x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Matrix.toEuclideanLin A x = b ∧
    (∀ j, (Matrix.toEuclideanLin G x) j ≤ h j) ∧
    (∀ i, l i ≤ x i ∧ x i ≤ u i)

theorem isBoundedQPFeasible_iff {n m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m₁)) (G : Matrix (Fin m₂) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin m₂)) (l u x : EuclideanSpace ℝ (Fin n)) :
    IsBoundedQPFeasible A b G h l u x ↔
      Matrix.toEuclideanLin A x = b ∧
        (∀ j, (Matrix.toEuclideanLin G x) j ≤ h j) ∧
        (∀ i, l i ≤ x i ∧ x i ≤ u i) := Iff.rfl

/-- Global primal optimality for the bounded QP (`eq:qp`). -/
@[expose, nolint defsWithUnderscore]
def IsBoundedQPPrimalOpt {n m₁ m₂ : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m₁) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m₁)) (G : Matrix (Fin m₂) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin m₂)) (l u x : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsBoundedQPFeasible A b G h l u x ∧
    ∀ x', IsBoundedQPFeasible A b G h l u x' → qpObjective P c x ≤ qpObjective P c x'

theorem isBoundedQPPrimalOpt_iff {n m₁ m₂ : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m₁) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m₁)) (G : Matrix (Fin m₂) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin m₂)) (l u x : EuclideanSpace ℝ (Fin n)) :
    IsBoundedQPPrimalOpt P c A b G h l u x ↔
      IsBoundedQPFeasible A b G h l u x ∧
        ∀ x', IsBoundedQPFeasible A b G h l u x' → qpObjective P c x ≤ qpObjective P c x' :=
  Iff.rfl

/-- Stacked constraint matrix transforming (`eq:qp`) into (`eq:qcp`) (`main.tex:456`):
rows correspond to $A x \le b$, $-A x \le -b$, $G x \le h$, $I x \le u$, and $-I x \le -l$. -/
@[expose, nolint defsWithUnderscore]
def boundedQPConstraintMatrix {n m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (G : Matrix (Fin m₂) (Fin n) ℝ) :
    Matrix (((Fin m₁ ⊕ Fin m₁) ⊕ Fin m₂) ⊕ (Fin n ⊕ Fin n)) (Fin n) ℝ :=
  Matrix.of fun r i ↦
    match r with
    | Sum.inl (Sum.inl (Sum.inl j)) => A j i
    | Sum.inl (Sum.inl (Sum.inr j)) => -A j i
    | Sum.inl (Sum.inr k) => G k i
    | Sum.inr (Sum.inl i') => (1 : Matrix (Fin n) (Fin n) ℝ) i' i
    | Sum.inr (Sum.inr i') => -(1 : Matrix (Fin n) (Fin n) ℝ) i' i

/-- Stacked right-hand side transforming (`eq:qp`) into (`eq:qcp`) (`main.tex:456`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def boundedQPRhs {n m₁ m₂ : ℕ} (b : EuclideanSpace ℝ (Fin m₁))
    (h : EuclideanSpace ℝ (Fin m₂)) (l u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (((Fin m₁ ⊕ Fin m₁) ⊕ Fin m₂) ⊕ (Fin n ⊕ Fin n)) :=
  WithLp.toLp 2 fun r ↦
    match r with
    | Sum.inl (Sum.inl (Sum.inl j)) => b j
    | Sum.inl (Sum.inl (Sum.inr j)) => -b j
    | Sum.inl (Sum.inr k) => h k
    | Sum.inr (Sum.inl i) => u i
    | Sum.inr (Sum.inr i) => -l i

/-- Equivalence of feasibility between (`eq:qp`) and its stacked constraint form
(`main.tex:456`). -/
theorem boundedQPFeasible_iff_conicQPFeasible {n m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m₁))
    (G : Matrix (Fin m₂) (Fin n) ℝ) (h : EuclideanSpace ℝ (Fin m₂))
    (l u x : EuclideanSpace ℝ (Fin n)) :
    IsBoundedQPFeasible A b G h l u x ↔
      ∃ s : EuclideanSpace ℝ (((Fin m₁ ⊕ Fin m₁) ⊕ Fin m₂) ⊕ (Fin n ⊕ Fin n)),
        Matrix.toEuclideanLin (boundedQPConstraintMatrix A G) x + s =
          boundedQPRhs b h l u ∧ ∀ r, 0 ≤ s r := by
  constructor
  · rintro ⟨hA, hG, hlu⟩
    refine ⟨boundedQPRhs b h l u -
      Matrix.toEuclideanLin (boundedQPConstraintMatrix A G) x, add_sub_cancel _ _, fun r ↦ ?_⟩
    simp only [PiLp.sub_apply, sub_nonneg, toEuclideanLin_apply_coord, boundedQPConstraintMatrix,
      boundedQPRhs, Matrix.of_apply]
    rcases r with ((j | j) | k) | (i | i)
    · have hj := congrArg (fun v : EuclideanSpace ℝ (Fin m₁) ↦ v j) hA
      simp only [toEuclideanLin_apply_coord] at hj
      exact le_of_eq hj
    · have hj := congrArg (fun v : EuclideanSpace ℝ (Fin m₁) ↦ v j) hA
      simp only [toEuclideanLin_apply_coord] at hj
      simp only [neg_mul, Finset.sum_neg_distrib]
      linarith
    · simpa [toEuclideanLin_apply_coord] using hG k
    · simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, (hlu i).2]
    · simp only [Matrix.one_apply, neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_le_neg_iff, (hlu i).1]
  · rintro ⟨s, heq, hs⟩
    refine ⟨?_, ?_, ?_⟩
    · ext j
      have h1 := congrArg (fun v ↦ v (Sum.inl (Sum.inl (Sum.inl j)))) heq
      have h2 := congrArg (fun v ↦ v (Sum.inl (Sum.inl (Sum.inr j)))) heq
      have hs1 : 0 ≤ s (Sum.inl (Sum.inl (Sum.inl j))) := hs _
      have hs2 : 0 ≤ s (Sum.inl (Sum.inl (Sum.inr j))) := hs _
      simp only [PiLp.add_apply, toEuclideanLin_apply_coord, boundedQPConstraintMatrix,
        boundedQPRhs, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib] at h1 h2 ⊢
      linarith
    · intro k
      have hk := congrArg (fun v ↦ v (Sum.inl (Sum.inr k))) heq
      have hsk : 0 ≤ s (Sum.inl (Sum.inr k)) := hs _
      simp only [PiLp.add_apply, toEuclideanLin_apply_coord, boundedQPConstraintMatrix,
        boundedQPRhs, Matrix.of_apply] at hk ⊢
      linarith
    · intro i
      have hi1 := congrArg (fun v ↦ v (Sum.inr (Sum.inl i))) heq
      have hi2 := congrArg (fun v ↦ v (Sum.inr (Sum.inr i))) heq
      have hs1 : 0 ≤ s (Sum.inr (Sum.inl i)) := hs _
      have hs2 : 0 ≤ s (Sum.inr (Sum.inr i)) := hs _
      simp only [PiLp.add_apply, toEuclideanLin_apply_coord, boundedQPConstraintMatrix,
        boundedQPRhs, Matrix.of_apply, Matrix.one_apply, neg_mul, Finset.sum_neg_distrib,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi1 hi2
      exact ⟨by linarith, by linarith⟩

/-- Total constraint row count $2 m_1 + m_2 + 2 n$ of the conic QP reformulation of (`eq:qp`). -/
@[nolint defsWithUnderscore]
abbrev boundedQPConicDim (n m₁ m₂ : ℕ) : ℕ := ((m₁ + m₁) + m₂) + (n + n)

/-- Canonical reindexing equivalence from stacked constraint rows of (`eq:qp`) to
`Fin (boundedQPConicDim n m₁ m₂)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def boundedQPRowEquiv (n m₁ m₂ : ℕ) :
    (((Fin m₁ ⊕ Fin m₁) ⊕ Fin m₂) ⊕ (Fin n ⊕ Fin n)) ≃ Fin (boundedQPConicDim n m₁ m₂) :=
  Fintype.equivFinOfCardEq (by simp [boundedQPConicDim])

/-- Reindexed constraint matrix of (`eq:qp`) as a standard conic QP matrix over
`Fin (boundedQPConicDim n m₁ m₂)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def boundedQPConicMatrix {n m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (G : Matrix (Fin m₂) (Fin n) ℝ) : Matrix (Fin (boundedQPConicDim n m₁ m₂)) (Fin n) ℝ :=
  (boundedQPConstraintMatrix A G).submatrix (boundedQPRowEquiv n m₁ m₂).symm id

/-- Reindexed right-hand side of (`eq:qp`) as a standard conic QP RHS vector over
`Fin (boundedQPConicDim n m₁ m₂)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def boundedQPConicRhs {n m₁ m₂ : ℕ} (b : EuclideanSpace ℝ (Fin m₁))
    (h : EuclideanSpace ℝ (Fin m₂)) (l u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (boundedQPConicDim n m₁ m₂)) :=
  WithLp.toLp 2 (fun r ↦ boundedQPRhs b h l u ((boundedQPRowEquiv n m₁ m₂).symm r))

/-- Exact feasibility equivalence between (`eq:qp`) and standard conic QP (`eq:qcp`) over
`ProperCone.nonnegOrthant`. -/
theorem boundedQPFeasible_iff_isConicQPFeasible {n m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m₁))
    (G : Matrix (Fin m₂) (Fin n) ℝ) (h : EuclideanSpace ℝ (Fin m₂))
    (l u x : EuclideanSpace ℝ (Fin n)) :
    IsBoundedQPFeasible A b G h l u x ↔
      ∃ s : EuclideanSpace ℝ (Fin (boundedQPConicDim n m₁ m₂)),
        IsConicQPFeasible (boundedQPConicMatrix A G) (boundedQPConicRhs b h l u) x s := by
  rw [boundedQPFeasible_iff_conicQPFeasible]
  let e := boundedQPRowEquiv n m₁ m₂
  constructor
  · rintro ⟨s, heq, hs⟩
    refine ⟨WithLp.toLp 2 (fun r ↦ s (e.symm r)), ?_, ProperCone.mem_nonnegOrthant_iff.mpr ?_⟩
    · ext r
      have hr := congrArg (fun v ↦ v (e.symm r)) heq
      simpa [toEuclideanLin_apply_coord, boundedQPConicMatrix, boundedQPConicRhs, e] using hr
    · intro r; exact hs (e.symm r)
  · rintro ⟨s, heq, hs⟩
    have hs' := ProperCone.mem_nonnegOrthant_iff.mp hs
    refine ⟨WithLp.toLp 2 (fun r ↦ s (e r)), ?_, fun r ↦ hs' (e r)⟩
    ext r
    have hr := congrArg (fun v ↦ v (e r)) heq
    simpa [toEuclideanLin_apply_coord, boundedQPConicMatrix, boundedQPConicRhs, e] using hr

/-- Exact global primal optimality equivalence between bounded QP (`eq:qp`) and its standard
conic QP reformulation (`eq:qcp`) (`main.tex:456`). -/
theorem boundedQPPrimalOpt_iff_isConicQPPrimalOpt {n m₁ m₂ : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m₁) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m₁))
    (G : Matrix (Fin m₂) (Fin n) ℝ) (h : EuclideanSpace ℝ (Fin m₂))
    (l u x : EuclideanSpace ℝ (Fin n)) :
    IsBoundedQPPrimalOpt P c A b G h l u x ↔
      ∃ s : EuclideanSpace ℝ (Fin (boundedQPConicDim n m₁ m₂)),
        IsConicQPPrimalOpt P c (boundedQPConicMatrix A G) (boundedQPConicRhs b h l u) x s := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨s, hs⟩ := (boundedQPFeasible_iff_isConicQPFeasible A b G h l u x).mp hfeas
    exact ⟨s, hs, fun x' s' hs' ↦
      hmin x' ((boundedQPFeasible_iff_isConicQPFeasible A b G h l u x').mpr ⟨s', hs'⟩)⟩
  · rintro ⟨s, hfeas, hmin⟩
    refine ⟨(boundedQPFeasible_iff_isConicQPFeasible A b G h l u x).mpr ⟨s, hfeas⟩,
      fun x' hx' ↦ ?_⟩
    obtain ⟨s', hs'⟩ := (boundedQPFeasible_iff_isConicQPFeasible A b G h l u x').mp hx'
    exact hmin x' s' hs'

end BoundedQP

/-! ### Factor Portfolio Optimization (`main.tex:430-443`) -/

section PortfolioOptimization

/-- Portfolio optimization objective $x^\top D x + y^\top y - \gamma^{-1} \mu^\top x$
with risk aversion $\gamma > 0$ (`main.tex:433, 440`). -/
@[expose, nolint defsWithUnderscore] noncomputable def portfolioObjective {n k : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ⟪x, Matrix.toEuclideanLin D x⟫_ℝ + ⟪y, y⟫_ℝ -
    (((Units.mk0 γ hγ.ne')⁻¹ : ℝˣ) : ℝ) * ⟪μ, x⟫_ℝ

/-- Evaluation formula for `portfolioObjective`. -/
theorem portfolioObjective_eq {n k : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin k)) :
    portfolioObjective D μ γ hγ x y =
      ⟪x, Matrix.toEuclideanLin D x⟫_ℝ + ⟪y, y⟫_ℝ - γ⁻¹ * ⟪μ, x⟫_ℝ := by
  simp [portfolioObjective]

/-- Feasibility predicate for the factor portfolio optimization problem (`main.tex:434-436`):
$y = F^\top x$, $\mathbf{1}^\top x = 1$, and $x \ge 0$. -/
@[expose, nolint defsWithUnderscore]
def IsPortfolioFeasible {n k : ℕ} (F : Matrix (Fin n) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin k)) : Prop :=
  y = Matrix.toEuclideanLin Fᵀ x ∧ (∑ i : Fin n, x i) = 1 ∧ ∀ i, 0 ≤ x i

theorem isPortfolioFeasible_iff {n k : ℕ} (F : Matrix (Fin n) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin k)) :
    IsPortfolioFeasible F x y ↔
      y = Matrix.toEuclideanLin Fᵀ x ∧ (∑ i : Fin n, x i) = 1 ∧ ∀ i, 0 ≤ x i := Iff.rfl

/-- Global primal optimality predicate for the factor portfolio optimization problem
(`main.tex:431-440`). -/
@[expose, nolint defsWithUnderscore]
def IsPortfolioPrimalOpt {n k : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (hγ : 0 < γ) (F : Matrix (Fin n) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin k)) : Prop :=
  IsPortfolioFeasible F x y ∧
    ∀ x' y', IsPortfolioFeasible F x' y' →
      portfolioObjective D μ γ hγ x y ≤ portfolioObjective D μ γ hγ x' y'

theorem isPortfolioPrimalOpt_iff {n k : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (hγ : 0 < γ) (F : Matrix (Fin n) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin k)) :
    IsPortfolioPrimalOpt D μ γ hγ F x y ↔
      IsPortfolioFeasible F x y ∧
        ∀ x' y', IsPortfolioFeasible F x' y' →
          portfolioObjective D μ γ hγ x y ≤ portfolioObjective D μ γ hγ x' y' := Iff.rfl

/-- Block Hessian $\begin{bmatrix} 2D & 0 \\ 0 & 2I_k \end{bmatrix}$ on $\mathbb{R}^{n+k}$
for the quadratic reformulation of the factor portfolio optimization problem (`main.tex:433`). -/
@[expose, nolint defsWithUnderscore]
def portfolioHessian {n k : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + k)) (Fin (n + k)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks ((2 : ℝ) • D) 0 0 ((2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)))

/-- Linear cost vector $\begin{bmatrix} -\gamma^{-1} \mu \\ 0 \end{bmatrix}$ on $\mathbb{R}^{n+k}$
for the factor portfolio optimization problem (`main.tex:433, 440`). -/
@[expose, nolint defsWithUnderscore] noncomputable def portfolioLinearCost {n k : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (hγ : 0 < γ) : EuclideanSpace ℝ (Fin (n + k)) :=
  WithLp.toLp 2 (fun idx ↦ kktJoin ((-(((Units.mk0 γ hγ.ne')⁻¹ : ℝˣ) : ℝ)) • μ)
    (0 : EuclideanSpace ℝ (Fin k)) (finSumFinEquiv.symm idx))

/-- Assemble portfolio vector $(x, y) \in \mathbb{R}^n \times \mathbb{R}^k$ into
$\mathbb{R}^{n+k}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def portfolioJointVec {n k : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin (n + k)) :=
  WithLp.toLp 2 (fun idx ↦ kktJoin x y (finSumFinEquiv.symm idx))

/-- Extract the portfolio weight vector $x \in \mathbb{R}^n$ from $(x, y) \in \mathbb{R}^{n+k}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def portfolioLeft {n k : ℕ} (z : EuclideanSpace ℝ (Fin (n + k))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ z (finSumFinEquiv (Sum.inl i)))

/-- Extract the factor vector $y \in \mathbb{R}^k$ from $(x, y) \in \mathbb{R}^{n+k}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def portfolioRight {n k : ℕ} (z : EuclideanSpace ℝ (Fin (n + k))) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ z (finSumFinEquiv (Sum.inr j)))

@[simp] theorem portfolioLeft_portfolioJointVec {n k : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin k)) :
    portfolioLeft (portfolioJointVec x y) = x := by
  ext i; simp [portfolioLeft, portfolioJointVec]

@[simp] theorem portfolioRight_portfolioJointVec {n k : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin k)) :
    portfolioRight (portfolioJointVec x y) = y := by
  ext j; simp [portfolioRight, portfolioJointVec]

@[simp] theorem portfolioJointVec_portfolioLeft_portfolioRight {n k : ℕ}
    (z : EuclideanSpace ℝ (Fin (n + k))) :
    portfolioJointVec (portfolioLeft z) (portfolioRight z) = z := by
  ext idx
  simp only [portfolioJointVec, portfolioLeft, portfolioRight]
  rcases h : finSumFinEquiv.symm idx with i | j
  · exact congrArg (fun p : Fin (n + k) ↦ z p) (by rw [← h, Equiv.apply_symm_apply])
  · exact congrArg (fun p : Fin (n + k) ↦ z p) (by rw [← h, Equiv.apply_symm_apply])

/-- Exact identification of `portfolioObjective` with `qpObjective` on $\mathbb{R}^{n+k}$. -/
theorem portfolioObjective_eq_qpObjective {n k : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin k)) :
    portfolioObjective D μ γ hγ x y =
      qpObjective (portfolioHessian D) (portfolioLinearCost μ γ hγ) (portfolioJointVec x y) := by
  rw [portfolioObjective_eq D μ γ hγ x y, qpObjective_def, euclidean_inner_eq_dotProduct,
    euclidean_inner_eq_dotProduct, euclidean_inner_eq_dotProduct, toEuclideanLin_ofLp,
    euclidean_inner_eq_dotProduct, euclidean_inner_eq_dotProduct, toEuclideanLin_ofLp]
  have hquad : (portfolioJointVec x y).ofLp ⬝ᵥ
      ((portfolioHessian D) *ᵥ (portfolioJointVec x y).ofLp) =
      2 * (x.ofLp ⬝ᵥ (D *ᵥ x.ofLp)) + 2 * (y.ofLp ⬝ᵥ y.ofLp) := by
    simp only [dotProduct, Matrix.mulVec, portfolioHessian, portfolioJointVec,
      Matrix.reindex_apply]
    rw [← finSumFinEquiv.sum_comp]
    simp_rw [← finSumFinEquiv.sum_comp]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type,
      kktJoin_apply_inl, kktJoin_apply_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.one_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      ring
  have hlin : (portfolioLinearCost μ γ hγ).ofLp ⬝ᵥ (portfolioJointVec x y).ofLp =
      -(γ⁻¹ * (μ.ofLp ⬝ᵥ x.ofLp)) := by
    simp only [dotProduct, portfolioLinearCost, portfolioJointVec]
    rw [← finSumFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, kktJoin_apply_inl, kktJoin_apply_inr,
      PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero, add_zero,
      Units.val_inv_eq_inv_val, Units.val_mk0, neg_mul]
    rw [Finset.sum_neg_distrib]
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hquad, hlin]
  ring

/-- Positive semidefiniteness of the portfolio QP Hessian `portfolioHessian D` whenever
`D.PosSemidef`. -/
theorem posSemidef_portfolioHessian {n : ℕ} (k : ℕ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosSemidef) : (portfolioHessian (n := n) (k := k) D).PosSemidef := by
  let B : Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) ℝ :=
    Matrix.fromBlocks ((2 : ℝ) • D) 0 0 ((2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ))
  have hB_herm : B.IsHermitian := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · have hij : Dᴴ j i = D j i := congrFun (congrFun hD.isHermitian j) i
      simpa [B, Matrix.conjTranspose_apply] using hij.symm
    · simp [B]
    · simp [B]
    · simp [B, Matrix.one_apply, eq_comm]
  have hB_psd : B.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hB_herm fun v ↦ ?_
    have hv_split : star v ⬝ᵥ B *ᵥ v =
        2 * ((v ∘ Sum.inl) ⬝ᵥ (D *ᵥ (v ∘ Sum.inl))) +
          2 * ∑ j : Fin k, (v (Sum.inr j)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, star_trivial, B,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.zero_apply, Matrix.one_apply,
        smul_eq_mul, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Function.comp_apply]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        ring
    rw [hv_split]
    have h1 : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ (D *ᵥ (v ∘ Sum.inl)) := by
      simpa using hD.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
    linarith [h1, Fintype.sum_nonneg fun j : Fin k ↦ sq_nonneg (v (Sum.inr j))]
  exact hB_psd.submatrix finSumFinEquiv.symm

/-- For any diagonal matrix `Matrix.diagonal d` with `∀ i, 0 ≤ d i` (`main.tex:440`),
`portfolioHessian (Matrix.diagonal d)` is positive semidefinite. -/
theorem posSemidef_portfolioHessian_diagonal {n : ℕ} (k : ℕ) {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    (portfolioHessian (n := n) (k := k) (Matrix.diagonal d)).PosSemidef := by
  refine posSemidef_portfolioHessian k (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_)
  · ext i j
    by_cases h : i = j <;> simp [h, eq_comm]
  · simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    calc 0 ≤ d i * (v i) ^ 2 := mul_nonneg (hd i) (sq_nonneg _)
      _ = v i * (d i * v i) := by ring

/-- Equality constraint matrix in (`eq:qp`) form for the portfolio optimization problem
(`main.tex:434-435`): rows encode $F^\top x - y = 0$ ($k$ rows) and $\mathbf{1}^\top x = 1$
($1$ row). -/
@[expose, nolint defsWithUnderscore] def portfolioEqMatrix {n k : ℕ}
    (F : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin (k + 1)) (Fin (n + k)) ℝ :=
  Matrix.reindex (finSumFinEquiv (m := k) (n := 1)) finSumFinEquiv
    (Matrix.fromBlocks Fᵀ (-1 : Matrix (Fin k) (Fin k) ℝ)
      (Matrix.of fun _ _ ↦ (1 : ℝ)) 0)

/-- Equality constraint RHS $\begin{bmatrix} 0_k \\ 1 \end{bmatrix}$ for the portfolio
optimization problem (`main.tex:434-435`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def portfolioEqRhs {k : ℕ} : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (fun idx ↦ match finSumFinEquiv.symm idx with
    | Sum.inl _ => 0
    | Sum.inr _ => 1)

/-- Variable lower bounds $0 \le x$ and $-\sum_i |F_{ij}| \le y_j$ automatically satisfied by
every feasible portfolio vector (`main.tex:434-436`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def portfolioLowerBound {n k : ℕ} (F : Matrix (Fin n) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin (n + k)) :=
  WithLp.toLp 2 (fun idx ↦ match finSumFinEquiv.symm idx with
    | Sum.inl _ => 0
    | Sum.inr j => -∑ i : Fin n, |F i j|)

/-- Variable upper bounds $x \le 1$ and $y_j \le \sum_i |F_{ij}|$ automatically satisfied by
every feasible portfolio vector (`main.tex:434-436`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def portfolioUpperBound {n k : ℕ} (F : Matrix (Fin n) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin (n + k)) :=
  WithLp.toLp 2 (fun idx ↦ match finSumFinEquiv.symm idx with
    | Sum.inl _ => 1
    | Sum.inr j => ∑ i : Fin n, |F i j|)

/-- Exact feasibility equivalence between the portfolio constraints (`main.tex:434-436`) and
bounded QP (`eq:qp`) feasibility. -/
theorem isPortfolioFeasible_iff_boundedQPFeasible {n k : ℕ} (F : Matrix (Fin n) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin k)) :
    IsPortfolioFeasible F x y ↔
      IsBoundedQPFeasible (portfolioEqMatrix F) portfolioEqRhs
        (0 : Matrix (Fin 0) (Fin (n + k)) ℝ) 0
        (portfolioLowerBound F) (portfolioUpperBound F) (portfolioJointVec x y) := by
  have hrow_inl : ∀ j : Fin k,
      (Matrix.toEuclideanLin (portfolioEqMatrix F) (portfolioJointVec x y))
        (finSumFinEquiv (Sum.inl j)) = (Matrix.toEuclideanLin Fᵀ x) j - y j := by
    intro j
    simp only [toEuclideanLin_apply_coord, portfolioEqMatrix, portfolioJointVec,
      Matrix.reindex_apply]
    rw [← finSumFinEquiv.sum_comp]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply,
      Matrix.neg_apply, Matrix.one_apply, kktJoin_apply_inl, kktJoin_apply_inr,
      neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, sub_eq_add_neg]
  have hrow_inr : ∀ s0 : Fin 1,
      (Matrix.toEuclideanLin (portfolioEqMatrix F) (portfolioJointVec x y))
        (finSumFinEquiv (Sum.inr s0)) = ∑ i : Fin n, x i := by
    intro s0
    simp only [toEuclideanLin_apply_coord, portfolioEqMatrix, portfolioJointVec,
      Matrix.reindex_apply]
    rw [← finSumFinEquiv.sum_comp]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, one_mul,
      kktJoin_apply_inl]
  have hA_eq : Matrix.toEuclideanLin (portfolioEqMatrix F) (portfolioJointVec x y) =
      portfolioEqRhs ↔ y = Matrix.toEuclideanLin Fᵀ x ∧ (∑ i : Fin n, x i) = 1 := by
    rw [WithLp.ext_iff, funext_iff, ← (finSumFinEquiv (m := k) (n := 1)).forall_congr_right]
    simp only [Sum.forall, Fin.forall_fin_one, hrow_inl, hrow_inr, portfolioEqRhs,
      Equiv.symm_apply_apply, sub_eq_zero, WithLp.ext_iff, funext_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ (h1 j).symm, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ (h1 j).symm, h2⟩⟩
  constructor
  · rintro ⟨hy, hsum, hx_nn⟩
    refine ⟨hA_eq.mpr ⟨hy, hsum⟩, fun j ↦ Fin.elim0 j, fun idx ↦ ?_⟩
    have hx_le : ∀ i : Fin n, x i ≤ 1 := fun i ↦ by
      have hi_le : x i ≤ ∑ i' : Fin n, x i' :=
        Finset.single_le_sum (fun i' _ ↦ hx_nn i') (Finset.mem_univ i)
      linarith
    simp only [portfolioLowerBound, portfolioUpperBound, portfolioJointVec]
    rcases hidx : finSumFinEquiv.symm idx with i | j
    · simp [hx_nn i, hx_le i]
    · have hyj := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v j) hy
      simp only [toEuclideanLin_apply_coord, Matrix.transpose_apply] at hyj
      have hbd : |y j| ≤ ∑ i : Fin n, |F i j| := by
        rw [hyj]
        calc |∑ i : Fin n, F i j * x i|
            ≤ ∑ i : Fin n, |F i j * x i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin n, |F i j| * x i := Finset.sum_congr rfl fun i _ ↦ by
                rw [abs_mul, abs_of_nonneg (hx_nn i)]
          _ ≤ ∑ i : Fin n, |F i j| * 1 := Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hx_le i) (abs_nonneg _)
          _ = ∑ i : Fin n, |F i j| := by simp
      have hab := abs_le.mp hbd
      simp [hab.1, hab.2]
  · rintro ⟨hA, _, hlu⟩
    obtain ⟨hy, hsum⟩ := hA_eq.mp hA
    refine ⟨hy, hsum, fun i ↦ ?_⟩
    simpa [portfolioLowerBound, portfolioJointVec] using (hlu (finSumFinEquiv (Sum.inl i))).1

/-- Exact global primal optimality equivalence between portfolio optimization (`main.tex:431-440`)
and bounded QP (`eq:qp`). -/
theorem isPortfolioPrimalOpt_iff_boundedQPPrimalOpt {n k : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ) (μ : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (F : Matrix (Fin n) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin k)) :
    IsPortfolioPrimalOpt D μ γ hγ F x y ↔
      IsBoundedQPPrimalOpt (portfolioHessian D) (portfolioLinearCost μ γ hγ)
        (portfolioEqMatrix F) portfolioEqRhs
        (0 : Matrix (Fin 0) (Fin (n + k)) ℝ) 0
        (portfolioLowerBound F) (portfolioUpperBound F) (portfolioJointVec x y) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(isPortfolioFeasible_iff_boundedQPFeasible F x y).mp hfeas, fun z' hz' ↦ ?_⟩
    rw [← portfolioJointVec_portfolioLeft_portfolioRight z'] at hz' ⊢
    have hfeas' : IsPortfolioFeasible F (portfolioLeft z') (portfolioRight z') :=
      (isPortfolioFeasible_iff_boundedQPFeasible F _ _).mpr hz'
    rw [← portfolioObjective_eq_qpObjective D μ hγ x y,
      ← portfolioObjective_eq_qpObjective D μ hγ (portfolioLeft z') (portfolioRight z')]
    exact hmin (portfolioLeft z') (portfolioRight z') hfeas'
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(isPortfolioFeasible_iff_boundedQPFeasible F x y).mpr hfeas, fun x' y' hx' ↦ ?_⟩
    rw [portfolioObjective_eq_qpObjective D μ hγ x y,
      portfolioObjective_eq_qpObjective D μ hγ x' y']
    exact hmin (portfolioJointVec x' y')
      ((isPortfolioFeasible_iff_boundedQPFeasible F x' y').mp hx')

/-- Direct reduction of portfolio primal optimality (`main.tex:431-445`) to standard conic QP
(`eq:qcp`) primal optimality. -/
theorem isPortfolioPrimalOpt_iff_isConicQPPrimalOpt {n k : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ) (μ : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (F : Matrix (Fin n) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin k)) :
    IsPortfolioPrimalOpt D μ γ hγ F x y ↔
      ∃ s : EuclideanSpace ℝ (Fin (boundedQPConicDim (n + k) (k + 1) 0)),
        IsConicQPPrimalOpt (portfolioHessian D) (portfolioLinearCost μ γ hγ)
          (boundedQPConicMatrix (portfolioEqMatrix F)
            (0 : Matrix (Fin 0) (Fin (n + k)) ℝ))
          (boundedQPConicRhs portfolioEqRhs (0 : EuclideanSpace ℝ (Fin 0))
            (portfolioLowerBound F) (portfolioUpperBound F))
          (portfolioJointVec x y) s :=
  (isPortfolioPrimalOpt_iff_boundedQPPrimalOpt D μ hγ F x y).trans
    (boundedQPPrimalOpt_iff_isConicQPPrimalOpt _ _ _ _ _ _ _ _ _)

end PortfolioOptimization

end Papers.arxiv_2508_11869

end
