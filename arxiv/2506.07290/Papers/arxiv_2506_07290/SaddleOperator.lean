module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Yat Tin Chow, Mahesh Sunkula,
   "Stochastic Moving Anchor Algorithms and a Popov's Scheme with Moving Anchor",
   arXiv:2506.07290, https://arxiv.org/abs/2506.07290. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.Minimax.DifferentiableSaddle
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.SaddlePoint

/-!
# Convex-Concave Saddle Functions, Saddle Operators, and Smooth Monotone Game Witnesses

Formalization of the unconstrained minimax setting, saddle operator `G_f(x, y) = (∇_x f, -∇_y f)`,
`R`-smoothness, monotonicity, and §6.2 quadratic benchmark games from Alcala, Chow, and Sunkula
(`arXiv:2506.07290v1`, §1, §3.1, §6.2), recalling the canonical `Optimization` API from
`PaperLib.Optimization.Minimax.DifferentiableSaddle`.

## Main declarations

- `SaddlePointSpace`, `finrank_saddlePointSpace`: Euclidean `L²` product space `ℝⁿ × ℝᵐ`.
- `IsConvexConcave` & algebraic closure (`isConvexConcave_def`, `isConvexConcave_iff`,
  `IsConvexConcave.convexOn_fst`, `IsConvexConcave.concaveOn_snd`, `IsConvexConcave.add`, etc.).
- `isSaddlePointOn_univ_iff`, `isSaddlePointOn_univ_iff_isMaxOn_isMinOn`,
  `ciSup_eq_and_ciInf_eq_of_isSaddlePointOn_univ`, `ereal_iInf_iSup_eq_of_isSaddlePointOn_univ`,
  `ciInf_ciSup_eq_of_isSaddlePointOn_univ`: saddle-point and minimax value characterizations.
- `saddleOperator`, `IsSmoothSaddleFunction`, `isStronglyMonotoneOperatorOn_univ_saddleOperator`,
  `isMonotoneOperatorOn_univ_saddleOperator`, `isSaddlePointOn_univ_iff_saddleOperator_eq_zero`,
  `isVariationalInequalitySol_univ_iff_eq_zero`,
  `inner_nonneg_of_isMonotoneOperatorOn_univ_of_eq_zero`: saddle-operator calculus and optimality.
- `bilinearGame`, `almostBilinearGame`, `bilinearGame_saddlePointSpace_witness`,
  `almostBilinearGame_saddlePointSpace_witness`: §6.2 quadratic benchmark families.

## Source correspondence

- `main.tex` (`arXiv:2506.07290v1`), §1 `\eqref{problem_setting}`
  (lines 63–66), §3.1 `\eqref{sad_operator}` (lines 118–131), and §6.2 (line 754).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_2506_07290

/-! ### Finite-dimensional Euclidean saddle-point space -/

section EuclideanSpace

/-- Finite-dimensional Euclidean `L²` product space `ℝⁿ × ℝᵐ` equipped with the joint inner product
`⟪(x₁, y₁), (x₂, y₂)⟫ = ⟪x₁, x₂⟫ + ⟪y₁, y₂⟫` and Euclidean norm `√(‖x‖² + ‖y‖²)`. -/
abbrev SaddlePointSpace (n m : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))

/-- The real vector space dimension of `SaddlePointSpace n m` is `n + m`. -/
theorem finrank_saddlePointSpace (n m : ℕ) :
    Module.finrank ℝ (SaddlePointSpace n m) = n + m := by
  have heq := LinearEquiv.finrank_eq
    (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
  rw [heq, Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

end EuclideanSpace

/-! ### Convex-concave bivariate functions -/

section ConvexConcave

/-- Bivariate objective `f : H₁ → H₂ → ℝ` convex in `x` and concave in `y` on `Set.univ`. -/
abbrev IsConvexConcave := @Optimization.IsConvexConcave

variable {H₁ H₂ : Type*} [AddCommMonoid H₁] [Module ℝ H₁] [AddCommMonoid H₂] [Module ℝ H₂]

/-- Definitional unfolding of `IsConvexConcave`. -/
theorem isConvexConcave_def (f : H₁ → H₂ → ℝ) :
    IsConvexConcave f =
      ((∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y)) ∧
        (∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y))) := Optimization.isConvexConcave_def f
/-- Logical equivalence unfolding `IsConvexConcave`. -/
theorem isConvexConcave_iff {f : H₁ → H₂ → ℝ} :
    IsConvexConcave f ↔
      (∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y)) ∧
        (∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y)) := Optimization.isConvexConcave_iff
/-- Primal slice convexity of a convex-concave function `f` for fixed `y : H₂`. -/
theorem IsConvexConcave.convexOn_fst {f : H₁ → H₂ → ℝ} (hf : IsConvexConcave f) (y : H₂) :
    ConvexOn ℝ Set.univ (fun x ↦ f x y) := hf.1 y

/-- Dual slice concavity of a convex-concave function `f` for fixed `x : H₁`. -/
theorem IsConvexConcave.concaveOn_snd {f : H₁ → H₂ → ℝ} (hf : IsConvexConcave f) (x : H₁) :
    ConcaveOn ℝ Set.univ (fun y ↦ f x y) := hf.2 x

/-- Negating the second-variable slice of a convex-concave function produces a convex function. -/
theorem IsConvexConcave.convexOn_neg_snd {f : H₁ → H₂ → ℝ} (hf : IsConvexConcave f) (x : H₁) :
    ConvexOn ℝ Set.univ (fun y ↦ -f x y) := (hf.concaveOn_snd x).neg

/-- Every constant function `(x, y) ↦ c` is convex-concave. -/
theorem isConvexConcave_const (c : ℝ) : IsConvexConcave (fun (_ : H₁) (_ : H₂) ↦ c) :=
  ⟨fun _ ↦ convexOn_const c convex_univ, fun _ ↦ concaveOn_const c convex_univ⟩
/-- The identically zero function is convex-concave. -/
theorem isConvexConcave_zero : IsConvexConcave (0 : H₁ → H₂ → ℝ) := isConvexConcave_const 0

/-- Pointwise sums of convex-concave functions are convex-concave. -/
theorem IsConvexConcave.add {f g : H₁ → H₂ → ℝ} (hf : IsConvexConcave f)
    (hg : IsConvexConcave g) : IsConvexConcave (fun x y ↦ f x y + g x y) :=
  ⟨fun y ↦ (hf.convexOn_fst y).add (hg.convexOn_fst y),
    fun x ↦ (hf.concaveOn_snd x).add (hg.concaveOn_snd x)⟩

/-- Nonnegative scalar multiples `c • f` of convex-concave functions are convex-concave. -/
theorem IsConvexConcave.smul {f : H₁ → H₂ → ℝ} (hf : IsConvexConcave f) {c : ℝ} (hc : 0 ≤ c) :
    IsConvexConcave (c • f) :=
  ⟨fun y ↦ (hf.convexOn_fst y).smul hc, fun x ↦ (hf.concaveOn_snd x).smul hc⟩
/-- Nonnegative scalar multiples `(x, y) ↦ c * f x y` of convex-concave functions. -/
theorem IsConvexConcave.const_mul {f : H₁ → H₂ → ℝ} (hf : IsConvexConcave f) {c : ℝ}
    (hc : 0 ≤ c) : IsConvexConcave (fun x y ↦ c * f x y) := hf.smul hc

/-- Swapping arguments and negating values preserves convex-concavity. -/
theorem IsConvexConcave.neg_swap {f : H₁ → H₂ → ℝ} (hf : IsConvexConcave f) :
    IsConvexConcave (fun (y : H₂) (x : H₁) ↦ -f x y) :=
  ⟨fun x ↦ (hf.concaveOn_snd x).neg, fun y ↦ (hf.convexOn_fst y).neg⟩

end ConvexConcave

/-! ### Global unconstrained saddle points and minimax value characterizations -/

section SaddlePoint

variable {H₁ H₂ : Type*}

/-- Global unconstrained saddle-point characterization
`f(x₀, y) ≤ f(x₀, y₀) ≤ f(x, y₀)`. -/
theorem isSaddlePointOn_univ_iff {f : H₁ → H₂ → ℝ} {x₀ : H₁} {y₀ : H₂} :
    IsSaddlePointOn Set.univ Set.univ f x₀ y₀ ↔
      (∀ y, f x₀ y ≤ f x₀ y₀) ∧ (∀ x, f x₀ y₀ ≤ f x y₀) :=
  Optimization.isSaddlePointOn_univ_iff
/-- Equivalence between `IsSaddlePointOn Set.univ Set.univ f x₀ y₀` and slice optimality. -/
theorem isSaddlePointOn_univ_iff_isMaxOn_isMinOn {f : H₁ → H₂ → ℝ} {x₀ : H₁} {y₀ : H₂} :
    IsSaddlePointOn Set.univ Set.univ f x₀ y₀ ↔
      IsMaxOn (fun y ↦ f x₀ y) Set.univ y₀ ∧ IsMinOn (fun x ↦ f x y₀) Set.univ x₀ :=
  Optimization.isSaddlePointOn_univ_iff_isMaxOn_isMinOn
/-- At a global saddle point `(x₀, y₀)`, `⨆ y, f x₀ y = f x₀ y₀` and `⨅ x, f x y₀ = f x₀ y₀`. -/
theorem ciSup_eq_and_ciInf_eq_of_isSaddlePointOn_univ {f : H₁ → H₂ → ℝ} {x₀ : H₁} {y₀ : H₂}
    (h : IsSaddlePointOn Set.univ Set.univ f x₀ y₀) :
    (⨆ y, f x₀ y) = f x₀ y₀ ∧ (⨅ x, f x y₀) = f x₀ y₀ :=
  Optimization.ciSup_eq_and_ciInf_eq_of_isSaddlePointOn_univ h
/-- Unconditional extended-real minimax value equality at a global saddle point `(x₀, y₀)`. -/
theorem ereal_iInf_iSup_eq_of_isSaddlePointOn_univ {f : H₁ → H₂ → ℝ} {x₀ : H₁} {y₀ : H₂}
    (h : IsSaddlePointOn Set.univ Set.univ f x₀ y₀) :
    (⨅ x, ⨆ y, (f x y : EReal)) = (f x₀ y₀ : EReal) ∧
      (⨆ y, ⨅ x, (f x y : EReal)) = (f x₀ y₀ : EReal) :=
  Optimization.ereal_iInf_iSup_eq_of_isSaddlePointOn_univ h
/-- Real-valued minimax value equality at `(x₀, y₀)` under slice boundedness. -/
theorem ciInf_ciSup_eq_of_isSaddlePointOn_univ {f : H₁ → H₂ → ℝ} {x₀ : H₁} {y₀ : H₂}
    (h : IsSaddlePointOn Set.univ Set.univ f x₀ y₀)
    (hbddAbove : ∀ x, BddAbove (Set.range (fun y ↦ f x y)))
    (hbddBelow : ∀ y, BddBelow (Set.range (fun x ↦ f x y))) :
    (⨅ x, ⨆ y, f x y) = f x₀ y₀ ∧ (⨆ y, ⨅ x, f x y) = f x₀ y₀ :=
  Optimization.ciInf_ciSup_eq_of_isSaddlePointOn_univ h hbddAbove hbddBelow

end SaddlePoint

/-! ### Saddle operator and `R`-smooth saddle functions -/

section SaddleOperator

/-- The saddle operator `G_f(x, y) = (∇_x f(x, y), -∇_y f(x, y))` on `WithLp 2 (H₁ × H₂)`. -/
abbrev saddleOperator := @Optimization.saddleOperator

/-- `f : H₁ → H₂ → ℝ` is an `R`-smooth saddle function (`0 ≤ R`, partially differentiable,
`saddleOperator f` is `R`-Lipschitz). -/
abbrev IsSmoothSaddleFunction := @Optimization.IsSmoothSaddleFunction

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Definitional unfolding of `saddleOperator`. -/
theorem saddleOperator_def (f : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) :
    saddleOperator f z =
      WithLp.toLp 2 (gradient (fun x ↦ f x (WithLp.ofLp z).2) (WithLp.ofLp z).1,
        -gradient (fun y ↦ f (WithLp.ofLp z).1 y) (WithLp.ofLp z).2) := rfl

/-- First coordinate of `saddleOperator`. -/
theorem saddleOperator_fst (f : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) :
    (saddleOperator f z).fst = gradient (fun x ↦ f x z.snd) z.fst :=
  Optimization.saddleOperator_fst f z
/-- Second coordinate of `saddleOperator`. -/
theorem saddleOperator_snd (f : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) :
    (saddleOperator f z).snd = -gradient (fun y ↦ f z.fst y) z.snd :=
  Optimization.saddleOperator_snd f z
/-- Evaluation of `saddleOperator` on `WithLp.toLp 2 (x, y)`. -/
theorem saddleOperator_toLp (f : H₁ → H₂ → ℝ) (x : H₁) (y : H₂) :
    saddleOperator f (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (gradient (fun x' ↦ f x' y) x, -gradient (fun y' ↦ f x y') y) :=
  Optimization.saddleOperator_toLp f x y
/-- Squared Hilbert product norm `‖G_f(x, y)‖² = ‖∇_x f(x, y)‖² + ‖∇_y f(x, y)‖²`. -/
theorem norm_saddleOperator_sq (f : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) :
    ‖saddleOperator f z‖ ^ 2 =
      ‖gradient (fun x ↦ f x z.snd) z.fst‖ ^ 2 + ‖gradient (fun y ↦ f z.fst y) z.snd‖ ^ 2 :=
  Optimization.norm_saddleOperator_sq f z
/-- Squared Hilbert product norm of `saddleOperator f z₁ - saddleOperator f z₂`. -/
theorem norm_saddleOperator_sub_sq (f : H₁ → H₂ → ℝ) (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    ‖saddleOperator f z₁ - saddleOperator f z₂‖ ^ 2 =
      ‖gradient (fun x ↦ f x z₁.snd) z₁.fst - gradient (fun x ↦ f x z₂.snd) z₂.fst‖ ^ 2 +
        ‖gradient (fun y ↦ f z₁.fst y) z₁.snd - gradient (fun y ↦ f z₂.fst y) z₂.snd‖ ^ 2 :=
  Optimization.norm_saddleOperator_sub_sq f z₁ z₂
/-- Inner product of `saddleOperator f z` with `w : WithLp 2 (H₁ × H₂)`. -/
theorem inner_saddleOperator (f : H₁ → H₂ → ℝ) (z w : WithLp 2 (H₁ × H₂)) :
    inner ℝ (saddleOperator f z) w =
      inner ℝ (gradient (fun x ↦ f x z.snd) z.fst) w.fst -
        inner ℝ (gradient (fun y ↦ f z.fst y) z.snd) w.snd :=
  Optimization.inner_saddleOperator f z w
/-- Inner product of `saddleOperator f z₁ - saddleOperator f z₂` with `w`. -/
theorem inner_saddleOperator_sub (f : H₁ → H₂ → ℝ) (z₁ z₂ w : WithLp 2 (H₁ × H₂)) :
    inner ℝ (saddleOperator f z₁ - saddleOperator f z₂) w =
      inner ℝ (gradient (fun x ↦ f x z₁.snd) z₁.fst -
        gradient (fun x ↦ f x z₂.snd) z₂.fst) w.fst -
      inner ℝ (gradient (fun y ↦ f z₁.fst y) z₁.snd -
        gradient (fun y ↦ f z₂.fst y) z₂.snd) w.snd :=
  Optimization.inner_saddleOperator_sub f z₁ z₂ w
/-- Explicit formula for `saddleOperator f (WithLp.toLp 2 (x, y))` from partial gradients. -/
theorem eq_saddleOperator_of_hasGradientAt {f : H₁ → H₂ → ℝ} {x gx : H₁} {y gy : H₂}
    (hx : HasGradientAt (fun x' ↦ f x' y) gx x) (hy : HasGradientAt (fun y' ↦ f x y') gy y) :
    saddleOperator f (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (gx, -gy) :=
  Optimization.eq_saddleOperator_of_hasGradientAt hx hy
/-- Pointwise `WithLp 2` form of `eq_saddleOperator_of_hasGradientAt`. -/
theorem saddleOperator_eq_toLp_of_hasGradientAt {f : H₁ → H₂ → ℝ} {z : WithLp 2 (H₁ × H₂)}
    {gx : H₁} {gy : H₂} (hx : HasGradientAt (fun x ↦ f x z.snd) gx z.fst)
    (hy : HasGradientAt (fun y ↦ f z.fst y) gy z.snd) :
    saddleOperator f z = WithLp.toLp 2 (gx, -gy) :=
  Optimization.saddleOperator_eq_toLp_of_hasGradientAt hx hy
/-- The saddle operator of any constant bivariate function is zero. -/
theorem saddleOperator_const (c : ℝ) (z : WithLp 2 (H₁ × H₂)) :
    saddleOperator (fun (_ : H₁) (_ : H₂) ↦ c) z = 0 := Optimization.saddleOperator_const c z
/-- The saddle operator of the zero function is zero. -/
theorem saddleOperator_zero (z : WithLp 2 (H₁ × H₂)) :
    saddleOperator (0 : H₁ → H₂ → ℝ) z = 0 := Optimization.saddleOperator_zero z
/-- Additivity of `saddleOperator` at a partially differentiable point. -/
theorem saddleOperator_add {f g : H₁ → H₂ → ℝ} {z : WithLp 2 (H₁ × H₂)}
    (hfx : DifferentiableAt ℝ (fun x ↦ f x z.snd) z.fst)
    (hfy : DifferentiableAt ℝ (fun y ↦ f z.fst y) z.snd)
    (hgx : DifferentiableAt ℝ (fun x ↦ g x z.snd) z.fst)
    (hgy : DifferentiableAt ℝ (fun y ↦ g z.fst y) z.snd) :
    saddleOperator (fun x y ↦ f x y + g x y) z = saddleOperator f z + saddleOperator g z :=
  Optimization.saddleOperator_add hfx hfy hgx hgy
/-- Scalar homogeneity of `saddleOperator` at a partially differentiable point. -/
theorem saddleOperator_smul {f : H₁ → H₂ → ℝ} {z : WithLp 2 (H₁ × H₂)} (c : ℝ)
    (hfx : DifferentiableAt ℝ (fun x ↦ f x z.snd) z.fst)
    (hfy : DifferentiableAt ℝ (fun y ↦ f z.fst y) z.snd) :
    saddleOperator (c • f) z = c • saddleOperator f z := Optimization.saddleOperator_smul c hfx hfy
/-- Definitional unfolding of `IsSmoothSaddleFunction`. -/
theorem isSmoothSaddleFunction_def (R : ℝ) (f : H₁ → H₂ → ℝ) :
    IsSmoothSaddleFunction R f =
      (0 ≤ R ∧ (∀ y : H₂, Differentiable ℝ (fun x ↦ f x y)) ∧
        (∀ x : H₁, Differentiable ℝ (fun y ↦ f x y)) ∧
        ∀ z₁ z₂ : WithLp 2 (H₁ × H₂),
          ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ R * ‖z₁ - z₂‖) :=
  Optimization.isSmoothSaddleFunction_def R f
/-- Logical equivalence unfolding `IsSmoothSaddleFunction`. -/
theorem isSmoothSaddleFunction_iff {R : ℝ} {f : H₁ → H₂ → ℝ} :
    IsSmoothSaddleFunction R f ↔
      0 ≤ R ∧ (∀ y : H₂, Differentiable ℝ (fun x ↦ f x y)) ∧
        (∀ x : H₁, Differentiable ℝ (fun y ↦ f x y)) ∧
        ∀ z₁ z₂ : WithLp 2 (H₁ × H₂),
          ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ R * ‖z₁ - z₂‖ :=
  Optimization.isSmoothSaddleFunction_iff
/-- Nonnegativity of the smoothness modulus `R`. -/
theorem IsSmoothSaddleFunction.nonneg {R : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) : 0 ≤ R := Optimization.IsSmoothSaddleFunction.nonneg hf
/-- Global partial differentiability in the primal variable `x`. -/
theorem IsSmoothSaddleFunction.differentiable_fst {R : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) (y : H₂) : Differentiable ℝ (fun x ↦ f x y) :=
  Optimization.IsSmoothSaddleFunction.differentiable_fst hf y
/-- Global partial differentiability in the dual variable `y`. -/
theorem IsSmoothSaddleFunction.differentiable_snd {R : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) (x : H₁) : Differentiable ℝ (fun y ↦ f x y) :=
  Optimization.IsSmoothSaddleFunction.differentiable_snd hf x
/-- Norm Lipschitz bound `‖G_f(z₁) - G_f(z₂)‖ ≤ R * ‖z₁ - z₂‖`. -/
theorem IsSmoothSaddleFunction.norm_saddleOperator_sub_le {R : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ R * ‖z₁ - z₂‖ :=
  Optimization.IsSmoothSaddleFunction.norm_saddleOperator_sub_le hf z₁ z₂
/-- Squared-norm Lipschitz bound `‖G_f(z₁) - G_f(z₂)‖² ≤ R² * ‖z₁ - z₂‖²`. -/
theorem IsSmoothSaddleFunction.norm_saddleOperator_sub_sq_le {R : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    ‖saddleOperator f z₁ - saddleOperator f z₂‖ ^ 2 ≤ R ^ 2 * ‖z₁ - z₂‖ ^ 2 :=
  Optimization.IsSmoothSaddleFunction.norm_saddleOperator_sub_sq_le hf z₁ z₂
/-- `LipschitzWith (Real.toNNReal R)` reformulation for `saddleOperator f`. -/
theorem IsSmoothSaddleFunction.lipschitzWith_saddleOperator {R : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) : LipschitzWith (Real.toNNReal R) (saddleOperator f) :=
  Optimization.IsSmoothSaddleFunction.lipschitzWith_saddleOperator hf
/-- Equivalence between `IsSmoothSaddleFunction R f` and `LipschitzWith (Real.toNNReal R)`. -/
theorem isSmoothSaddleFunction_iff_lipschitzWith {R : ℝ} {f : H₁ → H₂ → ℝ} :
    IsSmoothSaddleFunction R f ↔
      0 ≤ R ∧ (∀ y : H₂, Differentiable ℝ (fun x ↦ f x y)) ∧
        (∀ x : H₁, Differentiable ℝ (fun y ↦ f x y)) ∧
        LipschitzWith (Real.toNNReal R) (saddleOperator f) :=
  Optimization.isSmoothSaddleFunction_iff_lipschitzWith
/-- Continuity of `saddleOperator f` for an `R`-smooth saddle function. -/
theorem IsSmoothSaddleFunction.continuous_saddleOperator {R : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) : Continuous (saddleOperator f) :=
  Optimization.IsSmoothSaddleFunction.continuous_saddleOperator hf
/-- Monotonicity of `IsSmoothSaddleFunction` in the modulus `R ≤ R'`. -/
theorem IsSmoothSaddleFunction.mono {R R' : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) (hRR' : R ≤ R') : IsSmoothSaddleFunction R' f :=
  Optimization.IsSmoothSaddleFunction.mono hf hRR'
/-- Every constant bivariate function is `0`-smooth. -/
theorem isSmoothSaddleFunction_const (c : ℝ) :
    IsSmoothSaddleFunction 0 (fun (_ : H₁) (_ : H₂) ↦ c) :=
      Optimization.isSmoothSaddleFunction_const c
/-- Sum of an `R₁`-smooth and an `R₂`-smooth saddle function is `(R₁ + R₂)`-smooth. -/
theorem IsSmoothSaddleFunction.add {R₁ R₂ : ℝ} {f₁ f₂ : H₁ → H₂ → ℝ}
    (hf₁ : IsSmoothSaddleFunction R₁ f₁) (hf₂ : IsSmoothSaddleFunction R₂ f₂) :
    IsSmoothSaddleFunction (R₁ + R₂) (fun x y ↦ f₁ x y + f₂ x y) :=
  Optimization.IsSmoothSaddleFunction.add hf₁ hf₂
/-- Nonnegative scalar multiple `c • f` of an `R`-smooth saddle function is `(c * R)`-smooth. -/
theorem IsSmoothSaddleFunction.smul {R c : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) (hc : 0 ≤ c) : IsSmoothSaddleFunction (c * R) (c • f) :=
  Optimization.IsSmoothSaddleFunction.smul hf hc

end SaddleOperator

/-! ### Monotonicity of `G_f` and first-order saddle-point optimality (§3.1) -/

section MonotonicityAndOptimality

section GeneralOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On `Set.univ`, a point solves `VI(Set.univ, G)` if and only if `G z = 0`. -/
theorem isVariationalInequalitySol_univ_iff_eq_zero {G : E → E} {z : E} :
    GameTheory.IsVariationalInequalitySol Set.univ G z ↔ G z = 0 :=
  GameTheory.isVariationalInequalitySol_univ_iff_eq_zero

/-- For any monotone operator `G` on `Set.univ` and zero `G zStar = 0`, `0 ≤ ⟪G z, z - zStar⟫`. -/
theorem inner_nonneg_of_isMonotoneOperatorOn_univ_of_eq_zero {G : E → E}
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ G) {zStar : E} (hzStar : G zStar = 0)
    (z : E) : 0 ≤ inner ℝ (G z) (z - zStar) := by
  simpa [hzStar] using hmono z (mem_univ z) zStar (mem_univ zStar)

end GeneralOperator

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- `saddleOperator f` is `μ`-strongly monotone on `Set.univ` for strongly convex-concave `f`. -/
theorem isStronglyMonotoneOperatorOn_univ_saddleOperator {μ : ℝ} {f : H₁ → H₂ → ℝ}
    (hcx : ∀ y, StrongConvexOn Set.univ μ (fun x ↦ f x y))
    (hcy : ∀ x, StrongConcaveOn Set.univ μ (fun y ↦ f x y))
    (hdx : ∀ y, Differentiable ℝ (fun x ↦ f x y)) (hdy : ∀ x, Differentiable ℝ (fun y ↦ f x y)) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ (saddleOperator f) :=
  Optimization.isStronglyMonotoneOperatorOn_univ_saddleOperator hcx hcy hdx hdy
/-- Monotonicity inequality `0 ≤ ⟪G_f(z₁) - G_f(z₂), z₁ - z₂⟫` for convex-concave `f`. -/
theorem inner_saddleOperator_sub_nonneg {f : H₁ → H₂ → ℝ} (hf : IsConvexConcave f)
    (hdx : ∀ y, Differentiable ℝ (fun x ↦ f x y)) (hdy : ∀ x, Differentiable ℝ (fun y ↦ f x y))
    (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    0 ≤ inner ℝ (saddleOperator f z₁ - saddleOperator f z₂) (z₁ - z₂) :=
  Optimization.inner_saddleOperator_sub_nonneg hf hdx hdy z₁ z₂
/-- `saddleOperator f` is monotone on `Set.univ` (`main.tex`, §3.1, line 129). -/
theorem isMonotoneOperatorOn_univ_saddleOperator {f : H₁ → H₂ → ℝ} (hf : IsConvexConcave f)
    (hdx : ∀ y, Differentiable ℝ (fun x ↦ f x y)) (hdy : ∀ x, Differentiable ℝ (fun y ↦ f x y)) :
    GameTheory.IsMonotoneOperatorOn Set.univ (saddleOperator f) :=
  Optimization.isMonotoneOperatorOn_univ_saddleOperator hf hdx hdy
/-- Every `R`-smooth convex-concave saddle function induces a monotone `saddleOperator`. -/
theorem IsSmoothSaddleFunction.isMonotoneOperatorOn_univ_saddleOperator {R : ℝ}
    {f : H₁ → H₂ → ℝ} (hsmooth : IsSmoothSaddleFunction R f) (hf : IsConvexConcave f) :
    GameTheory.IsMonotoneOperatorOn Set.univ (saddleOperator f) :=
  Optimization.IsSmoothSaddleFunction.isMonotoneOperatorOn_univ_saddleOperator hsmooth hf
/-- Pointwise first-order saddle-point optimality at `z` where `f` is partially differentiable. -/
theorem isSaddlePointOn_univ_iff_saddleOperator_eq_zero_of_differentiableAt
    {f : H₁ → H₂ → ℝ} {z : WithLp 2 (H₁ × H₂)} (hf : IsConvexConcave f)
    (hdx : DifferentiableAt ℝ (fun x ↦ f x z.snd) z.fst)
    (hdy : DifferentiableAt ℝ (fun y ↦ f z.fst y) z.snd) :
    IsSaddlePointOn Set.univ Set.univ f (WithLp.ofLp z).1 (WithLp.ofLp z).2 ↔
      saddleOperator f z = 0 :=
  Optimization.isSaddlePointOn_univ_iff_saddleOperator_eq_zero_of_differentiableAt hf hdx hdy
/-- First-order saddle-point optimality for globally partially differentiable convex-concave `f`. -/
theorem isSaddlePointOn_univ_iff_saddleOperator_eq_zero {f : H₁ → H₂ → ℝ}
    {z : WithLp 2 (H₁ × H₂)} (hf : IsConvexConcave f)
    (hdx : ∀ y, Differentiable ℝ (fun x ↦ f x y)) (hdy : ∀ x, Differentiable ℝ (fun y ↦ f x y)) :
    IsSaddlePointOn Set.univ Set.univ f (WithLp.ofLp z).1 (WithLp.ofLp z).2 ↔
      saddleOperator f z = 0 :=
  Optimization.isSaddlePointOn_univ_iff_saddleOperator_eq_zero hf hdx hdy
/-- Explicit pair `(x, y)` form of `isSaddlePointOn_univ_iff_saddleOperator_eq_zero`. -/
theorem isSaddlePointOn_univ_toLp_iff_saddleOperator_eq_zero {f : H₁ → H₂ → ℝ} {x : H₁} {y : H₂}
    (hf : IsConvexConcave f) (hdx : ∀ y', Differentiable ℝ (fun x' ↦ f x' y'))
    (hdy : ∀ x', Differentiable ℝ (fun y' ↦ f x' y')) :
    IsSaddlePointOn Set.univ Set.univ f x y ↔ saddleOperator f (WithLp.toLp 2 (x, y)) = 0 :=
  Optimization.isSaddlePointOn_univ_toLp_iff_saddleOperator_eq_zero hf hdx hdy
/-- Smooth convex-concave convenience form of `isSaddlePointOn_univ_iff_saddleOperator_eq_zero`. -/
theorem IsSmoothSaddleFunction.isSaddlePointOn_univ_iff_saddleOperator_eq_zero {R : ℝ}
    {f : H₁ → H₂ → ℝ} {z : WithLp 2 (H₁ × H₂)} (hsmooth : IsSmoothSaddleFunction R f)
    (hf : IsConvexConcave f) :
    IsSaddlePointOn Set.univ Set.univ f (WithLp.ofLp z).1 (WithLp.ofLp z).2 ↔
      saddleOperator f z = 0 :=
  Optimization.IsSmoothSaddleFunction.isSaddlePointOn_univ_iff_saddleOperator_eq_zero hsmooth hf
/-- Variational inequality `0 ≤ ⟪G_f(z), z - zStar⟫` at any global saddle point `zStar`. -/
theorem inner_saddleOperator_sub_nonneg_of_isSaddlePointOn {f : H₁ → H₂ → ℝ}
    (hf : IsConvexConcave f) (hdx : ∀ y, Differentiable ℝ (fun x ↦ f x y))
    (hdy : ∀ x, Differentiable ℝ (fun y ↦ f x y)) {zStar : WithLp 2 (H₁ × H₂)}
    (hzStar : IsSaddlePointOn Set.univ Set.univ f (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2)
    (z : WithLp 2 (H₁ × H₂)) : 0 ≤ inner ℝ (saddleOperator f z) (z - zStar) :=
  Optimization.inner_saddleOperator_sub_nonneg_of_isSaddlePointOn hf hdx hdy hzStar z

end MonotonicityAndOptimality

/-! ### Canonical intended-domain benchmark witnesses -/

section BenchmarkWitnesses

section PreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Canonical bilinear minimax game `f(x, y) = R * ⟪x, y⟫` on a real inner product space `H`. -/
def bilinearGame (R : ℝ) (x y : H) : ℝ := R * inner ℝ x y

/-- Definitional unfolding of `bilinearGame`. -/
theorem bilinearGame_def (R : ℝ) (x y : H) : bilinearGame R x y = R * inner ℝ x y := rfl

@[simp, grind =]
theorem bilinearGame_apply (R : ℝ) (x y : H) : bilinearGame R x y = R * inner ℝ x y := rfl

/-- `bilinearGame R` is convex-concave for every scalar `R : ℝ`. -/
theorem isConvexConcave_bilinearGame (R : ℝ) : IsConvexConcave (bilinearGame R (H := H)) := by
  refine ⟨fun y ↦ ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩,
    fun x ↦ ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ _ ↦ ?_⟩⟩
  · simp only [bilinearGame, inner_add_left, real_inner_smul_left, smul_eq_mul]
    exact le_of_eq (by ring)
  · simp only [bilinearGame, inner_add_right, real_inner_smul_right, smul_eq_mul]
    exact le_of_eq (by ring)

/-- Almost-bilinear strongly convex-concave quadratic minimax game (`main.tex`, §6.2, line 754):
`f_ε(x, y) = (ε / 2) * ‖x‖² + ⟪x, y⟫ - (ε / 2) * ‖y‖²`. -/
def almostBilinearGame (ε : ℝ) (x y : H) : ℝ :=
  (ε / 2) * ‖x‖ ^ 2 + inner ℝ x y - (ε / 2) * ‖y‖ ^ 2

/-- Definitional unfolding of `almostBilinearGame`. -/
theorem almostBilinearGame_def (ε : ℝ) (x y : H) :
    almostBilinearGame ε x y = (ε / 2) * ‖x‖ ^ 2 + inner ℝ x y - (ε / 2) * ‖y‖ ^ 2 := rfl

@[simp, grind =]
theorem almostBilinearGame_apply (ε : ℝ) (x y : H) :
    almostBilinearGame ε x y = (ε / 2) * ‖x‖ ^ 2 + inner ℝ x y - (ε / 2) * ‖y‖ ^ 2 := rfl

/-- For every `ε : ℝ` and `y : H`, `x ↦ almostBilinearGame ε x y` is `ε`-strongly convex. -/
theorem strongConvexOn_almostBilinearGame_fst (ε : ℝ) (y : H) :
    StrongConvexOn Set.univ ε (fun x : H ↦ almostBilinearGame ε x y) := by
  rw [strongConvexOn_iff_convex]
  have hfun : (fun x : H ↦ almostBilinearGame ε x y - ε / 2 * ‖x‖ ^ 2) =
      fun x ↦ bilinearGame 1 x y + (-(ε / 2) * ‖y‖ ^ 2) := by
    funext x; simp only [almostBilinearGame, bilinearGame]; ring
  rw [hfun]
  exact ((isConvexConcave_bilinearGame (H := H) 1).convexOn_fst y).add
    (convexOn_const _ convex_univ)

/-- For every `ε : ℝ` and `x : H`, `y ↦ almostBilinearGame ε x y` is `ε`-strongly concave. -/
theorem strongConcaveOn_almostBilinearGame_snd (ε : ℝ) (x : H) :
    StrongConcaveOn Set.univ ε (fun y : H ↦ almostBilinearGame ε x y) := by
  rw [strongConcaveOn_iff_convex]
  have hfun : (fun y : H ↦ almostBilinearGame ε x y + ε / 2 * ‖y‖ ^ 2) =
      fun y ↦ (ε / 2) * ‖x‖ ^ 2 + bilinearGame 1 x y := by
    funext y; simp only [almostBilinearGame, bilinearGame]; ring
  rw [hfun]
  exact (concaveOn_const _ convex_univ).add
    ((isConvexConcave_bilinearGame (H := H) 1).concaveOn_snd x)

/-- For `0 ≤ ε`, `almostBilinearGame ε` is convex-concave. -/
theorem isConvexConcave_almostBilinearGame {ε : ℝ} (hε : 0 ≤ ε) :
    IsConvexConcave (almostBilinearGame ε (H := H)) :=
  ⟨fun y ↦ (strongConvexOn_almostBilinearGame_fst ε y).convexOn
      fun r ↦ mul_nonneg (div_nonneg hε zero_le_two) (sq_nonneg r),
    fun x ↦ (strongConcaveOn_almostBilinearGame_snd ε x).concaveOn
      fun r ↦ mul_nonneg (div_nonneg hε zero_le_two) (sq_nonneg r)⟩

private lemma bilinear_norm_sq_identity (R : ℝ) (dx dy : H) :
    ‖R • dy‖ ^ 2 + ‖-(R • dx)‖ ^ 2 = |R| ^ 2 * (‖dx‖ ^ 2 + ‖dy‖ ^ 2) := by
  simp only [norm_neg, ← real_inner_self_eq_norm_sq, real_inner_smul_left,
    real_inner_smul_right, sq_abs]
  ring

end PreHilbert

section CompleteHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma bilinearGame_eq_bilinearSaddleObj (R : ℝ) :
    bilinearGame R (H := H) =
      Optimization.bilinearSaddleObj (R • ContinuousLinearMap.id ℝ H) 0 0 0 := by
  funext x y
  simp only [bilinearGame, Optimization.bilinearSaddleObj_def, smul_apply,
    ContinuousLinearMap.id_apply, inner_zero_left, add_zero, zero_div, zero_mul, sub_zero,
    real_inner_smul_right]

omit [CompleteSpace H] in
private lemma almostBilinearGame_eq_bilinearSaddleObj (ε : ℝ) :
    almostBilinearGame ε (H := H) =
      Optimization.bilinearSaddleObj (ContinuousLinearMap.id ℝ H) 0 0 ε := by
  funext x y
  simp only [almostBilinearGame, Optimization.bilinearSaddleObj_def,
    ContinuousLinearMap.id_apply, inner_zero_left, add_zero]
  ring

/-- Primal partial gradient of `bilinearGame R`: `∇_x (R ⟪x, y⟫) = R • y`. -/
theorem hasGradientAt_bilinearGame_fst (R : ℝ) (x y : H) :
    HasGradientAt (fun x' ↦ bilinearGame R x' y) (R • y) x := by
  rw [bilinearGame_eq_bilinearSaddleObj]
  simpa using Optimization.hasGradientAt_bilinearSaddleObj_fst
    (R • ContinuousLinearMap.id ℝ H) 0 0 0 x y

/-- Dual partial gradient of `bilinearGame R`: `∇_y (R ⟪x, y⟫) = R • x`. -/
theorem hasGradientAt_bilinearGame_snd (R : ℝ) (x y : H) :
    HasGradientAt (fun y' ↦ bilinearGame R x y') (R • x) y := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have hfun : (fun y' : H ↦ bilinearGame R x y') = fun y' ↦ innerSL ℝ (R • x) y' := by
    funext y'; simp [bilinearGame]
  rw [hfun]; exact (innerSL ℝ (R • x)).hasFDerivAt

/-- Primal partial differentiability of `bilinearGame R`. -/
theorem differentiable_bilinearGame_fst (R : ℝ) (y : H) :
    Differentiable ℝ (fun x ↦ bilinearGame R x y) :=
  fun x ↦ (hasGradientAt_bilinearGame_fst R x y).differentiableAt

/-- Dual partial differentiability of `bilinearGame R`. -/
theorem differentiable_bilinearGame_snd (R : ℝ) (x : H) :
    Differentiable ℝ (fun y ↦ bilinearGame R x y) :=
  fun y ↦ (hasGradientAt_bilinearGame_snd R x y).differentiableAt

/-- Explicit formula for `saddleOperator (bilinearGame R)`: `G(x, y) = (R • y, -(R • x))`. -/
theorem saddleOperator_bilinearGame (R : ℝ) (z : WithLp 2 (H × H)) :
    saddleOperator (bilinearGame R) z = WithLp.toLp 2 (R • z.snd, -(R • z.fst)) :=
  saddleOperator_eq_toLp_of_hasGradientAt (hasGradientAt_bilinearGame_fst R z.fst z.snd)
    (hasGradientAt_bilinearGame_snd R z.fst z.snd)

/-- Explicit pair formula for `saddleOperator (bilinearGame R)` on `WithLp.toLp 2 (x, y)`. -/
theorem saddleOperator_bilinearGame_toLp (R : ℝ) (x y : H) :
    saddleOperator (bilinearGame R) (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (R • y, -(R • x)) :=
  eq_saddleOperator_of_hasGradientAt (hasGradientAt_bilinearGame_fst R x y)
    (hasGradientAt_bilinearGame_snd R x y)

/-- Exact Euclidean norm identity `‖G(z₁) - G(z₂)‖ = |R| * ‖z₁ - z₂‖` for `bilinearGame R`. -/
theorem norm_saddleOperator_bilinearGame_sub (R : ℝ) (z₁ z₂ : WithLp 2 (H × H)) :
    ‖saddleOperator (bilinearGame R) z₁ - saddleOperator (bilinearGame R) z₂‖ =
      |R| * ‖z₁ - z₂‖ := by
  have hfst : (saddleOperator (bilinearGame R) z₁ -
      saddleOperator (bilinearGame R) z₂).fst = R • (z₁.snd - z₂.snd) := by
    simp only [WithLp.sub_fst, saddleOperator_bilinearGame, WithLp.toLp_fst]
    exact (smul_sub R z₁.snd z₂.snd).symm
  have hsnd : (saddleOperator (bilinearGame R) z₁ -
      saddleOperator (bilinearGame R) z₂).snd = -(R • (z₁.fst - z₂.fst)) := by
    simp only [WithLp.sub_snd, saddleOperator_bilinearGame, WithLp.toLp_snd]
    rw [smul_sub]; abel
  have hsq : ‖saddleOperator (bilinearGame R) z₁ - saddleOperator (bilinearGame R) z₂‖ ^ 2 =
      (|R| * ‖z₁ - z₂‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd, bilinear_norm_sq_identity, mul_pow,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg R) (norm_nonneg _))).mp hsq

/-- For `0 ≤ R`, `bilinearGame R` is an `R`-smooth saddle function. -/
theorem isSmoothSaddleFunction_bilinearGame {R : ℝ} (hR : 0 ≤ R) :
    IsSmoothSaddleFunction R (bilinearGame R (H := H)) :=
  ⟨hR, differentiable_bilinearGame_fst R, differentiable_bilinearGame_snd R, fun z₁ z₂ ↦ by
    rw [norm_saddleOperator_bilinearGame_sub, abs_of_nonneg hR]⟩

/-- Sharpness of the smoothness constant `R` for `bilinearGame R` on any nontrivial Hilbert
space. -/
theorem not_isSmoothSaddleFunction_bilinearGame_of_lt [Nontrivial H] {R R' : ℝ} (hR : 0 ≤ R)
    (hRR' : R' < R) : ¬ IsSmoothSaddleFunction R' (bilinearGame R (H := H)) := by
  intro hsmooth; obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hle := hsmooth.norm_saddleOperator_sub_le (WithLp.toLp 2 (v, 0)) 0
  rw [norm_saddleOperator_bilinearGame_sub, abs_of_nonneg hR, sub_zero,
    WithLp.norm_toLp_fst] at hle
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  nlinarith

/-- Skew-symmetry of `saddleOperator (bilinearGame R)`: `⟪G(z₁) - G(z₂), z₁ - z₂⟫ = 0`. -/
theorem inner_saddleOperator_bilinearGame_sub_eq_zero (R : ℝ) (z₁ z₂ : WithLp 2 (H × H)) :
    inner ℝ (saddleOperator (bilinearGame R) z₁ - saddleOperator (bilinearGame R) z₂)
      (z₁ - z₂) = 0 := by
  have hop : saddleOperator (bilinearGame R (H := H)) =
      Optimization.bilinearSaddleOp (R • ContinuousLinearMap.id ℝ H) 0 0 0 := by
    rw [bilinearGame_eq_bilinearSaddleObj]
    exact (Optimization.saddleOperator_bilinearSaddleObj_witness
      (R • ContinuousLinearMap.id ℝ H) 0 0 le_rfl).1
  rw [hop]
  simpa using Optimization.inner_bilinearSaddleOp_sub
    (R • ContinuousLinearMap.id ℝ H) 0 0 0 z₁ z₂

/-- On any nontrivial Hilbert space `H`, `saddleOperator (bilinearGame R)` is not strictly
monotone on `Set.univ`. -/
theorem not_isStrictlyMonotoneOperatorOn_univ_saddleOperator_bilinearGame [Nontrivial H] (R : ℝ) :
    ¬ GameTheory.IsStrictlyMonotoneOperatorOn Set.univ
        (saddleOperator (bilinearGame R (H := H))) := by
  intro hstrict; obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hne : (WithLp.toLp 2 (v, (0 : H))) ≠ 0 := by
    intro heq; apply hv; simpa using congrArg WithLp.fst heq
  have hpos := hstrict (WithLp.toLp 2 (v, 0)) (mem_univ _) 0 (mem_univ _) hne
  rw [inner_saddleOperator_bilinearGame_sub_eq_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For `R ≠ 0`, `(0, 0)` is the unique global saddle point of `bilinearGame R`. -/
theorem isSaddlePointOn_univ_bilinearGame_iff {R : ℝ} (hR : R ≠ 0) {x y : H} :
    IsSaddlePointOn Set.univ Set.univ (bilinearGame R) x y ↔ x = 0 ∧ y = 0 := by
  rw [isSaddlePointOn_univ_toLp_iff_saddleOperator_eq_zero (isConvexConcave_bilinearGame R)
      (differentiable_bilinearGame_fst R) (differentiable_bilinearGame_snd R),
    saddleOperator_bilinearGame_toLp, WithLp.ext_iff, Prod.ext_iff]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.zero_fst, WithLp.zero_snd, neg_eq_zero,
    smul_eq_zero, hR, false_or]
  exact and_comm

/-- Existence and uniqueness of the global saddle point `0` for `bilinearGame R` (`0 < R`). -/
theorem existsUnique_saddlePoint_bilinearGame {R : ℝ} (hR : 0 < R) :
    ∃! z : WithLp 2 (H × H),
      IsSaddlePointOn Set.univ Set.univ (bilinearGame R) (WithLp.ofLp z).1 (WithLp.ofLp z).2 := by
  refine ⟨0, (isSaddlePointOn_univ_bilinearGame_iff hR.ne').mpr ⟨rfl, rfl⟩, fun z hz ↦ ?_⟩
  obtain ⟨hx, hy⟩ := (isSaddlePointOn_univ_bilinearGame_iff hR.ne').mp hz
  exact WithLp.ofLp_injective 2 (Prod.ext hx hy)

/-- Primal partial gradient of `almostBilinearGame ε`: `∇_x f_ε(x, y) = ε • x + y`. -/
theorem hasGradientAt_almostBilinearGame_fst (ε : ℝ) (x y : H) :
    HasGradientAt (fun x' ↦ almostBilinearGame ε x' y) (ε • x + y) x := by
  rw [almostBilinearGame_eq_bilinearSaddleObj, add_comm]
  simpa using Optimization.hasGradientAt_bilinearSaddleObj_fst
    (ContinuousLinearMap.id ℝ H) 0 0 ε x y

/-- Dual partial gradient of `almostBilinearGame ε`: `∇_y f_ε(x, y) = x - ε • y`. -/
theorem hasGradientAt_almostBilinearGame_snd (ε : ℝ) (x y : H) :
    HasGradientAt (fun y' ↦ almostBilinearGame ε x y') (x - ε • y) y := by
  rw [almostBilinearGame_eq_bilinearSaddleObj]
  have hg := Optimization.hasGradientAt_bilinearSaddleObj_snd
    (ContinuousLinearMap.id ℝ H) 0 0 ε x y
  rw [ContinuousLinearMap.adjoint_id] at hg
  simpa using hg

/-- Primal partial differentiability of `almostBilinearGame ε`. -/
theorem differentiable_almostBilinearGame_fst (ε : ℝ) (y : H) :
    Differentiable ℝ (fun x ↦ almostBilinearGame ε x y) :=
  fun x ↦ (hasGradientAt_almostBilinearGame_fst ε x y).differentiableAt

/-- Dual partial differentiability of `almostBilinearGame ε`. -/
theorem differentiable_almostBilinearGame_snd (ε : ℝ) (x : H) :
    Differentiable ℝ (fun y ↦ almostBilinearGame ε x y) :=
  fun y ↦ (hasGradientAt_almostBilinearGame_snd ε x y).differentiableAt

/-- Explicit formula for `saddleOperator (almostBilinearGame ε)`:
`G_ε(x, y) = (ε • x + y, ε • y - x)`. -/
theorem saddleOperator_almostBilinearGame (ε : ℝ) (z : WithLp 2 (H × H)) :
    saddleOperator (almostBilinearGame ε) z =
      WithLp.toLp 2 (ε • z.fst + z.snd, ε • z.snd - z.fst) := by
  rw [saddleOperator_eq_toLp_of_hasGradientAt
      (hasGradientAt_almostBilinearGame_fst ε z.fst z.snd)
      (hasGradientAt_almostBilinearGame_snd ε z.fst z.snd), neg_sub]

/-- Explicit pair formula for `saddleOperator (almostBilinearGame ε)` on `WithLp.toLp 2 (x, y)`. -/
theorem saddleOperator_almostBilinearGame_toLp (ε : ℝ) (x y : H) :
    saddleOperator (almostBilinearGame ε) (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (ε • x + y, ε • y - x) :=
  saddleOperator_almostBilinearGame ε (WithLp.toLp 2 (x, y))

private lemma saddleOperator_almostBilinearGame_eq_bilinearSaddleOp (ε : ℝ) :
    saddleOperator (almostBilinearGame ε (H := H)) =
      Optimization.bilinearSaddleOp (ContinuousLinearMap.id ℝ H) 0 0 ε := by
  funext z; rw [saddleOperator_almostBilinearGame]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp [Optimization.bilinearSaddleOp_fst, add_comm]
  · simp [Optimization.bilinearSaddleOp_snd, ContinuousLinearMap.adjoint_id, sub_eq_neg_add]

/-- Exact scaled-isometry identity `‖G_ε(z₁) - G_ε(z₂)‖ = √(1 + ε²) * ‖z₁ - z₂‖`. -/
theorem norm_saddleOperator_almostBilinearGame_sub (ε : ℝ) (z₁ z₂ : WithLp 2 (H × H)) :
    ‖saddleOperator (almostBilinearGame ε) z₁ - saddleOperator (almostBilinearGame ε) z₂‖ =
      Real.sqrt (1 + ε ^ 2) * ‖z₁ - z₂‖ := by
  rw [saddleOperator_almostBilinearGame_eq_bilinearSaddleOp]
  have hsq : ‖Optimization.bilinearSaddleOp (ContinuousLinearMap.id ℝ H) 0 0 ε z₁ -
      Optimization.bilinearSaddleOp (ContinuousLinearMap.id ℝ H) 0 0 ε z₂‖ ^ 2 =
        (Real.sqrt (1 + ε ^ 2) * ‖z₁ - z₂‖) ^ 2 := by
    rw [Optimization.norm_bilinearSaddleOp_sub_sq_eq, mul_pow, Real.sq_sqrt (by positivity),
      WithLp.prod_norm_sq_eq_of_L2]
    simp [ContinuousLinearMap.adjoint_id]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- For every `ε : ℝ`, `almostBilinearGame ε` is `√(1 + ε²)`-smooth. -/
theorem isSmoothSaddleFunction_almostBilinearGame (ε : ℝ) :
    IsSmoothSaddleFunction (Real.sqrt (1 + ε ^ 2)) (almostBilinearGame ε (H := H)) :=
  ⟨Real.sqrt_nonneg _, differentiable_almostBilinearGame_fst ε,
    differentiable_almostBilinearGame_snd ε, fun z₁ z₂ ↦ by
      rw [norm_saddleOperator_almostBilinearGame_sub]⟩

/-- For `0 ≤ ε`, `almostBilinearGame ε` is `(1 + ε)`-smooth since `√(1 + ε²) ≤ 1 + ε`. -/
theorem isSmoothSaddleFunction_one_add_almostBilinearGame {ε : ℝ} (hε : 0 ≤ ε) :
    IsSmoothSaddleFunction (1 + ε) (almostBilinearGame ε (H := H)) := by
  refine (isSmoothSaddleFunction_almostBilinearGame ε).mono ?_
  calc Real.sqrt (1 + ε ^ 2) ≤ Real.sqrt ((1 + ε) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 1 + ε := Real.sqrt_sq (by linarith)

/-- Exact dissipation identity `⟪G_ε(z₁) - G_ε(z₂), z₁ - z₂⟫ = ε * ‖z₁ - z₂‖²`. -/
theorem inner_saddleOperator_almostBilinearGame_sub (ε : ℝ) (z₁ z₂ : WithLp 2 (H × H)) :
    inner ℝ (saddleOperator (almostBilinearGame ε) z₁ - saddleOperator (almostBilinearGame ε) z₂)
      (z₁ - z₂) = ε * ‖z₁ - z₂‖ ^ 2 := by
  rw [saddleOperator_almostBilinearGame_eq_bilinearSaddleOp]
  exact Optimization.inner_bilinearSaddleOp_sub (ContinuousLinearMap.id ℝ H) 0 0 ε z₁ z₂

/-- `saddleOperator (almostBilinearGame ε)` is `ε`-strongly monotone on `Set.univ`. -/
theorem isStronglyMonotoneOperatorOn_univ_almostBilinearGame (ε : ℝ) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ ε
      (saddleOperator (almostBilinearGame ε (H := H))) :=
  fun z₁ _ z₂ _ ↦ (inner_saddleOperator_almostBilinearGame_sub ε z₁ z₂).ge

/-- For every `0 ≤ ε`, `(0, 0)` is the unique global saddle point of `almostBilinearGame ε`. -/
theorem isSaddlePointOn_univ_almostBilinearGame_iff {ε : ℝ} (hε : 0 ≤ ε) {x y : H} :
    IsSaddlePointOn Set.univ Set.univ (almostBilinearGame ε) x y ↔ x = 0 ∧ y = 0 := by
  rw [almostBilinearGame_eq_bilinearSaddleObj,
    Optimization.isSaddlePointOn_univ_iff_bilinearSaddleOp_eq_zero
      (ContinuousLinearMap.id ℝ H) 0 0 hε,
    ← saddleOperator_almostBilinearGame_eq_bilinearSaddleOp,
    saddleOperator_almostBilinearGame_toLp, WithLp.ext_iff, Prod.ext_iff]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.zero_fst, WithLp.zero_snd]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have hx : (1 + ε ^ 2) • x = 0 := by
    have hcomb := congrArg (fun u ↦ ε • u) h1
    simp only [smul_add, smul_smul, smul_zero] at hcomb
    have hsub := congrArg₂ (· - ·) hcomb h2
    simp only [sub_self] at hsub
    convert hsub using 1; rw [add_smul, one_smul, sq]; abel
  have hx0 : x = 0 := (smul_eq_zero.mp hx).resolve_left (by positivity)
  exact ⟨hx0, by simpa [hx0] using h1⟩

/-- Existence and uniqueness of the global saddle point `0` for `almostBilinearGame ε` (`0 ≤ ε`). -/
theorem existsUnique_saddlePoint_almostBilinearGame {ε : ℝ} (hε : 0 ≤ ε) :
    ∃! z : WithLp 2 (H × H),
      IsSaddlePointOn Set.univ Set.univ (almostBilinearGame ε) (WithLp.ofLp z).1
        (WithLp.ofLp z).2 := by
  refine ⟨0, (isSaddlePointOn_univ_almostBilinearGame_iff hε).mpr ⟨rfl, rfl⟩, fun z hz ↦ ?_⟩
  obtain ⟨hx, hy⟩ := (isSaddlePointOn_univ_almostBilinearGame_iff hε).mp hz
  exact WithLp.ofLp_injective 2 (Prod.ext hx hy)

end CompleteHilbert

section EuclideanBenchmarks

/-- Finite-dimensional Euclidean benchmark package for `bilinearGame R` on
`SaddlePointSpace n n`. -/
theorem bilinearGame_saddlePointSpace_witness (n : ℕ) {R : ℝ} (hR : 0 < R) :
    IsConvexConcave (bilinearGame R (H := EuclideanSpace ℝ (Fin n))) ∧
      IsSmoothSaddleFunction R (bilinearGame R (H := EuclideanSpace ℝ (Fin n))) ∧
      (∀ z₁ z₂ : SaddlePointSpace n n,
        inner ℝ (saddleOperator (bilinearGame R) z₁ - saddleOperator (bilinearGame R) z₂)
          (z₁ - z₂) = 0) ∧
      ∃! z : SaddlePointSpace n n,
        IsSaddlePointOn Set.univ Set.univ (bilinearGame R) (WithLp.ofLp z).1
          (WithLp.ofLp z).2 :=
  ⟨isConvexConcave_bilinearGame R, isSmoothSaddleFunction_bilinearGame hR.le,
    inner_saddleOperator_bilinearGame_sub_eq_zero R, existsUnique_saddlePoint_bilinearGame hR⟩

/-- Finite-dimensional Euclidean benchmark package for `almostBilinearGame ε` (`0 ≤ ε`) on
`SaddlePointSpace n n`. -/
theorem almostBilinearGame_saddlePointSpace_witness (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsConvexConcave (almostBilinearGame ε (H := EuclideanSpace ℝ (Fin n))) ∧
      IsSmoothSaddleFunction (Real.sqrt (1 + ε ^ 2))
        (almostBilinearGame ε (H := EuclideanSpace ℝ (Fin n))) ∧
      IsSmoothSaddleFunction (1 + ε)
        (almostBilinearGame ε (H := EuclideanSpace ℝ (Fin n))) ∧
      GameTheory.IsStronglyMonotoneOperatorOn Set.univ ε
        (saddleOperator (almostBilinearGame ε (H := EuclideanSpace ℝ (Fin n)))) ∧
      ∃! z : SaddlePointSpace n n,
        IsSaddlePointOn Set.univ Set.univ (almostBilinearGame ε) (WithLp.ofLp z).1
          (WithLp.ofLp z).2 :=
  ⟨isConvexConcave_almostBilinearGame hε,
    isSmoothSaddleFunction_almostBilinearGame ε,
    isSmoothSaddleFunction_one_add_almostBilinearGame hε,
    isStronglyMonotoneOperatorOn_univ_almostBilinearGame ε,
    existsUnique_saddlePoint_almostBilinearGame hε⟩

end EuclideanBenchmarks

end BenchmarkWitnesses

end Papers.arxiv_2506_07290

end
