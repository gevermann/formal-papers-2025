module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiyan Hu, Titus Parker, Connor Phillips, Yifa Yu, "Accelerating a Linear Programming Algorithm on
AMD GPUs", arXiv:2508.16806 (v1), https://arxiv.org/abs/2508.16806v1. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Data.EReal.Operations

/-!
# General Linear Programming Formulation and Lagrangian Dual Derivation

Lean 4 formalization of Chapter 2, Sections 2.1–2.2, and Appendix B of Xiyan Hu, Titus Parker,
Connor Phillips, and Yifa Yu,
*Accelerating a Linear Programming Algorithm on AMD GPUs* (`arXiv:2508.16806v1`,
`{chapter2.tex,appendixB.tex}`).

## Main declarations

- **Notation and operators**: `posPart`, `negPart`, `posPart_add_negPart`,
  `inner_posPart_negPart_eq_zero`, `matrixToEuclideanCLM`, `adjoint_matrixToEuclideanCLM`,
  `sumLeft`, `sumRight`, `sumCombine`.
- **General LP problem and feasibility**: `GeneralLP`, `GeneralLP.stackedMatrix`, `GeneralLP.rhs`,
  `GeneralLP.primalBox`, `GeneralLP.dualBox`, `IsPrimalFeasible`, `primalObj`, `dualConeSet`,
  `IsDualFeasible`, `dualBoundTerm`, `dualObj`.
- **Lagrangian duality (Appendix B)**: `lpLagrangian`, `lpDualFun`, `lpDualFun_eq_dualObj`,
  `lpDualFun_eq_bot_of_not_mem_dualCone`, `lpDualFun_ne_bot_iff`.
- **Weak duality, optimality, complementary slackness, and saddle points**:
  `primalObj_sub_dualObj_eq`, `lp_weak_duality`, `IsPrimalOptimal`, `IsDualOptimal`,
  `IsPrimalDualOptimal`, `IsComplementarySlack`, `isPrimalDualOptimal_iff_complementarySlackness`,
  `IsLagrangianSaddlePoint`, `isPrimalDualOptimal_iff_isLagrangianSaddlePoint`,
  `lp_strong_duality_of_saddlePoint`.
- **Two-dimensional concrete witnesses**: `fin2MixedLP`, `exists_fin2_primalDualOptimal`,
  `exists_fin2_infeasible_witnesses`, `exists_fin2_empty_primalBox_lpDualFun_eq_top`.

## Source correspondence

Anchored to `arXiv:2508.16806v1` (`{chapter2.tex,appendixB.tex}`):
- **Chapter 2, §2.1 (`chapter2.tex`, Notation)**: `posPart`, `negPart`, `posPart_add_negPart`,
  `posPart_nonneg`, `negPart_nonpos`, `inner_posPart_negPart_eq_zero`,
  `norm_sq_eq_norm_posPart_sq_add_norm_negPart_sq`, `posPart_eq_extendedEuclideanBoxProj`,
  `negPart_eq_extendedEuclideanBoxProj`, `matrixToEuclideanCLM`, `matrixToEuclideanCLM_apply`,
  `adjoint_matrixToEuclideanCLM`, `norm_matrixToEuclideanCLM_transpose`,
  `sumLeft`, `sumRight`, `sumCombine`.
- **Chapter 2, §2.2 (`chapter2.tex`)**: `GeneralLP`, `GeneralLP.stackedMatrix`,
  `GeneralLP.rhs`, `GeneralLP.primalBox`, `GeneralLP.dualLower`, `GeneralLP.dualUpper`,
  `GeneralLP.dualBox`, `GeneralLP.mem_dualBox_iff`, `GeneralLP.isExtendedBox_dualBox`,
  `IsPrimalFeasible`, `primalObj`, `dualConeSet`, `mem_dualConeSet_iff`, `IsDualFeasible`,
  `dualBoundTerm`, `dualObj`, `dualObj_of_finite_bounds`.
- **Appendix B (`appendixB.tex`)**: `lpLagrangian`,
  `lpLagrangian_eq_split`, `lpLagrangian_eq_add_inner_sub_adjoint`, `lpDualFun`,
  `lpDualFun_eq_dualObj`, `lpDualFun_eq_bot_of_not_mem_dualCone`, `lpDualFun_ne_bot_iff`,
  `primalObj_sub_dualObj_eq`, `lp_weak_duality`, `IsPrimalOptimal`, `IsDualOptimal`,
  `IsPrimalDualOptimal`, `isPrimalDualOptimal_of_eq`, `isPrimalDualOptimal_iff_feasible_and_eq`,
  `IsComplementarySlack`, `isPrimalDualOptimal_iff_complementarySlackness`,
  `IsLagrangianSaddlePoint`, `isPrimalDualOptimal_iff_isLagrangianSaddlePoint`,
  `lp_strong_duality_of_saddlePoint`, `Fin 2` witnesses.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2508_16806

/-! ### Section 2.1: Vector Parts, Product Splits, and Matrix Spectral Operator -/

section Notation

section PosNegParts

variable {ι : Type*}

/-- Positive part `v⁺` of a Euclidean vector `v`, given coordinatewise by `max 0 (v i)`. -/
def posPart (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ max 0 (v i)
theorem posPart_def (v : EuclideanSpace ℝ ι) : posPart v = WithLp.toLp 2 fun i ↦ max 0 (v i) :=
  rfl
@[simp, grind =] theorem posPart_apply (v : EuclideanSpace ℝ ι) (i : ι) :
    posPart v i = max 0 (v i) := rfl

/-- Negative part `v⁻` of a Euclidean vector `v`, given coordinatewise by `min 0 (v i)`. -/
def negPart (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ min 0 (v i)
theorem negPart_def (v : EuclideanSpace ℝ ι) : negPart v = WithLp.toLp 2 fun i ↦ min 0 (v i) :=
  rfl
@[simp, grind =] theorem negPart_apply (v : EuclideanSpace ℝ ι) (i : ι) :
    negPart v i = min 0 (v i) := rfl

/-- Every Euclidean vector decomposes as `posPart v + negPart v = v`. -/
theorem posPart_add_negPart (v : EuclideanSpace ℝ ι) : posPart v + negPart v = v := by
  ext i; exact (max_add_min 0 (v i)).trans (zero_add (v i))

/-- Every coordinate of `posPart v` is nonnegative. -/
theorem posPart_nonneg (v : EuclideanSpace ℝ ι) (i : ι) : 0 ≤ posPart v i := le_max_left 0 (v i)

/-- Every coordinate of `negPart v` is nonpositive. -/
theorem negPart_nonpos (v : EuclideanSpace ℝ ι) (i : ι) : negPart v i ≤ 0 := min_le_left 0 (v i)

/-- Positive part coincides with projection onto `[0, ∞)^ι`. -/
theorem posPart_eq_extendedEuclideanBoxProj (v : EuclideanSpace ℝ ι) :
    posPart v =
      BoxProjection.extendedEuclideanBoxProj (fun _ : ι ↦ (0 : EReal)) (fun _ ↦ ⊤) v := by
  ext i; rw [posPart_apply, BoxProjection.extendedEuclideanBoxProj_apply,
    BoxProjection.extendedScalarBoxProj_zero_top, max_comm]

/-- Negative part coincides with projection onto `(-∞, 0]^ι`. -/
theorem negPart_eq_extendedEuclideanBoxProj (v : EuclideanSpace ℝ ι) :
    negPart v =
      BoxProjection.extendedEuclideanBoxProj (fun _ : ι ↦ ⊥) (fun _ ↦ (0 : EReal)) v := by
  ext i; rw [negPart_apply, BoxProjection.extendedEuclideanBoxProj_apply, ← EReal.coe_zero,
    BoxProjection.extendedScalarBoxProj_bot_coe, min_comm]

/-- Orthogonality of `posPart v` and `negPart v` in `EuclideanSpace ℝ ι`. -/
theorem inner_posPart_negPart_eq_zero [Fintype ι] (v : EuclideanSpace ℝ ι) :
    inner ℝ (posPart v) (negPart v) = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, posPart_apply, negPart_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases le_total 0 (v i) with hi | hi
  · rw [min_eq_left hi, zero_mul]
  · rw [max_eq_left hi, mul_zero]

/-- Pythagorean identity `‖v‖ ^ 2 = ‖posPart v‖ ^ 2 + ‖negPart v‖ ^ 2`. -/
theorem norm_sq_eq_norm_posPart_sq_add_norm_negPart_sq [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ‖v‖ ^ 2 = ‖posPart v‖ ^ 2 + ‖negPart v‖ ^ 2 := by
  conv_lhs => rw [← posPart_add_negPart v]
  rw [norm_add_sq_real, inner_posPart_negPart_eq_zero]; ring

end PosNegParts

section SumSplit

variable {ι₁ ι₂ : Type*}

/-- Left block restriction `y_{1:m₁}` of a vector `y` on `ι₁ ⊕ ι₂`. -/
def sumLeft (y : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) : EuclideanSpace ℝ ι₁ :=
  WithLp.toLp 2 fun i ↦ y (.inl i)
@[simp, grind =] theorem sumLeft_apply (y : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) (i : ι₁) :
    sumLeft y i = y (.inl i) := rfl

/-- Right block restriction of a vector `y` on `ι₁ ⊕ ι₂`. -/
def sumRight (y : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) : EuclideanSpace ℝ ι₂ :=
  WithLp.toLp 2 fun j ↦ y (.inr j)
@[simp, grind =] theorem sumRight_apply (y : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) (j : ι₂) :
    sumRight y j = y (.inr j) := rfl

/-- Block concatenation `(y₁, y₂)` in `EuclideanSpace ℝ (ι₁ ⊕ ι₂)`. -/
def sumCombine (y₁ : EuclideanSpace ℝ ι₁) (y₂ : EuclideanSpace ℝ ι₂) :
    EuclideanSpace ℝ (ι₁ ⊕ ι₂) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ y₁ i) (fun j ↦ y₂ j))
@[simp, grind =] theorem sumCombine_apply_inl (y₁ : EuclideanSpace ℝ ι₁)
    (y₂ : EuclideanSpace ℝ ι₂) (i : ι₁) : sumCombine y₁ y₂ (.inl i) = y₁ i := rfl
@[simp, grind =] theorem sumCombine_apply_inr (y₁ : EuclideanSpace ℝ ι₁)
    (y₂ : EuclideanSpace ℝ ι₂) (j : ι₂) : sumCombine y₁ y₂ (.inr j) = y₂ j := rfl
@[simp] theorem sumCombine_sumLeft_sumRight (y : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) :
    sumCombine (sumLeft y) (sumRight y) = y := by ext k; cases k <;> rfl

/-- Inner product splitting on `EuclideanSpace ℝ (ι₁ ⊕ ι₂)`. -/
theorem inner_sum_eq_add [Fintype ι₁] [Fintype ι₂] (u v : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) :
    inner ℝ u v = inner ℝ (sumLeft u) (sumLeft v) + inner ℝ (sumRight u) (sumRight v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sumLeft_apply, sumRight_apply]
  exact Fintype.sum_sum_type _

end SumSplit

section MatrixOperator

variable {r c : Type*} [Fintype r] [Fintype c]

/-- Continuous linear map `EuclideanSpace ℝ c →L[ℝ] EuclideanSpace ℝ r` represented by
`M : Matrix r c ℝ`; its operator norm `‖matrixToEuclideanCLM M‖` is the `ℓ₂` spectral norm. -/
def matrixToEuclideanCLM (M : Matrix r c ℝ) : EuclideanSpace ℝ c →L[ℝ] EuclideanSpace ℝ r :=
  LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ (r → ℝ)).symm.toLinearMap.comp
    (M.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (c → ℝ)).toLinearMap))
theorem matrixToEuclideanCLM_def (M : Matrix r c ℝ) :
    matrixToEuclideanCLM M = LinearMap.toContinuousLinearMap
      ((WithLp.linearEquiv 2 ℝ (r → ℝ)).symm.toLinearMap.comp
        (M.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (c → ℝ)).toLinearMap)) := rfl

/-- Coordinatewise formula `(matrixToEuclideanCLM M x) i = ∑ j, M i j * x j`. -/
@[simp, grind =] theorem matrixToEuclideanCLM_apply (M : Matrix r c ℝ)
    (x : EuclideanSpace ℝ c) (i : r) : matrixToEuclideanCLM M x i = ∑ j : c, M i j * x j := rfl
theorem ofLp_matrixToEuclideanCLM (M : Matrix r c ℝ) (x : EuclideanSpace ℝ c) :
    WithLp.ofLp (matrixToEuclideanCLM M x) = M *ᵥ WithLp.ofLp x := rfl
theorem coe_matrixToEuclideanCLM_eq_toEuclideanLin [DecidableEq c] (M : Matrix r c ℝ) :
    (matrixToEuclideanCLM M : EuclideanSpace ℝ c →ₗ[ℝ] EuclideanSpace ℝ r) =
      Matrix.toEuclideanLin M := by ext x i; rfl

/-- The Hilbert-space adjoint of `matrixToEuclideanCLM M` is `matrixToEuclideanCLM Mᵀ`. -/
@[simp] theorem adjoint_matrixToEuclideanCLM (M : Matrix r c ℝ) :
    ContinuousLinearMap.adjoint (matrixToEuclideanCLM M) = matrixToEuclideanCLM Mᵀ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (matrixToEuclideanCLM Mᵀ)
    (matrixToEuclideanCLM M)).mpr fun y x ↦ ?_).symm
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matrixToEuclideanCLM_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- The transpose preserves the `ℓ₂` spectral norm of a matrix. -/
theorem norm_matrixToEuclideanCLM_transpose (M : Matrix r c ℝ) :
    ‖matrixToEuclideanCLM Mᵀ‖ = ‖matrixToEuclideanCLM M‖ := by
  rw [← adjoint_matrixToEuclideanCLM, ContinuousLinearMap.adjoint.norm_map]

end MatrixOperator

end Notation

/-! ### Section 2.2: General Linear Programming Formulation -/

/-- General linear program data in dimensions `(m₁, m₂, n)`:
minimize `cᵀ x` subject to `G x ≥ h`, `A x = b`, and box bounds `l ≤ x ≤ u`.
Non-degeneracy of the box (`l ≤ u`, `l_i ≠ ⊤`, `u_i ≠ ⊥`) is expressed via
`BoxProjection.IsExtendedBox P.l P.u`. -/
@[ext] structure GeneralLP (m₁ m₂ n : ℕ) where
  /-- Inequality constraint matrix `G ∈ ℝ^{m₁ × n}` for `G x ≥ h`. -/
  G : Matrix (Fin m₁) (Fin n) ℝ
  /-- Equality constraint matrix `A ∈ ℝ^{m₂ × n}` for `A x = b`. -/
  A : Matrix (Fin m₂) (Fin n) ℝ
  /-- Primal objective cost vector `c ∈ ℝⁿ`. -/
  c : EuclideanSpace ℝ (Fin n)
  /-- Inequality right-hand side `h ∈ ℝ^{m₁}`. -/
  h : EuclideanSpace ℝ (Fin m₁)
  /-- Equality right-hand side `b ∈ ℝ^{m₂}`. -/
  b : EuclideanSpace ℝ (Fin m₂)
  /-- Coordinatewise extended-real lower bounds `l : Fin n → EReal`. -/
  l : Fin n → EReal
  /-- Coordinatewise extended-real upper bounds `u : Fin n → EReal`. -/
  u : Fin n → EReal

namespace GeneralLP

section BundledData

variable {m₁ m₂ n : ℕ} (P : GeneralLP m₁ m₂ n)

/-- Stacked constraint matrix `K' = (G; A)` on `Fin m₁ ⊕ Fin m₂`. -/
def stackedMatrix : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n) ℝ := Matrix.of (Sum.elim P.G P.A)
theorem stackedMatrix_def : P.stackedMatrix = Matrix.of (Sum.elim P.G P.A) := rfl
@[simp, grind =]
theorem stackedMatrix_inl (i : Fin m₁) (j : Fin n) : P.stackedMatrix (.inl i) j = P.G i j := rfl
@[simp, grind =]
theorem stackedMatrix_inr (i : Fin m₂) (j : Fin n) : P.stackedMatrix (.inr i) j = P.A i j := rfl
@[simp] theorem sumLeft_matrixToEuclideanCLM_stackedMatrix (x : EuclideanSpace ℝ (Fin n)) :
    sumLeft (matrixToEuclideanCLM P.stackedMatrix x) = matrixToEuclideanCLM P.G x := by
  ext i; simp
@[simp] theorem sumRight_matrixToEuclideanCLM_stackedMatrix (x : EuclideanSpace ℝ (Fin n)) :
    sumRight (matrixToEuclideanCLM P.stackedMatrix x) = matrixToEuclideanCLM P.A x := by
  ext j; simp

/-- Stacked right-hand side vector `q = (h; b)` in `EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)`. -/
def rhs : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ P.h i) (fun j ↦ P.b j))
theorem rhs_def :
    P.rhs = WithLp.toLp 2 (Sum.elim (fun i ↦ P.h i) (fun j ↦ P.b j)) := rfl
@[simp] theorem sumLeft_rhs : sumLeft P.rhs = P.h := by ext i; rfl
@[simp] theorem sumRight_rhs : sumRight P.rhs = P.b := by ext j; rfl
@[simp, grind =] theorem rhs_inl (i : Fin m₁) : P.rhs (.inl i) = P.h i := rfl
@[simp, grind =] theorem rhs_inr (j : Fin m₂) : P.rhs (.inr j) = P.b j := rfl

/-- Adjoint identity `K'ᵀ y = Gᵀ y_{ineq} + Aᵀ y_{eq}`. -/
theorem adjoint_stackedMatrix_apply (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    (matrixToEuclideanCLM P.stackedMatrix).adjoint y =
      (matrixToEuclideanCLM P.G).adjoint (sumLeft y) +
        (matrixToEuclideanCLM P.A).adjoint (sumRight y) := by
  rw [adjoint_matrixToEuclideanCLM, adjoint_matrixToEuclideanCLM, adjoint_matrixToEuclideanCLM]
  ext k; simp only [PiLp.add_apply, matrixToEuclideanCLM_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, stackedMatrix_inl, stackedMatrix_inr, sumLeft_apply, sumRight_apply]

/-- Primal variable domain `X = {x ∈ ℝⁿ : l ≤ x ≤ u}`. -/
def primalBox : Set (EuclideanSpace ℝ (Fin n)) := BoxProjection.extendedBox P.l P.u
theorem primalBox_def : P.primalBox = BoxProjection.extendedBox P.l P.u := rfl
@[simp, grind =] theorem mem_primalBox_iff {x : EuclideanSpace ℝ (Fin n)} : x ∈ P.primalBox ↔
    ∀ i, x i ∈ BoxProjection.extendedScalarInterval (P.l i) (P.u i) := Iff.rfl
theorem convex_primalBox : Convex ℝ P.primalBox := BoxProjection.convex_extendedBox P.l P.u
theorem isClosed_primalBox : IsClosed P.primalBox := BoxProjection.isClosed_extendedBox P.l P.u
theorem primalBox_nonempty_iff : P.primalBox.Nonempty ↔ BoxProjection.IsExtendedBox P.l P.u :=
  BoxProjection.nonempty_extendedBox_iff

/-- Dual lower bounds on `Fin m₁ ⊕ Fin m₂`: `0` on inequality coordinates, `⊥` on equalities. -/
def dualLower (_ : GeneralLP m₁ m₂ n) : Fin m₁ ⊕ Fin m₂ → EReal :=
  Sum.elim (fun _ ↦ (0 : EReal)) (fun _ ↦ ⊥)

/-- Dual upper bounds on `Fin m₁ ⊕ Fin m₂`: `⊤` in every coordinate. -/
def dualUpper (_ : GeneralLP m₁ m₂ n) : Fin m₁ ⊕ Fin m₂ → EReal := fun _ ↦ ⊤

/-- Dual multiplier domain `Y = {y ∈ ℝ^{m₁ + m₂} : y_{1:m₁} ≥ 0}`. -/
def dualBox : Set (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :=
  BoxProjection.extendedBox P.dualLower P.dualUpper
theorem dualBox_def : P.dualBox = BoxProjection.extendedBox P.dualLower P.dualUpper := rfl

/-- Membership characterization for `GeneralLP.dualBox`: `y ∈ P.dualBox ↔ ∀ i, 0 ≤ y (.inl i)`. -/
@[simp, grind =] theorem mem_dualBox_iff {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} :
    y ∈ P.dualBox ↔ ∀ i : Fin m₁, 0 ≤ y (.inl i) := by
  simp only [dualBox_def, BoxProjection.mem_extendedBox_iff, Sum.forall, dualLower, dualUpper,
    Sum.elim_inl, Sum.elim_inr, ← EReal.coe_zero, Set.mem_Ici, Set.mem_univ, implies_true,
    and_true, BoxProjection.extendedScalarInterval_coe_top_eq_Ici,
    BoxProjection.extendedScalarInterval_bot_top_eq_univ]

/-- The dual multiplier bounds `(P.dualLower, P.dualUpper)` always form a valid extended box. -/
theorem isExtendedBox_dualBox : BoxProjection.IsExtendedBox P.dualLower P.dualUpper := by
  rintro (i | j)
  · exact ⟨le_top, EReal.coe_ne_top 0, top_ne_bot⟩
  · exact ⟨bot_le, bot_ne_top, top_ne_bot⟩

theorem convex_dualBox : Convex ℝ P.dualBox :=
  BoxProjection.convex_extendedBox P.dualLower P.dualUpper
theorem isClosed_dualBox : IsClosed P.dualBox :=
  BoxProjection.isClosed_extendedBox P.dualLower P.dualUpper
theorem dualBox_nonempty : P.dualBox.Nonempty :=
  BoxProjection.nonempty_extendedBox_iff.mpr P.isExtendedBox_dualBox

end BundledData

end GeneralLP

section PrimalDualDefinitions

variable {m₁ m₂ n : ℕ}

/-- Primal feasibility predicate for `GeneralLP`: `G x ≥ h`, `A x = b`, and `x ∈ P.primalBox`. -/
def IsPrimalFeasible (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, P.h i ≤ (matrixToEuclideanCLM P.G x) i) ∧
    matrixToEuclideanCLM P.A x = P.b ∧ x ∈ P.primalBox
@[simp, grind =] theorem isPrimalFeasible_iff {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} : IsPrimalFeasible P x ↔
      (∀ i, P.h i ≤ (matrixToEuclideanCLM P.G x) i) ∧
        matrixToEuclideanCLM P.A x = P.b ∧ x ∈ P.primalBox := Iff.rfl

/-- Primal objective value `cᵀ x = ⟪P.c, x⟫_ℝ`. -/
def primalObj (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) : ℝ := inner ℝ P.c x
theorem primalObj_def (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) :
    primalObj P x = inner ℝ P.c x := rfl

/-- Dual cone `Λ_i` associated to extended-real bounds `(l_i, u_i)`:
`{0}` if `l_i = -∞, u_i = +∞`; `ℝ⁻` if `l_i = -∞, u_i ∈ ℝ`;
`ℝ⁺` if `l_i ∈ ℝ, u_i = +∞`; and `ℝ` otherwise. -/
def dualConeSet {ι : Type*} (l u : ι → EReal) (i : ι) : Set ℝ :=
  match l i, u i with
  | ⊥, ⊤ => {0}
  | ⊥, (_ : ℝ) => Set.Iic 0
  | (_ : ℝ), ⊤ => Set.Ici 0
  | _, _ => Set.univ
theorem dualConeSet_def {ι : Type*} (l u : ι → EReal) (i : ι) :
    dualConeSet l u i =
      match l i, u i with
      | ⊥, ⊤ => {0}
      | ⊥, (_ : ℝ) => Set.Iic 0
      | (_ : ℝ), ⊤ => Set.Ici 0
      | _, _ => Set.univ := rfl

/-- Exact membership characterization of `dualConeSet l u i` by case split on `(l i, u i)`. -/
theorem mem_dualConeSet_iff {ι : Type*} (l u : ι → EReal) (i : ι) (t : ℝ) :
    t ∈ dualConeSet l u i ↔
      (l i = ⊥ ∧ u i = ⊤ → t = 0) ∧
      (l i = ⊥ ∧ (∃ s : ℝ, u i = s) → t ≤ 0) ∧
      ((∃ r : ℝ, l i = r) ∧ u i = ⊤ → 0 ≤ t) := by
  rw [dualConeSet_def]; cases hli : l i <;> cases hui : u i
  all_goals first | (change t ∈ ({0} : Set ℝ) ↔ _; simp) | (change t ∈ Set.Iic 0 ↔ _; simp) |
    (change t ∈ Set.Ici 0 ↔ _; simp) | (change t ∈ (Set.univ : Set ℝ) ↔ _; simp)

/-- Sign-guard characterization of `dualConeSet l u i` when `l i ≠ ⊤` and `u i ≠ ⊥`:
`t ∈ Λ_i` if and only if `0 < t → l_i ≠ -∞` and `t < 0 → u_i ≠ +∞`. -/
theorem mem_dualConeSet_iff_of_ne {ι : Type*} {l u : ι → EReal} {i : ι}
    (hl : l i ≠ ⊤) (hu : u i ≠ ⊥) (t : ℝ) :
    t ∈ dualConeSet l u i ↔ (0 < t → l i ≠ ⊥) ∧ (t < 0 → u i ≠ ⊤) := by
  rw [mem_dualConeSet_iff]
  cases hli : l i with
  | top => exact (hl hli).elim
  | bot => cases hui : u i with
    | bot => exact (hu hui).elim
    | top =>
      simp only [and_self, forall_const, EReal.top_ne_coe, exists_const, and_false,
        IsEmpty.forall_iff, EReal.bot_ne_coe, and_true, ne_eq, not_true_eq_false, imp_false, not_lt]
      exact ⟨fun ht ↦ ⟨ht.le, ht.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩
    | coe s => simp [EReal.coe_ne_top]
  | coe r => cases hui : u i with
    | bot => exact (hu hui).elim
    | top => simp [EReal.coe_ne_bot]
    | coe s => simp [EReal.coe_ne_bot, EReal.coe_ne_top]

/-- Dual feasibility predicate for `GeneralLP`:
`λ = c - K'ᵀ y`, `y ∈ P.dualBox` (`y_{1:m₁} ≥ 0`), and `λ_i ∈ Λ_i` for all `i`. -/
def IsDualFeasible (P : GeneralLP m₁ m₂ n) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (lam : EuclideanSpace ℝ (Fin n)) : Prop :=
  lam = P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y ∧
    y ∈ P.dualBox ∧ ∀ i, lam i ∈ dualConeSet P.l P.u i
@[simp, grind =] theorem isDualFeasible_iff {P : GeneralLP m₁ m₂ n}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lam : EuclideanSpace ℝ (Fin n)} :
    IsDualFeasible P y lam ↔
      lam = P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y ∧
        y ∈ P.dualBox ∧ ∀ i, lam i ∈ dualConeSet P.l P.u i := Iff.rfl

/-- Scalar box-dual contribution `l_i λ_i⁺ + u_i λ_i⁻` with the convention `0 · (±∞) = 0`. -/
def dualBoundTerm (l u : EReal) (t : ℝ) : ℝ :=
  (if 0 < t then match l with | (r : ℝ) => r * t | _ => 0 else 0) +
    (if t < 0 then match u with | (s : ℝ) => s * t | _ => 0 else 0)
theorem dualBoundTerm_def (l u : EReal) (t : ℝ) :
    dualBoundTerm l u t =
      (if 0 < t then match l with | (r : ℝ) => r * t | _ => 0 else 0) +
        (if t < 0 then match u with | (s : ℝ) => s * t | _ => 0 else 0) := rfl

/-- Reduction of `dualBoundTerm` to `l.toReal * max 0 t + u.toReal * min 0 t`. -/
theorem dualBoundTerm_eq_toReal (l u : EReal) (t : ℝ) :
    dualBoundTerm l u t = l.toReal * max 0 t + u.toReal * min 0 t := by
  rw [dualBoundTerm_def]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h1 : ¬ (0 < t) := ht.not_gt
    simp only [h1, ht, ↓reduceIte, max_eq_left ht.le, min_eq_right ht.le, mul_zero, zero_add]
    cases u with
    | bot => rw [EReal.toReal_bot, zero_mul]; rfl
    | top => rw [EReal.toReal_top, zero_mul]; rfl
    | coe s => change s * t = (s : EReal).toReal * t; rw [EReal.toReal_coe]
  · simp
  · have h2 : ¬ (t < 0) := not_lt_of_gt ht
    simp only [ht, h2, ↓reduceIte, max_eq_right ht.le, min_eq_left ht.le, mul_zero, add_zero]
    cases l with
    | bot => rw [EReal.toReal_bot, zero_mul]; rfl
    | top => rw [EReal.toReal_top, zero_mul]; rfl
    | coe r => change r * t = (r : EReal).toReal * t; rw [EReal.toReal_coe]

@[simp] theorem dualBoundTerm_zero (l u : EReal) : dualBoundTerm l u 0 = 0 := by
  simp [dualBoundTerm_eq_toReal]
theorem dualBoundTerm_coe_coe (r s t : ℝ) :
    dualBoundTerm (r : EReal) (s : EReal) t = r * max 0 t + s * min 0 t := by
  rw [dualBoundTerm_eq_toReal, EReal.toReal_coe, EReal.toReal_coe]
theorem dualBoundTerm_coe_top_of_nonneg {r t : ℝ} (ht : 0 ≤ t) :
    dualBoundTerm (r : EReal) ⊤ t = r * t := by
  rw [dualBoundTerm_eq_toReal, EReal.toReal_coe, EReal.toReal_top, zero_mul, add_zero,
    max_eq_right ht]
theorem dualBoundTerm_bot_coe_of_nonpos {s t : ℝ} (ht : t ≤ 0) :
    dualBoundTerm ⊥ (s : EReal) t = s * t := by
  rw [dualBoundTerm_eq_toReal, EReal.toReal_bot, EReal.toReal_coe, zero_mul, zero_add,
    min_eq_right ht]

/-- Fundamental scalar lower bound: for any `x` in `[l, u]` and `t ∈ Λ(l, u)`,
`dualBoundTerm l u t ≤ t * x`. -/
theorem dualBoundTerm_le_mul_of_mem {l u : EReal} {t x : ℝ}
    (hx : x ∈ BoxProjection.extendedScalarInterval l u)
    (ht : t ∈ dualConeSet (fun _ : Unit ↦ l) (fun _ : Unit ↦ u) ()) :
    dualBoundTerm l u t ≤ t * x := by
  have hl_top : l ≠ ⊤ := fun h ↦ EReal.coe_ne_top x (top_le_iff.mp (h ▸ hx.1))
  have hu_bot : u ≠ ⊥ := fun h ↦ EReal.coe_ne_bot x (le_bot_iff.mp (h ▸ hx.2))
  have hcone := (mem_dualConeSet_iff_of_ne hl_top hu_bot t).mp ht
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · cases hu : u with
    | bot => exact (hu_bot hu).elim
    | top => exact (hcone.2 hneg hu).elim
    | coe s =>
      rw [dualBoundTerm_eq_toReal, EReal.toReal_coe, max_eq_left hneg.le, min_eq_right hneg.le,
        mul_zero, zero_add]
      nlinarith [EReal.coe_le_coe_iff.mp (hu ▸ hx.2)]
  · simp
  · cases hl : l with
    | top => exact (hl_top hl).elim
    | bot => exact (hcone.1 hpos hl).elim
    | coe r =>
      rw [dualBoundTerm_eq_toReal, EReal.toReal_coe, max_eq_right hpos.le, min_eq_left hpos.le,
        mul_zero, add_zero]
      nlinarith [EReal.coe_le_coe_iff.mp (hl ▸ hx.1)]

/-- Dual objective value `qᵀ y + lᵀ λ⁺ + uᵀ λ⁻`. -/
def dualObj (P : GeneralLP m₁ m₂ n) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (lam : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ P.rhs y + ∑ i : Fin n, dualBoundTerm (P.l i) (P.u i) (lam i)
theorem dualObj_def (P : GeneralLP m₁ m₂ n) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (lam : EuclideanSpace ℝ (Fin n)) :
    dualObj P y lam = inner ℝ P.rhs y + ∑ i : Fin n, dualBoundTerm (P.l i) (P.u i) (lam i) := rfl

/-- When both bound vectors are finite real vectors `l₀, u₀`, `dualObj` matches
`⟪P.rhs, y⟫_ℝ + ⟪l₀, posPart lam⟫_ℝ + ⟪u₀, negPart lam⟫_ℝ`. -/
theorem dualObj_of_finite_bounds (P : GeneralLP m₁ m₂ n) (l₀ u₀ : EuclideanSpace ℝ (Fin n))
    (hl : ∀ i, P.l i = (l₀ i : EReal)) (hu : ∀ i, P.u i = (u₀ i : EReal))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lam : EuclideanSpace ℝ (Fin n)) :
    dualObj P y lam = inner ℝ P.rhs y + inner ℝ l₀ (posPart lam) + inner ℝ u₀ (negPart lam) := by
  rw [dualObj_def, add_assoc]; congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, posPart_apply, negPart_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hl i, hu i, dualBoundTerm_coe_coe]; ring

end PrimalDualDefinitions

/-! ### Appendix B: Lagrangian Construction and Dual Function Derivation -/

section LagrangianDuality

variable {m₁ m₂ n : ℕ}

/-- Lagrangian function `L(x, y) = cᵀ x - yᵀ (K' x - q)` for `GeneralLP`. -/
def lpLagrangian (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : ℝ :=
  inner ℝ P.c x - inner ℝ y (matrixToEuclideanCLM P.stackedMatrix x - P.rhs)
theorem lpLagrangian_def (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : lpLagrangian P x y =
      inner ℝ P.c x - inner ℝ y (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) := rfl

/-- Split form `L(x, y) = cᵀ x - y_{ineq}ᵀ (G x - h) - y_{eq}ᵀ (A x - b)`. -/
theorem lpLagrangian_eq_split (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : lpLagrangian P x y =
      inner ℝ P.c x - inner ℝ (sumLeft y) (matrixToEuclideanCLM P.G x - P.h) -
        inner ℝ (sumRight y) (matrixToEuclideanCLM P.A x - P.b) := by
  rw [lpLagrangian_def, inner_sum_eq_add y (matrixToEuclideanCLM P.stackedMatrix x - P.rhs),
    show sumLeft (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) =
      matrixToEuclideanCLM P.G x - P.h from by ext i; simp,
    show sumRight (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) =
      matrixToEuclideanCLM P.A x - P.b from by ext j; simp]; ring

/-- Separable dual form `L(x, y) = qᵀ y + ⟪c - K'ᵀ y, x⟫_ℝ`. -/
theorem lpLagrangian_eq_add_inner_sub_adjoint (P : GeneralLP m₁ m₂ n)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    lpLagrangian P x y = inner ℝ P.rhs y +
      inner ℝ (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) x := by
  rw [lpLagrangian_def, inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left,
    inner_sub_left, real_inner_comm y P.rhs]; ring

/-- Lagrangian dual function `g(y) = ⨅_{x ∈ P.primalBox} L(x, y)` valued in `EReal`. -/
def lpDualFun (P : GeneralLP m₁ m₂ n) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : EReal :=
  ⨅ x : {x // x ∈ P.primalBox}, (lpLagrangian P x.1 y : EReal)
theorem lpDualFun_def (P : GeneralLP m₁ m₂ n) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    lpDualFun P y = ⨅ x : {x // x ∈ P.primalBox}, (lpLagrangian P x.1 y : EReal) := rfl
theorem lpDualFun_le_of_mem {P : GeneralLP m₁ m₂ n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ P.primalBox) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    lpDualFun P y ≤ (lpLagrangian P x y : EReal) :=
  iInf_le (fun w : {w // w ∈ P.primalBox} ↦ (lpLagrangian P w.1 y : EReal)) ⟨x, hx⟩

/-- Under `BoxProjection.IsExtendedBox P.l P.u`, `lpDualFun P y < ⊤`. -/
theorem lpDualFun_lt_top {P : GeneralLP m₁ m₂ n} (hBox : BoxProjection.IsExtendedBox P.l P.u)
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : lpDualFun P y < ⊤ :=
  let ⟨_, hx₀⟩ := P.primalBox_nonempty_iff.mpr hBox
  (lpDualFun_le_of_mem hx₀ y).trans_lt (EReal.coe_lt_top _)

private lemma exists_coord_min_of_mem_dualCone {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊤)
    (hb : b ≠ ⊥) {t : ℝ} (ht : t ∈ dualConeSet (fun _ : Unit ↦ a) (fun _ : Unit ↦ b) ()) :
    ∃ x : ℝ, x ∈ BoxProjection.extendedScalarInterval a b ∧ t * x = dualBoundTerm a b t := by
  have hcone := (mem_dualConeSet_iff_of_ne ha hb t).mp ht
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · cases hb_eq : b with
    | bot => exact (hb hb_eq).elim
    | top => exact (hcone.2 hneg hb_eq).elim
    | coe s => exact ⟨s, ⟨hb_eq ▸ hab, hb_eq ▸ le_rfl⟩,
        by rw [dualBoundTerm_eq_toReal, EReal.toReal_coe, max_eq_left hneg.le,
          min_eq_right hneg.le, mul_zero, zero_add, mul_comm]⟩
  · obtain ⟨x, hx⟩ := BoxProjection.nonempty_extendedScalarInterval_iff.mpr ⟨hab, ha, hb⟩
    exact ⟨x, hx, by simp⟩
  · cases ha_eq : a with
    | top => exact (ha ha_eq).elim
    | bot => exact (hcone.1 hpos ha_eq).elim
    | coe r => exact ⟨r, ⟨ha_eq ▸ le_rfl, ha_eq ▸ hab⟩,
        by rw [dualBoundTerm_eq_toReal, EReal.toReal_coe, max_eq_right hpos.le,
          min_eq_left hpos.le, mul_zero, add_zero, mul_comm]⟩

/-- **Lagrangian Dual Function Evaluation (Finite Regime)**:
Assuming `BoxProjection.IsExtendedBox P.l P.u` and `lam = P.c - K'ᵀ y`, if `lam i ∈ Λ_i` for
every coordinate `i`, then `lpDualFun P y = (dualObj P y lam : EReal)`. -/
theorem lpDualFun_eq_dualObj {P : GeneralLP m₁ m₂ n} (hBox : BoxProjection.IsExtendedBox P.l P.u)
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (hlam : ∀ i, (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) i ∈
      dualConeSet P.l P.u i) : lpDualFun P y =
      (dualObj P y (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) : EReal) := by
  set lam := P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y
  have hcone_u : ∀ i, lam i ∈ dualConeSet (fun _ : Unit ↦ P.l i) (fun _ : Unit ↦ P.u i) () :=
    fun i ↦ (mem_dualConeSet_iff _ _ () _).mpr ((mem_dualConeSet_iff P.l P.u i _).mp (hlam i))
  refine le_antisymm ?_ ?_
  · have hcoord : ∀ i : Fin n, ∃ xi : ℝ,
        xi ∈ BoxProjection.extendedScalarInterval (P.l i) (P.u i) ∧
          lam i * xi = dualBoundTerm (P.l i) (P.u i) (lam i) :=
      fun i ↦ exists_coord_min_of_mem_dualCone (hBox i).1 (hBox i).2.1 (hBox i).2.2 (hcone_u i)
    choose xfun hxfun_mem hxfun_eq using hcoord
    have hL_eq : lpLagrangian P (WithLp.toLp 2 xfun) y = dualObj P y lam := by
      rw [lpLagrangian_eq_add_inner_sub_adjoint, dualObj_def]; congr 1
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ by change xfun i * lam i = _; rw [mul_comm, hxfun_eq i]
    exact hL_eq ▸ lpDualFun_le_of_mem hxfun_mem y
  · rw [lpDualFun_def]; refine le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [lpLagrangian_eq_add_inner_sub_adjoint, dualObj_def]; refine add_le_add_right ?_ _
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [mul_comm]; exact dualBoundTerm_le_mul_of_mem (x.2 i) (hcone_u i)

private lemma eq_bot_of_forall_le_coe {z : EReal} (hz : ∀ M : ℝ, z ≤ (M : EReal)) : z = ⊥ := by
  cases z with
  | bot => rfl
  | top => exact absurd (hz 0) (by simp)
  | coe r => linarith [EReal.coe_le_coe_iff.mp (hz (r - 1))]

/-- **Lagrangian Dual Function Evaluation (Unbounded-Below Regime)**:
Assuming `BoxProjection.IsExtendedBox P.l P.u` and `lam = P.c - K'ᵀ y`, if some coordinate
violates `lam i₀ ∈ Λ_{i₀}`, then `lpDualFun P y = ⊥`. -/
theorem lpDualFun_eq_bot_of_not_mem_dualCone {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (hnot : ∃ i, (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) i ∉
      dualConeSet P.l P.u i) : lpDualFun P y = ⊥ := by
  classical
  set lam := P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y
  obtain ⟨i₀, hi₀⟩ := hnot; obtain ⟨x₀, hx₀⟩ := P.primalBox_nonempty_iff.mpr hBox
  refine eq_bot_of_forall_le_coe fun M ↦ ?_
  let C : ℝ := lpLagrangian P x₀ y - lam i₀ * x₀ i₀
  let upd : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ WithLp.toLp 2 (Function.update (WithLp.ofLp x₀) i₀ t)
  have hlag_update : ∀ t : ℝ, lpLagrangian P (upd t) y = C + lam i₀ * t := fun t ↦ by
    have hsub_inn : inner ℝ lam (upd t) - inner ℝ lam x₀ = lam i₀ * (t - x₀ i₀) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)]
      · change Function.update (WithLp.ofLp x₀) i₀ t i₀ * lam i₀ - x₀ i₀ * lam i₀ = _
        rw [Function.update_self]; ring
      · intro j _ hj; change Function.update (WithLp.ofLp x₀) i₀ t j * lam j - x₀ j * lam j = 0
        rw [Function.update_of_ne hj, sub_self]
    rw [lpLagrangian_eq_add_inner_sub_adjoint]
    have hL0 := lpLagrangian_eq_add_inner_sub_adjoint P x₀ y; dsimp only [C]; linarith
  have hnot' := (mem_dualConeSet_iff_of_ne (hBox i₀).2.1 (hBox i₀).2.2 (lam i₀)).not.mp hi₀
  rw [not_and_or] at hnot'; push Not at hnot'
  rcases hnot' with ⟨hpos, hbot⟩ | ⟨hneg, htop⟩
  · let t : ℝ := min (x₀ i₀) ((M - C) / lam i₀)
    have hx' : upd t ∈ P.primalBox := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; have hup : upd t j = t := Function.update_self j t (WithLp.ofLp x₀)
        refine ⟨by simp [hbot], ?_⟩
        rw [hup]; exact (EReal.coe_le_coe_iff.mpr (min_le_left _ _)).trans (hx₀ j).2
      · simpa [upd, Function.update_of_ne hj] using hx₀ j
    have hmul : lam i₀ * t ≤ lam i₀ * ((M - C) / lam i₀) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at hmul
    exact (lpDualFun_le_of_mem hx' y).trans
      (EReal.coe_le_coe_iff.mpr (by rw [hlag_update t]; linarith))
  · let t : ℝ := max (x₀ i₀) ((M - C) / lam i₀)
    have hx' : upd t ∈ P.primalBox := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; have hup : upd t j = t := Function.update_self j t (WithLp.ofLp x₀)
        refine ⟨?_, by simp [htop]⟩
        rw [hup]; exact (hx₀ j).1.trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
      · simpa [upd, Function.update_of_ne hj] using hx₀ j
    have hmul : lam i₀ * t ≤ lam i₀ * ((M - C) / lam i₀) :=
      mul_le_mul_of_nonpos_left (le_max_right _ _) hneg.le
    rw [mul_div_cancel₀ _ hneg.ne] at hmul
    exact (lpDualFun_le_of_mem hx' y).trans
      (EReal.coe_le_coe_iff.mpr (by rw [hlag_update t]; linarith))

/-- Under `BoxProjection.IsExtendedBox P.l P.u`, `lpDualFun P y` is finite (`≠ ⊥`) if and only
if `c - K'ᵀ y ∈ Λ`. -/
theorem lpDualFun_ne_bot_iff {P : GeneralLP m₁ m₂ n} (hBox : BoxProjection.IsExtendedBox P.l P.u)
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    lpDualFun P y ≠ ⊥ ↔
      ∀ i, (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) i ∈
        dualConeSet P.l P.u i := by
  constructor
  · intro hne; by_contra hnot; push Not at hnot
    exact hne (lpDualFun_eq_bot_of_not_mem_dualCone hBox y hnot)
  · intro hlam; rw [lpDualFun_eq_dualObj hBox y hlam]; exact EReal.coe_ne_bot _

end LagrangianDuality

/-! ### Weak Duality, Optimality, and Saddle Points -/

section WeakDualityAndOptimality

variable {m₁ m₂ n : ℕ}

/-- Exact duality gap identity for any `x` and `(y, lam)` with `lam = c - K'ᵀ y`. -/
theorem primalObj_sub_dualObj_eq {P : GeneralLP m₁ m₂ n} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) {lam : EuclideanSpace ℝ (Fin n)}
    (hlam : lam = P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) :
    primalObj P x - dualObj P y lam =
      inner ℝ y (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) +
        ∑ i : Fin n, (lam i * x i - dualBoundTerm (P.l i) (P.u i) (lam i)) := by
  have hL : lpLagrangian P x y = inner ℝ P.rhs y + inner ℝ lam x := by
    rw [hlam]; exact lpLagrangian_eq_add_inner_sub_adjoint P x y
  rw [primalObj_def, dualObj_def, Finset.sum_sub_distrib]
  have hinn_lam : inner ℝ lam x = ∑ i : Fin n, lam i * x i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [lpLagrangian_def] at hL; linarith

private lemma inner_dual_slack_nonneg {P : GeneralLP m₁ m₂ n} {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} (hx : IsPrimalFeasible P x) (hy : y ∈ P.dualBox) :
    0 ≤ inner ℝ y (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) := by
  have hy_ineq := P.mem_dualBox_iff.mp hy
  rw [inner_sum_eq_add,
    show sumLeft (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) =
      matrixToEuclideanCLM P.G x - P.h from by ext i; simp,
    show sumRight (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) = 0 from by
      ext j; rw [sumRight_apply, PiLp.sub_apply, P.rhs_inr,
        show (matrixToEuclideanCLM P.stackedMatrix x) (.inr j) = (matrixToEuclideanCLM P.A x) j
          from rfl, hx.2.1, sub_self, PiLp.zero_apply],
    inner_zero_right, add_zero]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, sumLeft_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hx.1 i)) (hy_ineq i)

private lemma sum_dualBoundTerm_sub_nonneg {P : GeneralLP m₁ m₂ n}
    {x lam : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.primalBox)
    (hlam : ∀ i, lam i ∈ dualConeSet P.l P.u i) :
    0 ≤ ∑ i : Fin n, (lam i * x i - dualBoundTerm (P.l i) (P.u i) (lam i)) :=
  Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr <|
    dualBoundTerm_le_mul_of_mem (hx i) ((mem_dualConeSet_iff _ _ () (lam i)).mpr
      ((mem_dualConeSet_iff P.l P.u i (lam i)).mp (hlam i)))

/-- **Weak Duality**: for any primal feasible `x` and dual feasible `(y, lam)`,
`dualObj P y lam ≤ primalObj P x`. -/
theorem lp_weak_duality {P : GeneralLP m₁ m₂ n} {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lam : EuclideanSpace ℝ (Fin n)}
    (hx : IsPrimalFeasible P x) (hy : IsDualFeasible P y lam) :
    dualObj P y lam ≤ primalObj P x := by
  have hgap := primalObj_sub_dualObj_eq x y hy.1
  have h1 := inner_dual_slack_nonneg hx hy.2.1
  have h2 := sum_dualBoundTerm_sub_nonneg hx.2.2 hy.2.2
  linarith

/-- Primal optimality predicate: `x` is primal feasible and minimizes `primalObj P`. -/
def IsPrimalOptimal (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsPrimalFeasible P x ∧ ∀ x', IsPrimalFeasible P x' → primalObj P x ≤ primalObj P x'
@[simp, grind =] theorem isPrimalOptimal_iff {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} : IsPrimalOptimal P x ↔
      IsPrimalFeasible P x ∧ ∀ x', IsPrimalFeasible P x' → primalObj P x ≤ primalObj P x' :=
  Iff.rfl

/-- Dual optimality predicate: `(y, lam)` is dual feasible and maximizes `dualObj P`. -/
def IsDualOptimal (P : GeneralLP m₁ m₂ n) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (lam : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsDualFeasible P y lam ∧ ∀ y' lam', IsDualFeasible P y' lam' → dualObj P y' lam' ≤ dualObj P y lam
@[simp, grind =] theorem isDualOptimal_iff {P : GeneralLP m₁ m₂ n}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lam : EuclideanSpace ℝ (Fin n)} :
    IsDualOptimal P y lam ↔ IsDualFeasible P y lam ∧
      ∀ y' lam', IsDualFeasible P y' lam' → dualObj P y' lam' ≤ dualObj P y lam := Iff.rfl

/-- Joint primal-dual optimality predicate: primal optimal, dual optimal, and zero duality gap. -/
def IsPrimalDualOptimal (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lam : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsPrimalOptimal P x ∧ IsDualOptimal P y lam ∧ primalObj P x = dualObj P y lam
@[simp, grind =] theorem isPrimalDualOptimal_iff {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lam : EuclideanSpace ℝ (Fin n)} : IsPrimalDualOptimal P x y lam ↔
      IsPrimalOptimal P x ∧ IsDualOptimal P y lam ∧ primalObj P x = dualObj P y lam := Iff.rfl

/-- Zero duality gap certifies joint primal-dual optimality from primal and dual feasibility. -/
theorem isPrimalDualOptimal_of_eq {P : GeneralLP m₁ m₂ n} {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lam : EuclideanSpace ℝ (Fin n)}
    (hx : IsPrimalFeasible P x) (hy : IsDualFeasible P y lam)
    (heq : primalObj P x = dualObj P y lam) : IsPrimalDualOptimal P x y lam :=
  ⟨⟨hx, fun _ hx' ↦ by rw [heq]; exact lp_weak_duality hx' hy⟩,
    ⟨hy, fun _ _ hy' ↦ by rw [← heq]; exact lp_weak_duality hx hy'⟩, heq⟩

/-- Joint primal-dual optimality is equivalent to primal feasibility, dual feasibility, and zero
duality gap. -/
theorem isPrimalDualOptimal_iff_feasible_and_eq {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lam : EuclideanSpace ℝ (Fin n)} : IsPrimalDualOptimal P x y lam ↔
      IsPrimalFeasible P x ∧ IsDualFeasible P y lam ∧ primalObj P x = dualObj P y lam :=
  ⟨fun h ↦ ⟨h.1.1, h.2.1.1, h.2.2⟩, fun ⟨hx, hy, heq⟩ ↦ isPrimalDualOptimal_of_eq hx hy heq⟩

/-- Saddle-point predicate for `lpLagrangian P` on `P.primalBox × P.dualBox`. -/
def IsLagrangianSaddlePoint (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : Prop :=
  x ∈ P.primalBox ∧ y ∈ P.dualBox ∧ ∀ x' ∈ P.primalBox, ∀ y' ∈ P.dualBox,
    lpLagrangian P x y' ≤ lpLagrangian P x y ∧ lpLagrangian P x y ≤ lpLagrangian P x' y
@[simp, grind =] theorem isLagrangianSaddlePoint_iff {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} :
    IsLagrangianSaddlePoint P x y ↔ x ∈ P.primalBox ∧ y ∈ P.dualBox ∧
      ∀ x' ∈ P.primalBox, ∀ y' ∈ P.dualBox,
        lpLagrangian P x y' ≤ lpLagrangian P x y ∧ lpLagrangian P x y ≤ lpLagrangian P x' y :=
  Iff.rfl

/-- Equivalence between Lagrangian saddle points on `P.primalBox × P.dualBox` and joint
primal-dual optimality with `lam = c - K'ᵀ y`. -/
theorem isPrimalDualOptimal_iff_isLagrangianSaddlePoint {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} :
    IsPrimalDualOptimal P x y (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) ↔
      IsLagrangianSaddlePoint P x y := by
  classical
  set lam := P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y
  constructor
  · intro hopt
    obtain ⟨hx, hy, heq⟩ := isPrimalDualOptimal_iff_feasible_and_eq.mp hopt
    have hgap := primalObj_sub_dualObj_eq x y hy.1
    have h1 := inner_dual_slack_nonneg hx hy.2.1
    have h2 := sum_dualBoundTerm_sub_nonneg hx.2.2 hy.2.2
    have hcompl_y : inner ℝ y (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) = 0 := by linarith
    have hL_eq : lpLagrangian P x y = primalObj P x := by
      rw [lpLagrangian_def, primalObj_def, hcompl_y, sub_zero]
    refine ⟨hx.2.2, hy.2.1, fun x' hx' y' hy' ↦ ⟨?_, ?_⟩⟩
    · have h1' := inner_dual_slack_nonneg hx hy'
      rw [hL_eq, lpLagrangian_def, primalObj_def]; linarith
    · have hBox := P.primalBox_nonempty_iff.mp ⟨x, hx.2.2⟩
      have hdual_le : (dualObj P y lam : EReal) ≤ (lpLagrangian P x' y : EReal) := by
        rw [← lpDualFun_eq_dualObj hBox y hy.2.2]; exact lpDualFun_le_of_mem hx' y
      rw [hL_eq, heq]; exact EReal.coe_le_coe_iff.mp hdual_le
  · intro ⟨hx_box, hy_box, hmin_max⟩
    have hBox := P.primalBox_nonempty_iff.mp ⟨x, hx_box⟩
    have hy_sup : ∀ y' ∈ P.dualBox,
        inner ℝ y (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) ≤
          inner ℝ y' (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) := fun y' hy' ↦ by
      have hle := (hmin_max x hx_box y' hy').1; rw [lpLagrangian_def, lpLagrangian_def] at hle
      linarith
    have hsingle_nonneg : ∀ k (s : ℝ), y + s • EuclideanSpace.single k 1 ∈ P.dualBox →
        0 ≤ s * (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) k := fun k s hmem ↦ by
      have hle := hy_sup _ hmem
      have hsub : 0 ≤ inner ℝ (s • EuclideanSpace.single k (1 : ℝ))
          (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) := by
        rw [show s • EuclideanSpace.single k (1 : ℝ) =
            (y + s • EuclideanSpace.single k (1 : ℝ)) - y by abel, inner_sub_left]; linarith
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left] at hsub; simpa using hsub
    have hineq : ∀ i : Fin m₁, P.h i ≤ (matrixToEuclideanCLM P.G x) i := fun i ↦ by
      have hsub := hsingle_nonneg (.inl i) 1 (by
        rw [P.mem_dualBox_iff]; intro k
        by_cases hki : k = i <;> simp [hki, P.mem_dualBox_iff.mp hy_box k,
          add_nonneg (P.mem_dualBox_iff.mp hy_box i) zero_le_one])
      simp only [one_mul, PiLp.sub_apply, GeneralLP.rhs_inl] at hsub
      have hG := congrArg (fun v ↦ v i) (P.sumLeft_matrixToEuclideanCLM_stackedMatrix x)
      rw [sumLeft_apply] at hG; linarith
    have heq_row : matrixToEuclideanCLM P.A x = P.b := by
      ext j
      have hj_sign : ∀ s : ℝ, 0 ≤ s * ((matrixToEuclideanCLM P.A x) j - P.b j) := fun s ↦ by
        have hsub := hsingle_nonneg (.inr j) s (by
          rw [P.mem_dualBox_iff]; intro k; simpa using P.mem_dualBox_iff.mp hy_box k)
        have hA := congrArg (fun v ↦ v j) (P.sumRight_matrixToEuclideanCLM_stackedMatrix x)
        rw [sumRight_apply] at hA; simpa [hA] using hsub
      linarith [hj_sign 1, hj_sign (-1)]
    have hcompl_y : inner ℝ y (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) = 0 := by
      have h0 := hy_sup 0 (by rw [P.mem_dualBox_iff]; intro i; simp)
      have h2 := hy_sup ((2 : ℝ) • y) (by
        rw [P.mem_dualBox_iff]; intro i
        simpa using mul_nonneg zero_le_two (P.mem_dualBox_iff.mp hy_box i))
      rw [inner_zero_left] at h0; rw [real_inner_smul_left] at h2; linarith
    have hL_eq : lpLagrangian P x y = primalObj P x := by
      rw [lpLagrangian_def, primalObj_def, hcompl_y, sub_zero]
    have hdual_ge : (lpLagrangian P x y : EReal) ≤ lpDualFun P y := by
      rw [lpDualFun_def]
      exact le_iInf fun x' ↦ EReal.coe_le_coe_iff.mpr (hmin_max x'.1 x'.2 y hy_box).2
    have hlam_cone := (lpDualFun_ne_bot_iff hBox y).mp fun hbot ↦
      EReal.coe_ne_bot _ (le_bot_iff.mp (hbot ▸ hdual_ge))
    have hobj_eq : primalObj P x = dualObj P y lam := by
      rw [← hL_eq]; exact EReal.coe_injective ((lpDualFun_eq_dualObj hBox y hlam_cone) ▸
        le_antisymm (lpDualFun_le_of_mem hx_box y) hdual_ge).symm
    exact isPrimalDualOptimal_of_eq ⟨hineq, heq_row, hx_box⟩ ⟨rfl, hy_box, hlam_cone⟩ hobj_eq

/-- Complementary slackness predicate for `(x, y, lam)`:
`y_i (G x - h)_i = 0` on inequality constraints and `λ_j x_j = l_j λ_j⁺ + u_j λ_j⁻` on box
constraints. -/
def IsComplementarySlack (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lam : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin m₁, y (.inl i) * ((matrixToEuclideanCLM P.G x) i - P.h i) = 0) ∧
    (∀ j : Fin n, lam j * x j = dualBoundTerm (P.l j) (P.u j) (lam j))
@[simp, grind =] theorem isComplementarySlack_iff {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lam : EuclideanSpace ℝ (Fin n)} : IsComplementarySlack P x y lam ↔
      (∀ i : Fin m₁, y (.inl i) * ((matrixToEuclideanCLM P.G x) i - P.h i) = 0) ∧
        (∀ j : Fin n, lam j * x j = dualBoundTerm (P.l j) (P.u j) (lam j)) := Iff.rfl

/-- **Complementary Slackness**: `(x, y, lam)` is jointly primal-dual optimal if and only if
`x` is primal feasible, `(y, lam)` is dual feasible, and complementary slackness holds. -/
theorem isPrimalDualOptimal_iff_complementarySlackness {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lam : EuclideanSpace ℝ (Fin n)} :
    IsPrimalDualOptimal P x y lam ↔
      IsPrimalFeasible P x ∧ IsDualFeasible P y lam ∧ IsComplementarySlack P x y lam := by
  rw [isPrimalDualOptimal_iff_feasible_and_eq]
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ ?_
  have hgap := primalObj_sub_dualObj_eq x y hy.1
  have h1 := inner_dual_slack_nonneg hx hy.2.1
  have h2 := sum_dualBoundTerm_sub_nonneg hx.2.2 hy.2.2
  have hinner_eq : inner ℝ y (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) =
      ∑ i : Fin m₁, y (.inl i) * ((matrixToEuclideanCLM P.G x) i - P.h i) := by
    rw [inner_sum_eq_add,
      show sumLeft (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) =
        matrixToEuclideanCLM P.G x - P.h from by ext i; simp,
      show sumRight (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) = 0 from by
        ext j; rw [sumRight_apply, PiLp.sub_apply, P.rhs_inr,
          show (matrixToEuclideanCLM P.stackedMatrix x) (.inr j) = (matrixToEuclideanCLM P.A x) j
            from rfl, hx.2.1, sub_self, PiLp.zero_apply],
      inner_zero_right, add_zero]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, sumLeft_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hineq_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin m₁)),
      0 ≤ y (.inl i) * ((matrixToEuclideanCLM P.G x) i - P.h i) := fun i _ ↦
    mul_nonneg (P.mem_dualBox_iff.mp hy.2.1 i) (sub_nonneg.mpr (hx.1 i))
  have hbox_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ lam j * x j - dualBoundTerm (P.l j) (P.u j) (lam j) := fun j _ ↦
    sub_nonneg.mpr <| dualBoundTerm_le_mul_of_mem (hx.2.2 j)
      ((mem_dualConeSet_iff _ _ () (lam j)).mpr ((mem_dualConeSet_iff P.l P.u j (lam j)).mp
        (hy.2.2 j)))
  rw [isComplementarySlack_iff]
  constructor
  · intro heq
    have hinner0 : inner ℝ y (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) = 0 := by linarith
    have hsum0 : ∑ j : Fin n, (lam j * x j - dualBoundTerm (P.l j) (P.u j) (lam j)) = 0 := by
      linarith
    rw [hinner_eq, Finset.sum_eq_zero_iff_of_nonneg hineq_nonneg] at hinner0
    rw [Finset.sum_eq_zero_iff_of_nonneg hbox_nonneg] at hsum0
    exact ⟨fun i ↦ hinner0 i (Finset.mem_univ i),
      fun j ↦ sub_eq_zero.mp (hsum0 j (Finset.mem_univ j))⟩
  · rintro ⟨hineq_cs, hbox_cs⟩
    have hinner0 : inner ℝ y (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) = 0 := by
      rw [hinner_eq]
      exact Finset.sum_eq_zero fun i _ ↦ hineq_cs i
    have hsum0 : ∑ j : Fin n, (lam j * x j - dualBoundTerm (P.l j) (P.u j) (lam j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ sub_eq_zero.mpr (hbox_cs j)
    linarith

/-- **Strong Duality from Saddle Point**: any Lagrangian saddle point `(x, y)` on
`P.primalBox × P.dualBox` yields primal feasibility of `x`, dual feasibility of
`(y, c - K'ᵀ y)`, and zero duality gap `primalObj P x = dualObj P y (c - K'ᵀ y)`. -/
theorem lp_strong_duality_of_saddlePoint {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (h : IsLagrangianSaddlePoint P x y) :
    IsPrimalFeasible P x ∧
      IsDualFeasible P y (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) ∧
      primalObj P x = dualObj P y (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) :=
  isPrimalDualOptimal_iff_feasible_and_eq.mp
    (isPrimalDualOptimal_iff_isLagrangianSaddlePoint.mpr h)

end WeakDualityAndOptimality

/-! ### Concrete Two-Dimensional Positive and Negative Witnesses -/

section Witnesses

/-- Concrete mixed-bound LP on `ℝ²` (`m₁ = 1`, `m₂ = 1`, `n = 2`):
minimize `4 x₀ - x₁` subject to `x₀ + 2 x₁ ≥ 3`, `x₀ - x₁ = 0`, `1 ≤ x₀ < ∞`, `-∞ < x₁ ≤ 4`. -/
def fin2MixedLP : GeneralLP 1 1 2 where
  G := Matrix.of ![![1, 2]]
  A := Matrix.of ![![1, -1]]
  c := !₂[4, -1]
  h := !₂[3]
  b := !₂[0]
  l := ![(1 : EReal), ⊥]
  u := ![⊤, (4 : EReal)]

/-- The lower and upper bounds of `fin2MixedLP` form a valid extended box. -/
theorem isExtendedBox_fin2MixedLP : BoxProjection.IsExtendedBox fin2MixedLP.l fin2MixedLP.u := by
  intro i; fin_cases i
  · exact ⟨le_top, EReal.coe_ne_top 1, top_ne_bot⟩
  · exact ⟨bot_le, bot_ne_top, EReal.coe_ne_bot 4⟩

/-- Positive witness on `fin2MixedLP`: `(x*, y*, lam*) = ((1, 1), (1/2, 2), (3/2, 0))` is
jointly primal-dual optimal with active nonzero dual bound term `3/2`, matching `lpDualFun`,
and positive spectral norm `0 < ‖matrixToEuclideanCLM fin2MixedLP.stackedMatrix‖`. -/
theorem exists_fin2_primalDualOptimal :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (lam : EuclideanSpace ℝ (Fin 2)),
      IsPrimalDualOptimal fin2MixedLP x y lam ∧ IsLagrangianSaddlePoint fin2MixedLP x y ∧
        lpDualFun fin2MixedLP y = (dualObj fin2MixedLP y lam : EReal) ∧
        dualBoundTerm (fin2MixedLP.l 0) (fin2MixedLP.u 0) (lam 0) = (3 : ℝ) / 2 ∧
        primalObj fin2MixedLP x = 3 ∧
        0 < ‖matrixToEuclideanCLM fin2MixedLP.stackedMatrix‖ := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    sumCombine (!₂[(1 : ℝ) / 2] : EuclideanSpace ℝ (Fin 1)) (!₂[2] : EuclideanSpace ℝ (Fin 1))
  let lam : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ) / 2, 0]
  have hlam_eq : lam = fin2MixedLP.c -
      (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y := by
    rw [adjoint_matrixToEuclideanCLM]
    ext i; fin_cases i <;> simp [fin2MixedLP, lam, y] <;> norm_num
  have hx_feas : IsPrimalFeasible fin2MixedLP x := by
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · fin_cases i; simp [fin2MixedLP, x]; norm_num
    · ext j; fin_cases j; simp [fin2MixedLP, x]
    · fin_cases i
      · exact ⟨le_rfl, le_top⟩
      · exact ⟨bot_le, EReal.coe_le_coe_iff.mpr (by simp [x])⟩
  have hy_box : y ∈ fin2MixedLP.dualBox := by
    rw [fin2MixedLP.mem_dualBox_iff]; intro i; fin_cases i; simp [y]
  have hlam_cone : ∀ i, lam i ∈ dualConeSet fin2MixedLP.l fin2MixedLP.u i := fun i ↦ by
    rw [mem_dualConeSet_iff_of_ne (isExtendedBox_fin2MixedLP i).2.1
      (isExtendedBox_fin2MixedLP i).2.2]
    fin_cases i
    · exact ⟨fun _ hbot ↦ absurd hbot (by change ((1 : ℝ) : EReal) ≠ ⊥; exact EReal.coe_ne_bot 1),
        fun hneg _ ↦ by simp [lam] at hneg; norm_num at hneg⟩
    · exact ⟨fun hpos _ ↦ by simp [lam] at hpos,
        fun _ htop ↦ absurd htop (by change ((4 : ℝ) : EReal) ≠ ⊤; exact EReal.coe_ne_top 4)⟩
  have hprimal : primalObj fin2MixedLP x = 3 := by
    simp only [primalObj_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Fin.isValue, fin2MixedLP, x]; norm_num
  have hterm0 : dualBoundTerm (fin2MixedLP.l 0) (fin2MixedLP.u 0) (lam 0) = (3 : ℝ) / 2 := by
    change dualBoundTerm ((1 : ℝ) : EReal) ⊤ ((3 : ℝ) / 2) = 3 / 2
    rw [dualBoundTerm_coe_top_of_nonneg (by norm_num)]; norm_num
  have hdual : dualObj fin2MixedLP y lam = 3 := by
    rw [dualObj_def, Fin.sum_univ_two, hterm0,
      show dualBoundTerm (fin2MixedLP.l 1) (fin2MixedLP.u 1) (lam 1) = 0 by simp [lam]]
    have hinn : inner ℝ fin2MixedLP.rhs y = (3 : ℝ) / 2 := by
      rw [inner_sum_eq_add, fin2MixedLP.sumLeft_rhs, fin2MixedLP.sumRight_rhs]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, sumLeft_apply, sumRight_apply,
        sumCombine_apply_inl, sumCombine_apply_inr, fin2MixedLP, y]; norm_num
    rw [hinn]; norm_num
  have hopt : IsPrimalDualOptimal fin2MixedLP x y lam :=
    isPrimalDualOptimal_of_eq hx_feas ⟨hlam_eq, hy_box, hlam_cone⟩ (hprimal.trans hdual.symm)
  have hnorm_pos : 0 < ‖matrixToEuclideanCLM fin2MixedLP.stackedMatrix‖ := by
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ by
      have hx0 : x 0 = 0 := by rw [h0]; rfl
      simp [x] at hx0
    have hkx_pos : 0 < ‖matrixToEuclideanCLM fin2MixedLP.stackedMatrix x‖ :=
      norm_pos_iff.mpr fun h0 ↦ by
        have h00 : matrixToEuclideanCLM fin2MixedLP.stackedMatrix x (.inl 0) = 0 := by rw [h0]; rfl
        simp [fin2MixedLP, x] at h00; norm_num at h00
    exact lt_of_lt_of_le (div_pos hkx_pos hx_pos)
      ((div_le_iff₀ hx_pos).mpr ((matrixToEuclideanCLM fin2MixedLP.stackedMatrix).le_opNorm x))
  exact ⟨x, y, lam, hopt, isPrimalDualOptimal_iff_isLagrangianSaddlePoint.mp (hlam_eq ▸ hopt),
    by rw [hlam_eq]; exact lpDualFun_eq_dualObj isExtendedBox_fin2MixedLP y (hlam_eq ▸ hlam_cone),
    hterm0, hprimal, hnorm_pos⟩

/-- Negative witnesses on `fin2MixedLP` separating primal infeasibility, negative inequality
multipliers (`y ∉ P.dualBox`), lower-bound cone violation (`ℝ⁺`), and upper-bound cone violation
(`ℝ⁻`), plus `dualBoundTerm` evaluation at negative `t`. -/
theorem exists_fin2_infeasible_witnesses :
    (∃ x : EuclideanSpace ℝ (Fin 2), ¬ IsPrimalFeasible fin2MixedLP x) ∧
      (∃ y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), y ∉ fin2MixedLP.dualBox ∧
        ¬ IsDualFeasible fin2MixedLP y
            (fin2MixedLP.c - (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y)) ∧
      (∃ y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), y ∈ fin2MixedLP.dualBox ∧
        (fin2MixedLP.c - (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y) 0 ∉
          dualConeSet fin2MixedLP.l fin2MixedLP.u 0 ∧ lpDualFun fin2MixedLP y = ⊥) ∧
      (∃ y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), y ∈ fin2MixedLP.dualBox ∧
        (fin2MixedLP.c - (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y) 1 ∉
          dualConeSet fin2MixedLP.l fin2MixedLP.u 1 ∧ lpDualFun fin2MixedLP y = ⊥) ∧
      dualBoundTerm (fin2MixedLP.l 1) (fin2MixedLP.u 1) (-3) = -12 := by
  let yneg : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    sumCombine (!₂[-1] : EuclideanSpace ℝ (Fin 1)) (!₂[0] : EuclideanSpace ℝ (Fin 1))
  let ybad0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    sumCombine (!₂[5] : EuclideanSpace ℝ (Fin 1)) (!₂[0] : EuclideanSpace ℝ (Fin 1))
  let ybad1 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    sumCombine (!₂[0] : EuclideanSpace ℝ (Fin 1)) (!₂[2] : EuclideanSpace ℝ (Fin 1))
  have hy0_not : (fin2MixedLP.c -
      (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint ybad0) 0 ∉
      dualConeSet fin2MixedLP.l fin2MixedLP.u 0 := fun hmem ↦ by
    rw [mem_dualConeSet_iff] at hmem; have hge := hmem.2.2 ⟨⟨1, rfl⟩, rfl⟩
    rw [adjoint_matrixToEuclideanCLM] at hge; simp [fin2MixedLP, ybad0] at hge; norm_num at hge
  have hy1_not : (fin2MixedLP.c -
      (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint ybad1) 1 ∉
      dualConeSet fin2MixedLP.l fin2MixedLP.u 1 := fun hmem ↦ by
    rw [mem_dualConeSet_iff] at hmem; have hle := hmem.2.1 ⟨rfl, ⟨4, rfl⟩⟩
    rw [adjoint_matrixToEuclideanCLM] at hle; simp [fin2MixedLP, ybad1] at hle
  refine ⟨⟨!₂[0, 0], fun h ↦ ?_⟩, ⟨yneg, ?_⟩, ⟨ybad0, ?_⟩, ⟨ybad1, ?_⟩, ?_⟩
  · have h0 := h.1 0; simp [fin2MixedLP] at h0; norm_num at h0
  · refine ⟨fun hmem ↦ ?_, fun hfeas ↦ ?_⟩
    · have h0 := fin2MixedLP.mem_dualBox_iff.mp hmem 0; simp [yneg] at h0; norm_num at h0
    · have h0 := fin2MixedLP.mem_dualBox_iff.mp hfeas.2.1 0; simp [yneg] at h0; norm_num at h0
  · exact ⟨fin2MixedLP.mem_dualBox_iff.mpr fun i ↦ by fin_cases i; simp [ybad0], hy0_not,
      lpDualFun_eq_bot_of_not_mem_dualCone isExtendedBox_fin2MixedLP _ ⟨0, hy0_not⟩⟩
  · exact ⟨fin2MixedLP.mem_dualBox_iff.mpr fun i ↦ by fin_cases i; simp [ybad1], hy1_not,
      lpDualFun_eq_bot_of_not_mem_dualCone isExtendedBox_fin2MixedLP _ ⟨1, hy1_not⟩⟩
  · change dualBoundTerm ⊥ ((4 : ℝ) : EReal) (-3) = -12
    rw [dualBoundTerm_bot_coe_of_nonpos (by norm_num)]; norm_num

/-- Negative witness showing why `BoxProjection.IsExtendedBox P.l P.u` cannot be omitted when
evaluating `lpDualFun`: when `l 0 > u 0`, `primalBox` is empty and `lpDualFun P y = ⊤`. -/
theorem exists_fin2_empty_primalBox_lpDualFun_eq_top :
    ∃ P : GeneralLP 1 1 2, ¬ BoxProjection.IsExtendedBox P.l P.u ∧
      ∀ y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), lpDualFun P y = ⊤ := by
  let P : GeneralLP 1 1 2 :=
    { fin2MixedLP with l := ![(5 : EReal), ⊥], u := ![(2 : EReal), (4 : EReal)] }
  have hnotBox : ¬ BoxProjection.IsExtendedBox P.l P.u := fun hBox ↦ by
    have h0 : ((5 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal) := (hBox 0).1
    rw [EReal.coe_le_coe_iff] at h0; norm_num at h0
  refine ⟨P, hnotBox, fun y ↦ ?_⟩
  have hempty : IsEmpty {x // x ∈ P.primalBox} :=
    ⟨fun ⟨x, hx⟩ ↦ hnotBox (P.primalBox_nonempty_iff.mp ⟨x, hx⟩)⟩
  rw [lpDualFun_def, iInf_of_empty]

end Witnesses

end Papers.arxiv_2508_16806

end
