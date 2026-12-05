module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh,
   "RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of Mixed-Binary Quadratic
   Programs", arXiv:2507.13776 (v1), https://arxiv.org/abs/2507.13776. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2507_13776.Relaxations

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Convex Lifting Phase and Subspace-Orthogonal Semidefinite Projections

This module formalizes the convex lifting phase of RiNNAL+ for semidefinite
reformulation-linearization technique (`SDP-RLT`) relaxations of mixed-binary quadratic programs
(`arXiv:2507.13776v1`, `main.tex`) under standard Lean axioms:

1. **Gram outer products and subspace-orthogonal PSD faces**: `gramOuter`, `subspacePsdCone`,
   `mem_subspacePsdCone_iff`, and zero-product orthogonality `mul_eq_zero_of_mem_subspacePsdCone`.
2. **Orthogonal projector and congruence**: `orthProjJ` ($J = I - P(P^\top P)^{-1}P^\top$),
   `posDef_transpose_mul_self_of_rank_eq`, symmetry, idempotence, and congruence linear maps
   `conjSymm` and `conjSymmCLM`.
3. **Subspace-orthogonal PSD projection identity**: `lemma_proj_JGJ`, proving
   `(subspacePsdCone P).proj G = (ProperCone.psdCone k).proj (conjSymm (orthProjJ P) G)`
   whenever `P` has full column rank, together with its variational optimality characterization
   `isMinOn_proj_subspacePsdCone`.
4. **Application to `SDP-RLT` projection subproblems and duality**: `rltConeMatrix`,
   `rank_rltConeMatrix_eq_of_rank_eq`, `mem_subspacePsdCone_rltConeMatrix_iff`,
   `rltHyperplaneMap`, `rltHyperplaneRhs`, `rltHyperplaneSet`, `rltEqualitiesSet`,
   `inter_rltCone_hyperplane_eq`, the three equivalent dual objectives (`projDualObj`,
   `projDualObjNew1`, `projDualObjNew2`), weak duality (`weak_duality_proj`), KKT optimality
   and strong duality (`IsProjKKT`, `kkt_duality_proj`, `kkt_of_strong_duality_proj`), and exact
   dual differentiability (`hasGradientAt_projDualObjNew2`).

## Main declarations

- `Papers.«arxiv-2507.13776».gramOuter`, `Papers.«arxiv-2507.13776».subspacePsdCone`,
  `Papers.«arxiv-2507.13776».orthProjJ`, `Papers.«arxiv-2507.13776».conjSymm`,
  `Papers.«arxiv-2507.13776».conjSymmCLM`.
- `Papers.«arxiv-2507.13776».lemma_proj_JGJ`,
  `Papers.«arxiv-2507.13776».isMinOn_proj_subspacePsdCone`.
- `Papers.«arxiv-2507.13776».rltConeMatrix`,
  `Papers.«arxiv-2507.13776».rank_rltConeMatrix_eq_of_rank_eq`,
  `Papers.«arxiv-2507.13776».mem_subspacePsdCone_rltConeMatrix_iff`,
  `Papers.«arxiv-2507.13776».rltHyperplaneMap`, `Papers.«arxiv-2507.13776».rltHyperplaneRhs`,
  `Papers.«arxiv-2507.13776».rltHyperplaneSet`, `Papers.«arxiv-2507.13776».rltEqualitiesSet`,
  `Papers.«arxiv-2507.13776».inter_rltCone_hyperplane_eq`.
- `Papers.«arxiv-2507.13776».projDualObj`, `Papers.«arxiv-2507.13776».projDualObjNew1`,
  `Papers.«arxiv-2507.13776».projDualObjNew2`,
  `Papers.«arxiv-2507.13776».projDualObj_eq_new1`,
  `Papers.«arxiv-2507.13776».projDualObjNew1_eq_new2`,
  `Papers.«arxiv-2507.13776».weak_duality_proj`,
  `Papers.«arxiv-2507.13776».IsProjKKT`, `Papers.«arxiv-2507.13776».kkt_duality_proj`,
  `Papers.«arxiv-2507.13776».hasGradientAt_projDualObjNew2`.

## Source correspondence

- Formalizes the convex lifting phase of `main.tex`
  (Subsection `subsec-CVX-phase`), including the projection problem, its dual formulations,
  `lemma-proj-JGJ`, and the reduced dual subproblem.

## Formalization notes

- In Subsection 3.3 of `arXiv:2507.13776v1`, the intermediate display for
  $\mathcal{K} = \{Y \in \mathbb{S}_+^{n+1} : \langle P P^\top, Y \rangle = 0\}$ with
  $P = [b^\top; -A^\top]$ writes $A x = b$ instead of the homogenized relation $A x = z b$
  (for instance, $Y = 0 \in \mathcal{K}$ has $z = 0$ and $A x = 0 \neq b$ whenever $b \neq 0$,
  as witnessed by `exists_mem_subspacePsdCone_rltConeMatrix_mulVec_ne`). Intersecting with
  $\mathcal{P} = \{Y : \mathcal{H}(Y) = q\}$ enforces $z = 1$, so the decomposition
  $\mathcal{K} \cap \mathcal{P} = \mathcal{F} \cap \mathbb{S}_+^{n+1}$
  (`inter_rltCone_hyperplane_eq`) and the reduced dual formulation (`projDualObj_eq_new2`)
  hold verbatim.
-/

@[expose] public section

namespace Papers.arxiv_2507_13776

open Matrix
open scoped Matrix

/-! ### Gram outer-product matrix and subspace-orthogonal PSD face -/

section SubspacePsdCone

/-- Symmetric Gram outer-product matrix `P * Pᵀ` in `Matrix.SymmFrobenius k` for `P : Matrix k r ℝ`.
-/
def gramOuter {k r : Type*} [Fintype r] (P : Matrix k r ℝ) : Matrix.SymmFrobenius k :=
  Matrix.SymmFrobenius.ofIsSymm (P * Pᵀ) (by ext i j; simp [Matrix.mul_apply, mul_comm])

/-- Definitional formula for `gramOuter`. -/
lemma gramOuter_def {k r : Type*} [Fintype r] (P : Matrix k r ℝ) :
    gramOuter P = Matrix.SymmFrobenius.ofIsSymm (P * Pᵀ)
      (by ext i j; simp [Matrix.mul_apply, mul_comm]) := rfl

/-- Underlying matrix of `gramOuter P` is `P * Pᵀ`. -/
@[simp, grind =] lemma toMatrix_gramOuter {k r : Type*} [Fintype r] (P : Matrix k r ℝ) :
    (gramOuter P).toMatrix = P * Pᵀ :=
  rfl

/-- Entry `(i, j)` of `(gramOuter P).toMatrix` equals `∑ l, P i l * P j l`. -/
@[simp, grind =] lemma toMatrix_gramOuter_apply {k r : Type*} [Fintype r]
    (P : Matrix k r ℝ) (i j : k) :
    (gramOuter P).toMatrix i j = ∑ l : r, P i l * P j l := by
  simp [Matrix.mul_apply]

/-- The Gram outer product of the zero matrix vanishes. -/
@[simp] lemma gramOuter_zero {k r : Type*} [Fintype r] :
    gramOuter (0 : Matrix k r ℝ) = 0 := by
  ext i j
  simp

/-- Negating `P` leaves `gramOuter P` unchanged. -/
@[simp] lemma gramOuter_neg {k r : Type*} [Fintype r] (P : Matrix k r ℝ) :
    gramOuter (-P) = gramOuter P := by
  ext i j
  simp

/-- For every `P : Matrix k r ℝ`, `gramOuter P` belongs to `ProperCone.psdCone k`. -/
theorem gramOuter_mem_psdCone {k r : Type*} [Fintype k] [Fintype r] (P : Matrix k r ℝ) :
    gramOuter P ∈ ProperCone.psdCone k := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_gramOuter]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose P

/-- Frobenius inner product of `gramOuter P` with `X` equals `(Pᵀ * X.toMatrix * P).trace`. -/
theorem inner_gramOuter_left {k r : Type*} [Fintype k] [Fintype r]
    (P : Matrix k r ℝ) (X : Matrix.SymmFrobenius k) :
    inner ℝ (gramOuter P) X = (Pᵀ * X.toMatrix * P).trace := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_gramOuter, Matrix.mul_assoc,
    Matrix.trace_mul_comm P]

/-- Right-paired Frobenius inner product of `X` with `gramOuter P` equals
`(Pᵀ * X.toMatrix * P).trace`. -/
theorem inner_gramOuter_right {k r : Type*} [Fintype k] [Fintype r]
    (X : Matrix.SymmFrobenius k) (P : Matrix k r ℝ) :
    inner ℝ X (gramOuter P) = (Pᵀ * X.toMatrix * P).trace := by
  rw [real_inner_comm, inner_gramOuter_left]

/-- Exposed face `{X ∈ ProperCone.psdCone k | inner ℝ (gramOuter P) X = 0}` of positive
semidefinite matrices orthogonal to `P * Pᵀ`. -/
noncomputable def subspacePsdCone {k r : Type*} [Fintype k] [Fintype r]
    (P : Matrix k r ℝ) : ProperCone ℝ (Matrix.SymmFrobenius k) where
  carrier := {X | X ∈ ProperCone.psdCone k ∧ inner ℝ (gramOuter P) X = 0}
  add_mem' {X Y} hX hY :=
    ⟨(ProperCone.psdCone k).add_mem hX.1 hY.1, by rw [inner_add_right, hX.2, hY.2, add_zero]⟩
  zero_mem' := ⟨(ProperCone.psdCone k).zero_mem, inner_zero_right _⟩
  smul_mem' c {X} hX := by
    refine ⟨(ProperCone.psdCone k).smul_mem hX.1 c.2, ?_⟩
    change inner ℝ (gramOuter P) ((c : ℝ) • X) = 0
    rw [inner_smul_right, hX.2, mul_zero]
  isClosed' :=
    (ProperCone.psdCone k).isClosed.inter
      (isClosed_singleton.preimage (continuous_const.inner continuous_id))

/-- Definitional carrier equality for `subspacePsdCone P`. -/
lemma subspacePsdCone_def {k r : Type*} [Fintype k] [Fintype r] (P : Matrix k r ℝ) :
    (subspacePsdCone P : Set (Matrix.SymmFrobenius k)) =
      {X | X ∈ ProperCone.psdCone k ∧ inner ℝ (gramOuter P) X = 0} :=
  rfl

/-- Membership in `subspacePsdCone P` means `X ∈ ProperCone.psdCone k` and
`inner ℝ (gramOuter P) X = 0`. -/
@[grind =] lemma mem_subspacePsdCone_iff {k r : Type*} [Fintype k] [Fintype r]
    {P : Matrix k r ℝ} {X : Matrix.SymmFrobenius k} :
    X ∈ subspacePsdCone P ↔ X ∈ ProperCone.psdCone k ∧ inner ℝ (gramOuter P) X = 0 :=
  .rfl

/-- `subspacePsdCone P` is a subcone of `ProperCone.psdCone k`. -/
theorem subspacePsdCone_le_psdCone {k r : Type*} [Fintype k] [Fintype r] (P : Matrix k r ℝ) :
    subspacePsdCone P ≤ ProperCone.psdCone k :=
  fun _ h ↦ h.1

/-- For `P = 0`, `subspacePsdCone 0` coincides with `ProperCone.psdCone k`. -/
@[simp] lemma subspacePsdCone_zero {k r : Type*} [Fintype k] [Fintype r] :
    subspacePsdCone (0 : Matrix k r ℝ) = ProperCone.psdCone k := by
  ext X
  simp [mem_subspacePsdCone_iff]

/-- Every `X ∈ subspacePsdCone P` satisfies `X.toMatrix * P = 0` and `Pᵀ * X.toMatrix = 0`. -/
theorem mul_eq_zero_of_mem_subspacePsdCone {k r : Type*} [Fintype k] [Fintype r]
    {P : Matrix k r ℝ} {X : Matrix.SymmFrobenius k} (hX : X ∈ subspacePsdCone P) :
    X.toMatrix * P = 0 ∧ Pᵀ * X.toMatrix = 0 := by
  have hmul : X.toMatrix * (P * Pᵀ) = 0 := by
    simpa only [toMatrix_gramOuter] using
      (ProperCone.inner_eq_zero_iff_comm_mul_eq_zero_of_mem_psdCone
        (gramOuter_mem_psdCone P) hX.1).mp hX.2
  have hprod : (X.toMatrix * P) * (X.toMatrix * P)ᴴ = 0 := by
    calc (X.toMatrix * P) * (X.toMatrix * P)ᴴ
      _ = (X.toMatrix * P) * (Pᵀ * X.toMatrix) := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
            X.transpose_toMatrix]
      _ = (X.toMatrix * (P * Pᵀ)) * X.toMatrix := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hmul, Matrix.zero_mul]
  have hXP : X.toMatrix * P = 0 :=
    Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [hprod, Matrix.trace_zero])
  have hPX : Pᵀ * X.toMatrix = 0 := by
    calc Pᵀ * X.toMatrix
      _ = Pᵀ * X.toMatrixᵀ := by rw [X.transpose_toMatrix]
      _ = (X.toMatrix * P)ᵀ := (Matrix.transpose_mul X.toMatrix P).symm
      _ = 0 := by rw [hXP, Matrix.transpose_zero]
  exact ⟨hXP, hPX⟩

/-- Characterization of `subspacePsdCone P` via `X.toMatrix * P = 0`. -/
theorem mem_subspacePsdCone_iff_mul_eq_zero {k r : Type*} [Fintype k] [Fintype r]
    {P : Matrix k r ℝ} {X : Matrix.SymmFrobenius k} :
    X ∈ subspacePsdCone P ↔ X ∈ ProperCone.psdCone k ∧ X.toMatrix * P = 0 := by
  refine ⟨fun h ↦ ⟨h.1, (mul_eq_zero_of_mem_subspacePsdCone h).1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_gramOuter, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, h2, Matrix.zero_mul, Matrix.trace_zero]

/-- Characterization of `subspacePsdCone P` via `Pᵀ * X.toMatrix = 0`. -/
theorem mem_subspacePsdCone_iff_transpose_mul_eq_zero {k r : Type*} [Fintype k] [Fintype r]
    {P : Matrix k r ℝ} {X : Matrix.SymmFrobenius k} :
    X ∈ subspacePsdCone P ↔ X ∈ ProperCone.psdCone k ∧ Pᵀ * X.toMatrix = 0 := by
  refine ⟨fun h ↦ ⟨h.1, (mul_eq_zero_of_mem_subspacePsdCone h).2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
  rw [inner_gramOuter_left, h2, Matrix.zero_mul, Matrix.trace_zero]

end SubspacePsdCone

/-! ### Orthogonal projector and congruence operator -/

section OrthProjectorAndCongruence

/-- When `P : Matrix k r ℝ` has full column rank `P.rank = Fintype.card r`, the Gram matrix
`Pᵀ * P` is positive definite. -/
theorem posDef_transpose_mul_self_of_rank_eq {k r : Type*} [Fintype k] [Fintype r]
    {P : Matrix k r ℝ} (hP : P.rank = Fintype.card r) :
    (Pᵀ * P).PosDef := by
  have hinj : Function.Injective P.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective P).mp hP
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self P hinj

/-- When `P : Matrix k r ℝ` has full column rank, `(Pᵀ * P).det` is a unit in `ℝ`. -/
theorem isUnit_det_transpose_mul_self_of_rank_eq {k r : Type*} [Fintype k] [Fintype r]
    [DecidableEq r] {P : Matrix k r ℝ} (hP : P.rank = Fintype.card r) :
    IsUnit (Pᵀ * P).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_self_of_rank_eq hP).isUnit

/-- Orthogonal projector `I - P * (Pᵀ * P)⁻¹ * Pᵀ` onto the orthogonal complement of the column
space of `P : Matrix k r ℝ`. -/
noncomputable def orthProjJ {k r : Type*} [Fintype k] [Fintype r] [DecidableEq k] [DecidableEq r]
    (P : Matrix k r ℝ) : Matrix k k ℝ :=
  1 - P * (Pᵀ * P)⁻¹ * Pᵀ

/-- Definitional formula for `orthProjJ`. -/
lemma orthProjJ_def {k r : Type*} [Fintype k] [Fintype r] [DecidableEq k] [DecidableEq r]
    (P : Matrix k r ℝ) : orthProjJ P = 1 - P * (Pᵀ * P)⁻¹ * Pᵀ := rfl

/-- Entrywise evaluation formula for `orthProjJ P`. -/
@[simp, grind =] lemma orthProjJ_apply {k r : Type*} [Fintype k] [Fintype r]
    [DecidableEq k] [DecidableEq r] (P : Matrix k r ℝ) (i j : k) :
    orthProjJ P i j = ((1 : Matrix k k ℝ) - P * (Pᵀ * P)⁻¹ * Pᵀ) i j := rfl

/-- Orthogonal projector associated with `P = 0` is the identity matrix `1`. -/
@[simp] lemma orthProjJ_zero {k r : Type*} [Fintype k] [Fintype r] [DecidableEq k] [DecidableEq r] :
    orthProjJ (0 : Matrix k r ℝ) = 1 := by
  simp [orthProjJ_def]

/-- `orthProjJ P` is symmetric (`(orthProjJ P)ᵀ = orthProjJ P`) for every `P : Matrix k r ℝ`. -/
theorem orthProjJ_isSymm {k r : Type*} [Fintype k] [Fintype r] [DecidableEq k] [DecidableEq r]
    (P : Matrix k r ℝ) : (orthProjJ P).IsSymm := by
  have hpsd : (Pᵀ * P).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self P
  have hinv : (Pᵀ * P)⁻¹ᵀ = (Pᵀ * P)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hpsd.inv.isHermitian.eq
  rw [orthProjJ_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hinv,
    Matrix.mul_assoc]

/-- Transpose of `orthProjJ P` equals `orthProjJ P`. -/
@[simp] lemma transpose_orthProjJ {k r : Type*} [Fintype k] [Fintype r]
    [DecidableEq k] [DecidableEq r] (P : Matrix k r ℝ) : (orthProjJ P)ᵀ = orthProjJ P :=
  orthProjJ_isSymm P

/-- Right multiplication by `P` annihilates `orthProjJ P` (`orthProjJ P * P = 0`) when `P` has full
column rank. -/
theorem orthProjJ_mul_P {k r : Type*} [Fintype k] [Fintype r] [DecidableEq k] [DecidableEq r]
    {P : Matrix k r ℝ} (hP : P.rank = Fintype.card r) :
    orthProjJ P * P = 0 := by
  rw [orthProjJ_def, Matrix.sub_mul, Matrix.one_mul]
  calc P - P * (Pᵀ * P)⁻¹ * Pᵀ * P
    _ = P - P * ((Pᵀ * P)⁻¹ * (Pᵀ * P)) := by simp only [Matrix.mul_assoc]
    _ = P - P * (1 : Matrix r r ℝ) := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_det_transpose_mul_self_of_rank_eq hP)]
    _ = 0 := by rw [Matrix.mul_one, sub_self]

/-- Left multiplication by `Pᵀ` annihilates `orthProjJ P` (`Pᵀ * orthProjJ P = 0`) when `P` has
full column rank. -/
theorem transpose_P_mul_orthProjJ {k r : Type*} [Fintype k] [Fintype r] [DecidableEq k]
    [DecidableEq r] {P : Matrix k r ℝ} (hP : P.rank = Fintype.card r) :
    Pᵀ * orthProjJ P = 0 := by
  calc Pᵀ * orthProjJ P
    _ = Pᵀ * (orthProjJ P)ᵀ := by rw [transpose_orthProjJ]
    _ = (orthProjJ P * P)ᵀ := (Matrix.transpose_mul (orthProjJ P) P).symm
    _ = 0 := by rw [orthProjJ_mul_P hP, Matrix.transpose_zero]

/-- `orthProjJ P` is idempotent (`orthProjJ P * orthProjJ P = orthProjJ P`) when `P` has full
column rank. -/
theorem orthProjJ_mul_self {k r : Type*} [Fintype k] [Fintype r] [DecidableEq k] [DecidableEq r]
    {P : Matrix k r ℝ} (hP : P.rank = Fintype.card r) :
    orthProjJ P * orthProjJ P = orthProjJ P := by
  conv_rhs => rw [orthProjJ_def]
  rw [orthProjJ_def, Matrix.mul_sub, Matrix.mul_one]
  calc orthProjJ P - orthProjJ P * (P * (Pᵀ * P)⁻¹ * Pᵀ)
    _ = orthProjJ P - (orthProjJ P * P) * (Pᵀ * P)⁻¹ * Pᵀ := by simp only [Matrix.mul_assoc]
    _ = orthProjJ P - 0 := by rw [orthProjJ_mul_P hP, Matrix.zero_mul, Matrix.zero_mul]
    _ = orthProjJ P := sub_zero _

/-- Congruence by `orthProjJ P` fixes every matrix in `subspacePsdCone P`. -/
theorem orthProjJ_mul_eq_self_of_mem {k r : Type*} [Fintype k] [Fintype r] [DecidableEq k]
    [DecidableEq r] {P : Matrix k r ℝ} {X : Matrix.SymmFrobenius k}
    (hX : X ∈ subspacePsdCone P) :
    orthProjJ P * X.toMatrix * orthProjJ P = X.toMatrix := by
  obtain ⟨hXP, hPX⟩ := mul_eq_zero_of_mem_subspacePsdCone hX
  have hleft : orthProjJ P * X.toMatrix = X.toMatrix := by
    rw [orthProjJ_def, Matrix.sub_mul, Matrix.one_mul]
    calc X.toMatrix - P * (Pᵀ * P)⁻¹ * Pᵀ * X.toMatrix
      _ = X.toMatrix - P * (Pᵀ * P)⁻¹ * (Pᵀ * X.toMatrix) := by simp only [Matrix.mul_assoc]
      _ = X.toMatrix := by rw [hPX, Matrix.mul_zero, sub_zero]
  rw [hleft, orthProjJ_def, Matrix.mul_sub, Matrix.mul_one]
  calc X.toMatrix - X.toMatrix * (P * (Pᵀ * P)⁻¹ * Pᵀ)
    _ = X.toMatrix - (X.toMatrix * P) * (Pᵀ * P)⁻¹ * Pᵀ := by simp only [Matrix.mul_assoc]
    _ = X.toMatrix := by rw [hXP, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- Symmetric matrix congruence linear map `G ↦ M * G * Mᵀ` on `Matrix.SymmFrobenius k`. -/
def conjSymm {k : Type*} [Fintype k] (M : Matrix k k ℝ) :
    Matrix.SymmFrobenius k →ₗ[ℝ] Matrix.SymmFrobenius k where
  toFun G := Matrix.SymmFrobenius.ofIsSymm (M * G.toMatrix * Mᵀ) <| by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, G.transpose_toMatrix, Matrix.mul_assoc]
  map_add' G₁ G₂ := by
    ext i j
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c G := by
    ext i j
    simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Definitional formula for `conjSymm`. -/
lemma conjSymm_def {k : Type*} [Fintype k] (M : Matrix k k ℝ) (G : Matrix.SymmFrobenius k) :
    conjSymm M G = Matrix.SymmFrobenius.ofIsSymm (M * G.toMatrix * Mᵀ) (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, G.transpose_toMatrix, Matrix.mul_assoc]) :=
  rfl

/-- Underlying matrix of `conjSymm M G` equals `M * G.toMatrix * Mᵀ`. -/
@[simp, grind =] lemma toMatrix_conjSymm {k : Type*} [Fintype k]
    (M : Matrix k k ℝ) (G : Matrix.SymmFrobenius k) :
    (conjSymm M G).toMatrix = M * G.toMatrix * Mᵀ :=
  rfl

/-- Congruence by `0` vanishes. -/
@[simp] lemma conjSymm_zero {k : Type*} [Fintype k] (G : Matrix.SymmFrobenius k) :
    conjSymm (0 : Matrix k k ℝ) G = 0 := by
  ext i j
  simp

/-- Congruence by the identity matrix `1` is the identity map. -/
@[simp] lemma conjSymm_one {k : Type*} [Fintype k] [DecidableEq k] (G : Matrix.SymmFrobenius k) :
    conjSymm (1 : Matrix k k ℝ) G = G := by
  ext i j
  simp

/-- Multiplicativity of congruence: `conjSymm (M * N) G = conjSymm M (conjSymm N G)`. -/
theorem conjSymm_mul {k : Type*} [Fintype k] (M N : Matrix k k ℝ) (G : Matrix.SymmFrobenius k) :
    conjSymm (M * N) G = conjSymm M (conjSymm N G) := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Adjoint identity for congruence: `inner ℝ (conjSymm M G) H = inner ℝ G (conjSymm Mᵀ H)`. -/
theorem inner_conjSymm_left {k : Type*} [Fintype k]
    (M : Matrix k k ℝ) (G H : Matrix.SymmFrobenius k) :
    inner ℝ (conjSymm M G) H = inner ℝ G (conjSymm Mᵀ H) := by
  simp only [Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_conjSymm, Matrix.transpose_transpose]
  calc (M * G.toMatrix * Mᵀ * H.toMatrix).trace
    _ = (M * (G.toMatrix * (Mᵀ * H.toMatrix))).trace := by simp only [Matrix.mul_assoc]
    _ = ((G.toMatrix * (Mᵀ * H.toMatrix)) * M).trace := Matrix.trace_mul_comm M _
    _ = (G.toMatrix * (Mᵀ * H.toMatrix * M)).trace := by simp only [Matrix.mul_assoc]

/-- When `M` is symmetric, `conjSymm M` is self-adjoint with respect to the Frobenius inner
product. -/
theorem inner_conjSymm_symm {k : Type*} [Fintype k] {M : Matrix k k ℝ} (hM : M.IsSymm)
    (G H : Matrix.SymmFrobenius k) :
    inner ℝ (conjSymm M G) H = inner ℝ G (conjSymm M H) := by
  rw [inner_conjSymm_left, hM.eq]

/-- Continuous linear map version of `conjSymm M` on `Matrix.SymmFrobenius k`. -/
noncomputable def conjSymmCLM {k : Type*} [Fintype k] (M : Matrix k k ℝ) :
    Matrix.SymmFrobenius k →L[ℝ] Matrix.SymmFrobenius k where
  toLinearMap := conjSymm M
  cont := LinearMap.continuous_of_finiteDimensional (conjSymm M)

/-- Definitional formula for `conjSymmCLM`. -/
lemma conjSymmCLM_def {k : Type*} [Fintype k] (M : Matrix k k ℝ) :
    ⇑(conjSymmCLM M) = conjSymm M :=
  rfl

/-- Evaluation of `conjSymmCLM M` agrees with `conjSymm M`. -/
@[simp, grind =] lemma conjSymmCLM_apply {k : Type*} [Fintype k]
    (M : Matrix k k ℝ) (G : Matrix.SymmFrobenius k) :
    conjSymmCLM M G = conjSymm M G :=
  rfl

/-- Underlying linear map of `conjSymmCLM M` is `conjSymm M`. -/
@[simp] lemma toLinearMap_conjSymmCLM {k : Type*} [Fintype k] (M : Matrix k k ℝ) :
    (conjSymmCLM M).toLinearMap = conjSymm M :=
  rfl

/-- `conjSymm M` preserves `ProperCone.psdCone k` for every matrix `M : Matrix k k ℝ`. -/
theorem conjSymm_mem_psdCone {k : Type*} [Fintype k] (M : Matrix k k ℝ)
    {G : Matrix.SymmFrobenius k} (hG : G ∈ ProperCone.psdCone k) :
    conjSymm M G ∈ ProperCone.psdCone k := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_conjSymm]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hG.mul_mul_conjTranspose_same M

/-- For full column rank `P`, `conjSymm (orthProjJ P) G` is Frobenius-orthogonal to `gramOuter P`
for every `G : Matrix.SymmFrobenius k`. -/
@[simp] theorem inner_gramOuter_conjSymm_orthProjJ {k r : Type*} [Fintype k] [Fintype r]
    [DecidableEq k] [DecidableEq r] {P : Matrix k r ℝ} (hP : P.rank = Fintype.card r)
    (G : Matrix.SymmFrobenius k) :
    inner ℝ (gramOuter P) (conjSymm (orthProjJ P) G) = 0 := by
  rw [← inner_conjSymm_symm (orthProjJ_isSymm P)]
  have hzero : conjSymm (orthProjJ P) (gramOuter P) = 0 := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [toMatrix_conjSymm, toMatrix_gramOuter, map_zero, transpose_orthProjJ]
    calc orthProjJ P * (P * Pᵀ) * orthProjJ P
      _ = (orthProjJ P * P) * (Pᵀ * orthProjJ P) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [orthProjJ_mul_P hP, Matrix.zero_mul]
  rw [hzero, inner_zero_left]

/-- For full column rank `P`, `conjSymm (orthProjJ P)` maps `ProperCone.psdCone k` into
`subspacePsdCone P`. -/
theorem conjSymm_orthProjJ_mem_subspacePsdCone {k r : Type*} [Fintype k] [Fintype r]
    [DecidableEq k] [DecidableEq r] {P : Matrix k r ℝ} (hP : P.rank = Fintype.card r)
    {G : Matrix.SymmFrobenius k} (hG : G ∈ ProperCone.psdCone k) :
    conjSymm (orthProjJ P) G ∈ subspacePsdCone P :=
  ⟨conjSymm_mem_psdCone (orthProjJ P) hG, inner_gramOuter_conjSymm_orthProjJ hP G⟩

/-- For full column rank `P`, `conjSymm (orthProjJ P)` is idempotent on `Matrix.SymmFrobenius k`.
-/
@[simp] theorem conjSymm_orthProjJ_idem {k r : Type*} [Fintype k] [Fintype r]
    [DecidableEq k] [DecidableEq r] {P : Matrix k r ℝ} (hP : P.rank = Fintype.card r)
    (G : Matrix.SymmFrobenius k) :
    conjSymm (orthProjJ P) (conjSymm (orthProjJ P) G) = conjSymm (orthProjJ P) G := by
  rw [← conjSymm_mul, orthProjJ_mul_self hP]

/-- `conjSymm (orthProjJ P)` acts as the identity on `subspacePsdCone P`. -/
theorem conjSymm_orthProjJ_of_mem {k r : Type*} [Fintype k] [Fintype r]
    [DecidableEq k] [DecidableEq r] {P : Matrix k r ℝ} {X : Matrix.SymmFrobenius k}
    (hX : X ∈ subspacePsdCone P) :
    conjSymm (orthProjJ P) X = X := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  rw [toMatrix_conjSymm, transpose_orthProjJ]
  exact orthProjJ_mul_eq_self_of_mem hX

end OrthProjectorAndCongruence

/-! ### Subspace-orthogonal PSD projection theorem and variational optimality -/

section SubspaceProjectionTheorem

/-- For any full-column-rank matrix `P : Matrix k r ℝ` and any symmetric matrix
`G : Matrix.SymmFrobenius k`, the metric projection onto `subspacePsdCone P` equals the
positive semidefinite projection of `J * G * J` where `J = orthProjJ P`. -/
theorem lemma_proj_JGJ {k r : Type*} [Fintype k] [Fintype r] [DecidableEq k] [DecidableEq r]
    {P : Matrix k r ℝ} (hP : P.rank = Fintype.card r) (G : Matrix.SymmFrobenius k) :
    (subspacePsdCone P).proj G = (ProperCone.psdCone k).proj (conjSymm (orthProjJ P) G) := by
  set J : Matrix k k ℝ := orthProjJ P
  set G' : Matrix.SymmFrobenius k := conjSymm J G
  set Y : Matrix.SymmFrobenius k := (ProperCone.psdCone k).proj G'
  have hJY_mem : conjSymm J Y ∈ ProperCone.psdCone k :=
    conjSymm_mem_psdCone J ((ProperCone.psdCone k).proj_mem G')
  have horth : inner ℝ (G' - conjSymm J Y) (conjSymm J Y - Y) = 0 := by
    have hJG' : conjSymm J G' = G' := conjSymm_orthProjJ_idem hP G
    calc inner ℝ (G' - conjSymm J Y) (conjSymm J Y - Y)
      _ = inner ℝ (conjSymm J (G' - Y)) (conjSymm J Y - Y) := by
          rw [map_sub, hJG']
      _ = inner ℝ (G' - Y) (conjSymm J (conjSymm J Y - Y)) :=
          inner_conjSymm_symm (orthProjJ_isSymm P) (G' - Y) (conjSymm J Y - Y)
      _ = 0 := by
          rw [map_sub, conjSymm_orthProjJ_idem hP Y, sub_self, inner_zero_right]
  have hle : inner ℝ (G' - Y) (conjSymm J Y - Y) ≤ 0 :=
    ProperCone.inner_sub_proj_le_zero hJY_mem
  have hnorm_le : ‖conjSymm J Y - Y‖ ^ 2 ≤ 0 := by
    have hsplit : G' - Y = (G' - conjSymm J Y) + (conjSymm J Y - Y) := by abel
    rw [hsplit, inner_add_left, horth, zero_add, real_inner_self_eq_norm_sq] at hle
    exact hle
  have hJY_eq : conjSymm J Y = Y := by
    have hzero : ‖conjSymm J Y - Y‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hY_mem : Y ∈ subspacePsdCone P := by
    rw [← hJY_eq]
    exact conjSymm_orthProjJ_mem_subspacePsdCone hP ((ProperCone.psdCone k).proj_mem G')
  have hinner_eq : ∀ X ∈ subspacePsdCone P, inner ℝ (G - Y) X = inner ℝ (G' - Y) X := by
    intro X hX
    calc inner ℝ (G - Y) X
      _ = inner ℝ (G - Y) (conjSymm J X) := by rw [conjSymm_orthProjJ_of_mem hX]
      _ = inner ℝ (conjSymm J (G - Y)) X :=
          (inner_conjSymm_symm (orthProjJ_isSymm P) (G - Y) X).symm
      _ = inner ℝ (G' - Y) X := by rw [map_sub, hJY_eq]
  symm
  rw [ProperCone.eq_proj_iff]
  refine ⟨hY_mem, ?_, ?_⟩
  · rw [hinner_eq Y hY_mem]
    exact ProperCone.inner_sub_proj_self (ProperCone.psdCone k) G'
  · rw [ProperCone.mem_polar_iff]
    intro X hX
    rw [real_inner_comm, hinner_eq X hX, real_inner_comm]
    exact ProperCone.mem_polar_iff.mp
      (ProperCone.sub_proj_mem_polar (ProperCone.psdCone k) G') X
      (subspacePsdCone_le_psdCone P hX)

/-- Strong convexity bound for metric projection onto `subspacePsdCone P`: for every
`Y ∈ subspacePsdCone P`, `‖proj G - G‖ ^ 2 + ‖Y - proj G‖ ^ 2 ≤ ‖Y - G‖ ^ 2`. -/
theorem norm_sub_sq_proj_add_norm_sq_le {k r : Type*} [Fintype k] [Fintype r]
    (P : Matrix k r ℝ) {G Y : Matrix.SymmFrobenius k} (hY : Y ∈ subspacePsdCone P) :
    ‖(subspacePsdCone P).proj G - G‖ ^ 2 + ‖Y - (subspacePsdCone P).proj G‖ ^ 2 ≤ ‖Y - G‖ ^ 2 := by
  set P₀ := (subspacePsdCone P).proj G
  have hsplit : Y - G = (Y - P₀) + (P₀ - G) := by abel
  have horth : 0 ≤ inner ℝ (Y - P₀) (P₀ - G) := by
    have hle := ProperCone.inner_sub_proj_le_zero (K := subspacePsdCone P) (z := G) hY
    rw [show P₀ - G = -(G - P₀) by abel, inner_neg_right, real_inner_comm]
    linarith
  rw [hsplit, norm_add_sq_real]
  linarith

/-- Variational optimality of `(subspacePsdCone P).proj G`: it minimizes `Y ↦ ‖Y - G‖ ^ 2` over
`subspacePsdCone P`. -/
theorem isMinOn_proj_subspacePsdCone {k r : Type*} [Fintype k] [Fintype r]
    (P : Matrix k r ℝ) (G : Matrix.SymmFrobenius k) :
    IsMinOn (fun Y ↦ ‖Y - G‖ ^ 2) (subspacePsdCone P : Set (Matrix.SymmFrobenius k))
      ((subspacePsdCone P).proj G) :=
  fun _ hY ↦ le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (norm_sub_sq_proj_add_norm_sq_le P (G := G) hY)

/-- Uniqueness of the squared-distance minimizer on `subspacePsdCone P`. -/
theorem eq_proj_subspacePsdCone_of_isMinOn {k r : Type*} [Fintype k] [Fintype r]
    (P : Matrix k r ℝ) (G Y : Matrix.SymmFrobenius k) (hY : Y ∈ subspacePsdCone P)
    (hmin : IsMinOn (fun Z ↦ ‖Z - G‖ ^ 2)
      (subspacePsdCone P : Set (Matrix.SymmFrobenius k)) Y) :
    Y = (subspacePsdCone P).proj G := by
  have hle : ‖Y - G‖ ^ 2 ≤ ‖(subspacePsdCone P).proj G - G‖ ^ 2 :=
    hmin ((subspacePsdCone P).proj_mem G)
  have hsq := norm_sub_sq_proj_add_norm_sq_le P (G := G) hY
  have hzero : ‖Y - (subspacePsdCone P).proj G‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end SubspaceProjectionTheorem

/-! ### Application to SDP-RLT projection subproblems and duality -/

section RltApplication

/-- `blockZ 0 = 0`. -/
@[simp] lemma blockZ_zero {n : Type*} :
    blockZ (0 : Matrix.SymmFrobenius (Unit ⊕ n)) = 0 := rfl

/-- Additivity of `blockZ`. -/
@[simp] lemma blockZ_add {n : Type*} (Y₁ Y₂ : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockZ (Y₁ + Y₂) = blockZ Y₁ + blockZ Y₂ := rfl

/-- Negation of `blockZ`. -/
@[simp] lemma blockZ_neg {n : Type*} (Y : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockZ (-Y) = -blockZ Y := rfl

/-- Subtraction of `blockZ`. -/
@[simp] lemma blockZ_sub {n : Type*} (Y₁ Y₂ : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockZ (Y₁ - Y₂) = blockZ Y₁ - blockZ Y₂ := rfl

/-- Scalar multiplication of `blockZ`. -/
@[simp] lemma blockZ_smul {n : Type*} (c : ℝ) (Y : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockZ (c • Y) = c * blockZ Y := rfl

/-- Coordinate `i` of `blockVec Y` equals `Y.toMatrix (.inr i) (.inl ())`. -/
@[simp, grind =] lemma blockVec_apply' {n : Type*} (Y : Matrix.SymmFrobenius (Unit ⊕ n)) (i : n) :
    blockVec Y i = Y.toMatrix (.inr i) (.inl ()) := rfl

/-- Top-row border entry `Y.toMatrix (.inl ()) (.inr i)` equals `blockVec Y i`. -/
@[simp] lemma toMatrix_inl_inr_eq_blockVec {n : Type*}
    (Y : Matrix.SymmFrobenius (Unit ⊕ n)) (i : n) :
    Y.toMatrix (.inl ()) (.inr i) = blockVec Y i :=
  Y.toMatrix_apply_comm (.inl ()) (.inr i)

/-- `blockVec 0 = 0`. -/
@[simp] lemma blockVec_zero {n : Type*} :
    blockVec (0 : Matrix.SymmFrobenius (Unit ⊕ n)) = 0 := rfl

/-- Additivity of `blockVec`. -/
@[simp] lemma blockVec_add {n : Type*} (Y₁ Y₂ : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockVec (Y₁ + Y₂) = blockVec Y₁ + blockVec Y₂ := rfl

/-- Negation of `blockVec`. -/
@[simp] lemma blockVec_neg {n : Type*} (Y : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockVec (-Y) = -blockVec Y := rfl

/-- Subtraction of `blockVec`. -/
@[simp] lemma blockVec_sub {n : Type*} (Y₁ Y₂ : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockVec (Y₁ - Y₂) = blockVec Y₁ - blockVec Y₂ := rfl

/-- Scalar multiplication of `blockVec`. -/
@[simp] lemma blockVec_smul {n : Type*} (c : ℝ) (Y : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockVec (c • Y) = c • blockVec Y := rfl

/-- Underlying matrix of `blockMat Y` is `Y.toMatrix.submatrix Sum.inr Sum.inr`. -/
@[simp, grind =] lemma toMatrix_blockMat {n : Type*} (Y : Matrix.SymmFrobenius (Unit ⊕ n)) :
    (blockMat Y).toMatrix = Y.toMatrix.submatrix Sum.inr Sum.inr := rfl

/-- `blockMat 0 = 0`. -/
@[simp] lemma blockMat_zero {n : Type*} :
    blockMat (0 : Matrix.SymmFrobenius (Unit ⊕ n)) = 0 := rfl

/-- Additivity of `blockMat`. -/
@[simp] lemma blockMat_add {n : Type*} (Y₁ Y₂ : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockMat (Y₁ + Y₂) = blockMat Y₁ + blockMat Y₂ := rfl

/-- Negation of `blockMat`. -/
@[simp] lemma blockMat_neg {n : Type*} (Y : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockMat (-Y) = -blockMat Y := rfl

/-- Subtraction of `blockMat`. -/
@[simp] lemma blockMat_sub {n : Type*} (Y₁ Y₂ : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockMat (Y₁ - Y₂) = blockMat Y₁ - blockMat Y₂ := rfl

/-- Scalar multiplication of `blockMat`. -/
@[simp] lemma blockMat_smul {n : Type*} (c : ℝ) (Y : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockMat (c • Y) = c • blockMat Y := rfl

/-- Constraint matrix `P = [bᵀ; -Aᵀ]` in `Matrix (Unit ⊕ Fin n) (Fin m) ℝ` defining the
homogenized linear equality face `subspacePsdCone (rltConeMatrix A b)` of the `SDP-RLT` cone. -/
def rltConeMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Matrix (Unit ⊕ Fin n) (Fin m) ℝ :=
  Matrix.fromRows (Matrix.replicateRow Unit b) (-Aᵀ)

/-- Definitional formula for `rltConeMatrix`. -/
lemma rltConeMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    rltConeMatrix A b = Matrix.fromRows (Matrix.replicateRow Unit b) (-Aᵀ) := rfl

/-- Top-row entry `(.inl (), j)` of `rltConeMatrix A b` equals `b j`. -/
@[simp, grind =] lemma rltConeMatrix_apply_inl {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : Fin m) :
    rltConeMatrix A b (.inl ()) j = b j := by
  simp [rltConeMatrix]

/-- Bottom-block entry `(.inr i, j)` of `rltConeMatrix A b` equals `-A j i`. -/
@[simp, grind =] lemma rltConeMatrix_apply_inr {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    rltConeMatrix A b (.inr i) j = -A j i := by
  simp [rltConeMatrix]

/-- If `A : Matrix (Fin m) (Fin n) ℝ` has full row rank `m`, then `rltConeMatrix A b` has full
column rank `m`. -/
theorem rank_rltConeMatrix_eq_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ)
    (hA : A.rank = m) :
    (rltConeMatrix A b).rank = m := by
  have hinjA : Function.Injective A.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective A).mp (hA.trans (Fintype.card_fin m).symm)
  have hcard : (rltConeMatrix A b).rank = Fintype.card (Fin m) ↔
      Function.Injective (rltConeMatrix A b).mulVec :=
    Matrix.rank_eq_card_iff_mulVec_injective (rltConeMatrix A b)
  rw [Fintype.card_fin, ← Matrix.coe_mulVecLin, injective_iff_map_eq_zero] at hcard
  rw [hcard]
  intro v hv
  apply hinjA
  dsimp only
  rw [Matrix.zero_vecMul]
  ext i
  have hvi : ((rltConeMatrix A b) *ᵥ v) (.inr i) = 0 := congrFun hv (.inr i)
  simp only [Matrix.mulVec, dotProduct, rltConeMatrix_apply_inr, neg_mul,
    Finset.sum_neg_distrib, neg_eq_zero] at hvi
  simpa only [Matrix.vecMul, dotProduct, Pi.zero_apply, mul_comm (v _)] using hvi

private lemma transpose_rltConeMatrix_mul_eq_zero_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    (rltConeMatrix A b)ᵀ * Y.toMatrix = 0 ↔
      A *ᵥ blockVec Y = blockZ Y • b ∧
        A * (blockMat Y).toMatrix = Matrix.vecMulVec b (blockVec Y) := by
  rw [← Matrix.ext_iff]
  simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    rltConeMatrix_apply_inl, rltConeMatrix_apply_inr, neg_mul, Finset.sum_neg_distrib,
    Sum.forall, forall_and, Unique.forall_iff]
  refine and_congr ?_ ?_
  · simp only [funext_iff, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      blockZ_def, blockVec_def]
    refine forall_congr' fun j ↦ ?_
    constructor <;> intro h <;> linarith
  · simp only [← Matrix.ext_iff, Matrix.mul_apply, Matrix.vecMulVec_apply, blockVec_def,
      toMatrix_blockMat_apply]
    refine forall₂_congr fun j l ↦ ?_
    have hcomm : Y.toMatrix (.inl ()) (.inr l) = Y.toMatrix (.inr l) (.inl ()) :=
      Y.toMatrix_apply_comm (.inl ()) (.inr l)
    constructor <;> intro h <;> rw [hcomm] at * <;> linarith

/-- Homogenized characterization of `subspacePsdCone (rltConeMatrix A b)`: a symmetric matrix
`Y = [z, xᵀ; x, X]` lies in `subspacePsdCone (rltConeMatrix A b)` if and only if `Y succeq 0`,
`A *ᵥ x = z • b`, and `A * X = Matrix.vecMulVec b x`. -/
theorem mem_subspacePsdCone_rltConeMatrix_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    Y ∈ subspacePsdCone (rltConeMatrix A b) ↔
      Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) ∧
        A *ᵥ blockVec Y = blockZ Y • b ∧
        A * (blockMat Y).toMatrix = Matrix.vecMulVec b (blockVec Y) := by
  rw [mem_subspacePsdCone_iff_transpose_mul_eq_zero, transpose_rltConeMatrix_mul_eq_zero_iff]

/-- Counterexample showing that membership in `subspacePsdCone (rltConeMatrix A b)` alone does
not imply the unhomogenized equation `A *ᵥ blockVec Y = b` whenever `b ≠ 0` (since `z = blockZ Y`
need not equal `1`). -/
theorem exists_mem_subspacePsdCone_rltConeMatrix_mulVec_ne {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) :
    ∃ Y ∈ subspacePsdCone (rltConeMatrix A b), A *ᵥ blockVec Y ≠ b := by
  refine ⟨0, (subspacePsdCone (rltConeMatrix A b)).zero_mem, ?_⟩
  rw [blockVec_zero, Matrix.mulVec_zero]
  exact hb.symm

/-- Linear hyperplane map `H(Y) = [diag_B(X) - x_B, z]` mapping
`Matrix.SymmFrobenius (Unit ⊕ Fin n)` to `EuclideanSpace ℝ (↥B ⊕ Unit)`. -/
noncomputable def rltHyperplaneMap {n : ℕ} (B : Finset (Fin n)) :
    Matrix.SymmFrobenius (Unit ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (↥B ⊕ Unit) :=
  let L : Matrix.SymmFrobenius (Unit ⊕ Fin n) →ₗ[ℝ] EuclideanSpace ℝ (↥B ⊕ Unit) :=
    { toFun := fun Y ↦ WithLp.toLp 2
        (Sum.elim (fun i : ↥B ↦ (blockMat Y).toMatrix i.1 i.1 - blockVec Y i.1)
          (fun _ : Unit ↦ blockZ Y))
      map_add' := fun Y₁ Y₂ ↦ by
        ext (i | ⟨⟨⟩⟩) <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      map_smul' := fun c Y ↦ by
        ext (i | ⟨⟨⟩⟩) <;> simp [mul_sub] }
  ⟨L, LinearMap.continuous_of_finiteDimensional L⟩

/-- Definitional formula for `rltHyperplaneMap`. -/
lemma rltHyperplaneMap_def {n : ℕ} (B : Finset (Fin n))
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    rltHyperplaneMap B Y = WithLp.toLp 2
      (Sum.elim (fun i : ↥B ↦ (blockMat Y).toMatrix i.1 i.1 - blockVec Y i.1)
        (fun _ : Unit ↦ blockZ Y)) :=
  rfl

/-- Binary-index coordinate `i : ↥B` of `rltHyperplaneMap B Y` equals
`(blockMat Y).toMatrix i.1 i.1 - blockVec Y i.1`. -/
@[simp, grind =] lemma rltHyperplaneMap_apply_inl {n : ℕ} (B : Finset (Fin n))
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (i : ↥B) :
    (rltHyperplaneMap B Y).ofLp (.inl i) = (blockMat Y).toMatrix i.1 i.1 - blockVec Y i.1 :=
  rfl

/-- Homogenizing scalar coordinate `.inr ()` of `rltHyperplaneMap B Y` equals `blockZ Y`. -/
@[simp, grind =] lemma rltHyperplaneMap_apply_inr {n : ℕ} (B : Finset (Fin n))
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    (rltHyperplaneMap B Y).ofLp (.inr ()) = blockZ Y :=
  rfl

/-- Right-hand side vector `q = [0_p, 1]` in `EuclideanSpace ℝ (↥B ⊕ Unit)`. -/
noncomputable def rltHyperplaneRhs {n : ℕ} (B : Finset (Fin n)) :
    EuclideanSpace ℝ (↥B ⊕ Unit) :=
  WithLp.toLp 2 (Sum.elim (fun _ : ↥B ↦ (0 : ℝ)) (fun _ : Unit ↦ (1 : ℝ)))

/-- Definitional formula for `rltHyperplaneRhs`. -/
lemma rltHyperplaneRhs_def {n : ℕ} (B : Finset (Fin n)) :
    rltHyperplaneRhs B =
      WithLp.toLp 2 (Sum.elim (fun _ : ↥B ↦ (0 : ℝ)) (fun _ : Unit ↦ (1 : ℝ))) :=
  rfl

/-- Binary-index coordinate of `rltHyperplaneRhs B` equals `0`. -/
@[simp, grind =] lemma rltHyperplaneRhs_apply_inl {n : ℕ} (B : Finset (Fin n)) (i : ↥B) :
    (rltHyperplaneRhs B).ofLp (.inl i) = 0 :=
  rfl

/-- Homogenizing scalar coordinate of `rltHyperplaneRhs B` equals `1`. -/
@[simp, grind =] lemma rltHyperplaneRhs_apply_inr {n : ℕ} (B : Finset (Fin n)) :
    (rltHyperplaneRhs B).ofLp (.inr ()) = 1 :=
  rfl

/-- Affine hyperplane `{Y | rltHyperplaneMap B Y = rltHyperplaneRhs B}` enforcing
`X_{ii} = x_i` for `i ∈ B` and `z = 1`. -/
def rltHyperplaneSet {n : Type*} (B : Finset n) :
    Set (Matrix.SymmFrobenius (Unit ⊕ n)) :=
  {Y | (∀ i ∈ B, (blockMat Y).toMatrix i i = blockVec Y i) ∧ blockZ Y = 1}

/-- Definitional formula for `rltHyperplaneSet`. -/
lemma rltHyperplaneSet_def {n : Type*} (B : Finset n) :
    rltHyperplaneSet B =
      {Y | (∀ i ∈ B, (blockMat Y).toMatrix i i = blockVec Y i) ∧ blockZ Y = 1} :=
  rfl

/-- Membership in `rltHyperplaneSet B` means `(∀ i ∈ B, (blockMat Y).toMatrix i i = blockVec Y i)`
and `blockZ Y = 1`. -/
@[simp, grind =] lemma mem_rltHyperplaneSet_iff {n : Type*}
    (B : Finset n) {Y : Matrix.SymmFrobenius (Unit ⊕ n)} :
    Y ∈ rltHyperplaneSet B ↔
      (∀ i ∈ B, (blockMat Y).toMatrix i i = blockVec Y i) ∧ blockZ Y = 1 :=
  .rfl

/-- Equivalence between `rltHyperplaneMap B Y = rltHyperplaneRhs B` and `Y ∈ rltHyperplaneSet B`. -/
@[simp] theorem rltHyperplaneMap_eq_rhs_iff {n : ℕ} (B : Finset (Fin n))
    {Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)} :
    rltHyperplaneMap B Y = rltHyperplaneRhs B ↔ Y ∈ rltHyperplaneSet B := by
  rw [mem_rltHyperplaneSet_iff]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi' := congrFun (congrArg WithLp.ofLp h) (.inl ⟨i, hi⟩)
      simp only [rltHyperplaneMap_apply_inl, rltHyperplaneRhs_apply_inl, sub_eq_zero] at hi'
      exact hi'
    · have hz := congrFun (congrArg WithLp.ofLp h) (.inr ())
      simpa only [rltHyperplaneMap_apply_inr, rltHyperplaneRhs_apply_inr] using hz
  · rintro ⟨hB, hz⟩
    ext (⟨i, hi⟩ | ⟨⟨⟩⟩)
    · simp [hB i hi]
    · simp [hz]

/-- Linear equality feasible set of the `SDP-RLT` relaxation:
`A *ᵥ x = b`, `A * X = b * xᵀ`, `X_{ii} = x_i` for `i ∈ B`, and `z = 1`. -/
def rltEqualitiesSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)) :=
  {Y | A *ᵥ blockVec Y = b ∧
    A * (blockMat Y).toMatrix = Matrix.vecMulVec b (blockVec Y) ∧
    (∀ i ∈ B, (blockMat Y).toMatrix i i = blockVec Y i) ∧
    blockZ Y = 1}

/-- Definitional formula for `rltEqualitiesSet`. -/
lemma rltEqualitiesSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) :
    rltEqualitiesSet A b B =
      {Y | A *ᵥ blockVec Y = b ∧
        A * (blockMat Y).toMatrix = Matrix.vecMulVec b (blockVec Y) ∧
        (∀ i ∈ B, (blockMat Y).toMatrix i i = blockVec Y i) ∧
        blockZ Y = 1} :=
  rfl

/-- Membership in `rltEqualitiesSet A b B`. -/
@[simp, grind =] lemma mem_rltEqualitiesSet_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) {Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)} :
    Y ∈ rltEqualitiesSet A b B ↔
      A *ᵥ blockVec Y = b ∧
        A * (blockMat Y).toMatrix = Matrix.vecMulVec b (blockVec Y) ∧
        (∀ i ∈ B, (blockMat Y).toMatrix i i = blockVec Y i) ∧
        blockZ Y = 1 :=
  .rfl

/-- Intersection of `subspacePsdCone (rltConeMatrix A b)` with `rltHyperplaneSet B` equals
`rltEqualitiesSet A b B ∩ ProperCone.psdCone (Unit ⊕ Fin n)`. -/
theorem inter_rltCone_hyperplane_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) :
    (subspacePsdCone (rltConeMatrix A b) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin n))) ∩
        rltHyperplaneSet B =
      rltEqualitiesSet A b B ∩
        (ProperCone.psdCone (Unit ⊕ Fin n) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin n))) := by
  ext Y
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_subspacePsdCone_rltConeMatrix_iff,
    mem_rltHyperplaneSet_iff, mem_rltEqualitiesSet_iff]
  constructor
  · rintro ⟨⟨hpsd, hAx, hAX⟩, hB, hz⟩
    rw [hz, one_smul] at hAx
    exact ⟨⟨hAx, hAX, hB, hz⟩, hpsd⟩
  · rintro ⟨⟨hAx, hAX, hB, hz⟩, hpsd⟩
    refine ⟨⟨hpsd, ?_, hAX⟩, hB, hz⟩
    rw [hz, one_smul]
    exact hAx

/-- Reduced hyperplane map `X ↦ rltHyperplaneMap B (conjSymm J X)` where
`J = orthProjJ (rltConeMatrix A b)`. -/
noncomputable def rltReducedMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) :
    Matrix.SymmFrobenius (Unit ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (↥B ⊕ Unit) :=
  (rltHyperplaneMap B).comp (conjSymmCLM (orthProjJ (rltConeMatrix A b)))

/-- Definitional formula for `rltReducedMap`. -/
lemma rltReducedMap_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) :
    rltReducedMap A b B =
      (rltHyperplaneMap B).comp (conjSymmCLM (orthProjJ (rltConeMatrix A b))) :=
  rfl

/-- Evaluation formula for `rltReducedMap`. -/
@[simp, grind =] lemma rltReducedMap_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (X : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    rltReducedMap A b B X =
      rltHyperplaneMap B (conjSymm (orthProjJ (rltConeMatrix A b)) X) :=
  rfl

/-- Adjoint of `rltReducedMap A b B` equals `conjSymm J ∘ (rltHyperplaneMap B).adjoint`. -/
@[simp] theorem adjoint_rltReducedMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (y : EuclideanSpace ℝ (↥B ⊕ Unit)) :
    (rltReducedMap A b B).adjoint y =
      conjSymm (orthProjJ (rltConeMatrix A b)) ((rltHyperplaneMap B).adjoint y) := by
  apply ext_inner_left ℝ
  intro X
  rw [ContinuousLinearMap.adjoint_inner_right, rltReducedMap_apply,
    ← ContinuousLinearMap.adjoint_inner_right (rltHyperplaneMap B),
    inner_conjSymm_symm (orthProjJ_isSymm (rltConeMatrix A b))]

/-- Dual objective function for projecting `G` onto `subspacePsdCone P ∩ rltHyperplaneSet B`. -/
noncomputable def projDualObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) : ℝ :=
  (1 / 2 : ℝ) *
      ‖(subspacePsdCone (rltConeMatrix A b)).proj (G + (rltHyperplaneMap B).adjoint y)‖ ^ 2 -
    inner ℝ (rltHyperplaneRhs B) y

/-- Definitional formula for `projDualObj`. -/
lemma projDualObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) :
    projDualObj A b B G y =
      (1 / 2 : ℝ) *
          ‖(subspacePsdCone (rltConeMatrix A b)).proj (G + (rltHyperplaneMap B).adjoint y)‖ ^ 2 -
        inner ℝ (rltHyperplaneRhs B) y :=
  rfl

/-- First reformulated dual objective using congruence by `J = orthProjJ (rltConeMatrix A b)` and
projection onto `ProperCone.psdCone (Unit ⊕ Fin n)`. -/
noncomputable def projDualObjNew1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) : ℝ :=
  (1 / 2 : ℝ) *
      ‖(ProperCone.psdCone (Unit ⊕ Fin n)).proj
        (conjSymm (orthProjJ (rltConeMatrix A b)) (G + (rltHyperplaneMap B).adjoint y))‖ ^ 2 -
    inner ℝ (rltHyperplaneRhs B) y

/-- Definitional formula for `projDualObjNew1`. -/
lemma projDualObjNew1_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) :
    projDualObjNew1 A b B G y =
      (1 / 2 : ℝ) *
          ‖(ProperCone.psdCone (Unit ⊕ Fin n)).proj
            (conjSymm (orthProjJ (rltConeMatrix A b))
              (G + (rltHyperplaneMap B).adjoint y))‖ ^ 2 -
        inner ℝ (rltHyperplaneRhs B) y :=
  rfl

/-- Second reformulated dual objective in terms of `Ĝ = conjSymm J G` and
`Ĥ = rltReducedMap A b B`. -/
noncomputable def projDualObjNew2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) : ℝ :=
  (1 / 2 : ℝ) *
      ‖(ProperCone.psdCone (Unit ⊕ Fin n)).proj
        (conjSymm (orthProjJ (rltConeMatrix A b)) G + (rltReducedMap A b B).adjoint y)‖ ^ 2 -
    inner ℝ (rltHyperplaneRhs B) y

/-- Definitional formula for `projDualObjNew2`. -/
lemma projDualObjNew2_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) :
    projDualObjNew2 A b B G y =
      (1 / 2 : ℝ) *
          ‖(ProperCone.psdCone (Unit ⊕ Fin n)).proj
            (conjSymm (orthProjJ (rltConeMatrix A b)) G +
              (rltReducedMap A b B).adjoint y)‖ ^ 2 -
        inner ℝ (rltHyperplaneRhs B) y :=
  rfl

private lemma rank_rltConeMatrix_eq_card {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ)
    (hA : A.rank = m) :
    (rltConeMatrix A b).rank = Fintype.card (Fin m) :=
  (rank_rltConeMatrix_eq_of_rank_eq b hA).trans (Fintype.card_fin m).symm

/-- Equivalence `projDualObj A b B G y = projDualObjNew1 A b B G y` for every `y` whenever `A` has
full row rank `m`. -/
theorem projDualObj_eq_new1 {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (hA : A.rank = m)
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) :
    projDualObj A b B G y = projDualObjNew1 A b B G y := by
  rw [projDualObj_def, projDualObjNew1_def,
    lemma_proj_JGJ (rank_rltConeMatrix_eq_card b hA)]

/-- Pointwise identity `projDualObjNew1 A b B G y = projDualObjNew2 A b B G y` for every `y`. -/
theorem projDualObjNew1_eq_new2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) :
    projDualObjNew1 A b B G y = projDualObjNew2 A b B G y := by
  rw [projDualObjNew1_def, projDualObjNew2_def, map_add, adjoint_rltReducedMap]

/-- Equivalence `projDualObj A b B G y = projDualObjNew2 A b B G y` for every `y` whenever `A` has
full row rank `m`. -/
theorem projDualObj_eq_new2 {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (hA : A.rank = m)
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) :
    projDualObj A b B G y = projDualObjNew2 A b B G y :=
  (projDualObj_eq_new1 b B G hA y).trans (projDualObjNew1_eq_new2 A b B G y)

private lemma duality_identity_aux {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    {Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)}
    (hHY : rltHyperplaneMap B Y = rltHyperplaneRhs B)
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) :
    ‖Y - G‖ ^ 2 / 2 + projDualObj A b B G y - ‖G‖ ^ 2 / 2 =
      (‖Y - (G + (rltHyperplaneMap B).adjoint y)‖ ^ 2 -
        ‖(subspacePsdCone (rltConeMatrix A b)).proj (G + (rltHyperplaneMap B).adjoint y) -
          (G + (rltHyperplaneMap B).adjoint y)‖ ^ 2) / 2 := by
  set P := rltConeMatrix A b
  set Z := G + (rltHyperplaneMap B).adjoint y
  have hZ : ‖Z‖ ^ 2 =
      ‖(subspacePsdCone P).proj Z‖ ^ 2 + ‖(subspacePsdCone P).proj Z - Z‖ ^ 2 := by
    have hpol : (subspacePsdCone P).polar.proj Z = Z - (subspacePsdCone P).proj Z :=
      eq_sub_of_add_eq' ((subspacePsdCone P).add_polar_proj_eq_self Z)
    rw [norm_sub_rev ((subspacePsdCone P).proj Z) Z, ← hpol]
    exact (subspacePsdCone P).norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq Z
  have hYZ : ‖Y - Z‖ ^ 2 =
      ‖Y - G‖ ^ 2 - 2 * inner ℝ (rltHyperplaneRhs B) y + ‖Z‖ ^ 2 - ‖G‖ ^ 2 := by
    have hadj : inner ℝ (Y - G) ((rltHyperplaneMap B).adjoint y) =
        inner ℝ (rltHyperplaneRhs B) y - inner ℝ G ((rltHyperplaneMap B).adjoint y) := by
      rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_right, hHY,
        ContinuousLinearMap.adjoint_inner_right]
    have hsub : Y - Z = (Y - G) - (rltHyperplaneMap B).adjoint y := by
      dsimp [Z]
      abel
    calc ‖Y - Z‖ ^ 2
      _ = ‖(Y - G) - (rltHyperplaneMap B).adjoint y‖ ^ 2 := by rw [hsub]
      _ = ‖Y - G‖ ^ 2 - 2 * inner ℝ (Y - G) ((rltHyperplaneMap B).adjoint y) +
            ‖(rltHyperplaneMap B).adjoint y‖ ^ 2 := norm_sub_sq_real _ _
      _ = ‖Y - G‖ ^ 2 - 2 * inner ℝ (rltHyperplaneRhs B) y +
            (‖G‖ ^ 2 + 2 * inner ℝ G ((rltHyperplaneMap B).adjoint y) +
              ‖(rltHyperplaneMap B).adjoint y‖ ^ 2) - ‖G‖ ^ 2 := by
          rw [hadj]; ring
      _ = ‖Y - G‖ ^ 2 - 2 * inner ℝ (rltHyperplaneRhs B) y + ‖Z‖ ^ 2 - ‖G‖ ^ 2 := by
          rw [← norm_add_sq_real G ((rltHyperplaneMap B).adjoint y)]
  rw [projDualObj_def]
  linarith

/-- Weak duality between the primal projection problem and the reduced dual problem: for every
primal feasible `Y ∈ subspacePsdCone (rltConeMatrix A b) ∩ rltHyperplaneSet B` and every dual
vector `y`, `‖G‖ ^ 2 / 2 - projDualObjNew2 A b B G y ≤ ‖Y - G‖ ^ 2 / 2`. -/
theorem weak_duality_proj {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (hA : A.rank = m)
    {Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)}
    (hY : Y ∈ (subspacePsdCone (rltConeMatrix A b) : Set _) ∩ rltHyperplaneSet B)
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) :
    ‖G‖ ^ 2 / 2 - projDualObjNew2 A b B G y ≤ ‖Y - G‖ ^ 2 / 2 := by
  have hid := duality_identity_aux A b B G ((rltHyperplaneMap_eq_rhs_iff B).mpr hY.2) y
  have hmin : ‖(subspacePsdCone (rltConeMatrix A b)).proj (G + (rltHyperplaneMap B).adjoint y) -
      (G + (rltHyperplaneMap B).adjoint y)‖ ^ 2 ≤
      ‖Y - (G + (rltHyperplaneMap B).adjoint y)‖ ^ 2 :=
    isMinOn_proj_subspacePsdCone (rltConeMatrix A b) (G + (rltHyperplaneMap B).adjoint y) hY.1
  rw [← projDualObj_eq_new2 b B G hA y]
  linarith

/-- Unscaled weak duality inequality `‖G‖ ^ 2 - 2 * projDualObjNew2 A b B G y ≤ ‖Y - G‖ ^ 2`. -/
theorem weak_duality_proj_unscaled {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (hA : A.rank = m)
    {Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)}
    (hY : Y ∈ (subspacePsdCone (rltConeMatrix A b) : Set _) ∩ rltHyperplaneSet B)
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) :
    ‖G‖ ^ 2 - 2 * projDualObjNew2 A b B G y ≤ ‖Y - G‖ ^ 2 := by
  linarith [weak_duality_proj b B G hA hY y]

/-- Karush-Kuhn-Tucker (KKT) optimality predicate for a primal-dual pair `(Y, y)` of the
`SDP-RLT` projection subproblem: primal feasibility in `subspacePsdCone (rltConeMatrix A b)` and
`rltHyperplaneSet B`, dual cone membership of the gradient residual
`Y - (G + (rltHyperplaneMap B).adjoint y)`, and complementary slackness. -/
def IsProjKKT {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G Y : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) : Prop :=
  Y ∈ subspacePsdCone (rltConeMatrix A b) ∧
    Y ∈ rltHyperplaneSet B ∧
    Y - (G + (rltHyperplaneMap B).adjoint y) ∈
      ProperCone.innerDual (subspacePsdCone (rltConeMatrix A b) : Set _) ∧
    inner ℝ Y (Y - (G + (rltHyperplaneMap B).adjoint y)) = 0

/-- Definitional formula for `IsProjKKT`. -/
lemma isProjKKT_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G Y : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) :
    IsProjKKT A b B G Y y =
      (Y ∈ subspacePsdCone (rltConeMatrix A b) ∧
        Y ∈ rltHyperplaneSet B ∧
        Y - (G + (rltHyperplaneMap B).adjoint y) ∈
          ProperCone.innerDual (subspacePsdCone (rltConeMatrix A b) : Set _) ∧
        inner ℝ Y (Y - (G + (rltHyperplaneMap B).adjoint y)) = 0) :=
  rfl

/-- Characterization of `IsProjKKT`. -/
@[grind =] lemma isProjKKT_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G Y : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) :
    IsProjKKT A b B G Y y ↔
      Y ∈ subspacePsdCone (rltConeMatrix A b) ∧
        Y ∈ rltHyperplaneSet B ∧
        Y - (G + (rltHyperplaneMap B).adjoint y) ∈
          ProperCone.innerDual (subspacePsdCone (rltConeMatrix A b) : Set _) ∧
        inner ℝ Y (Y - (G + (rltHyperplaneMap B).adjoint y)) = 0 :=
  .rfl

/-- Characterization of `IsProjKKT` via the reduced semidefinite projection and reduced
hyperplane equation. -/
theorem isProjKKT_iff_reduced_proj {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G Y : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) (hA : A.rank = m) :
    IsProjKKT A b B G Y y ↔
      Y = (ProperCone.psdCone (Unit ⊕ Fin n)).proj
        (conjSymm (orthProjJ (rltConeMatrix A b)) G + (rltReducedMap A b B).adjoint y) ∧
      rltReducedMap A b B Y = rltHyperplaneRhs B := by
  have hproj :
      (subspacePsdCone (rltConeMatrix A b)).proj (G + (rltHyperplaneMap B).adjoint y) =
        (ProperCone.psdCone (Unit ⊕ Fin n)).proj
          (conjSymm (orthProjJ (rltConeMatrix A b)) G + (rltReducedMap A b B).adjoint y) := by
    rw [lemma_proj_JGJ (rank_rltConeMatrix_eq_card b hA), map_add, adjoint_rltReducedMap]
  rw [isProjKKT_iff, ← hproj]
  constructor
  · rintro ⟨hK, hP, hdual, hcomp⟩
    have hYeq : Y =
        (subspacePsdCone (rltConeMatrix A b)).proj (G + (rltHyperplaneMap B).adjoint y) := by
      rw [ProperCone.eq_proj_iff]
      refine ⟨hK, ?_, ?_⟩
      · rw [show (G + (rltHyperplaneMap B).adjoint y) - Y =
            -(Y - (G + (rltHyperplaneMap B).adjoint y)) by abel,
          inner_neg_left, real_inner_comm, hcomp, neg_zero]
      · rw [ProperCone.mem_polar_iff_neg_mem_innerDual,
          show -((G + (rltHyperplaneMap B).adjoint y) - Y) =
            Y - (G + (rltHyperplaneMap B).adjoint y) by abel]
        exact hdual
    refine ⟨hYeq, ?_⟩
    rw [rltReducedMap_apply, conjSymm_orthProjJ_of_mem hK, (rltHyperplaneMap_eq_rhs_iff B).mpr hP]
  · rintro ⟨rfl, hred⟩
    set Y₀ := (subspacePsdCone (rltConeMatrix A b)).proj (G + (rltHyperplaneMap B).adjoint y)
    have hK : Y₀ ∈ subspacePsdCone (rltConeMatrix A b) :=
      (subspacePsdCone (rltConeMatrix A b)).proj_mem _
    have hP : Y₀ ∈ rltHyperplaneSet B := by
      rw [← rltHyperplaneMap_eq_rhs_iff B, ← conjSymm_orthProjJ_of_mem hK]
      exact hred
    refine ⟨hK, hP, ?_, ?_⟩
    · rw [← ProperCone.neg_mem_polar_iff_mem_innerDual,
        show -(Y₀ - (G + (rltHyperplaneMap B).adjoint y)) =
          (G + (rltHyperplaneMap B).adjoint y) - Y₀ by abel]
      exact (subspacePsdCone (rltConeMatrix A b)).sub_proj_mem_polar _
    · rw [real_inner_comm,
        show Y₀ - (G + (rltHyperplaneMap B).adjoint y) =
          -((G + (rltHyperplaneMap B).adjoint y) - Y₀) by abel,
        inner_neg_left, (subspacePsdCone (rltConeMatrix A b)).inner_sub_proj_self, neg_zero]

/-- KKT sufficiency and strong duality: if `(Y, y)` satisfies `IsProjKKT A b B G Y y` and `A` has
full row rank `m`, then `Y` minimizes `‖Z - G‖ ^ 2` over the primal feasible set, `y` minimizes
`projDualObjNew2 A b B G` globally, and strong duality holds with zero duality gap. -/
theorem kkt_duality_proj {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G Y : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) (hA : A.rank = m)
    (hKKT : IsProjKKT A b B G Y y) :
    IsMinOn (fun Z ↦ ‖Z - G‖ ^ 2)
        ((subspacePsdCone (rltConeMatrix A b) : Set _) ∩ rltHyperplaneSet B) Y ∧
      IsMinOn (projDualObjNew2 A b B G) Set.univ y ∧
      ‖Y - G‖ ^ 2 / 2 + projDualObjNew2 A b B G y = ‖G‖ ^ 2 / 2 := by
  obtain ⟨hYeq, _⟩ := (isProjKKT_iff_reduced_proj b B G Y y hA).mp hKKT
  have hYproj :
      Y = (subspacePsdCone (rltConeMatrix A b)).proj (G + (rltHyperplaneMap B).adjoint y) := by
    rw [hYeq, lemma_proj_JGJ (rank_rltConeMatrix_eq_card b hA), map_add,
      adjoint_rltReducedMap]
  have hid := duality_identity_aux A b B G ((rltHyperplaneMap_eq_rhs_iff B).mpr hKKT.2.1) y
  have hzero_rhs :
      (‖Y - (G + (rltHyperplaneMap B).adjoint y)‖ ^ 2 -
        ‖(subspacePsdCone (rltConeMatrix A b)).proj (G + (rltHyperplaneMap B).adjoint y) -
          (G + (rltHyperplaneMap B).adjoint y)‖ ^ 2) / 2 = 0 := by
    rw [← hYproj, sub_self]
    ring
  rw [hzero_rhs] at hid
  have hgap : ‖Y - G‖ ^ 2 / 2 + projDualObjNew2 A b B G y = ‖G‖ ^ 2 / 2 := by
    rw [← projDualObj_eq_new2 b B G hA y]
    linarith
  refine ⟨fun Z hZ ↦ ?_, fun y' _ ↦ ?_, hgap⟩
  · dsimp only
    have hweak := weak_duality_proj b B G hA hZ y
    have hhalf : ‖Y - G‖ ^ 2 / 2 ≤ ‖Z - G‖ ^ 2 / 2 := by linarith only [hgap, hweak]
    exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp hhalf
  · dsimp only
    have hweak := weak_duality_proj b B G hA ⟨hKKT.1, hKKT.2.1⟩ y'
    exact (eq_sub_of_add_eq' hgap).trans_le (sub_le_comm.mp hweak)

/-- Converse KKT theorem: any primal feasible `Y` and dual vector `y` with zero duality gap
satisfy `IsProjKKT A b B G Y y`. -/
theorem kkt_of_strong_duality_proj {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G Y : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) (hA : A.rank = m)
    (hY : Y ∈ (subspacePsdCone (rltConeMatrix A b) : Set _) ∩ rltHyperplaneSet B)
    (hgap : ‖Y - G‖ ^ 2 / 2 + projDualObjNew2 A b B G y = ‖G‖ ^ 2 / 2) :
    IsProjKKT A b B G Y y := by
  have hid := duality_identity_aux A b B G ((rltHyperplaneMap_eq_rhs_iff B).mpr hY.2) y
  rw [projDualObj_eq_new2 b B G hA y] at hid
  set Z := G + (rltHyperplaneMap B).adjoint y
  set Y₀ := (subspacePsdCone (rltConeMatrix A b)).proj Z
  have hnorm_eq : ‖Y - Z‖ ^ 2 = ‖Y₀ - Z‖ ^ 2 := by linarith
  have hmin : IsMinOn (fun W ↦ ‖W - Z‖ ^ 2)
      (subspacePsdCone (rltConeMatrix A b) : Set _) Y := by
    intro W hW
    dsimp only
    calc ‖Y - Z‖ ^ 2 = ‖Y₀ - Z‖ ^ 2 := hnorm_eq
      _ ≤ ‖W - Z‖ ^ 2 := isMinOn_proj_subspacePsdCone (rltConeMatrix A b) Z hW
  have hYeq : Y = Y₀ :=
    eq_proj_subspacePsdCone_of_isMinOn (rltConeMatrix A b) Z Y hY.1 hmin
  rw [isProjKKT_iff_reduced_proj b B G Y y hA]
  refine ⟨?_, ?_⟩
  · have hproj : Y₀ = (ProperCone.psdCone (Unit ⊕ Fin n)).proj
        (conjSymm (orthProjJ (rltConeMatrix A b)) Z) :=
      lemma_proj_JGJ (rank_rltConeMatrix_eq_card b hA) Z
    rw [hYeq, hproj]
    simp only [Z, map_add, adjoint_rltReducedMap]
  · rw [rltReducedMap_apply, conjSymm_orthProjJ_of_mem hY.1,
      (rltHyperplaneMap_eq_rhs_iff B).mpr hY.2]

private lemma hasGradientAt_half_norm_sq_proj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ProperCone ℝ E) (z : E) :
    HasGradientAt (fun w : E ↦ (1 / 2 : ℝ) * ‖K.proj w‖ ^ 2) (K.proj z) z := by
  open scoped Topology in
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hle : ∀ h : E, ‖(1 / 2 : ℝ) * ‖K.proj (z + h)‖ ^ 2 - (1 / 2 : ℝ) * ‖K.proj z‖ ^ 2 -
      (InnerProductSpace.toDual ℝ E (K.proj z)) h‖ ≤ ‖h‖ ^ 2 := by
    intro h
    set p := K.proj z
    set q := K.proj (z + h)
    have hsplit : ∀ w : E, ‖K.proj w‖ ^ 2 = ‖w‖ ^ 2 - ‖w - K.proj w‖ ^ 2 := by
      intro w
      have hpol : K.polar.proj w = w - K.proj w :=
        eq_sub_of_add_eq' (K.add_polar_proj_eq_self w)
      linarith [K.norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq w,
        show ‖K.polar.proj w‖ ^ 2 = ‖w - K.proj w‖ ^ 2 by rw [hpol]]
    have hdist_q : ‖(z + h) - q‖ ^ 2 ≤ ‖(z + h) - p‖ ^ 2 := by
      have hle_norm : ‖(z + h) - q‖ ≤ ‖(z + h) - p‖ := by
        rw [K.norm_sub_proj_eq_iInf (z + h)]
        have hbdd : BddBelow (Set.range fun w : K ↦ ‖(z + h) - w.1‖) :=
          ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
        exact ciInf_le hbdd ⟨p, K.proj_mem z⟩
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle_norm
    have hdist_p : ‖z - p‖ ^ 2 ≤ ‖z - q‖ ^ 2 := by
      have hle_norm : ‖z - p‖ ≤ ‖z - q‖ := by
        rw [K.norm_sub_proj_eq_iInf z]
        have hbdd : BddBelow (Set.range fun w : K ↦ ‖z - w.1‖) :=
          ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
        exact ciInf_le hbdd ⟨q, K.proj_mem (z + h)⟩
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle_norm
    have hlow : inner ℝ p h ≤ (1 / 2 : ℝ) * ‖q‖ ^ 2 - (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
      have h1 : ‖(z + h) - q‖ ^ 2 ≤ ‖z - p‖ ^ 2 + 2 * inner ℝ (z - p) h + ‖h‖ ^ 2 := by
        rw [show (z + h) - p = (z - p) + h by abel, norm_add_sq_real] at hdist_q
        exact hdist_q
      have h2 : ‖z + h‖ ^ 2 = ‖z‖ ^ 2 + 2 * inner ℝ z h + ‖h‖ ^ 2 := norm_add_sq_real z h
      have h3 : inner ℝ z h - inner ℝ (z - p) h = inner ℝ p h := by
        rw [← inner_sub_left, sub_sub_cancel]
      rw [hsplit (z + h), hsplit z]
      linarith
    have hhigh : (1 / 2 : ℝ) * ‖q‖ ^ 2 - (1 / 2 : ℝ) * ‖p‖ ^ 2 ≤ inner ℝ q h := by
      have h1 : ‖z - q‖ ^ 2 = ‖(z + h) - q‖ ^ 2 - 2 * inner ℝ ((z + h) - q) h + ‖h‖ ^ 2 := by
        rw [show z - q = ((z + h) - q) - h by abel, norm_sub_sq_real]
      have h2 : ‖z + h‖ ^ 2 = ‖z‖ ^ 2 + 2 * inner ℝ z h + ‖h‖ ^ 2 := norm_add_sq_real z h
      have h3 : inner ℝ z h - inner ℝ ((z + h) - q) h = inner ℝ q h - ‖h‖ ^ 2 := by
        rw [← inner_sub_left, show z - ((z + h) - q) = q - h by abel, inner_sub_left,
          real_inner_self_eq_norm_sq]
      rw [hsplit (z + h), hsplit z]
      linarith
    have hcs : inner ℝ q h - inner ℝ p h ≤ ‖h‖ ^ 2 := by
      rw [← inner_sub_left]
      have h1 := real_inner_le_norm (q - p) h
      have h2 : ‖q - p‖ ≤ ‖h‖ := by
        simpa [q, p, add_sub_cancel_left] using K.lipschitzWith_one_proj.norm_sub_le (z + h) z
      calc inner ℝ (q - p) h ≤ ‖q - p‖ * ‖h‖ := h1
        _ ≤ ‖h‖ * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
        _ = ‖h‖ ^ 2 := (sq ‖h‖).symm
    rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hbigO : (fun h : E ↦ (1 / 2 : ℝ) * ‖K.proj (z + h)‖ ^ 2 - (1 / 2 : ℝ) * ‖K.proj z‖ ^ 2 -
      (InnerProductSpace.toDual ℝ E (K.proj z)) h) =O[𝓝 (0 : E)] (fun h : E ↦ ‖h‖ ^ 2) :=
    Asymptotics.isBigO_of_le (𝓝 (0 : E)) fun h ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]
      exact hle h
  have hsqo : (fun h : E ↦ ‖h‖ ^ 2) =o[𝓝 (0 : E)] (id : E → E) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), id_eq, sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  exact hbigO.trans_isLittleO hsqo

/-- Exact gradient of the reduced dual objective `projDualObjNew2 A b B G` at `y`:
`∇ (projDualObjNew2 A b B G) y = rltReducedMap A b B ((psdCone _).proj (Ĝ + Ĥ^*(y))) - q`. -/
theorem hasGradientAt_projDualObjNew2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (G : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) :
    HasGradientAt (projDualObjNew2 A b B G)
      (rltReducedMap A b B
        ((ProperCone.psdCone (Unit ⊕ Fin n)).proj
          (conjSymm (orthProjJ (rltConeMatrix A b)) G + (rltReducedMap A b B).adjoint y)) -
        rltHyperplaneRhs B) y := by
  let Ghat : Matrix.SymmFrobenius (Unit ⊕ Fin n) := conjSymm (orthProjJ (rltConeMatrix A b)) G
  let L : EuclideanSpace ℝ (↥B ⊕ Unit) →L[ℝ] Matrix.SymmFrobenius (Unit ⊕ Fin n) :=
    (rltReducedMap A b B).adjoint
  have hg : HasFDerivAt (fun w ↦ Ghat + L w) L y := L.hasFDerivAt.const_add Ghat
  have hf : HasFDerivAt
      (fun Z : Matrix.SymmFrobenius (Unit ⊕ Fin n) ↦
        (1 / 2 : ℝ) * ‖(ProperCone.psdCone (Unit ⊕ Fin n)).proj Z‖ ^ 2)
      (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Unit ⊕ Fin n))
        ((ProperCone.psdCone (Unit ⊕ Fin n)).proj (Ghat + L y))) (Ghat + L y) :=
    (hasGradientAt_half_norm_sq_proj (ProperCone.psdCone (Unit ⊕ Fin n)) (Ghat + L y)).hasFDerivAt
  have hcomp := hf.comp y hg
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (↥B ⊕ Unit) ↦ inner ℝ (rltHyperplaneRhs B) w)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (↥B ⊕ Unit)) (rltHyperplaneRhs B)) y :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (↥B ⊕ Unit)) (rltHyperplaneRhs B)).hasFDerivAt
  have hsub : HasFDerivAt (projDualObjNew2 A b B G)
      ((InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Unit ⊕ Fin n))
          ((ProperCone.psdCone (Unit ⊕ Fin n)).proj (Ghat + L y))).comp L -
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (↥B ⊕ Unit)) (rltHyperplaneRhs B)) y :=
    hcomp.sub hlin
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (↥B ⊕ Unit))
        (rltReducedMap A b B
          ((ProperCone.psdCone (Unit ⊕ Fin n)).proj
            (conjSymm (orthProjJ (rltConeMatrix A b)) G + (rltReducedMap A b B).adjoint y)) -
          rltHyperplaneRhs B) =
      (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Unit ⊕ Fin n))
          ((ProperCone.psdCone (Unit ⊕ Fin n)).proj (Ghat + L y))).comp L -
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (↥B ⊕ Unit)) (rltHyperplaneRhs B) := by
    ext v
    simp only [sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      InnerProductSpace.toDual_apply_apply, map_sub]
    rw [ContinuousLinearMap.adjoint_inner_right]
  rwa [hdual]

/-- Stationary points of `projDualObjNew2 A b B G` yield KKT pairs and strong duality when `A` has
full row rank `m`. -/
theorem kkt_of_hasGradientAt_zero_projDualObjNew2 {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : Fin m → ℝ) (B : Finset (Fin n)) (G : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (↥B ⊕ Unit)) (hA : A.rank = m)
    (hgrad : HasGradientAt (projDualObjNew2 A b B G) 0 y) :
    IsProjKKT A b B G
      ((ProperCone.psdCone (Unit ⊕ Fin n)).proj
        (conjSymm (orthProjJ (rltConeMatrix A b)) G + (rltReducedMap A b B).adjoint y)) y := by
  have heq := (hasGradientAt_projDualObjNew2 A b B G y).unique hgrad
  rw [isProjKKT_iff_reduced_proj b B G _ y hA]
  exact ⟨rfl, sub_eq_zero.mp heq⟩

/-- Non-degenerate benchmark witness on `m = 1, n = 2, B = {0}` verifying joint satisfiability of
full row rank `A.rank = m`, nonzero right-hand side `b ≠ 0`, primal feasibility in
`subspacePsdCone (rltConeMatrix A b) ∩ rltHyperplaneSet B`, and KKT optimality. -/
theorem exists_nondegenerate_rlt_projection_witness :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (B : Finset (Fin 2))
      (Y : Matrix.SymmFrobenius (Unit ⊕ Fin 2)),
      A.rank = 1 ∧ b ≠ 0 ∧
        Y ∈ (subspacePsdCone (rltConeMatrix A b) : Set _) ∩ rltHyperplaneSet B ∧
        IsProjKKT A b B Y Y 0 := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ ![1, 1] j
  let b : Fin 1 → ℝ := ![1]
  let B : Finset (Fin 2) := {0}
  let v : EuclideanSpace ℝ (Unit ⊕ Fin 2) :=
    WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) ![1, 0])
  let Y : Matrix.SymmFrobenius (Unit ⊕ Fin 2) := Matrix.SymmFrobenius.outerSelf v
  have hrank : A.rank = 1 := by
    have hcard : A.rank = Fintype.card (Fin 1) ↔ Function.Injective A.vecMul :=
      Matrix.rank_eq_card_iff_vecMul_injective A
    rw [Fintype.card_fin, ← Matrix.coe_vecMulLinear, injective_iff_map_eq_zero] at hcard
    rw [hcard]
    intro u hu
    ext i
    fin_cases i
    have h0 : Matrix.vecMul u A 0 = 0 := congrFun hu 0
    simpa [A, Matrix.vecMul, dotProduct] using h0
  have hb : b ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hYpsd : Y ∈ ProperCone.psdCone (Unit ⊕ Fin 2) := ProperCone.outerSelf_mem_psdCone v
  have hAx : Matrix.mulVec A (blockVec Y) = blockZ Y • b := by
    ext i
    fin_cases i
    simp [A, b, Y, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, blockZ_def]
  have hAX : A * (blockMat Y).toMatrix = Matrix.vecMulVec b (blockVec Y) := by
    ext i j
    fin_cases i
    fin_cases j <;>
      simp [A, b, Y, v, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, blockVec_def]
  have hB : ∀ i ∈ B, (blockMat Y).toMatrix i i = blockVec Y i := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    simp [Y, v]
  have hz : blockZ Y = 1 := by simp [Y, v, blockZ_def]
  have hYcone : Y ∈ subspacePsdCone (rltConeMatrix A b) :=
    (mem_subspacePsdCone_rltConeMatrix_iff A b Y).mpr ⟨hYpsd, hAx, hAX⟩
  have hYhyp : Y ∈ rltHyperplaneSet B := (mem_rltHyperplaneSet_iff B).mpr ⟨hB, hz⟩
  refine ⟨A, b, B, Y, hrank, hb, ⟨hYcone, hYhyp⟩, ?_⟩
  rw [isProjKKT_iff]
  refine ⟨hYcone, hYhyp, ?_, ?_⟩
  · simp
  · simp

end RltApplication

end Papers.arxiv_2507_13776
