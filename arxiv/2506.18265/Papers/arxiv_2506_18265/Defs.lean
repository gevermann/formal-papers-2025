module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel de Roux, Zedong Peng, David E.
   Bernal Neira, "Spectral Outer-Approximation Algorithms for Binary Semidefinite Problems",
   arXiv:2506.18265 (v1), https://arxiv.org/abs/2506.18265v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Shared Core Problem Structures and Feasibility Predicates (`arXiv:2506.18265v1`)

This module defines the shared core structures, objective functions, and feasibility/optimality
predicates for Daniel de Roux, Zedong Peng, and David E. Bernal Neira,
"Spectral Outer-Approximation Algorithms for Binary Semidefinite Problems" (`arXiv:2506.18265v1`):

- `frobInner`: Frobenius inner product `Matrix.frobInner A B = tr(A Bᵀ)` on
  `Matrix (Fin n) (Fin n) ℝ`.
- `ISDP`, `ISDP.IsFeasible`, `ISDP.IsRelaxFeasible`, `ISDP.IsBSDP`, `ISDP.obj`, `ISDP.IsOptimal`:
  integer and binary semidefinite programs (`\eqref{ISDP}`).
- `BQCQP`, `BQCQP.IsFeasible`, `BQCQP.obj`, `BQCQP.IsOptimal`, `BQCQP.IsBSDPFeasible`,
  `BQCQP.bsdpObj`, `BQCQP.IsBSDPOptimal`: binary quadratically constrained quadratic programs
  (`\eqref{BQCQP}`) and their repaired BSDP reformulation (`\eqref{BSDP}`).
-/

open scoped Matrix
open PaperLib

public section

namespace Papers.arxiv_2506_18265

/-- Frobenius inner product `⟨A, B⟩ = tr(A Bᵀ)` on real `n × n` matrices, recalling
`Matrix.frobInner`. -/
abbrev frobInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.frobInner A B

/-- Definitional formula for `frobInner`. -/
lemma frobInner_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A B = (A * Bᵀ).trace := rfl

/-- Integer semidefinite program with symmetric `n × n` matrix variable, `r` linear trace
constraints, and integer box bounds on an entry subset `L`. -/
structure ISDP (n r : ℕ) where
  /-- Symmetric objective coefficient matrix `C`. -/
  C : Matrix (Fin n) (Fin n) ℝ
  /-- Proof that `C` is symmetric. -/
  hC : C.IsSymm
  /-- Constraint coefficient matrices `A_1, ..., A_r`. -/
  A : Fin r → Matrix (Fin n) (Fin n) ℝ
  /-- Proof that every `A_i` is symmetric. -/
  hA : ∀ i, (A i).IsSymm
  /-- Right-hand side scalars `b_1, ..., b_r`. -/
  b : Fin r → ℝ
  /-- Index subset `L` of entries constrained to take integer values. -/
  L : Set (Fin n × Fin n)
  /-- Upper bounds `u_{ij}` on entries `(i, j) ∈ L`. -/
  u : Fin n → Fin n → ℝ
  /-- Lower bounds `l_{ij}` on entries `(i, j) ∈ L`. -/
  l : Fin n → Fin n → ℝ

/-- Feasibility of `X` for `P : ISDP n r`. -/
@[expose] def ISDP.IsFeasible {n r : ℕ} (P : ISDP n r) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ (∀ i : Fin r, frobInner (P.A i) X = P.b i) ∧
    ∀ p ∈ P.L, P.l p.1 p.2 ≤ X p.1 p.2 ∧ X p.1 p.2 ≤ P.u p.1 p.2 ∧
      ∃ z : ℤ, X p.1 p.2 = (z : ℝ)

lemma ISDP.isFeasible_def {n r : ℕ} (P : ISDP n r) (X : Matrix (Fin n) (Fin n) ℝ) :
    P.IsFeasible X = (X.PosSemidef ∧ (∀ i : Fin r, frobInner (P.A i) X = P.b i) ∧
      ∀ p ∈ P.L, P.l p.1 p.2 ≤ X p.1 p.2 ∧ X p.1 p.2 ≤ P.u p.1 p.2 ∧
        ∃ z : ℤ, X p.1 p.2 = (z : ℝ)) := rfl

@[simp, grind =] lemma ISDP.isFeasible_iff {n r : ℕ} (P : ISDP n r)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    P.IsFeasible X ↔ X.PosSemidef ∧ (∀ i : Fin r, frobInner (P.A i) X = P.b i) ∧
      ∀ p ∈ P.L, P.l p.1 p.2 ≤ X p.1 p.2 ∧ X p.1 p.2 ≤ P.u p.1 p.2 ∧
        ∃ z : ℤ, X p.1 p.2 = (z : ℝ) := .rfl

/-- Continuous semidefinite relaxation feasibility obtained by dropping integrality on `L`. -/
@[expose] def ISDP.IsRelaxFeasible {n r : ℕ} (P : ISDP n r)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ ∀ i : Fin r, frobInner (P.A i) X = P.b i

lemma ISDP.isRelaxFeasible_def {n r : ℕ} (P : ISDP n r) (X : Matrix (Fin n) (Fin n) ℝ) :
    P.IsRelaxFeasible X = (X.PosSemidef ∧ ∀ i : Fin r, frobInner (P.A i) X = P.b i) := rfl

@[simp, grind =] lemma ISDP.isRelaxFeasible_iff {n r : ℕ} (P : ISDP n r)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    P.IsRelaxFeasible X ↔ X.PosSemidef ∧ ∀ i : Fin r, frobInner (P.A i) X = P.b i := .rfl

/-- Binary semidefinite program (`BSDP`) subclass restricting entries in `L` to `{0, 1}`. -/
@[expose] def ISDP.IsBSDP {n r : ℕ} (P : ISDP n r) : Prop :=
  ∀ p ∈ P.L, P.l p.1 p.2 = 0 ∧ P.u p.1 p.2 = 1

lemma ISDP.isBSDP_def {n r : ℕ} (P : ISDP n r) :
    P.IsBSDP = (∀ p ∈ P.L, P.l p.1 p.2 = 0 ∧ P.u p.1 p.2 = 1) := rfl

@[simp, grind =] lemma ISDP.isBSDP_iff {n r : ℕ} (P : ISDP n r) :
    P.IsBSDP ↔ ∀ p ∈ P.L, P.l p.1 p.2 = 0 ∧ P.u p.1 p.2 = 1 := .rfl

/-- Objective value `⟨C, X⟩` of `P : ISDP n r`. -/
@[expose] def ISDP.obj {n r : ℕ} (P : ISDP n r) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frobInner P.C X

lemma ISDP.obj_def {n r : ℕ} (P : ISDP n r) (X : Matrix (Fin n) (Fin n) ℝ) :
    P.obj X = frobInner P.C X := rfl

@[simp, grind =] lemma ISDP.obj_apply {n r : ℕ} (P : ISDP n r) (X : Matrix (Fin n) (Fin n) ℝ) :
    P.obj X = frobInner P.C X := rfl

/-- Optimality of `X` for `P : ISDP n r`. -/
@[expose] def ISDP.IsOptimal {n r : ℕ} (P : ISDP n r) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.IsFeasible X ∧ ∀ X', P.IsFeasible X' → P.obj X ≤ P.obj X'

lemma ISDP.isOptimal_def {n r : ℕ} (P : ISDP n r) (X : Matrix (Fin n) (Fin n) ℝ) :
    P.IsOptimal X = (P.IsFeasible X ∧ ∀ X', P.IsFeasible X' → P.obj X ≤ P.obj X') := rfl

@[simp, grind =] lemma ISDP.isOptimal_iff {n r : ℕ} (P : ISDP n r)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    P.IsOptimal X ↔ P.IsFeasible X ∧ ∀ X', P.IsFeasible X' → P.obj X ≤ P.obj X' := .rfl

/-- Binary quadratically constrained quadratic program (`BQCQP`) in `n` binary variables with `r`
quadratic inequality constraints and `q` linear equality constraints. -/
structure BQCQP (n r q : ℕ) where
  /-- Symmetric objective quadratic matrix `C`. -/
  C : Matrix (Fin n) (Fin n) ℝ
  /-- Proof that `C` is symmetric. -/
  hC : C.IsSymm
  /-- Linear objective vector `d_0` (entering as `2 d_0ᵀ x`). -/
  d0 : Fin n → ℝ
  /-- Symmetric quadratic constraint matrices `A_1, ..., A_r`. -/
  A : Fin r → Matrix (Fin n) (Fin n) ℝ
  /-- Proof that every `A_i` is symmetric. -/
  hA : ∀ i, (A i).IsSymm
  /-- Linear constraint vectors `d_1, ..., d_r` (entering as `2 d_iᵀ x`). -/
  d : Fin r → Fin n → ℝ
  /-- Right-hand side bounds `b_1, ..., b_r`. -/
  b : Fin r → ℝ
  /-- Linear equality constraint matrix `D`. -/
  D : Matrix (Fin q) (Fin n) ℝ
  /-- Linear equality right-hand side vector `t`. -/
  t : Fin q → ℝ

/-- Feasibility of `x : Fin n → ℝ` for `P : BQCQP n r q`. -/
@[expose] def BQCQP.IsFeasible {n r q : ℕ} (P : BQCQP n r q) (x : Fin n → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec x ∧
    (∀ i : Fin r, x ⬝ᵥ (P.A i *ᵥ x) + 2 * (P.d i ⬝ᵥ x) ≤ P.b i) ∧ P.D *ᵥ x = P.t

lemma BQCQP.isFeasible_def {n r q : ℕ} (P : BQCQP n r q) (x : Fin n → ℝ) :
    P.IsFeasible x = (UnitCommitment.IsBinaryVec x ∧
      (∀ i : Fin r, x ⬝ᵥ (P.A i *ᵥ x) + 2 * (P.d i ⬝ᵥ x) ≤ P.b i) ∧ P.D *ᵥ x = P.t) := rfl

@[simp, grind =] lemma BQCQP.isFeasible_iff {n r q : ℕ} (P : BQCQP n r q) (x : Fin n → ℝ) :
    P.IsFeasible x ↔ UnitCommitment.IsBinaryVec x ∧
      (∀ i : Fin r, x ⬝ᵥ (P.A i *ᵥ x) + 2 * (P.d i ⬝ᵥ x) ≤ P.b i) ∧ P.D *ᵥ x = P.t := .rfl

/-- Objective function `xᵀ C x + 2 d_0ᵀ x` of `P : BQCQP n r q`. -/
@[expose] def BQCQP.obj {n r q : ℕ} (P : BQCQP n r q) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (P.C *ᵥ x) + 2 * (P.d0 ⬝ᵥ x)

lemma BQCQP.obj_def {n r q : ℕ} (P : BQCQP n r q) (x : Fin n → ℝ) :
    P.obj x = x ⬝ᵥ (P.C *ᵥ x) + 2 * (P.d0 ⬝ᵥ x) := rfl

@[simp, grind =] lemma BQCQP.obj_apply {n r q : ℕ} (P : BQCQP n r q) (x : Fin n → ℝ) :
    P.obj x = x ⬝ᵥ (P.C *ᵥ x) + 2 * (P.d0 ⬝ᵥ x) := rfl

/-- Optimality of `x` for `P : BQCQP n r q`. -/
@[expose] def BQCQP.IsOptimal {n r q : ℕ} (P : BQCQP n r q) (x : Fin n → ℝ) : Prop :=
  P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.obj x ≤ P.obj x'

lemma BQCQP.isOptimal_def {n r q : ℕ} (P : BQCQP n r q) (x : Fin n → ℝ) :
    P.IsOptimal x = (P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.obj x ≤ P.obj x') := rfl

@[simp, grind =] lemma BQCQP.isOptimal_iff {n r q : ℕ} (P : BQCQP n r q) (x : Fin n → ℝ) :
    P.IsOptimal x ↔ P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.obj x ≤ P.obj x' := .rfl

/-- Feasibility of `(X, x)` for the repaired BSDP reformulation of `P : BQCQP n r q`, retaining
the factor `2 * (P.d i ⬝ᵥ x)` in the inequality constraints. -/
@[expose] def BQCQP.IsBSDPFeasible {n r q : ℕ} (P : BQCQP n r q)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin r, frobInner (P.A i) X + 2 * (P.d i ⬝ᵥ x) ≤ P.b i) ∧ P.D *ᵥ x = P.t ∧
    (X - Matrix.vecMulVec x x).PosSemidef ∧ X.diag = x ∧ UnitCommitment.IsBinaryVec x

lemma BQCQP.isBSDPFeasible_def {n r q : ℕ} (P : BQCQP n r q)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsBSDPFeasible X x = ((∀ i : Fin r, frobInner (P.A i) X + 2 * (P.d i ⬝ᵥ x) ≤ P.b i) ∧
      P.D *ᵥ x = P.t ∧ (X - Matrix.vecMulVec x x).PosSemidef ∧
      X.diag = x ∧ UnitCommitment.IsBinaryVec x) := rfl

@[simp, grind =] lemma BQCQP.isBSDPFeasible_iff {n r q : ℕ} (P : BQCQP n r q)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsBSDPFeasible X x ↔ (∀ i : Fin r, frobInner (P.A i) X + 2 * (P.d i ⬝ᵥ x) ≤ P.b i) ∧
      P.D *ᵥ x = P.t ∧ (X - Matrix.vecMulVec x x).PosSemidef ∧
      X.diag = x ∧ UnitCommitment.IsBinaryVec x := .rfl

/-- Objective value `⟨C, X⟩ + 2 d_0ᵀ x` of the BSDP reformulation. -/
@[expose] def BQCQP.bsdpObj {n r q : ℕ} (P : BQCQP n r q)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  frobInner P.C X + 2 * (P.d0 ⬝ᵥ x)

lemma BQCQP.bsdpObj_def {n r q : ℕ} (P : BQCQP n r q)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.bsdpObj X x = frobInner P.C X + 2 * (P.d0 ⬝ᵥ x) := rfl

@[simp, grind =] lemma BQCQP.bsdpObj_apply {n r q : ℕ} (P : BQCQP n r q)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.bsdpObj X x = frobInner P.C X + 2 * (P.d0 ⬝ᵥ x) := rfl

/-- Optimality of `(X, x)` for the repaired BSDP reformulation of `P : BQCQP n r q`. -/
@[expose] def BQCQP.IsBSDPOptimal {n r q : ℕ} (P : BQCQP n r q)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  P.IsBSDPFeasible X x ∧ ∀ X' x', P.IsBSDPFeasible X' x' → P.bsdpObj X x ≤ P.bsdpObj X' x'

lemma BQCQP.isBSDPOptimal_def {n r q : ℕ} (P : BQCQP n r q)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsBSDPOptimal X x =
      (P.IsBSDPFeasible X x ∧ ∀ X' x', P.IsBSDPFeasible X' x' → P.bsdpObj X x ≤ P.bsdpObj X' x') :=
  rfl

@[simp, grind =] lemma BQCQP.isBSDPOptimal_iff {n r q : ℕ} (P : BQCQP n r q)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsBSDPOptimal X x ↔
      P.IsBSDPFeasible X x ∧ ∀ X' x', P.IsBSDPFeasible X' x' → P.bsdpObj X x ≤ P.bsdpObj X' x' :=
  .rfl

end Papers.arxiv_2506_18265

end
