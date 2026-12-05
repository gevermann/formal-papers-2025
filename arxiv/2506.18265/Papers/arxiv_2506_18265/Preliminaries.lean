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

public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import PaperLib.Optimization.Conic.CuttingPlane
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Papers.arxiv_2506_18265.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Preliminaries, BQCQP-to-BSDP Reformulation, and Benchmark Applications

This module formalizes under standard Lean axioms the optimization preliminaries (Section 2)
and benchmark applications (Section 5) of Daniel de Roux, Zedong Peng, and David E. Bernal Neira,
"Spectral Outer-Approximation Algorithms for Binary Semidefinite Problems" (`arXiv:2506.18265v1`):

1. **Frobenius matrix inner product**: `frobInner A B = Matrix.frobInner A B = (A * Bᵀ).trace`
   with symmetry, bilinearity, quadratic-form pairing against rank-one outer products, and
   positive-semidefinite nonnegativity.
2. **Integer and binary semidefinite programs (`ISDP`)**: symmetric conic programs with integer
   box constraints, their continuous semidefinite relaxation, and the binary subclass `ISDP.IsBSDP`.
3. **Binary quadratically constrained quadratic programs (`BQCQP`) and exact `BSDP` reformulation**:
   rank-one recovery `eq_vecMulVec_of_posSemidef_sub_diag_eq`, block-border Schur equivalence
   `posSemidef_sub_vecMulVec_iff_blockBorder`, and the full exact equivalence `bqcqp_equiv_bsdp`.
4. **Section 5 benchmark applications**: cardinality-constrained Boolean least squares
   (`BLSProblem` and `bls_equiv_blssdp`) and the quadratic knapsack problem (`QKPProblem` and
   `qkp_equiv_qksdp`), together with non-degenerate `Fin 2` feasibility and optimality witnesses.

## Main declarations

- `frobInner`, `frobInner_comm`, `frobInner_eq_trace_mul`, `frobInner_vecMulVec`,
  `frobInner_nonneg`.
- `ISDP`, `ISDP.IsFeasible`, `ISDP.IsRelaxFeasible`, `ISDP.IsBSDP`, `ISDP.obj`, `ISDP.IsOptimal`,
  `ISDP.isRelaxFeasible_of_isFeasible`.
- `BQCQP`, `BQCQP.IsFeasible`, `BQCQP.obj`, `BQCQP.IsOptimal`, `BQCQP.IsBSDPFeasible`,
  `BQCQP.bsdpObj`, `BQCQP.IsBSDPOptimal`.
- `eq_vecMulVec_of_posSemidef_sub_diag_eq`, `posSemidef_sub_vecMulVec_iff_blockBorder`,
  `bqcqp_equiv_bsdp`.
- `BQCQP.IsLiteralBSDPFeasible`, `bsdp_literal_missing_two_counterexample`.
- `BLSProblem`, `BLSProblem.IsFeasible`, `BLSProblem.obj`, `BLSProblem.obj_eq_norm_sq`,
  `BLSProblem.IsBLSSDPFeasible`, `BLSProblem.blssdpObj`, `bls_equiv_blssdp`.
- `QKPProblem`, `QKPProblem.IsFeasible`, `QKPProblem.obj`, `QKPProblem.IsQKSDPFeasible`,
  `QKPProblem.qksdpObj`, `qkp_equiv_qksdp`.

## Source correspondence

- Section 1.1 (Notation): `frobInner` and basic algebraic/conic properties.
- Section 2.1 (`\eqref{ISDP}`): `ISDP`, `ISDP.IsFeasible`, `ISDP.IsRelaxFeasible`, `ISDP.IsBSDP`,
  `ISDP.obj`, `ISDP.IsOptimal`, `ISDP.isRelaxFeasible_of_isFeasible`.
- Section 2.2 (`\eqref{BQCQP}`): `BQCQP`, `BQCQP.IsFeasible`, `BQCQP.obj`, `BQCQP.IsOptimal`.
- Section 2.3 (`\eqref{BSDP}` and the Schur-complement equivalence): `BQCQP.IsBSDPFeasible`,
  `BQCQP.bsdpObj`, `BQCQP.IsBSDPOptimal`, `eq_vecMulVec_of_posSemidef_sub_diag_eq`,
  `posSemidef_sub_vecMulVec_iff_blockBorder`, `bqcqp_equiv_bsdp`.
- Section 5.1 (`\eqref{BLS_SDP}`): `BLSProblem`, `bls_equiv_blssdp`.
- Section 5.2 (`\eqref{qkp}` and `\eqref{qkp_sdp}`): `QKPProblem`, `qkp_equiv_qksdp`.

## Source formula notes

- In `(BSDP)` in Section 2.3, the inequality constraints are printed as
  `⟨A_i, X⟩ + d_iᵀ x ≤ b_i`, omitting the factor of `2` present on the linear term `2 d_iᵀ x` in
  `(BQCQP)`. Under the literal printed inequality, `(!![1], ![1])` can be feasible with strictly
  lower objective than every `BQCQP`-feasible point; see `bsdp_literal_missing_two_counterexample`.
  `BQCQP.IsBSDPFeasible` uses the repaired inequality `⟨A_i, X⟩ + 2 (d_iᵀ x) ≤ b_i`.
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2506_18265

/-! ### 1. Frobenius inner product on real square matrices -/

section FrobeniusInner

/-- Entrywise double-sum formula for `frobInner`. -/
theorem frobInner_eq_sum {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A B = ∑ i : Fin n, ∑ j : Fin n, A i j * B i j :=
  Matrix.frobInner_eq_sum A B

/-- Symmetry of the Frobenius inner product: `frobInner A B = frobInner B A`. -/
theorem frobInner_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A B = frobInner B A :=
  Matrix.frobInner_comm A B

/-- When `A` is symmetric, `frobInner A B` equals `(A * B).trace`. -/
theorem frobInner_eq_trace_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A B = (A * B).trace := by
  rw [frobInner_comm, frobInner_def, hA.eq, Matrix.trace_mul_comm]

/-- `frobInner 0 B = 0`. -/
lemma frobInner_zero_left {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner 0 B = 0 := Matrix.frobInner_zero_left B

/-- `frobInner A 0 = 0`. -/
lemma frobInner_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A 0 = 0 := Matrix.frobInner_zero_right A

/-- Left additivity of `frobInner`. -/
lemma frobInner_add_left {n : ℕ} (A₁ A₂ B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B :=
  Matrix.frobInner_add_left A₁ A₂ B

/-- Right additivity of `frobInner`. -/
lemma frobInner_add_right {n : ℕ} (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ :=
  Matrix.frobInner_add_right A B₁ B₂

/-- Left subtraction linearity of `frobInner`. -/
lemma frobInner_sub_left {n : ℕ} (A₁ A₂ B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B :=
  Matrix.frobInner_sub_left A₁ A₂ B

/-- Right subtraction linearity of `frobInner`. -/
lemma frobInner_sub_right {n : ℕ} (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ :=
  Matrix.frobInner_sub_right A B₁ B₂

/-- Left real homogeneity of `frobInner`. -/
lemma frobInner_smul_left {n : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (c • A) B = c * frobInner A B :=
  Matrix.frobInner_smul_left c A B

/-- Right real homogeneity of `frobInner`. -/
lemma frobInner_smul_right {n : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A (c • B) = c * frobInner A B :=
  Matrix.frobInner_smul_right c A B

/-- Left finite-sum linearity of `frobInner`. -/
lemma frobInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (∑ i ∈ s, F i) B = ∑ i ∈ s, frobInner (F i) B := by
  simp [frobInner_def, Finset.sum_mul, Matrix.trace_sum]

/-- Right finite-sum linearity of `frobInner`. -/
lemma frobInner_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin n) (Fin n) ℝ) (F : ι → Matrix (Fin n) (Fin n) ℝ) :
    frobInner A (∑ i ∈ s, F i) = ∑ i ∈ s, frobInner A (F i) := by
  simp [frobInner_def, Matrix.transpose_sum, Matrix.mul_sum, Matrix.trace_sum]

/-- Frobenius pairing against a symmetric rank-one matrix `v vᵀ` equals the quadratic form
`v ⬝ᵥ (A *ᵥ v)`. -/
@[simp] theorem frobInner_vecMulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (v : Fin n → ℝ) :
    frobInner A (Matrix.vecMulVec v v) = v ⬝ᵥ (A *ᵥ v) := by
  rw [frobInner_eq_trace_mul hA, Matrix.trace_mul_vecMulVec]

/-- Left Frobenius pairing of `v vᵀ` against symmetric `A` equals `v ⬝ᵥ (A *ᵥ v)`. -/
@[simp] theorem frobInner_vecMulVec_left {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (v : Fin n → ℝ) :
    frobInner (Matrix.vecMulVec v v) A = v ⬝ᵥ (A *ᵥ v) := by
  rw [frobInner_comm, frobInner_vecMulVec hA]

/-- Self-duality of the positive semidefinite cone under `frobInner`. -/
theorem frobInner_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ frobInner A B := by
  have hAsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  rw [frobInner_eq_trace_mul hAsymm]
  exact hA.trace_mul_nonneg hB

end FrobeniusInner

/-! ### 2. Integer and binary semidefinite programs (ISDP / BSDP) -/

section IsdpSection

/-- Every `ISDP`-feasible matrix is feasible for its continuous semidefinite relaxation. -/
theorem ISDP.isRelaxFeasible_of_isFeasible {n r : ℕ} {P : ISDP n r}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : P.IsFeasible X) : P.IsRelaxFeasible X :=
  ⟨hX.1, hX.2.1⟩

/-- The continuous semidefinite relaxation of an `ISDP` has a convex feasible set. -/
theorem ISDP.convex_isRelaxFeasible {n r : ℕ} (P : ISDP n r) :
    Convex ℝ {X | P.IsRelaxFeasible X} := by
  intro X₁ hX₁ X₂ hX₂ a b ha hb hab
  refine ⟨(hX₁.1.smul ha).add (hX₂.1.smul hb), fun i ↦ ?_⟩
  rw [frobInner_add_right, frobInner_smul_right, frobInner_smul_right, hX₁.2 i, hX₂.2 i]
  calc a * P.b i + b * P.b i = (a + b) * P.b i := by ring
    _ = P.b i := by rw [hab, one_mul]

/-- Any feasible solution of a binary semidefinite program takes `{0, 1}` entries on `L`. -/
theorem ISDP.entry_binary_of_isBSDP_of_isFeasible {n r : ℕ} {P : ISDP n r}
    (hB : P.IsBSDP) {X : Matrix (Fin n) (Fin n) ℝ} (hX : P.IsFeasible X)
    {p : Fin n × Fin n} (hp : p ∈ P.L) : X p.1 p.2 = 0 ∨ X p.1 p.2 = 1 := by
  obtain ⟨hl, hu⟩ := hB p hp
  obtain ⟨hle, hue, z, hz⟩ := hX.2.2 p hp
  rw [hl, hz] at hle
  rw [hu, hz] at hue
  have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast hle
  have hz1 : z ≤ 1 := by exact_mod_cast hue
  have hcases : z = 0 ∨ z = 1 := by omega
  rcases hcases with rfl | rfl
  · exact Or.inl (by simpa using hz)
  · exact Or.inr (by simpa using hz)

end IsdpSection

/-! ### 3. BQCQP and exact BSDP reformulation -/

section BqcqpSection

/-- Symmetry of `X` follows from `(X - Matrix.vecMulVec x x).PosSemidef`. -/
theorem isSymm_of_posSemidef_sub_vecMulVec {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hpsd : (X - Matrix.vecMulVec x x).PosSemidef) : X.IsSymm := by
  have hsub : (X - Matrix.vecMulVec x x).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian
  have hvv : (Matrix.vecMulVec x x).IsSymm := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  simpa using hsub.add hvv

/-- **Rank-one recovery identity**: if `X - x xᵀ succeq 0`, `diag(X) = x`, and `x ∈ {0, 1}^n`,
then necessarily `X = x xᵀ`. -/
theorem eq_vecMulVec_of_posSemidef_sub_diag_eq {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hpsd : (X - Matrix.vecMulVec x x).PosSemidef)
    (hdiag : X.diag = x) (hx : UnitCommitment.IsBinaryVec x) : X = Matrix.vecMulVec x x := by
  have hX : X.IsSymm := isSymm_of_posSemidef_sub_vecMulVec hpsd
  have hdiagM : ∀ k, (X - Matrix.vecMulVec x x) k k = 0 := fun k ↦ by
    have hxi : X k k = x k := congrFun hdiag k
    change X k k - x k * x k = 0
    rw [hxi, ← sq, hx.sq_eq k, sub_self]
  have hMsymm : (X - Matrix.vecMulVec x x).IsSymm :=
    hX.sub (by ext a b; simp [Matrix.vecMulVec_apply, mul_comm])
  suffices hM0 : X - Matrix.vecMulVec x x = 0 from sub_eq_zero.mp hM0
  ext i j
  have hquad := hpsd.dotProduct_mulVec_nonneg
    (-((X - Matrix.vecMulVec x x) i j) • Pi.single i (1 : ℝ) + Pi.single j 1)
  simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, single_dotProduct, Matrix.mulVec_single, Matrix.col_apply,
    op_smul_eq_smul, smul_eq_mul, one_mul] at hquad
  rw [hdiagM i, hdiagM j, hMsymm.apply j i] at hquad
  have hsq : (X - Matrix.vecMulVec x x) j i * (X - Matrix.vecMulVec x x) j i ≤ 0 := by linarith
  rw [hMsymm.apply j i]
  exact mul_self_eq_zero.mp (le_antisymm hsq (mul_self_nonneg _))

/-- **Block-border Schur-complement equivalence**: `X - x xᵀ succeq 0` holds if and only if the
bordered matrix `blockBorder X x 1` is positive semidefinite. -/
theorem posSemidef_sub_vecMulVec_iff_blockBorder {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (x : Fin n → ℝ) :
    (X - Matrix.vecMulVec x x).PosSemidef ↔ (Matrix.blockBorder X x 1).PosSemidef := by
  have hherm : (X - Matrix.vecMulVec x x).IsHermitian ↔
      (Matrix.blockBorder X x 1).IsHermitian := by
    rw [Matrix.isHermitian_blockBorder_iff_of_trivialStar, Matrix.isHermitian_iff_isSymm,
      Matrix.isHermitian_iff_isSymm]
    have hvec : (Matrix.vecMulVec x x).IsSymm := by
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    refine ⟨fun hsub ↦ by simpa using hsub.add hvec, fun hX ↦ hX.sub hvec⟩
  have hquad : ∀ (y : Fin n → ℝ) (c : ℝ),
      Sum.elim y (fun _ : Unit ↦ c) ⬝ᵥ
          Matrix.blockBorder X x 1 *ᵥ Sum.elim y (fun _ : Unit ↦ c) =
        y ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ y) + (x ⬝ᵥ y + c) ^ 2 := by
    intro y c
    rw [Matrix.dotProduct_blockBorder_mulVec, Matrix.sub_mulVec, dotProduct_sub]
    have hvv : y ⬝ᵥ (Matrix.vecMulVec x x *ᵥ y) = (x ⬝ᵥ y) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
      calc ∑ i : Fin n, ∑ j : Fin n, y i * (x i * x j * y j)
        _ = ∑ i : Fin n, ∑ j : Fin n, (x i * y i) * (x j * y j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : Fin n, x i * y i) * (∑ j : Fin n, x j * y j) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (∑ i : Fin n, x i * y i) ^ 2 := (sq _).symm
    rw [hvv]
    ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hH, hq⟩ ↦ ⟨hherm.mp hH, fun v ↦ ?_⟩, fun ⟨hH, hq⟩ ↦ ⟨hherm.mpr hH, fun y ↦ ?_⟩⟩
  · have hv : v = Sum.elim (v ∘ Sum.inl) (fun _ ↦ v (Sum.inr ())) := by ext (i | ⟨⟩) <;> rfl
    rw [star_trivial, hv, hquad]
    have hy : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ (v ∘ Sum.inl)) := by
      simpa only [star_trivial] using hq (v ∘ Sum.inl)
    exact add_nonneg hy (sq_nonneg _)
  · have hnn := hq (Sum.elim y (fun _ ↦ -(x ⬝ᵥ y)))
    rw [star_trivial, hquad] at hnn
    simpa only [star_trivial, add_neg_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] using hnn

/-- Objective equality `P.bsdpObj (vecMulVec x x) x = P.obj x` for `P : BQCQP n r q`. -/
theorem BQCQP.bsdpObj_vecMulVec {n r q : ℕ} (P : BQCQP n r q) (x : Fin n → ℝ) :
    P.bsdpObj (Matrix.vecMulVec x x) x = P.obj x := by
  rw [BQCQP.bsdpObj_def, BQCQP.obj_def, frobInner_vecMulVec P.hC]

/-- Uniqueness of the matrix lift `X = x xᵀ` for any BSDP-feasible pair `(X, x)`. -/
theorem BQCQP.eq_vecMulVec_of_isBSDPFeasible {n r q : ℕ} {P : BQCQP n r q}
    {X : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (h : P.IsBSDPFeasible X x) :
    X = Matrix.vecMulVec x x :=
  eq_vecMulVec_of_posSemidef_sub_diag_eq h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- Exact characterization of BSDP feasibility in terms of BQCQP feasibility and `X = x xᵀ`. -/
theorem BQCQP.isBSDPFeasible_iff_isFeasible_and_eq {n r q : ℕ} (P : BQCQP n r q)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsBSDPFeasible X x ↔ P.IsFeasible x ∧ X = Matrix.vecMulVec x x := by
  constructor
  · intro h
    obtain rfl := BQCQP.eq_vecMulVec_of_isBSDPFeasible h
    refine ⟨⟨h.2.2.2.2, fun i ↦ ?_, h.2.1⟩, rfl⟩
    simpa only [frobInner_vecMulVec (P.hA i)] using h.1 i
  · rintro ⟨⟨hx, hineq, heq⟩, rfl⟩
    refine ⟨fun i ↦ ?_, heq, ?_, ?_, hx⟩
    · rw [frobInner_vecMulVec (P.hA i)]; exact hineq i
    · rw [sub_self]; exact Matrix.PosSemidef.zero
    · ext i; simpa only [Matrix.diag_apply, Matrix.vecMulVec_apply, ← sq] using hx.sq_eq i

/-- Exact feasibility equivalence at the lifted matrix `Matrix.vecMulVec x x`. -/
theorem BQCQP.isBSDPFeasible_vecMulVec_iff {n r q : ℕ} (P : BQCQP n r q) (x : Fin n → ℝ) :
    P.IsBSDPFeasible (Matrix.vecMulVec x x) x ↔ P.IsFeasible x := by
  rw [BQCQP.isBSDPFeasible_iff_isFeasible_and_eq]; simp

/-- Exact optimality equivalence between a `BQCQP` and its repaired `BSDP` reformulation. -/
theorem BQCQP.isBSDPOptimal_iff_isOptimal_and_eq {n r q : ℕ} (P : BQCQP n r q)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsBSDPOptimal X x ↔ P.IsOptimal x ∧ X = Matrix.vecMulVec x x := by
  constructor
  · rintro ⟨hfeas, hopt⟩
    obtain ⟨hxfeas, rfl⟩ := (P.isBSDPFeasible_iff_isFeasible_and_eq X x).mp hfeas
    refine ⟨⟨hxfeas, fun x' hx' ↦ ?_⟩, rfl⟩
    have h' := hopt (Matrix.vecMulVec x' x') x' ((P.isBSDPFeasible_vecMulVec_iff x').mpr hx')
    simpa only [BQCQP.bsdpObj_vecMulVec] using h'
  · rintro ⟨⟨hxfeas, hxopt⟩, rfl⟩
    refine ⟨(P.isBSDPFeasible_vecMulVec_iff x).mpr hxfeas, fun X' x' hX' ↦ ?_⟩
    obtain ⟨hx'feas, rfl⟩ := (P.isBSDPFeasible_iff_isFeasible_and_eq X' x').mp hX'
    simpa only [BQCQP.bsdpObj_vecMulVec] using hxopt x' hx'feas

/-- **Exact `BQCQP`–`BSDP` equivalence**: complete equivalence of feasible sets, lifted
objective equality, uniqueness of the matrix lift `X = x xᵀ`, equivalence of optimal solutions,
and equality of optimal `sInf` values when feasible. -/
theorem bqcqp_equiv_bsdp {n r q : ℕ} (P : BQCQP n r q) :
    (∀ X x, P.IsBSDPFeasible X x ↔ P.IsFeasible x ∧ X = Matrix.vecMulVec x x) ∧
      (∀ x, P.bsdpObj (Matrix.vecMulVec x x) x = P.obj x) ∧
      (∀ X x, P.IsBSDPFeasible X x → X = Matrix.vecMulVec x x) ∧
      (∀ X x, P.IsBSDPOptimal X x ↔ P.IsOptimal x ∧ X = Matrix.vecMulVec x x) ∧
      ({x | P.IsFeasible x}.Nonempty →
        sInf (P.obj '' {x | P.IsFeasible x}) =
          sInf ((fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ P.bsdpObj p.1 p.2) ''
            {p | P.IsBSDPFeasible p.1 p.2})) := by
  refine ⟨P.isBSDPFeasible_iff_isFeasible_and_eq, P.bsdpObj_vecMulVec,
    fun X x h ↦ BQCQP.eq_vecMulVec_of_isBSDPFeasible h, P.isBSDPOptimal_iff_isOptimal_and_eq, ?_⟩
  intro _
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Matrix.vecMulVec x x, x, (P.isBSDPFeasible_vecMulVec_iff x).mpr hx,
      P.bsdpObj_vecMulVec x⟩
  · rintro ⟨X, x, hX, rfl⟩
    obtain ⟨hx, rfl⟩ := (P.isBSDPFeasible_iff_isFeasible_and_eq X x).mp hX
    exact ⟨x, hx, (P.bsdpObj_vecMulVec x).symm⟩

end BqcqpSection

/-! ### 4. Source discrepancy counterexample for the literal printed `(BSDP)` inequality -/

section LiteralBSDPDiscrepancy

/-- Literal printed `(BSDP)` feasibility with `P.d i ⬝ᵥ x` instead of `2 * (P.d i ⬝ᵥ x)` in the
inequality constraints. -/
def BQCQP.IsLiteralBSDPFeasible {n r q : ℕ} (P : BQCQP n r q)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin r, frobInner (P.A i) X + P.d i ⬝ᵥ x ≤ P.b i) ∧
    P.D *ᵥ x = P.t ∧
    (X - Matrix.vecMulVec x x).PosSemidef ∧
    X.diag = x ∧
    UnitCommitment.IsBinaryVec x

/-- **Source discrepancy counterexample**: when the factor of `2` is omitted from the linear
inequality term in `(BSDP)`, a `1`-variable `BQCQP` admits `(!![1], ![1])` as literally
BSDP-feasible with objective `-2`, whereas `![1]` is `BQCQP`-infeasible and the unique
`BQCQP`-feasible point `![0]` has objective `0`. -/
theorem bsdp_literal_missing_two_counterexample :
    ∃ P : BQCQP 1 1 0,
      P.IsLiteralBSDPFeasible !![1] ![1] ∧
        P.bsdpObj !![1] ![1] = -2 ∧
        ¬ P.IsFeasible ![1] ∧
        (∀ x, P.IsFeasible x ↔ x = ![0]) ∧
        P.obj ![0] = 0 := by
  let P : BQCQP 1 1 0 :=
    { C := 0
      hC := Matrix.isSymm_zero
      d0 := ![-1]
      A := fun _ ↦ !![1]
      hA := fun _ ↦ by ext i j; fin_cases i; fin_cases j; rfl
      d := fun _ ↦ ![1]
      b := fun _ ↦ 2
      D := 0
      t := 0 }
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i
      rw [frobInner_eq_sum]
      norm_num [P, Fin.sum_univ_one]
    · ext i; fin_cases i
    · have hzero : (!![(1 : ℝ)] - Matrix.vecMulVec ![1] ![1]) = 0 := by
        ext i j; fin_cases i; fin_cases j; norm_num [Matrix.vecMulVec_apply]
      rw [hzero]
      exact Matrix.PosSemidef.zero
    · ext i; fin_cases i; simp
    · exact (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ Or.inr (by fin_cases i; rfl)
  · rw [BQCQP.bsdpObj_def, frobInner_eq_sum]
    norm_num [P, dotProduct, Fin.sum_univ_one]
  · intro hfeas
    have hineq := hfeas.2.1 0
    norm_num [P, dotProduct, Matrix.mulVec] at hineq
  · intro x
    constructor
    · intro hfeas
      rcases (UnitCommitment.isBinaryVec_iff x).mp hfeas.1 0 with h0 | h1
      · ext i; fin_cases i; exact h0
      · have hineq := hfeas.2.1 0
        norm_num [P, dotProduct, Matrix.mulVec, h1] at hineq
    · rintro rfl
      refine ⟨(UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ Or.inl (by fin_cases i; rfl),
        fun i ↦ ?_, ?_⟩
      · fin_cases i; norm_num [P]
      · ext i; fin_cases i
  · norm_num [P, BQCQP.obj_def]

end LiteralBSDPDiscrepancy

/-! ### 5. Section 5 benchmark applications: Boolean least squares and quadratic knapsack -/

section Applications

/-- Cardinality-constrained Boolean least squares problem (`BLS`):
minimize `‖A x - b‖₂²` subject to `∑ x_i ≤ k` and `x ∈ {0, 1}^n`. -/
structure BLSProblem (m n : ℕ) where
  /-- Design matrix `A ∈ ℝ^{m × n}`. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Target observation vector `b ∈ ℝ^m`. -/
  b : Fin m → ℝ
  /-- Cardinality upper bound `k ∈ ℕ`. -/
  k : ℕ

/-- Feasibility of `x : Fin n → ℝ` for `P : BLSProblem m n`. -/
def BLSProblem.IsFeasible {m n : ℕ} (P : BLSProblem m n) (x : Fin n → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec x ∧ ∑ i : Fin n, x i ≤ (P.k : ℝ)
lemma BLSProblem.isFeasible_def {m n : ℕ} (P : BLSProblem m n) (x : Fin n → ℝ) :
    P.IsFeasible x = (UnitCommitment.IsBinaryVec x ∧ ∑ i : Fin n, x i ≤ (P.k : ℝ)) := rfl
@[simp, grind =] lemma BLSProblem.isFeasible_iff {m n : ℕ} (P : BLSProblem m n) (x : Fin n → ℝ) :
    P.IsFeasible x ↔ UnitCommitment.IsBinaryVec x ∧ ∑ i : Fin n, x i ≤ (P.k : ℝ) := .rfl

/-- Objective value `‖A x - b‖₂² = (A x - b) ⬝ᵥ (A x - b)` of `P : BLSProblem m n`. -/
def BLSProblem.obj {m n : ℕ} (P : BLSProblem m n) (x : Fin n → ℝ) : ℝ :=
  (P.A *ᵥ x - P.b) ⬝ᵥ (P.A *ᵥ x - P.b)
lemma BLSProblem.obj_def {m n : ℕ} (P : BLSProblem m n) (x : Fin n → ℝ) :
    P.obj x = (P.A *ᵥ x - P.b) ⬝ᵥ (P.A *ᵥ x - P.b) := rfl
@[simp, grind =] lemma BLSProblem.obj_apply {m n : ℕ} (P : BLSProblem m n) (x : Fin n → ℝ) :
    P.obj x = (P.A *ᵥ x - P.b) ⬝ᵥ (P.A *ᵥ x - P.b) := rfl

/-- Nonnegativity of `P.obj x`. -/
theorem BLSProblem.obj_nonneg {m n : ℕ} (P : BLSProblem m n) (x : Fin n → ℝ) : 0 ≤ P.obj x := by
  rw [BLSProblem.obj_def, dotProduct]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Squared Euclidean norm formula for `P.obj x`: `P.obj x = ‖WithLp.toLp 2 (P.A *ᵥ x - P.b)‖ ^ 2`.
-/
theorem BLSProblem.obj_eq_norm_sq {m n : ℕ} (P : BLSProblem m n) (x : Fin n → ℝ) :
    P.obj x = ‖(WithLp.toLp 2 (P.A *ᵥ x - P.b) : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
  rw [BLSProblem.obj_def, EuclideanSpace.real_norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (sq _).symm

/-- Optimality of `x` for `P : BLSProblem m n`. -/
def BLSProblem.IsOptimal {m n : ℕ} (P : BLSProblem m n) (x : Fin n → ℝ) : Prop :=
  P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.obj x ≤ P.obj x'

/-- Feasibility of `(X, x)` for `(BLSSDP)`. -/
def BLSProblem.IsBLSSDPFeasible {m n : ℕ} (P : BLSProblem m n)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  X.diag = x ∧ ∑ i : Fin n, x i ≤ (P.k : ℝ) ∧
    (X - Matrix.vecMulVec x x).PosSemidef ∧ UnitCommitment.IsBinaryVec x
lemma BLSProblem.isBLSSDPFeasible_def {m n : ℕ} (P : BLSProblem m n)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsBLSSDPFeasible X x = (X.diag = x ∧ ∑ i : Fin n, x i ≤ (P.k : ℝ) ∧
      (X - Matrix.vecMulVec x x).PosSemidef ∧ UnitCommitment.IsBinaryVec x) := rfl
@[simp, grind =] lemma BLSProblem.isBLSSDPFeasible_iff {m n : ℕ} (P : BLSProblem m n)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsBLSSDPFeasible X x ↔ X.diag = x ∧ ∑ i : Fin n, x i ≤ (P.k : ℝ) ∧
      (X - Matrix.vecMulVec x x).PosSemidef ∧ UnitCommitment.IsBinaryVec x := .rfl

/-- Objective `⟨Aᵀ A, X⟩ - 2 bᵀ A x + bᵀ b` of `(BLSSDP)`. -/
def BLSProblem.blssdpObj {m n : ℕ} (P : BLSProblem m n)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  frobInner (P.Aᵀ * P.A) X - 2 * (P.b ⬝ᵥ (P.A *ᵥ x)) + (P.b ⬝ᵥ P.b)
lemma BLSProblem.blssdpObj_def {m n : ℕ} (P : BLSProblem m n)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.blssdpObj X x =
      frobInner (P.Aᵀ * P.A) X - 2 * (P.b ⬝ᵥ (P.A *ᵥ x)) + (P.b ⬝ᵥ P.b) := rfl
@[simp, grind =] lemma BLSProblem.blssdpObj_apply {m n : ℕ} (P : BLSProblem m n)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.blssdpObj X x =
      frobInner (P.Aᵀ * P.A) X - 2 * (P.b ⬝ᵥ (P.A *ᵥ x)) + (P.b ⬝ᵥ P.b) := rfl

/-- Optimality of `(X, x)` for `(BLSSDP)`. -/
def BLSProblem.IsBLSSDPOptimal {m n : ℕ} (P : BLSProblem m n)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  P.IsBLSSDPFeasible X x ∧ ∀ X' x', P.IsBLSSDPFeasible X' x' → P.blssdpObj X x ≤ P.blssdpObj X' x'

/-- Objective identity `P.blssdpObj (vecMulVec x x) x = P.obj x`. -/
theorem BLSProblem.blssdpObj_vecMulVec {m n : ℕ} (P : BLSProblem m n) (x : Fin n → ℝ) :
    P.blssdpObj (Matrix.vecMulVec x x) x = P.obj x := by
  have hsymm : (P.Aᵀ * P.A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [BLSProblem.blssdpObj_def, BLSProblem.obj_def, frobInner_vecMulVec hsymm]
  have hgram : x ⬝ᵥ ((P.Aᵀ * P.A) *ᵥ x) = (P.A *ᵥ x) ⬝ᵥ (P.A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hgram, dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm (P.A *ᵥ x) P.b]
  ring

/-- Exact reformulation equivalence between `BLSProblem` and `(BLSSDP)`. -/
theorem bls_equiv_blssdp {m n : ℕ} (P : BLSProblem m n) :
    (∀ X x, P.IsBLSSDPFeasible X x ↔ P.IsFeasible x ∧ X = Matrix.vecMulVec x x) ∧
      (∀ x, P.blssdpObj (Matrix.vecMulVec x x) x = P.obj x) ∧
      (∀ X x, P.IsBLSSDPFeasible X x → X = Matrix.vecMulVec x x) ∧
      (∀ X x, P.IsBLSSDPOptimal X x ↔ P.IsOptimal x ∧ X = Matrix.vecMulVec x x) ∧
      ({x | P.IsFeasible x}.Nonempty →
        sInf (P.obj '' {x | P.IsFeasible x}) =
          sInf ((fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ P.blssdpObj p.1 p.2) ''
            {p | P.IsBLSSDPFeasible p.1 p.2})) := by
  have huniq : ∀ X x, P.IsBLSSDPFeasible X x → X = Matrix.vecMulVec x x := fun X x h ↦
    eq_vecMulVec_of_posSemidef_sub_diag_eq h.2.2.1 h.1 h.2.2.2
  have hfeas : ∀ X x, P.IsBLSSDPFeasible X x ↔ P.IsFeasible x ∧ X = Matrix.vecMulVec x x := by
    intro X x; constructor
    · intro h; obtain rfl := huniq X x h; exact ⟨⟨h.2.2.2, h.2.1⟩, rfl⟩
    · rintro ⟨⟨hx, hcard⟩, rfl⟩
      refine ⟨?_, hcard, ?_, hx⟩
      · ext i; simpa only [Matrix.diag_apply, Matrix.vecMulVec_apply, ← sq] using hx.sq_eq i
      · rw [sub_self]; exact Matrix.PosSemidef.zero
  refine ⟨hfeas, P.blssdpObj_vecMulVec, huniq, ?_, ?_⟩
  · intro X x; constructor
    · rintro ⟨hX, hopt⟩; obtain ⟨hx, rfl⟩ := (hfeas X x).mp hX
      refine ⟨⟨hx, fun x' hx' ↦ ?_⟩, rfl⟩
      simpa only [BLSProblem.blssdpObj_vecMulVec] using
        hopt (Matrix.vecMulVec x' x') x' ((hfeas _ _).mpr ⟨hx', rfl⟩)
    · rintro ⟨⟨hx, hopt⟩, rfl⟩
      refine ⟨(hfeas _ _).mpr ⟨hx, rfl⟩, fun X' x' hX' ↦ ?_⟩
      obtain ⟨hx', rfl⟩ := (hfeas X' x').mp hX'
      simpa only [BLSProblem.blssdpObj_vecMulVec] using hopt x' hx'
  · intro _; congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Matrix.vecMulVec x x, x, (hfeas _ _).mpr ⟨hx, rfl⟩, P.blssdpObj_vecMulVec x⟩
    · rintro ⟨X, x, hX, rfl⟩
      obtain ⟨hx, rfl⟩ := (hfeas X x).mp hX; exact ⟨x, hx, (P.blssdpObj_vecMulVec x).symm⟩

/-- Quadratic knapsack problem (`QK`): maximize `xᵀ C x` subject to `∑ w_i x_i ≤ c` and
`x ∈ {0, 1}^n`. -/
structure QKPProblem (n : ℕ) where
  /-- Symmetric profit matrix `C`. -/
  C : Matrix (Fin n) (Fin n) ℝ
  /-- Proof that `C` is symmetric. -/
  hC : C.IsSymm
  /-- Item weight vector `w ∈ ℝ^n`. -/
  w : Fin n → ℝ
  /-- Knapsack capacity `c`. -/
  c : ℝ

/-- Feasibility of `x : Fin n → ℝ` for `P : QKPProblem n`. -/
def QKPProblem.IsFeasible {n : ℕ} (P : QKPProblem n) (x : Fin n → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec x ∧ ∑ i : Fin n, P.w i * x i ≤ P.c
lemma QKPProblem.isFeasible_def {n : ℕ} (P : QKPProblem n) (x : Fin n → ℝ) :
    P.IsFeasible x = (UnitCommitment.IsBinaryVec x ∧ ∑ i : Fin n, P.w i * x i ≤ P.c) := rfl
@[simp, grind =] lemma QKPProblem.isFeasible_iff {n : ℕ} (P : QKPProblem n) (x : Fin n → ℝ) :
    P.IsFeasible x ↔ UnitCommitment.IsBinaryVec x ∧ ∑ i : Fin n, P.w i * x i ≤ P.c := .rfl

/-- Objective value `xᵀ C x` of `P : QKPProblem n`. -/
def QKPProblem.obj {n : ℕ} (P : QKPProblem n) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (P.C *ᵥ x)
lemma QKPProblem.obj_def {n : ℕ} (P : QKPProblem n) (x : Fin n → ℝ) :
    P.obj x = x ⬝ᵥ (P.C *ᵥ x) := rfl
@[simp, grind =] lemma QKPProblem.obj_apply {n : ℕ} (P : QKPProblem n) (x : Fin n → ℝ) :
    P.obj x = x ⬝ᵥ (P.C *ᵥ x) := rfl

/-- Maximization optimality of `x` for `P : QKPProblem n`. -/
def QKPProblem.IsOptimal {n : ℕ} (P : QKPProblem n) (x : Fin n → ℝ) : Prop :=
  P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.obj x' ≤ P.obj x

/-- Feasibility of `(X, x)` for `(QKSDP)`. -/
def QKPProblem.IsQKSDPFeasible {n : ℕ} (P : QKPProblem n)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  X.diag = x ∧ ∑ i : Fin n, P.w i * x i ≤ P.c ∧
    (X - Matrix.vecMulVec x x).PosSemidef ∧ UnitCommitment.IsBinaryVec x
lemma QKPProblem.isQKSDPFeasible_def {n : ℕ} (P : QKPProblem n)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsQKSDPFeasible X x = (X.diag = x ∧ ∑ i : Fin n, P.w i * x i ≤ P.c ∧
      (X - Matrix.vecMulVec x x).PosSemidef ∧ UnitCommitment.IsBinaryVec x) := rfl
@[simp, grind =] lemma QKPProblem.isQKSDPFeasible_iff {n : ℕ} (P : QKPProblem n)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.IsQKSDPFeasible X x ↔ X.diag = x ∧ ∑ i : Fin n, P.w i * x i ≤ P.c ∧
      (X - Matrix.vecMulVec x x).PosSemidef ∧ UnitCommitment.IsBinaryVec x := .rfl

/-- Objective `⟨C, X⟩` of `(QKSDP)`. -/
def QKPProblem.qksdpObj {n : ℕ} (P : QKPProblem n)
    (X : Matrix (Fin n) (Fin n) ℝ) (_x : Fin n → ℝ) : ℝ := frobInner P.C X
lemma QKPProblem.qksdpObj_def {n : ℕ} (P : QKPProblem n)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.qksdpObj X x = frobInner P.C X := rfl
@[simp, grind =] lemma QKPProblem.qksdpObj_apply {n : ℕ} (P : QKPProblem n)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    P.qksdpObj X x = frobInner P.C X := rfl

/-- Maximization optimality of `(X, x)` for `(QKSDP)`. -/
def QKPProblem.IsQKSDPOptimal {n : ℕ} (P : QKPProblem n)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  P.IsQKSDPFeasible X x ∧ ∀ X' x', P.IsQKSDPFeasible X' x' → P.qksdpObj X' x' ≤ P.qksdpObj X x

/-- Objective identity `P.qksdpObj (vecMulVec x x) x = P.obj x`. -/
theorem QKPProblem.qksdpObj_vecMulVec {n : ℕ} (P : QKPProblem n) (x : Fin n → ℝ) :
    P.qksdpObj (Matrix.vecMulVec x x) x = P.obj x := by
  rw [QKPProblem.qksdpObj_def, QKPProblem.obj_def, frobInner_vecMulVec P.hC]

/-- Exact reformulation equivalence between `QKPProblem` and `(QKSDP)`. -/
theorem qkp_equiv_qksdp {n : ℕ} (P : QKPProblem n) :
    (∀ X x, P.IsQKSDPFeasible X x ↔ P.IsFeasible x ∧ X = Matrix.vecMulVec x x) ∧
      (∀ x, P.qksdpObj (Matrix.vecMulVec x x) x = P.obj x) ∧
      (∀ X x, P.IsQKSDPFeasible X x → X = Matrix.vecMulVec x x) ∧
      (∀ X x, P.IsQKSDPOptimal X x ↔ P.IsOptimal x ∧ X = Matrix.vecMulVec x x) ∧
      ({x | P.IsFeasible x}.Nonempty →
        sSup (P.obj '' {x | P.IsFeasible x}) =
          sSup ((fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ P.qksdpObj p.1 p.2) ''
            {p | P.IsQKSDPFeasible p.1 p.2})) := by
  have huniq : ∀ X x, P.IsQKSDPFeasible X x → X = Matrix.vecMulVec x x := fun X x h ↦
    eq_vecMulVec_of_posSemidef_sub_diag_eq h.2.2.1 h.1 h.2.2.2
  have hfeas : ∀ X x, P.IsQKSDPFeasible X x ↔ P.IsFeasible x ∧ X = Matrix.vecMulVec x x := by
    intro X x; constructor
    · intro h; obtain rfl := huniq X x h; exact ⟨⟨h.2.2.2, h.2.1⟩, rfl⟩
    · rintro ⟨⟨hx, hcap⟩, rfl⟩
      refine ⟨?_, hcap, ?_, hx⟩
      · ext i; simpa only [Matrix.diag_apply, Matrix.vecMulVec_apply, ← sq] using hx.sq_eq i
      · rw [sub_self]; exact Matrix.PosSemidef.zero
  refine ⟨hfeas, P.qksdpObj_vecMulVec, huniq, ?_, ?_⟩
  · intro X x; constructor
    · rintro ⟨hX, hopt⟩; obtain ⟨hx, rfl⟩ := (hfeas X x).mp hX
      refine ⟨⟨hx, fun x' hx' ↦ ?_⟩, rfl⟩
      simpa only [QKPProblem.qksdpObj_vecMulVec] using
        hopt (Matrix.vecMulVec x' x') x' ((hfeas _ _).mpr ⟨hx', rfl⟩)
    · rintro ⟨⟨hx, hopt⟩, rfl⟩
      refine ⟨(hfeas _ _).mpr ⟨hx, rfl⟩, fun X' x' hX' ↦ ?_⟩
      obtain ⟨hx', rfl⟩ := (hfeas X' x').mp hX'
      simpa only [QKPProblem.qksdpObj_vecMulVec] using hopt x' hx'
  · intro _; congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Matrix.vecMulVec x x, x, (hfeas _ _).mpr ⟨hx, rfl⟩, P.qksdpObj_vecMulVec x⟩
    · rintro ⟨X, x, hX, rfl⟩
      obtain ⟨hx, rfl⟩ := (hfeas X x).mp hX; exact ⟨x, hx, (P.qksdpObj_vecMulVec x).symm⟩

end Applications

/-! ### 6. Non-degenerate `Fin 2` non-vacuity witnesses -/

section Witnesses

/-- Concrete binary `ISDP 2 1` instance with trace-`2` constraint and rank-one PSD objective
matrix `[[1, -1], [-1, 1]]`. -/
def isdpWitness : ISDP 2 1 where
  C := Matrix.vecMulVec ![1, -1] ![1, -1]
  hC := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
  A := fun _ ↦ 1
  hA := fun _ ↦ Matrix.isSymm_one
  b := fun _ ↦ 2
  L := Set.univ
  u := fun _ _ ↦ 1
  l := fun _ _ ↦ 0

/-- The rank-one all-ones matrix `!![1, 1; 1, 1]` is BSDP-feasible and globally optimal with
objective `0` for `isdpWitness`. -/
theorem isdpWitness_feasible_and_optimal :
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    isdpWitness.IsBSDP ∧
      isdpWitness.IsFeasible X ∧
      isdpWitness.IsRelaxFeasible X ∧
      isdpWitness.obj X = 0 ∧
      isdpWitness.IsOptimal X := by
  intro X
  have hXvec : X = Matrix.vecMulVec ![1, 1] ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [X, Matrix.vecMulVec_apply]
  have hXpsd : X.PosSemidef := by
    rw [hXvec]
    exact Matrix.posSemidef_vecMulVec_self ![1, 1]
  have hfeas : isdpWitness.IsFeasible X := by
    refine ⟨hXpsd, fun i ↦ ?_, fun ⟨j, k⟩ _ ↦ ?_⟩
    · fin_cases i
      norm_num [isdpWitness, X, frobInner_eq_sum]
    · fin_cases j <;> fin_cases k <;>
        exact ⟨by norm_num [isdpWitness, X], by norm_num [isdpWitness, X],
          ⟨1, by norm_num [X]⟩⟩
  have hobj : isdpWitness.obj X = 0 := by
    rw [ISDP.obj_def, frobInner_eq_sum]
    norm_num [isdpWitness, X, Matrix.vecMulVec_apply, Fin.sum_univ_two]
  have hCpsd : isdpWitness.C.PosSemidef :=
    Matrix.posSemidef_vecMulVec_self ![1, -1]
  refine ⟨fun _ _ ↦ ⟨rfl, rfl⟩, hfeas, ISDP.isRelaxFeasible_of_isFeasible hfeas, hobj,
    ⟨hfeas, fun X' hX' ↦ ?_⟩⟩
  rw [hobj, ISDP.obj_def]
  exact frobInner_nonneg hCpsd hX'.1

/-- Concrete non-degenerate `BQCQP 2 1 1` instance with coupled quadratic forms and equality
constraint `x₀ - x₁ = 0`. -/
def bqcqpWitness : BQCQP 2 1 1 where
  C := !![1, 1; 1, 1]
  hC := by ext i j; fin_cases i <;> fin_cases j <;> simp
  d0 := ![-2, -2]
  A := fun _ ↦ !![1, 1; 1, 1]
  hA := fun _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp
  d := fun _ ↦ ![1, 0]
  b := fun _ ↦ 6
  D := !![1, -1]
  t := ![0]

/-- `![1, 1]` and `(!![1, 1; 1, 1], ![1, 1])` are feasible and globally optimal with objective `-4`
for `bqcqpWitness` and its BSDP reformulation. -/
theorem bqcqpWitness_feasible_and_optimal :
    let x : Fin 2 → ℝ := ![1, 1]
    bqcqpWitness.IsFeasible x ∧
      bqcqpWitness.obj x = -4 ∧
      bqcqpWitness.IsOptimal x ∧
      bqcqpWitness.IsBSDPOptimal (Matrix.vecMulVec x x) x := by
  intro x
  have hxfeas : bqcqpWitness.IsFeasible x := by
    refine ⟨(UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ Or.inr (by fin_cases i <;> rfl),
      fun i ↦ ?_, ?_⟩
    · fin_cases i
      norm_num [bqcqpWitness, x, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    · ext i; fin_cases i
      norm_num [bqcqpWitness, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hobj : bqcqpWitness.obj x = -4 := by
    norm_num [bqcqpWitness, x, BQCQP.obj_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hopt : bqcqpWitness.IsOptimal x := by
    refine ⟨hxfeas, fun x' hx' ↦ ?_⟩
    have h01 : x' 0 = x' 1 := by
      have h0 := congrFun hx'.2.2 0
      norm_num [bqcqpWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      linarith
    rcases (UnitCommitment.isBinaryVec_iff x').mp hx'.1 0 with h0 | h1
    · have h1' : x' 1 = 0 := h01.symm.trans h0
      have hx'eq : x' = ![0, 0] := by ext i; fin_cases i <;> assumption
      subst hx'eq; rw [hobj]
      norm_num [bqcqpWitness, BQCQP.obj_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    · have h1' : x' 1 = 1 := h01.symm.trans h1
      have hx'eq : x' = ![1, 1] := by ext i; fin_cases i <;> assumption
      subst hx'eq; exact le_of_eq rfl
  exact ⟨hxfeas, hobj, hopt, (bqcqpWitness.isBSDPOptimal_iff_isOptimal_and_eq _ _).mpr ⟨hopt, rfl⟩⟩

/-- Concrete non-degenerate `BLSProblem 2 2` instance with cardinality bound `k = 1`. -/
def blsWitness : BLSProblem 2 2 where
  A := !![2, 1; 0, 2]
  b := ![3, 2]
  k := 1

/-- `![0, 1]` and `(!![0, 0; 0, 1], ![0, 1])` are feasible and globally optimal with objective `4`
for `blsWitness` and its `(BLSSDP)` reformulation. -/
theorem blsWitness_feasible_and_optimal :
    let x : Fin 2 → ℝ := ![0, 1]
    blsWitness.IsFeasible x ∧ blsWitness.obj x = 4 ∧ blsWitness.IsOptimal x ∧
      blsWitness.IsBLSSDPOptimal (Matrix.vecMulVec x x) x := by
  intro x
  have hxfeas : blsWitness.IsFeasible x := by
    refine ⟨(UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [x]
    · norm_num [blsWitness, x, Fin.sum_univ_two]
  have hobj : blsWitness.obj x = 4 := by
    norm_num [blsWitness, x, BLSProblem.obj_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hopt : blsWitness.IsOptimal x := by
    refine ⟨hxfeas, fun x' hx' ↦ ?_⟩
    rcases (UnitCommitment.isBinaryVec_iff x').mp hx'.1 0 with h0 | h1 <;>
      rcases (UnitCommitment.isBinaryVec_iff x').mp hx'.1 1 with g0 | g1
    · have hx'eq : x' = ![0, 0] := by ext i; fin_cases i <;> assumption
      subst hx'eq; rw [hobj]
      norm_num [blsWitness, BLSProblem.obj_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    · have hx'eq : x' = ![0, 1] := by ext i; fin_cases i <;> assumption
      subst hx'eq; exact le_of_eq rfl
    · have hx'eq : x' = ![1, 0] := by ext i; fin_cases i <;> assumption
      subst hx'eq; rw [hobj]
      norm_num [blsWitness, BLSProblem.obj_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    · have hcard := hx'.2
      norm_num [blsWitness, Fin.sum_univ_two, h1, g1] at hcard
  exact ⟨hxfeas, hobj, hopt,
    ((bls_equiv_blssdp blsWitness).2.2.2.1 (Matrix.vecMulVec x x) x).mpr ⟨hopt, rfl⟩⟩

/-- Concrete non-degenerate `QKPProblem 2` instance with coupled profits and capacity `4`. -/
def qkpWitness : QKPProblem 2 where
  C := !![2, 3; 3, 1]
  hC := by ext i j; fin_cases i <;> fin_cases j <;> simp
  w := ![2, 3]
  c := 4

/-- `![1, 0]` and `(!![1, 0; 0, 0], ![1, 0])` are feasible and globally optimal (maximizing) with
objective `2` for `qkpWitness` and its `(QKSDP)` reformulation. -/
theorem qkpWitness_feasible_and_optimal :
    let x : Fin 2 → ℝ := ![1, 0]
    qkpWitness.IsFeasible x ∧ qkpWitness.obj x = 2 ∧ qkpWitness.IsOptimal x ∧
      qkpWitness.IsQKSDPOptimal (Matrix.vecMulVec x x) x := by
  intro x
  have hxfeas : qkpWitness.IsFeasible x := by
    refine ⟨(UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [x]
    · norm_num [qkpWitness, x, Fin.sum_univ_two]
  have hobj : qkpWitness.obj x = 2 := by
    norm_num [qkpWitness, x, QKPProblem.obj_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hopt : qkpWitness.IsOptimal x := by
    refine ⟨hxfeas, fun x' hx' ↦ ?_⟩
    rcases (UnitCommitment.isBinaryVec_iff x').mp hx'.1 0 with h0 | h1 <;>
      rcases (UnitCommitment.isBinaryVec_iff x').mp hx'.1 1 with g0 | g1
    · have hx'eq : x' = ![0, 0] := by ext i; fin_cases i <;> assumption
      subst hx'eq; rw [hobj]
      norm_num [qkpWitness, QKPProblem.obj_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    · have hx'eq : x' = ![0, 1] := by ext i; fin_cases i <;> assumption
      subst hx'eq; rw [hobj]
      norm_num [qkpWitness, QKPProblem.obj_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    · have hx'eq : x' = ![1, 0] := by ext i; fin_cases i <;> assumption
      subst hx'eq; exact le_of_eq rfl
    · have hcap := hx'.2
      norm_num [qkpWitness, Fin.sum_univ_two, h1, g1] at hcap
  exact ⟨hxfeas, hobj, hopt,
    ((qkp_equiv_qksdp qkpWitness).2.2.2.1 (Matrix.vecMulVec x x) x).mpr ⟨hopt, rfl⟩⟩

end Witnesses

end Papers.arxiv_2506_18265
