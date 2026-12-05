module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heike Faßbender, Serkan Gugercin, and Till Peters, "Bilinear quadratic output systems and
balanced truncation", arXiv:2507.03684 (v1), https://arxiv.org/abs/2507.03684. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Bilinear Quadratic Output Systems and Multi-Time Gramians

Formalization of Sections 1–3 of Heike Faßbender, Serkan Gugercin, and Till Peters, *Bilinear
quadratic output systems and balanced truncation* (`arXiv:2507.03684v1`).

## Main declarations

- **Block matrices & spectral bounds**: `Papers.arxiv_2507_03684.blockRow`,
  `Papers.arxiv_2507_03684.blockCol`,
  `Papers.arxiv_2507_03684.blockRow_mul_one_kronecker_mul_blockCol`,
  `Papers.arxiv_2507_03684.l2_opNorm_one_kronecker_le`,
  `Papers.arxiv_2507_03684.l2_opNorm_one_kronecker`,
  `Papers.arxiv_2507_03684.l2_opNorm_blockRow_sq_le`.
- **BQO systems & specializations**: `Papers.arxiv_2507_03684.System`,
  `Papers.arxiv_2507_03684.System.stateRHS`,
  `Papers.arxiv_2507_03684.System.output`, `Papers.arxiv_2507_03684.System.IsSymmOutput`,
  `Papers.arxiv_2507_03684.System.symmetrize`,
  `Papers.arxiv_2507_03684.System.IsBilinear`, `Papers.arxiv_2507_03684.System.ofBilinear`,
  `Papers.arxiv_2507_03684.System.IsLQO`,
  `Papers.arxiv_2507_03684.System.ofLQO`, `Papers.arxiv_2507_03684.System.ofPortHamiltonian`,
  `Papers.arxiv_2507_03684.System.mathcalN`,
  `Papers.arxiv_2507_03684.System.mathcalNT`, `Papers.arxiv_2507_03684.System.mathcalM`,
  `Papers.arxiv_2507_03684.System.mathcalNTMixed`.
- **Kernels, orthant Fubini, & Gramians**: `Papers.arxiv_2507_03684.IterCol`,
  `Papers.arxiv_2507_03684.BarQACol`,
  `Papers.arxiv_2507_03684.BarQSCol`, `Papers.arxiv_2507_03684.barP`,
  `Papers.arxiv_2507_03684.barQS`, `Papers.arxiv_2507_03684.barQB`,
  `Papers.arxiv_2507_03684.barQPair`, `Papers.arxiv_2507_03684.barQA`,
  `Papers.arxiv_2507_03684.barQM`, `Papers.arxiv_2507_03684.nonnegOrthant`,
  `Papers.arxiv_2507_03684.setIntegral_nonnegOrthant_one`,
  `Papers.arxiv_2507_03684.setIntegral_nonnegOrthant_succ`,
  `Papers.arxiv_2507_03684.hurwitz_lyapunov_integral_eq`,
  `Papers.arxiv_2507_03684.reachGramian`, `Papers.arxiv_2507_03684.obsStdGramian`,
  `Papers.arxiv_2507_03684.obsBilinearGramian`, `Papers.arxiv_2507_03684.obsPadhiGramian`,
  `Papers.arxiv_2507_03684.obsAltGramian`,
  `Papers.arxiv_2507_03684.obsMixedGramian`, and their terms, partial sums, and `Exists*`
  predicates.
- **Generalized Lyapunov equations**: `Papers.arxiv_2507_03684.reachGramian_lyapunov`,
  `Papers.arxiv_2507_03684.obsStdGramian_lyapunov`,
  `Papers.arxiv_2507_03684.obsAltGramian_lyapunov`,
  `Papers.arxiv_2507_03684.obsMixedGramian_lyapunov`,
  `Papers.arxiv_2507_03684.obsMixedGramian_one`,
  `Papers.arxiv_2507_03684.obsMixedGramian_zero`.

## Source correspondence

Sections 1–3 of `bqo_bt.tex` (`arXiv:2507.03684v1`):
`\label{eq:BQO}`, line 229,
`\label{eq:Pibar}`–`\label{thm:thm1}` (Definition 3.1, Theorem 3.2),
`\label{eq:Qisbar}`–`\label{thm:thm2}` (Definition 3.3, Theorem 3.4),
`\label{ourdef}` (Definition 3.5), `\label{rem:gen_standard}` (Remark 3.6),
`\label{eq:QiAsbar}`–`\label{thm:thm3}` (Definition 3.7, Theorem 3.8), and
`\label{subsubsec:3-4}`–`\label{thm:thm3a}` (Theorem 3.11).

## Formalization Notes

- In `\label{eq:Qisbar}` (Eq. (3.16), `bqo_bt.tex` line 441), the general recurrence prints
  `\bar{Q}^S_i \in \mathbb{R}^{n \times 2 p m^{i-1}}`, whereas concatenating `m` copies of
  `\bar{Q}^S_{i-1}` with `p` copies of `\bar{P}_{i-1}` yields `i p m^{i-1}` columns (`BarQSCol`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped Kronecker Matrix

namespace Papers.arxiv_2507_03684

/-! ### 1. Block Matrices, Lemma 2.1, and Spectral Operator Norm Bounds -/

section BlockMatrices
/-- Horizontal block concatenation `[G₁ ... G_q]`. -/
def blockRow {a b q α : Type*} (G : q → Matrix a b α) : Matrix a (q × b) α :=
  Matrix.of fun i kj ↦ G kj.1 i kj.2
/-- Vertical block stacking `[H₁ᵀ ... H_qᵀ]ᵀ`. -/
def blockCol {a b q α : Type*} (H : q → Matrix a b α) : Matrix (q × a) b α :=
  Matrix.of fun ki j ↦ H ki.1 ki.2 j
@[simp, grind =] theorem blockRow_apply {a b q α : Type*} (G : q → Matrix a b α) (i : a)
    (kj : q × b) : blockRow G i kj = G kj.1 i kj.2 := rfl
@[simp, grind =] theorem blockCol_apply {a b q α : Type*} (H : q → Matrix a b α) (ki : q × a)
    (j : b) : blockCol H ki j = H ki.1 ki.2 j := rfl
@[simp] theorem transpose_blockRow {a b q α : Type*} (G : q → Matrix a b α) :
    (blockRow G)ᵀ = blockCol (fun k ↦ (G k)ᵀ) := rfl
@[simp] theorem transpose_blockCol {a b q α : Type*} (H : q → Matrix a b α) :
    (blockCol H)ᵀ = blockRow (fun k ↦ (H k)ᵀ) := rfl
/-- Block-Kronecker compression `[G₁ ... G_q] (I_q ⊗ R) [H₁ᵀ ... H_qᵀ]ᵀ = ∑ k, G_k R H_k`. -/
theorem blockRow_mul_one_kronecker_mul_blockCol {a b c d q α : Type*} [CommSemiring α]
    [Fintype b] [Fintype c] [Fintype q] [DecidableEq q]
    (G : q → Matrix a b α) (R : Matrix b c α) (H : q → Matrix c d α) :
    blockRow G * ((1 : Matrix q q α) ⊗ₖ R) * blockCol H = ∑ k : q, G k * R * H k := by
  ext i l; simp only [Matrix.mul_apply, blockRow_apply, blockCol_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ congrArg (· * H k j₂ l) ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp
  · intro k₁ _ hk₁; simp [Matrix.kroneckerMap_apply, hk₁]
  · intro hk; exact absurd (Finset.mem_univ k) hk
theorem blockRow_mul_one_kronecker_mul_blockRow_transpose {a b q α : Type*} [CommSemiring α]
    [Fintype b] [Fintype q] [DecidableEq q] (G : q → Matrix a b α) (R : Matrix b b α) :
    blockRow G * ((1 : Matrix q q α) ⊗ₖ R) * (blockRow G)ᵀ = ∑ k : q, G k * R * (G k)ᵀ :=
  blockRow_mul_one_kronecker_mul_blockCol G R (fun k ↦ (G k)ᵀ)
end BlockMatrices

section SpectralNormBounds
open scoped Matrix.Norms.L2Operator

private lemma norm_toEuclideanLin_le {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (A : Matrix a b ℝ) (x : EuclideanSpace ℝ b) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.le_opNorm
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) x

private lemma norm_prod_single_slice {a q : Type*} [Fintype a] [Fintype q] [DecidableEq q]
    (k₀ : q) (y : EuclideanSpace ℝ a) (z : EuclideanSpace ℝ (q × a))
    (hz : ∀ k i, z.ofLp (k, i) = if k = k₀ then y.ofLp i else 0) : ‖z‖ = ‖y‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ,
      Finset.sum_product, Finset.sum_eq_single k₀]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [hz]
    · intro k _ hk; exact Finset.sum_eq_zero fun i _ ↦ by simp [hz, hk]
    · intro h; exact absurd (Finset.mem_univ k₀) h

/-- Spectral norm contraction `‖I_q ⊗ X‖ ≤ ‖X‖`. -/
theorem l2_opNorm_one_kronecker_le {a b q : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    [Fintype q] [DecidableEq q] (X : Matrix a b ℝ) : ‖(1 : Matrix q q ℝ) ⊗ₖ X‖ ≤ ‖X‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun z ↦ ?_
  change ‖((1 : Matrix q q ℝ) ⊗ₖ X).toEuclideanLin z‖ ≤ _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [EuclideanSpace.norm_sq_eq]
  have hslice (p : q × a) : (((1 : Matrix q q ℝ) ⊗ₖ X).toEuclideanLin z).ofLp p =
      (X.toEuclideanLin (WithLp.toLp 2 fun j : b ↦ z.ofLp (p.1, j))).ofLp p.2 := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.kroneckerMap_apply, ← Finset.univ_product_univ, Finset.sum_product]
    rw [Finset.sum_eq_single p.1]
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.one_apply_eq, one_mul]
    · intro r _ hr; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [Matrix.one_apply_ne hr.symm, zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hslice]; rw [← Finset.univ_product_univ, Finset.sum_product]
  simp_rw [← EuclideanSpace.norm_sq_eq]
  calc ∑ r : q, ‖X.toEuclideanLin (WithLp.toLp 2 fun j : b ↦ z.ofLp (r, j))‖ ^ 2
      ≤ ∑ r : q, (‖X‖ * ‖(WithLp.toLp 2 fun j : b ↦ z.ofLp (r, j) : EuclideanSpace ℝ b)‖) ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le X _) 2
    _ = (‖X‖ * ‖z‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]
        simp_rw [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]

/-- Spectral norm invariance `‖I_q ⊗ X‖ = ‖X‖` when `q` is nonempty. -/
theorem l2_opNorm_one_kronecker {a b q : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    [Fintype q] [DecidableEq q] [Nonempty q] (X : Matrix a b ℝ) :
    ‖(1 : Matrix q q ℝ) ⊗ₖ X‖ = ‖X‖ := by
  refine le_antisymm (l2_opNorm_one_kronecker_le X) ?_
  obtain ⟨k₀⟩ := ‹Nonempty q›; rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  let z : EuclideanSpace ℝ (q × b) := WithLp.toLp 2 fun kj ↦ if kj.1 = k₀ then y.ofLp kj.2 else 0
  have hact (k : q) (i : a) : (((1 : Matrix q q ℝ) ⊗ₖ X).toEuclideanLin z).ofLp (k, i) =
      if k = k₀ then (X.toEuclideanLin y).ofLp i else 0 := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.kroneckerMap_apply, ← Finset.univ_product_univ, Finset.sum_product]
    split_ifs with hk
    · subst k; rw [Finset.sum_eq_single k₀]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [z]
      · intro r _ hr; exact Finset.sum_eq_zero fun j _ ↦ by simp [z, hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        by_cases hkr : k = r
        · subst hkr; simp [z, hk]
        · simp [Matrix.one_apply_ne hkr]
  have hz : ‖z‖ = ‖y‖ := norm_prod_single_slice k₀ y z fun _ _ ↦ rfl
  have hnorm := norm_prod_single_slice k₀ (X.toEuclideanLin y) _ hact
  change ‖X.toEuclideanLin y‖ ≤ _; rw [← hnorm, ← hz]; exact norm_toEuclideanLin_le _ z

private lemma l2_opNorm_sq_eq_mul_transpose {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : Matrix a b ℝ) : ‖A‖ ^ 2 = ‖A * Aᵀ‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h; rw [sq, ← h]; rfl

/-- Spectral norm squared bound `‖blockRow G‖ ^ 2 ≤ ∑ k, ‖G k‖ ^ 2`. -/
theorem l2_opNorm_blockRow_sq_le {a b q : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    [Fintype q] [DecidableEq q] (G : q → Matrix a b ℝ) :
    ‖blockRow G‖ ^ 2 ≤ ∑ k : q, ‖G k‖ ^ 2 := by
  classical
  have hprod : blockRow G * (blockRow G)ᵀ = ∑ k : q, G k * (G k)ᵀ := by
    have h1 : (1 : Matrix (q × b) (q × b) ℝ) = (1 : Matrix q q ℝ) ⊗ₖ (1 : Matrix b b ℝ) :=
      Matrix.one_kronecker_one.symm
    simpa only [← h1, Matrix.mul_one] using
      blockRow_mul_one_kronecker_mul_blockRow_transpose G (1 : Matrix b b ℝ)
  rw [l2_opNorm_sq_eq_mul_transpose, hprod]
  exact (norm_sum_le Finset.univ fun k ↦ G k * (G k)ᵀ).trans
    (Finset.sum_le_sum fun k _ ↦ le_of_eq (l2_opNorm_sq_eq_mul_transpose (G k)).symm)
end SpectralNormBounds

/-! ### 2. BQO Systems, Symmetrization, Specializations, and Block Operators -/

/-- A bilinear quadratic output (BQO) dynamical system `(A, B, C, N, M)`. -/
@[ext] structure System (n m p : Type*) where
  /-- Linear state matrix `A`. -/ A : Matrix n n ℝ
  /-- Linear input matrix `B`. -/ B : Matrix n m ℝ
  /-- Linear output matrix `C`. -/ C : Matrix p n ℝ
  /-- Bilinear state matrices `N_k`. -/ N : m → Matrix n n ℝ
  /-- Quadratic output matrices `M_j`. -/ M : p → Matrix n n ℝ

namespace System
section DynamicsAndSpecializations
variable {n m p : Type*}

/-- Right-hand side `A x + ∑ k, u_k N_k x + B u` of the BQO state equation. -/
def stateRHS [Fintype n] [Fintype m] (sys : System n m p) (u : m → ℝ) (x : n → ℝ) : n → ℝ :=
  sys.A *ᵥ x + (∑ k : m, u k • (sys.N k *ᵥ x)) + sys.B *ᵥ u
/-- Quadratic output map `j ↦ (C x)_j + xᵀ M_j x` of a BQO system. -/
def output [Fintype n] (sys : System n m p) (x : n → ℝ) : p → ℝ :=
  fun j ↦ (sys.C *ᵥ x) j + dotProduct x (sys.M j *ᵥ x)
@[simp, grind =] theorem output_apply [Fintype n] (sys : System n m p) (x : n → ℝ) (j : p) :
    sys.output x j = (sys.C *ᵥ x) j + dotProduct x (sys.M j *ᵥ x) := rfl
/-- Predicate stating that every quadratic output matrix `sys.M j` is symmetric. -/
def IsSymmOutput (sys : System n m p) : Prop := ∀ j : p, (sys.M j).IsSymm
/-- Symmetrization of `sys` replacing each `M_j` with `(1/2) (M_j + M_jᵀ)`. -/
def symmetrize (sys : System n m p) : System n m p where
  A := sys.A; B := sys.B; C := sys.C; N := sys.N; M j := (1 / 2 : ℝ) • (sys.M j + (sys.M j)ᵀ)
@[simp] theorem stateRHS_symmetrize [Fintype n] [Fintype m] (sys : System n m p) (u : m → ℝ)
    (x : n → ℝ) : sys.symmetrize.stateRHS u x = sys.stateRHS u x := rfl
theorem isSymmOutput_symmetrize (sys : System n m p) : sys.symmetrize.IsSymmOutput := fun j ↦ by
  change ((1 / 2 : ℝ) • (sys.M j + (sys.M j)ᵀ))ᵀ = (1 / 2 : ℝ) • (sys.M j + (sys.M j)ᵀ)
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
@[simp] theorem output_symmetrize [Fintype n] (sys : System n m p) (x : n → ℝ) :
    sys.symmetrize.output x = sys.output x := by
  ext j
  have hT : dotProduct x ((sys.M j)ᵀ *ᵥ x) = dotProduct x (sys.M j *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  simp only [output_apply, symmetrize, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, smul_eq_mul, hT]; ring

/-- Predicate stating that a BQO system is purely bilinear (`M_j = 0` for all `j`). -/
def IsBilinear (sys : System n m p) : Prop := ∀ j : p, sys.M j = 0
/-- Embed a bilinear system `(A, B, C, N)` as a BQO system with `M = 0`. -/
def ofBilinear (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (N : m → Matrix n n ℝ) : System n m p := ⟨A, B, C, N, 0⟩
theorem isBilinear_ofBilinear (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (N : m → Matrix n n ℝ) : (ofBilinear A B C N).IsBilinear ∧ (ofBilinear A B C N).IsSymmOutput :=
  ⟨fun _ ↦ rfl, fun _ ↦ Matrix.transpose_zero⟩
theorem output_of_isBilinear [Fintype n] {sys : System n m p} (h : sys.IsBilinear) (x : n → ℝ) :
    sys.output x = sys.C *ᵥ x := by ext j; simp [output_apply, h j]
/-- Predicate stating that a BQO system is linear quadratic output (`N_k = 0` for all `k`). -/
def IsLQO (sys : System n m p) : Prop := ∀ k : m, sys.N k = 0
/-- Embed a linear quadratic output system `(A, B, C, M)` as a BQO system with `N = 0`. -/
def ofLQO (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : p → Matrix n n ℝ) : System n m p := ⟨A, B, C, 0, M⟩
theorem isLQO_ofLQO (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : p → Matrix n n ℝ) : (ofLQO A B C M).IsLQO := fun _ ↦ rfl
theorem stateRHS_of_isLQO [Fintype n] [Fintype m] {sys : System n m p} (h : sys.IsLQO) (u : m → ℝ)
    (x : n → ℝ) : sys.stateRHS u x = sys.A *ᵥ x + sys.B *ᵥ u := by
  simp [stateRHS, h _, Matrix.zero_mulVec]

/-- Single-input single-output bilinear port-Hamiltonian system embedded as a BQO system. -/
def ofPortHamiltonian [Fintype n] (J R Q N : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ) :
    System n (Fin 1) (Fin 1) where
  A := (J - R) * Q; B := B; C := Bᵀ * Q; N _ := N; M _ := Nᵀ * Q
theorem stateRHS_ofPortHamiltonian [Fintype n] (J R Q N : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (u : Fin 1 → ℝ) (x : n → ℝ) : (ofPortHamiltonian J R Q N B).stateRHS u x =
      ((J - R) * Q) *ᵥ x + (B + Matrix.of fun i (_ : Fin 1) ↦ (N *ᵥ x) i) *ᵥ u := by
  ext i; simp [stateRHS, ofPortHamiltonian, Matrix.add_mulVec, Matrix.mulVec, dotProduct]; ring
theorem output_ofPortHamiltonian [Fintype n] (J R Q N : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (x : n → ℝ) : (ofPortHamiltonian J R Q N B).output x 0 =
      ((B + Matrix.of fun i (_ : Fin 1) ↦ (N *ᵥ x) i)ᵀ *ᵥ (Q *ᵥ x)) 0 := by
  simp only [output_apply, ofPortHamiltonian, Matrix.transpose_add, Matrix.add_mulVec, Pi.add_apply]
  have hM : (N *ᵥ x) ⬝ᵥ (Q *ᵥ x) =
      ((Matrix.of fun i (_ : Fin 1) ↦ (N *ᵥ x) i)ᵀ *ᵥ (Q *ᵥ x)) 0 := by
    simp [Matrix.mulVec, dotProduct]
  rw [← Matrix.mulVec_mulVec x Bᵀ Q, ← Matrix.mulVec_mulVec x Nᵀ Q, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, hM]

/-- Horizontal block concatenation `𝒩 = [N₁ ... N_m]`. -/
def mathcalN (sys : System n m p) : Matrix n (m × n) ℝ := blockRow sys.N
/-- Horizontal block concatenation `𝒩_T = [N₁ᵀ ... N_mᵀ]`. -/
def mathcalNT (sys : System n m p) : Matrix n (m × n) ℝ := blockRow (fun k ↦ (sys.N k)ᵀ)
/-- Horizontal block concatenation `ℳ = [M₁ ... M_p]`. -/
def mathcalM (sys : System n m p) : Matrix n (p × n) ℝ := blockRow sys.M
/-- Weighted block concatenation `𝒩_{T,φ} = [φ₁ N₁ᵀ ... φ_m N_mᵀ]`. -/
def mathcalNTMixed (sys : System n m p) (phi : m → ℝ) : Matrix n (m × n) ℝ :=
  blockRow (fun k ↦ phi k • (sys.N k)ᵀ)
@[simp] theorem mathcalNTMixed_one (sys : System n m p) :
    sys.mathcalNTMixed (fun _ ↦ 1) = sys.mathcalNT := by
  ext i ⟨k, j⟩; simp [mathcalNTMixed, mathcalNT]
theorem mathcalN_mul_one_kronecker_mul_transpose [Fintype n] [Fintype m] [DecidableEq m]
    (sys : System n m p) (R : Matrix n n ℝ) :
    sys.mathcalN * ((1 : Matrix m m ℝ) ⊗ₖ R) * sys.mathcalNᵀ = ∑ k : m, sys.N k * R * (sys.N k)ᵀ :=
  blockRow_mul_one_kronecker_mul_blockRow_transpose sys.N R
theorem mathcalNT_mul_one_kronecker_mul_transpose [Fintype n] [Fintype m] [DecidableEq m]
    (sys : System n m p) (R : Matrix n n ℝ) :
    sys.mathcalNT * ((1 : Matrix m m ℝ) ⊗ₖ R) * sys.mathcalNTᵀ =
      ∑ k : m, (sys.N k)ᵀ * R * sys.N k := by
  rw [mathcalNT]; simpa only [Matrix.transpose_transpose] using
    blockRow_mul_one_kronecker_mul_blockRow_transpose (fun k ↦ (sys.N k)ᵀ) R
theorem mathcalM_mul_one_kronecker_mul_transpose [Fintype n] [Fintype p] [DecidableEq p]
    (sys : System n m p) (R : Matrix n n ℝ) :
    sys.mathcalM * ((1 : Matrix p p ℝ) ⊗ₖ R) * sys.mathcalMᵀ = ∑ j : p, sys.M j * R * (sys.M j)ᵀ :=
  blockRow_mul_one_kronecker_mul_blockRow_transpose sys.M R
end DynamicsAndSpecializations
end System

/-! ### 3. Multi-Time Gramian Kernels and Outer-Product Recurrences -/

section Kernels
universe u v
/-- Iterated product column index type `m^k × b` for multi-time Gramian kernels. -/
def IterCol (m b : Type v) : ℕ → Type v | 0 => b | k + 1 => m × IterCol m b k
instance instFintypeIterCol {m b : Type v} [Fintype m] [Fintype b] :
    ∀ k : ℕ, Fintype (IterCol m b k)
  | 0 => inferInstanceAs (Fintype b)
  | k + 1 => @instFintypeProd m (IterCol m b k) _ (instFintypeIterCol k)
/-- Column index type for the alternative observability kernel `\bar{Q}^A_{k+1}`. -/
def BarQACol (m p : Type v) : ℕ → Type v | 0 => p | k + 1 => p × IterCol m m k
instance instFintypeBarQACol {m p : Type v} [Fintype m] [Fintype p] :
    ∀ k : ℕ, Fintype (BarQACol m p k)
  | 0 => inferInstanceAs (Fintype p)
  | k + 1 => @instFintypeProd p (IterCol m m k) _ (instFintypeIterCol k)
/-- Column index type for the standard and mixed observability kernels `\bar{Q}^S, \bar{Q}^M`. -/
def BarQSCol (m p : Type v) : ℕ → Type v
  | 0 => p | k + 1 => (m × BarQSCol m p k) ⊕ (p × IterCol m m k)
instance instFintypeBarQSCol {m p : Type v} [Fintype m] [Fintype p] :
    ∀ k : ℕ, Fintype (BarQSCol m p k)
  | 0 => inferInstanceAs (Fintype p)
  | k + 1 => @instFintypeSum (m × BarQSCol m p k) (p × IterCol m m k)
      (@instFintypeProd m (BarQSCol m p k) _ (instFintypeBarQSCol k))
      (@instFintypeProd p (IterCol m m k) _ (instFintypeIterCol k))

section KernelDefs
variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
/-- Reachability multi-time kernel `\bar{P}_{k+1}(t₁, ..., t_{k+1})`. -/
def barP (sys : System n m p) : (k : ℕ) → (Fin (k + 1) → ℝ) → Matrix n (IterCol m m k) ℝ
  | 0, t => NormedSpace.exp (t 0 • sys.A) * sys.B
  | k + 1, t => NormedSpace.exp (t (Fin.last (k + 1)) • sys.A) *
      (sys.mathcalN * ((1 : Matrix m m ℝ) ⊗ₖ barP sys k (Fin.init t)))
/-- Bilinear observability multi-time kernel `\bar{Q}^B_{k+1}(t₁, ..., t_{k+1})`. -/
def barQB (sys : System n m p) : (k : ℕ) → (Fin (k + 1) → ℝ) → Matrix n (IterCol m p k) ℝ
  | 0, t => NormedSpace.exp (t 0 • sys.Aᵀ) * sys.Cᵀ
  | k + 1, t => NormedSpace.exp (t (Fin.last (k + 1)) • sys.Aᵀ) *
      (sys.mathcalNT * ((1 : Matrix m m ℝ) ⊗ₖ barQB sys k (Fin.init t)))
variable [Fintype p] [DecidableEq p]
/-- Standard observability multi-time kernel `\bar{Q}^S_{k+1}(t₁, ..., t_{k+1})`. -/
def barQS (sys : System n m p) : (k : ℕ) → (Fin (k + 1) → ℝ) → Matrix n (BarQSCol m p k) ℝ
  | 0, t => NormedSpace.exp (t 0 • sys.Aᵀ) * sys.Cᵀ
  | k + 1, t => NormedSpace.exp (t (Fin.last (k + 1)) • sys.Aᵀ) * Matrix.fromCols
      (sys.mathcalNT * ((1 : Matrix m m ℝ) ⊗ₖ barQS sys k (Fin.init t)))
      (sys.mathcalM * ((1 : Matrix p p ℝ) ⊗ₖ barP sys k (Fin.init t)))
/-- Mixed bilinear-quadratic observability kernel `\bar{Q}_{k+1, l+1}(s, t)`. -/
def barQPair (sys : System n m p) : (k l : ℕ) → (Fin (k + 1) → ℝ) → (Fin (l + 1) → ℝ) →
    Matrix n (IterCol m (p × IterCol m m l) k) ℝ
  | 0, l, s, t => NormedSpace.exp (s 0 • sys.Aᵀ) *
      (sys.mathcalM * ((1 : Matrix p p ℝ) ⊗ₖ barP sys l t))
  | k + 1, l, s, t => NormedSpace.exp (s (Fin.last (k + 1)) • sys.Aᵀ) *
      (sys.mathcalNT * ((1 : Matrix m m ℝ) ⊗ₖ barQPair sys k l (Fin.init s) t))
/-- Alternative observability multi-time kernel `\bar{Q}^A_{k+1}(t₁, ..., t_{k+1})`. -/
def barQA (sys : System n m p) : (k : ℕ) → (Fin (k + 1) → ℝ) → Matrix n (BarQACol m p k) ℝ
  | 0, t => NormedSpace.exp (t 0 • sys.Aᵀ) * sys.Cᵀ
  | k + 1, t => NormedSpace.exp (t (Fin.last (k + 1)) • sys.Aᵀ) *
      (sys.mathcalM * ((1 : Matrix p p ℝ) ⊗ₖ barP sys k (Fin.init t)))
/-- Mixed observability multi-time kernel `\bar{Q}^M_{k+1}(t₁, ..., t_{k+1})` weighted by `phi`. -/
def barQM (sys : System n m p) (phi : m → ℝ) :
    (k : ℕ) → (Fin (k + 1) → ℝ) → Matrix n (BarQSCol m p k) ℝ
  | 0, t => NormedSpace.exp (t 0 • sys.Aᵀ) * sys.Cᵀ
  | k + 1, t => NormedSpace.exp (t (Fin.last (k + 1)) • sys.Aᵀ) * Matrix.fromCols
      (sys.mathcalNTMixed phi * ((1 : Matrix m m ℝ) ⊗ₖ barQM sys phi k (Fin.init t)))
      (sys.mathcalM * ((1 : Matrix p p ℝ) ⊗ₖ barP sys k (Fin.init t)))
@[simp] theorem barQM_one (sys : System n m p) :
    ∀ (k : ℕ) (t : Fin (k + 1) → ℝ), barQM sys (fun _ ↦ 1) k t = barQS sys k t
  | 0, _ => rfl
  | k + 1, t => by
      have ih := barQM_one sys k (Fin.init t)
      change NormedSpace.exp (t (Fin.last (k + 1)) • sys.Aᵀ) * Matrix.fromCols
        (sys.mathcalNTMixed (fun _ ↦ 1) *
          ((1 : Matrix m m ℝ) ⊗ₖ barQM sys (fun _ ↦ 1) k (Fin.init t)))
        (sys.mathcalM * ((1 : Matrix p p ℝ) ⊗ₖ barP sys k (Fin.init t))) = _
      rw [System.mathcalNTMixed_one, ih]; rfl
end KernelDefs

section OuterProducts
variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
private lemma mul_transpose_conj {a b c : Type*} [Fintype b] [Fintype c]
    (E : Matrix a b ℝ) (X : Matrix b c ℝ) : (E * X) * (E * X)ᵀ = E * (X * Xᵀ) * Eᵀ := by
  rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
omit [DecidableEq n] in
private lemma blockRow_mul_one_kronecker_mul_transpose {q c : Type*}
    [Fintype q] [DecidableEq q] [Fintype c] (G : q → Matrix n n ℝ) (Y : Matrix n c ℝ) :
    (blockRow G * ((1 : Matrix q q ℝ) ⊗ₖ Y)) * (blockRow G * ((1 : Matrix q q ℝ) ⊗ₖ Y))ᵀ =
      ∑ k : q, G k * (Y * Yᵀ) * (G k)ᵀ := by
  have h1Y : ((1 : Matrix q q ℝ) ⊗ₖ Y) * ((1 : Matrix q q ℝ) ⊗ₖ Y)ᵀ =
      (1 : Matrix q q ℝ) ⊗ₖ (Y * Yᵀ) := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  rw [mul_transpose_conj, h1Y]; exact blockRow_mul_one_kronecker_mul_blockRow_transpose G (Y * Yᵀ)
private lemma exp_transpose_smul (A : Matrix n n ℝ) (r : ℝ) :
    (NormedSpace.exp (r • A))ᵀ = NormedSpace.exp (r • Aᵀ) := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul]
private lemma exp_AT_C_mul_transpose {c : Type*} [Fintype c] (A : Matrix n n ℝ)
    (C : Matrix c n ℝ) (r : ℝ) :
    (NormedSpace.exp (r • Aᵀ) * Cᵀ) * (NormedSpace.exp (r • Aᵀ) * Cᵀ)ᵀ =
      NormedSpace.exp (r • Aᵀ) * (Cᵀ * C) * NormedSpace.exp (r • A) := by
  rw [mul_transpose_conj, exp_transpose_smul]; simp only [Matrix.transpose_transpose]
private lemma exp_AT_blockRow_mul_transpose {q c : Type*} [Fintype q] [DecidableEq q] [Fintype c]
    (A : Matrix n n ℝ) (r : ℝ) (G : q → Matrix n n ℝ) (Y : Matrix n c ℝ) :
    (NormedSpace.exp (r • Aᵀ) * (blockRow G * ((1 : Matrix q q ℝ) ⊗ₖ Y))) *
        (NormedSpace.exp (r • Aᵀ) * (blockRow G * ((1 : Matrix q q ℝ) ⊗ₖ Y)))ᵀ =
      NormedSpace.exp (r • Aᵀ) * (∑ k : q, G k * (Y * Yᵀ) * (G k)ᵀ) *
        NormedSpace.exp (r • A) := by
  rw [mul_transpose_conj, blockRow_mul_one_kronecker_mul_transpose, exp_transpose_smul]
  simp only [Matrix.transpose_transpose]

variable [Fintype m] [DecidableEq m]
theorem barP_zero_mul_transpose (sys : System n m p) (t : Fin 1 → ℝ) :
    barP sys 0 t * (barP sys 0 t)ᵀ =
      NormedSpace.exp (t 0 • sys.A) * (sys.B * sys.Bᵀ) * NormedSpace.exp (t 0 • sys.Aᵀ) := by
  change (NormedSpace.exp (t 0 • sys.A) * sys.B) * (NormedSpace.exp (t 0 • sys.A) * sys.B)ᵀ = _
  rw [mul_transpose_conj, exp_transpose_smul]
theorem barP_succ_mul_transpose (sys : System n m p) (k : ℕ) (t : Fin (k + 2) → ℝ) :
    barP sys (k + 1) t * (barP sys (k + 1) t)ᵀ =
      NormedSpace.exp (t (Fin.last (k + 1)) • sys.A) * (∑ r : m,
        sys.N r * (barP sys k (Fin.init t) * (barP sys k (Fin.init t))ᵀ) * (sys.N r)ᵀ) *
        NormedSpace.exp (t (Fin.last (k + 1)) • sys.Aᵀ) := by
  let X := NormedSpace.exp (t (Fin.last (k + 1)) • sys.A) *
    (blockRow sys.N * ((1 : Matrix m m ℝ) ⊗ₖ barP sys k (Fin.init t)))
  change X * Xᵀ = _
  rw [mul_transpose_conj, blockRow_mul_one_kronecker_mul_transpose, exp_transpose_smul]
theorem barQB_zero_mul_transpose [Fintype p] (sys : System n m p) (t : Fin 1 → ℝ) :
    barQB sys 0 t * (barQB sys 0 t)ᵀ =
      NormedSpace.exp (t 0 • sys.Aᵀ) * (sys.Cᵀ * sys.C) * NormedSpace.exp (t 0 • sys.A) :=
  exp_AT_C_mul_transpose sys.A sys.C (t 0)
theorem barQB_succ_mul_transpose [Fintype p] (sys : System n m p) (k : ℕ) (t : Fin (k + 2) → ℝ) :
    barQB sys (k + 1) t * (barQB sys (k + 1) t)ᵀ =
      NormedSpace.exp (t (Fin.last (k + 1)) • sys.Aᵀ) * (∑ r : m, (sys.N r)ᵀ *
        (barQB sys k (Fin.init t) * (barQB sys k (Fin.init t))ᵀ) * sys.N r) *
        NormedSpace.exp (t (Fin.last (k + 1)) • sys.A) := by
  let X := NormedSpace.exp (t (Fin.last (k + 1)) • sys.Aᵀ) *
    (blockRow (fun r ↦ (sys.N r)ᵀ) * ((1 : Matrix m m ℝ) ⊗ₖ barQB sys k (Fin.init t)))
  change X * Xᵀ = _; simpa only [Matrix.transpose_transpose] using exp_AT_blockRow_mul_transpose
    sys.A (t (Fin.last (k + 1))) (fun r ↦ (sys.N r)ᵀ) (barQB sys k (Fin.init t))

variable [Fintype p] [DecidableEq p]
theorem barQM_zero_mul_transpose (sys : System n m p) (phi : m → ℝ) (t : Fin 1 → ℝ) :
    barQM sys phi 0 t * (barQM sys phi 0 t)ᵀ =
      NormedSpace.exp (t 0 • sys.Aᵀ) * (sys.Cᵀ * sys.C) * NormedSpace.exp (t 0 • sys.A) :=
  exp_AT_C_mul_transpose sys.A sys.C (t 0)
theorem barQM_succ_mul_transpose (sys : System n m p) (phi : m → ℝ) (k : ℕ)
    (t : Fin (k + 2) → ℝ) :
    barQM sys phi (k + 1) t * (barQM sys phi (k + 1) t)ᵀ =
      NormedSpace.exp (t (Fin.last (k + 1)) • sys.Aᵀ) * ((∑ r : m, (phi r) ^ 2 • ((sys.N r)ᵀ *
          (barQM sys phi k (Fin.init t) * (barQM sys phi k (Fin.init t))ᵀ) * sys.N r)) +
        ∑ j : p, sys.M j * (barP sys k (Fin.init t) * (barP sys k (Fin.init t))ᵀ) * (sys.M j)ᵀ) *
        NormedSpace.exp (t (Fin.last (k + 1)) • sys.A) := by
  let X := NormedSpace.exp (t (Fin.last (k + 1)) • sys.Aᵀ) * Matrix.fromCols
    (blockRow (fun r ↦ phi r • (sys.N r)ᵀ) *
      ((1 : Matrix m m ℝ) ⊗ₖ barQM sys phi k (Fin.init t)))
    (blockRow sys.M * ((1 : Matrix p p ℝ) ⊗ₖ barP sys k (Fin.init t)))
  change X * Xᵀ = _
  rw [mul_transpose_conj, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    blockRow_mul_one_kronecker_mul_transpose, blockRow_mul_one_kronecker_mul_transpose,
    exp_transpose_smul]
  simp only [Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sq]
theorem barQS_zero_mul_transpose (sys : System n m p) (t : Fin 1 → ℝ) :
    barQS sys 0 t * (barQS sys 0 t)ᵀ =
      NormedSpace.exp (t 0 • sys.Aᵀ) * (sys.Cᵀ * sys.C) * NormedSpace.exp (t 0 • sys.A) :=
  exp_AT_C_mul_transpose sys.A sys.C (t 0)
theorem barQS_succ_mul_transpose (sys : System n m p) (k : ℕ) (t : Fin (k + 2) → ℝ) :
    barQS sys (k + 1) t * (barQS sys (k + 1) t)ᵀ =
      NormedSpace.exp (t (Fin.last (k + 1)) • sys.Aᵀ) * ((∑ r : m, (sys.N r)ᵀ *
          (barQS sys k (Fin.init t) * (barQS sys k (Fin.init t))ᵀ) * sys.N r) +
        ∑ j : p, sys.M j * (barP sys k (Fin.init t) * (barP sys k (Fin.init t))ᵀ) * (sys.M j)ᵀ) *
        NormedSpace.exp (t (Fin.last (k + 1)) • sys.A) := by
  simpa only [← barQM_one, one_pow, one_smul] using barQM_succ_mul_transpose sys (fun _ ↦ 1) k t
theorem barQPair_zero_mul_transpose (sys : System n m p) (l : ℕ) (s : Fin 1 → ℝ)
    (t : Fin (l + 1) → ℝ) :
    barQPair sys 0 l s t * (barQPair sys 0 l s t)ᵀ =
      NormedSpace.exp (s 0 • sys.Aᵀ) * (∑ j : p,
        sys.M j * (barP sys l t * (barP sys l t)ᵀ) * (sys.M j)ᵀ) *
        NormedSpace.exp (s 0 • sys.A) :=
  exp_AT_blockRow_mul_transpose sys.A (s 0) sys.M (barP sys l t)
theorem barQPair_succ_mul_transpose (sys : System n m p) (k l : ℕ) (s : Fin (k + 2) → ℝ)
    (t : Fin (l + 1) → ℝ) :
    barQPair sys (k + 1) l s t * (barQPair sys (k + 1) l s t)ᵀ =
      NormedSpace.exp (s (Fin.last (k + 1)) • sys.Aᵀ) * (∑ r : m, (sys.N r)ᵀ *
        (barQPair sys k l (Fin.init s) t * (barQPair sys k l (Fin.init s) t)ᵀ) * sys.N r) *
        NormedSpace.exp (s (Fin.last (k + 1)) • sys.A) := by
  let X := NormedSpace.exp (s (Fin.last (k + 1)) • sys.Aᵀ) * (blockRow (fun r ↦ (sys.N r)ᵀ) *
    ((1 : Matrix m m ℝ) ⊗ₖ barQPair sys k l (Fin.init s) t))
  change X * Xᵀ = _; simpa only [Matrix.transpose_transpose] using exp_AT_blockRow_mul_transpose
    sys.A (s (Fin.last (k + 1))) (fun r ↦ (sys.N r)ᵀ) (barQPair sys k l (Fin.init s) t)
theorem barQA_zero_mul_transpose (sys : System n m p) (t : Fin 1 → ℝ) :
    barQA sys 0 t * (barQA sys 0 t)ᵀ =
      NormedSpace.exp (t 0 • sys.Aᵀ) * (sys.Cᵀ * sys.C) * NormedSpace.exp (t 0 • sys.A) :=
  exp_AT_C_mul_transpose sys.A sys.C (t 0)
theorem barQA_succ_mul_transpose (sys : System n m p) (k : ℕ) (t : Fin (k + 2) → ℝ) :
    barQA sys (k + 1) t * (barQA sys (k + 1) t)ᵀ =
      NormedSpace.exp (t (Fin.last (k + 1)) • sys.Aᵀ) * (∑ j : p,
        sys.M j * (barP sys k (Fin.init t) * (barP sys k (Fin.init t))ᵀ) * (sys.M j)ᵀ) *
        NormedSpace.exp (t (Fin.last (k + 1)) • sys.A) :=
  exp_AT_blockRow_mul_transpose sys.A (t (Fin.last (k + 1))) sys.M (barP sys k (Fin.init t))
theorem barQM_zero_phi_mul_transpose (sys : System n m p) : ∀ (k : ℕ) (t : Fin (k + 1) → ℝ),
    barQM sys (fun _ ↦ 0) k t * (barQM sys (fun _ ↦ 0) k t)ᵀ = barQA sys k t * (barQA sys k t)ᵀ
  | 0, t => by rw [barQM_zero_mul_transpose, barQA_zero_mul_transpose]
  | k + 1, t => by rw [barQM_succ_mul_transpose, barQA_succ_mul_transpose]; simp
end OuterProducts
end Kernels

/-! ### 4. Orthant Fubini Splitting and Single-Step Hurwitz Lyapunov Lemma -/

section OrthantFubiniAndLyapunov
/-- The nonnegative orthant `[0, ∞)^d ⊆ (Fin d → ℝ)`. -/
def nonnegOrthant (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ici (0 : ℝ)
@[simp, grind =] theorem mem_nonnegOrthant_iff {d : ℕ} {t : Fin d → ℝ} :
    t ∈ nonnegOrthant d ↔ ∀ i : Fin d, 0 ≤ t i := by
  simp only [nonnegOrthant, Set.mem_univ_pi, Set.mem_Ici]
theorem measurableSet_nonnegOrthant (d : ℕ) : MeasurableSet (nonnegOrthant d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici

private def orthantEquivOne : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
private def orthantEquivSucc (k : ℕ) : ℝ × (Fin k → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm

private lemma orthantEquivOne_mp : MeasurePreserving orthantEquivOne volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm _
private lemma orthantEquivOne_preimage : orthantEquivOne ⁻¹' nonnegOrthant 1 = Set.Ici (0 : ℝ) := by
  ext r; simp [orthantEquivOne, mem_nonnegOrthant_iff]

/-- Bochner integration over `nonnegOrthant 1` reduces to integration over `Set.Ici (0 : ℝ)`. -/
theorem setIntegral_nonnegOrthant_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ t in nonnegOrthant 1, f (t 0) = ∫ r in Set.Ici (0 : ℝ), f r := by
  rw [← orthantEquivOne_mp.setIntegral_preimage_emb orthantEquivOne.measurableEmbedding
    (fun t ↦ f (t 0)) (nonnegOrthant 1), orthantEquivOne_preimage]; rfl

private lemma orthantEquivSucc_last {k : ℕ} (r : ℝ) (s : Fin k → ℝ) :
    orthantEquivSucc k (r, s) (Fin.last k) = r :=
  Fin.insertNth_apply_same (α := fun _ ↦ ℝ) (Fin.last k) r s
private lemma orthantEquivSucc_init {k : ℕ} (r : ℝ) (s : Fin k → ℝ) :
    Fin.init (orthantEquivSucc k (r, s)) = s := by
  ext j; change Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last k) r s (Fin.castSucc j) = s j
  rw [← Fin.succAbove_last_apply]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (Fin.last k) r s j
private lemma orthantEquivSucc_mp (k : ℕ) : MeasurePreserving (orthantEquivSucc k) volume volume :=
  (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm _
private lemma orthantEquivSucc_preimage (k : ℕ) :
    orthantEquivSucc k ⁻¹' nonnegOrthant (k + 1) = Set.Ici (0 : ℝ) ×ˢ nonnegOrthant k := by
  ext ⟨r, s⟩; simp only [Set.mem_preimage, mem_nonnegOrthant_iff, Set.mem_prod, Set.mem_Ici]
  rw [(Fin.last k).forall_iff_succAbove]
  simp only [orthantEquivSucc, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
private lemma integrableOn_nonnegOrthant_succ_iff {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (f : ℝ → (Fin k → ℝ) → E) :
    IntegrableOn (fun t ↦ f (t (Fin.last k)) (Fin.init t)) (nonnegOrthant (k + 1)) ↔
      IntegrableOn (Function.uncurry f) (Set.Ici (0 : ℝ) ×ˢ nonnegOrthant k) := by
  have heq : (fun t ↦ f (t (Fin.last k)) (Fin.init t)) ∘ orthantEquivSucc k =
      Function.uncurry f := by ext ⟨r, s⟩; simp [orthantEquivSucc_last, orthantEquivSucc_init]
  rw [← (orthantEquivSucc_mp k).integrableOn_comp_preimage (orthantEquivSucc k).measurableEmbedding,
    orthantEquivSucc_preimage, heq]

/-- Fubini splitting on `nonnegOrthant (k + 1)` factoring out `t (Fin.last k)`. -/
theorem setIntegral_nonnegOrthant_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : ℝ → (Fin k → ℝ) → E}
    (hf : IntegrableOn (fun t ↦ f (t (Fin.last k)) (Fin.init t)) (nonnegOrthant (k + 1))) :
    ∫ t in nonnegOrthant (k + 1), f (t (Fin.last k)) (Fin.init t) =
      ∫ r in Set.Ici (0 : ℝ), ∫ s in nonnegOrthant k, f r s := by
  rw [← (orthantEquivSucc_mp k).setIntegral_preimage_emb (orthantEquivSucc k).measurableEmbedding
    (fun t ↦ f (t (Fin.last k)) (Fin.init t)) (nonnegOrthant (k + 1)), orthantEquivSucc_preimage]
  have hcongr : ∫ z in Set.Ici (0 : ℝ) ×ˢ nonnegOrthant k,
        f ((orthantEquivSucc k z) (Fin.last k)) (Fin.init (orthantEquivSucc k z)) =
      ∫ z in Set.Ici (0 : ℝ) ×ˢ nonnegOrthant k, Function.uncurry f z :=
    setIntegral_congr_fun (measurableSet_Ici.prod (measurableSet_nonnegOrthant k)) fun ⟨r, s⟩ _ ↦
      by simp [orthantEquivSucc_last, orthantEquivSucc_init]
  rw [hcongr]
  exact MeasureTheory.setIntegral_prod (Function.uncurry f)
    ((integrableOn_nonnegOrthant_succ_iff f).mp hf)

section HurwitzStep
open scoped Matrix.Norms.L2Operator

private def lyapCLM {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ where
  toFun X := M * X + X * Mᵀ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]
  cont := ((continuous_const (y := M)).mul continuous_id).add
    (continuous_id.mul (continuous_const (y := Mᵀ)))
private lemma lyapCLM_apply {n : Type*} [Fintype n] (M X : Matrix n n ℝ) :
    lyapCLM M X = M * X + X * Mᵀ := rfl
private def conjMatrixCLM {n : Type*} [Fintype n] (L R : Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ where
  toFun X := L * X * R
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  cont := ((continuous_const (y := L)).mul continuous_id).mul (continuous_const (y := R))
private def bilinearCongruenceCLM {n q : Type*} [Fintype n] [Fintype q]
    (G : q → Matrix n n ℝ) (w : q → ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ where
  toFun X := ∑ k : q, w k • (G k * X * (G k)ᵀ)
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_comm c, Finset.smul_sum, RingHom.id_apply]
  cont := continuous_finsetSum Finset.univ fun k _ ↦ (continuous_const (y := w k)).smul
    (((continuous_const (y := G k)).mul continuous_id).mul (continuous_const (y := (G k)ᵀ)))
private lemma bilinCLM_apply {n q : Type*} [Fintype n] [Fintype q]
    (G : q → Matrix n n ℝ) (w : q → ℝ) (X : Matrix n n ℝ) :
    bilinearCongruenceCLM G w X = ∑ k : q, w k • (G k * X * (G k)ᵀ) := rfl
private def bilinearCongruenceOneCLM {n q : Type*} [Fintype n] [Fintype q]
    (G : q → Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ where
  toFun X := ∑ k : q, G k * X * (G k)ᵀ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]
  cont := continuous_finsetSum Finset.univ fun k _ ↦
    ((continuous_const (y := G k)).mul continuous_id).mul (continuous_const (y := (G k)ᵀ))
private lemma bilinOneCLM_apply {n q : Type*} [Fintype n] [Fintype q]
    (G : q → Matrix n n ℝ) (X : Matrix n n ℝ) :
    bilinearCongruenceOneCLM G X = ∑ k : q, G k * X * (G k)ᵀ := rfl
private lemma integrableOn_bilin {n q β : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [MeasurableSpace β] {ν : Measure β} {S : Set β} (G : q → Matrix n n ℝ) (w : q → ℝ)
    {F : β → Matrix n n ℝ} (hF : IntegrableOn F S ν) :
    IntegrableOn (fun s ↦ ∑ k : q, w k • (G k * F s * (G k)ᵀ)) S ν := by
  convert (bilinearCongruenceCLM G w).integrableOn_comp hF using 2; rfl
private lemma integral_bilin {n q β : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [MeasurableSpace β] {ν : Measure β} {S : Set β} (G : q → Matrix n n ℝ) (w : q → ℝ)
    {F : β → Matrix n n ℝ} (hF : IntegrableOn F S ν) :
    (∫ s in S, ∑ k : q, w k • (G k * F s * (G k)ᵀ) ∂ν) =
      ∑ k : q, w k • (G k * (∫ s in S, F s ∂ν) * (G k)ᵀ) :=
  (bilinearCongruenceCLM G w).integral_comp_comm hF
private lemma integrableOn_bilinOne {n q β : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [MeasurableSpace β] {ν : Measure β} {S : Set β} (G : q → Matrix n n ℝ)
    {F : β → Matrix n n ℝ} (hF : IntegrableOn F S ν) :
    IntegrableOn (fun s ↦ ∑ k : q, G k * F s * (G k)ᵀ) S ν := by
  convert (bilinearCongruenceOneCLM G).integrableOn_comp hF using 2; rfl
private lemma integral_bilinOne {n q β : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [MeasurableSpace β] {ν : Measure β} {S : Set β} (G : q → Matrix n n ℝ)
    {F : β → Matrix n n ℝ} (hF : IntegrableOn F S ν) :
    (∫ s in S, ∑ k : q, G k * F s * (G k)ᵀ ∂ν) = ∑ k : q, G k * (∫ s in S, F s ∂ν) * (G k)ᵀ :=
  (bilinearCongruenceOneCLM G).integral_comp_comm hF
private lemma continuous_exp_smul {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    Continuous fun r : ℝ ↦ NormedSpace.exp (r • M) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

/-- **Single-step Hurwitz Lyapunov integral identity**: for Hurwitz-stable `M` and any `Q`,
`X := ∫ t in Ici 0, exp (t • M) * Q * exp (t • Mᵀ)` satisfies `M * X + X * Mᵀ + Q = 0`. -/
theorem hurwitz_lyapunov_integral_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) (Q : Matrix n n ℝ) :
    let X := ∫ t in Set.Ici (0 : ℝ), NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • Mᵀ)
    M * X + X * Mᵀ + Q = 0 := by
  intro X
  let f : ℝ → Matrix n n ℝ := fun t ↦ NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • Mᵀ)
  have hlhs := (lyapCLM M).continuous.continuousAt.tendsto.comp
    (show Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 X) by
      simpa only [X, integral_Ici_eq_integral_Ioi, Function.comp_def, id_eq] using
        intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
          ((integrableOn_Ici_iff_integrableOn_Ioi).mp
            (hM.integrableOn_exp_smul_mul_exp_smul_transpose Q)) tendsto_id)
  have hftc : ∀ T : ℝ, lyapCLM M (∫ t in (0 : ℝ)..T, f t) = f T - Q := fun T ↦ by
    have hcont : Continuous f :=
      ((continuous_exp_smul M).mul continuous_const).mul (continuous_exp_smul Mᵀ)
    rw [← (lyapCLM M).intervalIntegral_comp_comm (hcont.intervalIntegrable 0 T),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ show HasDerivAt f (lyapCLM M (f s)) s from
          Matrix.hasDerivAt_exp_smul_mul_exp_smul_transpose M Q s)
        (((lyapCLM M).continuous.comp hcont).intervalIntegrable 0 T)]; simp [f]
  have hrhs : Tendsto (fun T : ℝ ↦ f T - Q) atTop (𝓝 (-Q)) := by
    have hprod := (hM.tendsto_exp_smul_atTop_zero.mul (tendsto_const_nhds (x := Q))).mul
      hM.transpose.tendsto_exp_smul_atTop_zero
    simpa [Matrix.zero_mul, Matrix.mul_zero, zero_sub] using hprod.sub tendsto_const_nhds
  rw [← lyapCLM_apply, tendsto_nhds_unique (hlhs.congr hftc) hrhs, neg_add_cancel]

private lemma integrableOn_exp_conj_prod {n β : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace β] {ν : Measure β} [SFinite ν] {M : Matrix n n ℝ} (hM : M.IsHurwitzStable)
    {Q : β → Matrix n n ℝ} {S : Set β} (hQ : IntegrableOn Q S ν) :
    IntegrableOn (fun z : ℝ × β ↦ NormedSpace.exp (z.1 • M) * Q z.2 * NormedSpace.exp (z.1 • Mᵀ))
      (Set.Ici (0 : ℝ) ×ˢ S) (volume.prod ν) := by
  rw [IntegrableOn, ← Measure.prod_restrict]
  obtain ⟨K, α, hK, hα, hdecay⟩ := hM.exists_l2_opNorm_exp_smul_le
  let μ := (volume.restrict (Set.Ici (0 : ℝ))).prod (ν.restrict S)
  have h1 : AEStronglyMeasurable (fun z : ℝ × β ↦ NormedSpace.exp (z.1 • M)) μ :=
    ((continuous_exp_smul M).measurable.comp measurable_fst).aestronglyMeasurable
  have h3 : AEStronglyMeasurable (fun z : ℝ × β ↦ NormedSpace.exp (z.1 • Mᵀ)) μ :=
    ((continuous_exp_smul Mᵀ).measurable.comp measurable_fst).aestronglyMeasurable
  have h_exp : IntegrableOn (fun r : ℝ ↦ K ^ 2 * Real.exp (-(2 * α) * r)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0).const_mul (K ^ 2))
  refine (h_exp.mul_prod hQ.norm).mono' ((h1.mul hQ.aestronglyMeasurable.comp_snd).mul h3) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ici)]
    with z hz
  have hL := hdecay z.1 hz
  have hR : ‖NormedSpace.exp (z.1 • Mᵀ)‖ ≤ K * Real.exp (-α * z.1) := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose (NormedSpace.exp (z.1 • M))).le.trans hL
  have hexp : Real.exp (-α * z.1) * Real.exp (-α * z.1) = Real.exp (-(2 * α) * z.1) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖NormedSpace.exp (z.1 • M) * Q z.2 * NormedSpace.exp (z.1 • Mᵀ)‖
      ≤ (‖NormedSpace.exp (z.1 • M)‖ * ‖Q z.2‖) * ‖NormedSpace.exp (z.1 • Mᵀ)‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ ((K * Real.exp (-α * z.1)) * ‖Q z.2‖) * (K * Real.exp (-α * z.1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) hR (norm_nonneg _)
          (by positivity)
    _ = (K ^ 2 * Real.exp (-(2 * α) * z.1)) * ‖Q z.2‖ := by rw [← hexp]; ring

private lemma integrableOn_exp_conj_orthant {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) (k : ℕ)
    (G : (Fin (k + 1) → ℝ) → Matrix n n ℝ) (hG : IntegrableOn G (nonnegOrthant (k + 1))) :
    IntegrableOn (fun t : Fin (k + 2) → ℝ ↦
        NormedSpace.exp (t (Fin.last (k + 1)) • M) * G (Fin.init t) *
          NormedSpace.exp (t (Fin.last (k + 1)) • Mᵀ)) (nonnegOrthant (k + 2)) :=
  (integrableOn_nonnegOrthant_succ_iff fun r s ↦
    NormedSpace.exp (r • M) * G s * NormedSpace.exp (r • Mᵀ)).mpr (integrableOn_exp_conj_prod hM hG)

private lemma orthant_succ_lyapunov_step {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) (k : ℕ)
    (G : (Fin (k + 1) → ℝ) → Matrix n n ℝ) (hG : IntegrableOn G (nonnegOrthant (k + 1))) :
    let X := ∫ t in nonnegOrthant (k + 2),
      NormedSpace.exp (t (Fin.last (k + 1)) • M) * G (Fin.init t) *
        NormedSpace.exp (t (Fin.last (k + 1)) • Mᵀ)
    M * X + X * Mᵀ + ∫ s in nonnegOrthant (k + 1), G s = 0 := by
  intro X
  have hX : X = ∫ r in Set.Ici (0 : ℝ), NormedSpace.exp (r • M) *
      (∫ s in nonnegOrthant (k + 1), G s) * NormedSpace.exp (r • Mᵀ) := by
    rw [show X = ∫ r in Set.Ici (0 : ℝ), ∫ s in nonnegOrthant (k + 1),
        NormedSpace.exp (r • M) * G s * NormedSpace.exp (r • Mᵀ) from
      setIntegral_nonnegOrthant_succ
        (f := fun r s ↦ NormedSpace.exp (r • M) * G s * NormedSpace.exp (r • Mᵀ))
        (integrableOn_exp_conj_orthant hM k G hG)]
    exact setIntegral_congr_fun measurableSet_Ici fun r _ ↦
      (conjMatrixCLM (NormedSpace.exp (r • M)) (NormedSpace.exp (r • Mᵀ))).integral_comp_comm hG
  rw [hX]; exact hurwitz_lyapunov_integral_eq hM (∫ s in nonnegOrthant (k + 1), G s)
end HurwitzStep
end OrthantFubiniAndLyapunov

/-! ### 5. Gramian Integrals, Partial Sums, Infinite Series, and Existence Predicates -/

section GramianDefinitions
open scoped Matrix.Norms.L2Operator
universe u v
variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n]

section ReachAndBilinearDefs
variable [Fintype m] [DecidableEq m]
/-- Individual reachability Gramian term `P_i` (`P_0 = 0`). -/
def reachTerm (sys : System n m p) : ℕ → Matrix n n ℝ
  | 0 => 0 | k + 1 => ∫ t in nonnegOrthant (k + 1), barP sys k t * (barP sys k t)ᵀ
/-- Truncated reachability Gramian partial sum `\hat{P}_ℓ = ∑_{i=1}^ℓ P_i`. -/
def reachPartialSum (sys : System n m p) (ℓ : ℕ) : Matrix n n ℝ :=
  ∑ i ∈ Finset.Icc 1 ℓ, reachTerm sys i
/-- Infinite-series reachability Gramian `P = ∑_{i=1}^∞ P_i`. -/
def reachGramian (sys : System n m p) : Matrix n n ℝ := ∑' i : ℕ, reachTerm sys i
/-- Existence predicate for the reachability Gramian `P`. -/
def ExistsReachGramian (sys : System n m p) : Prop :=
  (∀ k : ℕ, IntegrableOn (fun t ↦ barP sys k t * (barP sys k t)ᵀ) (nonnegOrthant (k + 1))) ∧
    Summable (reachTerm sys)
/-- Individual bilinear observability Gramian term `Q^B_i` (`Q^B_0 = 0`). -/
def obsBilinearTerm [Fintype p] (sys : System n m p) : ℕ → Matrix n n ℝ
  | 0 => 0 | k + 1 => ∫ t in nonnegOrthant (k + 1), barQB sys k t * (barQB sys k t)ᵀ
/-- Infinite-series bilinear observability Gramian `Q^B = ∑_{i=1}^∞ Q^B_i`. -/
def obsBilinearGramian [Fintype p] (sys : System n m p) : Matrix n n ℝ :=
  ∑' i : ℕ, obsBilinearTerm sys i
/-- Existence predicate for the bilinear observability Gramian `Q^B`. -/
def ExistsObsBilinearGramian [Fintype p] (sys : System n m p) : Prop :=
  (∀ k : ℕ, IntegrableOn (fun t ↦ barQB sys k t * (barQB sys k t)ᵀ) (nonnegOrthant (k + 1))) ∧
    Summable (obsBilinearTerm sys)
end ReachAndBilinearDefs

section ObsDefs
variable [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
/-- Individual standard observability Gramian term `Q^S_i` (`Q^S_0 = 0`). -/
def obsStdTerm (sys : System n m p) : ℕ → Matrix n n ℝ
  | 0 => 0 | k + 1 => ∫ t in nonnegOrthant (k + 1), barQS sys k t * (barQS sys k t)ᵀ
/-- Truncated standard observability Gramian partial sum `\hat{Q}^S_ℓ = ∑_{i=1}^ℓ Q^S_i`. -/
def obsStdPartialSum (sys : System n m p) (ℓ : ℕ) : Matrix n n ℝ :=
  ∑ i ∈ Finset.Icc 1 ℓ, obsStdTerm sys i
/-- Infinite-series standard observability Gramian `Q^S = ∑_{i=1}^∞ Q^S_i`. -/
def obsStdGramian (sys : System n m p) : Matrix n n ℝ := ∑' i : ℕ, obsStdTerm sys i
/-- Existence predicate for the standard observability Gramian `Q^S`. -/
def ExistsObsStdGramian (sys : System n m p) : Prop :=
  (∀ k : ℕ, IntegrableOn (fun t ↦ barQS sys k t * (barQS sys k t)ᵀ) (nonnegOrthant (k + 1))) ∧
    Summable (obsStdTerm sys)
/-- Mixed bilinear-quadratic observability Gramian term `Q_{i, j}` (`0` if `i = 0` or `j = 0`). -/
def obsPadhiPairTerm (sys : System n m p) : ℕ → ℕ → Matrix n n ℝ
  | 0, _ => 0 | _, 0 => 0
  | k + 1, l + 1 => ∫ z in nonnegOrthant (k + 1) ×ˢ nonnegOrthant (l + 1),
      barQPair sys k l z.1 z.2 * (barQPair sys k l z.1 z.2)ᵀ
/-- Padhi's observability Gramian `Q^P = Q^B + ∑_{i, j = 1}^∞ Q_{i, j}`. -/
def obsPadhiGramian (sys : System n m p) : Matrix n n ℝ :=
  obsBilinearGramian sys + ∑' q : ℕ × ℕ, obsPadhiPairTerm sys q.1 q.2
/-- Existence predicate for Padhi's observability Gramian `Q^P`. -/
def ExistsObsPadhiGramian (sys : System n m p) : Prop :=
  ExistsObsBilinearGramian sys ∧
    (∀ k l : ℕ, IntegrableOn (fun z : (Fin (k + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
          barQPair sys k l z.1 z.2 * (barQPair sys k l z.1 z.2)ᵀ)
        (nonnegOrthant (k + 1) ×ˢ nonnegOrthant (l + 1))) ∧
    Summable (fun q : ℕ × ℕ ↦ obsPadhiPairTerm sys q.1 q.2)
/-- Individual alternative observability Gramian term `Q^A_i` (`Q^A_0 = 0`). -/
def obsAltTerm (sys : System n m p) : ℕ → Matrix n n ℝ
  | 0 => 0 | k + 1 => ∫ t in nonnegOrthant (k + 1), barQA sys k t * (barQA sys k t)ᵀ
/-- Infinite-series alternative observability Gramian `Q^A = ∑_{i=1}^∞ Q^A_i`. -/
def obsAltGramian (sys : System n m p) : Matrix n n ℝ := ∑' i : ℕ, obsAltTerm sys i
/-- Existence predicate for the alternative observability Gramian `Q^A`. -/
def ExistsObsAltGramian (sys : System n m p) : Prop :=
  (∀ k : ℕ, IntegrableOn (fun t ↦ barQA sys k t * (barQA sys k t)ᵀ) (nonnegOrthant (k + 1))) ∧
    Summable (obsAltTerm sys)
/-- Individual mixed observability Gramian term `Q^M_i` (`Q^M_0 = 0`) with weights `phi`. -/
def obsMixedTerm (sys : System n m p) (phi : m → ℝ) : ℕ → Matrix n n ℝ
  | 0 => 0 | k + 1 => ∫ t in nonnegOrthant (k + 1), barQM sys phi k t * (barQM sys phi k t)ᵀ
/-- Infinite-series mixed observability Gramian `Q^M = ∑_{i=1}^∞ Q^M_i` with weights `phi`. -/
def obsMixedGramian (sys : System n m p) (phi : m → ℝ) : Matrix n n ℝ :=
  ∑' i : ℕ, obsMixedTerm sys phi i
/-- Existence predicate for the mixed observability Gramian `Q^M` with weights `phi`. -/
def ExistsObsMixedGramian (sys : System n m p) (phi : m → ℝ) : Prop :=
  (∀ k : ℕ,
      IntegrableOn (fun t ↦ barQM sys phi k t * (barQM sys phi k t)ᵀ) (nonnegOrthant (k + 1))) ∧
    Summable (obsMixedTerm sys phi)
@[simp] theorem obsMixedTerm_one (sys : System n m p) (i : ℕ) :
    obsMixedTerm sys (fun _ ↦ 1) i = obsStdTerm sys i := by
  cases i <;> simp [obsMixedTerm, obsStdTerm]
@[simp] theorem obsMixedGramian_one (sys : System n m p) :
    obsMixedGramian sys (fun _ ↦ 1) = obsStdGramian sys := by simp [obsMixedGramian, obsStdGramian]
@[simp] theorem obsMixedTerm_zero (sys : System n m p) (i : ℕ) :
    obsMixedTerm sys (fun _ ↦ 0) i = obsAltTerm sys i := by
  cases i <;> simp [obsMixedTerm, obsAltTerm, barQM_zero_phi_mul_transpose]
@[simp] theorem obsMixedGramian_zero (sys : System n m p) :
    obsMixedGramian sys (fun _ ↦ 0) = obsAltGramian sys := by simp [obsMixedGramian, obsAltGramian]
end ObsDefs

private lemma integrableOn_exp_base {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) (Q : Matrix n n ℝ) :
    IntegrableOn (fun t : Fin 1 → ℝ ↦ NormedSpace.exp (t 0 • M) * Q * NormedSpace.exp (t 0 • Mᵀ))
      (nonnegOrthant 1) := by
  rw [← orthantEquivOne_mp.integrableOn_comp_preimage orthantEquivOne.measurableEmbedding,
    orthantEquivOne_preimage]
  exact hM.integrableOn_exp_smul_mul_exp_smul_transpose Q

theorem integrableOn_barP_outer [Fintype m] [DecidableEq m] {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (k : ℕ) :
    IntegrableOn (fun t ↦ barP sys k t * (barP sys k t)ᵀ) (nonnegOrthant (k + 1)) := by
  induction k with
  | zero => simp only [barP_zero_mul_transpose]; exact integrableOn_exp_base hA (sys.B * sys.Bᵀ)
  | succ k ih =>
      simp only [barP_succ_mul_transpose]
      exact integrableOn_exp_conj_orthant hA k
        (fun s ↦ ∑ r : m, sys.N r * (barP sys k s * (barP sys k s)ᵀ) * (sys.N r)ᵀ)
        (integrableOn_bilinOne sys.N ih)

section ObsIntegrable
variable [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
theorem integrableOn_barQM_outer {sys : System n m p} (hA : sys.A.IsHurwitzStable) (phi : m → ℝ)
    (k : ℕ) :
    IntegrableOn (fun t ↦ barQM sys phi k t * (barQM sys phi k t)ᵀ) (nonnegOrthant (k + 1)) := by
  induction k with
  | zero =>
      simp only [barQM_zero_mul_transpose]
      simpa only [Matrix.transpose_transpose] using
        integrableOn_exp_base hA.transpose (sys.Cᵀ * sys.C)
  | succ k ih =>
      simp only [barQM_succ_mul_transpose]
      have hQ1 := integrableOn_bilin (fun r ↦ (sys.N r)ᵀ) (fun r ↦ (phi r) ^ 2) ih
      simp only [Matrix.transpose_transpose] at hQ1
      have hQ : IntegrableOn (fun s ↦ (∑ r : m, (phi r) ^ 2 • ((sys.N r)ᵀ *
          (barQM sys phi k s * (barQM sys phi k s)ᵀ) * sys.N r)) +
          ∑ j : p, sys.M j * (barP sys k s * (barP sys k s)ᵀ) * (sys.M j)ᵀ)
          (nonnegOrthant (k + 1)) :=
        hQ1.add (integrableOn_bilinOne sys.M (integrableOn_barP_outer hA k))
      simpa only [Matrix.transpose_transpose] using
        integrableOn_exp_conj_orthant hA.transpose k _ hQ
theorem integrableOn_barQS_outer {sys : System n m p} (hA : sys.A.IsHurwitzStable) (k : ℕ) :
    IntegrableOn (fun t ↦ barQS sys k t * (barQS sys k t)ᵀ) (nonnegOrthant (k + 1)) := by
  simpa only [← barQM_one] using integrableOn_barQM_outer hA (fun _ ↦ 1) k
theorem integrableOn_barQA_outer {sys : System n m p} (hA : sys.A.IsHurwitzStable) (k : ℕ) :
    IntegrableOn (fun t ↦ barQA sys k t * (barQA sys k t)ᵀ) (nonnegOrthant (k + 1)) := by
  simpa only [← barQM_zero_phi_mul_transpose] using integrableOn_barQM_outer hA (fun _ ↦ 0) k
end ObsIntegrable

theorem reachTerm_one_eq_infiniteControllabilityGramian [Fintype m] [DecidableEq m]
    (sys : System n m p) : reachTerm sys 1 = Matrix.infiniteControllabilityGramian sys.A sys.B := by
  dsimp only [reachTerm]; change ∫ t in nonnegOrthant 1, barP sys 0 t * (barP sys 0 t)ᵀ = _
  simp_rw [barP_zero_mul_transpose]
  rw [setIntegral_nonnegOrthant_one (f := fun r ↦
    NormedSpace.exp (r • sys.A) * (sys.B * sys.Bᵀ) * NormedSpace.exp (r • sys.Aᵀ)),
    Matrix.infiniteControllabilityGramian_def]
end GramianDefinitions

/-! ### 6. Generalized Lyapunov Equations -/

section LyapunovEquations
open scoped Matrix.Norms.L2Operator
universe u v
variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n]

private lemma partialSum_lyapunov_of_rec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L Pi1 Pi2 : E →L[ℝ] E) (Cmat : E) (f g : ℕ → E) (hf1 : L (f 1) + Cmat = 0)
    (hrec : ∀ i : ℕ, 2 ≤ i → L (f i) + Pi1 (f (i - 1)) + Pi2 (g (i - 1)) = 0)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    L (∑ i ∈ Finset.Icc 1 ℓ, f i) + Pi1 (∑ i ∈ Finset.Icc 1 (ℓ - 1), f i) +
      Pi2 (∑ i ∈ Finset.Icc 1 (ℓ - 1), g i) + Cmat = 0 := by
  have hIcc_f : ∑ i ∈ Finset.Icc 1 ℓ, f i = f 1 + ∑ i ∈ Finset.Icc 2 ℓ, f i := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ ℓ)]; rfl
  have hshift : ∀ h : ℕ → E,
      ∑ i ∈ Finset.Icc 1 (ℓ - 1), h i = ∑ i ∈ Finset.Icc 2 ℓ, h (i - 1) := fun h ↦
    Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩) (fun i _ ↦ by simp)
  rw [hIcc_f, hshift f, hshift g, map_add, map_sum, map_sum, map_sum]
  have hsum : ∑ i ∈ Finset.Icc 2 ℓ, (L (f i) + Pi1 (f (i - 1)) + Pi2 (g (i - 1))) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hrec i (Finset.mem_Icc.mp hi).1
  simp only [Finset.sum_add_distrib] at hsum
  calc L (f 1) + ∑ x ∈ Finset.Icc 2 ℓ, L (f x) +
        ∑ x ∈ Finset.Icc 2 ℓ, Pi1 (f (x - 1)) + ∑ x ∈ Finset.Icc 2 ℓ, Pi2 (g (x - 1)) + Cmat
      = (L (f 1) + Cmat) + (∑ x ∈ Finset.Icc 2 ℓ, L (f x) +
          ∑ x ∈ Finset.Icc 2 ℓ, Pi1 (f (x - 1)) + ∑ x ∈ Finset.Icc 2 ℓ, Pi2 (g (x - 1))) := by abel
    _ = 0 := by rw [hf1, hsum, add_zero]

private lemma tsum_lyapunov_of_rec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L Pi1 Pi2 : E →L[ℝ] E) (Cmat : E) (f g : ℕ → E)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hf1 : L (f 1) + Cmat = 0)
    (hrec : ∀ i : ℕ, 2 ≤ i → L (f i) + Pi1 (f (i - 1)) + Pi2 (g (i - 1)) = 0)
    (hfS : Summable f) (hgS : Summable g) :
    L (∑' i : ℕ, f i) + Pi1 (∑' i : ℕ, f i) + Pi2 (∑' i : ℕ, g i) + Cmat = 0 := by
  have hS_L := L.summable hfS; have hS_P1 := Pi1.summable hfS; have hS_P2 := Pi2.summable hgS
  have hL_split : (∑' i : ℕ, L (f i)) = L (f 1) + ∑' k : ℕ, L (f (k + 2)) := by
    rw [hS_L.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hS_L).tsum_eq_zero_add]; simp [hf0]
  have hP1_shift : (∑' i : ℕ, Pi1 (f i)) = ∑' k : ℕ, Pi1 (f (k + 1)) := by
    rw [hS_P1.tsum_eq_zero_add]; simp [hf0]
  have hP2_shift : (∑' i : ℕ, Pi2 (g i)) = ∑' k : ℕ, Pi2 (g (k + 1)) := by
    rw [hS_P2.tsum_eq_zero_add]; simp [hg0]
  have hsum_tail : (∑' k : ℕ, L (f (k + 2))) + (∑' k : ℕ, Pi1 (f (k + 1))) +
      ∑' k : ℕ, Pi2 (g (k + 1)) = 0 := by
    have hS1 := (summable_nat_add_iff 2).mpr hS_L
    have hS2 := (summable_nat_add_iff 1).mpr hS_P1; have hS3 := (summable_nat_add_iff 1).mpr hS_P2
    rw [← hS1.tsum_add hS2, ← (hS1.add hS2).tsum_add hS3,
      show (fun k : ℕ ↦ L (f (k + 2)) + Pi1 (f (k + 1)) + Pi2 (g (k + 1))) = fun _ ↦ 0 from
        funext fun k ↦ by
          have hk := hrec (k + 2) (by omega); rwa [show k + 2 - 1 = k + 1 from rfl] at hk,
      tsum_zero]
  rw [L.map_tsum hfS, Pi1.map_tsum hfS, Pi2.map_tsum hgS, hL_split, hP1_shift, hP2_shift]
  calc L (f 1) + ∑' k, L (f (k + 2)) + ∑' k, Pi1 (f (k + 1)) + ∑' k, Pi2 (g (k + 1)) + Cmat
      = (L (f 1) + Cmat) + ((∑' k, L (f (k + 2))) + (∑' k, Pi1 (f (k + 1))) +
          ∑' k, Pi2 (g (k + 1))) := by abel
    _ = 0 := by rw [hf1, hsum_tail, add_zero]

section ReachLyap
variable [Fintype m] [DecidableEq m]
/-- Base reachability Gramian Lyapunov equation: `A P₁ + P₁ Aᵀ + B Bᵀ = 0`. -/
theorem reachTerm_one_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) :
    sys.A * reachTerm sys 1 + reachTerm sys 1 * sys.Aᵀ + sys.B * sys.Bᵀ = 0 := by
  rw [reachTerm_one_eq_infiniteControllabilityGramian,
    hA.mul_infiniteControllabilityGramian_add_mul_transpose sys.B, neg_add_cancel]
/-- Inductive reachability Gramian Lyapunov equation for `i ≥ 2`:
`A P_i + P_i Aᵀ + ∑ k, N_k P_{i-1} N_kᵀ = 0`. -/
theorem reachTerm_succ_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) {i : ℕ}
    (hi : 2 ≤ i) :
    sys.A * reachTerm sys i + reachTerm sys i * sys.Aᵀ +
      ∑ k : m, sys.N k * reachTerm sys (i - 1) * (sys.N k)ᵀ = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  change sys.A * reachTerm sys (k + 2) + reachTerm sys (k + 2) * sys.Aᵀ +
    ∑ r : m, sys.N r * reachTerm sys (k + 1) * (sys.N r)ᵀ = 0
  dsimp only [reachTerm]; simp_rw [barP_succ_mul_transpose]
  have ih := integrableOn_barP_outer hA k
  have hstep := orthant_succ_lyapunov_step hA k _ (integrableOn_bilinOne sys.N ih)
  rwa [integral_bilinOne sys.N ih] at hstep
/-- Fixed-point partial-sum reachability Lyapunov equation for `\hat{P}_ℓ` (`ℓ ≥ 2`). -/
theorem reachPartialSum_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) :
    sys.A * reachPartialSum sys ℓ + reachPartialSum sys ℓ * sys.Aᵀ +
      (∑ k : m, sys.N k * reachPartialSum sys (ℓ - 1) * (sys.N k)ᵀ) + sys.B * sys.Bᵀ = 0 := by
  simpa only [reachPartialSum, lyapCLM_apply, bilinOneCLM_apply, zero_apply, add_zero] using
    partialSum_lyapunov_of_rec (lyapCLM sys.A) (bilinearCongruenceOneCLM sys.N) 0 (sys.B * sys.Bᵀ)
      (reachTerm sys) (reachTerm sys) (reachTerm_one_lyapunov hA)
      (fun i hi ↦ by
        simpa only [lyapCLM_apply, bilinOneCLM_apply, zero_apply, add_zero] using
          reachTerm_succ_lyapunov hA hi) hℓ
/-- If `sys.A` is Hurwitz stable and `P` exists, then `P` satisfies the generalized reachability
Lyapunov equation `A P + P Aᵀ + ∑ k, N_k P (N_k)ᵀ + B Bᵀ = 0`. -/
theorem reachGramian_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hP : ExistsReachGramian sys) :
    sys.A * reachGramian sys + reachGramian sys * sys.Aᵀ +
      (∑ k : m, sys.N k * reachGramian sys * (sys.N k)ᵀ) + sys.B * sys.Bᵀ = 0 := by
  simpa only [reachGramian, lyapCLM_apply, bilinOneCLM_apply, zero_apply, add_zero] using
    tsum_lyapunov_of_rec (lyapCLM sys.A) (bilinearCongruenceOneCLM sys.N) 0 (sys.B * sys.Bᵀ)
      (reachTerm sys) (reachTerm sys) rfl rfl (reachTerm_one_lyapunov hA)
      (fun i hi ↦ by
        simpa only [lyapCLM_apply, bilinOneCLM_apply, zero_apply, add_zero] using
          reachTerm_succ_lyapunov hA hi) hP.2 hP.2
theorem reachGramian_lyapunov_of_isLQO {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hLQO : sys.IsLQO) (hP : ExistsReachGramian sys) :
    sys.A * reachGramian sys + reachGramian sys * sys.Aᵀ + sys.B * sys.Bᵀ = 0 := by
  simpa only [hLQO _, Matrix.zero_mul, Matrix.mul_zero, Matrix.transpose_zero,
    Finset.sum_const_zero, add_zero] using reachGramian_lyapunov hA hP
end ReachLyap

section ObsLyap
variable [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
omit [DecidableEq n] [Fintype m] [DecidableEq m] [DecidableEq p] in
private lemma sum_M_symm {sys : System n m p} (hSymm : sys.IsSymmOutput) (P : Matrix n n ℝ) :
    (∑ j : p, sys.M j * P * (sys.M j)ᵀ) = ∑ j : p, sys.M j * P * sys.M j :=
  Finset.sum_congr rfl fun j _ ↦ by rw [(hSymm j).eq]
/-- Base mixed observability Lyapunov equation: `Aᵀ Q^M_1 + Q^M_1 A + Cᵀ C = 0`. -/
theorem obsMixedTerm_one_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) (phi : m → ℝ) :
    sys.Aᵀ * obsMixedTerm sys phi 1 + obsMixedTerm sys phi 1 * sys.A + sys.Cᵀ * sys.C = 0 := by
  dsimp only [obsMixedTerm]
  change (sys.Aᵀ * ∫ t in nonnegOrthant 1, barQM sys phi 0 t * (barQM sys phi 0 t)ᵀ) +
    (∫ t in nonnegOrthant 1, barQM sys phi 0 t * (barQM sys phi 0 t)ᵀ) * sys.A + sys.Cᵀ * sys.C = 0
  simp_rw [barQM_zero_mul_transpose]
  rw [setIntegral_nonnegOrthant_one (f := fun r ↦
    NormedSpace.exp (r • sys.Aᵀ) * (sys.Cᵀ * sys.C) * NormedSpace.exp (r • sys.A))]
  simpa only [Matrix.transpose_transpose] using
    hurwitz_lyapunov_integral_eq hA.transpose (sys.Cᵀ * sys.C)
/-- Inductive mixed observability Lyapunov equation for `i ≥ 2`. -/
theorem obsMixedTerm_succ_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (phi : m → ℝ) {i : ℕ} (hi : 2 ≤ i) :
    sys.Aᵀ * obsMixedTerm sys phi i + obsMixedTerm sys phi i * sys.A +
      (∑ k : m, (phi k) ^ 2 • ((sys.N k)ᵀ * obsMixedTerm sys phi (i - 1) * sys.N k)) +
      (∑ j : p, sys.M j * reachTerm sys (i - 1) * (sys.M j)ᵀ) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  change sys.Aᵀ * obsMixedTerm sys phi (k + 2) + obsMixedTerm sys phi (k + 2) * sys.A +
    (∑ r : m, (phi r) ^ 2 • ((sys.N r)ᵀ * obsMixedTerm sys phi (k + 1) * sys.N r)) +
    (∑ j : p, sys.M j * reachTerm sys (k + 1) * (sys.M j)ᵀ) = 0
  dsimp only [obsMixedTerm, reachTerm]; simp_rw [barQM_succ_mul_transpose]
  have ihP := integrableOn_barP_outer hA k; have ihQ := integrableOn_barQM_outer hA phi k
  have hQ1 := integrableOn_bilin (fun r ↦ (sys.N r)ᵀ) (fun r ↦ (phi r) ^ 2) ihQ
  simp only [Matrix.transpose_transpose] at hQ1
  have hQ2 := integrableOn_bilinOne sys.M ihP
  have hQ : IntegrableOn (fun s ↦ (∑ r : m, (phi r) ^ 2 • ((sys.N r)ᵀ *
      (barQM sys phi k s * (barQM sys phi k s)ᵀ) * sys.N r)) +
      ∑ j : p, sys.M j * (barP sys k s * (barP sys k s)ᵀ) * (sys.M j)ᵀ)
      (nonnegOrthant (k + 1)) := hQ1.add hQ2
  have hstep := orthant_succ_lyapunov_step hA.transpose k _ hQ
  have hI1 := integral_bilin (fun r ↦ (sys.N r)ᵀ) (fun r ↦ (phi r) ^ 2) ihQ
  simp only [Matrix.transpose_transpose] at hI1 hstep
  rw [integral_add hQ1 hQ2, hI1, integral_bilinOne sys.M ihP] at hstep
  simpa only [add_assoc] using hstep
/-- If `sys.A` is Hurwitz stable and `P` and `Q^M` exist, then `Q^M` satisfies the weighted
generalized Lyapunov equation
`Aᵀ Q^M + Q^M A + ∑ k, φ_k^2 (N_k)ᵀ Q^M N_k + ∑ j, M_j P (M_j)ᵀ + Cᵀ C = 0`. -/
theorem obsMixedGramian_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) (phi : m → ℝ)
    (hP : ExistsReachGramian sys) (hQM : ExistsObsMixedGramian sys phi) :
    sys.Aᵀ * obsMixedGramian sys phi + obsMixedGramian sys phi * sys.A +
      (∑ k : m, (phi k) ^ 2 • ((sys.N k)ᵀ * obsMixedGramian sys phi * sys.N k)) +
      (∑ j : p, sys.M j * reachGramian sys * (sys.M j)ᵀ) + sys.Cᵀ * sys.C = 0 := by
  simpa only [obsMixedGramian, reachGramian, lyapCLM_apply, bilinCLM_apply, bilinOneCLM_apply,
    Matrix.transpose_transpose] using tsum_lyapunov_of_rec (lyapCLM sys.Aᵀ)
    (bilinearCongruenceCLM (fun r ↦ (sys.N r)ᵀ) (fun r ↦ (phi r) ^ 2))
    (bilinearCongruenceOneCLM sys.M) (sys.Cᵀ * sys.C) (obsMixedTerm sys phi) (reachTerm sys) rfl rfl
    (by simpa only [lyapCLM_apply, Matrix.transpose_transpose] using
      obsMixedTerm_one_lyapunov hA phi)
    (fun i hi ↦ by simpa only [lyapCLM_apply, bilinCLM_apply, bilinOneCLM_apply,
      Matrix.transpose_transpose, add_assoc] using obsMixedTerm_succ_lyapunov hA phi hi) hQM.2 hP.2
theorem obsMixedGramian_lyapunov_of_isSymmOutput {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hSymm : sys.IsSymmOutput) (phi : m → ℝ) (hP : ExistsReachGramian sys)
    (hQM : ExistsObsMixedGramian sys phi) :
    sys.Aᵀ * obsMixedGramian sys phi + obsMixedGramian sys phi * sys.A +
      (∑ k : m, (phi k) ^ 2 • ((sys.N k)ᵀ * obsMixedGramian sys phi * sys.N k)) +
      (∑ j : p, sys.M j * reachGramian sys * sys.M j) + sys.Cᵀ * sys.C = 0 := by
  rw [← sum_M_symm hSymm]; exact obsMixedGramian_lyapunov hA phi hP hQM

theorem obsStdTerm_one_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) :
    sys.Aᵀ * obsStdTerm sys 1 + obsStdTerm sys 1 * sys.A + sys.Cᵀ * sys.C = 0 := by
  simpa only [obsMixedTerm_one] using obsMixedTerm_one_lyapunov hA (fun _ ↦ 1)
theorem obsStdTerm_succ_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) {i : ℕ}
    (hi : 2 ≤ i) :
    sys.Aᵀ * obsStdTerm sys i + obsStdTerm sys i * sys.A +
      (∑ k : m, (sys.N k)ᵀ * obsStdTerm sys (i - 1) * sys.N k) +
      (∑ j : p, sys.M j * reachTerm sys (i - 1) * (sys.M j)ᵀ) = 0 := by
  simpa only [obsMixedTerm_one, one_pow, one_smul] using
    obsMixedTerm_succ_lyapunov hA (fun _ ↦ 1) hi
theorem obsStdPartialSum_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) :
    sys.Aᵀ * obsStdPartialSum sys ℓ + obsStdPartialSum sys ℓ * sys.A +
      (∑ k : m, (sys.N k)ᵀ * obsStdPartialSum sys (ℓ - 1) * sys.N k) +
      (∑ j : p, sys.M j * reachPartialSum sys (ℓ - 1) * (sys.M j)ᵀ) + sys.Cᵀ * sys.C = 0 := by
  simpa only [obsStdPartialSum, reachPartialSum, lyapCLM_apply, bilinOneCLM_apply,
    Matrix.transpose_transpose] using partialSum_lyapunov_of_rec (lyapCLM sys.Aᵀ)
    (bilinearCongruenceOneCLM (fun r ↦ (sys.N r)ᵀ)) (bilinearCongruenceOneCLM sys.M)
    (sys.Cᵀ * sys.C) (obsStdTerm sys) (reachTerm sys)
    (by simpa only [lyapCLM_apply, Matrix.transpose_transpose] using obsStdTerm_one_lyapunov hA)
    (fun i hi ↦ by simpa only [lyapCLM_apply, bilinOneCLM_apply, Matrix.transpose_transpose,
      add_assoc] using obsStdTerm_succ_lyapunov hA hi) hℓ
/-- If `sys.A` is Hurwitz stable and `P` and `Q^S` exist, then `Q^S` satisfies
`Aᵀ Q^S + Q^S A + ∑ k, (N_k)ᵀ Q^S N_k + ∑ j, M_j P (M_j)ᵀ + Cᵀ C = 0`. -/
theorem obsStdGramian_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hP : ExistsReachGramian sys) (hQS : ExistsObsStdGramian sys) :
    sys.Aᵀ * obsStdGramian sys + obsStdGramian sys * sys.A +
      (∑ k : m, (sys.N k)ᵀ * obsStdGramian sys * sys.N k) +
      (∑ j : p, sys.M j * reachGramian sys * (sys.M j)ᵀ) + sys.Cᵀ * sys.C = 0 := by
  have hQM : ExistsObsMixedGramian sys (fun _ ↦ 1) :=
    ⟨fun k ↦ by simpa only [barQM_one] using hQS.1 k,
      by simpa only [funext (obsMixedTerm_one sys)] using hQS.2⟩
  simpa only [obsMixedGramian_one, one_pow, one_smul] using
    obsMixedGramian_lyapunov hA (fun _ ↦ 1) hP hQM
theorem obsStdGramian_lyapunov_of_isSymmOutput {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hSymm : sys.IsSymmOutput) (hP : ExistsReachGramian sys) (hQS : ExistsObsStdGramian sys) :
    sys.Aᵀ * obsStdGramian sys + obsStdGramian sys * sys.A +
      (∑ k : m, (sys.N k)ᵀ * obsStdGramian sys * sys.N k) +
      (∑ j : p, sys.M j * reachGramian sys * sys.M j) + sys.Cᵀ * sys.C = 0 := by
  rw [← sum_M_symm hSymm]; exact obsStdGramian_lyapunov hA hP hQS
theorem obsStdGramian_lyapunov_of_isLQO {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hLQO : sys.IsLQO) (hSymm : sys.IsSymmOutput) (hP : ExistsReachGramian sys)
    (hQS : ExistsObsStdGramian sys) :
    sys.Aᵀ * obsStdGramian sys + obsStdGramian sys * sys.A +
      (∑ j : p, sys.M j * reachGramian sys * sys.M j) + sys.Cᵀ * sys.C = 0 := by
  simpa only [hLQO _, Matrix.zero_mul, Matrix.mul_zero, Matrix.transpose_zero,
    Finset.sum_const_zero, add_zero] using obsStdGramian_lyapunov_of_isSymmOutput hA hSymm hP hQS

theorem obsAltTerm_one_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) :
    sys.Aᵀ * obsAltTerm sys 1 + obsAltTerm sys 1 * sys.A + sys.Cᵀ * sys.C = 0 := by
  simpa only [obsMixedTerm_zero] using obsMixedTerm_one_lyapunov hA (fun _ ↦ 0)
theorem obsAltTerm_succ_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable) {i : ℕ}
    (hi : 2 ≤ i) :
    sys.Aᵀ * obsAltTerm sys i + obsAltTerm sys i * sys.A +
      ∑ j : p, sys.M j * reachTerm sys (i - 1) * (sys.M j)ᵀ = 0 := by
  simpa only [obsMixedTerm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_smul, Finset.sum_const_zero, add_zero] using obsMixedTerm_succ_lyapunov hA (fun _ ↦ 0) hi
/-- If `sys.A` is Hurwitz stable and `P` and `Q^A` exist, then `Q^A` satisfies
`Aᵀ Q^A + Q^A A + ∑ j, M_j P (M_j)ᵀ + Cᵀ C = 0`. -/
theorem obsAltGramian_lyapunov {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hP : ExistsReachGramian sys) (hQA : ExistsObsAltGramian sys) :
    sys.Aᵀ * obsAltGramian sys + obsAltGramian sys * sys.A +
      (∑ j : p, sys.M j * reachGramian sys * (sys.M j)ᵀ) + sys.Cᵀ * sys.C = 0 := by
  have hQM : ExistsObsMixedGramian sys (fun _ ↦ 0) :=
    ⟨fun k ↦ by simpa only [barQM_zero_phi_mul_transpose] using hQA.1 k,
      by simpa only [funext (obsMixedTerm_zero sys)] using hQA.2⟩
  simpa only [obsMixedGramian_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_smul, Finset.sum_const_zero, add_zero] using obsMixedGramian_lyapunov hA (fun _ ↦ 0) hP hQM
theorem obsAltGramian_lyapunov_of_isSymmOutput {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hSymm : sys.IsSymmOutput) (hP : ExistsReachGramian sys) (hQA : ExistsObsAltGramian sys) :
    sys.Aᵀ * obsAltGramian sys + obsAltGramian sys * sys.A +
      (∑ j : p, sys.M j * reachGramian sys * sys.M j) + sys.Cᵀ * sys.C = 0 := by
  rw [← sum_M_symm hSymm]; exact obsAltGramian_lyapunov hA hP hQA
end ObsLyap
end LyapunovEquations
end Papers.arxiv_2507_03684
