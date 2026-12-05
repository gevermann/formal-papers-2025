module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Hamid R.
   Rabiee, "Momentum-based Accelerated Algorithm for Distributed Optimization under Sector-Bound
   Nonlinearity", arXiv:2506.22855 (v1), https://arxiv.org/abs/2506.22855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22855.ProblemDefs
public import PaperLib.Combinatorics.Digraph.LaplacianStability
public import PaperLib.LinearAlgebra.Eigenspace.Defective
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases

/-!
# Laplacian Spectral Theory, Block Schur Determinants, and Eigenvalue Perturbation
  (`arXiv:2506.22855v1`)

Formalization of the algebraic and spectral auxiliary lemmas in Sections 2–3 of Doostmohammadian
and Rabiee (2025), *Momentum-based Accelerated Algorithm for Distributed Optimization under
Sector-Bound Nonlinearity* (`arXiv:2506.22855v1`), proved entirely under standard Lean axioms:

1. **Lemma 1 (`lem_laplac`)**: For any weight-balanced, nonnegative, strongly connected network
   weight matrix `W : Matrix V V ℝ` (`AssumpNet W`), the signed Laplacian `paperLaplacian W`
   has left/right null vector `1`, factors its characteristic polynomial as
   `X * (-(W.reducedOutLaplacian R)).charpoly` via orthogonal consensus/disagreement splitting,
   has `0` as a simple eigenvalue, has all nonzero eigenvalues strictly in the open left
   half-plane (`μ.re < 0`), and has purely real eigenvalues (`μ.im = 0`) when `W` is symmetric.
2. **Lemma 4 (`lem_sigma`, `eq_block`, `eq_block0`)**: Exact off-diagonal Schur complement
   determinant formula `(fromBlocks D E F G).det = (-1) ^ card n * E.det * (F - G * ⅟E * D).det`
   together with `Fin 1` and `Fin 2` counterexamples refuting the literal printed identity
   `det(E) * det(F - D * E⁻¹ * G)` (missing `(-1) ^ n` sign and reversed Schur product order).
3. **Lemma 3 (`lem_dM`, `eq_dalpha`)**: Repaired simple-eigenvalue first-order derivative formula
   `lam' = u ⬝ᵥ (P' *ᵥ v 0)` under biorthogonality `u ⬝ᵥ v 0 = 1` (and the general quotient
   `u ⬝ᵥ (P' *ᵥ v 0) / (u ⬝ᵥ v 0)` when `u ⬝ᵥ v 0 ≠ 0`), paired with an explicit `2 × 2`
   counterexample refuting the paper's Euclidean unit-norm normalization `u ⬝ᵥ u = v ⬝ᵥ v = 1`.

## Main declarations

- Lemma 1: `lemma1_zero_eigenvectors`, `consensusOrthogMatrix`,
  `consensusOrthogMatrix_transpose_mul_self`, `consensusOrthogMatrix_mul_transpose`,
  `transpose_consensusOrthogMatrix_mul_paperLaplacian_mul`,
  `charpoly_paperLaplacian_eq_X_mul_neg_reducedOutLaplacian`, `lemma1_zero_simple_eigenvalue`,
  `lemma1_nonzero_eigenvalues_lhp`, `lemma1_undirected_real_eigenvalues`.
- Lemma 4: `lemma4_repaired_det_fromBlocks_offDiag`,
  `lemma4_repaired_det_fromBlocks_offDiag_inv`, `lemma4_literal_counterexample_fin_one`,
  `lemma4_literal_counterexample_fin_two`.
- Lemma 3: `lemma3_repaired_nonunit_quotient`,
  `lemma3_repaired_biorthogonal_simple`, `lemma3_literal_counterexample`.

## Source correspondence

- `elsarticle_MomentOpt_rev1.tex` (`arXiv:2506.22855v1`):
  - `\label{lem_laplac}`: `lemma1_zero_eigenvectors`, `lemma1_zero_simple_eigenvalue`,
    `lemma1_nonzero_eigenvalues_lhp`, `lemma1_undirected_real_eigenvalues`.
  - `\label{lem_sigma}`, `\label{eq_block0}`:
    `lemma4_repaired_det_fromBlocks_offDiag`, `lemma4_literal_counterexample_fin_one`,
    `lemma4_literal_counterexample_fin_two`.
  - `\label{lem_dM}`, `\label{eq_dalpha}`: `lemma3_repaired_biorthogonal_simple`,
    `lemma3_literal_counterexample`.

## Formalization Notes

- In `\label{lem_dM}` (`\eqref{eq_dalpha}`), Euclidean unit-norm left and right eigenvectors fail
  unless biorthogonally normalized (`uᵀ v = 1`, `lemma3_literal_counterexample`); repaired for
  simple eigenvalues in `lemma3_repaired_biorthogonal_simple`.
- In `\label{lem_sigma}` (`\eqref{eq_block0}`), `det(M) = det(E) * det(F - D * E⁻¹ * G)` omits
  the column-block swap sign `(-1) ^ n` and reverses the Schur complement product `G * E⁻¹ * D`;
  refuted in `lemma4_literal_counterexample_fin_one` and `lemma4_literal_counterexample_fin_two`,
  and repaired in `lemma4_repaired_det_fromBlocks_offDiag`.
-/

open Matrix Polynomial
open scoped Topology

namespace Papers.arxiv_2506_22855

public section

/-! ### 1. Lemma 1: Weighted-Digraph Laplacian Spectrum (`lem_laplac`) -/

section LemmaOne

/-- Left and right null vector `1` of `paperLaplacian W` for any weight-balanced `W`. -/
theorem lemma1_zero_eigenvectors {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hbal : W.IsWeightBalanced) :
    paperLaplacian W *ᵥ 1 = 0 ∧ 1 ᵥ* paperLaplacian W = 0 :=
  ⟨paperLaplacian_mulVec_one W, vecMul_one_paperLaplacian hbal⟩

/-- Orthogonal consensus-disagreement basis matrix `[consensusUnitVec V | R]` indexed on
`V × (Unit ⊕ κ)`. -/
noncomputable def consensusOrthogMatrix {V κ : Type*} [Fintype V]
    (R : Matrix V κ ℝ) : Matrix V (Unit ⊕ κ) ℝ :=
  Matrix.fromCols (Matrix.of fun i (_ : Unit) ↦ Matrix.consensusUnitVec V i) R

theorem consensusOrthogMatrix_def {V κ : Type*} [Fintype V] (R : Matrix V κ ℝ) :
    consensusOrthogMatrix R =
      Matrix.fromCols (Matrix.of fun i (_ : Unit) ↦ Matrix.consensusUnitVec V i) R := by rfl

@[simp] theorem consensusOrthogMatrix_apply_inl {V κ : Type*} [Fintype V]
    (R : Matrix V κ ℝ) (i : V) (u : Unit) :
    consensusOrthogMatrix R i (Sum.inl u) = Matrix.consensusUnitVec V i := by rfl

@[simp] theorem consensusOrthogMatrix_apply_inr {V κ : Type*} [Fintype V]
    (R : Matrix V κ ℝ) (i : V) (j : κ) :
    consensusOrthogMatrix R i (Sum.inr j) = R i j := by rfl

/-- Column orthonormality `Qᵀ * Q = 1` for `Q = consensusOrthogMatrix R`. -/
theorem consensusOrthogMatrix_transpose_mul_self {V κ : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype κ] [DecidableEq κ] {R : Matrix V κ ℝ}
    (hR : IsDisagreementBasis R) :
    (consensusOrthogMatrix R)ᵀ * consensusOrthogMatrix R = 1 := by
  ext (u | i) (v | j)
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, consensusOrthogMatrix_apply_inl,
      Matrix.one_apply_eq]
    simpa [dotProduct] using (consensusUnitVec_dotProduct_self (ι := V))
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, consensusOrthogMatrix_apply_inl,
      consensusOrthogMatrix_apply_inr, Matrix.one_apply_ne Sum.inl_ne_inr]
    simpa [dotProduct] using hR.dotProduct_consensusUnitVec_col j
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, consensusOrthogMatrix_apply_inl,
      consensusOrthogMatrix_apply_inr, Matrix.one_apply_ne Sum.inr_ne_inl]
    have hdot := hR.dotProduct_consensusUnitVec_col i
    simp only [dotProduct] at hdot
    simpa [mul_comm] using hdot
  · have hij : (Rᵀ * R) i j = (1 : Matrix κ κ ℝ) i j :=
      congrFun (congrFun hR.transpose_mul_self i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij

/-- Row completeness `Q * Qᵀ = 1` for `Q = consensusOrthogMatrix R`. -/
theorem consensusOrthogMatrix_mul_transpose {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] {R : Matrix V κ ℝ} (hR : IsDisagreementBasis R) :
    consensusOrthogMatrix R * (consensusOrthogMatrix R)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique]
  have hRRt : (R * Rᵀ) i j = consensusProjMatrix V i j :=
    congrFun (congrFun hR.mul_transpose i) j
  have hproj : consensusProjMatrix V i j =
      (1 : Matrix V V ℝ) i j - vecMulVec (consensusUnitVec V) (consensusUnitVec V) i j := by
    rw [consensusProjMatrix_eq_one_sub_vecMulVec]; rfl
  simp only [Finset.sum_singleton, consensusOrthogMatrix_apply_inl,
    consensusOrthogMatrix_apply_inr, Matrix.transpose_apply]
  have hsum : (∑ x : κ, R i x * R j x) = (R * Rᵀ) i j := by
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hsum, hRRt, hproj, vecMulVec_apply]
  ring

private lemma paperLaplacian_mulVec_consensusUnitVec {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) :
    paperLaplacian W *ᵥ consensusUnitVec V = 0 := by
  rw [consensusUnitVec_def, mulVec_smul, paperLaplacian_mulVec_one, smul_zero]

private lemma consensusUnitVec_vecMul_paperLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hbal : W.IsWeightBalanced) :
    consensusUnitVec V ᵥ* paperLaplacian W = 0 := by
  rw [consensusUnitVec_def, smul_vecMul, vecMul_one_paperLaplacian hbal, smul_zero]

private lemma transpose_consensusOrthogMatrix_mul_paperLaplacian_mul_aux
    {V κ : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (R : Matrix V κ ℝ) :
    let B : Matrix Unit κ ℝ := Matrix.of fun _ j ↦
      consensusUnitVec V ⬝ᵥ (paperLaplacian W *ᵥ fun i ↦ R i j)
    (consensusOrthogMatrix R)ᵀ * paperLaplacian W * consensusOrthogMatrix R =
      Matrix.fromBlocks 0 B 0 (-(W.reducedOutLaplacian R)) := by
  dsimp only
  rw [Matrix.mul_assoc]
  ext (u | i) (v | j)
  · have hcol : (paperLaplacian W *ᵥ consensusUnitVec V) = 0 :=
      paperLaplacian_mulVec_consensusUnitVec W
    simp only [Matrix.mul_apply, Matrix.transpose_apply, consensusOrthogMatrix_apply_inl,
      Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
    have hdot : (∑ x : V, consensusUnitVec V x * ∑ y : V,
        paperLaplacian W x y * consensusUnitVec V y) =
        consensusUnitVec V ⬝ᵥ (paperLaplacian W *ᵥ consensusUnitVec V) := rfl
    rw [hdot, hcol, dotProduct_zero]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, consensusOrthogMatrix_apply_inl,
      consensusOrthogMatrix_apply_inr, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, dotProduct,
      mulVec]
  · have hcol : (paperLaplacian W *ᵥ consensusUnitVec V) = 0 :=
      paperLaplacian_mulVec_consensusUnitVec W
    simp only [Matrix.mul_apply, Matrix.transpose_apply, consensusOrthogMatrix_apply_inl,
      consensusOrthogMatrix_apply_inr, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    have hsum : (∑ x : V, R x i * ∑ y : V, paperLaplacian W x y * consensusUnitVec V y) =
        ∑ x : V, R x i * (paperLaplacian W *ᵥ consensusUnitVec V) x := rfl
    rw [hsum, hcol]
    simp
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.reducedOutLaplacian_def,
      paperLaplacian_def, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rfl

/-- Under weight balance, orthogonal change of basis by `Q = consensusOrthogMatrix R` block
diagonalizes `paperLaplacian W` into `fromBlocks 0 0 0 (-(W.reducedOutLaplacian R))`. -/
theorem transpose_consensusOrthogMatrix_mul_paperLaplacian_mul
    {V κ : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hbal : W.IsWeightBalanced) (R : Matrix V κ ℝ) :
    (consensusOrthogMatrix R)ᵀ * paperLaplacian W * consensusOrthogMatrix R =
      Matrix.fromBlocks 0 0 0 (-(W.reducedOutLaplacian R)) := by
  rw [transpose_consensusOrthogMatrix_mul_paperLaplacian_mul_aux]
  congr 1
  ext u j
  simp only [Matrix.of_apply, Matrix.zero_apply]
  rw [dotProduct_mulVec, consensusUnitVec_vecMul_paperLaplacian hbal, zero_dotProduct]

/-- Similarity reduction of the characteristic polynomial: for any nonempty vertex set and
orthonormal disagreement basis `R`,
`(paperLaplacian W).charpoly = X * (-(W.reducedOutLaplacian R)).charpoly`. -/
theorem charpoly_paperLaplacian_eq_X_mul_neg_reducedOutLaplacian
    {V κ : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype κ] [DecidableEq κ]
    (W : Matrix V V ℝ) {R : Matrix V κ ℝ} (hR : IsDisagreementBasis R) :
    (paperLaplacian W).charpoly =
      Polynomial.X * (-(W.reducedOutLaplacian R)).charpoly := by
  have hcard : Fintype.card (Unit ⊕ κ) = Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_unit, hR.card_eq_sub_one]
    have := Fintype.card_pos (α := V); omega
  let e : Unit ⊕ κ ≃ V := Fintype.equivOfCardEq hcard
  let Q := consensusOrthogMatrix R
  let Q₀ : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ := Q.submatrix e id
  have hQ₀tQ₀ : Q₀ᵀ * Q₀ = 1 := by
    ext x y
    simpa [Q₀, Q, Matrix.mul_apply, Matrix.transpose_apply] using (e.sum_comp fun v ↦
      Q v x * Q v y).trans (congrFun (congrFun (consensusOrthogMatrix_transpose_mul_self hR) x) y)
  have hQ₀Q₀t : Q₀ * Q₀ᵀ = 1 := by
    ext x y
    simpa [Q₀, Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      e.apply_eq_iff_eq] using
        congrFun (congrFun (consensusOrthogMatrix_mul_transpose hR) (e x)) (e y)
  let u : (Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ)ˣ := ⟨Q₀, Q₀ᵀ, hQ₀Q₀t, hQ₀tQ₀⟩
  have hconj :
      (paperLaplacian W).reindex e.symm e.symm =
        u.val * (Qᵀ * paperLaplacian W * Q) * u.val⁻¹ := by
    rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.inv_eq_right_inv hQ₀Q₀t]
    change (paperLaplacian W).submatrix e e = Q₀ * (Qᵀ * paperLaplacian W * Q) * Q₀ᵀ
    have hQt_sub : Q₀ * Qᵀ = (Q * Qᵀ).submatrix e id := by ext a b; simp [Q₀, Matrix.mul_apply]
    have hQ_sub : Q * Q₀ᵀ = (Q * Qᵀ).submatrix id e := by ext a b; simp [Q₀, Matrix.mul_apply]
    rw [show Q₀ * (Qᵀ * paperLaplacian W * Q) * Q₀ᵀ =
      (Q₀ * Qᵀ) * paperLaplacian W * (Q * Q₀ᵀ) by simp only [Matrix.mul_assoc],
      hQt_sub, hQ_sub, consensusOrthogMatrix_mul_transpose hR]
    ext x y; simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hcp : (paperLaplacian W).charpoly = (Qᵀ * paperLaplacian W * Q).charpoly := by
    rw [← Matrix.charpoly_reindex e.symm (paperLaplacian W), hconj, Matrix.charpoly_units_conj]
  rw [hcp, show Q = consensusOrthogMatrix R from rfl,
    transpose_consensusOrthogMatrix_mul_paperLaplacian_mul_aux,
    Matrix.charpoly_fromBlocks_zero₂₁]
  simp [Matrix.charpoly_zero]

/-- **Lemma 1 (simple zero eigenvalue)**: for any nonempty `AssumpNet W`, `0` is a simple
eigenvalue of `paperLaplacian W` (viewed over `ℂ`). -/
theorem lemma1_zero_simple_eigenvalue {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {W : Matrix V V ℝ} (hW : AssumpNet W) :
    ((paperLaplacian W).map (algebraMap ℝ ℂ)).HasSimpleEigenvalue 0 := by
  obtain ⟨R, hR⟩ := exists_isDisagreementBasis (ι := V)
  let M : Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) ℝ :=
    -(W.reducedOutLaplacian R)
  have hstab : M.IsHurwitzStable :=
    isHurwitzStable_neg_reducedOutLaplacian hW.nonneg hW.balanced hW.stronglyConnected hR
  have hchar : ((paperLaplacian W).map (algebraMap ℝ ℂ)).charpoly =
      Polynomial.X * (M.charpoly.map (algebraMap ℝ ℂ)) := by
    rw [Matrix.charpoly_map, charpoly_paperLaplacian_eq_X_mul_neg_reducedOutLaplacian W hR,
      Polynomial.map_mul, Polynomial.map_X]
  have hM_ne : M.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    (M.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  have hM_nroot : ¬ (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot (0 : ℂ) := by
    intro hroot
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hroot
    have hlt : (0 : ℂ).re < 0 := (Matrix.isHurwitzStable_iff.mp hstab) 0 hroot
    norm_num at hlt
  have hmult0 : (M.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity 0 = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun h ↦ absurd h hM_nroot
  rw [Matrix.hasSimpleEigenvalue_iff, hchar,
    Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hM_ne)]
  have hX : (Polynomial.X : ℂ[X]).rootMultiplicity 0 = 1 := by
    simpa only [map_zero, sub_zero] using Polynomial.rootMultiplicity_X_sub_C_self (x := (0 : ℂ))
  rw [hX, hmult0, add_zero]

/-- **Lemma 1 (Hurwitz stability of nonzero eigenvalues)**: for any nonempty `AssumpNet W`, every
nonzero eigenvalue of `paperLaplacian W` lies strictly in the open left half-plane. -/
theorem lemma1_nonzero_eigenvalues_lhp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {W : Matrix V V ℝ} (hW : AssumpNet W) :
    ∀ μ : ℂ, Polynomial.aeval μ (paperLaplacian W).charpoly = 0 → μ ≠ 0 → μ.re < 0 := by
  obtain ⟨R, hR⟩ := exists_isDisagreementBasis (ι := V)
  let M : Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) ℝ :=
    -(W.reducedOutLaplacian R)
  have hstab : M.IsHurwitzStable :=
    isHurwitzStable_neg_reducedOutLaplacian hW.nonneg hW.balanced hW.stronglyConnected hR
  intro μ hroot hμ
  rw [charpoly_paperLaplacian_eq_X_mul_neg_reducedOutLaplacian W hR, map_mul,
    Polynomial.aeval_X] at hroot
  exact (Matrix.isHurwitzStable_iff.mp hstab) μ ((mul_eq_zero.mp hroot).resolve_left hμ)

/-- **Lemma 1 (undirected spectrum)**: if `W` is symmetric, every complex eigenvalue of
`paperLaplacian W` is real (`μ.im = 0`). -/
theorem lemma1_undirected_real_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hsym : W.IsSymm) :
    ∀ μ : ℂ, Polynomial.aeval μ (paperLaplacian W).charpoly = 0 → μ.im = 0 := by
  intro μ hroot
  let LC : Matrix V V ℂ := (paperLaplacian W).map (algebraMap ℝ ℂ)
  have hsymL : (paperLaplacian W).IsSymm := by
    rw [paperLaplacian_def, Matrix.IsSymm, Matrix.transpose_neg,
      (isSymm_outLaplacian_iff W).mpr hsym]
  have hLC : LC.IsHermitian := by
    ext i j
    simp only [LC, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.coe_algebraMap,
      Complex.star_def, Complex.conj_ofReal, hsymL.apply i j]
  have heval : LC.charpoly.eval μ = 0 := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]; exact hroot
  rw [hLC.charpoly_eq, Polynomial.eval_prod] at heval
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp heval
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  simp [hi]

end LemmaOne

/-! ### 2. Lemma 4: Off-Diagonal Block Schur Complement Determinants (`lem_sigma`) -/

section LemmaFour

private def blockSwapPair {n : Type*} [DecidableEq n] (i : n) : Equiv.Perm (n ⊕ n) :=
  Equiv.swap (Sum.inl i) (Sum.inr i)

private lemma list_prod_blockSwapPair_apply {n : Type*} [DecidableEq n] :
    ∀ (l : List n), l.Nodup → ∀ x : n,
      (l.map blockSwapPair).prod (Sum.inl x) = (if x ∈ l then Sum.inr x else Sum.inl x) ∧
      (l.map blockSwapPair).prod (Sum.inr x) = (if x ∈ l then Sum.inl x else Sum.inr x)
  | [], _, x => by simp
  | a :: t, hnd, x => by
    rw [List.nodup_cons] at hnd
    have ih := list_prod_blockSwapPair_apply t hnd.2 x
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, List.mem_cons]
    by_cases hxa : x = a
    · subst hxa; simp only [hnd.1, ↓reduceIte] at ih; rw [ih.1, ih.2]; simp [blockSwapPair]
    · have h1 : blockSwapPair a (Sum.inl x) = Sum.inl x := by
        dsimp [blockSwapPair]
        exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxa (Sum.inl.inj h)) Sum.inl_ne_inr
      have h2 : blockSwapPair a (Sum.inr x) = Sum.inr x := by
        dsimp [blockSwapPair]
        exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h ↦ hxa (Sum.inr.inj h))
      by_cases hxt : x ∈ t <;> simp_all

private lemma perm_sign_list_blockSwapPair {n : Type*} [Fintype n] [DecidableEq n] :
    ∀ l : List n, (Equiv.Perm.sign (l.map blockSwapPair).prod : ℤ) = (-1 : ℤ) ^ l.length
  | [] => by simp
  | a :: t => by
    rw [List.map_cons, List.prod_cons, map_mul, Units.val_mul,
      perm_sign_list_blockSwapPair t, blockSwapPair, Equiv.Perm.sign_swap Sum.inl_ne_inr]
    simp [pow_succ']

private lemma perm_sign_sumComm {n : Type*} [Fintype n] [DecidableEq n] :
    (Equiv.Perm.sign (Equiv.sumComm n n) : ℤ) = (-1 : ℤ) ^ Fintype.card n := by
  let l : List n := Finset.univ.toList
  have hl : l.Nodup := Finset.nodup_toList Finset.univ
  have heq : (l.map blockSwapPair).prod = Equiv.sumComm n n := by
    ext (x | x)
    · simpa [l] using (list_prod_blockSwapPair_apply l hl x).1
    · simpa [l] using (list_prod_blockSwapPair_apply l hl x).2
  rw [← heq, perm_sign_list_blockSwapPair, Finset.length_toList, Finset.card_univ]

/-- **Repaired Lemma 4**: for square `n × n` blocks `D, E, F, G` over a
commutative ring `R` with `[Invertible E]`,
`det (fromBlocks D E F G) = (-1) ^ card n * det E * det (F - G * ⅟E * D)`. -/
theorem lemma4_repaired_det_fromBlocks_offDiag {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (D E F G : Matrix n n R) [Invertible E] :
    (Matrix.fromBlocks D E F G).det =
      (-1 : R) ^ Fintype.card n * E.det * (F - G * ⅟E * D).det := by
  have hsub : Matrix.fromBlocks D E F G =
      (Matrix.fromBlocks E D G F).submatrix id (Equiv.sumComm n n) := by
    ext (i | i) (j | j) <;> rfl
  rw [hsub, Matrix.det_permute', Matrix.det_fromBlocks₁₁]
  have hsign : ((Equiv.Perm.sign (Equiv.sumComm n n) : ℤ) : R) = (-1 : R) ^ Fintype.card n := by
    rw [perm_sign_sumComm]; push_cast; rfl
  rw [hsign, ← mul_assoc]

/-- Nonsingular-inverse form of repaired Lemma 4 over a commutative ring when `IsUnit E.det`. -/
theorem lemma4_repaired_det_fromBlocks_offDiag_inv {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (D E F G : Matrix n n R) (hE : IsUnit E.det) :
    (Matrix.fromBlocks D E F G).det =
      (-1 : R) ^ Fintype.card n * E.det * (F - G * E⁻¹ * D).det := by
  let : Invertible E := Matrix.invertibleOfIsUnitDet E hE
  rw [lemma4_repaired_det_fromBlocks_offDiag D E F G, Matrix.invOf_eq_nonsing_inv]

/-- Literal `1 × 1` counterexample to Lemma 4 (`\eqref{eq_block0}`): taking `D = 0, E = 1, F = 1,
G = 0` gives `det(M) = -1 ≠ 1 = det(E) * det(F - D * E⁻¹ * G)` due to the missing `(-1) ^ n`
block-swap sign. -/
theorem lemma4_literal_counterexample_fin_one :
    ∃ D E F G : Matrix (Fin 1) (Fin 1) ℝ,
      E.det ≠ 0 ∧ (Matrix.fromBlocks D E F G).det ≠ E.det * (F - D * E⁻¹ * G).det := by
  let D : Matrix (Fin 1) (Fin 1) ℝ := 0; let E : Matrix (Fin 1) (Fin 1) ℝ := 1
  let F : Matrix (Fin 1) (Fin 1) ℝ := 1; let G : Matrix (Fin 1) (Fin 1) ℝ := 0
  refine ⟨D, E, F, G, by simp [E], ?_⟩
  have : Invertible E := invertibleOne
  have hdet : (Matrix.fromBlocks D E F G).det = -1 := by
    rw [lemma4_repaired_det_fromBlocks_offDiag]; simp [D, E, F, G]
  rw [hdet]; simp [D, E, F, G]; norm_num

/-- Literal `2 × 2` counterexample to Lemma 4 (`\eqref{eq_block0}`), where `(-1) ^ 2 = 1` so the
sign discrepancy vanishes, yet the noncommuting product order `D * E⁻¹ * G` fails against the
true Schur complement `F - G * E⁻¹ * D`: `det(M) = -1 ≠ 0 = det(E) * det(F - D * E⁻¹ * G)`. -/
theorem lemma4_literal_counterexample_fin_two :
    ∃ D E F G : Matrix (Fin 2) (Fin 2) ℝ,
      E.det ≠ 0 ∧ (Matrix.fromBlocks D E F G).det ≠ E.det * (F - D * E⁻¹ * G).det := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let E : Matrix (Fin 2) (Fin 2) ℝ := 1
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
  refine ⟨D, E, F, G, by simp [E], ?_⟩
  have : Invertible E := invertibleOne
  have hLHS : (Matrix.fromBlocks D E F G).det = -1 := by
    rw [lemma4_repaired_det_fromBlocks_offDiag]
    have hGD : F - G * ⅟E * D = Matrix.of ![![1, 0], ![0, -1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, E, F, G]
    rw [hGD, Matrix.det_fin_two]; simp [E]
  have hDG : F - D * E⁻¹ * G = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, E, F, G]
  rw [hLHS, hDG, Matrix.det_zero, mul_zero]; norm_num

end LemmaFour

/-! ### 3. Lemma 3: First-Order Perturbation Derivative of Simple Eigenvalues (`lem_dM`) -/

section LemmaThree

/-- General first-order derivative formula for a smooth right eigenbranch `P(α) *ᵥ v(α) =
lam(α) • v(α)` paired with a left eigenvector `u ᵥ* P(0) = lam(0) • u` satisfying `u ⬝ᵥ v(0) ≠ 0`:
`lam' = (u ⬝ᵥ (P' *ᵥ v 0)) / (u ⬝ᵥ v 0)`. -/
theorem lemma3_repaired_nonunit_quotient {n : Type*} [Fintype n]
    {P : ℝ → Matrix n n ℝ} {P' : Matrix n n ℝ}
    {v : ℝ → n → ℝ} {v' : n → ℝ} {lam : ℝ → ℝ} {lam' : ℝ} {u : n → ℝ}
    (hP : ∀ i j, HasDerivAt (fun α ↦ P α i j) (P' i j) 0)
    (hv : ∀ i, HasDerivAt (fun α ↦ v α i) (v' i) 0)
    (hlam : HasDerivAt lam lam' 0)
    (heig : ∀ᶠ α in 𝓝 0, P α *ᵥ v α = lam α • v α)
    (hleft : u ᵥ* P 0 = lam 0 • u)
    (huv : u ⬝ᵥ v 0 ≠ 0) :
    lam' = (u ⬝ᵥ (P' *ᵥ v 0)) / (u ⬝ᵥ v 0) := by
  have hd_lhs : HasDerivAt (fun α ↦ u ⬝ᵥ (P α *ᵥ v α))
      (u ⬝ᵥ (P' *ᵥ v 0) + u ⬝ᵥ (P 0 *ᵥ v')) 0 := by
    have hsum : HasDerivAt (fun α ↦ ∑ i : n, ∑ j : n, u i * (P α i j * v α j))
        (∑ i : n, ∑ j : n, u i * (P' i j * v 0 j + P 0 i j * v' j)) 0 :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        ((hP i j).mul (hv j)).const_mul (u i)
    rw [show (fun α ↦ ∑ i : n, ∑ j : n, u i * (P α i j * v α j)) =
        fun α ↦ u ⬝ᵥ (P α *ᵥ v α) by ext α; simp [dotProduct, Matrix.mulVec, Finset.mul_sum],
      show (∑ i : n, ∑ j : n, u i * (P' i j * v 0 j + P 0 i j * v' j)) =
        u ⬝ᵥ (P' *ᵥ v 0) + u ⬝ᵥ (P 0 *ᵥ v') by
          simp [dotProduct, Matrix.mulVec, mul_add, Finset.sum_add_distrib, Finset.mul_sum]]
      at hsum
    exact hsum
  have hd_uv : HasDerivAt (fun α ↦ u ⬝ᵥ v α) (u ⬝ᵥ v') 0 := by
    have hsum : HasDerivAt (fun α ↦ ∑ i : n, u i * v α i) (∑ i : n, u i * v' i) 0 :=
      HasDerivAt.fun_sum fun i _ ↦ (hv i).const_mul (u i)
    simpa only [dotProduct] using hsum
  have hd_rhs : HasDerivAt (fun α ↦ lam α * (u ⬝ᵥ v α))
      (lam' * (u ⬝ᵥ v 0) + lam 0 * (u ⬝ᵥ v')) 0 := hlam.mul hd_uv
  have hev : (fun α ↦ u ⬝ᵥ (P α *ᵥ v α)) =ᶠ[𝓝 0] (fun α ↦ lam α * (u ⬝ᵥ v α)) := by
    filter_upwards [heig] with α hα; rw [hα, dotProduct_smul, smul_eq_mul]
  have heq : u ⬝ᵥ (P' *ᵥ v 0) + u ⬝ᵥ (P 0 *ᵥ v') =
      lam' * (u ⬝ᵥ v 0) + lam 0 * (u ⬝ᵥ v') :=
    (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hswap : u ⬝ᵥ (P 0 *ᵥ v') = lam 0 * (u ⬝ᵥ v') := by
    rw [dotProduct_mulVec, hleft, smul_dotProduct, smul_eq_mul]
  rw [hswap] at heq
  exact (eq_div_iff huv).mpr (by linarith)

/-- **Repaired Lemma 3 (`\label{lem_dM}`, simple eigenvalue case)**: when right and left
eigenvectors are biorthogonally normalized (`u ⬝ᵥ v 0 = 1`), `lam' = u ⬝ᵥ (P' *ᵥ v 0)`. -/
theorem lemma3_repaired_biorthogonal_simple {n : Type*} [Fintype n]
    {P : ℝ → Matrix n n ℝ} {P' : Matrix n n ℝ}
    {v : ℝ → n → ℝ} {v' : n → ℝ} {lam : ℝ → ℝ} {lam' : ℝ} {u : n → ℝ}
    (hP : ∀ i j, HasDerivAt (fun α ↦ P α i j) (P' i j) 0)
    (hv : ∀ i, HasDerivAt (fun α ↦ v α i) (v' i) 0)
    (hlam : HasDerivAt lam lam' 0)
    (heig : ∀ᶠ α in 𝓝 0, P α *ᵥ v α = lam α • v α)
    (hleft : u ᵥ* P 0 = lam 0 • u)
    (hbiorth : u ⬝ᵥ v 0 = 1) :
    lam' = u ⬝ᵥ (P' *ᵥ v 0) := by
  have h := lemma3_repaired_nonunit_quotient hP hv hlam heig hleft
    (by rw [hbiorth]; exact one_ne_zero)
  rwa [hbiorth, div_one] at h

/-- Literal counterexample to Lemma 3 (`\label{lem_dM}`, `\eqref{eq_dalpha}`): with Euclidean
unit eigenvectors `v ⬝ᵥ v = 1` and `u ⬝ᵥ u = 1` (not biorthogonal `u ⬝ᵥ v = 1`), the simple
eigenvalue branch `lam(α) = 1 + α` of `P(α) = Matrix.of ![![1 + α, 1], ![0, 2]]` has derivative
`1` at `0`, yet `u ⬝ᵥ (P' *ᵥ v) = (Real.sqrt 2)⁻¹ ≠ 1`. -/
theorem lemma3_literal_counterexample :
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun α ↦ Matrix.of ![![1 + α, 1], ![0, 2]]
    let P' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let lam : ℝ → ℝ := fun α ↦ 1 + α
    let v : Fin 2 → ℝ := ![1, 0]
    let u : Fin 2 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]
    (∀ i j, HasDerivAt (fun α ↦ P α i j) (P' i j) 0) ∧
      HasDerivAt lam 1 0 ∧
      P 0 *ᵥ v = (1 : ℝ) • v ∧
      u ᵥ* P 0 = (1 : ℝ) • u ∧
      v ⬝ᵥ v = 1 ∧
      u ⬝ᵥ u = 1 ∧
      (∀ α ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), Polynomial.aeval (lam α) (P α).charpoly = 0) ∧
      u ⬝ᵥ (P' *ᵥ v) ≠ 1 := by
  dsimp only
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun α ↦ Matrix.of ![![1 + α, 1], ![0, 2]]
  let P' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let lam : ℝ → ℝ := fun α ↦ 1 + α
  let v : Fin 2 → ℝ := ![1, 0]
  let u : Fin 2 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]
  refine ⟨fun i j ↦ ?_, ?_, ?_, ?_, ?_, ?_, fun α _ ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · simpa [P, P'] using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    · simpa [P, P'] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · simpa [P, P'] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [P, P'] using hasDerivAt_const (0 : ℝ) (2 : ℝ)
  · simpa [lam] using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
  · ext i; fin_cases i <;> simp [mulVec, dotProduct]
  · ext j
    fin_cases j
    · simp [vecMul, dotProduct]
    · simp [vecMul, dotProduct]; ring
  · simp [dotProduct]
  · have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    simp [dotProduct, h2]; norm_num
  · have hup : (P α).IsUpperTriangular := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [P]
    rw [Matrix.charpoly_of_isUpperTriangular _ hup, Fin.prod_univ_two]; simp [P]
  · have hval : u ⬝ᵥ (P' *ᵥ v) = (Real.sqrt 2)⁻¹ := by simp [P', v, u, mulVec, dotProduct]
    rw [hval]
    intro h
    have hsq : Real.sqrt 2 = 1 := inv_inj.mp (h.trans inv_one.symm)
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [hsq, mul_one] at h2
    norm_num at h2

end LemmaThree

end

end Papers.arxiv_2506_22855
