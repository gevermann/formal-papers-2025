module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon,
   Jérôme Malick, "Knapsack with compactness: a semidefinite approach", arXiv:2504.17543,
   https://arxiv.org/abs/2504.17543. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import PaperLib.Optimization.Qubo.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Semidefinite Tools, Schur Complements, and the ROAD Matrix

Formalization under standard Lean axioms of the semidefinite programming tools from Appendix A
and Appendix B (together with the diagonal-entry observations and ROAD matrix identity in
Sections 2.1–2.2) of Villuendas, Besançon, and Malick (`arXiv:2504.17543`).

## Main declarations

- **Lifted conic block matrix**: `Papers.arxiv_2504_17543.sdpLiftMatrix`, block/entry API
  (`sdpLiftMatrix_def`, `sdpLiftMatrix_inl_inl`, `sdpLiftMatrix_inl_inr`,
  `sdpLiftMatrix_inr_inl`, `sdpLiftMatrix_inr_inr`, `isSymm_sdpLiftMatrix_iff`), and binary
  outer-product lifting (`sdpLiftMatrix_vecMulVec_of_isBinaryVec`,
  `posSemidef_sdpLiftMatrix_vecMulVec_of_isBinaryVec`).
- **Schur complement characterization**:
  `Papers.arxiv_2504_17543.posSemidef_fromBlocks_iff_of_isUnit₁₁` and its specialization
  `posSemidef_sdpLiftMatrix_iff`, together with entry bounds
  (`posSemidef_of_posSemidef_sdpLiftMatrix`, `isSymm_of_posSemidef_sdpLiftMatrix`,
  `diag_sq_le_diag_of_posSemidef_sdpLiftMatrix`,
  `isUnitBoxVec_diag_of_posSemidef_sdpLiftMatrix`,
  `apply_sq_le_diag_mul_diag_of_posSemidef`,
  `abs_apply_le_one_of_posSemidef_sdpLiftMatrix`,
  `apply_eq_zero_of_diag_eq_zero_of_posSemidef_sdpLiftMatrix`,
  `apply_eq_diag_of_diag_eq_one_of_posSemidef_sdpLiftMatrix`).
- **Rank-1 binary PSD decomposition and Appendix A Theorem 1**:
  `eq_vecMulVec_diag_of_posSemidef_sdpLiftMatrix_of_isBinaryVec_diag`,
  `rank_eq_one_of_isBinaryMatrix_of_posSemidef_sdpLiftMatrix` (the true `⇐` direction),
  `counterexample_rank_one_not_isBinaryMatrix` and
  `counterexample_rank_one_not_isBinaryMatrix_fin2` (explicit counterexamples to the literal `⇒`
  direction with $\mathrm{rank}(X) = 1$), `rank_sdpLiftMatrix_eq_one_iff_isBinaryMatrix` (the
  sharp repaired characterization with $\mathrm{rank}(Y) = 1$ following De Meijer–Sotirov),
  `eq_vecMulVec_diag_of_rank_sdpLiftMatrix_eq_one`,
  `eq_vecMulVec_diag_of_posSemidef_of_isBinaryMatrix_of_rank_le_one`,
  `eq_vecMulVec_diag_of_posSemidef_of_isBinaryMatrix_of_rank_eq_one`,
  `exists_isBinaryVec_of_posSemidef_of_isBinaryMatrix_of_rank_le_one`,
  `exists_isBinaryVec_vecMulVec_of_posSemidef_of_rank_one`, and
  `rank_vecMulVec_self_eq_one_of_ne_zero`.
- **ROAD matrix**: `Papers.arxiv_2504_17543.roadMatrix`, entry/symmetry API (`roadMatrix_def`,
  `roadMatrix_apply_self`, `roadMatrix_apply_of_ne`, `diag_roadMatrix`, `isSymm_roadMatrix`),
  `posSemidef_sdpLiftMatrix_roadMatrix`, `posSemidef_roadMatrix`, and
  `roadMatrix_eq_vecMulVec_of_isBinaryVec`.

## Source correspondence

- Appendix A, Lemma 1:
  `posSemidef_fromBlocks_iff_of_isUnit₁₁` (for `fromBlocks A Bᵀ B C` with Schur complement
  `C - B * A⁻¹ * Bᵀ`) and `posSemidef_fromBlocks_iff_of_isUnit₁₁'` (for `fromBlocks A B Bᵀ C`
  with Schur complement `C - Bᵀ * A⁻¹ * B`), needing only `IsUnit A`, specialized to
  `posSemidef_sdpLiftMatrix_iff`.
- Section 2.1, Proposition 1 proof rank-1 step:
  `eq_vecMulVec_diag_of_posSemidef_of_isBinaryMatrix_of_rank_le_one`,
  `exists_isBinaryVec_of_posSemidef_of_isBinaryMatrix_of_rank_le_one`, and
  `rank_vecMulVec_self_eq_one_of_ne_zero`.
- Section 2.2, diagonal observation and ROAD construction:
  `apply_eq_zero_of_diag_eq_zero_of_posSemidef_sdpLiftMatrix`,
  `apply_eq_diag_of_diag_eq_one_of_posSemidef_sdpLiftMatrix`, and `roadMatrix`.
- Appendix A, Theorem 1:
  `rank_eq_one_of_isBinaryMatrix_of_posSemidef_sdpLiftMatrix`,
  `counterexample_rank_one_not_isBinaryMatrix`, and `rank_sdpLiftMatrix_eq_one_iff_isBinaryMatrix`.
- Appendix B, conic and PSD feasibility of the ROAD matrix:
  `posSemidef_sdpLiftMatrix_roadMatrix` and `posSemidef_roadMatrix`.

## Formalization Notes

- **Appendix A, Theorem 1**
  (`thm: avec la matrice par bloc, equivalence entre X est de rang 1 et X est en 0,1`):
  As stated, the theorem claims that for nonzero symmetric $X$ with
  $Y = \begin{pmatrix} 1 & \mathrm{diag}(X)^\top \\ \mathrm{diag}(X) & X \end{pmatrix} \succeq 0$,
  one has $\mathrm{rank}(X) = 1 \iff X \in \{0, 1\}^{n \times n}$. While `⇐` holds (and yields
  $X = \mathrm{diag}(X)\mathrm{diag}(X)^\top$ directly without assuming $\{0,1\}$ PSD matrices have
  $\{0,1\}$ eigenvalues, which fails e.g. for the $2 \times 2$ all-ones matrix whose nonzero
  eigenvalue is $2$), the literal `⇒` implication does not hold for $n \ge 1$: taking
  $X = \frac{1}{2} e_0 e_0^\top$ gives $X \neq 0$, $X$ symmetric, $Y \succeq 0$, and
  $\mathrm{rank}(X) = 1$, while $X_{00} = \frac{1}{2} \notin \{0, 1\}$
  (`counterexample_rank_one_not_isBinaryMatrix`). Replacing $\mathrm{rank}(X) = 1$ by
  $\mathrm{rank}(Y) = 1$ recovers the sharp characterization of De Meijer and Sotirov (2024,
  Theorem 3) (`rank_sdpLiftMatrix_eq_one_iff_isBinaryMatrix`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2504_17543

open PaperLib

/-! ### Lifted `(1 + |ι|) × (1 + |ι|)` conic block matrix -/

section SdpLiftMatrix

variable {ι : Type*}

/-- The `(1 + |ι|) × (1 + |ι|)` conic lifting block matrix
`[[1, diag(X)ᵀ], [diag(X), X]]` associated to a square matrix `X : Matrix ι ι ℝ`. -/
def sdpLiftMatrix (X : Matrix ι ι ℝ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  Matrix.fromBlocks 1 (Matrix.replicateRow Unit (Matrix.diag X))
    (Matrix.replicateCol Unit (Matrix.diag X)) X

lemma sdpLiftMatrix_def (X : Matrix ι ι ℝ) :
    sdpLiftMatrix X = Matrix.fromBlocks 1 (Matrix.replicateRow Unit (Matrix.diag X))
      (Matrix.replicateCol Unit (Matrix.diag X)) X := rfl

@[simp, grind =]
lemma sdpLiftMatrix_inl_inl (X : Matrix ι ι ℝ) (u v : Unit) :
    sdpLiftMatrix X (Sum.inl u) (Sum.inl v) = 1 := by
  simp [sdpLiftMatrix]

@[simp, grind =]
lemma sdpLiftMatrix_inl_inr (X : Matrix ι ι ℝ) (u : Unit) (j : ι) :
    sdpLiftMatrix X (Sum.inl u) (Sum.inr j) = X j j := by
  simp [sdpLiftMatrix]

@[simp, grind =]
lemma sdpLiftMatrix_inr_inl (X : Matrix ι ι ℝ) (i : ι) (u : Unit) :
    sdpLiftMatrix X (Sum.inr i) (Sum.inl u) = X i i := by
  simp [sdpLiftMatrix]

@[simp, grind =]
lemma sdpLiftMatrix_inr_inr (X : Matrix ι ι ℝ) (i j : ι) :
    sdpLiftMatrix X (Sum.inr i) (Sum.inr j) = X i j := rfl

@[simp]
lemma isSymm_sdpLiftMatrix_iff (X : Matrix ι ι ℝ) :
    (sdpLiftMatrix X).IsSymm ↔ X.IsSymm := by
  rw [sdpLiftMatrix_def, Matrix.isSymm_fromBlocks_iff]
  simp [Matrix.isSymm_one]

/-- Lifting the outer product `vecMulVec x x` of a binary vector `x` equals the outer product of
the extended vector `Sum.elim (fun _ ↦ 1) x`. -/
theorem sdpLiftMatrix_vecMulVec_of_isBinaryVec {x : ι → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    sdpLiftMatrix (Matrix.vecMulVec x x) =
      Matrix.vecMulVec (Sum.elim (fun _ ↦ 1) x) (Sum.elim (fun _ ↦ 1) x) := by
  ext (u | i) (v | j) <;>
    simp [sdpLiftMatrix, Matrix.vecMulVec_apply, ← sq, hx.sq_eq]

/-- For every binary vector `x`, the lifted block matrix of `vecMulVec x x` is positive
semidefinite. -/
theorem posSemidef_sdpLiftMatrix_vecMulVec_of_isBinaryVec [Finite ι] {x : ι → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    (sdpLiftMatrix (Matrix.vecMulVec x x)).PosSemidef := by
  rw [sdpLiftMatrix_vecMulVec_of_isBinaryVec hx]
  exact Matrix.posSemidef_vecMulVec_self_star (Sum.elim (fun _ ↦ (1 : ℝ)) x)

end SdpLiftMatrix

/-! ### Schur complement lemma and lifted conic entry bounds -/

section SchurComplement

/-- Symmetric Schur complement criterion around an invertible top-left block `A`, using top-right
block `Bᵀ` and bottom-left block `B` so the Schur complement is `C - B * A⁻¹ * Bᵀ`.
Symmetry of `A` and `C` follows automatically from positive semidefiniteness on both sides. -/
theorem posSemidef_fromBlocks_iff_of_isUnit₁₁ {m n : Type*} [Fintype m] [DecidableEq m]
    [Finite n] {A : Matrix m m ℝ} {B : Matrix n m ℝ} {C : Matrix n n ℝ} (hA : IsUnit A) :
    (Matrix.fromBlocks A Bᵀ B C).PosSemidef ↔
      A.PosSemidef ∧ (C - B * A⁻¹ * Bᵀ).PosSemidef := by
  have : Fintype n := Fintype.ofFinite n
  constructor
  · intro h
    have hA_psd : A.PosSemidef := by simpa using h.toBlocks₁₁
    have hA_pd : A.PosDef := hA_psd.posDef_iff_isUnit.mpr hA
    have : Invertible A := hA.invertible
    have h_blk : (Matrix.fromBlocks A Bᵀ (Bᵀ)ᴴ C).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hS : (C - (Bᵀ)ᴴ * A⁻¹ * Bᵀ).PosSemidef :=
      (Matrix.PosDef.fromBlocks₁₁ Bᵀ C hA_pd).mp h_blk
    refine ⟨hA_psd, ?_⟩
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS
  · rintro ⟨hA_psd, hS⟩
    have hA_pd : A.PosDef := hA_psd.posDef_iff_isUnit.mpr hA
    have : Invertible A := hA.invertible
    have hS' : (C - (Bᵀ)ᴴ * A⁻¹ * Bᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS
    have h_blk : (Matrix.fromBlocks A Bᵀ (Bᵀ)ᴴ C).PosSemidef :=
      (Matrix.PosDef.fromBlocks₁₁ Bᵀ C hA_pd).mpr hS'
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h_blk

/-- Symmetric Schur complement criterion around an invertible top-left block `A`, using top-right
block `B` and bottom-left block `Bᵀ` so the Schur complement is `C - Bᵀ * A⁻¹ * B`. -/
theorem posSemidef_fromBlocks_iff_of_isUnit₁₁' {m n : Type*} [Fintype m] [DecidableEq m]
    [Finite n] {A : Matrix m m ℝ} {B : Matrix m n ℝ} {C : Matrix n n ℝ} (hA : IsUnit A) :
    (Matrix.fromBlocks A B Bᵀ C).PosSemidef ↔
      A.PosSemidef ∧ (C - Bᵀ * A⁻¹ * B).PosSemidef := by
  simpa using posSemidef_fromBlocks_iff_of_isUnit₁₁ (B := Bᵀ) (C := C) hA

/-- Specialization of the Schur complement lemma to the lifted conic block matrix:
`sdpLiftMatrix X ≽ 0` iff `X - vecMulVec (diag X) (diag X) ≽ 0`. -/
theorem posSemidef_sdpLiftMatrix_iff {ι : Type*} [Finite ι] (X : Matrix ι ι ℝ) :
    (sdpLiftMatrix X).PosSemidef ↔
      (X - Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X)).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  have hB : (Matrix.replicateCol Unit (Matrix.diag X))ᵀ =
      Matrix.replicateRow Unit (Matrix.diag X) := by
    ext u i; rfl
  have hmul :
      Matrix.replicateCol Unit (Matrix.diag X) * (1 : Matrix Unit Unit ℝ)⁻¹ *
          (Matrix.replicateCol Unit (Matrix.diag X))ᵀ =
        Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) := by
    have hinv : (1 : Matrix Unit Unit ℝ)⁻¹ = 1 := by simp
    rw [hinv, Matrix.mul_one, hB, ← Matrix.vecMulVec_eq Unit]
  rw [sdpLiftMatrix_def, ← hB,
    posSemidef_fromBlocks_iff_of_isUnit₁₁ (A := (1 : Matrix Unit Unit ℝ)) isUnit_one, hmul]
  exact and_iff_right Matrix.PosSemidef.one

/-- If `sdpLiftMatrix X` is positive semidefinite, then `X` itself is positive semidefinite. -/
theorem posSemidef_of_posSemidef_sdpLiftMatrix {ι : Type*} {X : Matrix ι ι ℝ}
    (hY : (sdpLiftMatrix X).PosSemidef) : X.PosSemidef := by
  simpa [sdpLiftMatrix_def] using hY.toBlocks₂₂

/-- If `sdpLiftMatrix X` is positive semidefinite, then `X` is symmetric. -/
theorem isSymm_of_posSemidef_sdpLiftMatrix {ι : Type*} {X : Matrix ι ι ℝ}
    (hY : (sdpLiftMatrix X).PosSemidef) : X.IsSymm :=
  (posSemidef_of_posSemidef_sdpLiftMatrix hY).isHermitian.isSymm

/-- For any positive semidefinite matrix `M : Matrix ι ι ℝ` and indices `i j`,
`(M i j)^2 ≤ M i i * M j j`. -/
theorem apply_sq_le_diag_mul_diag_of_posSemidef {ι : Type*} [Finite ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (i j : ι) : M i j ^ 2 ≤ M i i * M j j := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hsymm : M j i = M i j := hM.isHermitian.isSymm.apply i j
  have hdiag_i : 0 ≤ M i i := hM.diag_nonneg
  by_cases hi : M i i = 0
  · by_cases hij : i = j
    · subst hij; simp [hi]
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * M i j * t + M j j := by
        intro t
        let x : ι → ℝ := fun k ↦ (if k = i then t else 0) + if k = j then 1 else 0
        have hx := hM.dotProduct_mulVec_nonneg x
        have hcalc : star x ⬝ᵥ M *ᵥ x = 2 * M i j * t + M j j := by
          have hmul (k : ι) : (M *ᵥ x) k = t * M k i + M k j := by
            simp only [Matrix.mulVec, dotProduct, x, mul_add, Finset.sum_add_distrib,
              mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
          simp only [dotProduct, star_trivial, hmul, x, add_mul, Finset.sum_add_distrib,
            ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            hi, hsymm]
          ring
        linarith
      have hij0 : M i j = 0 := by
        by_contra hne
        have hlt := hlin (-(M j j + 1) / (2 * M i j))
        have h2ne : (2 * M i j) ≠ 0 := mul_ne_zero two_ne_zero hne
        have : 2 * M i j * (-(M j j + 1) / (2 * M i j)) + M j j = -1 := by
          field_simp [h2ne]
          ring
        linarith
      simp [hij0, hi]
  · have hi_pos : 0 < M i i := lt_of_le_of_ne hdiag_i (Ne.symm hi)
    by_cases hij : i = j
    · subst hij; simp [sq]
    · let x : ι → ℝ := fun k ↦ (if k = i then M i j else 0) - if k = j then M i i else 0
      have hx := hM.dotProduct_mulVec_nonneg x
      have hcalc : star x ⬝ᵥ M *ᵥ x = M i i * (M i i * M j j - M i j ^ 2) := by
        have hmul (k : ι) : (M *ᵥ x) k = M k i * M i j - M k j * M i i := by
          simp only [Matrix.mulVec, dotProduct, x, mul_sub, Finset.sum_sub_distrib,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp only [dotProduct, star_trivial, hmul, x, sub_mul, Finset.sum_sub_distrib,
          ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsymm]
        ring
      rw [hcalc] at hx
      have hnonneg : 0 ≤ M i i * M j j - M i j ^ 2 := nonneg_of_mul_nonneg_right hx hi_pos
      linarith

/-- If `sdpLiftMatrix X ≽ 0`, then `X i i ^ 2 ≤ X i i` for every index `i`. -/
theorem diag_sq_le_diag_of_posSemidef_sdpLiftMatrix {ι : Type*} [Finite ι] {X : Matrix ι ι ℝ}
    (hY : (sdpLiftMatrix X).PosSemidef) (i : ι) : X i i ^ 2 ≤ X i i := by
  have hS := (posSemidef_sdpLiftMatrix_iff X).mp hY
  have hdiag := hS.diag_nonneg (i := i)
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.diag_apply, ← sq] at hdiag
  linarith

/-- If `sdpLiftMatrix X ≽ 0`, then `Matrix.diag X` lies in the unit box `[0, 1]^ι`. -/
theorem isUnitBoxVec_diag_of_posSemidef_sdpLiftMatrix {ι : Type*} [Finite ι] {X : Matrix ι ι ℝ}
    (hY : (sdpLiftMatrix X).PosSemidef) : UnitCommitment.IsUnitBoxVec (Matrix.diag X) := by
  intro i
  have h0 : 0 ≤ X i i := (posSemidef_of_posSemidef_sdpLiftMatrix hY).diag_nonneg
  have hsq : X i i ^ 2 ≤ X i i := diag_sq_le_diag_of_posSemidef_sdpLiftMatrix hY i
  have h1 : X i i ≤ 1 := by nlinarith
  exact ⟨h0, h1⟩

/-- If `sdpLiftMatrix X ≽ 0`, every entry satisfies `|X i j| ≤ 1`. -/
theorem abs_apply_le_one_of_posSemidef_sdpLiftMatrix {ι : Type*} [Finite ι] {X : Matrix ι ι ℝ}
    (hY : (sdpLiftMatrix X).PosSemidef) (i j : ι) : |X i j| ≤ 1 := by
  have hX := posSemidef_of_posSemidef_sdpLiftMatrix hY
  have hbox := isUnitBoxVec_diag_of_posSemidef_sdpLiftMatrix hY
  have hsq := apply_sq_le_diag_mul_diag_of_posSemidef hX i j
  have hprod : X i i * X j j ≤ 1 := by
    have hi0 : 0 ≤ X i i := (hbox i).1
    have hi1 : X i i ≤ 1 := (hbox i).2
    have hj0 : 0 ≤ X j j := (hbox j).1
    have hj1 : X j j ≤ 1 := (hbox j).2
    nlinarith
  have hsq_le : X i j ^ 2 ≤ 1 := hsq.trans hprod
  rw [abs_le]
  constructor <;> nlinarith

/-- If `sdpLiftMatrix X ≽ 0` and `X i i = 0`, then row `i` and column `i` of `X` vanish. -/
theorem apply_eq_zero_of_diag_eq_zero_of_posSemidef_sdpLiftMatrix {ι : Type*} [Finite ι]
    {X : Matrix ι ι ℝ} (hY : (sdpLiftMatrix X).PosSemidef) {i : ι} (hi : X i i = 0) (j : ι) :
    X i j = 0 ∧ X j i = 0 := by
  have hX := posSemidef_of_posSemidef_sdpLiftMatrix hY
  have hsq := apply_sq_le_diag_mul_diag_of_posSemidef hX i j
  rw [hi, zero_mul] at hsq
  have hij : X i j = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact ⟨hij, (hX.isHermitian.isSymm.apply i j).trans hij⟩

/-- Observation from Section 2.2: if `sdpLiftMatrix X ≽ 0` and `X i i = 1`, then `X i j = X j j`
and `X j i = X j j` for every `j`. -/
theorem apply_eq_diag_of_diag_eq_one_of_posSemidef_sdpLiftMatrix {ι : Type*} [Finite ι]
    {X : Matrix ι ι ℝ} (hY : (sdpLiftMatrix X).PosSemidef) {i : ι} (hi : X i i = 1) (j : ι) :
    X i j = X j j ∧ X j i = X j j := by
  have hS := (posSemidef_sdpLiftMatrix_iff X).mp hY
  have hsq := apply_sq_le_diag_mul_diag_of_posSemidef hS i j
  have hSii : (X - Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X)) i i = 0 := by
    simp [Matrix.vecMulVec_apply, hi]
  rw [hSii, zero_mul] at hsq
  have hSij : (X - Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X)) i j = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.diag_apply, hi, one_mul,
    sub_eq_zero] at hSij
  have hsymm := isSymm_of_posSemidef_sdpLiftMatrix hY
  exact ⟨hSij, (hsymm.apply i j).trans hSij⟩

end SchurComplement

/-! ### Rank-1 binary decompositions and Appendix A Theorem 1 -/

section RankOneBinary

variable {ι : Type*}

/-- If `sdpLiftMatrix X ≽ 0` and `Matrix.diag X` is binary, then the Schur complement
`X - vecMulVec (diag X) (diag X)` has zero trace and hence vanishes, giving
`X = vecMulVec (diag X) (diag X)` and `UnitCommitment.IsBinaryMatrix X`. -/
theorem eq_vecMulVec_diag_of_posSemidef_sdpLiftMatrix_of_isBinaryVec_diag [Finite ι]
    {X : Matrix ι ι ℝ} (hY : (sdpLiftMatrix X).PosSemidef)
    (hdiag : UnitCommitment.IsBinaryVec (Matrix.diag X)) :
    X = Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) ∧
      UnitCommitment.IsBinaryMatrix X := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hS := (posSemidef_sdpLiftMatrix_iff X).mp hY
  have htr : (X - Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X)).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, ← sq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsq := hdiag.sq_eq i
    simp only [Matrix.diag_apply] at hsq
    linarith
  have hzero : X - Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) = 0 :=
    hS.trace_eq_zero_iff.mp htr
  have hXeq : X = Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) := sub_eq_zero.mp hzero
  refine ⟨hXeq, fun i j ↦ ?_⟩
  rw [hXeq, Matrix.vecMulVec_apply]
  rcases hdiag i with hi | hi <;> rcases hdiag j with hj | hj
  · left; simp [Matrix.diag_apply] at hi; simp [hi]
  · left; simp [Matrix.diag_apply] at hi; simp [hi]
  · left; simp [Matrix.diag_apply] at hj; simp [hj]
  · right; simp [Matrix.diag_apply] at hi hj; simp [hi, hj]

/-- For a nonzero vector `x : ι → ℝ`, the rank-one outer product `Matrix.vecMulVec x x` has rank
equal to `1`. -/
theorem rank_vecMulVec_self_eq_one_of_ne_zero [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    (Matrix.vecMulVec x x).rank = 1 := by
  classical
  refine le_antisymm (Matrix.rank_vecMulVec_le x x) ?_
  rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero]
  intro hrank
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hrank
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have hcol : (Matrix.vecMulVec x x) *ᵥ Pi.single j 1 = 0 := by
    have := LinearMap.congr_fun hrank (Pi.single j 1)
    simpa using this
  have hrow : (Matrix.vecMulVec x x) j j = 0 := by
    have h1 := congrFun hcol j
    simpa [Matrix.mulVec_single, Matrix.vecMulVec_apply] using h1
  rw [Matrix.vecMulVec_apply] at hrow
  exact hj (mul_self_eq_zero.mp hrow)

/-- **Appendix A, Theorem 1 (`⇐` direction)**: if `X ≠ 0`, `sdpLiftMatrix X ≽ 0`, and `X` is
a binary matrix, then `X = vecMulVec (diag X) (diag X)` and `X.rank = 1`. This holds directly
via vanishing trace of the Schur complement `X - vecMulVec (diag X) (diag X)`. -/
theorem rank_eq_one_of_isBinaryMatrix_of_posSemidef_sdpLiftMatrix [Fintype ι]
    {X : Matrix ι ι ℝ} (hX0 : X ≠ 0) (hY : (sdpLiftMatrix X).PosSemidef)
    (hBin : UnitCommitment.IsBinaryMatrix X) :
    X.rank = 1 ∧ X = Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) := by
  have hdiag : UnitCommitment.IsBinaryVec (Matrix.diag X) := fun i ↦ hBin i i
  obtain ⟨hXeq, _⟩ := eq_vecMulVec_diag_of_posSemidef_sdpLiftMatrix_of_isBinaryVec_diag hY hdiag
  have hdiag_ne : Matrix.diag X ≠ 0 := by
    intro h0
    apply hX0
    rw [hXeq, h0, Matrix.zero_vecMulVec]
  exact ⟨hXeq ▸ rank_vecMulVec_self_eq_one_of_ne_zero hdiag_ne, hXeq⟩

/-- **Counterexample to the literal `(⇒)` direction of Appendix A, Theorem 1**: for every
`n : ℕ`, on `Fin (n + 1)` the matrix `X = (1 / 2) • vecMulVec (Pi.single 0 1) (Pi.single 0 1)`
satisfies `X ≠ 0`, `X.IsSymm`, `(sdpLiftMatrix X).PosSemidef`, and `X.rank = 1`, yet `X` is
not a `{0, 1}`-matrix. -/
theorem counterexample_rank_one_not_isBinaryMatrix (n : ℕ) :
    let X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      (1 / 2 : ℝ) • Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1)
    X ≠ 0 ∧ X.IsSymm ∧ (sdpLiftMatrix X).PosSemidef ∧ X.rank = 1 ∧
      ¬ UnitCommitment.IsBinaryMatrix X := by
  let u : Fin (n + 1) → ℝ := Pi.single 0 1
  let X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (1 / 2 : ℝ) • Matrix.vecMulVec u u
  have hX0 : X ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [X, u, Matrix.vecMulVec_apply] at h00
  have hSymm : X.IsSymm := by
    ext i j
    simp [X, Matrix.vecMulVec_apply, mul_comm]
  have hdiag : Matrix.diag X = (1 / 2 : ℝ) • u := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp [X, u, Matrix.vecMulVec_apply]
    · simp [X, u, Matrix.vecMulVec_apply, Pi.single_eq_of_ne hi]
  have hS : (X - Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X)).PosSemidef := by
    have hS_eq :
        X - Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) =
          Matrix.vecMulVec ((1 / 2 : ℝ) • u) ((1 / 2 : ℝ) • u) := by
      rw [hdiag]
      ext i j
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp [X, u, Matrix.vecMulVec_apply, hi, hj]; norm_num
    rw [hS_eq]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hY : (sdpLiftMatrix X).PosSemidef := (posSemidef_sdpLiftMatrix_iff X).mpr hS
  have hX_vec : X = Matrix.vecMulVec ((1 / √2 : ℝ) • u) ((1 / √2 : ℝ) • u) := by
    ext i j
    simp only [X, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have h2 : (1 / √2 : ℝ) * (1 / √2 : ℝ) = 1 / 2 := by
      calc
        (1 / √2 : ℝ) * (1 / √2 : ℝ) = 1 / (√2 * √2) := by ring
        _ = 1 / 2 := by rw [hsq]
    calc
      (1 / 2 : ℝ) * (u i * u j) = ((1 / √2 : ℝ) * (1 / √2 : ℝ)) * (u i * u j) := by rw [h2]
      _ = (1 / √2 : ℝ) * u i * ((1 / √2 : ℝ) * u j) := by ring
  have hu_ne : (1 / √2 : ℝ) • u ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [u] at h0
  have hrank : X.rank = 1 := hX_vec ▸ rank_vecMulVec_self_eq_one_of_ne_zero hu_ne
  have hnot : ¬ UnitCommitment.IsBinaryMatrix X := by
    intro hbin
    rcases hbin 0 0 with h0 | h1
    · simp [X, u, Matrix.vecMulVec_apply] at h0
    · simp [X, u, Matrix.vecMulVec_apply] at h1
  exact ⟨hX0, hSymm, hY, hrank, hnot⟩

/-- Concrete `2 × 2` counterexample showing that the literal `(⇒)` direction of Appendix A,
Theorem 1 fails already for `n = 2`. -/
theorem counterexample_rank_one_not_isBinaryMatrix_fin2 :
    let X : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / 2 : ℝ) • Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1)
    X ≠ 0 ∧ X.IsSymm ∧ (sdpLiftMatrix X).PosSemidef ∧ X.rank = 1 ∧
      ¬ UnitCommitment.IsBinaryMatrix X :=
  counterexample_rank_one_not_isBinaryMatrix 1

/-- If `(sdpLiftMatrix X).rank = 1`, then `X = vecMulVec (diag X) (diag X)` and `Matrix.diag X`
is binary (no PSD or symmetry assumption needed beyond the block structure of `sdpLiftMatrix`). -/
theorem eq_vecMulVec_diag_of_rank_sdpLiftMatrix_eq_one_raw [Fintype ι] {X : Matrix ι ι ℝ}
    (hrank : (sdpLiftMatrix X).rank = 1) :
    X = Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) ∧
      UnitCommitment.IsBinaryVec (Matrix.diag X) := by
  classical
  have hdim : Module.finrank ℝ (LinearMap.range (sdpLiftMatrix X).mulVecLin) = 1 := by
    simpa [Matrix.rank] using hrank
  rw [finrank_eq_one_iff'] at hdim
  obtain ⟨v₀, _, hv₀_span⟩ := hdim
  let c₀ : Unit ⊕ ι → ℝ := (sdpLiftMatrix X) *ᵥ Pi.single (Sum.inl ()) 1
  have hc₀_mem : c₀ ∈ LinearMap.range (sdpLiftMatrix X).mulVecLin :=
    ⟨Pi.single (Sum.inl ()) 1, rfl⟩
  have hc₀_inl : c₀ (Sum.inl ()) = 1 := by
    simp [c₀]
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ by
    have h1 := congrFun h (Sum.inl ())
    rw [hc₀_inl, Pi.zero_apply] at h1
    exact one_ne_zero h1
  obtain ⟨r₀, hr₀⟩ := hv₀_span ⟨c₀, hc₀_mem⟩
  have hr₀_ne : r₀ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hr₀
    exact hc₀_ne (congrArg Subtype.val hr₀).symm
  have hcol (j : ι) :
      (sdpLiftMatrix X) *ᵥ Pi.single (Sum.inr j) 1 = X j j • c₀ := by
    have hj_mem :
        (sdpLiftMatrix X) *ᵥ Pi.single (Sum.inr j) 1 ∈
          LinearMap.range (sdpLiftMatrix X).mulVecLin :=
      ⟨Pi.single (Sum.inr j) 1, rfl⟩
    obtain ⟨rj, hrj⟩ := hv₀_span ⟨_, hj_mem⟩
    have hv₀_eq : (v₀ : Unit ⊕ ι → ℝ) = r₀⁻¹ • c₀ := by
      have := congrArg
        (fun z : LinearMap.range (sdpLiftMatrix X).mulVecLin ↦ r₀⁻¹ • (z : Unit ⊕ ι → ℝ)) hr₀
      simpa [smul_smul, inv_mul_cancel₀ hr₀_ne] using this
    have hcomb :
        (sdpLiftMatrix X) *ᵥ Pi.single (Sum.inr j) 1 = (rj * r₀⁻¹) • c₀ := by
      have := congrArg Subtype.val hrj
      rw [SetLike.val_smul, hv₀_eq, smul_smul] at this
      exact this.symm
    have hcoeff : rj * r₀⁻¹ = X j j := by
      have h_inl := congrFun hcomb (Sum.inl ())
      simpa [hc₀_inl] using h_inl.symm
    rwa [hcoeff] at hcomb
  have hXeq : X = Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) := by
    ext i j
    have h_inr := congrFun (hcol j) (Sum.inr i)
    have hcol_ij : ((sdpLiftMatrix X) *ᵥ Pi.single (Sum.inr j) 1) (Sum.inr i) = X i j := by
      simp
    have hc₀_i : c₀ (Sum.inr i) = X i i := by
      simp [c₀]
    rw [hcol_ij, Pi.smul_apply, hc₀_i, smul_eq_mul, mul_comm] at h_inr
    exact h_inr
  have hbin : UnitCommitment.IsBinaryVec (Matrix.diag X) := by
    rw [UnitCommitment.isBinaryVec_iff_sq_eq]
    intro i
    have hdiag := congrFun (congrFun hXeq i) i
    simpa [Matrix.vecMulVec_apply, ← sq] using hdiag.symm
  exact ⟨hXeq, hbin⟩

/-- If `sdpLiftMatrix X ≽ 0` and `(sdpLiftMatrix X).rank = 1`, then
`X = vecMulVec (diag X) (diag X)` and `Matrix.diag X` is binary. -/
theorem eq_vecMulVec_diag_of_rank_sdpLiftMatrix_eq_one [Fintype ι] {X : Matrix ι ι ℝ}
    (hY : (sdpLiftMatrix X).PosSemidef) (hrank : (sdpLiftMatrix X).rank = 1) :
    X = Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) ∧
      UnitCommitment.IsBinaryVec (Matrix.diag X) := by
  have hraw := eq_vecMulVec_diag_of_rank_sdpLiftMatrix_eq_one_raw hrank
  exact ⟨hraw.1,
    (eq_vecMulVec_diag_of_posSemidef_sdpLiftMatrix_of_isBinaryVec_diag hY hraw.2).1 ▸ hraw.2⟩

/-- **Sharp repaired Appendix A, Theorem 1 (De Meijer–Sotirov 2024, Theorem 3)**:
when `sdpLiftMatrix X ≽ 0`, the lifted matrix has rank `1` if and only if `X` is a binary
`{0, 1}`-matrix. -/
theorem rank_sdpLiftMatrix_eq_one_iff_isBinaryMatrix [Fintype ι] {X : Matrix ι ι ℝ}
    (hY : (sdpLiftMatrix X).PosSemidef) :
    (sdpLiftMatrix X).rank = 1 ↔ UnitCommitment.IsBinaryMatrix X := by
  constructor
  · intro hrank
    obtain ⟨_, hdiag⟩ := eq_vecMulVec_diag_of_rank_sdpLiftMatrix_eq_one hY hrank
    exact (eq_vecMulVec_diag_of_posSemidef_sdpLiftMatrix_of_isBinaryVec_diag hY hdiag).2
  · intro hBin
    have hdiag : UnitCommitment.IsBinaryVec (Matrix.diag X) := fun i ↦ hBin i i
    obtain ⟨hXeq, _⟩ := eq_vecMulVec_diag_of_posSemidef_sdpLiftMatrix_of_isBinaryVec_diag hY hdiag
    have hLift :
        sdpLiftMatrix X =
          Matrix.vecMulVec (Sum.elim (fun _ ↦ 1) (Matrix.diag X))
            (Sum.elim (fun _ ↦ 1) (Matrix.diag X)) := by
      have hLift' := sdpLiftMatrix_vecMulVec_of_isBinaryVec hdiag
      simpa [← hXeq] using hLift'
    have hv_ne : Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (Matrix.diag X) ≠ 0 := by
      intro h0
      have h1 := congrFun h0 (Sum.inl ())
      simp at h1
    rw [hLift]
    exact rank_vecMulVec_self_eq_one_of_ne_zero hv_ne

/-- Nonzero version of the sharp repaired Appendix A, Theorem 1: when `X ≠ 0` and
`sdpLiftMatrix X ≽ 0`, `(sdpLiftMatrix X).rank = 1` iff `X` is binary and `X.rank = 1`. -/
theorem rank_sdpLiftMatrix_eq_one_iff_isBinaryMatrix_and_rank_eq_one [Fintype ι]
    {X : Matrix ι ι ℝ} (hX0 : X ≠ 0) (hY : (sdpLiftMatrix X).PosSemidef) :
    (sdpLiftMatrix X).rank = 1 ↔ UnitCommitment.IsBinaryMatrix X ∧ X.rank = 1 := by
  constructor
  · intro hrank
    have hbin := (rank_sdpLiftMatrix_eq_one_iff_isBinaryMatrix hY).mp hrank
    exact ⟨hbin, (rank_eq_one_of_isBinaryMatrix_of_posSemidef_sdpLiftMatrix hX0 hY hbin).1⟩
  · rintro ⟨hbin, _⟩
    exact (rank_sdpLiftMatrix_eq_one_iff_isBinaryMatrix hY).mpr hbin

/-- Rank-1 binary PSD decomposition (covering `X.rank ≤ 1`, including both `X = 0` and
`X.rank = 1`): if `X ≽ 0`, `X ∈ {0, 1}^{ι × ι}`, and `X.rank ≤ 1`, then
`X = vecMulVec (diag X) (diag X)` and `diag X` is binary. -/
theorem eq_vecMulVec_diag_of_posSemidef_of_isBinaryMatrix_of_rank_le_one [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (hBin : UnitCommitment.IsBinaryMatrix X)
    (hrank : X.rank ≤ 1) :
    X = Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) ∧
      UnitCommitment.IsBinaryVec (Matrix.diag X) := by
  classical
  by_cases hzero : X = 0
  · subst hzero
    refine ⟨?_, UnitCommitment.isBinaryVec_zero⟩
    ext i j
    simp [Matrix.vecMulVec_apply]
  · have hdiag_ne : Matrix.diag X ≠ 0 := by
      intro h0
      apply hzero
      ext i j
      have hsq := apply_sq_le_diag_mul_diag_of_posSemidef hX i j
      have hii : X i i = 0 := congrFun h0 i
      rw [hii, zero_mul] at hsq
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.mp hdiag_ne
    have hi₀_one : X i₀ i₀ = 1 := by
      rcases hBin i₀ i₀ with h0 | h1
      · exact absurd h0 hi₀_ne
      · exact h1
    have hrank_pos : 0 < X.rank := by
      rw [Matrix.rank, Module.finrank_pos_iff_exists_ne_zero]
      refine ⟨⟨X *ᵥ Pi.single i₀ 1, ⟨Pi.single i₀ 1, rfl⟩⟩, ?_⟩
      intro h0
      have hval : (X *ᵥ Pi.single i₀ 1) i₀ = 0 := congrFun (congrArg Subtype.val h0) i₀
      have hmul : (X *ᵥ Pi.single i₀ 1) i₀ = X i₀ i₀ := by simp
      rw [hmul, hi₀_one] at hval
      exact one_ne_zero hval
    have hrank_eq : X.rank = 1 := le_antisymm hrank hrank_pos
    have hdim : Module.finrank ℝ (LinearMap.range X.mulVecLin) = 1 := by
      simpa [Matrix.rank] using hrank_eq
    rw [finrank_eq_one_iff'] at hdim
    obtain ⟨v₀, _, hv₀_span⟩ := hdim
    let c₀ : ι → ℝ := X *ᵥ Pi.single i₀ 1
    have hc₀_i₀ : c₀ i₀ = 1 := by
      simp [c₀, hi₀_one]
    have hc₀_ne : c₀ ≠ 0 := fun h ↦ by
      have := congrFun h i₀
      rw [hc₀_i₀, Pi.zero_apply] at this
      exact one_ne_zero this
    obtain ⟨r₀, hr₀⟩ := hv₀_span ⟨c₀, ⟨Pi.single i₀ 1, rfl⟩⟩
    have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hr₀
      exact hc₀_ne (congrArg Subtype.val hr₀).symm
    have hcol (j : ι) : X *ᵥ Pi.single j 1 = X i₀ j • c₀ := by
      obtain ⟨rj, hrj⟩ := hv₀_span ⟨X *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩
      have hv₀_eq : (v₀ : ι → ℝ) = r₀⁻¹ • c₀ := by
        have := congrArg (fun z : LinearMap.range X.mulVecLin ↦ r₀⁻¹ • (z : ι → ℝ)) hr₀
        simpa [smul_smul, inv_mul_cancel₀ hr₀_ne] using this
      have hcomb : X *ᵥ Pi.single j 1 = (rj * r₀⁻¹) • c₀ := by
        have := congrArg Subtype.val hrj
        rw [SetLike.val_smul, hv₀_eq, smul_smul] at this
        exact this.symm
      have hcoeff : rj * r₀⁻¹ = X i₀ j := by
        have := congrFun hcomb i₀
        simpa [hc₀_i₀] using this.symm
      rwa [hcoeff] at hcomb
    have hX_outer : X = Matrix.vecMulVec (fun i ↦ X i₀ i) (fun j ↦ X i₀ j) := by
      ext i j
      have hi := congrFun (hcol j) i
      have hij : (X *ᵥ Pi.single j 1) i = X i j := by simp
      have hci : c₀ i = X i i₀ := by simp [c₀]
      have hsymm : X i i₀ = X i₀ i := hX.isHermitian.isSymm.apply i₀ i
      rw [hij, Pi.smul_apply, hci, hsymm, smul_eq_mul, mul_comm] at hi
      simpa [Matrix.vecMulVec_apply] using hi
    have hdiag_eq : Matrix.diag X = fun j ↦ X i₀ j := by
      ext j
      have hjj := congrFun (congrFun hX_outer j) j
      have hsq : X i₀ j ^ 2 = X i₀ j := by
        rcases hBin i₀ j with h0 | h1
        · rw [h0, sq, zero_mul]
        · rw [h1, one_pow]
      simpa [Matrix.diag_apply, Matrix.vecMulVec_apply, ← sq, hsq] using hjj
    rw [hdiag_eq]
    exact ⟨hX_outer, fun j ↦ hBin i₀ j⟩

/-- Existence form of the rank-1 binary PSD decomposition used in Proposition 1
(covering `X.rank ≤ 1`). -/
theorem exists_isBinaryVec_of_posSemidef_of_isBinaryMatrix_of_rank_le_one [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (hBin : UnitCommitment.IsBinaryMatrix X)
    (hrank : X.rank ≤ 1) :
    ∃ x : ι → ℝ, UnitCommitment.IsBinaryVec x ∧ X = Matrix.vecMulVec x x := by
  obtain ⟨hXeq, hdiag⟩ :=
    eq_vecMulVec_diag_of_posSemidef_of_isBinaryMatrix_of_rank_le_one hX hBin hrank
  exact ⟨Matrix.diag X, hdiag, hXeq⟩

/-- Equality form of the rank-1 binary PSD decomposition for `X.rank = 1`. -/
theorem eq_vecMulVec_diag_of_posSemidef_of_isBinaryMatrix_of_rank_eq_one [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (hBin : UnitCommitment.IsBinaryMatrix X)
    (hrank : X.rank = 1) :
    X = Matrix.vecMulVec (Matrix.diag X) (Matrix.diag X) ∧
      UnitCommitment.IsBinaryVec (Matrix.diag X) ∧ Matrix.diag X ≠ 0 := by
  obtain ⟨hXeq, hdiag⟩ :=
    eq_vecMulVec_diag_of_posSemidef_of_isBinaryMatrix_of_rank_le_one hX hBin hrank.le
  refine ⟨hXeq, hdiag, fun h0 ↦ ?_⟩
  have hX0 : X = 0 := by rw [hXeq, h0, Matrix.zero_vecMulVec]
  rw [hX0, Matrix.rank_zero] at hrank
  exact one_ne_zero hrank.symm

/-- Existence form of the rank-1 binary PSD decomposition when `X.rank = 1`, yielding a nonzero
binary vector `x`. -/
theorem exists_isBinaryVec_vecMulVec_of_posSemidef_of_rank_one [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (hBin : UnitCommitment.IsBinaryMatrix X)
    (hrank : X.rank = 1) :
    ∃ x : ι → ℝ, UnitCommitment.IsBinaryVec x ∧ x ≠ 0 ∧ X = Matrix.vecMulVec x x := by
  obtain ⟨hXeq, hdiag, hne⟩ :=
    eq_vecMulVec_diag_of_posSemidef_of_isBinaryMatrix_of_rank_eq_one hX hBin hrank
  exact ⟨Matrix.diag X, hdiag, hne, hXeq⟩

end RankOneBinary

/-! ### The ROAD matrix and its conic semidefiniteness (Section 2.2 & Appendix B) -/

section RoadMatrix

variable {ι : Type*}

/-- The Rank-One with Adjusted Diagonal (ROAD) matrix associated to a vector `x : ι → ℝ`,
defined by `x xᵀ + Diag(x - x²)`. -/
def roadMatrix [DecidableEq ι] (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.vecMulVec x x + Matrix.diagonal (fun i ↦ x i - x i ^ 2)

lemma roadMatrix_def [DecidableEq ι] (x : ι → ℝ) :
    roadMatrix x = Matrix.vecMulVec x x + Matrix.diagonal (fun i ↦ x i - x i ^ 2) := rfl

@[simp, grind =]
lemma roadMatrix_apply_self [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    roadMatrix x i i = x i := by
  simp [roadMatrix, Matrix.vecMulVec_apply, ← sq]

lemma roadMatrix_apply_of_ne [DecidableEq ι] (x : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    roadMatrix x i j = x i * x j := by
  simp [roadMatrix, Matrix.vecMulVec_apply, hij]

@[simp, grind =]
lemma diag_roadMatrix [DecidableEq ι] (x : ι → ℝ) : Matrix.diag (roadMatrix x) = x := by
  ext i
  simp

theorem isSymm_roadMatrix [DecidableEq ι] (x : ι → ℝ) : (roadMatrix x).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [roadMatrix_apply_of_ne, hij, Ne.symm hij, mul_comm]

/-- For every vector `x` in the unit box `[0, 1]^ι`, the lifted block matrix
`sdpLiftMatrix (roadMatrix x)` is positive semidefinite (Appendix B). -/
theorem posSemidef_sdpLiftMatrix_roadMatrix [Finite ι] [DecidableEq ι] {x : ι → ℝ}
    (hx : UnitCommitment.IsUnitBoxVec x) :
    (sdpLiftMatrix (roadMatrix x)).PosSemidef := by
  rw [posSemidef_sdpLiftMatrix_iff, diag_roadMatrix, roadMatrix_def, add_sub_cancel_left,
    Matrix.posSemidef_diagonal_iff]
  intro i
  have hi := hx i
  nlinarith [hi.1, hi.2]

/-- For every vector `x` in the unit box `[0, 1]^ι`, `roadMatrix x` is positive semidefinite. -/
theorem posSemidef_roadMatrix [Finite ι] [DecidableEq ι] {x : ι → ℝ}
    (hx : UnitCommitment.IsUnitBoxVec x) : (roadMatrix x).PosSemidef :=
  posSemidef_of_posSemidef_sdpLiftMatrix (posSemidef_sdpLiftMatrix_roadMatrix hx)

/-- On any binary vector `x ∈ {0, 1}^ι`, the diagonal correction vanishes and
`roadMatrix x = vecMulVec x x`. -/
theorem roadMatrix_eq_vecMulVec_of_isBinaryVec [DecidableEq ι] {x : ι → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) : roadMatrix x = Matrix.vecMulVec x x := by
  rw [roadMatrix_def]
  have hdiag : (fun i ↦ x i - x i ^ 2) = 0 := by
    ext i
    rw [Pi.zero_apply, hx.sq_eq i, sub_self]
  rw [hdiag, Matrix.diagonal_zero', add_zero]

end RoadMatrix

end Papers.arxiv_2504_17543
