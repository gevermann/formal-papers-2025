module

/- Source paper attribution (adapted work):
   Adapted from: Julio Guillen-Garcia, Manuel F. Fernández, Roberto Gallardo-Cava,
   "Generalizing the Eigenvalue Interlacing Theorem to Pseudo-Similarity Transformations",
   arXiv:2511.15868, https://arxiv.org/abs/2511.15868.
   Copyright © 2025 Julio Guillen-Garcia, Manuel F. Fernández, Roberto Gallardo-Cava.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2511_15868.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Pseudo-Similarity Transformations and Eigenvalue Interlacing

This module defines `Papers.arxiv_2511_15868.pseudoSimilar H P = H.pinv * P * H` using the
canonical Moore–Penrose pseudoinverse `Matrix.pinv`, proves subsumption of invertible similarity
and column-unitary compression `Qᴴ * P * Q`, establishes explicit QR and two-sided
rank-factorization formulas, constructs the unitary block diagonalization relating
`pseudoSimilar H P` to `R⁻¹ * (Qᴴ * P * Q) * R`, and proves the main eigenvalue interlacing
theorem together with full-column-rank, definiteness, and nonzero-eigenvalue refinements.

## Main declarations

- `Papers.arxiv_2511_15868.pseudoSimilar`, `pseudoSimilar_def`, `pseudoSimilar_zero_left`,
  `pseudoSimilar_zero_right`, `pseudoSimilar_one_left`, `pseudoSimilar_of_isUnit`: definition and
  invertible-similarity specialization.
- `Papers.arxiv_2511_15868.pinv_eq_conjTranspose_of_isUnitaryCols`,
  `Papers.arxiv_2511_15868.pseudoSimilar_eq_conjTranspose_mul_mul_of_isUnitaryCols`,
  `Papers.arxiv_2511_15868.isHermitian_pseudoSimilar_of_isUnitaryCols`: subsumption of
  `Qᴴ * P * Q`.
- `Papers.arxiv_2511_15868.pinv_eq_of_unitaryCols_mul_mul_conjTranspose`,
  `Papers.arxiv_2511_15868.pseudoSimilar_eq_of_unitaryCols_mul_mul_conjTranspose`,
  `Papers.arxiv_2511_15868.pinv_eq_of_unitaryCols_mul`,
  `Papers.arxiv_2511_15868.pseudoSimilar_eq_of_unitaryCols_mul`,
  `Papers.arxiv_2511_15868.pseudoSimilar_comp_conjTranspose`,
  `Papers.arxiv_2511_15868.exists_unitaryCols_upperTriangular_mul_conjTranspose`: QR and
  rank-factorization formulas and general two-sided economy QR factorization `H = Q * R * Vᴴ`.
- `Papers.arxiv_2511_15868.pseudoSimilar_unitary_block_form`,
  `Papers.arxiv_2511_15868.charpoly_pseudoSimilar_eq_pow_mul`,
  `Papers.arxiv_2511_15868.pseudoSimilar_eigenvalues_interlace`,
  `Papers.arxiv_2511_15868.pseudoSimilar_eigenvaluesInc_interlace`,
  `Papers.arxiv_2511_15868.pseudoSimilar_fullColRank_charpoly`,
  `Papers.arxiv_2511_15868.pseudoSimilar_fullColRank_spectrum`,
  `Papers.arxiv_2511_15868.pseudoSimilar_nonzero_eigenvalues_interlace`,
  `Papers.arxiv_2511_15868.pseudoSimilar_posDef_eigenvalues_pos`,
  `Papers.arxiv_2511_15868.pseudoSimilar_negPosDef_eigenvalues_neg`,
  `Papers.arxiv_2511_15868.pseudoSimilar_core_eigenvaluesInc_ne_zero_iff`: block reduction,
  characteristic polynomial factorization, and interlacing refinements.

## Source correspondence

- Definition & subsumption (`main.tex`, Conclusions):
  `Papers.arxiv_2511_15868.pseudoSimilar`,
  `Papers.arxiv_2511_15868.pinv_eq_conjTranspose_of_isUnitaryCols`,
  `Papers.arxiv_2511_15868.pseudoSimilar_eq_conjTranspose_mul_mul_of_isUnitaryCols`,
  `Papers.arxiv_2511_15868.pseudoSimilar_of_isUnit`.
- Economy QR & rank-factorization formulas (`\label{eq:7}`,
  Equations 10–11): `Papers.arxiv_2511_15868.pinv_eq_of_unitaryCols_mul`,
  `Papers.arxiv_2511_15868.pseudoSimilar_eq_of_unitaryCols_mul`,
  `Papers.arxiv_2511_15868.pinv_eq_of_unitaryCols_mul_mul_conjTranspose`,
  `Papers.arxiv_2511_15868.pseudoSimilar_eq_of_unitaryCols_mul_mul_conjTranspose`,
  `Papers.arxiv_2511_15868.pseudoSimilar_comp_conjTranspose`,
  `Papers.arxiv_2511_15868.exists_unitaryCols_upperTriangular_mul_conjTranspose`.
- Main interlacing theorem & specializations (`\label{thm:main}`, Footnote 2,
  line 239, Conclusions line 259): `Papers.arxiv_2511_15868.pseudoSimilar_unitary_block_form`,
  `Papers.arxiv_2511_15868.charpoly_pseudoSimilar_eq_pow_mul`,
  `Papers.arxiv_2511_15868.pseudoSimilar_eigenvalues_interlace`,
  `Papers.arxiv_2511_15868.pseudoSimilar_eigenvaluesInc_interlace`,
  `Papers.arxiv_2511_15868.pseudoSimilar_fullColRank_charpoly`,
  `Papers.arxiv_2511_15868.pseudoSimilar_fullColRank_spectrum`,
  `Papers.arxiv_2511_15868.pseudoSimilar_nonzero_eigenvalues_interlace`,
  `Papers.arxiv_2511_15868.pseudoSimilar_posDef_eigenvalues_pos`,
  `Papers.arxiv_2511_15868.pseudoSimilar_negPosDef_eigenvalues_neg`,
  `Papers.arxiv_2511_15868.pseudoSimilar_core_eigenvaluesInc_ne_zero_iff`.

## Formalization Notes

- For general `H` of rank `L < K`, `(pseudoSimilar H P).charpoly` carries an `X ^ (K - L)` factor
  from `ker H`; `Papers.arxiv_2511_15868.pseudoSimilar_eigenvalues_interlace` and
  `Papers.arxiv_2511_15868.pseudoSimilar_nonzero_eigenvalues_interlace` state interlacing for
  the `L × L` core `Qᴴ * P * Q` and the `M` nonzero eigenvalues alongside this factorization.
- Even for full-rank `P` and full-column-rank `H`, indefinite `P` may make `Qᴴ * P * Q` singular;
  `Papers.arxiv_2511_15868.pseudoSimilar_posDef_eigenvalues_pos`,
  `Papers.arxiv_2511_15868.pseudoSimilar_negPosDef_eigenvalues_neg`, and
  `Papers.arxiv_2511_15868.pseudoSimilar_core_eigenvaluesInc_ne_zero_iff` give sharp conditions
  for all `L` core eigenvalues to be nonzero.
-/

public section

open scoped ComplexOrder Matrix Polynomial

namespace Papers.arxiv_2511_15868

open Matrix

/-! ### 1. Pseudo-Similarity Transformations and Unitary Subsumption -/

section PseudoSimilarDef

variable {m n R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- The **pseudo-similarity transformation** `H.pinv * P * H` of a square matrix
`P : Matrix m m R` by a rectangular matrix `H : Matrix m n R`. -/
@[expose] noncomputable def pseudoSimilar (H : Matrix m n R) (P : Matrix m m R) :
    Matrix n n R :=
  H.pinv * P * H

/-- Definitional formula for `pseudoSimilar`. -/
theorem pseudoSimilar_def (H : Matrix m n R) (P : Matrix m m R) :
    pseudoSimilar H P = H.pinv * P * H := rfl

/-- Pseudo-similarity by the zero matrix vanishes. -/
@[simp, grind =]
theorem pseudoSimilar_zero_left (P : Matrix m m R) :
    pseudoSimilar (0 : Matrix m n R) P = 0 := by
  simp [pseudoSimilar_def]

/-- Pseudo-similarity of the zero matrix vanishes. -/
@[simp, grind =]
theorem pseudoSimilar_zero_right (H : Matrix m n R) :
    pseudoSimilar H 0 = 0 := by
  simp [pseudoSimilar_def]

end PseudoSimilarDef

section PseudoSimilarSquare

variable {m R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [DecidableEq m]

/-- Pseudo-similarity by the identity matrix fixes `P`. -/
@[simp, grind =]
theorem pseudoSimilar_one_left (P : Matrix m m R) :
    pseudoSimilar (1 : Matrix m m R) P = P := by
  simp [pseudoSimilar_def]

/-- When `H` is square and invertible, pseudo-similarity coincides with usual similarity
`H⁻¹ * P * H`. -/
theorem pseudoSimilar_of_isUnit {H P : Matrix m m R} (hH : IsUnit H) :
    pseudoSimilar H P = H⁻¹ * P * H := by
  rw [pseudoSimilar_def, IsUnit.pinv_eq_inv hH]

end PseudoSimilarSquare

section PseudoSimilarUnitaryCols

variable {m n R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [DecidableEq n]

/-- If `Q : Matrix m n R` has unitary columns (`Qᴴ * Q = 1`), its Moore–Penrose pseudoinverse is
`Qᴴ`. -/
theorem pinv_eq_conjTranspose_of_isUnitaryCols {Q : Matrix m n R} (hQ : Q.IsUnitaryCols) :
    Q.pinv = Qᴴ := by
  rw [pinv_eq_of_mulVec_injective hQ.mulVec_injective, isUnitaryCols_iff.mp hQ, inv_one,
    Matrix.one_mul]

/-- Pseudo-similarity by a column-unitary matrix `Q` coincides with `Qᴴ * P * Q`. -/
theorem pseudoSimilar_eq_conjTranspose_mul_mul_of_isUnitaryCols {Q : Matrix m n R}
    (hQ : Q.IsUnitaryCols) (P : Matrix m m R) :
    pseudoSimilar Q P = Qᴴ * P * Q := by
  rw [pseudoSimilar_def, pinv_eq_conjTranspose_of_isUnitaryCols hQ]

/-- Pseudo-similarity of a Hermitian matrix by a column-unitary matrix preserves Hermiticity. -/
theorem isHermitian_pseudoSimilar_of_isUnitaryCols {Q : Matrix m n R} (hQ : Q.IsUnitaryCols)
    {P : Matrix m m R} (hP : P.IsHermitian) :
    (pseudoSimilar Q P).IsHermitian := by
  rw [pseudoSimilar_eq_conjTranspose_mul_mul_of_isUnitaryCols hQ]
  exact isHermitian_conjTranspose_mul_mul Q hP

end PseudoSimilarUnitaryCols

/-! ### 2. Explicit QR and Rank-Factorization Pseudoinverse Formulas -/

section PseudoSimilarQRFactor

variable {k m n R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype k] [DecidableEq k] [Fintype m] [Fintype n]

/-- If `H = Q * R * Vᴴ` with `Q.IsUnitaryCols`, `IsUnit R.det`, and `V.IsUnitaryCols`, then
`H.pinv = V * R⁻¹ * Qᴴ`. -/
theorem pinv_eq_of_unitaryCols_mul_mul_conjTranspose {H : Matrix m n R} {Q : Matrix m k R}
    {R₀ : Matrix k k R} {V : Matrix n k R} (hH : H = Q * R₀ * Vᴴ) (hQ : Q.IsUnitaryCols)
    (hR : IsUnit R₀.det) (hV : V.IsUnitaryCols) :
    H.pinv = V * R₀⁻¹ * Qᴴ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hRR : R₀ * R₀⁻¹ = 1 := R₀.mul_nonsing_inv hR
  have hR'R : R₀⁻¹ * R₀ = 1 := R₀.nonsing_inv_mul hR
  have hHG : H * (V * R₀⁻¹ * Qᴴ) = Q * Qᴴ := by
    calc H * (V * R₀⁻¹ * Qᴴ)
        = Q * R₀ * (Vᴴ * V) * R₀⁻¹ * Qᴴ := by rw [hH]; simp only [Matrix.mul_assoc]
      _ = Q * (R₀ * R₀⁻¹) * Qᴴ := by
          rw [isUnitaryCols_iff.mp hV, Matrix.mul_one, Matrix.mul_assoc Q R₀ R₀⁻¹]
      _ = Q * Qᴴ := by rw [hRR, Matrix.mul_one]
  have hGH : (V * R₀⁻¹ * Qᴴ) * H = V * Vᴴ := by
    calc (V * R₀⁻¹ * Qᴴ) * H
        = V * R₀⁻¹ * (Qᴴ * Q) * R₀ * Vᴴ := by rw [hH]; simp only [Matrix.mul_assoc]
      _ = V * (R₀⁻¹ * R₀) * Vᴴ := by
          rw [isUnitaryCols_iff.mp hQ, Matrix.mul_one, Matrix.mul_assoc V R₀⁻¹ R₀]
      _ = V * Vᴴ := by rw [hR'R, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc H * (V * R₀⁻¹ * Qᴴ) * H
        = Q * Qᴴ * (Q * R₀ * Vᴴ) := by rw [hHG, hH]
      _ = Q * (Qᴴ * Q) * R₀ * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * R₀ * Vᴴ := by rw [isUnitaryCols_iff.mp hQ, Matrix.mul_one]
      _ = H := hH.symm
  · calc (V * R₀⁻¹ * Qᴴ) * H * (V * R₀⁻¹ * Qᴴ)
        = (V * Vᴴ) * (V * R₀⁻¹ * Qᴴ) := by rw [hGH]
      _ = V * (Vᴴ * V) * R₀⁻¹ * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = V * R₀⁻¹ * Qᴴ := by rw [isUnitaryCols_iff.mp hV, Matrix.mul_one]
  · rw [hHG]
    exact isHermitian_mul_conjTranspose_self Q
  · rw [hGH]
    exact isHermitian_mul_conjTranspose_self V

/-- Exact two-sided factorization of `pseudoSimilar H P` when `H = Q * R₀ * Vᴴ`. -/
theorem pseudoSimilar_eq_of_unitaryCols_mul_mul_conjTranspose {H : Matrix m n R}
    {Q : Matrix m k R} {R₀ : Matrix k k R} {V : Matrix n k R} (P : Matrix m m R)
    (hH : H = Q * R₀ * Vᴴ) (hQ : Q.IsUnitaryCols) (hR : IsUnit R₀.det) (hV : V.IsUnitaryCols) :
    pseudoSimilar H P = V * (R₀⁻¹ * (Qᴴ * P * Q) * R₀) * Vᴴ := by
  rw [pseudoSimilar_def, pinv_eq_of_unitaryCols_mul_mul_conjTranspose hH hQ hR hV, hH]
  simp only [Matrix.mul_assoc]

end PseudoSimilarQRFactor

section PseudoSimilarFullColQR

variable {m n R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [DecidableEq n]

/-- Full-column-rank QR pseudoinverse formula (`H.pinv = R₀⁻¹ * Qᴴ` when `H = Q * R₀`). -/
theorem pinv_eq_of_unitaryCols_mul {H Q : Matrix m n R} {R₀ : Matrix n n R}
    (hH : H = Q * R₀) (hQ : Q.IsUnitaryCols) (hR : IsUnit R₀.det) :
    H.pinv = R₀⁻¹ * Qᴴ := by
  have hH' : H = Q * R₀ * (1 : Matrix n n R)ᴴ := by
    rw [conjTranspose_one, Matrix.mul_one, hH]
  simpa only [Matrix.one_mul] using
    pinv_eq_of_unitaryCols_mul_mul_conjTranspose hH' hQ hR isUnitaryCols_one

/-- Full-column-rank pseudo-similarity formula: when `H = Q * R₀` with `Q.IsUnitaryCols` and
`IsUnit R₀.det`, `pseudoSimilar H P = R₀⁻¹ * (Qᴴ * P * Q) * R₀`. -/
theorem pseudoSimilar_eq_of_unitaryCols_mul {H Q : Matrix m n R} {R₀ : Matrix n n R}
    (P : Matrix m m R) (hH : H = Q * R₀) (hQ : Q.IsUnitaryCols) (hR : IsUnit R₀.det) :
    pseudoSimilar H P = R₀⁻¹ * (Qᴴ * P * Q) * R₀ := by
  rw [pseudoSimilar_def, pinv_eq_of_unitaryCols_mul hH hQ hR, hH]
  simp only [Matrix.mul_assoc]

end PseudoSimilarFullColQR

section PseudoSimilarCompConjTranspose

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]

/-- Right-multiplying a full-column-rank QR matrix `H = Q * R₀` by `Vᴴ` (`V.IsUnitaryCols`)
yields `Htilde = Q * R₀ * Vᴴ` of rank `L` with `Htilde.pinv = V * H.pinv` and
`pseudoSimilar Htilde P = V * pseudoSimilar H P * Vᴴ`. -/
theorem pseudoSimilar_comp_conjTranspose {L : ℕ} {H Q : Matrix ι (Fin L) 𝕜}
    {R₀ : Matrix (Fin L) (Fin L) 𝕜} (hH : H = Q * R₀) (hQ : Q.IsUnitaryCols)
    (hR : IsUnit R₀.det) {V : Matrix κ (Fin L) 𝕜} (hV : V.IsUnitaryCols) (P : Matrix ι ι 𝕜) :
    let Htilde := H * Vᴴ
    Htilde = Q * R₀ * Vᴴ ∧ Htilde.rank = L ∧
      Htilde.pinv = V * H.pinv ∧ pseudoSimilar Htilde P = V * pseudoSimilar H P * Vᴴ := by
  intro Htilde
  have hHtilde : Htilde = Q * R₀ * Vᴴ := by dsimp only [Htilde]; rw [hH]
  have hR₀rank : R₀.rank = L := by
    simpa only [Matrix.one_mul, Matrix.rank_one, Fintype.card_fin] using
      Matrix.rank_mul_eq_left_of_isUnit_det R₀ (1 : Matrix (Fin L) (Fin L) 𝕜) hR
  have hQHV : Qᴴ * Htilde * V = R₀ := by
    calc Qᴴ * Htilde * V = (Qᴴ * Q) * R₀ * (Vᴴ * V) := by rw [hHtilde]; simp only [Matrix.mul_assoc]
      _ = R₀ := by
        rw [isUnitaryCols_iff.mp hQ, isUnitaryCols_iff.mp hV, Matrix.one_mul, Matrix.mul_one]
  have hrank : Htilde.rank = L := le_antisymm
    ((rank_mul_le_left H Vᴴ).trans ((H.rank_le_card_width).trans_eq (Fintype.card_fin L)))
    (hR₀rank.symm.trans_le ((congrArg Matrix.rank hQHV.symm).trans_le
      ((rank_mul_le_left (Qᴴ * Htilde) V).trans (rank_mul_le_right Qᴴ Htilde))))
  have hpinv : Htilde.pinv = V * H.pinv := by
    rw [pinv_eq_of_unitaryCols_mul_mul_conjTranspose hHtilde hQ hR hV,
      pinv_eq_of_unitaryCols_mul hH hQ hR, Matrix.mul_assoc]
  refine ⟨hHtilde, hrank, hpinv, ?_⟩
  rw [pseudoSimilar_def, pseudoSimilar_def, hpinv]
  simp only [Htilde, Matrix.mul_assoc]

end PseudoSimilarCompConjTranspose

/-! ### 3. General Two-Sided Economy QR Factorization -/

section RankFactorization

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]

private lemma exists_thin_qr_fintype {α : Type*} [Fintype α] {n : ℕ}
    (hn : n ≤ Fintype.card α) (A : Matrix α (Fin n) 𝕜) (hArank : A.rank = n) :
    ∃ (Q : Matrix α (Fin n) 𝕜) (R : Matrix (Fin n) (Fin n) 𝕜),
      Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j, 0 < R j j) ∧ IsUnit R.det ∧ A = Q * R := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let A' : Matrix (Fin (Fintype.card α)) (Fin n) 𝕜 := A.submatrix e.symm (Equiv.refl (Fin n))
  have hA'rank : A'.rank = n := by
    simpa only [A', Matrix.rank_submatrix] using hArank
  obtain ⟨Q₀, R, hQ₀, hRtri, hRnonneg, hA'eq, hRpos_fn⟩ := exists_thin_qr_factorization hn A'
  have hRpos : ∀ j : Fin n, 0 < R j j := hRpos_fn hA'rank
  have hRdet : IsUnit R.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hRtri]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hRpos j).ne'
  let Q : Matrix α (Fin n) 𝕜 := Q₀.submatrix e (Equiv.refl (Fin n))
  have hQ : Q.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    calc Qᴴ * Q
        = Q₀ᴴ.submatrix (Equiv.refl (Fin n)) e * Q₀.submatrix e (Equiv.refl (Fin n)) := by
          simp only [Q, conjTranspose_submatrix]
      _ = (Q₀ᴴ * Q₀).submatrix (Equiv.refl (Fin n)) (Equiv.refl (Fin n)) :=
          Matrix.submatrix_mul_equiv Q₀ᴴ Q₀ (Equiv.refl _) e (Equiv.refl _)
      _ = 1 := by simp only [isUnitaryCols_iff.mp hQ₀, Equiv.coe_refl, submatrix_id_id]
  have hAeq : A = Q * R := by
    calc A = A'.submatrix e (Equiv.refl (Fin n)) := by
          ext i j
          simp [A']
      _ = (Q₀ * R).submatrix e (Equiv.refl (Fin n)) := by rw [hA'eq]
      _ = Q * R := by
          ext i j
          simp only [Q, submatrix_apply, Matrix.mul_apply, Equiv.coe_refl, id_eq]
  exact ⟨Q, R, hQ, hRtri, hRpos, hRdet, hAeq⟩

/-- **General two-sided economy QR factorization**: every matrix `H : Matrix ι κ 𝕜` of rank
`L = H.rank` satisfies `L ≤ |ι|`, `L ≤ |κ|`, and `H = Q * R * Vᴴ` where `Q : Matrix ι (Fin L) 𝕜`
and `V : Matrix κ (Fin L) 𝕜` have unitary columns and `R : Matrix (Fin L) (Fin L) 𝕜` is upper
triangular with strictly positive real diagonal entries (in particular invertible). -/
theorem exists_unitaryCols_upperTriangular_mul_conjTranspose (H : Matrix ι κ 𝕜) :
    H.rank ≤ Fintype.card ι ∧ H.rank ≤ Fintype.card κ ∧
      ∃ (Q : Matrix ι (Fin H.rank) 𝕜) (R : Matrix (Fin H.rank) (Fin H.rank) 𝕜)
        (V : Matrix κ (Fin H.rank) 𝕜),
        Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j, 0 < R j j) ∧ IsUnit R.det ∧
          V.IsUnitaryCols ∧ H = Q * R * Vᴴ := by
  classical
  have hLι : H.rank ≤ Fintype.card ι := H.rank_le_card_height
  have hLκ : H.rank ≤ Fintype.card κ := H.rank_le_card_width
  obtain ⟨M, B, hMB⟩ := H.exists_eq_mul_fin_rank
  have hcard : H.rank = Fintype.card (Fin H.rank) := (Fintype.card_fin H.rank).symm
  have hMrank : M.rank = H.rank := by
    simpa only [Fintype.card_fin] using rank_left_factor_eq hcard hMB
  have hBrank : B.rank = H.rank := by
    refine le_antisymm (by simpa using B.rank_le_card_height) ?_
    calc H.rank = (M * B).rank := congrArg Matrix.rank hMB
      _ ≤ B.rank := rank_mul_le_right M B
  have hBHrank : Bᴴ.rank = H.rank := (Matrix.rank_conjTranspose B).trans hBrank
  obtain ⟨V, R₂, hV, -, -, hR₂det, hBH⟩ := exists_thin_qr_fintype hLκ Bᴴ hBHrank
  have hB : B = R₂ᴴ * Vᴴ := by
    simpa only [conjTranspose_conjTranspose, conjTranspose_mul] using congrArg conjTranspose hBH
  have hR₂Hdet : IsUnit R₂ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hR₂det.star
  have hMRrank : (M * R₂ᴴ).rank = H.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det R₂ᴴ M hR₂Hdet, hMrank]
  obtain ⟨Q, R, hQ, hRtri, hRpos, hRdet, hMR⟩ := exists_thin_qr_fintype hLι (M * R₂ᴴ) hMRrank
  refine ⟨hLι, hLκ, Q, R, V, hQ, hRtri, hRpos, hRdet, hV, ?_⟩
  calc H = M * B := hMB
    _ = M * (R₂ᴴ * Vᴴ) := by rw [hB]
    _ = (M * R₂ᴴ) * Vᴴ := (Matrix.mul_assoc M R₂ᴴ Vᴴ).symm
    _ = (Q * R) * Vᴴ := by rw [hMR]

end RankFactorization

/-! ### 4. Unitary Block Diagonalization, Characteristic Polynomial, and Main Theorem -/

section BlockReduction

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Unitary block diagonalization of `pseudoSimilar H P` (paper Footnote 2): given a
rank factorization `H = Q * R * Vᴴ` with unitary-column `Q, V` and invertible `R`, extending `V`
to a square unitary matrix `Vhat ∈ unitaryGroup κ 𝕜` conjugates `pseudoSimilar H P` to the
block-diagonal matrix `fromBlocks (R⁻¹ * (Qᴴ * P * Q) * R) 0 0 0`. -/
theorem pseudoSimilar_unitary_block_form {k : ℕ} (P : Matrix ι ι 𝕜) {H : Matrix ι κ 𝕜}
    {Q : Matrix ι (Fin k) 𝕜} {R : Matrix (Fin k) (Fin k) 𝕜} {V : Matrix κ (Fin k) 𝕜}
    (hH : H = Q * R * Vᴴ) (hQ : Q.IsUnitaryCols) (hR : IsUnit R.det) (hV : V.IsUnitaryCols) :
    ∃ (Vhat : Matrix κ κ 𝕜) (e : Fin k ⊕ Fin (Fintype.card κ - k) ≃ κ),
      Vhat ∈ unitaryGroup κ 𝕜 ∧
      Vhatᴴ * (pseudoSimilar H P) * Vhat =
        (fromBlocks (R⁻¹ * (Qᴴ * P * Q) * R)
          (0 : Matrix (Fin k) (Fin (Fintype.card κ - k)) 𝕜) 0 0).reindex e e := by
  have hkκ : k ≤ Fintype.card κ := by simpa only [Fintype.card_fin] using hV.card_le
  let e : Fin k ⊕ Fin (Fintype.card κ - k) ≃ κ :=
    finSumFinEquiv.trans ((finCongr (Nat.add_sub_of_le hkκ)).trans (Fintype.equivFin κ).symm)
  let emb : Fin k ↪ κ := Function.Embedding.inl.trans e.toEmbedding
  obtain ⟨Vhat, hVhat, hVeq⟩ := exists_eq_unitary_mul_coordSelectMatrix_of_isUnitaryCols hV emb
  refine ⟨Vhat, e, hVhat, ?_⟩
  have hVunit' : Vhatᴴ * Vhat = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hVhat
  let T₀ : Matrix (Fin k) (Fin k) 𝕜 := R⁻¹ * (Qᴴ * P * Q) * R
  have hps : pseudoSimilar H P = V * T₀ * Vᴴ :=
    pseudoSimilar_eq_of_unitaryCols_mul_mul_conjTranspose P hH hQ hR hV
  have hHV : Vhatᴴ * V = coordSelectMatrix emb := by
    rw [hVeq, ← Matrix.mul_assoc, hVunit', Matrix.one_mul]
  have hVH : Vᴴ * Vhat = (coordSelectMatrix emb)ᵀ := by
    calc Vᴴ * Vhat = (Vhatᴴ * V)ᴴ := by simp only [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = (coordSelectMatrix emb)ᴴ := by rw [hHV]
      _ = (coordSelectMatrix emb)ᵀ := conjTranspose_coordSelectMatrix_eq_transpose emb
  have hconj : Vhatᴴ * (pseudoSimilar H P) * Vhat =
      coordSelectMatrix emb * T₀ * (coordSelectMatrix emb)ᵀ := by
    calc Vhatᴴ * (pseudoSimilar H P) * Vhat
        = (Vhatᴴ * V) * T₀ * (Vᴴ * Vhat) := by
          rw [hps]
          simp only [Matrix.mul_assoc]
      _ = coordSelectMatrix emb * T₀ * (coordSelectMatrix emb)ᵀ := by rw [hHV, hVH]
  rw [hconj]
  ext x y
  obtain ⟨i, rfl⟩ := e.surjective x
  obtain ⟨j, rfl⟩ := e.surjective y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hrow : ∀ b : Fin k, ((coordSelectMatrix emb : Matrix κ (Fin k) 𝕜) * T₀) (e i) b =
      Sum.elim (fun a ↦ T₀ a b) (fun _ ↦ 0) i := by
    intro b
    rw [Matrix.mul_apply]
    cases i with
    | inl a =>
      rw [Finset.sum_eq_single a]
      · simp [emb, coordSelectMatrix_apply]
      · intro c _ hca
        simp [emb, coordSelectMatrix_apply, hca.symm]
      · exact fun ha ↦ absurd (Finset.mem_univ a) ha
    | inr a => exact Finset.sum_eq_zero fun c _ ↦ by simp [emb, coordSelectMatrix_apply]
  rw [Matrix.mul_apply]
  cases i with
  | inl a =>
    cases j with
    | inl b₀ =>
      simp only [fromBlocks_apply₁₁]
      rw [Finset.sum_eq_single b₀]
      · rw [hrow b₀, Sum.elim_inl]
        simp [emb, transpose_apply, coordSelectMatrix_apply, T₀]
      · intro b _ hb
        simp [emb, transpose_apply, coordSelectMatrix_apply, hb.symm]
      · exact fun hb ↦ absurd (Finset.mem_univ b₀) hb
    | inr b₀ =>
      simp only [fromBlocks_apply₁₂, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [emb, transpose_apply, coordSelectMatrix_apply]
  | inr a =>
    cases j with
    | inl b₀ =>
      simp only [fromBlocks_apply₂₁, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [hrow b]; simp
    | inr b₀ =>
      simp only [fromBlocks_apply₂₂, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [hrow b]; simp

/-- Exact characteristic polynomial of `pseudoSimilar H P` under a rank factorization
`H = Q * R * Vᴴ`: `(pseudoSimilar H P).charpoly = X ^ (|κ| - k) * (Qᴴ * P * Q).charpoly`. -/
theorem charpoly_pseudoSimilar_eq_pow_mul {k : ℕ} (P : Matrix ι ι 𝕜) {H : Matrix ι κ 𝕜}
    {Q : Matrix ι (Fin k) 𝕜} {R : Matrix (Fin k) (Fin k) 𝕜} {V : Matrix κ (Fin k) 𝕜}
    (hH : H = Q * R * Vᴴ) (hQ : Q.IsUnitaryCols) (hR : IsUnit R.det) (hV : V.IsUnitaryCols) :
    (pseudoSimilar H P).charpoly =
      Polynomial.X ^ (Fintype.card κ - k) * (Qᴴ * P * Q).charpoly := by
  obtain ⟨Vhat, e, hVhat, hblock⟩ := pseudoSimilar_unitary_block_form P hH hQ hR hV
  have hunit_conj := (unitary_conj_charpoly_and_spectrum hVhat (pseudoSimilar H P)).1
  have hunitR : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr hR
  have hinv_sim := (inv_mul_mul_charpoly_and_spectrum hunitR (Qᴴ * P * Q)).1
  calc (pseudoSimilar H P).charpoly
      = (Vhatᴴ * (pseudoSimilar H P) * Vhat).charpoly := hunit_conj.symm
    _ = ((fromBlocks (R⁻¹ * (Qᴴ * P * Q) * R)
          (0 : Matrix (Fin k) (Fin (Fintype.card κ - k)) 𝕜) 0 0).reindex e e).charpoly := by
        rw [hblock]
    _ = (fromBlocks (R⁻¹ * (Qᴴ * P * Q) * R)
          (0 : Matrix (Fin k) (Fin (Fintype.card κ - k)) 𝕜) 0 0).charpoly :=
        Matrix.charpoly_reindex e _
    _ = (R⁻¹ * (Qᴴ * P * Q) * R).charpoly *
          (0 : Matrix (Fin (Fintype.card κ - k)) (Fin (Fintype.card κ - k)) 𝕜).charpoly :=
        Matrix.charpoly_fromBlocks_zero₁₂ _ _ _
    _ = (Qᴴ * P * Q).charpoly * Polynomial.X ^ (Fintype.card κ - k) := by
        rw [hinv_sim, Matrix.charpoly_zero, Fintype.card_fin]
    _ = Polynomial.X ^ (Fintype.card κ - k) * (Qᴴ * P * Q).charpoly := mul_comm _ _

end BlockReduction

section MainInterlacing

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma prod_X_sub_eigenvalues_eq_eigenvaluesInc {k : ℕ} {S : Matrix (Fin k) (Fin k) 𝕜}
    (hS : S.IsHermitian) :
    (∏ j : Fin k, (Polynomial.X - Polynomial.C (hS.eigenvalues j : 𝕜))) =
      ∏ j : Fin k, (Polynomial.X -
        Polynomial.C (hS.eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm j) : 𝕜)) := by
  let φ : Fin (Fintype.card (Fin k)) ≃ Fin k :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
  let σ : Fin k ≃ Fin k :=
    (φ.symm.trans Fin.revPerm).trans (finCongr (Fintype.card_fin k))
  refine Fintype.prod_equiv σ
    (fun j ↦ Polynomial.X - Polynomial.C (hS.eigenvalues j : 𝕜))
    (fun j ↦ Polynomial.X -
      Polynomial.C (hS.eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm j) : 𝕜))
    fun j ↦ ?_
  have hrev : Fin.cast (Fintype.card_fin k).symm (σ j) = Fin.rev (φ.symm j) := by
    ext
    simp [σ]
  rw [hrev, IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]
  rfl

/-- **Main theorem (Eigenvalue interlacing under pseudo-similarity transformations)**: for any
Hermitian matrix `P : Matrix ι ι 𝕜` and any matrix `H : Matrix ι κ 𝕜` of rank `L = H.rank`,
there exist unitary-column matrices `Q : Matrix ι (Fin L) 𝕜` and `V : Matrix κ (Fin L) 𝕜`, an
invertible upper-triangular matrix `R : Matrix (Fin L) (Fin L) 𝕜` with positive diagonal, and a
unitary extension `Vhat ∈ unitaryGroup κ 𝕜` such that `H = Q * R * Vᴴ`, `pseudoSimilar H P` is
unitarily congruent to `fromBlocks (R⁻¹ * (Qᴴ * P * Q) * R) 0 0 0`, its characteristic polynomial
factors as `X ^ (|κ| - L) * ∏ j : Fin L, (X - C (η j : 𝕜))` where `η` are the ascending
eigenvalues of the Hermitian core `Qᴴ * P * Q`, and `Qᴴ * P * Q` interlaces `P`. -/
theorem pseudoSimilar_eigenvalues_interlace {P : Matrix ι ι 𝕜} (hP : P.IsHermitian)
    (H : Matrix ι κ 𝕜) :
    ∃ (Q : Matrix ι (Fin H.rank) 𝕜) (R : Matrix (Fin H.rank) (Fin H.rank) 𝕜)
      (V : Matrix κ (Fin H.rank) 𝕜) (Vhat : Matrix κ κ 𝕜)
      (e : Fin H.rank ⊕ Fin (Fintype.card κ - H.rank) ≃ κ)
      (hS : (Qᴴ * P * Q).IsHermitian),
      Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j, 0 < R j j) ∧ IsUnit R.det ∧
        V.IsUnitaryCols ∧ Vhat ∈ unitaryGroup κ 𝕜 ∧ H = Q * R * Vᴴ ∧
        Vhatᴴ * (pseudoSimilar H P) * Vhat =
          (fromBlocks (R⁻¹ * (Qᴴ * P * Q) * R)
            (0 : Matrix (Fin H.rank) (Fin (Fintype.card κ - H.rank)) 𝕜) 0 0).reindex e e ∧
        (pseudoSimilar H P).charpoly =
          Polynomial.X ^ (Fintype.card κ - H.rank) *
            ∏ j : Fin H.rank,
              (Polynomial.X -
                Polynomial.C (hS.eigenvaluesInc (Fin.cast (Fintype.card_fin H.rank).symm j) : 𝕜)) ∧
        Interlaces hS hP := by
  obtain ⟨-, -, Q, R, V, hQ, hRtri, hRpos, hRdet, hV, hH⟩ :=
    exists_unitaryCols_upperTriangular_mul_conjTranspose H
  obtain ⟨Vhat, e, hVhat, hblock⟩ := pseudoSimilar_unitary_block_form P hH hQ hRdet hV
  have hS : (Qᴴ * P * Q).IsHermitian := isHermitian_conjTranspose_mul_mul Q hP
  have hchar : (pseudoSimilar H P).charpoly =
      Polynomial.X ^ (Fintype.card κ - H.rank) *
        ∏ j : Fin H.rank,
          (Polynomial.X -
            Polynomial.C (hS.eigenvaluesInc (Fin.cast (Fintype.card_fin H.rank).symm j) : 𝕜)) := by
    rw [charpoly_pseudoSimilar_eq_pow_mul P hH hQ hRdet hV, hS.charpoly_eq,
      prod_X_sub_eigenvalues_eq_eigenvaluesInc hS]
  exact ⟨Q, R, V, Vhat, e, hS, hQ, hRtri, hRpos, hRdet, hV, hVhat, hH, hblock, hchar,
    interlaces_of_isUnitaryCols hP hQ⟩

/-- Explicit inequality form of pseudo-similarity interlacing: the ascending
eigenvalues `η l` of the `L × L` core `Qᴴ * P * Q` appearing in `(pseudoSimilar H P).charpoly`
satisfy `λ l ≤ η l ≤ λ (|ι| - H.rank + l)` for all `l : Fin H.rank`. -/
theorem pseudoSimilar_eigenvaluesInc_interlace {P : Matrix ι ι 𝕜} (hP : P.IsHermitian)
    (H : Matrix ι κ 𝕜) :
    ∃ (Q : Matrix ι (Fin H.rank) 𝕜) (hS : (Qᴴ * P * Q).IsHermitian)
      (hcard : Fintype.card (Fin H.rank) ≤ Fintype.card ι),
      (pseudoSimilar H P).charpoly =
        Polynomial.X ^ (Fintype.card κ - H.rank) *
          ∏ j : Fin H.rank,
            (Polynomial.X -
              Polynomial.C (hS.eigenvaluesInc (Fin.cast (Fintype.card_fin H.rank).symm j) : 𝕜)) ∧
      Monotone hP.eigenvaluesInc ∧ Monotone hS.eigenvaluesInc ∧
      ∀ l : Fin (Fintype.card (Fin H.rank)),
        hP.eigenvaluesInc (Fin.castLE hcard l) ≤ hS.eigenvaluesInc l ∧
        hS.eigenvaluesInc l ≤
          hP.eigenvaluesInc ⟨l.1 + (Fintype.card ι - Fintype.card (Fin H.rank)), by
            have := l.2; omega⟩ := by
  obtain ⟨Q, _, _, _, _, hS, _, _, _, _, _, _, _, _, hchar, hinter⟩ :=
    pseudoSimilar_eigenvalues_interlace hP H
  exact ⟨Q, hS, hinter.card_le, hchar, hP.eigenvaluesInc_mono, hS.eigenvaluesInc_mono,
    fun l ↦ ⟨hinter.le_eigenvaluesInc l, hinter.eigenvaluesInc_le l⟩⟩

/-- **Full-column-rank specialization**: when `H : Matrix ι κ 𝕜` has full column rank
`H.rank = Fintype.card κ`, the extra `X ^ (|κ| - H.rank)` factor vanishes and every eigenvalue of
`pseudoSimilar H P` interlaces `P`. -/
theorem pseudoSimilar_fullColRank_charpoly {P : Matrix ι ι 𝕜} (hP : P.IsHermitian)
    {H : Matrix ι κ 𝕜} (hfull : H.rank = Fintype.card κ) :
    ∃ (Q : Matrix ι (Fin H.rank) 𝕜) (hS : (Qᴴ * P * Q).IsHermitian),
      (pseudoSimilar H P).charpoly =
        ∏ j : Fin H.rank,
          (Polynomial.X -
            Polynomial.C (hS.eigenvaluesInc (Fin.cast (Fintype.card_fin H.rank).symm j) : 𝕜)) ∧
      Interlaces hS hP := by
  obtain ⟨Q, _, _, _, _, hS, _, _, _, _, _, _, _, _, hchar, hinter⟩ :=
    pseudoSimilar_eigenvalues_interlace hP H
  rw [show Fintype.card κ - H.rank = 0 by omega, pow_zero, one_mul] at hchar
  exact ⟨Q, hS, hchar, hinter⟩

/-- **Full-column-rank spectral compression**: when `H : Matrix ι κ 𝕜` has full column rank
`H.rank = Fintype.card κ`, `pseudoSimilar H P` shares its characteristic polynomial and spectrum
with the Hermitian compression `Qᴴ * P * Q`, which interlaces `P`. -/
theorem pseudoSimilar_fullColRank_spectrum {P : Matrix ι ι 𝕜} (hP : P.IsHermitian)
    {H : Matrix ι κ 𝕜} (hfull : H.rank = Fintype.card κ) :
    ∃ (Q : Matrix ι (Fin H.rank) 𝕜) (R : Matrix (Fin H.rank) (Fin H.rank) 𝕜)
      (V : Matrix κ (Fin H.rank) 𝕜) (hS : (Qᴴ * P * Q).IsHermitian),
      Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j, 0 < R j j) ∧ IsUnit R.det ∧
      V.IsUnitaryCols ∧ H = Q * R * Vᴴ ∧
      (pseudoSimilar H P).charpoly = (Qᴴ * P * Q).charpoly ∧
      spectrum 𝕜 (pseudoSimilar H P) = spectrum 𝕜 (Qᴴ * P * Q) ∧
      Interlaces hS hP := by
  obtain ⟨-, -, Q, R, V, hQ, hRtri, hRpos, hRdet, hV, hH⟩ :=
    exists_unitaryCols_upperTriangular_mul_conjTranspose H
  have hS : (Qᴴ * P * Q).IsHermitian := isHermitian_conjTranspose_mul_mul Q hP
  have hchar : (pseudoSimilar H P).charpoly = (Qᴴ * P * Q).charpoly := by
    have h0 := charpoly_pseudoSimilar_eq_pow_mul P hH hQ hRdet hV
    rw [show Fintype.card κ - H.rank = 0 by omega, pow_zero, one_mul] at h0
    exact h0
  have hspec : spectrum 𝕜 (pseudoSimilar H P) = spectrum 𝕜 (Qᴴ * P * Q) := by
    ext r
    simp only [mem_spectrum_iff_isRoot_charpoly, hchar]
  exact ⟨Q, R, V, hS, hQ, hRtri, hRpos, hRdet, hV, hH, hchar, hspec,
    interlaces_of_isUnitaryCols hP hQ⟩

private lemma le_apply_of_strictMono_fin {M L : ℕ} {f : Fin M → Fin L} (hf : StrictMono f)
    (l : Fin M) : l.1 ≤ (f l).1 := by
  rcases l with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin M) < ⟨k + 1, hk⟩ :=
      Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk)) (hf hlt))

/-- **Nonzero eigenvalues interlace `P` unconditionally**: for any Hermitian matrix
`P : Matrix ι ι 𝕜` and any matrix `H : Matrix ι κ 𝕜`, the `M` nonzero eigenvalues `η` of
`pseudoSimilar H P` (`M ≤ H.rank ≤ |ι|`) satisfy
`(pseudoSimilar H P).charpoly = X ^ (|κ| - M) * ∏ j : Fin M, (X - C (η j : 𝕜))` and interlace
those of `P`. -/
theorem pseudoSimilar_nonzero_eigenvalues_interlace {P : Matrix ι ι 𝕜} (hP : P.IsHermitian)
    (H : Matrix ι κ 𝕜) :
    ∃ (M : ℕ) (hM : M ≤ H.rank) (hcard : M ≤ Fintype.card ι) (η : Fin M → ℝ),
      Monotone η ∧ (∀ j : Fin M, η j ≠ 0) ∧
      (pseudoSimilar H P).charpoly =
        Polynomial.X ^ (Fintype.card κ - M) *
          ∏ j : Fin M, (Polynomial.X - Polynomial.C (η j : 𝕜)) ∧
      Monotone hP.eigenvaluesInc ∧
      ∀ l : Fin M,
        hP.eigenvaluesInc (Fin.castLE hcard l) ≤ η l ∧
        η l ≤
          hP.eigenvaluesInc ⟨l.1 + (Fintype.card ι - M), by
            have := l.2; omega⟩ := by
  obtain ⟨Q, _, _, _, _, hS, _, _, _, _, hV, _, _, _, hchar, hinter⟩ :=
    pseudoSimilar_eigenvalues_interlace hP H
  let L : ℕ := H.rank
  let μ : Fin L → ℝ := fun j ↦ hS.eigenvaluesInc (Fin.cast (Fintype.card_fin L).symm j)
  let s : Finset (Fin L) := Finset.univ.filter (fun j : Fin L ↦ μ j ≠ 0)
  let M : ℕ := s.card
  have hM : M ≤ L := by
    simpa [M] using Finset.card_filter_le Finset.univ (fun j : Fin L ↦ μ j ≠ 0)
  have hLι : L ≤ Fintype.card ι := by simpa [L] using hinter.card_le
  have hcard : M ≤ Fintype.card ι := le_trans hM hLι
  have hLκ : L ≤ Fintype.card κ := by simpa [L] using hV.card_le
  let φ : Fin M ≃o s := s.orderIsoOfFin rfl
  let η : Fin M → ℝ := fun l ↦ μ (φ l).1
  have hprod_nz : (∏ j ∈ s, (Polynomial.X - Polynomial.C (μ j : 𝕜))) =
      ∏ l : Fin M, (Polynomial.X - Polynomial.C (η l : 𝕜)) := by
    rw [← Finset.prod_coe_sort s]
    exact (Fintype.prod_equiv φ.toEquiv (fun l ↦ Polynomial.X - Polynomial.C (η l : 𝕜))
      (fun x ↦ Polynomial.X - Polynomial.C (μ x.1 : 𝕜)) fun _ ↦ rfl).symm
  have hprod_z : (∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ ¬ μ j ≠ 0),
      (Polynomial.X - Polynomial.C (μ j : 𝕜))) = Polynomial.X ^ (L - M) := by
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin L ↦ ¬ μ j ≠ 0),
        (Polynomial.X - Polynomial.C (μ j : 𝕜)) = Polynomial.X := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at hj; simp [hj]
    have hcompl : Finset.univ.filter (fun j : Fin L ↦ ¬ μ j ≠ 0) = Finset.univ \ s := by
      ext j; simp [s]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, hcompl, Finset.card_sdiff,
      Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hchar' : (pseudoSimilar H P).charpoly = Polynomial.X ^ (Fintype.card κ - M) *
      ∏ l : Fin M, (Polynomial.X - Polynomial.C (η l : 𝕜)) := by
    rw [hchar, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin L ↦ μ j ≠ 0),
      hprod_nz, hprod_z, mul_left_comm, ← pow_add, mul_comm]
    congr 2; omega
  refine ⟨M, hM, hcard, η, fun a b hab ↦ hS.eigenvaluesInc_mono
    (Fin.mk_le_mk.mpr (Subtype.coe_le_coe.mpr (φ.monotone hab))),
    fun l ↦ (Finset.mem_filter.mp (φ l).2).2, hchar', hP.eigenvaluesInc_mono, fun l ↦ ?_⟩
  let j : Fin L := (φ l).1
  have hlj : l.1 ≤ j.1 := le_apply_of_strictMono_fin
    (fun a b hab ↦ Subtype.coe_lt_coe.mpr (φ.strictMono hab)) l
  have htail : M - l.1 ≤ L - j.1 := by
    have hle : ∀ t : Fin (M - l.1), j.1 ≤ (φ ⟨l.1 + t.1, by omega⟩).1.1 := fun t ↦
      Subtype.coe_le_coe.mpr (φ.monotone (Fin.mk_le_mk.mpr (Nat.le_add_right _ _)))
    let g : Fin (M - l.1) → Fin (L - j.1) := fun t ↦ ⟨(φ ⟨l.1 + t.1, by omega⟩).1.1 - j.1, by
      have := hle t; have := (φ ⟨l.1 + t.1, by omega⟩).1.2; omega⟩
    have hginj : Function.Injective g := by
      intro t₁ t₂ heq
      have hval : (g t₁).1 = (g t₂).1 := congrArg Fin.val heq
      dsimp only [g] at hval
      have := hle t₁; have := hle t₂
      have heq_idx : (⟨l.1 + t₁.1, by omega⟩ : Fin M) = ⟨l.1 + t₂.1, by omega⟩ :=
        φ.injective (Subtype.ext (Fin.ext (by omega)))
      have hidx : (⟨l.1 + t₁.1, by omega⟩ : Fin M).1 = (⟨l.1 + t₂.1, by omega⟩ : Fin M).1 :=
        congrArg Fin.val heq_idx
      ext; dsimp only at hidx; omega
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hginj
  refine ⟨le_trans (hP.eigenvaluesInc_mono (Fin.mk_le_mk.mpr hlj))
      (hinter.le_eigenvaluesInc (Fin.cast (Fintype.card_fin L).symm j)),
    le_trans (hinter.eigenvaluesInc_le (Fin.cast (Fintype.card_fin L).symm j))
      (hP.eigenvaluesInc_mono (Fin.mk_le_mk.mpr ?_))⟩
  have hjlt : j.1 < L := j.2
  have hllt : l.1 < M := l.2
  simp only [Fin.val_cast, Fintype.card_fin]
  dsimp only [j] at htail hjlt ⊢; omega

end MainInterlacing

section DefinitenessSpecializations

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Positive-definite specialization**: when `P` is positive definite, the Hermitian core
`Qᴴ * P * Q` in the pseudo-similarity decomposition is positive definite, so all `H.rank` core
eigenvalues are strictly positive (and `pseudoSimilar H P` has exactly `H.rank` nonzero eigenvalues
counted with multiplicity). -/
theorem pseudoSimilar_posDef_eigenvalues_pos {P : Matrix ι ι 𝕜} (hP : P.PosDef)
    (H : Matrix ι κ 𝕜) :
    ∃ (Q : Matrix ι (Fin H.rank) 𝕜) (hS : (Qᴴ * P * Q).IsHermitian),
      (Qᴴ * P * Q).PosDef ∧
      (pseudoSimilar H P).charpoly =
        Polynomial.X ^ (Fintype.card κ - H.rank) *
          ∏ j : Fin H.rank,
            (Polynomial.X -
              Polynomial.C (hS.eigenvaluesInc (Fin.cast (Fintype.card_fin H.rank).symm j) : 𝕜)) ∧
      Interlaces hS hP.isHermitian ∧
      ∀ j : Fin (Fintype.card (Fin H.rank)), 0 < hS.eigenvaluesInc j := by
  obtain ⟨Q, _, _, _, _, hS, hQ, _, _, _, _, _, _, _, hchar, hinter⟩ :=
    pseudoSimilar_eigenvalues_interlace hP.isHermitian H
  have hPos : (Qᴴ * P * Q).PosDef := hP.conjTranspose_mul_mul_same hQ.mulVec_injective
  refine ⟨Q, hS, hPos, hchar, hinter, fun j ↦ ?_⟩
  have heig : hS.eigenvaluesInc j =
      hPos.isHermitian.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin _)) j.rev) := by
    rw [IsHermitian.eigenvaluesInc_def]
    simp [IsHermitian.eigenvalues]
  rw [heig]
  exact hPos.eigenvalues_pos _

/-- **Negative-definite specialization**: when `-P` is positive definite, the negative of the
Hermitian core `Qᴴ * P * Q` is positive definite, so all `H.rank` core eigenvalues are strictly
negative (hence nonzero). -/
theorem pseudoSimilar_negPosDef_eigenvalues_neg {P : Matrix ι ι 𝕜} (hP : (-P).PosDef)
    (H : Matrix ι κ 𝕜) :
    let hPherm : P.IsHermitian := by simpa using hP.isHermitian.neg
    ∃ (Q : Matrix ι (Fin H.rank) 𝕜) (hS : (Qᴴ * P * Q).IsHermitian),
      (-(Qᴴ * P * Q)).PosDef ∧
      (pseudoSimilar H P).charpoly =
        Polynomial.X ^ (Fintype.card κ - H.rank) *
          ∏ j : Fin H.rank,
            (Polynomial.X -
              Polynomial.C (hS.eigenvaluesInc (Fin.cast (Fintype.card_fin H.rank).symm j) : 𝕜)) ∧
      Interlaces hS hPherm ∧
      ∀ j : Fin (Fintype.card (Fin H.rank)), hS.eigenvaluesInc j < 0 := by
  intro hPherm
  obtain ⟨Q, _, _, _, _, hS, hQ, _, _, _, _, _, _, _, hchar, hinter⟩ :=
    pseudoSimilar_eigenvalues_interlace hPherm H
  have hPos : (-(Qᴴ * P * Q)).PosDef := by
    simpa only [Matrix.neg_mul, Matrix.mul_neg] using
      hP.conjTranspose_mul_mul_same hQ.mulVec_injective
  refine ⟨Q, hS, hPos, hchar, hinter, fun j ↦ ?_⟩
  have hneg : 0 < hS.neg.eigenvaluesInc j.rev := by
    have heig : hS.neg.eigenvaluesInc j.rev =
        hPos.isHermitian.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin _)) j) := by
      rw [IsHermitian.eigenvaluesInc_congr rfl hS.neg hPos.isHermitian,
        IsHermitian.eigenvaluesInc_def, Fin.rev_rev]
      simp [IsHermitian.eigenvalues]
    rw [heig]
    exact hPos.eigenvalues_pos _
  rw [hS.eigenvaluesInc_neg, Fin.rev_rev] at hneg
  exact neg_pos.mp hneg

end DefinitenessSpecializations

section CoreNonsingular

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- For a Hermitian core `Qᴴ * P * Q` (such as from `pseudoSimilar_eigenvalues_interlace`), all
`k` ascending eigenvalues are nonzero if and only if `(Qᴴ * P * Q).det ≠ 0`. -/
theorem pseudoSimilar_core_eigenvaluesInc_ne_zero_iff {k : ℕ} {P : Matrix ι ι 𝕜}
    {Q : Matrix ι (Fin k) 𝕜} (hS : (Qᴴ * P * Q).IsHermitian) :
    (∀ j : Fin (Fintype.card (Fin k)), hS.eigenvaluesInc j ≠ 0) ↔ (Qᴴ * P * Q).det ≠ 0 := by
  let φ : Fin (Fintype.card (Fin k)) ≃ Fin k :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
  rw [hS.det_eq_prod_eigenvalues, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, ne_eq, RCLike.ofReal_eq_zero, true_implies]
  refine ⟨fun h i ↦ ?_, fun h j ↦ ?_⟩
  · have hi : hS.eigenvalues i = hS.eigenvaluesInc (Fin.rev (φ.symm i)) := by
      rw [IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]
      rfl
    rw [hi]
    exact h _
  · have hj : hS.eigenvaluesInc j = hS.eigenvalues (φ (Fin.rev j)) := by
      rw [IsHermitian.eigenvaluesInc_def]
      simp [IsHermitian.eigenvalues, φ]
    rw [hj]
    exact h _

end CoreNonsingular

end Papers.arxiv_2511_15868
