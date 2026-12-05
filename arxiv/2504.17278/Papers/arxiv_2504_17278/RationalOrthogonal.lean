module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Raza, Obaid Ullah Ahmad, Mudassir
   Shabbir, Xenofon Koutsoukos, Waseem Abbas, "An upper bound on generalized cospectral mates of
   oriented graphs using skew-walk matrices", arXiv:2504.17278,
   https://arxiv.org/abs/2504.17278, DOI: https://doi.org/10.1016/j.laa.2026.06.009. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17278.Defs
public import PaperLib.LinearAlgebra.Matrix.SNFInterlacing.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Rational Orthogonal Transformations, Controllable Cospectrality, and SNF Divisibility

This module formalizes the rational orthogonal characterization of generalized skew cospectrality
and the Smith normal form / modular divisibility lemmas for rational orthogonal matrix levels in
Sections `\label{section:prelim}` and `\label{section:proof}` of `arXiv:2504.17278`.

## Main declarations

* `lemma_q_equiv`, `lemma_q`, `lemma_q_of_cospectral`: explicit formula `Q = W(D) * W(C)⁻¹` and
  invertibility of `W(C)` when `D` is controllable.
* `areGeneralizedSkewCospectral_of_orthogonal_conj`: sufficient direction for generalized skew
  cospectrality from `Q ∈ O_n(ℚ)`, `Qᵀ * S(D) * Q = S(C)`, and `Q *ᵥ e = e`.
* `theorem_q`, `theorem_q_mem_gammaSet`: fixed-`C` characterization of generalized skew
  cospectrality for controllable oriented graphs (`\label{theorem:q}`, Li et al. 2023).
* `iso_of_skewAdjMatrix_eq_perm_conj`, `lemma_permutation`: permutation-similarity invariance
  inside `gammaSet D` yields digraph isomorphism.
* `lemma_level_mod_of_dvd`, `lemma_level_mod`: modular divisibility of matrix level.
* `lemma_dnq_left`, `lemma_dnq_right`, `lemma_dnq`: `level Q` divides the last invariant factors
  `d_n(X)` and `d_n(Y)` and their gcd (`\label{lemma:dnq}`, Qiu et al. 2023).

## Source correspondence

Corresponds to `root.tex` (`arXiv:2504.17278`):
* `\label{theorem:q}` -> `theorem_q`, `theorem_q_mem_gammaSet`
* `\label{lemma:permutation}` -> `lemma_permutation`
* `\label{lemma:dnq}` -> `lemma_dnq`
* `\label{lemma:level-mod}` -> `lemma_level_mod`
* `\label{lemma:q}` -> `lemma_q`, `lemma_q_of_cospectral`

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_17278

open Matrix

/-! ### 1. Walk-Matrix Formula and Cospectrality via Rational Orthogonal Conjugation -/

section ControllableCospectrality

variable {V : Type*}

private lemma submatrix_mul_equiv_left {α β γ R : Type*} [Fintype β] [Fintype γ]
    [NonUnitalNonAssocSemiring R] (e : γ ≃ β) (A : Matrix β β R) (B : Matrix β α R) :
    (A * B).submatrix e id = A.submatrix e e * B.submatrix e id := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
  exact (e.sum_comp fun k ↦ A (e i) k * B k j).symm

private lemma det_skewWalkMatrix_submatrix_ne_zero [Fintype V] [DecidableEq V]
    {D : Digraph V} (hctrl : IsControllable D) (e : V ≃ Fin (Fintype.card V)) :
    ((skewWalkMatrix ℚ D).submatrix e.symm id).det ≠ 0 := by
  rw [isControllable_iff_rank_rat, rank_skewWalkMatrix_eq_card_iff_det_ne_zero D e] at hctrl
  exact hctrl

/-- General-vertex-type `lemma_q`: if `D` is controllable and `Q ∈ O_n(ℚ)` conjugates `S(D)` to
`S(C)` while fixing `e`, then `W(C)` (reindexed via `e : V ≃ Fin (card V)`) is invertible and
`Matrix.reindex e e Q = WD * WC⁻¹`. -/
theorem lemma_q_equiv [Fintype V] [DecidableEq V] {D C : Digraph V}
    (e : V ≃ Fin (Fintype.card V)) (hctrl : IsControllable D) {Q : Matrix V V ℚ}
    (hO : Q ∈ Matrix.orthogonalGroup V ℚ)
    (hS : Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C)
    (he : Q *ᵥ allOnesVec V ℚ = allOnesVec V ℚ) :
    IsUnit ((skewWalkMatrix ℚ C).submatrix e.symm id) ∧
      Matrix.reindex e e Q =
        (skewWalkMatrix ℚ D).submatrix e.symm id *
          ((skewWalkMatrix ℚ C).submatrix e.symm id)⁻¹ := by
  have hWD : ((skewWalkMatrix ℚ D).submatrix e.symm id).det ≠ 0 :=
    det_skewWalkMatrix_submatrix_ne_zero hctrl e
  have hQW : Q * skewWalkMatrix ℚ C = skewWalkMatrix ℚ D :=
    mul_skewWalkMatrix_eq hO hS he
  have hsub : Matrix.reindex e e Q * (skewWalkMatrix ℚ C).submatrix e.symm id =
      (skewWalkMatrix ℚ D).submatrix e.symm id := by
    change Q.submatrix e.symm e.symm * (skewWalkMatrix ℚ C).submatrix e.symm id = _
    rw [← submatrix_mul_equiv_left e.symm Q (skewWalkMatrix ℚ C), hQW]
  have hdet_mul : (Matrix.reindex e e Q).det *
      ((skewWalkMatrix ℚ C).submatrix e.symm id).det ≠ 0 := by
    rw [← Matrix.det_mul, hsub]
    exact hWD
  have hWC_det : ((skewWalkMatrix ℚ C).submatrix e.symm id).det ≠ 0 :=
    right_ne_zero_of_mul hdet_mul
  have hunit_det : IsUnit ((skewWalkMatrix ℚ C).submatrix e.symm id).det := hWC_det.isUnit
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hunit_det, ?_⟩
  calc
    Matrix.reindex e e Q =
        Matrix.reindex e e Q * (skewWalkMatrix ℚ C).submatrix e.symm id *
          ((skewWalkMatrix ℚ C).submatrix e.symm id)⁻¹ := by
        rw [Matrix.mul_nonsing_inv_cancel_right _ _ hunit_det]
    _ = (skewWalkMatrix ℚ D).submatrix e.symm id *
          ((skewWalkMatrix ℚ C).submatrix e.symm id)⁻¹ := by rw [hsub]

/-- Formula `Q = W(D) * W(C)⁻¹` and invertibility of `W(C)` on `Fin n` when `D` is controllable
(`lemma:q`). -/
theorem lemma_q {n : ℕ} {D C : Digraph (Fin n)} (hctrl : IsControllable D)
    {Q : Matrix (Fin n) (Fin n) ℚ} (hO : Q ∈ Matrix.orthogonalGroup (Fin n) ℚ)
    (hS : Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C)
    (he : Q *ᵥ allOnesVec (Fin n) ℚ = allOnesVec (Fin n) ℚ) :
    IsUnit (finSkewWalkMatrix ℚ C) ∧
      Q = finSkewWalkMatrix ℚ D * (finSkewWalkMatrix ℚ C)⁻¹ := by
  have hWD : (finSkewWalkMatrix ℚ D).det ≠ 0 :=
    (isControllable_fin_iff_det_rat_ne_zero D).mp hctrl
  have hQW : Q * finSkewWalkMatrix ℚ C = finSkewWalkMatrix ℚ D :=
    mul_finSkewWalkMatrix_eq hO hS he
  have hdet_mul : Q.det * (finSkewWalkMatrix ℚ C).det ≠ 0 := by
    rw [← Matrix.det_mul, hQW]
    exact hWD
  have hWC_det : (finSkewWalkMatrix ℚ C).det ≠ 0 := right_ne_zero_of_mul hdet_mul
  have hunit_det : IsUnit (finSkewWalkMatrix ℚ C).det := hWC_det.isUnit
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hunit_det, ?_⟩
  calc
    Q = Q * finSkewWalkMatrix ℚ C * (finSkewWalkMatrix ℚ C)⁻¹ := by
      rw [Matrix.mul_nonsing_inv_cancel_right _ _ hunit_det]
    _ = finSkewWalkMatrix ℚ D * (finSkewWalkMatrix ℚ C)⁻¹ := by rw [hQW]

private lemma transpose_mul_allOnesMat_mul [Fintype V] [DecidableEq V] {Q : Matrix V V ℚ}
    (hO : Q ∈ Matrix.orthogonalGroup V ℚ) (he : Q *ᵥ allOnesVec V ℚ = allOnesVec V ℚ) :
    Qᵀ * allOnesMat V V ℚ * Q = allOnesMat V V ℚ := by
  have hTe : Qᵀ *ᵥ allOnesVec V ℚ = allOnesVec V ℚ :=
    transpose_mulVec_allOnes_of_mem_orthogonalGroup hO he
  ext i j
  rw [Matrix.mul_apply]
  have hrow (k : V) : (Qᵀ * allOnesMat V V ℚ) i k = 1 := by
    rw [Matrix.mul_apply]
    have h1 : (∑ x : V, Qᵀ i x * allOnesMat V V ℚ x k) = (Qᵀ *ᵥ allOnesVec V ℚ) i := by
      simp [Matrix.mulVec, dotProduct]
    rw [h1, hTe, allOnesVec_apply]
  simp_rw [hrow, one_mul]
  have h2 : (∑ x : V, Q x j) = (Qᵀ *ᵥ allOnesVec V ℚ) j := by
    simp [Matrix.mulVec, dotProduct]
  rw [h2, hTe, allOnesVec_apply, allOnesMat_apply]

/-- Orthogonal similarity over `ℚ` fixing `e` implies generalized skew cospectrality (without
assuming controllability or orientation). -/
theorem areGeneralizedSkewCospectral_of_orthogonal_conj [Fintype V] [DecidableEq V]
    {D C : Digraph V} {Q : Matrix V V ℚ} (hO : Q ∈ Matrix.orthogonalGroup V ℚ)
    (hS : Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C)
    (he : Q *ᵥ allOnesVec V ℚ = allOnesVec V ℚ) :
    AreGeneralizedSkewCospectral D C := by
  rw [areGeneralizedSkewCospectral_iff_rat]
  have hQQT : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := Q)).mp hO
  have hchar_conj (A : Matrix V V ℚ) : (Qᵀ * A * Q).charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQQT, Matrix.one_mul]
  have hJS : Qᵀ * (allOnesMat V V ℚ - skewAdjMatrix ℚ D) * Q =
      allOnesMat V V ℚ - skewAdjMatrix ℚ C := by
    rw [Matrix.mul_sub, Matrix.sub_mul, transpose_mul_allOnesMat_mul hO he, hS]
  exact ⟨hchar_conj (skewAdjMatrix ℚ D) |>.symm.trans (congrArg Matrix.charpoly hS),
    hchar_conj (allOnesMat V V ℚ - skewAdjMatrix ℚ D) |>.symm.trans
      (congrArg Matrix.charpoly hJS)⟩

private noncomputable def invOneAddXSmul [Fintype V] [DecidableEq V] (S : Matrix V V ℚ) :
    Matrix V V (PowerSeries ℚ) :=
  Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ (-1 : ℚ) ^ k * (S ^ k) i j

private lemma one_add_X_smul_mul_invOneAddXSmul [Fintype V] [DecidableEq V] (S : Matrix V V ℚ) :
    (1 + (PowerSeries.X : PowerSeries ℚ) • S.map PowerSeries.C) * invOneAddXSmul S = 1 := by
  refine Matrix.ext fun i j ↦ PowerSeries.ext fun m ↦ ?_
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, map_add]
  have hsmul : ((PowerSeries.X : PowerSeries ℚ) • S.map PowerSeries.C) * invOneAddXSmul S =
      (PowerSeries.X : PowerSeries ℚ) • (S.map PowerSeries.C * invOneAddXSmul S) := by
    rw [Matrix.smul_mul]
  rw [hsmul, Matrix.smul_apply, smul_eq_mul]
  cases m with
  | zero =>
    by_cases hij : i = j <;> simp [invOneAddXSmul, hij, Matrix.one_apply]
  | succ k =>
    have h1 : PowerSeries.coeff (k + 1) (invOneAddXSmul S i j) =
        (-1 : ℚ) ^ (k + 1) * (S ^ (k + 1)) i j := by
      simp [invOneAddXSmul]
    have h2 : PowerSeries.coeff k ((S.map PowerSeries.C * invOneAddXSmul S) i j) =
        (-1 : ℚ) ^ k * (S ^ (k + 1)) i j := by
      rw [Matrix.mul_apply, map_sum]
      calc
        ∑ l : V, PowerSeries.coeff k (S.map PowerSeries.C i l * invOneAddXSmul S l j) =
            ∑ l : V, S i l * ((-1 : ℚ) ^ k * (S ^ k) l j) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.map_apply, PowerSeries.coeff_C_mul]
          simp [invOneAddXSmul]
        _ = (-1 : ℚ) ^ k * ∑ l : V, S i l * (S ^ k) l j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = (-1 : ℚ) ^ k * (S ^ (k + 1)) i j := by
          rw [← Matrix.mul_apply, ← pow_succ']
    rw [PowerSeries.coeff_succ_X_mul, h1, h2]
    have hRHS : PowerSeries.coeff (k + 1) ((1 : Matrix V V (PowerSeries ℚ)) i j) = 0 := by
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [hRHS, pow_succ]
    ring

private lemma isUnit_det_one_add_X_smul [Fintype V] [DecidableEq V] (S : Matrix V V ℚ) :
    IsUnit (1 + (PowerSeries.X : PowerSeries ℚ) • S.map PowerSeries.C).det := by
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply]
  have hconst : (1 + (PowerSeries.X : PowerSeries ℚ) • S.map PowerSeries.C).map
      PowerSeries.constantCoeff = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [hconst, Matrix.det_one]
  exact isUnit_one

private lemma det_one_add_X_smul_eq_of_charpoly_eq [Fintype V] [DecidableEq V]
    {S₁ S₂ : Matrix V V ℚ} (hchar : S₁.charpoly = S₂.charpoly) :
    (1 + (PowerSeries.X : PowerSeries ℚ) • S₁.map PowerSeries.C).det =
      (1 + (PowerSeries.X : PowerSeries ℚ) • S₂.map PowerSeries.C).det := by
  let φ : Polynomial ℚ →+* PowerSeries ℚ :=
    Polynomial.eval₂RingHom PowerSeries.C (-PowerSeries.X)
  have hrev : S₁.charpolyRev = S₂.charpolyRev := by
    rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, hchar]
  have hmap (S : Matrix V V ℚ) :
      φ S.charpolyRev = (1 + (PowerSeries.X : PowerSeries ℚ) • S.map PowerSeries.C).det := by
    rw [Matrix.charpolyRev, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [φ, hij] <;> ring
  rw [← hmap S₁, ← hmap S₂, hrev]

private lemma det_one_sub_X_smul_allOnes_sub [Fintype V] [DecidableEq V] (S : Matrix V V ℚ) :
    (1 - (PowerSeries.X : PowerSeries ℚ) •
        (allOnesMat V V ℚ - S).map PowerSeries.C).det =
      (1 + (PowerSeries.X : PowerSeries ℚ) • S.map PowerSeries.C).det *
        (1 - PowerSeries.X * ∑ i : V, ∑ j : V, invOneAddXSmul S i j) := by
  let A : Matrix V V (PowerSeries ℚ) := 1 + (PowerSeries.X : PowerSeries ℚ) • S.map PowerSeries.C
  let u : V → PowerSeries ℚ := fun _ ↦ -PowerSeries.X
  let v : V → PowerSeries ℚ := fun _ ↦ 1
  have hA_unit : IsUnit A.det := isUnit_det_one_add_X_smul S
  have hsplit : 1 - (PowerSeries.X : PowerSeries ℚ) •
      (allOnesMat V V ℚ - S).map PowerSeries.C =
      A + replicateCol Unit u * replicateRow Unit v := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [A, u, v, Matrix.mul_apply, hij, sub_eq_add_neg] <;> ring
  have hinv : A⁻¹ = invOneAddXSmul S := by
    calc
      A⁻¹ = A⁻¹ * (A * invOneAddXSmul S) := by
        rw [one_add_X_smul_mul_invOneAddXSmul, Matrix.mul_one]
      _ = invOneAddXSmul S := Matrix.nonsing_inv_mul_cancel_left A (invOneAddXSmul S) hA_unit
  rw [hsplit, Matrix.det_add_replicateCol_mul_replicateRow hA_unit u v, hinv]
  rw [Matrix.det_unique (1 + replicateRow Unit v * invOneAddXSmul S * replicateCol Unit u)]
  congr 1
  rw [Matrix.add_apply, Matrix.one_apply_eq, sub_eq_add_neg]
  congr 1
  simp only [Matrix.mul_apply, replicateRow_apply, replicateCol_apply, one_mul, u, v]
  rw [← Finset.sum_mul, mul_neg, mul_comm _ PowerSeries.X, Finset.sum_comm]

private lemma allOnesVec_dotProduct_pow_mulVec_eq [Fintype V] [DecidableEq V]
    {D C : Digraph V} (hcos : AreGeneralizedSkewCospectral D C) (k : ℕ) :
    allOnesVec V ℚ ⬝ᵥ ((skewAdjMatrix ℚ D ^ k) *ᵥ allOnesVec V ℚ) =
      allOnesVec V ℚ ⬝ᵥ ((skewAdjMatrix ℚ C ^ k) *ᵥ allOnesVec V ℚ) := by
  obtain ⟨hS, hJS⟩ := (areGeneralizedSkewCospectral_iff_rat D C).mp hcos
  let S₁ := skewAdjMatrix ℚ D
  let S₂ := skewAdjMatrix ℚ C
  have hA12 : (1 + (PowerSeries.X : PowerSeries ℚ) • S₁.map PowerSeries.C).det =
      (1 + (PowerSeries.X : PowerSeries ℚ) • S₂.map PowerSeries.C).det :=
    det_one_add_X_smul_eq_of_charpoly_eq hS
  have hrevJS : (allOnesMat V V ℚ - S₁).charpolyRev = (allOnesMat V V ℚ - S₂).charpolyRev := by
    rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, hJS]
  have hcoe : (Polynomial.coeToPowerSeries.ringHom (allOnesMat V V ℚ - S₁).charpolyRev :
      PowerSeries ℚ) =
      Polynomial.coeToPowerSeries.ringHom (allOnesMat V V ℚ - S₂).charpolyRev := by
    rw [hrevJS]
  have hmap (S : Matrix V V ℚ) :
      Polynomial.coeToPowerSeries.ringHom (allOnesMat V V ℚ - S).charpolyRev =
        (1 - (PowerSeries.X : PowerSeries ℚ) •
          (allOnesMat V V ℚ - S).map PowerSeries.C).det := by
    rw [Matrix.charpolyRev, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [hij]
  rw [hmap S₁, hmap S₂, det_one_sub_X_smul_allOnes_sub S₁,
    det_one_sub_X_smul_allOnes_sub S₂, ← hA12] at hcoe
  have hcancel := (isUnit_det_one_add_X_smul S₁).mul_left_cancel hcoe
  have hsum : PowerSeries.X * ∑ i : V, ∑ j : V, invOneAddXSmul S₁ i j =
      PowerSeries.X * ∑ i : V, ∑ j : V, invOneAddXSmul S₂ i j := by
    linear_combination -hcancel
  have hseries := PowerSeries.X_mul_cancel hsum
  have hcoeff := congrArg (PowerSeries.coeff k) hseries
  simp only [map_sum] at hcoeff
  have heval (S : Matrix V V ℚ) :
      (∑ i : V, ∑ j : V, PowerSeries.coeff k (invOneAddXSmul S i j)) =
        (-1 : ℚ) ^ k * (allOnesVec V ℚ ⬝ᵥ ((S ^ k) *ᵥ allOnesVec V ℚ)) := by
    simp only [invOneAddXSmul, Matrix.of_apply, PowerSeries.coeff_mk, ← Finset.mul_sum]
    congr 1
    simp [dotProduct, Matrix.mulVec, allOnesVec_apply]
  rw [heval S₁, heval S₂] at hcoeff
  exact mul_left_cancel₀ (pow_ne_zero k (by norm_num)) hcoeff

private lemma skewWalkMatrix_transpose_mul_eq_of_cospectral [Fintype V] [DecidableEq V]
    {D C : Digraph V} (hD : D.IsOriented) (hC : C.IsOriented)
    (hcos : AreGeneralizedSkewCospectral D C) :
    (skewWalkMatrix ℚ D)ᵀ * skewWalkMatrix ℚ D =
      (skewWalkMatrix ℚ C)ᵀ * skewWalkMatrix ℚ C := by
  have hentry (E : Digraph V) (hE : E.IsOriented) (a b : Fin (Fintype.card V)) :
      ((skewWalkMatrix ℚ E)ᵀ * skewWalkMatrix ℚ E) a b =
        (-1 : ℚ) ^ (a : ℕ) *
          (allOnesVec V ℚ ⬝ᵥ
            ((skewAdjMatrix ℚ E ^ ((a : ℕ) + (b : ℕ))) *ᵥ allOnesVec V ℚ)) := by
    let S := skewAdjMatrix ℚ E
    let e := allOnesVec V ℚ
    have hST : (S ^ (a : ℕ))ᵀ = (-1 : ℚ) ^ (a : ℕ) • S ^ (a : ℕ) := by
      rw [Matrix.transpose_pow, transpose_skewAdjMatrix ℚ hE]
      induction (a : ℕ) with
      | zero => simp
      | succ m ih =>
        rw [pow_succ (-S), pow_succ (-1 : ℚ), pow_succ S, ih, Matrix.smul_mul, Matrix.mul_neg,
          smul_neg, ← neg_smul, mul_neg_one]
    rw [Matrix.mul_apply]
    calc
      ∑ v : V, (skewWalkMatrix ℚ E)ᵀ a v * skewWalkMatrix ℚ E v b =
          ((S ^ (a : ℕ)) *ᵥ e) ⬝ᵥ ((S ^ (b : ℕ)) *ᵥ e) := by
        simp [dotProduct, skewWalkMatrix_apply, S, e]
      _ = (e ᵥ* (S ^ (a : ℕ))ᵀ) ⬝ᵥ ((S ^ (b : ℕ)) *ᵥ e) := by
        rw [← Matrix.vecMul_transpose]
      _ = e ⬝ᵥ ((S ^ (a : ℕ))ᵀ *ᵥ ((S ^ (b : ℕ)) *ᵥ e)) := by
        rw [← Matrix.dotProduct_mulVec]
      _ = (-1 : ℚ) ^ (a : ℕ) * (e ⬝ᵥ ((S ^ ((a : ℕ) + (b : ℕ))) *ᵥ e)) := by
        rw [hST, Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← pow_add, dotProduct_smul,
          smul_eq_mul]
  ext a b
  rw [hentry D hD a b, hentry C hC a b, allOnesVec_dotProduct_pow_mulVec_eq hcos]

private lemma mul_skewAdjMatrix_eq_of_mul_skewWalkMatrix [Fintype V] [DecidableEq V]
    {D C : Digraph V} (e : V ≃ Fin (Fintype.card V))
    (hWC_det : ((skewWalkMatrix ℚ C).submatrix e.symm id).det ≠ 0)
    (hchar : (skewAdjMatrix ℚ D).charpoly = (skewAdjMatrix ℚ C).charpoly)
    {Q : Matrix V V ℚ} (hQW : Q * skewWalkMatrix ℚ C = skewWalkMatrix ℚ D) :
    skewAdjMatrix ℚ D * Q = Q * skewAdjMatrix ℚ C := by
  let S₁ := skewAdjMatrix ℚ D
  let S₂ := skewAdjMatrix ℚ C
  let oneV := allOnesVec V ℚ
  have hQcol (k : Fin (Fintype.card V)) :
      Q *ᵥ ((S₂ ^ (k : ℕ)) *ᵥ oneV) = (S₁ ^ (k : ℕ)) *ᵥ oneV := by
    ext i
    have hij := congrFun (congrFun hQW i) k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, skewWalkMatrix_apply, S₁, S₂, oneV]
      using hij
  have hcol (j : Fin (Fintype.card V)) :
      (S₁ ^ ((j : ℕ) + 1)) *ᵥ oneV = Q *ᵥ ((S₂ ^ ((j : ℕ) + 1)) *ᵥ oneV) := by
    by_cases hj : (j : ℕ) + 1 < Fintype.card V
    · exact (hQcol ⟨(j : ℕ) + 1, hj⟩).symm
    · have hj_eq : (j : ℕ) + 1 = Fintype.card V := by omega
      rw [hj_eq]
      let p := S₁.charpoly
      have hdeg : p.natDegree = Fintype.card V := Matrix.charpoly_natDegree_eq_dim S₁
      have hmon : p.Monic := Matrix.charpoly_monic S₁
      have hdecomp : p = (∑ k ∈ Finset.range (Fintype.card V),
          Polynomial.C (p.coeff k) * Polynomial.X ^ k) + Polynomial.X ^ Fintype.card V := by
        have hsum := Polynomial.as_sum_range_C_mul_X_pow p
        rw [hdeg, Finset.sum_range_succ] at hsum
        have hlc : p.coeff (Fintype.card V) = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
        rw [hlc, map_one, one_mul] at hsum
        exact hsum
      have hpow_eq (S : Matrix V V ℚ) (hp : S.charpoly = p) :
          S ^ Fintype.card V =
            -∑ k ∈ Finset.range (Fintype.card V), p.coeff k • S ^ k := by
        have hzero : Polynomial.aeval S p = 0 := by rw [← hp]; exact Matrix.aeval_self_charpoly S
        rw [hdecomp, map_add, map_sum, map_pow, Polynomial.aeval_X] at hzero
        have hterm (k : ℕ) :
            Polynomial.aeval S (Polynomial.C (p.coeff k) * Polynomial.X ^ k) =
              p.coeff k • S ^ k := by
          simp [Algebra.smul_def]
        simp_rw [hterm] at hzero
        exact eq_neg_of_add_eq_zero_right hzero
      rw [hpow_eq S₁ rfl, hpow_eq S₂ hchar.symm, Matrix.neg_mulVec, Matrix.neg_mulVec,
        Matrix.mulVec_neg]
      congr 1
      rw [Matrix.sum_mulVec, Matrix.sum_mulVec, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul]
      congr 1
      exact (hQcol ⟨k, Finset.mem_range.mp hk⟩).symm
  have hmat : S₁ * skewWalkMatrix ℚ D = Q * (S₂ * skewWalkMatrix ℚ C) := by
    ext i j
    have hij := congrFun (hcol j) i
    calc
      (S₁ * skewWalkMatrix ℚ D) i j =
          (S₁ *ᵥ ((S₁ ^ (j : ℕ)) *ᵥ oneV)) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, skewWalkMatrix_apply, S₁, oneV]
      _ = ((S₁ ^ ((j : ℕ) + 1)) *ᵥ oneV) i := by
        rw [Matrix.mulVec_mulVec, ← pow_succ']
      _ = (Q *ᵥ ((S₂ ^ ((j : ℕ) + 1)) *ᵥ oneV)) i := hij
      _ = (Q *ᵥ (S₂ *ᵥ ((S₂ ^ (j : ℕ)) *ᵥ oneV))) i := by
        rw [pow_succ', ← Matrix.mulVec_mulVec]
      _ = (Q * (S₂ * skewWalkMatrix ℚ C)) i j := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, skewWalkMatrix_apply, S₂, oneV]
  have hmul : (S₁ * Q) * skewWalkMatrix ℚ C = (Q * S₂) * skewWalkMatrix ℚ C := by
    rw [Matrix.mul_assoc, hQW, hmat, Matrix.mul_assoc]
  have hsub : Matrix.reindex e e (S₁ * Q) * (skewWalkMatrix ℚ C).submatrix e.symm id =
      Matrix.reindex e e (Q * S₂) * (skewWalkMatrix ℚ C).submatrix e.symm id := by
    change (S₁ * Q).submatrix e.symm e.symm * (skewWalkMatrix ℚ C).submatrix e.symm id =
      (Q * S₂).submatrix e.symm e.symm * (skewWalkMatrix ℚ C).submatrix e.symm id
    rw [← submatrix_mul_equiv_left e.symm (S₁ * Q) (skewWalkMatrix ℚ C),
      ← submatrix_mul_equiv_left e.symm (Q * S₂) (skewWalkMatrix ℚ C), hmul]
  have hunit := hWC_det.isUnit
  have hre : Matrix.reindex e e (S₁ * Q) = Matrix.reindex e e (Q * S₂) := by
    calc
      Matrix.reindex e e (S₁ * Q) =
          Matrix.reindex e e (S₁ * Q) * (skewWalkMatrix ℚ C).submatrix e.symm id *
            ((skewWalkMatrix ℚ C).submatrix e.symm id)⁻¹ := by
          rw [Matrix.mul_nonsing_inv_cancel_right _ _ hunit]
      _ = Matrix.reindex e e (Q * S₂) * (skewWalkMatrix ℚ C).submatrix e.symm id *
            ((skewWalkMatrix ℚ C).submatrix e.symm id)⁻¹ := by rw [hsub]
      _ = Matrix.reindex e e (Q * S₂) := by rw [Matrix.mul_nonsing_inv_cancel_right _ _ hunit]
  exact (Matrix.reindex e e).injective hre

/-- Characterization of generalized skew cospectrality for a controllable oriented graph `D`
(`theorem:q`, Li et al. 2023). -/
theorem theorem_q [Fintype V] [DecidableEq V] {D C : Digraph V}
    (hD : D.IsOriented) (hC : C.IsOriented) (hctrl : IsControllable D) :
    AreGeneralizedSkewCospectral D C ↔
      ∃! Q : Matrix V V ℚ,
        Q ∈ Matrix.orthogonalGroup V ℚ ∧
          Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C ∧
          Q *ᵥ allOnesVec V ℚ = allOnesVec V ℚ := by
  refine ⟨fun hcos ↦ ?_, fun ⟨Q, ⟨hO, hS, he⟩, _⟩ ↦
    areGeneralizedSkewCospectral_of_orthogonal_conj hO hS he⟩
  obtain ⟨ev⟩ := Fintype.truncEquivFin V
  let WD := (skewWalkMatrix ℚ D).submatrix ev.symm id
  let WC := (skewWalkMatrix ℚ C).submatrix ev.symm id
  have hWD_det : WD.det ≠ 0 := det_skewWalkMatrix_submatrix_ne_zero hctrl ev
  have hWTW : WDᵀ * WD = WCᵀ * WC := by
    have h0 := skewWalkMatrix_transpose_mul_eq_of_cospectral hD hC hcos
    ext a b
    have hab := congrFun (congrFun h0 a) b
    calc
      (WDᵀ * WD) a b = ∑ v : V, skewWalkMatrix ℚ D v a * skewWalkMatrix ℚ D v b := by
        simp only [WD, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
        exact ev.symm.sum_comp fun v ↦ skewWalkMatrix ℚ D v a * skewWalkMatrix ℚ D v b
      _ = ∑ v : V, skewWalkMatrix ℚ C v a * skewWalkMatrix ℚ C v b := by
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using hab
      _ = (WCᵀ * WC) a b := by
        simp only [WC, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
        exact (ev.symm.sum_comp fun v ↦ skewWalkMatrix ℚ C v a * skewWalkMatrix ℚ C v b).symm
  have hWC_det : WC.det ≠ 0 := by
    intro h0
    have hdet0 : (WCᵀ * WC).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [← hWTW, Matrix.det_mul, Matrix.det_transpose] at hdet0
    exact hWD_det (mul_self_eq_zero.mp hdet0)
  have hWC_unit : IsUnit WC.det := hWC_det.isUnit
  let Qfin : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℚ := WD * WC⁻¹
  let Q : Matrix V V ℚ := Matrix.reindex ev.symm ev.symm Qfin
  have hQfinT_mul : Qfinᵀ * Qfin = 1 := by
    calc
      Qfinᵀ * Qfin = (WC⁻¹)ᵀ * (WDᵀ * WD) * WC⁻¹ := by
        simp only [Qfin, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (WC⁻¹)ᵀ * (WCᵀ * WC) * WC⁻¹ := by rw [hWTW]
      _ = (WC * WC⁻¹)ᵀ * (WC * WC⁻¹) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hWC_unit, Matrix.transpose_one, Matrix.one_mul]
  have hQT_mul : Qᵀ * Q = 1 := by
    have hre : Matrix.reindex ev.symm ev.symm (Qfinᵀ * Qfin) = Qᵀ * Q := by
      ext i j
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm]
      exact (ev.sum_comp fun k ↦ Qfin k (ev i) * Qfin k (ev j)).symm
    rw [← hre, hQfinT_mul]
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply, ev.apply_eq_iff_eq]
  have hQQ_T : Q * Qᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl V)).mp hQT_mul
  have hO : Q ∈ Matrix.orthogonalGroup V ℚ :=
    (Matrix.mem_orthogonalGroup_iff (A := Q)).mpr hQQ_T
  have hQW : Q * skewWalkMatrix ℚ C = skewWalkMatrix ℚ D := by
    have hQsub : Q.submatrix ev.symm ev.symm = Qfin := by
      ext i j
      simp [Q, Matrix.reindex_apply]
    have hsub : (Q * skewWalkMatrix ℚ C).submatrix ev.symm id = WD := by
      rw [submatrix_mul_equiv_left ev.symm Q (skewWalkMatrix ℚ C), hQsub]
      simp [Qfin, WC, WD, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hWC_unit]
    ext i j
    have hij := congrFun (congrFun hsub (ev i)) j
    simpa [WD] using hij
  have he : Q *ᵥ allOnesVec V ℚ = allOnesVec V ℚ := by
    by_cases hV : Nonempty V
    · have hn : 0 < Fintype.card V := Fintype.card_pos
      let j0 : Fin (Fintype.card V) := ⟨0, hn⟩
      ext i
      have hcol := congrFun (congrFun hQW i) j0
      rw [Matrix.mul_apply] at hcol
      have hj0 : (j0 : ℕ) = 0 := rfl
      simp_rw [skewWalkMatrix_apply, hj0, pow_zero, Matrix.one_mulVec] at hcol
      simpa [Matrix.mulVec, dotProduct] using hcol
    · have : IsEmpty V := not_nonempty_iff.mp hV
      exact Subsingleton.elim _ _
  have hcharS : (skewAdjMatrix ℚ D).charpoly = (skewAdjMatrix ℚ C).charpoly :=
    ((areGeneralizedSkewCospectral_iff_rat D C).mp hcos).1
  have hSQ : skewAdjMatrix ℚ D * Q = Q * skewAdjMatrix ℚ C :=
    mul_skewAdjMatrix_eq_of_mul_skewWalkMatrix ev hWC_det hcharS hQW
  have hS : Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C := by
    rw [Matrix.mul_assoc, hSQ, ← Matrix.mul_assoc, hQT_mul, Matrix.one_mul]
  refine ⟨Q, ⟨hO, hS, he⟩, fun Q' ⟨hO', hS', he'⟩ ↦ ?_⟩
  have h1 := (lemma_q_equiv ev hctrl hO hS he).2
  have h2 := (lemma_q_equiv ev hctrl hO' hS' he').2
  exact (Matrix.reindex ev ev).injective (h2.trans h1.symm)

/-- Specialization of `theorem_q` stated in terms of `gammaSet D`. -/
theorem theorem_q_mem_gammaSet [Fintype V] [DecidableEq V] {D C : Digraph V}
    (hD : D.IsOriented) (hC : C.IsOriented) (hctrl : IsControllable D)
    (hcos : AreGeneralizedSkewCospectral D C) :
    ∃! Q : Matrix V V ℚ, Q ∈ gammaSet D ∧ Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C := by
  obtain ⟨Q, ⟨hO, hS, he⟩, huniq⟩ := (theorem_q hD hC hctrl).mp hcos
  refine ⟨Q, ⟨mem_gammaSet_iff.mpr ⟨hO, he, C, hC, hS⟩, hS⟩, fun Q' ⟨hQ', hS'⟩ ↦ ?_⟩
  rw [mem_gammaSet_iff] at hQ'
  exact huniq Q' ⟨hQ'.1, hS', hQ'.2.1⟩

/-- Combining `theorem_q` and `lemma_q`: for controllable oriented `D` and cospectral oriented
`C` on `Fin n`, `W(C)` is invertible and `W(D) * W(C)⁻¹` witnesses the orthogonal similarity
(`lemma:q`). -/
theorem lemma_q_of_cospectral {n : ℕ} {D C : Digraph (Fin n)} (hD : D.IsOriented)
    (hC : C.IsOriented) (hctrl : IsControllable D)
    (hcos : AreGeneralizedSkewCospectral D C) :
    IsUnit (finSkewWalkMatrix ℚ C) ∧
      (finSkewWalkMatrix ℚ D * (finSkewWalkMatrix ℚ C)⁻¹) ∈
        Matrix.orthogonalGroup (Fin n) ℚ ∧
      (finSkewWalkMatrix ℚ D * (finSkewWalkMatrix ℚ C)⁻¹)ᵀ * skewAdjMatrix ℚ D *
        (finSkewWalkMatrix ℚ D * (finSkewWalkMatrix ℚ C)⁻¹) = skewAdjMatrix ℚ C ∧
      (finSkewWalkMatrix ℚ D * (finSkewWalkMatrix ℚ C)⁻¹) *ᵥ allOnesVec (Fin n) ℚ =
        allOnesVec (Fin n) ℚ := by
  obtain ⟨Q, ⟨hO, hS, he⟩, _⟩ := (theorem_q hD hC hctrl).mp hcos
  obtain ⟨hunit, hQ⟩ := lemma_q hctrl hO hS he
  rw [← hQ]
  exact ⟨hunit, hO, hS, he⟩

end ControllableCospectrality

/-! ### 2. Permutation Equivalence in `gammaSet` (`lemma:permutation`) -/

section PermutationEquivalence

variable {V : Type*}

/-- Oriented graphs whose skew-adjacency matrices differ by conjugation by a permutation matrix
are isomorphic. -/
theorem iso_of_skewAdjMatrix_eq_perm_conj [Fintype V] [DecidableEq V] {B C : Digraph V}
    (hB : B.IsOriented) (hC : C.IsOriented) {P : Matrix V V ℚ} (hP : P.IsPermutationMatrix)
    (hS : skewAdjMatrix ℚ B = P * skewAdjMatrix ℚ C * Pᵀ) :
    Nonempty (B.Iso C) := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def P).mp hP
  let C' : Digraph V := ⟨fun i j ↦ C.Adj (σ i) (σ j)⟩
  let ψ : C'.Iso C := ⟨σ, fun {_ _} ↦ Iff.rfl⟩
  have hC' : C'.IsOriented := ψ.isOriented_iff.mpr hC
  have hS_re : skewAdjMatrix ℚ C' = Matrix.reindex σ.symm σ.symm (skewAdjMatrix ℚ C) := by
    ext i j
    simp only [skewAdjMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    exact congrArg (Int.cast : ℤ → ℚ) (orientationSign_iso ψ i j).symm
  have hSB : skewAdjMatrix ℚ B = skewAdjMatrix ℚ C' := by
    rw [hS, permMatrix_mul_skewAdjMatrix_mul_transpose ℚ C σ, hS_re]
  have hBC' : B = C' := eq_of_skewAdjMatrix_eq ℚ one_ne_zero (by norm_num) hB hC' hSB
  subst hBC'
  exact ⟨ψ⟩

/-- If `Q₁, Q₂ ∈ gammaSet D` differ on the right by a permutation matrix `P`, then their
transformed oriented graphs `B` and `C` are isomorphic (`lemma:permutation`). -/
theorem lemma_permutation [Fintype V] [DecidableEq V] {D B C : Digraph V}
    (hB : B.IsOriented) (hC : C.IsOriented) {Q₁ Q₂ : Matrix V V ℚ}
    (hQ₁ : Q₁ ∈ gammaSet D) (hQ₂ : Q₂ ∈ gammaSet D)
    (hSB : skewAdjMatrix ℚ B = Q₁ᵀ * skewAdjMatrix ℚ D * Q₁)
    (hSC : skewAdjMatrix ℚ C = Q₂ᵀ * skewAdjMatrix ℚ D * Q₂)
    {P : Matrix V V ℚ} (hP : P.IsPermutationMatrix) (hQ₂eq : Q₂ = Q₁ * P) :
    Nonempty (B.Iso C) := by
  have hQ₁T : Q₁ᵀ * Q₁ = 1 := transpose_mul_of_mem_gammaSet hQ₁
  have hQ₂T : Q₂ * Q₂ᵀ = 1 := mul_transpose_of_mem_gammaSet hQ₂
  have hSD : skewAdjMatrix ℚ D = Q₂ * skewAdjMatrix ℚ C * Q₂ᵀ := by
    calc
      skewAdjMatrix ℚ D = (Q₂ * Q₂ᵀ) * skewAdjMatrix ℚ D * (Q₂ * Q₂ᵀ) := by
        rw [hQ₂T, Matrix.one_mul, Matrix.mul_one]
      _ = Q₂ * (Q₂ᵀ * skewAdjMatrix ℚ D * Q₂) * Q₂ᵀ := by simp only [Matrix.mul_assoc]
      _ = Q₂ * skewAdjMatrix ℚ C * Q₂ᵀ := by rw [← hSC]
  have hSperm : skewAdjMatrix ℚ B = P * skewAdjMatrix ℚ C * Pᵀ := by
    rw [hSB, hSD, hQ₂eq]
    calc
      Q₁ᵀ * ((Q₁ * P) * skewAdjMatrix ℚ C * (Q₁ * P)ᵀ) * Q₁ =
          (Q₁ᵀ * Q₁) * P * skewAdjMatrix ℚ C * Pᵀ * (Q₁ᵀ * Q₁) := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = P * skewAdjMatrix ℚ C * Pᵀ := by rw [hQ₁T, Matrix.one_mul, Matrix.mul_one]
  exact iso_of_skewAdjMatrix_eq_perm_conj hB hC hP hSperm

end PermutationEquivalence

/-! ### 3. Matrix Level Divisibility Modulo `k` and via Smith Normal Form -/

section LevelDivisibility

variable {V W : Type*}

/-- If `k ∣ x` and `x • Q` is an integer matrix with all entries divisible by `k`, then
`level Q ∣ x / k`. -/
theorem lemma_level_mod_of_dvd [Finite V] [Finite W] {Q : Matrix V W ℚ} {x k : ℕ}
    (hkx : k ∣ x) {M : Matrix V W ℤ} (hM : (x : ℚ) • Q = M.map (Int.castRingHom ℚ))
    (hdvd : ∀ i j, (k : ℤ) ∣ M i j) :
    level Q ∣ x / k := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · rw [level_dvd_iff]
    let N : Matrix V W ℤ := Matrix.of fun i j ↦ M i j / k
    have hMN (i : V) (j : W) : M i j = (k : ℤ) * N i j := by
      simp [N, Int.mul_ediv_cancel' (hdvd i j)]
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    have hscaled : (k : ℚ) • (((x / k : ℕ) : ℚ) • Q) =
        (k : ℚ) • (N.map (Int.castRingHom ℚ)) := by
      rw [smul_smul, ← Nat.cast_mul, Nat.mul_div_cancel' hkx, hM]
      ext i j
      simp [hMN i j]
    have hdiv : ((x / k : ℕ) : ℚ) • Q = N.map (Int.castRingHom ℚ) :=
      smul_right_injective (Matrix V W ℚ) hk_ne hscaled
    rw [hdiv]
    exact isIntegralMatrix_map_int N

/-- For a nonempty rational orthogonal matrix `Q` and `0 < k`, if `x • Q` is an integer matrix
with all entries divisible by `k`, then `k ∣ x` and `level Q ∣ x / k` (`lemma:level-mod`). -/
theorem lemma_level_mod [Fintype V] [DecidableEq V] [Nonempty V] {Q : Matrix V V ℚ}
    (hO : Q ∈ Matrix.orthogonalGroup V ℚ) {x k : ℕ} (hk : 0 < k) {M : Matrix V V ℤ}
    (hM : (x : ℚ) • Q = M.map (Int.castRingHom ℚ)) (hdvd : ∀ i j, (k : ℤ) ∣ M i j) :
    k ∣ x ∧ level Q ∣ x / k := by
  have hkx : k ∣ x := by
    let i0 : V := Classical.arbitrary V
    have hQQT : (Q * Qᵀ) i0 i0 = 1 := by
      rw [(Matrix.mem_orthogonalGroup_iff (A := Q)).mp hO, Matrix.one_apply_eq]
    have hsumQ : ∑ j : V, Q i0 j ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using hQQT
    have hsum_int : ∑ j : V, M i0 j ^ 2 = (x : ℤ) ^ 2 := by
      apply Int.cast_injective (α := ℚ)
      calc
        ((∑ j : V, M i0 j ^ 2 : ℤ) : ℚ) = ∑ j : V, ((x : ℚ) * Q i0 j) ^ 2 := by
          simp only [Int.cast_sum, Int.cast_pow]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hij := congrFun (congrFun hM i0) j
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, eq_intCast] at hij
          rw [hij]
        _ = (x : ℚ) ^ 2 * ∑ j : V, Q i0 j ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ((x : ℤ) ^ 2 : ℚ) := by rw [hsumQ, mul_one]; norm_cast
    have hk2_int : (k : ℤ) ^ 2 ∣ (x : ℤ) ^ 2 := by
      rw [← hsum_int]
      exact Finset.dvd_sum fun j _ ↦ pow_dvd_pow_of_dvd (hdvd i0 j) 2
    have hk2_nat : k ^ 2 ∣ x ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hk2_int)
    let g := k.gcd x
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left x hk
    have hcop : Nat.Coprime (k / g) (x / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hk_mul : g * (k / g) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k x)
    have hx_mul : g * (x / g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_right k x)
    have hsq : g ^ 2 * (k / g) ^ 2 ∣ g ^ 2 * (x / g) ^ 2 := by
      simpa [← mul_pow, hk_mul, hx_mul] using hk2_nat
    have hsq' : (k / g) ^ 2 ∣ (x / g) ^ 2 :=
      Nat.dvd_of_mul_dvd_mul_left (pow_pos hg_pos 2) hsq
    have hdvd1 : k / g ∣ (x / g) * (x / g) :=
      dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (by simpa [sq] using hsq')
    have hkg : k / g ∣ x / g := hcop.dvd_of_dvd_mul_left hdvd1
    have h1 : k / g = 1 := Nat.dvd_one.mp (hcop.symm.gcd_eq_one ▸ Nat.dvd_gcd hkg dvd_rfl)
    have hkeqg : k = g := by rw [← hk_mul, h1, mul_one]
    exact hkeqg ▸ Nat.gcd_dvd_right k x
  exact ⟨hkx, lemma_level_mod_of_dvd hkx hM hdvd⟩

private lemma invFactor_last_smul_inv_isIntegralMatrix {n : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin n) ℤ} (hX : X.det ≠ 0) :
    IsIntegralMatrix ((X.invFactor (n - 1) : ℚ) • (X.map (Int.castRingHom ℚ))⁻¹) := by
  obtain ⟨L, R, d, hd_pos, hd_dvd, hSNF⟩ := Matrix.exists_smith_normal_form_of_det_ne_zero X hX
  let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hSNF_rect : (L : Matrix (Fin n) (Fin n) ℤ) * X * (R : Matrix (Fin n) (Fin n) ℤ) =
      Matrix.rectDiagonal n n d := by
    rw [Matrix.rectDiagonal_eq_diagonal]
    exact hSNF
  have hinv_eq : X.invFactor (n - 1) = d iLast :=
    Matrix.invFactor_eq_of_rect_smith_normal_form le_rfl le_rfl hd_pos hd_dvd hSNF_rect iLast
  let q : Fin n → ℤ := fun i ↦ d iLast / d i
  have hq (i : Fin n) : d i * q i = d iLast :=
    Int.mul_ediv_cancel' (hd_dvd (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.isLt)))
  let XQ := X.map (Int.castRingHom ℚ)
  let LQ := (L : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℚ)
  let RQ := (R : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℚ)
  let LinvQ := ((↑L⁻¹ : Matrix (Fin n) (Fin n) ℤ)).map (Int.castRingHom ℚ)
  let qQ := (Matrix.diagonal q).map (Int.castRingHom ℚ)
  have hLinv_mul : LinvQ * LQ = 1 := by
    dsimp only [LinvQ, LQ]
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul]
    simp
  have hmul_SNF : LQ * XQ * RQ = (Matrix.diagonal d).map (Int.castRingHom ℚ) := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M.map (Int.castRingHom ℚ)) hSNF
    simp only [← RingHom.mapMatrix_apply, map_mul] at h
    simpa only [RingHom.mapMatrix_apply] using h
  have hdiag : (Matrix.diagonal d).map (Int.castRingHom ℚ) * qQ =
      (d iLast : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [qQ, Matrix.mul_apply, Matrix.map_apply, eq_intCast, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply_eq, mul_one]
      rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [Matrix.diagonal_apply_ne _ hbi.symm])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
      simp only [Matrix.diagonal_apply_eq]
      exact_mod_cast hq i
    · simp only [qQ, Matrix.mul_apply, Matrix.map_apply, eq_intCast, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply_ne hij, mul_zero]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hbi : i = b
      · subst hbi; simp [Matrix.diagonal_apply_ne _ hij]
      · simp [Matrix.diagonal_apply_ne _ hbi]
  have hX_mul : XQ * (RQ * qQ * LQ) = (d iLast : ℚ) • 1 := by
    calc
      XQ * (RQ * qQ * LQ) = (LinvQ * LQ) * XQ * (RQ * qQ * LQ) := by
        rw [hLinv_mul, Matrix.one_mul]
      _ = LinvQ * ((LQ * XQ * RQ) * qQ) * LQ := by simp only [Matrix.mul_assoc]
      _ = LinvQ * ((d iLast : ℚ) • 1) * LQ := by rw [hmul_SNF, hdiag]
      _ = (d iLast : ℚ) • (LinvQ * LQ) := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = (d iLast : ℚ) • 1 := by rw [hLinv_mul]
  have hXQ_unit : IsUnit XQ.det := by
    have hdet : XQ.det = (X.det : ℚ) := by
      dsimp only [XQ]
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    rw [hdet]
    exact (Int.cast_ne_zero.mpr hX).isUnit
  have heq : (X.invFactor (n - 1) : ℚ) • XQ⁻¹ =
      (((R : Matrix (Fin n) (Fin n) ℤ) * Matrix.diagonal q *
        (L : Matrix (Fin n) (Fin n) ℤ)).map (Int.castRingHom ℚ)) := by
    rw [hinv_eq]
    calc
      (d iLast : ℚ) • XQ⁻¹ = XQ⁻¹ * ((d iLast : ℚ) • 1) := by
        rw [Matrix.mul_smul, Matrix.mul_one]
      _ = XQ⁻¹ * (XQ * (RQ * qQ * LQ)) := by rw [hX_mul]
      _ = RQ * qQ * LQ := Matrix.nonsing_inv_mul_cancel_left XQ _ hXQ_unit
      _ = _ := by
        dsimp only [RQ, qQ, LQ]
        simp only [← RingHom.mapMatrix_apply, map_mul]
  rw [heq]
  exact isIntegralMatrix_map_int _

/-- Left half of `lemma:dnq`: if `Q * X = Y` with `det X ≠ 0`, then
`level Q ∣ X.invFactor (n - 1)`. -/
theorem lemma_dnq_left {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℤ} (hX : X.det ≠ 0)
    {Q : Matrix (Fin n) (Fin n) ℚ}
    (hQXY : Q * X.map (Int.castRingHom ℚ) = Y.map (Int.castRingHom ℚ)) :
    (level Q : ℤ) ∣ X.invFactor (n - 1) := by
  by_cases hn : n = 0
  · subst hn
    rw [Matrix.invFactor_of_ge X X.snfRank_le_left]
    exact dvd_zero _
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hXQ_unit : IsUnit (X.map (Int.castRingHom ℚ)).det := by
      have hdet : (X.map (Int.castRingHom ℚ)).det = (X.det : ℚ) := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
      exact hdet ▸ (Int.cast_ne_zero.mpr hX).isUnit
    have hQ_eq : Q = Y.map (Int.castRingHom ℚ) * (X.map (Int.castRingHom ℚ))⁻¹ := by
      rw [← hQXY, Matrix.mul_nonsing_inv_cancel_right _ _ hXQ_unit]
    rw [intCast_level_dvd_iff, hQ_eq, ← Matrix.mul_smul]
    exact (isIntegralMatrix_map_int Y).mul (invFactor_last_smul_inv_isIntegralMatrix hn_pos hX)

/-- Right half of `lemma:dnq`: if `Q ∈ O_n(ℚ)` and `Q * X = Y` with `det Y ≠ 0`, then
`level Q ∣ Y.invFactor (n - 1)`. -/
theorem lemma_dnq_right {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℤ} (hY : Y.det ≠ 0)
    {Q : Matrix (Fin n) (Fin n) ℚ} (hO : Q ∈ Matrix.orthogonalGroup (Fin n) ℚ)
    (hQXY : Q * X.map (Int.castRingHom ℚ) = Y.map (Int.castRingHom ℚ)) :
    (level Q : ℤ) ∣ Y.invFactor (n - 1) := by
  have hQTQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (A := Q)).mp hO
  have hQTXY : Qᵀ * Y.map (Int.castRingHom ℚ) = X.map (Int.castRingHom ℚ) := by
    rw [← hQXY, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
  rw [← level_transpose Q]
  exact lemma_dnq_left hY hQTXY

/-- If `X, Y` are nonsingular integral matrices with `Q * X = Y` for `Q ∈ O_n(ℚ)`, then `level Q`
divides `gcd(d_n(X), d_n(Y))` (`lemma:dnq`, Qiu et al. 2023). -/
theorem lemma_dnq {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℤ} (hX : X.det ≠ 0) (hY : Y.det ≠ 0)
    {Q : Matrix (Fin n) (Fin n) ℚ} (hO : Q ∈ Matrix.orthogonalGroup (Fin n) ℚ)
    (hQXY : Q * X.map (Int.castRingHom ℚ) = Y.map (Int.castRingHom ℚ)) :
    (level Q : ℤ) ∣ (Int.gcd (X.invFactor (n - 1)) (Y.invFactor (n - 1)) : ℤ) :=
  Int.dvd_coe_gcd (lemma_dnq_left hX hQXY) (lemma_dnq_right hY hO hQXY)

end LevelDivisibility

end Papers.arxiv_2504_17278
