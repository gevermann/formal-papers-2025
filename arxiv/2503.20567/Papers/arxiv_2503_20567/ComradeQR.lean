module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Nicola Mastronardi, Marc Van Barel, Raf Vandebril, and Paul Van Dooren,
   "On computing the zeros of a class of Sobolev orthogonal polynomials",
   arXiv:2503.20567v1 (2025-03-26), https://arxiv.org/abs/2503.20567v1.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical definitions, theorems, and proofs formalized in Lean 4 with
   documented statement repairs; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Analysis.Matrix.SchurTriangular
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2503_20567.ComradeSymmetrization

/-!
# Lower Hessenberg Structure, Schur Forms, and Structure-Preserving QR Steps

This module formalizes lower Hessenberg matrices (`IsLowerHessenberg`), complex and real
Schur upper-triangularization for the symmetrized Sobolev comrade matrix `sobolevComradeC`,
a constructive `(n - 1)`-step Givens QR factorization of upper Hessenberg matrices over `ℝ`, the
transposed structure-preserving QR iteration (`lowerHessenbergQRStep` and
`comradeQRSeq`) that preserves lower Hessenberg form, symmetric-plus-rank-one
decomposition, and characteristic polynomial across all steps, and a concrete counterexample showing
that untransposed QR iteration destroys the lower Hessenberg structure of `sobolevComradeC 1 1 3`.

## Main declarations

* `IsLowerHessenberg`, `isLowerHessenberg_def`, `isLowerHessenberg_iff`,
  `isLowerHessenberg_iff_transpose`, `isUpperHessenberg_iff_transpose`,
  `isLowerHessenberg_fin_iff`, `isLowerHessenberg_zero`,
  `isLowerHessenberg_one`, `IsLowerTriangular.isLowerHessenberg`,
  `IsTridiagonal.isLowerHessenberg`, `IsUpperTriangular.mul_isUpperHessenberg`,
  `IsLowerHessenberg.mul_isLowerTriangular`, `isLowerHessenberg_sobolevX`,
  `isLowerHessenberg_sobolevComradeC`, `isUnit_sobolevComradeC`: lower Hessenberg
  predicate, transpose duality, product closure, and application to `sobolevX` and
  `sobolevComradeC`.
* `exists_complex_schur_sobolevComradeC`,
  `exists_orthogonal_conj_isUpperTriangular_iff_splits`,
  `not_exists_real_schur_sobolevComradeC_two`: complex unitary Schur form with root
  multiset identification, real orthogonal Schur splitting equivalence, and concrete real Schur
  obstruction at `n = 2, α = 2, κ = 2`.
* `hessenbergGivensPair`, `hessenbergGivensQ`, `hessenbergGivensR`,
  `hessenbergGivensQ_mem_orthogonalGroup`, `hessenbergGivensQ_transpose_mul`,
  `hessenbergGivensQ_isUpperHessenberg`, `hessenbergGivensR_isUpperTriangular`,
  `hessenbergGivensQ_eq_prod_givens`: constructive `(n - 1)`-step Givens QR factorization
  of real upper Hessenberg matrices.
* `lowerHessenbergQRStep`, `lowerHessenbergQRStep_isLowerHessenberg`,
  `charpoly_lowerHessenbergQRStep`, `lowerHessenbergQRStep_symm_add_vecMulVec`,
  `comradeQRSeq`, `comradeQRSymSeq`, `comradeQRLeftVecSeq`,
  `comradeQRRightVecSeq`, `comradeQRSeq_invariant`,
  `charpoly_comradeQRSeq_eq`: transposed structure-preserving QR step and multi-step
  invariant theorem for the comrade matrix `sobolevComradeC`.
* `not_isLowerHessenberg_untransposed_qr_sobolevComradeC_three`,
  `comradeQR_fin_three_witness`: untransposed QR counterexample and `n = 3, α = 1, κ = 1`
  non-vacuity witness.

## Source correspondence

* `Sobolev_hypergeometric_A.tex` (`arXiv:2503.20567v1`, lines
  827–873):
  - Lines 837–843 & Footnote 1 (real and complex Schur decomposition):
    `exists_complex_schur_sobolevComradeC`, `exists_orthogonal_conj_isUpperTriangular_iff_splits`,
    `not_exists_real_schur_sobolevComradeC_two`.
  - Lines 848–856 & Footnote 2 (lower Hessenberg form via transpose and `C_n` structure):
    `IsLowerHessenberg`, `isLowerHessenberg_iff_transpose`, `isLowerHessenberg_sobolevComradeC`,
    `hessenbergGivensQ`, `hessenbergGivensR`, `lowerHessenbergQRStep`,
    `not_isLowerHessenberg_untransposed_qr_sobolevComradeC_three`.
  - Lines 857–861 (structure preservation across QR iterations and Givens factorization):
    `hessenbergGivensQ_eq_prod_givens`, `lowerHessenbergQRStep_isLowerHessenberg`,
    `lowerHessenbergQRStep_symm_add_vecMulVec`, `comradeQRSeq_invariant`,
    `charpoly_comradeQRSeq_eq`, `comradeQR_fin_three_witness`.
-/

@[expose] public section

open Finset Matrix Polynomial
open scoped Nat

namespace Papers.«arxiv_2503_20567»

/-! ### Section 1: Lower Hessenberg Matrices and Structural Closure -/

section LowerHessenberg

/-- A square matrix `M` is *lower Hessenberg* if every entry strictly above the first superdiagonal
vanishes (`Order.succ i < j → M i j = 0`). -/
def IsLowerHessenberg {R m : Type*} [Zero R] [Preorder m] [SuccOrder m]
    (M : Matrix m m R) : Prop :=
  ∀ ⦃i j⦄, Order.succ i < j → M i j = 0

/-- Definitional unfolding of `IsLowerHessenberg`. -/
theorem isLowerHessenberg_def {R m : Type*} [Zero R] [Preorder m] [SuccOrder m]
    (M : Matrix m m R) :
    IsLowerHessenberg M ↔ ∀ ⦃i j⦄, Order.succ i < j → M i j = 0 :=
  Iff.rfl

/-- Simplification characterization of `IsLowerHessenberg`. -/
@[simp, grind =]
theorem isLowerHessenberg_iff {R m : Type*} [Zero R] [Preorder m] [SuccOrder m]
    {M : Matrix m m R} :
    IsLowerHessenberg M ↔ ∀ i j, Order.succ i < j → M i j = 0 :=
  Iff.rfl

/-- Transpose duality: `M` is lower Hessenberg if and only if `Mᵀ` is upper Hessenberg. -/
theorem isLowerHessenberg_iff_transpose {R m : Type*} [Zero R] [Preorder m] [SuccOrder m]
    (M : Matrix m m R) : IsLowerHessenberg M ↔ Mᵀ.IsUpperHessenberg := by
  rw [isLowerHessenberg_iff, isUpperHessenberg_iff]
  exact ⟨fun h i j hij ↦ h j i hij, fun h i j hij ↦ h hij⟩

/-- Transpose duality: `M` is upper Hessenberg if and only if `Mᵀ` is lower Hessenberg. -/
theorem isUpperHessenberg_iff_transpose {R m : Type*} [Zero R] [Preorder m] [SuccOrder m]
    (M : Matrix m m R) : M.IsUpperHessenberg ↔ IsLowerHessenberg Mᵀ := by
  rw [isLowerHessenberg_iff, isUpperHessenberg_iff]
  exact ⟨fun h i j hij ↦ h hij, fun h i j hij ↦ h j i hij⟩

/-- Coordinate characterization of `IsLowerHessenberg` on `Fin n`. -/
theorem isLowerHessenberg_fin_iff {R : Type*} [Zero R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} :
    IsLowerHessenberg M ↔ ∀ i j : Fin n, (i : ℕ) + 1 < j → M i j = 0 := by
  simp only [isLowerHessenberg_iff, Fin.orderSucc_lt_iff]

/-- The zero matrix is lower Hessenberg. -/
theorem isLowerHessenberg_zero {R m : Type*} [Zero R] [Preorder m] [SuccOrder m] :
    IsLowerHessenberg (0 : Matrix m m R) :=
  fun _ _ _ ↦ rfl

/-- The identity matrix is lower Hessenberg. -/
theorem isLowerHessenberg_one {R m : Type*} [Zero R] [One R] [DecidableEq m]
    [Preorder m] [SuccOrder m] :
    IsLowerHessenberg (1 : Matrix m m R) :=
  fun i _ hij ↦ one_apply_ne ((Order.le_succ i).trans_lt hij).ne

/-- Every lower-triangular matrix is lower Hessenberg. -/
theorem IsLowerTriangular.isLowerHessenberg {R m : Type*} [Zero R] [Preorder m] [SuccOrder m]
    {M : Matrix m m R} (h : M.IsLowerTriangular) : IsLowerHessenberg M :=
  fun i _ hij ↦ h ((Order.le_succ i).trans_lt hij)

/-- Every tridiagonal `Fin n × Fin n` matrix is lower Hessenberg. -/
theorem IsTridiagonal.isLowerHessenberg {R : Type*} [Zero R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (h : M.IsTridiagonal) : IsLowerHessenberg M :=
  isLowerHessenberg_fin_iff.mpr fun i j hij ↦ isTridiagonal_iff.mp h i j (Or.inl hij)

/-- Left multiplication by an upper-triangular matrix preserves upper Hessenberg structure. -/
theorem IsUpperTriangular.mul_isUpperHessenberg {R m : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype m] [LinearOrder m] [SuccOrder m] {U H : Matrix m m R}
    (hU : U.IsUpperTriangular) (hH : H.IsUpperHessenberg) :
    (U * H).IsUpperHessenberg := by
  rw [isUpperHessenberg_iff]
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases lt_or_ge k i with hki | hik
  · rw [hU hki, zero_mul]
  · rw [isUpperHessenberg_iff.mp hH (hij.trans_le hik), mul_zero]

/-- Right multiplication by a lower-triangular matrix preserves lower Hessenberg structure. -/
theorem IsLowerHessenberg.mul_isLowerTriangular {R m : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype m] [LinearOrder m] [SuccOrder m] {H L : Matrix m m R}
    (hH : IsLowerHessenberg H) (hL : L.IsLowerTriangular) :
    IsLowerHessenberg (H * L) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases lt_or_ge k j with hkj | hjk
  · rw [hL hkj, mul_zero]
  · rw [hH (hij.trans_le hjk), zero_mul]

/-- The Hessenberg-plus-spike matrix `sobolevX α κ n` is lower Hessenberg. -/
theorem isLowerHessenberg_sobolevX {K : Type*} [Field K] (α κ : K) (n : ℕ) :
    IsLowerHessenberg (sobolevX α κ n) :=
  isLowerHessenberg_fin_iff.mpr fun _ _ hij ↦ sobolevX_apply_zero_of_lt α κ hij

/-- The symmetrized comrade matrix `sobolevComradeC α κ n` is unconditionally lower Hessenberg. -/
theorem isLowerHessenberg_sobolevComradeC (α κ : ℝ) (n : ℕ) :
    IsLowerHessenberg (sobolevComradeC α κ n) := by
  rw [sobolevComradeC_def]
  by_cases hdet : (sobolevDiagScaling α κ n).det = 0
  · have hinv : (sobolevDiagScaling α κ n)⁻¹ = 0 := by
      rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]
    rw [hinv, Matrix.mul_zero]
    exact isLowerHessenberg_zero
  · have hdiag_ne : ∀ i : Fin n, sobolevDelta α κ i.1 ≠ 0 := by
      rw [sobolevDiagScaling_def, det_diagonal] at hdet
      exact fun i ↦ Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i)
    have hinv : (sobolevDiagScaling α κ n)⁻¹ =
        diagonal fun i : Fin n ↦ (sobolevDelta α κ i.1)⁻¹ := by
      refine inv_eq_right_inv ?_
      rw [sobolevDiagScaling_def, diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hdiag_ne i)]
      · simp [hij]
    rw [isLowerHessenberg_fin_iff]
    intro i j hij
    rw [hinv, sobolevDiagScaling_def, Matrix.mul_assoc, diagonal_mul, mul_diagonal]
    have hX : sobolevX α κ n i j = 0 :=
      (isLowerHessenberg_fin_iff.mp (isLowerHessenberg_sobolevX α κ n)) i j hij
    rw [hX, zero_mul, mul_zero]

/-- For `-1 < α` and `-1 < κ`, `sobolevComradeC α κ n` is invertible in `Matrix (Fin n) (Fin n) ℝ`.
-/
theorem isUnit_sobolevComradeC {α κ : ℝ} (hα : -1 < α) (hκ : -1 < κ) (n : ℕ) :
    IsUnit (sobolevComradeC α κ n) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_det_sobolevComradeC hα hκ n)

end LowerHessenberg

/-! ### Section 2: Complex and Real Schur Forms -/

section SchurForms

private lemma mem_orthogonalGroup_iff_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} :
    Q ∈ orthogonalGroup n ℝ ↔ Q ∈ unitaryGroup n ℝ := by
  rw [mem_orthogonalGroup_iff n ℝ]

private lemma star_eq_transpose_real {n : Type*} (Q : Matrix n n ℝ) : star Q = Qᵀ := by
  ext i j; simp [star_apply]

private lemma charpoly_transpose_mul_self_of_mem_orthogonalGroup {n : Type*}
    [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ)
    (A : Matrix n n ℝ) :
    (Qᵀ * A * Q).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff n ℝ).mp hQ,
    Matrix.one_mul]

/-- **Complex Schur upper-triangularization for `sobolevComradeC`**: for `-1 < α` and `-1 < κ`,
the complexified comrade matrix `C_ℂ = (sobolevComradeC α κ n).map Complex.ofReal` admits a unitary
matrix `Q ∈ unitaryGroup (Fin n) ℂ` such that `U = star Q * C_ℂ * Q` is upper triangular,
`C_ℂ = Q * U * star Q`, and the root multiset of `(sobolevHypergeometricPoly ℝ α κ n).map
Complex.ofRealHom` equals the diagonal multiset of `U`. -/
theorem exists_complex_schur_sobolevComradeC {α κ : ℝ} (hα : -1 < α) (hκ : -1 < κ)
    (n : ℕ) :
    ∃ Q ∈ unitaryGroup (Fin n) ℂ,
      let Cℂ := (sobolevComradeC α κ n).map Complex.ofReal
      let U := star Q * Cℂ * Q
      U.IsUpperTriangular ∧
        Cℂ = Q * U * star Q ∧
        ((sobolevHypergeometricPoly ℝ α κ n).map Complex.ofRealHom).roots =
          Finset.univ.val.map fun i : Fin n ↦ U i i := by
  let Cℂ : Matrix (Fin n) (Fin n) ℂ := (sobolevComradeC α κ n).map Complex.ofReal
  obtain ⟨Q, hQ, htri⟩ := exists_mem_unitaryGroup_isUpperTriangular Cℂ
  refine ⟨Q, hQ, htri, ?_, ?_⟩
  · change Cℂ = Q * (star Q * Cℂ * Q) * star Q
    calc Cℂ = (Q * star Q) * Cℂ * (Q * star Q) := by
          rw [mem_unitaryGroup_iff.mp hQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (star Q * Cℂ * Q) * star Q := by simp only [Matrix.mul_assoc]
  · have hroots := roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hQ htri
    rw [← hroots]
    have hCeq : Cℂ = (sobolevComradeC α κ n).map Complex.ofRealHom := rfl
    have hcp : Cℂ.charpoly =
        C (Complex.ofReal (((n ! : ℝ)⁻¹) * ∏ i : Fin n, sobolevRecA α κ i.1)) *
          (sobolevHypergeometricPoly ℝ α κ n).map Complex.ofRealHom := by
      rw [hCeq, Matrix.charpoly_map, charpoly_sobolevComradeC_eq hα hκ n, Polynomial.map_mul,
        map_C]
      rfl
    have hfac : ((n ! : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    have hprod : (∏ i : Fin n, sobolevRecA α κ i.1) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      have hi : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg i.1
      exact (sobolevRecA_ne_zero_iff α κ i.1).mpr ⟨by linarith, by linarith⟩
    have hne : Complex.ofReal (((n ! : ℝ)⁻¹) * ∏ i : Fin n, sobolevRecA α κ i.1) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero hfac hprod)
    rw [hcp, roots_C_mul _ hne]

/-- **Real Schur upper-triangularization criterion**: a real `n × n` matrix `A` is orthogonally
conjugate to an upper-triangular real matrix (`∃ Q ∈ orthogonalGroup (Fin n) ℝ,
(Qᵀ * A * Q).IsUpperTriangular`) if and only if `A.charpoly` splits over `ℝ`. -/
theorem exists_orthogonal_conj_isUpperTriangular_iff_splits {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (∃ Q ∈ orthogonalGroup (Fin n) ℝ, (Qᵀ * A * Q).IsUpperTriangular) ↔ A.charpoly.Splits := by
  constructor
  · rintro ⟨Q, hQ, htri⟩
    rw [← charpoly_transpose_mul_self_of_mem_orthogonalGroup hQ A,
      charpoly_of_isUpperTriangular _ htri]
    exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  · intro hsplits
    obtain ⟨Q, hQ, htri⟩ := exists_mem_unitaryGroup_isUpperTriangular_of_splits hsplits
    refine ⟨Q, mem_orthogonalGroup_iff_mem_unitaryGroup.mpr hQ, ?_⟩
    rwa [← star_eq_transpose_real]

/-- **Failure of real Schur upper-triangularization at `n = 2, α = 2, κ = 2`**: the characteristic
polynomial of `sobolevComradeC 2 2 2` is `(X - C 8) ^ 2 + C 8`, which has no real roots and hence
does not split over `ℝ`, so no `Q ∈ orthogonalGroup (Fin 2) ℝ` makes
`Qᵀ * sobolevComradeC 2 2 2 * Q` upper triangular. -/
theorem not_exists_real_schur_sobolevComradeC_two :
    (sobolevComradeC 2 2 2).charpoly = (X - C 8) ^ 2 + C 8 ∧
      ¬ (sobolevComradeC 2 2 2).charpoly.Splits ∧
      ¬ ∃ Q ∈ orthogonalGroup (Fin 2) ℝ,
        (Qᵀ * sobolevComradeC 2 2 2 * Q).IsUpperTriangular := by
  have hC : ∀ i j : Fin 2, sobolevComradeC 2 2 2 i j =
      if i = 0 then (if j = 0 then 9 else -9) else (if j = 0 then 1 else 7) := by
    intro i j
    rw [sobolevComradeC_apply (by norm_num) (by norm_num)]
    fin_cases i <;> fin_cases j <;> norm_num
  have hcp : (sobolevComradeC 2 2 2).charpoly = (X - C 8) ^ 2 + C 8 := by
    rw [charpoly, det_fin_two]
    simp only [Fin.isValue, charmatrix_apply_eq, charmatrix_apply_ne, ne_eq, zero_ne_one,
      not_false_eq_true, one_ne_zero, hC, ↓reduceIte, map_neg, map_one, map_ofNat]
    ring
  have hnosplit : ¬ (sobolevComradeC 2 2 2).charpoly.Splits := by
    intro hsp
    have hdeg : (sobolevComradeC 2 2 2).charpoly.degree ≠ 0 := by
      rw [degree_eq_natDegree (charpoly_monic _).ne_zero, charpoly_natDegree_eq_dim,
        Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr (by decide)
    obtain ⟨r, hr⟩ := hsp.exists_eval_eq_zero hdeg
    rw [hcp] at hr
    simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C] at hr
    nlinarith [sq_nonneg (r - 8)]
  refine ⟨hcp, hnosplit, ?_⟩
  rwa [exists_orthogonal_conj_isUpperTriangular_iff_splits]

end SchurForms

/-! ### Section 3: Constructive Givens QR Factorization of Upper Hessenberg Matrices -/

section GivensQR

private lemma givensMatrix_mul_apply_of_ne {n : ℕ} {p q i : Fin n} (hip : i ≠ p) (hiq : i ≠ q)
    (c s : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (givensMatrix p q c s * R) i j = R i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [givensMatrix_apply_of_ne_row hip hiq, ite_eq_left rfl, one_mul]
  · intro l _ hli
    rw [givensMatrix_apply_of_ne_row hip hiq, ite_eq_right (Ne.symm hli), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma givensMatrix_mul_apply_p {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (c s : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (givensMatrix p q c s * R) p j = c * R p j + s * R q j := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
  have hrest : ∑ l ∈ (Finset.univ.erase p).erase q, givensMatrix p q c s p l * R l j = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlp : l ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    have hlq : l ≠ q := (Finset.mem_erase.mp hl).1
    rw [givensMatrix_apply_of_ne_col hlp hlq, ite_eq_right hlp.symm, zero_mul]
  rw [hrest, add_zero, givensMatrix_apply_pp, givensMatrix_apply_pq hpq]

private lemma givensMatrix_mul_apply_q {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (c s : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (givensMatrix p q c s * R) q j = -s * R p j + c * R q j := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
  have hrest : ∑ l ∈ (Finset.univ.erase p).erase q, givensMatrix p q c s q l * R l j = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlp : l ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    have hlq : l ≠ q := (Finset.mem_erase.mp hl).1
    rw [givensMatrix_apply_of_ne_col hlp hlq, ite_eq_right hlq.symm, zero_mul]
  rw [hrest, add_zero, givensMatrix_apply_qp hpq, givensMatrix_apply_qq hpq, star_trivial,
    star_trivial]

private lemma mul_givensMatrix_transpose_apply_of_ne {n : ℕ} {p q j : Fin n} (hjp : j ≠ p)
    (hjq : j ≠ q) (c s : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (Q * (givensMatrix p q c s)ᵀ) i j = Q i j := by
  rw [← transpose_apply (Q * (givensMatrix p q c s)ᵀ) j i, transpose_mul, transpose_transpose,
    givensMatrix_mul_apply_of_ne hjp hjq, transpose_apply]

private lemma mul_givensMatrix_transpose_apply_p {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (c s : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (Q * (givensMatrix p q c s)ᵀ) i p = c * Q i p + s * Q i q := by
  rw [← transpose_apply (Q * (givensMatrix p q c s)ᵀ) p i, transpose_mul, transpose_transpose,
    givensMatrix_mul_apply_p hpq, transpose_apply, transpose_apply]

private lemma mul_givensMatrix_transpose_apply_q {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (c s : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (Q * (givensMatrix p q c s)ᵀ) i q = -s * Q i p + c * Q i q := by
  rw [← transpose_apply (Q * (givensMatrix p q c s)ᵀ) q i, transpose_mul, transpose_transpose,
    givensMatrix_mul_apply_q hpq, transpose_apply, transpose_apply]

/-- Constructive `k`-step Givens QR sweep on an `n × n` real matrix `H`, returning `(Q_k, R_k)`
after sequentially annihilating subdiagonal entries `(1, 0), ..., (k, k - 1)` for `k ≤ n - 1`. -/
noncomputable def hessenbergGivensPair {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ
  | 0 => (1, H)
  | k + 1 =>
    if hk : k + 1 < n then
      let qr := hessenbergGivensPair H k
      let p : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
      let q : Fin n := ⟨k + 1, hk⟩
      let c := givensCos (qr.2 p p) (qr.2 q p)
      let s := givensSin (qr.2 p p) (qr.2 q p)
      let G := givensMatrix p q c s
      (qr.1 * Gᵀ, G * qr.2)
    else hessenbergGivensPair H k

/-- Definitional expansion of `hessenbergGivensPair`. -/
theorem hessenbergGivensPair_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    hessenbergGivensPair H k =
      match k with
      | 0 => (1, H)
      | m + 1 =>
        if hk : m + 1 < n then
          let qr := hessenbergGivensPair H m
          let p : Fin n := ⟨m, Nat.lt_of_succ_lt hk⟩
          let q : Fin n := ⟨m + 1, hk⟩
          let c := givensCos (qr.2 p p) (qr.2 q p)
          let s := givensSin (qr.2 p p) (qr.2 q p)
          let G := givensMatrix p q c s
          (qr.1 * Gᵀ, G * qr.2)
        else hessenbergGivensPair H m := by
  cases k <;> rfl

/-- Base step of `hessenbergGivensPair`: `hessenbergGivensPair H 0 = (1, H)`. -/
@[simp, grind =]
theorem hessenbergGivensPair_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    hessenbergGivensPair H 0 = (1, H) := rfl

/-- Recursive step of `hessenbergGivensPair` for `k + 1 < n`. -/
theorem hessenbergGivensPair_succ_of_lt {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {k : ℕ} (hk : k + 1 < n) :
    hessenbergGivensPair H (k + 1) =
      let qr := hessenbergGivensPair H k
      let p : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
      let q : Fin n := ⟨k + 1, hk⟩
      let G := givensMatrix p q (givensCos (qr.2 p p) (qr.2 q p)) (givensSin (qr.2 p p) (qr.2 q p))
      (qr.1 * Gᵀ, G * qr.2) := by
  rw [hessenbergGivensPair_def]
  dsimp only
  rw [dite_eq_left hk]

/-- Orthogonal factor `Q` from the `(n - 1)`-step Givens QR sweep on `H`. -/
noncomputable def hessenbergGivensQ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hessenbergGivensPair H (n - 1)).1

/-- Definitional expansion of `hessenbergGivensQ`. -/
theorem hessenbergGivensQ_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    hessenbergGivensQ H = (hessenbergGivensPair H (n - 1)).1 := rfl

/-- Upper-triangular factor `R` from the `(n - 1)`-step Givens QR sweep on `H` (when `H` is
upper Hessenberg). -/
noncomputable def hessenbergGivensR {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hessenbergGivensPair H (n - 1)).2

/-- Definitional expansion of `hessenbergGivensR`. -/
theorem hessenbergGivensR_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    hessenbergGivensR H = (hessenbergGivensPair H (n - 1)).2 := rfl

private lemma givensMatrix_rot_mem_orthogonalGroup {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (a b : ℝ) :
    givensMatrix p q (givensCos a b) (givensSin a b) ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff_mem_unitaryGroup]
  exact givensMatrix_mem_unitaryGroup hpq (norm_sq_givensCos_add_norm_sq_givensSin a b)

private lemma givensMatrix_rot_transpose_mem_orthogonalGroup {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (a b : ℝ) :
    (givensMatrix p q (givensCos a b) (givensSin a b))ᵀ ∈ orthogonalGroup (Fin n) ℝ := by
  have hmem := givensMatrix_rot_mem_orthogonalGroup hpq a b
  rw [mem_orthogonalGroup_iff (Fin n) ℝ]
  simpa only [transpose_transpose] using (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hmem

private lemma hessenbergGivensPair_orth_and_mul {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (hessenbergGivensPair H k).1 ∈ orthogonalGroup (Fin n) ℝ ∧
      (hessenbergGivensPair H k).1ᵀ * H = (hessenbergGivensPair H k).2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    by_cases hm : m + 1 < n
    · rw [hessenbergGivensPair_succ_of_lt H hm]
      dsimp only
      set qr := hessenbergGivensPair H m
      set p : Fin n := ⟨m, Nat.lt_of_succ_lt hm⟩
      set q : Fin n := ⟨m + 1, hm⟩
      have hpq : p ≠ q := fun h ↦ by have := congrArg Fin.val h; dsimp only [p, q] at this; omega
      set G := givensMatrix p q (givensCos (qr.2 p p) (qr.2 q p)) (givensSin (qr.2 p p) (qr.2 q p))
      refine ⟨Submonoid.mul_mem _ ih.1 (givensMatrix_rot_transpose_mem_orthogonalGroup hpq _ _), ?_⟩
      rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ih.2]
    · rw [hessenbergGivensPair_def]
      dsimp only
      rw [dite_eq_right hm]
      exact ih

/-- For every `H : Matrix (Fin n) (Fin n) ℝ`, `hessenbergGivensQ H` lies in
`orthogonalGroup (Fin n) ℝ`. -/
theorem hessenbergGivensQ_mem_orthogonalGroup {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    hessenbergGivensQ H ∈ orthogonalGroup (Fin n) ℝ :=
  (hessenbergGivensPair_orth_and_mul H (n - 1)).1

/-- For every `H : Matrix (Fin n) (Fin n) ℝ`, `(hessenbergGivensQ H)ᵀ * H = hessenbergGivensR H`.
-/
theorem hessenbergGivensQ_transpose_mul {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    (hessenbergGivensQ H)ᵀ * H = hessenbergGivensR H :=
  (hessenbergGivensPair_orth_and_mul H (n - 1)).2

/-- Inductive invariant of the `k`-step Givens sweep on a real upper Hessenberg matrix `H` for
`k ≤ n - 1`: `R` stays upper Hessenberg, the first `k` columns of `R` are upper triangular, and
`Q` is upper Hessenberg on the first `k` columns and upper triangular on columns `≥ k`. -/
private lemma hessenbergGivensPair_invariant {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsUpperHessenberg) :
    ∀ k : ℕ, k ≤ n - 1 →
      let Q := (hessenbergGivensPair H k).1
      let R := (hessenbergGivensPair H k).2
      R.IsUpperHessenberg ∧
        (∀ i j : Fin n, j.1 < k → j.1 < i.1 → R i j = 0) ∧
        (∀ i j : Fin n, j.1 < k → j.1 + 1 < i.1 → Q i j = 0) ∧
        (∀ i j : Fin n, k ≤ j.1 → j.1 < i.1 → Q i j = 0) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨hH, fun _ _ h _ ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ h _ ↦ absurd h (Nat.not_lt_zero _), fun i j _ hji ↦ ?_⟩
    exact one_apply_ne (ne_of_gt hji)
  | succ m ih =>
    have hm_le : m ≤ n - 1 := Nat.le_of_succ_le hk
    have hm_lt : m + 1 < n := by omega
    obtain ⟨ih_R_hess, ih_R_tri, ih_Q_hess, ih_Q_tri⟩ := ih hm_le
    rw [hessenbergGivensPair_succ_of_lt H hm_lt]
    dsimp only
    set Q := (hessenbergGivensPair H m).1
    set R := (hessenbergGivensPair H m).2
    set p : Fin n := ⟨m, Nat.lt_of_succ_lt hm_lt⟩
    set q : Fin n := ⟨m + 1, hm_lt⟩
    have hpq : p ≠ q := fun h ↦ by have := congrArg Fin.val h; dsimp only [p, q] at this; omega
    set c := givensCos (R p p) (R q p)
    set s := givensSin (R p p) (R q p)
    set G := givensMatrix p q c s
    have hR'_hess : (G * R).IsUpperHessenberg := by
      rw [isUpperHessenberg_fin_iff]
      intro i j hij
      by_cases hip : i = p
      · subst hip
        rw [givensMatrix_mul_apply_p hpq]
        have hpj : R p j = 0 := (isUpperHessenberg_fin_iff.mp ih_R_hess) p j hij
        have hqj : R q j = 0 :=
          (isUpperHessenberg_fin_iff.mp ih_R_hess) q j (by dsimp only [p, q] at hij ⊢; omega)
        rw [hpj, hqj, mul_zero, mul_zero, add_zero]
      · by_cases hiq : i = q
        · subst hiq
          rw [givensMatrix_mul_apply_q hpq]
          have hj_lt_m : j.1 < m := by dsimp only [q] at hij; omega
          have hpj : R p j = 0 := ih_R_tri p j hj_lt_m hj_lt_m
          have hqj : R q j = 0 := (isUpperHessenberg_fin_iff.mp ih_R_hess) q j hij
          rw [hpj, hqj, mul_zero, mul_zero, add_zero]
        · rw [givensMatrix_mul_apply_of_ne hip hiq]
          exact (isUpperHessenberg_fin_iff.mp ih_R_hess) i j hij
    have hR'_tri : ∀ i j : Fin n, j.1 < m + 1 → j.1 < i.1 → (G * R) i j = 0 := by
      intro i j hjm hji
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjm) with hjm_lt | hjm_eq
      · by_cases hip : i = p
        · subst hip
          rw [givensMatrix_mul_apply_p hpq,
            ih_R_tri p j hjm_lt hjm_lt,
            ih_R_tri q j hjm_lt (by dsimp only [p, q]; omega), mul_zero, mul_zero, add_zero]
        · by_cases hiq : i = q
          · subst hiq
            rw [givensMatrix_mul_apply_q hpq,
              ih_R_tri p j hjm_lt (by dsimp only [p]; omega),
              ih_R_tri q j hjm_lt (by dsimp only [q]; omega), mul_zero, mul_zero, add_zero]
          · rw [givensMatrix_mul_apply_of_ne hip hiq]
            exact ih_R_tri i j hjm_lt hji
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hji) with hi_eq | hi_gt
        · have hj_eq_p : j = p := Fin.ext hjm_eq
          have hi_eq_q : i = q := Fin.ext (by dsimp only [q]; omega)
          subst hj_eq_p hi_eq_q
          rw [givensMatrix_mul_apply_q hpq]
          simpa only [star_trivial] using
            neg_star_givensSin_mul_add_star_givensCos_mul (R p p) (R q p)
        · exact (isUpperHessenberg_fin_iff.mp hR'_hess) i j (by omega)
    have hQ'_hess : ∀ i j : Fin n, j.1 < m + 1 → j.1 + 1 < i.1 → (Q * Gᵀ) i j = 0 := by
      intro i j hjm hij
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjm) with hjm_lt | hjm_eq
      · have hjp : j ≠ p := fun h ↦ by have := congrArg Fin.val h; dsimp only [p] at this; omega
        have hjq : j ≠ q := fun h ↦ by have := congrArg Fin.val h; dsimp only [q] at this; omega
        rw [mul_givensMatrix_transpose_apply_of_ne hjp hjq]
        exact ih_Q_hess i j hjm_lt hij
      · have hj_eq_p : j = p := Fin.ext hjm_eq
        subst hj_eq_p
        rw [mul_givensMatrix_transpose_apply_p hpq,
          ih_Q_tri i p (le_refl m) (by dsimp only [p] at hij ⊢; omega),
          ih_Q_tri i q (by dsimp only [q]; omega) (by dsimp only [p, q] at hij ⊢; omega),
          mul_zero, mul_zero, add_zero]
    have hQ'_tri : ∀ i j : Fin n, m + 1 ≤ j.1 → j.1 < i.1 → (Q * Gᵀ) i j = 0 := by
      intro i j hmj hji
      rcases eq_or_lt_of_le hmj with hmj_eq | hmj_gt
      · have hj_eq_q : j = q := Fin.ext hmj_eq.symm
        subst hj_eq_q
        rw [mul_givensMatrix_transpose_apply_q hpq,
          ih_Q_tri i p (le_refl m) (by dsimp only [p, q] at hji ⊢; omega),
          ih_Q_tri i q (by dsimp only [q]; omega) hji,
          mul_zero, mul_zero, add_zero]
      · have hjp : j ≠ p := fun h ↦ by have := congrArg Fin.val h; dsimp only [p] at this; omega
        have hjq : j ≠ q := fun h ↦ by have := congrArg Fin.val h; dsimp only [q] at this; omega
        rw [mul_givensMatrix_transpose_apply_of_ne hjp hjq]
        exact ih_Q_tri i j (by omega) hji
    exact ⟨hR'_hess, hR'_tri, hQ'_hess, hQ'_tri⟩

/-- When `H : Matrix (Fin n) (Fin n) ℝ` is upper Hessenberg, the Givens QR factor
`hessenbergGivensQ H` is also upper Hessenberg. -/
theorem hessenbergGivensQ_isUpperHessenberg {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsUpperHessenberg) : (hessenbergGivensQ H).IsUpperHessenberg := by
  obtain ⟨_, _, hQ_hess, _⟩ := hessenbergGivensPair_invariant hH (n - 1) le_rfl
  rw [hessenbergGivensQ_def, isUpperHessenberg_fin_iff]
  intro i j hij
  exact hQ_hess i j (by omega) hij

/-- When `H : Matrix (Fin n) (Fin n) ℝ` is upper Hessenberg, the Givens QR factor
`hessenbergGivensR H` is upper triangular. -/
theorem hessenbergGivensR_isUpperTriangular {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsUpperHessenberg) : (hessenbergGivensR H).IsUpperTriangular := by
  obtain ⟨_, hR_tri, _, _⟩ := hessenbergGivensPair_invariant hH (n - 1) le_rfl
  intro i j hij
  have hij_nat : j.1 < i.1 := hij
  exact hR_tri i j (by omega) hij_nat

private lemma hessenbergGivensPair_fst_eq_prod {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (m : ℕ) (hm : m ≤ n - 1),
      (hessenbergGivensPair H m).1 =
        (List.ofFn fun k : Fin m ↦
          (let R := (hessenbergGivensPair H k.1).2
           let p : Fin n := ⟨k.1, by have := k.isLt; omega⟩
           let q : Fin n := ⟨k.1 + 1, by have := k.isLt; omega⟩
           givensMatrix p q (givensCos (R p p) (R q p)) (givensSin (R p p) (R q p)))ᵀ).prod := by
  intro m hm
  induction m with
  | zero => simp
  | succ r ih =>
    have hr_lt : r + 1 < n := by omega
    rw [hessenbergGivensPair_succ_of_lt H hr_lt, List.ofFn_succ', List.concat_eq_append,
      List.prod_append, List.prod_singleton]
    dsimp only
    rw [ih (Nat.le_of_succ_le hm)]
    rfl

/-- `hessenbergGivensQ H` factors as the ordered product of `n - 1` planar Givens rotation
transposes, each belonging to `orthogonalGroup (Fin n) ℝ`. -/
theorem hessenbergGivensQ_eq_prod_givens {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    hessenbergGivensQ H =
      (List.ofFn fun k : Fin (n - 1) ↦
        (let R := (hessenbergGivensPair H k.1).2
         let p : Fin n := ⟨k.1, by have := k.isLt; omega⟩
         let q : Fin n := ⟨k.1 + 1, by have := k.isLt; omega⟩
         givensMatrix p q (givensCos (R p p) (R q p)) (givensSin (R p p) (R q p)))ᵀ).prod :=
  hessenbergGivensPair_fst_eq_prod H (n - 1) le_rfl

/-- Each Givens rotation transpose factor appearing in `hessenbergGivensQ_eq_prod_givens` belongs
to `orthogonalGroup (Fin n) ℝ`. -/
theorem hessenbergGivensStep_transpose_mem_orthogonalGroup {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (k : Fin (n - 1)) :
    (let R := (hessenbergGivensPair H k.1).2
     let p : Fin n := ⟨k.1, by have := k.isLt; omega⟩
     let q : Fin n := ⟨k.1 + 1, by have := k.isLt; omega⟩
     givensMatrix p q (givensCos (R p p) (R q p)) (givensSin (R p p) (R q p)))ᵀ ∈
      orthogonalGroup (Fin n) ℝ := by
  dsimp only
  have hpq : (⟨k.1, by have := k.isLt; omega⟩ : Fin n) ≠
      ⟨k.1 + 1, by have := k.isLt; omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp only at this; omega
  exact givensMatrix_rot_transpose_mem_orthogonalGroup hpq _ _

/-- Equality in `orthogonalGroup (Fin n) ℝ`: `hessenbergGivensQ H` equals the ordered product of
the `n - 1` Givens rotation transposes as elements of `orthogonalGroup (Fin n) ℝ`. -/
theorem hessenbergGivensQ_orthogonalGroup_eq_prod {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    (⟨hessenbergGivensQ H, hessenbergGivensQ_mem_orthogonalGroup H⟩ :
        orthogonalGroup (Fin n) ℝ) =
      (List.ofFn fun k : Fin (n - 1) ↦
        ⟨(let R := (hessenbergGivensPair H k.1).2
          let p : Fin n := ⟨k.1, by have := k.isLt; omega⟩
          let q : Fin n := ⟨k.1 + 1, by have := k.isLt; omega⟩
          givensMatrix p q (givensCos (R p p) (R q p)) (givensSin (R p p) (R q p)))ᵀ,
          hessenbergGivensStep_transpose_mem_orthogonalGroup H k⟩).prod := by
  ext i j
  rw [SubmonoidClass.coe_list_prod, List.map_ofFn]
  exact congrFun (congrFun (hessenbergGivensQ_eq_prod_givens H) i) j

end GivensQR

/-! ### Section 4: Transposed Structure-Preserving QR Step and Comrade QR Iteration -/

section StructurePreservingQR

/-- One transposed QR similarity step `Qᵀ * A * Q` on `A : Matrix (Fin n) (Fin n) ℝ`, where
`Q = hessenbergGivensQ Aᵀ` comes from the `(n - 1)`-step Givens QR factorization of `Aᵀ`. -/
noncomputable def lowerHessenbergQRStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let Q := hessenbergGivensQ Aᵀ
  Qᵀ * A * Q

/-- Definitional expansion of `lowerHessenbergQRStep`. -/
theorem lowerHessenbergQRStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    lowerHessenbergQRStep A =
      let Q := hessenbergGivensQ Aᵀ
      Qᵀ * A * Q := rfl

/-- Applying `lowerHessenbergQRStep` preserves lower Hessenberg structure. -/
theorem lowerHessenbergQRStep_isLowerHessenberg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsLowerHessenberg A) : IsLowerHessenberg (lowerHessenbergQRStep A) := by
  have hAt : Aᵀ.IsUpperHessenberg := (isLowerHessenberg_iff_transpose A).mp hA
  have hQ : (hessenbergGivensQ Aᵀ).IsUpperHessenberg := hessenbergGivensQ_isUpperHessenberg hAt
  have hR : (hessenbergGivensR Aᵀ).IsUpperTriangular := hessenbergGivensR_isUpperTriangular hAt
  rw [isLowerHessenberg_iff_transpose, lowerHessenbergQRStep_def]
  dsimp only
  rw [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
    hessenbergGivensQ_transpose_mul]
  exact IsUpperTriangular.mul_isUpperHessenberg hR hQ

/-- `lowerHessenbergQRStep` preserves the characteristic polynomial. -/
theorem charpoly_lowerHessenbergQRStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (lowerHessenbergQRStep A).charpoly = A.charpoly :=
  charpoly_transpose_mul_self_of_mem_orthogonalGroup (hessenbergGivensQ_mem_orthogonalGroup Aᵀ) A

/-- `lowerHessenbergQRStep` preserves the determinant. -/
theorem det_lowerHessenbergQRStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (lowerHessenbergQRStep A).det = A.det := by
  rw [lowerHessenbergQRStep_def]; dsimp only
  rw [det_mul, det_mul, mul_right_comm, ← det_mul,
    (mem_orthogonalGroup_iff' (Fin n) ℝ).mp (hessenbergGivensQ_mem_orthogonalGroup Aᵀ),
    det_one, one_mul]

private lemma transpose_mul_add_vecMulVec_mul {R m n : Type*} [Fintype m] [CommRing R]
    (Q : Matrix m n R) (S : Matrix m m R) (u v : m → R) :
    Qᵀ * (S + vecMulVec u v) * Q = Qᵀ * S * Q + vecMulVec (Qᵀ *ᵥ u) (Qᵀ *ᵥ v) := by
  rw [Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul]
  simp_rw [← mulVec_transpose]

private lemma isSymm_transpose_mul_mul {R m n : Type*} [Fintype m] [CommSemiring R]
    {S : Matrix m m R} (hS : S.IsSymm) (Q : Matrix m n R) :
    (Qᵀ * S * Q).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

/-- Applying `lowerHessenbergQRStep` to a symmetric-plus-rank-one matrix `S + vecMulVec u v`
produces `(Qᵀ * S * Q) + vecMulVec (Qᵀ *ᵥ u) (Qᵀ *ᵥ v)` with `Qᵀ * S * Q` symmetric. -/
theorem lowerHessenbergQRStep_symm_add_vecMulVec {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (u v : Fin n → ℝ) :
    let Q := hessenbergGivensQ (S + vecMulVec u v)ᵀ
    lowerHessenbergQRStep (S + vecMulVec u v) =
        Qᵀ * S * Q + vecMulVec (Qᵀ *ᵥ u) (Qᵀ *ᵥ v) ∧
      (Qᵀ * S * Q).IsSymm :=
  ⟨transpose_mul_add_vecMulVec_mul _ S u v, isSymm_transpose_mul_mul hS _⟩

/-- The `k`-th iterate `C_n^(k)` of the transposed structure-preserving QR algorithm initialized at
`sobolevComradeC α κ n`. -/
noncomputable def comradeQRSeq (α κ : ℝ) (n : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => sobolevComradeC α κ n
  | k + 1 => lowerHessenbergQRStep (comradeQRSeq α κ n k)

/-- Definitional expansion of `comradeQRSeq`. -/
theorem comradeQRSeq_def (α κ : ℝ) (n k : ℕ) :
    comradeQRSeq α κ n k =
      match k with
      | 0 => sobolevComradeC α κ n
      | m + 1 => lowerHessenbergQRStep (comradeQRSeq α κ n m) := by cases k <;> rfl

/-- Initial iterate `comradeQRSeq α κ n 0 = sobolevComradeC α κ n`. -/
@[simp, grind =]
theorem comradeQRSeq_zero (α κ : ℝ) (n : ℕ) : comradeQRSeq α κ n 0 = sobolevComradeC α κ n := rfl

/-- Step relation `comradeQRSeq α κ n (k + 1) = lowerHessenbergQRStep (comradeQRSeq α κ n k)`. -/
@[simp, grind =]
theorem comradeQRSeq_succ (α κ : ℝ) (n k : ℕ) :
    comradeQRSeq α κ n (k + 1) = lowerHessenbergQRStep (comradeQRSeq α κ n k) := rfl

/-- The `k`-th symmetric part `T_n^(k)` tracked alongside `comradeQRSeq α κ n k`. -/
noncomputable def comradeQRSymSeq (α κ : ℝ) (n : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => sobolevSymTridiagT α κ n
  | k + 1 =>
    let Q := hessenbergGivensQ (comradeQRSeq α κ n k)ᵀ
    Qᵀ * comradeQRSymSeq α κ n k * Q

/-- Definitional expansion of `comradeQRSymSeq`. -/
theorem comradeQRSymSeq_def (α κ : ℝ) (n k : ℕ) :
    comradeQRSymSeq α κ n k =
      match k with
      | 0 => sobolevSymTridiagT α κ n
      | m + 1 =>
        let Q := hessenbergGivensQ (comradeQRSeq α κ n m)ᵀ
        Qᵀ * comradeQRSymSeq α κ n m * Q := by cases k <;> rfl

/-- Initial symmetric matrix `comradeQRSymSeq α κ n 0 = sobolevSymTridiagT α κ n`. -/
@[simp, grind =]
theorem comradeQRSymSeq_zero (α κ : ℝ) (n : ℕ) :
    comradeQRSymSeq α κ n 0 = sobolevSymTridiagT α κ n := rfl

/-- Step relation for `comradeQRSymSeq`. -/
@[simp, grind =]
theorem comradeQRSymSeq_succ (α κ : ℝ) (n k : ℕ) :
    comradeQRSymSeq α κ n (k + 1) =
      let Q := hessenbergGivensQ (comradeQRSeq α κ n k)ᵀ
      Qᵀ * comradeQRSymSeq α κ n k * Q := rfl

/-- The `k`-th left rank-one spike vector `u^(k)` tracked alongside `comradeQRSeq α κ n k`. -/
noncomputable def comradeQRLeftVecSeq (α κ : ℝ) (n : ℕ) : ℕ → (Fin n → ℝ)
  | 0 => sobolevSpikeW α κ n
  | k + 1 => (hessenbergGivensQ (comradeQRSeq α κ n k)ᵀ)ᵀ *ᵥ comradeQRLeftVecSeq α κ n k

/-- Definitional expansion of `comradeQRLeftVecSeq`. -/
theorem comradeQRLeftVecSeq_def (α κ : ℝ) (n k : ℕ) :
    comradeQRLeftVecSeq α κ n k =
      match k with
      | 0 => sobolevSpikeW α κ n
      | m + 1 => (hessenbergGivensQ (comradeQRSeq α κ n m)ᵀ)ᵀ *ᵥ
          comradeQRLeftVecSeq α κ n m := by cases k <;> rfl

/-- Initial left rank-one vector `comradeQRLeftVecSeq α κ n 0 = sobolevSpikeW α κ n`. -/
@[simp, grind =]
theorem comradeQRLeftVecSeq_zero (α κ : ℝ) (n : ℕ) :
    comradeQRLeftVecSeq α κ n 0 = sobolevSpikeW α κ n := rfl

/-- Step relation for `comradeQRLeftVecSeq`. -/
@[simp, grind =]
theorem comradeQRLeftVecSeq_succ (α κ : ℝ) (n k : ℕ) :
    comradeQRLeftVecSeq α κ n (k + 1) =
      (hessenbergGivensQ (comradeQRSeq α κ n k)ᵀ)ᵀ *ᵥ comradeQRLeftVecSeq α κ n k := rfl

/-- The `k`-th right rank-one vector `v^(k)` tracked alongside `comradeQRSeq α κ n k`. -/
noncomputable def comradeQRRightVecSeq (α κ : ℝ) (n : ℕ) : ℕ → (Fin n → ℝ)
  | 0 => fun j ↦ if j.1 = 0 then 1 else 0
  | k + 1 => (hessenbergGivensQ (comradeQRSeq α κ n k)ᵀ)ᵀ *ᵥ comradeQRRightVecSeq α κ n k

/-- Definitional expansion of `comradeQRRightVecSeq`. -/
theorem comradeQRRightVecSeq_def (α κ : ℝ) (n k : ℕ) :
    comradeQRRightVecSeq α κ n k =
      match k with
      | 0 => fun j ↦ if j.1 = 0 then 1 else 0
      | m + 1 => (hessenbergGivensQ (comradeQRSeq α κ n m)ᵀ)ᵀ *ᵥ
          comradeQRRightVecSeq α κ n m := by cases k <;> rfl

/-- Initial right rank-one vector `comradeQRRightVecSeq α κ n 0 = e_0`. -/
@[simp, grind =]
theorem comradeQRRightVecSeq_zero (α κ : ℝ) (n : ℕ) :
    comradeQRRightVecSeq α κ n 0 = fun j ↦ if j.1 = 0 then 1 else 0 := rfl

/-- Step relation for `comradeQRRightVecSeq`. -/
@[simp, grind =]
theorem comradeQRRightVecSeq_succ (α κ : ℝ) (n k : ℕ) :
    comradeQRRightVecSeq α κ n (k + 1) =
      (hessenbergGivensQ (comradeQRSeq α κ n k)ᵀ)ᵀ *ᵥ comradeQRRightVecSeq α κ n k := rfl

/-- **Multi-step QR structural invariant**: for `-1 ≤ α` and `-1 ≤ κ`, every iterate
`comradeQRSeq α κ n k` decomposes as `comradeQRSymSeq α κ n k + vecMulVec
(comradeQRLeftVecSeq α κ n k) (comradeQRRightVecSeq α κ n k)` with `comradeQRSymSeq α κ n k`
symmetric, remains lower Hessenberg, and preserves `(sobolevComradeC α κ n).charpoly`. -/
theorem comradeQRSeq_invariant {α κ : ℝ} (hα : -1 ≤ α) (hκ : -1 ≤ κ) (n k : ℕ) :
    comradeQRSeq α κ n k =
        comradeQRSymSeq α κ n k +
          vecMulVec (comradeQRLeftVecSeq α κ n k) (comradeQRRightVecSeq α κ n k) ∧
      (comradeQRSymSeq α κ n k).IsSymm ∧
      IsLowerHessenberg (comradeQRSeq α κ n k) ∧
      (comradeQRSeq α κ n k).charpoly = (sobolevComradeC α κ n).charpoly := by
  induction k with
  | zero =>
    exact ⟨sobolevComradeC_eq_symTridiagT_add_rankOne hα hκ n,
      isSymm_sobolevSymTridiagT α κ n,
      isLowerHessenberg_sobolevComradeC α κ n,
      rfl⟩
  | succ m ih =>
    rcases ih with ⟨ih_dec, ih_symm, ih_hess, ih_cp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [comradeQRSeq_succ, lowerHessenbergQRStep_def]
      dsimp only
      set Q := hessenbergGivensQ (comradeQRSeq α κ n m)ᵀ
      calc Qᵀ * comradeQRSeq α κ n m * Q
          = Qᵀ * (comradeQRSymSeq α κ n m +
              vecMulVec (comradeQRLeftVecSeq α κ n m) (comradeQRRightVecSeq α κ n m)) * Q := by
            rw [ih_dec]
        _ = Qᵀ * comradeQRSymSeq α κ n m * Q +
              vecMulVec (Qᵀ *ᵥ comradeQRLeftVecSeq α κ n m)
                (Qᵀ *ᵥ comradeQRRightVecSeq α κ n m) :=
            transpose_mul_add_vecMulVec_mul Q _ _ _
        _ = comradeQRSymSeq α κ n (m + 1) +
              vecMulVec (comradeQRLeftVecSeq α κ n (m + 1))
                (comradeQRRightVecSeq α κ n (m + 1)) := rfl
    · rw [comradeQRSymSeq_succ]
      exact isSymm_transpose_mul_mul ih_symm _
    · rw [comradeQRSeq_succ]
      exact lowerHessenbergQRStep_isLowerHessenberg ih_hess
    · rw [comradeQRSeq_succ, charpoly_lowerHessenbergQRStep, ih_cp]

/-- For `-1 < α` and `-1 < κ`, every QR iterate `comradeQRSeq α κ n k` has characteristic
polynomial proportional to `sobolevHypergeometricPoly ℝ α κ n`. -/
theorem charpoly_comradeQRSeq_eq {α κ : ℝ} (hα : -1 < α) (hκ : -1 < κ) (n k : ℕ) :
    (comradeQRSeq α κ n k).charpoly =
      C (((n ! : ℝ)⁻¹) * ∏ i : Fin n, sobolevRecA α κ i.1) *
        sobolevHypergeometricPoly ℝ α κ n := by
  rw [(comradeQRSeq_invariant hα.le hκ.le n k).2.2.2]
  exact charpoly_sobolevComradeC_eq hα hκ n

end StructurePreservingQR

/-! ### Section 5: Untransposed QR Counterexample and Non-Vacuity Witness -/

section CounterexampleAndWitness

/-- **Untransposed QR destroys lower Hessenberg structure**: for every orthogonal QR factorization
`sobolevComradeC 1 1 3 = Q * R` with `Q ∈ orthogonalGroup (Fin 3) ℝ` and `R.IsUpperTriangular`,
the `(0, 2)` entry of `Qᵀ * sobolevComradeC 1 1 3 * Q` is nonzero, so the untransposed QR iterate
is not lower Hessenberg. -/
theorem not_isLowerHessenberg_untransposed_qr_sobolevComradeC_three
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R.IsUpperTriangular)
    (hQR : sobolevComradeC 1 1 3 = Q * R) :
    (Qᵀ * sobolevComradeC 1 1 3 * Q) 0 2 ≠ 0 ∧
      ¬ IsLowerHessenberg (Qᵀ * sobolevComradeC 1 1 3 * Q) := by
  obtain ⟨_, hCmat, _, _, hdetC, _⟩ := sobolevComrade_fin_three_witness
  have hC : ∀ i j : Fin 3, sobolevComradeC 1 1 3 i j =
      if i = 0 then if j = 0 then 4 else if j = 1 then -4 else 0
      else if i = 1 then if j = 0 then -1 / 2 else if j = 1 then 5 else -3
      else if j = 0 then 1 / 2 else if j = 1 then -3 else 7 := fun i j ↦ by
    rw [hCmat]; fin_cases i <;> fin_cases j <;> rfl
  have hR00_ne : R 0 0 ≠ 0 := by
    have hdet_mul := congrArg Matrix.det hQR
    rw [hdetC, det_mul, det_of_isUpperTriangular hR, Fin.prod_univ_three] at hdet_mul
    intro h0; rw [h0, zero_mul, zero_mul, mul_zero] at hdet_mul; norm_num at hdet_mul
  have hQ_col0 : ∀ i : Fin 3, Q i 0 = (R 0 0)⁻¹ * sobolevComradeC 1 1 3 i 0 := fun i ↦ by
    have hi := congrFun (congrFun hQR i) 0
    rw [Matrix.mul_apply, Fin.sum_univ_three, hR (by decide : (0 : Fin 3) < 1),
      hR (by decide : (0 : Fin 3) < 2), mul_zero, mul_zero, add_zero, add_zero] at hi
    calc Q i 0 = (R 0 0)⁻¹ * (Q i 0 * R 0 0) := by field_simp [hR00_ne]
      _ = (R 0 0)⁻¹ * sobolevComradeC 1 1 3 i 0 := by rw [← hi]
  have hQQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ
  have h02_orth : (Qᵀ * Q) 0 2 = 0 := by rw [hQQ]; rfl
  have h12_orth : (Qᵀ * Q) 1 2 = 0 := by rw [hQQ]; rfl
  have h22_orth : (Qᵀ * Q) 2 2 = 1 := by rw [hQQ]; rfl
  have hlin1 : 4 * Q 0 2 - (1 / 2 : ℝ) * Q 1 2 + (1 / 2 : ℝ) * Q 2 2 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h02_orth
    simp only [transpose_apply, hQ_col0, hC, Fin.isValue, ↓reduceIte, one_ne_zero,
      Fin.reduceEq] at h02_orth
    have hmul := congrArg (R 0 0 * ·) h02_orth
    rw [mul_zero] at hmul
    have heq : R 0 0 * ((R 0 0)⁻¹ * 4 * Q 0 2 + (R 0 0)⁻¹ * (-1 / 2) * Q 1 2 +
        (R 0 0)⁻¹ * (1 / 2) * Q 2 2) =
        4 * Q 0 2 - (1 / 2 : ℝ) * Q 1 2 + (1 / 2 : ℝ) * Q 2 2 := by
      field_simp [hR00_ne]; ring
    linarith
  have hC1_orth : ∑ i : Fin 3, sobolevComradeC 1 1 3 i 1 * Q i 2 = 0 := by
    have hcol1 : ∀ i : Fin 3, sobolevComradeC 1 1 3 i 1 =
        Q i 0 * R 0 1 + Q i 1 * R 1 1 := fun i ↦ by
      have hi := congrFun (congrFun hQR i) 1
      rw [Matrix.mul_apply, Fin.sum_univ_three, hR (by decide : (1 : Fin 3) < 2),
        mul_zero, add_zero] at hi
      exact hi
    simp_rw [hcol1]
    rw [Fin.sum_univ_three]
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h02_orth h12_orth
    simp only [transpose_apply] at h02_orth h12_orth
    calc (Q 0 0 * R 0 1 + Q 0 1 * R 1 1) * Q 0 2 +
          (Q 1 0 * R 0 1 + Q 1 1 * R 1 1) * Q 1 2 +
          (Q 2 0 * R 0 1 + Q 2 1 * R 1 1) * Q 2 2
        = R 0 1 * (Q 0 0 * Q 0 2 + Q 1 0 * Q 1 2 + Q 2 0 * Q 2 2) +
          R 1 1 * (Q 0 1 * Q 0 2 + Q 1 1 * Q 1 2 + Q 2 1 * Q 2 2) := by ring
      _ = 0 := by rw [h02_orth, h12_orth, mul_zero, mul_zero, add_zero]
  have hlin2 : -4 * Q 0 2 + 5 * Q 1 2 - 3 * Q 2 2 = 0 := by
    rw [Fin.sum_univ_three] at hC1_orth
    simp only [hC, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq] at hC1_orth
    linarith
  have hQ12 : Q 1 2 = -10 * Q 0 2 := by linarith
  have hQ22 : Q 2 2 = -18 * Q 0 2 := by linarith
  have hQ02_ne : Q 0 2 ≠ 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h22_orth
    simp only [transpose_apply, hQ12, hQ22] at h22_orth
    intro h0; rw [h0] at h22_orth; norm_num at h22_orth
  have hentry : (Qᵀ * sobolevComradeC 1 1 3 * Q) 0 2 = (R 0 0)⁻¹ * Q 0 2 * (253 / 2) := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, hQ_col0, hC, hQ12, hQ22,
      Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
    ring
  have hne : (Qᵀ * sobolevComradeC 1 1 3 * Q) 0 2 ≠ 0 := by
    rw [hentry]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero hR00_ne) hQ02_ne) (by norm_num)
  exact ⟨hne, fun hhess ↦ hne ((isLowerHessenberg_fin_iff.mp hhess) 0 2 (by decide))⟩

/-- Concrete positive non-vacuity witness at `n = 3, α = 1, κ = 1`: both the first QR step
`lowerHessenbergQRStep (sobolevComradeC 1 1 3)` and the second iterate `comradeQRSeq 1 1 3 2`
preserve lower Hessenberg form, the symmetric-plus-rank-one decomposition, the characteristic
polynomial, and determinant `96`. -/
theorem comradeQR_fin_three_witness :
    IsLowerHessenberg (lowerHessenbergQRStep (sobolevComradeC 1 1 3)) ∧
      (lowerHessenbergQRStep (sobolevComradeC 1 1 3)).det = 96 ∧
      IsLowerHessenberg (comradeQRSeq 1 1 3 2) ∧
      comradeQRSeq 1 1 3 2 =
        comradeQRSymSeq 1 1 3 2 +
          vecMulVec (comradeQRLeftVecSeq 1 1 3 2) (comradeQRRightVecSeq 1 1 3 2) ∧
      (comradeQRSymSeq 1 1 3 2).IsSymm ∧
      (comradeQRSeq 1 1 3 2).charpoly = (sobolevComradeC 1 1 3).charpoly ∧
      (comradeQRSeq 1 1 3 2).det = 96 := by
  obtain ⟨_, _, _, _, hdetC, _⟩ := sobolevComrade_fin_three_witness
  obtain ⟨hdec2, hsym2, hhess2, hcp2⟩ := comradeQRSeq_invariant (α := 1) (κ := 1)
    (by norm_num) (by norm_num) 3 2
  have hstep_hess : IsLowerHessenberg (lowerHessenbergQRStep (sobolevComradeC 1 1 3)) :=
    lowerHessenbergQRStep_isLowerHessenberg (isLowerHessenberg_sobolevComradeC 1 1 3)
  have hstep_det : (lowerHessenbergQRStep (sobolevComradeC 1 1 3)).det = 96 := by
    rw [det_lowerHessenbergQRStep, hdetC]
  have hdet2 : (comradeQRSeq 1 1 3 2).det = 96 := by
    rw [comradeQRSeq_succ, det_lowerHessenbergQRStep, comradeQRSeq_succ, det_lowerHessenbergQRStep,
      comradeQRSeq_zero, hdetC]
  exact ⟨hstep_hess, hstep_det, hhess2, hdec2, hsym2, hcp2, hdet2⟩

end CounterexampleAndWitness

end Papers.«arxiv_2503_20567»
