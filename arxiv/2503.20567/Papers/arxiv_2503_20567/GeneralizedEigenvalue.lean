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

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_2503_20567.HypergeometricPoly

/-!
# Matrix Pencil and Hessenberg-Plus-Spike Reduction for Sobolev Hypergeometric Polynomials

This module formalizes the generalized and classical eigenvalue formulations for the zeros of
the Sobolev hypergeometric polynomials $\mathfrak{L}_n(x)$ over a field `K`. Writing the
four-term recurrence in matrix form yields the lower-Hessenberg and lower-bidiagonal pencil
`(sobolevA α κ n, sobolevB K n)` and its augmented rectangular form
`(sobolevRectA α κ n, sobolevRectB K n)`, proving that roots of $\mathfrak{L}_n$ coincide
with generalized eigenvalues of the pencil. Inverting a general lower-bidiagonal matrix
explicitly gives $B_n^{-1} = D_n^{-1} M_n$ over characteristic-zero fields, transforming the
pencil into the Hessenberg-plus-spike matrix $X_n = B_n^{-1} A_n$ whose characteristic
polynomial is proportional to $\mathfrak{L}_n$.

## Main declarations

* `sobolevA`, `sobolevB`, `sobolevRectA`, `sobolevRectB`,
  `sobolevPolyVec`, `sobolevPolyVecPoly`: square and rectangular recurrence
  matrices and polynomial vectors.
* `pencil_mulVec_sobolevPolyVecPoly`, `pencil_mulVec_sobolevPolyVec`,
  `rectPencil_mulVec_sobolevPolyVec`,
  `eval_sobolevHypergeometricPoly_eq_zero_iff_exists_isPencilEigenpair`,
  `eval_sobolevHypergeometricPoly_eq_zero_iff_det_pencil`: matrix-form four-term
  recurrence identities and generalized eigenvalue characterizations.
* `lowerBidiag`, `lowerBidiagInv`, `lowerBidiag_mul_lowerBidiagInv`,
  `lowerBidiagInv_mul_lowerBidiag`, `lowerBidiag_inv_eq`: general lower-bidiagonal
  matrix and explicit inverse `M⁻¹ * N`.
* `sobolevDiagD`, `sobolevLowerOnesM`, `sobolevB_eq_lowerBidiag`,
  `det_sobolevB`, `isUnit_det_sobolevB`,
  `sobolevB_mul_diag_inv_mul_lowerOnes`, `sobolevB_inv_eq`: explicit inverse
  $B_n^{-1} = D_n^{-1} M_n$.
* `sobolevX`, `sobolevB_inv_mul_sobolevA_eq_sobolevX`,
  `sobolevB_mul_sobolevX_eq_sobolevA`, `charpoly_sobolevX_eq`,
  `eval_sobolevHypergeometricPoly_eq_zero_iff_mem_spectrum_sobolevX`,
  `roots_sobolevHypergeometricPoly_eq_roots_charpoly_sobolevX`,
  `sobolevX_fin_three_witness`: Hessenberg-plus-spike matrix $X_n$, exact
  characteristic polynomial proportionality, spectrum and root-multiset equivalence, and a
  concrete `n = 3` witness over `ℚ` and `ℝ`.

## Source correspondence

* `Sobolev_hypergeometric_A.tex` (`arXiv:2503.20567v1`, lines
  364–715):
  - Lines 417–463: `sobolevA`, `sobolevB`, `sobolevRectA`, `sobolevRectB`, `sobolevPolyVec`,
    `pencil_mulVec_sobolevPolyVec`, `rectPencil_mulVec_sobolevPolyVec`.
  - Eq. (3) (lines 529–533):
    `eval_sobolevHypergeometricPoly_eq_zero_iff_exists_isPencilEigenpair`,
    `eval_sobolevHypergeometricPoly_eq_zero_iff_det_pencil`.
  - Lines 592–642: `lowerBidiag`, `lowerBidiagInv`, `lowerBidiag_mul_lowerBidiagInv`,
    `lowerBidiagInv_mul_lowerBidiag`.
  - Eq. (4), Eq. (5), Eq. (6) (lines 537–715, Section 2 Theorem 1):
    `sobolevDiagD`, `sobolevLowerOnesM`, `sobolevB_inv_eq`, `sobolevX`,
    `sobolevRecA_add_sobolevRecB_succ_add_sobolevRecC_add_sobolevRecD`,
    `sobolevB_inv_mul_sobolevA_eq_sobolevX`, `sobolevB_mul_sobolevX_eq_sobolevA`,
    `charpoly_sobolevX_eq`, `eval_sobolevHypergeometricPoly_eq_zero_iff_mem_spectrum_sobolevX`,
    `roots_sobolevHypergeometricPoly_eq_roots_charpoly_sobolevX`.
-/

@[expose] public section

open Finset Matrix PaperLib.Matrix Polynomial
open scoped Nat

namespace Papers.«arxiv_2503_20567»

/-! ### Section 1: Matrix Pencil and Augmented Rectangular Pencil -/

section PencilB

/-- The `n × n` lower-bidiagonal matrix `B_n` with diagonal `e_i = i + 1` and first subdiagonal
`f_i = -i`. -/
def sobolevB (K : Type*) [Ring K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then sobolevRecE i.1 else if i.1 = j.1 + 1 then sobolevRecF i.1 else 0

theorem sobolevB_def (K : Type*) [Ring K] (n : ℕ) :
    sobolevB K n = Matrix.of fun i j ↦
      if i.1 = j.1 then sobolevRecE i.1 else if i.1 = j.1 + 1 then sobolevRecF i.1 else 0 :=
  rfl

@[simp, grind =]
theorem sobolevB_apply (K : Type*) [Ring K] (n : ℕ) (i j : Fin n) :
    sobolevB K n i j =
      if i.1 = j.1 then sobolevRecE i.1 else if i.1 = j.1 + 1 then sobolevRecF i.1 else 0 :=
  rfl

/-- `sobolevB K n` is lower triangular. -/
theorem sobolevB_isLowerTriangular (K : Type*) [Ring K] (n : ℕ) :
    (sobolevB K n).IsLowerTriangular := by
  intro i j hij; have hlt : i.1 < j.1 := hij
  rw [sobolevB_apply]; split_ifs <;> first | omega | rfl

/-- Diagonal entries of `sobolevB K n` equal `(i.1 : K) + 1`. -/
theorem sobolevB_apply_diag (K : Type*) [Ring K] (n : ℕ) (i : Fin n) :
    sobolevB K n i i = (i.1 : K) + 1 := by
  simp [sobolevB_apply, sobolevRecE_def]

/-- The augmented `n × (n + 1)` rectangular matrix `B_{n,n+1} = [B_n | 0]`. -/
def sobolevRectB (K : Type*) [Ring K] (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) K :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then sobolevRecE i.1 else if i.1 = j.1 + 1 then sobolevRecF i.1 else 0

theorem sobolevRectB_def (K : Type*) [Ring K] (n : ℕ) :
    sobolevRectB K n = Matrix.of fun i j ↦
      if i.1 = j.1 then sobolevRecE i.1 else if i.1 = j.1 + 1 then sobolevRecF i.1 else 0 :=
  rfl

@[simp, grind =]
theorem sobolevRectB_apply (K : Type*) [Ring K] (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    sobolevRectB K n i j =
      if i.1 = j.1 then sobolevRecE i.1 else if i.1 = j.1 + 1 then sobolevRecF i.1 else 0 :=
  rfl

/-- The first `n` columns of `sobolevRectB K n` coincide with `sobolevB K n`. -/
theorem sobolevRectB_castSucc (K : Type*) [Ring K] (n : ℕ) (i j : Fin n) :
    sobolevRectB K n i j.castSucc = sobolevB K n i j := by
  simp [sobolevRectB_apply, sobolevB_apply]

/-- The final column of `sobolevRectB K n` vanishes. -/
theorem sobolevRectB_last (K : Type*) [Ring K] (n : ℕ) (i : Fin n) :
    sobolevRectB K n i (Fin.last n) = 0 := by
  rw [sobolevRectB_apply, Fin.val_last]; split_ifs <;> first | omega | rfl

end PencilB

section PencilA

variable {K : Type*} [Ring K]

/-- The `n × n` lower-Hessenberg banded matrix `A_n` built from the four-term recurrence
coefficients `a_i`, `b_i`, `c_i`, `d_i` of `sobolevHypergeometricPoly`. -/
def sobolevA (α κ : K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if j.1 = i.1 + 1 then sobolevRecA α κ i.1
    else if i.1 = j.1 then sobolevRecB α κ i.1
    else if i.1 = j.1 + 1 then sobolevRecC α κ i.1
    else if i.1 = j.1 + 2 then sobolevRecD i.1
    else 0

theorem sobolevA_def (α κ : K) (n : ℕ) :
    sobolevA α κ n = Matrix.of fun i j ↦
      if j.1 = i.1 + 1 then sobolevRecA α κ i.1
      else if i.1 = j.1 then sobolevRecB α κ i.1
      else if i.1 = j.1 + 1 then sobolevRecC α κ i.1
      else if i.1 = j.1 + 2 then sobolevRecD i.1
      else 0 := rfl

@[simp, grind =]
theorem sobolevA_apply (α κ : K) (n : ℕ) (i j : Fin n) :
    sobolevA α κ n i j =
      if j.1 = i.1 + 1 then sobolevRecA α κ i.1
      else if i.1 = j.1 then sobolevRecB α κ i.1
      else if i.1 = j.1 + 1 then sobolevRecC α κ i.1
      else if i.1 = j.1 + 2 then sobolevRecD i.1
      else 0 := rfl

/-- Entries of `sobolevA α κ n` strictly above the first superdiagonal vanish. -/
theorem sobolevA_apply_eq_zero_of_lt (α κ : K) {n : ℕ} {i j : Fin n} (hij : i.1 + 1 < j.1) :
    sobolevA α κ n i j = 0 := by
  rw [sobolevA_apply]; split_ifs <;> first | omega | rfl

/-- Entries of `sobolevA α κ n` strictly below the second subdiagonal vanish. -/
theorem sobolevA_apply_eq_zero_of_gt (α κ : K) {n : ℕ} {i j : Fin n} (hij : j.1 + 2 < i.1) :
    sobolevA α κ n i j = 0 := by
  rw [sobolevA_apply]; split_ifs <;> first | omega | rfl

/-- The augmented `n × (n + 1)` rectangular matrix `A_{n,n+1} = [A_n | a_{n-1} e_{n-1}]`. -/
def sobolevRectA (α κ : K) (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) K :=
  Matrix.of fun i j ↦
    if j.1 = i.1 + 1 then sobolevRecA α κ i.1
    else if i.1 = j.1 then sobolevRecB α κ i.1
    else if i.1 = j.1 + 1 then sobolevRecC α κ i.1
    else if i.1 = j.1 + 2 then sobolevRecD i.1
    else 0

theorem sobolevRectA_def (α κ : K) (n : ℕ) :
    sobolevRectA α κ n = Matrix.of fun i j ↦
      if j.1 = i.1 + 1 then sobolevRecA α κ i.1
      else if i.1 = j.1 then sobolevRecB α κ i.1
      else if i.1 = j.1 + 1 then sobolevRecC α κ i.1
      else if i.1 = j.1 + 2 then sobolevRecD i.1
      else 0 := rfl

@[simp, grind =]
theorem sobolevRectA_apply (α κ : K) (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    sobolevRectA α κ n i j =
      if j.1 = i.1 + 1 then sobolevRecA α κ i.1
      else if i.1 = j.1 then sobolevRecB α κ i.1
      else if i.1 = j.1 + 1 then sobolevRecC α κ i.1
      else if i.1 = j.1 + 2 then sobolevRecD i.1
      else 0 := rfl

/-- The first `n` columns of `sobolevRectA α κ n` coincide with `sobolevA α κ n`. -/
theorem sobolevRectA_castSucc (α κ : K) (n : ℕ) (i j : Fin n) :
    sobolevRectA α κ n i j.castSucc = sobolevA α κ n i j := by
  simp [sobolevRectA_apply, sobolevA_apply]

/-- For `1 ≤ n`, the final column of `sobolevRectA α κ n` is `a_{n-1} e_{n-1}`. -/
theorem sobolevRectA_last (α κ : K) {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    sobolevRectA α κ n i (Fin.last n) =
      (Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ (sobolevRecA α κ (n - 1)) : Fin n → K) i := by
  rw [sobolevRectA_apply, Fin.val_last]
  by_cases hi : i.1 = n - 1
  · have hisub : i = ⟨n - 1, Nat.sub_lt hn one_pos⟩ := Fin.ext hi
    subst hisub; rw [ite_eq_left (by dsimp only; omega), Pi.single_eq_same]
  · have hisub : i ≠ ⟨n - 1, Nat.sub_lt hn one_pos⟩ := fun h ↦ hi (congrArg Fin.val h)
    rw [Pi.single_eq_of_ne hisub]; split_ifs <;> first | omega | rfl

end PencilA

/-! ### Section 2: Polynomial Vector Identities and Generalized Eigenvalue Equivalence -/

section PencilEquivalence

private lemma sum_fin_ite_val_and_eq {M : Type*} [AddCommMonoid M]
    {n m : ℕ} (P : Prop) [Decidable P] (hP : P → m < n) (f : M) :
    (∑ k : Fin n, if k.1 = m ∧ P then f else 0) = if P then f else 0 := by
  by_cases hp : P
  · rw [ite_eq_left hp, Finset.sum_eq_single (⟨m, hP hp⟩ : Fin n)]
    · rw [ite_eq_left ⟨rfl, hp⟩]
    · intro k _ hk; rw [ite_eq_right (fun h ↦ hk (Fin.ext h.1))]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · rw [ite_eq_right hp, Finset.sum_eq_zero]; intro k _; rw [ite_eq_right (fun h ↦ hp h.2)]

private lemma sobolevB_mulVec_apply {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → R) (i : Fin n) :
    (sobolevB R n *ᵥ f) i =
      sobolevRecE i.1 * f i +
        if h : 1 ≤ i.1 then sobolevRecF i.1 * f ⟨i.1 - 1, by omega⟩ else 0 := by
  rw [mulVec, dotProduct]
  have hterm : ∀ j : Fin n, sobolevB R n i j * f j =
      (if j.1 = i.1 ∧ True then sobolevRecE i.1 * f i else 0) +
      (if j.1 = i.1 - 1 ∧ 1 ≤ i.1 then
        sobolevRecF i.1 * f ⟨i.1 - 1, by omega⟩ else 0) := by
    intro j; rw [sobolevB_apply]
    by_cases h0 : i.1 = j.1
    · rw [ite_eq_left h0, ite_eq_left ⟨h0.symm, trivial⟩, ite_eq_right (by omega), add_zero,
        show j = i from Fin.ext h0.symm]
    · by_cases h1 : i.1 = j.1 + 1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (by omega),
          ite_eq_left (⟨by omega, by omega⟩ : j.1 = i.1 - 1 ∧ 1 ≤ i.1), zero_add,
          show j = ⟨i.1 - 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega),
          zero_mul, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_fin_ite_val_and_eq True (fun _ ↦ i.isLt),
    sum_fin_ite_val_and_eq (1 ≤ i.1) (fun _ ↦ by omega), ite_eq_left trivial]
  by_cases hi : 1 ≤ i.1
  · rw [ite_eq_left hi, dite_eq_left hi]
  · rw [ite_eq_right hi, dite_eq_right hi]

private lemma sobolevA_mulVec_apply {R : Type*} [CommRing R] (α κ : R) {n : ℕ}
    (f : Fin n → R) (i : Fin n) :
    (sobolevA α κ n *ᵥ f) i =
      (if h : i.1 + 1 < n then sobolevRecA α κ i.1 * f ⟨i.1 + 1, h⟩ else 0) +
        sobolevRecB α κ i.1 * f i +
        (if h : 1 ≤ i.1 then sobolevRecC α κ i.1 * f ⟨i.1 - 1, by omega⟩ else 0) +
        (if h : 2 ≤ i.1 then sobolevRecD i.1 * f ⟨i.1 - 2, by omega⟩ else 0) := by
  rw [mulVec, dotProduct]
  have hterm : ∀ j : Fin n, sobolevA α κ n i j * f j =
      (if j.1 = i.1 + 1 ∧ i.1 + 1 < n then sobolevRecA α κ i.1 * f j else 0) +
      (if j.1 = i.1 ∧ True then sobolevRecB α κ i.1 * f i else 0) +
      (if j.1 = i.1 - 1 ∧ 1 ≤ i.1 then sobolevRecC α κ i.1 * f j else 0) +
      (if j.1 = i.1 - 2 ∧ 2 ≤ i.1 then sobolevRecD i.1 * f j else 0) := by
    intro j; rw [sobolevA_apply]
    by_cases h0 : j.1 = i.1 + 1
    · rw [ite_eq_left h0, ite_eq_left ⟨h0, by omega⟩, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero, add_zero]
    · by_cases h1 : i.1 = j.1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (by omega),
          ite_eq_left ⟨h1.symm, trivial⟩, ite_eq_right (by omega), ite_eq_right (by omega),
          zero_add, add_zero, add_zero, show j = i from Fin.ext h1.symm]
      · by_cases h2 : i.1 = j.1 + 1
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (⟨by omega, by omega⟩ : j.1 = i.1 - 1 ∧ 1 ≤ i.1),
            ite_eq_right (by omega), zero_add, zero_add, add_zero]
        · by_cases h3 : i.1 = j.1 + 2
          · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left (⟨by omega, by omega⟩ : j.1 = i.1 - 2 ∧ 2 ≤ i.1),
              zero_add, zero_add, zero_add]
          · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), zero_mul, add_zero, add_zero, add_zero]
  have hsum_ite : ∀ (m : ℕ) (P : Prop) [Decidable P] (hP : P → m < n) (c : R),
      (∑ j : Fin n, if j.1 = m ∧ P then c * f j else 0) =
        if h : P then c * f ⟨m, hP h⟩ else 0 := by
    intro m P _ hP c
    by_cases hp : P
    · rw [dite_eq_left hp, Finset.sum_eq_single (⟨m, hP hp⟩ : Fin n)]
      · rw [ite_eq_left ⟨rfl, hp⟩]
      · intro k _ hk; rw [ite_eq_right (fun h ↦ hk (Fin.ext h.1))]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [dite_eq_right hp, Finset.sum_eq_zero]; intro k _; rw [ite_eq_right (fun h ↦ hp h.2)]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [hsum_ite (i.1 + 1) (i.1 + 1 < n) (fun h ↦ h),
    sum_fin_ite_val_and_eq True (fun _ ↦ i.isLt),
    hsum_ite (i.1 - 1) (1 ≤ i.1) (fun _ ↦ by omega),
    hsum_ite (i.1 - 2) (2 ≤ i.1) (fun _ ↦ by omega), ite_eq_left trivial]

private lemma sobolevB_map_C (K : Type*) [Ring K] (n : ℕ) :
    (sobolevB K n).map (C : K →+* K[X]) = sobolevB K[X] n := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [map_apply, sobolevB_apply, sobolevRecE_def, sobolevRecF_def]
  split_ifs <;> simp

private lemma sobolevA_map_C {K : Type*} [Ring K] (α κ : K) (n : ℕ) :
    (sobolevA α κ n).map (C : K →+* K[X]) = sobolevA (C α) (C κ) n := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [map_apply, sobolevA_apply, sobolevRecA_def, sobolevRecB_def,
    sobolevRecC_def, sobolevRecD_def]
  split_ifs <;> simp [map_ofNat]

variable {K : Type*} [Field K]

/-- The scaled polynomial evaluation vector `i ↦ η * (sobolevHypergeometricPoly K α κ i).eval x`
of length `n`. -/
noncomputable def sobolevPolyVec (α κ η : K) (n : ℕ) (x : K) : Fin n → K :=
  fun i ↦ η * (sobolevHypergeometricPoly K α κ i.1).eval x

theorem sobolevPolyVec_def (α κ η : K) (n : ℕ) (x : K) :
    sobolevPolyVec α κ η n x = fun i ↦ η * (sobolevHypergeometricPoly K α κ i.1).eval x := rfl

@[simp, grind =]
theorem sobolevPolyVec_apply (α κ η : K) (n : ℕ) (x : K) (i : Fin n) :
    sobolevPolyVec α κ η n x i = η * (sobolevHypergeometricPoly K α κ i.1).eval x := rfl

/-- The polynomial-valued vector `i ↦ C η * sobolevHypergeometricPoly K α κ i` in `Fin n → K[X]`. -/
noncomputable def sobolevPolyVecPoly (α κ η : K) (n : ℕ) : Fin n → K[X] :=
  fun i ↦ C η * sobolevHypergeometricPoly K α κ i.1

theorem sobolevPolyVecPoly_def (α κ η : K) (n : ℕ) :
    sobolevPolyVecPoly α κ η n = fun i ↦ C η * sobolevHypergeometricPoly K α κ i.1 := rfl

@[simp, grind =]
theorem sobolevPolyVecPoly_apply (α κ η : K) (n : ℕ) (i : Fin n) :
    sobolevPolyVecPoly α κ η n i = C η * sobolevHypergeometricPoly K α κ i.1 := rfl

/-- Matrix-form four-term recurrence over the polynomial ring `K[X]`:
`(X • B_n - A_n) *ᵥ sobolevPolyVecPoly α κ η n = (a_{n-1} η L_n) • e_{n-1}`. -/
theorem pencil_mulVec_sobolevPolyVecPoly {α κ : K} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ k < n, α + 1 + (k : K) ≠ 0 ∧ κ + 1 + (k : K) ≠ 0) (η : K) :
    ((X : K[X]) • (sobolevB K n).map C - (sobolevA α κ n).map C) *ᵥ
        sobolevPolyVecPoly α κ η n =
      (C (sobolevRecA α κ (n - 1)) * (C η * sobolevHypergeometricPoly K α κ n)) •
        Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ 1 := by
  funext i
  rw [sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sobolevB_map_C,
    sobolevA_map_C, sobolevB_mulVec_apply, sobolevA_mulVec_apply]
  have hrec := C_mul_sobolevHypergeometricPoly_fourTerm (K := K) (α := α) (κ := κ) η (i := i.1)
    fun k hk ↦ h k (lt_of_le_of_lt hk i.isLt)
  dsimp only at hrec
  have hC : ∀ k : ℕ, C (sobolevRecA α κ k) = sobolevRecA (C α) (C κ) k :=
    fun _ ↦ by simp [sobolevRecA_def]
  have hCB : C (sobolevRecB α κ i.1) = sobolevRecB (C α) (C κ) i.1 := by
    simp [sobolevRecB_def, map_ofNat]
  have hCC : C (sobolevRecC α κ i.1) = sobolevRecC (C α) (C κ) i.1 := by
    simp [sobolevRecC_def, map_ofNat]
  have hCD : (C (sobolevRecD i.1) : K[X]) = sobolevRecD i.1 := by simp [sobolevRecD_def]
  have hCE : (C (sobolevRecE i.1) : K[X]) = sobolevRecE i.1 := by simp [sobolevRecE_def]
  have hCF : (C (sobolevRecF i.1) : K[X]) = sobolevRecF i.1 := by simp [sobolevRecF_def]
  rw [hC i.1, hCB, hCC, hCD, hCE, hCF] at hrec
  have hL0 : (if (0 : ℤ) ≤ (i.1 : ℤ) then C η * sobolevHypergeometricPoly K α κ (i.1 : ℤ).toNat
      else 0) = sobolevPolyVecPoly α κ η n i := by
    rw [ite_eq_left (Int.natCast_nonneg i.1), Int.toNat_natCast, sobolevPolyVecPoly_apply]
  have hLm1 : (if h : 1 ≤ i.1 then sobolevRecF i.1 * sobolevPolyVecPoly α κ η n ⟨i.1 - 1, by omega⟩
      else 0) = sobolevRecF i.1 * (if (0 : ℤ) ≤ (i.1 : ℤ) - 1 then
      C η * sobolevHypergeometricPoly K α κ ((i.1 : ℤ) - 1).toNat else 0) := by
    by_cases h1 : 1 ≤ i.1
    · rw [dite_eq_left h1, ite_eq_left (by omega), sobolevPolyVecPoly_apply,
        show ((i.1 : ℤ) - 1).toNat = i.1 - 1 by omega]
    · have hi0 : i.1 = 0 := by omega
      rw [dite_eq_right h1, hi0, sobolevRecF_zero, zero_mul]
  have hCm1 : (if h : 1 ≤ i.1 then sobolevRecC (C α) (C κ) i.1 *
      sobolevPolyVecPoly α κ η n ⟨i.1 - 1, by omega⟩ else 0) = sobolevRecC (C α) (C κ) i.1 *
      (if (0 : ℤ) ≤ (i.1 : ℤ) - 1 then
      C η * sobolevHypergeometricPoly K α κ ((i.1 : ℤ) - 1).toNat else 0) := by
    by_cases h1 : 1 ≤ i.1
    · rw [dite_eq_left h1, ite_eq_left (by omega), sobolevPolyVecPoly_apply,
        show ((i.1 : ℤ) - 1).toNat = i.1 - 1 by omega]
    · have hi0 : i.1 = 0 := by omega
      rw [dite_eq_right h1, hi0, sobolevRecC_zero, zero_mul]
  have hDm2 : (if h : 2 ≤ i.1 then sobolevRecD i.1 *
      sobolevPolyVecPoly α κ η n ⟨i.1 - 2, by omega⟩ else 0) = sobolevRecD i.1 *
      (if (0 : ℤ) ≤ (i.1 : ℤ) - 2 then
      C η * sobolevHypergeometricPoly K α κ ((i.1 : ℤ) - 2).toNat else 0) := by
    by_cases h2 : 2 ≤ i.1
    · rw [dite_eq_left h2, ite_eq_left (by omega), sobolevPolyVecPoly_apply,
        show ((i.1 : ℤ) - 2).toNat = i.1 - 2 by omega]
    · rw [dite_eq_right h2]
      rcases hi01 : i.1 with _ | _ | _
      · rw [sobolevRecD_zero, zero_mul]
      · rw [sobolevRecD_one, zero_mul]
      · omega
  rw [hL0, ← hLm1, ← hCm1, ← hDm2] at hrec
  rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hi : i = ⟨n - 1, Nat.sub_lt hn one_pos⟩
  · have hival : i.1 = n - 1 := congrArg Fin.val hi
    have hnot : ¬ (i.1 + 1 < n) := by omega
    rw [dite_eq_right hnot, ite_eq_left hi, mul_one, zero_add]
    have hn1 : ((i.1 : ℤ) + 1) = (n : ℤ) := by omega
    rw [hn1, Int.toNat_natCast, ite_eq_left (Int.natCast_nonneg n)] at hrec
    rw [← hival, hC i.1]
    linear_combination hrec
  · have hival : i.1 ≠ n - 1 := fun hval ↦ hi (Fin.ext hval)
    have hlt : i.1 + 1 < n := by omega
    rw [dite_eq_left hlt, ite_eq_right hi, mul_zero]
    rw [ite_eq_left (by omega : (0 : ℤ) ≤ (i.1 : ℤ) + 1),
      show ((i.1 : ℤ) + 1).toNat = i.1 + 1 by omega] at hrec
    simp only [sobolevPolyVecPoly_apply] at hrec ⊢
    linear_combination hrec

/-- Matrix-form four-term recurrence over `K`:
`(x • B_n - A_n) *ᵥ sobolevPolyVec α κ η n x = (a_{n-1} * (η * L_n(x))) • e_{n-1}`. -/
theorem pencil_mulVec_sobolevPolyVec {α κ : K} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ k < n, α + 1 + (k : K) ≠ 0 ∧ κ + 1 + (k : K) ≠ 0) (η x : K) :
    (x • sobolevB K n - sobolevA α κ n) *ᵥ sobolevPolyVec α κ η n x =
      (sobolevRecA α κ (n - 1) * (η * (sobolevHypergeometricPoly K α κ n).eval x)) •
        Pi.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ 1 := by
  have hpoly := congrArg (fun v i ↦ (v i).eval x) (pencil_mulVec_sobolevPolyVecPoly hn h η)
  ext i; have hi := congrFun hpoly i
  have hB : (((sobolevB K n).map C *ᵥ sobolevPolyVecPoly α κ η n) i).eval x =
      (sobolevB K n *ᵥ sobolevPolyVec α κ η n x) i := by
    simp [mulVec, dotProduct, eval_finsetSum]
  have hA : (((sobolevA α κ n).map C *ᵥ sobolevPolyVecPoly α κ η n) i).eval x =
      (sobolevA α κ n *ᵥ sobolevPolyVec α κ η n x) i := by
    simp [mulVec, dotProduct, eval_finsetSum]
  rw [sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.smul_apply,
    smul_eq_mul]
  rw [sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.smul_apply,
    smul_eq_mul] at hi
  simp only [eval_sub, eval_mul, eval_X, eval_C, hB, hA] at hi
  by_cases hlast : i = ⟨n - 1, Nat.sub_lt hn one_pos⟩
  · rw [hlast, Pi.single_eq_same] at hi ⊢; simpa using hi
  · rw [Pi.single_eq_of_ne hlast] at hi ⊢; simpa using hi

/-- Augmented rectangular pencil relation `(x • B_{n,n+1} - A_{n,n+1}) *ᵥ [L_0..n-1; L_n] = 0`. -/
theorem rectPencil_mulVec_sobolevPolyVec {α κ : K} {n : ℕ}
    (h : ∀ k < n, α + 1 + (k : K) ≠ 0 ∧ κ + 1 + (k : K) ≠ 0) (η x : K) :
    (x • sobolevRectB K n - sobolevRectA α κ n) *ᵥ
        Fin.snoc (sobolevPolyVec α κ η n x)
          (η * (sobolevHypergeometricPoly K α κ n).eval x) = 0 := by
  rcases n with _ | m
  · ext i; exact Fin.elim0 i
  · have hn : 1 ≤ m + 1 := Nat.succ_pos m
    have hsq := pencil_mulVec_sobolevPolyVec hn h η x
    ext i
    have hrow : ((x • sobolevRectB K (m + 1) - sobolevRectA α κ (m + 1)) *ᵥ
        Fin.snoc (sobolevPolyVec α κ η (m + 1) x)
          (η * (sobolevHypergeometricPoly K α κ (m + 1)).eval x)) i =
        ((x • sobolevB K (m + 1) - sobolevA α κ (m + 1)) *ᵥ
          sobolevPolyVec α κ η (m + 1) x) i -
          sobolevRectA α κ (m + 1) i (Fin.last (m + 1)) *
            (η * (sobolevHypergeometricPoly K α κ (m + 1)).eval x) := by
      rw [sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      simp_rw [sobolevRectB_castSucc, sobolevRectA_castSucc, sobolevRectB_last]; ring
    rw [hrow, hsq, sobolevRectA_last α κ hn i, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = ⟨m + 1 - 1, Nat.sub_lt hn one_pos⟩
    · rw [hi, Pi.single_eq_same, Pi.single_eq_same, Pi.zero_apply]; ring
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, Pi.zero_apply, mul_zero, zero_mul,
        sub_self]

/-- A scalar `x : K` is a root of `sobolevHypergeometricPoly K α κ n` if and only if it is a
generalized eigenvalue of the pencil `(sobolevA α κ n, sobolevB K n)` (assuming
`α + 1 + k ≠ 0` and `κ + 1 + k ≠ 0` for all `k < n`). -/
theorem eval_sobolevHypergeometricPoly_eq_zero_iff_exists_isPencilEigenpair
    {α κ : K} {n : ℕ}
    (h : ∀ k < n, α + 1 + (k : K) ≠ 0 ∧ κ + 1 + (k : K) ≠ 0) (x : K) :
    (sobolevHypergeometricPoly K α κ n).eval x = 0 ↔
      ∃ v : Fin n → K, IsPencilEigenpair (sobolevA α κ n) (sobolevB K n) x v := by
  rcases n with _ | m
  · exact ⟨fun h0 ↦ by simp at h0, fun ⟨v, hv⟩ ↦ by
      rw [isPencilEigenpair_iff] at hv; exact absurd (Subsingleton.elim v 0) hv.1⟩
  · have hn : 1 ≤ m + 1 := Nat.succ_pos m
    constructor
    · intro hx
      refine ⟨sobolevPolyVec α κ 1 (m + 1) x, ?_⟩
      rw [isPencilEigenpair_iff]
      refine ⟨fun h0 ↦ by have h00 := congrFun h0 ⟨0, hn⟩; simp at h00, ?_⟩
      have hsq := pencil_mulVec_sobolevPolyVec hn h 1 x
      rw [hx, mul_zero, mul_zero, zero_smul, sub_mulVec, smul_mulVec, sub_eq_zero] at hsq
      exact hsq.symm
    · rintro ⟨v, hv⟩
      rw [isPencilEigenpair_iff] at hv; rcases hv with ⟨hvne, hveq⟩
      let η : K := v ⟨0, hn⟩
      let w : Fin (m + 1) → K := sobolevPolyVec α κ η (m + 1) x
      let d : Fin (m + 1) → K := v - w
      have hw := pencil_mulVec_sobolevPolyVec hn h η x
      have hv_zero : (x • sobolevB K (m + 1) - sobolevA α κ (m + 1)) *ᵥ v = 0 := by
        rw [sub_mulVec, smul_mulVec, hveq, sub_self]
      have hd_eq : ∀ k : ℕ, ∀ hk : k < m + 1, d ⟨k, hk⟩ = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro hk
          rcases k with _ | r
          · simp [d, w, η, sobolevPolyVec_apply]
          · have hr_lt : r < m + 1 := Nat.lt_of_succ_lt hk
            have hne_last : (⟨r, hr_lt⟩ : Fin (m + 1)) ≠ ⟨m + 1 - 1, Nat.sub_lt hn one_pos⟩ := by
              intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
            have hrow_d :
                ((x • sobolevB K (m + 1) - sobolevA α κ (m + 1)) *ᵥ d) ⟨r, hr_lt⟩ = 0 := by
              have hrow_v := congrFun hv_zero ⟨r, hr_lt⟩
              have hrow_w := congrFun hw ⟨r, hr_lt⟩
              rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne_last, mul_zero] at hrow_w
              rw [Pi.zero_apply] at hrow_v
              change ((x • sobolevB K (m + 1) - sobolevA α κ (m + 1)) *ᵥ (v - w)) ⟨r, hr_lt⟩ = 0
              rw [mulVec_sub, Pi.sub_apply, hrow_v, hrow_w, sub_zero]
            rw [sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              sobolevB_mulVec_apply, sobolevA_mulVec_apply] at hrow_d
            have hd0 : d ⟨r, hr_lt⟩ = 0 := ih r (by omega) hr_lt
            have hdm1 : (if h : 1 ≤ r then
                sobolevRecF r * d ⟨r - 1, by omega⟩ else 0) = 0 := by
              split_ifs with h1 <;> [rw [ih (r - 1) (by omega) (by omega), mul_zero]; rfl]
            have hcm1 : (if h : 1 ≤ r then
                sobolevRecC α κ r * d ⟨r - 1, by omega⟩ else 0) = 0 := by
              split_ifs with h1 <;> [rw [ih (r - 1) (by omega) (by omega), mul_zero]; rfl]
            have hdm2 : (if h : 2 ≤ r then
                sobolevRecD r * d ⟨r - 2, by omega⟩ else 0) = 0 := by
              split_ifs with h2 <;> [rw [ih (r - 2) (by omega) (by omega), mul_zero]; rfl]
            dsimp only at hrow_d
            simp only [hd0, mul_zero, hdm1, hcm1, hdm2, add_zero, dite_eq_left hk,
              zero_sub, neg_eq_zero, mul_eq_zero] at hrow_d
            exact hrow_d.resolve_left ((sobolevRecA_ne_zero_iff α κ r).mpr (h r hr_lt))
      have hvw : v = w := by ext i; exact sub_eq_zero.mp (hd_eq i.1 i.isLt)
      have hη : η ≠ 0 := fun h0 ↦ hvne (by rw [hvw]; ext i; simp [w, h0, sobolevPolyVec_apply])
      have hlast := congrFun hv_zero ⟨m + 1 - 1, Nat.sub_lt hn one_pos⟩
      rw [hvw, hw, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, Pi.zero_apply,
        mul_eq_zero] at hlast
      have ha_last : sobolevRecA α κ (m + 1 - 1) ≠ 0 :=
        (sobolevRecA_ne_zero_iff α κ (m + 1 - 1)).mpr (h (m + 1 - 1) (by omega))
      exact (mul_eq_zero.mp (hlast.resolve_left ha_last)).resolve_left hη

/-- A scalar `x : K` is a root of `sobolevHypergeometricPoly K α κ n` if and only if
`det (x • sobolevB K n - sobolevA α κ n) = 0` (assuming `α + 1 + k ≠ 0` and `κ + 1 + k ≠ 0`
for all `k < n`). -/
theorem eval_sobolevHypergeometricPoly_eq_zero_iff_det_pencil
    {α κ : K} {n : ℕ}
    (h : ∀ k < n, α + 1 + (k : K) ≠ 0 ∧ κ + 1 + (k : K) ≠ 0) (x : K) :
    (sobolevHypergeometricPoly K α κ n).eval x = 0 ↔
      (x • sobolevB K n - sobolevA α κ n).det = 0 := by
  rw [eval_sobolevHypergeometricPoly_eq_zero_iff_exists_isPencilEigenpair h x,
    ← Matrix.exists_mulVec_eq_zero_iff]
  simp_rw [isPencilEigenpair_iff, sub_mulVec, smul_mulVec, sub_eq_zero, eq_comm]

end PencilEquivalence

/-! ### Section 3: Inverse of a General Lower-Bidiagonal Matrix -/

section LowerBidiagonal

/-- Lower-bidiagonal `n × n` matrix with diagonal `τ : Fin n → R` and first subdiagonal
`υ : Fin (n - 1) → R`. -/
def lowerBidiag {R : Type*} [Zero R] {n : ℕ} (τ : Fin n → R) (υ : Fin (n - 1) → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then τ i else if h : i.1 = j.1 + 1 then υ ⟨j.1, by omega⟩ else 0

theorem lowerBidiag_def {R : Type*} [Zero R] {n : ℕ}
    (τ : Fin n → R) (υ : Fin (n - 1) → R) :
    lowerBidiag τ υ = Matrix.of fun i j ↦
      if i.1 = j.1 then τ i else if h : i.1 = j.1 + 1 then υ ⟨j.1, by omega⟩ else 0 := rfl

@[simp, grind =]
theorem lowerBidiag_apply {R : Type*} [Zero R] {n : ℕ}
    (τ : Fin n → R) (υ : Fin (n - 1) → R) (i j : Fin n) :
    lowerBidiag τ υ i j =
      if i.1 = j.1 then τ i else if h : i.1 = j.1 + 1 then υ ⟨j.1, by omega⟩ else 0 := rfl

/-- Every `lowerBidiag τ υ` matrix is lower triangular. -/
theorem lowerBidiag_isLowerTriangular {R : Type*} [Zero R] {n : ℕ}
    (τ : Fin n → R) (υ : Fin (n - 1) → R) : (lowerBidiag τ υ).IsLowerTriangular := by
  intro i j hij; have hlt : i.1 < j.1 := hij
  rw [lowerBidiag_apply]; split_ifs <;> first | omega | rfl

/-- Explicit inverse `M⁻¹ * N` of the lower-bidiagonal matrix `lowerBidiag τ υ`:
for `j ≤ i`, entry `(i, j)` is `(τ i)⁻¹ * ∏ k ∈ Finset.Ico j i, -(υ k / τ k)`. -/
noncomputable def lowerBidiagInv {K : Type*} [Field K] {n : ℕ}
    (τ : Fin n → K) (υ : Fin (n - 1) → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if j.1 ≤ i.1 then
      (τ i)⁻¹ * ∏ k ∈ Finset.Ico j.1 i.1,
        if hk : k < n - 1 then -(υ ⟨k, hk⟩ / τ ⟨k, by omega⟩) else 0
    else 0

theorem lowerBidiagInv_def {K : Type*} [Field K] {n : ℕ}
    (τ : Fin n → K) (υ : Fin (n - 1) → K) :
    lowerBidiagInv τ υ = Matrix.of fun i j ↦
      if j.1 ≤ i.1 then
        (τ i)⁻¹ * ∏ k ∈ Finset.Ico j.1 i.1,
          if hk : k < n - 1 then -(υ ⟨k, hk⟩ / τ ⟨k, by omega⟩) else 0
      else 0 := rfl

@[simp, grind =]
theorem lowerBidiagInv_apply {K : Type*} [Field K] {n : ℕ}
    (τ : Fin n → K) (υ : Fin (n - 1) → K) (i j : Fin n) :
    lowerBidiagInv τ υ i j =
      if j.1 ≤ i.1 then
        (τ i)⁻¹ * ∏ k ∈ Finset.Ico j.1 i.1,
          if hk : k < n - 1 then -(υ ⟨k, hk⟩ / τ ⟨k, by omega⟩) else 0
      else 0 := rfl

/-- Every `lowerBidiagInv τ υ` matrix is lower triangular. -/
theorem lowerBidiagInv_isLowerTriangular {K : Type*} [Field K] {n : ℕ}
    (τ : Fin n → K) (υ : Fin (n - 1) → K) : (lowerBidiagInv τ υ).IsLowerTriangular := by
  intro i j hij; have hlt : i.1 < j.1 := hij
  rw [lowerBidiagInv_apply, ite_eq_right (by omega)]

/-- Right-inverse identity `lowerBidiag τ υ * lowerBidiagInv τ υ = 1` whenever all diagonal
entries `τ i` are nonzero. -/
theorem lowerBidiag_mul_lowerBidiagInv {K : Type*} [Field K] {n : ℕ}
    (τ : Fin n → K) (υ : Fin (n - 1) → K) (hτ : ∀ i, τ i ≠ 0) :
    lowerBidiag τ υ * lowerBidiagInv τ υ = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hrow : ∀ f : Fin n → K, (∑ k : Fin n, lowerBidiag τ υ i k * f k) =
      τ i * f i + if h : 1 ≤ i.1 then υ ⟨i.1 - 1, by omega⟩ * f ⟨i.1 - 1, by omega⟩ else 0 := by
    intro f
    by_cases hi1 : 1 ≤ i.1
    · have hi_lt : i.1 < n := i.isLt
      have him1_sub : i.1 - 1 < n - 1 := by omega
      have hterm : ∀ k : Fin n, lowerBidiag τ υ i k * f k =
          (if k.1 = i.1 ∧ True then τ i * f i else 0) +
          (if k.1 = i.1 - 1 ∧ True then
            υ ⟨i.1 - 1, him1_sub⟩ * f ⟨i.1 - 1, by omega⟩ else 0) := by
        intro k; rw [lowerBidiag_apply]
        by_cases h0 : i.1 = k.1
        · rw [ite_eq_left h0, ite_eq_left ⟨h0.symm, trivial⟩, ite_eq_right (by omega), add_zero,
            show k = i from Fin.ext h0.symm]
        · by_cases h1 : i.1 = k.1 + 1
          · have hk_eq : k = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hk_sub : (⟨k.1, by omega⟩ : Fin (n - 1)) = ⟨i.1 - 1, him1_sub⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [ite_eq_right h0, dite_eq_left h1, ite_eq_right (by omega),
              ite_eq_left ⟨by omega, trivial⟩, zero_add]
            exact congrArg₂ (· * ·) (congrArg υ hk_sub) (congrArg f hk_eq)
          · rw [ite_eq_right h0, dite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega),
              zero_mul, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [sum_fin_ite_val_and_eq True (fun _ ↦ i.isLt),
        sum_fin_ite_val_and_eq True (fun _ ↦ by omega), ite_eq_left trivial, ite_eq_left trivial,
        dite_eq_left hi1]
    · rw [dite_eq_right hi1, add_zero, Finset.sum_eq_single i]
      · rw [lowerBidiag_apply, ite_eq_left rfl]
      · intro k _ hki
        have hne : i.1 ≠ k.1 := fun h ↦ hki (Fin.ext h.symm)
        rw [lowerBidiag_apply, ite_eq_right hne, dite_eq_right (by omega), zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hrow (fun k ↦ lowerBidiagInv τ υ k j)]
  by_cases hi0 : i.1 = 0
  · rw [dite_eq_right (by omega), add_zero, lowerBidiagInv_apply]
    by_cases hij : i = j
    · subst hij; simp [hi0, hτ i]
    · have hnot : ¬ (j.1 ≤ i.1) := by have : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm); omega
      rw [ite_eq_right hnot, mul_zero, ite_eq_right hij]
  · have hi1 : 1 ≤ i.1 := by omega
    rw [dite_eq_left hi1]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, lowerBidiagInv_apply, ite_eq_left le_rfl, Finset.Ico_self,
        Finset.prod_empty, mul_one, mul_inv_cancel₀ (hτ i), lowerBidiagInv_apply,
        ite_eq_right (by dsimp only; omega), mul_zero, add_zero]
    · rw [ite_eq_right hij]
      by_cases hjle : j.1 ≤ i.1 - 1
      · rw [lowerBidiagInv_apply, ite_eq_left (by omega), lowerBidiagInv_apply,
          ite_eq_left (by dsimp only; exact hjle)]
        have hprod : (∏ k ∈ Finset.Ico j.1 i.1,
            if hk : k < n - 1 then -(υ ⟨k, hk⟩ / τ ⟨k, by omega⟩) else 0) =
            (∏ k ∈ Finset.Ico j.1 (i.1 - 1),
              if hk : k < n - 1 then -(υ ⟨k, hk⟩ / τ ⟨k, by omega⟩) else 0) *
              (-(υ ⟨i.1 - 1, by omega⟩ / τ ⟨i.1 - 1, by omega⟩)) := by
          conv_lhs => rw [show i.1 = (i.1 - 1) + 1 by omega]
          rw [Finset.prod_Ico_succ_top hjle, dite_eq_left (by omega)]
        rw [← mul_assoc, mul_inv_cancel₀ (hτ i), one_mul, hprod]
        have hτm : τ ⟨i.1 - 1, by omega⟩ ≠ 0 := hτ _
        field_simp [hτm]; ring
      · have hjnot : ¬ (j.1 ≤ i.1) := by
          have : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm); omega
        rw [lowerBidiagInv_apply, ite_eq_right hjnot, lowerBidiagInv_apply,
          ite_eq_right (by dsimp only; exact hjle)]; ring

/-- Left-inverse identity `lowerBidiagInv τ υ * lowerBidiag τ υ = 1` whenever all diagonal
entries `τ i` are nonzero. -/
theorem lowerBidiagInv_mul_lowerBidiag {K : Type*} [Field K] {n : ℕ}
    (τ : Fin n → K) (υ : Fin (n - 1) → K) (hτ : ∀ i, τ i ≠ 0) :
    lowerBidiagInv τ υ * lowerBidiag τ υ = 1 :=
  mul_eq_one_comm.mp (lowerBidiag_mul_lowerBidiagInv τ υ hτ)

/-- Matrix inverse of `lowerBidiag τ υ` equals `lowerBidiagInv τ υ` when all `τ i` are nonzero. -/
theorem lowerBidiag_inv_eq {K : Type*} [Field K] {n : ℕ}
    (τ : Fin n → K) (υ : Fin (n - 1) → K) (hτ : ∀ i, τ i ≠ 0) :
    (lowerBidiag τ υ)⁻¹ = lowerBidiagInv τ υ :=
  inv_eq_right_inv (lowerBidiag_mul_lowerBidiagInv τ υ hτ)

end LowerBidiagonal

/-! ### Section 4: Explicit Inverse of `B_n`, Matrix `X_n`, and `B_n⁻¹ * A_n = X_n` -/

section TheoremOne

/-- The diagonal scaling matrix `D_n = diag(1, 2, ..., n)`. -/
def sobolevDiagD (K : Type*) [Ring K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  diagonal (fun i : Fin n ↦ (i.1 : K) + 1)

theorem sobolevDiagD_def (K : Type*) [Ring K] (n : ℕ) :
    sobolevDiagD K n = diagonal (fun i : Fin n ↦ (i.1 : K) + 1) := rfl

@[simp, grind =]
theorem sobolevDiagD_apply (K : Type*) [Ring K] (n : ℕ) (i j : Fin n) :
    sobolevDiagD K n i j = if i = j then (i.1 : K) + 1 else 0 := by
  simp [sobolevDiagD_def, diagonal_apply]

/-- Over a characteristic-zero field `K`, `(sobolevDiagD K n)⁻¹ = diag((i + 1)⁻¹)`. -/
theorem sobolevDiagD_inv (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (sobolevDiagD K n)⁻¹ = diagonal (fun i : Fin n ↦ ((i.1 : K) + 1)⁻¹) := by
  refine inv_eq_right_inv ?_
  rw [sobolevDiagD_def, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; have hi : (i.1 : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i.1
    simp [mul_inv_cancel₀ hi]
  · simp [hij]

/-- The lower-triangular all-ones matrix `M_n` with `M_n i j = 1` for `j ≤ i` and `0` otherwise. -/
def sobolevLowerOnesM (K : Type*) [Ring K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  of fun i j ↦ if j.1 ≤ i.1 then 1 else 0

theorem sobolevLowerOnesM_def (K : Type*) [Ring K] (n : ℕ) :
    sobolevLowerOnesM K n = of fun i j ↦ if j.1 ≤ i.1 then 1 else 0 := rfl

@[simp, grind =]
theorem sobolevLowerOnesM_apply (K : Type*) [Ring K] (n : ℕ) (i j : Fin n) :
    sobolevLowerOnesM K n i j = if j.1 ≤ i.1 then 1 else 0 := rfl

/-- Identification of `sobolevB K n` with `lowerBidiag (i ↦ i + 1) (j ↦ -(j + 1))`. -/
theorem sobolevB_eq_lowerBidiag (K : Type*) [Ring K] (n : ℕ) :
    sobolevB K n =
      lowerBidiag (fun i : Fin n ↦ (i.1 : K) + 1) (fun j : Fin (n - 1) ↦ -((j.1 : K) + 1)) := by
  ext i j; rw [sobolevB_apply, lowerBidiag_apply, sobolevRecE_def, sobolevRecF_def]
  by_cases h0 : i.1 = j.1
  · simp [h0]
  · by_cases h1 : i.1 = j.1 + 1
    · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, dite_eq_left h1, h1]; push_cast; rfl
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, dite_eq_right h1]

/-- Determinant of `sobolevB K n` equals `n!`. -/
theorem det_sobolevB (K : Type*) [CommRing K] (n : ℕ) :
    (sobolevB K n).det = (n ! : K) := by
  rw [det_of_isLowerTriangular _ (sobolevB_isLowerTriangular K n)]
  have hdiag : (∏ i : Fin n, sobolevB K n i i) = ∏ i : Fin n, ((i.1 : K) + 1) :=
    Finset.prod_congr rfl fun i _ ↦ sobolevB_apply_diag K n i
  rw [hdiag, Fin.prod_univ_eq_prod_range (fun k ↦ (k : K) + 1) n]
  have hnat := congrArg ((↑) : ℕ → K) (Finset.prod_range_add_one_eq_factorial n)
  push_cast at hnat; exact hnat

/-- Over a characteristic-zero field `K`, `det (sobolevB K n)` is a unit. -/
theorem isUnit_det_sobolevB (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    IsUnit (sobolevB K n).det := by
  rw [det_sobolevB]; exact Ne.isUnit (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

private lemma sobolev_diag_inv_mul_lowerOnes_eq_lowerBidiagInv
    (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (sobolevDiagD K n)⁻¹ * sobolevLowerOnesM K n =
      lowerBidiagInv (fun i : Fin n ↦ (i.1 : K) + 1) (fun j : Fin (n - 1) ↦ -((j.1 : K) + 1)) := by
  ext i j; rw [sobolevDiagD_inv, diagonal_mul, sobolevLowerOnesM_apply, lowerBidiagInv_apply]
  by_cases hij : j.1 ≤ i.1
  · rw [ite_eq_left hij, ite_eq_left hij, mul_one]
    have hprod : (∏ k ∈ Finset.Ico j.1 i.1,
        if hk : k < n - 1 then -(-((k : K) + 1) / ((k : K) + 1)) else 0) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hk_lt : k < n - 1 := by have := (Finset.mem_Ico.mp hk).2; omega
      have hk_ne : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      rw [dite_eq_left hk_lt, neg_div, neg_neg, div_self hk_ne]
    rw [hprod, mul_one]
  · rw [ite_eq_right hij, ite_eq_right hij, mul_zero]

/-- Explicit right inverse identity
`sobolevB K n * ((sobolevDiagD K n)⁻¹ * sobolevLowerOnesM K n) = 1`. -/
theorem sobolevB_mul_diag_inv_mul_lowerOnes (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    sobolevB K n * ((sobolevDiagD K n)⁻¹ * sobolevLowerOnesM K n) = 1 := by
  rw [sobolevB_eq_lowerBidiag, sobolev_diag_inv_mul_lowerOnes_eq_lowerBidiagInv]
  exact lowerBidiag_mul_lowerBidiagInv _ _ fun i ↦ by exact_mod_cast Nat.succ_ne_zero i.1

/-- Explicit inverse formula `B_n⁻¹ = D_n⁻¹ * M_n` over any characteristic-zero field `K`. -/
theorem sobolevB_inv_eq (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (sobolevB K n)⁻¹ = (sobolevDiagD K n)⁻¹ * sobolevLowerOnesM K n :=
  inv_eq_right_inv (sobolevB_mul_diag_inv_mul_lowerOnes K n)

/-- The Hessenberg-plus-spike matrix `X_n = B_n⁻¹ A_n` with first-column spike `v̂_i` and
tridiagonal main part `(â_j, b̂_j, ĉ_{j+1})`. -/
noncomputable def sobolevX {K : Type*} [Field K] (α κ : K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if j.1 = 0 then
      if i.1 = 0 then (α + 1) * (κ + 1)
      else if i.1 = 1 then α * κ / 2 - 1 else α * κ / ((i.1 : K) + 1)
    else if j.1 = i.1 + 1 then -(((i.1 : K) + 1 + α) * ((i.1 : K) + 1 + κ)) / ((i.1 : K) + 1)
    else if i.1 = j.1 then 2 * (j.1 : K) + 1 + α + κ
    else if i.1 = j.1 + 1 then -((j.1 : K) + 1)
    else 0

theorem sobolevX_def {K : Type*} [Field K] (α κ : K) (n : ℕ) :
    sobolevX α κ n = Matrix.of fun i j ↦
      if j.1 = 0 then
        if i.1 = 0 then (α + 1) * (κ + 1)
        else if i.1 = 1 then α * κ / 2 - 1 else α * κ / ((i.1 : K) + 1)
      else if j.1 = i.1 + 1 then -(((i.1 : K) + 1 + α) * ((i.1 : K) + 1 + κ)) / ((i.1 : K) + 1)
      else if i.1 = j.1 then 2 * (j.1 : K) + 1 + α + κ
      else if i.1 = j.1 + 1 then -((j.1 : K) + 1)
      else 0 := rfl

@[simp, grind =]
theorem sobolevX_apply {K : Type*} [Field K] (α κ : K) (n : ℕ) (i j : Fin n) :
    sobolevX α κ n i j =
      if j.1 = 0 then
        if i.1 = 0 then (α + 1) * (κ + 1)
        else if i.1 = 1 then α * κ / 2 - 1 else α * κ / ((i.1 : K) + 1)
      else if j.1 = i.1 + 1 then -(((i.1 : K) + 1 + α) * ((i.1 : K) + 1 + κ)) / ((i.1 : K) + 1)
      else if i.1 = j.1 then 2 * (j.1 : K) + 1 + α + κ
      else if i.1 = j.1 + 1 then -((j.1 : K) + 1)
      else 0 := rfl

/-- First-column entries `X_n(i, 0) = v̂_i` for `j.1 = 0`. -/
theorem sobolevX_apply_col_zero {K : Type*} [Field K] (α κ : K) {n : ℕ}
    (i : Fin n) (h0 : 0 < n) :
    sobolevX α κ n i ⟨0, h0⟩ =
      if i.1 = 0 then (α + 1) * (κ + 1)
      else if i.1 = 1 then α * κ / 2 - 1 else α * κ / ((i.1 : K) + 1) := by
  rw [sobolevX_apply, ite_eq_left rfl]

/-- Superdiagonal entries `X_n(j, j + 1) = â_j` for `j + 1 < n`. -/
theorem sobolevX_apply_superdiag {K : Type*} [Field K] (α κ : K) {n : ℕ}
    {j : ℕ} (hj : j + 1 < n) :
    sobolevX α κ n ⟨j, by omega⟩ ⟨j + 1, hj⟩ =
      -(((j : K) + 1 + α) * ((j : K) + 1 + κ)) / ((j : K) + 1) := by
  rw [sobolevX_apply]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left rfl]

/-- Diagonal entries `X_n(j, j) = b̂_j` for `1 ≤ j`. -/
theorem sobolevX_apply_diag {K : Type*} [Field K] (α κ : K) {n : ℕ}
    {j : Fin n} (hj : 1 ≤ j.1) :
    sobolevX α κ n j j = 2 * (j.1 : K) + 1 + α + κ := by
  rw [sobolevX_apply, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

/-- Subdiagonal entries `X_n(j + 1, j) = ĉ_{j+1}` for `1 ≤ j` and `j + 1 < n`. -/
theorem sobolevX_apply_subdiag {K : Type*} [Field K] (α κ : K) {n : ℕ}
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 < n) :
    sobolevX α κ n ⟨j + 1, hj2⟩ ⟨j, by omega⟩ = -((j : K) + 1) := by
  rw [sobolevX_apply]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

/-- Entries of `sobolevX α κ n` strictly above the first superdiagonal vanish. -/
theorem sobolevX_apply_zero_of_lt {K : Type*} [Field K] (α κ : K) {n : ℕ}
    {i j : Fin n} (hij : i.1 + 1 < j.1) : sobolevX α κ n i j = 0 := by
  rw [sobolevX_apply]; split_ifs <;> first | omega | rfl

/-- Entries of `sobolevX α κ n` below the first subdiagonal outside column `0` vanish. -/
theorem sobolevX_apply_zero_of_gt {K : Type*} [Field K] (α κ : K) {n : ℕ}
    {i j : Fin n} (hj : 1 ≤ j.1) (hij : j.1 + 1 < i.1) : sobolevX α κ n i j = 0 := by
  rw [sobolevX_apply]; split_ifs <;> first | omega | rfl

section ColumnSums

/-- Column-sum cancellation `a_m + b_{m+1} + c_{m+2} + d_{m+3} = 0` over any ring `R`. -/
theorem sobolevRecA_add_sobolevRecB_succ_add_sobolevRecC_add_sobolevRecD
    {R : Type*} [Ring R] (α κ : R) (m : ℕ) :
    sobolevRecA α κ m + sobolevRecB α κ (m + 1) +
      sobolevRecC α κ (m + 2) + sobolevRecD (m + 3) = 0 := by
  rw [sobolevRecA_def, sobolevRecB_def, sobolevRecC_def, sobolevRecD_def]; push_cast
  let A : R := (m : R) + α + 1; let B : R := (m : R) + κ + 1
  have hAB : (((m : R) + 1) + α + 1) * (((m : R) + 1) + κ + 1) = A * B + A + B + 1 := by
    dsimp only [A, B]
    rw [show ((m : R) + 1) + α + 1 = ((m : R) + α + 1) + 1 by abel,
      show ((m : R) + 1) + κ + 1 = ((m : R) + κ + 1) + 1 by abel,
      add_mul, mul_add, one_mul, mul_one]; abel
  have h1 : -(((m : R) + α + 1) * ((m : R) + κ + 1)) +
      (((m : R) + 1) * (2 * ((m : R) + 1) + α + κ + 1) +
        (((m : R) + 1) + α + 1) * (((m : R) + 1) + κ + 1)) =
      ((m : R) + 2) * (2 * (m : R) + 3 + α + κ) := by
    change -(A * B) + _ = _
    rw [hAB, show 2 * ((m : R) + 1) + α + κ + 1 = 2 * (m : R) + 3 + α + κ by
      rw [mul_add, mul_one, show (3 : R) = 2 + 1 by norm_num]; abel]
    have hsum : A + B + 1 = 2 * (m : R) + 3 + α + κ := by
      dsimp only [A, B]; rw [two_mul, show (3 : R) = 1 + 1 + 1 by norm_num]; abel
    calc -(A * B) + (((m : R) + 1) * (2 * (m : R) + 3 + α + κ) + (A * B + A + B + 1))
      _ = ((m : R) + 1) * (2 * (m : R) + 3 + α + κ) + (2 * (m : R) + 3 + α + κ) := by
          rw [← hsum]; abel
      _ = ((m : R) + 2) * (2 * (m : R) + 3 + α + κ) := by
          rw [← add_one_mul ((m : R) + 1), add_assoc, show (1 : R) + 1 = 2 by norm_num]
  have h2 : ((m : R) + 2) * (2 * (m : R) + 3 + α + κ) +
      -(((m : R) + 2) * (3 * ((m : R) + 2) + α + κ)) = -(((m : R) + 2) * ((m : R) + 3)) := by
    have hdiff : (2 * (m : R) + 3 + α + κ) - (3 * ((m : R) + 2) + α + κ) = -((m : R) + 3) := by
      rw [two_mul, show (3 : R) * ((m : R) + 2) = ((m : R) + 2) + ((m : R) + 2) + ((m : R) + 2)
        from by rw [show (3 : R) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul],
        show (3 : R) = 1 + 1 + 1 by norm_num, show (2 : R) = 1 + 1 by norm_num]; abel
    rw [← sub_eq_add_neg, ← mul_sub, hdiff, mul_neg]
  have h3 : (((m : R) + 3) - 1) * ((m : R) + 3) = ((m : R) + 2) * ((m : R) + 3) := by
    rw [show ((m : R) + 3) - 1 = (m : R) + 2 by
      rw [show (3 : R) = 2 + 1 by norm_num, ← add_assoc, add_sub_cancel_right]]
  rw [h1, h2, h3, neg_add_cancel]

/-- Superdiagonal entry ratio `(a_m) / (m + 1) = -((m + 1 + α) * (m + 1 + κ)) / (m + 1)`
in `X_n = B_n⁻¹ A_n`. -/
theorem sobolevRecA_div_eq {K : Type*} [Field K] (α κ : K) (m : ℕ) :
    sobolevRecA α κ m / ((m : K) + 1) =
      -(((m : K) + 1 + α) * ((m : K) + 1 + κ)) / ((m : K) + 1) := by
  rw [sobolevRecA_def]; ring

/-- Diagonal entry ratio `(a_m + b_{m+1}) / (m + 2) = 2(m + 1) + 1 + α + κ` in
`X_n = B_n⁻¹ A_n` over any characteristic-zero field `K`. -/
theorem sobolevRecA_add_sobolevRecB_succ_div {K : Type*} [Field K] [CharZero K]
    (α κ : K) (m : ℕ) :
    (sobolevRecA α κ m + sobolevRecB α κ (m + 1)) / ((m : K) + 2) =
      2 * ((m + 1 : ℕ) : K) + 1 + α + κ := by
  rw [sobolevRecA_def, sobolevRecB_def]
  have hnz : (m : K) + 2 ≠ 0 := by
    rw [show (m : K) + 2 = ((m + 2 : ℕ) : K) by push_cast; rfl]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
  push_cast; field_simp [hnz]; ring

/-- Subdiagonal entry ratio `(a_m + b_{m+1} + c_{m+2}) / (m + 3) = -(m + 2)` in
`X_n = B_n⁻¹ A_n` over any characteristic-zero field `K`. -/
theorem sobolevRecA_add_sobolevRecB_succ_add_sobolevRecC_div {K : Type*} [Field K] [CharZero K]
    (α κ : K) (m : ℕ) :
    (sobolevRecA α κ m + sobolevRecB α κ (m + 1) + sobolevRecC α κ (m + 2)) / ((m : K) + 3) =
      -(((m + 1 : ℕ) : K) + 1) := by
  rw [sobolevRecA_def, sobolevRecB_def, sobolevRecC_def]
  have hnz : (m : K) + 3 ≠ 0 := by
    rw [show (m : K) + 3 = ((m + 3 : ℕ) : K) by push_cast; rfl]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 2))
  push_cast; field_simp [hnz]; ring

/-- First-column entry `(b_0 + c_1) / 2 = α * κ / 2 - 1` over characteristic-zero fields. -/
theorem sobolevRecB_zero_add_sobolevRecC_one_div_two {K : Type*} [Field K] [CharZero K]
    (α κ : K) :
    (sobolevRecB α κ 0 + sobolevRecC α κ 1) / 2 = α * κ / 2 - 1 := by
  rw [sobolevRecB_def, sobolevRecC_def]
  have h2 : (2 : K) ≠ 0 := by norm_num
  push_cast; field_simp [h2]; ring

/-- First-column entry `(b_0 + c_1 + d_2) / (i + 1) = α * κ / (i + 1)`. -/
theorem sobolevRecB_zero_add_sobolevRecC_one_add_sobolevRecD_two_div {K : Type*} [Field K]
    (α κ : K) (i : ℕ) :
    (sobolevRecB α κ 0 + sobolevRecC α κ 1 + sobolevRecD 2) / ((i : K) + 1) =
      α * κ / ((i : K) + 1) := by
  rw [sobolevRecB_def, sobolevRecC_def, sobolevRecD_def]; push_cast; ring

end ColumnSums

/-- Factorization `B_n * X_n = A_n` over any characteristic-zero field `K`. -/
theorem sobolevB_mul_sobolevX_eq_sobolevA {K : Type*} [Field K] [CharZero K]
    (α κ : K) (n : ℕ) :
    sobolevB K n * sobolevX α κ n = sobolevA α κ n := by
  ext i j
  change (sobolevB K n *ᵥ fun k ↦ sobolevX α κ n k j) i = sobolevA α κ n i j
  rw [sobolevB_mulVec_apply]
  rcases hj : j.1 with _ | m
  · have hj0 : j.1 = 0 := hj
    by_cases hi0 : i.1 = 0
    · rw [dite_eq_right (by omega)]
      simp [sobolevX_apply, sobolevRecE_def, sobolevRecB_def, hj0, hi0]
    · have hi_pos : 1 ≤ i.1 := by omega
      rw [dite_eq_left hi_pos]
      by_cases hi1 : i.1 = 1
      · simp [sobolevX_apply, sobolevRecE_def, sobolevRecF_def, sobolevRecC_def, hj0, hi1]; ring
      · by_cases hi2 : i.1 = 2
        · simp [sobolevX_apply, sobolevRecE_def, sobolevRecF_def, sobolevRecD_def, hj0, hi2]; ring
        · rw [sobolevX_apply, sobolevX_apply, sobolevA_apply]; dsimp only
          rw [ite_eq_left hj0, ite_eq_right hi0, ite_eq_right hi1,
            ite_eq_left hj0, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), sobolevRecE_def, sobolevRecF_def]
          have hd1 : (i.1 : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i.1
          have hd2 : ((i.1 - 1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (i.1 - 1)
          rw [show ((i.1 - 1 : ℕ) : K) + 1 = (i.1 : K) by
            rw [Nat.cast_sub hi_pos, Nat.cast_one, sub_add_cancel]] at hd2 ⊢
          field_simp [hd1, hd2]; ring
  · have hm1_ne0 : ¬ (j.1 = 0) := by omega
    by_cases h0 : i.1 = m
    · have hB : sobolevRecE i.1 * sobolevX α κ n i j = sobolevRecA α κ i.1 := by
        rw [sobolevX_apply, ite_eq_right hm1_ne0, ite_eq_left (by omega), sobolevRecE_def,
          sobolevRecA_def]
        have hnz : (i.1 : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i.1
        field_simp [hnz]; ring
      rw [hB, sobolevA_apply, ite_eq_left (by omega)]
      split_ifs with hi1
      · have hzero : sobolevX α κ n ⟨i.1 - 1, by omega⟩ j = 0 := by
          rw [sobolevX_apply]; dsimp only
          rw [ite_eq_right hm1_ne0, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
        rw [hzero, mul_zero, add_zero]
      · rw [add_zero]
    · by_cases h1 : i.1 = m + 1
      · rw [dite_eq_left (by omega), sobolevX_apply, sobolevX_apply, sobolevA_apply]; dsimp only
        rw [ite_eq_right hm1_ne0, ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_right hm1_ne0, ite_eq_left (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega), sobolevRecE_def, sobolevRecF_def, sobolevRecB_def, h1, hj]
        have hnz : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        rw [show (m + 1 - 1 : ℕ) = m by omega]; push_cast; field_simp [hnz]; ring
      · by_cases h2 : i.1 = m + 2
        · rw [dite_eq_left (by omega), sobolevX_apply, sobolevX_apply, sobolevA_apply]; dsimp only
          rw [ite_eq_right hm1_ne0, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), ite_eq_right hm1_ne0, ite_eq_right (by omega),
            ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), sobolevRecE_def, sobolevRecF_def, sobolevRecC_def, h2, hj]
          push_cast; ring
        · by_cases h3 : i.1 = m + 3
          · rw [dite_eq_left (by omega), sobolevX_apply, sobolevX_apply, sobolevA_apply]; dsimp only
            rw [ite_eq_right hm1_ne0, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right hm1_ne0, ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
              sobolevRecE_def, sobolevRecF_def, sobolevRecD_def, h3, hj]
            push_cast; ring
          · have hX0 : sobolevX α κ n i j = 0 := by
              rw [sobolevX_apply, ite_eq_right hm1_ne0, ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega)]
            have hA0 : sobolevA α κ n i j = 0 := by
              rw [sobolevA_apply, ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega)]
            rw [hX0, hA0, mul_zero, zero_add]
            split_ifs with hi1
            · have hXm1 : sobolevX α κ n ⟨i.1 - 1, by omega⟩ j = 0 := by
                rw [sobolevX_apply]; dsimp only
                rw [ite_eq_right hm1_ne0, ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega)]
              rw [hXm1, mul_zero]
            · rfl

/-- Similarity reduction `B_n⁻¹ * A_n = X_n` over any characteristic-zero field `K`. -/
theorem sobolevB_inv_mul_sobolevA_eq_sobolevX {K : Type*} [Field K] [CharZero K]
    (α κ : K) (n : ℕ) :
    (sobolevB K n)⁻¹ * sobolevA α κ n = sobolevX α κ n := by
  rw [← sobolevB_mul_sobolevX_eq_sobolevA, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_sobolevB K n), Matrix.one_mul]

end TheoremOne

/-! ### Section 5: Characteristic Polynomial, Spectrum, and Roots of `X_n` -/

section CharacteristicPolynomial

private lemma charmatrix_sobolevX_mul_sobolevB_eq {K : Type*} [Field K] [CharZero K]
    (α κ : K) (n : ℕ) :
    (sobolevB K n).map C * (sobolevX α κ n).charmatrix =
      (X : K[X]) • (sobolevB K n).map C - (sobolevA α κ n).map C := by
  rw [charmatrix, Matrix.mul_sub, RingHom.mapMatrix_apply, ← Matrix.map_mul,
    sobolevB_mul_sobolevX_eq_sobolevA]
  congr 1; ext i j; simp [Matrix.mul_apply, Matrix.scalar_apply, diagonal_apply]

/-- **Exact proportionality of the characteristic polynomial of `X_n` and `L_n`**:
over any characteristic-zero field `K`, assuming `α + 1 + k ≠ 0` and `κ + 1 + k ≠ 0` for all
`k < n`,
`(sobolevX α κ n).charpoly = C ((n !)⁻¹ * ∏ i : Fin n, sobolevRecA α κ i) * L_n`. -/
theorem charpoly_sobolevX_eq {K : Type*} [Field K] [CharZero K] {α κ : K} {n : ℕ}
    (h : ∀ k < n, α + 1 + (k : K) ≠ 0 ∧ κ + 1 + (k : K) ≠ 0) :
    (sobolevX α κ n).charpoly =
      C (((n ! : K)⁻¹) * ∏ i : Fin n, sobolevRecA α κ i.1) *
        sobolevHypergeometricPoly K α κ n := by
  rcases n with _ | m
  · simp
  · have hn : 1 ≤ m + 1 := Nat.succ_pos m
    let P : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] :=
      (X : K[X]) • (sobolevB K (m + 1)).map C - (sobolevA α κ (m + 1)).map C
    have hdetP : P.det = C ((m + 1)! : K) * (sobolevX α κ (m + 1)).charpoly := by
      dsimp only [P]; rw [← charmatrix_sobolevX_mul_sobolevB_eq α κ (m + 1), det_mul,
        ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_sobolevB, charpoly]
    have hmul := congrArg (fun u ↦ (P.adjugate *ᵥ u) 0) (pencil_mulVec_sobolevPolyVecPoly hn h 1)
    have hlhs : (P.adjugate *ᵥ (P *ᵥ sobolevPolyVecPoly α κ 1 (m + 1))) 0 = P.det := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
        sobolevPolyVecPoly_apply, Fin.val_zero, sobolevHypergeometricPoly_zero, map_one,
        mul_one, mul_one]
    have hrhs : (P.adjugate *ᵥ ((C (sobolevRecA α κ (m + 1 - 1)) *
        (C 1 * sobolevHypergeometricPoly K α κ (m + 1))) • Pi.single (Fin.last m) 1)) 0 =
        P.adjugate 0 (Fin.last m) *
          (C (sobolevRecA α κ m) * sobolevHypergeometricPoly K α κ (m + 1)) := by
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
        Finset.sum_eq_single (Fin.last m)]
      · rw [Pi.single_eq_same, mul_one, map_one, one_mul, mul_comm, Nat.add_sub_cancel]
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hlhs, show (⟨m + 1 - 1, Nat.sub_lt hn one_pos⟩ : Fin (m + 1)) = Fin.last m from rfl,
      hrhs] at hmul
    let S : Matrix (Fin m) (Fin m) K[X] :=
      P.submatrix (Fin.last m).succAbove (0 : Fin (m + 1)).succAbove
    have hS_apply : ∀ r c : Fin m, S r c = P r.castSucc c.succ := fun r c ↦ by
      simp [S, Fin.succAbove_last, Fin.succAbove_zero]
    have hS_tri : S.IsLowerTriangular := by
      intro r c hrc; have hlt : r.1 < c.1 := hrc; rw [hS_apply]
      have hB0 : sobolevB K (m + 1) r.castSucc c.succ = 0 := by
        rw [sobolevB_apply, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> first | omega | rfl
      have hA0 : sobolevA α κ (m + 1) r.castSucc c.succ = 0 :=
        sobolevA_apply_eq_zero_of_lt α κ (by simp; omega)
      dsimp only [P]; rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
        Matrix.map_apply, hB0, hA0, map_zero, mul_zero, sub_self]
    have hS_diag : ∀ r : Fin m, S r r = -C (sobolevRecA α κ r.1) := by
      intro r; rw [hS_apply]
      have hB0 : sobolevB K (m + 1) r.castSucc r.succ = 0 := by
        rw [sobolevB_apply, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> first | omega | rfl
      have hA : sobolevA α κ (m + 1) r.castSucc r.succ = sobolevRecA α κ r.1 := by
        rw [sobolevA_apply, Fin.val_castSucc, Fin.val_succ, ite_eq_left rfl]
      dsimp only [P]; rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
        Matrix.map_apply, hB0, hA, map_zero, mul_zero, zero_sub]
    have hadj : P.adjugate 0 (Fin.last m) = ∏ r : Fin m, C (sobolevRecA α κ r.1) := by
      rw [adjugate_fin_succ_eq_det_submatrix, det_of_isLowerTriangular S hS_tri]
      have hprod : (∏ r : Fin m, S r r) =
          (-1 : K[X]) ^ m * ∏ r : Fin m, C (sobolevRecA α κ r.1) := by
        rw [Finset.prod_congr rfl fun r _ ↦ hS_diag r, Finset.prod_neg, Finset.card_fin]
      rw [Fin.val_last, Fin.val_zero, add_zero, hprod, ← mul_assoc, ← pow_add,
        ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    have hprod_all : (∏ r : Fin m, C (sobolevRecA α κ r.1)) * C (sobolevRecA α κ m) =
        C (∏ i : Fin (m + 1), sobolevRecA α κ i.1) := by
      rw [map_prod, Fin.prod_univ_castSucc]; rfl
    rw [hadj, ← mul_assoc, hprod_all] at hmul
    have hP_eq : C ((m + 1)! : K) * (sobolevX α κ (m + 1)).charpoly =
        C (∏ i : Fin (m + 1), sobolevRecA α κ i.1) *
          sobolevHypergeometricPoly K α κ (m + 1) := hdetP.symm.trans hmul
    have hfac : ((m + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
    have hchar := congrArg (C (((m + 1)! : K)⁻¹) * ·) hP_eq
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hfac, C_1, one_mul, ← mul_assoc, ← C_mul] at hchar
    exact hchar

/-- Under `α + 1 + k ≠ 0` and `κ + 1 + k ≠ 0` for all `k < n`, a scalar `x : K` is a root of
`sobolevHypergeometricPoly K α κ n` iff `x ∈ spectrum K (sobolevX α κ n)`. -/
theorem eval_sobolevHypergeometricPoly_eq_zero_iff_mem_spectrum_sobolevX
    {K : Type*} [Field K] [CharZero K] {α κ : K} {n : ℕ}
    (h : ∀ k < n, α + 1 + (k : K) ≠ 0 ∧ κ + 1 + (k : K) ≠ 0) (x : K) :
    (sobolevHypergeometricPoly K α κ n).eval x = 0 ↔ x ∈ spectrum K (sobolevX α κ n) := by
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def, charpoly_sobolevX_eq h, eval_mul, eval_C,
    mul_eq_zero]
  have hfac : ((n ! : K)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hprod : (∏ i : Fin n, sobolevRecA α κ i.1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (sobolevRecA_ne_zero_iff α κ i.1).mpr (h i.1 i.2)
  simp [mul_ne_zero hfac hprod]

/-- Under `α + 1 + k ≠ 0` and `κ + 1 + k ≠ 0` for all `k < n`, the root multiset of
`sobolevHypergeometricPoly K α κ n` equals the root multiset of `(sobolevX α κ n).charpoly`. -/
theorem roots_sobolevHypergeometricPoly_eq_roots_charpoly_sobolevX
    {K : Type*} [Field K] [CharZero K] {α κ : K} {n : ℕ}
    (h : ∀ k < n, α + 1 + (k : K) ≠ 0 ∧ κ + 1 + (k : K) ≠ 0) :
    (sobolevHypergeometricPoly K α κ n).roots = (sobolevX α κ n).charpoly.roots := by
  rw [charpoly_sobolevX_eq h, roots_C_mul]
  have hfac : ((n ! : K)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hprod : (∏ i : Fin n, sobolevRecA α κ i.1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (sobolevRecA_ne_zero_iff α κ i.1).mpr (h i.1 i.2)
  exact mul_ne_zero hfac hprod

end CharacteristicPolynomial

/-! ### Section 6: Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness at `n = 3`, `α = 1`, `κ = 1` over `ℚ` and `ℝ`:
explicit `3 × 3` Hessenberg-plus-spike matrix `sobolevX`, exact determinant `96`,
and exact match between `(sobolevX 1 1 3).charpoly` and `-96 * L_3(X)`. -/
theorem sobolevX_fin_three_witness :
    sobolevX (1 : ℚ) 1 3 = Matrix.of (fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 0 => 4 | 0, 1 => -4 | 1, 0 => -1 / 2 | 1, 1 => 5 | 1, 2 => -9 / 2
        | 2, 0 => 1 / 3 | 2, 1 => -2 | 2, 2 => 7 | _, _ => 0) ∧
      (sobolevX (1 : ℚ) 1 3).det = 96 ∧
      (sobolevX (1 : ℝ) 1 3).det = 96 ∧
      (sobolevX (1 : ℚ) 1 3).charpoly = X ^ 3 - C (16 : ℚ) * X ^ 2 + C 72 * X - C 96 ∧
      (sobolevX (1 : ℝ) 1 3).charpoly = C (-96 : ℝ) * sobolevHypergeometricPoly ℝ 1 1 3 := by
  have hmat : sobolevX (1 : ℚ) 1 3 = Matrix.of (fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => 4 | 0, 1 => -4 | 1, 0 => -1 / 2 | 1, 1 => 5 | 1, 2 => -9 / 2
      | 2, 0 => 1 / 3 | 2, 1 => -2 | 2, 2 => 7 | _, _ => 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [sobolevX_apply]
  have hdetQ : (sobolevX (1 : ℚ) 1 3).det = 96 := by
    rw [Matrix.det_fin_three]; norm_num [sobolevX_apply]
  have hdetR : (sobolevX (1 : ℝ) 1 3).det = 96 := by
    rw [Matrix.det_fin_three]; norm_num [sobolevX_apply]
  have hnonvanQ : ∀ k : ℕ, k < 3 → (1 : ℚ) + 1 + (k : ℚ) ≠ 0 ∧ (1 : ℚ) + 1 + (k : ℚ) ≠ 0 := by
    intro k _; have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k; constructor <;> linarith
  have hnonvanR : ∀ k : ℕ, k < 3 → (1 : ℝ) + 1 + (k : ℝ) ≠ 0 ∧ (1 : ℝ) + 1 + (k : ℝ) ≠ 0 := by
    intro k _; have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; constructor <;> linarith
  have hcpQ : (sobolevX (1 : ℚ) 1 3).charpoly =
      X ^ 3 - C (16 : ℚ) * X ^ 2 + C 72 * X - C 96 := by
    rw [charpoly_sobolevX_eq hnonvanQ]
    have hpoly : sobolevHypergeometricPoly ℚ 1 1 3 =
        1 - C (3 / 4 : ℚ) * X + C (1 / 6 : ℚ) * X ^ 2 - C (1 / 96 : ℚ) * X ^ 3 := by
      rw [sobolevHypergeometricPoly_def, sum_range_succ, sum_range_succ, sum_range_succ,
        sum_range_one]
      simp only [Nat.cast_ofNat, ascPochhammer_zero, eval_one, mul_one, div_one, pow_zero, map_one,
        ascPochhammer_one, eval_X, pow_one, ascPochhammer_succ_eval, Nat.cast_one]
      norm_num; ring
    have hscalar : (((3 ! : ℚ)⁻¹) * ∏ i : Fin 3, sobolevRecA (1 : ℚ) 1 i.1) = -96 := by
      rw [Fin.prod_univ_three]; norm_num [sobolevRecA_def]
    rw [hscalar, hpoly]
    simp only [mul_sub, mul_add, mul_one, ← mul_assoc, ← C_mul]
    norm_num; simp only [map_ofNat]; ring
  have hcpR : (sobolevX (1 : ℝ) 1 3).charpoly =
      C (-96 : ℝ) * sobolevHypergeometricPoly ℝ 1 1 3 := by
    rw [charpoly_sobolevX_eq hnonvanR]
    have hscalar : (((3 ! : ℝ)⁻¹) * ∏ i : Fin 3, sobolevRecA (1 : ℝ) 1 i.1) = -96 := by
      rw [Fin.prod_univ_three]; norm_num [sobolevRecA_def]
    rw [hscalar]
  exact ⟨hmat, hdetQ, hdetR, hcpQ, hcpR⟩

end Papers.«arxiv_2503_20567»
