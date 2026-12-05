module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Cleve, Zhiqian Ding, Luke
   Schaeffer, "Improved Clifford operations in constant commutative depth", arXiv:2510.04921,
   https://arxiv.org/abs/2510.04921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2510_04921.LinearOps
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Krylov Companion Normal Form and Commutator Closure over `𝔽₂`

This module provides the foundational algebra for Thompson's commutator theorem (`thm:commutator`,
Section 4.1 of `arXiv:2510.04921`): group commutator closure lemmas over `GL (Fin n) (ZMod 2)`,
rectangular block-diagonal `GL` constructors, concrete small commutator witnesses, a self-contained
Krylov basis characterization of binary companion matrices, and similarity of upper-unitriangular
all-`1`-superdiagonal matrices to `companionMat m ((X + 1) ^ m)`.

## Main definitions

* `Papers.arxiv_2510_04921.companionMat`: `(d × d)` companion matrix of `p : (ZMod 2)[X]`.
* `Papers.arxiv_2510_04921.IsCommutator`, `MatIsCommutator`: commutator predicates in
  `GL (Fin n) (ZMod 2)`.
* `Papers.arxiv_2510_04921.fromBlocksFin'`, `blockDiagGL'`, `reindexGL`: rectangular block
  matrix and `GL` constructors.
* `Papers.arxiv_2510_04921.jordanOne`, `jordanOneGL`: `(m × m)` Jordan block with eigenvalue `1`.

## Main results

* `Papers.arxiv_2510_04921.toMatrix_eq_companionMat_of_krylov`: Krylov basis characterization.
* `Papers.arxiv_2510_04921.exists_conj_companion_of_upperHessenberg`: Hessenberg similarity.
* `Papers.arxiv_2510_04921.upperUnitri_conj_companion_X_add_one_pow`: upper-unitriangular
  Jordan similarity (`poly_zmod2_neg_one_pow`).
* `Papers.arxiv_2510_04921.jordanOne_inv_conj`: `J_{d+1}(1)` is conjugate to its own inverse.
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Polynomial Finset

/-! ### Basic `ZMod 2` and polynomial arithmetic -/

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

theorem zmod2_neg (a : ZMod 2) : -a = a := by fin_cases a <;> rfl

theorem zmod2_sub (a b : ZMod 2) : a - b = a + b := by fin_cases a <;> fin_cases b <;> rfl

theorem poly_zmod2_neg (p : (ZMod 2)[X]) : -p = p := by
  ext n; exact zmod2_neg (p.coeff n)

theorem poly_zmod2_sub (p q : (ZMod 2)[X]) : p - q = p + q := by
  ext n; exact zmod2_sub (p.coeff n) (q.coeff n)

theorem poly_zmod2_add_self (p : (ZMod 2)[X]) : p + p = 0 := by
  ext n; exact zmod2_add_self (p.coeff n)

theorem poly_zmod2_neg_one_pow (k : ℕ) : (-1 : (ZMod 2)[X]) ^ k = 1 := by
  rw [poly_zmod2_neg, one_pow]

theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m :=
  map_sum (Polynomial.lcoeff (ZMod 2) m) f s

/-! ### Rectangular block matrices on `Fin (a + b)` -/

/-- Reindex a `2 × 2` block matrix on `Fin a ⊕ Fin b` to `Fin (a + b)`. -/
def fromBlocksFin' {R : Type*} {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R)
    (C : Matrix (Fin b) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin (a + b)) (Fin (a + b)) R :=
  (Matrix.fromBlocks A B C D).reindex finSumFinEquiv finSumFinEquiv

theorem fromBlocksFin'_apply {R : Type*} {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R)
    (C : Matrix (Fin b) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) (i j : Fin (a + b)) :
    fromBlocksFin' A B C D i j =
      Matrix.fromBlocks A B C D (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by rfl

theorem fromBlocksFin'_mul {R : Type*} [CommRing R] {a b : ℕ}
    (A₁ : Matrix (Fin a) (Fin a) R) (B₁ : Matrix (Fin a) (Fin b) R)
    (C₁ : Matrix (Fin b) (Fin a) R) (D₁ : Matrix (Fin b) (Fin b) R)
    (A₂ : Matrix (Fin a) (Fin a) R) (B₂ : Matrix (Fin a) (Fin b) R)
    (C₂ : Matrix (Fin b) (Fin a) R) (D₂ : Matrix (Fin b) (Fin b) R) :
    fromBlocksFin' A₁ B₁ C₁ D₁ * fromBlocksFin' A₂ B₂ C₂ D₂ =
      fromBlocksFin' (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  simp only [fromBlocksFin', Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

theorem fromBlocksFin'_one {R : Type*} [CommRing R] (a b : ℕ) :
    fromBlocksFin' (1 : Matrix (Fin a) (Fin a) R) 0 0 (1 : Matrix (Fin b) (Fin b) R) = 1 := by
  ext i j
  rw [fromBlocksFin'_apply, Matrix.one_apply]
  cases hi : finSumFinEquiv.symm i with
  | inl x =>
    cases hj : finSumFinEquiv.symm j with
    | inl y =>
      have hiff : x = y ↔ i = j := by
        constructor
        · rintro rfl; exact finSumFinEquiv.symm.injective (hi.trans hj.symm)
        · rintro rfl; exact Sum.inl.inj (hi.symm.trans hj)
      simp [Matrix.one_apply, hiff]
    | inr y =>
      have hne : i ≠ j := by
        rintro rfl; exact Sum.inl_ne_inr (hi.symm.trans hj)
      simp [hne]
  | inr x =>
    cases hj : finSumFinEquiv.symm j with
    | inl y =>
      have hne : i ≠ j := by
        rintro rfl; exact Sum.inr_ne_inl (hi.symm.trans hj)
      simp [hne]
    | inr y =>
      have hiff : x = y ↔ i = j := by
        constructor
        · rintro rfl; exact finSumFinEquiv.symm.injective (hi.trans hj.symm)
        · rintro rfl; exact Sum.inr.inj (hi.symm.trans hj)
      simp [Matrix.one_apply, hiff]

/-! ### Companion matrix and commutator closure -/

/-- The `(d × d)` companion matrix of `p : (ZMod 2)[X]` (subdiagonal `1`s and last column
`p.coeff i`, using `-a = a` in `ZMod 2`). -/
def companionMat (d : ℕ) (p : (ZMod 2)[X]) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  fun i j => if j.val + 1 = d then p.coeff i.val else if i.val = j.val + 1 then 1 else 0

theorem companionMat_apply {d : ℕ} (p : (ZMod 2)[X]) (i j : Fin d) :
    companionMat d p i j =
      if j.val + 1 = d then p.coeff i.val else if i.val = j.val + 1 then 1 else 0 := by rfl

/-- A matrix `M ∈ GL(n, 𝔽₂)` is a group commutator `P Q P⁻¹ Q⁻¹`. -/
def IsCommutator {n : ℕ} (M : GL (Fin n) (ZMod 2)) : Prop :=
  ∃ P Q : GL (Fin n) (ZMod 2), M = P * Q * P⁻¹ * Q⁻¹

theorem isCommutator_iff {n : ℕ} {M : GL (Fin n) (ZMod 2)} :
    IsCommutator M ↔ ∃ P Q : GL (Fin n) (ZMod 2), M = P * Q * P⁻¹ * Q⁻¹ :=
  Iff.rfl

/-- Construct a `GL (Fin n) (ZMod 2)` from a binary matrix with determinant `1`. -/
noncomputable def glOfDetOne {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : A.det = 1) :
    GL (Fin n) (ZMod 2) :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (by rw [hA]; exact isUnit_one) |>.unit

@[simp] theorem glOfDetOne_val {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : A.det = 1) :
    (glOfDetOne A hA : Matrix (Fin n) (Fin n) (ZMod 2)) = A := by
  simp [glOfDetOne]

/-- Matrix-level commutator predicate: `A` has a `GL` representative that is a commutator. -/
def MatIsCommutator {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∃ (hA : IsUnit A.det), IsCommutator ((Matrix.isUnit_iff_isUnit_det A).mpr hA).unit

theorem isCommutator_iff_mat {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    IsCommutator M ↔ MatIsCommutator M.val := by
  constructor
  · intro h
    refine ⟨(Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit, ?_⟩
    convert h using 1
    exact Units.ext rfl
  · rintro ⟨hA, h⟩
    convert h using 1
    exact Units.ext rfl

theorem isCommutator_one (n : ℕ) : IsCommutator (1 : GL (Fin n) (ZMod 2)) :=
  ⟨1, 1, by simp⟩

theorem matIsCommutator_one (n : ℕ) : MatIsCommutator (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by
  rw [← Units.val_one, ← isCommutator_iff_mat]
  exact isCommutator_one n

theorem IsCommutator.conj {n : ℕ} {M : GL (Fin n) (ZMod 2)} (hM : IsCommutator M)
    (R : GL (Fin n) (ZMod 2)) : IsCommutator (R * M * R⁻¹) := by
  rcases hM with ⟨P, Q, rfl⟩
  refine ⟨R * P * R⁻¹, R * Q * R⁻¹, ?_⟩
  group

theorem gl_conj_cancel {n : ℕ} {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (R : GL (Fin n) (ZMod 2)) (hconj : R.val * A * (R⁻¹ : GL (Fin n) (ZMod 2)).val = B) :
    (R⁻¹ : GL (Fin n) (ZMod 2)).val * B * R.val = A := by
  rw [← hconj]
  calc (R⁻¹ : GL (Fin n) (ZMod 2)).val * (R.val * A * (R⁻¹ : GL (Fin n) (ZMod 2)).val) * R.val
      = ((R⁻¹ : GL (Fin n) (ZMod 2)).val * R.val) * A *
          ((R⁻¹ : GL (Fin n) (ZMod 2)).val * R.val) := by simp only [Matrix.mul_assoc]
    _ = A := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_one]

theorem matIsCommutator_of_conj {n : ℕ} {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (R : GL (Fin n) (ZMod 2)) (hconj : R.val * A * (R⁻¹ : GL (Fin n) (ZMod 2)).val = B)
    (hB : MatIsCommutator B) : MatIsCommutator A := by
  rcases hB with ⟨hBu, hBc⟩
  let Bg : GL (Fin n) (ZMod 2) := ((Matrix.isUnit_iff_isUnit_det B).mpr hBu).unit
  have hval : (R⁻¹ * Bg * R).val = A := gl_conj_cancel R hconj
  have hcomm : IsCommutator (R⁻¹ * Bg * R) := by
    simpa [inv_inv] using hBc.conj R⁻¹
  rw [isCommutator_iff_mat, hval] at hcomm
  exact hcomm

theorem isCommutator_of_mul_conj_inv {n : ℕ} (A B P : GL (Fin n) (ZMod 2))
    (h : P * B⁻¹ * P⁻¹ = A) : IsCommutator (A * B) :=
  ⟨P, B⁻¹, by rw [h, inv_inv]⟩

/-- Block-diagonal `GL` element for possibly distinct block dimensions `a` and `b`. -/
noncomputable def blockDiagGL' {a b : ℕ} (A : GL (Fin a) (ZMod 2)) (B : GL (Fin b) (ZMod 2)) :
    GL (Fin (a + b)) (ZMod 2) where
  val := fromBlocksFin' A.val 0 0 B.val
  inv := fromBlocksFin' A.inv 0 0 B.inv
  val_inv := by
    rw [fromBlocksFin'_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Units.val_inv]
    exact fromBlocksFin'_one a b
  inv_val := by
    rw [fromBlocksFin'_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Units.inv_val]
    exact fromBlocksFin'_one a b

@[simp] theorem blockDiagGL'_val {a b : ℕ} (A : GL (Fin a) (ZMod 2)) (B : GL (Fin b) (ZMod 2)) :
    (blockDiagGL' A B).val = fromBlocksFin' A.val 0 0 B.val := by rfl

theorem blockDiagGL'_mul {a b : ℕ} (A₁ A₂ : GL (Fin a) (ZMod 2)) (B₁ B₂ : GL (Fin b) (ZMod 2)) :
    blockDiagGL' A₁ B₁ * blockDiagGL' A₂ B₂ = blockDiagGL' (A₁ * A₂) (B₁ * B₂) := by
  apply Units.ext
  simp only [Units.val_mul, blockDiagGL'_val, fromBlocksFin'_mul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]

theorem blockDiagGL'_one (a b : ℕ) :
    blockDiagGL' (1 : GL (Fin a) (ZMod 2)) (1 : GL (Fin b) (ZMod 2)) = 1 := by
  apply Units.ext
  simpa only [blockDiagGL'_val, Units.val_one] using fromBlocksFin'_one (R := ZMod 2) a b

theorem blockDiagGL'_inv {a b : ℕ} (A : GL (Fin a) (ZMod 2)) (B : GL (Fin b) (ZMod 2)) :
    (blockDiagGL' A B)⁻¹ = blockDiagGL' A⁻¹ B⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [blockDiagGL'_mul, mul_inv_cancel, mul_inv_cancel, blockDiagGL'_one]

theorem isCommutator_blockDiagGL' {a b : ℕ} {A : GL (Fin a) (ZMod 2)} {B : GL (Fin b) (ZMod 2)}
    (hA : IsCommutator A) (hB : IsCommutator B) : IsCommutator (blockDiagGL' A B) := by
  rcases hA with ⟨P₁, Q₁, rfl⟩
  rcases hB with ⟨P₂, Q₂, rfl⟩
  refine ⟨blockDiagGL' P₁ P₂, blockDiagGL' Q₁ Q₂, ?_⟩
  simp only [blockDiagGL'_inv, blockDiagGL'_mul]

theorem matIsCommutator_fromBlocksFin' {a b : ℕ} {A : Matrix (Fin a) (Fin a) (ZMod 2)}
    {B : Matrix (Fin b) (Fin b) (ZMod 2)} (hA : MatIsCommutator A) (hB : MatIsCommutator B) :
    MatIsCommutator (fromBlocksFin' A 0 0 B) := by
  rcases hA with ⟨huA, hcA⟩
  rcases hB with ⟨huB, hcB⟩
  have h := isCommutator_blockDiagGL' hcA hcB
  rw [isCommutator_iff_mat, blockDiagGL'_val] at h
  exact h

/-- Reindex a `GL` matrix along an index equivalence `σ : Fin m ≃ Fin n`. -/
def reindexGL {m n : ℕ} (σ : Fin m ≃ Fin n) (M : GL (Fin m) (ZMod 2)) : GL (Fin n) (ZMod 2) where
  val := Matrix.reindex σ σ M.val
  inv := Matrix.reindex σ σ M.inv
  val_inv := by
    change M.val.submatrix σ.symm σ.symm * M.inv.submatrix σ.symm σ.symm = 1
    rw [Matrix.submatrix_mul_equiv, M.val_inv]
    ext i j; simp [Matrix.one_apply]
  inv_val := by
    change M.inv.submatrix σ.symm σ.symm * M.val.submatrix σ.symm σ.symm = 1
    rw [Matrix.submatrix_mul_equiv, M.inv_val]
    ext i j; simp [Matrix.one_apply]

@[simp] theorem reindexGL_val {m n : ℕ} (σ : Fin m ≃ Fin n) (M : GL (Fin m) (ZMod 2)) :
    (reindexGL σ M).val = Matrix.reindex σ σ M.val := by rfl

theorem reindexGL_mul {m n : ℕ} (σ : Fin m ≃ Fin n) (A B : GL (Fin m) (ZMod 2)) :
    reindexGL σ (A * B) = reindexGL σ A * reindexGL σ B := by
  apply Units.ext
  change (A.val * B.val).submatrix σ.symm σ.symm =
    A.val.submatrix σ.symm σ.symm * B.val.submatrix σ.symm σ.symm
  exact (Matrix.submatrix_mul_equiv A.val B.val σ.symm σ.symm σ.symm).symm

theorem reindexGL_inv {m n : ℕ} (σ : Fin m ≃ Fin n) (A : GL (Fin m) (ZMod 2)) :
    reindexGL σ A⁻¹ = (reindexGL σ A)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← reindexGL_mul, mul_inv_cancel]
  apply Units.ext
  ext i j; simp [reindexGL, Matrix.reindex_apply, Matrix.one_apply]

theorem isCommutator_reindexGL {m n : ℕ} (σ : Fin m ≃ Fin n) {M : GL (Fin m) (ZMod 2)}
    (hM : IsCommutator M) : IsCommutator (reindexGL σ M) := by
  rcases hM with ⟨P, Q, rfl⟩
  exact ⟨reindexGL σ P, reindexGL σ Q, by simp only [reindexGL_mul, reindexGL_inv]⟩

theorem matIsCommutator_reindex {m n : ℕ} (σ : Fin m ≃ Fin n)
    {A : Matrix (Fin m) (Fin m) (ZMod 2)} (hA : MatIsCommutator A) :
    MatIsCommutator (Matrix.reindex σ σ A) := by
  rcases hA with ⟨hu, hc⟩
  let g := ((Matrix.isUnit_iff_isUnit_det A).mpr hu).unit
  have h1 : IsCommutator (reindexGL σ g) := isCommutator_reindexGL σ hc
  rw [isCommutator_iff_mat, reindexGL_val] at h1
  exact h1

/-! ### Concrete small commutator witnesses -/

/-- `C(X² + X + 1) = !![0, 1; 1, 1]` is a commutator in `GL (Fin 2) (ZMod 2)`. -/
theorem matIsCommutator_cb : MatIsCommutator !![(0 : ZMod 2), 1; 1, 1] := by
  let P : GL (Fin 2) (ZMod 2) :=
    ⟨!![1, 1; 1, 0], !![0, 1; 1, 1], by decide, by decide⟩
  let Q : GL (Fin 2) (ZMod 2) :=
    ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩
  have h : (P * Q * P⁻¹ * Q⁻¹).val = !![(0 : ZMod 2), 1; 1, 1] := by decide
  rw [← h, ← isCommutator_iff_mat]
  exact ⟨P, Q, rfl⟩

/-- `I₁ ⊕ C(X² + 1)` is a commutator in `GL (Fin 3) (ZMod 2)`. -/
theorem matIsCommutator_I1_oplus_Ca :
    MatIsCommutator !![(1 : ZMod 2), 0, 0; 0, 0, 1; 0, 1, 0] := by
  let P : GL (Fin 3) (ZMod 2) :=
    ⟨!![1, 0, 0; 1, 1, 0; 1, 0, 1], !![1, 0, 0; 1, 1, 0; 1, 0, 1], by decide, by decide⟩
  let Q : GL (Fin 3) (ZMod 2) :=
    ⟨!![1, 1, 1; 0, 1, 0; 0, 0, 1], !![1, 1, 1; 0, 1, 0; 0, 0, 1], by decide, by decide⟩
  have h : (P * Q * P⁻¹ * Q⁻¹).val = !![(1 : ZMod 2), 0, 0; 0, 0, 1; 0, 1, 0] := by decide
  rw [← h, ← isCommutator_iff_mat]
  exact ⟨P, Q, rfl⟩

/-- `C(X² + 1) ⊕ C(X² + 1)` is a commutator in `GL (Fin 4) (ZMod 2)`. -/
theorem matIsCommutator_Ca_oplus_Ca :
    MatIsCommutator !![(0 : ZMod 2), 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
  let P : GL (Fin 4) (ZMod 2) :=
    ⟨!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0],
     !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0], by decide, by decide⟩
  let Q : GL (Fin 4) (ZMod 2) :=
    ⟨!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
     !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], by decide, by decide⟩
  have h : (P * Q * P⁻¹ * Q⁻¹).val =
      !![(0 : ZMod 2), 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by decide
  rw [← h, ← isCommutator_iff_mat]
  exact ⟨P, Q, rfl⟩

/-- `C(X² + 1) ⊕ C(X² + 1) ⊕ C(X² + 1)` is a commutator in `GL (Fin 6) (ZMod 2)`. -/
theorem matIsCommutator_Ca_triple :
    MatIsCommutator !![(0 : ZMod 2), 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0] := by
  let P : GL (Fin 6) (ZMod 2) :=
    ⟨!![1, 0, 1, 0, 1, 0; 1, 0, 1, 0, 0, 1; 1, 0, 1, 0, 0, 0;
        1, 0, 0, 1, 0, 0; 1, 1, 0, 0, 0, 0; 1, 1, 1, 0, 0, 0],
     !![0, 0, 1, 0, 1, 1; 0, 0, 1, 0, 0, 1; 0, 0, 0, 0, 1, 1;
        0, 0, 1, 1, 1, 1; 1, 0, 1, 0, 0, 0; 0, 1, 1, 0, 0, 0],
     by decide, by decide⟩
  let Q : GL (Fin 6) (ZMod 2) :=
    ⟨!![1, 0, 1, 1, 0, 0; 0, 1, 1, 1, 0, 0; 0, 0, 1, 0, 0, 0;
        0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0],
     !![1, 0, 1, 1, 0, 0; 0, 1, 1, 1, 0, 0; 0, 0, 1, 0, 0, 0;
        0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0],
     by decide, by decide⟩
  have h : (P * Q * P⁻¹ * Q⁻¹).val =
      !![(0 : ZMod 2), 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0;
         0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0] := by decide
  rw [← h, ← isCommutator_iff_mat]
  exact ⟨P, Q, rfl⟩

/-! ### Krylov similarity to `companionMat` -/

/-- Self-contained Krylov basis theorem: if `b` is a basis of `V` over `ZMod 2` such that
`L (b j.castSucc) = b j.succ` and `aeval L p (b 0) = 0` for monic `p` of degree `d + 1`, then
`LinearMap.toMatrix b b L = companionMat (d + 1) p`. -/
theorem toMatrix_eq_companionMat_of_krylov {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {d : ℕ} (b : Module.Basis (Fin (d + 1)) (ZMod 2) V) (L : Module.End (ZMod 2) V)
    {p : (ZMod 2)[X]} (hp : p.Monic) (hdeg : p.natDegree = d + 1)
    (hshift : ∀ j : Fin d, L (b j.castSucc) = b j.succ)
    (hann : Polynomial.aeval L p (b 0) = 0) :
    LinearMap.toMatrix b b L = companionMat (d + 1) p := by
  have hpow : ∀ r : ℕ, (hr : r < d + 1) → (L ^ r) (b 0) = b ⟨r, hr⟩ := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [pow_succ', mul_apply_eq_comp, ih (by omega)]
      exact hshift ⟨r, by omega⟩
  have hlast : L (b (Fin.last d)) = ∑ i : Fin (d + 1), p.coeff i.val • b i := by
    have hLd : L (b (Fin.last d)) = (L ^ (d + 1)) (b 0) := by
      rw [pow_succ', mul_apply_eq_comp, hpow d (Nat.lt_succ_self d)]; rfl
    have hpoly : p = (X : (ZMod 2)[X]) ^ (d + 1) +
        ∑ i : Fin (d + 1), C (p.coeff i.val) * X ^ i.val := by
      ext m
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hmd : m = d + 1
      · subst hmd
        have hsum : (∑ x : Fin (d + 1), if d + 1 = x.val then p.coeff x.val else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x _; exact ite_eq_right (by omega)
        rw [hsum, add_zero, ite_eq_left rfl, ← hdeg, Polynomial.coeff_natDegree, hp.leadingCoeff]
      · by_cases hmlt : m < d + 1
        · rw [ite_eq_right hmd, zero_add]
          rw [Finset.sum_eq_single (⟨m, hmlt⟩ : Fin (d + 1))]
          · simp
          · intro x _ hx
            exact ite_eq_right (fun h : m = x.val => hx (Fin.ext h.symm))
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hmgt : p.natDegree < m := by omega
          have hsum : (∑ x : Fin (d + 1), if m = x.val then p.coeff x.val else 0) = 0 := by
            apply Finset.sum_eq_zero; intro x _; exact ite_eq_right (by omega)
          rw [ite_eq_right hmd, hsum, add_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hmgt]
    rw [hpoly, map_add, map_pow, Polynomial.aeval_X, map_sum, LinearMap.add_apply,
      LinearMap.sum_apply] at hann
    have hsum_eval : (∑ i : Fin (d + 1),
        (Polynomial.aeval L (C (p.coeff i.val) * X ^ i.val)) (b 0)) =
        ∑ i : Fin (d + 1), p.coeff i.val • b i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_apply_eq_comp,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
        hpow i.val i.isLt]
    rw [hsum_eval] at hann
    have hadd_self : ∀ v : V, v + v = 0 := fun v => by
      have : (1 + 1 : ZMod 2) • v = 0 := by rw [zmod2_add_self, zero_smul]
      simpa [add_smul] using this
    rw [hLd]
    calc (L ^ (d + 1)) (b 0)
        = ((L ^ (d + 1)) (b 0) + ∑ i : Fin (d + 1), p.coeff i.val • b i) +
            ∑ i : Fin (d + 1), p.coeff i.val • b i := by
          rw [add_assoc, hadd_self, add_zero]
      _ = ∑ i : Fin (d + 1), p.coeff i.val • b i := by rw [hann, zero_add]
  ext i j
  rw [LinearMap.toMatrix_apply, companionMat_apply]
  by_cases hj : j.val + 1 = d + 1
  · have hjeq : j = Fin.last d := Fin.ext (by simp; omega)
    subst hjeq
    rw [ite_eq_left hj, hlast, map_sum]
    have hsum_apply :
        (∑ k : Fin (d + 1), b.repr (p.coeff k.val • b k)) i =
          ∑ k : Fin (d + 1), (b.repr (p.coeff k.val • b k)) i :=
      map_sum (Finsupp.applyAddHom i) (fun k : Fin (d + 1) => b.repr (p.coeff k.val • b k)) _
    rw [hsum_apply, Finset.sum_eq_single i]
    · simp [map_smul, Module.Basis.repr_self]
    · intro k _ hk
      simp [map_smul, Module.Basis.repr_self, Finsupp.single_eq_of_ne hk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hj]
    let j' : Fin d := ⟨j.val, by omega⟩
    have hjeq : j = j'.castSucc := Fin.ext rfl
    rw [hjeq, hshift j', Module.Basis.repr_self]
    by_cases hij : i.val = j'.castSucc.val + 1
    · have hieq : j'.succ = i := Fin.ext (by simp [j']; omega)
      rw [ite_eq_left hij, hieq, Finsupp.single_eq_same]
    · have hine : j'.succ ≠ i := fun h => hij (by rw [← h]; rfl)
      rw [ite_eq_right hij]
      exact Finsupp.single_eq_of_ne hine.symm

/-- Construct a `GL` conjugation from an explicit basis `b` whose `toMatrix` equals `C`. -/
theorem exists_gl_conj_of_basis {d : ℕ} (M C : Matrix (Fin d) (Fin d) (ZMod 2))
    (b : Module.Basis (Fin d) (ZMod 2) (Fin d → ZMod 2))
    (hmat : LinearMap.toMatrix b b (Matrix.toLin' M) = C) :
    ∃ P : GL (Fin d) (ZMod 2), P.val * M * (P⁻¹ : GL (Fin d) (ZMod 2)).val = C := by
  let std := Pi.basisFun (ZMod 2) (Fin d)
  refine ⟨⟨b.toMatrix std, std.toMatrix b, b.toMatrix_mul_toMatrix_flip std,
      std.toMatrix_mul_toMatrix_flip b⟩, ?_⟩
  change b.toMatrix std * M * std.toMatrix b = C
  rw [show M = LinearMap.toMatrix std std (Matrix.toLin' M) from by ext i j; simp [std],
    basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix, hmat]

/-- Basis of `Fin d → ZMod 2` whose `j`-th vector is column `j` of `Q : GL (Fin d) (ZMod 2)`. -/
private noncomputable def basisOfGL {d : ℕ} (Q : GL (Fin d) (ZMod 2)) :
    Module.Basis (Fin d) (ZMod 2) (Fin d → ZMod 2) :=
  let e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2) :=
    { toFun := fun v => Q.val *ᵥ v
      invFun := fun v => Q.inv *ᵥ v
      map_add' := fun u v => Matrix.mulVec_add Q.val u v
      map_smul' := fun c v => Matrix.mulVec_smul Q.val c v
      left_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, Q.inv_val, Matrix.one_mulVec]
      right_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, Q.val_inv, Matrix.one_mulVec] }
  (Pi.basisFun (ZMod 2) (Fin d)).map e

private theorem basisOfGL_apply {d : ℕ} (Q : GL (Fin d) (ZMod 2)) (j : Fin d) :
    basisOfGL Q j = fun i => Q.val i j := by
  ext i
  simp only [basisOfGL, Module.Basis.map_apply, Pi.basisFun_apply]
  change (Q.val *ᵥ Pi.single j 1) i = Q.val i j
  simp [Matrix.mulVec_single]

/-- Any upper-Hessenberg matrix `M : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2)` with all `1`s
on the subdiagonal is similar in `GL` to `companionMat (d + 1) M.charpoly`. -/
theorem exists_conj_companion_of_upperHessenberg {d : ℕ}
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2))
    (hsub : ∀ i j : Fin (d + 1), i.val = j.val + 1 → M i j = 1)
    (hzero : ∀ i j : Fin (d + 1), j.val + 1 < i.val → M i j = 0) :
    ∃ P : GL (Fin (d + 1)) (ZMod 2),
      P.val * M * (P⁻¹ : GL (Fin (d + 1)) (ZMod 2)).val = companionMat (d + 1) M.charpoly := by
  have hpow : ∀ r : ℕ, (hr : r < d + 1) →
      ((M ^ r) *ᵥ Pi.single (0 : Fin (d + 1)) 1) ⟨r, hr⟩ = 1 ∧
      ∀ i : Fin (d + 1), r < i.val → ((M ^ r) *ᵥ Pi.single (0 : Fin (d + 1)) 1) i = 0 := by
    intro r
    induction r with
    | zero =>
      intro hr
      constructor
      · rw [pow_zero, Matrix.one_mulVec]; simp
      · intro i hi
        have hne : i ≠ 0 := by intro h; subst h; simp at hi
        rw [pow_zero, Matrix.one_mulVec, Pi.single_eq_of_ne hne]
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨hdiag, hbelow⟩
      have hmul : (M ^ (r + 1)) *ᵥ Pi.single (0 : Fin (d + 1)) 1 =
          M *ᵥ ((M ^ r) *ᵥ Pi.single (0 : Fin (d + 1)) 1) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hmul]
      constructor
      · change ∑ j : Fin (d + 1), M ⟨r + 1, hr⟩ j * ((M ^ r) *ᵥ Pi.single 0 1) j = 1
        rw [Finset.sum_eq_single (⟨r, by omega⟩ : Fin (d + 1))]
        · rw [hsub ⟨r + 1, hr⟩ ⟨r, by omega⟩ rfl, hdiag, mul_one]
        · intro j _ hj
          by_cases hjr : r < j.val
          · rw [hbelow j hjr, mul_zero]
          · have hjlt : j.val < r := by
              have hne : j.val ≠ r := fun h => hj (Fin.ext h)
              omega
            rw [hzero ⟨r + 1, hr⟩ j (by dsimp; omega), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i hi
        change ∑ j : Fin (d + 1), M i j * ((M ^ r) *ᵥ Pi.single 0 1) j = 0
        apply Finset.sum_eq_zero; intro j _
        by_cases hjr : r < j.val
        · rw [hbelow j hjr, mul_zero]
        · rw [hzero i j (by omega), zero_mul]
  let Qmat : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2) :=
    fun i j => ((M ^ j.val) *ᵥ Pi.single (0 : Fin (d + 1)) 1) i
  have hQut : Qmat.IsUpperTriangular := fun i j hij => (hpow j.val j.isLt).2 i hij
  have hQdet : Qmat.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hQut]
    apply Finset.prod_eq_one; intro i _
    exact (hpow i.val i.isLt).1
  let Q : GL (Fin (d + 1)) (ZMod 2) := glOfDetOne Qmat hQdet
  let b := basisOfGL Q
  have hb : ∀ j : Fin (d + 1), b j = (M ^ j.val) *ᵥ Pi.single (0 : Fin (d + 1)) 1 := by
    intro j; ext i; rw [basisOfGL_apply, glOfDetOne_val]
  have hshift : ∀ j : Fin d, Matrix.toLin' M (b j.castSucc) = b j.succ := by
    intro j
    rw [hb, hb]
    change M *ᵥ ((M ^ j.val) *ᵥ Pi.single 0 1) = (M ^ (j.val + 1)) *ᵥ Pi.single 0 1
    rw [pow_succ', Matrix.mulVec_mulVec]
  have hann : Polynomial.aeval (Matrix.toLin' M) M.charpoly (b 0) = 0 := by
    have haev : Polynomial.aeval (Matrix.toLin' M) M.charpoly =
        Matrix.toLin' (Polynomial.aeval M M.charpoly) := by
      change Polynomial.aeval (Matrix.toLinAlgEquiv' M) M.charpoly = Matrix.toLinAlgEquiv' _
      rw [Polynomial.aeval_algHom_apply]
    rw [haev, Matrix.aeval_self_charpoly M, map_zero, LinearMap.zero_apply]
  have hmat := toMatrix_eq_companionMat_of_krylov b (Matrix.toLin' M)
    (Matrix.charpoly_monic M) (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
    hshift hann
  exact exists_gl_conj_of_basis M (companionMat (d + 1) M.charpoly) b hmat

/-- Any upper-unitriangular matrix `B : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2)` with all `1`s
on the superdiagonal is similar in `GL` to `companionMat (d + 1) ((X + 1) ^ (d + 1))`. -/
theorem upperUnitri_conj_companion_X_add_one_pow {d : ℕ}
    (B : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2))
    (hut : B.IsUpperTriangular)
    (hdiag : ∀ i : Fin (d + 1), B i i = 1)
    (hsup : ∀ i j : Fin (d + 1), j.val = i.val + 1 → B i j = 1) :
    ∃ P : GL (Fin (d + 1)) (ZMod 2),
      P.val * B * (P⁻¹ : GL (Fin (d + 1)) (ZMod 2)).val =
        companionMat (d + 1) ((X + 1 : (ZMod 2)[X]) ^ (d + 1)) := by
  let N : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2) := B + 1
  have hN_zero : ∀ i j : Fin (d + 1), j.val ≤ i.val → N i j = 0 := by
    intro i j hij
    dsimp only [N]
    by_cases heq : i = j
    · subst heq; simp [hdiag i, zmod2_add_self]
    · have hlt : j < i := lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr hij) (Ne.symm heq)
      simp [hut hlt, Matrix.one_apply_ne heq]
  have hN_sup : ∀ i j : Fin (d + 1), j.val = i.val + 1 → N i j = 1 := by
    intro i j hij
    have hne : i ≠ j := by intro h; subst h; omega
    simp [N, hsup i j hij, Matrix.one_apply_ne hne]
  let eLast : Fin (d + 1) → ZMod 2 := Pi.single (Fin.last d) 1
  have hNpow : ∀ r : ℕ, (hr : r < d + 1) →
      ((N ^ r) *ᵥ eLast) ⟨d - r, by omega⟩ = 1 ∧
      ∀ i : Fin (d + 1), d - r < i.val → ((N ^ r) *ᵥ eLast) i = 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      constructor
      · rw [pow_zero, Matrix.one_mulVec]; simp [eLast, Fin.last]
      · intro i hi; omega
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨htop, hbelow⟩
      have hmul : (N ^ (r + 1)) *ᵥ eLast = N *ᵥ ((N ^ r) *ᵥ eLast) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hmul]
      constructor
      · change ∑ j : Fin (d + 1), N ⟨d - (r + 1), by omega⟩ j * ((N ^ r) *ᵥ eLast) j = 1
        rw [Finset.sum_eq_single (⟨d - r, by omega⟩ : Fin (d + 1))]
        · rw [hN_sup ⟨d - (r + 1), by omega⟩ ⟨d - r, by omega⟩ (by dsimp; omega), htop, mul_one]
        · intro j _ hj
          by_cases hjgt : d - r < j.val
          · rw [hbelow j hjgt, mul_zero]
          · have hjle : j.val ≤ d - (r + 1) := by
              have hne : j.val ≠ d - r := fun h => hj (Fin.ext h)
              omega
            rw [hN_zero ⟨d - (r + 1), by omega⟩ j (by dsimp; omega), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i hi
        change ∑ j : Fin (d + 1), N i j * ((N ^ r) *ᵥ eLast) j = 0
        apply Finset.sum_eq_zero; intro j _
        by_cases hjgt : d - r < j.val
        · rw [hbelow j hjgt, mul_zero]
        · rw [hN_zero i j (by omega), zero_mul]
  let Qmat : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2) :=
    fun i j => ((N ^ (d - j.val)) *ᵥ eLast) i
  have hQut : Qmat.IsUpperTriangular := by
    intro i j hij
    have hr : d - j.val < d + 1 := by omega
    have hgt : d - (d - j.val) < i.val := by
      have : j.val < i.val := hij; omega
    exact (hNpow (d - j.val) hr).2 i hgt
  have hQdet : Qmat.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hQut]
    apply Finset.prod_eq_one; intro i _
    have hr : d - i.val < d + 1 := by omega
    have h1 := (hNpow (d - i.val) hr).1
    have hi_eq : (⟨d - (d - i.val), by omega⟩ : Fin (d + 1)) = i := Fin.ext (by dsimp; omega)
    rw [hi_eq] at h1
    exact h1
  let Q : GL (Fin (d + 1)) (ZMod 2) := glOfDetOne Qmat hQdet
  let b := (basisOfGL Q).reindex Fin.revPerm
  have hb : ∀ j : Fin (d + 1), b j = (N ^ j.val) *ᵥ eLast := by
    intro j
    ext i
    simp only [b, Module.Basis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      basisOfGL_apply]
    rw [glOfDetOne_val]
    dsimp only [Qmat]
    have hdj : d - (Fin.rev j).val = j.val := by rw [Fin.val_rev]; omega
    rw [hdj]
  have hshift : ∀ j : Fin d, Matrix.toLin' N (b j.castSucc) = b j.succ := by
    intro j
    rw [hb, hb]
    change N *ᵥ ((N ^ j.val) *ᵥ eLast) = (N ^ (j.val + 1)) *ᵥ eLast
    rw [pow_succ', Matrix.mulVec_mulVec]
  have hNann : Polynomial.aeval (Matrix.toLin' N) ((X : (ZMod 2)[X]) ^ (d + 1)) (b 0) = 0 := by
    rw [map_pow, Polynomial.aeval_X, hb]
    change (Matrix.toLin' N ^ (d + 1)) (N ^ 0 *ᵥ eLast) = 0
    have hpow_lin : ∀ k : ℕ, (Matrix.toLin' N ^ k) = Matrix.toLin' (N ^ k) := by
      intro k
      induction k with
      | zero => apply LinearMap.ext; intro v; simp
      | succ k ih =>
        apply LinearMap.ext; intro v
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
        change N *ᵥ (N ^ k *ᵥ v) = (N * N ^ k) *ᵥ v
        rw [Matrix.mulVec_mulVec]
    rw [hpow_lin, pow_zero, Matrix.one_mulVec]
    change (N ^ (d + 1)) *ᵥ eLast = 0
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    ext i
    change ∑ j : Fin (d + 1), N i j * ((N ^ d) *ᵥ eLast) j = 0
    apply Finset.sum_eq_zero; intro j _
    by_cases hj0 : j.val = 0
    · rw [hN_zero i j (by omega), zero_mul]
    · have hgt : d - d < j.val := by omega
      rw [(hNpow d (by omega)).2 j hgt, mul_zero]
  have hmatN := toMatrix_eq_companionMat_of_krylov b (Matrix.toLin' N)
    (Polynomial.monic_X_pow (d + 1)) (Polynomial.natDegree_X_pow (d + 1)) hshift hNann
  rcases exists_gl_conj_of_basis N (companionMat (d + 1) ((X : (ZMod 2)[X]) ^ (d + 1))) b hmatN
    with ⟨P₁, hP₁⟩
  let M₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2) :=
    1 + companionMat (d + 1) ((X : (ZMod 2)[X]) ^ (d + 1))
  have hP₁B : P₁.val * B * (P₁⁻¹ : GL (Fin (d + 1)) (ZMod 2)).val = M₀ := by
    have hBN : B = 1 + N := by
      ext i j
      simp only [N, Matrix.add_apply]
      generalize (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2)) i j = c
      calc B i j = B i j + (c + c) := by rw [zmod2_add_self, add_zero]
        _ = c + (B i j + c) := by ring
    rw [hBN, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, hP₁]
  have hcomp_entry : ∀ i j : Fin (d + 1),
      companionMat (d + 1) ((X : (ZMod 2)[X]) ^ (d + 1)) i j =
        if i.val = j.val + 1 then 1 else 0 := by
    intro i j
    rw [companionMat_apply]
    by_cases hj : j.val + 1 = d + 1
    · rw [ite_eq_left hj, Polynomial.coeff_X_pow, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right hj]
  have hM₀_entry : ∀ i j : Fin (d + 1),
      M₀ i j = if i = j then 1 else if i.val = j.val + 1 then 1 else 0 := by
    intro i j
    simp only [M₀, Matrix.add_apply, Matrix.one_apply, hcomp_entry]
    by_cases heq : i = j
    · subst heq
      have hne : ¬(i.val = i.val + 1) := by omega
      rw [ite_eq_left rfl, ite_eq_right hne, ite_eq_left rfl, add_zero]
    · rw [ite_eq_right heq, ite_eq_right heq, zero_add]
  have hM₀_sub : ∀ i j : Fin (d + 1), i.val = j.val + 1 → M₀ i j = 1 := by
    intro i j hij
    have hne : i ≠ j := by intro h; subst h; omega
    rw [hM₀_entry, ite_eq_right hne, ite_eq_left hij]
  have hM₀_zero : ∀ i j : Fin (d + 1), j.val + 1 < i.val → M₀ i j = 0 := by
    intro i j hij
    have hne : i ≠ j := by intro h; subst h; omega
    have hne1 : ¬(i.val = j.val + 1) := by omega
    rw [hM₀_entry, ite_eq_right hne, ite_eq_right hne1]
  have hM₀_char : M₀.charpoly = (X + 1 : (ZMod 2)[X]) ^ (d + 1) := by
    rw [Matrix.charpoly]
    have hlt : (Matrix.charmatrix M₀).IsLowerTriangular := by
      intro i j hij
      have hne : i ≠ j := ne_of_lt hij
      have hne1 : ¬(i.val = j.val + 1) := by have : i.val < j.val := hij; omega
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, hM₀_entry, ite_eq_right hne, ite_eq_right hne1,
        map_zero, neg_zero]
    rw [Matrix.det_of_isLowerTriangular _ hlt]
    calc ∏ i : Fin (d + 1), Matrix.charmatrix M₀ i i
        = ∏ _i : Fin (d + 1), (X + 1 : (ZMod 2)[X]) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Matrix.charmatrix_apply_eq, hM₀_entry, ite_eq_left rfl, map_one, poly_zmod2_sub]
      _ = (X + 1 : (ZMod 2)[X]) ^ (d + 1) := by simp
  rcases exists_conj_companion_of_upperHessenberg M₀ hM₀_sub hM₀_zero with ⟨P₂, hP₂⟩
  rw [hM₀_char] at hP₂
  refine ⟨P₂ * P₁, ?_⟩
  rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  calc P₂.val * P₁.val * B * ((P₁⁻¹ : GL (Fin (d + 1)) (ZMod 2)).val *
          (P₂⁻¹ : GL (Fin (d + 1)) (ZMod 2)).val)
      = P₂.val * (P₁.val * B * (P₁⁻¹ : GL (Fin (d + 1)) (ZMod 2)).val) *
          (P₂⁻¹ : GL (Fin (d + 1)) (ZMod 2)).val := by simp only [Matrix.mul_assoc]
    _ = companionMat (d + 1) ((X + 1 : (ZMod 2)[X]) ^ (d + 1)) := by rw [hP₁B, hP₂]

/-! ### Jordan block `J_m(1)` and its self-inverse conjugacy -/

/-- `(m × m)` upper Jordan block with eigenvalue `1` over `ZMod 2`. -/
def jordanOne (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  fun i j => if i = j ∨ j.val = i.val + 1 then 1 else 0

theorem jordanOne_apply {m : ℕ} (i j : Fin m) :
    jordanOne m i j = if i = j ∨ j.val = i.val + 1 then 1 else 0 := by rfl

/-- Explicit inverse of `jordanOne m`: upper-triangular all-`1`s matrix over `ZMod 2`. -/
def jordanOneInvMat (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  fun i j => if i ≤ j then 1 else 0

private theorem jordanOne_mul_invMat (m : ℕ) : jordanOne m * jordanOneInvMat m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i.val + 1 < m
  · let p : Fin m := ⟨i.val + 1, hi⟩
    have hip : i ≠ p := by intro h; have := congrArg Fin.val h; simp [p] at this
    have hsub : ∑ r : Fin m, jordanOne m i r * jordanOneInvMat m r j =
        ∑ r ∈ ({i, p} : Finset (Fin m)), jordanOne m i r * jordanOneInvMat m r j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      have hri : r ≠ i := fun h => hr (by simp [h])
      have hrp : r ≠ p := fun h => hr (by simp [h])
      have hne : ¬(i = r ∨ r.val = i.val + 1) := by
        rintro (rfl | h)
        · exact hri rfl
        · exact hrp (Fin.ext (by dsimp [p]; omega))
      simp [jordanOne_apply, hne]
    rw [hsub, Finset.sum_pair hip]
    have h1 : jordanOne m i i = 1 := by simp [jordanOne_apply]
    have h2 : jordanOne m i p = 1 := by simp [jordanOne_apply, p]
    rw [h1, h2, one_mul, one_mul]
    simp only [jordanOneInvMat]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬(p ≤ i) := by rw [Fin.le_iff_val_le_val]; dsimp [p]; omega
      simp [hnot]
    · by_cases hle : i ≤ j
      · have hple : p ≤ j := by
          rw [Fin.le_iff_val_le_val] at hle ⊢
          have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          dsimp [p]; omega
        simp [hij, hle, hple, zmod2_add_self]
      · have hple : ¬(p ≤ j) := by
          rw [Fin.le_iff_val_le_val] at hle ⊢; dsimp [p]; omega
        simp [hij, hle, hple]
  · rw [Finset.sum_eq_single i]
    · simp only [jordanOne_apply, true_or, ↓reduceIte, one_mul, jordanOneInvMat]
      have hiff : i ≤ j ↔ i = j := by
        constructor
        · intro h; apply Fin.ext; rw [Fin.le_iff_val_le_val] at h; omega
        · rintro rfl; exact le_rfl
      simp [hiff]
    · intro r _ hr
      have hne : ¬(i = r ∨ r.val = i.val + 1) := by
        rintro (rfl | h)
        · exact hr rfl
        · omega
      simp [jordanOne_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `jordanOne m` as an element of `GL (Fin m) (ZMod 2)`. -/
def jordanOneGL (m : ℕ) : GL (Fin m) (ZMod 2) where
  val := jordanOne m
  inv := jordanOneInvMat m
  val_inv := jordanOne_mul_invMat m
  inv_val := _root_.mul_eq_one_comm.mp (jordanOne_mul_invMat m)

@[simp] theorem jordanOneGL_val (m : ℕ) : (jordanOneGL m).val = jordanOne m := by rfl

theorem jordanOne_transpose_eq_rev_conj (m : ℕ) :
    (jordanOne m)ᵀ = revMatrix m * jordanOne m * revMatrix m := by
  have hanti : antiTranspose (jordanOne m) = jordanOne m := by
    ext i j
    rw [antiTranspose_apply, jordanOne_apply, jordanOne_apply]
    have hiff : (Fin.rev j = Fin.rev i ∨ (Fin.rev i).val = (Fin.rev j).val + 1) ↔
        (i = j ∨ j.val = i.val + 1) := by
      simp only [Fin.rev_inj, Fin.val_rev, eq_comm]
      constructor
      · rintro (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr (by omega)
      · rintro (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr (by omega)
    simp only [hiff]
  have h1 := antiTranspose_eq_rev_mul_transpose_mul_rev (jordanOne m)
  rw [hanti] at h1
  calc (jordanOne m)ᵀ
      = (revMatrix m * revMatrix m) * (jordanOne m)ᵀ * (revMatrix m * revMatrix m) := by
        rw [revMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]
    _ = revMatrix m * (revMatrix m * (jordanOne m)ᵀ * revMatrix m) * revMatrix m := by
        simp only [Matrix.mul_assoc]
    _ = revMatrix m * jordanOne m * revMatrix m := by rw [← h1]

/-- `jordanOne (d + 1)` is conjugate to its own inverse in `GL (Fin (d + 1)) (ZMod 2)`. -/
theorem jordanOne_inv_conj (d : ℕ) :
    ∃ P : GL (Fin (d + 1)) (ZMod 2), P * (jordanOneGL (d + 1))⁻¹ * P⁻¹ = jordanOneGL (d + 1) := by
  have hut1 : (jordanOne (d + 1)).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hns : ¬(j.val = i.val + 1) := by have : j.val < i.val := hij; omega
    simp [jordanOne_apply, hne, hns]
  have hut2 : (jordanOneInvMat (d + 1)).IsUpperTriangular := by
    intro i j hij
    have hnot : ¬(i ≤ j) := not_le.mpr hij
    simp [jordanOneInvMat, hnot]
  rcases upperUnitri_conj_companion_X_add_one_pow (jordanOne (d + 1)) hut1
    (fun i => by simp [jordanOne_apply]) (fun i j h => by simp [jordanOne_apply, h])
    with ⟨P₁, hP₁⟩
  rcases upperUnitri_conj_companion_X_add_one_pow (jordanOneInvMat (d + 1)) hut2
    (fun i => by simp [jordanOneInvMat])
    (fun i j h => by simp [jordanOneInvMat, Fin.le_iff_val_le_val, h])
    with ⟨P₂, hP₂⟩
  refine ⟨P₁⁻¹ * P₂, ?_⟩
  apply Units.ext
  rw [_root_.mul_inv_rev, inv_inv]
  simp only [Units.val_mul]
  change (P₁⁻¹ : GL _ _).val * P₂.val * jordanOneInvMat (d + 1) *
      ((P₂⁻¹ : GL _ _).val * P₁.val) = jordanOne (d + 1)
  calc (P₁⁻¹ : GL _ _).val * P₂.val * jordanOneInvMat (d + 1) * ((P₂⁻¹ : GL _ _).val * P₁.val)
      = (P₁⁻¹ : GL _ _).val *
          (P₂.val * jordanOneInvMat (d + 1) * (P₂⁻¹ : GL _ _).val) * P₁.val := by
        simp only [Matrix.mul_assoc]
    _ = (P₁⁻¹ : GL _ _).val * (P₁.val * jordanOne (d + 1) * (P₁⁻¹ : GL _ _).val) * P₁.val := by
        rw [hP₂, ← hP₁]
    _ = jordanOne (d + 1) := gl_conj_cancel P₁ rfl

end Papers.arxiv_2510_04921
