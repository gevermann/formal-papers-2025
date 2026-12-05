module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pach, Gabor Tardos, "Is the space of
   reachable particle configurations dense?", arXiv:2507.22471,
   https://arxiv.org/abs/2507.22471. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Step Matrices and Good Matrices in $\mathrm{SL}(n, \mathbb{Z})$

This module formalizes step matrices, the subgroup of good matrices in $\mathrm{SL}(n, \mathbb{Z})$,
greatest common divisors and primitivity of integer vectors, the congruence characterization of
good matrices, and the integer-matrix column/lower-triangular reduction lemmas in Lean with
standard axioms.

## Main declarations

- `stepMatrix`, `IsStepMatrix`: elementary step matrices obtained from the identity matrix by
  setting one off-diagonal entry to `2` or `-2`.
- `goodSubgroup`, `IsGoodMatrix`: the subgroup of `Matrix.SpecialLinearGroup (Fin n) ℤ` generated
  by step matrices and its membership predicate on integer matrices.
- `intVecGcd`, `IsPrimitiveIntVec`: nonnegative greatest common divisor and primitivity of
  `Fin n → ℤ`.
- `exists_stepMatrix_norm_lt`, `exists_goodMatrix_entries_gcd`, `isGoodMatrix_iff`: Euclidean norm
  reduction by a step matrix, entry-equalization of nonzero integer vectors, and the congruence
  characterization of good matrices (`det = 1`, even off-diagonal, `≡ 1 [ZMOD 4]` diagonal).
- `exists_goodMatrix_below_diag_zero`: elimination of entries below the main diagonal for integer
  matrices with odd diagonal entries and even subdiagonal entries.
- `extendLast`, `extendFirst`, `blockLowerExtend`: block extensions preserving good matrices.

## Source correspondence

- Definition 1.5 and Section 2 intro (`dense073025.tex`, lines 113–116, 151–153): `stepMatrix`,
  `IsStepMatrix`, `goodSubgroup`, `IsGoodMatrix`, `transvectionSL_zpow`,
  `isGoodMatrix_iff_exists_list`.
- Lemma 2.1 (`\label1`, `dense073025.tex`, lines 155–193): `exists_stepMatrix_norm_lt`,
  `exists_goodMatrix_entries_gcd`, `isGoodMatrix_iff`.
- Lemma 2.2 (`\label{gen}`, `dense073025.tex`, lines 198–211): `exists_goodMatrix_below_diag_zero`.
- Section 3 block-extension helper (`\label{eq2}`, `dense073025.tex`, lines 260–267):
  `blockLowerExtend`, `isGoodMatrix_blockLowerExtend`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22471

open Matrix

/-! ### Transvection helpers -/

section TransvectionHelpers

private theorem transvection_transpose {n : Type*} [DecidableEq n] {R : Type*} [CommRing R]
    (i j : n) (c : R) :
    (Matrix.transvection i j c)ᵀ = Matrix.transvection j i c := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  simp [eq_comm, and_comm]

private theorem transvection_map {n : Type*} [DecidableEq n] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i j : n) (c : R) :
    (Matrix.transvection i j c).map f = Matrix.transvection i j (f c) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  split_ifs <;> simp

/-- Multiplying a vector on the left by `Matrix.transvection i j c` adds `c * v j` to entry `i`.
-/
theorem transvection_mulVec_apply {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]
    (i j : n) (c : R) (v : n → R) (k : n) :
    (Matrix.transvection i j c *ᵥ v) k = if k = i then v i + c * v j else v k := by
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec]
  by_cases hk : k = i
  · subst hk
    simp [Matrix.mulVec, dotProduct, Matrix.single]
  · simp [Matrix.mulVec, dotProduct, Matrix.single, Ne.symm hk, hk]

private theorem transvection_pow {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]
    {i j : n} (hij : i ≠ j) (c : R) (k : ℕ) :
    (Matrix.transvection i j c) ^ k = Matrix.transvection i j ((k : R) * c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.transvection_mul_transvection_same i j hij]
    push_cast
    ring_nf

/-- A transvection matrix with distinct indices viewed as an element of `SL(n, ℤ)`. -/
abbrev transvectionSL {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    Matrix.SpecialLinearGroup (Fin n) ℤ :=
  Matrix.SpecialLinearGroup.transvection hij c

/-- Unfolding lemma for `transvectionSL`. -/
theorem transvectionSL_coe {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    (transvectionSL hij c : Matrix (Fin n) (Fin n) ℤ) = Matrix.transvection i j c :=
  Matrix.SpecialLinearGroup.transvection_coe hij c

/-- Inverting `transvectionSL` negates its off-diagonal entry. -/
theorem transvectionSL_inv {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    (transvectionSL hij c)⁻¹ = transvectionSL hij (-c) :=
  Matrix.SpecialLinearGroup.transvection_inv hij c

/-- Integer powers of `transvectionSL` multiply the off-diagonal entry by the exponent. -/
theorem transvectionSL_zpow {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c k : ℤ) :
    transvectionSL hij c ^ k = transvectionSL hij (k * c) := by
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow, transvectionSL_coe, transvectionSL_coe,
      transvection_pow hij c m]
  | negSucc m =>
    have hp : transvectionSL hij c ^ (m + 1) =
        transvectionSL hij (((m + 1 : ℕ) : ℤ) * c) := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_pow, transvectionSL_coe, transvectionSL_coe,
        transvection_pow hij c (m + 1)]
    rw [zpow_negSucc, hp, transvectionSL_inv]
    congr 1
    rw [Int.negSucc_eq]
    push_cast
    ring

end TransvectionHelpers

/-! ### Step matrices and good matrices -/

section StepAndGood

/-- The `(i, j)` step matrix over `ℤ` obtained from the identity matrix by replacing entry `(i, j)`
with `2` (if `s = true`) or `-2` (if `s = false`). -/
def stepMatrix (n : ℕ) (i j : Fin n) (s : Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.transvection i j (if s then 2 else -2)

/-- Unfolding lemma for `stepMatrix`. -/
theorem stepMatrix_def (n : ℕ) (i j : Fin n) (s : Bool) :
    stepMatrix n i j s = Matrix.transvection i j (if s then 2 else -2) := by
  unfold stepMatrix
  rfl

/-- A square integer matrix is a step matrix if it equals the identity matrix except for a single
off-diagonal entry replaced by `2` or `-2`. -/
def IsStepMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ (A = Matrix.transvection i j 2 ∨ A = Matrix.transvection i j (-2))

/-- Definitional characterization of `IsStepMatrix`. -/
theorem isStepMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsStepMatrix A ↔
      ∃ i j : Fin n, i ≠ j ∧
        (A = Matrix.transvection i j 2 ∨ A = Matrix.transvection i j (-2)) := by
  unfold IsStepMatrix
  rfl

/-- Equivalent characterization of `IsStepMatrix` via `stepMatrix`. -/
theorem isStepMatrix_iff_exists_stepMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsStepMatrix A ↔ ∃ i j : Fin n, ∃ s : Bool, i ≠ j ∧ A = stepMatrix n i j s := by
  rw [isStepMatrix_def]
  constructor
  · rintro ⟨i, j, hij, rfl | rfl⟩
    · exact ⟨i, j, true, hij, (stepMatrix_def n i j true).symm⟩
    · exact ⟨i, j, false, hij, (stepMatrix_def n i j false).symm⟩
  · rintro ⟨i, j, s, hij, rfl⟩
    cases s
    · exact ⟨i, j, hij, Or.inr (stepMatrix_def n i j false)⟩
    · exact ⟨i, j, hij, Or.inl (stepMatrix_def n i j true)⟩

/-- A `stepMatrix` with distinct indices is a step matrix. -/
theorem isStepMatrix_stepMatrix {n : ℕ} {i j : Fin n} (hij : i ≠ j) (s : Bool) :
    IsStepMatrix (stepMatrix n i j s) :=
  (isStepMatrix_iff_exists_stepMatrix _).mpr ⟨i, j, s, hij, rfl⟩

/-- Transvection by `2` at distinct indices is a step matrix. -/
theorem isStepMatrix_transvection_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsStepMatrix (Matrix.transvection i j 2) := by
  rw [isStepMatrix_def]
  exact ⟨i, j, hij, Or.inl rfl⟩

/-- Transvection by `-2` at distinct indices is a step matrix. -/
theorem isStepMatrix_transvection_neg_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsStepMatrix (Matrix.transvection i j (-2)) := by
  rw [isStepMatrix_def]
  exact ⟨i, j, hij, Or.inr rfl⟩

/-- Every step matrix has determinant `1`. -/
theorem IsStepMatrix.det_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsStepMatrix A) :
    A.det = 1 := by
  rw [isStepMatrix_def] at hA
  rcases hA with ⟨i, j, hij, rfl | rfl⟩ <;> exact Matrix.det_transvection_of_ne i j hij _

/-- The transpose of a step matrix is a step matrix. -/
theorem IsStepMatrix.transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsStepMatrix A) :
    IsStepMatrix Aᵀ := by
  rw [isStepMatrix_def] at hA ⊢
  rcases hA with ⟨i, j, hij, rfl | rfl⟩
  · exact ⟨j, i, hij.symm, Or.inl (transvection_transpose i j 2)⟩
  · exact ⟨j, i, hij.symm, Or.inr (transvection_transpose i j (-2))⟩

/-- Every off-diagonal entry of a step matrix is even. -/
theorem IsStepMatrix.even_of_ne {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsStepMatrix A)
    {a b : Fin n} (hab : a ≠ b) : Even (A a b) := by
  rw [isStepMatrix_def] at hA
  rcases hA with ⟨i, j, hij, rfl | rfl⟩ <;>
    · simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hab, zero_add]
      by_cases ha : i = a <;> by_cases hb : j = b <;>
        simp [Matrix.single, ha, hb]

/-- Every diagonal entry of a step matrix equals `1`. -/
theorem IsStepMatrix.diag_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsStepMatrix A)
    (a : Fin n) : A a a = 1 := by
  rw [isStepMatrix_def] at hA
  rcases hA with ⟨i, j, hij, rfl | rfl⟩ <;>
    · simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq]
      by_cases ha : i = a <;> by_cases hb : j = a
      · exact False.elim (hij (ha.trans hb.symm))
      · simp [Matrix.single, ha, hb]
      · simp [Matrix.single, ha, hb]
      · simp [Matrix.single, ha, hb]

/-- The adjugate (integer inverse) of a step matrix is a step matrix. -/
theorem IsStepMatrix.adjugate {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsStepMatrix A) :
    IsStepMatrix A.adjugate := by
  rw [isStepMatrix_def] at hA
  rcases hA with ⟨i, j, hij, rfl | rfl⟩
  · have hinv : Matrix.transvection i j (2 : ℤ) * Matrix.transvection i j (-2) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel,
        Matrix.transvection_zero]
    have hadj : (Matrix.transvection i j (2 : ℤ)).adjugate = Matrix.transvection i j (-2) := by
      have hm : (Matrix.transvection i j (2 : ℤ)).adjugate *
          Matrix.transvection i j (2 : ℤ) = 1 := by
        rw [Matrix.adjugate_mul, Matrix.det_transvection_of_ne i j hij (2 : ℤ), one_smul]
      calc
        (Matrix.transvection i j (2 : ℤ)).adjugate
            = (Matrix.transvection i j (2 : ℤ)).adjugate * 1 := (Matrix.mul_one _).symm
        _ = (Matrix.transvection i j (2 : ℤ)).adjugate *
              (Matrix.transvection i j (2 : ℤ) * Matrix.transvection i j (-2)) := by rw [hinv]
        _ = ((Matrix.transvection i j (2 : ℤ)).adjugate * Matrix.transvection i j (2 : ℤ)) *
              Matrix.transvection i j (-2) := (Matrix.mul_assoc _ _ _).symm
        _ = Matrix.transvection i j (-2) := by rw [hm, Matrix.one_mul]
    rw [hadj]
    exact isStepMatrix_transvection_neg_two hij
  · have hinv : Matrix.transvection i j (-2 : ℤ) * Matrix.transvection i j (2 : ℤ) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, neg_add_cancel,
        Matrix.transvection_zero]
    have hadj : (Matrix.transvection i j (-2 : ℤ)).adjugate = Matrix.transvection i j (2 : ℤ) := by
      have hm : (Matrix.transvection i j (-2 : ℤ)).adjugate *
          Matrix.transvection i j (-2 : ℤ) = 1 := by
        rw [Matrix.adjugate_mul, Matrix.det_transvection_of_ne i j hij (-2 : ℤ), one_smul]
      calc
        (Matrix.transvection i j (-2 : ℤ)).adjugate
            = (Matrix.transvection i j (-2 : ℤ)).adjugate * 1 := (Matrix.mul_one _).symm
        _ = (Matrix.transvection i j (-2 : ℤ)).adjugate *
              (Matrix.transvection i j (-2 : ℤ) * Matrix.transvection i j (2 : ℤ)) := by rw [hinv]
        _ = ((Matrix.transvection i j (-2 : ℤ)).adjugate * Matrix.transvection i j (-2 : ℤ)) *
              Matrix.transvection i j (2 : ℤ) := (Matrix.mul_assoc _ _ _).symm
        _ = Matrix.transvection i j (2 : ℤ) := by rw [hm, Matrix.one_mul]
    rw [hadj]
    exact isStepMatrix_transvection_two hij

/-- Right-inverse identity `A * A.adjugate = 1` for a step matrix. -/
theorem IsStepMatrix.mul_adjugate {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsStepMatrix A) :
    A * A.adjugate = 1 := by
  rw [Matrix.mul_adjugate, hA.det_eq_one, one_smul]

/-- Left-inverse identity `A.adjugate * A = 1` for a step matrix. -/
theorem IsStepMatrix.adjugate_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsStepMatrix A) :
    A.adjugate * A = 1 := by
  rw [Matrix.adjugate_mul, hA.det_eq_one, one_smul]

/-- The multiplicative subgroup of `SL(n, ℤ)` generated by all step matrices. -/
def goodSubgroup (n : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ) :=
  Subgroup.closure {g | IsStepMatrix g.1}

/-- Unfolding lemma for `goodSubgroup`. -/
theorem goodSubgroup_def (n : ℕ) :
    goodSubgroup n =
      Subgroup.closure {g : Matrix.SpecialLinearGroup (Fin n) ℤ | IsStepMatrix g.1} := by
  unfold goodSubgroup
  rfl

/-- An integer matrix is *good* if it belongs to the multiplicative subgroup generated by step
matrices. -/
def IsGoodMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ g ∈ goodSubgroup n, (g : Matrix (Fin n) (Fin n) ℤ) = A

/-- Unfolding lemma for `IsGoodMatrix`. -/
theorem isGoodMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsGoodMatrix A ↔ ∃ g ∈ goodSubgroup n, (g : Matrix (Fin n) (Fin n) ℤ) = A := by
  unfold IsGoodMatrix
  rfl

/-- Membership in `goodSubgroup n` is equivalent to `IsGoodMatrix` on the underlying matrix. -/
theorem mem_goodSubgroup_iff {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    g ∈ goodSubgroup n ↔ IsGoodMatrix (g : Matrix (Fin n) (Fin n) ℤ) := by
  rw [isGoodMatrix_def]
  constructor
  · intro hg
    exact ⟨g, hg, rfl⟩
  · rintro ⟨h, hh, hcoe⟩
    have hEq : h = g := Subtype.ext hcoe
    rwa [← hEq]

/-- Every step matrix is good. -/
theorem IsStepMatrix.isGoodMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsStepMatrix A) :
    IsGoodMatrix A := by
  rw [isGoodMatrix_def, goodSubgroup_def]
  refine ⟨⟨A, hA.det_eq_one⟩, ?_, rfl⟩
  exact Subgroup.subset_closure hA

/-- The identity matrix is good. -/
theorem IsGoodMatrix.one {n : ℕ} : IsGoodMatrix (1 : Matrix (Fin n) (Fin n) ℤ) := by
  rw [isGoodMatrix_def]
  exact ⟨1, (goodSubgroup n).one_mem, rfl⟩

/-- The product of two good matrices is good. -/
theorem IsGoodMatrix.mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ} (hA : IsGoodMatrix A)
    (hB : IsGoodMatrix B) : IsGoodMatrix (A * B) := by
  rw [isGoodMatrix_def] at hA hB ⊢
  rcases hA with ⟨g, hg, rfl⟩
  rcases hB with ⟨h, hh, rfl⟩
  exact ⟨g * h, (goodSubgroup n).mul_mem hg hh, rfl⟩

/-- Natural-number powers of a good matrix are good. -/
theorem IsGoodMatrix.pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsGoodMatrix A) (k : ℕ) :
    IsGoodMatrix (A ^ k) := by
  induction k with
  | zero => simpa using IsGoodMatrix.one
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hA

/-- Every good matrix has determinant `1`. -/
theorem IsGoodMatrix.det_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsGoodMatrix A) :
    A.det = 1 := by
  rw [isGoodMatrix_def] at hA
  rcases hA with ⟨g, -, rfl⟩
  exact g.2

/-- The adjugate (integer inverse) of a good matrix is good. -/
theorem IsGoodMatrix.adjugate {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsGoodMatrix A) :
    IsGoodMatrix A.adjugate := by
  rw [isGoodMatrix_def] at hA ⊢
  rcases hA with ⟨g, hg, rfl⟩
  exact ⟨g⁻¹, (goodSubgroup n).inv_mem hg, rfl⟩

/-- Right-inverse identity `A * A.adjugate = 1` for a good matrix. -/
theorem IsGoodMatrix.mul_adjugate {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsGoodMatrix A) :
    A * A.adjugate = 1 := by
  rw [Matrix.mul_adjugate, hA.det_eq_one, one_smul]

/-- Left-inverse identity `A.adjugate * A = 1` for a good matrix. -/
theorem IsGoodMatrix.adjugate_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsGoodMatrix A) :
    A.adjugate * A = 1 := by
  rw [Matrix.adjugate_mul, hA.det_eq_one, one_smul]

/-- Every good matrix has a good integer inverse matrix. -/
theorem IsGoodMatrix.inv_int {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsGoodMatrix A) :
    ∃ A_inv : Matrix (Fin n) (Fin n) ℤ,
      IsGoodMatrix A_inv ∧ A * A_inv = 1 ∧ A_inv * A = 1 :=
  ⟨A.adjugate, hA.adjugate, hA.mul_adjugate, hA.adjugate_mul⟩

/-- A matrix is good if and only if it is a list product of step matrices. -/
theorem isGoodMatrix_iff_exists_list {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsGoodMatrix A ↔
      ∃ L : List (Matrix (Fin n) (Fin n) ℤ), (∀ M ∈ L, IsStepMatrix M) ∧ L.prod = A := by
  constructor
  · rw [isGoodMatrix_def, goodSubgroup_def]
    rintro ⟨g, hg, rfl⟩
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      exact ⟨[x.1], fun M hM ↦ by simp only [List.mem_singleton] at hM; rwa [hM], by simp⟩
    | one => exact ⟨[], fun M hM ↦ by simp at hM, rfl⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨Lx, hLx, hx⟩
      rcases ihy with ⟨Ly, hLy, hy⟩
      refine ⟨Lx ++ Ly, fun M hM ↦ ?_, by simp [hx, hy]⟩
      rcases List.mem_append.mp hM with hM | hM
      · exact hLx M hM
      · exact hLy M hM
    | inv x _ ihx =>
      rcases ihx with ⟨L, hL, hx⟩
      refine ⟨L.reverse.map Matrix.adjugate, ?_, ?_⟩
      · intro M hM
        rw [List.mem_map] at hM
        rcases hM with ⟨N, hN, rfl⟩
        exact (hL N (List.mem_reverse.mp hN)).adjugate
      · have hprod : (L.reverse.map Matrix.adjugate).prod * L.prod = 1 := by
          clear hx
          induction L with
          | nil => simp
          | cons N L ih =>
            have hN : IsStepMatrix N := hL N List.mem_cons_self
            have ih' := ih (fun M hM ↦ hL M (List.mem_cons_of_mem N hM))
            have hadj : N.adjugate * N = 1 := by
              rw [Matrix.adjugate_mul, hN.det_eq_one, one_smul]
            rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
              List.prod_singleton, List.prod_cons, Matrix.mul_assoc,
              ← Matrix.mul_assoc N.adjugate N L.prod, hadj, Matrix.one_mul]
            exact ih'
        have hx' : L.prod = (x : Matrix (Fin n) (Fin n) ℤ) := hx
        have hmul_sl : x * x⁻¹ = 1 := mul_inv_cancel x
        have hmul1 : (x : Matrix (Fin n) (Fin n) ℤ) *
            (x⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℤ).1 = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, hmul_sl, Matrix.SpecialLinearGroup.coe_one]
        calc
          (L.reverse.map Matrix.adjugate).prod
              = (L.reverse.map Matrix.adjugate).prod * 1 := (Matrix.mul_one _).symm
          _ = (L.reverse.map Matrix.adjugate).prod *
                ((x : Matrix (Fin n) (Fin n) ℤ) *
                  (x⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℤ).1) := by rw [hmul1]
          _ = ((L.reverse.map Matrix.adjugate).prod * L.prod) *
                (x⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℤ).1 := by
            rw [← hx', Matrix.mul_assoc]
          _ = (x⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℤ).1 := by rw [hprod, Matrix.one_mul]
  · rintro ⟨L, hL, rfl⟩
    induction L with
    | nil => exact IsGoodMatrix.one
    | cons M L ih =>
      have hM : IsGoodMatrix M := (hL M List.mem_cons_self).isGoodMatrix
      have hL' : IsGoodMatrix L.prod := ih (fun N hN ↦ hL N (List.mem_cons_of_mem M hN))
      simpa using hM.mul hL'

/-- Any off-diagonal transvection by an even integer `2 * k` is a good matrix. -/
theorem isGoodMatrix_transvection_two_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j) (k : ℤ) :
    IsGoodMatrix (Matrix.transvection i j (2 * k)) := by
  rw [isGoodMatrix_def, goodSubgroup_def]
  have hg : transvectionSL hij (2 : ℤ) ∈
      Subgroup.closure {g : Matrix.SpecialLinearGroup (Fin n) ℤ | IsStepMatrix g.1} := by
    refine Subgroup.subset_closure ?_
    rw [Set.mem_ofPred_eq, transvectionSL_coe]
    exact isStepMatrix_transvection_two hij
  refine ⟨transvectionSL hij (2 : ℤ) ^ k, Subgroup.zpow_mem _ hg k, ?_⟩
  rw [transvectionSL_zpow, transvectionSL_coe, mul_comm]

end StepAndGood

/-! ### Integer-vector greatest common divisor and primitivity -/

section IntVecGcd

/-- The nonnegative greatest common divisor of the coordinates of an integer vector. -/
def intVecGcd {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  Finset.univ.gcd (fun i ↦ (v i).natAbs)

/-- Unfolding lemma for `intVecGcd`. -/
theorem intVecGcd_def {n : ℕ} (v : Fin n → ℤ) :
    intVecGcd v = Finset.univ.gcd (fun i ↦ (v i).natAbs) := by
  unfold intVecGcd
  rfl

/-- The greatest common divisor divides every coordinate of `v`. -/
theorem intVecGcd_dvd {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    (intVecGcd v : ℤ) ∣ v i := by
  rw [intVecGcd_def]
  exact Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))

/-- An integer divides `intVecGcd v` if and only if it divides every entry of `v`. -/
theorem dvd_intVecGcd_iff {n : ℕ} {v : Fin n → ℤ} {d : ℤ} :
    d ∣ (intVecGcd v : ℤ) ↔ ∀ i : Fin n, d ∣ v i := by
  rw [Int.dvd_natCast, intVecGcd_def, Finset.dvd_gcd_iff]
  simp

/-- The greatest common divisor is zero if and only if the vector is zero. -/
theorem intVecGcd_eq_zero_iff {n : ℕ} {v : Fin n → ℤ} :
    intVecGcd v = 0 ↔ v = 0 := by
  rw [intVecGcd_def, Finset.gcd_eq_zero_iff]
  simp [funext_iff]

/-- The greatest common divisor is strictly positive if and only if the vector is nonzero. -/
theorem intVecGcd_pos_iff {n : ℕ} {v : Fin n → ℤ} :
    0 < intVecGcd v ↔ v ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not]
  exact intVecGcd_eq_zero_iff

/-- Multiplying on the left by any integer matrix of determinant `1` preserves `intVecGcd`. -/
theorem intVecGcd_mulVec_of_det_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.det = 1) (v : Fin n → ℤ) :
    intVecGcd (A *ᵥ v) = intVecGcd v := by
  have hdvd1 : intVecGcd v ∣ intVecGcd (A *ᵥ v) := by
    rw [← Int.natCast_dvd_natCast, dvd_intVecGcd_iff]
    intro i
    rw [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (intVecGcd_dvd v j) _
  have hdvd2 : intVecGcd (A *ᵥ v) ∣ intVecGcd v := by
    have hmul : A.adjugate *ᵥ (A *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hA, one_smul, Matrix.one_mulVec]
    rw [← Int.natCast_dvd_natCast, dvd_intVecGcd_iff]
    intro i
    conv_rhs => rw [← hmul]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (intVecGcd_dvd (A *ᵥ v) j) _
  exact Nat.dvd_antisymm hdvd2 hdvd1

/-- Good matrices preserve `intVecGcd`. -/
theorem IsGoodMatrix.intVecGcd_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGoodMatrix A) (v : Fin n → ℤ) :
    intVecGcd (A *ᵥ v) = intVecGcd v :=
  intVecGcd_mulVec_of_det_eq_one hA.det_eq_one v

/-- An integer vector is *primitive* if the greatest common divisor of its coordinates is `1`. -/
def IsPrimitiveIntVec {n : ℕ} (v : Fin n → ℤ) : Prop :=
  intVecGcd v = 1

/-- Unfolding lemma for `IsPrimitiveIntVec`. -/
theorem isPrimitiveIntVec_def {n : ℕ} (v : Fin n → ℤ) :
    IsPrimitiveIntVec v ↔ intVecGcd v = 1 := by
  unfold IsPrimitiveIntVec
  rfl

/-- An integer vector is primitive if and only if its only common integer divisors are units. -/
theorem isPrimitiveIntVec_iff_forall_dvd {n : ℕ} (v : Fin n → ℤ) :
    IsPrimitiveIntVec v ↔ ∀ d : ℤ, (∀ i : Fin n, d ∣ v i) → IsUnit d := by
  rw [isPrimitiveIntVec_def]
  constructor
  · intro hv d hd
    have h1 : d ∣ (intVecGcd v : ℤ) := dvd_intVecGcd_iff.mpr hd
    rw [hv, Int.natCast_one] at h1
    exact isUnit_of_dvd_one h1
  · intro h
    have hu : IsUnit (intVecGcd v : ℤ) := h (intVecGcd v : ℤ) (intVecGcd_dvd v)
    rw [Int.isUnit_iff_natAbs_eq] at hu
    simpa using hu

/-- Every column of an integer matrix with determinant `1` is primitive. -/
theorem isPrimitiveIntVec_col_of_det_eq_one {n : ℕ} {X : Matrix (Fin n) (Fin n) ℤ}
    (hX : X.det = 1) (j : Fin n) :
    IsPrimitiveIntVec (fun i ↦ X i j) := by
  rw [isPrimitiveIntVec_def]
  have hdvd : (intVecGcd (fun i ↦ X i j) : ℤ) ∣ X.det := by
    rw [Matrix.det_apply']
    refine Finset.dvd_sum fun σ _ ↦ ?_
    refine dvd_mul_of_dvd_right ?_ _
    exact dvd_trans (intVecGcd_dvd (fun i ↦ X i j) (σ j))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  rw [hX] at hdvd
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hdvd))

end IntVecGcd

/-! ### Block extensions and congruence properties -/

section BlockExtensions

/-- Extends an `m × m` integer matrix `C` by a last row and column `(0, ..., 0, 1)`. -/
def extendLast {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of (Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0)) (fun i ↦ Fin.lastCases 0 (fun j ↦ C i j)))

/-- Entry of `extendLast C` in the top-left `m × m` block. -/
@[simp]
theorem extendLast_apply_castSucc_castSucc {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ)
    (i j : Fin m) :
    extendLast C i.castSucc j.castSucc = C i j := by
  simp [extendLast]

/-- Entry of `extendLast C` in the upper-right column `Fin.last m`. -/
@[simp]
theorem extendLast_apply_castSucc_last {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) :
    extendLast C i.castSucc (Fin.last m) = 0 := by
  simp [extendLast]

/-- Entry of `extendLast C` in the lower-left row `Fin.last m`. -/
@[simp]
theorem extendLast_apply_last_castSucc {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) (j : Fin m) :
    extendLast C (Fin.last m) j.castSucc = 0 := by
  simp [extendLast]

/-- Bottom-right diagonal entry of `extendLast C`. -/
@[simp]
theorem extendLast_apply_last_last {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) :
    extendLast C (Fin.last m) (Fin.last m) = 1 := by
  simp [extendLast]

/-- `extendLast` sends the identity matrix to the identity matrix. -/
@[simp]
theorem extendLast_one {m : ℕ} :
    extendLast (1 : Matrix (Fin m) (Fin m) ℤ) = 1 := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.one_apply, (Fin.castSucc_injective m).eq_iff, Fin.castSucc_ne_last,
      (Fin.castSucc_ne_last _).symm]

/-- `extendLast` preserves matrix multiplication. -/
theorem extendLast_mul {m : ℕ} (C D : Matrix (Fin m) (Fin m) ℤ) :
    extendLast (C * D) = extendLast C * extendLast D := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
    | cast j => simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
    | cast j => simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

/-- `extendLast` sends a transvection to the corresponding transvection on `Fin (m + 1)`. -/
theorem extendLast_transvection {m : ℕ} (i j : Fin m) (c : ℤ) :
    extendLast (Matrix.transvection i j c) = Matrix.transvection i.castSucc j.castSucc c := by
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases
  · simp [Matrix.transvection, Matrix.single, Fin.castSucc_ne_last]
  · simp [Matrix.transvection, Matrix.single, (Fin.castSucc_ne_last _).symm]
  · simp [Matrix.transvection, Matrix.single, Fin.castSucc_ne_last]
  · rename_i a b
    by_cases ha : i = a <;> by_cases hb : j = b <;> by_cases hab : a = b <;>
      simp [Matrix.transvection, Matrix.single, ha, hb, hab, (Fin.castSucc_injective m).eq_iff]

/-- `extendLast` preserves step matrices. -/
theorem isStepMatrix_extendLast {m : ℕ} {C : Matrix (Fin m) (Fin m) ℤ} (hC : IsStepMatrix C) :
    IsStepMatrix (extendLast C) := by
  rw [isStepMatrix_def] at hC
  rcases hC with ⟨i, j, hij, rfl | rfl⟩
  · rw [extendLast_transvection]
    exact isStepMatrix_transvection_two ((Fin.castSucc_injective m).ne hij)
  · rw [extendLast_transvection]
    exact isStepMatrix_transvection_neg_two ((Fin.castSucc_injective m).ne hij)

/-- `extendLast` preserves good matrices. -/
theorem isGoodMatrix_extendLast {m : ℕ} {C : Matrix (Fin m) (Fin m) ℤ} (hC : IsGoodMatrix C) :
    IsGoodMatrix (extendLast C) := by
  rw [isGoodMatrix_iff_exists_list] at hC ⊢
  rcases hC with ⟨L, hL, rfl⟩
  refine ⟨L.map extendLast, ?_, ?_⟩
  · intro M hM
    rw [List.mem_map] at hM
    rcases hM with ⟨N, hN, rfl⟩
    exact isStepMatrix_extendLast (hL N hN)
  · induction L with
    | nil => simp
    | cons N L ih =>
      simp only [List.map_cons, List.prod_cons, extendLast_mul]
      rw [ih (fun M hM ↦ hL M (List.mem_cons_of_mem N hM))]

/-- Extends an `m × m` integer matrix `C` by a first row and column `(1, 0, ..., 0)`. -/
def extendFirst {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of (Fin.cases (Fin.cases 1 (fun _ ↦ 0)) (fun i ↦ Fin.cases 0 (fun j ↦ C i j)))

/-- Top-left diagonal entry of `extendFirst C`. -/
@[simp]
theorem extendFirst_apply_zero_zero {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) :
    extendFirst C 0 0 = 1 := by
  simp [extendFirst]

/-- Entry of `extendFirst C` in row `0` and column `j.succ`. -/
@[simp]
theorem extendFirst_apply_zero_succ {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) (j : Fin m) :
    extendFirst C 0 j.succ = 0 := by
  simp [extendFirst]

/-- Entry of `extendFirst C` in row `i.succ` and column `0`. -/
@[simp]
theorem extendFirst_apply_succ_zero {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) :
    extendFirst C i.succ 0 = 0 := by
  simp [extendFirst]

/-- Entry of `extendFirst C` in the bottom-right `m × m` block. -/
@[simp]
theorem extendFirst_apply_succ_succ {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) :
    extendFirst C i.succ j.succ = C i j := by
  simp [extendFirst]

/-- Extends an `m × m` integer matrix `B'` by bottom row `y` and last column `(0, ..., 0, 1)ᵀ`. -/
def blockLowerExtend {m : ℕ} (B' : Matrix (Fin m) (Fin m) ℤ) (y : Fin m → ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of (Fin.lastCases (Fin.lastCases 1 y) (fun i ↦ Fin.lastCases 0 (fun j ↦ B' i j)))

/-- Entry of `blockLowerExtend B' y` in the top-left `m × m` block. -/
@[simp]
theorem blockLowerExtend_apply_castSucc_castSucc {m : ℕ} (B' : Matrix (Fin m) (Fin m) ℤ)
    (y : Fin m → ℤ) (i j : Fin m) :
    blockLowerExtend B' y i.castSucc j.castSucc = B' i j := by
  simp [blockLowerExtend]

/-- Entry of `blockLowerExtend B' y` in the upper-right column `Fin.last m`. -/
@[simp]
theorem blockLowerExtend_apply_castSucc_last {m : ℕ} (B' : Matrix (Fin m) (Fin m) ℤ)
    (y : Fin m → ℤ) (i : Fin m) :
    blockLowerExtend B' y i.castSucc (Fin.last m) = 0 := by
  simp [blockLowerExtend]

/-- Entry of `blockLowerExtend B' y` in the lower-left row `Fin.last m`. -/
@[simp]
theorem blockLowerExtend_apply_last_castSucc {m : ℕ} (B' : Matrix (Fin m) (Fin m) ℤ)
    (y : Fin m → ℤ) (j : Fin m) :
    blockLowerExtend B' y (Fin.last m) j.castSucc = y j := by
  simp [blockLowerExtend]

/-- Bottom-right diagonal entry of `blockLowerExtend B' y`. -/
@[simp]
theorem blockLowerExtend_apply_last_last {m : ℕ} (B' : Matrix (Fin m) (Fin m) ℤ)
    (y : Fin m → ℤ) :
    blockLowerExtend B' y (Fin.last m) (Fin.last m) = 1 := by
  simp [blockLowerExtend]

end BlockExtensions

/-! ### Private congruence helpers -/

private def IsCongruenceGood {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  A.det = 1 ∧ (∀ i j : Fin n, i ≠ j → Even (A i j)) ∧ (∀ i : Fin n, A i i % 4 = 1)

private theorem isStepMatrix_isCongruenceGood {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsStepMatrix A) : IsCongruenceGood A :=
  ⟨hA.det_eq_one, fun _ _ hij ↦ hA.even_of_ne hij, fun i ↦ by rw [hA.diag_eq_one i]; rfl⟩

private theorem isCongruenceGood_one {n : ℕ} :
    IsCongruenceGood (1 : Matrix (Fin n) (Fin n) ℤ) :=
  ⟨Matrix.det_one, fun i j hij ↦ by simp [Matrix.one_apply_ne hij], fun i ↦ by simp⟩

private theorem even_sum_univ {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private theorem four_dvd_sum_univ {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, (4 : ℤ) ∣ f x) : (4 : ℤ) ∣ ∑ x ∈ s, f x :=
  Finset.dvd_sum hf

private theorem isCongruenceGood_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsCongruenceGood A) (hB : IsCongruenceGood B) : IsCongruenceGood (A * B) := by
  refine ⟨by rw [Matrix.det_mul, hA.1, hB.1, one_mul], ?_, ?_⟩
  · intro i j hij
    rw [Matrix.mul_apply]
    refine even_sum_univ Finset.univ _ fun k _ ↦ ?_
    by_cases hki : i = k
    · subst hki
      exact (hB.2.1 i j hij).mul_left _
    · exact (hA.2.1 i k hki).mul_right _
  · intro i
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : (A i i * B i i) % 4 = 1 := by
      rw [Int.mul_emod, hA.2.2 i, hB.2.2 i]
      rfl
    have hrest : (4 : ℤ) ∣ ∑ k ∈ Finset.univ.erase i, A i k * B k i := by
      refine four_dvd_sum_univ _ _ fun k hk ↦ ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      obtain ⟨a, ha⟩ := hA.2.1 i k hki.symm
      obtain ⟨b, hb⟩ := hB.2.1 k i hki
      refine ⟨a * b, ?_⟩
      rw [ha, hb]
      ring
    obtain ⟨t, ht⟩ := hrest
    rw [ht, Int.add_mul_emod_self_left, hdiag]

private theorem isGoodMatrix_isCongruenceGood {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGoodMatrix A) : IsCongruenceGood A := by
  rw [isGoodMatrix_iff_exists_list] at hA
  rcases hA with ⟨L, hL, rfl⟩
  induction L with
  | nil => exact isCongruenceGood_one
  | cons M L ih =>
    rw [List.prod_cons]
    exact isCongruenceGood_mul (isStepMatrix_isCongruenceGood (hL M List.mem_cons_self))
      (ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN))

/-! ### Main lemmas of Section 2 -/

section MainLemmas

/-- Given `v ∈ ℝ^n` not all of whose entries belong to `{0, a, -a}` for some `a ∈ ℝ`, there is
a step matrix strictly reducing the Euclidean norm of `v`. -/
theorem exists_stepMatrix_norm_lt {n : ℕ} (hn : 0 < n) (v : EuclideanSpace ℝ (Fin n))
    (hv : ¬ ∃ a : ℝ, ∀ i : Fin n, v i = 0 ∨ v i = a ∨ v i = -a) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, IsStepMatrix A ∧
      ‖WithLp.toLp 2 ((A.map (Int.cast : ℤ → ℝ)) *ᵥ v.ofLp)‖ < ‖v‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let nz : Finset (Fin n) := Finset.univ.filter (fun k ↦ v k ≠ 0)
  have hnz : nz.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hv
    refine ⟨0, fun i ↦ Or.inl ?_⟩
    by_contra hi
    have hmem : i ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hne] at hmem
    simp at hmem
  obtain ⟨j, hjmem, hjmin⟩ := Finset.exists_min_image nz (fun k ↦ |v k|) hnz
  have hvj_ne : v j ≠ 0 := (Finset.mem_filter.mp hjmem).2
  have hi_ex : ∃ i : Fin n, ¬ (v i = 0 ∨ v i = |v j| ∨ v i = -|v j|) := by
    by_contra hall
    push Not at hall
    exact hv ⟨|v j|, hall⟩
  obtain ⟨i, hi⟩ := hi_ex
  push Not at hi
  rcases hi with ⟨hvi_ne, hvi_ne1, hvi_ne2⟩
  have himem : i ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi_ne⟩
  have hle : |v j| ≤ |v i| := hjmin i himem
  have hne_abs : |v i| ≠ |v j| := by
    intro heq
    rcases abs_eq (abs_nonneg (v j)) |>.mp heq with h1 | h2
    · exact hvi_ne1 h1
    · exact hvi_ne2 h2
  have hlt : |v j| < |v i| := lt_of_le_of_ne hle hne_abs.symm
  have hij : i ≠ j := by
    intro heq
    subst heq
    exact lt_irrefl _ hlt
  have key : ∃ c : ℤ, (c = 2 ∨ c = -2) ∧ (v i + (c : ℝ) * v j) ^ 2 < (v i) ^ 2 := by
    by_cases hsign : 0 ≤ v j * v i
    · refine ⟨-2, Or.inr rfl, ?_⟩
      have hdiff : (v i) ^ 2 - (v i + ((-2 : ℤ) : ℝ) * v j) ^ 2 = 4 * v j * (v i - v j) := by
        push_cast; ring
      have hpos : 0 < 4 * v j * (v i - v j) := by
        rcases lt_or_gt_of_ne hvj_ne with hjneg | hjpos
        · have hineg : v i < 0 := lt_of_le_of_ne (by nlinarith) hvi_ne
          have hji : v i < v j := by
            rw [abs_of_neg hjneg, abs_of_neg hineg] at hlt
            linarith
          nlinarith
        · have hipos : 0 < v i := lt_of_le_of_ne (by nlinarith) hvi_ne.symm
          have hji : v j < v i := by
            rw [abs_of_pos hjpos, abs_of_pos hipos] at hlt
            linarith
          nlinarith
      linarith
    · push Not at hsign
      refine ⟨2, Or.inl rfl, ?_⟩
      have hdiff : (v i) ^ 2 - (v i + ((2 : ℤ) : ℝ) * v j) ^ 2 = -4 * v j * (v i + v j) := by
        push_cast; ring
      have hpos : 0 < -4 * v j * (v i + v j) := by
        rcases lt_or_gt_of_ne hvj_ne with hjneg | hjpos
        · have hipos : 0 < v i := by nlinarith
          have hji : 0 < v i + v j := by
            rw [abs_of_neg hjneg, abs_of_pos hipos] at hlt
            linarith
          nlinarith
        · have hineg : v i < 0 := by nlinarith
          have hji : v i + v j < 0 := by
            rw [abs_of_pos hjpos, abs_of_neg hineg] at hlt
            linarith
          nlinarith
      linarith
  rcases key with ⟨c, hc, hsq⟩
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.transvection i j c
  refine ⟨A, ?_, ?_⟩
  · rcases hc with rfl | rfl
    · exact isStepMatrix_transvection_two hij
    · exact isStepMatrix_transvection_neg_two hij
  · let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((A.map (Int.cast : ℤ → ℝ)) *ᵥ v.ofLp)
    have hmap : A.map (Int.cast : ℤ → ℝ) = Matrix.transvection i j (c : ℝ) :=
      transvection_map (Int.castRingHom ℝ) i j c
    have hw_apply : ∀ k : Fin n,
        w k = if k = i then v i + (c : ℝ) * v j else v k := by
      intro k
      change ((A.map (Int.cast : ℤ → ℝ)) *ᵥ v.ofLp) k = _
      rw [hmap, transvection_mulVec_apply]
    have hnorm_sq : ‖w‖ ^ 2 < ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_lt_sum ?_ ?_
      · intro k _
        rw [hw_apply k]
        split_ifs with hk
        · subst hk
          exact hsq.le
        · exact le_rfl
      · refine ⟨i, Finset.mem_univ i, ?_⟩
        rw [hw_apply i]
        simp [hsq]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg v) hnorm_sq

/-- Disjunctive form of the Euclidean norm-reduction lemma for step matrices. -/
theorem eq_zero_or_pm_or_exists_stepMatrix_norm_lt {n : ℕ} (hn : 0 < n)
    (v : EuclideanSpace ℝ (Fin n)) :
    (∃ a : ℝ, ∀ i : Fin n, v i = 0 ∨ v i = a ∨ v i = -a) ∨
      ∃ A : Matrix (Fin n) (Fin n) ℤ, IsStepMatrix A ∧
        ‖WithLp.toLp 2 ((A.map (Int.cast : ℤ → ℝ)) *ᵥ v.ofLp)‖ < ‖v‖ := by
  by_cases hv : ∃ a : ℝ, ∀ i : Fin n, v i = 0 ∨ v i = a ∨ v i = -a
  · exact Or.inl hv
  · exact Or.inr (exists_stepMatrix_norm_lt hn v hv)

private def intVecSqNorm {n : ℕ} (w : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (w i).natAbs ^ 2

private theorem real_norm_sq_toLp_intCast {n : ℕ} (w : Fin n → ℤ) :
    ‖WithLp.toLp 2 (fun i ↦ (w i : ℝ))‖ ^ 2 = (intVecSqNorm w : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [intVecSqNorm, Nat.cast_sum, Nat.cast_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (w i : ℝ) ^ 2 = ((w i).natAbs : ℝ) ^ 2
  rw [← Int.cast_pow, ← Int.natAbs_sq (w i), Int.cast_pow, Int.cast_natCast]

/-- Every nonzero integer vector can be transformed by a good matrix into a vector whose entries
all lie in `{intVecGcd v, -intVecGcd v, 0}`. -/
theorem exists_goodMatrix_entries_gcd {n : ℕ} (hn : 0 < n) {v : Fin n → ℤ} (hv : v ≠ 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, IsGoodMatrix A ∧
      ∀ i : Fin n, (A *ᵥ v) i = (intVecGcd v : ℤ) ∨
        (A *ᵥ v) i = -(intVecGcd v : ℤ) ∨ (A *ᵥ v) i = 0 := by
  suffices hmain : ∀ N : ℕ, ∀ w : Fin n → ℤ, intVecSqNorm w ≤ N → w ≠ 0 →
      ∃ A : Matrix (Fin n) (Fin n) ℤ, IsGoodMatrix A ∧
        ∀ i : Fin n, (A *ᵥ w) i = (intVecGcd w : ℤ) ∨
          (A *ᵥ w) i = -(intVecGcd w : ℤ) ∨ (A *ᵥ w) i = 0 from
    hmain (intVecSqNorm v) v le_rfl hv
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro w hN hw
    let vR : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (w i : ℝ))
    rcases eq_zero_or_pm_or_exists_stepMatrix_norm_lt hn vR with ⟨a, ha⟩ | ⟨S, hS, hnorm⟩
    · refine ⟨1, IsGoodMatrix.one, fun i ↦ ?_⟩
      rw [Matrix.one_mulVec]
      have hne0 : ∃ i₀ : Fin n, w i₀ ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hw (funext h0)
      obtain ⟨i₀, hi₀⟩ := hne0
      have hi₀_real : (w i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
      have h_abs : ∀ k : Fin n, w k ≠ 0 → (w k).natAbs = (w i₀).natAbs := by
        intro k hk
        have hkr : (w k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have hka : (w k : ℝ) = a ∨ (w k : ℝ) = -a := by
          rcases ha k with h0 | h1 | h2
          · exact False.elim (hkr h0)
          · exact Or.inl h1
          · exact Or.inr h2
        have hi₀a : (w i₀ : ℝ) = a ∨ (w i₀ : ℝ) = -a := by
          rcases ha i₀ with h0 | h1 | h2
          · exact False.elim (hi₀_real h0)
          · exact Or.inl h1
          · exact Or.inr h2
        have habs_eq : |(w k : ℝ)| = |(w i₀ : ℝ)| := by
          rcases hka with hk1 | hk2 <;> rcases hi₀a with hi1 | hi2 <;> simp [*]
        rw [← Int.cast_abs, ← Int.cast_abs] at habs_eq
        have habs_z : |w k| = |w i₀| := Int.cast_injective habs_eq
        simpa [Int.natAbs_abs] using congrArg Int.natAbs habs_z
      have hgcd : intVecGcd w = (w i₀).natAbs := by
        rw [intVecGcd_def]
        refine Nat.dvd_antisymm ?_ ?_
        · exact Finset.gcd_dvd (Finset.mem_univ i₀)
        · refine Finset.dvd_gcd fun k _ ↦ ?_
          by_cases hk : w k = 0
          · simp [hk]
          · rw [h_abs k hk]
      by_cases hwi : w i = 0
      · exact Or.inr (Or.inr hwi)
      · have habs : (w i).natAbs = intVecGcd w := by rw [hgcd, h_abs i hwi]
        rcases Int.natAbs_eq (w i) with hpos | hneg
        · left; rw [hpos, habs]
        · right; left; rw [hneg, habs]
    · let w' : Fin n → ℤ := S *ᵥ w
      have hw'_cast : (fun i ↦ (w' i : ℝ)) = (S.map (Int.cast : ℤ → ℝ)) *ᵥ vR.ofLp := by
        ext i
        change ((S *ᵥ w) i : ℝ) = ((S.map (Int.cast : ℤ → ℝ)) *ᵥ vR.ofLp) i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
        rfl
      have hsq_lt : intVecSqNorm w' < intVecSqNorm w := by
        have h1 : ‖WithLp.toLp 2 (fun i ↦ (w' i : ℝ))‖ ^ 2 < ‖vR‖ ^ 2 := by
          rw [hw'_cast]
          exact pow_lt_pow_left₀ hnorm (norm_nonneg _) (by decide)
        rw [real_norm_sq_toLp_intCast, real_norm_sq_toLp_intCast] at h1
        exact Nat.cast_lt.mp h1
      have hgcd_eq : intVecGcd w' = intVecGcd w := intVecGcd_mulVec_of_det_eq_one hS.det_eq_one w
      have hw'_ne : w' ≠ 0 := by
        rw [← intVecGcd_pos_iff, hgcd_eq, intVecGcd_pos_iff]
        exact hw
      obtain ⟨B, hB, hBw'⟩ := ih (intVecSqNorm w') (lt_of_lt_of_le hsq_lt hN) w' le_rfl hw'_ne
      refine ⟨B * S, hB.mul hS.isGoodMatrix, fun i ↦ ?_⟩
      rw [← Matrix.mulVec_mulVec]
      simpa [w', hgcd_eq] using hBw' i


private theorem odd_of_emod_four_eq_one {x : ℤ} (hx : x % 4 = 1) : Odd x := by
  rw [Int.odd_iff]
  omega

/-- Congruence characterization of good matrices: `A` is good if and only if `det A = 1`, all
off-diagonal entries are even, and all diagonal entries satisfy `A i i % 4 = 1`. -/
theorem isGoodMatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsGoodMatrix A ↔
      A.det = 1 ∧
      (∀ i j : Fin n, i ≠ j → Even (A i j)) ∧
      (∀ i : Fin n, A i i % 4 = 1) := by
  refine ⟨fun hA ↦ isGoodMatrix_isCongruenceGood hA, ?_⟩
  induction n with
  | zero =>
    intro _
    have h1 : A = 1 := Subsingleton.elim A 1
    rw [h1]
    exact IsGoodMatrix.one
  | succ m ih =>
    rintro ⟨hdet, heven, hdiag⟩
    let v : Fin (m + 1) → ℤ := fun i ↦ A i (Fin.last m)
    have hv_prim : IsPrimitiveIntVec v := isPrimitiveIntVec_col_of_det_eq_one hdet (Fin.last m)
    have hv_ne : v ≠ 0 := by
      intro h0
      have hg : intVecGcd v = 0 := intVecGcd_eq_zero_iff.mpr h0
      rw [isPrimitiveIntVec_def] at hv_prim
      omega
    obtain ⟨G₁, hG₁, hG₁v⟩ := exists_goodMatrix_entries_gcd (Nat.succ_pos m) hv_ne
    rw [isPrimitiveIntVec_def] at hv_prim
    rw [hv_prim, Int.natCast_one] at hG₁v
    let Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := G₁ * A
    have hY_cg : IsCongruenceGood Y :=
      isCongruenceGood_mul (isGoodMatrix_isCongruenceGood hG₁) ⟨hdet, heven, hdiag⟩
    have hY_last_col : ∀ i : Fin m, Y i.castSucc (Fin.last m) = 0 := by
      intro i
      have hentry : Y i.castSucc (Fin.last m) = (G₁ *ᵥ v) i.castSucc := rfl
      have hev : Even ((G₁ *ᵥ v) i.castSucc) := by
        rw [← hentry]
        exact hY_cg.2.1 i.castSucc (Fin.last m) (Fin.castSucc_ne_last i)
      rcases hG₁v i.castSucc with h1 | hneg1 | h0
      · rw [h1] at hev; rcases hev with ⟨t, ht⟩; omega
      · rw [hneg1] at hev; rcases hev with ⟨t, ht⟩; omega
      · rw [hentry, h0]
    have hY_last_last : Y (Fin.last m) (Fin.last m) = 1 := by
      have hentry : Y (Fin.last m) (Fin.last m) = (G₁ *ᵥ v) (Fin.last m) := rfl
      have hmod : ((G₁ *ᵥ v) (Fin.last m)) % 4 = 1 := by
        rw [← hentry]
        exact hY_cg.2.2 (Fin.last m)
      rcases hG₁v (Fin.last m) with h1 | hneg1 | h0
      · rw [hentry, h1]
      · rw [hneg1] at hmod; omega
      · rw [h0] at hmod; omega
    let B : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j ↦ Y i.castSucc j.castSucc
    have hB_det : B.det = 1 := by
      have hY_det := Matrix.det_succ_column Y (Fin.last m)
      have hsum : (∑ i : Fin (m + 1), (-1 : ℤ) ^ ((i : ℕ) + (Fin.last m : ℕ)) *
          Y i (Fin.last m) * (Y.submatrix i.succAbove (Fin.last m).succAbove).det) =
          (-1 : ℤ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) * Y (Fin.last m) (Fin.last m) *
          (Y.submatrix (Fin.last m).succAbove (Fin.last m).succAbove).det := by
        refine Finset.sum_eq_single (Fin.last m) ?_ (fun h ↦ False.elim (h (Finset.mem_univ _)))
        intro i _ hi
        induction i using Fin.lastCases with
        | last => exact False.elim (hi rfl)
        | cast i' => simp [hY_last_col i']
      rw [hY_cg.1, hsum, hY_last_last] at hY_det
      have hpow : (-1 : ℤ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
        rw [← two_mul]
        simp
      have hsub : Y.submatrix (Fin.last m).succAbove (Fin.last m).succAbove = B := by
        ext i j
        simp [B, Fin.succAbove_last]
      rw [hpow, hsub, one_mul, one_mul] at hY_det
      exact hY_det.symm
    have hB_even : ∀ i j : Fin m, i ≠ j → Even (B i j) := fun i j hij ↦
      hY_cg.2.1 i.castSucc j.castSucc ((Fin.castSucc_injective m).ne hij)
    have hB_diag : ∀ i : Fin m, B i i % 4 = 1 := fun i ↦ hY_cg.2.2 i.castSucc
    have hB_good : IsGoodMatrix B := ih B ⟨hB_det, hB_even, hB_diag⟩
    let E := extendLast B.adjugate
    have hE_good : IsGoodMatrix E := isGoodMatrix_extendLast hB_good.adjugate
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := E * Y
    have hM_cg : IsCongruenceGood M :=
      isCongruenceGood_mul (isGoodMatrix_isCongruenceGood hE_good) hY_cg
    have hM_top_left : ∀ i j : Fin m,
        M i.castSucc j.castSucc = (1 : Matrix (Fin m) (Fin m) ℤ) i j := by
      intro i j
      rw [← hB_good.adjugate_mul]
      simp only [M, E, Matrix.mul_apply, Fin.sum_univ_castSucc,
        extendLast_apply_castSucc_castSucc, extendLast_apply_castSucc_last, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [B]
    have hM_top_right : ∀ i : Fin m, M i.castSucc (Fin.last m) = 0 := by
      intro i
      simp only [M, E, Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp [hY_last_col]
    have hM_last_last : M (Fin.last m) (Fin.last m) = 1 := by
      simp only [M, E, Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp [hY_last_last]
    have hkill : ∀ k : ℕ, k ≤ m → ∃ G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
        IsGoodMatrix G ∧
        (∀ i j : Fin m, (G * M) i.castSucc j.castSucc = (1 : Matrix (Fin m) (Fin m) ℤ) i j) ∧
        (∀ i : Fin m, (G * M) i.castSucc (Fin.last m) = 0) ∧
        (G * M) (Fin.last m) (Fin.last m) = 1 ∧
        (∀ j : Fin m, (j : ℕ) < k → (G * M) (Fin.last m) j.castSucc = 0) := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨1, IsGoodMatrix.one, ?_, ?_, ?_, fun j hj ↦ False.elim (Nat.not_lt_zero _ hj)⟩
        · simpa using hM_top_left
        · simpa using hM_top_right
        · simpa using hM_last_last
      | succ k ihk =>
        obtain ⟨Gk, hGk, htl, htr, hll, hzero⟩ := ihk (Nat.le_of_succ_le hk)
        let j0 : Fin m := ⟨k, hk⟩
        have hMk_cg : IsCongruenceGood (Gk * M) :=
          isCongruenceGood_mul (isGoodMatrix_isCongruenceGood hGk) hM_cg
        have heven_entry : Even ((Gk * M) (Fin.last m) j0.castSucc) :=
          hMk_cg.2.1 (Fin.last m) j0.castSucc (Fin.castSucc_ne_last j0).symm
        obtain ⟨c, hc⟩ := heven_entry
        let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
          Matrix.transvection (Fin.last m) j0.castSucc (2 * (-c))
        have hT_good : IsGoodMatrix T :=
          isGoodMatrix_transvection_two_mul (Fin.castSucc_ne_last j0).symm (-c)
        refine ⟨T * Gk, hT_good.mul hGk, ?_, ?_, ?_, ?_⟩
        · intro i j
          rw [Matrix.mul_assoc]
          have hrow : (T * (Gk * M)) i.castSucc j.castSucc =
              (Gk * M) i.castSucc j.castSucc :=
            Matrix.transvection_mul_apply_of_ne (Fin.last m) j0.castSucc i.castSucc
              j.castSucc (Fin.castSucc_ne_last i) (2 * (-c)) (Gk * M)
          rw [hrow, htl]
        · intro i
          rw [Matrix.mul_assoc]
          have hrow : (T * (Gk * M)) i.castSucc (Fin.last m) =
              (Gk * M) i.castSucc (Fin.last m) :=
            Matrix.transvection_mul_apply_of_ne (Fin.last m) j0.castSucc i.castSucc
              (Fin.last m) (Fin.castSucc_ne_last i) (2 * (-c)) (Gk * M)
          rw [hrow, htr]
        · rw [Matrix.mul_assoc]
          have hrow : (T * (Gk * M)) (Fin.last m) (Fin.last m) =
              (Gk * M) (Fin.last m) (Fin.last m) +
                2 * (-c) * (Gk * M) j0.castSucc (Fin.last m) :=
            Matrix.transvection_mul_apply_same (Fin.last m) j0.castSucc (Fin.last m)
              (2 * (-c)) (Gk * M)
          rw [hrow, htr j0, mul_zero, add_zero, hll]
        · intro j hj
          rw [Matrix.mul_assoc]
          have hrow : (T * (Gk * M)) (Fin.last m) j.castSucc =
              (Gk * M) (Fin.last m) j.castSucc +
                2 * (-c) * (Gk * M) j0.castSucc j.castSucc :=
            Matrix.transvection_mul_apply_same (Fin.last m) j0.castSucc j.castSucc
              (2 * (-c)) (Gk * M)
          rw [hrow, htl j0 j]
          by_cases hjj0 : j = j0
          · subst hjj0
            rw [Matrix.one_apply_eq, mul_one, hc]
            ring
          · rw [Matrix.one_apply_ne (Ne.symm hjj0), mul_zero, add_zero]
            have hlt_k : (j : ℕ) < k := by
              have hne : (j : ℕ) ≠ k := fun h ↦ hjj0 (Fin.ext h)
              exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hne
            exact hzero j hlt_k
    obtain ⟨Gm, hGm, htl, htr, hll, hzero⟩ := hkill m le_rfl
    have hprod_one : (Gm * E * G₁) * A = 1 := by
      have hassoc : (Gm * E * G₁) * A = Gm * M := by
        simp only [M, Y, Matrix.mul_assoc]
      rw [hassoc]
      ext i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => simp [hll]
        | cast j => simp [hzero j j.isLt, Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm]
      | cast i =>
        induction j using Fin.lastCases with
        | last => simp [htr i, Matrix.one_apply_ne (Fin.castSucc_ne_last i)]
        | cast j => simp [htl i j, Matrix.one_apply, (Fin.castSucc_injective m).eq_iff]
    let H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Gm * E * G₁
    have hH_good : IsGoodMatrix H := (hGm.mul hE_good).mul hG₁
    have hA_eq : A = H.adjugate := by
      calc
        A = 1 * A := (Matrix.one_mul A).symm
        _ = (H.adjugate * H) * A := by rw [hH_good.adjugate_mul]
        _ = H.adjugate * (H * A) := Matrix.mul_assoc _ _ _
        _ = H.adjugate := by rw [hprod_one, Matrix.mul_one]
    rw [hA_eq]
    exact hH_good.adjugate

/-- Congruence characterization of good matrices using `Int.ModEq`. -/
theorem isGoodMatrix_iff_modEq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsGoodMatrix A ↔
      A.det = 1 ∧
      (∀ i j : Fin n, i ≠ j → Even (A i j)) ∧
      (∀ i : Fin n, A i i ≡ 1 [ZMOD 4]) :=
  isGoodMatrix_iff A

/-- The transpose of a good matrix is good. -/
theorem IsGoodMatrix.transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsGoodMatrix A) :
    IsGoodMatrix Aᵀ := by
  rw [isGoodMatrix_iff] at hA ⊢
  refine ⟨by rw [Matrix.det_transpose, hA.1], fun i j hij ↦ hA.2.1 j i hij.symm, fun i ↦ hA.2.2 i⟩

/-- Off-diagonal entries of a good matrix are even. -/
theorem IsGoodMatrix.even_of_ne {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsGoodMatrix A)
    {i j : Fin n} (hij : i ≠ j) : Even (A i j) :=
  ((isGoodMatrix_iff A).mp hA).2.1 i j hij

/-- Diagonal entries of a good matrix are congruent to `1` modulo `4`. -/
theorem IsGoodMatrix.emod_four_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsGoodMatrix A)
    (i : Fin n) : A i i % 4 = 1 :=
  ((isGoodMatrix_iff A).mp hA).2.2 i

/-- Diagonal entries of a good matrix are odd. -/
theorem IsGoodMatrix.odd_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsGoodMatrix A)
    (i : Fin n) : Odd (A i i) :=
  odd_of_emod_four_eq_one (hA.emod_four_diag i)

/-- Left multiplication by a good matrix preserves every entry modulo `2`. -/
theorem IsGoodMatrix.even_mul_apply_sub {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGoodMatrix A) (X : Matrix (Fin n) (Fin d) ℤ) (i : Fin n) (j : Fin d) :
    Even ((A * X) i j - X i j) := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : (A i i * X i j + ∑ k ∈ Finset.univ.erase i, A i k * X k j) - X i j =
      (A i i - 1) * X i j + ∑ k ∈ Finset.univ.erase i, A i k * X k j := by
    ring
  rw [h1]
  refine Even.add ?_ ?_
  · obtain ⟨t, ht⟩ := hA.odd_diag i
    refine Even.mul_right ⟨t, ?_⟩ _
    omega
  · refine even_sum_univ _ _ fun k hk ↦ ?_
    exact (hA.even_of_ne (Finset.ne_of_mem_erase hk).symm).mul_right _

/-- `extendFirst` preserves good matrices. -/
theorem isGoodMatrix_extendFirst {m : ℕ} {C : Matrix (Fin m) (Fin m) ℤ} (hC : IsGoodMatrix C) :
    IsGoodMatrix (extendFirst C) := by
  rw [isGoodMatrix_iff] at hC ⊢
  refine ⟨?_, ?_, ?_⟩
  · have hdet := Matrix.det_succ_column_zero (extendFirst C)
    have hsum : (∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) * extendFirst C i 0 *
        ((extendFirst C).submatrix i.succAbove Fin.succ).det) =
        (-1 : ℤ) ^ ((0 : Fin (m + 1)) : ℕ) * extendFirst C 0 0 *
          ((extendFirst C).submatrix Fin.succ Fin.succ).det := by
      refine Finset.sum_eq_single 0 ?_ (fun h ↦ False.elim (h (Finset.mem_univ _)))
      intro i _ hi
      induction i using Fin.cases with
      | zero => exact False.elim (hi rfl)
      | succ i' => simp
    rw [hsum] at hdet
    have hsub : (extendFirst C).submatrix Fin.succ Fin.succ = C := by
      ext i j
      simp
    rw [Fin.val_zero, pow_zero, one_mul, extendFirst_apply_zero_zero, one_mul, hsub, hC.1] at hdet
    exact hdet
  · intro i j hij
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact False.elim (hij rfl)
    · simp
    · simp
    · exact hC.2.1 _ _ ((Fin.succ_injective m).ne_iff.mp hij)
  · intro i
    induction i using Fin.cases
    · simp
    · simp [hC.2.2 _]

/-- `extendFirst` preserves good matrices (dot-notation alias). -/
theorem IsGoodMatrix.extendFirst {m : ℕ} {C : Matrix (Fin m) (Fin m) ℤ} (hC : IsGoodMatrix C) :
    IsGoodMatrix (arxiv_2507_22471.extendFirst C) :=
  isGoodMatrix_extendFirst hC

/-- `extendLast` preserves good matrices (dot-notation alias). -/
theorem IsGoodMatrix.extendLast {m : ℕ} {C : Matrix (Fin m) (Fin m) ℤ} (hC : IsGoodMatrix C) :
    IsGoodMatrix (arxiv_2507_22471.extendLast C) :=
  isGoodMatrix_extendLast hC

/-- Determinant of `blockLowerExtend` equals the determinant of the top-left block. -/
theorem blockLowerExtend_det {m : ℕ} (B' : Matrix (Fin m) (Fin m) ℤ) (y : Fin m → ℤ) :
    (blockLowerExtend B' y).det = B'.det := by
  have hdet := Matrix.det_succ_column (blockLowerExtend B' y) (Fin.last m)
  have hsum : (∑ i : Fin (m + 1), (-1 : ℤ) ^ ((i : ℕ) + (Fin.last m : ℕ)) *
      blockLowerExtend B' y i (Fin.last m) *
      ((blockLowerExtend B' y).submatrix i.succAbove (Fin.last m).succAbove).det) =
      (-1 : ℤ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) *
        blockLowerExtend B' y (Fin.last m) (Fin.last m) *
        ((blockLowerExtend B' y).submatrix (Fin.last m).succAbove
          (Fin.last m).succAbove).det := by
    refine Finset.sum_eq_single (Fin.last m) ?_ (fun h ↦ False.elim (h (Finset.mem_univ _)))
    intro i _ hi
    induction i using Fin.lastCases with
    | last => exact False.elim (hi rfl)
    | cast i' => simp
  rw [hsum, blockLowerExtend_apply_last_last] at hdet
  have hpow : (-1 : ℤ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
    rw [← two_mul]
    simp
  have hsub : (blockLowerExtend B' y).submatrix (Fin.last m).succAbove
      (Fin.last m).succAbove = B' := by
    ext i j
    simp [Fin.succAbove_last]
  rw [hpow, hsub, one_mul, one_mul] at hdet
  exact hdet

/-- Extending a good `m × m` matrix by an even bottom row `y` and last column `(0, ..., 0, 1)ᵀ`
yields a good `(m + 1) × (m + 1)` matrix. -/
theorem isGoodMatrix_blockLowerExtend {m : ℕ} {B' : Matrix (Fin m) (Fin m) ℤ}
    (hB' : IsGoodMatrix B') {y : Fin m → ℤ} (hy : ∀ j : Fin m, Even (y j)) :
    IsGoodMatrix (blockLowerExtend B' y) := by
  rw [isGoodMatrix_iff] at hB' ⊢
  refine ⟨by rw [blockLowerExtend_det, hB'.1], ?_, ?_⟩
  · intro i j hij
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact False.elim (hij rfl)
    · simpa using hy _
    · simp
    · simp [hB'.2.1 _ _ ((Fin.castSucc_injective m).ne_iff.mp hij)]
  · intro i
    induction i using Fin.lastCases
    · simp
    · simp [hB'.2.2 _]

/-- An `n × d` integer matrix with `d ≤ n`, odd diagonal entries, and even subdiagonal entries can
be left-multiplied by a good matrix to zero out all entries strictly below the main diagonal. -/
theorem exists_goodMatrix_below_diag_zero {n d : ℕ} (hnd : d ≤ n)
    (X : Matrix (Fin n) (Fin d) ℤ)
    (hdiag : ∀ (i : Fin n) (j : Fin d), i.1 = j.1 → Odd (X i j))
    (hbelow : ∀ (i : Fin n) (j : Fin d), j.1 < i.1 → Even (X i j)) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, IsGoodMatrix A ∧
      ∀ (i : Fin n) (j : Fin d), j.1 < i.1 → (A * X) i j = 0 := by
  induction d generalizing n with
  | zero =>
    refine ⟨1, IsGoodMatrix.one, fun i j _ ↦ j.elim0⟩
  | succ d' ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hnd' : d' ≤ n' := Nat.succ_le_succ_iff.mp hnd
    let v : Fin (n' + 1) → ℤ := fun i ↦ X i 0
    have hv0_odd : Odd (v 0) := hdiag 0 0 rfl
    have hv_ne : v ≠ 0 := by
      intro h0
      have h00 : v 0 = 0 := congrFun h0 0
      rw [h00] at hv0_odd
      exact Int.not_odd_zero hv0_odd
    have hgcd_odd : Odd (intVecGcd v : ℤ) := by
      obtain ⟨t, ht⟩ := intVecGcd_dvd v 0
      rw [ht] at hv0_odd
      exact Int.Odd.of_mul_left hv0_odd
    obtain ⟨A, hA, hAv⟩ := exists_goodMatrix_entries_gcd (Nat.succ_pos n') hv_ne
    have hAX_col0 : ∀ i : Fin n', (A * X) i.succ 0 = 0 := by
      intro i
      have hentry : (A * X) i.succ 0 = (A *ᵥ v) i.succ := rfl
      have heven : Even ((A *ᵥ v) i.succ) := by
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
        refine Even.add ?_ ?_
        · exact (hA.even_of_ne (Fin.succ_ne_zero i)).mul_right _
        · refine even_sum_univ _ _ fun k hk ↦ ?_
          have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
          obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk0
          exact (hbelow k'.succ 0 (Fin.succ_pos k')).mul_left _
      rcases hAv i.succ with h1 | h2 | h3
      · rw [h1] at heven
        exact False.elim ((Int.not_even_iff_odd.mpr hgcd_odd) heven)
      · rw [h2] at heven
        exact False.elim ((Int.not_even_iff_odd.mpr hgcd_odd.neg) heven)
      · rw [hentry, h3]
    let Y : Matrix (Fin n') (Fin d') ℤ := fun i j ↦ (A * X) i.succ j.succ
    have hY_diag : ∀ (i : Fin n') (j : Fin d'), i.1 = j.1 → Odd (Y i j) := by
      intro i j hij
      have hmod := hA.even_mul_apply_sub X i.succ j.succ
      have hodd : Odd (X i.succ j.succ) := hdiag i.succ j.succ (by simp [hij])
      have hsub : (A * X) i.succ j.succ =
          X i.succ j.succ + ((A * X) i.succ j.succ - X i.succ j.succ) := by
        ring
      change Odd ((A * X) i.succ j.succ)
      rw [hsub]
      exact hodd.add_even hmod
    have hY_below : ∀ (i : Fin n') (j : Fin d'), j.1 < i.1 → Even (Y i j) := by
      intro i j hij
      have hmod := hA.even_mul_apply_sub X i.succ j.succ
      have hev : Even (X i.succ j.succ) := hbelow i.succ j.succ (Nat.succ_lt_succ hij)
      have hsub : (A * X) i.succ j.succ =
          X i.succ j.succ + ((A * X) i.succ j.succ - X i.succ j.succ) := by
        ring
      change Even ((A * X) i.succ j.succ)
      rw [hsub]
      exact hev.add hmod
    obtain ⟨B', hB', hB'Y⟩ := ih hnd' Y hY_diag hY_below
    refine ⟨extendFirst B' * A, hB'.extendFirst.mul hA, fun i j hij ↦ ?_⟩
    rw [Matrix.mul_assoc]
    induction i using Fin.cases with
    | zero =>
      exact False.elim (Nat.not_lt_zero j.1 hij)
    | succ i' =>
      induction j using Fin.cases with
      | zero =>
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [hAX_col0]
      | succ j' =>
        have hij' : j'.1 < i'.1 := Nat.lt_of_succ_lt_succ hij
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [extendFirst_apply_succ_zero, zero_mul, zero_add, extendFirst_apply_succ_succ]
        exact hB'Y i' j' hij'

end MainLemmas

end Papers.arxiv_2507_22471
