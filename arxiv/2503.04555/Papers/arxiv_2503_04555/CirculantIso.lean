module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "Cryptoanalysis of a
   tropical triad matrix semiring key exchange protocol", arXiv:2503.04555,
   https://arxiv.org/abs/2503.04555v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04555.TriadSemiring
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.FinCases

/-!
# Circulant Matrix Isomorphism for the Triad Semiring

This module formalizes circulant matrix subsemirings and the semiring isomorphisms of Section 5
(`Mathematical Results`) of "Cryptoanalysis of a tropical triad matrix semiring
key exchange protocol" (`arXiv:2503.04555v1`), together with the circulant matrix definition
(`Circ\mathbb{M}_n(S)`) from Section 3 (`Preliminaries`).

## Main declarations

* `Papers.arxiv_2503_04555.rowCirculantSubsemiring`: the subsemiring `Circ\mathbb{M}_n(S)` of
  `n × n` circulant matrices over a semiring `S`, reusing `Matrix.rowCirculant` and
  `Matrix.circulant`, together with `rowCirculantSubsemiring_mul_comm` and
  `commSemiringRowCirculant` when `S` is commutative.
* `Papers.arxiv_2503_04555.triadToRowCirculant`,
  `Papers.arxiv_2503_04555.triadEquivRowCirculant`: the semiring isomorphism
  `Triad S ≃+* rowCirculantSubsemiring 3 S` sending `(a, b, c)` to
  `Matrix.rowCirculant ![a, b, c]`.
* `Papers.arxiv_2503_04555.triadToColCirculant`,
  `Papers.arxiv_2503_04555.triadEquivColCirculant`: the column-circulant counterpart
  `Triad S ≃+* rowCirculantSubsemiring 3 S` sending `(a, b, c)` to `Matrix.circulant ![a, b, c]`,
  contrasted via `triadToRowCirculant_ne_triadToColCirculant_witness`.
* `Papers.arxiv_2503_04555.blockIndexEquiv`, `Papers.arxiv_2503_04555.blockFlattenEquiv`,
  `Papers.arxiv_2503_04555.blockRowCirculantSubsemiring`: block-matrix flattening
  `Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) S) ≃+* Matrix (Fin (m * n)) (Fin (m * n)) S`
  and the subsemiring of block-circulant matrices.
* `Papers.arxiv_2503_04555.matrixTriadEquivMatrixCirculant`,
  `Papers.arxiv_2503_04555.matrixCirculantEquivBlockSubsemiring`,
  `Papers.arxiv_2503_04555.matrixTriadEquivBlockSubsemiring`,
  `Papers.arxiv_2503_04555.matrixTriadToBlockMatrix`: the matrix isomorphism
  `Matrix (Fin n) (Fin n) (Triad S) ≃+* blockRowCirculantSubsemiring n 3 S` and injective
  embedding into `Matrix (Fin (3 * n)) (Fin (3 * n)) S`, specialized to `TropicalInt` with
  `not_exists_add_right_neg_matrix_tropicalInt` and a nontrivial `2 × 2` (`6 × 6`) witness.

## Source correspondence

* `Arkiv.tex` (`arXiv:2503.04555v1`):
  * Lines 146–158 (Definition): `rowCirculantSubsemiring`, `mem_rowCirculantSubsemiring_iff`,
    `mem_rowCirculantSubsemiring_iff_circulant`, `mem_rowCirculantSubsemiring_iff_entries`.
  * Lines 272–305 (Theorem): `triadToRowCirculant`, `triadEquivRowCirculant`,
    `triadToColCirculant`, `triadEquivColCirculant`, `triadTropicalIntEquivCirculant`,
    `triadToRowCirculant_ne_triadToColCirculant_witness`.
  * Lines 307–333 (Corollary `\label{IsomorphismMatrix}`): `blockIndexEquiv`,
    `blockFlattenEquiv`, `blockRowCirculantSubsemiring`, `matrixTriadEquivMatrixCirculant`,
    `matrixCirculantEquivBlockSubsemiring`, `matrixTriadEquivBlockSubsemiring`,
    `matrixTriadToBlockMatrix`, `rangeS_matrixTriadToBlockMatrix`,
    `not_exists_add_right_neg_matrix_tropicalInt`.

## Formalization Notes

* In `Arkiv.tex` (`arXiv:2503.04555v1`), the definition at lines 149–156 defines
  `C[c₀, c₁, ..., c_{n-1}]` as the row-circulant matrix `(i, j) ↦ c_{j-i}`, whereas the proof
  display at lines 288–303 writes the transposed column-circulant matrix `(i, j) ↦ c_{i-j}`
  (`triadToRowCirculant_ne_triadToColCirculant_witness`). Both maps define semiring isomorphisms
  onto `rowCirculantSubsemiring 3 S` (`triadEquivRowCirculant` and `triadEquivColCirculant`).
* Corollary `\label{IsomorphismMatrix}` at line 308 writes
  `J \leq_{Ring} \mathbb{M}_{3n}(\mathbb{T})` for the image of triad matrices; because
  `Matrix (Fin (3 * n)) (Fin (3 * n)) TropicalInt` has no additive inverses for `0 < n`
  (`not_exists_add_right_neg_matrix_tropicalInt`), `J` is formalized as a `Subsemiring`
  (`blockRowCirculantSubsemiring n 3 TropicalInt`).
-/

public section

namespace Papers.arxiv_2503_04555

/-! ### 1. Circulant Matrix Subsemiring -/

section CirculantSubsemiring

/-- Product of two `n × n` row-circulant matrices over any non-unital non-associative semiring is
again a row-circulant matrix, with first row given by cyclic convolution. -/
theorem rowCirculant_mul_rowCirculant {n : ℕ} {S : Type*} [NonUnitalNonAssocSemiring S]
    (a b : Fin n → S) :
    Matrix.rowCirculant a * Matrix.rowCirculant b =
      Matrix.rowCirculant (fun d ↦ ∑ r : Fin n, a r * b (d - r)) := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
    ext i j
    simp only [Matrix.mul_apply, Matrix.rowCirculant_apply]
    refine (Fintype.sum_equiv (Equiv.addLeft i) _ _ fun r ↦ ?_).symm
    change a r * b (j - i - r) = a (i + r - i) * b (j - (i + r))
    rw [add_sub_cancel_left, sub_add_eq_sub_sub]

/-- Every column-circulant matrix `Matrix.circulant c` equals the row-circulant matrix with first
row `fun k ↦ c (-k)`. -/
theorem circulant_eq_rowCirculant_neg {n : ℕ} {S : Type*} (c : Fin n → S) :
    Matrix.circulant c = Matrix.rowCirculant (fun k ↦ c (-k)) := by
  rw [Matrix.rowCirculant_eq_circulant_neg]
  congr 1
  funext k
  rw [neg_neg]

/-- The subsemiring of `n × n` circulant matrices over a semiring `S`, characterized as the range
of `Matrix.rowCirculant` (equivalently `Matrix.circulant`). -/
@[expose] def rowCirculantSubsemiring (n : ℕ) (S : Type*) [Semiring S] :
    Subsemiring (Matrix (Fin n) (Fin n) S) where
  carrier := {M | ∃ c : Fin n → S, M = Matrix.rowCirculant c}
  zero_mem' := ⟨0, Matrix.rowCirculant_zero.symm⟩
  one_mem' := by
    cases n with
    | zero => exact ⟨0, Subsingleton.elim _ _⟩
    | succ k => exact ⟨Pi.single 0 1, Matrix.rowCirculant_single_one.symm⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (Matrix.rowCirculant_add a b).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, rowCirculant_mul_rowCirculant a b⟩

/-- Membership in `rowCirculantSubsemiring n S` holds iff the matrix is `Matrix.rowCirculant c`
for some `c : Fin n → S`. -/
@[simp, grind =]
theorem mem_rowCirculantSubsemiring_iff {n : ℕ} {S : Type*} [Semiring S]
    {M : Matrix (Fin n) (Fin n) S} :
    M ∈ rowCirculantSubsemiring n S ↔ ∃ c : Fin n → S, M = Matrix.rowCirculant c :=
  Iff.rfl

/-- Every row-circulant matrix belongs to `rowCirculantSubsemiring n S`. -/
theorem rowCirculant_mem_rowCirculantSubsemiring {n : ℕ} {S : Type*} [Semiring S]
    (c : Fin n → S) :
    Matrix.rowCirculant c ∈ rowCirculantSubsemiring n S :=
  ⟨c, rfl⟩

/-- Every column-circulant matrix belongs to `rowCirculantSubsemiring n S`. -/
theorem circulant_mem_rowCirculantSubsemiring {n : ℕ} {S : Type*} [Semiring S]
    (c : Fin n → S) :
    Matrix.circulant c ∈ rowCirculantSubsemiring n S :=
  ⟨fun k ↦ c (-k), circulant_eq_rowCirculant_neg c⟩

/-- Membership in `rowCirculantSubsemiring n S` holds iff the matrix is `Matrix.circulant c` for
some `c : Fin n → S`. -/
theorem mem_rowCirculantSubsemiring_iff_circulant {n : ℕ} {S : Type*} [Semiring S]
    {M : Matrix (Fin n) (Fin n) S} :
    M ∈ rowCirculantSubsemiring n S ↔ ∃ c : Fin n → S, M = Matrix.circulant c := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun k ↦ c (-k), Matrix.rowCirculant_eq_circulant_neg c⟩
  · rintro ⟨c, rfl⟩
    exact circulant_mem_rowCirculantSubsemiring c

/-- The underlying set of `rowCirculantSubsemiring n S` equals `Set.range Matrix.rowCirculant`. -/
theorem coe_rowCirculantSubsemiring_eq_range_rowCirculant (n : ℕ) (S : Type*) [Semiring S] :
    (rowCirculantSubsemiring n S : Set (Matrix (Fin n) (Fin n) S)) =
      Set.range Matrix.rowCirculant := by
  ext M
  simp [Set.mem_range, eq_comm]

/-- The underlying set of `rowCirculantSubsemiring n S` equals `Set.range Matrix.circulant`. -/
theorem coe_rowCirculantSubsemiring_eq_range_circulant (n : ℕ) (S : Type*) [Semiring S] :
    (rowCirculantSubsemiring n S : Set (Matrix (Fin n) (Fin n) S)) =
      Set.range Matrix.circulant := by
  ext M
  rw [SetLike.mem_coe, mem_rowCirculantSubsemiring_iff_circulant, Set.mem_range]
  simp only [eq_comm]

/-- For `n > 0`, a matrix `M` lies in `rowCirculantSubsemiring n S` iff `M i j = M 0 (j - i)`. -/
theorem mem_rowCirculantSubsemiring_iff_entries {n : ℕ} [NeZero n] {S : Type*} [Semiring S]
    {M : Matrix (Fin n) (Fin n) S} :
    M ∈ rowCirculantSubsemiring n S ↔ ∀ i j : Fin n, M i j = M 0 (j - i) := by
  constructor
  · rintro ⟨c, rfl⟩ i j; simp [Matrix.rowCirculant_apply]
  · intro h; refine ⟨M 0, ?_⟩; ext i j; simpa [Matrix.rowCirculant_apply] using h i j

/-- Multiplication in `rowCirculantSubsemiring n S` commutes when `S` is commutative. -/
theorem rowCirculantSubsemiring_mul_comm {n : ℕ} {S : Type*} [CommSemiring S]
    (A B : rowCirculantSubsemiring n S) : A * B = B * A := by
  rcases A with ⟨_, a, rfl⟩
  rcases B with ⟨_, b, rfl⟩
  exact Subtype.ext (Matrix.rowCirculant_mul_comm a b)

/-- Explicit `CommSemiring` structure on `rowCirculantSubsemiring n S` when `S` is commutative. -/
@[expose, instance_reducible] def commSemiringRowCirculant (n : ℕ) (S : Type*) [CommSemiring S] :
    CommSemiring (rowCirculantSubsemiring n S) :=
  { (inferInstance : Semiring (rowCirculantSubsemiring n S)) with
    mul_comm := rowCirculantSubsemiring_mul_comm }

end CirculantSubsemiring

/-! ### 2. Isomorphism `Triad S ≃+* rowCirculantSubsemiring 3 S` -/

section TriadCirculantIso

/-- Semiring homomorphism `Triad S →+* Matrix (Fin 3) (Fin 3) S` sending `(a, b, c)` to
`Matrix.rowCirculant ![a, b, c]`. -/
@[expose] def triadToRowCirculant (S : Type*) [Semiring S] :
    Triad S →+* Matrix (Fin 3) (Fin 3) S where
  toFun x := Matrix.rowCirculant ![x.fst, x.snd, x.trd]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.rowCirculant_apply]
  map_mul' x y := by
    rw [rowCirculant_mul_rowCirculant]
    congr 1; ext d; fin_cases d <;> simp [Fin.sum_univ_three]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.rowCirculant_apply]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.rowCirculant_apply]

/-- Definitional unfolding of `triadToRowCirculant`. -/
theorem triadToRowCirculant_def (S : Type*) [Semiring S] (x : Triad S) :
    triadToRowCirculant S x = Matrix.rowCirculant ![x.fst, x.snd, x.trd] := rfl

/-- Entrywise evaluation of `triadToRowCirculant`. -/
@[simp, grind =]
theorem triadToRowCirculant_apply (S : Type*) [Semiring S] (x : Triad S) (i j : Fin 3) :
    triadToRowCirculant S x i j = ![x.fst, x.snd, x.trd] (j - i) := rfl

/-- `triadToRowCirculant` is injective. -/
theorem triadToRowCirculant_injective (S : Type*) [Semiring S] :
    Function.Injective (triadToRowCirculant S) := by
  intro x y h
  have hv := Matrix.rowCirculant_injective h
  ext <;> [exact congrFun hv 0; exact congrFun hv 1; exact congrFun hv 2]

/-- Every matrix in the image of `triadToRowCirculant` belongs to
`rowCirculantSubsemiring 3 S`. -/
theorem mem_rowCirculantSubsemiring_triadToRowCirculant (S : Type*) [Semiring S] (x : Triad S) :
    triadToRowCirculant S x ∈ rowCirculantSubsemiring 3 S :=
  ⟨![x.fst, x.snd, x.trd], rfl⟩

/-- The subsemiring range of `triadToRowCirculant S` is `rowCirculantSubsemiring 3 S`. -/
theorem rangeS_triadToRowCirculant (S : Type*) [Semiring S] :
    (triadToRowCirculant S).rangeS = rowCirculantSubsemiring 3 S := by
  ext M
  rw [RingHom.mem_rangeS, mem_rowCirculantSubsemiring_iff]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨![x.fst, x.snd, x.trd], rfl⟩
  · rintro ⟨c, rfl⟩
    refine ⟨⟨c 0, c 1, c 2⟩, ?_⟩
    rw [triadToRowCirculant_def]; congr 1; ext k; fin_cases k <;> rfl

/-- Semiring isomorphism `Triad S ≃+* rowCirculantSubsemiring 3 S` sending `(a, b, c)` to
`Matrix.rowCirculant ![a, b, c]`. -/
@[expose] def triadEquivRowCirculant (S : Type*) [Semiring S] :
    Triad S ≃+* rowCirculantSubsemiring 3 S where
  toFun x := ⟨triadToRowCirculant S x, mem_rowCirculantSubsemiring_triadToRowCirculant S x⟩
  invFun M := ⟨(M : Matrix (Fin 3) (Fin 3) S) 0 0, (M : Matrix (Fin 3) (Fin 3) S) 0 1,
    (M : Matrix (Fin 3) (Fin 3) S) 0 2⟩
  left_inv x := by ext <;> simp
  right_inv M := by
    rcases M with ⟨_, c, rfl⟩
    apply Subtype.ext
    change triadToRowCirculant S ⟨Matrix.rowCirculant c 0 0, Matrix.rowCirculant c 0 1,
      Matrix.rowCirculant c 0 2⟩ = Matrix.rowCirculant c
    rw [triadToRowCirculant_def]
    congr 1; ext k; fin_cases k <;> simp
  map_mul' x y := Subtype.ext (map_mul (triadToRowCirculant S) x y)
  map_add' x y := Subtype.ext (map_add (triadToRowCirculant S) x y)

/-- The underlying `3 × 3` matrix of `triadEquivRowCirculant S x` is `triadToRowCirculant S x`. -/
@[simp]
theorem triadEquivRowCirculant_apply (S : Type*) [Semiring S] (x : Triad S) :
    ((triadEquivRowCirculant S x : rowCirculantSubsemiring 3 S) : Matrix (Fin 3) (Fin 3) S) =
      triadToRowCirculant S x := rfl

/-- Inverse of `triadEquivRowCirculant S` reads off row `0` of the circulant matrix. -/
@[simp]
theorem triadEquivRowCirculant_symm_apply (S : Type*) [Semiring S]
    (M : rowCirculantSubsemiring 3 S) :
    (triadEquivRowCirculant S).symm M =
      ⟨(M : Matrix (Fin 3) (Fin 3) S) 0 0, (M : Matrix (Fin 3) (Fin 3) S) 0 1,
        (M : Matrix (Fin 3) (Fin 3) S) 0 2⟩ := rfl

/-- Composing `triadEquivRowCirculant S` with subsemiring inclusion recovers
`triadToRowCirculant S`. -/
theorem triadEquivRowCirculant_toRingHom_eq (S : Type*) [Semiring S] :
    (rowCirculantSubsemiring 3 S).subtype.comp (triadEquivRowCirculant S).toRingHom =
      triadToRowCirculant S := rfl

/-- Column-circulant semiring homomorphism from `Triad S` into `3 × 3` matrices sending
`(a, b, c)` to `Matrix.circulant ![a, b, c]`. -/
@[expose] def triadToColCirculant (S : Type*) [Semiring S] :
    Triad S →+* Matrix (Fin 3) (Fin 3) S where
  toFun x := Matrix.circulant ![x.fst, x.snd, x.trd]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.circulant_apply]
  map_mul' x y := by
    rw [Matrix.Fin.circulant_mul]
    congr 1; ext d
    fin_cases d <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc,
      add_left_comm, add_comm]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.circulant_apply]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.circulant_apply]

/-- Definitional unfolding of `triadToColCirculant`. -/
theorem triadToColCirculant_def (S : Type*) [Semiring S] (x : Triad S) :
    triadToColCirculant S x = Matrix.circulant ![x.fst, x.snd, x.trd] := rfl

/-- Entrywise evaluation of `triadToColCirculant`. -/
@[simp, grind =]
theorem triadToColCirculant_apply (S : Type*) [Semiring S] (x : Triad S) (i j : Fin 3) :
    triadToColCirculant S x i j = ![x.fst, x.snd, x.trd] (i - j) := rfl

/-- `triadToColCirculant S x` is the transpose of `triadToRowCirculant S x`. -/
theorem triadToColCirculant_eq_transpose_triadToRowCirculant (S : Type*) [Semiring S]
    (x : Triad S) :
    triadToColCirculant S x = Matrix.transpose (triadToRowCirculant S x) := by
  rw [triadToColCirculant_def, triadToRowCirculant_def, Matrix.transpose_rowCirculant]

/-- `triadToColCirculant` is injective. -/
theorem triadToColCirculant_injective (S : Type*) [Semiring S] :
    Function.Injective (triadToColCirculant S) := by
  intro x y h
  have hv := Matrix.Fin.circulant_injective 3 h
  ext <;> [exact congrFun hv 0; exact congrFun hv 1; exact congrFun hv 2]

/-- Every matrix in the image of `triadToColCirculant` belongs to
`rowCirculantSubsemiring 3 S`. -/
theorem mem_rowCirculantSubsemiring_triadToColCirculant (S : Type*) [Semiring S] (x : Triad S) :
    triadToColCirculant S x ∈ rowCirculantSubsemiring 3 S :=
  circulant_mem_rowCirculantSubsemiring ![x.fst, x.snd, x.trd]

/-- Column-circulant semiring isomorphism `Triad S ≃+* rowCirculantSubsemiring 3 S` sending
`(a, b, c)` to `Matrix.circulant ![a, b, c]`. -/
@[expose] def triadEquivColCirculant (S : Type*) [Semiring S] :
    Triad S ≃+* rowCirculantSubsemiring 3 S where
  toFun x := ⟨triadToColCirculant S x, mem_rowCirculantSubsemiring_triadToColCirculant S x⟩
  invFun M := ⟨(M : Matrix (Fin 3) (Fin 3) S) 0 0, (M : Matrix (Fin 3) (Fin 3) S) 1 0,
    (M : Matrix (Fin 3) (Fin 3) S) 2 0⟩
  left_inv x := by ext <;> simp
  right_inv M := by
    rcases M with ⟨_, c, rfl⟩
    apply Subtype.ext
    have h1 : (-1 : Fin 3) = 2 := rfl
    have h2 : (-2 : Fin 3) = 1 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.rowCirculant_apply, h1, h2]
  map_mul' x y := Subtype.ext (map_mul (triadToColCirculant S) x y)
  map_add' x y := Subtype.ext (map_add (triadToColCirculant S) x y)

/-- The underlying `3 × 3` matrix of `triadEquivColCirculant S x` is `triadToColCirculant S x`. -/
@[simp]
theorem triadEquivColCirculant_apply (S : Type*) [Semiring S] (x : Triad S) :
    ((triadEquivColCirculant S x : rowCirculantSubsemiring 3 S) : Matrix (Fin 3) (Fin 3) S) =
      triadToColCirculant S x := rfl

/-- Inverse of `triadEquivColCirculant S` reads off column `0` of the circulant matrix. -/
@[simp]
theorem triadEquivColCirculant_symm_apply (S : Type*) [Semiring S]
    (M : rowCirculantSubsemiring 3 S) :
    (triadEquivColCirculant S).symm M =
      ⟨(M : Matrix (Fin 3) (Fin 3) S) 0 0, (M : Matrix (Fin 3) (Fin 3) S) 1 0,
        (M : Matrix (Fin 3) (Fin 3) S) 2 0⟩ := rfl

/-- Specialization of the circulant isomorphism to `TriadTropicalInt`. -/
@[expose] def triadTropicalIntEquivCirculant :
    TriadTropicalInt ≃+* rowCirculantSubsemiring 3 TropicalInt :=
  triadEquivRowCirculant TropicalInt

/-- Definitional unfolding of `triadTropicalIntEquivCirculant`. -/
theorem triadTropicalIntEquivCirculant_def :
    triadTropicalIntEquivCirculant = triadEquivRowCirculant TropicalInt := rfl

/-- Underlying `3 × 3` tropical matrix of `triadTropicalIntEquivCirculant x`. -/
@[simp]
theorem triadTropicalIntEquivCirculant_apply (x : TriadTropicalInt) :
    ((triadTropicalIntEquivCirculant x : rowCirculantSubsemiring 3 TropicalInt) :
      Matrix (Fin 3) (Fin 3) TropicalInt) = triadToRowCirculant TropicalInt x := rfl

/-- Inverse of `triadTropicalIntEquivCirculant` reads off row `0`. -/
@[simp]
theorem triadTropicalIntEquivCirculant_symm_apply (M : rowCirculantSubsemiring 3 TropicalInt) :
    triadTropicalIntEquivCirculant.symm M =
      ⟨(M : Matrix (Fin 3) (Fin 3) TropicalInt) 0 0,
        (M : Matrix (Fin 3) (Fin 3) TropicalInt) 0 1,
        (M : Matrix (Fin 3) (Fin 3) TropicalInt) 0 2⟩ := rfl

/-- Column-circulant specialization to `TriadTropicalInt`. -/
@[expose] def triadTropicalIntEquivColCirculant :
    TriadTropicalInt ≃+* rowCirculantSubsemiring 3 TropicalInt :=
  triadEquivColCirculant TropicalInt

end TriadCirculantIso

/-! ### 3. Block Matrix Isomorphism -/

section BlockCirculantIso

/-- Reindexing equivalence `Fin n × Fin m ≃ Fin (m * n)` placing block `(i, j)` at `j + m * i`. -/
@[expose] def blockIndexEquiv (n m : ℕ) : Fin n × Fin m ≃ Fin (m * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))

/-- Definitional unfolding of `blockIndexEquiv`. -/
theorem blockIndexEquiv_def (n m : ℕ) :
    blockIndexEquiv n m = finProdFinEquiv.trans (finCongr (Nat.mul_comm n m)) := rfl

/-- Natural-number value of `blockIndexEquiv n m (i, j)` is `j + m * i`. -/
@[simp]
theorem blockIndexEquiv_apply_val (n m : ℕ) (i : Fin n) (j : Fin m) :
    (blockIndexEquiv n m (i, j) : ℕ) = (j : ℕ) + m * (i : ℕ) := rfl

/-- Semiring isomorphism flattening `n × n` matrices of `m × m` matrices into `(m * n) × (m * n)`
matrices. -/
@[expose] def blockFlattenEquiv (n m : ℕ) (S : Type*) [Semiring S] :
    Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) S) ≃+*
      Matrix (Fin (m * n)) (Fin (m * n)) S :=
  (Matrix.compRingEquiv (Fin n) (Fin m) S).trans
    (Matrix.reindexRingEquiv S (blockIndexEquiv n m))

/-- Definitional unfolding of `blockFlattenEquiv`. -/
theorem blockFlattenEquiv_def (n m : ℕ) (S : Type*) [Semiring S] :
    blockFlattenEquiv n m S =
      (Matrix.compRingEquiv (Fin n) (Fin m) S).trans
        (Matrix.reindexRingEquiv S (blockIndexEquiv n m)) := rfl

/-- Evaluating `blockFlattenEquiv` at block-indexed coordinates extracts entry `(j₁, j₂)` of
block `(i₁, i₂)`. -/
@[simp]
theorem blockFlattenEquiv_apply_block (n m : ℕ) (S : Type*) [Semiring S]
    (M : Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) S))
    (i₁ i₂ : Fin n) (j₁ j₂ : Fin m) :
    blockFlattenEquiv n m S M (blockIndexEquiv n m (i₁, j₁)) (blockIndexEquiv n m (i₂, j₂)) =
      M i₁ i₂ j₁ j₂ := by
  simp [blockFlattenEquiv_def, RingEquiv.trans_apply, Matrix.coe_reindexRingEquiv,
    Matrix.compRingEquiv_apply]

/-- Unflattening `B` via `(blockFlattenEquiv n m S).symm` evaluates at `(i₁, i₂, j₁, j₂)` by
indexing `B` via `blockIndexEquiv`. -/
@[simp]
theorem blockFlattenEquiv_symm_apply_entry (n m : ℕ) (S : Type*) [Semiring S]
    (B : Matrix (Fin (m * n)) (Fin (m * n)) S)
    (i₁ i₂ : Fin n) (j₁ j₂ : Fin m) :
    (blockFlattenEquiv n m S).symm B i₁ i₂ j₁ j₂ =
      B (blockIndexEquiv n m (i₁, j₁)) (blockIndexEquiv n m (i₂, j₂)) := by
  simp [blockFlattenEquiv_def, RingEquiv.symm_trans_apply, Matrix.symm_reindexRingEquiv,
    Matrix.coe_reindexRingEquiv, Matrix.compRingEquiv_symm_apply]

/-- Subsemiring of `(m * n) × (m * n)` matrices all of whose `m × m` blocks are circulant. -/
@[expose] def blockRowCirculantSubsemiring (n m : ℕ) (S : Type*) [Semiring S] :
    Subsemiring (Matrix (Fin (m * n)) (Fin (m * n)) S) where
  carrier :=
    {M | ∀ i j : Fin n, (blockFlattenEquiv n m S).symm M i j ∈ rowCirculantSubsemiring m S}
  zero_mem' i j := by rw [map_zero]; exact zero_mem _
  one_mem' i j := by
    rw [map_one, Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' {A B} hA hB i j := by
    rw [map_add, Matrix.add_apply]; exact add_mem (hA i j) (hB i j)
  mul_mem' {A B} hA hB i j := by
    rw [map_mul, Matrix.mul_apply]
    exact Subsemiring.sum_mem _ fun k _ ↦ mul_mem (hA i k) (hB k j)

/-- Characterization of membership in `blockRowCirculantSubsemiring n m S`. -/
@[simp, grind =]
theorem mem_blockRowCirculantSubsemiring_iff {n m : ℕ} {S : Type*} [Semiring S]
    {M : Matrix (Fin (m * n)) (Fin (m * n)) S} :
    M ∈ blockRowCirculantSubsemiring n m S ↔
      ∀ i j : Fin n, (blockFlattenEquiv n m S).symm M i j ∈ rowCirculantSubsemiring m S :=
  Iff.rfl

/-- `blockRowCirculantSubsemiring n m S` coincides with `Subsemiring.comap` of
`(rowCirculantSubsemiring m S).matrix` along `(blockFlattenEquiv n m S).symm`. -/
theorem blockRowCirculantSubsemiring_eq_comap (n m : ℕ) (S : Type*) [Semiring S] :
    blockRowCirculantSubsemiring n m S =
      ((rowCirculantSubsemiring m S).matrix).comap
        (blockFlattenEquiv n m S).symm.toRingHom := by
  ext M; rfl

/-- Entrywise semiring isomorphism between `n × n` matrices over `Triad S` and `n × n` matrices
over `rowCirculantSubsemiring 3 S`. -/
@[expose] def matrixTriadEquivMatrixCirculant (n : ℕ) (S : Type*) [Semiring S] :
    Matrix (Fin n) (Fin n) (Triad S) ≃+*
      Matrix (Fin n) (Fin n) (rowCirculantSubsemiring 3 S) :=
  (triadEquivRowCirculant S).mapMatrix

/-- Definitional unfolding of `matrixTriadEquivMatrixCirculant`. -/
theorem matrixTriadEquivMatrixCirculant_def (n : ℕ) (S : Type*) [Semiring S] :
    matrixTriadEquivMatrixCirculant n S = (triadEquivRowCirculant S).mapMatrix := rfl

/-- Underlying `3 × 3` matrix of entry `(i, j)` under `matrixTriadEquivMatrixCirculant`. -/
@[simp]
theorem matrixTriadEquivMatrixCirculant_apply_coe (n : ℕ) (S : Type*) [Semiring S]
    (M : Matrix (Fin n) (Fin n) (Triad S)) (i j : Fin n) :
    ((matrixTriadEquivMatrixCirculant n S M i j : rowCirculantSubsemiring 3 S) :
      Matrix (Fin 3) (Fin 3) S) = triadToRowCirculant S (M i j) := rfl

/-- Entrywise evaluation of the inverse of `matrixTriadEquivMatrixCirculant`. -/
@[simp]
theorem matrixTriadEquivMatrixCirculant_symm_apply (n : ℕ) (S : Type*) [Semiring S]
    (M : Matrix (Fin n) (Fin n) (rowCirculantSubsemiring 3 S)) (i j : Fin n) :
    (matrixTriadEquivMatrixCirculant n S).symm M i j =
      (triadEquivRowCirculant S).symm (M i j) := rfl

/-- Semiring isomorphism identifying `n × n` matrices of `m × m` circulant matrices with
`blockRowCirculantSubsemiring n m S`. -/
@[expose] def matrixCirculantEquivBlockSubsemiring (n m : ℕ) (S : Type*) [Semiring S] :
    Matrix (Fin n) (Fin n) (rowCirculantSubsemiring m S) ≃+*
      blockRowCirculantSubsemiring n m S where
  toFun M :=
    ⟨blockFlattenEquiv n m S (M.map Subtype.val), fun i j ↦ by
      rw [RingEquiv.symm_apply_apply]; exact (M i j).2⟩
  invFun B := Matrix.of fun i j ↦
    ⟨(blockFlattenEquiv n m S).symm (B : Matrix (Fin (m * n)) (Fin (m * n)) S) i j, B.2 i j⟩
  left_inv M := by
    refine Matrix.ext fun i j ↦ Subtype.ext ?_
    change (blockFlattenEquiv n m S).symm (blockFlattenEquiv n m S (M.map Subtype.val)) i j =
      (M i j : Matrix (Fin m) (Fin m) S)
    rw [RingEquiv.symm_apply_apply, Matrix.map_apply]
  right_inv B := by
    apply Subtype.ext
    change blockFlattenEquiv n m S
      ((Matrix.of fun i j ↦ (⟨(blockFlattenEquiv n m S).symm (B : Matrix _ _ S) i j,
        B.2 i j⟩ : rowCirculantSubsemiring m S)).map Subtype.val) = (B : Matrix _ _ S)
    have hmap :
        (Matrix.of fun i j ↦ (⟨(blockFlattenEquiv n m S).symm (B : Matrix _ _ S) i j,
          B.2 i j⟩ : rowCirculantSubsemiring m S)).map Subtype.val =
          (blockFlattenEquiv n m S).symm (B : Matrix _ _ S) := rfl
    rw [hmap, RingEquiv.apply_symm_apply]
  map_mul' M N := by
    apply Subtype.ext
    change blockFlattenEquiv n m S ((M * N).map Subtype.val) =
      blockFlattenEquiv n m S (M.map Subtype.val) * blockFlattenEquiv n m S (N.map Subtype.val)
    rw [← map_mul]; congr 1
    exact ((rowCirculantSubsemiring m S).subtype.mapMatrix.map_mul M N)
  map_add' M N := by
    apply Subtype.ext
    change blockFlattenEquiv n m S ((M + N).map Subtype.val) =
      blockFlattenEquiv n m S (M.map Subtype.val) + blockFlattenEquiv n m S (N.map Subtype.val)
    rw [← map_add]; rfl

/-- Underlying `(m * n) × (m * n)` matrix of `matrixCirculantEquivBlockSubsemiring n m S M`. -/
@[simp]
theorem matrixCirculantEquivBlockSubsemiring_apply_coe (n m : ℕ) (S : Type*) [Semiring S]
    (M : Matrix (Fin n) (Fin n) (rowCirculantSubsemiring m S)) :
    (matrixCirculantEquivBlockSubsemiring n m S M : Matrix (Fin (m * n)) (Fin (m * n)) S) =
      blockFlattenEquiv n m S (M.map Subtype.val) := rfl

/-- Inverse of `matrixCirculantEquivBlockSubsemiring` extracts the `(i, j)` circulant block. -/
@[simp]
theorem matrixCirculantEquivBlockSubsemiring_symm_apply (n m : ℕ) (S : Type*) [Semiring S]
    (B : blockRowCirculantSubsemiring n m S) (i j : Fin n) :
    (((matrixCirculantEquivBlockSubsemiring n m S).symm B i j :
      rowCirculantSubsemiring m S) : Matrix (Fin m) (Fin m) S) =
      (blockFlattenEquiv n m S).symm (B : Matrix (Fin (m * n)) (Fin (m * n)) S) i j := rfl

/-- Semiring isomorphism between `n × n` matrices over `Triad S` and
`blockRowCirculantSubsemiring n 3 S`. -/
@[expose] def matrixTriadEquivBlockSubsemiring (n : ℕ) (S : Type*) [Semiring S] :
    Matrix (Fin n) (Fin n) (Triad S) ≃+* blockRowCirculantSubsemiring n 3 S :=
  (matrixTriadEquivMatrixCirculant n S).trans (matrixCirculantEquivBlockSubsemiring n 3 S)

/-- Definitional unfolding of `matrixTriadEquivBlockSubsemiring`. -/
theorem matrixTriadEquivBlockSubsemiring_def (n : ℕ) (S : Type*) [Semiring S] :
    matrixTriadEquivBlockSubsemiring n S =
      (matrixTriadEquivMatrixCirculant n S).trans
        (matrixCirculantEquivBlockSubsemiring n 3 S) := rfl

/-- Underlying `(3 * n) × (3 * n)` matrix of `matrixTriadEquivBlockSubsemiring n S M`. -/
@[simp]
theorem matrixTriadEquivBlockSubsemiring_apply_coe (n : ℕ) (S : Type*) [Semiring S]
    (M : Matrix (Fin n) (Fin n) (Triad S)) :
    (matrixTriadEquivBlockSubsemiring n S M : Matrix (Fin (3 * n)) (Fin (3 * n)) S) =
      blockFlattenEquiv n 3 S (M.map (triadToRowCirculant S)) := rfl

/-- Canonical injective semiring homomorphism embedding `Matrix (Fin n) (Fin n) (Triad S)` into
`Matrix (Fin (3 * n)) (Fin (3 * n)) S`. -/
@[expose] def matrixTriadToBlockMatrix (n : ℕ) (S : Type*) [Semiring S] :
    Matrix (Fin n) (Fin n) (Triad S) →+* Matrix (Fin (3 * n)) (Fin (3 * n)) S :=
  (blockRowCirculantSubsemiring n 3 S).subtype.comp
    (matrixTriadEquivBlockSubsemiring n S).toRingHom

/-- Unapplied formula for `matrixTriadToBlockMatrix n S M`. -/
theorem matrixTriadToBlockMatrix_def (n : ℕ) (S : Type*) [Semiring S]
    (M : Matrix (Fin n) (Fin n) (Triad S)) :
    matrixTriadToBlockMatrix n S M =
      blockFlattenEquiv n 3 S (M.map (triadToRowCirculant S)) := rfl

/-- Block-coordinate evaluation of `matrixTriadToBlockMatrix`. -/
@[simp, grind =]
theorem matrixTriadToBlockMatrix_apply_block (n : ℕ) (S : Type*) [Semiring S]
    (M : Matrix (Fin n) (Fin n) (Triad S)) (i₁ i₂ : Fin n) (j₁ j₂ : Fin 3) :
    matrixTriadToBlockMatrix n S M (blockIndexEquiv n 3 (i₁, j₁))
        (blockIndexEquiv n 3 (i₂, j₂)) =
      triadToRowCirculant S (M i₁ i₂) j₁ j₂ := by
  rw [matrixTriadToBlockMatrix_def, blockFlattenEquiv_apply_block, Matrix.map_apply]

/-- `matrixTriadToBlockMatrix n S` is injective. -/
theorem matrixTriadToBlockMatrix_injective (n : ℕ) (S : Type*) [Semiring S] :
    Function.Injective (matrixTriadToBlockMatrix n S) :=
  Subtype.val_injective.comp (matrixTriadEquivBlockSubsemiring n S).injective

/-- Every matrix in the image of `matrixTriadToBlockMatrix n S` lies in
`blockRowCirculantSubsemiring n 3 S`. -/
theorem mem_blockRowCirculantSubsemiring_matrixTriadToBlockMatrix (n : ℕ) (S : Type*) [Semiring S]
    (M : Matrix (Fin n) (Fin n) (Triad S)) :
    matrixTriadToBlockMatrix n S M ∈ blockRowCirculantSubsemiring n 3 S :=
  (matrixTriadEquivBlockSubsemiring n S M).2

/-- The subsemiring range of `matrixTriadToBlockMatrix n S` is
`blockRowCirculantSubsemiring n 3 S`. -/
theorem rangeS_matrixTriadToBlockMatrix (n : ℕ) (S : Type*) [Semiring S] :
    (matrixTriadToBlockMatrix n S).rangeS = blockRowCirculantSubsemiring n 3 S := by
  ext B
  rw [RingHom.mem_rangeS]
  constructor
  · rintro ⟨M, rfl⟩; exact mem_blockRowCirculantSubsemiring_matrixTriadToBlockMatrix n S M
  · intro hB
    refine ⟨(matrixTriadEquivBlockSubsemiring n S).symm ⟨B, hB⟩, ?_⟩
    exact congrArg Subtype.val ((matrixTriadEquivBlockSubsemiring n S).apply_symm_apply ⟨B, hB⟩)

/-! ### 4. Tropical Specializations and Concrete Witnesses -/

/-- Semiring isomorphism between `n × n` tropical triad matrices and the `3n × 3n` tropical
block-circulant subsemiring. -/
@[expose] def matrixTriadTropicalIntEquivBlockSubsemiring (n : ℕ) :
    Matrix (Fin n) (Fin n) TriadTropicalInt ≃+*
      blockRowCirculantSubsemiring n 3 TropicalInt :=
  matrixTriadEquivBlockSubsemiring n TropicalInt

/-- Definitional unfolding of `matrixTriadTropicalIntEquivBlockSubsemiring`. -/
theorem matrixTriadTropicalIntEquivBlockSubsemiring_def (n : ℕ) :
    matrixTriadTropicalIntEquivBlockSubsemiring n =
      matrixTriadEquivBlockSubsemiring n TropicalInt := rfl

/-- Canonical injective embedding of `n × n` tropical triad matrices into
`(3 * n) × (3 * n)` tropical matrices. -/
@[expose] def matrixTriadTropicalIntToBlockMatrix (n : ℕ) :
    Matrix (Fin n) (Fin n) TriadTropicalInt →+*
      Matrix (Fin (3 * n)) (Fin (3 * n)) TropicalInt :=
  matrixTriadToBlockMatrix n TropicalInt

/-- Definitional unfolding of `matrixTriadTropicalIntToBlockMatrix`. -/
theorem matrixTriadTropicalIntToBlockMatrix_def (n : ℕ) :
    matrixTriadTropicalIntToBlockMatrix n = matrixTriadToBlockMatrix n TropicalInt := rfl

/-- Block-coordinate evaluation of `matrixTriadTropicalIntToBlockMatrix`. -/
@[simp, grind =]
theorem matrixTriadTropicalIntToBlockMatrix_apply_block (n : ℕ)
    (M : Matrix (Fin n) (Fin n) TriadTropicalInt) (i₁ i₂ : Fin n) (j₁ j₂ : Fin 3) :
    matrixTriadTropicalIntToBlockMatrix n M (blockIndexEquiv n 3 (i₁, j₁))
        (blockIndexEquiv n 3 (i₂, j₂)) =
      triadToRowCirculant TropicalInt (M i₁ i₂) j₁ j₂ :=
  matrixTriadToBlockMatrix_apply_block n TropicalInt M i₁ i₂ j₁ j₂

/-- `matrixTriadTropicalIntToBlockMatrix n` is injective. -/
theorem matrixTriadTropicalIntToBlockMatrix_injective (n : ℕ) :
    Function.Injective (matrixTriadTropicalIntToBlockMatrix n) :=
  matrixTriadToBlockMatrix_injective n TropicalInt

/-- The subsemiring range of `matrixTriadTropicalIntToBlockMatrix n` is
`blockRowCirculantSubsemiring n 3 TropicalInt`. -/
theorem rangeS_matrixTriadTropicalIntToBlockMatrix (n : ℕ) :
    (matrixTriadTropicalIntToBlockMatrix n).rangeS =
      blockRowCirculantSubsemiring n 3 TropicalInt :=
  rangeS_matrixTriadToBlockMatrix n TropicalInt

/-- Concrete witness on `TriadTropicalInt` distinguishing the row-circulant map `(a, b, c) ↦
Matrix.rowCirculant ![a, b, c]` from the transposed column-circulant map
`(a, b, c) ↦ Matrix.circulant ![a, b, c]` whenever the second and third coordinates differ. -/
theorem triadToRowCirculant_ne_triadToColCirculant_witness :
    let t : ℤ → TropicalInt := fun k ↦ MaxTropical.trop (k : WithBot ℤ)
    let x : TriadTropicalInt := ⟨t 0, t 1, t 2⟩
    triadToRowCirculant TropicalInt x ≠ triadToColCirculant TropicalInt x := by
  intro t x hEq
  have h01 := congrFun (congrFun hEq 0) 1
  simp only [triadToRowCirculant_apply, triadToColCirculant_apply] at h01
  have hidx1 : (1 - 0 : Fin 3) = 1 := rfl
  have hidx2 : (0 - 1 : Fin 3) = 2 := rfl
  rw [hidx1, hidx2] at h01
  have hz := congrArg MaxTropical.untrop h01
  simp [x, t] at hz

/-- For every positive dimension `0 < n`, the multiplicative identity of
`Matrix (Fin (3 * n)) (Fin (3 * n)) TropicalInt` has no additive inverse, showing that
`Matrix (Fin (3 * n)) (Fin (3 * n)) TropicalInt` is not a ring (so its block-circulant image is
a `Subsemiring` rather than a `Subring`). -/
theorem not_exists_add_right_neg_matrix_tropicalInt {n : ℕ} (hn : 0 < n) :
    ¬ ∃ B : Matrix (Fin (3 * n)) (Fin (3 * n)) TropicalInt, 1 + B = 0 := by
  rintro ⟨B, hB⟩
  let i₀ : Fin (3 * n) := ⟨0, Nat.mul_pos (by decide) hn⟩
  have h00 := congrArg MaxTropical.untrop (congrFun (congrFun hB i₀) i₀)
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.zero_apply, MaxTropical.untrop_add,
    MaxTropical.untrop_one, MaxTropical.untrop_zero] at h00
  have hle : (0 : WithBot ℤ) ≤ (0 : WithBot ℤ) ⊔ MaxTropical.untrop (B i₀ i₀) := le_sup_left
  rw [h00] at hle
  exact WithBot.zero_ne_bot (le_bot_iff.mp hle)

/-- Nontrivial `2 × 2` (`6 × 6`) arithmetic witness over `TriadTropicalInt`: distinct matrices
`A ≠ B` map to distinct `6 × 6` tropical matrices whose products match entrywise and fail to
commute (`A * B ≠ B * A`). -/
theorem matrix_triadTropicalInt_block_witness :
    let t : ℤ → TropicalInt := fun k ↦ MaxTropical.trop (k : WithBot ℤ)
    let A : Matrix (Fin 2) (Fin 2) TriadTropicalInt :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then ⟨t 1, t 0, 0⟩
        else if i = 0 ∧ j = 1 then ⟨t 2, 0, t 1⟩
        else if i = 1 ∧ j = 0 then ⟨0, t 1, t 2⟩
        else ⟨t 0, t 3, 0⟩
    let B : Matrix (Fin 2) (Fin 2) TriadTropicalInt :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then ⟨t 0, t 1, 0⟩
        else if i = 0 ∧ j = 1 then ⟨0, t 2, t 1⟩
        else if i = 1 ∧ j = 0 then ⟨t 3, 0, t 0⟩
        else ⟨t 1, 0, t 2⟩
    let φ := matrixTriadTropicalIntToBlockMatrix 2
    φ A ≠ φ B ∧
      φ (A * B) = φ A * φ B ∧
      φ (A * B) 0 0 = t 5 ∧
      φ (A * B) 1 2 = t 2 ∧
      φ (B * A) 0 0 = t 4 ∧
      φ A * φ B ≠ φ B * φ A := by
  intro t A B φ
  have h1ne0 : ¬ ((1 : Fin 2) = 0) := by decide
  have h0ne1 : ¬ ((0 : Fin 2) = 1) := by decide
  have hAB00 : (A * B) 0 0 = ⟨t 5, t 2, t 4⟩ := by
    simp only [A, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      h1ne0, h0ne1, and_self, and_false, false_and, ↓reduceIte]
    ext <;> apply MaxTropical.untrop_injective
    · change max (max (1 + 0 : WithBot ℤ) (0 + ⊥) ⊔ (⊥ + 1))
        (max (2 + 3 : WithBot ℤ) (⊥ + 0) ⊔ (1 + ⊥)) = (5 : ℤ)
      decide
    · change max (max (1 + 1 : WithBot ℤ) (0 + 0) ⊔ (⊥ + ⊥))
        (max (2 + ⊥ : WithBot ℤ) (⊥ + 3) ⊔ (1 + 0)) = (2 : ℤ)
      decide
    · change max (max (1 + ⊥ : WithBot ℤ) (0 + 1) ⊔ (⊥ + 0))
        (max (2 + 0 : WithBot ℤ) (⊥ + ⊥) ⊔ (1 + 3)) = (4 : ℤ)
      decide
  have hBA00 : (B * A) 0 0 = ⟨t 4, t 3, t 3⟩ := by
    simp only [A, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      h1ne0, h0ne1, and_self, and_false, false_and, ↓reduceIte]
    ext <;> apply MaxTropical.untrop_injective
    · change max (max (0 + 1 : WithBot ℤ) (1 + ⊥) ⊔ (⊥ + 0))
        (max (⊥ + ⊥ : WithBot ℤ) (2 + 2) ⊔ (1 + 1)) = (4 : ℤ)
      decide
    · change max (max (0 + 0 : WithBot ℤ) (1 + 1) ⊔ (⊥ + ⊥))
        (max (⊥ + 1 : WithBot ℤ) (2 + ⊥) ⊔ (1 + 2)) = (3 : ℤ)
      decide
    · change max (max (0 + ⊥ : WithBot ℤ) (1 + 0) ⊔ (⊥ + 1))
        (max (⊥ + 2 : WithBot ℤ) (2 + 1) ⊔ (1 + ⊥)) = (3 : ℤ)
      decide
  have h00 : φ (A * B) 0 0 = t 5 := by
    change φ (A * B) (blockIndexEquiv 2 3 (0, 0)) (blockIndexEquiv 2 3 (0, 0)) = t 5
    rw [matrixTriadTropicalIntToBlockMatrix_apply_block, hAB00]; simp
  have h12 : φ (A * B) 1 2 = t 2 := by
    change φ (A * B) (blockIndexEquiv 2 3 (0, 1)) (blockIndexEquiv 2 3 (0, 2)) = t 2
    rw [matrixTriadTropicalIntToBlockMatrix_apply_block, hAB00]; simp
  have hBA00' : φ (B * A) 0 0 = t 4 := by
    change φ (B * A) (blockIndexEquiv 2 3 (0, 0)) (blockIndexEquiv 2 3 (0, 0)) = t 4
    rw [matrixTriadTropicalIntToBlockMatrix_apply_block, hBA00]; simp
  refine ⟨?_, φ.map_mul A B, h00, h12, hBA00', ?_⟩
  · intro h
    have h' := congrFun (congrFun h (blockIndexEquiv 2 3 (0, 0))) (blockIndexEquiv 2 3 (0, 0))
    simp only [φ, matrixTriadTropicalIntToBlockMatrix_apply_block, triadToRowCirculant_apply,
      sub_self, Matrix.cons_val_zero, A, B, Matrix.of_apply, and_self, ↓reduceIte] at h'
    have hz := congrArg MaxTropical.untrop h'
    simp [t] at hz
  · intro hcomm
    have h'' := congrFun (congrFun hcomm 0) 0
    rw [← φ.map_mul A B, ← φ.map_mul B A, h00, hBA00'] at h''
    have hz := congrArg MaxTropical.untrop h''
    simp [t] at hz

end BlockCirculantIso

end Papers.arxiv_2503_04555
