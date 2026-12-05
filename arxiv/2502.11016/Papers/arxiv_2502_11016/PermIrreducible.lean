module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José J. Oliveira, Ana Sofia Teixeira,
   "Global attractivity criteria for a discrete-time Hopfield neural network model with
   unbounded delays via singular M-matrices", arXiv:2502.11016 (v1),
   https://arxiv.org/abs/2502.11016v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PZeroMatrix
public import Mathlib.Data.Matrix.PEquiv

/-!
# M-Matrix Characterizations and Permutation Irreducibility on `Fin n`

Finite-dimensional matrix preliminaries on `Matrix (Fin n) (Fin n) ℝ` corresponding to Section 2 of
`arXiv:2502.11016v1`:

1. Principal-minor definitions of M-matrices and nonsingular M-matrices within `Z^{n × n}`.
2. Row-transpose weak sign-reversal characterization of M-matrices within `Z^{n × n}`.
3. Permutation-similarity reducibility (`IsPermReducible`) and irreducibility (`IsPermIrreducible`),
   equivalence bridges to `Matrix.IsBlockReducible` and `Matrix.IsBlockIrreducible`, and the
   automatic dimension bound `2 ≤ n` for singular permutation-irreducible matrices.
4. Strictly positive right nullvectors for singular permutation-irreducible M-matrices.

## Main declarations

* `Papers.arxiv_2502_11016.isMMatrix_fin_iff_isZMatrix_and_forall_principalMinor_nonneg`
* `Papers.arxiv_2502_11016.isNonsingularMMatrix_fin_iff_isZMatrix_and_forall_principalMinor_pos`
* `Papers.arxiv_2502_11016.isMMatrix_fin_iff_row_mul_transpose`
* `Papers.arxiv_2502_11016.IsPermReducible`, `Papers.arxiv_2502_11016.isPermReducible_def`,
  `Papers.arxiv_2502_11016.isPermReducible_iff`
* `Papers.arxiv_2502_11016.IsPermIrreducible`, `Papers.arxiv_2502_11016.isPermIrreducible_def`,
  `Papers.arxiv_2502_11016.isPermIrreducible_iff`,
  `Papers.arxiv_2502_11016.IsPermIrreducible.pos`,
  `Papers.arxiv_2502_11016.IsPermIrreducible.not_isPermReducible`
* `Papers.arxiv_2502_11016.isPermReducible_iff_isBlockReducible_or_eq_zero`,
  `Papers.arxiv_2502_11016.isPermIrreducible_iff_isBlockIrreducible_and_ne_zero`,
  `Papers.arxiv_2502_11016.isPermIrreducible_iff_isBlockIrreducible_of_two_le`,
  `Papers.arxiv_2502_11016.IsPermIrreducible.two_le_of_det_eq_zero`
* `Papers.arxiv_2502_11016.exists_pos_mulVec_eq_zero_of_isPermIrreducible_of_two_le`,
  `Papers.arxiv_2502_11016.exists_pos_mul_transpose_of_isPermIrreducible_of_two_le`,
  `Papers.arxiv_2502_11016.exists_pos_mulVec_eq_zero_of_isPermIrreducible`

## Source correspondence

Corresponds to `document-principal2.tex` (`arXiv:2502.11016v1`),
Section 2 (`\label{preliminaries}`, lines 144–173):
* Definition 2.1 (lines 144–150):
  `isMMatrix_fin_iff_isZMatrix_and_forall_principalMinor_nonneg`,
  `isNonsingularMMatrix_fin_iff_isZMatrix_and_forall_principalMinor_pos`.
* Theorem 2.2 (`\label{teorema-B+P-1}`, Berman–Plemmons Theorem 4.4.6, lines 153–157):
  `isMMatrix_fin_iff_row_mul_transpose`.
* Definition 2.3 (Berman–Plemmons Definition 2.1.2, lines 159–168): `IsPermReducible`,
  `IsPermIrreducible`, and bridges to `Matrix.IsBlockReducible` / `Matrix.IsBlockIrreducible`.
* Theorem 2.4 (`\label{teo-smmi}`, Berman–Plemmons Theorem 6.4.16, lines 171–173):
  `exists_pos_mulVec_eq_zero_of_isPermIrreducible_of_two_le`,
  `exists_pos_mul_transpose_of_isPermIrreducible_of_two_le`,
  `exists_pos_mulVec_eq_zero_of_isPermIrreducible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11016

open Matrix

/-- On `Matrix (Fin n) (Fin n) ℝ`, `A` is an M-matrix if and only if `A` is a Z-matrix and all
principal minors of `A` are nonnegative. -/
theorem isMMatrix_fin_iff_isZMatrix_and_forall_principalMinor_nonneg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} :
    A.IsMMatrix ↔ A.IsZMatrix ∧ ∀ s : Finset (Fin n), 0 ≤ A.principalMinor s := by
  rw [isMMatrix_iff_isZMatrix_and_isP0Matrix, isP0Matrix_iff]

/-- On `Matrix (Fin n) (Fin n) ℝ`, `A` is a nonsingular M-matrix if and only if `A` is a Z-matrix
and all nonempty principal minors of `A` are strictly positive. -/
theorem isNonsingularMMatrix_fin_iff_isZMatrix_and_forall_principalMinor_pos {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} :
    A.IsNonsingularMMatrix ↔
      A.IsZMatrix ∧ ∀ s : Finset (Fin n), s.Nonempty → 0 < A.principalMinor s := by
  rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix, isPMatrix_iff]

/-- Row-transpose weak sign-reversal characterization of M-matrices within `Z^{n × n}`: a Z-matrix
`A : Matrix (Fin n) (Fin n) ℝ` is an M-matrix if and only if for every nonzero vector
`z : Fin n → ℝ`, setting the `1 × n` row vector `y = (A * zᵀ)ᵀ`, there exists an index `i` with
`z i ≠ 0` and `0 ≤ z i * y 0 i`. -/
theorem isMMatrix_fin_iff_row_mul_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hZ : A.IsZMatrix) :
    A.IsMMatrix ↔ ∀ z : Fin n → ℝ, z ≠ 0 →
      ∃ i : Fin n, z i ≠ 0 ∧ 0 ≤ z i * (A * (replicateRow (Fin 1) z)ᵀ)ᵀ (0 : Fin 1) i := by
  have hrow : ∀ (z : Fin n → ℝ) (i : Fin n),
      (A * (replicateRow (Fin 1) z)ᵀ)ᵀ (0 : Fin 1) i = (A *ᵥ z) i := fun z i ↦ by
    rw [transpose_replicateRow, ← replicateRow_mulVec, replicateRow_apply]
  simp_rw [hrow]
  exact hZ.isMMatrix_iff_forall_exists_ne_zero_and_mul_mulVec_nonneg

/-- A square matrix `A : Matrix (Fin n) (Fin n) ℝ` is **permutation-reducible** if either there
exist a permutation `σ : Equiv.Perm (Fin n)` and `0 < k < n` making the upper-right `k × (n - k)`
block of `P * A * Pᵀ` vanish (where `P = σ.toPEquiv.toMatrix`), or `n = 1` and `A = 0`. -/
def IsPermReducible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∃ (σ : Equiv.Perm (Fin n)) (k : ℕ), 0 < k ∧ k < n ∧
    ∀ i j : Fin n, i.1 < k → k ≤ j.1 →
      ((σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ) * A *
        (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j = 0) ∨
  (n = 1 ∧ A = 0)

/-- Definitional characterization of `IsPermReducible`. -/
theorem isPermReducible_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsPermReducible A ↔
      (∃ (σ : Equiv.Perm (Fin n)) (k : ℕ), 0 < k ∧ k < n ∧
        ∀ i j : Fin n, i.1 < k → k ≤ j.1 →
          ((σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ) * A *
            (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j = 0) ∨
      (n = 1 ∧ A = 0) := by rfl

@[simp, grind =]
theorem isPermReducible_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsPermReducible A ↔
      (∃ (σ : Equiv.Perm (Fin n)) (k : ℕ), 0 < k ∧ k < n ∧
        ∀ i j : Fin n, i.1 < k → k ≤ j.1 →
          ((σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ) * A *
            (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j = 0) ∨
      (n = 1 ∧ A = 0) := by rfl

/-- A square matrix `A : Matrix (Fin n) (Fin n) ℝ` is **permutation-irreducible** if `0 < n` and
`A` is not permutation-reducible. -/
def IsPermIrreducible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 < n ∧ ¬ IsPermReducible A

/-- Definitional characterization of `IsPermIrreducible`. -/
theorem isPermIrreducible_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsPermIrreducible A ↔ 0 < n ∧ ¬ IsPermReducible A := by rfl

@[simp, grind =]
theorem isPermIrreducible_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsPermIrreducible A ↔ 0 < n ∧ ¬ IsPermReducible A := by rfl

/-- Every permutation-irreducible matrix has positive order `0 < n`. -/
theorem IsPermIrreducible.pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPermIrreducible A) :
    0 < n := hA.1

/-- Every permutation-irreducible matrix is not permutation-reducible. -/
theorem IsPermIrreducible.not_isPermReducible {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPermIrreducible A) : ¬ IsPermReducible A := hA.2

private lemma permConj_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    ((σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ) * A *
      (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j = A (σ i) (σ j) := by
  have htr : ((σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ))ᵀ =
      (σ.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← PEquiv.toMatrix_symm, Equiv.toPEquiv_symm]
  rw [PEquiv.toMatrix_toPEquiv_mul, htr, PEquiv.mul_toMatrix_toPEquiv]
  simp

private lemma exists_perm_split_iff_isBlockReducible {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    (∃ (σ : Equiv.Perm (Fin n)) (k : ℕ), 0 < k ∧ k < n ∧
      ∀ i j : Fin n, i.1 < k → k ≤ j.1 →
        ((σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ) * A *
          (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j = 0) ↔
      A.IsBlockReducible := by
  constructor
  · rintro ⟨σ, k, hk0, hkn, hzero⟩
    let s : Finset (Fin n) := Finset.univ.filter fun x ↦ k ≤ (σ.symm x).1
    have hs : s.Nonempty := ⟨σ ⟨k, hkn⟩, by simp [s]⟩
    have hs_ne : s ≠ Finset.univ := fun huniv ↦ by
      have hmem : σ ⟨0, by omega⟩ ∈ s := huniv ▸ Finset.mem_univ _
      simp [s] at hmem; omega
    refine ⟨s, hs, hs_ne, fun x hx y hy ↦ ?_⟩
    have hx' : (σ.symm x).1 < k := by
      have hnot : ¬ k ≤ (σ.symm x).1 := by simpa [s] using hx
      omega
    have hy' : k ≤ (σ.symm y).1 := by simpa [s] using hy
    have hz := hzero (σ.symm x) (σ.symm y) hx' hy'
    rwa [permConj_apply, σ.apply_symm_apply, σ.apply_symm_apply] at hz
  · rintro ⟨s, hs, hs_ne, hzero⟩
    let t : Finset (Fin n) := sᶜ
    have ht : t.Nonempty := by
      have hnot : ∃ x : Fin n, x ∉ s := by
        by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨x, hx⟩ := hnot
      exact ⟨x, Finset.mem_compl.mpr hx⟩
    have hsum : t.card + s.card = n := by simp [t]
    have hk0 : 0 < t.card := Finset.card_pos.mpr ht
    have hscard : 0 < s.card := Finset.card_pos.mpr hs
    have hkn : t.card < n := by omega
    let e₁ : Fin t.card ≃ ↥t := (Fintype.equivOfCardEq (by simp)).symm
    let e₂ : Fin s.card ≃ ↥s := (Fintype.equivOfCardEq (by simp)).symm
    let f : Fin n → Fin n := fun i ↦
      if hi : i.1 < t.card then (e₁ ⟨i.1, hi⟩).1
      else (e₂ ⟨i.1 - t.card, by omega⟩).1
    have hinj : Function.Injective f := fun i j hij ↦ by
      by_cases hi : i.1 < t.card <;> by_cases hj : j.1 < t.card <;>
        simp only [f, hi, hj, ↓reduceDIte] at hij
      · have heq : (⟨i.1, hi⟩ : Fin t.card) = ⟨j.1, hj⟩ := e₁.injective (Subtype.ext hij)
        exact Fin.ext (Fin.mk.inj_iff.mp heq)
      · exact False.elim ((Finset.mem_compl.mp (e₁ ⟨i.1, hi⟩).2) (hij ▸ (e₂ _).2))
      · exact False.elim ((Finset.mem_compl.mp (e₁ ⟨j.1, hj⟩).2) (hij.symm ▸ (e₂ _).2))
      · have heq : i.1 - t.card = j.1 - t.card :=
          Fin.mk.inj_iff.mp (e₂.injective (Subtype.ext hij))
        exact Fin.ext (by omega)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine ⟨σ, t.card, hk0, hkn, fun i j hi hj ↦ ?_⟩
    rw [permConj_apply]
    have hσi : σ i ∉ s := by
      change f i ∉ s; simp only [f, hi, ↓reduceDIte]
      exact Finset.mem_compl.mp (e₁ ⟨i.1, hi⟩).2
    have hσj : σ j ∈ s := by
      have hnot : ¬ j.1 < t.card := by omega
      change f j ∈ s; simp only [f, hnot, ↓reduceDIte]
      exact (e₂ ⟨j.1 - t.card, by omega⟩).2
    exact hzero (σ i) hσi (σ j) hσj

private lemma isBlockReducible_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (0 : Matrix (Fin n) (Fin n) ℝ).IsBlockReducible := by
  refine ⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _, fun huniv ↦ ?_, fun _ _ _ _ ↦ rfl⟩
  have hmem : (⟨1, by omega⟩ : Fin n) ∈ ({⟨0, by omega⟩} : Finset (Fin n)) :=
    huniv ▸ Finset.mem_univ _
  simp at hmem

/-- On a nonempty `Fin n`, `A` is permutation-reducible iff `A` is block-reducible or `A = 0`. -/
theorem isPermReducible_iff_isBlockReducible_or_eq_zero {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} :
    IsPermReducible A ↔ A.IsBlockReducible ∨ A = 0 := by
  rw [isPermReducible_iff, exists_perm_split_iff_isBlockReducible]
  constructor
  · rintro (h | ⟨_, rfl⟩)
    · exact Or.inl h
    · exact Or.inr rfl
  · rintro (h | rfl)
    · exact Or.inl h
    · have hn0 : n ≠ 0 := NeZero.ne n
      rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (isBlockReducible_zero_of_two_le hn2)

/-- `A : Matrix (Fin n) (Fin n) ℝ` is permutation-irreducible iff it is block-irreducible and
nonzero. -/
theorem isPermIrreducible_iff_isBlockIrreducible_and_ne_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} :
    IsPermIrreducible A ↔ A.IsBlockIrreducible ∧ A ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isPermIrreducible_iff, isBlockIrreducible_iff]; simp
  · have _ : NeZero n := ⟨hn.ne'⟩
    rw [isPermIrreducible_iff, isPermReducible_iff_isBlockReducible_or_eq_zero,
      isBlockIrreducible_iff, not_or]
    have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    exact ⟨fun ⟨_, hnb, hnz⟩ ↦ ⟨⟨hne, hnb⟩, hnz⟩, fun ⟨⟨_, hnb⟩, hnz⟩ ↦ ⟨hn, hnb, hnz⟩⟩

/-- For `2 ≤ n`, permutation-irreducibility and block-irreducibility coincide on
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem isPermIrreducible_iff_isBlockIrreducible_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} :
    IsPermIrreducible A ↔ A.IsBlockIrreducible := by
  rw [isPermIrreducible_iff_isBlockIrreducible_and_ne_zero]
  refine ⟨And.left, fun hbirr ↦ ⟨hbirr, fun h0 ↦ ?_⟩⟩
  exact hbirr.not_isBlockReducible (h0 ▸ isBlockReducible_zero_of_two_le hn)

/-- Every singular permutation-irreducible matrix `A : Matrix (Fin n) (Fin n) ℝ` has order
`2 ≤ n`. -/
theorem IsPermIrreducible.two_le_of_det_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hirr : IsPermIrreducible A) (hdet : A.det = 0) : 2 ≤ n := by
  obtain ⟨_, hne⟩ := isPermIrreducible_iff_isBlockIrreducible_and_ne_zero.mp hirr
  have hn0 : 0 < n := hirr.pos
  by_contra hlt
  have hn1 : n = 1 := by omega
  subst hn1
  rw [det_fin_one] at hdet
  refine hne ?_
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact hdet

/-- Every singular permutation-irreducible M-matrix `A : Matrix (Fin n) (Fin n) ℝ` of order `2 ≤ n`
admits a strictly positive vector `d : Fin n → ℝ` (`∀ i, 0 < d i`) with `A *ᵥ d = 0`. -/
theorem exists_pos_mulVec_eq_zero_of_isPermIrreducible_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hSing : A.IsSingularMMatrix) (hirr : IsPermIrreducible A) :
    ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ A *ᵥ d = 0 :=
  hSing.exists_pos_mulVec_eq_zero_of_isBlockIrreducible
    ((isPermIrreducible_iff_isBlockIrreducible_of_two_le hn).mp hirr)

/-- Column-matrix formulation `A * dᵀ = 0` for a singular permutation-irreducible M-matrix of order
`2 ≤ n`, where `d` is viewed as a `1 × n` row matrix via `Matrix.replicateRow (Fin 1) d`. -/
theorem exists_pos_mul_transpose_of_isPermIrreducible_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hSing : A.IsSingularMMatrix) (hirr : IsPermIrreducible A) :
    ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ A * (replicateRow (Fin 1) d)ᵀ = 0 := by
  obtain ⟨d, hd_pos, hd0⟩ :=
    exists_pos_mulVec_eq_zero_of_isPermIrreducible_of_two_le hn hSing hirr
  refine ⟨d, hd_pos, ?_⟩
  rw [transpose_replicateRow, ← replicateCol_mulVec, hd0, replicateCol_zero]

/-- Every singular permutation-irreducible M-matrix `A : Matrix (Fin n) (Fin n) ℝ` admits a
strictly positive vector `d : Fin n → ℝ` (`∀ i, 0 < d i`) with `A *ᵥ d = 0` (the order bound
`2 ≤ n` holds automatically from singularity and permutation irreducibility). -/
theorem exists_pos_mulVec_eq_zero_of_isPermIrreducible {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hSing : A.IsSingularMMatrix) (hirr : IsPermIrreducible A) :
    ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ A *ᵥ d = 0 :=
  exists_pos_mulVec_eq_zero_of_isPermIrreducible_of_two_le
    (hirr.two_le_of_det_eq_zero hSing.det_eq_zero) hSing hirr

end Papers.arxiv_2502_11016
