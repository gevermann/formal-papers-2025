module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "A Key-Exchange
   Protocol Based on the Action of Circulant Matrices over Congruence-Simple Semirings",
   arXiv:2505.00664v4, https://arxiv.org/abs/2505.00664. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Atoms
public import Mathlib.RingTheory.Congruence.Basic

/-!
# Congruence-Simple Semirings and Matrix Congruences

This module formalizes congruence relations on semirings and matrix semirings using Mathlib's
`RingCon` and `IsSimpleOrder (RingCon R)`, proving that every congruence on
`Matrix (Fin n) (Fin n) R` is induced entrywise by a congruence on `R` and that
`Matrix (Fin n) (Fin n) R` is congruence-simple for `1 ≤ n` whenever `R` is.

## Main declarations

- `Papers.«arxiv-2505.00664».IsCongruenceSimple`: congruence-simplicity
  (`IsSimpleOrder (RingCon R)`).
- `Papers.«arxiv-2505.00664».matrixEntryCongr`: entrywise projection of a matrix congruence.
- `Papers.«arxiv-2505.00664».matrixRingCon_eq_entrywise`: characterization of matrix congruences.
- `Papers.«arxiv-2505.00664».isSimpleOrder_matrix_ringCon`: congruence-simplicity of `Mat_n(R)`.

## Source correspondence

- Definition 8 (`Circulant_key_exchange_revised.tex`, line 176): `IsCongruenceSimple`
  (`IsSimpleOrder (RingCon R)`).
- Lemma 12 (`Circulant_key_exchange_revised.tex`, line 210): `matrixEntryCongr`,
  `matrixRingCon_eq_entrywise`, `isSimpleOrder_matrix_ringCon`.
-/

@[expose] public section

namespace Papers.arxiv_2505_00664

open scoped BigOperators

section MatrixCongruences

/-- A semiring `R` is **congruence-simple** if its congruence lattice `RingCon R` is a simple
order (`⊥ ≠ ⊤` and every congruence equals `⊥` or `⊤`). -/
abbrev IsCongruenceSimple (R : Type*) [Add R] [Mul R] : Prop :=
  IsSimpleOrder (RingCon R)

/-- Elementary `(i, j)` matrix unit with entry `x`. -/
def matUnit {R : Type*} [Zero R] {n : ℕ} (i j : Fin n) (x : R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b ↦ if a = i ∧ b = j then x else 0

private lemma matUnit_mul_matUnit {R : Type*} [NonAssocSemiring R] {n : ℕ}
    (i j k l : Fin n) (x y : R) :
    matUnit i j x * matUnit k l y =
      if j = k then matUnit i l (x * y) else 0 := by
  classical
  ext a b
  rw [Matrix.mul_apply]
  by_cases hjk : j = k
  · subst k
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single j]
    · by_cases hai : a = i
      · subst a
        by_cases hbl : b = l
        · subst b; simp [matUnit]
        · simp [matUnit, hbl]
      · simp [matUnit, hai]
    · intro m _ hm
      simp [matUnit, hm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hjk, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hjm : j = m
    · subst m
      simp [matUnit, hjk]
    · simp only [matUnit, Matrix.of_apply]
      split_ifs with h1 h2
      · exact absurd h1.2.symm hjm
      · simp
      · simp
      · simp

private lemma matUnit_extract {R : Type*} [Semiring R] {n : ℕ}
    (i₀ i j : Fin n) (A : Matrix (Fin n) (Fin n) R) :
    matUnit i₀ i 1 * A * matUnit j i₀ 1 = matUnit i₀ i₀ (A i j) := by
  classical
  ext a b
  rw [Matrix.mul_apply]
  by_cases ha : a = i₀
  · subst a
    by_cases hb : b = i₀
    · subst b
      rw [Finset.sum_eq_single j]
      · rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp [matUnit]
        · intro m _ hm
          simp [matUnit, hm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro k _ hk
        simp [matUnit, hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hright : matUnit i₀ i₀ (A i j) i₀ b = 0 := by simp [matUnit, hb]
      rw [hright]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [matUnit, hb]
  · have hleft : matUnit i₀ i₀ (A i j) a b = 0 := by simp [matUnit, ha]
    rw [hleft]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.mul_apply]
    have h0 : ∑ x : Fin n, matUnit i₀ i (1 : R) a x * A x k = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [matUnit, ha]
    rw [h0, zero_mul]

private lemma matrix_eq_sum_matUnit {R : Type*} [Semiring R] {n : ℕ}
    (i₀ : Fin n) (A : Matrix (Fin n) (Fin n) R) :
    A = ∑ i : Fin n, ∑ j : Fin n,
      matUnit i i₀ 1 * matUnit i₀ i₀ (A i j) * matUnit i₀ j 1 := by
  classical
  have hterm : ∀ i j : Fin n,
      matUnit i i₀ 1 * matUnit i₀ i₀ (A i j) * matUnit i₀ j 1 = matUnit i j (A i j) := by
    intro i j
    have h1 : matUnit i i₀ (1 : R) * matUnit i₀ i₀ (A i j) = matUnit i i₀ (A i j) := by
      rw [matUnit_mul_matUnit]; simp
    rw [h1, matUnit_mul_matUnit]
    simp
  simp_rw [hterm]
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp [matUnit]
    · intro j _ hj; simp [matUnit, Ne.symm hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro i _ hi
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [matUnit, Ne.symm hi]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma ringCon_finset_sum {A : Type*} [Semiring A] (c : RingCon A)
    {ι : Type*} (s : Finset ι) (f g : ι → A) (h : ∀ i ∈ s, c (f i) (g i)) :
    c (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [c.refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact c.add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- The congruence relation `~₀` on `R` induced by a congruence `c` on `Matrix (Fin n) (Fin n) R`
via the `(0, 0)` matrix unit (or `⊤` when `n = 0`). -/
def matrixEntryCongr {R : Type*} [Semiring R] {n : ℕ}
    (c : RingCon (Matrix (Fin n) (Fin n) R)) : RingCon R :=
  if h : 0 < n then
    { r := fun x y ↦ c (matUnit ⟨0, h⟩ ⟨0, h⟩ x) (matUnit ⟨0, h⟩ ⟨0, h⟩ y)
      iseqv :=
        { refl := fun x ↦ c.refl _
          symm := fun hxy ↦ c.symm hxy
          trans := fun hxy hyz ↦ c.trans hxy hyz }
      add' := by
        intro w x y z hwx hyz
        have h1 : matUnit ⟨0, h⟩ ⟨0, h⟩ (w + y) =
            matUnit ⟨0, h⟩ ⟨0, h⟩ w + matUnit ⟨0, h⟩ ⟨0, h⟩ y := by
          ext a b; simp [matUnit]; split_ifs <;> simp
        have h2 : matUnit ⟨0, h⟩ ⟨0, h⟩ (x + z) =
            matUnit ⟨0, h⟩ ⟨0, h⟩ x + matUnit ⟨0, h⟩ ⟨0, h⟩ z := by
          ext a b; simp [matUnit]; split_ifs <;> simp
        rw [h1, h2]
        exact c.add hwx hyz
      mul' := by
        intro w x y z hwx hyz
        have h1 : matUnit ⟨0, h⟩ ⟨0, h⟩ (w * y) =
            matUnit ⟨0, h⟩ ⟨0, h⟩ w * matUnit ⟨0, h⟩ ⟨0, h⟩ y := by
          simp [matUnit_mul_matUnit]
        have h2 : matUnit ⟨0, h⟩ ⟨0, h⟩ (x * z) =
            matUnit ⟨0, h⟩ ⟨0, h⟩ x * matUnit ⟨0, h⟩ ⟨0, h⟩ z := by
          simp [matUnit_mul_matUnit]
        rw [h1, h2]
        exact c.mul hwx hyz }
  else
    ⊤

/-- **Entrywise characterization of matrix congruences**: for any semiring `R` and any congruence
`c` on `Matrix (Fin n) (Fin n) R`, `c A B` holds if and only if `matrixEntryCongr c (A i j) (B i j)`
holds for all entries `(i, j)`. -/
theorem matrixRingCon_eq_entrywise {R : Type*} [Semiring R] {n : ℕ}
    (c : RingCon (Matrix (Fin n) (Fin n) R)) (A B : Matrix (Fin n) (Fin n) R) :
    c A B ↔ ∀ i j : Fin n, matrixEntryCongr c (A i j) (B i j) := by
  by_cases hn : 0 < n
  · have hdef : ∀ x y : R, matrixEntryCongr c x y ↔
        c (matUnit ⟨0, hn⟩ ⟨0, hn⟩ x) (matUnit ⟨0, hn⟩ ⟨0, hn⟩ y) := by
      intro x y
      unfold matrixEntryCongr
      split_ifs
      rfl
    constructor
    · intro hAB i j
      rw [hdef, ← matUnit_extract ⟨0, hn⟩ i j A, ← matUnit_extract ⟨0, hn⟩ i j B]
      exact c.mul (c.mul (c.refl _) hAB) (c.refl _)
    · intro hall
      rw [matrix_eq_sum_matUnit ⟨0, hn⟩ A, matrix_eq_sum_matUnit ⟨0, hn⟩ B]
      refine ringCon_finset_sum c (Finset.univ : Finset (Fin n)) _ _ fun i _ ↦ ?_
      refine ringCon_finset_sum c (Finset.univ : Finset (Fin n)) _ _ fun j _ ↦ ?_
      exact c.mul (c.mul (c.refl _) ((hdef _ _).mp (hall i j))) (c.refl _)
  · have hn0 : n = 0 := by omega
    subst n
    rw [Subsingleton.elim A B]
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ c.refl B⟩

/-- For `1 ≤ n`, if `R` is congruence-simple, then `Matrix (Fin n) (Fin n) R` is also
congruence-simple. -/
theorem isSimpleOrder_matrix_ringCon {R : Type*} [Semiring R] [IsSimpleOrder (RingCon R)]
    {n : ℕ} (hn : 1 ≤ n) :
    IsSimpleOrder (RingCon (Matrix (Fin n) (Fin n) R)) := by
  have h01 : (0 : R) ≠ 1 := by
    intro h01
    have hsub : Subsingleton R := ⟨fun a b ↦ by
      calc
        a = a * 1 := (mul_one a).symm
        _ = a * 0 := by rw [← h01]
        _ = 0 := mul_zero a
        _ = b * 0 := (mul_zero b).symm
        _ = b * 1 := by rw [h01]
        _ = b := mul_one b⟩
    apply (bot_ne_top : (⊥ : RingCon R) ≠ ⊤)
    ext a b
    simp [Subsingleton.elim a b]
  have hnt : Nontrivial (Matrix (Fin n) (Fin n) R) := by
    let i₀ : Fin n := ⟨0, by omega⟩
    refine ⟨⟨matUnit i₀ i₀ 0, matUnit i₀ i₀ 1, fun h ↦ h01 ?_⟩⟩
    have h0 := congrFun (congrFun h i₀) i₀
    simpa [matUnit] using h0
  refine IsSimpleOrder.mk' fun c ↦ ?_
  rcases eq_bot_or_eq_top (matrixEntryCongr c) with hbot | htop
  · right
    ext A B
    rw [matrixRingCon_eq_entrywise, hbot]
    simp [Matrix.ext_iff]
  · left
    ext A B
    rw [matrixRingCon_eq_entrywise, htop]
    simp

end MatrixCongruences

end Papers.arxiv_2505_00664
