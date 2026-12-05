module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A lower bound on
   the number of bent squares", arXiv:2508.14605, https://arxiv.org/abs/2508.14605. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14605.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# 2-Regular Binary Matrices, Signatures, Collision Lemma, and Balanced Partitions

Formalizes the first half of Section 4 of Jan Kristian Haugland, "A lower bound on the number of
bent squares" (`arXiv:2508.14605`):

- The family `M_n` of `2^r × 2^r` binary matrices (`r = n / 2 - 1`) with exactly two `1`s in each
  row and each column (`IsTwoRegularBinary`, `twoRegularFinset`, `twoRegularCount`).
- Vertical and horizontal signatures (`verticalSig`, `horizontalSig`, `sigCount`), the zero-sum
  and nonzero-entry invariants, and the signature count upper bound `(2^r - 1)^(2^r - 1)`.
- Table 1 (`tableOneMatrix`): concrete `8 × 8` witness in `M_8` with verified signatures.
- Lemma `cauchy` (`card_mul_le_card_eq_pairs`, `card_eq_pairs_ge_div`): Cauchy–Schwarz collision
  lower bound on ordered fiber pairs.
- Lemma `signs` (`entryGraph_isRegularOfDegree_two`, `entryGraph_isCycle_even_length`,
  `entryGraph_isBipartite`, `exists_balanced_partition`): bipartite 2-regular graph coloring
  partitioning the non-zero entries into two balanced classes, plus balanced and uniform sign
  assignments (`IsBalancedSigning`, `IsUniformSigning`, `exists_two_balancedSignings`,
  `uniformSignings_distinct_and_not_balanced`).

## Main declarations

- `Papers.arxiv_2508_14605.IsTwoRegularBinary`, `Papers.arxiv_2508_14605.twoRegularFinset`,
  `Papers.arxiv_2508_14605.twoRegularCount`: `M_n` binary matrices and cardinality `m_n`.
- `Papers.arxiv_2508_14605.verticalSig`, `Papers.arxiv_2508_14605.horizontalSig`,
  `Papers.arxiv_2508_14605.sigCount`, `Papers.arxiv_2508_14605.sigCount_le`: signatures and
  upper bound `s_n ≤ (2^r - 1)^(2^r - 1)`.
- `Papers.arxiv_2508_14605.tableOneMatrix`: Table 1 `M_8` witness.
- `Papers.arxiv_2508_14605.card_mul_le_card_eq_pairs`,
  `Papers.arxiv_2508_14605.card_eq_pairs_ge_div`: Lemma `cauchy`.
- `Papers.arxiv_2508_14605.entryGraph`,
  `Papers.arxiv_2508_14605.entryGraph_isRegularOfDegree_two`,
  `Papers.arxiv_2508_14605.entryGraph_isBipartite`,
  `Papers.arxiv_2508_14605.exists_balanced_partition`: Lemma `signs` and balanced/uniform sign
  assignments.

## Source correspondence

- `bent_squares_3.tex`, Section 4 (`L61-98`, Table 1, Lemma
  `cauchy`, Lemma `signs`, and signature upper bound in `L107`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_14605

open Finset
open scoped Matrix

/-! ### 2-Regular Binary Matrices and Signatures (`M_n`, `s_n`) -/

section TwoRegularAndSignatures

/-- A `2^r × 2^r` binary matrix over `ZMod 2` belongs to the family `M_n` (`r = n/2 - 1`) iff
each row and each column contains exactly two nonzero entries (`1 : ZMod 2`). -/
def IsTwoRegularBinary {r : ℕ} (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)) : Prop :=
  (∀ i : Fin (2 ^ r), #{j : Fin (2 ^ r) | A i j = 1} = 2) ∧
    (∀ j : Fin (2 ^ r), #{i : Fin (2 ^ r) | A i j = 1} = 2)

/-- Definitional unfolding of `IsTwoRegularBinary`. -/
lemma isTwoRegularBinary_def {r : ℕ} (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)) :
    IsTwoRegularBinary A =
      ((∀ i : Fin (2 ^ r), #{j : Fin (2 ^ r) | A i j = 1} = 2) ∧
        (∀ j : Fin (2 ^ r), #{i : Fin (2 ^ r) | A i j = 1} = 2)) :=
  (rfl)

/-- Logical characterization of `IsTwoRegularBinary`. -/
@[simp, grind =]
lemma isTwoRegularBinary_iff {r : ℕ} {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} :
    IsTwoRegularBinary A ↔
      (∀ i : Fin (2 ^ r), #{j : Fin (2 ^ r) | A i j = 1} = 2) ∧
        (∀ j : Fin (2 ^ r), #{i : Fin (2 ^ r) | A i j = 1} = 2) :=
  Iff.rfl

/-- Decidability instance for `IsTwoRegularBinary`. -/
instance instDecidablePredIsTwoRegularBinary (r : ℕ) :
    DecidablePred (@IsTwoRegularBinary r) := fun A ↦
  inferInstanceAs (Decidable ((∀ i : Fin (2 ^ r), #{j : Fin (2 ^ r) | A i j = 1} = 2) ∧
    (∀ j : Fin (2 ^ r), #{i : Fin (2 ^ r) | A i j = 1} = 2)))

/-- Transposition preserves `IsTwoRegularBinary`. -/
lemma isTwoRegularBinary_transpose {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A) :
    IsTwoRegularBinary Aᵀ :=
  ⟨hA.2, hA.1⟩

/-- The finite set `M_n` of `2^r × 2^r` 2-regular binary matrices (`r = n/2 - 1`). -/
def twoRegularFinset (r : ℕ) : Finset (Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)) :=
  Finset.univ.filter IsTwoRegularBinary

/-- Membership characterization for `twoRegularFinset r`. -/
@[simp, grind =]
lemma mem_twoRegularFinset_iff {r : ℕ} {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} :
    A ∈ twoRegularFinset r ↔ IsTwoRegularBinary A := by
  simp [twoRegularFinset]

/-- The cardinality `m_n = |M_n|` indexed by `r = n/2 - 1`. -/
def twoRegularCount (r : ℕ) : ℕ :=
  #(twoRegularFinset r)

/-- Definitional unfolding of `twoRegularCount`. -/
lemma twoRegularCount_def (r : ℕ) :
    twoRegularCount r = #(twoRegularFinset r) :=
  (rfl)

/-- For `r = 0`, no `1 × 1` matrix has row sum count `2`, so `twoRegularCount 0 = 0`. -/
lemma twoRegularCount_zero : twoRegularCount 0 = 0 := by
  rw [twoRegularCount_def, twoRegularFinset, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A _ hA
  have h0 := hA.1 0
  have hle : #{j : Fin (2 ^ 0) | A 0 j = 1} ≤ Fintype.card (Fin (2 ^ 0)) :=
    Finset.card_le_univ _
  simp at h0 hle
  omega

/-- Vertical signature of `A`: row `i` is mapped to the XOR sum (over `ZMod 2`) of the binary
lexicographical column indices of the nonzero entries in row `i`. -/
noncomputable def verticalSig {r : ℕ} (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)) :
    Fin (2 ^ r) → (Fin r → ZMod 2) :=
  fun i ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ A i j = 1), (lexIdx r).symm j

/-- Definitional unfolding of `verticalSig`. -/
lemma verticalSig_def {r : ℕ} (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2))
    (i : Fin (2 ^ r)) :
    verticalSig A i = ∑ j ∈ Finset.univ.filter (fun j ↦ A i j = 1), (lexIdx r).symm j :=
  (rfl)

/-- Horizontal signature of `A`: column `j` is mapped to the XOR sum of the row indices of the
nonzero entries in column `j`, i.e., `verticalSig Aᵀ`. -/
noncomputable def horizontalSig {r : ℕ} (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)) :
    Fin (2 ^ r) → (Fin r → ZMod 2) :=
  verticalSig Aᵀ

/-- Definitional unfolding of `horizontalSig` as `verticalSig Aᵀ`. -/
lemma horizontalSig_def {r : ℕ} (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)) :
    horizontalSig A = verticalSig Aᵀ :=
  (rfl)

/-- Explicit entry formula for `horizontalSig`. -/
lemma horizontalSig_apply {r : ℕ} (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2))
    (j : Fin (2 ^ r)) :
    horizontalSig A j = ∑ i ∈ Finset.univ.filter (fun i ↦ A i j = 1), (lexIdx r).symm i :=
  (rfl)

/-- Set of distinct vertical signatures of matrices in `twoRegularFinset r`. -/
noncomputable def verticalSigSet (r : ℕ) :
    Finset (Fin (2 ^ r) → (Fin r → ZMod 2)) :=
  (twoRegularFinset r).image verticalSig

/-- Definitional unfolding of `verticalSigSet`. -/
lemma verticalSigSet_def (r : ℕ) :
    verticalSigSet r = (twoRegularFinset r).image verticalSig :=
  (rfl)

/-- Membership characterization for `verticalSigSet r`. -/
@[simp, grind =]
lemma mem_verticalSigSet_iff {r : ℕ} {s : Fin (2 ^ r) → (Fin r → ZMod 2)} :
    s ∈ verticalSigSet r ↔ ∃ A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2),
      IsTwoRegularBinary A ∧ verticalSig A = s := by
  classical
  simp [verticalSigSet, mem_twoRegularFinset_iff]

/-- Set of distinct horizontal signatures of matrices in `twoRegularFinset r`. -/
noncomputable def horizontalSigSet (r : ℕ) :
    Finset (Fin (2 ^ r) → (Fin r → ZMod 2)) :=
  (twoRegularFinset r).image horizontalSig

/-- Definitional unfolding of `horizontalSigSet`. -/
lemma horizontalSigSet_def (r : ℕ) :
    horizontalSigSet r = (twoRegularFinset r).image horizontalSig :=
  (rfl)

/-- Membership characterization for `horizontalSigSet r`. -/
@[simp, grind =]
lemma mem_horizontalSigSet_iff {r : ℕ} {s : Fin (2 ^ r) → (Fin r → ZMod 2)} :
    s ∈ horizontalSigSet r ↔ ∃ A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2),
      IsTwoRegularBinary A ∧ horizontalSig A = s := by
  classical
  simp [horizontalSigSet, mem_twoRegularFinset_iff]

/-- The number `s_n` of distinct vertical signatures of matrices in `twoRegularFinset r`. -/
noncomputable def sigCount (r : ℕ) : ℕ :=
  #(verticalSigSet r)

/-- Definitional unfolding of `sigCount`. -/
lemma sigCount_def (r : ℕ) : sigCount r = #(verticalSigSet r) :=
  (rfl)

/-- Transposition shows that the sets of horizontal and vertical signatures coincide. -/
lemma horizontalSigSet_eq_verticalSigSet (r : ℕ) :
    horizontalSigSet r = verticalSigSet r := by
  ext s
  simp only [horizontalSigSet, verticalSigSet, Finset.mem_image, mem_twoRegularFinset_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨Aᵀ, isTwoRegularBinary_transpose hA, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    refine ⟨Aᵀ, isTwoRegularBinary_transpose hA, ?_⟩
    simp [horizontalSig]

/-- The number of distinct horizontal signatures equals `sigCount r`. -/
lemma card_horizontalSigSet_eq (r : ℕ) : #(horizontalSigSet r) = sigCount r := by
  rw [horizontalSigSet_eq_verticalSigSet, sigCount_def]

/-- In any 2-regular binary matrix `A`, row `i` has two distinct nonzero column indices `j₁ ≠ j₂`
whose XOR sum is `verticalSig A i`. -/
lemma IsTwoRegularBinary.exists_row_pair {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A)
    (i : Fin (2 ^ r)) :
    ∃ j₁ j₂ : Fin (2 ^ r), j₁ ≠ j₂ ∧ Finset.univ.filter (fun j ↦ A i j = 1) = {j₁, j₂} :=
  Finset.card_eq_two.mp (hA.1 i)

/-- In any 2-regular binary matrix `A`, column `j` has two distinct nonzero row indices
`i₁ ≠ i₂`. -/
lemma IsTwoRegularBinary.exists_col_pair {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A)
    (j : Fin (2 ^ r)) :
    ∃ i₁ i₂ : Fin (2 ^ r), i₁ ≠ i₂ ∧ Finset.univ.filter (fun i ↦ A i j = 1) = {i₁, i₂} :=
  Finset.card_eq_two.mp (hA.2 j)

/-- Every entry of `verticalSig A` is nonzero when `IsTwoRegularBinary A`. -/
lemma IsTwoRegularBinary.verticalSig_ne_zero {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A)
    (i : Fin (2 ^ r)) : verticalSig A i ≠ 0 := by
  obtain ⟨j₁, j₂, hne, hpair⟩ := hA.exists_row_pair i
  rw [verticalSig_def, hpair, Finset.sum_pair hne]
  intro hsum
  have h1 : (lexIdx r).symm j₁ = (lexIdx r).symm j₂ := by
    ext k
    have hk := congrFun hsum k
    simp only [Pi.add_apply, Pi.zero_apply] at hk
    have hk2 := congrArg (· + (lexIdx r).symm j₂ k) hk
    simpa [add_assoc, CharTwo.add_self_eq_zero] using hk2
  exact hne ((lexIdx r).symm.injective h1)

/-- The XOR sum of all entries of `verticalSig A` vanishes when `IsTwoRegularBinary A`. -/
lemma IsTwoRegularBinary.sum_verticalSig_eq_zero {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A) :
    ∑ i : Fin (2 ^ r), verticalSig A i = 0 := by
  classical
  have hdouble : (∑ i : Fin (2 ^ r), verticalSig A i) =
      ∑ j : Fin (2 ^ r), (#(Finset.univ.filter fun i ↦ A i j = 1) : ℕ) • (lexIdx r).symm j := by
    calc
      ∑ i : Fin (2 ^ r), verticalSig A i
          = ∑ i : Fin (2 ^ r), ∑ j : Fin (2 ^ r),
              (if A i j = 1 then (lexIdx r).symm j else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [verticalSig_def, Finset.sum_filter]
      _ = ∑ j : Fin (2 ^ r), ∑ i : Fin (2 ^ r),
            (if A i j = 1 then (lexIdx r).symm j else 0) := Finset.sum_comm
      _ = ∑ j : Fin (2 ^ r),
            (#(Finset.univ.filter fun i ↦ A i j = 1) : ℕ) • (lexIdx r).symm j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const]
  rw [hdouble]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hA.2 j, two_smul]
  ext k
  simp [CharTwo.add_self_eq_zero]

/-- Upper bound `s_n ≤ (2^r - 1)^(2^r - 1)` on the number of distinct vertical signatures. -/
theorem sigCount_le (r : ℕ) : sigCount r ≤ (2 ^ r - 1) ^ (2 ^ r - 1) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hemp : verticalSigSet 0 = ∅ := by
      rw [verticalSigSet, Finset.image_eq_empty]
      have h0 := twoRegularCount_zero
      rwa [twoRegularCount_def, Finset.card_eq_zero] at h0
    rw [sigCount_def, hemp, Finset.card_empty]
    exact Nat.zero_le _
  · let N := 2 ^ r
    have hN : 2 ≤ N := Nat.le_self_pow hr.ne' 2
    let lastIdx : Fin N := ⟨N - 1, by omega⟩
    let S : Finset (Fin N → (Fin r → ZMod 2)) :=
      Finset.univ.filter fun s ↦ (∀ i, s i ≠ 0) ∧ ∑ i : Fin N, s i = 0
    have hsub : verticalSigSet r ⊆ S := by
      intro s hs
      simp only [verticalSigSet, Finset.mem_image, mem_twoRegularFinset_iff] at hs
      rcases hs with ⟨A, hA, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hA.verticalSig_ne_zero, hA.sum_verticalSig_eq_zero⟩
    let φ : S → (Fin (N - 1) → {v : Fin r → ZMod 2 // v ≠ 0}) :=
      fun s k ↦ ⟨s.1 ⟨k.val, by omega⟩, (Finset.mem_filter.mp s.2).2.1 _⟩
    have hφ : Function.Injective φ := by
      intro s₁ s₂ hEq
      apply Subtype.ext
      funext i
      by_cases hi : i.val < N - 1
      · have hk := congrFun hEq ⟨i.val, hi⟩
        exact congrArg Subtype.val hk
      · have hlast : i = lastIdx := by
          apply Fin.ext
          have hilt := i.isLt
          dsimp [lastIdx]
          omega
        subst hlast
        have hs₁ := (Finset.mem_filter.mp s₁.2).2.2
        have hs₂ := (Finset.mem_filter.mp s₂.2).2.2
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastIdx)] at hs₁ hs₂
        have hsum : ∑ j ∈ Finset.univ.erase lastIdx, s₁.1 j =
            ∑ j ∈ Finset.univ.erase lastIdx, s₂.1 j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ lastIdx := (Finset.mem_erase.mp hj).1
          have hjlt : j.val < N - 1 := by
            have := Fin.val_ne_of_ne hne
            have hjlt' := j.isLt
            dsimp [lastIdx] at this
            omega
          exact congrArg Subtype.val (congrFun hEq ⟨j.val, hjlt⟩)
        rw [hsum] at hs₁
        exact add_right_cancel (hs₁.trans hs₂.symm)
    have hcard_nz : Fintype.card {v : Fin r → ZMod 2 // v ≠ 0} = 2 ^ r - 1 := by
      have hsum := Fintype.card_subtype_compl (fun v : Fin r → ZMod 2 ↦ v = 0)
      have heq : Fintype.card {v : Fin r → ZMod 2 // v = 0} = 1 :=
        Fintype.card_unique
      simp only [ne_eq, hsum, Fintype.card_fun, ZMod.card, Fintype.card_fin, heq]
    have hcard_le : #S ≤ (2 ^ r - 1) ^ (2 ^ r - 1) := by
      calc
        #S = Fintype.card S := (Fintype.card_coe S).symm
        _ ≤ Fintype.card (Fin (N - 1) → {v : Fin r → ZMod 2 // v ≠ 0}) :=
            Fintype.card_le_of_injective φ hφ
        _ = (2 ^ r - 1) ^ (2 ^ r - 1) := by
            rw [Fintype.card_fun, Fintype.card_fin, hcard_nz]
    exact (Finset.card_le_card hsub).trans hcard_le

end TwoRegularAndSignatures

/-! ### Table 1 Concrete `M_8` Witness -/

section TableOneWitness

/-- The `8 × 8` binary matrix from Table 1 of `arXiv:2508.14605` (Section 4). -/
def tableOneMatrix : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 1 | 0, 5 | 1, 2 | 1, 6 | 2, 0 | 2, 3 | 3, 3 | 3, 6
    | 4, 0 | 4, 4 | 5, 1 | 5, 7 | 6, 2 | 6, 5 | 7, 4 | 7, 7 => 1
    | _, _ => 0

/-- Table 1 matrix belongs to `M_8` (`IsTwoRegularBinary tableOneMatrix`). -/
theorem tableOneMatrix_isTwoRegularBinary : IsTwoRegularBinary tableOneMatrix := by
  decide

private lemma lexIdx_succ_val {r : ℕ} (x : Fin (r + 1) → ZMod 2) :
    (lexIdx (r + 1) x).val =
      (lexIdx r (Fin.tail x)).val + 2 ^ r * (if x 0 = 1 then 1 else 0) := by
  rw [lexIdx_succ_apply, finCongr_apply, Fin.val_cast]
  change (lexIdx r (Fin.tail x)).val + 2 ^ r * (finTwoEquiv.symm (x 0 == 1)).val = _
  have hz : x 0 = 0 ∨ x 0 = 1 := by
    generalize x 0 = z
    fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hz with h0 | h1
  · have hfin0 : (finTwoEquiv.symm ((0 : ZMod 2) == 1)).val = 0 := by decide
    rw [h0, hfin0]
    simp [show (0 : ZMod 2) ≠ 1 by decide]
  · have hfin1 : (finTwoEquiv.symm ((1 : ZMod 2) == 1)).val = 1 := by decide
    rw [h1, hfin1]
    simp [mul_comm]

private lemma lexIdx_three_vec (a b c : ZMod 2) :
    (lexIdx 3 ![a, b, c]).val =
      4 * (if a = 1 then 1 else 0) + 2 * (if b = 1 then 1 else 0) +
        (if c = 1 then 1 else 0) := by
  rw [lexIdx_succ_val, show Fin.tail ![a, b, c] = ![b, c] from rfl,
    lexIdx_succ_val, show Fin.tail ![b, c] = ![c] from rfl,
    lexIdx_succ_val]
  have h0 : (lexIdx 0 (Fin.tail ![c])).val = 0 := by
    have := (lexIdx 0 (Fin.tail ![c])).isLt
    omega
  simp only [Matrix.cons_val_zero, h0, zero_add, pow_zero, one_mul, pow_one]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma lexIdx_three_symm_eq (k : Fin 8) (a b c : ZMod 2)
    (hk : k.val = 4 * (if a = 1 then 1 else 0) + 2 * (if b = 1 then 1 else 0) +
      (if c = 1 then 1 else 0)) :
    (lexIdx 3).symm k = ![a, b, c] := by
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (hk.trans (lexIdx_three_vec a b c).symm)

/-- Verified vertical and horizontal signatures of all eight rows and columns of `tableOneMatrix`
(Table 1). -/
theorem tableOneMatrix_sigs :
    verticalSig tableOneMatrix 0 = ![1, 0, 0] ∧
      verticalSig tableOneMatrix 1 = ![1, 0, 0] ∧
      verticalSig tableOneMatrix 2 = ![0, 1, 1] ∧
      verticalSig tableOneMatrix 3 = ![1, 0, 1] ∧
      verticalSig tableOneMatrix 4 = ![1, 0, 0] ∧
      verticalSig tableOneMatrix 5 = ![1, 1, 0] ∧
      verticalSig tableOneMatrix 6 = ![1, 1, 1] ∧
      verticalSig tableOneMatrix 7 = ![0, 1, 1] ∧
      horizontalSig tableOneMatrix 0 = ![1, 1, 0] ∧
      horizontalSig tableOneMatrix 1 = ![1, 0, 1] ∧
      horizontalSig tableOneMatrix 2 = ![1, 1, 1] ∧
      horizontalSig tableOneMatrix 3 = ![0, 0, 1] ∧
      horizontalSig tableOneMatrix 4 = ![0, 1, 1] ∧
      horizontalSig tableOneMatrix 5 = ![1, 1, 0] ∧
      horizontalSig tableOneMatrix 6 = ![0, 1, 0] ∧
      horizontalSig tableOneMatrix 7 = ![0, 1, 0] := by
  have h0 : (lexIdx 3).symm 0 = ![0, 0, 0] := lexIdx_three_symm_eq 0 0 0 0 (by decide)
  have h1 : (lexIdx 3).symm 1 = ![0, 0, 1] := lexIdx_three_symm_eq 1 0 0 1 (by decide)
  have h2 : (lexIdx 3).symm 2 = ![0, 1, 0] := lexIdx_three_symm_eq 2 0 1 0 (by decide)
  have h3 : (lexIdx 3).symm 3 = ![0, 1, 1] := lexIdx_three_symm_eq 3 0 1 1 (by decide)
  have h4 : (lexIdx 3).symm 4 = ![1, 0, 0] := lexIdx_three_symm_eq 4 1 0 0 (by decide)
  have h5 : (lexIdx 3).symm 5 = ![1, 0, 1] := lexIdx_three_symm_eq 5 1 0 1 (by decide)
  have h6 : (lexIdx 3).symm 6 = ![1, 1, 0] := lexIdx_three_symm_eq 6 1 1 0 (by decide)
  have h7 : (lexIdx 3).symm 7 = ![1, 1, 1] := lexIdx_three_symm_eq 7 1 1 1 (by decide)
  have hr0 : Finset.univ.filter (fun j ↦ tableOneMatrix 0 j = 1) = {1, 5} := by decide
  have hr1 : Finset.univ.filter (fun j ↦ tableOneMatrix 1 j = 1) = {2, 6} := by decide
  have hr2 : Finset.univ.filter (fun j ↦ tableOneMatrix 2 j = 1) = {0, 3} := by decide
  have hr3 : Finset.univ.filter (fun j ↦ tableOneMatrix 3 j = 1) = {3, 6} := by decide
  have hr4 : Finset.univ.filter (fun j ↦ tableOneMatrix 4 j = 1) = {0, 4} := by decide
  have hr5 : Finset.univ.filter (fun j ↦ tableOneMatrix 5 j = 1) = {1, 7} := by decide
  have hr6 : Finset.univ.filter (fun j ↦ tableOneMatrix 6 j = 1) = {2, 5} := by decide
  have hr7 : Finset.univ.filter (fun j ↦ tableOneMatrix 7 j = 1) = {4, 7} := by decide
  have hc0 : Finset.univ.filter (fun i ↦ tableOneMatrix i 0 = 1) = {2, 4} := by decide
  have hc1 : Finset.univ.filter (fun i ↦ tableOneMatrix i 1 = 1) = {0, 5} := by decide
  have hc2 : Finset.univ.filter (fun i ↦ tableOneMatrix i 2 = 1) = {1, 6} := by decide
  have hc3 : Finset.univ.filter (fun i ↦ tableOneMatrix i 3 = 1) = {2, 3} := by decide
  have hc4 : Finset.univ.filter (fun i ↦ tableOneMatrix i 4 = 1) = {4, 7} := by decide
  have hc5 : Finset.univ.filter (fun i ↦ tableOneMatrix i 5 = 1) = {0, 6} := by decide
  have hc6 : Finset.univ.filter (fun i ↦ tableOneMatrix i 6 = 1) = {1, 3} := by decide
  have hc7 : Finset.univ.filter (fun i ↦ tableOneMatrix i 7 = 1) = {5, 7} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [verticalSig_def, hr0, Finset.sum_pair (by decide), h1, h5]; decide
  · rw [verticalSig_def, hr1, Finset.sum_pair (by decide), h2, h6]; decide
  · rw [verticalSig_def, hr2, Finset.sum_pair (by decide), h0, h3]; decide
  · rw [verticalSig_def, hr3, Finset.sum_pair (by decide), h3, h6]; decide
  · rw [verticalSig_def, hr4, Finset.sum_pair (by decide), h0, h4]; decide
  · rw [verticalSig_def, hr5, Finset.sum_pair (by decide), h1, h7]; decide
  · rw [verticalSig_def, hr6, Finset.sum_pair (by decide), h2, h5]; decide
  · rw [verticalSig_def, hr7, Finset.sum_pair (by decide), h4, h7]; decide
  · rw [horizontalSig_apply, hc0, Finset.sum_pair (by decide), h2, h4]; decide
  · rw [horizontalSig_apply, hc1, Finset.sum_pair (by decide), h0, h5]; decide
  · rw [horizontalSig_apply, hc2, Finset.sum_pair (by decide), h1, h6]; decide
  · rw [horizontalSig_apply, hc3, Finset.sum_pair (by decide), h2, h3]; decide
  · rw [horizontalSig_apply, hc4, Finset.sum_pair (by decide), h4, h7]; decide
  · rw [horizontalSig_apply, hc5, Finset.sum_pair (by decide), h0, h6]; decide
  · rw [horizontalSig_apply, hc6, Finset.sum_pair (by decide), h1, h3]; decide
  · rw [horizontalSig_apply, hc7, Finset.sum_pair (by decide), h5, h7]; decide

end TableOneWitness

/-! ### Lemma `cauchy`: Fiber Collision Lower Bound -/

section CauchyCollision

/-- **Lemma `cauchy`** (multiplicative form): for finite types `X, Y` and `F : X → Y`,
`|X|^2 ≤ |Y| * |{(x₁, x₂) ∈ X × X | F x₁ = F x₂}|`. -/
theorem card_mul_le_card_eq_pairs {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (F : X → Y) :
    (Fintype.card X) ^ 2 ≤
      Fintype.card Y * #(Finset.univ.filter fun p : X × X ↦ F p.1 = F p.2) := by
  let fib (y : Y) : ℕ := #(Finset.univ.filter fun x : X ↦ F x = y)
  have hsum : ∑ y : Y, fib y = Fintype.card X := by
    rw [← Finset.card_univ (α := X),
      Finset.card_eq_sum_card_fiberwise (f := F) (t := (Finset.univ : Finset Y))
        fun x _ ↦ Finset.mem_univ (F x)]
  have hpairs : #(Finset.univ.filter fun p : X × X ↦ F p.1 = F p.2) =
      ∑ y : Y, (fib y) ^ 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun p : X × X ↦ F p.1)
      (s := Finset.univ.filter fun p : X × X ↦ F p.1 = F p.2)
      (t := (Finset.univ : Finset Y)) (fun p _ ↦ Finset.mem_univ (F p.1))
    rw [hfib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [sq, ← Finset.card_product]
    congr 1
    ext ⟨x₁, x₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁.symm.trans h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁.trans h₂.symm, h₁⟩⟩
  have hcs : ((Fintype.card X : ℝ)) ^ 2 ≤
      ((∑ y : Y, (fib y : ℝ) ^ 2) * (Fintype.card Y : ℝ)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y)
      (fun y ↦ (fib y : ℝ)) (fun _ ↦ (1 : ℝ))
    have hleft : (∑ y : Y, (fib y : ℝ) * 1) = (Fintype.card X : ℝ) := by
      simp only [mul_one, ← Nat.cast_sum, hsum]
    have hright : (∑ _ : Y, (1 : ℝ) ^ 2) = (Fintype.card Y : ℝ) := by
      simp
    simpa only [hleft, hright] using h
  rw [hpairs]
  have hnat : (Fintype.card X) ^ 2 ≤ (∑ y : Y, (fib y) ^ 2) * Fintype.card Y := by
    exact_mod_cast hcs
  simpa only [mul_comm] using hnat

/-- **Lemma `cauchy`** (division form): if `0 < |Y|`, there are at least `|X|^2 / |Y|` ordered
pairs `(x₁, x₂) ∈ X × X` with `F x₁ = F x₂`. -/
theorem card_eq_pairs_ge_div {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (F : X → Y) (hY : 0 < Fintype.card Y) :
    ((Fintype.card X : ℝ) ^ 2) / (Fintype.card Y : ℝ) ≤
      (#(Finset.univ.filter fun p : X × X ↦ F p.1 = F p.2) : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr hY
  rw [div_le_iff₀ hpos, mul_comm]
  exact_mod_cast card_mul_le_card_eq_pairs F

end CauchyCollision

/-! ### Lemma `signs`: 2-Regular Bipartite Entry Graph and Balanced Partitions -/

section SignsLemma

/-- The simple graph on the nonzero entries of a binary matrix `A`, joining distinct entries
that lie in the same row or the same column. -/
def entryGraph {r : ℕ} (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)) :
    SimpleGraph {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1} where
  Adj u v := u ≠ v ∧ (u.1.1 = v.1.1 ∨ u.1.2 = v.1.2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability instance for the adjacency relation of `entryGraph A`. -/
instance instDecidableRelEntryGraphAdj {r : ℕ}
    (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)) :
    DecidableRel (entryGraph A).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (u.1.1 = v.1.1 ∨ u.1.2 = v.1.2)))

private lemma entryGraph_adj_xor {r : ℕ} {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)}
    {u v : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1}}
    (h : (entryGraph A).Adj u v) :
    u.1.1 = v.1.1 ↔ u.1.2 ≠ v.1.2 := by
  refine ⟨fun hr hc ↦ h.1 (Subtype.ext (Prod.ext hr hc)), fun hnc ↦ ?_⟩
  rcases h.2 with hr | hc
  · exact hr
  · exact absurd hc hnc

private lemma entryGraph_adj_row_unique {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A)
    {x y z : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1}}
    (h₁ : (entryGraph A).Adj x y) (h₂ : (entryGraph A).Adj y z)
    (hr₁ : x.1.1 = y.1.1) (hr₂ : y.1.1 = z.1.1) : x = z := by
  obtain ⟨j₁, j₂, _, hpair⟩ := hA.exists_row_pair y.1.1
  have hxy : x.1.2 ≠ y.1.2 := (entryGraph_adj_xor h₁).mp hr₁
  have hyz : y.1.2 ≠ z.1.2 := (entryGraph_adj_xor h₂).mp hr₂
  have hxmem : x.1.2 ∈ ({j₁, j₂} : Finset (Fin (2 ^ r))) := by
    rw [← hpair, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hr₁ ▸ x.2⟩
  have hymem : y.1.2 ∈ ({j₁, j₂} : Finset (Fin (2 ^ r))) := by
    rw [← hpair, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, y.2⟩
  have hzmem : z.1.2 ∈ ({j₁, j₂} : Finset (Fin (2 ^ r))) := by
    rw [← hpair, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hr₂ ▸ z.2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem hymem hzmem
  have hcol : x.1.2 = z.1.2 := by
    rcases hymem with hy1 | hy2
    · rcases hxmem with hx1 | hx2 <;> rcases hzmem with hz1 | hz2
      · exact absurd (hx1.trans hy1.symm) hxy
      · exact absurd (hx1.trans hy1.symm) hxy
      · exact absurd (hy1.trans hz1.symm) hyz
      · exact hx2.trans hz2.symm
    · rcases hxmem with hx1 | hx2 <;> rcases hzmem with hz1 | hz2
      · exact hx1.trans hz1.symm
      · exact absurd (hy2.trans hz2.symm) hyz
      · exact absurd (hx2.trans hy2.symm) hxy
      · exact absurd (hx2.trans hy2.symm) hxy
  exact Subtype.ext (Prod.ext (hr₁.trans hr₂) hcol)

private lemma entryGraph_adj_col_unique {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A)
    {x y z : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1}}
    (h₁ : (entryGraph A).Adj x y) (h₂ : (entryGraph A).Adj y z)
    (hc₁ : x.1.1 ≠ y.1.1) (hc₂ : y.1.1 ≠ z.1.1) : x = z := by
  have hc₁' : x.1.2 = y.1.2 := by
    rcases h₁.2 with hr | hc
    · exact absurd hr hc₁
    · exact hc
  have hc₂' : y.1.2 = z.1.2 := by
    rcases h₂.2 with hr | hc
    · exact absurd hr hc₂
    · exact hc
  obtain ⟨i₁, i₂, _, hpair⟩ := hA.exists_col_pair y.1.2
  have hxmem : x.1.1 ∈ ({i₁, i₂} : Finset (Fin (2 ^ r))) := by
    rw [← hpair, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hc₁' ▸ x.2⟩
  have hymem : y.1.1 ∈ ({i₁, i₂} : Finset (Fin (2 ^ r))) := by
    rw [← hpair, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, y.2⟩
  have hzmem : z.1.1 ∈ ({i₁, i₂} : Finset (Fin (2 ^ r))) := by
    rw [← hpair, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hc₂' ▸ z.2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem hymem hzmem
  have hrow : x.1.1 = z.1.1 := by
    rcases hymem with hy1 | hy2
    · rcases hxmem with hx1 | hx2 <;> rcases hzmem with hz1 | hz2
      · exact absurd (hx1.trans hy1.symm) hc₁
      · exact absurd (hx1.trans hy1.symm) hc₁
      · exact absurd (hy1.trans hz1.symm) hc₂
      · exact hx2.trans hz2.symm
    · rcases hxmem with hx1 | hx2 <;> rcases hzmem with hz1 | hz2
      · exact hx1.trans hz1.symm
      · exact absurd (hy2.trans hz2.symm) hc₂
      · exact absurd (hx2.trans hy2.symm) hc₁
      · exact absurd (hx2.trans hy2.symm) hc₁
  exact Subtype.ext (Prod.ext hrow (hc₁'.trans hc₂'))

private lemma entryGraph_adj_alternate {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A)
    {x y z : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1}}
    (h₁ : (entryGraph A).Adj x y) (h₂ : (entryGraph A).Adj y z) (hne : x ≠ z) :
    decide (x.1.1 = y.1.1) = !decide (y.1.1 = z.1.1) := by
  by_cases hr₁ : x.1.1 = y.1.1 <;> by_cases hr₂ : y.1.1 = z.1.1
  · exact absurd (entryGraph_adj_row_unique hA h₁ h₂ hr₁ hr₂) hne
  · rw [decide_eq_true hr₁, decide_eq_false hr₂]; rfl
  · rw [decide_eq_false hr₁, decide_eq_true hr₂]; rfl
  · exact absurd (entryGraph_adj_col_unique hA h₁ h₂ hr₁ hr₂) hne

/-- The entry graph of any `A ∈ M_n` is `2`-regular. -/
theorem entryGraph_isRegularOfDegree_two {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A) :
    (entryGraph A).IsRegularOfDegree 2 := by
  intro u
  obtain ⟨j₁, j₂, hjne, hrpair⟩ := hA.exists_row_pair u.1.1
  obtain ⟨i₁, i₂, hine, hcpair⟩ := hA.exists_col_pair u.1.2
  have hu_row : u.1.2 = j₁ ∨ u.1.2 = j₂ := by
    have hmem : u.1.2 ∈ ({j₁, j₂} : Finset (Fin (2 ^ r))) := by
      rw [← hrpair, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, u.2⟩
    simpa using hmem
  have hu_col : u.1.1 = i₁ ∨ u.1.1 = i₂ := by
    have hmem : u.1.1 ∈ ({i₁, i₂} : Finset (Fin (2 ^ r))) := by
      rw [← hcpair, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, u.2⟩
    simpa using hmem
  let j' : Fin (2 ^ r) := if u.1.2 = j₁ then j₂ else j₁
  have hj'mem : A u.1.1 j' = 1 := by
    have hmem : j' ∈ Finset.univ.filter (fun j ↦ A u.1.1 j = 1) := by
      rw [hrpair]
      dsimp [j']
      split_ifs <;> simp
    exact (Finset.mem_filter.mp hmem).2
  have hj'ne : j' ≠ u.1.2 := by
    dsimp [j']
    split_ifs with h
    · rw [h]; exact hjne.symm
    · rcases hu_row with h1 | h2
      · exact absurd h1 h
      · rw [h2]; exact hjne
  let i' : Fin (2 ^ r) := if u.1.1 = i₁ then i₂ else i₁
  have hi'mem : A i' u.1.2 = 1 := by
    have hmem : i' ∈ Finset.univ.filter (fun i ↦ A i u.1.2 = 1) := by
      rw [hcpair]
      dsimp [i']
      split_ifs <;> simp
    exact (Finset.mem_filter.mp hmem).2
  have hi'ne : i' ≠ u.1.1 := by
    dsimp [i']
    split_ifs with h
    · rw [h]; exact hine.symm
    · rcases hu_col with h1 | h2
      · exact absurd h1 h
      · rw [h2]; exact hine
  let uH : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1} := ⟨(u.1.1, j'), hj'mem⟩
  let uV : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1} := ⟨(i', u.1.2), hi'mem⟩
  have hHV : uH ≠ uV := fun h ↦ hi'ne (congrArg (fun x ↦ x.1.1) h.symm)
  have hnbr : (entryGraph A).neighborFinset u = {uH, uV} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      rcases hadj.2 with hr | hc
      · left
        apply Subtype.ext
        refine Prod.ext hr.symm ?_
        have hmem : v.1.2 ∈ ({j₁, j₂} : Finset (Fin (2 ^ r))) := by
          rw [← hrpair, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hr ▸ v.2⟩
        have hvne : v.1.2 ≠ u.1.2 := (entryGraph_adj_xor hadj).mp hr |>.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        dsimp [uH, j']
        split_ifs with h1 <;> rcases hmem with hv1 | hv2
        · exact absurd (hv1.trans h1.symm) hvne
        · exact hv2
        · exact hv1
        · rcases hu_row with hu1 | hu2
          · exact absurd hu1 h1
          · exact absurd (hv2.trans hu2.symm) hvne
      · right
        apply Subtype.ext
        refine Prod.ext ?_ hc.symm
        have hmem : v.1.1 ∈ ({i₁, i₂} : Finset (Fin (2 ^ r))) := by
          rw [← hcpair, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hc ▸ v.2⟩
        have hvne : v.1.1 ≠ u.1.1 :=
          fun hrow ↦ hadj.1 (Subtype.ext (Prod.ext hrow.symm hc))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        dsimp [uV, i']
        split_ifs with h1 <;> rcases hmem with hv1 | hv2
        · exact absurd (hv1.trans h1.symm) hvne
        · exact hv2
        · exact hv1
        · rcases hu_col with hu1 | hu2
          · exact absurd hu1 h1
          · exact absurd (hv2.trans hu2.symm) hvne
    · rintro (rfl | rfl)
      · exact ⟨fun hEq ↦ hj'ne (congrArg (fun x ↦ x.1.2) hEq.symm), Or.inl rfl⟩
      · exact ⟨fun hEq ↦ hi'ne (congrArg (fun x ↦ x.1.1) hEq.symm), Or.inr rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hHV]

private def firstHorizB {r : ℕ} {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} :
    ∀ {a b : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1}},
      (entryGraph A).Walk a b → Bool
  | _, _, .nil => false
  | u, _, .cons (v := v) _ _ => decide (u.1.1 = v.1.1)

private def lastHorizB {r : ℕ} {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} :
    ∀ {a b : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1}},
      (entryGraph A).Walk a b → Bool
  | _, _, .nil => false
  | u, v, .cons _ .nil => decide (u.1.1 = v.1.1)
  | _, _, .cons _ (.cons h₂ t) => lastHorizB (.cons h₂ t)

private lemma walk_trail_parity {r : ℕ} {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)}
    (hA : IsTwoRegularBinary A) :
    ∀ {a b : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1}}
      (p : (entryGraph A).Walk a b),
      p.IsTrail → 0 < p.length →
        (firstHorizB p == lastHorizB p) = decide (Odd p.length)
  | _, _, .nil, _, hlen => by simp at hlen
  | a, b, .cons h₁ .nil, _, _ => by
    simp [firstHorizB, lastHorizB]
  | a, d, .cons (v := b) h₁ (.cons (v := c) h₂ t), htr, _ => by
    have hqtr : (SimpleGraph.Walk.cons h₂ t).IsTrail := htr.of_cons
    have hnodup := htr.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    have hnot : s(a, b) ∉ (SimpleGraph.Walk.cons h₂ t).edges := hnodup.1
    have hac : a ≠ c := by
      intro hEq
      apply hnot
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
      left
      subst hEq
      exact Sym2.eq_swap
    have halt := entryGraph_adj_alternate hA h₁ h₂ hac
    have ih := walk_trail_parity hA (.cons h₂ t) hqtr (Nat.succ_pos _)
    have hfirst : firstHorizB (.cons h₁ (.cons h₂ t)) = !firstHorizB (.cons h₂ t) := halt
    have hlast : lastHorizB (.cons h₁ (.cons h₂ t)) = lastHorizB (.cons h₂ t) := rfl
    have hlen : (.cons h₁ (.cons h₂ t) : (entryGraph A).Walk a d).length =
        (SimpleGraph.Walk.cons h₂ t).length + 1 := rfl
    rw [hfirst, hlast, hlen]
    simp only [Nat.odd_add_one, decide_not, ← ih]
    cases firstHorizB (.cons h₂ t) <;> cases lastHorizB (.cons h₂ t) <;> rfl

private lemma walk_last_edge {r : ℕ} {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} :
    ∀ {a b : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1}}
      (p : (entryGraph A).Walk a b),
      0 < p.length → ∃ w : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1},
        (entryGraph A).Adj w b ∧
        s(w, b) ∈ p.edges ∧ lastHorizB p = decide (w.1.1 = b.1.1)
  | _, _, .nil, hlen => by simp at hlen
  | a, b, .cons h .nil, _ => ⟨a, h, by simp, by simp [lastHorizB]⟩
  | a, d, .cons (v := b) _ (.cons h₂ t), _ => by
    obtain ⟨w, hlast, hwmem, hwbool⟩ := walk_last_edge (.cons h₂ t) (Nat.succ_pos _)
    refine ⟨w, hlast, ?_, ?_⟩
    · rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
      exact Or.inr hwmem
    · change lastHorizB (.cons h₂ t) = decide (w.1.1 = d.1.1)
      exact hwbool

/-- Every simple cycle in `entryGraph A` has even length. -/
theorem entryGraph_isCycle_even_length {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A)
    {u : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1}}
    (c : (entryGraph A).Walk u u) (hc : c.IsCycle) : Even c.length := by
  have htr : c.IsTrail := hc.isTrail
  have hne : c ≠ .nil := hc.ne_nil
  have hcpos : 0 < c.length := by
    cases c with
    | nil => exact absurd rfl hne
    | cons _ _ => exact Nat.succ_pos _
  have hpar := walk_trail_parity hA c htr hcpos
  cases c with
  | nil => exact absurd rfl hne
  | @cons _ v _ h₁ q =>
    have hnodup := htr.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    have hnot : s(u, v) ∉ q.edges := hnodup.1
    have hqpos : 0 < q.length := by
      cases q with
      | nil => exact absurd rfl h₁.ne
      | cons _ _ => exact Nat.succ_pos _
    obtain ⟨w, hlast, hwmem, hwbool⟩ := walk_last_edge q hqpos
    have hwv : w ≠ v := by
      intro hEq
      apply hnot
      subst hEq
      rwa [Sym2.eq_swap]
    have halt := entryGraph_adj_alternate hA hlast h₁ hwv
    have hfl : lastHorizB (.cons h₁ q) = !(firstHorizB (.cons h₁ q)) := by
      have hql : lastHorizB (.cons h₁ q) = lastHorizB q := by
        cases q with
        | nil => exact absurd rfl h₁.ne
        | cons _ _ => rfl
      rw [hql, hwbool, halt]
      rfl
    rw [hfl] at hpar
    have hodd : decide (Odd (SimpleGraph.Walk.cons h₁ q).length) = false := by
      rw [← hpar]
      cases firstHorizB (.cons h₁ q) <;> rfl
    rw [decide_eq_false_iff_not, Nat.not_odd_iff_even] at hodd
    exact hodd

/-- The entry graph of any `A ∈ M_n` is bipartite. -/
theorem entryGraph_isBipartite {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A) :
    (entryGraph A).IsBipartite := by
  rw [SimpleGraph.isBipartite_iff_not_exists_odd_isCycle]
  rintro ⟨u, c, hc, hodd⟩
  exact (Nat.not_even_iff_odd.mpr hodd) (entryGraph_isCycle_even_length hA c hc)

/-- **Lemma `signs`**: for every `A ∈ M_n`, the nonzero entries of `A` admit a partition into two
subsets `S₁, S₂` such that every row and every column contains exactly one entry from `S₁` and
exactly one entry from `S₂`. -/
theorem exists_balanced_partition {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A) :
    ∃ (S₁ S₂ : Finset (Fin (2 ^ r) × Fin (2 ^ r))),
      Disjoint S₁ S₂ ∧
      S₁ ∪ S₂ = Finset.univ.filter (fun p ↦ A p.1 p.2 = 1) ∧
      (∀ i : Fin (2 ^ r), #{j : Fin (2 ^ r) | (i, j) ∈ S₁} = 1) ∧
      (∀ i : Fin (2 ^ r), #{j : Fin (2 ^ r) | (i, j) ∈ S₂} = 1) ∧
      (∀ j : Fin (2 ^ r), #{i : Fin (2 ^ r) | (i, j) ∈ S₁} = 1) ∧
      (∀ j : Fin (2 ^ r), #{i : Fin (2 ^ r) | (i, j) ∈ S₂} = 1) := by
  classical
  obtain ⟨s, t, hst⟩ :=
    SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp (entryGraph_isBipartite hA)
  let S₁ : Finset (Fin (2 ^ r) × Fin (2 ^ r)) :=
    Finset.univ.filter fun p ↦ ∃ hp : A p.1 p.2 = 1, (⟨p, hp⟩ : _) ∈ s
  let S₂ : Finset (Fin (2 ^ r) × Fin (2 ^ r)) :=
    Finset.univ.filter fun p ↦ ∃ hp : A p.1 p.2 = 1, (⟨p, hp⟩ : _) ∈ t
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    rintro p hp₁ hp₂
    obtain ⟨_, hs_mem⟩ := (Finset.mem_filter.mp hp₁).2
    obtain ⟨_, ht_mem⟩ := (Finset.mem_filter.mp hp₂).2
    exact Set.disjoint_left.mp hst.disjoint hs_mem ht_mem
  have hcov : ∀ u : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1}, u ∈ s ∨ u ∈ t := by
    intro u
    obtain ⟨j₁, j₂, hjne, hrpair⟩ := hA.exists_row_pair u.1.1
    have humem : u.1.2 ∈ ({j₁, j₂} : Finset (Fin (2 ^ r))) := by
      rw [← hrpair, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, u.2⟩
    let j' : Fin (2 ^ r) := if u.1.2 = j₁ then j₂ else j₁
    have hj'mem : A u.1.1 j' = 1 := by
      have hm : j' ∈ Finset.univ.filter (fun j ↦ A u.1.1 j = 1) := by
        rw [hrpair]; dsimp [j']; split_ifs <;> simp
      exact (Finset.mem_filter.mp hm).2
    have hj'ne : j' ≠ u.1.2 := by
      dsimp [j']
      split_ifs with h
      · rw [h]; exact hjne.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at humem
        rcases humem with h1 | h2
        · exact absurd h1 h
        · rw [h2]; exact hjne
    let v : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1} := ⟨(u.1.1, j'), hj'mem⟩
    have hadj : (entryGraph A).Adj u v :=
      ⟨fun hEq ↦ hj'ne (congrArg (fun x ↦ x.1.2) hEq.symm), Or.inl rfl⟩
    rcases hst.mem_of_adj hadj with ⟨hs, _⟩ | ⟨ht, _⟩
    · exact Or.inl hs
    · exact Or.inr ht
  have hunion : S₁ ∪ S₂ = Finset.univ.filter (fun p ↦ A p.1 p.2 = 1) := by
    ext p
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases hcov ⟨p, hp⟩ with hs | ht
      · exact Or.inl ⟨hp, hs⟩
      · exact Or.inr ⟨hp, ht⟩
  have hrow₁ : ∀ i : Fin (2 ^ r), #{j : Fin (2 ^ r) | (i, j) ∈ S₁} = 1 := by
    intro i
    obtain ⟨j₁, j₂, hjne, hrpair⟩ := hA.exists_row_pair i
    have hj₁ : A i j₁ = 1 := by
      have hm : j₁ ∈ Finset.univ.filter (fun j ↦ A i j = 1) := by
        rw [hrpair]; exact Finset.mem_insert_self j₁ {j₂}
      exact (Finset.mem_filter.mp hm).2
    have hj₂ : A i j₂ = 1 := by
      have hm : j₂ ∈ Finset.univ.filter (fun j ↦ A i j = 1) := by
        rw [hrpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
      exact (Finset.mem_filter.mp hm).2
    let u₁ : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1} := ⟨(i, j₁), hj₁⟩
    let u₂ : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1} := ⟨(i, j₂), hj₂⟩
    have hadj : (entryGraph A).Adj u₁ u₂ :=
      ⟨fun hEq ↦ hjne (congrArg (fun x ↦ x.1.2) hEq), Or.inl rfl⟩
    have hsub : ∀ j, j ∈ Finset.univ.filter (fun j ↦ (i, j) ∈ S₁) → j = j₁ ∨ j = j₂ := by
      intro j hj
      have h1 : (i, j) ∈ S₁ := (Finset.mem_filter.mp hj).2
      have hAij : A i j = 1 := (Finset.mem_filter.mp h1).2.1
      have hm : j ∈ Finset.univ.filter (fun j ↦ A i j = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAij⟩
      rw [hrpair, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm
    rcases hst.mem_of_adj hadj with ⟨hu₁s, hu₂t⟩ | ⟨hu₁t, hu₂s⟩
    · have hu₂ns : u₂ ∉ s := Set.disjoint_right.mp hst.disjoint hu₂t
      have hfilt : Finset.univ.filter (fun j ↦ (i, j) ∈ S₁) = {j₁} := by
        ext j
        rw [Finset.mem_singleton]
        constructor
        · intro hj
          rcases hsub j hj with rfl | rfl
          · rfl
          · obtain ⟨_, hs_mem⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2
            exact absurd hs_mem hu₂ns
        · rintro rfl
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁, hu₁s⟩⟩
      rw [hfilt, Finset.card_singleton]
    · have hu₁ns : u₁ ∉ s := Set.disjoint_right.mp hst.disjoint hu₁t
      have hfilt : Finset.univ.filter (fun j ↦ (i, j) ∈ S₁) = {j₂} := by
        ext j
        rw [Finset.mem_singleton]
        constructor
        · intro hj
          rcases hsub j hj with rfl | rfl
          · obtain ⟨_, hs_mem⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2
            exact absurd hs_mem hu₁ns
          · rfl
        · rintro rfl
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂, hu₂s⟩⟩
      rw [hfilt, Finset.card_singleton]
  have hrow₂ : ∀ i : Fin (2 ^ r), #{j : Fin (2 ^ r) | (i, j) ∈ S₂} = 1 := by
    intro i
    have hsplit : Finset.univ.filter (fun j ↦ A i j = 1) =
        Finset.univ.filter (fun j ↦ (i, j) ∈ S₁) ∪ Finset.univ.filter (fun j ↦ (i, j) ∈ S₂) := by
      ext j
      have hmem : (i, j) ∈ S₁ ∪ S₂ ↔ (i, j) ∈ Finset.univ.filter (fun p ↦ A p.1 p.2 = 1) := by
        rw [hunion]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
      exact hmem.symm
    have hdisj_i : Disjoint (Finset.univ.filter (fun j ↦ (i, j) ∈ S₁))
        (Finset.univ.filter (fun j ↦ (i, j) ∈ S₂)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hcard := congrArg Finset.card hsplit
    rw [hA.1 i, Finset.card_union_of_disjoint hdisj_i, hrow₁ i] at hcard
    omega
  have hcol₁ : ∀ j : Fin (2 ^ r), #{i : Fin (2 ^ r) | (i, j) ∈ S₁} = 1 := by
    intro j
    obtain ⟨i₁, i₂, hine, hcpair⟩ := hA.exists_col_pair j
    have hi₁ : A i₁ j = 1 := by
      have hm : i₁ ∈ Finset.univ.filter (fun i ↦ A i j = 1) := by
        rw [hcpair]; exact Finset.mem_insert_self i₁ {i₂}
      exact (Finset.mem_filter.mp hm).2
    have hi₂ : A i₂ j = 1 := by
      have hm : i₂ ∈ Finset.univ.filter (fun i ↦ A i j = 1) := by
        rw [hcpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
      exact (Finset.mem_filter.mp hm).2
    let v₁ : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1} := ⟨(i₁, j), hi₁⟩
    let v₂ : {p : Fin (2 ^ r) × Fin (2 ^ r) // A p.1 p.2 = 1} := ⟨(i₂, j), hi₂⟩
    have hadj : (entryGraph A).Adj v₁ v₂ :=
      ⟨fun hEq ↦ hine (congrArg (fun x ↦ x.1.1) hEq), Or.inr rfl⟩
    have hsub : ∀ i, i ∈ Finset.univ.filter (fun i ↦ (i, j) ∈ S₁) → i = i₁ ∨ i = i₂ := by
      intro i hi
      have h1 : (i, j) ∈ S₁ := (Finset.mem_filter.mp hi).2
      have hAij : A i j = 1 := (Finset.mem_filter.mp h1).2.1
      have hm : i ∈ Finset.univ.filter (fun i ↦ A i j = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAij⟩
      rw [hcpair, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm
    rcases hst.mem_of_adj hadj with ⟨hv₁s, hv₂t⟩ | ⟨hv₁t, hv₂s⟩
    · have hv₂ns : v₂ ∉ s := Set.disjoint_right.mp hst.disjoint hv₂t
      have hfilt : Finset.univ.filter (fun i ↦ (i, j) ∈ S₁) = {i₁} := by
        ext i
        rw [Finset.mem_singleton]
        constructor
        · intro hi
          rcases hsub i hi with rfl | rfl
          · rfl
          · obtain ⟨_, hs_mem⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
            exact absurd hs_mem hv₂ns
        · rintro rfl
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁, hv₁s⟩⟩
      rw [hfilt, Finset.card_singleton]
    · have hv₁ns : v₁ ∉ s := Set.disjoint_right.mp hst.disjoint hv₁t
      have hfilt : Finset.univ.filter (fun i ↦ (i, j) ∈ S₁) = {i₂} := by
        ext i
        rw [Finset.mem_singleton]
        constructor
        · intro hi
          rcases hsub i hi with rfl | rfl
          · obtain ⟨_, hs_mem⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
            exact absurd hs_mem hv₁ns
          · rfl
        · rintro rfl
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂, hv₂s⟩⟩
      rw [hfilt, Finset.card_singleton]
  have hcol₂ : ∀ j : Fin (2 ^ r), #{i : Fin (2 ^ r) | (i, j) ∈ S₂} = 1 := by
    intro j
    have hsplit : Finset.univ.filter (fun i ↦ A i j = 1) =
        Finset.univ.filter (fun i ↦ (i, j) ∈ S₁) ∪ Finset.univ.filter (fun i ↦ (i, j) ∈ S₂) := by
      ext i
      have hmem : (i, j) ∈ S₁ ∪ S₂ ↔ (i, j) ∈ Finset.univ.filter (fun p ↦ A p.1 p.2 = 1) := by
        rw [hunion]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
      exact hmem.symm
    have hdisj_j : Disjoint (Finset.univ.filter (fun i ↦ (i, j) ∈ S₁))
        (Finset.univ.filter (fun i ↦ (i, j) ∈ S₂)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hcard := congrArg Finset.card hsplit
    rw [hA.2 j, Finset.card_union_of_disjoint hdisj_j, hcol₁ j] at hcard
    omega
  exact ⟨S₁, S₂, hdisj, hunion, hrow₁, hrow₂, hcol₁, hcol₂⟩

/-- A `{0, 1, -1}` sign assignment `M : Fin (2^r) → Fin (2^r) → ℤ` supported on the nonzero
entries of `A`, assigning one `+1` and one `-1` in every row and every column. -/
def IsBalancedSigning {r : ℕ} (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2))
    (M : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ) : Prop :=
  (∀ i j, (A i j = 1 → M i j = 1 ∨ M i j = -1) ∧ (A i j ≠ 1 → M i j = 0)) ∧
    (∀ i, #{j : Fin (2 ^ r) | M i j = 1} = 1) ∧
    (∀ j, #{i : Fin (2 ^ r) | M i j = 1} = 1)

/-- Definitional unfolding of `IsBalancedSigning`. -/
lemma isBalancedSigning_def {r : ℕ} (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2))
    (M : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ) :
    IsBalancedSigning A M =
      ((∀ i j, (A i j = 1 → M i j = 1 ∨ M i j = -1) ∧ (A i j ≠ 1 → M i j = 0)) ∧
        (∀ i, #{j : Fin (2 ^ r) | M i j = 1} = 1) ∧
        (∀ j, #{i : Fin (2 ^ r) | M i j = 1} = 1)) :=
  (rfl)

/-- Logical characterization of `IsBalancedSigning`. -/
@[simp, grind =]
lemma isBalancedSigning_iff {r : ℕ} {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)}
    {M : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ} :
    IsBalancedSigning A M ↔
      (∀ i j, (A i j = 1 → M i j = 1 ∨ M i j = -1) ∧ (A i j ≠ 1 → M i j = 0)) ∧
        (∀ i, #{j : Fin (2 ^ r) | M i j = 1} = 1) ∧
        (∀ j, #{i : Fin (2 ^ r) | M i j = 1} = 1) :=
  Iff.rfl

/-- A `{0, 1, -1}` sign assignment `M` supported on the nonzero entries of `A`, assigning either
all `+1` or all `-1` to the nonzero entries. -/
def IsUniformSigning {r : ℕ} (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2))
    (M : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ) : Prop :=
  M = Matrix.of (fun i j ↦ if A i j = 1 then (1 : ℤ) else 0) ∨
    M = Matrix.of (fun i j ↦ if A i j = 1 then (-1 : ℤ) else 0)

/-- Definitional unfolding of `IsUniformSigning`. -/
lemma isUniformSigning_def {r : ℕ} (A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2))
    (M : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ) :
    IsUniformSigning A M =
      (M = Matrix.of (fun i j ↦ if A i j = 1 then (1 : ℤ) else 0) ∨
        M = Matrix.of (fun i j ↦ if A i j = 1 then (-1 : ℤ) else 0)) :=
  (rfl)

/-- Logical characterization of `IsUniformSigning`. -/
@[simp, grind =]
lemma isUniformSigning_iff {r : ℕ} {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)}
    {M : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ} :
    IsUniformSigning A M ↔
      M = Matrix.of (fun i j ↦ if A i j = 1 then (1 : ℤ) else 0) ∨
        M = Matrix.of (fun i j ↦ if A i j = 1 then (-1 : ℤ) else 0) :=
  Iff.rfl

/-- Every 2-regular binary matrix `A` admits at least `2` distinct balanced sign assignments
(obtained by swapping the two parts of Lemma `signs`). -/
theorem exists_two_balancedSignings {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A) :
    ∃ M₁ M₂ : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ,
      M₁ ≠ M₂ ∧ IsBalancedSigning A M₁ ∧ IsBalancedSigning A M₂ := by
  classical
  obtain ⟨S₁, S₂, hdisj, hunion, hr₁, hr₂, hc₁, hc₂⟩ := exists_balanced_partition hA
  let M₁ : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ :=
    Matrix.of fun i j ↦ if (i, j) ∈ S₁ then 1 else if (i, j) ∈ S₂ then -1 else 0
  let M₂ : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ :=
    Matrix.of fun i j ↦ if (i, j) ∈ S₂ then 1 else if (i, j) ∈ S₁ then -1 else 0
  have hmk : ∀ (P Q : Finset (Fin (2 ^ r) × Fin (2 ^ r))),
      Disjoint P Q → P ∪ Q = Finset.univ.filter (fun p ↦ A p.1 p.2 = 1) →
      (∀ i, #{j | (i, j) ∈ P} = 1) → (∀ j, #{i | (i, j) ∈ P} = 1) →
      IsBalancedSigning A
        (Matrix.of fun i j ↦ if (i, j) ∈ P then 1 else if (i, j) ∈ Q then -1 else 0) := by
    intro P Q hd hu hp_r hp_c
    refine ⟨fun i j ↦ ⟨fun hAij ↦ ?_, fun hAne ↦ ?_⟩, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hpq : (i, j) ∈ P ∪ Q := by rw [hu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAij⟩
      simp only [Finset.mem_union] at hpq
      rcases hpq with hP | hQ
      · simp [hP]
      · have hnP : (i, j) ∉ P := Finset.disjoint_right.mp hd hQ
        simp [hnP, hQ]
    · have hnpq : (i, j) ∉ P ∪ Q := by rw [hu]; simp [hAne]
      simp only [Finset.mem_union, not_or] at hnpq
      simp [hnpq.1, hnpq.2]
    · have hfilt : Finset.univ.filter (fun j ↦ (Matrix.of fun i j ↦
          if (i, j) ∈ P then (1 : ℤ) else if (i, j) ∈ Q then -1 else 0) i j = 1) =
          Finset.univ.filter (fun j ↦ (i, j) ∈ P) := by
        ext j
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Matrix.of_apply]
        split_ifs with hP hQ
        · exact ⟨fun _ ↦ hP, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hP⟩
        · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hP⟩
      rw [hfilt, hp_r i]
    · have hfilt : Finset.univ.filter (fun i ↦ (Matrix.of fun i j ↦
          if (i, j) ∈ P then (1 : ℤ) else if (i, j) ∈ Q then -1 else 0) i j = 1) =
          Finset.univ.filter (fun i ↦ (i, j) ∈ P) := by
        ext i
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Matrix.of_apply]
        split_ifs with hP hQ
        · exact ⟨fun _ ↦ hP, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hP⟩
        · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hP⟩
      rw [hfilt, hp_c j]
  refine ⟨M₁, M₂, ?_, hmk S₁ S₂ hdisj hunion hr₁ hc₁,
    hmk S₂ S₁ hdisj.symm (Finset.union_comm S₁ S₂ ▸ hunion) hr₂ hc₂⟩
  intro hEq
  have h0 : (0 : ℕ) < 2 ^ r := Nat.pow_pos (by decide)
  let i₀ : Fin (2 ^ r) := ⟨0, h0⟩
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hr₁ i₀]; decide : 0 < #{j | (i₀, j) ∈ S₁})
  have hjS₁ : (i₀, j) ∈ S₁ := (Finset.mem_filter.mp hj).2
  have hjS₂ : (i₀, j) ∉ S₂ := Finset.disjoint_left.mp hdisj hjS₁
  have hval : M₁ i₀ j = M₂ i₀ j := congrArg (fun M ↦ M i₀ j) hEq
  simp [M₁, M₂, hjS₁, hjS₂] at hval

/-- Every 2-regular binary matrix `A` has `2` distinct uniform sign assignments, neither of
which is a balanced sign assignment. -/
theorem uniformSignings_distinct_and_not_balanced {r : ℕ}
    {A : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) (ZMod 2)} (hA : IsTwoRegularBinary A) :
    let U₁ : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ :=
      Matrix.of fun i j ↦ if A i j = 1 then 1 else 0
    let U₂ : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ :=
      Matrix.of fun i j ↦ if A i j = 1 then -1 else 0
    U₁ ≠ U₂ ∧ IsUniformSigning A U₁ ∧ IsUniformSigning A U₂ ∧
      ¬IsBalancedSigning A U₁ ∧ ¬IsBalancedSigning A U₂ := by
  have h0 : (0 : ℕ) < 2 ^ r := Nat.pow_pos (by decide)
  let i₀ : Fin (2 ^ r) := ⟨0, h0⟩
  obtain ⟨j₁, j₂, hjne, hpair⟩ := hA.exists_row_pair i₀
  have hj₁ : A i₀ j₁ = 1 := by
    have hm : j₁ ∈ Finset.univ.filter (fun j ↦ A i₀ j = 1) := by
      rw [hpair]
      exact Finset.mem_insert_self j₁ {j₂}
    exact (Finset.mem_filter.mp hm).2
  dsimp only
  refine ⟨?_, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
  · intro hEq
    have hval : (Matrix.of fun i j ↦ if A i j = 1 then (1 : ℤ) else 0) i₀ j₁ =
        (Matrix.of fun i j ↦ if A i j = 1 then (-1 : ℤ) else 0) i₀ j₁ :=
      congrArg (fun M ↦ M i₀ j₁) hEq
    simp [hj₁] at hval
  · intro hbal
    have hc := hbal.2.1 i₀
    have hfilt : Finset.univ.filter
        (fun j ↦ (Matrix.of fun i j ↦ if A i j = 1 then (1 : ℤ) else 0) i₀ j = 1) =
        Finset.univ.filter (fun j ↦ A i₀ j = 1) := by
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Matrix.of_apply]
      split_ifs with h
      · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
      · exact ⟨fun h0 ↦ absurd h0 (by decide), fun h1 ↦ absurd h1 h⟩
    rw [hfilt, hA.1 i₀] at hc
    exact absurd hc (by decide)
  · intro hbal
    have hc := hbal.2.1 i₀
    have hfilt : Finset.univ.filter
        (fun j ↦ (Matrix.of fun i j ↦ if A i j = 1 then (-1 : ℤ) else 0) i₀ j = 1) = ∅ := by
      ext j
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Matrix.of_apply]
      split_ifs <;> decide
    rw [hfilt, Finset.card_empty] at hc
    exact absurd hc (by decide)

end SignsLemma

end Papers.arxiv_2508_14605
