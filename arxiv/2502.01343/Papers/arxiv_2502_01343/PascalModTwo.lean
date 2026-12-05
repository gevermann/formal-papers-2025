module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Hofer, "A note on matrices over
   $\mathbb{Z}$ with entries stemming from binomial coefficients and from Catalan numbers once
   pure and once taken modulo $2$", arXiv:2502.01343, https://arxiv.org/abs/2502.01343v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01343.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Modulo-2 Pascal Matrices and Submatrix Determinants

Formalization of the modulo-2 Pascal matrix results in Section 2 and Section 4 of Roswitha Hofer's
preprint `arXiv:2502.01343`:

1. **Multiplicative one-parameter semigroup law**:
   `pascalUpperModTwoFamily_mul` ($M_1(a) M_1(b) = M_1(a + b)$ for all $a, b \in \mathbb{Z}$).
2. **Symmetric $LDU$ factorization and principal minors**:
   `pascalUpperModTwo_transpose_mul_diag_mul`
   ($M_1^T \mathrm{diag}((-1)^{t_i})_{i \ge 0} M_1 = M_2$) and
   `det_principalSubmatrix_pascalSymmModTwo`
   ($\det(M_2^{(n)}) = \prod_{i=0}^{n-1} (-1)^{s_2(i)}$).
3. **Unimodularity of arbitrary upper square submatrices of $M_1$**:
   `det_upperSquareSubmatrix_pascalUpperModTwo` ($\det(M_1^{(n, k)}) = \pm 1$ for all
   $n, k \ge 0$, proved unconditionally by dyadic block reduction).
4. **Popcount-sum inequality and parameterized submatrix determinants**:
   `sum_popcount_le_sum_popcount_add` ($\sum_{i=0}^{n-1} s_2(i) \le \sum_{i=0}^{n-1} s_2(i + k)$),
   `det_upperSquareSubmatrix_pascalUpperModTwoFamily_int`, and
   `det_upperSquareSubmatrix_pascalUpperModTwoFamily`
   ($\det(M_1^{(n, k)}(a)) = \pm \prod_{i=0}^{n-1} a^{s_2(i+k) - s_2(i)}$).
5. **Dyadic column reflection**:
   `pascalSymmModTwo_eq_pascalUpperModTwo_colRev` ($[M_2]_{i, j} = [M_1]_{i, 2^n - 1 - j}$ for
   $i, j < 2^n$).

## Main declarations

* `Papers.arxiv_2502_01343.pascalUpperModTwoFamily_mul`
* `Papers.arxiv_2502_01343.pascalUpperModTwo_transpose_mul_diag_mul`
* `Papers.arxiv_2502_01343.det_principalSubmatrix_pascalSymmModTwo`
* `Papers.arxiv_2502_01343.det_upperSquareSubmatrix_pascalUpperModTwo`
* `Papers.arxiv_2502_01343.sum_popcount_le_sum_popcount_add`
* `Papers.arxiv_2502_01343.det_upperSquareSubmatrix_pascalUpperModTwoFamily_int`
* `Papers.arxiv_2502_01343.det_upperSquareSubmatrix_pascalUpperModTwoFamily`
* `Papers.arxiv_2502_01343.pascalSymmModTwo_eq_pascalUpperModTwo_colRev`

## Source correspondence

* `Hofer.tex` (`arXiv:2502.01343v1`):
  - Section 2 (lines 110–111): Items (I) and (II).
  - Section 2 (lines 119–187): Theorem `\ref{thm:1}`, Lemma `\ref{cor:1}`,
    Corollary `\ref{cor:2}`, and Corollary `\ref{cor:3}`.
  - Section 4 (line 281): column reflection relation between $M_2^{(2^n)}$ and $M_1^{(2^n)}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_01343

/-! ### 1. Binary-support and modulo-2 binomial helpers -/

section BitwiseSupportHelpers

private theorem le_of_equivBitIndices_subset {i j : ℕ}
    (hij : Finset.equivBitIndices i ⊆ Finset.equivBitIndices j) : i ≤ j := by
  rw [← Finset.equivBitIndices.symm_apply_apply i, ← Finset.equivBitIndices.symm_apply_apply j]
  exact Finset.sum_le_sum_of_subset hij

private theorem odd_choose_iff_subset {i j : ℕ} :
    Odd (j.choose i) ↔ Finset.equivBitIndices i ⊆ Finset.equivBitIndices j :=
  ⟨fun h ↦ (odd_choose_iff_equivBitIndices_subset.mp h).2,
    fun h ↦ odd_choose_iff_equivBitIndices_subset.mpr ⟨le_of_equivBitIndices_subset h, h⟩⟩

private theorem choose_mod_two_int_eq_ite (i j : ℕ) :
    ((j.choose i % 2 : ℕ) : ℤ) =
      if Finset.equivBitIndices i ⊆ Finset.equivBitIndices j then 1 else 0 := by
  by_cases h : Finset.equivBitIndices i ⊆ Finset.equivBitIndices j
  · rw [ite_eq_left h, Nat.odd_iff.mp (odd_choose_iff_subset.mpr h)]
    rfl
  · rw [ite_eq_right h, Nat.even_iff.mp (Nat.not_odd_iff_even.mp (odd_choose_iff_subset.not.mpr h))]
    rfl

private theorem pascalUpperModTwo_apply_eq_ite (i j : ℕ) :
    pascalUpperModTwo i j =
      if Finset.equivBitIndices i ⊆ Finset.equivBitIndices j then 1 else 0 :=
  choose_mod_two_int_eq_ite i j

private theorem pascalSymmModTwo_apply_eq_ite (i j : ℕ) :
    pascalSymmModTwo i j =
      if Disjoint (Finset.equivBitIndices i) (Finset.equivBitIndices j) then 1 else 0 := by
  rw [pascalSymmModTwo_apply]
  by_cases h : Disjoint (Finset.equivBitIndices i) (Finset.equivBitIndices j)
  · rw [ite_eq_left h]
    have hodd : Odd ((j + i).choose i) := by
      rw [add_comm j i, Nat.odd_choose_add_iff_land_eq_zero, ← Nat.disjoint_equivBitIndices_iff]
      exact h
    rw [Nat.odd_iff.mp hodd]
    rfl
  · rw [ite_eq_right h]
    have hnot : ¬ Odd ((j + i).choose i) := by
      rw [add_comm j i, Nat.odd_choose_add_iff_land_eq_zero, ← Nat.disjoint_equivBitIndices_iff]
      exact h
    rw [Nat.even_iff.mp (Nat.not_odd_iff_even.mp hnot)]
    rfl

private theorem equivBitIndices_subset_range_of_lt {i r : ℕ} (hi : i < 2 ^ r) :
    Finset.equivBitIndices i ⊆ Finset.range r := by
  intro b hb
  rw [Finset.mem_range]
  rw [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] at hb
  have h2b : 2 ^ b ≤ i := Nat.ge_two_pow_of_testBit hb
  by_contra hle
  have hpow : 2 ^ r ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hle)
  omega

private theorem testBit_two_pow_add_of_lt {b r : ℕ} (hbr : b < r) (x : ℕ) :
    (2 ^ r + x).testBit b = x.testBit b := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  have hr : r = b + (r - b) := by omega
  have hpow : 2 ^ (r - b) = 2 * 2 ^ (r - b - 1) := by
    rw [← pow_succ', show r - b - 1 + 1 = r - b by omega]
  rw [hr, pow_add, hpow, Nat.mul_add_div (by positivity), Nat.mul_add_mod]

private theorem testBit_two_pow_add_self (r x : ℕ) :
    (2 ^ r + x).testBit r = ! x.testBit r := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  nth_rw 1 [← mul_one (2 ^ r)]
  rw [Nat.mul_add_div (by positivity), Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ r) with h | h <;> simp [h]

private theorem equivBitIndices_two_pow_add {i r : ℕ} (hi : i < 2 ^ r) :
    Finset.equivBitIndices (2 ^ r + i) = insert r (Finset.equivBitIndices i) := by
  have hr_not : r ∉ Finset.equivBitIndices i :=
    fun h ↦ Finset.notMem_range_self (equivBitIndices_subset_range_of_lt hi h)
  have hdisj : Disjoint (Finset.equivBitIndices (2 ^ r)) (Finset.equivBitIndices i) := by
    simpa [Finset.equivBitIndices_apply] using Finset.disjoint_singleton_left.mpr hr_not
  have hadd : 2 ^ r + i = 2 ^ r ||| i :=
    Nat.add_eq_lor_iff.mpr (Nat.disjoint_equivBitIndices_iff.mp hdisj)
  rw [hadd, Finset.equivBitIndices_lor]
  simp [Finset.equivBitIndices_apply]

end BitwiseSupportHelpers

/-! ### 2. Semigroup law and symmetric LDU factorization -/

section SemigroupAndLDU

/-- One-parameter multiplicative semigroup law `M₁(a) * M₁(b) = M₁(a + b)` for all `a, b ∈ ℤ`. -/
theorem pascalUpperModTwoFamily_mul (a b : ℤ) :
    pascalUpperModTwoFamily a * pascalUpperModTwoFamily b = pascalUpperModTwoFamily (a + b) := by
  classical
  ext i j
  rw [Matrix.ColFinite.mul_apply_eq_sum_finset _ _ i j (s := Finset.range (j + 1))]
  · simp only [pascalUpperModTwoFamily_apply, choose_mod_two_int_eq_ite]
    by_cases hij : Finset.equivBitIndices i ⊆ Finset.equivBitIndices j
    · rw [ite_eq_left hij, one_mul]
      set S : Finset ℕ := Finset.equivBitIndices j \ Finset.equivBitIndices i
      have hcard_ij : j.popcount - i.popcount = S.card := by
        rw [Nat.popcount_def, Nat.popcount_def, Finset.card_sdiff_of_subset hij]
      rw [hcard_ij, add_pow]
      have hsum_filter :
          (∑ l ∈ Finset.range (j + 1),
            (if Finset.equivBitIndices i ⊆ Finset.equivBitIndices l then (1 : ℤ) else 0) *
              a ^ (l.popcount - i.popcount) *
            ((if Finset.equivBitIndices l ⊆ Finset.equivBitIndices j then (1 : ℤ) else 0) *
              b ^ (j.popcount - l.popcount))) =
          ∑ l ∈ (Finset.range (j + 1)).filter (fun l ↦
              Finset.equivBitIndices i ⊆ Finset.equivBitIndices l ∧
                Finset.equivBitIndices l ⊆ Finset.equivBitIndices j),
            a ^ (l.popcount - i.popcount) * b ^ (j.popcount - l.popcount) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hil : Finset.equivBitIndices i ⊆ Finset.equivBitIndices l
        · by_cases hlj : Finset.equivBitIndices l ⊆ Finset.equivBitIndices j
          · rw [ite_eq_left hil, ite_eq_left hlj, one_mul, one_mul, ite_eq_left ⟨hil, hlj⟩]
          · rw [ite_eq_left hil, ite_eq_right hlj, one_mul, zero_mul, mul_zero,
              ite_eq_right fun h ↦ hlj h.2]
        · rw [ite_eq_right hil, zero_mul, zero_mul, ite_eq_right fun h ↦ hil h.1]
      rw [hsum_filter]
      have hbij :
          (∑ l ∈ (Finset.range (j + 1)).filter (fun l ↦
              Finset.equivBitIndices i ⊆ Finset.equivBitIndices l ∧
                Finset.equivBitIndices l ⊆ Finset.equivBitIndices j),
            a ^ (l.popcount - i.popcount) * b ^ (j.popcount - l.popcount)) =
          ∑ T ∈ S.powerset, a ^ T.card * b ^ (S.card - T.card) := by
        refine Finset.sum_nbij'
          (fun l ↦ Finset.equivBitIndices l \ Finset.equivBitIndices i)
          (fun T ↦ Finset.equivBitIndices.symm (Finset.equivBitIndices i ∪ T))
          ?_ ?_ ?_ ?_ ?_
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_powerset] at hl ⊢
          exact Finset.sdiff_subset_sdiff hl.2.2 Finset.Subset.rfl
        · intro T hT
          simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_range] at hT ⊢
          have hsub : Finset.equivBitIndices i ∪ T ⊆ Finset.equivBitIndices j :=
            Finset.union_subset hij (hT.trans Finset.sdiff_subset)
          rw [Equiv.apply_symm_apply]
          refine ⟨Nat.lt_succ_of_le (le_of_equivBitIndices_subset ?_),
            Finset.subset_union_left, hsub⟩
          rwa [Equiv.apply_symm_apply]
        · intro l hl
          simp only [Finset.mem_filter] at hl
          rw [Finset.union_sdiff_of_subset hl.2.1, Equiv.symm_apply_apply]
        · intro T hT
          simp only [Finset.mem_powerset] at hT
          rw [Equiv.apply_symm_apply]
          exact Finset.union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right hT)
        · intro l hl
          simp only [Finset.mem_filter] at hl
          have hcard_l :
              l.popcount - i.popcount =
                (Finset.equivBitIndices l \ Finset.equivBitIndices i).card := by
            rw [Nat.popcount_def, Nat.popcount_def, Finset.card_sdiff_of_subset hl.2.1]
          have hle_il : i.popcount ≤ l.popcount := by
            rw [Nat.popcount_def, Nat.popcount_def]
            exact Finset.card_le_card hl.2.1
          have hle_lj : l.popcount ≤ j.popcount := by
            rw [Nat.popcount_def, Nat.popcount_def]
            exact Finset.card_le_card hl.2.2
          have hcard_r :
              j.popcount - l.popcount =
                S.card - (Finset.equivBitIndices l \ Finset.equivBitIndices i).card := by
            omega
          rw [hcard_l, hcard_r]
      rw [hbij, Finset.sum_powerset_apply_card fun m ↦ a ^ m * b ^ (S.card - m)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [nsmul_eq_mul, mul_comm]
    · rw [ite_eq_right hij, zero_mul]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hil : Finset.equivBitIndices i ⊆ Finset.equivBitIndices l
      · have hlj : ¬ Finset.equivBitIndices l ⊆ Finset.equivBitIndices j :=
          fun h ↦ hij (hil.trans h)
        rw [ite_eq_right hlj, zero_mul, mul_zero]
      · rw [ite_eq_right hil, zero_mul, zero_mul]
  · intro l hl
    rw [Finset.mem_range]
    by_contra hlt
    have hjl : j < l := Nat.lt_of_succ_le (Nat.not_lt.mp hlt)
    rw [pascalUpperModTwoFamily_apply, Nat.choose_eq_zero_of_lt hjl] at hl
    exact hl (by simp)

private theorem pascalSymmModTwo_apply_eq_sum (i j : ℕ) :
    pascalSymmModTwo i j =
      ∑ l ∈ Finset.range (j + 1),
        pascalUpperModTwo l i * (-1 : ℤ) ^ l.popcount * pascalUpperModTwo l j := by
  rw [pascalSymmModTwo_apply_eq_ite]
  simp only [pascalUpperModTwo_apply_eq_ite]
  set U : Finset ℕ := Finset.equivBitIndices i ∩ Finset.equivBitIndices j
  have hsum_filter :
      (∑ l ∈ Finset.range (j + 1),
        (if Finset.equivBitIndices l ⊆ Finset.equivBitIndices i then (1 : ℤ) else 0) *
          (-1 : ℤ) ^ l.popcount *
        (if Finset.equivBitIndices l ⊆ Finset.equivBitIndices j then (1 : ℤ) else 0)) =
      ∑ l ∈ (Finset.range (j + 1)).filter (fun l ↦ Finset.equivBitIndices l ⊆ U),
        (-1 : ℤ) ^ l.popcount := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hli : Finset.equivBitIndices l ⊆ Finset.equivBitIndices i
    · by_cases hlj : Finset.equivBitIndices l ⊆ Finset.equivBitIndices j
      · have hU : Finset.equivBitIndices l ⊆ U := Finset.subset_inter hli hlj
        rw [ite_eq_left hli, ite_eq_left hlj, ite_eq_left hU, one_mul, mul_one]
      · have hU : ¬ Finset.equivBitIndices l ⊆ U :=
          fun h ↦ hlj (h.trans Finset.inter_subset_right)
        rw [ite_eq_left hli, ite_eq_right hlj, ite_eq_right hU, one_mul, mul_zero]
    · have hU : ¬ Finset.equivBitIndices l ⊆ U :=
        fun h ↦ hli (h.trans Finset.inter_subset_left)
      rw [ite_eq_right hli, ite_eq_right hU, zero_mul, zero_mul]
  have hbij :
      (∑ l ∈ (Finset.range (j + 1)).filter (fun l ↦ Finset.equivBitIndices l ⊆ U),
        (-1 : ℤ) ^ l.popcount) =
      ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card := by
    refine Finset.sum_nbij'
      (fun l ↦ Finset.equivBitIndices l)
      (fun T ↦ Finset.equivBitIndices.symm T)
      ?_ ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_powerset] at hl ⊢
      exact hl.2
    · intro T hT
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_range] at hT ⊢
      rw [Equiv.apply_symm_apply]
      refine ⟨Nat.lt_succ_of_le (le_of_equivBitIndices_subset ?_), hT⟩
      rw [Equiv.apply_symm_apply]
      exact hT.trans Finset.inter_subset_right
    · intro l _
      exact Equiv.symm_apply_apply _ l
    · intro T _
      exact Equiv.apply_symm_apply _ T
    · intro l _
      rw [Nat.popcount_def]
  rw [hsum_filter, hbij, Finset.sum_powerset_neg_one_pow_card]
  by_cases hdisj : Disjoint (Finset.equivBitIndices i) (Finset.equivBitIndices j)
  · have hU : U = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
    rw [ite_eq_left hdisj, ite_eq_left hU]
  · have hU : U ≠ ∅ := fun h ↦ hdisj (Finset.disjoint_iff_inter_eq_empty.mpr h)
    rw [ite_eq_right hdisj, ite_eq_right hU]

private theorem diag_thueMorse_mul_pascalUpperModTwo_apply (l j : ℕ) :
    (Matrix.ColFinite.diagonal (fun i ↦ (-1 : ℤ) ^ thueMorse i) * pascalUpperModTwo) l j =
      (-1 : ℤ) ^ l.popcount * pascalUpperModTwo l j := by
  rw [Matrix.ColFinite.mul_apply, finsum_eq_single _ l]
  · rw [Matrix.ColFinite.diagonal_apply_same, neg_one_pow_thueMorse]
  · intro k hkl
    rw [Matrix.ColFinite.diagonal_apply_ne _ (Ne.symm hkl), zero_mul]

/-- Symmetric $LDU$ factorization `M₁ᵀ * diag((-1) ^ t_i) * M₁ = M₂` over `ℤ`. -/
theorem pascalUpperModTwo_transpose_mul_diag_mul :
    rowColMul pascalUpperModTwo.toMatrix.transpose
      (Matrix.ColFinite.diagonal (fun i ↦ (-1 : ℤ) ^ thueMorse i) * pascalUpperModTwo) =
      pascalSymmModTwo := by
  ext i j
  rw [rowColMul_apply_eq_sum_finset _ _ i j (s := Finset.range (j + 1))]
  · rw [pascalSymmModTwo_apply_eq_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.ColFinite.toMatrix_apply,
      diag_thueMorse_mul_pascalUpperModTwo_apply, mul_assoc]
  · intro l hl
    rw [Finset.mem_range]
    by_contra hlt
    have hjl : j < l := Nat.lt_of_succ_le (Nat.not_lt.mp hlt)
    rw [diag_thueMorse_mul_pascalUpperModTwo_apply, pascalUpperModTwo_apply,
      Nat.choose_eq_zero_of_lt hjl] at hl
    exact hl (by simp)

private theorem det_principalSubmatrix_pascalUpperModTwo (n : ℕ) :
    (principalSubmatrix pascalUpperModTwo.toMatrix n).det = 1 := by
  have htri : (principalSubmatrix pascalUpperModTwo.toMatrix n).IsUpperTriangular := by
    intro i j hij
    change j.1 < i.1 at hij
    rw [principalSubmatrix_apply, Matrix.ColFinite.toMatrix_apply, pascalUpperModTwo_apply,
      Nat.choose_eq_zero_of_lt hij]
    rfl
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [principalSubmatrix_apply, Matrix.ColFinite.toMatrix_apply, pascalUpperModTwo_apply,
    Nat.choose_self]
  rfl

/-- Every principal upper-left `n × n` submatrix of `M₂` has determinant
`∏ i ∈ Finset.range n, (-1 : ℤ) ^ s₂(i)`. -/
theorem det_principalSubmatrix_pascalSymmModTwo (n : ℕ) :
    (principalSubmatrix pascalSymmModTwo n).det =
      ∏ i ∈ Finset.range n, (-1 : ℤ) ^ i.popcount := by
  let U : Matrix (Fin n) (Fin n) ℤ := principalSubmatrix pascalUpperModTwo.toMatrix n
  let D : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal fun i : Fin n ↦ (-1 : ℤ) ^ i.1.popcount
  have hfac : principalSubmatrix pascalSymmModTwo n = U.transpose * D * U := by
    ext i j
    rw [principalSubmatrix_apply, pascalSymmModTwo_apply_eq_sum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, D, Matrix.diagonal_apply]
    have hdiag :
        (∑ x : Fin n,
          (∑ x_1 : Fin n, U x_1 i * (if x_1 = x then (-1 : ℤ) ^ x_1.1.popcount else 0)) *
          U x j) =
        ∑ l ∈ Finset.range n,
          pascalUpperModTwo l i.1 * (-1 : ℤ) ^ l.popcount * pascalUpperModTwo l j.1 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [U]
    rw [hdiag]
    have hsub : Finset.range (j.1 + 1) ⊆ Finset.range n :=
      Finset.range_mono (Nat.succ_le_of_lt j.2)
    symm
    rw [Finset.sum_subset hsub]
    intro l hl hnot
    rw [Finset.mem_range] at hl hnot
    have hlt : j.1 < l := Nat.lt_of_succ_le (Nat.not_lt.mp hnot)
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_principalSubmatrix_pascalUpperModTwo n, one_mul, mul_one, Matrix.det_diagonal,
    Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (-1 : ℤ) ^ k.popcount) n]

/-- Every principal upper-left `n × n` submatrix of `M₂` has determinant `1` or `-1`. -/
theorem det_principalSubmatrix_pascalSymmModTwo_eq_one_or_neg_one (n : ℕ) :
    (principalSubmatrix pascalSymmModTwo n).det = 1 ∨
      (principalSubmatrix pascalSymmModTwo n).det = -1 := by
  rw [det_principalSubmatrix_pascalSymmModTwo, Finset.prod_pow_eq_pow_sum]
  exact neg_one_pow_eq_or _ _

end SemigroupAndLDU

/-! ### 3. Determinants of upper square submatrices of M₁ and M₁(a) -/

section SubmatrixDeterminants

private theorem det_upperSquareSubmatrix_pascalUpperModTwo_two_pow (r k : ℕ) :
    (upperSquareSubmatrix pascalUpperModTwo.toMatrix (2 ^ r) k).det = 1 ∨
      (upperSquareSubmatrix pascalUpperModTwo.toMatrix (2 ^ r) k).det = -1 := by
  have hpos : 0 < 2 ^ r := by positivity
  let σ : Equiv.Perm (Fin (2 ^ r)) :=
    { toFun := fun j ↦ ⟨(k + j.1) % 2 ^ r, Nat.mod_lt _ hpos⟩
      invFun := fun y ↦ ⟨(2 ^ r - k % 2 ^ r + y.1) % 2 ^ r, Nat.mod_lt _ hpos⟩
      left_inv := fun j ↦ by
        ext
        dsimp only
        have hk : k % 2 ^ r < 2 ^ r := Nat.mod_lt _ hpos
        have hmod :
            (2 ^ r - k % 2 ^ r + (k + j.1) % 2 ^ r) % 2 ^ r =
              (2 ^ r - k % 2 ^ r + (k % 2 ^ r + j.1)) % 2 ^ r := by
          simp [Nat.add_mod]
        rw [hmod, show 2 ^ r - k % 2 ^ r + (k % 2 ^ r + j.1) = 2 ^ r + j.1 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
      right_inv := fun y ↦ by
        ext
        dsimp only
        have hk : k % 2 ^ r < 2 ^ r := Nat.mod_lt _ hpos
        have hmod :
            (k + (2 ^ r - k % 2 ^ r + y.1) % 2 ^ r) % 2 ^ r =
              (k % 2 ^ r + (2 ^ r - k % 2 ^ r + y.1)) % 2 ^ r := by
          simp [Nat.add_mod]
        rw [hmod, show k % 2 ^ r + (2 ^ r - k % 2 ^ r + y.1) = 2 ^ r + y.1 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt y.2] }
  have hsub :
      upperSquareSubmatrix pascalUpperModTwo.toMatrix (2 ^ r) k =
        (principalSubmatrix pascalUpperModTwo.toMatrix (2 ^ r)).submatrix id σ := by
    ext i j
    simp only [upperSquareSubmatrix_apply, principalSubmatrix_apply, Matrix.submatrix_apply,
      id_eq, Matrix.ColFinite.toMatrix_apply, pascalUpperModTwo_apply_eq_ite, σ]
    have hsub_i := equivBitIndices_subset_range_of_lt i.2
    have hiff :
        Finset.equivBitIndices i.1 ⊆ Finset.equivBitIndices (k + j.1) ↔
          Finset.equivBitIndices i.1 ⊆ Finset.equivBitIndices ((k + j.1) % 2 ^ r) := by
      simp only [Finset.subset_iff, Finset.equivBitIndices_apply, List.mem_toFinset,
        Nat.mem_bitIndices]
      refine forall_congr' fun b ↦ ?_
      by_cases hbr : b < r
      · simp [Nat.testBit_mod_two_pow, hbr]
      · have hbnot : b ∉ Finset.equivBitIndices i.1 := fun h ↦ hbr (Finset.mem_range.mp (hsub_i h))
        simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] at hbnot
        simp [hbnot]
    simp only [hiff]
    rfl
  rw [hsub, Matrix.det_permute', det_principalSubmatrix_pascalUpperModTwo (2 ^ r), mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem pascalUpperModTwo_two_pow_step {r i x : ℕ} (hi : i < 2 ^ r) :
    pascalUpperModTwo (2 ^ r + i) (2 ^ r + x) - pascalUpperModTwo (2 ^ r + i) x =
      (-1 : ℤ) ^ (if x.testBit r then 1 else 0) * pascalUpperModTwo i x := by
  simp only [pascalUpperModTwo_apply_eq_ite, equivBitIndices_two_pow_add hi]
  have hsub_i := equivBitIndices_subset_range_of_lt hi
  have hr_not_i : r ∉ Finset.equivBitIndices i :=
    fun h ↦ Finset.notMem_range_self (hsub_i h)
  have hsub_shift :
      Finset.equivBitIndices i ⊆ Finset.equivBitIndices (2 ^ r + x) ↔
        Finset.equivBitIndices i ⊆ Finset.equivBitIndices x := by
    simp only [Finset.subset_iff, Finset.equivBitIndices_apply, List.mem_toFinset,
      Nat.mem_bitIndices]
    refine forall_congr' fun b ↦ ?_
    by_cases hbr : b < r
    · simp [testBit_two_pow_add_of_lt hbr x]
    · have hbnot : b ∉ Finset.equivBitIndices i := fun h ↦ hbr (Finset.mem_range.mp (hsub_i h))
      simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] at hbnot
      simp [hbnot]
  have hr_shift : r ∈ Finset.equivBitIndices (2 ^ r + x) ↔ ¬ x.testBit r = true := by
    simp [Finset.equivBitIndices_apply, testBit_two_pow_add_self]
  have hr_x : r ∈ Finset.equivBitIndices x ↔ x.testBit r = true := by
    simp [Finset.equivBitIndices_apply]
  simp only [Finset.insert_subset_iff, hr_shift, hr_x, hsub_shift]
  by_cases hsub : Finset.equivBitIndices i ⊆ Finset.equivBitIndices x
  · have h1 : ¬ x.testBit r = true ∧ Finset.equivBitIndices i ⊆ Finset.equivBitIndices x ↔
        ¬ x.testBit r = true := and_iff_left hsub
    have h2 : x.testBit r = true ∧ Finset.equivBitIndices i ⊆ Finset.equivBitIndices x ↔
        x.testBit r = true := and_iff_left hsub
    simp only [h1, h2, ite_eq_left hsub]
    cases hx : x.testBit r <;> simp
  · have h1 : ¬ (¬ x.testBit r = true ∧ Finset.equivBitIndices i ⊆ Finset.equivBitIndices x) :=
      fun h ↦ hsub h.2
    have h2 : ¬ (x.testBit r = true ∧ Finset.equivBitIndices i ⊆ Finset.equivBitIndices x) :=
      fun h ↦ hsub h.2
    simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right hsub, sub_self, mul_zero]

private theorem upperSquareSubmatrix_pascalUpperModTwo_step_det (r m k : ℕ) (hm : m < 2 ^ r) :
    (upperSquareSubmatrix pascalUpperModTwo.toMatrix (2 ^ r + m) k).det =
      (upperSquareSubmatrix pascalUpperModTwo.toMatrix (2 ^ r) k).det *
        (∏ j : Fin m, (-1 : ℤ) ^ (if (k + j.1).testBit r then 1 else 0)) *
        (upperSquareSubmatrix pascalUpperModTwo.toMatrix m k).det := by
  let n := 2 ^ r + m
  let A : Matrix (Fin n) (Fin n) ℤ := upperSquareSubmatrix pascalUpperModTwo.toMatrix n k
  let C : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i.1 + 2 ^ r = j.1 then -1 else 0
  have hC_apply : ∀ i j : Fin n,
      C i j = if i = j then 1 else if i.1 + 2 ^ r = j.1 then -1 else 0 := fun _ _ ↦ rfl
  have hC_tri : C.IsUpperTriangular := by
    intro i j hij
    have h1 : i ≠ j := Fin.ne_of_gt hij
    have h2 : i.1 + 2 ^ r ≠ j.1 := by
      have : j.1 < i.1 := hij
      omega
    rw [hC_apply, ite_eq_right h1, ite_eq_right h2]
  have hC_det : C.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hC_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [hC_apply, ite_eq_left (rfl : i = i)]
  have hAC_entry : ∀ i j : Fin n,
      (A * C) i j =
        if h : j.1 < 2 ^ r then A i j
        else A i j - A i ⟨j.1 - 2 ^ r, by omega⟩ := by
    intro i j
    rw [Matrix.mul_apply]
    split_ifs with hj
    · rw [Finset.sum_eq_single j]
      · rw [hC_apply, ite_eq_left (rfl : j = j), mul_one]
      · intro l _ hlj
        have hl_ne : l.1 + 2 ^ r ≠ j.1 := by omega
        rw [hC_apply, ite_eq_right hlj, ite_eq_right hl_ne, mul_zero]
      · intro hjmem
        exact absurd (Finset.mem_univ j) hjmem
    · let j' : Fin n := ⟨j.1 - 2 ^ r, by omega⟩
      have hj'_ne : j' ≠ j := by
        intro h
        have hval : j'.1 = j.1 := congrArg Fin.val h
        have h2r : 0 < 2 ^ r := by positivity
        simp only [j'] at hval
        omega
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
        (fun l ↦ A i l * C l j) (Finset.mem_univ j)
      have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase j)
        (fun l ↦ A i l * C l j) (Finset.mem_erase.mpr ⟨hj'_ne, Finset.mem_univ j'⟩)
      have hrest :
          (∑ l ∈ (Finset.univ.erase j).erase j', A i l * C l j) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hl
        have hl1 : l ≠ j := hl.2.1
        have hl2 : l.1 + 2 ^ r ≠ j.1 := by
          intro heq
          apply hl.1
          ext
          simp only [j']
          omega
        rw [hC_apply, ite_eq_right hl1, ite_eq_right hl2, mul_zero]
      have hj'_add : j'.1 + 2 ^ r = j.1 := by
        simp only [j']
        omega
      rw [← h1, ← h2, hrest, add_zero, hC_apply, ite_eq_left (rfl : j = j), mul_one, hC_apply,
        ite_eq_right hj'_ne, ite_eq_left hj'_add, mul_neg_one, sub_eq_add_neg]
  let p : Fin n → Prop := fun i ↦ i.1 < 2 ^ r
  have hzero : ∀ i, p i → ∀ j, ¬ p j → (A * C) i j = 0 := by
    intro i hi j hj
    rw [hAC_entry]
    split_ifs with hlt
    · exact absurd hlt hj
    · simp only [A, upperSquareSubmatrix_apply, Matrix.ColFinite.toMatrix_apply,
        pascalUpperModTwo_apply_eq_ite]
      have hsub_i := equivBitIndices_subset_range_of_lt hi
      have hkj : k + j.1 = 2 ^ r + (k + (j.1 - 2 ^ r)) := by
        have : 2 ^ r ≤ j.1 := not_lt.mp hj
        omega
      have hiff :
          Finset.equivBitIndices i.1 ⊆ Finset.equivBitIndices (k + j.1) ↔
            Finset.equivBitIndices i.1 ⊆ Finset.equivBitIndices (k + (j.1 - 2 ^ r)) := by
        rw [hkj]
        simp only [Finset.subset_iff, Finset.equivBitIndices_apply, List.mem_toFinset,
          Nat.mem_bitIndices]
        refine forall_congr' fun b ↦ ?_
        by_cases hbr : b < r
        · simp [testBit_two_pow_add_of_lt hbr]
        · have hbnot : b ∉ Finset.equivBitIndices i.1 :=
            fun h ↦ hbr (Finset.mem_range.mp (hsub_i h))
          simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] at hbnot
          simp [hbnot]
      simp only [hiff, sub_self]
  have hblock := Matrix.twoBlockTriangular_det' (A * C) p hzero
  have hdetA : A.det = (A * C).det := by rw [Matrix.det_mul, hC_det, mul_one]
  rw [hdetA, hblock]
  let e₁ : Fin (2 ^ r) ≃ { i : Fin n // p i } :=
    { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, i.2⟩
      invFun := fun i ↦ ⟨i.1.1, i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hb₁ :
      ((A * C).toSquareBlockProp p).submatrix e₁ e₁ =
        upperSquareSubmatrix pascalUpperModTwo.toMatrix (2 ^ r) k := by
    ext i j
    change (A * C) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = A ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    rw [hAC_entry]
    split_ifs with hlt
    · rfl
    · exact absurd j.2 hlt
  have hdet₁ :
      ((A * C).toSquareBlockProp p).det =
        (upperSquareSubmatrix pascalUpperModTwo.toMatrix (2 ^ r) k).det := by
    rw [← Matrix.det_submatrix_equiv_self e₁, hb₁]
  let e₂ : Fin m ≃ { i : Fin n // ¬ p i } :=
    { toFun := fun i ↦ ⟨⟨2 ^ r + i.1, by omega⟩, by simp [p]⟩
      invFun := fun i ↦ ⟨i.1.1 - 2 ^ r, by have := i.2; simp only [p, not_lt] at this; omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun i ↦
        Subtype.ext (Fin.ext (by dsimp only; have := i.2; simp only [p, not_lt] at this; omega)) }
  let M₂ : Matrix (Fin m) (Fin m) ℤ := upperSquareSubmatrix pascalUpperModTwo.toMatrix m k
  have hb₂ :
      ((A * C).toSquareBlockProp fun i ↦ ¬ p i).submatrix e₂ e₂ =
        Matrix.of fun i j : Fin m ↦
          (-1 : ℤ) ^ (if (k + j.1).testBit r then 1 else 0) * M₂ i j := by
    ext i j
    change (A * C) ⟨2 ^ r + i.1, by omega⟩ ⟨2 ^ r + j.1, by omega⟩ =
      (-1 : ℤ) ^ (if (k + j.1).testBit r then 1 else 0) * M₂ i j
    have hnot : ¬ (⟨2 ^ r + j.1, by omega⟩ : Fin n).1 < 2 ^ r := by simp
    rw [hAC_entry, dite_eq_right hnot]
    dsimp only [A, M₂]
    simp only [upperSquareSubmatrix_apply, Matrix.ColFinite.toMatrix_apply]
    rw [Nat.add_sub_cancel_left, show k + (2 ^ r + j.1) = 2 ^ r + (k + j.1) by omega]
    exact pascalUpperModTwo_two_pow_step (lt_trans i.2 hm)
  have hdet₂ :
      ((A * C).toSquareBlockProp fun i ↦ ¬ p i).det =
        (∏ j : Fin m, (-1 : ℤ) ^ (if (k + j.1).testBit r then 1 else 0)) * M₂.det := by
    rw [← Matrix.det_submatrix_equiv_self e₂, hb₂, Matrix.det_mul_row _ M₂]
  rw [hdet₁, hdet₂, mul_assoc]

/-- Every upper square `n × n` submatrix `M₁^{(n, k)}` has determinant `1` or `-1`. -/
theorem det_upperSquareSubmatrix_pascalUpperModTwo (n k : ℕ) :
    (upperSquareSubmatrix pascalUpperModTwo.toMatrix n k).det = 1 ∨
      (upperSquareSubmatrix pascalUpperModTwo.toMatrix n k).det = -1 := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl Matrix.det_fin_zero
    · let r := Nat.log 2 n
      have hle : 2 ^ r ≤ n := Nat.pow_log_le_self 2 hn.ne'
      have hlt : n < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) n
      let m := n - 2 ^ r
      have hm_lt : m < 2 ^ r := by
        rw [pow_succ'] at hlt
        omega
      have hn_eq : n = 2 ^ r + m := by omega
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · have hn2r : n = 2 ^ r := by omega
        rw [hn2r]
        exact det_upperSquareSubmatrix_pascalUpperModTwo_two_pow r k
      · have hm_lt_n : m < n := by omega
        rw [hn_eq, upperSquareSubmatrix_pascalUpperModTwo_step_det r m k hm_lt]
        have h1 := det_upperSquareSubmatrix_pascalUpperModTwo_two_pow r k
        have h2 :
            (∏ j : Fin m, (-1 : ℤ) ^ (if (k + j.1).testBit r then 1 else 0)) = 1 ∨
              (∏ j : Fin m, (-1 : ℤ) ^ (if (k + j.1).testBit r then 1 else 0)) = -1 := by
          rw [Finset.prod_pow_eq_pow_sum]
          exact neg_one_pow_eq_or _ _
        have h3 := ih m hm_lt_n k
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
        all_goals rw [h1, h2, h3]; decide

private theorem exists_perm_odd_choose_upperSquare (n k : ℕ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, Odd ((k + i.1).choose (σ i).1) := by
  classical
  let M : Matrix (Fin n) (Fin n) ℤ := upperSquareSubmatrix pascalUpperModTwo.toMatrix n k
  have hdet : M.det ≠ 0 := by
    rcases det_upperSquareSubmatrix_pascalUpperModTwo n k with h | h <;> simp [M, h]
  rw [Matrix.det_apply] at hdet
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨σ, fun i ↦ ?_⟩
  have hprod : (∏ x : Fin n, M (σ x) x) ≠ 0 := by
    intro h
    rw [h, smul_zero] at hσ
    exact hσ rfl
  have hi : M (σ i) i ≠ 0 := Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  change (((k + i.1).choose (σ i).1 % 2 : ℕ) : ℤ) ≠ 0 at hi
  rw [← Nat.not_even_iff_odd, Nat.even_iff]
  intro hev
  exact hi (by simp [hev])

/-- Binary sum-of-digits inequality `∑_{i < n} s₂(i) ≤ ∑_{i < n} s₂(i + k)` for all `n, k ≥ 0`. -/
theorem sum_popcount_le_sum_popcount_add (n k : ℕ) :
    ∑ i ∈ Finset.range n, i.popcount ≤ ∑ i ∈ Finset.range n, (i + k).popcount := by
  obtain ⟨σ, hσ⟩ := exists_perm_odd_choose_upperSquare n k
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  calc
    ∑ i : Fin n, i.1.popcount
      = ∑ i : Fin n, (σ i).1.popcount :=
        (Equiv.sum_comp σ fun j : Fin n ↦ j.1.popcount).symm
    _ ≤ ∑ i : Fin n, (i.1 + k).popcount := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [add_comm i.1 k]
        exact popcount_le_of_odd_choose (hσ i)

private theorem sum_popcount_lt_sum_popcount_add {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range n, i.popcount < ∑ i ∈ Finset.range n, (i + k).popcount := by
  refine lt_of_le_of_ne (sum_popcount_le_sum_popcount_add n k) ?_
  intro heq
  obtain ⟨σ, hσ⟩ := exists_perm_odd_choose_upperSquare n k
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
    ← Equiv.sum_comp σ fun j : Fin n ↦ j.1.popcount] at heq
  have hforall : ∀ i ∈ (Finset.univ : Finset (Fin n)), (σ i).1.popcount = (i.1 + k).popcount :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ by
      rw [add_comm i.1 k]
      exact popcount_le_of_odd_choose (hσ i)).mp heq
  let i₀ : Fin n := σ.symm ⟨0, hn⟩
  have h0 := hforall i₀ (Finset.mem_univ _)
  simp only [i₀, Equiv.apply_symm_apply, Nat.popcount_zero] at h0
  have hsum0 : i₀.1 + k = 0 := Nat.popcount_eq_zero_iff.mp h0.symm
  omega

private theorem prod_zpow_range {q : ℚ} (hq : q ≠ 0) (f : ℕ → ℤ) (n : ℕ) :
    (∏ i ∈ Finset.range n, q ^ f i) = q ^ (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, zpow_add₀ hq]

private theorem det_upperSquareSubmatrix_pascalUpperModTwoFamily_rat (n k : ℕ)
    {a : ℤ} (ha : a ≠ 0) :
    ((upperSquareSubmatrix (pascalUpperModTwoFamily a).toMatrix n k).map Int.cast).det =
      ∏ i ∈ Finset.range n, (a : ℚ) ^ (((i + k).popcount : ℤ) - (i.popcount : ℤ)) ∨
      ((upperSquareSubmatrix (pascalUpperModTwoFamily a).toMatrix n k).map Int.cast).det =
        - ∏ i ∈ Finset.range n, (a : ℚ) ^ (((i + k).popcount : ℤ) - (i.popcount : ℤ)) := by
  let q : ℚ := (a : ℚ)
  have hq : q ≠ 0 := Int.cast_ne_zero.mpr ha
  let B : Matrix (Fin n) (Fin n) ℤ := upperSquareSubmatrix pascalUpperModTwo.toMatrix n k
  let BQ : Matrix (Fin n) (Fin n) ℚ := B.map Int.cast
  let M : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j : Fin n ↦ q ^ ((k + j.1).popcount : ℤ) * BQ i j
  have hmat :
      (upperSquareSubmatrix (pascalUpperModTwoFamily a).toMatrix n k).map Int.cast =
        Matrix.of fun i j : Fin n ↦ q ^ (-(i.1.popcount : ℤ)) * M i j := by
    ext i j
    simp only [Matrix.map_apply, upperSquareSubmatrix_apply, Matrix.ColFinite.toMatrix_apply,
      pascalUpperModTwoFamily_apply, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Matrix.of_apply, M, q]
    change (((k + j.1).choose i.1 % 2 : ℕ) : ℚ) * (a : ℚ) ^ ((k + j.1).popcount - i.1.popcount) =
      (a : ℚ) ^ (-(i.1.popcount : ℤ)) *
        ((a : ℚ) ^ ((k + j.1).popcount : ℤ) * (((k + j.1).choose i.1 % 2 : ℕ) : ℚ))
    by_cases hodd : Odd ((k + j.1).choose i.1)
    · have hle : i.1.popcount ≤ (k + j.1).popcount := popcount_le_of_odd_choose hodd
      have hsub :
          (((k + j.1).popcount - i.1.popcount : ℕ) : ℤ) =
            ((k + j.1).popcount : ℤ) - (i.1.popcount : ℤ) :=
        Int.ofNat_sub hle
      rw [← zpow_natCast (a : ℚ) ((k + j.1).popcount - i.1.popcount), hsub,
        sub_eq_add_neg, zpow_add₀ hq]
      ring
    · have hev : (k + j.1).choose i.1 % 2 = 0 :=
        Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)
      simp [hev]
  have hdet_eq :
      ((upperSquareSubmatrix (pascalUpperModTwoFamily a).toMatrix n k).map Int.cast).det =
        (∏ i ∈ Finset.range n, q ^ (((i + k).popcount : ℤ) - (i.popcount : ℤ))) * BQ.det := by
    rw [hmat, Matrix.det_mul_column _ M, Matrix.det_mul_row _ BQ]
    have hprod :
        (∏ i : Fin n, q ^ (-(i.1.popcount : ℤ))) * (∏ i : Fin n, q ^ ((k + i.1).popcount : ℤ)) =
          ∏ i ∈ Finset.range n, q ^ (((i + k).popcount : ℤ) - (i.popcount : ℤ)) := by
      rw [← Finset.prod_mul_distrib, ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← zpow_add₀ hq, add_comm k i.1, neg_add_eq_sub]
    rw [← mul_assoc, hprod]
  have hBQ_det : BQ.det = 1 ∨ BQ.det = -1 := by
    change (B.map (Int.cast : ℤ → ℚ)).det = 1 ∨ (B.map (Int.cast : ℤ → ℚ)).det = -1
    rw [← Int.cast_det B]
    rcases det_upperSquareSubmatrix_pascalUpperModTwo n k with h | h <;> simp [B, h]
  rcases hBQ_det with h | h <;> simp [hdet_eq, h, q]

/-- Determinant of the upper square `n × n` submatrix `M₁^{(n, k)}(a)` over `ℚ` for `a ≠ 0`. -/
theorem det_upperSquareSubmatrix_pascalUpperModTwoFamily (n k : ℕ) {a : ℤ} (ha : a ≠ 0) :
    ((upperSquareSubmatrix (pascalUpperModTwoFamily a).toMatrix n k).map Int.cast).det =
      ∏ i ∈ Finset.range n, (a : ℚ) ^ (((i + k).popcount : ℤ) - (i.popcount : ℤ)) ∨
      ((upperSquareSubmatrix (pascalUpperModTwoFamily a).toMatrix n k).map Int.cast).det =
        - ∏ i ∈ Finset.range n, (a : ℚ) ^ (((i + k).popcount : ℤ) - (i.popcount : ℤ)) :=
  det_upperSquareSubmatrix_pascalUpperModTwoFamily_rat n k ha

/-- Determinant of the upper square `n × n` submatrix `M₁^{(n, k)}(a)` over `ℤ`. -/
theorem det_upperSquareSubmatrix_pascalUpperModTwoFamily_int (n k : ℕ) (a : ℤ) :
    (upperSquareSubmatrix (pascalUpperModTwoFamily a).toMatrix n k).det =
      a ^ (∑ i ∈ Finset.range n, (i + k).popcount - ∑ i ∈ Finset.range n, i.popcount) ∨
      (upperSquareSubmatrix (pascalUpperModTwoFamily a).toMatrix n k).det =
        - a ^ (∑ i ∈ Finset.range n, (i + k).popcount - ∑ i ∈ Finset.range n, i.popcount) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne k 0 with rfl | hk
    · have h1 : upperSquareSubmatrix (pascalUpperModTwoFamily 0).toMatrix n 0 = 1 := by
        ext i j
        simp only [upperSquareSubmatrix_apply, Matrix.ColFinite.toMatrix_apply,
          pascalUpperModTwoFamily_zero, Nat.zero_add]
        by_cases hij : i = j
        · subst hij
          simp
        · rw [Matrix.ColFinite.one_apply_ne (Fin.val_ne_of_ne hij), Matrix.one_apply_ne hij]
      rw [h1, Matrix.det_one]
      simp
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hrow :
            ∀ j : Fin n,
              upperSquareSubmatrix (pascalUpperModTwoFamily 0).toMatrix n k ⟨0, hn⟩ j = 0 := by
          intro j
          have hne : (0 : ℕ) ≠ k + j.1 := by omega
          simp [Matrix.ColFinite.one_apply_ne hne]
        have hdet0 :
            (upperSquareSubmatrix (pascalUpperModTwoFamily 0).toMatrix n k).det = 0 :=
          Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn⟩ hrow
        have hlt := sum_popcount_lt_sum_popcount_add hn (Nat.pos_of_ne_zero hk)
        have hexp :
            ∑ i ∈ Finset.range n, (i + k).popcount - ∑ i ∈ Finset.range n, i.popcount ≠ 0 := by
          omega
        rw [hdet0, zero_pow hexp]
        simp
  · have hrat := det_upperSquareSubmatrix_pascalUpperModTwoFamily_rat n k ha
    have hq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hle := sum_popcount_le_sum_popcount_add n k
    have hpow :
        (∏ i ∈ Finset.range n, (a : ℚ) ^ (((i + k).popcount : ℤ) - (i.popcount : ℤ))) =
          ((a ^ (∑ i ∈ Finset.range n, (i + k).popcount -
            ∑ i ∈ Finset.range n, i.popcount) : ℤ) : ℚ) := by
      rw [prod_zpow_range hq, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
        ← Int.ofNat_sub hle, zpow_natCast, Int.cast_pow]
    rw [hpow, ← Int.cast_det] at hrat
    rcases hrat with h | h
    · exact Or.inl (Int.cast_injective h)
    · rw [← Int.cast_neg] at h
      exact Or.inr (Int.cast_injective h)

end SubmatrixDeterminants

/-! ### 4. Dyadic column reflection between M₂ and M₁ -/

section ColumnReflection

/-- Entrywise dyadic column reflection between `M₂` and `M₁`: for all `i, j < 2 ^ n`,
`[M₂]_{i, j} = [M₁]_{i, 2 ^ n - 1 - j}`. -/
theorem pascalSymmModTwo_eq_pascalUpperModTwo_colRev {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    pascalSymmModTwo i j = pascalUpperModTwo i (2 ^ n - 1 - j) := by
  rw [pascalSymmModTwo_apply_eq_ite, pascalUpperModTwo_apply_eq_ite]
  have hsub_i := equivBitIndices_subset_range_of_lt hi
  have hsub_j : Finset.equivBitIndices j ⊆ Finset.equivBitIndices (2 ^ n - 1) := by
    rw [Finset.equivBitIndices_two_pow_sub_one]
    exact equivBitIndices_subset_range_of_lt hj
  have hrev :
      Finset.equivBitIndices (2 ^ n - 1 - j) = Finset.range n \ Finset.equivBitIndices j := by
    rw [equivBitIndices_sub_of_subset hsub_j, Finset.equivBitIndices_two_pow_sub_one]
  simp only [hrev, Finset.subset_sdiff, hsub_i, true_and]

/-- Matrix-level dyadic column reflection: `M₂^{(2^n)}` is obtained from `M₁^{(2^n)}` by
reversing the column order. -/
theorem principalSubmatrix_pascalSymmModTwo_eq_submatrix_rev (n : ℕ) :
    principalSubmatrix pascalSymmModTwo (2 ^ n) =
      (principalSubmatrix pascalUpperModTwo.toMatrix (2 ^ n)).submatrix id Fin.rev := by
  ext i j
  simp only [principalSubmatrix_apply, Matrix.submatrix_apply, id_eq,
    Matrix.ColFinite.toMatrix_apply, Fin.val_rev]
  rw [show 2 ^ n - (j.1 + 1) = 2 ^ n - 1 - j.1 by omega]
  exact pascalSymmModTwo_eq_pascalUpperModTwo_colRev i.2 j.2

end ColumnReflection

end Papers.arxiv_2502_01343
