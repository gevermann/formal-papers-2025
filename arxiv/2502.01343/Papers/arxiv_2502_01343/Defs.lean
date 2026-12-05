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

public import PaperLib.Combinatorics.CatalanCongruence.DyadicValuation
public import PaperLib.Data.Nat.Popcount
public import PaperLib.LinearAlgebra.ColFiniteMatrix.Ring
public import PaperLib.RingTheory.LaurentSeries.ContinuedFraction
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.Algebra.BigOperators.Fin

/-!
# Core Definitions for Pure and Modulo-2 Pascal and Catalan Hankel Matrices

Foundational definitions and entry-level APIs for Roswitha Hofer's preprint
`arXiv:2502.01343` (*A note on matrices over $\mathbb{Z}$ with entries stemming from binomial
coefficients and from Catalan numbers once pure and once taken modulo $2$*):

1. **Submatrix extraction & infinite matrix multiplication**:
   `upperSubmatrix` ($C^{(n, m, k)}$), `upperSquareSubmatrix` ($C^{(n, k)}$),
   `principalSubmatrix` ($C^{(n)}$), and `rowColMul` for multiplying an arbitrary
   $(\mathbb{N}_0 \times \mathbb{N}_0)$-matrix on the right by a column-finite matrix.
2. **Pascal matrices and modulo-2 Pascal matrices**:
   `pascalUpper` ($P_1$), `pascalSymm` ($P_2$), `pascalUpperFamily` ($P_1(a)$),
   `pascalUpperModTwo` ($M_1$), `pascalSymmModTwo` ($M_2$), `pascalUpperModTwoFamily` ($M_1(a)$),
   and the Thue–Morse parity sequence `thueMorse` ($t_i = s_2(i) \bmod 2$).
3. **Catalan Hankel matrices, paperfolding sequence, and formal Laurent series**:
   `catalanSignedSeq` ($c_{2k} = (-1)^k C_k, c_{2k+1} = 0$), `catalanSignedModTwoSeq`
   ($c_k \bmod 2$), `catalanHankel` ($H_1$), `catalanHankelModTwo` ($H_2$), the recursive
   paperfolding words `paperfoldWord` and sequence `paperfoldSeq` ($(s_i)_{i \ge 1}$), and the
   formal Laurent series `laurentSeriesPure` ($\mathcal{L}_1$) and `laurentSeriesModTwo`
   ($\mathcal{L}_2$) in $\mathbb{Q}((X^{-1}))$.
4. **Bitwise binomial helpers**:
   `odd_choose_iff_equivBitIndices_subset`, `popcount_le_of_odd_choose`, and
   `equivBitIndices_sub_of_subset` linking odd binomial coefficients to binary support inclusions.

## Main declarations

* `Papers.arxiv_2502_01343.upperSubmatrix`, `Papers.arxiv_2502_01343.upperSquareSubmatrix`,
  `Papers.arxiv_2502_01343.principalSubmatrix`, `Papers.arxiv_2502_01343.rowColMul`
* `Papers.arxiv_2502_01343.pascalUpper`, `Papers.arxiv_2502_01343.pascalSymm`,
  `Papers.arxiv_2502_01343.pascalUpperFamily`,
  `Papers.arxiv_2502_01343.pascalUpperModTwo`,
  `Papers.arxiv_2502_01343.pascalSymmModTwo`,
  `Papers.arxiv_2502_01343.pascalUpperModTwoFamily`,
  `Papers.arxiv_2502_01343.thueMorse`
* `Papers.arxiv_2502_01343.catalanSignedSeq`,
  `Papers.arxiv_2502_01343.catalanSignedModTwoSeq`,
  `Papers.arxiv_2502_01343.catalanHankel`,
  `Papers.arxiv_2502_01343.catalanHankelModTwo`
* `Papers.arxiv_2502_01343.paperfoldWord`, `Papers.arxiv_2502_01343.paperfoldSeq`,
  `Papers.arxiv_2502_01343.seriesFromNegPowers`,
  `Papers.arxiv_2502_01343.laurentSeriesPure`,
  `Papers.arxiv_2502_01343.laurentSeriesModTwo`

## Source correspondence

* `Hofer.tex` (`arXiv:2502.01343`):
  - Section 1 (line 66): submatrices $C^{(n, m, k)}, C^{(n, k)}, C^{(n)}$.
  - Section 2 (lines 74–105, 155): $P_1, P_2, P_1(a), M_1, M_2, M_1(a), t_i$.
  - Section 3 (lines 209–215, 259–263): $c_k, H_1, H_2, \mathcal{L}_1, \mathcal{L}_2, w_i, s_i$.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Proposition 1).
-/

@[expose] public section

namespace Papers.arxiv_2502_01343

/-! ### 1. Submatrices and infinite matrix multiplication -/

section Submatrices

variable {R : Type*}

/-- Upper `n × m` submatrix `C^{(n, m, k)}` of an `(ℕ × ℕ)`-matrix `C` starting at column `k`,
with `(i, j)`-entry `C i (k + j)` for `0 ≤ i < n` and `0 ≤ j < m`. -/
def upperSubmatrix (C : Matrix ℕ ℕ R) (n m k : ℕ) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j ↦ C i.1 (k + j.1)

/-- Definitional formula for `upperSubmatrix`. -/
theorem upperSubmatrix_def (C : Matrix ℕ ℕ R) (n m k : ℕ) :
    upperSubmatrix C n m k = Matrix.of fun i j ↦ C i.1 (k + j.1) := rfl

/-- Entry evaluation of `upperSubmatrix`. -/
@[simp, grind =]
theorem upperSubmatrix_apply (C : Matrix ℕ ℕ R) (n m k : ℕ) (i : Fin n) (j : Fin m) :
    upperSubmatrix C n m k i j = C i.1 (k + j.1) := rfl

/-- Square upper `n × n` submatrix `C^{(n, k)} = C^{(n, n, k)}` starting at column `k`. -/
def upperSquareSubmatrix (C : Matrix ℕ ℕ R) (n k : ℕ) : Matrix (Fin n) (Fin n) R :=
  upperSubmatrix C n n k

/-- Definitional formula for `upperSquareSubmatrix`. -/
theorem upperSquareSubmatrix_def (C : Matrix ℕ ℕ R) (n k : ℕ) :
    upperSquareSubmatrix C n k = upperSubmatrix C n n k := rfl

/-- Entry evaluation of `upperSquareSubmatrix`. -/
@[simp, grind =]
theorem upperSquareSubmatrix_apply (C : Matrix ℕ ℕ R) (n k : ℕ) (i j : Fin n) :
    upperSquareSubmatrix C n k i j = C i.1 (k + j.1) := rfl

/-- Principal upper-left `n × n` submatrix `C^{(n)} = C^{(n, n, 0)}` of `C`. -/
def principalSubmatrix (C : Matrix ℕ ℕ R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  upperSubmatrix C n n 0

/-- Definitional formula for `principalSubmatrix`. -/
theorem principalSubmatrix_def (C : Matrix ℕ ℕ R) (n : ℕ) :
    principalSubmatrix C n = upperSubmatrix C n n 0 := rfl

/-- Entry evaluation of `principalSubmatrix`. -/
@[simp, grind =]
theorem principalSubmatrix_apply (C : Matrix ℕ ℕ R) (n : ℕ) (i j : Fin n) :
    principalSubmatrix C n i j = C i.1 j.1 := by
  simp [principalSubmatrix_def]

end Submatrices

section RowColMul

variable {R : Type*} [Ring R]

/-- Product `A * B` of an arbitrary `(ℕ × ℕ)`-matrix `A` and a column-finite matrix
`B : Matrix.ColFinite ℕ R`, defined entrywise by `(A * B)_{i, j} = ∑ᶠ k, A_{i, k} B_{k, j}`. -/
noncomputable def rowColMul (A : Matrix ℕ ℕ R) (B : Matrix.ColFinite ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ ∑ᶠ k : ℕ, A i k * B k j

/-- Definitional formula for `rowColMul`. -/
theorem rowColMul_def (A : Matrix ℕ ℕ R) (B : Matrix.ColFinite ℕ R) :
    rowColMul A B = Matrix.of fun i j ↦ ∑ᶠ k : ℕ, A i k * B k j := rfl

/-- Entry evaluation of `rowColMul`. -/
@[simp, grind =]
theorem rowColMul_apply (A : Matrix ℕ ℕ R) (B : Matrix.ColFinite ℕ R) (i j : ℕ) :
    rowColMul A B i j = ∑ᶠ k : ℕ, A i k * B k j := rfl

/-- Finite-sum reduction of `rowColMul` whenever column `j` of `B` is supported in `s`. -/
theorem rowColMul_apply_eq_sum_finset (A : Matrix ℕ ℕ R) (B : Matrix.ColFinite ℕ R)
    (i j : ℕ) {s : Finset ℕ} (hs : ∀ k : ℕ, B k j ≠ 0 → k ∈ s) :
    rowColMul A B i j = ∑ k ∈ s, A i k * B k j := by
  rw [rowColMul_apply, finsum_eq_sum_of_support_subset]
  exact fun k hk ↦ hs k fun h0 ↦ hk (by simp [h0])

end RowColMul

/-! ### 2. Bitwise binomial helpers -/

section BitwiseHelpers

private theorem land_eq_self_iff_equivBitIndices_subset {i j : ℕ} :
    i &&& j = i ↔ Finset.equivBitIndices i ⊆ Finset.equivBitIndices j := by
  rw [Finset.subset_iff]
  simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices,
    Nat.eq_iff_testBit_eq, Nat.testBit_and]
  refine forall_congr' fun k ↦ ?_
  cases i.testBit k <;> cases j.testBit k <;> simp

private theorem land_sub_eq_zero_and_support {i j : ℕ}
    (hij : Finset.equivBitIndices i ⊆ Finset.equivBitIndices j) :
    i &&& (j - i) = 0 ∧
      Finset.equivBitIndices (j - i) = Finset.equivBitIndices j \ Finset.equivBitIndices i := by
  set s : Finset ℕ := Finset.equivBitIndices j \ Finset.equivBitIndices i
  set d : ℕ := Finset.equivBitIndices.symm s
  have hdisj : Disjoint (Finset.equivBitIndices i) (Finset.equivBitIndices d) := by
    rw [Equiv.apply_symm_apply]
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.inter_sdiff_self _ _)
  have hland : i &&& d = 0 := Nat.disjoint_equivBitIndices_iff.mp hdisj
  have hadd : i + d = j := by
    rw [Nat.add_eq_lor_iff.mpr hland]
    apply Finset.equivBitIndices.injective
    rw [Finset.equivBitIndices_lor, Equiv.apply_symm_apply, Finset.union_sdiff_of_subset hij]
  have hd_eq : d = j - i := by omega
  rw [← hd_eq]
  exact ⟨hland, Equiv.apply_symm_apply _ s⟩

/-- A binomial coefficient `j.choose i` is odd if and only if `i ≤ j` and the binary `1`-bit
support of `i` is contained in that of `j`. -/
theorem odd_choose_iff_equivBitIndices_subset {i j : ℕ} :
    Odd (j.choose i) ↔ i ≤ j ∧ Finset.equivBitIndices i ⊆ Finset.equivBitIndices j := by
  constructor
  · intro hodd
    have hij : i ≤ j := by
      by_contra hlt
      rw [Nat.choose_eq_zero_of_lt (not_le.mp hlt)] at hodd
      exact Nat.not_odd_zero hodd
    have hadd : Odd ((i + (j - i)).choose i) := by
      rwa [Nat.add_sub_cancel' hij]
    have hland0 : i &&& (j - i) = 0 := Nat.odd_choose_add_iff_land_eq_zero.mp hadd
    have hunion : Finset.equivBitIndices i ∪ Finset.equivBitIndices (j - i) =
        Finset.equivBitIndices j := by
      rw [← Finset.equivBitIndices_lor, ← Nat.add_eq_lor_iff.mpr hland0, Nat.add_sub_cancel' hij]
    exact ⟨hij, hunion ▸ Finset.subset_union_left⟩
  · rintro ⟨hij, hsub⟩
    have hland0 : i &&& (j - i) = 0 := (land_sub_eq_zero_and_support hsub).1
    have hodd := Nat.odd_choose_add_iff_land_eq_zero.mpr hland0
    rwa [Nat.add_sub_cancel' hij] at hodd

/-- Whenever `j.choose i` is odd, `i.popcount ≤ j.popcount`. -/
theorem popcount_le_of_odd_choose {i j : ℕ} (h : Odd (j.choose i)) :
    i.popcount ≤ j.popcount := by
  rw [Nat.popcount_def, Nat.popcount_def]
  exact Finset.card_le_card (odd_choose_iff_equivBitIndices_subset.mp h).2

/-- Whenever `Finset.equivBitIndices i ⊆ Finset.equivBitIndices j`, the binary support of
`j - i` equals the set difference `Finset.equivBitIndices j \ Finset.equivBitIndices i`. -/
theorem equivBitIndices_sub_of_subset {i j : ℕ}
    (hij : Finset.equivBitIndices i ⊆ Finset.equivBitIndices j) :
    Finset.equivBitIndices (j - i) = Finset.equivBitIndices j \ Finset.equivBitIndices i :=
  (land_sub_eq_zero_and_support hij).2

end BitwiseHelpers

/-! ### 3. Pure and modulo-2 Pascal matrices -/

section PascalMatrices

/-- Every upper-triangular `(ℕ × ℕ)`-matrix over `ℤ` is column-finite. -/
theorem upperTriangular_isColFinite (f : ℕ → ℕ → ℤ)
    (hf : ∀ i j : ℕ, j < i → f i j = 0) :
    (Matrix.of f).IsColFinite := by
  intro j
  refine (Finset.range (j + 1)).finite_toSet.subset fun i hi ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hle
  exact hi (by simp [Matrix.of_apply, hf i j (Nat.not_lt.mp hle)])

/-- Upper-triangular Pascal matrix `P₁ = (binom(j, i))_{i, j ≥ 0}` over `ℤ`. -/
def pascalUpper : Matrix.ColFinite ℕ ℤ :=
  ⟨Matrix.of fun i j ↦ (Nat.choose j i : ℤ),
    upperTriangular_isColFinite _ fun _ _ hij ↦ by simp [Nat.choose_eq_zero_of_lt hij]⟩

/-- Definitional formula for `pascalUpper`. -/
theorem pascalUpper_def :
    pascalUpper = ⟨Matrix.of fun i j ↦ (Nat.choose j i : ℤ),
      upperTriangular_isColFinite _ fun _ _ hij ↦ by simp [Nat.choose_eq_zero_of_lt hij]⟩ := rfl

/-- Entry evaluation of `pascalUpper`. -/
@[simp, grind =]
theorem pascalUpper_apply (i j : ℕ) : pascalUpper i j = (Nat.choose j i : ℤ) := rfl

/-- Symmetric Pascal matrix `P₂ = (binom(j + i, i))_{i, j ≥ 0}` over `ℤ`. -/
def pascalSymm : Matrix ℕ ℕ ℤ :=
  Matrix.of fun i j ↦ (Nat.choose (j + i) i : ℤ)

/-- Definitional formula for `pascalSymm`. -/
theorem pascalSymm_def :
    pascalSymm = Matrix.of fun i j ↦ (Nat.choose (j + i) i : ℤ) := rfl

/-- Entry evaluation of `pascalSymm`. -/
@[simp, grind =]
theorem pascalSymm_apply (i j : ℕ) : pascalSymm i j = (Nat.choose (j + i) i : ℤ) := rfl

/-- Parameterized upper-triangular Pascal matrix `P₁(a)` for `a ∈ ℤ`, with `(i, j)`-entry
`binom(j, i) * a ^ (j - i)` for `a ≠ 0` and Kronecker delta `δ_{i, j}` for `a = 0`. -/
def pascalUpperFamily (a : ℤ) : Matrix.ColFinite ℕ ℤ :=
  ⟨Matrix.of fun i j ↦ (Nat.choose j i : ℤ) * a ^ (j - i),
    upperTriangular_isColFinite _ fun _ _ hij ↦ by simp [Nat.choose_eq_zero_of_lt hij]⟩

/-- Definitional formula for `pascalUpperFamily`. -/
theorem pascalUpperFamily_def (a : ℤ) :
    pascalUpperFamily a = ⟨Matrix.of fun i j ↦ (Nat.choose j i : ℤ) * a ^ (j - i),
      upperTriangular_isColFinite _ fun _ _ hij ↦ by simp [Nat.choose_eq_zero_of_lt hij]⟩ := rfl

/-- Entry evaluation of `pascalUpperFamily`. -/
@[simp, grind =]
theorem pascalUpperFamily_apply (a : ℤ) (i j : ℕ) :
    pascalUpperFamily a i j = (Nat.choose j i : ℤ) * a ^ (j - i) := rfl

/-- At `a = 0`, `pascalUpperFamily 0` equals the identity matrix `(δ_{i, j})_{i, j ≥ 0}`. -/
@[simp]
theorem pascalUpperFamily_zero : pascalUpperFamily 0 = (1 : Matrix.ColFinite ℕ ℤ) := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hpos : j - i ≠ 0 := by omega
    rw [pascalUpperFamily_apply, zero_pow hpos, mul_zero,
      Matrix.ColFinite.one_apply_ne hij.ne]
  · simp
  · rw [pascalUpperFamily_apply, Nat.choose_eq_zero_of_lt hij, Int.ofNat_zero, zero_mul,
      Matrix.ColFinite.one_apply_ne hij.ne']

/-- At `a = 1`, `pascalUpperFamily 1` equals `pascalUpper`. -/
@[simp]
theorem pascalUpperFamily_one : pascalUpperFamily 1 = pascalUpper := by
  ext i j
  simp

/-- Modulo-2 upper-triangular Pascal matrix `M₁ = (binom(j, i) mod 2)_{i, j ≥ 0}` over `ℤ`. -/
def pascalUpperModTwo : Matrix.ColFinite ℕ ℤ :=
  ⟨Matrix.of fun i j ↦ ((Nat.choose j i % 2 : ℕ) : ℤ),
    upperTriangular_isColFinite _ fun _ _ hij ↦ by simp [Nat.choose_eq_zero_of_lt hij]⟩

/-- Definitional formula for `pascalUpperModTwo`. -/
theorem pascalUpperModTwo_def :
    pascalUpperModTwo = ⟨Matrix.of fun i j ↦ ((Nat.choose j i % 2 : ℕ) : ℤ),
      upperTriangular_isColFinite _ fun _ _ hij ↦ by simp [Nat.choose_eq_zero_of_lt hij]⟩ := rfl

/-- Entry evaluation of `pascalUpperModTwo`. -/
@[simp, grind =]
theorem pascalUpperModTwo_apply (i j : ℕ) :
    pascalUpperModTwo i j = ((Nat.choose j i % 2 : ℕ) : ℤ) := rfl

/-- Modulo-2 symmetric Pascal matrix `M₂ = (binom(j + i, i) mod 2)_{i, j ≥ 0}` over `ℤ`. -/
def pascalSymmModTwo : Matrix ℕ ℕ ℤ :=
  Matrix.of fun i j ↦ ((Nat.choose (j + i) i % 2 : ℕ) : ℤ)

/-- Definitional formula for `pascalSymmModTwo`. -/
theorem pascalSymmModTwo_def :
    pascalSymmModTwo = Matrix.of fun i j ↦ ((Nat.choose (j + i) i % 2 : ℕ) : ℤ) := rfl

/-- Entry evaluation of `pascalSymmModTwo`. -/
@[simp, grind =]
theorem pascalSymmModTwo_apply (i j : ℕ) :
    pascalSymmModTwo i j = ((Nat.choose (j + i) i % 2 : ℕ) : ℤ) := rfl

/-- Parameterized modulo-2 upper-triangular Pascal matrix `M₁(a)` for `a ∈ ℤ`, with `(i, j)`-entry
`(binom(j, i) mod 2) * a ^ (s₂(j) - s₂(i))` for `a ≠ 0` and `δ_{i, j}` for `a = 0`. -/
def pascalUpperModTwoFamily (a : ℤ) : Matrix.ColFinite ℕ ℤ :=
  ⟨Matrix.of fun i j ↦ ((Nat.choose j i % 2 : ℕ) : ℤ) * a ^ (j.popcount - i.popcount),
    upperTriangular_isColFinite _ fun _ _ hij ↦ by simp [Nat.choose_eq_zero_of_lt hij]⟩

/-- Definitional formula for `pascalUpperModTwoFamily`. -/
theorem pascalUpperModTwoFamily_def (a : ℤ) :
    pascalUpperModTwoFamily a =
      ⟨Matrix.of fun i j ↦ ((Nat.choose j i % 2 : ℕ) : ℤ) * a ^ (j.popcount - i.popcount),
        upperTriangular_isColFinite _ fun _ _ hij ↦ by simp [Nat.choose_eq_zero_of_lt hij]⟩ := rfl

/-- Entry evaluation of `pascalUpperModTwoFamily`. -/
@[simp, grind =]
theorem pascalUpperModTwoFamily_apply (a : ℤ) (i j : ℕ) :
    pascalUpperModTwoFamily a i j =
      ((Nat.choose j i % 2 : ℕ) : ℤ) * a ^ (j.popcount - i.popcount) := rfl

/-- At `a = 0`, `pascalUpperModTwoFamily 0` equals the identity matrix `(δ_{i, j})_{i, j ≥ 0}`. -/
@[simp]
theorem pascalUpperModTwoFamily_zero :
    pascalUpperModTwoFamily 0 = (1 : Matrix.ColFinite ℕ ℤ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · rw [pascalUpperModTwoFamily_apply, Matrix.ColFinite.one_apply_ne hij]
    by_cases hodd : Odd (j.choose i)
    · have hsub := (odd_choose_iff_equivBitIndices_subset.mp hodd).2
      have hssub : Finset.equivBitIndices i ⊂ Finset.equivBitIndices j := by
        refine ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
        exact hij (Finset.equivBitIndices.injective heq)
      have hlt : i.popcount < j.popcount := by
        rw [Nat.popcount_def, Nat.popcount_def]
        exact Finset.card_lt_card hssub
      have hpos : j.popcount - i.popcount ≠ 0 := by omega
      rw [zero_pow hpos, mul_zero]
    · rw [Nat.not_odd_iff_even] at hodd
      have heven : j.choose i % 2 = 0 := Nat.even_iff.mp hodd
      simp [heven]

/-- At `a = 1`, `pascalUpperModTwoFamily 1` equals `pascalUpperModTwo`. -/
@[simp]
theorem pascalUpperModTwoFamily_one : pascalUpperModTwoFamily 1 = pascalUpperModTwo := by
  ext i j
  simp

/-- The `i`-th element `t_i := s₂(i) mod 2` of the Thue–Morse sequence. -/
def thueMorse (i : ℕ) : ℕ := i.popcount % 2

/-- Definitional formula for `thueMorse`. -/
theorem thueMorse_def (i : ℕ) : thueMorse i = i.popcount % 2 := rfl

/-- Entry evaluation of `thueMorse`. -/
@[simp, grind =]
theorem thueMorse_apply (i : ℕ) : thueMorse i = i.popcount % 2 := rfl

/-- Sign identity `(-1) ^ t_i = (-1) ^ s₂(i)` over `ℤ`. -/
theorem neg_one_pow_thueMorse (i : ℕ) : (-1 : ℤ) ^ thueMorse i = (-1 : ℤ) ^ i.popcount := by
  rw [thueMorse_apply]
  nth_rw 2 [← Nat.div_add_mod i.popcount 2]
  rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

end PascalMatrices

/-! ### 4. Catalan Hankel matrices, paperfolding sequence, and formal Laurent series -/

section CatalanHankelAndLaurent

/-- Alternating Catalan sequence interspersed with zeros: `c_{2k} = (-1)^k C_k` and
`c_{2k+1} = 0` for all `k ≥ 0`. -/
def catalanSignedSeq (n : ℕ) : ℤ :=
  if n % 2 = 0 then (-1 : ℤ) ^ (n / 2) * (catalan (n / 2) : ℤ) else 0

/-- Definitional formula for `catalanSignedSeq`. -/
theorem catalanSignedSeq_def (n : ℕ) :
    catalanSignedSeq n =
      if n % 2 = 0 then (-1 : ℤ) ^ (n / 2) * (catalan (n / 2) : ℤ) else 0 := rfl

/-- Evaluation of `catalanSignedSeq` at even indices `2 * k`. -/
@[simp, grind =]
theorem catalanSignedSeq_two_mul (k : ℕ) :
    catalanSignedSeq (2 * k) = (-1 : ℤ) ^ k * (catalan k : ℤ) := by
  rw [catalanSignedSeq_def]
  simp

/-- Evaluation of `catalanSignedSeq` at odd indices `2 * k + 1`. -/
@[simp, grind =]
theorem catalanSignedSeq_two_mul_add_one (k : ℕ) :
    catalanSignedSeq (2 * k + 1) = 0 := by
  rw [catalanSignedSeq_def]
  simp

/-- Modulo-2 reduction `(c_n mod 2)_{n ≥ 0}` of `catalanSignedSeq` in `ℤ`, taking values in
`{0, 1}`. -/
def catalanSignedModTwoSeq (n : ℕ) : ℤ :=
  if n % 2 = 0 then ((catalan (n / 2) % 2 : ℕ) : ℤ) else 0

/-- Definitional formula for `catalanSignedModTwoSeq`. -/
theorem catalanSignedModTwoSeq_def (n : ℕ) :
    catalanSignedModTwoSeq n =
      if n % 2 = 0 then ((catalan (n / 2) % 2 : ℕ) : ℤ) else 0 := rfl

/-- Evaluation of `catalanSignedModTwoSeq` at even indices `2 * k`. -/
@[simp, grind =]
theorem catalanSignedModTwoSeq_two_mul (k : ℕ) :
    catalanSignedModTwoSeq (2 * k) = ((catalan k % 2 : ℕ) : ℤ) := by
  rw [catalanSignedModTwoSeq_def]
  simp

/-- Evaluation of `catalanSignedModTwoSeq` at odd indices `2 * k + 1`. -/
@[simp, grind =]
theorem catalanSignedModTwoSeq_two_mul_add_one (k : ℕ) :
    catalanSignedModTwoSeq (2 * k + 1) = 0 := by
  rw [catalanSignedModTwoSeq_def]
  simp

/-- `catalanSignedModTwoSeq n` agrees with the nonnegative remainder `catalanSignedSeq n % 2` in
`ℤ`. -/
theorem catalanSignedModTwoSeq_eq_emod (n : ℕ) :
    catalanSignedModTwoSeq n = catalanSignedSeq n % 2 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, catalanSignedModTwoSeq_two_mul, catalanSignedSeq_two_mul]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [← two_mul, pow_mul]
    · simp only [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_mul]
      omega
  · simp

/-- Pure Catalan Hankel matrix `H₁ = (c_{i + j})_{i, j ≥ 0}` over `ℤ`. -/
def catalanHankel : Matrix ℕ ℕ ℤ :=
  Matrix.of fun i j ↦ catalanSignedSeq (i + j)

/-- Definitional formula for `catalanHankel`. -/
theorem catalanHankel_def :
    catalanHankel = Matrix.of fun i j ↦ catalanSignedSeq (i + j) := rfl

/-- Entry evaluation of `catalanHankel`. -/
@[simp, grind =]
theorem catalanHankel_apply (i j : ℕ) : catalanHankel i j = catalanSignedSeq (i + j) := rfl

/-- Modulo-2 Catalan Hankel matrix `H₂ = (c_{i + j} mod 2)_{i, j ≥ 0}` over `ℤ`. -/
def catalanHankelModTwo : Matrix ℕ ℕ ℤ :=
  Matrix.of fun i j ↦ catalanSignedModTwoSeq (i + j)

/-- Definitional formula for `catalanHankelModTwo`. -/
theorem catalanHankelModTwo_def :
    catalanHankelModTwo = Matrix.of fun i j ↦ catalanSignedModTwoSeq (i + j) := rfl

/-- Entry evaluation of `catalanHankelModTwo`. -/
@[simp, grind =]
theorem catalanHankelModTwo_apply (i j : ℕ) :
    catalanHankelModTwo i j = catalanSignedModTwoSeq (i + j) := rfl

/-- Finite paperfolding words `w_i` over `{1, -1}` defined by `w_0 = []`, `w_1 = [1]`, and
`w_{i+1} = w_i ++ [-1] ++ (-w_i^R)` for `i ≥ 1`. -/
def paperfoldWord : ℕ → List ℤ
  | 0 => []
  | 1 => [1]
  | i + 2 => paperfoldWord (i + 1) ++ [-1] ++ (paperfoldWord (i + 1)).reverse.map (- ·)

/-- Base case `w_1 = [1]` of `paperfoldWord`. -/
@[simp, grind =]
theorem paperfoldWord_one : paperfoldWord 1 = [1] := rfl

/-- Recursive step `w_{i+1} = w_i ++ [-1] ++ (-w_i^R)` for `i ≥ 1`. -/
theorem paperfoldWord_succ {i : ℕ} (hi : 1 ≤ i) :
    paperfoldWord (i + 1) = paperfoldWord i ++ [-1] ++ (paperfoldWord i).reverse.map (- ·) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

/-- Length of `paperfoldWord i` is `2 ^ i - 1` for all `i ≥ 0`. -/
@[simp]
theorem length_paperfoldWord (i : ℕ) : (paperfoldWord i).length = 2 ^ i - 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases i with
    | zero => rfl
    | succ k =>
      rw [paperfoldWord_succ (by omega), List.length_append, List.length_append,
        List.length_map, List.length_reverse, ih]
      simp only [List.length_cons, List.length_nil]
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [pow_succ']
      omega

/-- Prefix stabilization: for `1 ≤ i ≤ j` and `k < 2 ^ i - 1`, `(w_j)[k] = (w_i)[k]`. -/
theorem paperfoldWord_getElem_eq {i j k : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hk : k < (paperfoldWord i).length) :
    (paperfoldWord j)[k]'(lt_of_lt_of_le hk (by
      rw [length_paperfoldWord, length_paperfoldWord]
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hij) 1)) =
      (paperfoldWord i)[k]'hk := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ m him ih =>
    have hm : 1 ≤ m := le_trans hi him
    have hlt_m : k < (paperfoldWord m).length := by
      rw [length_paperfoldWord] at hk ⊢
      exact lt_of_lt_of_le hk (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) him) 1)
    have hstep : (paperfoldWord (m + 1))[k]'(by
        rw [length_paperfoldWord]
        rw [length_paperfoldWord] at hlt_m
        have hpow : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega) = (paperfoldWord m)[k]'hlt_m := by
      simp only [paperfoldWord_succ hm, List.append_assoc]
      exact List.getElem_append_left hlt_m
    exact hstep.trans ih

/-- The paperfolding sequence `(s_n)_{n ≥ 1}` defined as the limit `lim_{i → ∞} w_i`, returning
`s_n ∈ {1, -1}` for `n ≥ 1` (and `1` at the unused index `n = 0`). -/
def paperfoldSeq (n : ℕ) : ℤ :=
  (paperfoldWord n)[n - 1]?.getD 1

/-- Definitional formula for `paperfoldSeq`. -/
theorem paperfoldSeq_def (n : ℕ) :
    paperfoldSeq n = (paperfoldWord n)[n - 1]?.getD 1 := rfl

/-- For `1 ≤ i` and `1 ≤ n ≤ 2 ^ i - 1`, `paperfoldSeq n` equals `(w_i)[n - 1]`. -/
theorem paperfoldSeq_eq_getElem {i n : ℕ} (hi : 1 ≤ i) (hn1 : 1 ≤ n)
    (hni : n - 1 < (paperfoldWord i).length) :
    paperfoldSeq n = (paperfoldWord i)[n - 1]'hni := by
  rw [paperfoldSeq_def]
  have hn_lt : n - 1 < (paperfoldWord n).length := by
    rw [length_paperfoldWord]
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  rw [List.getElem?_eq_getElem hn_lt, Option.getD_some]
  rcases le_total n i with hle | hle
  · exact (paperfoldWord_getElem_eq hn1 hle hn_lt).symm
  · exact paperfoldWord_getElem_eq hi hle hni

private theorem isPWO_Ici_int (b : ℤ) : (Set.Ici b).IsPWO := by
  have h : Set.Ici b = (fun n : ℕ ↦ b + (n : ℤ)) '' Set.univ := by
    ext k
    simp only [Set.mem_Ici, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun hk ↦ ⟨(k - b).toNat, by omega⟩, fun ⟨n, hn⟩ ↦ by omega⟩
  rw [h]
  exact (Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone fun _ _ _ ↦ by omega

/-- Formal Laurent series `∑_{k ≥ 0} b_k X^{-k-1}` in `ℚ((X^{-1}))` associated to a coefficient
sequence `b : ℕ → ℚ`, where `HahnSeries.single 1 1` plays the role of `X^{-1}`. -/
noncomputable def seriesFromNegPowers (b : ℕ → ℚ) : LaurentSeries ℚ where
  coeff m := if 1 ≤ m then b (m - 1).toNat else 0
  isPWO_support' := by
    refine (isPWO_Ici_int 1).mono fun m hm ↦ ?_
    rw [Function.mem_support] at hm
    rw [Set.mem_Ici]
    by_contra hlt
    exact hm (ite_eq_right (by omega))

/-- Definitional coefficient formula for `seriesFromNegPowers`. -/
theorem coeff_seriesFromNegPowers_def (b : ℕ → ℚ) (m : ℤ) :
    (seriesFromNegPowers b).coeff m = if 1 ≤ m then b (m - 1).toNat else 0 := rfl

/-- Coefficient of `X^{-k-1}` in `seriesFromNegPowers b` is `b k` for all `k ≥ 0`. -/
@[simp, grind =]
theorem coeff_seriesFromNegPowers_succ (b : ℕ → ℚ) (k : ℕ) :
    (seriesFromNegPowers b).coeff ((k : ℤ) + 1) = b k := by
  rw [coeff_seriesFromNegPowers_def, ite_eq_left (by omega)]
  congr 1
  omega

/-- Coefficients of `X^{-m}` for `m ≤ 0` in `seriesFromNegPowers b` vanish. -/
@[simp, grind =]
theorem coeff_seriesFromNegPowers_of_nonpos (b : ℕ → ℚ) {m : ℤ} (hm : m ≤ 0) :
    (seriesFromNegPowers b).coeff m = 0 := by
  rw [coeff_seriesFromNegPowers_def, ite_eq_right (by omega)]

/-- Formal Laurent series `𝓛₁ = ∑_{k ≥ 0} c_k X^{-k-1}` over `ℚ`. -/
noncomputable def laurentSeriesPure : LaurentSeries ℚ :=
  seriesFromNegPowers fun k ↦ (catalanSignedSeq k : ℚ)

/-- Definitional formula for `laurentSeriesPure`. -/
theorem laurentSeriesPure_def :
    laurentSeriesPure = seriesFromNegPowers fun k ↦ (catalanSignedSeq k : ℚ) := rfl

/-- Coefficient of `X^{-k-1}` in `laurentSeriesPure`. -/
@[simp, grind =]
theorem coeff_laurentSeriesPure_succ (k : ℕ) :
    laurentSeriesPure.coeff ((k : ℤ) + 1) = (catalanSignedSeq k : ℚ) :=
  coeff_seriesFromNegPowers_succ _ k

/-- Formal Laurent series `𝓛₂ = ∑_{k ≥ 0} (c_k mod 2) X^{-k-1}` over `ℚ`. -/
noncomputable def laurentSeriesModTwo : LaurentSeries ℚ :=
  seriesFromNegPowers fun k ↦ (catalanSignedModTwoSeq k : ℚ)

/-- Definitional formula for `laurentSeriesModTwo`. -/
theorem laurentSeriesModTwo_def :
    laurentSeriesModTwo = seriesFromNegPowers fun k ↦ (catalanSignedModTwoSeq k : ℚ) := rfl

/-- Coefficient of `X^{-k-1}` in `laurentSeriesModTwo`. -/
@[simp, grind =]
theorem coeff_laurentSeriesModTwo_succ (k : ℕ) :
    laurentSeriesModTwo.coeff ((k : ℤ) + 1) = (catalanSignedModTwoSeq k : ℚ) :=
  coeff_seriesFromNegPowers_succ _ k

end CatalanHankelAndLaurent

end Papers.arxiv_2502_01343
