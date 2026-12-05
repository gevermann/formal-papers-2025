module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diemen Delgado-Cano, Erick Kracht, Urban Fasel, and Benjamin Herrmann, "SINDy on slow manifolds",
arXiv:2507.00747v1 (2025-07-01), https://arxiv.org/abs/2507.00747. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Dense Polynomial Candidate Dictionaries and Monomial Counts

Formalization of dense multivariate polynomial candidate libraries, combinatorial stars-and-bars
monomial counts (`\eqref{eq:dense_library_size}`), dimension identities via
`TauCeti.finrank_restrictTotalDegree`, and evaluation linear independence for Delgado-Cano,
Kracht, Fasel, and Herrmann, *SINDy on slow manifolds* (`arXiv:2507.00747v1`, 2025-07-01).

## Main declarations

- `denseLibrarySize`, `denseLibrarySize_def`, `denseLibrarySize_zero_left`,
  `denseLibrarySize_eq_sum`, `denseLibrarySize_zero`, `denseLibrarySize_mono`,
  `denseLibrarySize_eq_sum_choose`, `denseLibrarySize_eq_choose`.
- `denseLibrarySizeNoBias`, `denseLibrarySizeNoBias_def`, `denseLibrarySizeNoBias_zero_left`,
  `denseLibrarySizeNoBias_eq_sum`, `denseLibrarySizeNoBias_zero`, `denseLibrarySizeNoBias_mono`,
  `denseLibrarySizeNoBias_add_one_eq`, `denseLibrarySizeNoBias_eq_sum_choose`,
  `denseLibrarySizeNoBias_add_one`, `denseLibrarySizeNoBias_eq_choose_sub_one`.
- `denseMonomialExponents`, `denseMonomialExponents_def`, `mem_denseMonomialExponents`,
  `zero_mem_denseMonomialExponents`, `denseMonomialExponents_mono`,
  `card_denseMonomialExponents_eq_choose`, `card_denseMonomialExponents`,
  `card_denseMonomialExponents_eq_finrank`.
- `denseMonomialExponentsNoBias`, `denseMonomialExponentsNoBias_def`,
  `mem_denseMonomialExponentsNoBias`, `zero_notMem_denseMonomialExponentsNoBias`,
  `denseMonomialExponentsNoBias_subset_denseMonomialExponents`,
  `insert_zero_denseMonomialExponentsNoBias`, `denseMonomialExponentsNoBias_mono`,
  `card_denseMonomialExponentsNoBias_add_one`,
  `card_denseMonomialExponentsNoBias_eq_choose_sub_one`, `card_denseMonomialExponentsNoBias`,
  `card_denseMonomialExponentsNoBias_eq_finrank`.
- `linearIndependent_eval_monomial`, `linearIndependent_eval_monomial_finset`,
  `card_denseMonomialExponents_empty`.

## Source correspondence

Compiled source: `manuscript_arxiv.tex` (`arXiv:2507.00747v1`,
2025-07-01):
- Section 2.1 (`\label{ansatz_z}`, `\label{data_z}`): dense multivariate polynomial libraries.
- Section 3.3 (`\label{eq:dense_library_size}`): combinatorial library size formula
  $\ell(n, d) = \sum_{j=0}^{d} \frac{(n + j - 1)!}{j!(n - 1)!} = \binom{n + d}{d}$ and its
  bias-free counterpart $\binom{n + d}{d} - 1$ used in Table 1 (`\label{tab:conditions and sizes}`).
-/

@[expose] public section

namespace Papers.arxiv_2507_00747

open MvPolynomial
open scoped Nat

/-! ### 1. Dense Monomial Counts (`\eqref{eq:dense_library_size}`) -/

section DenseLibraryCounts

/-- Number of monomials of total degree at most `d` in `n` variables (`1` when `n = 0`, and
$\sum_{j=0}^{d} \frac{(n + j - 1)!}{j!(n - 1)!}$ when `1 ≤ n`), matching
`\eqref{eq:dense_library_size}`. -/
def denseLibrarySize (n d : ℕ) : ℕ :=
  if n = 0 then 1 else ∑ j ∈ Finset.range (d + 1), (n + j - 1)! / (j ! * (n - 1)!)

/-- Definitional formula for `denseLibrarySize`. -/
theorem denseLibrarySize_def (n d : ℕ) :
    denseLibrarySize n d =
      if n = 0 then 1 else ∑ j ∈ Finset.range (d + 1), (n + j - 1)! / (j ! * (n - 1)!) :=
  rfl

/-- With `0` variables, `denseLibrarySize 0 d = 1` for every degree bound `d`. -/
@[simp, grind =]
theorem denseLibrarySize_zero_left (d : ℕ) : denseLibrarySize 0 d = 1 :=
  rfl

/-- For `1 ≤ n`, `denseLibrarySize n d` equals
$\sum_{j=0}^{d} \frac{(n + j - 1)!}{j!(n - 1)!}$ (`\eqref{eq:dense_library_size}`). -/
theorem denseLibrarySize_eq_sum {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    denseLibrarySize n d = ∑ j ∈ Finset.range (d + 1), (n + j - 1)! / (j ! * (n - 1)!) := by
  simp [denseLibrarySize_def, Nat.ne_of_gt hn]

/-- At total degree `0`, `denseLibrarySize n 0 = 1`. -/
@[simp, grind =]
theorem denseLibrarySize_zero (n : ℕ) : denseLibrarySize n 0 = 1 := by
  by_cases hn : n = 0
  · subst hn; rfl
  · simp only [denseLibrarySize_def, hn, ite_false, zero_add, Finset.range_one,
      Finset.sum_singleton, add_zero, Nat.factorial_zero, one_mul]
    exact Nat.div_self (Nat.factorial_pos (n - 1))

/-- Monotonicity of `denseLibrarySize n` in the degree bound. -/
theorem denseLibrarySize_mono (n : ℕ) : Monotone (denseLibrarySize n) := by
  intro d₁ d₂ h
  by_cases hn : n = 0
  · subst hn; exact le_rfl
  · simp only [denseLibrarySize_def, hn, ite_false]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right h 1))

private lemma factorial_div_eq_choose {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (n + j - 1)! / (j ! * (n - 1)!) = (n + j - 1).choose j := by
  have hsub : n - 1 + j = n + j - 1 := (Nat.sub_add_comm hn).symm
  rw [← hsub, Nat.mul_comm (j !) ((n - 1)!), ← Nat.add_choose]

/-- For `1 ≤ n`, `denseLibrarySize n d` equals $\sum_{j=0}^{d} \binom{n + j - 1}{j}$. -/
theorem denseLibrarySize_eq_sum_choose {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    denseLibrarySize n d = ∑ j ∈ Finset.range (d + 1), (n + j - 1).choose j := by
  rw [denseLibrarySize_eq_sum hn d]
  exact Finset.sum_congr rfl fun j _ ↦ factorial_div_eq_choose hn j

/-- Hockey-stick identity for `denseLibrarySize`:
`denseLibrarySize n d = (n + d).choose d` for all `n, d : ℕ`. -/
theorem denseLibrarySize_eq_choose (n d : ℕ) :
    denseLibrarySize n d = (n + d).choose d := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [denseLibrarySize_eq_sum_choose (Nat.pos_of_ne_zero hn) d]
    have hsum : (∑ j ∈ Finset.range (d + 1), (n + j - 1).choose j) =
        ∑ j ∈ Finset.range (d + 1), n.multichoose j :=
      Finset.sum_congr rfl fun j _ ↦ (Nat.multichoose_eq n j).symm
    rw [hsum, Nat.sum_range_multichoose, Nat.choose_symm_of_eq_add (Nat.add_comm d n),
      Nat.add_comm d n]

/-- Number of nonconstant monomials of total degree `1 ≤ j ≤ d` in `n` variables (`0` when
`n = 0`, and $\sum_{j=1}^{d} \frac{(n + j - 1)!}{j!(n - 1)!}$ when `1 ≤ n`). -/
def denseLibrarySizeNoBias (n d : ℕ) : ℕ :=
  if n = 0 then 0 else ∑ j ∈ Finset.Icc 1 d, (n + j - 1)! / (j ! * (n - 1)!)

/-- Definitional formula for `denseLibrarySizeNoBias`. -/
theorem denseLibrarySizeNoBias_def (n d : ℕ) :
    denseLibrarySizeNoBias n d =
      if n = 0 then 0 else ∑ j ∈ Finset.Icc 1 d, (n + j - 1)! / (j ! * (n - 1)!) :=
  rfl

/-- With `0` variables, `denseLibrarySizeNoBias 0 d = 0` for every degree bound `d`. -/
@[simp, grind =]
theorem denseLibrarySizeNoBias_zero_left (d : ℕ) : denseLibrarySizeNoBias 0 d = 0 :=
  rfl

/-- For `1 ≤ n`, `denseLibrarySizeNoBias n d` equals
$\sum_{j=1}^{d} \frac{(n + j - 1)!}{j!(n - 1)!}$. -/
theorem denseLibrarySizeNoBias_eq_sum {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    denseLibrarySizeNoBias n d =
      ∑ j ∈ Finset.Icc 1 d, (n + j - 1)! / (j ! * (n - 1)!) := by
  simp [denseLibrarySizeNoBias_def, Nat.ne_of_gt hn]

/-- At total degree `0`, `denseLibrarySizeNoBias n 0 = 0`. -/
@[simp, grind =]
theorem denseLibrarySizeNoBias_zero (n : ℕ) : denseLibrarySizeNoBias n 0 = 0 := by
  simp [denseLibrarySizeNoBias_def]

/-- Monotonicity of `denseLibrarySizeNoBias n` in the degree bound. -/
theorem denseLibrarySizeNoBias_mono (n : ℕ) : Monotone (denseLibrarySizeNoBias n) := by
  intro d₁ d₂ h
  by_cases hn : n = 0
  · subst hn; exact le_rfl
  · simp only [denseLibrarySizeNoBias_def, hn, ite_false]
    exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right h)

/-- Adding the constant monomial relates the bias-free and full counts:
`denseLibrarySizeNoBias n d + 1 = denseLibrarySize n d`. -/
theorem denseLibrarySizeNoBias_add_one_eq (n d : ℕ) :
    denseLibrarySizeNoBias n d + 1 = denseLibrarySize n d := by
  by_cases hn : n = 0
  · subst hn; rfl
  · rw [denseLibrarySizeNoBias_eq_sum (Nat.pos_of_ne_zero hn),
      denseLibrarySize_eq_sum (Nat.pos_of_ne_zero hn), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos d), Nat.succ_eq_add_one,
      Finset.Ico_add_one_right_eq_Icc]
    have h0 : (n + 0 - 1)! / (0 ! * (n - 1)!) = 1 := by
      simpa using Nat.div_self (Nat.factorial_pos (n - 1))
    rw [h0, Nat.add_comm]

/-- For `1 ≤ n`, `denseLibrarySizeNoBias n d` equals
$\sum_{j=1}^{d} \binom{n + j - 1}{j}$. -/
theorem denseLibrarySizeNoBias_eq_sum_choose {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    denseLibrarySizeNoBias n d = ∑ j ∈ Finset.Icc 1 d, (n + j - 1).choose j := by
  rw [denseLibrarySizeNoBias_eq_sum hn d]
  exact Finset.sum_congr rfl fun j _ ↦ factorial_div_eq_choose hn j

/-- For all `n, d : ℕ`, `denseLibrarySizeNoBias n d + 1 = (n + d).choose d`. -/
theorem denseLibrarySizeNoBias_add_one (n d : ℕ) :
    denseLibrarySizeNoBias n d + 1 = (n + d).choose d := by
  rw [denseLibrarySizeNoBias_add_one_eq, denseLibrarySize_eq_choose n d]

/-- Closed-form bias-free dense monomial count:
`denseLibrarySizeNoBias n d = (n + d).choose d - 1` for all `n, d : ℕ`. -/
theorem denseLibrarySizeNoBias_eq_choose_sub_one (n d : ℕ) :
    denseLibrarySizeNoBias n d = (n + d).choose d - 1 := by
  have h := denseLibrarySizeNoBias_add_one n d
  omega

end DenseLibraryCounts

/-! ### 2. Dense Monomial Exponents, Dimensions, and Evaluation Linear Independence -/

section DenseExponents

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

variable (σ) in
/-- Finset of all exponent multi-indices in `σ →₀ ℕ` of degree at most `d`. -/
def denseMonomialExponents (d : ℕ) : Finset (σ →₀ ℕ) :=
  (Finset.range (d + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)

variable (σ) in
/-- Definitional formula for `denseMonomialExponents`. -/
theorem denseMonomialExponents_def (d : ℕ) :
    denseMonomialExponents σ d =
      (Finset.range (d + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·) :=
  rfl

/-- Membership in `denseMonomialExponents σ d` characterizes exponents of degree at most `d`. -/
@[simp, grind =]
theorem mem_denseMonomialExponents {d : ℕ} {α : σ →₀ ℕ} :
    α ∈ denseMonomialExponents σ d ↔ α.degree ≤ d := by
  simp only [denseMonomialExponents_def, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true, Nat.lt_succ_iff]
  constructor
  · rintro ⟨j, hj, hsum⟩
    simpa [Finsupp.degree_eq_sum] using hsum ▸ hj
  · exact fun hdeg ↦ ⟨α.degree, hdeg, by rw [Finsupp.degree_eq_sum]⟩

variable (σ) in
/-- The zero multi-index belongs to `denseMonomialExponents σ d` for every degree bound `d`. -/
theorem zero_mem_denseMonomialExponents (d : ℕ) :
    (0 : σ →₀ ℕ) ∈ denseMonomialExponents σ d := by
  simp

/-- Monotonicity of `denseMonomialExponents σ` in the degree bound. -/
theorem denseMonomialExponents_mono : Monotone (denseMonomialExponents σ) := by
  intro d₁ d₂ h α hα
  rw [mem_denseMonomialExponents] at hα ⊢
  exact hα.trans h

private lemma pairwiseDisjoint_finsuppAntidiag :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) ((Finset.univ : Finset σ).finsuppAntidiag ·) := by
  intro j _ k _ hjk
  refine Finset.disjoint_left.2 fun α hj hk ↦ hjk ?_
  rw [Finset.mem_finsuppAntidiag] at hj hk
  exact hj.1.symm.trans hk.1

variable (σ) in
/-- Combinatorial count of `denseMonomialExponents σ d`:
`(denseMonomialExponents σ d).card = (Fintype.card σ + d).choose d`. -/
theorem card_denseMonomialExponents_eq_choose (d : ℕ) :
    (denseMonomialExponents σ d).card = (Fintype.card σ + d).choose d := by
  rw [denseMonomialExponents_def, Finset.card_biUnion
    (fun j _ k _ hjk ↦ pairwiseDisjoint_finsuppAntidiag trivial trivial hjk)]
  simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]
  rw [Nat.sum_range_multichoose, Nat.choose_symm_of_eq_add (Nat.add_comm d _),
    Nat.add_comm d _]

variable (σ) in
/-- The cardinality of `denseMonomialExponents σ d` equals
`denseLibrarySize (Fintype.card σ) d`. -/
theorem card_denseMonomialExponents (d : ℕ) :
    (denseMonomialExponents σ d).card = denseLibrarySize (Fintype.card σ) d := by
  rw [card_denseMonomialExponents_eq_choose, denseLibrarySize_eq_choose]

variable (σ) in
/-- The cardinality of `denseMonomialExponents σ d` equals
`Module.finrank ℝ (restrictTotalDegree σ ℝ d)`. -/
theorem card_denseMonomialExponents_eq_finrank (d : ℕ) :
    (denseMonomialExponents σ d).card = Module.finrank ℝ (restrictTotalDegree σ ℝ d) := by
  rw [card_denseMonomialExponents_eq_choose, TauCeti.finrank_restrictTotalDegree,
    Nat.add_comm d (Fintype.card σ), Nat.choose_symm_add]

variable (σ) in
/-- Finset of all nonconstant exponent multi-indices in `σ →₀ ℕ` with `1 ≤ α.degree ≤ d`. -/
def denseMonomialExponentsNoBias (d : ℕ) : Finset (σ →₀ ℕ) :=
  (Finset.Icc 1 d).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)

variable (σ) in
/-- Definitional formula for `denseMonomialExponentsNoBias`. -/
theorem denseMonomialExponentsNoBias_def (d : ℕ) :
    denseMonomialExponentsNoBias σ d =
      (Finset.Icc 1 d).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·) :=
  rfl

/-- Membership in `denseMonomialExponentsNoBias σ d` characterizes nonconstant exponents of
degree at most `d`. -/
@[simp, grind =]
theorem mem_denseMonomialExponentsNoBias {d : ℕ} {α : σ →₀ ℕ} :
    α ∈ denseMonomialExponentsNoBias σ d ↔ 1 ≤ α.degree ∧ α.degree ≤ d := by
  simp only [denseMonomialExponentsNoBias_def, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hsum⟩
    simpa [Finsupp.degree_eq_sum] using hsum ▸ hj
  · exact fun hdeg ↦ ⟨α.degree, hdeg, by rw [Finsupp.degree_eq_sum]⟩

variable (σ) in
/-- The zero multi-index does not belong to `denseMonomialExponentsNoBias σ d`. -/
theorem zero_notMem_denseMonomialExponentsNoBias (d : ℕ) :
    (0 : σ →₀ ℕ) ∉ denseMonomialExponentsNoBias σ d := by
  simp

variable (σ) in
/-- The bias-free dense exponent finset is a subset of `denseMonomialExponents σ d`. -/
theorem denseMonomialExponentsNoBias_subset_denseMonomialExponents (d : ℕ) :
    denseMonomialExponentsNoBias σ d ⊆ denseMonomialExponents σ d := by
  intro α hα
  rw [mem_denseMonomialExponentsNoBias] at hα
  exact mem_denseMonomialExponents.2 hα.2

variable (σ) in
/-- Inserting `0` into `denseMonomialExponentsNoBias σ d` recovers `denseMonomialExponents σ d`. -/
theorem insert_zero_denseMonomialExponentsNoBias (d : ℕ) :
    insert (0 : σ →₀ ℕ) (denseMonomialExponentsNoBias σ d) = denseMonomialExponents σ d := by
  ext α
  simp only [Finset.mem_insert, mem_denseMonomialExponentsNoBias, mem_denseMonomialExponents]
  constructor
  · rintro (rfl | h)
    · simp
    · exact h.2
  · intro hα
    by_cases h0 : α = 0
    · exact Or.inl h0
    · exact Or.inr ⟨Nat.succ_le_of_lt
        (Nat.pos_of_ne_zero fun hd ↦ h0 ((Finsupp.degree_eq_zero_iff α).1 hd)), hα⟩

/-- Monotonicity of `denseMonomialExponentsNoBias σ` in the degree bound. -/
theorem denseMonomialExponentsNoBias_mono : Monotone (denseMonomialExponentsNoBias σ) := by
  intro d₁ d₂ h α hα
  rw [mem_denseMonomialExponentsNoBias] at hα ⊢
  exact ⟨hα.1, hα.2.trans h⟩

variable (σ) in
/-- `(denseMonomialExponentsNoBias σ d).card + 1 = (denseMonomialExponents σ d).card`. -/
theorem card_denseMonomialExponentsNoBias_add_one (d : ℕ) :
    (denseMonomialExponentsNoBias σ d).card + 1 = (denseMonomialExponents σ d).card := by
  rw [← insert_zero_denseMonomialExponentsNoBias σ d,
    Finset.card_insert_of_notMem (zero_notMem_denseMonomialExponentsNoBias σ d)]

variable (σ) in
/-- Combinatorial count of `denseMonomialExponentsNoBias σ d`:
`(denseMonomialExponentsNoBias σ d).card = (Fintype.card σ + d).choose d - 1`. -/
theorem card_denseMonomialExponentsNoBias_eq_choose_sub_one (d : ℕ) :
    (denseMonomialExponentsNoBias σ d).card = (Fintype.card σ + d).choose d - 1 := by
  have h := card_denseMonomialExponentsNoBias_add_one σ d
  rw [card_denseMonomialExponents_eq_choose] at h
  omega

variable (σ) in
/-- `(denseMonomialExponentsNoBias σ d).card` equals
`denseLibrarySizeNoBias (Fintype.card σ) d`. -/
theorem card_denseMonomialExponentsNoBias (d : ℕ) :
    (denseMonomialExponentsNoBias σ d).card = denseLibrarySizeNoBias (Fintype.card σ) d := by
  have h1 := card_denseMonomialExponentsNoBias_add_one σ d
  have h2 := denseLibrarySizeNoBias_add_one_eq (Fintype.card σ) d
  rw [card_denseMonomialExponents] at h1
  omega

variable (σ) in
/-- The cardinality of `denseMonomialExponentsNoBias σ d` equals the real vector-space dimension
of the vanishing-at-origin polynomial space
`restrictSupport ℝ (denseMonomialExponentsNoBias σ d : Set (σ →₀ ℕ))`. -/
theorem card_denseMonomialExponentsNoBias_eq_finrank (d : ℕ) :
    (denseMonomialExponentsNoBias σ d).card =
      Module.finrank ℝ (restrictSupport ℝ (denseMonomialExponentsNoBias σ d : Set (σ →₀ ℕ))) := by
  let S : Finset (σ →₀ ℕ) := denseMonomialExponentsNoBias σ d
  let v : S → restrictSupport ℝ (S : Set (σ →₀ ℕ)) := fun α ↦
    ⟨monomial α.1 (1 : ℝ), (mem_restrictSupport_iff (R := ℝ)).2 fun β hβ ↦ by
      have hβeq : β = α.1 := by
        by_contra hne
        exact (mem_support_iff.1 hβ) (by simp [coeff_monomial, Ne.symm hne])
      exact hβeq ▸ α.2⟩
  have hsub_comp : (restrictSupport ℝ (S : Set (σ →₀ ℕ))).subtype ∘ v =
      (basisMonomials σ ℝ) ∘ (Subtype.val : S → σ →₀ ℕ) := by
    ext α
    simp [v]
  have hv_lin : LinearIndependent ℝ v := by
    refine LinearIndependent.of_comp (restrictSupport ℝ (S : Set (σ →₀ ℕ))).subtype ?_
    rw [hsub_comp]
    exact (basisMonomials σ ℝ).linearIndependent.comp Subtype.val Subtype.val_injective
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rintro ⟨p, hp⟩ _
    have hp_sub : (p.support : Set (σ →₀ ℕ)) ⊆ (S : Set (σ →₀ ℕ)) :=
      (mem_restrictSupport_iff (R := ℝ)).1 hp
    have hp_eq : (⟨p, hp⟩ : restrictSupport ℝ (S : Set (σ →₀ ℕ))) =
        ∑ α ∈ p.support.attach, p.coeff α.1 • v ⟨α.1, hp_sub α.2⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, v]
      rw [Finset.sum_attach p.support fun α ↦ p.coeff α • monomial α (1 : ℝ)]
      conv_lhs => rw [p.as_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hp_eq]
    exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let b : Module.Basis S ℝ (restrictSupport ℝ (S : Set (σ →₀ ℕ))) :=
    Module.Basis.mk hv_lin hv_span
  rw [Module.finrank_eq_card_basis b, Fintype.card_coe]

end DenseExponents

private noncomputable def evalLinearMap (σ R : Type*) [CommSemiring R] :
    MvPolynomial σ R →ₗ[R] ((σ → R) → R) where
  toFun p x := eval x p
  map_add' p q := by ext x; simp
  map_smul' r p := by ext x; simp

private theorem ker_evalLinearMap {σ R : Type*} [CommRing R] [IsDomain R] [Infinite R] :
    LinearMap.ker (evalLinearMap σ R) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro p hp
  exact MvPolynomial.funext fun x ↦ congrFun hp x

/-- Monomial evaluation functions indexed by an arbitrary set of exponents are linearly
independent over any infinite integral domain. -/
theorem linearIndependent_eval_monomial {σ R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    (S : Set (σ →₀ ℕ)) :
    LinearIndependent R (fun α : S ↦ fun x : σ → R ↦ eval x (monomial α.1 (1 : R))) :=
  ((basisMonomials σ R).linearIndependent.comp Subtype.val Subtype.val_injective).map'
    (evalLinearMap σ R) ker_evalLinearMap

/-- Monomial evaluation functions indexed by a finite set of exponents are linearly independent
over any infinite integral domain. -/
theorem linearIndependent_eval_monomial_finset {σ R : Type*} [CommRing R] [IsDomain R]
    [Infinite R] (S : Finset (σ →₀ ℕ)) :
    LinearIndependent R (fun α : S ↦ fun x : σ → R ↦ eval x (monomial α.1 (1 : R))) :=
  linearIndependent_eval_monomial (S : Set (σ →₀ ℕ))

/-- Zero-variable boundary check: `denseLibrarySize 0 d = 1` and
`denseLibrarySizeNoBias 0 d = 0` match `(denseMonomialExponents Empty d).card` and
`(denseMonomialExponentsNoBias Empty d).card` for every degree bound `d`. -/
theorem card_denseMonomialExponents_empty (d : ℕ) :
    (denseMonomialExponents Empty d).card = denseLibrarySize 0 d ∧
      denseLibrarySize 0 d = 1 ∧
      (denseMonomialExponentsNoBias Empty d).card = denseLibrarySizeNoBias 0 d ∧
      denseLibrarySizeNoBias 0 d = 0 := by
  rw [card_denseMonomialExponents, card_denseMonomialExponentsNoBias, Fintype.card_empty]
  exact ⟨rfl, denseLibrarySize_zero_left d, rfl, denseLibrarySizeNoBias_zero_left d⟩

end Papers.arxiv_2507_00747
