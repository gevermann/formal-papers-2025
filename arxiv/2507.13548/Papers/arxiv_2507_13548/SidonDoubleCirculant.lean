module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Dubin, Noam Oz, Noga Ron-Zewi,
   "Efficient Decoding of Double-Circulant and Wozencraft Codes From Square-Root Errors",
   arXiv:2507.13548, https://arxiv.org/abs/2507.13548, DOI:
   https://doi.org/10.1109/tit.2026.3689757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.BoseChowlaExt
public import Papers.arxiv_2507_13548.Preliminaries

/-!
# Efficient Decoding of Double-Circulant Codes Based on Sidon Sets

This module formalizes Section 3 of Dubin–Oz–Ron-Zewi, *Efficient
Decoding of Double-circulant and Wozencraft Codes from Square-root Errors* (`arXiv:2507.13548`),
proving minimum-distance, balanced-weight, and bounded-distance majority-decoding guarantees for
design-matrix systematic codes and Sidon-based double-circulant codes over finite fields.

## Main declarations

* `Papers.arxiv_2507_13548.isAddSidon_nat_iff_int_sub_eq_iff`,
  `Papers.arxiv_2507_13548.isAddSidon_range_iff_int_sub`.
* `Papers.arxiv_2507_13548.IsDesignMatrix`, `Papers.arxiv_2507_13548.isDesignMatrix_def`,
  `Papers.arxiv_2507_13548.isDesignMatrix_iff`,
  `Papers.arxiv_2507_13548.IsDesignMatrix.le_hammingNorm_col`,
  `Papers.arxiv_2507_13548.IsDesignMatrix.card_inter_le`,
  `Papers.arxiv_2507_13548.hammingNorm_circulant_mulVec_le`.
* `Papers.arxiv_2507_13548.le_mul_hammingMinDist_of_isDesignMatrix`,
  `Papers.arxiv_2507_13548.le_hammingMinDist_of_isDesignMatrix`,
  `Papers.arxiv_2507_13548.le_hammingMinDist_systematicCode_of_isDesignMatrix`,
  `Papers.arxiv_2507_13548.isBlockBalancedCode_of_isDesignMatrix_circulant`,
  `Papers.arxiv_2507_13548.isBlockBalancedCode_systematicCode_of_isDesignMatrix_circulant`,
  `Papers.arxiv_2507_13548.designMatrix_distance_and_balanced`.
* `Papers.arxiv_2507_13548.sidonIndicatorVec`,
  `Papers.arxiv_2507_13548.hammingNorm_sidonIndicatorVec`,
  `Papers.arxiv_2507_13548.sidonDoubleCirculantCode`,
  `Papers.arxiv_2507_13548.isDoubleCirculantCode_sidonDoubleCirculantCode`,
  `Papers.arxiv_2507_13548.isColGeneratorMatrix_sidonDoubleCirculantCode`,
  `Papers.arxiv_2507_13548.finrank_sidonDoubleCirculantCode`,
  `Papers.arxiv_2507_13548.isDesignMatrix_circulant_sidonIndicatorVec`,
  `Papers.arxiv_2507_13548.hammingNorm_circulant_sidonIndicatorVec_row`.
* `Papers.arxiv_2507_13548.colSupport`, `Papers.arxiv_2507_13548.strictMajorityVote`,
  `Papers.arxiv_2507_13548.strictMajorityVote_eq_of_gt_half`,
  `Papers.arxiv_2507_13548.matrixDesignDecode`,
  `Papers.arxiv_2507_13548.isBoundedDistDecoder_matrixDesignDecode`,
  `Papers.arxiv_2507_13548.isBoundedDistDecoder_systematicCode_matrixDesignDecode`.
* `Papers.arxiv_2507_13548.sidonDoubleCirculantCode_params`,
  `Papers.arxiv_2507_13548.sidonDoubleCirculantCode_family`,
  `Papers.arxiv_2507_13548.exists_sidonDoubleCirculantCode_family_of_isPrimePow`,
  `Papers.arxiv_2507_13548.exists_sidon_Icc_sq_of_isPrimePow`,
  `Papers.arxiv_2507_13548.primeBoseChowlaSidon_subset_card_isAddSidon`,
  `Papers.arxiv_2507_13548.explicitSidonDoubleCirculantCode`,
  `Papers.arxiv_2507_13548.explicitSidonDistBound`,
  `Papers.arxiv_2507_13548.explicitSidonDoubleCirculantDecode`,
  `Papers.arxiv_2507_13548.explicitSidonDoubleCirculantCode_params`,
  `Papers.arxiv_2507_13548.sqrt_isBigO_hammingMinDist_explicitSidonDoubleCirculantCode`,
  `Papers.arxiv_2507_13548.explicitSidonDoubleCirculantCode_witness_zmod_three_twentyFive`.

## Source correspondence

* `main.tex` (`\label{sec:Sidon_to_DC}`, lines 205–406):
  * `\label{def:sidon}`: `Set.isAddSidon_nat_iff_int_sub`,
    `Papers.arxiv_2507_13548.isAddSidon_nat_iff_int_sub_eq_iff`,
    `Papers.arxiv_2507_13548.isAddSidon_range_iff_int_sub`.
  * `\label{thm:Sidon_to_DC}`: `Papers.arxiv_2507_13548.sidonDoubleCirculantCode_params`,
    `Papers.arxiv_2507_13548.sidonDoubleCirculantCode_family`,
    `Papers.arxiv_2507_13548.exists_sidonDoubleCirculantCode_family_of_isPrimePow`.
  * `\label{thm:sidon}`: `Papers.arxiv_2507_13548.exists_sidon_Icc_sq_of_isPrimePow`,
    `Papers.arxiv_2507_13548.primeBoseChowlaSidon_subset_card_isAddSidon`.
  * `\label{cor:DC}`: `Papers.arxiv_2507_13548.explicitSidonDoubleCirculantCode`,
    `Papers.arxiv_2507_13548.explicitSidonDistBound`,
    `Papers.arxiv_2507_13548.explicitSidonDoubleCirculantDecode`,
    `Papers.arxiv_2507_13548.sqrt_div_four_le_explicitSidonDistBound`,
    `Papers.arxiv_2507_13548.sqrt_isBigO_explicitSidonDistBound`,
    `Papers.arxiv_2507_13548.explicitSidonDoubleCirculantCode_params`,
    `Papers.arxiv_2507_13548.sqrt_isBigO_hammingMinDist_explicitSidonDoubleCirculantCode`.
  * `\label{lem:sidon_1}`: `Papers.arxiv_2507_13548.IsDesignMatrix`,
    `Papers.arxiv_2507_13548.le_mul_hammingMinDist_of_isDesignMatrix`,
    `Papers.arxiv_2507_13548.le_hammingMinDist_of_isDesignMatrix`,
    `Papers.arxiv_2507_13548.le_hammingMinDist_systematicCode_of_isDesignMatrix`,
    `Papers.arxiv_2507_13548.isBlockBalancedCode_of_isDesignMatrix_circulant`,
    `Papers.arxiv_2507_13548.isBlockBalancedCode_systematicCode_of_isDesignMatrix_circulant`,
    `Papers.arxiv_2507_13548.designMatrix_distance_and_balanced`.
  * `\label{lem:sidon_2}`: `Papers.arxiv_2507_13548.sidonIndicatorVec`,
    `Papers.arxiv_2507_13548.hammingNorm_sidonIndicatorVec`,
    `Papers.arxiv_2507_13548.sidonDoubleCirculantCode`,
    `Papers.arxiv_2507_13548.isDesignMatrix_circulant_sidonIndicatorVec`,
    `Papers.arxiv_2507_13548.hammingNorm_circulant_sidonIndicatorVec_row`.
  * `\label{fig:matrix_design_dec}` & `\label{lem:sidon_3}`: `Papers.arxiv_2507_13548.colSupport`,
    `Papers.arxiv_2507_13548.strictMajorityVote`,
    `Papers.arxiv_2507_13548.strictMajorityVote_eq_of_gt_half`,
    `Papers.arxiv_2507_13548.matrixDesignDecode`,
    `Papers.arxiv_2507_13548.isBoundedDistDecoder_matrixDesignDecode`,
    `Papers.arxiv_2507_13548.isBoundedDistDecoder_systematicCode_matrixDesignDecode`.

## Formalization Notes

None in the theorem, lemma, or corollary statements of Section 3.
(In the proof of `\label{lem:sidon_3}`, Step 2 of `\label{fig:matrix_design_dec}` at lines 366 and
390 writes $y_j$ in place of $A_{j, i}^{-1} y_j$ on $S_i$; these coincide whenever $A$ has entries
in $\{0, 1\}$, and `matrixDesignDecode` normalizes by $(A_{j, i})^{-1}$ so `\label{lem:sidon_3}`
holds verbatim for every $(d, b)$-design matrix $A$ over every field $F$; see
`Papers.arxiv_2507_13548.matrixDesignDecode_eq_unnormalized_of_zero_one`.)
-/

@[expose] public section

open Finset Matrix Submodule TauCeti Coding
open scoped Asymptotics BigOperators

namespace Papers.arxiv_2507_13548

/-! ### 1. Sidon Set Signed-Difference Bridge -/

section SidonSignedDiffBridge

/-- Bidirectional signed-difference characterization of additive Sidon subsets of `ℕ`: `S` is an
additive Sidon set if and only if for all `a, b, c, d ∈ S` with `a ≠ b` and `c ≠ d`,
`(a : ℤ) - b = (c : ℤ) - d` holds iff `a = c ∧ b = d`. -/
theorem isAddSidon_nat_iff_int_sub_eq_iff {S : Set ℕ} :
    Set.IsAddSidon S ↔ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
      a ≠ b → c ≠ d → ((a : ℤ) - b = (c : ℤ) - d ↔ a = c ∧ b = d) := by
  rw [Set.isAddSidon_nat_iff_int_sub]
  refine ⟨fun hS a ha b hb c hc d hd hab _ ↦ ⟨hS ha hb hc hd hab, fun ⟨hac, hbd⟩ ↦ by
    rw [hac, hbd]⟩, fun h a ha b hb c hc d hd hab hsub ↦ ?_⟩
  have hcd : c ≠ d := fun h0 ↦
    hab (Int.ofNat.inj (sub_eq_zero.mp (by rw [h0, sub_self] at hsub; exact hsub)))
  exact (h ha hb hc hd hab hcd).mp hsub

/-- Indexed pairwise-difference characterization of additive Sidon sets in `ℕ`: for an injection
`s : Fin d ↪ ℕ`, `Set.range s` is an additive Sidon set if and only if for all
`i, j, k, l : Fin d` with `i ≠ j` and `k ≠ l`, `(s i : ℤ) - s j = (s k : ℤ) - s l` holds iff
`i = k ∧ j = l`. -/
theorem isAddSidon_range_iff_int_sub {d : ℕ} (s : Fin d ↪ ℕ) :
    Set.IsAddSidon (Set.range s) ↔ ∀ i j k l : Fin d, i ≠ j → k ≠ l →
      ((s i : ℤ) - s j = (s k : ℤ) - s l ↔ i = k ∧ j = l) := by
  rw [isAddSidon_nat_iff_int_sub_eq_iff]
  refine ⟨fun h i j k l hij hkl ↦ ?_, fun h a ha b hb c hc d' hd' hab hcd ↦ ?_⟩
  · rw [h (Set.mem_range_self i) (Set.mem_range_self j)
      (Set.mem_range_self k) (Set.mem_range_self l)
      (s.injective.ne hij) (s.injective.ne hkl), s.injective.eq_iff, s.injective.eq_iff]
  · rcases ha, hb, hc, hd' with ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩, ⟨l, rfl⟩⟩
    rw [h i j k l (fun h0 ↦ hab (congrArg s h0)) (fun h0 ↦ hcd (congrArg s h0)),
      s.injective.eq_iff, s.injective.eq_iff]

end SidonSignedDiffBridge

/-! ### 2. Design Matrices and Circulant Weight Submultiplicativity -/

section DesignMatrixDefs

/-- A matrix `A : Matrix m n α` is a **$(d, b)$-design matrix** if every column of `A` has at
least `d` nonzero entries and the supports of any two distinct columns of `A` intersect in at most
`b` rows. -/
def IsDesignMatrix (d b : ℕ) {m n α : Type*} [Fintype m] [Zero α] [DecidableEq α]
    (A : Matrix m n α) : Prop :=
  (∀ j, d ≤ #{i : m | A i j ≠ 0}) ∧ (∀ j₁ j₂, j₁ ≠ j₂ → #{i : m | A i j₁ ≠ 0 ∧ A i j₂ ≠ 0} ≤ b)

/-- Defining equation for `Papers.arxiv_2507_13548.IsDesignMatrix`. -/
theorem isDesignMatrix_def (d b : ℕ) {m n α : Type*} [Fintype m] [Zero α] [DecidableEq α]
    (A : Matrix m n α) : IsDesignMatrix d b A = ((∀ j, d ≤ #{i : m | A i j ≠ 0}) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → #{i : m | A i j₁ ≠ 0 ∧ A i j₂ ≠ 0} ≤ b)) := rfl

@[simp, grind =] theorem isDesignMatrix_iff {d b : ℕ} {m n α : Type*} [Fintype m] [Zero α]
    [DecidableEq α] {A : Matrix m n α} : IsDesignMatrix d b A ↔ (∀ j, d ≤ #{i : m | A i j ≠ 0}) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → #{i : m | A i j₁ ≠ 0 ∧ A i j₂ ≠ 0} ≤ b) := Iff.rfl

/-- Every column of a $(d, b)$-design matrix has Hamming weight at least `d`. -/
theorem IsDesignMatrix.le_hammingNorm_col {d b : ℕ} {m n α : Type*} [Fintype m] [Zero α]
    [DecidableEq α] {A : Matrix m n α} (hA : IsDesignMatrix d b A) (j : n) :
    d ≤ hammingNorm (fun i ↦ A i j) := hA.1 j

/-- Any two distinct columns of a $(d, b)$-design matrix share at most `b` nonzero row indices. -/
theorem IsDesignMatrix.card_inter_le {d b : ℕ} {m n α : Type*} [Fintype m] [Zero α]
    [DecidableEq α] {A : Matrix m n α} (hA : IsDesignMatrix d b A) {j₁ j₂ : n} (hne : j₁ ≠ j₂) :
    #{i : m | A i j₁ ≠ 0 ∧ A i j₂ ≠ 0} ≤ b := hA.2 j₁ j₂ hne

end DesignMatrixDefs

section CirculantWeight

/-- Over any non-unital non-associative semiring `R`, multiplying a vector `m : Fin k → R` by a
circulant matrix `Matrix.circulant a` satisfies the Hamming-weight bound
`hammingNorm (Matrix.circulant a *ᵥ m) ≤ hammingNorm a * hammingNorm m`. -/
theorem hammingNorm_circulant_mulVec_le {R : Type*} [NonUnitalNonAssocSemiring R] [DecidableEq R]
    {k : ℕ} (a m : Fin k → R) :
    hammingNorm (Matrix.circulant a *ᵥ m) ≤ hammingNorm a * hammingNorm m := by
  cases k with
  | zero => simp [hammingNorm]
  | succ n =>
    let Sa : Finset (Fin (n + 1)) := Finset.univ.filter fun u ↦ a u ≠ 0
    let Sm : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ m j ≠ 0
    have hsub : (Finset.univ.filter fun i : Fin (n + 1) ↦ (Matrix.circulant a *ᵥ m) i ≠ 0) ⊆
        (Sa ×ˢ Sm).image (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 + p.2) := fun i hi ↦ by
      have hsum_ne : ∑ j : Fin (n + 1), a (i - j) * m j ≠ 0 := by
        simpa [Matrix.mulVec, dotProduct, Matrix.circulant_apply] using (Finset.mem_filter.mp hi).2
      obtain ⟨j, _, hmul_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      exact Finset.mem_image.mpr ⟨(i - j, j), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ hmul_ne (by rw [h0, zero_mul])⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ hmul_ne (by rw [h0, mul_zero])⟩⟩,
        sub_add_cancel i j⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans_eq (Finset.card_product Sa Sm))

end CirculantWeight


/-! ### 3. Distance and Balanced-Weight Guarantees for Design-Matrix Codes -/

section DesignMatrixCodes

private lemma eq_systematicCode_of_isColGeneratorMatrix {k : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin k) (Fin k) F} {C : LinearCode F (Fin (2 * k))}
    (hG : IsColGeneratorMatrix C (systematicColMatrix A)) : C = systematicCode A :=
  (isColGeneratorMatrix_iff_range_mulVecLin.mp hG).symm.trans
    (isColGeneratorMatrix_iff_range_mulVecLin.mp (isColGeneratorMatrix_systematicCode A))

private lemma mulVec_apply_eq_mul_of_forall_ne {k : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin k) (Fin k) R) (v : Fin k → R) (r c : Fin k)
    (hzero : ∀ l : Fin k, l ≠ c → v l ≠ 0 → A r l = 0) : (A *ᵥ v) r = A r c * v c := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
  suffices ∑ l ∈ Finset.univ.erase c, A r l * v l = 0 by rw [this, add_zero]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  by_cases hvl : v l = 0
  · rw [hvl, mul_zero]
  · rw [hzero l (Finset.mem_erase.mp hl).1 hvl, zero_mul]

private lemma nonempty_filter_ne_zero_of_ne_zero {k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    {m : Fin k → R} (hm : m ≠ 0) : (Finset.univ.filter fun j : Fin k ↦ m j ≠ 0).Nonempty := by
  by_contra h_empty
  rw [Finset.not_nonempty_iff_eq_empty] at h_empty
  refine hm (funext fun j ↦ ?_); by_contra hmj
  exact Finset.notMem_empty j (h_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmj⟩)

private lemma le_add_mul_sub_one_of_isDesignMatrix {k d b : ℕ} {F : Type*} [Field F]
    [DecidableEq F] {A : Matrix (Fin k) (Fin k) F} (hA : IsDesignMatrix d b A)
    {m : Fin k → F} (hm : m ≠ 0) : d ≤ hammingNorm (A *ᵥ m) + (hammingNorm m - 1) * b := by
  let L : Finset (Fin k) := Finset.univ.filter fun j ↦ m j ≠ 0
  obtain ⟨j₀, hj₀⟩ := nonempty_filter_ne_zero_of_ne_zero hm
  let S₀ : Finset (Fin k) := {i : Fin k | A i j₀ ≠ 0}
  let B : Finset (Fin k) := (L.erase j₀).biUnion fun j ↦ {i : Fin k | A i j₀ ≠ 0 ∧ A i j ≠ 0}
  have hdiff_sub : S₀ \ B ⊆ Finset.univ.filter (fun i : Fin k ↦ (A *ᵥ m) i ≠ 0) := fun i hi ↦ by
    rcases Finset.mem_sdiff.mp hi with ⟨hiS₀, hiB⟩
    have hAij₀ : A i j₀ ≠ 0 := (Finset.mem_filter.mp hiS₀).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rw [mulVec_apply_eq_mul_of_forall_ne A m i j₀ fun j hj_ne hmj ↦ by
      by_contra hAij_ne
      exact hiB (Finset.mem_biUnion.mpr ⟨j,
        Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmj⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hAij₀, hAij_ne⟩⟩)]
    exact mul_ne_zero hAij₀ (Finset.mem_filter.mp hj₀).2
  have hB_le : #B ≤ (hammingNorm m - 1) * b := calc
    #B ≤ ∑ j ∈ L.erase j₀, #{i : Fin k | A i j₀ ≠ 0 ∧ A i j ≠ 0} := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ L.erase j₀, b := Finset.sum_le_sum fun j hj ↦
        hA.card_inter_le (Finset.ne_of_mem_erase hj).symm
    _ = (hammingNorm m - 1) * b := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hj₀]; rfl
  have hS₀_le : #S₀ ≤ #(S₀ \ B) + #B := by
    have h := Finset.card_sdiff_add_card_inter S₀ B
    have hinter : #(S₀ ∩ B) ≤ #B := Finset.card_le_card Finset.inter_subset_right
    omega
  exact (hA.1 j₀).trans (hS₀_le.trans (Nat.add_le_add (Finset.card_le_card hdiff_sub) hB_le))

private lemma add_le_mul_hammingNorm_pair_of_isDesignMatrix {k d b : ℕ} {F : Type*} [Field F]
    [DecidableEq F] {A : Matrix (Fin k) (Fin k) F} (hb : 0 < b) (hA : IsDesignMatrix d b A)
    {m : Fin k → F} (hm : m ≠ 0) : d + b ≤ b * (hammingNorm m + hammingNorm (A *ᵥ m)) := by
  have h1 : 1 ≤ hammingNorm m := Finset.card_pos.mpr (nonempty_filter_ne_zero_of_ne_zero hm)
  have hd := le_add_mul_sub_one_of_isDesignMatrix hA hm
  have hmul_sub : (hammingNorm m - 1) * b + b = b * hammingNorm m := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel h1, Nat.mul_comm]
  have hw_le : hammingNorm (A *ᵥ m) ≤ b * hammingNorm (A *ᵥ m) := Nat.le_mul_of_pos_left _ hb
  rw [Nat.mul_add]; omega

/-- Natural-number minimum-distance bound for a linear code generated by `systematicColMatrix A`
when `A` is a $(d, b)$-design matrix (`1 ≤ k`, `0 < b`):
`d + b ≤ b * (C : Set (Fin (2 * k) → F)).hammingMinDist`. -/
theorem le_mul_hammingMinDist_of_isDesignMatrix {k d b : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (hk : 1 ≤ k) (hb : 0 < b) {A : Matrix (Fin k) (Fin k) F} (hA : IsDesignMatrix d b A)
    {C : LinearCode F (Fin (2 * k))} (hG : IsColGeneratorMatrix C (systematicColMatrix A)) :
    d + b ≤ b * (C : Set (Fin (2 * k) → F)).hammingMinDist := by
  obtain rfl := eq_systematicCode_of_isColGeneratorMatrix hG
  have hnt : (systematicCode A).toAddSubgroup ≠ ⊥ := by
    obtain ⟨x, hx, y, hy, hxy⟩ := nontrivial_systematicCode A hk
    exact fun hbot ↦ hxy ((AddSubgroup.mem_bot.mp (hbot ▸ hx)).trans
      (AddSubgroup.mem_bot.mp (hbot ▸ hy)).symm)
  obtain ⟨c, hc, hc0, hdist⟩ := Set.exists_hammingNorm_eq_hammingMinDist hnt
  have hsnd : sndBlock c = A *ᵥ fstBlock c :=
    mem_systematicCode_iff.mp (show c ∈ systematicCode A from hc)
  have hfst0 : fstBlock c ≠ 0 := fun h0 ↦ hc0 <|
    eq_of_fstBlock_eq_of_sndBlock_eq h0 (by rw [hsnd, h0, Matrix.mulVec_zero, sndBlock_zero])
  rw [← Submodule.coe_toAddSubgroup, ← hdist, hammingNorm_eq_fstBlock_add_sndBlock, hsnd]
  exact add_le_mul_hammingNorm_pair_of_isDesignMatrix hb hA hfst0

/-- Real minimum-distance bound for a linear code generated by `systematicColMatrix A` when `A` is
a $(d, b)$-design matrix (`1 ≤ k`, `0 < b`):
`(d : ℝ) / b + 1 ≤ ((C : Set (Fin (2 * k) → F)).hammingMinDist : ℝ)`. -/
theorem le_hammingMinDist_of_isDesignMatrix {k d b : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (hk : 1 ≤ k) (hb : 0 < b) {A : Matrix (Fin k) (Fin k) F} (hA : IsDesignMatrix d b A)
    {C : LinearCode F (Fin (2 * k))} (hG : IsColGeneratorMatrix C (systematicColMatrix A)) :
    (d : ℝ) / b + 1 ≤ ((C : Set (Fin (2 * k) → F)).hammingMinDist : ℝ) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hnat : (d : ℝ) + b ≤ b * ((C : Set (Fin (2 * k) → F)).hammingMinDist : ℝ) := by
    exact_mod_cast le_mul_hammingMinDist_of_isDesignMatrix hk hb hA hG
  rw [div_add_one hb_pos.ne', div_le_iff₀ hb_pos]; linarith

/-- Specialization of `le_hammingMinDist_of_isDesignMatrix` directly to `systematicCode A`. -/
theorem le_hammingMinDist_systematicCode_of_isDesignMatrix {k d b : ℕ} {F : Type*} [Field F]
    [DecidableEq F] (hk : 1 ≤ k) (hb : 0 < b) {A : Matrix (Fin k) (Fin k) F}
    (hA : IsDesignMatrix d b A) :
    (d : ℝ) / b + 1 ≤ ((systematicCode A : Set (Fin (2 * k) → F)).hammingMinDist : ℝ) :=
  le_hammingMinDist_of_isDesignMatrix hk hb hA (isColGeneratorMatrix_systematicCode A)

/-- Over any finite field `F`, if `A : Matrix (Fin k) (Fin k) F` (`1 ≤ k`) is a circulant
$(d, b)$-design matrix (`0 < b`) whose rows have Hamming weight at most `r` (`0 < r`), then any
linear code `C` with column-generator matrix `systematicColMatrix A` is
$(2, \min(d / b + 1, k / r))$-balanced. -/
theorem isBlockBalancedCode_of_isDesignMatrix_circulant {k d b r : ℕ} {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (hk : 1 ≤ k) (hb : 0 < b) (hr : 0 < r)
    {A : Matrix (Fin k) (Fin k) F} (hcirc : ∃ a : Fin k → F, A = Matrix.circulant a)
    (hA : IsDesignMatrix d b A) (hrow : ∀ i : Fin k, hammingNorm (A i) ≤ r)
    {C : LinearCode F (Fin (2 * k))} (hG : IsColGeneratorMatrix C (systematicColMatrix A)) :
    IsBlockBalancedCode 2 (min ((d : ℝ) / b + 1) ((k : ℝ) / r))
      (C : Set (Fin (2 * k) → F)) := by
  obtain rfl := eq_systematicCode_of_isColGeneratorMatrix hG
  obtain ⟨a, rfl⟩ := hcirc
  have ha_le : hammingNorm a ≤ r :=
    (Matrix.hammingNorm_circulant_row a ⟨0, hk⟩).symm.trans_le (hrow ⟨0, hk⟩)
  rw [isBlockBalancedCode_two_iff]
  intro c hc hc0
  have hsnd : sndBlock c = Matrix.circulant a *ᵥ fstBlock c := mem_systematicCode_iff.mp hc
  have hm0 : fstBlock c ≠ 0 := fun h0 ↦ hc0 <|
    eq_of_fstBlock_eq_of_sndBlock_eq h0 (by rw [hsnd, h0, Matrix.mulVec_zero, sndBlock_zero])
  have hbal_min : min (hammingNorm (sndBlock c)) (k - hammingNorm (sndBlock c)) ≤
      balancedWeight (sndBlock c) := by
    simpa only [Fintype.card_fin] using min_hammingNorm_sub_le_balancedWeight (sndBlock c)
  have hbranch₁ : (d : ℝ) / b + 1 ≤ (hammingNorm (fstBlock c) : ℝ) +
      (hammingNorm (sndBlock c) : ℝ) := by
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hnat : (d : ℝ) + b ≤
        b * ((hammingNorm (fstBlock c) : ℝ) + (hammingNorm (sndBlock c) : ℝ)) := by
      rw [hsnd]; exact_mod_cast add_le_mul_hammingNorm_pair_of_isDesignMatrix hb hA hm0
    rw [div_add_one hb_pos.ne', div_le_iff₀ hb_pos]; linarith
  have hbranch₂ : (k : ℝ) / r ≤ (hammingNorm (fstBlock c) : ℝ) +
      ((k - hammingNorm (sndBlock c) : ℕ) : ℝ) := by
    have hw_le_k : hammingNorm (sndBlock c) ≤ k := by
      simpa only [Fintype.card_fin] using hammingNorm_le_card_fintype (x := sndBlock c)
    have hw_le_rl : hammingNorm (sndBlock c) ≤ r * hammingNorm (fstBlock c) := by
      rw [hsnd]; exact (hammingNorm_circulant_mulVec_le a (fstBlock c)).trans
        (Nat.mul_le_mul_right _ ha_le)
    have hsub_le : k - hammingNorm (sndBlock c) ≤ r * (k - hammingNorm (sndBlock c)) :=
      Nat.le_mul_of_pos_left _ hr
    have hk_nat : k ≤ r * (hammingNorm (fstBlock c) + (k - hammingNorm (sndBlock c))) := by
      rw [Nat.mul_add]; omega
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hk_real : (k : ℝ) ≤
        r * ((hammingNorm (fstBlock c) : ℝ) + ((k - hammingNorm (sndBlock c) : ℕ) : ℝ)) := by
      exact_mod_cast hk_nat
    rw [div_le_iff₀ hr_pos]; linarith
  rcases min_cases (hammingNorm (sndBlock c)) (k - hammingNorm (sndBlock c)) with
    ⟨heq, _⟩ | ⟨heq, _⟩
  · exact (min_le_left _ _).trans (hbranch₁.trans
      (by exact_mod_cast Nat.add_le_add_left (heq ▸ hbal_min) _))
  · exact (min_le_right _ _).trans (hbranch₂.trans
      (by exact_mod_cast Nat.add_le_add_left (heq ▸ hbal_min) _))

/-- Specialization of `isBlockBalancedCode_of_isDesignMatrix_circulant` to `systematicCode A`. -/
theorem isBlockBalancedCode_systematicCode_of_isDesignMatrix_circulant {k d b r : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (hk : 1 ≤ k) (hb : 0 < b) (hr : 0 < r)
    {A : Matrix (Fin k) (Fin k) F} (hcirc : ∃ a : Fin k → F, A = Matrix.circulant a)
    (hA : IsDesignMatrix d b A) (hrow : ∀ i : Fin k, hammingNorm (A i) ≤ r) :
    IsBlockBalancedCode 2 (min ((d : ℝ) / b + 1) ((k : ℝ) / r))
      (systematicCode A : Set (Fin (2 * k) → F)) :=
  isBlockBalancedCode_of_isDesignMatrix_circulant hk hb hr hcirc hA hrow
    (isColGeneratorMatrix_systematicCode A)

/-- Combined distance and balanced-weight theorem for linear codes generated by
`systematicColMatrix A` when `A` is a $(d, b)$-design matrix (`1 ≤ k`, `0 < b`). -/
theorem designMatrix_distance_and_balanced {k d b : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hk : 1 ≤ k) (hb : 0 < b) {A : Matrix (Fin k) (Fin k) F}
    (hA : IsDesignMatrix d b A) {C : LinearCode F (Fin (2 * k))}
    (hG : IsColGeneratorMatrix C (systematicColMatrix A)) :
    (d : ℝ) / b + 1 ≤ ((C : Set (Fin (2 * k) → F)).hammingMinDist : ℝ) ∧
      ∀ {r : ℕ}, 0 < r → (∃ a : Fin k → F, A = Matrix.circulant a) →
        (∀ i : Fin k, hammingNorm (A i) ≤ r) →
          IsBlockBalancedCode 2 (min ((d : ℝ) / b + 1) ((k : ℝ) / r))
            (C : Set (Fin (2 * k) → F)) :=
  ⟨le_hammingMinDist_of_isDesignMatrix hk hb hA hG,
    fun hr hcirc hrow ↦ isBlockBalancedCode_of_isDesignMatrix_circulant hk hb hr hcirc hA hrow hG⟩

end DesignMatrixCodes

/-! ### 4. Sidon Double-Circulant Construction and $(d, 2)$-Design Property -/

section SidonConstruction

/-- Computable `{0, 1}`-indicator vector in `Fin k → R` of `S ⊆ {1, …, k}`, setting coordinate
`i : Fin k` to `1` if `(i : ℕ) + 1 ∈ S` and `0` otherwise. -/
def sidonIndicatorVec (R : Type*) [Zero R] [One R] (k : ℕ) (S : Finset ℕ) : Fin k → R :=
  fun i ↦ if (i : ℕ) + 1 ∈ S then 1 else 0

/-- Defining equation for `sidonIndicatorVec`. -/
theorem sidonIndicatorVec_def (R : Type*) [Zero R] [One R] (k : ℕ) (S : Finset ℕ) :
    sidonIndicatorVec R k S = fun (i : Fin k) ↦ if (i : ℕ) + 1 ∈ S then (1 : R) else 0 := rfl

@[simp, grind =] theorem sidonIndicatorVec_apply (R : Type*) [Zero R] [One R] (k : ℕ)
    (S : Finset ℕ) (i : Fin k) :
    sidonIndicatorVec R k S i = if (i : ℕ) + 1 ∈ S then 1 else 0 := rfl

/-- When `(1 : R) ≠ 0`, coordinate `i` of `sidonIndicatorVec R k S` is nonzero iff
`(i : ℕ) + 1 ∈ S`. -/
theorem sidonIndicatorVec_ne_zero_iff {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {k : ℕ}
    {S : Finset ℕ} {i : Fin k} : sidonIndicatorVec R k S i ≠ 0 ↔ (i : ℕ) + 1 ∈ S := by
  rw [sidonIndicatorVec_apply]; split_ifs with hi
  · exact iff_of_true one_ne_zero hi
  · exact iff_of_false (not_not_intro rfl) hi

/-- Every entry of `sidonIndicatorVec R k S` equals `0` or `1`. -/
theorem sidonIndicatorVec_eq_zero_or_one (R : Type*) [Zero R] [One R] (k : ℕ) (S : Finset ℕ)
    (i : Fin k) : sidonIndicatorVec R k S i = 0 ∨ sidonIndicatorVec R k S i = 1 := by
  rw [sidonIndicatorVec_apply]; split_ifs <;> simp

/-- When `S ⊆ Finset.Icc 1 k` and `(1 : R) ≠ 0`, `sidonIndicatorVec R k S` has Hamming weight
`#S`. -/
theorem hammingNorm_sidonIndicatorVec {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    [DecidableEq R] {k : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 k) :
    hammingNorm (sidonIndicatorVec R k S) = #S := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun (i : Fin k) _ ↦ (i : ℕ) + 1)
    (fun i hi ↦ sidonIndicatorVec_ne_zero_iff.mp (Finset.mem_filter.mp hi).2)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega)) (fun s hs ↦ ?_)
  rcases Finset.mem_Icc.mp (hS hs) with ⟨hs1, hsk⟩
  refine ⟨⟨s - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
  rw [sidonIndicatorVec_ne_zero_iff]; dsimp; rwa [Nat.sub_add_cancel hs1]

/-- The **Sidon double-circulant code** in `Fin (2 * k) → F` associated to `S : Finset ℕ`,
generated by `systematicColMatrix (Matrix.circulant (sidonIndicatorVec F k S))`. -/
noncomputable def sidonDoubleCirculantCode (F : Type*) [Field F] (k : ℕ) (S : Finset ℕ) :
    LinearCode F (Fin (2 * k)) := doubleCirculantCode (sidonIndicatorVec F k S)

/-- Defining equation for `sidonDoubleCirculantCode`. -/
theorem sidonDoubleCirculantCode_def (F : Type*) [Field F] (k : ℕ) (S : Finset ℕ) :
    sidonDoubleCirculantCode F k S = doubleCirculantCode (sidonIndicatorVec F k S) := rfl

/-- `sidonDoubleCirculantCode F k S` is a double-circulant code. -/
theorem isDoubleCirculantCode_sidonDoubleCirculantCode (F : Type*) [Field F] (k : ℕ)
    (S : Finset ℕ) : IsDoubleCirculantCode (sidonDoubleCirculantCode F k S) :=
  isDoubleCirculantCode_doubleCirculantCode (sidonIndicatorVec F k S)

/-- `systematicColMatrix (Matrix.circulant (sidonIndicatorVec F k S))` is a column-generator
matrix for `sidonDoubleCirculantCode F k S`. -/
theorem isColGeneratorMatrix_sidonDoubleCirculantCode (F : Type*) [Field F] (k : ℕ)
    (S : Finset ℕ) :
    IsColGeneratorMatrix (sidonDoubleCirculantCode F k S)
      (systematicColMatrix (Matrix.circulant (sidonIndicatorVec F k S))) := by
  rw [sidonDoubleCirculantCode_def, doubleCirculantCode_def]
  exact isColGeneratorMatrix_systematicCode _

@[simp, grind =] theorem mem_sidonDoubleCirculantCode_iff {F : Type*} [Field F] {k : ℕ}
    {S : Finset ℕ} {c : Fin (2 * k) → F} :
    c ∈ sidonDoubleCirculantCode F k S ↔
      sndBlock c = Matrix.circulant (sidonIndicatorVec F k S) *ᵥ fstBlock c := by
  rw [sidonDoubleCirculantCode_def, mem_doubleCirculantCode_iff]

/-- `sidonDoubleCirculantCode F k S` has dimension `k`. -/
@[simp] theorem finrank_sidonDoubleCirculantCode (F : Type*) [Field F] (k : ℕ) (S : Finset ℕ) :
    Module.finrank F (sidonDoubleCirculantCode F k S) = k := by
  rw [sidonDoubleCirculantCode_def, finrank_doubleCirculantCode]

private lemma fin_sub_val_cast_zmod {m : ℕ} (i j : Fin (m + 1)) :
    (((i - j : Fin (m + 1)) : ℕ) : ZMod (m + 1)) =
      ((i : ℕ) : ZMod (m + 1)) - ((j : ℕ) : ZMod (m + 1)) := by
  have hcast : ((((i - j : Fin (m + 1)) : ℕ) + (j : ℕ) : ℕ) : ZMod (m + 1)) =
      ((i : ℕ) : ZMod (m + 1)) := by
    rw [← ZMod.natCast_mod, ← Fin.val_add (i - j) j, sub_add_cancel]
  rw [Nat.cast_add] at hcast; exact eq_sub_of_add_eq hcast

/-- Every row of `Matrix.circulant (sidonIndicatorVec F k S)` has Hamming weight `#S` whenever
`S ⊆ Finset.Icc 1 k` and `(1 : R) ≠ 0`. -/
theorem hammingNorm_circulant_sidonIndicatorVec_row {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    [DecidableEq R] {k : ℕ} {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 k) (i : Fin k) :
    hammingNorm (Matrix.circulant (sidonIndicatorVec R k S) i) = #S := by
  rw [Matrix.hammingNorm_circulant_row, hammingNorm_sidonIndicatorVec hS_sub]

/-- **Sidon circulant matrices are $(\#S, 2)$-design matrices**: for any additive Sidon subset
`S ⊆ Finset.Icc 1 k` and any carrier `R` with `(1 : R) ≠ 0`,
`Matrix.circulant (sidonIndicatorVec R k S)` is a `(#S, 2)`-design matrix. -/
theorem isDesignMatrix_circulant_sidonIndicatorVec {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    [DecidableEq R] {k : ℕ} {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 k)
    (hS_sidon : Set.IsAddSidon (S : Set ℕ)) :
    IsDesignMatrix #S 2 (Matrix.circulant (sidonIndicatorVec R k S)) := by
  refine ⟨fun j ↦ ?_, fun j₁ j₂ hjne ↦ ?_⟩
  · have hcol : #{i : Fin k | Matrix.circulant (sidonIndicatorVec R k S) i j ≠ 0} =
        hammingNorm (fun i ↦ Matrix.circulant (sidonIndicatorVec R k S) i j) := rfl
    rw [hcol, Matrix.hammingNorm_circulant_col, hammingNorm_sidonIndicatorVec hS_sub]
  · cases k with
    | zero => exact Fin.elim0 j₁
    | succ m =>
      have hk : 1 ≤ m + 1 := Nat.succ_pos m
      let a := sidonIndicatorVec R (m + 1) S
      let δ : ZMod (m + 1) := ((j₂ : ℕ) : ZMod (m + 1)) - ((j₁ : ℕ) : ZMod (m + 1))
      have hδ_ne : δ ≠ 0 := fun h0 ↦ hjne <| Fin.ext <| by
        have hval := congrArg ZMod.val (sub_eq_zero.mp h0)
        rwa [ZMod.val_natCast_of_lt j₂.isLt, ZMod.val_natCast_of_lt j₁.isLt, eq_comm] at hval
      let f : Fin (m + 1) → ℕ × ℕ := fun i ↦
        (((i - j₁ : Fin (m + 1)) : ℕ) + 1, ((i - j₂ : Fin (m + 1)) : ℕ) + 1)
      let Iset : Finset (Fin (m + 1)) :=
        {i : Fin (m + 1) | Matrix.circulant a i j₁ ≠ 0 ∧ Matrix.circulant a i j₂ ≠ 0}
      let T : Finset (ℕ × ℕ) :=
        (S ×ˢ S).filter fun p : ℕ × ℕ ↦ (p.1 : ZMod (m + 1)) - (p.2 : ZMod (m + 1)) = δ
      have hf_maps : Set.MapsTo f (Iset : Set (Fin (m + 1))) (T : Set (ℕ × ℕ)) := by
        intro i hi
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2 with ⟨hi₁, hi₂⟩
        rw [Matrix.circulant_apply, sidonIndicatorVec_ne_zero_iff] at hi₁ hi₂
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi₁, hi₂⟩, ?_⟩)
        dsimp [f, δ]; push_cast
        rw [fin_sub_val_cast_zmod i j₁, fin_sub_val_cast_zmod i j₂]; ring
      have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
        sub_left_inj.mp (Fin.ext (Nat.succ.inj (congrArg Prod.fst h)))
      exact (Finset.card_le_card_of_injOn f hf_maps hf_inj.injOn).trans
        (Finset.card_filter_zmod_sub_le_two_of_isAddSidon_Icc hk hS_sub hS_sidon hδ_ne)

end SidonConstruction

/-! ### 5. Computable Majority-Vote Decoder for Design-Matrix Codes -/

section MatrixDesignDecoder

/-- Computable row support `{j : Fin k | A j i ≠ 0}` of the `i`-th column of
`A : Matrix (Fin k) (Fin k) F`. -/
def colSupport {k : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (A : Matrix (Fin k) (Fin k) F) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun j ↦ A j i ≠ 0

/-- Defining equation for `colSupport`. -/
theorem colSupport_def {k : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (A : Matrix (Fin k) (Fin k) F) (i : Fin k) :
    colSupport A i = Finset.univ.filter fun j ↦ A j i ≠ 0 := rfl

@[simp, grind =] theorem mem_colSupport_iff {k : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    {A : Matrix (Fin k) (Fin k) F} {i j : Fin k} : j ∈ colSupport A i ↔ A j i ≠ 0 := by
  simp [colSupport_def]

/-- The cardinality of `colSupport A i` equals the Hamming weight of column `i` of `A`. -/
theorem card_colSupport_eq_hammingNorm {k : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (A : Matrix (Fin k) (Fin k) F) (i : Fin k) :
    #(colSupport A i) = hammingNorm (fun j ↦ A j i) := rfl

/-- Computable strict-majority vote of `y : Fin k → F` on `S : Finset (Fin k)`: searches
`List.finRange k` for an index `j₀ ∈ S` whose value `y j₀` appears strictly more than `#S / 2`
times in `S`, returning `y j₀` if found and `0` otherwise. -/
def strictMajorityVote {k : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (S : Finset (Fin k)) (y : Fin k → F) : F :=
  match (List.finRange k).find?
      (fun j₀ ↦ decide (j₀ ∈ S ∧ #S < 2 * #(S.filter fun j ↦ y j = y j₀))) with
  | some j₀ => y j₀
  | none => 0

/-- Defining equation for `strictMajorityVote`. -/
theorem strictMajorityVote_def {k : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (S : Finset (Fin k)) (y : Fin k → F) : strictMajorityVote S y =
      match (List.finRange k).find?
          (fun j₀ ↦ decide (j₀ ∈ S ∧ #S < 2 * #(S.filter fun j ↦ y j = y j₀))) with
      | some j₀ => y j₀ | none => 0 := rfl

@[simp] theorem strictMajorityVote_empty {k : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (y : Fin k → F) : strictMajorityVote (∅ : Finset (Fin k)) y = 0 := by
  have hnone : (List.finRange k).find? (fun j₀ ↦ decide (j₀ ∈ (∅ : Finset (Fin k)) ∧
      #(∅ : Finset (Fin k)) < 2 * #((∅ : Finset (Fin k)).filter fun j ↦ y j = y j₀))) = none := by
    rw [List.find?_eq_none]; intro _ _; simp
  rw [strictMajorityVote_def, hnone]

/-- `strictMajorityVote S` depends only on the values of `y` on `S`. -/
theorem strictMajorityVote_congr {k : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    {S : Finset (Fin k)} {y₁ y₂ : Fin k → F} (h : ∀ j ∈ S, y₁ j = y₂ j) :
    strictMajorityVote S y₁ = strictMajorityVote S y₂ := by
  have hpred : (fun j₀ : Fin k ↦ decide (j₀ ∈ S ∧ #S < 2 * #(S.filter fun j ↦ y₁ j = y₁ j₀))) =
      (fun j₀ : Fin k ↦ decide (j₀ ∈ S ∧ #S < 2 * #(S.filter fun j ↦ y₂ j = y₂ j₀))) := by
    ext j₀; by_cases hj₀ : j₀ ∈ S
    · have hfilt : S.filter (fun j ↦ y₁ j = y₁ j₀) = S.filter (fun j ↦ y₂ j = y₂ j₀) :=
        Finset.filter_congr fun j hj ↦ by rw [h j hj, h j₀ hj₀]
      simp [hj₀, hfilt]
    · simp [hj₀]
  let p₂ : Fin k → Bool :=
    fun j₀ ↦ decide (j₀ ∈ S ∧ #S < 2 * #(S.filter fun j ↦ y₂ j = y₂ j₀))
  rw [strictMajorityVote_def, strictMajorityVote_def, hpred]
  change (match (List.finRange k).find? p₂ with | some j₀ => y₁ j₀ | none => 0) =
    (match (List.finRange k).find? p₂ with | some j₀ => y₂ j₀ | none => 0)
  cases hfind : (List.finRange k).find? p₂ with
  | none => rfl
  | some j₀ =>
    have htrue : p₂ j₀ = true := List.find?_some hfind
    exact h j₀ (of_decide_eq_true htrue).1

/-- Whenever a value `α : F` occurs on strictly more than half of the coordinates of `S`,
`strictMajorityVote S y` returns `α`. -/
theorem strictMajorityVote_eq_of_gt_half {k : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    {S : Finset (Fin k)} {y : Fin k → F} {α : F} (hα : #S < 2 * #(S.filter fun j ↦ y j = α)) :
    strictMajorityVote S y = α := by
  let p : Fin k → Bool := fun j₀ ↦ decide (j₀ ∈ S ∧ #S < 2 * #(S.filter fun j ↦ y j = y j₀))
  obtain ⟨j₁, hj₁_filt⟩ := Finset.card_pos.mp (by omega : 0 < #(S.filter fun j ↦ y j = α))
  rcases Finset.mem_filter.mp hj₁_filt with ⟨hj₁S, hyj₁⟩
  have hpj₁ : p j₁ = true := decide_eq_true ⟨hj₁S, by rwa [hyj₁]⟩
  rw [strictMajorityVote_def]
  change (match (List.finRange k).find? p with | some j₀ => y j₀ | none => 0) = α
  cases hfind : (List.finRange k).find? p with
  | none => exact ((List.find?_eq_none.mp hfind j₁ (List.mem_finRange j₁)) hpj₁).elim
  | some j₀ =>
    have htrue : p j₀ = true := List.find?_some hfind
    rcases of_decide_eq_true htrue with ⟨_, hj₀_gt⟩
    by_contra hne_val
    have hdisj : Disjoint (S.filter fun j ↦ y j = y j₀) (S.filter fun j ↦ y j = α) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne_val (h1.symm.trans h2)
    have hcard_le : #(S.filter fun j ↦ y j = y j₀) + #(S.filter fun j ↦ y j = α) ≤ #S :=
      (Finset.card_union_of_disjoint hdisj).symm.trans_le
        (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ S)
          (Finset.filter_subset _ S)))
    omega

/-- Computable bounded-distance decoder for a linear code generated by `systematicColMatrix A`
when `A : Matrix (Fin k) (Fin k) F` is a $(d, b)$-design matrix: computes the discrepancy
`y = A *ᵥ fstBlock w - sndBlock w`, estimates each systematic error coordinate `z i` by strict
majority vote of `(A j i)⁻¹ * y j` across `j ∈ colSupport A i`, reconstructs
`c = systematicColMatrix A *ᵥ (fstBlock w - z)`, and outputs `some c` iff
`2 * b * hammingDist w c < d`. -/
def matrixDesignDecode {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (A : Matrix (Fin k) (Fin k) F) (d b : ℕ) (w : Fin (2 * k) → F) :
    Option (Fin (2 * k) → F) :=
  let y : Fin k → F := A *ᵥ fstBlock w - sndBlock w
  let z : Fin k → F := fun i ↦ strictMajorityVote (colSupport A i) (fun j ↦ (A j i)⁻¹ * y j)
  let c : Fin (2 * k) → F := systematicColMatrix A *ᵥ (fstBlock w - z)
  if 2 * b * hammingDist w c < d then some c else none

/-- Defining equation for `matrixDesignDecode`. -/
theorem matrixDesignDecode_def {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (A : Matrix (Fin k) (Fin k) F) (d b : ℕ) (w : Fin (2 * k) → F) :
    matrixDesignDecode A d b w =
      (let y : Fin k → F := A *ᵥ fstBlock w - sndBlock w
       let z : Fin k → F := fun i ↦ strictMajorityVote (colSupport A i) (fun j ↦ (A j i)⁻¹ * y j)
       let c : Fin (2 * k) → F := systematicColMatrix A *ᵥ (fstBlock w - z)
       if 2 * b * hammingDist w c < d then some c else none) := rfl

/-- When every entry of `A` lies in `{0, 1}`, the normalized majority vote in `matrixDesignDecode`
coincides identically with the unnormalized vote `strictMajorityVote (colSupport A i) y`. -/
theorem matrixDesignDecode_eq_unnormalized_of_zero_one {k : ℕ} {F : Type*} [Field F]
    [DecidableEq F] {A : Matrix (Fin k) (Fin k) F} (hA01 : ∀ j i, A j i = 0 ∨ A j i = 1)
    (d b : ℕ) (w : Fin (2 * k) → F) :
    matrixDesignDecode A d b w =
      (let y : Fin k → F := A *ᵥ fstBlock w - sndBlock w
       let z : Fin k → F := fun i ↦ strictMajorityVote (colSupport A i) y
       let c : Fin (2 * k) → F := systematicColMatrix A *ᵥ (fstBlock w - z)
       if 2 * b * hammingDist w c < d then some c else none) := by
  have hz : ∀ (y : Fin k → F) (i : Fin k),
      strictMajorityVote (colSupport A i) (fun j ↦ (A j i)⁻¹ * y j) =
        strictMajorityVote (colSupport A i) y := fun y i ↦
    strictMajorityVote_congr fun j hj ↦ by
      rcases hA01 j i with h0 | h1
      · exact ((mem_colSupport_iff.mp hj) h0).elim
      · rw [h1, inv_one, one_mul]
  simp only [matrixDesignDecode_def, hz]

private lemma cast_lt_div_two_mul_iff {N d b : ℕ} (hb : 0 < b) :
    (N : ℝ) < (d : ℝ) / (2 * b) ↔ 2 * b * N < d := by
  have h2b : (0 : ℝ) < 2 * b := by positivity
  rw [lt_div_iff₀ h2b]
  refine ⟨fun h ↦ by exact_mod_cast (show ((2 * b * N : ℕ) : ℝ) < d by push_cast; linarith),
    fun h ↦ ?_⟩
  have h' : ((2 * b * N : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast h
  push_cast at h'; linarith

private lemma hammingNorm_sub_eq_hammingDist {ι G : Type*} [Fintype ι] [AddGroup G]
    [DecidableEq G] (w c : ι → G) : hammingNorm (w - c) = hammingDist w c := by
  simp only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]

/-- **Bounded-distance decoding for design-matrix systematic codes**: if `A` is a $(d, b)$-design
matrix over a field `F` (`0 < b`) and `C` has column-generator matrix `systematicColMatrix A`, then
`matrixDesignDecode A d b` is a bounded-distance decoder for `C` of strict radius `d / (2 * b)`. -/
theorem isBoundedDistDecoder_matrixDesignDecode {k d b : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (hb : 0 < b) {A : Matrix (Fin k) (Fin k) F} (hA : IsDesignMatrix d b A)
    {C : LinearCode F (Fin (2 * k))} (hG : IsColGeneratorMatrix C (systematicColMatrix A)) :
    IsBoundedDistDecoder (C : Set (Fin (2 * k) → F)) ((d : ℝ) / (2 * b))
      (matrixDesignDecode A d b) := by
  refine ⟨fun w c' hdec ↦ ?_, fun w c hc hwc ↦ ?_⟩
  · rw [matrixDesignDecode_def] at hdec; dsimp only at hdec
    split_ifs at hdec with hlt; injection hdec with hc'_eq; subst hc'_eq
    exact ⟨(mem_of_isColGeneratorMatrix_iff hG).mpr ⟨_, rfl⟩,
      (cast_lt_div_two_mul_iff hb).mpr hlt⟩
  · have hdist_nat : 2 * b * hammingDist w c < d := (cast_lt_div_two_mul_iff hb).mp hwc
    have hc_snd : sndBlock c = A *ᵥ fstBlock c :=
      mem_systematicCode_iff.mp (eq_systematicCode_of_isColGeneratorMatrix hG ▸ hc)
    let e : Fin (2 * k) → F := w - c
    let e₀ : Fin k → F := fstBlock e
    let e₁ : Fin k → F := sndBlock e
    have he_wt : hammingNorm e₀ + hammingNorm e₁ = hammingDist w c := by
      rw [← hammingNorm_eq_fstBlock_add_sndBlock e, hammingNorm_sub_eq_hammingDist]
    let y : Fin k → F := A *ᵥ fstBlock w - sndBlock w
    have hy_eq : y = A *ᵥ e₀ - e₁ := by
      have hw₀ : fstBlock w = fstBlock c + e₀ := (add_sub_cancel (fstBlock c) (fstBlock w)).symm
      have hw₁ : sndBlock w = A *ᵥ fstBlock c + e₁ := by
        dsimp [e₁, e]; rw [← hc_snd, add_sub_cancel]
      dsimp [y]; rw [hw₀, hw₁, Matrix.mulVec_add]; abel
    have hz_eq : (fun i : Fin k ↦
        strictMajorityVote (colSupport A i) (fun j ↦ (A j i)⁻¹ * y j)) = e₀ := by
      ext i; refine strictMajorityVote_eq_of_gt_half ?_
      let Si := colSupport A i
      let E₀' : Finset (Fin k) := (Finset.univ.filter fun l : Fin k ↦ e₀ l ≠ 0).erase i
      let B₀ : Finset (Fin k) := E₀'.biUnion fun l ↦ Si ∩ colSupport A l
      let E₁ : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ e₁ j ≠ 0
      let Bad : Finset (Fin k) := B₀ ∪ (Si ∩ E₁)
      have hBad_sub : Bad ⊆ Si := Finset.union_subset
        (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left) Finset.inter_subset_left
      have hgood_sub : Si \ Bad ⊆ Si.filter (fun j ↦ (A j i)⁻¹ * y j = e₀ i) := fun j hj ↦ by
        rcases Finset.mem_sdiff.mp hj with ⟨hjSi, hjBad⟩
        have hAji : A j i ≠ 0 := mem_colSupport_iff.mp hjSi
        have hjE₁ : e₁ j = 0 := by
          by_contra he₁j
          exact hjBad (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hjSi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, he₁j⟩⟩))
        have hmul_j : (A *ᵥ e₀) j = A j i * e₀ i :=
          mulVec_apply_eq_mul_of_forall_ne A e₀ j i fun l hl_ne he₀l ↦ by
            by_contra hAjl_ne
            exact hjBad (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l,
              Finset.mem_erase.mpr ⟨hl_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ l, he₀l⟩⟩,
              Finset.mem_inter.mpr ⟨hjSi, mem_colSupport_iff.mpr hAjl_ne⟩⟩))
        refine Finset.mem_filter.mpr ⟨hjSi, ?_⟩
        rw [hy_eq, Pi.sub_apply, hmul_j, hjE₁, sub_zero, inv_mul_cancel_left₀ hAji]
      have hB₀_card : #B₀ ≤ b * hammingNorm e₀ := by
        calc #B₀ ≤ ∑ l ∈ E₀', #(Si ∩ colSupport A l) := Finset.card_biUnion_le
          _ ≤ ∑ _l ∈ E₀', b := Finset.sum_le_sum fun l hl ↦ by
              have heq_set : Si ∩ colSupport A l =
                  ({j : Fin k | A j i ≠ 0 ∧ A j l ≠ 0} : Finset (Fin k)) := by
                ext j; simp [Si, colSupport_def]
              rw [heq_set]; exact hA.card_inter_le (Finset.ne_of_mem_erase hl).symm
          _ ≤ b * hammingNorm e₀ := by
              rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
              exact Nat.mul_le_mul_left b Finset.card_erase_le
      have hE₁_card : #(Si ∩ E₁) ≤ b * hammingNorm e₁ :=
        (Finset.card_le_card Finset.inter_subset_right).trans (Nat.le_mul_of_pos_left _ hb)
      have h2Bad : 2 * #Bad < d := calc
        2 * #Bad ≤ 2 * (#B₀ + #(Si ∩ E₁)) := Nat.mul_le_mul_left 2 (Finset.card_union_le _ _)
        _ ≤ 2 * (b * hammingNorm e₀ + b * hammingNorm e₁) :=
            Nat.mul_le_mul_left 2 (Nat.add_le_add hB₀_card hE₁_card)
        _ = 2 * b * hammingDist w c := by rw [← he_wt]; ring
        _ < d := hdist_nat
      have hd_Si : d ≤ #(colSupport A i) := hA.1 i
      have hsdiff_eq : #(Si \ Bad) + #Bad = #(colSupport A i) :=
        Finset.card_sdiff_add_card_eq_card hBad_sub
      have hgood_le : #(Si \ Bad) ≤ #((colSupport A i).filter fun j ↦ (A j i)⁻¹ * y j = e₀ i) :=
        Finset.card_le_card hgood_sub
      omega
    have hc₀_eq : fstBlock w - e₀ = fstBlock c := sub_sub_cancel (fstBlock w) (fstBlock c)
    have hc_rec : systematicColMatrix A *ᵥ fstBlock c = c := by
      rw [systematicColMatrix_mulVec, ← hc_snd, pairBlocks_fstBlock_sndBlock]
    rw [matrixDesignDecode_def]; dsimp only
    change (if 2 * b * hammingDist w (systematicColMatrix A *ᵥ (fstBlock w -
        fun i ↦ strictMajorityVote (colSupport A i) (fun j ↦ (A j i)⁻¹ * y j))) < d
      then some _ else none) = some c
    rw [hz_eq, hc₀_eq, hc_rec]; simp only [hdist_nat, ↓reduceIte]

/-- Specialization of `isBoundedDistDecoder_matrixDesignDecode` directly to `systematicCode A`. -/
theorem isBoundedDistDecoder_systematicCode_matrixDesignDecode {k d b : ℕ} {F : Type*} [Field F]
    [DecidableEq F] (hb : 0 < b) {A : Matrix (Fin k) (Fin k) F} (hA : IsDesignMatrix d b A) :
    IsBoundedDistDecoder (systematicCode A : Set (Fin (2 * k) → F)) ((d : ℝ) / (2 * b))
      (matrixDesignDecode A d b) :=
  isBoundedDistDecoder_matrixDesignDecode hb hA (isColGeneratorMatrix_systematicCode A)

end MatrixDesignDecoder

/-! ### 6. Main Sidon Double-Circulant Theorems and Explicit Bose–Chowla Family -/

section MainSidonDoubleCirculant

/-- **Pointwise parameters and decoding of Sidon double-circulant codes**: for any finite field `F`
and any nonempty additive Sidon subset `S ⊆ Finset.Icc 1 k`, `sidonDoubleCirculantCode F k S` is a
double-circulant code with minimum distance at least `#S / 2 + 1`, bounded-distance decoded up to
strict radius `#S / 4` by `matrixDesignDecode`, and `(2, min (#S / 2 + 1) (k / #S))`-balanced. -/
theorem sidonDoubleCirculantCode_params {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 k) (hS_ne : S.Nonempty)
    (hS_sidon : Set.IsAddSidon (S : Set ℕ)) :
    IsDoubleCirculantCode (sidonDoubleCirculantCode F k S) ∧
      (#S : ℝ) / 2 + 1 ≤
        ((sidonDoubleCirculantCode F k S : Set (Fin (2 * k) → F)).hammingMinDist : ℝ) ∧
      IsBoundedDistDecoder (sidonDoubleCirculantCode F k S : Set (Fin (2 * k) → F))
        ((#S : ℝ) / 4)
        (matrixDesignDecode (Matrix.circulant (sidonIndicatorVec F k S)) #S 2) ∧
      IsBlockBalancedCode 2 (min ((#S : ℝ) / 2 + 1) ((k : ℝ) / #S))
        (sidonDoubleCirculantCode F k S : Set (Fin (2 * k) → F)) := by
  obtain ⟨s₀, hs₀⟩ := hS_ne
  rcases Finset.mem_Icc.mp (hS_sub hs₀) with ⟨hs₀1, hs₀k⟩
  have hk : 1 ≤ k := hs₀1.trans hs₀k
  have hd_pos : 0 < #S := Finset.card_pos.mpr ⟨s₀, hs₀⟩
  have hdes : IsDesignMatrix #S 2 (Matrix.circulant (sidonIndicatorVec F k S)) :=
    isDesignMatrix_circulant_sidonIndicatorVec (R := F) hS_sub hS_sidon
  have hG := isColGeneratorMatrix_sidonDoubleCirculantCode F k S
  refine ⟨isDoubleCirculantCode_sidonDoubleCirculantCode F k S, ?_, ?_, ?_⟩
  · simpa using le_hammingMinDist_of_isDesignMatrix hk (by decide : 0 < 2) hdes hG
  · have hdec := isBoundedDistDecoder_matrixDesignDecode (by decide : 0 < 2) hdes hG
    have hrad : (#S : ℝ) / (2 * (2 : ℕ)) = (#S : ℝ) / 4 := by norm_num
    exact hrad ▸ hdec
  · refine isBlockBalancedCode_of_isDesignMatrix_circulant hk (by decide : 0 < 2) hd_pos
      ⟨sidonIndicatorVec F k S, rfl⟩ hdes (fun i ↦ ?_) hG
    exact (hammingNorm_circulant_sidonIndicatorVec_row hS_sub i).le

/-- **Infinite-family Sidon-to-double-circulant theorem**: given an infinite index set `I ⊆ ℕ` and
Sidon sets `S k ⊆ Finset.Icc 1 k` of positive cardinality `d k` for `k ∈ I`, over any finite field
`F` there exists an explicit family of double-circulant codes `D k ≤ Fin (2 * k) → F` and decoders
`dec k` achieving distance `≥ d k / 2 + 1`, decoding radius `d k / 4`, and
`(2, min (d k / 2 + 1) (k / d k))`-balanced weight for all `k ∈ I`. -/
theorem sidonDoubleCirculantCode_family (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {I : Set ℕ} (hI : I.Infinite) {S : ℕ → Finset ℕ} {d : ℕ → ℕ}
    (hS : ∀ k ∈ I, S k ⊆ Finset.Icc 1 k ∧ #(S k) = d k ∧ 0 < d k ∧
      Set.IsAddSidon ((S k : Finset ℕ) : Set ℕ)) :
    I.Nonempty ∧ ∃ (D : ∀ k, LinearCode F (Fin (2 * k)))
      (dec : ∀ k, (Fin (2 * k) → F) → Option (Fin (2 * k) → F)), ∀ k ∈ I,
        IsDoubleCirculantCode (D k) ∧
        (d k : ℝ) / 2 + 1 ≤ ((D k : Set (Fin (2 * k) → F)).hammingMinDist : ℝ) ∧
        IsBoundedDistDecoder (D k : Set (Fin (2 * k) → F)) ((d k : ℝ) / 4) (dec k) ∧
        IsBlockBalancedCode 2 (min ((d k : ℝ) / 2 + 1) ((k : ℝ) / d k))
          (D k : Set (Fin (2 * k) → F)) := by
  refine ⟨hI.nonempty, fun k ↦ sidonDoubleCirculantCode F k (S k),
    fun k ↦ matrixDesignDecode (Matrix.circulant (sidonIndicatorVec F k (S k))) (d k) 2,
    fun k hkI ↦ ?_⟩
  rcases hS k hkI with ⟨hsub, hcard, hd_pos, hsidon⟩
  obtain ⟨hdc, hdist, hdec, hbal⟩ := sidonDoubleCirculantCode_params (F := F) hsub
    (Finset.card_pos.mp (hcard.symm ▸ hd_pos)) hsidon
  rw [hcard] at hdist hdec hbal; exact ⟨hdc, hdist, hdec, hbal⟩

/-- Prime-power cardinality formulation of the infinite-family Sidon-to-double-circulant theorem:
for every prime power `q` and infinite sequence of nonempty Sidon subsets `S k ⊆ Finset.Icc 1 k`
(`k ∈ I`) of size `d k`, there exists a finite field `F` of cardinality `q` supporting an explicit
family of double-circulant codes with distance `≥ d k / 2 + 1`, decoding radius `d k / 4`, and
`(2, min (d k / 2 + 1) (k / d k))`-balanced weight. -/
theorem exists_sidonDoubleCirculantCode_family_of_isPrimePow {q : ℕ} (hq : IsPrimePow q)
    {I : Set ℕ} (hI : I.Infinite) {S : ℕ → Finset ℕ} {d : ℕ → ℕ}
    (hS : ∀ k ∈ I, S k ⊆ Finset.Icc 1 k ∧ #(S k) = d k ∧ 0 < d k ∧
      Set.IsAddSidon ((S k : Finset ℕ) : Set ℕ)) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F), Fintype.card F = q ∧
      ∃ (D : ∀ k, LinearCode F (Fin (2 * k)))
        (dec : ∀ k, (Fin (2 * k) → F) → Option (Fin (2 * k) → F)), ∀ k ∈ I,
          IsDoubleCirculantCode (D k) ∧
          (d k : ℝ) / 2 + 1 ≤ ((D k : Set (Fin (2 * k) → F)).hammingMinDist : ℝ) ∧
          IsBoundedDistDecoder (D k : Set (Fin (2 * k) → F)) ((d k : ℝ) / 4) (dec k) ∧
          IsBlockBalancedCode 2 (min ((d k : ℝ) / 2 + 1) ((k : ℝ) / d k))
            (D k : Set (Fin (2 * k) → F)) := by
  classical
  obtain ⟨p, n, hp, hn, rfl⟩ := hq
  have _ : Fact p.Prime := ⟨hp.nat_prime⟩
  let F := GaloisField p n
  let _ : Fintype F := Fintype.ofFinite F
  exact ⟨F, inferInstance, inferInstance, inferInstance,
    Fintype.card_eq_nat_card.trans (GaloisField.card p n hn.ne'),
    (sidonDoubleCirculantCode_family F hI hS).2⟩

/-- **Bose–Chowla Sidon set existence**: for every prime power `q`, there exists an additive Sidon
subset `S ⊆ Finset.Icc 1 (q ^ 2)` of cardinality `q`. -/
theorem exists_sidon_Icc_sq_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (q ^ 2) ∧ #S = q ∧ Set.IsAddSidon (S : Set ℕ) :=
  Nat.exists_isAddSidon_Icc_sq_of_isPrimePow hq

/-- Computable prime specialization of the Bose–Chowla Sidon construction: for every prime `p`,
`Finset.primeBoseChowlaSidon p` is a `p`-element additive Sidon subset of `Finset.Icc 1 (p ^ 2)`. -/
theorem primeBoseChowlaSidon_subset_card_isAddSidon (p : ℕ) [Fact p.Prime] :
    Finset.primeBoseChowlaSidon p ⊆ Finset.Icc 1 (p ^ 2) ∧
      #(Finset.primeBoseChowlaSidon p) = p ∧
      Set.IsAddSidon ((Finset.primeBoseChowlaSidon p : Finset ℕ) : Set ℕ) :=
  ⟨Finset.primeBoseChowlaSidon_subset_Icc p, Finset.card_primeBoseChowlaSidon p,
    Finset.isAddSidon_primeBoseChowlaSidon p⟩

/-- Explicit Sidon-based double-circulant code in `Fin (2 * k) → F` constructed from the computable
Bose–Chowla Sidon set `Finset.explicitBoseChowlaSidon k`. -/
noncomputable def explicitSidonDoubleCirculantCode (F : Type*) [Field F] (k : ℕ) :
    LinearCode F (Fin (2 * k)) := sidonDoubleCirculantCode F k (Finset.explicitBoseChowlaSidon k)

/-- Defining equation for `explicitSidonDoubleCirculantCode`. -/
theorem explicitSidonDoubleCirculantCode_def (F : Type*) [Field F] (k : ℕ) :
    explicitSidonDoubleCirculantCode F k =
      sidonDoubleCirculantCode F k (Finset.explicitBoseChowlaSidon k) := rfl

/-- `explicitSidonDoubleCirculantCode F k` is a double-circulant code. -/
theorem isDoubleCirculantCode_explicitSidonDoubleCirculantCode (F : Type*) [Field F] (k : ℕ) :
    IsDoubleCirculantCode (explicitSidonDoubleCirculantCode F k) :=
  isDoubleCirculantCode_sidonDoubleCirculantCode F k _

@[simp] theorem finrank_explicitSidonDoubleCirculantCode (F : Type*) [Field F] (k : ℕ) :
    Module.finrank F (explicitSidonDoubleCirculantCode F k) = k :=
  finrank_sidonDoubleCirculantCode F k _

/-- Computable rational distance lower-bound parameter
`#(Finset.explicitBoseChowlaSidon k) / 2 : ℚ` of `explicitSidonDoubleCirculantCode F k`. -/
def explicitSidonDistBound (k : ℕ) : ℚ := (#(Finset.explicitBoseChowlaSidon k) : ℚ) / 2
/-- Defining equation for `explicitSidonDistBound`. -/
theorem explicitSidonDistBound_def (k : ℕ) :
    explicitSidonDistBound k = (#(Finset.explicitBoseChowlaSidon k) : ℚ) / 2 := rfl
@[simp] theorem explicitSidonDistBound_zero : explicitSidonDistBound 0 = 0 := by
  simp [explicitSidonDistBound_def]
@[simp] theorem cast_explicitSidonDistBound (k : ℕ) :
    ((explicitSidonDistBound k : ℚ) : ℝ) = (#(Finset.explicitBoseChowlaSidon k) : ℝ) / 2 := by
  rw [explicitSidonDistBound_def]; push_cast; rfl

/-- For every `k : ℕ`, `Real.sqrt k / 4 ≤ (explicitSidonDistBound k : ℝ)`. -/
theorem sqrt_div_four_le_explicitSidonDistBound (k : ℕ) :
    Real.sqrt k / 4 ≤ (explicitSidonDistBound k : ℝ) := by
  rw [cast_explicitSidonDistBound]
  linarith [Finset.sqrt_le_two_mul_card_explicitBoseChowlaSidon k]

/-- Asymptotic $\Omega(\sqrt{k})$ growth of `explicitSidonDistBound`:
`(fun k : ℕ ↦ Real.sqrt k) =O[Filter.atTop] (fun k ↦ (explicitSidonDistBound k : ℝ))`. -/
theorem sqrt_isBigO_explicitSidonDistBound :
    (fun k : ℕ ↦ Real.sqrt k) =O[Filter.atTop] (fun k : ℕ ↦ (explicitSidonDistBound k : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 4 (Filter.Eventually.of_forall fun k ↦ ?_)
  have hnn_d : 0 ≤ (explicitSidonDistBound k : ℝ) := by
    rw [cast_explicitSidonDistBound]; positivity
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg k), Real.norm_of_nonneg hnn_d]
  linarith [sqrt_div_four_le_explicitSidonDistBound k]

/-- Computable bounded-distance decoder for `explicitSidonDoubleCirculantCode F k` up to strict
radius `(explicitSidonDistBound k : ℝ) / 2`. -/
def explicitSidonDoubleCirculantDecode {F : Type*} [Field F] [DecidableEq F] (k : ℕ) :
    (Fin (2 * k) → F) → Option (Fin (2 * k) → F) :=
  matrixDesignDecode (Matrix.circulant (sidonIndicatorVec F k (Finset.explicitBoseChowlaSidon k)))
    #(Finset.explicitBoseChowlaSidon k) 2

/-- Defining equation for `explicitSidonDoubleCirculantDecode`. -/
theorem explicitSidonDoubleCirculantDecode_def {F : Type*} [Field F] [DecidableEq F] (k : ℕ) :
    explicitSidonDoubleCirculantDecode (F := F) k =
      matrixDesignDecode
        (Matrix.circulant (sidonIndicatorVec F k (Finset.explicitBoseChowlaSidon k)))
        #(Finset.explicitBoseChowlaSidon k) 2 := rfl

/-- **Explicit $\Omega(\sqrt{k})$ Sidon double-circulant codes over every finite field**: for every
finite field `F` and every `1 ≤ k`, `explicitSidonDoubleCirculantCode F k` is a double-circulant
code with `Real.sqrt k / 4 ≤ explicitSidonDistBound k`, minimum distance at least
`explicitSidonDistBound k + 1`, computable bounded-distance decoding up to radius
`explicitSidonDistBound k / 2` via `explicitSidonDoubleCirculantDecode k`, and
`(2, explicitSidonDistBound k)`-balanced weight. -/
theorem explicitSidonDoubleCirculantCode_params {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : 1 ≤ k) :
    IsDoubleCirculantCode (explicitSidonDoubleCirculantCode F k) ∧
      Real.sqrt k / 4 ≤ (explicitSidonDistBound k : ℝ) ∧
      (explicitSidonDistBound k : ℝ) + 1 ≤
        ((explicitSidonDoubleCirculantCode F k : Set (Fin (2 * k) → F)).hammingMinDist : ℝ) ∧
      IsBoundedDistDecoder (explicitSidonDoubleCirculantCode F k : Set (Fin (2 * k) → F))
        ((explicitSidonDistBound k : ℝ) / 2) (explicitSidonDoubleCirculantDecode k) ∧
      IsBlockBalancedCode 2 (explicitSidonDistBound k : ℝ)
        (explicitSidonDoubleCirculantCode F k : Set (Fin (2 * k) → F)) := by
  let S := Finset.explicitBoseChowlaSidon k
  obtain ⟨hdc, hdist, hdec, hbal⟩ := sidonDoubleCirculantCode_params (F := F)
    (Finset.explicitBoseChowlaSidon_subset_Icc k) (Finset.explicitBoseChowlaSidon_nonempty hk)
    (Finset.isAddSidon_explicitBoseChowlaSidon k)
  refine ⟨hdc, sqrt_div_four_le_explicitSidonDistBound k, ?_, ?_, ?_⟩
  · rwa [cast_explicitSidonDistBound]
  · have hrad : ((explicitSidonDistBound k : ℝ) / 2) = (#S : ℝ) / 4 := by
      rw [cast_explicitSidonDistBound]; dsimp [S]; ring
    rwa [explicitSidonDoubleCirculantCode_def, explicitSidonDoubleCirculantDecode_def, hrad]
  · have hS_pos : (0 : ℝ) < (#S : ℝ) :=
      Nat.cast_pos.mpr (Finset.one_le_card_explicitBoseChowlaSidon hk)
    have hS_sq : (#S : ℝ) * (#S : ℝ) ≤ (k : ℝ) := (mul_self_le_mul_self (Nat.cast_nonneg _)
      (Finset.card_explicitBoseChowlaSidon_le_sqrt k)).trans_eq
        (Real.mul_self_sqrt (Nat.cast_nonneg k))
    have hS_le_div : (#S : ℝ) ≤ (k : ℝ) / (#S : ℝ) := (le_div_iff₀ hS_pos).mpr hS_sq
    refine hbal.mono ?_
    rw [cast_explicitSidonDistBound]; exact le_min (by linarith) (by linarith)

/-- Asymptotic $\Omega(\sqrt{k})$ minimum-distance growth of
`explicitSidonDoubleCirculantCode F k` over any finite field `F`. -/
theorem sqrt_isBigO_hammingMinDist_explicitSidonDoubleCirculantCode (F : Type*) [Field F]
    [Finite F] [DecidableEq F] :
    (fun k : ℕ ↦ Real.sqrt k) =O[Filter.atTop] (fun k : ℕ ↦
      ((explicitSidonDoubleCirculantCode F k : Set (Fin (2 * k) → F)).hammingMinDist : ℝ)) := by
  let _ : Fintype F := Fintype.ofFinite F
  refine Asymptotics.IsBigO.of_bound 4 (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  obtain ⟨_, hsqrt, hdist, _, _⟩ := explicitSidonDoubleCirculantCode_params (F := F) hk
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg k), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

end MainSidonDoubleCirculant

/-! ### 7. Concrete Non-Binary Witness (`F = ZMod 3`, `k = 25`) -/

section Witness

private lemma card_explicitBoseChowlaSidon_twentyFive :
    #(Finset.explicitBoseChowlaSidon 25) = 5 := by
  have hsqrt : Nat.sqrt 25 = 5 := Nat.sqrt_eq 5
  have hp : max 2 (((Finset.Icc 2 5).filter Nat.Prime).max.unbotD 0) = 5 := by decide
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Finset.explicitBoseChowlaSidon_def]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show ¬ (25 < 4) by decide]
  generalize_proofs hnz; revert hnz; rw [hsqrt, hp]; intro _
  exact Finset.card_primeBoseChowlaSidon 5

/-- **Intended-domain non-binary witness at `k = 25` over `ZMod 3`**:
`#(Finset.explicitBoseChowlaSidon 25) = 5`, `D := explicitSidonDoubleCirculantCode (ZMod 3) 25` is
a `[50, 25]` double-circulant code over $\mathbb{F}_3$ with `4 ≤ (D : Set _).hammingMinDist` and
`IsBlockBalancedCode 2 (7 / 2) (D : Set _)`, and there exists a nonzero codeword `c ∈ D` such that
the single-coordinate corruption `w := c + Pi.single 0 1` (`w ∉ D`, `hammingDist w c = 1 < 5 / 4`)
is uniquely recovered by `explicitSidonDoubleCirculantDecode 25 w = some c`. -/
theorem explicitSidonDoubleCirculantCode_witness_zmod_three_twentyFive :
    #(Finset.explicitBoseChowlaSidon 25) = 5 ∧
      IsDoubleCirculantCode (explicitSidonDoubleCirculantCode (ZMod 3) 25) ∧
      Module.finrank (ZMod 3) (explicitSidonDoubleCirculantCode (ZMod 3) 25) = 25 ∧
      4 ≤ (explicitSidonDoubleCirculantCode (ZMod 3) 25 :
        Set (Fin (2 * 25) → ZMod 3)).hammingMinDist ∧
      IsBlockBalancedCode 2 (7 / 2)
        (explicitSidonDoubleCirculantCode (ZMod 3) 25 : Set (Fin (2 * 25) → ZMod 3)) ∧
      ∃ c ∈ explicitSidonDoubleCirculantCode (ZMod 3) 25, c ≠ 0 ∧
        let w : Fin (2 * 25) → ZMod 3 := c + Pi.single 0 1
        w ∉ explicitSidonDoubleCirculantCode (ZMod 3) 25 ∧
        hammingDist w c = 1 ∧ explicitSidonDoubleCirculantDecode 25 w = some c := by
  have h2_ne_zero : (2 : ZMod 3) ≠ 0 := by decide
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : #(Finset.explicitBoseChowlaSidon 25) = 5 := card_explicitBoseChowlaSidon_twentyFive
  obtain ⟨hdc, hdist_real, hdec, hbal⟩ := sidonDoubleCirculantCode_params (F := ZMod 3)
    (Finset.explicitBoseChowlaSidon_subset_Icc 25)
    (Finset.explicitBoseChowlaSidon_nonempty (by decide : 1 ≤ 25))
    (Finset.isAddSidon_explicitBoseChowlaSidon 25)
  rw [← explicitSidonDoubleCirculantCode_def] at hdc hdist_real hdec hbal
  rw [hcard] at hdist_real hbal
  let D := explicitSidonDoubleCirculantCode (ZMod 3) 25
  have hdist_four : 4 ≤ (D : Set (Fin (2 * 25) → ZMod 3)).hammingMinDist := by
    by_contra hlt
    have hle3 : ((D : Set (Fin (2 * 25) → ZMod 3)).hammingMinDist : ℝ) ≤ 3 := by
      exact_mod_cast (by omega : (D : Set (Fin (2 * 25) → ZMod 3)).hammingMinDist ≤ 3)
    have h72 : (7 / 2 : ℝ) ≤ ((D : Set (Fin (2 * 25) → ZMod 3)).hammingMinDist : ℝ) := by
      dsimp [D]; linarith
    linarith
  have hbal_72 : IsBlockBalancedCode 2 (7 / 2) (D : Set (Fin (2 * 25) → ZMod 3)) := by
    have hmin_eq : min (((5 : ℕ) : ℝ) / 2 + 1) (((25 : ℕ) : ℝ) / (5 : ℕ)) = (7 / 2 : ℝ) := by
      norm_num
    rwa [hmin_eq] at hbal
  let A := Matrix.circulant (sidonIndicatorVec (ZMod 3) 25 (Finset.explicitBoseChowlaSidon 25))
  let m₀ : Fin 25 → ZMod 3 := Pi.single 0 2
  let c : Fin (2 * 25) → ZMod 3 := pairBlocks m₀ (A *ᵥ m₀)
  have hc_mem : c ∈ D := by
    dsimp [D]; rw [explicitSidonDoubleCirculantCode_def, mem_sidonDoubleCirculantCode_iff]
    simp [c, A]
  have hc_ne : c ≠ 0 := fun h0 ↦
    h2_ne_zero (by simpa [c, m₀] using congrFun (congrArg fstBlock h0) 0)
  let w : Fin (2 * 25) → ZMod 3 := c + Pi.single 0 1
  have hdist_wc : hammingDist w c = 1 := by
    have hfilt : (Finset.univ.filter fun j : Fin (2 * 25) ↦ w j ≠ c j) = {0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, w,
        Pi.add_apply, ne_eq, add_eq_left]
      by_cases hj : j = 0 <;> simp [hj]
    rw [hammingDist, hfilt, Finset.card_singleton]
  have hw_notMem : w ∉ D := fun hwD ↦ by
    have hwc_ne : w ≠ c := fun heq ↦ by rw [heq, hammingDist_self] at hdist_wc; omega
    have hle := Set.hammingMinDist_le (C := (D : Set (Fin (2 * 25) → ZMod 3))) hwD hc_mem hwc_ne
    omega
  have hdec_wc : explicitSidonDoubleCirculantDecode 25 w = some c := by
    rw [explicitSidonDoubleCirculantDecode_def]
    exact hdec.eq_some_of_dist_lt hc_mem (by rw [hdist_wc, hcard]; norm_num)
  exact ⟨hcard, hdc, finrank_explicitSidonDoubleCirculantCode (ZMod 3) 25, hdist_four, hbal_72,
    c, hc_mem, hc_ne, hw_notMem, hdist_wc, hdec_wc⟩

end Witness
end Papers.arxiv_2507_13548
