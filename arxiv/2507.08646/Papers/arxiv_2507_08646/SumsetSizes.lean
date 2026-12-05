module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Melvyn B. Nathanson, "Additive sumset sizes with tetrahedral differences", arXiv:2507.08646,
https://arxiv.org/abs/2507.08646. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_08646/README.md. -/

public import PaperLib.Combinatorics.Additive.OrderedSumset
public import Papers.arxiv_2507_08646.Basic

/-!
# Sumset Size Range Problem and Small-Set Evaluations

This module formalizes Section 1 of Melvyn B. Nathanson, "Additive sumset sizes with tetrahedral
differences" (`arXiv:2507.08646`), establishing the fundamental cardinality bounds on `h`-fold
integer sumsets, the arithmetic-progression characterization of the lower endpoint, affine
normalization for integer sets, exact evaluations of `sumsetSizeRange ℤ h k` for small parameters,
and the explicit value `sumsetSizeRange ℤ 3 3 = {7, 9, 10}`.

## Main declarations

* `Papers.arxiv_2507_08646.IsIntArithProg`, `Papers.arxiv_2507_08646.isIntArithProg_def`,
  `Papers.arxiv_2507_08646.isIntArithProg_iff`,
  `Papers.arxiv_2507_08646.isIntArithProg_iff_isAffineEquiv_Icc`,
  `Papers.arxiv_2507_08646.IsIntArithProg.card_nsmul_eq`:
  transparent alias for `Finset.IsArithProgression` on `Finset ℤ`, coordinate-form
  characterization, affine equivalence with `[0, #A - 1]`, and exact cardinality
  `#(h • A) = h * (#A - 1) + 1`.
* `Papers.arxiv_2507_08646.card_nsmul_ge_of_card_pos`,
  `Papers.arxiv_2507_08646.basicIneq_int`,
  `Papers.arxiv_2507_08646.card_nsmul_eq_iff_isIntArithProg`: lower and upper bounds on `#(h • A)`
  and the sharp arithmetic-progression endpoint characterization for `2 ≤ h ∨ #A ≤ 2`.
* `Papers.arxiv_2507_08646.exists_isNormalized_isAffineEquiv_int`,
  `Papers.arxiv_2507_08646.isAffineEquiv_zero_one_of_card_two`: affine normalization to a
  normalized set (`0 ∈ B`, `B ⊆ ℕ`, `gcd B = 1`) for `2 ≤ #A`, and affine equivalence of every
  `2`-element integer finset to `{0, 1}`.
* `Papers.arxiv_2507_08646.sumsetSizeRange_int_subset_Icc`,
  `Papers.arxiv_2507_08646.sumsetSizeRange_int_four_subset`:
  range inclusion `sumsetSizeRange ℤ h k ⊆ Set.Icc (h * (k - 1) + 1) ...`.
* `Papers.arxiv_2507_08646.sumsetSizeRange_int_one_right`,
  `Papers.arxiv_2507_08646.sumsetSizeRange_int_one_left`,
  `Papers.arxiv_2507_08646.sumsetSizeRange_int_two_right`,
  `Papers.arxiv_2507_08646.sumsetSizeRange_int_two_left`,
  `Papers.arxiv_2507_08646.sumsetSizeRange_int_three_right`: exact evaluations for `k = 1`,
  `h = 1`, `k = 2`, `h = 2` (Erdős–Szemerédi), and `k = 3` (Nathanson).
* `Papers.arxiv_2507_08646.three_nsmul_zero_one_two`,
  `Papers.arxiv_2507_08646.three_nsmul_zero_one_three`,
  `Papers.arxiv_2507_08646.three_nsmul_zero_one_four`,
  `Papers.arxiv_2507_08646.three_three_witness_subset`,
  `Papers.arxiv_2507_08646.eight_notMem_sumsetSizeRange_three_three`,
  `Papers.arxiv_2507_08646.sumsetSizeRange_int_three_three`: explicit evaluation
  `sumsetSizeRange ℤ 3 3 = {7, 9, 10}`.

## Source correspondence

Corresponds to Section 1 (`\label{h-adic:basicIneq}`, affine
normalization, and the section's evaluations of `\mathcal{R}_{\mathbf{Z}}(h,k)`) in
`Nathanson-Tetrahedral_differences.tex` (`arXiv:2507.08646`).

## Formalization Notes

In Section 1 (`Nathanson-Tetrahedral_differences.tex`), the assertion that $|hA| = h(k - 1) + 1$
holds if and only if $A$ is an arithmetic progression of length $k$ omits the condition $h \ge 2$
or $k \le 2$; at $h = 1$, every $k$-element subset satisfies $|1A| = k = 1(k - 1) + 1$. The
formalized equivalence `card_nsmul_eq_iff_isIntArithProg` includes `(2 ≤ h ∨ #A ≤ 2)`.
-/

@[expose] public section

namespace Papers.arxiv_2507_08646

open Finset
open PaperLib.Finset
open scoped Pointwise

/-! ### Arithmetic Progressions and the Lower Endpoint -/

section ArithProg

/-- A finite set `A : Finset ℤ` is an integer arithmetic progression (`Finset.IsArithProgression`).
-/
abbrev IsIntArithProg (A : Finset ℤ) : Prop :=
  A.IsArithProgression

/-- Coordinate-form characterization of `IsIntArithProg`: `IsIntArithProg A` holds if and only if
there exist `a : ℤ` and `0 < d` such that `A = {a + j * d | 0 ≤ j < #A}`. -/
theorem isIntArithProg_iff {A : Finset ℤ} :
    IsIntArithProg A ↔
      ∃ a d : ℤ, 0 < d ∧ A = (Finset.range #A).image (fun j : ℕ ↦ a + (j : ℤ) * d) := by
  rw [IsIntArithProg, Finset.isArithProgression_iff_card_le_one_or_pos]
  constructor
  · rintro (h1 | ⟨a, d, hd, hA⟩)
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1
      · obtain rfl := Finset.card_eq_zero.mp h0
        exact ⟨0, 1, zero_lt_one, by simp⟩
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨a, 1, zero_lt_one, by simp⟩
    · refine ⟨a, d, hd, ?_⟩
      simpa only [nsmul_eq_mul] using hA
  · rintro ⟨a, d, hd, hA⟩
    refine Or.inr ⟨a, d, hd, ?_⟩
    simpa only [nsmul_eq_mul] using hA

/-- Propositional equality expressing `IsIntArithProg` in coordinate form. -/
theorem isIntArithProg_def (A : Finset ℤ) :
    IsIntArithProg A =
      (∃ a d : ℤ, 0 < d ∧ A = (Finset.range #A).image (fun j : ℕ ↦ a + (j : ℤ) * d)) :=
  propext isIntArithProg_iff

private lemma isIntArithProg_singleton (a : ℤ) : IsIntArithProg ({a} : Finset ℤ) :=
  Finset.isArithProgression_of_card_le_two (by simp)

/-- A nonempty finite set of integers `A` is an arithmetic progression if and only if it is
affinely equivalent to `Finset.Icc 0 ((#A : ℤ) - 1)`. -/
theorem isIntArithProg_iff_isAffineEquiv_Icc {A : Finset ℤ} (hA : 1 ≤ #A) :
    IsIntArithProg A ↔ IsAffineEquiv A (Icc 0 ((#A : ℤ) - 1)) := by
  constructor
  · intro hAp
    obtain ⟨a, d, hd, hA_eq⟩ := isIntArithProg_iff.mp hAp
    have hd_q : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne'
    refine isAffineEquiv_iff.mpr ⟨(d : ℚ)⁻¹, -(a : ℚ) * (d : ℚ)⁻¹, inv_ne_zero hd_q, ?_⟩
    ext q
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hjn : j.natAbs < #A := by omega
      have hj_eq : (j.natAbs : ℤ) = j := Int.natAbs_of_nonneg hj.1
      have hx_mem : a + (j.natAbs : ℤ) * d ∈ A := by
        rw [hA_eq]; exact mem_image_of_mem _ (mem_range.mpr hjn)
      refine ⟨a + (j.natAbs : ℤ) * d, hx_mem, ?_⟩
      rw [hj_eq]; push_cast; field_simp [hd_q]; ring
    · rintro ⟨x, hx, rfl⟩
      rw [hA_eq] at hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      rw [mem_range] at hj
      refine ⟨(j : ℤ), ⟨by omega, by omega⟩, ?_⟩
      push_cast; field_simp [hd_q]; ring
  · intro hAff
    rcases eq_or_lt_of_le hA with h1 | h2
    · obtain ⟨a, rfl⟩ := card_eq_one.mp h1.symm
      exact isIntArithProg_singleton a
    · let B : Finset ℤ := Icc 0 ((#A : ℤ) - 1)
      obtain ⟨l, μ, hl, hAB⟩ := isAffineEquiv_iff.mp hAff.symm
      have h0_mem : μ ∈ A.image (Int.cast : ℤ → ℚ) := by
        rw [hAB]
        refine mem_image.mpr ⟨0, mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
        simp
      have h1_mem : l + μ ∈ A.image (Int.cast : ℤ → ℚ) := by
        rw [hAB]
        refine mem_image.mpr ⟨1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        simp
      obtain ⟨a₀, _, ha₀_eq⟩ := mem_image.mp h0_mem
      obtain ⟨a₁, _, ha₁_eq⟩ := mem_image.mp h1_mem
      let d₀ : ℤ := a₁ - a₀
      have hl_eq : l = (d₀ : ℚ) := by
        dsimp only [d₀]
        push_cast
        linarith
      have hd₀_ne : d₀ ≠ 0 := by
        intro hd0
        apply hl
        rw [hl_eq, hd0, Int.cast_zero]
      have hA_eq_d0 : A = (range #A).image (fun j : ℕ ↦ a₀ + (j : ℤ) * d₀) := by
        ext x
        rw [mem_image]
        constructor
        · intro hx
          have hxq : (x : ℚ) ∈ B.image (fun j : ℤ ↦ l * j + μ) := by
            rw [← hAB]
            exact mem_image_of_mem _ hx
          obtain ⟨j, hj, hj_eq⟩ := mem_image.mp hxq
          rw [mem_Icc] at hj
          have hq : (x : ℚ) = ((a₀ + j * d₀ : ℤ) : ℚ) := by
            rw [← hj_eq, hl_eq, ← ha₀_eq]
            push_cast
            ring
          have hx_eq : x = a₀ + j * d₀ := Int.cast_injective hq
          refine ⟨j.natAbs, mem_range.mpr (by omega), ?_⟩
          rw [Int.natAbs_of_nonneg hj.1]
          exact hx_eq.symm
        · rintro ⟨j, hj, rfl⟩
          rw [mem_range] at hj
          have hq : ((a₀ + (j : ℤ) * d₀ : ℤ) : ℚ) ∈ A.image (Int.cast : ℤ → ℚ) := by
            rw [hAB]
            refine mem_image.mpr ⟨(j : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            rw [hl_eq, ← ha₀_eq]
            push_cast
            ring
          obtain ⟨x, hx, hxq⟩ := mem_image.mp hq
          exact Int.cast_injective hxq ▸ hx
      rcases lt_or_gt_of_ne hd₀_ne with hd_neg | hd_pos
      · refine isIntArithProg_iff.mpr ⟨a₀ + ((#A : ℤ) - 1) * d₀, -d₀, by omega, ?_⟩
        conv_lhs => rw [hA_eq_d0]
        ext x
        simp only [mem_image]
        have hswap : ∀ j < #A, #A - 1 - j < #A ∧
            a₀ + ((#A : ℤ) - 1) * d₀ + ((#A - 1 - j : ℕ) : ℤ) * (-d₀) = a₀ + (j : ℤ) * d₀ := by
          intro j hj
          have hj_cast : ((#A - 1 - j : ℕ) : ℤ) = (#A : ℤ) - 1 - (j : ℤ) := by omega
          exact ⟨by omega, by rw [hj_cast]; ring⟩
        constructor
        · rintro ⟨j, hj, rfl⟩
          rw [mem_range] at hj
          exact ⟨#A - 1 - j, mem_range.mpr (hswap j hj).1, (hswap j hj).2⟩
        · rintro ⟨j, hj, rfl⟩
          rw [mem_range] at hj
          refine ⟨#A - 1 - j, mem_range.mpr (by omega), ?_⟩
          have hj_cast : ((#A - 1 - j : ℕ) : ℤ) = (#A : ℤ) - 1 - (j : ℤ) := by omega
          rw [hj_cast]; ring
      · exact isIntArithProg_iff.mpr ⟨a₀, d₀, hd_pos, hA_eq_d0⟩

/-- If `A : Finset ℤ` is a nonempty arithmetic progression, then `#(h • A) = h * (#A - 1) + 1`
for every `h : ℕ`. -/
theorem IsIntArithProg.card_nsmul_eq {A : Finset ℤ} (hAp : IsIntArithProg A)
    (hA : 1 ≤ #A) (h : ℕ) : #(h • A) = h * (#A - 1) + 1 := by
  have hAff : IsAffineEquiv A (Icc 0 ((#A : ℤ) - 1)) :=
    (isIntArithProg_iff_isAffineEquiv_Icc hA).mp hAp
  have hcard : #(h • A) = #(h • Icc 0 ((#A : ℤ) - 1)) := hAff.card_nsmul_eq h
  have hle : (0 : ℤ) ≤ (#A : ℤ) - 1 := by omega
  have hcard_z : (#(h • Icc 0 ((#A : ℤ) - 1)) : ℤ) = (h : ℤ) * (((#A : ℤ) - 1) - 0) + 1 :=
    card_nsmul_Icc_int hle h
  rw [← hcard] at hcard_z
  have hsub : ((#A - 1 : ℕ) : ℤ) = (#A : ℤ) - 1 := by omega
  have heq_z : (#(h • A) : ℤ) = ((h * (#A - 1) + 1 : ℕ) : ℤ) := by
    push_cast
    rw [hsub]
    linarith
  exact Int.natCast_inj.mp heq_z

/-- Lower bound on the `h`-fold pointwise sumset cardinality of a nonempty finite set of integers:
`h * (#A - 1) + 1 ≤ #(h • A)`. -/
theorem card_nsmul_ge_of_card_pos {A : Finset ℤ} {h : ℕ} (hA : 1 ≤ #A) :
    h * (#A - 1) + 1 ≤ #(h • A) :=
  Finset.card_nsmul_ge_int (Finset.card_pos.mp hA) h

/-- Fundamental cardinality bounds on `h`-fold integer sumsets (`\eqref{h-adic:basicIneq}`):
for `#A = k` with `1 ≤ k` and any `h : ℕ`,
`h * (k - 1) + 1 ≤ #(h • A) ∧ #(h • A) ≤ (h + k - 1).choose (k - 1)`. -/
theorem basicIneq_int {A : Finset ℤ} {h k : ℕ} (hA : #A = k) (hk : 1 ≤ k) :
    h * (k - 1) + 1 ≤ #(h • A) ∧ #(h • A) ≤ (h + k - 1).choose (k - 1) := by
  have hk_pos : 1 ≤ #A := hA ▸ hk
  refine ⟨?_, ?_⟩
  · simpa [hA] using card_nsmul_ge_of_card_pos (h := h) hk_pos
  · simpa [hA] using card_nsmul_le_choose_sub_one (h := h) hk_pos

/-- Sharp arithmetic-progression endpoint characterization: for `1 ≤ h`, `1 ≤ #A`, and
`2 ≤ h ∨ #A ≤ 2`, `#(h • A) = h * (#A - 1) + 1` if and only if `IsIntArithProg A`. -/
theorem card_nsmul_eq_iff_isIntArithProg {A : Finset ℤ} {h : ℕ}
    (hh : 1 ≤ h) (hA : 1 ≤ #A) (hor : 2 ≤ h ∨ #A ≤ 2) :
    #(h • A) = h * (#A - 1) + 1 ↔ IsIntArithProg A := by
  constructor
  · intro hcard
    rcases eq_or_lt_of_le hA with hA1 | hA2
    · obtain ⟨a, rfl⟩ := card_eq_one.mp hA1.symm
      exact isIntArithProg_singleton a
    · rcases eq_or_lt_of_le hh with rfl | hh2
      · have h2 : #A = 2 := by omega
        exact Finset.isArithProgression_of_card_le_two h2.le
      · have hsplit : h • A = (h - 2) • A + 2 • A := by
          rw [← add_nsmul, Nat.sub_add_cancel hh2]
        have hAne : A.Nonempty := card_pos.mp hA
        have hlow1 : (h - 2) * (#A - 1) + 1 ≤ #((h - 2) • A) := card_nsmul_ge_of_card_pos hA
        have hlow2 : 2 * (#A - 1) + 1 ≤ #(2 • A) := card_nsmul_ge_of_card_pos hA
        have hne1 : ((h - 2) • A).Nonempty := card_pos.mp (by omega)
        have hne2 : (2 • A).Nonempty := card_pos.mp (by omega)
        have hadd := card_add_ge_of_nonempty hne1 hne2
        rw [← hsplit, hcard] at hadd
        have h2card : #(A + A) = 2 * #A - 1 := by
          have hmul : (h - 2) * (#A - 1) + 2 * (#A - 1) = h * (#A - 1) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hh2]
          rw [← two_nsmul]
          omega
        exact (Finset.card_add_self_eq_iff_isArithProgression hAne).mp h2card
  · intro hAp
    exact hAp.card_nsmul_eq hA h

end ArithProg

/-! ### Affine Normalization of Integer Finsets -/

section AffineNormalization

/-- Every finite set `A : Finset ℤ` with `2 ≤ #A` is rationally affinely equivalent to a normalized
finite set `B : Finset ℤ` (`0 ∈ B`, `B ⊆ ℕ`, and `gcd B = 1`). -/
theorem exists_isNormalized_isAffineEquiv_int {A : Finset ℤ} (hA : 2 ≤ #A) :
    ∃ B : Finset ℤ, IsNormalized B ∧ IsAffineEquiv A B :=
  PaperLib.Finset.exists_isNormalized_isAffineEquiv hA

/-- Every `2`-element finite set of integers is rationally affinely equivalent to `{0, 1}`. -/
theorem isAffineEquiv_zero_one_of_card_two {A : Finset ℤ} (hA : #A = 2) :
    IsAffineEquiv A ({0, 1} : Finset ℤ) :=
  PaperLib.Finset.card_eq_two_isAffineEquiv hA (by decide)

end AffineNormalization

/-! ### Sumset Size Range Inclusions and Small-Parameter Evaluations -/

section RangeSubset

/-- Range inclusion (`\eqref{h-adic:basicSubset}`): for `1 ≤ k` and any `h : ℕ`,
`sumsetSizeRange ℤ h k ⊆ Set.Icc (h * (k - 1) + 1) ((h + k - 1).choose (k - 1))`. -/
theorem sumsetSizeRange_int_subset_Icc {h k : ℕ} (hk : 1 ≤ k) :
    sumsetSizeRange ℤ h k ⊆ Set.Icc (h * (k - 1) + 1) ((h + k - 1).choose (k - 1)) := by
  intro m hm
  rw [mem_sumsetSizeRange_iff] at hm
  obtain ⟨A, hA, rfl⟩ := hm
  exact basicIneq_int hA hk

/-- Specialization of `sumsetSizeRange_int_subset_Icc` to `k = 4`:
for any `h : ℕ`, `sumsetSizeRange ℤ h 4 ⊆ Set.Icc (3 * h + 1) ((h + 3).choose 3)`. -/
theorem sumsetSizeRange_int_four_subset (h : ℕ) :
    sumsetSizeRange ℤ h 4 ⊆ Set.Icc (3 * h + 1) ((h + 3).choose 3) := by
  simpa [mul_comm h 3] using sumsetSizeRange_int_subset_Icc (h := h) (k := 4) (by decide)

end RangeSubset

section SmallEvaluations

/-- For every `h : ℕ`, `sumsetSizeRange ℤ h 1 = {1}`. -/
theorem sumsetSizeRange_int_one_right (h : ℕ) : sumsetSizeRange ℤ h 1 = {1} := by
  ext m
  rw [mem_sumsetSizeRange_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA
    rw [Finset.nsmul_singleton, Finset.card_singleton]
  · rintro rfl
    refine ⟨{0}, Finset.card_singleton 0, ?_⟩
    rw [Finset.nsmul_singleton, Finset.card_singleton]

/-- For every `k : ℕ`, `sumsetSizeRange ℤ 1 k = {k}`. -/
theorem sumsetSizeRange_int_one_left (k : ℕ) : sumsetSizeRange ℤ 1 k = {k} := by
  ext m
  rw [mem_sumsetSizeRange_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩
    rw [one_nsmul, hA]
  · intro hm
    rw [hm]
    rcases eq_or_ne k 0 with rfl | hk
    · refine ⟨∅, Finset.card_empty, ?_⟩
      rw [one_nsmul, Finset.card_empty]
    · refine ⟨Finset.Icc 0 ((k : ℤ) - 1), ?_, ?_⟩
      · rw [Int.card_Icc]
        omega
      · rw [one_nsmul, Int.card_Icc]
        omega

/-- For every `h : ℕ`, `sumsetSizeRange ℤ h 2 = {h + 1}`. -/
theorem sumsetSizeRange_int_two_right (h : ℕ) : sumsetSizeRange ℤ h 2 = {h + 1} := by
  ext m
  rw [mem_sumsetSizeRange_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩
    have hIcc : #(Finset.Icc (0 : ℤ) 1) = 2 := by decide
    have hAff : IsAffineEquiv A (Finset.Icc (0 : ℤ) 1) :=
      PaperLib.Finset.card_eq_two_isAffineEquiv hA hIcc
    have hcard_z : (#(h • A) : ℤ) = (h : ℤ) * (1 - 0) + 1 := by
      rw [hAff.card_nsmul_eq h]
      exact PaperLib.Finset.card_nsmul_Icc_int (by omega) h
    omega
  · rintro rfl
    have hIcc : #(Finset.Icc (0 : ℤ) 1) = 2 := by decide
    have hcard_z : (#(h • Finset.Icc (0 : ℤ) 1) : ℤ) = (h : ℤ) * (1 - 0) + 1 :=
      PaperLib.Finset.card_nsmul_Icc_int (by omega) h
    exact ⟨Finset.Icc (0 : ℤ) 1, hIcc, by omega⟩

/-- **Erdős–Szemerédi theorem**: for every `1 ≤ k`,
`sumsetSizeRange ℤ 2 k = Set.Icc (2 * k - 1) ((k + 1).choose 2)`. -/
theorem sumsetSizeRange_int_two_left {k : ℕ} (hk : 1 ≤ k) :
    sumsetSizeRange ℤ 2 k = Set.Icc (2 * k - 1) ((k + 1).choose 2) := by
  calc sumsetSizeRange ℤ 2 k
      = Finset.sumsetSizeSet ℤ 2 k := sumsetSizeRange_eq_sumsetSizeSet ℤ 2 k
    _ = Set.Icc (2 * k - 1) (k * (k + 1) / 2) := Finset.two_sumsetSizeSet_int_eq hk
    _ = Set.Icc (2 * k - 1) ((k + 1).choose 2) := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm k (k + 1)]

private def triGrid (h : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (h + 1)) ×ˢ (Finset.range (h + 1))).filter (fun p ↦ p.1 + p.2 ≤ h)

private lemma mem_triGrid_iff {h : ℕ} {p : ℕ × ℕ} :
    p ∈ triGrid h ↔ p.1 + p.2 ≤ h := by
  simp only [triGrid, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private lemma card_triGrid (h : ℕ) : #(triGrid h) = (h + 2).choose 2 := by
  induction h with
  | zero =>
    have h0 : triGrid 0 = {(0, 0)} := by decide
    rw [h0, Finset.card_singleton]
    rfl
  | succ h ih =>
    let G₁ := (triGrid (h + 1)).filter (fun p ↦ p.1 + p.2 ≤ h)
    let G₂ := (triGrid (h + 1)).filter (fun p ↦ ¬ p.1 + p.2 ≤ h)
    have hsplit : #G₁ + #G₂ = #(triGrid (h + 1)) :=
      (triGrid (h + 1)).card_filter_add_card_filter_not (fun p ↦ p.1 + p.2 ≤ h)
    have hG₁ : G₁ = triGrid h := by
      ext p
      simp only [G₁, Finset.mem_filter, mem_triGrid_iff]
      omega
    have hG₂ : G₂ = (Finset.range (h + 2)).image (fun j ↦ (j, h + 1 - j)) := by
      ext ⟨j, k⟩
      simp only [G₂, Finset.mem_filter, mem_triGrid_iff, Finset.mem_image, Finset.mem_range,
        Prod.mk.injEq]
      constructor
      · intro hp; exact ⟨j, by omega, rfl, by omega⟩
      · rintro ⟨j', hj', rfl, rfl⟩; omega
    have hG₂_card : #G₂ = h + 2 := by
      rw [hG₂, Finset.card_image_of_injective _ (fun a b hab ↦ (Prod.mk.injEq _ _ _ _).mp hab |>.1),
        Finset.card_range]
    have hpas : (h + 3).choose 2 = (h + 2).choose 1 + (h + 2).choose 2 :=
      Nat.choose_succ_succ (h + 2) 1
    rw [Nat.choose_one_right] at hpas
    rw [← hsplit, hG₁, ih, hG₂_card, hpas, add_comm]

private lemma card_triGrid_filter_lt (h b : ℕ) :
    #((triGrid h).filter (fun p ↦ p.1 < b)) =
      (h + 2).choose 2 - (if h < b then 0 else (h - b + 2).choose 2) := by
  have hsum := (triGrid h).card_filter_add_card_filter_not (fun p ↦ p.1 < b)
  rw [card_triGrid] at hsum
  split_ifs with hlt
  · have hempty : (triGrid h).filter (fun p ↦ ¬ p.1 < b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp; rw [mem_triGrid_iff] at hp; omega
    rw [hempty, Finset.card_empty] at hsum; omega
  · have hbij : #((triGrid h).filter (fun p ↦ ¬ p.1 < b)) = #(triGrid (h - b)) := by
      refine Finset.card_nbij' (fun p ↦ (p.1 - b, p.2)) (fun q ↦ (q.1 + b, q.2)) ?_ ?_ ?_ ?_
      · intro p hp; rw [Finset.mem_coe, Finset.mem_filter, mem_triGrid_iff] at hp
        rw [Finset.mem_coe, mem_triGrid_iff]; dsimp; omega
      · intro q hq; rw [Finset.mem_coe, mem_triGrid_iff] at hq
        rw [Finset.mem_coe, Finset.mem_filter, mem_triGrid_iff]; dsimp; omega
      · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
        exact Prod.ext (by dsimp; omega) rfl
      · intro q _; exact Prod.ext (by dsimp; omega) rfl
    rw [hbij, card_triGrid] at hsum; omega

private lemma mem_nsmul_triple_zero_iff (a b h : ℕ) (z : ℤ) :
    z ∈ h • ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) ↔
      ∃ j k : ℕ, j + k ≤ h ∧ z = (j : ℤ) * a + (k : ℤ) * b := by
  induction h generalizing z with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero]
    constructor
    · rintro rfl
      exact ⟨0, 0, le_rfl, by simp⟩
    · rintro ⟨j, k, hjk, rfl⟩
      have hj0 : j = 0 := by omega
      have hk0 : k = 0 := by omega
      simp [hj0, hk0]
  | succ h ih =>
    rw [succ_nsmul, Finset.mem_add]
    constructor
    · rintro ⟨y, hy, x, hx, rfl⟩
      obtain ⟨j, k, hjk, rfl⟩ := (ih y).mp hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨j, k, by omega, by ring⟩
      · exact ⟨j + 1, k, by omega, by push_cast; ring⟩
      · exact ⟨j, k + 1, by omega, by push_cast; ring⟩
    · rintro ⟨j, k, hjk, rfl⟩
      rcases lt_or_eq_of_le hjk with hlt | heq
      · refine ⟨(j : ℤ) * a + (k : ℤ) * b, (ih _).mpr ⟨j, k, by omega, rfl⟩,
          0, Finset.mem_insert_self _ _, by ring⟩
      · cases j with
        | zero =>
          have hk : 1 ≤ k := by omega
          refine ⟨(0 : ℤ) * a + ((k - 1 : ℕ) : ℤ) * b,
            (ih _).mpr ⟨0, k - 1, by omega, rfl⟩,
            (b : ℤ),
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
          have hk_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          rw [hk_cast]
          ring
        | succ j' =>
          refine ⟨((j' : ℤ) * a + (k : ℤ) * b),
            (ih _).mpr ⟨j', k, by omega, rfl⟩,
            (a : ℤ), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            ?_⟩
          push_cast
          ring

private lemma card_nsmul_triple_zero {h a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    #(h • ({0, (a : ℤ), (b : ℤ)} : Finset ℤ)) =
      (h + 2).choose 2 - (if h < b then 0 else (h - b + 2).choose 2) := by
  let P : Finset (ℕ × ℕ) := (triGrid h).filter (fun p ↦ p.1 < b)
  let eval : ℕ × ℕ → ℤ := fun p ↦ (p.1 : ℤ) * a + (p.2 : ℤ) * b
  have himg : h • ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) = P.image eval := by
    ext z
    rw [mem_nsmul_triple_zero_iff, Finset.mem_image]
    constructor
    · rintro ⟨j, k, hjk, rfl⟩
      have hdescent : ∀ j₀ k₀ : ℕ, j₀ + k₀ ≤ h →
          ∃ j₁ k₁ : ℕ, j₁ + k₁ ≤ h ∧ j₁ < b ∧
            (j₁ : ℤ) * a + (k₁ : ℤ) * b = (j₀ : ℤ) * a + (k₀ : ℤ) * b := by
        intro j₀
        induction j₀ using Nat.strong_induction_on with
        | ind j₀ ih =>
          intro k₀ hjk₀
          by_cases hjb : j₀ < b
          · exact ⟨j₀, k₀, hjk₀, hjb, rfl⟩
          · have hlt : j₀ - b < j₀ := by omega
            have hsum : (j₀ - b) + (k₀ + a) ≤ h := by omega
            obtain ⟨j₁, k₁, hjk₁, hj₁b, heq⟩ := ih (j₀ - b) hlt (k₀ + a) hsum
            refine ⟨j₁, k₁, hjk₁, hj₁b, heq.trans ?_⟩
            have hj_cast : ((j₀ - b : ℕ) : ℤ) = (j₀ : ℤ) - (b : ℤ) := by omega
            push_cast
            rw [hj_cast]
            ring
      obtain ⟨j₁, k₁, hjk₁, hj₁b, heq⟩ := hdescent j k hjk
      exact ⟨(j₁, k₁), Finset.mem_filter.mpr ⟨mem_triGrid_iff.mpr hjk₁, hj₁b⟩, heq⟩
    · rintro ⟨⟨j, k⟩, hjk, rfl⟩
      rw [Finset.mem_filter, mem_triGrid_iff] at hjk
      exact ⟨j, k, hjk.1, rfl⟩
  have hinj : (P : Set (ℕ × ℕ)).InjOn eval := by
    rintro ⟨j₁, k₁⟩ h₁ ⟨j₂, k₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    dsimp only [eval] at heq
    have hj_le : ∀ p₁ p₂ q₁ q₂ : ℕ, p₁ < b → p₂ < b →
        (p₁ : ℤ) * a + (q₁ : ℤ) * b = (p₂ : ℤ) * a + (q₂ : ℤ) * b → p₁ ≤ p₂ → p₁ = p₂ := by
      intro p₁ p₂ q₁ q₂ hp₁ hp₂ hpq hle
      have hq : q₂ ≤ q₁ := by nlinarith
      have hnat : (p₂ - p₁) * a = (q₁ - q₂) * b := by
        have h1z : ((p₂ - p₁ : ℕ) : ℤ) = (p₂ : ℤ) - (p₁ : ℤ) := by omega
        have h2z : ((q₁ - q₂ : ℕ) : ℤ) = (q₁ : ℤ) - (q₂ : ℤ) := by omega
        exact_mod_cast (by linarith : ((p₂ : ℤ) - p₁) * a = ((q₁ : ℤ) - q₂) * b)
      have hdvd : b ∣ (p₂ - p₁) * a := ⟨q₁ - q₂, by rw [hnat, mul_comm]⟩
      have hdvd' : b ∣ p₂ - p₁ := hcop.symm.dvd_of_dvd_mul_right hdvd
      have hdiff0 : p₂ - p₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
      omega
    have hj_eq : j₁ = j₂ := by
      rcases le_total j₁ j₂ with h12 | h21
      · exact hj_le j₁ j₂ k₁ k₂ h₁.2 h₂.2 heq h12
      · exact (hj_le j₂ j₁ k₂ k₁ h₂.2 h₁.2 heq.symm h21).symm
    have hk_eq : k₁ = k₂ := by
      have hb_pos : 0 < b := lt_trans ha hab
      have hmul : (k₁ : ℤ) * b = (k₂ : ℤ) * b := by rw [hj_eq] at heq; linarith
      exact_mod_cast mul_right_cancel₀ (by positivity : (b : ℤ) ≠ 0) hmul
    exact Prod.ext hj_eq hk_eq
  rw [himg, Finset.card_image_of_injOn hinj]
  exact card_triGrid_filter_lt h b

private lemma exists_normalized_triple {A : Finset ℤ} (hA : #A = 3) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ Nat.Coprime a b ∧
      IsAffineEquiv A ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) := by
  obtain ⟨A', hA'_norm, hAff⟩ :=
    PaperLib.Finset.exists_isNormalized_isAffineEquiv (by omega : 2 ≤ #A)
  have hA'_card : #A' = 3 := hAff.card_eq.symm.trans hA
  have h0_mem : (0 : ℤ) ∈ A' := hA'_norm.zero_mem
  have hS_card : #(A'.erase 0) = 2 := by
    rw [Finset.card_erase_of_mem h0_mem, hA'_card]
  obtain ⟨x, y, hxy, hS_eq⟩ := Finset.card_eq_two.mp hS_card
  have mk_triple : ∀ u v : ℤ, u < v → A'.erase 0 = {u, v} →
      ∃ a b : ℕ, 0 < a ∧ a < b ∧ Nat.Coprime a b ∧
        IsAffineEquiv A ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) := by
    intro u v huv hSuv
    have hmem_pos : ∀ z ∈ ({u, v} : Finset ℤ), 0 < z := by
      intro z hz
      have hz' : z ∈ A'.erase 0 := hSuv ▸ hz
      exact lt_of_le_of_ne (hA'_norm.nonneg (Finset.mem_of_mem_erase hz'))
        (Finset.ne_of_mem_erase hz').symm
    have hu_pos : 0 < u := hmem_pos u (Finset.mem_insert_self u {v})
    have hv_pos : 0 < v := hmem_pos v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    let a : ℕ := u.natAbs
    let b : ℕ := v.natAbs
    have ha_eq : (a : ℤ) = u := Int.natAbs_of_nonneg hu_pos.le
    have hb_eq : (b : ℤ) = v := Int.natAbs_of_nonneg hv_pos.le
    have hA'_triple : A' = {0, (a : ℤ), (b : ℤ)} := by
      rw [ha_eq, hb_eq, ← Finset.insert_erase h0_mem, hSuv]
    have hgcd : Nat.Coprime a b := by
      let d := Nat.gcd a b
      have hd_dvd : d ∣ A'.gcd Int.natAbs := by
        refine Finset.dvd_gcd fun z hz ↦ ?_
        rw [hA'_triple] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · simp [d]
        · simpa [d] using Nat.gcd_dvd_left a b
        · simpa [d] using Nat.gcd_dvd_right a b
      rw [hA'_norm.gcd_eq_one] at hd_dvd
      exact Nat.dvd_one.mp hd_dvd
    exact ⟨a, b, by omega, by omega, hgcd, hA'_triple ▸ hAff⟩
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact mk_triple x y hlt hS_eq
  · exact mk_triple y x hgt (by rw [hS_eq, Finset.pair_comm])

/-- **Nathanson's 3-element sumset size theorem**: for every `1 ≤ h`,
`sumsetSizeRange ℤ h 3` equals
`{m | ∃ i₀ ∈ Set.Icc 1 h, m = (h + 2).choose 2 - i₀.choose 2}`. -/
theorem sumsetSizeRange_int_three_right {h : ℕ} (hh : 1 ≤ h) :
    sumsetSizeRange ℤ h 3 =
      {m : ℕ | ∃ i₀ ∈ Set.Icc 1 h, m = (h + 2).choose 2 - i₀.choose 2} := by
  ext m
  rw [mem_sumsetSizeRange_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨a, b, ha, hab, hcop, hAff⟩ := exists_normalized_triple hA
    rw [hAff.card_nsmul_eq h, card_nsmul_triple_zero ha hab hcop]
    split_ifs with hlt
    · refine ⟨1, ⟨le_rfl, hh⟩, ?_⟩
      simp
    · refine ⟨h - b + 2, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨i₀, ⟨hi1, hih⟩, rfl⟩
    let b : ℕ := h + 2 - i₀
    let B : Finset ℤ := {0, 1, (b : ℤ)}
    have hb2 : 2 ≤ b := by omega
    have hB_card : #B = 3 := by
      have h01 : (0 : ℤ) ∉ ({1, (b : ℤ)} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have h1b : (1 : ℤ) ≠ (b : ℤ) := by omega
      rw [Finset.card_insert_of_notMem h01, Finset.card_pair h1b]
    have hcard := card_nsmul_triple_zero (h := h) (a := 1) (b := b)
      one_pos (by omega) (Nat.coprime_one_left b)
    refine ⟨B, hB_card, ?_⟩
    simpa [B] using hcard.trans (by
      split_ifs with hlt
      · have hi_eq : i₀ = 1 := by omega
        subst hi_eq
        simp
      · have heq : h - b + 2 = i₀ := by omega
        rw [heq])

end SmallEvaluations

/-! ### Explicit Evaluation of `sumsetSizeRange ℤ 3 3` -/

section ExplicitThreeThree

/-- Explicit 3-fold sumset of `{0, 1, 2}`:
`3 • {0, 1, 2} = {0, 1, 2, 3, 4, 5, 6}` and `#(3 • {0, 1, 2}) = 7`. -/
theorem three_nsmul_zero_one_two :
    3 • ({0, 1, 2} : Finset ℤ) = {0, 1, 2, 3, 4, 5, 6} ∧
      #(3 • ({0, 1, 2} : Finset ℤ)) = 7 :=
  ⟨by decide, by decide⟩

/-- Explicit 3-fold sumset of `{0, 1, 3}`:
`3 • {0, 1, 3} = {0, 1, 2, 3, 4, 5, 6, 7, 9}` and `#(3 • {0, 1, 3}) = 9`. -/
theorem three_nsmul_zero_one_three :
    3 • ({0, 1, 3} : Finset ℤ) = {0, 1, 2, 3, 4, 5, 6, 7, 9} ∧
      #(3 • ({0, 1, 3} : Finset ℤ)) = 9 :=
  ⟨by decide, by decide⟩

/-- Explicit 3-fold sumset of `{0, 1, 4}`:
`3 • {0, 1, 4} = {0, 1, 2, 3, 4, 5, 6, 8, 9, 12}` and `#(3 • {0, 1, 4}) = 10`. -/
theorem three_nsmul_zero_one_four :
    3 • ({0, 1, 4} : Finset ℤ) = {0, 1, 2, 3, 4, 5, 6, 8, 9, 12} ∧
      #(3 • ({0, 1, 4} : Finset ℤ)) = 10 :=
  ⟨by decide, by decide⟩

/-- Witness inclusion `{7, 9, 10} ⊆ sumsetSizeRange ℤ 3 3`. -/
theorem three_three_witness_subset :
    ({7, 9, 10} : Set ℕ) ⊆ sumsetSizeRange ℤ 3 3 := by
  intro m hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rw [mem_sumsetSizeRange_iff]
  rcases hm with rfl | rfl | rfl
  · exact ⟨{0, 1, 2}, by decide, three_nsmul_zero_one_two.2⟩
  · exact ⟨{0, 1, 3}, by decide, three_nsmul_zero_one_three.2⟩
  · exact ⟨{0, 1, 4}, by decide, three_nsmul_zero_one_four.2⟩

/-- Exclusion of `8` from `sumsetSizeRange ℤ 3 3`. -/
theorem eight_notMem_sumsetSizeRange_three_three :
    8 ∉ sumsetSizeRange ℤ 3 3 := by
  rw [sumsetSizeRange_int_three_right (h := 3) (by decide), Set.mem_ofPred_eq]
  rintro ⟨i₀, ⟨hi1, hi3⟩, heq⟩
  have h5 : (3 + 2).choose 2 = 10 := by decide
  rw [h5] at heq
  have hi_cases : i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3 := by omega
  rcases hi_cases with rfl | rfl | rfl <;> norm_num at heq

/-- Explicit evaluation `sumsetSizeRange ℤ 3 3 = {7, 9, 10}`. -/
theorem sumsetSizeRange_int_three_three :
    sumsetSizeRange ℤ 3 3 = {7, 9, 10} := by
  refine Set.Subset.antisymm ?_ three_three_witness_subset
  intro m hm
  have hsub := sumsetSizeRange_int_subset_Icc (h := 3) (k := 3) (by decide) hm
  rw [Set.mem_Icc] at hsub
  have hc : (3 + 3 - 1).choose (3 - 1) = 10 := by decide
  have hlow : 3 * (3 - 1) + 1 = 7 := by decide
  rw [hc, hlow] at hsub
  have hm_ne : m ≠ 8 := fun h ↦ eight_notMem_sumsetSizeRange_three_three (h ▸ hm)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end ExplicitThreeThree

end Papers.arxiv_2507_08646

end
