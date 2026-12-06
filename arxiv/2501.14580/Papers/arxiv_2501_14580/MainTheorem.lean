module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mark Shiliaev, "The Best Two-Term
Underapproximation Using Numbers From Fibonacci-Type Sequences", arXiv:2501.14580 (v1),
https://arxiv.org/abs/2501.14580. Original paper copyright (c) 2025 Mark Shiliaev, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2501_14580.Defs
import Papers.arxiv_2501_14580.Preliminaries

/-!
# Optimality of Two-Term Greedy Underapproximations

Necessary and sufficient optimality characterizations for two-term greedy underapproximations using
terms from Fibonacci-type sequences in Mark Shiliaev, *The Best Two-Term Underapproximation Using
Numbers From Fibonacci-Type Sequences* (`arXiv:2501.14580v1`).

We establish:
1. The sharp distinct-denominator optimality characterization for `strictGreedyTwoTerm` within
   `strictTwoTermUnderapproxSet` (`1 ≤ m < n`), matching the suboptimal interval union of the
   source's main theorem.
2. A universal counterexample `θ = 1 / a 2 + 1 / a 4 ∈ (0, 1]` valid for every Fibonacci-type
   sequence `a`, showing that the unamended suboptimal union does not characterize optimality of
   `greedyTwoTerm` within `twoTermUnderapproxSet` (`1 ≤ m ≤ n`).
3. The sharp repeated-denominator optimality characterization for the compiled definitions
   `greedyTwoTerm` and `twoTermUnderapproxSet` (`1 ≤ m ≤ n`) via
   `strictSuboptimalSet a ∪ repeatSuboptimalSet a`, together with universal optimality witnesses at
   `θ = 1 / a 1`.

## Main declarations

- **Distinct-denominator optimality characterization**:
  - `Papers.arxiv_2501_14580.strictSuboptimalSet`,
    `Papers.arxiv_2501_14580.strictSuboptimalSet_def`,
    `Papers.arxiv_2501_14580.mem_strictSuboptimalSet_iff`: union of half-open intervals
    `(1 / a (2n + 3) + 1 / a (2n + 4), 1 / a (2n + 2) + 1 / a (2n + 3 + ξ(n))]`.
  - `Papers.arxiv_2501_14580.strictSuboptimalSet_subset_Ioo`: containment
    `strictSuboptimalSet a ⊆ Set.Ioo 0 1`.
  - `Papers.arxiv_2501_14580.isGreatest_strictGreedyTwoTerm_iff`,
    `Papers.arxiv_2501_14580.isGreatest_strictGreedyTwoTerm_iff_notMem_strictSuboptimalSet`: exact
    necessary and sufficient condition for `strictGreedyTwoTerm a θ` to be greatest in
    `strictTwoTermUnderapproxSet a θ`.
- **Universal counterexample for repeated-denominator candidates**:
  - `Papers.arxiv_2501_14580.universalCounterexample_mem_Ioc`:
    `(1 : ℝ) / a 2 + (1 : ℝ) / a 4 ∈ Set.Ioc 0 1`.
  - `Papers.arxiv_2501_14580.universalCounterexample_notMem_strictSuboptimalSet`:
    `(1 : ℝ) / a 2 + (1 : ℝ) / a 4` avoids all intervals of `strictSuboptimalSet a`.
  - `Papers.arxiv_2501_14580.not_isGreatest_greedyTwoTerm_universalCounterexample`:
    `greedyTwoTerm a (1 / a 2 + 1 / a 4)` is strictly beaten in `twoTermUnderapproxSet` by
    `2 / a 3`.
  - `Papers.arxiv_2501_14580.not_iff_isGreatest_greedyTwoTerm_of_isFibTypeSeq`: refutation of the
    unamended biconditional for `greedyTwoTerm` and `twoTermUnderapproxSet` across every
    `IsFibTypeSeq a`.
- **Repeated-denominator optimality characterization and non-vacuity witnesses**:
  - `Papers.arxiv_2501_14580.repeatSuboptimalSet`,
    `Papers.arxiv_2501_14580.repeatSuboptimalSet_def`,
    `Papers.arxiv_2501_14580.mem_repeatSuboptimalSet_iff`: union of half-open intervals where a
    repeated reciprocal `2 / a (k + 1)` strictly beats `greedyTwoTerm a θ`.
  - `Papers.arxiv_2501_14580.repeatSuboptimalSet_subset_Ioo`: containment
    `repeatSuboptimalSet a ⊆ Set.Ioo 0 1`.
  - `Papers.arxiv_2501_14580.isGreatest_greedyTwoTerm_iff`: exact necessary and sufficient
    condition for `greedyTwoTerm a θ` to be greatest in `twoTermUnderapproxSet a θ`.
  - `Papers.arxiv_2501_14580.one_div_a1_mem_Ioc`,
    `Papers.arxiv_2501_14580.isGreatest_strictGreedyTwoTerm_one_div_a1`,
    `Papers.arxiv_2501_14580.isGreatest_greedyTwoTerm_one_div_a1`,
    `Papers.arxiv_2501_14580.isGreatest_strict_and_compiled_one_div_a1`: universal positive
    optimality witnesses at `θ = (1 : ℝ) / a 1 ∈ (0, 1]`.

## Source correspondence

In `main.tex`:
- Section 1, Theorem 1.1 (lines 240–245) and Section 3 (Proof of Theorem 1.1, lines 375–405):
  `strictSuboptimalSet`, `isGreatest_strictGreedyTwoTerm_iff`,
  `isGreatest_strictGreedyTwoTerm_iff_notMem_strictSuboptimalSet`.
- Section 1 (lines 231–237, compiled `n ≥ g_1(θ)` and `1 ≤ m ≤ n` definitions):
  `universalCounterexample_mem_Ioc`, `universalCounterexample_notMem_strictSuboptimalSet`,
  `not_isGreatest_greedyTwoTerm_universalCounterexample`,
  `not_iff_isGreatest_greedyTwoTerm_of_isFibTypeSeq`, `repeatSuboptimalSet`,
  `isGreatest_greedyTwoTerm_iff`.

## Formalization Notes

There is a statement discrepancy between repeated-index and distinct-index two-term
underapproximations in `main.tex`:
- Lines 231 and 237 define `g_2(θ)` over `n ≥ g_1(θ)` and `𝒜(θ, 2)` over `1 ≤ m ≤ n`, allowing
  repeated denominators `m = n`.
- Line 391 of Section 3 restricts the optimality proof to strictly increasing indices
  `ℓ_2 > ℓ_1 > g_1(θ)`.
For distinct denominators (`1 ≤ m < n`), Theorem 1.1 holds verbatim as
`isGreatest_strictGreedyTwoTerm_iff`. Under the compiled `1 ≤ m ≤ n` definitions, repeated
candidates `2 / a (k + 1)` create additional suboptimal intervals captured by `repeatSuboptimalSet`:
in particular, `θ = 1 / a 2 + 1 / a 4` lies outside `strictSuboptimalSet a` for every
`IsFibTypeSeq a` (`ξ(0) ≥ 2`), yet `greedyTwoTerm a θ = 1 / a 2 + 1 / a 5 < 2 / a 3 < θ`
(`not_iff_isGreatest_greedyTwoTerm_of_isFibTypeSeq`). Adding `repeatSuboptimalSet a` yields the
exact characterization `isGreatest_greedyTwoTerm_iff` for `1 ≤ m ≤ n`.
-/

public section

namespace Papers.arxiv_2501_14580

/-! ### Private reciprocal monotonicity helpers -/

private theorem one_div_pos_of_fibType {a : ℕ → ℤ} (ha : IsFibTypeSeq a) (n : ℕ) :
    0 < (1 : ℝ) / a n :=
  one_div_pos.mpr (Int.cast_pos.mpr (ha.pos n))

private theorem one_div_le_of_le {a : ℕ → ℤ} (ha : IsFibTypeSeq a) {m n : ℕ} (hmn : m ≤ n) :
    (1 : ℝ) / a n ≤ (1 : ℝ) / a m :=
  one_div_le_one_div_of_le (Int.cast_pos.mpr (ha.pos m)) (by exact_mod_cast ha.le_of_le hmn)

private theorem one_div_lt_of_lt {a : ℕ → ℤ} (ha : IsFibTypeSeq a) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) : (1 : ℝ) / a n < (1 : ℝ) / a m :=
  one_div_lt_one_div_of_lt (Int.cast_pos.mpr (ha.pos m)) (by exact_mod_cast ha.lt_of_lt hm hmn)

private theorem lt_of_one_div_lt_one_div {a : ℕ → ℤ} (ha : IsFibTypeSeq a) {m n : ℕ}
    (hlt : (1 : ℝ) / a n < (1 : ℝ) / a m) : m < n := by
  by_contra hle
  push Not at hle
  linarith [one_div_le_of_le ha hle]

private theorem one_div_a1_le_one {a : ℕ → ℤ} (ha : IsFibTypeSeq a) :
    (1 : ℝ) / a 1 ≤ 1 :=
  (div_le_one (Int.cast_pos.mpr (ha.pos 1))).mpr (by exact_mod_cast ha.one_le_a1)

private theorem one_div_odd_le_one {a : ℕ → ℤ} (ha : IsFibTypeSeq a) (n : ℕ) :
    (1 : ℝ) / a (2 * n + 1) ≤ 1 :=
  le_trans (one_div_le_of_le ha (by omega : 1 ≤ 2 * n + 1)) (one_div_a1_le_one ha)

/-! ### Distinct-denominator suboptimal set and optimality characterization -/

/-- Union of half-open suboptimal intervals `(1 / a (2n + 3) + 1 / a (2n + 4),
1 / a (2n + 2) + 1 / a (2n + 3 + ξ(n))]` for distinct-denominator two-term greedy
underapproximations. -/
noncomputable def strictSuboptimalSet (a : ℕ → ℤ) : Set ℝ :=
  ⋃ n : ℕ, Set.Ioc
    ((1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 4))
    ((1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 3 + xiThreshold a n))

/-- Defining equation for `strictSuboptimalSet`. -/
theorem strictSuboptimalSet_def (a : ℕ → ℤ) :
    strictSuboptimalSet a =
      ⋃ n : ℕ, Set.Ioc
        ((1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 4))
        ((1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 3 + xiThreshold a n)) :=
  by rfl

/-- Membership characterization for `strictSuboptimalSet`. -/
@[simp, grind =]
theorem mem_strictSuboptimalSet_iff {a : ℕ → ℤ} {θ : ℝ} :
    θ ∈ strictSuboptimalSet a ↔
      ∃ n : ℕ,
        (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 4) < θ ∧
          θ ≤ (1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 3 + xiThreshold a n) := by
  simp [strictSuboptimalSet]

private theorem upper_strictSuboptimal_lt_odd {a : ℕ → ℤ} (ha : IsFibTypeSeq a) (n : ℕ) :
    (1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 3 + xiThreshold a n) <
      (1 : ℝ) / a (2 * n + 1) := by
  have hle : (1 : ℝ) / a (2 * n + 3 + xiThreshold a n) ≤ (1 : ℝ) / a (2 * n + 3) :=
    one_div_le_of_le ha (by omega)
  linarith [one_div_even_add_one_div_odd_lt ha n]

private theorem stratum_of_mem_strictSuboptimalIoc {a : ℕ → ℤ} (ha : IsFibTypeSeq a) {n : ℕ}
    {θ : ℝ} (hlo : (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 4) < θ)
    (hhi : θ ≤ (1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 3 + xiThreshold a n)) :
    (1 : ℝ) / a (2 * n + 2) < θ ∧ θ < (1 : ℝ) / a (2 * n + 1) ∧
      greedyFirstIdx a θ = 2 * n + 2 := by
  have hgt : (1 : ℝ) / a (2 * n + 2) < θ :=
    lt_trans (one_div_even_lt_one_div_odd_add_even ha n) hlo
  have hlt : θ < (1 : ℝ) / a (2 * n + 1) :=
    lt_of_le_of_lt hhi (upper_strictSuboptimal_lt_odd ha n)
  have hpos : 0 < θ := lt_trans (one_div_pos_of_fibType ha (2 * n + 2)) hgt
  have hg1 : greedyFirstIdx a θ = 2 * n + 2 :=
    greedyFirstIdx_eq_of_le_of_lt ha hpos (by omega)
      (by simpa [show 2 * n + 2 - 1 = 2 * n + 1 by omega] using hlt.le) hgt
  exact ⟨hgt, hlt, hg1⟩

/-- Every element of `strictSuboptimalSet a` lies strictly inside `(0, 1)`. -/
theorem strictSuboptimalSet_subset_Ioo {a : ℕ → ℤ} (ha : IsFibTypeSeq a) :
    strictSuboptimalSet a ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro θ hθ
  obtain ⟨n, hlo, hhi⟩ := mem_strictSuboptimalSet_iff.mp hθ
  obtain ⟨hgt, hlt, -⟩ := stratum_of_mem_strictSuboptimalIoc ha hlo hhi
  exact ⟨lt_trans (one_div_pos_of_fibType ha (2 * n + 2)) hgt,
    lt_of_lt_of_le hlt (one_div_odd_le_one ha n)⟩

private theorem not_isGreatest_strictGreedyTwoTerm_of_mem {a : ℕ → ℤ} (ha : IsFibTypeSeq a)
    {θ : ℝ} (hmem : θ ∈ strictSuboptimalSet a) :
    ¬ IsGreatest (strictTwoTermUnderapproxSet a θ) (strictGreedyTwoTerm a θ) := by
  obtain ⟨m, hlo, hhi⟩ := mem_strictSuboptimalSet_iff.mp hmem
  obtain ⟨hgt, -, hg1⟩ := stratum_of_mem_strictSuboptimalIoc ha hlo hhi
  have hpos : 0 < θ := lt_trans (one_div_pos_of_fibType ha (2 * m + 2)) hgt
  intro hGreat
  set s := strictGreedySecondIdx a θ
  have hs_gt : 2 * m + 2 < s := by
    simpa [s, hg1] using greedyFirstIdx_lt_strictGreedySecondIdx ha hpos
  have hgreedy_lt : (1 : ℝ) / a (2 * m + 2) + (1 : ℝ) / a s < θ := by
    simpa [strictGreedyTwoTerm_def, s, hg1] using strictGreedyTwoTerm_lt ha hpos
  have hs_inv_lt : (1 : ℝ) / a s < (1 : ℝ) / a (2 * m + 3 + xiThreshold a m) := by linarith
  have hs_idx_gt : 2 * m + 3 + xiThreshold a m < s := lt_of_one_div_lt_one_div ha hs_inv_lt
  set k := s - (2 * m + 3)
  have hs_eq : s = 2 * m + 3 + k := by omega
  have hk_gt : xiThreshold a m < k := by omega
  have hstrict_lt : strictGreedyTwoTerm a θ <
      (1 : ℝ) / a (2 * m + 3) + (1 : ℝ) / a (2 * m + 4) := by
    rw [strictGreedyTwoTerm_def, hg1, show strictGreedySecondIdx a θ = 2 * m + 3 + k from hs_eq]
    exact twoTerm_lt_of_xiThreshold_lt ha m hk_gt
  have hcand_mem : (1 : ℝ) / a (2 * m + 3) + (1 : ℝ) / a (2 * m + 4) ∈
      strictTwoTermUnderapproxSet a θ := by
    rw [mem_strictTwoTermUnderapproxSet_iff]
    exact ⟨2 * m + 3, 2 * m + 4, by omega, by omega, rfl, hlo⟩
  have hle_greedy := hGreat.2 hcand_mem
  linarith

private theorem mem_strictSuboptimalSet_of_not_isGreatest {a : ℕ → ℤ} (ha : IsFibTypeSeq a)
    {θ : ℝ} (hpos : 0 < θ)
    (hnot : ¬ IsGreatest (strictTwoTermUnderapproxSet a θ) (strictGreedyTwoTerm a θ)) :
    θ ∈ strictSuboptimalSet a := by
  have hmem_self := strictGreedyTwoTerm_mem_strictTwoTermUnderapproxSet ha hpos
  have hex : ∃ x ∈ strictTwoTermUnderapproxSet a θ, strictGreedyTwoTerm a θ < x := by
    by_contra hall
    push Not at hall
    exact hnot ⟨hmem_self, fun x hx ↦ hall x hx⟩
  obtain ⟨x, hx, hgt_greedy⟩ := hex
  obtain ⟨l1, l2, hl1, hl12, rfl, hlt_θ⟩ := mem_strictTwoTermUnderapproxSet_iff.mp hx
  set k := greedyFirstIdx a θ
  have hk1 : 1 ≤ k := one_le_greedyFirstIdx ha hpos
  have hs_pos : 0 < (1 : ℝ) / a (strictGreedySecondIdx a θ) := one_div_pos_of_fibType ha _
  have hk_lt_greedy : (1 : ℝ) / a k < strictGreedyTwoTerm a θ := by
    rw [strictGreedyTwoTerm_def]
    linarith
  have hk_lt_l1 : k < l1 := by
    by_contra hl1_le
    push Not at hl1_le
    rcases lt_or_eq_of_le hl1_le with hl1_lt | rfl
    · have hθ_le : θ ≤ (1 : ℝ) / a l1 := le_one_div_of_lt_greedyFirstIdx hl1 hl1_lt
      have hl2_pos : 0 < (1 : ℝ) / a l2 := one_div_pos_of_fibType ha l2
      linarith
    · have hrem : (1 : ℝ) / a l2 < θ - (1 : ℝ) / a k := by linarith
      have hs_le : strictGreedySecondIdx a θ ≤ l2 := strictGreedySecondIdx_le hl12 hrem
      have hdiv_le : (1 : ℝ) / a l2 ≤ (1 : ℝ) / a (strictGreedySecondIdx a θ) :=
        one_div_le_of_le ha hs_le
      rw [strictGreedyTwoTerm_def] at hgt_greedy
      linarith
  have hk_even : k % 2 = 0 := by
    by_contra hodd
    set m := (k - 1) / 2
    have hk_eq : k = 2 * m + 1 := by omega
    have hl1_ge : 2 * m + 2 ≤ l1 := by omega
    have hl2_ge : 2 * m + 3 ≤ l2 := by omega
    have hd1 : (1 : ℝ) / a l1 ≤ (1 : ℝ) / a (2 * m + 2) := one_div_le_of_le ha hl1_ge
    have hd2 : (1 : ℝ) / a l2 ≤ (1 : ℝ) / a (2 * m + 3) := one_div_le_of_le ha hl2_ge
    have hodd_lt := one_div_even_add_one_div_odd_lt ha m
    rw [hk_eq] at hk_lt_greedy
    linarith
  set m := k / 2 - 1
  have hk_eq : k = 2 * m + 2 := by omega
  have hl_pair : l1 = 2 * m + 3 ∧ l2 = 2 * m + 4 := by
    by_contra hne
    have hl1_ge : 2 * m + 3 ≤ l1 := by omega
    have hl2_ge : 2 * m + 5 ≤ l2 := by omega
    have hd1 : (1 : ℝ) / a l1 ≤ (1 : ℝ) / a (2 * m + 3) := one_div_le_of_le ha hl1_ge
    have hd2 : (1 : ℝ) / a l2 ≤ (1 : ℝ) / a (2 * m + 5) := one_div_le_of_le ha hl2_ge
    have heven_lt := one_div_odd_add_odd_add_two_lt_even ha m
    rw [hk_eq] at hk_lt_greedy
    linarith
  rcases hl_pair with ⟨rfl, rfl⟩
  have hθ_le : θ ≤ (1 : ℝ) / a (2 * m + 2) + (1 : ℝ) / a (2 * m + 3 + xiThreshold a m) := by
    by_contra hθ_gt
    push Not at hθ_gt
    have hrem : (1 : ℝ) / a (2 * m + 3 + xiThreshold a m) < θ - (1 : ℝ) / a k := by
      rw [hk_eq]
      linarith
    have hs_le : strictGreedySecondIdx a θ ≤ 2 * m + 3 + xiThreshold a m :=
      strictGreedySecondIdx_le (by omega) hrem
    have hdiv_le : (1 : ℝ) / a (2 * m + 3 + xiThreshold a m) ≤
        (1 : ℝ) / a (strictGreedySecondIdx a θ) :=
      one_div_le_of_le ha hs_le
    have hxi_le := twoTerm_le_at_xiThreshold ha m
    rw [strictGreedyTwoTerm_def, show greedyFirstIdx a θ = 2 * m + 2 from hk_eq] at hgt_greedy
    linarith
  exact mem_strictSuboptimalSet_iff.mpr ⟨m, hlt_θ, hθ_le⟩

/-- Distinct-denominator optimality characterization in terms of `strictSuboptimalSet`: for
`θ ∈ (0, 1]`, `strictGreedyTwoTerm a θ` is the greatest element of
`strictTwoTermUnderapproxSet a θ` if and only if `θ ∉ strictSuboptimalSet a`. -/
theorem isGreatest_strictGreedyTwoTerm_iff_notMem_strictSuboptimalSet {a : ℕ → ℤ}
    (ha : IsFibTypeSeq a) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    IsGreatest (strictTwoTermUnderapproxSet a θ) (strictGreedyTwoTerm a θ) ↔
      θ ∉ strictSuboptimalSet a := by
  constructor
  · intro hGreat hmem
    exact not_isGreatest_strictGreedyTwoTerm_of_mem ha hmem hGreat
  · intro hnotMem
    by_contra hnotGreat
    exact hnotMem (mem_strictSuboptimalSet_of_not_isGreatest ha hθ.1 hnotGreat)

/-- For any Fibonacci-type sequence `a` and `θ ∈ (0, 1]`, the distinct-denominator greedy two-term
underapproximation `strictGreedyTwoTerm a θ` is the greatest element of
`strictTwoTermUnderapproxSet a θ` if and only if `θ` does not belong to
`⋃ n, (1 / a (2n + 3) + 1 / a (2n + 4), 1 / a (2n + 2) + 1 / a (2n + 3 + ξ(n))]`. -/
theorem isGreatest_strictGreedyTwoTerm_iff {a : ℕ → ℤ} (ha : IsFibTypeSeq a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    IsGreatest (strictTwoTermUnderapproxSet a θ) (strictGreedyTwoTerm a θ) ↔
      θ ∉ ⋃ n : ℕ, Set.Ioc
        ((1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 4))
        ((1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 3 + xiThreshold a n)) := by
  rw [← strictSuboptimalSet_def]
  exact isGreatest_strictGreedyTwoTerm_iff_notMem_strictSuboptimalSet ha hθ

/-! ### Universal counterexample for repeated-denominator two-term underapproximations -/

/-- For every Fibonacci-type sequence `a`, the target `(1 : ℝ) / a 2 + (1 : ℝ) / a 4` belongs to
`(0, 1]`. -/
theorem universalCounterexample_mem_Ioc {a : ℕ → ℤ} (ha : IsFibTypeSeq a) :
    (1 : ℝ) / a 2 + (1 : ℝ) / a 4 ∈ Set.Ioc (0 : ℝ) 1 := by
  have hpos2 : 0 < (1 : ℝ) / a 2 := one_div_pos_of_fibType ha 2
  have hpos4 : 0 < (1 : ℝ) / a 4 := one_div_pos_of_fibType ha 4
  have h43 : (1 : ℝ) / a 4 < (1 : ℝ) / a 3 := one_div_lt_of_lt ha (by decide) (by decide)
  have h23 : (1 : ℝ) / a 2 + (1 : ℝ) / a 3 < (1 : ℝ) / a 1 := by
    simpa using one_div_even_add_one_div_odd_lt ha 0
  have ha1 : (1 : ℝ) / a 1 ≤ 1 := one_div_a1_le_one ha
  exact ⟨by linarith, by linarith⟩

/-- For every Fibonacci-type sequence `a`, `(1 : ℝ) / a 2 + (1 : ℝ) / a 4` lies outside the
distinct-denominator suboptimal union
`⋃ n, (1 / a (2n + 3) + 1 / a (2n + 4), 1 / a (2n + 2) + 1 / a (2n + 3 + ξ(n))]`. -/
theorem universalCounterexample_notMem_strictSuboptimalSet {a : ℕ → ℤ} (ha : IsFibTypeSeq a) :
    (1 : ℝ) / a 2 + (1 : ℝ) / a 4 ∉ ⋃ n : ℕ, Set.Ioc
      ((1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 4))
      ((1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 3 + xiThreshold a n)) := by
  rw [← strictSuboptimalSet_def, mem_strictSuboptimalSet_iff]
  rintro ⟨n, -, hhi⟩
  cases n with
  | zero =>
    have hxi : 2 ≤ xiThreshold a 0 := two_le_xiThreshold ha 0
    have hlt : (1 : ℝ) / a (2 * 0 + 3 + xiThreshold a 0) < (1 : ℝ) / a 4 :=
      one_div_lt_of_lt ha (by decide) (by omega)
    simp only [Nat.mul_zero, Nat.zero_add] at hhi hlt
    linarith
  | succ m =>
    have hup := upper_strictSuboptimal_lt_odd ha (m + 1)
    have hlt2 : (1 : ℝ) / a (2 * (m + 1) + 1) < (1 : ℝ) / a 2 :=
      one_div_lt_of_lt ha (by decide) (by omega)
    have hpos4 : 0 < (1 : ℝ) / a 4 := one_div_pos_of_fibType ha 4
    linarith

/-- For every Fibonacci-type sequence `a`, at `θ = (1 : ℝ) / a 2 + (1 : ℝ) / a 4` the compiled
greedy two-term underapproximation `greedyTwoTerm a θ = 1 / a 2 + 1 / a 5` is strictly exceeded in
`twoTermUnderapproxSet a θ` by the repeated-denominator sum `2 / a 3 = 1 / a 3 + 1 / a 3`. -/
theorem not_isGreatest_greedyTwoTerm_universalCounterexample {a : ℕ → ℤ} (ha : IsFibTypeSeq a) :
    ¬ IsGreatest (twoTermUnderapproxSet a ((1 : ℝ) / a 2 + (1 : ℝ) / a 4))
      (greedyTwoTerm a ((1 : ℝ) / a 2 + (1 : ℝ) / a 4)) := by
  set θ := (1 : ℝ) / a 2 + (1 : ℝ) / a 4
  have hθ_mem := universalCounterexample_mem_Ioc ha
  have hpos4 : 0 < (1 : ℝ) / a 4 := one_div_pos_of_fibType ha 4
  have h43 : (1 : ℝ) / a 4 < (1 : ℝ) / a 3 := one_div_lt_of_lt ha (by decide) (by decide)
  have h23 : (1 : ℝ) / a 2 + (1 : ℝ) / a 3 < (1 : ℝ) / a 1 := by
    simpa using one_div_even_add_one_div_odd_lt ha 0
  have hg1 : greedyFirstIdx a θ = 2 :=
    greedyFirstIdx_eq_of_le_of_lt ha hθ_mem.1 (by decide) (by linarith) (by linarith)
  have hg2 : greedySecondIdx a θ = 5 := by
    rw [greedySecondIdx_eq_iff ha hθ_mem.1, hg1]
    refine ⟨by decide, ?_, fun m hm2 hm5 ↦ ?_⟩
    · have h54 : (1 : ℝ) / a 5 < (1 : ℝ) / a 4 := one_div_lt_of_lt ha (by decide) (by decide)
      linarith
    · have hm4 : (1 : ℝ) / a 4 ≤ (1 : ℝ) / a m := one_div_le_of_le ha (by omega)
      linarith
  have hgt_greedy : greedyTwoTerm a θ < (2 : ℝ) / a 3 := by
    rw [greedyTwoTerm_def, hg1, hg2]
    simpa using even_repeat_gt_add_five ha 0
  have hlt_θ : (2 : ℝ) / a 3 < θ := by
    simpa [θ] using two_div_succ_lt_one_div_add_one_div_add_two ha (k := 2) (by decide)
  have hcand_mem : (2 : ℝ) / a 3 ∈ twoTermUnderapproxSet a θ := by
    rw [mem_twoTermUnderapproxSet_iff]
    exact ⟨3, 3, by decide, le_rfl, by ring, hlt_θ⟩
  intro hGreat
  have hle := hGreat.2 hcand_mem
  linarith

/-- For every Fibonacci-type sequence `a`, the unamended suboptimal union from the distinct-index
problem does not characterize when `greedyTwoTerm a θ` is greatest in `twoTermUnderapproxSet a θ`
over `θ ∈ (0, 1]`. -/
theorem not_iff_isGreatest_greedyTwoTerm_of_isFibTypeSeq {a : ℕ → ℤ} (ha : IsFibTypeSeq a) :
    ¬ ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      (IsGreatest (twoTermUnderapproxSet a θ) (greedyTwoTerm a θ) ↔
        θ ∉ ⋃ n : ℕ, Set.Ioc
          ((1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 4))
          ((1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 3 + xiThreshold a n))) := by
  intro hall
  have hiff := hall _ (universalCounterexample_mem_Ioc ha)
  exact not_isGreatest_greedyTwoTerm_universalCounterexample ha
    (hiff.mpr (universalCounterexample_notMem_strictSuboptimalSet ha))

/-! ### Repeated-denominator suboptimal set and sharp `1 ≤ m ≤ n` characterization -/

/-- Union of half-open intervals on which a repeated-denominator sum `2 / a (k + 1)` strictly
exceeds `greedyTwoTerm a θ` while remaining below `θ`. -/
noncomputable def repeatSuboptimalSet (a : ℕ → ℤ) : Set ℝ :=
  (⋃ n : ℕ,
    Set.Ioc ((2 : ℝ) / a (2 * n + 3)) ((1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 4))) ∪
  (⋃ n : ℕ,
    Set.Ioc ((2 : ℝ) / a (2 * n + 4)) ((1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 6))) ∪
  (if a 0 < a 1 then
    Set.Ioc ((2 : ℝ) / a 2) ((1 : ℝ) / a 1 + (1 : ℝ) / a (firstRepeatThreshold a))
  else ∅)

/-- Defining equation for `repeatSuboptimalSet`. -/
theorem repeatSuboptimalSet_def (a : ℕ → ℤ) :
    repeatSuboptimalSet a =
      (⋃ n : ℕ,
        Set.Ioc ((2 : ℝ) / a (2 * n + 3)) ((1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 4))) ∪
      (⋃ n : ℕ,
        Set.Ioc ((2 : ℝ) / a (2 * n + 4)) ((1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 6))) ∪
      (if a 0 < a 1 then
        Set.Ioc ((2 : ℝ) / a 2) ((1 : ℝ) / a 1 + (1 : ℝ) / a (firstRepeatThreshold a))
      else ∅) :=
  by rfl

/-- Membership characterization for `repeatSuboptimalSet`. -/
@[simp, grind =]
theorem mem_repeatSuboptimalSet_iff {a : ℕ → ℤ} {θ : ℝ} :
    θ ∈ repeatSuboptimalSet a ↔
      (∃ n : ℕ, (2 : ℝ) / a (2 * n + 3) < θ ∧
        θ ≤ (1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 4)) ∨
      (∃ n : ℕ, (2 : ℝ) / a (2 * n + 4) < θ ∧
        θ ≤ (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 6)) ∨
      (a 0 < a 1 ∧ (2 : ℝ) / a 2 < θ ∧
        θ ≤ (1 : ℝ) / a 1 + (1 : ℝ) / a (firstRepeatThreshold a)) := by
  simp only [repeatSuboptimalSet, Set.mem_union, Set.mem_iUnion, Set.mem_Ioc]
  split_ifs with h <;> simp [h, or_assoc]

private theorem stratum_of_mem_evenRepeatIoc {a : ℕ → ℤ} (ha : IsFibTypeSeq a) {n : ℕ} {θ : ℝ}
    (hlo : (2 : ℝ) / a (2 * n + 3) < θ)
    (hhi : θ ≤ (1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 4)) :
    (1 : ℝ) / a (2 * n + 2) < θ ∧ θ < (1 : ℝ) / a (2 * n + 1) ∧
      greedyFirstIdx a θ = 2 * n + 2 := by
  have hgt : (1 : ℝ) / a (2 * n + 2) < θ :=
    lt_trans (one_div_lt_two_div_succ ha (k := 2 * n + 2) (by omega)) hlo
  have h43 : (1 : ℝ) / a (2 * n + 4) < (1 : ℝ) / a (2 * n + 3) :=
    one_div_lt_of_lt ha (by omega) (by omega)
  have hlt : θ < (1 : ℝ) / a (2 * n + 1) := by
    linarith [one_div_even_add_one_div_odd_lt ha n]
  have hpos : 0 < θ := lt_trans (one_div_pos_of_fibType ha (2 * n + 2)) hgt
  have hg1 : greedyFirstIdx a θ = 2 * n + 2 :=
    greedyFirstIdx_eq_of_le_of_lt ha hpos (by omega)
      (by simpa [show 2 * n + 2 - 1 = 2 * n + 1 by omega] using hlt.le) hgt
  exact ⟨hgt, hlt, hg1⟩

private theorem stratum_of_mem_oddRepeatIoc {a : ℕ → ℤ} (ha : IsFibTypeSeq a) {n : ℕ} {θ : ℝ}
    (hlo : (2 : ℝ) / a (2 * n + 4) < θ)
    (hhi : θ ≤ (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 6)) :
    (1 : ℝ) / a (2 * n + 3) < θ ∧ θ < (1 : ℝ) / a (2 * n + 2) ∧
      greedyFirstIdx a θ = 2 * n + 3 := by
  have hgt : (1 : ℝ) / a (2 * n + 3) < θ :=
    lt_trans (one_div_lt_two_div_succ ha (k := 2 * n + 3) (by omega)) hlo
  have h65 : (1 : ℝ) / a (2 * n + 6) < (1 : ℝ) / a (2 * n + 5) :=
    one_div_lt_of_lt ha (by omega) (by omega)
  have hlt : θ < (1 : ℝ) / a (2 * n + 2) := by
    linarith [one_div_odd_add_odd_add_two_lt_even ha n]
  have hpos : 0 < θ := lt_trans (one_div_pos_of_fibType ha (2 * n + 3)) hgt
  have hg1 : greedyFirstIdx a θ = 2 * n + 3 :=
    greedyFirstIdx_eq_of_le_of_lt ha hpos (by omega)
      (by simpa [show 2 * n + 3 - 1 = 2 * n + 2 by omega] using hlt.le) hgt
  exact ⟨hgt, hlt, hg1⟩

private theorem one_div_a1_lt_two_div_a2_of_lt {a : ℕ → ℤ} (ha : IsFibTypeSeq a)
    (h01 : a 0 < a 1) : (1 : ℝ) / a 1 < (2 : ℝ) / a 2 := by
  have ha1 : (0 : ℝ) < a 1 := Int.cast_pos.mpr (ha.pos 1)
  have ha2 : (0 : ℝ) < a 2 := Int.cast_pos.mpr (ha.pos 2)
  rw [div_lt_div_iff₀ ha1 ha2, one_mul]
  have h2 : a 2 = a 1 + a 0 := ha.add_two 0
  exact_mod_cast (show a 2 < 2 * a 1 by omega)

private theorem stratum_of_mem_firstRepeatIoc {a : ℕ → ℤ} (ha : IsFibTypeSeq a)
    (h01 : a 0 < a 1) {θ : ℝ} (hlo : (2 : ℝ) / a 2 < θ)
    (hhi : θ ≤ (1 : ℝ) / a 1 + (1 : ℝ) / a (firstRepeatThreshold a)) :
    (1 : ℝ) / a 1 < θ ∧ θ < 1 ∧ greedyFirstIdx a θ = 1 := by
  have hgt : (1 : ℝ) / a 1 < θ := lt_trans (one_div_a1_lt_two_div_a2_of_lt ha h01) hlo
  have hpos : 0 < θ := lt_trans (one_div_pos_of_fibType ha 1) hgt
  have ha0 : 0 < a 0 := ha.a0_pos
  have ha1_ge : 2 ≤ a 1 := by omega
  have ha2_eq : a 2 = a 1 + a 0 := ha.add_two 0
  have ha3_eq : a 3 = a 2 + a 1 := ha.add_two 1
  have ha4_eq : a 4 = a 3 + a 2 := ha.add_two 2
  have ha4_ge : 8 ≤ a 4 := by omega
  have h4M : 4 ≤ firstRepeatThreshold a := four_le_firstRepeatThreshold ha h01
  have haM_ge : 8 ≤ a (firstRepeatThreshold a) := le_trans ha4_ge (ha.le_of_le h4M)
  have hd1 : (1 : ℝ) / a 1 ≤ (1 : ℝ) / 2 :=
    one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast ha1_ge)
  have hdM : (1 : ℝ) / a (firstRepeatThreshold a) ≤ (1 : ℝ) / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast haM_ge)
  have hlt : θ < 1 := by linarith
  exact ⟨hgt, hlt, (greedyFirstIdx_eq_one_iff ha hpos).mpr hgt⟩

/-- Every element of `repeatSuboptimalSet a` lies strictly inside `(0, 1)`. -/
theorem repeatSuboptimalSet_subset_Ioo {a : ℕ → ℤ} (ha : IsFibTypeSeq a) :
    repeatSuboptimalSet a ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro θ hθ
  rcases mem_repeatSuboptimalSet_iff.mp hθ with ⟨n, hlo, hhi⟩ | ⟨n, hlo, hhi⟩ | ⟨h01, hlo, hhi⟩
  · obtain ⟨hgt, hlt, -⟩ := stratum_of_mem_evenRepeatIoc ha hlo hhi
    exact ⟨lt_trans (one_div_pos_of_fibType ha (2 * n + 2)) hgt,
      lt_of_lt_of_le hlt (one_div_odd_le_one ha n)⟩
  · obtain ⟨hgt, hlt, -⟩ := stratum_of_mem_oddRepeatIoc ha hlo hhi
    have h2_le_1 : (1 : ℝ) / a (2 * n + 2) ≤ 1 :=
      le_trans (one_div_le_of_le ha (by omega : 1 ≤ 2 * n + 2)) (one_div_a1_le_one ha)
    exact ⟨lt_trans (one_div_pos_of_fibType ha (2 * n + 3)) hgt, lt_of_lt_of_le hlt h2_le_1⟩
  · obtain ⟨hgt, hlt, -⟩ := stratum_of_mem_firstRepeatIoc ha h01 hlo hhi
    exact ⟨lt_trans (one_div_pos_of_fibType ha 1) hgt, hlt⟩

private theorem two_div_mem_twoTermUnderapproxSet {a : ℕ → ℤ} {θ : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hlt : (2 : ℝ) / a m < θ) : (2 : ℝ) / a m ∈ twoTermUnderapproxSet a θ := by
  rw [mem_twoTermUnderapproxSet_iff]
  exact ⟨m, m, hm, le_rfl, by ring, hlt⟩

private theorem not_isGreatest_greedyTwoTerm_of_mem_union {a : ℕ → ℤ} (ha : IsFibTypeSeq a)
    {θ : ℝ} (hmem : θ ∈ strictSuboptimalSet a ∪ repeatSuboptimalSet a) :
    ¬ IsGreatest (twoTermUnderapproxSet a θ) (greedyTwoTerm a θ) := by
  intro hGreat
  rcases hmem with hstrict | hrepeat
  · obtain ⟨n, hlo, hhi⟩ := mem_strictSuboptimalSet_iff.mp hstrict
    obtain ⟨hgt, -, hg1⟩ := stratum_of_mem_strictSuboptimalIoc ha hlo hhi
    have hpos : 0 < θ := lt_trans (one_div_pos_of_fibType ha (2 * n + 2)) hgt
    have heq : greedyTwoTerm a θ = strictGreedyTwoTerm a θ :=
      greedyTwoTerm_eq_strictGreedyTwoTerm ha hpos (by omega)
    have hStrictGreat : IsGreatest (strictTwoTermUnderapproxSet a θ) (strictGreedyTwoTerm a θ) := by
      refine ⟨strictGreedyTwoTerm_mem_strictTwoTermUnderapproxSet ha hpos, fun x hx ↦ ?_⟩
      rw [← heq]
      exact hGreat.2 (strictTwoTermUnderapproxSet_subset_twoTermUnderapproxSet a θ hx)
    exact not_isGreatest_strictGreedyTwoTerm_of_mem ha hstrict hStrictGreat
  · rcases mem_repeatSuboptimalSet_iff.mp hrepeat with
      ⟨n, hlo, hhi⟩ | ⟨n, hlo, hhi⟩ | ⟨h01, hlo, hhi⟩
    · obtain ⟨hgt, -, hg1⟩ := stratum_of_mem_evenRepeatIoc ha hlo hhi
      have hpos : 0 < θ := lt_trans (one_div_pos_of_fibType ha (2 * n + 2)) hgt
      set s := greedySecondIdx a θ
      have hgreedy_lt : (1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a s < θ := by
        simpa [greedyTwoTerm_def, s, hg1] using greedyTwoTerm_lt ha hpos
      have hs_gt : 2 * n + 4 < s := lt_of_one_div_lt_one_div ha (by linarith)
      have hs_le : (1 : ℝ) / a s ≤ (1 : ℝ) / a (2 * n + 5) := one_div_le_of_le ha (by omega)
      have hlt_rep : greedyTwoTerm a θ < (2 : ℝ) / a (2 * n + 3) := by
        rw [greedyTwoTerm_def, hg1]
        linarith [even_repeat_gt_add_five ha n]
      have hle_rep := hGreat.2 (two_div_mem_twoTermUnderapproxSet (by omega) hlo)
      linarith
    · obtain ⟨hgt, -, hg1⟩ := stratum_of_mem_oddRepeatIoc ha hlo hhi
      have hpos : 0 < θ := lt_trans (one_div_pos_of_fibType ha (2 * n + 3)) hgt
      set s := greedySecondIdx a θ
      have hgreedy_lt : (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a s < θ := by
        simpa [greedyTwoTerm_def, s, hg1] using greedyTwoTerm_lt ha hpos
      have hs_gt : 2 * n + 6 < s := lt_of_one_div_lt_one_div ha (by linarith)
      have hs_le : (1 : ℝ) / a s ≤ (1 : ℝ) / a (2 * n + 7) := one_div_le_of_le ha (by omega)
      have hlt_rep : greedyTwoTerm a θ < (2 : ℝ) / a (2 * n + 4) := by
        rw [greedyTwoTerm_def, hg1]
        linarith [odd_repeat_gt_add_seven ha n]
      have hle_rep := hGreat.2 (two_div_mem_twoTermUnderapproxSet (by omega) hlo)
      linarith
    · obtain ⟨hgt, -, hg1⟩ := stratum_of_mem_firstRepeatIoc ha h01 hlo hhi
      have hpos : 0 < θ := lt_trans (one_div_pos_of_fibType ha 1) hgt
      set s := greedySecondIdx a θ
      have hgreedy_lt : (1 : ℝ) / a 1 + (1 : ℝ) / a s < θ := by
        simpa [greedyTwoTerm_def, s, hg1] using greedyTwoTerm_lt ha hpos
      have hs_gt : firstRepeatThreshold a < s := lt_of_one_div_lt_one_div ha (by linarith)
      have hlt_rep : greedyTwoTerm a θ < (2 : ℝ) / a 2 := by
        rw [greedyTwoTerm_def, hg1]
        exact lt_of_firstRepeatThreshold_lt ha h01 hs_gt
      have hle_rep := hGreat.2 (two_div_mem_twoTermUnderapproxSet (by decide) hlo)
      linarith

private theorem mem_union_of_not_isGreatest_greedyTwoTerm {a : ℕ → ℤ} (ha : IsFibTypeSeq a)
    {θ : ℝ} (hpos : 0 < θ)
    (hnot : ¬ IsGreatest (twoTermUnderapproxSet a θ) (greedyTwoTerm a θ)) :
    θ ∈ strictSuboptimalSet a ∪ repeatSuboptimalSet a := by
  have hmem_self := greedyTwoTerm_mem_twoTermUnderapproxSet ha hpos
  have hex : ∃ x ∈ twoTermUnderapproxSet a θ, greedyTwoTerm a θ < x := by
    by_contra hall
    push Not at hall
    exact hnot ⟨hmem_self, fun x hx ↦ hall x hx⟩
  obtain ⟨x, hx, hgt_greedy⟩ := hex
  obtain ⟨m, n, hm1, hmn, rfl, hlt_θ⟩ := mem_twoTermUnderapproxSet_iff.mp hx
  set k := greedyFirstIdx a θ
  have hk1 : 1 ≤ k := one_le_greedyFirstIdx ha hpos
  have hs_pos : 0 < (1 : ℝ) / a (greedySecondIdx a θ) := one_div_pos_of_fibType ha _
  have hk_lt_greedy : (1 : ℝ) / a k < greedyTwoTerm a θ := by
    rw [greedyTwoTerm_def]
    linarith
  rcases eq_or_lt_of_le hk1 with hk_one | hk_gt1
  · have hg1 : k = 1 := hk_one.symm
    have hm_ge2 : 2 ≤ m := by
      by_contra hm_lt2
      have hm_eq1 : m = 1 := by omega
      subst hm_eq1
      have hrem : (1 : ℝ) / a n < θ - (1 : ℝ) / a k := by
        rw [hg1]
        linarith
      have hs_le : greedySecondIdx a θ ≤ n := greedySecondIdx_le (by omega) hrem
      have hdiv_le : (1 : ℝ) / a n ≤ (1 : ℝ) / a (greedySecondIdx a θ) :=
        one_div_le_of_le ha hs_le
      rw [greedyTwoTerm_def, show greedyFirstIdx a θ = 1 from hg1] at hgt_greedy
      linarith
    have hmn_two : m = 2 ∧ n = 2 := by
      by_contra hne
      have hn_ge3 : 3 ≤ n := by omega
      have hd1 : (1 : ℝ) / a m ≤ (1 : ℝ) / a 2 := one_div_le_of_le ha hm_ge2
      have hd2 : (1 : ℝ) / a n ≤ (1 : ℝ) / a 3 := one_div_le_of_le ha hn_ge3
      have h23 : (1 : ℝ) / a 2 + (1 : ℝ) / a 3 < (1 : ℝ) / a 1 := by
        simpa using one_div_even_add_one_div_odd_lt ha 0
      rw [hg1] at hk_lt_greedy
      linarith
    rcases hmn_two with ⟨rfl, rfl⟩
    have h22 : (2 : ℝ) / a 2 = (1 : ℝ) / a 2 + (1 : ℝ) / a 2 := by ring
    have htwo_lt_θ : (2 : ℝ) / a 2 < θ := by linarith
    have hgreedy_lt_two : greedyTwoTerm a θ < (2 : ℝ) / a 2 := by linarith
    have h01 : a 0 < a 1 := by
      refine lt_of_le_of_ne ha.a0_le_a1 ?_
      intro heq
      have ha2_eq : (a 2 : ℝ) = 2 * a 1 := by
        have h2 : a 2 = a 1 + a 0 := ha.add_two 0
        exact_mod_cast (show a 2 = 2 * a 1 by omega)
      have ha1_pos : (0 : ℝ) < a 1 := Int.cast_pos.mpr (ha.pos 1)
      have htwo_eq : (2 : ℝ) / a 2 = (1 : ℝ) / a 1 := by
        rw [ha2_eq]
        field_simp [ha1_pos.ne']
      rw [hg1] at hk_lt_greedy
      linarith
    have hθ_le : θ ≤ (1 : ℝ) / a 1 + (1 : ℝ) / a (firstRepeatThreshold a) := by
      by_contra hθ_gt
      push Not at hθ_gt
      have h4M : 4 ≤ firstRepeatThreshold a := four_le_firstRepeatThreshold ha h01
      have hrem : (1 : ℝ) / a (firstRepeatThreshold a) < θ - (1 : ℝ) / a k := by
        rw [hg1]
        linarith
      have hs_le : greedySecondIdx a θ ≤ firstRepeatThreshold a :=
        greedySecondIdx_le (by omega) hrem
      have hdiv_le : (1 : ℝ) / a (firstRepeatThreshold a) ≤ (1 : ℝ) / a (greedySecondIdx a θ) :=
        one_div_le_of_le ha hs_le
      have hspec := firstRepeatThreshold_spec_le ha h01
      rw [greedyTwoTerm_def, show greedyFirstIdx a θ = 1 from hg1] at hgreedy_lt_two
      linarith
    exact Or.inr (mem_repeatSuboptimalSet_iff.mpr (Or.inr (Or.inr ⟨h01, htwo_lt_θ, hθ_le⟩)))
  · have hk2 : 2 ≤ k := hk_gt1
    rcases lt_or_eq_of_le hmn with hmn_lt | rfl
    · have heq : greedyTwoTerm a θ = strictGreedyTwoTerm a θ :=
        greedyTwoTerm_eq_strictGreedyTwoTerm ha hpos hk2
      have hnotStrict :
          ¬ IsGreatest (strictTwoTermUnderapproxSet a θ) (strictGreedyTwoTerm a θ) := by
        intro hStrictGreat
        have hcand_mem : (1 : ℝ) / a m + (1 : ℝ) / a n ∈ strictTwoTermUnderapproxSet a θ :=
          mem_strictTwoTermUnderapproxSet_iff.mpr ⟨m, n, hm1, hmn_lt, rfl, hlt_θ⟩
        have hle := hStrictGreat.2 hcand_mem
        linarith
      exact Or.inl (mem_strictSuboptimalSet_of_not_isGreatest ha hpos hnotStrict)
    · have h2m : (2 : ℝ) / a m = (1 : ℝ) / a m + (1 : ℝ) / a m := by ring
      have htwo_lt_θ : (2 : ℝ) / a m < θ := by linarith
      have hgreedy_lt_two : greedyTwoTerm a θ < (2 : ℝ) / a m := by linarith
      have hθ_le_pred : θ ≤ (1 : ℝ) / a (k - 1) :=
        le_one_div_of_lt_greedyFirstIdx (by omega) (by omega)
      have hm_eq : m = k + 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hm_le | hm_ge
        · have hak_le : a k ≤ 2 * a (k - 1) := by
            have hrec := ha.rec_of_two_le hk2
            have hmono := ha.le_of_le (show k - 2 ≤ k - 1 by omega)
            omega
          have hak_pos : (0 : ℝ) < a k := Int.cast_pos.mpr (ha.pos k)
          have hak1_pos : (0 : ℝ) < a (k - 1) := Int.cast_pos.mpr (ha.pos (k - 1))
          have hpred_le_two_k : (1 : ℝ) / a (k - 1) ≤ (2 : ℝ) / a k := by
            rw [div_le_div_iff₀ hak1_pos hak_pos]
            exact_mod_cast (show 1 * a k ≤ 2 * a (k - 1) by omega)
          have h2k : (2 : ℝ) / a k = (1 : ℝ) / a k + (1 : ℝ) / a k := by ring
          have hkm : (1 : ℝ) / a k ≤ (1 : ℝ) / a m := one_div_le_of_le ha (by omega)
          linarith
        · have hadd2 : (2 : ℝ) / a (k + 2) < (1 : ℝ) / a k :=
            two_div_add_two_lt_one_div ha hk1
          have h2k2 : (2 : ℝ) / a (k + 2) = (1 : ℝ) / a (k + 2) + (1 : ℝ) / a (k + 2) := by ring
          have hmk2 : (1 : ℝ) / a m ≤ (1 : ℝ) / a (k + 2) := one_div_le_of_le ha (by omega)
          linarith
      subst hm_eq
      by_cases hkeven : k % 2 = 0
      · set j := k / 2 - 1
        have hk_eq : k = 2 * j + 2 := by omega
        have hlo : (2 : ℝ) / a (2 * j + 3) < θ := by
          simpa [show k + 1 = 2 * j + 3 by omega] using htwo_lt_θ
        have hθ_le : θ ≤ (1 : ℝ) / a (2 * j + 2) + (1 : ℝ) / a (2 * j + 4) := by
          by_contra hθ_gt
          push Not at hθ_gt
          have hrem : (1 : ℝ) / a (2 * j + 4) < θ - (1 : ℝ) / a k := by
            rw [hk_eq]
            linarith
          have hs_le : greedySecondIdx a θ ≤ 2 * j + 4 :=
            greedySecondIdx_le (by omega) hrem
          have hdiv_le : (1 : ℝ) / a (2 * j + 4) ≤ (1 : ℝ) / a (greedySecondIdx a θ) :=
            one_div_le_of_le ha hs_le
          have htwo_lt :=
            two_div_succ_lt_one_div_add_one_div_add_two ha (k := 2 * j + 2) (by omega)
          rw [greedyTwoTerm_def, show greedyFirstIdx a θ = 2 * j + 2 from hk_eq,
            show k + 1 = 2 * j + 3 by omega] at hgreedy_lt_two
          linarith
        exact Or.inr (mem_repeatSuboptimalSet_iff.mpr (Or.inl ⟨j, hlo, hθ_le⟩))
      · set j := (k - 3) / 2
        have hk_eq : k = 2 * j + 3 := by omega
        have hlo : (2 : ℝ) / a (2 * j + 4) < θ := by
          simpa [show k + 1 = 2 * j + 4 by omega] using htwo_lt_θ
        have hθ_le : θ ≤ (1 : ℝ) / a (2 * j + 3) + (1 : ℝ) / a (2 * j + 6) := by
          by_contra hθ_gt
          push Not at hθ_gt
          have hrem : (1 : ℝ) / a (2 * j + 6) < θ - (1 : ℝ) / a k := by
            rw [hk_eq]
            linarith
          have hs_le : greedySecondIdx a θ ≤ 2 * j + 6 :=
            greedySecondIdx_le (by omega) hrem
          have hdiv_le : (1 : ℝ) / a (2 * j + 6) ≤ (1 : ℝ) / a (greedySecondIdx a θ) :=
            one_div_le_of_le ha hs_le
          have htwo_lt := odd_repeat_lt_add_six ha j
          rw [greedyTwoTerm_def, show greedyFirstIdx a θ = 2 * j + 3 from hk_eq,
            show k + 1 = 2 * j + 4 by omega] at hgreedy_lt_two
          linarith
        exact Or.inr (mem_repeatSuboptimalSet_iff.mpr (Or.inr (Or.inl ⟨j, hlo, hθ_le⟩)))

/-- For any Fibonacci-type sequence `a` and `θ ∈ (0, 1]`, the compiled greedy two-term
underapproximation `greedyTwoTerm a θ` is the greatest element of `twoTermUnderapproxSet a θ`
(`1 ≤ m ≤ n`) if and only if `θ ∉ strictSuboptimalSet a ∪ repeatSuboptimalSet a`. -/
theorem isGreatest_greedyTwoTerm_iff {a : ℕ → ℤ} (ha : IsFibTypeSeq a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    IsGreatest (twoTermUnderapproxSet a θ) (greedyTwoTerm a θ) ↔
      θ ∉ strictSuboptimalSet a ∪ repeatSuboptimalSet a := by
  constructor
  · intro hGreat hmem
    exact not_isGreatest_greedyTwoTerm_of_mem_union ha hmem hGreat
  · intro hnotMem
    by_contra hnotGreat
    exact hnotMem (mem_union_of_not_isGreatest_greedyTwoTerm ha hθ.1 hnotGreat)

/-! ### Universal positive optimality witnesses at `θ = (1 : ℝ) / a 1` -/

/-- For every Fibonacci-type sequence `a`, `(1 : ℝ) / a 1` belongs to `(0, 1]`. -/
theorem one_div_a1_mem_Ioc {a : ℕ → ℤ} (ha : IsFibTypeSeq a) :
    (1 : ℝ) / a 1 ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨one_div_pos_of_fibType ha 1, one_div_a1_le_one ha⟩

private theorem one_div_a1_notMem_strictSuboptimalSet {a : ℕ → ℤ} (ha : IsFibTypeSeq a) :
    (1 : ℝ) / a 1 ∉ strictSuboptimalSet a := by
  intro hmem
  obtain ⟨n, hlo, hhi⟩ := mem_strictSuboptimalSet_iff.mp hmem
  obtain ⟨-, hlt, -⟩ := stratum_of_mem_strictSuboptimalIoc ha hlo hhi
  have hle : (1 : ℝ) / a (2 * n + 1) ≤ (1 : ℝ) / a 1 := one_div_le_of_le ha (by omega)
  linarith

private theorem one_div_a1_notMem_repeatSuboptimalSet {a : ℕ → ℤ} (ha : IsFibTypeSeq a) :
    (1 : ℝ) / a 1 ∉ repeatSuboptimalSet a := by
  intro hmem
  rcases mem_repeatSuboptimalSet_iff.mp hmem with ⟨n, hlo, hhi⟩ | ⟨n, hlo, hhi⟩ | ⟨h01, hlo, hhi⟩
  · obtain ⟨-, hlt, -⟩ := stratum_of_mem_evenRepeatIoc ha hlo hhi
    have hle : (1 : ℝ) / a (2 * n + 1) ≤ (1 : ℝ) / a 1 := one_div_le_of_le ha (by omega)
    linarith
  · obtain ⟨-, hlt, -⟩ := stratum_of_mem_oddRepeatIoc ha hlo hhi
    have hle : (1 : ℝ) / a (2 * n + 2) ≤ (1 : ℝ) / a 1 := one_div_le_of_le ha (by omega)
    linarith
  · obtain ⟨hgt, -, -⟩ := stratum_of_mem_firstRepeatIoc ha h01 hlo hhi
    linarith

/-- Universal positive optimality witness for distinct denominators: at `θ = (1 : ℝ) / a 1`,
`strictGreedyTwoTerm a (1 / a 1)` is the greatest element of
`strictTwoTermUnderapproxSet a (1 / a 1)` for every Fibonacci-type sequence `a`. -/
theorem isGreatest_strictGreedyTwoTerm_one_div_a1 {a : ℕ → ℤ} (ha : IsFibTypeSeq a) :
    IsGreatest (strictTwoTermUnderapproxSet a ((1 : ℝ) / a 1))
      (strictGreedyTwoTerm a ((1 : ℝ) / a 1)) :=
  (isGreatest_strictGreedyTwoTerm_iff_notMem_strictSuboptimalSet ha (one_div_a1_mem_Ioc ha)).mpr
    (one_div_a1_notMem_strictSuboptimalSet ha)

/-- Universal positive optimality witness for repeated-or-distinct denominators: at
`θ = (1 : ℝ) / a 1`, `greedyTwoTerm a (1 / a 1)` is the greatest element of
`twoTermUnderapproxSet a (1 / a 1)` for every Fibonacci-type sequence `a`. -/
theorem isGreatest_greedyTwoTerm_one_div_a1 {a : ℕ → ℤ} (ha : IsFibTypeSeq a) :
    IsGreatest (twoTermUnderapproxSet a ((1 : ℝ) / a 1))
      (greedyTwoTerm a ((1 : ℝ) / a 1)) := by
  rw [isGreatest_greedyTwoTerm_iff ha (one_div_a1_mem_Ioc ha), Set.mem_union, not_or]
  exact ⟨one_div_a1_notMem_strictSuboptimalSet ha, one_div_a1_notMem_repeatSuboptimalSet ha⟩

/-- Combined universal positive non-vacuity witness at `θ = (1 : ℝ) / a 1 ∈ (0, 1]`: both
`strictGreedyTwoTerm` (in `strictTwoTermUnderapproxSet`) and `greedyTwoTerm` (in
`twoTermUnderapproxSet`) attain the greatest two-term underapproximation for every Fibonacci-type
sequence `a`. -/
theorem isGreatest_strict_and_compiled_one_div_a1 {a : ℕ → ℤ} (ha : IsFibTypeSeq a) :
    IsGreatest (strictTwoTermUnderapproxSet a ((1 : ℝ) / a 1))
        (strictGreedyTwoTerm a ((1 : ℝ) / a 1)) ∧
      IsGreatest (twoTermUnderapproxSet a ((1 : ℝ) / a 1))
        (greedyTwoTerm a ((1 : ℝ) / a 1)) :=
  ⟨isGreatest_strictGreedyTwoTerm_one_div_a1 ha, isGreatest_greedyTwoTerm_one_div_a1 ha⟩

end Papers.arxiv_2501_14580
