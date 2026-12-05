/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guglielmo Vesco, "Guess my number! From
   binary tricks to general base representations, how many cards are needed?", arXiv:2510.01844
   (v3), https://arxiv.org/abs/2510.01844v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.RadixLog

/-!
# Guessing-Card Schemes, Card Count Formulas, and Maximum Representable Integers

Formalizes the positional guessing-card framework of Guglielmo Vesco (*"Guess My Number! From
Binary Tricks to General Base Representations - How Many Cards Do You Need?"*,
`arXiv:2510.01844v3`, Introduction and Section *"Beyond Binary: The Game in Any Base"*).

## Main declarations

* `Papers.arxiv_2510_01844.guessingCard`, `Papers.arxiv_2510_01844.guessingCardFamily`: the
  base-`b` guessing card for power `b ^ k` (`0 ≤ k ≤ p`) and nonzero coefficient `1 ≤ d < b` on
  `{1, …, b ^ (p + 1) - 1}`, together with the family of all `(b - 1) * (p + 1)` cards
  (Equation `(1)`).
* `Papers.arxiv_2510_01844.eq_sum_guessingCard_indicator`,
  `Papers.arxiv_2510_01844.eq_of_mem_guessingCard_iff`,
  `Papers.arxiv_2510_01844.card_guessingCardFamily`: exact reconstruction of any secret number
  `n ∈ {1, …, b ^ (p + 1) - 1}` from its card memberships, signature uniqueness, and the card
  count formula `N_card = (b - 1) * (p + 1)`.
* `Papers.arxiv_2510_01844.poloneCard`, `Papers.arxiv_2510_01844.poloneCard_injOn`,
  `Papers.arxiv_2510_01844.card_poloneCard_family`,
  `Papers.arxiv_2510_01844.eq_sum_poloneCard_indicator`,
  `Papers.arxiv_2510_01844.polone_secret_45`: Giuseppe Polone's 6-card binary game on
  `{1, …, 60}` (Figure 1b), injectivity and cardinality `6` of the card family, and the worked
  reconstruction `45 = 32 + 8 + 4 + 1`.
* `Papers.arxiv_2510_01844.baseThree_23_expansion`,
  `Papers.arxiv_2510_01844.baseThree_six_cards_count`: the 6-card base-`3` game on `{1, …, 26}`
  (Figure 2) and `23 = 2 * 3 ^ 2 + 1 * 3 ^ 1 + 2 * 3 ^ 0`.
* `Papers.arxiv_2510_01844.cardCount`, `Papers.arxiv_2510_01844.cardCount_eq_int_floor_logb`,
  `Papers.arxiv_2510_01844.cardCount_eq_real_floor_logb`,
  `Papers.arxiv_2510_01844.cardCount_eq_card_guessingCardFamily`,
  `Papers.arxiv_2510_01844.cardCount_minimal_iff`,
  `Papers.arxiv_2510_01844.cardCount_isLeast`: the logarithmic card-count formula
  `N_card(b, n) = (b - 1) * (⌊log_b n⌋ + 1)` (Equation `(2)`), its integer/real floor bridges,
  and its exact minimality (`IsLeast`) for covering `{1, …, n}`.
* `Papers.arxiv_2510_01844.cardCount_eq_on_pow_interval`,
  `Papers.arxiv_2510_01844.cardCount_jump_at_pow`,
  `Papers.arxiv_2510_01844.cardCount_tie_eight`,
  `Papers.arxiv_2510_01844.cardCount_reversal_sixteen`: stepwise plateau/jump growth vs `n`
  (Figure 3, `main.tex:229,235-241`) and `N_card` vs `b` showing non-monotonicity at `n = 8`
  (`4 = 4`) and `n = 16` (`8 < 9`, Figure 4, `main.tex:231,243-249`).
* `Papers.arxiv_2510_01844.maxRepresentable`,
  `Papers.arxiv_2510_01844.maxRepresentable_two`,
  `Papers.arxiv_2510_01844.maxRepresentable_eq_rpow_floor`,
  `Papers.arxiv_2510_01844.cardCount_le_iff_le_maxRepresentable`,
  `Papers.arxiv_2510_01844.baseThree_five_cards_maxRepresentable`: the maximum representable
  integer `n_max(b, N) = b ^ ⌊N / (b - 1)⌋ - 1` (Equation `(3)`), its binary specialization,
  its Galois adjunction with `cardCount`, and the worked `N_card = 5, b = 3` example.
-/

@[expose] public section

namespace Papers.arxiv_2510_01844

/-! ### General base-`b` guessing-card schemes and Equation `(1)` -/

/-- The base-`b` guessing card associated with power `b ^ k` and nonzero digit coefficient
`d ∈ {1, …, b - 1}` for guessing integers in `{1, …, b ^ (p + 1) - 1}`. -/
def guessingCard (b p k d : ℕ) : Finset ℕ :=
  Nat.radixDigitFiber b p k d

/-- Definitional unfolding lemma for `guessingCard`. -/
theorem guessingCard_def (b p k d : ℕ) :
    guessingCard b p k d = Nat.radixDigitFiber b p k d :=
  rfl

/-- Membership characterization for `guessingCard b p k d`. -/
@[simp]
theorem mem_guessingCard_iff {b p k d n : ℕ} :
    n ∈ guessingCard b p k d ↔ 1 ≤ n ∧ n ≤ b ^ (p + 1) - 1 ∧ n / b ^ k % b = d :=
  Nat.mem_radixDigitFiber_iff

/-- Every guessing card `guessingCard b p k d` is a subset of `{1, …, b ^ (p + 1) - 1}`. -/
theorem guessingCard_subset_Icc (b p k d : ℕ) :
    guessingCard b p k d ⊆ Finset.Icc 1 (b ^ (p + 1) - 1) :=
  Nat.radixDigitFiber_subset_Icc b p k d

/-- For fixed exponent `k`, cards corresponding to distinct nonzero coefficients `d₁ ≠ d₂` are
mutually exclusive (disjoint). -/
theorem disjoint_guessingCard (b p k : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≠ d₂) :
    Disjoint (guessingCard b p k d₁) (guessingCard b p k d₂) :=
  Nat.disjoint_radixDigitFiber b p k hd

/-- Reconstruction of any secret number `n ∈ {1, …, b ^ (p + 1) - 1}` (`2 ≤ b`) by summing
`d * b ^ k` over the cards `guessingCard b p k d` containing `n`. -/
theorem eq_sum_guessingCard_indicator {b p n : ℕ} (hb : 2 ≤ b) (hn1 : 1 ≤ n)
    (hn2 : n ≤ b ^ (p + 1) - 1) :
    n = ∑ k ∈ Finset.range (p + 1), ∑ d ∈ Finset.Ico 1 b,
      if n ∈ guessingCard b p k d then d * b ^ k else 0 := by
  conv_lhs => rw [Nat.eq_sum_radixDigitFiber_indicator hb hn1 hn2]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hmem : n ∈ guessingCard b p k d
  · have hrad : n ∈ Nat.radixDigitFiber b p k d := hmem
    simp only [hmem, hrad, ↓reduceIte]
  · have hrad : n ∉ Nat.radixDigitFiber b p k d := hmem
    simp only [hmem, hrad, ↓reduceIte]

/-- Binary specialization of card reconstruction: every `n ∈ {1, …, 2 ^ (p + 1) - 1}` is the sum
of `2 ^ k` over the binary cards `guessingCard 2 p k 1` (`0 ≤ k ≤ p`) containing `n`. -/
theorem eq_sum_guessingCard_two {p n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2 ^ (p + 1) - 1) :
    n = ∑ k ∈ Finset.range (p + 1), if n ∈ guessingCard 2 p k 1 then 2 ^ k else 0 := by
  conv_lhs => rw [Nat.eq_sum_radixDigitFiber_two hn1 hn2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hmem : n ∈ guessingCard 2 p k 1
  · have hrad : n ∈ Nat.radixDigitFiber 2 p k 1 := hmem
    simp only [hmem, hrad, ↓reduceIte]
  · have hrad : n ∉ Nat.radixDigitFiber 2 p k 1 := hmem
    simp only [hmem, hrad, ↓reduceIte]

/-- Uniqueness of the guessing-card signature: two integers in `{1, …, b ^ (p + 1) - 1}` (`2 ≤ b`)
that appear on the exact same cards `guessingCard b p k d` (`0 ≤ k ≤ p`, `1 ≤ d < b`) are
equal. -/
theorem eq_of_mem_guessingCard_iff {b p m n : ℕ} (hb : 2 ≤ b)
    (hm1 : 1 ≤ m) (hm2 : m ≤ b ^ (p + 1) - 1) (hn1 : 1 ≤ n) (hn2 : n ≤ b ^ (p + 1) - 1)
    (h : ∀ k ∈ Finset.range (p + 1), ∀ d ∈ Finset.Ico 1 b,
      m ∈ guessingCard b p k d ↔ n ∈ guessingCard b p k d) :
    m = n :=
  Nat.eq_of_mem_radixDigitFiber_iff hb hm1 hm2 hn1 hn2 h

/-- The complete family of guessing cards for base `b` and highest exponent `p`, indexed by pairs
`(k, d) ∈ {0, …, p} × {1, …, b - 1}`. -/
def guessingCardFamily (b p : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range (p + 1)) ×ˢ (Finset.Ico 1 b)).image fun x ↦ guessingCard b p x.1 x.2

/-- Definitional unfolding lemma for `guessingCardFamily`. -/
theorem guessingCardFamily_def (b p : ℕ) :
    guessingCardFamily b p =
      ((Finset.range (p + 1)) ×ˢ (Finset.Ico 1 b)).image fun x ↦ guessingCard b p x.1 x.2 :=
  rfl

/-- Distinct pairs `(k, d) ∈ {0, …, p} × {1, …, b - 1}` (`2 ≤ b`) produce distinct cards. -/
theorem guessingCard_injOn {b p : ℕ} (hb : 2 ≤ b) :
    Set.InjOn (fun x : ℕ × ℕ ↦ guessingCard b p x.1 x.2)
      ((Finset.range (p + 1)) ×ˢ (Finset.Ico 1 b)) :=
  Nat.radixDigitFiber_injOn hb

/-- **Equation `(1)`**: for base `b ≥ 2` and highest exponent `p`, the total
number of guessing cards is `N_card = (b - 1) * (p + 1)`. -/
theorem card_guessingCardFamily {b p : ℕ} (hb : 2 ≤ b) :
    (guessingCardFamily b p).card = (b - 1) * (p + 1) := by
  simpa only [guessingCardFamily_def, guessingCard_def] using
    Nat.card_image_radixDigitFiber (p := p) hb

/-- Binary specialization of Equation `(1)`: for `b = 2`, the card count reduces to `p + 1`. -/
theorem card_guessingCardFamily_two (p : ℕ) :
    (guessingCardFamily 2 p).card = p + 1 := by
  rw [card_guessingCardFamily le_rfl]
  norm_num

/-! ### Polone's 6-card binary game (`1..60`, Figure 1b) & base-`3` game (`1..26`, Figure 2) -/

/-- Giuseppe Polone's `k`-th binary guessing card (`0 ≤ k ≤ 5`) for secret numbers in
`{1, …, 60}` (Figure 1b), obtained by restricting `guessingCard 2 5 k 1` to `≤ 60`. -/
def poloneCard (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 60).filter fun n ↦ n ∈ guessingCard 2 5 k 1

/-- Definitional unfolding lemma for `poloneCard`. -/
theorem poloneCard_def (k : ℕ) :
    poloneCard k = (Finset.Icc 1 60).filter fun n ↦ n ∈ guessingCard 2 5 k 1 :=
  rfl

/-- Membership characterization for Polone's `k`-th card on `{1, …, 60}`. -/
@[simp]
theorem mem_poloneCard_iff {k n : ℕ} :
    n ∈ poloneCard k ↔ 1 ≤ n ∧ n ≤ 60 ∧ n / 2 ^ k % 2 = 1 := by
  rw [poloneCard_def, Finset.mem_filter, Finset.mem_Icc, mem_guessingCard_iff]
  omega

/-- Every integer `n ∈ {1, …, 60}` is reconstructed by summing `2 ^ k` over those `k ∈ {0, …, 5}`
for which `n ∈ poloneCard k`. -/
theorem eq_sum_poloneCard_indicator {n : ℕ} (hn1 : 1 ≤ n) (hn60 : n ≤ 60) :
    n = ∑ k ∈ Finset.range 6, if n ∈ poloneCard k then 2 ^ k else 0 := by
  have h63 : n ≤ 2 ^ (5 + 1) - 1 := by omega
  conv_lhs => rw [eq_sum_guessingCard_two hn1 h63]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hmem : n ∈ guessingCard 2 5 k 1
  · have hp : n ∈ poloneCard k := by
      rw [poloneCard_def, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn1, hn60⟩, hmem⟩
    simp only [hmem, hp, ↓reduceIte]
  · have hp : n ∉ poloneCard k := by
      rw [poloneCard_def, Finset.mem_filter]
      exact fun h ↦ hmem h.2
    simp only [hmem, hp, ↓reduceIte]

/-- Uniqueness on `{1, …, 60}`: if two numbers `m, n ∈ {1, …, 60}` appear on the exact same cards
among Polone's six cards, then `m = n`. -/
theorem eq_of_mem_poloneCard_iff {m n : ℕ}
    (hm1 : 1 ≤ m) (hm60 : m ≤ 60) (hn1 : 1 ≤ n) (hn60 : n ≤ 60)
    (h : ∀ k ∈ Finset.range 6, m ∈ poloneCard k ↔ n ∈ poloneCard k) :
    m = n := by
  rw [eq_sum_poloneCard_indicator hm1 hm60, eq_sum_poloneCard_indicator hn1 hn60]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [h k hk]

/-- Worked example from the Introduction: `45` appears on the cards for `2 ^ 5 = 32`, `2 ^ 3 = 8`,
`2 ^ 2 = 4`, and `2 ^ 0 = 1` (and not on `2 ^ 4 = 16` or `2 ^ 1 = 2`), with
`32 + 8 + 4 + 1 = 45`. -/
theorem polone_secret_45 :
    45 ∈ poloneCard 5 ∧ 45 ∉ poloneCard 4 ∧ 45 ∈ poloneCard 3 ∧
      45 ∈ poloneCard 2 ∧ 45 ∉ poloneCard 1 ∧ 45 ∈ poloneCard 0 ∧
      2 ^ 5 + 2 ^ 3 + 2 ^ 2 + 2 ^ 0 = 45 := by
  decide

/-- Six binary cards (`p = 5`) cover up to `2 ^ 6 - 1 = 63` (matching Equation `(1)`). -/
theorem polone_full_binary_range :
    (guessingCardFamily 2 5).card = 6 ∧ 2 ^ (5 + 1) - 1 = 63 :=
  ⟨card_guessingCardFamily_two 5, rfl⟩

/-- Distinct indices `k ∈ {0, …, 5}` produce distinct Polone cards (`2 ^ k ∈ poloneCard k`,
whereas `2 ^ k ∉ poloneCard j` for `j ≠ k`). -/
theorem poloneCard_injOn : Set.InjOn poloneCard (Finset.range 6) := by
  intro k hk j hj heq
  simp only [Finset.coe_range, Set.mem_Iio] at hk hj
  have hmem : 2 ^ k ∈ poloneCard j := by
    rw [← heq, mem_poloneCard_iff]
    refine ⟨Nat.one_le_pow k 2 (by decide), ?_, ?_⟩
    · have : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · rw [Nat.div_self (pow_pos (by decide) k)]
  rw [mem_poloneCard_iff] at hmem
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_pow : 2 ^ k < 2 ^ j := Nat.pow_lt_pow_right (by decide) hlt
    rw [Nat.div_eq_of_lt hlt_pow] at hmem
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, k = (t + 1) + j := ⟨k - j - 1, by omega⟩
    have hdiv : 2 ^ (t + 1 + j) / 2 ^ j = 2 ^ (t + 1) := by
      rw [pow_add, Nat.mul_div_cancel _ (pow_pos (by decide) j)]
    have hmod : 2 ^ (t + 1) % 2 = 0 := by
      rw [pow_succ']
      exact Nat.mul_mod_right 2 (2 ^ t)
    rw [hdiv, hmod] at hmem
    omega

/-- Polone's family of binary cards on `{1, …, 60}` has cardinality `6`. -/
theorem card_poloneCard_family : ((Finset.range 6).image poloneCard).card = 6 := by
  rw [Finset.card_image_of_injOn poloneCard_injOn, Finset.card_range]

/-- Worked base-`3` example from Figure 2 and the v3 walkthrough (`main.tex:198-202`):
`23 = 2 * 3 ^ 2 + 1 * 3 ^ 1 + 2 * 3 ^ 0`, showing `23` appears in the cards for `2 * 3^2`
(`guessingCard 3 2 2 2`), `1 * 3^1` (`guessingCard 3 2 1 1`), and `2 * 3^0`
(`guessingCard 3 2 0 2`). -/
theorem baseThree_23_expansion :
    23 = 2 * 3 ^ 2 + 1 * 3 ^ 1 + 2 * 3 ^ 0 ∧
      23 ∈ guessingCard 3 2 2 2 ∧ 23 ∉ guessingCard 3 2 2 1 ∧
      23 ∈ guessingCard 3 2 1 1 ∧ 23 ∉ guessingCard 3 2 1 2 ∧
      23 ∈ guessingCard 3 2 0 2 ∧ 23 ∉ guessingCard 3 2 0 1 := by
  decide

/-- Base-`3` game with `p = 2` (Figure 2): `6` cards cover `{1, …, 26}` (`3 ^ 3 - 1 = 26`), and
each of the six cards contains `9` numbers. -/
theorem baseThree_six_cards_count :
    (guessingCardFamily 3 2).card = 6 ∧ 3 ^ (2 + 1) - 1 = 26 ∧
      ∀ k ∈ Finset.range 3, ∀ d ∈ Finset.Ico 1 3, (guessingCard 3 2 k d).card = 9 := by
  refine ⟨by rw [card_guessingCardFamily (by decide)], rfl, ?_⟩
  decide

/-! ### Logarithmic card count (Equation `(2)`), Figure 3, Figure 4, and Equation `(3)` -/

/-- **Equation `(2)`**: the number of base-`b` cards required to identify `n`,
given by `N_card(b, n) = (b - 1) * (⌊log_b n⌋ + 1)`. -/
def cardCount (b n : ℕ) : ℕ :=
  (b - 1) * (Nat.log b n + 1)

/-- Definitional unfolding lemma for `cardCount`. -/
theorem cardCount_def (b n : ℕ) :
    cardCount b n = (b - 1) * (Nat.log b n + 1) :=
  rfl

/-- Binary specialization of Equation `(2)`: `N_card(2, n) = ⌊log_2 n⌋ + 1`. -/
theorem cardCount_two (n : ℕ) : cardCount 2 n = Nat.log 2 n + 1 := by
  rw [cardCount_def]
  norm_num

/-- Exact integer-floor identity for Equation `(2)`: for `1 < b` and `0 < n`,
`(cardCount b n : ℤ) = ((b : ℤ) - 1) * (⌊Real.logb (b : ℝ) (n : ℝ)⌋ + 1)`. -/
theorem cardCount_eq_int_floor_logb {b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    ((cardCount b n : ℕ) : ℤ) =
      ((b : ℤ) - 1) * (⌊Real.logb (b : ℝ) (n : ℝ)⌋ + 1) := by
  rw [cardCount_def, Int.floor_logb_natCast hb hn]
  have hb1 : 1 ≤ b := by omega
  push_cast [hb1]
  ring

/-- Exact real-floor identity for Equation `(2)`: for `1 < b` and `0 < n`,
`(cardCount b n : ℝ) = ((b : ℝ) - 1) * ((⌊Real.logb (b : ℝ) (n : ℝ)⌋ : ℝ) + 1)`. -/
theorem cardCount_eq_real_floor_logb {b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    ((cardCount b n : ℕ) : ℝ) =
      ((b : ℝ) - 1) * ((⌊Real.logb (b : ℝ) (n : ℝ)⌋ : ℝ) + 1) := by
  exact_mod_cast cardCount_eq_int_floor_logb hb hn

/-- Exact family-cardinality form of Equation `(2)`: for `2 ≤ b`, choosing `p = Nat.log b n`
produces a guessing-card family of cardinality `cardCount b n`. -/
theorem cardCount_eq_card_guessingCardFamily {b n : ℕ} (hb : 2 ≤ b) :
    (guessingCardFamily b (Nat.log b n)).card = cardCount b n := by
  rw [card_guessingCardFamily hb, cardCount_def]

/-- Minimality of `cardCount b n`: for `2 ≤ b` and `1 ≤ n`, a highest-exponent bound `p` suffices
to represent `{1, …, n}` (`n ≤ b ^ (p + 1) - 1`) if and only if
`(b - 1) * (p + 1) ≥ cardCount b n`; in particular, `p = Nat.log b n` achieves the exact minimum
card count `cardCount b n`. -/
theorem cardCount_minimal_iff {b n p : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    n ≤ b ^ (p + 1) - 1 ↔ cardCount b n ≤ (guessingCardFamily b p).card := by
  rw [card_guessingCardFamily hb, cardCount_def,
    ← Nat.log_le_iff_le_pow_succ_sub_one (by omega : 1 < b) hn]
  have hb_pos : 0 < b - 1 := by omega
  constructor
  · intro hle
    exact Nat.mul_le_mul_left (b - 1) (Nat.add_le_add_right hle 1)
  · intro hmul
    have hle1 : Nat.log b n + 1 ≤ p + 1 := Nat.le_of_mul_le_mul_left hmul hb_pos
    omega

/-- Least-cardinality characterization (Theorem 1, `main.tex:281-287`): for `2 ≤ b` and `1 ≤ n`,
`cardCount b n` is the minimum number of base-`b` guessing cards required to cover `{1, …, n}`. -/
theorem cardCount_isLeast {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    IsLeast {m : ℕ | ∃ p : ℕ, n ≤ b ^ (p + 1) - 1 ∧ m = (guessingCardFamily b p).card}
      (cardCount b n) := by
  refine ⟨⟨Nat.log b n, ?_, (cardCount_eq_card_guessingCardFamily hb).symm⟩, ?_⟩
  · exact Nat.le_sub_one_of_lt (Nat.lt_pow_succ_log_self (by omega) n)
  · rintro m ⟨p, hp, rfl⟩
    exact (cardCount_minimal_iff hb hn).mp hp

/-- **Figure 3** (stepwise growth): for `2 ≤ b` and any block exponent `k : ℕ`, `cardCount b n`
is constant equal to `(b - 1) * (k + 1)` across `b ^ k ≤ n ≤ b ^ (k + 1) - 1`. -/
theorem cardCount_eq_on_pow_interval {b k n : ℕ} (hb : 2 ≤ b) (hlo : b ^ k ≤ n)
    (hhi : n ≤ b ^ (k + 1) - 1) :
    cardCount b n = (b - 1) * (k + 1) := by
  have hb1 : 1 < b := by omega
  have hpow : 1 ≤ b ^ (k + 1) := Nat.one_le_pow (k + 1) b (by omega)
  have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos (by omega) k) hlo
  have hlt : n < b ^ (k + 1) := by omega
  have hlog : Nat.log b n = k :=
    (Nat.log_eq_iff_pow_le_and_lt_pow hb1 hn_pos).mpr ⟨hlo, hlt⟩
  rw [cardCount_def, hlog]

/-- **Figure 3** (block jump): crossing from `b ^ (k + 1) - 1` to `b ^ (k + 1)` (`2 ≤ b`)
increases `cardCount b` by `b - 1`. -/
theorem cardCount_jump_at_pow {b k : ℕ} (hb : 2 ≤ b) :
    cardCount b (b ^ (k + 1)) = cardCount b (b ^ (k + 1) - 1) + (b - 1) := by
  have hb1 : 1 < b := by omega
  have hlog_hi : Nat.log b (b ^ (k + 1)) = k + 1 := Nat.log_pow hb1 (k + 1)
  have hpow_lo : b ^ k ≤ b ^ (k + 1) - 1 := by
    have hmul : b ^ k * 2 ≤ b ^ k * b := Nat.mul_le_mul_left (b ^ k) hb
    have hpk : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
    rw [← pow_succ] at hmul
    omega
  rw [cardCount_def, hlog_hi, cardCount_eq_on_pow_interval hb hpow_lo le_rfl]
  ring

/-- **Figure 4** (tie witness at `n = 8`): both `b = 2` and `b = 3` require `4` cards for
`n = 8`. -/
theorem cardCount_tie_eight :
    cardCount 2 8 = 4 ∧ cardCount 3 8 = 4 := by
  decide

/-- **Figure 4** (non-monotonicity witness at `n = 16`): `b = 5` requires `8` cards whereas `b = 4`
requires `9` cards (`N_card(5, 16) < N_card(4, 16)`). -/
theorem cardCount_reversal_sixteen :
    cardCount 5 16 = 8 ∧ cardCount 4 16 = 9 ∧ cardCount 5 16 < cardCount 4 16 := by
  decide

/-- **Equation `(3)`** (`main.tex:251-256`): for base `b` and available card count `N`, the largest
representable integer is `n_max(b, N) = b ^ ⌊N / (b - 1)⌋ - 1`. -/
def maxRepresentable (b N : ℕ) : ℕ :=
  b ^ (N / (b - 1)) - 1

/-- Definitional unfolding lemma for `maxRepresentable`. -/
theorem maxRepresentable_def (b N : ℕ) :
    maxRepresentable b N = b ^ (N / (b - 1)) - 1 :=
  rfl

/-- Binary specialization of Equation `(3)`: `n_max(2, N) = 2 ^ N - 1`. -/
theorem maxRepresentable_two (N : ℕ) : maxRepresentable 2 N = 2 ^ N - 1 := by
  rw [maxRepresentable_def]
  simp only [show 2 - 1 = 1 from rfl, Nat.div_one]

/-- Real-floor expression for Equation `(3)`: for `1 < b` and `N : ℕ`,
`(maxRepresentable b N : ℝ) = (b : ℝ) ^ ⌊(N : ℝ) / ((b : ℝ) - 1)⌋ - 1`. -/
theorem maxRepresentable_eq_rpow_floor {b N : ℕ} (hb : 1 < b) :
    (maxRepresentable b N : ℝ) =
      (b : ℝ) ^ ⌊(N : ℝ) / ((b : ℝ) - 1)⌋ - 1 := by
  have hb1R : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (1 : ℝ) < b := by exact_mod_cast hb
    linarith
  have hfloor_int : ⌊(N : ℝ) / ((b : ℝ) - 1)⌋ = ((N / (b - 1) : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast, le_div_iff₀ hb1R, div_lt_iff₀ hb1R]
    have hb_sub : ((b : ℝ) - 1) = ((b - 1 : ℕ) : ℝ) := by
      have : 1 ≤ b := by omega
      push_cast [this]
      ring
    have hdiv := Nat.div_add_mod N (b - 1)
    have hmod := Nat.mod_lt N (by omega : 0 < b - 1)
    rw [Nat.mul_comm] at hdiv
    have hnat : (N / (b - 1)) * (b - 1) ≤ N ∧ N < (N / (b - 1) + 1) * (b - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hb_sub]
    exact_mod_cast hnat
  have hpow1 : 1 ≤ b ^ (N / (b - 1)) := Nat.one_le_pow (N / (b - 1)) b (by omega)
  rw [maxRepresentable_def, hfloor_int, zpow_natCast]
  push_cast [hpow1]
  rfl

/-- Galois adjunction between `cardCount` (Equation `(2)`) and `maxRepresentable` (Equation `(3)`):
for `2 ≤ b`, `1 ≤ n`, and `N : ℕ`, `n` can be represented using at most `N` base-`b` cards
(`cardCount b n ≤ N`) if and only if `n ≤ maxRepresentable b N`. -/
theorem cardCount_le_iff_le_maxRepresentable {b n N : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    cardCount b n ≤ N ↔ n ≤ maxRepresentable b N := by
  have hb1 : 1 < b := by omega
  have hb_sub : 0 < b - 1 := by omega
  have hpow : 1 ≤ b ^ (N / (b - 1)) := Nat.one_le_pow (N / (b - 1)) b (by omega)
  rw [cardCount_def, maxRepresentable_def]
  calc
    (b - 1) * (Nat.log b n + 1) ≤ N
      ↔ (Nat.log b n + 1) * (b - 1) ≤ N := by rw [Nat.mul_comm]
    _ ↔ Nat.log b n + 1 ≤ N / (b - 1) := (Nat.le_div_iff_mul_le hb_sub).symm
    _ ↔ Nat.log b n < N / (b - 1) := by omega
    _ ↔ n < b ^ (N / (b - 1)) := Nat.log_lt_iff_lt_pow hb1 (by omega : n ≠ 0)
    _ ↔ n ≤ b ^ (N / (b - 1)) - 1 := by omega

/-- Polone's 6-card binary game (`N = 6, b = 2`) has maximum representable integer
`n_max(2, 6) = 63` (`main.tex:178-182`). -/
theorem polone_maxRepresentable_six : maxRepresentable 2 6 = 63 := by
  decide

/-- Concrete v3 worked example (`main.tex:256`) for `N_card = 5` and base `b = 3`:
`5 / (3 - 1) = 5 / 2`, `⌊5 / (3 - 1)⌋ = 2`, `maxRepresentable 3 5 = 3 ^ 2 - 1 = 8`,
supporting `p = 1` (`4` cards) while `p = 2` requires `6` cards. -/
theorem baseThree_five_cards_maxRepresentable :
    (5 : ℝ) / ((3 : ℝ) - 1) = 5 / 2 ∧ ⌊(5 : ℝ) / ((3 : ℝ) - 1)⌋ = 2 ∧
      maxRepresentable 3 5 = 8 ∧ (guessingCardFamily 3 1).card = 4 ∧
      (guessingCardFamily 3 2).card = 6 := by
  refine ⟨by norm_num, Int.floor_eq_iff.mpr (by norm_num), by decide, ?_, ?_⟩
  · rw [card_guessingCardFamily (by decide)]
  · rw [card_guessingCardFamily (by decide)]

end Papers.arxiv_2510_01844
