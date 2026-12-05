module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Phan, Ilie Ugarcovici, "On the Expected
   Duration of a Generalized Bingo Game", arXiv:2511.20932 (v1),
   https://arxiv.org/abs/2511.20932v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20932.Cards
public import Papers.arxiv_2511_20932.PatternFramework

/-!
# Single-Player Generalized Bingo Distribution and Expectation

This module formalizes under standard Lean axioms the probability distribution, expected game
duration, affine linearity in the column range `m`, independent Bernoulli(`p`) square-marking
integral representation, and exact `3 × 3` rational benchmarks for single-player generalized
`(n, m)`-Bingo games.

Both the classical center-free-space `(n, m)`-Bingo game (winning family `cardWinningLines card`
modeled on `bingoGridLines n`) and the full-grid no-free-space `(n, m)`-Bingo variant (winning
family `cardFullWinningLines card` modeled on `fullGridLines n`) are formalized, together with the
unconditional joint uniform distribution over a randomly generated valid `(n, m)`-Bingo card and a
randomly ordered caller draw sequence.

## Main declarations

* `Papers.arxiv_2511_20932.bingoSum`, `Papers.arxiv_2511_20932.bingoCalls`,
  `Papers.arxiv_2511_20932.expectedBingoCalls`: alternating pattern-union sum $S_n$, hitting time
  $\mathbf{B}$ on a fixed `(n, m)`-Bingo card, and its expectation over `callerMeasure`.
* `Papers.arxiv_2511_20932.singlePlayerJointMeasure`,
  `Papers.arxiv_2511_20932.isProbabilityMeasure_singlePlayerJointMeasure`,
  `Papers.arxiv_2511_20932.expectedRandomCardBingoCalls`: joint uniform measure over valid cards
  and caller sequences (`n ≤ m`) and the unconditional expected game duration.
* `Papers.arxiv_2511_20932.bingoCalls_cdf_eq_inclusion_exclusion`,
  `Papers.arxiv_2511_20932.bingoCalls_cdf_eq_sum_choose`,
  `Papers.arxiv_2511_20932.bingoCalls_cdf_eq_grid_sum_choose`,
  `Papers.arxiv_2511_20932.bingoCalls_cdf_card_invariant`: inclusion-exclusion and binomial CDF
  formulas and invariance of the distribution across all valid `(n, m)`-Bingo cards.
* `Papers.arxiv_2511_20932.bingoCalls_pmf_eq_cdf_sub`,
  `Papers.arxiv_2511_20932.bingoCalls_pmf_eq_sum_choose_sub`,
  `Papers.arxiv_2511_20932.bingoCalls_pmf_eq_sum_choose_pred`,
  `Papers.arxiv_2511_20932.bingoCalls_pmf_eq_sum_mul_choose`,
  `Papers.arxiv_2511_20932.expectedBingoCalls_eq_sum_pmf`,
  `Papers.arxiv_2511_20932.expectedBingoCalls_eq_double_sum`: PMF identities and double-sum
  expectation expansion.
* `Papers.arxiv_2511_20932.expectedBingoCalls_eq`,
  `Papers.arxiv_2511_20932.expectedRandomCardBingoCalls_eq`,
  `Papers.arxiv_2511_20932.expectedBingoCalls_linear_in_m`,
  `Papers.arxiv_2511_20932.expectedRandomCardBingoCalls_linear_in_m`: exact single-player
  expectation formula $(mn + 1)(1 - S_n)$ and affine linearity in $m$.
* `Papers.arxiv_2511_20932.bingoMarkedProb`, `Papers.arxiv_2511_20932.bingoNoLineProb`,
  `Papers.arxiv_2511_20932.bingoMarkedProb_eq_bernoulli`,
  `Papers.arxiv_2511_20932.bingoNoLineProb_eq_bernoulli`,
  `Papers.arxiv_2511_20932.bingoSum_eq_integral`,
  `Papers.arxiv_2511_20932.one_sub_bingoSum_eq_integral`,
  `Papers.arxiv_2511_20932.one_sub_bingoSum_eq_uniformExpectation`,
  `Papers.arxiv_2511_20932.bingoNoLineProb_pos_and_lt_one`,
  `Papers.arxiv_2511_20932.one_sub_bingoSum_pos_and_lt_one`,
  `Papers.arxiv_2511_20932.expectedBingoCalls_eq_mul_uniformExpectation`,
  `Papers.arxiv_2511_20932.expectedRandomCardBingoCalls_eq_mul_uniformExpectation`: Bernoulli(`p`)
  square-marking interpretation, strict `(0, 1)` bounds for `2 ≤ n`, and product expectation
  formulas.
* `Papers.arxiv_2511_20932.bingoSum_one`, `Papers.arxiv_2511_20932.bingoSum_three`,
  `Papers.arxiv_2511_20932.one_sub_bingoSum_three`,
  `Papers.arxiv_2511_20932.bingoSum_one_ne_bingoSum_three`,
  `Papers.arxiv_2511_20932.one_sub_bingoSum_three_lt_five`,
  `Papers.arxiv_2511_20932.not_affine_in_n_expectedRandomCardBingoCalls`,
  `Papers.arxiv_2511_20932.fullBingoSum`, `Papers.arxiv_2511_20932.fullBingoCalls`,
  `Papers.arxiv_2511_20932.expectedFullBingoCalls`,
  `Papers.arxiv_2511_20932.expectedFullBingoCalls_eq`,
  `Papers.arxiv_2511_20932.one_sub_fullBingoSum_pos_and_lt_one`,
  `Papers.arxiv_2511_20932.fullBingoSum_three`: exact rational values $S_3 = 43/70$,
  $1 - S_3 = 27/70$, non-linearity in $n$, $1 - S_3 < 1 - S_5$, full-grid single-player
  theory, and full-grid value $659/1260$.

## Source correspondence

* Section 2 of `arXiv:2511.20932v1` (`main.tex`, lines 49–95): single-card Bingo hitting time,
  cumulative distribution function via inclusion-exclusion, binomial coefficient identities,
  probability mass function identities, and expectation double-sum equation.
* Section 3 of `arXiv:2511.20932v1` (`main.tex`, lines 114–219): single-player expectation
  theorem $\mathbb{E}[\mathbf{B}] = (mn + 1)(1 - S_n)$, slope-intercept linearity in $m$,
  non-linearity remark in $n$, Table 1 ($n = 3$ value $S_3 = 43/70$ and $1 - S_3 < 1 - S_5$), and
  Bernoulli($p$) integral interpretation of $1 - S_n$.
* Abstract and Section 4 of `arXiv:2511.20932v1` (`main.tex`, lines 29 and 282–300): full-grid
  (no-free-space) `n × n` Bingo variant.

## Formalization Notes

None.
-/

public section

open scoped Finset ProbabilityTheory

namespace Papers.arxiv_2511_20932

/-! ### Helper lemmas for pattern-family embeddings and finite uniform products -/

private theorem sum_powerset_nonempty_image_emb {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (𝓛 : Finset (Finset α)) (Φ : ℕ → ℕ → ℝ) :
    (∑ Y ∈ (𝓛.image (fun L ↦ L.map f)).powerset.filter Finset.Nonempty,
      Φ #Y (patternUnionCard Y)) =
      ∑ X ∈ 𝓛.powerset.filter Finset.Nonempty, Φ #X (patternUnionCard X) := by
  symm
  have hginj : Function.Injective (fun L : Finset α ↦ L.map f) := Finset.map_injective f
  refine Finset.sum_bij (fun X _ ↦ X.image (fun L ↦ L.map f)) ?_ ?_ ?_ ?_
  · intro X hX
    rcases Finset.mem_filter.mp hX with ⟨hXpow, hXne⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hXne.image _⟩
    exact Finset.image_subset_image (Finset.mem_powerset.mp hXpow)
  · intro X₁ _ X₂ _ h
    exact Finset.image_injective hginj h
  · intro Y hY
    rcases Finset.mem_filter.mp hY with ⟨hYpow, hYne⟩
    have hYsub : Y ⊆ 𝓛.image (fun L ↦ L.map f) := Finset.mem_powerset.mp hYpow
    let X := 𝓛.filter (fun L ↦ L.map f ∈ Y)
    have hXY : X.image (fun L ↦ L.map f) = Y := by
      ext M
      simp only [Finset.mem_image, Finset.mem_filter, X]
      constructor
      · rintro ⟨L, ⟨_, hLM⟩, rfl⟩
        exact hLM
      · intro hMY
        rcases Finset.mem_image.mp (hYsub hMY) with ⟨L, hL𝓛, rfl⟩
        exact ⟨L, ⟨hL𝓛, hMY⟩, rfl⟩
    have hXne : X.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.image_empty] at hXY
      exact hYne.ne_empty hXY.symm
    exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ 𝓛), hXne⟩,
      hXY⟩
  · intro X _
    rw [Finset.card_image_of_injective X hginj]
    have hunion : patternUnionCard (X.image (fun L ↦ L.map f)) = patternUnionCard X := by
      rw [patternUnionCard_def, patternUnionCard_def]
      have hbi : (X.image (fun L ↦ L.map f)).biUnion id = (X.biUnion id).map f := by
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_map]
        constructor
        · rintro ⟨_, ⟨L, hL, rfl⟩, hy⟩
          rcases Finset.mem_map.mp hy with ⟨a, ha, rfl⟩
          exact ⟨a, ⟨L, hL, ha⟩, rfl⟩
        · rintro ⟨a, ⟨L, hL, ha⟩, rfl⟩
          exact ⟨L.map f, ⟨L, hL, rfl⟩, Finset.mem_map_of_mem f ha⟩
      rw [hbi, Finset.card_map]
    rw [hunion]

private theorem uniformOn_univ_real_singleton {γ : Type*} [Fintype γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] (x : γ) :
    (ProbabilityTheory.uniformOn (Set.univ : Set γ)).real {x} = (Fintype.card γ : ℝ)⁻¹ := by
  classical
  have hx : ({x} : Set γ) = (({x} : Finset γ) : Set γ) := by simp
  rw [MeasureTheory.measureReal_def, hx, ← Finset.coe_univ,
    ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter, Finset.card_singleton,
    Finset.card_univ, Nat.cast_one, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast,
    one_div]

/-! ### Part 1: Single-player random variables, alternating sums, and joint measure -/

/-- Alternating pattern-union sum
$S_n = \sum_{\emptyset \neq X \subseteq \mathcal{L}} (-1)^{|X|+1} \frac{1}{m(X)+1}$ over the
family `bingoGridLines n` of classical center-free-space winning lines on an `n × n` grid. -/
noncomputable def bingoSum (n : ℕ) : ℝ :=
  patternAlternatingSum (bingoGridLines n)

/-- Definitional unfolding of `bingoSum`. -/
theorem bingoSum_def (n : ℕ) :
    bingoSum n = patternAlternatingSum (bingoGridLines n) := by rfl

/-- Explicit inclusion-exclusion sum expansion of `bingoSum`. -/
theorem bingoSum_eq_sum (n : ℕ) :
    bingoSum n =
      ∑ X ∈ (bingoGridLines n).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#X + 1) * (1 / ((patternUnionCard X : ℝ) + 1)) := by
  rw [bingoSum_def, patternAlternatingSum_def]

/-- For every valid `(n, m)`-Bingo card `card`, the alternating pattern-union sum of its winning
number lines `cardWinningLines card` depends only on the grid size `n` and equals `bingoSum n`. -/
theorem patternAlternatingSum_cardWinningLines {n m : ℕ} (card : BingoCard n m) :
    patternAlternatingSum (cardWinningLines card) = bingoSum n := by
  rw [cardWinningLines_def, bingoSum_def, patternAlternatingSum_image_emb card.entryEmb]

/-- Number of caller draws required to complete at least one classical winning line on `card`
under caller draw sequence `σ`. -/
noncomputable def bingoCalls {n m : ℕ} (card : BingoCard n m)
    (σ : CallerOrder (callPool n m)) : ℕ :=
  patternHittingTime (cardWinningLines card) σ

/-- Definitional unfolding of `bingoCalls`. -/
theorem bingoCalls_def {n m : ℕ} (card : BingoCard n m)
    (σ : CallerOrder (callPool n m)) :
    bingoCalls card σ = patternHittingTime (cardWinningLines card) σ := by rfl

/-- Classical Bingo on an `(n, m)`-Bingo card is always achieved within at most `m * n` draws. -/
theorem bingoCalls_le_mul {n m : ℕ} (card : BingoCard n m)
    (σ : CallerOrder (callPool n m)) :
    bingoCalls card σ ≤ m * n := by
  rw [bingoCalls_def, ← card_callPool n m]
  exact patternHittingTime_le_card_pool (cardWinningLines_nonempty card)
    (fun _ ↦ subset_callPool_of_mem_cardWinningLines card) σ

/-- When `2 ≤ n`, every classical winning line on `card` is nonempty, so achieving Bingo requires
at least `1` caller draw. -/
theorem one_le_bingoCalls {n m : ℕ} (hn : 2 ≤ n) (card : BingoCard n m)
    (σ : CallerOrder (callPool n m)) :
    1 ≤ bingoCalls card σ := by
  rw [bingoCalls_def]
  exact patternHittingTime_pos_of_nonempty (cardWinningLines_nonempty card)
    (fun _ ↦ subset_callPool_of_mem_cardWinningLines card)
    (fun _ ↦ nonempty_of_mem_cardWinningLines hn card) σ

/-- Expected number of caller draws required to complete a fixed `(n, m)`-Bingo card `card` under a
uniformly random caller draw sequence. -/
noncomputable def expectedBingoCalls {n m : ℕ} (card : BingoCard n m) : ℝ :=
  ∫ σ, (bingoCalls card σ : ℝ) ∂(callerMeasure (callPool n m))

/-- Definitional unfolding of `expectedBingoCalls`. -/
theorem expectedBingoCalls_def {n m : ℕ} (card : BingoCard n m) :
    expectedBingoCalls card = ∫ σ, (bingoCalls card σ : ℝ) ∂(callerMeasure (callPool n m)) := by
  rfl

/-- Joint uniform probability measure over all pairs `(card, σ)` consisting of a valid
`(n, m)`-Bingo card and a caller draw sequence over `callPool n m`. -/
noncomputable def singlePlayerJointMeasure (n m : ℕ) :
    MeasureTheory.Measure (BingoCard n m × CallerOrder (callPool n m)) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Definitional unfolding of `singlePlayerJointMeasure`. -/
theorem singlePlayerJointMeasure_def (n m : ℕ) :
    singlePlayerJointMeasure n m = ProbabilityTheory.uniformOn Set.univ := by rfl

/-- `singlePlayerJointMeasure n m` is a finite measure for every `(n, m)`. -/
instance instIsFiniteMeasureSinglePlayerJointMeasure (n m : ℕ) :
    MeasureTheory.IsFiniteMeasure (singlePlayerJointMeasure n m) := by
  rw [singlePlayerJointMeasure_def]
  infer_instance

/-- Whenever `n ≤ m`, the space of valid `(n, m)`-Bingo cards is nonempty and
`singlePlayerJointMeasure n m` is a probability measure. -/
theorem isProbabilityMeasure_singlePlayerJointMeasure {n m : ℕ} (hm : n ≤ m) :
    MeasureTheory.IsProbabilityMeasure (singlePlayerJointMeasure n m) := by
  have : Nonempty (BingoCard n m) := ⟨canonicalBingoCard hm⟩
  rw [singlePlayerJointMeasure_def]
  infer_instance

/-- Unconditional expected number of caller draws required to achieve classical Bingo when both the
`(n, m)`-Bingo card and the caller draw sequence are chosen uniformly and independently at
random. -/
noncomputable def expectedRandomCardBingoCalls (n m : ℕ) : ℝ :=
  ∫ ω, (bingoCalls ω.1 ω.2 : ℝ) ∂(singlePlayerJointMeasure n m)

/-- Definitional unfolding of `expectedRandomCardBingoCalls`. -/
theorem expectedRandomCardBingoCalls_def (n m : ℕ) :
    expectedRandomCardBingoCalls n m =
      ∫ ω, (bingoCalls ω.1 ω.2 : ℝ) ∂(singlePlayerJointMeasure n m) := by rfl

private theorem jointIntegral_eq_card_inv_mul_sum {n m : ℕ}
    (g : BingoCard n m → CallerOrder (callPool n m) → ℝ) :
    (∫ ω, g ω.1 ω.2 ∂(singlePlayerJointMeasure n m)) =
      (Fintype.card (BingoCard n m) : ℝ)⁻¹ *
        ∑ card : BingoCard n m, ∫ σ, g card σ ∂(callerMeasure (callPool n m)) := by
  rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite), Fintype.sum_prod_type]
  have hcard : ∀ card : BingoCard n m,
      (∑ σ : CallerOrder (callPool n m),
        (singlePlayerJointMeasure n m).real {(card, σ)} • g card σ) =
        (Fintype.card (BingoCard n m) : ℝ)⁻¹ *
          ∫ σ, g card σ ∂(callerMeasure (callPool n m)) := by
    intro card
    rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [singlePlayerJointMeasure_def, uniformOn_univ_real_singleton, callerMeasure_def,
      uniformOn_univ_real_singleton, Fintype.card_prod, Nat.cast_mul, mul_inv, smul_eq_mul,
      smul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun card _ ↦ hcard card, ← Finset.mul_sum]

/-- Law of total expectation decomposing `expectedRandomCardBingoCalls n m` as the uniform average
of `expectedBingoCalls card` over all valid `(n, m)`-Bingo cards. -/
theorem expectedRandomCardBingoCalls_eq_avg (n m : ℕ) :
    expectedRandomCardBingoCalls n m =
      (Fintype.card (BingoCard n m) : ℝ)⁻¹ * ∑ card : BingoCard n m, expectedBingoCalls card := by
  rw [expectedRandomCardBingoCalls_def,
    jointIntegral_eq_card_inv_mul_sum (fun c σ ↦ (bingoCalls c σ : ℝ))]
  rfl

/-! ### Part 2: Cumulative distribution function, probability mass function, and double sum -/

/-- Achieving Bingo on `card` within `k` draws is the union over `L ∈ cardWinningLines card` of the
single-line completion events `{σ | lineCompletionTime L σ ≤ k}`. -/
theorem setOf_bingoCalls_le_eq_iUnion {n m : ℕ} (card : BingoCard n m) (k : ℕ) :
    {σ : CallerOrder (callPool n m) | bingoCalls card σ ≤ k} =
      ⋃ L ∈ cardWinningLines card, {σ | lineCompletionTime L σ ≤ k} := by
  simp only [bingoCalls_def]
  exact setOf_patternHittingTime_le_eq_iUnion (cardWinningLines_nonempty card)
    (fun _ ↦ subset_callPool_of_mem_cardWinningLines card) k

/-- Probability of the Bingo event `{σ | bingoCalls card σ ≤ k}` written as the probability of the
union of line-completion events. -/
theorem bingoCalls_cdf_eq_iUnion {n m : ℕ} (card : BingoCard n m) (k : ℕ) :
    (callerMeasure (callPool n m)).real {σ | bingoCalls card σ ≤ k} =
      (callerMeasure (callPool n m)).real
        (⋃ L ∈ cardWinningLines card, {σ | lineCompletionTime L σ ≤ k}) := by
  rw [setOf_bingoCalls_le_eq_iUnion]

/-- Inclusion-exclusion expansion of the cumulative distribution function of `bingoCalls card`. -/
theorem bingoCalls_cdf_eq_inclusion_exclusion {n m : ℕ} (card : BingoCard n m) (k : ℕ) :
    (callerMeasure (callPool n m)).real {σ | bingoCalls card σ ≤ k} =
      ∑ X ∈ (cardWinningLines card).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#X + 1) *
          (callerMeasure (callPool n m)).real (⋂ L ∈ X, {σ | lineCompletionTime L σ ≤ k}) := by
  simp only [bingoCalls_def]
  exact patternCdf_eq_inclusion_exclusion (cardWinningLines_nonempty card)
    (fun _ ↦ subset_callPool_of_mem_cardWinningLines card) k

/-- Closed-form binomial cumulative distribution formula for `bingoCalls card` at draw step
`k ≤ m * n`, summed over nonempty subfamilies of `cardWinningLines card`. -/
theorem bingoCalls_cdf_eq_sum_choose {n m : ℕ} (card : BingoCard n m) {k : ℕ}
    (hk : k ≤ m * n) :
    (callerMeasure (callPool n m)).real {σ | bingoCalls card σ ≤ k} =
      ∑ X ∈ (cardWinningLines card).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#X + 1) *
          ((k.choose (patternUnionCard X) : ℝ) / (m * n).choose (patternUnionCard X)) := by
  have hk_pool : k ≤ #(callPool n m) := by rwa [card_callPool]
  simp only [bingoCalls_def]
  rw [patternCdf_eq_sum_choose (cardWinningLines_nonempty card)
    (fun _ ↦ subset_callPool_of_mem_cardWinningLines card) hk_pool, card_callPool]

/-- Complementary-binomial cumulative distribution formula for `bingoCalls card` at draw step
`k ≤ m * n` in terms of $\binom{mn - m(X)}{k - m(X)} / \binom{mn}{k}$ for `m(X) ≤ k`. -/
theorem bingoCalls_cdf_eq_sum_choose_sub {n m : ℕ} (card : BingoCard n m) {k : ℕ}
    (hk : k ≤ m * n) :
    (callerMeasure (callPool n m)).real {σ | bingoCalls card σ ≤ k} =
      ∑ X ∈ (cardWinningLines card).powerset.filter Finset.Nonempty,
        if patternUnionCard X ≤ k then
          (-1 : ℝ) ^ (#X + 1) *
            (((m * n - patternUnionCard X).choose (k - patternUnionCard X) : ℝ) /
              (m * n).choose k)
        else 0 := by
  rw [bingoCalls_cdf_eq_sum_choose card hk]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  split_ifs with hXk
  · have hXsub : X ⊆ cardWinningLines card :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
    have hrM : patternUnionCard X ≤ m * n := by
      rw [patternUnionCard_def, ← card_callPool n m]
      exact Finset.card_le_card
        (Finset.biUnion_subset.mpr fun L hL ↦
          subset_callPool_of_mem_cardWinningLines card (hXsub hL))
    rw [choose_sub_div_choose_eq hrM hXk hk]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hXk)]
    simp

/-- Grid-indexed binomial cumulative distribution formula for `bingoCalls card` at `k ≤ m * n`: the
CDF depends only on `(n, m, k)` and equals the alternating sum over `bingoGridLines n`. -/
theorem bingoCalls_cdf_eq_grid_sum_choose {n m : ℕ} (card : BingoCard n m) {k : ℕ}
    (hk : k ≤ m * n) :
    (callerMeasure (callPool n m)).real {σ | bingoCalls card σ ≤ k} =
      ∑ X ∈ (bingoGridLines n).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#X + 1) *
          ((k.choose (patternUnionCard X) : ℝ) / (m * n).choose (patternUnionCard X)) := by
  rw [bingoCalls_cdf_eq_sum_choose card hk, cardWinningLines_def]
  exact sum_powerset_nonempty_image_emb card.entryEmb (bingoGridLines n)
    (fun c r ↦ (-1 : ℝ) ^ (c + 1) * ((k.choose r : ℝ) / (m * n).choose r))

/-- Any two valid `(n, m)`-Bingo cards induce the exact same cumulative distribution function for
the number of draws until Bingo. -/
theorem bingoCalls_cdf_card_invariant {n m : ℕ} (card₁ card₂ : BingoCard n m) (k : ℕ) :
    (callerMeasure (callPool n m)).real {σ | bingoCalls card₁ σ ≤ k} =
      (callerMeasure (callPool n m)).real {σ | bingoCalls card₂ σ ≤ k} := by
  by_cases hk : k ≤ m * n
  · rw [bingoCalls_cdf_eq_grid_sum_choose card₁ hk, bingoCalls_cdf_eq_grid_sum_choose card₂ hk]
  · have huniv : ∀ c : BingoCard n m,
        {σ : CallerOrder (callPool n m) | bingoCalls c σ ≤ k} = Set.univ := by
      intro c
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_trans (bingoCalls_le_mul c σ) (by omega)
    rw [huniv card₁, huniv card₂]

/-- For `1 ≤ k`, the probability mass function of `bingoCalls card` at `k` equals the difference of
its cumulative distribution function at `k` and `k - 1`. -/
theorem bingoCalls_pmf_eq_cdf_sub {n m : ℕ} (card : BingoCard n m) {k : ℕ} (hk1 : 1 ≤ k) :
    (callerMeasure (callPool n m)).real {σ | bingoCalls card σ = k} =
      (callerMeasure (callPool n m)).real {σ | bingoCalls card σ ≤ k} -
        (callerMeasure (callPool n m)).real {σ | bingoCalls card σ ≤ k - 1} := by
  simp only [bingoCalls_def]
  exact patternPmf_eq_cdf_sub hk1

/-- Any two valid `(n, m)`-Bingo cards induce the exact same probability mass function for the
number of draws until Bingo. -/
theorem bingoCalls_pmf_card_invariant {n m : ℕ} (card₁ card₂ : BingoCard n m) (k : ℕ) :
    (callerMeasure (callPool n m)).real {σ | bingoCalls card₁ σ = k} =
      (callerMeasure (callPool n m)).real {σ | bingoCalls card₂ σ = k} := by
  rcases k with _ | k'
  · have h0 : ∀ c : BingoCard n m,
        {σ : CallerOrder (callPool n m) | bingoCalls c σ = 0} = {σ | bingoCalls c σ ≤ 0} := by
      intro c; ext σ; simp
    rw [h0 card₁, h0 card₂, bingoCalls_cdf_card_invariant card₁ card₂ 0]
  · rw [bingoCalls_pmf_eq_cdf_sub card₁ (Nat.succ_pos k'),
      bingoCalls_pmf_eq_cdf_sub card₂ (Nat.succ_pos k'),
      bingoCalls_cdf_card_invariant card₁ card₂ (k' + 1),
      bingoCalls_cdf_card_invariant card₁ card₂ (k' + 1 - 1)]

/-- Inclusion-exclusion PMF formula for `bingoCalls card` expressed via binomial differences
$\binom{k}{m(X)} - \binom{k-1}{m(X)}$ for `1 ≤ k ≤ m * n`. -/
theorem bingoCalls_pmf_eq_sum_choose_sub {n m : ℕ} (card : BingoCard n m) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ m * n) :
    (callerMeasure (callPool n m)).real {σ | bingoCalls card σ = k} =
      ∑ X ∈ (cardWinningLines card).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#X + 1) *
          (((k.choose (patternUnionCard X) : ℝ) - (k - 1).choose (patternUnionCard X)) /
            (m * n).choose (patternUnionCard X)) := by
  have hk_pool : k ≤ #(callPool n m) := by rwa [card_callPool]
  simp only [bingoCalls_def]
  rw [patternPmf_eq_sum_choose_sub (cardWinningLines_nonempty card)
    (fun _ ↦ subset_callPool_of_mem_cardWinningLines card) hk1 hk_pool, card_callPool]

/-- Inclusion-exclusion PMF formula for `bingoCalls card` using Pascal's identity
$\binom{k-1}{m(X)-1} / \binom{mn}{m(X)}$ when `2 ≤ n` and `1 ≤ k ≤ m * n`. -/
theorem bingoCalls_pmf_eq_sum_choose_pred {n m : ℕ} (hn : 2 ≤ n) (card : BingoCard n m) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ m * n) :
    (callerMeasure (callPool n m)).real {σ | bingoCalls card σ = k} =
      ∑ X ∈ (cardWinningLines card).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#X + 1) *
          (((k - 1).choose (patternUnionCard X - 1) : ℝ) /
            (m * n).choose (patternUnionCard X)) := by
  have hk_pool : k ≤ #(callPool n m) := by rwa [card_callPool]
  simp only [bingoCalls_def]
  rw [patternPmf_eq_sum_choose_pred (cardWinningLines_nonempty card)
    (fun _ ↦ subset_callPool_of_mem_cardWinningLines card)
    (fun _ ↦ nonempty_of_mem_cardWinningLines hn card) hk1 hk_pool, card_callPool]

/-- Inclusion-exclusion PMF formula for `bingoCalls card` written with numerator
$m(X) \binom{k}{m(X)}$ and denominator $k \binom{mn}{m(X)}$ for `1 ≤ k ≤ m * n`. -/
theorem bingoCalls_pmf_eq_sum_mul_choose {n m : ℕ} (card : BingoCard n m) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ m * n) :
    (callerMeasure (callPool n m)).real {σ | bingoCalls card σ = k} =
      ∑ X ∈ (cardWinningLines card).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#X + 1) *
          (((patternUnionCard X : ℝ) * k.choose (patternUnionCard X)) /
            ((k : ℝ) * (m * n).choose (patternUnionCard X))) := by
  have hk_pool : k ≤ #(callPool n m) := by rwa [card_callPool]
  simp only [bingoCalls_def]
  rw [patternPmf_eq_sum_mul_choose (cardWinningLines_nonempty card)
    (fun _ ↦ subset_callPool_of_mem_cardWinningLines card) hk1 hk_pool, card_callPool]

/-- Expected number of calls on `card` expressed as $\sum_{k=1}^{mn} k \, P(\mathbf{B} = k)$. -/
theorem expectedBingoCalls_eq_sum_pmf {n m : ℕ} (card : BingoCard n m) :
    expectedBingoCalls card =
      ∑ k ∈ Finset.Icc 1 (m * n),
        (k : ℝ) * (callerMeasure (callPool n m)).real {σ | bingoCalls card σ = k} := by
  rw [expectedBingoCalls_def]
  simp only [bingoCalls_def]
  rw [patternExpectedCalls_eq_sum_pmf (cardWinningLines_nonempty card)
    (fun _ ↦ subset_callPool_of_mem_cardWinningLines card), card_callPool]

/-- Expected number of calls on `card` expanded as a double sum over draw steps `k ∈ [1, m * n]`
and nonempty subfamilies `X ⊆ cardWinningLines card`. -/
theorem expectedBingoCalls_eq_double_sum {n m : ℕ} (card : BingoCard n m) :
    expectedBingoCalls card =
      ∑ k ∈ Finset.Icc 1 (m * n), ∑ X ∈ (cardWinningLines card).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#X + 1) *
          (((patternUnionCard X : ℝ) * k.choose (patternUnionCard X)) /
            (m * n).choose (patternUnionCard X)) := by
  rw [expectedBingoCalls_def]
  simp only [bingoCalls_def]
  rw [patternExpectedCalls_eq_double_sum (cardWinningLines_nonempty card)
    (fun _ ↦ subset_callPool_of_mem_cardWinningLines card), card_callPool]

/-! ### Part 3: Single-player expectation theorem and linearity in `m` -/

/-- Exact single-player expectation formula: for every valid `(n, m)`-Bingo card `card`, the
expected number of caller draws to achieve Bingo equals `((m * n : ℝ) + 1) * (1 - bingoSum n)`. -/
theorem expectedBingoCalls_eq {n m : ℕ} (card : BingoCard n m) :
    expectedBingoCalls card = ((m * n : ℝ) + 1) * (1 - bingoSum n) := by
  rw [expectedBingoCalls_def]
  simp only [bingoCalls_def]
  rw [patternExpectedCalls_eq (cardWinningLines_nonempty card)
    (fun _ ↦ subset_callPool_of_mem_cardWinningLines card),
    card_callPool, Nat.cast_mul, patternAlternatingSum_cardWinningLines]

/-- Unconditional single-player expectation formula: for `n ≤ m`, the expected number of draws to
achieve Bingo over a uniformly random `(n, m)`-Bingo card and uniformly random caller sequence
equals `((m * n : ℝ) + 1) * (1 - bingoSum n)`. -/
theorem expectedRandomCardBingoCalls_eq {n m : ℕ} (hm : n ≤ m) :
    expectedRandomCardBingoCalls n m = ((m * n : ℝ) + 1) * (1 - bingoSum n) := by
  have : Nonempty (BingoCard n m) := ⟨canonicalBingoCard hm⟩
  have hcard_ne : (Fintype.card (BingoCard n m) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [expectedRandomCardBingoCalls_eq_avg]
  have hsum : (∑ card : BingoCard n m, expectedBingoCalls card) =
      (Fintype.card (BingoCard n m) : ℝ) * (((m * n : ℝ) + 1) * (1 - bingoSum n)) := by
    rw [Finset.sum_congr rfl (fun card _ ↦ expectedBingoCalls_eq card), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [hsum, inv_mul_cancel_left₀ hcard_ne]

/-- Slope-intercept form showing that `expectedBingoCalls card` is an affine-linear function of the
column range `m` with slope `n * (1 - bingoSum n)` and intercept `1 - bingoSum n`. -/
theorem expectedBingoCalls_linear_in_m {n m : ℕ} (card : BingoCard n m) :
    expectedBingoCalls card =
      ((n : ℝ) * (1 - bingoSum n)) * (m : ℝ) + (1 - bingoSum n) := by
  rw [expectedBingoCalls_eq]
  ring

/-- Slope-intercept form showing that the unconditional expectation
`expectedRandomCardBingoCalls n m` (`n ≤ m`) is affine-linear in `m` with slope
`n * (1 - bingoSum n)` and intercept `1 - bingoSum n`. -/
theorem expectedRandomCardBingoCalls_linear_in_m {n m : ℕ} (hm : n ≤ m) :
    expectedRandomCardBingoCalls n m =
      ((n : ℝ) * (1 - bingoSum n)) * (m : ℝ) + (1 - bingoSum n) := by
  rw [expectedRandomCardBingoCalls_eq hm]
  ring

/-! ### Part 4: Probabilistic interpretation of `1 - bingoSum n` -/

/-- Inclusion-exclusion polynomial $P(p) = \sum_{\emptyset \neq X \subseteq \mathcal{L}}
(-1)^{|X|+1} p^{m(X)}$ representing the probability that at least one classical Bingo line on an
`n × n` grid is completely marked under independent square-marking probability `p`. -/
def bingoMarkedProb (n : ℕ) (p : ℝ) : ℝ :=
  markedAtLeastOnePoly (bingoGridLines n) p

/-- Definitional unfolding of `bingoMarkedProb`. -/
theorem bingoMarkedProb_def (n : ℕ) (p : ℝ) :
    bingoMarkedProb n p = markedAtLeastOnePoly (bingoGridLines n) p := by rfl

/-- Complementary polynomial $Q(p) = 1 - P(p)$ representing the probability that no classical Bingo
line on an `n × n` grid is completely marked under independent square-marking probability `p`. -/
def bingoNoLineProb (n : ℕ) (p : ℝ) : ℝ :=
  markedNonePoly (bingoGridLines n) p

/-- Definitional unfolding of `bingoNoLineProb`. -/
theorem bingoNoLineProb_def (n : ℕ) (p : ℝ) :
    bingoNoLineProb n p = markedNonePoly (bingoGridLines n) p := by rfl

/-- Complement relation $Q(p) = 1 - P(p)$ relating `bingoNoLineProb` and `bingoMarkedProb`. -/
theorem bingoNoLineProb_eq_one_sub (n : ℕ) (p : ℝ) :
    bingoNoLineProb n p = 1 - bingoMarkedProb n p := by
  rw [bingoNoLineProb_def, markedNonePoly_def, bingoMarkedProb_def]

private theorem subset_nonFreeSquares_of_mem_bingoGridLines {n : ℕ} {L : Finset (Fin n × Fin n)}
    (hL : L ∈ bingoGridLines n) :
    L ⊆ (Finset.univ : Finset (Fin n × Fin n)) \ freeSquares n := by
  rw [bingoGridLines_def] at hL
  rcases Finset.mem_image.mp hL with ⟨L₀, _, rfl⟩
  exact Finset.sdiff_subset_sdiff (Finset.subset_univ L₀) le_rfl

/-- Under independent Bernoulli(`p`) marking of the non-free squares
`(Finset.univ : Finset (Fin n × Fin n)) \ freeSquares n`, the probability that at least one
classical Bingo line is completely marked `true` equals `bingoMarkedProb n p`. -/
theorem bingoMarkedProb_eq_bernoulli (n : ℕ) (p : unitInterval) :
    bingoMarkedProb n (p : ℝ) =
      (bernoulliMarkingMeasure ((Finset.univ : Finset (Fin n × Fin n)) \ freeSquares n) p).real
        {ω | ∃ L ∈ bingoGridLines n, ∀ x, x.1 ∈ L → ω x = true} := by
  rw [bingoMarkedProb_def,
    ← bernoulliMarkingMeasure_atLeastOne_eq
      (fun _ ↦ subset_nonFreeSquares_of_mem_bingoGridLines) p]

/-- Under independent Bernoulli(`p`) marking of the non-free squares
`(Finset.univ : Finset (Fin n × Fin n)) \ freeSquares n`, the probability that no classical Bingo
line is completely marked `true` equals `bingoNoLineProb n p`. -/
theorem bingoNoLineProb_eq_bernoulli (n : ℕ) (p : unitInterval) :
    bingoNoLineProb n (p : ℝ) =
      (bernoulliMarkingMeasure ((Finset.univ : Finset (Fin n × Fin n)) \ freeSquares n) p).real
        {ω | ∀ L ∈ bingoGridLines n, ¬ ∀ x, x.1 ∈ L → ω x = true} := by
  rw [bingoNoLineProb_def,
    ← bernoulliMarkingMeasure_none_eq
      (fun _ ↦ subset_nonFreeSquares_of_mem_bingoGridLines) p]

/-- Integral representation $S_n = \int_0^1 P(p)\,dp$ of `bingoSum n`. -/
theorem bingoSum_eq_integral (n : ℕ) :
    bingoSum n = ∫ p in (0 : ℝ)..1, bingoMarkedProb n p := by
  simp only [bingoSum_def, bingoMarkedProb_def]
  exact patternAlternatingSum_eq_integral (bingoGridLines n)

/-- Integral representation $1 - S_n = \int_0^1 Q(p)\,dp$ of `1 - bingoSum n`. -/
theorem one_sub_bingoSum_eq_integral (n : ℕ) :
    1 - bingoSum n = ∫ p in (0 : ℝ)..1, bingoNoLineProb n p := by
  simp only [bingoSum_def, bingoNoLineProb_def]
  exact one_sub_patternAlternatingSum_eq_integral (bingoGridLines n)

/-- Uniform-expectation representation $1 - S_n = \mathbb{E}_{p \sim \mathrm{Unif}[0,1]}[Q(p)]$. -/
theorem one_sub_bingoSum_eq_uniformExpectation (n : ℕ) :
    1 - bingoSum n =
      ∫ p, bingoNoLineProb n p ∂(MeasureTheory.volume[|Set.Icc (0 : ℝ) 1]) := by
  simp only [bingoSum_def, bingoNoLineProb_def]
  exact one_sub_patternAlternatingSum_eq_uniformExpectation (bingoGridLines n)

/-- For `2 ≤ n` and every marking probability `p ∈ (0, 1)`, the no-Bingo-line probability
`bingoNoLineProb n p` lies strictly between `0` and `1`. -/
theorem bingoNoLineProb_pos_and_lt_one {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    0 < bingoNoLineProb n p ∧ bingoNoLineProb n p < 1 := by
  rw [bingoNoLineProb_def]
  exact markedNonePoly_pos_and_lt_one (bingoGridLines_nonempty n)
    (fun _ ↦ nonempty_of_mem_bingoGridLines hn) hp0 hp1

/-- For `2 ≤ n`, the scaling factor `1 - bingoSum n` lies strictly in `(0, 1)`. -/
theorem one_sub_bingoSum_pos_and_lt_one {n : ℕ} (hn : 2 ≤ n) :
    0 < 1 - bingoSum n ∧ 1 - bingoSum n < 1 := by
  rw [bingoSum_def]
  exact one_sub_patternAlternatingSum_pos_and_lt_one (bingoGridLines_nonempty n)
    (fun _ ↦ nonempty_of_mem_bingoGridLines hn)

/-- Product formula expressing `expectedBingoCalls card` as `(mn + 1)` times the `[0, 1]` uniform
expectation of `bingoNoLineProb n`. -/
theorem expectedBingoCalls_eq_mul_uniformExpectation {n m : ℕ} (card : BingoCard n m) :
    expectedBingoCalls card =
      ((m * n : ℝ) + 1) *
        ∫ p, bingoNoLineProb n p ∂(MeasureTheory.volume[|Set.Icc (0 : ℝ) 1]) := by
  rw [expectedBingoCalls_eq, one_sub_bingoSum_eq_uniformExpectation]

/-- Product formula expressing `expectedRandomCardBingoCalls n m` (`n ≤ m`) as `(mn + 1)` times
the `[0, 1]` uniform expectation of `bingoNoLineProb n`. -/
theorem expectedRandomCardBingoCalls_eq_mul_uniformExpectation {n m : ℕ} (hm : n ≤ m) :
    expectedRandomCardBingoCalls n m =
      ((m * n : ℝ) + 1) *
        ∫ p, bingoNoLineProb n p ∂(MeasureTheory.volume[|Set.Icc (0 : ℝ) 1]) := by
  rw [expectedRandomCardBingoCalls_eq hm, one_sub_bingoSum_eq_uniformExpectation]

/-! ### Part 5: Full-grid single-player variant -/

/-- Alternating pattern-union sum over the full-grid (no-free-space) winning line family
`fullGridLines n`. -/
noncomputable def fullBingoSum (n : ℕ) : ℝ :=
  patternAlternatingSum (fullGridLines n)

/-- Definitional unfolding of `fullBingoSum`. -/
theorem fullBingoSum_def (n : ℕ) :
    fullBingoSum n = patternAlternatingSum (fullGridLines n) := by rfl

/-- For every `(n, m)`-Bingo card `card`, the alternating pattern-union sum of
`cardFullWinningLines card` equals `fullBingoSum n`. -/
theorem patternAlternatingSum_cardFullWinningLines {n m : ℕ} (card : BingoCard n m) :
    patternAlternatingSum (cardFullWinningLines card) = fullBingoSum n := by
  rw [cardFullWinningLines_def, fullBingoSum_def, patternAlternatingSum_image_emb card.entryEmb]

/-- Number of caller draws required to complete at least one full `n`-square winning line on `card`
(with no free space) under caller sequence `σ`. -/
noncomputable def fullBingoCalls {n m : ℕ} (card : BingoCard n m)
    (σ : CallerOrder (callPool n m)) : ℕ :=
  patternHittingTime (cardFullWinningLines card) σ

/-- Definitional unfolding of `fullBingoCalls`. -/
theorem fullBingoCalls_def {n m : ℕ} (card : BingoCard n m)
    (σ : CallerOrder (callPool n m)) :
    fullBingoCalls card σ = patternHittingTime (cardFullWinningLines card) σ := by rfl

/-- Expected number of caller draws required to complete a full `n`-square line on a fixed card
`card` (no-free-space variant). -/
noncomputable def expectedFullBingoCalls {n m : ℕ} (card : BingoCard n m) : ℝ :=
  ∫ σ, (fullBingoCalls card σ : ℝ) ∂(callerMeasure (callPool n m))

/-- Definitional unfolding of `expectedFullBingoCalls`. -/
theorem expectedFullBingoCalls_def {n m : ℕ} (card : BingoCard n m) :
    expectedFullBingoCalls card =
      ∫ σ, (fullBingoCalls card σ : ℝ) ∂(callerMeasure (callPool n m)) := by rfl

/-- Exact single-player expectation formula for the full-grid (no-free-space) `(n, m)`-Bingo
variant on a fixed card `card`. -/
theorem expectedFullBingoCalls_eq {n m : ℕ} (card : BingoCard n m) :
    expectedFullBingoCalls card = ((m * n : ℝ) + 1) * (1 - fullBingoSum n) := by
  rw [expectedFullBingoCalls_def]
  simp only [fullBingoCalls_def]
  rw [patternExpectedCalls_eq (cardFullWinningLines_nonempty card)
    (fun _ ↦ subset_callPool_of_mem_cardFullWinningLines card),
    card_callPool, Nat.cast_mul, patternAlternatingSum_cardFullWinningLines]

/-- Affine-linear slope-intercept form in `m` for `expectedFullBingoCalls card`. -/
theorem expectedFullBingoCalls_linear_in_m {n m : ℕ} (card : BingoCard n m) :
    expectedFullBingoCalls card =
      ((n : ℝ) * (1 - fullBingoSum n)) * (m : ℝ) + (1 - fullBingoSum n) := by
  rw [expectedFullBingoCalls_eq]
  ring

/-- For every `1 ≤ n`, the full-grid scaling factor `1 - fullBingoSum n` lies strictly in
`(0, 1)`. -/
theorem one_sub_fullBingoSum_pos_and_lt_one {n : ℕ} (hn : 1 ≤ n) :
    0 < 1 - fullBingoSum n ∧ 1 - fullBingoSum n < 1 := by
  rw [fullBingoSum_def]
  exact one_sub_patternAlternatingSum_pos_and_lt_one (fullGridLines_nonempty n)
    (fun _ ↦ nonempty_of_mem_fullGridLines hn)

/-! ### Part 6: Exact rational benchmarks (`n = 1`, `n = 3`) and `(5, 15)` bounds -/

private theorem fullGridLines_one :
    fullGridLines 1 = {{(0, 0)}} := by
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have hr0 : gridRow 1 0 = {(0, 0)} := by rw [gridRow_def]; decide
  have hc0 : gridCol 1 0 = {(0, 0)} := by rw [gridCol_def]; decide
  have hmd : gridMainDiag 1 = {(0, 0)} := by rw [gridMainDiag_def]; decide
  have had : gridAntiDiag 1 = {(0, 0)} := by rw [gridAntiDiag_def]; decide
  rw [fullGridLines_def, huniv]
  simp only [Finset.image_singleton, hr0, hc0, hmd, had]
  decide

private theorem bingoGridLines_one :
    bingoGridLines 1 = {∅} := by
  have hfree : freeSquares 1 = {(0, 0)} := by rw [freeSquares_def]; decide
  rw [bingoGridLines_def, fullGridLines_one, hfree]
  decide

/-- On a `1 × 1` card with a center free space, every winning line is already empty after removing
the center square, so `bingoSum 1 = 1`. -/
theorem bingoSum_one : bingoSum 1 = 1 := by
  rw [bingoSum_def, bingoGridLines_one, patternAlternatingSum_def]
  have hpow :
      (({∅} : Finset (Finset (Fin 1 × Fin 1))).powerset.filter Finset.Nonempty) = {{∅}} := by
    decide
  have hunion : patternUnionCard ({∅} : Finset (Finset (Fin 1 × Fin 1))) = 0 := by
    rw [patternUnionCard_def]
    decide
  rw [hpow, Finset.sum_singleton, Finset.card_singleton, hunion]
  norm_num

/-- On a `1 × 1` card without a free space, `fullBingoSum 1 = 1 / 2`. -/
theorem fullBingoSum_one : fullBingoSum 1 = 1 / 2 := by
  rw [fullBingoSum_def, fullGridLines_one, patternAlternatingSum_def]
  have hpow :
      (({{(0, 0)}} : Finset (Finset (Fin 1 × Fin 1))).powerset.filter Finset.Nonempty) =
        {{{(0, 0)}}} := by
    decide
  have hunion : patternUnionCard ({{(0, 0)}} : Finset (Finset (Fin 1 × Fin 1))) = 1 := by
    rw [patternUnionCard_def]
    decide
  rw [hpow, Finset.sum_singleton, Finset.card_singleton, hunion]
  norm_num

private theorem int_div_2520_cast : ∀ {r : ℕ}, r ≤ 9 →
    (((2520 : ℤ) / ((r : ℤ) + 1) : ℤ) : ℝ) = 2520 * (1 / ((r : ℝ) + 1))
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => by norm_num
  | _ + 10, hr => absurd hr (by omega)

/-- Scaled integer recursion computing $2520 \cdot \mathrm{patternAlternatingSum}$ over a
duplicate-free list of subsets of `Fin 3 × Fin 3` (`2520 = lcm(1, ..., 10)`). -/
private def altScaledRec :
    List (Finset (Fin 3 × Fin 3)) → ℕ → Finset (Fin 3 × Fin 3) → ℤ
  | [], 0, _ => 0
  | [], c + 1, acc => (-1 : ℤ) ^ (c + 2) * ((2520 : ℤ) / ((#acc : ℤ) + 1))
  | L :: rest, c, acc =>
      altScaledRec rest c acc + altScaledRec rest (c + 1) (acc ∪ L)

private theorem altScaledRec_eq (ls : List (Finset (Fin 3 × Fin 3))) (hls : ls.Nodup)
    (c : ℕ) (acc : Finset (Fin 3 × Fin 3)) :
    (altScaledRec ls c acc : ℝ) =
      ∑ X ∈ ls.toFinset.powerset,
        if c + #X = 0 then (0 : ℝ)
        else 2520 * ((-1 : ℝ) ^ (c + #X + 1) * (1 / ((#(acc ∪ X.biUnion id) : ℝ) + 1))) := by
  induction ls generalizing c acc with
  | nil =>
    rw [List.toFinset_nil, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      add_zero, Finset.biUnion_empty, Finset.union_empty]
    cases c with
    | zero => simp [altScaledRec]
    | succ c' =>
      have hne : c' + 1 ≠ 0 := by omega
      have hcard : #acc ≤ 9 := by
        have hle := Finset.card_le_univ acc
        rw [Fintype.card_prod, Fintype.card_fin] at hle
        omega
      simp only [altScaledRec, hne, ↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, int_div_2520_cast hcard]
      ring
  | cons L rest ih =>
    rcases List.nodup_cons.mp hls with ⟨hLnot, hrest⟩
    have hLfin : L ∉ rest.toFinset := by simpa using hLnot
    have hdisj : Disjoint rest.toFinset.powerset (rest.toFinset.powerset.image (insert L)) := by
      refine Finset.disjoint_left.mpr fun Y hY₁ hY₂ ↦ ?_
      rcases Finset.mem_image.mp hY₂ with ⟨X, _, rfl⟩
      exact hLfin (Finset.mem_powerset.mp hY₁ (Finset.mem_insert_self L X))
    have hinj :
        Set.InjOn (insert L)
          (rest.toFinset.powerset : Set (Finset (Finset (Fin 3 × Fin 3)))) := by
      intro X₁ hX₁ X₂ hX₂ heq
      have h₁ : L ∉ X₁ := fun h ↦ hLfin (Finset.mem_powerset.mp hX₁ h)
      have h₂ : L ∉ X₂ := fun h ↦ hLfin (Finset.mem_powerset.mp hX₂ h)
      have herase := congrArg (fun S ↦ S.erase L) heq
      simpa [Finset.erase_insert h₁, Finset.erase_insert h₂] using herase
    rw [List.toFinset_cons, Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hsecond :
        (∑ X ∈ rest.toFinset.powerset,
          if c + #(insert L X) = 0 then (0 : ℝ)
          else 2520 *
            ((-1 : ℝ) ^ (c + #(insert L X) + 1) *
              (1 / ((#(acc ∪ (insert L X).biUnion id) : ℝ) + 1)))) =
        altScaledRec rest (c + 1) (acc ∪ L) := by
      rw [ih hrest (c + 1) (acc ∪ L)]
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      have hLX : L ∉ X := fun h ↦ hLfin (Finset.mem_powerset.mp hX h)
      have hcard : c + #(insert L X) = c + 1 + #X := by
        rw [Finset.card_insert_of_notMem hLX]
        omega
      have hunion : acc ∪ (insert L X).biUnion id = (acc ∪ L) ∪ X.biUnion id := by
        rw [Finset.biUnion_insert, id_eq, Finset.union_assoc]
      rw [hcard, hunion]
    rw [altScaledRec, Int.cast_add, ih hrest c acc, hsecond]

private theorem patternAlternatingSum_eq_altScaledRec (ls : List (Finset (Fin 3 × Fin 3)))
    (hls : ls.Nodup) :
    patternAlternatingSum ls.toFinset = (altScaledRec ls 0 ∅ : ℝ) / 2520 := by
  have heq := altScaledRec_eq ls hls 0 ∅
  simp only [zero_add, Finset.empty_union] at heq
  have hsum :
      (∑ X ∈ ls.toFinset.powerset,
        if #X = 0 then (0 : ℝ)
        else 2520 * ((-1 : ℝ) ^ (#X + 1) * (1 / ((#(X.biUnion id) : ℝ) + 1)))) =
      2520 * patternAlternatingSum ls.toFinset := by
    rw [patternAlternatingSum_def, Finset.mul_sum]
    have hfilt :
        (∑ X ∈ ls.toFinset.powerset.filter Finset.Nonempty,
          2520 * ((-1 : ℝ) ^ (#X + 1) * (1 / ((patternUnionCard X : ℝ) + 1)))) =
        ∑ X ∈ ls.toFinset.powerset,
          if X.Nonempty then
            2520 * ((-1 : ℝ) ^ (#X + 1) * (1 / ((patternUnionCard X : ℝ) + 1)))
          else 0 := Finset.sum_filter _ _
    rw [hfilt]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [patternUnionCard_def]
    by_cases hX : X.Nonempty
    · have hc : #X ≠ 0 := Finset.card_ne_zero.mpr hX
      simp [hX, hc]
    · have hc : #X = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hX)
      simp [hX, hc]
  linarith

private def bingoTail6 : List (Finset (Fin 3 × Fin 3)) :=
  [ {(2, 0), (2, 1), (2, 2)},
    {(0, 0), (1, 0), (2, 0)},
    {(0, 1), (2, 1)},
    {(0, 2), (1, 2), (2, 2)},
    {(0, 0), (2, 2)},
    {(0, 2), (2, 0)} ]

private def bingoLineList3 : List (Finset (Fin 3 × Fin 3)) :=
  {(0, 0), (0, 1), (0, 2)} :: {(1, 0), (1, 2)} :: bingoTail6

private def fullTail6 : List (Finset (Fin 3 × Fin 3)) :=
  [ {(2, 0), (2, 1), (2, 2)},
    {(0, 0), (1, 0), (2, 0)},
    {(0, 1), (1, 1), (2, 1)},
    {(0, 2), (1, 2), (2, 2)},
    {(0, 0), (1, 1), (2, 2)},
    {(0, 2), (1, 1), (2, 0)} ]

private def fullLineList3 : List (Finset (Fin 3 × Fin 3)) :=
  {(0, 0), (0, 1), (0, 2)} :: {(1, 0), (1, 1), (1, 2)} :: fullTail6

private theorem fullGridLines_three_eq_toFinset :
    fullGridLines 3 = fullLineList3.toFinset := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hr0 : gridRow 3 0 = {(0, 0), (0, 1), (0, 2)} := by rw [gridRow_def]; decide
  have hr1 : gridRow 3 1 = {(1, 0), (1, 1), (1, 2)} := by rw [gridRow_def]; decide
  have hr2 : gridRow 3 2 = {(2, 0), (2, 1), (2, 2)} := by rw [gridRow_def]; decide
  have hc0 : gridCol 3 0 = {(0, 0), (1, 0), (2, 0)} := by rw [gridCol_def]; decide
  have hc1 : gridCol 3 1 = {(0, 1), (1, 1), (2, 1)} := by rw [gridCol_def]; decide
  have hc2 : gridCol 3 2 = {(0, 2), (1, 2), (2, 2)} := by rw [gridCol_def]; decide
  have hmd : gridMainDiag 3 = {(0, 0), (1, 1), (2, 2)} := by rw [gridMainDiag_def]; decide
  have had : gridAntiDiag 3 = {(0, 2), (1, 1), (2, 0)} := by rw [gridAntiDiag_def]; decide
  rw [fullGridLines_def, huniv]
  simp only [Finset.image_insert, Finset.image_singleton, hr0, hr1, hr2, hc0, hc1, hc2, hmd, had]
  decide

private theorem bingoGridLines_three_eq_toFinset :
    bingoGridLines 3 = bingoLineList3.toFinset := by
  have hfree : freeSquares 3 = {(1, 1)} := by rw [freeSquares_def]; decide
  rw [bingoGridLines_def, fullGridLines_three_eq_toFinset, hfree]
  decide

/-- Exact value $S_3 = 43 / 70$ for classical `3 × 3` Bingo with a center free space. -/
theorem bingoSum_three : bingoSum 3 = 43 / 70 := by
  have hnodup : bingoLineList3.Nodup := by decide
  have hb00 : altScaledRec bingoTail6 0 ∅ = 1440 := by decide
  have hb10 : altScaledRec bingoTail6 1 {(1, 0), (1, 2)} = 95 := by decide
  have hb01 : altScaledRec bingoTail6 1 {(0, 0), (0, 1), (0, 2)} = 18 := by decide
  have hb11 :
      altScaledRec bingoTail6 2 ({(0, 0), (0, 1), (0, 2)} ∪ {(1, 0), (1, 2)}) = -5 := by decide
  have htot : altScaledRec bingoLineList3 0 ∅ = 1548 := by
    change (altScaledRec bingoTail6 0 ∅ + altScaledRec bingoTail6 1 (∅ ∪ {(1, 0), (1, 2)})) +
      (altScaledRec bingoTail6 1 (∅ ∪ {(0, 0), (0, 1), (0, 2)}) +
        altScaledRec bingoTail6 2 ((∅ ∪ {(0, 0), (0, 1), (0, 2)}) ∪ {(1, 0), (1, 2)})) = 1548
    simp only [Finset.empty_union, hb00, hb10, hb01, hb11]
    norm_num
  rw [bingoSum_def, bingoGridLines_three_eq_toFinset,
    patternAlternatingSum_eq_altScaledRec bingoLineList3 hnodup, htot]
  norm_num

/-- Exact value $1 - S_3 = 27 / 70$ for classical `3 × 3` Bingo with a center free space. -/
theorem one_sub_bingoSum_three : 1 - bingoSum 3 = 27 / 70 := by
  rw [bingoSum_three]
  norm_num

/-- Exact value $659 / 1260$ of `fullBingoSum 3` for full-grid `3 × 3` Bingo without a free
space. -/
theorem fullBingoSum_three : fullBingoSum 3 = 659 / 1260 := by
  have hnodup : fullLineList3.Nodup := by decide
  have hf00 : altScaledRec fullTail6 0 ∅ = 1230 := by decide
  have hf10 : altScaledRec fullTail6 1 {(1, 0), (1, 1), (1, 2)} = 44 := by decide
  have hf01 : altScaledRec fullTail6 1 {(0, 0), (0, 1), (0, 2)} = 47 := by decide
  have hf11 :
      altScaledRec fullTail6 2 ({(0, 0), (0, 1), (0, 2)} ∪ {(1, 0), (1, 1), (1, 2)}) = -3 := by
    decide
  have htot : altScaledRec fullLineList3 0 ∅ = 1318 := by
    change (altScaledRec fullTail6 0 ∅ +
      altScaledRec fullTail6 1 (∅ ∪ {(1, 0), (1, 1), (1, 2)})) +
      (altScaledRec fullTail6 1 (∅ ∪ {(0, 0), (0, 1), (0, 2)}) +
        altScaledRec fullTail6 2
          ((∅ ∪ {(0, 0), (0, 1), (0, 2)}) ∪ {(1, 0), (1, 1), (1, 2)})) = 1318
    simp only [Finset.empty_union, hf00, hf10, hf01, hf11]
    norm_num
  rw [fullBingoSum_def, fullGridLines_three_eq_toFinset,
    patternAlternatingSum_eq_altScaledRec fullLineList3 hnodup, htot]
  norm_num

/-- Exact complementary factor `1 - fullBingoSum 3 = 601 / 1260` for full-grid `3 × 3` Bingo. -/
theorem one_sub_fullBingoSum_three : 1 - fullBingoSum 3 = 601 / 1260 := by
  rw [fullBingoSum_three]
  norm_num

/-- Exact expected game duration `216 / 35` for a `(3, 5)`-Bingo card with center free space. -/
theorem expectedBingoCalls_three_five (card : BingoCard 3 5) :
    expectedBingoCalls card = 216 / 35 := by
  rw [expectedBingoCalls_eq, one_sub_bingoSum_three]
  norm_num

/-- Exact expected game duration `2404 / 315` for a `(3, 5)`-Bingo card without a free space. -/
theorem expectedFullBingoCalls_three_five (card : BingoCard 3 5) :
    expectedFullBingoCalls card = 2404 / 315 := by
  rw [expectedFullBingoCalls_eq, one_sub_fullBingoSum_three]
  norm_num

/-- `bingoSum` takes distinct values at `n = 1` and `n = 3`, showing that `1 - bingoSum n`
depends non-constantly on the grid dimension `n`. -/
theorem bingoSum_one_ne_bingoSum_three : bingoSum 1 ≠ bingoSum 3 := by
  rw [bingoSum_one, bingoSum_three]
  norm_num

private theorem sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    (∑ b ∈ s.image f, g b) ≤ ∑ a ∈ s, g (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hg (f a)]
    · rw [Finset.sum_insert hmem]
      linarith

private theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (g : α → ℝ)
    (hg : ∀ a, 0 ≤ g a) :
    (∑ a ∈ s ∪ t, g a) ≤ (∑ a ∈ s, g a) + ∑ a ∈ t, g a := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := g)
  have hnn : 0 ≤ ∑ a ∈ s ∩ t, g a := Finset.sum_nonneg fun a _ ↦ hg a
  linarith

private theorem sum_bingoGridLines_five_pow_card_le {p : ℝ} (hp : 0 ≤ p) :
    (∑ L ∈ bingoGridLines 5, p ^ #L) ≤ 4 * p ^ 4 + 8 * p ^ 5 := by
  have hnn : ∀ L : Finset (Fin 5 × Fin 5), 0 ≤ p ^ #L := fun L ↦ pow_nonneg hp _
  have himg : (∑ L ∈ bingoGridLines 5, p ^ #L) ≤
      ∑ L ∈ fullGridLines 5, p ^ #(L \ freeSquares 5) := by
    rw [bingoGridLines_def]
    exact sum_image_le_of_nonneg (fullGridLines 5) (fun L ↦ L \ freeSquares 5) (fun L ↦ p ^ #L) hnn
  have hfull : (∑ L ∈ fullGridLines 5, p ^ #(L \ freeSquares 5)) ≤
      (∑ i : Fin 5, p ^ #(gridRow 5 i \ freeSquares 5)) +
        (∑ j : Fin 5, p ^ #(gridCol 5 j \ freeSquares 5)) +
        (p ^ #(gridMainDiag 5 \ freeSquares 5) + p ^ #(gridAntiDiag 5 \ freeSquares 5)) := by
    rw [fullGridLines_def]
    have h1 := sum_union_le_of_nonneg
      (Finset.univ.image (gridRow 5) ∪ Finset.univ.image (gridCol 5))
      ({gridMainDiag 5, gridAntiDiag 5}) (fun L ↦ p ^ #(L \ freeSquares 5))
      (fun _ ↦ pow_nonneg hp _)
    have h2 := sum_union_le_of_nonneg
      (Finset.univ.image (gridRow 5)) (Finset.univ.image (gridCol 5))
      (fun L ↦ p ^ #(L \ freeSquares 5)) (fun _ ↦ pow_nonneg hp _)
    have hr := sum_image_le_of_nonneg (Finset.univ : Finset (Fin 5)) (gridRow 5)
      (fun L ↦ p ^ #(L \ freeSquares 5)) (fun _ ↦ pow_nonneg hp _)
    have hc := sum_image_le_of_nonneg (Finset.univ : Finset (Fin 5)) (gridCol 5)
      (fun L ↦ p ^ #(L \ freeSquares 5)) (fun _ ↦ pow_nonneg hp _)
    have hd := sum_union_le_of_nonneg
      ({gridMainDiag 5} : Finset (Finset (Fin 5 × Fin 5))) ({gridAntiDiag 5})
      (fun L ↦ p ^ #(L \ freeSquares 5)) (fun _ ↦ pow_nonneg hp _)
    rw [Finset.singleton_union] at hd
    simp only [Finset.sum_singleton] at hd
    linarith
  have hr_sum : (∑ i : Fin 5, p ^ #(gridRow 5 i \ freeSquares 5)) = 4 * p ^ 5 + p ^ 4 := by
    have h0 : #(gridRow 5 0 \ freeSquares 5) = 5 := by rw [gridRow_def, freeSquares_def]; decide
    have h1 : #(gridRow 5 1 \ freeSquares 5) = 5 := by rw [gridRow_def, freeSquares_def]; decide
    have h2 : #(gridRow 5 2 \ freeSquares 5) = 4 := by rw [gridRow_def, freeSquares_def]; decide
    have h3 : #(gridRow 5 3 \ freeSquares 5) = 5 := by rw [gridRow_def, freeSquares_def]; decide
    have h4 : #(gridRow 5 4 \ freeSquares 5) = 5 := by rw [gridRow_def, freeSquares_def]; decide
    rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
    ring
  have hc_sum : (∑ j : Fin 5, p ^ #(gridCol 5 j \ freeSquares 5)) = 4 * p ^ 5 + p ^ 4 := by
    have h0 : #(gridCol 5 0 \ freeSquares 5) = 5 := by rw [gridCol_def, freeSquares_def]; decide
    have h1 : #(gridCol 5 1 \ freeSquares 5) = 5 := by rw [gridCol_def, freeSquares_def]; decide
    have h2 : #(gridCol 5 2 \ freeSquares 5) = 4 := by rw [gridCol_def, freeSquares_def]; decide
    have h3 : #(gridCol 5 3 \ freeSquares 5) = 5 := by rw [gridCol_def, freeSquares_def]; decide
    have h4 : #(gridCol 5 4 \ freeSquares 5) = 5 := by rw [gridCol_def, freeSquares_def]; decide
    rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
    ring
  have hmd : #(gridMainDiag 5 \ freeSquares 5) = 4 := by
    rw [gridMainDiag_def, freeSquares_def]; decide
  have had : #(gridAntiDiag 5 \ freeSquares 5) = 4 := by
    rw [gridAntiDiag_def, freeSquares_def]; decide
  rw [hr_sum, hc_sum, hmd, had] at hfull
  linarith

private theorem bingoNoLineProb_five_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - (4 * p ^ 4 + 8 * p ^ 5) ≤ bingoNoLineProb 5 p := by
  let q : unitInterval := ⟨p, hp0, hp1⟩
  let ground5 := (Finset.univ : Finset (Fin 5 × Fin 5)) \ freeSquares 5
  have hsub : ∀ L ∈ bingoGridLines 5, L ⊆ ground5 := fun L hL ↦ by
    rw [bingoGridLines_def] at hL
    rcases Finset.mem_image.mp hL with ⟨L₀, _, rfl⟩
    exact Finset.sdiff_subset_sdiff (Finset.subset_univ L₀) le_rfl
  have hunion : {ω : ground5 → Bool | ∃ L ∈ bingoGridLines 5, ∀ x, x.1 ∈ L → ω x = true} =
      ⋃ L ∈ bingoGridLines 5, {ω : ground5 → Bool | ∀ x, x.1 ∈ L → ω x = true} := by
    ext ω; simp
  have hle_sum : (bernoulliMarkingMeasure ground5 q).real
      {ω : ground5 → Bool | ∃ L ∈ bingoGridLines 5, ∀ x, x.1 ∈ L → ω x = true} ≤
      ∑ L ∈ bingoGridLines 5,
        (bernoulliMarkingMeasure ground5 q).real
          {ω : ground5 → Bool | ∀ x, x.1 ∈ L → ω x = true} := by
    rw [hunion]
    exact MeasureTheory.measureReal_biUnion_finset_le _ _
  have hsingle : ∀ L ∈ bingoGridLines 5,
      (bernoulliMarkingMeasure ground5 q).real {ω : ground5 → Bool | ∀ x, x.1 ∈ L → ω x = true} =
        p ^ #L := by
    intro L hL
    have hev : {ω : ground5 → Bool | ∀ x, x.1 ∈ L → ω x = true} =
        {ω : ground5 → Bool | ∃ L' ∈ ({L} : Finset _), ∀ x, x.1 ∈ L' → ω x = true} := by
      ext ω; simp
    have hsub1 : ∀ L' ∈ ({L} : Finset _), L' ⊆ ground5 := by
      intro L' hL'
      rw [Finset.mem_singleton.mp hL']
      exact hsub L hL
    rw [hev, bernoulliMarkingMeasure_atLeastOne_eq hsub1 q, markedAtLeastOnePoly_def]
    have hpow :
        (({L} : Finset (Finset (Fin 5 × Fin 5))).powerset.filter Finset.Nonempty) = {{L}} := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hne⟩
        · exact absurd rfl hne.ne_empty
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, Finset.singleton_nonempty L⟩
    rw [hpow, Finset.sum_singleton, Finset.card_singleton, patternUnionCard_def]
    simp [q]
  have hprob : bingoMarkedProb 5 p ≤ 4 * p ^ 4 + 8 * p ^ 5 := by
    have hbm : bingoMarkedProb 5 (q : ℝ) = (bernoulliMarkingMeasure ground5 q).real
        {ω : ground5 → Bool | ∃ L ∈ bingoGridLines 5, ∀ x, x.1 ∈ L → ω x = true} :=
      bingoMarkedProb_eq_bernoulli 5 q
    change bingoMarkedProb 5 (q : ℝ) ≤ 4 * p ^ 4 + 8 * p ^ 5
    rw [hbm]
    refine hle_sum.trans ?_
    rw [Finset.sum_congr rfl hsingle]
    exact sum_bingoGridLines_five_pow_card_le hp0
  rw [bingoNoLineProb_eq_one_sub]
  linarith

/-- Analytical lower bound `216 / 455 < 1 - bingoSum 5` obtained by integrating the
union-bound lower estimate for `bingoNoLineProb 5` on `[0, 3/5]`. -/
theorem one_sub_bingoSum_five_gt : (216 : ℝ) / 455 < 1 - bingoSum 5 := by
  rw [one_sub_bingoSum_eq_integral]
  have hcont_no : Continuous (bingoNoLineProb 5) := by
    have heq : bingoNoLineProb 5 = fun p ↦ markedNonePoly (bingoGridLines 5) p := by
      funext p; exact bingoNoLineProb_def 5 p
    rw [heq]
    simp only [markedNonePoly_def, markedAtLeastOnePoly_def]
    fun_prop
  have hcont_lb : Continuous (fun p : ℝ ↦ 1 - (4 * p ^ 4 + 8 * p ^ 5)) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont_no.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (3 / 5))
    (hcont_no.intervalIntegrable (μ := MeasureTheory.volume) (3 / 5 : ℝ) 1)
  have hint_mono : ∫ p in (0 : ℝ)..(3 / 5), (1 - (4 * p ^ 4 + 8 * p ^ 5)) ≤
      ∫ p in (0 : ℝ)..(3 / 5), bingoNoLineProb 5 p :=
    intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num)
      (hcont_lb.intervalIntegrable 0 (3 / 5))
      (hcont_no.intervalIntegrable 0 (3 / 5))
      fun p hp ↦ bingoNoLineProb_five_ge hp.1 (hp.2.trans (by norm_num))
  have hint_nonneg : 0 ≤ ∫ p in (3 / 5 : ℝ)..1, bingoNoLineProb 5 p :=
    intervalIntegral.integral_nonneg (by norm_num) fun p hp ↦ by
      rw [bingoNoLineProb_def]
      exact (markedNonePoly_nonneg_and_le_one (bingoGridLines 5)
        ((by norm_num : (0 : ℝ) ≤ 3 / 5).trans hp.1) hp.2).1
  have hint_lb : ∫ p in (0 : ℝ)..(3 / 5), (1 - (4 * p ^ 4 + 8 * p ^ 5)) = 7431 / 15625 := by
    have hs1 : ∫ p in (0 : ℝ)..(3 / 5), (1 - (4 * p ^ 4 + 8 * p ^ 5)) =
        (∫ _ in (0 : ℝ)..(3 / 5), (1 : ℝ)) -
          ((4 : ℝ) * (∫ p in (0 : ℝ)..(3 / 5), p ^ 4) +
            (8 : ℝ) * (∫ p in (0 : ℝ)..(3 / 5), p ^ 5)) := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hs1, intervalIntegral.integral_const, integral_pow, integral_pow]
    norm_num
  linarith

/-- Monotonicity step from Table 1: `1 - bingoSum 3 < 1 - bingoSum 5`. -/
theorem one_sub_bingoSum_three_lt_five : 1 - bingoSum 3 < 1 - bingoSum 5 := by
  have h3 := one_sub_bingoSum_three
  have h5 := one_sub_bingoSum_five_gt
  linarith

/-- For fixed `m ≥ 5`, the expected single-player Bingo duration
`n ↦ expectedRandomCardBingoCalls n m` is not an affine-linear function of `n` across valid odd
grid sizes `1 ≤ n ≤ m`. -/
theorem not_affine_in_n_expectedRandomCardBingoCalls {m : ℕ} (hm : 5 ≤ m) :
    ¬ ∃ a b : ℝ, ∀ n, 1 ≤ n → Odd n → n ≤ m →
      expectedRandomCardBingoCalls n m = a * (n : ℝ) + b := by
  rintro ⟨a, b, h⟩
  have h1 := h 1 le_rfl ⟨0, rfl⟩ (by omega)
  have h3 := h 3 (by omega) ⟨1, rfl⟩ (by omega)
  have h5 := h 5 (by omega) ⟨2, rfl⟩ hm
  rw [expectedRandomCardBingoCalls_eq (by omega), bingoSum_one] at h1
  rw [expectedRandomCardBingoCalls_eq (by omega), one_sub_bingoSum_three] at h3
  rw [expectedRandomCardBingoCalls_eq hm] at h5
  have h5_gt := one_sub_bingoSum_five_gt
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : (0 : ℝ) < 5 * (m : ℝ) + 1 := by linarith
  have hmul : (5 * (m : ℝ) + 1) * (216 / 455 : ℝ) <
      (5 * (m : ℝ) + 1) * (1 - bingoSum 5) :=
    mul_lt_mul_of_pos_left h5_gt hpos
  push_cast at h1 h3 h5
  linarith

/-- Non-vacuous positive finite bounds for the classical `(5, 15)`-Bingo game instantiated on the
explicit `5 × 5` card `canonicalBingoCard`: the expected number of draws lies strictly in
`(0, 76)`. -/
theorem expectedBingoCalls_standardCard_pos_and_lt :
    0 < expectedBingoCalls (canonicalBingoCard (by decide : 5 ≤ 15)) ∧
      expectedBingoCalls (canonicalBingoCard (by decide : 5 ≤ 15)) < 76 := by
  obtain ⟨hpos, hlt⟩ := one_sub_bingoSum_pos_and_lt_one (by decide : 2 ≤ 5)
  rw [expectedBingoCalls_eq]
  push_cast
  constructor <;> linarith

end Papers.arxiv_2511_20932

end
