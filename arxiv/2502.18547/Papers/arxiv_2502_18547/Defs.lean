module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Chun Chang, Isao Echizen,
   "Steganography Beyond Space-Time with Chain of Multimodal AI", arXiv:2502.18547,
   https://arxiv.org/abs/2502.18547, DOI: https://doi.org/10.1038/s41598-025-97238-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Multimodal Linguistic Steganography (`arXiv:2502.18547`)

Core mathematical definitions faithfully encoding the Preliminaries and Methodology equations
(Eqs. (1)–(15)) of Ching-Chun Chang and Isao Echizen, *"Steganography Beyond Space-Time with
Chain of Multimodal AI"* (`arXiv:2502.18547`, DOI `10.1038/s41598-025-97238-2`), built on
canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2502_18547.symbolCapacity`: bits per message symbol `log₂ |S|`
  (`main.tex:118`).
- `Papers.arxiv_2502_18547.keywordRatio`: keyword selection ratio `δ = |W| / |V| ∈ [0, 1]`
  (Eq. (4), `main.tex:172`).
- `Papers.arxiv_2502_18547.biasedLogit`: logit bias shift `z'_w = z_w + α` on `W`
  (Eq. (5), `main.tex:175-180`).
- `Papers.arxiv_2502_18547.biasedSoftmax` and `biasedSoftmaxPMF`: softmax sampling distribution
  (Eq. (6), `main.tex:183`), lifted to `PMF V`.
- `Papers.arxiv_2502_18547.keywordMass` and `keywordMassI`: total keyword sampling probability
  `∑ w ∈ W, p_w` as a real number and `unitInterval` element.
- `Papers.arxiv_2502_18547.keywordCount` and `listKeywordCount`: number of query tokens in `W`
  (Eq. (12), `main.tex:246`).
- `Papers.arxiv_2502_18547.binomialCDF`, `binomialSF`, and `inclusiveUpperTail`: binomial CDF,
  survival function `SF(t) = 1 - CDF(t)` (Eq. (13), `main.tex:250`), and inclusive upper-tail
  probability `Bin(n, δ).real (Ici t)`.
- `Papers.arxiv_2502_18547.ZeroBitDetected`, `IsMultiBitDecision`, `IsMaxKeywordKey`:
  zero-bit threshold detector `SF(t) < θ` (Eq. (14), `main.tex:253-257`) and multi-bit argmin
  decoder `argmin_{K ∈ 𝒦} SF(t_K)` (Eq. (15), `main.tex:260`).
- `Papers.arxiv_2502_18547.MultimodalPipeline`, `encodeContainer`, `decodeTranscript`,
  `ZeroBitContainerDetected`, `IsMultiBitContainerDecision`: multimodal encoding and decoding
  chains (Eqs. (1)–(3), (7)–(11), `main.tex:150-232`).
-/

public section

namespace Papers.arxiv_2502_18547

open scoped unitInterval

/-! ### Capacity (Preliminaries, `main.tex:118`) -/

/-- Number of bits represented by each symbol drawn from a finite alphabet `S`:
`log₂ |S|` (`main.tex:118`). -/
noncomputable def symbolCapacity (S : Type*) [Fintype S] : ℝ :=
  Real.logb 2 (Fintype.card S)

/-- Symbol capacity is nonnegative for any nonempty alphabet `S`. -/
theorem symbolCapacity_nonneg (S : Type*) [Fintype S] [Nonempty S] :
    0 ≤ symbolCapacity S := by
  unfold symbolCapacity
  have h1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
  exact Real.logb_nonneg (by norm_num) h1

/-- Equal-cardinality alphabets have identical symbol capacities (`main.tex:146`). -/
theorem symbolCapacity_eq_of_card_eq {S K : Type*} [Fintype S] [Fintype K]
    (h : Fintype.card S = Fintype.card K) :
    symbolCapacity S = symbolCapacity K := by
  simp only [symbolCapacity, h]

/-- Equivalent alphabets have identical symbol capacities. -/
theorem symbolCapacity_congr {S K : Type*} [Fintype S] [Fintype K] (e : S ≃ K) :
    symbolCapacity S = symbolCapacity K :=
  symbolCapacity_eq_of_card_eq (Fintype.card_congr e)

/-- An alphabet of cardinality `2 ^ b` has symbol capacity exactly `b` bits (`main.tex:301`). -/
theorem symbolCapacity_of_card_eq_two_pow {S : Type*} [Fintype S] {b : ℕ}
    (h : Fintype.card S = 2 ^ b) :
    symbolCapacity S = b := by
  unfold symbolCapacity
  rw [h, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-! ### Biased Softmax Encoding (Methodology, Eqs. (4)–(6), `main.tex:170-185`) -/

/-- Keyword selection ratio `δ = |W| / |V| ∈ [0, 1]` for a keyword subset `W` of a finite
nonempty vocabulary `V` (Eq. (4), `main.tex:172`). -/
noncomputable def keywordRatio {V : Type*} [Fintype V] [Nonempty V] (W : Finset V) : I :=
  ⟨(W.card : ℝ) / (Fintype.card V : ℝ), by
    constructor
    · positivity
    · rw [div_le_one (by exact_mod_cast Fintype.card_pos (α := V))]
      exact_mod_cast Finset.card_le_univ W⟩

/-- Explicit real-valued formula for `keywordRatio` (Eq. (4), `main.tex:172`). -/
@[simp]
theorem keywordRatio_coe {V : Type*} [Fintype V] [Nonempty V] (W : Finset V) :
    (keywordRatio W : ℝ) = (W.card : ℝ) / (Fintype.card V : ℝ) := by
  rfl

/-- The keyword ratio is strictly positive if and only if the keyword set is nonempty. -/
theorem keywordRatio_pos_iff {V : Type*} [Fintype V] [Nonempty V] (W : Finset V) :
    0 < (keywordRatio W : ℝ) ↔ W.Nonempty := by
  rw [keywordRatio_coe, div_pos_iff_of_pos_right (by exact_mod_cast Fintype.card_pos (α := V))]
  simp [Finset.nonempty_iff_ne_empty]

/-- The keyword ratio is strictly less than `1` if and only if `W ≠ Finset.univ`. -/
theorem keywordRatio_lt_one_iff {V : Type*} [Fintype V] [Nonempty V] (W : Finset V) :
    (keywordRatio W : ℝ) < 1 ↔ W ≠ Finset.univ := by
  rw [keywordRatio_coe, div_lt_one (by exact_mod_cast Fintype.card_pos (α := V))]
  constructor
  · intro h hW
    rw [hW, Finset.card_univ] at h
    exact lt_irrefl _ h
  · intro h
    have hlt : W.card < Fintype.card V := by
      rcases (Finset.card_le_univ W).lt_or_eq with hlt | heq
      · exact hlt
      · exact absurd (Finset.eq_univ_of_card W heq) h
    exact_mod_cast hlt

/-- The empty keyword set has selection ratio `0`. -/
theorem keywordRatio_empty {V : Type*} [Fintype V] [Nonempty V] :
    (keywordRatio (∅ : Finset V) : ℝ) = 0 := by
  simp [keywordRatio_coe]

/-- The full vocabulary has selection ratio `1`. -/
theorem keywordRatio_univ {V : Type*} [Fintype V] [Nonempty V] :
    (keywordRatio (Finset.univ : Finset V) : ℝ) = 1 := by
  have hpos : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := V)
  simp [keywordRatio_coe, hpos]

/-- Biased logit vector `z'_w = z_w + α` if `w ∈ W` and `z_w` otherwise
(Eq. (5), `main.tex:175-180`). -/
def biasedLogit {V : Type*} [DecidableEq V] (z : V → ℝ) (W : Finset V) (α : ℝ) (w : V) : ℝ :=
  if w ∈ W then z w + α else z w

/-- Biased logit on a keyword token `w ∈ W`. -/
@[simp]
theorem biasedLogit_of_mem {V : Type*} [DecidableEq V] (z : V → ℝ) {W : Finset V} (α : ℝ)
    {w : V} (hw : w ∈ W) :
    biasedLogit z W α w = z w + α := by
  simp [biasedLogit, hw]

/-- Biased logit on a non-keyword token `w ∉ W`. -/
@[simp]
theorem biasedLogit_of_notMem {V : Type*} [DecidableEq V] (z : V → ℝ) {W : Finset V} (α : ℝ)
    {w : V} (hw : w ∉ W) :
    biasedLogit z W α w = z w := by
  simp [biasedLogit, hw]

/-- Zero bias leaves the logit vector unchanged. -/
@[simp]
theorem biasedLogit_zero {V : Type*} [DecidableEq V] (z : V → ℝ) (W : Finset V) :
    biasedLogit z W 0 = z := by
  ext w
  by_cases hw : w ∈ W <;> simp [biasedLogit, hw]

/-- Successive biases on the same keyword set add. -/
theorem biasedLogit_add {V : Type*} [DecidableEq V] (z : V → ℝ) (W : Finset V) (α β : ℝ) :
    biasedLogit (biasedLogit z W α) W β = biasedLogit z W (α + β) := by
  ext w
  by_cases hw : w ∈ W <;> simp [biasedLogit, hw, add_assoc]

/-- Biased softmax token sampling probability `p_w = exp(z'_w) / ∑_{v ∈ V} exp(z'_v)`
(Eq. (6), `main.tex:183`). -/
noncomputable def biasedSoftmax {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) (w : V) : ℝ :=
  Real.exp (biasedLogit z W α w) / ∑ v : V, Real.exp (biasedLogit z W α v)

/-- Explicit exponential ratio formula for `biasedSoftmax` matching Eq. (6) (`main.tex:183`). -/
theorem biasedSoftmax_eq_exp_div {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) (w : V) :
    biasedSoftmax z W α w =
      Real.exp (biasedLogit z W α w) / ∑ v : V, Real.exp (biasedLogit z W α v) := by
  rfl

/-- Every token receives strictly positive probability under `biasedSoftmax`. -/
theorem biasedSoftmax_pos {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) (w : V) :
    0 < biasedSoftmax z W α w := by
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Every token receives nonnegative probability under `biasedSoftmax`. -/
theorem biasedSoftmax_nonneg {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) (w : V) :
    0 ≤ biasedSoftmax z W α w :=
  (biasedSoftmax_pos z W α w).le

/-- The biased softmax probabilities sum to `1` over the vocabulary `V`. -/
@[simp]
theorem sum_biasedSoftmax {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) :
    ∑ w : V, biasedSoftmax z W α w = 1 := by
  have hpos : 0 < ∑ v : V, Real.exp (biasedLogit z W α v) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  simp only [biasedSoftmax, ← Finset.sum_div, div_self hpos.ne']

/-- Every token probability under `biasedSoftmax` is at most `1`. -/
theorem biasedSoftmax_le_one {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) (w : V) :
    biasedSoftmax z W α w ≤ 1 := by
  calc
    biasedSoftmax z W α w ≤ ∑ v : V, biasedSoftmax z W α v :=
      Finset.single_le_sum (fun v _ ↦ biasedSoftmax_nonneg z W α v) (Finset.mem_univ w)
    _ = 1 := sum_biasedSoftmax z W α

/-- Adding a constant to all logits leaves `biasedSoftmax` invariant. -/
theorem biasedSoftmax_add_const {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α c : ℝ) :
    biasedSoftmax (fun w ↦ z w + c) W α = biasedSoftmax z W α := by
  have h : biasedLogit (fun w ↦ z w + c) W α = fun w ↦ biasedLogit z W α w + c := by
    ext w
    by_cases hw : w ∈ W
    · simp [biasedLogit, hw]; ring
    · simp [biasedLogit, hw]
  funext w
  simp only [biasedSoftmax, h, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos c).ne'

/-- Canonical `PMF V` representation of the biased softmax distribution (Eq. (6)). -/
noncomputable def biasedSoftmaxPMF {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) : PMF V :=
  PMF.ofFintype (fun w ↦ ENNReal.ofReal (biasedSoftmax z W α w)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ biasedSoftmax_nonneg z W α w),
      sum_biasedSoftmax, ENNReal.ofReal_one]

/-- Pointwise mass of `biasedSoftmaxPMF`. -/
@[simp]
theorem biasedSoftmaxPMF_apply {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) (w : V) :
    biasedSoftmaxPMF z W α w = ENNReal.ofReal (biasedSoftmax z W α w) := by
  simp [biasedSoftmaxPMF]

/-- Real-valued pointwise mass of `biasedSoftmaxPMF`. -/
theorem biasedSoftmaxPMF_toReal {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) (w : V) :
    (biasedSoftmaxPMF z W α w).toReal = biasedSoftmax z W α w := by
  rw [biasedSoftmaxPMF_apply, ENNReal.toReal_ofReal (biasedSoftmax_nonneg z W α w)]

/-- Every token belongs to the support of `biasedSoftmaxPMF`. -/
theorem mem_support_biasedSoftmaxPMF {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) (w : V) :
    w ∈ (biasedSoftmaxPMF z W α).support := by
  rw [PMF.mem_support_iff, biasedSoftmaxPMF_apply]
  exact (ENNReal.ofReal_pos.mpr (biasedSoftmax_pos z W α w)).ne'

/-- Total probability mass assigned to the keyword set `W` under `biasedSoftmax z W α`. -/
noncomputable def keywordMass {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) : ℝ :=
  ∑ w ∈ W, biasedSoftmax z W α w

/-- Explicit sum formula for `keywordMass`. -/
theorem keywordMass_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) :
    keywordMass z W α = ∑ w ∈ W, biasedSoftmax z W α w := by
  rfl

/-- Total keyword probability mass is nonnegative. -/
theorem keywordMass_nonneg {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) :
    0 ≤ keywordMass z W α := by
  exact Finset.sum_nonneg fun w _ ↦ biasedSoftmax_nonneg z W α w

/-- Total keyword probability mass is at most `1`. -/
theorem keywordMass_le_one {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) :
    keywordMass z W α ≤ 1 := by
  calc
    keywordMass z W α = ∑ w ∈ W, biasedSoftmax z W α w := rfl
    _ ≤ ∑ w : V, biasedSoftmax z W α w :=
      Finset.sum_le_univ_sum_of_nonneg fun w ↦ biasedSoftmax_nonneg z W α w
    _ = 1 := sum_biasedSoftmax z W α

/-- Total keyword probability mass as a `unitInterval` element. -/
noncomputable def keywordMassI {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) : I :=
  ⟨keywordMass z W α, keywordMass_nonneg z W α, keywordMass_le_one z W α⟩

/-- Coercion of `keywordMassI` to `ℝ`. -/
@[simp]
theorem keywordMassI_coe {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) :
    (keywordMassI z W α : ℝ) = keywordMass z W α := by
  rfl

/-- Total mass of the complementary non-keyword set `Wᶜ` is `1 - keywordMass z W α`. -/
theorem sum_compl_biasedSoftmax {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) :
    ∑ w ∈ Wᶜ, biasedSoftmax z W α w = 1 - keywordMass z W α := by
  have h := Finset.sum_add_sum_compl W (fun w ↦ biasedSoftmax z W α w)
  rw [sum_biasedSoftmax] at h
  linarith [keywordMass_eq_sum z W α]

/-- `keywordMass z W α > 0` if and only if `W` is nonempty. -/
theorem keywordMass_pos_iff {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) :
    0 < keywordMass z W α ↔ W.Nonempty := by
  constructor
  · intro h
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [keywordMass, hne] at h
  · intro ⟨w, hw⟩
    exact Finset.sum_pos (fun v _ ↦ biasedSoftmax_pos z W α v) ⟨w, hw⟩

/-- `keywordMass z W α < 1` if and only if `W ≠ Finset.univ`. -/
theorem keywordMass_lt_one_iff {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) :
    keywordMass z W α < 1 ↔ W ≠ Finset.univ := by
  have hcompl := sum_compl_biasedSoftmax z W α
  constructor
  · intro h hW
    rw [hW] at hcompl h
    simp at hcompl
    linarith
  · intro hne
    have hne' : Wᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hc
      exact hne (by simpa [Finset.compl_eq_empty_iff] using hc)
    have hpos : 0 < ∑ w ∈ Wᶜ, biasedSoftmax z W α w :=
      Finset.sum_pos (fun v _ ↦ biasedSoftmax_pos z W α v) hne'
    linarith

/-! ### Decoding Statistics & Decision Rules (Methodology, Eqs. (12)–(15), `main.tex:244-262`) -/

/-- Number of tokens in a length-`n` query transcript belonging to keyword set `W`:
`t = ∑_{w=1}^n 𝟙(token_w ∈ W)` (Eq. (12), `main.tex:246`). -/
def keywordCount {V : Type*} [DecidableEq V] {n : ℕ}
    (tokens : Fin n → V) (W : Finset V) : ℕ :=
  ∑ i : Fin n, if tokens i ∈ W then 1 else 0

/-- `keywordCount` expressed via `decide` indicator sums. -/
theorem keywordCount_eq_sum_bool {V : Type*} [DecidableEq V] {n : ℕ}
    (tokens : Fin n → V) (W : Finset V) :
    keywordCount tokens W = ∑ i : Fin n, if decide (tokens i ∈ W) then 1 else 0 := by
  simp [keywordCount]

/-- Real-cast indicator sum representation of `keywordCount`. -/
theorem keywordCount_cast_eq_sum {V : Type*} [DecidableEq V] {n : ℕ}
    (tokens : Fin n → V) (W : Finset V) :
    (keywordCount tokens W : ℝ) = ∑ i : Fin n, if tokens i ∈ W then (1 : ℝ) else 0 := by
  simp [keywordCount]

/-- `keywordCount` equals the cardinality of the filtered index set. -/
theorem keywordCount_eq_card {V : Type*} [DecidableEq V] {n : ℕ}
    (tokens : Fin n → V) (W : Finset V) :
    keywordCount tokens W = (Finset.univ.filter fun i : Fin n ↦ tokens i ∈ W).card := by
  simp [keywordCount, Finset.sum_boole]

/-- `keywordCount` is bounded above by the transcript length `n`. -/
theorem keywordCount_le {V : Type*} [DecidableEq V] {n : ℕ}
    (tokens : Fin n → V) (W : Finset V) :
    keywordCount tokens W ≤ n := by
  rw [keywordCount_eq_card]
  calc
    (Finset.univ.filter fun i : Fin n ↦ tokens i ∈ W).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_filter_le _ _
    _ = n := by simp

/-- Keyword count for the empty keyword set is `0`. -/
@[simp]
theorem keywordCount_empty {V : Type*} [DecidableEq V] {n : ℕ} (tokens : Fin n → V) :
    keywordCount tokens ∅ = 0 := by
  simp [keywordCount]

/-- Keyword count for the full vocabulary is `n`. -/
@[simp]
theorem keywordCount_univ {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (tokens : Fin n → V) :
    keywordCount tokens Finset.univ = n := by
  simp [keywordCount]

/-- Keyword count for a variable-length token list `ts : List V`. -/
def listKeywordCount {V : Type*} [DecidableEq V] (ts : List V) (W : Finset V) : ℕ :=
  (ts.filter (fun w ↦ decide (w ∈ W))).length

/-- Explicit filtered-length formula for `listKeywordCount`. -/
theorem listKeywordCount_eq_length_filter {V : Type*} [DecidableEq V]
    (ts : List V) (W : Finset V) :
    listKeywordCount ts W = (ts.filter (fun w ↦ decide (w ∈ W))).length := by
  rfl

/-- `listKeywordCount` is at most the list length. -/
theorem listKeywordCount_le_length {V : Type*} [DecidableEq V] (ts : List V) (W : Finset V) :
    listKeywordCount ts W ≤ ts.length := by
  exact List.length_filter_le _ _

/-- `listKeywordCount` agrees with `keywordCount` on `List.ofFn tokens`. -/
theorem listKeywordCount_ofFn {V : Type*} [DecidableEq V] {n : ℕ}
    (tokens : Fin n → V) (W : Finset V) :
    listKeywordCount (List.ofFn tokens) W = keywordCount tokens W := by
  induction n with
  | zero =>
    simp [listKeywordCount, keywordCount]
  | succ m ih =>
    rw [List.ofFn_succ, listKeywordCount, List.filter_cons]
    rw [keywordCount, Fin.sum_univ_succ]
    specialize ih (fun i ↦ tokens i.succ)
    unfold listKeywordCount keywordCount at ih
    by_cases h : tokens 0 ∈ W <;> simp [h, ih, add_comm]

/-- Binomial cumulative distribution function
`CDF(t) = ∑_{i=0}^t C(n, i) δ^i (1 - δ)^{n - i}` (Eq. (13), `main.tex:250`). -/
def binomialCDF (n : ℕ) (δ : I) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ) * (δ : ℝ) ^ i * (1 - (δ : ℝ)) ^ (n - i)

/-- Binomial survival function (complementary CDF)
`SF(t) = 1 - CDF(t) = 1 - ∑_{i=0}^t C(n, i) δ^i (1 - δ)^{n - i}` (Eq. (13), `main.tex:250`). -/
def binomialSF (n : ℕ) (δ : I) (t : ℕ) : ℝ :=
  1 - binomialCDF n δ t

/-- Explicit sum formula for `binomialCDF`. -/
theorem binomialCDF_eq_sum (n : ℕ) (δ : I) (t : ℕ) :
    binomialCDF n δ t =
      ∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ) * (δ : ℝ) ^ i * (1 - (δ : ℝ)) ^ (n - i) := by
  rfl

/-- Explicit complementary-CDF formula for `binomialSF` (Eq. (13)). -/
theorem binomialSF_eq_one_sub (n : ℕ) (δ : I) (t : ℕ) :
    binomialSF n δ t = 1 - binomialCDF n δ t := by
  rfl

/-- Value of `binomialCDF` at `t = 0`. -/
@[simp]
theorem binomialCDF_zero (n : ℕ) (δ : I) :
    binomialCDF n δ 0 = (1 - (δ : ℝ)) ^ n := by
  simp [binomialCDF]

/-- Value of `binomialSF` at `t = 0`. -/
@[simp]
theorem binomialSF_zero (n : ℕ) (δ : I) :
    binomialSF n δ 0 = 1 - (1 - (δ : ℝ)) ^ n := by
  simp [binomialSF]

/-- Inclusive upper-tail probability `ℙ_{T ~ Bin(n, δ)}(T ≥ t)` for comparison with
the strict survival function `binomialSF n δ t = ℙ(T > t)`. -/
noncomputable def inclusiveUpperTail (n : ℕ) (δ : I) (t : ℕ) : ℝ :=
  (ProbabilityTheory.binomial n δ).real (Set.Ici t)

/-- Explicit measure formula for `inclusiveUpperTail`. -/
theorem inclusiveUpperTail_eq_measureReal_Ici (n : ℕ) (δ : I) (t : ℕ) :
    inclusiveUpperTail n δ t = (ProbabilityTheory.binomial n δ).real (Set.Ici t) := by
  rfl

/-- Zero-bit steganographic detection predicate: accepts iff `SF(t) < θ`
(Eq. (14), `main.tex:253-257`). -/
def ZeroBitDetected (n : ℕ) (δ : I) (θ : ℝ) (t : ℕ) : Prop :=
  binomialSF n δ t < θ

/-- Characterization of `ZeroBitDetected` (Eq. (14)). -/
theorem zeroBitDetected_iff (n : ℕ) (δ : I) (θ : ℝ) (t : ℕ) :
    ZeroBitDetected n δ θ t ↔ binomialSF n δ t < θ := by
  rfl

/-- Multi-bit argmin decision predicate: key `k` minimizes `K ↦ SF(t_K)` over all keys
(Eq. (15), `main.tex:260`). -/
def IsMultiBitDecision {K V : Type*} [DecidableEq V] {n : ℕ}
    (δ : I) (keyset : K → Finset V) (tokens : Fin n → V) (k : K) : Prop :=
  ∀ k' : K, binomialSF n δ (keywordCount tokens (keyset k)) ≤
    binomialSF n δ (keywordCount tokens (keyset k'))

/-- Characterization of `IsMultiBitDecision` (Eq. (15)). -/
theorem isMultiBitDecision_iff {K V : Type*} [DecidableEq V] {n : ℕ}
    (δ : I) (keyset : K → Finset V) (tokens : Fin n → V) (k : K) :
    IsMultiBitDecision δ keyset tokens k ↔
      ∀ k' : K, binomialSF n δ (keywordCount tokens (keyset k)) ≤
        binomialSF n δ (keywordCount tokens (keyset k')) := by
  rfl

/-- Maximum keyword-count key predicate: key `k` maximizes `K ↦ t_K` over all keys. -/
def IsMaxKeywordKey {K V : Type*} [DecidableEq V] {n : ℕ}
    (keyset : K → Finset V) (tokens : Fin n → V) (k : K) : Prop :=
  ∀ k' : K, keywordCount tokens (keyset k') ≤ keywordCount tokens (keyset k)

/-- Characterization of `IsMaxKeywordKey`. -/
theorem isMaxKeywordKey_iff {K V : Type*} [DecidableEq V] {n : ℕ}
    (keyset : K → Finset V) (tokens : Fin n → V) (k : K) :
    IsMaxKeywordKey keyset tokens k ↔
      ∀ k' : K, keywordCount tokens (keyset k') ≤ keywordCount tokens (keyset k) := by
  rfl

/-! ### Multimodal AI Encoding & Decoding Pipeline (Eqs. (1)–(3), (7)–(11), `main.tex:150-232`) -/

/-- The six-component chain of multimodal AI components implementing encoding Eqs. (1)–(3),
(7)–(9) and decoding Eqs. (10)–(11) (`main.tex:150-232`). -/
@[ext]
structure MultimodalPipeline (Container Video Audio Token Key : Type*) where
  /-- Demultiplexing `{V, A} ← Demux(C)` (Eqs. (1), (10), `main.tex:152, 225`). -/
  demux : Container → Video × Audio
  /-- Speech-to-text transcription `T = STT(A)` (Eqs. (2), (11), `main.tex:160, 231`). -/
  stt : Audio → List Token
  /-- Key-biased linguistic paraphrasing `T' = Gen(T; K)` (Eq. (3), `main.tex:168`). -/
  gen : List Token → Key → List Token
  /-- Voice-cloning text-to-speech narration `A' = TTS(T', A)` (Eq. (7), `main.tex:200`). -/
  tts : List Token → Audio → Audio
  /-- Lip-synchronisation `V' = Sync(V, A')` (Eq. (8), `main.tex:208`). -/
  sync : Video → Audio → Video
  /-- Multiplexing `C' = Mux(V', A')` (Eq. (9), `main.tex:214`). -/
  mux : Video → Audio → Container

/-- End-to-end multimodal encoding chain converting a cover container `c` and stego key `k`
into a stego multimedia container `C'` (Eqs. (1)–(3), (7)–(9), `main.tex:145-216`). -/
def encodeContainer {Container Video Audio Token Key : Type*}
    (p : MultimodalPipeline Container Video Audio Token Key)
    (c : Container) (k : Key) : Container :=
  let va := p.demux c
  let t := p.stt va.2
  let t' := p.gen t k
  let a' := p.tts t' va.2
  let v' := p.sync va.1 a'
  p.mux v' a'

/-- Decoding front-end extracting the query transcript `T̂ = STT(Â)` from a query container `Ĉ`
(Eqs. (10)–(11), `main.tex:222-232`). -/
def decodeTranscript {Container Video Audio Token Key : Type*}
    (p : MultimodalPipeline Container Video Audio Token Key)
    (c : Container) : List Token :=
  p.stt (p.demux c).2

/-- Explicit formula for `decodeTranscript`. -/
theorem decodeTranscript_eq {Container Video Audio Token Key : Type*}
    (p : MultimodalPipeline Container Video Audio Token Key) (c : Container) :
    decodeTranscript p c = p.stt (p.demux c).2 := by
  rfl

/-- Explicit formula for `encodeContainer`. -/
theorem encodeContainer_eq {Container Video Audio Token Key : Type*}
    (p : MultimodalPipeline Container Video Audio Token Key) (c : Container) (k : Key) :
    encodeContainer p c k =
      p.mux (p.sync (p.demux c).1 (p.tts (p.gen (p.stt (p.demux c).2) k) (p.demux c).2))
        (p.tts (p.gen (p.stt (p.demux c).2) k) (p.demux c).2) := by
  rfl

/-- Zero-bit decoding decision applied directly to a query multimedia container `c`
(Eqs. (10)–(14), `main.tex:219-257`). -/
def ZeroBitContainerDetected {Container Video Audio Token Key : Type*} [DecidableEq Token]
    (p : MultimodalPipeline Container Video Audio Token Key)
    (δ : I) (θ : ℝ) (W : Finset Token) (c : Container) : Prop :=
  let ts := decodeTranscript p c
  ZeroBitDetected ts.length δ θ (listKeywordCount ts W)

/-- Characterization of `ZeroBitContainerDetected`. -/
theorem zeroBitContainerDetected_iff {Container Video Audio Token Key : Type*} [DecidableEq Token]
    (p : MultimodalPipeline Container Video Audio Token Key)
    (δ : I) (θ : ℝ) (W : Finset Token) (c : Container) :
    ZeroBitContainerDetected p δ θ W c ↔
      ZeroBitDetected (decodeTranscript p c).length δ θ
        (listKeywordCount (decodeTranscript p c) W) := by
  rfl

/-- Multi-bit argmin decision predicate applied directly to a query multimedia container `c`
(Eqs. (10)–(13), (15), `main.tex:219-262`). -/
def IsMultiBitContainerDecision {Container Video Audio Token Key : Type*} [DecidableEq Token]
    (p : MultimodalPipeline Container Video Audio Token Key)
    (δ : I) (keyset : Key → Finset Token) (c : Container) (k : Key) : Prop :=
  let ts := decodeTranscript p c
  ∀ k' : Key,
    binomialSF ts.length δ (listKeywordCount ts (keyset k)) ≤
      binomialSF ts.length δ (listKeywordCount ts (keyset k'))

/-- Characterization of `IsMultiBitContainerDecision`. -/
theorem isMultiBitContainerDecision_iff {Container Video Audio Token Key : Type*}
    [DecidableEq Token] (p : MultimodalPipeline Container Video Audio Token Key)
    (δ : I) (keyset : Key → Finset Token) (c : Container) (k : Key) :
    IsMultiBitContainerDecision p δ keyset c k ↔
      ∀ k' : Key,
        binomialSF (decodeTranscript p c).length δ
            (listKeywordCount (decodeTranscript p c) (keyset k)) ≤
          binomialSF (decodeTranscript p c).length δ
            (listKeywordCount (decodeTranscript p c) (keyset k')) := by
  rfl

end Papers.arxiv_2502_18547

end
