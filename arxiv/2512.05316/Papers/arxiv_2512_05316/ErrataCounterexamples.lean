module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Mouloua, Essaid Mohamed,
   "Foundations of information theory for coding theory", arXiv:2512.05316 (v1),
   https://arxiv.org/abs/2512.05316. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05316.BinarySymmetricCoding
public import Papers.arxiv_2512_05316.EntropyAndChannel

import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Counterexamples for Source Statement Divergences

Formal counterexamples on canonical carriers witnessing the four source divergences documented
in `README.md` (`## Formalization Notes`) for `arXiv:2512.05316v1`:

1. **Non-strict antitonicity in the information measure axioms**: the identically zero function
   `H(x) = 0` maps `(0, 1]` into `[0, ∞)`, is continuous and non-increasing on `(0, 1]`, vanishes
   at `1`, and satisfies `H(u * v) = H(u) + H(v)`, yet cannot be written `H(x) = -Real.logb r x`
   for any `r > 1`.
2. **Symbol-weighted vs probability-weighted conditional entropy sums**: weighting conditional
   entropies by numerical symbol values rather than marginal probabilities violates
   mutual-information symmetry `H(R) - H(R | S) = H(S) - H(S | R)`, both when input and output
   alphabets carry distinct numerical labels (`{0, 1}` vs `{10, 20}` on `BSC(1/4)`) and when they
   share the exact same numerical labels `{0, 1}` on an asymmetric channel with non-uniform output
   distribution.
3. **Crossover probability regime for BSC maximum likelihood decoding**: on `BSC(p)` with
   crossover probability `0 ≤ p ≤ 1`, maximum likelihood decoding (`InformationTheory.IsMLDecoder`)
   agrees with minimum Hamming distance decoding across all block lengths and codes if and only if
   `0 < p < 1/2`; explicit counterexamples witness failure for `p = 3/4 > 1/2`, `p = 1/2`, and
   `p = 0`.
4. **Discrete block-code rate inequality in Shannon's coding theorem**: for any integer `k ≥ 2`
   (e.g. `R = 1/10 < C(BSC(1/4))`), exact equality `Real.logb 2 M / (n : ℝ) = 1 / k` fails for
   infinitely many block lengths `n`, showing why `R ≤ Real.logb 2 M / (n : ℝ)` is required.

## Main declarations

- `Papers.arxiv_2512_05316.zero_fun_continuous_antitone_not_neg_logb`: counterexample showing
  non-strict antitonicity (`AntitoneOn`) on `(0, 1]` with values in `[0, ∞)` does not force
  `H(x) = -Real.logb r x` with `r > 1`.
- `Papers.arxiv_2512_05316.symbolWeightedCondEntropyInGivenOut`,
  `Papers.arxiv_2512_05316.symbolWeightedCondEntropyOutGivenIn`,
  `Papers.arxiv_2512_05316.symbolWeightedCondEntropy_breaks_symmetry`,
  `Papers.arxiv_2512_05316.symbolWeightedCondEntropy_same_labels_nonuniform_breaks_symmetry`:
  counterexamples showing symbol-weighted conditional entropy sums break
  `H(R) - H(R | S) = H(S) - H(S | R)` for distinct symbol labels and for shared `{0, 1}` labels.
- `Papers.arxiv_2512_05316.bsc_three_quarters_ml_not_min_hammingDist`,
  `Papers.arxiv_2512_05316.bsc_half_ml_not_min_hammingDist`,
  `Papers.arxiv_2512_05316.bsc_zero_ml_not_min_hammingDist`,
  `Papers.arxiv_2512_05316.bsc_ml_iff_min_hammingDist_regime`: counterexamples at `p = 3/4`,
  `p = 1/2`, and `p = 0`, together with the exact regime characterization `0 < p < 1/2` for
  minimum-Hamming-distance equivalence of `InformationTheory.IsMLDecoder` on `BSC(p)`.
- `Papers.arxiv_2512_05316.exact_rate_inv_nat_not_eventually_realizable`,
  `Papers.arxiv_2512_05316.exact_rate_tenth_not_eventually_realizable`: counterexamples showing
  exact discrete rate equality `Real.logb 2 M / (n : ℝ) = 1 / k` (`k ≥ 2`, e.g. `1 / 10`) cannot
  hold for all sufficiently large block lengths `n`.

## Source correspondence

In `Lecture_note.tex` (`arXiv:2512.05316v1`):
- Section 1, domain `[0, +∞[` (line 38), condition `(a)` (line 43), and Proposition (lines 61–65):
  `zero_fun_continuous_antitone_not_neg_logb`.
- Section 2, conditional entropy equations (lines 113 and 117) and mutual information symmetry
  (line 120): `symbolWeightedCondEntropy_breaks_symmetry` and
  `symbolWeightedCondEntropy_same_labels_nonuniform_breaks_symmetry`.
- Section 2, Proposition on binary symmetric channel maximum likelihood decoding (lines 143–145):
  `bsc_three_quarters_ml_not_min_hammingDist`, `bsc_half_ml_not_min_hammingDist`,
  `bsc_zero_ml_not_min_hammingDist`, and `bsc_ml_iff_min_hammingDist_regime`.
- Section 2, Theorem on noisy-channel coding (lines 147–149):
  `exact_rate_inv_nat_not_eventually_realizable`, `exact_rate_tenth_not_eventually_realizable`.

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Set InformationTheory

namespace Papers.arxiv_2512_05316

/-! ### Counterexample 1: Non-Strict Antitonicity of Information Measure -/

/-- The identically zero function `H(x) = 0` maps `(0, 1]` into `[0, ∞)`, is continuous and
non-increasing on `(0, 1]`, vanishes at `1`, and satisfies `H(u * v) = H(u) + H(v)`, yet there
is no real base `r > 1` with `H(x) = -Real.logb r x` on `(0, 1]`. -/
theorem zero_fun_continuous_antitone_not_neg_logb :
    let H : ℝ → ℝ := fun _ ↦ 0
    (∀ x ∈ Set.Ioc 0 1, 0 ≤ H x) ∧
      ContinuousOn H (Set.Ioc 0 1) ∧
      AntitoneOn H (Set.Ioc 0 1) ∧
      H 1 = 0 ∧
      (∀ u ∈ Set.Ioc 0 1, ∀ v ∈ Set.Ioc 0 1, H (u * v) = H u + H v) ∧
      ¬ ∃ r : ℝ, 1 < r ∧ ∀ x ∈ Set.Ioc 0 1, H x = -Real.logb r x := by
  refine ⟨fun _ _ ↦ le_rfl, continuousOn_const, antitoneOn_const, rfl,
    fun _ _ _ _ ↦ by simp, ?_⟩
  rintro ⟨r, hr, heq⟩
  have hhalf := heq (1 / 2) ⟨by norm_num, by norm_num⟩
  have hpos : 0 < -Real.logb r (1 / 2) := by
    rw [one_div, Real.logb_inv, neg_neg]
    exact Real.logb_pos hr (by norm_num)
  linarith

/-! ### Counterexample 2: Symbol-Weighted Conditional Entropy Sums -/

/-- Literal symbol-weighted conditional entropy sum
$-\sum_{i, j} \mathrm{val}_O(j) \, W^{\leftarrow}(j)(i) \log_r W^{\leftarrow}(j)(i)$ using output
symbol values rather than marginal probabilities. -/
@[expose] def symbolWeightedCondEntropyInGivenOut {I O : Type*} [Fintype I] [Fintype O] (r : ℝ)
    (valO : O → ℝ) (ϕ : PMF I) (W : DiscreteChannel I O) : ℝ :=
  ∑ j : O, valO j * condEntropyGivenOutput r ϕ W j

/-- Definitional unfolding of `symbolWeightedCondEntropyInGivenOut`. -/
lemma symbolWeightedCondEntropyInGivenOut_def {I O : Type*} [Fintype I] [Fintype O] (r : ℝ)
    (valO : O → ℝ) (ϕ : PMF I) (W : DiscreteChannel I O) :
    symbolWeightedCondEntropyInGivenOut r valO ϕ W =
      ∑ j : O, valO j * condEntropyGivenOutput r ϕ W j := rfl

/-- Literal symbol-weighted conditional entropy sum
$-\sum_{i, j} \mathrm{val}_I(j) \, W(i)(j) \log_r W(i)(j)$ using input symbol values rather than
marginal probabilities. -/
@[expose] def symbolWeightedCondEntropyOutGivenIn {I O : Type*} [Fintype I] [Fintype O] (r : ℝ)
    (valI : I → ℝ) (W : DiscreteChannel I O) : ℝ :=
  ∑ j : I, valI j * shannonEntropyBase r (W j)

/-- Definitional unfolding of `symbolWeightedCondEntropyOutGivenIn`. -/
lemma symbolWeightedCondEntropyOutGivenIn_def {I O : Type*} [Fintype I] [Fintype O] (r : ℝ)
    (valI : I → ℝ) (W : DiscreteChannel I O) :
    symbolWeightedCondEntropyOutGivenIn r valI W =
      ∑ j : I, valI j * shannonEntropyBase r (W j) := rfl

/-- On `BSC(1/4)` with input symbols `{0, 1}` and output symbols `{10, 20}` under uniform input,
weighting conditional entropies by numerical symbol labels rather than marginal probabilities
violates mutual-information symmetry `H(R) - H(R | S) = H(S) - H(S | R)`. -/
theorem symbolWeightedCondEntropy_breaks_symmetry :
    let ϕ : PMF Bool := PMF.uniformFintype Bool
    let W : DiscreteChannel Bool Bool :=
      binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)
    let valI : Bool → ℝ := fun b ↦ if b then 1 else 0
    let valO : Bool → ℝ := fun b ↦ if b then 20 else 10
    outputEntropy 2 ϕ W - symbolWeightedCondEntropyOutGivenIn 2 valI W ≠
      inputEntropy 2 ϕ - symbolWeightedCondEntropyInGivenOut 2 valO ϕ W := by
  intro ϕ W valI valO
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := hlog2_pos.ne'
  have hq_pos : 0 < Real.qaryEntropyBase 2 (1 / 4 : ℝ) := by
    rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two]
    exact div_pos (Real.binEntropy_pos (by norm_num) (by norm_num)) hlog2_pos
  have hout_eq : channelOutputPMF ϕ W = ϕ := by
    ext y
    apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF ϕ W).apply_ne_top y)
      (ϕ.apply_ne_top y)).mp
    rw [toReal_channelOutputPMF_apply]
    simp_rw [W, toReal_binarySymmetricChannel_apply, ϕ, PMF.uniformFintype_apply,
      Fintype.card_bool]
    cases y <;> simp <;> ring
  have hIO : outputEntropy 2 ϕ W = inputEntropy 2 ϕ := by
    rw [outputEntropy_def, inputEntropy_def, hout_eq]
  have hW_ent : ∀ x : Bool,
      shannonEntropyBase 2 (W x) = Real.qaryEntropyBase 2 (1 / 4) := fun x ↦ by
    rw [shannonEntropyBase_def, pmfShannonEntropyReal_binarySymmetricChannel_apply,
      mul_div_cancel_left₀ _ hlog2_ne]
  have hback_ent : ∀ y : Bool,
      condEntropyGivenOutput 2 ϕ W y = Real.qaryEntropyBase 2 (1 / 4) := fun y ↦ by
    have hback_eq : backwardChannel ϕ W y = W y := by
      have hy_ne : channelOutputPMF ϕ W y ≠ 0 := by
        rw [hout_eq]
        simp [ϕ, PMF.uniformFintype_apply]
      ext x
      rw [backwardChannel_apply_of_ne_zero ϕ W hy_ne]
      apply (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.div_ne_top ((channelJointPMF ϕ W).apply_ne_top (x, y)) hy_ne)
        ((W y).apply_ne_top x)).mp
      rw [ENNReal.toReal_div, channelJointPMF_apply, ENNReal.toReal_mul, hout_eq]
      have hϕ_eq : (ϕ x).toReal = (ϕ y).toReal := by
        simp [ϕ, PMF.uniformFintype_apply]
      have hϕy_ne : (ϕ y).toReal ≠ 0 := by
        simp [ϕ, PMF.uniformFintype_apply]
      rw [hϕ_eq, mul_div_cancel_left₀ _ hϕy_ne]
      simp only [W, toReal_binarySymmetricChannel_apply, eq_comm]
    rw [condEntropyGivenOutput_def, hback_eq, hW_ent]
  have hsum1 : symbolWeightedCondEntropyOutGivenIn 2 valI W =
      1 * Real.qaryEntropyBase 2 (1 / 4) := by
    rw [symbolWeightedCondEntropyOutGivenIn_def, Fintype.sum_bool]
    simp [valI, hW_ent]
  have hsum2 : symbolWeightedCondEntropyInGivenOut 2 valO ϕ W =
      30 * Real.qaryEntropyBase 2 (1 / 4) := by
    rw [symbolWeightedCondEntropyInGivenOut_def, Fintype.sum_bool]
    simp only [valO, hback_ent, ↓reduceIte, Bool.false_eq_true]
    ring
  rw [hIO, hsum1, hsum2]
  linarith

/-- Even when input and output alphabets share the exact same numerical symbol values `{0, 1}`
(`val b := if b then 1 else 0`), on an asymmetric channel with non-uniform output distribution
(`W false = PMF.pure false`, `W true = PMF.uniformFintype Bool`, and uniform input prior `ϕ`),
weighting conditional entropies by symbol values rather than marginal probabilities still breaks
mutual-information symmetry `H(R) - H(R | S) = H(S) - H(S | R)`. -/
theorem symbolWeightedCondEntropy_same_labels_nonuniform_breaks_symmetry :
    let ϕ : PMF Bool := PMF.uniformFintype Bool
    let W : DiscreteChannel Bool Bool :=
      fun b ↦ if b then PMF.uniformFintype Bool else PMF.pure false
    let val : Bool → ℝ := fun b ↦ if b then 1 else 0
    outputEntropy 2 ϕ W - symbolWeightedCondEntropyOutGivenIn 2 val W ≠
      inputEntropy 2 ϕ - symbolWeightedCondEntropyInGivenOut 2 val ϕ W := by
  intro ϕ W val
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := hlog2_pos.ne'
  have hunif_ent : shannonEntropyBase 2 (PMF.uniformFintype Bool) = 1 := by
    rw [shannonEntropyBase_def,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl,
      Fintype.card_bool, Nat.cast_ofNat, div_self hlog2_ne]
  have hin_ent : inputEntropy 2 ϕ = 1 := by
    rw [inputEntropy_def]
    exact hunif_ent
  have hout_le : outputEntropy 2 ϕ W ≤ 1 := by
    rw [outputEntropy_def, shannonEntropyBase_def, div_le_one hlog2_pos]
    simpa [Fintype.card_bool] using pmfShannonEntropyReal_le_log_card (channelOutputPMF ϕ W)
  have hout_given_in : symbolWeightedCondEntropyOutGivenIn 2 val W = 1 := by
    rw [symbolWeightedCondEntropyOutGivenIn_def, Fintype.sum_bool]
    simp only [val, W, ↓reduceIte, Bool.false_eq_true, zero_mul, one_mul, add_zero]
    exact hunif_ent
  have hout_true_ne : channelOutputPMF ϕ W true ≠ 0 := by
    intro hzero
    have hle : ϕ true * W true true ≤ channelOutputPMF ϕ W true := by
      rw [channelOutputPMF_apply_fintype]
      exact Finset.single_le_sum (f := fun x ↦ ϕ x * W x true) (fun _ _ ↦ bot_le)
        (Finset.mem_univ true)
    have hprod_zero : ϕ true * W true true = 0 := nonpos_iff_eq_zero.mp (hle.trans_eq hzero)
    simp [ϕ, W, PMF.uniformFintype_apply] at hprod_zero
  have hback_true : backwardChannel ϕ W true = PMF.pure true := by
    ext x
    rw [backwardChannel_apply_of_ne_zero ϕ W hout_true_ne, channelJointPMF_apply]
    cases x
    · have hW0 : W false true = 0 := by simp [W]
      simp [hW0]
    · have hout_eq : channelOutputPMF ϕ W true = ϕ true * W true true := by
        rw [channelOutputPMF_apply_fintype, Fintype.sum_bool]
        have hW0 : W false true = 0 := by simp [W]
        simp [hW0]
      rw [← hout_eq, ENNReal.div_self hout_true_ne ((channelOutputPMF ϕ W).apply_ne_top true),
        PMF.pure_apply]
      simp
  have hin_given_out : symbolWeightedCondEntropyInGivenOut 2 val ϕ W = 0 := by
    rw [symbolWeightedCondEntropyInGivenOut_def, Fintype.sum_bool]
    simp only [val, ↓reduceIte, Bool.false_eq_true, zero_mul, one_mul, add_zero,
      condEntropyGivenOutput_def, hback_true, shannonEntropyBase_def, pmfShannonEntropyReal_pure,
      zero_div]
  linarith

/-! ### Counterexample 3: BSC Maximum Likelihood Decoding Outside `0 < p < 1/2` -/

private lemma bsc_gt_half_ml_not_min_hammingDist {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    let W := binarySymmetricChannel p (by linarith) hp1
    let enc : Fin 2 → (Fin 1 → Bool) := fun m _ ↦ decide (m = 1)
    let dec : (Fin 1 → Bool) → Fin 2 := fun v ↦ if v 0 then 0 else 1
    InformationTheory.IsMLDecoder (dmcExtend 1 W) enc dec ∧
      hammingDist (enc 0) (fun _ ↦ false) <
        hammingDist (enc (dec (fun _ ↦ false))) (fun _ ↦ false) := by
  intro W enc dec
  refine ⟨isMLDecoder_bsc_of_max_hammingDist hp0 hp1 enc dec fun v m ↦ ?_, ?_⟩
  · by_cases hv : v 0 = true <;> fin_cases m <;>
      simp [enc, dec, hv, hammingDist, Subsingleton.elim _ (0 : Fin 1)]
  · simp [enc, dec, hammingDist, Subsingleton.elim _ (0 : Fin 1)]

/-- On `binarySymmetricChannel (3/4)` (`p = 3/4 > 1/2`) with block length `1` and codebook
`{false, true}`, the maximum likelihood decoder maps received bit `false` to `true` (Hamming
distance `1`) rather than `false` (Hamming distance `0`). -/
theorem bsc_three_quarters_ml_not_min_hammingDist :
    let W := binarySymmetricChannel (3 / 4) (by norm_num) (by norm_num)
    let enc : Fin 2 → (Fin 1 → Bool) := fun m _ ↦ decide (m = 1)
    let dec : (Fin 1 → Bool) → Fin 2 := fun v ↦ if v 0 then 0 else 1
    InformationTheory.IsMLDecoder (dmcExtend 1 W) enc dec ∧
      hammingDist (enc 0) (fun _ ↦ false) <
        hammingDist (enc (dec (fun _ ↦ false))) (fun _ ↦ false) :=
  bsc_gt_half_ml_not_min_hammingDist (by norm_num) (by norm_num)

/-- On `binarySymmetricChannel (1/2)` (`p = 1/2`) with block length `1` and codebook
`{false, true}`, all codewords have equal likelihood `1/2`, so the constant decoder `dec _ := 0`
is a maximum likelihood decoder even though for received bit `true` it selects `enc 0 = false`
(Hamming distance `1`) rather than `enc 1 = true` (Hamming distance `0`). -/
theorem bsc_half_ml_not_min_hammingDist :
    let W := binarySymmetricChannel (1 / 2) (by norm_num) (by norm_num)
    let enc : Fin 2 → (Fin 1 → Bool) := fun m _ ↦ decide (m = 1)
    let dec : (Fin 1 → Bool) → Fin 2 := fun _ ↦ 0
    InformationTheory.IsMLDecoder (dmcExtend 1 W) enc dec ∧
      hammingDist (enc 1) (fun _ ↦ true) <
        hammingDist (enc (dec (fun _ ↦ true))) (fun _ ↦ true) := by
  intro W enc dec
  refine ⟨?_, ?_⟩
  · rw [isMLDecoder_dmcExtend_iff_toReal]
    intro v m
    rw [toReal_dmcExtend_bsc_apply, toReal_dmcExtend_bsc_apply]
    by_cases hv : v 0 = true <;> fin_cases m <;>
      simp [enc, dec, hv, hammingDist, Subsingleton.elim _ (0 : Fin 1)] <;> norm_num
  · simp [enc, dec, hammingDist, Subsingleton.elim _ (0 : Fin 1)]

/-- On `binarySymmetricChannel 0` (`p = 0`) with block length `3`, codebook
`{(false, false, false), (true, true, true)}`, and received word `v = (true, false, false)`,
both codewords have positive Hamming distance to `v` (`1` and `2` respectively) and therefore
zero channel likelihood under `dmcExtend 3 W`; thus a maximum likelihood decoder can map `v` to
`(true, true, true)` (Hamming distance `2`) rather than `(false, false, false)` (Hamming
distance `1`). -/
theorem bsc_zero_ml_not_min_hammingDist :
    let W := binarySymmetricChannel 0 (by norm_num) (by norm_num)
    let enc : Fin 2 → (Fin 3 → Bool) := fun m _ ↦ decide (m = 1)
    let dec : (Fin 3 → Bool) → Fin 2 := fun y ↦ if y = enc 0 then 0 else 1
    let v : Fin 3 → Bool := fun i ↦ decide (i = 0)
    InformationTheory.IsMLDecoder (dmcExtend 3 W) enc dec ∧
      hammingDist (enc 0) v < hammingDist (enc (dec v)) v := by
  intro W enc dec v
  have hv_ne : v ≠ enc 0 := by
    intro heq
    have h0 := congrFun heq 0
    simp [v, enc] at h0
  refine ⟨?_, ?_⟩
  · rw [isMLDecoder_dmcExtend_iff_toReal]
    intro y m
    rw [toReal_dmcExtend_bsc_apply, toReal_dmcExtend_bsc_apply]
    by_cases hy0 : y = enc 0
    · subst hy0
      fin_cases m
      · simp [dec]
      · have hdist : hammingDist (fun _ : Fin 3 ↦ true) (fun _ : Fin 3 ↦ false) = 3 := by decide
        simp [enc, dec, hdist]
    · have hdec : dec y = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hy0
      rw [hdec]
      fin_cases m
      · have hm0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
        have hpos : 0 < hammingDist (enc 0) y := hammingDist_pos.mpr (Ne.symm hy0)
        rw [hm0, zero_pow hpos.ne', mul_zero]
        positivity
      · exact le_rfl
  · have hdec_v : dec v = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hv_ne
    rw [hdec_v]
    have hd0 : hammingDist (enc 0) v = 1 := by decide
    have hd1 : hammingDist (enc 1) v = 2 := by decide
    omega

/-- **Exact crossover-probability regime for BSC maximum likelihood decoding**: for `0 ≤ p ≤ 1`,
every maximum likelihood decoder on `BSC(p)` minimizes Hamming distance across all block lengths
and codes (and conversely) if and only if `0 < p < 1 / 2`. -/
theorem bsc_ml_iff_min_hammingDist_regime {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ (n M : ℕ) (enc : Fin M → (Fin n → Bool)) (dec : (Fin n → Bool) → Fin M),
      InformationTheory.IsMLDecoder (dmcExtend n (binarySymmetricChannel p hp0 hp1)) enc dec ↔
        ∀ (v : Fin n → Bool) (m : Fin M),
          hammingDist (enc (dec v)) v ≤ hammingDist (enc m) v) ↔
      0 < p ∧ p < 1 / 2 := by
  constructor
  · intro h
    by_contra hnot
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · obtain ⟨hML, hlt⟩ := bsc_zero_ml_not_min_hammingDist
      have hmin := (h 3 2 _ _).mp hML (fun i ↦ decide (i = 0)) 0
      dsimp only at hmin hlt
      exact absurd hmin (not_le_of_gt hlt)
    · have hp_ge : 1 / 2 ≤ p := by
        by_contra hlt
        exact hnot ⟨hp_pos, lt_of_not_ge hlt⟩
      rcases eq_or_lt_of_le hp_ge with rfl | hp_gt
      · obtain ⟨hML, hlt⟩ := bsc_half_ml_not_min_hammingDist
        have hmin := (h 1 2 _ _).mp hML (fun _ ↦ true) 1
        dsimp only at hmin hlt
        exact absurd hmin (not_le_of_gt hlt)
      · obtain ⟨hML, hlt⟩ := bsc_gt_half_ml_not_min_hammingDist hp_gt hp1
        have hmin := (h 1 2 _ _).mp hML (fun _ ↦ false) 0
        dsimp only at hmin hlt
        exact absurd hmin (not_le_of_gt hlt)
  · rintro ⟨hp_pos, hp_lt⟩ n M enc dec
    exact isMLDecoder_bsc_iff_min_hammingDist hp_pos hp_lt enc dec

/-! ### Counterexample 4: Discrete Block-Code Exact Rate vs Rate Inequality -/

/-- For any integer `k ≥ 2`, there do **not** exist positive-message block codes of exact rate
`Real.logb 2 M / (n : ℝ) = 1 / (k : ℝ)` for all sufficiently large block lengths `n`: whenever
`n = k * N₀ + 1`, `M ^ k = 2 ^ n` has no solution `M : ℕ`, since `k ∣ (M ^ k).factorization 2`
while `(2 ^ n).factorization 2 = n ≡ 1 [MOD k]`. -/
theorem exact_rate_inv_nat_not_eventually_realizable {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∀ᶠ n : ℕ in Filter.atTop,
      ∃ M : ℕ, 0 < M ∧ Real.logb 2 M / (n : ℝ) = (1 / (k : ℝ)) := by
  intro h
  rw [Filter.eventually_atTop] at h
  obtain ⟨N₀, hN₀⟩ := h
  let n : ℕ := k * N₀ + 1
  have hn_ge : N₀ ≤ n := by
    have h1 : 1 * N₀ ≤ k * N₀ := Nat.mul_le_mul_right N₀ (by omega)
    omega
  obtain ⟨M, hM, hrate⟩ := hN₀ n hn_ge
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_eq : Real.log ((M : ℝ) ^ k) = Real.log ((2 : ℝ) ^ n) := by
    rw [Real.logb, div_div, div_eq_div_iff (mul_ne_zero hlog2_pos.ne' hn_pos.ne') hk_pos.ne',
      one_mul, mul_comm (Real.log 2) (n : ℝ)] at hrate
    rw [Real.log_pow, Real.log_pow]
    linarith
  have hpow_real : (M : ℝ) ^ k = (2 : ℝ) ^ n :=
    Real.log_injOn_pos (pow_pos (Nat.cast_pos.mpr hM) k) (pow_pos (by norm_num) n) hlog_eq
  have hpow : M ^ k = 2 ^ n := by exact_mod_cast hpow_real
  have hfac := congrArg (fun x : ℕ ↦ x.factorization 2) hpow
  simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_two, mul_one] at hfac
  have hmod := congrArg (· % k) hfac
  have h1 : (k * M.factorization 2) % k = 0 := Nat.mul_mod_right k _
  have h2 : (k * N₀ + 1) % k = 1 := by
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  dsimp [n] at hmod
  omega

/-- Concrete witness for Theorem 2.4 (`Lecture_note.tex:147-149`): the rate `R = 1 / 10`
satisfies `0 < R < infoCapacity (binarySymmetricChannel (1 / 4) ...)` (by
`bsc_quarter_coding_hypotheses_nonvacuous`), yet exact equality `Real.logb 2 M / (n : ℝ) = 1 / 10`
fails for infinitely many block lengths `n`. Thus `R ≤ Real.logb 2 M / (n : ℝ)` in
`shannon_noisyChannel_coding_ml` and `shannon_noisyChannel_coding_bsc_ml` is necessary. -/
theorem exact_rate_tenth_not_eventually_realizable :
    (0 : ℝ) < 1 / 10 ∧
      (1 / 10 : ℝ) < infoCapacity (binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)) ∧
      ¬ ∀ᶠ n : ℕ in Filter.atTop,
        ∃ M : ℕ, 0 < M ∧ Real.logb 2 M / (n : ℝ) = (1 / 10 : ℝ) := by
  refine ⟨by norm_num, bsc_quarter_coding_hypotheses_nonvacuous.2.2.2.1, ?_⟩
  simpa using exact_rate_inv_nat_not_eventually_realizable (k := 10) (by norm_num)

end Papers.arxiv_2512_05316

end

end
