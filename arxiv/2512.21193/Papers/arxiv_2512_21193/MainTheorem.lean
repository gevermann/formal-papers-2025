module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brani Vidakovic, "Adjusted Kolmogorov
   Complexity of Binary Words with Empirical Entropy Normalization", arXiv:2512.21193 (v1),
   (https://arxiv.org/abs/2512.21193v1). Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21193.Defs
public import PaperLib.Computability.AlgorithmicRandomness.MeasureRandomness
public import PaperLib.Computability.AlgorithmicRandomness.Schnorr
public import PaperLib.Computability.KolmogorovComplexity.Symmetry
public import PaperLib.Computability.KolmogorovComplexity.UpperBound
public import PaperLib.InformationTheory.Entropy.BinomialTypes
public import PaperLib.Probability.Percolation.BernoulliProduct

import PaperLib.Computability.KolmogorovComplexity.Kraft
import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Data.Nat.Size
import TauCeti.Computability.RE

/-!
# Main Asymptotic Theorem for Adjusted Kolmogorov Complexity

Section 4 (Steps 0--5) of Vidakovic (*Adjusted Kolmogorov Complexity of Binary Words with
Empirical Entropy Normalization*, `arXiv:2512.21193v1`) under standard Lean axioms: shell bounds,
Stirling rate (`logb_card_shellFinset_le`, `tendsto_div_logb_choose_prefixWeight`), prefix-free
shell coders (`shellCondCodingMachine`, `shellPairCodingMachine`, `shellCodingMachine`), shell
counting (`card_atypicalShell_le`, `card_atypicalShellGivenPair_le`,
`card_atypicalShellPlain_le`), `deficiencyMLTest` lifted to any `ExchangeableLaw`,
`bernoulli_main_theorem`, full `exchangeable_main_theorem`, plain complexity counterparts, and
non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2512_21193

open Computability InformationTheory MeasureTheory
open PaperLib PaperLib.InformationTheory
open scoped BigOperators ENNReal KolmogorovComplexity

section StepsZeroAndOne

/-- Base-2 logarithmic upper bound on the shell cardinality `shellFinset m k`. -/
theorem logb_card_shellFinset_le {m k : ℕ} (hk : k ≤ m) (hm : 1 ≤ m) :
    Real.logb 2 ((shellFinset m k).card : ℝ) ≤
      (m : ℝ) * InformationTheory.binEntropyBase2 ((k : ℝ) / m) := by
  rw [card_shellFinset]; exact InformationTheory.logb_choose_le hk hm

/-- Base-2 logarithmic lower bound on the shell cardinality `shellFinset m k`. -/
theorem sub_logb_le_logb_card_shellFinset {m k : ℕ} (hk : k ≤ m) (hm : 1 ≤ m) :
    (m : ℝ) * InformationTheory.binEntropyBase2 ((k : ℝ) / m) - Real.logb 2 ((m : ℝ) + 1) ≤
      Real.logb 2 ((shellFinset m k).card : ℝ) := by
  rw [card_shellFinset]; exact InformationTheory.sub_logb_le_logb_choose hk hm

/-- Convergence of the empirical entropy `prefixEntropy ω m` along `prefixProp ω m → p`. -/
theorem tendsto_prefixEntropy {ω : ℕ → Bool} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : Filter.Tendsto (prefixProp ω) Filter.atTop (nhds p)) :
    Filter.Tendsto (prefixEntropy ω) Filter.atTop
      (nhds (InformationTheory.binEntropyBase2 p)) := by
  have hcont : Continuous binEntropyBase2 := by
    rw [show binEntropyBase2 = fun x : ℝ ↦ Real.binEntropy x / Real.log 2 from
      funext binEntropyBase2_def]
    exact Real.binEntropy_continuous.div_const (Real.log 2)
  rw [show prefixEntropy ω = fun m ↦ binEntropyBase2 (prefixProp ω m) from
    funext (prefixEntropy_eq_binEntropyBase2 ω)]
  exact ((hcont.continuousOn (s := Set.Icc (0 : ℝ) 1)).continuousWithinAt
    ⟨hp0, hp1⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, Filter.Eventually.of_forall fun m ↦
      by rw [prefixProp_apply]; exact ⟨empProp_nonneg _, empProp_le_one _⟩⟩)

/-- Asymptotic shell baseline rate `(1 / m) log₂ C(m, prefixWeight ω m) → binEntropyBase2 p`. -/
theorem tendsto_div_logb_choose_prefixWeight {ω : ℕ → Bool} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : Filter.Tendsto (prefixProp ω) Filter.atTop (nhds p)) :
    Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 (m.choose (prefixWeight ω m) : ℝ) / m)
      Filter.atTop (nhds (InformationTheory.binEntropyBase2 p)) :=
  InformationTheory.tendsto_div_logb_choose_of_tendsto (prefixWeight_le ω) hp0 hp1 (ht.congr
    fun m ↦ by rw [prefixProp_apply, empProp_def, prefixWeight_apply, length_prefixWord])

end StepsZeroAndOne

section StepTwoShellCoding

private lemma tendsto_logb_add_const_div_zero (c : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 ((m : ℝ) + c) / m) Filter.atTop (nhds 0) := by
  have hreal := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 (-c) 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := c)))
  refine hreal.congr fun m ↦ ?_
  simp only [Function.comp_def, pow_one, one_mul]; ring_nf

private lemma lt_two_pow_bits_length (n : ℕ) : n < 2 ^ n.bits.length := by
  rw [← Nat.size_le, ← Nat.size_eq_bits_len]

private lemma nat_log2_le_logb_add_one (n : ℕ) :
    (Nat.log2 n : ℝ) ≤ Real.logb 2 ((n : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Real.log2_le_logb n).trans
      (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hn) (by linarith))

private lemma bits_length_choose_pred_le (x : List Bool) :
    ((x.length.choose (wordWeight x) - 1).bits.length : ℝ) ≤
      Real.logb 2 (x.length.choose (wordWeight x) : ℝ) + 1 := by
  let N := x.length.choose (wordWeight x)
  rcases eq_or_ne N 1 with h1 | hne
  · dsimp only [N] at h1; simp [h1]
  · have hN : 1 ≤ N := Nat.choose_pos (wordWeight_le_length x)
    have hpos : 0 < N - 1 := by omega
    have hle : ((N - 1).bits.length : ℝ) ≤ (Nat.log2 (N - 1) : ℝ) + 1 := by
      exact_mod_cast length_bits_le_log2_add_one (N - 1)
    have hlog : Real.logb 2 ((N - 1 : ℕ) : ℝ) ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos)
        (by exact_mod_cast Nat.sub_le N 1)
    linarith [Real.log2_le_logb (N - 1)]

private lemma shell_bits_sum_le (x : List Bool) :
    (x.length.bits.length : ℝ) + ((x.length.choose (wordWeight x) - 1).bits.length : ℝ) ≤
      Real.logb 2 (x.length.choose (wordWeight x) : ℝ) + Nat.log2 x.length + 2 := by
  have hm : (x.length.bits.length : ℝ) ≤ Nat.log2 x.length + 1 := by
    exact_mod_cast length_bits_le_log2_add_one x.length
  linarith [bits_length_choose_pred_le x]

private lemma primrec_two_pow : Primrec (fun n : ℕ ↦ 2 ^ n) :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq fun n ↦ by
    induction n with | zero => rfl | succ n ih => simp [Nat.pow_succ, ih]

private lemma primrec_bits_length : Primrec (fun n : ℕ ↦ n.bits.length) := by
  have hR : PrimrecRel (fun m k : ℕ ↦ m < 2 ^ k) :=
    Primrec.nat_lt.comp Primrec.fst (primrec_two_pow.comp Primrec.snd)
  refine (Primrec.nat_boundedMin (Primrec.succ.comp Primrec.id) hR).of_eq fun n ↦ ?_
  have hex : ∃ k < n + 1, n < 2 ^ k := ⟨n, Nat.lt_succ_self n, Nat.lt_pow_self (by norm_num)⟩
  have hlt := Nat.boundedMin_spec (b := fun m ↦ m + 1) (R := fun m k ↦ m < 2 ^ k) hex
  refine le_antisymm (Nat.boundedMin_le_of_prop _ ?_) ?_
  · rw [← Nat.size_le, ← Nat.size_eq_bits_len]
  · rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr hlt

/-- Duplicate-free lexicographic list of binary words in `shellFinset m k`. -/
def shellList (m k : ℕ) : List (List Bool) :=
  (wordsOfLength m).filter (fun w ↦ decide (wordWeight w = k))

/-- Definitional characterization of `shellList`. -/
lemma shellList_def (m k : ℕ) :
    shellList m k = (wordsOfLength m).filter (fun w ↦ decide (wordWeight w = k)) := by rfl

/-- Membership characterization for `shellList m k`. -/
@[simp] lemma mem_shellList_iff {m k : ℕ} {w : List Bool} :
    w ∈ shellList m k ↔ w.length = m ∧ wordWeight w = k := by
  simp [shellList_def, mem_wordsOfLength]

/-- The list `shellList m k` has length equal to `m.choose k`. -/
@[simp] lemma length_shellList (m k : ℕ) : (shellList m k).length = m.choose k := by
  have hto : (shellList m k).toFinset = shellFinset m k := by
    ext w; simp [mem_shellList_iff, mem_shellFinset_iff]
  have hnodup : (shellList m k).Nodup := by
    rw [shellList_def]; exact (nodup_wordsOfLength m).filter _
  rw [← List.toFinset_card_of_nodup hnodup, hto, card_shellFinset]

private lemma primrec_shellList : Primrec₂ shellList := by
  have hR : PrimrecRel (fun (w : List Bool) (k : ℕ) ↦ wordWeight w = k) :=
    Primrec.eq.comp (primrec_wordWeight.comp Primrec.fst) Primrec.snd
  exact (hR.listFilter.comp (primrec_wordsOfLength.comp Primrec.fst) Primrec.snd).of_eq
    fun ⟨m, k⟩ ↦ List.filter_congr fun w _ ↦ by simp

/-- Shared fixed-width shell decoder: parses `k` from `m.bits.length` bits and `idx` from
`(m.choose k - 1).bits.length` bits, returning the `idx`-th word of `shellList m k`. -/
def shellDecodeOpt (m : ℕ) (q : List Bool) : Option (List Bool) :=
  let w₁ := m.bits.length
  if w₁ ≤ q.length then
    let k := ofBits (q.take w₁)
    if k ≤ m then
      let sh := shellList m k
      if q.length = w₁ + (sh.length - 1).bits.length then sh[ofBits (q.drop w₁)]? else none
    else none
  else none

/-- Definitional characterization of `shellDecodeOpt`. -/
lemma shellDecodeOpt_def (m : ℕ) (q : List Bool) :
    shellDecodeOpt m q =
      let w₁ := m.bits.length
      if w₁ ≤ q.length then
        let k := ofBits (q.take w₁)
        if k ≤ m then
          let sh := shellList m k
          if q.length = w₁ + (sh.length - 1).bits.length then sh[ofBits (q.drop w₁)]? else none
        else none
      else none := by rfl

private lemma primrec_shellDecodeOpt : Primrec₂ shellDecodeOpt := by
  have hw₁ : Primrec (fun mq : ℕ × List Bool ↦ mq.1.bits.length) :=
    primrec_bits_length.comp Primrec.fst
  have hqlen : Primrec (fun mq : ℕ × List Bool ↦ mq.2.length) :=
    Primrec.list_length.comp Primrec.snd
  have hk := primrec_ofBits.comp (Primrec.list_take.comp hw₁ Primrec.snd)
  have hsh := primrec_shellList.comp Primrec.fst hk
  have hw₂ := primrec_bits_length.comp
    (Primrec.nat_sub.comp (Primrec.list_length.comp hsh) (Primrec.const 1))
  exact (Primrec.ite (Primrec.nat_le.comp hw₁ hqlen)
    (Primrec.ite (Primrec.nat_le.comp hk Primrec.fst)
      (Primrec.ite (Primrec.eq.comp hqlen (Primrec.nat_add.comp hw₁ hw₂))
        (Primrec.list_getElem?.comp hsh
          (primrec_ofBits.comp (Primrec.list_drop.comp hw₁ Primrec.snd)))
        (Primrec.const none))
      (Primrec.const none))
    (Primrec.const none)).to₂

private lemma shellDecodeOpt_len_of_isSome {m : ℕ} {q : List Bool}
    (hq : (shellDecodeOpt m q).isSome) :
    m.bits.length ≤ q.length ∧ q.length = m.bits.length +
      ((shellList m (ofBits (q.take m.bits.length))).length - 1).bits.length := by
  rw [shellDecodeOpt_def] at hq; dsimp only at hq
  split_ifs at hq with ha _ hc; · exact ⟨ha, hc⟩
  all_goals simp at hq

private lemma isPrefixFree_shellDecodeOpt (m : ℕ) :
    InformationTheory.IsPrefixFree {q : List Bool | (shellDecodeOpt m q).isSome} := by
  intro q₁ hq₁ q₂ hq₂ hpref
  obtain ⟨h1a, h1c⟩ := shellDecodeOpt_len_of_isSome hq₁
  obtain ⟨_, h2c⟩ := shellDecodeOpt_len_of_isSome hq₂
  have htake : q₁.take m.bits.length = q₂.take m.bits.length := by
    rcases hpref with ⟨r, rfl⟩; exact (List.take_append_of_le_length h1a).symm
  exact hpref.eq_of_length_le (by rw [h1c, h2c, htake])

/-- Conditional prefix-free shell decoder given auxiliary input `y` (using `m = y.length`). -/
def shellCondCodingMachine (p y : List Bool) : Part (List Bool) :=
  Part.ofOption (shellDecodeOpt y.length p)

/-- Definitional characterization of `shellCondCodingMachine`. -/
lemma shellCondCodingMachine_def (p y : List Bool) :
    shellCondCodingMachine p y = Part.ofOption (shellDecodeOpt y.length p) := by rfl

/-- `shellCondCodingMachine` is a prefix-free machine. -/
theorem isPrefixFreeMachine_shellCondCodingMachine :
    IsPrefixFreeMachine shellCondCodingMachine := by
  refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_iff.mpr ?_, fun y ↦ ?_⟩
  · exact (primrec_shellDecodeOpt.comp
      (Primrec.list_length.comp Primrec.snd) Primrec.fst).to_comp.ofOption
  · simpa [shellCondCodingMachine_def] using isPrefixFree_shellDecodeOpt y.length

/-- Pair-conditioned shell decoder parsing `(m, k)` from `unpairStrings y` and indexing into
`shellList m k`. -/
def shellPairDecodeOpt (q y : List Bool) : Option (List Bool) :=
  match unpairStrings y with
  | none => none
  | some mk =>
    if mk.2.length ≤ mk.1.length then
      let sh := shellList mk.1.length mk.2.length
      if q.length = (sh.length - 1).bits.length then sh[ofBits q]? else none
    else none

/-- Definitional characterization of `shellPairDecodeOpt`. -/
lemma shellPairDecodeOpt_def (q y : List Bool) :
    shellPairDecodeOpt q y =
      match unpairStrings y with
      | none => none
      | some mk =>
        if mk.2.length ≤ mk.1.length then
          let sh := shellList mk.1.length mk.2.length
          if q.length = (sh.length - 1).bits.length then sh[ofBits q]? else none
        else none := by rfl

private lemma primrec₂_shellPairDecodeOpt : Primrec₂ shellPairDecodeOpt := by
  have hq : Primrec (fun p : (List Bool × List Bool) × (List Bool × List Bool) ↦ p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hm : Primrec (fun p : (List Bool × List Bool) × (List Bool × List Bool) ↦ p.2.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  have hk : Primrec (fun p : (List Bool × List Bool) × (List Bool × List Bool) ↦ p.2.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
  have hsh := primrec_shellList.comp hm hk
  have hw := primrec_bits_length.comp
    (Primrec.nat_sub.comp (Primrec.list_length.comp hsh) (Primrec.const 1))
  exact (Primrec.option_casesOn (primrec_unpairStrings.comp Primrec.snd) (Primrec.const none)
    (Primrec.ite (Primrec.nat_le.comp hk hm)
      (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hq) hw)
        (Primrec.list_getElem?.comp hsh (primrec_ofBits.comp hq))
        (Primrec.const none))
      (Primrec.const none)).to₂).of_eq fun py ↦ by
    dsimp only [shellPairDecodeOpt]
    cases unpairStrings py.2 <;> rfl

/-- Pair-conditioned prefix-free shell decoder given `pairStrings (0^m) (0^k)`. -/
def shellPairCodingMachine (q y : List Bool) : Part (List Bool) :=
  Part.ofOption (shellPairDecodeOpt q y)

/-- Definitional characterization of `shellPairCodingMachine`. -/
lemma shellPairCodingMachine_def (q y : List Bool) :
    shellPairCodingMachine q y = Part.ofOption (shellPairDecodeOpt q y) := by rfl

/-- `shellPairCodingMachine` is a prefix-free machine. -/
theorem isPrefixFreeMachine_shellPairCodingMachine :
    IsPrefixFreeMachine shellPairCodingMachine := by
  refine isPrefixFreeMachine_iff.mpr
    ⟨isPlainMachine_iff.mpr primrec₂_shellPairDecodeOpt.to_comp.ofOption,
      fun y q₁ hq₁ q₂ hq₂ hpref ↦ ?_⟩
  simp only [shellPairCodingMachine_def, Set.mem_ofPred_eq, Part.ofOption_dom] at hq₁ hq₂
  rcases hu : unpairStrings y with _ | ⟨mStr, kStr⟩
  · simp [shellPairDecodeOpt_def, hu] at hq₁
  · simp only [shellPairDecodeOpt_def, hu] at hq₁ hq₂
    by_cases hk : kStr.length ≤ mStr.length
    · simp only [hk, ↓reduceIte, length_shellList] at hq₁ hq₂
      by_cases hl₁ : q₁.length = (mStr.length.choose kStr.length - 1).bits.length
      · by_cases hl₂ : q₂.length = (mStr.length.choose kStr.length - 1).bits.length
        · exact hpref.eq_of_length_le (hl₂.trans hl₁.symm).le
        · simp [hl₂] at hq₂
      · simp [hl₁] at hq₁
    · simp [hk] at hq₁

/-- Unconditional prefix-free shell decoder parsing `encodeWithIndex m.bits.length ...` via
`decodeWithIndex`, decoding `m` from the next `lenM` bits, and running `shellDecodeOpt`. -/
def shellCodingMachine (p _y : List Bool) : Part (List Bool) :=
  Part.ofOption <| match decodeWithIndex p with
    | none => none
    | some (lenM, rest) => if lenM ≤ rest.length then
        shellDecodeOpt (ofBits (rest.take lenM)) (rest.drop lenM) else none

/-- Definitional characterization of `shellCodingMachine`. -/
lemma shellCodingMachine_def (p y : List Bool) :
    shellCodingMachine p y = Part.ofOption (match decodeWithIndex p with
      | none => none
      | some (lenM, rest) => if lenM ≤ rest.length then
          shellDecodeOpt (ofBits (rest.take lenM)) (rest.drop lenM) else none) := by rfl

/-- `shellCodingMachine` is a prefix-free machine. -/
theorem isPrefixFreeMachine_shellCodingMachine : IsPrefixFreeMachine shellCodingMachine := by
  have hprim : Primrec (fun py : List Bool × List Bool ↦ match decodeWithIndex py.1 with
      | none => none
      | some (lenM, rest) => if lenM ≤ rest.length then
          shellDecodeOpt (ofBits (rest.take lenM)) (rest.drop lenM) else none) := by
    have hlenM : Primrec (fun q : (List Bool × List Bool) × (ℕ × List Bool) ↦ q.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hrest : Primrec (fun q : (List Bool × List Bool) × (ℕ × List Bool) ↦ q.2.2) :=
      Primrec.snd.comp Primrec.snd
    exact (Primrec.option_casesOn (primrec_decodeWithIndex.comp Primrec.fst) (Primrec.const none)
      (Primrec.ite (Primrec.nat_le.comp hlenM (Primrec.list_length.comp hrest))
        (primrec_shellDecodeOpt.comp (primrec_ofBits.comp (Primrec.list_take.comp hlenM hrest))
          (Primrec.list_drop.comp hlenM hrest)) (Primrec.const none)).to₂).of_eq fun py ↦ by
      cases decodeWithIndex py.1 <;> rfl
  refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_iff.mpr hprim.to_comp.ofOption,
    fun y p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩
  simp only [shellCodingMachine_def, Set.mem_ofPred_eq, Part.ofOption_dom] at hp₁ hp₂
  rcases h1 : decodeWithIndex p₁ with _ | ⟨len₁, rest₁⟩; · simp [h1] at hp₁
  rcases h2 : decodeWithIndex p₂ with _ | ⟨len₂, rest₂⟩; · simp [h2] at hp₂
  simp only [h1] at hp₁; simp only [h2] at hp₂
  by_cases hlen₁ : len₁ ≤ rest₁.length; swap; · simp [hlen₁] at hp₁
  by_cases hlen₂ : len₂ ≤ rest₂.length; swap; · simp [hlen₂] at hp₂
  simp only [hlen₁, ↓reduceIte] at hp₁; simp only [hlen₂, ↓reduceIte] at hp₂
  rw [decodeWithIndex_eq_some_iff.mp h1, decodeWithIndex_eq_some_iff.mp h2] at hpref ⊢
  rcases encodeWithIndex_isPrefix_iff.mp hpref with ⟨rfl, r, rfl⟩
  have htake : rest₁.take len₁ = (rest₁ ++ r).take len₁ :=
    (List.take_append_of_le_length hlen₁).symm
  have hdrop : rest₁.drop len₁ <+: (rest₁ ++ r).drop len₁ := by
    rw [List.drop_append_of_le_length hlen₁]; exact List.prefix_append _ r
  have hq_eq := isPrefixFree_shellDecodeOpt (ofBits (rest₁.take len₁)) (rest₁.drop len₁) hp₁
    ((rest₁ ++ r).drop len₁) (by simpa [htake] using hp₂) hdrop
  have hrest_eq : rest₁ = rest₁ ++ r := by
    calc rest₁ = rest₁.take len₁ ++ rest₁.drop len₁ := (List.take_append_drop len₁ rest₁).symm
      _ = (rest₁ ++ r).take len₁ ++ (rest₁ ++ r).drop len₁ := by rw [htake, hq_eq]
      _ = rest₁ ++ r := List.take_append_drop len₁ (rest₁ ++ r)
  exact congr_arg (encodeWithIndex len₁) hrest_eq

private lemma exists_shell_program (x : List Bool) : ∃ q : List Bool,
    q.length = x.length.bits.length + (x.length.choose (wordWeight x) - 1).bits.length ∧
    shellDecodeOpt x.length q = some x := by
  let m := x.length; let k := wordWeight x; have hk_le : k ≤ m := wordWeight_le_length x
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem
    (mem_shellList_iff.mpr ⟨rfl, rfl⟩ : x ∈ shellList m k)
  have hsh_len : (shellList m k).length = m.choose k := length_shellList m k
  let w₁ := m.bits.length; let w₂ := (m.choose k - 1).bits.length
  let q := Computability.padBits w₁ k ++ Computability.padBits w₂ idx
  have hk_pow : k < 2 ^ w₁ := hk_le.trans_lt (lt_two_pow_bits_length m)
  have hidx_pow : idx < 2 ^ w₂ :=
    (Nat.le_pred_of_lt (hsh_len ▸ hidx_lt)).trans_lt (lt_two_pow_bits_length (m.choose k - 1))
  have hq₁ : (Computability.padBits w₁ k).length = w₁ := Computability.length_padBits w₁ k
  have hq₂ : (Computability.padBits w₂ idx).length = w₂ := Computability.length_padBits w₂ idx
  have hqlen : q.length = w₁ + w₂ := by simp [q, hq₁, hq₂]
  have hof₁ : ofBits (q.take w₁) = k := by
    simp only [q]; rw [List.take_left' hq₁, ofBits_padBits_of_lt hk_pow]
  refine ⟨q, hqlen, ?_⟩
  rw [shellDecodeOpt_def]; simp only [m, w₁] at hqlen hof₁ ⊢
  rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega : x.length.bits.length ≤ q.length)).elim), hof₁,
    ite_eq_left_iff.mpr (fun h ↦ (h hk_le).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h (by rw [hsh_len]; exact hqlen)).elim),
    show ofBits (q.drop x.length.bits.length) = idx by
      simp only [q]; rw [List.drop_left' hq₁, ofBits_padBits_of_lt hidx_pow],
    List.getElem?_eq_getElem hidx_lt, hidx_eq]

/-- Pair-conditioned shell coding upper bound (`AKC6.tex:970`):
`K(x ∣ 0^|x|, 0^w(x)) ≤ log₂ C(|x|, w(x)) + c` for all binary words `x`. -/
theorem prefixComplexityGivenPair_le_logb_choose : ∃ c : ℕ, ∀ x : List Bool,
    (Computability.prefixComplexityGivenPair x (Computability.natAsString x.length)
        (Computability.natAsString (wordWeight x)) : ℝ) ≤
      Real.logb 2 (x.length.choose (wordWeight x) : ℝ) + c := by
  obtain ⟨c₀, hc₀⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine
    isPrefixFreeMachine_shellPairCodingMachine
  refine ⟨c₀ + 1, fun x ↦ ?_⟩
  let m := x.length; let k := wordWeight x; have hk_le : k ≤ m := wordWeight_le_length x
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem
    (mem_shellList_iff.mpr ⟨rfl, rfl⟩ : x ∈ shellList m k)
  have hsh_len : (shellList m k).length = m.choose k := length_shellList m k
  let w := (m.choose k - 1).bits.length
  let q := Computability.padBits w idx
  have hidx_pow : idx < 2 ^ w :=
    (Nat.le_pred_of_lt (hsh_len ▸ hidx_lt)).trans_lt (lt_two_pow_bits_length (m.choose k - 1))
  have hqlen : q.length = w := Computability.length_padBits w idx
  have hmem : x ∈ shellPairCodingMachine q (pairStrings (natAsString m) (natAsString k)) := by
    rw [shellPairCodingMachine_def, Part.mem_ofOption, shellPairDecodeOpt_def,
      unpairStrings_pairStrings]
    dsimp only; rw [length_natAsString, length_natAsString, hsh_len]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_le h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hqlen h),
      show ofBits q = idx from ofBits_padBits_of_lt hidx_pow,
      List.getElem?_eq_getElem hidx_lt, hidx_eq]
    rfl
  have hK : prefixComplexityGivenPair x (natAsString m) (natAsString k) ≤
      (m.choose k - 1).bits.length + c₀ := by
    rw [prefixComplexityGivenPair_def]
    exact (hc₀ q x (pairStrings (natAsString m) (natAsString k)) hmem).trans_eq (by rw [hqlen])
  have hKr : (prefixComplexityGivenPair x (natAsString m) (natAsString k) : ℝ) ≤
      ((m.choose k - 1).bits.length : ℝ) + c₀ := by exact_mod_cast hK
  push_cast; linarith [bits_length_choose_pred_le x]

/-- Conditional shell coding upper bound (`eq:K_upper_shell`):
`K(x ∣ |x|) ≤ log₂ C(|x|, w(x)) + ⌊log₂ |x|⌋ + c` for all nonempty binary words `x`. -/
theorem prefixComplexityGivenNat_le_logb_choose : ∃ c : ℕ, ∀ x : List Bool, 1 ≤ x.length →
    (Computability.prefixComplexityGivenNat x x.length : ℝ) ≤
      Real.logb 2 (x.length.choose (wordWeight x) : ℝ) + Nat.log2 x.length + c := by
  obtain ⟨c₀, hc₀⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine
    isPrefixFreeMachine_shellCondCodingMachine
  refine ⟨c₀ + 2, fun x _ ↦ ?_⟩; obtain ⟨q, hqlen, hqeval⟩ := exists_shell_program x
  have hmem : x ∈ shellCondCodingMachine q (natAsString x.length) := by
    rw [shellCondCodingMachine_def, length_natAsString, hqeval]; simp
  have hK : prefixComplexityGivenNat x x.length ≤
      x.length.bits.length + (x.length.choose (wordWeight x) - 1).bits.length + c₀ := by
    rw [prefixComplexityGivenNat_def]
    exact (hc₀ q x (natAsString x.length) hmem).trans_eq (by rw [hqlen])
  have hKr : (prefixComplexityGivenNat x x.length : ℝ) ≤ (x.length.bits.length : ℝ) +
      ((x.length.choose (wordWeight x) - 1).bits.length : ℝ) + c₀ := by exact_mod_cast hK
  push_cast; linarith [shell_bits_sum_le x]

/-- Unconditional shell coding upper bound (`eq:K_upper_shell2`, `Nat.log2` form):
`K(x) ≤ log₂ C(|x|, w(x)) + 3 ⌊log₂ |x|⌋ + c` for all binary words `x`. -/
theorem prefixComplexity_le_logb_choose_add_natLog2 : ∃ c : ℕ, ∀ x : List Bool,
    (Computability.prefixComplexity x : ℝ) ≤
      Real.logb 2 (x.length.choose (wordWeight x) : ℝ) + 3 * Nat.log2 x.length + c := by
  obtain ⟨c₀, hc₀⟩ := prefixComplexity_le_of_isPrefixFreeMachine
    isPrefixFreeMachine_shellCodingMachine
  refine ⟨c₀ + 5, fun x ↦ ?_⟩; obtain ⟨q, hqlen, hqeval⟩ := exists_shell_program x
  let lenM := x.length.bits.length; let mBits := Computability.padBits lenM x.length
  let p := encodeWithIndex lenM (mBits ++ q)
  have hmBits_len : mBits.length = lenM := Computability.length_padBits lenM x.length
  have hm_eq : ofBits ((mBits ++ q).take lenM) = x.length := by
    rw [List.take_left' hmBits_len]; exact ofBits_padBits_of_lt (lt_two_pow_bits_length x.length)
  have hmem : x ∈ shellCodingMachine p [] := by
    rw [shellCodingMachine_def, decodeWithIndex_encodeWithIndex]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ (h (by simp [hmBits_len])).elim),
      List.drop_left' hmBits_len, hm_eq, hqeval]; simp
  have hplen : p.length = 2 * lenM + 1 + q.length := by
    simp only [p, length_encodeWithIndex, List.length_append, hmBits_len]; omega
  have hKr : (prefixComplexity x : ℝ) ≤ 2 * (lenM : ℝ) + ((x.length.bits.length : ℝ) +
      ((x.length.choose (wordWeight x) - 1).bits.length : ℝ)) + 1 + c₀ := by
    exact_mod_cast (by have := hc₀ p x hmem; omega : prefixComplexity x ≤ 2 * lenM +
      (x.length.bits.length + (x.length.choose (wordWeight x) - 1).bits.length) + 1 + c₀)
  have hbits_m : (lenM : ℝ) ≤ Nat.log2 x.length + 1 := by
    exact_mod_cast length_bits_le_log2_add_one x.length
  push_cast; linarith [shell_bits_sum_le x]

/-- Unconditional shell coding upper bound (`eq:K_upper_shell2`, `Real.logb` form):
`K(x) ≤ log₂ C(|x|, w(x)) + 3 log₂(|x| + 1) + c` for all binary words `x`. -/
theorem prefixComplexity_le_logb_choose : ∃ c : ℕ, ∀ x : List Bool,
    (Computability.prefixComplexity x : ℝ) ≤
      Real.logb 2 (x.length.choose (wordWeight x) : ℝ) +
        3 * Real.logb 2 ((x.length : ℝ) + 1) + c := by
  obtain ⟨c, hc⟩ := prefixComplexity_le_logb_choose_add_natLog2
  exact ⟨c, fun x ↦ by linarith [hc x, nat_log2_le_logb_add_one x.length]⟩

/-- Asymptotic per-symbol upper bound (`eq:limsup_bound`): if `prefixProp ω m → p` (`0 ≤ p ≤ 1`),
then eventually `K(ω^m) / m ≤ binEntropyBase2 p + ε` for every `ε > 0`. -/
theorem eventually_prefixComplexity_div_le {ω : ℕ → Bool} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : Filter.Tendsto (prefixProp ω) Filter.atTop (nhds p)) : ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
      (Computability.prefixComplexity (Computability.prefixWord ω m) : ℝ) / m ≤
        InformationTheory.binEntropyBase2 p + ε := by
  obtain ⟨c, hc⟩ := prefixComplexity_le_logb_choose
  let rhs : ℕ → ℝ := fun m ↦ Real.logb 2 (m.choose (prefixWeight ω m) : ℝ) / m +
    (3 * (Real.logb 2 ((m : ℝ) + 1) / m) + (c : ℝ) / m)
  have hrhs_tend : Filter.Tendsto rhs Filter.atTop (nhds (binEntropyBase2 p)) := by
    simpa [rhs] using (tendsto_div_logb_choose_prefixWeight hp0 hp1 ht).add
      (((tendsto_logb_add_const_div_zero 1).const_mul 3).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  intro ε hε
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hrhs_tend.eventually (gt_mem_nhds (lt_add_of_pos_right (binEntropyBase2 p) hε)))
  refine ⟨max M 1, fun m hm ↦ ?_⟩
  have hbound := hc (prefixWord ω m); rw [length_prefixWord, ← prefixWeight_apply] at hbound
  exact ((div_le_div_of_nonneg_right hbound
    (Nat.cast_pos.mpr (le_of_max_le_right hm)).le).trans_eq (by simp only [rhs]; ring)).trans
    (hM m (le_of_max_le_left hm)).le

/-- Asymptotic `limsup` upper bound (`eq:limsup_bound`):
`limsup_{m → ∞} K(ω^m) / m ≤ binEntropyBase2 p`. -/
theorem limsup_prefixComplexity_div_le {ω : ℕ → Bool} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : Filter.Tendsto (prefixProp ω) Filter.atTop (nhds p)) :
    Filter.limsup
      (fun m : ℕ ↦ (Computability.prefixComplexity (Computability.prefixWord ω m) : ℝ) / m)
      Filter.atTop ≤ InformationTheory.binEntropyBase2 p := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := eventually_prefixComplexity_div_le hp0 hp1 ht ε hε
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun m : ℕ ↦ (prefixComplexity (prefixWord ω m) : ℝ) / m) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun m ↦
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩
  exact Filter.limsup_le_of_le hbdd.isCoboundedUnder_le (Filter.eventually_atTop.mpr ⟨M, hM⟩)

end StepTwoShellCoding

section StepThreeCounting

private lemma le_two_rpow_of_le_logb {N : ℕ} (hN : 1 ≤ N) {t : ℝ} {r : ℕ}
    (hr : (r : ℝ) ≤ Real.logb 2 (N : ℝ) - t) :
    ((2 ^ r : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-t) * (N : ℝ) := by
  calc ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ (r : ℝ) := by push_cast; exact (Real.rpow_natCast 2 r).symm
    _ ≤ (2 : ℝ) ^ (Real.logb 2 (N : ℝ) - t) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
    _ = (2 : ℝ) ^ Real.logb 2 (N : ℝ) * (2 : ℝ) ^ (-t) := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
    _ = (2 : ℝ) ^ (-t) * (N : ℝ) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hN), mul_comm]

private lemma card_finset_le_of_natCard {S : Finset (List Bool)} {P : List Bool → Prop} {B : ℕ}
    (hsub : ∀ x ∈ S, P x) (hfin : {x : List Bool | P x}.Finite)
    (hcard : Nat.card {x : List Bool | P x} ≤ B) : S.card ≤ B := by
  have : Finite {x : List Bool | P x} := hfin.to_subtype
  let f : S → {x : List Bool | P x} := fun x ↦ ⟨x.1, hsub x.1 x.2⟩
  have h1 := (Nat.card_le_card_of_injective f
    fun _ _ h ↦ Subtype.ext (congr_arg (fun z : {x : List Bool | P x} ↦ z.1) h)).trans hcard
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at h1

/-- Counting lemma (`eq:counting_lemma`): for `k ≤ m` and any `t : ℝ`, `atypicalShell m k t`
has cardinality at most `2⁻ᵗ C(m, k)`. -/
theorem card_atypicalShell_le {m k : ℕ} (hk : k ≤ m) (t : ℝ) :
    ((atypicalShell m k t).card : ℝ) ≤ (2 : ℝ) ^ (-t) * (m.choose k : ℝ) := by
  by_cases hneg : Real.logb 2 (m.choose k : ℝ) - t < 0
  · have hempty : atypicalShell m k t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hmem := (mem_atypicalShell_iff.mp hx).2; rw [shellDeficiency_def] at hmem
      linarith [show (0 : ℝ) ≤ prefixComplexity x from Nat.cast_nonneg _]
    rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  · let r := Nat.floor (Real.logb 2 (m.choose k : ℝ) - t)
    have hcard := card_finset_le_of_natCard (S := atypicalShell m k t)
      (P := fun x ↦ prefixComplexity x ≤ r) (fun x hx ↦ Nat.le_floor (by
        have hmem := (mem_atypicalShell_iff.mp hx).2; rw [shellDeficiency_def] at hmem; linarith))
      (finite_prefixComplexity_le r) (card_prefixComplexity_le r)
    exact (Nat.cast_le.mpr hcard : ((atypicalShell m k t).card : ℝ) ≤ ((2 ^ r : ℕ) : ℝ)).trans
      (le_two_rpow_of_le_logb (Nat.choose_pos hk) (Nat.floor_le (not_lt.mp hneg)))

/-- Plain complexity counting lemma: for `k ≤ m` and any `t : ℝ`, `atypicalShellPlain m k t`
has cardinality at most `2 · 2⁻ᵗ C(m, k)`. -/
theorem card_atypicalShellPlain_le {m k : ℕ} (hk : k ≤ m) (t : ℝ) :
    ((atypicalShellPlain m k t).card : ℝ) ≤ 2 * (2 : ℝ) ^ (-t) * (m.choose k : ℝ) := by
  by_cases hneg : Real.logb 2 (m.choose k : ℝ) - t < 0
  · have hempty : atypicalShellPlain m k t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun x hx ↦ by
        have hmem := (mem_atypicalShellPlain_iff.mp hx).2; rw [shellDeficiencyPlain_def] at hmem
        linarith [show (0 : ℝ) ≤ plainComplexity x from Nat.cast_nonneg _]
    rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  · let r := Nat.floor (Real.logb 2 (m.choose k : ℝ) - t)
    have hpow : 2 ^ (r + 1) - 1 ≤ 2 * 2 ^ r := by rw [pow_succ']; omega
    have hcard := (card_finset_le_of_natCard (S := atypicalShellPlain m k t)
      (P := fun x ↦ plainComplexity x < r + 1) (fun x hx ↦ Nat.lt_succ_of_le (Nat.le_floor (by
        have hmem := (mem_atypicalShellPlain_iff.mp hx).2
        rw [shellDeficiencyPlain_def] at hmem; linarith)))
      (finite_plainComplexity_lt (r + 1)) (card_plainComplexity_lt (r + 1))).trans hpow
    calc ((atypicalShellPlain m k t).card : ℝ) ≤ 2 * ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ 2 * ((2 : ℝ) ^ (-t) * (m.choose k : ℝ)) := mul_le_mul_of_nonneg_left
          (le_two_rpow_of_le_logb (Nat.choose_pos hk) (Nat.floor_le (not_lt.mp hneg)))
          (by norm_num)
      _ = 2 * (2 : ℝ) ^ (-t) * (m.choose k : ℝ) := by ring

/-- Pair-conditioned atypical shell counting lemma (`AKC6.tex:967-975`): for `k ≤ m` and any
`t : ℝ`, at most `2⁻ᵗ C(m, k)` words `x ∈ shellFinset m k` satisfy
`K(x ∣ 0^m, 0^k) ≤ log₂ C(m, k) - t`. -/
theorem card_atypicalShellGivenPair_le {m k : ℕ} (hk : k ≤ m) (t : ℝ) :
    ((@Finset.filter (List Bool)
        (fun x ↦ (Computability.prefixComplexityGivenPair x (Computability.natAsString m)
          (Computability.natAsString k) : ℝ) ≤ Real.logb 2 (m.choose k : ℝ) - t)
        (Classical.decPred _) (shellFinset m k)).card : ℝ) ≤
      (2 : ℝ) ^ (-t) * (m.choose k : ℝ) := by
  let y₀ := pairStrings (natAsString m) (natAsString k)
  let S := @Finset.filter (List Bool)
    (fun x ↦ (Computability.prefixComplexityGivenPair x (Computability.natAsString m)
      (Computability.natAsString k) : ℝ) ≤ Real.logb 2 (m.choose k : ℝ) - t)
    (Classical.decPred _) (shellFinset m k)
  by_cases hneg : Real.logb 2 (m.choose k : ℝ) - t < 0
  · have hempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hmem := (Finset.mem_filter.mp hx).2
      linarith [show (0 : ℝ) ≤ prefixComplexityGivenPair x (natAsString m) (natAsString k) from
        Nat.cast_nonneg _]
    rw [show @Finset.filter (List Bool) _ (Classical.decPred _) (shellFinset m k) = S from rfl,
      hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · let r := Nat.floor (Real.logb 2 (m.choose k : ℝ) - t)
    have hcard := card_finset_le_of_natCard (S := S)
      (P := fun x ↦ prefixComplexityCond x y₀ ≤ r)
      (fun x hx ↦ Nat.le_floor (by
        have hmem := (Finset.mem_filter.mp hx).2
        simpa [prefixComplexityGivenPair_def, y₀] using hmem))
      (finite_prefixComplexityCond_le y₀ r) (card_prefixComplexityCond_le y₀ r)
    exact (Nat.cast_le.mpr hcard : (S.card : ℝ) ≤ ((2 ^ r : ℕ) : ℝ)).trans
      (le_two_rpow_of_le_logb (Nat.choose_pos hk) (Nat.floor_le (not_lt.mp hneg)))

end StepThreeCounting

section StepFourMartinLofTest

/-- Bernoulli probability bound for `deficiencyEvent m t` (`eq:bern_cylinder_prob`):
`ProbabilityTheory.bernoulliHomMeasure ℕ p (deficiencyEvent m t) ≤ ENNReal.ofReal (2⁻ᵗ)` for all
`p`, `m`, `t`. -/
theorem bernoulliHomMeasure_deficiencyEvent_le (p : unitInterval) (m : ℕ) (t : ℝ) :
    ProbabilityTheory.bernoulliHomMeasure ℕ p (deficiencyEvent m t) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-t)) := by
  rw [deficiencyEvent_eq_biUnion_wordCylinder]
  have h1 := (MeasureTheory.measure_biUnion_finset_le
      (μ := ProbabilityTheory.bernoulliHomMeasure ℕ p)
      (Finset.range (m + 1)) fun k ↦ ⋃ x ∈ atypicalShell m k t, PiNat.wordCylinder x).trans
    (Finset.sum_le_sum fun k _ ↦ MeasureTheory.measure_biUnion_finset_le _ _)
  have hsum_eq :
      (∑ k ∈ Finset.range (m + 1), ∑ x ∈ atypicalShell m k t,
          ProbabilityTheory.bernoulliHomMeasure ℕ p (PiNat.wordCylinder x)) =
        ENNReal.ofReal (∑ k ∈ Finset.range (m + 1),
          ((atypicalShell m k t).card : ℝ) * ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : ∀ x ∈ atypicalShell m k t,
        ProbabilityTheory.bernoulliHomMeasure ℕ p (PiNat.wordCylinder x) =
          ENNReal.ofReal ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) := fun x hx ↦ by
      have hsh := mem_shellFinset_iff.mp (atypicalShell_subset_shellFinset m k t hx)
      rw [bernoulliHomMeasure_wordCylinder,
        show x.count true = k by rw [← wordWeight_def]; exact hsh.2,
        show x.count false = m - k by rw [wordWeight_complement, hsh.1, hsh.2]]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine h1.trans (hsum_eq ▸ ENNReal.ofReal_le_ofReal ?_)
  have hbin : ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) = 1 := by
    have h := (add_pow (p : ℝ) (1 - (p : ℝ)) m).symm; rw [add_sub_cancel, one_pow] at h
    exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans h
  calc ∑ k ∈ Finset.range (m + 1),
        ((atypicalShell m k t).card : ℝ) * ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k))
      ≤ ∑ k ∈ Finset.range (m + 1),
          ((2 : ℝ) ^ (-t) * (m.choose k : ℝ)) * ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (card_atypicalShell_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) t)
          (mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _))
    _ = (2 : ℝ) ^ (-t) * ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ) * ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (2 : ℝ) ^ (-t) := by rw [hbin, mul_one]

/-- Global shell-deficiency Martin-Löf test (`eq:Ut_def`):
`deficiencyMLTest t = ⋃ m : ℕ, deficiencyEvent (m + 1) (t + 2 log₂(m + 2))`. -/
noncomputable def deficiencyMLTest (t : ℕ) : Set (ℕ → Bool) :=
  ⋃ m : ℕ, deficiencyEvent (m + 1) ((t : ℝ) + 2 * Real.logb 2 ((m + 2 : ℕ) : ℝ))

/-- Definitional characterization of `deficiencyMLTest`. -/
lemma deficiencyMLTest_def (t : ℕ) :
    deficiencyMLTest t =
      ⋃ m : ℕ, deficiencyEvent (m + 1) ((t : ℝ) + 2 * Real.logb 2 ((m + 2 : ℕ) : ℝ)) := by rfl

/-- Membership characterization of `deficiencyMLTest`. -/
@[simp] lemma mem_deficiencyMLTest_iff {t : ℕ} {ω : ℕ → Bool} :
    ω ∈ deficiencyMLTest t ↔ ∃ m : ℕ, (t : ℝ) + 2 * Real.logb 2 ((m + 2 : ℕ) : ℝ) ≤
      shellDeficiency (m + 1) (prefixWeight ω (m + 1)) (prefixWord ω (m + 1)) := by
  simp [deficiencyMLTest_def]

private lemma deficiency_threshold_iff_nat {t : ℕ} {σ : List Bool} :
    ((t : ℝ) + 2 * Real.logb 2 ((σ.length + 1 : ℕ) : ℝ) ≤
        shellDeficiency σ.length (wordWeight σ) σ) ↔
      2 ^ (prefixComplexity σ + t) * (σ.length + 1) ^ 2 ≤ σ.length.choose (wordWeight σ) := by
  rw [shellDeficiency_def]
  have hrpow :
      (2 : ℝ) ^ ((prefixComplexity σ : ℝ) +
          ((t : ℝ) + 2 * Real.logb 2 ((σ.length + 1 : ℕ) : ℝ))) =
        ((2 ^ (prefixComplexity σ + t) * (σ.length + 1) ^ 2 : ℕ) : ℝ) := by
    rw [show (prefixComplexity σ : ℝ) + ((t : ℝ) + 2 * Real.logb 2 ((σ.length + 1 : ℕ) : ℝ)) =
        ((prefixComplexity σ + t : ℕ) : ℝ) + 2 * Real.logb 2 ((σ.length + 1 : ℕ) : ℝ) by
        push_cast; ring,
      Real.rpow_add (by norm_num), Real.rpow_natCast, mul_comm 2, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr (Nat.succ_pos _)),
      Real.rpow_two]
    push_cast; ring
  have hrhs : (2 : ℝ) ^ Real.logb 2 (σ.length.choose (wordWeight σ) : ℝ) =
      (σ.length.choose (wordWeight σ) : ℝ) := Real.rpow_logb (by norm_num) (by norm_num)
    (Nat.cast_pos.mpr (Nat.choose_pos (wordWeight_le_length σ)))
  constructor <;> intro h
  · have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : (prefixComplexity σ : ℝ) +
        ((t : ℝ) + 2 * Real.logb 2 ((σ.length + 1 : ℕ) : ℝ)) ≤
        Real.logb 2 (σ.length.choose (wordWeight σ) : ℝ))
    rw [hrpow, hrhs] at hpow; exact_mod_cast hpow
  · have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _)
      (by rw [hrpow, hrhs]; exact_mod_cast h : (2 : ℝ) ^ ((prefixComplexity σ : ℝ) +
        ((t : ℝ) + 2 * Real.logb 2 ((σ.length + 1 : ℕ) : ℝ))) ≤
        (2 : ℝ) ^ Real.logb 2 (σ.length.choose (wordWeight σ) : ℝ))
    rw [Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_rpow (by norm_num) (by norm_num)] at hlog; linarith

/-- `deficiencyMLTest` is a uniformly c.e. sequence of open sets in Cantor space `ℕ → Bool`. -/
theorem isUniformCEOpenSeq_deficiencyMLTest :
    Computability.IsUniformCEOpenSeq deficiencyMLTest := by
  let P (q : ℕ × List Bool) (s : ℕ) : Prop := 1 ≤ q.2.length ∧
    2 ^ ((stageProg s).length + q.1) * (q.2.length + 1) ^ 2 ≤ q.2.length.choose (wordWeight q.2) ∧
    evalPrefixStage univPrefixCode (stageProg s) [] s = some q.2
  have hq2 : Primrec (fun qs : (ℕ × List Bool) × ℕ ↦ qs.1.2) := Primrec.snd.comp Primrec.fst
  have hq2len := Primrec.list_length.comp hq2
  have hlhs : Primrec (fun qs : (ℕ × List Bool) × ℕ ↦
      2 ^ ((stageProg qs.2).length + qs.1.1) * (qs.1.2.length + 1) ^ 2) :=
    (Primrec.nat_mul.comp (primrec_two_pow.comp (Primrec.nat_add.comp
      (Primrec.list_length.comp (primrec_stageProg.comp Primrec.snd))
      (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_mul.comp (Primrec.succ.comp hq2len) (Primrec.succ.comp hq2len))).of_eq
      fun _ ↦ by simp [sq]
  have hP : ComputablePred (fun qs : (ℕ × List Bool) × ℕ ↦ P qs.1 qs.2) :=
    ((Primrec.nat_le.comp (Primrec.const 1) hq2len).and ((Primrec.nat_le.comp hlhs
      (Primrec.nat_choose.comp hq2len (primrec_wordWeight.comp hq2))).and (Primrec.eq.comp
        ((primrec_evalPrefixStage_stageProg univPrefixCode).comp
          ((Primrec.const []).pair Primrec.snd))
        (Primrec.option_some.comp hq2)))).computablePred
  refine isUniformCEOpenSeq_iff.mpr ⟨fun q ↦ ∃ s : ℕ, P q s,
    ComputablePred.rePred_exists (p := P) hP, fun t ↦ ?_⟩
  ext ω; simp only [mem_deficiencyMLTest_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨m, hm⟩
    let σ := prefixWord ω (m + 1); have hσlen : σ.length = m + 1 := length_prefixWord ω (m + 1)
    have hm' : (t : ℝ) + 2 * Real.logb 2 ((σ.length + 1 : ℕ) : ℝ) ≤
        shellDeficiency σ.length (wordWeight σ) σ := by
      rw [show (σ.length + 1 : ℕ) = m + 2 by omega]; simpa [σ, hσlen, prefixWeight_apply] using hm
    obtain ⟨p, hplen, hp⟩ := exists_prog_prefixComplexity σ
    rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff] at hp
    obtain ⟨s, hs⟩ := hp; have hsp : stageProg s = p := stageProg_eq_of_mem_evalPrefixStage hs
    exact ⟨σ, ⟨s, show 1 ≤ σ.length by omega,
      by have := deficiency_threshold_iff_nat.mp hm'; rwa [hsp, hplen],
      by rw [hsp]; exact Option.mem_def.mp hs⟩, prefixWord_self_mem_wordCylinder ω (m + 1)⟩
  · rintro ⟨σ, ⟨s, hlen, hineq_s, hev_s⟩, hω⟩
    dsimp only [P] at hlen hineq_s hev_s
    have hKle : prefixComplexity σ ≤ (stageProg s).length := prefixComplexity_le (by
      rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff]
      exact ⟨s, Option.mem_def.mpr hev_s⟩)
    refine ⟨σ.length - 1, ?_⟩
    rw [Nat.sub_add_cancel hlen, show (σ.length - 1 + 2 : ℕ) = σ.length + 1 by omega,
      prefixWeight_apply, mem_wordCylinder_iff_prefixWord.mp hω]
    exact deficiency_threshold_iff_nat.mpr (le_trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hKle t))) hineq_s)

private lemma tsum_ofReal_inv_sq_le_one (C : ℝ) (hC : 0 ≤ C) :
    (∑' m : ℕ, ENNReal.ofReal (C * (((m + 2 : ℕ) : ℝ) ^ 2)⁻¹)) ≤ ENNReal.ofReal C := by
  rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_; rw [← Finset.mul_sum]; refine mul_le_of_le_one_right hC ?_
  have hterm : ∀ m : ℕ, (((m + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
      1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := fun m ↦ by
    rw [show ((m + 2 : ℕ) : ℝ) = ((m + 1 + 1 : ℕ) : ℝ) by rfl,
      div_sub_div _ _ (by positivity) (by positivity),
      show 1 * ((m + 1 + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * 1 = 1 by push_cast; ring, one_div]
    refine inv_anti₀ (by positivity) ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : m + 1 ≤ m + 1 + 1)) (by positivity)
  calc ∑ m ∈ Finset.range N, (((m + 2 : ℕ) : ℝ) ^ 2)⁻¹
      ≤ ∑ m ∈ Finset.range N, (1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 1 + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = 1 / ((0 + 1 : ℕ) : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) :=
        Finset.sum_range_sub' (fun k ↦ 1 / ((k + 1 : ℕ) : ℝ)) N
    _ ≤ 1 := by simp only [zero_add, Nat.cast_one, div_one]; exact sub_le_self 1 (by positivity)

/-- Bernoulli measure bound for `deficiencyMLTest` (`eq:Ut_prob_bound`):
`ProbabilityTheory.bernoulliHomMeasure ℕ p (deficiencyMLTest t) ≤ 2⁻¹ ^ t` for all `p`, `t`. -/
theorem bernoulliHomMeasure_deficiencyMLTest_le (p : unitInterval) (t : ℕ) :
    ProbabilityTheory.bernoulliHomMeasure ℕ p (deficiencyMLTest t) ≤ (2 : ℝ≥0∞)⁻¹ ^ t := by
  have hmeas : ProbabilityTheory.bernoulliHomMeasure ℕ p (deficiencyMLTest t) ≤ ∑' m : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (-((t : ℝ) + 2 * Real.logb 2 ((m + 2 : ℕ) : ℝ)))) :=
    (MeasureTheory.measure_iUnion_le _).trans
      (tsum_le_tsum fun m ↦ bernoulliHomMeasure_deficiencyEvent_le p (m + 1) _)
  have hterm : ∀ m : ℕ, (2 : ℝ) ^ (-((t : ℝ) + 2 * Real.logb 2 ((m + 2 : ℕ) : ℝ))) =
      (2 : ℝ)⁻¹ ^ t * (((m + 2 : ℕ) : ℝ) ^ 2)⁻¹ := fun m ↦ by
    rw [neg_add, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast,
      inv_pow, Real.rpow_neg (by norm_num), mul_comm 2, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_two]
  have hof : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ t) = (2 : ℝ≥0∞)⁻¹ ^ t := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  simp_rw [hterm] at hmeas
  exact hmeas.trans ((tsum_ofReal_inv_sq_le_one ((2 : ℝ)⁻¹ ^ t) (by positivity)).trans_eq hof)

/-- `deficiencyMLTest` is a `ProbabilityTheory.bernoulliHomMeasure ℕ p`-Martin-Löf test for all
`p : unitInterval`. -/
theorem isMartinLofTestFor_bernoulli_deficiencyMLTest (p : unitInterval) :
    Computability.IsMartinLofTestFor (ProbabilityTheory.bernoulliHomMeasure ℕ p)
      deficiencyMLTest :=
  isMartinLofTestFor_iff.mpr
    ⟨isUniformCEOpenSeq_deficiencyMLTest, bernoulliHomMeasure_deficiencyMLTest_le p⟩

/-- `deficiencyMLTest` is a `μ`-Martin-Löf test for every exchangeable probability law `μ`. -/
theorem isMartinLofTestFor_exchangeable_deficiencyMLTest
    {μ : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : TauCeti.Probability.ExchangeableLaw μ) :
    Computability.IsMartinLofTestFor μ deficiencyMLTest :=
  isMartinLofTestFor_iff.mpr ⟨isUniformCEOpenSeq_deficiencyMLTest, fun t ↦
    exchangeableLaw_measure_le_of_forall_bernoulliHomMeasure hμ
      (isUniformCEOpenSeq_deficiencyMLTest.measurableSet t)
      (fun p ↦ bernoulliHomMeasure_deficiencyMLTest_le p t)⟩

/-- Every homogeneous Bernoulli product measure `ProbabilityTheory.bernoulliHomMeasure ℕ p`
satisfies `ExchangeableLaw`. -/
theorem exchangeableLaw_bernoulliHomMeasure (p : unitInterval) :
    TauCeti.Probability.ExchangeableLaw (ProbabilityTheory.bernoulliHomMeasure ℕ p) := by
  let P : MeasureTheory.ProbabilityMeasure Bool :=
    ⟨ProbabilityTheory.bernoulliMeasure true false p, inferInstance⟩
  simpa [ProbabilityTheory.bernoulliHomMeasure_def, ProbabilityTheory.bernoulliProdMeasure_def, P]
    using TauCeti.Probability.exchangeableLaw_infinitePi_const P

private lemma shellDeficiency_lt_of_test {μ : Measure (ℕ → Bool)} {ω : ℕ → Bool}
    (hTest : IsMartinLofTestFor μ deficiencyMLTest) (hω : IsMartinLofRandomFor μ ω) :
    ∃ t₀ : ℕ, ∀ m : ℕ, 1 ≤ m → shellDeficiency m (prefixWeight ω m) (prefixWord ω m) <
      (t₀ : ℝ) + 2 * Real.logb 2 ((m + 1 : ℕ) : ℝ) := by
  have hnot := isMartinLofRandomFor_iff.mp hω deficiencyMLTest hTest
  rw [Set.mem_iInter, not_forall] at hnot; obtain ⟨t₀, ht₀⟩ := hnot
  refine ⟨t₀, fun m hm ↦ ?_⟩; rw [mem_deficiencyMLTest_iff, not_exists] at ht₀
  simpa [show (m - 1) + 1 = m by omega, show (m - 1) + 2 = m + 1 by omega] using
    not_le.mp (ht₀ (m - 1))

/-- Logarithmic shell-deficiency bound (`eq:deficiency_bound`) for Bernoulli random sequences. -/
theorem shellDeficiency_lt_of_isMartinLofRandomFor_bernoulli (p : unitInterval) {ω : ℕ → Bool}
    (hω : Computability.IsMartinLofRandomFor (ProbabilityTheory.bernoulliHomMeasure ℕ p) ω) :
    ∃ t₀ : ℕ, ∀ m : ℕ, 1 ≤ m → shellDeficiency m (prefixWeight ω m) (prefixWord ω m) <
      (t₀ : ℝ) + 2 * Real.logb 2 ((m + 1 : ℕ) : ℝ) :=
  shellDeficiency_lt_of_test (isMartinLofTestFor_bernoulli_deficiencyMLTest p) hω

/-- Logarithmic shell-deficiency bound (`eq:deficiency_bound`) for exchangeable sequences. -/
theorem shellDeficiency_lt_of_isMartinLofRandomFor
    {μ : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : TauCeti.Probability.ExchangeableLaw μ) {ω : ℕ → Bool}
    (hω : Computability.IsMartinLofRandomFor μ ω) :
    ∃ t₀ : ℕ, ∀ m : ℕ, 1 ≤ m → shellDeficiency m (prefixWeight ω m) (prefixWord ω m) <
      (t₀ : ℝ) + 2 * Real.logb 2 ((m + 1 : ℕ) : ℝ) :=
  shellDeficiency_lt_of_test (isMartinLofTestFor_exchangeable_deficiencyMLTest hμ) hω

private lemma tendsto_shellDeficiency_div_atTop_of_test {μ : Measure (ℕ → Bool)} {ω : ℕ → Bool}
    (hTest : IsMartinLofTestFor μ deficiencyMLTest) (hω : IsMartinLofRandomFor μ ω) :
    Filter.Tendsto (fun m : ℕ ↦ shellDeficiency m (prefixWeight ω m) (prefixWord ω m) / m)
      Filter.atTop (nhds 0) := by
  obtain ⟨c, hc⟩ := prefixComplexity_le_logb_choose
  obtain ⟨t₀, ht₀⟩ := shellDeficiency_lt_of_test hTest hω
  let lo : ℕ → ℝ := fun m ↦ -(3 * (Real.logb 2 ((m : ℝ) + 1) / m) + (c : ℝ) / m)
  let hi : ℕ → ℝ := fun m ↦ (t₀ : ℝ) / m + 2 * (Real.logb 2 ((m + 1 : ℕ) : ℝ) / m)
  have hlog := tendsto_logb_add_const_div_zero 1
  have hlo_le : ∀ᶠ m : ℕ in Filter.atTop,
      lo m ≤ shellDeficiency m (prefixWeight ω m) (prefixWord ω m) / m := by
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hK := hc (prefixWord ω m); rw [length_prefixWord, ← prefixWeight_apply] at hK
    exact (le_of_eq (by simp only [lo]; ring)).trans (div_le_div_of_nonneg_right
      (by rw [shellDeficiency_def]; linarith : -(3 * Real.logb 2 ((m : ℝ) + 1) + c) ≤
        shellDeficiency m (prefixWeight ω m) (prefixWord ω m)) (Nat.cast_pos.mpr hm).le)
  have hhi_le : ∀ᶠ m : ℕ in Filter.atTop,
      shellDeficiency m (prefixWeight ω m) (prefixWord ω m) / m ≤ hi m :=
    Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ (div_le_div_of_nonneg_right (ht₀ m hm).le
      (Nat.cast_pos.mpr hm).le).trans_eq (by simp only [hi]; push_cast; ring)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ hlo_le hhi_le
  · simpa [lo] using ((hlog.const_mul 3).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).neg
  · simpa [hi] using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
      (hlog.const_mul 2)

/-- Per-symbol shell deficiency vanishes (`eq:gap_over_m_to_zero`) for Bernoulli sequences. -/
theorem tendsto_shellDeficiency_div_atTop_bernoulli (p : unitInterval) {ω : ℕ → Bool}
    (hω : Computability.IsMartinLofRandomFor (ProbabilityTheory.bernoulliHomMeasure ℕ p) ω) :
    Filter.Tendsto (fun m : ℕ ↦ shellDeficiency m (prefixWeight ω m) (prefixWord ω m) / m)
      Filter.atTop (nhds 0) :=
  tendsto_shellDeficiency_div_atTop_of_test (isMartinLofTestFor_bernoulli_deficiencyMLTest p) hω

/-- Per-symbol shell deficiency vanishes (`eq:gap_over_m_to_zero`) for exchangeable sequences. -/
theorem tendsto_shellDeficiency_div_atTop
    {μ : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : TauCeti.Probability.ExchangeableLaw μ) {ω : ℕ → Bool}
    (hω : Computability.IsMartinLofRandomFor μ ω) :
    Filter.Tendsto (fun m : ℕ ↦ shellDeficiency m (prefixWeight ω m) (prefixWord ω m) / m)
      Filter.atTop (nhds 0) :=
  tendsto_shellDeficiency_div_atTop_of_test
    (isMartinLofTestFor_exchangeable_deficiencyMLTest hμ) hω

end StepFourMartinLofTest

section StepFiveMainTheorem

private lemma tendsto_prefixProp_of_bernoulli (p : unitInterval) {ω : ℕ → Bool}
    (hω : IsMartinLofRandomFor (ProbabilityTheory.bernoulliHomMeasure ℕ p) ω) :
    Filter.Tendsto (prefixProp ω) Filter.atTop (nhds (p : ℝ)) :=
  hω.tendsto_freq_of_bernoulliHomMeasure.congr fun m ↦ by
    rw [prefixProp_apply, empProp_def, wordWeight_def, length_prefixWord]

private lemma tendsto_prefixComplexity_div_of_shell {ω : ℕ → Bool} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (htp : Filter.Tendsto (prefixProp ω) Filter.atTop (nhds p))
    (htd : Filter.Tendsto
      (fun m : ℕ ↦ shellDeficiency m (prefixWeight ω m) (prefixWord ω m) / m)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m : ℕ ↦ (prefixComplexity (prefixWord ω m) : ℝ) / m)
      Filter.atTop (nhds (binEntropyBase2 p)) := by
  have hsub := (tendsto_div_logb_choose_prefixWeight hp0 hp1 htp).sub htd
  rw [sub_zero] at hsub
  refine hsub.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  rw [shellDeficiency_def]; field_simp [(Nat.cast_pos.mpr hm).ne']; ring

private lemma tendsto_div_entropy_one_of_tendsto_div {ω : ℕ → Bool} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (htp : Filter.Tendsto (prefixProp ω) Filter.atTop (nhds p))
    {f : List Bool → ℕ}
    (hf : Filter.Tendsto (fun m : ℕ ↦ (f (prefixWord ω m) : ℝ) / m)
      Filter.atTop (nhds (binEntropyBase2 p))) :
    Filter.Tendsto
      (fun m : ℕ ↦ ((f (prefixWord ω m) : ℝ) / empEntropy (prefixWord ω m)) / m)
      Filter.atTop (nhds 1) := by
  have hHne : binEntropyBase2 p ≠ 0 := (binEntropyBase2_pos hp0 hp1).ne'
  have hEnt := tendsto_prefixEntropy hp0.le hp1.le htp
  have hdiv := hf.div hEnt hHne; rw [div_self hHne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hEnt.eventually (isOpen_ne.mem_nhds hHne),
    Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with m hne hm
  rw [prefixEntropy_apply] at hne; dsimp only [Pi.div_apply]; rw [prefixEntropy_apply]
  field_simp [hne, (Nat.cast_pos.mpr hm).ne']

private lemma tendsto_adjusted_iff_of_tendsto_prefixProp {ω : ℕ → Bool} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (htp : Filter.Tendsto (prefixProp ω) Filter.atTop (nhds p)) :
    Filter.Tendsto (fun m : ℕ ↦ adjustedComplexity (prefixWord ω m) / m) Filter.atTop (nhds 1) ↔
      Filter.Tendsto (fun m : ℕ ↦ (prefixComplexity (prefixWord ω m) : ℝ) / m)
        Filter.atTop (nhds (binEntropyBase2 p)) := by
  refine ⟨fun hKA ↦ ?_, fun hK ↦
    (tendsto_div_entropy_one_of_tendsto_div hp0 hp1 htp hK).congr fun m ↦ by
      rw [adjustedComplexity_def]⟩
  have hEnt := tendsto_prefixEntropy hp0.le hp1.le htp
  have hmul := hKA.mul hEnt; rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [hEnt.eventually (isOpen_ne.mem_nhds (binEntropyBase2_pos hp0 hp1).ne'),
    Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with m hne hm
  rw [prefixEntropy_apply] at hne; rw [adjustedComplexity_def, prefixEntropy_apply]
  field_simp [hne, (Nat.cast_pos.mpr hm).ne']

/-- Per-symbol Kolmogorov complexity limit for Bernoulli Martin-Löf random sequences:
`K(ω^m) / m → binEntropyBase2 p`. -/
theorem bernoulli_tendsto_prefixComplexity_div (p : unitInterval) {ω : ℕ → Bool}
    (hω : Computability.IsMartinLofRandomFor (ProbabilityTheory.bernoulliHomMeasure ℕ p) ω) :
    Filter.Tendsto
      (fun m : ℕ ↦ (Computability.prefixComplexity (Computability.prefixWord ω m) : ℝ) / m)
      Filter.atTop (nhds (InformationTheory.binEntropyBase2 (p : ℝ))) :=
  tendsto_prefixComplexity_div_of_shell p.2.1 p.2.2 (tendsto_prefixProp_of_bernoulli p hω)
    (tendsto_shellDeficiency_div_atTop_bernoulli p hω)

/-- **Main Theorem for Bernoulli Measures** (`eq:main_theorem_statement`,
`eq:main_limit_form_roadmap`): for `0 < p < 1` and any
`ProbabilityTheory.bernoulliHomMeasure ℕ p`-Martin-Löf random sequence `ω`, both
`KA(ω^m) / m → 1` and `R(ω^m) → 1`, equivalently `K(ω^m) / m → H(p)`. -/
theorem bernoulli_main_theorem (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ω : ℕ → Bool}
    (hω : Computability.IsMartinLofRandomFor (ProbabilityTheory.bernoulliHomMeasure ℕ p) ω) :
    Filter.Tendsto (fun m : ℕ ↦ adjustedComplexity (Computability.prefixWord ω m) / m)
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun m : ℕ ↦ normalizedRatio (Computability.prefixWord ω m))
        Filter.atTop (nhds 1) ∧
      (Filter.Tendsto (fun m : ℕ ↦ adjustedComplexity (Computability.prefixWord ω m) / m)
          Filter.atTop (nhds 1) ↔
        Filter.Tendsto
          (fun m : ℕ ↦ (Computability.prefixComplexity (Computability.prefixWord ω m) : ℝ) / m)
          Filter.atTop (nhds (InformationTheory.binEntropyBase2 (p : ℝ)))) := by
  have hiff := tendsto_adjusted_iff_of_tendsto_prefixProp hp0 hp1
    (tendsto_prefixProp_of_bernoulli p hω)
  have hKA := hiff.mpr (bernoulli_tendsto_prefixComplexity_div p hω)
  refine ⟨hKA, hKA.congr fun m ↦ ?_, hiff⟩
  rw [normalizedRatio_eq_adjustedComplexity_div_length, length_prefixWord]

/-- **Main Theorem for Exchangeable Measures** (`eq:main_theorem_statement`, zero assumed
reduction hypothesis): for any exchangeable probability law `μ` on `ℕ → Bool` and any
`μ`-Martin-Löf random sequence `ω`, there exists a limiting frequency `p : unitInterval` with
`prefixProp ω → p`, `K(ω^m) / m → H(p)`, and when `0 < p < 1`, both `KA(ω^m) / m → 1` and
`R(ω^m) → 1`. -/
theorem exchangeable_main_theorem
    {μ : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : TauCeti.Probability.ExchangeableLaw μ) {ω : ℕ → Bool}
    (hω : Computability.IsMartinLofRandomFor μ ω) :
    ∃ p : unitInterval, Filter.Tendsto (prefixProp ω) Filter.atTop (nhds (p : ℝ)) ∧
      Filter.Tendsto
        (fun m : ℕ ↦ (Computability.prefixComplexity (Computability.prefixWord ω m) : ℝ) / m)
        Filter.atTop (nhds (InformationTheory.binEntropyBase2 (p : ℝ))) ∧
      (0 < (p : ℝ) ∧ (p : ℝ) < 1 →
        Filter.Tendsto (fun m : ℕ ↦ adjustedComplexity (Computability.prefixWord ω m) / m)
          Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun m : ℕ ↦ normalizedRatio (Computability.prefixWord ω m))
          Filter.atTop (nhds 1)) := by
  obtain ⟨p, hp⟩ := hω.exists_tendsto_freq_of_exchangeableLaw hμ
  have htp : Filter.Tendsto (prefixProp ω) Filter.atTop (nhds (p : ℝ)) := hp.congr fun m ↦ by
    rw [prefixProp_apply, empProp_def, wordWeight_def, length_prefixWord]
  have hK := tendsto_prefixComplexity_div_of_shell p.2.1 p.2.2 htp
    (tendsto_shellDeficiency_div_atTop hμ hω)
  refine ⟨p, htp, hK, fun ⟨hp0, hp1⟩ ↦ ?_⟩
  have hKA := (tendsto_adjusted_iff_of_tendsto_prefixProp hp0 hp1 htp).mpr hK
  refine ⟨hKA, hKA.congr fun m ↦ ?_⟩
  rw [normalizedRatio_eq_adjustedComplexity_div_length, length_prefixWord]

end StepFiveMainTheorem

section PlainComplexityCounterparts

/-- Asymptotic per-symbol vanishing of the prefix-vs-plain complexity gap:
`(K(ω^m) - C(ω^m)) / m → 0` for every binary sequence `ω`. -/
theorem tendsto_sub_prefixComplexity_plainComplexity_div_zero (ω : ℕ → Bool) :
    Filter.Tendsto
      (fun m : ℕ ↦ ((Computability.prefixComplexity (Computability.prefixWord ω m) : ℝ) -
        (Computability.plainComplexity (Computability.prefixWord ω m) : ℝ)) / m)
      Filter.atTop (nhds 0) := by
  obtain ⟨c₁, hc₁⟩ := plainComplexity_le_prefixComplexity
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_le_plainComplexity_add_prefixComplexityNat
  obtain ⟨c₃, hc₃⟩ := prefixComplexityNat_le_two_log
  obtain ⟨c₄, hc₄⟩ := plainComplexity_le_length; let lo : ℕ → ℝ := fun m ↦ -((c₁ : ℝ) / m)
  let hi : ℕ → ℝ := fun m ↦
    2 * Real.logb 2 ((m : ℝ) + ((c₄ + 1 : ℕ) : ℝ)) / m + ((c₂ + c₃ : ℕ) : ℝ) / m
  have hlo_le : ∀ᶠ m : ℕ in Filter.atTop,
      lo m ≤ ((prefixComplexity (prefixWord ω m) : ℝ) -
        (plainComplexity (prefixWord ω m) : ℝ)) / m := by
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have h1 : (plainComplexity (prefixWord ω m) : ℝ) ≤
        (prefixComplexity (prefixWord ω m) : ℝ) + c₁ := by exact_mod_cast hc₁ (prefixWord ω m)
    exact (le_of_eq (by simp only [lo]; ring)).trans (div_le_div_of_nonneg_right
      (by linarith : -(c₁ : ℝ) ≤ (prefixComplexity (prefixWord ω m) : ℝ) -
        (plainComplexity (prefixWord ω m) : ℝ)) (Nat.cast_pos.mpr hm).le)
  have hhi_le : ∀ᶠ m : ℕ in Filter.atTop,
      ((prefixComplexity (prefixWord ω m) : ℝ) -
        (plainComplexity (prefixWord ω m) : ℝ)) / m ≤ hi m := by
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    let x := prefixWord ω m
    have h2 := hc₂ x; have h3 := hc₃ (plainComplexity x)
    have h4 : (plainComplexity x : ℝ) ≤ (m : ℝ) + c₄ := by
      exact_mod_cast (by simpa [x, length_prefixWord] using hc₄ x : plainComplexity x ≤ m + c₄)
    have hlog_mono : Real.logb 2 ((plainComplexity x : ℝ) + 1) ≤
        Real.logb 2 ((m : ℝ) + ((c₄ + 1 : ℕ) : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by push_cast; linarith)
    have hlog_nat := (nat_log2_le_logb_add_one (plainComplexity x)).trans hlog_mono
    have hnat : (prefixComplexity x : ℝ) ≤ (plainComplexity x : ℝ) +
        2 * (Nat.log2 (plainComplexity x) : ℝ) + ((c₂ + c₃ : ℕ) : ℝ) := by
      exact_mod_cast (show prefixComplexity x ≤
        plainComplexity x + 2 * Nat.log2 (plainComplexity x) + (c₂ + c₃) by omega)
    exact (div_le_div_of_nonneg_right
      (by linarith : (prefixComplexity x : ℝ) - (plainComplexity x : ℝ) ≤
        2 * Real.logb 2 ((m : ℝ) + ((c₄ + 1 : ℕ) : ℝ)) + ((c₂ + c₃ : ℕ) : ℝ))
      (Nat.cast_pos.mpr hm).le).trans_eq (by simp only [hi]; ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ hlo_le hhi_le
  · simpa [lo, neg_zero] using
      ((tendsto_const_nhds (x := (c₁ : ℝ))).div_atTop tendsto_natCast_atTop_atTop).neg
  · simpa [hi, mul_div_assoc] using
      ((tendsto_logb_add_const_div_zero ((c₄ + 1 : ℕ) : ℝ)).const_mul 2).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

private lemma tendsto_plainComplexity_div_of_prefix {ω : ℕ → Bool} {L : ℝ}
    (hK : Filter.Tendsto (fun m : ℕ ↦ (prefixComplexity (prefixWord ω m) : ℝ) / m)
      Filter.atTop (nhds L)) :
    Filter.Tendsto (fun m : ℕ ↦ (plainComplexity (prefixWord ω m) : ℝ) / m)
      Filter.atTop (nhds L) := by
  have hsub := hK.sub (tendsto_sub_prefixComplexity_plainComplexity_div_zero ω)
  rw [sub_zero] at hsub; exact hsub.congr fun m ↦ by ring

private lemma tendsto_adjustedPlain_of_tendsto_prefixProp {ω : ℕ → Bool} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (htp : Filter.Tendsto (prefixProp ω) Filter.atTop (nhds p))
    (hC : Filter.Tendsto (fun m : ℕ ↦ (plainComplexity (prefixWord ω m) : ℝ) / m)
      Filter.atTop (nhds (binEntropyBase2 p))) :
    Filter.Tendsto (fun m : ℕ ↦ adjustedComplexityPlain (prefixWord ω m) / m)
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun m : ℕ ↦ normalizedRatioPlain (prefixWord ω m))
        Filter.atTop (nhds 1) := by
  have hCA : Filter.Tendsto (fun m : ℕ ↦ adjustedComplexityPlain (prefixWord ω m) / m)
      Filter.atTop (nhds 1) :=
    (tendsto_div_entropy_one_of_tendsto_div hp0 hp1 htp hC).congr fun m ↦ by
      rw [adjustedComplexityPlain_def]
  exact ⟨hCA, hCA.congr fun m ↦ by
    rw [normalizedRatioPlain_eq_adjustedComplexityPlain_div_length, length_prefixWord]⟩

/-- Plain Kolmogorov complexity counterpart of `bernoulli_main_theorem`. -/
theorem bernoulli_plain_main_theorem (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ω : ℕ → Bool}
    (hω : Computability.IsMartinLofRandomFor (ProbabilityTheory.bernoulliHomMeasure ℕ p) ω) :
    Filter.Tendsto
        (fun m : ℕ ↦ (Computability.plainComplexity (Computability.prefixWord ω m) : ℝ) / m)
        Filter.atTop (nhds (InformationTheory.binEntropyBase2 (p : ℝ))) ∧
      Filter.Tendsto (fun m : ℕ ↦ adjustedComplexityPlain (Computability.prefixWord ω m) / m)
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun m : ℕ ↦ normalizedRatioPlain (Computability.prefixWord ω m))
        Filter.atTop (nhds 1) := by
  have hC := tendsto_plainComplexity_div_of_prefix (bernoulli_tendsto_prefixComplexity_div p hω)
  exact ⟨hC, tendsto_adjustedPlain_of_tendsto_prefixProp hp0 hp1
    (tendsto_prefixProp_of_bernoulli p hω) hC⟩

/-- Plain Kolmogorov complexity counterpart of `exchangeable_main_theorem`. -/
theorem exchangeable_plain_main_theorem
    {μ : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : TauCeti.Probability.ExchangeableLaw μ) {ω : ℕ → Bool}
    (hω : Computability.IsMartinLofRandomFor μ ω) :
    ∃ p : unitInterval, Filter.Tendsto (prefixProp ω) Filter.atTop (nhds (p : ℝ)) ∧
      Filter.Tendsto
        (fun m : ℕ ↦ (Computability.plainComplexity (Computability.prefixWord ω m) : ℝ) / m)
        Filter.atTop (nhds (InformationTheory.binEntropyBase2 (p : ℝ))) ∧
      (0 < (p : ℝ) ∧ (p : ℝ) < 1 →
        Filter.Tendsto (fun m : ℕ ↦ adjustedComplexityPlain (Computability.prefixWord ω m) / m)
          Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun m : ℕ ↦ normalizedRatioPlain (Computability.prefixWord ω m))
          Filter.atTop (nhds 1)) := by
  obtain ⟨p, htp, hK, _⟩ := exchangeable_main_theorem hμ hω
  have hC := tendsto_plainComplexity_div_of_prefix hK
  exact ⟨p, htp, hC, fun ⟨hp0, hp1⟩ ↦ tendsto_adjustedPlain_of_tendsto_prefixProp hp0 hp1 htp hC⟩

end PlainComplexityCounterparts

section NonVacuityWitnesses

/-- Joint non-vacuity witness for the Bernoulli main theorem at non-uniform bias `p = 1 / 3`. -/
theorem exists_nondegenerate_bernoulli_witness : ∃ (p : unitInterval) (ω : ℕ → Bool),
      0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ (p : ℝ) ≠ 1 / 2 ∧
        Computability.IsMartinLofRandomFor (ProbabilityTheory.bernoulliHomMeasure ℕ p) ω ∧
        Filter.Tendsto (prefixProp ω) Filter.atTop (nhds (p : ℝ)) ∧
        Filter.Tendsto
          (fun m : ℕ ↦ (Computability.prefixComplexity (Computability.prefixWord ω m) : ℝ) / m)
          Filter.atTop (nhds (InformationTheory.binEntropyBase2 (p : ℝ))) ∧
        Filter.Tendsto (fun m : ℕ ↦ adjustedComplexity (Computability.prefixWord ω m) / m)
          Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun m : ℕ ↦ normalizedRatio (Computability.prefixWord ω m))
          Filter.atTop (nhds 1) := by
  let p : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  obtain ⟨ω, hω⟩ := exists_isMartinLofRandomFor (ProbabilityTheory.bernoulliHomMeasure ℕ p)
  obtain ⟨hKA, hR, _⟩ := bernoulli_main_theorem p (by norm_num [p]) (by norm_num [p]) hω
  exact ⟨p, ω, by norm_num [p], by norm_num [p], by norm_num [p], hω,
    tendsto_prefixProp_of_bernoulli p hω, bernoulli_tendsto_prefixComplexity_div p hω, hKA, hR⟩

private lemma isMartinLofRandomFor_of_two_inv_smul_add {μ₁ μ₂ : Measure (ℕ → Bool)}
    {ω : ℕ → Bool} (hω : IsMartinLofRandomFor μ₁ ω) :
    IsMartinLofRandomFor ((2 : ℝ≥0∞)⁻¹ • μ₁ + (2 : ℝ≥0∞)⁻¹ • μ₂) ω := by
  rw [isMartinLofRandomFor_iff]; intro V hV hmem
  obtain ⟨R, hR, hVEq⟩ := isUniformCEOpenSeq_iff.mp hV.isUniformCEOpenSeq
  have hshift_test : IsMartinLofTestFor μ₁ (fun m ↦ V (m + 1)) := by
    refine isMartinLofTestFor_iff.mpr ⟨isUniformCEOpenSeq_iff.mpr
      ⟨fun p ↦ R (p.1 + 1, p.2),
        hR.comp ((Primrec.succ.comp Primrec.fst).to_comp.pair Computable.snd),
        fun m ↦ hVEq (m + 1)⟩, fun m ↦ ?_⟩
    have hle : (2 : ℝ≥0∞)⁻¹ * μ₁ (V (m + 1)) ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + 1) :=
      le_trans (by simp only [add_apply, smul_apply, smul_eq_mul]; exact le_self_add)
        (hV.measure_le (m + 1))
    rw [pow_succ'] at hle
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.mpr two_ne_zero)).mp hle
  rw [isMartinLofRandomFor_iff] at hω; exact hω (fun m ↦ V (m + 1)) hshift_test
    (Set.mem_iInter.mpr fun m ↦ Set.mem_iInter.mp hmem (m + 1))

/-- Joint non-vacuity witness for the exchangeable main theorem: the nontrivial mixture
`μ = 1/2 • μ_{1/3} + 1/2 • μ_{2/3}` is an exchangeable probability measure, agrees with no
i.i.d. Bernoulli measure, and admits a `μ`-random sequence satisfying all asymptotic limits. -/
theorem exists_nondegenerate_exchangeable_witness :
    ∃ (μ : MeasureTheory.Measure (ℕ → Bool)) (ω : ℕ → Bool) (p : unitInterval),
      MeasureTheory.IsProbabilityMeasure μ ∧ TauCeti.Probability.ExchangeableLaw μ ∧
        (∀ q : unitInterval, μ ≠ ProbabilityTheory.bernoulliHomMeasure ℕ q) ∧
        0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ Computability.IsMartinLofRandomFor μ ω ∧
        Filter.Tendsto (prefixProp ω) Filter.atTop (nhds (p : ℝ)) ∧
        Filter.Tendsto
          (fun m : ℕ ↦ (Computability.prefixComplexity (Computability.prefixWord ω m) : ℝ) / m)
          Filter.atTop (nhds (InformationTheory.binEntropyBase2 (p : ℝ))) ∧
        Filter.Tendsto (fun m : ℕ ↦ adjustedComplexity (Computability.prefixWord ω m) / m)
          Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun m : ℕ ↦ normalizedRatio (Computability.prefixWord ω m))
          Filter.atTop (nhds 1) := by
  let p₁ : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let p₂ : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  let μ : Measure (ℕ → Bool) :=
    (2 : ℝ≥0∞)⁻¹ • ProbabilityTheory.bernoulliHomMeasure ℕ p₁ +
      (2 : ℝ≥0∞)⁻¹ • ProbabilityTheory.bernoulliHomMeasure ℕ p₂
  have huniv : μ Set.univ = 1 := by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, MeasureTheory.measure_univ, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hExch : TauCeti.Probability.ExchangeableLaw μ := by
    rw [TauCeti.Probability.exchangeableLaw_iff]; intro π
    have hmeas : Measurable (TauCeti.Probability.permReindex (α := Bool) π) :=
      measurable_pi_iff.mpr fun n ↦ by
        simpa [TauCeti.Probability.permReindex_apply] using measurable_pi_apply (π n)
    rw [show μ = (2 : ℝ≥0∞)⁻¹ • ProbabilityTheory.bernoulliHomMeasure ℕ p₁ +
        (2 : ℝ≥0∞)⁻¹ • ProbabilityTheory.bernoulliHomMeasure ℕ p₂ from rfl,
      Measure.map_add _ _ hmeas, Measure.map_smul _ hmeas.aemeasurable,
      Measure.map_smul _ hmeas.aemeasurable,
      (exchangeableLaw_bernoulliHomMeasure p₁).map_permReindex π,
      (exchangeableLaw_bernoulliHomMeasure p₂).map_permReindex π]
  have hNotBern : ∀ q : unitInterval, μ ≠ ProbabilityTheory.bernoulliHomMeasure ℕ q := by
    intro q hEq
    have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hmix (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal a + (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal b =
          ENNReal.ofReal ((a + b) / 2) := by
      rw [hhalf, ← mul_add, ← ENNReal.ofReal_add ha hb,
        ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
    have hct1 : ([true] : List Bool).count true = 1 := rfl
    have hcf1 : ([true] : List Bool).count false = 0 := rfl
    have hct2 : ([true, true] : List Bool).count true = 2 := rfl
    have hcf2 : ([true, true] : List Bool).count false = 0 := rfl
    have h1 := congr_arg (fun ν : Measure (ℕ → Bool) ↦ ν (PiNat.wordCylinder [true])) hEq
    have h2 := congr_arg (fun ν : Measure (ℕ → Bool) ↦ ν (PiNat.wordCylinder [true, true])) hEq
    simp only [μ, add_apply, smul_apply, smul_eq_mul, bernoulliHomMeasure_wordCylinder,
      hct1, hcf1, hct2, hcf2, pow_zero, mul_one, pow_one] at h1 h2
    rw [hmix _ _ p₁.2.1 p₂.2.1,
      ENNReal.ofReal_eq_ofReal_iff (by linarith [p₁.2.1, p₂.2.1]) q.2.1] at h1
    rw [hmix _ _ (pow_nonneg p₁.2.1 2) (pow_nonneg p₂.2.1 2),
      ENNReal.ofReal_eq_ofReal_iff (by positivity) (pow_nonneg q.2.1 2)] at h2
    norm_num [p₁, p₂] at h1 h2; nlinarith
  obtain ⟨ω, hω₁⟩ := exists_isMartinLofRandomFor (ProbabilityTheory.bernoulliHomMeasure ℕ p₁)
  obtain ⟨hKA, hR, _⟩ := bernoulli_main_theorem p₁ (by norm_num [p₁]) (by norm_num [p₁]) hω₁
  exact ⟨μ, ω, p₁, ⟨huniv⟩, hExch, hNotBern, by norm_num [p₁], by norm_num [p₁],
    isMartinLofRandomFor_of_two_inv_smul_add hω₁, tendsto_prefixProp_of_bernoulli p₁ hω₁,
    bernoulli_tendsto_prefixComplexity_div p₁ hω₁, hKA, hR⟩

end NonVacuityWitnesses

end Papers.arxiv_2512_21193

end
