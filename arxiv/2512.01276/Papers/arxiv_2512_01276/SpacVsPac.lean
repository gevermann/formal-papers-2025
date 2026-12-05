module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "Samplability makes learning easier", arXiv:2512.01276,
   https://arxiv.org/abs/2512.01276. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Complexity
public import Papers.arxiv_2512_01276.Defs

import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_01276.Prelims
import Papers.arxiv_2512_01276.Shattering

/-!
# Statistical Separation Between Samplable PAC and Standard PAC (`arXiv:2512.01276`)

This module formalizes Section 4 (`SPAC-v-PAC.tex`) and the corresponding headline results of
`Intro.tex` from *"Samplability makes learning easier"* (`arXiv:2512.01276`):

- `claim_fully_random_misses` (`SPAC-v-PAC.tex:25-33`):
  a `δ`-biased random set `H ⊆ {0, 1}^n` is `(ε, k)`-hit by any fixed distribution `D` with
  probability at most `exp(-k ε / 6)` whenever `ε ≥ 2 δ`.
- `prop_discrete_eps` (`SPAC-v-PAC.tex:93-98`): discretizing `ε` to
  dyadic values `2^{-i}`.
- `lem_non_explicit_intro` (`SPAC-v-PAC.tex:118`, `Intro.tex:251-258`): existence of a `δ`-dense
  set `H ⊆ {0, 1}^n` that
  `(ε, O((s log s)/ε))`-evades all size-`s` distributions simultaneously for all `s ≥ n` and
  `ε ≥ 2 δ`.
- `lem_evasiveness_implies_learnability` (`SPAC-v-PAC.tex:204-227`, `Intro.tex:259-265`): if `H`
  `(ε, k)`-evades size-`s`
  distributions, then `memorizeLearner` learns `C_H` over all size-`s` distributions with
  `O(k / ε)` samples and DNF hypothesis circuit size `O(n k / ε)`.
- `thm_statistical_formal` (`Intro.tex:272-279`, `SPAC-v-PAC.tex:242-248`) and
  `thm_statistical_intro` (`Intro.tex:89-99`).
-/

public section

namespace Papers.arxiv_2512_01276

open Cslib Cslib.Circuits Cslib.Probability
open Cslib.MachineLearning.PACLearning
open scoped BigOperators NNReal ENNReal

/-! ### Bernoulli random subsets and Claim `claim:fully-random misses` -/

/-- A single Bernoulli coin flip with bias `δ ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal δ else ENNReal.ofReal (1 - δ)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1),
      add_sub_cancel, ENNReal.ofReal_one])

/-- Pointwise mass of `bernoulliPMF`. -/
theorem bernoulliPMF_apply (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (b : Bool) :
    bernoulliPMF δ h0 h1 b = if b then ENNReal.ofReal δ else ENNReal.ofReal (1 - δ) := by rfl

/-- `bernoulliPMF δ` outputs `true` with probability `δ`. -/
@[simp]
theorem bernoulliPMF_true_toReal (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (bernoulliPMF δ h0 h1 true).toReal = δ := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal h0]

/-- `bernoulliPMF δ` outputs `false` with probability `1 - δ`. -/
@[simp]
theorem bernoulliPMF_false_toReal (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (bernoulliPMF δ h0 h1 false).toReal = 1 - δ := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]

/-- Product distribution on `BitString n → Bool` selecting each point independently with
probability `δ`. -/
noncomputable def bernoulliSetDist (n : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    PMF (BitString n → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : BitString n => bernoulliPMF δ h0 h1)

/-- `bernoulliSetDist` equals the product PMF of identical `bernoulliPMF` marginals. -/
theorem bernoulliSetDist_eq_pi (n : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    bernoulliSetDist n δ h0 h1 =
      Cslib.Probability.PMF.pi (fun _ : BitString n => bernoulliPMF δ h0 h1) := by rfl

/-- The finite subset `{x | ω x = true}` encoded by an indicator `ω : BitString n → Bool`. -/
def setOfIndicator {n : ℕ} (ω : BitString n → Bool) : Finset (BitString n) :=
  Finset.univ.filter fun x => ω x = true

/-- Membership in `setOfIndicator ω`. -/
@[simp]
theorem mem_setOfIndicator {n : ℕ} {ω : BitString n → Bool} {x : BitString n} :
    x ∈ setOfIndicator ω ↔ ω x = true := by
  simp [setOfIndicator]

/-- Cardinality of `setOfIndicator ω`. -/
theorem card_setOfIndicator {n : ℕ} (ω : BitString n → Bool) :
    (setOfIndicator ω).card = (Finset.univ.filter fun x : BitString n => ω x = true).card := by
  rfl

/-- Parametric form of `claim_fully_random_misses`: for any `D`, `0 < δ ≤ 1`, `δ < ε`, and `k`,
the probability that `D` `(ε, k)`-hits a `δ`-biased random set is at most
`exp(-((ε - δ)^2 / (ε + δ)) * k)`. -/
theorem claim_fully_random_misses_general {n : ℕ} (D : PMF (BitString n)) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδε : δ < ε) (k : ℕ) :
    ((bernoulliSetDist n δ hδ0.le hδ1).toOuterMeasure
        {ω | EpsKHit D (setOfIndicator ω) ε k}).toReal ≤
      Real.exp (-((ε - δ) ^ 2 / (ε + δ) * (k : ℝ))) := by
  classical
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
  -- Let `T` be the set of points with `D(x) > 1 / k`; then `|T| ≤ k`.
  let T : Finset (BitString n) := Finset.univ.filter fun x => (1 : ℝ) / (k : ℝ) < (D x).toReal
  have hT_card : T.card ≤ k := by
    by_cases hTe : T = ∅
    · simp [hTe]
    · have hsum_gt : (T.card : ℝ) * ((1 : ℝ) / (k : ℝ)) < probOfSet D T := by
        rw [probOfSet_eq_sum, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hTe)
          fun x hx => (Finset.mem_filter.mp hx).2
      have hle1 : probOfSet D T ≤ 1 := probOfSet_le_one D T
      have hlt : (T.card : ℝ) < (k : ℝ) := by
        have := hsum_gt.trans_le hle1
        rw [mul_one_div, div_lt_one hk_pos] at this
        exact this
      exact (Nat.cast_lt (α := ℝ).mp hlt).le
  -- Define `[0, 1]`-valued score `k * D(x) * 1[x ∉ T ∧ ω x = true]`.
  let score (x : BitString n) (b : Bool) : ℝ :=
    if b then (if x ∉ T then (k : ℝ) * (D x).toReal else 0) else 0
  have hscore_Icc : ∀ x b, b ∈ (bernoulliPMF δ hδ0.le hδ1).support →
      score x b ∈ Set.Icc (0 : ℝ) 1 := by
    intro x b _
    dsimp only [score]
    by_cases hb : b = true
    · rw [ite_eq_left hb]
      by_cases hxT : x ∉ T
      · rw [ite_eq_left hxT]
        refine ⟨mul_nonneg hk_pos.le ENNReal.toReal_nonneg, ?_⟩
        have hDx : (D x).toReal ≤ 1 / (k : ℝ) := by
          by_contra hlt
          push Not at hlt
          exact hxT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        calc (k : ℝ) * (D x).toReal ≤ (k : ℝ) * (1 / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hDx hk_pos.le
          _ = 1 := mul_one_div_cancel hk_pos.ne'
      · rw [ite_eq_right hxT]
        exact ⟨le_rfl, zero_le_one⟩
    · rw [ite_eq_right hb]
      exact ⟨le_rfl, zero_le_one⟩
  have hmean_le :
      ∑ x : BitString n, ∑ b : Bool,
        (bernoulliPMF δ hδ0.le hδ1 b).toReal * score x b ≤ (k : ℝ) * δ := by
    have hinner (x : BitString n) :
        ∑ b : Bool, (bernoulliPMF δ hδ0.le hδ1 b).toReal * score x b ≤
        δ * ((k : ℝ) * (D x).toReal) := by
      rw [Fintype.sum_bool]
      simp only [score, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero,
        bernoulliPMF_true_toReal]
      by_cases hxT : x ∉ T
      · rw [ite_eq_left hxT]
      · rw [ite_eq_right hxT, mul_zero]; positivity
    calc ∑ x : BitString n, ∑ b : Bool, (bernoulliPMF δ hδ0.le hδ1 b).toReal * score x b
        ≤ ∑ x : BitString n, δ * ((k : ℝ) * (D x).toReal) :=
          Finset.sum_le_sum fun x _ => hinner x
      _ = δ * (k : ℝ) * ∑ x : BitString n, (D x).toReal := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]
      _ = (k : ℝ) * δ := by
          rw [Cslib.Probability.PMF.sum_toReal]; ring
  set γ : ℝ := (ε - δ) / δ
  have hγ_nonneg : 0 ≤ γ := div_nonneg (sub_nonneg.mpr hδε.le) hδ0.le
  have hthresh : (1 + γ) * ((k : ℝ) * δ) = (k : ℝ) * ε := by
    dsimp only [γ]
    field_simp [hδ0.ne']
    ring
  have hsub : {ω : BitString n → Bool | EpsKHit D (setOfIndicator ω) ε k} ⊆
      {ω | (1 + γ) * ((k : ℝ) * δ) ≤ ∑ x : BitString n, score x (ω x)} := by
    intro ω hω
    change (1 + γ) * ((k : ℝ) * δ) ≤ _
    rw [hthresh]
    have hhit : ε ≤ probOfSet D (setOfIndicator ω \ T) := hω T hT_card
    have hsum_eq :
        ∑ x : BitString n, score x (ω x) = (k : ℝ) * probOfSet D (setOfIndicator ω \ T) := by
      rw [probOfSet_eq_sum, Finset.mul_sum]
      have hfilter :
          ∑ x ∈ setOfIndicator ω \ T, (k : ℝ) * (D x).toReal =
          ∑ x : BitString n, if x ∈ setOfIndicator ω \ T then (k : ℝ) * (D x).toReal else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hfilter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [score, setOfIndicator, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases h1 : ω x = true <;> by_cases h2 : x ∉ T <;> simp [h1, h2]
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left hhit hk_pos.le
  have hch := chernoff_upper (fun _ : BitString n => bernoulliPMF δ hδ0.le hδ1)
    score hscore_Icc hmean_le hγ_nonneg
  have hexp_eq : γ ^ 2 * ((k : ℝ) * δ) / (2 + γ) = (ε - δ) ^ 2 / (ε + δ) * (k : ℝ) := by
    dsimp only [γ]
    have hεδ : (0 : ℝ) < ε + δ := by linarith
    have h2γ : (0 : ℝ) < 2 + (ε - δ) / δ := by
      rw [show (2 : ℝ) + (ε - δ) / δ = (ε + δ) / δ by field_simp [hδ0.ne']; ring]
      exact div_pos hεδ hδ0
    field_simp [hδ0.ne', hεδ.ne', h2γ.ne']
    ring
  rw [hexp_eq] at hch
  exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans hch

/-- **Claim `claim:fully-random misses`** (`SPAC-v-PAC.tex:25-33`): for any distribution `D` over
`{0, 1}^n`, `δ ∈ (0, 1]`, `ε ≥ 2 δ`, and `k : ℕ`, a `δ`-biased random set `H` is `(ε, k)`-hit by
`D` with probability at most `exp(-k ε / 6)`. -/
theorem claim_fully_random_misses {n : ℕ} (D : PMF (BitString n)) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h2δ : 2 * δ ≤ ε) (k : ℕ) :
    ((bernoulliSetDist n δ hδ0.le hδ1).toOuterMeasure
        {ω | EpsKHit D (setOfIndicator ω) ε k}).toReal ≤
      Real.exp (-((k : ℝ) * ε / 6)) := by
  refine (claim_fully_random_misses_general D hδ0 hδ1 (by linarith) k).trans ?_
  rw [Real.exp_le_exp, neg_le_neg_iff]
  have hε_pos : 0 < ε := by linarith
  have hεδ : 0 < ε + δ := by linarith
  have hfrac : ε / 6 ≤ (ε - δ) ^ 2 / (ε + δ) := by
    rw [div_le_div_iff₀ (by norm_num) hεδ]
    nlinarith
  calc (k : ℝ) * ε / 6 = (ε / 6) * (k : ℝ) := by ring
    _ ≤ (ε - δ) ^ 2 / (ε + δ) * (k : ℝ) := mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg k)

/-! ### Proposition `prop:discrete_eps` (`SPAC-v-PAC.tex:93-98`) -/

/-- **Proposition `prop:discrete_eps`** (`SPAC-v-PAC.tex:93-98`): if `2^{-n} ≤ ε ≤ 1` and `D`
`(ε, ⌈2 C / ε⌉₊)`-hits `H`, then there exists `i ∈ {0, ..., n}` with `2^{-i} ≤ ε ≤ 2 * 2^{-i}`
such that `D` `(2^{-i}, ⌈C / 2^{-i}⌉₊)`-hits `H`. -/
theorem prop_discrete_eps {n : ℕ} {D : PMF (BitString n)} {H : Finset (BitString n)}
    {ε C : ℝ} (hε_lo : (2 : ℝ) ^ (-(n : ℤ)) ≤ ε) (hε_hi : ε ≤ 1) (hC : 0 ≤ C)
    (hhit : EpsKHit D H ε ⌈2 * C / ε⌉₊) :
    ∃ i : Fin (n + 1),
      (2 : ℝ) ^ (-(i.1 : ℤ)) ≤ ε ∧ ε ≤ 2 * (2 : ℝ) ^ (-(i.1 : ℤ)) ∧
      EpsKHit D H ((2 : ℝ) ^ (-(i.1 : ℤ))) ⌈C / (2 : ℝ) ^ (-(i.1 : ℤ))⌉₊ := by
  have hex : ∃ i : ℕ, i ≤ n ∧ (2 : ℝ) ^ (-(i : ℤ)) ≤ ε := ⟨n, le_rfl, hε_lo⟩
  classical
  let i := Nat.find hex
  have hi_spec : i ≤ n ∧ (2 : ℝ) ^ (-(i : ℤ)) ≤ ε := Nat.find_spec hex
  have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ (-(i : ℤ)) := by positivity
  have hε_pos : 0 < ε := h2i_pos.trans_le hi_spec.2
  have hi_upper : ε ≤ 2 * (2 : ℝ) ^ (-(i : ℤ)) := by
    by_cases hi0 : i = 0
    · simp [hi0]; linarith
    · have hlt : i - 1 < i := Nat.sub_lt (Nat.pos_of_ne_zero hi0) zero_lt_one
      have hnot := Nat.find_min hex hlt
      push Not at hnot
      have hgt : ε < (2 : ℝ) ^ (-((i - 1 : ℕ) : ℤ)) := hnot (by omega)
      have hpow : (2 : ℝ) ^ (-((i - 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-(i : ℤ)) := by
        have hsub : -((i - 1 : ℕ) : ℤ) = 1 + -(i : ℤ) := by omega
        rw [hsub, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      linarith
  refine ⟨⟨i, Nat.lt_succ_of_le hi_spec.1⟩, hi_spec.2, hi_upper, ?_⟩
  have hk_le : ⌈C / (2 : ℝ) ^ (-(i : ℤ))⌉₊ ≤ ⌈2 * C / ε⌉₊ := by
    refine Nat.ceil_mono ?_
    rw [div_le_div_iff₀ h2i_pos hε_pos]
    calc C * ε ≤ C * (2 * (2 : ℝ) ^ (-(i : ℤ))) := mul_le_mul_of_nonneg_left hi_upper hC
      _ = 2 * C * (2 : ℝ) ^ (-(i : ℤ)) := by ring
  exact hhit.anti hi_spec.2 hk_le

/-! ### Lemma `lem:non-explicit intro` (`SPAC-v-PAC.tex:118`, `Intro.tex:251-258`) -/

/-- Upper bound `#{size-s distributions} ≤ exp(10 * s * log (s + 2))` for `1 ≤ n ≤ s`. -/
private theorem ncard_sizeSDistributions_le_exp {n s : ℕ} (hn : 1 ≤ n) (hns : n ≤ s) :
    ({D : PMF (BitString n) | IsSizeSDistribution n s D}.ncard : ℝ) ≤
      Real.exp (10 * (s : ℝ) * Real.log ((s : ℝ) + 2)) := by
  have hcard := (card_sizeSDistributions_le n s).2
  have hs1 : 1 ≤ s := hn.trans hns
  have h5 : 5 ≤ (s + 2) ^ 3 := by
    have : 3 ^ 3 ≤ (s + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have h3sn : 3 * s + n + 1 ≤ (s + 2) ^ 2 := by nlinarith
  have hnat :
      (s + 1) * (5 * (3 * s + n + 1) ^ 2) ^ s * (3 * s + n + 1) ^ n ≤ (s + 2) ^ (10 * s) := by
    have h1 : s + 1 ≤ s + 2 := Nat.le_succ _
    have h2 : 5 * (3 * s + n + 1) ^ 2 ≤ (s + 2) ^ 7 := by
      calc 5 * (3 * s + n + 1) ^ 2
          ≤ (s + 2) ^ 3 * ((s + 2) ^ 2) ^ 2 :=
            Nat.mul_le_mul h5 (Nat.pow_le_pow_left h3sn 2)
        _ = (s + 2) ^ 7 := by ring
    have h3 : (3 * s + n + 1) ^ n ≤ (s + 2) ^ (2 * s) := by
      calc (3 * s + n + 1) ^ n
          ≤ ((s + 2) ^ 2) ^ n := Nat.pow_le_pow_left h3sn n
        _ = (s + 2) ^ (2 * n) := by rw [← pow_mul]
        _ ≤ (s + 2) ^ (2 * s) := Nat.pow_le_pow_right (by omega) (by omega)
    calc (s + 1) * (5 * (3 * s + n + 1) ^ 2) ^ s * (3 * s + n + 1) ^ n
        ≤ (s + 2) ^ 1 * ((s + 2) ^ 7) ^ s * (s + 2) ^ (2 * s) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by rw [pow_one]; exact h1) (Nat.pow_le_pow_left h2 s)) h3
      _ = (s + 2) ^ (1 + 7 * s + 2 * s) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ (s + 2) ^ (10 * s) := Nat.pow_le_pow_right (by omega) (by omega)
  have hreal : ({D : PMF (BitString n) | IsSizeSDistribution n s D}.ncard : ℝ) ≤
      ((s : ℝ) + 2) ^ (10 * s) := by
    have hle := hcard.trans hnat
    exact_mod_cast hle
  refine hreal.trans_eq ?_
  have hs2 : (0 : ℝ) < (s : ℝ) + 2 := by positivity
  rw [show (10 : ℝ) * (s : ℝ) * Real.log ((s : ℝ) + 2) =
      ((10 * s : ℕ) : ℝ) * Real.log ((s : ℝ) + 2) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log hs2]

/-- Telescoping bound `∑_{s=1}^∞ 1 / (s + 2)^2 ≤ 1 / 2` in `ℝ≥0∞`. -/
private theorem tsum_inv_add_two_sq_le :
    (∑' s : ℕ, ENNReal.ofReal ((((s + 1 : ℕ) : ℝ) + 2) ^ 2)⁻¹) ≤ ENNReal.ofReal (1 / 2) := by
  have hterm (s : ℕ) :
      ((((s + 1 : ℕ) : ℝ) + 2) ^ 2)⁻¹ ≤
      (((s + 1 : ℕ) : ℝ) + 1)⁻¹ - (((s + 1 : ℕ) : ℝ) + 2)⁻¹ := by
    have ha : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) + 2 := by positivity
    have hdiff :
        (((s + 1 : ℕ) : ℝ) + 1)⁻¹ - (((s + 1 : ℕ) : ℝ) + 2)⁻¹ =
        ((((s + 1 : ℕ) : ℝ) + 1) * (((s + 1 : ℕ) : ℝ) + 2))⁻¹ := by
      field_simp [ha.ne', hb.ne']
      ring
    rw [hdiff, inv_le_inv₀ (sq_pos_of_pos hb) (mul_pos ha hb)]
    nlinarith
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ s ∈ Finset.range N, ((((s + 1 : ℕ) : ℝ) + 2) ^ 2)⁻¹
      ≤ ∑ s ∈ Finset.range N, ((((s + 1 : ℕ) : ℝ) + 1)⁻¹ - (((s + 1 : ℕ) : ℝ) + 2)⁻¹) :=
        Finset.sum_le_sum fun s _ => hterm s
    _ = (2 : ℝ)⁻¹ - ((N : ℝ) + 2)⁻¹ := by
        have htel := Finset.sum_range_sub' (fun k : ℕ => ((k : ℝ) + 2)⁻¹) N
        convert htel using 2 with s
        · push_cast; ring
        · norm_num
    _ ≤ 1 / 2 := by
        have hnn : (0 : ℝ) ≤ ((N : ℝ) + 2)⁻¹ := by positivity
        linarith

/-- Finite subadditivity of a `MeasureTheory.OuterMeasure`. -/
private theorem outerMeasure_biUnion_finset_le {α ι : Type*} (m : MeasureTheory.OuterMeasure α)
    (S : Finset ι) (f : ι → Set α) :
    m (⋃ i ∈ S, f i) ≤ ∑ i ∈ S, m (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl ih)

/-- Shifting a `tsum` over `ℕ` whose `0`-th term is `0`. -/
private theorem tsum_ite_zero_shift (g : ℕ → ℝ≥0∞) :
    (∑' s : ℕ, if s = 0 then (0 : ℝ≥0∞) else g s) = ∑' s : ℕ, g (s + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  apply le_antisymm
  · refine iSup_le fun N => ?_
    cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero]
      exact le_iSup (fun M => ∑ i ∈ Finset.range M, g (i + 1)) N
  · refine iSup_le fun N => ?_
    have h := le_iSup
      (fun M => ∑ i ∈ Finset.range M, if i = 0 then (0 : ℝ≥0∞) else g i) (N + 1)
    rw [Finset.sum_range_succ'] at h
    simpa only [↓reduceIte, add_zero, Nat.succ_ne_zero] using h

/-- **Lemma `lem:non-explicit intro`** (`SPAC-v-PAC.tex:118`, `Intro.tex:251-258`):
for every `n ≥ 1` and `δ ∈ [2^{-n}, 1/2]`, there exists a `δ`-dense set `H ⊆ {0, 1}^n` that
`(ε, ⌈600 * s * log(s + 2) / ε⌉₊)`-evades all size-`s` distributions simultaneously for all
`s ≥ n` and all `ε ≥ 2 δ`. -/
theorem lem_non_explicit_intro {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ_lo : (2 : ℝ) ^ (-(n : ℤ)) ≤ δ) (hδ_hi : δ ≤ 1 / 2) :
    ∃ H : Finset (BitString n),
      IsDeltaDense n δ H ∧
      ∀ s : ℕ, n ≤ s → ∀ ε : ℝ, 2 * δ ≤ ε →
        EpsKEvades n H ε ⌈600 * (s : ℝ) * Real.log ((s : ℝ) + 2) / ε⌉₊ s := by
  classical
  -- Use bias `δ' = (4 / 3) * δ ∈ (0, 2 / 3]`, so `ε ≥ 2 δ = (3 / 2) δ'`.
  let δ' : ℝ := (4 / 3 : ℝ) * δ
  have hδ_pos : 0 < δ := (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ))).trans_le hδ_lo
  have hδ'_pos : 0 < δ' := by dsimp only [δ']; positivity
  have hδ'_le1 : δ' ≤ 1 := by dsimp only [δ']; linarith
  let μ := bernoulliSetDist n δ' hδ'_pos.le hδ'_le1
  -- Bad event 1: `|H| < δ * 2^n`.
  let badDense : Set (BitString n → Bool) := {ω | ¬ IsDeltaDense n δ (setOfIndicator ω)}
  have hbadDense : (μ.toOuterMeasure badDense).toReal ≤ 24 / 25 := by
    have hmean :
        δ' * (2 : ℝ) ^ n ≤ ∑ _x : BitString n, ∑ b : Bool,
          (bernoulliPMF δ' hδ'_pos.le hδ'_le1 b).toReal * (if b then (1 : ℝ) else 0) := by
      have hcard : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
      simp [hcard, mul_comm]
    have hsub : badDense ⊆
        {ω | ∑ x : BitString n, (if ω x then (1 : ℝ) else 0) ≤
          (1 - 1 / 4) * (δ' * (2 : ℝ) ^ n)} := by
      intro ω hω
      simp only [badDense, Set.mem_ofPred_eq, isDeltaDense_iff, not_le] at hω
      have hsum : ∑ x : BitString n, (if ω x then (1 : ℝ) else 0) =
          ((setOfIndicator ω).card : ℝ) := by
        rw [setOfIndicator, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        cases ω x <;> simp
      change ∑ x : BitString n, (if ω x then (1 : ℝ) else 0) ≤ _
      rw [hsum]
      have h34 : (1 - 1 / 4 : ℝ) * (δ' * (2 : ℝ) ^ n) = δ * (2 : ℝ) ^ n := by dsimp only [δ']; ring
      linarith
    have hch := chernoff_lower (fun _ : BitString n => bernoulliPMF δ' hδ'_pos.le hδ'_le1)
      (fun _ b => if b then (1 : ℝ) else 0)
      (fun _ b _ => by cases b <;> simp) hmean (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hδ2 : 1 ≤ δ * (2 : ℝ) ^ n := by
      have hmul := mul_le_mul_of_nonneg_right hδ_lo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      have hcancel : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
        rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel,
          zpow_zero]
      linarith
    have hexp_le : Real.exp (-((1 / 4 : ℝ) ^ 2 * (δ' * (2 : ℝ) ^ n) / 2)) ≤ 24 / 25 := by
      have h1 : (1 / 24 : ℝ) ≤ (1 / 4 : ℝ) ^ 2 * (δ' * (2 : ℝ) ^ n) / 2 := by
        dsimp only [δ']; linarith
      have h2 : Real.exp (-(1 / 24 : ℝ)) ≤ 24 / 25 := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        have hlin := Real.add_one_le_exp (1 / 24 : ℝ)
        linarith
      exact (Real.exp_le_exp.mpr (by linarith)).trans h2
    exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans (hch.trans hexp_le)
  -- Bad event 2: for some `s ≥ n` and `j : Option (Fin (n + 1))` representing either
  -- `ε_j = 2 * δ` (`none`) or `ε_j = 2^{-i}` (`some i`) with `2 * δ ≤ ε_j`, some size-`s`
  -- distribution `(ε_j, ⌈300 * s * log(s+2) / ε_j⌉₊)`-hits `H`.
  let epsOf : Option (Fin (n + 1)) → ℝ
    | none => 2 * δ
    | some i => (2 : ℝ) ^ (-(i.1 : ℤ))
  let badAt (s : ℕ) (j : Option (Fin (n + 1))) : Set (BitString n → Bool) :=
    {ω | 2 * δ ≤ epsOf j ∧
      ∃ D : PMF (BitString n), IsSizeSDistribution n s D ∧
        EpsKHit D (setOfIndicator ω) (epsOf j)
          ⌈300 * (s : ℝ) * Real.log ((s : ℝ) + 2) / epsOf j⌉₊}
  let badEvade : Set (BitString n → Bool) :=
    ⋃ s : ℕ, ⋃ (_ : n ≤ s), ⋃ j : Option (Fin (n + 1)), badAt s j
  have hbadAt_le (s : ℕ) (hns : n ≤ s) (j : Option (Fin (n + 1))) :
      (μ.toOuterMeasure (badAt s j)).toReal ≤
        (((s : ℝ) + 2) ^ (10 * s))⁻¹ := by
    by_cases hj2δ : 2 * δ ≤ epsOf j
    · set εj : ℝ := epsOf j
      set kj : ℕ := ⌈300 * (s : ℝ) * Real.log ((s : ℝ) + 2) / εj⌉₊
      have hεj_pos : 0 < εj := by linarith
      have hs1 : 1 ≤ s := hn.trans hns
      have hfin := (card_sizeSDistributions_le n s).1
      let Sdist : Finset (PMF (BitString n)) := hfin.toFinset
      have hsub : badAt s j ⊆ ⋃ D ∈ Sdist, {ω | EpsKHit D (setOfIndicator ω) εj kj} := by
        intro ω hω
        obtain ⟨_, D, hDs, hhit⟩ := hω
        exact Set.mem_biUnion (hfin.mem_toFinset.mpr hDs) hhit
      have hunion_le :
          (μ.toOuterMeasure (badAt s j)).toReal ≤
          ∑ D ∈ Sdist, (μ.toOuterMeasure {ω | EpsKHit D (setOfIndicator ω) εj kj}).toReal := by
        have h1 : μ.toOuterMeasure (badAt s j) ≤
            ∑ D ∈ Sdist, μ.toOuterMeasure {ω | EpsKHit D (setOfIndicator ω) εj kj} :=
          (μ.toOuterMeasure.mono hsub).trans (outerMeasure_biUnion_finset_le _ _ _)
        have h2 := ENNReal.toReal_mono
          (ENNReal.sum_ne_top.mpr fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) h1
        rwa [ENNReal.toReal_sum fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _] at h2
      have hsingle (D : PMF (BitString n)) :
          (μ.toOuterMeasure {ω | EpsKHit D (setOfIndicator ω) εj kj}).toReal ≤
          Real.exp (-(20 * (s : ℝ) * Real.log ((s : ℝ) + 2))) := by
        have hδ'εj : δ' < εj := by dsimp only [δ']; linarith
        refine (claim_fully_random_misses_general D hδ'_pos hδ'_le1 hδ'εj kj).trans ?_
        rw [Real.exp_le_exp, neg_le_neg_iff]
        have hfrac : εj / 15 ≤ (εj - δ') ^ 2 / (εj + δ') := by
          have h32 : (3 / 2 : ℝ) * δ' ≤ εj := by dsimp only [δ']; linarith
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]
          nlinarith
        have hkj_ge : 300 * (s : ℝ) * Real.log ((s : ℝ) + 2) ≤ (kj : ℝ) * εj := by
          have := Nat.le_ceil (300 * (s : ℝ) * Real.log ((s : ℝ) + 2) / εj)
          rwa [div_le_iff₀ hεj_pos] at this
        calc 20 * (s : ℝ) * Real.log ((s : ℝ) + 2)
            = (300 * (s : ℝ) * Real.log ((s : ℝ) + 2)) / 15 := by ring
          _ ≤ ((kj : ℝ) * εj) / 15 := by linarith
          _ = (εj / 15) * (kj : ℝ) := by ring
          _ ≤ (εj - δ') ^ 2 / (εj + δ') * (kj : ℝ) :=
              mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
      have hSdist_card : (Sdist.card : ℝ) ≤ Real.exp (10 * (s : ℝ) * Real.log ((s : ℝ) + 2)) := by
        have heq : Sdist.card = {D : PMF (BitString n) | IsSizeSDistribution n s D}.ncard := by
          rw [Set.ncard_eq_toFinset_card _ hfin]
        rw [heq]
        exact ncard_sizeSDistributions_le_exp hn hns
      calc (μ.toOuterMeasure (badAt s j)).toReal
          ≤ ∑ _D ∈ Sdist, Real.exp (-(20 * (s : ℝ) * Real.log ((s : ℝ) + 2))) :=
            hunion_le.trans (Finset.sum_le_sum fun D _ => hsingle D)
        _ = (Sdist.card : ℝ) * Real.exp (-(20 * (s : ℝ) * Real.log ((s : ℝ) + 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.exp (10 * (s : ℝ) * Real.log ((s : ℝ) + 2)) *
              Real.exp (-(20 * (s : ℝ) * Real.log ((s : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_right hSdist_card (Real.exp_pos _).le
        _ = Real.exp (-(10 * (s : ℝ) * Real.log ((s : ℝ) + 2))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = (((s : ℝ) + 2) ^ (10 * s))⁻¹ := by
            have hs2 : (0 : ℝ) < (s : ℝ) + 2 := by positivity
            rw [Real.exp_neg, show (10 : ℝ) * (s : ℝ) * Real.log ((s : ℝ) + 2) =
                ((10 * s : ℕ) : ℝ) * Real.log ((s : ℝ) + 2) by push_cast; ring,
              Real.exp_nat_mul, Real.exp_log hs2]
    · have hempty : badAt s j = ∅ := by
        ext ω; simp [badAt, hj2δ]
      rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity
  -- Union bound over all `s ≥ n` and `j : Option (Fin (n + 1))` in `ℝ≥0∞`.
  have hbadEvade : μ.toOuterMeasure badEvade ≤ ENNReal.ofReal (1 / 100) := by
    have hstep1 : μ.toOuterMeasure badEvade ≤
        ∑' s : ℕ, μ.toOuterMeasure (⋃ (_ : n ≤ s), ⋃ j : Option (Fin (n + 1)), badAt s j) :=
      MeasureTheory.measure_iUnion_le _
    refine hstep1.trans ?_
    have hterm_le (s : ℕ) :
        μ.toOuterMeasure (⋃ (_ : n ≤ s), ⋃ j : Option (Fin (n + 1)), badAt s j) ≤
        if s = 0 then 0 else ENNReal.ofReal ((1 / 50 : ℝ) * (((s : ℝ) + 2) ^ 2)⁻¹) := by
      by_cases hns : n ≤ s
      · have hs1 : 1 ≤ s := hn.trans hns
        have hs0 : s ≠ 0 := by omega
        rw [ite_eq_right hs0]
        have hfinU :
            μ.toOuterMeasure (⋃ (_ : n ≤ s), ⋃ j : Option (Fin (n + 1)), badAt s j) ≤
            ∑ j : Option (Fin (n + 1)), μ.toOuterMeasure (badAt s j) := by
          have hsub : (⋃ (_ : n ≤ s), ⋃ j : Option (Fin (n + 1)), badAt s j) ⊆
              ⋃ j ∈ (Finset.univ : Finset (Option (Fin (n + 1)))), badAt s j := by
            intro ω hω
            simp only [Set.mem_iUnion, exists_prop] at hω ⊢
            obtain ⟨_, j, hj⟩ := hω
            exact ⟨j, Finset.mem_univ j, hj⟩
          exact (μ.toOuterMeasure.mono hsub).trans (outerMeasure_biUnion_finset_le _ _ _)
        refine hfinU.trans ?_
        have hsum_le :
            ∑ j : Option (Fin (n + 1)), μ.toOuterMeasure (badAt s j) ≤
            ∑ _j : Option (Fin (n + 1)), ENNReal.ofReal ((((s : ℝ) + 2) ^ (10 * s))⁻¹) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (hbadAt_le s hns j)
        refine hsum_le.trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hs2 : (3 : ℝ) ≤ (s : ℝ) + 2 := by
          have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
          linarith
        have hn2_le : ((n + 1 + 1 : ℕ) : ℝ) ≤ (s : ℝ) + 2 := by
          have : n + 1 + 1 ≤ s + 2 := by omega
          exact_mod_cast this
        have hpow_ge : 50 * ((s : ℝ) + 2) ^ 3 ≤ ((s : ℝ) + 2) ^ (10 * s) := by
          have h7 : (50 : ℝ) ≤ ((s : ℝ) + 2) ^ 7 := by
            calc (50 : ℝ) ≤ 3 ^ 7 := by norm_num
              _ ≤ ((s : ℝ) + 2) ^ 7 := pow_le_pow_left₀ (by norm_num) hs2 7
          have h10 : ((s : ℝ) + 2) ^ 10 ≤ ((s : ℝ) + 2) ^ (10 * s) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          calc 50 * ((s : ℝ) + 2) ^ 3
              ≤ ((s : ℝ) + 2) ^ 7 * ((s : ℝ) + 2) ^ 3 :=
                mul_le_mul_of_nonneg_right h7 (by positivity)
            _ = ((s : ℝ) + 2) ^ 10 := by ring
            _ ≤ ((s : ℝ) + 2) ^ (10 * s) := h10
        have hpos1 : (0 : ℝ) < ((s : ℝ) + 2) ^ (10 * s) := by positivity
        rw [show (1 / 50 : ℝ) * (((s : ℝ) + 2) ^ 2)⁻¹ = (50 * ((s : ℝ) + 2) ^ 2)⁻¹ by
          rw [one_div, ← mul_inv, mul_comm]]
        calc ((n + 1 + 1 : ℕ) : ℝ) * (((s : ℝ) + 2) ^ (10 * s))⁻¹
            ≤ ((s : ℝ) + 2) * (50 * ((s : ℝ) + 2) ^ 3)⁻¹ :=
              mul_le_mul hn2_le ((inv_le_inv₀ hpos1 (by positivity)).mpr hpow_ge)
                (by positivity) (by positivity)
          _ = (50 * ((s : ℝ) + 2) ^ 2)⁻¹ := by
              have hs2ne : ((s : ℝ) + 2) ≠ 0 := by linarith
              field_simp [hs2ne]
      · have hempty : (⋃ (_ : n ≤ s), ⋃ j : Option (Fin (n + 1)), badAt s j) = ∅ := by
          ext ω; simp [hns]
        rw [hempty, MeasureTheory.measure_empty]
        exact zero_le
    calc ∑' s : ℕ, μ.toOuterMeasure (⋃ (_ : n ≤ s), ⋃ j : Option (Fin (n + 1)), badAt s j)
        ≤ ∑' s : ℕ, (if s = 0 then (0 : ℝ≥0∞) else
            ENNReal.ofReal ((1 / 50 : ℝ) * (((s : ℝ) + 2) ^ 2)⁻¹)) :=
          tsum_le_tsum hterm_le
      _ = ∑' s : ℕ, ENNReal.ofReal ((1 / 50 : ℝ) * ((((s + 1 : ℕ) : ℝ) + 2) ^ 2)⁻¹) :=
          tsum_ite_zero_shift (fun s => ENNReal.ofReal ((1 / 50 : ℝ) * (((s : ℝ) + 2) ^ 2)⁻¹))
      _ = ENNReal.ofReal (1 / 50) * ∑' s : ℕ, ENNReal.ofReal ((((s + 1 : ℕ) : ℝ) + 2) ^ 2)⁻¹ := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun s => ?_
          rw [ENNReal.ofReal_mul (by norm_num)]
      _ ≤ ENNReal.ofReal (1 / 50) * ENNReal.ofReal (1 / 2) := by
          gcongr
          exact tsum_inv_add_two_sq_le
      _ = ENNReal.ofReal (1 / 100) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have htot_lt : (μ.toOuterMeasure (badDense ∪ badEvade)).toReal < 1 := by
    have hunion : (μ.toOuterMeasure (badDense ∪ badEvade)).toReal ≤
        (μ.toOuterMeasure badDense).toReal + (μ.toOuterMeasure badEvade).toReal :=
      ENNReal.toReal_le_add (MeasureTheory.measure_union_le _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    have hev : (μ.toOuterMeasure badEvade).toReal ≤ 1 / 100 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbadEvade).trans_eq
        (ENNReal.toReal_ofReal (by norm_num))
    linarith
  have hex_good : ∃ ω : BitString n → Bool, ω ∉ badDense ∪ badEvade := by
    by_contra hall
    push Not at hall
    have huniv : badDense ∪ badEvade = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv] at htot_lt
    have h1 : (μ.toOuterMeasure Set.univ).toReal = 1 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simp [Cslib.Probability.PMF.sum_toReal]
    linarith
  obtain ⟨ω, hω⟩ := hex_good
  have hω_dense : IsDeltaDense n δ (setOfIndicator ω) := by
    by_contra h
    exact hω (Or.inl h)
  have hω_evade : ∀ s : ℕ, n ≤ s → ∀ j : Option (Fin (n + 1)), ω ∉ badAt s j := by
    intro s hns j hj
    exact hω (Or.inr (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hns, Set.mem_iUnion.mpr ⟨j, hj⟩⟩⟩))
  refine ⟨setOfIndicator ω, hω_dense, fun s hns ε hε D hDs => ?_⟩
  by_cases hε1 : 1 < ε
  · exact epsKMiss_of_one_lt D (setOfIndicator ω) hε1 _
  · push Not at hε1
    rw [← not_not (a := EpsKMiss D _ _ _), ← epsKHit_iff_not_epsKMiss]
    intro hhit
    have hs_log_nn : 0 ≤ 300 * (s : ℝ) * Real.log ((s : ℝ) + 2) := by
      have : (1 : ℝ) ≤ (s : ℝ) + 2 := by linarith
      exact mul_nonneg (by positivity) (Real.log_nonneg this)
    have hε_pos : 0 < ε := by linarith
    by_cases h4δ : 4 * δ ≤ ε
    · have hε_lo : (2 : ℝ) ^ (-(n : ℤ)) ≤ ε := by linarith
      have hhit' : EpsKHit D (setOfIndicator ω) ε
          ⌈2 * (300 * (s : ℝ) * Real.log ((s : ℝ) + 2)) / ε⌉₊ := by
        simpa only [show 2 * (300 * (s : ℝ) * Real.log ((s : ℝ) + 2)) =
          600 * (s : ℝ) * Real.log ((s : ℝ) + 2) by ring] using hhit
      obtain ⟨i, hi_le, hi_up, hi_hit⟩ := prop_discrete_eps hε_lo hε1 hs_log_nn hhit'
      have h2δ_le : 2 * δ ≤ epsOf (some i) := by
        change 2 * δ ≤ (2 : ℝ) ^ (-(i.1 : ℤ))
        linarith
      exact hω_evade s hns (some i) ⟨h2δ_le, D, hDs, hi_hit⟩
    · push Not at h4δ
      have hk_le : ⌈300 * (s : ℝ) * Real.log ((s : ℝ) + 2) / (2 * δ)⌉₊ ≤
          ⌈600 * (s : ℝ) * Real.log ((s : ℝ) + 2) / ε⌉₊ := by
        refine Nat.ceil_mono ?_
        rw [div_le_div_iff₀ (by linarith) hε_pos]
        nlinarith
      exact hω_evade s hns none ⟨le_rfl, D, hDs, hhit.anti hε hk_le⟩

/-! ### Lemma `lem:evasiveness implies learnability intro` (`SPAC-v-PAC.tex:204-227`) -/

/-- Expected error of `memorizeLearner n m` on `restrictFn H f` when `D` `(ε, k)`-misses `H`
(`SPAC-v-PAC.tex:209-225`). -/
theorem expectedError_memorizeLearner_le {n m k : ℕ} (hm : 1 ≤ m) {D : PMF (BitString n)}
    {H : Finset (BitString n)} {ε : ℝ} (hmiss : EpsKMiss D H ε k) (f : BooleanFunction n) :
    expectedError (detToRPACLearner (memorizeLearner n m)) D (restrictFn H f) ≤
      ε + (k : ℝ) / (Real.exp 1 * (m : ℝ)) := by
  classical
  obtain ⟨Hstar, hHstar_card, hHstar_prob⟩ := hmiss
  -- Express `expectedError` as an expectation over `xs ~ iid D m`.
  have hexp_eq :
      expectedError (detToRPACLearner (memorizeLearner n m)) D (restrictFn H f) =
      ∑ xs : Fin m → BitString n, ((Cslib.Probability.PMF.iid D m) xs).toReal *
        trueError D (restrictFn H f) (memorizeLearner n m (fun i => (xs i,
          restrictFn H f (xs i)))) := by
    rw [expectedError_eq_sum, labeledSampleDist_eq_map, PMF.bind_map]
    have hcomp :
        (detToRPACLearner (memorizeLearner n m) ∘
          fun (xs : Fin m → BitString n) i => (xs i, restrictFn H f (xs i))) =
        PMF.pure ∘ fun (xs : Fin m → BitString n) =>
          memorizeLearner n m (fun i => (xs i, restrictFn H f (xs i))) :=
      funext fun xs => detToRPACLearner_apply _ _
    rw [hcomp, PMF.bind_pure_comp, Cslib.Probability.PMF.sum_map_mul]
  rw [hexp_eq]
  -- Pointwise bound: `memorizeLearner` only errs on `x ∈ H` not in `xs`.
  have hpt (xs : Fin m → BitString n) :
      trueError D (restrictFn H f) (memorizeLearner n m (fun i => (xs i, restrictFn H f (xs i)))) ≤
      ∑ x ∈ H, (D x).toReal * (if ∀ i : Fin m, xs i ≠ x then (1 : ℝ) else 0) := by
    rw [trueError_eq_sum]
    have hsub :
        ∑ x : BitString n,
          (if restrictFn H f x ≠ memorizeLearner n m (fun i => (xs i, restrictFn H f (xs i))) x
            then (D x).toReal else 0) ≤
        ∑ x : BitString n,
          (if x ∈ H ∧ ∀ i : Fin m, xs i ≠ x then (D x).toReal else 0) := by
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        apply h1
        by_cases hxH : x ∈ H
        · have hex : ∃ i : Fin m, xs i = x := by
            by_contra hall
            push Not at hall
            exact h2 ⟨hxH, hall⟩
          obtain ⟨i, rfl⟩ := hex
          exact (memorizeLearner_eq_of_mem (f := restrictFn H f) (xs := xs) (i := i)).symm
        · rw [restrictFn_of_notMem hxH]
          by_cases hex : ∃ i : Fin m, xs i = x
          · obtain ⟨i, rfl⟩ := hex
            rw [memorizeLearner_eq_of_mem (f := restrictFn H f) (xs := xs) (i := i),
              restrictFn_of_notMem hxH]
          · push Not at hex
            exact (memorizeLearner_eq_false_of_notMem hex).symm
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    refine hsub.trans_eq ?_
    rw [← Finset.sum_filter]
    have hcongr :
        ∑ x ∈ Finset.univ.filter (fun x : BitString n => x ∈ H ∧ ∀ i : Fin m, xs i ≠ x),
          (D x).toReal =
        ∑ x ∈ H, if ∀ i : Fin m, xs i ≠ x then (D x).toReal else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp
    rw [hcongr]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  -- Swap sums over `xs` and `x ∈ H`.
  have hswap :
      ∑ xs : Fin m → BitString n, ((Cslib.Probability.PMF.iid D m) xs).toReal *
        ∑ x ∈ H, (D x).toReal * (if ∀ i : Fin m, xs i ≠ x then (1 : ℝ) else 0) =
      ∑ x ∈ H, (D x).toReal * (1 - (D x).toReal) ^ m := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hfactor :
        ∑ xs : Fin m → BitString n,
          ((Cslib.Probability.PMF.iid D m) xs).toReal *
            ((D x).toReal * (if ∀ i : Fin m, xs i ≠ x then (1 : ℝ) else 0)) =
        (D x).toReal *
          ∑ xs : Fin m → BitString n,
            ∏ i : Fin m, (if xs i ≠ x then (D (xs i)).toReal else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xs _ => ?_
      rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
      by_cases hall : ∀ i : Fin m, xs i ≠ x
      · rw [ite_eq_left hall, mul_one, mul_comm]
        congr 1
        exact Finset.prod_congr rfl fun i _ => by simp [hall i]
      · simp only [hall, ↓reduceIte, mul_zero]
        push Not at hall
        obtain ⟨i, hi⟩ := hall
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
    rw [hfactor]
    congr 1
    rw [← Fintype.prod_sum
      (fun (_ : Fin m) (y : BitString n) => if y ≠ x then (D y).toReal else 0)]
    have h1x : ∑ y : BitString n, (if y ≠ x then (D y).toReal else 0) = 1 - (D x).toReal := by
      have htot := Cslib.Probability.PMF.sum_toReal D
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at htot
      have hfilt : ∑ y : BitString n, (if y ≠ x then (D y).toReal else 0) =
          ∑ y ∈ Finset.univ.erase x, (D y).toReal := by
        rw [← Finset.sum_filter]
        congr 1
        ext y
        simp
      linarith
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1x]
  have hsum_le :
      ∑ xs : Fin m → BitString n, ((Cslib.Probability.PMF.iid D m) xs).toReal *
        trueError D (restrictFn H f) (memorizeLearner n m (fun i => (xs i,
          restrictFn H f (xs i)))) ≤
      ∑ x ∈ H, (D x).toReal * (1 - (D x).toReal) ^ m := by
    rw [← hswap]
    exact Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left (hpt xs) ENNReal.toReal_nonneg
  refine hsum_le.trans ?_
  -- Split `H = (H \ Hstar) ∪ (H ∩ Hstar)`.
  have hdisjH : Disjoint (H \ Hstar) (H ∩ Hstar) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  rw [← Finset.sdiff_union_inter H Hstar, Finset.sum_union hdisjH]
  have hpart1 : ∑ x ∈ H \ Hstar, (D x).toReal * (1 - (D x).toReal) ^ m ≤ ε := by
    calc ∑ x ∈ H \ Hstar, (D x).toReal * (1 - (D x).toReal) ^ m
        ≤ ∑ x ∈ H \ Hstar, (D x).toReal * 1 := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact pow_le_one₀ (sub_nonneg.mpr (Cslib.Probability.PMF.toReal_apply_le_one D x))
            (by linarith [ENNReal.toReal_nonneg (a := D x)])
      _ = probOfSet D (H \ Hstar) := by simp [probOfSet_eq_sum]
      _ ≤ ε := hHstar_prob.le
  have hpart2 : ∑ x ∈ H ∩ Hstar, (D x).toReal * (1 - (D x).toReal) ^ m ≤
      (k : ℝ) / (Real.exp 1 * (m : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hterm (x : BitString n) :
        (D x).toReal * (1 - (D x).toReal) ^ m ≤ 1 / (Real.exp 1 * (m : ℝ)) := by
      set p := (D x).toReal
      have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
      have hp1 : p ≤ 1 := Cslib.Probability.PMF.toReal_apply_le_one D x
      have h1 : (1 - p) ^ m ≤ Real.exp (-(p * (m : ℝ))) := by
        have hsub : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
        calc (1 - p) ^ m ≤ (Real.exp (-p)) ^ m := pow_le_pow_left₀ (by linarith) hsub m
          _ = Real.exp (-(p * (m : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h2 : p * (m : ℝ) ≤ Real.exp (p * (m : ℝ) - 1) := by
        linarith [Real.add_one_le_exp (p * (m : ℝ) - 1)]
      have h3 : p * Real.exp (-(p * (m : ℝ))) ≤ 1 / (Real.exp 1 * (m : ℝ)) := by
        rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) hm_pos)]
        calc p * Real.exp (-(p * (m : ℝ))) * (Real.exp 1 * (m : ℝ))
            = (p * (m : ℝ)) * Real.exp (1 - p * (m : ℝ)) := by
              rw [show (1 : ℝ) - p * (m : ℝ) = 1 + -(p * (m : ℝ)) by ring, Real.exp_add]; ring
          _ ≤ Real.exp (p * (m : ℝ) - 1) * Real.exp (1 - p * (m : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, show p * (m : ℝ) - 1 + (1 - p * (m : ℝ)) = 0 by ring,
              Real.exp_zero]
      exact (mul_le_mul_of_nonneg_left h1 hp0).trans h3
    calc ∑ x ∈ H ∩ Hstar, (D x).toReal * (1 - (D x).toReal) ^ m
        ≤ ∑ _x ∈ H ∩ Hstar, (1 / (Real.exp 1 * (m : ℝ))) := Finset.sum_le_sum fun x _ => hterm x
      _ = ((H ∩ Hstar).card : ℝ) / (Real.exp 1 * (m : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (k : ℝ) / (Real.exp 1 * (m : ℝ)) := by
          gcongr
          exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hHstar_card
  linarith

/-- Circuit size of the DNF hypothesis output by `memorizeLearner n m` (`SPAC-v-PAC.tex:207`):
at most `m * (2 * n + 2) + 1` De Morgan gates. -/
theorem complexity_memorizeLearner_le (n m : ℕ) (S : Fin m → BitString n × Bool) :
    complexity Boolean.interpretation (single (memorizeLearner n m S)) ≤ m * (2 * n + 2) + 1 := by
  let posList : List (Fin m) := (List.finRange m).filter fun i => (S i).2
  let dnf : List (List (BooleanFunction n × Bool)) :=
    posList.map fun i => (List.finRange n).map fun j => (fun x : BitString n => x j, (S i).1 j)
  have hsynth := Synthesis.any_all_literal (n := n) (s := inputs n) (D := dnf) (w := n)
    (fun c hc => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      simp)
    (fun c hc l hl => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
      exact ⟨j, rfl⟩)
  have heq : (fun x => dnf.any fun c => c.all fun l => decide (l.1 x = l.2)) =
      memorizeLearner n m S := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [memorizeLearner_apply, decide_eq_true_eq, List.any_eq_true, List.all_eq_true, dnf,
      posList, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    constructor
    · rintro ⟨c, ⟨i, hi, rfl⟩, hall⟩
      refine ⟨i, funext fun j => ?_, hi⟩
      have := hall (fun x => x j, (S i).1 j) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
      simpa using this.symm
    · rintro ⟨i, hix, hi⟩
      refine ⟨(List.finRange n).map fun j => (fun x : BitString n => x j, (S i).1 j),
        ⟨i, hi, rfl⟩, ?_⟩
      intro l hl
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
      simpa using congrFun hix.symm j
  rw [heq] at hsynth
  have hlen : dnf.length ≤ m := by
    dsimp only [dnf, posList]
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  exact (hsynth.mono Set.Subset.rfl Set.Subset.rfl
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)).complexity_le

/-- **Lemma `lem:evasiveness implies learnability intro`** (`SPAC-v-PAC.tex:204-227`,
`Intro.tex:259-265`): if `H` `(ε, k)`-evades size-`s` distributions, then `memorizeLearner`
learns `C_H` over all size-`s` distributions to error `6 * ε` using `m = max 1 ⌈k / ε⌉₊` samples,
with hypothesis circuit size `O(n * k / ε)`. -/
theorem lem_evasiveness_implies_learnability {n k s : ℕ} {H : Finset (BitString n)}
    (C : ConceptClass (BitString n) Bool) {ε : ℝ} (hε : 0 < ε)
    (hev : EpsKEvades n H ε k s) :
    let m := max 1 ⌈(k : ℝ) / ε⌉₊
    PACLearnsSizeS (detToRPACLearner (memorizeLearner n m)) (restrictClass H C) s (6 * ε) ∧
    ∀ S : Fin m → BitString n × Bool,
      complexity Boolean.interpretation (single (memorizeLearner n m S)) ≤ m * (2 * n + 2) + 1 := by
  intro m
  refine ⟨fun D hDs g hg => ?_, complexity_memorizeLearner_le n m⟩
  obtain ⟨f, _, rfl⟩ := mem_restrictClass.mp hg
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hkm : (k : ℝ) ≤ (m : ℝ) * ε := by
    have hceil : (k : ℝ) / ε ≤ (⌈(k : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (⌈(k : ℝ) / ε⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 ⌈(k : ℝ) / ε⌉₊
    exact (div_le_iff₀ hε).mp (hceil.trans hle)
  have hexp := expectedError_memorizeLearner_le hm1 (hev D hDs) f
  have hexp2 : expectedError (detToRPACLearner (memorizeLearner n m)) D (restrictFn H f) ≤
    2 * ε := by
    have h1 : (k : ℝ) / (Real.exp 1 * (m : ℝ)) ≤ ε := by
      rw [div_le_iff₀ (mul_pos (Real.exp_pos 1) hm_pos)]
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    linarith
  -- Markov's inequality on `trueError > 6 * ε`.
  let μout := (labeledSampleDist D (restrictFn H f) m).bind (detToRPACLearner (memorizeLearner n m))
  have hmarkov : (6 * ε) *
      (μout.toOuterMeasure {h | 6 * ε < trueError D (restrictFn H f) h}).toReal ≤
      expectedError (detToRPACLearner (memorizeLearner n m)) D (restrictFn H f) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, expectedError_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    split_ifs with hh
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_of_lt hh) ENNReal.toReal_nonneg
    · rw [mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (trueError_nonneg D _ h)
  have hfail : (μout.toOuterMeasure {h | 6 * ε < trueError D (restrictFn H f) h}).toReal ≤
    1 / 3 := by
    nlinarith
  have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μout
    {h | trueError D (restrictFn H f) h ≤ 6 * ε}
  have hceq : {h : BooleanFunction n | trueError D (restrictFn H f) h ≤ 6 * ε}ᶜ =
      {h : BooleanFunction n | 6 * ε < trueError D (restrictFn H f) h} := by
    ext h; simp
  rw [hceq] at hcomp
  linarith

/-! ### Theorems `thm:statistical formal` & `thm:statistical intro` (`Intro.tex`,
  `SPAC-v-PAC.tex`) -/

/-- **Theorem `thm:statistical formal`** (`Intro.tex:272-279`, `SPAC-v-PAC.tex:242-248`):
for any `n ≥ 1` and `δ ∈ [2^{-n}, 1/2]`, there exists a concept class `C` on `{0, 1}^n` such that:
1. `vcDim C ≥ δ * 2^n` (so distribution-independent PAC learning requires `Ω(δ * 2^n / ε)` samples),
2. for every `s ≥ n` and `ε ≥ 12 * δ`, `C` is learned over all size-`s` distributions to error `ε`
   using `m = max 1 ⌈(⌈3600 * s * log(s + 2) / ε⌉₊ : ℝ) / (ε / 6)⌉₊ = O(s log s / ε^2)` samples
   and DNF hypothesis circuit size `≤ m * (2 * n + 2) + 1 = O(n s log s / ε^2)`. -/
theorem thm_statistical_formal {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ_lo : (2 : ℝ) ^ (-(n : ℤ)) ≤ δ) (hδ_hi : δ ≤ 1 / 2) :
    ∃ C : ConceptClass (BitString n) Bool,
      δ * (2 : ℝ) ^ n ≤ (vcDim C : ℝ) ∧
      (∀ (ε : ℝ) (m : ℕ), 0 < ε → ε ≤ 1 / 8 → 2 ≤ vcDim C →
        (m : ℝ) < ((vcDim C - 1 : ℕ) : ℝ) / (64 * ε) →
        ∀ A : RPACLearner n m, ¬ PACLearns A C ε) ∧
      (∀ s : ℕ, n ≤ s → ∀ ε : ℝ, 12 * δ ≤ ε →
        let k := ⌈600 * (s : ℝ) * Real.log ((s : ℝ) + 2) / (ε / 6)⌉₊
        let m := max 1 ⌈(k : ℝ) / (ε / 6)⌉₊
        PACLearnsSizeS (detToRPACLearner (memorizeLearner n m)) C s ε ∧
        ∀ S : Fin m → BitString n × Bool,
          complexity Boolean.interpretation (single (memorizeLearner n m S)) ≤
            m * (2 * n + 2) + 1) := by
  obtain ⟨H, hdense, hev⟩ := lem_non_explicit_intro hn hδ_lo hδ_hi
  let C := restrictClass H (allBooleanFunctions n)
  have hvc : vcDim C = H.card := vcDim_restrictClass_all H
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [hvc]
    exact isDeltaDense_iff.mp hdense
  · intro ε m hε0 hε8 hvc2 hm A hPAC
    rw [hvc] at hvc2 hm
    obtain ⟨D, _, hno⟩ := fact_shattering (setShatters_restrictClass_all H) hvc2 hε0 hε8 hm
    exact hno A (hPAC D)
  · intro s hns ε hε
    have hδ_pos : 0 < δ := (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ))).trans_le hδ_lo
    have hε6_pos : 0 < ε / 6 := by linarith
    have h2δ : 2 * δ ≤ ε / 6 := by linarith
    have hev' := hev s hns (ε / 6) h2δ
    have hlearn := lem_evasiveness_implies_learnability (allBooleanFunctions n) hε6_pos hev'
    simpa only [show 6 * (ε / 6) = ε by ring] using hlearn

/-- **Theorem `thm:statistical intro`** (`Intro.tex:89-99`): specializing `thm_statistical_formal`
to `δ = 2^{-⌈n/2⌉}` (for `n ≥ 2`), there exists a concept class `C` on `{0, 1}^n` with
`vcDim C ≥ 2^{⌊n/2⌋}` (requiring exponentially many samples in standard PAC) that is learnable
over all size-`s` distributions (`s ≥ n`) to any error `ε ≥ 12 * 2^{-⌈n/2⌉}` using
`O(s log s / ε^2)` samples and DNF circuit size `O(n s log s / ε^2)`. -/
theorem thm_statistical_intro {n : ℕ} (hn : 2 ≤ n) :
    let δ : ℝ := (2 : ℝ) ^ (-(((n + 1) / 2 : ℕ) : ℤ))
    ∃ C : ConceptClass (BitString n) Bool,
      (2 : ℝ) ^ (n / 2) ≤ (vcDim C : ℝ) ∧
      (∀ (ε : ℝ) (m : ℕ), 0 < ε → ε ≤ 1 / 8 → 2 ≤ vcDim C →
        (m : ℝ) < ((vcDim C - 1 : ℕ) : ℝ) / (64 * ε) →
        ∀ A : RPACLearner n m, ¬ PACLearns A C ε) ∧
      (∀ s : ℕ, n ≤ s → ∀ ε : ℝ, 12 * δ ≤ ε →
        let k := ⌈600 * (s : ℝ) * Real.log ((s : ℝ) + 2) / (ε / 6)⌉₊
        let m := max 1 ⌈(k : ℝ) / (ε / 6)⌉₊
        PACLearnsSizeS (detToRPACLearner (memorizeLearner n m)) C s ε ∧
        ∀ S : Fin m → BitString n × Bool,
          complexity Boolean.interpretation (single (memorizeLearner n m S)) ≤
            m * (2 * n + 2) + 1) := by
  intro δ
  have h1 : (n + 1) / 2 ≤ n := by omega
  have h2 : 1 ≤ (n + 1) / 2 := by omega
  have hδ_lo : (2 : ℝ) ^ (-(n : ℤ)) ≤ δ :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hδ_hi : δ ≤ 1 / 2 := by
    have hle : (2 : ℝ) ^ (-(((n + 1) / 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa [δ] using hle
  obtain ⟨C, hvc, hlb, hub⟩ := thm_statistical_formal (by omega : 1 ≤ n) hδ_lo hδ_hi
  refine ⟨C, ?_, hlb, hub⟩
  have hpow : (2 : ℝ) ^ (n / 2) = δ * (2 : ℝ) ^ n := by
    dsimp only [δ]
    rw [← zpow_natCast (2 : ℝ) n, ← zpow_natCast (2 : ℝ) (n / 2),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    omega
  linarith

end Papers.arxiv_2512_01276
