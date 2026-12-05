/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar, "Active
   Nonparametric Two-Sample Testing by Betting on Heterogeneous Data Sources", arXiv:2512.22403,
   https://arxiv.org/abs/2512.22403v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22403.CanonicalSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Statement Counterexamples (Items 1–5)

Provides compiling Lean 4 counterexamples on genuine canonical probability spaces documenting the
first five statement adjustments in `README.md#formalization-notes`. (Item 6 resides in
`Papers/arxiv_2512_22403/AdaptivityCounterexample.lean`, and `exists_joint_activeTwoSample_witness`
resides in `Papers/arxiv_2512_22403/CanonicalSpace.lean`.)

## Main declarations

- `Papers.arxiv_2512_22403.counterexample_ons_sign_flip_and_unit_step`
- `Papers.arxiv_2512_22403.counterexample_bernstein_one_sided_fails_two_sided`
- `Papers.arxiv_2512_22403.counterexample_at_least_logt_fixed_C_fails_large_c1`
- `Papers.arxiv_2512_22403.counterexample_lemma13_goodMean_and_goodSq`
- `Papers.arxiv_2512_22403.counterexample_expected_stopping_time_without_sqrt_regret`

## Source correspondence

- `arXiv:2512.22403` (`arXiv_v0.tex`): `\label{a:ons_betting}`, `\label{le:bernstein}`,
  `\label{le:at_least_logt}`, `\label{le:technical_lemma_for_stopping_time}`, and
  `\label{thm:main_thm}` part 3.

## Formalization notes

Exhibits concrete probability-space counterexamples for Items 1–5 recorded in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_22403

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

section Counterexamples1To5

/-- Counterexample for the ONS update sign and single-step lower bounds:
1. On constant unit outcomes `v ≡ 1` (`v t ∈ [-1, 1]`), subtracting `onsEta * z_t / a_{t+1}`
   (`onsSignFlippedState`) pins the bet at `-1 / 2` for `t ≥ 1` and decays wealth exponentially as
   `(1 / 2) ^ (T - 1)`, whereas gradient ascent (`onsBet`) pins the bet at `1 / 2` and grows wealth
   as `(3 / 2) ^ (T - 1)`.
2. At `T = 1`, `onsWealth (fun _ ↦ 1) 1 = 1` is strictly below `exp (1 / 8 - log 1)`, and
   `onsWealth (fun _ ↦ -1 / 2) 1 = 1` is strictly below the unguarded `(∑ v ^ 2)⁻¹ * exp (...)`
   expression. -/
theorem counterexample_ons_sign_flip_and_unit_step :
    (let v : ℕ → ℝ := fun _ ↦ 1
     let badBet : ℕ → ℝ := fun t ↦ (onsSignFlippedState v t).1
     let badWealth : ℕ → ℝ := fun T ↦ ∏ t ∈ Finset.range T, (1 + badBet t * v t)
     (∀ t, v t ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ t ≥ 1, badBet t = -1 / 2) ∧
       (∀ T ≥ 1, badWealth T = (1 / 2 : ℝ) ^ (T - 1)) ∧ (∀ t ≥ 1, onsBet v t = 1 / 2) ∧
       (∀ T ≥ 1, onsWealth v T = (3 / 2 : ℝ) ^ (T - 1)) ∧
       onsWealth v 1 <
         Real.exp ((1 : ℝ) / 8 * ((∑ t ∈ Finset.range 1, v t) / 1) ^ 2 - Real.log 1)) ∧
    (let v : ℕ → ℝ := fun _ ↦ -1 / 2
     (∀ t, v t ∈ Set.Icc (-1 : ℝ) 1) ∧
       onsWealth v 1 < (∑ t ∈ Finset.range 1, v t ^ 2)⁻¹ *
         Real.exp ((∑ t ∈ Finset.range 1, v t) ^ 2 /
           (4 * (∑ t ∈ Finset.range 1, v t ^ 2 + ∑ t ∈ Finset.range 1, v t)))) := by
  obtain ⟨hbb, hbw, hgb, hgw⟩ := exists_ons_sign_flip_decay_and_const_one_growth
  obtain ⟨hu1, hu2⟩ := exists_ons_unit_step_lt_uncorrected_bounds
  exact ⟨⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, hbb, hbw, hgb, hgw, hu1⟩,
    ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, hu2⟩⟩

/-- Counterexample showing that a one-sided almost-sure upper bound `d s ≤ a` on a martingale
difference sequence does not imply the two-sided Bernstein bound
`2 * exp (-(1 / 2) * (δ ^ 2 / (v + a * δ / 3)))` on `P.real {ω | δ ≤ |∑ d s ω|}`. -/
theorem counterexample_bernstein_one_sided_fails_two_sided :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (d : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ s < 1, StronglyMeasurable[ℱ (s + 1)] (d s)) ∧
      (∀ s < 1, Integrable (d s) P) ∧ (∀ s < 1, P[d s | ℱ s] =ᵐ[P] 0) ∧
      (∀ s < 1, MemLp (d s) 2 P) ∧ (∀ s < 1, ∀ ω, d s ω ≤ (1 : ℝ)) ∧
      (∀ ω, ∑ s ∈ Finset.range 1, P[fun ω' ↦ (d s ω') ^ 2 | ℱ s] ω ≤ (1 : ℝ)) ∧
      2 * Real.exp (-(1 / 2 : ℝ) * ((10 : ℝ) ^ 2 / (1 + 1 * 10 / 3))) <
        P.real {ω | (10 : ℝ) ≤ |∑ s ∈ Finset.range 1, d s ω|} := by
  let P : Measure Bool := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 101, by norm_num⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n ↦ match n with | 0 => ⊥ | _ + 1 => ⊤
      mono' := fun i j hij ↦ by cases i <;> cases j <;> simp at hij ⊢
      le' := fun n ↦ by cases n <;> [exact bot_le; exact le_rfl] }
  let d : ℕ → Bool → ℝ := fun n b ↦ match n with | 0 => if b then -10 else 1 / 10 | _ + 1 => 0
  have hd0_int : ∫ b, d 0 b ∂P = 0 := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]; simp [d]; norm_num
  have hd0_sq : ∫ b, (d 0 b) ^ 2 ∂P = 1 := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]; simp [d]; norm_num
  have htop : (⊤ : MeasurableSpace Bool) = (inferInstance : MeasurableSpace Bool) :=
    le_antisymm (fun _ _ ↦ trivial) le_top
  refine ⟨Bool, inferInstance, P, ℱ, d, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs; interval_cases s; change StronglyMeasurable[⊤] (d 0); rw [htop]
    exact Measurable.of_discrete.stronglyMeasurable
  · intro s hs; interval_cases s; exact ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
  · intro s hs; interval_cases s; change P[d 0 | ⊥] =ᵐ[P] 0; rw [condExp_bot, hd0_int]; rfl
  · intro s hs; interval_cases s
    exact MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 10
      (ae_of_all _ fun b ↦ by cases b <;> simp [d]; norm_num)
  · intro s hs b; interval_cases s; cases b <;> dsimp [d] <;> norm_num
  · intro b; simp only [Finset.sum_range_one]; change P[fun ω' ↦ (d 0 ω') ^ 2 | ⊥] b ≤ 1
    rw [condExp_bot, hd0_sq]
  · rw [show {ω : Bool | (10 : ℝ) ≤ |∑ s ∈ Finset.range 1, d s ω|} = {true} by
        ext b; cases b <;> simp [d]; norm_num, show P.real {true} = 1 / 101 by simp [P]]
    have hpow : (202 : ℝ) < Real.exp 1 ^ 11 :=
      (by norm_num : (202 : ℝ) < (5 / 2 : ℝ) ^ 11).trans
        (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num))
    have hexp11 : Real.exp (-11) < 1 / 202 := by
      rw [show (-11 : ℝ) = -((11 : ℕ) : ℝ) by norm_num, Real.exp_neg,
        show ((11 : ℕ) : ℝ) = (11 : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 202) hpow
    have hle : Real.exp (-(1 / 2 : ℝ) * ((10 : ℝ) ^ 2 / (1 + 1 * 10 / 3))) ≤ Real.exp (-11) :=
      Real.exp_le_exp.mpr (by norm_num)
    linarith

/-- Counterexample showing that for fixed exploration constant
`C = proposedExploreConst K (suboptGap P₁ P₂ 𝒢 aStar)`, the logarithmic minimum-sampling bound
cannot hold for arbitrary `c₁ > 0`: taking `c₁ = 3 * C` on a genuine 2-source instance yields
`2 / t ^ 5 < 1 / 4 ≤ P.real {ω | sourceCount δ 1 t ω < c₁ * log t}` for every `t ≥ 2`. -/
theorem counterexample_at_least_logt_fixed_C_fails_large_c1 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (P₁ P₂ : Fin 2 → Measure Bool) (𝒢 : Set (Bool → ℝ))
      (δ : ℕ → Ω → Fin 2) (pred : ℕ → Fin 2 → Ω → Bool → ℝ)
      (X₁ X₂ : ℕ → Fin 2 → Ω → Bool) (aStar : Fin 2) (gStar : Bool → ℝ) (C c₁ : ℝ),
      IsProbabilityMeasure P ∧ (∀ k, IsProbabilityMeasure (P₁ k)) ∧
      (∀ k, IsProbabilityMeasure (P₂ k)) ∧ GlobalAlt P₁ P₂ ∧
      IsBoundedTestClass 𝒢 ∧ IsSymmetricTestClass 𝒢 ∧
      IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂ ∧ IsPredStrategy ℱ 𝒢 pred ∧
      C = proposedExploreConst 2 (suboptGap P₁ P₂ 𝒢 aStar) ∧
      IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C ∧
      IsWitnessFunc P₁ P₂ 𝒢 aStar gStar ∧ IsOptimalSource P₁ P₂ 𝒢 aStar ∧
      0 < discrepancy P₁ P₂ 𝒢 aStar ∧ 0 < suboptGap P₁ P₂ 𝒢 aStar ∧ 0 < c₁ ∧
      (∀ t : ℕ, 2 ≤ t → 2 / (t : ℝ) ^ 5 <
        P.real {ω | (sourceCount δ 1 t ω : ℝ) < c₁ * Real.log t}) ∧
      ¬ ∃ T₁ : ℝ, ∀ t : ℕ, T₁ < (t : ℝ) →
        P.real {ω | (sourceCount δ 1 t ω : ℝ) < c₁ * Real.log t} ≤ 2 / (t : ℝ) ^ 5 := by
  obtain ⟨hD0, _, hgStar, hOpt, hgap⟩ := stdTwoSource_metrics
  let h𝒢 := isBoundedTestClass_boolTestClass
  let C : ℝ := proposedExploreConst 2 (suboptGap stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0)
  have hC_gt2 : 2 < C := (proposedExploreConst_ge (K := 2) (by norm_num)
    (by linarith : 0 < suboptGap _ _ _ 0) le_rfl le_rfl).2.1
  have hC_nn : 0 ≤ C := by linarith
  obtain ⟨_, hP₁, hP₂, hSrc, hpred, hPol⟩ := stdTwoSource_canon_setup hC_nn
  let P := canonMeas C hC_nn stdTwoSourceP₁ stdTwoSourceP₂
  let ℱ := canonFiltration 2 Bool
  let δ := canonSel (fun _ : Fin 2 ↦ boolTestG)
  let pred : ℕ → Fin 2 → CanonSpace 2 Bool → Bool → ℝ := canonPred (fun _ ↦ boolTestG)
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_canonMeas hC_nn hP₁ hP₂
  let A₀ : Set (CanonSpace 2 Bool) := {ω | δ 0 ω = 0}
  have hA₀_F1 : MeasurableSet[ℱ 1] A₀ := hSrc.measurableSet_selection 0 0
  have hA₀_m : MeasurableSet A₀ := ℱ.le 1 A₀ hA₀_F1
  have hPA₀ : P.real A₀ = 1 / 2 := by
    rw [← integral_indicator_one hA₀_m, ← integral_condExp (ℱ.le 0)]
    have hce : P[A₀.indicator (fun _ ↦ (1 : ℝ)) | ℱ 0] =ᵐ[P] fun _ ↦ (1 / 2 : ℝ) := by
      filter_upwards [hPol 0 0] with ω hω
      rw [hω, exploreRate_eq_one_of_le (by simp; linarith)]; norm_num
    change ∫ ω, P[A₀.indicator (fun _ ↦ (1 : ℝ)) | ℱ 0] ω ∂P = 1 / 2
    rw [integral_congr_ae hce, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hae0 : ∀ᵐ ω ∂P, ∀ r : ℕ, canonX₁ r 0 ω = true ∧ canonX₂ r 0 ω = false :=
    (ae_canonPair_mem hC_nn hP₁ hP₂ 0 (measurableSet_singleton (true, false)) (by
      rw [prob_compl_eq_zero_iff (measurableSet_singleton _)]
      simp [stdTwoSourceP₁_apply, stdTwoSourceP₂_apply, Measure.dirac_prod_dirac])).mono
      fun ω h r ↦ by simpa using h r
  have hae1 : ∀ᵐ ω ∂P, ∀ r : ℕ, canonX₁ r 1 ω = false ∧ canonX₂ r 1 ω = false :=
    (ae_canonPair_mem hC_nn hP₁ hP₂ 1 (measurableSet_singleton (false, false)) (by
      rw [prob_compl_eq_zero_iff (measurableSet_singleton _)]
      simp [stdTwoSourceP₁_apply, stdTwoSourceP₂_apply, Measure.dirac_prod_dirac])).mono
      fun ω h r ↦ by simpa using h r
  have hstep_int : ∀ s : ℕ,
      ∫ ω in A₀, ({ω' | δ s ω' = 1}.indicator (fun _ ↦ (1 : ℝ))) ω ∂P ≤ exploreRate C s / 4 := by
    intro s; cases s with
    | zero =>
      rw [setIntegral_congr_fun hA₀_m fun ω hω ↦ Set.indicator_of_notMem
        (by simp [show δ 0 ω = 0 from hω]) _]; simp; linarith [exploreRate_nonneg hC_nn 0]
    | succ s =>
      have hFs : MeasurableSet[ℱ (s + 1)] A₀ := ℱ.mono (by omega) A₀ hA₀_F1
      have hint : Integrable ({ω' | δ (s + 1) ω' = 1}.indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const 1).indicator (ℱ.le (s + 2) _ (hSrc.measurableSet_selection (s + 1) 1))
      rw [← setIntegral_condExp (ℱ.le (s + 1)) hint hFs]
      have hae_A₀ : ∀ᵐ ω ∂P.restrict A₀,
          P[{ω' | δ (s + 1) ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) | ℱ (s + 1)] ω =
            exploreRate C (s + 1) / 2 := by
        rw [ae_restrict_iff' hA₀_m]
        filter_upwards [hPol (s + 1) 1, hae0, hae1] with ω hω h0 h1
        intro hmem
        change δ 0 ω = 0 at hmem
        have hpos0 : 0 < sourceCount δ 0 (s + 1) ω := by
          rw [sourceCount_def]
          exact lt_of_lt_of_le (by simp [hmem] : 0 < if δ 0 ω = 0 then 1 else 0)
            (Finset.single_le_sum (f := fun r ↦ if δ r ω = 0 then 1 else 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ s)))
        have hμ0 :
            sourceEmpiricalMean δ pred canonX₁ canonX₂ 0 (s + 1) ω = ((1 : ℝ) : WithBot ℝ) := by
          rw [sourceEmpiricalMean_eq_coe_of_pos hpos0, WithBot.coe_eq_coe,
            show (∑ r ∈ Finset.range (s + 1), if δ r ω = 0 then
                roundDiff pred canonX₁ canonX₂ r 0 ω else 0) = sourceCount δ 0 (s + 1) ω by
              rw [sourceCount_def, Nat.cast_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
              obtain ⟨hx1, hx2⟩ := h0 r
              split_ifs
              · simp only [roundDiff_def, pred, canonPred_apply, hx1, hx2, boolTestG_apply,
                  ↓reduceIte, Bool.false_eq_true]; norm_num
              · simp,
            div_self (Nat.cast_ne_zero.mpr hpos0.ne')]
        have hμ1 :
            sourceEmpiricalMean δ pred canonX₁ canonX₂ 1 (s + 1) ω < ((1 : ℝ) : WithBot ℝ) := by
          rw [sourceEmpiricalMean_def]; split_ifs
          · exact WithBot.bot_lt_coe 1
          · rw [WithBot.coe_lt_coe, Finset.sum_eq_zero fun r _ ↦ by
                obtain ⟨hx1, hx2⟩ := h1 r
                split_ifs
                · simp [roundDiff_def, pred, canonPred_apply, hx1, hx2, boolTestG_apply]
                · simp,
              zero_div]; exact zero_lt_one
        have hexp0 : exploitSource δ pred canonX₁ canonX₂ (s + 1) ω = 0 :=
          exploitSource_eq_of_strict_max fun k hk ↦ by
            fin_cases k
            · exact (hk rfl).elim
            · change sourceEmpiricalMean δ pred canonX₁ canonX₂ 1 (s + 1) ω <
                sourceEmpiricalMean δ pred canonX₁ canonX₂ 0 (s + 1) ω; rw [hμ0]; exact hμ1
        rw [hω, hexp0]; norm_num
      rw [integral_congr_ae hae_A₀, setIntegral_const, hPA₀, smul_eq_mul]; linarith
  let c₁ : ℝ := 3 * C
  have hmain : ∀ t : ℕ, 2 ≤ t →
      2 / (t : ℝ) ^ 5 < P.real {ω | (sourceCount δ 1 t ω : ℝ) < c₁ * Real.log t} := fun t ht ↦ by
    have hlog2 : (1 / 2 : ℝ) < Real.log t :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
        (Real.log_le_log zero_lt_two (by exact_mod_cast ht))
    have hc₁_pos : 0 < c₁ * Real.log t := by dsimp only [c₁]; positivity
    let ind : ℕ → CanonSpace 2 Bool → ℝ := fun s ↦ {ω | δ s ω = 1}.indicator (fun _ ↦ 1)
    have hind_int : ∀ s, Integrable (ind s) P := fun s ↦
      (integrable_const 1).indicator (ℱ.le (s + 1) _ (hSrc.measurableSet_selection s 1))
    have hf_eq : ∀ ω, (sourceCount δ 1 t ω : ℝ) = ∑ s ∈ Finset.range t, ind s ω := fun ω ↦ by
      rw [sourceCount_def, Nat.cast_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by dsimp [ind]; by_cases h : δ s ω = 1 <;> simp [h]
    have hint_A₀ : ∫ ω in A₀, (sourceCount δ 1 t ω : ℝ) ∂P ≤ (1 / 4) * (c₁ * Real.log t) := by
      simp_rw [hf_eq]
      rw [MeasureTheory.integral_finsetSum _ fun s _ ↦ (hind_int s).integrableOn]
      calc ∑ s ∈ Finset.range t, ∫ ω in A₀, ind s ω ∂P
          ≤ ∑ s ∈ Finset.range t, exploreRate C s / 4 := Finset.sum_le_sum fun s _ ↦ hstep_int s
        _ = (∑ s ∈ Finset.range t, exploreRate C s) / 4 := (Finset.sum_div ..).symm
        _ ≤ (C * Real.log t + C) / 4 := by gcongr; exact sum_exploreRate_le (by linarith) (by omega)
        _ ≤ (1 / 4) * (c₁ * Real.log t) := by dsimp only [c₁]; nlinarith
    let B : Set (CanonSpace 2 Bool) := A₀ ∩ {ω | c₁ * Real.log t ≤ (sourceCount δ 1 t ω : ℝ)}
    have hB_m : MeasurableSet B := hA₀_m.inter (measurableSet_le measurable_const
      (measurable_from_top.comp ((measurable_sourceCount hSrc 1 t).mono (ℱ.le t) le_rfl)))
    have hf_int : Integrable (fun ω ↦ (sourceCount δ 1 t ω : ℝ)) P := by
      rw [show (fun ω ↦ (sourceCount δ 1 t ω : ℝ)) = ∑ s ∈ Finset.range t, ind s by
        ext ω; rw [Finset.sum_apply]; exact hf_eq ω]
      exact integrable_finsetSum' _ fun s _ ↦ hind_int s
    have hmul_B : P.real B * (c₁ * Real.log t) ≤ (1 / 4 : ℝ) * (c₁ * Real.log t) := by
      calc P.real B * (c₁ * Real.log t)
          = ∫ _ω in B, c₁ * Real.log t ∂P := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ ω in B, (sourceCount δ 1 t ω : ℝ) ∂P :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top P B)) hf_int.integrableOn hB_m
              fun _ hω ↦ hω.2
        _ ≤ ∫ ω in A₀, (sourceCount δ 1 t ω : ℝ) ∂P :=
            setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
              Set.inter_subset_left.eventuallySubset
        _ ≤ (1 / 4) * (c₁ * Real.log t) := hint_A₀
    have hPB : P.real B ≤ 1 / 4 := le_of_mul_le_mul_right hmul_B hc₁_pos
    have hcov : P.real A₀ ≤ P.real B + P.real {ω | (sourceCount δ 1 t ω : ℝ) < c₁ * Real.log t} :=
      (measureReal_mono fun ω hω ↦ by
        by_cases h : c₁ * Real.log t ≤ (sourceCount δ 1 t ω : ℝ)
        exacts [Or.inl ⟨hω, h⟩, Or.inr (not_le.mp h)]).trans (measureReal_union_le _ _)
    have ht5 : 2 / (t : ℝ) ^ 5 ≤ 1 / 16 :=
      (div_le_div_of_nonneg_left zero_le_two (by norm_num : (0 : ℝ) < 32)
        ((by norm_num : (32 : ℝ) = 2 ^ 5).trans_le
          (pow_le_pow_left₀ zero_le_two (by exact_mod_cast ht) 5))).trans_eq (by norm_num)
    linarith [hPA₀, hPB, hcov, ht5]
  refine ⟨CanonSpace 2 Bool, inferInstance, P, ℱ, stdTwoSourceP₁, stdTwoSourceP₂, boolTestClass,
    δ, pred, canonX₁, canonX₂, 0, boolTestG, C, c₁, inferInstance, hP₁, hP₂,
    globalAlt_of_discrepancy_pos h𝒢 ⟨0, by linarith⟩, h𝒢, isSymmetricTestClass_boolTestClass,
    hSrc, hpred, rfl, hPol, hgStar, hOpt, by linarith, by linarith, by dsimp [c₁]; positivity,
    hmain, fun ⟨T₁, hT₁⟩ ↦ (hmain (max 2 (Nat.floor T₁ + 1)) (le_max_left _ _)).not_ge
      (hT₁ _ (lt_of_lt_of_le (Nat.lt_floor_add_one T₁) (by exact_mod_cast le_max_right 2 _)))⟩

/-- Counterexamples to both concentration clauses of the unadjusted stopping-time concentration
lemma on genuine 2-source active testing probability spaces:
1. Omitting `sourceCount δ aStar t ω / t` on `discrepancy P₁ P₂ 𝒢 aStar` in `G_{t,1}` fails at
   `t = 100` under `C = proposedExploreConst 2 (suboptGap P₁ P₂ 𝒢 aStar)` (`2 / 100 ^ 2 < 1 / 2 ≤
   P.real (origGoodMean)ᶜ`).
2. Using `supSqVar` in place of `√supSqVar` and `2 * log t / (3 * t)` in `G_{t,2}` fails at
   `t = 10` (`1 / 10 ^ 2 < 11 / 1024 ≤ P.real (origGoodSq)ᶜ`). -/
theorem counterexample_lemma13_goodMean_and_goodSq :
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
       (P₁ P₂ : Fin 2 → Measure Bool) (𝒢 : Set (Bool → ℝ))
       (δ : ℕ → Ω → Fin 2) (pred : ℕ → Fin 2 → Ω → Bool → ℝ)
       (X₁ X₂ : ℕ → Fin 2 → Ω → Bool) (aStar : Fin 2) (gStar : Bool → ℝ) (C : ℝ),
       IsProbabilityMeasure P ∧ (∀ k, IsProbabilityMeasure (P₁ k)) ∧
       (∀ k, IsProbabilityMeasure (P₂ k)) ∧ GlobalAlt P₁ P₂ ∧
       IsBoundedTestClass 𝒢 ∧ IsSymmetricTestClass 𝒢 ∧
       IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂ ∧ IsPredStrategy ℱ 𝒢 pred ∧
       C = proposedExploreConst 2 (suboptGap P₁ P₂ 𝒢 aStar) ∧
       IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C ∧
       IsWitnessFunc P₁ P₂ 𝒢 aStar gStar ∧ IsOptimalSource P₁ P₂ 𝒢 aStar ∧
       0 < suboptGap P₁ P₂ 𝒢 aStar ∧
       2 / (100 : ℝ) ^ 2 < P.real {ω |
         discrepancy P₁ P₂ 𝒢 aStar -
             supSecMomStd P₁ P₂ 𝒢 aStar * Real.sqrt (4 * Real.log 100 / 100) -
             2 * Real.log 100 / (3 * 100) ≤
           (100 : ℝ)⁻¹ * ∑ s ∈ Finset.range 100,
             if δ s ω = aStar then gStar (X₁ s aStar ω) - gStar (X₂ s aStar ω) else 0}ᶜ) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
       (P₁ P₂ : Fin 2 → Measure Bool) (𝒢 : Set (Bool → ℝ))
       (δ : ℕ → Ω → Fin 2) (pred : ℕ → Fin 2 → Ω → Bool → ℝ)
       (X₁ X₂ : ℕ → Fin 2 → Ω → Bool) (aStar : Fin 2) (gStar : Bool → ℝ),
       IsProbabilityMeasure P ∧ (∀ k, IsProbabilityMeasure (P₁ k)) ∧
       (∀ k, IsProbabilityMeasure (P₂ k)) ∧ GlobalAlt P₁ P₂ ∧
       IsBoundedTestClass 𝒢 ∧ IsSymmetricTestClass 𝒢 ∧
       IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂ ∧ IsPredStrategy ℱ 𝒢 pred ∧
       IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ 0 ∧
       IsWitnessFunc P₁ P₂ 𝒢 aStar gStar ∧ IsOptimalSource P₁ P₂ 𝒢 aStar ∧
       0 < suboptGap P₁ P₂ 𝒢 aStar ∧
       1 / (10 : ℝ) ^ 2 < P.real {ω |
         (10 : ℝ)⁻¹ * ∑ s ∈ Finset.range 10,
             (if δ s ω = aStar then roundDiff pred X₁ X₂ s aStar ω ^ 2 else 0) ≤
           supSecMomStd P₁ P₂ 𝒢 aStar ^ 2 +
             supSqVar P₁ P₂ 𝒢 aStar * Real.sqrt (4 * Real.log 10 / 10) +
             2 * Real.log 10 / (3 * 10)}ᶜ) := by
  let h𝒢 := isBoundedTestClass_boolTestClass
  refine ⟨?_, ?_⟩
  · obtain ⟨hD0, _, hgStar, hOpt, hgap⟩ := stdTwoSource_metrics
    let C : ℝ := proposedExploreConst 2 (suboptGap stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0)
    have hC100 : (100 : ℝ) ≤ C := by
      dsimp only [C]; rw [hgap, proposedExploreConst_def]
      linarith [Real.sqrt_nonneg (5 * (2 : ℝ) * (2560 / 1 ^ 2 + 20 * (2 : ℝ)))]
    have hC_nn : 0 ≤ C := by linarith
    obtain ⟨_, hP₁, hP₂, hSrc, hpred, hPol⟩ := stdTwoSource_canon_setup hC_nn
    let P := canonMeas C hC_nn stdTwoSourceP₁ stdTwoSourceP₂
    let ℱ := canonFiltration 2 Bool
    let δ := canonSel (fun _ : Fin 2 ↦ boolTestG)
    let pred : ℕ → Fin 2 → CanonSpace 2 Bool → Bool → ℝ := canonPred (fun _ ↦ boolTestG)
    have _ : IsProbabilityMeasure P := isProbabilityMeasure_canonMeas hC_nn hP₁ hP₂
    have _ := isProbabilityMeasure_stepMeas hC_nn hP₁ hP₂
    have hsec : supSecMomStd stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0 = 1 := by
      have hsm : ∀ f ∈ boolTestClass, pairSecondMoment stdTwoSourceP₁ stdTwoSourceP₂ 0 f = 1 := by
        rintro f (rfl | rfl) <;>
          simp only [pairSecondMoment_def, stdTwoSourceP₁_apply, stdTwoSourceP₂_apply,
            Measure.dirac_prod_dirac, integral_dirac, Pi.neg_apply, boolTestG_apply,
            ↓reduceIte, Bool.false_eq_true] <;> norm_num
      rw [supSecMomStd_def, show ((fun g ↦ pairSecondMoment stdTwoSourceP₁ stdTwoSourceP₂ 0 g) ''
          boolTestClass) = {1} by
        ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨g, hg, he⟩ ↦ he ▸ hsm g hg, fun hy ↦ ⟨boolTestG, Set.mem_insert _ _,
          by rw [hy, hsm boolTestG (Set.mem_insert _ _)]⟩⟩, csSup_singleton, Real.sqrt_one]
    let flipStep : CanonStep 2 Bool → CanonStep 2 Bool := fun p ↦ ((p.1.1, 1 - p.1.2), p.2)
    let flip : CanonSpace 2 Bool → CanonSpace 2 Bool := fun ω s ↦ flipStep (ω s)
    have hflip_step : ∀ s, (stepMeas C hC_nn stdTwoSourceP₁ stdTwoSourceP₂ s).map flipStep =
        stepMeas C hC_nn stdTwoSourceP₁ stdTwoSourceP₂ s := fun s ↦ by
      have _ := isProbabilityMeasure_ctrlMeas (K := 2) hC_nn s
      have _ := isProbabilityMeasure_obsMeas hP₁ hP₂
      have hunif : (unifFin 2).map (fun k : Fin 2 ↦ 1 - k) = unifFin 2 := by
        classical
        ext S hS
        rw [Measure.map_apply Measurable.of_discrete hS, unifFin_apply S hS,
          unifFin_apply _ (hS.preimage Measurable.of_discrete), Fin.sum_univ_two, Fin.sum_univ_two]
        have h0 : (1 - (0 : Fin 2)) = 1 := rfl; have h1 : (1 - (1 : Fin 2)) = 0 := rfl
        change ((2 : ℕ) : ℝ≥0∞)⁻¹ * ((if (1 - (0 : Fin 2)) ∈ S then 1 else 0) +
          if (1 - (1 : Fin 2)) ∈ S then 1 else 0) =
          ((2 : ℕ) : ℝ≥0∞)⁻¹ * ((if (0 : Fin 2) ∈ S then 1 else 0) +
            if (1 : Fin 2) ∈ S then 1 else 0)
        rw [h0, h1, add_comm]
      have hctrl : (ctrlMeas C hC_nn 2 s).map (fun q : Bool × Fin 2 ↦ (q.1, 1 - q.2)) =
          ctrlMeas C hC_nn 2 s := (Measure.prod_eq fun A B hA hB ↦ by
        rw [Measure.map_apply Measurable.of_discrete (hA.prod hB),
          show (fun q : Bool × Fin 2 ↦ (q.1, 1 - q.2)) ⁻¹' (A ×ˢ B) =
            A ×ˢ ((fun k : Fin 2 ↦ 1 - k) ⁻¹' B) by ext q; simp,
          ctrlMeas_def, Measure.prod_prod, ← Measure.map_apply Measurable.of_discrete hB,
          hunif]).symm
      refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
      rw [Measure.map_apply (Measurable.of_discrete.prodMk measurable_snd) (hA.prod hB),
        show flipStep ⁻¹' (A ×ˢ B) = ((fun q : Bool × Fin 2 ↦ (q.1, 1 - q.2)) ⁻¹' A) ×ˢ B by
          ext p; simp [flipStep],
        stepMeas_def, Measure.prod_prod, ← Measure.map_apply Measurable.of_discrete hA, hctrl]
    have hflip_P : P.map flip = P := by
      have hm_step : Measurable flipStep :=
        (Measurable.of_discrete (f := fun q : Bool × Fin 2 ↦ (q.1, 1 - q.2)).comp
          measurable_fst).prodMk measurable_snd
      change (Measure.infinitePi (stepMeas C hC_nn stdTwoSourceP₁ stdTwoSourceP₂)).map
        (fun ω s ↦ flipStep (ω s)) = P
      rw [Measure.infinitePi_map_pi _ (fun _ ↦ hm_step)]; simp_rw [hflip_step]; rfl
    have hexp_ae : ∀ᵐ ω ∂P, ∀ s < 100, (ω s).1.1 = true := by
      rw [ae_all_iff]; intro s; by_cases hs : s < 100
      · have hsC : (s : ℝ) + 1 ≤ C := by linarith [show (s : ℝ) + 1 ≤ 100 by exact_mod_cast hs]
        have hf0 : (exploreCoin C hC_nn s) {false} = 0 := by
          have hr := exploreCoin_real_false hC_nn s
          rw [exploreRate_eq_one_of_le hsC, sub_self, Measure.real,
            ENNReal.toReal_eq_zero_iff] at hr
          exact hr.resolve_right (measure_ne_top _ _)
        have hm : Measurable (fun ω : CanonSpace 2 Bool ↦ (ω s).1.1) :=
          Measurable.fst (Measurable.fst (measurable_pi_apply s))
        have hp0 : P {ω | (ω s).1.1 = false} = 0 := by
          have _ := isProbabilityMeasure_ctrlMeas (K := 2) hC_nn s
          have _ := isProbabilityMeasure_obsMeas hP₁ hP₂
          have h1 : P.map (fun ω ↦ (ω s).1.1) = exploreCoin C hC_nn s := by
            calc P.map (fun ω ↦ (ω s).1.1)
                = ((P.map (fun ω ↦ ω s)).map Prod.fst).map Prod.fst := by
                  rw [Measure.map_map measurable_fst measurable_fst,
                    Measure.map_map (measurable_fst.comp measurable_fst) (measurable_pi_apply s)]
                  rfl
              _ = exploreCoin C hC_nn s := by
                  dsimp only [P]
                  rw [canonMeas_def, Measure.infinitePi_map_eval, stepMeas_def,
                    Measure.map_fst_prod, measure_univ, one_smul, ctrlMeas_def,
                    Measure.map_fst_prod, measure_univ, one_smul]
          rw [show {ω : CanonSpace 2 Bool | (ω s).1.1 = false} =
              (fun ω ↦ (ω s).1.1) ⁻¹' {false} by rfl,
            ← Measure.map_apply hm (measurableSet_singleton false), h1, hf0]
        have hae_true : ∀ᵐ ω ∂P, (ω s).1.1 = true :=
          ae_iff.mpr (by simpa only [Bool.not_eq_true] using hp0)
        exact hae_true.mono fun _ hω _ ↦ hω
      · exact ae_of_all _ fun _ hlt ↦ (hs hlt).elim
    let Le50 : Set (CanonSpace 2 Bool) := {ω | sourceCount δ 0 100 ω ≤ 50}
    have hLe50_m : MeasurableSet Le50 :=
      (measurable_sourceCount hSrc 0 100).mono (ℱ.le 100) le_rfl measurableSet_Iic
    have hhalf : (1 / 2 : ℝ) ≤ P.real Le50 := by
      have hsub : (Le50ᶜ : Set (CanonSpace 2 Bool)) ≤ᵐ[P] flip ⁻¹' Le50 := by
        filter_upwards [hexp_ae] with ω hω hgt
        have hc01 : sourceCount δ 0 100 (flip ω) = sourceCount δ 1 100 ω :=
          Finset.sum_congr rfl fun s hs ↦ by
            have ht := hω s (Finset.mem_range.mp hs)
            simp only [δ, canonSel_eq_ite, flip, flipStep, ht, ↓reduceIte]
            generalize (ω s).1.2 = j; fin_cases j <;> simp
        have htot : sourceCount δ 0 100 ω + sourceCount δ 1 100 ω = 100 := by
          simpa [Fin.sum_univ_two] using sum_sourceCount_eq δ 100 ω
        have hgt' : 50 < sourceCount δ 0 100 ω := not_le.mp hgt
        change sourceCount δ 0 100 (flip ω) ≤ 50; omega
      have hm_flip : Measurable flip := measurable_pi_iff.mpr fun s ↦
        ((Measurable.of_discrete (f := fun q : Bool × Fin 2 ↦ (q.1, 1 - q.2)).comp
          measurable_fst).prodMk measurable_snd).comp (measurable_pi_apply s)
      have hgt_le : P.real Le50ᶜ ≤ P.real Le50 :=
        (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)).trans_eq <| by
          rw [Measure.real, ← Measure.map_apply hm_flip hLe50_m, hflip_P, ← Measure.real]
      have huniv : 1 ≤ P.real Le50 + P.real Le50ᶜ := by
        rw [← probReal_univ (μ := P), ← Set.union_compl_self Le50]; exact measureReal_union_le _ _
      linarith
    have hlog100 : Real.log 100 < 7 * 0.6931471808 := by
      calc Real.log 100 < Real.log ((2 : ℝ) ^ 7) := Real.log_lt_log (by norm_num) (by norm_num)
        _ = 7 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ < 7 * 0.6931471808 := by linarith [Real.log_two_lt_d9]
    have hsqrt100 : Real.sqrt (4 * Real.log 100 / 100) ≤ 9 / 20 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 20)]; exact Real.sqrt_le_sqrt (by linarith)
    refine ⟨CanonSpace 2 Bool, inferInstance, P, ℱ, stdTwoSourceP₁, stdTwoSourceP₂, boolTestClass,
      δ, pred, canonX₁, canonX₂, 0, boolTestG, C, inferInstance, hP₁, hP₂,
      globalAlt_of_discrepancy_pos h𝒢 ⟨0, by linarith⟩, h𝒢, isSymmetricTestClass_boolTestClass,
      hSrc, hpred, rfl, hPol, hgStar, hOpt, by linarith, ?_⟩
    refine (by norm_num : (2 : ℝ) / 100 ^ 2 < 1 / 2).trans_le (hhalf.trans (measureReal_mono ?_))
    intro ω hω hgood
    have hsum_le : (∑ s ∈ Finset.range 100,
        if δ s ω = 0 then boolTestG (canonX₁ s 0 ω) - boolTestG (canonX₂ s 0 ω) else 0) ≤
        (sourceCount δ 0 100 ω : ℝ) := by
      rw [sourceCount_def, Nat.cast_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
      split_ifs
      · simpa using (le_abs_self _).trans
          (h𝒢.abs_sub_le_one (Set.mem_insert _ _) (canonX₁ s 0 ω) (canonX₂ s 0 ω))
      · simp
    have h50 : (sourceCount δ 0 100 ω : ℝ) ≤ 50 := by exact_mod_cast hω
    have hgood' : discrepancy stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0 -
        supSecMomStd stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0 *
          Real.sqrt (4 * Real.log 100 / 100) - 2 * Real.log 100 / (3 * 100) ≤
        (100 : ℝ)⁻¹ * ∑ s ∈ Finset.range 100,
          if δ s ω = 0 then boolTestG (canonX₁ s 0 ω) - boolTestG (canonX₂ s 0 ω) else 0 := hgood
    rw [hD0, hsec] at hgood'; linarith
  · let P₁ : Fin 2 → Measure Bool := fun k ↦
      if k = 0 then ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
      else Measure.dirac false
    let P₂ : Fin 2 → Measure Bool := fun _ ↦ Measure.dirac false
    have hP₁ : ∀ k, IsProbabilityMeasure (P₁ k) := fun k ↦ by
      fin_cases k <;> dsimp [P₁] <;> infer_instance
    have hP₂ : ∀ k, IsProbabilityMeasure (P₂ k) := fun _ ↦ inferInstance
    let gPred : Fin 2 → Bool → ℝ := fun _ ↦ boolTestG
    let P := canonMeas 0 le_rfl P₁ P₂; let ℱ := canonFiltration 2 Bool; let δ := canonSel gPred
    let pred : ℕ → Fin 2 → CanonSpace 2 Bool → Bool → ℝ := canonPred gPred
    have _ : IsProbabilityMeasure P := isProbabilityMeasure_canonMeas le_rfl hP₁ hP₂
    have _ := isProbabilityMeasure_stepMeas (C := 0) le_rfl hP₁ hP₂
    have hSrc := isConditionalPairedSource_canon (gPred := gPred) le_rfl hP₁ hP₂
      fun _ ↦ Measurable.of_discrete
    have hpred := isPredStrategy_canonPred (gPred := gPred) ℱ h𝒢 fun _ ↦ Set.mem_insert _ _
    have hPol := isVanishingGreedyPolicy_canon (gPred := gPred) le_rfl hP₁ hP₂ h𝒢
      fun _ ↦ Set.mem_insert _ _
    have hm0g : pairMean P₁ P₂ 0 boolTestG = 1 / 2 := by
      simp only [pairMean_def, P₁, P₂, ↓reduceIte, ProbabilityTheory.integral_bernoulliMeasure,
        integral_dirac, boolTestG_apply, Bool.false_eq_true, smul_eq_mul]; norm_num
    have hD0 : discrepancy P₁ P₂ boolTestClass 0 = 1 / 2 := by
      rw [discrepancy_def, boolTestClass_def, Set.image_pair, hm0g, pairMean_neg, hm0g, csSup_pair,
        max_eq_left]; norm_num
    have hD1 : discrepancy P₁ P₂ boolTestClass 1 = 0 := discrepancy_eq_zero_of_eq h𝒢 rfl
    have hgap : suboptGap P₁ P₂ boolTestClass 0 = 1 / 2 := by
      rw [suboptGap_def, hD0, show {k : Fin 2 | k ≠ 0} = {1} by ext k; fin_cases k <;> simp,
        Set.image_singleton, csSup_singleton, hD1, sub_zero]
    have hsm_val : ∀ f ∈ boolTestClass, pairSecondMoment P₁ P₂ 0 f = 1 / 2 := by
      have _ := hP₁ 0; have _ := hP₂ 0
      rintro f (rfl | rfl) <;>
        rw [pairSecondMoment_def, integral_prod _ (Integrable.of_bound
          Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
            cases p.1 <;> cases p.2 <;> simp [boolTestG_apply] <;> norm_num))] <;>
        simp [P₁, P₂, ProbabilityTheory.integral_bernoulliMeasure, boolTestG_apply] <;> norm_num
    have hsec_sq : supSecMomStd P₁ P₂ boolTestClass 0 ^ 2 = 1 / 2 := by
      rw [supSecMomStd_sq_eq hP₁ hP₂ h𝒢 0,
        show ((fun g ↦ pairSecondMoment P₁ P₂ 0 g) '' boolTestClass) = {1 / 2} by
          ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
          exact ⟨fun ⟨g, hg, he⟩ ↦ he ▸ hsm_val g hg, fun hy ↦ ⟨boolTestG, Set.mem_insert _ _,
            by rw [hy, hsm_val boolTestG (Set.mem_insert _ _)]⟩⟩, csSup_singleton]
    have hsqv_val : ∀ f ∈ boolTestClass, pairSqVar P₁ P₂ 0 f = 1 / 4 := by
      have _ := hP₁ 0; have _ := hP₂ 0
      rintro f hf; rw [pairSqVar_def, hsm_val f hf]
      rcases hf with rfl | rfl <;>
        rw [integral_prod _ (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
          (ae_of_all _ fun p ↦ by
            cases p.1 <;> cases p.2 <;> simp [boolTestG_apply] <;> norm_num))] <;>
        simp [P₁, P₂, ProbabilityTheory.integral_bernoulliMeasure, boolTestG_apply] <;> norm_num
    have hsqv : supSqVar P₁ P₂ boolTestClass 0 = 1 / 4 := by
      rw [supSqVar_def, show ((fun g ↦ pairSqVar P₁ P₂ 0 g) '' boolTestClass) = {1 / 4} by
        ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨g, hg, he⟩ ↦ he ▸ hsqv_val g hg, fun hy ↦ ⟨boolTestG, Set.mem_insert _ _,
          by rw [hy, hsqv_val boolTestG (Set.mem_insert _ _)]⟩⟩, csSup_singleton]
    have hlog10 : Real.log 10 < 10 * 0.6931471808 / 3 := by
      have h3 : 3 * Real.log 10 < 10 * Real.log 2 := by
        calc 3 * Real.log 10 = Real.log ((10 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
          _ < Real.log ((2 : ℝ) ^ 10) := Real.log_lt_log (by norm_num) (by norm_num)
          _ = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    have hsqrt10 : Real.sqrt (4 * Real.log 10 / 10) ≤ 49 / 50 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 49 / 50)]; exact Real.sqrt_le_sqrt (by linarith)
    let bitAt : Option (Fin 10) → ℕ → Bool := fun o s ↦
      match o with | none => true | some j => decide (s ≠ j.1)
    let slice : Option (Fin 10) → ℕ → Set (CanonStep 2 Bool) := fun o s ↦
      ({false} ×ˢ Set.univ) ×ˢ Set.pi (Finset.univ : Finset (Fin 2)) fun k ↦
        if k = 0 then {(bitAt o s, false)} else Set.univ
    let Cyl : Option (Fin 10) → Set (CanonSpace 2 Bool) :=
      fun o ↦ Set.pi (Finset.range 10) (slice o)
    have hslice_m : ∀ o s, MeasurableSet (slice o s) := fun o s ↦
      ((measurableSet_singleton false).prod MeasurableSet.univ).prod
        (MeasurableSet.pi (Finset.countable_toSet _) fun k _ ↦ by
          split_ifs; exacts [measurableSet_singleton _, MeasurableSet.univ])
    have hCyl_real : ∀ o, P.real (Cyl o) = 1 / 1024 := fun o ↦ by
      have hsm : ∀ s, stepMeas 0 le_rfl P₁ P₂ s (slice o s) = (2 : ℝ≥0∞)⁻¹ := fun s ↦ by
        have _ := isProbabilityMeasure_ctrlMeas (K := 2) le_rfl s
        have _ := isProbabilityMeasure_obsMeas hP₁ hP₂
        have hc : exploreCoin 0 le_rfl s {false} = 1 := by
          have hr := exploreCoin_real_false (C := 0) le_rfl s
          simp only [exploreRate_def, zero_div, min_eq_right zero_le_one, sub_zero,
            Measure.real] at hr
          exact (ENNReal.toReal_eq_one_iff _).mp hr
        have hber :
            ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ {bitAt o s} =
              (2 : ℝ≥0∞)⁻¹ := by
          have hr : (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).real
              {bitAt o s} = 2⁻¹ := by cases bitAt o s <;> simp; norm_num
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real, hr,
            ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        dsimp only [slice]
        rw [stepMeas_def, ctrlMeas_def, Measure.prod_prod, Measure.prod_prod, hc, measure_univ,
          mul_one, one_mul, obsMeas_def]
        simp only [Finset.coe_univ, Measure.pi_pi, Fin.prod_univ_two, ↓reduceIte,
          Fin.one_eq_zero_iff, Nat.succ_ne_self, measure_univ, mul_one,
          ← Set.singleton_prod_singleton, Measure.prod_prod, P₁, P₂, Measure.dirac_apply' _
            (measurableSet_singleton _), Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply,
          hber]
      have hp : P (Cyl o) = ((2 : ℝ≥0∞)⁻¹) ^ 10 := by
        dsimp only [P, Cyl]
        rw [canonMeas_def, Measure.infinitePi_pi _ fun s _ ↦ hslice_m o s]; simp [hsm]
      rw [Measure.real, hp, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
    have hCyl_disj : ∀ o₁ o₂ : Option (Fin 10), o₁ ≠ o₂ → Disjoint (Cyl o₁) (Cyl o₂) :=
      fun o₁ o₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne <| by
        have hbit : ∀ s < 10, bitAt o₁ s = bitAt o₂ s := fun s hs ↦ by
          have p1 := (h1 s (Finset.mem_range.mpr hs)).2 0 (Finset.mem_univ 0)
          have p2 := (h2 s (Finset.mem_range.mpr hs)).2 0 (Finset.mem_univ 0)
          simp only [↓reduceIte, Set.mem_singleton_iff] at p1 p2
          exact congrArg Prod.fst (p1.symm.trans p2)
        cases o₁ with
        | none =>
          cases o₂ with
          | none => rfl
          | some j => exact absurd (hbit j.1 j.2) (by simp [bitAt])
        | some j₁ => cases o₂ with
          | none => exact absurd (hbit j₁.1 j₁.2) (by simp [bitAt])
          | some j₂ =>
            have hj : j₁.1 = j₂.1 := by simpa [bitAt] using hbit j₁.1 j₁.2
            exact congrArg some (Fin.ext hj)
    have hsel0 : ∀ ω, (∀ s < 10, (ω s).1.1 = false) → ∀ s < 10, δ s ω = 0 := fun ω hf s hs ↦ by
      induction s using Nat.strong_induction_on with
      | ind s ih =>
        rw [show δ s ω = _ from canonSel_eq_ite gPred s ω]
        simp only [hf s hs, Bool.false_eq_true, ↓reduceIte]
        cases s with
        | zero => rw [exploitSource_eq_iff]; simp
        | succ s =>
          have hcnt0 : 0 < sourceCount δ 0 (s + 1) ω := by
            rw [sourceCount_succ]; simp [ih s (by omega) (by omega)]
          have hcnt1 : sourceCount δ 1 (s + 1) ω = 0 := by
            rw [sourceCount_def]; refine Finset.sum_eq_zero fun r hr ↦ ?_
            simp [ih r (Finset.mem_range.mp hr) ((Finset.mem_range.mp hr).trans hs)]
          refine exploitSource_eq_of_strict_max fun k hk ↦ ?_
          fin_cases k
          · exact (hk rfl).elim
          · change sourceEmpiricalMean δ pred canonX₁ canonX₂ 1 (s + 1) ω <
              sourceEmpiricalMean δ pred canonX₁ canonX₂ 0 (s + 1) ω
            rw [sourceEmpiricalMean_eq_coe_of_pos hcnt0,
              (sourceEmpiricalMean_eq_bot_iff ..).mpr hcnt1]; exact WithBot.bot_lt_coe _
    have hCyl_sub : ∀ o, Cyl o ⊆ {ω |
        (10 : ℝ)⁻¹ * ∑ s ∈ Finset.range 10,
            (if δ s ω = 0 then roundDiff pred canonX₁ canonX₂ s 0 ω ^ 2 else 0) ≤
          supSecMomStd P₁ P₂ boolTestClass 0 ^ 2 +
            supSqVar P₁ P₂ boolTestClass 0 * Real.sqrt (4 * Real.log 10 / 10) +
            2 * Real.log 10 / (3 * 10)}ᶜ := fun o ω hω hgood ↦ by
      have hsel := hsel0 ω fun s hs ↦ (hω s (Finset.mem_range.mpr hs)).1.1
      have hterm : ∀ s ∈ Finset.range 10, (if bitAt o s then (1 : ℝ) else 0) ≤
          (if δ s ω = 0 then roundDiff pred canonX₁ canonX₂ s 0 ω ^ 2 else 0) := fun s hs ↦ by
        have hp := (hω s hs).2 0 (Finset.mem_univ 0)
        simp only [↓reduceIte, Set.mem_singleton_iff] at hp
        rw [hsel s (Finset.mem_range.mp hs)]
        simp only [↓reduceIte, roundDiff_def, pred, canonPred_apply, gPred,
          show canonX₁ s 0 ω = bitAt o s from congrArg Prod.fst hp,
          show canonX₂ s 0 ω = false from congrArg Prod.snd hp]
        cases bitAt o s <;> simp only [boolTestG_apply, ↓reduceIte, Bool.false_eq_true] <;> norm_num
      have hsum9 : (9 : ℝ) ≤ ∑ s ∈ Finset.range 10, if bitAt o s then (1 : ℝ) else 0 := by
        cases o with
        | none => simp [bitAt]; norm_num
        | some j =>
          have hj : j.1 ∈ Finset.range 10 := Finset.mem_range.mpr j.2
          rw [← Finset.add_sum_erase _ _ hj, show (if bitAt (some j) j.1 then (1 : ℝ) else 0) = 0
              by simp [bitAt], zero_add,
            Finset.sum_congr rfl fun s hs ↦ show (if bitAt (some j) s then (1 : ℝ) else 0) = 1 by
              simp [bitAt, (Finset.mem_erase.mp hs).1],
            Finset.sum_const, Finset.card_erase_of_mem hj, Finset.card_range, nsmul_eq_mul]
          norm_num
      have hgood' : (10 : ℝ)⁻¹ * ∑ s ∈ Finset.range 10,
          (if δ s ω = 0 then roundDiff pred canonX₁ canonX₂ s 0 ω ^ 2 else 0) ≤
        supSecMomStd P₁ P₂ boolTestClass 0 ^ 2 +
          supSqVar P₁ P₂ boolTestClass 0 * Real.sqrt (4 * Real.log 10 / 10) +
          2 * Real.log 10 / (3 * 10) := hgood
      have := hsum9.trans (Finset.sum_le_sum hterm); rw [hsec_sq, hsqv] at hgood'; linarith
    have hunion_eq : P.real (⋃ o : Option (Fin 10), Cyl o) = 11 / 1024 := by
      rw [Measure.real, measure_iUnion hCyl_disj fun o ↦ MeasurableSet.pi (Finset.countable_toSet _)
          fun s _ ↦ hslice_m o s,
        tsum_fintype, ENNReal.toReal_sum fun o _ ↦ measure_ne_top P (Cyl o)]
      simp_rw [← Measure.real_def, hCyl_real]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    refine ⟨CanonSpace 2 Bool, inferInstance, P, ℱ, P₁, P₂, boolTestClass, δ, pred, canonX₁,
      canonX₂, 0, boolTestG, inferInstance, hP₁, hP₂,
      globalAlt_of_discrepancy_pos h𝒢 ⟨0, by linarith⟩, h𝒢, isSymmetricTestClass_boolTestClass,
      hSrc, hpred, hPol, ⟨Set.mem_insert _ _, hm0g.trans hD0.symm⟩,
      fun k ↦ by fin_cases k <;> simp [hD0, hD1], by linarith,
      (by norm_num : (1 : ℝ) / 10 ^ 2 < 11 / 1024).trans_le
        (hunion_eq ▸ measureReal_mono (Set.iUnion_subset hCyl_sub))⟩

private lemma ce5_rSeq_tendsto (C : ℝ) :
    Tendsto (fun t : ℕ ↦ if t = 0 then 0 else 2 * (3 * Real.sqrt t + C * Real.log t + C) / t)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℕ ↦ 6 * (Real.sqrt t)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 6
  have h2 : Tendsto (fun t : ℕ ↦ 2 * C * (Real.log (t : ℝ) / (t : ℝ))) atTop (𝓝 0) := by
    have hl : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr fun x ↦ by
        rw [Real.rpow_one]
    simpa only [Function.comp_def, mul_zero] using (hl.comp tendsto_natCast_atTop_atTop).const_mul
      (2 * C)
  have h3 : Tendsto (fun t : ℕ ↦ 2 * C * (t : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (2 * C)
  have hsum : Tendsto (fun t : ℕ ↦
      6 * (Real.sqrt t)⁻¹ + 2 * C * (Real.log (t : ℝ) / (t : ℝ)) + 2 * C * (t : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa only [add_zero] using (h1.add h2).add h3
  refine hsum.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  simp only [show t ≠ 0 by omega, ↓reduceIte]
  field_simp [ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']
  nlinarith [Real.mul_self_sqrt ht_pos.le]

private lemma ce5_v_le_sqrt {C : ℝ} {t : ℕ} (ht : (4 * C + 1) ^ 4 ≤ (t : ℝ)) (hC : 0 ≤ C) :
    C * Real.log t + C ≤ Real.sqrt t := by
  have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht
  have hss_ge : 4 * C + 1 ≤ Real.sqrt (Real.sqrt t) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * C + 1)]
    refine Real.sqrt_le_sqrt ?_
    rw [← Real.sqrt_sq (sq_nonneg (4 * C + 1))]
    exact Real.sqrt_le_sqrt (by linarith [show ((4 * C + 1) ^ 2) ^ 2 = (4 * C + 1) ^ 4 by ring])
  have hexp4 : Real.exp (Real.log t / 4) = Real.sqrt (Real.sqrt t) := by
    have hsq1 : (Real.exp (Real.log t / 4)) ^ 2 = Real.exp (Real.log t / 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq2 : (Real.exp (Real.log t / 2)) ^ 2 = t := by
      rw [sq, ← Real.exp_add, add_halves, Real.exp_log ht_pos]
    have hsqrt_t : Real.sqrt t = Real.exp (Real.log t / 2) := by
      conv_lhs => rw [← hsq2]
      exact Real.sqrt_sq (Real.exp_pos _).le
    rw [hsqrt_t]; conv_rhs => rw [← hsq1]
    exact (Real.sqrt_sq (Real.exp_pos _).le).symm
  have hlog_le : Real.log t ≤ 4 * Real.sqrt (Real.sqrt t) := by
    linarith [Real.add_one_le_exp (Real.log t / 4)]
  nlinarith [Real.mul_self_sqrt (Real.sqrt_nonneg t), Real.sqrt_nonneg (Real.sqrt t)]

private lemma ce5_condSq_le {P : Measure (CanonSpace 2 Bool)} [IsProbabilityMeasure P]
    {C : ℝ} (hC : 0 ≤ C) {δ : ℕ → CanonSpace 2 Bool → Fin 2}
    (hSrc : IsConditionalPairedSource P (canonFiltration 2 Bool)
      (fun k ↦ if k = 1 then Measure.dirac true else Measure.dirac false)
      (fun _ ↦ Measure.dirac false) δ canonX₁ canonX₂)
    (hPol : IsVanishingGreedyPolicy P (canonFiltration 2 Bool) δ
      (canonPred (fun _ _ ↦ (0 : ℝ))) canonX₁ canonX₂ C) (s : ℕ) :
    let ℱ := canonFiltration 2 Bool
    let ind1 : CanonSpace 2 Bool → ℝ := fun ω ↦ {ω' | δ s ω' = 1}.indicator (fun _ ↦ 1) ω
    let p1 : CanonSpace 2 Bool → ℝ := P[ind1 | ℱ s]
    P[fun ω' ↦ (ind1 ω' - p1 ω') ^ 2 | ℱ s] ≤ᵐ[P] fun _ ↦ exploreRate C s := by
  intro ℱ ind1 p1
  have hsel1 : MeasurableSet {ω | δ s ω = 1} := ℱ.le (s + 1) _ (hSrc.measurableSet_selection s 1)
  have hp1_Icc : ∀ᵐ ω ∂P, 0 ≤ p1 ω ∧ p1 ω ≤ 1 := by
    have hpos : ∀ᵐ ω ∂P, 0 ≤ p1 ω :=
      condExp_nonneg (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    have hle1 : p1 ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
      simpa only [condExp_const (ℱ.le s) (1 : ℝ)] using condExp_mono (μ := P)
        ((integrable_const (1 : ℝ)).indicator hsel1) (integrable_const 1)
        (ae_of_all _ fun ω ↦ by by_cases h : δ s ω = 1 <;> simp [h]) (m := ℱ s)
    filter_upwards [hpos, hle1] with ω ha hb
    exact ⟨ha, hb⟩
  have hind_int : Integrable ind1 P := (integrable_const 1).indicator hsel1
  have hp2_int : Integrable (fun ω ↦ p1 ω ^ 2) P :=
    Integrable.of_bound ((stronglyMeasurable_condExp.pow 2).mono (ℱ.le s)).aestronglyMeasurable
      1 (by filter_upwards [hp1_Icc] with ω ⟨h0, h1⟩
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith)
  have hpi_int : Integrable (p1 * ind1) P :=
    Integrable.of_bound (((stronglyMeasurable_condExp.mono (ℱ.le s)).mul
      (stronglyMeasurable_const.indicator hsel1)).aestronglyMeasurable) 1
      (by filter_upwards [hp1_Icc] with ω ⟨h0, h1⟩
          rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
          dsimp [ind1]; by_cases h : δ s ω = 1 <;> simp [h, h1])
  have hce_p2 : P[fun ω ↦ p1 ω ^ 2 | ℱ s] = fun ω ↦ p1 ω ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le s) (stronglyMeasurable_condExp.pow 2) hp2_int
  have hce_pi : P[p1 * ind1 | ℱ s] =ᵐ[P] fun ω ↦ p1 ω ^ 2 :=
    (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hpi_int hind_int).mono
      fun ω hω ↦ by simpa [Pi.mul_apply, sq] using hω
  rw [show (fun ω ↦ (ind1 ω - p1 ω) ^ 2) =
      ((fun ω ↦ p1 ω ^ 2) - (2 : ℝ) • (p1 * ind1)) + ind1 by
    ext ω; dsimp [ind1]; by_cases h : δ s ω = 1 <;> simp [h]; ring]
  filter_upwards [condExp_add (hp2_int.sub (hpi_int.smul (2 : ℝ))) hind_int (ℱ s),
    condExp_sub hp2_int (hpi_int.smul (2 : ℝ)) (ℱ s),
    condExp_smul (2 : ℝ) (p1 * ind1) (ℱ s), hce_pi,
    hPol.condExp_selection_mul_sub_le (by norm_num) hC s 1] with ω ha hs hsm hpi hmul
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha hs hsm ⊢
  rw [ha, hs, hce_p2, hsm, hpi]
  have hmul' : p1 ω * (1 - p1 ω) ≤ exploreRate C s / 2 := by
    change P[{ω' | δ s ω' = 1}.indicator (fun _ ↦ 1) | ℱ s] ω *
      (1 - P[{ω' | δ s ω' = 1}.indicator (fun _ ↦ 1) | ℱ s] ω) ≤
      (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) * exploreRate C s at hmul
    norm_num at hmul; linarith
  linarith [exploreRate_nonneg hC s]

private lemma ce5_bad_tail_le {P : Measure (CanonSpace 2 Bool)} [IsProbabilityMeasure P]
    {C : ℝ} (hC_gt1 : 1 ≤ C) {𝒢 : Set (Bool → ℝ)} (h𝒢 : IsBoundedTestClass 𝒢)
    (_hP₁ : ∀ k, IsProbabilityMeasure
      ((fun k : Fin 2 ↦ if k = 1 then Measure.dirac true else Measure.dirac false) k))
    (_hP₂ : ∀ k, IsProbabilityMeasure ((fun _ : Fin 2 ↦ Measure.dirac false) k))
    {δ : ℕ → CanonSpace 2 Bool → Fin 2}
    (hSrc : IsConditionalPairedSource P (canonFiltration 2 Bool)
      (fun k ↦ if k = 1 then Measure.dirac true else Measure.dirac false)
      (fun _ ↦ Measure.dirac false) δ canonX₁ canonX₂)
    (hPol : IsVanishingGreedyPolicy P (canonFiltration 2 Bool) δ
      (canonPred (K := 2) (fun _ _ ↦ (0 : ℝ))) canonX₁ canonX₂ C)
    (hpred : IsPredStrategy (canonFiltration 2 Bool) 𝒢 (canonPred (K := 2) (fun _ _ ↦ (0 : ℝ))))
    (hC_ge : C = proposedExploreConst 2 1)
    {t : ℕ} (ht16 : 16 ≤ t) (hT1 : exploreThresholdT1 2 1 C < (Nat.floor (Real.sqrt t) : ℝ))
    (hC4 : (4 * C + 1) ^ 4 ≤ (t : ℝ)) :
    let rSeq : ℕ → ℝ := fun u ↦
      if u = 0 then 0 else 2 * (3 * Real.sqrt u + C * Real.log u + C) / (u : ℝ)
    P.real (regretBoundedEvent 𝒢 δ (canonPred (K := 2) (fun _ _ ↦ (0 : ℝ))) canonX₁ canonX₂ 1
        rSeq t)ᶜ ≤ 88 * (((t : ℝ) ^ 2)⁻¹) := by
  intro rSeq
  have hC_nn : 0 ≤ C := by linarith
  let ℱ := canonFiltration 2 Bool
  let pred : ℕ → Fin 2 → CanonSpace 2 Bool → Bool → ℝ := canonPred (K := 2) (fun _ _ ↦ 0)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  let m : ℕ := Nat.floor (Real.sqrt t)
  have hm_le : (m : ℝ) ≤ Real.sqrt t := Nat.floor_le (Real.sqrt_nonneg t)
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast ht16)
  have hm_ge3 : 3 ≤ m := Nat.le_floor (by norm_num; linarith [hsqrt_ge4])
  have hbad0 : P.real {ω | sourceCount δ 0 m ω = 0} ≤ 64 * (((t : ℝ) ^ 2)⁻¹) := by
    have hlog_m : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have h1 : P.real {ω | sourceCount δ 0 m ω = 0} ≤
        P.real {ω | (sourceCount δ 0 m ω : ℝ) < 1 * Real.log m} :=
      measureReal_mono fun ω (hω : sourceCount δ 0 m ω = 0) ↦ by simp [hω, hlog_m]
    have h2 := sourceCount_lt_log_le_proposed (K := 2) (L := 1) (c₁ := 1) (by norm_num) hSrc hPol
      zero_lt_one (by norm_num) hC_ge.ge 0 hT1
    have hm5 : (t : ℝ) ^ 2 / 32 ≤ (m : ℝ) ^ 5 := by
      have hsq4 : (Real.sqrt t) ^ 4 = (t : ℝ) ^ 2 := by
        rw [show (Real.sqrt t) ^ 4 = (Real.sqrt t ^ 2) ^ 2 by ring, Real.sq_sqrt ht_pos.le]
      have hsq5 : (Real.sqrt t) ^ 4 ≤ (Real.sqrt t) ^ 5 := by
        rw [pow_succ]; nlinarith [pow_nonneg (Real.sqrt_nonneg t) 4, hsqrt_ge4]
      have hp5 : (Real.sqrt t / 2) ^ 5 ≤ (m : ℝ) ^ 5 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Nat.lt_floor_add_one (Real.sqrt t)]) 5
      linarith [show (Real.sqrt t / 2) ^ 5 = (Real.sqrt t) ^ 5 / 32 by ring]
    exact (h1.trans h2).trans <|
      (div_le_div_of_nonneg_left zero_le_two (by positivity) hm5).trans_eq
        (by field_simp [ht_pos.ne']; ring)
  let ind1 : ℕ → CanonSpace 2 Bool → ℝ := fun s ↦ {ω | δ s ω = 1}.indicator (fun _ ↦ 1)
  let p1 : ℕ → CanonSpace 2 Bool → ℝ := fun s ↦ P[ind1 s | ℱ s]
  let d : ℕ → CanonSpace 2 Bool → ℝ := fun s ω ↦ ind1 s ω - p1 s ω
  have hsel1 : ∀ s, MeasurableSet {ω | δ s ω = 1} :=
    fun s ↦ ℱ.le (s + 1) _ (hSrc.measurableSet_selection s 1)
  have hd_meas : ∀ s < t, StronglyMeasurable[ℱ (s + 1)] (d s) := fun s _ ↦
    (stronglyMeasurable_const.indicator (hSrc.measurableSet_selection s 1)).sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ s)))
  have hp1_Icc : ∀ s, ∀ᵐ ω ∂P, 0 ≤ p1 s ω ∧ p1 s ω ≤ 1 := fun s ↦ by
    have hpos : ∀ᵐ ω ∂P, 0 ≤ p1 s ω :=
      condExp_nonneg (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    have hle1 : p1 s ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
      simpa only [condExp_const (ℱ.le s) (1 : ℝ)] using condExp_mono (μ := P)
        ((integrable_const (1 : ℝ)).indicator (hsel1 s)) (integrable_const 1)
        (ae_of_all _ fun ω ↦ by by_cases h : δ s ω = 1 <;> simp [h]) (m := ℱ s)
    filter_upwards [hpos, hle1] with ω ha hb
    exact ⟨ha, hb⟩
  have hd_bdd : ∀ s, ∀ᵐ ω ∂P, |d s ω| ≤ 1 := fun s ↦ by
    filter_upwards [hp1_Icc s] with ω ⟨ha, hb⟩
    dsimp only [d, ind1]; by_cases h : δ s ω = 1 <;> simp [h, abs_le] <;> constructor <;> linarith
  have hd_L2 : ∀ s < t, MemLp (d s) 2 P := fun s hs ↦
    MemLp.of_bound ((hd_meas s hs).mono (ℱ.le (s + 1))).aestronglyMeasurable 1
      (by filter_upwards [hd_bdd s] with ω hω; simpa only [Real.norm_eq_abs] using hω)
  have hd_zero : ∀ s < t, P[d s | ℱ s] =ᵐ[P] 0 := fun s _ ↦ by
    have hce := condExp_of_stronglyMeasurable (ℱ.le s)
      (stronglyMeasurable_condExp (μ := P) (m := ℱ s) (f := ind1 s)) integrable_condExp
    filter_upwards [condExp_sub ((integrable_const (1 : ℝ)).indicator (hsel1 s))
      integrable_condExp (ℱ s)] with ω hω
    change P[ind1 s - p1 s | ℱ s] ω = 0; rw [hω, Pi.sub_apply, hce, sub_self]
  let v : ℝ := C * Real.log t + C
  have hv_pos : 0 < v := by
    have hlog_nn : 0 ≤ C * Real.log t :=
      mul_nonneg hC_nn (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t)))
    dsimp only [v]; linarith
  have hvar : ∀ᵐ ω ∂P, ∑ s ∈ Finset.range t, P[fun ω' ↦ (d s ω') ^ 2 | ℱ s] ω ≤ v := by
    filter_upwards [ae_all_iff.mpr fun s ↦ ce5_condSq_le hC_nn hSrc hPol s] with ω hω
    exact (Finset.sum_le_sum fun s _ ↦ hω s).trans (sum_exploreRate_le hC_gt1 (by omega))
  have hv_le_sqrt : v ≤ Real.sqrt t := ce5_v_le_sqrt hC4 hC_nn
  have hp_sum_ae : ∀ᵐ ω ∂P, 0 < sourceCount δ 0 m ω →
      ∑ s ∈ Finset.range t, p1 s ω ≤ Real.sqrt t + v := by
    filter_upwards [ae_all_iff.mpr hp1_Icc, ae_all_iff.mpr fun s ↦ hPol s 1] with ω hp hpol hpos0
    have hterm : ∀ s ∈ Finset.range t,
        p1 s ω ≤ (if s < m then (1 : ℝ) else 0) + exploreRate C s := by
      intro s _; split_ifs with hsm
      · linarith [(hp s).2, exploreRate_nonneg hC_nn s]
      · have hpos_s : 0 < sourceCount δ 0 s ω :=
          lt_of_lt_of_le hpos0 (monotone_sourceCount δ 0 ω (not_lt.mp hsm))
        have hμ0 : sourceEmpiricalMean δ pred canonX₁ canonX₂ 0 s ω = ((0 : ℝ) : WithBot ℝ) := by
          rw [sourceEmpiricalMean_eq_coe_of_pos hpos_s, WithBot.coe_eq_coe,
            Finset.sum_eq_zero fun r _ ↦ by
              split_ifs
              · simp [roundDiff_def, pred, canonPred_apply]
              · rfl, zero_div]
        have hμ1 : sourceEmpiricalMean δ pred canonX₁ canonX₂ 1 s ω ≤ ((0 : ℝ) : WithBot ℝ) := by
          rw [sourceEmpiricalMean_def]; split_ifs
          · exact bot_le
          · rw [WithBot.coe_le_coe, Finset.sum_eq_zero fun r _ ↦ by
                split_ifs
                · simp [roundDiff_def, pred, canonPred_apply]
                · rfl, zero_div]
        have hexp0 : exploitSource δ pred canonX₁ canonX₂ s ω = 0 := by
          rw [exploitSource_eq_iff]
          exact ⟨fun k ↦ by fin_cases k; exacts [le_rfl, hμ0 ▸ hμ1], fun k hk ↦ nomatch hk⟩
        have hp_eq : p1 s ω = exploreRate C s / 2 := by
          dsimp [p1, ind1]; rw [hpol s, hexp0]; norm_num
        linarith [exploreRate_nonneg hC_nn s]
    have hcard : ∑ s ∈ Finset.range t, (if s < m then (1 : ℝ) else 0) ≤ (m : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_le_card (t := Finset.range m) fun s hs ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hs).2).trans_eq (Finset.card_range m)
    calc ∑ s ∈ Finset.range t, p1 s ω
        ≤ (∑ s ∈ Finset.range t, if s < m then (1 : ℝ) else 0) +
            ∑ s ∈ Finset.range t, exploreRate C s := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hterm
      _ ≤ Real.sqrt t + v :=
          add_le_add (hcard.trans hm_le) (sum_exploreRate_le hC_gt1 (by omega))
  have hbern : P.real {ω | 2 * Real.sqrt t ≤ ∑ s ∈ Finset.range t, d s ω} ≤
      24 * (((t : ℝ) ^ 2)⁻¹) := by
    have hb := martingale_bernstein_one_sided hd_meas
      (fun s hs ↦ (hd_L2 s hs).integrable one_le_two)
      hd_zero hd_L2 zero_le_one (fun s _ ↦ (hd_bdd s).mono fun ω hω ↦ (le_abs_self _).trans hω)
      hv_pos hvar (by positivity : 0 ≤ 2 * Real.sqrt t)
    have hexp_le : Real.exp (-(2 * Real.sqrt t) ^ 2 / (2 * (v + 1 * (2 * Real.sqrt t) / 3))) ≤
        Real.exp (-Real.sqrt t) := Real.exp_le_exp.mpr <| by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      have h4 : (2 * Real.sqrt t) ^ 2 = 4 * Real.sqrt t * Real.sqrt t := by ring
      nlinarith [Real.sqrt_nonneg t]
    have h24 : Real.exp (-Real.sqrt t) ≤ 24 * (((t : ℝ) ^ 2)⁻¹) := by
      have h1 : (t : ℝ) ^ 2 / 24 ≤ Real.exp (Real.sqrt t) := by
        have := Real.pow_div_factorial_le_exp (Real.sqrt t) (Real.sqrt_nonneg t) 4
        simpa [show (Real.sqrt t) ^ 4 = (t : ℝ) ^ 2 by
          rw [show (Real.sqrt t) ^ 4 = (Real.sqrt t ^ 2) ^ 2 by ring, Real.sq_sqrt ht_pos.le],
          Nat.factorial] using this
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 24 * (((t : ℝ) ^ 2)⁻¹))
      linarith [show 24 * (((t : ℝ) ^ 2)⁻¹) * ((t : ℝ) ^ 2 / 24) = 1 by field_simp [ht_pos.ne']]
    exact hb.trans (hexp_le.trans h24)
  have hr_eq : (t : ℝ) * rSeq t = 2 * (3 * Real.sqrt t + v) := by
    dsimp only [rSeq, v]; simp only [show t ≠ 0 by omega, ↓reduceIte]
    field_simp [ht_pos.ne']; ring
  have hbad_sub : P.real (regretBoundedEvent 𝒢 δ pred canonX₁ canonX₂ 1 rSeq t)ᶜ ≤
      P.real {ω | sourceCount δ 0 m ω = 0} +
        P.real {ω | 2 * Real.sqrt t ≤ ∑ s ∈ Finset.range t, d s ω} := by
    have hmono_ae : (regretBoundedEvent 𝒢 δ pred canonX₁ canonX₂ 1 rSeq t)ᶜ ≤ᵐ[P]
        ({ω | sourceCount δ 0 m ω = 0} ∪
          {ω | 2 * Real.sqrt t ≤ ∑ s ∈ Finset.range t, d s ω}) := by
      filter_upwards [hp_sum_ae] with ω hp_le hbad
      by_cases hm0 : sourceCount δ 0 m ω = 0
      · exact Or.inl hm0
      · refine Or.inr ?_
        rw [Set.mem_compl_iff, regretBoundedEvent_def, Set.mem_ofPred_eq, not_le] at hbad
        have hreg_lt := (lt_div_iff₀ ht_pos).mp hbad
        have hreg_le := indivRegret_le_two_mul_sourceCount h𝒢 δ
          (pred := (canonPred (K := 2) (fun _ _ ↦ 0))) hpred canonX₁ canonX₂ 1 t ω
        have hcnt_gt : 3 * Real.sqrt t + v < (sourceCount δ 1 t ω : ℝ) := by linarith
        have hsum_d : ∑ s ∈ Finset.range t, d s ω =
            (sourceCount δ 1 t ω : ℝ) - ∑ s ∈ Finset.range t, p1 s ω := by
          simp only [d, Finset.sum_sub_distrib, sourceCount_def, Nat.cast_sum]
          congr 1; exact Finset.sum_congr rfl fun s _ ↦ by
            dsimp [ind1]; by_cases h : δ s ω = 1 <;> simp [h]
        change 2 * Real.sqrt t ≤ ∑ s ∈ Finset.range t, d s ω
        have hp_le' := hp_le (Nat.pos_of_ne_zero hm0)
        linarith
    exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hmono_ae)).trans
      (measureReal_union_le _ _)
  exact (hbad_sub.trans (add_le_add hbad0 hbern)).trans_eq (by ring)

/-- Counterexample showing that the summable vanishing average-regret condition
`rSeq t → 0` and `∑ P.real (regretBoundedEvent ... aStar rSeq t)ᶜ < ∞` alone (without an
`O(√N_{a*,t})` individual regret bound) does not yield a finite expected stopping time: under the
constant zero prediction strategy `pred ≡ 0` on a genuine 2-source instance with `aStar = 1`,
`indivRegret / t` is `O((√t + log t) / t)` with summable failure probabilities, yet
`wealthProcess ≡ 1` and `asn2tStoppingTime = ⊤` everywhere (`∫⁻ τ ∂P = ⊤` for all `α ∈ (0, 1)`). -/
theorem counterexample_expected_stopping_time_without_sqrt_regret :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (P₁ P₂ : Fin 2 → Measure Bool) (𝒢 : Set (Bool → ℝ))
      (δ : ℕ → Ω → Fin 2) (pred : ℕ → Fin 2 → Ω → Bool → ℝ)
      (X₁ X₂ : ℕ → Fin 2 → Ω → Bool) (aStar : Fin 2) (gStar : Bool → ℝ)
      (C : ℝ) (rSeq : ℕ → ℝ),
      IsProbabilityMeasure P ∧ (∀ k, IsProbabilityMeasure (P₁ k)) ∧
      (∀ k, IsProbabilityMeasure (P₂ k)) ∧ GlobalAlt P₁ P₂ ∧
      IsBoundedTestClass 𝒢 ∧ IsSymmetricTestClass 𝒢 ∧
      IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂ ∧ IsPredStrategy ℱ 𝒢 pred ∧
      C = proposedExploreConst 2 (suboptGap P₁ P₂ 𝒢 aStar) ∧
      IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C ∧
      IsWitnessFunc P₁ P₂ 𝒢 aStar gStar ∧ IsOptimalSource P₁ P₂ 𝒢 aStar ∧
      0 < discrepancy P₁ P₂ 𝒢 aStar ∧ 0 < suboptGap P₁ P₂ 𝒢 aStar ∧
      Tendsto rSeq atTop (𝓝 0) ∧
      Summable (fun t : ℕ ↦ P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar rSeq t)ᶜ) ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        (∀ ω, asn2tStoppingTime (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω = ⊤) ∧
        ∫⁻ ω, ENat.toENNReal
          (asn2tStoppingTime (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω) ∂P =
            ⊤ := by
  let 𝒢 : Set (Bool → ℝ) := {boolTestG, -boolTestG, 0}
  have h𝒢 : IsBoundedTestClass 𝒢 := ⟨⟨0, Or.inr (Or.inr rfl)⟩, by
    rintro f (rfl | rfl | rfl)
    · exact ⟨Measurable.of_discrete, fun b ↦ by
        cases b <;> simp only [boolTestG_apply, ↓reduceIte, Bool.false_eq_true] <;> norm_num⟩
    · exact ⟨Measurable.of_discrete, fun b ↦ by
        cases b <;> simp only [Pi.neg_apply, boolTestG_apply, ↓reduceIte, Bool.false_eq_true] <;>
          norm_num⟩
    · exact ⟨measurable_const, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩⟩
  have hSym : IsSymmetricTestClass 𝒢 := by
    rintro f (rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · rw [neg_neg]; exact Set.mem_insert _ _
    · rw [neg_zero]; exact Or.inr (Or.inr rfl)
  let P₁ : Fin 2 → Measure Bool := fun k ↦ if k = 1 then Measure.dirac true else Measure.dirac false
  let P₂ : Fin 2 → Measure Bool := fun _ ↦ Measure.dirac false
  have hP₁ : ∀ k, IsProbabilityMeasure (P₁ k) := fun k ↦ by
    fin_cases k <;> dsimp [P₁] <;> infer_instance
  have hP₂ : ∀ k, IsProbabilityMeasure (P₂ k) := fun _ ↦ inferInstance
  have hD0 : discrepancy P₁ P₂ 𝒢 0 = 0 := discrepancy_eq_zero_of_eq h𝒢 rfl
  have hm1g : pairMean P₁ P₂ 1 boolTestG = 1 := by
    simp only [pairMean_def, P₁, P₂, ↓reduceIte, integral_dirac, boolTestG_apply,
      Bool.false_eq_true]; norm_num
  have hD1 : discrepancy P₁ P₂ 𝒢 1 = 1 := le_antisymm (discrepancy_le_one hP₁ hP₂ h𝒢 1)
    (by simpa only [hm1g] using pairMean_le_discrepancy hP₁ hP₂ h𝒢 (Set.mem_insert boolTestG _) 1)
  have hgap : suboptGap P₁ P₂ 𝒢 1 = 1 := by
    rw [suboptGap_def, hD1, show {k : Fin 2 | k ≠ 1} = {0} by ext k; fin_cases k <;> simp,
      Set.image_singleton, csSup_singleton, hD0, sub_zero]
  let C : ℝ := proposedExploreConst 2 (suboptGap P₁ P₂ 𝒢 1)
  have hC_gt2 : 2 < C := (proposedExploreConst_ge (K := 2) (by norm_num)
    (by linarith : 0 < suboptGap P₁ P₂ 𝒢 1) le_rfl le_rfl).2.1
  have hC_nn : 0 ≤ C := by linarith
  let gPred : Fin 2 → Bool → ℝ := fun _ _ ↦ 0
  let P := canonMeas C hC_nn P₁ P₂; let ℱ := canonFiltration 2 Bool; let δ := canonSel gPred
  let pred : ℕ → Fin 2 → CanonSpace 2 Bool → Bool → ℝ := canonPred (K := 2) gPred
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_canonMeas hC_nn hP₁ hP₂
  have hSrc :=
    isConditionalPairedSource_canon (gPred := gPred) hC_nn hP₁ hP₂ fun _ ↦ measurable_const
  have hpred :=
    isPredStrategy_canonPred (gPred := gPred) ℱ h𝒢 fun _ ↦ Or.inr (Or.inr rfl)
  have hPol := isVanishingGreedyPolicy_canon (gPred := gPred) hC_nn hP₁ hP₂ h𝒢
    fun _ ↦ Or.inr (Or.inr rfl)
  let rSeq : ℕ → ℝ := fun t ↦
    if t = 0 then 0 else 2 * (3 * Real.sqrt t + C * Real.log t + C) / (t : ℝ)
  have hrSeq_tend : Tendsto rSeq atTop (𝓝 0) := ce5_rSeq_tendsto C
  have hReg_sum : Summable (fun t : ℕ ↦ P.real (regretBoundedEvent 𝒢 δ pred canonX₁ canonX₂ 1
      rSeq t)ᶜ) := by
    let T₁ : ℝ := exploreThresholdT1 2 1 C
    let N₀ : ℕ := max 16 (max ((Nat.floor T₁ + 2) ^ 2) ((Nat.floor (4 * C) + 2) ^ 4))
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      ((summable_nat_add_iff N₀).mpr
        ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left (88 : ℝ)))
    set t : ℕ := n + N₀
    have htN₀ : N₀ ≤ t := Nat.le_add_left N₀ n
    have ht16 : 16 ≤ t := (le_max_left _ _).trans htN₀
    have hm_gt_T₁ : T₁ < (Nat.floor (Real.sqrt t) : ℝ) := by
      have hsq : (Nat.floor T₁ + 2) ^ 2 ≤ t :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans htN₀
      have hm_ge : Nat.floor T₁ + 2 ≤ Nat.floor (Real.sqrt t) := Nat.le_floor <| by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]; exact Real.sqrt_le_sqrt (by exact_mod_cast hsq)
      have hm_ge' : (Nat.floor T₁ : ℝ) + 2 ≤ (Nat.floor (Real.sqrt t) : ℝ) := by
        exact_mod_cast hm_ge
      linarith [Nat.lt_floor_add_one T₁]
    have hC4 : (4 * C + 1) ^ 4 ≤ (t : ℝ) := by
      have h4_le : 4 * C + 1 ≤ ((Nat.floor (4 * C) : ℝ) + 2) := by
        linarith [Nat.lt_floor_add_one (4 * C)]
      have hpow_le : (4 * C + 1) ^ 4 ≤ (((Nat.floor (4 * C) + 2 : ℕ) : ℝ) ^ 4) := by
        push_cast; exact pow_le_pow_left₀ (by positivity) h4_le 4
      have ht_ge : ((Nat.floor (4 * C) + 2 : ℕ) : ℝ) ^ 4 ≤ (t : ℝ) := by
        exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans htN₀
      exact hpow_le.trans ht_ge
    exact ce5_bad_tail_le (by linarith) h𝒢 hP₁ hP₂ hSrc hPol hpred (by simp only [C, hgap]) ht16
      hm_gt_T₁ hC4
  refine ⟨CanonSpace 2 Bool, inferInstance, P, ℱ, P₁, P₂, 𝒢, δ, pred, canonX₁, canonX₂, 1,
    boolTestG, C, rSeq, inferInstance, hP₁, hP₂,
    globalAlt_of_discrepancy_pos h𝒢 ⟨1, by linarith⟩, h𝒢, hSym, hSrc, hpred, rfl, hPol,
    ⟨Set.mem_insert _ _, hm1g.trans hD1.symm⟩, fun k ↦ by fin_cases k <;> simp [hD0, hD1],
    by linarith, by linarith, hrSeq_tend, hReg_sum, fun α hα ↦ ?_⟩
  have htop : ∀ ω, asn2tStoppingTime
      (wealthProcess δ pred (onsBetPred δ pred canonX₁ canonX₂) canonX₁ canonX₂) α ω = ⊤ :=
    fun ω ↦ (asn2tStoppingTime_eq_top_iff ..).mpr fun t _ ↦ by
      have hprod : wealthProcess δ pred (onsBetPred δ pred canonX₁ canonX₂)
          canonX₁ canonX₂ t ω = 1 := by
        rw [wealthProcess_eq_prod]
        simp [selectedDiff_def, roundDiff_def, pred, canonPred_apply, gPred]
      rw [hprod, one_div]
      exact one_lt_inv_iff₀.mpr ⟨hα.1, hα.2⟩
  exact ⟨htop, by simp_rw [htop]; rw [lintegral_const, measure_univ, mul_one]; rfl⟩

end Counterexamples1To5

end Papers.arxiv_2512_22403

end
