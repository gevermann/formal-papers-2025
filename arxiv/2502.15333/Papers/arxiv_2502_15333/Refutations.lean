module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Bhattacharya, Pinki Pradhan, "Improved
   Sublinear-time Moment Estimation using Weighted Sampling", arXiv:2502.15333,
   https://arxiv.org/abs/2502.15333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15333.UpperBounds

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heavy-Light Estimator and Refutations of Theorems 1.2 / 4.1 and 1.7 / 5.1

Proves that the claimed `Ω(n^(1 - 1/t) · ln (1 / δ) / ε²)` lower bounds for `t > 1` in both the
proportional-sampling model (**Theorem 1.2**, `main.tex:152`; **Theorem 4.1**, `main.tex:291`) and
the hybrid-sampling model (**Theorem 1.7**, `main.tex:198`; **Theorem 5.1**, `main.tex:347`) of
`arXiv:2502.15333` are false.

The paper's lower-bound construction (`main.tex:305-308`) sets
`n₂ = n · ε^((2t - 1)/(t - 1)) / (n + ε^((2t - 1)/(t - 1)))`, which lies strictly in `(0, 1)` for
every `n ≥ 1`, `t > 1`, and `ε ∈ (0, 1)` (`paper_lower_bound_n2_lt_one`). Moreover, no valid
integer construction can prove `Ω(n^(1 - 1/t) · ln (1 / δ) / ε²)`: the explicit heavy-light
proportional-sampling algorithm `heavyLightMomentEstimator` achieves
`O((√n / ε) · ln (1 / δ) + (n^(1 - 1/t) / ε^(2/t)) · (ln (1 / δ) + ln (1 / ε)))` queries
(`heavyLightMomentEstimator_correct`, `heavyLightMomentEstimator_query_le`), strictly beating
`Ω(n^(1 - 1/t) · ln (1 / δ) / ε²)` for every `t > 1` (and uniformly in all `n ≥ 1` for every
`t ≥ 2`, refuting the claimed `Θ(n^(1 - 1/t) · ln (1 / δ) / ε²)` optimality).

## Main definitions

* `Papers.arxiv_2502_15333.heavyLightMomentEstimator`: four-stage heavy-light proportional
  sampling estimator for `t > 1`.

## Main results

* `Papers.arxiv_2502_15333.paper_lower_bound_n2_lt_one`: proves `0 < n₂ < 1` for the paper's
  parameter formula (`main.tex:307`).
* `Papers.arxiv_2502_15333.heavyLightMomentEstimator_correct`: `(ε, δ)`-correctness of
  `heavyLightMomentEstimator` for all `n ≥ 1`, `t > 1`, `ε, δ ∈ (0, 1)`.
* `Papers.arxiv_2502_15333.refute_theorem_lower_proportional_t_ge_two`,
  `refute_theorem_lower_proportional`: public disproofs of Theorem 1.2 (`main.tex:152`) and
  Theorem 4.1 (`main.tex:291`).
* `Papers.arxiv_2502_15333.refute_theorem_lower_hybrid_t_ge_two`,
  `refute_theorem_lower_hybrid`: public disproofs of Theorem 1.7 (`main.tex:198`) and
  Theorem 5.1 (`main.tex:347`).
* `Papers.arxiv_2502_15333.nonvacuity_standing_hypotheses`: unconditional non-degenerate
  intended-domain witness on `Fin 4`.
-/

public section

namespace Papers.arxiv_2502_15333

open Cslib Finset
open scoped ENNReal

/-! ### Diagnostic Witness: Paper's Section 4 Parameter `n₂` Lies in `(0, 1)` (`main.tex:307`) -/

/-- For every `n ≥ 1`, `t > 1`, and `ε ∈ (0, 1)`, the parameter
`n₂ = n · ε^((2t - 1)/(t - 1)) / (n + ε^((2t - 1)/(t - 1)))` from Section 4 (`main.tex:307`)
satisfies `0 < n₂ < 1`, so it is never a positive integer. -/
theorem paper_lower_bound_n2_lt_one {n : ℕ} {t ε : ℝ} (hn : 1 ≤ n) (ht : 1 < t)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let e : ℝ := ε ^ ((2 * t - 1) / (t - 1))
    let n₂ : ℝ := (n : ℝ) * e / ((n : ℝ) + e)
    0 < n₂ ∧ n₂ < 1 := by
  intro e n₂
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : 0 < (2 * t - 1) / (t - 1) := div_pos (by linarith) (by linarith)
  have he0 : 0 < e := Real.rpow_pos_of_pos hε0 _
  have he1 : e < 1 := Real.rpow_lt_one hε0.le hε1 hexp
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]
  nlinarith

/-! ### Heavy-Light Proportional Sampling Estimator for `t > 1` -/

/-- Exact deduplicated heavy-element moment contribution computed purely from `mH` oracle replies
`x : Fin mH → Fin n × ℝ`: sums `p.2 ^ t` over all distinct observed pairs with `τ ≤ p.2`. -/
noncomputable def heavySumFromSamples {n mH : ℕ} (t τ : ℝ) (x : Fin mH → Fin n × ℝ) : ℝ :=
  ∑ p ∈ @Finset.filter _ (fun p : Fin n × ℝ => τ ≤ p.2) (Classical.decPred _)
      (@Finset.image _ _ (Classical.decEq _) x Finset.univ),
    (p.2) ^ t

/-- Step 3 subroutine: draw `mH` proportional samples and compute the deduplicated heavy-element
moment sum above threshold `τ`. -/
noncomputable def heavyCollectAlg {n : ℕ} (mH : ℕ) (t τ : ℝ) :
    ProbOracleComp (PropSampleSpec n) ℝ :=
  heavySumFromSamples t τ <$>
    OracleComp.replicateFin mH (ProbOracleComp.query (spec := PropSampleSpec n) ())

/-- Query budget of `heavyCollectAlg`: `mH` proportional samples. -/
theorem heavyCollectAlg_isQueryBounded {n mH : ℕ} {t τ : ℝ} :
    ProbOracleComp.IsQueryBounded (heavyCollectAlg (n := n) mH t τ) mH := by
  rw [heavyCollectAlg]
  have h := isQueryBounded_replicateFin
    (ProbOracleComp.IsQueryBounded.query (spec := PropSampleSpec n) ()) mH
  rw [mul_one] at h
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr h

/-- Truncated single-sample light-element statistic: `w(a)^t / p̃` if `w(a) < τ`, else `0`. -/
noncomputable def lightSampleEstVal {n : ℕ} (t τ wTilde : ℝ) (sample : Fin n × ℝ) : ℝ :=
  if sample.2 < τ then sampleEstVal t wTilde sample else 0

/-- Single batch for Step 4: averages `lightSampleEstVal` over `lL` proportional samples. -/
noncomputable def lightBatch {n : ℕ} (lL : ℕ) (t τ wTilde : ℝ) :
    ProbOracleComp (PropSampleSpec n) ℝ :=
  (fun (x : Fin lL → Fin n × ℝ) =>
    (∑ j : Fin lL, lightSampleEstVal t τ wTilde (x j)) / (lL : ℝ)) <$>
    OracleComp.replicateFin lL (ProbOracleComp.query (spec := PropSampleSpec n) ())

/-- Query budget of `lightBatch`: `lL` proportional samples. -/
theorem lightBatch_isQueryBounded {n lL : ℕ} {t τ wTilde : ℝ} :
    ProbOracleComp.IsQueryBounded (lightBatch (n := n) lL t τ wTilde) lL := by
  rw [lightBatch]
  have h := isQueryBounded_replicateFin
    (ProbOracleComp.IsQueryBounded.query (spec := PropSampleSpec n) ()) lL
  rw [mul_one] at h
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr h

/-- Batch size for Step 1 (rough `(1/2, δ/4)` moment estimation). -/
noncomputable def hlRoughBatch (n : ℕ) (t : ℝ) : ℕ :=
  Nat.ceil (192 * (n : ℝ) ^ (1 - 1 / t))

/-- Sample count `mH` for Step 3 (exact heavy-hitter collection). -/
noncomputable def hlHeavySamples (n : ℕ) (t ε δ : ℝ) : ℕ :=
  Nat.ceil (2 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (8 / (ε ^ 2 * δ)))

/-- Batch size `lL` for Step 4 (truncated light-element estimation). -/
noncomputable def hlLightBatch (n : ℕ) (t ε : ℝ) : ℕ :=
  Nat.ceil (16 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)))

/-- Total query budget of `heavyLightMomentEstimator`. -/
noncomputable def hlTotalQueries (n : ℕ) (t ε δ : ℝ) : ℕ :=
  (medianRepCount (δ / 8) * sumBatchSize n (1 / 4) +
    medianRepCount (δ / 8) * hlRoughBatch n t) +
  (medianRepCount (δ / 4) * sumBatchSize n (ε / 4)) +
  hlHeavySamples n t ε δ +
  (medianRepCount (δ / 4) * hlLightBatch n t ε)

/-- Explicit four-stage heavy-light proportional-sampling moment estimator for `t > 1`:
1. Rough `(1/2, δ/4)` estimate `ŝ` of `S_t` via Algorithm 1.
2. `(ε/4, δ/4)` estimate `W̃` of `W` via Beretta–Tětek.
3. Exact deduplicated heavy-element sum for `w(a) ≥ τ = ε^(2/t) · ŝ^(1/t)`.
4. Median-of-means truncated estimator for `w(a) < τ`. -/
noncomputable def heavyLightMomentEstimator (n : ℕ) (t ε δ : ℝ) :
    ProbOracleComp (PropSampleSpec n) ℝ :=
  momentEstimatorAlg n t (1 / 2) (δ / 4) (hlRoughBatch n t) >>= fun sHat =>
  sumEstimator n (ε / 4) (δ / 4) >>= fun wTilde =>
  let τ : ℝ := ε ^ (2 / t) * sHat ^ (1 / t)
  heavyCollectAlg (hlHeavySamples n t ε δ) t τ >>= fun heavyEst =>
  medianAmplify (medianRepCount (δ / 4)) (lightBatch (hlLightBatch n t ε) t τ wTilde) >>=
    fun lightEst =>
  pure (heavyEst + lightEst)

/-- Query budget of `heavyLightMomentEstimator`. -/
theorem heavyLightMomentEstimator_isQueryBounded (n : ℕ) (t ε δ : ℝ) :
    ProbOracleComp.IsQueryBounded (heavyLightMomentEstimator n t ε δ) (hlTotalQueries n t ε δ) := by
  rw [heavyLightMomentEstimator, hlTotalQueries]
  have h1 : ProbOracleComp.IsQueryBounded
      (momentEstimatorAlg n t (1 / 2) (δ / 4) (hlRoughBatch n t))
      (medianRepCount (δ / 8) * sumBatchSize n (1 / 4) +
        medianRepCount (δ / 8) * hlRoughBatch n t) := by
    have h := momentEstimatorAlg_isQueryBounded n t (1 / 2) (δ / 4) (hlRoughBatch n t)
    have h4 : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
    have h8 : (δ / 4) / 2 = δ / 8 := by ring
    rwa [h4, h8] at h
  have h2 := sumEstimator_isQueryBounded n (ε / 4) (δ / 4)
  have hbound := OracleComp.IsCostBounded.bind h1 fun sHat =>
    OracleComp.IsCostBounded.bind h2 fun wTilde =>
      OracleComp.IsCostBounded.bind (heavyCollectAlg_isQueryBounded (n := n)
          (mH := hlHeavySamples n t ε δ) (t := t) (τ := ε ^ (2 / t) * sHat ^ (1 / t)))
        fun heavyEst =>
          OracleComp.IsCostBounded.bind
            (medianAmplify_isQueryBounded (v := medianRepCount (δ / 4))
              (lightBatch_isQueryBounded (n := n)
                (lL := hlLightBatch n t ε) (t := t) (τ := ε ^ (2 / t) * sHat ^ (1 / t))
                (wTilde := wTilde)))
            fun lightEst => OracleComp.IsCostBounded.pure (heavyEst + lightEst) 0
  exact hbound.mono (by omega)

private lemma toOuterMeasure_biUnion_finset_le {α β : Type*} (p : PMF α)
    (s : Finset β) (f : β → Set α) :
    (p.toOuterMeasure (⋃ b ∈ s, f b)).toReal ≤ ∑ b ∈ s, (p.toOuterMeasure (f b)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ b ∈ insert a s, f b) = f a ∪ ⋃ b ∈ s, f b := by
      ext x; simp
    rw [hunion]
    have hsub := MeasureTheory.measure_union_le (μ := p.toOuterMeasure) (f a) (⋃ b ∈ s, f b)
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr
        ⟨Probability.PMF.toOuterMeasure_ne_top p _, Probability.PMF.toOuterMeasure_ne_top p _⟩)
      hsub
    rw [ENNReal.toReal_add (Probability.PMF.toOuterMeasure_ne_top p _)
      (Probability.PMF.toOuterMeasure_ne_top p _)] at hreal
    linarith

private lemma iid_avoid_prob {n m : ℕ} (μ : PMF (Fin n)) (a : Fin n) :
    ((Probability.PMF.iid μ m).toOuterMeasure {x : Fin m → Fin n | ∀ i : Fin m, x i ≠ a}).toReal =
      (1 - (μ a).toReal) ^ m := by
  classical
  rw [Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hterm : ∀ x : Fin m → Fin n,
      (Probability.PMF.iid μ m x).toReal * (if x ∈ {y | ∀ i, y i ≠ a} then (1 : ℝ) else 0) =
      ∏ i : Fin m, (if x i ≠ a then (μ (x i)).toReal else 0) := by
    intro x
    rw [Probability.PMF.iid_apply, ENNReal.toReal_prod]
    by_cases hall : ∀ i : Fin m, x i ≠ a
    · have hmem : x ∈ {y : Fin m → Fin n | ∀ i : Fin m, y i ≠ a} := hall
      simp only [hmem, ↓reduceIte, mul_one]
      exact Finset.prod_congr rfl fun i _ => by simp [hall i]
    · simp only [Set.mem_ofPred_eq, hall, ↓reduceIte, mul_zero]
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Fin n) => if b ≠ a then (μ b).toReal else 0)]
  have hsingle : ∑ b : Fin n, (if b ≠ a then (μ b).toReal else 0) = 1 - (μ a).toReal := by
    have htot : ∑ b : Fin n, (μ b).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun b _ => μ.apply_ne_top b)]
      have h1 := μ.tsum_coe
      rw [tsum_fintype] at h1
      rw [h1]
      simp
    have hsplit : ∑ b : Fin n, (μ b).toReal =
        (μ a).toReal + ∑ b ∈ Finset.univ.erase a, (μ b).toReal :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
    have heq : ∑ b : Fin n, (if b ≠ a then (μ b).toReal else 0) =
        ∑ b ∈ Finset.univ.erase a, (μ b).toReal := by
      rw [← Finset.sum_filter]
      congr 1
      ext b
      simp [Finset.mem_erase]
    linarith
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsingle]

/-- Step 3 correctness: conditioned on `ŝ ∈ [(1/2) S_t, (3/2) S_t]`, `heavyCollectAlg` returns
the exact heavy moment sum `∑_{w(a) ≥ τ} w(a)^t` except with probability at most `δ / 4`. -/
theorem heavyCollectAlg_fail_le {n : ℕ} {w : Fin n → ℝ} {t ε δ sHat : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (ht : 1 < t)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsHat : sHat ∈ approxEvent (moment w t) (1 / 2)) :
    let τ : ℝ := ε ^ (2 / t) * sHat ^ (1 / t)
    let H : Finset (Fin n) := Finset.univ.filter fun a => τ ≤ w a
    ((evalProp (heavyCollectAlg (hlHeavySamples n t ε δ) t τ) w hw hW).toOuterMeasure
      {y : ℝ | y ≠ ∑ a ∈ H, (w a) ^ t}).toReal ≤ δ / 4 := by
  classical
  intro τ H
  have ht0 : 0 < t := by linarith
  have hS : 0 < moment w t := moment_pos hw hW ht0
  have hn0 : 0 < n := card_pos_of_totalWeight_pos hW
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hsHat_bounds : (1 / 2 : ℝ) * moment w t ≤ sHat ∧ sHat ≤ (3 / 2 : ℝ) * moment w t := by
    have h := mem_approxEvent_iff.mp hsHat
    constructor <;> linarith
  have hsHat_pos : 0 < sHat := by linarith
  have hτ_pow_t : τ ^ t = ε ^ 2 * sHat := by
    dsimp only [τ]
    rw [Real.mul_rpow (Real.rpow_nonneg hε0.le _) (Real.rpow_nonneg hsHat_pos.le _),
      ← Real.rpow_mul hε0.le, ← Real.rpow_mul hsHat_pos.le]
    have h1 : (2 / t) * t = 2 := by field_simp [ht0.ne']
    have h2 : (1 / t) * t = 1 := by field_simp [ht0.ne']
    rw [h1, h2, Real.rpow_two, Real.rpow_one]
  have hτ_ge : (1 / 2 : ℝ) * ε ^ (2 / t) * (moment w t) ^ (1 / t) ≤ τ := by
    dsimp only [τ]
    have hhalf_pow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / t) := by
      have hexp : 1 / t ≤ 1 := (div_le_one ht0).mpr ht.le
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2 : ℝ) ^ (1 / t) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
    have hpow : ((1 / 2 : ℝ) * moment w t) ^ (1 / t) ≤ sHat ^ (1 / t) :=
      Real.rpow_le_rpow (by positivity) hsHat_bounds.1 (by positivity)
    rw [Real.mul_rpow (by norm_num) hS.le] at hpow
    calc (1 / 2 : ℝ) * ε ^ (2 / t) * (moment w t) ^ (1 / t)
        ≤ (1 / 2 : ℝ) ^ (1 / t) * ε ^ (2 / t) * (moment w t) ^ (1 / t) := by
          have : 0 ≤ ε ^ (2 / t) * (moment w t) ^ (1 / t) := by positivity
          nlinarith
      _ = ε ^ (2 / t) * ((1 / 2 : ℝ) ^ (1 / t) * (moment w t) ^ (1 / t)) := by ring
      _ ≤ ε ^ (2 / t) * sHat ^ (1 / t) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hε0.le _)
  have hH_card : (H.card : ℝ) ≤ 2 / ε ^ 2 := by
    have hsum_ge : (H.card : ℝ) * (ε ^ 2 / 2 * moment w t) ≤ moment w t := by
      have h1 : (H.card : ℝ) * (ε ^ 2 / 2 * moment w t) =
          ∑ _a ∈ H, (ε ^ 2 / 2 * moment w t) := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [h1]
      calc ∑ _a ∈ H, (ε ^ 2 / 2 * moment w t)
          ≤ ∑ a ∈ H, (w a) ^ t := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hwa : τ ≤ w a := (Finset.mem_filter.mp ha).2
            have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ τ) hwa ht0.le
            rw [hτ_pow_t] at hpow
            nlinarith [sq_nonneg ε]
        _ ≤ ∑ a : Fin n, (w a) ^ t :=
            Finset.sum_le_univ_sum_of_nonneg fun a => Real.rpow_nonneg (hw a) t
        _ = moment w t := (moment_eq_sum w t).symm
    rw [le_div_iff₀ (sq_pos_of_pos hε0)]
    nlinarith
  set μ := propSamplePMF w hw hW
  set mH : ℕ := hlHeavySamples n t ε δ
  have heval : evalProp (heavyCollectAlg mH t τ) w hw hW =
      (Probability.PMF.iid μ mH).map
        (fun x : Fin mH → Fin n => heavySumFromSamples t τ (fun i => (x i, w (x i)))) := by
    rw [heavyCollectAlg, evalProp_map, evalProp_replicateFin, evalProp_query,
      Probability.PMF.iid_map, PMF.map_comp]
    rfl
  rw [heval, toOuterMeasure_map_toReal]
  have hsub : ((fun x : Fin mH → Fin n => heavySumFromSamples t τ (fun i => (x i, w (x i)))) ⁻¹'
        {y : ℝ | y ≠ ∑ a ∈ H, (w a) ^ t}) ⊆
      ⋃ a ∈ H, {x : Fin mH → Fin n | ∀ i : Fin mH, x i ≠ a} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion] at hx ⊢
    by_contra hnone
    push Not at hnone
    apply hx
    have hfilt_eq :
        (Finset.univ.image (fun i : Fin mH => (x i, w (x i)))).filter
          (fun p : Fin n × ℝ => τ ≤ p.2) =
        H.image (fun a : Fin n => (a, w a)) := by
      ext ⟨a, v⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, H]
      constructor
      · rintro ⟨⟨i, hi⟩, hτv⟩
        have ha : x i = a := congr_arg Prod.fst hi
        have hv : w (x i) = v := congr_arg Prod.snd hi
        subst ha; subst hv
        exact ⟨x i, hτv, rfl⟩
      · rintro ⟨b, hτb, hpair⟩
        have hb : b = a := congr_arg Prod.fst hpair
        have hv : w b = v := congr_arg Prod.snd hpair
        subst hb; subst hv
        obtain ⟨i, hi⟩ := hnone b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hτb⟩)
        exact ⟨⟨i, by rw [hi]⟩, hτb⟩
    dsimp only [heavySumFromSamples]
    have hfilt_eq' :
        @Finset.filter _ (fun p : Fin n × ℝ => τ ≤ p.2) (Classical.decPred _)
            (@Finset.image _ _ (Classical.decEq _) (fun i : Fin mH => (x i, w (x i)))
              Finset.univ) =
          H.image (fun a : Fin n => (a, w a)) := by
      convert hfilt_eq
    rw [hfilt_eq', Finset.sum_image (fun a _ b _ hab => congr_arg Prod.fst hab)]
  have hmiss_le : ∀ a ∈ H,
      ((Probability.PMF.iid μ mH).toOuterMeasure {x : Fin mH → Fin n | ∀ i, x i ≠ a}).toReal ≤
        ε ^ 2 * δ / 8 := by
    intro a ha
    rw [iid_avoid_prob μ a, propSamplePMF_apply_toReal]
    have hwa : τ ≤ w a := (Finset.mem_filter.mp ha).2
    have hW_le := totalWeight_le_rpow_mul_moment_rpow hw ht
    have hpa_ge : (1 / 2 : ℝ) * (ε ^ (2 / t) / (n : ℝ) ^ (1 - 1 / t)) ≤ w a / totalWeight w := by
      have h1 : (1 / 2 : ℝ) * ε ^ (2 / t) * (moment w t) ^ (1 / t) ≤ w a := hτ_ge.trans hwa
      rw [le_div_iff₀ hW]
      calc (1 / 2 : ℝ) * (ε ^ (2 / t) / (n : ℝ) ^ (1 - 1 / t)) * totalWeight w
          ≤ (1 / 2 : ℝ) * (ε ^ (2 / t) / (n : ℝ) ^ (1 - 1 / t)) *
              ((n : ℝ) ^ (1 - 1 / t) * (moment w t) ^ (1 / t)) :=
            mul_le_mul_of_nonneg_left hW_le (by positivity)
        _ = (1 / 2 : ℝ) * ε ^ (2 / t) * (moment w t) ^ (1 / t) := by
            have hnp : (0 : ℝ) < (n : ℝ) ^ (1 - 1 / t) := Real.rpow_pos_of_pos hnR _
            field_simp [hnp.ne']
        _ ≤ w a := h1
    have hpa_le_one : w a / totalWeight w ≤ 1 := by
      rw [div_le_one hW, totalWeight_eq_sum]
      exact Finset.single_le_sum (fun b _ => hw b) (Finset.mem_univ a)
    have h1m_nonneg : 0 ≤ 1 - w a / totalWeight w := by linarith
    have hexp1 : 1 - w a / totalWeight w ≤ Real.exp (-(w a / totalWeight w)) := by
      have h := Real.add_one_le_exp (-(w a / totalWeight w))
      linarith
    have hlog_pos : 0 < Real.log (8 / (ε ^ 2 * δ)) := by
      refine Real.log_pos ?_
      rw [one_lt_div (by positivity)]
      nlinarith
    have hmH_ge : 2 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (8 / (ε ^ 2 * δ)) ≤
        (mH : ℝ) := Nat.le_ceil _
    have hprod_ge : Real.log (8 / (ε ^ 2 * δ)) ≤ (mH : ℝ) * (w a / totalWeight w) := by
      have hnp : (0 : ℝ) < (n : ℝ) ^ (1 - 1 / t) := Real.rpow_pos_of_pos hnR _
      have hεp : (0 : ℝ) < ε ^ (2 / t) := Real.rpow_pos_of_pos hε0 _
      calc Real.log (8 / (ε ^ 2 * δ))
          = (2 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (8 / (ε ^ 2 * δ))) *
              ((1 / 2 : ℝ) * (ε ^ (2 / t) / (n : ℝ) ^ (1 - 1 / t))) := by
            field_simp [hnp.ne', hεp.ne']
        _ ≤ (mH : ℝ) * (w a / totalWeight w) :=
            mul_le_mul hmH_ge hpa_ge (by positivity) (Nat.cast_nonneg mH)
    calc (1 - w a / totalWeight w) ^ mH
        ≤ (Real.exp (-(w a / totalWeight w))) ^ mH := pow_le_pow_left₀ h1m_nonneg hexp1 mH
      _ = Real.exp (-((mH : ℝ) * (w a / totalWeight w))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (8 / (ε ^ 2 * δ))) := Real.exp_le_exp.mpr (by linarith)
      _ = ε ^ 2 * δ / 8 := by
          rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 8 / (ε ^ 2 * δ)), inv_div]
  calc ((Probability.PMF.iid μ mH).toOuterMeasure
        ((fun x : Fin mH → Fin n => heavySumFromSamples t τ (fun i => (x i, w (x i)))) ⁻¹'
          {y : ℝ | y ≠ ∑ a ∈ H, (w a) ^ t})).toReal
      ≤ ((Probability.PMF.iid μ mH).toOuterMeasure
          (⋃ a ∈ H, {x : Fin mH → Fin n | ∀ i, x i ≠ a})).toReal :=
        toOuterMeasure_toReal_mono _ hsub
    _ ≤ ∑ a ∈ H,
          ((Probability.PMF.iid μ mH).toOuterMeasure {x : Fin mH → Fin n | ∀ i, x i ≠ a}).toReal :=
        toOuterMeasure_biUnion_finset_le _ H _
    _ ≤ ∑ _a ∈ H, (ε ^ 2 * δ / 8) := Finset.sum_le_sum hmiss_le
    _ = (H.card : ℝ) * (ε ^ 2 * δ / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 / ε ^ 2) * (ε ^ 2 * δ / 8) := mul_le_mul_of_nonneg_right hH_card (by positivity)
    _ = δ / 4 := by field_simp [hε0.ne']; ring

/-- Step 4 single-batch failure bound: conditioned on `ŝ ∈ [(1/2) S_t, (3/2) S_t]` and
`W̃ ∈ [(1 - ε/4) W, (1 + ε/4) W]`, `lightBatch` deviates from the light moment sum
`S_t^{light} = ∑_{w(a) < τ} w(a)^t` by more than `ε * S_t` with probability at most `1 / 3`. -/
theorem lightBatch_fail_le {n : ℕ} {w : Fin n → ℝ} {t ε sHat wTilde : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (ht : 1 < t)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsHat : sHat ∈ approxEvent (moment w t) (1 / 2))
    (hwTilde : wTilde ∈ approxEvent (totalWeight w) (ε / 4)) :
    let τ : ℝ := ε ^ (2 / t) * sHat ^ (1 / t)
    let L : Finset (Fin n) := Finset.univ.filter fun a => w a < τ
    ((evalProp (lightBatch (hlLightBatch n t ε) t τ wTilde) w hw hW).toOuterMeasure
      {y : ℝ | ¬(|y - ∑ a ∈ L, (w a) ^ t| ≤ ε * moment w t)}).toReal ≤ 1 / 3 := by
  classical
  intro τ L
  have ht0 : 0 < t := by linarith
  have hS : 0 < moment w t := moment_pos hw hW ht0
  have hn0 : 0 < n := card_pos_of_totalWeight_pos hW
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  set lL : ℕ := hlLightBatch n t ε
  have hlL_pos : 0 < lL := Nat.ceil_pos.mpr (by positivity)
  have hlLR : (0 : ℝ) < (lL : ℝ) := Nat.cast_pos.mpr hlL_pos
  have hlL_ge : 16 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) ≤ (lL : ℝ) := Nat.le_ceil _
  have hsHat_bounds : (1 / 2 : ℝ) * moment w t ≤ sHat ∧ sHat ≤ (3 / 2 : ℝ) * moment w t := by
    have h := mem_approxEvent_iff.mp hsHat
    constructor <;> linarith
  have hwT_bounds :
      (1 - ε / 4) * totalWeight w ≤ wTilde ∧ wTilde ≤ (1 + ε / 4) * totalWeight w := by
    have h := mem_approxEvent_iff.mp hwTilde
    constructor <;> linarith
  have hsHat_pos : 0 < sHat := by linarith
  have hwT_nonneg : 0 ≤ wTilde := by nlinarith
  set μ := propSamplePMF w hw hW
  let f : Fin n → ℝ := fun a => lightSampleEstVal t τ wTilde (a, w a)
  set m : ℝ := ∑ a : Fin n, (μ a).toReal * f a
  set S_L : ℝ := ∑ a ∈ L, (w a) ^ t
  have hSL_nonneg : 0 ≤ S_L := Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hw a) t
  have hSL_le : S_L ≤ moment w t := by
    rw [moment_eq_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun a => Real.rpow_nonneg (hw a) t
  have hm_eq : m = (wTilde / totalWeight w) * S_L := by
    dsimp only [m, S_L, L]
    rw [Finset.mul_sum, Finset.sum_filter]
    have hterm : ∀ a : Fin n,
        (μ a).toReal * f a =
          if w a < τ then (wTilde / totalWeight w) * (w a) ^ t else 0 := by
      intro a
      dsimp only [f, lightSampleEstVal]
      by_cases hlt : w a < τ
      · simp only [hlt, ↓reduceIte, μ, propSamplePMF_apply_toReal]
        rcases (hw a).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow ht0.ne', sampleEstVal_zero]
          simp
        · rw [sampleEstVal_eq_mul hpos]
          have hpow : w a * (w a) ^ (t - 1) = (w a) ^ t := by
            rw [mul_comm, ← Real.rpow_add_one hpos.ne', sub_add_cancel]
          calc w a / totalWeight w * (wTilde * (w a) ^ (t - 1))
              = (wTilde / totalWeight w) * (w a * (w a) ^ (t - 1)) := by ring
            _ = wTilde / totalWeight w * (w a) ^ t := by rw [hpow]
      · simp [hlt]
    simp_rw [hterm]
  have hm_bias : |m - S_L| ≤ (ε / 4) * moment w t := by
    rw [hm_eq, abs_le]
    have hlo : 1 - ε / 4 ≤ wTilde / totalWeight w := (le_div_iff₀ hW).mpr hwT_bounds.1
    have hhi : wTilde / totalWeight w ≤ 1 + ε / 4 := (div_le_iff₀ hW).mpr hwT_bounds.2
    constructor <;> nlinarith
  have hτ_tm1_le : τ ^ (t - 1) ≤ (3 / 2 : ℝ) * ε ^ (2 - 2 / t) * (moment w t) ^ (1 - 1 / t) := by
    dsimp only [τ]
    have h32 : ((3 / 2 : ℝ) * moment w t) ^ ((t - 1) / t) ≤
        (3 / 2 : ℝ) * (moment w t) ^ (1 - 1 / t) := by
      rw [Real.mul_rpow (by norm_num) hS.le]
      have hexp : (t - 1) / t = 1 - 1 / t := by field_simp [ht0.ne']
      rw [hexp]
      have h1le : 1 - 1 / t ≤ 1 := by
        have : 0 < 1 / t := by positivity
        linarith
      have hpow32 : (3 / 2 : ℝ) ^ (1 - 1 / t) ≤ (3 / 2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1le
      rw [Real.rpow_one] at hpow32
      exact mul_le_mul_of_nonneg_right hpow32 (Real.rpow_nonneg hS.le _)
    have hpow_s : (sHat ^ (1 / t)) ^ (t - 1) ≤ (3 / 2 : ℝ) * (moment w t) ^ (1 - 1 / t) := by
      rw [← Real.rpow_mul hsHat_pos.le]
      have hexp : (1 / t) * (t - 1) = (t - 1) / t := by ring
      rw [hexp]
      exact (Real.rpow_le_rpow hsHat_pos.le hsHat_bounds.2 (by positivity)).trans h32
    rw [Real.mul_rpow (Real.rpow_nonneg hε0.le _) (Real.rpow_nonneg hsHat_pos.le _),
      ← Real.rpow_mul hε0.le]
    have hexpε : (2 / t) * (t - 1) = 2 - 2 / t := by field_simp [ht0.ne']
    rw [hexpε]
    calc ε ^ (2 - 2 / t) * (sHat ^ (1 / t)) ^ (t - 1)
        ≤ ε ^ (2 - 2 / t) * ((3 / 2 : ℝ) * (moment w t) ^ (1 - 1 / t)) :=
          mul_le_mul_of_nonneg_left hpow_s (Real.rpow_nonneg hε0.le _)
      _ = (3 / 2 : ℝ) * ε ^ (2 - 2 / t) * (moment w t) ^ (1 - 1 / t) := by ring
  have hsec_le : ∑ a : Fin n, (μ a).toReal * (f a) ^ 2 ≤
      3 * ε ^ (2 - 2 / t) * (n : ℝ) ^ (1 - 1 / t) * (moment w t) ^ 2 := by
    have hterm_le : ∀ a : Fin n,
        (μ a).toReal * (f a) ^ 2 ≤ (wTilde ^ 2 / totalWeight w) * τ ^ (t - 1) * (w a) ^ t := by
      intro a
      dsimp only [f, lightSampleEstVal]
      by_cases hlt : w a < τ
      · simp only [hlt, ↓reduceIte, μ, propSamplePMF_apply_toReal]
        rcases (hw a).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow ht0.ne', sampleEstVal_zero]
          simp
        · rw [sampleEstVal_eq_mul hpos]
          have hpow_le : (w a) ^ (t - 1) ≤ τ ^ (t - 1) :=
            Real.rpow_le_rpow (hw a) hlt.le (by linarith)
          have hmerge : w a * ((w a) ^ (t - 1)) ^ 2 = (w a) ^ (t - 1) * (w a) ^ t := by
            rw [sq, ← mul_assoc, mul_comm (w a), ← Real.rpow_add_one hpos.ne', sub_add_cancel,
              mul_comm]
          calc w a / totalWeight w * (wTilde * (w a) ^ (t - 1)) ^ 2
              = (wTilde ^ 2 / totalWeight w) * (w a * ((w a) ^ (t - 1)) ^ 2) := by ring
            _ = (wTilde ^ 2 / totalWeight w) * ((w a) ^ (t - 1) * (w a) ^ t) := by rw [hmerge]
            _ ≤ (wTilde ^ 2 / totalWeight w) * (τ ^ (t - 1) * (w a) ^ t) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (hw a) t)) (by positivity)
            _ = wTilde ^ 2 / totalWeight w * τ ^ (t - 1) * (w a) ^ t := by ring
      · simp only [hlt, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
        have hτ0 : 0 ≤ τ := by positivity
        exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hτ0 _))
          (Real.rpow_nonneg (hw a) t)
    have hsum1 : ∑ a : Fin n, (μ a).toReal * (f a) ^ 2 ≤
        (wTilde ^ 2 / totalWeight w) * τ ^ (t - 1) * moment w t := by
      rw [moment_eq_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => hterm_le a
    have hwT_sq : wTilde ^ 2 / totalWeight w ≤ 2 * totalWeight w := by
      rw [div_le_iff₀ hW]
      have h14 : (1 + ε / 4) ^ 2 ≤ 2 := by nlinarith
      have hsq : wTilde ^ 2 ≤ ((1 + ε / 4) * totalWeight w) ^ 2 :=
        sq_le_sq' (by linarith) hwT_bounds.2
      nlinarith [sq_nonneg (totalWeight w)]
    have hW_le := totalWeight_le_rpow_mul_moment_rpow hw ht
    have hSmerge : (moment w t) ^ (1 / t) * (moment w t) ^ (1 - 1 / t) = moment w t := by
      rw [← Real.rpow_add hS]
      have : 1 / t + (1 - 1 / t) = 1 := by ring
      rw [this, Real.rpow_one]
    calc ∑ a : Fin n, (μ a).toReal * (f a) ^ 2
        ≤ (wTilde ^ 2 / totalWeight w) * τ ^ (t - 1) * moment w t := hsum1
      _ ≤ (2 * totalWeight w) * ((3 / 2 : ℝ) * ε ^ (2 - 2 / t) * (moment w t) ^ (1 - 1 / t)) *
            moment w t := by
          refine mul_le_mul_of_nonneg_right ?_ hS.le
          exact mul_le_mul hwT_sq hτ_tm1_le (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ ≤ (2 * ((n : ℝ) ^ (1 - 1 / t) * (moment w t) ^ (1 / t))) *
            ((3 / 2 : ℝ) * ε ^ (2 - 2 / t) * (moment w t) ^ (1 - 1 / t)) * moment w t := by
          refine mul_le_mul_of_nonneg_right ?_ hS.le
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith
      _ = 3 * ε ^ (2 - 2 / t) * (n : ℝ) ^ (1 - 1 / t) *
            ((moment w t) ^ (1 / t) * (moment w t) ^ (1 - 1 / t)) * moment w t := by ring
      _ = 3 * ε ^ (2 - 2 / t) * (n : ℝ) ^ (1 - 1 / t) * (moment w t) ^ 2 := by
          rw [hSmerge]; ring
  have heval : evalProp (lightBatch lL t τ wTilde) w hw hW =
      (Probability.PMF.iid μ lL).map (fun x => (∑ j : Fin lL, f (x j)) / (lL : ℝ)) := by
    rw [lightBatch, evalProp_map, evalProp_replicateFin, evalProp_query,
      Probability.PMF.iid_map, PMF.map_comp]
    rfl
  rw [heval, toOuterMeasure_map_toReal]
  have hsub : ((fun x : Fin lL → Fin n => (∑ j : Fin lL, f (x j)) / (lL : ℝ)) ⁻¹'
        {y : ℝ | ¬(|y - S_L| ≤ ε * moment w t)}) ⊆
      {x : Fin lL → Fin n |
        (3 * ε / 4) * moment w t < |(∑ j : Fin lL, f (x j)) / (lL : ℝ) - m|} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    have hgt : ε * moment w t < |(∑ j : Fin lL, f (x j)) / (lL : ℝ) - S_L| := lt_of_not_ge hx
    have htri : |(∑ j : Fin lL, f (x j)) / (lL : ℝ) - S_L| ≤
        |(∑ j : Fin lL, f (x j)) / (lL : ℝ) - m| + |m - S_L| := abs_sub_le _ m _
    linarith
  have hcheb :=
    chebyshev_iid_mean_fail_le μ f hlL_pos (by positivity : 0 < (3 * ε / 4) * moment w t)
  have hε_split : ε ^ (2 - 2 / t) / ε ^ 2 = (ε ^ (2 / t))⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_sub hε0]
    have : (2 - 2 / t) - 2 = -(2 / t) := by ring
    rw [this, Real.rpow_neg hε0.le]
  calc ((Probability.PMF.iid μ lL).toOuterMeasure
        ((fun x : Fin lL → Fin n => (∑ j : Fin lL, f (x j)) / (lL : ℝ)) ⁻¹'
          {y : ℝ | ¬(|y - S_L| ≤ ε * moment w t)})).toReal
      ≤ ((Probability.PMF.iid μ lL).toOuterMeasure
          {x : Fin lL → Fin n |
            (3 * ε / 4) * moment w t < |(∑ j : Fin lL, f (x j)) / (lL : ℝ) - m|}).toReal :=
        toOuterMeasure_toReal_mono _ hsub
    _ ≤ ((∑ a : Fin n, (μ a).toReal * (f a) ^ 2) - m ^ 2) /
          ((lL : ℝ) * ((3 * ε / 4) * moment w t) ^ 2) := hcheb
    _ ≤ (∑ a : Fin n, (μ a).toReal * (f a) ^ 2) /
          ((lL : ℝ) * ((3 * ε / 4) * moment w t) ^ 2) :=
        div_le_div_of_nonneg_right (by linarith [sq_nonneg m]) (by positivity)
    _ ≤ (3 * ε ^ (2 - 2 / t) * (n : ℝ) ^ (1 - 1 / t) * (moment w t) ^ 2) /
          ((lL : ℝ) * ((3 * ε / 4) * moment w t) ^ 2) :=
        div_le_div_of_nonneg_right hsec_le (by positivity)
    _ = (16 / 3 : ℝ) * (((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) / (lL : ℝ)) := by
        have hε2 : ε ^ (2 - 2 / t) = ε ^ 2 / ε ^ (2 / t) := by
          rw [eq_div_iff (Real.rpow_pos_of_pos hε0 _).ne', ← Real.rpow_two, ← Real.rpow_add hε0]
          congr 1; ring
        rw [hε2]
        have hεp : (0 : ℝ) < ε ^ (2 / t) := Real.rpow_pos_of_pos hε0 _
        field_simp [hlLR.ne', hε0.ne', hS.ne', hεp.ne']
        ring
    _ ≤ 1 / 3 := by
        have hdiv : ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) / (lL : ℝ) ≤ 1 / 16 := by
          rw [div_le_div_iff₀ hlLR (by norm_num : (0 : ℝ) < 16)]
          linarith
        linarith

/-- Correctness of `heavyLightMomentEstimator`: for all `n ≥ 1`, `t > 1`, `ε, δ ∈ (0, 1)`,
`heavyLightMomentEstimator n t ε δ` is an `(ε, δ)`-moment estimator for `S_t`. -/
theorem heavyLightMomentEstimator_correct {n : ℕ} {t ε δ : ℝ}
    (_hn : 1 ≤ n) (ht : 1 < t) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsMomentEstimator n t ε δ (heavyLightMomentEstimator n t ε δ) := by
  classical
  rw [isMomentEstimator_iff_fail_le]
  intro w hw hW
  have ht0 : 0 < t := by linarith
  have hS : 0 < moment w t := moment_pos hw hW ht0
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast card_pos_of_totalWeight_pos hW
  have hB1 : 1 ≤ (n : ℝ) ^ (1 - 1 / t) :=
    Real.one_le_rpow hnR (by have : 1 / t ≤ 1 := (div_le_one ht0).mpr ht.le; linarith)
  have hrough_pos : 0 < hlRoughBatch n t := Nat.ceil_pos.mpr (by positivity)
  have h1 :
      ((evalProp (momentEstimatorAlg n t (1 / 2) (δ / 4) (hlRoughBatch n t)) w hw hW).toOuterMeasure
        (approxEvent (moment w t) (1 / 2))ᶜ).toReal ≤ δ / 4 := by
    refine momentEstimatorAlg_fail_le hw hW (by linarith) (by norm_num) (by norm_num)
      (by linarith) hrough_pos (moment_ratio_le_t_gt_one hw hW ht) ?_
    have heq : 48 * (n : ℝ) ^ (1 - 1 / t) / (1 / 2 : ℝ) ^ 2 = 192 * (n : ℝ) ^ (1 - 1 / t) := by ring
    rw [heq]
    exact Nat.le_ceil _
  rw [heavyLightMomentEstimator, evalProp_bind]
  have hstep1 := toOuterMeasure_bind_fail_le
    (evalProp (momentEstimatorAlg n t (1 / 2) (δ / 4) (hlRoughBatch n t)) w hw hW)
    (fun sHat => evalProp (sumEstimator n (ε / 4) (δ / 4) >>= fun wTilde =>
      let τ := ε ^ (2 / t) * sHat ^ (1 / t)
      heavyCollectAlg (hlHeavySamples n t ε δ) t τ >>= fun heavyEst =>
      medianAmplify (medianRepCount (δ / 4)) (lightBatch (hlLightBatch n t ε) t τ wTilde) >>=
        fun lightEst => pure (heavyEst + lightEst)) w hw hW)
    (approxEvent (moment w t) (1 / 2))
    (approxEvent (moment w t) ε)ᶜ
    (by linarith : 0 ≤ 3 * δ / 4) h1 (fun sHat hsHat => by
      rw [evalProp_bind]
      have h2 := sumEstimator_fail_le w hw hW (by linarith : 0 < ε / 4) (by linarith : ε / 4 < 1)
        (by linarith : 0 < δ / 4)
      have hstep2 := toOuterMeasure_bind_fail_le
        (evalProp (sumEstimator n (ε / 4) (δ / 4)) w hw hW)
        (fun wTilde =>
          let τ := ε ^ (2 / t) * sHat ^ (1 / t)
          evalProp (heavyCollectAlg (hlHeavySamples n t ε δ) t τ >>= fun heavyEst =>
            medianAmplify (medianRepCount (δ / 4)) (lightBatch (hlLightBatch n t ε) t τ wTilde) >>=
              fun lightEst => pure (heavyEst + lightEst)) w hw hW)
        (approxEvent (totalWeight w) (ε / 4))
        (approxEvent (moment w t) ε)ᶜ
        (by linarith : 0 ≤ δ / 2) h2 (fun wTilde hwTilde => by
          dsimp only
          set τ : ℝ := ε ^ (2 / t) * sHat ^ (1 / t)
          set H : Finset (Fin n) := Finset.univ.filter fun a => τ ≤ w a
          set L : Finset (Fin n) := Finset.univ.filter fun a => w a < τ
          have hHL : ∑ a ∈ H, (w a) ^ t + ∑ a ∈ L, (w a) ^ t = moment w t := by
            rw [moment_eq_sum]
            have hL_eq : L = Finset.univ.filter fun a => ¬(τ ≤ w a) := by
              ext a; simp [L, not_le]
            rw [hL_eq]
            exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => τ ≤ w a)
              (fun a => (w a) ^ t)
          rw [evalProp_bind]
          have h3 := heavyCollectAlg_fail_le hw hW ht hε0 hε1 hδ0 hδ1 hsHat
          have h3' :
              ((evalProp (heavyCollectAlg (hlHeavySamples n t ε δ) t τ) w hw hW).toOuterMeasure
                ({y : ℝ | y = ∑ a ∈ H, (w a) ^ t})ᶜ).toReal ≤ δ / 4 := h3
          have hstep3 := toOuterMeasure_bind_fail_le
            (evalProp (heavyCollectAlg (hlHeavySamples n t ε δ) t τ) w hw hW)
            (fun heavyEst => evalProp
              (medianAmplify (medianRepCount (δ / 4))
                (lightBatch (hlLightBatch n t ε) t τ wTilde) >>=
                fun lightEst => pure (heavyEst + lightEst)) w hw hW)
            {y : ℝ | y = ∑ a ∈ H, (w a) ^ t}
            (approxEvent (moment w t) ε)ᶜ
            (by linarith : 0 ≤ δ / 4) h3' (fun heavyEst hheavy => by
              have hheq : heavyEst = ∑ a ∈ H, (w a) ^ t := hheavy
              rw [evalProp_bind]
              have hmap_eq :
                  ((evalProp (medianAmplify (medianRepCount (δ / 4))
                      (lightBatch (hlLightBatch n t ε) t τ wTilde)) w hw hW).bind
                    fun lightEst => evalProp (pure (heavyEst + lightEst)) w hw hW) =
                  (evalProp (medianAmplify (medianRepCount (δ / 4))
                      (lightBatch (hlLightBatch n t ε) t τ wTilde)) w hw hW).map
                    (fun lightEst => heavyEst + lightEst) := by
                simp only [evalProp_pure]
                rfl
              rw [hmap_eq, toOuterMeasure_map_toReal]
              have hev : ((fun lightEst => heavyEst + lightEst) ⁻¹'
                    (approxEvent (moment w t) ε)ᶜ) =
                  {y : ℝ | ¬(|y - ∑ a ∈ L, (w a) ^ t| ≤ ε * moment w t)} := by
                ext y
                simp only [Set.mem_preimage, Set.mem_compl_iff, mem_approxEvent_iff_abs_sub_le,
                  Set.mem_ofPred_eq, hheq]
                have hsub_eq : (∑ a ∈ H, (w a) ^ t) + y - moment w t = y - ∑ a ∈ L, (w a) ^ t := by
                  linarith [hHL]
                rw [hsub_eq]
              rw [hev]
              exact medianAmplify_fail_le (lightBatch (hlLightBatch n t ε) t τ wTilde) w hw hW
                (by linarith : 0 < δ / 4) (le_medianRepCount (δ / 4))
                (lightBatch_fail_le hw hW ht hε0 hε1 hsHat hwTilde))
          linarith)
      linarith)
  linarith

/-- Explicit query-count upper bound for `heavyLightMomentEstimator`: for all `n ≥ 1`, `t > 1`,
`ε ∈ (0, 1/2]`, and `δ ∈ (0, 1/2]`,
`hlTotalQueries n t ε δ ≤
  120000 * ((√n / ε) * log (1/δ) + (n^(1-1/t) / ε^(2/t)) * (log (1/δ) + log (1/ε)))`. -/
theorem heavyLightMomentEstimator_query_le {n : ℕ} {t ε δ : ℝ}
    (hn : 1 ≤ n) (ht : 1 < t) (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    (hlTotalQueries n t ε δ : ℝ) ≤
      120000 * ((Real.sqrt (n : ℝ) / ε) * Real.log (1 / δ) +
        ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * (Real.log (1 / δ) + Real.log (1 / ε))) := by
  have ht0 : 0 < t := by linarith
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlogδ_ge : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hδ0).mpr (by linarith))
  have hlogε_ge : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hε0).mpr (by linarith))
  have hlogδ_pos : 0 < Real.log (1 / δ) := by linarith
  have hlogε_pos : 0 < Real.log (1 / ε) := by linarith
  have hlog8δ : Real.log (8 / δ) ≤ 4 * Real.log (1 / δ) := by
    have h1 : Real.log (8 / δ) = 3 * Real.log 2 + Real.log (1 / δ) := by
      have : (8 / δ : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (1 / δ) := by ring
      rw [this, Real.log_mul (by positivity) (one_div_pos.mpr hδ0).ne', Real.log_pow]
      norm_num
    linarith
  have hlog4δ : Real.log (4 / δ) ≤ 3 * Real.log (1 / δ) := by
    have h1 : Real.log (4 / δ) = 2 * Real.log 2 + Real.log (1 / δ) := by
      have : (4 / δ : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (1 / δ) := by ring
      rw [this, Real.log_mul (by positivity) (one_div_pos.mpr hδ0).ne', Real.log_pow]
      norm_num
    linarith
  have hlog8εδ : Real.log (8 / (ε ^ 2 * δ)) ≤ 4 * Real.log (1 / δ) + 2 * Real.log (1 / ε) := by
    have h1 : Real.log (8 / (ε ^ 2 * δ)) = Real.log (8 / δ) + 2 * Real.log (1 / ε) := by
      have : (8 / (ε ^ 2 * δ) : ℝ) = (8 / δ) * (1 / ε) ^ (2 : ℕ) := by
        field_simp [hε0.ne', hδ0.ne']
      rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
    linarith
  have hB1 : 1 ≤ (n : ℝ) ^ (1 - 1 / t) :=
    Real.one_le_rpow hnR (by have : 1 / t ≤ 1 := (div_le_one ht0).mpr ht.le; linarith)
  have hεp_le : ε ^ (2 / t) ≤ 1 :=
    Real.rpow_le_one hε0.le (by linarith) (by positivity)
  have hεp_pos : 0 < ε ^ (2 / t) := Real.rpow_pos_of_pos hε0 _
  have hB_le_ratio : (n : ℝ) ^ (1 - 1 / t) ≤ (n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t) := by
    rw [le_div_iff₀ hεp_pos]
    have hmul := mul_le_mul_of_nonneg_left hεp_le (by linarith : (0 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / t))
    linarith
  have hratio_ge1 : 1 ≤ (n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t) := hB1.trans hB_le_ratio
  have h1div8 : 1 / (δ / 8) = 8 / δ := by field_simp [hδ0.ne']
  have h1div4 : 1 / (δ / 4) = 4 / δ := by field_simp [hδ0.ne']
  have hlog8_nonneg : 0 ≤ Real.log (8 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hlog4_nonneg : 0 ≤ Real.log (4 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hv8 : (medianRepCount (δ / 8) : ℝ) ≤ 200 * Real.log (1 / δ) := by
    have hlt := medianRepCount_lt (δ' := δ / 8) (by rw [h1div8]; linarith)
    rw [h1div8] at hlt
    linarith
  have hv4 : (medianRepCount (δ / 4) : ℝ) ≤ 150 * Real.log (1 / δ) := by
    have hlt := medianRepCount_lt (δ' := δ / 4) (by rw [h1div4]; linarith)
    rw [h1div4] at hlt
    linarith
  have hq1a : ((medianRepCount (δ / 8) * sumBatchSize n (1 / 4) : ℕ) : ℝ) ≤
      5600 * (Real.sqrt (n : ℝ) / ε) * Real.log (1 / δ) := by
    have h := sumEstimator_query_le hn (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
      (by linarith : 0 < δ / 8) (by linarith : δ / 8 ≤ 1 / 2)
    rw [h1div8] at h
    have hsqrt_le : Real.sqrt (n : ℝ) / (1 / 4 : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) / ε) := by
      have : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
      have hsq0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      calc Real.sqrt (n : ℝ) / (1 / 4 : ℝ) = 4 * Real.sqrt (n : ℝ) := by ring
        _ ≤ 2 * (Real.sqrt (n : ℝ) * (1 / ε)) := by
            have hmul := mul_le_mul_of_nonneg_left this hsq0
            linarith
        _ = 2 * (Real.sqrt (n : ℝ) / ε) := by ring
    calc ((medianRepCount (δ / 8) * sumBatchSize n (1 / 4) : ℕ) : ℝ)
        ≤ 350 * (Real.sqrt (n : ℝ) / (1 / 4 : ℝ)) * Real.log (8 / δ) := h
      _ ≤ 350 * (2 * (Real.sqrt (n : ℝ) / ε)) * (4 * Real.log (1 / δ)) := by
          have h0 : 0 ≤ Real.sqrt (n : ℝ) / (1 / 4 : ℝ) := by positivity
          have h1 : 350 * (Real.sqrt (n : ℝ) / (1 / 4 : ℝ)) ≤
              350 * (2 * (Real.sqrt (n : ℝ) / ε)) := by linarith
          exact mul_le_mul h1 hlog8δ (by linarith) (by positivity)
      _ = 2800 * (Real.sqrt (n : ℝ) / ε) * Real.log (1 / δ) := by ring
      _ ≤ 5600 * (Real.sqrt (n : ℝ) / ε) * Real.log (1 / δ) := by
          have : 0 ≤ (Real.sqrt (n : ℝ) / ε) * Real.log (1 / δ) := by positivity
          linarith
  have hq1b : ((medianRepCount (δ / 8) * hlRoughBatch n t : ℕ) : ℝ) ≤
      40000 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (1 / δ) := by
    have hr_le : (hlRoughBatch n t : ℝ) ≤ 193 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) := by
      have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 192 * (n : ℝ) ^ (1 - 1 / t))
      dsimp only [hlRoughBatch]
      linarith
    rw [Nat.cast_mul]
    calc (medianRepCount (δ / 8) : ℝ) * (hlRoughBatch n t : ℝ)
        ≤ (200 * Real.log (1 / δ)) * (193 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t))) :=
          mul_le_mul hv8 hr_le (Nat.cast_nonneg _) (by positivity)
      _ = 38600 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (1 / δ) := by ring
      _ ≤ 40000 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (1 / δ) := by
          have : 0 ≤ ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (1 / δ) := by positivity
          linarith
  have hq2 : ((medianRepCount (δ / 4) * sumBatchSize n (ε / 4) : ℕ) : ℝ) ≤
      4200 * (Real.sqrt (n : ℝ) / ε) * Real.log (1 / δ) := by
    have h := sumEstimator_query_le hn (by linarith : 0 < ε / 4) (by linarith : ε / 4 < 1)
      (by linarith : 0 < δ / 4) (by linarith : δ / 4 ≤ 1 / 2)
    rw [h1div4] at h
    calc ((medianRepCount (δ / 4) * sumBatchSize n (ε / 4) : ℕ) : ℝ)
        ≤ 350 * (Real.sqrt (n : ℝ) / (ε / 4)) * Real.log (4 / δ) := h
      _ = 1400 * (Real.sqrt (n : ℝ) / ε) * Real.log (4 / δ) := by ring
      _ ≤ 1400 * (Real.sqrt (n : ℝ) / ε) * (3 * Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left hlog4δ (by positivity)
      _ = 4200 * (Real.sqrt (n : ℝ) / ε) * Real.log (1 / δ) := by ring
  have hq3 : (hlHeavySamples n t ε δ : ℝ) ≤
      10 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * (Real.log (1 / δ) + Real.log (1 / ε)) := by
    have hpos_log : 0 ≤ Real.log (8 / (ε ^ 2 * δ)) := by
      have hε2_le : ε ^ 2 ≤ 1 := by
        have := mul_le_mul (by linarith : ε ≤ 1) (by linarith : ε ≤ 1) hε0.le zero_le_one
        linarith [sq ε]
      have hprod : ε ^ 2 * δ ≤ 1 := by
        have := mul_le_mul hε2_le (by linarith : δ ≤ 1) hδ0.le zero_le_one
        linarith
      exact Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
    have hlt := Nat.ceil_lt_add_one
      (mul_nonneg (by positivity) hpos_log :
        (0 : ℝ) ≤ 2 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (8 / (ε ^ 2 * δ)))
    dsimp only [hlHeavySamples]
    have hmul : 2 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (8 / (ε ^ 2 * δ)) ≤
        2 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) *
          (4 * Real.log (1 / δ) + 2 * Real.log (1 / ε)) :=
      mul_le_mul_of_nonneg_left hlog8εδ (by positivity)
    have h1le : (1 : ℝ) ≤
        ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * (Real.log (1 / δ) + Real.log (1 / ε)) :=
      one_le_mul_of_one_le_of_one_le hratio_ge1 (by linarith)
    have hre : 0 ≤ ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (1 / ε) := by positivity
    have hrd : 0 ≤ ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (1 / δ) := by positivity
    linarith
  have hq4 : ((medianRepCount (δ / 4) * hlLightBatch n t ε : ℕ) : ℝ) ≤
      3000 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (1 / δ) := by
    have hl_le : (hlLightBatch n t ε : ℝ) ≤ 17 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) := by
      have hlt := Nat.ceil_lt_add_one
        (by positivity : (0 : ℝ) ≤ 16 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)))
      dsimp only [hlLightBatch]
      linarith
    rw [Nat.cast_mul]
    calc (medianRepCount (δ / 4) : ℝ) * (hlLightBatch n t ε : ℝ)
        ≤ (150 * Real.log (1 / δ)) * (17 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t))) :=
          mul_le_mul hv4 hl_le (Nat.cast_nonneg _) (by positivity)
      _ = 2550 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (1 / δ) := by ring
      _ ≤ 3000 * ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (1 / δ) := by
          have : 0 ≤ ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (1 / δ) := by positivity
          linarith
  have hcast : (hlTotalQueries n t ε δ : ℝ) =
      ((medianRepCount (δ / 8) * sumBatchSize n (1 / 4) : ℕ) : ℝ) +
      ((medianRepCount (δ / 8) * hlRoughBatch n t : ℕ) : ℝ) +
      ((medianRepCount (δ / 4) * sumBatchSize n (ε / 4) : ℕ) : ℝ) +
      (hlHeavySamples n t ε δ : ℝ) +
      ((medianRepCount (δ / 4) * hlLightBatch n t ε : ℕ) : ℝ) := by
    simp only [hlTotalQueries, Nat.cast_add]
  rw [hcast]
  have ha0 : 0 ≤ (Real.sqrt (n : ℝ) / ε) * Real.log (1 / δ) := by positivity
  have hb0 : 0 ≤ ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (1 / δ) := by positivity
  have hc0 : 0 ≤ ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * Real.log (1 / ε) := by positivity
  linarith

/-! ### Public Disproofs of Theorems 1.2 / 4.1 (Proportional) and 1.7 / 5.1 (Hybrid) -/

private lemma rpow_mul_log_inv_le {ε η : ℝ} (hε0 : 0 < ε) (hη : 0 < η) :
    ε ^ (2 * η) * Real.log (1 / ε) ≤ ε ^ η / η := by
  have h1 : Real.log (1 / ε) = Real.log (ε ^ (-η)) / η := by
    rw [Real.log_rpow hε0, one_div, Real.log_inv]
    field_simp [hη.ne']
  have h2 : Real.log (ε ^ (-η)) ≤ ε ^ (-η) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hε0 (-η))]
  have h3 : Real.log (1 / ε) ≤ ε ^ (-η) / η := by
    rw [h1]
    exact div_le_div_of_nonneg_right h2 hη.le
  calc ε ^ (2 * η) * Real.log (1 / ε)
      ≤ ε ^ (2 * η) * (ε ^ (-η) / η) := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hε0.le _)
    _ = (ε ^ (2 * η) * ε ^ (-η)) / η := by ring
    _ = ε ^ η / η := by
        rw [← Real.rpow_add hε0]
        congr 2
        ring

/-- **Case-2 Refutation of Theorem 1.2 (`main.tex:152`) & Theorem 4.1 (`main.tex:291`) for all
`t ≥ 2` (uniformly in `n`)**: for every `t ≥ 2`, every lower-bound constant `c > 0`, every
`δ ∈ (0, 1/2]`, and every threshold `N₀ : ℝ → ℕ`, there exists `ε ∈ (0, 1/2]` such that for ALL
`n ≥ max (N₀ ε) 1`, there exists an `(ε, δ)`-moment estimator using strictly fewer than
`c * (n^(1 - 1/t) * ln (1 / δ) / ε²)` proportional samples. -/
theorem refute_theorem_lower_proportional_t_ge_two {t c δ : ℝ}
    (ht : 2 ≤ t) (hc : 0 < c) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (N₀ : ℝ → ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ n : ℕ, max (N₀ ε) 1 ≤ n →
        ∃ (alg : ProbOracleComp (PropSampleSpec n) ℝ) (q : ℕ),
          ProbOracleComp.IsQueryBounded alg q ∧
          IsMomentEstimator n t ε δ alg ∧
          (q : ℝ) < c * ((n : ℝ) ^ (1 - 1 / t) * Real.log (1 / δ) / ε ^ 2) := by
  have ht1 : 1 < t := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    have h2 : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
    linarith [Real.log_le_log (by norm_num) h2]
  have hlogδ_pos : 0 < Real.log (1 / δ) := by linarith
  set A : ℝ := 120000 * (2 + 2 / Real.log (1 / δ))
  have hA_pos : 0 < A := by positivity
  set s : ℝ := min (1 / 2) (c / (2 * A))
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_le : s ≤ 1 / 2 := min_le_left _ _
  set ε : ℝ := s ^ 2
  have hε0 : 0 < ε := sq_pos_of_pos hs_pos
  have hε2 : ε ≤ 1 / 2 := by nlinarith
  refine ⟨ε, hε0, hε2, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  refine ⟨heavyLightMomentEstimator n t ε δ, hlTotalQueries n t ε δ,
    heavyLightMomentEstimator_isQueryBounded n t ε δ,
    heavyLightMomentEstimator_correct hn1 ht1 hε0 (by linarith) hδ0 (by linarith), ?_⟩
  have hq := heavyLightMomentEstimator_query_le hn1 ht1 hε0 hε2 hδ0 hδ2
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (1 - 1 / t) := by
    rw [Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le hnR ?_
    have : 1 / t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ht
    linarith
  have hε_pow_ge : ε ≤ ε ^ (2 / t) := by
    have hexp : 2 / t ≤ 1 := (div_le_one (by linarith : 0 < t)).mpr ht
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ ε ^ (2 / t) := Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith) hexp
  have hε_inv_le : 1 / ε ^ (2 / t) ≤ 1 / ε := one_div_le_one_div_of_le hε0 hε_pow_ge
  have hpow0 : 0 ≤ (n : ℝ) ^ (1 - 1 / t) := Real.rpow_nonneg (by linarith) _
  have hlogε : ε * Real.log (1 / ε) ≤ 2 * s := by
    have h := rpow_mul_log_inv_le hε0 (by norm_num : (0 : ℝ) < 1 / 2)
    have h21 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [h21, Real.rpow_one, ← Real.sqrt_eq_rpow] at h
    have hsq : Real.sqrt ε = s := Real.sqrt_sq hs_pos.le
    rw [hsq] at h
    linarith
  have hratio_le : (hlTotalQueries n t ε δ : ℝ) ≤
      A * s * ((n : ℝ) ^ (1 - 1 / t) * Real.log (1 / δ) / ε ^ 2) := by
    have hterm1 : (Real.sqrt (n : ℝ) / ε) * Real.log (1 / δ) ≤
        ((n : ℝ) ^ (1 - 1 / t) / ε) * Real.log (1 / δ) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsqrt_le hε0.le) hlogδ_pos.le
    have hterm2 : ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * (Real.log (1 / δ) + Real.log (1 / ε)) ≤
        ((n : ℝ) ^ (1 - 1 / t) / ε) * (Real.log (1 / δ) + Real.log (1 / ε)) := by
      have hlogε0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hε_inv_le) hpow0
    have hsum_le :
        (Real.sqrt (n : ℝ) / ε) * Real.log (1 / δ) +
          ((n : ℝ) ^ (1 - 1 / t) / ε ^ (2 / t)) * (Real.log (1 / δ) + Real.log (1 / ε)) ≤
        ((n : ℝ) ^ (1 - 1 / t) / ε ^ 2) * (2 * ε * Real.log (1 / δ) + ε * Real.log (1 / ε)) := by
      have heq : ((n : ℝ) ^ (1 - 1 / t) / ε) * Real.log (1 / δ) +
          ((n : ℝ) ^ (1 - 1 / t) / ε) * (Real.log (1 / δ) + Real.log (1 / ε)) =
          ((n : ℝ) ^ (1 - 1 / t) / ε ^ 2) * (2 * ε * Real.log (1 / δ) + ε * Real.log (1 / ε)) := by
        field_simp [hε0.ne']
        ring
      linarith
    have hε_le_s : ε ≤ s := by nlinarith
    have hbrack : 2 * ε * Real.log (1 / δ) + ε * Real.log (1 / ε) ≤
        (2 + 2 / Real.log (1 / δ)) * s * Real.log (1 / δ) := by
      have heq : (2 + 2 / Real.log (1 / δ)) * s * Real.log (1 / δ) =
          2 * s * Real.log (1 / δ) + 2 * s := by
        field_simp [hlogδ_pos.ne']
      rw [heq]
      nlinarith
    calc (hlTotalQueries n t ε δ : ℝ)
        ≤ 120000 * (((n : ℝ) ^ (1 - 1 / t) / ε ^ 2) *
            (2 * ε * Real.log (1 / δ) + ε * Real.log (1 / ε))) := by linarith
      _ ≤ 120000 * (((n : ℝ) ^ (1 - 1 / t) / ε ^ 2) *
            ((2 + 2 / Real.log (1 / δ)) * s * Real.log (1 / δ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbrack (by positivity))
            (by norm_num)
      _ = A * s * ((n : ℝ) ^ (1 - 1 / t) * Real.log (1 / δ) / ε ^ 2) := by
          dsimp only [A]; ring
  have hAs_lt : A * s < c := by
    have hs_c : s ≤ c / (2 * A) := min_le_right _ _
    have h1 : A * s ≤ c / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * A)).mp hs_c
      linarith
    linarith
  have hpos_rhs : 0 < (n : ℝ) ^ (1 - 1 / t) * Real.log (1 / δ) / ε ^ 2 := by
    have hnp : 0 < (n : ℝ) ^ (1 - 1 / t) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  exact hratio_le.trans_lt (mul_lt_mul_of_pos_right hAs_lt hpos_rhs)

/-- **Case-2 Refutation of Theorem 1.2 (`main.tex:152`) & Theorem 4.1 (`main.tex:291`) for ALL
`t > 1`**: negates the simultaneous asymptotic lower bound
`Ω(n^(1 - 1/t) · ln (1 / δ) / ε²)` for every `t > 1`. -/
theorem refute_theorem_lower_proportional {t : ℝ} (ht : 1 < t) :
    ¬∃ (c ε₀ δ₀ : ℝ) (N₀ : ℕ),
        0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
        ∀ n : ℕ, N₀ ≤ n →
          ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            ∀ δ : ℝ, 0 < δ → δ < δ₀ →
              ∀ (alg : ProbOracleComp (PropSampleSpec n) ℝ) (q : ℕ),
                ProbOracleComp.IsQueryBounded alg q →
                IsMomentEstimator n t ε δ alg →
                c * ((n : ℝ) ^ (1 - 1 / t) * Real.log (1 / δ) / ε ^ 2) ≤ (q : ℝ) := by
  rintro ⟨c, ε₀, δ₀, N₀, hc, hε₀, _, hδ₀, _, hlb⟩
  set n : ℕ := max N₀ 1
  have hn1 : 1 ≤ n := le_max_right N₀ 1
  have hnN : N₀ ≤ n := le_max_left N₀ 1
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    have h2 : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
    linarith [Real.log_le_log (by norm_num) h2]
  have hlogδ_pos : 0 < Real.log (1 / δ) := by linarith
  set η : ℝ := 1 - 1 / t
  have hη_pos : 0 < η := by
    have : 1 / t < 1 := (div_lt_one (by linarith : 0 < t)).mpr ht
    linarith
  have hη_le1 : η ≤ 1 := by
    have : 0 < 1 / t := by positivity
    linarith
  set K : ℝ := 120000 * (Real.sqrt (n : ℝ) / (n : ℝ) ^ η + 1 + 1 / (η * Real.log (1 / δ)))
  have hK_pos : 0 < K := by positivity
  set s : ℝ := min (min (ε₀ / 2) (1 / 2)) (c / (2 * K))
  have hs_pos : 0 < s := lt_min (lt_min (by linarith) (by norm_num)) (by positivity)
  have hs_lt1 : s < 1 :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
  set ε : ℝ := s ^ (1 / η)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hs_pos (1 / η)
  have hε_le_s : ε ≤ s := by
    have h1le : 1 ≤ 1 / η := (one_le_div hη_pos).mpr hη_le1
    calc ε = s ^ (1 / η) := rfl
      _ ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hs_pos hs_lt1.le h1le
      _ = s := Real.rpow_one s
  have hε_lt : ε < ε₀ := lt_of_le_of_lt hε_le_s
    (lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith))
  have hε2 : ε ≤ 1 / 2 := le_trans hε_le_s (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_eta : ε ^ η = s := by
    dsimp only [ε]
    rw [← Real.rpow_mul hs_pos.le, one_div_mul_cancel hη_pos.ne', Real.rpow_one]
  have hq_upper := heavyLightMomentEstimator_query_le hn1 ht hε_pos hε2 hδ_pos hδ2
  have hq_lower := hlb n hnN ε hε_pos hε_lt δ hδ_pos hδ_lt
    (heavyLightMomentEstimator n t ε δ) (hlTotalQueries n t ε δ)
    (heavyLightMomentEstimator_isQueryBounded n t ε δ)
    (heavyLightMomentEstimator_correct hn1 ht hε_pos (by linarith) hδ_pos (by linarith))
  have h2t_eq : 2 - 2 / t = 2 * η := by dsimp only [η]; ring
  have hε_2t : ε ^ (2 - 2 / t) = s ^ 2 := by
    rw [h2t_eq, show (2 * η : ℝ) = η * (2 : ℕ) by ring, Real.rpow_mul hε_pos.le,
      Real.rpow_natCast, hε_eta]
  have hε_2t_le : ε ^ (2 - 2 / t) ≤ s := by rw [hε_2t]; nlinarith [hs_lt1.le]
  have hε_log : ε ^ (2 - 2 / t) * Real.log (1 / ε) ≤ s / η := by
    rw [h2t_eq, ← hε_eta]
    exact rpow_mul_log_inv_le hε_pos hη_pos
  have hnη_pos : 0 < (n : ℝ) ^ η := Real.rpow_pos_of_pos (by linarith) η
  have hεp_pos : 0 < ε ^ (2 / t) := Real.rpow_pos_of_pos hε_pos (2 / t)
  have hε_split : 1 / ε ^ (2 / t) = ε ^ (2 - 2 / t) / ε ^ 2 := by
    rw [div_eq_div_iff hεp_pos.ne' (sq_pos_of_pos hε_pos).ne', one_mul, ← Real.rpow_two,
      ← Real.rpow_add hε_pos]
    congr 1; ring
  have hbound : (hlTotalQueries n t ε δ : ℝ) ≤
      K * s * ((n : ℝ) ^ η * Real.log (1 / δ) / ε ^ 2) := by
    have h1 : (Real.sqrt (n : ℝ) / ε) * Real.log (1 / δ) ≤
        (Real.sqrt (n : ℝ) / (n : ℝ) ^ η) * s * ((n : ℝ) ^ η * Real.log (1 / δ) / ε ^ 2) := by
      have heq : (Real.sqrt (n : ℝ) / ε) * Real.log (1 / δ) =
          (Real.sqrt (n : ℝ) / (n : ℝ) ^ η) * ε * ((n : ℝ) ^ η * Real.log (1 / δ) / ε ^ 2) := by
        field_simp [hε_pos.ne', hnη_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hε_le_s (by positivity)) (by positivity)
    have h2 : ((n : ℝ) ^ η / ε ^ (2 / t)) * Real.log (1 / δ) ≤
        1 * s * ((n : ℝ) ^ η * Real.log (1 / δ) / ε ^ 2) := by
      have heq : ((n : ℝ) ^ η / ε ^ (2 / t)) * Real.log (1 / δ) =
          ε ^ (2 - 2 / t) * ((n : ℝ) ^ η * Real.log (1 / δ) / ε ^ 2) := by
        rw [div_eq_mul_one_div ((n : ℝ) ^ η), hε_split]
        ring
      rw [heq, one_mul]
      exact mul_le_mul_of_nonneg_right hε_2t_le (by positivity)
    have h3 : ((n : ℝ) ^ η / ε ^ (2 / t)) * Real.log (1 / ε) ≤
        (1 / (η * Real.log (1 / δ))) * s * ((n : ℝ) ^ η * Real.log (1 / δ) / ε ^ 2) := by
      have heq : ((n : ℝ) ^ η / ε ^ (2 / t)) * Real.log (1 / ε) =
          (ε ^ (2 - 2 / t) * Real.log (1 / ε)) * ((n : ℝ) ^ η / ε ^ 2) := by
        rw [div_eq_mul_one_div ((n : ℝ) ^ η), hε_split]
        ring
      have hrhs : (1 / (η * Real.log (1 / δ))) * s * ((n : ℝ) ^ η * Real.log (1 / δ) / ε ^ 2) =
          (s / η) * ((n : ℝ) ^ η / ε ^ 2) := by
        field_simp [hη_pos.ne', hlogδ_pos.ne', hε_pos.ne']
      rw [heq, hrhs]
      exact mul_le_mul_of_nonneg_right hε_log (by positivity)
    have hsum : (Real.sqrt (n : ℝ) / ε) * Real.log (1 / δ) +
        ((n : ℝ) ^ η / ε ^ (2 / t)) * (Real.log (1 / δ) + Real.log (1 / ε)) ≤
        (Real.sqrt (n : ℝ) / (n : ℝ) ^ η + 1 + 1 / (η * Real.log (1 / δ))) * s *
          ((n : ℝ) ^ η * Real.log (1 / δ) / ε ^ 2) := by
      rw [mul_add]
      linarith
    calc (hlTotalQueries n t ε δ : ℝ)
        ≤ 120000 * ((Real.sqrt (n : ℝ) / ε) * Real.log (1 / δ) +
            ((n : ℝ) ^ η / ε ^ (2 / t)) * (Real.log (1 / δ) + Real.log (1 / ε))) := hq_upper
      _ ≤ 120000 * ((Real.sqrt (n : ℝ) / (n : ℝ) ^ η + 1 + 1 / (η * Real.log (1 / δ))) * s *
            ((n : ℝ) ^ η * Real.log (1 / δ) / ε ^ 2)) := by linarith
      _ = K * s * ((n : ℝ) ^ η * Real.log (1 / δ) / ε ^ 2) := by dsimp only [K]; ring
  have hKs_lt : K * s < c := by
    have hs_c : s ≤ c / (2 * K) := min_le_right _ _
    have h1 : K * s ≤ c / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp hs_c
      linarith
    linarith
  have hpos_rhs : 0 < (n : ℝ) ^ η * Real.log (1 / δ) / ε ^ 2 := by positivity
  have hlt := hbound.trans_lt (mul_lt_mul_of_pos_right hKs_lt hpos_rhs)
  linarith

/-- **Case-2 Refutation of Theorem 1.7 (`main.tex:198`) & Theorem 5.1 (`main.tex:347`) for all
`t ≥ 2` (hybrid sampling, uniformly in `n`)**: lifting `heavyLightMomentEstimator` to the hybrid
model refutes the claimed `Ω(n^(1 - 1/t) · ln (1 / δ) / ε²)` hybrid-sampling lower bound. -/
theorem refute_theorem_lower_hybrid_t_ge_two {t c δ : ℝ}
    (ht : 2 ≤ t) (hc : 0 < c) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (N₀ : ℝ → ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ n : ℕ, max (N₀ ε) 1 ≤ n →
        ∃ (alg : ProbOracleComp (HybridSampleSpec n) ℝ) (q : ℕ),
          ProbOracleComp.IsQueryBounded alg q ∧
          IsHybridMomentEstimator n t ε δ alg ∧
          (q : ℝ) < c * ((n : ℝ) ^ (1 - 1 / t) * Real.log (1 / δ) / ε ^ 2) := by
  obtain ⟨ε, hε0, hε2, hall⟩ := refute_theorem_lower_proportional_t_ge_two ht hc hδ0 hδ2 N₀
  refine ⟨ε, hε0, hε2, fun n hn => ?_⟩
  obtain ⟨alg, q, hq, hest, hlt⟩ := hall n hn
  exact ⟨liftPropToHybrid alg, q, isQueryBounded_liftPropToHybrid hq, hest.toHybrid, hlt⟩

/-- **Case-2 Refutation of Theorem 1.7 (`main.tex:198`) & Theorem 5.1 (`main.tex:347`) for ALL
`t > 1` (hybrid sampling)**. -/
theorem refute_theorem_lower_hybrid {t : ℝ} (ht : 1 < t) :
    ¬∃ (c ε₀ δ₀ : ℝ) (N₀ : ℕ),
        0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
        ∀ n : ℕ, N₀ ≤ n →
          ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            ∀ δ : ℝ, 0 < δ → δ < δ₀ →
              ∀ (alg : ProbOracleComp (HybridSampleSpec n) ℝ) (q : ℕ),
                ProbOracleComp.IsQueryBounded alg q →
                IsHybridMomentEstimator n t ε δ alg →
                c * ((n : ℝ) ^ (1 - 1 / t) * Real.log (1 / δ) / ε ^ 2) ≤ (q : ℝ) := by
  rintro ⟨c, ε₀, δ₀, N₀, hc, hε₀, hε₁, hδ₀, hδ₁, hlb⟩
  apply refute_theorem_lower_proportional ht
  refine ⟨c, ε₀, δ₀, N₀, hc, hε₀, hε₁, hδ₀, hδ₁, fun n hn ε hε0 hεlt δ hδ0 hδlt alg q hq hest => ?_⟩
  exact hlb n hn ε hε0 hεlt δ hδ0 hδlt (liftPropToHybrid alg) q
    (isQueryBounded_liftPropToHybrid hq) hest.toHybrid

/-! ### Unconditional Non-Degenerate Intended-Domain Witness -/

/-- Unconditional joint-hypothesis non-vacuity witness on a non-degenerate `4`-element weighted
set `w = (1, 2, 3, 4)` with `t = 2`, `ε = 1/8`, `δ = 1/4`, verifying that all standing hypotheses
(`hw`, `hW > 0`, `1 < momentDensity`, `IsMomentEstimator`, `IsHybridMomentEstimator`) are jointly
inhabited. -/
theorem nonvacuity_standing_hypotheses :
    ∃ w : Fin 4 → ℝ, (∀ a, 0 ≤ w a) ∧ 0 < totalWeight w ∧
      totalWeight w = 10 ∧
      moment w 2 = 30 ∧
      momentDensity w 2 = 4 / 3 ∧
      ∃ (alg : ProbOracleComp (PropSampleSpec 4) ℝ) (q : ℕ),
        ProbOracleComp.IsQueryBounded alg q ∧
        IsMomentEstimator 4 2 (1 / 8) (1 / 4) alg ∧
        IsHybridMomentEstimator 4 2 (1 / 8) (1 / 4) (liftPropToHybrid alg) := by
  let w : Fin 4 → ℝ := fun i => (i.1 : ℝ) + 1
  have hw : ∀ a : Fin 4, 0 ≤ w a := fun a => by dsimp only [w]; positivity
  have hW_eq : totalWeight w = 10 := by
    rw [totalWeight_eq_sum, Fin.sum_univ_four]
    dsimp only [w]
    norm_num
  have hW : 0 < totalWeight w := by linarith
  have hM_eq : moment w 2 = 30 := by
    rw [moment_eq_sum, Fin.sum_univ_four]
    dsimp only [w]
    norm_num
  have hρ_eq : momentDensity w 2 = 4 / 3 := by
    obtain ⟨a₀, -, hmax, hρ⟩ := momentDensity_eq_max_mul hw hW (by norm_num : (1 : ℝ) < 2)
    have ha₀_eq : w a₀ = 4 := by
      apply le_antisymm
      · dsimp only [w]
        have : (a₀.1 : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ a₀.2
        linarith
      · have h3 := hmax ⟨3, by omega⟩
        dsimp only [w] at h3
        norm_num at h3
        exact h3
    rw [hρ, ha₀_eq, hW_eq, hM_eq]
    norm_num
  refine ⟨w, hw, hW, hW_eq, hM_eq, hρ_eq, heavyLightMomentEstimator 4 2 (1 / 8) (1 / 4),
    hlTotalQueries 4 2 (1 / 8) (1 / 4),
    heavyLightMomentEstimator_isQueryBounded 4 2 (1 / 8) (1 / 4), ?_, ?_⟩
  · exact heavyLightMomentEstimator_correct (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact (heavyLightMomentEstimator_correct (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).toHybrid

end Papers.arxiv_2502_15333
