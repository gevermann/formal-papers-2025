module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinki Pradhan, Sampriti Roy, "Distribution
   Testing Meets Sum Estimation", arXiv:2504.15153, https://arxiv.org/abs/2504.15153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2504_15153.LowerBoundSetup

import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_15153.LowerBoundTV

/-!
# Subsection 3.2: Non-Adaptive Conditional Query Lower Bound ([ACK15], Theorem 7)

Unconditional formalization under standard Lean axioms of Theorem 7 (`main.tex:313-316`, citing
Acharya–Canonne–Kamath [ACK15]):

> Any non-adaptive algorithm for estimating `W` up to a factor `2` requires at least `Ω(log n)`
> conditional queries.

Combines the pairwise total variation bound (`LowerBoundTV`) with Yao's minimax principle and the
`2q`-query fallback-oracle simulation (`LowerBoundSetup`) to prove the `Ω(log n)` query lower
bound for arbitrary randomized non-adaptive algorithms under both the `none`-on-empty and
fallback-to-`D_{[n]}` conditional query models.
-/

public section

namespace Papers.arxiv_2504_15153

open scoped BigOperators ENNReal
open Cslib.Probability.PMF

/-! ### Pairwise Indistinguishability, Yao's Minimax & Main Lower Bound Theorem -/

/-- Average factor-`2` success probability of a deterministic algorithm `A` on an unblocked
adjacent pair `(k, k + 1)` is at most `62/100`. -/
private lemma pair_avg_success_le {n q : ℕ} (hn : 0 < n) (A : NonAdaptiveCondAlg n q)
    {k : ℕ} (hk4 : 4 ≤ k) (hkn : 8 ^ (k + 1) ≤ n) (hk : k ∉ badScales A) :
    let p₀ : ℝ := (8 : ℝ) ^ k / (n : ℝ)
    let p₁ : ℝ := (8 : ℝ) ^ (k + 1) / (n : ℝ)
    have hp₀0 : 0 ≤ p₀ := by positivity
    have hp₁0 : 0 ≤ p₁ := by positivity
    have hp₁1 : p₁ ≤ 1 := (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hkn)
    have hp₀1 : p₀ ≤ 1 := le_trans (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (Nat.cast_nonneg n)) hp₁1
    (∑ b : Fin n → Bool, (bernVecPMF n p₀ hp₀0 hp₀1 b).toReal *
        factorTwoSuccessProb A (boolWeight b) (boolWeight_nonneg b)) +
      (∑ b : Fin n → Bool, (bernVecPMF n p₁ hp₁0 hp₁1 b).toReal *
        factorTwoSuccessProb A (boolWeight b) (boolWeight_nonneg b)) ≤
      124 / 100 := by
  intro p₀ p₁ hp₀0 hp₁0 hp₁1 hp₀1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Lift `Fin q → Option (Fin n)` to `Fin q → Option (Fin n × ℝ)` with constant weight `1`.
  let lift : (Fin q → Option (Fin n)) → (Fin q → Option (Fin n × ℝ)) :=
    fun τ r => (τ r).map fun i => (i, (1 : ℝ))
  let est : (Fin q → Option (Fin n)) → ℝ := fun τ => A.estimator (lift τ)
  have htrans_lift : ∀ b : Fin n → Bool,
      transcriptPMF A (boolWeight b) (boolWeight_nonneg b) =
        (piFin fun r => binOracleStep b (A.queries r)).map lift := by
    intro b
    rw [transcriptPMF_eq, ← piFin_map]
    congr 1; funext r
    exact condOracleStep_boolWeight_eq_map b (A.queries r)
  -- Concentration of `totalWeight (boolWeight b)` around `8^k` and `8^(k+1)`.
  have hconc₀ :
      ((bernVecPMF n p₀ hp₀0 hp₀1).toOuterMeasure
        {b | ¬ ((3 : ℝ) / 4 * (8 : ℝ) ^ k ≤ totalWeight (boolWeight b) ∧
          totalWeight (boolWeight b) ≤ (5 : ℝ) / 4 * (8 : ℝ) ^ k)}).toReal ≤ 1 / 50 := by
    have hμ : p₀ * ((Finset.univ : Finset (Fin n)).card : ℝ) = (8 : ℝ) ^ k := by
      simp only [Finset.card_univ, Fintype.card_fin, p₀]; field_simp
    have hsub :
        {b : Fin n → Bool | ¬ ((3 : ℝ) / 4 * (8 : ℝ) ^ k ≤ totalWeight (boolWeight b) ∧
          totalWeight (boolWeight b) ≤ (5 : ℝ) / 4 * (8 : ℝ) ^ k)} ⊆
        {b | (8 : ℝ) ^ k / 4 ≤
          |(boolCount Finset.univ b : ℝ) - p₀ * ((Finset.univ : Finset (Fin n)).card : ℝ)|} := by
      intro b hb
      rw [Set.mem_ofPred_eq] at hb ⊢
      rw [hμ, ← subsetWeight_boolWeight, subsetWeight_univ]
      by_contra hlt
      push Not at hlt
      rw [abs_lt] at hlt
      exact hb ⟨by linarith, by linarith⟩
    have hcheb := bernVec_chebyshev hp₀0 hp₀1 (Finset.univ : Finset (Fin n))
      (show (0 : ℝ) < (8 : ℝ) ^ k / 4 by positivity)
    rw [hμ] at hsub hcheb
    have h8k : (4096 : ℝ) ≤ (8 : ℝ) ^ k := by
      calc (4096 : ℝ) = (8 : ℝ) ^ 4 := by norm_num
        _ ≤ (8 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk4
    have hbound : (8 : ℝ) ^ k / ((8 : ℝ) ^ k / 4) ^ 2 ≤ 1 / 50 := by
      have heq : (8 : ℝ) ^ k / ((8 : ℝ) ^ k / 4) ^ 2 = 16 / (8 : ℝ) ^ k := by field_simp; ring
      rw [heq, div_le_iff₀ (by positivity)]
      linarith
    exact le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((bernVecPMF n p₀ hp₀0 hp₀1).toOuterMeasure.mono hsub)) (le_trans hcheb hbound)
  have hconc₁ :
      ((bernVecPMF n p₁ hp₁0 hp₁1).toOuterMeasure
        {b | ¬ ((3 : ℝ) / 4 * (8 : ℝ) ^ (k + 1) ≤ totalWeight (boolWeight b) ∧
          totalWeight (boolWeight b) ≤ (5 : ℝ) / 4 * (8 : ℝ) ^ (k + 1))}).toReal ≤ 1 / 50 := by
    have hμ : p₁ * ((Finset.univ : Finset (Fin n)).card : ℝ) = (8 : ℝ) ^ (k + 1) := by
      simp only [Finset.card_univ, Fintype.card_fin, p₁]; field_simp
    have hsub :
        {b : Fin n → Bool | ¬ ((3 : ℝ) / 4 * (8 : ℝ) ^ (k + 1) ≤ totalWeight (boolWeight b) ∧
          totalWeight (boolWeight b) ≤ (5 : ℝ) / 4 * (8 : ℝ) ^ (k + 1))} ⊆
        {b | (8 : ℝ) ^ (k + 1) / 4 ≤
          |(boolCount Finset.univ b : ℝ) - p₁ * ((Finset.univ : Finset (Fin n)).card : ℝ)|} := by
      intro b hb
      rw [Set.mem_ofPred_eq] at hb ⊢
      rw [hμ, ← subsetWeight_boolWeight, subsetWeight_univ]
      by_contra hlt
      push Not at hlt
      rw [abs_lt] at hlt
      exact hb ⟨by linarith, by linarith⟩
    have hcheb := bernVec_chebyshev hp₁0 hp₁1 (Finset.univ : Finset (Fin n))
      (show (0 : ℝ) < (8 : ℝ) ^ (k + 1) / 4 by positivity)
    rw [hμ] at hsub hcheb
    have h8k : (4096 : ℝ) ≤ (8 : ℝ) ^ (k + 1) := by
      calc (4096 : ℝ) = (8 : ℝ) ^ 4 := by norm_num
        _ ≤ (8 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hbound : (8 : ℝ) ^ (k + 1) / ((8 : ℝ) ^ (k + 1) / 4) ^ 2 ≤ 1 / 50 := by
      have heq : (8 : ℝ) ^ (k + 1) / ((8 : ℝ) ^ (k + 1) / 4) ^ 2 = 16 / (8 : ℝ) ^ (k + 1) := by
        field_simp; ring
      rw [heq, div_le_iff₀ (by positivity)]
      linarith
    exact le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((bernVecPMF n p₁ hp₁0 hp₁1).toOuterMeasure.mono hsub)) (le_trans hcheb hbound)
  -- Define disjoint estimator acceptance event `Acc₀ = {τ | est τ ≤ (5/2) * 8^k}`.
  let Acc₀ : Set (Fin q → Option (Fin n)) := {τ | est τ ≤ (5 : ℝ) / 2 * (8 : ℝ) ^ k}
  have hsucc₀_le :
      (∑ b : Fin n → Bool, (bernVecPMF n p₀ hp₀0 hp₀1 b).toReal *
          factorTwoSuccessProb A (boolWeight b) (boolWeight_nonneg b)) ≤
        ((realBinTranscriptPMF A p₀ hp₀0 hp₀1).toOuterMeasure Acc₀).toReal + 1 / 50 := by
    have hbind_acc :
        ((realBinTranscriptPMF A p₀ hp₀0 hp₀1).toOuterMeasure Acc₀).toReal =
          ∑ b : Fin n → Bool, (bernVecPMF n p₀ hp₀0 hp₀1 b).toReal *
            ((piFin fun r => binOracleStep b (A.queries r)).toOuterMeasure Acc₀).toReal := by
      rw [realBinTranscriptPMF_eq]
      have henn :
          ((bernVecPMF n p₀ hp₀0 hp₀1).bind fun b =>
              piFin fun r => binOracleStep b (A.queries r)).toOuterMeasure Acc₀ =
          ∑ b : Fin n → Bool, bernVecPMF n p₀ hp₀0 hp₀1 b *
            (piFin fun r => binOracleStep b (A.queries r)).toOuterMeasure Acc₀ := by
        rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
      rw [henn, ENNReal.toReal_sum fun b _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (toOuterMeasure_ne_top _ _)]
      refine Finset.sum_congr rfl fun b _ => ENNReal.toReal_mul
    rw [hbind_acc]
    set Bad₀ : Set (Fin n → Bool) :=
      {b | ¬ ((3 : ℝ) / 4 * (8 : ℝ) ^ k ≤ totalWeight (boolWeight b) ∧
        totalWeight (boolWeight b) ≤ (5 : ℝ) / 4 * (8 : ℝ) ^ k)}
    have hstep :
        (∑ b : Fin n → Bool, (bernVecPMF n p₀ hp₀0 hp₀1 b).toReal *
            factorTwoSuccessProb A (boolWeight b) (boolWeight_nonneg b)) ≤
        (∑ b : Fin n → Bool, (bernVecPMF n p₀ hp₀0 hp₀1 b).toReal *
            ((piFin fun r => binOracleStep b (A.queries r)).toOuterMeasure Acc₀).toReal) +
        ((bernVecPMF n p₀ hp₀0 hp₀1).toOuterMeasure Bad₀).toReal := by
      rw [toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : b ∈ Bad₀
      · simp only [hb, ↓reduceIte]
        have hle1 : factorTwoSuccessProb A (boolWeight b) (boolWeight_nonneg b) ≤ 1 := by
          rw [factorTwoSuccessProb_eq]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by simpa using toOuterMeasure_le_one _ _)
        nlinarith [ENNReal.toReal_nonneg (a := bernVecPMF n p₀ hp₀0 hp₀1 b),
          ENNReal.toReal_nonneg (a :=
            (piFin fun r => binOracleStep b (A.queries r)).toOuterMeasure Acc₀)]
      · simp only [hb, ↓reduceIte, add_zero]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [factorTwoSuccessProb_eq, htrans_lift b, PMF.toOuterMeasure_map_apply]
        refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          ((piFin fun r => binOracleStep b (A.queries r)).toOuterMeasure.mono fun τ hτ => ?_)
        rw [Set.mem_preimage, Set.mem_ofPred_eq] at hτ
        rw [Set.mem_ofPred_eq]
        simp only [Bad₀, Set.mem_ofPred_eq, not_not] at hb
        linarith [hτ.2, hb.2]
    linarith
  have hsucc₁_le :
      (∑ b : Fin n → Bool, (bernVecPMF n p₁ hp₁0 hp₁1 b).toReal *
          factorTwoSuccessProb A (boolWeight b) (boolWeight_nonneg b)) ≤
        ((realBinTranscriptPMF A p₁ hp₁0 hp₁1).toOuterMeasure Acc₀ᶜ).toReal + 1 / 50 := by
    have hbind_acc :
        ((realBinTranscriptPMF A p₁ hp₁0 hp₁1).toOuterMeasure Acc₀ᶜ).toReal =
          ∑ b : Fin n → Bool, (bernVecPMF n p₁ hp₁0 hp₁1 b).toReal *
            ((piFin fun r => binOracleStep b (A.queries r)).toOuterMeasure Acc₀ᶜ).toReal := by
      rw [realBinTranscriptPMF_eq]
      have henn :
          ((bernVecPMF n p₁ hp₁0 hp₁1).bind fun b =>
              piFin fun r => binOracleStep b (A.queries r)).toOuterMeasure Acc₀ᶜ =
          ∑ b : Fin n → Bool, bernVecPMF n p₁ hp₁0 hp₁1 b *
            (piFin fun r => binOracleStep b (A.queries r)).toOuterMeasure Acc₀ᶜ := by
        rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
      rw [henn, ENNReal.toReal_sum fun b _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (toOuterMeasure_ne_top _ _)]
      refine Finset.sum_congr rfl fun b _ => ENNReal.toReal_mul
    rw [hbind_acc]
    set Bad₁ : Set (Fin n → Bool) :=
      {b | ¬ ((3 : ℝ) / 4 * (8 : ℝ) ^ (k + 1) ≤ totalWeight (boolWeight b) ∧
        totalWeight (boolWeight b) ≤ (5 : ℝ) / 4 * (8 : ℝ) ^ (k + 1))}
    have hstep :
        (∑ b : Fin n → Bool, (bernVecPMF n p₁ hp₁0 hp₁1 b).toReal *
            factorTwoSuccessProb A (boolWeight b) (boolWeight_nonneg b)) ≤
        (∑ b : Fin n → Bool, (bernVecPMF n p₁ hp₁0 hp₁1 b).toReal *
            ((piFin fun r => binOracleStep b (A.queries r)).toOuterMeasure Acc₀ᶜ).toReal) +
        ((bernVecPMF n p₁ hp₁0 hp₁1).toOuterMeasure Bad₁).toReal := by
      rw [toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : b ∈ Bad₁
      · simp only [hb, ↓reduceIte]
        have hle1 : factorTwoSuccessProb A (boolWeight b) (boolWeight_nonneg b) ≤ 1 := by
          rw [factorTwoSuccessProb_eq]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by simpa using toOuterMeasure_le_one _ _)
        nlinarith [ENNReal.toReal_nonneg (a := bernVecPMF n p₁ hp₁0 hp₁1 b),
          ENNReal.toReal_nonneg (a :=
            (piFin fun r => binOracleStep b (A.queries r)).toOuterMeasure Acc₀ᶜ)]
      · simp only [hb, ↓reduceIte, add_zero]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [factorTwoSuccessProb_eq, htrans_lift b, PMF.toOuterMeasure_map_apply]
        refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          ((piFin fun r => binOracleStep b (A.queries r)).toOuterMeasure.mono fun τ hτ => ?_)
        rw [Set.mem_preimage, Set.mem_ofPred_eq] at hτ
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
        simp only [Bad₁, Set.mem_ofPred_eq, not_not] at hb
        have h8 : (8 : ℝ) ^ (k + 1) = 8 * (8 : ℝ) ^ k := by rw [pow_succ]; ring
        have h8pos : (0 : ℝ) < (8 : ℝ) ^ k := by positivity
        change (5 : ℝ) / 2 * (8 : ℝ) ^ k < est τ
        linarith [hτ.1, hb.1]
    linarith
  -- Bound `P₀(Acc₀) + P₁(Acc₀ᶜ) ≤ 1 + dist P₀ P₁ ≤ 1 + 1/5`.
  have htv_event :
      ((realBinTranscriptPMF A p₀ hp₀0 hp₀1).toOuterMeasure Acc₀).toReal -
        ((realBinTranscriptPMF A p₁ hp₁0 hp₁1).toOuterMeasure Acc₀).toReal ≤
      dist (realBinTranscriptPMF A p₀ hp₀0 hp₀1) (realBinTranscriptPMF A p₁ hp₁0 hp₁1) := by
    have h := abs_sum_mul_sub_le (realBinTranscriptPMF A p₀ hp₀0 hp₀1)
      (realBinTranscriptPMF A p₁ hp₁0 hp₁1) (fun τ => if τ ∈ Acc₀ then (1 : ℝ) / 2 else -(1 / 2))
      (bound := 1 / 2) (fun τ => by by_cases h : τ ∈ Acc₀ <;> norm_num [h])
    have heval : ∀ μ : PMF (Fin q → Option (Fin n)),
        ∑ τ, (μ τ).toReal * (if τ ∈ Acc₀ then (1 : ℝ) / 2 else -(1 / 2)) =
          (μ.toOuterMeasure Acc₀).toReal - 1 / 2 := by
      intro μ
      rw [toOuterMeasure_apply_toReal]
      have hsum1 := sum_toReal μ
      have hrew : ∀ τ, (μ τ).toReal * (if τ ∈ Acc₀ then (1 : ℝ) / 2 else -(1 / 2)) =
          (if τ ∈ Acc₀ then (μ τ).toReal else 0) - (1 / 2) * (μ τ).toReal := by
        intro τ
        by_cases hτ : τ ∈ Acc₀ <;> simp [hτ] <;> ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, mul_one]
    rw [heval, heval] at h
    have h1 := (abs_le.mp h).2
    linarith
  have hdist₀ := dist_real_ideal_le hn A hk hp₀0 hp₀1 le_rfl
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
      (Nat.cast_nonneg n))
  have hdist₁ := dist_real_ideal_le hn A hk hp₁0 hp₁1
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
      (Nat.cast_nonneg n))
    le_rfl
  have htri : dist (realBinTranscriptPMF A p₀ hp₀0 hp₀1) (realBinTranscriptPMF A p₁ hp₁0 hp₁1) ≤
    1 / 5 := by
    calc
      dist (realBinTranscriptPMF A p₀ hp₀0 hp₀1) (realBinTranscriptPMF A p₁ hp₁0 hp₁1)
        ≤ dist (realBinTranscriptPMF A p₀ hp₀0 hp₀1) (idealBinTranscriptPMF A k) +
          dist (idealBinTranscriptPMF A k) (realBinTranscriptPMF A p₁ hp₁0 hp₁1) :=
          dist_triangle _ _ _
      _ = dist (realBinTranscriptPMF A p₀ hp₀0 hp₀1) (idealBinTranscriptPMF A k) +
          dist (realBinTranscriptPMF A p₁ hp₁0 hp₁1) (idealBinTranscriptPMF A k) := by
          rw [dist_comm (idealBinTranscriptPMF A k)]
      _ ≤ 1 / 10 + 1 / 10 := add_le_add hdist₀ hdist₁
      _ = 1 / 5 := by norm_num
  have hcompl := toOuterMeasure_toReal_add_compl (realBinTranscriptPMF A p₁ hp₁0 hp₁1) Acc₀
  linarith

/-- **Theorem 7** (`main.tex:313-316`, citing [ACK15]): Any randomized non-adaptive conditional
query algorithm estimating total weight `W` up to a multiplicative factor `2` with probability
at least `2/3` on every positive-weight universe `w : Fin n → ℝ` requires `Ω(log n)` queries;
explicitly, whenever `1480 * q + 6 ≤ Nat.log 8 n`, there exists a positive-weight binary
universe `w` on which the algorithm succeeds with probability strictly less than `2/3`. -/
public theorem ack15_nonadaptive_lower_bound {n q : ℕ} {ι : Type*} [Fintype ι]
    (hlog : 1480 * q + 6 ≤ Nat.log 8 n) (μ : PMF ι) (algs : ι → NonAdaptiveCondAlg n q) :
    ∃ (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i),
      0 < totalWeight w ∧ randomizedSuccessProb μ algs w hw < 2 / 3 := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hn0] at hlog
    simp at hlog
  set M := (Nat.log 8 n - 4) / 2
  have hM_pos : 0 < M := by omega
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have h37q : 37 * (q : ℝ) ≤ (M : ℝ) / 20 := by
    have hnat : 740 * q ≤ M := by omega
    have hcast : 740 * (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnat
    linarith
  have h8_le : ∀ j : Fin (2 * M), 8 ^ (4 + j.1) ≤ n := by
    intro j
    have hexp : 4 + j.1 ≤ Nat.log 8 n := by omega
    calc
      8 ^ (4 + j.1) ≤ 8 ^ (Nat.log 8 n) := Nat.pow_le_pow_right (by norm_num) hexp
      _ ≤ n := Nat.pow_log_le_self 8 hn.ne'
  -- Define algorithm-independent prior `Π` over `j : Fin (2 * M)` and `b : Fin n → Bool`.
  let pOf : Fin (2 * M) → ℝ := fun j => (8 : ℝ) ^ (4 + j.1) / (n : ℝ)
  have hp0 : ∀ j, 0 ≤ pOf j := fun j => by positivity
  have hp1 : ∀ j, pOf j ≤ 1 := fun j =>
    (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast h8_le j)
  -- Step 1: For EVERY deterministic `A : NonAdaptiveCondAlg n q`, average success over `Π` is `≤
  -- 639/1000`.
  have hdet_avg : ∀ A : NonAdaptiveCondAlg n q,
      (∑ j : Fin (2 * M), ∑ b : Fin n → Bool,
          (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
            factorTwoSuccessProb A (boolWeight b) (boolWeight_nonneg b)) / (2 * (M : ℝ)) ≤
        639 / 1000 := by
    intro A
    -- Pair up `Fin (2 * M)` into `M` disjoint pairs `(2t, 2t + 1)`.
    let pairEqv : Fin M × Fin 2 ≃ Fin (2 * M) :=
      { toFun := fun ⟨t, s⟩ => ⟨2 * t.1 + s.1, by omega⟩
        invFun := fun j => (⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, by omega⟩)
        left_inv := fun ⟨t, s⟩ => by ext <;> dsimp <;> omega
        right_inv := fun j => by ext; dsimp; omega }
    rw [← Equiv.sum_comp pairEqv, Fintype.sum_prod_type]
    have hpair_bound : ∀ t : Fin M,
        (∑ s : Fin 2, ∑ b : Fin n → Bool,
          (bernVecPMF n (pOf (pairEqv (t, s))) (hp0 _) (hp1 _) b).toReal *
            factorTwoSuccessProb A (boolWeight b) (boolWeight_nonneg b)) ≤
        if 4 + 2 * t.1 ∈ badScales A then (2 : ℝ) else 124 / 100 := by
      intro t
      rw [Fin.sum_univ_two]
      by_cases hbad : 4 + 2 * t.1 ∈ badScales A
      · simp only [hbad, ↓reduceIte]
        have hle1 : ∀ j : Fin (2 * M),
            ∑ b : Fin n → Bool, (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
              factorTwoSuccessProb A (boolWeight b) (boolWeight_nonneg b) ≤ 1 := by
          intro j
          calc
            ∑ b : Fin n → Bool, (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
                factorTwoSuccessProb A (boolWeight b) (boolWeight_nonneg b)
              ≤ ∑ b : Fin n → Bool, (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal * 1 := by
                  refine Finset.sum_le_sum fun b _ => ?_
                  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                  rw [factorTwoSuccessProb_eq]
                  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
                    (by simpa using toOuterMeasure_le_one _ _)
            _ = 1 := by simp [sum_toReal]
        linarith [hle1 (pairEqv (t, 0)), hle1 (pairEqv (t, 1))]
      · simp only [hbad, ↓reduceIte]
        have hkn : 8 ^ ((4 + 2 * t.1) + 1) ≤ n := by
          simpa [pairEqv, Nat.add_assoc] using h8_le (pairEqv (t, 1))
        have hpair := pair_avg_success_le hn A (k := 4 + 2 * t.1) (by omega) hkn hbad
        have heq0 : pOf (pairEqv (t, 0)) = (8 : ℝ) ^ (4 + 2 * t.1) / (n : ℝ) := by
          simp [pOf, pairEqv]
        have heq1 : pOf (pairEqv (t, 1)) = (8 : ℝ) ^ (4 + 2 * t.1 + 1) / (n : ℝ) := by
          simp [pOf, pairEqv, Nat.add_assoc]
        convert hpair using 2
    -- Count how many `t : Fin M` have `4 + 2 * t.1 ∈ badScales A`.
    let BadT := Finset.univ.filter fun t : Fin M => 4 + 2 * t.1 ∈ badScales A
    have hBadT_card : (BadT.card : ℝ) ≤ 37 * (q : ℝ) := by
      have hinj : BadT.card ≤ (badScales A).card := by
        have h1 : (BadT.image fun t : Fin M => 4 + 2 * t.1) ⊆ badScales A := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          exact (Finset.mem_filter.mp ht).2
        have h2 : (BadT.image fun t : Fin M => 4 + 2 * t.1).card = BadT.card :=
          Finset.card_image_of_injective _ fun a b hab => by ext; omega
        rw [← h2]
        exact Finset.card_le_card h1
      exact_mod_cast le_trans hinj (card_badScales_le A)
    have hsum_M :
        ∑ t : Fin M, (if 4 + 2 * t.1 ∈ badScales A then (2 : ℝ) else 124 / 100) =
          (124 / 100 : ℝ) * (M : ℝ) + (76 / 100 : ℝ) * (BadT.card : ℝ) := by
      have hrew : ∀ t : Fin M,
          (if 4 + 2 * t.1 ∈ badScales A then (2 : ℝ) else 124 / 100) =
          (124 / 100 : ℝ) + (if 4 + 2 * t.1 ∈ badScales A then (76 / 100 : ℝ) else 0) := by
        intro t; by_cases h : 4 + 2 * t.1 ∈ badScales A <;> simp [h]; norm_num
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_filter]
      simp only [BadT, Finset.sum_const, nsmul_eq_mul]
      ring
    calc
      (∑ t : Fin M, ∑ s : Fin 2, ∑ b : Fin n → Bool,
          (bernVecPMF n (pOf (pairEqv (t, s))) (hp0 _) (hp1 _) b).toReal *
            factorTwoSuccessProb A (boolWeight b) (boolWeight_nonneg b)) / (2 * (M : ℝ))
        ≤ (∑ t : Fin M, if 4 + 2 * t.1 ∈ badScales A then (2 : ℝ) else 124 / 100) / (2 * (M : ℝ)) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ => hpair_bound t) (by positivity)
      _ = ((124 / 100 : ℝ) * (M : ℝ) + (76 / 100 : ℝ) * (BadT.card : ℝ)) / (2 * (M : ℝ)) := by
          rw [hsum_M]
      _ ≤ ((124 / 100 : ℝ) * (M : ℝ) + (76 / 100 : ℝ) * ((M : ℝ) / 20)) / (2 * (M : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 639 / 1000 := by field_simp; ring
  -- Step 2: Average over the randomized algorithm `μ` (Yao's minimax principle).
  have hrand_avg :
      (∑ j : Fin (2 * M), ∑ b : Fin n → Bool,
          (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
            randomizedSuccessProb μ algs (boolWeight b) (boolWeight_nonneg b)) / (2 * (M : ℝ)) ≤
        639 / 1000 := by
    have hswap :
        (∑ j : Fin (2 * M), ∑ b : Fin n → Bool,
            (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
              randomizedSuccessProb μ algs (boolWeight b) (boolWeight_nonneg b)) / (2 * (M : ℝ)) =
        ∑ idx : ι, (μ idx).toReal *
          ((∑ j : Fin (2 * M), ∑ b : Fin n → Bool,
            (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
              factorTwoSuccessProb (algs idx) (boolWeight b) (boolWeight_nonneg b)) / (2 * (M : ℝ)))
                := by
      have h1 :
          (∑ j : Fin (2 * M), ∑ b : Fin n → Bool,
            (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
              randomizedSuccessProb μ algs (boolWeight b) (boolWeight_nonneg b)) =
          ∑ idx : ι, (μ idx).toReal *
            ∑ j : Fin (2 * M), ∑ b : Fin n → Bool,
              (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
                factorTwoSuccessProb (algs idx) (boolWeight b) (boolWeight_nonneg b) := by
        calc
          ∑ j, ∑ b, (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
              randomizedSuccessProb μ algs (boolWeight b) (boolWeight_nonneg b)
            = ∑ j, ∑ b, ∑ idx, (μ idx).toReal * ((bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
                factorTwoSuccessProb (algs idx) (boolWeight b) (boolWeight_nonneg b)) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
              rw [randomizedSuccessProb_eq, Finset.mul_sum]
              refine Finset.sum_congr rfl fun idx _ => by ring
          _ = ∑ j, ∑ idx, ∑ b, (μ idx).toReal * ((bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
                factorTwoSuccessProb (algs idx) (boolWeight b) (boolWeight_nonneg b)) :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ idx, ∑ j, ∑ b, (μ idx).toReal * ((bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
                factorTwoSuccessProb (algs idx) (boolWeight b) (boolWeight_nonneg b)) :=
              Finset.sum_comm
          _ = ∑ idx, (μ idx).toReal * ∑ j, ∑ b, (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
                factorTwoSuccessProb (algs idx) (boolWeight b) (boolWeight_nonneg b) := by
              refine Finset.sum_congr rfl fun idx _ => by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
      rw [h1, Finset.sum_div]
      refine Finset.sum_congr rfl fun idx _ => by rw [mul_div_assoc]
    rw [hswap]
    calc
      ∑ idx : ι, (μ idx).toReal *
          ((∑ j : Fin (2 * M), ∑ b : Fin n → Bool,
            (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
              factorTwoSuccessProb (algs idx) (boolWeight b) (boolWeight_nonneg b)) / (2 * (M : ℝ)))
        ≤ ∑ idx : ι, (μ idx).toReal * (639 / 1000 : ℝ) :=
            Finset.sum_le_sum fun idx _ => mul_le_mul_of_nonneg_left (hdet_avg (algs idx))
              ENNReal.toReal_nonneg
      _ = 639 / 1000 := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  -- Step 3: Extract a positive-weight binary universe `b` with `randomizedSuccessProb < 2/3`.
  by_contra hall
  push Not at hall
  have hge_pos : ∀ b : Fin n → Bool, 0 < totalWeight (boolWeight b) →
      (2 : ℝ) / 3 ≤ randomizedSuccessProb μ algs (boolWeight b) (boolWeight_nonneg b) :=
    fun b hb => hall (boolWeight b) (boolWeight_nonneg b) hb
  -- Under every `j`, `Pr[totalWeight (boolWeight b) = 0] ≤ 1/50`, so `Pr[0 < totalWeight] ≥ 49/50`.
  have hpos_mass : ∀ j : Fin (2 * M),
      (49 : ℝ) / 50 ≤ ((bernVecPMF n (pOf j) (hp0 j) (hp1 j)).toOuterMeasure
        {b | 0 < totalWeight (boolWeight b)}).toReal := by
    intro j
    have hμ : pOf j * ((Finset.univ : Finset (Fin n)).card : ℝ) = (8 : ℝ) ^ (4 + j.1) := by
      simp only [Finset.card_univ, Fintype.card_fin, pOf]; field_simp
    have hsub :
        {b : Fin n → Bool | ¬ 0 < totalWeight (boolWeight b)} ⊆
        {b | (8 : ℝ) ^ (4 + j.1) / 4 ≤
          |(boolCount Finset.univ b : ℝ) - pOf j * ((Finset.univ : Finset (Fin n)).card : ℝ)|} := by
      intro b hb
      rw [Set.mem_ofPred_eq, not_lt] at hb
      rw [Set.mem_ofPred_eq, hμ, ← subsetWeight_boolWeight, subsetWeight_univ]
      have hnn : 0 ≤ totalWeight (boolWeight b) := totalWeight_nonneg (boolWeight_nonneg b)
      have h0 : totalWeight (boolWeight b) = 0 := le_antisymm hb hnn
      rw [h0, zero_sub, abs_neg, abs_of_pos (by positivity)]
      linarith [show (0 : ℝ) < (8 : ℝ) ^ (4 + j.1) by positivity]
    have hcheb := bernVec_chebyshev (hp0 j) (hp1 j) (Finset.univ : Finset (Fin n))
      (show (0 : ℝ) < (8 : ℝ) ^ (4 + j.1) / 4 by positivity)
    rw [hμ] at hsub hcheb
    have h8 : (4096 : ℝ) ≤ (8 : ℝ) ^ (4 + j.1) := by
      calc (4096 : ℝ) = (8 : ℝ) ^ 4 := by norm_num
        _ ≤ (8 : ℝ) ^ (4 + j.1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hle50 : (8 : ℝ) ^ (4 + j.1) / ((8 : ℝ) ^ (4 + j.1) / 4) ^ 2 ≤ 1 / 50 := by
      have heq : (8 : ℝ) ^ (4 + j.1) / ((8 : ℝ) ^ (4 + j.1) / 4) ^ 2 =
          16 / (8 : ℝ) ^ (4 + j.1) := by field_simp; ring
      rw [heq, div_le_iff₀ (by positivity)]
      linarith
    have hcompl_le :
        ((bernVecPMF n (pOf j) (hp0 j) (hp1 j)).toOuterMeasure
          {b | 0 < totalWeight (boolWeight b)}ᶜ).toReal ≤ 1 / 50 :=
      le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((bernVecPMF n (pOf j) (hp0 j) (hp1 j)).toOuterMeasure.mono hsub)) (le_trans hcheb hle50)
    linarith [toOuterMeasure_toReal_add_compl (bernVecPMF n (pOf j) (hp0 j) (hp1 j))
      {b | 0 < totalWeight (boolWeight b)}]
  have hlb_each : ∀ j : Fin (2 * M),
      (49 : ℝ) / 50 * ((2 : ℝ) / 3) ≤
        ∑ b : Fin n → Bool, (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
          randomizedSuccessProb μ algs (boolWeight b) (boolWeight_nonneg b) := by
    intro j
    calc
      (49 : ℝ) / 50 * ((2 : ℝ) / 3)
        ≤ ((bernVecPMF n (pOf j) (hp0 j) (hp1 j)).toOuterMeasure
            {b | 0 < totalWeight (boolWeight b)}).toReal * ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (hpos_mass j) (by norm_num)
      _ = ∑ b : Fin n → Bool,
            (if b ∈ {b | 0 < totalWeight (boolWeight b)}
             then (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal else 0) * ((2 : ℝ) / 3) := by
          rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
      _ ≤ ∑ b : Fin n → Bool, (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
            randomizedSuccessProb μ algs (boolWeight b) (boolWeight_nonneg b) := by
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases hb : b ∈ {b | 0 < totalWeight (boolWeight b)}
          · simp only [hb, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left (hge_pos b hb) ENNReal.toReal_nonneg
          · simp only [hb, ↓reduceIte, zero_mul]
            rw [randomizedSuccessProb_eq]
            refine mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun idx _ => ?_)
            rw [factorTwoSuccessProb_eq]
            exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hlb_avg :
      (49 : ℝ) / 50 * ((2 : ℝ) / 3) ≤
        (∑ j : Fin (2 * M), ∑ b : Fin n → Bool,
          (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
            randomizedSuccessProb μ algs (boolWeight b) (boolWeight_nonneg b)) / (2 * (M : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      (49 : ℝ) / 50 * ((2 : ℝ) / 3) * (2 * (M : ℝ))
        = ∑ _j : Fin (2 * M), ((49 : ℝ) / 50 * ((2 : ℝ) / 3)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
              Nat.cast_ofNat]
            ring
      _ ≤ ∑ j : Fin (2 * M), ∑ b : Fin n → Bool,
            (bernVecPMF n (pOf j) (hp0 j) (hp1 j) b).toReal *
              randomizedSuccessProb μ algs (boolWeight b) (boolWeight_nonneg b) :=
            Finset.sum_le_sum fun j _ => hlb_each j
  linarith

/-- **Theorem 7 — Fallback-Oracle Corollary (`main.tex:123,313-316`)**: The same `Ω(log n)`
non-adaptive query lower bound holds under the fallback-to-`D_{[n]}` conditional oracle of
`main.tex:123`: whenever `2960 * q + 6 ≤ Nat.log 8 n`, every randomized non-adaptive `q`-query
fallback-oracle algorithm fails factor-`2` sum estimation with probability `> 1/3` on some
positive-weight universe `w`. -/
public theorem ack15_nonadaptive_fallback_lower_bound {n q : ℕ} {ι : Type*} [Fintype ι]
    (hlog : 2960 * q + 6 ≤ Nat.log 8 n) (μ : PMF ι) (algs : ι → NonAdaptiveFallbackAlg n q) :
    ∃ (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalWeight w),
      randomizedFallbackSuccessProb μ algs w hw hW < 2 / 3 := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hn0] at hlog
    simp at hlog
  have hlog2 : 1480 * (2 * q) + 6 ≤ Nat.log 8 n := by omega
  rcases ack15_nonadaptive_lower_bound hlog2 μ (fun idx => simulateFallbackAlg hn (algs idx)) with
    ⟨w, hw, hW, hlt⟩
  refine ⟨w, hw, hW, ?_⟩
  have heq : randomizedSuccessProb μ (fun idx => simulateFallbackAlg hn (algs idx)) w hw =
      randomizedFallbackSuccessProb μ algs w hw hW := by
    rw [randomizedSuccessProb_eq, randomizedFallbackSuccessProb_eq]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [factorTwoSuccessProb_simulateFallbackAlg hn (algs idx) hw hW]
  rwa [← heq]

/-- Joint non-vacuity witness for `ack15_nonadaptive_lower_bound` and
`ack15_nonadaptive_fallback_lower_bound`: exhibits concrete `(n, q)` with `q ≥ 1` and explicit
randomized non-adaptive algorithms satisfying both hypothesis thresholds. -/
public theorem ack15_lower_bound_hypotheses_nonvacuous :
    ∃ (n q : ℕ) (_ : 0 < q) (_μ : PMF Bool)
      (_algs₁ : Bool → NonAdaptiveCondAlg n q)
      (_algs₂ : Bool → NonAdaptiveFallbackAlg n q),
      1480 * q + 6 ≤ Nat.log 8 n ∧ 2960 * q + 6 ≤ Nat.log 8 n := by
  let n : ℕ := 8 ^ 2966
  have hn : 0 < n := by positivity
  let alg₁ : NonAdaptiveCondAlg n 1 :=
    { queries := fun _ => Finset.univ
      queries_nonempty := fun _ => ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      estimator := fun _ => 1 }
  let alg₂ : NonAdaptiveFallbackAlg n 1 :=
    { queries := fun _ => Finset.univ
      queries_nonempty := fun _ => ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      estimator := fun _ => 1 }
  refine ⟨n, 1, Nat.one_pos, PMF.pure true, fun _ => alg₁, fun _ => alg₂, ?_, ?_⟩
  · rw [Nat.log_pow (by norm_num)]; omega
  · rw [Nat.log_pow (by norm_num)]

end Papers.arxiv_2504_15153
