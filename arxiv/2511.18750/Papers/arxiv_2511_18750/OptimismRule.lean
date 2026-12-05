module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.BanditProcess
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Optimism-Based Bandit Execution, Symmetry, and Structural Assumptions

This module formalizes the tail stability event `tailEvent` (`eqn:tail-event`), the symmetric
deterministic scaling lemma (`lemma-stab-seq`), concrete sequential execution of optimism-based
bandit policies (`algo:optimism`, `alg:moss`), permutation equivariance under uniform random
tie-breaking, Structural Assumptions `(A1)`--`(A3)` (`assump:UCB-func`, `assump:H-G`,
`assump:ucb-bound`), pseudo-UCB processes `pseudoUCB`, and the deterministic arm lock-in lemmas
(`eqn-ezero-cont` and `eqn-Event-AV`) from `arXiv:2511.18750v1`.

## Main declarations

* `Papers.«arxiv-2511.18750».tailEvent`, `Papers.«arxiv-2511.18750».lemma_stab_seq_of_identDistrib`,
  `Papers.«arxiv-2511.18750».tendsto_prob_compl_tailEvent_of_subhorizon_stable`,
  `Papers.«arxiv-2511.18750».tendsto_prob_compl_tailEvent_of_horizonIndep`: tail event `ℰ_T` and
  symmetric Lai--Wei scaling `n*_{a,T} = T / K`.
* `Papers.«arxiv-2511.18750».chooseOptimismArm`, `Papers.«arxiv-2511.18750».runOptimismState`,
  `Papers.«arxiv-2511.18750».runOptimismAct`: concrete sequential optimism bandit execution with
  initial single pull per arm and tie-breaker permutation priority.
* `Papers.«arxiv-2511.18750».IsMeasurableUCB`, `Papers.«arxiv-2511.18750».IsSymmetricUCB`,
  `Papers.«arxiv-2511.18750».IsHorizonIndepUCB`, `Papers.«arxiv-2511.18750».IsNonPulledAntitone`,
  `Papers.«arxiv-2511.18750».HasTailSandwich`: structural properties corresponding to Assumption A.
* `Papers.«arxiv-2511.18750».identDistrib_pullCount_runOptimismAct`,
  `Papers.«arxiv-2511.18750».lemma_stab_seq_runOptimismAct`: identical arm pull distributions and
  `T / K` stability scaling for symmetric optimism policies.
* `Papers.«arxiv-2511.18750».lockIn_pullCount_of_upperEnvelope`: deterministic lock-in on `[t₀, T)`
  yielding `n_{0,T} / T ≥ (K + 1) / (2K)` and `n_{a,T} / T ≤ 1 / (2K)` (`eqn-ezero-cont`,
  `eqn-Event-AV`).

## Source correspondence

* `alg:moss` (`main.tex:282-302`), `algo:optimism` (`main.tex:551-553`): `chooseOptimismArm`,
  `runOptimismAct`
* `assump:UCB-func`, `assump:H-G`, `assump:ucb-bound`, `eqn:tail-event` (`main.tex:558-583`):
  `tailEvent`, `IsNonPulledAntitone`, `HasTailSandwich`
* `lemma-stab-seq` (`main.tex:858-860, 1946-1986`): `lemma_stab_seq_of_identDistrib`,
  `lemma_stab_seq_runOptimismAct`
* `eqn-ezero-cont` (`main.tex:891-894`), `eqn:stability-event` (`main.tex:910-914`),
  `eqn-Event-AV` (`main.tex:1846-1868`): `lockIn_pullCount_of_upperEnvelope`,
  `liminf_measureReal_inter_tailEvent_eq`

## Formalization notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section TailStability

variable {K : ℕ} {Ω : Type*}

private theorem tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Tail stability event `ℰ_T` (`eqn:tail-event`, `main.tex:568-571`) at `t₀ = T / (2 * K)`. -/
def tailEvent (K T : ℕ) (nPull : ℕ → Fin K → ℕ → Ω → ℕ) : Set Ω :=
  {ω | ∀ a : Fin K,
    (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (nPull T a (T / (2 * K)) ω : ℝ) ∧
    (nPull T a (T / (2 * K)) ω : ℝ) ≤ 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)}

theorem tailEvent_iff (K T : ℕ) (nPull : ℕ → Fin K → ℕ → Ω → ℕ) (ω : Ω) :
    ω ∈ tailEvent K T nPull ↔
      ∀ a : Fin K,
        (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (nPull T a (T / (2 * K)) ω : ℝ) ∧
        (nPull T a (T / (2 * K)) ω : ℝ) ≤ 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2) := by
  rfl

/-- **Deterministic scaling lemma (`lemma-stab-seq`, `main.tex:858-860`)**: any stable bandit
algorithm with total pull budget `T` and identically distributed arm pull counts has deterministic
scaling `n*_{a,T} = T / K`. -/
theorem lemma_stab_seq_of_identDistrib [NeZero K] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {nPull : ℕ → Fin K → Ω → ℕ}
    (hsum : ∀ T ω, ∑ a : Fin K, nPull T a ω = T)
    (hident : ∀ T (a : Fin K), IdentDistrib (nPull T a) (nPull T 0) P P)
    (hstab : IsStableBandit P (fun T a ω ↦ nPull T a ω)) :
    ∀ a : Fin K, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T ↦ P.real {ω | ε ≤ |(nPull T a ω : ℝ) / ((T : ℝ) / (K : ℝ)) - 1|})
        atTop (𝓝 0) := by
  rcases (isStableBandit_iff _ _).mp hstab with ⟨nStar, hnStar, hconv⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have h0 : ∀ a : Fin K, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T ↦ P.real {ω | ε ≤ |(nPull T a ω : ℝ) / nStar 0 T - 1|})
        atTop (𝓝 0) := by
    intro a ε hε
    have heq : ∀ T, P.real {ω | ε ≤ |(nPull T a ω : ℝ) / nStar 0 T - 1|} =
        P.real {ω | ε ≤ |(nPull T 0 ω : ℝ) / nStar 0 T - 1|} := by
      intro T
      let S : Set ℕ := {n : ℕ | ε ≤ |(n : ℝ) / nStar 0 T - 1|}
      have hS : MeasurableSet S := trivial
      have hmap : P.map (nPull T a) S = P.map (nPull T 0) S := by rw [(hident T a).map_eq]
      rw [Measure.map_apply_of_aemeasurable (hident T a).aemeasurable_fst hS,
        Measure.map_apply_of_aemeasurable (hident T a).aemeasurable_snd hS] at hmap
      exact congrArg ENNReal.toReal hmap
    simp_rw [heq]
    exact hconv 0 ε hε
  have hT_lim : Tendsto (fun T : ℕ ↦ (T : ℝ) / nStar 0 T) atTop (𝓝 (K : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hε : 0 < δ / (K : ℝ) := div_pos hδ hK_pos
    have hsum_lim : Tendsto (fun T : ℕ ↦ ∑ a : Fin K,
        P.real {ω | δ / (K : ℝ) ≤ |(nPull T a ω : ℝ) / nStar 0 T - 1|}) atTop (𝓝 0) :=
      tendsto_sum_zero Finset.univ fun a _ ↦ h0 a (δ / (K : ℝ)) hε
    obtain ⟨N₁, hN₁⟩ :=
      (hsum_lim.eventually (eventually_lt_nhds zero_lt_one)).exists_forall_of_atTop
    obtain ⟨N₂, hN₂⟩ :=
      ((hnStar 0).eventually (eventually_gt_atTop (0 : ℝ))).exists_forall_of_atTop
    refine ⟨max N₁ N₂, fun T hT ↦ ?_⟩
    have hn_pos : 0 < nStar 0 T := hN₂ T (le_trans (le_max_right _ _) hT)
    let E : Fin K → Set Ω := fun a ↦ {ω | δ / (K : ℝ) ≤ |(nPull T a ω : ℝ) / nStar 0 T - 1|}
    have hlt1 : P.real (⋃ a : Fin K, E a) < 1 :=
      (measureReal_iUnion_fintype_le E).trans_lt (hN₁ T (le_trans (le_max_left _ _) hT))
    have hne : (⋃ a : Fin K, E a)ᶜ.Nonempty := by
      by_contra hbot
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hbot
      rw [hbot, probReal_univ] at hlt1
      exact lt_irrefl 1 hlt1
    rcases hne with ⟨ω, hω⟩
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, E, Set.mem_ofPred_eq, not_le] at hω
    have hsum_cast : ∑ a : Fin K, (nPull T a ω : ℝ) = (T : ℝ) := by
      exact_mod_cast hsum T ω
    have hdiff : (T : ℝ) / nStar 0 T - (K : ℝ) =
        ∑ a : Fin K, ((nPull T a ω : ℝ) / nStar 0 T - 1) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_cast, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Real.dist_eq, hdiff]
    calc |∑ a : Fin K, ((nPull T a ω : ℝ) / nStar 0 T - 1)|
        ≤ ∑ a : Fin K, |(nPull T a ω : ℝ) / nStar 0 T - 1| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _a : Fin K, δ / (K : ℝ) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          fun a _ ↦ hω a
      _ = δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ δ hK_pos.ne'
  have hr_lim : Tendsto (fun T : ℕ ↦ nStar 0 T / ((T : ℝ) / (K : ℝ))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun T : ℕ ↦ ((T : ℝ) / nStar 0 T) / (K : ℝ)) atTop (𝓝 1) := by
      simpa [hK_pos.ne'] using hT_lim.div_const (K : ℝ)
    have hinv' : Tendsto (fun T : ℕ ↦ (((T : ℝ) / nStar 0 T) / (K : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using hinv.inv₀ one_ne_zero
    refine hinv'.congr' ?_
    filter_upwards [(hnStar 0).eventually (eventually_gt_atTop 0),
      eventually_ge_atTop 1] with T hn hT1
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
    field_simp [hn.ne', hTpos.ne', hK_pos.ne']
  intro a ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h0 a (ε / 4) (by linarith)) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [(hnStar 0).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1,
    hr_lim.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)),
    hr_lim.eventually (Metric.ball_mem_nhds 1 (by positivity : 0 < ε / 2))] with T hn hT1 hr2 hrε
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hid : (nPull T a ω : ℝ) / ((T : ℝ) / (K : ℝ)) - 1 =
      (nStar 0 T / ((T : ℝ) / (K : ℝ))) * ((nPull T a ω : ℝ) / nStar 0 T - 1) +
      (nStar 0 T / ((T : ℝ) / (K : ℝ)) - 1) := by
    field_simp [hn.ne', hTpos.ne', hK_pos.ne']; ring
  have hr_nonneg : 0 ≤ nStar 0 T / ((T : ℝ) / (K : ℝ)) := by positivity
  rw [Real.dist_eq] at hrε
  have hbound : |(nPull T a ω : ℝ) / ((T : ℝ) / (K : ℝ)) - 1| < ε := by
    rw [hid]
    calc |(nStar 0 T / ((T : ℝ) / (K : ℝ))) * ((nPull T a ω : ℝ) / nStar 0 T - 1) +
          (nStar 0 T / ((T : ℝ) / (K : ℝ)) - 1)|
        ≤ |(nStar 0 T / ((T : ℝ) / (K : ℝ))) * ((nPull T a ω : ℝ) / nStar 0 T - 1)| +
          |nStar 0 T / ((T : ℝ) / (K : ℝ)) - 1| := abs_add_le _ _
      _ = (nStar 0 T / ((T : ℝ) / (K : ℝ))) * |(nPull T a ω : ℝ) / nStar 0 T - 1| +
          |nStar 0 T / ((T : ℝ) / (K : ℝ)) - 1| := by
          rw [abs_mul, abs_of_nonneg hr_nonneg]
      _ < 2 * (ε / 4) + ε / 2 := by
          have hmul : (nStar 0 T / ((T : ℝ) / (K : ℝ))) *
              |(nPull T a ω : ℝ) / nStar 0 T - 1| ≤ 2 * (ε / 4) :=
            mul_le_mul hr2.le hlt.le (abs_nonneg _) (by positivity)
          linarith
      _ = ε := by ring
  exact absurd hω (not_le.mpr hbound)

/-- Under sub-horizon stability at `t₀ = T / (2 * K)`, the complement of `tailEvent` has
vanishing probability as `T → ∞` (`eqn:stability-event`, `main.tex:908-913`). -/
theorem tendsto_prob_compl_tailEvent_of_subhorizon_stable [NeZero K] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {nPull : ℕ → Fin K → ℕ → Ω → ℕ}
    (hsub : ∀ a : Fin K, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T ↦ P.real
        {ω | ε ≤ |(nPull T a (T / (2 * K)) ω : ℝ) / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) - 1|})
        atTop (𝓝 0)) :
    Tendsto (fun T ↦ P.real (tailEvent K T nPull)ᶜ) atTop (𝓝 0) := by
  have hK_pos_nat : 0 < K := NeZero.pos K
  have h2K_pos : 0 < 2 * K := Nat.mul_pos (by decide) hK_pos_nat
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos_nat
  have hsum_lim : Tendsto (fun T : ℕ ↦ ∑ a : Fin K, P.real {ω | (1 / 4 : ℝ) ≤
      |(nPull T a (T / (2 * K)) ω : ℝ) / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) - 1|})
      atTop (𝓝 0) :=
    tendsto_sum_zero Finset.univ fun a _ ↦ hsub a (1 / 4) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (6 * K)] with T hT
  let E : Fin K → Set Ω := fun a ↦ {ω | (1 / 4 : ℝ) ≤
    |(nPull T a (T / (2 * K)) ω : ℝ) / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) - 1|}
  refine le_trans (measureReal_mono fun ω hω ↦ ?_) (measureReal_iUnion_fintype_le E)
  simp only [Set.mem_compl_iff, tailEvent_iff, not_forall, not_and_or, not_le] at hω
  rcases hω with ⟨a, hlt | hgt⟩
  · refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    simp only [E, Set.mem_ofPred_eq]
    by_contra! hclose
    have hlt_nat : T < 2 * K * (T / (2 * K) + 1) := Nat.lt_mul_div_succ T h2K_pos
    have hlt_r : (T : ℝ) < 2 * (K : ℝ) * (((T / (2 * K) : ℕ) : ℝ) + 1) := by
      exact_mod_cast hlt_nat
    have hT_ge : 6 * (K : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hm_pos : (0 : ℝ) < ((T / (2 * K) : ℕ) : ℝ) / (K : ℝ) := by
      have h1 : 1 ≤ T / (2 * K) := Nat.div_pos (by omega) h2K_pos
      have h1r : (1 : ℝ) ≤ ((T / (2 * K) : ℕ) : ℝ) := by exact_mod_cast h1
      positivity
    have hm_lb : (T : ℝ) / (3 * (K : ℝ) ^ 2) ≤ ((T / (2 * K) : ℕ) : ℝ) / (K : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hK_pos]
      have h3 : (T : ℝ) < (3 * ((T / (2 * K) : ℕ) : ℝ)) * (K : ℝ) := by
        nlinarith [hlt_r, hT_ge, hK_pos]
      nlinarith [h3, hK_pos]
    have hlo : (3 / 4 : ℝ) * (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) <
        (nPull T a (T / (2 * K)) ω : ℝ) := by
      have h1 : 1 - 1 / 4 < (nPull T a (T / (2 * K)) ω : ℝ) /
          (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) := by linarith [(abs_lt.mp hclose).1]
      nlinarith [(lt_div_iff₀ hm_pos).mp h1]
    have hbad : (T : ℝ) / (4 * (K : ℝ) ^ 2) < (nPull T a (T / (2 * K)) ω : ℝ) := by
      calc (T : ℝ) / (4 * (K : ℝ) ^ 2) = (3 / 4 : ℝ) * ((T : ℝ) / (3 * (K : ℝ) ^ 2)) := by
            ring
        _ ≤ (3 / 4 : ℝ) * (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) := by linarith
        _ < (nPull T a (T / (2 * K)) ω : ℝ) := hlo
    exact not_le_of_gt hlt hbad.le
  · refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    simp only [E, Set.mem_ofPred_eq]
    by_contra! hclose
    have hdiv_le : ((T / (2 * K) : ℕ) : ℝ) ≤ (T : ℝ) / (2 * (K : ℝ)) := by
      have hle_nat : (T / (2 * K)) * (2 * K) ≤ T := Nat.div_mul_le_self T (2 * K)
      have hle_r : ((T / (2 * K) : ℕ) : ℝ) * (2 * (K : ℝ)) ≤ (T : ℝ) := by exact_mod_cast hle_nat
      exact (le_div_iff₀ (by positivity)).mpr hle_r
    have hm_pos : (0 : ℝ) < ((T / (2 * K) : ℕ) : ℝ) / (K : ℝ) := by
      have h1 : 1 ≤ T / (2 * K) := Nat.div_pos (by omega) h2K_pos
      have h1r : (1 : ℝ) ≤ ((T / (2 * K) : ℕ) : ℝ) := by exact_mod_cast h1
      positivity
    have hhi : (nPull T a (T / (2 * K)) ω : ℝ) <
        (5 / 4 : ℝ) * (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) := by
      have h1 : (nPull T a (T / (2 * K)) ω : ℝ) /
          (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) < 1 + 1 / 4 := by linarith [(abs_lt.mp hclose).2]
      nlinarith [(div_lt_iff₀ hm_pos).mp h1]
    have hbad : (nPull T a (T / (2 * K)) ω : ℝ) ≤ 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2) := by
      calc (nPull T a (T / (2 * K)) ω : ℝ)
          ≤ (5 / 4 : ℝ) * (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) := hhi.le
        _ ≤ (5 / 4 : ℝ) * (((T : ℝ) / (2 * (K : ℝ))) / (K : ℝ)) := by
            gcongr
        _ = 5 * (T : ℝ) / (8 * (K : ℝ) ^ 2) := by ring
        _ ≤ 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2) := by
            have hnn : (0 : ℝ) ≤ (T : ℝ) / (K : ℝ) ^ 2 := by positivity
            linarith [show 5 * (T : ℝ) / (8 * (K : ℝ) ^ 2) = (5 / 8 : ℝ) * ((T : ℝ) / (K : ℝ) ^ 2)
              by ring,
              show 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2) = (6 / 8 : ℝ) * ((T : ℝ) / (K : ℝ) ^ 2)
              by ring]
    exact not_le_of_gt hgt hbad

theorem measurableSet_tailEvent [MeasurableSpace Ω] {K T : ℕ}
    {nPull : ℕ → Fin K → ℕ → Ω → ℕ} (hm : ∀ a, Measurable (nPull T a (T / (2 * K)))) :
    MeasurableSet (tailEvent K T nPull) := by
  have hEq : tailEvent K T nPull = ⋂ a : Fin K,
      ({ω | (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (nPull T a (T / (2 * K)) ω : ℝ)} ∩
       {ω | (nPull T a (T / (2 * K)) ω : ℝ) ≤ 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)}) := by
    ext ω; simp [tailEvent_iff]
  rw [hEq]
  refine MeasurableSet.iInter fun (a : Fin K) ↦ MeasurableSet.inter ?_ ?_
  · exact measurableSet_le measurable_const (measurable_from_top.comp (hm a))
  · exact measurableSet_le (measurable_from_top.comp (hm a)) measurable_const

/-- Measurable version of `tendsto_prob_compl_tailEvent_of_subhorizon_stable`:
`P(ℰ_T) → 1` as `T → ∞`. -/
theorem tendsto_prob_tailEvent_of_subhorizon_stable [NeZero K] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {nPull : ℕ → Fin K → ℕ → Ω → ℕ}
    (hm : ∀ T a, Measurable (nPull T a (T / (2 * K))))
    (hsub : ∀ a : Fin K, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T ↦ P.real
        {ω | ε ≤ |(nPull T a (T / (2 * K)) ω : ℝ) / (((T / (2 * K) : ℕ) : ℝ) / (K : ℝ)) - 1|})
        atTop (𝓝 0)) :
    Tendsto (fun T ↦ P.real (tailEvent K T nPull)) atTop (𝓝 1) := by
  have heq : ∀ T, P.real (tailEvent K T nPull) = 1 - P.real (tailEvent K T nPull)ᶜ := by
    intro T
    rw [measureReal_compl (measurableSet_tailEvent (hm T)), probReal_univ]
    ring
  simp_rw [heq]
  simpa using tendsto_const_nhds.sub (tendsto_prob_compl_tailEvent_of_subhorizon_stable hsub)

/-- For a horizon-independent bandit rule (`nPull T a t = nPull (T / (2 * K)) a (T / (2 * K))`),
symmetric terminal stability implies `P(ℰ_Tᶜ) → 0` unconditionally (`main.tex:906-908`). -/
theorem tendsto_prob_compl_tailEvent_of_horizonIndep [NeZero K] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {nPull : ℕ → Fin K → ℕ → Ω → ℕ}
    (hhi : ∀ T T' a t, t ≤ T → t ≤ T' → nPull T a t = nPull T' a t)
    (hsum : ∀ T ω, ∑ a : Fin K, nPull T a T ω = T)
    (hident : ∀ T (a : Fin K), IdentDistrib (nPull T a T) (nPull T 0 T) P P)
    (hstab : IsStableBandit P (fun T a ω ↦ nPull T a T ω)) :
    Tendsto (fun T ↦ P.real (tailEvent K T nPull)ᶜ) atTop (𝓝 0) := by
  have hlim := lemma_stab_seq_of_identDistrib hsum hident hstab
  refine tendsto_prob_compl_tailEvent_of_subhorizon_stable fun a ε hε ↦ ?_
  have h2K : 2 * K ≠ 0 := (Nat.mul_pos (by decide) (NeZero.pos K)).ne'
  have ht0 : Tendsto (fun T : ℕ ↦ T / (2 * K)) atTop atTop :=
    Nat.tendsto_div_const_atTop h2K
  have hcomp := (hlim a ε hε).comp ht0
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * K)] with T _
  have hle : T / (2 * K) ≤ T := Nat.div_le_self T (2 * K)
  simp only [Function.comp_apply]
  congr 2; ext ω
  rw [hhi T (T / (2 * K)) a (T / (2 * K)) hle le_rfl]

/-- Stability event intersection identity (`eqn:stability-event`, `main.tex:910-914`): when
`P(ℰ_Tᶜ) → 0`, intersecting any measurable sequence `A T` with `ℰ_T` preserves `liminf`. -/
theorem liminf_measureReal_inter_tailEvent_eq [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {nPull : ℕ → Fin K → ℕ → Ω → ℕ} {A : ℕ → Set Ω}
    (hm : ∀ T a, Measurable (nPull T a (T / (2 * K))))
    (htail : Tendsto (fun T ↦ P.real (tailEvent K T nPull)ᶜ) atTop (𝓝 0)) :
    liminf (fun T ↦ P.real (A T)) atTop =
      liminf (fun T ↦ P.real (A T ∩ tailEvent K T nPull)) atTop := by
  have hdiff : Tendsto (fun T ↦ P.real (A T) - P.real (A T ∩ tailEvent K T nPull))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (Eventually.of_forall fun T ↦ sub_nonneg.mpr (measureReal_mono Set.inter_subset_left))
      (Eventually.of_forall fun T ↦ ?_)
    have hE := measurableSet_tailEvent (hm T)
    have hsplit : P.real (A T ∩ tailEvent K T nPull) + P.real (A T \ tailEvent K T nPull) =
        P.real (A T) :=
      measureReal_inter_add_sdiff (μ := P) hE
    have hle : P.real (A T \ tailEvent K T nPull) ≤ P.real (tailEvent K T nPull)ᶜ :=
      measureReal_mono (μ := P) fun _ h ↦ h.2
    linarith
  have hbdd_le_inter : IsBoundedUnder (· ≤ ·) atTop
      (fun T ↦ P.real (A T ∩ tailEvent K T nPull)) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun _ ↦ measureReal_le_one)⟩
  have hbdd_ge_inter : IsBoundedUnder (· ≥ ·) atTop
      (fun T ↦ P.real (A T ∩ tailEvent K T nPull)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ measureReal_nonneg)⟩
  have hbdd_le_A : IsBoundedUnder (· ≤ ·) atTop (fun T ↦ P.real (A T)) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun _ ↦ measureReal_le_one)⟩
  refine le_antisymm ?_ (liminf_le_liminf (Eventually.of_forall fun _ ↦
    measureReal_mono (μ := P) Set.inter_subset_left) hbdd_ge_inter hbdd_le_A.isCobounded_ge)
  have hEq_add : (fun T ↦ P.real (A T)) =
      (fun T ↦ P.real (A T) - P.real (A T ∩ tailEvent K T nPull)) +
      (fun T ↦ P.real (A T ∩ tailEvent K T nPull)) := by
    ext T; simp [Pi.add_apply]
  calc liminf (fun T ↦ P.real (A T)) atTop
      = liminf ((fun T ↦ P.real (A T) - P.real (A T ∩ tailEvent K T nPull)) +
          (fun T ↦ P.real (A T ∩ tailEvent K T nPull))) atTop := by rw [hEq_add]
    _ ≤ limsup (fun T ↦ P.real (A T) - P.real (A T ∩ tailEvent K T nPull)) atTop +
        liminf (fun T ↦ P.real (A T ∩ tailEvent K T nPull)) atTop :=
        liminf_add_le hdiff.isBoundedUnder_ge hdiff.isBoundedUnder_le
          hbdd_ge_inter hbdd_le_inter.isCobounded_ge
    _ = liminf (fun T ↦ P.real (A T ∩ tailEvent K T nPull)) atTop := by
        rw [hdiff.limsup_eq, zero_add]

end TailStability

section OptimismExecution

variable {K : ℕ}

/-- Single-round arm selection (`alg:moss`, `algo:optimism`): if any arm has `0` pulls so far,
pulls the first unpulled arm in priority order `π 0, ..., π (K - 1)`; otherwise selects the first
arm in priority order `π` attaining `max_b ucb T b m n`. -/
noncomputable def chooseOptimismArm [NeZero K]
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ)
    (T : ℕ) (m : Fin K → ℝ) (n : Fin K → ℕ) (π : Equiv.Perm (Fin K)) : Fin K := by
  classical
  let unpulled : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ n (π i) = 0
  exact if hun : unpulled.Nonempty then
    π (unpulled.min' hun)
  else
    let uMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun b : Fin K ↦ ucb T b m n
    let maxIdx : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ ucb T (π i) m n = uMax
    have hmax : maxIdx.Nonempty := by
      obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun b : Fin K ↦ ucb T b m n)
      exact ⟨π.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [uMax, hb.symm]⟩⟩
    π (maxIdx.min' hmax)

theorem chooseOptimismArm_def [NeZero K]
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ)
    (T : ℕ) (m : Fin K → ℝ) (n : Fin K → ℕ) (π : Equiv.Perm (Fin K)) :
    chooseOptimismArm ucb T m n π =
      by classical
      exact
        let unpulled : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ n (π i) = 0
        if hun : unpulled.Nonempty then
          π (unpulled.min' hun)
        else
          let uMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun b : Fin K ↦ ucb T b m n
          let maxIdx : Finset (Fin K) :=
            Finset.univ.filter fun i : Fin K ↦ ucb T (π i) m n = uMax
          have hmax : maxIdx.Nonempty := by
            obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
              (fun b : Fin K ↦ ucb T b m n)
            exact ⟨π.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [uMax, hb.symm]⟩⟩
          π (maxIdx.min' hmax) := by
  rfl

theorem chooseOptimismArm_pullCount_eq_zero_of_exists [NeZero K]
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ)
    (T : ℕ) (m : Fin K → ℝ) (n : Fin K → ℕ) (π : Equiv.Perm (Fin K))
    (h : ∃ b : Fin K, n b = 0) :
    n (chooseOptimismArm ucb T m n π) = 0 := by
  classical
  rcases h with ⟨b, hb⟩
  have hun : (Finset.univ.filter fun i : Fin K ↦ n (π i) = 0).Nonempty :=
    ⟨π.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩⟩
  simp only [chooseOptimismArm, hun, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hun)).2

theorem le_ucb_chooseOptimismArm_of_pos [NeZero K]
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ)
    (T : ℕ) (m : Fin K → ℝ) (n : Fin K → ℕ) (π : Equiv.Perm (Fin K))
    (hpos : ∀ b : Fin K, 0 < n b) (b : Fin K) :
    ucb T b m n ≤ ucb T (chooseOptimismArm ucb T m n π) m n := by
  classical
  have hun : ¬ (Finset.univ.filter fun i : Fin K ↦ n (π i) = 0).Nonempty := by
    rintro ⟨i, hi⟩
    exact (hpos (π i)).ne' (Finset.mem_filter.mp hi).2
  simp only [chooseOptimismArm, hun, ↓reduceDIte]
  let uMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun c : Fin K ↦ ucb T c m n
  let maxIdx : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ ucb T (π i) m n = uMax
  have hmax : maxIdx.Nonempty := by
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun c : Fin K ↦ ucb T c m n)
    exact ⟨π.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [uMax, hc.symm]⟩⟩
  have heq : ucb T (π (maxIdx.min' hmax)) m n = uMax :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hmax)).2
  exact (Finset.le_sup' (fun c : Fin K ↦ ucb T c m n) (Finset.mem_univ b)).trans_eq heq.symm

theorem chooseOptimismArm_eq_of_strictMax [NeZero K]
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ)
    (T : ℕ) (m : Fin K → ℝ) (n : Fin K → ℕ) (π : Equiv.Perm (Fin K))
    (hpos : ∀ b : Fin K, 0 < n b) {a : Fin K}
    (hstrict : ∀ b : Fin K, b ≠ a → ucb T b m n < ucb T a m n) :
    chooseOptimismArm ucb T m n π = a := by
  by_contra hne
  exact (hstrict _ hne).not_ge (le_ucb_chooseOptimismArm_of_pos ucb T m n π hpos a)

/-- Bijective priority ordering `{f : Fin K → Fin K // Function.Injective f}` on arms, carrying
canonical `Fintype`, `MeasurableSpace`, and `DiscreteMeasurableSpace` instances. -/
abbrev TiePriority (K : ℕ) : Type :=
  {f : Fin K → Fin K // Function.Injective f}

/-- Underlying permutation of a `TiePriority`. -/
noncomputable def TiePriority.toPerm (p : TiePriority K) : Equiv.Perm (Fin K) :=
  Equiv.ofBijective p.1 (Finite.injective_iff_bijective.mp p.2)

@[simp]
theorem TiePriority.toPerm_apply (p : TiePriority K) (i : Fin K) :
    p.toPerm i = p.1 i := by rfl

/-- Left action of `Equiv.Perm (Fin K)` on `TiePriority K`. -/
def TiePriority.mulLeft (σ : Equiv.Perm (Fin K)) (p : TiePriority K) : TiePriority K :=
  ⟨σ ∘ p.1, σ.injective.comp p.2⟩

@[simp]
theorem TiePriority.toPerm_mulLeft (σ : Equiv.Perm (Fin K)) (p : TiePriority K) :
    (TiePriority.mulLeft σ p).toPerm = σ * p.toPerm := by
  ext i; rfl

/-- Deterministic one-step state transition `(m, n) ↦ (m', n')` when pulling arm `a` and
observing reward `x`. -/
noncomputable def stepBanditState [DecidableEq (Fin K)]
    (s : (Fin K → ℝ) × (Fin K → ℕ)) (a : Fin K) (x : ℝ) : (Fin K → ℝ) × (Fin K → ℕ) :=
  (Function.update s.1 a (((s.2 a : ℝ) * s.1 a + x) / ((s.2 a : ℝ) + 1)),
   Function.update s.2 a (s.2 a + 1))

theorem stepBanditState_def [DecidableEq (Fin K)]
    (s : (Fin K → ℝ) × (Fin K → ℕ)) (a : Fin K) (x : ℝ) :
    stepBanditState s a x =
      (Function.update s.1 a (((s.2 a : ℝ) * s.1 a + x) / ((s.2 a : ℝ) + 1)),
       Function.update s.2 a (s.2 a + 1)) := by rfl

@[simp]
theorem stepBanditState_fst [DecidableEq (Fin K)]
    (s : (Fin K → ℝ) × (Fin K → ℕ)) (a : Fin K) (x : ℝ) :
    (stepBanditState s a x).1 =
      Function.update s.1 a (((s.2 a : ℝ) * s.1 a + x) / ((s.2 a : ℝ) + 1)) := by rfl

@[simp]
theorem stepBanditState_snd [DecidableEq (Fin K)]
    (s : (Fin K → ℝ) × (Fin K → ℕ)) (a : Fin K) (x : ℝ) :
    (stepBanditState s a x).2 = Function.update s.2 a (s.2 a + 1) := by rfl

/-- Empirical-mean and pull-count trajectory `(m_t, n_t)` under `ucb`, reward `tape`, and
tie-breakers `tie`. -/
noncomputable def runOptimismState [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K) :
    ℕ → Ω → (Fin K → ℝ) × (Fin K → ℕ)
  | 0, _ => (0, 0)
  | t + 1, ω =>
    let s := runOptimismState ucb T tape tie t ω
    let a := chooseOptimismArm ucb T s.1 s.2 (tie t ω).toPerm
    stepBanditState s a (tape a (s.2 a) ω)

@[simp]
theorem runOptimismState_zero [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K) (ω : Ω) :
    runOptimismState ucb T tape tie 0 ω = (0, 0) := by rfl

theorem runOptimismState_succ [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K) (t : ℕ) (ω : Ω) :
    runOptimismState ucb T tape tie (t + 1) ω =
      let s := runOptimismState ucb T tape tie t ω
      let a := chooseOptimismArm ucb T s.1 s.2 (tie t ω).toPerm
      stepBanditState s a (tape a (s.2 a) ω) := by rfl

/-- Sequential action process `A_t` generated by an optimism UCB rule (`alg:moss`,
`algo:optimism`). -/
noncomputable def runOptimismAct [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K) (t : ℕ) (ω : Ω) : Fin K :=
  chooseOptimismArm ucb T (runOptimismState ucb T tape tie t ω).1
    (runOptimismState ucb T tape tie t ω).2 (tie t ω).toPerm

theorem runOptimismState_eq_empMean_pullCount [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K) (t : ℕ) (ω : Ω) :
    runOptimismState ucb T tape tie t ω =
      (fun a ↦ empMean tape (runOptimismAct ucb T tape tie) a t ω,
       fun a ↦ pullCount (runOptimismAct ucb T tape tie) a t ω) := by
  induction t with
  | zero =>
    ext a <;> simp [runOptimismState, empMean_def]
  | succ t ih =>
    have hm : (runOptimismState ucb T tape tie t ω).1 =
        fun a ↦ empMean tape (runOptimismAct ucb T tape tie) a t ω := congrArg Prod.fst ih
    have hn : (runOptimismState ucb T tape tie t ω).2 =
        fun a ↦ pullCount (runOptimismAct ucb T tape tie) a t ω := congrArg Prod.snd ih
    let act0 := runOptimismAct ucb T tape tie t ω
    ext a
    · simp only [runOptimismState, stepBanditState]
      change Function.update (runOptimismState ucb T tape tie t ω).1 act0
        ((((runOptimismState ucb T tape tie t ω).2 act0 : ℝ) *
          (runOptimismState ucb T tape tie t ω).1 act0 +
          tape act0 ((runOptimismState ucb T tape tie t ω).2 act0) ω) /
          (((runOptimismState ucb T tape tie t ω).2 act0 : ℝ) + 1)) a = _
      by_cases ha : a = act0
      · subst ha
        simp only [Function.update_self, hm, hn, empMean_def, pullCount_succ, ↓reduceIte,
          tapeMean_succ, act0]
      · simp only [Function.update_of_ne ha, hm, empMean_def, pullCount_succ, Ne.symm ha,
          ↓reduceIte, act0]
    · simp only [runOptimismState, stepBanditState]
      change Function.update (runOptimismState ucb T tape tie t ω).2 act0
        ((runOptimismState ucb T tape tie t ω).2 act0 + 1) a = _
      by_cases ha : a = act0
      · subst ha; simp [hn, act0]
      · simp [Function.update_of_ne ha, hn, Ne.symm ha, act0]

@[simp]
theorem runOptimismState_fst [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K) (t : ℕ) (ω : Ω) :
    (runOptimismState ucb T tape tie t ω).1 =
      fun a ↦ empMean tape (runOptimismAct ucb T tape tie) a t ω :=
  congrArg Prod.fst (runOptimismState_eq_empMean_pullCount ucb T tape tie t ω)

@[simp]
theorem runOptimismState_snd [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K) (t : ℕ) (ω : Ω) :
    (runOptimismState ucb T tape tie t ω).2 =
      fun a ↦ pullCount (runOptimismAct ucb T tape tie) a t ω :=
  congrArg Prod.snd (runOptimismState_eq_empMean_pullCount ucb T tape tie t ω)

theorem runOptimismAct_apply [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K) (t : ℕ) (ω : Ω) :
    runOptimismAct ucb T tape tie t ω =
      chooseOptimismArm ucb T
        (fun a ↦ empMean tape (runOptimismAct ucb T tape tie) a t ω)
        (fun a ↦ pullCount (runOptimismAct ucb T tape tie) a t ω)
        (tie t ω).toPerm := by
  simp [runOptimismAct]

/-- During the initialization rounds `0, ..., K - 1`, each round pulls a distinct previously
unpulled arm, so after `K` rounds every arm has pull count `1`. -/
theorem card_pos_pullCount_runOptimismAct [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K)
    {t : ℕ} (ht : t ≤ K) (ω : Ω) :
    (Finset.univ.filter fun a : Fin K ↦
      0 < pullCount (runOptimismAct ucb T tape tie) a t ω).card = t := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
    have ht_lt : t < K := Nat.lt_of_succ_le ht
    have hcard_t := ih ht_lt.le
    have hex_zero : ∃ b : Fin K, pullCount (runOptimismAct ucb T tape tie) b t ω = 0 := by
      by_contra! hall
      have huniv : (Finset.univ.filter fun a : Fin K ↦
          0 < pullCount (runOptimismAct ucb T tape tie) a t ω) = Finset.univ := by
        ext a; simp [Nat.pos_of_ne_zero (hall a)]
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard_t
      omega
    have hact0 : pullCount (runOptimismAct ucb T tape tie)
        (runOptimismAct ucb T tape tie t ω) t ω = 0 := by
      rw [runOptimismAct_apply]
      exact chooseOptimismArm_pullCount_eq_zero_of_exists ucb T _ _ _ hex_zero
    have heq_set : (Finset.univ.filter fun a : Fin K ↦
        0 < pullCount (runOptimismAct ucb T tape tie) a (t + 1) ω) =
        insert (runOptimismAct ucb T tape tie t ω)
          (Finset.univ.filter fun a : Fin K ↦
            0 < pullCount (runOptimismAct ucb T tape tie) a t ω) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, pullCount_succ]
      by_cases ha : runOptimismAct ucb T tape tie t ω = a
      · subst ha; simp
      · simp [ha, Ne.symm ha]
    rw [heq_set, Finset.card_insert_of_notMem, hcard_t]
    simp [hact0]

theorem pullCount_runOptimismAct_at_K [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K) (a : Fin K) (ω : Ω) :
    pullCount (runOptimismAct ucb T tape tie) a K ω = 1 := by
  classical
  have hcard := card_pos_pullCount_runOptimismAct ucb T tape tie le_rfl ω
  have hall_pos : ∀ b : Fin K, 0 < pullCount (runOptimismAct ucb T tape tie) b K ω := by
    have huniv : (Finset.univ.filter fun b : Fin K ↦
        0 < pullCount (runOptimismAct ucb T tape tie) b K ω) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [hcard])
    intro b
    have hb : b ∈ Finset.univ.filter fun b : Fin K ↦
        0 < pullCount (runOptimismAct ucb T tape tie) b K ω := by
      rw [huniv]; exact Finset.mem_univ b
    exact (Finset.mem_filter.mp hb).2
  have hsum := sum_pullCount (runOptimismAct ucb T tape tie) K ω
  by_contra hne1
  have hge2 : 2 ≤ pullCount (runOptimismAct ucb T tape tie) a K ω := by
    have := hall_pos a; omega
  have hgt : K < ∑ b : Fin K, pullCount (runOptimismAct ucb T tape tie) b K ω := by
    calc K = ∑ _b : Fin K, 1 := by simp
      _ < ∑ b : Fin K, pullCount (runOptimismAct ucb T tape tie) b K ω :=
        Finset.sum_lt_sum (fun b _ ↦ hall_pos b) ⟨a, Finset.mem_univ a, hge2⟩
  omega

theorem pullCount_runOptimismAct_pos_of_le [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K)
    {t : ℕ} (ht : K ≤ t) (a : Fin K) (ω : Ω) :
    0 < pullCount (runOptimismAct ucb T tape tie) a t ω := by
  have h1 := pullCount_runOptimismAct_at_K ucb T tape tie a ω
  have hmono := pullCount_mono (runOptimismAct ucb T tape tie) a ht ω
  omega

theorem runOptimismAct_eq_of_strictMax [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K)
    {t : ℕ} (ht : K ≤ t) {a : Fin K} {ω : Ω}
    (hstrict : ∀ b : Fin K, b ≠ a →
      ucb T b (fun c ↦ empMean tape (runOptimismAct ucb T tape tie) c t ω)
        (fun c ↦ pullCount (runOptimismAct ucb T tape tie) c t ω) <
      ucb T a (fun c ↦ empMean tape (runOptimismAct ucb T tape tie) c t ω)
        (fun c ↦ pullCount (runOptimismAct ucb T tape tie) c t ω)) :
    runOptimismAct ucb T tape tie t ω = a := by
  rw [runOptimismAct_apply]
  exact chooseOptimismArm_eq_of_strictMax ucb T _ _ _
    (fun b ↦ pullCount_runOptimismAct_pos_of_le ucb T tape tie ht b ω) hstrict

/-- Measurability condition on UCB index maps (`(A1)`). -/
def IsMeasurableUCB (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) : Prop :=
  ∀ T a n, Measurable fun m : Fin K → ℝ ↦ ucb T a m n

theorem isMeasurableUCB_iff (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) :
    IsMeasurableUCB ucb ↔ ∀ T a n, Measurable fun m : Fin K → ℝ ↦ ucb T a m n := by
  rfl

theorem measurable_chooseOptimismArm_curried [NeZero K]
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ} (hmeas : IsMeasurableUCB ucb)
    (T : ℕ) (n : Fin K → ℕ) (π : Equiv.Perm (Fin K)) :
    Measurable fun m : Fin K → ℝ ↦ chooseOptimismArm ucb T m n π := by
  classical
  let unpulled : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ n (π i) = 0
  by_cases hun : unpulled.Nonempty
  · have heq : (fun m : Fin K → ℝ ↦ chooseOptimismArm ucb T m n π) =
        fun _ ↦ π (unpulled.min' hun) := by
      ext m; simp [chooseOptimismArm, unpulled, hun]
    rw [heq]
    exact measurable_const
  · refine measurable_to_countable' fun a : Fin K ↦ ?_
    let i₀ := π.symm a
    have hEq : (fun m : Fin K → ℝ ↦ chooseOptimismArm ucb T m n π) ⁻¹' {a} =
        (⋂ j : Fin K, {m : Fin K → ℝ | ucb T (π j) m n ≤ ucb T (π i₀) m n}) ∩
        (⋂ j ∈ Finset.univ.filter (· < i₀),
          {m : Fin K → ℝ | ucb T (π j) m n < ucb T (π i₀) m n}) := by
      ext m
      simp only [Set.mem_preimage, Set.mem_singleton_iff, chooseOptimismArm, unpulled, hun,
        ↓reduceDIte, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_ofPred_eq]
      let uMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun b : Fin K ↦ ucb T b m n
      let maxIdx : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ ucb T (π i) m n = uMax
      have hmax : maxIdx.Nonempty := by
        obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun b : Fin K ↦ ucb T b m n)
        exact ⟨π.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [uMax, hb.symm]⟩⟩
      constructor
      · intro hmin
        have hmin_eq : maxIdx.min' hmax = i₀ := π.injective (by simpa [i₀] using hmin)
        have hi₀_mem : i₀ ∈ maxIdx := hmin_eq ▸ Finset.min'_mem maxIdx hmax
        have hi₀_max : ucb T (π i₀) m n = uMax := (Finset.mem_filter.mp hi₀_mem).2
        refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
        · rw [hi₀_max]
          exact Finset.le_sup' (fun b : Fin K ↦ ucb T b m n) (Finset.mem_univ (π j))
        · have hj_le : ucb T (π j) m n ≤ uMax :=
            Finset.le_sup' (fun b : Fin K ↦ ucb T b m n) (Finset.mem_univ (π j))
          have hj_ne : ucb T (π j) m n ≠ uMax := by
            intro hjeq
            have hj_mem : j ∈ maxIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjeq⟩
            exact not_le_of_gt hj (hmin_eq ▸ Finset.min'_le maxIdx j hj_mem)
          rw [hi₀_max]
          exact lt_of_le_of_ne hj_le hj_ne
      · rintro ⟨hle, hlt⟩
        have hi₀_max : ucb T (π i₀) m n = uMax := by
          refine le_antisymm
            (Finset.le_sup' (fun b : Fin K ↦ ucb T b m n) (Finset.mem_univ (π i₀))) ?_
          refine Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_
          simpa using hle (π.symm b)
        have hi₀_mem : i₀ ∈ maxIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_max⟩
        have hmin_eq : maxIdx.min' hmax = i₀ := by
          refine le_antisymm (Finset.min'_le maxIdx i₀ hi₀_mem) ?_
          by_contra! hlt_min
          have hmem_min := Finset.min'_mem maxIdx hmax
          have heq_min : ucb T (π (maxIdx.min' hmax)) m n = uMax :=
            (Finset.mem_filter.mp hmem_min).2
          exact (hlt _ hlt_min).ne (heq_min.trans hi₀_max.symm)
        change π (maxIdx.min' hmax) = a
        rw [hmin_eq]
        exact π.apply_symm_apply a
    rw [hEq]
    refine MeasurableSet.inter (MeasurableSet.iInter fun j ↦ ?_)
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_)
    · exact measurableSet_le (hmeas T (π j) n) (hmeas T (π i₀) n)
    · exact measurableSet_lt (hmeas T (π j) n) (hmeas T (π i₀) n)

theorem measurable_chooseOptimismArm [NeZero K]
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ} (hmeas : IsMeasurableUCB ucb) (T : ℕ) :
    Measurable fun p : (Fin K → ℝ) × (Fin K → ℕ) × TiePriority K ↦
      chooseOptimismArm ucb T p.1 p.2.1 p.2.2.toPerm := by
  refine measurable_to_countable' fun a : Fin K ↦ ?_
  have hEq : (fun p : (Fin K → ℝ) × (Fin K → ℕ) × TiePriority K ↦
      chooseOptimismArm ucb T p.1 p.2.1 p.2.2.toPerm) ⁻¹' {a} =
      ⋃ (n : Fin K → ℕ) (π : TiePriority K),
        {p | p.2.1 = n ∧ p.2.2 = π ∧ chooseOptimismArm ucb T p.1 n π.toPerm = a} := by
    ext ⟨m, n, π⟩; simp
  rw [hEq]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun π ↦ ?_
  have h1 : MeasurableSet {p : (Fin K → ℝ) × (Fin K → ℕ) × TiePriority K | p.2.1 = n} :=
    (measurableSet_singleton n).preimage (measurable_fst.comp measurable_snd)
  have h2 : MeasurableSet {p : (Fin K → ℝ) × (Fin K → ℕ) × TiePriority K | p.2.2 = π} :=
    (measurableSet_singleton π).preimage (measurable_snd.comp measurable_snd)
  have h3 : MeasurableSet {p : (Fin K → ℝ) × (Fin K → ℕ) × TiePriority K |
      chooseOptimismArm ucb T p.1 n π.toPerm = a} :=
    (measurableSet_singleton a).preimage
      ((measurable_chooseOptimismArm_curried hmeas T n π.toPerm).comp measurable_fst)
  have h123 : {p : (Fin K → ℝ) × (Fin K → ℕ) × TiePriority K |
      p.2.1 = n ∧ p.2.2 = π ∧ chooseOptimismArm ucb T p.1 n π.toPerm = a} =
      ({p | p.2.1 = n} ∩ {p | p.2.2 = π}) ∩
        {p | chooseOptimismArm ucb T p.1 n π.toPerm = a} := by
    ext ⟨m, n', π'⟩; simp [and_assoc]
  rw [h123]
  exact (h1.inter h2).inter h3

private theorem measurable_chooseOptimismArm_comp [NeZero K] {α : Type*} [MeasurableSpace α]
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ} (hmeas : IsMeasurableUCB ucb) (T : ℕ)
    {em : α → Fin K → ℝ} {pc : α → Fin K → ℕ} {ti : α → TiePriority K}
    (hem : ∀ a, Measurable fun x ↦ em x a) (hpc : ∀ a, Measurable fun x ↦ pc x a)
    (hti : Measurable ti) :
    Measurable fun x ↦ chooseOptimismArm ucb T (em x) (pc x) (ti x).toPerm :=
  (measurable_chooseOptimismArm hmeas T).comp
    ((Measurable.of_eval hem).prodMk ((Measurable.of_eval hpc).prodMk hti))

/-- `runOptimismAct` is adapted to `histFiltration`. -/
theorem measurable_runOptimismAct_histFiltration [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ} (hmeas : IsMeasurableUCB ucb) (T : ℕ)
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htape : ∀ b j, Measurable[mΩ] (tape b j)) (htie : ∀ s, Measurable[mΩ] (tie s)) (t : ℕ) :
    Measurable[histFiltration (mΩ := mΩ) tie (runOptimismAct ucb T tape tie)
      (obsReward tape (runOptimismAct ucb T tape tie)) t]
      (runOptimismAct ucb T tape tie t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hact_lt : ∀ s < t, Measurable[mΩ] (runOptimismAct ucb T tape tie s) := fun s hs ↦
      (ih s hs).mono (histFiltration_le _ _ _ s) le_rfl
    rw [show runOptimismAct ucb T tape tie t = fun ω ↦ chooseOptimismArm ucb T
        (fun a ↦ empMean tape (runOptimismAct ucb T tape tie) a t ω)
        (fun a ↦ pullCount (runOptimismAct ucb T tape tie) a t ω)
        (tie t ω).toPerm from funext (runOptimismAct_apply ucb T tape tie t)]
    exact @measurable_chooseOptimismArm_comp K _ Ω
      (histFiltration (mΩ := mΩ) tie (runOptimismAct ucb T tape tie)
        (obsReward tape (runOptimismAct ucb T tape tie)) t) ucb hmeas T _ _ _
      (fun a ↦ measurable_empMean_histFiltration tie htape t hact_lt a)
      (fun a ↦ measurable_pullCount_histFiltration tie _ t hact_lt a)
      (measurable_tie_histFiltration htie _ _ le_rfl)

theorem measurable_runOptimismAct [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ} (hmeas : IsMeasurableUCB ucb) (T : ℕ)
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htape : ∀ b j, Measurable[mΩ] (tape b j)) (htie : ∀ s, Measurable[mΩ] (tie s)) (t : ℕ) :
    Measurable[mΩ] (runOptimismAct ucb T tape tie t) :=
  (measurable_runOptimismAct_histFiltration hmeas T htape htie t).mono
    (histFiltration_le _ _ _ t) le_rfl

end OptimismExecution

section SymmetryAndAssumptions

variable {K : ℕ}

/-- Arm-relabeling symmetry of a UCB rule. -/
def IsSymmetricUCB (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) : Prop :=
  ∀ T (σ : Equiv.Perm (Fin K)) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ),
    ucb T (σ a) (m ∘ σ.symm) (n ∘ σ.symm) = ucb T a m n

theorem isSymmetricUCB_iff (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) :
    IsSymmetricUCB ucb ↔
      ∀ T (σ : Equiv.Perm (Fin K)) (a : Fin K) (m : Fin K → ℝ) (n : Fin K → ℕ),
        ucb T (σ a) (m ∘ σ.symm) (n ∘ σ.symm) = ucb T a m n := by rfl

/-- Horizon independence of an anytime UCB rule (`ucb T` does not depend on `T`). -/
def IsHorizonIndepUCB (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) : Prop :=
  ∀ T T' a m n, ucb T a m n = ucb T' a m n

theorem isHorizonIndepUCB_iff (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) :
    IsHorizonIndepUCB ucb ↔ ∀ T T' a m n, ucb T a m n = ucb T' a m n := by rfl

/-- Assumption `(A2)` (`assump:H-G`, `main.tex:561`): if arm `a` is not pulled in a step within the
horizon `T`, its UCB index does not increase. -/
def IsNonPulledAntitone (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) : Prop :=
  ∀ T (a b : Fin K) (m m' : Fin K → ℝ) (n : Fin K → ℕ),
    b ≠ a → (∀ c, 0 < n c) → ∑ c, n c < T → m' a = m a →
    ucb T a m' (Function.update n b (n b + 1)) ≤ ucb T a m n

theorem isNonPulledAntitone_iff (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) :
    IsNonPulledAntitone ucb ↔
      ∀ T (a b : Fin K) (m m' : Fin K → ℝ) (n : Fin K → ℕ),
        b ≠ a → (∀ c, 0 < n c) → ∑ c, n c < T → m' a = m a →
        ucb T a m' (Function.update n b (n b + 1)) ≤ ucb T a m n := by rfl

/-- Assumption `(A3)` (`assump:ucb-bound`, `main.tex:563-581`): on the event `ℰ_T`, for every
round `t ∈ [T / (2 * K), T]` and arm `a`, `U_a(t)` is sandwiched between constant-bonus UCBs with
constants `β₁, β₂`. -/
def HasTailSandwich (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ)
    (β₁ β₂ : ℝ) (T₀ : ℕ) : Prop :=
  ∀ T ≥ T₀, ∀ (a : Fin K) (m : Fin K → ℝ) (n n₀ : Fin K → ℕ),
    (∀ b : Fin K, (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (n₀ b : ℝ) ∧
      (n₀ b : ℝ) ≤ 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)) →
    (∀ b : Fin K, n₀ b ≤ n b) →
    T / (2 * K) ≤ ∑ b : Fin K, n b → ∑ b : Fin K, n b ≤ T →
    m a + β₁ / √(n a : ℝ) ≤ ucb T a m n ∧ ucb T a m n ≤ m a + β₂ / √(n a : ℝ)

theorem hasTailSandwich_iff (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ)
    (β₁ β₂ : ℝ) (T₀ : ℕ) :
    HasTailSandwich ucb β₁ β₂ T₀ ↔
      ∀ T ≥ T₀, ∀ (a : Fin K) (m : Fin K → ℝ) (n n₀ : Fin K → ℕ),
        (∀ b : Fin K, (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (n₀ b : ℝ) ∧
          (n₀ b : ℝ) ≤ 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)) →
        (∀ b : Fin K, n₀ b ≤ n b) →
        T / (2 * K) ≤ ∑ b : Fin K, n b → ∑ b : Fin K, n b ≤ T →
        m a + β₁ / √(n a : ℝ) ≤ ucb T a m n ∧ ucb T a m n ≤ m a + β₂ / √(n a : ℝ) := by rfl

/-- Pseudo upper confidence bound `V_{a,γ}(t) = μ̂_{a,t} + γ / √t` (`main.tex:938`). -/
noncomputable def pseudoUCB {Ω : Type*} (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (a : Fin K) (γ : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  empMean tape act a t ω + γ / √(t : ℝ)

theorem pseudoUCB_def {Ω : Type*} (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (a : Fin K) (γ : ℝ) (t : ℕ) (ω : Ω) :
    pseudoUCB tape act a γ t ω = empMean tape act a t ω + γ / √(t : ℝ) := by rfl

theorem runOptimismAct_congr_horizon [NeZero K] {Ω : Type*}
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ} (hhi : IsHorizonIndepUCB ucb)
    (T T' : ℕ) (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K) :
    runOptimismAct ucb T tape tie = runOptimismAct ucb T' tape tie := by
  have hchoose : ∀ m n π, chooseOptimismArm ucb T m n π = chooseOptimismArm ucb T' m n π := by
    intro m n π
    have hfun : ucb T = ucb T' := by ext a m' n'; exact hhi T T' a m' n'
    simp [chooseOptimismArm, hfun]
  have hstate : ∀ t ω, runOptimismState ucb T tape tie t ω =
      runOptimismState ucb T' tape tie t ω := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ω
      simp only [runOptimismState, ih ω, hchoose]
  ext t ω
  simp only [runOptimismAct, hstate t ω, hchoose]

/-- **Deterministic lock-in lemma (`eqn-ezero-cont`, `main.tex:891-894` and two-envelope Anytime
variant `eqn-Event-AV`, `main.tex:1846-1868`)**: if `ucb ≤ ucbUpper` for `t ∈ [t₀, T]` where
`ucbUpper` satisfies `(A2)`, `ucbUpper T a < λ` at `t₀` for all `a ≠ 0`, and `ucb T 0 > λ` on
`[t₀, T)`, then arm `0` is pulled at every step in `[t₀, T)`. -/
theorem lockIn_pullCount_of_upperEnvelope [NeZero K] {Ω : Type*}
    {ucb ucbUpper : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ}
    (hanti : IsNonPulledAntitone ucbUpper) {T t₀ : ℕ} (ht₀K : K ≤ t₀) (ht₀T : t₀ ≤ T)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K) {ω : Ω} {lam : ℝ}
    (henv : ∀ t, t₀ ≤ t → t < T → ∀ b : Fin K, b ≠ 0 →
      ucb T b (fun c ↦ empMean tape (runOptimismAct ucb T tape tie) c t ω)
        (fun c ↦ pullCount (runOptimismAct ucb T tape tie) c t ω) ≤
      ucbUpper T b (fun c ↦ empMean tape (runOptimismAct ucb T tape tie) c t ω)
        (fun c ↦ pullCount (runOptimismAct ucb T tape tie) c t ω))
    (hinit : ∀ b : Fin K, b ≠ 0 →
      ucbUpper T b (fun c ↦ empMean tape (runOptimismAct ucb T tape tie) c t₀ ω)
        (fun c ↦ pullCount (runOptimismAct ucb T tape tie) c t₀ ω) < lam)
    (harm0 : ∀ t, t₀ ≤ t → t < T →
      lam < ucb T 0 (fun c ↦ empMean tape (runOptimismAct ucb T tape tie) c t ω)
        (fun c ↦ pullCount (runOptimismAct ucb T tape tie) c t ω)) :
    pullCount (runOptimismAct ucb T tape tie) 0 T ω =
      pullCount (runOptimismAct ucb T tape tie) 0 t₀ ω + (T - t₀) ∧
    ∀ b : Fin K, b ≠ 0 →
      pullCount (runOptimismAct ucb T tape tie) b T ω =
        pullCount (runOptimismAct ucb T tape tie) b t₀ ω := by
  let act := runOptimismAct ucb T tape tie
  have hstep : ∀ d : ℕ, t₀ + d ≤ T →
      pullCount act 0 (t₀ + d) ω = pullCount act 0 t₀ ω + d ∧
      (∀ b : Fin K, b ≠ 0 → pullCount act b (t₀ + d) ω = pullCount act b t₀ ω) ∧
      (t₀ + d ≤ T → ∀ b : Fin K, b ≠ 0 →
        ucbUpper T b (fun c ↦ empMean tape act c (t₀ + d) ω)
          (fun c ↦ pullCount act c (t₀ + d) ω) < lam) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨by simp, fun _ _ ↦ by simp, fun _ b hb ↦ by simpa using hinit b hb⟩
    | succ d ih =>
      intro hd
      have hd_lt : t₀ + d < T := Nat.lt_of_succ_le hd
      obtain ⟨h0_d, hb_d, hup_d⟩ := ih hd_lt.le
      have hact_d : act (t₀ + d) ω = 0 := by
        refine runOptimismAct_eq_of_strictMax ucb T tape tie (ht₀K.trans (Nat.le_add_right t₀ d))
          fun b hb ↦ ?_
        calc ucb T b (fun c ↦ empMean tape act c (t₀ + d) ω)
              (fun c ↦ pullCount act c (t₀ + d) ω)
            ≤ ucbUpper T b (fun c ↦ empMean tape act c (t₀ + d) ω)
              (fun c ↦ pullCount act c (t₀ + d) ω) :=
              henv (t₀ + d) (Nat.le_add_right t₀ d) hd_lt b hb
          _ < lam := hup_d hd_lt.le b hb
          _ < ucb T 0 (fun c ↦ empMean tape act c (t₀ + d) ω)
              (fun c ↦ pullCount act c (t₀ + d) ω) :=
              harm0 (t₀ + d) (Nat.le_add_right t₀ d) hd_lt
      have h0_succ : pullCount act 0 (t₀ + (d + 1)) ω = pullCount act 0 t₀ ω + (d + 1) := by
        simp only [← add_assoc, pullCount_succ, hact_d, ↓reduceIte, h0_d]
      have hb_succ : ∀ b : Fin K, b ≠ 0 →
          pullCount act b (t₀ + (d + 1)) ω = pullCount act b t₀ ω := by
        intro b hb
        simp only [← add_assoc, pullCount_succ, hact_d, hb.symm, ↓reduceIte, hb_d b hb]
      refine ⟨h0_succ, hb_succ, fun _ b hb ↦ ?_⟩
      have hn_upd : (fun c ↦ pullCount act c (t₀ + (d + 1)) ω) =
          Function.update (fun c ↦ pullCount act c (t₀ + d) ω) 0
            (pullCount act 0 (t₀ + d) ω + 1) := by
        ext c
        rw [← add_assoc, pullCount_succ]
        by_cases hc : c = 0
        · subst hc; simp [hact_d]
        · simp [Function.update_of_ne hc, hact_d, Ne.symm hc]
      have hm_eq : empMean tape act b (t₀ + (d + 1)) ω = empMean tape act b (t₀ + d) ω := by
        simp only [empMean_def, ← add_assoc, pullCount_succ, hact_d, hb.symm, ↓reduceIte]
      have hsum_lt : (∑ c : Fin K, pullCount act c (t₀ + d) ω) < T := by
        simpa [sum_pullCount] using hd_lt
      rw [hn_upd]
      exact (hanti T b 0 (fun c ↦ empMean tape act c (t₀ + d) ω)
        (fun c ↦ empMean tape act c (t₀ + (d + 1)) ω)
        (fun c ↦ pullCount act c (t₀ + d) ω) hb.symm
        (fun c ↦ pullCount_runOptimismAct_pos_of_le ucb T tape tie
          (ht₀K.trans (Nat.le_add_right t₀ d)) c ω)
        hsum_lt hm_eq).trans_lt (hup_d hd_lt.le b hb)
  obtain ⟨h0, hb, _⟩ := hstep (T - t₀) (by omega)
  rw [Nat.add_sub_of_le ht₀T] at h0 hb
  exact ⟨h0, hb⟩

theorem chooseOptimismArm_perm [NeZero K]
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ} (hsym : IsSymmetricUCB ucb)
    (T : ℕ) (σ : Equiv.Perm (Fin K)) (m : Fin K → ℝ) (n : Fin K → ℕ) (π : Equiv.Perm (Fin K)) :
    chooseOptimismArm ucb T (m ∘ σ.symm) (n ∘ σ.symm) (σ * π) =
      σ (chooseOptimismArm ucb T m n π) := by
  classical
  have hun_eq : (Finset.univ.filter fun i : Fin K ↦ (n ∘ σ.symm) ((σ * π) i) = 0) =
      (Finset.univ.filter fun i : Fin K ↦ n (π i) = 0) := by
    ext i; simp [Equiv.Perm.mul_apply]
  by_cases hun : (Finset.univ.filter fun i : Fin K ↦ n (π i) = 0).Nonempty
  · unfold chooseOptimismArm
    simp_rw [hun_eq]
    simp only [hun, ↓reduceDIte, Equiv.Perm.mul_apply]
  · have hsup : (Finset.univ.sup' Finset.univ_nonempty
        fun b : Fin K ↦ ucb T b (m ∘ σ.symm) (n ∘ σ.symm)) =
        (Finset.univ.sup' Finset.univ_nonempty fun b : Fin K ↦ ucb T b m n) := by
      refine le_antisymm
        (Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_)
        (Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_)
      · have hb : b = σ (σ.symm b) := (σ.apply_symm_apply b).symm
        rw [hb, hsym]
        exact Finset.le_sup' (fun c : Fin K ↦ ucb T c m n) (Finset.mem_univ _)
      · rw [← hsym T σ b m n]
        exact Finset.le_sup' (fun c : Fin K ↦ ucb T c (m ∘ σ.symm) (n ∘ σ.symm))
          (Finset.mem_univ (σ b))
    have hmax_eq : (Finset.univ.filter fun i : Fin K ↦
        ucb T ((σ * π) i) (m ∘ σ.symm) (n ∘ σ.symm) =
          Finset.univ.sup' Finset.univ_nonempty
            fun b : Fin K ↦ ucb T b (m ∘ σ.symm) (n ∘ σ.symm)) =
        (Finset.univ.filter fun i : Fin K ↦
          ucb T (π i) m n =
            Finset.univ.sup' Finset.univ_nonempty fun b : Fin K ↦ ucb T b m n) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, hsup]
      rw [hsym T σ (π i) m n]
    unfold chooseOptimismArm
    simp_rw [hun_eq, hmax_eq]
    simp only [hun, ↓reduceDIte, Equiv.Perm.mul_apply]

theorem runOptimismState_perm [NeZero K] {Ω : Type*}
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ} (hsym : IsSymmetricUCB ucb)
    (T : ℕ) (σ : Equiv.Perm (Fin K))
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K) (t : ℕ) (ω : Ω) :
    runOptimismState ucb T (fun a j ω' ↦ tape (σ.symm a) j ω')
      (fun s ω' ↦ TiePriority.mulLeft σ (tie s ω')) t ω =
      ((runOptimismState ucb T tape tie t ω).1 ∘ σ.symm,
       (runOptimismState ucb T tape tie t ω).2 ∘ σ.symm) := by
  induction t with
  | zero =>
    ext a <;> simp [runOptimismState]
  | succ t ih =>
    let m₀ := (runOptimismState ucb T tape tie t ω).1
    let n₀ := (runOptimismState ucb T tape tie t ω).2
    let a₀ := chooseOptimismArm ucb T m₀ n₀ (tie t ω).toPerm
    have hst : runOptimismState ucb T (fun a j ω' ↦ tape (σ.symm a) j ω')
        (fun s ω' ↦ TiePriority.mulLeft σ (tie s ω')) (t + 1) ω =
        stepBanditState (m₀ ∘ σ.symm, n₀ ∘ σ.symm) (σ a₀) (tape a₀ (n₀ a₀) ω) := by
      dsimp only [runOptimismState]
      rw [ih]
      dsimp only [TiePriority.toPerm_mulLeft]
      rw [TiePriority.toPerm_mulLeft, chooseOptimismArm_perm hsym T σ m₀ n₀ (tie t ω).toPerm]
      simp [m₀, n₀, a₀]
    rw [hst]
    have hst2 : runOptimismState ucb T tape tie (t + 1) ω =
        stepBanditState (m₀, n₀) a₀ (tape a₀ (n₀ a₀) ω) := rfl
    rw [hst2]
    ext b
    · simp only [stepBanditState, Function.comp_apply]
      by_cases hb : b = σ a₀
      · subst hb; simp
      · have hb' : σ.symm b ≠ a₀ := fun h ↦ hb (by simpa using congrArg σ h)
        rw [Function.update_of_ne hb, Function.update_of_ne hb', Function.comp_apply]
    · simp only [stepBanditState, Function.comp_apply]
      by_cases hb : b = σ a₀
      · subst hb; simp
      · have hb' : σ.symm b ≠ a₀ := fun h ↦ hb (by simpa using congrArg σ h)
        rw [Function.update_of_ne hb, Function.update_of_ne hb', Function.comp_apply]

/-- Uniform probability measure on `TiePriority K`. -/
noncomputable def unifPermMeasure (K : ℕ) : Measure (TiePriority K) :=
  ((Fintype.card (TiePriority K) : ℝ≥0∞)⁻¹) • Measure.count

theorem unifPermMeasure_def (K : ℕ) :
    unifPermMeasure K = ((Fintype.card (TiePriority K) : ℝ≥0∞)⁻¹) • Measure.count := by rfl

@[simp]
theorem unifPermMeasure_singleton (K : ℕ) (p : TiePriority K) :
    unifPermMeasure K {p} = (Fintype.card (TiePriority K) : ℝ≥0∞)⁻¹ := by
  simp [unifPermMeasure_def]

instance instIsProbabilityMeasureUnifPerm (K : ℕ) :
    IsProbabilityMeasure (unifPermMeasure K) := by
  have hne : Nonempty (TiePriority K) := ⟨⟨id, Function.injective_id⟩⟩
  constructor
  simp only [unifPermMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

private def mulLeftTieEquiv (σ : Equiv.Perm (Fin K)) : TiePriority K ≃ TiePriority K where
  toFun := TiePriority.mulLeft σ
  invFun := TiePriority.mulLeft σ.symm
  left_inv p := by ext i; simp [TiePriority.mulLeft]
  right_inv p := by ext i; simp [TiePriority.mulLeft]

private theorem map_mul_left_unifPermMeasure (σ : Equiv.Perm (Fin K)) :
    (unifPermMeasure K).map (TiePriority.mulLeft σ) = unifPermMeasure K := by
  ext S hS
  rw [Measure.map_apply (measurable_of_finite _) hS]
  simp only [unifPermMeasure, smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.count_apply (DiscreteMeasurableSpace.forall_measurableSet _),
    Measure.count_apply hS]
  have hpre : TiePriority.mulLeft σ ⁻¹' S = mulLeftTieEquiv σ.symm '' S := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hp
      exact ⟨TiePriority.mulLeft σ p, hp, by ext i; simp [mulLeftTieEquiv, TiePriority.mulLeft]⟩
    · rintro ⟨q, hq, rfl⟩
      convert hq using 1
      ext i; simp [mulLeftTieEquiv, TiePriority.mulLeft]
  rw [hpre]
  exact congrArg ENat.toENNReal ((mulLeftTieEquiv σ.symm).injective.encard_image S)

theorem measurable_stepBanditState :
    Measurable fun q : ((Fin K → ℝ) × (Fin K → ℕ)) × Fin K × ℝ ↦
      stepBanditState q.1 q.2.1 q.2.2 := by
  classical
  have hEq : (fun q : ((Fin K → ℝ) × (Fin K → ℕ)) × Fin K × ℝ ↦
      stepBanditState q.1 q.2.1 q.2.2) =
      fun q ↦ ∑ a : Fin K, if q.2.1 = a then
        stepBanditState q.1 a q.2.2 else 0 := by
    ext q b
    · rw [Prod.fst_sum, Finset.sum_apply, Finset.sum_eq_single q.2.1]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single q.2.1]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hEq]
  refine Finset.measurable_fun_sum Finset.univ fun a _ ↦ ?_
  refine Measurable.ite ((measurableSet_singleton a).preimage (measurable_fst.comp measurable_snd))
    ?_ measurable_const
  dsimp only [stepBanditState]
  have hfst : Measurable fun (q : ((Fin K → ℝ) × (Fin K → ℕ)) × Fin K × ℝ) (b : Fin K) ↦
      Function.update q.1.1 a (((q.1.2 a : ℝ) * q.1.1 a + q.2.2) / ((q.1.2 a : ℝ) + 1)) b := by
    refine Measurable.of_eval fun b ↦ ?_
    by_cases hb : b = a
    · subst hb
      simp only [Function.update_self]
      have hn : Measurable fun q : ((Fin K → ℝ) × (Fin K → ℕ)) × Fin K × ℝ ↦ (q.1.2 b : ℝ) :=
        measurable_from_top.comp ((measurable_pi_apply b).comp (measurable_snd.comp measurable_fst))
      have hm : Measurable fun q : ((Fin K → ℝ) × (Fin K → ℕ)) × Fin K × ℝ ↦ q.1.1 b :=
        (measurable_pi_apply b).comp (measurable_fst.comp measurable_fst)
      have hx : Measurable fun q : ((Fin K → ℝ) × (Fin K → ℕ)) × Fin K × ℝ ↦ q.2.2 :=
        measurable_snd.comp measurable_snd
      exact ((hn.mul hm).add hx).div (hn.add measurable_const)
    · simp only [Function.update_of_ne hb]
      exact (measurable_pi_apply b).comp (measurable_fst.comp measurable_fst)
  have hsnd : Measurable fun (q : ((Fin K → ℝ) × (Fin K → ℕ)) × Fin K × ℝ) (b : Fin K) ↦
      (Function.update q.1.2 a (q.1.2 a + 1) : Fin K → ℕ) b := by
    refine Measurable.of_eval fun b ↦ ?_
    have hn : Measurable fun q : ((Fin K → ℝ) × (Fin K → ℕ)) × Fin K × ℝ ↦ q.1.2 b :=
      (measurable_pi_apply b).comp (measurable_snd.comp measurable_fst)
    by_cases hb : b = a
    · subst hb
      simp only [Function.update_self]
      exact hn.add measurable_const
    · simp only [Function.update_of_ne hb]
      exact hn
  exact hfst.prodMk hsnd

private noncomputable def evalOptimismState [NeZero K]
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T t : ℕ) :
    ((Fin K × Fin t → ℝ) × (Fin t → TiePriority K)) → ℕ → (Fin K → ℝ) × (Fin K → ℕ)
  | _, 0 => (0, 0)
  | w, s + 1 =>
    if hs : s < t then
      let st := evalOptimismState ucb T t w s
      let a := chooseOptimismArm ucb T st.1 st.2 (w.2 ⟨s, hs⟩).toPerm
      let x := if hk : st.2 a < t then w.1 (a, ⟨st.2 a, hk⟩) else 0
      stepBanditState st a x
    else
      (0, 0)

private theorem evalOptimismState_eq [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T t : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K) (ω : Ω) :
    ∀ s ≤ t, evalOptimismState ucb T t
      ((fun p : Fin K × Fin t ↦ tape p.1 p.2.1 ω), (fun r : Fin t ↦ tie r.1 ω)) s =
      runOptimismState ucb T tape tie s ω := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hst
    have hs_lt : s < t := Nat.lt_of_succ_le hst
    let st := runOptimismState ucb T tape tie s ω
    let a := chooseOptimismArm ucb T st.1 st.2 (tie s ω).toPerm
    have hpc_le : st.2 a ≤ s := by
      simpa [st, runOptimismState_snd] using pullCount_le (runOptimismAct ucb T tape tie) a s ω
    have hk : st.2 a < t := lt_of_le_of_lt hpc_le hs_lt
    dsimp only [evalOptimismState, runOptimismState]
    rw [dite_eq_left_iff.mpr fun h ↦ absurd hs_lt h]
    rw [ih hs_lt.le]
    change stepBanditState st a (if _ : st.2 a < t then tape a (st.2 a) ω else 0) =
      stepBanditState st a (tape a (st.2 a) ω)
    rw [dite_eq_left_iff.mpr fun h ↦ absurd hk h]

private theorem measurable_evalOptimismState [NeZero K]
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ} (hmeas : IsMeasurableUCB ucb)
    (T t s : ℕ) :
    Measurable fun w : (Fin K × Fin t → ℝ) × (Fin t → TiePriority K) ↦
      evalOptimismState ucb T t w s := by
  induction s with
  | zero => exact measurable_const
  | succ s ih =>
    by_cases hs : s < t
    · have hst := ih
      have htie : Measurable fun w : (Fin K × Fin t → ℝ) × (Fin t → TiePriority K) ↦
          w.2 ⟨s, hs⟩ :=
        (measurable_pi_apply (⟨s, hs⟩ : Fin t)).comp measurable_snd
      have ha : Measurable fun w : (Fin K × Fin t → ℝ) × (Fin t → TiePriority K) ↦
          chooseOptimismArm ucb T (evalOptimismState ucb T t w s).1
            (evalOptimismState ucb T t w s).2 (w.2 ⟨s, hs⟩).toPerm :=
        (measurable_chooseOptimismArm hmeas T).comp
          ((measurable_fst.comp hst).prodMk ((measurable_snd.comp hst).prodMk htie))
      have hx : Measurable fun w : (Fin K × Fin t → ℝ) × (Fin t → TiePriority K) ↦
          let st := evalOptimismState ucb T t w s
          let a := chooseOptimismArm ucb T st.1 st.2 (w.2 ⟨s, hs⟩).toPerm
          if hk : st.2 a < t then w.1 (a, ⟨st.2 a, hk⟩) else (0 : ℝ) := by
        classical
        have hEq_x : (fun w : (Fin K × Fin t → ℝ) × (Fin t → TiePriority K) ↦
            let st := evalOptimismState ucb T t w s
            let a := chooseOptimismArm ucb T st.1 st.2 (w.2 ⟨s, hs⟩).toPerm
            if hk : st.2 a < t then w.1 (a, ⟨st.2 a, hk⟩) else (0 : ℝ)) =
            fun w ↦ ∑ b : Fin K, ∑ j : Fin t,
              if chooseOptimismArm ucb T (evalOptimismState ucb T t w s).1
                  (evalOptimismState ucb T t w s).2 (w.2 ⟨s, hs⟩).toPerm = b ∧
                (evalOptimismState ucb T t w s).2 b = j.1 then w.1 (b, j) else 0 := by
          ext w
          dsimp only
          let st := evalOptimismState ucb T t w s
          let a := chooseOptimismArm ucb T st.1 st.2 (w.2 ⟨s, hs⟩).toPerm
          rw [Finset.sum_eq_single a
            (fun b _ hb ↦ Finset.sum_eq_zero fun j _ ↦ by simp [a, st, hb.symm])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          change (if hk : st.2 a < t then w.1 (a, ⟨st.2 a, hk⟩) else 0) =
            ∑ j : Fin t, if a = a ∧ st.2 a = j.1 then w.1 (a, j) else 0
          by_cases hk : st.2 a < t
          · rw [Finset.sum_eq_single ⟨st.2 a, hk⟩]
            · simp [hk]
            · intro j _ hj
              have hj' : st.2 a ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
              simp [hj']
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hk, ↓reduceDIte]
            symm
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hj' : st.2 a ≠ j.1 := ne_of_gt (lt_of_lt_of_le j.2 (not_lt.mp hk))
            simp [hj']
        rw [hEq_x]
        refine Finset.measurable_fun_sum Finset.univ fun b _ ↦
          Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
        refine Measurable.ite ?_ ((measurable_pi_apply (b, j)).comp measurable_fst) measurable_const
        exact ((measurableSet_singleton b).preimage ha).inter
          ((measurableSet_singleton j.1).preimage
            ((measurable_pi_apply b).comp (measurable_snd.comp hst)))
      have hcomb := measurable_stepBanditState.comp (hst.prodMk (ha.prodMk hx))
      have hEq_step : (fun w : (Fin K × Fin t → ℝ) × (Fin t → TiePriority K) ↦
          evalOptimismState ucb T t w (s + 1)) =
          (fun q : ((Fin K → ℝ) × (Fin K → ℕ)) × Fin K × ℝ ↦ stepBanditState q.1 q.2.1 q.2.2) ∘
          (fun w ↦ (evalOptimismState ucb T t w s,
            chooseOptimismArm ucb T (evalOptimismState ucb T t w s).1
              (evalOptimismState ucb T t w s).2 (w.2 ⟨s, hs⟩).toPerm,
            let st := evalOptimismState ucb T t w s
            let a := chooseOptimismArm ucb T st.1 st.2 (w.2 ⟨s, hs⟩).toPerm
            if hk : st.2 a < t then w.1 (a, ⟨st.2 a, hk⟩) else (0 : ℝ))) := by
        ext w <;> simp [evalOptimismState, hs]
      rw [hEq_step]
      exact hcomb
    · have heq : (fun w : (Fin K × Fin t → ℝ) × (Fin t → TiePriority K) ↦
          evalOptimismState ucb T t w (s + 1)) = fun _ ↦ (0, 0) := by
        ext w <;> simp [evalOptimismState, hs]
      rw [heq]; exact measurable_const

/-- Under i.i.d. arm reward tapes and independent i.i.d. uniform tie-breaking priorities, every
symmetric UCB rule produces identically distributed pull counts across all arms. -/
theorem identDistrib_pullCount_runOptimismAct [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ}
    (hmeas : IsMeasurableUCB ucb) (hsym : IsSymmetricUCB ucb)
    {ν : Measure ℝ}
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable[mΩ] (tie s))
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (T t : ℕ) (a : Fin K) :
    IdentDistrib (pullCount (runOptimismAct ucb T tape tie) a t)
      (pullCount (runOptimismAct ucb T tape tie) 0 t) P P := by
  classical
  let σ : Equiv.Perm (Fin K) := Equiv.swap 0 a
  let X₁ : Ω → (Fin K × Fin t → ℝ) := fun ω p ↦ tape p.1 p.2.1 ω
  let Y₁ : Ω → (Fin t → TiePriority K) := fun ω s ↦ tie s.1 ω
  let X₂ : Ω → (Fin K × Fin t → ℝ) := fun ω p ↦ tape (σ.symm p.1) p.2.1 ω
  let Y₂ : Ω → (Fin t → TiePriority K) := fun ω s ↦ TiePriority.mulLeft σ (tie s.1 ω)
  let emb₁ : Fin K × Fin t → Fin K × ℕ := fun p ↦ (p.1, p.2.1)
  let emb₂ : Fin K × Fin t → Fin K × ℕ := fun p ↦ (σ.symm p.1, p.2.1)
  have hemb₁ : Function.Injective emb₁ := by
    rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ h
    simp only [emb₁, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Fin.ext h.2)
  have hemb₂ : Function.Injective emb₂ := by
    rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ h
    simp only [emb₂, Prod.mk.injEq] at h
    exact Prod.ext (σ.symm.injective h.1) (Fin.ext h.2)
  have hX₁_ind : iIndepFun (fun p : Fin K × Fin t ↦ tape p.1 p.2.1) P :=
    iIndepFun.precomp hemb₁ htape_indep
  have hX₂_ind : iIndepFun (fun p : Fin K × Fin t ↦ tape (σ.symm p.1) p.2.1) P :=
    iIndepFun.precomp hemb₂ htape_indep
  have hY₁_ind : iIndepFun (fun s : Fin t ↦ tie s.1) P :=
    iIndepFun.precomp (fun _ _ h ↦ Fin.ext h) htie_indep
  have hY₂_ind : iIndepFun (fun s : Fin t ↦ fun ω ↦ TiePriority.mulLeft σ (tie s.1 ω)) P :=
    hY₁_ind.comp (fun _ ↦ TiePriority.mulLeft σ) (fun _ ↦ measurable_of_finite _)
  have hX₁_law : HasLaw X₁ (Measure.pi fun _ : Fin K × Fin t ↦ ν) P :=
    iIndepFun.hasLaw_pi (fun p ↦ htape_law p.1 p.2.1) hX₁_ind
  have hX₂_law : HasLaw X₂ (Measure.pi fun _ : Fin K × Fin t ↦ ν) P :=
    iIndepFun.hasLaw_pi (fun p ↦ htape_law (σ.symm p.1) p.2.1) hX₂_ind
  have hY₁_law : HasLaw Y₁ (Measure.pi fun _ : Fin t ↦ unifPermMeasure K) P :=
    iIndepFun.hasLaw_pi (fun s ↦ htie_law s.1) hY₁_ind
  have hY₂_coord : ∀ s : Fin t,
      HasLaw (fun ω ↦ TiePriority.mulLeft σ (tie s.1 ω)) (unifPermMeasure K) P := by
    intro s
    have hmeas_mul : Measurable (TiePriority.mulLeft σ) := measurable_of_finite _
    refine { aemeasurable := (hmeas_mul.comp (htie s.1)).aemeasurable, map_eq := ?_ }
    change P.map (TiePriority.mulLeft σ ∘ tie s.1) = unifPermMeasure K
    rw [← Measure.map_map hmeas_mul (htie s.1), (htie_law s.1).map_eq,
      map_mul_left_unifPermMeasure σ]
  have hY₂_law : HasLaw Y₂ (Measure.pi fun _ : Fin t ↦ unifPermMeasure K) P :=
    iIndepFun.hasLaw_pi hY₂_coord hY₂_ind
  have hind_XY : ∀ (X : Ω → (Fin K × Fin t → ℝ)) (Y : Ω → (Fin t → TiePriority K)),
      MeasurableSpace.comap X inferInstance ≤
        (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) →
      MeasurableSpace.comap Y inferInstance ≤
        (⨆ s : ℕ, MeasurableSpace.comap (tie s) inferInstance) →
      IndepFun X Y P := by
    intro X Y hXle hYle
    exact indep_of_indep_of_le hjoint_indep.symm hXle hYle
  have hcomap_pi_le : ∀ {ι α : Type} [MeasurableSpace α] (f : ι → Ω → α),
      MeasurableSpace.comap (fun ω i ↦ f i ω) inferInstance ≤
        ⨆ i : ι, MeasurableSpace.comap (f i) inferInstance := by
    intro ι α _ f
    rw [MeasurableSpace.pi_eq_generateFrom_projections, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨i, S, hS, rfl⟩, rfl⟩
    exact le_iSup (fun j ↦ MeasurableSpace.comap (f j) inferInstance) i _ ⟨S, hS, rfl⟩
  have hind₁ : IndepFun X₁ Y₁ P := by
    refine hind_XY X₁ Y₁ (le_trans (hcomap_pi_le _) ?_) (le_trans (hcomap_pi_le _) ?_)
    · exact iSup_le fun p ↦ le_iSup (fun q : Fin K × ℕ ↦
        MeasurableSpace.comap (tape q.1 q.2) inferInstance) (p.1, p.2.1)
    · exact iSup_le fun s ↦ le_iSup (fun r : ℕ ↦
        MeasurableSpace.comap (tie r) inferInstance) s.1
  have hind₂ : IndepFun X₂ Y₂ P := by
    refine hind_XY X₂ Y₂ (le_trans (hcomap_pi_le _) ?_) (le_trans (hcomap_pi_le _) ?_)
    · exact iSup_le fun p ↦ le_iSup (fun q : Fin K × ℕ ↦
        MeasurableSpace.comap (tape q.1 q.2) inferInstance) (σ.symm p.1, p.2.1)
    · refine iSup_le fun s ↦ le_trans ?_
        (le_iSup (fun r : ℕ ↦ MeasurableSpace.comap (tie r) inferInstance) s.1)
      change MeasurableSpace.comap (TiePriority.mulLeft σ ∘ tie s.1) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp (measurable_of_finite _))
  have hprod₁ := (indepFun_iff_hasLaw_prodMk_prod hX₁_law hY₁_law).mp hind₁
  have hprod₂ := (indepFun_iff_hasLaw_prodMk_prod hX₂_law hY₂_law).mp hind₂
  have hident_pair : IdentDistrib (fun ω ↦ (X₂ ω, Y₂ ω)) (fun ω ↦ (X₁ ω, Y₁ ω)) P P :=
    { aemeasurable_fst := hprod₂.aemeasurable
      aemeasurable_snd := hprod₁.aemeasurable
      map_eq := hprod₂.map_eq.trans hprod₁.map_eq.symm }
  let g : ((Fin K × Fin t → ℝ) × (Fin t → TiePriority K)) → ℕ :=
    fun w ↦ (evalOptimismState ucb T t w t).2 a
  have hg_meas : Measurable g :=
    (measurable_pi_apply a).comp (measurable_snd.comp (measurable_evalOptimismState hmeas T t t))
  have hcomp := hident_pair.comp hg_meas
  have hEq₁ : g ∘ (fun ω ↦ (X₁ ω, Y₁ ω)) = pullCount (runOptimismAct ucb T tape tie) a t := by
    ext ω
    simp only [Function.comp_apply, g, X₁, Y₁, evalOptimismState_eq ucb T t tape tie ω t le_rfl,
      runOptimismState_snd]
  have hEq₂ : g ∘ (fun ω ↦ (X₂ ω, Y₂ ω)) = pullCount (runOptimismAct ucb T tape tie) 0 t := by
    ext ω
    simp only [Function.comp_apply, g, X₂, Y₂,
      evalOptimismState_eq ucb T t (fun b j ω' ↦ tape (σ.symm b) j ω')
        (fun s ω' ↦ TiePriority.mulLeft σ (tie s ω')) ω t le_rfl,
      runOptimismState_perm hsym T σ tape tie t ω, runOptimismState_snd, σ]
    simp
  rw [hEq₂, hEq₁] at hcomp
  exact hcomp.symm

/-- **Symmetric scaling lemma for concrete optimism executions (`lemma-stab-seq`,
`main.tex:858-860, 1946-1986`)**: under i.i.d. arm rewards and uniform random tie-breaking, any
stable symmetric optimism rule satisfies `n_{a,T} / (T / K) →^P 1`. -/
theorem lemma_stab_seq_runOptimismAct [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ}
    (hmeas : IsMeasurableUCB ucb) (hsym : IsSymmetricUCB ucb)
    {ν : Measure ℝ}
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htie : ∀ s, Measurable[mΩ] (tie s))
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (hstab : IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct ucb T tape tie) a T ω)) :
    ∀ a : Fin K, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T ↦ P.real {ω | ε ≤
        |(pullCount (runOptimismAct ucb T tape tie) a T ω : ℝ) / ((T : ℝ) / (K : ℝ)) - 1|})
        atTop (𝓝 0) :=
  lemma_stab_seq_of_identDistrib
    (fun T ω ↦ sum_pullCount (runOptimismAct ucb T tape tie) T ω)
    (fun T a ↦ identDistrib_pullCount_runOptimismAct hmeas hsym htie htape_law htie_law
      htape_indep htie_indep hjoint_indep T T a)
    hstab

end SymmetryAndAssumptions

end Papers.arxiv_2511_18750
