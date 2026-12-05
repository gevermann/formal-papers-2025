module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Azize, Yulian Wu, Junya Honda,
   Francesco Orabona, Shinji Ito, Debabrota Basu, "Optimal Regret of Bernoulli Bandits under
   Global Differential Privacy", arXiv:2505.05613 (v1), https://arxiv.org/abs/2505.05613v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05613.UpperBoundCommon
public import Papers.arxiv_2505_05613.LowerBound

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Regret Upper Bounds and Optimality of DP-IMED and DP-KLUCB

Formalizes the finite-horizon parametric and asymptotic $O(\log T)$ regret upper bounds of
$\mathrm{DP\text{-}IMED}$ and $\mathrm{DP\text{-}KLUCB}$ under geometric batch schedules
$B_m = \lceil n_0 (\alpha^{m+1}-1)/(\alpha-1)\rceil - \lceil n_0 (\alpha^m-1)/(\alpha-1)\rceil$
($\alpha > 1$, $n_0 \ge 1$) for Bernoulli bandits with $\mu^\star(\nu) < 1$
(`arXiv:2505.05613v1`, Theorems 9, 25, and 26).

## Main declarations
- `Papers.arxiv_2505_05613.regret_upper_bound_dpIMED_parametric`,
  `Papers.arxiv_2505_05613.regret_upper_bound_dpIMED_limsup`,
  `Papers.arxiv_2505_05613.regret_upper_bound_dpIMED_o_log`,
  `Papers.arxiv_2505_05613.regret_upper_bound_dpIMED_classInfTransportDiv` (Theorem 25).
- `Papers.arxiv_2505_05613.regret_upper_bound_dpKLUCB_parametric`,
  `Papers.arxiv_2505_05613.regret_upper_bound_dpKLUCB_limsup`,
  `Papers.arxiv_2505_05613.regret_upper_bound_dpKLUCB_o_log`,
  `Papers.arxiv_2505_05613.regret_upper_bound_dpKLUCB_classInfTransportDiv` (Theorem 26).
- `Papers.arxiv_2505_05613.regret_upper_bound_dpIMED_and_dpKLUCB` (Theorem 9).
- `Papers.arxiv_2505_05613.isConsistentPolicySeq_dpIMEDPolicy`,
  `Papers.arxiv_2505_05613.isConsistentPolicySeq_dpKLUCBPolicy`.
- `Papers.arxiv_2505_05613.exists_optimal_dpBanditPolicies_witness`.

## Source correspondence
- `sections/upper_bound.tex`, lines 203–210:
  `regret_upper_bound_dpIMED_and_dpKLUCB`.
- `appendix/ub_proof.tex`, lines 220–641:
  `regret_upper_bound_dpIMED_parametric`, `regret_upper_bound_dpIMED_limsup`,
  `regret_upper_bound_dpIMED_o_log`, `regret_upper_bound_dpIMED_classInfTransportDiv`.
- `appendix/ub_proof.tex`, lines 643–803:
  `regret_upper_bound_dpKLUCB_parametric`, `regret_upper_bound_dpKLUCB_limsup`,
  `regret_upper_bound_dpKLUCB_o_log`, `regret_upper_bound_dpKLUCB_classInfTransportDiv`.

## Formalization Notes
Unlike Theorem 5 (`sections/lower_bound.tex`, lines 4–17), Theorems 9, 25, and 26 explicitly
assume `optimalMean ν < 1`. Four intermediate proof discrepancies in `appendix/ub_proof.tex`
(`arXiv:2505.05613v1`, lines 252–302, 376–400, 505–506, 603, and 770) are repaired in this
formalization; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2505_05613

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### 1. Unified Deterministic Batched Pull-Count Decomposition -/

section DeterministicDecomposition

private noncomputable def preConvergenceStackSum {K : ℕ} (B : ℕ → ℕ) (ε μStar δ : ℝ)
    (j : Fin K) (T : ℕ) (st : Fin K → Fin T → Bool) (ξ : Fin K × Fin T → ℝ) : ℝ :=
  ∑ m ∈ (Finset.range T).filter (fun m ↦ cumBatch B m ≤ T),
    if stackEpochMean B st ξ j m < μStar - δ then
      (cumBatch B m : ℝ) *
        Real.exp ((cumBatch B m : ℝ) *
          privateTransportDiv ε (unitClip (stackEpochMean B st ξ j m)) (μStar - δ))
    else 0

private lemma preConvergenceStackSum_nonneg {K : ℕ} (B : ℕ → ℕ) (ε μStar δ : ℝ)
    (j : Fin K) (T : ℕ) (st : Fin K → Fin T → Bool) (ξ : Fin K × Fin T → ℝ) :
    0 ≤ preConvergenceStackSum B ε μStar δ j T st ξ := by
  dsimp only [preConvergenceStackSum]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  · exact le_rfl

private lemma preConvergenceStackSum_proj_le {K : ℕ} {B : ℕ → ℕ} (hB : ∀ k, 0 < B k)
    (ε μStar δ : ℝ) (j : Fin K) (T : ℕ) (ω : BanditStreamSpace K) :
    preConvergenceStackSum B ε μStar δ j T (projStack T ω) (projNoise T ω) ≤
      preConvergenceStreamSum B ε μStar δ j T ω := by
  dsimp only [preConvergenceStackSum]
  rw [preConvergenceStreamSum_def]
  refine (Finset.sum_le_sum fun m hm ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ ↦ by
      rw [preConvergenceStreamTerm_def]
      split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
      · exact le_rfl)
  have hm_le : cumBatch B m ≤ T := (Finset.mem_filter.mp hm).2
  rw [preConvergenceStreamTerm_def, stackEpochMean_projStack_eq_streamEpochMean hB ω j hm_le]

private def postConvergenceStackEvent {K : ℕ} (B : ℕ → ℕ) (ε μStar δ : ℝ) (i : Fin K)
    (T m : ℕ) (st : Fin K → Fin T → Bool) (ξ : Fin K × Fin T → ℝ) : Prop :=
  cumBatch B m ≤ T ∧
    (μStar - δ ≤ unitClip (stackEpochMean B st ξ i m) ∨
      (cumBatch B m : ℝ) *
        privateTransportDiv ε (unitClip (stackEpochMean B st ξ i m)) (μStar - δ) ≤
        Real.log (T : ℝ))

private noncomputable instance instDecidablePostConvergenceStackEvent {K : ℕ} (B : ℕ → ℕ)
    (ε μStar δ : ℝ) (i : Fin K) (T : ℕ) (st : Fin K → Fin T → Bool)
    (ξ : Fin K × Fin T → ℝ) :
    DecidablePred (fun m ↦ postConvergenceStackEvent B ε μStar δ i T m st ξ) :=
  Classical.decPred _

private lemma pullCount_le_of_branch_dichotomy {K T n₀ : ℕ} [NeZero K] (hn₀ : 0 < n₀)
    {α ε μStar δ : ℝ} (hα : 1 < α) (i j : Fin K) (st : Fin K → Fin T → Bool)
    (ξ : Fin K × Fin T → ℝ) {a : Fin T → Fin K}
    (ha : FollowsBatchSchedule (geomBatchSize n₀ α) a)
    (E : Fin T → Prop)
    (hBranchA : ∀ t : Fin T, isSelectionRound (geomBatchSize n₀ α) a t → a t = i → E t →
      (cumBatch (geomBatchSize n₀ α)
        ((batchStateBefore (geomBatchSize n₀ α) a t.1).epoch i) : ℝ) ≤
        preConvergenceStackSum (geomBatchSize n₀ α) ε μStar δ j T st ξ)
    (hBranchB : ∀ t : Fin T, isSelectionRound (geomBatchSize n₀ α) a t → a t = i → ¬ E t →
      postConvergenceStackEvent (geomBatchSize n₀ α) ε μStar δ i T
        ((batchStateBefore (geomBatchSize n₀ α) a t.1).epoch i) st ξ) :
    (pullCount i a : ℝ) ≤
      (geomBatchSize n₀ α 0 : ℝ) +
        (α * preConvergenceStackSum (geomBatchSize n₀ α) ε μStar δ j T st ξ + 1) +
        ∑ m ∈ (Finset.range T).filter
            (fun m ↦ postConvergenceStackEvent (geomBatchSize n₀ α) ε μStar δ i T m st ξ),
          (geomBatchSize n₀ α (m + 1) : ℝ) := by
  classical
  let B := geomBatchSize n₀ α
  have hB : ∀ m : ℕ, 0 < B m := geomBatchSize_pos hn₀ hα
  have hsplit : (pullCount i a : ℝ) ≤
      (B 0 : ℝ) +
        (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i ∧ E t),
          (B ((batchStateBefore B a t.1).epoch i + 1) : ℝ)) +
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i ∧ ¬ E t),
          (B ((batchStateBefore B a t.1).epoch i + 1) : ℝ) := by
    have hnat := ha.pullCount_le_add_split_isSelectionRound hB i E
    have hcast : ((pullCount i a : ℕ) : ℝ) ≤
        ((B 0 +
          (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i ∧ E t),
            B ((batchStateBefore B a t.1).epoch i + 1)) +
          ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i ∧ ¬ E t),
            B ((batchStateBefore B a t.1).epoch i + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa only [Nat.cast_add, Nat.cast_sum] using hcast
  have hsumA :
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i ∧ E t),
        (B ((batchStateBefore B a t.1).epoch i + 1) : ℝ)) ≤
        α * preConvergenceStackSum B ε μStar δ j T st ξ + 1 := by
    let QA : ℕ → Prop := fun m ↦
      (cumBatch B m : ℝ) ≤ preConvergenceStackSum B ε μStar δ j T st ξ
    classical
    have h1 := ha.sum_isSelectionRound_le_sum_range_filter hB i (E := E) (Q := QA)
      (fun t ht hai hEt ↦ hBranchA t ht hai hEt)
    have h1_real :
        (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i ∧ E t),
          (B ((batchStateBefore B a t.1).epoch i + 1) : ℝ)) ≤
          ∑ m ∈ (Finset.range T).filter QA, (B (m + 1) : ℝ) := by
      have hc : ((∑ t ∈ Finset.univ.filter
            (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i ∧ E t),
            B ((batchStateBefore B a t.1).epoch i + 1) : ℕ) : ℝ) ≤
          ((∑ m ∈ (Finset.range T).filter QA, B (m + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr h1
      simpa only [Nat.cast_sum] using hc
    exact h1_real.trans (exists_batch_epoch_sum_le n₀ hα
      (preConvergenceStackSum_nonneg B ε μStar δ j T st ξ) T QA (fun _ _ h ↦ h))
  have hsumB :
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i ∧ ¬ E t),
        (B ((batchStateBefore B a t.1).epoch i + 1) : ℝ)) ≤
        ∑ m ∈ (Finset.range T).filter
            (fun m ↦ postConvergenceStackEvent B ε μStar δ i T m st ξ),
          (B (m + 1) : ℝ) := by
    have h2 := ha.sum_isSelectionRound_le_sum_range_filter hB i (E := fun t ↦ ¬ E t)
      (Q := fun m ↦ postConvergenceStackEvent B ε μStar δ i T m st ξ)
      (fun t ht hai hEt ↦ hBranchB t ht hai hEt)
    have hc : ((∑ t ∈ Finset.univ.filter
          (fun t : Fin T ↦ isSelectionRound B a t ∧ a t = i ∧ ¬ E t),
          B ((batchStateBefore B a t.1).epoch i + 1) : ℕ) : ℝ) ≤
        ((∑ m ∈ (Finset.range T).filter
          (fun m ↦ postConvergenceStackEvent B ε μStar δ i T m st ξ),
          B (m + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr h2
    simpa only [Nat.cast_sum] using hc
  linarith

private lemma postConvergence_range_sum_le {K T n₀ : ℕ} (hn₀ : 0 < n₀) {α ε μStar δ : ℝ}
    (hα : 1 < α) (hε : 0 < ε) (hμStar : μStar ∈ Set.Ioo 0 1) (hδ_pos : 0 < δ)
    (hδ_lt : δ < μStar) {μ_i : ℝ} (hμ_le : μ_i ≤ μStar)
    (hδ_gap : 2 * (δ / (1 - μStar)) < privateTransportDiv ε μ_i μStar)
    (hδ_margin : δ + (δ / (1 - μStar)) / ε ≤ μStar - μ_i) (hT : 2 ≤ T)
    (i : Fin K) (st : Fin K → Fin T → Bool) (ξ : Fin K × Fin T → ℝ) :
    let B := geomBatchSize n₀ α
    let δ' := δ / (1 - μStar)
    let H := Real.log (T : ℝ) / (privateTransportDiv ε μ_i μStar - 2 * δ')
    let mStart := epochThreshold n₀ α H
    (∑ m ∈ (Finset.range T).filter
        (fun m ↦ postConvergenceStackEvent B ε μStar δ i T m st ξ),
      (B (m + 1) : ℝ)) ≤
      (α * H + 1) +
        ∑ m ∈ Finset.Ico mStart T,
          (B (m + 1) : ℝ) *
            if cumBatch B m ≤ T ∧
                μ_i + δ' / ε ≤ unitClip (stackEpochMean B st ξ i m)
              then (1 : ℝ) else 0 := by
  classical
  intro B δ' H mStart
  have h1μStar : 0 < 1 - μStar := sub_pos.mpr hμStar.2
  have hδ'_pos : 0 < δ' := div_pos hδ_pos h1μStar
  have hden_pos : 0 < privateTransportDiv ε μ_i μStar - 2 * δ' := sub_pos.mpr hδ_gap
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
  have hH_pos : 0 < H := div_pos hlog_pos hden_pos
  let F := (Finset.range T).filter (fun m ↦ postConvergenceStackEvent B ε μStar δ i T m st ξ)
  have hpart :
      (∑ m ∈ F, (B (m + 1) : ℝ)) =
        (∑ m ∈ F.filter (fun m ↦ m < mStart), (B (m + 1) : ℝ)) +
          ∑ m ∈ F.filter (fun m ↦ ¬ (m < mStart)), (B (m + 1) : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not F (fun m ↦ m < mStart) (fun m ↦ (B (m + 1) : ℝ))).symm
  rw [hpart]
  refine add_le_add ?_ ?_
  · have hsub : F.filter (fun m ↦ m < mStart) ⊆
        (Finset.range T).filter (fun m ↦ (cumBatch B m : ℝ) ≤ H) := by
      intro m hm
      have hmF := (Finset.mem_filter.mp hm).1
      have hmlt := (Finset.mem_filter.mp hm).2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmF).1, ?_⟩
      by_contra hnot
      have hge : H ≤ (geomCumPulls n₀ α m : ℝ) := by
        rw [← cumBatch_geomBatchSize n₀ hα m]; exact (not_le.mp hnot).le
      have hsInf : mStart ≤ m :=
        Nat.sInf_le (s := {k : ℕ | H ≤ (geomCumPulls n₀ α k : ℝ)}) hge
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans
      (exists_batch_epoch_sum_le n₀ hα hH_pos.le T _ fun _ _ h ↦ h)
  · have hsub : F.filter (fun m ↦ ¬ (m < mStart)) ⊆ Finset.Ico mStart T := by
      intro m hm
      have hmF := (Finset.mem_filter.mp hm).1
      have hmge : mStart ≤ m := Nat.not_lt.mp (Finset.mem_filter.mp hm).2
      exact Finset.mem_Ico.mpr ⟨hmge, Finset.mem_range.mp (Finset.mem_filter.mp hmF).1⟩
    have hsum1 :
        (∑ m ∈ F.filter (fun m ↦ ¬ (m < mStart)), (B (m + 1) : ℝ)) ≤
          ∑ m ∈ Finset.Ico mStart T,
            (B (m + 1) : ℝ) *
              if postConvergenceStackEvent B ε μStar δ i T m st ξ then (1 : ℝ) else 0 := by
      have hite_eq :
          (∑ m ∈ Finset.Ico mStart T,
            (B (m + 1) : ℝ) *
              if postConvergenceStackEvent B ε μStar δ i T m st ξ then (1 : ℝ) else 0) =
            ∑ m ∈ Finset.Ico mStart T,
              if postConvergenceStackEvent B ε μStar δ i T m st ξ then (B (m + 1) : ℝ) else 0 :=
        Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
      rw [hite_eq, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ Nat.cast_nonneg _
      intro m hm
      have hmF := (Finset.mem_filter.mp hm).1
      exact Finset.mem_filter.mpr ⟨hsub hm, (Finset.mem_filter.mp hmF).2⟩
    refine hsum1.trans (Finset.sum_le_sum fun m hm ↦ ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    split_ifs with hp hq
    · exact le_rfl
    · exfalso
      apply hq
      refine ⟨hp.1, ?_⟩
      let u := unitClip (stackEpochMean B st ξ i m)
      rcases hp.2 with hge | hkl
      · linarith
      · have hm_ge : mStart ≤ m := (Finset.mem_Ico.mp hm).1
        have hH_le : H ≤ (cumBatch B m : ℝ) := by
          have h1 : H ≤ (geomCumPulls n₀ α mStart : ℝ) := le_geomCumPulls_epochThreshold hn₀ hα H
          rw [← cumBatch_geomBatchSize n₀ hα mStart] at h1
          exact h1.trans (Nat.cast_le.mpr (monotone_cumBatch B hm_ge))
        have hdiv_nn : 0 ≤ privateTransportDiv ε u (μStar - δ) :=
          privateTransportDiv_nonneg ε u (μStar - δ)
        have hH_mul : H * privateTransportDiv ε u (μStar - δ) ≤ Real.log (T : ℝ) :=
          (mul_le_mul_of_nonneg_right hH_le hdiv_nn).trans hkl
        have hdiv_le : privateTransportDiv ε u (μStar - δ) ≤
            privateTransportDiv ε μ_i μStar - δ / (1 - μStar) - δ' := by
          have hmul := (div_mul_eq_mul_div _ _ _).symm.trans_le hH_mul
          have hle1 : privateTransportDiv ε u (μStar - δ) ≤
              privateTransportDiv ε μ_i μStar - 2 * δ' := by
            rw [div_le_iff₀ hden_pos] at hmul
            nlinarith
          change privateTransportDiv ε u (μStar - δ) ≤
            privateTransportDiv ε μ_i μStar - δ' - δ'
          linarith
        exact le_of_privateTransportDiv_sub_le hε (unitClip_mem_Icc _) hδ_pos.le hδ_lt.le
          hμStar.2 hμ_le hδ'_pos.le hdiv_le
    · exact zero_le_one
    · exact le_rfl

end DeterministicDecomposition

/-! ### 2. Branch Dichotomies for DP-IMED and DP-KLUCB -/

section AlgorithmDichotomies

private lemma dpIMEDDet_branch_dichotomy {K T : ℕ} [NeZero K] {ε μStar δ : ℝ} (hε : 0 < ε)
    {B : ℕ → ℕ} (hB : ∀ m, 0 < B m) (hμStar : μStar ∈ Set.Ioo 0 1) (_hδ_pos : 0 < δ)
    (_hδ_lt : δ < μStar) (j i : Fin K) (st : Fin K → Fin T → Bool) (ξ : Fin K × Fin T → ℝ) :
    let a := ((dpIMEDDet ε B T ξ).runStack st).1
    ∃ E : Fin T → Prop,
      (∀ t : Fin T, isSelectionRound B a t → a t = i → E t →
        (cumBatch B ((batchStateBefore B a t.1).epoch i) : ℝ) ≤
          preConvergenceStackSum B ε μStar δ j T st ξ) ∧
      (∀ t : Fin T, isSelectionRound B a t → a t = i → ¬ E t →
        postConvergenceStackEvent B ε μStar δ i T ((batchStateBefore B a t.1).epoch i) st ξ) := by
  intro a
  have ha : FollowsBatchSchedule B a := followsBatchSchedule_runStack_dpIMEDDet ε B ξ st
  have hδ_sub_le : μStar - δ ≤ 1 := by linarith [hμStar.2]
  let E : Fin T → Prop := fun t ↦
    let ep := (batchStateBefore B a t.1).epoch
    let μStack := fun k : Fin K ↦ stackEpochMean B st ξ k (ep k)
    unitClip (Finset.univ.sup' Finset.univ_nonempty μStack) < μStar - δ
  refine ⟨E, fun t ht hai hEt ↦ ?_, fun t ht hai hnot ↦ ?_⟩
  · dsimp only [E] at hEt
    set ep := (batchStateBefore B a t.1).epoch
    set μStack := fun k : Fin K ↦ stackEpochMean B st ξ k (ep k)
    set maxMean := Finset.univ.sup' Finset.univ_nonempty μStack
    have hj_le_max : μStack j ≤ maxMean := Finset.le_sup' μStack (Finset.mem_univ j)
    have hclip_j : unitClip (μStack j) ≤ unitClip maxMean := monotone_unitClip hj_le_max
    have hμj_lt : μStack j < μStar - δ :=
      lt_of_unitClip_lt hδ_sub_le (hclip_j.trans_lt hEt)
    have himed := imedArmScore_le_of_runStack_dpIMEDDet ε hB ξ st ht hai j
    change (cumBatch B (ep i) : ℝ) *
        privateTransportDiv ε (unitClip (μStack i)) (unitClip maxMean) +
        Real.log (cumBatch B (ep i) : ℝ) ≤
      (cumBatch B (ep j) : ℝ) *
        privateTransportDiv ε (unitClip (μStack j)) (unitClip maxMean) +
        Real.log (cumBatch B (ep j) : ℝ) at himed
    have hdiv_i_nn : 0 ≤ (cumBatch B (ep i) : ℝ) *
        privateTransportDiv ε (unitClip (μStack i)) (unitClip maxMean) :=
      mul_nonneg (Nat.cast_nonneg _) (privateTransportDiv_nonneg _ _ _)
    have hdiv_j_le :
        privateTransportDiv ε (unitClip (μStack j)) (unitClip maxMean) ≤
          privateTransportDiv ε (unitClip (μStack j)) (μStar - δ) :=
      privateTransportDiv_le_privateTransportDiv_second hε.le (unitClip_nonneg _)
        hclip_j hEt.le hδ_sub_le
    have hlog_le : Real.log (cumBatch B (ep i) : ℝ) ≤
        (cumBatch B (ep j) : ℝ) *
          privateTransportDiv ε (unitClip (μStack j)) (μStar - δ) +
          Real.log (cumBatch B (ep j) : ℝ) := by
      have hmul :=
        mul_le_mul_of_nonneg_left hdiv_j_le (Nat.cast_nonneg (α := ℝ) (cumBatch B (ep j)))
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (Nat.cast_pos.mpr (cumBatch_pos hB (ep i))), Real.exp_add,
      Real.exp_log (Nat.cast_pos.mpr (cumBatch_pos hB (ep j))), mul_comm] at hexp
    have hepj_mem : ep j ∈ (Finset.range T).filter (fun m ↦ cumBatch B m ≤ T) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ha.epoch_lt_horizon_of_isSelectionRound hB ht j),
         (ha.cumBatch_epoch_lt_horizon_of_isSelectionRound hB ht j).le⟩
    dsimp only [preConvergenceStackSum]
    refine (hexp.trans ?_).trans (Finset.single_le_sum (fun m _ ↦ ?_) hepj_mem)
    · split_ifs with hlt
      · exact le_rfl
      · exact absurd hμj_lt hlt
    · split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
      · exact le_rfl
  · dsimp only [E] at hnot
    have hge_max : μStar - δ ≤
        unitClip (Finset.univ.sup' Finset.univ_nonempty
          (fun k : Fin K ↦ stackEpochMean B st ξ k ((batchStateBefore B a t.1).epoch k))) :=
      not_lt.mp hnot
    set ep := (batchStateBefore B a t.1).epoch
    set μStack := fun k : Fin K ↦ stackEpochMean B st ξ k (ep k)
    set maxMean := Finset.univ.sup' Finset.univ_nonempty μStack
    refine ⟨(ha.cumBatch_epoch_lt_horizon_of_isSelectionRound hB ht i).le, ?_⟩
    rcases le_or_gt (μStar - δ) (unitClip (μStack i)) with hge_i | hlt_i
    · exact Or.inl hge_i
    · refine Or.inr ?_
      have hlog_T := imedArmScore_le_log_of_runStack_dpIMEDDet ε hB ξ st ht hai
      change (cumBatch B (ep i) : ℝ) *
          privateTransportDiv ε (unitClip (μStack i)) (unitClip maxMean) +
          Real.log (cumBatch B (ep i) : ℝ) ≤ Real.log (T : ℝ) at hlog_T
      have hlog_nn : 0 ≤ Real.log (cumBatch B (ep i) : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr (cumBatch_pos hB (ep i)))
      have hdiv_le :
          privateTransportDiv ε (unitClip (μStack i)) (μStar - δ) ≤
            privateTransportDiv ε (unitClip (μStack i)) (unitClip maxMean) :=
        privateTransportDiv_le_privateTransportDiv_second hε.le (unitClip_nonneg _)
          hlt_i.le hge_max (unitClip_le_one _)
      have hmul := mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg (α := ℝ) (cumBatch B (ep i)))
      linarith

private lemma dpKLUCBDet_branch_dichotomy {K T : ℕ} [NeZero K] {ε μStar δ : ℝ} (hε : 0 < ε)
    {B : ℕ → ℕ} (hB : ∀ m, 0 < B m) (hμStar : μStar ∈ Set.Ioo 0 1) (_hδ_pos : 0 < δ)
    (hδ_lt : δ < μStar) (j i : Fin K) (st : Fin K → Fin T → Bool) (ξ : Fin K × Fin T → ℝ) :
    let a := ((dpKLUCBDet ε B T ξ).runStack st).1
    ∃ E : Fin T → Prop,
      (∀ t : Fin T, isSelectionRound B a t → a t = i → E t →
        (cumBatch B ((batchStateBefore B a t.1).epoch i) : ℝ) ≤
          preConvergenceStackSum B ε μStar δ j T st ξ) ∧
      (∀ t : Fin T, isSelectionRound B a t → a t = i → ¬ E t →
        postConvergenceStackEvent B ε μStar δ i T ((batchStateBefore B a t.1).epoch i) st ξ) := by
  intro a
  have ha : FollowsBatchSchedule B a := followsBatchSchedule_runStack_dpKLUCBDet ε B ξ st
  have hδ_Icc : μStar - δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hδ_lt.le, by linarith [hμStar.2]⟩
  let E : Fin T → Prop := fun t ↦
    let ep := (batchStateBefore B a t.1).epoch
    let ucb := fun k : Fin K ↦
      klucbScore ε (stackEpochMean B st ξ k (ep k))
        (Real.log ((t.1 + 1 : ℕ) : ℝ) / (cumBatch B (ep k) : ℝ))
    Finset.univ.sup' Finset.univ_nonempty ucb < μStar - δ
  refine ⟨E, fun t ht _ hEt ↦ ?_, fun t ht hai hnot ↦ ?_⟩
  · dsimp only [E] at hEt
    set ep := (batchStateBefore B a t.1).epoch
    set ucb := fun k : Fin K ↦
      klucbScore ε (stackEpochMean B st ξ k (ep k))
        (Real.log ((t.1 + 1 : ℕ) : ℝ) / (cumBatch B (ep k) : ℝ))
    have hj_lt : ucb j < μStar - δ :=
      (Finset.le_sup' ucb (Finset.mem_univ j)).trans_lt hEt
    have hlog_nn : 0 ≤ Real.log ((t.1 + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_pos t.1)
    have hBj_nn : 0 ≤ Real.log ((t.1 + 1 : ℕ) : ℝ) / (cumBatch B (ep j) : ℝ) :=
      div_nonneg hlog_nn (Nat.cast_nonneg _)
    obtain ⟨hclip_j, hdiv_j⟩ :=
      (klucbScore_lt_iff hε.le (stackEpochMean B st ξ j (ep j)) hBj_nn hδ_Icc).mp hj_lt
    have hμj_lt : stackEpochMean B st ξ j (ep j) < μStar - δ :=
      lt_of_unitClip_lt hδ_Icc.2 hclip_j
    have hlog_lt : Real.log ((t.1 + 1 : ℕ) : ℝ) <
        (cumBatch B (ep j) : ℝ) *
          privateTransportDiv ε (unitClip (stackEpochMean B st ξ j (ep j))) (μStar - δ) := by
      have h1 := (div_lt_iff₀ (Nat.cast_pos.mpr (cumBatch_pos hB (ep j)))).mp hdiv_j
      linarith
    have hci_le : (cumBatch B (ep i) : ℝ) ≤ ((t.1 + 1 : ℕ) : ℝ) := by
      have h1 : cumBatch B (ep i) ≤ t.1 + 1 :=
        (ha.cumBatch_epoch_le_of_isSelectionRound hB ht i).trans (Nat.le_succ t.1)
      exact_mod_cast h1
    have ht1_pos : (0 : ℝ) < ((t.1 + 1 : ℕ) : ℝ) := by positivity
    have hexp_le : (cumBatch B (ep i) : ℝ) ≤
        (cumBatch B (ep j) : ℝ) *
          Real.exp ((cumBatch B (ep j) : ℝ) *
            privateTransportDiv ε (unitClip (stackEpochMean B st ξ j (ep j))) (μStar - δ)) := by
      have h1 : ((t.1 + 1 : ℕ) : ℝ) ≤
          Real.exp ((cumBatch B (ep j) : ℝ) *
            privateTransportDiv ε (unitClip (stackEpochMean B st ξ j (ep j))) (μStar - δ)) := by
        calc ((t.1 + 1 : ℕ) : ℝ) = Real.exp (Real.log ((t.1 + 1 : ℕ) : ℝ)) :=
              (Real.exp_log ht1_pos).symm
          _ ≤ Real.exp ((cumBatch B (ep j) : ℝ) *
                privateTransportDiv ε (unitClip (stackEpochMean B st ξ j (ep j))) (μStar - δ)) :=
              Real.exp_le_exp.mpr hlog_lt.le
      have hcj_ge : (1 : ℝ) ≤ (cumBatch B (ep j) : ℝ) :=
        Nat.one_le_cast.mpr (cumBatch_pos hB (ep j))
      calc (cumBatch B (ep i) : ℝ) ≤ 1 * ((t.1 + 1 : ℕ) : ℝ) := by linarith
        _ ≤ (cumBatch B (ep j) : ℝ) *
              Real.exp ((cumBatch B (ep j) : ℝ) *
                privateTransportDiv ε (unitClip (stackEpochMean B st ξ j (ep j))) (μStar - δ)) :=
            mul_le_mul hcj_ge h1 ht1_pos.le (Nat.cast_nonneg _)
    have hepj_mem : ep j ∈ (Finset.range T).filter (fun m ↦ cumBatch B m ≤ T) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ha.epoch_lt_horizon_of_isSelectionRound hB ht j),
         (ha.cumBatch_epoch_lt_horizon_of_isSelectionRound hB ht j).le⟩
    dsimp only [preConvergenceStackSum]
    refine (hexp_le.trans ?_).trans (Finset.single_le_sum (fun m _ ↦ ?_) hepj_mem)
    · split_ifs
      exact le_rfl
    · split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
      · exact le_rfl
  · dsimp only [E] at hnot
    have hge_max : μStar - δ ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun k : Fin K ↦
            klucbScore ε (stackEpochMean B st ξ k ((batchStateBefore B a t.1).epoch k))
              (Real.log ((t.1 + 1 : ℕ) : ℝ) /
                (cumBatch B ((batchStateBefore B a t.1).epoch k) : ℝ))) :=
      not_lt.mp hnot
    set ep := (batchStateBefore B a t.1).epoch
    refine ⟨(ha.cumBatch_epoch_lt_horizon_of_isSelectionRound hB ht i).le, ?_⟩
    have hmax_le :
        Finset.univ.sup' Finset.univ_nonempty
          (fun k : Fin K ↦
            klucbScore ε (stackEpochMean B st ξ k (ep k))
              (Real.log ((t.1 + 1 : ℕ) : ℝ) / (cumBatch B (ep k) : ℝ))) ≤
          klucbScore ε (stackEpochMean B st ξ i (ep i))
            (Real.log ((t.1 + 1 : ℕ) : ℝ) / (cumBatch B (ep i) : ℝ)) :=
      Finset.sup'_le _ _ fun k _ ↦ klucbScore_le_of_runStack_dpKLUCBDet ε hB ξ st ht hai k
    have hi_ge : μStar - δ ≤
        klucbScore ε (stackEpochMean B st ξ i (ep i))
          (Real.log ((t.1 + 1 : ℕ) : ℝ) / (cumBatch B (ep i) : ℝ)) :=
      hge_max.trans hmax_le
    have hlog_nn : 0 ≤ Real.log ((t.1 + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_pos t.1)
    have hBi_nn : 0 ≤ Real.log ((t.1 + 1 : ℕ) : ℝ) / (cumBatch B (ep i) : ℝ) :=
      div_nonneg hlog_nn (Nat.cast_nonneg _)
    rcases (le_klucbScore_iff hε.le (stackEpochMean B st ξ i (ep i)) hBi_nn hδ_Icc).mp hi_ge with
      hclip | hdiv
    · exact Or.inl hclip
    · refine Or.inr ?_
      have hmul := (le_div_iff₀ (Nat.cast_pos.mpr (cumBatch_pos hB (ep i)))).mp hdiv
      have hlog_le : Real.log ((t.1 + 1 : ℕ) : ℝ) ≤ Real.log (T : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_of_lt t.2)
      linarith

end AlgorithmDichotomies

/-! ### 3. Stream Expectation Bridge and Parametric Regret Bounds -/

section ParametricRegret

private lemma measurable_prod_of_fintype_stack {K T : ℕ}
    (g : (Fin K → Fin T → Bool) → (Fin K × Fin T → ℝ) → ℝ)
    (hg : ∀ st : Fin K → Fin T → Bool, Measurable (g st)) :
    Measurable (fun q : (Fin K → Fin T → Bool) × (Fin K × Fin T → ℝ) ↦ g q.1 q.2) := by
  classical
  have hsing : ∀ st : Fin K → Fin T → Bool,
      MeasurableSet ({st} : Set (Fin K → Fin T → Bool)) := fun st ↦ by
    have hEq : ({st} : Set (Fin K → Fin T → Bool)) =
        ⋂ k : Fin K, ⋂ n : Fin T,
          (fun st' : Fin K → Fin T → Bool ↦ st' k n) ⁻¹' {st k n} := by
      ext st'
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage, funext_iff]
    rw [hEq]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun n ↦
      ((measurable_pi_apply n).comp (measurable_pi_apply k)) (measurableSet_singleton (st k n))
  have hEq : (fun q : (Fin K → Fin T → Bool) × (Fin K × Fin T → ℝ) ↦ g q.1 q.2) =
      fun q ↦ ∑ st : Fin K → Fin T → Bool,
        (({st} : Set (Fin K → Fin T → Bool)) ×ˢ Set.univ).indicator
          (fun q' ↦ g st q'.2) q := by
    ext ⟨st₀, ξ₀⟩
    have hsum : (∑ st : Fin K → Fin T → Bool,
        (({st} : Set (Fin K → Fin T → Bool)) ×ˢ Set.univ).indicator
          (fun q' ↦ g st q'.2) (st₀, ξ₀)) =
        ∑ st : Fin K → Fin T → Bool, if st₀ = st then g st ξ₀ else 0 :=
      Finset.sum_congr rfl fun st _ ↦ by
        by_cases h : st₀ = st <;> simp [Set.indicator, Set.mem_prod, h]
    rw [hsum, Finset.sum_ite_eq]
    simp
  rw [hEq]
  exact Finset.measurable_sum Finset.univ fun st _ ↦
    ((hg st).comp measurable_snd).indicator ((hsing st).prod MeasurableSet.univ)

private lemma sum_stack_expectedPulls_det_eq_banditStream {K : ℕ} [NeZero K]
    (ν : BernoulliBandit K) {ε : ℝ} (hε : 0 < ε) (T : ℕ)
    (f : (Fin K × Fin T → ℝ) → DeterministicPolicy K T)
    (hf : ∀ t a r, Measurable fun ξ ↦ (f ξ).step t a r) (i : Fin K) :
    (∑ st : Fin K → Fin T → Bool,
      (∏ k : Fin K, ∏ n : Fin T, bernoulliPMF (ν.μ k) (st k n)) *
        ∫ ξ, (pullCount i (((f ξ).runStack st).1) : ℝ)
          ∂(laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε))) =
      ∫ ω : BanditStreamSpace K,
        (pullCount i (((f (projNoise T ω)).runStack (projStack T ω)).1) : ℝ)
        ∂(banditStreamMeasure ν hε) := by
  let g : (Fin K → Fin T → Bool) → (Fin K × Fin T → ℝ) → ℝ :=
    fun st ξ ↦ (pullCount i (((f ξ).runStack st).1) : ℝ)
  have hg : Measurable (fun q : (Fin K → Fin T → Bool) × (Fin K × Fin T → ℝ) ↦ g q.1 q.2) :=
    measurable_prod_of_fintype_stack g fun st ↦
      measurable_comp_runStack f hf st (fun h ↦ (pullCount i h.1 : ℝ))
  have hint : Integrable (fun ω : BanditStreamSpace K ↦ g (projStack T ω) (projNoise T ω))
      (banditStreamMeasure ν hε) := by
    refine Integrable.of_bound
      (hg.comp ((measurable_projStack T).prodMk (measurable_projNoise T))).aestronglyMeasurable
      (T : ℝ) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (pullCount_le i _)
  exact sum_bernoulliPMF_mul_integral_laplacePi_eq_integral_banditStream ν hε T g hg hint

private lemma expectedPulls_arm_parametric_of_dichotomy {K n₀ : ℕ} [NeZero K] (hn₀ : 0 < n₀)
    {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) (ν : BernoulliBandit K)
    (hopt : optimalMean ν < 1) (i : Fin K) (hgap : 0 < suboptimalityGap ν i)
    (pol : ∀ T : ℕ, BanditPolicy K T)
    (f : (T : ℕ) → (Fin K × Fin T → ℝ) → DeterministicPolicy K T)
    (hf : ∀ T t a r, Measurable fun ξ ↦ (f T ξ).step t a r)
    (hPulls : ∀ T : ℕ, expectedPulls (pol T) ν i =
      ∑ st : Fin K → Fin T → Bool,
        (∏ k : Fin K, ∏ n : Fin T, bernoulliPMF (ν.μ k) (st k n)) *
          ∫ ξ, (pullCount i (((f T ξ).runStack st).1) : ℝ)
            ∂(laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε)))
    (hSched : ∀ T st ξ, FollowsBatchSchedule (geomBatchSize n₀ α) (((f T ξ).runStack st).1))
    (hDichotomy : ∀ (T : ℕ) {μStar δ : ℝ}, μStar ∈ Set.Ioo 0 1 → 0 < δ → δ < μStar →
      ∀ (j : Fin K) (st : Fin K → Fin T → Bool) (ξ : Fin K × Fin T → ℝ),
      ∃ E : Fin T → Prop,
        (∀ t, isSelectionRound (geomBatchSize n₀ α) (((f T ξ).runStack st).1) t →
          (((f T ξ).runStack st).1) t = i → E t →
            (cumBatch (geomBatchSize n₀ α)
              ((batchStateBefore (geomBatchSize n₀ α) (((f T ξ).runStack st).1) t.1).epoch i) : ℝ) ≤
              preConvergenceStackSum (geomBatchSize n₀ α) ε μStar δ j T st ξ) ∧
        (∀ t, isSelectionRound (geomBatchSize n₀ α) (((f T ξ).runStack st).1) t →
          (((f T ξ).runStack st).1) t = i → ¬ E t →
            postConvergenceStackEvent (geomBatchSize n₀ α) ε μStar δ i T
              ((batchStateBefore (geomBatchSize n₀ α)
                (((f T ξ).runStack st).1) t.1).epoch i) st ξ))
    {η_i : ℝ} (hη_i : 0 < η_i) :
    ∃ C_i : ℝ, ∀ T ≥ 2,
      suboptimalityGap ν i * expectedPulls (pol T) ν i ≤
        (α * suboptimalityGap ν i / privateTransportDiv ε (ν.μ i) (optimalMean ν) + η_i) *
          Real.log (T : ℝ) + C_i := by
  classical
  let μStar := optimalMean ν
  obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin K)) ν.μ
  have hνj : ν.μ j = μStar := hj_eq.symm
  have hμ_lt : ν.μ i < μStar := sub_pos.mp hgap
  have hμStar_pos : 0 < μStar := lt_of_le_of_lt (ν.μ_nonneg i) hμ_lt
  have hμStar_Ioo : μStar ∈ Set.Ioo 0 1 := ⟨hμStar_pos, hopt⟩
  have hμStar_Icc : μStar ∈ Set.Icc 0 1 := ⟨hμStar_pos.le, hopt.le⟩
  have h1μStar : 0 < 1 - μStar := sub_pos.mpr hopt
  have hDi_pos : 0 < privateTransportDiv ε (ν.μ i) μStar :=
    (privateTransportDiv_pos_iff hε (ν.μ_mem_Icc i) hμStar_Icc).mpr hμ_lt.ne
  have hDi_le : privateTransportDiv ε (ν.μ i) μStar ≤ ε * (μStar - ν.μ i) := by
    have h1 := privateTransportDiv_le_mul_abs_sub hε.le (ν.μ i) hμStar_Icc
    rwa [abs_of_nonneg (sub_nonneg.mpr hμ_lt.le)] at h1
  let Δ_i := suboptimalityGap ν i
  have hΔ_pos : 0 < Δ_i := hgap
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let δ' : ℝ := min (μStar / 2)
    (min ((μStar - ν.μ i) / 2)
      (min (privateTransportDiv ε (ν.μ i) μStar / 4)
        ((η_i * (privateTransportDiv ε (ν.μ i) μStar) ^ 2) / (8 * α * Δ_i))))
  have hδ'_pos : 0 < δ' := by
    dsimp only [δ']
    exact lt_min (by positivity) (lt_min (by linarith) (lt_min (by positivity) (by positivity)))
  have hδ'_1 : δ' ≤ μStar / 2 := min_le_left _ _
  have hδ'_2 : δ' ≤ (μStar - ν.μ i) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'_3 : δ' ≤ privateTransportDiv ε (ν.μ i) μStar / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ'_4 : δ' ≤ (η_i * (privateTransportDiv ε (ν.μ i) μStar) ^ 2) / (8 * α * Δ_i) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let δ : ℝ := δ' * (1 - μStar)
  have hδ_pos : 0 < δ := mul_pos hδ'_pos h1μStar
  have h1μStar_le : 1 - μStar ≤ 1 := by linarith
  have hδ_le_δ' : δ ≤ δ' := mul_le_of_le_one_right hδ'_pos.le h1μStar_le
  have hδ_lt : δ < μStar := by linarith
  have hδ'_eq : δ / (1 - μStar) = δ' := mul_div_cancel_right₀ δ' h1μStar.ne'
  have hδ_gap : 2 * (δ / (1 - μStar)) < privateTransportDiv ε (ν.μ i) μStar := by
    rw [hδ'_eq]; linarith
  have hδ_margin : δ + (δ / (1 - μStar)) / ε ≤ μStar - ν.μ i := by
    rw [hδ'_eq]
    have hdiv_le : δ' / ε ≤ (μStar - ν.μ i) / 2 := by
      rw [div_le_iff₀ hε]
      have h1 : privateTransportDiv ε (ν.μ i) μStar / 4 ≤ (μStar - ν.μ i) * ε / 4 := by
        nlinarith
      linarith
    linarith
  have hpost_margin : ν.μ i + (δ / (1 - μStar)) / ε ≤ μStar := by linarith
  obtain ⟨C_pre, _, hPre⟩ :=
    exists_preConvergence_stream_bound ν hε hn₀ hα hμStar_Ioo hδ_pos hδ_lt j hνj
  obtain ⟨C_post, _, hPost⟩ :=
    exists_postConvergence_stream_bound ν hε hn₀ hα hμStar_Ioo hδ_pos i hpost_margin
  let B := geomBatchSize n₀ α
  have hB : ∀ m : ℕ, 0 < B m := geomBatchSize_pos hn₀ hα
  have hden_pos : 0 < privateTransportDiv ε (ν.μ i) μStar - 2 * δ' := by linarith
  have hden_ge : privateTransportDiv ε (ν.μ i) μStar / 2 ≤
      privateTransportDiv ε (ν.μ i) μStar - 2 * δ' := by linarith
  have hcoeff_le :
      Δ_i * (α / (privateTransportDiv ε (ν.μ i) μStar - 2 * δ')) ≤
        α * Δ_i / privateTransportDiv ε (ν.μ i) μStar + η_i := by
    have hdiff :
        Δ_i * (α / (privateTransportDiv ε (ν.μ i) μStar - 2 * δ')) -
          α * Δ_i / privateTransportDiv ε (ν.μ i) μStar =
          (2 * α * Δ_i * δ') /
            (privateTransportDiv ε (ν.μ i) μStar *
              (privateTransportDiv ε (ν.μ i) μStar - 2 * δ')) := by
      field_simp [hden_pos.ne', hDi_pos.ne']; ring
    have hfrac1 :
        (2 * α * Δ_i * δ') /
          (privateTransportDiv ε (ν.μ i) μStar *
            (privateTransportDiv ε (ν.μ i) μStar - 2 * δ')) ≤
          (2 * α * Δ_i * δ') /
            (privateTransportDiv ε (ν.μ i) μStar *
              (privateTransportDiv ε (ν.μ i) μStar / 2)) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos hDi_pos (half_pos hDi_pos))
        (mul_le_mul_of_nonneg_left hden_ge hDi_pos.le)
    have hfrac2 :
        (2 * α * Δ_i * δ') /
          (privateTransportDiv ε (ν.μ i) μStar *
            (privateTransportDiv ε (ν.μ i) μStar / 2)) =
          (4 * α * Δ_i * δ') / (privateTransportDiv ε (ν.μ i) μStar) ^ 2 := by
      field_simp [hDi_pos.ne']; ring
    have hfrac3 :
        (4 * α * Δ_i * δ') / (privateTransportDiv ε (ν.μ i) μStar) ^ 2 ≤ η_i := by
      rw [div_le_iff₀ (sq_pos_of_pos hDi_pos)]
      have hmul := (le_div_iff₀ (by positivity : 0 < 8 * α * Δ_i)).mp hδ'_4
      nlinarith
    linarith
  refine ⟨Δ_i * ((B 0 : ℝ) + 2 + α * C_pre + C_post), fun T hT ↦ ?_⟩
  rw [hPulls T, sum_stack_expectedPulls_det_eq_banditStream ν hε T (f T) (hf T) i]
  let P := banditStreamMeasure ν hε
  let H := Real.log (T : ℝ) / (privateTransportDiv ε (ν.μ i) μStar - 2 * δ')
  let mStart := epochThreshold n₀ α H
  let S_m : ℕ → Set (BanditStreamSpace K) := fun m ↦
    {ω | ν.μ i + δ' / ε ≤ unitClip (streamEpochMean B i m ω)}
  have hS_meas : ∀ m : ℕ, MeasurableSet (S_m m) := fun m ↦
    measurableSet_le measurable_const (measurable_unitClip.comp (measurable_streamEpochMean B i m))
  have hpt : ∀ ω : BanditStreamSpace K,
      (pullCount i (((f T (projNoise T ω)).runStack (projStack T ω)).1) : ℝ) ≤
        ((B 0 : ℝ) + 2 + α * H) +
          α * preConvergenceStreamSum B ε μStar δ j T ω +
          ∑ m ∈ Finset.Ico mStart T,
            (B (m + 1) : ℝ) * (S_m m).indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    obtain ⟨E, hBrA, hBrB⟩ :=
      hDichotomy T hμStar_Ioo hδ_pos hδ_lt j (projStack T ω) (projNoise T ω)
    have hpc := pullCount_le_of_branch_dichotomy hn₀ hα i j (projStack T ω) (projNoise T ω)
      (hSched T (projStack T ω) (projNoise T ω)) E hBrA hBrB
    have hpost := postConvergence_range_sum_le hn₀ hα hε hμStar_Ioo hδ_pos hδ_lt
      (le_optimalMean ν i) hδ_gap hδ_margin hT i (projStack T ω) (projNoise T ω)
    dsimp only at hpost
    rw [hδ'_eq] at hpost
    have hpre_ω := preConvergenceStackSum_proj_le hB ε μStar δ j T ω
    have hico_le :
        (∑ m ∈ Finset.Ico mStart T,
          (B (m + 1) : ℝ) *
            if cumBatch B m ≤ T ∧
                ν.μ i + δ' / ε ≤
                  unitClip (stackEpochMean B (projStack T ω) (projNoise T ω) i m)
              then (1 : ℝ) else 0) ≤
          ∑ m ∈ Finset.Ico mStart T,
            (B (m + 1) : ℝ) * (S_m m).indicator (fun _ ↦ (1 : ℝ)) ω := by
      refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      split_ifs with hcond
      · have hmem : ω ∈ S_m m := by
          change ν.μ i + δ' / ε ≤ unitClip (streamEpochMean B i m ω)
          rw [← stackEpochMean_projStack_eq_streamEpochMean hB ω i hcond.1]
          exact hcond.2
        rw [Set.indicator_of_mem hmem]
      · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have hpre_mul :
        α * preConvergenceStackSum B ε μStar δ j T (projStack T ω) (projNoise T ω) ≤
          α * preConvergenceStreamSum B ε μStar δ j T ω :=
      mul_le_mul_of_nonneg_left hpre_ω hα_pos.le
    dsimp only [B, H, mStart] at hpc hpost hico_le hpre_mul ⊢
    linarith
  have hint_lhs : Integrable
      (fun ω : BanditStreamSpace K ↦
        (pullCount i (((f T (projNoise T ω)).runStack (projStack T ω)).1) : ℝ)) P := by
    let g : (Fin K → Fin T → Bool) → (Fin K × Fin T → ℝ) → ℝ :=
      fun st ξ ↦ (pullCount i (((f T ξ).runStack st).1) : ℝ)
    have hg : Measurable (fun q : (Fin K → Fin T → Bool) × (Fin K × Fin T → ℝ) ↦ g q.1 q.2) :=
      measurable_prod_of_fintype_stack g fun st ↦
        measurable_comp_runStack (f T) (hf T) st (fun h ↦ (pullCount i h.1 : ℝ))
    refine Integrable.of_bound
      (hg.comp ((measurable_projStack T).prodMk (measurable_projNoise T))).aestronglyMeasurable
      (T : ℝ) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (pullCount_le i _)
  have hint_const : Integrable (fun _ : BanditStreamSpace K ↦ (B 0 : ℝ) + 2 + α * H) P :=
    integrable_const _
  have hint_pre :
      Integrable (fun ω : BanditStreamSpace K ↦ α * preConvergenceStreamSum B ε μStar δ j T ω) P :=
    (hPre T).1.const_mul α
  have hint_post : Integrable (fun ω : BanditStreamSpace K ↦
      ∑ m ∈ Finset.Ico mStart T, (B (m + 1) : ℝ) * (S_m m).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    integrable_finsetSum (Finset.Ico mStart T) fun m _ ↦
      ((integrable_const (1 : ℝ)).indicator (hS_meas m)).const_mul _
  have hint_rhs : Integrable (fun ω : BanditStreamSpace K ↦
      ((B 0 : ℝ) + 2 + α * H) + α * preConvergenceStreamSum B ε μStar δ j T ω +
        ∑ m ∈ Finset.Ico mStart T,
          (B (m + 1) : ℝ) * (S_m m).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    (hint_const.add hint_pre).add hint_post
  have hint_mono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_add
      (f := fun ω ↦ ((B 0 : ℝ) + 2 + α * H) + α * preConvergenceStreamSum B ε μStar δ j T ω)
      (g := fun ω ↦ ∑ m ∈ Finset.Ico mStart T,
        (B (m + 1) : ℝ) * (S_m m).indicator (fun _ ↦ (1 : ℝ)) ω)
      (hint_const.add hint_pre) hint_post,
    integral_add
      (f := fun _ ↦ (B 0 : ℝ) + 2 + α * H)
      (g := fun ω ↦ α * preConvergenceStreamSum B ε μStar δ j T ω)
      hint_const hint_pre,
    integral_const, smul_eq_mul, integral_const_mul,
    integral_finsetSum (Finset.Ico mStart T) fun m _ ↦
      ((integrable_const (1 : ℝ)).indicator (hS_meas m)).const_mul _] at hint_mono
  have hP_univ : P.real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  rw [hP_univ, one_mul] at hint_mono
  have hpost_int_eq :
      (∑ m ∈ Finset.Ico mStart T,
        ∫ ω, (B (m + 1) : ℝ) * (S_m m).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
        ∑ m ∈ Finset.Ico mStart T, (B (m + 1) : ℝ) * P.real (S_m m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hS_meas m), smul_eq_mul, mul_one]
  rw [hpost_int_eq] at hint_mono
  have hpost_le : (∑ m ∈ Finset.Ico mStart T, (B (m + 1) : ℝ) * P.real (S_m m)) ≤ C_post := by
    have h := hPost mStart T
    simp only [hδ'_eq] at h
    exact h
  have hpulls_le :
      (∫ ω : BanditStreamSpace K,
        (pullCount i (((f T (projNoise T ω)).runStack (projStack T ω)).1) : ℝ) ∂P) ≤
        (α / (privateTransportDiv ε (ν.μ i) μStar - 2 * δ')) * Real.log (T : ℝ) +
          ((B 0 : ℝ) + 2 + α * C_pre + C_post) := by
    have hαH : α * H = (α / (privateTransportDiv ε (ν.μ i) μStar - 2 * δ')) * Real.log (T : ℝ) := by
      dsimp only [H]; ring
    have hpre_mul_le :
        α * (∫ ω : BanditStreamSpace K, preConvergenceStreamSum B ε μStar δ j T ω ∂P) ≤
          α * C_pre :=
      mul_le_mul_of_nonneg_left (hPre T).2 hα_pos.le
    linarith
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := (Real.log_pos (by linarith)).le
  change Δ_i * (∫ ω : BanditStreamSpace K,
      (pullCount i (((f T (projNoise T ω)).runStack (projStack T ω)).1) : ℝ) ∂P) ≤ _
  calc Δ_i * (∫ ω : BanditStreamSpace K,
          (pullCount i (((f T (projNoise T ω)).runStack (projStack T ω)).1) : ℝ) ∂P)
      ≤ Δ_i * ((α / (privateTransportDiv ε (ν.μ i) μStar - 2 * δ')) * Real.log (T : ℝ) +
          ((B 0 : ℝ) + 2 + α * C_pre + C_post)) :=
        mul_le_mul_of_nonneg_left hpulls_le hΔ_pos.le
    _ = (Δ_i * (α / (privateTransportDiv ε (ν.μ i) μStar - 2 * δ'))) * Real.log (T : ℝ) +
          Δ_i * ((B 0 : ℝ) + 2 + α * C_pre + C_post) := by ring
    _ ≤ (α * Δ_i / privateTransportDiv ε (ν.μ i) μStar + η_i) * Real.log (T : ℝ) +
          Δ_i * ((B 0 : ℝ) + 2 + α * C_pre + C_post) :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeff_le hlog_nn) le_rfl

private lemma regret_parametric_of_dichotomy {K n₀ : ℕ} [NeZero K] (hn₀ : 0 < n₀)
    {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) (ν : BernoulliBandit K)
    (hopt : optimalMean ν < 1)
    (pol : ∀ T : ℕ, BanditPolicy K T)
    (f : (T : ℕ) → (Fin K × Fin T → ℝ) → DeterministicPolicy K T)
    (hf : ∀ T t a r, Measurable fun ξ ↦ (f T ξ).step t a r)
    (hPulls : ∀ T : ℕ, ∀ i : Fin K, expectedPulls (pol T) ν i =
      ∑ st : Fin K → Fin T → Bool,
        (∏ k : Fin K, ∏ n : Fin T, bernoulliPMF (ν.μ k) (st k n)) *
          ∫ ξ, (pullCount i (((f T ξ).runStack st).1) : ℝ)
            ∂(laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε)))
    (hSched : ∀ T st ξ, FollowsBatchSchedule (geomBatchSize n₀ α) (((f T ξ).runStack st).1))
    (hDichotomy : ∀ (T : ℕ) {μStar δ : ℝ}, μStar ∈ Set.Ioo 0 1 → 0 < δ → δ < μStar →
      ∀ (j i : Fin K) (st : Fin K → Fin T → Bool) (ξ : Fin K × Fin T → ℝ),
      ∃ E : Fin T → Prop,
        (∀ t, isSelectionRound (geomBatchSize n₀ α) (((f T ξ).runStack st).1) t →
          (((f T ξ).runStack st).1) t = i → E t →
            (cumBatch (geomBatchSize n₀ α)
              ((batchStateBefore (geomBatchSize n₀ α) (((f T ξ).runStack st).1) t.1).epoch i) : ℝ) ≤
              preConvergenceStackSum (geomBatchSize n₀ α) ε μStar δ j T st ξ) ∧
        (∀ t, isSelectionRound (geomBatchSize n₀ α) (((f T ξ).runStack st).1) t →
          (((f T ξ).runStack st).1) t = i → ¬ E t →
            postConvergenceStackEvent (geomBatchSize n₀ α) ε μStar δ i T
              ((batchStateBefore (geomBatchSize n₀ α)
                (((f T ξ).runStack st).1) t.1).epoch i) st ξ)) :
    ∀ η > 0, ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T ≥ T₀,
      regret (pol T) ν ≤
        ((∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a),
          α * suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν)) + η) *
          Real.log (T : ℝ) + C := by
  classical
  intro η hη
  let S := Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hη_arm : 0 < η / (K : ℝ) := div_pos hη hK_pos
  have hex : ∀ i ∈ S, ∃ C_i : ℝ, ∀ T ≥ 2,
      suboptimalityGap ν i * expectedPulls (pol T) ν i ≤
        (α * suboptimalityGap ν i / privateTransportDiv ε (ν.μ i) (optimalMean ν) +
          η / (K : ℝ)) * Real.log (T : ℝ) + C_i := fun i hi ↦
    expectedPulls_arm_parametric_of_dichotomy hn₀ hα hε ν hopt i
      (Finset.mem_filter.mp hi).2 pol f hf (fun T ↦ hPulls T i) hSched
      (fun T {_ _} hμStar hδ_pos hδ_lt j st ξ ↦ hDichotomy T hμStar hδ_pos hδ_lt j i st ξ) hη_arm
  choose C_arm hC_arm using hex
  refine ⟨∑ i ∈ S.attach, C_arm i.1 i.2, 2, fun T hT ↦ ?_⟩
  have hreg_eq : regret (pol T) ν =
      ∑ i ∈ S, suboptimalityGap ν i * expectedPulls (pol T) ν i := by
    rw [regret_eq_sum_suboptimalityGap_mul_expectedPulls,
      ← Finset.sum_subset
        (Finset.filter_subset (fun a : Fin K ↦ 0 < suboptimalityGap ν a) Finset.univ)]
    intro a _ ha
    have hle : suboptimalityGap ν a ≤ 0 :=
      not_lt.mp (fun h ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩))
    rw [le_antisymm hle (suboptimalityGap_nonneg ν a), zero_mul]
  rw [hreg_eq]
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := (Real.log_pos (by linarith)).le
  have hsum_attach :
      (∑ i ∈ S, suboptimalityGap ν i * expectedPulls (pol T) ν i) =
        ∑ i ∈ S.attach, suboptimalityGap ν i.1 * expectedPulls (pol T) ν i.1 :=
    (Finset.sum_attach S (fun i ↦ suboptimalityGap ν i * expectedPulls (pol T) ν i)).symm
  rw [hsum_attach]
  refine (Finset.sum_le_sum fun i _ ↦ hC_arm i.1 i.2 T hT).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum_coef :
      (∑ i ∈ S.attach,
        (α * suboptimalityGap ν i.1 / privateTransportDiv ε (ν.μ i.1) (optimalMean ν) +
          η / (K : ℝ))) =
        (∑ a ∈ S, α * suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν)) +
          (S.card : ℝ) * (η / (K : ℝ)) := by
    rw [Finset.sum_attach S (fun a ↦
        α * suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν) + η / (K : ℝ)),
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_coef]
  have hcard_le : (S.card : ℝ) ≤ (K : ℝ) := by
    have h1 : S.card ≤ Fintype.card (Fin K) := Finset.card_le_univ S
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1
  have hcard_eta : (S.card : ℝ) * (η / (K : ℝ)) ≤ η := by
    calc (S.card : ℝ) * (η / (K : ℝ)) ≤ (K : ℝ) * (η / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le hη_arm.le
      _ = η := mul_div_cancel₀ η hK_pos.ne'
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hlog_nn) le_rfl

private lemma isConsistentPolicySeq_of_parametric_bound {K : ℕ} [NeZero K]
    (pol : ∀ T : ℕ, BanditPolicy K T) (L : BernoulliBandit K → ℝ)
    (hL_nn : ∀ ν : BernoulliBandit K, optimalMean ν < 1 → 0 ≤ L ν)
    (hParam : ∀ ν : BernoulliBandit K, optimalMean ν < 1 →
      ∀ η > 0, ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T ≥ T₀,
        regret (pol T) ν ≤ (L ν + η) * Real.log (T : ℝ) + C) :
    IsConsistentPolicySeq pol {ν : BernoulliBandit K | optimalMean ν < 1} := by
  intro ν hopt p hp
  have hL := hL_nn ν hopt
  have hev := eventually_div_log_le_of_parametric_bound (hParam ν hopt) 1 zero_lt_one
  have hlog_rpow : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / (T : ℝ) ^ p) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ (by simpa using hlog_rpow.const_mul (L ν + 1))
  · exact Eventually.of_forall fun T ↦ div_nonneg (regret_nonneg (pol T) ν) (by positivity)
  · filter_upwards [hev, eventually_ge_atTop 2] with T hdiv hT2
    have hT2_real : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
    have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
    have hreg_le : regret (pol T) ν ≤ (L ν + 1) * Real.log (T : ℝ) :=
      (div_le_iff₀ hlog_pos).mp hdiv
    have hTp_pos : 0 < (T : ℝ) ^ p := by positivity
    calc regret (pol T) ν / (T : ℝ) ^ p
        ≤ ((L ν + 1) * Real.log (T : ℝ)) / (T : ℝ) ^ p :=
          div_le_div_of_nonneg_right hreg_le hTp_pos.le
      _ = (L ν + 1) * (Real.log (T : ℝ) / (T : ℝ) ^ p) := by ring

end ParametricRegret

/-! ### 4. Main Regret Upper Bounds and Consistency -/

section MainUpperBounds

/-- Parametric finite-horizon regret upper bound for `dpIMEDPolicy`: for any Bernoulli bandit
`ν` with `optimalMean ν < 1`, geometric batch parameters `0 < n₀` and `1 < α`, privacy level
`0 < ε`, and any `η > 0`, `dpIMEDPolicy` achieves finite-horizon regret at most
`(∑_{i : Δ_i > 0} α Δ_i / d_ε(μ_i, μ*) + η) log T + C` for all sufficiently large `T`. -/
theorem regret_upper_bound_dpIMED_parametric {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 0 < n₀) {α : ℝ} (hα : 1 < α)
    (ν : BernoulliBandit K) (hopt : optimalMean ν < 1) :
    ∀ η > 0, ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T ≥ T₀,
      regret (dpIMEDPolicy hε (geomBatchSize n₀ α) T) ν ≤
        ((∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a),
          α * suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν)) + η) *
          Real.log (T : ℝ) + C :=
  regret_parametric_of_dichotomy hn₀ hα hε ν hopt
    (dpIMEDPolicy hε (geomBatchSize n₀ α))
    (fun T ↦ dpIMEDDet ε (geomBatchSize n₀ α) T)
    (fun _ ↦ measurable_step_dpIMEDDet hε.le (geomBatchSize n₀ α))
    (fun T i ↦ expectedPulls_dpIMEDPolicy_eq hε (geomBatchSize n₀ α) T ν i)
    (fun _ st ξ ↦ followsBatchSchedule_runStack_dpIMEDDet ε (geomBatchSize n₀ α) ξ st)
    (fun _ {_ _} hμStar hδ_pos hδ_lt j i st ξ ↦
      dpIMEDDet_branch_dichotomy hε (geomBatchSize_pos hn₀ hα) hμStar hδ_pos hδ_lt j i st ξ)

/-- Asymptotic `limsup` regret upper bound for `dpIMEDPolicy`: for any Bernoulli bandit
`ν` with `optimalMean ν < 1`, `0 < n₀`, `1 < α`, and `0 < ε`, the asymptotic regret ratio
`limsup_{T → ∞} Reg_T(DP-IMED, ν) / log T` is at most
`∑_{i : Δ_i > 0} α Δ_i / d_ε(μ_i, μ*)`. -/
theorem regret_upper_bound_dpIMED_limsup {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 0 < n₀) {α : ℝ} (hα : 1 < α)
    (ν : BernoulliBandit K) (hopt : optimalMean ν < 1) :
    Filter.limsup (fun T : ℕ ↦
        ENNReal.ofReal (regret (dpIMEDPolicy hε (geomBatchSize n₀ α) T) ν /
          Real.log (T : ℝ))) atTop ≤
      ENNReal.ofReal (∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a),
        α * suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν)) :=
  limsup_ofReal_div_log_le_of_parametric_bound
    (regret_upper_bound_dpIMED_parametric hε hn₀ hα ν hopt)

/-- Asymptotic `o(log T)` positive-excess regret bound for `dpIMEDPolicy`: the positive
excess `(Reg_T(DP-IMED, ν) - (∑_{i : Δ_i > 0} α Δ_i / d_ε(μ_i, μ*)) log T)_+ / log T` converges
to `0` as `T → ∞`. -/
theorem regret_upper_bound_dpIMED_o_log {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 0 < n₀) {α : ℝ} (hα : 1 < α)
    (ν : BernoulliBandit K) (hopt : optimalMean ν < 1) :
    Tendsto (fun T : ℕ ↦
        max 0 (regret (dpIMEDPolicy hε (geomBatchSize n₀ α) T) ν -
          (∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a),
            α * suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν)) *
            Real.log (T : ℝ)) / Real.log (T : ℝ))
      atTop (𝓝 0) :=
  tendsto_max_sub_div_log_zero_of_parametric_bound
    (regret_upper_bound_dpIMED_parametric hε hn₀ hα ν hopt)

/-- Distribution-class regret upper bound for `dpIMEDPolicy` via `classInfTransportDiv`, matching
the distribution-class lower bound up to the multiplicative factor `α > 1`. -/
theorem regret_upper_bound_dpIMED_classInfTransportDiv {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 0 < n₀) {α : ℝ} (hα : 1 < α)
    (ν : BernoulliBandit K) (hopt : optimalMean ν < 1) :
    Filter.limsup (fun T : ℕ ↦
        ENNReal.ofReal (regret (dpIMEDPolicy hε (geomBatchSize n₀ α) T) ν /
          Real.log (T : ℝ))) atTop ≤
      ENNReal.ofReal (α * ∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a),
        suboptimalityGap ν a /
          classInfTransportDiv Ber((1 : ℝ), 0, ⟨ν.μ a, ν.μ_mem_Icc a⟩)
            (optimalMean ν) bernoulliClass ε) := by
  refine (regret_upper_bound_dpIMED_limsup hε hn₀ hα ν hopt).trans_eq ?_
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hμ_lt : ν.μ a < optimalMean ν := sub_pos.mp (Finset.mem_filter.mp ha).2
  rw [classInfTransportDiv_bernoulliClass_eq hε.le ⟨ν.μ a, ν.μ_mem_Icc a⟩
    ⟨(ν.μ_nonneg a).trans_lt hμ_lt, hopt⟩ hμ_lt.le, mul_div_assoc]

/-- Parametric finite-horizon regret upper bound for `dpKLUCBPolicy`: for any Bernoulli bandit `ν`
with `optimalMean ν < 1`, geometric batch parameters `0 < n₀` and `1 < α`, privacy level `0 < ε`,
and any `η > 0`, `dpKLUCBPolicy` achieves finite-horizon regret at most
`(∑_{i : Δ_i > 0} α Δ_i / d_ε(μ_i, μ*) + η) log T + C` for all sufficiently large `T`. -/
theorem regret_upper_bound_dpKLUCB_parametric {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 0 < n₀) {α : ℝ} (hα : 1 < α)
    (ν : BernoulliBandit K) (hopt : optimalMean ν < 1) :
    ∀ η > 0, ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T ≥ T₀,
      regret (dpKLUCBPolicy hε (geomBatchSize n₀ α) T) ν ≤
        ((∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a),
          α * suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν)) + η) *
          Real.log (T : ℝ) + C :=
  regret_parametric_of_dichotomy hn₀ hα hε ν hopt
    (dpKLUCBPolicy hε (geomBatchSize n₀ α))
    (fun T ↦ dpKLUCBDet ε (geomBatchSize n₀ α) T)
    (fun _ ↦ measurable_step_dpKLUCBDet hε.le (geomBatchSize n₀ α))
    (fun T i ↦ expectedPulls_dpKLUCBPolicy_eq hε (geomBatchSize n₀ α) T ν i)
    (fun _ st ξ ↦ followsBatchSchedule_runStack_dpKLUCBDet ε (geomBatchSize n₀ α) ξ st)
    (fun _ {_ _} hμStar hδ_pos hδ_lt j i st ξ ↦
      dpKLUCBDet_branch_dichotomy hε (geomBatchSize_pos hn₀ hα) hμStar hδ_pos hδ_lt j i st ξ)

/-- Asymptotic `limsup` regret upper bound for `dpKLUCBPolicy`: for any Bernoulli bandit `ν` with
`optimalMean ν < 1`, `0 < n₀`, `1 < α`, and `0 < ε`, the asymptotic regret ratio
`limsup_{T → ∞} Reg_T(DP-KLUCB, ν) / log T` is at most
`∑_{i : Δ_i > 0} α Δ_i / d_ε(μ_i, μ*)`. -/
theorem regret_upper_bound_dpKLUCB_limsup {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 0 < n₀) {α : ℝ} (hα : 1 < α)
    (ν : BernoulliBandit K) (hopt : optimalMean ν < 1) :
    Filter.limsup (fun T : ℕ ↦
        ENNReal.ofReal (regret (dpKLUCBPolicy hε (geomBatchSize n₀ α) T) ν /
          Real.log (T : ℝ))) atTop ≤
      ENNReal.ofReal (∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a),
        α * suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν)) :=
  limsup_ofReal_div_log_le_of_parametric_bound
    (regret_upper_bound_dpKLUCB_parametric hε hn₀ hα ν hopt)

/-- Asymptotic `o(log T)` positive-excess regret bound for `dpKLUCBPolicy`: the positive excess
`(Reg_T(DP-KLUCB, ν) - (∑_{i : Δ_i > 0} α Δ_i / d_ε(μ_i, μ*)) log T)_+ / log T` converges to `0`
as `T → ∞`. -/
theorem regret_upper_bound_dpKLUCB_o_log {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 0 < n₀) {α : ℝ} (hα : 1 < α)
    (ν : BernoulliBandit K) (hopt : optimalMean ν < 1) :
    Tendsto (fun T : ℕ ↦
        max 0 (regret (dpKLUCBPolicy hε (geomBatchSize n₀ α) T) ν -
          (∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a),
            α * suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν)) *
            Real.log (T : ℝ)) / Real.log (T : ℝ))
      atTop (𝓝 0) :=
  tendsto_max_sub_div_log_zero_of_parametric_bound
    (regret_upper_bound_dpKLUCB_parametric hε hn₀ hα ν hopt)

/-- Distribution-class regret upper bound for `dpKLUCBPolicy` via `classInfTransportDiv`, matching
the distribution-class lower bound up to the multiplicative factor `α > 1`. -/
theorem regret_upper_bound_dpKLUCB_classInfTransportDiv {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 0 < n₀) {α : ℝ} (hα : 1 < α)
    (ν : BernoulliBandit K) (hopt : optimalMean ν < 1) :
    Filter.limsup (fun T : ℕ ↦
        ENNReal.ofReal (regret (dpKLUCBPolicy hε (geomBatchSize n₀ α) T) ν /
          Real.log (T : ℝ))) atTop ≤
      ENNReal.ofReal (α * ∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a),
        suboptimalityGap ν a /
          classInfTransportDiv Ber((1 : ℝ), 0, ⟨ν.μ a, ν.μ_mem_Icc a⟩)
            (optimalMean ν) bernoulliClass ε) := by
  refine (regret_upper_bound_dpKLUCB_limsup hε hn₀ hα ν hopt).trans_eq ?_
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hμ_lt : ν.μ a < optimalMean ν := sub_pos.mp (Finset.mem_filter.mp ha).2
  rw [classInfTransportDiv_bernoulliClass_eq hε.le ⟨ν.μ a, ν.μ_mem_Icc a⟩
    ⟨(ν.μ_nonneg a).trans_lt hμ_lt, hopt⟩ hμ_lt.le, mul_div_assoc]

/-- Combined asymptotic regret upper bound for `dpIMEDPolicy` and `dpKLUCBPolicy`: assuming
`optimalMean ν < 1` and geometric batch sizes `geomBatchSize n₀ α` with `0 < n₀` and `1 < α`, both
policies satisfy `limsup_{T → ∞} Reg_T(π, ν) / log T ≤ ∑_{i : Δ_i > 0} α Δ_i / d_ε(μ_i, μ*)`
and `max 0 (Reg_T(π, ν) - L log T) / log T → 0`. -/
theorem regret_upper_bound_dpIMED_and_dpKLUCB {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 0 < n₀) {α : ℝ} (hα : 1 < α)
    (ν : BernoulliBandit K) (hopt : optimalMean ν < 1) :
    let L := ∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a),
      α * suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν)
    Filter.limsup (fun T : ℕ ↦
        ENNReal.ofReal (regret (dpIMEDPolicy hε (geomBatchSize n₀ α) T) ν /
          Real.log (T : ℝ))) atTop ≤ ENNReal.ofReal L ∧
    Filter.limsup (fun T : ℕ ↦
        ENNReal.ofReal (regret (dpKLUCBPolicy hε (geomBatchSize n₀ α) T) ν /
          Real.log (T : ℝ))) atTop ≤ ENNReal.ofReal L ∧
    Tendsto (fun T : ℕ ↦
        max 0 (regret (dpIMEDPolicy hε (geomBatchSize n₀ α) T) ν - L * Real.log (T : ℝ)) /
          Real.log (T : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun T : ℕ ↦
        max 0 (regret (dpKLUCBPolicy hε (geomBatchSize n₀ α) T) ν - L * Real.log (T : ℝ)) /
          Real.log (T : ℝ)) atTop (𝓝 0) :=
  ⟨regret_upper_bound_dpIMED_limsup hε hn₀ hα ν hopt,
   regret_upper_bound_dpKLUCB_limsup hε hn₀ hα ν hopt,
   regret_upper_bound_dpIMED_o_log hε hn₀ hα ν hopt,
   regret_upper_bound_dpKLUCB_o_log hε hn₀ hα ν hopt⟩

/-- Consistency of `dpIMEDPolicy` on all Bernoulli bandits with `optimalMean ν < 1`. -/
theorem isConsistentPolicySeq_dpIMEDPolicy {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 0 < n₀) {α : ℝ} (hα : 1 < α) :
    IsConsistentPolicySeq (dpIMEDPolicy hε (geomBatchSize n₀ α))
      {ν : BernoulliBandit K | optimalMean ν < 1} :=
  isConsistentPolicySeq_of_parametric_bound (dpIMEDPolicy hε (geomBatchSize n₀ α))
    (fun ν ↦ ∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a),
      α * suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν))
    (fun _ν _ ↦ Finset.sum_nonneg fun _ ha ↦ div_nonneg
      (mul_nonneg (zero_lt_one.trans hα).le (Finset.mem_filter.mp ha).2.le)
      (privateTransportDiv_nonneg _ _ _))
    (fun ν hopt ↦ regret_upper_bound_dpIMED_parametric hε hn₀ hα ν hopt)

/-- Consistency of `dpKLUCBPolicy` on all Bernoulli bandits with `optimalMean ν < 1`. -/
theorem isConsistentPolicySeq_dpKLUCBPolicy {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 0 < n₀) {α : ℝ} (hα : 1 < α) :
    IsConsistentPolicySeq (dpKLUCBPolicy hε (geomBatchSize n₀ α))
      {ν : BernoulliBandit K | optimalMean ν < 1} :=
  isConsistentPolicySeq_of_parametric_bound (dpKLUCBPolicy hε (geomBatchSize n₀ α))
    (fun ν ↦ ∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a),
      α * suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν))
    (fun _ν _ ↦ Finset.sum_nonneg fun _ ha ↦ div_nonneg
      (mul_nonneg (zero_lt_one.trans hα).le (Finset.mem_filter.mp ha).2.le)
      (privateTransportDiv_nonneg _ _ _))
    (fun ν hopt ↦ regret_upper_bound_dpKLUCB_parametric hε hn₀ hα ν hopt)

/-- Concrete non-vacuity and near-optimality witness on `ν = (3/4, 1/4)` (`optimalMean ν = 3/4 < 1`,
`ε = 1`, `n₀ = 1`, `α = 2`): `dpIMEDPolicy` and `dpKLUCBPolicy` simultaneously satisfy pure `1`-DP
(View, Table, and Adaptive Continual), consistency on `{ν | optimalMean ν < 1}`, and finite
asymptotic regret ratio at most `1 / d_1(1/4, 3/4)`. -/
theorem exists_optimal_dpBanditPolicies_witness :
    ∃ (ν : BernoulliBandit 2)
      (πIMED πKLUCB : ∀ T : ℕ, BanditPolicy 2 T),
      optimalMean ν = 3 / 4 ∧
      0 < suboptimalityGap ν 1 ∧
      0 < privateTransportDiv 1 (1 / 4) (3 / 4) ∧
      (∀ T : ℕ, IsViewDPOn (Set.Icc 0 1) (πIMED T) 1) ∧
      (∀ T : ℕ, IsTableDPOn (Set.Icc 0 1) (πIMED T) 1) ∧
      (∀ T : ℕ, IsAdaptiveContinualPureDPOn (Set.Icc 0 1) (πIMED T) 1) ∧
      (∀ T : ℕ, IsViewDPOn (Set.Icc 0 1) (πKLUCB T) 1) ∧
      (∀ T : ℕ, IsTableDPOn (Set.Icc 0 1) (πKLUCB T) 1) ∧
      (∀ T : ℕ, IsAdaptiveContinualPureDPOn (Set.Icc 0 1) (πKLUCB T) 1) ∧
      IsConsistentPolicySeq πIMED {ν' : BernoulliBandit 2 | optimalMean ν' < 1} ∧
      IsConsistentPolicySeq πKLUCB {ν' : BernoulliBandit 2 | optimalMean ν' < 1} ∧
      Filter.limsup (fun T : ℕ ↦
        ENNReal.ofReal (regret (πIMED T) ν / Real.log (T : ℝ))) atTop ≤
        ENNReal.ofReal (1 / privateTransportDiv 1 (1 / 4) (3 / 4)) ∧
      Filter.limsup (fun T : ℕ ↦
        ENNReal.ofReal (regret (πKLUCB T) ν / Real.log (T : ℝ))) atTop ≤
        ENNReal.ofReal (1 / privateTransportDiv 1 (1 / 4) (3 / 4)) := by
  let hB : ∀ m : ℕ, 0 < geomBatchSize 1 (2 : ℝ) m := geomBatchSize_pos one_pos one_lt_two
  let ν : BernoulliBandit 2 :=
    { μ := ![3 / 4, 1 / 4], μ_mem_Icc := fun i ↦ by fin_cases i <;> constructor <;> norm_num }
  have hopt_ge : (3 / 4 : ℝ) ≤ optimalMean ν := by simpa [ν] using le_optimalMean ν 0
  have hopt_le : optimalMean ν ≤ 3 / 4 :=
    Finset.sup'_le Finset.univ_nonempty ν.μ fun i _ ↦ by fin_cases i <;> norm_num [ν]
  have hopt_eq : optimalMean ν = 3 / 4 := le_antisymm hopt_le hopt_ge
  have hopt_lt : optimalMean ν < 1 := by linarith
  have hgap0 : suboptimalityGap ν 0 = 0 := by
    rw [suboptimalityGap_def, hopt_eq]; simp [ν]
  have hgap1 : suboptimalityGap ν 1 = 1 / 2 := by
    rw [suboptimalityGap_def, hopt_eq]; simp [ν]; norm_num
  have hdiv_pos : 0 < privateTransportDiv 1 (1 / 4) (3 / 4) :=
    (privateTransportDiv_pos_iff one_pos
      (by constructor <;> norm_num) (by constructor <;> norm_num)).mpr (by norm_num)
  have hfilt : Finset.univ.filter (fun a : Fin 2 ↦ 0 < suboptimalityGap ν a) = {1} := by
    ext a; fin_cases a <;> simp [hgap0, hgap1]
  have hsum_eq :
      (∑ a ∈ Finset.univ.filter (fun a : Fin 2 ↦ 0 < suboptimalityGap ν a),
        (2 : ℝ) * suboptimalityGap ν a / privateTransportDiv 1 (ν.μ a) (optimalMean ν)) =
        1 / privateTransportDiv 1 (1 / 4) (3 / 4) := by
    rw [hfilt, Finset.sum_singleton, hgap1, hopt_eq]
    have hμ1 : ν.μ 1 = 1 / 4 := by simp [ν]
    rw [hμ1]
    ring
  refine ⟨ν, dpIMEDPolicy one_pos (geomBatchSize 1 (2 : ℝ)),
    dpKLUCBPolicy one_pos (geomBatchSize 1 (2 : ℝ)),
    hopt_eq, by linarith, hdiv_pos,
    fun T ↦ isViewDPOn_dpIMEDPolicy one_pos _ hB T,
    fun T ↦ isTableDPOn_dpIMEDPolicy one_pos _ hB T,
    fun T ↦ isAdaptiveContinualPureDPOn_dpIMEDPolicy one_pos _ hB T,
    fun T ↦ isViewDPOn_dpKLUCBPolicy one_pos _ hB T,
    fun T ↦ isTableDPOn_dpKLUCBPolicy one_pos _ hB T,
    fun T ↦ isAdaptiveContinualPureDPOn_dpKLUCBPolicy one_pos _ hB T,
    isConsistentPolicySeq_dpIMEDPolicy one_pos one_pos one_lt_two,
    isConsistentPolicySeq_dpKLUCBPolicy one_pos one_pos one_lt_two,
    ?_, ?_⟩
  · simpa only [hsum_eq] using
      regret_upper_bound_dpIMED_limsup one_pos one_pos one_lt_two ν hopt_lt
  · simpa only [hsum_eq] using
      regret_upper_bound_dpKLUCB_limsup one_pos one_pos one_lt_two ν hopt_lt

end MainUpperBounds

end Papers.arxiv_2505_05613
