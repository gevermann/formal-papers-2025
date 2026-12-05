module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivang Garde, Jaya Prakash Champati, Arpan
   Chattopadhyay, "Minimizing Age of Detection for a Markov Source over a Lossy Channel",
   arXiv:2503.02285 (v1), https://arxiv.org/abs/2503.02285. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02285.Defs
public import PaperLib.Probability.Renewal.Reward.Basic
public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.Independence.InfinitePi

/-!
# Renewal-Reward Theorem, Proposition 1 Refutation, and Zero-Wait Rate (`arXiv:2503.02285v1`)

Formalizes the geometric cycle-sum identities, Renewal-Reward rate theorems, zero-wait sampling
frequency analysis (`main.tex:391`), and standard-Lean-axioms disproofs of Proposition 1
(`main.tex:166-188`):

1. **Finite geometric cycle sums (`main.tex:184-187`)**: `sum_one_sub_diag_pow_eq`,
   `agePenaltyCycleExpr`, `repairedAoDCycleSum`, and the exact slot-`τ` discrepancy identity
   `agePenaltyCycleExpr_sub_repairedAoDCycleSum`.
2. **Ergodic 2-state DTMC counterexample (`symmTwoStateP`)**: `IsErgodicDTMC symmTwoStateP`,
   periodic deterministic sampling policy `periodicTwoPolicy`, vanishing of literal
   `avgExpectedAoD` at `q = 1` for every policy (`tendsto_avgExpectedAoD_zero_of_q_eq_one`), and
   complete refutations `prop1_disproof_avg_aod_ne_age_penalty` (literal Eq. (5)) and
   `prop1_repaired_cost_disproof_periodic_two` (diagonal-restored `repairedAoDCost`).
3. **Renewal-Reward rate and zero-wait policy sampling frequency (`main.tex:187, 391`)**:
   `geometric_renewal_reward_rate` via
   `TauCeti.Probability.tendsto_integral_completedRenewalReward_div` on `Measure.infinitePi`, and
   exact MDP trajectory rate `zeroWaitPolicy_avgExpectedUsage_tendsto_q` showing that immediate
   resampling after successful reception attains asymptotic sampling frequency `q`.

## Main declarations

- `Papers.arxiv_2503_02285.sum_one_sub_diag_pow_eq`,
  `Papers.arxiv_2503_02285.agePenaltyCycleExpr`,
  `Papers.arxiv_2503_02285.repairedAoDCycleSum`,
  `Papers.arxiv_2503_02285.agePenaltyCycleExpr_sub_repairedAoDCycleSum`.
- `Papers.arxiv_2503_02285.symmTwoStateP`,
  `Papers.arxiv_2503_02285.isErgodicDTMC_symmTwoStateP`,
  `Papers.arxiv_2503_02285.periodicTwoPolicy`,
  `Papers.arxiv_2503_02285.tendsto_avgExpectedAoD_zero_of_q_eq_one`,
  `Papers.arxiv_2503_02285.prop1_disproof_avg_aod_ne_age_penalty`,
  `Papers.arxiv_2503_02285.prop1_repaired_cost_disproof_periodic_two`.
- `Papers.arxiv_2503_02285.geometric_renewal_reward_rate`,
  `Papers.arxiv_2503_02285.zeroWaitPolicy`,
  `Papers.arxiv_2503_02285.zeroWaitPolicy_avgExpectedUsage_eq`,
  `Papers.arxiv_2503_02285.zeroWaitPolicy_avgExpectedUsage_tendsto_q`.

## Source correspondence

Formalizes Proposition 1 (`main.tex:166-188`), the Renewal-Reward application (`main.tex:187`),
and the zero-wait policy sampling frequency statement (`main.tex:391`) of
`main.tex` (`arXiv:2503.02285v1`).

## Formalization Notes

Proposition 1 (`main.tex:166-188`) is false as stated under literal `\eqref{eqn: cost function}`
(`aodCost`) and also under diagonal-restored `repairedAoDCost`; see
`README.md#formalization-notes` and `prop1_disproof_avg_aod_ne_age_penalty` /
`prop1_repaired_cost_disproof_periodic_two`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2503_02285

/-! ### 1. Finite Geometric Cycle Sums and Diagonal-Restored Cycle Discrepancy -/

section CycleSums

/-- Closed form for the finite age-penalty sum (`main.tex:184-186`):
`∑ k ∈ Finset.range τ, (1 - p ^ k) = τ - (1 - p ^ τ) / (1 - p)` whenever `p ≠ 1`. -/
theorem sum_one_sub_diag_pow_eq (p : ℝ) (hp : p ≠ 1) (τ : ℕ) :
    ∑ k ∈ Finset.range τ, (1 - p ^ k) = (τ : ℝ) - (1 - p ^ τ) / (1 - p) := by
  have hgeom : ∑ k ∈ Finset.range τ, p ^ k = (1 - p ^ τ) / (1 - p) := by
    rw [geom_sum_eq hp]
    have hnum : p ^ τ - 1 = -(1 - p ^ τ) := by ring
    have hden : p - 1 = -(1 - p) := by ring
    rw [hnum, hden, neg_div_neg_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hgeom]

/-- Cumulative age-penalty expression over a cycle of `τ` slots (`main.tex:184-186`):
`∑ k ∈ Finset.range τ, (1 - p ^ k)`. -/
def agePenaltyCycleExpr (p : ℝ) (τ : ℕ) : ℝ :=
  ∑ k ∈ Finset.range τ, (1 - p ^ k)

lemma agePenaltyCycleExpr_def (p : ℝ) (τ : ℕ) :
    agePenaltyCycleExpr p τ = ∑ k ∈ Finset.range τ, (1 - p ^ k) :=
  (rfl)

theorem agePenaltyCycleExpr_eq_closed (p : ℝ) (hp : p ≠ 1) (τ : ℕ) :
    agePenaltyCycleExpr p τ = (τ : ℝ) - (1 - p ^ τ) / (1 - p) :=
  sum_one_sub_diag_pow_eq p hp τ

/-- Degenerate boundary `p = 1` of `agePenaltyCycleExpr`. -/
theorem agePenaltyCycleExpr_one (τ : ℕ) : agePenaltyCycleExpr 1 τ = 0 := by
  simp [agePenaltyCycleExpr_def]

/-- Cycle sum of `repairedAoDCost` across `τ` slots (`τ₂ = 1, ..., τ`) with `τ₁ = 0` and fixed
state `j` under action schedule `u : ℕ → Bool`. -/
def repairedAoDCycleSum {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (q : ℝ)
    (j : X) (u : ℕ → Bool) (τ : ℕ) : ℝ :=
  ∑ k ∈ Finset.range τ, repairedAoDCost P q (0, ⟨k + 1, Nat.succ_pos k⟩, j, j) (u k)

lemma repairedAoDCycleSum_def {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (q : ℝ)
    (j : X) (u : ℕ → Bool) (τ : ℕ) :
    repairedAoDCycleSum P q j u τ =
      ∑ k ∈ Finset.range τ, repairedAoDCost P q (0, ⟨k + 1, Nat.succ_pos k⟩, j, j) (u k) :=
  (rfl)

/-- On a `q = 1` lossless channel where the final slot `k = τ - 1` triggers a new sample
(`u k = decide (k + 1 = τ)`), the factor `(1 - q * u_{τ-1}) = 0` drops the final term
`1 - p_{jj}^{τ - 1}`, reducing the sum to `Finset.range (τ - 1)`. -/
theorem repairedAoDCycleSum_eq {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (j : X)
    {τ : ℕ} (hτ : 1 ≤ τ) :
    repairedAoDCycleSum P 1 j (fun k ↦ decide (k + 1 = τ)) τ =
      ∑ k ∈ Finset.range (τ - 1), (1 - (P j j) ^ k) := by
  have hsplit : τ = (τ - 1) + 1 := (Nat.sub_add_cancel hτ).symm
  rw [repairedAoDCycleSum_def,
    show Finset.range τ = Finset.range ((τ - 1) + 1) from congrArg Finset.range hsplit,
    Finset.sum_range_succ]
  have hlast : repairedAoDCost P 1 (0, ⟨(τ - 1) + 1, Nat.succ_pos _⟩, j, j)
      (decide ((τ - 1) + 1 = τ)) = 0 := by
    have hdec : decide ((τ - 1) + 1 = τ) = true := decide_eq_true (Nat.sub_add_cancel hτ)
    rw [hdec, repairedAoDCost_one_true]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : k + 1 < τ := by
    rw [Finset.mem_range] at hk
    omega
  have hdec : decide (k + 1 = τ) = false := decide_eq_false hlt.ne
  rw [hdec, repairedAoDCost_tau1_zero P 1 ⟨k + 1, Nat.succ_pos k⟩ j j false,
    actionCost_false, mul_zero, sub_zero, one_mul]
  rfl

theorem repairedAoDCycleSum_eq_closed {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ)
    (j : X) {τ : ℕ} (hτ : 1 ≤ τ) (hp : P j j ≠ 1) :
    repairedAoDCycleSum P 1 j (fun k ↦ decide (k + 1 = τ)) τ =
      ((τ - 1 : ℕ) : ℝ) - (1 - (P j j) ^ (τ - 1)) / (1 - P j j) := by
  rw [repairedAoDCycleSum_eq P j hτ, sum_one_sub_diag_pow_eq (P j j) hp (τ - 1)]

/-- Exact discrepancy between `agePenaltyCycleExpr` and `repairedAoDCycleSum` at `q = 1`:
the missing final-slot term `1 - p_{jj}^{τ - 1}`. -/
theorem agePenaltyCycleExpr_sub_repairedAoDCycleSum {X : Type*} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (j : X) {τ : ℕ} (hτ : 1 ≤ τ) :
    agePenaltyCycleExpr (P j j) τ -
        repairedAoDCycleSum P 1 j (fun k ↦ decide (k + 1 = τ)) τ =
      1 - (P j j) ^ (τ - 1) := by
  have hsplit : τ = (τ - 1) + 1 := (Nat.sub_add_cancel hτ).symm
  rw [agePenaltyCycleExpr_def, repairedAoDCycleSum_eq P j hτ,
    show Finset.range τ = Finset.range ((τ - 1) + 1) from congrArg Finset.range hsplit,
    Finset.sum_range_succ]
  ring

end CycleSums

/-! ### 2. Symmetric 2-State Ergodic Source Witness -/

section SymmTwoState

/-- Symmetric 2-state Markov chain transition matrix with `P i j = 1 / 2` for all `i, j : Fin 2`.
-/
def symmTwoStateP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ (1 / 2 : ℝ)

lemma symmTwoStateP_def : symmTwoStateP = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := (rfl)

@[simp, grind =]
lemma symmTwoStateP_apply (i j : Fin 2) : symmTwoStateP i j = 1 / 2 := (rfl)

theorem isStochasticMatrix_symmTwoStateP : IsStochasticMatrix symmTwoStateP :=
  ⟨fun i j ↦ by simp, fun i ↦ by simp⟩

theorem symmTwoStateP_pow_succ :
    ∀ (n : ℕ) (i j : Fin 2), (symmTwoStateP ^ (n + 1)) i j = 1 / 2
  | 0, i, j => by simp
  | n + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, symmTwoStateP_pow_succ n i 0,
      symmTwoStateP_pow_succ n i 1]
    simp
    norm_num

theorem isPrimitive_symmTwoStateP : symmTwoStateP.IsPrimitive := by
  refine ⟨fun i j ↦ by simp, 1, Nat.one_pos, fun i j ↦ ?_⟩
  simp [symmTwoStateP_pow_succ 0 i j]

theorem isIrreducible_symmTwoStateP : symmTwoStateP.IsIrreducible :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic symmTwoStateP).mp
    isPrimitive_symmTwoStateP).1

theorem isAperiodic_symmTwoStateP : symmTwoStateP.IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic symmTwoStateP).mp
    isPrimitive_symmTwoStateP).2

/-- `symmTwoStateP` satisfies `IsErgodicDTMC` (stochastic, irreducible, and aperiodic). -/
theorem isErgodicDTMC_symmTwoStateP : IsErgodicDTMC symmTwoStateP := by
  rw [isErgodicDTMC_iff]
  exact ⟨isStochasticMatrix_symmTwoStateP, isIrreducible_symmTwoStateP, isAperiodic_symmTwoStateP⟩

end SymmTwoState

/-! ### 3. Standard-Lean-Axioms Disproofs of Proposition 1 (`main.tex:166-188`) -/

section Proposition1Refutation

private lemma prefixPMF_q_one_tau1_ne_zero {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (hq₀ : (0 : ℝ) ≤ 1) (hq₁ : (1 : ℝ) ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (t : ℕ)
    (h : MDP.History (AoDState X) Bool (t + 1)) (hh : h.lastState.1 ≠ 0) :
    MDP.prefixPMF (aodStepPMF P hP 1 hq₀ hq₁) π s₀ (t + 1) h = 0 := by
  rw [MDP.prefixPMF_succ]
  rcases h with ⟨hPrev, a, x'⟩
  have hx' : x'.1 ≠ 0 := hh
  let p : MDP.History (AoDState X) Bool t × Bool × AoDState X := (hPrev, a, x')
  change ((MDP.prefixPMF (aodStepPMF P hP 1 hq₀ hq₁) π s₀ t).bind fun h₀ ↦
      (π t h₀).bind fun a' ↦
        (aodStepPMF P hP 1 hq₀ hq₁ h₀.lastState a').map fun y ↦ (h₀, a', y)) p = 0
  rw [PMF.bind_apply, tsum_eq_zero_iff]
  intro h₀
  have hzero : ((π t h₀).bind fun a' ↦
      (aodStepPMF P hP 1 hq₀ hq₁ h₀.lastState a').map fun y ↦ (h₀, a', y)) p = 0 := by
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro b
    have hmap : ((aodStepPMF P hP 1 hq₀ hq₁ h₀.lastState b).map fun y ↦ (h₀, b, y)) p = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro y
      by_cases hy : p = (h₀, b, y)
      · have hyx : x' = y := congrArg (fun z ↦ z.2.2) hy
        subst hyx
        rw [ite_eq_left hy, aodStepPMF_one_tau1_ne_zero P hP hq₀ hq₁ h₀.lastState x' b hx']
      · rw [ite_eq_right hy]
    rw [hmap, mul_zero]
  rw [hzero, mul_zero]

private lemma prob_q_one_tau1_ne_zero_succ {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (hq₀ : (0 : ℝ) ≤ 1) (hq₁ : (1 : ℝ) ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (t : ℕ) :
    (MDP.trajMeasure (aodStepPMF P hP 1 hq₀ hq₁) π s₀)
      {ω : ℕ → AoDState X × Bool | (ω (t + 1)).1.1 ≠ 0} = 0 := by
  let S : Set (MDP.History (AoDState X) Bool (t + 1)) := {h | h.lastState.1 ≠ 0}
  have hS : MeasurableSet S := .of_discrete
  have hpre : {ω : ℕ → AoDState X × Bool | (ω (t + 1)).1.1 ≠ 0} =
      MDP.trajToHistory (t + 1) ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply (MDP.measurable_trajToHistory (t + 1)) hS,
    MDP.map_trajMeasure_eq_prefixPMF, PMF.toMeasure_apply_eq_zero_iff _ hS, Set.disjoint_iff]
  intro h ⟨hsup, hmem⟩
  exact hsup (prefixPMF_q_one_tau1_ne_zero P hP hq₀ hq₁ π s₀ t h hmem)

private lemma integral_aodCost_q_one_succ {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (hq₀ : (0 : ℝ) ≤ 1) (hq₁ : (1 : ℝ) ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (t : ℕ) :
    ∫ ω, aodCost P 1 (ω (t + 1)).1 (ω (t + 1)).2 ∂
      (MDP.trajMeasure (aodStepPMF P hP 1 hq₀ hq₁) π s₀) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr
    (prob_q_one_tau1_ne_zero_succ P hP hq₀ hq₁ π s₀ t)] with ω hω
  have hzero : (ω (t + 1)).1.1 = 0 := not_not.mp hω
  rcases hpair : ω (t + 1) with ⟨⟨τ₁, τ₂, i, j⟩, u⟩
  rw [hpair] at hzero
  have hzero' : τ₁ = 0 := hzero
  subst hzero'
  exact aodCost_tau1_zero P 1 τ₂ i j u

/-- On an ideal lossless channel (`q = 1`), for **every** history-dependent policy `π` and every
initial state `s₀`, every slot `t ≥ 1` has `τ₁ = 0` almost surely, so `aodCost` at slot `t`
vanishes almost surely and `avgExpectedAoD ≤ 1 / T`. -/
theorem avgExpectedAoD_q_one_bounds {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (hq₀ : (0 : ℝ) ≤ 1) (hq₁ : (1 : ℝ) ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) {T : ℕ} (hT : 1 ≤ T) :
    0 ≤ avgExpectedAoD P hP 1 hq₀ hq₁ π s₀ T ∧
      avgExpectedAoD P hP 1 hq₀ hq₁ π s₀ T ≤ 1 / (T : ℝ) := by
  let μ := MDP.trajMeasure (aodStepPMF P hP 1 hq₀ hq₁) π s₀
  have hsum :
      ∑ t ∈ Finset.range T, ∫ ω, aodCost P 1 (ω t).1 (ω t).2 ∂μ =
        ∫ ω, aodCost P 1 (ω 0).1 (ω 0).2 ∂μ := by
    rw [Finset.sum_eq_single 0]
    · intro t _ ht
      rcases Nat.exists_eq_succ_of_ne_zero ht with ⟨k, rfl⟩
      exact integral_aodCost_q_one_succ P hP hq₀ hq₁ π s₀ k
    · intro hmem; exact absurd (Finset.mem_range.mpr hT) hmem
  have hint0 : Integrable (fun ω : ℕ → AoDState X × Bool ↦ aodCost P 1 (ω 0).1 (ω 0).2) μ := by
    refine Integrable.of_bound
      ((measurable_of_countable (fun sa : AoDState X × Bool ↦ aodCost P 1 sa.1 sa.2)).comp
        (measurable_pi_apply 0)).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (aodCost_nonneg hP hq₁ _ _)]
    exact aodCost_le_one hP hq₀ _ _
  have h0_nn : 0 ≤ ∫ ω, aodCost P 1 (ω 0).1 (ω 0).2 ∂μ :=
    integral_nonneg fun ω ↦ aodCost_nonneg hP hq₁ _ _
  have h0_le : ∫ ω, aodCost P 1 (ω 0).1 (ω 0).2 ∂μ ≤ 1 := by
    simpa [μ] using integral_mono hint0 (integrable_const (1 : ℝ))
      fun ω ↦ aodCost_le_one hP hq₀ (ω 0).1 (ω 0).2
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  rw [avgExpectedAoD_def, avgExpectedStageCost_def]
  change 0 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, aodCost P 1 (ω t).1 (ω t).2 ∂μ ∧
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, aodCost P 1 (ω t).1 (ω t).2 ∂μ ≤ 1 / (T : ℝ)
  rw [hsum]
  constructor
  · positivity
  · calc (1 / (T : ℝ)) * ∫ ω, aodCost P 1 (ω 0).1 (ω 0).2 ∂μ
        ≤ (1 / (T : ℝ)) * 1 := by gcongr
      _ = 1 / (T : ℝ) := mul_one _

/-- If `s₀.1 = 0` and `q = 1`, then `avgExpectedAoD` is identically zero at every horizon `T` for
every policy `π`. -/
theorem avgExpectedAoD_q_one_eq_zero_of_tau1_zero {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (hq₀ : (0 : ℝ) ≤ 1) (hq₁ : (1 : ℝ) ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) {s₀ : AoDState X} (hs₀ : s₀.1 = 0) (T : ℕ) :
    avgExpectedAoD P hP 1 hq₀ hq₁ π s₀ T = 0 := by
  let μ := MDP.trajMeasure (aodStepPMF P hP 1 hq₀ hq₁) π s₀
  have h0_prob : μ {ω : ℕ → AoDState X × Bool | (ω 0).1.1 ≠ 0} = 0 := by
    let S : Set (MDP.History (AoDState X) Bool 0) := {h | h.lastState.1 ≠ 0}
    have hS : MeasurableSet S := .of_discrete
    have hpre : {ω : ℕ → AoDState X × Bool | (ω 0).1.1 ≠ 0} = MDP.trajToHistory 0 ⁻¹' S := rfl
    rw [hpre, ← Measure.map_apply (MDP.measurable_trajToHistory 0) hS,
      MDP.map_trajMeasure_eq_prefixPMF, PMF.toMeasure_apply_eq_zero_iff _ hS, Set.disjoint_iff]
    intro h ⟨hsup, hmem⟩
    apply hsup
    rw [MDP.prefixPMF_zero]
    let h' : AoDState X := h
    change (PMF.pure s₀) h' = 0
    rw [PMF.pure_apply, ite_eq_right]
    intro heq
    exact hmem (by simpa [h', heq] using hs₀)
  have hAe0 : (fun ω : ℕ → AoDState X × Bool ↦ aodCost P 1 (ω 0).1 (ω 0).2) =ᵐ[μ] 0 := by
    filter_upwards [compl_mem_ae_iff.mpr h0_prob] with ω hω
    have hzero : (ω 0).1.1 = 0 := not_not.mp hω
    rcases hpair : ω 0 with ⟨⟨τ₁, τ₂, i, j⟩, u⟩
    rw [hpair] at hzero
    have hzero' : τ₁ = 0 := hzero
    subst hzero'
    exact aodCost_tau1_zero P 1 τ₂ i j u
  rw [avgExpectedAoD_def, avgExpectedStageCost_def]
  have hsum : ∑ t ∈ Finset.range T, ∫ ω, aodCost P 1 (ω t).1 (ω t).2 ∂μ = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    cases t with
    | zero => exact integral_eq_zero_of_ae hAe0
    | succ k => exact integral_aodCost_q_one_succ P hP hq₀ hq₁ π s₀ k
  change (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, aodCost P 1 (ω t).1 (ω t).2 ∂μ = 0
  rw [hsum, mul_zero]

/-- On an ideal lossless channel (`q = 1`), the long-run average of literal `aodCost` converges
to `0` for **every** history-dependent policy `π` and every initial state `s₀`. -/
theorem tendsto_avgExpectedAoD_zero_of_q_eq_one {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (hq₀ : (0 : ℝ) ≤ 1) (hq₁ : (1 : ℝ) ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) :
    Tendsto (fun T ↦ avgExpectedAoD P hP 1 hq₀ hq₁ π s₀ T) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with T hT
    exact (avgExpectedAoD_q_one_bounds P hP hq₀ hq₁ π s₀ hT).1
  · filter_upwards [eventually_ge_atTop 1] with T hT
    exact (avgExpectedAoD_q_one_bounds P hP hq₀ hq₁ π s₀ hT).2

/-- Deterministic periodic policy sampling every `τ = 2` slots (`u_t = true` on odd slots). -/
def periodicTwoPolicy {X : Type} : MDP.HistoryPolicy (AoDState X) Bool :=
  fun t _ ↦ PMF.pure (decide (t % 2 = 1))

lemma periodicTwoPolicy_def {X : Type} :
    (periodicTwoPolicy : MDP.HistoryPolicy (AoDState X) Bool) =
      fun t _ ↦ PMF.pure (decide (t % 2 = 1)) :=
  (rfl)

@[simp, grind =]
lemma periodicTwoPolicy_apply {X : Type} (t : ℕ) (h : MDP.History (AoDState X) Bool t) :
    periodicTwoPolicy t h = PMF.pure (decide (t % 2 = 1)) :=
  (rfl)

private lemma periodicTwoPolicy_action_map {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) (t : ℕ) :
    (MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) periodicTwoPolicy s₀ (t + 1)).map
        (fun h ↦ h.2.1) =
      PMF.pure (decide (t % 2 = 1)) := by
  let f₀ : MDP.History (AoDState X) Bool t × Bool × AoDState X → Bool := fun h ↦ h.2.1
  have hdef :
      (MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) periodicTwoPolicy s₀ (t + 1)).map
          (fun h ↦ h.2.1) =
        ((MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) periodicTwoPolicy s₀ t).bind fun h₀ ↦
          (periodicTwoPolicy t h₀).bind fun a ↦
            (aodStepPMF P hP q hq₀ hq₁ h₀.lastState a).map fun x' ↦ (h₀, a, x')).map f₀ :=
    rfl
  rw [hdef, PMF.map_bind]
  have hinner (h₀ : MDP.History (AoDState X) Bool t) :
      ((periodicTwoPolicy t h₀).bind fun a ↦
        (aodStepPMF P hP q hq₀ hq₁ h₀.lastState a).map fun x' ↦ (h₀, a, x')).map f₀ =
        PMF.pure (decide (t % 2 = 1)) := by
    rw [periodicTwoPolicy_apply, PMF.pure_bind, PMF.map_comp,
      show f₀ ∘ (fun x' ↦ (h₀, decide (t % 2 = 1), x')) =
        Function.const (AoDState X) (decide (t % 2 = 1)) from rfl,
      PMF.map_const]
  simp_rw [hinner, PMF.bind_const]

theorem periodicTwoPolicy_integral_actionCost {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) (t : ℕ) :
    ∫ ω, actionCost (ω t).2 ∂(MDP.trajMeasure (aodStepPMF P hP q hq₀ hq₁)
      periodicTwoPolicy s₀) = if t % 2 = 1 then 1 else 0 := by
  let μ := MDP.trajMeasure (aodStepPMF P hP q hq₀ hq₁) periodicTwoPolicy s₀
  let f : MDP.History (AoDState X) Bool (t + 1) → Bool := fun h ↦ h.2.1
  have hm : Measurable f := measurable_of_countable _
  have hlaw : μ.map (fun ω : ℕ → AoDState X × Bool ↦ (ω t).2) =
      (PMF.pure (decide (t % 2 = 1))).toMeasure := by
    have hcomp : (fun ω : ℕ → AoDState X × Bool ↦ (ω t).2) = f ∘ MDP.trajToHistory (t + 1) := rfl
    rw [hcomp, ← Measure.map_map hm (MDP.measurable_trajToHistory (t + 1)),
      MDP.map_trajMeasure_eq_prefixPMF, PMF.toMeasure_map f _ hm,
      periodicTwoPolicy_action_map P hP q hq₀ hq₁ s₀ t]
  have hstep :
      ∫ ω, actionCost (ω t).2 ∂μ =
        ∫ b : Bool, actionCost b ∂(μ.map fun ω : ℕ → AoDState X × Bool ↦ (ω t).2) := by
    symm
    exact integral_map (Measurable.aemeasurable (measurable_snd.comp (measurable_pi_apply t)))
      (measurable_of_countable actionCost).aestronglyMeasurable
  rw [hstep, hlaw, PMF.toMeasure_pure, integral_dirac, actionCost_def]
  by_cases ht : t % 2 = 1 <;> simp [ht]

theorem periodicTwoPolicy_avgExpectedUsage_tendsto {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) :
    Tendsto (fun T ↦ avgExpectedUsage P hP q hq₀ hq₁ periodicTwoPolicy s₀ T) atTop
      (𝓝 (1 / 2 : ℝ)) := by
  have hsum_step : ∀ k : ℕ,
      (∑ t ∈ Finset.range (2 * k), if t % 2 = 1 then (1 : ℝ) else 0) = (k : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h0 : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
      have h1 : (2 * k + 1) % 2 = 1 := by omega
      simp [h0, h1]
  have hbound : ∀ T : ℕ, 1 ≤ T →
      |avgExpectedUsage P hP q hq₀ hq₁ periodicTwoPolicy s₀ T - 1 / 2| ≤ 1 / (T : ℝ) := by
    intro T hT
    rw [avgExpectedUsage_def, avgExpectedStageCost_def]
    simp_rw [periodicTwoPolicy_integral_actionCost]
    have hsum_T :
        |∑ t ∈ Finset.range T, (if t % 2 = 1 then (1 : ℝ) else 0) - (T : ℝ) / 2| ≤ 1 := by
      rcases Nat.mod_two_eq_zero_or_one T with hmod | hmod
      · have hTeq : T = 2 * (T / 2) := by omega
        rw [hTeq, hsum_step]
        push_cast
        have hdiff : ((T / 2 : ℕ) : ℝ) - 2 * ((T / 2 : ℕ) : ℝ) / 2 = 0 := by ring
        rw [hdiff, abs_zero]
        norm_num
      · have hTeq : T = 2 * (T / 2) + 1 := by omega
        rw [hTeq, Finset.sum_range_succ, hsum_step]
        have hlast : (2 * (T / 2)) % 2 ≠ 1 := by omega
        rw [ite_eq_right hlast, add_zero]
        push_cast
        have hdiff : ((T / 2 : ℕ) : ℝ) - (2 * ((T / 2 : ℕ) : ℝ) + 1) / 2 = -(1 / 2) := by ring
        rw [hdiff, abs_neg]
        norm_num
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hrewrite :
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, if t % 2 = 1 then (1 : ℝ) else 0) - 1 / 2 =
          (1 / (T : ℝ)) *
            ((∑ t ∈ Finset.range T, if t % 2 = 1 then (1 : ℝ) else 0) - (T : ℝ) / 2) := by
      field_simp [hTpos.ne']
    rw [hrewrite, abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (T : ℝ)) *
          |∑ t ∈ Finset.range T, (if t % 2 = 1 then (1 : ℝ) else 0) - (T : ℝ) / 2|
        ≤ (1 / (T : ℝ)) * 1 := by gcongr
      _ = 1 / (T : ℝ) := mul_one _
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N + 1, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := le_trans (Nat.le_add_left 1 N) hT
  have h1 : 1 / (T : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
    gcongr
    exact_mod_cast hT
  exact (hbound T hT1).trans_lt (h1.trans_lt hN)

/-- **Case-2 Refutation of Proposition 1 (`main.tex:166-188`) under literal Eq. (5) (`aodCost`)**:
On the genuine ergodic 2-state chain `symmTwoStateP` with ideal channel `q = 1` and periodic
`τ = 2` sampling policy `periodicTwoPolicy` from `s₀ = (0, 1, 0, 0)`:
1. The sampling frequency converges to `1 / 2` (receptions occur deterministically every `τ = 2`
   slots).
2. The cycle-averaged age penalty `(agePenaltyCycleExpr (symmTwoStateP 0 0) 2) / 2` equals
   `1 / 4 > 0`.
3. Yet `avgExpectedAoD symmTwoStateP _ 1 _ _ periodicTwoPolicy s₀ T = 0` for every horizon `T`
   (and converges to `0` for **every** policy `π` and initial state `s'`), directly refuting the
   claim that average AoD equals average age penalty at `q = 1`. -/
theorem prop1_disproof_avg_aod_ne_age_penalty
    (m : MeasurableSpace (AoDState (Fin 2))) [MeasurableSingletonClass (AoDState (Fin 2))]
    (hq₀ : (0 : ℝ) ≤ 1) (hq₁ : (1 : ℝ) ≤ 1) :
    IsErgodicDTMC symmTwoStateP ∧
      (agePenaltyCycleExpr (symmTwoStateP 0 0) 2) / 2 = 1 / 4 ∧
      (0 : ℝ) < (agePenaltyCycleExpr (symmTwoStateP 0 0) 2) / 2 ∧
      Tendsto (fun T ↦ avgExpectedUsage symmTwoStateP isStochasticMatrix_symmTwoStateP
        1 hq₀ hq₁ periodicTwoPolicy (0, 1, 0, 0) T) atTop (𝓝 (1 / 2 : ℝ)) ∧
      (∀ T : ℕ, avgExpectedAoD symmTwoStateP isStochasticMatrix_symmTwoStateP
        1 hq₀ hq₁ periodicTwoPolicy (0, 1, 0, 0) T = 0) ∧
      (∀ (π : MDP.HistoryPolicy (AoDState (Fin 2)) Bool) (s' : AoDState (Fin 2)),
        Tendsto (fun T ↦ avgExpectedAoD symmTwoStateP isStochasticMatrix_symmTwoStateP
          1 hq₀ hq₁ π s' T) atTop (𝓝 0)) := by
  let _ := m
  have hage : (agePenaltyCycleExpr (symmTwoStateP 0 0) 2) / 2 = 1 / 4 := by
    rw [agePenaltyCycleExpr_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp
    norm_num
  refine ⟨isErgodicDTMC_symmTwoStateP, hage, by linarith, ?_, ?_, ?_⟩
  · exact periodicTwoPolicy_avgExpectedUsage_tendsto symmTwoStateP
      isStochasticMatrix_symmTwoStateP 1 hq₀ hq₁ (0, 1, 0, 0)
  · intro T
    exact avgExpectedAoD_q_one_eq_zero_of_tau1_zero symmTwoStateP
      isStochasticMatrix_symmTwoStateP hq₀ hq₁ periodicTwoPolicy (s₀ := (0, 1, 0, 0)) rfl T
  · intro π s'
    exact tendsto_avgExpectedAoD_zero_of_q_eq_one symmTwoStateP
      isStochasticMatrix_symmTwoStateP hq₀ hq₁ π s'

private lemma aodStepPMF_one_false_tau2 {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (hq₀ : (0 : ℝ) ≤ 1) (hq₁ : (1 : ℝ) ≤ 1)
    (s s' : AoDState X) (hs' : s'.2.1 ≠ s.2.1 + 1) :
    aodStepPMF P hP 1 hq₀ hq₁ s false s' = 0 := by
  classical
  have hchan : channelPMF 1 hq₀ hq₁ false = 0 := by simp
  rw [aodStepPMF_def, ite_eq_right Bool.false_ne_true, PMF.map_apply, tsum_eq_zero_iff]
  intro b
  cases b with
  | false => simp [hchan]
  | true =>
    have hne : s' ≠ (0, s.2.1 + 1, s.2.2.2, s.2.2.2) := fun h ↦ hs' (by rw [h])
    simp only [↓reduceIte, ite_eq_right hne]

private lemma aodStepPMF_one_true_tau2 {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (hq₀ : (0 : ℝ) ≤ 1) (hq₁ : (1 : ℝ) ≤ 1)
    (s s' : AoDState X) (hs' : s'.2.1 ≠ 1) :
    aodStepPMF P hP 1 hq₀ hq₁ s true s' = 0 := by
  classical
  have hchan : channelPMF 1 hq₀ hq₁ false = 0 := by simp
  rw [aodStepPMF_def, ite_eq_left rfl, PMF.bind_apply, tsum_eq_zero_iff]
  intro j'
  have hmap : ((channelPMF 1 hq₀ hq₁).map fun succ ↦
      if succ then (0, (1 : ℕ+), j', j') else (s.1 + s.2.1.val, (1 : ℕ+), s.2.2.1, j')) s' =
      0 := by
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro b
    cases b with
    | false => simp [hchan]
    | true =>
      have hne : s' ≠ (0, (1 : ℕ+), j', j') := fun h ↦ hs' (by rw [h])
      simp only [↓reduceIte, ite_eq_right hne]
  rw [hmap, mul_zero]

private lemma prefixPMF_periodicTwo_tau2_ne {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (hq₀ : (0 : ℝ) ≤ 1) (hq₁ : (1 : ℝ) ≤ 1)
    {s₀ : AoDState X} (hs₀ : s₀.2.1 = 1) :
    ∀ (t : ℕ) (h : MDP.History (AoDState X) Bool t),
      h.lastState.2.1 ≠ (if t % 2 = 0 then (1 : ℕ+) else 2) →
      MDP.prefixPMF (aodStepPMF P hP 1 hq₀ hq₁) periodicTwoPolicy s₀ t h = 0
  | 0, h, hh => by
    rw [MDP.prefixPMF_zero]
    let h' : AoDState X := h
    change (PMF.pure s₀) h' = 0
    rw [PMF.pure_apply, ite_eq_right]
    intro heq
    apply hh
    have hls : h.lastState = s₀ := by
      change h' = s₀
      exact heq
    rw [hls, hs₀]
    simp
  | t + 1, h, hh => by
    rw [MDP.prefixPMF_succ]
    rcases h with ⟨hPrev, a, x'⟩
    have hx' : x'.2.1 ≠ (if (t + 1) % 2 = 0 then (1 : ℕ+) else 2) := hh
    let p : MDP.History (AoDState X) Bool t × Bool × AoDState X := (hPrev, a, x')
    change ((MDP.prefixPMF (aodStepPMF P hP 1 hq₀ hq₁) periodicTwoPolicy s₀ t).bind fun h₀ ↦
        (periodicTwoPolicy t h₀).bind fun a' ↦
          (aodStepPMF P hP 1 hq₀ hq₁ h₀.lastState a').map fun y ↦ (h₀, a', y)) p = 0
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro h₀
    by_cases h0_eq : h₀.lastState.2.1 = (if t % 2 = 0 then (1 : ℕ+) else 2)
    · by_cases hh₀ : h₀ = hPrev
      · subst hh₀
        have hstep : ((periodicTwoPolicy t h₀).bind fun a' ↦
            (aodStepPMF P hP 1 hq₀ hq₁ h₀.lastState a').map fun y ↦ (h₀, a', y)) p = 0 := by
          rw [PMF.bind_apply, periodicTwoPolicy_apply, tsum_eq_single (decide (t % 2 = 1))]
          · simp only [PMF.pure_apply, ↓reduceIte, one_mul, PMF.map_apply]
            rw [tsum_eq_zero_iff]
            intro y
            by_cases hy : p = (h₀, decide (t % 2 = 1), y)
            · have hyx : x' = y := congrArg (fun z ↦ z.2.2) hy
              subst hyx
              rw [ite_eq_left hy]
              rcases Nat.mod_two_eq_zero_or_one t with hmod | hmod
              · have hdec : decide (t % 2 = 1) = false := decide_eq_false (by omega)
                have hnext : (t + 1) % 2 = 1 := by omega
                have hs2 : h₀.lastState.2.1 = 1 := by simpa [hmod] using h0_eq
                have h2eq : (1 : ℕ+) + 1 = 2 := rfl
                have hx2 : x'.2.1 ≠ 2 := by simpa [hnext] using hx'
                have hxne : x'.2.1 ≠ h₀.lastState.2.1 + 1 := by rwa [hs2, h2eq]
                rw [hdec]
                exact aodStepPMF_one_false_tau2 P hP hq₀ hq₁ h₀.lastState x' hxne
              · have hdec : decide (t % 2 = 1) = true := decide_eq_true hmod
                have hnext : (t + 1) % 2 = 0 := by omega
                have hxne : x'.2.1 ≠ 1 := by simpa [hnext] using hx'
                rw [hdec]
                exact aodStepPMF_one_true_tau2 P hP hq₀ hq₁ h₀.lastState x' hxne
            · rw [ite_eq_right hy]
          · intro b hb; simp [PMF.pure_apply, hb]
        rw [hstep, mul_zero]
      · have hstep : ((periodicTwoPolicy t h₀).bind fun a' ↦
            (aodStepPMF P hP 1 hq₀ hq₁ h₀.lastState a').map fun y ↦ (h₀, a', y)) p = 0 := by
          rw [PMF.bind_apply, tsum_eq_zero_iff]
          intro b
          have hmap : ((aodStepPMF P hP 1 hq₀ hq₁ h₀.lastState b).map fun y ↦
              (h₀, b, y)) p = 0 := by
            rw [PMF.map_apply, tsum_eq_zero_iff]
            intro y
            have hne : p ≠ (h₀, b, y) := fun heq ↦ hh₀ (congrArg Prod.fst heq).symm
            simp only [ite_eq_right hne]
          rw [hmap, mul_zero]
        rw [hstep, mul_zero]
    · rw [prefixPMF_periodicTwo_tau2_ne P hP hq₀ hq₁ hs₀ t h₀ h0_eq, zero_mul]

/-- **Secondary Case-2 Refutation of Proposition 1 (`main.tex:166-188`) under diagonal-restored
`repairedAoDCost`**: Even after restoring `k = i` (`repairedAoDCost`), on `symmTwoStateP` at `q = 1`
under `periodicTwoPolicy` from `s₀ = (0, 1, 0, 0)`, every even slot has `τ₂ = 1` (`1 - p^0 = 0`)
and every odd slot has `u = true` (`1 - q u = 0`), so the average of `repairedAoDCost` is `0` at
every horizon `T`, whereas the cycle-averaged age penalty is `1 / 4 ≠ 0`. -/
theorem prop1_repaired_cost_disproof_periodic_two
    (m : MeasurableSpace (AoDState (Fin 2))) [MeasurableSingletonClass (AoDState (Fin 2))]
    (hq₀ : (0 : ℝ) ≤ 1) (hq₁ : (1 : ℝ) ≤ 1) (T : ℕ) :
    avgExpectedStageCost symmTwoStateP isStochasticMatrix_symmTwoStateP 1 hq₀ hq₁
        periodicTwoPolicy (0, 1, 0, 0) (repairedAoDCost symmTwoStateP 1) T = 0 ∧
      avgExpectedStageCost symmTwoStateP isStochasticMatrix_symmTwoStateP 1 hq₀ hq₁
        periodicTwoPolicy (0, 1, 0, 0) (repairedAoDCost symmTwoStateP 1) T ≠
          (agePenaltyCycleExpr (symmTwoStateP 0 0) 2) / 2 := by
  let _ := m
  let μ := MDP.trajMeasure (aodStepPMF symmTwoStateP isStochasticMatrix_symmTwoStateP 1 hq₀ hq₁)
    periodicTwoPolicy (0, 1, 0, 0)
  have htau1 (t : ℕ) : μ {ω : ℕ → AoDState (Fin 2) × Bool | (ω t).1.1 ≠ 0} = 0 := by
    let S : Set (MDP.History (AoDState (Fin 2)) Bool t) := {h | h.lastState.1 ≠ 0}
    have hS : MeasurableSet S := .of_discrete
    have hpre : {ω : ℕ → AoDState (Fin 2) × Bool | (ω t).1.1 ≠ 0} =
        MDP.trajToHistory t ⁻¹' S := by
      ext ω
      have hlast : (MDP.trajToHistory (S := AoDState (Fin 2)) (A := Bool) t ω).lastState =
          (ω t).1 := by
        cases t <;> rfl
      simp [S, hlast]
    rw [hpre, ← Measure.map_apply (MDP.measurable_trajToHistory t) hS,
      MDP.map_trajMeasure_eq_prefixPMF, PMF.toMeasure_apply_eq_zero_iff _ hS, Set.disjoint_iff]
    intro h ⟨hsup, hmem⟩
    apply hsup
    cases t with
    | zero =>
      rw [MDP.prefixPMF_zero]
      let h' : AoDState (Fin 2) := h
      change (PMF.pure ((0 : ℕ), (1 : ℕ+), (0 : Fin 2), (0 : Fin 2))) h' = 0
      rw [PMF.pure_apply, ite_eq_right]
      intro heq
      exact hmem (by simp [h', heq])
    | succ k =>
      exact prefixPMF_q_one_tau1_ne_zero symmTwoStateP isStochasticMatrix_symmTwoStateP
        hq₀ hq₁ periodicTwoPolicy (0, 1, 0, 0) k h hmem
  have htau2 (t : ℕ) :
      μ {ω : ℕ → AoDState (Fin 2) × Bool |
          (ω t).1.2.1 ≠ (if t % 2 = 0 then (1 : ℕ+) else 2)} = 0 := by
    let S : Set (MDP.History (AoDState (Fin 2)) Bool t) :=
      {h | h.lastState.2.1 ≠ (if t % 2 = 0 then (1 : ℕ+) else 2)}
    have hS : MeasurableSet S := .of_discrete
    have hpre : {ω : ℕ → AoDState (Fin 2) × Bool |
        (ω t).1.2.1 ≠ (if t % 2 = 0 then (1 : ℕ+) else 2)} = MDP.trajToHistory t ⁻¹' S := by
      ext ω
      have hlast : (MDP.trajToHistory (S := AoDState (Fin 2)) (A := Bool) t ω).lastState =
          (ω t).1 := by
        cases t <;> rfl
      simp [S, hlast]
    rw [hpre, ← Measure.map_apply (MDP.measurable_trajToHistory t) hS,
      MDP.map_trajMeasure_eq_prefixPMF, PMF.toMeasure_apply_eq_zero_iff _ hS, Set.disjoint_iff]
    intro h ⟨hsup, hmem⟩
    exact hsup (prefixPMF_periodicTwo_tau2_ne symmTwoStateP isStochasticMatrix_symmTwoStateP
      hq₀ hq₁ rfl t h hmem)
  have hact (t : ℕ) :
      μ {ω : ℕ → AoDState (Fin 2) × Bool | (ω t).2 ≠ decide (t % 2 = 1)} = 0 := by
    let S : Set (MDP.History (AoDState (Fin 2)) Bool (t + 1)) :=
      {h | h.2.1 ≠ decide (t % 2 = 1)}
    have hS : MeasurableSet S := .of_discrete
    have hpre : {ω : ℕ → AoDState (Fin 2) × Bool | (ω t).2 ≠ decide (t % 2 = 1)} =
        MDP.trajToHistory (t + 1) ⁻¹' S := rfl
    rw [hpre, ← Measure.map_apply (MDP.measurable_trajToHistory (t + 1)) hS,
      MDP.map_trajMeasure_eq_prefixPMF, PMF.toMeasure_apply_eq_zero_iff _ hS, Set.disjoint_iff]
    intro h ⟨hsup, hmem⟩
    apply hsup
    rw [MDP.prefixPMF_succ]
    rcases h with ⟨hPrev, a, x'⟩
    have ha : a ≠ decide (t % 2 = 1) := hmem
    let p : MDP.History (AoDState (Fin 2)) Bool t × Bool × AoDState (Fin 2) := (hPrev, a, x')
    change ((MDP.prefixPMF _ periodicTwoPolicy (0, 1, 0, 0) t).bind fun h₀ ↦
        (periodicTwoPolicy t h₀).bind fun a' ↦
          (aodStepPMF _ _ 1 hq₀ hq₁ h₀.lastState a').map fun y ↦ (h₀, a', y)) p = 0
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro h₀
    have hstep : ((periodicTwoPolicy t h₀).bind fun a' ↦
        (aodStepPMF symmTwoStateP isStochasticMatrix_symmTwoStateP 1 hq₀ hq₁
          h₀.lastState a').map fun y ↦ (h₀, a', y)) p = 0 := by
      rw [PMF.bind_apply, periodicTwoPolicy_apply, tsum_eq_single (decide (t % 2 = 1))]
      · simp only [PMF.pure_apply, ↓reduceIte, one_mul, PMF.map_apply]
        rw [tsum_eq_zero_iff]
        intro y
        have hne : p ≠ (h₀, decide (t % 2 = 1), y) := fun heq ↦
          ha (congrArg (fun z ↦ z.2.1) heq)
        rw [ite_eq_right hne]
      · intro b hb; simp [PMF.pure_apply, hb]
    rw [hstep, mul_zero]
  have hAe (t : ℕ) :
      (fun ω : ℕ → AoDState (Fin 2) × Bool ↦
        repairedAoDCost symmTwoStateP 1 (ω t).1 (ω t).2) =ᵐ[μ] 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (htau1 t), compl_mem_ae_iff.mpr (htau2 t),
      compl_mem_ae_iff.mpr (hact t)] with ω h1 h2 h3
    have h1' : (ω t).1.1 = 0 := not_not.mp h1
    have h2' : (ω t).1.2.1 = if t % 2 = 0 then (1 : ℕ+) else 2 := not_not.mp h2
    have h3' : (ω t).2 = decide (t % 2 = 1) := not_not.mp h3
    rcases hpair : ω t with ⟨⟨τ₁, τ₂, i, j⟩, u⟩
    rw [hpair] at h1' h2' h3'
    have hτ1 : τ₁ = 0 := h1'
    subst hτ1
    rcases Nat.mod_two_eq_zero_or_one t with hmod | hmod
    · have hτ2 : τ₂ = 1 := by simpa [hmod] using h2'
      subst hτ2
      rw [repairedAoDCost_tau1_zero]
      simp
    · have hu : u = true := by simpa [hmod] using h3'
      subst hu
      exact repairedAoDCost_one_true symmTwoStateP (0, τ₂, i, j)
  have havg :
      avgExpectedStageCost symmTwoStateP isStochasticMatrix_symmTwoStateP 1 hq₀ hq₁
        periodicTwoPolicy (0, 1, 0, 0) (repairedAoDCost symmTwoStateP 1) T = 0 := by
    rw [avgExpectedStageCost_def]
    have hsum : ∑ t ∈ Finset.range T,
        ∫ ω, repairedAoDCost symmTwoStateP 1 (ω t).1 (ω t).2 ∂μ = 0 :=
      Finset.sum_eq_zero fun t _ ↦ integral_eq_zero_of_ae (hAe t)
    change (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, ∫ ω, repairedAoDCost symmTwoStateP 1 (ω t).1 (ω t).2 ∂μ = 0
    rw [hsum, mul_zero]
  refine ⟨havg, ?_⟩
  have hage : (agePenaltyCycleExpr (symmTwoStateP 0 0) 2) / 2 = 1 / 4 := by
    rw [agePenaltyCycleExpr_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp
    norm_num
  linarith

end Proposition1Refutation

/-! ### 4. Geometric Renewal-Reward Theorem and Zero-Wait Sampling Rate (`main.tex:187, 391`) -/

section RenewalAndZeroWait

/-- **Geometric Renewal-Reward Theorem (`main.tex:187, 391`)**:
For i.i.d. geometric cycle failure counts `ω k ~ geometricMeasure p` (`p ≠ 0`) with inter-reception
cycle durations `T k ω = ω k + 1` (each renewal requires 1 transmission request plus `ω k` failed
retransmissions under immediate resampling, or 1 reception per cycle `R k ω = 1`), the expected
completed renewal-reward rate `(∫ completedRenewalReward T R t) / t` converges to `p`. -/
theorem geometric_renewal_reward_rate (p : unitInterval) (hp : p ≠ 0) :
    let μ : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ geometricMeasure p)
    let T : ℕ → (ℕ → ℕ) → ℝ≥0 := fun k ω ↦ ((ω k + 1 : ℕ) : ℝ≥0)
    let R : ℕ → (ℕ → ℕ) → ℝ := fun _ _ ↦ 1
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, completedRenewalReward T R t ω ∂μ) / (t : ℝ)) atTop
      (𝓝 (p : ℝ)) := by
  intro μ T R
  have hT : ∀ n : ℕ, Measurable (T n) := fun n ↦
    (Measurable.of_discrete (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0))).comp (measurable_pi_apply n)
  have hR : ∀ n : ℕ, Measurable (R n) := fun _ ↦ measurable_const
  have hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) μ :=
    (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ geometricMeasure p)).comp
      (fun _ k ↦ (((k + 1 : ℕ) : ℝ≥0), (1 : ℝ))) fun _ ↦ Measurable.of_discrete
  have hzero : μ {ω | T 0 ω = 0} < 1 := by
    have hempty : {ω : ℕ → ℕ | T 0 ω = 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, T]
      exact_mod_cast Nat.succ_ne_zero (ω 0)
    rw [hempty, measure_empty]
    exact zero_lt_one
  have hidEval (n : ℕ) : IdentDistrib (fun ω : ℕ → ℕ ↦ ω n) (fun ω : ℕ → ℕ ↦ ω 0) μ μ :=
    Measure.identDistrib_eval_infinitePi (geometricMeasure p) n 0
  have hidT (n : ℕ) : IdentDistrib (T n) (T 0) μ μ :=
    (hidEval n).comp (Measurable.of_discrete (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0)))
  have hidR (n : ℕ) : IdentDistrib (R n) (R 0) μ μ :=
    (hidEval n).comp measurable_const
  have hlaw0 : Measure.map (fun ω : ℕ → ℕ ↦ ω 0) μ = geometricMeasure p :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ geometricMeasure p) 0
  have hintCast : Integrable (fun ω : ℕ → ℕ ↦ (ω 0 : ℝ)) μ :=
    (integrable_map_measure
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp
      (hlaw0.symm ▸ integrable_cast_geometricMeasure (p := p))
  have hintT : Integrable (fun ω : ℕ → ℕ ↦ (T 0 ω : ℝ)) μ := by
    have hfun : (fun ω : ℕ → ℕ ↦ (T 0 ω : ℝ)) = fun ω ↦ (ω 0 : ℝ) + 1 := by
      ext ω
      simp [T]
    rw [hfun]
    exact hintCast.add (integrable_const (1 : ℝ))
  have hintR : Integrable (R 0) μ := integrable_const (1 : ℝ)
  have hconv := tendsto_integral_completedRenewalReward_div hT hR hindep hidT hidR hzero hintT
    hintR (fun _ _ ↦ zero_le_one)
  have hmeanR : ∫ ω, R 0 ω ∂μ = 1 := by simp [R]
  have hmeanT : ∫ ω, (T 0 ω : ℝ) ∂μ = 1 / (p : ℝ) := by
    have hfun : (fun ω : ℕ → ℕ ↦ (T 0 ω : ℝ)) = fun ω ↦ (ω 0 : ℝ) + 1 := by
      ext ω; simp [T]
    have hcast_int : ∫ ω, (ω 0 : ℝ) ∂μ = (1 - (p : ℝ)) / (p : ℝ) := by
      have h1 :
          ∫ ω, (ω 0 : ℝ) ∂μ =
            ∫ k : ℕ, (k : ℝ) ∂(Measure.map (fun ω : ℕ → ℕ ↦ ω 0) μ) := by
        symm
        exact integral_map (measurable_pi_apply 0).aemeasurable
          (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable
      have h2 :
          ∫ k : ℕ, (k : ℝ) ∂(geometricMeasure p) =
            ∫ x : ℝ, x ∂((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) := by
        symm
        exact integral_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
          aestronglyMeasurable_id
      rw [h1, hlaw0, h2, integral_id_map_cast_geometricMeasure]
    have hppos : (0 : ℝ) < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
    rw [hfun, integral_add hintCast (integrable_const (1 : ℝ)), hcast_int]
    simp only [integral_const, probReal_univ, one_smul]
    field_simp [hppos.ne']
    ring
  rwa [hmeanR, hmeanT, one_div_one_div] at hconv

/-- **Zero-wait policy (`main.tex:391`)**: send a sampling request (`u = true`) immediately whenever
no prior sample is pending reception (`τ₁ = 0`), and wait (`u = false`) while an unreceived
sample continues retransmitting (`τ₁ ≠ 0`). -/
def zeroWaitPolicy {X : Type} : MDP.HistoryPolicy (AoDState X) Bool :=
  fun _ h ↦ PMF.pure (decide (h.lastState.1 = 0))

lemma zeroWaitPolicy_def {X : Type} :
    (zeroWaitPolicy : MDP.HistoryPolicy (AoDState X) Bool) =
      fun _ h ↦ PMF.pure (decide (h.lastState.1 = 0)) :=
  (rfl)

@[simp, grind =]
lemma zeroWaitPolicy_apply {X : Type} (t : ℕ) (h : MDP.History (AoDState X) Bool t) :
    zeroWaitPolicy t h = PMF.pure (decide (h.lastState.1 = 0)) :=
  (rfl)

private lemma zeroWaitPolicy_step_map {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s : AoDState X) :
    (aodStepPMF P hP q hq₀ hq₁ s (decide (s.1 = 0))).map (fun s' ↦ decide (s'.1 = 0)) =
      channelPMF q hq₀ hq₁ := by
  rw [aodStepPMF_def]
  by_cases hs : s.1 = 0
  · have hdec : decide (s.1 = 0) = true := decide_eq_true hs
    rw [hdec, ite_eq_left rfl, PMF.map_bind]
    have hfun : (fun j' : X ↦
        ((channelPMF q hq₀ hq₁).map fun succ ↦
          if succ then (0, (1 : ℕ+), j', j') else (s.1 + s.2.1.val, (1 : ℕ+), s.2.2.1, j')).map
            fun s' ↦ decide (s'.1 = 0)) = fun _ ↦ channelPMF q hq₀ hq₁ := by
      ext1 j'
      rw [PMF.map_comp]
      have hcomp : (fun s' : AoDState X ↦ decide (s'.1 = 0)) ∘
          (fun succ : Bool ↦
            if succ then (0, (1 : ℕ+), j', j')
            else (s.1 + s.2.1.val, (1 : ℕ+), s.2.2.1, j')) = id := by
        ext succ
        cases succ <;> simp
      rw [hcomp, PMF.map_id]
    rw [hfun, PMF.bind_const]
  · have hdec : decide (s.1 = 0) = false := decide_eq_false hs
    rw [hdec, ite_eq_right Bool.false_ne_true, PMF.map_comp]
    have hcomp : (fun s' : AoDState X ↦ decide (s'.1 = 0)) ∘
        (fun succ : Bool ↦
          if succ then (0, s.2.1 + 1, s.2.2.2, s.2.2.2) else (s.1, s.2.1 + 1, s.2.2.1, s.2.2.2)) =
        id := by
      ext succ
      cases succ <;> simp [hs]
    rw [hcomp, PMF.map_id]

private lemma zeroWaitPolicy_prefix_lastState_map {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) (t : ℕ) :
    (MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) zeroWaitPolicy s₀ (t + 1)).map
        (fun h ↦ decide (h.lastState.1 = 0)) =
      channelPMF q hq₀ hq₁ := by
  let f₀ : MDP.History (AoDState X) Bool t × Bool × AoDState X → Bool :=
    fun h ↦ decide (h.2.2.1 = 0)
  have hdef :
      (MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) zeroWaitPolicy s₀ (t + 1)).map
          (fun h ↦ decide (h.lastState.1 = 0)) =
        ((MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) zeroWaitPolicy s₀ t).bind fun h₀ ↦
          (zeroWaitPolicy t h₀).bind fun a ↦
            (aodStepPMF P hP q hq₀ hq₁ h₀.lastState a).map fun x' ↦ (h₀, a, x')).map f₀ :=
    rfl
  rw [hdef, PMF.map_bind]
  have hinner : ∀ h₀ : MDP.History (AoDState X) Bool t,
      ((zeroWaitPolicy t h₀).bind fun a ↦
        (aodStepPMF P hP q hq₀ hq₁ h₀.lastState a).map fun x' ↦ (h₀, a, x')).map f₀ =
        channelPMF q hq₀ hq₁ := by
    intro h₀
    rw [zeroWaitPolicy_apply, PMF.pure_bind, PMF.map_comp]
    have hcomp : f₀ ∘ (fun x' ↦ (h₀, decide (h₀.lastState.1 = 0), x')) =
        fun x' ↦ decide (x'.1 = 0) := rfl
    rw [hcomp]
    exact zeroWaitPolicy_step_map P hP q hq₀ hq₁ h₀.lastState
  simp_rw [hinner, PMF.bind_const]

private lemma zeroWaitPolicy_prefix_action_map {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) (t : ℕ) :
    (MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) zeroWaitPolicy s₀ (t + 1)).map (fun h ↦ h.2.1) =
      (MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) zeroWaitPolicy s₀ t).map
        (fun h ↦ decide (h.lastState.1 = 0)) := by
  let f₀ : MDP.History (AoDState X) Bool t × Bool × AoDState X → Bool := fun h ↦ h.2.1
  have hdef :
      (MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) zeroWaitPolicy s₀ (t + 1)).map
          (fun h ↦ h.2.1) =
        ((MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) zeroWaitPolicy s₀ t).bind fun h₀ ↦
          (zeroWaitPolicy t h₀).bind fun a ↦
            (aodStepPMF P hP q hq₀ hq₁ h₀.lastState a).map fun x' ↦ (h₀, a, x')).map f₀ :=
    rfl
  rw [hdef, PMF.map_bind, PMF.map]
  refine congrArg _ (funext fun h₀ ↦ ?_)
  rw [zeroWaitPolicy_apply, PMF.pure_bind, PMF.map_comp,
    show f₀ ∘ (fun x' ↦ (h₀, decide (h₀.lastState.1 = 0), x')) =
      Function.const (AoDState X) (decide (h₀.lastState.1 = 0)) from rfl,
    PMF.map_const]
  rfl

private lemma integral_actionCost_channelPMF (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ∫ b : Bool, actionCost b ∂(channelPMF q hq₀ hq₁).toMeasure = q := by
  rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool]
  simp only [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    channelPMF_true, channelPMF_false, ENNReal.toReal_ofReal hq₀, ENNReal.toReal_ofReal
      (sub_nonneg.mpr hq₁), actionCost_true, actionCost_false, smul_eq_mul, mul_one, mul_zero,
    add_zero]

/-- At `t = 0`, `zeroWaitPolicy` takes action `decide (s₀.1 = 0)`, and at every subsequent epoch
`t + 1` its expected usage equals the transmission success probability `q`. -/
theorem zeroWaitPolicy_integral_actionCost {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) (t : ℕ) :
    ∫ ω, actionCost (ω t).2 ∂(MDP.trajMeasure (aodStepPMF P hP q hq₀ hq₁) zeroWaitPolicy s₀) =
      match t with
      | 0 => if s₀.1 = 0 then 1 else 0
      | _ + 1 => q := by
  let μ := MDP.trajMeasure (aodStepPMF P hP q hq₀ hq₁) zeroWaitPolicy s₀
  let f : MDP.History (AoDState X) Bool (t + 1) → Bool := fun h ↦ h.2.1
  have hm : Measurable f := measurable_of_countable _
  have hlaw : μ.map (fun ω : ℕ → AoDState X × Bool ↦ (ω t).2) =
      ((MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) zeroWaitPolicy s₀ t).map
        (fun h ↦ decide (h.lastState.1 = 0))).toMeasure := by
    have hcomp : (fun ω : ℕ → AoDState X × Bool ↦ (ω t).2) = f ∘ MDP.trajToHistory (t + 1) := rfl
    rw [hcomp, ← Measure.map_map hm (MDP.measurable_trajToHistory (t + 1)),
      MDP.map_trajMeasure_eq_prefixPMF, PMF.toMeasure_map f _ hm,
      zeroWaitPolicy_prefix_action_map P hP q hq₀ hq₁ s₀ t]
  have hstep :
      ∫ ω, actionCost (ω t).2 ∂μ =
        ∫ b : Bool, actionCost b ∂(μ.map fun ω : ℕ → AoDState X × Bool ↦ (ω t).2) := by
    symm
    exact integral_map (Measurable.aemeasurable (measurable_snd.comp (measurable_pi_apply t)))
      (measurable_of_countable actionCost).aestronglyMeasurable
  rw [hstep, hlaw]
  cases t with
  | zero =>
    let g₀ : AoDState X → Bool := fun x ↦ decide (x.1 = 0)
    have hmap : (MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) zeroWaitPolicy s₀ 0).map
        (fun h ↦ decide (h.lastState.1 = 0)) = PMF.pure (decide (s₀.1 = 0)) := by
      have hdef : (MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) zeroWaitPolicy s₀ 0).map
          (fun h ↦ decide (h.lastState.1 = 0)) = (PMF.pure s₀).map g₀ := rfl
      rw [hdef]
      ext b
      rw [PMF.map_apply, tsum_eq_single s₀]
      · simp [g₀, PMF.pure_apply]
      · intro a ha
        simp [PMF.pure_apply, ha]
    rw [hmap, PMF.toMeasure_pure, integral_dirac]
    change actionCost (decide (s₀.1 = 0)) = if s₀.1 = 0 then 1 else 0
    by_cases hs : s₀.1 = 0 <;> simp [hs]
  | succ k =>
    rw [zeroWaitPolicy_prefix_lastState_map P hP q hq₀ hq₁ s₀ k]
    exact integral_actionCost_channelPMF q hq₀ hq₁

/-- Exact finite-horizon average sampling frequency of `zeroWaitPolicy` for every `T ≥ 1`. -/
theorem zeroWaitPolicy_avgExpectedUsage_eq {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) {T : ℕ} (hT : 1 ≤ T) :
    avgExpectedUsage P hP q hq₀ hq₁ zeroWaitPolicy s₀ T =
      ((if s₀.1 = 0 then (1 : ℝ) else 0) + ((T - 1 : ℕ) : ℝ) * q) / (T : ℝ) := by
  rw [avgExpectedUsage_def, avgExpectedStageCost_def]
  simp_rw [zeroWaitPolicy_integral_actionCost]
  have hTpos : 0 < T := hT
  conv_lhs =>
    arg 2
    rw [show Finset.range T = insert 0 ((Finset.range (T - 1)).image Nat.succ) by
      ext t
      cases t with
      | zero => simp [hTpos]
      | succ k => simp [Nat.lt_sub_iff_add_lt]]
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- **Zero-wait asymptotic sampling frequency (`main.tex:391`)**: under `zeroWaitPolicy`, the
expected time-averaged sampling frequency converges to the channel success probability `q` for every
ergodic/stochastic source `P` and initial state `s₀`. -/
theorem zeroWaitPolicy_avgExpectedUsage_tendsto_q {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) :
    Tendsto (fun T ↦ avgExpectedUsage P hP q hq₀ hq₁ zeroWaitPolicy s₀ T) atTop (𝓝 q) := by
  have hrewrite : ∀ᶠ T : ℕ in atTop,
      ((if s₀.1 = 0 then (1 : ℝ) else 0) - q) / (T : ℝ) + q =
        avgExpectedUsage P hP q hq₀ hq₁ zeroWaitPolicy s₀ T := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    symm
    rw [zeroWaitPolicy_avgExpectedUsage_eq P hP q hq₀ hq₁ s₀ hT, Nat.cast_sub hT]
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    field_simp [hTpos.ne']
    ring
  have hlim : Tendsto (fun T : ℕ ↦ ((if s₀.1 = 0 then (1 : ℝ) else 0) - q) / (T : ℝ) + q)
      atTop (𝓝 (0 + q)) := by
    refine (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  rw [zero_add] at hlim
  exact hlim.congr' hrewrite

end RenewalAndZeroWait

end Papers.arxiv_2503_02285

end
end
