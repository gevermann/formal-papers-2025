module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Guo, Xin Wen, "Nonstationary
   nonzero-sum Markov games under a probability criterion", arXiv:2505.10126,
   https://arxiv.org/abs/2505.10126. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10126.Model

import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Nonstationary Nonzero-Sum Markov Games: Payoffs, Markov Values, and Section 3 Setup

This module formalizes the probability criterion, Nash equilibrium, Markov continuation values,
hitting-time criterion (Assumption A and Proposition 1), criterion function class, and Bellman
operators from Sections 2 and 3 of
*Nonstationary nonzero-sum Markov games under a probability criterion* (arXiv:2505.10126) under
standard Lean axioms.

## Main declarations

- `NonstationaryMarkovGame.tauD`, `NonstationaryMarkovGame.cumRewardENNReal`,
  `NonstationaryMarkovGame.goalReachedEvent`: first passage time to `D`, accumulated rewards until
  hitting `D`, and the goal-reaching event.
- `NonstationaryMarkovGame.valueFun`, `NonstationaryMarkovGame.bestResponseValue`,
  `NonstationaryMarkovGame.IsNashEquilibrium`: probability criterion, optimal response, and
  randomized history-dependent Nash equilibrium.
- `NonstationaryMarkovGame.markovValue`, `NonstationaryMarkovGame.markovValue_eq_condProb`:
  time-`n` continuation probability under a Markov multipolicy and its conditional probability
  identity on positive-probability atoms.
- `NonstationaryMarkovGame.AssumptionA`, `NonstationaryMarkovGame.AssumptionATraj`,
  `NonstationaryMarkovGame.assumptionA_of_sum_diverge`: hitting-time assumption and Proposition 1.
- `NonstationaryMarkovGame.criterionSet`, `NonstationaryMarkovGame.stageActionOp`,
  `NonstationaryMarkovGame.stageMixedOp`: criterion class $\mathscr{U}_n^k$ and Bellman operators
  $T_{n,k}^{\bm{a}}$ and $T_{n,k}^{\bm{\phi}}$.

## Source correspondence

- `\label{sec2}` ($\tau_D$, `(\ref{tau})`, `(\ref{n-value})`, Definition 2): `tauD`, `valueFun`,
  `valueFun_of_mem_D`, `bestResponseValue`, `IsNashEquilibrium`.
- `\label{sec3}` ($\tau_D^n$, $F_n^k$, Assumption A, Proposition 1, $\mathscr{U}_n^k$,
  `(\ref{T1})`, `(\ref{T2})`): `markovValue`, `markovValue_eq_condProb`, `AssumptionA`,
  `AssumptionATraj`, `assumptionA_of_sum_diverge`, `criterionSet`, `stageActionOp`,
  `stageMixedOp`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_10126.NonstationaryMarkovGame

private lemma eq_zero_of_add_one_le_one {a : ℝ≥0∞} (h : a + 1 ≤ 1) : a = 0 := by
  rcases eq_or_ne a ⊤ with rfl | ha; · simp at h
  have h' := ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [ENNReal.toReal_add ha ENNReal.one_ne_top, ENNReal.toReal_one] at h'
  exact ((ENNReal.toReal_eq_zero_iff a).1
    (by linarith [ENNReal.toReal_nonneg (a := a)])).resolve_right ha

/-! ### 1. First passage times, probability criterion, and Nash equilibrium -/

section PayoffAndEquilibrium

variable {N : ℕ} {State : Type*} {Act : ℕ → Fin N → Type*}
  (G : NonstationaryMarkovGame N State Act)

/-- First passage time $\tau_D^n(\omega) = \inf \{ m \ge n \mid X_m(\omega) \in D \}$. -/
noncomputable def tauD (n : ℕ) (ω : G.Path) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ n ≤ m ∧ (ω m).state.1 ∈ G.D}

lemma tauD_def (n : ℕ) (ω : G.Path) :
    G.tauD n ω = sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ n ≤ m ∧ (ω m).state.1 ∈ G.D} := rfl

lemma le_tauD (n : ℕ) (ω : G.Path) : (n : ℕ∞) ≤ G.tauD n ω :=
  le_sInf fun _ ⟨_, hm_eq, hnm, _⟩ ↦ hm_eq ▸ Nat.cast_le.2 hnm

lemma tauD_le_of_mem {n m : ℕ} {ω : G.Path} (hnm : n ≤ m) (hm : (ω m).state.1 ∈ G.D) :
    G.tauD n ω ≤ (m : ℕ∞) := sInf_le ⟨m, rfl, hnm, hm⟩

lemma tauD_eq_self_of_mem {n : ℕ} {ω : G.Path} (hn : (ω n).state.1 ∈ G.D) :
    G.tauD n ω = (n : ℕ∞) := le_antisymm (G.tauD_le_of_mem le_rfl hn) (G.le_tauD n ω)

lemma tauD_eq_succ_of_notMem {n : ℕ} {ω : G.Path} (hn : (ω n).state.1 ∉ G.D) :
    G.tauD n ω = G.tauD (n + 1) ω := by
  unfold tauD; congr 1; ext k
  refine ⟨?_, fun ⟨m, hk, hnm, hm⟩ ↦ ⟨m, hk, Nat.le_of_succ_le hnm, hm⟩⟩
  rintro ⟨m, rfl, hnm, hm⟩
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · exact absurd hm hn
  · exact ⟨m, rfl, hlt, hm⟩

lemma coe_lt_tauD_iff {n t : ℕ} {ω : G.Path} :
    (t : ℕ∞) < G.tauD n ω ↔ ∀ m ∈ Finset.Icc n t, (ω m).state.1 ∉ G.D := by
  constructor
  · intro hlt m hm hD; exact not_le_of_gt hlt ((G.tauD_le_of_mem (Finset.mem_Icc.1 hm).1 hD).trans
      (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2))
  · intro hnot; refine lt_of_not_ge fun hle ↦ ?_
    obtain ⟨_, ⟨m, rfl, hnm, hm⟩, hkm⟩ := sInf_lt_iff.1
      (show G.tauD n ω < ((t + 1 : ℕ) : ℕ∞) from
        lt_of_le_of_lt hle (Nat.cast_lt.2 (Nat.lt_succ_self t)))
    exact hnot m (Finset.mem_Icc.2 ⟨hnm, Nat.lt_succ_iff.1 (Nat.cast_lt.1 hkm)⟩) hm

lemma tauD_lt_top_iff {n : ℕ} {ω : G.Path} :
    G.tauD n ω < ⊤ ↔ ∃ m : ℕ, n ≤ m ∧ (ω m).state.1 ∈ G.D :=
  ⟨fun h ↦ let ⟨_, ⟨m, rfl, hnm, hm⟩, _⟩ := sInf_lt_iff.1 h; ⟨m, hnm, hm⟩,
    fun ⟨m, hnm, hm⟩ ↦ (G.tauD_le_of_mem hnm hm).trans_lt (WithTop.coe_lt_top m)⟩

lemma tauD_eq_top_iff {n : ℕ} {ω : G.Path} :
    G.tauD n ω = ⊤ ↔ ∀ m : ℕ, n ≤ m → (ω m).state.1 ∉ G.D := by
  rw [← not_iff_not, ← ne_eq, ← lt_top_iff_ne_top, G.tauD_lt_top_iff]; push Not; rfl

lemma tauD_eq_coe_iff {n m : ℕ} {ω : G.Path} :
    G.tauD n ω = (m : ℕ∞) ↔
      n ≤ m ∧ (ω m).state.1 ∈ G.D ∧ ∀ t, n ≤ t → t < m → (ω t).state.1 ∉ G.D := by
  constructor
  · intro heq; have hnm : n ≤ m := Nat.cast_le.1 (heq ▸ G.le_tauD n ω)
    obtain ⟨_, ⟨t, rfl, hnt, ht⟩, hkm⟩ := sInf_lt_iff.1
      (show G.tauD n ω < ((m + 1 : ℕ) : ℕ∞) by rw [heq, Nat.cast_lt]; exact Nat.lt_succ_self m)
    obtain rfl : m = t := (le_antisymm (Nat.lt_succ_iff.1 (Nat.cast_lt.1 hkm))
      (Nat.cast_le.1 (heq ▸ G.tauD_le_of_mem hnt ht))).symm
    refine ⟨hnm, ht, fun s hns hsm hsD ↦ ?_⟩
    have hle : m ≤ s := Nat.cast_le.1 (heq ▸ G.tauD_le_of_mem hns hsD); omega
  · rintro ⟨hnm, hmD, hmin⟩; refine le_antisymm (G.tauD_le_of_mem hnm hmD) (le_sInf ?_)
    rintro _ ⟨t, rfl, hnt, htD⟩; rw [Nat.cast_le]; by_contra! htm; exact hmin t hnt htm htD

@[fun_prop]
lemma measurable_tauD (n : ℕ) : Measurable (G.tauD n) := by
  rw [ENat.measurable_iff]; intro m
  have hset : G.tauD n ⁻¹' {(m : ℕ∞)} =
      {ω : G.Path | n ≤ m ∧ (ω m).state.1 ∈ G.D ∧ ∀ t, n ≤ t → t < m → (ω t).state.1 ∉ G.D} := by
    ext ω; exact G.tauD_eq_coe_iff
  rw [hset]; by_cases hnm : n ≤ m
  · have heq : {ω : G.Path | n ≤ m ∧ (ω m).state.1 ∈ G.D ∧
        ∀ t, n ≤ t → t < m → (ω t).state.1 ∉ G.D} =
        {ω : G.Path | (ω m).state.1 ∈ G.D} ∩
          ⋂ t ∈ Finset.Ico n m, {ω : G.Path | (ω t).state.1 ∉ G.D} := by
      ext ω; simp [hnm, Finset.mem_Ico]
    rw [heq]
    exact MeasurableSet.inter ((measurable_pi_apply m) (MeasurableSet.of_discrete :
        MeasurableSet {p : G.StagePoint m | p.state.1 ∈ G.D}))
      (Finset.measurableSet_biInter _ fun t _ ↦ (measurable_pi_apply t)
        (MeasurableSet.of_discrete : MeasurableSet {p : G.StagePoint t | p.state.1 ∉ G.D}))
  · have heq : {ω : G.Path | n ≤ m ∧ (ω m).state.1 ∈ G.D ∧
        ∀ t, n ≤ t → t < m → (ω t).state.1 ∉ G.D} = ∅ := by ext ω; simp [hnm]
    rw [heq]; exact MeasurableSet.empty

lemma measurableSet_tauD_lt_top (n : ℕ) : MeasurableSet {ω : G.Path | G.tauD n ω < ⊤} :=
  (G.measurable_tauD n) (MeasurableSet.of_discrete : MeasurableSet {x : ℕ∞ | x < ⊤})

/-- Accumulated reward $\sum_{t=n}^{\tau_D^n - 1} r_t^k(X_t, \bm{Y}_t)$ in $[0, \infty]$. -/
noncomputable def cumRewardENNReal (k : Fin N) (n : ℕ) (ω : G.Path) : ℝ≥0∞ :=
  ∑' t : ℕ, if (n : ℕ∞) ≤ t ∧ (t : ℕ∞) < G.tauD n ω
    then ENNReal.ofReal (G.reward t k (ω t).state (ω t).action : ℝ) else 0

lemma cumRewardENNReal_def (k : Fin N) (n : ℕ) (ω : G.Path) :
    G.cumRewardENNReal k n ω = ∑' t : ℕ, if (n : ℕ∞) ≤ t ∧ (t : ℕ∞) < G.tauD n ω
      then ENNReal.ofReal (G.reward t k (ω t).state (ω t).action : ℝ) else 0 := rfl

@[fun_prop]
lemma measurable_cumRewardENNReal (k : Fin N) (n : ℕ) : Measurable (G.cumRewardENNReal k n) := by
  refine Measurable.tsum fun t ↦ ?_
  have hcond : MeasurableSet {ω : G.Path | (n : ℕ∞) ≤ t ∧ (t : ℕ∞) < G.tauD n ω} :=
    MeasurableSet.inter (MeasurableSet.const _) ((G.measurable_tauD n)
      (MeasurableSet.of_discrete : MeasurableSet {x : ℕ∞ | (t : ℕ∞) < x}))
  refine Measurable.ite hcond ?_ measurable_const
  exact (Measurable.of_discrete (f := fun p : G.StagePoint t ↦
    ENNReal.ofReal (G.reward t k p.state p.action : ℝ))).comp (measurable_pi_apply t)

lemma cumRewardENNReal_eq_zero_of_mem {k : Fin N} {n : ℕ} {ω : G.Path}
    (hn : (ω n).state.1 ∈ G.D) : G.cumRewardENNReal k n ω = 0 := by
  rw [cumRewardENNReal, G.tauD_eq_self_of_mem hn, tsum_eq_zero_iff]
  intro t; split_ifs with h
  · exact absurd (lt_of_le_of_lt h.1 h.2) (lt_irrefl _)
  · rfl

lemma cumRewardENNReal_of_tauD_eq_coe {k : Fin N} {n m : ℕ} {ω : G.Path}
    (hτ : G.tauD n ω = (m : ℕ∞)) :
    G.cumRewardENNReal k n ω =
      ENNReal.ofReal (∑ t ∈ Finset.Ico n m, (G.reward t k (ω t).state (ω t).action : ℝ)) := by
  rw [cumRewardENNReal, hτ]
  have hsum : (∑' t : ℕ, if (n : ℕ∞) ≤ t ∧ (t : ℕ∞) < (m : ℕ∞)
      then ENNReal.ofReal (G.reward t k (ω t).state (ω t).action : ℝ) else 0) =
      ∑ t ∈ Finset.Ico n m, ENNReal.ofReal (G.reward t k (ω t).state (ω t).action : ℝ) := by
    rw [tsum_eq_sum (s := Finset.Ico n m)]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_Ico] at ht; rw [ite_eq_left ⟨Nat.cast_le.2 ht.1, Nat.cast_lt.2 ht.2⟩]
    · intro t ht; rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at ht
      rw [ite_eq_right_iff]; rintro ⟨h1, h2⟩; rw [Nat.cast_le] at h1; rw [Nat.cast_lt] at h2
      rcases ht with hlt | hle <;> omega
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg]
  exact fun t _ ↦ Rat.cast_nonneg.2 (G.reward_nonneg t k (ω t).state (ω t).action)

lemma cumRewardENNReal_of_notMem_D {k : Fin N} {n : ℕ} {ω : G.Path}
    (hn : (ω n).state.1 ∉ G.D) :
    G.cumRewardENNReal k n ω =
      ENNReal.ofReal (G.reward n k (ω n).state (ω n).action : ℝ) +
        G.cumRewardENNReal k (n + 1) ω := by
  have hτ : G.tauD n ω = G.tauD (n + 1) ω := G.tauD_eq_succ_of_notMem hn
  have hlt : (n : ℕ∞) < G.tauD (n + 1) ω :=
    lt_of_lt_of_le (Nat.cast_lt.2 (Nat.lt_succ_self n)) (G.le_tauD (n + 1) ω)
  unfold cumRewardENNReal
  rw [tsum_eq_add_tsum_ite n, hτ, ite_eq_left ⟨le_rfl, hlt⟩]
  congr 1; refine tsum_congr fun t ↦ ?_
  by_cases ht : t = n
  · rw [ht, ite_eq_left rfl, eq_comm, ite_eq_right_iff]; rintro ⟨h1, _⟩
    exact absurd (Nat.cast_le.1 h1) (by omega)
  · simp only [ht, ↓reduceIte]
    have heqv : ((n : ℕ∞) ≤ t ↔ ((n + 1 : ℕ) : ℕ∞) ≤ t) := by rw [Nat.cast_le, Nat.cast_le]; omega
    simp [heqv]

/-- Event that player $k$ accumulates at least $\lambda^k$ from time $n$ until $\tau_D^n$. -/
def goalReachedEvent (k : Fin N) (n : ℕ) (lam : Fin N → ℚ) : Set G.Path :=
  {ω : G.Path | ENNReal.ofReal (lam k : ℝ) ≤ G.cumRewardENNReal k n ω}

lemma goalReachedEvent_def (k : Fin N) (n : ℕ) (lam : Fin N → ℚ) :
    G.goalReachedEvent k n lam =
      {ω : G.Path | ENNReal.ofReal (lam k : ℝ) ≤ G.cumRewardENNReal k n ω} := rfl

@[simp]
lemma mem_goalReachedEvent_iff (k : Fin N) (n : ℕ) (lam : Fin N → ℚ) (ω : G.Path) :
    ω ∈ G.goalReachedEvent k n lam ↔
      ENNReal.ofReal (lam k : ℝ) ≤ G.cumRewardENNReal k n ω := Iff.rfl

lemma measurableSet_goalReachedEvent (k : Fin N) (n : ℕ) (lam : Fin N → ℚ) :
    MeasurableSet (G.goalReachedEvent k n lam) :=
  (G.measurable_cumRewardENNReal k n) measurableSet_Ici

lemma mem_goalReachedEvent_of_goal_le_zero {k : Fin N} {n : ℕ} {lam : Fin N → ℚ}
    (hlam : lam k ≤ 0) (ω : G.Path) : ω ∈ G.goalReachedEvent k n lam := by
  simp [goalReachedEvent, ENNReal.ofReal_eq_zero.2 (Rat.cast_nonpos.2 hlam)]

lemma mem_goalReachedEvent_of_mem_D {k : Fin N} {n : ℕ} {lam : Fin N → ℚ} {ω : G.Path}
    (hn : (ω n).state.1 ∈ G.D) : ω ∈ G.goalReachedEvent k n lam ↔ lam k ≤ 0 := by
  rw [goalReachedEvent, Set.mem_ofPred_eq, G.cumRewardENNReal_eq_zero_of_mem hn,
    le_zero_iff, ENNReal.ofReal_eq_zero, Rat.cast_nonpos]

lemma mem_goalReachedEvent_of_notMem_D {k : Fin N} {n : ℕ} {lam : Fin N → ℚ} {ω : G.Path}
    (hn : (ω n).state.1 ∉ G.D) :
    ω ∈ G.goalReachedEvent k n lam ↔
      ω ∈ G.goalReachedEvent k (n + 1) (lam - G.rewardVec n (ω n).state (ω n).action) := by
  simp only [goalReachedEvent, Set.mem_ofPred_eq, G.cumRewardENNReal_of_notMem_D hn, Pi.sub_apply,
    rewardVec_apply, Rat.cast_sub]
  set r : ℝ := (G.reward n k (ω n).state (ω n).action : ℝ)
  have hr0 : 0 ≤ r := Rat.cast_nonneg.2 (G.reward_nonneg n k (ω n).state (ω n).action)
  by_cases hlr : (lam k : ℝ) ≤ r
  · exact iff_of_true ((ENNReal.ofReal_le_ofReal hlr).trans le_self_add)
      (by rw [ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 hlr)]; exact bot_le)
  · have heq : ENNReal.ofReal (lam k : ℝ) =
        ENNReal.ofReal r + ENNReal.ofReal ((lam k : ℝ) - r) := by
      rw [← ENNReal.ofReal_add hr0 (sub_nonneg.2 (lt_of_not_ge hlr).le), add_sub_cancel]
    rw [heq]; exact ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top

/-- Probability criterion $F^k(i, \bm{\lambda}, \bm{\pi})$. -/
noncomputable def valueFun [Countable State] (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ)
    (π : G.Multipolicy) : ℝ :=
  (G.diracTrajMeasure i lam π).real (G.goalReachedEvent k 0 lam)

lemma valueFun_def [Countable State] (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ)
    (π : G.Multipolicy) :
    G.valueFun k i lam π = (G.diracTrajMeasure i lam π).real (G.goalReachedEvent k 0 lam) := rfl

lemma valueFun_nonneg [Countable State] (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ)
    (π : G.Multipolicy) : 0 ≤ G.valueFun k i lam π := MeasureTheory.measureReal_nonneg

lemma valueFun_le_one [Countable State] (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ)
    (π : G.Multipolicy) : G.valueFun k i lam π ≤ 1 := MeasureTheory.measureReal_le_one

lemma valueFun_of_goal_le_zero [Countable State] (k : Fin N) (i : G.S 0) {lam : Fin N → ℚ}
    (hlam : lam k ≤ 0) (π : G.Multipolicy) : G.valueFun k i lam π = 1 := by
  have huniv : G.goalReachedEvent k 0 lam = Set.univ := by
    ext ω; simp [G.mem_goalReachedEvent_of_goal_le_zero hlam ω]
  rw [valueFun, huniv, Measure.real, measure_univ, ENNReal.toReal_one]

lemma diracTrajMeasure_stateRV_zero_eq [Countable State] (i : G.S 0) (lam : Fin N → ℚ)
    (π : G.Multipolicy) : G.diracTrajMeasure i lam π {ω | (ω 0).state = i} = 1 := by
  have h0 : G.diracTrajMeasure i lam π {ω | G.historyRV 0 ω = History.zero G i lam} = 1 := by
    rw [diracTrajMeasure_def, G.trajMeasure_historyRV_zero]; simp
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = G.diracTrajMeasure i lam π {ω | G.historyRV 0 ω = History.zero G i lam} :=
        h0.symm
    _ ≤ G.diracTrajMeasure i lam π {ω | (ω 0).state = i} :=
        measure_mono fun ω hω ↦ by
          simpa [G.historyRV_curState] using congrArg History.curState hω

lemma valueFun_of_mem_D [Countable State] (k : Fin N) {i : G.S 0} (hi : i.1 ∈ G.D)
    (lam : Fin N → ℚ) (π : G.Multipolicy) :
    G.valueFun k i lam π = if lam k ≤ 0 then 1 else 0 := by
  split_ifs with hlam
  · exact G.valueFun_of_goal_le_zero k i hlam π
  · have hdisj : Disjoint (G.goalReachedEvent k 0 lam) {ω : G.Path | (ω 0).state = i} := by
      rw [Set.disjoint_iff]; intro ω ⟨hmem, hst⟩
      exact hlam ((G.mem_goalReachedEvent_of_mem_D (by rw [hst]; exact hi)).1 hmem)
    have hsum : G.diracTrajMeasure i lam π (G.goalReachedEvent k 0 lam) +
        G.diracTrajMeasure i lam π {ω : G.Path | (ω 0).state = i} ≤ 1 := by
      rw [← measure_union hdisj ((measurable_pi_apply 0) (MeasurableSet.of_discrete :
        MeasurableSet {p : G.StagePoint 0 | p.state = i}))]
      exact prob_le_one
    rw [G.diracTrajMeasure_stateRV_zero_eq i lam π] at hsum
    rw [valueFun, Measure.real, eq_zero_of_add_one_le_one hsum, ENNReal.toReal_zero]

/-- Optimal response function $F_*^k(i, \bm{\lambda}, \bm{\pi}^{-k})$. -/
noncomputable def bestResponseValue [Countable State] (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ)
    (π : G.Multipolicy) : ℝ :=
  ⨆ π' : G.Policy k, G.valueFun k i lam (G.updateMultipolicy π k π')

lemma bestResponseValue_def [Countable State] (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ)
    (π : G.Multipolicy) :
    G.bestResponseValue k i lam π =
      ⨆ π' : G.Policy k, G.valueFun k i lam (G.updateMultipolicy π k π') := rfl

lemma valueFun_le_bestResponseValue [Countable State] (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ)
    (π : G.Multipolicy) : G.valueFun k i lam π ≤ G.bestResponseValue k i lam π := by
  have hupd : G.updateMultipolicy π k (π k) = π := Function.update_eq_self k π
  calc G.valueFun k i lam π = G.valueFun k i lam (G.updateMultipolicy π k (π k)) := by rw [hupd]
    _ ≤ G.bestResponseValue k i lam π :=
        le_ciSup (f := fun π' ↦ G.valueFun k i lam (G.updateMultipolicy π k π'))
          ⟨1, by rintro _ ⟨_, rfl⟩; exact G.valueFun_le_one _ _ _ _⟩ (π k)

lemma bestResponseValue_nonneg [Countable State] (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ)
    (π : G.Multipolicy) : 0 ≤ G.bestResponseValue k i lam π :=
  (G.valueFun_nonneg k i lam π).trans (G.valueFun_le_bestResponseValue k i lam π)

lemma bestResponseValue_le_one [Countable State] (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ)
    (π : G.Multipolicy) : G.bestResponseValue k i lam π ≤ 1 :=
  ciSup_le fun _ ↦ G.valueFun_le_one k i lam _

lemma bestResponseValue_update_self [Countable State] (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ)
    (π : G.Multipolicy) (π' : G.Policy k) :
    G.bestResponseValue k i lam (G.updateMultipolicy π k π') = G.bestResponseValue k i lam π := by
  simp [bestResponseValue, updateMultipolicy_def, Function.update_idem]

/-- Nash equilibrium in randomized history-dependent multipolicies $\bm{\Pi}$. -/
def IsNashEquilibrium [Countable State] (π : G.Multipolicy) : Prop :=
  ∀ (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ),
    G.valueFun k i lam π = G.bestResponseValue k i lam π

lemma isNashEquilibrium_iff_forall_le [Countable State] (π : G.Multipolicy) :
    G.IsNashEquilibrium π ↔
      ∀ (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ) (π' : G.Policy k),
        G.valueFun k i lam (G.updateMultipolicy π k π') ≤ G.valueFun k i lam π := by
  constructor
  · intro h k i lam π'; rw [h k i lam]
    exact le_ciSup (f := fun π'' ↦ G.valueFun k i lam (G.updateMultipolicy π k π''))
      ⟨1, by rintro _ ⟨_, rfl⟩; exact G.valueFun_le_one _ _ _ _⟩ π'
  · intro h k i lam
    exact le_antisymm (G.valueFun_le_bestResponseValue k i lam π) (ciSup_le (h k i lam))

end PayoffAndEquilibrium

/-! ### 2. Section 3 setup: Markov continuation values, Assumption A, Proposition 1, and Bellman
operators -/

section Section3Setup

variable {N : ℕ} {State : Type*} {Act : ℕ → Fin N → Type*}
  (G : NonstationaryMarkovGame N State Act)

/-- Canonical prefix on $\mathrm{Iic}\,n$ ending at $(i, \bm{\lambda}, \bm{a})$. -/
noncomputable def defaultPrefix (n : ℕ) (i : G.S n) (lam : Fin N → ℚ) (a : G.JointAction n i) :
    (m : Finset.Iic n) → G.StagePoint m.1 :=
  fun m ↦ if hm : m.1 < n then Classical.arbitrary (G.StagePoint m.1)
    else G.castStagePoint (le_antisymm (Finset.mem_Iic.1 m.2) (not_lt.1 hm)).symm ⟨i, lam, a⟩

@[simp]
lemma defaultPrefix_apply_last (n : ℕ) (i : G.S n) (lam : Fin N → ℚ) (a : G.JointAction n i) :
    G.defaultPrefix n i lam a ⟨n, Finset.mem_Iic.2 le_rfl⟩ = ⟨i, lam, a⟩ := by
  simp [defaultPrefix]

/-- Time-$n$ trajectory measure starting from $(X_n, \bm{\Lambda}_n) = (i, \bm{\lambda})$. -/
noncomputable def markovStartMeasure [Countable State] (n : ℕ) (i : G.S n) (lam : Fin N → ℚ)
    (φ : G.MarkovMultipolicy) : Measure G.Path :=
  (Kernel.traj (G.stepKernel (G.markovToMultipolicy φ)) n) ∘ₘ
    ((ProbabilityTheory.prodPMF fun k ↦ φ k n i lam).map (G.defaultPrefix n i lam)).toMeasure

lemma markovStartMeasure_def [Countable State] (n : ℕ) (i : G.S n) (lam : Fin N → ℚ)
    (φ : G.MarkovMultipolicy) :
    G.markovStartMeasure n i lam φ =
      (Kernel.traj (G.stepKernel (G.markovToMultipolicy φ)) n) ∘ₘ
        ((ProbabilityTheory.prodPMF fun k ↦ φ k n i lam).map (G.defaultPrefix n i lam)).toMeasure :=
  rfl

instance instIsProbabilityMeasureMarkovStartMeasure [Countable State] (n : ℕ) (i : G.S n)
    (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) :
    IsProbabilityMeasure (G.markovStartMeasure n i lam φ) := by
  unfold markovStartMeasure; infer_instance

/-- Continuation probability $F_n^k(i, \bm{\lambda}, \bm{\phi})$ from time $n$ onwards. -/
noncomputable def markovValue [Countable State] (k : Fin N) (n : ℕ) (i : G.S n) (lam : Fin N → ℚ)
    (φ : G.MarkovMultipolicy) : ℝ :=
  (G.markovStartMeasure n i lam φ).real (G.goalReachedEvent k n lam)

lemma markovValue_def [Countable State] (k : Fin N) (n : ℕ) (i : G.S n) (lam : Fin N → ℚ)
    (φ : G.MarkovMultipolicy) :
    G.markovValue k n i lam φ =
      (G.markovStartMeasure n i lam φ).real (G.goalReachedEvent k n lam) := rfl

lemma markovValue_nonneg [Countable State] (k : Fin N) (n : ℕ) (i : G.S n) (lam : Fin N → ℚ)
    (φ : G.MarkovMultipolicy) : 0 ≤ G.markovValue k n i lam φ := MeasureTheory.measureReal_nonneg

lemma markovValue_le_one [Countable State] (k : Fin N) (n : ℕ) (i : G.S n) (lam : Fin N → ℚ)
    (φ : G.MarkovMultipolicy) : G.markovValue k n i lam φ ≤ 1 := MeasureTheory.measureReal_le_one

lemma markovValue_of_goal_le_zero [Countable State] (k : Fin N) (n : ℕ) (i : G.S n)
    {lam : Fin N → ℚ} (hlam : lam k ≤ 0) (φ : G.MarkovMultipolicy) :
    G.markovValue k n i lam φ = 1 := by
  have huniv : G.goalReachedEvent k n lam = Set.univ := by
    ext ω; simp [G.mem_goalReachedEvent_of_goal_le_zero hlam ω]
  rw [markovValue, huniv, Measure.real, measure_univ, ENNReal.toReal_one]

lemma markovValue_zero [Countable State] (k : Fin N) (i : G.S 0) (lam : Fin N → ℚ)
    (φ : G.MarkovMultipolicy) :
    G.markovValue k 0 i lam φ = G.valueFun k i lam (G.markovToMultipolicy φ) := by
  let π := G.markovToMultipolicy φ
  have hmark : G.markovStartMeasure 0 i lam φ = G.diracTrajMeasure i lam π := by
    rw [markovStartMeasure_def, diracTrajMeasure_def, trajMeasure_def]
    unfold Kernel.trajMeasure; congr 1
    rw [PMF.toMeasure_map _ _ (MeasurableEquiv.piUnique _).symm.measurable, initStagePMF_def,
      PMF.pure_bind, PMF.map_comp]
    dsimp only
    refine congrArg PMF.toMeasure
      (congrArg (PMF.map · (ProbabilityTheory.prodPMF fun k ↦ φ k 0 i lam)) ?_)
    funext a; funext ⟨m, hm⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 hm)
    change G.defaultPrefix 0 i lam a ⟨0, hm⟩ =
      (MeasurableEquiv.piUnique fun j : Finset.Iic 0 ↦ G.StagePoint j.1).symm
        ⟨i, lam, a⟩ ⟨0, hm⟩
    rw [defaultPrefix, dite_eq_right (Nat.not_lt_zero 0), castStagePoint_rfl]
    have hheq : ∀ (j₁ j₂ : Finset.Iic 0) (f : ∀ j : Finset.Iic 0, G.StagePoint j.1),
        j₁ = j₂ → HEq (f j₁) (f j₂) := fun j₁ j₂ f h ↦ by subst h; rfl
    refine eq_of_heq ((heq_of_eq ((MeasurableEquiv.piUnique
      fun j : Finset.Iic 0 ↦ G.StagePoint j.1).apply_symm_apply ⟨i, lam, a⟩).symm).trans
      (hheq default ⟨0, hm⟩ ((MeasurableEquiv.piUnique
        fun j : Finset.Iic 0 ↦ G.StagePoint j.1).symm ⟨i, lam, a⟩) (Subsingleton.elim _ _)))
  rw [markovValue, valueFun, hmark]

lemma markovValue_of_mem_D [Countable State] (k : Fin N) (n : ℕ) {i : G.S n}
    (hi : i.1 ∈ G.D) (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) :
    G.markovValue k n i lam φ = if lam k ≤ 0 then 1 else 0 := by
  split_ifs with hlam
  · exact G.markovValue_of_goal_le_zero k n i hlam φ
  · have hmS : MeasurableSet {ω : G.Path | (ω n).state = i} := (measurable_pi_apply n)
      (MeasurableSet.of_discrete : MeasurableSet {p : G.StagePoint n | p.state = i})
    have hprob1 : G.markovStartMeasure n i lam φ {ω : G.Path | (ω n).state = i} = 1 := by
      rw [markovStartMeasure, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
        Measure.bind_apply hmS (Kernel.traj _ n).aemeasurable,
        lintegral_map (Kernel.measurable_coe _ hmS) Measurable.of_discrete, lintegral_fintype]
      have hterm : ∀ a : G.JointAction n i,
          Kernel.traj (G.stepKernel (G.markovToMultipolicy φ)) n (G.defaultPrefix n i lam a)
            {ω | (ω n).state = i} = 1 := fun a ↦
        le_antisymm prob_le_one (by
          have h1 : Kernel.traj (G.stepKernel (G.markovToMultipolicy φ)) n
              (G.defaultPrefix n i lam a) {ω | Preorder.frestrictLe n ω =
                G.defaultPrefix n i lam a} = 1 :=
            G.traj_frestrictLe_eq_one (G.markovToMultipolicy φ) n (G.defaultPrefix n i lam a)
          exact h1.symm.trans_le (measure_mono fun ω hω ↦ by
            simpa [Preorder.frestrictLe_apply] using
              congrArg StagePoint.state (congrFun hω ⟨n, Finset.mem_Iic.2 le_rfl⟩)))
      simp_rw [hterm, one_mul, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
      have hts := (ProbabilityTheory.prodPMF fun k ↦ φ k n i lam).tsum_coe
      rw [tsum_fintype] at hts; exact hts
    have hdisj : Disjoint (G.goalReachedEvent k n lam) {ω : G.Path | (ω n).state = i} := by
      rw [Set.disjoint_iff]; intro ω ⟨hmem, hst⟩
      exact hlam ((G.mem_goalReachedEvent_of_mem_D (by rw [hst]; exact hi)).1 hmem)
    have hsum : G.markovStartMeasure n i lam φ (G.goalReachedEvent k n lam) +
        G.markovStartMeasure n i lam φ {ω : G.Path | (ω n).state = i} ≤ 1 := by
      rw [← measure_union hdisj hmS]; exact prob_le_one
    rw [hprob1] at hsum
    rw [markovValue, Measure.real, eq_zero_of_add_one_le_one hsum, ENNReal.toReal_zero]

private def tailFrom (n : ℕ) (ω : G.Path) : (m : ℕ) → G.StagePoint (n + m) := fun m ↦ ω (n + m)

private lemma measurable_tailFrom (n : ℕ) : Measurable (G.tailFrom n) :=
  Measurable.of_eval fun m ↦ measurable_pi_apply (n + m)

private noncomputable def padTailPath (n : ℕ) (ψ : (m : ℕ) → G.StagePoint (n + m)) : G.Path :=
  fun t ↦ if ht : t < n then Classical.arbitrary (G.StagePoint t)
    else G.castStagePoint (Nat.add_sub_cancel' (not_lt.1 ht)) (ψ (t - n))

private lemma measurable_padTailPath (n : ℕ) : Measurable (G.padTailPath n) := by
  refine Measurable.of_eval fun t ↦ ?_
  by_cases ht : t < n
  · simp [padTailPath, ht, measurable_const]
  · simp only [padTailPath, ht, ↓reduceDIte]
    exact (Measurable.of_discrete (f := fun p : G.StagePoint (n + (t - n)) ↦
      G.castStagePoint (Nat.add_sub_cancel' (not_lt.1 ht)) p)).comp (measurable_pi_apply (t - n))

private lemma padTailPath_tailFrom_ge (n : ℕ) (ω : G.Path) {t : ℕ} (ht : n ≤ t) :
    G.padTailPath n (G.tailFrom n ω) t = ω t := by
  rw [padTailPath, dite_eq_right (not_lt.2 ht), tailFrom, castStagePoint_apply]

private def shiftRestrict (n m : ℕ) (p : (t : Finset.Iic (n + m)) → G.StagePoint t.1) :
    (j : Finset.Iic m) → G.StagePoint (n + j.1) :=
  fun j ↦ p ⟨n + j.1, Finset.mem_Iic.2 (Nat.add_le_add_left (Finset.mem_Iic.1 j.2) n)⟩

private noncomputable def padTailPrefix (n m : ℕ)
    (u : (j : Finset.Iic m) → G.StagePoint (n + j.1)) :
    (t : Finset.Iic (n + m)) → G.StagePoint t.1 :=
  fun t ↦ if ht : t.1 < n then Classical.arbitrary (G.StagePoint t.1)
    else G.castStagePoint (Nat.add_sub_cancel' (not_lt.1 ht))
      (u ⟨t.1 - n, Finset.mem_Iic.2
        (Nat.sub_le_of_le_add ((Finset.mem_Iic.1 t.2).trans_eq (Nat.add_comm n m)))⟩)

private def extendTailStep (n m : ℕ) (u : (j : Finset.Iic m) → G.StagePoint (n + j.1))
    (q : G.StagePoint (n + m + 1)) : (j : Finset.Iic (m + 1)) → G.StagePoint (n + j.1) :=
  fun j ↦ if hj : j.1 < m + 1 then u ⟨j.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 hj)⟩
    else G.castStagePoint (by
      have hjm := (le_antisymm (Finset.mem_Iic.1 j.2) (not_lt.1 hj)).symm; omega) q

private lemma stepPMF_markov_eq (φ : G.MarkovMultipolicy) (t : ℕ)
    (x y : (m : Finset.Iic t) → G.StagePoint m.1)
    (hxy : x ⟨t, Finset.mem_Iic.2 le_rfl⟩ = y ⟨t, Finset.mem_Iic.2 le_rfl⟩) :
    G.stepPMF (G.markovToMultipolicy φ) t x = G.stepPMF (G.markovToMultipolicy φ) t y := by
  ext q; rw [G.stepPMF_apply, G.stepPMF_apply]
  simp only [markovToMultipolicy_apply, markovToPolicy_apply]
  exact congrArg (fun p : G.StagePoint t ↦
    if q.goal = p.goal - G.rewardVec t p.state p.action then
      G.trans t p.state p.action q.state * ∏ k : Fin N, φ k (t + 1) q.state q.goal (q.action k)
    else 0) hxy

private lemma castStagePoint_heq {a b : ℕ} (h : a = b) (p : G.StagePoint a) :
    HEq (G.castStagePoint h p) p := by cases h; rfl

private lemma padTailPrefix_shiftRestrict_last (n m : ℕ)
    (a : (t : Finset.Iic (n + m)) → G.StagePoint t.1) :
    G.padTailPrefix n m (G.shiftRestrict n m a) ⟨n + m, Finset.mem_Iic.2 le_rfl⟩ =
      a ⟨n + m, Finset.mem_Iic.2 le_rfl⟩ := by
  apply eq_of_heq
  rw [padTailPrefix, dite_eq_right (Nat.not_lt.2 (Nat.le_add_right n m))]
  refine (G.castStagePoint_heq _ _).trans ?_
  dsimp only [shiftRestrict]
  have harg : ∀ {t₁ t₂ : Finset.Iic (n + m)}, t₁ = t₂ → HEq (a t₁) (a t₂) := by
    rintro t _ rfl; rfl
  exact harg (Subtype.ext (by simp))

private lemma partialTraj_succ_self_eq_map [Countable State] (π : G.Multipolicy) (n : ℕ)
    (x : (m : Finset.Iic n) → G.StagePoint m.1) :
    Kernel.partialTraj (G.stepKernel π) n (n + 1) x =
      (G.stepKernel π n x).map
        (fun q ↦ IicProdIoc n (n + 1) (x, MeasurableEquiv.piSingleton n q)) := by
  rw [Kernel.partialTraj_succ_self, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.map_apply _ (by fun_prop), Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma partialTraj_add_succ [Countable State] (π : G.Multipolicy) (n m : ℕ) :
    Kernel.partialTraj (G.stepKernel π) n (n + (m + 1)) =
      (Kernel.partialTraj (G.stepKernel π) (n + m) (n + m + 1)).comp
        (Kernel.partialTraj (G.stepKernel π) n (n + m)) :=
  (Kernel.partialTraj_comp_partialTraj (κ := G.stepKernel π) (Nat.le_add_right n m)
    (Nat.le_succ (n + m))).symm

private lemma map_partialTraj_shiftRestrict [Countable State] (φ : G.MarkovMultipolicy)
    (n m : ℕ) (x y : (t : Finset.Iic n) → G.StagePoint t.1)
    (hxy : x ⟨n, Finset.mem_Iic.2 le_rfl⟩ = y ⟨n, Finset.mem_Iic.2 le_rfl⟩) :
    (Kernel.partialTraj (G.stepKernel (G.markovToMultipolicy φ)) n (n + m) x).map
        (G.shiftRestrict n m) =
      (Kernel.partialTraj (G.stepKernel (G.markovToMultipolicy φ)) n (n + m) y).map
        (G.shiftRestrict n m) := by
  let κ := G.stepKernel (G.markovToMultipolicy φ)
  induction m with
  | zero =>
    change (Kernel.partialTraj κ n n x).map (G.shiftRestrict n 0) =
      (Kernel.partialTraj κ n n y).map (G.shiftRestrict n 0)
    rw [Kernel.partialTraj_self, Kernel.id_apply, Kernel.id_apply,
      Measure.map_dirac' (Measurable.of_discrete), Measure.map_dirac' (Measurable.of_discrete)]
    congr 1; funext ⟨j, hj⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 hj); exact hxy
  | succ m ih =>
    have hsucc : ∀ z : (t : Finset.Iic n) → G.StagePoint t.1,
        (Kernel.partialTraj κ n (n + (m + 1)) z).map (G.shiftRestrict n (m + 1)) =
          ((Kernel.partialTraj κ n (n + m) z).map (G.shiftRestrict n m)).bind fun u ↦
            (κ (n + m) (G.padTailPrefix n m u)).map (G.extendTailStep n m u) := by
      intro z
      rw [G.partialTraj_add_succ (G.markovToMultipolicy φ) n m, Kernel.comp_apply,
        Measure.map_bind (Kernel.partialTraj κ (n + m) (n + m + 1)).aemeasurable
          (Measurable.of_discrete).aemeasurable]
      have hbind : (fun a : (t : Finset.Iic (n + m)) → G.StagePoint t.1 ↦
          (Kernel.partialTraj κ (n + m) (n + m + 1) a).map (G.shiftRestrict n (m + 1))) =
          (fun u ↦ (κ (n + m) (G.padTailPrefix n m u)).map (G.extendTailStep n m u)) ∘
            G.shiftRestrict n m := by
        funext a
        have hk_eq : κ (n + m) a = κ (n + m) (G.padTailPrefix n m (G.shiftRestrict n m a)) := by
          simp only [κ, stepKernel_apply]
          exact congrArg PMF.toMeasure (G.stepPMF_markov_eq φ (n + m) _ _
            (G.padTailPrefix_shiftRestrict_last n m a).symm)
        rw [G.partialTraj_succ_self_eq_map _ (n + m) a,
          Measure.map_map (Measurable.of_discrete) (Measurable.of_discrete), hk_eq]
        congr 1; funext q; funext ⟨j, hj⟩
        simp only [Function.comp_apply, shiftRestrict, extendTailStep, IicProdIoc_def]
        by_cases hjm : j < m + 1
        · simp [hjm, show n + j ≤ n + m by omega]
        · obtain rfl : m + 1 = j := by have := Finset.mem_Iic.1 hj; omega
          apply eq_of_heq
          simp only [show ¬ n + (m + 1) ≤ n + m by omega, ↓reduceDIte,
            MeasurableEquiv.piSingleton, show ¬ m + 1 < m + 1 by omega]
          exact HEq.trans (b := q) (cast_heq (by rw [Nat.add_assoc]) q)
            (G.castStagePoint_heq _ q).symm
      rw [hbind]
      symm
      exact Measure.bind_map (Measurable.of_discrete).aemeasurable
        (Measurable.of_discrete).aemeasurable
    rw [hsucc x, hsucc y, ih]

private lemma map_traj_tailFrom_eq [Countable State] (φ : G.MarkovMultipolicy) (n : ℕ)
    (x y : (t : Finset.Iic n) → G.StagePoint t.1)
    (hxy : x ⟨n, Finset.mem_Iic.2 le_rfl⟩ = y ⟨n, Finset.mem_Iic.2 le_rfl⟩) :
    (Kernel.traj (G.stepKernel (G.markovToMultipolicy φ)) n x).map (G.tailFrom n) =
      (Kernel.traj (G.stepKernel (G.markovToMultipolicy φ)) n y).map (G.tailFrom n) := by
  let κ := G.stepKernel (G.markovToMultipolicy φ)
  let α : ℕ → Type _ := fun j ↦ G.StagePoint (n + j)
  let ν₁ : Measure ((j : ℕ) → α j) := (Kernel.traj κ n x).map (G.tailFrom n)
  let ν₂ : Measure ((j : ℕ) → α j) := (Kernel.traj κ n y).map (G.tailFrom n)
  have hmarg : ∀ m : ℕ, ν₁.map (Preorder.frestrictLe m) = ν₂.map (Preorder.frestrictLe m) := by
    intro m; have hcomp : ∀ z : (t : Finset.Iic n) → G.StagePoint t.1,
        ((Kernel.traj κ n z).map (G.tailFrom n)).map (Preorder.frestrictLe m) =
          (Kernel.partialTraj κ n (n + m) z).map (G.shiftRestrict n m) := by
      intro z; rw [Measure.map_map (Preorder.measurable_frestrictLe m) (G.measurable_tailFrom n)]
      have hfac : Preorder.frestrictLe m ∘ G.tailFrom n =
          G.shiftRestrict n m ∘ Preorder.frestrictLe (n + m) := rfl
      rw [hfac, ← Measure.map_map (Measurable.of_discrete)
          (Preorder.measurable_frestrictLe (n + m)),
        ← Kernel.map_apply _ (Preorder.measurable_frestrictLe (n + m)), Kernel.traj_map_frestrictLe]
    rw [hcomp x, hcomp y]; exact G.map_partialTraj_shiftRestrict φ n m x y hxy
  let μfam : (m : ℕ) → Measure ((j : Finset.Iic m) → α j.1) :=
    fun m ↦ ν₁.map (Preorder.frestrictLe m)
  have _ : ∀ m : ℕ, IsFiniteMeasure (μfam m) := fun m ↦ by dsimp only [μfam]; infer_instance
  let P := MeasureTheory.inducedFamily (X := α) μfam
  have hfam : ∀ a b : ℕ, ∀ hab : a ≤ b, (μfam b).map (Preorder.frestrictLe₂ hab) = μfam a := by
    intro a b hab
    change (ν₁.map (Preorder.frestrictLe b)).map (Preorder.frestrictLe₂ hab) =
      ν₁.map (Preorder.frestrictLe a)
    rw [Measure.map_map (Preorder.measurable_frestrictLe₂ hab) (Preorder.measurable_frestrictLe b),
      Preorder.frestrictLe₂_comp_frestrictLe]
  have hP : MeasureTheory.IsProjectiveMeasureFamily P :=
    MeasureTheory.isProjectiveMeasureFamily_inducedFamily μfam hfam
  have _ : ∀ I : Finset ℕ, IsFiniteMeasure (P I) := fun I ↦ by
    dsimp only [P, MeasureTheory.inducedFamily]; infer_instance
  have hlim₁ := (MeasureTheory.isProjectiveLimit_nat_iff hP ν₁).mpr fun m ↦ by
    dsimp only [P]; rw [MeasureTheory.inducedFamily_Iic]
  have hlim₂ := (MeasureTheory.isProjectiveLimit_nat_iff hP ν₂).mpr fun m ↦ by
    dsimp only [P]; rw [MeasureTheory.inducedFamily_Iic]; exact (hmarg m).symm
  exact hlim₁.unique hlim₂

private lemma goalReachedEvent_eq_preimage_tailFrom (k : Fin N) (n : ℕ)
    (lam : Fin N → ℚ) :
    ∃ E' : Set ((m : ℕ) → G.StagePoint (n + m)),
      MeasurableSet E' ∧ G.goalReachedEvent k n lam = G.tailFrom n ⁻¹' E' := by
  refine ⟨G.padTailPath n ⁻¹' G.goalReachedEvent k n lam,
    (G.measurableSet_goalReachedEvent k n lam).preimage (G.measurable_padTailPath n), ?_⟩
  have hcongr : ∀ ω₁ ω₂ : G.Path, (∀ t ≥ n, ω₁ t = ω₂ t) →
      (ω₁ ∈ G.goalReachedEvent k n lam ↔ ω₂ ∈ G.goalReachedEvent k n lam) := by
    intro ω₁ ω₂ hEq
    have htau : G.tauD n ω₁ = G.tauD n ω₂ := by
      unfold tauD; congr 1; ext c; constructor
      · rintro ⟨m, rfl, hnm, hm⟩; exact ⟨m, rfl, hnm, by rw [← hEq m hnm]; exact hm⟩
      · rintro ⟨m, rfl, hnm, hm⟩; exact ⟨m, rfl, hnm, by rw [hEq m hnm]; exact hm⟩
    have hrew : G.cumRewardENNReal k n ω₁ = G.cumRewardENNReal k n ω₂ := by
      unfold cumRewardENNReal; rw [htau]; refine tsum_congr fun t ↦ ?_
      by_cases hnt : (n : ℕ∞) ≤ t
      · rw [hEq t (Nat.cast_le.1 hnt)]
      · simp [hnt]
    simp only [goalReachedEvent, Set.mem_ofPred_eq, hrew]
  ext ω; exact hcongr ω (G.padTailPath n (G.tailFrom n ω))
    fun t ht ↦ (G.padTailPath_tailFrom_ge n ω ht).symm

/-- On every positive-probability $(X_n = i, \bm{\Lambda}_n = \bm{\lambda})$ atom, $F_n^k(i,
\bm{\lambda}, \bm{\phi})$ equals the conditional probability of reaching $\lambda^k$ from time
$n$ onwards. -/
theorem markovValue_eq_condProb [Countable State] (γ : PMF (G.S 0 × (Fin N → ℚ)))
    (φ : G.MarkovMultipolicy) (k : Fin N) (n : ℕ) (i : G.S n) (lam : Fin N → ℚ)
    (hpos : 0 < (G.trajMeasure γ (G.markovToMultipolicy φ)).real
      {ω | G.stateRV n ω = i ∧ G.goalRV n ω = lam}) :
    G.markovValue k n i lam φ =
      condProb (G.trajMeasure γ (G.markovToMultipolicy φ)) (G.goalReachedEvent k n lam)
        {ω | G.stateRV n ω = i ∧ G.goalRV n ω = lam} := by
  classical
  let π := G.markovToMultipolicy φ; let μ := G.trajMeasure γ π
  let A : Set G.Path := {ω | G.stateRV n ω = i ∧ G.goalRV n ω = lam}
  obtain ⟨E', hmE', hE'⟩ := G.goalReachedEvent_eq_preimage_tailFrom k n lam
  have hmE : MeasurableSet (G.goalReachedEvent k n lam) := G.measurableSet_goalReachedEvent k n lam
  have htraj_eq : ∀ (x y : (t : Finset.Iic n) → G.StagePoint t.1),
      x ⟨n, Finset.mem_Iic.2 le_rfl⟩ = y ⟨n, Finset.mem_Iic.2 le_rfl⟩ →
      Kernel.traj (G.stepKernel π) n x (G.goalReachedEvent k n lam) =
        Kernel.traj (G.stepKernel π) n y (G.goalReachedEvent k n lam) := by
    intro x y hxy
    have heq' : ∀ z : (t : Finset.Iic n) → G.StagePoint t.1,
        Kernel.traj (G.stepKernel π) n z (G.goalReachedEvent k n lam) =
          ((Kernel.traj (G.stepKernel π) n z).map (G.tailFrom n)) E' :=
      fun z ↦ by rw [hE', Measure.map_apply (G.measurable_tailFrom n) hmE']
    rw [heq' x, heq' y, G.map_traj_tailFrom_eq φ n x y hxy]
  let P_prefix : Set ((t : Finset.Iic n) → G.StagePoint t.1) :=
    {x | (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state = i ∧
      (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).goal = lam}
  have hA_eq : A = ⋃ x : {x // x ∈ P_prefix}, {ω | Preorder.frestrictLe n ω = x.1} := by
    ext ω
    simp only [A, P_prefix, G.stateRV_apply, G.goalRV_apply, Set.mem_ofPred_eq, Set.mem_iUnion,
      Subtype.exists]
    refine ⟨fun ⟨hs, hg⟩ ↦ ⟨Preorder.frestrictLe n ω, ⟨hs, hg⟩, rfl⟩, fun ⟨x, ⟨hs, hg⟩, hω⟩ ↦ ?_⟩
    have hn := congrFun hω ⟨n, Finset.mem_Iic.2 le_rfl⟩
    simp only [Preorder.frestrictLe_apply] at hn; rw [hn]; exact ⟨hs, hg⟩
  have hdisj : Pairwise fun x y : {x // x ∈ P_prefix} ↦
      Disjoint {ω : G.Path | Preorder.frestrictLe n ω = x.1}
        {ω : G.Path | Preorder.frestrictLe n ω = y.1} := by
    intro x y hxy; rw [Set.disjoint_iff]; rintro ω ⟨h1, h2⟩
    exact hxy (Subtype.ext (h1.symm.trans h2))
  let H0 := {h : G.History n // h.curState = i ∧ h.curGoal = lam}
  let castAct : ∀ {s₁ s₂ : G.S n}, s₁ = s₂ → G.JointAction n s₁ → G.JointAction n s₂ :=
    fun h a ↦ h ▸ a
  have hcast_heq : ∀ {s₁ s₂ : G.S n} (h : s₁ = s₂) (a : G.JointAction n s₁),
      HEq (castAct h a) a := by rintro s _ rfl a; rfl
  have hact_heq : ∀ {p q : G.StagePoint n}, p = q → HEq p.action q.action := by
    rintro p _ rfl; rfl
  let e : {x // x ∈ P_prefix} ≃ H0 × G.JointAction n i :=
    { toFun := fun x ↦ ⟨⟨G.prefixToHistory n x.1, x.2.1, x.2.2⟩,
        castAct x.2.1 (x.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩).action⟩
      invFun := fun p ↦ ⟨G.historyActionToPrefix p.1.1 (castAct p.1.2.1.symm p.2), by
        rcases p with ⟨⟨h, h1, h2⟩, a⟩; cases h1; simpa [P_prefix, castAct] using h2⟩
      left_inv := fun ⟨x, hx1, _⟩ ↦ by
        ext1
        have ha_eq : castAct hx1.symm
            (castAct hx1 (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action) =
            (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action := by cases hx1; rfl
        simpa [ha_eq] using G.historyActionToPrefix_prefixToHistory x
      right_inv := fun ⟨⟨h, h1, h2⟩, a⟩ ↦
        Prod.ext (Subtype.ext (G.prefixToHistory_historyActionToPrefix h _))
          (eq_of_heq ((hcast_heq _ _).trans
            ((hact_heq (G.historyActionToPrefix_apply_last _ _)).trans (hcast_heq _ _)))) }
  have hprob_x : ∀ (h : H0) (a : G.JointAction n i),
      μ {ω | Preorder.frestrictLe n ω = (e.symm (h, a)).1} =
        μ {ω | G.historyRV n ω = h.1} * ∏ k : Fin N, φ k n i lam (a k) := by
    intro ⟨h, h1, h2⟩ a
    rw [show (e.symm (⟨h, h1, h2⟩, a)).1 =
        G.historyActionToPrefix h (castAct h1.symm a) from rfl,
      G.trajMeasure_historyRV_and_action_eq γ π n h (castAct h1.symm a)]
    congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp only [π, markovToMultipolicy_apply, markovToPolicy_apply, h2]; cases h1; rfl
  have hmarkov_rhs : G.markovStartMeasure n i lam φ (G.goalReachedEvent k n lam) =
      ∑ a : G.JointAction n i, (∏ l : Fin N, φ l n i lam (a l)) *
        Kernel.traj (G.stepKernel π) n (G.defaultPrefix n i lam a)
          (G.goalReachedEvent k n lam) := by
    rw [markovStartMeasure, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
      Measure.bind_apply hmE (Kernel.traj (G.stepKernel π) n).aemeasurable,
      lintegral_map (Kernel.measurable_coe _ hmE) Measurable.of_discrete, lintegral_fintype]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
        ProbabilityTheory.prodPMF_apply, mul_comm]
  have hinter_eq : μ (G.goalReachedEvent k n lam ∩ A) =
      μ A * G.markovStartMeasure n i lam φ (G.goalReachedEvent k n lam) := by
    have hsplit_A : μ A = ∑' h : H0, μ {ω | G.historyRV n ω = h.1} := by
      rw [hA_eq, measure_iUnion hdisj fun _ ↦ (Preorder.measurable_frestrictLe n)
          (MeasurableSet.singleton _), ← e.symm.tsum_eq, tsum_prod']
      refine tsum_congr fun h ↦ ?_; rw [tsum_fintype]
      simp_rw [hprob_x h, ← Finset.mul_sum, G.sum_prodPMF_eq_one, mul_one]
    have hEA_eq : G.goalReachedEvent k n lam ∩ A = ⋃ x : {x // x ∈ P_prefix},
        (G.goalReachedEvent k n lam ∩ {ω | Preorder.frestrictLe n ω = x.1}) := by
      rw [hA_eq, Set.inter_iUnion]
    have hdisj' : Pairwise fun x y : {x // x ∈ P_prefix} ↦
        Disjoint (G.goalReachedEvent k n lam ∩ {ω | Preorder.frestrictLe n ω = x.1})
          (G.goalReachedEvent k n lam ∩ {ω | Preorder.frestrictLe n ω = y.1}) :=
      fun _ _ hxy ↦ (hdisj hxy).mono Set.inter_subset_right Set.inter_subset_right
    rw [hEA_eq, measure_iUnion hdisj' fun _ ↦ hmE.inter ((Preorder.measurable_frestrictLe n)
        (MeasurableSet.singleton _)), ← e.symm.tsum_eq, tsum_prod']
    have hterm_ha : ∀ (h : H0) (a : G.JointAction n i),
        μ (G.goalReachedEvent k n lam ∩ {ω | Preorder.frestrictLe n ω = (e.symm (h, a)).1}) =
          μ {ω | G.historyRV n ω = h.1} * ((∏ l : Fin N, φ l n i lam (a l)) *
            Kernel.traj (G.stepKernel π) n (G.defaultPrefix n i lam a)
              (G.goalReachedEvent k n lam)) := by
      intro ⟨h, h1, h2⟩ a
      rw [G.trajMeasure_inter_prefix_eq γ π n hmE (e.symm (⟨h, h1, h2⟩, a)).1]
      have hlast : (e.symm (⟨h, h1, h2⟩, a)).1 ⟨n, Finset.mem_Iic.2 le_rfl⟩ =
          (G.defaultPrefix n i lam a) ⟨n, Finset.mem_Iic.2 le_rfl⟩ := by
        simp only [e, Equiv.coe_fn_symm_mk, G.historyActionToPrefix_apply_last,
          G.defaultPrefix_apply_last]; cases h1; cases h2; rfl
      rw [htraj_eq _ _ hlast, hprob_x ⟨h, h1, h2⟩ a, mul_assoc]
    simp_rw [hterm_ha, tsum_fintype, ← Finset.mul_sum, ← hmarkov_rhs, ENNReal.tsum_mul_right,
      hsplit_A]
  rw [markovValue, condProb_def, Measure.real, Measure.real]; rw [Measure.real] at hpos
  change _ = (μ (G.goalReachedEvent k n lam ∩ A)).toReal / (μ A).toReal
  rw [hinter_eq, ENNReal.toReal_mul, mul_div_cancel_left₀ _ hpos.ne']

/-- **Assumption A**: from every positive-probability history $h_n$ with $i_n \notin D$, the
target set $D$ is reached in finite time with conditional probability $1$. -/
def AssumptionA [Countable State] : Prop :=
  ∀ (γ : PMF (G.S 0 × (Fin N → ℚ))) (π : G.Multipolicy) (n : ℕ) (h : G.History n),
    h.curState.1 ∉ G.D → 0 < G.historyProb γ π n h →
      condProb (G.trajMeasure γ π) {ω | G.tauD n ω < ⊤} {ω | G.historyRV n ω = h} = 1

lemma assumptionA_def [Countable State] :
    G.AssumptionA ↔
      ∀ (γ : PMF (G.S 0 × (Fin N → ℚ))) (π : G.Multipolicy) (n : ℕ) (h : G.History n),
        h.curState.1 ∉ G.D → 0 < G.historyProb γ π n h →
          condProb (G.trajMeasure γ π) {ω | G.tauD n ω < ⊤} {ω | G.historyRV n ω = h} = 1 :=
  Iff.rfl

/-- Prefix-level hitting condition: $\tau_D^n < \infty$ a.s. from any prefix ending outside $D$. -/
def AssumptionATraj [Countable State] : Prop :=
  ∀ (n : ℕ) (π : G.Multipolicy) (x : (m : Finset.Iic n) → G.StagePoint m.1),
    (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state.1 ∉ G.D →
      Kernel.traj (G.stepKernel π) n x {ω | G.tauD n ω < ⊤} = 1

lemma assumptionATraj_def [Countable State] :
    G.AssumptionATraj ↔
      ∀ (n : ℕ) (π : G.Multipolicy) (x : (m : Finset.Iic n) → G.StagePoint m.1),
        (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state.1 ∉ G.D →
          Kernel.traj (G.stepKernel π) n x {ω | G.tauD n ω < ⊤} = 1 :=
  Iff.rfl

theorem AssumptionATraj.assumptionA [Countable State] (hA : G.AssumptionATraj) : G.AssumptionA := by
  intro γ π n h hnotD hpos
  have hmT : MeasurableSet {ω : G.Path | G.tauD n ω < ⊤} := G.measurableSet_tauD_lt_top n
  have hdisj' : Pairwise fun a b : G.JointAction n h.curState ↦
      Disjoint ({ω : G.Path | G.tauD n ω < ⊤} ∩
          {ω : G.Path | Preorder.frestrictLe n ω = G.historyActionToPrefix h a})
        ({ω : G.Path | G.tauD n ω < ⊤} ∩
          {ω : G.Path | Preorder.frestrictLe n ω = G.historyActionToPrefix h b}) :=
    fun _ _ hab ↦ (G.pairwise_disjoint_historyActionPrefix h hab).mono
      Set.inter_subset_right Set.inter_subset_right
  have hinter_eq : G.trajMeasure γ π ({ω | G.tauD n ω < ⊤} ∩ {ω | G.historyRV n ω = h}) =
      G.trajMeasure γ π {ω | G.historyRV n ω = h} := by
    rw [G.historyRV_eq_iUnion_prefix h, Set.inter_iUnion,
      measure_iUnion hdisj' fun _ ↦ hmT.inter ((Preorder.measurable_frestrictLe n)
        (MeasurableSet.singleton _)),
      measure_iUnion (G.pairwise_disjoint_historyActionPrefix h)
        fun _ ↦ (Preorder.measurable_frestrictLe n) (MeasurableSet.singleton _)]
    refine tsum_congr fun a ↦ ?_
    rw [G.trajMeasure_inter_prefix_eq γ π n hmT,
      hA n π (G.historyActionToPrefix h a) (by simpa using hnotD), mul_one]
  rw [historyProb_def, Measure.real] at hpos
  rw [condProb_def, Measure.real, Measure.real, hinter_eq, div_self hpos.ne']

private lemma stepPMF_tsum_outsideD (π : G.Multipolicy) (n : ℕ)
    (x : (m : Finset.Iic n) → G.StagePoint m.1) :
    (∑' q : G.StagePoint (n + 1),
        Set.indicator {q : G.StagePoint (n + 1) | q.state.1 ∉ G.D} (G.stepPMF π n x) q) =
      ENNReal.ofReal (G.complTransProb n (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state
        (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action) := by
  classical
  let _ : MeasurableSpace (G.S (n + 1)) := ⊤; let cur := x ⟨n, Finset.mem_Iic.2 le_rfl⟩
  have hmeas : (G.stepPMF π n x).toMeasure {q : G.StagePoint (n + 1) | q.state.1 ∉ G.D} =
      (G.trans n cur.state cur.action).toMeasure {j : G.S (n + 1) | j.1 ∉ G.D} := by
    have hpre : {q : G.StagePoint (n + 1) | q.state.1 ∉ G.D} =
        StagePoint.state ⁻¹' {j : G.S (n + 1) | j.1 ∉ G.D} := rfl
    rw [hpre, ← Measure.map_apply Measurable.of_discrete .of_discrete,
      PMF.toMeasure_map _ _ Measurable.of_discrete, G.stepPMF_map_state]
  have htsum1 : (G.stepPMF π n x).toMeasure {q : G.StagePoint (n + 1) | q.state.1 ∉ G.D} =
      ∑' q : G.StagePoint (n + 1),
        Set.indicator {q : G.StagePoint (n + 1) | q.state.1 ∉ G.D} (G.stepPMF π n x) q := by
    rw [PMF.toMeasure_apply _ .of_discrete]
  have htsum2 : (G.trans n cur.state cur.action).toMeasure {j : G.S (n + 1) | j.1 ∉ G.D} =
      ENNReal.ofReal (G.complTransProb n cur.state cur.action) := by
    rw [PMF.toMeasure_apply _ .of_discrete, complTransProb_def]
    have htr : (∑' j : G.S (n + 1), Set.indicator {j | j.1 ∉ G.D}
        (fun j ↦ (G.trans n cur.state cur.action j).toReal) j) =
        ∑' j : G.S (n + 1), (Set.indicator {j | j.1 ∉ G.D}
          (G.trans n cur.state cur.action) j).toReal :=
      tsum_congr fun j ↦ by by_cases hj : j.1 ∉ G.D <;> simp [hj]
    have hpt : ∀ j : G.S (n + 1),
        Set.indicator {j | j.1 ∉ G.D} (G.trans n cur.state cur.action) j ≠ ⊤ := fun j ↦ by
      by_cases hj : j.1 ∉ G.D
      · simp [hj, (G.trans n _ _).apply_ne_top]
      · simp [hj]
    have hfin : (∑' j : G.S (n + 1),
        Set.indicator {j | j.1 ∉ G.D} (G.trans n cur.state cur.action) j) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (by
        rw [← (G.trans n cur.state cur.action).tsum_coe]
        exact tsum_le_tsum fun j ↦ Set.indicator_apply_le fun _ ↦ le_rfl)
    rw [htr, ← ENNReal.tsum_toReal_eq hpt, ENNReal.ofReal_toReal hfin]
  rw [← htsum1, hmeas, htsum2]

lemma traj_tauD_gt_add_le [Countable State] {β : ℕ → ℝ} (hβ1 : ∀ n, β n ≤ 1)
    (hbound : ∀ n (i : G.S n), i.1 ∉ G.D → ∀ a : G.JointAction n i,
      β n ≤ G.targetTransProb n i a) (π : G.Multipolicy) :
    ∀ k n (x : (m : Finset.Iic n) → G.StagePoint m.1),
      (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state.1 ∉ G.D →
      (Kernel.traj (G.stepKernel π) n x {ω | ((n + k : ℕ) : ℕ∞) < G.tauD n ω}).toReal ≤
        ∏ m ∈ Finset.Ico n (n + k), (1 - β m) := by
  classical
  intro k; induction k with
  | zero =>
    intro n x _
    rw [add_zero, Finset.Ico_self, Finset.prod_empty]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := Kernel.traj (G.stepKernel π) n x))
  | succ k ih =>
    intro n x hnotD; let κ := G.stepKernel π
    let E : Set G.Path :=
      {ω : G.Path | (ω (n + 1)).state.1 ∉ G.D ∧ ((n + 1 + k : ℕ) : ℕ∞) < G.tauD (n + 1) ω}
    have hx0 : Kernel.traj κ n x {ω | Preorder.frestrictLe n ω = x} = 1 :=
      G.traj_frestrictLe_eq_one π n x
    have hmP0 : MeasurableSet {ω : G.Path | Preorder.frestrictLe n ω = x} :=
      (Preorder.measurable_frestrictLe n) (MeasurableSet.singleton _)
    have hsplit : {ω : G.Path | ((n + (k + 1) : ℕ) : ℕ∞) < G.tauD n ω} ∩
        {ω | Preorder.frestrictLe n ω = x} = E ∩ {ω | Preorder.frestrictLe n ω = x} := by
      ext ω; simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, G.coe_lt_tauD_iff]; constructor
      · rintro ⟨hf, hω⟩
        refine ⟨⟨hf (n + 1) (Finset.mem_Icc.2 ⟨Nat.le_succ n, by omega⟩), fun m hm ↦ ?_⟩, hω⟩
        rw [Finset.mem_Icc] at hm
        exact hf m (Finset.mem_Icc.2 ⟨(Nat.le_succ n).trans hm.1, by omega⟩)
      · rintro ⟨⟨_, hf⟩, hω⟩; refine ⟨fun m hm ↦ ?_, hω⟩
        rw [Finset.mem_Icc] at hm; rcases eq_or_lt_of_le hm.1 with hnm | hlt
        · obtain rfl : m = n := hnm.symm
          have hst : (ω m).state = (x ⟨m, Finset.mem_Iic.2 le_rfl⟩).state := by
            simpa [Preorder.frestrictLe_apply] using
              congrArg StagePoint.state (congrFun hω ⟨m, Finset.mem_Iic.2 le_rfl⟩)
          rw [hst]; exact hnotD
        · exact hf m (Finset.mem_Icc.2 ⟨hlt, by omega⟩)
    have hmE : MeasurableSet E := MeasurableSet.inter
      ((measurable_pi_apply (n + 1)) (MeasurableSet.of_discrete :
        MeasurableSet {p : G.StagePoint (n + 1) | p.state.1 ∉ G.D}))
      ((G.measurable_tauD (n + 1))
        (MeasurableSet.of_discrete : MeasurableSet {a : ℕ∞ | ((n + 1 + k : ℕ) : ℕ∞) < a}))
    let f : G.StagePoint (n + 1) → (m : Finset.Iic (n + 1)) → G.StagePoint m.1 :=
      fun q ↦ IicProdIoc n (n + 1) (x, MeasurableEquiv.piSingleton n q)
    have hcomp : Kernel.traj κ n x E =
        ∑' q : G.StagePoint (n + 1), G.stepPMF π n x q * Kernel.traj κ (n + 1) (f q) E := by
      rw [← Kernel.traj_comp_partialTraj (κ := κ) (Nat.le_succ n), Kernel.comp_apply,
        Measure.bind_apply hmE (Kernel.traj κ (n + 1)).aemeasurable,
        G.partialTraj_succ_self_eq_map π n x,
        lintegral_map (Kernel.measurable_coe _ hmE) (by fun_prop), lintegral_countable']
      refine tsum_congr fun q ↦ ?_
      rw [G.stepKernel_apply,
        PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), mul_comm]
    have hq_bound : ∀ q : G.StagePoint (n + 1), Kernel.traj κ (n + 1) (f q) E ≤
        if q.state.1 ∉ G.D then ENNReal.ofReal (∏ m ∈ Finset.Ico (n + 1) (n + 1 + k), (1 - β m))
        else 0 := by
      intro q
      have h1 : Kernel.traj κ (n + 1) (f q) {ω | Preorder.frestrictLe (n + 1) ω = f q} = 1 :=
        G.traj_frestrictLe_eq_one π (n + 1) (f q)
      have hmP : MeasurableSet {ω : G.Path | Preorder.frestrictLe (n + 1) ω = f q} :=
        (Preorder.measurable_frestrictLe (n + 1)) (MeasurableSet.singleton _)
      have hstate_f : (f q ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩).state = q.state := by
        simp [f, IicProdIoc_def, MeasurableEquiv.piSingleton]
      by_cases hqD : q.state.1 ∉ G.D
      · rw [ite_eq_left hqD]
        have hsubE : E ∩ {ω | Preorder.frestrictLe (n + 1) ω = f q} =
            {ω : G.Path | ((n + 1 + k : ℕ) : ℕ∞) < G.tauD (n + 1) ω} ∩
              {ω | Preorder.frestrictLe (n + 1) ω = f q} := by
          ext ω; simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq]
          refine ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h2, h3⟩, fun ⟨h2, h3⟩ ↦ ⟨⟨?_, h2⟩, h3⟩⟩
          have hst : (ω (n + 1)).state = q.state := by
            simpa [Preorder.frestrictLe_apply, hstate_f] using
              congrArg StagePoint.state (congrFun h3 ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩)
          simpa [hst] using hqD
        rw [← measure_inter_eq_of_eq_one _ hmP h1, hsubE, measure_inter_eq_of_eq_one _ hmP h1]
        have hq_ih := ih (n + 1) (f q) (by simpa [hstate_f] using hqD)
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal hq_ih
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h hqD]
        have hdisjE : E ∩ {ω | Preorder.frestrictLe (n + 1) ω = f q} = ∅ := by
          ext ω
          simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨hω1, _⟩, hω2⟩
          have hst : (ω (n + 1)).state = q.state := by
            simpa [Preorder.frestrictLe_apply, hstate_f] using
              congrArg StagePoint.state (congrFun hω2 ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩)
          exact hqD (by simpa [hst] using hω1)
        rw [← measure_inter_eq_of_eq_one _ hmP h1, hdisjE, measure_empty]
    let prodTail : ℝ := ∏ m ∈ Finset.Ico (n + 1) (n + 1 + k), (1 - β m)
    have hprod_nonneg : 0 ≤ prodTail := Finset.prod_nonneg fun m _ ↦ sub_nonneg.2 (hβ1 m)
    have hle_enn : Kernel.traj κ n x {ω : G.Path | ((n + (k + 1) : ℕ) : ℕ∞) < G.tauD n ω} ≤
        ENNReal.ofReal (G.complTransProb n (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state
          (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action * prodTail) := by
      rw [← measure_inter_eq_of_eq_one _ hmP0 hx0, hsplit, measure_inter_eq_of_eq_one _ hmP0 hx0,
        hcomp]
      calc ∑' q : G.StagePoint (n + 1), G.stepPMF π n x q * Kernel.traj κ (n + 1) (f q) E
          ≤ ∑' q : G.StagePoint (n + 1), G.stepPMF π n x q *
              (if q.state.1 ∉ G.D then ENNReal.ofReal prodTail else 0) :=
            tsum_le_tsum fun q ↦ mul_le_mul_of_nonneg_left (hq_bound q) bot_le
        _ = (∑' q : G.StagePoint (n + 1),
              Set.indicator {q : G.StagePoint (n + 1) | q.state.1 ∉ G.D}
                (G.stepPMF π n x) q) *
              ENNReal.ofReal prodTail := by
            rw [← ENNReal.tsum_mul_right]
            exact tsum_congr fun q ↦ by by_cases hq : q.state.1 ∉ G.D <;> simp [hq]
        _ = ENNReal.ofReal (G.complTransProb n (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state
              (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action * prodTail) := by
            rw [G.stepPMF_tsum_outsideD π n x, ← ENNReal.ofReal_mul (G.complTransProb_nonneg n _ _)]
    have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rw [ENNReal.toReal_ofReal (mul_nonneg (G.complTransProb_nonneg n _ _) hprod_nonneg)] at hle_real
    have hstep_le : G.complTransProb n (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state
        (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action ≤ 1 - β n := by
      rw [G.complTransProb_eq_one_sub]; exact sub_le_sub_left (hbound n _ hnotD _) 1
    calc (Kernel.traj κ n x {ω : G.Path | ((n + (k + 1) : ℕ) : ℕ∞) < G.tauD n ω}).toReal
        ≤ G.complTransProb n _ _ * prodTail := hle_real
      _ ≤ (1 - β n) * prodTail := mul_le_mul_of_nonneg_right hstep_le hprod_nonneg
      _ = ∏ m ∈ Finset.Ico n (n + (k + 1)), (1 - β m) := by
          rw [show n + (k + 1) = n + 1 + k from by omega,
            Finset.prod_eq_prod_Ico_succ_bot (by omega)]

/-- **Proposition 1 (prefix-level)**: if $\beta_n \in [0, 1)$ satisfies $p_n(D \mid i, \bm{a})
\ge \beta_n$ on $S_n \setminus D$ with $\sum \beta_n = +\infty$, then `AssumptionATraj` holds. -/
theorem assumptionATraj_of_sum_diverge [Countable State] {β : ℕ → ℝ}
    (hβ : ∀ n, 0 ≤ β n ∧ β n < 1)
    (hbound : ∀ n (i : G.S n), i.1 ∉ G.D → ∀ a : G.JointAction n i,
      β n ≤ G.targetTransProb n i a) (hdiv : ¬ Summable β) : G.AssumptionATraj := by
  intro n π x hnotD; let κ := G.stepKernel π
  let A : ℕ → Set G.Path := fun k ↦ {ω : G.Path | ((n + k : ℕ) : ℕ∞) < G.tauD n ω}
  have hmA : ∀ k, MeasurableSet (A k) := fun k ↦ (G.measurable_tauD n)
    (MeasurableSet.of_discrete : MeasurableSet {a : ℕ∞ | ((n + k : ℕ) : ℕ∞) < a})
  have hanti : Antitone A := fun k₁ k₂ hk ω (hω : ((n + k₂ : ℕ) : ℕ∞) < G.tauD n ω) ↦
    lt_of_le_of_lt (Nat.cast_le.2 (Nat.add_le_add_left hk n)) hω
  have hinter : (⋂ k : ℕ, A k) = {ω : G.Path | G.tauD n ω = ⊤} := by
    ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, A, G.tauD_eq_top_iff, G.coe_lt_tauD_iff]
    exact ⟨fun h m hnm ↦ h (m - n) m (Finset.mem_Icc.2 ⟨hnm, by omega⟩),
      fun h _ m hm ↦ h m (Finset.mem_Icc.1 hm).1⟩
  have htend_meas : Tendsto (fun k ↦ (Kernel.traj κ n x (A k)).toReal) atTop
      (𝓝 (Kernel.traj κ n x {ω : G.Path | G.tauD n ω = ⊤}).toReal) := by
    have ht1 := MeasureTheory.tendsto_measure_iInter_atTop (μ := Kernel.traj κ n x)
      (fun k ↦ (hmA k).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hinter] at ht1; exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht1
  have htend_prod : Tendsto (fun k ↦ ∏ m ∈ Finset.Ico n (n + k), (1 - β m)) atTop (𝓝 0) := by
    have ht0 := ProbabilityTheory.tendsto_prod_one_sub_mul_zero (fun m ↦ (hβ m).1) hdiv
      zero_lt_one (m := n) (fun m _ ↦ by simpa using (hβ m).2.le)
    refine (ht0.comp (tendsto_add_atTop_nat n)).congr fun k ↦ ?_; simp [one_mul, add_comm]
  have hle_zero : (Kernel.traj κ n x {ω : G.Path | G.tauD n ω = ⊤}).toReal ≤ 0 :=
    le_of_tendsto_of_tendsto' htend_meas htend_prod fun k ↦
      G.traj_tauD_gt_add_le (fun m ↦ (hβ m).2.le) hbound π k n x hnotD
  have htop0 : Kernel.traj κ n x {ω : G.Path | G.tauD n ω = ⊤} = 0 :=
    (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hle_zero ENNReal.toReal_nonneg) |>.resolve_right
      (measure_ne_top _ _)
  have hcompl : {ω : G.Path | G.tauD n ω < ⊤} = (G.tauD n ⁻¹' {⊤})ᶜ := by
    ext ω; simp [lt_top_iff_ne_top]
  rw [hcompl, prob_compl_eq_one_iff ((G.measurable_tauD n) (MeasurableSet.singleton ⊤))]
  exact htop0

/-- **Proposition 1**: if $\beta_n \in [0, 1)$ satisfies $p_n(D \mid i, \bm{a}) \ge \beta_n$
on $S_n \setminus D$ with $\sum \beta_n = +\infty$, then `AssumptionA` holds. -/
theorem assumptionA_of_sum_diverge [Countable State] {β : ℕ → ℝ}
    (hβ : ∀ n, 0 ≤ β n ∧ β n < 1)
    (hbound : ∀ n (i : G.S n), i.1 ∉ G.D → ∀ a : G.JointAction n i,
      β n ≤ G.targetTransProb n i a) (hdiv : ¬ Summable β) : G.AssumptionA :=
  (G.assumptionATraj_of_sum_diverge hβ hbound hdiv).assumptionA

/-- The class $\mathscr{U}_n^k$ of criterion functions $u : (S_n \setminus D) \times \mathbb{Q}^N
\to [0, 1]$ with $u(i, \bm{\lambda}) = 1$ for $\lambda^k < 0$. -/
def criterionSet (k : Fin N) (n : ℕ) : Set (G.OutsideD n → (Fin N → ℚ) → ℝ) :=
  {u | (∀ i lam, 0 ≤ u i lam ∧ u i lam ≤ 1) ∧ ∀ i lam, lam k < 0 → u i lam = 1}

lemma mem_criterionSet_iff (k : Fin N) (n : ℕ) (u : G.OutsideD n → (Fin N → ℚ) → ℝ) :
    u ∈ G.criterionSet k n ↔
      (∀ i lam, 0 ≤ u i lam ∧ u i lam ≤ 1) ∧ ∀ i lam, lam k < 0 → u i lam = 1 := Iff.rfl

lemma markovValue_mem_criterionSet [Countable State] (k : Fin N) (n : ℕ)
    (φ : G.MarkovMultipolicy) :
    (fun (i : G.OutsideD n) (lam : Fin N → ℚ) ↦ G.markovValue k n i.1 lam φ) ∈
      G.criterionSet k n :=
  ⟨fun i lam ↦ ⟨G.markovValue_nonneg k n i.1 lam φ, G.markovValue_le_one k n i.1 lam φ⟩,
    fun i _ hlam ↦ G.markovValue_of_goal_le_zero k n i.1 hlam.le φ⟩

/-- Action-profile Bellman operator $T_{n,k}^{\bm{a}} u(i, \bm{\lambda})$. -/
noncomputable def stageActionOp (n : ℕ) (k : Fin N)
    (u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ)
    (i : G.OutsideD n) (a : G.JointAction n i.1) (lam : Fin N → ℚ) : ℝ :=
  (if lam k ≤ G.reward n k i.1 a then G.targetTransProb n i.1 a else 0) +
    ∑' j : G.OutsideD (n + 1), u j (lam - G.rewardVec n i.1 a) * (G.trans n i.1 a j.1).toReal

lemma stageActionOp_def (n : ℕ) (k : Fin N)
    (u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ)
    (i : G.OutsideD n) (a : G.JointAction n i.1) (lam : Fin N → ℚ) :
    G.stageActionOp n k u i a lam =
      (if lam k ≤ G.reward n k i.1 a then G.targetTransProb n i.1 a else 0) +
        ∑' j : G.OutsideD (n + 1),
          u j (lam - G.rewardVec n i.1 a) * (G.trans n i.1 a j.1).toReal := rfl

/-- Mixed-action Bellman operator $T_{n,k}^{\bm{\phi}} u(i, \bm{\lambda})$. -/
noncomputable def stageMixedOp (n : ℕ) (k : Fin N)
    (u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ)
    (i : G.OutsideD n) (φ : (l : Fin N) → PMF (G.avail n l i.1)) (lam : Fin N → ℚ) : ℝ :=
  ∑ a : G.JointAction n i.1, G.stageActionOp n k u i a lam * ∏ l : Fin N, (φ l (a l)).toReal

lemma stageMixedOp_def (n : ℕ) (k : Fin N)
    (u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ)
    (i : G.OutsideD n) (φ : (l : Fin N) → PMF (G.avail n l i.1)) (lam : Fin N → ℚ) :
    G.stageMixedOp n k u i φ lam =
      ∑ a : G.JointAction n i.1,
        G.stageActionOp n k u i a lam * ∏ l : Fin N, (φ l (a l)).toReal := rfl

lemma stageActionOp_summable (n : ℕ) (k : Fin N)
    {u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ} (hu : u ∈ G.criterionSet k (n + 1))
    (i : G.OutsideD n) (a : G.JointAction n i.1) (lam : Fin N → ℚ) :
    Summable fun j : G.OutsideD (n + 1) ↦
      u j (lam - G.rewardVec n i.1 a) * (G.trans n i.1 a j.1).toReal :=
  ((G.summable_toReal_trans n i.1 a).subtype _).of_nonneg_of_le
    (fun j ↦ mul_nonneg (hu.1 j _).1 ENNReal.toReal_nonneg)
    (fun j ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg (hu.1 j _).2)

lemma stageActionOp_nonneg (n : ℕ) (k : Fin N)
    {u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ} (hu : u ∈ G.criterionSet k (n + 1))
    (i : G.OutsideD n) (a : G.JointAction n i.1) (lam : Fin N → ℚ) :
    0 ≤ G.stageActionOp n k u i a lam :=
  add_nonneg (by split_ifs; exacts [G.targetTransProb_nonneg n i.1 a, le_rfl])
    (tsum_nonneg fun j ↦ mul_nonneg (hu.1 j _).1 ENNReal.toReal_nonneg)

lemma stageActionOp_le_one (n : ℕ) (k : Fin N)
    {u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ} (hu : u ∈ G.criterionSet k (n + 1))
    (i : G.OutsideD n) (a : G.JointAction n i.1) (lam : Fin N → ℚ) :
    G.stageActionOp n k u i a lam ≤ 1 := by
  unfold stageActionOp
  have h1 : (if lam k ≤ G.reward n k i.1 a then G.targetTransProb n i.1 a else 0) ≤
      G.targetTransProb n i.1 a := by split_ifs; exacts [le_rfl, G.targetTransProb_nonneg n i.1 a]
  have h2 : ∑' j : G.OutsideD (n + 1),
      u j (lam - G.rewardVec n i.1 a) * (G.trans n i.1 a j.1).toReal ≤
      G.complTransProb n i.1 a := by
    rw [G.complTransProb_eq_tsum_outsideD]
    exact (G.stageActionOp_summable n k hu i a lam).tsum_le_tsum
      (fun j ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg (hu.1 j _).2)
      ((G.summable_toReal_trans n i.1 a).subtype _)
  linarith [G.targetTransProb_add_complTransProb n i.1 a]

lemma stageActionOp_of_neg (n : ℕ) (k : Fin N)
    {u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ} (hu : u ∈ G.criterionSet k (n + 1))
    (i : G.OutsideD n) (a : G.JointAction n i.1) {lam : Fin N → ℚ} (hlam : lam k < 0) :
    G.stageActionOp n k u i a lam = 1 := by
  have hr : lam k ≤ G.reward n k i.1 a := hlam.le.trans (G.reward_nonneg n k i.1 a)
  have hsub : (lam - G.rewardVec n i.1 a) k < 0 := by
    simp only [Pi.sub_apply, rewardVec_apply]; linarith [G.reward_nonneg n k i.1 a]
  rw [stageActionOp, ite_eq_left hr]
  have htsum : ∑' j : G.OutsideD (n + 1),
      u j (lam - G.rewardVec n i.1 a) * (G.trans n i.1 a j.1).toReal =
      G.complTransProb n i.1 a := by
    rw [G.complTransProb_eq_tsum_outsideD]; exact tsum_congr fun j ↦ by rw [hu.2 j _ hsub, one_mul]
  rw [htsum, G.targetTransProb_add_complTransProb]

lemma stageMixedOp_eq_sum_prodPMF (n : ℕ) (k : Fin N)
    (u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ) (i : G.OutsideD n)
    (φ : (l : Fin N) → PMF (G.avail n l i.1)) (lam : Fin N → ℚ) :
    G.stageMixedOp n k u i φ lam =
      ∑ a : G.JointAction n i.1,
        G.stageActionOp n k u i a lam * (ProbabilityTheory.prodPMF φ a).toReal :=
  Finset.sum_congr rfl fun a _ ↦ by rw [ProbabilityTheory.toReal_prodPMF_apply]

lemma stageMixedOp_nonneg (n : ℕ) (k : Fin N)
    {u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ} (hu : u ∈ G.criterionSet k (n + 1))
    (i : G.OutsideD n) (φ : (l : Fin N) → PMF (G.avail n l i.1)) (lam : Fin N → ℚ) :
    0 ≤ G.stageMixedOp n k u i φ lam :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg (G.stageActionOp_nonneg n k hu i a lam)
    (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

lemma stageMixedOp_le_one (n : ℕ) (k : Fin N)
    {u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ} (hu : u ∈ G.criterionSet k (n + 1))
    (i : G.OutsideD n) (φ : (l : Fin N) → PMF (G.avail n l i.1)) (lam : Fin N → ℚ) :
    G.stageMixedOp n k u i φ lam ≤ 1 := by
  rw [stageMixedOp_eq_sum_prodPMF]
  calc ∑ a : G.JointAction n i.1,
        G.stageActionOp n k u i a lam * (ProbabilityTheory.prodPMF φ a).toReal
      ≤ ∑ a : G.JointAction n i.1, 1 * (ProbabilityTheory.prodPMF φ a).toReal :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_right (G.stageActionOp_le_one n k hu i a lam) ENNReal.toReal_nonneg
    _ = 1 := by simpa using G.sum_prodPMF_toReal_eq_one φ

lemma stageMixedOp_of_neg (n : ℕ) (k : Fin N)
    {u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ} (hu : u ∈ G.criterionSet k (n + 1))
    (i : G.OutsideD n) (φ : (l : Fin N) → PMF (G.avail n l i.1)) {lam : Fin N → ℚ}
    (hlam : lam k < 0) : G.stageMixedOp n k u i φ lam = 1 := by
  rw [stageMixedOp_eq_sum_prodPMF]; simp only [G.stageActionOp_of_neg n k hu i _ hlam, one_mul]
  exact G.sum_prodPMF_toReal_eq_one φ

lemma stageMixedOp_mem_criterionSet (n : ℕ) (k : Fin N)
    {u : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ} (hu : u ∈ G.criterionSet k (n + 1))
    (φ : (i : G.OutsideD n) → (Fin N → ℚ) → (l : Fin N) → PMF (G.avail n l i.1)) :
    (fun i lam ↦ G.stageMixedOp n k u i (φ i lam) lam) ∈ G.criterionSet k n :=
  ⟨fun i lam ↦ ⟨G.stageMixedOp_nonneg n k hu i (φ i lam) lam,
      G.stageMixedOp_le_one n k hu i (φ i lam) lam⟩,
    fun i _ hlam ↦ G.stageMixedOp_of_neg n k hu i _ hlam⟩

lemma stageActionOp_mono (n : ℕ) (k : Fin N)
    {u v : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ}
    (hu : u ∈ G.criterionSet k (n + 1)) (hv : v ∈ G.criterionSet k (n + 1))
    (huv : ∀ j lam, u j lam ≤ v j lam)
    (i : G.OutsideD n) (a : G.JointAction n i.1) (lam : Fin N → ℚ) :
    G.stageActionOp n k u i a lam ≤ G.stageActionOp n k v i a lam :=
  add_le_add le_rfl ((G.stageActionOp_summable n k hu i a lam).tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_right (huv j _) ENNReal.toReal_nonneg)
    (G.stageActionOp_summable n k hv i a lam))

lemma stageMixedOp_mono (n : ℕ) (k : Fin N)
    {u v : G.OutsideD (n + 1) → (Fin N → ℚ) → ℝ}
    (hu : u ∈ G.criterionSet k (n + 1)) (hv : v ∈ G.criterionSet k (n + 1))
    (huv : ∀ j lam, u j lam ≤ v j lam)
    (i : G.OutsideD n) (φ : (l : Fin N) → PMF (G.avail n l i.1)) (lam : Fin N → ℚ) :
    G.stageMixedOp n k u i φ lam ≤ G.stageMixedOp n k v i φ lam :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
    (G.stageActionOp_mono n k hu hv huv i a lam)
    (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

end Section3Setup

end Papers.arxiv_2505_10126.NonstationaryMarkovGame
