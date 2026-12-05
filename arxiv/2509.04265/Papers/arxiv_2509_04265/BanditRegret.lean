module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchao Xu, Jing Liu, Weiping Ding,
   Zhongwei Shen, Isao Ishikawa, "Reinforcement-Learning-Guided Data-Driven Estimation of
   Spectral Properties of Stochastic Koopman Semigroups", arXiv:2509.04265,
   https://arxiv.org/abs/2509.04265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Bandit-SDMD Regret Bounds and Reward-Separation Failure

This module formalizes the finite-armed bandit regret analysis of Bandit-SDMD from
`arXiv:2509.04265`, specifically:

- Suboptimality gaps `Δ_a = R^* - R_a`, maximum gap `Δ_max`, and minimum positive gap `Δ_min`.
- The reward-estimation precision and separation conditions, including the Lipschitz SDMD
  perturbation bound.
- The greedy arm optimality lemma and the conditional `O(log T)` and unconditional
  `+ δ T Δ_max` cumulative regret bounds for decaying `ε_t`-greedy exploration.
- The worst-case linear regret bound and explicit two-arm `Ω(T)` counterexample when the
  reward-separation condition `ε_rew < Δ_min / 2` fails.

All declarations live in `namespace Papers.arxiv_2509_04265` and rely only on standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2509_04265

open Filter MeasureTheory
open scoped BigOperators Topology

section BanditGaps

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Optimal mean reward `R^* = max_{a ∈ A} R_a` across a finite nonempty arm set. -/
@[expose] def optimalMeanReward (R : A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty R

theorem optimalMeanReward_def :
    optimalMeanReward (A := A) = fun R ↦ Finset.univ.sup' Finset.univ_nonempty R :=
  rfl

@[simp]
theorem optimalMeanReward_apply (R : A → ℝ) :
    optimalMeanReward R = Finset.univ.sup' Finset.univ_nonempty R :=
  rfl

theorem le_optimalMeanReward (R : A → ℝ) (a : A) : R a ≤ optimalMeanReward R :=
  Finset.le_sup' R (Finset.mem_univ a)

theorem exists_eq_optimalMeanReward (R : A → ℝ) : ∃ a : A, R a = optimalMeanReward R := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty R
  exact ⟨a, ha.symm⟩

/-- Suboptimality gap `Δ_a = R^* - R_a` of arm `a`. -/
@[expose] def suboptimalityGap (R : A → ℝ) (a : A) : ℝ :=
  optimalMeanReward R - R a

theorem suboptimalityGap_def :
    suboptimalityGap (A := A) = fun R a ↦ optimalMeanReward R - R a :=
  rfl

@[simp]
theorem suboptimalityGap_apply (R : A → ℝ) (a : A) :
    suboptimalityGap R a = optimalMeanReward R - R a :=
  rfl

theorem suboptimalityGap_nonneg (R : A → ℝ) (a : A) : 0 ≤ suboptimalityGap R a :=
  sub_nonneg.mpr (le_optimalMeanReward R a)

theorem exists_suboptimalityGap_eq_zero (R : A → ℝ) : ∃ a : A, suboptimalityGap R a = 0 := by
  obtain ⟨a, ha⟩ := exists_eq_optimalMeanReward R
  exact ⟨a, sub_eq_zero.mpr ha.symm⟩

theorem suboptimalityGap_eq_zero_iff (R : A → ℝ) (a : A) :
    suboptimalityGap R a = 0 ↔ R a = optimalMeanReward R := by
  simp [suboptimalityGap, sub_eq_zero, eq_comm]

/-- Maximum suboptimality gap `Δ_max = max_{a ∈ A} Δ_a`. -/
@[expose] def maxSuboptimalityGap (R : A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (suboptimalityGap R)

theorem maxSuboptimalityGap_def :
    maxSuboptimalityGap (A := A) =
      fun R ↦ Finset.univ.sup' Finset.univ_nonempty (suboptimalityGap R) :=
  rfl

@[simp]
theorem maxSuboptimalityGap_apply (R : A → ℝ) :
    maxSuboptimalityGap R = Finset.univ.sup' Finset.univ_nonempty (suboptimalityGap R) :=
  rfl

theorem suboptimalityGap_le_maxSuboptimalityGap (R : A → ℝ) (a : A) :
    suboptimalityGap R a ≤ maxSuboptimalityGap R :=
  Finset.le_sup' (suboptimalityGap R) (Finset.mem_univ a)

theorem maxSuboptimalityGap_nonneg (R : A → ℝ) : 0 ≤ maxSuboptimalityGap R := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact (suboptimalityGap_nonneg R a).trans (suboptimalityGap_le_maxSuboptimalityGap R a)

private noncomputable def positiveGapFinset (R : A → ℝ) : Finset A :=
  @Finset.filter A (fun a : A ↦ 0 < suboptimalityGap R a) (Classical.decPred _) Finset.univ

private lemma mem_positiveGapFinset_iff {R : A → ℝ} {a : A} :
    a ∈ positiveGapFinset R ↔ 0 < suboptimalityGap R a := by
  simp [positiveGapFinset]

/-- Minimum positive suboptimality gap `Δ_min = min {Δ_a : Δ_a > 0}`, defaulting to `0` when
all arms are optimal. -/
noncomputable def minPositiveGap (R : A → ℝ) : ℝ :=
  if h : (positiveGapFinset R).Nonempty then
    (positiveGapFinset R).inf' h (suboptimalityGap R)
  else 0

theorem minPositiveGap_nonneg (R : A → ℝ) : 0 ≤ minPositiveGap R := by
  dsimp [minPositiveGap]
  by_cases h : (positiveGapFinset R).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact (Finset.le_inf'_iff h (suboptimalityGap R)).mpr
      fun a ha ↦ le_of_lt (mem_positiveGapFinset_iff.mp ha)
  · rw [dite_eq_right_of_eq_false (eq_false h)]

theorem minPositiveGap_le_of_pos {R : A → ℝ} {a : A} (ha : 0 < suboptimalityGap R a) :
    minPositiveGap R ≤ suboptimalityGap R a := by
  dsimp [minPositiveGap]
  have hmem : a ∈ positiveGapFinset R := mem_positiveGapFinset_iff.mpr ha
  have hne : (positiveGapFinset R).Nonempty := ⟨a, hmem⟩
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.inf'_le (suboptimalityGap R) hmem

theorem minPositiveGap_pos_of_pos {R : A → ℝ} {a : A} (ha : 0 < suboptimalityGap R a) :
    0 < minPositiveGap R := by
  dsimp [minPositiveGap]
  have hmem : a ∈ positiveGapFinset R := mem_positiveGapFinset_iff.mpr ha
  have hne : (positiveGapFinset R).Nonempty := ⟨a, hmem⟩
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact (Finset.lt_inf'_iff hne).mpr fun b hb ↦ mem_positiveGapFinset_iff.mp hb

end BanditGaps

section Precision

variable {A : Type*}

/-- Uniform reward-estimation precision `|Q_t(a) - R_a| ≤ ε_rew` over horizon `T`. -/
@[expose] def RewardEstimationPrecision (R : A → ℝ) (Q : ℕ → A → ℝ) (ε_rew : ℝ) (T : ℕ) : Prop :=
  ∀ t < T, ∀ a : A, |Q t a - R a| ≤ ε_rew

@[simp]
theorem rewardEstimationPrecision_iff (R : A → ℝ) (Q : ℕ → A → ℝ) (ε_rew : ℝ) (T : ℕ) :
    RewardEstimationPrecision R Q ε_rew T ↔ ∀ t < T, ∀ a : A, |Q t a - R a| ≤ ε_rew :=
  Iff.rfl

/-- Local Lipschitz continuity of the spectral reward in the SDMD Koopman operator error
`ε_sdmd` yields the uniform reward-estimation precision bound with `ε_rew = L_R * ε_sdmd`. -/
theorem rewardPrecision_of_lipschitz_sdmd {R : A → ℝ} {Q : ℕ → A → ℝ}
    {err_sdmd : ℕ → ℝ} {L_R ε_sdmd : ℝ} {T : ℕ}
    (hL : 0 ≤ L_R)
    (hLip : ∀ t < T, ∀ a : A, |Q t a - R a| ≤ L_R * err_sdmd t)
    (hSdmd : ∀ t < T, err_sdmd t ≤ ε_sdmd) :
    RewardEstimationPrecision R Q (L_R * ε_sdmd) T := by
  intro t ht a
  calc |Q t a - R a| ≤ L_R * err_sdmd t := hLip t ht a
    _ ≤ L_R * ε_sdmd := mul_le_mul_of_nonneg_left (hSdmd t ht) hL

end Precision

section Separation

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Reward-separation condition `ε_rew < Δ_min / 2` (vacuously satisfied when every arm has
zero suboptimality gap). -/
@[expose] def RewardSeparationCondition (R : A → ℝ) (ε_rew : ℝ) : Prop :=
  ∀ a : A, 0 < suboptimalityGap R a → ε_rew < suboptimalityGap R a / 2

@[simp]
theorem rewardSeparationCondition_iff (R : A → ℝ) (ε_rew : ℝ) :
    RewardSeparationCondition R ε_rew ↔
      ∀ a : A, 0 < suboptimalityGap R a → ε_rew < suboptimalityGap R a / 2 :=
  Iff.rfl

theorem rewardSeparationCondition_of_lt_half_minPositiveGap {R : A → ℝ} {ε_rew : ℝ}
    (h : ε_rew < minPositiveGap R / 2) :
    RewardSeparationCondition R ε_rew := by
  intro a ha
  exact lt_of_lt_of_le h (div_le_div_of_nonneg_right (minPositiveGap_le_of_pos ha) zero_le_two)

/-- Under uniform estimation error `ε_rew`, any greedy arm has suboptimality gap at most
`2 * ε_rew`. -/
theorem suboptimalityGap_le_two_mul_of_greedy {R : A → ℝ} {q : A → ℝ} {ε_rew : ℝ}
    (hq : ∀ a : A, |q a - R a| ≤ ε_rew) {a_greedy : A}
    (hgreedy : ∀ a : A, q a ≤ q a_greedy) :
    suboptimalityGap R a_greedy ≤ 2 * ε_rew := by
  obtain ⟨a_star, ha_star⟩ := exists_eq_optimalMeanReward R
  have h1 : q a_greedy - R a_greedy ≤ ε_rew := (abs_le.mp (hq a_greedy)).2
  have h2 : -ε_rew ≤ q a_star - R a_star := (abs_le.mp (hq a_star)).1
  have h3 : q a_star ≤ q a_greedy := hgreedy a_star
  rw [suboptimalityGap_apply, ← ha_star]
  linarith

/-- Under reward-estimation precision and separation, every greedy arm is optimal. -/
theorem greedy_suboptimalityGap_eq_zero {R : A → ℝ} {Q : ℕ → A → ℝ} {ε_rew : ℝ} {T : ℕ}
    (hprec : RewardEstimationPrecision R Q ε_rew T)
    (hsep : RewardSeparationCondition R ε_rew)
    {t : ℕ} (ht : t < T) {a_greedy : A}
    (hgreedy : ∀ a : A, Q t a ≤ Q t a_greedy) :
    suboptimalityGap R a_greedy = 0 := by
  by_contra hne
  have hpos : 0 < suboptimalityGap R a_greedy :=
    lt_of_le_of_ne (suboptimalityGap_nonneg R a_greedy) (Ne.symm hne)
  have hle : suboptimalityGap R a_greedy ≤ 2 * ε_rew :=
    suboptimalityGap_le_two_mul_of_greedy (hprec t ht) hgreedy
  have hlt : ε_rew < suboptimalityGap R a_greedy / 2 := hsep a_greedy hpos
  linarith

end Separation

section RegretBounds

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Expected single-step regret of an `ε`-greedy action selection with greedy arm `a_greedy`
and uniform exploration over `A`. -/
@[expose] noncomputable def expectedStepRegret (R : A → ℝ) (ε : ℝ) (a_greedy : A) : ℝ :=
  (1 - ε) * suboptimalityGap R a_greedy +
    ε * ((Fintype.card A : ℝ)⁻¹ * ∑ a : A, suboptimalityGap R a)

theorem expectedStepRegret_def :
    expectedStepRegret (A := A) = fun R ε a_greedy ↦
      (1 - ε) * suboptimalityGap R a_greedy +
        ε * ((Fintype.card A : ℝ)⁻¹ * ∑ a : A, suboptimalityGap R a) :=
  rfl

@[simp]
theorem expectedStepRegret_apply (R : A → ℝ) (ε : ℝ) (a_greedy : A) :
    expectedStepRegret R ε a_greedy =
      (1 - ε) * suboptimalityGap R a_greedy +
        ε * ((Fintype.card A : ℝ)⁻¹ * ∑ a : A, suboptimalityGap R a) :=
  rfl

theorem expectedStepRegret_nonneg {R : A → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (a_greedy : A) : 0 ≤ expectedStepRegret R ε a_greedy := by
  rw [expectedStepRegret_apply]
  have hsum : 0 ≤ ∑ a : A, suboptimalityGap R a :=
    Finset.sum_nonneg fun a _ ↦ suboptimalityGap_nonneg R a
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr hε1) (suboptimalityGap_nonneg R a_greedy))
    (mul_nonneg hε0 (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hsum))

theorem expectedStepRegret_le_maxSuboptimalityGap {R : A → ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (a_greedy : A) :
    expectedStepRegret R ε a_greedy ≤ maxSuboptimalityGap R := by
  rw [expectedStepRegret_apply]
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ a : A, suboptimalityGap R a ≤ (Fintype.card A : ℝ) * maxSuboptimalityGap R := by
    calc ∑ a : A, suboptimalityGap R a
        ≤ ∑ _ : A, maxSuboptimalityGap R :=
          Finset.sum_le_sum fun a _ ↦ suboptimalityGap_le_maxSuboptimalityGap R a
      _ = (Fintype.card A : ℝ) * maxSuboptimalityGap R := by simp
  have havg : (Fintype.card A : ℝ)⁻¹ * ∑ a : A, suboptimalityGap R a ≤ maxSuboptimalityGap R := by
    calc (Fintype.card A : ℝ)⁻¹ * ∑ a : A, suboptimalityGap R a
        ≤ (Fintype.card A : ℝ)⁻¹ * ((Fintype.card A : ℝ) * maxSuboptimalityGap R) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
      _ = maxSuboptimalityGap R := by field_simp [hcard_pos.ne']
  calc (1 - ε) * suboptimalityGap R a_greedy +
        ε * ((Fintype.card A : ℝ)⁻¹ * ∑ a : A, suboptimalityGap R a)
      ≤ (1 - ε) * maxSuboptimalityGap R + ε * maxSuboptimalityGap R :=
        add_le_add
          (mul_le_mul_of_nonneg_left (suboptimalityGap_le_maxSuboptimalityGap R a_greedy)
            (sub_nonneg.mpr hε1))
          (mul_le_mul_of_nonneg_left havg hε0)
    _ = maxSuboptimalityGap R := by ring

/-- Expected cumulative regret `∑_{t=0}^{T-1} E[Δ_{a_t}]` over horizon `T`. -/
@[expose] noncomputable def expectedCumulativeRegret
    (R : A → ℝ) (ε : ℕ → ℝ) (a_greedy : ℕ → A) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, expectedStepRegret R (ε t) (a_greedy t)

theorem expectedCumulativeRegret_def :
    expectedCumulativeRegret (A := A) = fun R ε a_greedy T ↦
      ∑ t ∈ Finset.range T, expectedStepRegret R (ε t) (a_greedy t) :=
  rfl

@[simp]
theorem expectedCumulativeRegret_apply (R : A → ℝ) (ε : ℕ → ℝ) (a_greedy : ℕ → A) (T : ℕ) :
    expectedCumulativeRegret R ε a_greedy T =
      ∑ t ∈ Finset.range T, expectedStepRegret R (ε t) (a_greedy t) :=
  rfl

theorem expectedCumulativeRegret_nonneg {R : A → ℝ} {ε : ℕ → ℝ} {a_greedy : ℕ → A} {T : ℕ}
    (hε : ∀ t < T, 0 ≤ ε t ∧ ε t ≤ 1) :
    0 ≤ expectedCumulativeRegret R ε a_greedy T := by
  rw [expectedCumulativeRegret_apply]
  refine Finset.sum_nonneg fun t ht ↦ ?_
  have h := hε t (Finset.mem_range.mp ht)
  exact expectedStepRegret_nonneg h.1 h.2 (a_greedy t)

theorem expectedCumulativeRegret_le_mul_maxSuboptimalityGap {R : A → ℝ} {ε : ℕ → ℝ}
    {a_greedy : ℕ → A} {T : ℕ} (hε : ∀ t < T, 0 ≤ ε t ∧ ε t ≤ 1) :
    expectedCumulativeRegret R ε a_greedy T ≤ (T : ℝ) * maxSuboptimalityGap R := by
  rw [expectedCumulativeRegret_apply]
  calc ∑ t ∈ Finset.range T, expectedStepRegret R (ε t) (a_greedy t)
      ≤ ∑ _ ∈ Finset.range T, maxSuboptimalityGap R := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have h := hε t (Finset.mem_range.mp ht)
        exact expectedStepRegret_le_maxSuboptimalityGap h.1 h.2 (a_greedy t)
    _ = (T : ℝ) * maxSuboptimalityGap R := by simp

/-- Decaying `ε_t`-greedy exploration schedule `min(1, c / (|A| (t + 1)))` indexed by
`t = 0, ..., T - 1`. -/
@[expose] noncomputable def epsGreedySchedule (c : ℝ) (numArms t : ℕ) : ℝ :=
  min 1 (c / ((numArms : ℝ) * ((t : ℝ) + 1)))

theorem epsGreedySchedule_def :
    epsGreedySchedule =
      fun (c : ℝ) (numArms t : ℕ) ↦ min 1 (c / ((numArms : ℝ) * ((t : ℝ) + 1))) :=
  rfl

@[simp]
theorem epsGreedySchedule_apply (c : ℝ) (numArms t : ℕ) :
    epsGreedySchedule c numArms t = min 1 (c / ((numArms : ℝ) * ((t : ℝ) + 1))) :=
  rfl

theorem epsGreedySchedule_nonneg {c : ℝ} (hc : 0 ≤ c) (numArms t : ℕ) :
    0 ≤ epsGreedySchedule c numArms t :=
  le_min zero_le_one (div_nonneg hc (by positivity))

theorem epsGreedySchedule_le_one (c : ℝ) (numArms t : ℕ) :
    epsGreedySchedule c numArms t ≤ 1 :=
  min_le_left _ _

private lemma sum_inv_succ_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1)) ≤ 1 + Real.log (T : ℝ) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog_step : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h
      have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
        field_simp [hk1_pos.ne']
        ring
      linarith
    linarith

/-- Logarithmic upper bound `∑_{t=0}^{T-1} ε_t ≤ (c / |A|) (1 + log T)` for `T ≥ 1`. -/
theorem sum_epsGreedySchedule_le_log {c : ℝ} {numArms T : ℕ}
    (hc : 0 < c) (hArms : 0 < numArms) (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, epsGreedySchedule c numArms t ≤
      (c / (numArms : ℝ)) * (1 + Real.log (T : ℝ)) := by
  have hArms_pos : (0 : ℝ) < numArms := Nat.cast_pos.mpr hArms
  have hstep : ∀ t ∈ Finset.range T,
      epsGreedySchedule c numArms t ≤ (c / (numArms : ℝ)) * (1 / ((t : ℝ) + 1)) := by
    intro t _
    calc epsGreedySchedule c numArms t
        ≤ c / ((numArms : ℝ) * ((t : ℝ) + 1)) := min_le_right _ _
      _ = (c / (numArms : ℝ)) * (1 / ((t : ℝ) + 1)) := by
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_assoc]
  calc ∑ t ∈ Finset.range T, epsGreedySchedule c numArms t
      ≤ ∑ t ∈ Finset.range T, (c / (numArms : ℝ)) * (1 / ((t : ℝ) + 1)) :=
        Finset.sum_le_sum hstep
    _ = (c / (numArms : ℝ)) * ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1)) := by
        rw [← Finset.mul_sum]
    _ ≤ (c / (numArms : ℝ)) * (1 + Real.log (T : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_succ_le_one_add_log hT)
          (div_nonneg hc.le hArms_pos.le)

/-- Conditional regret bound on the precision and separation event: greedy exploitation incurs
zero regret, leaving only the uniform exploration term. -/
theorem banditSDMD_conditional_regret_bound {R : A → ℝ} {Q : ℕ → A → ℝ}
    {ε_rew : ℝ} {T : ℕ}
    (hprec : RewardEstimationPrecision R Q ε_rew T)
    (hsep : RewardSeparationCondition R ε_rew)
    (ε : ℕ → ℝ) {a_greedy : ℕ → A}
    (hgreedy : ∀ t < T, ∀ a : A, Q t a ≤ Q t (a_greedy t)) :
    expectedCumulativeRegret R ε a_greedy T ≤
      ((Fintype.card A : ℝ)⁻¹ * ∑ a : A, suboptimalityGap R a) *
        ∑ t ∈ Finset.range T, ε t := by
  rw [expectedCumulativeRegret_apply, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun t ht ↦ ?_)
  have h0 := greedy_suboptimalityGap_eq_zero hprec hsep (Finset.mem_range.mp ht)
    (hgreedy t (Finset.mem_range.mp ht))
  rw [expectedStepRegret_apply, h0]
  ring

/-- Conditional `O(log T)` regret bound under the decaying schedule `ε_t = min(1, c / (|A| t))`. -/
theorem banditSDMD_conditional_regret_log_bound {R : A → ℝ} {Q : ℕ → A → ℝ}
    {ε_rew c : ℝ} {T : ℕ}
    (hc : 0 < c) (hT : 1 ≤ T)
    (hprec : RewardEstimationPrecision R Q ε_rew T)
    (hsep : RewardSeparationCondition R ε_rew)
    {a_greedy : ℕ → A}
    (hgreedy : ∀ t < T, ∀ a : A, Q t a ≤ Q t (a_greedy t)) :
    expectedCumulativeRegret R (epsGreedySchedule c (Fintype.card A)) a_greedy T ≤
      ((Fintype.card A : ℝ)⁻¹ * ∑ a : A, suboptimalityGap R a) *
        ((c / (Fintype.card A : ℝ)) * (1 + Real.log (T : ℝ))) := by
  have havg_nonneg : 0 ≤ (Fintype.card A : ℝ)⁻¹ * ∑ a : A, suboptimalityGap R a :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun a _ ↦ suboptimalityGap_nonneg R a)
  exact (banditSDMD_conditional_regret_bound hprec hsep
    (epsGreedySchedule c (Fintype.card A)) hgreedy).trans
    (mul_le_mul_of_nonneg_left
      (sum_epsGreedySchedule_le_log hc Fintype.card_pos hT) havg_nonneg)

private lemma tendsto_const_mul_one_add_log_div_atTop (C : ℝ) :
    Tendsto (fun T : ℕ ↦ C * (1 + Real.log (T : ℝ)) / (T : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / (T : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    exact h.congr fun T ↦ by simp
  have hinv : Tendsto (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun n ↦ (one_div _).symm
  have hsum : Tendsto (fun T : ℕ ↦ C * ((1 : ℝ) / (T : ℝ) + Real.log (T : ℝ) / (T : ℝ)))
      atTop (𝓝 0) := by
    simpa using (hinv.add hlog).const_mul C
  refine hsum.congr fun T ↦ ?_
  ring

/-- Sublinear regret rate `E[R_T] / T → 0` as `T → ∞` under the `O(log T)` regret bound. -/
theorem tendsto_banditSDMD_regret_div_top {R : A → ℝ} {Q : ℕ → A → ℝ}
    {ε_rew c : ℝ} (hc : 0 < c)
    (hprec : ∀ T : ℕ, RewardEstimationPrecision R Q ε_rew T)
    (hsep : RewardSeparationCondition R ε_rew)
    {a_greedy : ℕ → A}
    (hgreedy : ∀ t : ℕ, ∀ a : A, Q t a ≤ Q t (a_greedy t)) :
    Tendsto
      (fun T : ℕ ↦
        expectedCumulativeRegret R (epsGreedySchedule c (Fintype.card A)) a_greedy T / (T : ℝ))
      atTop (𝓝 0) := by
  let C : ℝ :=
    ((Fintype.card A : ℝ)⁻¹ * ∑ a : A, suboptimalityGap R a) * (c / (Fintype.card A : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_one_add_log_div_atTop C) ?_ ?_
  · refine Filter.Eventually.of_forall fun T ↦ div_nonneg ?_ (Nat.cast_nonneg T)
    exact expectedCumulativeRegret_nonneg fun t _ ↦
      ⟨epsGreedySchedule_nonneg hc.le _ t, epsGreedySchedule_le_one _ _ t⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    have hlog := banditSDMD_conditional_regret_log_bound hc hT (hprec T) hsep
      (fun t _ a ↦ hgreedy t a)
    have hmul :
        expectedCumulativeRegret R (epsGreedySchedule c (Fintype.card A)) a_greedy T ≤
          C * (1 + Real.log (T : ℝ)) := by
      simpa [C, mul_assoc] using hlog
    exact div_le_div_of_nonneg_right hmul (Nat.cast_nonneg T)

/-- Unconditional regret bound on a probability space: if the precision event `E` has
probability at least `1 - δ`, the conditional bound `B` gains at most `δ T Δ_max`. -/
theorem banditSDMD_unconditional_regret_bound
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {R : A → ℝ} {E : Set Ω} (hE : MeasurableSet E)
    {δ B : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hProb : 1 - ENNReal.ofReal δ ≤ volume E)
    {R_T : Ω → ℝ} (hInt : Integrable R_T)
    {T : ℕ}
    (hWorst : ∀ ω : Ω, R_T ω ≤ (T : ℝ) * maxSuboptimalityGap R)
    (hCond : ∫ ω in E, R_T ω ≤ B) :
    ∫ ω, R_T ω ≤ B + δ * (T : ℝ) * maxSuboptimalityGap R := by
  have hsplit : ∫ ω, R_T ω = (∫ ω in E, R_T ω) + ∫ ω in Eᶜ, R_T ω :=
    (integral_add_compl hE hInt).symm
  have hcompl_int : ∫ ω in Eᶜ, R_T ω ≤ volume.real Eᶜ * ((T : ℝ) * maxSuboptimalityGap R) := by
    calc ∫ ω in Eᶜ, R_T ω
        ≤ ∫ _ in Eᶜ, ((T : ℝ) * maxSuboptimalityGap R) :=
          setIntegral_mono_on (hf := hInt.integrableOn)
            (hg := integrableOn_const (measure_ne_top volume Eᶜ)) hE.compl (fun ω _ ↦ hWorst ω)
      _ = volume.real Eᶜ * ((T : ℝ) * maxSuboptimalityGap R) := by
          rw [setIntegral_const, smul_eq_mul]
  have hcompl_prob : volume.real Eᶜ ≤ δ := by
    rw [probReal_compl_eq_one_sub hE]
    have h1 : ENNReal.ofReal (1 - δ) ≤ volume E := by
      rwa [ENNReal.ofReal_sub 1 hδ0, ENNReal.ofReal_one]
    have h2 : 1 - δ ≤ volume.real E := by
      have h := ENNReal.toReal_mono (measure_ne_top volume E) h1
      rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1)] at h
    linarith
  have hgap_nonneg : 0 ≤ (T : ℝ) * maxSuboptimalityGap R :=
    mul_nonneg (Nat.cast_nonneg T) (maxSuboptimalityGap_nonneg R)
  calc ∫ ω, R_T ω
      = (∫ ω in E, R_T ω) + ∫ ω in Eᶜ, R_T ω := hsplit
    _ ≤ B + volume.real Eᶜ * ((T : ℝ) * maxSuboptimalityGap R) :=
        add_le_add hCond hcompl_int
    _ ≤ B + δ * ((T : ℝ) * maxSuboptimalityGap R) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hcompl_prob hgap_nonneg) B
    _ = B + δ * (T : ℝ) * maxSuboptimalityGap R := by ring

end RegretBounds

section SeparationFailure

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Confusable suboptimality constant `C_err = ∑_{a : Δ_a ≤ 2 ε_rew} Δ_a` bounding the
per-step exploitation loss when the reward-separation condition fails. -/
noncomputable def confusableSuboptimalityConstant (R : A → ℝ) (ε_rew : ℝ) : ℝ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a : A ↦ suboptimalityGap R a ≤ 2 * ε_rew),
    suboptimalityGap R a

theorem confusableSuboptimalityConstant_nonneg (R : A → ℝ) (ε_rew : ℝ) :
    0 ≤ confusableSuboptimalityConstant R ε_rew := by
  classical
  dsimp [confusableSuboptimalityConstant]
  exact Finset.sum_nonneg fun a _ ↦ suboptimalityGap_nonneg R a

theorem suboptimalityGap_le_confusableSuboptimalityConstant {R : A → ℝ} {ε_rew : ℝ} {a : A}
    (ha : suboptimalityGap R a ≤ 2 * ε_rew) :
    suboptimalityGap R a ≤ confusableSuboptimalityConstant R ε_rew := by
  classical
  dsimp [confusableSuboptimalityConstant]
  exact Finset.single_le_sum (fun b _ ↦ suboptimalityGap_nonneg R b)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)

/-- Worst-case cumulative regret bound when `|Q_t(a) - R_a| ≤ ε_rew` holds without the
separation condition `ε_rew < Δ_min / 2`. -/
theorem banditSDMD_failure_worst_case_regret {R : A → ℝ} {Q : ℕ → A → ℝ}
    {ε_rew : ℝ} {T : ℕ}
    (hprec : RewardEstimationPrecision R Q ε_rew T)
    {ε : ℕ → ℝ} (hε : ∀ t < T, ε t ≤ 1)
    {a_greedy : ℕ → A}
    (hgreedy : ∀ t < T, ∀ a : A, Q t a ≤ Q t (a_greedy t)) :
    expectedCumulativeRegret R ε a_greedy T ≤
      (∑ t ∈ Finset.range T, ε t) *
        ((Fintype.card A : ℝ)⁻¹ * ∑ a : A, suboptimalityGap R a) +
      (∑ t ∈ Finset.range T, (1 - ε t)) *
        confusableSuboptimalityConstant R ε_rew := by
  rw [expectedCumulativeRegret_apply, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have htT : t < T := Finset.mem_range.mp ht
  have hgap : suboptimalityGap R (a_greedy t) ≤ confusableSuboptimalityConstant R ε_rew :=
    suboptimalityGap_le_confusableSuboptimalityConstant
      (suboptimalityGap_le_two_mul_of_greedy (hprec t htT) (hgreedy t htT))
  rw [expectedStepRegret_apply]
  have h1 : (1 - ε t) * suboptimalityGap R (a_greedy t) ≤
      (1 - ε t) * confusableSuboptimalityConstant R ε_rew :=
    mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr (hε t htT))
  linarith

/-- Explicit two-arm witness (`A = Fin 2`) showing that when `ε_rew > Δ / 2` violates the
reward-separation condition, an estimator satisfying `|Q_t(a) - R_a| ≤ ε_rew` can select the
suboptimal arm `1` greedily at every step and incur `Ω(T)` cumulative regret (`≥ (Δ / 2) T`
for all sufficiently large `T`). -/
theorem exists_linear_regret_when_separation_fails {Δ ε_rew c : ℝ}
    (hΔ : 0 < Δ) (hsep_fail : Δ / 2 < ε_rew) (hc : 0 < c) :
    ∃ (R : Fin 2 → ℝ) (Q : ℕ → Fin 2 → ℝ) (a_greedy : ℕ → Fin 2),
      R 0 = 1 ∧
      R 1 = 1 - Δ ∧
      ¬ RewardSeparationCondition R ε_rew ∧
      (∀ T : ℕ, RewardEstimationPrecision R Q ε_rew T) ∧
      (∀ t : ℕ, ∀ a : Fin 2, Q t a ≤ Q t (a_greedy t)) ∧
      ∃ T₀ : ℕ, ∀ T ≥ T₀,
        (Δ / 2) * (T : ℝ) ≤
          expectedCumulativeRegret R (epsGreedySchedule c (Fintype.card (Fin 2))) a_greedy T := by
  let R : Fin 2 → ℝ := fun a ↦ if a = 0 then 1 else 1 - Δ
  let Q : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 - Δ / 2
  let a_greedy : ℕ → Fin 2 := fun _ ↦ 1
  have hR0 : R 0 = 1 := rfl
  have hR1 : R 1 = 1 - Δ := rfl
  have hopt : optimalMeanReward R = 1 := by
    apply le_antisymm
    · refine (Finset.sup'_le_iff Finset.univ_nonempty R).mpr fun a _ ↦ ?_
      fin_cases a <;> simp [R, hΔ.le]
    · exact hR0 ▸ le_optimalMeanReward R 0
  have hgap0 : suboptimalityGap R 0 = 0 := by rw [suboptimalityGap_apply, hopt, hR0, sub_self]
  have hgap1 : suboptimalityGap R 1 = Δ := by rw [suboptimalityGap_apply, hopt, hR1]; ring
  have hnot_sep : ¬ RewardSeparationCondition R ε_rew := by
    intro hsep
    have hlt := hsep 1 (hgap1 ▸ hΔ)
    rw [hgap1] at hlt
    linarith
  have hprec : ∀ T : ℕ, RewardEstimationPrecision R Q ε_rew T := by
    intro T t _ a
    fin_cases a
    · dsimp [Q, R]
      have habs : |(1 - Δ / 2) - 1| = Δ / 2 := by
        rw [show (1 - Δ / 2) - 1 = -(Δ / 2) by ring, abs_neg, abs_of_pos (half_pos hΔ)]
      linarith
    · dsimp [Q, R]
      have habs : |(1 - Δ / 2) - (1 - Δ)| = Δ / 2 := by
        rw [show (1 - Δ / 2) - (1 - Δ) = Δ / 2 by ring, abs_of_pos (half_pos hΔ)]
      linarith
  have hgreedy : ∀ t : ℕ, ∀ a : Fin 2, Q t a ≤ Q t (a_greedy t) := fun _ _ ↦ le_rfl
  have hrate : Tendsto (fun T : ℕ ↦ (c / 2) * (1 + Real.log (T : ℝ)) / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_mul_one_add_log_div_atTop (c / 2)
  have hev : ∀ᶠ T : ℕ in atTop, (c / 2) * (1 + Real.log (T : ℝ)) / (T : ℝ) < 1 :=
    hrate.eventually (Iio_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T₁, hT₁⟩ := hev
  refine ⟨R, Q, a_greedy, hR0, hR1, hnot_sep, hprec, hgreedy, max 1 T₁, fun T hT ↦ ?_⟩
  have hT_ge_1 : 1 ≤ T := le_trans (le_max_left 1 T₁) hT
  have hT_ge_T1 : T₁ ≤ T := le_trans (le_max_right 1 T₁) hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hT_ge_1)
  have hsum_eps :
      ∑ t ∈ Finset.range T, epsGreedySchedule c (Fintype.card (Fin 2)) t ≤ (T : ℝ) := by
    have hlog := sum_epsGreedySchedule_le_log hc (Fintype.card_pos (α := Fin 2)) hT_ge_1
    have hcard2 : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
    rw [hcard2] at hlog
    have hlt1 : (c / 2) * (1 + Real.log (T : ℝ)) < (T : ℝ) :=
      (div_lt_one hT_pos).mp (hT₁ T hT_ge_T1)
    linarith
  have hreg_eq :
      expectedCumulativeRegret R (epsGreedySchedule c (Fintype.card (Fin 2))) a_greedy T =
        Δ * (T : ℝ) -
          (Δ / 2) * ∑ t ∈ Finset.range T, epsGreedySchedule c (Fintype.card (Fin 2)) t := by
    rw [expectedCumulativeRegret_apply]
    have hstep_eq : ∀ t : ℕ,
        expectedStepRegret R (epsGreedySchedule c (Fintype.card (Fin 2)) t) (a_greedy t) =
          Δ - (Δ / 2) * epsGreedySchedule c (Fintype.card (Fin 2)) t := by
      intro t
      rw [expectedStepRegret_apply]
      have hsum_gap : ∑ a : Fin 2, suboptimalityGap R a = Δ := by
        rw [Fin.sum_univ_two, hgap0, hgap1, zero_add]
      have hcard2 : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
      simp only [a_greedy, hgap1, hsum_gap, hcard2]
      ring
    simp_rw [hstep_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hreg_eq]
  nlinarith

end SeparationFailure

end Papers.arxiv_2509_04265
