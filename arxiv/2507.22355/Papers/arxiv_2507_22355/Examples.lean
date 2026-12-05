module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Jinyan Pan, "Markov Decision
   Processes with Value-at-Risk Criterion", arXiv:2507.22355, https://arxiv.org/abs/2507.22355.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22355.FiniteHorizonVaR
public import Papers.arxiv_2507_22355.SteadyStateVaR
public import Papers.arxiv_2507_22355.VaRMinimization

/-!
# Non-Vacuity Benchmarks and History-Dependent Separation ($\mathcal{M}_1$–$\mathcal{M}_4$)

Concrete non-vacuity and structural separation benchmarks for
Li Xia and Jinyan Pan, *Markov Decision Processes with Value-at-Risk Criterion*
(`arXiv:2507.22355`):

1. A self-contained 3-state, 2-action ergodic finite MDP (`ex1MDP`) showing strictly positive
   transition kernels, explicit stationary distributions, exact steady-state VaR computations, and
   strict improvement under Algorithm 1 (`ex1_steadyVaR_strict_improve`), plus joint non-vacuity
   of steady-state and finite-horizon VaR minimization (`ex1_ex2_minimization_nonvacuous`);
2. A self-contained 3-state, 2-action finite-horizon MDP (`ex2MDP`) witnessing finite-step
   optimal termination of Algorithm 2 (`ex2_dh_nonvacuous`);
3. A 5-state, 2-action horizon-4 MDP (`ex3MDP`) formally witnessing the Remark after Lemma 4
   (Section 4, lines 1439–1451 of `VaR_MDP_v11.tex`): a
   deterministic history-dependent policy `ex3DHPolicy` strictly outperforms every randomized (and
   deterministic) Markov policy on both the auxiliary probabilistic minimization problem
   $\hat{\mathcal{M}}_2(5)$ and the finite-horizon VaR maximization problem $\mathcal{M}_2$
   (`ex3_dh_strictly_beats_all_rm`).

## Main declarations

- `Papers.«arxiv-2507.22355».ex1MDP`, `Papers.«arxiv-2507.22355».ex1MDP_isErgodic`: genuine
  3-state, 2-action ergodic finite MDP (`S = Fin 3`, `A = Fin 2`), proved ergodic via positive
  transition matrices and irreducibility/aperiodicity.
- `Papers.«arxiv-2507.22355».ex1Policy0`, `Papers.«arxiv-2507.22355».ex1Policy1`,
  `Papers.«arxiv-2507.22355».ex1_steadyVaR_strict_improve`: explicit verification that
  Algorithm 1 strictly improves steady-state VaR across policies on `ex1MDP`.
- `Papers.«arxiv-2507.22355».ex2MDP`, `Papers.«arxiv-2507.22355».ex2_dh_nonvacuous`,
  `Papers.«arxiv-2507.22355».ex1_ex2_minimization_nonvacuous`: genuine 3-state, 2-action finite
  MDP with horizon $T = 2$ and $\alpha = 3 / 4$, witnessing joint non-vacuity of $\mathcal{M}_2$,
  $\mathcal{M}_3$, and $\mathcal{M}_4$.
- `Papers.«arxiv-2507.22355».ex3MDP`, `Papers.«arxiv-2507.22355».ex3DHPolicy`,
  `Papers.«arxiv-2507.22355».ex3_dh_strictly_beats_all_rm`: 5-state, 2-action horizon-4 finite
  MDP proving strict superiority of $\mathcal{U}^{\mathrm{DH}}$ over all Markov policies
  $\mathcal{U}^{\mathrm{RM}}$ and $\mathcal{U}^{\mathrm{DM}}$.

## Source correspondence

- `VaR_MDP_v11.tex`, Section 4 Remark after Lemma 4
  (lines 1439–1451): `ex3MDP`, `ex3DHPolicy`, `ex3_dh_strictly_beats_all_rm`.
- Joint non-vacuity benchmarks for Sections 3–5 (`M_1`–`M_4`): `ex1MDP`, `ex1MDP_isErgodic`,
  `ex1_steadyVaR_strict_improve`, `ex2MDP`, `ex2_dh_nonvacuous`,
  `ex1_ex2_minimization_nonvacuous`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2507_22355

noncomputable section

section Example1SteadyStateMDP

/-- Reward matrix for the steady-state non-vacuity benchmark `ex1MDP`: 3 states, 2 actions,
taking values in `{1, 2, 3, 4, 5, 6}`. -/
def ex1Reward (s : Fin 3) (a : Fin 2) : ℝ :=
  match s, a with
  | 0, 0 => 1
  | 0, 1 => 3
  | 1, 0 => 2
  | 1, 1 => 5
  | 2, 0 => 4
  | 2, 1 => 6

/-- Transition kernel for `ex1MDP`: strictly positive transition probabilities between all
states under every action, guaranteeing irreducibility and aperiodicity (ergodicity) under
every randomized stationary policy. -/
def ex1Trans (s : Fin 3) (a : Fin 2) (s' : Fin 3) : ℝ :=
  match s, a, s' with
  | _, 0, 0 => 1 / 2 | _, 0, 1 => 1 / 4 | _, 0, 2 => 1 / 4
  | _, 1, 0 => 1 / 4 | _, 1, 1 => 3 / 8 | _, 1, 2 => 3 / 8

/-- Concrete 3-state, 2-action ergodic finite MDP benchmark for $\mathcal{M}_1$ and
$\mathcal{M}_3$. -/
def ex1MDP : FiniteMDP (Fin 3) (Fin 2) where
  adm _ := Finset.univ
  adm_nonempty _ := Finset.univ_nonempty
  reward := ex1Reward
  trans := ex1Trans
  trans_nonneg s a _ s' := by
    fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num [ex1Trans]
  trans_sum_eq_one s a _ := by
    fin_cases s <;> fin_cases a <;> norm_num [ex1Trans, Fin.sum_univ_three]

private lemma ex1Trans_ge_quarter (s : Fin 3) (a : Fin 2) (s' : Fin 3) :
    (1 / 4 : ℝ) ≤ ex1Trans s a s' := by
  fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num [ex1Trans]

/-- Every randomized stationary policy on `ex1MDP` has strictly positive transition matrix
(`≥ 1 / 4` everywhere), hence is primitive, irreducible, and aperiodic (ergodic). -/
theorem ex1MDP_isErgodic : ex1MDP.IsErgodic := by
  rw [FiniteMDP.isErgodic_iff]
  refine ⟨⟨0⟩, fun u ↦ ?_⟩
  have hpos : ∀ s s' : Fin 3, 0 < ex1MDP.policyMatrix u s s' := fun s s' ↦ by
    rw [FiniteMDP.policyMatrix_apply]
    have hsum1 : ∑ a ∈ ex1MDP.adm s, (u.decide s a).toReal = 1 := u.sum_adm_toReal_eq_one s
    calc (0 : ℝ) < 1 / 4 := by norm_num
      _ = ∑ a ∈ ex1MDP.adm s, (u.decide s a).toReal * (1 / 4) := by
        rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ ∑ a ∈ ex1MDP.adm s, (u.decide s a).toReal * ex1MDP.trans s a s' := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact ex1Trans_ge_quarter s a s'
  have hprim : (ex1MDP.policyMatrix u).IsPrimitive :=
    ⟨(isStochasticMatrix_policyMatrix ex1MDP u).nonneg, 1, one_pos, fun s s' ↦ by
      simpa [pow_one] using hpos s s'⟩
  exact (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp hprim

/-- Deterministic stationary policy `d₀(s) ≡ 0` on `ex1MDP`. -/
def ex1Policy0 : DSPolicy ex1MDP where
  decide _ := 0
  mem_adm _ := Finset.mem_univ _

@[simp]
lemma ex1Policy0_decide (s : Fin 3) : ex1Policy0.decide s = 0 := rfl

/-- Deterministic stationary policy `d₁(s) ≡ 1` on `ex1MDP`. -/
def ex1Policy1 : DSPolicy ex1MDP where
  decide _ := 1
  mem_adm _ := Finset.mem_univ _

@[simp]
lemma ex1Policy1_decide (s : Fin 3) : ex1Policy1.decide s = 1 := rfl

private lemma ex1Policy0_stationary :
    ex1MDP.steadyStateDist ex1MDP_isErgodic ex1Policy0.toRSPolicy =
      ![1 / 2, 1 / 4, 1 / 4] := by
  have hP := ex1MDP_isErgodic.isUnichain ex1Policy0.toRSPolicy
  rw [FiniteMDP.steadyStateDist_def]
  refine (Matrix.IsUnichain.eq_stationary hP ?_ ?_).symm
  · refine isProbDist_iff.mpr ⟨fun s ↦ by fin_cases s <;> norm_num, ?_⟩
    norm_num [Fin.sum_univ_three]
  · rw [isStationaryMeasure_iff]
    ext s'
    have hentry : ∀ s : Fin 3, ex1MDP.policyMatrix ex1Policy0.toRSPolicy s s' =
        ex1Trans s 0 s' := fun s ↦ by
      rw [FiniteMDP.policyMatrix_apply, Finset.sum_eq_single (0 : Fin 2)]
      · rw [DSPolicy.toRSPolicy_decide, ex1Policy0_decide]
        have htr : ex1MDP.trans s 0 s' = ex1Trans s 0 s' := rfl
        simp [htr]
      · intro a _ ha
        simp [DSPolicy.toRSPolicy_decide, PMF.pure_apply, ha]
      · intro hnot; exact absurd (Finset.mem_univ 0) hnot
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hentry]
    fin_cases s' <;> norm_num [ex1Trans]

private lemma ex1Policy1_stationary :
    ex1MDP.steadyStateDist ex1MDP_isErgodic ex1Policy1.toRSPolicy =
      ![1 / 4, 3 / 8, 3 / 8] := by
  have hP := ex1MDP_isErgodic.isUnichain ex1Policy1.toRSPolicy
  rw [FiniteMDP.steadyStateDist_def]
  refine (Matrix.IsUnichain.eq_stationary hP ?_ ?_).symm
  · refine isProbDist_iff.mpr ⟨fun s ↦ by fin_cases s <;> norm_num, ?_⟩
    norm_num [Fin.sum_univ_three]
  · rw [isStationaryMeasure_iff]
    ext s'
    have hentry : ∀ s : Fin 3, ex1MDP.policyMatrix ex1Policy1.toRSPolicy s s' =
        ex1Trans s 1 s' := fun s ↦ by
      rw [FiniteMDP.policyMatrix_apply, Finset.sum_eq_single (1 : Fin 2)]
      · rw [DSPolicy.toRSPolicy_decide, ex1Policy1_decide]
        have htr : ex1MDP.trans s 1 s' = ex1Trans s 1 s' := rfl
        simp [htr]
      · intro a _ ha
        simp [DSPolicy.toRSPolicy_decide, PMF.pure_apply, ha]
      · intro hnot; exact absurd (Finset.mem_univ 1) hnot
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hentry]
    fin_cases s' <;> norm_num [ex1Trans]

/-- On `ex1MDP` with confidence level $\alpha = 3/4$:
- under `ex1Policy0`, $F^{u_0}(2) = 3/4 \ge \alpha$ and $F^{u_0}(1) = 1/2 < \alpha$, so
  $\mathrm{VaR}^{u_0} = 2$;
- under `ex1Policy1`, $F^{u_1}(5) = 5/8 < \alpha$ and $F^{u_1}(6) = 1 \ge \alpha$, so
  $\mathrm{VaR}^{u_1} = 6$;
hence `ex1Policy1` strictly improves steady-state VaR over `ex1Policy0`, and steady-state VaR
policy iteration (`steadyVaRMax_pi_terminates_optimal`) terminates at an optimal deterministic
stationary policy. -/
theorem ex1_steadyVaR_strict_improve :
    ex1MDP.steadyVaR ex1MDP_isErgodic (3 / 4) ex1Policy0.toRSPolicy = 2 ∧
    ex1MDP.steadyVaR ex1MDP_isErgodic (3 / 4) ex1Policy1.toRSPolicy = 6 ∧
    ex1MDP.steadyVaR ex1MDP_isErgodic (3 / 4) ex1Policy0.toRSPolicy <
      ex1MDP.steadyVaR ex1MDP_isErgodic (3 / 4) ex1Policy1.toRSPolicy := by
  have hα : (3 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hF0 : ∀ η : ℝ, ex1MDP.steadyCdf ex1MDP_isErgodic ex1Policy0.toRSPolicy η =
      (if (1 : ℝ) ≤ η then 1 / 2 else 0) + (if (2 : ℝ) ≤ η then 1 / 4 else 0) +
        (if (4 : ℝ) ≤ η then 1 / 4 else 0) := fun η ↦ by
    rw [ex1MDP.steadyCdf_eq_sum_adm ex1MDP_isErgodic ex1Policy0.toRSPolicy η]
    have hst : ∀ s : Fin 3,
        ex1MDP.steadyStateDist ex1MDP_isErgodic ex1Policy0.toRSPolicy s =
          ![1 / 2, 1 / 4, 1 / 4] s := fun s ↦ congrFun ex1Policy0_stationary s
    have hadm : ∀ s : Fin 3, ex1MDP.adm s = Finset.univ := fun _ ↦ rfl
    simp_rw [hadm, Fin.sum_univ_three, Fin.sum_univ_two, FiniteMDP.steadyStateActionDist_def,
      DSPolicy.toRSPolicy_decide, hst, PMF.pure_apply]
    have hr00 : ex1MDP.reward 0 0 = 1 := rfl
    have hr10 : ex1MDP.reward 1 0 = 2 := rfl
    have hr20 : ex1MDP.reward 2 0 = 4 := rfl
    simp only [ex1Policy0_decide, Fin.isValue, ↓reduceIte, ENNReal.toReal_one, one_ne_zero,
      ENNReal.toReal_zero, mul_zero, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hr00, hr10, hr20]
    split_ifs <;> norm_num
  have hF1 : ∀ η : ℝ, ex1MDP.steadyCdf ex1MDP_isErgodic ex1Policy1.toRSPolicy η =
      (if (3 : ℝ) ≤ η then 1 / 4 else 0) + (if (5 : ℝ) ≤ η then 3 / 8 else 0) +
        (if (6 : ℝ) ≤ η then 3 / 8 else 0) := fun η ↦ by
    rw [ex1MDP.steadyCdf_eq_sum_adm ex1MDP_isErgodic ex1Policy1.toRSPolicy η]
    have hst : ∀ s : Fin 3,
        ex1MDP.steadyStateDist ex1MDP_isErgodic ex1Policy1.toRSPolicy s =
          ![1 / 4, 3 / 8, 3 / 8] s := fun s ↦ congrFun ex1Policy1_stationary s
    have hadm : ∀ s : Fin 3, ex1MDP.adm s = Finset.univ := fun _ ↦ rfl
    simp_rw [hadm, Fin.sum_univ_three, Fin.sum_univ_two, FiniteMDP.steadyStateActionDist_def,
      DSPolicy.toRSPolicy_decide, hst, PMF.pure_apply]
    have hr01 : ex1MDP.reward 0 1 = 3 := rfl
    have hr11 : ex1MDP.reward 1 1 = 5 := rfl
    have hr21 : ex1MDP.reward 2 1 = 6 := rfl
    simp only [ex1Policy1_decide, Fin.isValue, ↓reduceIte, ENNReal.toReal_one, zero_ne_one,
      ENNReal.toReal_zero, mul_zero, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hr01, hr11, hr21]
    split_ifs <;> norm_num
  have hvar0 : ex1MDP.steadyVaR ex1MDP_isErgodic (3 / 4) ex1Policy0.toRSPolicy = 2 := by
    refine le_antisymm ?_ (le_of_forall_lt fun η hη ↦ ?_)
    · rw [ex1MDP.steadyVaR_le_iff ex1MDP_isErgodic hα, hF0 2]
      norm_num
    · rw [ex1MDP.lt_steadyVaR_iff ex1MDP_isErgodic hα, hF0 η]
      have h2 : ¬ (2 ≤ η) := not_le.mpr hη
      have h4 : ¬ (4 ≤ η) := not_le.mpr (by linarith)
      simp only [h2, h4, ↓reduceIte]
      split_ifs <;> norm_num
  have hvar1 : ex1MDP.steadyVaR ex1MDP_isErgodic (3 / 4) ex1Policy1.toRSPolicy = 6 := by
    refine le_antisymm ?_ (le_of_forall_lt fun η hη ↦ ?_)
    · rw [ex1MDP.steadyVaR_le_iff ex1MDP_isErgodic hα, hF1 6]
      norm_num
    · rw [ex1MDP.lt_steadyVaR_iff ex1MDP_isErgodic hα, hF1 η]
      have h6 : ¬ (6 ≤ η) := not_le.mpr hη
      simp only [h6, ↓reduceIte]
      split_ifs <;> norm_num
  exact ⟨hvar0, hvar1, by rw [hvar0, hvar1]; norm_num⟩

end Example1SteadyStateMDP

section Example2FiniteHorizonMDP

/-- Reward matrix for the finite-horizon non-vacuity benchmark `ex2MDP`: 3 states, 2 actions. -/
def ex2Reward (s : Fin 3) (a : Fin 2) : ℝ :=
  match s, a with
  | 0, 0 => 0
  | 0, 1 => 2
  | 1, 0 => 1
  | 1, 1 => 4
  | 2, 0 => 2
  | 2, 1 => 0

/-- Transition kernel for `ex2MDP` (`T = 2`): from state `0`, action `0` gives deterministic
reward `0` and transitions equally to states `1` and `2`, while action `1` gives reward `2`
and loops or moves to `1`. -/
def ex2Trans (s : Fin 3) (a : Fin 2) (s' : Fin 3) : ℝ :=
  match s, a, s' with
  | 0, 0, 0 => 0     | 0, 0, 1 => 1 / 2 | 0, 0, 2 => 1 / 2
  | 0, 1, 0 => 1 / 2 | 0, 1, 1 => 1 / 2 | 0, 1, 2 => 0
  | 1, 0, 0 => 0     | 1, 0, 1 => 1     | 1, 0, 2 => 0
  | 1, 1, 0 => 1 / 2 | 1, 1, 1 => 0     | 1, 1, 2 => 1 / 2
  | 2, 0, 0 => 0     | 2, 0, 1 => 0     | 2, 0, 2 => 1
  | 2, 1, 0 => 1     | 2, 1, 1 => 0     | 2, 1, 2 => 0

/-- Concrete 3-state, 2-action finite MDP benchmark for $\mathcal{M}_2$ and $\mathcal{M}_4$. -/
def ex2MDP : FiniteMDP (Fin 3) (Fin 2) where
  adm _ := Finset.univ
  adm_nonempty _ := Finset.univ_nonempty
  reward := ex2Reward
  trans := ex2Trans
  trans_nonneg s a _ s' := by
    fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num [ex2Trans]
  trans_sum_eq_one s a _ := by
    fin_cases s <;> fin_cases a <;> norm_num [ex2Trans, Fin.sum_univ_three]

/-- Finite-horizon policy-iteration non-vacuity witness on `ex2MDP` at `T = 2`, `α = 3 / 4`,
`s₀ = 0`, verifying that `horizonVaRMax_pi_terminates_optimal` produces a valid optimal policy in
`DHPolicy ex2MDP` whose `horizonVaR` equals `horizonOptimalVaR`. -/
theorem ex2_dh_nonvacuous :
    let u₀ : DHPolicy ex2MDP := ⟨fun _ _ ↦ 0, fun _ _ ↦ Finset.mem_univ _⟩
    ∃ n ≤ Fintype.card (FiniteDHPolicy ex2MDP 2),
      ex2MDP.horizonVaR 2 (3 / 4)
        (horizonVaRMaxPiTrace ex2MDP 2 (3 / 4) 0 u₀ n).toRHPolicy 0 =
        ex2MDP.horizonOptimalVaR 2 (3 / 4) 0 := by
  have hα : (3 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let u₀ : DHPolicy ex2MDP := ⟨fun _ _ ↦ 0, fun _ _ ↦ Finset.mem_univ _⟩
  obtain ⟨n, hn, _, hopt⟩ := horizonVaRMax_pi_terminates_optimal ex2MDP 2 hα 0 u₀
  exact ⟨n, hn, hopt⟩

/-- Joint non-vacuity witness for steady-state VaR minimization ($\mathcal{M}_3$) and
finite-horizon VaR minimization ($\mathcal{M}_4$) on `ex1MDP` and `ex2MDP`. -/
theorem ex1_ex2_minimization_nonvacuous :
    (∃ uMin : DSPolicy ex1MDP,
      ex1MDP.steadyVaR ex1MDP_isErgodic (3 / 4) uMin.toRSPolicy =
        ex1MDP.steadyMinVaR ex1MDP_isErgodic (3 / 4)) ∧
    (∃ uMin2 : DHPolicy ex2MDP,
      ex2MDP.horizonVaR 2 (3 / 4) uMin2.toRHPolicy 0 =
        ex2MDP.horizonMinVaR 2 (3 / 4) 0) := by
  have hα : (3 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨exists_dsPolicy_steadyVaR_eq_steadyMinVaR ex1MDP_isErgodic hα,
    exists_dhPolicy_horizonVaR_eq_horizonMinVaR ex2MDP 2 hα 0⟩

end Example2FiniteHorizonMDP

section Example3HistoryDependenceSeparation

/-- Admissible action sets for `ex3MDP`: state `3` permits actions `{0, 1}`, while states
`0, 1, 2, 4` only admit action `0`. -/
def ex3Adm (s : Fin 5) : Finset (Fin 2) :=
  if s = 3 then Finset.univ else {0}

/-- Instantaneous reward matrix for `ex3MDP`: `0 ↦ 0`, `1 ↦ 0`, `2 ↦ 5`, `(3, 0) ↦ 0`,
`(3, 1) ↦ 3`, and `4 ↦ 6`. -/
def ex3Reward (s : Fin 5) (a : Fin 2) : ℝ :=
  match s, a with
  | 0, _ => 0
  | 1, _ => 0
  | 2, _ => 5
  | 3, 0 => 0
  | 3, 1 => 3
  | 4, _ => 6

/-- Transition probabilities for `ex3MDP`: from `0`, action `0` branches equally to `1` and `2`,
both moving deterministically to `3`; at `3`, action `0` branches equally to `1` and `4` whereas
action `1` transitions deterministically to `1`; state `4` absorbs at `4`. -/
def ex3Trans (s : Fin 5) (a : Fin 2) (s' : Fin 5) : ℝ :=
  match s, a, s' with
  | 0, _, 1 => 1 / 2
  | 0, _, 2 => 1 / 2
  | 0, _, _ => 0
  | 1, _, 3 => 1
  | 1, _, _ => 0
  | 2, _, 3 => 1
  | 2, _, _ => 0
  | 3, 0, 1 => 1 / 2
  | 3, 0, 4 => 1 / 2
  | 3, 0, _ => 0
  | 3, 1, 1 => 1
  | 3, 1, _ => 0
  | 4, _, 4 => 1
  | 4, _, _ => 0

/-- Genuine 5-state, 2-action finite MDP witnessing strict separation of
$\mathcal{U}^{\mathrm{DH}}$ from Markov policies $\mathcal{U}^{\mathrm{RM}}$ and
$\mathcal{U}^{\mathrm{DM}}$ at horizon $T = 4$. -/
def ex3MDP : FiniteMDP (Fin 5) (Fin 2) where
  adm := ex3Adm
  adm_nonempty s := by fin_cases s <;> simp [ex3Adm]
  reward := ex3Reward
  trans := ex3Trans
  trans_nonneg s a _ s' := by
    fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num [ex3Trans]
  trans_sum_eq_one s a _ := by
    fin_cases s <;> fin_cases a <;> norm_num [ex3Trans, Fin.sum_univ_five]

private def ex3BranchA : History (Fin 5) (Fin 2) 2 :=
  ((History.nil 0).snoc 0 1).snoc 0 3

private def ex3BranchB : History (Fin 5) (Fin 2) 2 :=
  ((History.nil 0).snoc 0 2).snoc 0 3

/-- Deterministic history-dependent policy on `ex3MDP`: at `t = 2` in state `3`, selects action
`1` iff the previous state was `2` (accumulated reward `5`), and otherwise selects action `0`. -/
def ex3DHPolicy : DHPolicy ex3MDP where
  decide t h :=
    if ht : 1 < t then
      if h.last = 3 ∧ (h.pairs ⟨1, ht⟩).1 = 2 then 1 else 0
    else 0
  mem_adm t h := by
    split_ifs with ht h3
    · rw [h3.1]; simp [ex3MDP, ex3Adm]
    · by_cases hs : h.last = 3 <;> simp [ex3MDP, ex3Adm, hs]
    · by_cases hs : h.last = 3 <;> simp [ex3MDP, ex3Adm, hs]

private lemma ex3_decide_zero_of_ne_three (u : RHPolicy ex3MDP) (t : ℕ)
    (h : History (Fin 5) (Fin 2) t) (hne : h.last ≠ 3) :
    (u.decide t h 0).toReal = 1 := by
  have hadm : ex3MDP.adm h.last = {0} := by simp [ex3MDP, ex3Adm, hne]
  simpa [hadm] using u.sum_adm_toReal_eq_one t h

private lemma ex3_eval3 (u : RHPolicy ex3MDP) (η : ℝ) (h : History (Fin 5) (Fin 2) 3)
    (hne : h.last ≠ 3) :
    policyEvalFrom ex3MDP u 4
        (fun x ↦ by
          classical exact if ∑ i : Fin 4, ex3MDP.reward (x i).1 (x i).2 ≤ η then 1 else 0)
        3 h =
      by classical exact
        if (∑ i : Fin 3, ex3Reward (h.pairs i).1 (h.pairs i).2) + ex3Reward h.last 0 ≤ η
        then 1 else 0 := by
  classical
  rw [policyEvalFrom_lt ex3MDP u 4 _ (by omega)]
  have hadm : ex3MDP.adm h.last = {0} := by simp [ex3MDP, ex3Adm, hne]
  rw [hadm, Finset.sum_singleton, ex3_decide_zero_of_ne_three u 3 h hne, one_mul]
  have hconst : ∀ s' : Fin 5,
      policyEvalFrom ex3MDP u 4
        (fun x ↦ if ∑ i : Fin 4, ex3MDP.reward (x i).1 (x i).2 ≤ η then 1 else 0)
        4 (h.snoc 0 s') =
      if (∑ i : Fin 3, ex3Reward (h.pairs i).1 (h.pairs i).2) + ex3Reward h.last 0 ≤ η
      then 1 else 0 := fun s' ↦ by
    rw [policyEvalFrom_ge ex3MDP u 4 _ le_rfl]
    have hcoe : ∀ i : Fin 4, (⟨i.1, Nat.lt_of_lt_of_le i.2 le_rfl⟩ : Fin 4) = i := fun _ ↦ rfl
    simp_rw [hcoe]
    rw [Fin.sum_univ_castSucc]
    simp only [ex3MDP, History.snoc_pairs_castSucc]
    rw [History.snoc_pairs_last]
  simp_rw [hconst, ← Finset.sum_mul]
  have hmem0 : (0 : Fin 2) ∈ ex3MDP.adm h.last := by
    rw [hadm]; exact Finset.mem_singleton_self 0
  rw [ex3MDP.trans_sum_eq_one h.last 0 hmem0, one_mul]

private lemma ex3_eval2_branchA (u : RHPolicy ex3MDP) (η : ℝ) :
    let p := (u.decide 2 ex3BranchA 0).toReal
    policyEvalFrom ex3MDP u 4
        (fun x ↦ by
          classical exact if ∑ i : Fin 4, ex3MDP.reward (x i).1 (x i).2 ≤ η then 1 else 0)
        2 ex3BranchA =
      p * ((1 / 2 : ℝ) * (by classical exact if (0 : ℝ) ≤ η then 1 else 0) +
          (1 / 2 : ℝ) * (by classical exact if (6 : ℝ) ≤ η then 1 else 0)) +
        (1 - p) * (by classical exact if (3 : ℝ) ≤ η then 1 else 0) := by
  classical
  dsimp only
  rw [policyEvalFrom_lt ex3MDP u 4 _ (by omega)]
  have hadm : ex3MDP.adm ex3BranchA.last = Finset.univ := rfl
  have hp1 : (u.decide 2 ex3BranchA 1).toReal = 1 - (u.decide 2 ex3BranchA 0).toReal := by
    have hsum := u.sum_adm_toReal_eq_one 2 ex3BranchA
    rw [hadm, Fin.sum_univ_two] at hsum
    linarith
  rw [hadm, Fin.sum_univ_two, hp1]
  have hsumA : ∀ (a : Fin 2) (s' : Fin 5),
      ∑ i : Fin 3, ex3Reward ((ex3BranchA.snoc a s').pairs i).1
        ((ex3BranchA.snoc a s').pairs i).2 = ex3Reward 3 a := fun a s' ↦ by
    rw [Fin.sum_univ_three]
    have p0 : (ex3BranchA.snoc a s').pairs 0 = (0, 0) := rfl
    have p1 : (ex3BranchA.snoc a s').pairs 1 = (1, 0) := rfl
    have p2 : (ex3BranchA.snoc a s').pairs 2 = (3, a) := rfl
    rw [p0, p1, p2]
    norm_num [ex3Reward]
  have he1 : policyEvalFrom ex3MDP u 4
      (fun x ↦ if ∑ i : Fin 4, ex3MDP.reward (x i).1 (x i).2 ≤ η then 1 else 0)
      3 (ex3BranchA.snoc 0 1) = if (0 : ℝ) ≤ η then 1 else 0 := by
    rw [ex3_eval3 u η _ (by decide), hsumA]
    norm_num [History.snoc_last, ex3Reward]
  have he4 : policyEvalFrom ex3MDP u 4
      (fun x ↦ if ∑ i : Fin 4, ex3MDP.reward (x i).1 (x i).2 ≤ η then 1 else 0)
      3 (ex3BranchA.snoc 0 4) = if (6 : ℝ) ≤ η then 1 else 0 := by
    rw [ex3_eval3 u η _ (by decide), hsumA]
    norm_num [History.snoc_last, ex3Reward]
  have he1' : policyEvalFrom ex3MDP u 4
      (fun x ↦ if ∑ i : Fin 4, ex3MDP.reward (x i).1 (x i).2 ≤ η then 1 else 0)
      3 (ex3BranchA.snoc 1 1) = if (3 : ℝ) ≤ η then 1 else 0 := by
    rw [ex3_eval3 u η _ (by decide), hsumA]
    norm_num [History.snoc_last, ex3Reward]
  have hlast3 : ex3BranchA.last = 3 := rfl
  simp only [hlast3, Fin.sum_univ_five]
  have htr : ∀ a s', ex3MDP.trans 3 a s' = ex3Trans 3 a s' := fun _ _ ↦ rfl
  simp_rw [htr]
  simp only [ex3Trans, zero_mul, add_zero, zero_add, one_mul, he1, he4, he1']

private lemma ex3_eval2_branchB (u : RHPolicy ex3MDP) (η : ℝ) :
    let q := (u.decide 2 ex3BranchB 0).toReal
    policyEvalFrom ex3MDP u 4
        (fun x ↦ by
          classical exact if ∑ i : Fin 4, ex3MDP.reward (x i).1 (x i).2 ≤ η then 1 else 0)
        2 ex3BranchB =
      q * ((1 / 2 : ℝ) * (by classical exact if (5 : ℝ) ≤ η then 1 else 0) +
          (1 / 2 : ℝ) * (by classical exact if (11 : ℝ) ≤ η then 1 else 0)) +
        (1 - q) * (by classical exact if (8 : ℝ) ≤ η then 1 else 0) := by
  classical
  dsimp only
  rw [policyEvalFrom_lt ex3MDP u 4 _ (by omega)]
  have hadm : ex3MDP.adm ex3BranchB.last = Finset.univ := rfl
  have hq1 : (u.decide 2 ex3BranchB 1).toReal = 1 - (u.decide 2 ex3BranchB 0).toReal := by
    have hsum := u.sum_adm_toReal_eq_one 2 ex3BranchB
    rw [hadm, Fin.sum_univ_two] at hsum
    linarith
  rw [hadm, Fin.sum_univ_two, hq1]
  have hsumB : ∀ (a : Fin 2) (s' : Fin 5),
      ∑ i : Fin 3, ex3Reward ((ex3BranchB.snoc a s').pairs i).1
        ((ex3BranchB.snoc a s').pairs i).2 = 5 + ex3Reward 3 a := fun a s' ↦ by
    rw [Fin.sum_univ_three]
    have p0 : (ex3BranchB.snoc a s').pairs 0 = (0, 0) := rfl
    have p1 : (ex3BranchB.snoc a s').pairs 1 = (2, 0) := rfl
    have p2 : (ex3BranchB.snoc a s').pairs 2 = (3, a) := rfl
    rw [p0, p1, p2]
    norm_num [ex3Reward]
  have he1 : policyEvalFrom ex3MDP u 4
      (fun x ↦ if ∑ i : Fin 4, ex3MDP.reward (x i).1 (x i).2 ≤ η then 1 else 0)
      3 (ex3BranchB.snoc 0 1) = if (5 : ℝ) ≤ η then 1 else 0 := by
    rw [ex3_eval3 u η _ (by decide), hsumB]
    norm_num [History.snoc_last, ex3Reward]
  have he4 : policyEvalFrom ex3MDP u 4
      (fun x ↦ if ∑ i : Fin 4, ex3MDP.reward (x i).1 (x i).2 ≤ η then 1 else 0)
      3 (ex3BranchB.snoc 0 4) = if (11 : ℝ) ≤ η then 1 else 0 := by
    rw [ex3_eval3 u η _ (by decide), hsumB]
    norm_num [History.snoc_last, ex3Reward]
  have he1' : policyEvalFrom ex3MDP u 4
      (fun x ↦ if ∑ i : Fin 4, ex3MDP.reward (x i).1 (x i).2 ≤ η then 1 else 0)
      3 (ex3BranchB.snoc 1 1) = if (8 : ℝ) ≤ η then 1 else 0 := by
    rw [ex3_eval3 u η _ (by decide), hsumB]
    norm_num [History.snoc_last, ex3Reward]
  have hlast3 : ex3BranchB.last = 3 := rfl
  simp only [hlast3, Fin.sum_univ_five]
  have htr : ∀ a s', ex3MDP.trans 3 a s' = ex3Trans 3 a s' := fun _ _ ↦ rfl
  simp_rw [htr]
  simp only [ex3Trans, zero_mul, add_zero, zero_add, one_mul, he1, he4, he1']

private lemma ex3_horizonCdf_eq (u : RHPolicy ex3MDP) (η : ℝ) :
    let p := (u.decide 2 ex3BranchA 0).toReal
    let q := (u.decide 2 ex3BranchB 0).toReal
    ex3MDP.horizonCdf 4 u 0 η =
      (1 / 2 : ℝ) *
        (p * ((1 / 2 : ℝ) * (by classical exact if (0 : ℝ) ≤ η then 1 else 0) +
            (1 / 2 : ℝ) * (by classical exact if (6 : ℝ) ≤ η then 1 else 0)) +
          (1 - p) * (by classical exact if (3 : ℝ) ≤ η then 1 else 0)) +
      (1 / 2 : ℝ) *
        (q * ((1 / 2 : ℝ) * (by classical exact if (5 : ℝ) ≤ η then 1 else 0) +
            (1 / 2 : ℝ) * (by classical exact if (11 : ℝ) ≤ η then 1 else 0)) +
          (1 - q) * (by classical exact if (8 : ℝ) ≤ η then 1 else 0)) := by
  classical
  rw [FiniteMDP.horizonCdf_eq_policyEvalFrom]
  rw [policyEvalFrom_lt ex3MDP u 4 _ (by omega)]
  have hadm0 : ex3MDP.adm (History.nil (A := Fin 2) 0).last = {0} := by
    simp [ex3MDP, ex3Adm]
  rw [hadm0, Finset.sum_singleton, ex3_decide_zero_of_ne_three u 0 _ (by decide), one_mul]
  rw [History.nil_last]
  simp only [Fin.sum_univ_five]
  have h1 : policyEvalFrom ex3MDP u 4
      (fun x ↦ if ∑ i : Fin 4, ex3MDP.reward (x i).1 (x i).2 ≤ η then 1 else 0)
      1 ((History.nil 0).snoc 0 1) =
      policyEvalFrom ex3MDP u 4
        (fun x ↦ if ∑ i : Fin 4, ex3MDP.reward (x i).1 (x i).2 ≤ η then 1 else 0)
        2 ex3BranchA := by
    rw [policyEvalFrom_lt ex3MDP u 4 _ (by omega)]
    have hadm1 : ex3MDP.adm ((History.nil (A := Fin 2) 0).snoc 0 1).last = {0} := by
      simp [ex3MDP, ex3Adm]
    rw [hadm1, Finset.sum_singleton, ex3_decide_zero_of_ne_three u 1 _ (by decide), one_mul]
    rw [History.snoc_last]
    simp only [Fin.sum_univ_five]
    have htr : ∀ s', ex3MDP.trans 1 0 s' = ex3Trans 1 0 s' := fun _ ↦ rfl
    simp_rw [htr]
    simp only [ex3Trans, zero_mul, add_zero, zero_add, one_mul]
    rfl
  have h2 : policyEvalFrom ex3MDP u 4
      (fun x ↦ if ∑ i : Fin 4, ex3MDP.reward (x i).1 (x i).2 ≤ η then 1 else 0)
      1 ((History.nil 0).snoc 0 2) =
      policyEvalFrom ex3MDP u 4
        (fun x ↦ if ∑ i : Fin 4, ex3MDP.reward (x i).1 (x i).2 ≤ η then 1 else 0)
        2 ex3BranchB := by
    rw [policyEvalFrom_lt ex3MDP u 4 _ (by omega)]
    have hadm2 : ex3MDP.adm ((History.nil (A := Fin 2) 0).snoc 0 2).last = {0} := by
      simp [ex3MDP, ex3Adm]
    rw [hadm2, Finset.sum_singleton, ex3_decide_zero_of_ne_three u 1 _ (by decide), one_mul]
    rw [History.snoc_last]
    simp only [Fin.sum_univ_five]
    have htr : ∀ s', ex3MDP.trans 2 0 s' = ex3Trans 2 0 s' := fun _ ↦ rfl
    simp_rw [htr]
    simp only [ex3Trans, zero_mul, add_zero, zero_add, one_mul]
    rfl
  have htr0 : ∀ s', ex3MDP.trans 0 0 s' = ex3Trans 0 0 s' := fun _ ↦ rfl
  simp_rw [htr0]
  simp only [ex3Trans, zero_mul, add_zero, zero_add, h1, h2]
  rw [ex3_eval2_branchA u η, ex3_eval2_branchB u η]

/-- History-dependent separation benchmark: on `ex3MDP` at horizon $T = 4$,
initial state $s_0 = 0$, threshold $\lambda_0 = 5$, and confidence level $\alpha = 3 / 8$:
- `ex3DHPolicy` achieves $F^{u}(0, 5) = 1 / 4$ and $\mathrm{VaR}^u(0) = 6$;
- every randomized Markov policy $u^{\mathrm{RM}} \in \mathcal{U}^{\mathrm{RM}}$ (and hence every
  deterministic Markov policy $u^{\mathrm{DM}} \in \mathcal{U}^{\mathrm{DM}}$) has
  $F^{u^{\mathrm{RM}}}(0, 5) = 1 / 2$ and $\mathrm{VaR}^{u^{\mathrm{RM}}}(0) \le 5 < 6$.
Consequently, neither $\hat{\mathcal{M}}_2(\lambda_0)$ nor $\mathcal{M}_2$ can restrict its
policy search space to Markov policies. -/
theorem ex3_dh_strictly_beats_all_rm :
    ex3MDP.horizonCdf 4 ex3DHPolicy.toRHPolicy 0 5 = 1 / 4 ∧
    ex3MDP.horizonVaR 4 (3 / 8) ex3DHPolicy.toRHPolicy 0 = 6 ∧
    (∀ uRM : RMPolicy ex3MDP,
      ex3MDP.horizonCdf 4 uRM.toRHPolicy 0 5 = 1 / 2 ∧
      ex3MDP.horizonVaR 4 (3 / 8) uRM.toRHPolicy 0 ≤ 5 ∧
      ex3MDP.horizonVaR 4 (3 / 8) uRM.toRHPolicy 0 <
        ex3MDP.horizonVaR 4 (3 / 8) ex3DHPolicy.toRHPolicy 0) := by
  have hα : (3 / 8 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpDH : ex3DHPolicy.decide 2 ex3BranchA = 0 := rfl
  have hqDH : ex3DHPolicy.decide 2 ex3BranchB = 1 := rfl
  have hF_dh : ∀ η : ℝ,
      ex3MDP.horizonCdf 4 ex3DHPolicy.toRHPolicy 0 η =
        (1 / 4 : ℝ) * (by classical exact if (0 : ℝ) ≤ η then 1 else 0) +
        (1 / 4 : ℝ) * (by classical exact if (6 : ℝ) ≤ η then 1 else 0) +
        (1 / 2 : ℝ) * (by classical exact if (8 : ℝ) ≤ η then 1 else 0) := fun η ↦ by
    classical
    rw [ex3_horizonCdf_eq ex3DHPolicy.toRHPolicy η]
    simp only [DHPolicy.toRHPolicy_decide, hpDH, hqDH, PMF.pure_apply, ↓reduceIte,
      ENNReal.toReal_one, zero_ne_one, ENNReal.toReal_zero]
    ring
  have hF_dh_5 : ex3MDP.horizonCdf 4 ex3DHPolicy.toRHPolicy 0 5 = 1 / 4 := by
    rw [hF_dh 5]
    norm_num
  have hvar_dh : ex3MDP.horizonVaR 4 (3 / 8) ex3DHPolicy.toRHPolicy 0 = 6 := by
    refine le_antisymm ?_ (le_of_forall_lt fun η hη ↦ ?_)
    · rw [ex3MDP.horizonVaR_le_iff 4 hα _ 0 6, hF_dh 6]
      norm_num
    · rw [ex3MDP.lt_horizonVaR_iff 4 hα _ 0 η, hF_dh η]
      have h6 : ¬ ((6 : ℝ) ≤ η) := not_le.mpr hη
      have h8 : ¬ ((8 : ℝ) ≤ η) := not_le.mpr (by linarith)
      simp only [h6, h8, ↓reduceIte]
      split_ifs <;> norm_num
  refine ⟨hF_dh_5, hvar_dh, fun uRM ↦ ?_⟩
  have hpq : (uRM.toRHPolicy.decide 2 ex3BranchA 0).toReal =
      (uRM.toRHPolicy.decide 2 ex3BranchB 0).toReal := rfl
  have hF_rm_5 : ex3MDP.horizonCdf 4 uRM.toRHPolicy 0 5 = 1 / 2 := by
    classical
    rw [ex3_horizonCdf_eq uRM.toRHPolicy 5, hpq]
    norm_num
    ring
  have hvar_rm_le : ex3MDP.horizonVaR 4 (3 / 8) uRM.toRHPolicy 0 ≤ 5 := by
    rw [ex3MDP.horizonVaR_le_iff 4 hα _ 0 5, hF_rm_5]
    norm_num
  exact ⟨hF_rm_5, hvar_rm_le, hvar_rm_le.trans_lt (by rw [hvar_dh]; norm_num)⟩

end Example3HistoryDependenceSeparation

end

end Papers.arxiv_2507_22355
