module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia,
   "Team Variance Optimization of n-Player Stochastic Games with Separately Controlled Chains",
   arXiv:2507.22335 (v1, 2025-07-30), https://arxiv.org/abs/2507.22335v1.
   Original paper copyright (c) 2025 Li Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2507_22335.BilevelEquilibrium

/-!
# Multi-Microgrid Energy Management Model and Strictly Ergodic Two-Player Benchmark

Three-microgrid energy management model from Section 4 of Li Xia's preprint *Team Variance
Optimization of $n$-Player Stochastic Games with Separately Controlled Chains*
(`arXiv:2507.22335v1`), together with intended-domain joint non-vacuity benchmarks for Theorems 1
and 2 on a two-player strictly ergodic stochastic game, proved under standard Lean axioms:

1. **Microgrid states, actions, feasibility, battery dynamics, and rewards**: 3 microgrids
   (`Fin 3`), wind levels `Fin 6`, battery levels `Fin 6` ($B_{\max} = 5$), actions `Fin 5` mapped
   via `microgridActionVal` to $\{-2,-1,0,1,2\}$ MW, feasibility `IsFeasibleMicrogridAction`,
   clamped update `nextBatteryLevel`, demands `microgridDemand` ($2, 5/2, 2$), raw exchanged power
   `microgridRawReward`, and wind-abandonment-capped reward `microgridReward`.
2. **Wind transition matrices and separately controlled dynamics**: exact entries of
   $P_{g,1}, P_{g,2}, P_{g,3}$ (`windTransitionMatrix`), positivity, stochasticity, irreducibility,
   `microgridKernel`, `jointMicrogridTransition`, `separatelyControlledKernel` identification, and
   `isSeparatelyControlled_microgrid`.
3. **Ergodic vs. non-unichain feasible microgrid policies**: `balancedMicrogridPolicy` and
   `balancedMicrogridProfile` induce irreducible, unichain 36-state chains on all 3 microgrids with
   well-defined `microgridBalancedTeamMean` and `microgridBalancedTeamVar`
   (`0 ≤ microgridBalancedTeamVar`), whereas `idleMicrogridPolicy` is non-unichain.
4. **Two-player strictly ergodic stochastic game and joint non-vacuity**: `twoPlayerErgodicKernel`
   and `twoPlayerErgodicReward` satisfy `IsErgodicMDP`, yield strictly distinct stationary team
   variances (`11 / 8 ≠ 19 / 8`), and jointly instantiate Theorems 1 and 2 under
   `uniformTwoPlayerDist`.

## Main declarations

* `microgridActionVal`, `IsFeasibleMicrogridAction`, `nextBatteryLevel`,
  `nextBatteryLevel_val_of_feasible`, `microgridDemand`, `microgridRawReward`, `microgridReward`.
* `windTransitionEntry`, `windTransitionMatrix`, `windTransitionMatrix_pos`,
  `isStochasticMatrix_windTransitionMatrix`, `isIrreducible_windTransitionMatrix`,
  `isUnichain_windTransitionMatrix`.
* `microgridKernel`, `isMDPTransitionKernel_microgridKernel`, `jointMicrogridTransition`,
  `isMDPTransitionKernel_jointMicrogridTransition`,
  `jointMicrogridTransition_eq_separatelyControlledKernel`, `isSeparatelyControlled_microgrid`.
* `balancedMicrogridPolicy`, `isFeasible_balancedMicrogridPolicy`,
  `isIrreducible_microgridKernel_balancedMicrogridPolicy`,
  `isUnichain_microgridKernel_balancedMicrogridPolicy`,
  `policyStationary_balancedMicrogridPolicy_pos`, `balancedMicrogridProfile`,
  `isIrreducible_balancedMicrogridProfile`, `isUnichain_balancedMicrogridProfile`,
  `microgridBalancedTeamMean`, `microgridBalancedTeamVar`, `microgridBalancedTeamVar_nonneg`,
  `jointTeamHistoryVar_balancedMicrogridProfile`, `idleMicrogridPolicy`,
  `isFeasible_idleMicrogridPolicy`, `not_isUnichain_microgridKernel_idlePolicy`.
* `twoPlayerErgodicKernel`, `twoPlayerErgodicReward`, `isErgodicMDP_twoPlayerErgodicKernel`,
  `isIrreducible_twoPlayerErgodicKernel_stochastic`, `isUnichainMDP_twoPlayerErgodicKernel`,
  `twoPlayerErgodic_teamVar_nontrivial`, `uniformTwoPlayerDist`, `isProbDist_uniformTwoPlayerDist`,
  `twoPlayerErgodic_bilevel_jointTeamHistoryVar`,
  `twoPlayerErgodic_exists_optimal_and_pureNashEq`.

## Source correspondence

Corresponds to `TeamVarianceGame_v3.tex` (`arXiv:2507.22335v1`):
* `\label{section_experiment}`, `\label{table2}`: microgrid parameters, states,
  actions, battery constraints, demands, capped rewards, $P_{g,1}, P_{g,2}, P_{g,3}$, and team
  variance (`microgridBalancedTeamMean`, `microgridBalancedTeamVar`).
* `\label{assm_1}`, `\label{assm_2}`: separately controlled microgrid chains
  (`jointMicrogridTransition_eq_separatelyControlledKernel`, `isSeparatelyControlled_microgrid`).
* `\label{theorem1}`, `\label{theorem2}`: joint non-vacuity on `(twoPlayerErgodicKernel,
  twoPlayerErgodicReward)` (`twoPlayerErgodic_bilevel_jointTeamHistoryVar`,
  `twoPlayerErgodic_exists_optimal_and_pureNashEq`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_22335

open Finset Matrix ProbabilityTheory
open scoped BigOperators

/-! ### 1. Microgrid State, Action, Feasibility, Battery Update, and Rewards -/

section MicrogridBasics

/-- Physical battery discharging/charging power $a_i \in \{-2, -1, 0, 1, 2\}$ (in MW) associated
with an encoded action `a : Fin 5`. Positive values discharge; negative values charge. -/
def microgridActionVal (a : Fin 5) : ℤ := (a.val : ℤ) - 2
lemma microgridActionVal_def (a : Fin 5) : microgridActionVal a = (a.val : ℤ) - 2 := rfl
@[simp, grind =] lemma microgridActionVal_apply (a : Fin 5) :
    microgridActionVal a = (a.val : ℤ) - 2 := rfl

/-- Every microgrid action value lies in $[-2, 2]$. -/
lemma microgridActionVal_bounds (a : Fin 5) :
    -2 ≤ microgridActionVal a ∧ microgridActionVal a ≤ 2 := by
  have := a.isLt; rw [microgridActionVal_apply]; omega

/-- Action feasibility constraint $B_i - B_{\max} \le a_i \le B_i$ with $B_{\max} = 5$ for a
microgrid battery at storage level `b : Fin 6`. -/
def IsFeasibleMicrogridAction (b : Fin 6) (a : Fin 5) : Prop :=
  (b.val : ℤ) - 5 ≤ microgridActionVal a ∧ microgridActionVal a ≤ (b.val : ℤ)
lemma isFeasibleMicrogridAction_def (b : Fin 6) (a : Fin 5) :
    IsFeasibleMicrogridAction b a =
      ((b.val : ℤ) - 5 ≤ microgridActionVal a ∧ microgridActionVal a ≤ (b.val : ℤ)) := rfl
@[simp, grind =] lemma isFeasibleMicrogridAction_iff (b : Fin 6) (a : Fin 5) :
    IsFeasibleMicrogridAction b a ↔
      (b.val : ℤ) - 5 ≤ microgridActionVal a ∧ microgridActionVal a ≤ (b.val : ℤ) := Iff.rfl

/-- Equivalence between `IsFeasibleMicrogridAction b a` and $0 \le B_i - a_i \le 5$. -/
theorem isFeasibleMicrogridAction_iff_next_bounds (b : Fin 6) (a : Fin 5) :
    IsFeasibleMicrogridAction b a ↔
      0 ≤ (b.val : ℤ) - microgridActionVal a ∧ (b.val : ℤ) - microgridActionVal a ≤ 5 := by
  rw [isFeasibleMicrogridAction_iff]; omega

/-- Deterministic next battery storage level `B_{t+1} = B_t - a_t`, clamped to `[0, 5]`. -/
def nextBatteryLevel (b : Fin 6) (a : Fin 5) : Fin 6 :=
  ⟨min 5 ((b.val : ℤ) - microgridActionVal a).toNat, by omega⟩
lemma nextBatteryLevel_def (b : Fin 6) (a : Fin 5) :
    nextBatteryLevel b a = ⟨min 5 ((b.val : ℤ) - microgridActionVal a).toNat, by omega⟩ := rfl
@[simp, grind =] lemma nextBatteryLevel_val (b : Fin 6) (a : Fin 5) :
    (nextBatteryLevel b a).val = min 5 ((b.val : ℤ) - microgridActionVal a).toNat := rfl

/-- Whenever action `a` is feasible at `b`, `nextBatteryLevel b a` equals $B_t - a_t$. -/
theorem nextBatteryLevel_val_of_feasible {b : Fin 6} {a : Fin 5}
    (h : IsFeasibleMicrogridAction b a) :
    ((nextBatteryLevel b a).val : ℤ) = (b.val : ℤ) - microgridActionVal a := by
  rw [isFeasibleMicrogridAction_iff_next_bounds] at h; rw [nextBatteryLevel_val]; omega

/-- Constant electricity demand $D_i$ (in MW) of microgrid `i : Fin 3`: $2, 5/2, 2$. -/
noncomputable def microgridDemand : Fin 3 → ℝ
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5 / 2 | ⟨2, _⟩ => 2
@[simp, grind =] lemma microgridDemand_zero : microgridDemand 0 = 2 := rfl
@[simp, grind =] lemma microgridDemand_one : microgridDemand 1 = 5 / 2 := rfl
@[simp, grind =] lemma microgridDemand_two : microgridDemand 2 = 2 := rfl

/-- Raw exchanged power $G_i + a_i - D_i$ before applying the wind-abandonment cap. -/
noncomputable def microgridRawReward (i : Fin 3) (s : Fin 6 × Fin 6) (a : Fin 5) : ℝ :=
  (s.1.val : ℝ) + (microgridActionVal a : ℝ) - microgridDemand i
lemma microgridRawReward_def (i : Fin 3) (s : Fin 6 × Fin 6) (a : Fin 5) :
    microgridRawReward i s a = (s.1.val : ℝ) + (microgridActionVal a : ℝ) - microgridDemand i := rfl
@[simp, grind =]
lemma microgridRawReward_apply (i : Fin 3) (s : Fin 6 × Fin 6) (a : Fin 5) :
    microgridRawReward i s a = (s.1.val : ℝ) + (microgridActionVal a : ℝ) - microgridDemand i := rfl

/-- Wind-abandonment-capped exchanged power reward $\min(2, G_i + a_i - D_i)$ of microgrid `i`. -/
noncomputable def microgridReward (i : Fin 3) (s : Fin 6 × Fin 6) (a : Fin 5) : ℝ :=
  min 2 (microgridRawReward i s a)
lemma microgridReward_def (i : Fin 3) (s : Fin 6 × Fin 6) (a : Fin 5) :
    microgridReward i s a = min 2 (microgridRawReward i s a) := rfl
@[simp, grind =]
lemma microgridReward_apply (i : Fin 3) (s : Fin 6 × Fin 6) (a : Fin 5) :
    microgridReward i s a = min 2 (microgridRawReward i s a) := rfl

/-- Every microgrid reward is capped above by $2$ MW via wind abandonment. -/
theorem microgridReward_le_two (i : Fin 3) (s : Fin 6 × Fin 6) (a : Fin 5) :
    microgridReward i s a ≤ 2 := min_le_left _ _

end MicrogridBasics

/-! ### 2. Exact Wind Power Transition Matrices $P_{g,1}, P_{g,2}, P_{g,3}$ -/

section WindTransitionMatrices

/-- Integer percentage numerator $100 \cdot P_{g,i}(g, g') \in \mathbb{N}$ of the wind power
transition probability matrix for microgrid `i : Fin 3`. -/
def windTransitionPct : Fin 3 → Fin 6 → Fin 6 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 53 | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 18 | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 19
  | ⟨0, _⟩, ⟨0, _⟩, ⟨3, _⟩ => 4  | ⟨0, _⟩, ⟨0, _⟩, ⟨4, _⟩ => 1  | ⟨0, _⟩, ⟨0, _⟩, ⟨5, _⟩ => 5
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 51 | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 8  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 20
  | ⟨0, _⟩, ⟨1, _⟩, ⟨3, _⟩ => 8  | ⟨0, _⟩, ⟨1, _⟩, ⟨4, _⟩ => 2  | ⟨0, _⟩, ⟨1, _⟩, ⟨5, _⟩ => 11
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 35 | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => 11 | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ => 19
  | ⟨0, _⟩, ⟨2, _⟩, ⟨3, _⟩ => 11 | ⟨0, _⟩, ⟨2, _⟩, ⟨4, _⟩ => 3  | ⟨0, _⟩, ⟨2, _⟩, ⟨5, _⟩ => 21
  | ⟨0, _⟩, ⟨3, _⟩, ⟨0, _⟩ => 27 | ⟨0, _⟩, ⟨3, _⟩, ⟨1, _⟩ => 15 | ⟨0, _⟩, ⟨3, _⟩, ⟨2, _⟩ => 15
  | ⟨0, _⟩, ⟨3, _⟩, ⟨3, _⟩ => 14 | ⟨0, _⟩, ⟨3, _⟩, ⟨4, _⟩ => 3  | ⟨0, _⟩, ⟨3, _⟩, ⟨5, _⟩ => 26
  | ⟨0, _⟩, ⟨4, _⟩, ⟨0, _⟩ => 14 | ⟨0, _⟩, ⟨4, _⟩, ⟨1, _⟩ => 11 | ⟨0, _⟩, ⟨4, _⟩, ⟨2, _⟩ => 13
  | ⟨0, _⟩, ⟨4, _⟩, ⟨3, _⟩ => 15 | ⟨0, _⟩, ⟨4, _⟩, ⟨4, _⟩ => 5  | ⟨0, _⟩, ⟨4, _⟩, ⟨5, _⟩ => 42
  | ⟨0, _⟩, ⟨5, _⟩, ⟨0, _⟩ => 9  | ⟨0, _⟩, ⟨5, _⟩, ⟨1, _⟩ => 3  | ⟨0, _⟩, ⟨5, _⟩, ⟨2, _⟩ => 6
  | ⟨0, _⟩, ⟨5, _⟩, ⟨3, _⟩ => 6  | ⟨0, _⟩, ⟨5, _⟩, ⟨4, _⟩ => 3  | ⟨0, _⟩, ⟨5, _⟩, ⟨5, _⟩ => 73
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 33 | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 18 | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 19
  | ⟨1, _⟩, ⟨0, _⟩, ⟨3, _⟩ => 4  | ⟨1, _⟩, ⟨0, _⟩, ⟨4, _⟩ => 1  | ⟨1, _⟩, ⟨0, _⟩, ⟨5, _⟩ => 25
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 31 | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 8  | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 20
  | ⟨1, _⟩, ⟨1, _⟩, ⟨3, _⟩ => 8  | ⟨1, _⟩, ⟨1, _⟩, ⟨4, _⟩ => 2  | ⟨1, _⟩, ⟨1, _⟩, ⟨5, _⟩ => 31
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 15 | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ => 11 | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ => 19
  | ⟨1, _⟩, ⟨2, _⟩, ⟨3, _⟩ => 11 | ⟨1, _⟩, ⟨2, _⟩, ⟨4, _⟩ => 3  | ⟨1, _⟩, ⟨2, _⟩, ⟨5, _⟩ => 41
  | ⟨1, _⟩, ⟨3, _⟩, ⟨0, _⟩ => 17 | ⟨1, _⟩, ⟨3, _⟩, ⟨1, _⟩ => 15 | ⟨1, _⟩, ⟨3, _⟩, ⟨2, _⟩ => 15
  | ⟨1, _⟩, ⟨3, _⟩, ⟨3, _⟩ => 14 | ⟨1, _⟩, ⟨3, _⟩, ⟨4, _⟩ => 3  | ⟨1, _⟩, ⟨3, _⟩, ⟨5, _⟩ => 36
  | ⟨1, _⟩, ⟨4, _⟩, ⟨0, _⟩ => 4  | ⟨1, _⟩, ⟨4, _⟩, ⟨1, _⟩ => 11 | ⟨1, _⟩, ⟨4, _⟩, ⟨2, _⟩ => 13
  | ⟨1, _⟩, ⟨4, _⟩, ⟨3, _⟩ => 15 | ⟨1, _⟩, ⟨4, _⟩, ⟨4, _⟩ => 5  | ⟨1, _⟩, ⟨4, _⟩, ⟨5, _⟩ => 52
  | ⟨1, _⟩, ⟨5, _⟩, ⟨0, _⟩ => 7  | ⟨1, _⟩, ⟨5, _⟩, ⟨1, _⟩ => 3  | ⟨1, _⟩, ⟨5, _⟩, ⟨2, _⟩ => 6
  | ⟨1, _⟩, ⟨5, _⟩, ⟨3, _⟩ => 6  | ⟨1, _⟩, ⟨5, _⟩, ⟨4, _⟩ => 3  | ⟨1, _⟩, ⟨5, _⟩, ⟨5, _⟩ => 75
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 53 | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 18 | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 19
  | ⟨2, _⟩, ⟨0, _⟩, ⟨3, _⟩ => 4  | ⟨2, _⟩, ⟨0, _⟩, ⟨4, _⟩ => 1  | ⟨2, _⟩, ⟨0, _⟩, ⟨5, _⟩ => 5
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 51 | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 8  | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 20
  | ⟨2, _⟩, ⟨1, _⟩, ⟨3, _⟩ => 8  | ⟨2, _⟩, ⟨1, _⟩, ⟨4, _⟩ => 2  | ⟨2, _⟩, ⟨1, _⟩, ⟨5, _⟩ => 11
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 45 | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ => 11 | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => 19
  | ⟨2, _⟩, ⟨2, _⟩, ⟨3, _⟩ => 11 | ⟨2, _⟩, ⟨2, _⟩, ⟨4, _⟩ => 3  | ⟨2, _⟩, ⟨2, _⟩, ⟨5, _⟩ => 11
  | ⟨2, _⟩, ⟨3, _⟩, ⟨0, _⟩ => 37 | ⟨2, _⟩, ⟨3, _⟩, ⟨1, _⟩ => 15 | ⟨2, _⟩, ⟨3, _⟩, ⟨2, _⟩ => 15
  | ⟨2, _⟩, ⟨3, _⟩, ⟨3, _⟩ => 14 | ⟨2, _⟩, ⟨3, _⟩, ⟨4, _⟩ => 3  | ⟨2, _⟩, ⟨3, _⟩, ⟨5, _⟩ => 16
  | ⟨2, _⟩, ⟨4, _⟩, ⟨0, _⟩ => 34 | ⟨2, _⟩, ⟨4, _⟩, ⟨1, _⟩ => 11 | ⟨2, _⟩, ⟨4, _⟩, ⟨2, _⟩ => 13
  | ⟨2, _⟩, ⟨4, _⟩, ⟨3, _⟩ => 15 | ⟨2, _⟩, ⟨4, _⟩, ⟨4, _⟩ => 5  | ⟨2, _⟩, ⟨4, _⟩, ⟨5, _⟩ => 22
  | ⟨2, _⟩, ⟨5, _⟩, ⟨0, _⟩ => 49 | ⟨2, _⟩, ⟨5, _⟩, ⟨1, _⟩ => 3  | ⟨2, _⟩, ⟨5, _⟩, ⟨2, _⟩ => 6
  | ⟨2, _⟩, ⟨5, _⟩, ⟨3, _⟩ => 6  | ⟨2, _⟩, ⟨5, _⟩, ⟨4, _⟩ => 3  | ⟨2, _⟩, ⟨5, _⟩, ⟨5, _⟩ => 33

private lemma windTransitionPct_ge_one :
    ∀ (i : Fin 3) (g g' : Fin 6), 1 ≤ windTransitionPct i g g' := by decide
private lemma windTransitionPct_row_sum :
    ∀ (i : Fin 3) (g : Fin 6), ∑ g' : Fin 6, windTransitionPct i g g' = 100 := by decide

/-- Exact real entry $P_{g,i}(g, g')$ of the wind power transition matrix for microgrid `i`. -/
noncomputable def windTransitionEntry (i : Fin 3) (g g' : Fin 6) : ℝ :=
  (windTransitionPct i g g' : ℝ) / 100
lemma windTransitionEntry_def (i : Fin 3) (g g' : Fin 6) :
    windTransitionEntry i g g' = (windTransitionPct i g g' : ℝ) / 100 := rfl
@[simp, grind =]
lemma windTransitionEntry_apply (i : Fin 3) (g g' : Fin 6) :
    windTransitionEntry i g g' = (windTransitionPct i g g' : ℝ) / 100 := rfl

/-- Wind power transition probability matrix $P_{g,i} \in \mathbb{R}^{6 \times 6}$. -/
noncomputable def windTransitionMatrix (i : Fin 3) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of (windTransitionEntry i)
lemma windTransitionMatrix_def (i : Fin 3) :
    windTransitionMatrix i = Matrix.of (windTransitionEntry i) := rfl
@[simp, grind =]
lemma windTransitionMatrix_apply (i : Fin 3) (g g' : Fin 6) :
    windTransitionMatrix i g g' = windTransitionEntry i g g' := rfl

/-- Every entry of $P_{g,i}$ is at least $1 / 100$. -/
theorem windTransitionMatrix_ge_one_div_hundred (i : Fin 3) (g g' : Fin 6) :
    (1 : ℝ) / 100 ≤ windTransitionMatrix i g g' := by
  rw [windTransitionMatrix_apply, windTransitionEntry_apply]
  have h : (1 : ℝ) ≤ (windTransitionPct i g g' : ℝ) := by
    exact_mod_cast windTransitionPct_ge_one i g g'
  linarith

/-- Every entry of the wind power transition matrix $P_{g,i}$ is strictly positive. -/
theorem windTransitionMatrix_pos (i : Fin 3) (g g' : Fin 6) :
    0 < windTransitionMatrix i g g' :=
  lt_of_lt_of_le (by norm_num) (windTransitionMatrix_ge_one_div_hundred i g g')

/-- Every wind power transition matrix $P_{g,i}$ is row-stochastic. -/
theorem isStochasticMatrix_windTransitionMatrix (i : Fin 3) :
    IsStochasticMatrix (windTransitionMatrix i) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun g g' ↦ (windTransitionMatrix_pos i g g').le, fun g ↦ ?_⟩
  simp only [windTransitionMatrix_apply, windTransitionEntry_apply, ← Finset.sum_div]
  have hsum : (∑ g' : Fin 6, (windTransitionPct i g g' : ℝ)) = 100 := by
    exact_mod_cast windTransitionPct_row_sum i g
  rw [hsum]; norm_num

/-- Every wind power transition matrix $P_{g,i}$ is irreducible (in fact entrywise positive). -/
theorem isIrreducible_windTransitionMatrix (i : Fin 3) :
    (windTransitionMatrix i).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos fun g g' ↦ (windTransitionMatrix_pos i g g').le]
  exact fun g g' ↦ ⟨1, Nat.zero_lt_one, by simpa using windTransitionMatrix_pos i g g'⟩

/-- Every wind power transition matrix $P_{g,i}$ is unichain. -/
theorem isUnichain_windTransitionMatrix (i : Fin 3) :
    (windTransitionMatrix i).IsUnichain :=
  (isIrreducible_windTransitionMatrix i).isUnichain (isStochasticMatrix_windTransitionMatrix i)

end WindTransitionMatrices

/-! ### 3. Microgrid Transition Kernel and Separately Controlled Joint Dynamics -/

section MicrogridKernels

/-- Single-microgrid transition kernel $p_i((g', b') \mid (g, b), a)$: wind evolves according to
$P_{g,i}$ and battery storage updates deterministically to `nextBatteryLevel b a`. -/
noncomputable def microgridKernel (i : Fin 3) (s : Fin 6 × Fin 6) (a : Fin 5)
    (s' : Fin 6 × Fin 6) : ℝ :=
  if s'.2 = nextBatteryLevel s.2 a then windTransitionMatrix i s.1 s'.1 else 0
lemma microgridKernel_def (i : Fin 3) (s : Fin 6 × Fin 6) (a : Fin 5) (s' : Fin 6 × Fin 6) :
    microgridKernel i s a s' =
      if s'.2 = nextBatteryLevel s.2 a then windTransitionMatrix i s.1 s'.1 else 0 := rfl
@[simp, grind =]
lemma microgridKernel_apply (i : Fin 3) (s : Fin 6 × Fin 6) (a : Fin 5) (s' : Fin 6 × Fin 6) :
    microgridKernel i s a s' =
      if s'.2 = nextBatteryLevel s.2 a then windTransitionMatrix i s.1 s'.1 else 0 := rfl

/-- Every microgrid transition kernel `microgridKernel i` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_microgridKernel (i : Fin 3) :
    IsMDPTransitionKernel (microgridKernel i) := by
  rw [isMDPTransitionKernel_iff]; intro a
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · rw [microgridKernel_apply]; split_ifs
    · exact (windTransitionMatrix_pos i s.1 s'.1).le
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    simp only [microgridKernel_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (isStochasticMatrix_windTransitionMatrix i).row_sum s.1

/-- Factorized joint transition kernel $p(\bm{s}' \mid \bm{s}, \bm{a}) = \prod_{i=1}^3
p_i(s'_i \mid s_i, a_i)$ of the three-microgrid system (separately controlled chains). -/
noncomputable def jointMicrogridTransition (s : Fin 3 → Fin 6 × Fin 6) (a : Fin 3 → Fin 5)
    (s' : Fin 3 → Fin 6 × Fin 6) : ℝ :=
  ∏ i : Fin 3, microgridKernel i (s i) (a i) (s' i)
lemma jointMicrogridTransition_def (s : Fin 3 → Fin 6 × Fin 6) (a : Fin 3 → Fin 5)
    (s' : Fin 3 → Fin 6 × Fin 6) :
    jointMicrogridTransition s a s' = ∏ i : Fin 3, microgridKernel i (s i) (a i) (s' i) := rfl
@[simp, grind =]
lemma jointMicrogridTransition_apply (s : Fin 3 → Fin 6 × Fin 6) (a : Fin 3 → Fin 5)
    (s' : Fin 3 → Fin 6 × Fin 6) :
    jointMicrogridTransition s a s' = ∏ i : Fin 3, microgridKernel i (s i) (a i) (s' i) := rfl

/-- The joint three-microgrid transition probabilities are nonnegative. -/
lemma jointMicrogridTransition_nonneg (s : Fin 3 → Fin 6 × Fin 6) (a : Fin 3 → Fin 5)
    (s' : Fin 3 → Fin 6 × Fin 6) : 0 ≤ jointMicrogridTransition s a s' :=
  Finset.prod_nonneg fun i _ ↦ (isMDPTransitionKernel_microgridKernel i).nonneg (s i) (a i) (s' i)

/-- The joint three-microgrid transition probabilities sum to $1$ over all next joint states. -/
theorem sum_jointMicrogridTransition_eq_one (s : Fin 3 → Fin 6 × Fin 6) (a : Fin 3 → Fin 5) :
    ∑ s' : Fin 3 → Fin 6 × Fin 6, jointMicrogridTransition s a s' = 1 := by
  simp_rw [jointMicrogridTransition_apply]; rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦
    (isMDPTransitionKernel_microgridKernel i).sum_eq_one (s i) (a i)

/-- The factorized joint kernel `jointMicrogridTransition` is a valid MDP transition kernel on the
product state space `Fin 3 → Fin 6 × Fin 6`. -/
theorem isMDPTransitionKernel_jointMicrogridTransition :
    IsMDPTransitionKernel jointMicrogridTransition :=
  isMDPTransitionKernel_iff.mpr fun a ↦
    ⟨fun s s' ↦ jointMicrogridTransition_nonneg s a s',
      fun s ↦ sum_jointMicrogridTransition_eq_one s a⟩

/-- Identification of `jointMicrogridTransition` with `separatelyControlledKernel
microgridKernel`. -/
theorem jointMicrogridTransition_eq_separatelyControlledKernel :
    jointMicrogridTransition = separatelyControlledKernel microgridKernel := rfl

/-- Verification of Assumption 1 for the three-microgrid energy management
system: the lifted per-player transition kernel and capped exchanged-power reward satisfy
`IsSeparatelyControlled`. -/
theorem isSeparatelyControlled_microgrid :
    IsSeparatelyControlled
      (fun (i : Fin 3) (s_i : Fin 6 × Fin 6) (a : Fin 3 → Fin 5) (s'_i : Fin 6 × Fin 6) ↦
        microgridKernel i s_i (a i) s'_i)
      (fun (i : Fin 3) (s : Fin 3 → Fin 6 × Fin 6) (a : Fin 3 → Fin 5) ↦
        microgridReward i (s i) (a i)) :=
  ⟨fun _ _ _ _ _ hab ↦ by dsimp only; rw [hab],
    fun _ _ _ _ _ hst hab ↦ by dsimp only; rw [hst, hab]⟩

end MicrogridKernels

/-! ### 4. Ergodic and Non-Ergodic Feasible Policies on the 36-State Microgrid Chain -/

section MicrogridPolicies

/-- Feasible wind-following battery control policy: charge by $1$ MW ($a = -1$) when $G \ge 3$ and
$B < 5$, discharge by $1$ MW ($a = +1$) when $G \le 2$ and $B > 0$, and otherwise hold ($a = 0$). -/
def balancedMicrogridPolicy (s : Fin 6 × Fin 6) : Fin 5 :=
  if 3 ≤ s.1.val ∧ s.2.val < 5 then ⟨1, by omega⟩
  else if s.1.val ≤ 2 ∧ 0 < s.2.val then ⟨3, by omega⟩
  else ⟨2, by omega⟩
lemma balancedMicrogridPolicy_def (s : Fin 6 × Fin 6) :
    balancedMicrogridPolicy s =
      if 3 ≤ s.1.val ∧ s.2.val < 5 then ⟨1, by omega⟩
      else if s.1.val ≤ 2 ∧ 0 < s.2.val then ⟨3, by omega⟩
      else ⟨2, by omega⟩ := rfl

/-- `balancedMicrogridPolicy` satisfies the battery feasibility constraint at every state. -/
theorem isFeasible_balancedMicrogridPolicy (s : Fin 6 × Fin 6) :
    IsFeasibleMicrogridAction s.2 (balancedMicrogridPolicy s) := by
  rw [balancedMicrogridPolicy_def, isFeasibleMicrogridAction_iff]
  split_ifs with h1 h2 <;> (have := s.2.isLt; simp only [microgridActionVal_apply]; omega)

private lemma nextBatteryLevel_balanced_zero_zero :
    nextBatteryLevel 0 (balancedMicrogridPolicy (0, 0)) = 0 := by
  ext; simp [balancedMicrogridPolicy_def, nextBatteryLevel_val, microgridActionVal_apply]

private lemma nextBatteryLevel_balanced_zero_pos (b : Fin 6) (hb : 0 < b.val) :
    nextBatteryLevel b (balancedMicrogridPolicy (0, b)) = ⟨b.val - 1, by omega⟩ := by
  ext; have := b.isLt
  have hpol : balancedMicrogridPolicy (0, b) = ⟨3, by omega⟩ := by
    simp [balancedMicrogridPolicy_def, hb]
  rw [hpol, nextBatteryLevel_val, microgridActionVal_apply]; dsimp only; omega

private lemma nextBatteryLevel_balanced_three_lt (b : Fin 6) (hb : b.val < 5) :
    nextBatteryLevel b (balancedMicrogridPolicy (3, b)) = ⟨b.val + 1, by omega⟩ := by
  ext
  have hpol : balancedMicrogridPolicy (3, b) = ⟨1, by omega⟩ := by
    simp [balancedMicrogridPolicy_def, hb]
  rw [hpol, nextBatteryLevel_val, microgridActionVal_apply]; dsimp only; omega

private lemma microgridBalanced_step_pos (i : Fin 3) (s : Fin 6 × Fin 6) (g' : Fin 6) :
    0 < mdpPolicyTransitionMatrix (microgridKernel i)
        (deterministicPolicyMatrix balancedMicrogridPolicy)
        s (g', nextBatteryLevel s.2 (balancedMicrogridPolicy s)) := by
  rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix, microgridKernel_apply, ite_eq_left rfl]
  exact windTransitionMatrix_pos i s.1 g'

private lemma microgridBalanced_access_zero_down (i : Fin 3) :
    ∀ (k : ℕ) (hk : k < 6),
      Matrix.HasAccess
        (mdpPolicyTransitionMatrix (microgridKernel i)
          (deterministicPolicyMatrix balancedMicrogridPolicy))
        (0, ⟨k, hk⟩) (0, 0)
  | 0, _ => by
      have hstep := microgridBalanced_step_pos i (0, 0) 0
      rw [nextBatteryLevel_balanced_zero_zero] at hstep
      exact Matrix.hasAccess_of_pos hstep
  | k + 1, hk => by
      have hnonneg := (isStochasticMatrix_mdpPolicyTransitionMatrix
        (isMDPTransitionKernel_microgridKernel i)
        (isStochasticMatrix_deterministicPolicyMatrix balancedMicrogridPolicy)).nonneg
      have hstep := microgridBalanced_step_pos i (0, ⟨k + 1, hk⟩) 0
      rw [nextBatteryLevel_balanced_zero_pos ⟨k + 1, hk⟩ (Nat.succ_pos k)] at hstep
      exact (Matrix.hasAccess_of_pos hstep).trans hnonneg
        (microgridBalanced_access_zero_down i k (by omega))

private lemma microgridBalanced_access_three_up (i : Fin 3) :
    ∀ (k : ℕ) (hk : k < 6),
      Matrix.HasAccess
        (mdpPolicyTransitionMatrix (microgridKernel i)
          (deterministicPolicyMatrix balancedMicrogridPolicy))
        (0, 0) (3, ⟨k, hk⟩)
  | 0, _ => by
      have hstep := microgridBalanced_step_pos i (0, 0) 3
      rw [nextBatteryLevel_balanced_zero_zero] at hstep
      exact Matrix.hasAccess_of_pos hstep
  | k + 1, hk => by
      have hnonneg := (isStochasticMatrix_mdpPolicyTransitionMatrix
        (isMDPTransitionKernel_microgridKernel i)
        (isStochasticMatrix_deterministicPolicyMatrix balancedMicrogridPolicy)).nonneg
      have hstep := microgridBalanced_step_pos i (3, ⟨k, by omega⟩) 3
      rw [nextBatteryLevel_balanced_three_lt ⟨k, by omega⟩ (show k < 5 by omega)] at hstep
      exact (microgridBalanced_access_three_up i k (by omega)).trans hnonneg
        (Matrix.hasAccess_of_pos hstep)

/-- Under `balancedMicrogridPolicy`, the induced 36-state Markov chain is irreducible for every
microgrid `i : Fin 3`. -/
theorem isIrreducible_microgridKernel_balancedMicrogridPolicy (i : Fin 3) :
    (mdpPolicyTransitionMatrix (microgridKernel i)
      (deterministicPolicyMatrix balancedMicrogridPolicy)).IsIrreducible := by
  set M := mdpPolicyTransitionMatrix (microgridKernel i)
    (deterministicPolicyMatrix balancedMicrogridPolicy)
  have hnonneg := (isStochasticMatrix_mdpPolicyTransitionMatrix
    (isMDPTransitionKernel_microgridKernel i)
    (isStochasticMatrix_deterministicPolicyMatrix balancedMicrogridPolicy)).nonneg
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnonneg]
  intro s ⟨g', b'⟩
  have h_to_zero : Matrix.HasAccess M s (0, 0) :=
    (Matrix.hasAccess_of_pos (microgridBalanced_step_pos i s 0)).trans hnonneg
      (microgridBalanced_access_zero_down i _ (nextBatteryLevel s.2 _).isLt)
  refine h_to_zero.trans hnonneg ?_
  by_cases hb0 : b' = 0
  · subst hb0
    have hstep := microgridBalanced_step_pos i (0, 0) g'
    rw [nextBatteryLevel_balanced_zero_zero] at hstep; exact Matrix.hasAccess_of_pos hstep
  · have hb0' : b'.val ≠ 0 := fun h ↦ hb0 (Fin.ext h)
    have hb_lt6 := b'.isLt
    have hb_lt : b'.val - 1 < 6 := by omega
    have hstep := microgridBalanced_step_pos i (3, ⟨b'.val - 1, hb_lt⟩) g'
    have hnext : nextBatteryLevel ⟨b'.val - 1, hb_lt⟩
        (balancedMicrogridPolicy (3, ⟨b'.val - 1, hb_lt⟩)) = b' := by
      rw [nextBatteryLevel_balanced_three_lt ⟨b'.val - 1, hb_lt⟩ (show b'.val - 1 < 5 by omega)]
      exact Fin.ext (by dsimp only; omega)
    rw [hnext] at hstep
    exact (microgridBalanced_access_three_up i (b'.val - 1) hb_lt).trans hnonneg
      (Matrix.hasAccess_of_pos hstep)

/-- Under `balancedMicrogridPolicy`, the induced 36-state Markov chain is unichain for every
microgrid `i : Fin 3`. -/
theorem isUnichain_microgridKernel_balancedMicrogridPolicy (i : Fin 3) :
    (mdpPolicyTransitionMatrix (microgridKernel i)
      (deterministicPolicyMatrix balancedMicrogridPolicy)).IsUnichain :=
  (isIrreducible_microgridKernel_balancedMicrogridPolicy i).isUnichain
    (isStochasticMatrix_mdpPolicyTransitionMatrix (isMDPTransitionKernel_microgridKernel i)
      (isStochasticMatrix_deterministicPolicyMatrix balancedMicrogridPolicy))

/-- Every state of the 36-state microgrid chain has strictly positive stationary probability under
`balancedMicrogridPolicy`. -/
theorem policyStationary_balancedMicrogridPolicy_pos (i : Fin 3) (s : Fin 6 × Fin 6) :
    0 < policyStationary (isUnichain_microgridKernel_balancedMicrogridPolicy i) s := by
  rw [policyStationary_pos_iff_mem_uniqueClosedClass,
    (isIrreducible_microgridKernel_balancedMicrogridPolicy i).uniqueClosedClass_eq_univ
      (isUnichain_microgridKernel_balancedMicrogridPolicy i)]; trivial

/-- Three-microgrid stationary deterministic policy profile assigning `balancedMicrogridPolicy` to
every microgrid `i : Fin 3`. -/
def balancedMicrogridProfile : Fin 3 → (Fin 6 × Fin 6) → Fin 5 := fun _ ↦ balancedMicrogridPolicy
lemma balancedMicrogridProfile_def :
    balancedMicrogridProfile = fun _ ↦ balancedMicrogridPolicy := rfl
@[simp, grind =] lemma balancedMicrogridProfile_apply (i : Fin 3) :
    balancedMicrogridProfile i = balancedMicrogridPolicy := rfl

/-- `balancedMicrogridProfile` satisfies the battery feasibility constraint on all 3 microgrids. -/
theorem isFeasible_balancedMicrogridProfile (i : Fin 3) (s : Fin 6 × Fin 6) :
    IsFeasibleMicrogridAction s.2 (balancedMicrogridProfile i s) :=
  isFeasible_balancedMicrogridPolicy s

/-- `balancedMicrogridProfile` induces an irreducible 36-state chain on every microgrid. -/
theorem isIrreducible_balancedMicrogridProfile (i : Fin 3) :
    (mdpPolicyTransitionMatrix (microgridKernel i)
      (deterministicPolicyMatrix (balancedMicrogridProfile i))).IsIrreducible :=
  isIrreducible_microgridKernel_balancedMicrogridPolicy i

/-- `balancedMicrogridProfile` induces a unichain 36-state chain on every microgrid. -/
theorem isUnichain_balancedMicrogridProfile (i : Fin 3) :
    (mdpPolicyTransitionMatrix (microgridKernel i)
      (deterministicPolicyMatrix (balancedMicrogridProfile i))).IsUnichain :=
  isUnichain_microgridKernel_balancedMicrogridPolicy i

/-- Long-run team mean reward $\mu^u$ of the three-microgrid system under
`balancedMicrogridProfile`. -/
noncomputable def microgridBalancedTeamMean : ℝ :=
  teamMean microgridReward isUnichain_balancedMicrogridProfile
lemma microgridBalancedTeamMean_def :
    microgridBalancedTeamMean = teamMean microgridReward isUnichain_balancedMicrogridProfile := rfl

/-- Long-run team variance $J^u_\sigma$ of the three-microgrid system under
`balancedMicrogridProfile`. -/
noncomputable def microgridBalancedTeamVar : ℝ :=
  teamVar microgridReward isUnichain_balancedMicrogridProfile
lemma microgridBalancedTeamVar_def :
    microgridBalancedTeamVar = teamVar microgridReward isUnichain_balancedMicrogridProfile := rfl

/-- The stationary team variance `microgridBalancedTeamVar` is nonnegative. -/
theorem microgridBalancedTeamVar_nonneg : 0 ≤ microgridBalancedTeamVar := by
  rw [microgridBalancedTeamVar_def, teamVar_def, teamPseudoVar_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [playerPseudoVar_apply, policyAverageCost_deterministic]
  exact Finset.sum_nonneg fun s _ ↦
    mul_nonneg ((isProbDist_policyStationary _).nonneg s) (sq_nonneg _)

/-- For any joint initial distribution `ν` on the three-microgrid product state space, the coupled
trajectory team variance under `balancedMicrogridProfile` equals `microgridBalancedTeamVar`. -/
theorem jointTeamHistoryVar_balancedMicrogridProfile
    {ν : (Fin 3 → Fin 6 × Fin 6) → ℝ} (hν : IsProbDist ν) :
    jointTeamHistoryVar microgridKernel microgridReward ν
      (fun i ↦ HistoryPolicy.ofDeterministic (balancedMicrogridProfile i)) =
      microgridBalancedTeamVar := by
  have hνm := fun i ↦ isProbDist_marginalStateDist hν i
  rw [jointTeamHistoryVar_eq_teamHistoryVar isMDPTransitionKernel_microgridKernel hν
      (fun i ↦ isConvergentHistoryPolicy_ofDeterministic (microgridReward i) (hνm i)
        (isUnichain_balancedMicrogridProfile i)),
    teamHistoryVar_ofDeterministic microgridReward hνm isUnichain_balancedMicrogridProfile,
    microgridBalancedTeamVar_def]

/-- Idle stationary microgrid policy that always selects zero battery charging/discharging power
($a_i \equiv 0$, encoded as `⟨2, _⟩ : Fin 5`). -/
def idleMicrogridPolicy (_s : Fin 6 × Fin 6) : Fin 5 := ⟨2, by omega⟩
lemma idleMicrogridPolicy_def : idleMicrogridPolicy = fun _ ↦ (⟨2, by omega⟩ : Fin 5) := rfl
@[simp, grind =]
lemma idleMicrogridPolicy_apply (s : Fin 6 × Fin 6) : idleMicrogridPolicy s = ⟨2, by omega⟩ := rfl

/-- `idleMicrogridPolicy` is feasible at every state `(g, b)`. -/
theorem isFeasible_idleMicrogridPolicy (s : Fin 6 × Fin 6) :
    IsFeasibleMicrogridAction s.2 (idleMicrogridPolicy s) := by
  have := s.2.isLt
  simp only [isFeasibleMicrogridAction_iff, idleMicrogridPolicy_apply, microgridActionVal_apply]
  omega

private lemma nextBatteryLevel_idle (b : Fin 6) :
    nextBatteryLevel b (idleMicrogridPolicy (0, b)) = b := by
  ext; have := b.isLt
  simp only [nextBatteryLevel_val, idleMicrogridPolicy_apply, microgridActionVal_apply]; omega

private lemma idlePolicy_pow_eq_zero_of_snd_ne (i : Fin 3) :
    ∀ (n : ℕ) (u v : Fin 6 × Fin 6), u.2 ≠ v.2 →
      ((mdpPolicyTransitionMatrix (microgridKernel i)
        (deterministicPolicyMatrix idleMicrogridPolicy)) ^ n) u v = 0
  | 0, u, v, huv => by
      rw [pow_zero, Matrix.one_apply, ite_eq_right fun h ↦ huv (congrArg Prod.snd h)]
  | n + 1, u, v, huv => by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases huw : u.2 = w.2
      · rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix, microgridKernel_apply]
        have hnext : nextBatteryLevel w.2 (idleMicrogridPolicy w) = w.2 := by
          simpa [idleMicrogridPolicy_apply] using nextBatteryLevel_idle w.2
        rw [hnext, ite_eq_right fun hvw ↦ huv (huw.trans hvw.symm), mul_zero]
      · rw [idlePolicy_pow_eq_zero_of_snd_ne i n u w huw, zero_mul]

/-- The feasible policy `idleMicrogridPolicy` does NOT induce a unichain Markov chain on any
microgrid `i : Fin 3`: each constant-battery slice `Fin 6 × {b}` is closed, so states with
distinct battery levels cannot reach one another. -/
theorem not_isUnichain_microgridKernel_idlePolicy (i : Fin 3) :
    ¬ (mdpPolicyTransitionMatrix (microgridKernel i)
      (deterministicPolicyMatrix idleMicrogridPolicy)).IsUnichain := by
  intro hUni
  obtain ⟨y, hy⟩ :=
    (Matrix.isUnichain_iff_exists_forall_pow_pos hUni.isStochasticMatrix).mp hUni
  have hreach (b : Fin 6) : b = y.2 := by
    obtain ⟨n, hn⟩ := hy (0, b)
    by_contra hne; linarith [idlePolicy_pow_eq_zero_of_snd_ne i n (0, b) y hne]
  exact absurd ((hreach 0).trans (hreach 1).symm) (by decide)

end MicrogridPolicies

/-! ### 5. Two-Player Strictly Ergodic Stochastic Game and Joint Non-Vacuity -/

section TwoPlayerErgodicBenchmark

/-- Concrete two-player MDP transition kernel on `Fin 2` states and `Bool` actions whose entries
are all strictly positive, ensuring irreducibility and unichainness under every stationary policy.
-/
noncomputable def twoPlayerErgodicKernel : Fin 2 → Fin 2 → Bool → Fin 2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩, false, ⟨0, _⟩ => 3 / 4 | ⟨0, _⟩, ⟨0, _⟩, false, ⟨1, _⟩ => 1 / 4
  | ⟨0, _⟩, ⟨1, _⟩, false, ⟨0, _⟩ => 1 / 4 | ⟨0, _⟩, ⟨1, _⟩, false, ⟨1, _⟩ => 3 / 4
  | ⟨0, _⟩, ⟨0, _⟩, true,  ⟨0, _⟩ => 1 / 4 | ⟨0, _⟩, ⟨0, _⟩, true,  ⟨1, _⟩ => 3 / 4
  | ⟨0, _⟩, ⟨1, _⟩, true,  ⟨0, _⟩ => 3 / 4 | ⟨0, _⟩, ⟨1, _⟩, true,  ⟨1, _⟩ => 1 / 4
  | ⟨1, _⟩, ⟨0, _⟩, false, ⟨0, _⟩ => 2 / 3 | ⟨1, _⟩, ⟨0, _⟩, false, ⟨1, _⟩ => 1 / 3
  | ⟨1, _⟩, ⟨1, _⟩, false, ⟨0, _⟩ => 1 / 3 | ⟨1, _⟩, ⟨1, _⟩, false, ⟨1, _⟩ => 2 / 3
  | ⟨1, _⟩, ⟨0, _⟩, true,  ⟨0, _⟩ => 1 / 2 | ⟨1, _⟩, ⟨0, _⟩, true,  ⟨1, _⟩ => 1 / 2
  | ⟨1, _⟩, ⟨1, _⟩, true,  ⟨0, _⟩ => 1 / 4 | ⟨1, _⟩, ⟨1, _⟩, true,  ⟨1, _⟩ => 3 / 4

/-- Non-constant per-player reward function paired with `twoPlayerErgodicKernel`. -/
noncomputable def twoPlayerErgodicReward : Fin 2 → Fin 2 → Bool → ℝ
  | ⟨0, _⟩, ⟨0, _⟩, false => 0 | ⟨0, _⟩, ⟨0, _⟩, true => 1
  | ⟨0, _⟩, ⟨1, _⟩, false => 2 | ⟨0, _⟩, ⟨1, _⟩, true => 3
  | ⟨1, _⟩, ⟨0, _⟩, false => 1 | ⟨1, _⟩, ⟨0, _⟩, true => 3
  | ⟨1, _⟩, ⟨1, _⟩, false => 0 | ⟨1, _⟩, ⟨1, _⟩, true => 2

/-- Every transition entry of `twoPlayerErgodicKernel` is strictly positive. -/
theorem twoPlayerErgodicKernel_pos (i : Fin 2) (s : Fin 2) (a : Bool) (s' : Fin 2) :
    0 < twoPlayerErgodicKernel i s a s' := by
  fin_cases i <;> fin_cases s <;> cases a <;> fin_cases s' <;> norm_num [twoPlayerErgodicKernel]

/-- Each player's transition kernel in `twoPlayerErgodicKernel` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_twoPlayerErgodicKernel (i : Fin 2) :
    IsMDPTransitionKernel (twoPlayerErgodicKernel i) := by
  rw [isMDPTransitionKernel_iff]; intro a
  refine ⟨fun s s' ↦ (twoPlayerErgodicKernel_pos i s a s').le, fun s ↦ ?_⟩
  fin_cases i <;> fin_cases s <;> cases a <;> norm_num [Fin.sum_univ_two, twoPlayerErgodicKernel]

/-- Under every deterministic policy `d : Fin 2 → Bool`, each player's induced Markov chain in
`twoPlayerErgodicKernel` is irreducible. -/
theorem isIrreducible_twoPlayerErgodicKernel_deterministic (i : Fin 2) (d : Fin 2 → Bool) :
    (mdpPolicyTransitionMatrix (twoPlayerErgodicKernel i)
      (deterministicPolicyMatrix d)).IsIrreducible := by
  have hpos (s s' : Fin 2) :
      0 < mdpPolicyTransitionMatrix (twoPlayerErgodicKernel i)
        (deterministicPolicyMatrix d) s s' := by
    rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
    exact twoPlayerErgodicKernel_pos i s (d s) s'
  rw [Matrix.isIrreducible_iff_exists_pow_pos fun s s' ↦ (hpos s s').le]
  exact fun s s' ↦ ⟨1, Nat.zero_lt_one, by simpa using hpos s s'⟩

/-- Each player's transition kernel in `twoPlayerErgodicKernel` satisfies `IsErgodicMDP`. -/
theorem isErgodicMDP_twoPlayerErgodicKernel (i : Fin 2) :
    IsErgodicMDP (twoPlayerErgodicKernel i) :=
  ⟨isMDPTransitionKernel_twoPlayerErgodicKernel i,
    isIrreducible_twoPlayerErgodicKernel_deterministic i⟩

/-- Under every stationary randomized policy `π : Matrix (Fin 2) Bool ℝ`, each player's induced
Markov chain in `twoPlayerErgodicKernel` is irreducible. -/
theorem isIrreducible_twoPlayerErgodicKernel_stochastic (i : Fin 2)
    {π : Matrix (Fin 2) Bool ℝ} (hπ : IsStochasticMatrix π) :
    (mdpPolicyTransitionMatrix (twoPlayerErgodicKernel i) π).IsIrreducible :=
  (isErgodicMDP_twoPlayerErgodicKernel i).isIrreducible_stochastic hπ

/-- Each player's transition kernel in `twoPlayerErgodicKernel` defines a unichain MDP. -/
theorem isUnichainMDP_twoPlayerErgodicKernel (i : Fin 2) :
    IsUnichainMDP (twoPlayerErgodicKernel i) :=
  (isErgodicMDP_twoPlayerErgodicKernel i).isUnichainMDP

private lemma policyStationary_twoPlayerErgodic_const {i : Fin 2} {b : Bool}
    (h : i = 0 ∨ b = false) :
    policyStationary ((isUnichainMDP_twoPlayerErgodicKernel i).isUnichain_deterministic
      (fun _ ↦ b)) = fun _ ↦ (1 / 2 : ℝ) := by
  symm
  refine eq_policyStationary _
    (isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩) ?_
  rw [isStationaryMeasure_iff]; ext s'
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  fin_cases i <;> cases b <;> simp at h <;> fin_cases s' <;> norm_num [twoPlayerErgodicKernel]

/-- Non-degeneracy and non-constancy of `teamVar` on `(twoPlayerErgodicKernel,
twoPlayerErgodicReward)`: the stationary deterministic profiles `fun _ _ ↦ false` and
`fun i _ ↦ decide (i = 0)` achieve team variances `11 / 8` and `19 / 8` (`11 / 8 ≠ 19 / 8`). -/
theorem twoPlayerErgodic_teamVar_nontrivial :
    let hU := isUnichainMDP_twoPlayerErgodicKernel
    let d₀ : Fin 2 → Fin 2 → Bool := fun _ _ ↦ false
    let d₁ : Fin 2 → Fin 2 → Bool := fun i _ ↦ decide (i = 0)
    teamVar twoPlayerErgodicReward (fun i ↦ (hU i).isUnichain_deterministic (d₀ i)) = 11 / 8 ∧
    teamVar twoPlayerErgodicReward (fun i ↦ (hU i).isUnichain_deterministic (d₁ i)) = 19 / 8 ∧
    teamVar twoPlayerErgodicReward (fun i ↦ (hU i).isUnichain_deterministic (d₀ i)) ≠
      teamVar twoPlayerErgodicReward (fun i ↦ (hU i).isUnichain_deterministic (d₁ i)) := by
  intro hU d₀ d₁
  have hstat0 (i : Fin 2) :
      policyStationary ((hU i).isUnichain_deterministic (d₀ i)) = fun _ ↦ (1 / 2 : ℝ) :=
    policyStationary_twoPlayerErgodic_const (Or.inr rfl)
  have hstat10 :
      policyStationary ((hU 0).isUnichain_deterministic (d₁ 0)) = fun _ ↦ (1 / 2 : ℝ) :=
    policyStationary_twoPlayerErgodic_const (Or.inl rfl)
  have hstat11 :
      policyStationary ((hU 1).isUnichain_deterministic (d₁ 1)) = fun _ ↦ (1 / 2 : ℝ) :=
    policyStationary_twoPlayerErgodic_const (Or.inr rfl)
  have hd₀ : teamVar twoPlayerErgodicReward (fun i ↦ (hU i).isUnichain_deterministic (d₀ i)) =
      11 / 8 := by
    simp only [teamVar_def, teamPseudoVar_apply, teamMean_def, playerPseudoVar_apply,
      playerMean_def, policyAverageCost_deterministic, hstat0, Fin.sum_univ_two, Fintype.card_fin]
    norm_num [d₀, twoPlayerErgodicReward]
  have hd₁ : teamVar twoPlayerErgodicReward (fun i ↦ (hU i).isUnichain_deterministic (d₁ i)) =
      19 / 8 := by
    simp only [teamVar_def, teamPseudoVar_apply, teamMean_def, playerPseudoVar_apply,
      playerMean_def, policyAverageCost_deterministic, Fin.sum_univ_two, Fintype.card_fin,
      hstat10, hstat11]
    norm_num [d₁, twoPlayerErgodicReward]
  exact ⟨hd₀, hd₁, by rw [hd₀, hd₁]; norm_num⟩

/-- Uniform joint initial state distribution on the two-player product state space
`Fin 2 → Fin 2`. -/
noncomputable def uniformTwoPlayerDist : (Fin 2 → Fin 2) → ℝ := fun _ ↦ 1 / 4
lemma uniformTwoPlayerDist_def : uniformTwoPlayerDist = fun _ ↦ (1 / 4 : ℝ) := rfl
@[simp, grind =]
lemma uniformTwoPlayerDist_apply (s : Fin 2 → Fin 2) : uniformTwoPlayerDist s = 1 / 4 := rfl

/-- `uniformTwoPlayerDist` is a valid probability distribution on `Fin 2 → Fin 2`. -/
theorem isProbDist_uniformTwoPlayerDist : IsProbDist uniformTwoPlayerDist := by
  rw [isProbDist_iff]
  exact ⟨fun _ ↦ by norm_num, by simp [Finset.sum_const, Fintype.card_pi]⟩

/-- Intended-domain joint non-vacuity of Theorem 1
(`sInf_jointTeamHistoryVar_eq_sInf_sum_sInf_playerHistoryPseudoVar`) on the concrete two-player
(`|ι| = 2`), two-state (`|S_i| = 2`), two-action (`|A_i| = 2`), non-constant-reward ergodic
stochastic game `(twoPlayerErgodicKernel, twoPlayerErgodicReward)` under `uniformTwoPlayerDist`. -/
theorem twoPlayerErgodic_bilevel_jointTeamHistoryVar :
    sInf {v : ℝ | ∃ u : Fin 2 → HistoryPolicy (Fin 2) Bool,
      (∀ i, IsConvergentHistoryPolicy (twoPlayerErgodicKernel i) (twoPlayerErgodicReward i)
        (marginalStateDist uniformTwoPlayerDist i) (u i)) ∧
        v = jointTeamHistoryVar twoPlayerErgodicKernel twoPlayerErgodicReward
          uniformTwoPlayerDist u} =
      sInf (Set.range fun y : ℝ ↦ ∑ i : Fin 2, sInf {v : ℝ | ∃ uᵢ : HistoryPolicy (Fin 2) Bool,
        IsConvergentHistoryPolicy (twoPlayerErgodicKernel i) (twoPlayerErgodicReward i)
          (marginalStateDist uniformTwoPlayerDist i) uᵢ ∧
          v = playerHistoryPseudoVar (twoPlayerErgodicKernel i) (twoPlayerErgodicReward i)
            (marginalStateDist uniformTwoPlayerDist i) uᵢ y}) :=
  sInf_jointTeamHistoryVar_eq_sInf_sum_sInf_playerHistoryPseudoVar
    isUnichainMDP_twoPlayerErgodicKernel twoPlayerErgodicReward isProbDist_uniformTwoPlayerDist

/-- Intended-domain joint non-vacuity of Theorem 2
(`exists_stationaryDeterministic_optimal_and_pureNashEq` and
`exists_stationaryDeterministic_optimal_jointTeamHistoryVar`) on
`(twoPlayerErgodicKernel, twoPlayerErgodicReward, uniformTwoPlayerDist)`: all hypotheses hold
simultaneously on a multi-player, multi-state, multi-action ergodic game with non-constant
`teamVar`, yielding a stationary deterministic profile `d*` that globally minimizes both
`teamHistoryVar` and `jointTeamHistoryVar` and forms pure, mixed, and history-dependent Nash
equilibria. -/
theorem twoPlayerErgodic_exists_optimal_and_pureNashEq :
    let hU := isUnichainMDP_twoPlayerErgodicKernel
    let ν₀ := marginalStateDist uniformTwoPlayerDist
    (∃ d : Fin 2 → Fin 2 → Bool,
      (∀ u : Fin 2 → HistoryPolicy (Fin 2) Bool,
        (∀ i, IsConvergentHistoryPolicy (twoPlayerErgodicKernel i) (twoPlayerErgodicReward i)
          (ν₀ i) (u i)) →
          teamHistoryVar twoPlayerErgodicKernel twoPlayerErgodicReward ν₀
            (fun i ↦ HistoryPolicy.ofDeterministic (d i)) ≤
            teamHistoryVar twoPlayerErgodicKernel twoPlayerErgodicReward ν₀ u) ∧
      (∀ u : Fin 2 → HistoryPolicy (Fin 2) Bool,
        (∀ i, IsConvergentHistoryPolicy (twoPlayerErgodicKernel i) (twoPlayerErgodicReward i)
          (ν₀ i) (u i)) →
          jointTeamHistoryVar twoPlayerErgodicKernel twoPlayerErgodicReward
            uniformTwoPlayerDist (fun i ↦ HistoryPolicy.ofDeterministic (d i)) ≤
            jointTeamHistoryVar twoPlayerErgodicKernel twoPlayerErgodicReward
              uniformTwoPlayerDist u) ∧
      IsPureStationaryTeamNashEq hU twoPlayerErgodicReward d ∧
      IsMixedStationaryTeamNashEq hU twoPlayerErgodicReward
        (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d i)) ∧
      IsHistoryTeamNashEq twoPlayerErgodicKernel twoPlayerErgodicReward ν₀
        (fun i ↦ HistoryPolicy.ofDeterministic (d i))) ∧
    (∃ d₀ d₁ : Fin 2 → Fin 2 → Bool,
      teamVar twoPlayerErgodicReward (fun i ↦ (hU i).isUnichain_deterministic (d₀ i)) ≠
        teamVar twoPlayerErgodicReward (fun i ↦ (hU i).isUnichain_deterministic (d₁ i))) := by
  intro hU ν₀
  have hνm : ∀ i, IsProbDist (ν₀ i) :=
    fun i ↦ isProbDist_marginalStateDist isProbDist_uniformTwoPlayerDist i
  obtain ⟨d, hopt, hpure, hmix, hhist⟩ :=
    exists_stationaryDeterministic_optimal_and_pureNashEq
      isErgodicMDP_twoPlayerErgodicKernel twoPlayerErgodicReward hνm
  refine ⟨⟨d, hopt, fun u hu ↦ ?_, hpure, hmix, hhist⟩,
    ⟨fun _ _ ↦ false, fun i _ ↦ decide (i = 0), twoPlayerErgodic_teamVar_nontrivial.2.2⟩⟩
  have hd : ∀ i, IsConvergentHistoryPolicy (twoPlayerErgodicKernel i) (twoPlayerErgodicReward i)
      (ν₀ i) (HistoryPolicy.ofDeterministic (d i)) :=
    fun i ↦ isConvergentHistoryPolicy_ofDeterministic (twoPlayerErgodicReward i) (hνm i)
      ((hU i).isUnichain_deterministic (d i))
  rw [jointTeamHistoryVar_eq_teamHistoryVar isMDPTransitionKernel_twoPlayerErgodicKernel
      isProbDist_uniformTwoPlayerDist hd,
    jointTeamHistoryVar_eq_teamHistoryVar isMDPTransitionKernel_twoPlayerErgodicKernel
      isProbDist_uniformTwoPlayerDist hu]
  exact hopt u hu

end TwoPlayerErgodicBenchmark

end Papers.arxiv_2507_22335
