module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravani Boddepalli, Prathamesh Kothavale,
   "Comparative Analysis of Discrete and Continuous Action Spaces in Reservoir Management and
   Inventory Control Problems", arXiv:2511.02093 (v1), https://arxiv.org/abs/2511.02093v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2511_02093.HybridMDP

import Mathlib.Topology.Order.Basic

/-!
# Continuous and Discrete Action Inventory Control (CAIC and DAIC)

This module formalizes the single-item and multi-item continuous-action inventory control (CAIC)
and discrete-action inventory control (DAIC) hybrid Markov decision processes, derives the exact
closed-form piecewise-linear value functions at horizons `1` and `2`, establishes optimality of
Scarf's `(S, s)` reorder policy via Bellman value iteration, and proves action-grid scaling and
discretization suboptimality results.

In the single-item problem (`caicHMDP`), each hybrid state pairs a stochastic customer demand
regime `d : Bool` (`150` units under high demand, `50` units under low demand, with persistence
probability `0.7` and switching probability `0.3`) with a continuous stock level `x ∈ [0, 500]`.
Ordering `a ≥ 0` units updates inventory deterministically to `x' = x + a - demand`, earning unit
sales revenue on `min x demand` minus linear reorder cost `0.1 * a` and holding cost `0.05 * x`
when `x, x' ∈ [0, 500]`, and penalty `⊥` (`-∞`) outside the feasible capacity region. In the
`K`-item problem (`multiCAICHMDP`), `K` continuous item stocks evolve under shared demand regime
`d` subject to joint warehouse capacity `∑ i, x_i ≤ C` and `∑ i, x'_i ≤ C`.

## Main declarations

* `Papers.arxiv_2511_02093.caicDemandVal`, `Papers.arxiv_2511_02093.caicNextStock`,
  `Papers.arxiv_2511_02093.caicDemandProb`, `Papers.arxiv_2511_02093.caicItemOperatingReward`,
  `Papers.arxiv_2511_02093.caicReward`, and `Papers.arxiv_2511_02093.caicHMDP`: single-item
  CAIC transition dynamics, piecewise-linear operating reward, capacity-constrained extended-real
  reward, and `FactoredHMDP 1 1 1` specification with `caicHMDP_isStochasticHMDP`.
* `Papers.arxiv_2511_02093.caicVal1`, `Papers.arxiv_2511_02093.caicOrder1`, and
  `Papers.arxiv_2511_02093.caicStagePolicy1`: exact horizon-1 closed-form value function and
  greedy stage-1 reorder policy (`caicHMDP_valueIter_one_eq`, `caicStagePolicy1_isStageGreedy`),
  accompanied by exact rational partition-bound identities `caic_partition_bound_subst_identities`.
* `Papers.arxiv_2511_02093.caicVal2`, `Papers.arxiv_2511_02093.scarfOrder`,
  `Papers.arxiv_2511_02093.caicOrder2`, `Papers.arxiv_2511_02093.caicStagePolicy2`, and
  `Papers.arxiv_2511_02093.caicOptimalSeq2`: exact horizon-2 closed-form value function, Scarf's
  `(S, s)` reorder rule, Bellman optimality (`caicHMDP_valueIter_two_eq`,
  `caicStagePolicy2_isStageGreedy`, `caicOptimalSeq2_policyReturn_eq`), and continuity on
  `[0, 500]` (`continuousOn_toReal_caicVal2`).
* `Papers.arxiv_2511_02093.multiCAICHMDP`, `Papers.arxiv_2511_02093.productOrderGrid`,
  `Papers.arxiv_2511_02093.card_productOrderGrid`,
  `Papers.arxiv_2511_02093.daic_valueIter_le_caic`, and
  `Papers.arxiv_2511_02093.daic_strict_gap_single_item`: multi-item `K`-inventory CAIC/DAIC
  model, exponential `levels.card ^ K` product action-grid cardinality (`216` actions for `K = 3`
  and `6` levels), continuous upper bound on discretized DAIC value iteration, and strict gap
  `75 < 90` on the binary `{0, 200}` DAIC grid.

## Source correspondence

* Single-item and multi-item CAIC/DAIC dynamics and reward (`arXiv:2511.02093v1`, Section 1,
  lines 79–138, Equation `\label{eq:trans_inv}`, Equation `\label{rew_inv}`): `caicDemandVal`,
  `caicNextStock`, `caicDemandProb`, `caicItemOperatingReward`, `caicReward`, `caicHMDP`,
  `multiCAICReward`, `multiCAICHMDP`.
* Horizon-1 symbolic dynamic programming walkthrough (`arXiv:2511.02093v1`, Section 3.2,
  lines 882–961 and 1047–1110, Figures `\label{fig:piecewise_function}`): `caicVal1`,
  `caicOrder1`, `caicStagePolicy1`, `caicHMDP_valueIter_one_eq`, `caicStagePolicy1_isStageGreedy`,
  `caic_partition_bound_subst_identities`.
* Horizon-2 closed-form value function and Scarf's `(S, s)` policy (`arXiv:2511.02093v1`,
  Section 1, lines 158–186, Equation `\label{eq:vfun_inv}`, Figure `\label{fig:inv_policy}`):
  `caicVal2`, `scarfOrder`, `caicOrder2`, `caicStagePolicy2`, `caicOptimalSeq2`,
  `caicHMDP_valueIter_two_eq`, `caicStagePolicy2_isStageGreedy`, `caicOptimalSeq2_policyReturn_eq`,
  `continuousOn_toReal_caicVal2`.
* Multi-item DAIC versus CAIC action-space scaling (`arXiv:2511.02093v1`, Section 1 line 80 and
  Section 5.2 lines 1984–2031, Figures `\label{fig:invC}`): `productOrderGrid`,
  `card_productOrderGrid`,
  `card_productOrderGrid_three_six`, `daic_valueIter_le_caic`, `daic_strict_gap_single_item`.

## Formalization Notes

* **Boundary inequalities in Equations `\eqref{rew_inv}` and Figure
  `\ref{fig:piecewise_function_recent}` (`arXiv:2511.02093v1`, Section 1 lines 113–118 and
  127–132; Section 3.2 lines 947–955)**: Equation `\eqref{rew_inv}` writes weak inequalities on
  both the penalty and zero-cost branches (`x_i ≤ 0 : -∞` alongside `x_i ≥ 0 : 0`, and
  `∑ x_j ≥ C : -∞` alongside `∑ x_j ≤ C : 0`), and Figure `\ref{fig:piecewise_function_recent}`
  similarly overlaps at `x + a = 150` (`x' = 0`) and `x + a = 650` (`x' = 500`). As confirmed by
  lines 158, 163, and 889 (`x < 0 ∨ x > 500 : -∞` and `0 ≤ x ≤ 500` feasible), the intended
  feasible stock interval is the closed interval `[0, C]` (`caic_barrier_weak_guards_overlap`,
  `caic_strict_post_stock_guard_unattained`).
* **Floating-point constants in the Section 3.2 walkthrough (`arXiv:2511.02093v1`, lines 1072,
  1075, 1088, 1089, and 1105)**: The symbolic substitution display prints numerical approximations
  `135.00075`, `84.980494`, and `-14.99925` in place of the exact rational coefficients `135`,
  `85`, and `-15` (`caic_partition_bound_subst_identities`), which yield the exact horizon-2
  constants `277.5`, `232.5`, `82.5`, `132.5`, `102.5`, and `52.5` of Equation
  `\eqref{eq:vfun_inv}`.
* **Prose expression for Scarf's `(S, s)` reorder quantity (`arXiv:2511.02093v1`, Section 1
  line 173 vs. lines 177–185)**: Line 173 writes `S - s - x` in prose for the reorder quantity when
  `x < s`, whereas Scarf's `(S, s)` rule and the displayed policy `\pi^{*,2}(x)` on lines 181 and
  183 order `S - x` (`300 - x` for high demand and `200 - x` for low demand, with `S = s`); on line
  179, `\pi^{*,2}(x)` also writes `-∞` as a sentinel outside `[0, 500]`, where every real order
  quantity evaluates to extended-real value `⊥` (`scarf_prose_formula_neg_of_pos`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2511_02093

/-! ### Single-Item Continuous-Action Inventory Control (`caicHMDP`) -/

/-- Customer demand quantity in single-item inventory control: `150` under high demand (`true`)
and `50` under low demand (`false`). -/
def caicDemandVal (d : Bool) : ℝ :=
  if d then 150 else 50

/-- Unfolding definition of `caicDemandVal`. -/
theorem caicDemandVal_def (d : Bool) : caicDemandVal d = if d then 150 else 50 := rfl

/-- High-demand customer demand quantity equals `150`. -/
@[simp, grind =]
theorem caicDemandVal_true : caicDemandVal true = 150 := rfl

/-- Low-demand customer demand quantity equals `50`. -/
@[simp, grind =]
theorem caicDemandVal_false : caicDemandVal false = 50 := rfl

/-- Customer demand is strictly positive in both demand regimes. -/
theorem caicDemandVal_pos (d : Bool) : 0 < caicDemandVal d := by
  cases d <;> norm_num [caicDemandVal_def]

/-- Deterministic post-order, post-demand next stock level `x + a - caicDemandVal d`. -/
def caicNextStock (d : Bool) (x a : ℝ) : ℝ :=
  x + a - caicDemandVal d

/-- Unfolding definition of `caicNextStock`. -/
theorem caicNextStock_def (d : Bool) (x a : ℝ) :
    caicNextStock d x a = x + a - caicDemandVal d := rfl

/-- Next stock level under high demand equals `x + a - 150`. -/
@[simp, grind =]
theorem caicNextStock_true (x a : ℝ) : caicNextStock true x a = x + a - 150 := by
  simp [caicNextStock_def]

/-- Next stock level under low demand equals `x + a - 50`. -/
@[simp, grind =]
theorem caicNextStock_false (x a : ℝ) : caicNextStock false x a = x + a - 50 := by
  simp [caicNextStock_def]

/-- Probability that next-period customer demand is high (`d' = true`) conditioned on current
demand regime `d`: `7 / 10` when `d = true` and `3 / 10` when `d = false`. -/
noncomputable def caicDemandProb (d : Bool) : ℝ :=
  if d then (7 / 10 : ℝ) else (3 / 10 : ℝ)

/-- Unfolding definition of `caicDemandProb`. -/
theorem caicDemandProb_def (d : Bool) :
    caicDemandProb d = if d then (7 / 10 : ℝ) else (3 / 10 : ℝ) := rfl

/-- High-demand persistence probability `P(d' = true | d = true) = 7 / 10`. -/
@[simp, grind =]
theorem caicDemandProb_true : caicDemandProb true = 7 / 10 := rfl

/-- Low-to-high demand transition probability `P(d' = true | d = false) = 3 / 10`. -/
@[simp, grind =]
theorem caicDemandProb_false : caicDemandProb false = 3 / 10 := rfl

/-- Next-period high-demand probability is strictly positive. -/
theorem caicDemandProb_pos (d : Bool) : 0 < caicDemandProb d := by
  cases d <;> norm_num [caicDemandProb_def]

/-- Next-period low-demand probability `1 - caicDemandProb d` is strictly positive. -/
theorem one_sub_caicDemandProb_pos (d : Bool) : 0 < 1 - caicDemandProb d := by
  cases d <;> norm_num [caicDemandProb_def]

/-- Next-period high-demand probability lies in `[0, 1]`. -/
theorem caicDemandProb_mem_Icc (d : Bool) :
    0 ≤ caicDemandProb d ∧ caicDemandProb d ≤ 1 := by
  cases d <;> constructor <;> norm_num [caicDemandProb_def]

/-- Single-item operating reward combining fulfilled demand revenue `min x (demand d)`, linear
reorder cost `(1 / 10) * a`, and linear holding cost `(1 / 20) * x`. -/
noncomputable def caicItemOperatingReward (d : Bool) (x a : ℝ) : ℝ :=
  (if d then min x 150 else min x 50) - (1 / 10 : ℝ) * a - (1 / 20 : ℝ) * x

/-- Unfolding definition of `caicItemOperatingReward`. -/
theorem caicItemOperatingReward_def (d : Bool) (x a : ℝ) :
    caicItemOperatingReward d x a =
      (if d then min x 150 else min x 50) - (1 / 10 : ℝ) * a - (1 / 20 : ℝ) * x := rfl

/-- High-demand specialization of `caicItemOperatingReward`. -/
@[simp, grind =]
theorem caicItemOperatingReward_true (x a : ℝ) :
    caicItemOperatingReward true x a = min x 150 - (1 / 10 : ℝ) * a - (1 / 20 : ℝ) * x := rfl

/-- Low-demand specialization of `caicItemOperatingReward`. -/
@[simp, grind =]
theorem caicItemOperatingReward_false (x a : ℝ) :
    caicItemOperatingReward false x a = min x 50 - (1 / 10 : ℝ) * a - (1 / 20 : ℝ) * x := rfl

/-- Representation of `caicItemOperatingReward` via `min x (caicDemandVal d)`. -/
theorem caicItemOperatingReward_eq_min_demand (d : Bool) (x a : ℝ) :
    caicItemOperatingReward d x a =
      min x (caicDemandVal d) - (1 / 10 : ℝ) * a - (1 / 20 : ℝ) * x := by
  cases d <;> simp

/-- High-demand operating reward when `150 ≤ x`. -/
theorem caicItemOperatingReward_true_of_ge {x : ℝ} (hx : 150 ≤ x) (a : ℝ) :
    caicItemOperatingReward true x a = 150 - (1 / 10 : ℝ) * a - (1 / 20 : ℝ) * x := by
  rw [caicItemOperatingReward_true, min_eq_right hx]

/-- High-demand operating reward when `x ≤ 150`. -/
theorem caicItemOperatingReward_true_of_le {x : ℝ} (hx : x ≤ 150) (a : ℝ) :
    caicItemOperatingReward true x a = (19 / 20 : ℝ) * x - (1 / 10 : ℝ) * a := by
  rw [caicItemOperatingReward_true, min_eq_left hx]; ring

/-- Low-demand operating reward when `50 ≤ x`. -/
theorem caicItemOperatingReward_false_of_ge {x : ℝ} (hx : 50 ≤ x) (a : ℝ) :
    caicItemOperatingReward false x a = 50 - (1 / 10 : ℝ) * a - (1 / 20 : ℝ) * x := by
  rw [caicItemOperatingReward_false, min_eq_right hx]

/-- Low-demand operating reward when `x ≤ 50`. -/
theorem caicItemOperatingReward_false_of_le {x : ℝ} (hx : x ≤ 50) (a : ℝ) :
    caicItemOperatingReward false x a = (19 / 20 : ℝ) * x - (1 / 10 : ℝ) * a := by
  rw [caicItemOperatingReward_false, min_eq_left hx]; ring

/-- Complete four-branch piecewise-linear characterization of `caicItemOperatingReward`. -/
theorem caicItemOperatingReward_piecewise (x a : ℝ) :
    (150 ≤ x → caicItemOperatingReward true x a = 150 - (1 / 10 : ℝ) * a - (1 / 20 : ℝ) * x) ∧
    (x ≤ 150 → caicItemOperatingReward true x a = (19 / 20 : ℝ) * x - (1 / 10 : ℝ) * a) ∧
    (50 ≤ x → caicItemOperatingReward false x a = 50 - (1 / 10 : ℝ) * a - (1 / 20 : ℝ) * x) ∧
    (x ≤ 50 → caicItemOperatingReward false x a = (19 / 20 : ℝ) * x - (1 / 10 : ℝ) * a) :=
  ⟨fun h ↦ caicItemOperatingReward_true_of_ge h a,
   fun h ↦ caicItemOperatingReward_true_of_le h a,
   fun h ↦ caicItemOperatingReward_false_of_ge h a,
   fun h ↦ caicItemOperatingReward_false_of_le h a⟩

/-- Continuity of `x ↦ caicItemOperatingReward d x a` across the demand kink. -/
theorem continuous_caicItemOperatingReward (d : Bool) (a : ℝ) :
    Continuous fun x ↦ caicItemOperatingReward d x a := by
  have hmin : Continuous fun x : ℝ ↦ if d then min x 150 else min x 50 := by
    cases d <;> simpa using continuous_id.min continuous_const
  exact (hmin.sub continuous_const).sub (continuous_const.mul continuous_id)

/-- Extended-real single-item inventory reward enforcing `0 ≤ a`, `x ∈ [0, C]`, and
`x' ∈ [0, C]`, assigning `⊥` (`-∞`) to infeasible state-action-transition tuples. -/
noncomputable def caicReward (C : ℝ) (d : Bool) (x x' a : ℝ) : EReal :=
  if 0 ≤ a ∧ 0 ≤ x ∧ x ≤ C ∧ 0 ≤ x' ∧ x' ≤ C then
    (caicItemOperatingReward d x a : EReal)
  else
    ⊥

/-- Unfolding definition of `caicReward`. -/
theorem caicReward_def (C : ℝ) (d : Bool) (x x' a : ℝ) :
    caicReward C d x x' a =
      if 0 ≤ a ∧ 0 ≤ x ∧ x ≤ C ∧ 0 ≤ x' ∧ x' ≤ C then
        (caicItemOperatingReward d x a : EReal)
      else ⊥ := rfl

/-- Evaluation of `caicReward` on feasible transitions. -/
@[simp]
theorem caicReward_of_feasible {C : ℝ} {d : Bool} {x x' a : ℝ}
    (h : 0 ≤ a ∧ 0 ≤ x ∧ x ≤ C ∧ 0 ≤ x' ∧ x' ≤ C) :
    caicReward C d x x' a = (caicItemOperatingReward d x a : EReal) := by
  rw [caicReward_def]; split_ifs; rfl

/-- Evaluation of `caicReward` on infeasible transitions. -/
@[simp]
theorem caicReward_of_infeasible {C : ℝ} {d : Bool} {x x' a : ℝ}
    (h : ¬ (0 ≤ a ∧ 0 ≤ x ∧ x ≤ C ∧ 0 ≤ x' ∧ x' ≤ C)) :
    caicReward C d x x' a = ⊥ := by
  rw [caicReward_def]; split_ifs; rfl

/-- Single-item continuous-action inventory control (`CAIC`) factored HMDP with warehouse capacity
`C = 500` and undiscounted finite-horizon factor `discount = 1`. -/
noncomputable def caicHMDP : FactoredHMDP 1 1 1 where
  paramDim := fun _ ↦ 1
  boolCPF := fun _ s _ ↦ caicDemandProb (s.1 0)
  contTrans := fun s _ u _ ↦ caicNextStock (s.1 0) (s.2 0) (u.2 0)
  reward := fun s s' u ↦ caicReward 500 (s.1 0) (s.2 0) (s'.2 0) (u.2 0)
  discount := 1

/-- Unfolding definition of `caicHMDP`. -/
theorem caicHMDP_def :
    caicHMDP =
      { paramDim := fun _ ↦ 1
        boolCPF := fun _ s _ ↦ caicDemandProb (s.1 0)
        contTrans := fun s _ u _ ↦ caicNextStock (s.1 0) (s.2 0) (u.2 0)
        reward := fun s s' u ↦ caicReward 500 (s.1 0) (s.2 0) (s'.2 0) (u.2 0)
        discount := 1 } := rfl

/-- Action parameter dimension of `caicHMDP` equals `1`. -/
@[simp, grind =]
theorem caicHMDP_paramDim (k : Fin 1) : caicHMDP.paramDim k = 1 := rfl

/-- Demand boolean CPF of `caicHMDP`. -/
@[simp, grind =]
theorem caicHMDP_boolCPF (i : Fin 1) (s : HybridState 1 1)
    (u : ActionChoice 1 caicHMDP.paramDim) :
    caicHMDP.boolCPF i s u = caicDemandProb (s.1 0) := rfl

/-- Continuous stock transition of `caicHMDP`. -/
@[simp, grind =]
theorem caicHMDP_contTrans (s : HybridState 1 1) (b' : Fin 1 → Bool)
    (u : ActionChoice 1 caicHMDP.paramDim) (j : Fin 1) :
    caicHMDP.contTrans s b' u j =
      caicNextStock (s.1 0) (s.2 0) (u.2 ⟨0, Nat.zero_lt_one⟩) := rfl

/-- Immediate reward projection of `caicHMDP`. -/
@[simp, grind =]
theorem caicHMDP_reward (s s' : HybridState 1 1) (u : ActionChoice 1 caicHMDP.paramDim) :
    caicHMDP.reward s s' u =
      caicReward 500 (s.1 0) (s.2 0) (s'.2 0) (u.2 ⟨0, Nat.zero_lt_one⟩) := rfl

/-- Stage discount factor of `caicHMDP` equals `1`. -/
@[simp, grind =]
theorem caicHMDP_discount : caicHMDP.discount = 1 := rfl

private def caicIdx (k : Fin 1) : Fin (caicHMDP.paramDim k) := ⟨0, Nat.zero_lt_one⟩

/-- `caicHMDP` is a well-formed stochastic factored HMDP (`discount = 1 ∈ [0, 1]` and Bernoulli
demand probabilities `0.7, 0.3 ∈ [0, 1]`). -/
theorem caicHMDP_isStochasticHMDP : caicHMDP.IsStochasticHMDP := by
  rw [isStochasticHMDP_iff]
  refine ⟨by norm_num, by norm_num, fun _ s _ ↦ ?_⟩
  rw [caicHMDP_boolCPF]
  exact caicDemandProb_mem_Icc (s.1 0)

private theorem caicHMDP_bellmanQ_eq {V : HybridState 1 1 → EReal} {v : Bool → ℝ → ℝ}
    (hv : ∀ (b : Bool) (x' : ℝ), 0 ≤ x' → x' ≤ 500 →
      V ((fun _ ↦ b), fun _ ↦ x') = (v b x' : EReal))
    (k : Fin 1) (s : HybridState 1 1) (y : Fin (caicHMDP.paramDim k) → ℝ) :
    caicHMDP.bellmanQ V k s y =
      if 0 ≤ y (caicIdx k) ∧ 0 ≤ s.2 0 ∧ s.2 0 ≤ 500 ∧
          0 ≤ caicNextStock (s.1 0) (s.2 0) (y (caicIdx k)) ∧
          caicNextStock (s.1 0) (s.2 0) (y (caicIdx k)) ≤ 500 then
        ((caicItemOperatingReward (s.1 0) (s.2 0) (y (caicIdx k)) +
            caicDemandProb (s.1 0) * v true (caicNextStock (s.1 0) (s.2 0) (y (caicIdx k))) +
            (1 - caicDemandProb (s.1 0)) *
              v false (caicNextStock (s.1 0) (s.2 0) (y (caicIdx k))) : ℝ) : EReal)
      else ⊥ := by
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  rw [bellmanQ_one_bool]
  have hct_t : caicHMDP.contTrans s (fun _ ↦ true) ⟨0, y⟩ =
      fun _ ↦ caicNextStock (s.1 0) (s.2 0) (y (caicIdx 0)) := by ext j; rfl
  have hct_f : caicHMDP.contTrans s (fun _ ↦ false) ⟨0, y⟩ =
      fun _ ↦ caicNextStock (s.1 0) (s.2 0) (y (caicIdx 0)) := by ext j; rfl
  rw [hct_t, hct_f, caicHMDP_boolCPF, caicHMDP_reward, caicHMDP_reward, caicHMDP_discount]
  change (caicDemandProb (s.1 0) : EReal) *
      (caicReward 500 (s.1 0) (s.2 0) (caicNextStock (s.1 0) (s.2 0) (y (caicIdx 0)))
          (y (caicIdx 0)) +
        ((1 : ℝ) : EReal) *
          V ((fun _ ↦ true), fun _ ↦ caicNextStock (s.1 0) (s.2 0) (y (caicIdx 0)))) +
    ((1 - caicDemandProb (s.1 0) : ℝ) : EReal) *
      (caicReward 500 (s.1 0) (s.2 0) (caicNextStock (s.1 0) (s.2 0) (y (caicIdx 0)))
          (y (caicIdx 0)) +
        ((1 : ℝ) : EReal) *
          V ((fun _ ↦ false), fun _ ↦ caicNextStock (s.1 0) (s.2 0) (y (caicIdx 0)))) = _
  split_ifs with hfeas
  · rw [caicReward_of_feasible hfeas, hv true _ hfeas.2.2.2.1 hfeas.2.2.2.2,
      hv false _ hfeas.2.2.2.1 hfeas.2.2.2.2]
    norm_cast
    ring
  · rw [caicReward_of_infeasible hfeas, EReal.bot_add, EReal.bot_add,
      EReal.coe_mul_bot_of_pos (caicDemandProb_pos (s.1 0)),
      EReal.coe_mul_bot_of_pos (one_sub_caicDemandProb_pos (s.1 0)), EReal.bot_add]

/-! ### Exact Horizon-1 Closed-Form Value Function and Stage-1 Scarf Policy -/

/-- Real-valued piecewise-linear formula for the horizon-1 CAIC value function on `[0, 500]`. -/
noncomputable def caicVal1Real (d : Bool) (x : ℝ) : ℝ :=
  if d then
    if 150 ≤ x then 150 - (1 / 20 : ℝ) * x else (-15 : ℝ) + (21 / 20 : ℝ) * x
  else
    if 50 ≤ x then 50 - (1 / 20 : ℝ) * x else (-5 : ℝ) + (21 / 20 : ℝ) * x

/-- Unfolding definition of `caicVal1Real`. -/
theorem caicVal1Real_def (d : Bool) (x : ℝ) :
    caicVal1Real d x =
      if d then
        if 150 ≤ x then 150 - (1 / 20 : ℝ) * x else (-15 : ℝ) + (21 / 20 : ℝ) * x
      else
        if 50 ≤ x then 50 - (1 / 20 : ℝ) * x else (-5 : ℝ) + (21 / 20 : ℝ) * x := rfl

/-- High-demand specialization of `caicVal1Real`. -/
@[simp, grind =]
theorem caicVal1Real_true (x : ℝ) :
    caicVal1Real true x =
      if 150 ≤ x then 150 - (1 / 20 : ℝ) * x else (-15 : ℝ) + (21 / 20 : ℝ) * x := rfl

/-- Low-demand specialization of `caicVal1Real`. -/
@[simp, grind =]
theorem caicVal1Real_false (x : ℝ) :
    caicVal1Real false x =
      if 50 ≤ x then 50 - (1 / 20 : ℝ) * x else (-5 : ℝ) + (21 / 20 : ℝ) * x := rfl

/-- Exact closed-form extended-real value function `V¹(d, x)` at horizon `1` for `caicHMDP`. -/
noncomputable def caicVal1 (d : Bool) (x : ℝ) : EReal :=
  if x < 0 ∨ 500 < x then ⊥
  else if d then
    if 150 ≤ x then ((150 - (1 / 20 : ℝ) * x : ℝ) : EReal)
    else (((-15 : ℝ) + (21 / 20 : ℝ) * x : ℝ) : EReal)
  else
    if 50 ≤ x then ((50 - (1 / 20 : ℝ) * x : ℝ) : EReal)
    else (((-5 : ℝ) + (21 / 20 : ℝ) * x : ℝ) : EReal)

/-- Unfolding definition of `caicVal1`. -/
theorem caicVal1_def (d : Bool) (x : ℝ) :
    caicVal1 d x =
      if x < 0 ∨ 500 < x then ⊥
      else if d then
        if 150 ≤ x then ((150 - (1 / 20 : ℝ) * x : ℝ) : EReal)
        else (((-15 : ℝ) + (21 / 20 : ℝ) * x : ℝ) : EReal)
      else
        if 50 ≤ x then ((50 - (1 / 20 : ℝ) * x : ℝ) : EReal)
        else (((-5 : ℝ) + (21 / 20 : ℝ) * x : ℝ) : EReal) := rfl

/-- Outside `[0, 500]`, `caicVal1` evaluates to `⊥`. -/
@[simp]
theorem caicVal1_of_out_of_bounds {d : Bool} {x : ℝ} (hx : x < 0 ∨ 500 < x) :
    caicVal1 d x = ⊥ := by
  rw [caicVal1_def]; split_ifs; rfl

/-- On `[0, 500]`, `caicVal1 d x` coincides with `(caicVal1Real d x : EReal)`. -/
theorem caicVal1_eq_coe_of_mem_Icc {d : Bool} {x : ℝ} (hx0 : 0 ≤ x) (hx500 : x ≤ 500) :
    caicVal1 d x = (caicVal1Real d x : EReal) := by
  have hnot : ¬ (x < 0 ∨ 500 < x) := by push Not; exact ⟨hx0, hx500⟩
  cases d
  · simp only [caicVal1_def, hnot, ↓reduceIte, Bool.false_eq_true, caicVal1Real_false]
    split_ifs <;> rfl
  · simp only [caicVal1_def, hnot, ↓reduceIte, caicVal1Real_true]
    split_ifs <;> rfl

/-- High-demand closed-interval branch of `caicVal1` on `[150, 500]`. -/
theorem caicVal1_true_of_ge {x : ℝ} (hx150 : 150 ≤ x) (hx500 : x ≤ 500) :
    caicVal1 true x = ((150 - (1 / 20 : ℝ) * x : ℝ) : EReal) := by
  rw [caicVal1_eq_coe_of_mem_Icc (by linarith) hx500, caicVal1Real_true]
  split_ifs; rfl

/-- High-demand closed-interval branch of `caicVal1` on `[0, 150]`. -/
theorem caicVal1_true_of_le {x : ℝ} (hx0 : 0 ≤ x) (hx150 : x ≤ 150) :
    caicVal1 true x = (((-15 : ℝ) + (21 / 20 : ℝ) * x : ℝ) : EReal) := by
  rw [caicVal1_eq_coe_of_mem_Icc hx0 (by linarith), caicVal1Real_true]
  split_ifs with h
  · congr 1; linarith
  · rfl

/-- Low-demand closed-interval branch of `caicVal1` on `[50, 500]`. -/
theorem caicVal1_false_of_ge {x : ℝ} (hx50 : 50 ≤ x) (hx500 : x ≤ 500) :
    caicVal1 false x = ((50 - (1 / 20 : ℝ) * x : ℝ) : EReal) := by
  rw [caicVal1_eq_coe_of_mem_Icc (by linarith) hx500, caicVal1Real_false]
  split_ifs; rfl

/-- Low-demand closed-interval branch of `caicVal1` on `[0, 50]`. -/
theorem caicVal1_false_of_le {x : ℝ} (hx0 : 0 ≤ x) (hx50 : x ≤ 50) :
    caicVal1 false x = (((-5 : ℝ) + (21 / 20 : ℝ) * x : ℝ) : EReal) := by
  rw [caicVal1_eq_coe_of_mem_Icc hx0 (by linarith), caicVal1Real_false]
  split_ifs with h
  · congr 1; linarith
  · rfl

/-- Continuity of `caicVal1Real d` on `ℝ`. -/
theorem continuous_caicVal1Real (d : Bool) : Continuous (caicVal1Real d) := by
  cases d
  · change Continuous fun x : ℝ ↦
      if 50 ≤ x then 50 - (1 / 20 : ℝ) * x else (-5 : ℝ) + (21 / 20 : ℝ) * x
    refine continuous_if_le continuous_const continuous_id
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun x hx ↦ ?_
    subst hx; norm_num
  · change Continuous fun x : ℝ ↦
      if 150 ≤ x then 150 - (1 / 20 : ℝ) * x else (-15 : ℝ) + (21 / 20 : ℝ) * x
    refine continuous_if_le continuous_const continuous_id
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun x hx ↦ ?_
    subst hx; norm_num

/-- Stage-1 greedy order-up-to quantity `caicOrder1 d x`: orders just enough to cover single-period
demand (`150 - x` or `50 - x`) when current stock is below demand, and `0` otherwise. -/
noncomputable def caicOrder1 (d : Bool) (x : ℝ) : ℝ :=
  if x < 0 ∨ 500 < x then 0
  else if d then
    if 150 ≤ x then 0 else 150 - x
  else
    if 50 ≤ x then 0 else 50 - x

/-- Unfolding definition of `caicOrder1`. -/
theorem caicOrder1_def (d : Bool) (x : ℝ) :
    caicOrder1 d x =
      if x < 0 ∨ 500 < x then 0
      else if d then
        if 150 ≤ x then 0 else 150 - x
      else
        if 50 ≤ x then 0 else 50 - x := rfl

/-- Outside `[0, 500]`, `caicOrder1` returns `0`. -/
@[simp]
theorem caicOrder1_of_out_of_bounds {d : Bool} {x : ℝ} (hx : x < 0 ∨ 500 < x) :
    caicOrder1 d x = 0 := by
  rw [caicOrder1_def]; split_ifs; rfl

/-- Stage-1 feedback policy for `caicHMDP` induced by `caicOrder1`. -/
noncomputable def caicStagePolicy1 : caicHMDP.StagePolicy :=
  fun s ↦ ⟨0, fun _ ↦ caicOrder1 (s.1 0) (s.2 0)⟩

/-- Unfolding definition of `caicStagePolicy1`. -/
theorem caicStagePolicy1_def (s : HybridState 1 1) :
    caicStagePolicy1 s = ⟨0, fun _ ↦ caicOrder1 (s.1 0) (s.2 0)⟩ := rfl

/-- Action index selected by `caicStagePolicy1` is `0`. -/
@[simp, grind =]
theorem caicStagePolicy1_fst (s : HybridState 1 1) : (caicStagePolicy1 s).1 = 0 := rfl

/-- Continuous order parameter selected by `caicStagePolicy1` equals `caicOrder1`. -/
@[simp, grind =]
theorem caicStagePolicy1_snd (s : HybridState 1 1) (j : Fin (caicHMDP.paramDim 0)) :
    (caicStagePolicy1 s).2 j = caicOrder1 (s.1 0) (s.2 0) := rfl

private theorem caicHMDP_bellmanQ_zero_le_caicVal1 (k : Fin 1) (s : HybridState 1 1)
    (y : Fin (caicHMDP.paramDim k) → ℝ) :
    caicHMDP.bellmanQ (caicHMDP.valueIter 0) k s y ≤ caicVal1 (s.1 0) (s.2 0) := by
  rw [caicHMDP_bellmanQ_eq (v := fun _ _ ↦ 0) (fun _ _ _ _ ↦ by rw [valueIter_zero]; rfl)]
  split_ifs with hfeas
  · rcases hfeas with ⟨ha, hx0, hx500, hx'0, hx'500⟩
    rw [caicVal1_eq_coe_of_mem_Icc hx0 hx500, EReal.coe_le_coe_iff]
    simp only [mul_zero, add_zero]
    cases hd : s.1 0
    · simp only [hd, caicNextStock_false] at hx'0 hx'500 ⊢
      rw [caicVal1Real_false]
      split_ifs with h50
      · rw [caicItemOperatingReward_false_of_ge h50]; linarith
      · rw [caicItemOperatingReward_false_of_le (le_of_not_ge h50)]; linarith
    · simp only [hd, caicNextStock_true] at hx'0 hx'500 ⊢
      rw [caicVal1Real_true]
      split_ifs with h150
      · rw [caicItemOperatingReward_true_of_ge h150]; linarith
      · rw [caicItemOperatingReward_true_of_le (le_of_not_ge h150)]; linarith
  · exact bot_le

private theorem caicHMDP_bellmanQ_zero_stagePolicy1 (s : HybridState 1 1) :
    caicHMDP.bellmanQ (caicHMDP.valueIter 0) 0 s (fun _ ↦ caicOrder1 (s.1 0) (s.2 0)) =
      caicVal1 (s.1 0) (s.2 0) := by
  rw [caicHMDP_bellmanQ_eq (v := fun _ _ ↦ 0) (fun _ _ _ _ ↦ by rw [valueIter_zero]; rfl)]
  by_cases hout : s.2 0 < 0 ∨ 500 < s.2 0
  · rw [caicVal1_of_out_of_bounds hout]
    split_ifs with hfeas
    · rcases hfeas with ⟨_, hx0, hx500, _, _⟩
      rcases hout with hlt | hgt <;> linarith
    · rfl
  · have hx0 : 0 ≤ s.2 0 := by push Not at hout; exact hout.1
    have hx500 : s.2 0 ≤ 500 := by push Not at hout; exact hout.2
    rw [caicVal1_eq_coe_of_mem_Icc hx0 hx500]
    simp only [mul_zero, add_zero]
    cases hd : s.1 0
    · have hord : caicOrder1 false (s.2 0) = if 50 ≤ s.2 0 then 0 else 50 - s.2 0 := by
        simp [caicOrder1_def, hout]
      rw [hd] at *
      rw [hord, caicNextStock_false, caicVal1Real_false]
      split_ifs with h50 hfeas hfeas'
      · rw [caicItemOperatingReward_false_of_ge h50]; congr 1; ring
      · exfalso; exact hfeas ⟨le_rfl, hx0, hx500, by linarith, by linarith⟩
      · rw [caicItemOperatingReward_false_of_le (le_of_not_ge h50)]; congr 1; ring
      · exfalso; exact hfeas' ⟨by linarith, hx0, hx500, by linarith, by linarith⟩
    · have hord : caicOrder1 true (s.2 0) = if 150 ≤ s.2 0 then 0 else 150 - s.2 0 := by
        simp [caicOrder1_def, hout]
      rw [hd] at *
      rw [hord, caicNextStock_true, caicVal1Real_true]
      split_ifs with h150 hfeas hfeas'
      · rw [caicItemOperatingReward_true_of_ge h150]; congr 1; ring
      · exfalso; exact hfeas ⟨le_rfl, hx0, hx500, by linarith, by linarith⟩
      · rw [caicItemOperatingReward_true_of_le (le_of_not_ge h150)]; congr 1; ring
      · exfalso; exact hfeas' ⟨by linarith, hx0, hx500, by linarith, by linarith⟩

/-- Exact horizon-1 value function of `caicHMDP`: one step of Bellman value iteration from `0`
equals the closed-form piecewise-linear function `caicVal1`. -/
theorem caicHMDP_valueIter_one_eq (s : HybridState 1 1) :
    caicHMDP.valueIter 1 s = caicVal1 (s.1 0) (s.2 0) := by
  rw [valueIter_succ caicHMDP 0]
  refine le_antisymm ?_ ?_
  · rw [bellmanBackup_le_iff]
    exact fun k y ↦ caicHMDP_bellmanQ_zero_le_caicVal1 k s y
  · rw [← caicHMDP_bellmanQ_zero_stagePolicy1 s]
    exact le_bellmanBackup caicHMDP (caicHMDP.valueIter 0) 0 s _

/-- `caicStagePolicy1` is stagewise greedy with respect to `caicHMDP.valueIter 0`. -/
theorem caicStagePolicy1_isStageGreedy :
    caicHMDP.IsStageGreedy (caicHMDP.valueIter 0) caicStagePolicy1 := by
  rw [isStageGreedy_iff]
  intro s
  have hstep : caicHMDP.bellmanBackup (caicHMDP.valueIter 0) s = caicHMDP.valueIter 1 s := by
    rw [valueIter_succ caicHMDP 0]
  rw [policyStepEval_def, hstep, caicHMDP_valueIter_one_eq]
  exact caicHMDP_bellmanQ_zero_stagePolicy1 s

/-- Exact rational partition-bound substitution identities for the high-demand CAIC symbolic
maximization (`135 + (1 / 20) * x`, `85 + (1 / 20) * x`, and `-15 + (21 / 20) * x`). -/
theorem caic_partition_bound_subst_identities (x : ℝ) :
    150 - (1 / 10 : ℝ) * (150 - x) - (1 / 20 : ℝ) * x = 135 + (1 / 20 : ℝ) * x ∧
    150 - (1 / 10 : ℝ) * (650 - x) - (1 / 20 : ℝ) * x = 85 + (1 / 20 : ℝ) * x ∧
    (19 / 20 : ℝ) * x - (1 / 10 : ℝ) * (150 - x) = -15 + (21 / 20 : ℝ) * x := by
  refine ⟨by ring, by ring, by ring⟩

/-- Non-exclusivity witness for weak boundary guards `x ≤ 0` and `0 ≤ x` at `x = 0` and weak
capacity guards `x ≤ C` and `C ≤ x` at `x = C`. -/
theorem caic_barrier_weak_guards_overlap (C : ℝ) :
    ((0 : ℝ) ≤ 0 ∧ 0 ≤ (0 : ℝ)) ∧ (C ≤ C ∧ C ≤ C) ∧
      ∀ x : ℝ, (150 : ℝ) ≤ x + (150 - x) ∧ x + (150 - x) ≤ 150 := by
  refine ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, fun x ↦ ⟨by linarith, by linarith⟩⟩

/-- If post-transition stock `x' = 0` were excluded by a strict guard `0 < x'`, then at high demand
and `x = 100` every real order quantity `a` would yield value strictly below `caicVal1 true 100`. -/
theorem caic_strict_post_stock_guard_unattained (a : ℝ) :
    (if 0 ≤ a ∧ 0 < caicNextStock true 100 a ∧ caicNextStock true 100 a ≤ 500 then
        (caicItemOperatingReward true 100 a : EReal)
      else ⊥) < caicVal1 true 100 := by
  have hval : caicVal1 true 100 = ((90 : ℝ) : EReal) := by
    rw [caicVal1_true_of_le (by norm_num) (by norm_num)]; norm_num
  rw [hval]
  split_ifs with h
  · rw [caicItemOperatingReward_true_of_le (by norm_num), EReal.coe_lt_coe_iff]
    rw [caicNextStock_true] at h
    linarith [h.2.1]
  · exact EReal.bot_lt_coe 90

/-! ### Exact Horizon-2 Closed-Form Value Function and Scarf's `(S, s)` Policy -/

/-- Real-valued piecewise-linear formula for the horizon-2 CAIC value function on `[0, 500]`. -/
noncomputable def caicVal2Real (d : Bool) (x : ℝ) : ℝ :=
  if d then
    if 300 ≤ x then (555 / 2 : ℝ) - (1 / 10 : ℝ) * x
    else if 150 ≤ x then (465 / 2 : ℝ) + (1 / 20 : ℝ) * x
    else (165 / 2 : ℝ) + (21 / 20 : ℝ) * x
  else
    if 200 ≤ x then (265 / 2 : ℝ) - (1 / 10 : ℝ) * x
    else if 50 ≤ x then (205 / 2 : ℝ) + (1 / 20 : ℝ) * x
    else (105 / 2 : ℝ) + (21 / 20 : ℝ) * x

/-- Unfolding definition of `caicVal2Real`. -/
theorem caicVal2Real_def (d : Bool) (x : ℝ) :
    caicVal2Real d x =
      if d then
        if 300 ≤ x then (555 / 2 : ℝ) - (1 / 10 : ℝ) * x
        else if 150 ≤ x then (465 / 2 : ℝ) + (1 / 20 : ℝ) * x
        else (165 / 2 : ℝ) + (21 / 20 : ℝ) * x
      else
        if 200 ≤ x then (265 / 2 : ℝ) - (1 / 10 : ℝ) * x
        else if 50 ≤ x then (205 / 2 : ℝ) + (1 / 20 : ℝ) * x
        else (105 / 2 : ℝ) + (21 / 20 : ℝ) * x := rfl

/-- High-demand specialization of `caicVal2Real`. -/
@[simp, grind =]
theorem caicVal2Real_true (x : ℝ) :
    caicVal2Real true x =
      if 300 ≤ x then (555 / 2 : ℝ) - (1 / 10 : ℝ) * x
      else if 150 ≤ x then (465 / 2 : ℝ) + (1 / 20 : ℝ) * x
      else (165 / 2 : ℝ) + (21 / 20 : ℝ) * x := rfl

/-- Low-demand specialization of `caicVal2Real`. -/
@[simp, grind =]
theorem caicVal2Real_false (x : ℝ) :
    caicVal2Real false x =
      if 200 ≤ x then (265 / 2 : ℝ) - (1 / 10 : ℝ) * x
      else if 50 ≤ x then (205 / 2 : ℝ) + (1 / 20 : ℝ) * x
      else (105 / 2 : ℝ) + (21 / 20 : ℝ) * x := rfl

/-- Exact closed-form extended-real value function `V²(d, x)` at horizon `2` for `caicHMDP`. -/
noncomputable def caicVal2 (d : Bool) (x : ℝ) : EReal :=
  if x < 0 ∨ 500 < x then ⊥
  else if d then
    if 300 ≤ x then (((555 / 2 : ℝ) - (1 / 10 : ℝ) * x : ℝ) : EReal)
    else if 150 ≤ x then (((465 / 2 : ℝ) + (1 / 20 : ℝ) * x : ℝ) : EReal)
    else (((165 / 2 : ℝ) + (21 / 20 : ℝ) * x : ℝ) : EReal)
  else
    if 200 ≤ x then (((265 / 2 : ℝ) - (1 / 10 : ℝ) * x : ℝ) : EReal)
    else if 50 ≤ x then (((205 / 2 : ℝ) + (1 / 20 : ℝ) * x : ℝ) : EReal)
    else (((105 / 2 : ℝ) + (21 / 20 : ℝ) * x : ℝ) : EReal)

/-- Unfolding definition of `caicVal2`. -/
theorem caicVal2_def (d : Bool) (x : ℝ) :
    caicVal2 d x =
      if x < 0 ∨ 500 < x then ⊥
      else if d then
        if 300 ≤ x then (((555 / 2 : ℝ) - (1 / 10 : ℝ) * x : ℝ) : EReal)
        else if 150 ≤ x then (((465 / 2 : ℝ) + (1 / 20 : ℝ) * x : ℝ) : EReal)
        else (((165 / 2 : ℝ) + (21 / 20 : ℝ) * x : ℝ) : EReal)
      else
        if 200 ≤ x then (((265 / 2 : ℝ) - (1 / 10 : ℝ) * x : ℝ) : EReal)
        else if 50 ≤ x then (((205 / 2 : ℝ) + (1 / 20 : ℝ) * x : ℝ) : EReal)
        else (((105 / 2 : ℝ) + (21 / 20 : ℝ) * x : ℝ) : EReal) := rfl

/-- Outside `[0, 500]`, `caicVal2` evaluates to `⊥`. -/
@[simp]
theorem caicVal2_of_out_of_bounds {d : Bool} {x : ℝ} (hx : x < 0 ∨ 500 < x) :
    caicVal2 d x = ⊥ := by
  rw [caicVal2_def]; split_ifs; rfl

/-- On `[0, 500]`, `caicVal2 d x` coincides with `(caicVal2Real d x : EReal)`. -/
theorem caicVal2_eq_coe_of_mem_Icc {d : Bool} {x : ℝ} (hx0 : 0 ≤ x) (hx500 : x ≤ 500) :
    caicVal2 d x = (caicVal2Real d x : EReal) := by
  have hnot : ¬ (x < 0 ∨ 500 < x) := by push Not; exact ⟨hx0, hx500⟩
  cases d
  · simp only [caicVal2_def, hnot, ↓reduceIte, Bool.false_eq_true, caicVal2Real_false]
    split_ifs <;> rfl
  · simp only [caicVal2_def, hnot, ↓reduceIte, caicVal2Real_true]
    split_ifs <;> rfl

/-- On `Set.Icc 0 500`, the real projection `(caicVal2 d x).toReal` equals `caicVal2Real d x`. -/
@[simp]
theorem toReal_caicVal2_of_mem_Icc {d : Bool} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 500) :
    (caicVal2 d x).toReal = caicVal2Real d x := by
  rw [caicVal2_eq_coe_of_mem_Icc hx.1 hx.2, EReal.toReal_coe]

/-- Complete closed-interval six-branch characterization of `caicVal2` on `[0, 500]`, verifying
exact agreement at all interior breakpoints `x = 50, 150, 200, 300`. -/
theorem caicVal2_closed_branches (x : ℝ) :
    (300 ≤ x → x ≤ 500 →
      caicVal2 true x = (((555 / 2 : ℝ) - (1 / 10 : ℝ) * x : ℝ) : EReal)) ∧
    (150 ≤ x → x ≤ 300 →
      caicVal2 true x = (((465 / 2 : ℝ) + (1 / 20 : ℝ) * x : ℝ) : EReal)) ∧
    (0 ≤ x → x ≤ 150 →
      caicVal2 true x = (((165 / 2 : ℝ) + (21 / 20 : ℝ) * x : ℝ) : EReal)) ∧
    (200 ≤ x → x ≤ 500 →
      caicVal2 false x = (((265 / 2 : ℝ) - (1 / 10 : ℝ) * x : ℝ) : EReal)) ∧
    (50 ≤ x → x ≤ 200 →
      caicVal2 false x = (((205 / 2 : ℝ) + (1 / 20 : ℝ) * x : ℝ) : EReal)) ∧
    (0 ≤ x → x ≤ 50 →
      caicVal2 false x = (((105 / 2 : ℝ) + (21 / 20 : ℝ) * x : ℝ) : EReal)) := by
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_,
    fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · rw [caicVal2_eq_coe_of_mem_Icc (by linarith) h2, caicVal2Real_true]; split_ifs; rfl
  · rw [caicVal2_eq_coe_of_mem_Icc (by linarith) (by linarith), caicVal2Real_true]
    split_ifs <;> first | (congr 1; linarith) | rfl
  · rw [caicVal2_eq_coe_of_mem_Icc h1 (by linarith), caicVal2Real_true]
    split_ifs <;> first | (congr 1; linarith) | rfl
  · rw [caicVal2_eq_coe_of_mem_Icc (by linarith) h2, caicVal2Real_false]; split_ifs; rfl
  · rw [caicVal2_eq_coe_of_mem_Icc (by linarith) (by linarith), caicVal2Real_false]
    split_ifs <;> first | (congr 1; linarith) | rfl
  · rw [caicVal2_eq_coe_of_mem_Icc h1 (by linarith), caicVal2Real_false]
    split_ifs <;> first | (congr 1; linarith) | rfl

/-- Continuity of `caicVal2Real d` across all piecewise-linear breakpoints on `ℝ`. -/
theorem continuous_caicVal2Real (d : Bool) : Continuous (caicVal2Real d) := by
  cases d
  · change Continuous fun x : ℝ ↦
      if 200 ≤ x then (265 / 2 : ℝ) - (1 / 10 : ℝ) * x
      else if 50 ≤ x then (205 / 2 : ℝ) + (1 / 20 : ℝ) * x
      else (105 / 2 : ℝ) + (21 / 20 : ℝ) * x
    have hlow : Continuous fun x : ℝ ↦
        if 50 ≤ x then (205 / 2 : ℝ) + (1 / 20 : ℝ) * x
        else (105 / 2 : ℝ) + (21 / 20 : ℝ) * x := by
      refine continuous_if_le continuous_const continuous_id
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun x hx ↦ ?_
      subst hx; norm_num
    refine continuous_if_le continuous_const continuous_id
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn hlow.continuousOn
      fun x hx ↦ ?_
    subst hx; norm_num
  · change Continuous fun x : ℝ ↦
      if 300 ≤ x then (555 / 2 : ℝ) - (1 / 10 : ℝ) * x
      else if 150 ≤ x then (465 / 2 : ℝ) + (1 / 20 : ℝ) * x
      else (165 / 2 : ℝ) + (21 / 20 : ℝ) * x
    have hlow : Continuous fun x : ℝ ↦
        if 150 ≤ x then (465 / 2 : ℝ) + (1 / 20 : ℝ) * x
        else (165 / 2 : ℝ) + (21 / 20 : ℝ) * x := by
      refine continuous_if_le continuous_const continuous_id
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun x hx ↦ ?_
      subst hx; norm_num
    refine continuous_if_le continuous_const continuous_id
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn hlow.continuousOn
      fun x hx ↦ ?_
    subst hx; norm_num

/-- Continuity of the real part of `caicVal2 d` on the feasible capacity interval `[0, 500]`. -/
theorem continuousOn_toReal_caicVal2 (d : Bool) :
    ContinuousOn (fun x ↦ (caicVal2 d x).toReal) (Set.Icc 0 500) :=
  (continuous_caicVal2Real d).continuousOn.congr fun _ hx ↦ toReal_caicVal2_of_mem_Icc hx

/-- Scarf's `(S, s)` reorder rule: orders `0` when current stock `x` meets or exceeds the reorder
threshold `s_thresh`, and orders `S - x` up to target stock `S` when `x < s_thresh`. -/
noncomputable def scarfOrder (S s_thresh x : ℝ) : ℝ :=
  if s_thresh ≤ x then 0 else S - x

/-- Unfolding definition of `scarfOrder`. -/
theorem scarfOrder_def (S s_thresh x : ℝ) :
    scarfOrder S s_thresh x = if s_thresh ≤ x then 0 else S - x := rfl

/-- When `s_thresh ≤ x`, Scarf's `(S, s)` policy orders `0`. -/
@[simp, grind =]
theorem scarfOrder_of_le {S s_thresh x : ℝ} (h : s_thresh ≤ x) :
    scarfOrder S s_thresh x = 0 := by
  rw [scarfOrder_def]; split_ifs; rfl

/-- When `x < s_thresh`, Scarf's `(S, s)` policy orders `S - x`. -/
@[simp, grind =]
theorem scarfOrder_of_lt {S s_thresh x : ℝ} (h : x < s_thresh) :
    scarfOrder S s_thresh x = S - x := by
  rw [scarfOrder_def]; split_ifs with h'
  · exfalso; linarith
  · rfl

/-- When `S = s_thresh` and `0 < x < S`, `scarfOrder S S x = S - x` is strictly positive whereas
the subtracted expression `S - s_thresh - x = -x` is strictly negative. -/
theorem scarf_prose_formula_neg_of_pos {S x : ℝ} (hx0 : 0 < x) (hxS : x < S) :
    S - S - x < 0 ∧ 0 < scarfOrder S S x := by
  rw [scarfOrder_of_lt hxS]
  exact ⟨by linarith, by linarith⟩

/-- Stage-2 optimal Scarf `(S, s)` reorder quantity for `caicHMDP`: `(S, s) = (300, 300)` under
high demand and `(S, s) = (200, 200)` under low demand on `[0, 500]`. -/
noncomputable def caicOrder2 (d : Bool) (x : ℝ) : ℝ :=
  if x < 0 ∨ 500 < x then 0
  else if d then scarfOrder 300 300 x
  else scarfOrder 200 200 x

/-- Unfolding definition of `caicOrder2`. -/
theorem caicOrder2_def (d : Bool) (x : ℝ) :
    caicOrder2 d x =
      if x < 0 ∨ 500 < x then 0
      else if d then scarfOrder 300 300 x
      else scarfOrder 200 200 x := rfl

/-- High-demand specialization of `caicOrder2`. -/
@[simp, grind =]
theorem caicOrder2_true (x : ℝ) :
    caicOrder2 true x = if x < 0 ∨ 500 < x then 0 else scarfOrder 300 300 x := rfl

/-- Low-demand specialization of `caicOrder2`. -/
@[simp, grind =]
theorem caicOrder2_false (x : ℝ) :
    caicOrder2 false x = if x < 0 ∨ 500 < x then 0 else scarfOrder 200 200 x := rfl

/-- Outside `[0, 500]`, `caicOrder2` returns `0`. -/
@[simp]
theorem caicOrder2_of_out_of_bounds {d : Bool} {x : ℝ} (hx : x < 0 ∨ 500 < x) :
    caicOrder2 d x = 0 := by
  rw [caicOrder2_def]; split_ifs; rfl

/-- Closed-interval four-branch characterization of `caicOrder2` on `[0, 500]`. -/
theorem caicOrder2_closed_branches (x : ℝ) :
    (300 ≤ x → x ≤ 500 → caicOrder2 true x = 0) ∧
    (0 ≤ x → x ≤ 300 → caicOrder2 true x = 300 - x) ∧
    (200 ≤ x → x ≤ 500 → caicOrder2 false x = 0) ∧
    (0 ≤ x → x ≤ 200 → caicOrder2 false x = 200 - x) := by
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · rw [caicOrder2_true, scarfOrder_def]; split_ifs <;> rfl
  · rw [caicOrder2_true, scarfOrder_def]
    split_ifs with hout h300
    · rcases hout with hlt | hgt <;> linarith
    · linarith
    · rfl
  · rw [caicOrder2_false, scarfOrder_def]; split_ifs <;> rfl
  · rw [caicOrder2_false, scarfOrder_def]
    split_ifs with hout h200
    · rcases hout with hlt | hgt <;> linarith
    · linarith
    · rfl

/-- Stage-2 feedback policy for `caicHMDP` induced by Scarf's `(S, s)` rule `caicOrder2`. -/
noncomputable def caicStagePolicy2 : caicHMDP.StagePolicy :=
  fun s ↦ ⟨0, fun _ ↦ caicOrder2 (s.1 0) (s.2 0)⟩

/-- Unfolding definition of `caicStagePolicy2`. -/
theorem caicStagePolicy2_def (s : HybridState 1 1) :
    caicStagePolicy2 s = ⟨0, fun _ ↦ caicOrder2 (s.1 0) (s.2 0)⟩ := rfl

/-- Action index selected by `caicStagePolicy2` is `0`. -/
@[simp, grind =]
theorem caicStagePolicy2_fst (s : HybridState 1 1) : (caicStagePolicy2 s).1 = 0 := rfl

/-- Continuous order parameter selected by `caicStagePolicy2` equals `caicOrder2`. -/
@[simp, grind =]
theorem caicStagePolicy2_snd (s : HybridState 1 1) (j : Fin (caicHMDP.paramDim 0)) :
    (caicStagePolicy2 s).2 j = caicOrder2 (s.1 0) (s.2 0) := rfl

private theorem caicStage2Obj_le_caicVal2Real (d : Bool) {x a : ℝ}
    (ha : 0 ≤ a) (hx'0 : 0 ≤ caicNextStock d x a) (hx'500 : caicNextStock d x a ≤ 500) :
    caicItemOperatingReward d x a +
        caicDemandProb d * caicVal1Real true (caicNextStock d x a) +
        (1 - caicDemandProb d) * caicVal1Real false (caicNextStock d x a) ≤
      caicVal2Real d x := by
  cases d
  · simp only [caicNextStock_false, caicDemandProb_false, caicVal1Real_true, caicVal1Real_false,
      caicVal2Real_false, caicItemOperatingReward_false, min_def] at hx'0 hx'500 ⊢
    split_ifs <;> linarith
  · simp only [caicNextStock_true, caicDemandProb_true, caicVal1Real_true, caicVal1Real_false,
      caicVal2Real_true, caicItemOperatingReward_true, min_def] at hx'0 hx'500 ⊢
    split_ifs <;> linarith

private theorem caicHMDP_bellmanQ_one_le_caicVal2 (k : Fin 1) (s : HybridState 1 1)
    (y : Fin (caicHMDP.paramDim k) → ℝ) :
    caicHMDP.bellmanQ (caicHMDP.valueIter 1) k s y ≤ caicVal2 (s.1 0) (s.2 0) := by
  rw [caicHMDP_bellmanQ_eq (v := caicVal1Real) (fun b x' hx'0 hx'500 ↦ by
    rw [caicHMDP_valueIter_one_eq, caicVal1_eq_coe_of_mem_Icc hx'0 hx'500])]
  split_ifs with hfeas
  · rcases hfeas with ⟨ha, hx0, hx500, hx'0, hx'500⟩
    rw [caicVal2_eq_coe_of_mem_Icc hx0 hx500, EReal.coe_le_coe_iff]
    exact caicStage2Obj_le_caicVal2Real (s.1 0) ha hx'0 hx'500
  · exact bot_le

private theorem caicHMDP_bellmanQ_one_stagePolicy2 (s : HybridState 1 1) :
    caicHMDP.bellmanQ (caicHMDP.valueIter 1) 0 s (fun _ ↦ caicOrder2 (s.1 0) (s.2 0)) =
      caicVal2 (s.1 0) (s.2 0) := by
  rw [caicHMDP_bellmanQ_eq (v := caicVal1Real) (fun b x' hx'0 hx'500 ↦ by
    rw [caicHMDP_valueIter_one_eq, caicVal1_eq_coe_of_mem_Icc hx'0 hx'500])]
  by_cases hout : s.2 0 < 0 ∨ 500 < s.2 0
  · rw [caicVal2_of_out_of_bounds hout]
    split_ifs with hfeas
    · rcases hfeas with ⟨_, hx0, hx500, _, _⟩
      rcases hout with hlt | hgt <;> linarith
    · rfl
  · have hx0 : 0 ≤ s.2 0 := by push Not at hout; exact hout.1
    have hx500 : s.2 0 ≤ 500 := by push Not at hout; exact hout.2
    rw [caicVal2_eq_coe_of_mem_Icc hx0 hx500]
    have hfeas : 0 ≤ caicOrder2 (s.1 0) (s.2 0) ∧ 0 ≤ s.2 0 ∧ s.2 0 ≤ 500 ∧
        0 ≤ caicNextStock (s.1 0) (s.2 0) (caicOrder2 (s.1 0) (s.2 0)) ∧
        caicNextStock (s.1 0) (s.2 0) (caicOrder2 (s.1 0) (s.2 0)) ≤ 500 := by
      cases s.1 0
      · simp only [caicOrder2_false, hout, ↓reduceIte, scarfOrder_def, caicNextStock_false]
        split_ifs <;> refine ⟨by linarith, hx0, hx500, by linarith, by linarith⟩
      · simp only [caicOrder2_true, hout, ↓reduceIte, scarfOrder_def, caicNextStock_true]
        split_ifs <;> refine ⟨by linarith, hx0, hx500, by linarith, by linarith⟩
    simp only [hfeas, and_self, ↓reduceIte]
    congr 1
    cases s.1 0
    · simp only [caicOrder2_false, hout, ↓reduceIte, scarfOrder_def, caicNextStock_false,
        caicDemandProb_false, caicVal1Real_true, caicVal1Real_false, caicVal2Real_false,
        caicItemOperatingReward_false, min_def]
      split_ifs <;> linarith
    · simp only [caicOrder2_true, hout, ↓reduceIte, scarfOrder_def, caicNextStock_true,
        caicDemandProb_true, caicVal1Real_true, caicVal1Real_false, caicVal2Real_true,
        caicItemOperatingReward_true, min_def]
      split_ifs <;> linarith

/-- Exact horizon-2 value function of `caicHMDP`: two steps of Bellman value iteration from `0`
equal the closed-form piecewise-linear function `caicVal2`. -/
theorem caicHMDP_valueIter_two_eq (s : HybridState 1 1) :
    caicHMDP.valueIter 2 s = caicVal2 (s.1 0) (s.2 0) := by
  rw [valueIter_succ caicHMDP 1]
  refine le_antisymm ?_ ?_
  · rw [bellmanBackup_le_iff]
    exact fun k y ↦ caicHMDP_bellmanQ_one_le_caicVal2 k s y
  · rw [← caicHMDP_bellmanQ_one_stagePolicy2 s]
    exact le_bellmanBackup caicHMDP (caicHMDP.valueIter 1) 0 s _

/-- Scarf's `(S, s)` stage-2 policy `caicStagePolicy2` is stagewise greedy with respect to
`caicHMDP.valueIter 1`. -/
theorem caicStagePolicy2_isStageGreedy :
    caicHMDP.IsStageGreedy (caicHMDP.valueIter 1) caicStagePolicy2 := by
  rw [isStageGreedy_iff]
  intro s
  have hstep : caicHMDP.bellmanBackup (caicHMDP.valueIter 1) s = caicHMDP.valueIter 2 s := by
    rw [valueIter_succ caicHMDP 1]
  rw [policyStepEval_def, hstep, caicHMDP_valueIter_two_eq]
  exact caicHMDP_bellmanQ_one_stagePolicy2 s

/-- Two-stage nonstationary Scarf `(S, s)` policy sequence `![caicStagePolicy2, caicStagePolicy1]`
applying `caicStagePolicy2` with `2` stages remaining and `caicStagePolicy1` with `1` stage
remaining. -/
noncomputable def caicOptimalSeq2 : Fin 2 → caicHMDP.StagePolicy :=
  ![caicStagePolicy2, caicStagePolicy1]

/-- Unfolding definition of `caicOptimalSeq2`. -/
theorem caicOptimalSeq2_def :
    caicOptimalSeq2 = ![caicStagePolicy2, caicStagePolicy1] := rfl

/-- Initial stage policy in `caicOptimalSeq2` is `caicStagePolicy2`. -/
@[simp, grind =]
theorem caicOptimalSeq2_zero : caicOptimalSeq2 0 = caicStagePolicy2 := rfl

/-- Terminal stage policy in `caicOptimalSeq2` is `caicStagePolicy1`. -/
@[simp, grind =]
theorem caicOptimalSeq2_one : caicOptimalSeq2 1 = caicStagePolicy1 := rfl

private theorem caicOptimalSeq2_stageGreedy (j : Fin 2) :
    caicHMDP.IsStageGreedy (caicHMDP.valueIter (2 - 1 - j.1)) (caicOptimalSeq2 j) := by
  fin_cases j
  · exact caicStagePolicy2_isStageGreedy
  · exact caicStagePolicy1_isStageGreedy

/-- Exact horizon-2 return and Bellman optimality of `caicOptimalSeq2`: its expected two-stage
return equals `caicVal2 (s.1 0) (s.2 0)` and dominates every competing two-stage policy tuple. -/
theorem caicOptimalSeq2_policyReturn_eq :
    (∀ s : HybridState 1 1, caicHMDP.policyReturn 2 caicOptimalSeq2 s = caicVal2 (s.1 0) (s.2 0)) ∧
    (∀ (polSeq' : Fin 2 → caicHMDP.StagePolicy) (s : HybridState 1 1),
      caicHMDP.policyReturn 2 polSeq' s ≤ caicHMDP.policyReturn 2 caicOptimalSeq2 s) := by
  refine ⟨fun s ↦ ?_, fun polSeq' s ↦ ?_⟩
  · rw [policyReturn_eq_valueIter_of_isStageGreedy caicHMDP 2 caicOptimalSeq2
      caicOptimalSeq2_stageGreedy s, caicHMDP_valueIter_two_eq]
  · exact policyReturn_le_of_isStageGreedy caicHMDP_isStochasticHMDP 2
      caicOptimalSeq2 polSeq' caicOptimalSeq2_stageGreedy s

/-! ### Multi-Item `K`-Inventory CAIC and DAIC Action-Space Scaling -/

/-- Extended-real `K`-item inventory reward enforcing total warehouse capacity `∑ i, x i ≤ C` and
`∑ i, x' i ≤ C` together with itemwise nonnegativity `0 ≤ a i`, `0 ≤ x i`, and `0 ≤ x' i`. -/
noncomputable def multiCAICReward (K : ℕ) (C : ℝ) (d : Bool) (x x' a : Fin K → ℝ) : EReal :=
  if (∑ i : Fin K, x i ≤ C) ∧ (∑ i : Fin K, x' i ≤ C) ∧
      ∀ i : Fin K, 0 ≤ a i ∧ 0 ≤ x i ∧ 0 ≤ x' i then
    ((∑ i : Fin K, caicItemOperatingReward d (x i) (a i) : ℝ) : EReal)
  else
    ⊥

/-- Unfolding definition of `multiCAICReward`. -/
theorem multiCAICReward_def (K : ℕ) (C : ℝ) (d : Bool) (x x' a : Fin K → ℝ) :
    multiCAICReward K C d x x' a =
      if (∑ i : Fin K, x i ≤ C) ∧ (∑ i : Fin K, x' i ≤ C) ∧
          ∀ i : Fin K, 0 ≤ a i ∧ 0 ≤ x i ∧ 0 ≤ x' i then
        ((∑ i : Fin K, caicItemOperatingReward d (x i) (a i) : ℝ) : EReal)
      else ⊥ := rfl

/-- Evaluation of `multiCAICReward` on feasible multi-item state-action-transition tuples. -/
@[simp]
theorem multiCAICReward_of_feasible {K : ℕ} {C : ℝ} {d : Bool} {x x' a : Fin K → ℝ}
    (h : (∑ i : Fin K, x i ≤ C) ∧ (∑ i : Fin K, x' i ≤ C) ∧
      ∀ i : Fin K, 0 ≤ a i ∧ 0 ≤ x i ∧ 0 ≤ x' i) :
    multiCAICReward K C d x x' a =
      ((∑ i : Fin K, caicItemOperatingReward d (x i) (a i) : ℝ) : EReal) := by
  rw [multiCAICReward_def]; split_ifs; rfl

/-- Evaluation of `multiCAICReward` on infeasible multi-item state-action-transition tuples. -/
@[simp]
theorem multiCAICReward_of_infeasible {K : ℕ} {C : ℝ} {d : Bool} {x x' a : Fin K → ℝ}
    (h : ¬ ((∑ i : Fin K, x i ≤ C) ∧ (∑ i : Fin K, x' i ≤ C) ∧
      ∀ i : Fin K, 0 ≤ a i ∧ 0 ≤ x i ∧ 0 ≤ x' i)) :
    multiCAICReward K C d x x' a = ⊥ := by
  rw [multiCAICReward_def]; split_ifs; rfl

/-- Multi-item `K`-inventory continuous-action factored HMDP with shared customer demand regime,
itemwise order vector `Fin K → ℝ`, and joint warehouse capacity `C`. -/
noncomputable def multiCAICHMDP (K : ℕ) (C : ℝ) : FactoredHMDP 1 K 1 where
  paramDim := fun _ ↦ K
  boolCPF := fun _ s _ ↦ caicDemandProb (s.1 0)
  contTrans := fun s _ u i ↦ caicNextStock (s.1 0) (s.2 i) (u.2 i)
  reward := fun s s' u ↦ multiCAICReward K C (s.1 0) s.2 s'.2 u.2
  discount := 1

/-- Unfolding definition of `multiCAICHMDP`. -/
theorem multiCAICHMDP_def (K : ℕ) (C : ℝ) :
    multiCAICHMDP K C =
      { paramDim := fun _ ↦ K
        boolCPF := fun _ s _ ↦ caicDemandProb (s.1 0)
        contTrans := fun s _ u i ↦ caicNextStock (s.1 0) (s.2 i) (u.2 i)
        reward := fun s s' u ↦ multiCAICReward K C (s.1 0) s.2 s'.2 u.2
        discount := 1 } := rfl

/-- Action parameter dimension of `multiCAICHMDP K C` equals `K`. -/
@[simp, grind =]
theorem multiCAICHMDP_paramDim (K : ℕ) (C : ℝ) (k : Fin 1) :
    (multiCAICHMDP K C).paramDim k = K := rfl

/-- Demand boolean CPF of `multiCAICHMDP K C`. -/
@[simp, grind =]
theorem multiCAICHMDP_boolCPF (K : ℕ) (C : ℝ) (i : Fin 1) (s : HybridState 1 K)
    (u : ActionChoice 1 (multiCAICHMDP K C).paramDim) :
    (multiCAICHMDP K C).boolCPF i s u = caicDemandProb (s.1 0) := rfl

/-- Continuous coordinatewise stock transition of `multiCAICHMDP K C`. -/
@[simp, grind =]
theorem multiCAICHMDP_contTrans (K : ℕ) (C : ℝ) (s : HybridState 1 K) (b' : Fin 1 → Bool)
    (u : ActionChoice 1 (multiCAICHMDP K C).paramDim) (i : Fin K) :
    (multiCAICHMDP K C).contTrans s b' u i = caicNextStock (s.1 0) (s.2 i) (u.2 i) := rfl

/-- Immediate reward projection of `multiCAICHMDP K C`. -/
@[simp, grind =]
theorem multiCAICHMDP_reward (K : ℕ) (C : ℝ) (s s' : HybridState 1 K)
    (u : ActionChoice 1 (multiCAICHMDP K C).paramDim) :
    (multiCAICHMDP K C).reward s s' u = multiCAICReward K C (s.1 0) s.2 s'.2 u.2 := rfl

/-- Stage discount factor of `multiCAICHMDP K C` equals `1`. -/
@[simp, grind =]
theorem multiCAICHMDP_discount (K : ℕ) (C : ℝ) : (multiCAICHMDP K C).discount = 1 := rfl

/-- Specializing `multiCAICHMDP K C` to `K = 1` item and capacity `C = 500` recovers `caicHMDP`. -/
theorem multiCAICHMDP_one_eq_caicHMDP : multiCAICHMDP 1 500 = caicHMDP := by
  rw [multiCAICHMDP_def, caicHMDP_def]
  congr 1
  · ext s b' u j
    fin_cases j
    rfl
  · ext s s' u
    simp only [multiCAICReward_def, caicReward_def, Fin.sum_univ_one, Fin.forall_fin_one]
    have hiff : (s.2 0 ≤ 500 ∧ s'.2 0 ≤ 500 ∧ 0 ≤ u.2 0 ∧ 0 ≤ s.2 0 ∧ 0 ≤ s'.2 0) ↔
        (0 ≤ u.2 0 ∧ 0 ≤ s.2 0 ∧ s.2 0 ≤ 500 ∧ 0 ≤ s'.2 0 ∧ s'.2 0 ≤ 500) := by
      tauto
    split_ifs with h1 h2 h2'
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2') h1
    · rfl

/-- `multiCAICHMDP K C` is a well-formed stochastic factored HMDP for every `K` and `C`. -/
theorem multiCAICHMDP_isStochasticHMDP (K : ℕ) (C : ℝ) :
    (multiCAICHMDP K C).IsStochasticHMDP := by
  rw [isStochasticHMDP_iff]
  refine ⟨by norm_num, by norm_num, fun _ s _ ↦ ?_⟩
  rw [multiCAICHMDP_boolCPF]
  exact caicDemandProb_mem_Icc (s.1 0)

/-- Product discrete action grid `levels ^ K` of `K`-item order vectors in `DAIC`. -/
def productOrderGrid (K : ℕ) (levels : Finset ℝ) : Finset (Fin K → ℝ) :=
  Fintype.piFinset fun _ : Fin K ↦ levels

/-- Unfolding definition of `productOrderGrid`. -/
theorem productOrderGrid_def (K : ℕ) (levels : Finset ℝ) :
    productOrderGrid K levels = Fintype.piFinset (fun _ : Fin K ↦ levels) := rfl

/-- Membership characterization of `productOrderGrid`. -/
@[simp, grind =]
theorem mem_productOrderGrid {K : ℕ} {levels : Finset ℝ} {a : Fin K → ℝ} :
    a ∈ productOrderGrid K levels ↔ ∀ i : Fin K, a i ∈ levels := by
  simp [productOrderGrid_def]

/-- Exponential scaling of multi-item DAIC action grids: `K` items discretized into `levels.card`
per-item order levels require `levels.card ^ K` joint actions. -/
@[simp]
theorem card_productOrderGrid (K : ℕ) (levels : Finset ℝ) :
    (productOrderGrid K levels).card = levels.card ^ K := by
  simp [productOrderGrid_def]

/-- For a `3`-item inventory with `6` discrete per-item order levels, the joint DAIC action grid
contains `6 ^ 3 = 216` actions. -/
theorem card_productOrderGrid_three_six {levels : Finset ℝ} (hcard : levels.card = 6) :
    (productOrderGrid 3 levels).card = 216 := by
  rw [card_productOrderGrid, hcard]
  norm_num

/-- Multi-item DAIC value iteration over any product order grid `productOrderGrid K levels` never
exceeds continuous-action CAIC value iteration on `multiCAICHMDP K C`. -/
theorem daic_valueIter_le_caic (K : ℕ) (C : ℝ) (levels : Finset ℝ)
    (h : ℕ) (s : HybridState 1 K) :
    (multiCAICHMDP K C).discValueIter (fun _ ↦ productOrderGrid K levels) h s ≤
      (multiCAICHMDP K C).valueIter h s :=
  discValueIter_le_valueIter (multiCAICHMDP_isStochasticHMDP K C)
    (fun _ ↦ productOrderGrid K levels) h s

/-- Refining per-item discrete order levels `levels₁ ⊆ levels₂` monotonically improves multi-item
DAIC value iteration at every horizon `h`. -/
theorem daic_valueIter_mono_levels (K : ℕ) (C : ℝ) {levels₁ levels₂ : Finset ℝ}
    (hsub : levels₁ ⊆ levels₂) (h : ℕ) (s : HybridState 1 K) :
    (multiCAICHMDP K C).discValueIter (fun _ ↦ productOrderGrid K levels₁) h s ≤
      (multiCAICHMDP K C).discValueIter (fun _ ↦ productOrderGrid K levels₂) h s := by
  refine discValueIter_mono_slices (multiCAICHMDP_isStochasticHMDP K C) (fun _ a ha ↦ ?_) h s
  let a' : Fin K → ℝ := a
  change a' ∈ productOrderGrid K levels₁ at ha
  change a' ∈ productOrderGrid K levels₂
  rw [mem_productOrderGrid] at ha ⊢
  exact fun i ↦ hsub (ha i)

/-- Strict suboptimality of single-item DAIC on the binary order grid `{0, 200}` at high demand and
initial stock `x = 100` (`h = 1`): ordering `a = 0` is infeasible (`x' = -50 < 0`), ordering
`a = 200` yields value `75`, and continuous-action CAIC achieves `90` via `a* = 50`. -/
theorem daic_strict_gap_single_item :
    caicHMDP.discValueIter (fun _ ↦ {fun _ ↦ (0 : ℝ), fun _ ↦ (200 : ℝ)}) 1
        (fun _ ↦ true, fun _ ↦ (100 : ℝ)) = ((75 : ℝ) : EReal) ∧
    caicHMDP.valueIter 1 (fun _ ↦ true, fun _ ↦ (100 : ℝ)) = ((90 : ℝ) : EReal) ∧
    caicHMDP.discValueIter (fun _ ↦ {fun _ ↦ (0 : ℝ), fun _ ↦ (200 : ℝ)}) 1
        (fun _ ↦ true, fun _ ↦ (100 : ℝ)) <
      caicHMDP.valueIter 1 (fun _ ↦ true, fun _ ↦ (100 : ℝ)) := by
  let S : ∀ k : Fin 1, Finset (Fin (caicHMDP.paramDim k) → ℝ) :=
    fun _ ↦ {fun _ ↦ (0 : ℝ), fun _ ↦ (200 : ℝ)}
  let s₀ : HybridState 1 1 := (fun _ ↦ true, fun _ ↦ (100 : ℝ))
  have hcont : caicHMDP.valueIter 1 s₀ = ((90 : ℝ) : EReal) := by
    rw [caicHMDP_valueIter_one_eq, caicVal1_true_of_le (by norm_num) (by norm_num)]
    norm_num
  have hdisc : caicHMDP.discValueIter S 1 s₀ = ((75 : ℝ) : EReal) := by
    rw [discValueIter_succ caicHMDP S 0]
    refine le_antisymm ?_ ?_
    · rw [discBellmanBackup_le_iff]
      intro k y hy
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      rw [caicHMDP_bellmanQ_eq (v := fun _ _ ↦ 0)
        (fun _ _ _ _ ↦ by rw [discValueIter_zero]; rfl)]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · change (if 0 ≤ (0 : ℝ) ∧ 0 ≤ (100 : ℝ) ∧ (100 : ℝ) ≤ 500 ∧
            0 ≤ caicNextStock true 100 0 ∧ caicNextStock true 100 0 ≤ 500 then
            ((caicItemOperatingReward true 100 0 + caicDemandProb true * 0 +
              (1 - caicDemandProb true) * 0 : ℝ) : EReal)
          else ⊥) ≤ ((75 : ℝ) : EReal)
        rw [caicNextStock_true]
        norm_num
      · change (if 0 ≤ (200 : ℝ) ∧ 0 ≤ (100 : ℝ) ∧ (100 : ℝ) ≤ 500 ∧
            0 ≤ caicNextStock true 100 200 ∧ caicNextStock true 100 200 ≤ 500 then
            ((caicItemOperatingReward true 100 200 + caicDemandProb true * 0 +
              (1 - caicDemandProb true) * 0 : ℝ) : EReal)
          else ⊥) ≤ ((75 : ℝ) : EReal)
        rw [caicNextStock_true, caicItemOperatingReward_true_of_le (by norm_num)]
        norm_num
    · let y200 : Fin (caicHMDP.paramDim 0) → ℝ := fun _ ↦ 200
      have hmem : y200 ∈ S 0 := Finset.mem_insert_of_mem (Finset.mem_singleton_self y200)
      refine (le_discBellmanBackup caicHMDP S (caicHMDP.discValueIter S 0) hmem s₀).trans' ?_
      rw [caicHMDP_bellmanQ_eq (v := fun _ _ ↦ 0)
        (fun _ _ _ _ ↦ by rw [discValueIter_zero]; rfl)]
      change ((75 : ℝ) : EReal) ≤
        if 0 ≤ (200 : ℝ) ∧ 0 ≤ (100 : ℝ) ∧ (100 : ℝ) ≤ 500 ∧
            0 ≤ caicNextStock true 100 200 ∧ caicNextStock true 100 200 ≤ 500 then
          ((caicItemOperatingReward true 100 200 + caicDemandProb true * 0 +
            (1 - caicDemandProb true) * 0 : ℝ) : EReal)
        else ⊥
      rw [caicNextStock_true, caicItemOperatingReward_true_of_le (by norm_num)]
      norm_num
  exact ⟨hdisc, hcont, by rw [hdisc, hcont]; norm_num⟩

end Papers.arxiv_2511_02093
