module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Mobini, Hien Quoc Ngo, Ardavan
   Rahimian, Anvar Tukmanov, David Townend, Michail Matthaiou, Simon L. Cotton, "Hybrid
   centralized-distributed precoding in fronthaul-constrained CF-mMIMO systems",
   arXiv:2510.12406 (v1), https://arxiv.org/abs/2510.12406v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12406.SystemModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power Allocation Optimization via Successive Convex Approximation

This module formalizes the downlink power allocation optimization given fixed user grouping
($\mathcal{P}.1$, $\mathcal{P}.2$, and $\mathcal{P}.3$) and its successive convex approximation
(SCA) reformulations from Section III-B of `arXiv:2510.12406v1` under standard Lean axioms.

## Main declarations

* `P1Feasible`: feasibility predicate for the fixed-grouping power allocation problem
  $\mathcal{P}.1$, combining nonnegativity of power coefficients, per-user spectral efficiency QoS
  constraints, and per-AP maximum transmit power constraints.
* `p2PrintedObjective`, `p2ProductObjective`, `p2LogSumObjective`, `P2PrintedFeasible`,
  `P2RepairedFeasible`: slack-variable reformulations for problem $\mathcal{P}.2$, together with
  logarithmic equivalence theorems (`p2LogSumObjective_eq_log_p2ProductObjective`,
  `sumSpectralEfficiency_eq_log_p2ProductObjective`, `p1Feasible_iff_exists_p2RepairedFeasible`,
  `p1_optimal_iff_p2Product_optimal`, `p1_optimal_iff_p2LogSum_optimal`), single-group baseline
  equivalence (`p2PrintedObjective_eq_p2ProductObjective_add_one_of_Kd_empty`,
  `p2PrintedObjective_eq_p2ProductObjective_add_one_of_Kc_empty`), and a hybrid-regime
  counterexample to the printed sum-of-products objective (`p2Printed_not_equiv_p1_counterexample`).
* `uCoeff`, `centralizedConstraintEq11`, `four_mul_eq_add_sq_sub_sub_sq`,
  `centralizedConstraintEq12`, `sq_sub_firstOrderApprox`, `sq_ge_firstOrderApprox`,
  `sq_eq_firstOrderApprox_self`, `vDiff`, `zDiff`, `scaCentralizedConstraint`: algebraic
  reformulation and first-order SCA convexification of the centralized SINR constraint
  $\mathrm{SINR}_k^{\mathrm{c}} \ge t_k^{\mathrm{c}}$, with equivalence and inner-approximation
  soundness theorems (`sinrCentralized_ge_iff_eq11`, `centralizedConstraintEq11_iff_eq12`,
  `scaCentralizedConstraint_implies_eq12`, `scaCentralizedConstraint_implies_sinrCentralized_ge`,
  `scaCentralizedConstraint_self_iff`).
* `sq_div_sub_linearApprox`, `sq_div_ge_linearApprox`, `sq_div_eq_linearApprox_self`, `qIterate`,
  `scaDistributedConstraint`: quadratic-over-linear first-order convexity lower bound for $x^2/y$
  ($y > 0$) and SCA convexification of the distributed SINR constraint
  $\mathrm{SINR}_k^{\mathrm{d}} \ge t_k^{\mathrm{d}}$, with soundness and tightness theorems
  (`distributed_quotient_ge_qIterate_bound`, `sum_sqrt_sub_mul_sq_eq_sinrDistributedNum`,
  `scaDistributedConstraint_implies_sinrDistributed_ge`, `scaDistributedConstraint_self_iff`).
* `P3PrintedFeasible`, `P3RepairedFeasible`, `td_pos_of_p2RepairedFeasible`,
  `td_pos_of_p3RepairedFeasible`, `p3RepairedFeasible_implies_p2RepairedFeasible`,
  `p3RepairedFeasible_implies_p1Feasible`, `p2RepairedFeasible_implies_p3RepairedFeasible_self`,
  `sca_iteration_monotonicity`, `intendedDomain_hybrid_system_nonvacuous`: approximate convex
  subproblem $\mathcal{P}.3$, inner-approximation soundness, monotonic objective improvement across
  SCA iterations, and joint non-vacuity on an explicit multi-AP hybrid CF-mMIMO system.

## Source correspondence

* `Final_Submission.tex`, Section III-B, lines 465–480, Equations (9a)–(9b): power allocation
  problem $\mathcal{P}.1$ for fixed user groups
  $\mathcal{K}_{\mathrm{c}}, \mathcal{K}_{\mathrm{d}}$.
* `Final_Submission.tex`, Section III-B, lines 482–504, Equations (10a)–(10e):
  slack-variable reformulation $\mathcal{P}.2$.
* `Final_Submission.tex`, Section III-B, lines 507–529, Equations (11)–(13): polarization and
  first-order SCA convexification of the centralized
  SINR constraint.
* `Final_Submission.tex`, Section III-B, lines 530–557, Equations (14)–(16): first-order
  linearization of $x^2/y$ and SCA convexification of the distributed SINR constraint.
* `Final_Submission.tex`, Section III-B, lines 559–576, Equations (17a)–(17b): approximate
  convex problem $\mathcal{P}.3$ solved at each SCA iteration.

## Formalization Notes

* In Equation (10a) (line 489) and Equation (17a) (line 562) of `arXiv:2510.12406v1`, the slack
  objective is printed as a sum of products
  $\prod_{k \in \mathcal{K}_{\mathrm{c}}}(1 + t_k^{\mathrm{c}}) +
  \prod_{k \in \mathcal{K}_{\mathrm{d}}}(1 + t_k^{\mathrm{d}})$ rather than a product of products
  $\prod_{k \in \mathcal{K}_{\mathrm{c}}}(1 + t_k^{\mathrm{c}})
  \prod_{k \in \mathcal{K}_{\mathrm{d}}}(1 + t_k^{\mathrm{d}})$ (or equivalently the weighted
  logarithmic sum $(1 - \tau_{\mathrm{u}}/\tau)(\sum_{k \in \mathcal{K}_{\mathrm{c}}}
  \log_2(1 + t_k^{\mathrm{c}}) + \sum_{k \in \mathcal{K}_{\mathrm{d}}}
  \log_2(1 + t_k^{\mathrm{d}}))$). When one of the groups is empty (the pure centralized or pure
  distributed baseline), the printed sum-of-products objective equals the product objective plus $1$
  (`p2PrintedObjective_eq_p2ProductObjective_add_one_of_Kd_empty`,
  `p2PrintedObjective_eq_p2ProductObjective_add_one_of_Kc_empty`), so the two objectives have
  identical maximizers. In the hybrid regime ($\mathcal{K}_{\mathrm{c}} \neq \emptyset$ and
  $\mathcal{K}_{\mathrm{d}} \neq \emptyset$), however, maximizing the sum of the two products is not
  equivalent to maximizing the sum of logarithms: `p2Printed_not_equiv_p1_counterexample` exhibits a
  concrete hybrid CF-mMIMO system and two feasible power allocations where the first allocation
  achieves a strictly larger printed objective while the second allocation achieves a strictly
  larger sum spectral efficiency. In addition, Equation (10d) (line 497) omits the pre-log factor
  $(1 - \tau_{\mathrm{u}}/\tau)$ from the definition of $\mathrm{SE}_k^{\mathrm{s}}$ in Section
  II-B (line 372) used in the QoS constraints Equation (8c) (line 436). Both the printed and
  repaired formulations are formalized below.
-/

public section

namespace Papers.arxiv_2510_12406

open Finset

/-! ### Power Allocation Problem P.1 and Slack-Variable Reformulation P.2 -/

/-- Feasibility of a power allocation $(\eta^{\mathrm{c}}, \eta^{\mathrm{d}})$ for the fixed-group
power allocation problem given user groups $\mathcal{K}_{\mathrm{c}}, \mathcal{K}_{\mathrm{d}}$,
minimum spectral efficiency requirements $\mathcal{S}_k^{\mathrm{c}}, \mathcal{S}_k^{\mathrm{d}}$,
and per-AP maximum normalized transmit power budget $\rho$. -/
def P1Feasible {M K : ℕ} (τu τ : ℝ) (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc Sc Sd : Fin K → ℝ) : Prop :=
  (∀ k ∈ Kc, 0 ≤ ηc k) ∧ (∀ m : Fin M, ∀ k ∈ Kd, 0 ≤ ηd m k) ∧
    (∀ k ∈ Kc, Sc k ≤ seCentralized τu τ Kc Kd β γ μ ηd ηc k) ∧
    (∀ k ∈ Kd, Sd k ≤ seDistributed τu τ L Kc Kd β γ μ ηd ηc k) ∧
    (∀ m : Fin M, (∑ k ∈ Kc, ηc k * μ m k) + (∑ k ∈ Kd, ηd m k) ≤ ρ)

theorem p1Feasible_def {M K : ℕ} (τu τ : ℝ) (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc Sc Sd : Fin K → ℝ) :
    P1Feasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd ↔
      (∀ k ∈ Kc, 0 ≤ ηc k) ∧ (∀ m : Fin M, ∀ k ∈ Kd, 0 ≤ ηd m k) ∧
        (∀ k ∈ Kc, Sc k ≤ seCentralized τu τ Kc Kd β γ μ ηd ηc k) ∧
        (∀ k ∈ Kd, Sd k ≤ seDistributed τu τ L Kc Kd β γ μ ηd ηc k) ∧
        (∀ m : Fin M, (∑ k ∈ Kc, ηc k * μ m k) + (∑ k ∈ Kd, ηd m k) ≤ ρ) := by rfl

/-- Printed sum-of-products slack objective
$\prod_{k \in \mathcal{K}_{\mathrm{c}}}(1 + t_k^{\mathrm{c}}) +
\prod_{k \in \mathcal{K}_{\mathrm{d}}}(1 + t_k^{\mathrm{d}})$. -/
def p2PrintedObjective {K : ℕ} (Kc Kd : Finset (Fin K)) (tc td : Fin K → ℝ) : ℝ :=
  (∏ k ∈ Kc, (1 + tc k)) + (∏ k ∈ Kd, (1 + td k))

theorem p2PrintedObjective_def {K : ℕ} (Kc Kd : Finset (Fin K)) (tc td : Fin K → ℝ) :
    p2PrintedObjective Kc Kd tc td = (∏ k ∈ Kc, (1 + tc k)) + (∏ k ∈ Kd, (1 + td k)) := by rfl

/-- Repaired product-of-products slack objective
$\left(\prod_{k \in \mathcal{K}_{\mathrm{c}}}(1 + t_k^{\mathrm{c}})\right)
\left(\prod_{k \in \mathcal{K}_{\mathrm{d}}}(1 + t_k^{\mathrm{d}})\right)$ whose base-$2$ logarithm
recovers the unweighted sum of logarithmic spectral efficiencies across both user groups. -/
def p2ProductObjective {K : ℕ} (Kc Kd : Finset (Fin K)) (tc td : Fin K → ℝ) : ℝ :=
  (∏ k ∈ Kc, (1 + tc k)) * (∏ k ∈ Kd, (1 + td k))

theorem p2ProductObjective_def {K : ℕ} (Kc Kd : Finset (Fin K)) (tc td : Fin K → ℝ) :
    p2ProductObjective Kc Kd tc td = (∏ k ∈ Kc, (1 + tc k)) * (∏ k ∈ Kd, (1 + td k)) := by rfl

/-- Repaired logarithmic-sum slack objective
$(1 - \tau_{\mathrm{u}}/\tau)\left(\sum_{k \in \mathcal{K}_{\mathrm{c}}}
\log_2(1 + t_k^{\mathrm{c}}) + \sum_{k \in \mathcal{K}_{\mathrm{d}}}
\log_2(1 + t_k^{\mathrm{d}})\right)$ matching the sum spectral efficiency objective when the SINR
slack constraints hold with equality. -/
noncomputable def p2LogSumObjective {K : ℕ} (τu τ : ℝ) (Kc Kd : Finset (Fin K))
    (tc td : Fin K → ℝ) : ℝ :=
  (1 - τu / τ) * ((∑ k ∈ Kc, Real.logb 2 (1 + tc k)) + (∑ k ∈ Kd, Real.logb 2 (1 + td k)))

theorem p2LogSumObjective_def {K : ℕ} (τu τ : ℝ) (Kc Kd : Finset (Fin K)) (tc td : Fin K → ℝ) :
    p2LogSumObjective τu τ Kc Kd tc td =
      (1 - τu / τ) *
        ((∑ k ∈ Kc, Real.logb 2 (1 + tc k)) + (∑ k ∈ Kd, Real.logb 2 (1 + td k))) := by rfl

/-- Expressing `p2LogSumObjective` as the sum of `spectralEfficiency` evaluated at the slack
variables $t_k^{\mathrm{c}}$ and $t_k^{\mathrm{d}}$. -/
theorem p2LogSumObjective_eq_sum_spectralEfficiency {K : ℕ} (τu τ : ℝ) (Kc Kd : Finset (Fin K))
    (tc td : Fin K → ℝ) :
    p2LogSumObjective τu τ Kc Kd tc td =
      (∑ k ∈ Kc, spectralEfficiency τu τ (tc k)) +
        (∑ k ∈ Kd, spectralEfficiency τu τ (td k)) := by
  rw [p2LogSumObjective_def, mul_add, mul_sum, mul_sum]
  simp_rw [spectralEfficiency_def]

theorem p2ProductObjective_pos {K : ℕ} {Kc Kd : Finset (Fin K)} {tc td : Fin K → ℝ}
    (htc : ∀ k ∈ Kc, -1 < tc k) (htd : ∀ k ∈ Kd, -1 < td k) :
    0 < p2ProductObjective Kc Kd tc td := by
  rw [p2ProductObjective_def]
  exact mul_pos (prod_pos fun k hk ↦ by linarith [htc k hk])
    (prod_pos fun k hk ↦ by linarith [htd k hk])

private theorem one_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    nlinarith

theorem p2ProductObjective_ge_one {K : ℕ} {Kc Kd : Finset (Fin K)} {tc td : Fin K → ℝ}
    (htc : ∀ k ∈ Kc, 0 ≤ tc k) (htd : ∀ k ∈ Kd, 0 ≤ td k) :
    1 ≤ p2ProductObjective Kc Kd tc td := by
  rw [p2ProductObjective_def]
  have h1 : 1 ≤ ∏ k ∈ Kc, (1 + tc k) :=
    one_le_prod_of_one_le Kc _ fun k hk ↦ by linarith [htc k hk]
  have h2 : 1 ≤ ∏ k ∈ Kd, (1 + td k) :=
    one_le_prod_of_one_le Kd _ fun k hk ↦ by linarith [htd k hk]
  nlinarith

theorem p2PrintedObjective_ge_two {K : ℕ} {Kc Kd : Finset (Fin K)} {tc td : Fin K → ℝ}
    (htc : ∀ k ∈ Kc, 0 ≤ tc k) (htd : ∀ k ∈ Kd, 0 ≤ td k) :
    2 ≤ p2PrintedObjective Kc Kd tc td := by
  rw [p2PrintedObjective_def]
  have h1 : 1 ≤ ∏ k ∈ Kc, (1 + tc k) :=
    one_le_prod_of_one_le Kc _ fun k hk ↦ by linarith [htc k hk]
  have h2 : 1 ≤ ∏ k ∈ Kd, (1 + td k) :=
    one_le_prod_of_one_le Kd _ fun k hk ↦ by linarith [htd k hk]
  linarith

/-- In the pure centralized baseline ($\mathcal{K}_{\mathrm{d}} = \emptyset$), the printed
sum-of-products objective equals the product-of-products objective plus $1$. -/
@[simp, grind =]
theorem p2PrintedObjective_eq_p2ProductObjective_add_one_of_Kd_empty {K : ℕ}
    (Kc : Finset (Fin K)) (tc td : Fin K → ℝ) :
    p2PrintedObjective Kc ∅ tc td = p2ProductObjective Kc ∅ tc td + 1 := by
  simp [p2PrintedObjective, p2ProductObjective]

/-- In the pure distributed baseline ($\mathcal{K}_{\mathrm{c}} = \emptyset$), the printed
sum-of-products objective equals the product-of-products objective plus $1$. -/
@[simp, grind =]
theorem p2PrintedObjective_eq_p2ProductObjective_add_one_of_Kc_empty {K : ℕ}
    (Kd : Finset (Fin K)) (tc td : Fin K → ℝ) :
    p2PrintedObjective ∅ Kd tc td = p2ProductObjective ∅ Kd tc td + 1 := by
  simp [p2PrintedObjective, p2ProductObjective, add_comm]

private theorem logb_prod_eq_sum {ι : Type*} (b : ℝ) (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ≠ 0) : Real.logb b (∏ i ∈ s, f i) = ∑ i ∈ s, Real.logb b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha, Real.logb_mul ha0 (prod_ne_zero_iff.mpr hs0), ih hs0]

/-- The logarithmic-sum slack objective equals $(1 - \tau_{\mathrm{u}}/\tau)$ times the base-$2$
logarithm of the product-of-products slack objective whenever $1 + t_k^{\mathrm{c}} > 0$ and
$1 + t_k^{\mathrm{d}} > 0$. -/
theorem p2LogSumObjective_eq_log_p2ProductObjective {K : ℕ} (τu τ : ℝ) (Kc Kd : Finset (Fin K))
    {tc td : Fin K → ℝ} (htc : ∀ k ∈ Kc, -1 < tc k) (htd : ∀ k ∈ Kd, -1 < td k) :
    p2LogSumObjective τu τ Kc Kd tc td =
      (1 - τu / τ) * Real.logb 2 (p2ProductObjective Kc Kd tc td) := by
  rw [p2LogSumObjective_def, p2ProductObjective_def]
  have hKc0 : ∀ k ∈ Kc, 1 + tc k ≠ 0 := fun k hk ↦ ne_of_gt (by linarith [htc k hk])
  have hKd0 : ∀ k ∈ Kd, 1 + td k ≠ 0 := fun k hk ↦ ne_of_gt (by linarith [htd k hk])
  rw [Real.logb_mul (prod_ne_zero_iff.mpr hKc0) (prod_ne_zero_iff.mpr hKd0),
    logb_prod_eq_sum 2 Kc _ hKc0, logb_prod_eq_sum 2 Kd _ hKd0]

/-- When the slack variables $t_k^{\mathrm{c}}$ and $t_k^{\mathrm{d}}$ are tight at the true
centralized and distributed SINRs, the total sum spectral efficiency equals
$(1 - \tau_{\mathrm{u}}/\tau)\log_2(\text{`p2ProductObjective`})$. -/
theorem sumSpectralEfficiency_eq_log_p2ProductObjective {M K : ℕ} (τu τ : ℝ) (L : ℕ)
    (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc tc td : Fin K → ℝ}
    (hηc : ∀ k ∈ Kc, 0 ≤ ηc k) (hηd : ∀ m : Fin M, ∀ k ∈ Kd, 0 ≤ ηd m k)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hβ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ β m k) (hγβ : ∀ m : Fin M, ∀ k : Fin K, γ m k ≤ β m k)
    (htc : ∀ k ∈ Kc, tc k = sinrCentralized Kc Kd β γ μ ηd ηc k)
    (htd : ∀ k ∈ Kd, td k = sinrDistributed L Kc Kd β γ μ ηd ηc k) :
    sumSpectralEfficiency τu τ L Kc Kd β γ μ ηd ηc =
      (1 - τu / τ) * Real.logb 2 (p2ProductObjective Kc Kd tc td) := by
  have htcPos : ∀ k ∈ Kc, -1 < tc k := fun k hk ↦ by
    have h0 := sinrCentralized_nonneg Kc Kd (hηc k hk) hηc hηd hμ (fun m ↦ hβ m k) (fun m ↦ hγβ m k)
    linarith [htc k hk]
  have htdPos : ∀ k ∈ Kd, -1 < td k := fun k hk ↦ by
    have h0 := sinrDistributed_nonneg Kc Kd hLKd hηc hηd hμ (fun m ↦ hβ m k) (fun m ↦ hγβ m k)
    linarith [htd k hk]
  rw [← p2LogSumObjective_eq_log_p2ProductObjective τu τ Kc Kd htcPos htdPos,
    p2LogSumObjective_eq_sum_spectralEfficiency, sumSpectralEfficiency_def]
  congr 1 <;> refine sum_congr rfl fun k hk ↦ ?_
  · rw [seCentralized_def, htc k hk]
  · rw [seDistributed_def, htd k hk]

/-- Printed feasibility predicate for the slack-variable reformulation, where the per-user QoS
constraints are written as $\log_2(1 + t_k^{\mathrm{c}}) \ge \mathcal{S}_k^{\mathrm{c}}$ and
$\log_2(1 + t_k^{\mathrm{d}}) \ge \mathcal{S}_k^{\mathrm{d}}$. -/
def P2PrintedFeasible {M K : ℕ} (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc Sc Sd tc td : Fin K → ℝ) : Prop :=
  (∀ k ∈ Kc, 0 ≤ ηc k) ∧ (∀ m : Fin M, ∀ k ∈ Kd, 0 ≤ ηd m k) ∧
    (∀ k ∈ Kc, 0 ≤ tc k) ∧ (∀ k ∈ Kd, 0 ≤ td k) ∧
    (∀ k ∈ Kc, tc k ≤ sinrCentralized Kc Kd β γ μ ηd ηc k) ∧
    (∀ k ∈ Kd, td k ≤ sinrDistributed L Kc Kd β γ μ ηd ηc k) ∧
    (∀ k ∈ Kc, Sc k ≤ Real.logb 2 (1 + tc k)) ∧ (∀ k ∈ Kd, Sd k ≤ Real.logb 2 (1 + td k)) ∧
    (∀ m : Fin M, (∑ k ∈ Kc, ηc k * μ m k) + (∑ k ∈ Kd, ηd m k) ≤ ρ)

theorem p2PrintedFeasible_def {M K : ℕ} (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc Sc Sd tc td : Fin K → ℝ) :
    P2PrintedFeasible L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td ↔
      (∀ k ∈ Kc, 0 ≤ ηc k) ∧ (∀ m : Fin M, ∀ k ∈ Kd, 0 ≤ ηd m k) ∧
        (∀ k ∈ Kc, 0 ≤ tc k) ∧ (∀ k ∈ Kd, 0 ≤ td k) ∧
        (∀ k ∈ Kc, tc k ≤ sinrCentralized Kc Kd β γ μ ηd ηc k) ∧
        (∀ k ∈ Kd, td k ≤ sinrDistributed L Kc Kd β γ μ ηd ηc k) ∧
        (∀ k ∈ Kc, Sc k ≤ Real.logb 2 (1 + tc k)) ∧ (∀ k ∈ Kd, Sd k ≤ Real.logb 2 (1 + td k)) ∧
        (∀ m : Fin M, (∑ k ∈ Kc, ηc k * μ m k) + (∑ k ∈ Kd, ηd m k) ≤ ρ) := by rfl

/-- Repaired feasibility predicate for the slack-variable reformulation, where the per-user QoS
constraints include the coherence-block pre-log factor
$(1 - \tau_{\mathrm{u}}/\tau)\log_2(1 + t_k^{\mathrm{s}}) \ge \mathcal{S}_k^{\mathrm{s}}$. -/
def P2RepairedFeasible {M K : ℕ} (τu τ : ℝ) (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc Sc Sd tc td : Fin K → ℝ) : Prop :=
  (∀ k ∈ Kc, 0 ≤ ηc k) ∧ (∀ m : Fin M, ∀ k ∈ Kd, 0 ≤ ηd m k) ∧
    (∀ k ∈ Kc, 0 ≤ tc k) ∧ (∀ k ∈ Kd, 0 ≤ td k) ∧
    (∀ k ∈ Kc, tc k ≤ sinrCentralized Kc Kd β γ μ ηd ηc k) ∧
    (∀ k ∈ Kd, td k ≤ sinrDistributed L Kc Kd β γ μ ηd ηc k) ∧
    (∀ k ∈ Kc, Sc k ≤ spectralEfficiency τu τ (tc k)) ∧
    (∀ k ∈ Kd, Sd k ≤ spectralEfficiency τu τ (td k)) ∧
    (∀ m : Fin M, (∑ k ∈ Kc, ηc k * μ m k) + (∑ k ∈ Kd, ηd m k) ≤ ρ)

theorem p2RepairedFeasible_def {M K : ℕ} (τu τ : ℝ) (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc Sc Sd tc td : Fin K → ℝ) :
    P2RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td ↔
      (∀ k ∈ Kc, 0 ≤ ηc k) ∧ (∀ m : Fin M, ∀ k ∈ Kd, 0 ≤ ηd m k) ∧
        (∀ k ∈ Kc, 0 ≤ tc k) ∧ (∀ k ∈ Kd, 0 ≤ td k) ∧
        (∀ k ∈ Kc, tc k ≤ sinrCentralized Kc Kd β γ μ ηd ηc k) ∧
        (∀ k ∈ Kd, td k ≤ sinrDistributed L Kc Kd β γ μ ηd ηc k) ∧
        (∀ k ∈ Kc, Sc k ≤ spectralEfficiency τu τ (tc k)) ∧
        (∀ k ∈ Kd, Sd k ≤ spectralEfficiency τu τ (td k)) ∧
        (∀ m : Fin M, (∑ k ∈ Kc, ηc k * μ m k) + (∑ k ∈ Kd, ηd m k) ≤ ρ) := by rfl

/-- Whenever $0 \le \tau_{\mathrm{u}}$ and $0 < \tau$, the pre-log factor satisfies
$1 - \tau_{\mathrm{u}}/\tau \le 1$, so any solution satisfying `P2RepairedFeasible` also satisfies
`P2PrintedFeasible`. -/
theorem p2RepairedFeasible_implies_p2PrintedFeasible {M K : ℕ} {τu τ : ℝ} (hτu : 0 ≤ τu)
    (hτ : 0 < τ) (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc Sc Sd tc td : Fin K → ℝ)
    (hFeas : P2RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td) :
    P2PrintedFeasible L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td := by
  rcases hFeas with ⟨hηc, hηd, htc0, htd0, htcSinr, htdSinr, hSc, hSd, hPow⟩
  have hFactorLe : 1 - τu / τ ≤ 1 := by
    have hDiv : 0 ≤ τu / τ := div_nonneg hτu (le_of_lt hτ)
    linarith
  refine ⟨hηc, hηd, htc0, htd0, htcSinr, htdSinr, fun k hk ↦ ?_, fun k hk ↦ ?_, hPow⟩
  · have hLogNonneg : 0 ≤ Real.logb 2 (1 + tc k) :=
      Real.logb_nonneg (by norm_num) (by linarith [htc0 k hk])
    have hSeLe : spectralEfficiency τu τ (tc k) ≤ Real.logb 2 (1 + tc k) := by
      rw [spectralEfficiency_def]; nlinarith
    exact le_trans (hSc k hk) hSeLe
  · have hLogNonneg : 0 ≤ Real.logb 2 (1 + td k) :=
      Real.logb_nonneg (by norm_num) (by linarith [htd0 k hk])
    have hSeLe : spectralEfficiency τu τ (td k) ≤ Real.logb 2 (1 + td k) := by
      rw [spectralEfficiency_def]; nlinarith
    exact le_trans (hSd k hk) hSeLe

/-- Every feasible point $(\eta^{\mathrm{c}}, \eta^{\mathrm{d}}, t^{\mathrm{c}}, t^{\mathrm{d}})$
of `P2RepairedFeasible` projects to a feasible power allocation
$(\eta^{\mathrm{c}}, \eta^{\mathrm{d}})$ for `P1Feasible`. -/
theorem p2RepairedFeasible_implies_p1Feasible {M K : ℕ} {τu τ : ℝ} (hτuτ : τu ≤ τ) (hτ : 0 < τ)
    (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc Sc Sd tc td : Fin K → ℝ)
    (hFeas : P2RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td) :
    P1Feasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd := by
  rcases hFeas with ⟨hηc, hηd, htc0, htd0, htcSinr, htdSinr, hSc, hSd, hPow⟩
  refine ⟨hηc, hηd, fun k hk ↦ ?_, fun k hk ↦ ?_, hPow⟩
  · rw [seCentralized_def]
    exact le_trans (hSc k hk)
      (spectralEfficiency_mono_sinr hτuτ hτ (by linarith [htc0 k hk]) (htcSinr k hk))
  · rw [seDistributed_def]
    exact le_trans (hSd k hk)
      (spectralEfficiency_mono_sinr hτuτ hτ (by linarith [htd0 k hk]) (htdSinr k hk))

/-- For any feasible point of `P2RepairedFeasible`, the slack logarithmic-sum objective is a lower
bound on the true sum spectral efficiency of $(\eta^{\mathrm{c}}, \eta^{\mathrm{d}})$. -/
theorem p2RepairedFeasible_sumSpectralEfficiency_ge {M K : ℕ} {τu τ : ℝ} (hτuτ : τu ≤ τ)
    (hτ : 0 < τ) (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc Sc Sd tc td : Fin K → ℝ)
    (hFeas : P2RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td) :
    p2LogSumObjective τu τ Kc Kd tc td ≤
      sumSpectralEfficiency τu τ L Kc Kd β γ μ ηd ηc := by
  rcases hFeas with ⟨_, _, htc0, htd0, htcSinr, htdSinr, _, _, _⟩
  rw [p2LogSumObjective_eq_sum_spectralEfficiency, sumSpectralEfficiency_def]
  refine add_le_add (sum_le_sum fun k hk ↦ ?_) (sum_le_sum fun k hk ↦ ?_)
  · rw [seCentralized_def]
    exact spectralEfficiency_mono_sinr hτuτ hτ (by linarith [htc0 k hk]) (htcSinr k hk)
  · rw [seDistributed_def]
    exact spectralEfficiency_mono_sinr hτuτ hτ (by linarith [htd0 k hk]) (htdSinr k hk)

/-- Every feasible power allocation $(\eta^{\mathrm{c}}, \eta^{\mathrm{d}})$ for `P1Feasible` yields
a tight feasible point for `P2RepairedFeasible` by setting
$t_k^{\mathrm{c}} = \mathrm{SINR}_k^{\mathrm{c}}$ and
$t_k^{\mathrm{d}} = \mathrm{SINR}_k^{\mathrm{d}}$. -/
theorem p1Feasible_implies_p2RepairedFeasible_tight {M K : ℕ} (τu τ : ℝ) (L : ℕ) (ρ : ℝ)
    (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc Sc Sd : Fin K → ℝ}
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hβ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ β m k) (hγβ : ∀ m : Fin M, ∀ k : Fin K, γ m k ≤ β m k)
    (hP1 : P1Feasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd) :
    P2RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd
      (sinrCentralized Kc Kd β γ μ ηd ηc)
      (sinrDistributed L Kc Kd β γ μ ηd ηc) := by
  rcases hP1 with ⟨hηc, hηd, hSc, hSd, hPow⟩
  refine ⟨hηc, hηd, fun k hk ↦ ?_, fun k _ ↦ ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    fun k hk ↦ by simpa only [seCentralized_def] using hSc k hk,
    fun k hk ↦ by simpa only [seDistributed_def] using hSd k hk, hPow⟩
  · exact sinrCentralized_nonneg Kc Kd (hηc k hk) hηc hηd hμ (fun m ↦ hβ m k) (fun m ↦ hγβ m k)
  · exact sinrDistributed_nonneg Kc Kd hLKd hηc hηd hμ (fun m ↦ hβ m k) (fun m ↦ hγβ m k)

/-- Exact projection equivalence between `P1Feasible` and the existence of slack variables
$(t^{\mathrm{c}}, t^{\mathrm{d}})$ satisfying `P2RepairedFeasible`. -/
theorem p1Feasible_iff_exists_p2RepairedFeasible {M K : ℕ} {τu τ : ℝ} (hτuτ : τu ≤ τ)
    (hτ : 0 < τ) (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc Sc Sd : Fin K → ℝ}
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hβ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ β m k) (hγβ : ∀ m : Fin M, ∀ k : Fin K, γ m k ≤ β m k) :
    P1Feasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd ↔
      ∃ tc td : Fin K → ℝ, P2RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td := by
  constructor
  · intro hP1
    exact ⟨sinrCentralized Kc Kd β γ μ ηd ηc, sinrDistributed L Kc Kd β γ μ ηd ηc,
      p1Feasible_implies_p2RepairedFeasible_tight τu τ L ρ Kc Kd hLKd hμ hβ hγβ hP1⟩
  · rintro ⟨tc, td, hP2⟩
    exact p2RepairedFeasible_implies_p1Feasible hτuτ hτ L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td hP2

/-- Equivalence of global optimality between the original sum spectral efficiency problem and the
product-of-products slack reformulation under `P2RepairedFeasible` for $\tau_{\mathrm{u}} < \tau$
and $0 < \tau$. -/
theorem p1_optimal_iff_p2Product_optimal {M K : ℕ} {τu τ : ℝ} (hτuτ : τu < τ) (hτ : 0 < τ)
    (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ ηdStar : Fin M → Fin K → ℝ} {ηcStar Sc Sd : Fin K → ℝ}
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hβ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ β m k) (hγβ : ∀ m : Fin M, ∀ k : Fin K, γ m k ≤ β m k)
    (hStarFeas : P1Feasible τu τ L ρ Kc Kd β γ μ ηdStar ηcStar Sc Sd) :
    (∀ (ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ),
      P1Feasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd →
        sumSpectralEfficiency τu τ L Kc Kd β γ μ ηd ηc ≤
          sumSpectralEfficiency τu τ L Kc Kd β γ μ ηdStar ηcStar) ↔
    (∀ (ηd : Fin M → Fin K → ℝ) (ηc tc td : Fin K → ℝ),
      P2RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td →
        p2ProductObjective Kc Kd tc td ≤
          p2ProductObjective Kc Kd (sinrCentralized Kc Kd β γ μ ηdStar ηcStar)
            (sinrDistributed L Kc Kd β γ μ ηdStar ηcStar)) := by
  have hPrelog : 0 < 1 - τu / τ := by rw [sub_pos, div_lt_one hτ]; exact hτuτ
  have hStarP2 :=
    p1Feasible_implies_p2RepairedFeasible_tight τu τ L ρ Kc Kd hLKd hμ hβ hγβ hStarFeas
  have hStarEq := sumSpectralEfficiency_eq_log_p2ProductObjective τu τ L Kc Kd hLKd
    hStarFeas.1 hStarFeas.2.1 hμ hβ hγβ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hStarProdPos : 0 < p2ProductObjective Kc Kd (sinrCentralized Kc Kd β γ μ ηdStar ηcStar)
      (sinrDistributed L Kc Kd β γ μ ηdStar ηcStar) :=
    p2ProductObjective_pos (fun k hk ↦ by linarith [hStarP2.2.2.1 k hk])
      (fun k hk ↦ by linarith [hStarP2.2.2.2.1 k hk])
  constructor
  · intro hOpt ηd ηc tc td hP2
    have hP1 :=
      p2RepairedFeasible_implies_p1Feasible (le_of_lt hτuτ) hτ L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td hP2
    have hGe := p2RepairedFeasible_sumSpectralEfficiency_ge
      (le_of_lt hτuτ) hτ L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td hP2
    have hLeStar := le_trans hGe (hOpt ηd ηc hP1)
    have htcPos : ∀ k ∈ Kc, -1 < tc k := fun k hk ↦ by linarith [hP2.2.2.1 k hk]
    have htdPos : ∀ k ∈ Kd, -1 < td k := fun k hk ↦ by linarith [hP2.2.2.2.1 k hk]
    have hProdPos : 0 < p2ProductObjective Kc Kd tc td := p2ProductObjective_pos htcPos htdPos
    rw [p2LogSumObjective_eq_log_p2ProductObjective τu τ Kc Kd htcPos htdPos, hStarEq] at hLeStar
    have hLogLe := le_of_mul_le_mul_left hLeStar hPrelog
    by_contra hGt; push Not at hGt
    exact not_lt_of_ge hLogLe ((Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2))
      (Set.mem_Ioi.mpr hStarProdPos) (Set.mem_Ioi.mpr hProdPos) hGt)
  · intro hOpt ηd ηc hP1
    have hP2 := p1Feasible_implies_p2RepairedFeasible_tight τu τ L ρ Kc Kd hLKd hμ hβ hγβ hP1
    have hProdLe := hOpt ηd ηc
      (sinrCentralized Kc Kd β γ μ ηd ηc) (sinrDistributed L Kc Kd β γ μ ηd ηc) hP2
    have hEq := sumSpectralEfficiency_eq_log_p2ProductObjective τu τ L Kc Kd hLKd
      hP1.1 hP1.2.1 hμ hβ hγβ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hProdPos : 0 < p2ProductObjective Kc Kd (sinrCentralized Kc Kd β γ μ ηd ηc)
        (sinrDistributed L Kc Kd β γ μ ηd ηc) :=
      p2ProductObjective_pos (fun k hk ↦ by linarith [hP2.2.2.1 k hk])
        (fun k hk ↦ by linarith [hP2.2.2.2.1 k hk])
    rw [hEq, hStarEq]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hPrelog)
    rcases eq_or_lt_of_le hProdLe with hEqProd | hLtProd
    · rw [hEqProd]
    · exact le_of_lt ((Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2))
        (Set.mem_Ioi.mpr hProdPos) (Set.mem_Ioi.mpr hStarProdPos) hLtProd)

/-- Equivalence of global optimality between the original sum spectral efficiency problem and the
repaired logarithmic-sum slack reformulation `p2LogSumObjective` under `P2RepairedFeasible` for
$\tau_{\mathrm{u}} < \tau$ and $0 < \tau$. -/
theorem p1_optimal_iff_p2LogSum_optimal {M K : ℕ} {τu τ : ℝ} (hτuτ : τu < τ) (hτ : 0 < τ)
    (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ ηdStar : Fin M → Fin K → ℝ} {ηcStar Sc Sd : Fin K → ℝ}
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hβ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ β m k) (hγβ : ∀ m : Fin M, ∀ k : Fin K, γ m k ≤ β m k)
    (hStarFeas : P1Feasible τu τ L ρ Kc Kd β γ μ ηdStar ηcStar Sc Sd) :
    (∀ (ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ),
      P1Feasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd →
        sumSpectralEfficiency τu τ L Kc Kd β γ μ ηd ηc ≤
          sumSpectralEfficiency τu τ L Kc Kd β γ μ ηdStar ηcStar) ↔
    (∀ (ηd : Fin M → Fin K → ℝ) (ηc tc td : Fin K → ℝ),
      P2RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td →
        p2LogSumObjective τu τ Kc Kd tc td ≤
          p2LogSumObjective τu τ Kc Kd (sinrCentralized Kc Kd β γ μ ηdStar ηcStar)
            (sinrDistributed L Kc Kd β γ μ ηdStar ηcStar)) := by
  have hPrelog : 0 < 1 - τu / τ := by rw [sub_pos, div_lt_one hτ]; exact hτuτ
  have hStarP2 :=
    p1Feasible_implies_p2RepairedFeasible_tight τu τ L ρ Kc Kd hLKd hμ hβ hγβ hStarFeas
  have hStarEq :
      p2LogSumObjective τu τ Kc Kd (sinrCentralized Kc Kd β γ μ ηdStar ηcStar)
          (sinrDistributed L Kc Kd β γ μ ηdStar ηcStar) =
        (1 - τu / τ) * Real.logb 2
          (p2ProductObjective Kc Kd (sinrCentralized Kc Kd β γ μ ηdStar ηcStar)
            (sinrDistributed L Kc Kd β γ μ ηdStar ηcStar)) :=
    p2LogSumObjective_eq_log_p2ProductObjective τu τ Kc Kd
      (fun k hk ↦ by linarith [hStarP2.2.2.1 k hk])
      (fun k hk ↦ by linarith [hStarP2.2.2.2.1 k hk])
  have hStarProdPos : 0 < p2ProductObjective Kc Kd (sinrCentralized Kc Kd β γ μ ηdStar ηcStar)
      (sinrDistributed L Kc Kd β γ μ ηdStar ηcStar) :=
    p2ProductObjective_pos (fun k hk ↦ by linarith [hStarP2.2.2.1 k hk])
      (fun k hk ↦ by linarith [hStarP2.2.2.2.1 k hk])
  rw [p1_optimal_iff_p2Product_optimal hτuτ hτ L ρ Kc Kd hLKd hμ hβ hγβ hStarFeas]
  constructor
  · intro hOpt ηd ηc tc td hP2
    have htcPos : ∀ k ∈ Kc, -1 < tc k := fun k hk ↦ by linarith [hP2.2.2.1 k hk]
    have htdPos : ∀ k ∈ Kd, -1 < td k := fun k hk ↦ by linarith [hP2.2.2.2.1 k hk]
    have hProdPos : 0 < p2ProductObjective Kc Kd tc td := p2ProductObjective_pos htcPos htdPos
    rw [p2LogSumObjective_eq_log_p2ProductObjective τu τ Kc Kd htcPos htdPos, hStarEq]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hPrelog)
    rcases eq_or_lt_of_le (hOpt ηd ηc tc td hP2) with hEqProd | hLtProd
    · rw [hEqProd]
    · exact le_of_lt ((Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2))
        (Set.mem_Ioi.mpr hProdPos) (Set.mem_Ioi.mpr hStarProdPos) hLtProd)
  · intro hOpt ηd ηc tc td hP2
    have htcPos : ∀ k ∈ Kc, -1 < tc k := fun k hk ↦ by linarith [hP2.2.2.1 k hk]
    have htdPos : ∀ k ∈ Kd, -1 < td k := fun k hk ↦ by linarith [hP2.2.2.2.1 k hk]
    have hProdPos : 0 < p2ProductObjective Kc Kd tc td := p2ProductObjective_pos htcPos htdPos
    have hLe := hOpt ηd ηc tc td hP2
    rw [p2LogSumObjective_eq_log_p2ProductObjective τu τ Kc Kd htcPos htdPos, hStarEq] at hLe
    have hLogLe := le_of_mul_le_mul_left hLe hPrelog
    by_contra hGt; push Not at hGt
    exact not_lt_of_ge hLogLe ((Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2))
      (Set.mem_Ioi.mpr hStarProdPos) (Set.mem_Ioi.mpr hProdPos) hGt)

/-! ### Hybrid-Regime Counterexample to Equivalence of the Printed Sum-of-Products Objective -/

/-- In the hybrid regime ($\mathcal{K}_{\mathrm{c}} \neq \emptyset$ and
$\mathcal{K}_{\mathrm{d}} \neq \emptyset$), maximizing the printed sum-of-products objective
$\prod_{k \in \mathcal{K}_{\mathrm{c}}}(1 + t_k^{\mathrm{c}}) +
\prod_{k \in \mathcal{K}_{\mathrm{d}}}(1 + t_k^{\mathrm{d}})$ is not equivalent to maximizing the
sum spectral efficiency: there exist a concrete hybrid CF-mMIMO system ($M = 1, K = 2, L = 2$,
$\mathcal{K}_{\mathrm{c}} = \{0\}, \mathcal{K}_{\mathrm{d}} = \{1\}$) with strictly positive
channel parameters $\beta_{mk} = 1 > 0$, $\gamma_{mk} = \mathrm{mmseVar}(\tau_{\mathrm{u}},
\rho_{\mathrm{u}}, \beta_{mk}) = 1/2 \in (0, \beta_{mk})$, $\mu_{mk} = 1 > 0$,
$\tau_{\mathrm{u}} = 2 < \tau = 2000$, and two feasible positive power allocations
$(\eta^{\mathrm{c},(1)}, \eta^{\mathrm{d},(1)})$ and
$(\eta^{\mathrm{c},(2)}, \eta^{\mathrm{d},(2)})$ with tight positive slack variables
$t_k = \mathrm{SINR}_k$ satisfying `P1Feasible`, `P2PrintedFeasible`, and `P2RepairedFeasible`,
such that allocation $1$ achieves a strictly larger printed objective while allocation $2$ achieves
a strictly larger sum spectral efficiency. -/
theorem p2Printed_not_equiv_p1_counterexample :
    ∃ (τu τ ρu ρ : ℝ) (Kc Kd : Finset (Fin 2)) (β γ μ ηd₁ ηd₂ : Fin 1 → Fin 2 → ℝ)
      (ηc₁ ηc₂ Sc Sd tc₁ td₁ tc₂ td₂ : Fin 2 → ℝ),
      (2 : ℝ) ≤ τu ∧ τu < τ ∧ 0 < ρu ∧ 0 < ρ ∧
      Kc.Nonempty ∧ Kd.Nonempty ∧ Disjoint Kc Kd ∧ Kc ∪ Kd = univ ∧ Kd.card < 2 ∧
      (∀ m k, 0 < β m k) ∧ (∀ m k, γ m k = mmseVar τu ρu (β m k)) ∧
      (∀ m k, 0 < γ m k ∧ γ m k < β m k) ∧ (∀ m k, 0 < μ m k) ∧
      (∀ k ∈ Kc, 0 < Sc k) ∧ (∀ k ∈ Kd, 0 < Sd k) ∧
      (∀ k ∈ Kc, 0 < ηc₁ k ∧ 0 < ηc₂ k) ∧ (∀ m, ∀ k ∈ Kd, 0 < ηd₁ m k ∧ 0 < ηd₂ m k) ∧
      (∀ k ∈ Kc, tc₁ k = sinrCentralized Kc Kd β γ μ ηd₁ ηc₁ k ∧
        tc₂ k = sinrCentralized Kc Kd β γ μ ηd₂ ηc₂ k) ∧
      (∀ k ∈ Kd, td₁ k = sinrDistributed 2 Kc Kd β γ μ ηd₁ ηc₁ k ∧
        td₂ k = sinrDistributed 2 Kc Kd β γ μ ηd₂ ηc₂ k) ∧
      P1Feasible τu τ 2 ρ Kc Kd β γ μ ηd₁ ηc₁ Sc Sd ∧
      P1Feasible τu τ 2 ρ Kc Kd β γ μ ηd₂ ηc₂ Sc Sd ∧
      P2PrintedFeasible 2 ρ Kc Kd β γ μ ηd₁ ηc₁ Sc Sd tc₁ td₁ ∧
      P2PrintedFeasible 2 ρ Kc Kd β γ μ ηd₂ ηc₂ Sc Sd tc₂ td₂ ∧
      P2RepairedFeasible τu τ 2 ρ Kc Kd β γ μ ηd₁ ηc₁ Sc Sd tc₁ td₁ ∧
      P2RepairedFeasible τu τ 2 ρ Kc Kd β γ μ ηd₂ ηc₂ Sc Sd tc₂ td₂ ∧
      p2PrintedObjective Kc Kd tc₂ td₂ < p2PrintedObjective Kc Kd tc₁ td₁ ∧
      sumSpectralEfficiency τu τ 2 Kc Kd β γ μ ηd₁ ηc₁ <
        sumSpectralEfficiency τu τ 2 Kc Kd β γ μ ηd₂ ηc₂ := by
  let τu : ℝ := 2; let τ : ℝ := 2000; let ρu : ℝ := 1 / 2; let ρ : ℝ := 2
  let Kc : Finset (Fin 2) := {0}; let Kd : Finset (Fin 2) := {1}
  let β : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1; let γ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let μ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1; let ηc₁ : Fin 2 → ℝ := fun _ ↦ 1
  let ηd₁ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 100; let ηc₂ : Fin 2 → ℝ := fun _ ↦ 1
  let ηd₂ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  let Sc : Fin 2 → ℝ := fun _ ↦ spectralEfficiency τu τ (2 / 5)
  let Sd : Fin 2 → ℝ := fun _ ↦ spectralEfficiency τu τ (1 / 401)
  let tc₁ : Fin 2 → ℝ := fun _ ↦ 100 / 151
  let td₁ : Fin 2 → ℝ := fun _ ↦ 1 / 401; let tc₂ : Fin 2 → ℝ := fun _ ↦ 2 / 5
  let td₂ : Fin 2 → ℝ := fun _ ↦ 1 / 5
  have hScPos : 0 < spectralEfficiency τu τ (2 / 5) := by
    have h0 := spectralEfficiency_strictMono_sinr (τu := τu) (τ := τ) (sinr₁ := 0) (sinr₂ := 2 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [spectralEfficiency_zero_sinr] at h0
  have hSdPos : 0 < spectralEfficiency τu τ (1 / 401) := by
    have h0 := spectralEfficiency_strictMono_sinr (τu := τu) (τ := τ) (sinr₁ := 0)
      (sinr₂ := 1 / 401) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [spectralEfficiency_zero_sinr] at h0
  have hSinrC₁ : sinrCentralized Kc Kd β γ μ ηd₁ ηc₁ 0 = 100 / 151 := by
    rw [sinrCentralized_def, sinrCentralizedDenom_def]
    simp only [Kc, Kd, sum_singleton, Fintype.sum_unique, β, γ, μ, ηd₁, ηc₁]; norm_num
  have hSinrC₂ : sinrCentralized Kc Kd β γ μ ηd₂ ηc₂ 0 = 2 / 5 := by
    rw [sinrCentralized_def, sinrCentralizedDenom_def]
    simp only [Kc, Kd, sum_singleton, Fintype.sum_unique, β, γ, μ, ηd₂, ηc₂]; norm_num
  have hSinrD₁ : sinrDistributed 2 Kc Kd β γ μ ηd₁ ηc₁ 1 = 1 / 401 := by
    rw [sinrDistributed_def, sinrDistributedNum_def, sinrDistributedDenom_def]
    simp only [Kc, Kd, card_singleton, sum_singleton, Fintype.sum_unique, β, γ, μ, ηd₁, ηc₁]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hSinrD₂ : sinrDistributed 2 Kc Kd β γ μ ηd₂ ηc₂ 1 = 1 / 5 := by
    rw [sinrDistributed_def, sinrDistributedNum_def, sinrDistributedDenom_def]
    simp only [Kc, Kd, card_singleton, sum_singleton, Fintype.sum_unique, β, γ, μ, ηd₂, ηc₂]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have htc₁Eq : ∀ k ∈ Kc, tc₁ k = sinrCentralized Kc Kd β γ μ ηd₁ ηc₁ k := by
    intro k hk; rw [mem_singleton.mp hk, hSinrC₁]
  have htc₂Eq : ∀ k ∈ Kc, tc₂ k = sinrCentralized Kc Kd β γ μ ηd₂ ηc₂ k := by
    intro k hk; rw [mem_singleton.mp hk, hSinrC₂]
  have htd₁Eq : ∀ k ∈ Kd, td₁ k = sinrDistributed 2 Kc Kd β γ μ ηd₁ ηc₁ k := by
    intro k hk; rw [mem_singleton.mp hk, hSinrD₁]
  have htd₂Eq : ∀ k ∈ Kd, td₂ k = sinrDistributed 2 Kc Kd β γ μ ηd₂ ηc₂ k := by
    intro k hk; rw [mem_singleton.mp hk, hSinrD₂]
  have hP2Rep₁ : P2RepairedFeasible τu τ 2 ρ Kc Kd β γ μ ηd₁ ηc₁ Sc Sd tc₁ td₁ := by
    rw [p2RepairedFeasible_def]
    refine ⟨fun _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
      fun _ _ ↦ by norm_num, fun k hk ↦ le_of_eq (htc₁Eq k hk), fun k hk ↦ le_of_eq (htd₁Eq k hk),
      fun _ _ ↦ spectralEfficiency_mono_sinr (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [tc₁]),
      fun _ _ ↦ le_rfl, ?_⟩
    intro m; simp only [Kc, Kd, sum_singleton, ηc₁, ηd₁, μ, ρ]; norm_num
  have hP2Rep₂ : P2RepairedFeasible τu τ 2 ρ Kc Kd β γ μ ηd₂ ηc₂ Sc Sd tc₂ td₂ := by
    rw [p2RepairedFeasible_def]
    refine ⟨fun _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
      fun _ _ ↦ by norm_num, fun k hk ↦ le_of_eq (htc₂Eq k hk), fun k hk ↦ le_of_eq (htd₂Eq k hk),
      fun _ _ ↦ le_rfl,
      fun _ _ ↦ spectralEfficiency_mono_sinr (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [td₂]), ?_⟩
    intro m; simp only [Kc, Kd, sum_singleton, ηc₂, ηd₂, μ, ρ]; norm_num
  have hP2Print₁ := p2RepairedFeasible_implies_p2PrintedFeasible (by norm_num) (by norm_num)
    2 ρ Kc Kd β γ μ ηd₁ ηc₁ Sc Sd tc₁ td₁ hP2Rep₁
  have hP2Print₂ := p2RepairedFeasible_implies_p2PrintedFeasible (by norm_num) (by norm_num)
    2 ρ Kc Kd β γ μ ηd₂ ηc₂ Sc Sd tc₂ td₂ hP2Rep₂
  have hP1₁ := p2RepairedFeasible_implies_p1Feasible (by norm_num) (by norm_num)
    2 ρ Kc Kd β γ μ ηd₁ ηc₁ Sc Sd tc₁ td₁ hP2Rep₁
  have hP1₂ := p2RepairedFeasible_implies_p1Feasible (by norm_num) (by norm_num)
    2 ρ Kc Kd β γ μ ηd₂ ηc₂ Sc Sd tc₂ td₂ hP2Rep₂
  refine ⟨τu, τ, ρu, ρ, Kc, Kd, β, γ, μ, ηd₁, ηd₂, ηc₁, ηc₂, Sc, Sd, tc₁, td₁, tc₂, td₂,
    by norm_num, by norm_num, by norm_num, by norm_num,
    singleton_nonempty 0, singleton_nonempty 1, by decide, by decide, by decide,
    fun _ _ ↦ by norm_num, ?_, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ hScPos, fun _ _ ↦ hSdPos,
    fun _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num,
    fun k hk ↦ ⟨htc₁Eq k hk, htc₂Eq k hk⟩, fun k hk ↦ ⟨htd₁Eq k hk, htd₂Eq k hk⟩,
    hP1₁, hP1₂, hP2Print₁, hP2Print₂, hP2Rep₁, hP2Rep₂, ?_, ?_⟩
  · intro m k; rw [mmseVar_def]; norm_num [τu, ρu, β, γ]
  · rw [p2PrintedObjective_def, p2PrintedObjective_def]
    simp only [Kc, Kd, prod_singleton, tc₁, td₁, tc₂, td₂]; norm_num
  · have hEq₁ := sumSpectralEfficiency_eq_log_p2ProductObjective τu τ 2 Kc Kd (by decide)
      (fun _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) htc₁Eq htd₁Eq
    have hEq₂ := sumSpectralEfficiency_eq_log_p2ProductObjective τu τ 2 Kc Kd (by decide)
      (fun _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) htc₂Eq htd₂Eq
    rw [hEq₁, hEq₂]
    refine mul_lt_mul_of_pos_left ?_ (by norm_num [τu, τ])
    have hProd₁ : 0 < p2ProductObjective Kc Kd tc₁ td₁ := by
      rw [p2ProductObjective_def]; simp only [Kc, Kd, prod_singleton, tc₁, td₁]; norm_num
    have hProd₂ : 0 < p2ProductObjective Kc Kd tc₂ td₂ := by
      rw [p2ProductObjective_def]; simp only [Kc, Kd, prod_singleton, tc₂, td₂]; norm_num
    have hProdLt : p2ProductObjective Kc Kd tc₁ td₁ < p2ProductObjective Kc Kd tc₂ td₂ := by
      rw [p2ProductObjective_def, p2ProductObjective_def]
      simp only [Kc, Kd, prod_singleton, tc₁, td₁, tc₂, td₂]; norm_num
    exact (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2))
      (Set.mem_Ioi.mpr hProd₁) (Set.mem_Ioi.mpr hProd₂) hProdLt

/-! ### SCA Convexification of the Centralized SINR Constraint -/

/-- Effective centralized interference weight
$u_{tk} = \sum_{m \in \mathcal{M}} \mu_{mt}(\beta_{mk} - \gamma_{mk})$ between centralized-group
transmit power $\eta_t^{\mathrm{c}}$ and centralized user $k \in \mathcal{K}_{\mathrm{c}}$. -/
def uCoeff {M K : ℕ} (β γ μ : Fin M → Fin K → ℝ) (t k : Fin K) : ℝ :=
  ∑ m : Fin M, μ m t * (β m k - γ m k)

theorem uCoeff_def {M K : ℕ} (β γ μ : Fin M → Fin K → ℝ) (t k : Fin K) :
    uCoeff β γ μ t k = ∑ m : Fin M, μ m t * (β m k - γ m k) := by rfl

theorem uCoeff_nonneg {M K : ℕ} {β γ μ : Fin M → Fin K → ℝ} {t k : Fin K}
    (hμ : ∀ m : Fin M, 0 ≤ μ m t) (hγβ : ∀ m : Fin M, γ m k ≤ β m k) :
    0 ≤ uCoeff β γ μ t k :=
  sum_nonneg fun m _ ↦ mul_nonneg (hμ m) (sub_nonneg.mpr (hγβ m))

theorem sinrCentralizedDenom_eq_uCoeff {M K : ℕ} (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (k : Fin K) :
    sinrCentralizedDenom Kc Kd β γ μ ηd ηc k =
      (∑ t ∈ Kc, ηc t * uCoeff β γ μ t k) + (∑ t ∈ Kd, ∑ m : Fin M, ηd m t * β m k) + 1 := by
  rw [sinrCentralizedDenom_def]; rfl

/-- Bilinear reformulation of the centralized SINR constraint
$\sum_{t \in \mathcal{K}_{\mathrm{c}}} u_{tk} t_k^{\mathrm{c}} \eta_t^{\mathrm{c}} +
\sum_{t \in \mathcal{K}_{\mathrm{d}}} \sum_{m \in \mathcal{M}} \beta_{mk} t_k^{\mathrm{c}}
\eta_{mt}^{\mathrm{d}} + t_k^{\mathrm{c}} \le \eta_k^{\mathrm{c}}$ for user
$k \in \mathcal{K}_{\mathrm{c}}$. -/
def centralizedConstraintEq11 {M K : ℕ} (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc tc : Fin K → ℝ) (k : Fin K) : Prop :=
  (∑ t ∈ Kc, uCoeff β γ μ t k * tc k * ηc t) +
    (∑ t ∈ Kd, ∑ m : Fin M, β m k * tc k * ηd m t) + tc k ≤ ηc k

theorem centralizedConstraintEq11_def {M K : ℕ} (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc tc : Fin K → ℝ) (k : Fin K) :
    centralizedConstraintEq11 Kc Kd β γ μ ηd ηc tc k ↔
      (∑ t ∈ Kc, uCoeff β γ μ t k * tc k * ηc t) +
        (∑ t ∈ Kd, ∑ m : Fin M, β m k * tc k * ηd m t) + tc k ≤ ηc k := by rfl

/-- Equivalence between the centralized SINR slack inequality
$t_k^{\mathrm{c}} \le \mathrm{SINR}_k^{\mathrm{c}}$ and its cleared-denominator bilinear form
`centralizedConstraintEq11`. -/
theorem sinrCentralized_ge_iff_eq11 {M K : ℕ} (Kc Kd : Finset (Fin K))
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc tc : Fin K → ℝ} {k : Fin K}
    (hηc : ∀ t ∈ Kc, 0 ≤ ηc t) (hηd : ∀ m : Fin M, ∀ t ∈ Kd, 0 ≤ ηd m t)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t) (hβ : ∀ m : Fin M, 0 ≤ β m k)
    (hγβ : ∀ m : Fin M, γ m k ≤ β m k) :
    tc k ≤ sinrCentralized Kc Kd β γ μ ηd ηc k ↔
      centralizedConstraintEq11 Kc Kd β γ μ ηd ηc tc k := by
  have hDenomPos := sinrCentralizedDenom_pos Kc Kd hηc hηd hμ hβ hγβ
  rw [sinrCentralized_def, le_div_iff₀ hDenomPos, centralizedConstraintEq11_def,
    sinrCentralizedDenom_eq_uCoeff]
  have hLhsEq :
      tc k * ((∑ t ∈ Kc, ηc t * uCoeff β γ μ t k) +
          (∑ t ∈ Kd, ∑ m : Fin M, ηd m t * β m k) + 1) =
        (∑ t ∈ Kc, uCoeff β γ μ t k * tc k * ηc t) +
          (∑ t ∈ Kd, ∑ m : Fin M, β m k * tc k * ηd m t) + tc k := by
    rw [mul_add, mul_add, mul_one, mul_sum, mul_sum]
    congr 2
    · exact sum_congr rfl fun t _ ↦ by ring
    · refine sum_congr rfl fun t _ ↦ ?_
      rw [mul_sum]; exact sum_congr rfl fun m _ ↦ by ring
  rw [hLhsEq]

/-- Algebraic polarization identity $4xy = (x + y)^2 - (x - y)^2$ used to convert bilinear products
into differences of squares. -/
theorem four_mul_eq_add_sq_sub_sub_sq (x y : ℝ) : 4 * (x * y) = (x + y) ^ 2 - (x - y) ^ 2 := by
  ring

/-- Difference-of-squares reformulation of the centralized SINR constraint obtained by multiplying
both sides by $4$ and applying $4xy = (x + y)^2 - (x - y)^2$. -/
def centralizedConstraintEq12 {M K : ℕ} (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc tc : Fin K → ℝ) (k : Fin K) : Prop :=
  (∑ t ∈ Kc, uCoeff β γ μ t k * ((tc k + ηc t) ^ 2 - (tc k - ηc t) ^ 2)) +
    (∑ t ∈ Kd, ∑ m : Fin M, β m k * ((tc k + ηd m t) ^ 2 - (tc k - ηd m t) ^ 2)) +
    4 * tc k ≤ 4 * ηc k

theorem centralizedConstraintEq12_def {M K : ℕ} (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc tc : Fin K → ℝ) (k : Fin K) :
    centralizedConstraintEq12 Kc Kd β γ μ ηd ηc tc k ↔
      (∑ t ∈ Kc, uCoeff β γ μ t k * ((tc k + ηc t) ^ 2 - (tc k - ηc t) ^ 2)) +
        (∑ t ∈ Kd, ∑ m : Fin M, β m k * ((tc k + ηd m t) ^ 2 - (tc k - ηd m t) ^ 2)) +
        4 * tc k ≤ 4 * ηc k := by rfl

/-- Exact equivalence between the bilinear centralized SINR constraint `centralizedConstraintEq11`
and its difference-of-squares form `centralizedConstraintEq12`. -/
theorem centralizedConstraintEq11_iff_eq12 {M K : ℕ} (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc tc : Fin K → ℝ) (k : Fin K) :
    centralizedConstraintEq11 Kc Kd β γ μ ηd ηc tc k ↔
      centralizedConstraintEq12 Kc Kd β γ μ ηd ηc tc k := by
  rw [centralizedConstraintEq11_def, centralizedConstraintEq12_def]
  have hFour :
      (∑ t ∈ Kc, uCoeff β γ μ t k * ((tc k + ηc t) ^ 2 - (tc k - ηc t) ^ 2)) +
          (∑ t ∈ Kd, ∑ m : Fin M, β m k * ((tc k + ηd m t) ^ 2 - (tc k - ηd m t) ^ 2)) +
          4 * tc k =
        4 * ((∑ t ∈ Kc, uCoeff β γ μ t k * tc k * ηc t) +
          (∑ t ∈ Kd, ∑ m : Fin M, β m k * tc k * ηd m t) + tc k) := by
    rw [mul_add, mul_add, mul_sum, mul_sum]
    congr 2
    · exact sum_congr rfl fun t _ ↦ by ring
    · refine sum_congr rfl fun t _ ↦ ?_
      rw [mul_sum]; exact sum_congr rfl fun m _ ↦ by ring
  rw [hFour]
  constructor <;> intro h <;> linarith

/-- Exact square residual identity $x^2 - x_0(2x - x_0) = (x - x_0)^2$ for first-order Taylor
linearization of $x \mapsto x^2$ around $x_0$. -/
theorem sq_sub_firstOrderApprox (x x₀ : ℝ) : x ^ 2 - x₀ * (2 * x - x₀) = (x - x₀) ^ 2 := by ring

/-- First-order convexity lower bound $x^2 \ge x_0(2x - x_0)$ for all $x, x_0 \in \mathbb{R}$. -/
theorem sq_ge_firstOrderApprox (x x₀ : ℝ) : x₀ * (2 * x - x₀) ≤ x ^ 2 := by
  have h : 0 ≤ (x - x₀) ^ 2 := sq_nonneg (x - x₀)
  linarith [sq_sub_firstOrderApprox x x₀]

/-- The first-order Taylor lower bound $x_0(2x - x_0)$ is tight at the expansion point $x_0 = x$. -/
theorem sq_eq_firstOrderApprox_self (x : ℝ) : x * (2 * x - x) = x ^ 2 := by ring

/-- Centralized difference variable $v_{tk} = t_k^{\mathrm{c}} - \eta_t^{\mathrm{c}}$. -/
def vDiff {K : ℕ} (tc ηc : Fin K → ℝ) (t k : Fin K) : ℝ := tc k - ηc t

theorem vDiff_def {K : ℕ} (tc ηc : Fin K → ℝ) (t k : Fin K) :
    vDiff tc ηc t k = tc k - ηc t := by rfl

/-- Distributed difference variable $z_{m,tk} = t_k^{\mathrm{c}} - \eta_{mt}^{\mathrm{d}}$. -/
def zDiff {M K : ℕ} (tc : Fin K → ℝ) (ηd : Fin M → Fin K → ℝ)
    (m : Fin M) (t k : Fin K) : ℝ := tc k - ηd m t

theorem zDiff_def {M K : ℕ} (tc : Fin K → ℝ) (ηd : Fin M → Fin K → ℝ)
    (m : Fin M) (t k : Fin K) : zDiff tc ηd m t k = tc k - ηd m t := by rfl

/-- Convexified SCA centralized SINR constraint at iteration $(n)$, obtained by replacing the
concave terms $-(t_k^{\mathrm{c}} - \eta_t^{\mathrm{c}})^2$ and
$-(t_k^{\mathrm{c}} - \eta_{mt}^{\mathrm{d}})^2$ with their first-order Taylor upper bounds around
$v_{tk}^{(n)} = (t_k^{\mathrm{c}})^{(n)} - (\eta_t^{\mathrm{c}})^{(n)}$ and
$z_{m,tk}^{(n)} = (t_k^{\mathrm{c}})^{(n)} - (\eta_{mt}^{\mathrm{d}})^{(n)}$. -/
def scaCentralizedConstraint {M K : ℕ} (Kc Kd : Finset (Fin K))
    (β γ μ ηd ηdPrev : Fin M → Fin K → ℝ) (ηc tc ηcPrev tcPrev : Fin K → ℝ) (k : Fin K) : Prop :=
  (∑ t ∈ Kc, uCoeff β γ μ t k *
      ((tc k + ηc t) ^ 2 -
        vDiff tcPrev ηcPrev t k * (2 * vDiff tc ηc t k - vDiff tcPrev ηcPrev t k))) +
    (∑ t ∈ Kd, ∑ m : Fin M, β m k *
      ((tc k + ηd m t) ^ 2 -
        zDiff tcPrev ηdPrev m t k * (2 * zDiff tc ηd m t k - zDiff tcPrev ηdPrev m t k))) +
    4 * tc k ≤ 4 * ηc k

theorem scaCentralizedConstraint_def {M K : ℕ} (Kc Kd : Finset (Fin K))
    (β γ μ ηd ηdPrev : Fin M → Fin K → ℝ) (ηc tc ηcPrev tcPrev : Fin K → ℝ) (k : Fin K) :
    scaCentralizedConstraint Kc Kd β γ μ ηd ηdPrev ηc tc ηcPrev tcPrev k ↔
      (∑ t ∈ Kc, uCoeff β γ μ t k *
          ((tc k + ηc t) ^ 2 -
            vDiff tcPrev ηcPrev t k * (2 * vDiff tc ηc t k - vDiff tcPrev ηcPrev t k))) +
        (∑ t ∈ Kd, ∑ m : Fin M, β m k *
          ((tc k + ηd m t) ^ 2 -
            zDiff tcPrev ηdPrev m t k * (2 * zDiff tc ηd m t k - zDiff tcPrev ηdPrev m t k))) +
        4 * tc k ≤ 4 * ηc k := by rfl

/-- Inner-approximation soundness of `scaCentralizedConstraint`: any point satisfying the convex
surrogate constraint satisfies the exact difference-of-squares constraint
`centralizedConstraintEq12`. -/
theorem scaCentralizedConstraint_implies_eq12 {M K : ℕ} (Kc Kd : Finset (Fin K))
    {β γ μ ηd ηdPrev : Fin M → Fin K → ℝ} {ηc tc ηcPrev tcPrev : Fin K → ℝ} {k : Fin K}
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t) (hβ : ∀ m : Fin M, 0 ≤ β m k)
    (hγβ : ∀ m : Fin M, γ m k ≤ β m k)
    (hSca : scaCentralizedConstraint Kc Kd β γ μ ηd ηdPrev ηc tc ηcPrev tcPrev k) :
    centralizedConstraintEq12 Kc Kd β γ μ ηd ηc tc k := by
  rw [centralizedConstraintEq12_def]
  rw [scaCentralizedConstraint_def] at hSca
  have hSum1 :
      (∑ t ∈ Kc, uCoeff β γ μ t k * ((tc k + ηc t) ^ 2 - (tc k - ηc t) ^ 2)) ≤
        ∑ t ∈ Kc, uCoeff β γ μ t k *
          ((tc k + ηc t) ^ 2 -
            vDiff tcPrev ηcPrev t k * (2 * vDiff tc ηc t k - vDiff tcPrev ηcPrev t k)) := by
    refine sum_le_sum fun t ht ↦ ?_
    have hu : 0 ≤ uCoeff β γ μ t k := uCoeff_nonneg (fun m ↦ hμ m t ht) hγβ
    have hv : vDiff tcPrev ηcPrev t k * (2 * vDiff tc ηc t k - vDiff tcPrev ηcPrev t k) ≤
        (tc k - ηc t) ^ 2 := by
      simpa [vDiff] using sq_ge_firstOrderApprox (tc k - ηc t) (tcPrev k - ηcPrev t)
    exact mul_le_mul_of_nonneg_left (by linarith) hu
  have hSum2 :
      (∑ t ∈ Kd, ∑ m : Fin M, β m k * ((tc k + ηd m t) ^ 2 - (tc k - ηd m t) ^ 2)) ≤
        ∑ t ∈ Kd, ∑ m : Fin M, β m k *
          ((tc k + ηd m t) ^ 2 -
            zDiff tcPrev ηdPrev m t k * (2 * zDiff tc ηd m t k - zDiff tcPrev ηdPrev m t k)) := by
    refine sum_le_sum fun t _ ↦ sum_le_sum fun m _ ↦ ?_
    have hz : zDiff tcPrev ηdPrev m t k * (2 * zDiff tc ηd m t k - zDiff tcPrev ηdPrev m t k) ≤
        (tc k - ηd m t) ^ 2 := by
      simpa [zDiff] using sq_ge_firstOrderApprox (tc k - ηd m t) (tcPrev k - ηdPrev m t)
    exact mul_le_mul_of_nonneg_left (by linarith) (hβ m)
  linarith

/-- Any point satisfying the SCA centralized constraint satisfies the exact centralized SINR
inequality $t_k^{\mathrm{c}} \le \mathrm{SINR}_k^{\mathrm{c}}$. -/
theorem scaCentralizedConstraint_implies_sinrCentralized_ge {M K : ℕ} (Kc Kd : Finset (Fin K))
    {β γ μ ηd ηdPrev : Fin M → Fin K → ℝ} {ηc tc ηcPrev tcPrev : Fin K → ℝ} {k : Fin K}
    (hηc : ∀ t ∈ Kc, 0 ≤ ηc t) (hηd : ∀ m : Fin M, ∀ t ∈ Kd, 0 ≤ ηd m t)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t) (hβ : ∀ m : Fin M, 0 ≤ β m k)
    (hγβ : ∀ m : Fin M, γ m k ≤ β m k)
    (hSca : scaCentralizedConstraint Kc Kd β γ μ ηd ηdPrev ηc tc ηcPrev tcPrev k) :
    tc k ≤ sinrCentralized Kc Kd β γ μ ηd ηc k := by
  rw [sinrCentralized_ge_iff_eq11 Kc Kd hηc hηd hμ hβ hγβ, centralizedConstraintEq11_iff_eq12]
  exact scaCentralizedConstraint_implies_eq12 Kc Kd hμ hβ hγβ hSca

/-- At the expansion iterate $(\eta^{\mathrm{c},(n)}, t^{\mathrm{c},(n)}, \eta^{\mathrm{d},(n)}) =
(\eta^{\mathrm{c}}, t^{\mathrm{c}}, \eta^{\mathrm{d}})$, the SCA centralized constraint is
equivalent to `centralizedConstraintEq12`. -/
theorem scaCentralizedConstraint_self_iff_eq12 {M K : ℕ} (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc tc : Fin K → ℝ) (k : Fin K) :
    scaCentralizedConstraint Kc Kd β γ μ ηd ηd ηc tc ηc tc k ↔
      centralizedConstraintEq12 Kc Kd β γ μ ηd ηc tc k := by
  rw [scaCentralizedConstraint_def, centralizedConstraintEq12_def]
  simp only [sq_eq_firstOrderApprox_self, vDiff_def, zDiff_def]

/-- At the expansion iterate $(\eta^{\mathrm{c},(n)}, t^{\mathrm{c},(n)}, \eta^{\mathrm{d},(n)}) =
(\eta^{\mathrm{c}}, t^{\mathrm{c}}, \eta^{\mathrm{d}})$, the SCA centralized constraint is
equivalent to the exact centralized SINR inequality
$t_k^{\mathrm{c}} \le \mathrm{SINR}_k^{\mathrm{c}}$. -/
theorem scaCentralizedConstraint_self_iff {M K : ℕ} (Kc Kd : Finset (Fin K))
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc tc : Fin K → ℝ} {k : Fin K}
    (hηc : ∀ t ∈ Kc, 0 ≤ ηc t) (hηd : ∀ m : Fin M, ∀ t ∈ Kd, 0 ≤ ηd m t)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t) (hβ : ∀ m : Fin M, 0 ≤ β m k)
    (hγβ : ∀ m : Fin M, γ m k ≤ β m k) :
    scaCentralizedConstraint Kc Kd β γ μ ηd ηd ηc tc ηc tc k ↔
      tc k ≤ sinrCentralized Kc Kd β γ μ ηd ηc k := by
  rw [scaCentralizedConstraint_self_iff_eq12, ← centralizedConstraintEq11_iff_eq12,
    ← sinrCentralized_ge_iff_eq11 Kc Kd hηc hηd hμ hβ hγβ]

/-! ### SCA Convexification of the Distributed SINR Constraint -/

/-- Exact algebraic residual identity for the first-order Taylor expansion of the
quadratic-over-linear function $(x, y) \mapsto x^2 / y$ around $(x_0, y_0)$ with $y \neq 0$ and
$y_0 \neq 0$:
$\frac{x^2}{y} - \frac{x_0}{y_0}\left(2x - \frac{x_0}{y_0}y\right) =
\frac{(x - (x_0 / y_0)y)^2}{y}$. -/
theorem sq_div_sub_linearApprox {x y x₀ y₀ : ℝ} (hy : y ≠ 0) (hy₀ : y₀ ≠ 0) :
    x ^ 2 / y - (x₀ / y₀) * (2 * x - (x₀ / y₀) * y) = (x - (x₀ / y₀) * y) ^ 2 / y := by
  field_simp; ring

/-- First-order convexity lower bound for the quadratic-over-linear function $x^2 / y$ when
$y > 0$ and $y_0 > 0$:
$\frac{x^2}{y} \ge \frac{x_0}{y_0}\left(2x - \frac{x_0}{y_0}y\right)$. -/
theorem sq_div_ge_linearApprox {x y x₀ y₀ : ℝ} (hy : 0 < y) (hy₀ : 0 < y₀) :
    (x₀ / y₀) * (2 * x - (x₀ / y₀) * y) ≤ x ^ 2 / y := by
  have hId := sq_div_sub_linearApprox (x := x) (x₀ := x₀) (ne_of_gt hy) (ne_of_gt hy₀)
  have hNonneg : 0 ≤ (x - (x₀ / y₀) * y) ^ 2 / y := div_nonneg (sq_nonneg _) (le_of_lt hy)
  linarith

/-- The quadratic-over-linear first-order Taylor lower bound is tight at the expansion point
$(x_0, y_0) = (x, y)$ for $y \neq 0$. -/
theorem sq_div_eq_linearApprox_self {x y : ℝ} (hy : y ≠ 0) :
    (x / y) * (2 * x - (x / y) * y) = x ^ 2 / y := by
  field_simp; ring

/-- Linearization coefficient
$q_k^{(n)} = \frac{\sum_{m \in \mathcal{M}} \sqrt{(L - K_{\mathrm{d}})
(\eta_{mk}^{\mathrm{d}})^{(n)} \gamma_{mk}}}{(t_k^{\mathrm{d}})^{(n)}}$ for distributed-group user
$k \in \mathcal{K}_{\mathrm{d}}$ at SCA iteration $(n)$. -/
noncomputable def qIterate {M K : ℕ} (L KdCard : ℕ)
    (γ ηdPrev : Fin M → Fin K → ℝ) (tdPrev : Fin K → ℝ) (k : Fin K) : ℝ :=
  (∑ m : Fin M, Real.sqrt (((L : ℝ) - (KdCard : ℝ)) * ηdPrev m k * γ m k)) / tdPrev k

theorem qIterate_def {M K : ℕ} (L KdCard : ℕ)
    (γ ηdPrev : Fin M → Fin K → ℝ) (tdPrev : Fin K → ℝ) (k : Fin K) :
    qIterate L KdCard γ ηdPrev tdPrev k =
      (∑ m : Fin M, Real.sqrt (((L : ℝ) - (KdCard : ℝ)) * ηdPrev m k * γ m k)) / tdPrev k := by rfl

theorem qIterate_nonneg {M K : ℕ} (L KdCard : ℕ)
    (γ ηdPrev : Fin M → Fin K → ℝ) {tdPrev : Fin K → ℝ} {k : Fin K} (htdPrev : 0 ≤ tdPrev k) :
    0 ≤ qIterate L KdCard γ ηdPrev tdPrev k := by
  rw [qIterate_def]; exact div_nonneg (sum_nonneg fun m _ ↦ Real.sqrt_nonneg _) htdPrev

/-- Concave lower bound on the distributed signal-gain quotient
$\frac{(\sum_{m \in \mathcal{M}} \sqrt{(L - K_{\mathrm{d}})\eta_{mk}^{\mathrm{d}}\gamma_{mk}})^2}
{t_k^{\mathrm{d}}}$ obtained by linearizing $x^2/y$ around the previous iterate
$((\eta_{mk}^{\mathrm{d}})^{(n)}, (t_k^{\mathrm{d}})^{(n)})$. -/
theorem distributed_quotient_ge_qIterate_bound {M K : ℕ} (L KdCard : ℕ)
    (γ ηd ηdPrev : Fin M → Fin K → ℝ) (td tdPrev : Fin K → ℝ) (k : Fin K)
    (htd : 0 < td k) (htdPrev : 0 < tdPrev k) :
    qIterate L KdCard γ ηdPrev tdPrev k *
        (2 * (∑ m : Fin M, Real.sqrt (((L : ℝ) - (KdCard : ℝ)) * ηd m k * γ m k)) -
          qIterate L KdCard γ ηdPrev tdPrev k * td k) ≤
      (∑ m : Fin M, Real.sqrt (((L : ℝ) - (KdCard : ℝ)) * ηd m k * γ m k)) ^ 2 / td k := by
  rw [qIterate_def]; exact sq_div_ge_linearApprox htd htdPrev

/-- Factoring $(L - K_{\mathrm{d}})$ out of the squared sum of square roots recovers the distributed
SINR numerator `sinrDistributedNum` whenever $K_{\mathrm{d}} \le L$. -/
theorem sum_sqrt_sub_mul_sq_eq_sinrDistributedNum {M K : ℕ} {L KdCard : ℕ} (hLKd : KdCard ≤ L)
    (γ ηd : Fin M → Fin K → ℝ) (k : Fin K) :
    (∑ m : Fin M, Real.sqrt (((L : ℝ) - (KdCard : ℝ)) * ηd m k * γ m k)) ^ 2 =
      sinrDistributedNum L KdCard γ ηd k := by
  have hSub : 0 ≤ (L : ℝ) - (KdCard : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hLKd)
  have hFactor :
      (∑ m : Fin M, Real.sqrt (((L : ℝ) - (KdCard : ℝ)) * ηd m k * γ m k)) =
        Real.sqrt ((L : ℝ) - (KdCard : ℝ)) * ∑ m : Fin M, Real.sqrt (ηd m k * γ m k) := by
    rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_; rw [mul_assoc, Real.sqrt_mul hSub]
  rw [hFactor, mul_pow, Real.sq_sqrt hSub, sinrDistributedNum_def]

/-- Convexified SCA distributed SINR constraint at iteration $(n)$ for user
$k \in \mathcal{K}_{\mathrm{d}}$. -/
def scaDistributedConstraint {M K : ℕ} (L : ℕ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd ηdPrev : Fin M → Fin K → ℝ) (ηc td tdPrev : Fin K → ℝ) (k : Fin K) : Prop :=
  sinrDistributedDenom Kc Kd β γ μ ηd ηc k ≤
    qIterate L Kd.card γ ηdPrev tdPrev k *
      (2 * (∑ m : Fin M, Real.sqrt (((L : ℝ) - (Kd.card : ℝ)) * ηd m k * γ m k)) -
        qIterate L Kd.card γ ηdPrev tdPrev k * td k)

theorem scaDistributedConstraint_def {M K : ℕ} (L : ℕ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd ηdPrev : Fin M → Fin K → ℝ) (ηc td tdPrev : Fin K → ℝ) (k : Fin K) :
    scaDistributedConstraint L Kc Kd β γ μ ηd ηdPrev ηc td tdPrev k ↔
      sinrDistributedDenom Kc Kd β γ μ ηd ηc k ≤
        qIterate L Kd.card γ ηdPrev tdPrev k *
          (2 * (∑ m : Fin M, Real.sqrt (((L : ℝ) - (Kd.card : ℝ)) * ηd m k * γ m k)) -
            qIterate L Kd.card γ ηdPrev tdPrev k * td k) := by rfl

private theorem pos_of_pos_le_spectralEfficiency {τu τ S t : ℝ}
    (ht0 : 0 ≤ t) (hS : 0 < S) (hLe : S ≤ spectralEfficiency τu τ t) : 0 < t := by
  by_contra hLe0
  have htEq : t = 0 := le_antisymm (not_lt.mp hLe0) ht0
  rw [htEq, spectralEfficiency_zero_sinr] at hLe
  linarith

/-- Inner-approximation soundness of `scaDistributedConstraint`: any point satisfying the convex
surrogate constraint satisfies the exact distributed SINR inequality
$t_k^{\mathrm{d}} \le \mathrm{SINR}_k^{\mathrm{d}}$. -/
theorem scaDistributedConstraint_implies_sinrDistributed_ge {M K : ℕ} {L : ℕ}
    (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ ηd ηdPrev : Fin M → Fin K → ℝ} {ηc td tdPrev : Fin K → ℝ} {k : Fin K}
    (htd : 0 < td k) (htdPrev : 0 < tdPrev k)
    (hηc : ∀ t ∈ Kc, 0 ≤ ηc t) (hηd : ∀ m : Fin M, ∀ t ∈ Kd, 0 ≤ ηd m t)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hγ : ∀ m : Fin M, 0 ≤ γ m k) (hγβ : ∀ m : Fin M, γ m k ≤ β m k)
    (hSca : scaDistributedConstraint L Kc Kd β γ μ ηd ηdPrev ηc td tdPrev k) :
    td k ≤ sinrDistributed L Kc Kd β γ μ ηd ηc k := by
  have hβ : ∀ m : Fin M, 0 ≤ β m k := fun m ↦ le_trans (hγ m) (hγβ m)
  have hDenomPos := sinrDistributedDenom_pos Kc Kd hηc hηd hμ hβ hγβ
  have hQuotBound :=
    distributed_quotient_ge_qIterate_bound L Kd.card γ ηd ηdPrev td tdPrev k htd htdPrev
  rw [sum_sqrt_sub_mul_sq_eq_sinrDistributedNum hLKd γ ηd k] at hQuotBound
  rw [scaDistributedConstraint_def] at hSca
  have hDenomLe := le_trans hSca hQuotBound
  rw [sinrDistributed_def, le_div_iff₀ hDenomPos, mul_comm, ← le_div_iff₀ htd]
  exact hDenomLe

/-- At the expansion iterate $(\eta^{\mathrm{d},(n)}, t^{\mathrm{d},(n)}) =
(\eta^{\mathrm{d}}, t^{\mathrm{d}})$ with $t_k^{\mathrm{d}} > 0$, the SCA distributed constraint is
equivalent to the exact distributed SINR inequality
$t_k^{\mathrm{d}} \le \mathrm{SINR}_k^{\mathrm{d}}$. -/
theorem scaDistributedConstraint_self_iff {M K : ℕ} {L : ℕ}
    (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc td : Fin K → ℝ} {k : Fin K} (htd : 0 < td k)
    (hηc : ∀ t ∈ Kc, 0 ≤ ηc t) (hηd : ∀ m : Fin M, ∀ t ∈ Kd, 0 ≤ ηd m t)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hγ : ∀ m : Fin M, 0 ≤ γ m k) (hγβ : ∀ m : Fin M, γ m k ≤ β m k) :
    scaDistributedConstraint L Kc Kd β γ μ ηd ηd ηc td td k ↔
      td k ≤ sinrDistributed L Kc Kd β γ μ ηd ηc k := by
  have hβ : ∀ m : Fin M, 0 ≤ β m k := fun m ↦ le_trans (hγ m) (hγβ m)
  have hDenomPos := sinrDistributedDenom_pos Kc Kd hηc hηd hμ hβ hγβ
  rw [scaDistributedConstraint_def, qIterate_def, sq_div_eq_linearApprox_self (ne_of_gt htd),
    sum_sqrt_sub_mul_sq_eq_sinrDistributedNum hLKd γ ηd k,
    sinrDistributed_def, le_div_iff₀ htd, le_div_iff₀ hDenomPos, mul_comm]

/-! ### Approximate Convex Subproblem P.3, Iterative Monotonicity, and Non-Vacuity -/

/-- Printed feasibility predicate for the approximate convex subproblem at SCA iteration $(n)$
centered at the previous iterate
$(\eta^{\mathrm{c},(n)}, \eta^{\mathrm{d},(n)}, t^{\mathrm{c},(n)}, t^{\mathrm{d},(n)})$. -/
def P3PrintedFeasible {M K : ℕ} (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd ηdPrev : Fin M → Fin K → ℝ)
    (ηc Sc Sd tc td ηcPrev tcPrev tdPrev : Fin K → ℝ) : Prop :=
  (∀ k ∈ Kc, 0 ≤ ηc k) ∧ (∀ m : Fin M, ∀ k ∈ Kd, 0 ≤ ηd m k) ∧
    (∀ k ∈ Kc, 0 ≤ tc k) ∧ (∀ k ∈ Kd, 0 ≤ td k) ∧
    (∀ k ∈ Kc, scaCentralizedConstraint Kc Kd β γ μ ηd ηdPrev ηc tc ηcPrev tcPrev k) ∧
    (∀ k ∈ Kd, scaDistributedConstraint L Kc Kd β γ μ ηd ηdPrev ηc td tdPrev k) ∧
    (∀ k ∈ Kc, Sc k ≤ Real.logb 2 (1 + tc k)) ∧ (∀ k ∈ Kd, Sd k ≤ Real.logb 2 (1 + td k)) ∧
    (∀ m : Fin M, (∑ k ∈ Kc, ηc k * μ m k) + (∑ k ∈ Kd, ηd m k) ≤ ρ)

theorem p3PrintedFeasible_def {M K : ℕ} (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd ηdPrev : Fin M → Fin K → ℝ)
    (ηc Sc Sd tc td ηcPrev tcPrev tdPrev : Fin K → ℝ) :
    P3PrintedFeasible L ρ Kc Kd β γ μ ηd ηdPrev ηc Sc Sd tc td ηcPrev tcPrev tdPrev ↔
      (∀ k ∈ Kc, 0 ≤ ηc k) ∧ (∀ m : Fin M, ∀ k ∈ Kd, 0 ≤ ηd m k) ∧
        (∀ k ∈ Kc, 0 ≤ tc k) ∧ (∀ k ∈ Kd, 0 ≤ td k) ∧
        (∀ k ∈ Kc, scaCentralizedConstraint Kc Kd β γ μ ηd ηdPrev ηc tc ηcPrev tcPrev k) ∧
        (∀ k ∈ Kd, scaDistributedConstraint L Kc Kd β γ μ ηd ηdPrev ηc td tdPrev k) ∧
        (∀ k ∈ Kc, Sc k ≤ Real.logb 2 (1 + tc k)) ∧ (∀ k ∈ Kd, Sd k ≤ Real.logb 2 (1 + td k)) ∧
        (∀ m : Fin M, (∑ k ∈ Kc, ηc k * μ m k) + (∑ k ∈ Kd, ηd m k) ≤ ρ) := by rfl

/-- Repaired feasibility predicate for the approximate convex subproblem at SCA iteration $(n)$
centered at the previous iterate
$(\eta^{\mathrm{c},(n)}, \eta^{\mathrm{d},(n)}, t^{\mathrm{c},(n)}, t^{\mathrm{d},(n)})$. -/
def P3RepairedFeasible {M K : ℕ} (τu τ : ℝ) (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd ηdPrev : Fin M → Fin K → ℝ)
    (ηc Sc Sd tc td ηcPrev tcPrev tdPrev : Fin K → ℝ) : Prop :=
  (∀ k ∈ Kc, 0 ≤ ηc k) ∧ (∀ m : Fin M, ∀ k ∈ Kd, 0 ≤ ηd m k) ∧
    (∀ k ∈ Kc, 0 ≤ tc k) ∧ (∀ k ∈ Kd, 0 ≤ td k) ∧
    (∀ k ∈ Kc, scaCentralizedConstraint Kc Kd β γ μ ηd ηdPrev ηc tc ηcPrev tcPrev k) ∧
    (∀ k ∈ Kd, scaDistributedConstraint L Kc Kd β γ μ ηd ηdPrev ηc td tdPrev k) ∧
    (∀ k ∈ Kc, Sc k ≤ spectralEfficiency τu τ (tc k)) ∧
    (∀ k ∈ Kd, Sd k ≤ spectralEfficiency τu τ (td k)) ∧
    (∀ m : Fin M, (∑ k ∈ Kc, ηc k * μ m k) + (∑ k ∈ Kd, ηd m k) ≤ ρ)

theorem p3RepairedFeasible_def {M K : ℕ} (τu τ : ℝ) (L : ℕ) (ρ : ℝ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd ηdPrev : Fin M → Fin K → ℝ)
    (ηc Sc Sd tc td ηcPrev tcPrev tdPrev : Fin K → ℝ) :
    P3RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηdPrev ηc Sc Sd tc td ηcPrev tcPrev tdPrev ↔
      (∀ k ∈ Kc, 0 ≤ ηc k) ∧ (∀ m : Fin M, ∀ k ∈ Kd, 0 ≤ ηd m k) ∧
        (∀ k ∈ Kc, 0 ≤ tc k) ∧ (∀ k ∈ Kd, 0 ≤ td k) ∧
        (∀ k ∈ Kc, scaCentralizedConstraint Kc Kd β γ μ ηd ηdPrev ηc tc ηcPrev tcPrev k) ∧
        (∀ k ∈ Kd, scaDistributedConstraint L Kc Kd β γ μ ηd ηdPrev ηc td tdPrev k) ∧
        (∀ k ∈ Kc, Sc k ≤ spectralEfficiency τu τ (tc k)) ∧
        (∀ k ∈ Kd, Sd k ≤ spectralEfficiency τu τ (td k)) ∧
        (∀ m : Fin M, (∑ k ∈ Kc, ηc k * μ m k) + (∑ k ∈ Kd, ηd m k) ≤ ρ) := by rfl

/-- Whenever the distributed QoS targets $\mathcal{S}_k^{\mathrm{d}}$ are strictly positive,
every feasible point of `P2RepairedFeasible` automatically satisfies $t_k^{\mathrm{d}} > 0$ for all
$k \in \mathcal{K}_{\mathrm{d}}$. -/
theorem td_pos_of_p2RepairedFeasible {M K : ℕ} {τu τ : ℝ} {L : ℕ} {ρ : ℝ}
    {Kc Kd : Finset (Fin K)} {β γ μ ηd : Fin M → Fin K → ℝ} {ηc Sc Sd tc td : Fin K → ℝ}
    (hSd : ∀ k ∈ Kd, 0 < Sd k)
    (hP2 : P2RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td) :
    ∀ k ∈ Kd, 0 < td k := by
  rw [p2RepairedFeasible_def] at hP2
  rcases hP2 with ⟨_, _, _, htd0, _, _, _, hQoS, _⟩
  exact fun k hk ↦ pos_of_pos_le_spectralEfficiency (htd0 k hk) (hSd k hk) (hQoS k hk)

/-- Whenever the distributed QoS targets $\mathcal{S}_k^{\mathrm{d}}$ are strictly positive,
every feasible point of `P3RepairedFeasible` automatically satisfies $t_k^{\mathrm{d}} > 0$ for all
$k \in \mathcal{K}_{\mathrm{d}}$. -/
theorem td_pos_of_p3RepairedFeasible {M K : ℕ} {τu τ : ℝ} {L : ℕ} {ρ : ℝ}
    {Kc Kd : Finset (Fin K)} {β γ μ ηd ηdPrev : Fin M → Fin K → ℝ}
    {ηc Sc Sd tc td ηcPrev tcPrev tdPrev : Fin K → ℝ}
    (hSd : ∀ k ∈ Kd, 0 < Sd k)
    (hP3 : P3RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηdPrev ηc Sc Sd tc td ηcPrev tcPrev tdPrev) :
    ∀ k ∈ Kd, 0 < td k := by
  rw [p3RepairedFeasible_def] at hP3
  rcases hP3 with ⟨_, _, _, htd0, _, _, _, hQoS, _⟩
  exact fun k hk ↦ pos_of_pos_le_spectralEfficiency (htd0 k hk) (hSd k hk) (hQoS k hk)

/-- Every feasible point of the approximate convex problem `P3PrintedFeasible` (with positive
distributed slack variables) is feasible for `P2PrintedFeasible`. -/
theorem p3PrintedFeasible_implies_p2PrintedFeasible {M K : ℕ} {L : ℕ} (ρ : ℝ)
    (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ ηd ηdPrev : Fin M → Fin K → ℝ} {ηc Sc Sd tc td ηcPrev tcPrev tdPrev : Fin K → ℝ}
    (htd : ∀ k ∈ Kd, 0 < td k) (htdPrev : ∀ k ∈ Kd, 0 < tdPrev k)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hγ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ γ m k) (hγβ : ∀ m : Fin M, ∀ k : Fin K, γ m k ≤ β m k)
    (hP3 : P3PrintedFeasible L ρ Kc Kd β γ μ ηd ηdPrev ηc Sc Sd tc td ηcPrev tcPrev tdPrev) :
    P2PrintedFeasible L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td := by
  rcases hP3 with ⟨hηc, hηd, htc0, htd0, hScaC, hScaD, hSc, hSd, hPow⟩
  have hβ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ β m k := fun m k ↦ le_trans (hγ m k) (hγβ m k)
  refine ⟨hηc, hηd, htc0, htd0, fun k hk ↦ ?_, fun k hk ↦ ?_, hSc, hSd, hPow⟩
  · exact scaCentralizedConstraint_implies_sinrCentralized_ge Kc Kd hηc hηd hμ
      (fun m ↦ hβ m k) (fun m ↦ hγβ m k) (hScaC k hk)
  · exact scaDistributedConstraint_implies_sinrDistributed_ge Kc Kd hLKd
      (htd k hk) (htdPrev k hk) hηc hηd hμ (fun m ↦ hγ m k) (fun m ↦ hγβ m k) (hScaD k hk)

/-- Every feasible point of the approximate convex problem `P3RepairedFeasible` (with positive
distributed slack variables) is feasible for `P2RepairedFeasible`. -/
theorem p3RepairedFeasible_implies_p2RepairedFeasible {M K : ℕ} (τu τ : ℝ) {L : ℕ} (ρ : ℝ)
    (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ ηd ηdPrev : Fin M → Fin K → ℝ} {ηc Sc Sd tc td ηcPrev tcPrev tdPrev : Fin K → ℝ}
    (htd : ∀ k ∈ Kd, 0 < td k) (htdPrev : ∀ k ∈ Kd, 0 < tdPrev k)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hγ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ γ m k) (hγβ : ∀ m : Fin M, ∀ k : Fin K, γ m k ≤ β m k)
    (hP3 : P3RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηdPrev ηc Sc Sd tc td ηcPrev tcPrev tdPrev) :
    P2RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td := by
  rcases hP3 with ⟨hηc, hηd, htc0, htd0, hScaC, hScaD, hSc, hSd, hPow⟩
  have hβ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ β m k := fun m k ↦ le_trans (hγ m k) (hγβ m k)
  refine ⟨hηc, hηd, htc0, htd0, fun k hk ↦ ?_, fun k hk ↦ ?_, hSc, hSd, hPow⟩
  · exact scaCentralizedConstraint_implies_sinrCentralized_ge Kc Kd hηc hηd hμ
      (fun m ↦ hβ m k) (fun m ↦ hγβ m k) (hScaC k hk)
  · exact scaDistributedConstraint_implies_sinrDistributed_ge Kc Kd hLKd
      (htd k hk) (htdPrev k hk) hηc hηd hμ (fun m ↦ hγ m k) (fun m ↦ hγβ m k) (hScaD k hk)

/-- Every feasible point of `P3RepairedFeasible` (with positive distributed slack variables) induces
a feasible power allocation $(\eta^{\mathrm{c}}, \eta^{\mathrm{d}})$ for `P1Feasible`. -/
theorem p3RepairedFeasible_implies_p1Feasible {M K : ℕ} {τu τ : ℝ} (hτuτ : τu ≤ τ) (hτ : 0 < τ)
    {L : ℕ} (ρ : ℝ) (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ ηd ηdPrev : Fin M → Fin K → ℝ} {ηc Sc Sd tc td ηcPrev tcPrev tdPrev : Fin K → ℝ}
    (htd : ∀ k ∈ Kd, 0 < td k) (htdPrev : ∀ k ∈ Kd, 0 < tdPrev k)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hγ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ γ m k) (hγβ : ∀ m : Fin M, ∀ k : Fin K, γ m k ≤ β m k)
    (hP3 : P3RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηdPrev ηc Sc Sd tc td ηcPrev tcPrev tdPrev) :
    P1Feasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd :=
  p2RepairedFeasible_implies_p1Feasible hτuτ hτ L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td
    (p3RepairedFeasible_implies_p2RepairedFeasible τu τ ρ Kc Kd hLKd htd htdPrev hμ hγ hγβ hP3)

/-- Every point $(\eta^{\mathrm{c}}, \eta^{\mathrm{d}}, t^{\mathrm{c}}, t^{\mathrm{d}})$ satisfying
`P2RepairedFeasible` with $t_k^{\mathrm{d}} > 0$ for $k \in \mathcal{K}_{\mathrm{d}}$ is feasible
for the approximate convex subproblem `P3RepairedFeasible` centered at itself. -/
theorem p2RepairedFeasible_implies_p3RepairedFeasible_self {M K : ℕ} (τu τ : ℝ) {L : ℕ} (ρ : ℝ)
    (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc Sc Sd tc td : Fin K → ℝ}
    (htd : ∀ k ∈ Kd, 0 < td k) (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hγ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ γ m k) (hγβ : ∀ m : Fin M, ∀ k : Fin K, γ m k ≤ β m k)
    (hP2 : P2RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td) :
    P3RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηd ηc Sc Sd tc td ηc tc td := by
  rcases hP2 with ⟨hηc, hηd, htc0, htd0, htcSinr, htdSinr, hSc, hSd, hPow⟩
  have hβ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ β m k := fun m k ↦ le_trans (hγ m k) (hγβ m k)
  refine ⟨hηc, hηd, htc0, htd0, fun k hk ↦ ?_, fun k hk ↦ ?_, hSc, hSd, hPow⟩
  · rw [scaCentralizedConstraint_self_iff Kc Kd hηc hηd hμ (fun m ↦ hβ m k) (fun m ↦ hγβ m k)]
    exact htcSinr k hk
  · rw [scaDistributedConstraint_self_iff Kc Kd hLKd (htd k hk) hηc hηd hμ
      (fun m ↦ hγ m k) (fun m ↦ hγβ m k)]
    exact htdSinr k hk

/-- Every point $(\eta^{\mathrm{c}}, \eta^{\mathrm{d}}, t^{\mathrm{c}}, t^{\mathrm{d}})$ satisfying
`P2PrintedFeasible` with $t_k^{\mathrm{d}} > 0$ for $k \in \mathcal{K}_{\mathrm{d}}$ is feasible
for `P3PrintedFeasible` centered at itself. -/
theorem p2PrintedFeasible_implies_p3PrintedFeasible_self {M K : ℕ} {L : ℕ} (ρ : ℝ)
    (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc Sc Sd tc td : Fin K → ℝ}
    (htd : ∀ k ∈ Kd, 0 < td k) (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hγ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ γ m k) (hγβ : ∀ m : Fin M, ∀ k : Fin K, γ m k ≤ β m k)
    (hP2 : P2PrintedFeasible L ρ Kc Kd β γ μ ηd ηc Sc Sd tc td) :
    P3PrintedFeasible L ρ Kc Kd β γ μ ηd ηd ηc Sc Sd tc td ηc tc td := by
  rcases hP2 with ⟨hηc, hηd, htc0, htd0, htcSinr, htdSinr, hSc, hSd, hPow⟩
  have hβ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ β m k := fun m k ↦ le_trans (hγ m k) (hγβ m k)
  refine ⟨hηc, hηd, htc0, htd0, fun k hk ↦ ?_, fun k hk ↦ ?_, hSc, hSd, hPow⟩
  · rw [scaCentralizedConstraint_self_iff Kc Kd hηc hηd hμ (fun m ↦ hβ m k) (fun m ↦ hγβ m k)]
    exact htcSinr k hk
  · rw [scaDistributedConstraint_self_iff Kc Kd hLKd (htd k hk) hηc hηd hμ
      (fun m ↦ hγ m k) (fun m ↦ hγβ m k)]
    exact htdSinr k hk

/-- Monotonicity and feasibility of successive convex approximation (SCA) iterations: if the current
iterate $(\eta^{\mathrm{c},(n)}, \eta^{\mathrm{d},(n)}, t^{\mathrm{c},(n)}, t^{\mathrm{d},(n)})$ is
feasible for `P2RepairedFeasible` (with $t_k^{\mathrm{d},(n)} > 0$) and the next iterate
$(\eta^{\mathrm{c},(n+1)}, \eta^{\mathrm{d},(n+1)}, t^{\mathrm{c},(n+1)}, t^{\mathrm{d},(n+1)})$ is
an optimal (or non-decreasing) feasible solution of `P3RepairedFeasible` centered at the current
iterate, then the next iterate is feasible for `P2RepairedFeasible` and `P1Feasible`, improves the
logarithmic-sum slack objective, and lower-bounds the true sum spectral efficiency at iteration
$(n+1)$. -/
theorem sca_iteration_monotonicity {M K : ℕ} {τu τ : ℝ} (hτuτ : τu ≤ τ) (hτ : 0 < τ)
    {L : ℕ} (ρ : ℝ) (Kc Kd : Finset (Fin K)) (hLKd : Kd.card ≤ L)
    {β γ μ ηdPrev ηdNext : Fin M → Fin K → ℝ}
    {ηcPrev tcPrev tdPrev ηcNext tcNext tdNext Sc Sd : Fin K → ℝ}
    (htdPrev : ∀ k ∈ Kd, 0 < tdPrev k) (htdNext : ∀ k ∈ Kd, 0 < tdNext k)
    (hμ : ∀ m : Fin M, ∀ t ∈ Kc, 0 ≤ μ m t)
    (hγ : ∀ m : Fin M, ∀ k : Fin K, 0 ≤ γ m k) (hγβ : ∀ m : Fin M, ∀ k : Fin K, γ m k ≤ β m k)
    (hPrevP2 : P2RepairedFeasible τu τ L ρ Kc Kd β γ μ ηdPrev ηcPrev Sc Sd tcPrev tdPrev)
    (hNextP3 : P3RepairedFeasible τu τ L ρ Kc Kd β γ μ ηdNext ηdPrev
      ηcNext Sc Sd tcNext tdNext ηcPrev tcPrev tdPrev)
    (hNextOpt : ∀ (ηd : Fin M → Fin K → ℝ) (ηc tc td : Fin K → ℝ),
      P3RepairedFeasible τu τ L ρ Kc Kd β γ μ ηd ηdPrev
        ηc Sc Sd tc td ηcPrev tcPrev tdPrev →
        p2LogSumObjective τu τ Kc Kd tc td ≤ p2LogSumObjective τu τ Kc Kd tcNext tdNext) :
    P2RepairedFeasible τu τ L ρ Kc Kd β γ μ ηdNext ηcNext Sc Sd tcNext tdNext ∧
      P1Feasible τu τ L ρ Kc Kd β γ μ ηdNext ηcNext Sc Sd ∧
      p2LogSumObjective τu τ Kc Kd tcPrev tdPrev ≤
        p2LogSumObjective τu τ Kc Kd tcNext tdNext ∧
      p2LogSumObjective τu τ Kc Kd tcNext tdNext ≤
        sumSpectralEfficiency τu τ L Kc Kd β γ μ ηdNext ηcNext := by
  have hPrevP3 :=
    p2RepairedFeasible_implies_p3RepairedFeasible_self τu τ ρ Kc Kd hLKd htdPrev hμ hγ hγβ hPrevP2
  have hNextP2 :=
    p3RepairedFeasible_implies_p2RepairedFeasible τu τ ρ Kc Kd hLKd htdNext htdPrev hμ hγ hγβ
      hNextP3
  have hNextP1 :=
    p2RepairedFeasible_implies_p1Feasible hτuτ hτ L ρ Kc Kd β γ μ ηdNext ηcNext Sc Sd
      tcNext tdNext hNextP2
  exact ⟨hNextP2, hNextP1, hNextOpt ηdPrev ηcPrev tcPrev tdPrev hPrevP3,
    p2RepairedFeasible_sumSpectralEfficiency_ge hτuτ hτ L ρ Kc Kd β γ μ ηdNext ηcNext Sc Sd
      tcNext tdNext hNextP2⟩

/-- Explicit intended-domain joint non-vacuity witness for a multi-AP hybrid CF-mMIMO system
($M = 2, K = 2, L = 2$, disjoint nonempty user groups $\mathcal{K}_{\mathrm{c}} = \{0\}$ and
$\mathcal{K}_{\mathrm{d}} = \{1\}$ partitioning all users, $\tau_{\mathrm{u}} = 2 < \tau = 2000$,
pilot power $\rho_{\mathrm{u}} = 1$, positive large-scale fading $\beta_{mk} = 1 > 0$, MMSE channel
estimation variance $\gamma_{mk} = \mathrm{mmseVar}(\tau_{\mathrm{u}}, \rho_{\mathrm{u}},
\beta_{mk}) = 2/3 \in (0, \beta_{mk})$, centralized precoding norm $\mu_{mk} = 1/2 > 0$, positive
power allocations $\eta_k^{\mathrm{c}} = 1 > 0$ and $\eta_{mk}^{\mathrm{d}} = 2/3 > 0$, positive
tight slack variables $t_0^{\mathrm{c}} = 3/8 > 0$ and $t_1^{\mathrm{d}} = 8/11 > 0$, positive QoS
thresholds $\mathcal{S}_k^{\mathrm{c}} > 0$ and $\mathcal{S}_k^{\mathrm{d}} > 0$, and power budget
$\rho = 2 > 0$) simultaneously satisfying `P1Feasible`, `P2PrintedFeasible`, `P2RepairedFeasible`,
`P3PrintedFeasible`, and `P3RepairedFeasible` with strictly positive sum spectral efficiency. -/
theorem intendedDomain_hybrid_system_nonvacuous :
    ∃ (τu τ ρu ρ : ℝ) (Kc Kd : Finset (Fin 2)) (β γ μ ηd : Fin 2 → Fin 2 → ℝ)
      (ηc Sc Sd tc td : Fin 2 → ℝ),
      (2 : ℝ) ≤ τu ∧ τu < τ ∧ 0 < ρu ∧ 0 < ρ ∧
      Kc.Nonempty ∧ Kd.Nonempty ∧ Disjoint Kc Kd ∧ Kc ∪ Kd = univ ∧ Kd.card < 2 ∧
      (∀ m k, 0 < β m k) ∧ (∀ m k, γ m k = mmseVar τu ρu (β m k)) ∧
      (∀ m k, 0 < γ m k ∧ γ m k < β m k) ∧ (∀ m k, 0 < μ m k) ∧
      (∀ k ∈ Kc, 0 < ηc k ∧ 0 < tc k ∧ 0 < Sc k) ∧
      (∀ m, ∀ k ∈ Kd, 0 < ηd m k ∧ 0 < td k ∧ 0 < Sd k) ∧
      P1Feasible τu τ 2 ρ Kc Kd β γ μ ηd ηc Sc Sd ∧
      P2PrintedFeasible 2 ρ Kc Kd β γ μ ηd ηc Sc Sd tc td ∧
      P2RepairedFeasible τu τ 2 ρ Kc Kd β γ μ ηd ηc Sc Sd tc td ∧
      P3PrintedFeasible 2 ρ Kc Kd β γ μ ηd ηd ηc Sc Sd tc td ηc tc td ∧
      P3RepairedFeasible τu τ 2 ρ Kc Kd β γ μ ηd ηd ηc Sc Sd tc td ηc tc td ∧
      0 < sumSpectralEfficiency τu τ 2 Kc Kd β γ μ ηd ηc := by
  let τu : ℝ := 2; let τ : ℝ := 2000; let ρu : ℝ := 1; let ρ : ℝ := 2
  let Kc : Finset (Fin 2) := {0}; let Kd : Finset (Fin 2) := {1}
  let β : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1; let γ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2 / 3
  let μ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2; let ηc : Fin 2 → ℝ := fun _ ↦ 1
  let ηd : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2 / 3; let tc : Fin 2 → ℝ := fun _ ↦ 3 / 8
  let td : Fin 2 → ℝ := fun _ ↦ 8 / 11
  let Sc : Fin 2 → ℝ := fun _ ↦ spectralEfficiency τu τ (3 / 8)
  let Sd : Fin 2 → ℝ := fun _ ↦ spectralEfficiency τu τ (8 / 11)
  have hSinrC : sinrCentralized Kc Kd β γ μ ηd ηc 0 = 3 / 8 := by
    rw [sinrCentralized_def, sinrCentralizedDenom_def]
    simp only [Kc, Kd, sum_singleton, Fin.sum_univ_two, β, γ, μ, ηd, ηc]; norm_num
  have hSinrD : sinrDistributed 2 Kc Kd β γ μ ηd ηc 1 = 8 / 11 := by
    rw [sinrDistributed_def, sinrDistributedNum_def, sinrDistributedDenom_def]
    simp only [Kc, Kd, card_singleton, sum_singleton, Fin.sum_univ_two, β, γ, μ, ηd, ηc]
    have hSqrt : Real.sqrt (2 / 3 * (2 / 3)) = 2 / 3 := by
      have hSq : (2 / 3 : ℝ) * (2 / 3) = (2 / 3) ^ 2 := by ring
      rw [hSq, Real.sqrt_sq (by norm_num)]
    rw [hSqrt]; norm_num
  have hScPos : 0 < spectralEfficiency τu τ (3 / 8) := by
    have h0 := spectralEfficiency_strictMono_sinr (τu := τu) (τ := τ) (sinr₁ := 0) (sinr₂ := 3 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [spectralEfficiency_zero_sinr] at h0
  have hSdPos : 0 < spectralEfficiency τu τ (8 / 11) := by
    have h0 := spectralEfficiency_strictMono_sinr (τu := τu) (τ := τ) (sinr₁ := 0) (sinr₂ := 8 / 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [spectralEfficiency_zero_sinr] at h0
  have hP2Rep : P2RepairedFeasible τu τ 2 ρ Kc Kd β γ μ ηd ηc Sc Sd tc td := by
    rw [p2RepairedFeasible_def]
    refine ⟨fun _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
      fun _ _ ↦ by norm_num, ?_, ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, ?_⟩
    · intro k hk; rw [mem_singleton.mp hk, hSinrC]
    · intro k hk; rw [mem_singleton.mp hk, hSinrD]
    · intro m; simp only [Kc, Kd, sum_singleton, ηc, ηd, μ, ρ]; norm_num
  have hP2Print := p2RepairedFeasible_implies_p2PrintedFeasible (by norm_num) (by norm_num)
    2 ρ Kc Kd β γ μ ηd ηc Sc Sd tc td hP2Rep
  have hP1 := p2RepairedFeasible_implies_p1Feasible (by norm_num) (by norm_num)
    2 ρ Kc Kd β γ μ ηd ηc Sc Sd tc td hP2Rep
  have hP3Rep := p2RepairedFeasible_implies_p3RepairedFeasible_self τu τ ρ Kc Kd (by decide)
    (fun _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) hP2Rep
  have hP3Print := p2PrintedFeasible_implies_p3PrintedFeasible_self ρ Kc Kd (by decide)
    (fun _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) hP2Print
  refine ⟨τu, τ, ρu, ρ, Kc, Kd, β, γ, μ, ηd, ηc, Sc, Sd, tc, td,
    by norm_num, by norm_num, by norm_num, by norm_num,
    singleton_nonempty 0, singleton_nonempty 1, by decide, by decide, by decide,
    fun _ _ ↦ by norm_num, ?_, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ ⟨by norm_num, by norm_num, hScPos⟩,
    fun _ _ _ ↦ ⟨by norm_num, by norm_num, hSdPos⟩,
    hP1, hP2Print, hP2Rep, hP3Print, hP3Rep, ?_⟩
  · intro m k; rw [mmseVar_def]; norm_num [τu, ρu, β, γ]
  · rw [sumSpectralEfficiency_def]
    simp only [Kc, Kd, sum_singleton, seCentralized_def, seDistributed_def, hSinrC, hSinrD]
    linarith

attribute [nolint defsWithUnderscore]
  P1Feasible p2PrintedObjective p2ProductObjective p2LogSumObjective P2PrintedFeasible
  P2RepairedFeasible uCoeff centralizedConstraintEq11 centralizedConstraintEq12 vDiff zDiff
  scaCentralizedConstraint qIterate scaDistributedConstraint P3PrintedFeasible P3RepairedFeasible

end Papers.arxiv_2510_12406
