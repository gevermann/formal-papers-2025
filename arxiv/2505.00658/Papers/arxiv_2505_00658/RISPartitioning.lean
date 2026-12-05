module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "RIS
   Partitioning and User Clustering for Resilient Non-Orthogonal Multiple Access UAV Networks",
   arXiv:2505.00658 (v1), https://arxiv.org/abs/2505.00658v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00658.ProblemFormulation

import Mathlib.Tactic

/-!
# Optimal RIS Partitioning and SIC SINR Optimization (`arXiv:2505.00658v1`)

This module formalizes Section V of Mohammed Saif and Shahrokh Valaee, *"RIS Partitioning and User
Clustering for Resilient Non-Orthogonal Multiple Access UAV Networks"* (`arXiv:2505.00658v1`), in
Lean under standard Lean axioms: the ordered NOMA cluster Successive Interference Cancellation
(SIC) SINR model, subproblem $\mathcal{P}^{\mathrm{sum}}_2$ ($\mathrm{C}^2_1, \mathrm{C}^2_2,
\mathrm{C}^2_3$), the closed-form optimal RIS element partitioning vector $\boldsymbol{\alpha}^*$,
its recursive and non-recursive geometric-progression closed forms, 4-UE step-by-step equations,
budget conservation, exact feasibility characterization, strongest-user global SINR dominance,
sum-SINR optimality under threshold-saturated weaker users, and multi-RIS network algebraic
connectivity maximization wired directly into `IsFeasibleJointProblem` and
`jointConnectivityObjective`.

## Main declarations

* `Papers.arxiv_2505_00658.risGainFactor`, `Papers.arxiv_2505_00658.userEffectivePower`,
  `Papers.arxiv_2505_00658.sicInterference`, `Papers.arxiv_2505_00658.sicSINR`: per-user
  effective signal-to-noise power, residual weaker-user SIC interference, and ordered NOMA SIC
  SINR, with exact equivalence to `approxSINR` for the strongest user $u = 0$ and interference-free
  reduction for the weakest user $u = N$.
* `Papers.arxiv_2505_00658.posPart`, `Papers.arxiv_2505_00658.clusterSumSINR`,
  `Papers.arxiv_2505_00658.IsFeasibleRISPartition`: positive-part operator $[x]^+ = \max(x, 0)$,
  cluster sum-SINR objective, and feasibility predicate ($\mathrm{C}^2_1, \mathrm{C}^2_2,
  \mathrm{C}^2_3$) of subproblem $\mathcal{P}^{\mathrm{sum}}_2$.
* `Papers.arxiv_2505_00658.weakerUserOptimalAlphaStep`,
  `Papers.arxiv_2505_00658.optimalRISPartition`: closed-form optimal RIS partitioning vector
  $\boldsymbol{\alpha}^*$, its recursive and non-recursive geometric-progression closed forms,
  4-UE step-by-step equations, budget conservation, threshold saturation, minimal weaker-user
  allocation property, exact subproblem feasibility characterization
  `exists_isFeasibleRISPartition_iff_optimalRISPartition`, strongest-user global SINR dominance,
  sum-SINR optimality under threshold-saturated weaker users, and network algebraic connectivity
  maximization.
* `Papers.arxiv_2505_00658.clusterRISAlpha`, `Papers.arxiv_2505_00658.clusterSICSINR`,
  `Papers.arxiv_2505_00658.isFeasibleJointProblem_of_clusterRISPartitions`,
  `Papers.arxiv_2505_00658.jointConnectivityObjective_le_optimalRISPartitions`: multi-RIS joint
  problem bridges embedding per-cluster `IsFeasibleRISPartition` and `optimalRISPartition` into
  `ConstraintC7`–`ConstraintC9`, `IsFeasibleJointProblem`, and `jointConnectivityObjective`.

## Source correspondence

* Section V (, Subproblem $\mathcal{P}^{\mathrm{sum}}_2$, Proposition 1
  , Equation (22) , lines 728–776): `risGainFactor`,
  `userEffectivePower`, `sicInterference`, `sicSINR`, `sicSINR_zero_eq_approxSINR`,
  `sicInterference_last`, `sicSINR_last`, `posPart`, `clusterSumSINR`, `IsFeasibleRISPartition`,
  `weakerUserOptimalAlphaStep`, `optimalRISPartition`, `optimalRISPartition_of_ne_zero`,
  `optimalRISPartition_zero`, `userEffectivePower_optimalRISPartition_of_ne_zero`,
  `sicSINR_optimalRISPartition_ge_threshold`, `sicSINR_optimalRISPartition_eq_threshold`,
  `optimalRISPartition_eq_zero_of_ge`, `sicInterference_optimalRISPartition_add_one_eq_pow`,
  `optimalRISPartition_closed_form_pow`, `optimalRISPartition_fin4_ue4`,
  `optimalRISPartition_fin4_ue3`, `optimalRISPartition_fin4_ue2`, `optimalRISPartition_fin4_ue1`,
  `sum_optimalRISPartition`, `isFeasibleRISPartition_optimalRISPartition`,
  `exists_isFeasibleRISPartition_iff_optimalRISPartition`,
  `eq_optimalRISPartition_of_weaker_threshold`, `optimalRISPartition_le_of_feasible`,
  `sicSINR_zero_le_optimalRISPartition_of_feasible`,
  `clusterSumSINR_le_optimalRISPartition_of_weaker_threshold`,
  `clusterSumSINR_eq_optimalRISPartition_iff_of_weaker_threshold`,
  `algebraicConnectivity_modifiedLaplacian_le_optimalRISPartition`,
  `clusterRISAlpha`, `clusterSICSINR`, `isFeasibleJointProblem_of_clusterRISPartitions`,
  `jointConnectivityObjective_le_optimalRISPartitions`.

## Statement Discrepancies and Repairs

See `Papers/arxiv_2505_00658/README.md` (`## Formalization Notes`) for the statement
discrepancies in Proposition 1 (, Equation (22) , lines 753–775)
and their compiling counterexamples:
1. Placement of the $+1$ noise term outside the weaker-user interference sum
   ($\sum_{u' > u} S_{u'} + 1$).
2. SIC weaker-user interference range $u' > u$ rather than uncancelled $\sum_{u' \ne u}$.
3. Unconditional allocation $\alpha^*_1 = 1 - \sum_{u' > 1} \alpha^*_{u'}$ for the strongest user
   $u = 1$ (resolving the `If` branch in line 773) and optimality of cluster sum-SINR over
   threshold-saturated feasible allocations alongside global maximization of the strongest user's
   SINR over all feasible allocations.
-/

public section

namespace Papers.arxiv_2505_00658

open scoped BigOperators

/-! ### Section V: Ordered NOMA Cluster SIC SINR and Subproblem $\mathcal{P}^{\mathrm{sum}}_2$ -/

/-- Cascaded RIS gain coefficient $A_u = K^2 m \hat{\gamma}_u$ for a user with normalized cascaded
SNR $\hat{\gamma}_u$, RIS element count $K$, and double-Nakagami-$f$ moment factor $m$. -/
def risGainFactor (K : ℕ) (m γ_hat_u : ℝ) : ℝ := (K : ℝ) ^ 2 * m * γ_hat_u
/-- Definitional unfolding of `risGainFactor`. -/
theorem risGainFactor_def (K : ℕ) (m γ_hat_u : ℝ) :
    risGainFactor K m γ_hat_u = (K : ℝ) ^ 2 * m * γ_hat_u := by rfl
/-- Strict positivity of `risGainFactor` for $K > 0$, $m > 0$, and $\hat{\gamma}_u > 0$. -/
theorem risGainFactor_pos {K : ℕ} {m γ_hat_u : ℝ}
    (hK : 0 < K) (hm : 0 < m) (hγ : 0 < γ_hat_u) :
    0 < risGainFactor K m γ_hat_u := by
  unfold risGainFactor; have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK; positivity
/-- Nonnegativity of `risGainFactor` for $m \ge 0$ and $\hat{\gamma}_u \ge 0$. -/
theorem risGainFactor_nonneg (K : ℕ) {m γ_hat_u : ℝ}
    (hm : 0 ≤ m) (hγ : 0 ≤ γ_hat_u) :
    0 ≤ risGainFactor K m γ_hat_u := by unfold risGainFactor; positivity

/-- Effective signal-to-noise power numerator
$S_u(\alpha_u) = \tilde{\gamma}_u + \alpha_u^2 K^2 m \hat{\gamma}_u$ of user $u$ in an ordered
NOMA cluster of size $N$. -/
def userEffectivePower {N : ℕ} (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ)
    (α : Fin N → ℝ) (u : Fin N) : ℝ :=
  γ_tilde u + (α u) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u
/-- Definitional unfolding of `userEffectivePower`. -/
theorem userEffectivePower_def {N : ℕ} (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ)
    (α : Fin N → ℝ) (u : Fin N) :
    userEffectivePower γ_tilde γ_hat K m α u =
      γ_tilde u + (α u) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u := by rfl
/-- Representation of `userEffectivePower` in terms of `risGainFactor`. -/
theorem userEffectivePower_eq_add_mul_risGainFactor {N : ℕ}
    (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ) (α : Fin N → ℝ) (u : Fin N) :
    userEffectivePower γ_tilde γ_hat K m α u =
      γ_tilde u + (α u) ^ 2 * risGainFactor K m (γ_hat u) := by
  unfold userEffectivePower risGainFactor; ring
/-- Nonnegativity of `userEffectivePower` when $\tilde{\gamma}_u \ge 0$, $\hat{\gamma}_u \ge 0$,
and $m \ge 0$. -/
theorem userEffectivePower_nonneg {N : ℕ} {γ_tilde γ_hat : Fin N → ℝ} (K : ℕ) {m : ℝ}
    (α : Fin N → ℝ) (u : Fin N)
    (hγt : 0 ≤ γ_tilde u) (hγh : 0 ≤ γ_hat u) (hm : 0 ≤ m) :
    0 ≤ userEffectivePower γ_tilde γ_hat K m α u := by unfold userEffectivePower; positivity

/-- Residual intra-cluster interference after Successive Interference Cancellation (SIC) at user
$u \in \mathrm{Fin}\ N$ in a NOMA cluster ordered by descending channel gain ($\tilde{\gamma}_0 >
\tilde{\gamma}_1 > \dots > \tilde{\gamma}_{N-1}$): stronger users $u' < u$ are decoded and
cancelled first, leaving only weaker users $u' > u$:
$$I_u(\boldsymbol{\alpha}) = \sum_{u' > u} (\tilde{\gamma}_{u'} +
\alpha_{u'}^2 K^2 m \hat{\gamma}_{u'}).$$ -/
def sicInterference {N : ℕ} (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ)
    (α : Fin N → ℝ) (u : Fin N) : ℝ :=
  ∑ u' ∈ Finset.univ.filter (fun u' : Fin N ↦ u < u'),
    userEffectivePower γ_tilde γ_hat K m α u'
/-- Definitional unfolding of `sicInterference`. -/
theorem sicInterference_def {N : ℕ} (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ)
    (α : Fin N → ℝ) (u : Fin N) :
    sicInterference γ_tilde γ_hat K m α u =
      ∑ u' ∈ Finset.univ.filter (fun u' : Fin N ↦ u < u'),
        userEffectivePower γ_tilde γ_hat K m α u' := by rfl
/-- Nonnegativity of `sicInterference` under nonnegative SNR and moment parameters. -/
theorem sicInterference_nonneg {N : ℕ} {γ_tilde γ_hat : Fin N → ℝ} (K : ℕ) {m : ℝ}
    (α : Fin N → ℝ) (u : Fin N)
    (hγt : ∀ u' : Fin N, u < u' → 0 ≤ γ_tilde u')
    (hγh : ∀ u' : Fin N, u < u' → 0 ≤ γ_hat u') (hm : 0 ≤ m) :
    0 ≤ sicInterference γ_tilde γ_hat K m α u := by
  unfold sicInterference
  refine Finset.sum_nonneg fun u' hu' ↦ ?_
  have hlt : u < u' := (Finset.mem_filter.mp hu').2
  exact userEffectivePower_nonneg K α u' (hγt u' hlt) (hγh u' hlt) hm

/-- Ordered NOMA Successive Interference Cancellation (SIC) SINR for user $u \in \mathrm{Fin}\ N$:
$$\gamma^{(r,\mathrm{SIC})}_{u,a}(\boldsymbol{\alpha}) =
\frac{\tilde{\gamma}_u + \alpha_u^2 K^2 m \hat{\gamma}_u}
{\sum_{u' > u} (\tilde{\gamma}_{u'} + \alpha_{u'}^2 K^2 m \hat{\gamma}_{u'}) + 1}.$$ -/
noncomputable def sicSINR {N : ℕ} (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ)
    (α : Fin N → ℝ) (u : Fin N) : ℝ :=
  userEffectivePower γ_tilde γ_hat K m α u / (sicInterference γ_tilde γ_hat K m α u + 1)
/-- Definitional unfolding of `sicSINR`. -/
theorem sicSINR_def {N : ℕ} (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ)
    (α : Fin N → ℝ) (u : Fin N) :
    sicSINR γ_tilde γ_hat K m α u =
      userEffectivePower γ_tilde γ_hat K m α u /
        (sicInterference γ_tilde γ_hat K m α u + 1) := by rfl
/-- Strict positivity of the SIC SINR denominator `sicInterference + 1`. -/
theorem sicSINR_denom_pos {N : ℕ} {γ_tilde γ_hat : Fin N → ℝ} (K : ℕ) {m : ℝ}
    (α : Fin N → ℝ) (u : Fin N)
    (hγt : ∀ u' : Fin N, u < u' → 0 ≤ γ_tilde u')
    (hγh : ∀ u' : Fin N, u < u' → 0 ≤ γ_hat u') (hm : 0 ≤ m) :
    0 < sicInterference γ_tilde γ_hat K m α u + 1 := by
  have := sicInterference_nonneg K α u hγt hγh hm; linarith
/-- Nonnegativity of `sicSINR` under nonnegative SNR and moment parameters. -/
theorem sicSINR_nonneg {N : ℕ} {γ_tilde γ_hat : Fin N → ℝ} (K : ℕ) {m : ℝ}
    (α : Fin N → ℝ) (u : Fin N)
    (hγt : ∀ i : Fin N, 0 ≤ γ_tilde i)
    (hγh : ∀ i : Fin N, 0 ≤ γ_hat i) (hm : 0 ≤ m) :
    0 ≤ sicSINR γ_tilde γ_hat K m α u :=
  div_nonneg (userEffectivePower_nonneg K α u (hγt u) (hγh u) hm)
    (le_of_lt (sicSINR_denom_pos K α u (fun i _ ↦ hγt i) (fun i _ ↦ hγh i) hm))

/-- For the strongest user $u = 0$ (1-indexed $\mathrm{UE}_1$, decoded first before any other user
is cancelled), the SIC filter $\{u' \mid 0 < u'\}$ coincides with $\mathrm{Finset.univ.erase}\ 0$,
so `sicSINR` is identical to `approxSINR Finset.univ`. -/
theorem sicSINR_zero_eq_approxSINR {N : ℕ}
    (γ_tilde γ_hat : Fin (N + 1) → ℝ) (K : ℕ) (m : ℝ) (α : Fin (N + 1) → ℝ) :
    sicSINR γ_tilde γ_hat K m α 0 =
      approxSINR Finset.univ γ_tilde γ_hat K m α 0 := by
  unfold sicSINR sicInterference userEffectivePower
  rw [approxSINR_def]
  have hfilter :
      Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u') =
        Finset.univ.erase 0 := by ext u'; simp [Fin.pos_iff_ne_zero]
  rw [hfilter]

/-- For the weakest user $u = \mathrm{Fin.last}\ N$ (1-indexed $\mathrm{UE}_{U_r}$, decoded last
after all stronger users have been subtracted), there are no weaker users $u' > u$, so the residual
SIC interference vanishes. -/
@[simp]
theorem sicInterference_last {N : ℕ}
    (γ_tilde γ_hat : Fin (N + 1) → ℝ) (K : ℕ) (m : ℝ) (α : Fin (N + 1) → ℝ) :
    sicInterference γ_tilde γ_hat K m α (Fin.last N) = 0 := by
  unfold sicInterference
  refine Finset.sum_eq_zero fun u' hu' ↦ ?_
  exact False.elim (not_lt_of_ge (Fin.le_last u') (Finset.mem_filter.mp hu').2)

/-- For the weakest user $u = \mathrm{Fin.last}\ N$ (1-indexed $\mathrm{UE}_{U_r}$), the SIC SINR
reduces to the interference-free effective SNR
$\tilde{\gamma}_N + \alpha_N^2 K^2 m \hat{\gamma}_N$. -/
theorem sicSINR_last {N : ℕ}
    (γ_tilde γ_hat : Fin (N + 1) → ℝ) (K : ℕ) (m : ℝ) (α : Fin (N + 1) → ℝ) :
    sicSINR γ_tilde γ_hat K m α (Fin.last N) =
      γ_tilde (Fin.last N) + (α (Fin.last N)) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat (Fin.last N) := by
  rw [sicSINR, sicInterference_last, zero_add, div_one, userEffectivePower]

/-- Positive-part operator $[x]^+ = \max(x, 0)$ for $x \in \mathbb{R}$. -/
def posPart (x : ℝ) : ℝ := max x 0
/-- Definitional unfolding of `posPart`. -/
theorem posPart_def (x : ℝ) : posPart x = max x 0 := by rfl
/-- The positive part $[x]^+$ is always nonnegative. -/
@[simp]
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0
/-- Every real number is bounded above by its positive part: $x \le [x]^+$. -/
theorem le_posPart (x : ℝ) : x ≤ posPart x := le_max_left x 0
/-- When $x \ge 0$, $[x]^+ = x$. -/
@[simp]
theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx
/-- When $x \le 0$, $[x]^+ = 0$. -/
@[simp]
theorem posPart_of_le_zero {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx
/-- Squaring the square root of $[x]^+$ recovers $[x]^+$. -/
theorem sq_sqrt_posPart (x : ℝ) : (√(posPart x)) ^ 2 = posPart x :=
  Real.sq_sqrt (posPart_nonneg x)

/-- Cluster sum-SINR objective $\sum_{u=1}^{U_r} \gamma^{(r)}_{u,a}(\alpha^a_{u,r})$ of the RIS
partitioning subproblem $\mathcal{P}^{\mathrm{sum}}_2$. -/
noncomputable def clusterSumSINR {N : ℕ} (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ)
    (α : Fin N → ℝ) : ℝ :=
  ∑ u : Fin N, sicSINR γ_tilde γ_hat K m α u
/-- Definitional unfolding of `clusterSumSINR`. -/
theorem clusterSumSINR_def {N : ℕ} (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ)
    (α : Fin N → ℝ) :
    clusterSumSINR γ_tilde γ_hat K m α =
      ∑ u : Fin N, sicSINR γ_tilde γ_hat K m α u := by rfl

/-- Feasibility predicate of the RIS partitioning subproblem $\mathcal{P}^{\mathrm{sum}}_2$
comprising constraints $\mathrm{C}^2_1$
($\gamma^{(r)}_{u,a} \ge C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}$), $\mathrm{C}^2_2$
($0 \le \alpha^a_{u,r} \le 1$), and $\mathrm{C}^2_3$ ($\sum_{u=1}^{U_r} \alpha^a_{u,r} \le 1$). -/
def IsFeasibleRISPartition {N : ℕ} (C_a γ_th : ℝ) (γ_tilde γ_hat : Fin N → ℝ)
    (K : ℕ) (m : ℝ) (α : Fin N → ℝ) : Prop :=
  (∀ u : Fin N, C_a * γ_th ≤ sicSINR γ_tilde γ_hat K m α u) ∧
    (∀ u : Fin N, 0 ≤ α u ∧ α u ≤ 1) ∧ ∑ u : Fin N, α u ≤ 1
/-- Definitional unfolding of `IsFeasibleRISPartition`. -/
theorem isFeasibleRISPartition_def {N : ℕ} (C_a γ_th : ℝ) (γ_tilde γ_hat : Fin N → ℝ)
    (K : ℕ) (m : ℝ) (α : Fin N → ℝ) :
    IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α =
      ((∀ u : Fin N, C_a * γ_th ≤ sicSINR γ_tilde γ_hat K m α u) ∧
        (∀ u : Fin N, 0 ≤ α u ∧ α u ≤ 1) ∧ ∑ u : Fin N, α u ≤ 1) := by rfl
/-- Equivalence characterization of `IsFeasibleRISPartition`. -/
@[simp]
theorem isFeasibleRISPartition_iff {N : ℕ} (C_a γ_th : ℝ) (γ_tilde γ_hat : Fin N → ℝ)
    (K : ℕ) (m : ℝ) (α : Fin N → ℝ) :
    IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α ↔
      (∀ u : Fin N, C_a * γ_th ≤ sicSINR γ_tilde γ_hat K m α u) ∧
        (∀ u : Fin N, 0 ≤ α u ∧ α u ≤ 1) ∧ ∑ u : Fin N, α u ≤ 1 := Iff.rfl

/-- Every feasible solution of subproblem $\mathcal{P}^{\mathrm{sum}}_2$ satisfies
`IsFeasibleRISAllocation Finset.univ α`. -/
theorem IsFeasibleRISPartition.isFeasibleRISAllocation {N : ℕ}
    {C_a γ_th : ℝ} {γ_tilde γ_hat : Fin N → ℝ} {K : ℕ} {m : ℝ} {α : Fin N → ℝ}
    (h : IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α) :
    IsFeasibleRISAllocation Finset.univ α := by
  rw [isFeasibleRISAllocation_iff]; exact ⟨fun u _ ↦ h.2.1 u, h.2.2⟩

/-! ### Section V: Closed-Form Optimal RIS Partitioning and Threshold Saturation -/

/-- Single-step closed-form RIS allocation factor for a weaker user $u \ne 0$ with effective
threshold $\tau = C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}$, direct-link SNR $\tilde{\gamma}_u$,
cascaded RIS gain factor $A_u = K^2 m \hat{\gamma}_u$, and weaker-user interference sum $I_u$:
$$\alpha^*_u = \sqrt{\left[\frac{\tau (I_u + 1) - \tilde{\gamma}_u}{A_u}\right]^+}.$$ -/
noncomputable def weakerUserOptimalAlphaStep (τ γ_tilde_u A_u I_u : ℝ) : ℝ :=
  √(posPart ((τ * (I_u + 1) - γ_tilde_u) / A_u))
/-- Definitional unfolding of `weakerUserOptimalAlphaStep`. -/
theorem weakerUserOptimalAlphaStep_def (τ γ_tilde_u A_u I_u : ℝ) :
    weakerUserOptimalAlphaStep τ γ_tilde_u A_u I_u =
      √(posPart ((τ * (I_u + 1) - γ_tilde_u) / A_u)) := by rfl
/-- Nonnegativity of `weakerUserOptimalAlphaStep`. -/
theorem weakerUserOptimalAlphaStep_nonneg (τ γ_tilde_u A_u I_u : ℝ) :
    0 ≤ weakerUserOptimalAlphaStep τ γ_tilde_u A_u I_u := Real.sqrt_nonneg _

/-- Reverse-order well-founded recursion computing the threshold-saturating RIS allocation factors
for weaker users $u \in \mathrm{Fin}\ N$. -/
noncomputable def weakerUserAlphaAux {N : ℕ} (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ) : Fin N → ℝ :=
  WellFounded.fix (measure (fun u : Fin N ↦ N - u.val)).wf fun u rec ↦
    √(posPart ((C_a * γ_th *
      ((∑ u' : {u' : Fin N // u < u'},
        (γ_tilde u'.1 +
          (rec u'.1 (by
            have := u'.1.isLt
            have : u.val < u'.1.val := u'.2
            change N - u'.1.val < N - u.val
            omega)) ^ 2 *
          ((K : ℝ) ^ 2 * m * γ_hat u'.1))) + 1) - γ_tilde u) /
      ((K : ℝ) ^ 2 * m * γ_hat u)))

/-- One-step unfolding equation for `weakerUserAlphaAux`. -/
private theorem weakerUserAlphaAux_eq {N : ℕ} (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ) (u : Fin N) :
    weakerUserAlphaAux C_a γ_th γ_tilde γ_hat K m u =
      √(posPart ((C_a * γ_th *
        ((∑ u' ∈ Finset.univ.filter (fun u' : Fin N ↦ u < u'),
          (γ_tilde u' +
            (weakerUserAlphaAux C_a γ_th γ_tilde γ_hat K m u') ^ 2 *
              ((K : ℝ) ^ 2 * m * γ_hat u'))) + 1) - γ_tilde u) /
        ((K : ℝ) ^ 2 * m * γ_hat u))) := by
  conv_lhs => unfold weakerUserAlphaAux; rw [WellFounded.fix_eq]
  change √(posPart ((C_a * γ_th *
      ((∑ u' : {u' : Fin N // u < u'},
        (γ_tilde u'.1 +
          (weakerUserAlphaAux C_a γ_th γ_tilde γ_hat K m u'.1) ^ 2 *
            ((K : ℝ) ^ 2 * m * γ_hat u'.1))) + 1) - γ_tilde u) /
      ((K : ℝ) ^ 2 * m * γ_hat u))) = _
  have hsum :
      (∑ u' : {u' : Fin N // u < u'},
        (γ_tilde u'.1 +
          (weakerUserAlphaAux C_a γ_th γ_tilde γ_hat K m u'.1) ^ 2 *
            ((K : ℝ) ^ 2 * m * γ_hat u'.1))) =
      ∑ u' ∈ Finset.univ.filter (fun u' : Fin N ↦ u < u'),
        (γ_tilde u' +
          (weakerUserAlphaAux C_a γ_th γ_tilde γ_hat K m u') ^ 2 *
            ((K : ℝ) ^ 2 * m * γ_hat u')) :=
    (Finset.sum_subtype (Finset.univ.filter (fun u' : Fin N ↦ u < u'))
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun u' ↦ γ_tilde u' +
        (weakerUserAlphaAux C_a γ_th γ_tilde γ_hat K m u') ^ 2 *
          ((K : ℝ) ^ 2 * m * γ_hat u'))).symm
  rw [hsum]

/-- Closed-form optimal RIS element partitioning vector $\boldsymbol{\alpha}^* : \mathrm{Fin}\ N \to
\mathbb{R}$ for an ordered NOMA cluster of size $N$: weaker users $u \ne 0$ receive the minimum
threshold-saturating fraction, while the strongest user $u = 0$ receives the remaining RIS budget
$1 - \sum_{u' > 0} \alpha^*_{u'}$. -/
noncomputable def optimalRISPartition {N : ℕ} (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ) (u : Fin N) : ℝ :=
  if u.val = 0 then
    1 - ∑ u' ∈ Finset.univ.filter (fun u' : Fin N ↦ 0 < u'.val),
      weakerUserAlphaAux C_a γ_th γ_tilde γ_hat K m u'
  else
    weakerUserAlphaAux C_a γ_th γ_tilde γ_hat K m u
/-- Definitional unfolding of `optimalRISPartition`. -/
theorem optimalRISPartition_def {N : ℕ} (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ) (u : Fin N) :
    optimalRISPartition C_a γ_th γ_tilde γ_hat K m u =
      if u.val = 0 then
        1 - ∑ u' ∈ Finset.univ.filter (fun u' : Fin N ↦ 0 < u'.val),
          weakerUserAlphaAux C_a γ_th γ_tilde γ_hat K m u'
      else
        weakerUserAlphaAux C_a γ_th γ_tilde γ_hat K m u := by rfl

/-- For every weaker user $u$ with `u.val ≠ 0`, `optimalRISPartition` satisfies the exact recursive
closed-form equation over all weaker users $u' > u$. -/
theorem optimalRISPartition_ne_zero {N : ℕ} (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ) {u : Fin N} (hu : u.val ≠ 0) :
    optimalRISPartition C_a γ_th γ_tilde γ_hat K m u =
      √(posPart ((C_a * γ_th *
        ((∑ u' ∈ Finset.univ.filter (fun u' : Fin N ↦ u < u'),
          (γ_tilde u' +
            (optimalRISPartition C_a γ_th γ_tilde γ_hat K m u') ^ 2 *
              ((K : ℝ) ^ 2 * m * γ_hat u'))) + 1) - γ_tilde u) /
        ((K : ℝ) ^ 2 * m * γ_hat u))) := by
  rw [optimalRISPartition]
  simp only [hu, ↓reduceIte]
  rw [weakerUserAlphaAux_eq]
  have hsum :
      (∑ u' ∈ Finset.univ.filter (fun u' : Fin N ↦ u < u'),
        (γ_tilde u' +
          (weakerUserAlphaAux C_a γ_th γ_tilde γ_hat K m u') ^ 2 *
            ((K : ℝ) ^ 2 * m * γ_hat u'))) =
      ∑ u' ∈ Finset.univ.filter (fun u' : Fin N ↦ u < u'),
        (γ_tilde u' +
          (optimalRISPartition C_a γ_th γ_tilde γ_hat K m u') ^ 2 *
            ((K : ℝ) ^ 2 * m * γ_hat u')) := by
    refine Finset.sum_congr rfl fun u' hu' ↦ ?_
    have hlt : u.val < u'.val := (Finset.mem_filter.mp hu').2
    have hu'_ne : u'.val ≠ 0 := by omega
    rw [optimalRISPartition]; simp only [hu'_ne, ↓reduceIte]
  rw [hsum]

/-- For every weaker user $u \ne 0$ in `Fin (N + 1)`, `optimalRISPartition` satisfies the exact
recursive closed-form formula. -/
theorem optimalRISPartition_of_ne_zero {N : ℕ} (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin (N + 1) → ℝ) (K : ℕ) (m : ℝ) {u : Fin (N + 1)} (hu : u ≠ 0) :
    optimalRISPartition C_a γ_th γ_tilde γ_hat K m u =
      √(posPart ((C_a * γ_th *
        ((∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ u < u'),
          (γ_tilde u' +
            (optimalRISPartition C_a γ_th γ_tilde γ_hat K m u') ^ 2 *
              ((K : ℝ) ^ 2 * m * γ_hat u'))) + 1) - γ_tilde u) /
        ((K : ℝ) ^ 2 * m * γ_hat u))) :=
  optimalRISPartition_ne_zero C_a γ_th γ_tilde γ_hat K m (Fin.val_ne_of_ne hu)

/-- Representation of `optimalRISPartition` for a weaker user $u \ne 0$ in terms of
`weakerUserOptimalAlphaStep` and `sicInterference`. -/
theorem optimalRISPartition_eq_step {N : ℕ} (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin (N + 1) → ℝ) (K : ℕ) (m : ℝ) {u : Fin (N + 1)} (hu : u ≠ 0) :
    optimalRISPartition C_a γ_th γ_tilde γ_hat K m u =
      weakerUserOptimalAlphaStep (C_a * γ_th) (γ_tilde u) (risGainFactor K m (γ_hat u))
        (sicInterference γ_tilde γ_hat K m
          (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u) := by
  rw [optimalRISPartition_of_ne_zero C_a γ_th γ_tilde γ_hat K m hu,
    weakerUserOptimalAlphaStep, risGainFactor, sicInterference]
  have hsum :
      (∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ u < u'),
        (γ_tilde u' +
          (optimalRISPartition C_a γ_th γ_tilde γ_hat K m u') ^ 2 *
            ((K : ℝ) ^ 2 * m * γ_hat u'))) =
      ∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ u < u'),
        userEffectivePower γ_tilde γ_hat K m
          (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u' :=
    Finset.sum_congr rfl fun u' _ ↦ by unfold userEffectivePower; ring
  rw [hsum]

/-- For the strongest user $u = 0$ in `Fin (N + 1)`, `optimalRISPartition` allocates the remaining
RIS budget $1 - \sum_{u' > 0} \alpha^*_{u'}$. -/
theorem optimalRISPartition_zero {N : ℕ} (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin (N + 1) → ℝ) (K : ℕ) (m : ℝ) :
    optimalRISPartition C_a γ_th γ_tilde γ_hat K m 0 =
      1 - ∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u'),
        optimalRISPartition C_a γ_th γ_tilde γ_hat K m u' := by
  have h0 : (0 : Fin (N + 1)).val = 0 := rfl
  rw [optimalRISPartition]; simp only [h0, ↓reduceIte]
  congr 1
  refine Finset.sum_congr (by ext u'; simp [Fin.pos_iff_ne_zero]) fun u' hu' ↦ ?_
  have hu'_ne : u'.val ≠ 0 := Nat.ne_of_gt (Finset.mem_filter.mp hu').2
  rw [optimalRISPartition]; simp only [hu'_ne, ↓reduceIte]

/-- Every weaker user $u \ne 0$ receives a nonnegative RIS allocation factor
$\alpha^*_u \ge 0$. -/
theorem optimalRISPartition_nonneg_of_ne_zero {N : ℕ} (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin (N + 1) → ℝ) (K : ℕ) (m : ℝ) {u : Fin (N + 1)} (hu : u ≠ 0) :
    0 ≤ optimalRISPartition C_a γ_th γ_tilde γ_hat K m u := by
  rw [optimalRISPartition_of_ne_zero C_a γ_th γ_tilde γ_hat K m hu]; exact Real.sqrt_nonneg _

/-- Exact RIS power contribution $(\alpha^*_u)^2 K^2 m \hat{\gamma}_u$ of a weaker user $u \ne 0$
when $K^2 m \hat{\gamma}_u > 0$. -/
theorem sq_optimalRISPartition_mul_gain_of_ne_zero {N : ℕ} (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin (N + 1) → ℝ) {K : ℕ} {m : ℝ} {u : Fin (N + 1)}
    (hu : u ≠ 0) (hA : 0 < (K : ℝ) ^ 2 * m * γ_hat u) :
    (optimalRISPartition C_a γ_th γ_tilde γ_hat K m u) ^ 2 * ((K : ℝ) ^ 2 * m * γ_hat u) =
      posPart (C_a * γ_th *
        (sicInterference γ_tilde γ_hat K m
          (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u + 1) - γ_tilde u) := by
  rw [optimalRISPartition_eq_step C_a γ_th γ_tilde γ_hat K m hu,
    weakerUserOptimalAlphaStep, sq_sqrt_posPart, risGainFactor]
  set X : ℝ :=
    C_a * γ_th *
      (sicInterference γ_tilde γ_hat K m
        (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u + 1) - γ_tilde u
  set A : ℝ := (K : ℝ) ^ 2 * m * γ_hat u
  by_cases hX : 0 ≤ X
  · rw [posPart_of_nonneg (div_nonneg hX (le_of_lt hA)),
      posPart_of_nonneg hX, div_mul_cancel₀ _ (ne_of_gt hA)]
  · push Not at hX
    rw [posPart_of_le_zero (div_nonpos_of_nonpos_of_nonneg (le_of_lt hX) (le_of_lt hA)),
      posPart_of_le_zero (le_of_lt hX), zero_mul]

/-- **Exact Threshold Saturation for Weaker Users**: for every weaker user $u \ne 0$ with positive
cascaded RIS gain $K^2 m \hat{\gamma}_u > 0$, user $u$'s effective signal power under
`optimalRISPartition` equals $\max(C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}} (I_u + 1),
\tilde{\gamma}_u)$. -/
theorem userEffectivePower_optimalRISPartition_of_ne_zero {N : ℕ} (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin (N + 1) → ℝ) {K : ℕ} {m : ℝ} {u : Fin (N + 1)}
    (hu : u ≠ 0) (hA : 0 < (K : ℝ) ^ 2 * m * γ_hat u) :
    userEffectivePower γ_tilde γ_hat K m
        (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u =
      max (C_a * γ_th *
        (sicInterference γ_tilde γ_hat K m
          (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u + 1)) (γ_tilde u) := by
  have hpow := sq_optimalRISPartition_mul_gain_of_ne_zero C_a γ_th γ_tilde γ_hat hu hA
  have hrewrite :
      userEffectivePower γ_tilde γ_hat K m
        (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u =
      γ_tilde u + (optimalRISPartition C_a γ_th γ_tilde γ_hat K m u) ^ 2 *
        ((K : ℝ) ^ 2 * m * γ_hat u) := by unfold userEffectivePower; ring
  rw [hrewrite, hpow, posPart]
  rcases le_total (C_a * γ_th *
      (sicInterference γ_tilde γ_hat K m
        (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u + 1)) (γ_tilde u) with hle | hge
  · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_right hle, add_zero]
  · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_left hge, add_sub_cancel]

/-- Every weaker user $u \ne 0$ with $K^2 m \hat{\gamma}_u > 0$ meets or exceeds the reliability
SINR threshold $C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}$ under `optimalRISPartition`. -/
theorem sicSINR_optimalRISPartition_ge_threshold {N : ℕ} (C_a γ_th : ℝ)
    {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ} {u : Fin (N + 1)}
    (hu : u ≠ 0) (hA : 0 < (K : ℝ) ^ 2 * m * γ_hat u)
    (hγt : ∀ u' : Fin (N + 1), u < u' → 0 ≤ γ_tilde u')
    (hγh : ∀ u' : Fin (N + 1), u < u' → 0 ≤ γ_hat u') (hm : 0 ≤ m) :
    C_a * γ_th ≤
      sicSINR γ_tilde γ_hat K m (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u := by
  rw [sicSINR, userEffectivePower_optimalRISPartition_of_ne_zero C_a γ_th γ_tilde γ_hat hu hA]
  have hden := sicSINR_denom_pos K (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u hγt hγh hm
  rw [le_div_iff₀ hden]; exact le_max_left _ _

/-- When a weaker user's direct-link SNR satisfies $\tilde{\gamma}_u \le C_a
\gamma^{\mathrm{RIS}}_{\mathrm{th}} (I_u + 1)$, `optimalRISPartition` saturates user $u$'s SIC SINR
at exact equality with the reliability threshold $C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}$. -/
theorem sicSINR_optimalRISPartition_eq_threshold {N : ℕ} (C_a γ_th : ℝ)
    {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ} {u : Fin (N + 1)}
    (hu : u ≠ 0) (hA : 0 < (K : ℝ) ^ 2 * m * γ_hat u)
    (hden : 0 < sicInterference γ_tilde γ_hat K m
      (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u + 1)
    (h_below : γ_tilde u ≤ C_a * γ_th *
      (sicInterference γ_tilde γ_hat K m
        (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u + 1)) :
    sicSINR γ_tilde γ_hat K m (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u =
      C_a * γ_th := by
  rw [sicSINR, userEffectivePower_optimalRISPartition_of_ne_zero C_a γ_th γ_tilde γ_hat hu hA,
    max_eq_left h_below, mul_div_cancel_right₀ _ (ne_of_gt hden)]

/-- When a weaker user's direct-link SNR already meets the scaled threshold
$C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}} (I_u + 1) \le \tilde{\gamma}_u$, `optimalRISPartition`
allocates $\alpha^*_u = 0$ RIS elements to user $u$. -/
theorem optimalRISPartition_eq_zero_of_ge {N : ℕ} (C_a γ_th : ℝ)
    {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ} {u : Fin (N + 1)}
    (hu : u ≠ 0) (hA : 0 ≤ (K : ℝ) ^ 2 * m * γ_hat u)
    (h_above : C_a * γ_th *
      (sicInterference γ_tilde γ_hat K m
        (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u + 1) ≤ γ_tilde u) :
    optimalRISPartition C_a γ_th γ_tilde γ_hat K m u = 0 := by
  rw [optimalRISPartition_eq_step C_a γ_th γ_tilde γ_hat K m hu,
    weakerUserOptimalAlphaStep, risGainFactor]
  have hdiv :
      (C_a * γ_th *
        (sicInterference γ_tilde γ_hat K m
          (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u + 1) - γ_tilde u) /
        ((K : ℝ) ^ 2 * m * γ_hat u) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h_above) hA
  rw [posPart_of_le_zero hdiv, Real.sqrt_zero]

/-! ### Section V: Explicit Non-Recursive Geometric Progression Closed Form -/

/-- Helper lemma: splitting the SIC interference sum at `u` into the immediate next user
`u.val + 1` and the remaining weaker users. -/
private theorem sicInterference_step {N : ℕ}
    (γ_tilde γ_hat : Fin (N + 1) → ℝ) (K : ℕ) (m : ℝ) (α : Fin (N + 1) → ℝ)
    (u : Fin (N + 1)) (hu : u.val < N) :
    sicInterference γ_tilde γ_hat K m α u =
      userEffectivePower γ_tilde γ_hat K m α ⟨u.val + 1, by omega⟩ +
        sicInterference γ_tilde γ_hat K m α ⟨u.val + 1, by omega⟩ := by
  unfold sicInterference
  let u₁ : Fin (N + 1) := ⟨u.val + 1, by omega⟩
  have hmem : u₁ ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ u < u') := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ u₁, Nat.lt_succ_self u.val⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext u'
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff,
    Fin.lt_def, u₁]
  omega

/-- **Geometric Progression Closed Form for Weaker-User Interference**: when every weaker user
$u' > u$ satisfies $\tilde{\gamma}_{u'} \le C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}
(1 + C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}})^{N - u'}$ and $K^2 m \hat{\gamma}_{u'} > 0$, the
denominator $I_u(\boldsymbol{\alpha}^*) + 1$ under `optimalRISPartition` equals
$(1 + C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}})^{N - u}$. -/
theorem sicInterference_optimalRISPartition_add_one_eq_pow {N : ℕ} (C_a γ_th : ℝ)
    {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ}
    (hA : ∀ u' : Fin (N + 1), u' ≠ 0 → 0 < (K : ℝ) ^ 2 * m * γ_hat u')
    (hγt : ∀ u' : Fin (N + 1), u' ≠ 0 →
      γ_tilde u' ≤ C_a * γ_th * (1 + C_a * γ_th) ^ (N - u'.val))
    (u : Fin (N + 1)) :
    sicInterference γ_tilde γ_hat K m (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u + 1 =
      (1 + C_a * γ_th) ^ (N - u.val) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N - u.val = k := ⟨N - u.val, rfl⟩
  induction k generalizing u with
  | zero =>
    have hu_eq : u = Fin.last N := by ext; have := u.isLt; change u.val = N; omega
    rw [hu_eq, sicInterference_last, zero_add]
    change (1 : ℝ) = (1 + C_a * γ_th) ^ (N - N); simp
  | succ k ih =>
    have hu_lt : u.val < N := by omega
    let u₁ : Fin (N + 1) := ⟨u.val + 1, by omega⟩
    have hu₁_ne : u₁ ≠ 0 := by
      intro h0; have : u₁.val = 0 := congrArg Fin.val h0; change u.val + 1 = 0 at this; omega
    have hk₁ : N - u₁.val = k := by change N - (u.val + 1) = k; omega
    have ih₁ := ih u₁ hk₁
    rw [sicInterference_step γ_tilde γ_hat K m _ u hu_lt, add_assoc, ih₁,
      userEffectivePower_optimalRISPartition_of_ne_zero C_a γ_th γ_tilde γ_hat hu₁_ne
        (hA u₁ hu₁_ne),
      ih₁, hk₁]
    have hle₁ : γ_tilde u₁ ≤ C_a * γ_th * (1 + C_a * γ_th) ^ k := by
      simpa [hk₁] using hγt u₁ hu₁_ne
    rw [max_eq_left hle₁, hk, pow_succ]; ring

/-- **Explicit Non-Recursive Closed Form for Weaker Users**: when every weaker user $u \ne 0$
satisfies $\tilde{\gamma}_u \le C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}
(1 + C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}})^{N - u}$ and $K^2 m \hat{\gamma}_u > 0$,
`optimalRISPartition` admits the non-recursive closed form
$$\alpha^*_u = \sqrt{\frac{C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}
(1 + C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}})^{N - u} - \tilde{\gamma}_u}
{K^2 m \hat{\gamma}_u}}.$$ -/
theorem optimalRISPartition_closed_form_pow {N : ℕ} (C_a γ_th : ℝ)
    {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ}
    (hA : ∀ u' : Fin (N + 1), u' ≠ 0 → 0 < (K : ℝ) ^ 2 * m * γ_hat u')
    (hγt : ∀ u' : Fin (N + 1), u' ≠ 0 →
      γ_tilde u' ≤ C_a * γ_th * (1 + C_a * γ_th) ^ (N - u'.val))
    {u : Fin (N + 1)} (hu : u ≠ 0) :
    optimalRISPartition C_a γ_th γ_tilde γ_hat K m u =
      √((C_a * γ_th * (1 + C_a * γ_th) ^ (N - u.val) - γ_tilde u) /
        ((K : ℝ) ^ 2 * m * γ_hat u)) := by
  rw [optimalRISPartition_eq_step C_a γ_th γ_tilde γ_hat K m hu,
    weakerUserOptimalAlphaStep, risGainFactor,
    sicInterference_optimalRISPartition_add_one_eq_pow C_a γ_th hA hγt u,
    posPart_of_nonneg (div_nonneg (sub_nonneg.mpr (hγt u hu)) (le_of_lt (hA u hu)))]

/-- In particular, when $0 \le C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}$ and every weaker user's
direct-link SNR alone lies below the threshold ($\tilde{\gamma}_u \le C_a
\gamma^{\mathrm{RIS}}_{\mathrm{th}}$ for all $u \ne 0$), `optimalRISPartition` is given by the
non-recursive geometric-progression formula for all $u \ne 0$, and every weaker user achieves
exact SINR equality $\gamma^{(r,\mathrm{SIC})}_{u,a}(\boldsymbol{\alpha}^*) =
C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}$. -/
theorem optimalRISPartition_closed_form_of_le_threshold {N : ℕ} {C_a γ_th : ℝ}
    {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ}
    (hτ : 0 ≤ C_a * γ_th)
    (hA : ∀ u' : Fin (N + 1), u' ≠ 0 → 0 < (K : ℝ) ^ 2 * m * γ_hat u')
    (hγt : ∀ u' : Fin (N + 1), u' ≠ 0 → γ_tilde u' ≤ C_a * γ_th) :
    (∀ u : Fin (N + 1), u ≠ 0 →
      optimalRISPartition C_a γ_th γ_tilde γ_hat K m u =
        √((C_a * γ_th * (1 + C_a * γ_th) ^ (N - u.val) - γ_tilde u) /
          ((K : ℝ) ^ 2 * m * γ_hat u))) ∧
    (∀ u : Fin (N + 1), u ≠ 0 →
      sicSINR γ_tilde γ_hat K m (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u =
        C_a * γ_th) := by
  have hpow_ge_one (k : ℕ) : (1 : ℝ) ≤ (1 + C_a * γ_th) ^ k := one_le_pow₀ (by linarith)
  have hγt_pow : ∀ u' : Fin (N + 1), u' ≠ 0 →
      γ_tilde u' ≤ C_a * γ_th * (1 + C_a * γ_th) ^ (N - u'.val) := fun u' hu' ↦
    le_trans (hγt u' hu') (le_mul_of_one_le_right hτ (hpow_ge_one (N - u'.val)))
  refine ⟨fun u hu ↦ optimalRISPartition_closed_form_pow C_a γ_th hA hγt_pow hu, fun u hu ↦ ?_⟩
  have hI := sicInterference_optimalRISPartition_add_one_eq_pow C_a γ_th hA hγt_pow u
  have hden : 0 < sicInterference γ_tilde γ_hat K m
      (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u + 1 := by
    rw [hI]; exact lt_of_lt_of_le zero_lt_one (hpow_ge_one (N - u.val))
  refine sicSINR_optimalRISPartition_eq_threshold C_a γ_th hu (hA u hu) hden ?_
  rw [hI]; exact hγt_pow u hu

/-! ### Section V: 4-UE Step-by-Step Closed-Form Equations -/

/-- Step-by-step closed-form equation for $\mathrm{UE}_4$ ($u = 3$ in $\mathrm{Fin}\ 4$):
if $\tilde{\gamma}_3 \ge C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}$ then $\alpha^*_3 = 0$, otherwise
$\alpha^*_3 = \sqrt{(C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}} - \tilde{\gamma}_3) /
(K^2 m \hat{\gamma}_3)}$. -/
theorem optimalRISPartition_fin4_ue4 (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin 4 → ℝ) {K : ℕ} {m : ℝ}
    (hA3 : 0 < (K : ℝ) ^ 2 * m * γ_hat 3) :
    optimalRISPartition C_a γ_th γ_tilde γ_hat K m 3 =
      if C_a * γ_th ≤ γ_tilde 3 then 0
      else √((C_a * γ_th - γ_tilde 3) / ((K : ℝ) ^ 2 * m * γ_hat 3)) := by
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  rw [optimalRISPartition_eq_step C_a γ_th γ_tilde γ_hat K m h3,
    weakerUserOptimalAlphaStep, risGainFactor]
  have hlast : (3 : Fin 4) = Fin.last 3 := rfl
  rw [hlast, sicInterference_last, zero_add, mul_one, ← hlast]
  split_ifs with hle
  · have hdiv : (C_a * γ_th - γ_tilde 3) / ((K : ℝ) ^ 2 * m * γ_hat 3) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (le_of_lt hA3)
    rw [posPart_of_le_zero hdiv, Real.sqrt_zero]
  · push Not at hle
    have hdiv : 0 ≤ (C_a * γ_th - γ_tilde 3) / ((K : ℝ) ^ 2 * m * γ_hat 3) :=
      div_nonneg (sub_nonneg.mpr (le_of_lt hle)) (le_of_lt hA3)
    rw [posPart_of_nonneg hdiv]

/-- Step-by-step closed-form equation for $\mathrm{UE}_3$ ($u = 2$ in $\mathrm{Fin}\ 4$) in terms
of $\alpha^*_3$. -/
theorem optimalRISPartition_fin4_ue3 (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin 4 → ℝ) (K : ℕ) (m : ℝ) :
    optimalRISPartition C_a γ_th γ_tilde γ_hat K m 2 =
      √(posPart ((C_a * γ_th *
        (γ_tilde 3 +
          (optimalRISPartition C_a γ_th γ_tilde γ_hat K m 3) ^ 2 *
            ((K : ℝ) ^ 2 * m * γ_hat 3) + 1) - γ_tilde 2) /
        ((K : ℝ) ^ 2 * m * γ_hat 2))) := by
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  rw [optimalRISPartition_of_ne_zero C_a γ_th γ_tilde γ_hat K m h2]
  have hfilter :
      Finset.univ.filter (fun u' : Fin 4 ↦ (2 : Fin 4) < u') = ({3} : Finset (Fin 4)) := by
    decide
  rw [hfilter, Finset.sum_singleton]

/-- Step-by-step closed-form equation for $\mathrm{UE}_2$ ($u = 1$ in $\mathrm{Fin}\ 4$) in terms
of $\alpha^*_2$ and $\alpha^*_3$. -/
theorem optimalRISPartition_fin4_ue2 (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin 4 → ℝ) (K : ℕ) (m : ℝ) :
    optimalRISPartition C_a γ_th γ_tilde γ_hat K m 1 =
      √(posPart ((C_a * γ_th *
        ((γ_tilde 2 +
          (optimalRISPartition C_a γ_th γ_tilde γ_hat K m 2) ^ 2 *
            ((K : ℝ) ^ 2 * m * γ_hat 2)) +
        (γ_tilde 3 +
          (optimalRISPartition C_a γ_th γ_tilde γ_hat K m 3) ^ 2 *
            ((K : ℝ) ^ 2 * m * γ_hat 3)) + 1) - γ_tilde 1) /
        ((K : ℝ) ^ 2 * m * γ_hat 1))) := by
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  rw [optimalRISPartition_of_ne_zero C_a γ_th γ_tilde γ_hat K m h1]
  have hfilter :
      Finset.univ.filter (fun u' : Fin 4 ↦ (1 : Fin 4) < u') = ({2, 3} : Finset (Fin 4)) := by
    decide
  rw [hfilter, Finset.sum_pair (by decide)]

/-- Step-by-step closed-form equation for the strongest user $\mathrm{UE}_1$ ($u = 0$ in
$\mathrm{Fin}\ 4$): $\alpha^*_0 = 1 - \alpha^*_1 - \alpha^*_2 - \alpha^*_3$. -/
theorem optimalRISPartition_fin4_ue1 (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin 4 → ℝ) (K : ℕ) (m : ℝ) :
    optimalRISPartition C_a γ_th γ_tilde γ_hat K m 0 =
      1 - optimalRISPartition C_a γ_th γ_tilde γ_hat K m 1 -
        optimalRISPartition C_a γ_th γ_tilde γ_hat K m 2 -
        optimalRISPartition C_a γ_th γ_tilde γ_hat K m 3 := by
  rw [optimalRISPartition_zero]
  have hfilter :
      Finset.univ.filter (fun u' : Fin 4 ↦ (0 : Fin 4) < u') = ({1, 2, 3} : Finset (Fin 4)) := by
    decide
  rw [hfilter, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring

/-! ### Section V: Budget Conservation, Feasibility, and Optimality Theorems -/

/-- **Budget Conservation Theorem**: the closed-form optimal RIS partition factors
$\alpha^*_0, \dots, \alpha^*_N$ sum to $1$ across the cluster. -/
@[simp]
theorem sum_optimalRISPartition {N : ℕ} (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin (N + 1) → ℝ) (K : ℕ) (m : ℝ) :
    ∑ u : Fin (N + 1), optimalRISPartition C_a γ_th γ_tilde γ_hat K m u = 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (N + 1))),
    optimalRISPartition_zero]
  have hfilter :
      Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u') =
        Finset.univ.erase 0 := by ext u'; simp [Fin.pos_iff_ne_zero]
  rw [hfilter]; ring

/-- Whenever the sum of weaker-user allocations $\sum_{u > 0} \alpha^*_u$ does not exceed $1$,
`optimalRISPartition` satisfies `IsTightRISAllocation` (and hence `IsFeasibleRISAllocation`). -/
theorem isTightRISAllocation_optimalRISPartition {N : ℕ} {C_a γ_th : ℝ}
    {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ}
    (hbudget :
      ∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u'),
        optimalRISPartition C_a γ_th γ_tilde γ_hat K m u' ≤ 1) :
    IsTightRISAllocation Finset.univ
      (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) := by
  rw [isTightRISAllocation_iff]
  have hnonneg : ∀ u : Fin (N + 1),
      0 ≤ optimalRISPartition C_a γ_th γ_tilde γ_hat K m u := fun u ↦ by
    by_cases hu : u = 0
    · subst hu; rw [optimalRISPartition_zero]; linarith
    · exact optimalRISPartition_nonneg_of_ne_zero C_a γ_th γ_tilde γ_hat K m hu
  have hsum := sum_optimalRISPartition C_a γ_th γ_tilde γ_hat K m
  refine ⟨fun u _ ↦ ⟨hnonneg u, ?_⟩, hsum⟩
  have hle_sum :
      optimalRISPartition C_a γ_th γ_tilde γ_hat K m u ≤
        ∑ u' : Fin (N + 1), optimalRISPartition C_a γ_th γ_tilde γ_hat K m u' :=
    Finset.single_le_sum (fun u' _ ↦ hnonneg u') (Finset.mem_univ u)
  linarith

/-- Whenever the weaker-user budget does not exceed $1$ and the remaining budget allocated to the
strongest user $u = 0$ satisfies $\gamma^{(r,\mathrm{SIC})}_{0,a}(\boldsymbol{\alpha}^*) \ge
C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}$, `optimalRISPartition` is a feasible solution of
subproblem $\mathcal{P}^{\mathrm{sum}}_2$ (`IsFeasibleRISPartition`). -/
theorem isFeasibleRISPartition_optimalRISPartition {N : ℕ} {C_a γ_th : ℝ}
    {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ}
    (hγt : ∀ u : Fin (N + 1), 0 ≤ γ_tilde u)
    (hγh : ∀ u : Fin (N + 1), u ≠ 0 → 0 < γ_hat u)
    (hK : 0 < K) (hm : 0 < m)
    (hbudget :
      ∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u'),
        optimalRISPartition C_a γ_th γ_tilde γ_hat K m u' ≤ 1)
    (h0_sinr :
      C_a * γ_th ≤
        sicSINR γ_tilde γ_hat K m (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) 0) :
    IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m
      (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) := by
  have htight :=
    (isTightRISAllocation_iff _ _).mp (isTightRISAllocation_optimalRISPartition hbudget)
  refine ⟨fun u ↦ ?_, fun u ↦ htight.1 u (Finset.mem_univ u), le_of_eq htight.2⟩
  by_cases hu : u = 0
  · subst hu; exact h0_sinr
  · have hA : 0 < (K : ℝ) ^ 2 * m * γ_hat u := risGainFactor_pos hK hm (hγh u hu)
    exact sicSINR_optimalRISPartition_ge_threshold C_a γ_th hu hA
      (fun u' _ ↦ hγt u')
      (fun u' hu' ↦ le_of_lt (hγh u' (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le u) hu'))))
      (le_of_lt hm)

/-- **Minimal Weaker-User Allocation Theorem**: any nonnegative allocation vector
$\boldsymbol{\alpha}$ whose weaker users $u \ne 0$ are held at their minimum required SINR
threshold ($S_u(\alpha_u) = \max(C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}
(I_u(\boldsymbol{\alpha}) + 1), \tilde{\gamma}_u)$) agrees with `optimalRISPartition` on every
weaker user $u \ne 0$. -/
theorem eq_optimalRISPartition_of_weaker_threshold {N : ℕ} {C_a γ_th : ℝ}
    {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ} {α : Fin (N + 1) → ℝ}
    (hA : ∀ u : Fin (N + 1), u ≠ 0 → 0 < (K : ℝ) ^ 2 * m * γ_hat u)
    (hα_nonneg : ∀ u : Fin (N + 1), u ≠ 0 → 0 ≤ α u)
    (hsat : ∀ u : Fin (N + 1), u ≠ 0 →
      userEffectivePower γ_tilde γ_hat K m α u =
        max (C_a * γ_th * (sicInterference γ_tilde γ_hat K m α u + 1)) (γ_tilde u))
    {u : Fin (N + 1)} (hu : u ≠ 0) :
    α u = optimalRISPartition C_a γ_th γ_tilde γ_hat K m u := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N - u.val = k := ⟨N - u.val, rfl⟩
  induction k using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    have hI_eq :
        sicInterference γ_tilde γ_hat K m α u =
          sicInterference γ_tilde γ_hat K m
            (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u := by
      unfold sicInterference
      refine Finset.sum_congr rfl fun u' hu' ↦ ?_
      have hlt : u.val < u'.val := (Finset.mem_filter.mp hu').2
      have hu'_ne : u' ≠ 0 := by intro h0; have : u'.val = 0 := congrArg Fin.val h0; omega
      have hk' : N - u'.val < k := by have := u'.isLt; omega
      have hα_u' := ih (N - u'.val) hk' hu'_ne rfl
      unfold userEffectivePower; rw [hα_u']
    have hpow_eq :
        userEffectivePower γ_tilde γ_hat K m α u =
          userEffectivePower γ_tilde γ_hat K m
            (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u := by
      rw [hsat u hu, hI_eq,
        userEffectivePower_optimalRISPartition_of_ne_zero C_a γ_th γ_tilde γ_hat hu (hA u hu)]
    have hsq_eq :
        (α u) ^ 2 = (optimalRISPartition C_a γ_th γ_tilde γ_hat K m u) ^ 2 := by
      unfold userEffectivePower at hpow_eq
      have hAu : (K : ℝ) ^ 2 * m * γ_hat u ≠ 0 := ne_of_gt (hA u hu)
      have hmul :
          (α u) ^ 2 * ((K : ℝ) ^ 2 * m * γ_hat u) =
            (optimalRISPartition C_a γ_th γ_tilde γ_hat K m u) ^ 2 *
              ((K : ℝ) ^ 2 * m * γ_hat u) := by linarith
      exact mul_right_cancel₀ hAu hmul
    have h0_opt := optimalRISPartition_nonneg_of_ne_zero C_a γ_th γ_tilde γ_hat K m hu
    have habs : |α u| = |optimalRISPartition C_a γ_th γ_tilde γ_hat K m u| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hsq_eq]
    rwa [abs_of_nonneg (hα_nonneg u hu), abs_of_nonneg h0_opt] at habs

/-- **Weaker-User Lower Bound Theorem**: for *any* feasible allocation $\boldsymbol{\alpha}$ of
subproblem $\mathcal{P}^{\mathrm{sum}}_2$ (`IsFeasibleRISPartition`) with $C_a
\gamma^{\mathrm{RIS}}_{\mathrm{th}} \ge 0$, every weaker user $u \ne 0$ must receive at least the
`optimalRISPartition` share ($\alpha^*_u \le \alpha_u$) and generates at least as much effective
power as under `optimalRISPartition`. -/
theorem optimalRISPartition_le_of_feasible {N : ℕ} {C_a γ_th : ℝ}
    {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ} {α : Fin (N + 1) → ℝ}
    (hτ : 0 ≤ C_a * γ_th)
    (hγt : ∀ u : Fin (N + 1), 0 ≤ γ_tilde u)
    (hγh : ∀ u : Fin (N + 1), u ≠ 0 → 0 < γ_hat u)
    (hK : 0 < K) (hm : 0 < m)
    (hfeas : IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α) :
    (∀ u : Fin (N + 1), u ≠ 0 →
      optimalRISPartition C_a γ_th γ_tilde γ_hat K m u ≤ α u) ∧
    (∀ u : Fin (N + 1), u ≠ 0 →
      userEffectivePower γ_tilde γ_hat K m
        (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u ≤
        userEffectivePower γ_tilde γ_hat K m α u) := by
  have hA : ∀ u : Fin (N + 1), u ≠ 0 → 0 < (K : ℝ) ^ 2 * m * γ_hat u :=
    fun u hu ↦ risGainFactor_pos hK hm (hγh u hu)
  have hmain : ∀ {u : Fin (N + 1)}, u ≠ 0 →
      optimalRISPartition C_a γ_th γ_tilde γ_hat K m u ≤ α u ∧
      userEffectivePower γ_tilde γ_hat K m
        (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u ≤
        userEffectivePower γ_tilde γ_hat K m α u := by
    intro u hu
    obtain ⟨k, hk⟩ : ∃ k : ℕ, N - u.val = k := ⟨N - u.val, rfl⟩
    induction k using Nat.strong_induction_on generalizing u with
    | ind k ih =>
      have hI_le :
          sicInterference γ_tilde γ_hat K m
            (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u ≤
          sicInterference γ_tilde γ_hat K m α u := by
        unfold sicInterference
        refine Finset.sum_le_sum fun u' hu' ↦ ?_
        have hlt : u.val < u'.val := (Finset.mem_filter.mp hu').2
        have hu'_ne : u' ≠ 0 := by intro h0; have : u'.val = 0 := congrArg Fin.val h0; omega
        have hk' : N - u'.val < k := by have := u'.isLt; omega
        exact (ih (N - u'.val) hk' hu'_ne rfl).2
      have hden_pos : 0 < sicInterference γ_tilde γ_hat K m α u + 1 :=
        sicSINR_denom_pos K α u (fun u' _ ↦ hγt u')
          (fun u' hu' ↦ le_of_lt (hγh u' (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le u) hu'))))
          (le_of_lt hm)
      have hsinr_u : C_a * γ_th * (sicInterference γ_tilde γ_hat K m α u + 1) ≤
          userEffectivePower γ_tilde γ_hat K m α u :=
        (le_div_iff₀ hden_pos).mp (hfeas.1 u)
      have hself_ge : γ_tilde u ≤ userEffectivePower γ_tilde γ_hat K m α u := by
        unfold userEffectivePower
        have : 0 ≤ (α u) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u := by
          have := hA u hu; nlinarith [sq_nonneg (α u)]
        linarith
      have hpow_le :
          userEffectivePower γ_tilde γ_hat K m
            (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u ≤
          userEffectivePower γ_tilde γ_hat K m α u := by
        rw [userEffectivePower_optimalRISPartition_of_ne_zero C_a γ_th γ_tilde γ_hat hu (hA u hu)]
        refine max_le ?_ hself_ge
        exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hτ) hsinr_u
      have hsq_le :
          (optimalRISPartition C_a γ_th γ_tilde γ_hat K m u) ^ 2 ≤ (α u) ^ 2 := by
        unfold userEffectivePower at hpow_le
        have hmul :
            (optimalRISPartition C_a γ_th γ_tilde γ_hat K m u) ^ 2 *
              ((K : ℝ) ^ 2 * m * γ_hat u) ≤
            (α u) ^ 2 * ((K : ℝ) ^ 2 * m * γ_hat u) := by linarith
        exact le_of_mul_le_mul_right hmul (hA u hu)
      have hα_le :
          optimalRISPartition C_a γ_th γ_tilde γ_hat K m u ≤ α u := by
        have hsqrt := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq
          (optimalRISPartition_nonneg_of_ne_zero C_a γ_th γ_tilde γ_hat K m hu),
          Real.sqrt_sq (hfeas.2.1 u).1] at hsqrt
      exact ⟨hα_le, hpow_le⟩
  exact ⟨fun _ hu ↦ (hmain hu).1, fun _ hu ↦ (hmain hu).2⟩

/-- **Strongest-User Global SINR Dominance Theorem**: over *all* feasible allocations
$\boldsymbol{\alpha}$ satisfying `IsFeasibleRISPartition` ($\mathrm{C}^2_1, \mathrm{C}^2_2,
\mathrm{C}^2_3$) with $C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}} \ge 0$, `optimalRISPartition`
globally maximizes the strongest user's ($u = 0$, 1-indexed $\mathrm{UE}_1$) SINR:
$$\gamma^{(r,\mathrm{SIC})}_{0,a}(\boldsymbol{\alpha}) \le
\gamma^{(r,\mathrm{SIC})}_{0,a}(\boldsymbol{\alpha}^*).$$ -/
theorem sicSINR_zero_le_optimalRISPartition_of_feasible {N : ℕ} {C_a γ_th : ℝ}
    {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ} {α : Fin (N + 1) → ℝ}
    (hτ : 0 ≤ C_a * γ_th)
    (hγt : ∀ u : Fin (N + 1), 0 ≤ γ_tilde u)
    (hγh0 : 0 ≤ γ_hat 0)
    (hγh : ∀ u : Fin (N + 1), u ≠ 0 → 0 < γ_hat u)
    (hK : 0 < K) (hm : 0 < m)
    (hfeas : IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α) :
    sicSINR γ_tilde γ_hat K m α 0 ≤
      sicSINR γ_tilde γ_hat K m (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) 0 := by
  have hweaker := optimalRISPartition_le_of_feasible hτ hγt hγh hK hm hfeas
  have hsum_split :
      α 0 + ∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u'), α u' =
        ∑ u : Fin (N + 1), α u := by
    have hfilter :
        Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u') =
          Finset.univ.erase 0 := by ext u'; simp [Fin.pos_iff_ne_zero]
    rw [hfilter, Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
  have hsum_weaker_le :
      ∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u'),
        optimalRISPartition C_a γ_th γ_tilde γ_hat K m u' ≤
      ∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u'), α u' :=
    Finset.sum_le_sum fun u' hu' ↦
      hweaker.1 u' (Fin.ne_of_gt (Finset.mem_filter.mp hu').2)
  have hα0_le : α 0 ≤ optimalRISPartition C_a γ_th γ_tilde γ_hat K m 0 := by
    rw [optimalRISPartition_zero]; linarith [hfeas.2.2, hsum_split, hsum_weaker_le]
  have hsq0_le : (α 0) ^ 2 ≤ (optimalRISPartition C_a γ_th γ_tilde γ_hat K m 0) ^ 2 :=
    pow_le_pow_left₀ (hfeas.2.1 0).1 hα0_le 2
  have hnum_le :
      userEffectivePower γ_tilde γ_hat K m α 0 ≤
        userEffectivePower γ_tilde γ_hat K m
          (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) 0 := by
    unfold userEffectivePower
    have hA0 : 0 ≤ (K : ℝ) ^ 2 * m * γ_hat 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsq0_le hA0
    linarith
  have hI0_le :
      sicInterference γ_tilde γ_hat K m
        (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) 0 ≤
      sicInterference γ_tilde γ_hat K m α 0 := by
    unfold sicInterference
    exact Finset.sum_le_sum fun u' hu' ↦
      hweaker.2 u' (Fin.ne_of_gt (Finset.mem_filter.mp hu').2)
  have hden_opt_pos :
      0 < sicInterference γ_tilde γ_hat K m
        (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) 0 + 1 :=
    sicSINR_denom_pos K (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) 0
      (fun u' _ ↦ hγt u')
      (fun u' hu' ↦ le_of_lt (hγh u' (Fin.ne_of_gt hu'))) (le_of_lt hm)
  have hnum_opt_nonneg :
      0 ≤ userEffectivePower γ_tilde γ_hat K m
        (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) 0 :=
    userEffectivePower_nonneg K _ 0 (hγt 0) hγh0 (le_of_lt hm)
  rw [sicSINR, sicSINR]
  exact le_trans
    (div_le_div_of_nonneg_right hnum_le (by linarith))
    (div_le_div_of_nonneg_left hnum_opt_nonneg hden_opt_pos (by linarith))

/-- **Sum-SINR Optimality under Threshold-Saturated Weaker Users**: among all feasible allocations
$\boldsymbol{\alpha}$ satisfying `IsFeasibleRISPartition` and the proof's threshold-saturation
scheme for weaker users $u \ne 0$, `optimalRISPartition` maximizes every user's SINR and maximizes
the cluster sum-SINR `clusterSumSINR`, with equality if and only if
$\boldsymbol{\alpha} = \boldsymbol{\alpha}^*$ (when $K > 0, m > 0, \hat{\gamma}_0 > 0$). -/
theorem clusterSumSINR_le_optimalRISPartition_of_weaker_threshold {N : ℕ} {C_a γ_th : ℝ}
    {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ} {α : Fin (N + 1) → ℝ}
    (hτ : 0 ≤ C_a * γ_th)
    (hγt : ∀ u : Fin (N + 1), 0 ≤ γ_tilde u)
    (hγh : ∀ u : Fin (N + 1), 0 < γ_hat u)
    (hK : 0 < K) (hm : 0 < m)
    (hfeas : IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α)
    (hsat : ∀ u : Fin (N + 1), u ≠ 0 →
      userEffectivePower γ_tilde γ_hat K m α u =
        max (C_a * γ_th * (sicInterference γ_tilde γ_hat K m α u + 1)) (γ_tilde u)) :
    (∀ u : Fin (N + 1),
      sicSINR γ_tilde γ_hat K m α u ≤
        sicSINR γ_tilde γ_hat K m (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u) ∧
    clusterSumSINR γ_tilde γ_hat K m α ≤
      clusterSumSINR γ_tilde γ_hat K m (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) := by
  have hA : ∀ u : Fin (N + 1), u ≠ 0 → 0 < (K : ℝ) ^ 2 * m * γ_hat u :=
    fun u _ ↦ risGainFactor_pos hK hm (hγh u)
  have hweaker_eq : ∀ u : Fin (N + 1), u ≠ 0 →
      α u = optimalRISPartition C_a γ_th γ_tilde γ_hat K m u :=
    fun u hu ↦ eq_optimalRISPartition_of_weaker_threshold hA (fun i _ ↦ (hfeas.2.1 i).1) hsat hu
  have hpointwise : ∀ u : Fin (N + 1),
      sicSINR γ_tilde γ_hat K m α u ≤
        sicSINR γ_tilde γ_hat K m (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u := by
    intro u
    by_cases hu : u = 0
    · subst hu
      exact sicSINR_zero_le_optimalRISPartition_of_feasible hτ hγt (le_of_lt (hγh 0))
        (fun i _ ↦ hγh i) hK hm hfeas
    · refine le_of_eq ?_
      unfold sicSINR sicInterference userEffectivePower
      rw [hweaker_eq u hu]
      congr 2
      refine Finset.sum_congr rfl fun u' hu' ↦ ?_
      have hu'_ne : u' ≠ 0 :=
        Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le u) (Finset.mem_filter.mp hu').2)
      rw [hweaker_eq u' hu'_ne]
  refine ⟨hpointwise, ?_⟩
  unfold clusterSumSINR
  exact Finset.sum_le_sum fun u _ ↦ hpointwise u

/-- **Equality Characterization for Cluster Sum-SINR Optimality**: among all feasible
allocations $\boldsymbol{\alpha}$ satisfying `IsFeasibleRISPartition` and threshold saturation
for weaker users $u \ne 0$, when $K > 0$, $m > 0$, and $\hat{\gamma}_u > 0$ for all $u$,
`clusterSumSINR` equals the optimal value at `optimalRISPartition` if and only if
$\boldsymbol{\alpha} = \boldsymbol{\alpha}^*$. -/
theorem clusterSumSINR_eq_optimalRISPartition_iff_of_weaker_threshold {N : ℕ} {C_a γ_th : ℝ}
    {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ} {α : Fin (N + 1) → ℝ}
    (hτ : 0 ≤ C_a * γ_th)
    (hγt : ∀ u : Fin (N + 1), 0 ≤ γ_tilde u)
    (hγh : ∀ u : Fin (N + 1), 0 < γ_hat u)
    (hK : 0 < K) (hm : 0 < m)
    (hfeas : IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α)
    (hsat : ∀ u : Fin (N + 1), u ≠ 0 →
      userEffectivePower γ_tilde γ_hat K m α u =
        max (C_a * γ_th * (sicInterference γ_tilde γ_hat K m α u + 1)) (γ_tilde u)) :
    clusterSumSINR γ_tilde γ_hat K m α =
      clusterSumSINR γ_tilde γ_hat K m (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) ↔
    α = optimalRISPartition C_a γ_th γ_tilde γ_hat K m := by
  constructor
  · intro hsum_eq
    set α_star : Fin (N + 1) → ℝ := optimalRISPartition C_a γ_th γ_tilde γ_hat K m
    have hA : ∀ u : Fin (N + 1), u ≠ 0 → 0 < (K : ℝ) ^ 2 * m * γ_hat u :=
      fun u _ ↦ risGainFactor_pos hK hm (hγh u)
    have hweaker_eq : ∀ u : Fin (N + 1), u ≠ 0 → α u = α_star u :=
      fun u hu ↦
        eq_optimalRISPartition_of_weaker_threshold hA (fun i _ ↦ (hfeas.2.1 i).1) hsat hu
    by_contra hne
    have hα0_ne : α 0 ≠ α_star 0 := by
      intro h0
      apply hne
      ext u
      by_cases hu : u = 0
      · subst hu; exact h0
      · exact hweaker_eq u hu
    have hfilter :
        Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u') =
          Finset.univ.erase 0 := by
      ext u'; simp [Fin.pos_iff_ne_zero]
    have hsum_split :
        α 0 + ∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u'), α u' =
          ∑ u : Fin (N + 1), α u := by
      rw [hfilter, Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
    have hsum_weaker_eq :
        ∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u'), α u' =
          ∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u'),
            α_star u' :=
      Finset.sum_congr rfl fun u' hu' ↦
        hweaker_eq u' (Fin.ne_of_gt (Finset.mem_filter.mp hu').2)
    have hα0_le : α 0 ≤ α_star 0 := by
      dsimp only [α_star]
      rw [optimalRISPartition_zero]
      linarith [hfeas.2.2, hsum_split, hsum_weaker_eq]
    have hα0_lt : α 0 < α_star 0 := lt_of_le_of_ne hα0_le hα0_ne
    have hα0_nonneg : 0 ≤ α 0 := (hfeas.2.1 0).1
    have hsq0_lt : (α 0) ^ 2 < (α_star 0) ^ 2 := by nlinarith
    have hA0 : 0 < (K : ℝ) ^ 2 * m * γ_hat 0 := risGainFactor_pos hK hm (hγh 0)
    have hnum0_lt :
        userEffectivePower γ_tilde γ_hat K m α 0 <
          userEffectivePower γ_tilde γ_hat K m α_star 0 := by
      unfold userEffectivePower
      have hmul :
          (α 0) ^ 2 * ((K : ℝ) ^ 2 * m * γ_hat 0) <
            (α_star 0) ^ 2 * ((K : ℝ) ^ 2 * m * γ_hat 0) :=
        mul_lt_mul_of_pos_right hsq0_lt hA0
      linarith
    have hI0_eq :
        sicInterference γ_tilde γ_hat K m α 0 =
          sicInterference γ_tilde γ_hat K m α_star 0 := by
      unfold sicInterference
      refine Finset.sum_congr rfl fun u' hu' ↦ ?_
      have hu'_ne : u' ≠ 0 := Fin.ne_of_gt (Finset.mem_filter.mp hu').2
      unfold userEffectivePower
      rw [hweaker_eq u' hu'_ne]
    have hden0_pos : 0 < sicInterference γ_tilde γ_hat K m α_star 0 + 1 :=
      sicSINR_denom_pos K α_star 0 (fun u' _ ↦ hγt u')
        (fun u' _ ↦ le_of_lt (hγh u')) (le_of_lt hm)
    have hsinr0_lt :
        sicSINR γ_tilde γ_hat K m α 0 <
          sicSINR γ_tilde γ_hat K m α_star 0 := by
      rw [sicSINR, sicSINR, hI0_eq]
      exact div_lt_div_of_pos_right hnum0_lt hden0_pos
    have hpointwise :=
      (clusterSumSINR_le_optimalRISPartition_of_weaker_threshold
        hτ hγt hγh hK hm hfeas hsat).1
    have hsum_lt :
        clusterSumSINR γ_tilde γ_hat K m α <
          clusterSumSINR γ_tilde γ_hat K m α_star := by
      unfold clusterSumSINR
      exact Finset.sum_lt_sum (fun u _ ↦ hpointwise u) ⟨0, Finset.mem_univ 0, hsinr0_lt⟩
    exact ne_of_lt hsum_lt hsum_eq
  · rintro rfl
    rfl

/-- **Network Algebraic Connectivity Maximization Corollary**: under the threshold-saturation scheme
for weaker users $u \ne 0$, setting each cluster's RIS partitioning vector to `optimalRISPartition`
maximizes the network algebraic connectivity $\lambda_2(\mathbf{L}_{\mathrm{mod}})$ over all
feasible threshold-saturated allocations $\boldsymbol{\alpha}$. -/
theorem algebraicConnectivity_modifiedLaplacian_le_optimalRISPartition
    {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    {L_org : Matrix V V ℝ} (hcard : 2 ≤ Fintype.card V)
    (hBdd : BddBelow (laplacianQuadraticForm L_org '' FiedlerSphere V))
    (ueNode : Fin (N + 1) → V) (a : V)
    {C_a γ_th : ℝ} {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ} {α : Fin (N + 1) → ℝ}
    (hτ : 0 ≤ C_a * γ_th)
    (hγt : ∀ u : Fin (N + 1), 0 ≤ γ_tilde u)
    (hγh : ∀ u : Fin (N + 1), 0 < γ_hat u)
    (hK : 0 < K) (hm : 0 < m)
    (hfeas : IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α)
    (hsat : ∀ u : Fin (N + 1), u ≠ 0 →
      userEffectivePower γ_tilde γ_hat K m α u =
        max (C_a * γ_th * (sicInterference γ_tilde γ_hat K m α u + 1)) (γ_tilde u)) :
    algebraicConnectivity
        (L_org + ∑ u : Fin (N + 1),
          edgeLaplacian (ueNode u) a (sicSINR γ_tilde γ_hat K m α u)) ≤
      algebraicConnectivity
        (L_org + ∑ u : Fin (N + 1),
          edgeLaplacian (ueNode u) a
            (sicSINR γ_tilde γ_hat K m
              (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) u)) := by
  have hpointwise :=
    (clusterSumSINR_le_optimalRISPartition_of_weaker_threshold
      hτ hγt hγh hK hm hfeas hsat).1
  rcases hBdd with ⟨b, hb⟩
  have hBdd₁ :
      BddBelow
        (laplacianQuadraticForm
          (L_org + ∑ u : Fin (N + 1),
            edgeLaplacian (ueNode u) a (sicSINR γ_tilde γ_hat K m α u)) ''
          FiedlerSphere V) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    rw [laplacianQuadraticForm_add, laplacianQuadraticForm_sum]
    have hbf : b ≤ laplacianQuadraticForm L_org f := hb ⟨f, hf, rfl⟩
    have hsum_nonneg :
        0 ≤ ∑ u : Fin (N + 1),
          laplacianQuadraticForm
            (edgeLaplacian (ueNode u) a (sicSINR γ_tilde γ_hat K m α u)) f :=
      Finset.sum_nonneg fun u _ ↦
        laplacianQuadraticForm_edgeLaplacian_nonneg
          (sicSINR_nonneg K α u hγt (fun i ↦ le_of_lt (hγh i)) (le_of_lt hm)) f
    linarith
  refine algebraicConnectivity_mono hcard hBdd₁ fun f _ ↦ ?_
  rw [laplacianQuadraticForm_add, laplacianQuadraticForm_add,
    laplacianQuadraticForm_sum, laplacianQuadraticForm_sum]
  refine add_le_add_right (Finset.sum_le_sum fun u _ ↦ ?_) _
  rw [laplacianQuadraticForm_edgeLaplacian, laplacianQuadraticForm_edgeLaplacian]
  exact mul_le_mul_of_nonneg_right (hpointwise u) (sq_nonneg (f (ueNode u) - f a))

/-- **Feasibility Characterization Theorem for Subproblem $\mathcal{P}^{\mathrm{sum}}_2$**: under
nonnegative threshold $C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}} \ge 0$, nonnegative direct-link
SNRs $\tilde{\gamma}_u \ge 0$, $\hat{\gamma}_0 \ge 0$, and strictly positive weaker-user cascaded
RIS gains ($K > 0, m > 0, \hat{\gamma}_u > 0$ for $u \ne 0$), subproblem
$\mathcal{P}^{\mathrm{sum}}_2$ admits a feasible allocation $\boldsymbol{\alpha}$ if and only if
`optimalRISPartition` is itself feasible. -/
theorem exists_isFeasibleRISPartition_iff_optimalRISPartition {N : ℕ} {C_a γ_th : ℝ}
    {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ}
    (hτ : 0 ≤ C_a * γ_th)
    (hγt : ∀ u : Fin (N + 1), 0 ≤ γ_tilde u)
    (hγh0 : 0 ≤ γ_hat 0)
    (hγh : ∀ u : Fin (N + 1), u ≠ 0 → 0 < γ_hat u)
    (hK : 0 < K) (hm : 0 < m) :
    (∃ α : Fin (N + 1) → ℝ, IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α) ↔
      IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m
        (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) := by
  constructor
  · rintro ⟨α, hfeas⟩
    have hweaker := optimalRISPartition_le_of_feasible hτ hγt hγh hK hm hfeas
    have hfilter :
        Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u') =
          Finset.univ.erase 0 := by ext u'; simp [Fin.pos_iff_ne_zero]
    have hsum_split :
        α 0 + ∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u'), α u' =
          ∑ u : Fin (N + 1), α u := by
      rw [hfilter, Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
    have hsum_weaker :
        ∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u'),
          optimalRISPartition C_a γ_th γ_tilde γ_hat K m u' ≤
        ∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u'), α u' :=
      Finset.sum_le_sum fun u' hu' ↦
        hweaker.1 u' (Fin.ne_of_gt (Finset.mem_filter.mp hu').2)
    have hbudget :
        ∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ (0 : Fin (N + 1)) < u'),
          optimalRISPartition C_a γ_th γ_tilde γ_hat K m u' ≤ 1 := by
      linarith [(hfeas.2.1 0).1, hfeas.2.2, hsum_split, hsum_weaker]
    have h0_sinr :
        C_a * γ_th ≤
          sicSINR γ_tilde γ_hat K m (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) 0 :=
      le_trans (hfeas.1 0)
        (sicSINR_zero_le_optimalRISPartition_of_feasible hτ hγt hγh0 hγh hK hm hfeas)
    exact isFeasibleRISPartition_optimalRISPartition hγt hγh hK hm hbudget h0_sinr
  · exact fun hopt ↦ ⟨optimalRISPartition C_a γ_th γ_tilde γ_hat K m, hopt⟩

/-! ### Multi-RIS Joint Optimization Bridges (`IsFeasibleJointProblem`) -/

/-- Network-level RIS allocation tensor $\alpha^a_{u,r}$ induced by ordered per-cluster allocation
vectors `α_ord : ρ → V → Fin N → ℝ` along cluster orderings `ord : (r : ρ) → (Fin N ≃ U_set r)`. -/
noncomputable def clusterRISAlpha {ρ V : Type*} [DecidableEq V] {N : ℕ}
    (U_set : ρ → Finset V) (ord : (r : ρ) → (Fin N ≃ U_set r))
    (α_ord : ρ → V → Fin N → ℝ) (r : ρ) (a u : V) : ℝ :=
  if hu : u ∈ U_set r then α_ord r a ((ord r).symm ⟨u, hu⟩) else 0
/-- Definitional unfolding of `clusterRISAlpha`. -/
theorem clusterRISAlpha_def {ρ V : Type*} [DecidableEq V] {N : ℕ}
    (U_set : ρ → Finset V) (ord : (r : ρ) → (Fin N ≃ U_set r))
    (α_ord : ρ → V → Fin N → ℝ) (r : ρ) (a u : V) :
    clusterRISAlpha U_set ord α_ord r a u =
      if hu : u ∈ U_set r then α_ord r a ((ord r).symm ⟨u, hu⟩) else 0 := by rfl
/-- Evaluation of `clusterRISAlpha` on a cluster member $u \in \mathcal{U}_r$. -/
@[simp]
theorem clusterRISAlpha_of_mem {ρ V : Type*} [DecidableEq V] {N : ℕ}
    (U_set : ρ → Finset V) (ord : (r : ρ) → (Fin N ≃ U_set r))
    (α_ord : ρ → V → Fin N → ℝ) (r : ρ) (a : V) {u : V} (hu : u ∈ U_set r) :
    clusterRISAlpha U_set ord α_ord r a u = α_ord r a ((ord r).symm ⟨u, hu⟩) := by
  simp [clusterRISAlpha, hu]

/-- Network-level ordered SIC SINR map $\gamma^{(r)}_{u,a}$ induced by cluster orderings
`ord : (r : ρ) → (Fin N ≃ U_set r)` and per-cluster allocation vectors `α_ord`. -/
noncomputable def clusterSICSINR {ρ V : Type*} [DecidableEq V] {N : ℕ}
    (U_set : ρ → Finset V) (ord : (r : ρ) → (Fin N ≃ U_set r))
    (γ_tilde : V → V → ℝ) (γ_hat : ρ → V → V → ℝ) (K : ℕ) (m : ℝ)
    (α_ord : ρ → V → Fin N → ℝ) (r : ρ) (u a : V) : ℝ :=
  if hu : u ∈ U_set r then
    sicSINR (fun i ↦ γ_tilde (ord r i).val a) (fun i ↦ γ_hat r (ord r i).val a) K m
      (α_ord r a) ((ord r).symm ⟨u, hu⟩)
  else 0
/-- Definitional unfolding of `clusterSICSINR`. -/
theorem clusterSICSINR_def {ρ V : Type*} [DecidableEq V] {N : ℕ}
    (U_set : ρ → Finset V) (ord : (r : ρ) → (Fin N ≃ U_set r))
    (γ_tilde : V → V → ℝ) (γ_hat : ρ → V → V → ℝ) (K : ℕ) (m : ℝ)
    (α_ord : ρ → V → Fin N → ℝ) (r : ρ) (u a : V) :
    clusterSICSINR U_set ord γ_tilde γ_hat K m α_ord r u a =
      if hu : u ∈ U_set r then
        sicSINR (fun i ↦ γ_tilde (ord r i).val a) (fun i ↦ γ_hat r (ord r i).val a) K m
          (α_ord r a) ((ord r).symm ⟨u, hu⟩)
      else 0 := by rfl
/-- Evaluation of `clusterSICSINR` on a cluster member $u \in \mathcal{U}_r$. -/
@[simp]
theorem clusterSICSINR_of_mem {ρ V : Type*} [DecidableEq V] {N : ℕ}
    (U_set : ρ → Finset V) (ord : (r : ρ) → (Fin N ≃ U_set r))
    (γ_tilde : V → V → ℝ) (γ_hat : ρ → V → V → ℝ) (K : ℕ) (m : ℝ)
    (α_ord : ρ → V → Fin N → ℝ) (r : ρ) {u : V} (a : V) (hu : u ∈ U_set r) :
    clusterSICSINR U_set ord γ_tilde γ_hat K m α_ord r u a =
      sicSINR (fun i ↦ γ_tilde (ord r i).val a) (fun i ↦ γ_hat r (ord r i).val a) K m
        (α_ord r a) ((ord r).symm ⟨u, hu⟩) := by
  simp [clusterSICSINR, hu]

/-- Network-level closed-form optimal per-cluster allocation family assigning each RIS-UAV pair
$(r, a)$ its Proposition 1 vector `optimalRISPartition` with reliability
$C_a = \mathrm{nodeReliability}\ W\ a$. -/
noncomputable def clusterOptimalAlphaOrd {ρ V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (W : V → V → ℝ) (γ_th : ℝ) (U_set : ρ → Finset V)
    (ord : (r : ρ) → (Fin N ≃ U_set r))
    (γ_tilde : V → V → ℝ) (γ_hat : ρ → V → V → ℝ) (K : ℕ) (m : ℝ)
    (r : ρ) (a : V) : Fin N → ℝ :=
  optimalRISPartition (nodeReliability W a) γ_th
    (fun i ↦ γ_tilde (ord r i).val a) (fun i ↦ γ_hat r (ord r i).val a) K m
/-- Definitional unfolding of `clusterOptimalAlphaOrd`. -/
theorem clusterOptimalAlphaOrd_def {ρ V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (W : V → V → ℝ) (γ_th : ℝ) (U_set : ρ → Finset V)
    (ord : (r : ρ) → (Fin N ≃ U_set r))
    (γ_tilde : V → V → ℝ) (γ_hat : ρ → V → V → ℝ) (K : ℕ) (m : ℝ)
    (r : ρ) (a : V) :
    clusterOptimalAlphaOrd W γ_th U_set ord γ_tilde γ_hat K m r a =
      optimalRISPartition (nodeReliability W a) γ_th
        (fun i ↦ γ_tilde (ord r i).val a) (fun i ↦ γ_hat r (ord r i).val a) K m := by rfl

/-- **Joint Problem Feasibility Bridge Theorem**: whenever binary clustering matrices $(Z, X)$
satisfy `ConstraintC1`–`ConstraintC6` and each per-cluster allocation `α_ord r a` satisfies
`IsFeasibleRISPartition (nodeReliability W a) γ_th ...` on $(r, a) \in R_{\mathrm{set}} \times
A_{\mathrm{set}}$, the induced network tuple $(Z, X, \mathrm{clusterRISAlpha})$ satisfies all nine
constraints `IsFeasibleJointProblem` ($\mathrm{C}_1$–$\mathrm{C}_9$) under `clusterSICSINR`. -/
theorem isFeasibleJointProblem_of_clusterRISPartitions
    {ρ V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (W : V → V → ℝ) (R_set : Finset ρ) (U_t : Finset V) (U_set : ρ → Finset V)
    (A_set : Finset V) (U_r : ℕ) (ord : (r : ρ) → (Fin N ≃ U_set r))
    (γ_tilde : V → V → ℝ) (γ_hat : ρ → V → V → ℝ) (K : ℕ) (m γ_th : ℝ)
    {Z X : ρ → V → ℝ} {α_ord : ρ → V → Fin N → ℝ}
    (hC1 : ConstraintC1 R_set U_t Z)
    (hC2 : ConstraintC2 R_set U_t U_r Z)
    (hC3 : ConstraintC3 R_set U_t U_r Z)
    (hC4 : ConstraintC4 R_set A_set X)
    (hC5 : ConstraintC5 R_set A_set X)
    (hC6 : ConstraintC6 R_set U_set A_set Z X)
    (hX_bin : ∀ r ∈ R_set, ∀ a ∈ A_set, X r a = 0 ∨ X r a = 1)
    (hZ_bin : ∀ r ∈ R_set, ∀ u ∈ U_set r, Z r u = 0 ∨ Z r u = 1)
    (hPart : ∀ r ∈ R_set, ∀ a ∈ A_set,
      IsFeasibleRISPartition (nodeReliability W a) γ_th
        (fun i ↦ γ_tilde (ord r i).val a) (fun i ↦ γ_hat r (ord r i).val a) K m (α_ord r a)) :
    IsFeasibleJointProblem W R_set U_t U_set A_set U_r Z X
      (clusterRISAlpha U_set ord α_ord)
      (clusterSICSINR U_set ord γ_tilde γ_hat K m α_ord) γ_th := by
  rw [isFeasibleJointProblem_iff, isFeasibleClusteringSubproblem_iff,
    constraintC7_iff, constraintC8_iff, constraintC9_iff]
  refine ⟨⟨hC1, hC2, hC3, hC4, hC5, hC6, ?_⟩, ?_, ?_⟩
  · intro r hr a ha u hu _hZX
    rw [clusterSICSINR_of_mem _ _ _ _ _ _ _ _ _ hu]
    exact (hPart r hr a ha).1 ((ord r).symm ⟨u, hu⟩)
  · intro r hr a ha
    have hfeas := hPart r hr a ha
    have hle_sum :
        ∑ u ∈ U_set r,
          clusterRISAlpha U_set ord α_ord r a u * Z r u * X r a ≤
        ∑ u ∈ U_set r, clusterRISAlpha U_set ord α_ord r a u := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hα_nonneg : 0 ≤ clusterRISAlpha U_set ord α_ord r a u := by
        rw [clusterRISAlpha_of_mem _ _ _ _ _ hu]
        exact (hfeas.2.1 ((ord r).symm ⟨u, hu⟩)).1
      have hZX_le : Z r u * X r a ≤ 1 := by
        rcases hZ_bin r hr u hu with hZ0 | hZ1 <;> rcases hX_bin r hr a ha with hX0 | hX1
        · simp [hZ0, hX0]
        · simp [hZ0, hX1]
        · simp [hZ1, hX0]
        · simp [hZ1, hX1]
      calc clusterRISAlpha U_set ord α_ord r a u * Z r u * X r a
          = clusterRISAlpha U_set ord α_ord r a u * (Z r u * X r a) := by ring
        _ ≤ clusterRISAlpha U_set ord α_ord r a u * 1 :=
            mul_le_mul_of_nonneg_left hZX_le hα_nonneg
        _ = clusterRISAlpha U_set ord α_ord r a u := mul_one _
    have hsum_eq :
        ∑ u ∈ U_set r, clusterRISAlpha U_set ord α_ord r a u =
          ∑ i : Fin N, α_ord r a i := by
      rw [← Finset.sum_attach (U_set r)]
      refine Fintype.sum_equiv (ord r).symm _ _ fun x ↦ ?_
      simp [x.2]
    linarith [hfeas.2.2]
  · refine ⟨fun r hr a ha u hu ↦ ?_, hX_bin, hZ_bin⟩
    rw [clusterRISAlpha_of_mem _ _ _ _ _ hu]
    exact (hPart r hr a ha).2.1 ((ord r).symm ⟨u, hu⟩)

/-- **Multi-RIS Alternating Step Network Connectivity Dominance Theorem**: across the full multi-RIS
network, replacing any family `α_ord` of feasible threshold-saturated per-cluster RIS allocations by
`clusterOptimalAlphaOrd` monotonically increases `jointConnectivityObjective`. -/
theorem jointConnectivityObjective_le_optimalRISPartitions
    {ρ V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    {W : V → V → ℝ} {L_org : Matrix V V ℝ}
    (hcard : 2 ≤ Fintype.card V)
    (hBdd : BddBelow (laplacianQuadraticForm L_org '' FiedlerSphere V))
    (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    (ord : (r : ρ) → (Fin (N + 1) ≃ U_set r))
    {γ_tilde : V → V → ℝ} {γ_hat : ρ → V → V → ℝ} {K : ℕ} {m γ_th : ℝ}
    {Z X : ρ → V → ℝ} {α_ord : ρ → V → Fin (N + 1) → ℝ}
    (hZ : ∀ r ∈ R_set, ∀ u ∈ U_set r, 0 ≤ Z r u)
    (hX : ∀ r ∈ R_set, ∀ a ∈ A_set, 0 ≤ X r a)
    (hτ : ∀ a ∈ A_set, 0 ≤ nodeReliability W a * γ_th)
    (hγt : ∀ r ∈ R_set, ∀ a ∈ A_set, ∀ i : Fin (N + 1), 0 ≤ γ_tilde (ord r i).val a)
    (hγh : ∀ r ∈ R_set, ∀ a ∈ A_set, ∀ i : Fin (N + 1), 0 < γ_hat r (ord r i).val a)
    (hK : 0 < K) (hm : 0 < m)
    (hfeas : ∀ r ∈ R_set, ∀ a ∈ A_set,
      IsFeasibleRISPartition (nodeReliability W a) γ_th
        (fun i ↦ γ_tilde (ord r i).val a) (fun i ↦ γ_hat r (ord r i).val a) K m (α_ord r a))
    (hsat : ∀ r ∈ R_set, ∀ a ∈ A_set, ∀ i : Fin (N + 1), i ≠ 0 →
      userEffectivePower (fun j ↦ γ_tilde (ord r j).val a) (fun j ↦ γ_hat r (ord r j).val a)
        K m (α_ord r a) i =
      max (nodeReliability W a * γ_th *
        (sicInterference (fun j ↦ γ_tilde (ord r j).val a) (fun j ↦ γ_hat r (ord r j).val a)
          K m (α_ord r a) i + 1)) (γ_tilde (ord r i).val a)) :
    jointConnectivityObjective L_org R_set U_set A_set Z X
        (clusterSICSINR U_set ord γ_tilde γ_hat K m α_ord) ≤
      jointConnectivityObjective L_org R_set U_set A_set Z X
        (clusterSICSINR U_set ord γ_tilde γ_hat K m
          (clusterOptimalAlphaOrd W γ_th U_set ord γ_tilde γ_hat K m)) := by
  refine jointConnectivityObjective_mono_sinr hcard hBdd R_set U_set A_set hZ hX ?_ ?_
  · intro r hr a ha u hu
    rw [clusterSICSINR_of_mem _ _ _ _ _ _ _ _ _ hu]
    exact sicSINR_nonneg K (α_ord r a) ((ord r).symm ⟨u, hu⟩)
      (hγt r hr a ha) (fun i ↦ le_of_lt (hγh r hr a ha i)) (le_of_lt hm)
  · intro r hr a ha u hu
    rw [clusterSICSINR_of_mem _ _ _ _ _ _ _ _ _ hu,
      clusterSICSINR_of_mem _ _ _ _ _ _ _ _ _ hu, clusterOptimalAlphaOrd_def]
    exact (clusterSumSINR_le_optimalRISPartition_of_weaker_threshold
      (hτ a ha) (hγt r hr a ha) (hγh r hr a ha) hK hm (hfeas r hr a ha) (hsat r hr a ha)).1
      ((ord r).symm ⟨u, hu⟩)

end Papers.arxiv_2505_00658
