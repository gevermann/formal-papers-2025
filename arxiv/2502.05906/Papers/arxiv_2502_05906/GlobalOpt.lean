module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio D'Andrea, Marco Scarsini,
   "Strategic Queues with Priority Classes", arXiv:2502.05906 (v2),
   https://arxiv.org/abs/2502.05906. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05906.Model
public import Papers.arxiv_2502_05906.SemiStrategic

import Mathlib.Algebra.Field.GeomSum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Matrix.Basic
import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Strategic Queues with Priority Classes: Global Optimization

This module formalizes Section 5 (`\label{se:global-optimization}`) of Maurizio D'Andrea and
Marco Scarsini, "Strategic Queues with Priority Classes" (`arXiv:2502.05906v2`), in Lean with
standard axioms.

In the unconstrained social planner problem, the planner can admit or expel customers of either
class without priority constraints, giving precedence to the class with higher reward-to-cost
ratio `R_A / C_A > R_B / C_B`. The module develops:

1. **Global planner thresholds (`M_A^*` and `B^*`)**: unique real root characterizations for
   both non-unit and unit traffic intensity, threshold ordering `B^* ≤ M_A^* ≤ n_A^e`, and the
   Hassin LCFS equilibrium equivalence for `B^*`.
2. **Two-dimensional threshold queueing Markov chain**: genuine state space
   `GlobalOptState K_A K_B` encoding `(n_A, n_B)` with `n_B = 0 ∨ n_A + n_B ≤ K_B`, uniformized
   transition kernel `globalOptKernel lamA lamB mu K_A K_B` incorporating class-`B` forced
   reneging on `A`-arrivals when `n_B > 0` and `n_A + n_B = K_B`, existence and uniqueness of
   the stationary distribution `globalOptStationaryPMF` (via Perron–Frobenius irreducibility
   for `λ_B > 0` and support collapse for `λ_B = 0`), and exact cut-balance marginals for `n_A`,
   `n_A + n_B`, and class-`B` throughput.
3. **Two-class social welfare and exact marginal theorems**: stationary expectation formula
   `globalOptWelfare`, exact increment formulas in `K_B` and `K_A`, global right-hand optimality
   of `K_B = B^*` for every fixed `K_A ≥ B^*`, left-hand optimality of `K_A = M_A^*` when
   `λ_B = 0`, and an explicit counterexample showing `(M_A^*, B^*)` fails to maximize two-class
   welfare when `λ_B > 0`.

## Main declarations

* `Papers.«arxiv-2502.05906».globalOptAThreshold`,
  `Papers.«arxiv-2502.05906».globalOptBThreshold`,
  `Papers.«arxiv-2502.05906».globalOptBThreshold_le_AThreshold`,
  `Papers.«arxiv-2502.05906».globalOptBThreshold_lcfs_iff`: global planner thresholds.
* `Papers.«arxiv-2502.05906».GlobalOptState`, `Papers.«arxiv-2502.05906».globalOptKernel`,
  `Papers.«arxiv-2502.05906».existsUnique_globalOptStationaryPMF`,
  `Papers.«arxiv-2502.05906».globalOptStationaryPMF`,
  `Papers.«arxiv-2502.05906».globalOpt_marginalA`,
  `Papers.«arxiv-2502.05906».globalOpt_marginalTot_le`,
  `Papers.«arxiv-2502.05906».globalOpt_marginalTot_gt`,
  `Papers.«arxiv-2502.05906».globalOpt_throughputB`: 2D Markov chain and cut-balance marginals.
* `Papers.«arxiv-2502.05906».globalOptWelfare`,
  `Papers.«arxiv-2502.05906».globalOptWelfare_succ_right_sub`,
  `Papers.«arxiv-2502.05906».globalOptWelfare_maximized_right`,
  `Papers.«arxiv-2502.05906».globalOptWelfare_succ_left_sub`,
  `Papers.«arxiv-2502.05906».globalOptWelfare_maximized_left_of_lamB_zero`,
  `Papers.«arxiv-2502.05906».globalOpt_joint_threshold_counterexample`: welfare and optimality.

## Source correspondence

`arXiv20250314.tex` (`arXiv:2502.05906v2`, Section 5,
`\label{se:global-optimization}`):
* `\label{eq:opt-Naor-A}`: `globalOptAThreshold`, `globalOptAThreshold_unique_real`,
  `globalOptAThreshold_unique_real_piecewise`.
* `\label{eq:opt-threshold-B-tot}`: `globalOptBThreshold`, `globalOptBThreshold_unique_real`,
  `globalOptBThreshold_unique_real_piecewise`, `globalOptBThreshold_lcfs_iff`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_05906

/-! ### 1. Global Planner Thresholds -/

section GlobalOptThresholds

/-- Social planner admission threshold `M_A^*` for class-`A` customers when
`R_A / C_A > R_B / C_B`. -/
noncomputable def globalOptAThreshold (R_A C_A lamA mu : ℝ) : ℕ :=
  naorSocialOptThreshold R_A C_A lamA mu

/-- Definitional expansion of `globalOptAThreshold`. -/
theorem globalOptAThreshold_def (R_A C_A lamA mu : ℝ) :
    globalOptAThreshold R_A C_A lamA mu = naorSocialOptThreshold R_A C_A lamA mu :=
  (rfl)

/-- Social planner total admission and reneging threshold `B^*` for class-`B` customers under
total utilization `ρ = (λ_A + λ_B) / μ`. -/
noncomputable def globalOptBThreshold (R_B C_B lamA lamB mu : ℝ) : ℕ :=
  naorSocialOptThreshold R_B C_B (lamA + lamB) mu

/-- Definitional expansion of `globalOptBThreshold`. -/
theorem globalOptBThreshold_def (R_B C_B lamA lamB mu : ℝ) :
    globalOptBThreshold R_B C_B lamA lamB mu = naorSocialOptThreshold R_B C_B (lamA + lamB) mu :=
  (rfl)

/-- Unique nonnegative real root `n_A^*` of `γ(λ_A / μ, n_A^*) = R_A μ / C_A`. -/
theorem globalOptAThreshold_unique_real {R_A C_A lamA mu : ℝ} (hRA : 0 ≤ R_A) (hCA : 0 < C_A)
    (hlamA : 0 < lamA) (hmu : 0 < mu) :
    ∃! x : ℝ, 0 ≤ x ∧ gamma (lamA / mu) x = R_A * mu / C_A :=
  existsUnique_gamma_eq (div_pos hlamA hmu) (div_nonneg (mul_nonneg hRA hmu.le) hCA.le)

/-- Piecewise unique real root characterization of `\label{eq:opt-Naor-A}` for both `ρ_A ≠ 1`
and `ρ_A = 1`. -/
theorem globalOptAThreshold_unique_real_piecewise {R_A C_A lamA mu : ℝ} (hRA : 0 ≤ R_A)
    (hCA : 0 < C_A) (hlamA : 0 < lamA) (hmu : 0 < mu) :
    ∃! x : ℝ, 0 ≤ x ∧
      (if lamA / mu = 1 then x * (x + 1) / 2
      else (x * (1 - lamA / mu) - (lamA / mu) * (1 - (lamA / mu) ^ x)) /
        (1 - lamA / mu) ^ 2) = R_A * mu / C_A := by
  simpa only [← gamma_def] using globalOptAThreshold_unique_real hRA hCA hlamA hmu

/-- Real root equation `\label{eq:opt-Naor-A}` satisfied by `gammaThreshold (λ_A / μ) (R_A μ / C_A)`
in both `ρ_A ≠ 1` and `ρ_A = 1` regimes. -/
theorem globalOptAThreshold_real_eq {R_A C_A lamA mu : ℝ} (hRA : 0 ≤ R_A) (hCA : 0 < C_A)
    (hlamA : 0 < lamA) (hmu : 0 < mu) :
    let x := gammaThreshold (lamA / mu) (R_A * mu / C_A)
    (lamA / mu ≠ 1 →
      (x * (1 - lamA / mu) - (lamA / mu) * (1 - (lamA / mu) ^ x)) /
        (1 - lamA / mu) ^ 2 = R_A * mu / C_A) ∧
    (lamA / mu = 1 → x * (x + 1) / 2 = R_A * mu / C_A) := by
  have hgam : gamma (lamA / mu) (gammaThreshold (lamA / mu) (R_A * mu / C_A)) =
      R_A * mu / C_A :=
    gamma_gammaThreshold (div_pos hlamA hmu) (div_nonneg (mul_nonneg hRA hmu.le) hCA.le)
  refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
  · rwa [gamma_eq_of_ne_one hne] at hgam
  · rw [gamma_def, ite_eq_left heq] at hgam; exact hgam

/-- Unique nonnegative real root `n^*` of `γ((λ_A + λ_B) / μ, n^*) = R_B μ / C_B`. -/
theorem globalOptBThreshold_unique_real {R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B) (hCB : 0 < C_B)
    (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) :
    ∃! x : ℝ, 0 ≤ x ∧ gamma ((lamA + lamB) / mu) x = R_B * mu / C_B :=
  existsUnique_gamma_eq (div_pos (add_pos_of_pos_of_nonneg hlamA hlamB) hmu)
    (div_nonneg (mul_nonneg hRB hmu.le) hCB.le)

/-- Piecewise unique real root characterization of `\label{eq:opt-threshold-B-tot}` for both
`ρ ≠ 1` and `ρ = 1`. -/
theorem globalOptBThreshold_unique_real_piecewise {R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B)
    (hCB : 0 < C_B) (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) :
    ∃! x : ℝ, 0 ≤ x ∧
      (if (lamA + lamB) / mu = 1 then x * (x + 1) / 2
      else (x * (1 - (lamA + lamB) / mu) -
        ((lamA + lamB) / mu) * (1 - ((lamA + lamB) / mu) ^ x)) /
        (1 - (lamA + lamB) / mu) ^ 2) = R_B * mu / C_B := by
  simpa only [← gamma_def] using globalOptBThreshold_unique_real hRB hCB hlamA hlamB hmu

/-- Real root equation `\label{eq:opt-threshold-B-tot}` satisfied by
`gammaThreshold ((λ_A + λ_B) / μ) (R_B μ / C_B)` in both `ρ ≠ 1` and `ρ = 1` regimes. -/
theorem globalOptBThreshold_real_eq {R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B) (hCB : 0 < C_B)
    (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) :
    let ρ := (lamA + lamB) / mu
    let x := gammaThreshold ρ (R_B * mu / C_B)
    (ρ ≠ 1 → (x * (1 - ρ) - ρ * (1 - ρ ^ x)) / (1 - ρ) ^ 2 = R_B * mu / C_B) ∧
    (ρ = 1 → x * (x + 1) / 2 = R_B * mu / C_B) := by
  have hgam : gamma ((lamA + lamB) / mu)
      (gammaThreshold ((lamA + lamB) / mu) (R_B * mu / C_B)) = R_B * mu / C_B :=
    gamma_gammaThreshold (div_pos (add_pos_of_pos_of_nonneg hlamA hlamB) hmu)
      (div_nonneg (mul_nonneg hRB hmu.le) hCB.le)
  refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
  · rwa [gamma_eq_of_ne_one hne] at hgam
  · rw [gamma_def, ite_eq_left heq] at hgam; exact hgam

/-- Threshold ordering `B^* ≤ M_A^*` when `R_B / C_B < R_A / C_A`. -/
theorem globalOptBThreshold_le_AThreshold {R_B C_B R_A C_A lamA lamB mu : ℝ} (hRB : 0 ≤ R_B)
    (hCB : 0 < C_B) (hRA : 0 < R_A) (hCA : 0 < C_A) (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) (hRatio : R_B / C_B < R_A / C_A) :
    globalOptBThreshold R_B C_B lamA lamB mu ≤ globalOptAThreshold R_A C_A lamA mu := by
  set B := globalOptBThreshold R_B C_B lamA lamB mu
  set ρA : ℝ := lamA / mu
  set ρ : ℝ := (lamA + lamB) / mu
  have hρA_pos : 0 < ρA := div_pos hlamA hmu
  have hρ_pos : 0 < ρ := div_pos (add_pos_of_pos_of_nonneg hlamA hlamB) hmu
  have hρ_le : ρA ≤ ρ := div_le_div_of_nonneg_right (by linarith) hmu.le
  set xB : ℝ := gammaThreshold ρ (R_B * mu / C_B)
  set xA : ℝ := gammaThreshold ρA (R_A * mu / C_A)
  have hxB_nn : 0 ≤ xB := gammaThreshold_nonneg ρ (R_B * mu / C_B)
  have hxA_nn : 0 ≤ xA := gammaThreshold_nonneg ρA (R_A * mu / C_A)
  have hB_eq : B = Nat.floor xB := by
    rw [show B = globalOptBThreshold R_B C_B lamA lamB mu from rfl,
      globalOptBThreshold_def, naorSocialOptThreshold_def]
  have hB_le_xB : (B : ℝ) ≤ xB := by rw [hB_eq]; exact Nat.floor_le hxB_nn
  have hRC_le : R_B * mu / C_B ≤ R_A * mu / C_A := by
    have h1 : R_B / C_B * mu ≤ R_A / C_A * mu := mul_le_mul_of_nonneg_right hRatio.le hmu.le
    simpa only [div_mul_eq_mul_div] using h1
  have hgam_le : gamma ρA (B : ℝ) ≤ gamma ρA xA := calc
    gamma ρA (B : ℝ) ≤ gamma ρ (B : ℝ) := gamma_le_gamma_of_le_nat hρA_pos.le hρ_le B
    _ ≤ gamma ρ xB := (strictMonoOn_gamma hρ_pos).monotoneOn (Nat.cast_nonneg B) hxB_nn hB_le_xB
    _ = R_B * mu / C_B :=
        gamma_gammaThreshold hρ_pos (div_nonneg (mul_nonneg hRB hmu.le) hCB.le)
    _ ≤ R_A * mu / C_A := hRC_le
    _ = gamma ρA xA :=
        (gamma_gammaThreshold hρA_pos (div_nonneg (mul_nonneg hRA.le hmu.le) hCA.le)).symm
  have hBxA : (B : ℝ) ≤ xA := by
    by_contra! hgt
    have hlt := strictMonoOn_gamma hρA_pos hxA_nn (Nat.cast_nonneg B) hgt
    linarith
  rw [globalOptAThreshold_def, naorSocialOptThreshold_def]
  exact Nat.le_floor hBxA

/-- Threshold ordering `M_A^* ≤ naorEquilibriumThreshold R_A mu C_A`. -/
theorem globalOptAThreshold_le_equilibrium {R_A C_A lamA mu : ℝ} (hRA : 0 ≤ R_A) (hCA : 0 < C_A)
    (hlamA : 0 < lamA) (hmu : 0 < mu) :
    globalOptAThreshold R_A C_A lamA mu ≤ naorEquilibriumThreshold R_A mu C_A :=
  naorSocialOptThreshold_le_equilibrium hRA hCA hlamA hmu

/-- Threshold ordering `B^* ≤ naorEquilibriumThreshold R_A mu C_A` when `R_B / C_B < R_A / C_A`. -/
theorem globalOptBThreshold_le_equilibrium {R_B C_B R_A C_A lamA lamB mu : ℝ} (hRB : 0 ≤ R_B)
    (hCB : 0 < C_B) (hRA : 0 < R_A) (hCA : 0 < C_A) (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) (hRatio : R_B / C_B < R_A / C_A) :
    globalOptBThreshold R_B C_B lamA lamB mu ≤ naorEquilibriumThreshold R_A mu C_A :=
  (globalOptBThreshold_le_AThreshold hRB hCB hRA hCA hlamA hlamB hmu hRatio).trans
    (globalOptAThreshold_le_equilibrium hRA.le hCA hlamA hmu)

/-- Hassin LCFS equivalence: a customer facing arrival rate `λ_A + λ_B` and service rate `μ` in
LCFS regime has nonnegative expected payoff at position `n` iff `n ≤ B^*`. -/
theorem globalOptBThreshold_lcfs_iff {R_B C_B lamA lamB mu : ℝ} (hRB : 0 ≤ R_B) (hCB : 0 < C_B)
    (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB) (hmu : 0 < mu) (n : ℕ) :
    0 ≤ semiStratPayoff R_B C_B (lamA + lamB) mu n ↔
      n ≤ globalOptBThreshold R_B C_B lamA lamB mu := by
  have hlam : 0 < lamA + lamB := add_pos_of_pos_of_nonneg hlamA hlamB
  rw [theoNetBenefitSemiStrat hRB hCB hlam hmu n,
    semiStratEquilibriumThreshold_eq_naorSocialOpt, globalOptBThreshold_def]

end GlobalOptThresholds

/-! ### 2. Two-Dimensional Threshold Queueing Markov Chain -/

section GlobalOptMarkovChain

/-- Finite state space of the global-optimization threshold policy `(K_A, K_B)`, consisting of pairs
`(n_A, n_B) ∈ Fin (K_A + 1) × Fin (K_B + 1)` satisfying `n_B = 0 ∨ n_A + n_B ≤ K_B`. -/
abbrev GlobalOptState (K_A K_B : ℕ) : Type :=
  {q : Fin (K_A + 1) × Fin (K_B + 1) // q.2.1 = 0 ∨ q.1.1 + q.2.1 ≤ K_B}

/-- Empty state `(0, 0)` in `GlobalOptState K_A K_B`. -/
def globalOptZero (K_A K_B : ℕ) : GlobalOptState K_A K_B :=
  ⟨(0, 0), Or.inl rfl⟩

/-- `GlobalOptState K_A K_B` is always nonempty, witnessed by `(0, 0)`. -/
theorem globalOptState_nonempty (K_A K_B : ℕ) : Nonempty (GlobalOptState K_A K_B) :=
  ⟨globalOptZero K_A K_B⟩

/-- Class-`A` arrival transition on `GlobalOptState K_A K_B`: if `n_A = K_A`, stay; else if
`n_B = 0 ∨ n_A + n_B < K_B`, move to `(n_A + 1, n_B)`; else (`n_B > 0 ∧ n_A + n_B = K_B`), move to
`(n_A + 1, n_B - 1)` forcing one `B`-customer to renege. -/
def globalOptStepA (K_A K_B : ℕ) (q : GlobalOptState K_A K_B) : GlobalOptState K_A K_B :=
  if hK : q.1.1.1 < K_A then
    if hB : q.1.2.1 = 0 ∨ q.1.1.1 + q.1.2.1 < K_B then
      ⟨(⟨q.1.1.1 + 1, Nat.succ_lt_succ hK⟩, q.1.2), by
        rcases hB with h0 | hlt
        · exact Or.inl h0
        · exact Or.inr (by dsimp only; omega)⟩
    else
      ⟨(⟨q.1.1.1 + 1, Nat.succ_lt_succ hK⟩, ⟨q.1.2.1 - 1, by omega⟩), by
        have hq := q.2
        dsimp only at hq ⊢
        omega⟩
  else q

/-- Class-`B` arrival transition on `GlobalOptState K_A K_B`: admit the newcomer as `(n_A, n_B + 1)`
when `n_A + n_B < K_B`, and balk otherwise. -/
def globalOptStepB (K_A K_B : ℕ) (q : GlobalOptState K_A K_B) : GlobalOptState K_A K_B :=
  if hlt : q.1.1.1 + q.1.2.1 < K_B then
    ⟨(q.1.1, ⟨q.1.2.1 + 1, by omega⟩), Or.inr (by dsimp only; omega)⟩
  else q

/-- Service completion transition on `GlobalOptState K_A K_B`: serve class-`A` first if
`n_A > 0`, otherwise serve class-`B` if `n_B > 0`, otherwise remain at `(0, 0)`. -/
def globalOptStepS (K_A K_B : ℕ) (q : GlobalOptState K_A K_B) : GlobalOptState K_A K_B :=
  if hA : 0 < q.1.1.1 then
    ⟨(⟨q.1.1.1 - 1, by omega⟩, q.1.2), by
      have hq := q.2
      dsimp only at hq ⊢
      rcases hq with h0 | hle
      · exact Or.inl h0
      · exact Or.inr (by omega)⟩
  else if hB : 0 < q.1.2.1 then
    ⟨(q.1.1, ⟨q.1.2.1 - 1, by omega⟩), by
      have hq := q.2
      dsimp only at hq ⊢
      rcases hq with h0 | hle
      · exact absurd h0 hB.ne'
      · exact Or.inr (by omega)⟩
  else q

@[simp]
private lemma globalOptStepA_nA (K_A K_B : ℕ) (q : GlobalOptState K_A K_B) :
    (globalOptStepA K_A K_B q).1.1.1 =
      if q.1.1.1 < K_A then q.1.1.1 + 1 else q.1.1.1 := by
  rw [globalOptStepA]
  split_ifs <;> rfl

@[simp]
private lemma globalOptStepA_nB (K_A K_B : ℕ) (q : GlobalOptState K_A K_B) :
    (globalOptStepA K_A K_B q).1.2.1 =
      if q.1.1.1 < K_A then
        if q.1.2.1 = 0 ∨ q.1.1.1 + q.1.2.1 < K_B then q.1.2.1 else q.1.2.1 - 1
      else q.1.2.1 := by
  rw [globalOptStepA]
  split_ifs <;> rfl

@[simp]
private lemma globalOptStepB_nA (K_A K_B : ℕ) (q : GlobalOptState K_A K_B) :
    (globalOptStepB K_A K_B q).1.1.1 = q.1.1.1 := by
  rw [globalOptStepB]
  split_ifs <;> rfl

@[simp]
private lemma globalOptStepB_nB (K_A K_B : ℕ) (q : GlobalOptState K_A K_B) :
    (globalOptStepB K_A K_B q).1.2.1 =
      if q.1.1.1 + q.1.2.1 < K_B then q.1.2.1 + 1 else q.1.2.1 := by
  rw [globalOptStepB]
  split_ifs <;> rfl

@[simp]
private lemma globalOptStepS_nA (K_A K_B : ℕ) (q : GlobalOptState K_A K_B) :
    (globalOptStepS K_A K_B q).1.1.1 =
      if 0 < q.1.1.1 then q.1.1.1 - 1 else q.1.1.1 := by
  rw [globalOptStepS]
  split_ifs <;> rfl

@[simp]
private lemma globalOptStepS_nB (K_A K_B : ℕ) (q : GlobalOptState K_A K_B) :
    (globalOptStepS K_A K_B q).1.2.1 =
      if 0 < q.1.1.1 then q.1.2.1
      else if 0 < q.1.2.1 then q.1.2.1 - 1 else q.1.2.1 := by
  rw [globalOptStepS]
  split_ifs <;> rfl

/-- Uniformized transition row PMF on `GlobalOptState K_A K_B` with rates `λ_A`, `λ_B`, `μ`,
defaulting to `PMF.pure q` outside `0 < λ_A ∧ 0 ≤ λ_B ∧ 0 < μ`. -/
noncomputable def globalOptRowPMF (lamA lamB mu : ℝ) (K_A K_B : ℕ)
    (q : GlobalOptState K_A K_B) : PMF (GlobalOptState K_A K_B) :=
  if h : 0 < lamA ∧ 0 ≤ lamB ∧ 0 < mu then
    let r : ℝ := lamA + lamB + mu
    let hr : 0 < r := by linarith [h.1, h.2.1, h.2.2]
    let w : Fin 3 → ℝ≥0∞
      | 0 => ENNReal.ofReal (lamA / r)
      | 1 => ENNReal.ofReal (lamB / r)
      | 2 => ENNReal.ofReal (mu / r)
    (PMF.ofFintype w (by
      rw [Fin.sum_univ_three]
      dsimp only [w]
      rw [← ENNReal.ofReal_add (div_nonneg h.1.le hr.le) (div_nonneg h.2.1 hr.le),
        ← ENNReal.ofReal_add (add_nonneg (div_nonneg h.1.le hr.le) (div_nonneg h.2.1 hr.le))
          (div_nonneg h.2.2.le hr.le)]
      have h1 : lamA / r + lamB / r + mu / r = 1 := by
        calc
          lamA / r + lamB / r + mu / r = (lamA + lamB + mu) / r := by ring
          _ = 1 := div_self hr.ne'
      rw [h1, ENNReal.ofReal_one])).map
      (fun c : Fin 3 ↦ match c with
        | 0 => globalOptStepA K_A K_B q
        | 1 => globalOptStepB K_A K_B q
        | 2 => globalOptStepS K_A K_B q)
  else PMF.pure q

/-- Uniformized Markov transition kernel of the two-dimensional threshold queue. -/
noncomputable def globalOptKernel (lamA lamB mu : ℝ) (K_A K_B : ℕ) :
    Kernel (GlobalOptState K_A K_B) (GlobalOptState K_A K_B) :=
  Kernel.ofPMF (globalOptRowPMF lamA lamB mu K_A K_B)

/-- Definitional expansion of `globalOptKernel`. -/
theorem globalOptKernel_def (lamA lamB mu : ℝ) (K_A K_B : ℕ) :
    globalOptKernel lamA lamB mu K_A K_B = Kernel.ofPMF (globalOptRowPMF lamA lamB mu K_A K_B) :=
  (rfl)

instance (lamA lamB mu : ℝ) (K_A K_B : ℕ) :
    IsMarkovKernel (globalOptKernel lamA lamB mu K_A K_B) := by
  rw [globalOptKernel_def]
  infer_instance

/-- Singleton transition mass of `globalOptKernel`. -/
theorem globalOptKernel_apply_singleton (lamA lamB mu : ℝ) (K_A K_B : ℕ)
    (q q' : GlobalOptState K_A K_B) :
    globalOptKernel lamA lamB mu K_A K_B q {q'} = globalOptRowPMF lamA lamB mu K_A K_B q q' := by
  rw [globalOptKernel_def]
  exact Kernel.ofPMF_apply_singleton _ q q'

/-- Pointwise evaluation of `globalOptRowPMF` when `0 < λ_A`, `0 ≤ λ_B`, `0 < μ`. -/
theorem globalOptRowPMF_apply {lamA lamB mu : ℝ} (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) (K_A K_B : ℕ) (q q' : GlobalOptState K_A K_B) :
    globalOptRowPMF lamA lamB mu K_A K_B q q' =
      (if q' = globalOptStepA K_A K_B q then
          ENNReal.ofReal (lamA / (lamA + lamB + mu)) else 0) +
      (if q' = globalOptStepB K_A K_B q then
          ENNReal.ofReal (lamB / (lamA + lamB + mu)) else 0) +
      (if q' = globalOptStepS K_A K_B q then
          ENNReal.ofReal (mu / (lamA + lamB + mu)) else 0) := by
  classical
  have h : 0 < lamA ∧ 0 ≤ lamB ∧ 0 < mu := ⟨hlamA, hlamB, hmu⟩
  rw [globalOptRowPMF, dite_eq_left h]
  simp only [PMF.map_apply, tsum_fintype, Fin.sum_univ_three, PMF.ofFintype_apply]

/-- Real-valued entry of `globalOptRowPMF` when `0 < λ_A`, `0 ≤ λ_B`, `0 < μ`. -/
theorem globalOptRowPMF_toReal {lamA lamB mu : ℝ} (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) (K_A K_B : ℕ) (q q' : GlobalOptState K_A K_B) :
    (globalOptRowPMF lamA lamB mu K_A K_B q q').toReal =
      (if q' = globalOptStepA K_A K_B q then lamA / (lamA + lamB + mu) else 0) +
      (if q' = globalOptStepB K_A K_B q then lamB / (lamA + lamB + mu) else 0) +
      (if q' = globalOptStepS K_A K_B q then mu / (lamA + lamB + mu) else 0) := by
  have hr : 0 < lamA + lamB + mu := by linarith
  have h1 : (if q' = globalOptStepA K_A K_B q then
      ENNReal.ofReal (lamA / (lamA + lamB + mu)) else 0) ≠ ⊤ := by split_ifs <;> simp
  have h2 : (if q' = globalOptStepB K_A K_B q then
      ENNReal.ofReal (lamB / (lamA + lamB + mu)) else 0) ≠ ⊤ := by split_ifs <;> simp
  have h3 : (if q' = globalOptStepS K_A K_B q then
      ENNReal.ofReal (mu / (lamA + lamB + mu)) else 0) ≠ ⊤ := by split_ifs <;> simp
  rw [globalOptRowPMF_apply hlamA hlamB hmu,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) h3, ENNReal.toReal_add h1 h2]
  congr 1
  · congr 1
    · split_ifs <;> simp [ENNReal.toReal_ofReal (div_nonneg hlamA.le hr.le)]
    · split_ifs <;> simp [ENNReal.toReal_ofReal (div_nonneg hlamB hr.le)]
  · split_ifs <;> simp [ENNReal.toReal_ofReal (div_nonneg hmu.le hr.le)]

private noncomputable def globalOptMatrix (lamA lamB mu : ℝ) (K_A K_B : ℕ) :
    Matrix (GlobalOptState K_A K_B) (GlobalOptState K_A K_B) ℝ :=
  fun x y ↦ (globalOptRowPMF lamA lamB mu K_A K_B x y).toReal

private lemma globalOptMatrix_nonneg (lamA lamB mu : ℝ) (K_A K_B : ℕ)
    (x y : GlobalOptState K_A K_B) : 0 ≤ globalOptMatrix lamA lamB mu K_A K_B x y :=
  ENNReal.toReal_nonneg

private lemma globalOptMatrix_mulVec_one (lamA lamB mu : ℝ) (K_A K_B : ℕ) :
    Matrix.mulVec (globalOptMatrix lamA lamB mu K_A K_B) (1 : GlobalOptState K_A K_B → ℝ) = 1 := by
  ext x
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, globalOptMatrix]
  rw [← ENNReal.toReal_sum (fun y _ ↦ (globalOptRowPMF lamA lamB mu K_A K_B x).apply_ne_top y)]
  have hsum : ∑ y : GlobalOptState K_A K_B, globalOptRowPMF lamA lamB mu K_A K_B x y = 1 := by
    simpa only [tsum_fintype] using (globalOptRowPMF lamA lamB mu K_A K_B x).tsum_coe
  rw [hsum, ENNReal.toReal_one]

private lemma globalOptKernel_invariant_iff_vecMul (lamA lamB mu : ℝ) (K_A K_B : ℕ)
    (π : PMF (GlobalOptState K_A K_B)) :
    (globalOptKernel lamA lamB mu K_A K_B).Invariant π.toMeasure ↔
      Matrix.vecMul (fun x ↦ (π x).toReal) (globalOptMatrix lamA lamB mu K_A K_B) =
        fun x ↦ (π x).toReal := by
  rw [globalOptKernel_def, Kernel.invariant_ofPMF_toMeasure_iff]
  constructor
  · intro h
    ext y
    have hy := congrArg ENNReal.toReal (h y)
    rw [tsum_fintype, ENNReal.toReal_sum (fun x _ ↦
      ENNReal.mul_ne_top (π.apply_ne_top x) ((globalOptRowPMF _ _ _ _ _ x).apply_ne_top y))] at hy
    simpa only [Matrix.vecMul, dotProduct, globalOptMatrix, ENNReal.toReal_mul] using hy
  · intro h y
    have hy := congrFun h y
    simp only [Matrix.vecMul, dotProduct, globalOptMatrix] at hy
    rw [tsum_fintype]
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.mpr fun x _ ↦
      ENNReal.mul_ne_top (π.apply_ne_top x)
        ((globalOptRowPMF _ _ _ _ _ x).apply_ne_top y)) (π.apply_ne_top y)).mp
    rw [ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (π.apply_ne_top x)
      ((globalOptRowPMF _ _ _ _ _ x).apply_ne_top y))]
    simpa only [ENNReal.toReal_mul] using hy

private lemma globalOptMatrix_stepA_pos {lamA lamB mu : ℝ} (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) (K_A K_B : ℕ) (q : GlobalOptState K_A K_B) :
    0 < globalOptMatrix lamA lamB mu K_A K_B q (globalOptStepA K_A K_B q) := by
  have hr : 0 < lamA + lamB + mu := by linarith
  have hp : 0 < lamA / (lamA + lamB + mu) := div_pos hlamA hr
  rw [globalOptMatrix, globalOptRowPMF_toReal hlamA hlamB hmu]
  simp only [↓reduceIte]
  have h2 : 0 ≤ if globalOptStepA K_A K_B q = globalOptStepB K_A K_B q then
      lamB / (lamA + lamB + mu) else 0 := by
    split_ifs <;> [exact div_nonneg hlamB hr.le; exact le_rfl]
  have h3 : 0 ≤ if globalOptStepA K_A K_B q = globalOptStepS K_A K_B q then
      mu / (lamA + lamB + mu) else 0 := by
    split_ifs <;> [exact div_nonneg hmu.le hr.le; exact le_rfl]
  linarith

private lemma globalOptMatrix_stepB_pos {lamA lamB mu : ℝ} (hlamA : 0 < lamA) (hlamB : 0 < lamB)
    (hmu : 0 < mu) (K_A K_B : ℕ) (q : GlobalOptState K_A K_B) :
    0 < globalOptMatrix lamA lamB mu K_A K_B q (globalOptStepB K_A K_B q) := by
  have hr : 0 < lamA + lamB + mu := by linarith
  have hp : 0 < lamB / (lamA + lamB + mu) := div_pos hlamB hr
  rw [globalOptMatrix, globalOptRowPMF_toReal hlamA hlamB.le hmu]
  simp only [↓reduceIte]
  have h1 : 0 ≤ if globalOptStepB K_A K_B q = globalOptStepA K_A K_B q then
      lamA / (lamA + lamB + mu) else 0 := by
    split_ifs <;> [exact div_nonneg hlamA.le hr.le; exact le_rfl]
  have h3 : 0 ≤ if globalOptStepB K_A K_B q = globalOptStepS K_A K_B q then
      mu / (lamA + lamB + mu) else 0 := by
    split_ifs <;> [exact div_nonneg hmu.le hr.le; exact le_rfl]
  linarith

private lemma globalOptMatrix_stepS_pos {lamA lamB mu : ℝ} (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) (K_A K_B : ℕ) (q : GlobalOptState K_A K_B) :
    0 < globalOptMatrix lamA lamB mu K_A K_B q (globalOptStepS K_A K_B q) := by
  have hr : 0 < lamA + lamB + mu := by linarith
  have hp : 0 < mu / (lamA + lamB + mu) := div_pos hmu hr
  rw [globalOptMatrix, globalOptRowPMF_toReal hlamA hlamB hmu]
  simp only [↓reduceIte]
  have h1 : 0 ≤ if globalOptStepS K_A K_B q = globalOptStepA K_A K_B q then
      lamA / (lamA + lamB + mu) else 0 := by
    split_ifs <;> [exact div_nonneg hlamA.le hr.le; exact le_rfl]
  have h2 : 0 ≤ if globalOptStepS K_A K_B q = globalOptStepB K_A K_B q then
      lamB / (lamA + lamB + mu) else 0 := by
    split_ifs <;> [exact div_nonneg hlamB hr.le; exact le_rfl]
  linarith

private lemma isIrreducible_globalOptMatrix {lamA lamB mu : ℝ} (hlamA : 0 < lamA) (hlamB : 0 < lamB)
    (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A) :
    (globalOptMatrix lamA lamB mu K_A K_B).IsIrreducible := by
  set P := globalOptMatrix lamA lamB mu K_A K_B
  let _ : Quiver (GlobalOptState K_A K_B) := P.toQuiver
  have hto : ∀ s : ℕ, ∀ x : GlobalOptState K_A K_B, x.1.1.1 + x.1.2.1 = s →
      Nonempty (Quiver.Path x (globalOptZero K_A K_B)) := by
    intro s
    induction s with
    | zero =>
      intro x hx
      have hx_eq : x = globalOptZero K_A K_B := by
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;>
          simp only [globalOptZero, Fin.val_zero] <;> omega
      exact ⟨hx_eq ▸ Quiver.Path.nil⟩
    | succ s ih =>
      intro x hx
      let y := globalOptStepS K_A K_B x
      have hy_sum : y.1.1.1 + y.1.2.1 = s := by
        dsimp only [y]; rw [globalOptStepS_nA, globalOptStepS_nB]; split_ifs <;> omega
      obtain ⟨p⟩ := ih y hy_sum
      exact ⟨(Quiver.Path.nil.cons (PLift.up (globalOptMatrix_stepS_pos hlamA hlamB.le hmu
        K_A K_B x))).comp p⟩
  have hpathA0 : ∀ i : ℕ, (hi : i ≤ K_A) →
      Nonempty (Quiver.Path (globalOptZero K_A K_B)
        ⟨(⟨i, Nat.lt_succ_of_le hi⟩, (0 : Fin (K_B + 1))), Or.inl rfl⟩) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨Quiver.Path.nil⟩
    | succ i ih =>
      intro hi
      obtain ⟨p⟩ := ih (Nat.le_of_succ_le hi)
      let qi : GlobalOptState K_A K_B :=
        ⟨(⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩, 0), Or.inl rfl⟩
      have hstep : globalOptStepA K_A K_B qi =
          ⟨(⟨i + 1, Nat.lt_succ_of_le hi⟩, (0 : Fin (K_B + 1))), Or.inl rfl⟩ := by
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
        · simp only [qi, globalOptStepA_nA, ite_eq_left (by omega : i < K_A)]
        · simp only [qi, globalOptStepA_nB, Fin.val_zero, true_or, ↓reduceIte]
          split_ifs <;> rfl
      exact ⟨p.cons (PLift.up (hstep ▸ globalOptMatrix_stepA_pos hlamA hlamB.le hmu K_A K_B qi))⟩
  have hpath0B : ∀ j : ℕ, (hj : j ≤ K_B) →
      Nonempty (Quiver.Path (globalOptZero K_A K_B)
        ⟨((0 : Fin (K_A + 1)), ⟨j, Nat.lt_succ_of_le hj⟩),
          Or.inr (by simp only [Fin.val_zero, zero_add]; exact hj)⟩) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hq : globalOptZero K_A K_B =
          ⟨((0 : Fin (K_A + 1)), ⟨0, Nat.lt_succ_of_le hj⟩),
            Or.inr (by simp only [Fin.val_zero, zero_add]; exact hj)⟩ := Subtype.ext rfl
      exact ⟨hq ▸ Quiver.Path.nil⟩
    | succ j ih =>
      intro hj
      obtain ⟨p⟩ := ih (Nat.le_of_succ_le hj)
      let qj : GlobalOptState K_A K_B :=
        ⟨((0 : Fin (K_A + 1)), ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩),
          Or.inr (by simp only [Fin.val_zero, zero_add]; exact Nat.le_of_succ_le hj)⟩
      have hstep : globalOptStepB K_A K_B qj =
          ⟨((0 : Fin (K_A + 1)), ⟨j + 1, Nat.lt_succ_of_le hj⟩),
            Or.inr (by simp only [Fin.val_zero, zero_add]; exact hj)⟩ := by
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
        · simp only [qj, globalOptStepB_nA, Fin.val_zero]
        · simp only [qj, globalOptStepB_nB, Fin.val_zero, zero_add,
            ite_eq_left (by omega : j < K_B)]
      exact ⟨p.cons (PLift.up (hstep ▸ globalOptMatrix_stepB_pos hlamA hlamB hmu K_A K_B qj))⟩
  have hpathAB : ∀ j i : ℕ, (hj : j ≤ K_B) → (hij : i + j ≤ K_B) →
      Nonempty (Quiver.Path
        (⟨((0 : Fin (K_A + 1)), ⟨j, Nat.lt_succ_of_le hj⟩),
          Or.inr (by simp only [Fin.val_zero, zero_add]; exact hj)⟩ : GlobalOptState K_A K_B)
        (⟨(⟨i, Nat.lt_succ_of_le (by omega)⟩, ⟨j, Nat.lt_succ_of_le hj⟩), Or.inr hij⟩ :
          GlobalOptState K_A K_B)) := by
    intro j i hj
    induction i with
    | zero =>
      intro hij
      have hq : (⟨((0 : Fin (K_A + 1)), ⟨j, Nat.lt_succ_of_le hj⟩),
          Or.inr (by simp only [Fin.val_zero, zero_add]; exact hj)⟩ : GlobalOptState K_A K_B) =
          ⟨(⟨0, Nat.lt_succ_of_le (by omega)⟩, ⟨j, Nat.lt_succ_of_le hj⟩), Or.inr hij⟩ :=
        Subtype.ext rfl
      exact ⟨hq ▸ Quiver.Path.nil⟩
    | succ i ih =>
      intro hij
      obtain ⟨p⟩ := ih (by omega)
      let qij : GlobalOptState K_A K_B :=
        ⟨(⟨i, Nat.lt_succ_of_le (by omega)⟩, ⟨j, Nat.lt_succ_of_le hj⟩),
          Or.inr (by dsimp only; omega)⟩
      have hltA : qij.1.1.1 < K_A := by dsimp only [qij]; omega
      have hltB : qij.1.2.1 = 0 ∨ qij.1.1.1 + qij.1.2.1 < K_B :=
        Or.inr (by dsimp only [qij]; omega)
      have hstep : globalOptStepA K_A K_B qij =
          ⟨(⟨i + 1, Nat.lt_succ_of_le (by omega)⟩, ⟨j, Nat.lt_succ_of_le hj⟩), Or.inr hij⟩ := by
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
        · simp only [globalOptStepA_nA, ite_eq_left hltA]; rfl
        · simp only [globalOptStepA_nB, ite_eq_left hltA, ite_eq_left hltB]; rfl
      exact ⟨p.cons (PLift.up (hstep ▸ globalOptMatrix_stepA_pos hlamA hlamB.le hmu K_A K_B qij))⟩
  have hfrom : ∀ y : GlobalOptState K_A K_B,
      Nonempty (Quiver.Path (globalOptZero K_A K_B) y) := by
    intro y
    rcases y.2 with hy0 | hyB
    · obtain ⟨p⟩ := hpathA0 y.1.1.1 (Nat.le_of_lt_succ y.1.1.isLt)
      have hy_eq : (⟨(⟨y.1.1.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ y.1.1.isLt)⟩,
          (0 : Fin (K_B + 1))), Or.inl rfl⟩ : GlobalOptState K_A K_B) = y := by
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
        · rfl
        · simpa only [Fin.val_zero] using hy0.symm
      exact ⟨hy_eq ▸ p⟩
    · have hj : y.1.2.1 ≤ K_B := Nat.le_of_lt_succ y.1.2.isLt
      obtain ⟨p1⟩ := hpath0B y.1.2.1 hj
      obtain ⟨p2⟩ := hpathAB y.1.2.1 y.1.1.1 hj hyB
      have hy_eq : (⟨(⟨y.1.1.1, Nat.lt_succ_of_le (by omega)⟩,
          ⟨y.1.2.1, Nat.lt_succ_of_le hj⟩), Or.inr hyB⟩ : GlobalOptState K_A K_B) = y :=
        Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
      exact ⟨hy_eq ▸ p1.comp p2⟩
  have hloop : ((globalOptZero K_A K_B) ⟶ (globalOptZero K_A K_B)) := by
    have hstep : globalOptStepS K_A K_B (globalOptZero K_A K_B) = globalOptZero K_A K_B := by
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [globalOptZero]
    exact PLift.up (hstep ▸ globalOptMatrix_stepS_pos hlamA hlamB.le hmu K_A K_B
      (globalOptZero K_A K_B))
  refine ⟨globalOptMatrix_nonneg lamA lamB mu K_A K_B,
    Quiver.IsStronglyConnected.isSStronglyConnected_of_hom (fun x y ↦ ?_) hloop⟩
  obtain ⟨p1⟩ := hto _ x rfl
  obtain ⟨p2⟩ := hfrom y
  exact ⟨p1.comp p2⟩

private lemma existsUnique_globalOptStationaryPMF_pos {lamA lamB mu : ℝ} (hlamA : 0 < lamA)
    (hlamB : 0 < lamB) (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A) :
    ∃! π : PMF (GlobalOptState K_A K_B),
      (globalOptKernel lamA lamB mu K_A K_B).Invariant π.toMeasure := by
  classical
  have _ : Nonempty (GlobalOptState K_A K_B) := globalOptState_nonempty K_A K_B
  set P := globalOptMatrix lamA lamB mu K_A K_B
  have hPT : (Matrix.transpose P).IsIrreducible :=
    (isIrreducible_globalOptMatrix hlamA hlamB hmu hKB).transpose
  obtain ⟨r, _, v, hv, hPv⟩ := hPT.exists_mulVec_eq_smul
  have hv_sum_pos : 0 < dotProduct v (1 : GlobalOptState K_A K_B → ℝ) :=
    Finset.sum_pos (fun x _ ↦ by simp only [Pi.one_apply, mul_one]; exact hv x)
      Finset.univ_nonempty
  have hr1 : r * dotProduct v (1 : GlobalOptState K_A K_B → ℝ) =
      dotProduct v (1 : GlobalOptState K_A K_B → ℝ) := by
    calc
      r * dotProduct v 1 = dotProduct (r • v) 1 := (smul_dotProduct r v 1).symm
      _ = dotProduct (Matrix.vecMul v P) 1 := by rw [← Matrix.mulVec_transpose, hPv]
      _ = dotProduct v (Matrix.mulVec P 1) := (Matrix.dotProduct_mulVec v P 1).symm
      _ = dotProduct v 1 := by rw [globalOptMatrix_mulVec_one]
  have hr_eq : r = 1 := mul_right_cancel₀ hv_sum_pos.ne' (hr1.trans (one_mul _).symm)
  let s : ℝ := ∑ x : GlobalOptState K_A K_B, v x
  have hs_pos : 0 < s := Finset.sum_pos (fun x _ ↦ hv x) Finset.univ_nonempty
  let v₀ : GlobalOptState K_A K_B → ℝ := s⁻¹ • v
  have hv₀_pos : ∀ x, 0 < v₀ x := fun x ↦ mul_pos (inv_pos.mpr hs_pos) (hv x)
  have hv₀_sum : ∑ x : GlobalOptState K_A K_B, v₀ x = 1 := by
    simp only [v₀, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs_pos.ne'
  have hPv₀ : Matrix.mulVec (Matrix.transpose P) v₀ = (1 : ℝ) • v₀ := by
    dsimp only [v₀]
    rw [Matrix.mulVec_smul, hPv, hr_eq, one_smul, one_smul]
  let π₀ : PMF (GlobalOptState K_A K_B) :=
    PMF.ofFintype (fun x ↦ ENNReal.ofReal (v₀ x)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (hv₀_pos x).le), hv₀_sum, ENNReal.ofReal_one])
  have hπ₀_toReal : (fun x ↦ (π₀ x).toReal) = v₀ := funext fun x ↦ by
    simp only [π₀, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hv₀_pos x).le]
  have hπ₀_inv : (globalOptKernel lamA lamB mu K_A K_B).Invariant π₀.toMeasure := by
    rw [globalOptKernel_invariant_iff_vecMul, hπ₀_toReal, ← Matrix.mulVec_transpose]
    simpa only [one_smul] using hPv₀
  refine ⟨π₀, hπ₀_inv, fun π hπ_inv ↦ ?_⟩
  have hvec : Matrix.mulVec (Matrix.transpose P) (fun x ↦ (π x).toReal) =
      (1 : ℝ) • (fun x ↦ (π x).toReal) := by
    rw [Matrix.mulVec_transpose, one_smul]
    exact (globalOptKernel_invariant_iff_vecMul lamA lamB mu K_A K_B π).mp hπ_inv
  obtain ⟨c, hc⟩ := hPT.exists_eq_smul_of_mulVec_eq_smul hv₀_pos hPv₀ hvec
  have hsum_π : ∑ x : GlobalOptState K_A K_B, (π x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ ↦ π.apply_ne_top x)]
    have hts : ∑ x : GlobalOptState K_A K_B, π x = 1 := by
      simpa only [tsum_fintype] using π.tsum_coe
    rw [hts, ENNReal.toReal_one]
  have hc1 : c = 1 := by
    have hs := congrArg (fun f : GlobalOptState K_A K_B → ℝ ↦ ∑ x, f x) hc
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv₀_sum, mul_one] at hs
    exact (hsum_π.symm.trans hs).symm
  ext x
  have hx := congrFun hc x
  rw [hc1, one_smul, ← hπ₀_toReal] at hx
  exact (ENNReal.toReal_eq_toReal_iff' (π.apply_ne_top x) (π₀.apply_ne_top x)).mp hx

private lemma globalOpt_invariant_expect_drift {lamA lamB mu : ℝ} (hlamA : 0 < lamA)
    (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {K_A K_B : ℕ}
    {π : PMF (GlobalOptState K_A K_B)}
    (hinv : (globalOptKernel lamA lamB mu K_A K_B).Invariant π.toMeasure)
    (f : GlobalOptState K_A K_B → ℝ) :
    ∑ q : GlobalOptState K_A K_B, (π q).toReal *
      (lamA * (f (globalOptStepA K_A K_B q) - f q) +
       lamB * (f (globalOptStepB K_A K_B q) - f q) +
       mu * (f (globalOptStepS K_A K_B q) - f q)) = 0 := by
  classical
  have hvec := (globalOptKernel_invariant_iff_vecMul lamA lamB mu K_A K_B π).mp hinv
  have hbal : ∑ q : GlobalOptState K_A K_B, (π q).toReal *
      (∑ q' : GlobalOptState K_A K_B,
        globalOptMatrix lamA lamB mu K_A K_B q q' * f q') =
      ∑ q' : GlobalOptState K_A K_B, (π q').toReal * f q' := by
    calc
      ∑ q, (π q).toReal * ∑ q', globalOptMatrix lamA lamB mu K_A K_B q q' * f q'
          = ∑ q, ∑ q', (π q).toReal * (globalOptMatrix lamA lamB mu K_A K_B q q' * f q') :=
            Finset.sum_congr rfl fun q _ ↦ Finset.mul_sum _ _ _
      _ = ∑ q', (∑ q, (π q).toReal * globalOptMatrix lamA lamB mu K_A K_B q q') * f q' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q' _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = ∑ q', (π q').toReal * f q' := by
            refine Finset.sum_congr rfl fun q' _ ↦ ?_
            have hq' := congrFun hvec q'
            simpa only [Matrix.vecMul, dotProduct] using congrArg (· * f q') hq'
  have hr : 0 < lamA + lamB + mu := by linarith
  have hrow : ∀ q : GlobalOptState K_A K_B,
      ∑ q' : GlobalOptState K_A K_B, globalOptMatrix lamA lamB mu K_A K_B q q' * f q' =
        (lamA / (lamA + lamB + mu)) * f (globalOptStepA K_A K_B q) +
        (lamB / (lamA + lamB + mu)) * f (globalOptStepB K_A K_B q) +
        (mu / (lamA + lamB + mu)) * f (globalOptStepS K_A K_B q) := fun q ↦ by
    have hsplit : ∀ q' : GlobalOptState K_A K_B,
        globalOptMatrix lamA lamB mu K_A K_B q q' * f q' =
          (if q' = globalOptStepA K_A K_B q then
              (lamA / (lamA + lamB + mu)) * f (globalOptStepA K_A K_B q) else 0) +
          (if q' = globalOptStepB K_A K_B q then
              (lamB / (lamA + lamB + mu)) * f (globalOptStepB K_A K_B q) else 0) +
          (if q' = globalOptStepS K_A K_B q then
              (mu / (lamA + lamB + mu)) * f (globalOptStepS K_A K_B q) else 0) := fun q' ↦ by
      rw [globalOptMatrix, globalOptRowPMF_toReal hlamA hlamB hmu]
      split_ifs with hA hB hS <;> simp_all <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
  have hzero_div : ∑ q : GlobalOptState K_A K_B, (π q).toReal *
      ((lamA / (lamA + lamB + mu)) * f (globalOptStepA K_A K_B q) +
       (lamB / (lamA + lamB + mu)) * f (globalOptStepB K_A K_B q) +
       (mu / (lamA + lamB + mu)) * f (globalOptStepS K_A K_B q) - f q) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← hrow, hbal, sub_self]
  have hmul := congrArg (· * (lamA + lamB + mu)) hzero_div
  rw [zero_mul, Finset.sum_mul] at hmul
  refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans hmul
  field_simp [hr.ne']
  ring

private lemma sum_mul_ite_const {α : Type*} [Fintype α] (w : α → ℝ) (P : α → Prop)
    [DecidablePred P] (c : ℝ) :
    ∑ q : α, w q * (if P q then c else 0) = c * ∑ q ∈ Finset.univ.filter P, w q := by
  simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul, mul_comm]

private lemma globalOptStepA_nA_le_iff {K_A K_B m : ℕ} (hm : m < K_A)
    (q : GlobalOptState K_A K_B) :
    (globalOptStepA K_A K_B q).1.1.1 ≤ m ↔ q.1.1.1 < m := by
  rw [globalOptStepA_nA]
  have hqA := Nat.le_of_lt_succ q.1.1.isLt
  by_cases h : q.1.1.1 < K_A
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

private lemma globalOptStepS_nA_le_iff {K_A K_B m : ℕ} (q : GlobalOptState K_A K_B) :
    (globalOptStepS K_A K_B q).1.1.1 ≤ m ↔ q.1.1.1 ≤ m + 1 := by
  rw [globalOptStepS_nA]
  by_cases h : 0 < q.1.1.1
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

private lemma globalOptStepA_tot_le_iff {K_A K_B m : ℕ} (hKB : K_B ≤ K_A) (hm : m < K_B)
    (q : GlobalOptState K_A K_B) :
    (globalOptStepA K_A K_B q).1.1.1 + (globalOptStepA K_A K_B q).1.2.1 ≤ m ↔
      q.1.1.1 + q.1.2.1 < m := by
  rw [globalOptStepA_nA, globalOptStepA_nB]
  have hq := q.2
  by_cases hK : q.1.1.1 < K_A
  · by_cases hB : q.1.2.1 = 0 ∨ q.1.1.1 + q.1.2.1 < K_B
    · simp only [ite_eq_left hK, ite_eq_left hB]; omega
    · simp only [ite_eq_left hK, ite_eq_right hB]; omega
  · simp only [ite_eq_right hK]; omega

private lemma globalOptStepB_tot_le_iff {K_A K_B m : ℕ} (hm : m < K_B)
    (q : GlobalOptState K_A K_B) :
    (globalOptStepB K_A K_B q).1.1.1 + (globalOptStepB K_A K_B q).1.2.1 ≤ m ↔
      q.1.1.1 + q.1.2.1 < m := by
  rw [globalOptStepB_nA, globalOptStepB_nB]
  by_cases hB : q.1.1.1 + q.1.2.1 < K_B
  · rw [ite_eq_left hB]; omega
  · rw [ite_eq_right hB]; omega

private lemma globalOptStepS_tot_le_iff {K_A K_B m : ℕ} (q : GlobalOptState K_A K_B) :
    (globalOptStepS K_A K_B q).1.1.1 + (globalOptStepS K_A K_B q).1.2.1 ≤ m ↔
      q.1.1.1 + q.1.2.1 ≤ m + 1 := by
  rw [globalOptStepS_nA, globalOptStepS_nB]
  by_cases hA : 0 < q.1.1.1
  · simp only [ite_eq_left hA]; omega
  · by_cases hB : 0 < q.1.2.1
    · simp only [ite_eq_right hA, ite_eq_left hB]; omega
    · simp only [ite_eq_right hA, ite_eq_right hB]; omega

private lemma globalOpt_drift_eq_zero {lamA lamB mu : ℝ} (hlamA : 0 < lamA)
    (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {K_A K_B : ℕ}
    {π : PMF (GlobalOptState K_A K_B)}
    (hinv : (globalOptKernel lamA lamB mu K_A K_B).Invariant π.toMeasure)
    (f rhs : GlobalOptState K_A K_B → ℝ)
    (hrhs : ∀ q : GlobalOptState K_A K_B,
      lamA * (f (globalOptStepA K_A K_B q) - f q) +
      lamB * (f (globalOptStepB K_A K_B q) - f q) +
      mu * (f (globalOptStepS K_A K_B q) - f q) = rhs q) :
    ∑ q : GlobalOptState K_A K_B, (π q).toReal * rhs q = 0 := by
  have hdrift := globalOpt_invariant_expect_drift hlamA hlamB hmu hinv f
  simpa only [hrhs] using hdrift

/-- Class-`A` marginal stationary distribution of ANY invariant PMF under `globalOptKernel`
(for `0 < λ_A`, `0 ≤ λ_B`, `0 < μ`, `K_B ≤ K_A`). -/
theorem globalOpt_marginalA {lamA lamB mu : ℝ} (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) {K_A K_B : ℕ} (_hKB : K_B ≤ K_A)
    {π : PMF (GlobalOptState K_A K_B)}
    (hinv : (globalOptKernel lamA lamB mu K_A K_B).Invariant π.toMeasure) (i : Fin (K_A + 1)) :
    ∑ q ∈ Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1 = i), (π q).toReal =
      (lamA / mu) ^ i.1 / ∑ r : Fin (K_A + 1), (lamA / mu) ^ r.1 := by
  classical
  let margA : ℕ → ℝ := fun k ↦
    ∑ q ∈ Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 = k), (π q).toReal
  have hrec_step : ∀ m : ℕ, m < K_A → margA (m + 1) = (lamA / mu) * margA m := by
    intro m hm
    let f : GlobalOptState K_A K_B → ℝ := fun q ↦ if q.1.1.1 ≤ m then 1 else 0
    have hdrift := globalOpt_drift_eq_zero hlamA hlamB hmu hinv f
      (fun q ↦ (if q.1.1.1 = m + 1 then mu else 0) - (if q.1.1.1 = m then lamA else 0))
      fun q ↦ by
        have hA : f (globalOptStepA K_A K_B q) - f q = if q.1.1.1 = m then -1 else 0 := by
          dsimp only [f]
          simp only [globalOptStepA_nA_le_iff hm]
          split_ifs <;> first | ring1 | (exfalso; omega)
        have hB : f (globalOptStepB K_A K_B q) - f q = 0 := by
          dsimp only [f]; rw [globalOptStepB_nA]; ring
        have hS : f (globalOptStepS K_A K_B q) - f q = if q.1.1.1 = m + 1 then 1 else 0 := by
          dsimp only [f]
          simp only [globalOptStepS_nA_le_iff]
          split_ifs <;> first | ring1 | (exfalso; omega)
        rw [hA, hB, hS]
        split_ifs <;> ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, sum_mul_ite_const] at hdrift
    have hmul : mu * margA (m + 1) = lamA * margA m := by
      dsimp only [margA]; linarith
    calc
      margA (m + 1) = (mu * margA (m + 1)) / mu := by field_simp [hmu.ne']
      _ = (lamA * margA m) / mu := by rw [hmul]
      _ = (lamA / mu) * margA m := by ring
  have hrec : ∀ k : ℕ, k ≤ K_A → margA k = (lamA / mu) ^ k * margA 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih => rw [hrec_step k (by omega), ih (by omega), pow_succ']; ring
  have hpart : ∑ k : Fin (K_A + 1), margA k.1 = 1 := by
    have htot : ∑ q : GlobalOptState K_A K_B, (π q).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun q _ ↦ π.apply_ne_top q)]
      have hts : ∑ q : GlobalOptState K_A K_B, π q = 1 := by
        simpa only [tsum_fintype] using π.tsum_coe
      rw [hts, ENNReal.toReal_one]
    rw [← htot]
    symm
    refine (Finset.sum_fiberwise_of_maps_to (g := fun q : GlobalOptState K_A K_B ↦ q.1.1)
      (fun _ _ ↦ Finset.mem_univ _) (fun q ↦ (π q).toReal)).symm.trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.ext_iff
  have hZ : 0 < ∑ r : Fin (K_A + 1), (lamA / mu) ^ r.1 := by
    have h1 : (1 : ℝ) ≤ ∑ r : Fin (K_A + 1), (lamA / mu) ^ r.1 := by
      simpa only [Fin.val_zero, pow_zero] using
        Finset.single_le_sum (f := fun r : Fin (K_A + 1) ↦ (lamA / mu) ^ r.1)
          (fun r _ ↦ pow_nonneg (div_pos hlamA hmu).le r.1) (Finset.mem_univ (0 : Fin (K_A + 1)))
    linarith
  have hm0 : margA 0 = (∑ r : Fin (K_A + 1), (lamA / mu) ^ r.1)⁻¹ := by
    have hs : (∑ r : Fin (K_A + 1), (lamA / mu) ^ r.1) * margA 0 = 1 := by
      rw [Finset.sum_mul]
      calc
        ∑ r : Fin (K_A + 1), (lamA / mu) ^ r.1 * margA 0
            = ∑ r : Fin (K_A + 1), margA r.1 :=
              Finset.sum_congr rfl fun r _ ↦ (hrec r.1 (Nat.le_of_lt_succ r.isLt)).symm
        _ = 1 := hpart
    exact eq_inv_of_mul_eq_one_right (by simpa only [mul_comm] using hs)
  have hres : margA i.1 = (lamA / mu) ^ i.1 / ∑ r : Fin (K_A + 1), (lamA / mu) ^ r.1 := by
    rw [hrec i.1 (Nat.le_of_lt_succ i.isLt), hm0, ← div_eq_mul_inv]
  rw [← hres]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.ext_iff

/-- Natural-number and `Finset.range` version of `globalOpt_marginalA`. -/
theorem globalOpt_marginalA_nat {lamA lamB mu : ℝ} (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A)
    {π : PMF (GlobalOptState K_A K_B)}
    (hinv : (globalOptKernel lamA lamB mu K_A K_B).Invariant π.toMeasure)
    {i : ℕ} (hi : i ≤ K_A) :
    ∑ q ∈ Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 = i), (π q).toReal =
      (lamA / mu) ^ i / ∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r := by
  have hm := globalOpt_marginalA hlamA hlamB hmu hKB hinv ⟨i, Nat.lt_succ_of_le hi⟩
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ (lamA / mu) ^ r) (K_A + 1)] at hm
  simpa only [Fin.ext_iff] using hm

private noncomputable def globalOptZeroBStationaryPMF {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) (K_A K_B : ℕ) : PMF (GlobalOptState K_A K_B) :=
  (naorStationaryPMF lamA mu hlamA hmu K_A).map (fun i ↦ ⟨(i, 0), Or.inl rfl⟩)

private lemma globalOptZeroBStationaryPMF_apply {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu)
    (K_A K_B : ℕ) (q : GlobalOptState K_A K_B) :
    globalOptZeroBStationaryPMF hlamA hmu K_A K_B q =
      if q.1.2.1 = 0 then naorStationaryPMF lamA mu hlamA hmu K_A q.1.1 else 0 := by
  classical
  simp only [globalOptZeroBStationaryPMF, PMF.map_apply, tsum_fintype]
  by_cases hq : q.1.2.1 = 0
  · rw [ite_eq_left hq]
    have huniq : ∀ a : Fin (K_A + 1), (q = ⟨(a, 0), Or.inl rfl⟩) ↔ a = q.1.1 := fun a ↦ by
      constructor
      · intro h; exact (congrArg (fun x : GlobalOptState K_A K_B ↦ x.1.1) h).symm
      · intro h; exact Subtype.ext (Prod.ext h.symm (Fin.ext (by simp [hq])))
    trans ∑ a : Fin (K_A + 1),
        if a = q.1.1 then naorStationaryPMF lamA mu hlamA hmu K_A a else 0
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a = q.1.1
      · rw [ite_eq_left ((huniq a).mpr ha), ite_eq_left ha]
      · rw [ite_eq_right (fun h ↦ ha ((huniq a).mp h)), ite_eq_right ha]
    · simp
  · rw [ite_eq_right hq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : q ≠ ⟨(i, 0), Or.inl rfl⟩ := fun h ↦
      hq (by simpa using congrArg (fun x : GlobalOptState K_A K_B ↦ x.1.2.1) h)
    simp [hne]

private lemma globalOptZeroBStationaryPMF_invariant {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) {K_A K_B : ℕ} (_hKB : K_B ≤ K_A) :
    (globalOptKernel lamA 0 mu K_A K_B).Invariant
      (globalOptZeroBStationaryPMF hlamA hmu K_A K_B).toMeasure := by
  classical
  have hrev : (globalOptKernel lamA 0 mu K_A K_B).IsReversible
      (globalOptZeroBStationaryPMF hlamA hmu K_A K_B).toMeasure := by
    rw [globalOptKernel_def, Kernel.isReversible_ofPMF_toMeasure_iff]
    intro x y
    have hA_iff : ∀ a b : GlobalOptState K_A K_B, a.1.2.1 = 0 → b.1.2.1 = 0 →
        (b = globalOptStepA K_A K_B a ↔
          b.1.1.1 = if a.1.1.1 < K_A then a.1.1.1 + 1 else a.1.1.1) := fun a b ha hb ↦ by
      rw [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff,
        globalOptStepA_nA, globalOptStepA_nB]
      by_cases hK : a.1.1.1 < K_A
      · simp only [ite_eq_left hK, ha, true_or, ↓reduceIte, hb, and_true]
      · simp only [ite_eq_right hK, ha, hb, and_true]
    have hS_iff : ∀ a b : GlobalOptState K_A K_B, a.1.2.1 = 0 → b.1.2.1 = 0 →
        (b = globalOptStepS K_A K_B a ↔
          b.1.1.1 = if 0 < a.1.1.1 then a.1.1.1 - 1 else a.1.1.1) := fun a b ha hb ↦ by
      rw [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff,
        globalOptStepS_nA, globalOptStepS_nB]
      by_cases hA : 0 < a.1.1.1
      · simp only [ite_eq_left hA, ha, hb, and_true]
      · simp only [ite_eq_right hA, ha, hb, lt_self_iff_false, ↓reduceIte, and_true]
    have hZ : 0 < ∑ i : Fin (K_A + 1), (lamA / mu) ^ i.1 := by
      have h1 : (1 : ℝ) ≤ ∑ i : Fin (K_A + 1), (lamA / mu) ^ i.1 := by
        simpa only [Fin.val_zero, pow_zero] using
          Finset.single_le_sum (f := fun i : Fin (K_A + 1) ↦ (lamA / mu) ^ i.1)
            (fun i _ ↦ pow_nonneg (div_pos hlamA hmu).le i.1) (Finset.mem_univ (0 : Fin (K_A + 1)))
      linarith
    have hbal : ∀ {a b : GlobalOptState K_A K_B}, b.1.1.1 = a.1.1.1 + 1 →
        naorStationaryPMF lamA mu hlamA hmu K_A a.1.1 * ENNReal.ofReal (lamA / (lamA + mu)) =
          naorStationaryPMF lamA mu hlamA hmu K_A b.1.1 * ENNReal.ofReal (mu / (lamA + mu)) :=
      fun {a b} hab ↦ by
        rw [naorStationaryPMF_apply, naorStationaryPMF_apply,
          ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (div_pos hlamA hmu).le a.1.1.1) hZ.le),
          ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (div_pos hlamA hmu).le b.1.1.1) hZ.le)]
        congr 1; rw [hab, pow_succ]; field_simp [hmu.ne', (add_pos hlamA hmu).ne', hZ.ne']
    by_cases hx0 : x.1.2.1 = 0
    · by_cases hy0 : y.1.2.1 = 0
      · rw [globalOptZeroBStationaryPMF_apply, ite_eq_left hx0,
          globalOptZeroBStationaryPMF_apply, ite_eq_left hy0,
          globalOptRowPMF_apply hlamA le_rfl hmu, globalOptRowPMF_apply hlamA le_rfl hmu]
        simp only [add_zero, zero_div, ENNReal.ofReal_zero, ite_self]
        rcases eq_or_ne x y with rfl | hxy
        · rfl
        · have hxK := Nat.le_of_lt_succ x.1.1.isLt
          have hyK := Nat.le_of_lt_succ y.1.1.isLt
          have hne_val : x.1.1.1 ≠ y.1.1.1 := fun h ↦
            hxy (Subtype.ext (Prod.ext (Fin.ext h) (Fin.ext (hx0.trans hy0.symm))))
          by_cases hyx : y.1.1.1 = x.1.1.1 + 1
          · rw [ite_eq_left ((hA_iff x y hx0 hy0).mpr
                (by rw [ite_eq_left (by omega)]; exact hyx)),
              ite_eq_right (fun h ↦ by
                have := (hS_iff x y hx0 hy0).mp h; split_ifs at this <;> omega),
              ite_eq_right (fun h ↦ by
                have := (hA_iff y x hy0 hx0).mp h; split_ifs at this <;> omega),
              ite_eq_left ((hS_iff y x hy0 hx0).mpr (by rw [ite_eq_left (by omega)]; omega)),
              add_zero, zero_add]
            exact hbal hyx
          · by_cases hxy1 : x.1.1.1 = y.1.1.1 + 1
            · rw [ite_eq_right (fun h ↦ by
                  have := (hA_iff x y hx0 hy0).mp h; split_ifs at this <;> omega),
                ite_eq_left ((hS_iff x y hx0 hy0).mpr (by rw [ite_eq_left (by omega)]; omega)),
                ite_eq_left ((hA_iff y x hy0 hx0).mpr
                  (by rw [ite_eq_left (by omega)]; exact hxy1)),
                ite_eq_right (fun h ↦ by
                  have := (hS_iff y x hy0 hx0).mp h; split_ifs at this <;> omega),
                zero_add, add_zero]
              exact (hbal hxy1).symm
            · rw [ite_eq_right (fun h ↦ by
                  have := (hA_iff x y hx0 hy0).mp h; split_ifs at this <;> omega),
                ite_eq_right (fun h ↦ by
                  have := (hS_iff x y hx0 hy0).mp h; split_ifs at this <;> omega),
                ite_eq_right (fun h ↦ by
                  have := (hA_iff y x hy0 hx0).mp h; split_ifs at this <;> omega),
                ite_eq_right (fun h ↦ by
                  have := (hS_iff y x hy0 hx0).mp h; split_ifs at this <;> omega)]
              simp
      · have hyA : y ≠ globalOptStepA K_A K_B x := fun h ↦ by
          have hv := congrArg (fun q : GlobalOptState K_A K_B ↦ q.1.2.1) h
          rw [globalOptStepA_nB] at hv; split_ifs at hv <;> omega
        have hyS : y ≠ globalOptStepS K_A K_B x := fun h ↦ by
          have hv := congrArg (fun q : GlobalOptState K_A K_B ↦ q.1.2.1) h
          rw [globalOptStepS_nB] at hv; split_ifs at hv <;> omega
        rw [globalOptZeroBStationaryPMF_apply, ite_eq_left hx0,
          globalOptZeroBStationaryPMF_apply, ite_eq_right hy0, zero_mul,
          globalOptRowPMF_apply hlamA le_rfl hmu, ite_eq_right hyA, ite_eq_right hyS]
        simp
    · by_cases hy0 : y.1.2.1 = 0
      · have hxA : x ≠ globalOptStepA K_A K_B y := fun h ↦ by
          have hv := congrArg (fun q : GlobalOptState K_A K_B ↦ q.1.2.1) h
          rw [globalOptStepA_nB] at hv; split_ifs at hv <;> omega
        have hxS : x ≠ globalOptStepS K_A K_B y := fun h ↦ by
          have hv := congrArg (fun q : GlobalOptState K_A K_B ↦ q.1.2.1) h
          rw [globalOptStepS_nB] at hv; split_ifs at hv <;> omega
        rw [globalOptZeroBStationaryPMF_apply, ite_eq_right hx0, zero_mul,
          globalOptZeroBStationaryPMF_apply, ite_eq_left hy0,
          globalOptRowPMF_apply hlamA le_rfl hmu, ite_eq_right hxA, ite_eq_right hxS]
        simp
      · rw [globalOptZeroBStationaryPMF_apply, ite_eq_right hx0,
          globalOptZeroBStationaryPMF_apply, ite_eq_right hy0, zero_mul, zero_mul]
  exact hrev.invariant

private lemma existsUnique_globalOptStationaryPMF_zero {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A) :
    ∃! π : PMF (GlobalOptState K_A K_B),
      (globalOptKernel lamA 0 mu K_A K_B).Invariant π.toMeasure := by
  classical
  refine ⟨globalOptZeroBStationaryPMF hlamA hmu K_A K_B,
    globalOptZeroBStationaryPMF_invariant hlamA hmu hKB, fun π hinv ↦ ?_⟩
  have hB_zero : ∀ s : ℕ, ∀ q : GlobalOptState K_A K_B, q.1.1.1 + q.1.2.1 = s →
      0 < q.1.2.1 → (π q).toReal = 0 := by
    let f : GlobalOptState K_A K_B → ℝ := fun q ↦ if 0 < q.1.2.1 then 1 else 0
    have hdrift := globalOpt_invariant_expect_drift hlamA le_rfl hmu hinv f
    have hA_le : ∀ q : GlobalOptState K_A K_B, f (globalOptStepA K_A K_B q) - f q ≤ 0 := fun q ↦ by
      dsimp only [f]; rw [globalOptStepA_nB]; split_ifs <;> first | linarith | omega
    have hS_le : ∀ q : GlobalOptState K_A K_B, f (globalOptStepS K_A K_B q) - f q ≤ 0 := fun q ↦ by
      dsimp only [f]; rw [globalOptStepS_nB]; split_ifs <;> linarith
    have hall0 : ∀ q ∈ Finset.univ,
        (π q).toReal * (lamA * (f (globalOptStepA K_A K_B q) - f q) +
          0 * (f (globalOptStepB K_A K_B q) - f q) +
          mu * (f (globalOptStepS K_A K_B q) - f q)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos fun q _ ↦
        mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (by nlinarith [hA_le q, hS_le q])).mp
        hdrift
    intro s
    induction s with
    | zero => intro q hq0 hpos; omega
    | succ s ih =>
      intro q hs hpos
      by_cases h01 : q.1.1.1 = 0 ∧ q.1.2.1 = 1
      · have hq_eq := hall0 q (Finset.mem_univ q)
        have hS0 : f (globalOptStepS K_A K_B q) - f q = -1 := by
          dsimp only [f]; simp only [globalOptStepS_nB, h01.1, h01.2]; norm_num
        rw [zero_mul, add_zero, hS0, mul_neg_one] at hq_eq
        rcases mul_eq_zero.mp hq_eq with hpi | hneg
        · exact hpi
        · exfalso; nlinarith [hA_le q]
      · let q' := globalOptStepS K_A K_B q
        have hq'sum : q'.1.1.1 + q'.1.2.1 = s := by
          dsimp only [q']; rw [globalOptStepS_nA, globalOptStepS_nB]; split_ifs <;> omega
        have hq'pos : 0 < q'.1.2.1 := by
          dsimp only [q']; rw [globalOptStepS_nB]; split_ifs <;> omega
        have hπq' : (π q').toReal = 0 := ih q' hq'sum hq'pos
        have hvec := (globalOptKernel_invariant_iff_vecMul lamA 0 mu K_A K_B π).mp hinv
        have hq'bal : ∑ x : GlobalOptState K_A K_B,
            (π x).toReal * globalOptMatrix lamA 0 mu K_A K_B x q' = 0 := by
          simpa only [Matrix.vecMul, dotProduct, hπq'] using congrFun hvec q'
        have hterm0 : (π q).toReal * globalOptMatrix lamA 0 mu K_A K_B q q' = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
            mul_nonneg ENNReal.toReal_nonneg (globalOptMatrix_nonneg _ _ _ _ _ x q')).mp
            hq'bal q (Finset.mem_univ q)
        rcases mul_eq_zero.mp hterm0 with hpi | hmat
        · exact hpi
        · exact absurd hmat (globalOptMatrix_stepS_pos hlamA le_rfl hmu K_A K_B q).ne'
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' (π.apply_ne_top y)
    ((globalOptZeroBStationaryPMF hlamA hmu K_A K_B).apply_ne_top y)).mp
  by_cases hy0 : y.1.2.1 = 0
  · have hmarg := globalOpt_marginalA hlamA le_rfl hmu hKB hinv y.1.1
    have hfilt : Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1 = y.1.1) =
        {y} ∪ (Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦
          q.1.1 = y.1.1 ∧ 0 < q.1.2.1)) := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton,
        true_and]
      constructor
      · intro hqA
        by_cases hqB : q.1.2.1 = 0
        · left; exact Subtype.ext (Prod.ext hqA (Fin.ext (hqB.trans hy0.symm)))
        · right; exact ⟨hqA, Nat.pos_of_ne_zero hqB⟩
      · rintro (rfl | ⟨hqA, _⟩)
        · rfl
        · exact hqA
    have hdisj : Disjoint ({y} : Finset (GlobalOptState K_A K_B))
        (Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1 = y.1.1 ∧ 0 < q.1.2.1)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_filter]
      rintro ⟨_, _, hpos⟩; omega
    rw [hfilt, Finset.sum_union hdisj, Finset.sum_singleton] at hmarg
    have htail : ∑ q ∈ Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦
        q.1.1 = y.1.1 ∧ 0 < q.1.2.1), (π q).toReal = 0 :=
      Finset.sum_eq_zero fun q hq ↦ hB_zero _ q rfl (Finset.mem_filter.mp hq).2.2
    rw [htail, add_zero] at hmarg
    rw [hmarg, globalOptZeroBStationaryPMF_apply, ite_eq_left hy0, naorStationaryPMF_apply]
    have hZ : 0 < ∑ r : Fin (K_A + 1), (lamA / mu) ^ r.1 := by
      have h1 : (1 : ℝ) ≤ ∑ r : Fin (K_A + 1), (lamA / mu) ^ r.1 := by
        simpa only [Fin.val_zero, pow_zero] using
          Finset.single_le_sum (f := fun r : Fin (K_A + 1) ↦ (lamA / mu) ^ r.1)
            (fun r _ ↦ pow_nonneg (div_pos hlamA hmu).le r.1) (Finset.mem_univ (0 : Fin (K_A + 1)))
      linarith
    rw [ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (div_pos hlamA hmu).le y.1.1.1) hZ.le)]
  · rw [hB_zero _ y rfl (Nat.pos_of_ne_zero hy0), globalOptZeroBStationaryPMF_apply,
      ite_eq_right hy0, ENNReal.toReal_zero]

/-- Existence and uniqueness of the stationary PMF of `globalOptKernel lamA lamB mu K_A K_B`
whenever `0 < λ_A`, `0 ≤ λ_B`, `0 < μ`, and `K_B ≤ K_A`. -/
theorem existsUnique_globalOptStationaryPMF {lamA lamB mu : ℝ} (hlamA : 0 < lamA)
    (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A) :
    ∃! π : PMF (GlobalOptState K_A K_B),
      (globalOptKernel lamA lamB mu K_A K_B).Invariant π.toMeasure := by
  rcases eq_or_lt_of_le hlamB with rfl | hlamB_pos
  · exact existsUnique_globalOptStationaryPMF_zero hlamA hmu hKB
  · exact existsUnique_globalOptStationaryPMF_pos hlamA hlamB_pos hmu hKB

/-- Unique stationary PMF of `globalOptKernel lamA lamB mu K_A K_B`, defaulting to
`PMF.pure (globalOptZero K_A K_B)` outside `0 < λ_A ∧ 0 ≤ λ_B ∧ 0 < μ ∧ K_B ≤ K_A`. -/
noncomputable def globalOptStationaryPMF (lamA lamB mu : ℝ) (K_A K_B : ℕ) :
    PMF (GlobalOptState K_A K_B) :=
  if h : 0 < lamA ∧ 0 ≤ lamB ∧ 0 < mu ∧ K_B ≤ K_A then
    (existsUnique_globalOptStationaryPMF h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else PMF.pure (globalOptZero K_A K_B)

/-- Definitional expansion of `globalOptStationaryPMF`. -/
theorem globalOptStationaryPMF_def (lamA lamB mu : ℝ) (K_A K_B : ℕ) :
    globalOptStationaryPMF lamA lamB mu K_A K_B =
      if h : 0 < lamA ∧ 0 ≤ lamB ∧ 0 < mu ∧ K_B ≤ K_A then
        (existsUnique_globalOptStationaryPMF h.1 h.2.1 h.2.2.1 h.2.2.2).choose
      else PMF.pure (globalOptZero K_A K_B) :=
  (rfl)

/-- `globalOptStationaryPMF` is invariant under `globalOptKernel`. -/
theorem globalOptStationaryPMF_invariant {lamA lamB mu : ℝ} (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A) :
    (globalOptKernel lamA lamB mu K_A K_B).Invariant
      (globalOptStationaryPMF lamA lamB mu K_A K_B).toMeasure := by
  have h : 0 < lamA ∧ 0 ≤ lamB ∧ 0 < mu ∧ K_B ≤ K_A := ⟨hlamA, hlamB, hmu, hKB⟩
  rw [globalOptStationaryPMF_def, dite_eq_left h]
  exact (existsUnique_globalOptStationaryPMF h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec.1

/-- Any invariant PMF of `globalOptKernel` equals `globalOptStationaryPMF`. -/
theorem eq_globalOptStationaryPMF_of_invariant {lamA lamB mu : ℝ} (hlamA : 0 < lamA)
    (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A)
    {π : PMF (GlobalOptState K_A K_B)}
    (hinv : (globalOptKernel lamA lamB mu K_A K_B).Invariant π.toMeasure) :
    π = globalOptStationaryPMF lamA lamB mu K_A K_B := by
  have h : 0 < lamA ∧ 0 ≤ lamB ∧ 0 < mu ∧ K_B ≤ K_A := ⟨hlamA, hlamB, hmu, hKB⟩
  rw [globalOptStationaryPMF_def, dite_eq_left h]
  exact (existsUnique_globalOptStationaryPMF h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec.2 π hinv

private lemma globalOptState_tot_le_iff {K_A K_B : ℕ} (q : GlobalOptState K_A K_B) :
    q.1.1.1 + q.1.2.1 ≤ K_B ↔ q.1.1.1 ≤ K_B := by
  rcases q.2 with h0 | hle
  · simp [h0]
  · exact ⟨fun h ↦ by omega, fun _ ↦ hle⟩

/-- Total queue-length marginal for `k ≤ K_B` of ANY invariant PMF under `globalOptKernel`:
`π_tot(k) = (Z_A(K_B) / Z_A(K_A)) * (ρ^k / Z(K_B))`. -/
theorem globalOpt_marginalTot_le {lamA lamB mu : ℝ} (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A)
    {π : PMF (GlobalOptState K_A K_B)}
    (hinv : (globalOptKernel lamA lamB mu K_A K_B).Invariant π.toMeasure)
    {k : ℕ} (hk : k ≤ K_B) :
    ∑ q ∈ Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 + q.1.2.1 = k),
        (π q).toReal =
      ((∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r) /
        (∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r)) *
      (((lamA + lamB) / mu) ^ k / ∑ r ∈ Finset.range (K_B + 1), ((lamA + lamB) / mu) ^ r) := by
  classical
  let margTot : ℕ → ℝ := fun m ↦
    ∑ q ∈ Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 + q.1.2.1 = m),
      (π q).toReal
  have hrec_step : ∀ m : ℕ, m < K_B →
      margTot (m + 1) = ((lamA + lamB) / mu) * margTot m := by
    intro m hm
    let f : GlobalOptState K_A K_B → ℝ := fun q ↦ if q.1.1.1 + q.1.2.1 ≤ m then 1 else 0
    have hdrift := globalOpt_drift_eq_zero hlamA hlamB hmu hinv f
      (fun q ↦ (if q.1.1.1 + q.1.2.1 = m + 1 then mu else 0) -
        (if q.1.1.1 + q.1.2.1 = m then lamA + lamB else 0))
      fun q ↦ by
        have hA : f (globalOptStepA K_A K_B q) - f q =
            if q.1.1.1 + q.1.2.1 = m then -1 else 0 := by
          dsimp only [f]; simp only [globalOptStepA_tot_le_iff hKB hm]
          split_ifs <;> first | ring1 | (exfalso; omega)
        have hB : f (globalOptStepB K_A K_B q) - f q =
            if q.1.1.1 + q.1.2.1 = m then -1 else 0 := by
          dsimp only [f]; simp only [globalOptStepB_tot_le_iff hm]
          split_ifs <;> first | ring1 | (exfalso; omega)
        have hS : f (globalOptStepS K_A K_B q) - f q =
            if q.1.1.1 + q.1.2.1 = m + 1 then 1 else 0 := by
          dsimp only [f]; simp only [globalOptStepS_tot_le_iff]
          split_ifs <;> first | ring1 | (exfalso; omega)
        rw [hA, hB, hS]
        split_ifs <;> ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, sum_mul_ite_const] at hdrift
    have hmul : mu * margTot (m + 1) = (lamA + lamB) * margTot m := by
      dsimp only [margTot]; linarith
    calc
      margTot (m + 1) = (mu * margTot (m + 1)) / mu := by field_simp [hmu.ne']
      _ = ((lamA + lamB) * margTot m) / mu := by rw [hmul]
      _ = ((lamA + lamB) / mu) * margTot m := by ring
  have hrec : ∀ m : ℕ, m ≤ K_B → margTot m = ((lamA + lamB) / mu) ^ m * margTot 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih => rw [hrec_step m (by omega), ih (by omega), pow_succ']; ring
  have hsum_le_KB :
      ∑ m ∈ Finset.range (K_B + 1), margTot m =
        (∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r) /
          (∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r) := by
    have hfib1 : ∑ m ∈ Finset.range (K_B + 1), margTot m =
        ∑ q ∈ Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 + q.1.2.1 ≤ K_B),
          (π q).toReal := by
      symm
      refine (Finset.sum_fiberwise_of_maps_to
        (g := fun q : GlobalOptState K_A K_B ↦ q.1.1.1 + q.1.2.1)
        (fun q hq ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hq).2))
        (fun q ↦ (π q).toReal)).symm.trans ?_
      refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hm' : m ≤ K_B := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hm', h⟩⟩
    have hfib2 :
        ∑ q ∈ Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 + q.1.2.1 ≤ K_B),
            (π q).toReal =
          ∑ q ∈ Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 ≤ K_B),
            (π q).toReal := by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact globalOptState_tot_le_iff q
    have hfib3 :
        ∑ q ∈ Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 ≤ K_B),
            (π q).toReal =
          ∑ i ∈ Finset.range (K_B + 1),
            ((lamA / mu) ^ i / ∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r) := by
      have hmap := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 ≤ K_B))
        (t := Finset.range (K_B + 1)) (g := fun q : GlobalOptState K_A K_B ↦ q.1.1.1)
        (fun q hq ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hq).2))
        (fun q ↦ (π q).toReal)
      rw [← hmap]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ K_B := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [← globalOpt_marginalA_nat hlamA hlamB hmu hKB hinv (hi_le.trans hKB)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hi_le, h⟩⟩
    rw [hfib1, hfib2, hfib3, ← Finset.sum_div]
  have hZ : 0 < ∑ r ∈ Finset.range (K_B + 1), ((lamA + lamB) / mu) ^ r := by
    have h1 : (1 : ℝ) ≤ ∑ r ∈ Finset.range (K_B + 1), ((lamA + lamB) / mu) ^ r := by
      simpa only [pow_zero] using
        Finset.single_le_sum (f := fun r ↦ ((lamA + lamB) / mu) ^ r)
          (fun r _ ↦ pow_nonneg (div_pos (add_pos_of_pos_of_nonneg hlamA hlamB) hmu).le r)
          (Finset.mem_range.mpr (Nat.zero_lt_succ K_B))
    linarith
  have hm0 : margTot 0 =
      ((∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r) /
        (∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r)) /
      (∑ r ∈ Finset.range (K_B + 1), ((lamA + lamB) / mu) ^ r) := by
    have hs : (∑ r ∈ Finset.range (K_B + 1), ((lamA + lamB) / mu) ^ r) * margTot 0 =
        (∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r) /
          (∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r) := by
      rw [Finset.sum_mul]
      calc
        ∑ r ∈ Finset.range (K_B + 1), ((lamA + lamB) / mu) ^ r * margTot 0
            = ∑ r ∈ Finset.range (K_B + 1), margTot r :=
              Finset.sum_congr rfl fun r hr ↦
                (hrec r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).symm
        _ = (∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r) /
              (∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r) := hsum_le_KB
    exact (eq_div_iff hZ.ne').mpr (by rw [mul_comm]; exact hs)
  rw [show ∑ q ∈ Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 + q.1.2.1 = k),
      (π q).toReal = margTot k from rfl, hrec k hk, hm0]
  ring

/-- Total queue-length marginal for `K_B < k ≤ K_A` of ANY invariant PMF under `globalOptKernel`:
`π_tot(k) = (λ_A / μ)^k / Z_A(K_A)`. -/
theorem globalOpt_marginalTot_gt {lamA lamB mu : ℝ} (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A)
    {π : PMF (GlobalOptState K_A K_B)}
    (hinv : (globalOptKernel lamA lamB mu K_A K_B).Invariant π.toMeasure)
    {k : ℕ} (hkB : K_B < k) (hkA : k ≤ K_A) :
    ∑ q ∈ Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 + q.1.2.1 = k),
        (π q).toReal =
      (lamA / mu) ^ k / ∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r := by
  classical
  rw [← globalOpt_marginalA_nat hlamA hlamB hmu hKB hinv hkA]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hq := q.2; omega

/-- Class-`B` service throughput `μ * P(n_A = 0, n_B > 0)` of ANY invariant PMF under
`globalOptKernel` equals `μ * (1 - Z_A(K_B) / Z(K_B)) / Z_A(K_A)`. -/
theorem globalOpt_throughputB {lamA lamB mu : ℝ} (hlamA : 0 < lamA) (hlamB : 0 ≤ lamB)
    (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A)
    {π : PMF (GlobalOptState K_A K_B)}
    (hinv : (globalOptKernel lamA lamB mu K_A K_B).Invariant π.toMeasure) :
    mu * ∑ q ∈ Finset.univ.filter
        (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 = 0 ∧ 0 < q.1.2.1), (π q).toReal =
      mu * (1 - (∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r) /
        (∑ r ∈ Finset.range (K_B + 1), ((lamA + lamB) / mu) ^ r)) /
        (∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r) := by
  classical
  have hA0 := globalOpt_marginalA_nat hlamA hlamB hmu hKB hinv (Nat.zero_le K_A)
  have hT0 := globalOpt_marginalTot_le hlamA hlamB hmu hKB hinv (Nat.zero_le K_B)
  simp only [pow_zero] at hA0 hT0
  have hpart :
      Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 = 0) =
        {globalOptZero K_A K_B} ∪
          Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 = 0 ∧ 0 < q.1.2.1) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton,
      true_and]
    constructor
    · intro hq0
      by_cases hj : q.1.2.1 = 0
      · left; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;>
          simp [globalOptZero, hq0, hj]
      · right; exact ⟨hq0, Nat.pos_of_ne_zero hj⟩
    · rintro (rfl | ⟨hq0, _⟩)
      · simp [globalOptZero]
      · exact hq0
  have hdisj : Disjoint ({globalOptZero K_A K_B} : Finset (GlobalOptState K_A K_B))
      (Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 = 0 ∧ 0 < q.1.2.1)) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_filter]
    rintro ⟨_, _, hpos⟩; simp [globalOptZero] at hpos
  have h00 : Finset.univ.filter (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 + q.1.2.1 = 0) =
      {globalOptZero K_A K_B} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
    constructor
    · intro hsum
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · change q.1.1.1 = (globalOptZero K_A K_B).1.1.1
        simp only [globalOptZero, Fin.val_zero]; omega
      · change q.1.2.1 = (globalOptZero K_A K_B).1.2.1
        simp only [globalOptZero, Fin.val_zero]; omega
    · rintro rfl; simp [globalOptZero]
  rw [hpart, Finset.sum_union hdisj, Finset.sum_singleton] at hA0
  rw [h00, Finset.sum_singleton] at hT0
  have hsub : ∑ q ∈ Finset.univ.filter
      (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 = 0 ∧ 0 < q.1.2.1), (π q).toReal =
      1 / (∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r) -
        ((∑ r ∈ Finset.range (K_B + 1), (lamA / mu) ^ r) /
          (∑ r ∈ Finset.range (K_A + 1), (lamA / mu) ^ r)) *
        (1 / (∑ r ∈ Finset.range (K_B + 1), ((lamA + lamB) / mu) ^ r)) := by
    rw [hT0] at hA0; linarith
  rw [hsub]; ring

/-- Class-`B` conservation identity: for ANY invariant PMF under `globalOptKernel` (with
`0 < λ_A`, `0 ≤ λ_B`, `0 < μ`, `K_B ≤ K_A`), class-`B` service throughput equals class-`B`
admission rate minus forced-reneging rate. -/
theorem globalOpt_throughputB_eq_arrivals_sub_reneging {lamA lamB mu : ℝ} (hlamA : 0 < lamA)
    (hlamB : 0 ≤ lamB) (hmu : 0 < mu) {K_A K_B : ℕ} (hKB : K_B ≤ K_A)
    {π : PMF (GlobalOptState K_A K_B)}
    (hinv : (globalOptKernel lamA lamB mu K_A K_B).Invariant π.toMeasure) :
    mu * ∑ q ∈ Finset.univ.filter
        (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 = 0 ∧ 0 < q.1.2.1), (π q).toReal =
      lamB * ∑ q ∈ Finset.univ.filter
          (fun q : GlobalOptState K_A K_B ↦ q.1.1.1 + q.1.2.1 < K_B), (π q).toReal -
        lamA * ∑ q ∈ Finset.univ.filter
          (fun q : GlobalOptState K_A K_B ↦ 0 < q.1.2.1 ∧ q.1.1.1 + q.1.2.1 = K_B),
          (π q).toReal := by
  classical
  let f : GlobalOptState K_A K_B → ℝ := fun q ↦ (q.1.2.1 : ℝ)
  have hdrift := globalOpt_drift_eq_zero hlamA hlamB hmu hinv f
    (fun q ↦ (if q.1.1.1 + q.1.2.1 < K_B then lamB else 0) -
      (if 0 < q.1.2.1 ∧ q.1.1.1 + q.1.2.1 = K_B then lamA else 0) -
      (if q.1.1.1 = 0 ∧ 0 < q.1.2.1 then mu else 0))
    fun q ↦ by
      have hq := q.2
      have hA : f (globalOptStepA K_A K_B q) - f q =
          if 0 < q.1.2.1 ∧ q.1.1.1 + q.1.2.1 = K_B then -1 else 0 := by
        dsimp only [f]; rw [globalOptStepA_nB]
        by_cases hren : 0 < q.1.2.1 ∧ q.1.1.1 + q.1.2.1 = K_B
        · have hK : q.1.1.1 < K_A := by omega
          have hnot : ¬ (q.1.2.1 = 0 ∨ q.1.1.1 + q.1.2.1 < K_B) := by omega
          rw [ite_eq_left hK, ite_eq_right hnot, ite_eq_left hren, Nat.cast_sub hren.1]
          push_cast; ring
        · rw [ite_eq_right hren]
          by_cases hK : q.1.1.1 < K_A
          · have hB : q.1.2.1 = 0 ∨ q.1.1.1 + q.1.2.1 < K_B := by omega
            rw [ite_eq_left hK, ite_eq_left hB, sub_self]
          · rw [ite_eq_right hK, sub_self]
      have hB : f (globalOptStepB K_A K_B q) - f q =
          if q.1.1.1 + q.1.2.1 < K_B then 1 else 0 := by
        dsimp only [f]; rw [globalOptStepB_nB]
        by_cases hlt : q.1.1.1 + q.1.2.1 < K_B
        · rw [ite_eq_left hlt, ite_eq_left hlt]; push_cast; ring
        · rw [ite_eq_right hlt, ite_eq_right hlt, sub_self]
      have hS : f (globalOptStepS K_A K_B q) - f q =
          if q.1.1.1 = 0 ∧ 0 < q.1.2.1 then -1 else 0 := by
        dsimp only [f]; rw [globalOptStepS_nB]
        by_cases hsrv : q.1.1.1 = 0 ∧ 0 < q.1.2.1
        · rw [ite_eq_right (by omega : ¬ 0 < q.1.1.1), ite_eq_left hsrv.2, ite_eq_left hsrv,
            Nat.cast_sub hsrv.2]
          push_cast; ring
        · rw [ite_eq_right hsrv]
          by_cases hA0 : 0 < q.1.1.1
          · rw [ite_eq_left hA0, sub_self]
          · rw [ite_eq_right hA0, ite_eq_right (by omega : ¬ 0 < q.1.2.1), sub_self]
      rw [hA, hB, hS]
      split_ifs <;> ring
  simp_rw [mul_sub, Finset.sum_sub_distrib, sum_mul_ite_const] at hdrift
  linarith

end GlobalOptMarkovChain

end Papers.arxiv_2502_05906

