module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Dehghan Tarzjani, Bhaskar
   Krishnamachari, "Computing the Saturation Throughput for Heterogeneous p-CSMA in a General
   Wireless Network", arXiv:2503.09869 (v1), https://arxiv.org/abs/2503.09869, DOI:
   https://doi.org/10.1109/ICCCN65249.2025.11133870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09869.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Network Utility Maximization and Projected Gradient Ascent for Heterogeneous p-CSMA

This module formalizes the weighted network utility maximization problem, unit-interval box
projection, projected gradient ascent updates, first-order variational optimality characterization
of fixed points, and exact partial-derivative chain rules for the 3-node non-complete network.

## Main declarations

* `Papers.arxiv_2503_09869.weightedUtility`,
  `Papers.arxiv_2503_09869.csmaWeightedUtility`: weighted sum utility objective
  $J(p) = \sum_i \alpha_i U(S_i(p))$ and its monotonicity/nonnegativity properties.
* `Papers.arxiv_2503_09869.projUnitInterval`: Euclidean projection
  $[x]_{[0,1]} = \min(\max(x, 0), 1)$ onto $[0, 1]$, idempotence, non-expansiveness, and
  variational inequality characterization.
* `Papers.arxiv_2503_09869.projGradStep`, `Papers.arxiv_2503_09869.projGradIter`,
  `Papers.arxiv_2503_09869.projGradStep_fixed_iff_variational`: projected gradient ascent
  iteration on $[0, 1]^V$, feasibility invariance, and first-order KKT stationarity at fixed
  points.
* `Papers.arxiv_2503_09869.threeNodeClosedRate`,
  `Papers.arxiv_2503_09869.threeNodeRatePartial`,
  `Papers.arxiv_2503_09869.hasDerivAt_threeNodeClosedRate`,
  `Papers.arxiv_2503_09869.hasDerivAt_weightedUtility_threeNodeClosedRate`: closed-form 3-node
  saturation throughput rates, exact quotient-rule partial derivatives, and the utility gradient
  chain rule.

## Source correspondence

* `new_main.tex` Section VI (`Application to Network Utility Maximization`, lines 555–590):
  weighted utility objective eqs. `(22)`–`(24)`, 3-node gradient chain rule eq. `(25)`, projected
  gradient ascent iteration eq. `(26)`, and unit-interval projection eq. `(27)`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2503_09869

noncomputable section

section WeightedUtility

variable {V : Type*} [Fintype V]

/-- Weighted sum network utility $J = \sum_{i \in V} \alpha_i U(S_i)$ evaluated at throughput
vector $S : V \to \mathbb{R}$. -/
def weightedUtility (α : V → ℝ) (U : ℝ → ℝ) (S : V → ℝ) : ℝ :=
  ∑ i : V, α i * U (S i)

@[simp]
lemma weightedUtility_apply (α : V → ℝ) (U : ℝ → ℝ) (S : V → ℝ) :
    weightedUtility α U S = ∑ i : V, α i * U (S i) := by
  unfold weightedUtility; rfl

lemma weightedUtility_def (α : V → ℝ) (U : ℝ → ℝ) :
    weightedUtility α U = fun S ↦ ∑ i : V, α i * U (S i) := by
  unfold weightedUtility; rfl

/-- Weighted network utility $J(p) = \sum_{i \in V} \alpha_i U(S_i(p))$ evaluated at the exact
Markov-chain saturation throughput `saturationThroughput G p T π`. -/
def csmaWeightedUtility [DecidableEq V] (G : SimpleGraph V) (p : V → ℝ)
    (T : ℕ) [NeZero T] (π : (V → Fin T) → ℝ) (α : V → ℝ) (U : ℝ → ℝ) : ℝ :=
  weightedUtility α U (saturationThroughput G p T π)

@[simp]
lemma csmaWeightedUtility_apply [DecidableEq V] (G : SimpleGraph V) (p : V → ℝ)
    (T : ℕ) [NeZero T] (π : (V → Fin T) → ℝ) (α : V → ℝ) (U : ℝ → ℝ) :
    csmaWeightedUtility G p T π α U =
      weightedUtility α U (saturationThroughput G p T π) := by
  unfold csmaWeightedUtility; rfl

/-- Monotonicity of weighted utility with respect to per-node throughputs when weights are
nonnegative and the scalar utility function $U$ is monotone. -/
lemma weightedUtility_mono {α : V → ℝ} (hα : ∀ i : V, 0 ≤ α i)
    {U : ℝ → ℝ} (hU : Monotone U) {S₁ S₂ : V → ℝ} (hS : ∀ i : V, S₁ i ≤ S₂ i) :
    weightedUtility α U S₁ ≤ weightedUtility α U S₂ := by
  simp only [weightedUtility_apply]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hU (hS i)) (hα i)

/-- Nonnegativity of weighted utility when weights and node utilities are nonnegative. -/
lemma weightedUtility_nonneg {α : V → ℝ} (hα : ∀ i : V, 0 ≤ α i)
    {U : ℝ → ℝ} {S : V → ℝ} (hU : ∀ i : V, 0 ≤ U (S i)) :
    0 ≤ weightedUtility α U S := by
  simp only [weightedUtility_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (hU i)

/-- Nonnegativity of weighted utility for a monotone utility satisfying $0 \le U(0)$ on
nonnegative throughput vectors. -/
lemma weightedUtility_nonneg_of_monotone {α : V → ℝ} (hα : ∀ i : V, 0 ≤ α i)
    {U : ℝ → ℝ} (hU : Monotone U) (hU0 : 0 ≤ U 0)
    {S : V → ℝ} (hS : ∀ i : V, 0 ≤ S i) :
    0 ≤ weightedUtility α U S :=
  weightedUtility_nonneg hα fun i ↦ le_trans hU0 (hU (hS i))

/-- Exact Markov saturation throughput is nonnegative whenever $p \in [0, 1]^V$ and
$\pi \ge 0$. -/
lemma saturationThroughput_nonneg [DecidableEq V] (G : SimpleGraph V) {p : V → ℝ}
    (hp : ValidProb p) (T : ℕ) [NeZero T] {π : (V → Fin T) → ℝ}
    (hπ : ∀ s : V → Fin T, 0 ≤ π s) (i : V) :
    0 ≤ saturationThroughput G p T π i := by
  rw [saturationThroughput_apply]
  refine mul_nonneg (Nat.cast_nonneg T) (Finset.sum_nonneg fun s _ ↦ ?_)
  refine mul_nonneg (hπ s) ?_
  rw [succProb_apply]
  refine Finset.sum_nonneg fun tx _ ↦ ?_
  split_ifs
  · exact txWeight_nonneg hp tx
  · exact le_rfl

/-- Nonnegativity of CSMA weighted network utility under valid probabilities, nonnegative state
weights, nonnegative node weights $\alpha_i$, and monotone $U$ with $U(0) \ge 0$. -/
lemma csmaWeightedUtility_nonneg [DecidableEq V] (G : SimpleGraph V) {p : V → ℝ}
    (hp : ValidProb p) (T : ℕ) [NeZero T] {π : (V → Fin T) → ℝ}
    (hπ : ∀ s : V → Fin T, 0 ≤ π s) {α : V → ℝ} (hα : ∀ i : V, 0 ≤ α i)
    {U : ℝ → ℝ} (hU : Monotone U) (hU0 : 0 ≤ U 0) :
    0 ≤ csmaWeightedUtility G p T π α U :=
  weightedUtility_nonneg_of_monotone hα hU hU0 (saturationThroughput_nonneg G hp T hπ)

end WeightedUtility

section UnitIntervalProjection

/-- Euclidean projection $[x]_{[0,1]} = \min(\max(x, 0), 1)$ of a real number onto $[0, 1]$. -/
def projUnitInterval (x : ℝ) : ℝ :=
  min (max x 0) 1

@[simp]
lemma projUnitInterval_apply (x : ℝ) :
    projUnitInterval x = min (max x 0) 1 := by
  unfold projUnitInterval; rfl

lemma projUnitInterval_def :
    projUnitInterval = fun x : ℝ ↦ min (max x 0) 1 := by
  unfold projUnitInterval; rfl

/-- The projection $[x]_{[0,1]}$ always lies in $[0, 1]$. -/
lemma projUnitInterval_mem_Icc (x : ℝ) :
    projUnitInterval x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [projUnitInterval_apply]
  exact ⟨le_min (le_max_right x 0) zero_le_one, min_le_right _ _⟩

/-- Every point already in $[0, 1]$ is fixed by `projUnitInterval`. -/
lemma projUnitInterval_eq_self_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    projUnitInterval x = x := by
  rcases Set.mem_Icc.mp hx with ⟨h0, h1⟩
  rw [projUnitInterval_apply, max_eq_left h0, min_eq_left h1]

/-- `projUnitInterval` is idempotent. -/
lemma projUnitInterval_idem (x : ℝ) :
    projUnitInterval (projUnitInterval x) = projUnitInterval x :=
  projUnitInterval_eq_self_of_mem_Icc (projUnitInterval_mem_Icc x)

private lemma abs_max_zero_sub_le (x y : ℝ) :
    |max x 0 - max y 0| ≤ |x - y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · simp [max_eq_left hx, max_eq_left hy]

private lemma abs_min_one_sub_le (a b : ℝ) :
    |min a 1 - min b 1| ≤ |a - b| := by
  rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
  · simp [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · simp [min_eq_right ha, min_eq_right hb]

/-- `projUnitInterval` is 1-Lipschitz (non-expansive) on $\mathbb{R}$. -/
lemma abs_projUnitInterval_sub_le (x y : ℝ) :
    |projUnitInterval x - projUnitInterval y| ≤ |x - y| := by
  rw [projUnitInterval_apply, projUnitInterval_apply]
  exact le_trans (abs_min_one_sub_le (max x 0) (max y 0)) (abs_max_zero_sub_le x y)

private lemma projUnitInterval_variational_of_eq (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (x - projUnitInterval x) * (y - projUnitInterval x) ≤ 0 := by
  rcases Set.mem_Icc.mp hy with ⟨hy0, hy1⟩
  rcases le_total x 0 with hx0 | hx0
  · have hp : projUnitInterval x = 0 := by
      rw [projUnitInterval_apply, max_eq_right hx0, min_eq_left zero_le_one]
    rw [hp, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hx0 hy0
  · rcases le_total x 1 with hx1 | hx1
    · have hp : projUnitInterval x = x :=
        projUnitInterval_eq_self_of_mem_Icc ⟨hx0, hx1⟩
      rw [hp, sub_self, zero_mul]
    · have hp : projUnitInterval x = 1 := by
        rw [projUnitInterval_apply, max_eq_left hx0, min_eq_right hx1]
      rw [hp]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- Variational inequality characterization of the Euclidean projection onto $[0, 1]$:
$z = [x]_{[0,1]}$ if and only if $z \in [0, 1]$ and $(x - z)(y - z) \le 0$ for all $y \in [0, 1]$.
-/
lemma projUnitInterval_variational_iff (x z : ℝ) :
    z = projUnitInterval x ↔
      z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ y ∈ Set.Icc (0 : ℝ) 1, (x - z) * (y - z) ≤ 0 := by
  constructor
  · rintro rfl
    exact ⟨projUnitInterval_mem_Icc x, fun _ hy ↦ projUnitInterval_variational_of_eq x hy⟩
  · rintro ⟨hz, hvar⟩
    set p₀ := projUnitInterval x
    have hp₀_mem : p₀ ∈ Set.Icc (0 : ℝ) 1 := projUnitInterval_mem_Icc x
    have h1 : (x - z) * (p₀ - z) ≤ 0 := hvar p₀ hp₀_mem
    have h2 : (x - p₀) * (z - p₀) ≤ 0 := projUnitInterval_variational_of_eq x hz
    have hsq : (p₀ - z) ^ 2 ≤ 0 := by nlinarith
    have hnsq : 0 ≤ (p₀ - z) ^ 2 := sq_nonneg (p₀ - z)
    nlinarith

end UnitIntervalProjection

section ProjectedGradientAscent

variable {V : Type*}

/-- One step of projected gradient ascent on the unit hypercube $[0, 1]^V$:
$p^{(k+1)}_i = [p^{(k)}_i + \eta \, (\nabla J(p^{(k)}))_i]_{[0,1]}$. -/
def projGradStep (grad : (V → ℝ) → V → ℝ) (η : ℝ) (p : V → ℝ) : V → ℝ :=
  fun i ↦ projUnitInterval (p i + η * grad p i)

@[simp]
lemma projGradStep_apply (grad : (V → ℝ) → V → ℝ) (η : ℝ) (p : V → ℝ) (i : V) :
    projGradStep grad η p i = projUnitInterval (p i + η * grad p i) := by
  unfold projGradStep; rfl

lemma projGradStep_def (grad : (V → ℝ) → V → ℝ) (η : ℝ) (p : V → ℝ) :
    projGradStep grad η p = fun i ↦ projUnitInterval (p i + η * grad p i) := by
  unfold projGradStep; rfl

/-- Projected gradient ascent trajectory $p^{(k)}$ initialized at $p^{(0)} = p_0$ with step-size
schedule $(\eta_k)_{k \ge 0}$. -/
def projGradIter (grad : (V → ℝ) → V → ℝ) (η : ℕ → ℝ) (p₀ : V → ℝ) : ℕ → V → ℝ
  | 0 => p₀
  | k + 1 => projGradStep grad (η k) (projGradIter grad η p₀ k)

@[simp]
lemma projGradIter_zero (grad : (V → ℝ) → V → ℝ) (η : ℕ → ℝ) (p₀ : V → ℝ) :
    projGradIter grad η p₀ 0 = p₀ := by
  unfold projGradIter; rfl

@[simp]
lemma projGradIter_succ (grad : (V → ℝ) → V → ℝ) (η : ℕ → ℝ) (p₀ : V → ℝ) (k : ℕ) :
    projGradIter grad η p₀ (k + 1) =
      projGradStep grad (η k) (projGradIter grad η p₀ k) := by
  conv_lhs => unfold projGradIter

/-- Every projected gradient ascent step produces a valid probability vector in $[0, 1]^V$. -/
lemma projGradStep_validProb (grad : (V → ℝ) → V → ℝ) (η : ℝ) (p : V → ℝ) :
    ValidProb (projGradStep grad η p) :=
  (validProb_iff _).mpr fun i ↦ projUnitInterval_mem_Icc (p i + η * grad p i)

/-- Every iterate $p^{(k)}$ ($k \ge 0$) of projected gradient ascent remains in $[0, 1]^V$
whenever $p^{(0)} \in [0, 1]^V$. -/
lemma projGradIter_validProb (grad : (V → ℝ) → V → ℝ) (η : ℕ → ℝ) {p₀ : V → ℝ}
    (hp₀ : ValidProb p₀) : ∀ k : ℕ, ValidProb (projGradIter grad η p₀ k)
  | 0 => hp₀
  | k + 1 => projGradStep_validProb grad (η k) (projGradIter grad η p₀ k)

/-- First-order KKT / variational optimality characterization of fixed points of projected
gradient ascent on $[0, 1]^V$ for any positive step size $\eta > 0$:
$p = [p + \eta \, \mathrm{grad}(p)]_{[0,1]^V}$ if and only if $p \in [0, 1]^V$ and
$\langle \mathrm{grad}(p), y - p \rangle \le 0$ for all $y \in [0, 1]^V$. -/
theorem projGradStep_fixed_iff_variational [Fintype V]
    (grad : (V → ℝ) → V → ℝ) {η : ℝ} (hη : 0 < η) (p : V → ℝ) :
    projGradStep grad η p = p ↔
      ValidProb p ∧ ∀ y : V → ℝ, ValidProb y → ∑ i : V, grad p i * (y i - p i) ≤ 0 := by
  classical
  constructor
  · intro hfix
    have hp : ValidProb p := hfix ▸ projGradStep_validProb grad η p
    refine ⟨hp, fun y hy ↦ Finset.sum_nonpos fun i _ ↦ ?_⟩
    have hi : p i = projUnitInterval (p i + η * grad p i) :=
      (congrFun hfix i).symm
    have hvar := ((projUnitInterval_variational_iff (p i + η * grad p i) (p i)).mp hi).2
      (y i) ((validProb_iff y).mp hy i)
    have hmul : η * (grad p i * (y i - p i)) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hmul hη
  · rintro ⟨hp, hvar⟩
    funext i
    symm
    rw [projGradStep_apply, projUnitInterval_variational_iff]
    refine ⟨(validProb_iff p).mp hp i, fun t ht ↦ ?_⟩
    let y : V → ℝ := Function.update p i t
    have hy : ValidProb y := by
      rw [validProb_iff]
      intro j
      by_cases hji : j = i
      · subst hji
        simpa [y] using ht
      · simp [y, hji, (validProb_iff p).mp hp j]
    have hsum : ∑ j : V, grad p j * (y j - p j) = grad p i * (t - p i) := by
      rw [Finset.sum_eq_single i]
      · simp [y]
      · intro j _ hji
        simp [y, hji]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    have hcoord : grad p i * (t - p i) ≤ 0 := hsum ▸ hvar y hy
    have hmul : η * (grad p i * (t - p i)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hη.le hcoord
    linarith

end ProjectedGradientAscent

section ThreeNodeGradient

/-- Partition function $Z(p) = 1 + q_1 p_2 + q_1 p_0 + p_1 + q_1 p_0 p_2$ ($q_1 = 1 - p_1$)
normalizing the stationary distribution of the 3-node non-complete conflict graph at $T = 2$. -/
def threeNodePartition (p : Fin 3 → ℝ) : ℝ :=
  1 + (1 - p 1) * p 2 + (1 - p 1) * p 0 + p 1 + (1 - p 1) * p 0 * p 2

@[simp]
lemma threeNodePartition_apply (p : Fin 3 → ℝ) :
    threeNodePartition p =
      1 + (1 - p 1) * p 2 + (1 - p 1) * p 0 + p 1 + (1 - p 1) * p 0 * p 2 := by
  unfold threeNodePartition; rfl

/-- For every valid probability vector $p \in [0, 1]^3$, the 3-node partition function satisfies
$1 \le Z(p)$. -/
lemma one_le_threeNodePartition {p : Fin 3 → ℝ} (hp : ValidProb p) :
    1 ≤ threeNodePartition p := by
  obtain ⟨hp0_lo, _⟩ := (validProb_iff p).mp hp 0
  obtain ⟨hp1_lo, hp1_hi⟩ := (validProb_iff p).mp hp 1
  obtain ⟨hp2_lo, _⟩ := (validProb_iff p).mp hp 2
  have hq1 : 0 ≤ 1 - p 1 := sub_nonneg.mpr hp1_hi
  have h1 : 0 ≤ (1 - p 1) * p 2 := mul_nonneg hq1 hp2_lo
  have h2 : 0 ≤ (1 - p 1) * p 0 := mul_nonneg hq1 hp0_lo
  have h3 : 0 ≤ (1 - p 1) * p 0 * p 2 := mul_nonneg h2 hp2_lo
  rw [threeNodePartition_apply]
  linarith

lemma threeNodePartition_pos {p : Fin 3 → ℝ} (hp : ValidProb p) :
    0 < threeNodePartition p :=
  lt_of_lt_of_le zero_lt_one (one_le_threeNodePartition hp)

lemma threeNodePartition_ne_zero {p : Fin 3 → ℝ} (hp : ValidProb p) :
    threeNodePartition p ≠ 0 :=
  ne_of_gt (threeNodePartition_pos hp)

/-- Unnormalized numerator (including the packet-duration factor $T = 2$) of the closed-form
3-node saturation throughput $S_m(p)$ in eq. `(18)` (`eqn:3rates`). -/
def threeNodeRateNum (p : Fin 3 → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => 2 * (p 0 * (1 - p 1) * (1 - p 2) + p 0 * (1 - p 1) * p 2 + (1 - p 1) * p 0 * p 2)
  | ⟨1, _⟩ => 2 * ((1 - p 0) * p 1 * (1 - p 2))
  | ⟨2, _⟩ => 2 * (p 0 * (1 - p 1) * p 2 + (1 - p 0) * (1 - p 1) * p 2 + p 0 * (1 - p 1) * p 2)

@[simp]
lemma threeNodeRateNum_zero (p : Fin 3 → ℝ) :
    threeNodeRateNum p 0 =
      2 * (p 0 * (1 - p 1) * (1 - p 2) + p 0 * (1 - p 1) * p 2 + (1 - p 1) * p 0 * p 2) := by
  unfold threeNodeRateNum; rfl

@[simp]
lemma threeNodeRateNum_one (p : Fin 3 → ℝ) :
    threeNodeRateNum p 1 = 2 * ((1 - p 0) * p 1 * (1 - p 2)) := by
  unfold threeNodeRateNum; rfl

@[simp]
lemma threeNodeRateNum_two (p : Fin 3 → ℝ) :
    threeNodeRateNum p 2 =
      2 * (p 0 * (1 - p 1) * p 2 + (1 - p 0) * (1 - p 1) * p 2 + p 0 * (1 - p 1) * p 2) := by
  unfold threeNodeRateNum; rfl

/-- Closed-form saturation throughput $S_m(p)$ ($m \in \{0, 1, 2\}$) for the 3-node non-complete
network at $T = 2$ from eq. `(18)` (`eqn:3rates`). -/
def threeNodeClosedRate (p : Fin 3 → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ =>
    2 * ((p 0 * (1 - p 1) * (1 - p 2) + p 0 * (1 - p 1) * p 2 + (1 - p 1) * p 0 * p 2) /
      threeNodePartition p)
  | ⟨1, _⟩ =>
    2 * (((1 - p 0) * p 1 * (1 - p 2)) / threeNodePartition p)
  | ⟨2, _⟩ =>
    2 * ((p 0 * (1 - p 1) * p 2 + (1 - p 0) * (1 - p 1) * p 2 + p 0 * (1 - p 1) * p 2) /
      threeNodePartition p)

@[simp]
lemma threeNodeClosedRate_zero (p : Fin 3 → ℝ) :
    threeNodeClosedRate p 0 =
      2 * ((p 0 * (1 - p 1) * (1 - p 2) + p 0 * (1 - p 1) * p 2 + (1 - p 1) * p 0 * p 2) /
        threeNodePartition p) := by
  unfold threeNodeClosedRate; rfl

@[simp]
lemma threeNodeClosedRate_one (p : Fin 3 → ℝ) :
    threeNodeClosedRate p 1 =
      2 * (((1 - p 0) * p 1 * (1 - p 2)) / threeNodePartition p) := by
  unfold threeNodeClosedRate; rfl

@[simp]
lemma threeNodeClosedRate_two (p : Fin 3 → ℝ) :
    threeNodeClosedRate p 2 =
      2 * ((p 0 * (1 - p 1) * p 2 + (1 - p 0) * (1 - p 1) * p 2 + p 0 * (1 - p 1) * p 2) /
        threeNodePartition p) := by
  unfold threeNodeClosedRate; rfl

/-- Every closed-form 3-node throughput rate equals `threeNodeRateNum p m / threeNodePartition p`.
-/
lemma threeNodeClosedRate_eq_div (p : Fin 3 → ℝ) (m : Fin 3) :
    threeNodeClosedRate p m = threeNodeRateNum p m / threeNodePartition p := by
  fin_cases m <;> simp [mul_div_assoc]

/-- Exact partial derivative $\partial Z(p) / \partial p_i$ of the 3-node partition function. -/
def threeNodePartitionPartial (p : Fin 3 → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => (1 - p 1) + (1 - p 1) * p 2
  | ⟨1, _⟩ => 1 - p 0 - p 2 - p 0 * p 2
  | ⟨2, _⟩ => (1 - p 1) + (1 - p 1) * p 0

@[simp]
lemma threeNodePartitionPartial_zero (p : Fin 3 → ℝ) :
    threeNodePartitionPartial p 0 = (1 - p 1) + (1 - p 1) * p 2 := by
  unfold threeNodePartitionPartial; rfl

@[simp]
lemma threeNodePartitionPartial_one (p : Fin 3 → ℝ) :
    threeNodePartitionPartial p 1 = 1 - p 0 - p 2 - p 0 * p 2 := by
  unfold threeNodePartitionPartial; rfl

@[simp]
lemma threeNodePartitionPartial_two (p : Fin 3 → ℝ) :
    threeNodePartitionPartial p 2 = (1 - p 1) + (1 - p 1) * p 0 := by
  unfold threeNodePartitionPartial; rfl

/-- Exact partial derivative $\partial N_m(p) / \partial p_i$ of the 3-node rate numerator. -/
def threeNodeRateNumPartial (p : Fin 3 → ℝ) (m i : Fin 3) : ℝ :=
  match m, i with
  | ⟨0, _⟩, ⟨0, _⟩ => 2 * ((1 - p 1) * (1 - p 2) + (1 - p 1) * p 2 + (1 - p 1) * p 2)
  | ⟨0, _⟩, ⟨1, _⟩ => -2 * (p 0 * (1 - p 2) + p 0 * p 2 + p 0 * p 2)
  | ⟨0, _⟩, ⟨2, _⟩ => 2 * (-p 0 * (1 - p 1) + p 0 * (1 - p 1) + (1 - p 1) * p 0)
  | ⟨1, _⟩, ⟨0, _⟩ => -2 * (p 1 * (1 - p 2))
  | ⟨1, _⟩, ⟨1, _⟩ => 2 * ((1 - p 0) * (1 - p 2))
  | ⟨1, _⟩, ⟨2, _⟩ => -2 * ((1 - p 0) * p 1)
  | ⟨2, _⟩, ⟨0, _⟩ => 2 * ((1 - p 1) * p 2 - (1 - p 1) * p 2 + (1 - p 1) * p 2)
  | ⟨2, _⟩, ⟨1, _⟩ => -2 * (p 0 * p 2 + (1 - p 0) * p 2 + p 0 * p 2)
  | ⟨2, _⟩, ⟨2, _⟩ => 2 * (p 0 * (1 - p 1) + (1 - p 0) * (1 - p 1) + p 0 * (1 - p 1))

/-- Exact partial derivative $\partial S_m(p) / \partial p_i$ given by the quotient rule
$(N'_m \, Z - N_m \, Z') / Z^2$. -/
def threeNodeRatePartial (p : Fin 3 → ℝ) (m i : Fin 3) : ℝ :=
  (threeNodeRateNumPartial p m i * threeNodePartition p -
    threeNodeRateNum p m * threeNodePartitionPartial p i) /
    threeNodePartition p ^ 2

@[simp]
lemma threeNodeRatePartial_apply (p : Fin 3 → ℝ) (m i : Fin 3) :
    threeNodeRatePartial p m i =
      (threeNodeRateNumPartial p m i * threeNodePartition p -
        threeNodeRateNum p m * threeNodePartitionPartial p i) /
        threeNodePartition p ^ 2 := by
  unfold threeNodeRatePartial; rfl

private lemma threeNodePartition_update_eq (p : Fin 3 → ℝ) (i : Fin 3) (x : ℝ) :
    threeNodePartition (Function.update p i x) =
      threeNodePartition p + threeNodePartitionPartial p i * (x - p i) := by
  fin_cases i <;>
    simp [threeNodePartition, threeNodePartitionPartial] <;>
    ring

private lemma threeNodeRateNum_update_eq (p : Fin 3 → ℝ) (m i : Fin 3) (x : ℝ) :
    threeNodeRateNum (Function.update p i x) m =
      threeNodeRateNum p m + threeNodeRateNumPartial p m i * (x - p i) := by
  fin_cases m <;> fin_cases i <;>
    simp [threeNodeRateNum, threeNodeRateNumPartial] <;>
    ring

private lemma hasDerivAt_affine_update {f : ℝ → ℝ} (c d x₀ : ℝ)
    (hf : ∀ x : ℝ, f x = c + d * (x - x₀)) :
    HasDerivAt f d x₀ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ c + d * (x - x₀)) (d * 1) x₀ :=
    ((hasDerivAt_id x₀).sub_const x₀ |>.const_mul d |>.const_add c)
  rw [mul_one] at h1
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hf)

private lemma hasDerivAt_threeNodePartition_update (p : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun x ↦ threeNodePartition (Function.update p i x))
      (threeNodePartitionPartial p i) (p i) :=
  hasDerivAt_affine_update (threeNodePartition p) (threeNodePartitionPartial p i) (p i)
    (threeNodePartition_update_eq p i)

private lemma hasDerivAt_threeNodeRateNum_update (p : Fin 3 → ℝ) (m i : Fin 3) :
    HasDerivAt (fun x ↦ threeNodeRateNum (Function.update p i x) m)
      (threeNodeRateNumPartial p m i) (p i) :=
  hasDerivAt_affine_update (threeNodeRateNum p m) (threeNodeRateNumPartial p m i) (p i)
    (threeNodeRateNum_update_eq p m i)

/-- Exact partial derivative of each closed-form 3-node saturation throughput rate $S_m(p)$
with respect to $p_i$ at every valid probability vector $p \in [0, 1]^3$. -/
theorem hasDerivAt_threeNodeClosedRate {p : Fin 3 → ℝ} (hp : ValidProb p) (m i : Fin 3) :
    HasDerivAt (fun x ↦ threeNodeClosedRate (Function.update p i x) m)
      (threeNodeRatePartial p m i) (p i) := by
  have hden_ne : threeNodePartition (Function.update p i (p i)) ≠ 0 := by
    rw [Function.update_eq_self]
    exact threeNodePartition_ne_zero hp
  have hdiv := HasDerivAt.fun_div
    (hasDerivAt_threeNodeRateNum_update p m i)
    (hasDerivAt_threeNodePartition_update p i)
    hden_ne
  rw [Function.update_eq_self] at hdiv
  refine hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  exact threeNodeClosedRate_eq_div (Function.update p i x) m

/-- Exact chain-rule partial derivative of the weighted network utility
$J(p) = \sum_{m=0}^{2} \alpha_m U(S_m(p))$ for the 3-node non-complete conflict graph
(eq. `(25)`). -/
theorem hasDerivAt_weightedUtility_threeNodeClosedRate
    (α : Fin 3 → ℝ) {U : ℝ → ℝ} {U' : Fin 3 → ℝ} {p : Fin 3 → ℝ}
    (hp : ValidProb p)
    (hU : ∀ m : Fin 3, HasDerivAt U (U' m) (threeNodeClosedRate p m))
    (i : Fin 3) :
    HasDerivAt
      (fun x ↦ weightedUtility α U (threeNodeClosedRate (Function.update p i x)))
      (∑ m : Fin 3, α m * U' m * threeNodeRatePartial p m i)
      (p i) := by
  have hterm : ∀ m ∈ (Finset.univ : Finset (Fin 3)),
      HasDerivAt (fun x ↦ α m * U (threeNodeClosedRate (Function.update p i x) m))
        (α m * U' m * threeNodeRatePartial p m i) (p i) := by
    intro m _
    have hcomp : HasDerivAt (fun x ↦ U (threeNodeClosedRate (Function.update p i x) m))
        (U' m * threeNodeRatePartial p m i) (p i) := by
      have hUm : HasDerivAt U (U' m) (threeNodeClosedRate (Function.update p i (p i)) m) := by
        rw [Function.update_eq_self]
        exact hU m
      exact hUm.comp (p i) (hasDerivAt_threeNodeClosedRate hp m i)
    have hmul := hcomp.const_mul (α m)
    rwa [← mul_assoc] at hmul
  exact HasDerivAt.fun_sum hterm

/-- Expanded 3-term form of eq. `(25)`:
$$\frac{\partial J}{\partial p_i} = \alpha_0 U'(S_0) \frac{\partial S_0}{\partial p_i}
  + \alpha_1 U'(S_1) \frac{\partial S_1}{\partial p_i}
  + \alpha_2 U'(S_2) \frac{\partial S_2}{\partial p_i}.$$ -/
theorem hasDerivAt_weightedUtility_threeNodeClosedRate_expanded
    (α : Fin 3 → ℝ) {U : ℝ → ℝ} {U' : Fin 3 → ℝ} {p : Fin 3 → ℝ}
    (hp : ValidProb p)
    (hU : ∀ m : Fin 3, HasDerivAt U (U' m) (threeNodeClosedRate p m))
    (i : Fin 3) :
    HasDerivAt
      (fun x ↦ weightedUtility α U (threeNodeClosedRate (Function.update p i x)))
      (α 0 * U' 0 * threeNodeRatePartial p 0 i +
        α 1 * U' 1 * threeNodeRatePartial p 1 i +
        α 2 * U' 2 * threeNodeRatePartial p 2 i)
      (p i) := by
  have h := hasDerivAt_weightedUtility_threeNodeClosedRate α hp hU i
  rwa [Fin.sum_univ_three] at h

end ThreeNodeGradient

end

end Papers.arxiv_2503_09869
