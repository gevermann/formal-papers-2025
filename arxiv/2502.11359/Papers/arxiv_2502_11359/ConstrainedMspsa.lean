module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanrui Gong, James C. Spall,
   "Simulation-Based Optimization for Policy Incentives and Planning of Hybrid Microgrids",
   arXiv:2502.11359, https://arxiv.org/abs/2502.11359. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constrained MSPSA Algorithm and Popova Island Case Study Parameters

This module formalizes the constrained mixed-variable simultaneous perturbation stochastic
approximation (MSPSA) algorithm and the Popova Island microgrid planning parameters from
Nanrui Gong and James C. Spall, *"Simulation-Based Optimization for Policy Incentives and
Planning of Hybrid Microgrids"*:

1. **MSPSA gain schedules**: `MspsaParams`, `mspsaStepGain`, and `mspsaPerturbGain`, expressing
   `a_k = a / (k + 1 + A)^α` and `c_k = c / (k + 1)^γ` via `ProbabilityTheory.polyStepSize`,
   together with positivity, strict antitonicity, convergence to `0`, non-summability of `a_k`
   for `0 < α ≤ 1`, and square-summability of `a_k / c_k` for `1 < 2 * (α - γ)`.
2. **Hadamard simultaneous-perturbation gradient estimator**: `hadamardGradEst`, `rademacherVec`,
   and `quadObj`, establishing exact gradient decomposition on affine objectives and unbiasedness
   over Rademacher `±1` perturbations for arbitrary symmetric quadratic objectives.
3. **Euclidean box projection, projected MSPSA iterates, and discrete rounding**: `boxProject`
   specialized from `BoxProjection.extendedEuclideanBoxProj`, membership in coordinate bounds,
   identification with `GameTheory.hilbertProjection`, global `1`-Lipschitz continuity, projected
   MSPSA updates (`mspsaStep`, `mspsaProjectedStep`), and coordinatewise rounding
   (`roundDiscreteCoords`, `roundDiscreteIndex`).
4. **Quadratic exterior penalty loss**: `quadraticPenaltyLoss`, lower bound by net present cost,
   exact characterization of zero penalty via feasibility `HLL ≤ h_max`, monotonicity in the
   penalty parameter, and convexity of the quadratic penalty term.
5. **Popova Island case study parameters**: `popovaPvIrradianceStd`, `popovaWindWeibullShape`,
   `popovaWindWeibullScale`, `popovaMspsaParams`, and `popovaInitPoint`, with verified divergence
   of `a_k` and square-summability of `a_k / c_k`.

## Main declarations

* `Papers.arxiv_2502_11359.MspsaParams`, `Papers.arxiv_2502_11359.mspsaStepGain`,
  `Papers.arxiv_2502_11359.mspsaPerturbGain`: MSPSA step and perturbation gain sequences.
* `Papers.arxiv_2502_11359.not_summable_mspsaStepGain`,
  `Papers.arxiv_2502_11359.summable_mspsaStepGain_div_perturbGain_sq`: Robbins–Monro-type
  summability properties of the MSPSA gain schedules.
* `Papers.arxiv_2502_11359.hadamardGradEst`, `Papers.arxiv_2502_11359.rademacherVec`,
  `Papers.arxiv_2502_11359.quadObj`,
  `Papers.arxiv_2502_11359.hadamardGradEst_affine_rademacher`,
  `Papers.arxiv_2502_11359.rademacher_avg_hadamardGradEst_quadratic`: Hadamard simultaneous
  perturbation gradient estimator and exact Rademacher expectation on symmetric quadratics.
* `Papers.arxiv_2502_11359.boxProject`, `Papers.arxiv_2502_11359.boxProject_mem`,
  `Papers.arxiv_2502_11359.boxProject_eq_hilbertProjection`,
  `Papers.arxiv_2502_11359.lipschitzWith_one_boxProject`,
  `Papers.arxiv_2502_11359.mspsaStep`, `Papers.arxiv_2502_11359.mspsaProjectedStep`,
  `Papers.arxiv_2502_11359.roundDiscreteCoords`: Euclidean box projection, projected MSPSA
  step, and discrete-coordinate rounding operator.
* `Papers.arxiv_2502_11359.quadraticPenaltyLoss`,
  `Papers.arxiv_2502_11359.quadraticPenaltyLoss_ge_npc`,
  `Papers.arxiv_2502_11359.quadraticPenaltyLoss_eq_npc_iff`,
  `Papers.arxiv_2502_11359.quadraticPenaltyLoss_mono_penalty`,
  `Papers.arxiv_2502_11359.convexOn_quadraticPenaltyTerm`: quadratic exterior penalty loss for
  the hours-of-lost-load constraint.
* `Papers.arxiv_2502_11359.popovaPvIrradianceStd`,
  `Papers.arxiv_2502_11359.popovaWindWeibullShape`,
  `Papers.arxiv_2502_11359.popovaWindWeibullScale`,
  `Papers.arxiv_2502_11359.popovaMspsaParams`, `Papers.arxiv_2502_11359.popovaInitPoint`:
  Popova Island meteorological, algorithmic, and initial configuration parameters.

## Source correspondence

Anchored to `raymondpaper.tex`:

* Section III, Step 1: `MspsaParams`, `mspsaStepGain`, `mspsaPerturbGain`,
  `mspsaStepGain_eq_polyStepSize`, `mspsaPerturbGain_eq_polyStepSize`, `mspsaStepGain_pos`,
  `mspsaPerturbGain_pos`, `mspsaStepGain_strictAnti`, `mspsaPerturbGain_strictAnti`,
  `tendsto_mspsaStepGain_zero`, `tendsto_mspsaPerturbGain_zero`, `not_summable_mspsaStepGain`,
  `summable_mspsaStepGain_div_perturbGain_sq`, `isRobbinsMonroStepSize_mspsaStepGain`.
* Section III, Steps 2–4: `hadamardGradEst`, `rademacherVec`, `quadObj`,
  `hadamardGradEst_affine_rademacher`, `rademacher_avg_hadamardGradEst_quadratic`.
* Section III, Steps 5–6 and constrained projection display: `boxProject`, `boxProject_mem`,
  `boxProject_eq_hilbertProjection`, `lipschitzWith_one_boxProject`, `mspsaStep`,
  `mspsaProjectedStep`, `roundDiscreteIndex`, `roundDiscreteCoords`.
* Section III, Equation (11): `quadraticPenaltyLoss`, `quadraticPenaltyLoss_ge_npc`,
  `quadraticPenaltyLoss_eq_npc_iff`, `quadraticPenaltyLoss_mono_penalty`,
  `convexOn_quadraticPenaltyTerm`.
* Section IV (Popova Island case study): `popovaPvIrradianceStd`, `popovaWindWeibullShape`,
  `popovaWindWeibullScale`, `popovaMspsaParams`, `popovaInitPoint`,
  `not_summable_mspsaStepGain_popova`, `summable_mspsaStepGain_div_perturbGain_sq_popova`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2502_11359

/-! ### MSPSA Gain Sequences -/

/-- Gain parameters `(a, c, A, α, γ)` governing the step-size sequence
`a_k = a / (k + 1 + A)^α` and perturbation-size sequence `c_k = c / (k + 1)^γ` in MSPSA. -/
@[ext]
structure MspsaParams where
  /-- Numerator gain `a` for the iterate update step sequence. -/
  a : ℝ
  /-- Numerator gain `c` for the simultaneous perturbation amplitude sequence. -/
  c : ℝ
  /-- Stability offset `A` in the denominator of the step-size gain sequence. -/
  A : ℝ
  /-- Decay exponent `α` for the iterate update step sequence. -/
  alpha : ℝ
  /-- Decay exponent `γ` for the simultaneous perturbation amplitude sequence. -/
  gamma : ℝ

/-- Iterate update step-size gain sequence `a_k = a / (k + 1 + A)^α` for MSPSA. -/
noncomputable def mspsaStepGain (p : MspsaParams) (k : ℕ) : ℝ :=
  p.a / ((k : ℝ) + 1 + p.A) ^ p.alpha

/-- Definitional unfolding of `mspsaStepGain`. -/
theorem mspsaStepGain_def (p : MspsaParams) (k : ℕ) :
    mspsaStepGain p k = p.a / ((k : ℝ) + 1 + p.A) ^ p.alpha := rfl

/-- Simultaneous perturbation amplitude sequence `c_k = c / (k + 1)^γ` for MSPSA. -/
noncomputable def mspsaPerturbGain (p : MspsaParams) (k : ℕ) : ℝ :=
  p.c / ((k : ℝ) + 1) ^ p.gamma

/-- Definitional unfolding of `mspsaPerturbGain`. -/
theorem mspsaPerturbGain_def (p : MspsaParams) (k : ℕ) :
    mspsaPerturbGain p k = p.c / ((k : ℝ) + 1) ^ p.gamma := rfl

/-- Identification of `mspsaStepGain p` with
`ProbabilityTheory.polyStepSize p.a (1 + p.A) p.alpha`. -/
theorem mspsaStepGain_eq_polyStepSize (p : MspsaParams) :
    mspsaStepGain p = ProbabilityTheory.polyStepSize p.a (1 + p.A) p.alpha := by
  ext k
  rw [mspsaStepGain_def, ProbabilityTheory.polyStepSize_apply, add_assoc]

/-- Identification of `mspsaPerturbGain p` with `ProbabilityTheory.polyStepSize p.c 1 p.gamma`. -/
theorem mspsaPerturbGain_eq_polyStepSize (p : MspsaParams) :
    mspsaPerturbGain p = ProbabilityTheory.polyStepSize p.c 1 p.gamma := by
  ext k
  rw [mspsaPerturbGain_def, ProbabilityTheory.polyStepSize_apply]

/-- For `a > 0` and `A ≥ 0`, every term of `mspsaStepGain p` is strictly positive. -/
theorem mspsaStepGain_pos {p : MspsaParams} (ha : 0 < p.a) (hA : 0 ≤ p.A) (k : ℕ) :
    0 < mspsaStepGain p k := by
  rw [mspsaStepGain_eq_polyStepSize]
  exact ProbabilityTheory.polyStepSize_pos ha (by linarith) k

/-- For `a ≥ 0` and `A ≥ 0`, every term of `mspsaStepGain p` is nonnegative. -/
theorem mspsaStepGain_nonneg {p : MspsaParams} (ha : 0 ≤ p.a) (hA : 0 ≤ p.A) (k : ℕ) :
    0 ≤ mspsaStepGain p k := by
  rw [mspsaStepGain_eq_polyStepSize]
  exact ProbabilityTheory.polyStepSize_nonneg ha (by linarith) k

/-- For `c > 0`, every term of `mspsaPerturbGain p` is strictly positive. -/
theorem mspsaPerturbGain_pos {p : MspsaParams} (hc : 0 < p.c) (k : ℕ) :
    0 < mspsaPerturbGain p k := by
  rw [mspsaPerturbGain_eq_polyStepSize]
  exact ProbabilityTheory.polyStepSize_pos hc zero_lt_one k

/-- For `a > 0`, `A ≥ 0`, and `α > 0`, `mspsaStepGain p` is strictly decreasing. -/
theorem mspsaStepGain_strictAnti {p : MspsaParams} (ha : 0 < p.a) (hA : 0 ≤ p.A)
    (halpha : 0 < p.alpha) :
    StrictAnti (mspsaStepGain p) := by
  intro m n hmn
  rw [mspsaStepGain_def, mspsaStepGain_def]
  have hm_pos : 0 < (m : ℝ) + 1 + p.A := by positivity
  have hlt : (m : ℝ) + 1 + p.A < (n : ℝ) + 1 + p.A := by
    have : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    linarith
  exact div_lt_div_of_pos_left ha (Real.rpow_pos_of_pos hm_pos p.alpha)
    (Real.rpow_lt_rpow hm_pos.le hlt halpha)

/-- For `c > 0` and `γ > 0`, `mspsaPerturbGain p` is strictly decreasing. -/
theorem mspsaPerturbGain_strictAnti {p : MspsaParams} (hc : 0 < p.c) (hgamma : 0 < p.gamma) :
    StrictAnti (mspsaPerturbGain p) := by
  intro m n hmn
  rw [mspsaPerturbGain_def, mspsaPerturbGain_def]
  have hm_pos : 0 < (m : ℝ) + 1 := by positivity
  have hlt : (m : ℝ) + 1 < (n : ℝ) + 1 := by
    have : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    linarith
  exact div_lt_div_of_pos_left hc (Real.rpow_pos_of_pos hm_pos p.gamma)
    (Real.rpow_lt_rpow hm_pos.le hlt hgamma)

/-- For `α > 0`, the step-size gain sequence `mspsaStepGain p` converges to `0`. -/
theorem tendsto_mspsaStepGain_zero {p : MspsaParams} (halpha : 0 < p.alpha) :
    Tendsto (mspsaStepGain p) atTop (𝓝 0) := by
  have hbase : Tendsto (fun k : ℕ ↦ (k : ℝ) + (1 + p.A)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 + p.A) tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + (1 + p.A)) ^ p.alpha) atTop atTop :=
    (tendsto_rpow_atTop halpha).comp hbase
  refine ((tendsto_const_nhds (x := p.a)).div_atTop hpow).congr fun k ↦ ?_
  rw [mspsaStepGain_def, add_assoc]

/-- For `γ > 0`, the perturbation amplitude sequence `mspsaPerturbGain p` converges to `0`. -/
theorem tendsto_mspsaPerturbGain_zero {p : MspsaParams} (hgamma : 0 < p.gamma) :
    Tendsto (mspsaPerturbGain p) atTop (𝓝 0) := by
  have hbase : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p.gamma) atTop atTop :=
    (tendsto_rpow_atTop hgamma).comp hbase
  exact ((tendsto_const_nhds (x := p.c)).div_atTop hpow).congr fun k ↦
    (mspsaPerturbGain_def p k).symm

/-- For `a > 0`, `A ≥ 0`, and `0 < α ≤ 1`, the step-size gain sequence `mspsaStepGain p` is not
summable in `ℝ`, ensuring sufficient cumulative step size for asymptotic exploration. -/
theorem not_summable_mspsaStepGain {p : MspsaParams} (ha : 0 < p.a) (hA : 0 ≤ p.A)
    (halpha_pos : 0 < p.alpha) (halpha_le : p.alpha ≤ 1) :
    ¬ Summable (mspsaStepGain p) := by
  intro hsum
  have hharm : ¬ Summable (ProbabilityTheory.polyStepSize p.a (1 + p.A) 1) := by
    rw [ProbabilityTheory.summable_polyStepSize_iff ha (by linarith)]
    exact lt_irrefl 1
  apply hharm
  refine Summable.of_nonneg_of_le
    (ProbabilityTheory.polyStepSize_nonneg ha.le (by linarith)) (fun k ↦ ?_) hsum
  rw [ProbabilityTheory.polyStepSize_apply, mspsaStepGain_def, Real.rpow_one, ← add_assoc]
  have hge1 : 1 ≤ (k : ℝ) + 1 + p.A := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hpow_pos : 0 < ((k : ℝ) + 1 + p.A) ^ p.alpha :=
    lt_of_lt_of_le zero_lt_one (Real.one_le_rpow hge1 halpha_pos.le)
  have hpow_le : ((k : ℝ) + 1 + p.A) ^ p.alpha ≤ (k : ℝ) + 1 + p.A :=
    (Real.rpow_le_rpow_of_exponent_le hge1 halpha_le).trans_eq (Real.rpow_one _)
  exact div_le_div_of_nonneg_left ha.le hpow_pos hpow_le

/-- For `a > 0`, `A ≥ 0`, and `1/2 < α ≤ 1`, `mspsaStepGain p` satisfies the Robbins–Monro
step-size conditions. -/
theorem isRobbinsMonroStepSize_mspsaStepGain {p : MspsaParams} (ha : 0 < p.a) (hA : 0 ≤ p.A)
    (halpha_gt : 1 / 2 < p.alpha) (halpha_le : p.alpha ≤ 1) :
    ProbabilityTheory.IsRobbinsMonroStepSize (mspsaStepGain p) := by
  rw [mspsaStepGain_eq_polyStepSize,
    ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff ha (by linarith)]
  exact ⟨halpha_gt, halpha_le⟩

/-- For `a > 0`, `c > 0`, `A ≥ 0`, and `1 < 2 * (α - γ)`, the squared ratio
`(a_k / c_k)^2` is summable in `ℝ`, controlling the variance of the simultaneous-perturbation
gradient estimator. -/
theorem summable_mspsaStepGain_div_perturbGain_sq {p : MspsaParams} (ha : 0 < p.a) (hc : 0 < p.c)
    (hA : 0 ≤ p.A) (hexp : 1 < 2 * (p.alpha - p.gamma)) :
    Summable (fun k ↦ (mspsaStepGain p k / mspsaPerturbGain p k) ^ 2) := by
  let M : ℝ := max 1 ((1 + p.A) ^ (-p.alpha))
  let C : ℝ := (p.a / p.c * M) ^ 2
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hC_pos : 0 < C := sq_pos_of_pos (mul_pos (div_pos ha hc) hM_pos)
  have hdom : Summable (ProbabilityTheory.polyStepSize C 1 (2 * (p.alpha - p.gamma))) :=
    (ProbabilityTheory.summable_polyStepSize_iff hC_pos zero_lt_one).mpr hexp
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hdom
  rw [mspsaStepGain_def, mspsaPerturbGain_def, ProbabilityTheory.polyStepSize_apply]
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hk1A : 0 < (k : ℝ) + 1 + p.A := by positivity
  set r : ℝ := ((k : ℝ) + 1 + p.A) / ((k : ℝ) + 1)
  have hr_ge1 : 1 ≤ r := by
    rw [one_le_div hk1]
    linarith
  have hr_le : r ≤ 1 + p.A := by
    rw [div_le_iff₀ hk1]
    have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hr_pow_le : r ^ (-p.alpha) ≤ M := by
    rcases le_total (-p.alpha) 0 with hneg | hpos
    · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hr_ge1 hneg).trans (by simp [M])
    · exact (Real.rpow_le_rpow (by positivity) hr_le hpos).trans (le_max_right _ _)
  have hbase_eq : (k : ℝ) + 1 + p.A = r * ((k : ℝ) + 1) := by
    dsimp [r]
    rw [div_mul_cancel₀ _ hk1.ne']
  have hratio :
      (p.a / ((k : ℝ) + 1 + p.A) ^ p.alpha) / (p.c / ((k : ℝ) + 1) ^ p.gamma) =
        (p.a / p.c) * r ^ (-p.alpha) * ((k : ℝ) + 1) ^ (-(p.alpha - p.gamma)) := by
    rw [div_div_div_eq, ← div_mul_div_comm, hbase_eq, Real.mul_rpow (by positivity) hk1.le,
      Real.rpow_neg (by positivity), show -(p.alpha - p.gamma) = p.gamma - p.alpha by ring,
      Real.rpow_sub hk1]
    ring
  have hnonneg_lhs :
      0 ≤ (p.a / ((k : ℝ) + 1 + p.A) ^ p.alpha) / (p.c / ((k : ℝ) + 1) ^ p.gamma) := by
    positivity
  have hnonneg_rhs :
      0 ≤ (p.a / p.c * M) * ((k : ℝ) + 1) ^ (-(p.alpha - p.gamma)) := by
    positivity
  have hle_unsquared :
      (p.a / ((k : ℝ) + 1 + p.A) ^ p.alpha) / (p.c / ((k : ℝ) + 1) ^ p.gamma) ≤
        (p.a / p.c * M) * ((k : ℝ) + 1) ^ (-(p.alpha - p.gamma)) := by
    rw [hratio]
    gcongr
  have hexp2 : -(p.alpha - p.gamma) * ((2 : ℕ) : ℝ) = -(2 * (p.alpha - p.gamma)) := by
    push_cast
    ring
  calc
    ((p.a / ((k : ℝ) + 1 + p.A) ^ p.alpha) / (p.c / ((k : ℝ) + 1) ^ p.gamma)) ^ 2
      ≤ ((p.a / p.c * M) * ((k : ℝ) + 1) ^ (-(p.alpha - p.gamma))) ^ 2 :=
        pow_le_pow_left₀ hnonneg_lhs hle_unsquared 2
    _ = C * (((k : ℝ) + 1) ^ (-(p.alpha - p.gamma))) ^ 2 := by
        dsimp [C]
        ring
    _ = C / ((k : ℝ) + 1) ^ (2 * (p.alpha - p.gamma)) := by
        rw [← Real.rpow_natCast (((k : ℝ) + 1) ^ (-(p.alpha - p.gamma))) 2,
          ← Real.rpow_mul hk1.le, hexp2, Real.rpow_neg hk1.le, div_eq_mul_inv]

/-! ### Hadamard Simultaneous-Perturbation Gradient Estimator -/

/-- Hadamard simultaneous-perturbation gradient estimator
`ĝ_i = (y⁺ - y⁻) / (2 * c_i * Δ_i)` from two function measurements `y⁺`, `y⁻`, perturbation
scales `cVec`, and perturbation direction `delta`. -/
noncomputable def hadamardGradEst {p : ℕ} (yPlus yMinus : ℝ) (cVec delta : Fin p → ℝ) :
    Fin p → ℝ :=
  fun i ↦ (yPlus - yMinus) / (2 * (cVec i * delta i))

/-- Definitional unfolding of `hadamardGradEst`. -/
theorem hadamardGradEst_def {p : ℕ} (yPlus yMinus : ℝ) (cVec delta : Fin p → ℝ) :
    hadamardGradEst yPlus yMinus cVec delta =
      fun i ↦ (yPlus - yMinus) / (2 * (cVec i * delta i)) := rfl

/-- Coordinate evaluation of `hadamardGradEst`. -/
@[simp, grind =]
theorem hadamardGradEst_apply {p : ℕ} (yPlus yMinus : ℝ) (cVec delta : Fin p → ℝ) (i : Fin p) :
    hadamardGradEst yPlus yMinus cVec delta i =
      (yPlus - yMinus) / (2 * (cVec i * delta i)) := rfl

/-- Rademacher `±1` perturbation vector associated with a Boolean sign assignment
`s : Fin p → Bool`. -/
def rademacherVec {p : ℕ} (s : Fin p → Bool) : Fin p → ℝ :=
  fun i ↦ if s i then 1 else -1

/-- Definitional unfolding of `rademacherVec`. -/
theorem rademacherVec_def {p : ℕ} (s : Fin p → Bool) :
    rademacherVec s = fun i ↦ if s i then 1 else -1 := rfl

/-- Coordinate evaluation of `rademacherVec`. -/
@[simp, grind =]
theorem rademacherVec_apply {p : ℕ} (s : Fin p → Bool) (i : Fin p) :
    rademacherVec s i = if s i then 1 else -1 := rfl

/-- Every coordinate of `rademacherVec s` belongs to `{-1, 1}`. -/
theorem rademacherVec_mem_pair {p : ℕ} (s : Fin p → Bool) (i : Fin p) :
    rademacherVec s i ∈ ({-1, 1} : Set ℝ) := by
  rw [rademacherVec_apply]
  split_ifs <;> simp

/-- Every coordinate of `rademacherVec s` squares to `1`. -/
@[grind =]
theorem rademacherVec_sq {p : ℕ} (s : Fin p → Bool) (i : Fin p) :
    rademacherVec s i ^ 2 = 1 := by
  rw [rademacherVec_apply]
  split_ifs <;> norm_num

/-- Every coordinate of `rademacherVec s` is nonzero. -/
theorem rademacherVec_ne_zero {p : ℕ} (s : Fin p → Bool) (i : Fin p) :
    rademacherVec s i ≠ 0 := by
  rw [rademacherVec_apply]
  split_ifs <;> norm_num

private def flipCoord {p : ℕ} (i : Fin p) (s : Fin p → Bool) : Fin p → Bool :=
  Function.update s i (!s i)

private lemma flipCoord_involutive {p : ℕ} (i : Fin p) :
    Function.Involutive (flipCoord i) := by
  intro s
  ext j
  dsimp [flipCoord]
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

private def flipCoordEquiv {p : ℕ} (i : Fin p) : (Fin p → Bool) ≃ (Fin p → Bool) :=
  (flipCoord_involutive i).toPerm

private lemma rademacherVec_flipCoord_self {p : ℕ} (i : Fin p) (s : Fin p → Bool) :
    rademacherVec (flipCoordEquiv i s) i = -rademacherVec s i := by
  simp only [flipCoordEquiv, Function.Involutive.coe_toPerm, flipCoord, rademacherVec_apply,
    Function.update_self]
  cases s i <;> simp

private lemma rademacherVec_flipCoord_of_ne {p : ℕ} {i j : Fin p} (hij : i ≠ j)
    (s : Fin p → Bool) :
    rademacherVec (flipCoordEquiv i s) j = rademacherVec s j := by
  simp only [flipCoordEquiv, Function.Involutive.coe_toPerm, flipCoord, rademacherVec_apply,
    Function.update_of_ne hij.symm]

private lemma sum_rademacherVec_mul_eq_zero {p : ℕ} {i j : Fin p} (hij : i ≠ j) :
    ∑ s : Fin p → Bool, rademacherVec s i * rademacherVec s j = 0 := by
  have hsum :
      ∑ s : Fin p → Bool, rademacherVec (flipCoordEquiv i s) i *
          rademacherVec (flipCoordEquiv i s) j =
        ∑ s : Fin p → Bool, rademacherVec s i * rademacherVec s j :=
    Equiv.sum_comp (flipCoordEquiv i) fun s ↦ rademacherVec s i * rademacherVec s j
  simp only [rademacherVec_flipCoord_self, rademacherVec_flipCoord_of_ne hij, neg_mul,
    Finset.sum_neg_distrib] at hsum
  linarith

/-- Single-sample decomposition of `hadamardGradEst` on an affine objective
`f(x) = d + ∑ j, w_j x_j` when `delta j ∈ {-1, 1}` and `cVec i ≠ 0`: coordinate `i` equals the
exact partial derivative `w i` plus zero-mean cross-coordinate perturbation terms. -/
theorem hadamardGradEst_affine_rademacher {p : ℕ} (d : ℝ) (w x cVec delta : Fin p → ℝ)
    (hdelta : ∀ j, delta j ∈ ({-1, 1} : Set ℝ)) {i : Fin p} (hci : cVec i ≠ 0) :
    hadamardGradEst
      (d + ∑ j, w j * (x j + cVec j * delta j))
      (d + ∑ j, w j * (x j - cVec j * delta j))
      cVec delta i =
      w i + ∑ j ∈ Finset.univ.erase i, w j * (cVec j * delta j) / (cVec i * delta i) := by
  have hdi : delta i ≠ 0 := by
    rcases hdelta i with h1 | h2
    · rw [h1]
      norm_num
    · rw [h2]
      norm_num
  have hdiff :
      (d + ∑ j, w j * (x j + cVec j * delta j)) -
        (d + ∑ j, w j * (x j - cVec j * delta j)) =
        2 * ∑ j, w j * (cVec j * delta j) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hadamardGradEst_apply, hdiff, mul_div_mul_left _ _ (by norm_num),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), add_div, Finset.sum_div]
  have hself : w i * (cVec i * delta i) / (cVec i * delta i) = w i :=
    mul_div_cancel_right₀ (w i) (mul_ne_zero hci hdi)
  rw [hself]

/-- On a 1-dimensional affine objective `d + w 0 * x 0`, a single Rademacher perturbation
recovers the exact derivative `w 0`. -/
theorem hadamardGradEst_affine_rademacher_fin1 (d : ℝ) (w x cVec delta : Fin 1 → ℝ)
    (hdelta : ∀ j, delta j ∈ ({-1, 1} : Set ℝ)) (hc0 : cVec 0 ≠ 0) :
    hadamardGradEst
      (d + ∑ j, w j * (x j + cVec j * delta j))
      (d + ∑ j, w j * (x j - cVec j * delta j))
      cVec delta 0 = w 0 := by
  rw [hadamardGradEst_affine_rademacher d w x cVec delta hdelta hc0]
  simp

/-- General quadratic objective function
`q(x) = d + ∑ j, b_j x_j + (1 / 2) * ∑ j, ∑ k, x_j H_{j k} x_k` on `Fin p → ℝ`. -/
noncomputable def quadObj {p : ℕ} (d : ℝ) (b : Fin p → ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) : ℝ :=
  d + ∑ j, b j * x j + (1 / 2 : ℝ) * ∑ j, ∑ k, x j * H j k * x k

/-- Definitional unfolding of `quadObj`. -/
theorem quadObj_def {p : ℕ} (d : ℝ) (b : Fin p → ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) :
    quadObj d b H x = d + ∑ j, b j * x j + (1 / 2 : ℝ) * ∑ j, ∑ k, x j * H j k * x k := rfl

private lemma quadObj_symm_perturbation_diff {p : ℕ} (d : ℝ) (b : Fin p → ℝ)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm) (x delta : Fin p → ℝ) (c : ℝ) :
    quadObj d b H (x + c • delta) - quadObj d b H (x - c • delta) =
      2 * c * ∑ j, (b j + ∑ k, H j k * x k) * delta j := by
  have hlin :
      (∑ j, b j * (x j + c * delta j)) - (∑ j, b j * (x j - c * delta j)) =
        2 * c * ∑ j, b j * delta j := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hquad_raw :
      (∑ j, ∑ k, (x j + c * delta j) * H j k * (x k + c * delta k)) -
        (∑ j, ∑ k, (x j - c * delta j) * H j k * (x k - c * delta k)) =
        2 * c * ((∑ j, ∑ k, delta j * H j k * x k) + (∑ j, ∑ k, x j * H j k * delta k)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hswap :
      (∑ j, ∑ k, x j * H j k * delta k) = ∑ j, ∑ k, delta j * H j k * x k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hjk : H k j = H j k := congr_fun (congr_fun hH j) k
    rw [hjk]
    ring
  rw [quadObj_def, quadObj_def]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hsplit :
      (d + ∑ j, b j * (x j + c * delta j) +
          (1 / 2 : ℝ) * ∑ j, ∑ k, (x j + c * delta j) * H j k * (x k + c * delta k)) -
        (d + ∑ j, b j * (x j - c * delta j) +
          (1 / 2 : ℝ) * ∑ j, ∑ k, (x j - c * delta j) * H j k * (x k - c * delta k)) =
        ((∑ j, b j * (x j + c * delta j)) - (∑ j, b j * (x j - c * delta j))) +
          (1 / 2 : ℝ) *
            ((∑ j, ∑ k, (x j + c * delta j) * H j k * (x k + c * delta k)) -
              (∑ j, ∑ k, (x j - c * delta j) * H j k * (x k - c * delta k))) := by
    ring
  rw [hsplit, hlin, hquad_raw, hswap]
  have hcomb :
      (2 * c * ∑ j, b j * delta j) +
        (1 / 2 : ℝ) * (2 * c * ((∑ j, ∑ k, delta j * H j k * x k) +
          (∑ j, ∑ k, delta j * H j k * x k))) =
        2 * c * ((∑ j, b j * delta j) + (∑ j, ∑ k, delta j * H j k * x k)) := by
    ring
  rw [hcomb]
  calc
    2 * c * ((∑ j, b j * delta j) + ∑ j, ∑ k, delta j * H j k * x k)
      = 2 * c * ∑ j, (b j * delta j + ∑ k, delta j * H j k * x k) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ j, 2 * c * (b j * delta j + ∑ k, delta j * H j k * x k) :=
          Finset.mul_sum _ _ _
    _ = ∑ j, 2 * c * ((b j + ∑ k, H j k * x k) * delta j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [add_mul, Finset.sum_mul, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          exact congrArg (2 * c * (b j * delta j) + ·)
            (Finset.sum_congr rfl fun k _ ↦ by ring)
    _ = 2 * c * ∑ j, (b j + ∑ k, H j k * x k) * delta j :=
          (Finset.mul_sum _ _ _).symm

/-- Exact Rademacher expectation of `hadamardGradEst` on any symmetric quadratic objective:
averaging over all `2^p` Rademacher perturbation vectors `s : Fin p → Bool` recovers the exact
gradient `b i + ∑ j, H i j * x j` with zero finite-difference bias. -/
theorem rademacher_avg_hadamardGradEst_quadratic {p : ℕ} (d : ℝ) (b : Fin p → ℝ)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm) (x : Fin p → ℝ) {c : ℝ} (hc : c ≠ 0)
    (i : Fin p) :
    (1 / (2 ^ p : ℝ)) *
        ∑ s : Fin p → Bool,
          hadamardGradEst
            (quadObj d b H (x + c • rademacherVec s))
            (quadObj d b H (x - c • rademacherVec s))
            (fun _ ↦ c) (rademacherVec s) i =
      b i + ∑ j, H i j * x j := by
  have hterm :
      ∀ s : Fin p → Bool,
        hadamardGradEst
          (quadObj d b H (x + c • rademacherVec s))
          (quadObj d b H (x - c • rademacherVec s))
          (fun _ ↦ c) (rademacherVec s) i =
          ∑ j, (b j + ∑ k, H j k * x k) * (rademacherVec s j * rademacherVec s i) := by
    intro s
    rw [hadamardGradEst_apply, quadObj_symm_perturbation_diff d b hH x (rademacherVec s) c,
      ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero (by norm_num) hc), Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq : rademacherVec s i * rademacherVec s i = 1 := by
      rw [← sq]
      exact rademacherVec_sq s i
    calc
      (b j + ∑ k, H j k * x k) * rademacherVec s j / rademacherVec s i
        = ((b j + ∑ k, H j k * x k) * (rademacherVec s j * rademacherVec s i)) *
            rademacherVec s i / rademacherVec s i := by
          have :
              (b j + ∑ k, H j k * x k) * rademacherVec s j =
                ((b j + ∑ k, H j k * x k) * (rademacherVec s j * rademacherVec s i)) *
                  rademacherVec s i := by
            calc
              (b j + ∑ k, H j k * x k) * rademacherVec s j
                = ((b j + ∑ k, H j k * x k) * rademacherVec s j) *
                    (rademacherVec s i * rademacherVec s i) := by rw [hsq, mul_one]
              _ = ((b j + ∑ k, H j k * x k) * (rademacherVec s j * rademacherVec s i)) *
                    rademacherVec s i := by ring
          rw [this]
      _ = (b j + ∑ k, H j k * x k) * (rademacherVec s j * rademacherVec s i) :=
          mul_div_cancel_right₀ _ (rademacherVec_ne_zero s i)
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner :
      ∀ j : Fin p,
        (∑ s : Fin p → Bool,
          (b j + ∑ k, H j k * x k) * (rademacherVec s j * rademacherVec s i)) =
          if j = i then (2 ^ p : ℝ) * (b i + ∑ k, H i k * x k) else 0 := by
    intro j
    rw [← Finset.mul_sum]
    split_ifs with hji
    · subst hji
      have hsq : ∀ s : Fin p → Bool, rademacherVec s j * rademacherVec s j = 1 := fun s ↦ by
        rw [← sq]
        exact rademacherVec_sq s j
      simp_rw [hsq]
      simp [mul_comm]
    · rw [sum_rademacherVec_mul_eq_zero hji, mul_zero]
  have hp2 : (2 : ℝ) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_div,
    inv_mul_cancel_left₀ hp2]

/-! ### Euclidean Box Projection, Projected MSPSA Update, and Discrete Rounding -/

/-- Coordinatewise Euclidean projection onto the closed hyperrectangle `[lo, hi]` in
`EuclideanSpace ℝ ι`, specialized from `BoxProjection.extendedEuclideanBoxProj`. -/
def boxProject {ι : Type*} (lo hi : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  BoxProjection.extendedEuclideanBoxProj (fun i ↦ (lo i : EReal)) (fun i ↦ (hi i : EReal)) x

/-- Definitional unfolding of `boxProject`. -/
theorem boxProject_def {ι : Type*} (lo hi : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    boxProject lo hi x =
      BoxProjection.extendedEuclideanBoxProj
        (fun i ↦ (lo i : EReal)) (fun i ↦ (hi i : EReal)) x := rfl

/-- Coordinatewise clamping formula `boxProject lo hi x i = max (min (x i) (hi i)) (lo i)`. -/
@[simp, grind =]
theorem boxProject_apply {ι : Type*} (lo hi : ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    boxProject lo hi x i = max (min (x i) (hi i)) (lo i) := rfl

/-- When `lo i ≤ hi i` for all `i`, `boxProject lo hi x` satisfies `lo i ≤ (boxProject lo hi x) i`
and `(boxProject lo hi x) i ≤ hi i` in every coordinate. -/
theorem boxProject_mem {ι : Type*} {lo hi : ι → ℝ} (hle : ∀ i, lo i ≤ hi i)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    lo i ≤ boxProject lo hi x i ∧ boxProject lo hi x i ≤ hi i := by
  have hbox : BoxProjection.IsExtendedBox
      (fun j ↦ (lo j : EReal)) (fun j ↦ (hi j : EReal)) :=
    fun j ↦ ⟨EReal.coe_le_coe_iff.mpr (hle j), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have hmem := BoxProjection.extendedEuclideanBoxProj_mem hbox x i
  rw [BoxProjection.mem_extendedScalarInterval_iff, EReal.coe_le_coe_iff,
    EReal.coe_le_coe_iff] at hmem
  exact hmem

/-- Identification of `boxProject lo hi` with the Hilbert metric projection
`GameTheory.hilbertProjection` onto the closed coordinate hyperrectangle `[lo, hi]`. -/
theorem boxProject_eq_hilbertProjection {ι : Type*} [Fintype ι] {lo hi : ι → ℝ}
    (hle : ∀ i, lo i ≤ hi i) (x : EuclideanSpace ℝ ι) :
    boxProject lo hi x =
      GameTheory.hilbertProjection
        (BoxProjection.extendedBox (fun i ↦ (lo i : EReal)) (fun i ↦ (hi i : EReal)))
        (BoxProjection.nonempty_extendedBox_iff.mpr fun i ↦
          ⟨EReal.coe_le_coe_iff.mpr (hle i), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩)
        (BoxProjection.isComplete_extendedBox _ _)
        (BoxProjection.convex_extendedBox _ _) x :=
  BoxProjection.extendedEuclideanBoxProj_eq_hilbertProjection
    (fun i ↦ ⟨EReal.coe_le_coe_iff.mpr (hle i), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩) x

/-- Global `1`-Lipschitz continuity of `boxProject lo hi` in `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_one_boxProject {ι : Type*} [Fintype ι] (lo hi : ι → ℝ) :
    LipschitzWith 1 (boxProject lo hi) :=
  BoxProjection.lipschitzWith_one_extendedEuclideanBoxProj
    (fun i ↦ (lo i : EReal)) (fun i ↦ (hi i : EReal))

/-- Unconstrained MSPSA gradient step `θ_{k+1} = θ_k - a_k ĝ_k`. -/
noncomputable def mspsaStep {ι : Type*} (p : MspsaParams) (k : ℕ)
    (theta : EuclideanSpace ℝ ι) (gHat : ι → ℝ) : EuclideanSpace ℝ ι :=
  theta - mspsaStepGain p k • WithLp.toLp 2 gHat

/-- Definitional unfolding of `mspsaStep`. -/
theorem mspsaStep_def {ι : Type*} (p : MspsaParams) (k : ℕ)
    (theta : EuclideanSpace ℝ ι) (gHat : ι → ℝ) :
    mspsaStep p k theta gHat = theta - mspsaStepGain p k • WithLp.toLp 2 gHat := rfl

/-- Coordinate evaluation of `mspsaStep`. -/
@[simp, grind =]
theorem mspsaStep_apply {ι : Type*} (p : MspsaParams) (k : ℕ)
    (theta : EuclideanSpace ℝ ι) (gHat : ι → ℝ) (i : ι) :
    mspsaStep p k theta gHat i = theta i - mspsaStepGain p k * gHat i := rfl

/-- Projected MSPSA update `θ_{k+1} = P_{[lo, hi]}(θ_k - a_k ĝ_k)`. -/
noncomputable def mspsaProjectedStep {ι : Type*} (p : MspsaParams) (k : ℕ) (lo hi : ι → ℝ)
    (theta : EuclideanSpace ℝ ι) (gHat : ι → ℝ) : EuclideanSpace ℝ ι :=
  boxProject lo hi (mspsaStep p k theta gHat)

/-- Definitional unfolding of `mspsaProjectedStep`. -/
theorem mspsaProjectedStep_def {ι : Type*} (p : MspsaParams) (k : ℕ) (lo hi : ι → ℝ)
    (theta : EuclideanSpace ℝ ι) (gHat : ι → ℝ) :
    mspsaProjectedStep p k lo hi theta gHat =
      boxProject lo hi (mspsaStep p k theta gHat) := rfl

/-- Every iterate produced by `mspsaProjectedStep` satisfies the box bounds `[lo, hi]`. -/
theorem mspsaProjectedStep_mem {ι : Type*} (p : MspsaParams) (k : ℕ) {lo hi : ι → ℝ}
    (hle : ∀ i, lo i ≤ hi i) (theta : EuclideanSpace ℝ ι) (gHat : ι → ℝ) (i : ι) :
    lo i ≤ mspsaProjectedStep p k lo hi theta gHat i ∧
      mspsaProjectedStep p k lo hi theta gHat i ≤ hi i :=
  boxProject_mem hle (mspsaStep p k theta gHat) i

/-- Integer-valued rounding of coordinate `i` of `x : EuclideanSpace ℝ ι`. -/
noncomputable def roundDiscreteIndex {ι : Type*} (x : EuclideanSpace ℝ ι) (i : ι) : ℤ :=
  round (x i)

/-- Terminal MSPSA rounding operator: rounds every discrete coordinate (`isDiscrete i`) to the
nearest integer via `round` and leaves continuous coordinates unchanged. -/
noncomputable def roundDiscreteCoords {ι : Type*} (isDiscrete : ι → Prop)
    [DecidablePred isDiscrete] (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ if isDiscrete i then (round (x i) : ℝ) else x i

/-- Definitional unfolding of `roundDiscreteCoords`. -/
theorem roundDiscreteCoords_def {ι : Type*} (isDiscrete : ι → Prop)
    [DecidablePred isDiscrete] (x : EuclideanSpace ℝ ι) :
    roundDiscreteCoords isDiscrete x =
      WithLp.toLp 2 fun i ↦ if isDiscrete i then (round (x i) : ℝ) else x i := rfl

/-- On a discrete coordinate, `roundDiscreteCoords` rounds `x i` to `(round (x i) : ℝ)`. -/
@[simp]
theorem roundDiscreteCoords_apply_of_discrete {ι : Type*} (isDiscrete : ι → Prop)
    [DecidablePred isDiscrete] (x : EuclideanSpace ℝ ι) {i : ι} (hi : isDiscrete i) :
    roundDiscreteCoords isDiscrete x i = (round (x i) : ℝ) := by
  simp [roundDiscreteCoords, hi]

/-- On a continuous coordinate, `roundDiscreteCoords` preserves `x i`. -/
@[simp]
theorem roundDiscreteCoords_apply_of_not_discrete {ι : Type*} (isDiscrete : ι → Prop)
    [DecidablePred isDiscrete] (x : EuclideanSpace ℝ ι) {i : ι} (hi : ¬ isDiscrete i) :
    roundDiscreteCoords isDiscrete x i = x i := by
  simp [roundDiscreteCoords, hi]

/-- Coordinatewise rounding perturbation bound
`|roundDiscreteCoords isDiscrete x i - x i| ≤ 1 / 2`. -/
theorem abs_roundDiscreteCoords_sub_le_half {ι : Type*} (isDiscrete : ι → Prop)
    [DecidablePred isDiscrete] (x : EuclideanSpace ℝ ι) (i : ι) :
    |roundDiscreteCoords isDiscrete x i - x i| ≤ 1 / 2 := by
  by_cases hi : isDiscrete i
  · rw [roundDiscreteCoords_apply_of_discrete isDiscrete x hi, abs_sub_comm]
    exact abs_sub_round (x i)
  · rw [roundDiscreteCoords_apply_of_not_discrete isDiscrete x hi, sub_self, abs_zero]
    norm_num

/-! ### Quadratic Exterior Penalty Loss -/

/-- Quadratic exterior penalty objective
`L(θ) = NPC + r * (max 0 (HLL - h_max))^2` enforcing the stochastic reliability constraint
`HLL ≤ h_max`. -/
def quadraticPenaltyLoss (npc hll hMax r : ℝ) : ℝ :=
  npc + r * (max 0 (hll - hMax)) ^ 2

/-- Definitional unfolding of `quadraticPenaltyLoss`. -/
theorem quadraticPenaltyLoss_def (npc hll hMax r : ℝ) :
    quadraticPenaltyLoss npc hll hMax r = npc + r * (max 0 (hll - hMax)) ^ 2 := rfl

/-- For `r ≥ 0`, the penalized objective `quadraticPenaltyLoss npc hll hMax r` is bounded below by
the unpenalized net present cost `npc`. -/
theorem quadraticPenaltyLoss_ge_npc (npc hll hMax : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    npc ≤ quadraticPenaltyLoss npc hll hMax r := by
  rw [quadraticPenaltyLoss_def]
  have hpen : 0 ≤ r * (max 0 (hll - hMax)) ^ 2 := mul_nonneg hr (sq_nonneg _)
  linarith

/-- For `r > 0`, the penalized objective equals `npc` if and only if the reliability constraint
`hll ≤ hMax` is satisfied. -/
theorem quadraticPenaltyLoss_eq_npc_iff (npc hll hMax : ℝ) {r : ℝ} (hr : 0 < r) :
    quadraticPenaltyLoss npc hll hMax r = npc ↔ hll ≤ hMax := by
  rw [quadraticPenaltyLoss_def, add_eq_left, mul_eq_zero, sq_eq_zero_iff, max_eq_left_iff,
    sub_nonpos]
  simp [hr.ne']

/-- Monotonicity of `quadraticPenaltyLoss` with respect to the penalty parameter `r`. -/
theorem quadraticPenaltyLoss_mono_penalty (npc hll hMax : ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    quadraticPenaltyLoss npc hll hMax r₁ ≤ quadraticPenaltyLoss npc hll hMax r₂ := by
  rw [quadraticPenaltyLoss_def, quadraticPenaltyLoss_def]
  have hsq : 0 ≤ (max 0 (hll - hMax)) ^ 2 := sq_nonneg _
  nlinarith

/-- For `r ≥ 0`, the quadratic exterior penalty term `hll ↦ r * (max 0 (hll - hMax))^2` is
convex on `ℝ`. -/
theorem convexOn_quadraticPenaltyTerm (hMax : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ConvexOn ℝ Set.univ (fun hll : ℝ ↦ r * (max 0 (hll - hMax)) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ max 0 (t - hMax)
  have hφ_nonneg : ∀ t, 0 ≤ φ t := fun t ↦ le_max_left 0 _
  have hφ_conv : φ (a * x + b * y) ≤ a * φ x + b * φ y := by
    have hlin : a * x + b * y - hMax = a * (x - hMax) + b * (y - hMax) := by
      calc
        a * x + b * y - hMax = a * x + b * y - (a + b) * hMax := by rw [hab, one_mul]
        _ = a * (x - hMax) + b * (y - hMax) := by ring
    dsimp [φ]
    rw [hlin, max_le_iff]
    refine ⟨add_nonneg (mul_nonneg ha (le_max_left 0 _)) (mul_nonneg hb (le_max_left 0 _)), ?_⟩
    gcongr
    · exact le_max_right 0 _
    · exact le_max_right 0 _
  have hsq_le : (φ (a * x + b * y)) ^ 2 ≤ (a * φ x + b * φ y) ^ 2 :=
    pow_le_pow_left₀ (hφ_nonneg _) hφ_conv 2
  have hsq_conv : (a * φ x + b * φ y) ^ 2 ≤ a * (φ x) ^ 2 + b * (φ y) ^ 2 := by
    have hident :
        a * (φ x) ^ 2 + b * (φ y) ^ 2 - (a * φ x + b * φ y) ^ 2 =
          (a + b) * (a * (φ x) ^ 2 + b * (φ y) ^ 2) - (a * φ x + b * φ y) ^ 2 := by
      rw [hab, one_mul]
    have hdiff_nonneg : 0 ≤ a * (φ x) ^ 2 + b * (φ y) ^ 2 - (a * φ x + b * φ y) ^ 2 := by
      rw [hident]
      have hfactor :
          (a + b) * (a * (φ x) ^ 2 + b * (φ y) ^ 2) - (a * φ x + b * φ y) ^ 2 =
            a * b * (φ x - φ y) ^ 2 := by
        ring
      rw [hfactor]
      exact mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  have hcomb : (φ (a * x + b * y)) ^ 2 ≤ a * (φ x) ^ 2 + b * (φ y) ^ 2 :=
    hsq_le.trans hsq_conv
  calc
    r * (φ (a * x + b * y)) ^ 2 ≤ r * (a * (φ x) ^ 2 + b * (φ y) ^ 2) :=
      mul_le_mul_of_nonneg_left hcomb hr
    _ = a * (r * (φ x) ^ 2) + b * (r * (φ y) ^ 2) := by ring

/-! ### Popova Island Case Study Parameters -/

/-- Average solar irradiance standard deviation `σ_PV = 72.4` used for stochastic TMY solar
profile generation in the Popova Island case study. -/
def popovaPvIrradianceStd : ℝ := 72.4

/-- Weibull distribution shape parameter `k_WT = 2.0` fitted to wind speed data in the Popova
Island case study. -/
def popovaWindWeibullShape : ℝ := 2.0

/-- Weibull distribution scale parameter `λ_WT = 6.8` fitted to wind speed data in the Popova
Island case study. -/
def popovaWindWeibullScale : ℝ := 6.8

/-- MSPSA gain parameters `a = 0.25`, `c = 0.7`, `A = 500`, `α = 0.602`, `γ = 0.101` used in the
Popova Island microgrid optimization study. -/
def popovaMspsaParams : MspsaParams where
  a := 0.25
  c := 0.7
  A := 500
  alpha := 0.602
  gamma := 0.101

/-- Initial decision vector `θ̂_0 = [5000, 5000, 5000, 5000, 0.0, 0.0]^T` in
`EuclideanSpace ℝ (Fin 6)` for the Popova Island case study (four component capacities initialized
near midpoint `5000` and two policy incentive thresholds initialized at `0`). -/
def popovaInitPoint : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![5000, 5000, 5000, 5000, 0, 0]

/-- The Popova Island step-size gain sequence `mspsaStepGain popovaMspsaParams` is not
summable in `ℝ`. -/
theorem not_summable_mspsaStepGain_popova :
    ¬ Summable (mspsaStepGain popovaMspsaParams) :=
  not_summable_mspsaStepGain
    (by simp only [popovaMspsaParams]; norm_num)
    (by simp only [popovaMspsaParams]; norm_num)
    (by simp only [popovaMspsaParams]; norm_num)
    (by simp only [popovaMspsaParams]; norm_num)

/-- The Popova Island step-size gain sequence satisfies the Robbins–Monro conditions. -/
theorem isRobbinsMonroStepSize_mspsaStepGain_popova :
    ProbabilityTheory.IsRobbinsMonroStepSize (mspsaStepGain popovaMspsaParams) :=
  isRobbinsMonroStepSize_mspsaStepGain
    (by simp only [popovaMspsaParams]; norm_num)
    (by simp only [popovaMspsaParams]; norm_num)
    (by simp only [popovaMspsaParams]; norm_num)
    (by simp only [popovaMspsaParams]; norm_num)

/-- The Popova Island squared gain ratio
`(mspsaStepGain popovaMspsaParams k / mspsaPerturbGain popovaMspsaParams k)^2` is summable in
`ℝ`. -/
theorem summable_mspsaStepGain_div_perturbGain_sq_popova :
    Summable (fun k ↦
      (mspsaStepGain popovaMspsaParams k / mspsaPerturbGain popovaMspsaParams k) ^ 2) :=
  summable_mspsaStepGain_div_perturbGain_sq
    (by simp only [popovaMspsaParams]; norm_num)
    (by simp only [popovaMspsaParams]; norm_num)
    (by simp only [popovaMspsaParams]; norm_num)
    (by simp only [popovaMspsaParams]; norm_num)

end Papers.arxiv_2502_11359
