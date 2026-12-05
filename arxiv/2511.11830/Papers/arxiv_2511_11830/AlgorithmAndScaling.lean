module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barış Ata, Wouter van Eekelen, Yuan Zhong,
   "A Computational Method for Solving the Stochastic Joint Replenishment Problem in High
   Dimensions", arXiv:2511.11830 (v2), https://arxiv.org/abs/2511.11830. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11830.MethodDefs
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Basic.Real.Pointwise
import TauCeti.Analysis.Calculus.Gradient

/-!
# Computational Algorithm, Policy Extraction, and Cost Scaling (`arXiv:2511.11830v2`)

Formalization of the computational method and implementation properties from
`minor1.tex` (`arXiv:2511.11830v2`, labels `sec:algorithm`, `app:B`,
and `app:D`):

* Lognormal reference-policy moment matching (`existsUnique_logNormalParams_of_mean_cv`,
  `logNormalPDFReal_pos_of_mean_cv`);
* Euler–Maruyama jump-diffusion discretization (`algo:euler`) and penalized Lagrangian loss
  (`eq:lossfunction`, `eq:squaredrectloss`) nonnegativity and zero-penalty characterization
  (`sjrpEulerOrderIncrement_mem_nonnegOrderSet`, `sjrpEulerTrajectory_eq_sum`,
  `sjrpEmpiricalLoss_ge_neg_mean`, `sjrpEmpiricalLoss_eq_neg_mean_iff`);
* HJB policy extraction (`eq:qvi_diffusion`, `eq:qvi_obstacle`, `eq:qvi_diffusion_approx`) and
  intervention objective equivalence (`eq:argminimpulse`, `eq:argminimpulse_alt`);
* Order-up-to reduction (`eq:single_order_up_to_level`): boundary analysis on genuine
  `sulemOneDimCosts` showing how deep backlogs (`∑_i (x_i + y^*_i) ≤ 0`) break the unrestricted
  identity (`singleOrderUpTo_nonposPostState_counterexample`), positive-order and full-orthant
  reductions (`sjrpImpulseObjective_isMinOn_posOrder_of_orderUpTo`,
  `sjrpImpulseObjective_isMinOn_nonnegOrderSet_of_orderUpTo`,
  `sjrpImpulseObjective_isMinOn_posOrder_of_singleOrderUpTo_of_nonneg`), and first-order
  stationarity (`eq:stationary_conditionZ`) via `gradient`;
* Positive cost-scaling homogeneity (`app:B`, `impulseDiscountedCost_scaleCosts`,
  `impulseValueFunction_scaleCosts`) and discretization step-size bounds `Δt ≤ 0.005`
  (`app:B_configs`, `tab:hyperparams`, `tab:lowtestbed`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset InnerProductSpace TauCeti.Probability
open scoped BigOperators NNReal RealInnerProductSpace Pointwise

namespace Papers.arxiv_2511_11830

/-! ### Lognormal Moment Matching (`sec:algorithm`) -/

section LognormalMomentMatching

/-- Characterization of lognormal parameters `(m, v)` matching mean `Sᵢ > 0` and variance
`(ν * Sᵢ) ^ 2` (`sec:algorithm`, `minor1.tex` line 860). -/
theorem logNormalParams_eq_iff {Sᵢ ν m : ℝ} {v : ℝ≥0} (hS : 0 < Sᵢ) (hν : 0 < ν) :
    (∫ x, x ∂logNormalMeasure m v = Sᵢ ∧ Var[id; logNormalMeasure m v] = (ν * Sᵢ) ^ 2) ↔
      m = Real.log Sᵢ - (v : ℝ) / 2 ∧ (v : ℝ) = Real.log (1 + ν ^ 2) := by
  rw [integral_id_logNormalMeasure, variance_id_logNormalMeasure]
  have h1ν : 0 < 1 + ν ^ 2 := by positivity
  constructor
  · rintro ⟨hmean, hvar⟩
    have hm : m + (v : ℝ) / 2 = Real.log Sᵢ := by
      rw [← hmean, Real.log_exp]
    have hm_eq : m = Real.log Sᵢ - (v : ℝ) / 2 := by linarith
    have hexp2 : Real.exp (2 * m + (v : ℝ)) = Sᵢ ^ 2 := by
      have harg : 2 * m + (v : ℝ) = ↑(2 : ℕ) * (m + (v : ℝ) / 2) := by
        push_cast
        ring
      rw [harg, Real.exp_nat_mul, hmean]
    rw [hexp2] at hvar
    have hS2_ne : Sᵢ ^ 2 ≠ 0 := pow_ne_zero 2 hS.ne'
    have hexp_v : Real.exp (v : ℝ) = 1 + ν ^ 2 := by
      have hmul : (Real.exp (v : ℝ) - 1) * Sᵢ ^ 2 = ν ^ 2 * Sᵢ ^ 2 := by
        linarith
      have hsub : Real.exp (v : ℝ) - 1 = ν ^ 2 := mul_right_cancel₀ hS2_ne hmul
      linarith
    have hv_eq : (v : ℝ) = Real.log (1 + ν ^ 2) := by
      rw [← hexp_v, Real.log_exp]
    exact ⟨hm_eq, hv_eq⟩
  · rintro ⟨hm_eq, hv_eq⟩
    have hm : m + (v : ℝ) / 2 = Real.log Sᵢ := by linarith
    have hmean : Real.exp (m + (v : ℝ) / 2) = Sᵢ := by
      rw [hm, Real.exp_log hS]
    have hexp2 : Real.exp (2 * m + (v : ℝ)) = Sᵢ ^ 2 := by
      have harg : 2 * m + (v : ℝ) = ↑(2 : ℕ) * (m + (v : ℝ) / 2) := by
        push_cast
        ring
      rw [harg, Real.exp_nat_mul, hmean]
    have hexp_v : Real.exp (v : ℝ) = 1 + ν ^ 2 := by
      rw [hv_eq, Real.exp_log h1ν]
    refine ⟨hmean, ?_⟩
    rw [hexp_v, hexp2]
    ring

/-- Existence and uniqueness of lognormal parameters `(m, v)` matching any positive mean `Sᵢ`
and positive coefficient of variation `ν` (`sec:algorithm`). -/
theorem existsUnique_logNormalParams_of_mean_cv {Sᵢ ν : ℝ} (hS : 0 < Sᵢ) (hν : 0 < ν) :
    ∃! p : ℝ × ℝ≥0,
      ∫ x, x ∂logNormalMeasure p.1 p.2 = Sᵢ ∧
        Var[id; logNormalMeasure p.1 p.2] = (ν * Sᵢ) ^ 2 := by
  have h1ν : 1 ≤ 1 + ν ^ 2 := by nlinarith
  have hv_nn : 0 ≤ Real.log (1 + ν ^ 2) := Real.log_nonneg h1ν
  let v₀ : ℝ≥0 := ⟨Real.log (1 + ν ^ 2), hv_nn⟩
  let m₀ : ℝ := Real.log Sᵢ - (v₀ : ℝ) / 2
  refine ⟨(m₀, v₀), ?_, ?_⟩
  · dsimp only
    rw [logNormalParams_eq_iff hS hν]
    exact ⟨rfl, rfl⟩
  · rintro ⟨m, v⟩ hmv
    dsimp only at hmv
    rw [logNormalParams_eq_iff hS hν] at hmv
    have hv : v = v₀ := by
      ext
      exact hmv.2
    have hm : m = m₀ := by
      dsimp only [m₀]
      rw [hmv.1, hv]
    exact Prod.ext hm hv

/-- Strictly positive lognormal density on `(0, ∞)` for any moment-matched parameters with
`0 < Sᵢ` and `0 < ν` (`sec:algorithm`). -/
theorem logNormalPDFReal_pos_of_mean_cv {Sᵢ ν m : ℝ} {v : ℝ≥0} (hS : 0 < Sᵢ) (hν : 0 < ν)
    (hmean : ∫ x, x ∂logNormalMeasure m v = Sᵢ)
    (hvar : Var[id; logNormalMeasure m v] = (ν * Sᵢ) ^ 2) :
    v ≠ 0 ∧ ∀ x : ℝ, 0 < x → 0 < logNormalPDFReal m v x := by
  have hmv := (logNormalParams_eq_iff hS hν).mp ⟨hmean, hvar⟩
  have hlt : 1 < 1 + ν ^ 2 := by nlinarith
  have hv_pos : (0 : ℝ) < (v : ℝ) := by
    rw [hmv.2]
    exact Real.log_pos hlt
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0, NNReal.coe_zero] at hv_pos
    exact lt_irrefl 0 hv_pos
  exact ⟨hv_ne, fun x hx ↦ logNormalPDFReal_pos m hv_ne hx⟩

end LognormalMomentMatching

/-! ### Euler–Maruyama Discretization (`algo:euler`) & Empirical Loss (`eq:lossfunction`) -/

section EulerAndLoss

/-- Every order increment generated by Subroutine `algo:euler` belongs to `ℝ₊^d` whenever `ζ` has
nonnegative coordinates. -/
theorem sjrpEulerOrderIncrement_mem_nonnegOrderSet {d d' : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (Δt : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (jumpInd : ℕ → Bool) (Z ζ : ℕ → EuclideanSpace ℝ (Fin d))
    (ΔB : ℕ → EuclideanSpace ℝ (Fin d')) (n : ℕ) (hζ : ∀ i : Fin d, 0 ≤ ζ n i) :
    sjrpEulerOrderIncrement μ σ Δt x₀ jumpInd Z ζ ΔB n ∈ nonnegOrderSet d := by
  rw [sjrpEulerOrderIncrement_def, sjrpEulerStep_def, mem_nonnegOrderSet]
  intro i
  by_cases hj : jumpInd n
  · simp only [hj, ↓reduceIte, PiLp.toLp_apply]
    exact le_max_of_le_right (hζ i)
  · simp [hj]

/-- Telescoping closed form for the Euler–Maruyama trajectory (`algo:euler`):
`\tilde{X}(t_N) = x₀ - N Δt μ - σ ∑_{n < N} ΔB_n + ∑_{n < N} ΔU_n`. -/
theorem sjrpEulerTrajectory_eq_sum {d d' : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (Δt : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (jumpInd : ℕ → Bool) (Z ζ : ℕ → EuclideanSpace ℝ (Fin d))
    (ΔB : ℕ → EuclideanSpace ℝ (Fin d')) (N : ℕ) :
    sjrpEulerTrajectory μ σ Δt x₀ jumpInd Z ζ ΔB N =
      x₀ - ((N : ℝ) * Δt) • μ -
        WithLp.toLp 2 (σ.mulVec (∑ n ∈ Finset.range N, ΔB n).ofLp) +
        ∑ n ∈ Finset.range N, sjrpEulerOrderIncrement μ σ Δt x₀ jumpInd Z ζ ΔB n := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [sjrpEulerTrajectory_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      sjrpEulerOrderIncrement_def, sjrpEulerStep_def]
    dsimp only
    rw [ih]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    push_cast
    rw [add_mul]
    ring

/-- The empirical penalized Lagrangian loss (`eq:lossfunction`) is bounded below by the negative
batch average of `H(X_0^{(k)})` whenever `0 ≤ β`. -/
theorem sjrpEmpiricalLoss_ge_neg_mean {d d' K N : ℕ} (C : SJRPCosts d)
    (σ : Matrix (Fin d) (Fin d') ℝ) (Δt β : ℝ) (hβ : 0 ≤ β)
    (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradApprox : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Fin K → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (ΔB : Fin K → Fin N → EuclideanSpace ℝ (Fin d'))
    (ΔU : Fin K → Fin N → EuclideanSpace ℝ (Fin d)) :
    (1 / (K : ℝ)) * ∑ k : Fin K, (-H (X k 0)) ≤
      sjrpEmpiricalLoss C σ Δt β H gradApprox X ΔB ΔU := by
  rw [sjrpEmpiricalLoss_def]
  have hK_nn : 0 ≤ (1 / (K : ℝ)) := by positivity
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hK_nn
  exact le_add_of_nonneg_right (mul_nonneg hβ (squaredRectifier_nonneg _))

/-- Zero-penalty characterization of `sjrpEmpiricalLoss` (`eq:lossfunction`, `eq:squaredrectloss`):
for `0 < K` and `0 < β`, `L_β = -(1/K) ∑_k H(X_0^{(k)})` if and only if every simulated sample
path satisfies the discretized superhedging target inequality with no violation. -/
theorem sjrpEmpiricalLoss_eq_neg_mean_iff {d d' K N : ℕ} (hK : 0 < K)
    (C : SJRPCosts d) (σ : Matrix (Fin d) (Fin d') ℝ) (Δt β : ℝ) (hβ : 0 < β)
    (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradApprox : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Fin K → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (ΔB : Fin K → Fin N → EuclideanSpace ℝ (Fin d'))
    (ΔU : Fin K → Fin N → EuclideanSpace ℝ (Fin d)) :
    sjrpEmpiricalLoss C σ Δt β H gradApprox X ΔB ΔU = (1 / (K : ℝ)) * ∑ k : Fin K, (-H (X k 0)) ↔
      ∀ k : Fin K,
        H (X k 0) ≤
          Real.exp (-C.discount * ((N : ℝ) * Δt)) * H (X k ⟨N, Nat.lt_succ_self N⟩) +
          ∑ n : Fin N, Real.exp (-C.discount * ((n.val : ℝ) * Δt)) *
            ⟪gradApprox (X k n.castSucc), WithLp.toLp 2 (σ.mulVec (ΔB k n).ofLp)⟫_ℝ +
          ∑ n : Fin N, Real.exp (-C.discount * ((n.val : ℝ) * Δt)) *
            sjrpStateCost C (X k n.castSucc) * Δt +
          ∑ n : Fin N, Real.exp (-C.discount * ((n.val : ℝ) * Δt)) *
            sjrpOrderCost C (ΔU k n) := by
  let R : Fin K → ℝ := fun k ↦
    H (X k 0) - Real.exp (-C.discount * ((N : ℝ) * Δt)) * H (X k ⟨N, Nat.lt_succ_self N⟩) -
    ∑ n : Fin N, Real.exp (-C.discount * ((n.val : ℝ) * Δt)) *
      ⟪gradApprox (X k n.castSucc), WithLp.toLp 2 (σ.mulVec (ΔB k n).ofLp)⟫_ℝ -
    ∑ n : Fin N, Real.exp (-C.discount * ((n.val : ℝ) * Δt)) *
      sjrpStateCost C (X k n.castSucc) * Δt -
    ∑ n : Fin N, Real.exp (-C.discount * ((n.val : ℝ) * Δt)) *
      sjrpOrderCost C (ΔU k n)
  have hK_pos : (0 : ℝ) < (1 / (K : ℝ)) := by positivity
  rw [sjrpEmpiricalLoss_def]
  have hsum_eq :
      (1 / (K : ℝ)) * ∑ k : Fin K, (-H (X k 0) + β * squaredRectifier (R k)) =
        (1 / (K : ℝ)) * ∑ k : Fin K, (-H (X k 0)) +
          (1 / (K : ℝ)) * ∑ k : Fin K, (β * squaredRectifier (R k)) := by
    rw [Finset.sum_add_distrib, mul_add]
  have hmain :
      (1 / (K : ℝ)) * ∑ k : Fin K, (-H (X k 0) + β * squaredRectifier (R k)) =
        (1 / (K : ℝ)) * ∑ k : Fin K, (-H (X k 0)) ↔
        ∀ k : Fin K, R k ≤ 0 := by
    rw [hsum_eq]
    constructor
    · intro h k
      have hpen_zero : (1 / (K : ℝ)) * ∑ j : Fin K, (β * squaredRectifier (R j)) = 0 := by
        linarith
      have hsum_zero : ∑ j : Fin K, (β * squaredRectifier (R j)) = 0 :=
        (mul_eq_zero.mp hpen_zero).resolve_left hK_pos.ne'
      have hterm_zero : β * squaredRectifier (R k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg hβ.le (squaredRectifier_nonneg _)).mp hsum_zero k (Finset.mem_univ k)
      have hsq_zero : squaredRectifier (R k) = 0 := (mul_eq_zero.mp hterm_zero).resolve_left hβ.ne'
      rw [squaredRectifier_def] at hsq_zero
      have hmax_zero : max (R k) 0 = 0 := sq_eq_zero_iff.mp hsq_zero
      exact le_of_le_of_eq (le_max_left (R k) 0) hmax_zero
    · intro h
      have hpen : ∑ k : Fin K, (β * squaredRectifier (R k)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [squaredRectifier_of_nonpos (h k), mul_zero]
      rw [hpen, mul_zero, add_zero]
  refine hmain.trans ?_
  refine forall_congr' fun k ↦ ?_
  dsimp only [R]
  constructor <;> intro h <;> linarith

end EulerAndLoss

/-! ### HJB Policy Extraction, Order-Up-To (`eq:single_order_up_to_level`), and Stationarity -/

section PolicyExtraction

/-- From the HJB equation `eq:qvi`, at least one of `eq:qvi_diffusion` (no action) or
`eq:qvi_obstacle` (intervention) must hold at every state `x`. -/
theorem sjrpNoActionOrObstacle_of_hjb {d d' : ℕ} (C : SJRPCosts d)
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hhjb : sjrpHJBEquation C μ σ V x) :
    sjrpNoActionCondition C μ σ V x ∨ sjrpObstacleCondition C V x := by
  rw [sjrpHJBEquation_iff, max_eq_iff] at hhjb
  rcases hhjb with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact Or.inl ((sjrpNoActionCondition_iff C μ σ V x).mpr h1)
  · exact Or.inr ((sjrpObstacleCondition_iff C V x).mpr h2)

/-- Under the approximate intervention trigger `eq:qvi_diffusion_approx` (`(ℒ + r) V - f ≤ -ε`
with `0 < ε`), the no-action condition fails; if the HJB equation holds at `x`, then the
intervention obstacle condition `eq:qvi_obstacle` holds. -/
theorem sjrpObstacleCondition_of_approxIntervene {d d' : ℕ} (C : SJRPCosts d)
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d))
    (hhjb : sjrpHJBEquation C μ σ V x) (hint : sjrpApproxIntervene C μ σ V ε x) :
    ¬ sjrpNoActionCondition C μ σ V x ∧ sjrpObstacleCondition C V x := by
  rw [sjrpApproxIntervene_iff] at hint
  have hnot : ¬ sjrpNoActionCondition C μ σ V x := by
    rw [sjrpNoActionCondition_iff]
    linarith
  rcases sjrpNoActionOrObstacle_of_hjb C μ σ V x hhjb with hno | hobs
  · exact absurd hno hnot
  · exact ⟨hnot, hobs⟩

/-- Equivalence of minimizing `eq:argminimpulse` (`H(x + y) + c(y)`) and `eq:argminimpulse_alt`
(`H(x + y) + c(y) + ∑_i c_i x_i`) over any constraint set `S`. -/
theorem sjrpImpulseObjectiveAlt_isMinOn_iff {d : ℕ} (C : SJRPCosts d)
    (H : EuclideanSpace ℝ (Fin d) → ℝ) (x yStar : EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsMinOn (sjrpImpulseObjective C H x) S yStar ↔
      IsMinOn (sjrpImpulseObjectiveAlt C H x) S yStar := by
  constructor <;> intro h y hy
  · have hle : sjrpImpulseObjective C H x yStar ≤ sjrpImpulseObjective C H x y := h hy
    change sjrpImpulseObjectiveAlt C H x yStar ≤ sjrpImpulseObjectiveAlt C H x y
    rw [sjrpImpulseObjective_def, sjrpImpulseObjective_def] at hle
    rw [sjrpImpulseObjectiveAlt_def, sjrpImpulseObjectiveAlt_def]
    linarith
  · have hle : sjrpImpulseObjectiveAlt C H x yStar ≤ sjrpImpulseObjectiveAlt C H x y := h hy
    change sjrpImpulseObjective C H x yStar ≤ sjrpImpulseObjective C H x y
    rw [sjrpImpulseObjectiveAlt_def, sjrpImpulseObjectiveAlt_def] at hle
    rw [sjrpImpulseObjective_def, sjrpImpulseObjective_def]
    linarith

/-- Boundary counterexample (`eq:single_order_up_to_level`, `minor1.tex` lines 1154–1176) on
`sulemOneDimCosts` with `H(z) = 10 z_0^2` and deep backlog `x = ![-2]`:
even when `yStar = ![39 / 20] ≠ 0` globally minimizes `eq:argminimpulse` over `nonnegOrderSet 1`,
`zStar = 0` globally minimizes `eq:single_order_up_to_level` over `ℝ^1` with
`zStar ∈ nonnegOrderSet 1` and `x ≤ zStar` componentwise, the post-order inventory
`x + yStar = ![-1 / 20]` has nonpositive sum, so `c(yStar) + c₁ x₁ = 29 / 20 ≠ 0 = c(x + yStar)`,
`sjrpImpulseObjectiveAlt` evaluates to `59 / 40` while `sjrpSingleOrderUpToObj` at `x + yStar`
evaluates to `1 / 40`, and `yStar ≠ zStar - x`. -/
theorem singleOrderUpTo_nonposPostState_counterexample :
    let H : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ 10 * (z 0) ^ 2
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2]
    let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![39 / 20]
    let zStar : EuclideanSpace ℝ (Fin 1) := 0
    yStar ∈ nonnegOrderSet 1 ∧ yStar ≠ 0 ∧
      IsMinOn (sjrpImpulseObjective sulemOneDimCosts H x) (nonnegOrderSet 1) yStar ∧
      zStar ∈ nonnegOrderSet 1 ∧ (∀ i : Fin 1, x i ≤ zStar i) ∧
      IsMinOn (sjrpSingleOrderUpToObj sulemOneDimCosts H) Set.univ zStar ∧
      sjrpOrderCost sulemOneDimCosts yStar + ∑ i : Fin 1, sulemOneDimCosts.varCost i * x i =
        29 / 20 ∧
      sjrpOrderCost sulemOneDimCosts (x + yStar) = 0 ∧
      sjrpImpulseObjectiveAlt sulemOneDimCosts H x yStar = 59 / 40 ∧
      sjrpSingleOrderUpToObj sulemOneDimCosts H (x + yStar) = 1 / 40 ∧
      sjrpSingleOrderUpToObj sulemOneDimCosts H zStar = 0 ∧
      yStar ≠ zStar - x := by
  dsimp only
  let H : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ 10 * (z 0) ^ 2
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2]
  let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![39 / 20]
  let zStar : EuclideanSpace ℝ (Fin 1) := 0
  have hy_mem : yStar ∈ nonnegOrderSet 1 := by
    rw [mem_nonnegOrderSet]
    intro i
    fin_cases i
    simp only [yStar]
    norm_num
  have hy_ne : yStar ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp only [yStar, PiLp.zero_apply, Fin.isValue, Matrix.cons_val_zero] at h00
    norm_num at h00
  have hy_pos : (0 : ℝ) < ∑ i : Fin 1, yStar i := by
    rw [Fin.sum_univ_one]
    simp only [yStar, Fin.isValue, Matrix.cons_val_zero]
    norm_num
  have hxy_le : ∑ i : Fin 1, (x + yStar) i ≤ 0 := by
    rw [Fin.sum_univ_one]
    simp only [x, yStar, PiLp.add_apply, Fin.isValue, Matrix.cons_val_zero]
    norm_num
  have hc_yStar : sjrpOrderCost sulemOneDimCosts yStar = 69 / 20 := by
    rw [sjrpOrderCost_of_sum_pos sulemOneDimCosts hy_pos, Fin.sum_univ_one, sulemOneDimCosts_def]
    simp only [yStar, Fin.isValue, Matrix.cons_val_zero, one_mul]
    norm_num
  have hvar_x : ∑ i : Fin 1, sulemOneDimCosts.varCost i * x i = -2 := by
    rw [Fin.sum_univ_one, sulemOneDimCosts_def]
    simp only [x, Fin.isValue, Matrix.cons_val_zero, one_mul]
  have hH_xy : H (x + yStar) = 1 / 40 := by
    simp only [H, x, yStar, PiLp.add_apply, Fin.isValue, Matrix.cons_val_zero]
    norm_num
  have hy_min : IsMinOn (sjrpImpulseObjective sulemOneDimCosts H x) (nonnegOrderSet 1) yStar := by
    intro y hy
    rw [mem_nonnegOrderSet] at hy
    change sjrpImpulseObjective sulemOneDimCosts H x yStar ≤
      sjrpImpulseObjective sulemOneDimCosts H x y
    rw [sjrpImpulseObjective_def, sjrpImpulseObjective_def, hc_yStar, hH_xy]
    by_cases hy0 : y 0 = 0
    · have hy_zero : y = 0 := by
        ext i
        fin_cases i
        exact hy0
      rw [hy_zero, add_zero, sjrpOrderCost_zero]
      simp only [H, x, Fin.isValue, Matrix.cons_val_zero]
      norm_num
    · have hy_nn : 0 ≤ y 0 := hy 0
      have hy0_pos : 0 < y 0 := lt_of_le_of_ne hy_nn (Ne.symm hy0)
      have hy_sum_pos : (0 : ℝ) < ∑ i : Fin 1, y i := by
        rw [Fin.sum_univ_one]
        exact hy0_pos
      rw [sjrpOrderCost_of_sum_pos sulemOneDimCosts hy_sum_pos, Fin.sum_univ_one,
        sulemOneDimCosts_def]
      simp only [H, x, PiLp.add_apply, Fin.isValue, Matrix.cons_val_zero, one_mul]
      have hsq :
          1 / 40 + 69 / 20 + 10 * (y 0 - 39 / 20) ^ 2 = 10 * (-2 + y 0) ^ 2 + (1.5 + y 0) := by
        ring
      linarith [sq_nonneg (y 0 - 39 / 20)]
  have hz_mem : zStar ∈ nonnegOrderSet 1 := by
    rw [mem_nonnegOrderSet]
    intro i
    simp [zStar]
  have hx_le : ∀ i : Fin 1, x i ≤ zStar i := by
    intro i
    fin_cases i
    simp only [x, zStar, PiLp.zero_apply]
    norm_num
  have hz_obj : sjrpSingleOrderUpToObj sulemOneDimCosts H zStar = 0 := by
    rw [sjrpSingleOrderUpToObj_def, sjrpOrderCost_zero]
    simp [H, zStar]
  have hz_min : IsMinOn (sjrpSingleOrderUpToObj sulemOneDimCosts H) Set.univ zStar := by
    intro z _
    change sjrpSingleOrderUpToObj sulemOneDimCosts H zStar ≤
      sjrpSingleOrderUpToObj sulemOneDimCosts H z
    rw [hz_obj, sjrpSingleOrderUpToObj_def]
    by_cases hz_pos : (0 : ℝ) < ∑ i : Fin 1, z i
    · rw [sjrpOrderCost_of_sum_pos sulemOneDimCosts hz_pos, Fin.sum_univ_one, sulemOneDimCosts_def]
      rw [Fin.sum_univ_one] at hz_pos
      simp only [H, Fin.isValue, one_mul]
      nlinarith [sq_nonneg (z 0)]
    · rw [sjrpOrderCost_of_sum_nonpos sulemOneDimCosts (not_lt.mp hz_pos)]
      simp only [H]
      positivity
  have hc_sum :
      sjrpOrderCost sulemOneDimCosts yStar + ∑ i : Fin 1, sulemOneDimCosts.varCost i * x i =
        29 / 20 := by
    rw [hc_yStar, hvar_x]
    norm_num
  have hc_xy : sjrpOrderCost sulemOneDimCosts (x + yStar) = 0 :=
    sjrpOrderCost_of_sum_nonpos sulemOneDimCosts hxy_le
  have halt : sjrpImpulseObjectiveAlt sulemOneDimCosts H x yStar = 59 / 40 := by
    rw [sjrpImpulseObjectiveAlt_def, add_assoc, hc_sum, hH_xy]
    norm_num
  have hsingle_xy : sjrpSingleOrderUpToObj sulemOneDimCosts H (x + yStar) = 1 / 40 := by
    rw [sjrpSingleOrderUpToObj_def, hc_xy, hH_xy, add_zero]
  have hne_sub : yStar ≠ zStar - x := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp only [yStar, zStar, x, PiLp.sub_apply, PiLp.zero_apply, Fin.isValue,
      Matrix.cons_val_zero] at h0
    norm_num at h0
  exact ⟨hy_mem, hy_ne, hy_min, hz_mem, hx_le, hz_min, hc_sum, hc_xy, halt, hsingle_xy, hz_obj,
    hne_sub⟩

/-- Repaired exact algebraic identity (`eq:single_order_up_to_level`) on strictly positive orders
`0 < ∑ i, y i`: `sjrpImpulseObjectiveAlt C H x y = sjrpOrderUpToFixedAffineObj C H (x + y)`. -/
theorem sjrpImpulseObjectiveAlt_eq_orderUpToFixedAffineObj {d : ℕ} (C : SJRPCosts d)
    (H : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : 0 < ∑ i : Fin d, y i) :
    sjrpImpulseObjectiveAlt C H x y = sjrpOrderUpToFixedAffineObj C H (x + y) := by
  rw [sjrpImpulseObjectiveAlt_def, sjrpOrderUpToFixedAffineObj_def, sjrpOrderCost_of_sum_pos C hy]
  have hsum : ∑ i : Fin d, C.varCost i * (x + y) i =
      ∑ i : Fin d, C.varCost i * y i + ∑ i : Fin d, C.varCost i * x i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.add_apply]
    ring
  rw [hsum]
  ring

/-- Repaired positive-order reduction (`eq:single_order_up_to_level`): if `zStar` minimizes
`sjrpOrderUpToFixedAffineObj C H` over `{z | ∀ i, x i ≤ z i}` (in particular over all `ℝ^d`),
`∀ i, x i ≤ zStar i`, and `∑ i, x i < ∑ i, zStar i`, then `yStar = zStar - x` is a strictly
positive nonnegative order minimizing `sjrpImpulseObjective C H x` over all positive orders
`{y ∈ nonnegOrderSet d | 0 < ∑ i, y i}`. -/
theorem sjrpImpulseObjective_isMinOn_posOrder_of_orderUpTo {d : ℕ} (C : SJRPCosts d)
    (H : EuclideanSpace ℝ (Fin d) → ℝ) {x zStar : EuclideanSpace ℝ (Fin d)}
    (hx_le : ∀ i : Fin d, x i ≤ zStar i) (hsum_lt : ∑ i : Fin d, x i < ∑ i : Fin d, zStar i)
    (hz_min : IsMinOn (sjrpOrderUpToFixedAffineObj C H) {z | ∀ i : Fin d, x i ≤ z i} zStar) :
    (zStar - x) ∈ {y ∈ nonnegOrderSet d | 0 < ∑ i : Fin d, y i} ∧
      IsMinOn (sjrpImpulseObjective C H x)
        {y ∈ nonnegOrderSet d | 0 < ∑ i : Fin d, y i} (zStar - x) := by
  have hyStar_nn : zStar - x ∈ nonnegOrderSet d := by
    rw [mem_nonnegOrderSet]
    intro i
    simp only [PiLp.sub_apply]
    linarith [hx_le i]
  have hyStar_pos : 0 < ∑ i : Fin d, (zStar - x) i := by
    have hsub : ∑ i : Fin d, (zStar - x) i = ∑ i : Fin d, zStar i - ∑ i : Fin d, x i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    linarith
  refine ⟨⟨hyStar_nn, hyStar_pos⟩, ?_⟩
  rw [sjrpImpulseObjectiveAlt_isMinOn_iff]
  rintro y ⟨hy_nn, hy_pos⟩
  have hxy_ge : ∀ i : Fin d, x i ≤ (x + y) i := by
    intro i
    rw [mem_nonnegOrderSet] at hy_nn
    simp only [PiLp.add_apply]
    linarith [hy_nn i]
  have hmin : sjrpOrderUpToFixedAffineObj C H zStar ≤
      sjrpOrderUpToFixedAffineObj C H (x + y) := hz_min hxy_ge
  change sjrpImpulseObjectiveAlt C H x (zStar - x) ≤ sjrpImpulseObjectiveAlt C H x y
  rw [sjrpImpulseObjectiveAlt_eq_orderUpToFixedAffineObj C H x hyStar_pos, add_sub_cancel,
    sjrpImpulseObjectiveAlt_eq_orderUpToFixedAffineObj C H x hy_pos]
  exact hmin

/-- Full-orthant order-up-to reduction: if in addition placing the order to `zStar` improves over
ordering nothing (`H zStar + c₀ + ∑ c_i (zStar_i - x_i) ≤ H x`, equivalently
`sjrpOrderUpToFixedAffineObj C H zStar ≤ H x + ∑ c_i x_i`), then `zStar - x` minimizes
`sjrpImpulseObjective C H x` over the entire nonnegative orthant `nonnegOrderSet d`. -/
theorem sjrpImpulseObjective_isMinOn_nonnegOrderSet_of_orderUpTo {d : ℕ} (C : SJRPCosts d)
    (H : EuclideanSpace ℝ (Fin d) → ℝ) {x zStar : EuclideanSpace ℝ (Fin d)}
    (hx_le : ∀ i : Fin d, x i ≤ zStar i) (hsum_lt : ∑ i : Fin d, x i < ∑ i : Fin d, zStar i)
    (hbetter : sjrpOrderUpToFixedAffineObj C H zStar ≤ H x + ∑ i : Fin d, C.varCost i * x i)
    (hz_min : IsMinOn (sjrpOrderUpToFixedAffineObj C H) {z | ∀ i : Fin d, x i ≤ z i} zStar) :
    (zStar - x) ∈ nonnegOrderSet d ∧
      IsMinOn (sjrpImpulseObjective C H x) (nonnegOrderSet d) (zStar - x) := by
  obtain ⟨⟨hy_nn, hy_pos⟩, hmin_pos⟩ :=
    sjrpImpulseObjective_isMinOn_posOrder_of_orderUpTo C H hx_le hsum_lt hz_min
  refine ⟨hy_nn, fun y hy ↦ ?_⟩
  rw [mem_nonnegOrderSet] at hy
  by_cases hsum_y : 0 < ∑ i : Fin d, y i
  · exact hmin_pos ⟨mem_nonnegOrderSet.mpr hy, hsum_y⟩
  · have hy_nonpos : ∑ i : Fin d, y i ≤ 0 := not_lt.mp hsum_y
    have hsum_zero : ∑ i : Fin d, y i = 0 :=
      le_antisymm hy_nonpos (Finset.sum_nonneg fun i _ ↦ hy i)
    have hy_zero_vec : y = 0 := by
      ext i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hy j).mp hsum_zero i (Finset.mem_univ i)
    change sjrpImpulseObjective C H x (zStar - x) ≤ sjrpImpulseObjective C H x y
    rw [hy_zero_vec, sjrpImpulseObjective_def, sjrpImpulseObjective_def, add_zero,
      sjrpOrderCost_zero, add_zero, add_sub_cancel, sjrpOrderCost_of_sum_pos C hy_pos]
    rw [sjrpOrderUpToFixedAffineObj_def] at hbetter
    have hvar : ∑ i : Fin d, C.varCost i * (zStar - x) i =
        ∑ i : Fin d, C.varCost i * zStar i - ∑ i : Fin d, C.varCost i * x i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply]
      ring
    linarith

/-- Exact equality between `sjrpOrderUpToFixedAffineObj` and `sjrpSingleOrderUpToObj` whenever
`0 < ∑ i, z i` (`eq:single_order_up_to_level`). -/
theorem sjrpOrderUpToFixedAffineObj_eq_singleOrderUpToObj {d : ℕ} (C : SJRPCosts d)
    (H : EuclideanSpace ℝ (Fin d) → ℝ) {z : EuclideanSpace ℝ (Fin d)}
    (hz : 0 < ∑ i : Fin d, z i) :
    sjrpOrderUpToFixedAffineObj C H z = sjrpSingleOrderUpToObj C H z := by
  rw [sjrpOrderUpToFixedAffineObj_def, sjrpSingleOrderUpToObj_def, sjrpOrderCost_of_sum_pos C hz,
    add_assoc]

/-- Positive-order reduction for the literally printed objective `sjrpSingleOrderUpToObj`
(`eq:single_order_up_to_level`, `minor1.tex` lines 1170–1176) when `x ∈ nonnegOrderSet d` (such
as the initial state `x = 0` in §5 simulations): if `∀ i, x i ≤ zStar i`,
`∑ i, x i < ∑ i, zStar i`, and `zStar` minimizes `sjrpSingleOrderUpToObj C H` over
`{z | ∀ i, x i ≤ z i}`, then `zStar - x` is a strictly positive nonnegative order minimizing
`sjrpImpulseObjective C H x` over `{y ∈ nonnegOrderSet d | 0 < ∑ i, y i}`. -/
theorem sjrpImpulseObjective_isMinOn_posOrder_of_singleOrderUpTo_of_nonneg {d : ℕ}
    (C : SJRPCosts d) (H : EuclideanSpace ℝ (Fin d) → ℝ) {x zStar : EuclideanSpace ℝ (Fin d)}
    (hx_nn : x ∈ nonnegOrderSet d) (hx_le : ∀ i : Fin d, x i ≤ zStar i)
    (hsum_lt : ∑ i : Fin d, x i < ∑ i : Fin d, zStar i)
    (hz_min : IsMinOn (sjrpSingleOrderUpToObj C H) {z | ∀ i : Fin d, x i ≤ z i} zStar) :
    (zStar - x) ∈ {y ∈ nonnegOrderSet d | 0 < ∑ i : Fin d, y i} ∧
      IsMinOn (sjrpImpulseObjective C H x)
        {y ∈ nonnegOrderSet d | 0 < ∑ i : Fin d, y i} (zStar - x) := by
  rw [mem_nonnegOrderSet] at hx_nn
  have hyStar_nn : zStar - x ∈ nonnegOrderSet d := by
    rw [mem_nonnegOrderSet]
    intro i
    simp only [PiLp.sub_apply]
    linarith [hx_le i]
  have hyStar_pos : 0 < ∑ i : Fin d, (zStar - x) i := by
    have hsub : ∑ i : Fin d, (zStar - x) i = ∑ i : Fin d, zStar i - ∑ i : Fin d, x i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    linarith
  have hzStar_pos : 0 < ∑ i : Fin d, zStar i :=
    lt_of_le_of_lt (Finset.sum_nonneg fun i _ ↦ hx_nn i) hsum_lt
  refine ⟨⟨hyStar_nn, hyStar_pos⟩, ?_⟩
  rw [sjrpImpulseObjectiveAlt_isMinOn_iff]
  rintro y ⟨hy_nn, hy_pos⟩
  rw [mem_nonnegOrderSet] at hy_nn
  have hxy_ge : ∀ i : Fin d, x i ≤ (x + y) i := by
    intro i
    simp only [PiLp.add_apply]
    linarith [hy_nn i]
  have hxy_pos : 0 < ∑ i : Fin d, (x + y) i := by
    have hadd : ∑ i : Fin d, (x + y) i = ∑ i : Fin d, x i + ∑ i : Fin d, y i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    have hx_sum_nn : 0 ≤ ∑ i : Fin d, x i := Finset.sum_nonneg fun i _ ↦ hx_nn i
    linarith
  have hmin : sjrpSingleOrderUpToObj C H zStar ≤ sjrpSingleOrderUpToObj C H (x + y) :=
    hz_min hxy_ge
  change sjrpImpulseObjectiveAlt C H x (zStar - x) ≤ sjrpImpulseObjectiveAlt C H x y
  rw [sjrpImpulseObjectiveAlt_eq_orderUpToFixedAffineObj C H x hyStar_pos, add_sub_cancel,
    sjrpImpulseObjectiveAlt_eq_orderUpToFixedAffineObj C H x hy_pos,
    sjrpOrderUpToFixedAffineObj_eq_singleOrderUpToObj C H hzStar_pos,
    sjrpOrderUpToFixedAffineObj_eq_singleOrderUpToObj C H hxy_pos]
  exact hmin

/-- First-order stationarity (`eq:stationary_conditionZ`): at an interior local minimum `zStar` of
`sjrpOrderUpToFixedAffineObj C H` where `H` is differentiable, `gradient H zStar = -C.varCost`. -/
theorem sjrpStationarityCondition_of_isLocalMin {d : ℕ} (C : SJRPCosts d)
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {zStar : EuclideanSpace ℝ (Fin d)}
    (hmin : IsLocalMin (sjrpOrderUpToFixedAffineObj C H) zStar)
    (hH : DifferentiableAt ℝ H zStar) :
    sjrpStationarityCondition C (gradient H) zStar := by
  have hrew : sjrpOrderUpToFixedAffineObj C H =
      fun z ↦ (H z + C.fixedCost) + ⟪C.varCost, z⟫_ℝ := by
    ext z
    rw [sjrpOrderUpToFixedAffineObj_def, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hcomm : ∑ i : Fin d, z i * C.varCost i = ∑ i : Fin d, C.varCost i * z i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm, add_assoc]
  have h1 : HasFDerivAt (fun z ↦ H z + C.fixedCost) (fderiv ℝ H zStar) zStar := by
    simpa using hH.hasFDerivAt.add_const C.fixedCost
  have h2 : HasFDerivAt (fun z ↦ ⟪C.varCost, z⟫_ℝ) (innerSL ℝ C.varCost) zStar := by
    simpa [innerSL_apply_apply] using
      (innerSL ℝ C.varCost).hasFDerivAt (x := zStar)
  have hfderiv_sum : HasFDerivAt (sjrpOrderUpToFixedAffineObj C H)
      (fderiv ℝ H zStar + innerSL ℝ C.varCost) zStar := by
    rw [hrew]
    exact h1.add h2
  have hfderiv_zero := hmin.hasFDerivAt_eq_zero hfderiv_sum
  have hzero_vec : gradient H zStar + C.varCost = 0 := by
    rw [← norm_eq_zero]
    have hsq : ‖gradient H zStar + C.varCost‖ ^ 2 = 0 := by
      have hinner : ⟪gradient H zStar + C.varCost, gradient H zStar + C.varCost⟫_ℝ = 0 := by
        have happly := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
          L (gradient H zStar + C.varCost)) hfderiv_zero
        rw [add_apply, zero_apply, innerSL_apply_apply, ← inner_gradient_left] at happly
        rw [inner_add_left]
        exact happly
      rwa [real_inner_self_eq_norm_sq] at hinner
    exact sq_eq_zero_iff.mp hsq
  rw [sjrpStationarityCondition_iff]
  exact eq_neg_of_add_eq_zero_left hzero_vec

/-- Equivalence between zero least-squares residual
(`app:B_material`, `minor1.tex` line 2506) and `sjrpStationarityCondition`. -/
theorem sjrpLeastSquares_stationarity_iff {d : ℕ} (C : SJRPCosts d)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * ‖G z + C.varCost‖ ^ 2 = 0 ↔ sjrpStationarityCondition C G z := by
  rw [sjrpStationarityCondition_iff]
  constructor
  · intro h
    have hsq : ‖G z + C.varCost‖ ^ 2 = 0 := by linarith
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · intro h
    rw [h, neg_add_cancel, norm_zero]
    norm_num

end PolicyExtraction

/-! ### Cost-Scaling Homogeneity (`app:B_material`) & Hyperparameter Steps (`app:B_configs`) -/

section CostScalingAndHyperparams

/-- Scaling of item state cost: `sjrpItemStateCost (κ h) (κ p) u = κ * sjrpItemStateCost h p u`. -/
theorem sjrpItemStateCost_scale (κ h p u : ℝ) :
    sjrpItemStateCost (κ * h) (κ * p) u = κ * sjrpItemStateCost h p u := by
  by_cases hu : 0 ≤ u
  · simp [sjrpItemStateCost_of_nonneg hu, mul_assoc]
  · have hlt : u < 0 := not_le.mp hu
    simp [sjrpItemStateCost_of_neg hlt]
    ring

/-- Scaling of total state cost: `f_{κ}(x) = κ f(x)` (`app:B_material`). -/
theorem sjrpStateCost_scaleCosts {d : ℕ} (κ : ℝ) (C : SJRPCosts d)
    (x : EuclideanSpace ℝ (Fin d)) :
    sjrpStateCost (scaleCosts κ C) x = κ * sjrpStateCost C x := by
  rw [sjrpStateCost_def, sjrpStateCost_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [scaleCosts_holdCost, scaleCosts_penaltyCost, PiLp.smul_apply, smul_eq_mul]
  exact sjrpItemStateCost_scale κ (C.holdCost i) (C.penaltyCost i) (x i)

/-- Scaling of total ordering cost: `c_{κ}(y) = κ c(y)` for every `κ : ℝ` (`app:B_material`). -/
theorem sjrpOrderCost_scaleCosts {d : ℕ} (κ : ℝ) (C : SJRPCosts d)
    (y : EuclideanSpace ℝ (Fin d)) :
    sjrpOrderCost (scaleCosts κ C) y = κ * sjrpOrderCost C y := by
  rw [sjrpOrderCost_def, sjrpOrderCost_def]
  split_ifs with hsum
  · simp only [scaleCosts_fixedCost, scaleCosts_varCost, PiLp.smul_apply, smul_eq_mul]
    have hvar : ∑ i : Fin d, (κ * C.varCost i) * y i = κ * ∑ i : Fin d, C.varCost i * y i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hvar]
    ring
  · simp

/-- Homogeneity of expected total discounted impulse-control cost
(`app:B_material`, `minor1.tex` line 2496): `V_κ(x, u) = κ V(x, u)` for any `κ : ℝ`. -/
theorem impulseDiscountedCost_scaleCosts {d d' : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (κ : ℝ) (C : SJRPCosts d) (μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (B : ℝ → Ω → EuclideanSpace ℝ (Fin d'))
    (x : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Ω → ℝ)
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    impulseDiscountedCost P (scaleCosts κ C) μ σ B x τ y =
      κ * impulseDiscountedCost P C μ σ B x τ y := by
  rw [impulseDiscountedCost_def, impulseDiscountedCost_def]
  have hfun :
      (fun ω ↦ (∫ t in Ioi (0 : ℝ), Real.exp (-(scaleCosts κ C).discount * t) *
          sjrpStateCost (scaleCosts κ C) (impulseControlledState μ σ B x τ y t ω)) +
        ∑' j : ℕ, Real.exp (-(scaleCosts κ C).discount * τ j ω) *
          sjrpOrderCost (scaleCosts κ C) (y j ω)) =
      fun ω ↦ κ * ((∫ t in Ioi (0 : ℝ), Real.exp (-C.discount * t) *
          sjrpStateCost C (impulseControlledState μ σ B x τ y t ω)) +
        ∑' j : ℕ, Real.exp (-C.discount * τ j ω) * sjrpOrderCost C (y j ω)) := by
    ext ω
    have h1 :
        (∫ t in Ioi (0 : ℝ), Real.exp (-(scaleCosts κ C).discount * t) *
          sjrpStateCost (scaleCosts κ C) (impulseControlledState μ σ B x τ y t ω)) =
        κ * ∫ t in Ioi (0 : ℝ), Real.exp (-C.discount * t) *
          sjrpStateCost C (impulseControlledState μ σ B x τ y t ω) := by
      have hint_rw :
          (fun t ↦ Real.exp (-(scaleCosts κ C).discount * t) *
            sjrpStateCost (scaleCosts κ C) (impulseControlledState μ σ B x τ y t ω)) =
          fun t ↦ κ * (Real.exp (-C.discount * t) *
            sjrpStateCost C (impulseControlledState μ σ B x τ y t ω)) := by
        ext t
        rw [scaleCosts_discount, sjrpStateCost_scaleCosts κ]
        ring
      rw [hint_rw, integral_const_mul]
    have h2 :
        (∑' j : ℕ, Real.exp (-(scaleCosts κ C).discount * τ j ω) *
          sjrpOrderCost (scaleCosts κ C) (y j ω)) =
        κ * ∑' j : ℕ, Real.exp (-C.discount * τ j ω) * sjrpOrderCost C (y j ω) := by
      have hts_rw :
          (fun j ↦ Real.exp (-(scaleCosts κ C).discount * τ j ω) *
            sjrpOrderCost (scaleCosts κ C) (y j ω)) =
          fun j ↦ κ * (Real.exp (-C.discount * τ j ω) * sjrpOrderCost C (y j ω)) := by
        ext j
        rw [scaleCosts_discount, sjrpOrderCost_scaleCosts κ]
        ring
      rw [hts_rw, tsum_mul_left]
    rw [h1, h2, mul_add]
  rw [hfun, integral_const_mul]

/-- Homogeneity of the optimal impulse-control value function
(`app:B_material`, `minor1.tex` line 2500): `V_κ(x) = κ V(x)` for any `κ ≥ 0`. -/
theorem impulseValueFunction_scaleCosts {d d' : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (κ : ℝ) (hκ : 0 ≤ κ) (C : SJRPCosts d) (μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (B : ℝ → Ω → EuclideanSpace ℝ (Fin d'))
    (U : Set ((ℕ → Ω → ℝ) × (ℕ → Ω → EuclideanSpace ℝ (Fin d))))
    (x : EuclideanSpace ℝ (Fin d)) :
    impulseValueFunction P (scaleCosts κ C) μ σ B U x =
      κ * impulseValueFunction P C μ σ B U x := by
  rw [impulseValueFunction_def, impulseValueFunction_def]
  have himg :
      ((fun u : (ℕ → Ω → ℝ) × (ℕ → Ω → EuclideanSpace ℝ (Fin d)) ↦
          impulseDiscountedCost P (scaleCosts κ C) μ σ B x u.1 u.2) '' U) =
        κ • ((fun u : (ℕ → Ω → ℝ) × (ℕ → Ω → EuclideanSpace ℝ (Fin d)) ↦
          impulseDiscountedCost P C μ σ B x u.1 u.2) '' U) := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨impulseDiscountedCost P C μ σ B x u.1 u.2, ⟨u, hu, rfl⟩, ?_⟩
      exact (impulseDiscountedCost_scaleCosts P κ C μ σ B x u.1 u.2).symm
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨u, hu, ?_⟩
      exact impulseDiscountedCost_scaleCosts P κ C μ σ B x u.1 u.2
  rw [himg, Real.sInf_smul_of_nonneg hκ]
  rfl

/-- Concrete cost-scaling witness on `sulemOneDimCosts` with `κ = 0.1`
(`(twoDimHyperparameters (10 ^ 7)).costScaling`) and `κ = 0.01`
(`(fiftyDimHyperparameters (10 ^ 5)).costScaling`): ordering a single unit scales from `2.5` to
`0.25` and `0.025`, while holding one unit scales from `0.5` to `0.05`. -/
theorem sulemOneDim_costScaling_witness :
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    sjrpOrderCost (scaleCosts (twoDimHyperparameters (10 ^ 7)).costScaling sulemOneDimCosts) u =
        0.25 ∧
      sjrpStateCost (scaleCosts (twoDimHyperparameters (10 ^ 7)).costScaling sulemOneDimCosts) u =
        0.05 ∧
      sjrpOrderCost (scaleCosts (fiftyDimHyperparameters (10 ^ 5)).costScaling sulemOneDimCosts) u =
        0.025 := by
  dsimp only
  have hu_pos : (0 : ℝ) < ∑ i : Fin 1, (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) i := by
    simp
  have hu0 : (0 : ℝ) ≤ (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0 := by simp
  have hord : sjrpOrderCost sulemOneDimCosts (WithLp.toLp 2 ![1]) = 2.5 := by
    rw [sjrpOrderCost_of_sum_pos sulemOneDimCosts hu_pos, Fin.sum_univ_one, sulemOneDimCosts_def]
    simp only [Fin.isValue, Matrix.cons_val_zero, mul_one]
    norm_num
  have hst : sjrpStateCost sulemOneDimCosts (WithLp.toLp 2 ![1]) = 0.5 := by
    rw [sjrpStateCost_def, Fin.sum_univ_one, sulemOneDimCosts_def]
    simp only [Fin.isValue]
    rw [sjrpItemStateCost_of_nonneg hu0]
    simp
  rw [sjrpOrderCost_scaleCosts, sjrpStateCost_scaleCosts, sjrpOrderCost_scaleCosts, hord, hst]
  simp only [twoDimHyperparameters_costScaling, fiftyDimHyperparameters_costScaling]
  norm_num

/-- Time-step discretization bound `Δt = T / N ≤ 0.005` (`app:B_configs`, `minor1.tex` line 2470)
verified across every test-problem configuration in `tab:lowtestbed` and
`tab:hyperparams-2d`–`tab:hyperparams-50d`:
* 1D Sulem (`T = 0.8`, `N = 200`): `Δt = 0.004 ≤ 0.005`;
* 2D, 12D, and 50D (`T ∈ {0.05, 0.1, 0.2}`, `N = 100`):
  `Δt ∈ {0.0005, 0.001, 0.002} ≤ 0.005`. -/
theorem hyperparameter_stepSize_le :
    (0.8 : ℝ) / (sulemOneDimHyperparameters.timeIntervals : ℝ) ≤ 0.005 ∧
      (∀ β T : ℝ, T ≤ 0.2 → T / ((twoDimHyperparameters β).timeIntervals : ℝ) ≤ 0.005) ∧
      (∀ β T : ℝ, T ≤ 0.2 → T / ((twelveDimHyperparameters β).timeIntervals : ℝ) ≤ 0.005) ∧
      (∀ β T : ℝ, T ≤ 0.2 → T / ((fiftyDimHyperparameters β).timeIntervals : ℝ) ≤ 0.005) ∧
      0 < (twoDimHyperparameters (10 ^ 7)).costScaling ∧
      0 < (twelveDimHyperparameters (10 ^ 6)).costScaling ∧
      0 < (fiftyDimHyperparameters (10 ^ 6)).costScaling := by
  rw [sulemOneDimHyperparameters_def]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ T hT
    rw [twoDimHyperparameters_def]
    change T / (100 : ℝ) ≤ 0.005
    linarith
  · intro _ T hT
    rw [twelveDimHyperparameters_def]
    change T / (100 : ℝ) ≤ 0.005
    linarith
  · intro _ T hT
    rw [fiftyDimHyperparameters_def]
    change T / (100 : ℝ) ≤ 0.005
    linarith
  · rw [twoDimHyperparameters_costScaling]
    norm_num
  · rw [twelveDimHyperparameters_costScaling]
    norm_num
  · rw [fiftyDimHyperparameters_costScaling]
    norm_num

end CostScalingAndHyperparams

end Papers.arxiv_2511_11830

end
