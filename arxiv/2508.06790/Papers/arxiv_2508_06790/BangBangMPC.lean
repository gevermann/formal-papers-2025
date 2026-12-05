module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Wen-long Jin, Ravi
   Seshadri, Thomas Kjær Rasmussen, Otto Anker Nielsen, "Risk Aware Reservoir Control for Safer
   Urban Traffic Networks", arXiv:2508.06790, https://arxiv.org/abs/2508.06790. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06790.BathtubNetwork
public import Papers.arxiv_2508_06790.HawkesSafety
public import Papers.arxiv_2508_06790.SteadyState
public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bang-Bang Event-Triggered MPC, Switching Analysis, and Copenhagen Calibration

Formalizes closed-loop piecewise-deterministic well-posedness, Pontryagin bang-bang optimality,
costate and switching zero-crossing analysis (with counterexamples and repaired bounds),
event-triggered MPC restriction optimality, Proposition 1, and Copenhagen calibration
(`arXiv:2508.06790`, `trb_template.tex`).

## Main declarations & errata

- **States & outflow**: `ReservoirState`, `AugmentedMPCState`, `triangularNonnegSpeed`,
  `lipschitzWith_reservoirExpOutflow_triangularNonneg`.
- **Well-posedness**: `occupancyPairDrift`, `existsUnique_occupancy_between_jumps_of_continuousOn`,
  `isCaratheodoryLipschitzOn_occupancyPairDrift`, `closedLoopOccupancyTraj`,
  `nonneg_occupancy_of_admissibleGate`, `total_occupancy_le_of_bounded_demand`,
  `occupancy_le_of_outflow_dominates`, `interJumpLoad`, `closedLoopPiecewiseWellPosed`.
- **Pontryagin & switching**: `augmentedMPCDrift`, `mpcPontryaginHamiltonian`,
  `switchingFunctionAB`, `switchingFunctionBA`, `bangBangGate`, `bangBangOptimalControl`,
  `isMinOn_mpcPontryaginHamiltonian_bangBang`, `eq_bangBangOptimalControl_of_isMinOn_of_ne_zero`,
  `bangBangOptimalControl_mul_eq_zero`, `exactMPCAdjointRHS`,
  `hasFDerivAt_mpcPontryaginHamiltonian`, `exactMPCAdjoint_moment_invariant`,
  `IsPaperCostateSolOn`, `exists_exactMPCAdjoint_ne_paperCostateODE`, `IsSwitchingODEOn`,
  `atMost_two_zeros_of_isSwitchingODEOn`, `bangBang_switches_le_zeros_add_jumps`,
  `exists_copenhagen_two_switches_zero_accidents`.
- **MPC, Prop. 1 & Copenhagen**: `deterministicMPCCost_split_at`,
  `eventTriggered_optimality_restriction`, `eventTriggeredCallCount`,
  `proposition_one_risk_aware_reservoir_control`, `copenhagenLaneLengthA`,
  `copenhagenLaneLengthB`, `perimeterCapacity_copenhagen_eq`, `HawkesCalibration`,
  `TwoReservoirCalibration`, `IsSubcriticalCalibration`, `copenhagenLowCalibration`,
  `copenhagenHighCalibration`, `safetyWeight_copenhagen_values`,
  `copenhagen_joint_nonvacuity_witness`.
- **Errata**: (1) Lines 570–589: exact adjoint gives `p_{N_r}' = -c_T + g_r'(N_r) p_{N_r} -
  \gamma_r \alpha_r p_{\lambda_r}`, `p_{\lambda_r}' = +\gamma_r p_{\lambda_r} - (c_S + \theta)`;
  (2) Lines 589–598 & 606: `1 + k` needs `\gamma_A = \gamma_B` or `A B ≤ 0` (`2(k + 1)` general);
  (3) Line 629: `(22.5 / 0.25) * 2.5 * 1800 = 405000`. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set Topology
open scoped NNReal
namespace Papers.arxiv_2508_06790
/-! ### 1. Augmented 4D and 6D State Vectors and Lipschitz Reservoir Outflow -/
/-- Four-dimensional continuous state vector `(N_A, N_B, \lambda_A, \lambda_B)`. -/
@[ext] structure ReservoirState : Type where
  /-- Occupancy of urban-core reservoir `A`. -/ NA : ℝ
  /-- Occupancy of motorway reservoir `B`. -/ NB : ℝ
  /-- Accident intensity of reservoir `A`. -/ lamA : ℝ
  /-- Accident intensity of reservoir `B`. -/ lamB : ℝ
/-- Six-dimensional augmented MPC state vector `(N_A, N_B, \lambda_A, \lambda_B, m, s)`. -/
@[ext] structure AugmentedMPCState : Type where
  /-- Occupancy of urban-core reservoir `A`. -/ NA : ℝ
  /-- Occupancy of motorway reservoir `B`. -/ NB : ℝ
  /-- Accident intensity of reservoir `A`. -/ lamA : ℝ
  /-- Accident intensity of reservoir `B`. -/ lamB : ℝ
  /-- Integrated Poisson mean accident count `m`. -/ m : ℝ
  /-- Second factorial-moment accumulator `s`. -/ s : ℝ
/-- Projection of `AugmentedMPCState` onto `ReservoirState`. -/
def AugmentedMPCState.toReservoirState (x : AugmentedMPCState) : ReservoirState :=
  ⟨x.NA, x.NB, x.lamA, x.lamB⟩
/-- Nonnegativity orthant predicate `x \in \mathbb{R}_{\ge 0}^6`. -/
def AugmentedMPCState.IsNonneg (x : AugmentedMPCState) : Prop :=
  0 ≤ x.NA ∧ 0 ≤ x.NB ∧ 0 ≤ x.lamA ∧ 0 ≤ x.lamB ∧ 0 ≤ x.m ∧ 0 ≤ x.s
/-- Definitional unfolding of `AugmentedMPCState.IsNonneg`. -/
theorem AugmentedMPCState.isNonneg_iff (x : AugmentedMPCState) :
    x.IsNonneg ↔ 0 ≤ x.NA ∧ 0 ≤ x.NB ∧ 0 ≤ x.lamA ∧ 0 ≤ x.lamB ∧ 0 ≤ x.m ∧ 0 ≤ x.s := Iff.rfl
/-- Canonical embedding into `EuclideanSpace ℝ (Fin 6)`. -/
def AugmentedMPCState.toEuclid (x : AugmentedMPCState) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 fun i : Fin 6 ↦ match i with
    | 0 => x.NA | 1 => x.NB | 2 => x.lamA | 3 => x.lamB | 4 => x.m | 5 => x.s
/-- Inverse coordinate projection from `EuclideanSpace ℝ (Fin 6)`. -/
def AugmentedMPCState.ofEuclid (v : EuclideanSpace ℝ (Fin 6)) : AugmentedMPCState :=
  ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩
/-- Round-trip `ofEuclid (toEuclid x) = x`. -/
@[simp, grind =] theorem AugmentedMPCState.ofEuclid_toEuclid (x : AugmentedMPCState) :
    AugmentedMPCState.ofEuclid x.toEuclid = x := by ext <;> rfl
/-- Round-trip `toEuclid (ofEuclid v) = v`. -/
@[simp, grind =] theorem AugmentedMPCState.toEuclid_ofEuclid (v : EuclideanSpace ℝ (Fin 6)) :
    (AugmentedMPCState.ofEuclid v).toEuclid = v := by ext i; fin_cases i <;> rfl
/-- Exact Euclidean inner product on `AugmentedMPCState`. -/
theorem AugmentedMPCState.inner_toEuclid (x p : AugmentedMPCState) :
    inner ℝ x.toEuclid p.toEuclid = x.NA * p.NA + x.NB * p.NB +
      x.lamA * p.lamA + x.lamB * p.lamB + x.m * p.m + x.s * p.s := by
  rw [PiLp.inner_apply, Fin.sum_univ_six]
  simp only [AugmentedMPCState.toEuclid, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]; ring
/-- Unit lane supply `L = 1` reduces `reservoirExpOutflow` to `bathtubExpOutflow`. -/
theorem reservoirExpOutflow_one_eq_bathtubExpOutflow (B : ℝ) (V : ℝ → ℝ) (N : ℝ) :
    reservoirExpOutflow B 1 V N = bathtubExpOutflow B V N := by
  simp [reservoirExpOutflow_apply, bathtubExpOutflow_apply]
/-- Scaling of `reservoirExpOutflow` under capacity degradation. -/
theorem reservoirExpOutflow_accidentAdjusted (B L κ a : ℝ) (V0 : ℝ → ℝ) (N : ℝ) :
    reservoirExpOutflow B L (accidentAdjustedSpeed κ a V0) N =
      capacityReductionFactor κ a * reservoirExpOutflow B L V0 N := by
  rw [reservoirExpOutflow_apply, accidentAdjustedSpeed_apply, reservoirExpOutflow_apply]; ring
/-- Outflow at zero occupancy vanishes. -/
theorem reservoirExpOutflow_zero (B L : ℝ) (V : ℝ → ℝ) : reservoirExpOutflow B L V 0 = 0 := by
  simp [reservoirExpOutflow_apply]
/-- Outflow is nonnegative for `B ≥ 0`, `N ≥ 0`, `V(N/L) ≥ 0`. -/
theorem reservoirExpOutflow_nonneg_of_nonneg {B L N : ℝ} {V : ℝ → ℝ} (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hV : 0 ≤ V (N / L)) : 0 ≤ reservoirExpOutflow B L V N :=
  mul_nonneg (mul_nonneg (one_div_nonneg.mpr hB) hN) hV
/-- Outflow is nonpositive for `B ≥ 0`, `N ≤ 0`, `V(N/L) ≥ 0`. -/
theorem reservoirExpOutflow_nonpos_of_nonpos {B L N : ℝ} {V : ℝ → ℝ} (hB : 0 ≤ B) (hN : N ≤ 0)
    (hV : 0 ≤ V (N / L)) : reservoirExpOutflow B L V N ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hB) hN) hV
/-- Physically clamped nonnegative triangular speed `max 0 (triangularSpeed vf w ρc ρj ρ)`. -/
def triangularNonnegSpeed (vf w ρc ρj ρ : ℝ) : ℝ := max 0 (triangularSpeed vf w ρc ρj ρ)
/-- Pointwise evaluation of `triangularNonnegSpeed`. -/
@[simp, grind =] theorem triangularNonnegSpeed_apply (vf w ρc ρj ρ : ℝ) :
    triangularNonnegSpeed vf w ρc ρj ρ = max 0 (triangularSpeed vf w ρc ρj ρ) := rfl
/-- `triangularNonnegSpeed` is globally nonnegative on `ℝ`. -/
theorem triangularNonnegSpeed_nonneg (vf w ρc ρj ρ : ℝ) :
    0 ≤ triangularNonnegSpeed vf w ρc ρj ρ := le_max_left 0 _
/-- On `[0, ρj]`, `triangularNonnegSpeed` equals `triangularSpeed`. -/
theorem triangularNonnegSpeed_eq_triangularSpeed_of_mem {vf w ρc ρj ρ : ℝ}
    (hvf : 0 ≤ vf) (hw : 0 ≤ w) (hρ0 : 0 ≤ ρ) (hρj : ρ ≤ ρj) :
    triangularNonnegSpeed vf w ρc ρj ρ = triangularSpeed vf w ρc ρj ρ :=
  max_eq_right (triangularSpeed_nonneg hvf hw hρ0 hρj)
/-- Closed-form min/max representation of `networkFlow (triangularNonnegSpeed ...)` on `ℝ`. -/
theorem networkFlow_triangularNonnegSpeed_eq {vf w ρc ρj ρ : ℝ} (hρc : 0 ≤ ρc) (hρj : ρc < ρj)
    (hvf : 0 ≤ vf) (hw : 0 ≤ w) (hmatch : vf * ρc = w * (ρj - ρc)) :
    networkFlow (triangularNonnegSpeed vf w ρc ρj) ρ =
      max (min (vf * ρ) (w * (ρj - ρ))) (min (vf * ρ) 0) := by
  rw [networkFlow_apply, triangularNonnegSpeed_apply]; have h0 : 0 ≤ ρj := hρc.trans hρj.le
  rcases le_or_gt ρ 0 with hneg | hpos
  · rw [triangularSpeed_of_le (hneg.trans hρc), max_eq_right hvf]
    have h1 : vf * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hvf hneg
    rw [min_eq_left (h1.trans (mul_nonneg hw (sub_nonneg.mpr (hneg.trans h0)))),
      min_eq_left h1, max_self, mul_comm]
  · rcases le_or_gt ρ ρj with hle | hgt
    · rw [max_eq_right (triangularSpeed_nonneg hvf hw hpos.le hle), ← networkFlow_apply,
        networkFlow_triangularSpeed_eq_min hρc hvf hw hmatch, min_eq_right (mul_nonneg hvf hpos.le),
        max_eq_left (le_min (mul_nonneg hvf hpos.le) (mul_nonneg hw (sub_nonneg.mpr hle)))]
    · rw [triangularSpeed_of_gt (hρj.trans hgt), max_eq_left (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr hgt.le)) hpos.le), mul_zero]
      have hvfp : 0 ≤ vf * ρ := mul_nonneg hvf hpos.le
      have hwneg : w * (ρj - ρ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr hgt.le)
      rw [min_eq_right (hwneg.trans hvfp), min_eq_right hvfp, max_eq_right hwneg]
/-- Continuity of `triangularNonnegSpeed` across `ℝ`. -/
theorem continuous_triangularNonnegSpeed {vf w ρc ρj : ℝ} (hρc : 0 < ρc)
    (hmatch : vf * ρc = w * (ρj - ρc)) : Continuous (triangularNonnegSpeed vf w ρc ρj) := by
  refine continuous_const.max (continuous_iff_continuousAt.mpr fun ρ ↦ ?_)
  rcases lt_trichotomy ρ ρc with hlt | rfl | hgt
  · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ vf) ρ).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun x hx ↦ triangularSpeed_of_le (mem_Iio.mp hx).le)
  · exact (continuousAt_triangularSpeed_iff hρc).mpr hmatch
  · exact (((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        continuousAt_id (hρc.trans hgt).ne') : ContinuousAt (fun x ↦ w * (ρj - x) / x) ρ)
      |>.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hgt) fun x hx ↦
        triangularSpeed_of_gt (mem_Ioi.mp hx))
/-- General global Lipschitz bound for accident-adjusted outflow. -/
theorem lipschitzWith_accidentAdjusted_outflow {g0 : ℝ → ℝ} {K : ℝ≥0} {κ a : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hg0 : LipschitzWith K g0) :
    LipschitzWith K (fun N ↦ capacityReductionFactor κ a * g0 N) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (capacityReductionFactor_pos hκ ha)]
  calc capacityReductionFactor κ a * |g0 x - g0 y| ≤ 1 * |g0 x - g0 y| :=
        mul_le_mul_of_nonneg_right (capacityReductionFactor_le_one hκ ha) (abs_nonneg _)
    _ = dist (g0 x) (g0 y) := by rw [one_mul, Real.dist_eq]
    _ ≤ (K : ℝ) * dist x y := hg0.dist_le_mul x y
/-- Global Lipschitz continuity on `ℝ` of `reservoirExpOutflow` for accident-adjusted
`triangularNonnegSpeed`. -/
theorem lipschitzWith_reservoirExpOutflow_triangularNonneg {B L vf w ρc ρj κ a : ℝ}
    (hB : 0 < B) (hL : 0 < L) (hρc : 0 ≤ ρc) (hρj : ρc < ρj) (hvf : 0 ≤ vf) (hw : 0 ≤ w)
    (hmatch : vf * ρc = w * (ρj - ρc)) (hκ : 0 ≤ κ) (ha : 0 ≤ a) :
    LipschitzWith (max vf w / B).toNNReal (fun N ↦ reservoirExpOutflow B L
      (accidentAdjustedSpeed κ a (triangularNonnegSpeed vf w ρc ρj)) N) := by
  have hrew : (fun N ↦ reservoirExpOutflow B L (accidentAdjustedSpeed κ a
      (triangularNonnegSpeed vf w ρc ρj)) N) = fun N ↦ capacityReductionFactor κ a *
        ((L / B) * networkFlow (triangularNonnegSpeed vf w ρc ρj) (N / L)) := by
    ext N; rw [reservoirExpOutflow_accidentAdjusted, reservoirExpOutflow_apply, networkFlow_apply]
    have hL0 : L ≠ 0 := hL.ne'; field_simp
  rw [hrew]; refine lipschitzWith_accidentAdjusted_outflow hκ ha ?_
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [networkFlow_triangularNonnegSpeed_eq hρc hρj hvf hw hmatch,
    networkFlow_triangularNonnegSpeed_eq hρc hρj hvf hw hmatch]
  have hvf_bd : |vf * (x / L) - vf * (y / L)| ≤ max vf w * |(x - y) / L| := by
    rw [show vf * (x / L) - vf * (y / L) = vf * ((x - y) / L) by ring, abs_mul, abs_of_nonneg hvf]
    exact mul_le_mul_of_nonneg_right (le_max_left vf w) (abs_nonneg _)
  have hw_bd : |w * (ρj - x / L) - w * (ρj - y / L)| ≤ max vf w * |(x - y) / L| := by
    rw [show w * (ρj - x / L) - w * (ρj - y / L) = -w * ((x - y) / L) by ring, abs_mul, abs_neg,
      abs_of_nonneg hw]; exact mul_le_mul_of_nonneg_right (le_max_right vf w) (abs_nonneg _)
  have h1 := (abs_min_sub_min_le_max _ _ _ _).trans (max_le hvf_bd hw_bd)
  have h2 := (abs_min_sub_min_le_max (vf * (x / L)) 0 (vf * (y / L)) 0).trans (max_le hvf_bd
    (by rw [sub_self, abs_zero]; exact mul_nonneg (hvf.trans (le_max_left vf w)) (abs_nonneg _)))
  have hLB : 0 ≤ L / B := div_nonneg hL.le hB.le
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hLB,
    Real.coe_toNNReal _ (div_nonneg (hvf.trans (le_max_left vf w)) hB.le)]
  calc (L / B) * |max (min (vf * (x / L)) (w * (ρj - x / L))) (min (vf * (x / L)) 0) -
        max (min (vf * (y / L)) (w * (ρj - y / L))) (min (vf * (y / L)) 0)|
      ≤ (L / B) * (max vf w * |(x - y) / L|) :=
        mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_max _ _ _ _).trans (max_le h1 h2)) hLB
    _ = (max vf w / B) * |x - y| := by rw [abs_div, abs_of_pos hL]; field_simp

/-! ### 2. Closed-Loop Well-Posedness, Forward Nonnegativity, and Multi-Jump Gluing -/
/-- Coupled two-reservoir occupancy ODE vector field `(N_A', N_B')`. -/
def occupancyPairDrift (DA DB : ℝ → ℝ) (gA gB : ℝ → ℝ → ℝ) (uAB uBA : ℝ → ℝ)
    (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (occupancyDriftA (DA t) (gA t z.1) (uAB t) (uBA t),
   occupancyDriftB (DB t) (gB t z.2) (uAB t) (uBA t))
/-- Pointwise evaluation of `occupancyPairDrift`. -/
@[simp, grind =] theorem occupancyPairDrift_apply (DA DB : ℝ → ℝ) (gA gB : ℝ → ℝ → ℝ)
    (uAB uBA : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : occupancyPairDrift DA DB gA gB uAB uBA t z =
      (DA t - gA t z.1 - uAB t + uBA t, DB t - gB t z.2 + uAB t - uBA t) := rfl
/-- State-Lipschitz bound for `occupancyPairDrift`. -/
theorem lipschitz_occupancyPairDrift (DA DB : ℝ → ℝ) (gA gB : ℝ → ℝ → ℝ) (uAB uBA : ℝ → ℝ)
    {KA KB : ℝ≥0} (t : ℝ) (hgA : LipschitzWith KA (gA t)) (hgB : LipschitzWith KB (gB t))
    (z₁ z₂ : ℝ × ℝ) : ‖occupancyPairDrift DA DB gA gB uAB uBA t z₁ -
      occupancyPairDrift DA DB gA gB uAB uBA t z₂‖ ≤ (max (KA : ℝ) (KB : ℝ)) * ‖z₁ - z₂‖ := by
  have hd1 : |gA t z₂.1 - gA t z₁.1| ≤ (KA : ℝ) * |z₁.1 - z₂.1| := by
    rw [abs_sub_comm]; simpa [Real.dist_eq] using hgA.dist_le_mul z₁.1 z₂.1
  have hd2 : |gB t z₂.2 - gB t z₁.2| ≤ (KB : ℝ) * |z₁.2 - z₂.2| := by
    rw [abs_sub_comm]; simpa [Real.dist_eq] using hgB.dist_le_mul z₁.2 z₂.2
  rw [Prod.norm_def]; simp only [occupancyPairDrift_apply, Prod.fst_sub, Prod.snd_sub,
    Real.norm_eq_abs, show ∀ a b c d e : ℝ, a - b - c + d - (a - e - c + d) = e - b by intros; ring,
    show ∀ a b c d e : ℝ, a - b + c - d - (a - e + c - d) = e - b by intros; ring]
  refine max_le (hd1.trans ?_) (hd2.trans ?_) <;>
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _)
      (KA.2.trans (le_max_left _ _))
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _)
      (KB.2.trans (le_max_right _ _))
/-- **Between-jumps ODE well-posedness for continuous controls** via `ODE.nonautFlow`. -/
theorem existsUnique_occupancy_between_jumps_of_continuousOn {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (z₀ : ℝ × ℝ) {DA DB uAB uBA : ℝ → ℝ} {gA gB : ℝ → ℝ → ℝ} {KA KB : ℝ≥0}
    (hDA : ContinuousOn DA (Icc τ₁ τ₂)) (hDB : ContinuousOn DB (Icc τ₁ τ₂))
    (huAB : ContinuousOn uAB (Icc τ₁ τ₂)) (huBA : ContinuousOn uBA (Icc τ₁ τ₂))
    (hgA_cont : ContinuousOn (Function.uncurry gA) (Icc τ₁ τ₂ ×ˢ univ))
    (hgB_cont : ContinuousOn (Function.uncurry gB) (Icc τ₁ τ₂ ×ˢ univ))
    (hgA_lip : ∀ t ∈ Icc τ₁ τ₂, LipschitzWith KA (gA t))
    (hgB_lip : ∀ t ∈ Icc τ₁ τ₂, LipschitzWith KB (gB t)) :
    let F := occupancyPairDrift DA DB gA gB uAB uBA; let z := ODE.nonautFlow F τ₁ τ₂ τ₁ z₀
    z τ₁ = z₀ ∧ ContinuousOn z (Icc τ₁ τ₂) ∧
      (∀ t ∈ Icc τ₁ τ₂, HasDerivWithinAt z (F t (z t)) (Icc τ₁ τ₂) t) ∧
      (∀ w : ℝ → ℝ × ℝ, ContinuousOn w (Icc τ₁ τ₂) → w τ₁ = z₀ →
        (∀ t ∈ Ioo τ₁ τ₂, HasDerivAt w (F t (w t)) t) → EqOn w z (Icc τ₁ τ₂)) := by
  intro F z
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc τ₁ τ₂ ×ˢ univ) := by
    have pA : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ (p.1, p.2.1)) (Icc τ₁ τ₂ ×ˢ univ) := by fun_prop
    have pB : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ (p.1, p.2.2)) (Icc τ₁ τ₂ ×ˢ univ) := by fun_prop
    have hc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc τ₁ τ₂)) :
        ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ f p.1) (Icc τ₁ τ₂ ×ˢ univ) :=
      hf.comp continuous_fst.continuousOn fun _ h ↦ h.1
    exact (((hc hDA).sub (hgA_cont.comp pA fun _ hp ↦ ⟨hp.1, mem_univ _⟩)).sub (hc huAB)).add
      (hc huBA) |>.prodMk
      ((((hc hDB).sub (hgB_cont.comp pB fun _ hp ↦ ⟨hp.1, mem_univ _⟩)).add (hc huAB)).sub
        (hc huBA))
  have hF_lip : ∀ t ∈ Icc τ₁ τ₂, ∀ z₁ z₂,
      ‖F t z₁ - F t z₂‖ ≤ (max (KA : ℝ) (KB : ℝ)) * ‖z₁ - z₂‖ :=
    fun t ht ↦ lipschitz_occupancyPairDrift DA DB gA gB uAB uBA t (hgA_lip t ht) (hgB_lip t ht)
  have hτ1 : τ₁ ∈ Icc τ₁ τ₂ := left_mem_Icc.mpr hτ
  exact ⟨ODE.nonautFlow_init F hτ1 z₀, ODE.continuousOn_nonautFlow hτ1 hF_cont hF_lip z₀,
    fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow hτ1 hF_cont hF_lip z₀ ht,
    fun w hw_c hw_i hw_d ↦ ODE.eq_nonautFlow_of_hasDerivAt hτ1 hF_cont hF_lip hw_c hw_i hw_d⟩
/-- Measurability of `liveAccidentLoad γ events`. -/
theorem measurable_liveAccidentLoad (γ : ℝ) (events : Finset ℝ) :
    Measurable (liveAccidentLoad γ events) := by
  rw [show liveAccidentLoad γ events = fun t ↦ ∑ s ∈ events,
      if s < t then Real.exp (-γ * (t - s)) else 0 from
    funext fun t ↦ by rw [liveAccidentLoad_def, Finset.sum_filter]]
  exact Finset.measurable_sum events fun s _ ↦
    Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
/-- Carathéodory-Lipschitz criterion for `occupancyPairDrift` on `[a, b]`. -/
theorem isCaratheodoryLipschitzOn_occupancyPairDrift {a b : ℝ} (hab : a ≤ b)
    {DA DB uAB uBA : ℝ → ℝ} {gA gB : ℝ → ℝ → ℝ} {KA KB : ℝ≥0}
    (hDA : IntegrableOn DA (Icc a b)) (hDB : IntegrableOn DB (Icc a b))
    (huAB : IntegrableOn uAB (Icc a b)) (huBA : IntegrableOn uBA (Icc a b))
    (hgA_meas : ∀ x, AEStronglyMeasurable (fun t ↦ gA t x) (volume.restrict (Icc a b)))
    (hgB_meas : ∀ x, AEStronglyMeasurable (fun t ↦ gB t x) (volume.restrict (Icc a b)))
    (hgA_zero : IntegrableOn (fun t ↦ gA t 0) (Icc a b))
    (hgB_zero : IntegrableOn (fun t ↦ gB t 0) (Icc a b))
    (hgA_lip : ∀ t ∈ Icc a b, LipschitzWith KA (gA t))
    (hgB_lip : ∀ t ∈ Icc a b, LipschitzWith KB (gB t)) :
    ODE.IsCaratheodoryLipschitzOn (occupancyPairDrift DA DB gA gB uAB uBA) a b
      (fun _ ↦ max (KA : ℝ) (KB : ℝ)) := by
  refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    .of_forall fun _ ↦ KA.2.trans (le_max_left _ _),
    fun z ↦ (((hDA.aestronglyMeasurable.sub (hgA_meas z.1)).sub huAB.aestronglyMeasurable).add
      huBA.aestronglyMeasurable).prodMk (((hDB.aestronglyMeasurable.sub (hgB_meas z.2)).add
      huAB.aestronglyMeasurable).sub huBA.aestronglyMeasurable),
    (((hDA.sub hgA_zero).sub huAB).add huBA).prodMk (((hDB.sub hgB_zero).add huAB).sub huBA), ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z₁ z₂
  exact lipschitz_occupancyPairDrift DA DB gA gB uAB uBA t (hgA_lip t ht) (hgB_lip t ht) z₁ z₂
/-- Canonical closed-loop occupancy trajectory `(N_A, N_B)` on `[0, T]`. -/
def closedLoopOccupancyTraj {T : ℝ} (hT : 0 ≤ T) {DA DB uAB uBA : ℝ → ℝ}
    {gA gB : ℝ → ℝ → ℝ} {KA KB : ℝ≥0} (hDA : IntegrableOn DA (Icc 0 T))
    (hDB : IntegrableOn DB (Icc 0 T)) (huAB : IntegrableOn uAB (Icc 0 T))
    (huBA : IntegrableOn uBA (Icc 0 T))
    (hgA_meas : ∀ x, AEStronglyMeasurable (fun t ↦ gA t x) (volume.restrict (Icc 0 T)))
    (hgB_meas : ∀ x, AEStronglyMeasurable (fun t ↦ gB t x) (volume.restrict (Icc 0 T)))
    (hgA_zero : IntegrableOn (fun t ↦ gA t 0) (Icc 0 T))
    (hgB_zero : IntegrableOn (fun t ↦ gB t 0) (Icc 0 T))
    (hgA_lip : ∀ t ∈ Icc 0 T, LipschitzWith KA (gA t))
    (hgB_lip : ∀ t ∈ Icc 0 T, LipschitzWith KB (gB t)) (z₀ : ℝ × ℝ) : ℝ → ℝ × ℝ :=
  (isCaratheodoryLipschitzOn_occupancyPairDrift hT hDA hDB huAB huBA
    hgA_meas hgB_meas hgA_zero hgB_zero hgA_lip hgB_lip).forwardSol z₀
private theorem hasDerivAt_of_eq_add_integral_of_continuousAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b t : ℝ} (ht : t ∈ Ioo a b) {x g : ℝ → E} {x₀ : E} (hg_int : IntegrableOn g (Icc a b))
    (hsol : ∀ r ∈ Icc a b, x r = x₀ + ∫ s in a..r, g s) (hg_cont : ContinuousAt g t) :
    HasDerivAt x (g t) t :=
  (((intervalIntegral.integral_hasDerivAt_right ((intervalIntegrable_iff_integrableOn_Icc_of_le
      ht.1.le).mpr (hg_int.mono_set (Icc_subset_Icc_right ht.2.le)))
    ⟨Icc a b, Icc_mem_nhds ht.1 ht.2, hg_int.aestronglyMeasurable⟩ hg_cont).const_add x₀)
    |>.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) (hsol · ·)))
private theorem const_on_Icc_of_deriv_eq_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f 0 t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : f s = f t := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) hf
    (fun x hx ↦ (hd x (by rwa [interior_Icc] at hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ (hd x (by rwa [interior_Icc] at hx)).deriv ▸ le_rfl
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc a b) hf
    (fun x hx ↦ (hd x (by rwa [interior_Icc] at hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ (hd x (by rwa [interior_Icc] at hx)).deriv ▸ le_rfl
  rcases le_total s t with hst | hts
  · exact le_antisymm (hm hs ht hst) (ha hs ht hst)
  · exact le_antisymm (ha ht hs hts) (hm ht hs hts)
private theorem nonneg_of_continuousOn_hasDerivAt_off_finset {f f' : ℝ → ℝ} {a b : ℝ}
    (F : Finset ℝ) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hfa : 0 ≤ f a)
    (hd : ∀ t ∈ Ioo a b, t ∉ F → HasDerivAt f (f' t) t)
    (hsign : ∀ t ∈ Ioo a b, t ∉ F → f t < 0 → 0 ≤ f' t) : ∀ t ∈ Icc a b, 0 ≤ f t := by classical
  induction F using Finset.induction_on generalizing a b with
  | empty =>
    intro t ht; by_contra hneg; push Not at hneg
    have hf_at := hf.mono (Icc_subset_Icc_right ht.2)
    have hS : IsClosed {s ∈ Icc a t | 0 ≤ f s} :=
      hf_at.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar := sSup {s ∈ Icc a t | 0 ≤ f s}
    have hmem : tstar ∈ {s ∈ Icc a t | 0 ≤ f s} :=
      hS.csSup_mem ⟨a, ⟨le_rfl, ht.1⟩, hfa⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
    have hlt : tstar < t := lt_of_le_of_ne hmem.1.2 fun heq ↦ by linarith [heq ▸ hmem.2]
    have hlt_neg : ∀ s ∈ Ioc tstar t, f s < 0 := fun s hs ↦ by
      by_contra hnn; push Not at hnn
      exact (not_le_of_gt hs.1)
        (le_csSup ⟨t, fun _ hr ↦ hr.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, hnn⟩)
    have hle_right : ∀ u ∈ Ioo tstar t, f u ≤ f t := fun u hu ↦
      (monotoneOn_of_deriv_nonneg (convex_Icc u t)
        (hf.mono (Icc_subset_Icc (hmem.1.1.trans hu.1.le) ht.2))
        (fun s hs ↦ (hd s ⟨lt_of_le_of_lt (hmem.1.1.trans hu.1.le)
          (by rwa [interior_Icc] at hs : s ∈ Ioo u t).1,
          lt_of_lt_of_le (by rwa [interior_Icc] at hs : s ∈ Ioo u t).2 ht.2⟩
          (Finset.notMem_empty s)) |>.differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hs0 : s ∈ Ioo u t := by rwa [interior_Icc] at hs
          have hs' : s ∈ Ioo a b :=
            ⟨lt_of_le_of_lt (hmem.1.1.trans hu.1.le) hs0.1, lt_of_lt_of_le hs0.2 ht.2⟩
          rw [(hd s hs' (Finset.notMem_empty s)).deriv]
          exact hsign s hs' (Finset.notMem_empty s) (hlt_neg s ⟨hu.1.trans hs0.1, hs0.2.le⟩)))
      (left_mem_Icc.mpr hu.2.le) (right_mem_Icc.mpr hu.2.le) hu.2.le
    have _ : (𝓝[Ioo tstar t] tstar).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hlt]; infer_instance
    have hcr : ContinuousWithinAt f (Ioo tstar t) tstar :=
      (hf_at tstar hmem.1).mono fun _ hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2.le⟩
    linarith [le_of_tendsto hcr (eventually_nhdsWithin_of_forall hle_right), hmem.2]
  | @insert p F _ ih =>
    intro t ht; by_cases hp : p ∈ Ioo a b
    · have hleft := ih hp.1.le (hf.mono (Icc_subset_Icc_right hp.2.le)) hfa
        (fun s hs hF ↦ hd s ⟨hs.1, hs.2.trans hp.2⟩ (by simp [hs.2.ne, hF]))
        (fun s hs hF ↦ hsign s ⟨hs.1, hs.2.trans hp.2⟩ (by simp [hs.2.ne, hF]))
      rcases le_or_gt t p with htp | hpt
      · exact hleft t ⟨ht.1, htp⟩
      · exact ih hp.2.le (hf.mono (Icc_subset_Icc_left hp.1.le)) (hleft p ⟨hp.1.le, le_rfl⟩)
          (fun s hs hF ↦ hd s ⟨hp.1.trans hs.1, hs.2⟩ (by simp [hs.1.ne', hF]))
          (fun s hs hF ↦ hsign s ⟨hp.1.trans hs.1, hs.2⟩ (by simp [hs.1.ne', hF])) t ⟨hpt.le, ht.2⟩
    · exact ih hab hf hfa (fun s hs hF ↦ hd s hs (by simp [show s ≠ p from (hp <| · ▸ hs), hF]))
        (fun s hs hF ↦ hsign s hs (by simp [show s ≠ p from (hp <| · ▸ hs), hF])) t ht
/-- **Forward nonnegativity under admissible gating**. -/
theorem nonneg_occupancy_of_admissibleGate {a b : ℝ} (hab : a ≤ b) (F : Finset ℝ)
    {ubar : Reservoir → ℝ} {D d u : Reservoir → ℝ → ℝ} {gA gB : ℝ → ℝ → ℝ} {NA NB : ℝ → ℝ}
    (hd_le : ∀ r, ∀ t ∈ Icc a b, d r t ≤ D r t) (hu : ∀ t ∈ Icc a b, IsAdmissibleGate ubar d t u)
    (hgA_nonpos : ∀ t ∈ Icc a b, ∀ x < 0, gA t x ≤ 0)
    (hgB_nonpos : ∀ t ∈ Icc a b, ∀ x < 0, gB t x ≤ 0)
    (hNA_cont : ContinuousOn NA (Icc a b)) (hNB_cont : ContinuousOn NB (Icc a b))
    (hNA_0 : 0 ≤ NA a) (hNB_0 : 0 ≤ NB a) (hNA_deriv : ∀ t ∈ Ioo a b, t ∉ F →
      HasDerivAt NA (occupancyDriftA (D .A t) (gA t (NA t)) (u .A t) (u .B t)) t)
    (hNB_deriv : ∀ t ∈ Ioo a b, t ∉ F →
      HasDerivAt NB (occupancyDriftB (D .B t) (gB t (NB t)) (u .A t) (u .B t)) t) :
    ∀ t ∈ Icc a b, 0 ≤ NA t ∧ 0 ≤ NB t := fun t ht ↦
  ⟨nonneg_of_continuousOn_hasDerivAt_off_finset F hab hNA_cont hNA_0 hNA_deriv (fun s hs _ hneg ↦ by
    have htI := Ioo_subset_Icc_self hs; have hu_t := (isAdmissibleGate_iff ubar d s u).mp (hu s htI)
    have hAB : u .A s ≤ D .A s := hu_t.1.2.trans ((min_le_right _ _).trans (hd_le .A s htI))
    rw [occupancyDriftA_apply]; linarith [hu_t.2.1, hgA_nonpos s htI (NA s) hneg]) t ht,
   nonneg_of_continuousOn_hasDerivAt_off_finset F hab hNB_cont hNB_0 hNB_deriv (fun s hs _ hneg ↦ by
    have htI := Ioo_subset_Icc_self hs; have hu_t := (isAdmissibleGate_iff ubar d s u).mp (hu s htI)
    have hBA : u .B s ≤ D .B s := hu_t.2.2.trans ((min_le_right _ _).trans (hd_le .B s htI))
    rw [occupancyDriftB_apply]; linarith [hu_t.1.1, hgB_nonpos s htI (NB s) hneg]) t ht⟩
/-- Specialization of `nonneg_occupancy_of_admissibleGate` to `effectiveInterDemand`. -/
theorem nonneg_occupancy_of_effectiveInterDemand {a b κδ : ℝ} (hab : a ≤ b) (F : Finset ℝ)
    {ubar : Reservoir → ℝ} {ω : ℝ → Reservoir → Reservoir → ℝ} {v D u : Reservoir → ℝ → ℝ}
    {gA gB : ℝ → ℝ → ℝ} {NA NB : ℝ → ℝ} (hω : ∀ t ∈ Icc a b, IsODShareMatrix (ω t))
    (hD : ∀ r, ∀ t ∈ Icc a b, 0 ≤ D r t) (hu : ∀ t ∈ Icc a b, IsAdmissibleGate ubar
      (fun r s ↦ effectiveInterDemand (ω s) κδ (fun q ↦ v q s) (fun q ↦ D q s) r) t u)
    (hgA_nonpos : ∀ t ∈ Icc a b, ∀ x < 0, gA t x ≤ 0)
    (hgB_nonpos : ∀ t ∈ Icc a b, ∀ x < 0, gB t x ≤ 0)
    (hNA_cont : ContinuousOn NA (Icc a b)) (hNB_cont : ContinuousOn NB (Icc a b))
    (hNA_0 : 0 ≤ NA a) (hNB_0 : 0 ≤ NB a) (hNA_deriv : ∀ t ∈ Ioo a b, t ∉ F →
      HasDerivAt NA (occupancyDriftA (D .A t) (gA t (NA t)) (u .A t) (u .B t)) t)
    (hNB_deriv : ∀ t ∈ Ioo a b, t ∉ F →
      HasDerivAt NB (occupancyDriftB (D .B t) (gB t (NB t)) (u .A t) (u .B t)) t) :
    ∀ t ∈ Icc a b, 0 ≤ NA t ∧ 0 ≤ NB t :=
  nonneg_occupancy_of_admissibleGate hab F
    (fun r t ht ↦ effectiveInterDemand_le_demand (hω t ht) (hD r t ht))
    hu hgA_nonpos hgB_nonpos hNA_cont hNB_cont hNA_0 hNB_0 hNA_deriv hNB_deriv
/-- Linear-in-time uniform upper bound on total network occupancy. -/
theorem total_occupancy_le_of_bounded_demand {a b : ℝ} (F : Finset ℝ) {Dbar : Reservoir → ℝ}
    {D u : Reservoir → ℝ → ℝ} {gA gB : ℝ → ℝ → ℝ} {NA NB : ℝ → ℝ}
    (hD_le : ∀ r, ∀ t ∈ Icc a b, D r t ≤ Dbar r) (hgA_nn : ∀ t ∈ Icc a b, 0 ≤ gA t (NA t))
    (hgB_nn : ∀ t ∈ Icc a b, 0 ≤ gB t (NB t)) (hNA_cont : ContinuousOn NA (Icc a b))
    (hNB_cont : ContinuousOn NB (Icc a b)) (hNA_deriv : ∀ t ∈ Ioo a b, t ∉ F →
      HasDerivAt NA (occupancyDriftA (D .A t) (gA t (NA t)) (u .A t) (u .B t)) t)
    (hNB_deriv : ∀ t ∈ Ioo a b, t ∉ F →
      HasDerivAt NB (occupancyDriftB (D .B t) (gB t (NB t)) (u .A t) (u .B t)) t) :
    ∀ t ∈ Icc a b, NA t + NB t ≤ NA a + NB a + (Dbar .A + Dbar .B) * (t - a) := fun t ht ↦ by
  let Φ : ℝ → ℝ := fun r ↦ NA a + NB a + (Dbar .A + Dbar .B) * (r - a) - (NA r + NB r)
  have hΦ := nonneg_of_continuousOn_hasDerivAt_off_finset (f := Φ) F (ht.1.trans ht.2)
    ((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub
      (hNA_cont.add hNB_cont)) (by simp [Φ]) (fun s hs hsF ↦ by
      have hsum := (hNA_deriv s hs hsF).add (hNB_deriv s hs hsF); rw [occupancyDriftA_add_B] at hsum
      exact (((hasDerivAt_id s).sub_const a |>.const_mul (Dbar .A + Dbar .B)).const_add
        (NA a + NB a)).sub hsum)
    (fun s hs _ _ ↦ by
      have hsI := Ioo_subset_Icc_self hs
      linarith [hD_le .A s hsI, hD_le .B s hsI, hgA_nn s hsI, hgB_nn s hsI])
  linarith [hΦ t ht]
/-- Upper invariant ceiling via outflow barrier dominance. -/
theorem occupancy_le_of_outflow_dominates {a b M : ℝ} (hab : a ≤ b) (F : Finset ℝ)
    {DA uAB uBA : ℝ → ℝ} {gA : ℝ → ℝ → ℝ} {NA : ℝ → ℝ} (hNA_cont : ContinuousOn NA (Icc a b))
    (hNA_0 : NA a ≤ M) (huAB_nn : ∀ t ∈ Icc a b, 0 ≤ uAB t)
    (hdom : ∀ t ∈ Icc a b, ∀ x, M < x → DA t + uBA t ≤ gA t x) (hNA_deriv : ∀ t ∈ Ioo a b, t ∉ F →
      HasDerivAt NA (occupancyDriftA (DA t) (gA t (NA t)) (uAB t) (uBA t)) t) :
    ∀ t ∈ Icc a b, NA t ≤ M := fun t ht ↦ sub_nonneg.mp <|
  nonneg_of_continuousOn_hasDerivAt_off_finset F hab (continuousOn_const.sub hNA_cont)
    (sub_nonneg.mpr hNA_0) (fun s hs hsF ↦ (hNA_deriv s hs hsF).const_sub M) (fun s hs _ hlt ↦ by
      change M - NA s < 0 at hlt; have hsI := Ioo_subset_Icc_self hs; rw [occupancyDriftA_apply]
      linarith [huAB_nn s hsI, hdom s hsI (NA s) (by linarith)]) t ht
/-- Smooth inter-jump live-accident load continuation on `(τ₀, τ₁]`. -/
def interJumpLoad (γ : ℝ) (events : Finset ℝ) (τ₀ t : ℝ) : ℝ :=
  (liveAccidentLoad γ events τ₀ + if τ₀ ∈ events then 1 else 0) * Real.exp (-γ * (t - τ₀))
/-- Between consecutive accident events, `liveAccidentLoad` coincides with `interJumpLoad`. -/
theorem liveAccidentLoad_eq_interJumpLoad_of_Ioc (γ : ℝ) {events : Finset ℝ} {τ₀ τ₁ t : ℝ}
    (hno : ∀ s ∈ events, s ≤ τ₀ ∨ τ₁ ≤ s) (ht : t ∈ Ioc τ₀ τ₁) :
    liveAccidentLoad γ events t = interJumpLoad γ events τ₀ t := by
  have hfilt : events.filter (· < t) =
      if τ₀ ∈ events then insert τ₀ (events.filter (· < τ₀)) else events.filter (· < τ₀) := by
    ext s; split_ifs with hτ₀
    · simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hs, hst⟩ ↦ (hno s hs).elim (fun h ↦ (eq_or_lt_of_le h).elim Or.inl
          fun hl ↦ Or.inr ⟨hs, hl⟩) (fun h ↦ absurd hst (not_lt_of_ge (ht.2.trans h))),
        fun h ↦ h.elim (fun hst ↦ ⟨hst ▸ hτ₀, hst ▸ ht.1⟩) fun ⟨hs, hs0⟩ ↦ ⟨hs, hs0.trans ht.1⟩⟩
    · simp only [Finset.mem_filter]
      exact ⟨fun ⟨hs, hst⟩ ↦ ⟨hs, (hno s hs).elim (fun h ↦ lt_of_le_of_ne h fun he ↦ hτ₀ (he ▸ hs))
          (fun h ↦ absurd hst (not_lt_of_ge (ht.2.trans h)))⟩,
        fun ⟨hs, hs0⟩ ↦ ⟨hs, hs0.trans ht.1⟩⟩
  rw [liveAccidentLoad_def, hfilt, interJumpLoad, liveAccidentLoad_def]
  have hsum : ∑ s ∈ events.filter (· < τ₀), Real.exp (-γ * (t - s)) =
      (∑ s ∈ events.filter (· < τ₀), Real.exp (-γ * (τ₀ - s))) * Real.exp (-γ * (t - τ₀)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by rw [← Real.exp_add]; congr 1; ring
  split_ifs with hτ₀
  · rw [Finset.sum_insert (fun h ↦ (Finset.mem_filter.mp h).2.false), hsum]; ring
  · rw [add_zero, hsum]
/-- Right-hand jump limit of `liveAccidentLoad` at any timestamp `τ₀`. -/
theorem tendsto_liveAccidentLoad_nhdsGT (γ : ℝ) (events : Finset ℝ) (τ₀ : ℝ) :
    Tendsto (liveAccidentLoad γ events) (𝓝[>] τ₀)
      (𝓝 (liveAccidentLoad γ events τ₀ + if τ₀ ∈ events then 1 else 0)) := by
  by_cases hτ₀ : τ₀ ∈ events
  · have hins : insert τ₀ (events.erase τ₀) = events := Finset.insert_erase hτ₀
    have ht := tendsto_liveAccidentLoad_insert_nhdsGT γ (Finset.notMem_erase τ₀ events)
    rw [hins, ← liveAccidentLoad_insert_self γ (events.erase τ₀) τ₀, hins] at ht
    simpa [hτ₀] using ht
  · simp only [hτ₀, ↓reduceIte, add_zero]
    exact (hasDerivAt_liveAccidentLoad_of_notMem γ hτ₀).continuousAt.continuousWithinAt
private lemma aestronglyMeasurable_accidentOutflow {T B L κ γ : ℝ} {ev : Finset ℝ} {V : ℝ → ℝ}
    (ha : Measurable (liveAccidentLoad γ ev)) (x : ℝ) : AEStronglyMeasurable (fun t ↦
      reservoirExpOutflow B L (accidentAdjustedSpeed κ (liveAccidentLoad γ ev t) V) x)
      (volume.restrict (Icc 0 T)) := by
  rw [show (fun t ↦ reservoirExpOutflow B L (accidentAdjustedSpeed κ (liveAccidentLoad γ ev t) V)
      x) = fun t ↦ (1 + κ * liveAccidentLoad γ ev t)⁻¹ * ((1 / B) * x * V (x / L)) from
    funext fun t ↦ by rw [reservoirExpOutflow_accidentAdjusted, capacityReductionFactor_apply,
      reservoirExpOutflow_apply]]
  exact (((measurable_const.add (measurable_const.mul ha)).inv).mul
    measurable_const).aestronglyMeasurable
private lemma continuousAt_accidentOutflow {B L κ γ t : ℝ} {ev : Finset ℝ} {V z1 : ℝ → ℝ}
    (hκ : 0 ≤ κ) (hnev : t ∉ ev) (hV : Continuous V) (hz : ContinuousAt z1 t) : ContinuousAt
      (fun s ↦ reservoirExpOutflow B L (accidentAdjustedSpeed κ (liveAccidentLoad γ ev s) V)
        (z1 s)) t := by
  rw [show (fun s ↦ reservoirExpOutflow B L (accidentAdjustedSpeed κ (liveAccidentLoad γ ev s) V)
      (z1 s)) = fun s ↦ capacityReductionFactor κ (liveAccidentLoad γ ev s) *
        ((1 / B) * z1 s * V (z1 s / L)) from funext fun s ↦
    (reservoirExpOutflow_accidentAdjusted B L κ _ V (z1 s)).trans
      (by rw [reservoirExpOutflow_apply])]
  have hne : 1 + κ * liveAccidentLoad γ ev t ≠ 0 := by nlinarith [liveAccidentLoad_nonneg γ ev t]
  have hχ : ContinuousAt (fun s ↦ capacityReductionFactor κ (liveAccidentLoad γ ev s)) t := by
    rw [show (fun s ↦ capacityReductionFactor κ (liveAccidentLoad γ ev s)) =
      fun s ↦ (1 + κ * liveAccidentLoad γ ev s)⁻¹ from funext fun _ ↦
        capacityReductionFactor_apply κ _]
    exact (continuousAt_const.add (continuousAt_const.mul
      (hasDerivAt_liveAccidentLoad_of_notMem γ hnev).continuousAt)).inv₀ hne
  exact hχ.mul ((continuousAt_const.mul hz).mul (hV.continuousAt.comp (hz.div_const L)))
/-- **Multi-jump piecewise-deterministic closed-loop well-posedness** across `[0, T]`. -/
theorem closedLoopPiecewiseWellPosed {T : ℝ} (hT : 0 ≤ T) (eventsA eventsB : Finset ℝ)
    {γA γB κA κB BA LA vfA wA ρcA ρjA BB LB vfB wB ρcB ρjB : ℝ}
    (hγA : 0 ≤ γA) (hγB : 0 ≤ γB) (hκA : 0 ≤ κA) (hκB : 0 ≤ κB) (hBA : 0 < BA) (hLA : 0 < LA)
    (hρcA : 0 < ρcA) (hρjA : ρcA < ρjA) (hvfA : 0 ≤ vfA) (hwA : 0 ≤ wA)
    (hmatchA : vfA * ρcA = wA * (ρjA - ρcA)) (hBB : 0 < BB) (hLB : 0 < LB) (hρcB : 0 < ρcB)
    (hρjB : ρcB < ρjB) (hvfB : 0 ≤ vfB) (hwB : 0 ≤ wB) (hmatchB : vfB * ρcB = wB * (ρjB - ρcB))
    {ubar Dbar : Reservoir → ℝ} {D d u : Reservoir → ℝ → ℝ} (F_ctrl : Finset ℝ)
    (hD_intA : IntegrableOn (D .A) (Icc 0 T)) (hD_intB : IntegrableOn (D .B) (Icc 0 T))
    (hu_intA : IntegrableOn (u .A) (Icc 0 T)) (hu_intB : IntegrableOn (u .B) (Icc 0 T))
    (hD_cont : ∀ r, ∀ t ∈ Ioo 0 T, t ∉ F_ctrl → ContinuousAt (D r) t)
    (hu_cont : ∀ r, ∀ t ∈ Ioo 0 T, t ∉ F_ctrl → ContinuousAt (u r) t)
    (hD_bd : ∀ r, ∀ t ∈ Icc 0 T, 0 ≤ D r t ∧ D r t ≤ Dbar r)
    (hd_le : ∀ r, ∀ t ∈ Icc 0 T, d r t ≤ D r t)
    (hu_adm : ∀ t ∈ Icc 0 T, IsAdmissibleGate ubar d t u)
    {z₀ : ℝ × ℝ} (hz₀ : 0 ≤ z₀.1 ∧ 0 ≤ z₀.2) :
    let V0A := triangularNonnegSpeed vfA wA ρcA ρjA
    let V0B := triangularNonnegSpeed vfB wB ρcB ρjB
    let aA := liveAccidentLoad γA eventsA; let aB := liveAccidentLoad γB eventsB
    let gA : ℝ → ℝ → ℝ := fun t N ↦
      reservoirExpOutflow BA LA (accidentAdjustedSpeed κA (aA t) V0A) N
    let gB : ℝ → ℝ → ℝ := fun t N ↦
      reservoirExpOutflow BB LB (accidentAdjustedSpeed κB (aB t) V0B) N
    ∃ z : ℝ → ℝ × ℝ, z 0 = z₀ ∧ ContinuousOn z (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, z t = z₀ + ∫ s in (0 : ℝ)..t,
        occupancyPairDrift (D .A) (D .B) gA gB (u .A) (u .B) s (z s)) ∧
      (∀ t ∈ Ioo 0 T, t ∉ (eventsA ∪ eventsB ∪ F_ctrl) →
        HasDerivAt z (occupancyPairDrift (D .A) (D .B) gA gB (u .A) (u .B) t (z t)) t) ∧
      (∀ w : ℝ → ℝ × ℝ, ContinuousOn w (Icc 0 T) → (∀ t ∈ Icc 0 T, w t = z₀ +
        ∫ s in (0 : ℝ)..t, occupancyPairDrift (D .A) (D .B) gA gB (u .A) (u .B) s (w s)) →
        EqOn w z (Icc 0 T)) ∧
      (∀ τ, Tendsto aA (𝓝[>] τ) (𝓝 (aA τ + if τ ∈ eventsA then 1 else 0)) ∧
        Tendsto aB (𝓝[>] τ) (𝓝 (aB τ + if τ ∈ eventsB then 1 else 0)) ∧
        aA τ ≤ eventsA.card ∧ aB τ ≤ eventsB.card) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ (z t).1 ∧ 0 ≤ (z t).2 ∧
        (z t).1 + (z t).2 ≤ z₀.1 + z₀.2 + (Dbar .A + Dbar .B) * t) := by
  intro V0A V0B aA aB gA gB
  have hzero : ∀ {B L κ γ : ℝ} {ev : Finset ℝ} {V : ℝ → ℝ}, IntegrableOn (fun t ↦
      reservoirExpOutflow B L (accidentAdjustedSpeed κ (liveAccidentLoad γ ev t) V) 0)
      (Icc 0 T) := fun {B L κ γ ev V} ↦ by simp [reservoirExpOutflow_apply]
  have hcar := isCaratheodoryLipschitzOn_occupancyPairDrift hT hD_intA hD_intB hu_intA hu_intB
    (aestronglyMeasurable_accidentOutflow (measurable_liveAccidentLoad γA eventsA))
    (aestronglyMeasurable_accidentOutflow (measurable_liveAccidentLoad γB eventsB)) hzero hzero
    (fun t _ ↦ lipschitzWith_reservoirExpOutflow_triangularNonneg hBA hLA hρcA.le hρjA hvfA hwA
      hmatchA hκA (liveAccidentLoad_nonneg γA eventsA t))
    (fun t _ ↦ lipschitzWith_reservoirExpOutflow_triangularNonneg hBB hLB hρcB.le hρjB hvfB hwB
      hmatchB hκB (liveAccidentLoad_nonneg γB eventsB t))
  let z := hcar.forwardSol z₀
  have hz_init := hcar.forwardSol_initial z₀; have hz_cont := hcar.continuousOn_forwardSol z₀
  have hz_int := hcar.forwardSol_eq_add_intervalIntegral z₀
  have hz_deriv : ∀ t ∈ Ioo 0 T, t ∉ (eventsA ∪ eventsB ∪ F_ctrl) →
      HasDerivAt z (occupancyPairDrift (D .A) (D .B) gA gB (u .A) (u .B) t (z t)) t := by
    intro t ht hnot
    have hz_at := (hz_cont t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hnotC : t ∉ F_ctrl := fun h ↦ hnot (Finset.mem_union_right _ h)
    exact hasDerivAt_of_eq_add_integral_of_continuousAt ht (hcar.integrableOn_comp hz_cont) hz_int
      (((((hD_cont .A t ht hnotC).sub (continuousAt_accidentOutflow hκA (fun h ↦ hnot
          (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
          (continuous_triangularNonnegSpeed hρcA hmatchA) (continuousAt_fst.comp hz_at))).sub
          (hu_cont .A t ht hnotC)).add (hu_cont .B t ht hnotC)).prodMk
        ((((hD_cont .B t ht hnotC).sub (continuousAt_accidentOutflow hκB (fun h ↦ hnot
          (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
          (continuous_triangularNonnegSpeed hρcB hmatchB) (continuousAt_snd.comp hz_at))).add
          (hu_cont .A t ht hnotC)).sub (hu_cont .B t ht hnotC)))
  let F_all := eventsA ∪ eventsB ∪ F_ctrl
  have hzA_d := fun t ht hn ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz_deriv t ht hn)
  have hzB_d := fun t ht hn ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz_deriv t ht hn)
  have hneg {B L κ γ vf w ρc ρj t x} (hB : 0 < B) (hκ : 0 ≤ κ) (ev : Finset ℝ) (hx : x < 0) :
      reservoirExpOutflow B L (accidentAdjustedSpeed κ (liveAccidentLoad γ ev t)
        (triangularNonnegSpeed vf w ρc ρj)) x ≤ 0 := reservoirExpOutflow_nonpos_of_nonpos hB.le
    hx.le (accidentAdjustedSpeed_nonneg hκ (liveAccidentLoad_nonneg γ ev t)
      (triangularNonnegSpeed_nonneg _ _ _ _ _))
  have hpos {B L κ γ vf w ρc ρj t x} (hB : 0 < B) (hκ : 0 ≤ κ) (ev : Finset ℝ) (hx : 0 ≤ x) :
      0 ≤ reservoirExpOutflow B L (accidentAdjustedSpeed κ (liveAccidentLoad γ ev t)
        (triangularNonnegSpeed vf w ρc ρj)) x := reservoirExpOutflow_nonneg_of_nonneg hB.le
    hx (accidentAdjustedSpeed_nonneg hκ (liveAccidentLoad_nonneg γ ev t)
      (triangularNonnegSpeed_nonneg _ _ _ _ _))
  have hnn := nonneg_occupancy_of_admissibleGate hT F_all hd_le hu_adm
    (fun _ _ _ ↦ hneg hBA hκA _) (fun _ _ _ ↦ hneg hBB hκB _)
    (continuous_fst.comp_continuousOn hz_cont) (continuous_snd.comp_continuousOn hz_cont)
    (by simpa [hz_init] using hz₀.1) (by simpa [hz_init] using hz₀.2) hzA_d hzB_d
  have hbd := total_occupancy_le_of_bounded_demand F_all (fun r t ht ↦ (hD_bd r t ht).2)
    (fun t ht ↦ hpos hBA hκA _ (hnn t ht).1) (fun t ht ↦ hpos hBB hκB _ (hnn t ht).2)
    (continuous_fst.comp_continuousOn hz_cont) (continuous_snd.comp_continuousOn hz_cont)
    hzA_d hzB_d
  have hle_c {γ : ℝ} (hγ : 0 ≤ γ) (ev : Finset ℝ) (τ : ℝ) : liveAccidentLoad γ ev τ ≤ ev.card := by
    rw [liveAccidentLoad_def]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun s hs ↦ Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ)
        (sub_nonneg.mpr (Finset.mem_filter.mp hs).2.le))).trans ?_
    simpa using Finset.card_le_card (Finset.filter_subset _ ev)
  refine ⟨z, hz_init, hz_cont, hz_int, hz_deriv,
    fun w hw_c hw_i ↦ hcar.eqOn_forwardSol_of_eq_add_intervalIntegral hw_c hw_i,
    fun τ ↦ ⟨tendsto_liveAccidentLoad_nhdsGT γA eventsA τ,
      tendsto_liveAccidentLoad_nhdsGT γB eventsB τ, hle_c hγA eventsA τ, hle_c hγB eventsB τ⟩,
    fun t ht ↦ ⟨(hnn t ht).1, (hnn t ht).2, by simpa [z, hz_init, sub_zero] using hbd t ht⟩⟩

/-! ### 3. Pontryagin Control-Affine Hamiltonian and Bang-Bang Optimality -/
/-- Six-dimensional augmented MPC vector field. -/
def augmentedMPCDrift (DA DB gA gB dlamA dlamB : ℝ) (x : AugmentedMPCState) (u : GatedControl) :
    AugmentedMPCState := ⟨occupancyDriftA DA gA u.uAB u.uBA, occupancyDriftB DB gB u.uAB u.uBA,
  dlamA, dlamB, x.lamA + x.lamB, (2 * x.m + 1) * (x.lamA + x.lamB)⟩
/-- Pointwise evaluation of `augmentedMPCDrift`. -/
@[simp, grind =] theorem augmentedMPCDrift_apply (DA DB gA gB dlamA dlamB : ℝ)
    (x : AugmentedMPCState) (u : GatedControl) : augmentedMPCDrift DA DB gA gB dlamA dlamB x u =
      ⟨DA - gA - u.uAB + u.uBA, DB - gB + u.uAB - u.uBA,
       dlamA, dlamB, x.lamA + x.lamB, (2 * x.m + 1) * (x.lamA + x.lamB)⟩ := rfl
/-- Normal Pontryagin Hamiltonian for the 6D augmented MPC problem. -/
def mpcPontryaginHamiltonian (cT DA DB gA gB dlamA dlamB : ℝ)
    (x p : AugmentedMPCState) (u : GatedControl) : ℝ :=
  cT * runningDelayProxy x.NA x.NB +
    inner ℝ p.toEuclid (augmentedMPCDrift DA DB gA gB dlamA dlamB x u).toEuclid
/-- Definitional unfolding of `mpcPontryaginHamiltonian`. -/
theorem mpcPontryaginHamiltonian_def (cT DA DB gA gB dlamA dlamB : ℝ)
    (x p : AugmentedMPCState) (u : GatedControl) :
    mpcPontryaginHamiltonian cT DA DB gA gB dlamA dlamB x p u = cT * runningDelayProxy x.NA x.NB
      + inner ℝ p.toEuclid (augmentedMPCDrift DA DB gA gB dlamA dlamB x u).toEuclid := rfl
/-- Exact correspondence with `Dynamics.pontryaginHamiltonian`. -/
theorem mpcPontryaginHamiltonian_eq_dynamics (cT DA DB gA gB dlamA dlamB t : ℝ)
    (x p : AugmentedMPCState) (u : GatedControl) :
    mpcPontryaginHamiltonian cT DA DB gA gB dlamA dlamB x p u = Dynamics.pontryaginHamiltonian
      (fun _ (xv : EuclideanSpace ℝ (Fin 6)) (w : GatedControl) ↦
        (augmentedMPCDrift DA DB gA gB dlamA dlamB (AugmentedMPCState.ofEuclid xv) w).toEuclid)
      (fun _ (xv : EuclideanSpace ℝ (Fin 6)) _ ↦ cT * runningDelayProxy
        (AugmentedMPCState.ofEuclid xv).NA (AugmentedMPCState.ofEuclid xv).NB)
      t x.toEuclid p.toEuclid u := by
  simp [Dynamics.pontryaginHamiltonian_apply, mpcPontryaginHamiltonian_def]
/-- Pontryagin switching function `S_{AB} = \lambda_{N_B} - \lambda_{N_A}`. -/
def switchingFunctionAB (p : AugmentedMPCState) : ℝ := p.NB - p.NA
/-- Pointwise evaluation of `switchingFunctionAB`. -/
@[simp, grind =] theorem switchingFunctionAB_apply (p : AugmentedMPCState) :
    switchingFunctionAB p = p.NB - p.NA := rfl
/-- Complementary switching function `S_{BA} = \lambda_{N_A} - \lambda_{N_B}`. -/
def switchingFunctionBA (p : AugmentedMPCState) : ℝ := p.NA - p.NB
/-- Pointwise evaluation of `switchingFunctionBA`. -/
@[simp, grind =] theorem switchingFunctionBA_apply (p : AugmentedMPCState) :
    switchingFunctionBA p = p.NA - p.NB := rfl
/-- Antisymmetry `S_{BA} = -S_{AB}`. -/
theorem switchingFunctionBA_eq_neg (p : AugmentedMPCState) :
    switchingFunctionBA p = -switchingFunctionAB p := by
  simp [switchingFunctionBA_apply, switchingFunctionAB_apply]
/-- **Control-affine decomposition of the Pontryagin Hamiltonian**. -/
theorem mpcPontryaginHamiltonian_eq_affine (cT DA DB gA gB dlamA dlamB : ℝ)
    (x p : AugmentedMPCState) (u : GatedControl) :
    mpcPontryaginHamiltonian cT DA DB gA gB dlamA dlamB x p u =
      mpcPontryaginHamiltonian cT DA DB gA gB dlamA dlamB x p ⟨0, 0⟩ +
        switchingFunctionAB p * u.uAB + switchingFunctionBA p * u.uBA := by
  simp only [mpcPontryaginHamiltonian_def, AugmentedMPCState.inner_toEuclid,
    augmentedMPCDrift_apply, runningDelayProxy_apply, switchingFunctionAB_apply,
    switchingFunctionBA_apply]; ring
/-- Scalar bang-bang gate rule: `0` when `S ≥ 0`, and `min ubar d` when `S < 0`. -/
def bangBangGate (ubar d S : ℝ) : ℝ := if S < 0 then gateUpperBound ubar d else 0
/-- Pointwise evaluation of `bangBangGate`. -/
@[simp, grind =] theorem bangBangGate_apply (ubar d S : ℝ) :
    bangBangGate ubar d S = if S < 0 then min ubar d else 0 := rfl
/-- Bang-bang optimal pair `(u_{AB}^*, u_{BA}^*)` induced by `S = S_{AB}`. -/
def bangBangOptimalControl (ubarAB ubarBA dAB dBA S : ℝ) : GatedControl :=
  ⟨bangBangGate ubarAB dAB S, bangBangGate ubarBA dBA (-S)⟩
/-- Definitional unfolding of `bangBangOptimalControl`. -/
theorem bangBangOptimalControl_def (ubarAB ubarBA dAB dBA S : ℝ) :
    bangBangOptimalControl ubarAB ubarBA dAB dBA S =
      ⟨bangBangGate ubarAB dAB S, bangBangGate ubarBA dBA (-S)⟩ := rfl
/-- Admissibility of `bangBangGate` inside `[0, min ubar d]`. -/
theorem bangBangGate_mem_Icc {ubar d : ℝ} (hu : 0 ≤ ubar) (hd : 0 ≤ d) (S : ℝ) :
    bangBangGate ubar d S ∈ Icc 0 (gateUpperBound ubar d) := by
  rw [bangBangGate_apply, gateUpperBound_apply]; split_ifs
  · exact ⟨le_min hu hd, le_rfl⟩
  · exact ⟨le_rfl, le_min hu hd⟩
/-- Admissibility of `(u_{AB}^*, u_{BA}^*)` in `admissibleControlPairSet`. -/
theorem bangBangOptimalControl_mem_admissibleControlPairSet {ubarAB ubarBA dAB dBA : ℝ}
    (hA1 : 0 ≤ ubarAB) (hA2 : 0 ≤ dAB) (hB1 : 0 ≤ ubarBA) (hB2 : 0 ≤ dBA) (S : ℝ) :
    let u := bangBangOptimalControl ubarAB ubarBA dAB dBA S
    (u.uAB, u.uBA) ∈ admissibleControlPairSet ubarAB ubarBA dAB dBA :=
  ⟨bangBangGate_mem_Icc hA1 hA2 S, bangBangGate_mem_Icc hB1 hB2 (-S)⟩
private lemma mul_bangBangGate_le {ubar d S v : ℝ} (hv : v ∈ Icc 0 (gateUpperBound ubar d)) :
    S * bangBangGate ubar d S ≤ S * v := by
  rw [bangBangGate_apply]; split_ifs with hlt
  · exact mul_le_mul_of_nonpos_left (by simpa [gateUpperBound_apply] using hv.2) hlt.le
  · simpa using mul_nonneg (not_lt.mp hlt) hv.1
/-- **Pointwise Pontryagin Hamiltonian minimization** over `admissibleControlPairSet`. -/
theorem isMinOn_mpcPontryaginHamiltonian_bangBang
    {cT DA DB gA gB dlamA dlamB ubarAB ubarBA dAB dBA : ℝ} (x p : AugmentedMPCState)
    (u : GatedControl) (hu : (u.uAB, u.uBA) ∈ admissibleControlPairSet ubarAB ubarBA dAB dBA) :
    mpcPontryaginHamiltonian cT DA DB gA gB dlamA dlamB x p
        (bangBangOptimalControl ubarAB ubarBA dAB dBA (switchingFunctionAB p)) ≤
      mpcPontryaginHamiltonian cT DA DB gA gB dlamA dlamB x p u := by
  rw [mpcPontryaginHamiltonian_eq_affine (u := bangBangOptimalControl ubarAB ubarBA dAB dBA
        (switchingFunctionAB p)),
    mpcPontryaginHamiltonian_eq_affine (u := u), switchingFunctionBA_eq_neg]
  have h1 := mul_bangBangGate_le (S := switchingFunctionAB p) hu.1
  have h2 := mul_bangBangGate_le (S := -switchingFunctionAB p) hu.2
  dsimp only [bangBangOptimalControl] at h1 h2 ⊢; linarith
/-- **Strict uniqueness at nonzero switching function**. -/
theorem eq_bangBangOptimalControl_of_isMinOn_of_ne_zero
    {cT DA DB gA gB dlamA dlamB ubarAB ubarBA dAB dBA : ℝ}
    (hA1 : 0 ≤ ubarAB) (hA2 : 0 ≤ dAB) (hB1 : 0 ≤ ubarBA) (hB2 : 0 ≤ dBA)
    {x p : AugmentedMPCState} (hS : switchingFunctionAB p ≠ 0) {u : GatedControl}
    (hu : (u.uAB, u.uBA) ∈ admissibleControlPairSet ubarAB ubarBA dAB dBA)
    (hmin : ∀ v : GatedControl, (v.uAB, v.uBA) ∈ admissibleControlPairSet ubarAB ubarBA dAB dBA →
      mpcPontryaginHamiltonian cT DA DB gA gB dlamA dlamB x p u ≤
        mpcPontryaginHamiltonian cT DA DB gA gB dlamA dlamB x p v) :
    u = bangBangOptimalControl ubarAB ubarBA dAB dBA (switchingFunctionAB p) := by
  have hopt := hmin (bangBangOptimalControl ubarAB ubarBA dAB dBA (switchingFunctionAB p))
    (bangBangOptimalControl_mem_admissibleControlPairSet hA1 hA2 hB1 hB2 (switchingFunctionAB p))
  rw [mpcPontryaginHamiltonian_eq_affine (u := u),
    mpcPontryaginHamiltonian_eq_affine (u := bangBangOptimalControl ubarAB ubarBA dAB dBA
      (switchingFunctionAB p)), switchingFunctionBA_eq_neg] at hopt
  have h1 := mul_bangBangGate_le (S := switchingFunctionAB p) hu.1
  have h2 := mul_bangBangGate_le (S := -switchingFunctionAB p) hu.2
  dsimp only [bangBangOptimalControl] at hopt h1 h2; ext <;> dsimp only [bangBangOptimalControl]
  · exact mul_left_cancel₀ hS (by linarith)
  · exact mul_left_cancel₀ (neg_ne_zero.mpr hS) (by linarith)
/-- Mutual exclusion of opposing gates whenever `S_{AB} ≠ 0`. -/
theorem bangBangOptimalControl_mul_eq_zero (ubarAB ubarBA dAB dBA : ℝ) {S : ℝ} (hS : S ≠ 0) :
    (bangBangOptimalControl ubarAB ubarBA dAB dBA S).uAB *
      (bangBangOptimalControl ubarAB ubarBA dAB dBA S).uBA = 0 := by
  rw [bangBangOptimalControl_def, bangBangGate_apply, bangBangGate_apply]
  rcases hS.lt_or_gt with hlt | hgt
  · simp [hlt, show ¬(-S < 0) by linarith]
  · simp [show ¬(S < 0) by linarith, show -S < 0 by linarith]

/-! ### 4. Costate Dynamics, Copenhagen Counterexample, and Repaired Zero-Crossing Bounds -/
/-- Exact Pontryagin adjoint right-hand side `-\nabla_x \mathcal{H}` (`\eta_A = \eta_B = 0`). -/
def exactMPCAdjointRHS (cT αA αB γA γB dgA dgB : ℝ)
    (x p : AugmentedMPCState) : AugmentedMPCState :=
  ⟨-cT + p.NA * dgA - p.lamA * (γA * αA), -cT + p.NB * dgB - p.lamB * (γB * αB),
   γA * p.lamA - p.m - (2 * x.m + 1) * p.s, γB * p.lamB - p.m - (2 * x.m + 1) * p.s,
   -2 * p.s * (x.lamA + x.lamB), 0⟩
/-- Definitional unfolding of `exactMPCAdjointRHS`. -/
theorem exactMPCAdjointRHS_def (cT αA αB γA γB dgA dgB : ℝ) (x p : AugmentedMPCState) :
    exactMPCAdjointRHS cT αA αB γA γB dgA dgB x p =
      ⟨-cT + p.NA * dgA - p.lamA * (γA * αA), -cT + p.NB * dgB - p.lamB * (γB * αB),
       γA * p.lamA - p.m - (2 * x.m + 1) * p.s, γB * p.lamB - p.m - (2 * x.m + 1) * p.s,
       -2 * p.s * (x.lamA + x.lamB), 0⟩ := rfl
/-- Exact Fréchet derivative of the 6D Pontryagin Hamiltonian in `EuclideanSpace ℝ (Fin 6)`. -/
theorem hasFDerivAt_mpcPontryaginHamiltonian {cT DA DB αA αB γA γB dgA dgB : ℝ}
    {gA gB : ℝ → ℝ} {x p : AugmentedMPCState} {u : GatedControl}
    (hgA : HasDerivAt gA dgA x.NA) (hgB : HasDerivAt gB dgB x.NB) :
    HasFDerivAt (fun xv : EuclideanSpace ℝ (Fin 6) ↦ let y := AugmentedMPCState.ofEuclid xv
        mpcPontryaginHamiltonian cT DA DB (gA y.NA) (gB y.NB)
          (-γA * (y.lamA - αA * y.NA)) (-γB * (y.lamB - αB * y.NB)) y p u)
      (innerSL ℝ (-((exactMPCAdjointRHS cT αA αB γA γB dgA dgB x p).toEuclid))) x.toEuclid := by
  let pr (i : Fin 6) : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hp i : HasFDerivAt (fun xv : EuclideanSpace ℝ (Fin 6) ↦ xv i) (pr i) x.toEuclid :=
    (pr i).hasFDerivAt
  have hg' {g : ℝ → ℝ} {dg : ℝ} {i : Fin 6} (hg : HasDerivAt g dg (x.toEuclid i)) :
      HasFDerivAt (fun xv : EuclideanSpace ℝ (Fin 6) ↦ g (xv i)) (dg • pr i) x.toEuclid :=
    (hg.hasFDerivAt.comp x.toEuclid (hp i)).congr_fderiv (by ext h; simp [smul_eq_mul, mul_comm])
  have htot := (((hp 0).add (hp 1)).const_mul cT).add
    ((((hasFDerivAt_const DA x.toEuclid).sub (hg' (i := 0) hgA)).sub_const u.uAB
      |>.add_const u.uBA |>.const_mul p.NA).add
    ((((hasFDerivAt_const DB x.toEuclid).sub (hg' (i := 1) hgB)).add_const u.uAB
      |>.sub_const u.uBA |>.const_mul p.NB).add
    (((((hp 2).sub ((hp 0).const_mul αA)).const_mul (-γA)).const_mul p.lamA).add
    (((((hp 3).sub ((hp 1).const_mul αB)).const_mul (-γB)).const_mul p.lamB).add
    ((((hp 2).add (hp 3)).const_mul p.m).add
    (((((hp 4).const_mul 2).add_const 1).mul ((hp 2).add (hp 3))).const_mul p.s))))))
  refine (htot.congr_of_eventuallyEq (.of_forall fun xv ↦ ?_)).congr_fderiv ?_
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, mpcPontryaginHamiltonian_def,
      AugmentedMPCState.inner_toEuclid, augmentedMPCDrift_apply, runningDelayProxy_apply,
      AugmentedMPCState.ofEuclid]; ring
  · ext h; simp [pr, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_six,
      exactMPCAdjointRHS_def, AugmentedMPCState.toEuclid]; ring
/-- **Moment-adjoint invariant along exact PMP solutions**. -/
theorem exactMPCAdjoint_moment_invariant {a T cS θ γA γB : ℝ} (haT : a ≤ T)
    {m lamA lamB pm ps plamA plamB : ℝ → ℝ} (hm_cont : ContinuousOn m (Icc a T))
    (hpm_cont : ContinuousOn pm (Icc a T)) (hps_cont : ContinuousOn ps (Icc a T))
    (hm_deriv : ∀ t ∈ Ioo a T, HasDerivAt m (lamA t + lamB t) t)
    (hpm_deriv : ∀ t ∈ Ioo a T, HasDerivAt pm (-2 * ps t * (lamA t + lamB t)) t)
    (hps_deriv : ∀ t ∈ Ioo a T, HasDerivAt ps 0 t)
    (hplamA_deriv : ∀ t ∈ Ioo a T, HasDerivAt plamA (γA * plamA t - pm t - (2 * m t + 1) * ps t) t)
    (hplamB_deriv : ∀ t ∈ Ioo a T, HasDerivAt plamB (γB * plamB t - pm t - (2 * m t + 1) * ps t) t)
    (hps_T : ps T = θ) (hpm_T : pm T = cS - 2 * θ * m T) :
    ∀ t ∈ Icc a T, ps t = θ ∧ pm t + 2 * θ * m t = cS ∧ (t ∈ Ioo a T →
      HasDerivAt plamA (γA * plamA t - (cS + θ)) t ∧
      HasDerivAt plamB (γB * plamB t - (cS + θ)) t) := by
  have hps_const t (ht : t ∈ Icc a T) : ps t = θ := by
    rw [const_on_Icc_of_deriv_eq_zero hps_cont hps_deriv ht (right_mem_Icc.mpr haT), hps_T]
  have hpm_const t (ht : t ∈ Icc a T) : pm t + 2 * θ * m t = cS := by
    have hc := const_on_Icc_of_deriv_eq_zero (hpm_cont.add (continuousOn_const.mul hm_cont))
      (fun s hs ↦ by
        have h := (hpm_deriv s hs).add ((hm_deriv s hs).const_mul (2 * θ))
        rw [hps_const s (Ioo_subset_Icc_self hs)] at h; exact h.congr_deriv (by ring))
      ht (right_mem_Icc.mpr haT)
    dsimp only [Pi.add_apply, Pi.mul_apply] at hc; rw [hc, hpm_T]; ring
  intro t ht; refine ⟨hps_const t ht, hpm_const t ht, fun hto ↦ ?_⟩
  have heq (γ x : ℝ) : γ * x - pm t - (2 * m t + 1) * ps t = γ * x - (cS + θ) := by
    rw [hps_const t ht, ← hpm_const t ht]; ring
  exact ⟨heq γA _ ▸ hplamA_deriv t hto, heq γB _ ▸ hplamB_deriv t hto⟩
/-- Simplified costate ODE system displayed in the source paper on `[a, b]`. -/
def IsPaperCostateSolOn (cT wA wB γA γB a b : ℝ) (pNA pNB plamA plamB : ℝ → ℝ) : Prop :=
  ContinuousOn pNA (Icc a b) ∧ ContinuousOn pNB (Icc a b) ∧
  ContinuousOn plamA (Icc a b) ∧ ContinuousOn plamB (Icc a b) ∧ ∀ t ∈ Ioo a b,
    HasDerivAt pNA (-cT - wA * plamA t) t ∧ HasDerivAt pNB (-cT - wB * plamB t) t ∧
    HasDerivAt plamA (-γA * plamA t) t ∧ HasDerivAt plamB (-γB * plamB t) t
/-- Discrepancy witness between `exactMPCAdjointRHS` and the simplified costate equations. -/
theorem exists_exactMPCAdjoint_ne_paperCostateODE {cT cS αA γA dgA : ℝ}
    (hdgA : 0 < dgA) (hcS : 0 < cS) :
    ∃ (x p : AugmentedMPCState), let adj := exactMPCAdjointRHS cT αA 0 γA 1 dgA 0 x p
      adj.NA ≠ -cT - αA * p.lamA ∧ adj.lamA ≠ -γA * p.lamA := by
  refine ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, cS, 0⟩, ?_⟩
  dsimp only; rw [exactMPCAdjointRHS_def]
  exact ⟨by simp only [one_mul, mul_zero, sub_zero, ne_eq]; linarith,
    by simp only [mul_zero, zero_sub, sub_zero, ne_eq]; linarith⟩
/-- Switching-function ODE predicate `S'(t) = B e^{μ_B t} - A e^{μ_A t}` on `(a, b)`. -/
def IsSwitchingODEOn (A B μA μB a b : ℝ) (S : ℝ → ℝ) : Prop := ContinuousOn S (Icc a b) ∧
  ∀ t ∈ Ioo a b, HasDerivAt S (B * Real.exp (μB * t) - A * Real.exp (μA * t)) t
private theorem eq_mul_exp_of_hasDerivAt_neg_mul {a b γ : ℝ} (hab : a ≤ b) {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Icc a b)) (hp_deriv : ∀ t ∈ Ioo a b, HasDerivAt p (-γ * p t) t) :
    ∀ t ∈ Icc a b, p t = (p a * Real.exp (γ * a)) * Real.exp (-γ * t) := fun t ht ↦ by
  have hd : ∀ s ∈ Ioo a b, HasDerivAt (fun r ↦ p r * Real.exp (γ * r)) 0 s := fun s hs ↦
    ((hp_deriv s hs).mul (by simpa [mul_comm] using
      ((hasDerivAt_id s).const_mul γ).exp)).congr_deriv (by ring)
  have hc := const_on_Icc_of_deriv_eq_zero (hp_cont.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    hd ht (left_mem_Icc.mpr hab)
  dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] at hc
  calc p t = (p t * Real.exp (γ * t)) * Real.exp (-γ * t) := by
          rw [mul_assoc, ← Real.exp_add, show γ * t + -γ * t = 0 by ring, Real.exp_zero, mul_one]
    _ = (p a * Real.exp (γ * a)) * Real.exp (-γ * t) := by rw [hc]
/-- Along `IsPaperCostateSolOn`, `pNB - pNA` satisfies `IsSwitchingODEOn`. -/
theorem isPaperCostateSolOn_switchingODE {cT wA wB γA γB a b : ℝ} (hab : a ≤ b)
    {pNA pNB plamA plamB : ℝ → ℝ}
    (hsol : IsPaperCostateSolOn cT wA wB γA γB a b pNA pNB plamA plamB) :
    IsSwitchingODEOn (wB * plamB a * Real.exp (γB * a)) (wA * plamA a * Real.exp (γA * a))
      (-γB) (-γA) a b (fun t ↦ pNB t - pNA t) := by
  obtain ⟨hNA_c, hNB_c, hlamA_c, hlamB_c, hd⟩ := hsol
  have hA := eq_mul_exp_of_hasDerivAt_neg_mul hab hlamA_c (fun t ht ↦ (hd t ht).2.2.1)
  have hB := eq_mul_exp_of_hasDerivAt_neg_mul hab hlamB_c (fun t ht ↦ (hd t ht).2.2.2)
  refine ⟨hNB_c.sub hNA_c, fun t ht ↦ ?_⟩
  have hsub := (hd t ht).2.1.sub (hd t ht).1
  rw [hA t (Ioo_subset_Icc_self ht), hB t (Ioo_subset_Icc_self ht)] at hsub
  exact hsub.congr_deriv (by ring)
/-- **Equal-rate sharp zero bound**: at most one zero on `[a, b]` when `μ_A = μ_B` and `A ≠ B`. -/
theorem strictMonoOrAnti_of_isSwitchingODEOn_eq_rate {A B μ a b : ℝ} {S : ℝ → ℝ}
    (hS : IsSwitchingODEOn A B μ μ a b S) (hne : A ≠ B) :
    (A < B → StrictMonoOn S (Icc a b)) ∧ (B < A → StrictAntiOn S (Icc a b)) ∧
    (∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, S t₁ = 0 → S t₂ = 0 → t₁ = t₂) := by
  have hmono : A < B → StrictMonoOn S (Icc a b) := fun hlt ↦ strictMonoOn_of_deriv_pos
    (convex_Icc a b) hS.1 fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hS.2 t ht).deriv]; have := Real.exp_pos (μ * t); nlinarith
  have hanti : B < A → StrictAntiOn S (Icc a b) := fun hlt ↦ strictAntiOn_of_deriv_neg
    (convex_Icc a b) hS.1 fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hS.2 t ht).deriv]; have := Real.exp_pos (μ * t); nlinarith
  exact ⟨hmono, hanti, fun t₁ ht₁ t₂ ht₂ hz₁ hz₂ ↦ hne.lt_or_gt.elim
    (fun h ↦ (hmono h).injOn ht₁ ht₂ (hz₁.trans hz₂.symm))
    fun h ↦ (hanti h).injOn ht₁ ht₂ (hz₁.trans hz₂.symm)⟩
/-- **Opposite-sign sharp zero bound**: at most one zero when `A * B ≤ 0` and `(A ≠ 0 ∨ B ≠ 0)`. -/
theorem atMost_one_zero_of_isSwitchingODEOn_nonpos_mul {A B μA μB a b : ℝ} {S : ℝ → ℝ}
    (hS : IsSwitchingODEOn A B μA μB a b S) (hAB : A * B ≤ 0) (hne : A ≠ 0 ∨ B ≠ 0) :
    ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, S t₁ = 0 → S t₂ = 0 → t₁ = t₂ := by
  have inj_p (hp : ∀ t ∈ Ioo a b, 0 < B * Real.exp (μB * t) - A * Real.exp (μA * t)) :
      ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, S t₁ = 0 → S t₂ = 0 → t₁ = t₂ := fun t₁ h1 t₂ h2 z1 z2 ↦
    (strictMonoOn_of_deriv_pos (convex_Icc a b) hS.1 fun t ht ↦ by
      have ht' : t ∈ Ioo a b := by rwa [interior_Icc] at ht
      rw [(hS.2 t ht').deriv]; exact hp t ht').injOn h1 h2 (z1.trans z2.symm)
  have inj_n (hn : ∀ t ∈ Ioo a b, B * Real.exp (μB * t) - A * Real.exp (μA * t) < 0) :
      ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, S t₁ = 0 → S t₂ = 0 → t₁ = t₂ := fun t₁ h1 t₂ h2 z1 z2 ↦
    (strictAntiOn_of_deriv_neg (convex_Icc a b) hS.1 fun t ht ↦ by
      have ht' : t ∈ Ioo a b := by rwa [interior_Icc] at ht
      rw [(hS.2 t ht').deriv]; exact hn t ht').injOn h1 h2 (z1.trans z2.symm)
  rcases le_or_gt A 0 with hA | hA <;> rcases le_or_gt B 0 with hB | hB
  · rcases mul_eq_zero.mp (le_antisymm hAB (mul_nonneg_of_nonpos_of_nonpos hA hB)) with rfl | rfl
    · have : B < 0 := lt_of_le_of_ne hB (hne.resolve_left (· rfl))
      exact inj_n fun t _ ↦ by have := Real.exp_pos (μB * t); nlinarith
    · have : A < 0 := lt_of_le_of_ne hA (hne.resolve_right (· rfl))
      exact inj_p fun t _ ↦ by have := Real.exp_pos (μA * t); nlinarith
  · exact inj_p fun t _ ↦ by have := Real.exp_pos (μB * t); have := Real.exp_pos (μA * t); nlinarith
  · exact inj_n fun t _ ↦ by have := Real.exp_pos (μB * t); have := Real.exp_pos (μA * t); nlinarith
  · exfalso; linarith [mul_pos hA hB]
/-- On any nondegenerate `IsSwitchingODEOn` interval, `S'(t)` vanishes at most once. -/
theorem atMost_one_zero_deriv_of_isSwitchingODEOn {A B μA μB : ℝ} (hAB : ¬(A = 0 ∧ B = 0))
    (hdiff : ¬(A = B ∧ μA = μB)) {t₁ t₂ : ℝ}
    (hz₁ : B * Real.exp (μB * t₁) - A * Real.exp (μA * t₁) = 0)
    (hz₂ : B * Real.exp (μB * t₂) - A * Real.exp (μA * t₂) = 0) : t₁ = t₂ := by
  by_cases hμ : μA = μB
  · subst hμ; have heq : (B - A) * Real.exp (μA * t₁) = 0 := by linarith
    exact absurd ⟨by linarith [(mul_eq_zero.mp heq).resolve_right (Real.exp_ne_zero _)], rfl⟩ hdiff
  · by_cases hA : A = 0
    · subst hA; exact absurd ⟨rfl, (mul_eq_zero.mp (by linarith :
        B * Real.exp (μB * t₁) = 0)).resolve_right (Real.exp_ne_zero _)⟩ hAB
    · have h1 : B * Real.exp (μB * t₁) = A * Real.exp (μA * t₁) := sub_eq_zero.mp hz₁
      have h2 : B * Real.exp (μB * t₂) = A * Real.exp (μA * t₂) := sub_eq_zero.mp hz₂
      have he (t : ℝ) (ht : B * Real.exp (μB * t) = A * Real.exp (μA * t)) :
          Real.exp ((μA - μB) * t) = B / A := by
        rw [sub_mul, Real.exp_sub, div_eq_div_iff (Real.exp_ne_zero _) hA]; linarith
      exact mul_left_cancel₀ (sub_ne_zero.mpr hμ)
        (Real.exp_injective ((he t₁ h1).trans (he t₂ h2).symm))
/-- **General-rate sharp zero bound (Rolle's theorem)**: at most two zeros on `[a, b]`. -/
theorem atMost_two_zeros_of_isSwitchingODEOn {A B μA μB a b : ℝ} {S : ℝ → ℝ}
    (hS : IsSwitchingODEOn A B μA μB a b S) (hAB : ¬(A = 0 ∧ B = 0))
    (hdiff : ¬(A = B ∧ μA = μB)) : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, ∀ t₃ ∈ Icc a b,
      t₁ < t₂ → t₂ < t₃ → S t₁ = 0 → S t₂ = 0 → S t₃ = 0 → False := by
  intro t₁ ht₁ t₂ ht₂ t₃ ht₃ h12 h23 hz₁ hz₂ hz₃
  obtain ⟨c₁, hc₁, hdc₁⟩ := exists_hasDerivAt_eq_zero h12
    (hS.1.mono (Icc_subset_Icc ht₁.1 (h23.le.trans ht₃.2))) (hz₁.trans hz₂.symm)
    fun t ht ↦ hS.2 t ⟨lt_of_le_of_lt ht₁.1 ht.1, lt_of_lt_of_le (ht.2.trans h23) ht₃.2⟩
  obtain ⟨c₂, hc₂, hdc₂⟩ := exists_hasDerivAt_eq_zero h23
    (hS.1.mono (Icc_subset_Icc (ht₁.1.trans h12.le) ht₃.2)) (hz₂.trans hz₃.symm)
    fun t ht ↦ hS.2 t ⟨lt_of_le_of_lt (ht₁.1.trans h12.le) ht.1, lt_of_lt_of_le ht.2 ht₃.2⟩
  linarith [atMost_one_zero_deriv_of_isSwitchingODEOn hAB hdiff hdc₁ hdc₂, hc₁.2, hc₂.1]
private theorem finset_card_le_two_of_no_three {Z : Finset ℝ}
    (hno : ∀ t₁ ∈ Z, ∀ t₂ ∈ Z, ∀ t₃ ∈ Z, t₁ < t₂ → t₂ < t₃ → False) : Z.card ≤ 2 := by
  by_contra hgt; push Not at hgt
  have hl_len : (Z.sort (· ≤ ·)).length = Z.card := Z.length_sort _
  have hpair : (Z.sort (· ≤ ·)).Pairwise (· < ·) := Z.sortedLT_sort.pairwise
  rcases hl : Z.sort (· ≤ ·) with _ | ⟨t₁, _ | ⟨t₂, _ | ⟨t₃, _⟩⟩⟩ <;>
    try (rw [hl] at hl_len; simp at hl_len; omega)
  rw [hl] at hpair
  exact hno t₁ ((Z.mem_sort _).mp (by rw [hl]; simp)) t₂ ((Z.mem_sort _).mp (by rw [hl]; simp))
    t₃ ((Z.mem_sort _).mp (by rw [hl]; simp)) ((List.pairwise_cons.mp hpair).1 t₂ (by simp))
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 t₃ (by simp))
/-- Cardinality bound (`≤ 1`) for zeros of an equal-rate switching ODE on `[a, b]`. -/
theorem card_zeros_le_one_of_isSwitchingODEOn_eq_rate {A B μ a b : ℝ} {S : ℝ → ℝ}
    (hS : IsSwitchingODEOn A B μ μ a b S) (hne : A ≠ B)
    {Z : Finset ℝ} (hZ : ∀ t ∈ Z, t ∈ Icc a b ∧ S t = 0) : Z.card ≤ 1 :=
  Finset.card_le_one.mpr fun x hx y hy ↦ (strictMonoOrAnti_of_isSwitchingODEOn_eq_rate hS hne).2.2
    x (hZ x hx).1 y (hZ y hy).1 (hZ x hx).2 (hZ y hy).2
/-- Cardinality bound (`≤ 2`) for zeros of a general nondegenerate switching ODE on `[a, b]`. -/
theorem card_zeros_le_two_of_isSwitchingODEOn {A B μA μB a b : ℝ} {S : ℝ → ℝ}
    (hS : IsSwitchingODEOn A B μA μB a b S) (hAB : ¬(A = 0 ∧ B = 0))
    (hdiff : ¬(A = B ∧ μA = μB)) {Z : Finset ℝ} (hZ : ∀ t ∈ Z, t ∈ Icc a b ∧ S t = 0) :
    Z.card ≤ 2 := finset_card_le_two_of_no_three fun t₁ h1 t₂ h2 t₃ h3 h12 h23 ↦
  atMost_two_zeros_of_isSwitchingODEOn hS hAB hdiff t₁ (hZ t₁ h1).1 t₂ (hZ t₂ h2).1 t₃ (hZ t₃ h3).1
    h12 h23 (hZ t₁ h1).2 (hZ t₂ h2).2 (hZ t₃ h3).2
/-- Recursive piecewise switching ODE hypothesis on `[a, b]` across jump times `jumps`. -/
def IsPiecewiseSwitchingODE (a b : ℝ) (jumps : List ℝ) (S : ℝ → ℝ) (sameRate : Bool) : Prop :=
  match jumps with
  | [] => a ≤ b ∧ ∃ A B μA μB : ℝ,
      (if sameRate then μA = μB ∧ A ≠ B else ¬(A = 0 ∧ B = 0) ∧ ¬(A = B ∧ μA = μB)) ∧
      IsSwitchingODEOn A B μA μB a b S
  | τ :: rest => a ≤ τ ∧ (∃ A B μA μB : ℝ,
        (if sameRate then μA = μB ∧ A ≠ B else ¬(A = 0 ∧ B = 0) ∧ ¬(A = B ∧ μA = μB)) ∧
        IsSwitchingODEOn A B μA μB a τ S) ∧ IsPiecewiseSwitchingODE τ b rest S sameRate
private theorem card_zeros_le_of_piecewise {a b : ℝ} {jumps : List ℝ} {S : ℝ → ℝ}
    (sr : Bool) (hS : IsPiecewiseSwitchingODE a b jumps S sr)
    {Z : Finset ℝ} (hZ : ∀ t ∈ Z, t ∈ Icc a b ∧ S t = 0) :
    Z.card ≤ (if sr then 1 else 2) * (jumps.length + 1) := by
  have base {u v : ℝ} (h : ∃ A B μA μB : ℝ, (if sr then μA = μB ∧ A ≠ B else
      ¬(A = 0 ∧ B = 0) ∧ ¬(A = B ∧ μA = μB)) ∧ IsSwitchingODEOn A B μA μB u v S)
      {W : Finset ℝ} (hW : ∀ t ∈ W, t ∈ Icc u v ∧ S t = 0) : W.card ≤ if sr then 1 else 2 := by
    obtain ⟨A, B, μA, μB, hp, hsw⟩ := h; cases sr
    · exact card_zeros_le_two_of_isSwitchingODEOn hsw hp.1 hp.2 hW
    · rcases hp with ⟨rfl, hne⟩; exact card_zeros_le_one_of_isSwitchingODEOn_eq_rate hsw hne hW
  induction jumps generalizing a Z with
  | nil => exact (base hS.2 hZ).trans_eq (by simp)
  | cons τ rest ih =>
    have hsp := (Finset.card_filter_add_card_filter_not (s := Z) (· ≤ τ)).symm
    have h1 := base hS.2.1 (W := Z.filter (· ≤ τ)) fun t ht ↦
      let m := Finset.mem_filter.mp ht; ⟨⟨(hZ t m.1).1.1, m.2⟩, (hZ t m.1).2⟩
    have h2 := ih hS.2.2 (Z := Z.filter (fun t ↦ ¬ t ≤ τ)) fun t ht ↦
      let m := Finset.mem_filter.mp ht; ⟨⟨(lt_of_not_ge m.2).le, (hZ t m.1).1.2⟩, (hZ t m.1).2⟩
    simp only [List.length_cons] at *
    cases sr
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢; omega
    · simp only [↓reduceIte] at h1 h2 ⊢; omega
/-- **Repaired sharp multi-jump bound (`γ_A = γ_B`)**: at most `jumps.length + 1` zeros. -/
theorem card_zeros_le_jumps_add_one_of_eq_rate {a b : ℝ} {jumps : List ℝ} {S : ℝ → ℝ}
    (hS : IsPiecewiseSwitchingODE a b jumps S true)
    {Z : Finset ℝ} (hZ : ∀ t ∈ Z, t ∈ Icc a b ∧ S t = 0) : Z.card ≤ jumps.length + 1 := by
  simpa using card_zeros_le_of_piecewise true hS hZ
/-- **Repaired sharp multi-jump bound (general `γ_A, γ_B`)**: at most `2 * (jumps.length + 1)`
zeros. -/
theorem card_zeros_le_two_mul_jumps_add_one {a b : ℝ} {jumps : List ℝ} {S : ℝ → ℝ}
    (hS : IsPiecewiseSwitchingODE a b jumps S false)
    {Z : Finset ℝ} (hZ : ∀ t ∈ Z, t ∈ Icc a b ∧ S t = 0) : Z.card ≤ 2 * (jumps.length + 1) := by
  simpa using card_zeros_le_of_piecewise false hS hZ
private theorem exists_zeros_of_alternating_chain_gt {a b : ℝ} {S : ℝ → ℝ}
    (hS_cont : ContinuousOn S (Icc a b)) :
    ∀ (pts : List ℝ), pts.Pairwise (· < ·) → (∀ t ∈ pts, t ∈ Icc a b ∧ S t ≠ 0) →
      (∀ i (hi : i + 1 < pts.length), S (pts[i]) * S (pts[i + 1]) < 0) →
      ∃ zs : List ℝ, zs.Pairwise (· < ·) ∧ (pts ≠ [] → zs.length + 1 = pts.length) ∧
        (∀ z ∈ zs, z ∈ Icc a b ∧ S z = 0) ∧
        (∀ p, pts.head? = some p → ∀ z ∈ zs, p < z) := by
  intro pts; induction pts with
  | nil => exact fun _ _ _ ↦
    ⟨[], .nil, (absurd rfl ·), fun _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h⟩
  | cons p₀ rest ih => cases rest with
    | nil => exact fun _ _ _ ↦
      ⟨[], .nil, fun _ ↦ rfl, fun _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h⟩
    | cons p₁ tail =>
      intro hpair hmem halt
      have h01 : p₀ < p₁ := (List.pairwise_cons.mp hpair).1 p₁ (by simp)
      obtain ⟨zs_tail, hzs_pair, hzs_len, hzs_mem, hzs_gt⟩ :=
        ih (List.pairwise_cons.mp hpair).2 (fun t ht ↦ hmem t (List.mem_cons_of_mem p₀ ht))
          (fun i hi ↦ halt (i + 1) (by simpa using Nat.succ_lt_succ hi))
      have hlen_tail := hzs_len (by simp); have hprod01 : S p₀ * S p₁ < 0 := halt 0 (by simp)
      have hsub : Icc p₀ p₁ ⊆ Icc a b :=
        Icc_subset_Icc (hmem p₀ (by simp)).1.1 (hmem p₁ (by simp)).1.2
      have mkIoo {z : ℝ} (hz : z ∈ Icc p₀ p₁) (heq : S z = 0) (hp0 : S p₀ ≠ 0) (hp1 : S p₁ ≠ 0) :
          z ∈ Ioo p₀ p₁ := ⟨lt_of_le_of_ne hz.1 fun h ↦ hp0 (h ▸ heq),
        lt_of_le_of_ne hz.2 fun h ↦ hp1 (h ▸ heq)⟩
      obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ : ∃ z₀ ∈ Ioo p₀ p₁, S z₀ = 0 := by
        rcases lt_or_gt_of_ne (hmem p₀ (by simp)).2 with hneg | hpos
        · have hp1 : 0 < S p₁ := by nlinarith
          obtain ⟨z₀, hz₀, heq⟩ :=
            intermediate_value_Icc h01.le (hS_cont.mono hsub) ⟨hneg.le, hp1.le⟩
          exact ⟨z₀, mkIoo hz₀ heq hneg.ne hp1.ne', heq⟩
        · have hp1 : S p₁ < 0 := by nlinarith
          obtain ⟨z₀, hz₀, heq⟩ :=
            intermediate_value_Icc' h01.le (hS_cont.mono hsub) ⟨hp1.le, hpos.le⟩
          exact ⟨z₀, mkIoo hz₀ heq hpos.ne' hp1.ne, heq⟩
      refine ⟨z₀ :: zs_tail, List.pairwise_cons.mpr ⟨fun z hz ↦ hz₀_mem.2.trans
          (hzs_gt p₁ rfl z hz), hzs_pair⟩, fun _ ↦ by simp at hlen_tail ⊢; omega, ?_, ?_⟩
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz'
        · exact ⟨hsub (Ioo_subset_Icc_self hz₀_mem), hz₀_eq⟩
        · exact hzs_mem z hz'
      · intro p hp z hz; simp only [List.head?_cons, Option.some.injEq] at hp; subst hp
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hz₀_mem.1
        · exact h01.trans (hzs_gt p₁ rfl z hz')
/-- **Bang-bang control switching count bound**. -/
theorem bangBang_switches_le_zeros_add_jumps {a b : ℝ} {jumps : List ℝ} {S : ℝ → ℝ}
    {sameRate : Bool} (hS_cont : ContinuousOn S (Icc a b))
    (hS : IsPiecewiseSwitchingODE a b jumps S sameRate)
    {pts : List ℝ} (hpair : pts.Pairwise (· < ·)) (hmem : ∀ t ∈ pts, t ∈ Icc a b ∧ S t ≠ 0)
    (halt : ∀ i (hi : i + 1 < pts.length), S (pts[i]) * S (pts[i + 1]) < 0) :
    pts.length - 1 ≤ if sameRate then jumps.length + 1 else 2 * (jumps.length + 1) := by classical
  by_cases hnil : pts = []
  · subst hnil; simp
  · obtain ⟨zs, hzs_pair, hzs_len, hzs_mem, _⟩ :=
      exists_zeros_of_alternating_chain_gt hS_cont pts hpair hmem halt
    have hcard : zs.toFinset.card = zs.length := List.toFinset_card_of_nodup hzs_pair.nodup
    have hlen := hzs_len hnil; have hle_zs : pts.length - 1 ≤ zs.toFinset.card := by omega
    have hZ : ∀ t ∈ zs.toFinset, t ∈ Icc a b ∧ S t = 0 :=
      fun t ht ↦ hzs_mem t (List.mem_toFinset.mp ht)
    cases sameRate
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hle_zs.trans (card_zeros_le_two_mul_jumps_add_one hS hZ)
    · simp only [↓reduceIte]; exact hle_zs.trans (card_zeros_le_jumps_add_one_of_eq_rate hS hZ)
private lemma abs_exp_sub_taylor8 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - ∑ m ∈ Finset.range 8, x ^ m / (Nat.factorial m : ℝ)| ≤ (9 : ℝ) / 322560 := by
  have hb := Real.exp_bound hx (n := 8) (by norm_num)
  have hpow : |x| ^ 8 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  rw [show (Nat.succ 8 : ℝ) / ((Nat.factorial 8 : ℝ) * (8 : ℕ)) = 9 / 322560 by
    norm_num [Nat.factorial]] at hb
  exact hb.trans (by nlinarith)
/-- **Copenhagen two-switch counterexample with zero accidents**. -/
theorem exists_copenhagen_two_switches_zero_accidents :
    let αA : ℝ := 15 / 100000; let αB : ℝ := 5 / 100000; let γA : ℝ := 12 / 10; let γB : ℝ := 1
    ∃ pNA pNB plamA plamB : ℝ → ℝ, IsPaperCostateSolOn 1 αA αB γA γB 0 1 pNA pNB plamA plamB ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < plamA t ∧ 0 < plamB t) ∧ (let S := fun t ↦ pNB t - pNA t
       S 0 < 0 ∧ 0 < S (1 / 2) ∧ S (5 / 6) < 0 ∧ ∃ t₁ ∈ Ioo (0 : ℝ) (1 / 2),
         ∃ t₂ ∈ Ioo (1 / 2) (5 / 6), S t₁ = 0 ∧ S t₂ = 0 ∧ t₁ < t₂) := by
  intro αA αB γA γB
  let plamA : ℝ → ℝ := fun t ↦ (22000 / 3) * Real.exp (-(12 / 10) * t)
  let plamB : ℝ → ℝ := fun t ↦ 20000 * Real.exp (-t)
  let pNA : ℝ → ℝ := fun t ↦ -t + (11 / 12) * Real.exp (-(12 / 10) * t)
  let pNB : ℝ → ℝ := fun t ↦ -1 / 10 - t + Real.exp (-t)
  refine ⟨pNA, pNB, plamA, plamB, ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop,
    fun t _ ↦ ?_⟩, fun t _ ↦ ⟨mul_pos (by norm_num) (Real.exp_pos _),
    mul_pos (by norm_num) (Real.exp_pos _)⟩, ?_⟩
  · have hA : HasDerivAt (fun s ↦ Real.exp (-(12 / 10) * s))
        (-(12 / 10) * Real.exp (-(12 / 10) * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-(12 / 10))).exp
    have hB : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    exact ⟨((hasDerivAt_id t).neg.add (hA.const_mul (11 / 12))).congr_deriv
        (by dsimp [plamA, αA]; ring),
      (((hasDerivAt_const t (-1 / 10)).sub (hasDerivAt_id t)).add hB).congr_deriv
        (by dsimp [plamB, αB]; ring),
      (hA.const_mul (22000 / 3)).congr_deriv (by dsimp [plamA, γA]; ring),
      (hB.const_mul 20000).congr_deriv (by dsimp [plamB, γB]; ring)⟩
  · dsimp only
    have hS0 : pNB 0 - pNA 0 < 0 := by simp [pNB, pNA]; norm_num
    have h12 : 0 < pNB (1 / 2) - pNA (1 / 2) := by
      have e1 := (abs_le.mp (abs_exp_sub_taylor8 (x := -(1 / 2)) (by norm_num))).1
      have e2 := (abs_le.mp (abs_exp_sub_taylor8 (x := -(12 / 10) * (1 / 2)) (by norm_num))).2
      norm_num [Finset.sum_range_succ, Nat.factorial] at e1 e2; dsimp [pNB, pNA]; linarith
    have h56 : pNB (5 / 6) - pNA (5 / 6) < 0 := by
      have e1 := (abs_le.mp (abs_exp_sub_taylor8 (x := -(5 / 6)) (by norm_num))).2
      have e2 := (abs_le.mp (abs_exp_sub_taylor8 (x := -(12 / 10) * (5 / 6)) (by norm_num))).1
      norm_num [Finset.sum_range_succ, Nat.factorial] at e1 e2; dsimp [pNB, pNA]; linarith
    have hSc : Continuous (fun t ↦ pNB t - pNA t) := by fun_prop
    obtain ⟨t₁, ht₁, he1⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hSc.continuousOn ⟨hS0.le, h12.le⟩
    obtain ⟨t₂, ht₂, he2⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 5 / 6)
      hSc.continuousOn ⟨h56.le, h12.le⟩
    dsimp only at he1 he2
    have toIoo {u v x : ℝ} (hx : x ∈ Icc u v) (h0 : pNB x - pNA x = 0)
        (hu : pNB u - pNA u ≠ 0) (hv : pNB v - pNA v ≠ 0) : x ∈ Ioo u v :=
      ⟨lt_of_le_of_ne hx.1 (hu <| · ▸ h0), lt_of_le_of_ne hx.2 (hv <| · ▸ h0)⟩
    have h1' := toIoo ht₁ he1 hS0.ne h12.ne'; have h2' := toIoo ht₂ he2 h12.ne' h56.ne
    exact ⟨hS0, h12, h56, t₁, h1', t₂, h2', he1, he2, h1'.2.trans h2'.1⟩

/-! ### 5. Event-Triggered MPC Restriction Optimality and Proposition 1 -/
/-- **Time-splitting additivity of the deterministic MPC objective**. -/
theorem deterministicMPCCost_split_at {cT cS θ t₀ tk T : ℝ} (ht₀k : t₀ ≤ tk) (htkT : tk ≤ T)
    {NA NB lamA lamB : ℝ → ℝ} (hNA : ContinuousOn NA (Icc t₀ T))
    (hNB : ContinuousOn NB (Icc t₀ T)) (hlamA : ContinuousOn lamA (Icc t₀ T))
    (hlamB : ContinuousOn lamB (Icc t₀ T)) :
    deterministicMPCCost cT cS θ t₀ (T - t₀) NA NB
        (meanMomentSol lamA lamB t₀) (secondMomentSol lamA lamB t₀) =
      ((∫ t in t₀..tk, cT * (NA t + NB t)) + (cS + θ) * meanMomentSol lamA lamB t₀ tk) +
        deterministicMPCCost cT cS θ tk (T - tk) NA NB
          (meanMomentSol lamA lamB tk) (secondMomentSol lamA lamB tk) := by
  have hT₀ : 0 ≤ T - t₀ := sub_nonneg.mpr (ht₀k.trans htkT)
  have hTk : 0 ≤ T - tk := sub_nonneg.mpr htkT
  have hI₀ : t₀ + (T - t₀) = T := add_sub_cancel t₀ T
  have hIk : tk + (T - tk) = T := add_sub_cancel tk T
  rw [deterministicMPCCost_eq_poisson_form hT₀ (by rw [hI₀]; exact hlamA)
    (by rw [hI₀]; exact hlamB),
    deterministicMPCCost_eq_poisson_form hTk
      (by rw [hIk]; exact hlamA.mono (Icc_subset_Icc_left ht₀k))
      (by rw [hIk]; exact hlamB.mono (Icc_subset_Icc_left ht₀k)),
    hI₀, hIk, meanMomentSol_apply, meanMomentSol_apply, meanMomentSol_apply]
  have hadj {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) :
      (∫ t in t₀..tk, f t) + (∫ t in tk..T, f t) = ∫ t in t₀..T, f t :=
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.mono (by rw [uIcc_of_le ht₀k]; exact Icc_subset_Icc_right htkT)).intervalIntegrable
      (hf.mono (by rw [uIcc_of_le htkT]; exact Icc_subset_Icc_left ht₀k)).intervalIntegrable
  rw [← hadj (f := fun t ↦ cT * (NA t + NB t)) (continuousOn_const.mul (hNA.add hNB)),
    ← hadj (f := fun t ↦ lamA t + lamB t) (hlamA.add hlamB)]; ring
private lemma continuousOn_splice {t₀ tk T : ℝ} (ht₀k : t₀ ≤ tk) (htkT : tk ≤ T)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Icc t₀ T)) (hf₂ : ContinuousOn f₂ (Icc tk T))
    (hfeq : f₂ tk = f₁ tk) : ContinuousOn (fun t ↦ if t ≤ tk then f₁ t else f₂ t) (Icc t₀ T) :=
  (Icc_union_Icc_eq_Icc ht₀k htkT) ▸ ContinuousOn.union_of_isClosed
    ((hf₁.mono (Icc_subset_Icc_right htkT)).congr fun _ ht ↦ by simp [ht.2])
    (hf₂.congr fun _ ht ↦ by
      split_ifs with h <;> [exact (le_antisymm h ht.1) ▸ hfeq.symm; rfl])
    isClosed_Icc isClosed_Icc
/-- **Event-triggered MPC restriction optimality (Bellman consistency)** on `[t₀, T]`. -/
theorem eventTriggered_optimality_restriction {cT cS θ t₀ tk T : ℝ}
    (ht₀k : t₀ ≤ tk) (htkT : tk ≤ T)
    {NA_star NB_star lamA_star lamB_star NA_v NB_v lamA_v lamB_v : ℝ → ℝ}
    (hNA_s : ContinuousOn NA_star (Icc t₀ T)) (hNB_s : ContinuousOn NB_star (Icc t₀ T))
    (hlamA_s : ContinuousOn lamA_star (Icc t₀ T)) (hlamB_s : ContinuousOn lamB_star (Icc t₀ T))
    (hNA_v : ContinuousOn NA_v (Icc tk T)) (hNB_v : ContinuousOn NB_v (Icc tk T))
    (hlamA_v : ContinuousOn lamA_v (Icc tk T)) (hlamB_v : ContinuousOn lamB_v (Icc tk T))
    (hmatch : NA_v tk = NA_star tk ∧ NB_v tk = NB_star tk ∧
      lamA_v tk = lamA_star tk ∧ lamB_v tk = lamB_star tk)
    (hopt : ∀ NA_sp NB_sp lamA_sp lamB_sp : ℝ → ℝ,
      ContinuousOn NA_sp (Icc t₀ T) → ContinuousOn NB_sp (Icc t₀ T) →
      ContinuousOn lamA_sp (Icc t₀ T) → ContinuousOn lamB_sp (Icc t₀ T) →
      EqOn NA_sp NA_star (Icc t₀ tk) → EqOn NB_sp NB_star (Icc t₀ tk) →
      EqOn lamA_sp lamA_star (Icc t₀ tk) → EqOn lamB_sp lamB_star (Icc t₀ tk) →
      EqOn NA_sp NA_v (Icc tk T) → EqOn NB_sp NB_v (Icc tk T) →
      EqOn lamA_sp lamA_v (Icc tk T) → EqOn lamB_sp lamB_v (Icc tk T) →
      deterministicMPCCost cT cS θ t₀ (T - t₀) NA_star NB_star
          (meanMomentSol lamA_star lamB_star t₀) (secondMomentSol lamA_star lamB_star t₀) ≤
        deterministicMPCCost cT cS θ t₀ (T - t₀) NA_sp NB_sp
          (meanMomentSol lamA_sp lamB_sp t₀) (secondMomentSol lamA_sp lamB_sp t₀)) :
    deterministicMPCCost cT cS θ tk (T - tk) NA_star NB_star
        (meanMomentSol lamA_star lamB_star tk) (secondMomentSol lamA_star lamB_star tk) ≤
      deterministicMPCCost cT cS θ tk (T - tk) NA_v NB_v
        (meanMomentSol lamA_v lamB_v tk) (secondMomentSol lamA_v lamB_v tk) := by
  classical
  let sp (f₁ f₂ : ℝ → ℝ) : ℝ → ℝ := fun t ↦ if t ≤ tk then f₁ t else f₂ t
  have hL (f₁ f₂ : ℝ → ℝ) : EqOn (sp f₁ f₂) f₁ (Icc t₀ tk) := fun t ht ↦ by simp [sp, ht.2]
  have hR {f₁ f₂ : ℝ → ℝ} (heq : f₂ tk = f₁ tk) : EqOn (sp f₁ f₂) f₂ (Icc tk T) := fun t ht ↦ by
    dsimp only [sp]; split_ifs with hle <;> [exact (le_antisymm hle ht.1) ▸ heq.symm; rfl]
  let NA_sp := sp NA_star NA_v; let NB_sp := sp NB_star NB_v
  let lamA_sp := sp lamA_star lamA_v; let lamB_sp := sp lamB_star lamB_v
  have hNA_c := continuousOn_splice ht₀k htkT hNA_s hNA_v hmatch.1
  have hNB_c := continuousOn_splice ht₀k htkT hNB_s hNB_v hmatch.2.1
  have hA_c := continuousOn_splice ht₀k htkT hlamA_s hlamA_v hmatch.2.2.1
  have hB_c := continuousOn_splice ht₀k htkT hlamB_s hlamB_v hmatch.2.2.2
  have hglob := hopt NA_sp NB_sp lamA_sp lamB_sp hNA_c hNB_c hA_c hB_c (hL _ _) (hL _ _) (hL _ _)
    (hL _ _) (hR hmatch.1) (hR hmatch.2.1) (hR hmatch.2.2.1) (hR hmatch.2.2.2)
  have hs1 := deterministicMPCCost_split_at (cT := cT) (cS := cS) (θ := θ)
    ht₀k htkT hNA_s hNB_s hlamA_s hlamB_s
  have hs2 := deterministicMPCCost_split_at (cT := cT) (cS := cS) (θ := θ)
    ht₀k htkT hNA_c hNB_c hA_c hB_c
  rw [intervalIntegral.integral_congr (f := fun t ↦ cT * (NA_sp t + NB_sp t))
      (g := fun t ↦ cT * (NA_star t + NB_star t)) fun t ht ↦ by
        rw [uIcc_of_le ht₀k] at ht; dsimp only [NA_sp, NB_sp]; rw [hL _ _ ht, hL _ _ ht],
    show meanMomentSol lamA_sp lamB_sp t₀ tk = meanMomentSol lamA_star lamB_star t₀ tk by
      rw [meanMomentSol_apply, meanMomentSol_apply]
      exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht₀k] at hτ; dsimp only [lamA_sp, lamB_sp]; rw [hL _ _ hτ, hL _ _ hτ],
    show deterministicMPCCost cT cS θ tk (T - tk) NA_sp NB_sp
          (meanMomentSol lamA_sp lamB_sp tk) (secondMomentSol lamA_sp lamB_sp tk) =
        deterministicMPCCost cT cS θ tk (T - tk) NA_v NB_v
          (meanMomentSol lamA_v lamB_v tk) (secondMomentSol lamA_v lamB_v tk) by
      rw [deterministicMPCCost_apply, deterministicMPCCost_apply, add_sub_cancel tk T,
        secondMomentSol_apply, secondMomentSol_apply, meanMomentSol_apply, meanMomentSol_apply]
      have hN_eq : ∫ t in tk..T, cT * (NA_sp t + NB_sp t) = ∫ t in tk..T, cT * (NA_v t + NB_v t) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le htkT] at ht; dsimp only [NA_sp, NB_sp]; rw [hR hmatch.1 ht,
            hR hmatch.2.1 ht]
      have hL_eq : ∫ τ in tk..T, (lamA_sp τ + lamB_sp τ) = ∫ τ in tk..T, (lamA_v τ + lamB_v τ) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le htkT] at hτ
          dsimp only [lamA_sp, lamB_sp]; rw [hR hmatch.2.2.1 hτ, hR hmatch.2.2.2 hτ]
      rw [hN_eq, hL_eq]] at hs2
  linarith
/-- Number of event-triggered MPC re-optimizations over `[0, T]`. -/
def eventTriggeredCallCount (events : Finset ℝ) (T : ℝ) : ℕ :=
  1 + (events.filter (fun τ ↦ 0 < τ ∧ τ ≤ T)).card
/-- Linear upper bound on event-triggered MPC invocations. -/
theorem eventTriggeredCallCount_le {events : Finset ℝ} {T : ℝ} {N : ℕ}
    (hN : (events.filter (fun τ ↦ 0 < τ ∧ τ ≤ T)).card ≤ N) :
    eventTriggeredCallCount events T ≤ 1 + N := Nat.add_le_add_left hN 1
/-- Copenhagen hourly comparison: ≤ 6 accidents per hour yields < 60 MPC calls. -/
theorem eventTriggeredCallCount_copenhagen_lt_periodic {events : Finset ℝ}
    (h6 : (events.filter (fun τ ↦ 0 < τ ∧ τ ≤ 1)).card ≤ 6) :
    eventTriggeredCallCount events 1 < 60 := by have := eventTriggeredCallCount_le h6; omega
/-- **Analytical Proposition Synthesis**: closed-loop well-posedness, bang-bang optimality, and
sharp switching bounds. -/
theorem proposition_one_risk_aware_reservoir_control {T : ℝ} (hT : 0 ≤ T)
    (eventsA eventsB : Finset ℝ) {γA γB κA κB BA LA vfA wA ρcA ρjA BB LB vfB wB ρcB ρjB : ℝ}
    (hγA : 0 ≤ γA) (hγB : 0 ≤ γB) (hκA : 0 ≤ κA) (hκB : 0 ≤ κB) (hBA : 0 < BA) (hLA : 0 < LA)
    (hρcA : 0 < ρcA) (hρjA : ρcA < ρjA) (hvfA : 0 ≤ vfA) (hwA : 0 ≤ wA)
    (hmatchA : vfA * ρcA = wA * (ρjA - ρcA)) (hBB : 0 < BB) (hLB : 0 < LB) (hρcB : 0 < ρcB)
    (hρjB : ρcB < ρjB) (hvfB : 0 ≤ vfB) (hwB : 0 ≤ wB) (hmatchB : vfB * ρcB = wB * (ρjB - ρcB))
    {ubar Dbar : Reservoir → ℝ} {D d u : Reservoir → ℝ → ℝ} (F_ctrl : Finset ℝ)
    (hD_intA : IntegrableOn (D .A) (Icc 0 T)) (hD_intB : IntegrableOn (D .B) (Icc 0 T))
    (hu_intA : IntegrableOn (u .A) (Icc 0 T)) (hu_intB : IntegrableOn (u .B) (Icc 0 T))
    (hD_cont : ∀ r, ∀ t ∈ Ioo 0 T, t ∉ F_ctrl → ContinuousAt (D r) t)
    (hu_cont : ∀ r, ∀ t ∈ Ioo 0 T, t ∉ F_ctrl → ContinuousAt (u r) t)
    (hD_bd : ∀ r, ∀ t ∈ Icc 0 T, 0 ≤ D r t ∧ D r t ≤ Dbar r)
    (hd_le : ∀ r, ∀ t ∈ Icc 0 T, d r t ≤ D r t)
    (hu_adm : ∀ t ∈ Icc 0 T, IsAdmissibleGate ubar d t u) {z₀ : ℝ × ℝ} (hz₀ : 0 ≤ z₀.1 ∧ 0 ≤ z₀.2) :
    (let V0A := triangularNonnegSpeed vfA wA ρcA ρjA
     let V0B := triangularNonnegSpeed vfB wB ρcB ρjB
     let aA := liveAccidentLoad γA eventsA; let aB := liveAccidentLoad γB eventsB
     let gA : ℝ → ℝ → ℝ := fun t ↦ reservoirExpOutflow BA LA (accidentAdjustedSpeed κA (aA t) V0A)
     let gB : ℝ → ℝ → ℝ := fun t ↦ reservoirExpOutflow BB LB (accidentAdjustedSpeed κB (aB t) V0B)
     ∃ z : ℝ → ℝ × ℝ, z 0 = z₀ ∧ ContinuousOn z (Icc 0 T) ∧
       (∀ t ∈ Icc 0 T, z t = z₀ + ∫ s in (0 : ℝ)..t,
         occupancyPairDrift (D .A) (D .B) gA gB (u .A) (u .B) s (z s)) ∧
       (∀ t ∈ Ioo 0 T, t ∉ (eventsA ∪ eventsB ∪ F_ctrl) →
         HasDerivAt z (occupancyPairDrift (D .A) (D .B) gA gB (u .A) (u .B) t (z t)) t) ∧
       (∀ w : ℝ → ℝ × ℝ, ContinuousOn w (Icc 0 T) → (∀ t ∈ Icc 0 T, w t = z₀ +
         ∫ s in (0 : ℝ)..t, occupancyPairDrift (D .A) (D .B) gA gB (u .A) (u .B) s (w s)) →
         EqOn w z (Icc 0 T)) ∧
       (∀ τ, Tendsto aA (𝓝[>] τ) (𝓝 (aA τ + if τ ∈ eventsA then 1 else 0)) ∧
         Tendsto aB (𝓝[>] τ) (𝓝 (aB τ + if τ ∈ eventsB then 1 else 0)) ∧
         aA τ ≤ eventsA.card ∧ aB τ ≤ eventsB.card) ∧
       (∀ t ∈ Icc 0 T, 0 ≤ (z t).1 ∧ 0 ≤ (z t).2 ∧
         (z t).1 + (z t).2 ≤ z₀.1 + z₀.2 + (Dbar .A + Dbar .B) * t)) ∧
    (∀ cT DA DB gAv gBv dlamA dlamB ubarAB ubarBA dAB dBA : ℝ,
      0 ≤ ubarAB → 0 ≤ dAB → 0 ≤ ubarBA → 0 ≤ dBA →
      ∀ (x p : AugmentedMPCState) (w : GatedControl),
        (w.uAB, w.uBA) ∈ admissibleControlPairSet ubarAB ubarBA dAB dBA →
        let uOpt := bangBangOptimalControl ubarAB ubarBA dAB dBA (switchingFunctionAB p)
        (uOpt.uAB, uOpt.uBA) ∈ admissibleControlPairSet ubarAB ubarBA dAB dBA ∧
        mpcPontryaginHamiltonian cT DA DB gAv gBv dlamA dlamB x p uOpt ≤
          mpcPontryaginHamiltonian cT DA DB gAv gBv dlamA dlamB x p w) ∧
    (∀ (jumps : List ℝ) (S : ℝ → ℝ) (sameRate : Bool) (pts : List ℝ),
      ContinuousOn S (Icc 0 T) → IsPiecewiseSwitchingODE 0 T jumps S sameRate →
      pts.Pairwise (· < ·) → (∀ t ∈ pts, t ∈ Icc 0 T ∧ S t ≠ 0) →
      (∀ i (hi : i + 1 < pts.length), S (pts[i]) * S (pts[i + 1]) < 0) →
      pts.length - 1 ≤ if sameRate then jumps.length + 1 else 2 * (jumps.length + 1)) := by
  obtain ⟨z, hz0, hzc, hzi, hzd, huniq, hjmp, hbd⟩ :=
    closedLoopPiecewiseWellPosed hT eventsA eventsB hγA hγB hκA hκB hBA hLA hρcA hρjA hvfA hwA
      hmatchA hBB hLB hρcB hρjB hvfB hwB hmatchB F_ctrl hD_intA hD_intB hu_intA hu_intB hD_cont
      hu_cont hD_bd hd_le hu_adm hz₀
  exact ⟨⟨z, hz0, hzc, hzi, hzd, huniq, hjmp, hbd⟩, fun _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 x p w hw ↦
      ⟨bangBangOptimalControl_mem_admissibleControlPairSet h1 h2 h3 h4 (switchingFunctionAB p),
       isMinOn_mpcPontryaginHamiltonian_bangBang x p w hw⟩,
    fun _ _ _ _ hSc hS hpair hmem halt ↦
      bangBang_switches_le_zeros_add_jumps hSc hS hpair hmem halt⟩

/-! ### 6. Calibrated Copenhagen Benchmark and Joint Intended-Domain Non-Vacuity Witness -/
/-- Calibrated Copenhagen urban core (Reservoir A) cumulative lane supply: `328.9` km. -/
def copenhagenLaneLengthA : ℝ := 3289 / 10
/-- Calibrated Copenhagen motorway ring (Reservoir B) cumulative lane supply: `79.5` km. -/
def copenhagenLaneLengthB : ℝ := 795 / 10
/-- Fermi-style perimeter capacity formula `(perim / spacing) * lanesPerEntry * laneCap`. -/
def perimeterCapacity (perim spacing lanesPerEntry laneCap : ℝ) : ℝ :=
  (perim / spacing) * lanesPerEntry * laneCap
/-- Exact Copenhagen perimeter capacity `(22.5 / 0.25) * 2.5 * 1800 = 405000 > 12000`. -/
theorem perimeterCapacity_copenhagen_eq :
    perimeterCapacity (225 / 10) (25 / 100) (25 / 10) 1800 = 405000 ∧
      12000 < perimeterCapacity (225 / 10) (25 / 100) (25 / 10) 1800 := by
  rw [perimeterCapacity]; constructor <;> norm_num
/-- Single-reservoir calibrated Hawkes safety and capacity-degradation parameter record. -/
@[ext] structure HawkesCalibration : Type where
  /-- Exogenous arrival-to-crash rate `\alpha`. -/ alpha : ℝ
  /-- Hawkes self-excitation intensity `\beta`. -/ beta : ℝ
  /-- Exponential Hawkes recovery rate `\gamma`. -/ gamma : ℝ
  /-- Secondary collision severity weight `\eta`. -/ eta : ℝ
  /-- Capacity degradation coefficient `\kappa`. -/ kappa : ℝ
/-- Coupled two-reservoir calibration parameter pair (`Reservoir A`, `Reservoir B`). -/
@[ext] structure TwoReservoirCalibration : Type where
  /-- Urban-core calibration (`Reservoir A`). -/ coreA : HawkesCalibration
  /-- Motorway-ring calibration (`Reservoir B`). -/ motorwayB : HawkesCalibration
/-- Subcriticality and nonnegativity predicate for a two-reservoir calibration. -/
def IsSubcriticalCalibration (c : TwoReservoirCalibration) : Prop :=
  (0 ≤ c.coreA.alpha ∧ 0 < c.coreA.beta ∧ c.coreA.beta < c.coreA.gamma ∧
    0 ≤ c.coreA.eta ∧ 0 ≤ c.coreA.kappa) ∧
  (0 ≤ c.motorwayB.alpha ∧ 0 < c.motorwayB.beta ∧ c.motorwayB.beta < c.motorwayB.gamma ∧
    0 ≤ c.motorwayB.eta ∧ 0 ≤ c.motorwayB.kappa)
/-- Copenhagen "Low" disruption intensity calibration. -/
def copenhagenLowCalibration : TwoReservoirCalibration :=
  ⟨⟨15 / 100000, 40 / 100, 12 / 10, 5 / 10000, 20 / 100⟩,
   ⟨5 / 100000, 20 / 100, 1, 3 / 10000, 35 / 100⟩⟩
/-- Copenhagen "High" disruption intensity calibration (1.5× scaling on City core A). -/
def copenhagenHighCalibration : TwoReservoirCalibration :=
  ⟨⟨225 / 1000000, 60 / 100, 18 / 10, 75 / 100000, 30 / 100⟩, copenhagenLowCalibration.motorwayB⟩
/-- Exact 1.5× scaling identity relating `copenhagenHighCalibration.coreA` to `coreA`. -/
theorem copenhagenHigh_eq_scale_A :
    copenhagenHighCalibration.coreA.alpha = (3 / 2) * copenhagenLowCalibration.coreA.alpha ∧
    copenhagenHighCalibration.coreA.beta = (3 / 2) * copenhagenLowCalibration.coreA.beta ∧
    copenhagenHighCalibration.coreA.gamma = (3 / 2) * copenhagenLowCalibration.coreA.gamma ∧
    copenhagenHighCalibration.coreA.eta = (3 / 2) * copenhagenLowCalibration.coreA.eta ∧
    copenhagenHighCalibration.coreA.kappa = (3 / 2) * copenhagenLowCalibration.coreA.kappa := by
  simp only [copenhagenHighCalibration, copenhagenLowCalibration]; norm_num
/-- Subcriticality verification for `copenhagenLowCalibration`. -/
theorem isSubcriticalCalibration_copenhagenLow :
    IsSubcriticalCalibration copenhagenLowCalibration := by
  simp only [IsSubcriticalCalibration, copenhagenLowCalibration]; norm_num
/-- Subcriticality verification for `copenhagenHighCalibration`. -/
theorem isSubcriticalCalibration_copenhagenHigh :
    IsSubcriticalCalibration copenhagenHighCalibration := by
  simp only [IsSubcriticalCalibration, copenhagenHighCalibration, copenhagenLowCalibration]
  norm_num
/-- Copenhagen morning peak total network inflow rate: `12000` veh/h. -/
def copenhagenPeakInflow : ℝ := 12000
/-- Verification of the 15% city-center share from `98838 / 667099`. -/
theorem copenhagenCityShare_approx : |(98838 : ℝ) / 667099 - 15 / 100| < 2 / 1000 := by norm_num
/-- Copenhagen morning peak total inflow profile: `12000` on `[0, 1]` and `0` on `(1, 5/4]`. -/
def copenhagenInflowProfile (t : ℝ) : ℝ := if t ≤ 1 then copenhagenPeakInflow else 0
/-- Safety penalty weight formula `c_s = \lambda \int_0^T (f_A(t) + f_B(t)) dt`. -/
def safetyWeightFromTravelTime (lam : ℝ) (fA fB : ℝ → ℝ) (T : ℝ) : ℝ :=
  lam * ∫ t in (0 : ℝ)..T, (fA t + fB t)
/-- Exact verification of `c_s ∈ {0, 4000, 8000}` from `λ ∈ {0, 1/3, 2/3}` over `[0, 5/4]`. -/
theorem safetyWeight_copenhagen_values {fA fB : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) (5 / 4), fA t + fB t = copenhagenInflowProfile t) :
    safetyWeightFromTravelTime 0 fA fB (5 / 4) = 0 ∧
    safetyWeightFromTravelTime (1 / 3) fA fB (5 / 4) = 4000 ∧
    safetyWeightFromTravelTime (2 / 3) fA fB (5 / 4) = 8000 := by
  have hseg (a b c : ℝ) (hab : a ≤ b) (h : ∀ t ∈ Ioc a b, copenhagenInflowProfile t = c) :
      IntervalIntegrable copenhagenInflowProfile volume a b ∧
        ∫ t in a..b, copenhagenInflowProfile t = c * (b - a) :=
    ⟨(intervalIntegrable_const (c := c)).congr fun t ht ↦ by
        rw [uIoc_of_le hab] at ht; exact (h t ht).symm,
     by rw [← show ∫ _ in a..b, c = c * (b - a) by simp [mul_comm]]
        exact intervalIntegral.integral_congr_ae <| ae_of_all _ fun t ht ↦ by
          rw [uIoc_of_le hab] at ht; exact h t ht⟩
  obtain ⟨h1, hi1⟩ := hseg 0 1 12000 zero_le_one fun _ ht ↦ by
    simp [copenhagenInflowProfile, copenhagenPeakInflow, ht.2]
  obtain ⟨h2, hi2⟩ := hseg 1 (5 / 4) 0 (by norm_num) fun _ ht ↦ by
    simp [copenhagenInflowProfile, ht.1.not_ge]
  have hint : ∫ t in (0 : ℝ)..(5 / 4 : ℝ), (fA t + fB t) = 12000 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ hf t (by rwa [uIcc_of_le (by norm_num)] at ht),
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2, hi1, hi2]; norm_num
  simp only [safetyWeightFromTravelTime, hint]; norm_num
private lemma step_integrableOn_Icc {a b c d₀ : ℝ} :
    IntegrableOn (fun t ↦ if t ≤ d₀ then c else (0 : ℝ)) (Icc a b) :=
  (integrableOn_const (C := |c|) (hs := measure_Icc_lt_top.ne)).mono'
    ((Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by split_ifs <;> simp [Real.norm_eq_abs])
private lemma step_continuousAt_ne {c d₀ t : ℝ} (hne : t ≠ d₀) :
    ContinuousAt (fun s ↦ if s ≤ d₀ then c else (0 : ℝ)) t := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact (continuousAt_const (y := c)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun _ hs ↦ by simp [(mem_Iio.mp hs).le])
  · exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hgt) fun _ hs ↦ by simp [(mem_Ioi.mp hs).not_ge])
/-- **Joint intended-domain non-vacuity witness** on the calibrated Copenhagen morning-peak
network. -/
theorem copenhagen_joint_nonvacuity_witness :
    let ω : Reservoir → Reservoir → ℝ := fun r s ↦
      match r, s with | .A, .A => 1 | .A, .B => 0 | .B, .A => 1 | .B, .B => 0
    let D : Reservoir → ℝ → ℝ := fun r t ↦
      match r with | .A => if t ≤ 1 then 1800 else 0 | .B => if t ≤ 1 then 10200 else 0
    let ubar : Reservoir → ℝ := fun _ ↦ 405000
    let d : Reservoir → ℝ → ℝ := fun r t ↦
      effectiveInterDemand ω 1 (fun _ ↦ 0) (fun q ↦ D q t) r
    IsODShareMatrix ω ∧ IsSubcriticalCalibration copenhagenLowCalibration ∧
    (∀ t ∈ Icc (0 : ℝ) (5 / 4),
      (admissibleControlPairSet (ubar .A) (ubar .B) (d .A t) (d .B t)).Nonempty) ∧
    (∃ z : ℝ → ℝ × ℝ, z 0 = (0, 0) ∧ ContinuousOn z (Icc 0 (5 / 4)) ∧
      (∀ t ∈ Icc (0 : ℝ) (5 / 4), 0 ≤ (z t).1 ∧ 0 ≤ (z t).2 ∧
        (z t).1 + (z t).2 ≤ 12000 * t)) ∧
    (let p : AugmentedMPCState := ⟨1, 0, 0, 0, 0, 0⟩
     let uOpt := bangBangOptimalControl (ubar .A) (ubar .B) (d .A (3 / 4)) (d .B (3 / 4))
       (switchingFunctionAB p)
     mpcPontryaginHamiltonian 1 1800 10200 100 100 0 0 ⟨100, 100, 0.1, 0.1, 0, 0⟩ p uOpt <
       mpcPontryaginHamiltonian 1 1800 10200 100 100 0 0 ⟨100, 100, 0.1, 0.1, 0, 0⟩ p ⟨0, 0⟩) := by
  intro ω D ubar d
  let u : Reservoir → ℝ → ℝ := fun r t ↦
    match r with | .A => 0 | .B => if t ≤ 1 / 2 then 0 else d .B t
  have hω : IsODShareMatrix ω :=
    ⟨by rintro (_|_) (_|_) <;> norm_num [ω], by rintro (_|_) <;> norm_num [ω]⟩
  have hD_bd : ∀ r, ∀ t ∈ Icc (0 : ℝ) (5 / 4), 0 ≤ D r t ∧ D r t ≤
      (fun q ↦ match q with | .A => (1800 : ℝ) | .B => 10200) r := by
    rintro (_|_) t _ <;> dsimp [D] <;> split_ifs <;> norm_num
  have hd_nn {r t} (ht : t ∈ Icc (0 : ℝ) (5 / 4)) : 0 ≤ d r t :=
    effectiveInterDemand_nonneg hω (hD_bd r t ht).1
  have hne : ∀ t ∈ Icc (0 : ℝ) (5 / 4),
      (admissibleControlPairSet (ubar .A) (ubar .B) (d .A t) (d .B t)).Nonempty := fun _ ht ↦
    nonempty_admissibleControlPairSet (by norm_num [ubar]) (hd_nn ht)
      (by norm_num [ubar]) (hd_nn ht)
  have hdB_eq t : d .B t = D .B t := by simp [d, effectiveInterDemand_apply, ω]
  have huB_eq : u .B = fun t ↦ (if t ≤ 1 then (10200 : ℝ) else 0) -
      (if t ≤ 1 / 2 then (10200 : ℝ) else 0) := by
    ext t; dsimp [u]; rw [hdB_eq]; dsimp [D]; split_ifs <;> linarith
  have hD_cont : ∀ r, ∀ t ∈ Ioo (0 : ℝ) (5 / 4), t ∉ ({1 / 2, 1} : Finset ℝ) →
      ContinuousAt (D r) t := by
    intro r t _ htF; cases r <;> exact step_continuousAt_ne (fun h ↦ htF (by simp [h]))
  have hu_cont : ∀ r, ∀ t ∈ Ioo (0 : ℝ) (5 / 4), t ∉ ({1 / 2, 1} : Finset ℝ) →
      ContinuousAt (u r) t := by
    intro r t _ htF
    cases r
    · exact continuousAt_const
    · rw [huB_eq]; exact (step_continuousAt_ne (fun h ↦ htF (by simp [h]))).sub
        (step_continuousAt_ne (fun h ↦ htF (by simp [h])))
  have hu_adm : ∀ t ∈ Icc (0 : ℝ) (5 / 4), IsAdmissibleGate ubar d t u := fun t ht ↦ by
    rw [isAdmissibleGate_iff]; refine ⟨⟨le_rfl, le_min (by norm_num [ubar]) (hd_nn ht)⟩, ?_⟩
    dsimp [u]; split_ifs
    · exact ⟨le_rfl, le_min (by norm_num [ubar]) (hd_nn ht)⟩
    · exact ⟨hd_nn ht, le_min (by rw [hdB_eq]; dsimp [D]; split_ifs <;> norm_num [ubar]) le_rfl⟩
  let c := copenhagenLowCalibration
  have hcal : 0 ≤ c.coreA.gamma ∧ 0 ≤ c.motorwayB.gamma ∧ 0 ≤ c.coreA.kappa ∧
      0 ≤ c.motorwayB.kappa := by norm_num [c, copenhagenLowCalibration]
  obtain ⟨z, hz0, hzc, _, _, _, _, hbd⟩ := closedLoopPiecewiseWellPosed
    (by norm_num : (0 : ℝ) ≤ 5 / 4) ({1 / 2} : Finset ℝ) ∅ (γA := c.coreA.gamma)
    (γB := c.motorwayB.gamma) (κA := c.coreA.kappa) (κB := c.motorwayB.kappa) (BA := 227 / 100)
    (LA := copenhagenLaneLengthA) (vfA := 35) (wA := 1172 / 100) (ρcA := copenhagenCritA)
    (ρjA := 180) (BB := 279 / 100) (LB := copenhagenLaneLengthB) (vfB := 85) (wB := 2091 / 100)
    (ρcB := copenhagenCritB) (ρjB := 140) (z₀ := ((0 : ℝ), 0)) hcal.1 hcal.2.1 hcal.2.2.1
    hcal.2.2.2 (by norm_num) (by norm_num [copenhagenLaneLengthA])
    (by linarith [copenhagenCritA_bounds.1]) (by linarith [copenhagenCritA_bounds.2]) (by norm_num)
    (by norm_num) copenhagenCritA_match (by norm_num) (by norm_num [copenhagenLaneLengthB])
    (by linarith [copenhagenCritB_bounds.1]) (by linarith [copenhagenCritB_bounds.2]) (by norm_num)
    (by norm_num) copenhagenCritB_match ({1 / 2, 1} : Finset ℝ) step_integrableOn_Icc
    step_integrableOn_Icc (by simp [u]) (huB_eq ▸ step_integrableOn_Icc.sub step_integrableOn_Icc)
    hD_cont hu_cont hD_bd (fun r t ht ↦ effectiveInterDemand_le_demand hω (hD_bd r t ht).1)
    hu_adm ⟨le_rfl, le_rfl⟩
  refine ⟨hω, isSubcriticalCalibration_copenhagenLow, hne,
    ⟨z, hz0, hzc, fun t ht ↦ by have := hbd t ht; norm_num at this; exact this⟩, ?_⟩
  dsimp only; rw [mpcPontryaginHamiltonian_eq_affine, mpcPontryaginHamiltonian_eq_affine,
    switchingFunctionBA_eq_neg, show switchingFunctionAB ⟨1, 0, 0, 0, 0, 0⟩ = -1 by simp,
    show d .A (3 / 4) = 900 by
      simp [d, effectiveInterDemand_apply, detourShare_apply, ω, D]; norm_num,
    show d .B (3 / 4) = 10200 by simp [d, effectiveInterDemand_apply, ω, D]; norm_num]
  simp [bangBangOptimalControl_def, bangBangGate_apply, ubar]; norm_num
end Papers.arxiv_2508_06790
