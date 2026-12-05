module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panayotis P. Papavassilopoulos, Grani A.
   Hanasusanto, Yijie Wang, "A Distributionally Robust Optimization Approach to Quick Response
   Models under Demand Uncertainty", arXiv:2508.00541v2, https://arxiv.org/abs/2508.00541.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.MomentDuality.MeanMadBounds
public import Mathlib.Probability.UniformOn

import Mathlib.Basic.Real.Basic

/-!
# Quick Response Production Planning, DRO Objectives, and Conic Duality Foundations

This module defines the shared two-stage quick-response production model, distributionally robust
optimization (DRO) objectives, ambiguity-set bridges, waste-to-consumption (WTC) ratio and convex
surrogate loss functions, and one-dimensional quadratic-interval second-order cone (SOCP) duality
equivalences for `arXiv:2508.00541v2`.

All declarations live in `namespace Papers.arxiv_2508_00541` and build on canonical upstream
carriers (`MeasureTheory.Measure ℝ`, `Optimization.meanMADAmbiguity`,
`Optimization.meanMADWeights`, `Optimization.meanMADThreePointMeasure`,
`ChanceConstrained.wassersteinAmbiguityBall`, `MeasureTheory.uniformProbMeasure`, and
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`) under standard Lean axioms.

## Main declarations

- **Two-stage production and profit**: `realizedDemand`, `quickResponseQty`, `fulfilledDemand`,
  `profitFun`, `profitPiece1`, `profitPiece2`, `profitPiece3`, `profitMin3`.
- **DRO objectives, ambiguity balls, and policy domains**: `expectedProfit`, `worstCaseProfit`,
  `wassersteinBall2`, `intervalPolicySet`, `demandPolicySet`, `meanMADCandidateSet`,
  `meanMADCandidateSet_eq_six`, `meanMADObj`.
- **Waste-to-consumption (WTC) ratio and loss**: `unsoldGoods`, `unusedFabric`, `wtcRatio`,
  `wtcLoss`, `meanMADWTCLhs`.
- **Second-order cone carrier bridge and 1D quadratic-interval conic duality**: `socPoint2`,
  `mem_secondOrderCone_socPoint2_iff`, `norm_fin2_eq_sqrt`,
  `mem_secondOrderCone_socPoint2_iff_sq`, `le_csInf_quad_Icc_iff_soc`,
  `csSup_affine_sub_quad_Icc_le_iff_soc`, `wassersteinSOCPObj`, `wassersteinSOCPConstraints`,
  `wassersteinWTCSOCPConstraints`.

## Source correspondence

In `main.tex` (`arXiv:2508.00541v2`):
- Section 2, Eq. (1)–(3): `realizedDemand`, `quickResponseQty`, `fulfilledDemand`,
  `profitFun`, `profitPiece1`, `profitPiece2`, `profitPiece3`, `profitMin3`.
- Section 3, Eq. (4)–(8): `expectedProfit`, `worstCaseProfit`, `wassersteinBall2`,
  `intervalPolicySet`, `demandPolicySet`, `meanMADCandidateSet`, `meanMADCandidateSet_eq_six`,
  `meanMADObj`.
- Section 4, Eq. (11)–(13), Proposition 4.1: `unsoldGoods`, `unusedFabric`, `wtcRatio`, `wtcLoss`,
  `meanMADWTCLhs`.
- Theorem 3.2, Eq. (9), Proposition 4.2: `socPoint2`, `le_csInf_quad_Icc_iff_soc`,
  `csSup_affine_sub_quad_Icc_le_iff_soc`, `wassersteinSOCPObj`, `wassersteinSOCPConstraints`,
  `wassersteinWTCSOCPConstraints`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2508_00541

/-! ### 1. Stage-1 and Stage-2 Production and Profit -/

/-- Realized consumer demand `(1 - p) * y` at exogenous unit selling price `p` and market size
realization `y`. -/
def realizedDemand (p y : ℝ) : ℝ := (1 - p) * y

/-- Unapplied definitional equation for `realizedDemand`. -/
theorem realizedDemand_def (p : ℝ) : realizedDemand p = fun y ↦ (1 - p) * y := by rfl

/-- Evaluation formula for `realizedDemand`. -/
theorem realizedDemand_apply (p y : ℝ) : realizedDemand p y = (1 - p) * y := by rfl

/-- Realized demand vanishes at zero market size. -/
@[simp, grind =]
theorem realizedDemand_zero (p : ℝ) : realizedDemand p 0 = 0 := by simp [realizedDemand_apply]

/-- Realized demand vanishes when unit price equals `1`. -/
@[simp, grind =]
theorem realizedDemand_one_left (y : ℝ) : realizedDemand 1 y = 0 := by simp [realizedDemand_apply]

/-- For `p ≤ 1`, `realizedDemand p` is monotone in market size. -/
theorem realizedDemand_mono {p : ℝ} (hp : p ≤ 1) : Monotone (realizedDemand p) := by
  intro y₁ y₂ hy; simp only [realizedDemand_apply]
  exact mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp)

/-- For `p < 1`, `realizedDemand p` is strictly monotone in market size. -/
theorem realizedDemand_strictMono {p : ℝ} (hp : p < 1) : StrictMono (realizedDemand p) := by
  intro y₁ y₂ hy; simp only [realizedDemand_apply]
  exact mul_lt_mul_of_pos_left hy (sub_pos.mpr hp)

/-- Nonnegativity of `realizedDemand p y` when `p ≤ 1` and `0 ≤ y`. -/
theorem realizedDemand_nonneg {p y : ℝ} (hp : p ≤ 1) (hy : 0 ≤ y) : 0 ≤ realizedDemand p y := by
  rw [realizedDemand_apply]; exact mul_nonneg (sub_nonneg.mpr hp) hy

/-- Strict positivity of `realizedDemand p y` when `p < 1` and `0 < y`. -/
theorem realizedDemand_pos {p y : ℝ} (hp : p < 1) (hy : 0 < y) : 0 < realizedDemand p y := by
  rw [realizedDemand_apply]; exact mul_pos (sub_pos.mpr hp) hy

/-- Continuity of `realizedDemand p` in market size `y`. -/
@[fun_prop]
theorem continuous_realizedDemand (p : ℝ) : Continuous (realizedDemand p) := by
  rw [realizedDemand_def]; fun_prop

/-- Stage-2 expedited quick-response production quantity
`min (max (realizedDemand p y - q) 0) (x - q)` given stage-1 fabric `x` and initial finished
output `q`. -/
def quickResponseQty (p x q y : ℝ) : ℝ :=
  min (max (realizedDemand p y - q) 0) (x - q)

/-- Unapplied definitional equation for `quickResponseQty`. -/
theorem quickResponseQty_def (p x q : ℝ) :
    quickResponseQty p x q = fun y ↦ min (max (realizedDemand p y - q) 0) (x - q) := by rfl

/-- Evaluation formula for `quickResponseQty`. -/
theorem quickResponseQty_apply (p x q y : ℝ) :
    quickResponseQty p x q y = min (max (realizedDemand p y - q) 0) (x - q) := by rfl

/-- Continuity of `quickResponseQty p x q` in market size `y`. -/
@[fun_prop]
theorem continuous_quickResponseQty (p x q : ℝ) : Continuous (quickResponseQty p x q) := by
  rw [quickResponseQty_def]; fun_prop

/-- Fulfilled consumer demand `min (realizedDemand p y) (q + quickResponseQty p x q y)`. -/
def fulfilledDemand (p x q y : ℝ) : ℝ :=
  min (realizedDemand p y) (q + quickResponseQty p x q y)

/-- Unapplied definitional equation for `fulfilledDemand`. -/
theorem fulfilledDemand_def (p x q : ℝ) :
    fulfilledDemand p x q = fun y ↦ min (realizedDemand p y) (q + quickResponseQty p x q y) := by
  rfl

/-- Evaluation formula for `fulfilledDemand`. -/
theorem fulfilledDemand_apply (p x q y : ℝ) :
    fulfilledDemand p x q y = min (realizedDemand p y) (q + quickResponseQty p x q y) := by rfl

/-- Continuity of `fulfilledDemand p x q` in market size `y`. -/
@[fun_prop]
theorem continuous_fulfilledDemand (p x q : ℝ) : Continuous (fulfilledDemand p x q) := by
  rw [fulfilledDemand_def]; fun_prop

/-- Two-stage net profit `p * fulfilledDemand p x q y - c_m * x - c * q - (c + δ) *
quickResponseQty p x q y` for selling price `p`, fabric cost `c_m`, regular production cost `c`,
quick-response cost premium `δ`, stage-1 fabric `x`, initial output `q`, and market size `y`. -/
def profitFun (p c_m c δ x q y : ℝ) : ℝ :=
  p * fulfilledDemand p x q y - c_m * x - c * q - (c + δ) * quickResponseQty p x q y

/-- Unapplied definitional equation for `profitFun`. -/
theorem profitFun_def (p c_m c δ x q : ℝ) :
    profitFun p c_m c δ x q =
      fun y ↦ p * fulfilledDemand p x q y - c_m * x - c * q -
        (c + δ) * quickResponseQty p x q y := by rfl

/-- Evaluation formula for `profitFun` in terms of `fulfilledDemand` and `quickResponseQty`. -/
theorem profitFun_apply (p c_m c δ x q y : ℝ) :
    profitFun p c_m c δ x q y =
      p * fulfilledDemand p x q y - c_m * x - c * q - (c + δ) * quickResponseQty p x q y := by rfl

/-- Expanded formula for `profitFun` displaying `min (realizedDemand p y) (q + quickResponseQty
p x q y)` explicitly. -/
theorem profitFun_eq (p c_m c δ x q y : ℝ) :
    profitFun p c_m c δ x q y =
      p * min (realizedDemand p y) (q + quickResponseQty p x q y) - c_m * x - c * q -
        (c + δ) * quickResponseQty p x q y := by rfl

/-- Continuity of `profitFun p c_m c δ x q` in market size `y`. -/
@[fun_prop]
theorem continuous_profitFun (p c_m c δ x q : ℝ) : Continuous (profitFun p c_m c δ x q) := by
  rw [profitFun_def]; fun_prop

/-- First affine profit branch `p * realizedDemand p y - c_m * x - c * q`, corresponding to
low realized demand (`realizedDemand p y < q`) with zero quick-response output. -/
def profitPiece1 (p c_m c x q y : ℝ) : ℝ := p * realizedDemand p y - c_m * x - c * q

/-- Unapplied definitional equation for `profitPiece1`. -/
theorem profitPiece1_def (p c_m c x q : ℝ) :
    profitPiece1 p c_m c x q = fun y ↦ p * realizedDemand p y - c_m * x - c * q := by rfl

/-- Evaluation formula for `profitPiece1`. -/
theorem profitPiece1_apply (p c_m c x q y : ℝ) :
    profitPiece1 p c_m c x q y = p * realizedDemand p y - c_m * x - c * q := by rfl

/-- Continuity of `profitPiece1 p c_m c x q` in market size `y`. -/
@[fun_prop]
theorem continuous_profitPiece1 (p c_m c x q : ℝ) : Continuous (profitPiece1 p c_m c x q) := by
  rw [profitPiece1_def]; fun_prop

/-- Second affine profit branch `(p - (c + δ)) * realizedDemand p y - c_m * x + δ * q`,
corresponding to intermediate realized demand (`q ≤ realizedDemand p y ≤ x`) partially met via
quick response. -/
def profitPiece2 (p c_m c δ x q y : ℝ) : ℝ :=
  (p - (c + δ)) * realizedDemand p y - c_m * x + δ * q

/-- Unapplied definitional equation for `profitPiece2`. -/
theorem profitPiece2_def (p c_m c δ x q : ℝ) :
    profitPiece2 p c_m c δ x q =
      fun y ↦ (p - (c + δ)) * realizedDemand p y - c_m * x + δ * q := by rfl

/-- Evaluation formula for `profitPiece2`. -/
theorem profitPiece2_apply (p c_m c δ x q y : ℝ) :
    profitPiece2 p c_m c δ x q y = (p - (c + δ)) * realizedDemand p y - c_m * x + δ * q := by rfl

/-- Continuity of `profitPiece2 p c_m c δ x q` in market size `y`. -/
@[fun_prop]
theorem continuous_profitPiece2 (p c_m c δ x q : ℝ) :
    Continuous (profitPiece2 p c_m c δ x q) := by
  rw [profitPiece2_def]; fun_prop

/-- Third affine profit branch `(p - (c + δ) - c_m) * x + δ * q`, corresponding to high realized
demand (`x < realizedDemand p y`) exhausting all procured fabric `x`. -/
def profitPiece3 (p c_m c δ x q : ℝ) : ℝ := (p - (c + δ) - c_m) * x + δ * q

/-- Unapplied definitional equation for `profitPiece3`. -/
theorem profitPiece3_def (p c_m c δ x : ℝ) :
    profitPiece3 p c_m c δ x = fun q ↦ (p - (c + δ) - c_m) * x + δ * q := by rfl

/-- Evaluation formula for `profitPiece3`. -/
theorem profitPiece3_apply (p c_m c δ x q : ℝ) :
    profitPiece3 p c_m c δ x q = (p - (c + δ) - c_m) * x + δ * q := by rfl

/-- Pointwise minimum `min piece₁ (min piece₂ piece₃)` of the three affine profit branches. -/
def profitMin3 (p c_m c δ x q y : ℝ) : ℝ :=
  min (profitPiece1 p c_m c x q y) (min (profitPiece2 p c_m c δ x q y) (profitPiece3 p c_m c δ x q))

/-- Unapplied definitional equation for `profitMin3`. -/
theorem profitMin3_def (p c_m c δ x q : ℝ) :
    profitMin3 p c_m c δ x q =
      fun y ↦ min (profitPiece1 p c_m c x q y)
        (min (profitPiece2 p c_m c δ x q y) (profitPiece3 p c_m c δ x q)) := by rfl

/-- Evaluation formula for `profitMin3`. -/
theorem profitMin3_apply (p c_m c δ x q y : ℝ) :
    profitMin3 p c_m c δ x q y =
      min (profitPiece1 p c_m c x q y)
        (min (profitPiece2 p c_m c δ x q y) (profitPiece3 p c_m c δ x q)) := by rfl

/-- Continuity of `profitMin3 p c_m c δ x q` in market size `y`. -/
@[fun_prop]
theorem continuous_profitMin3 (p c_m c δ x q : ℝ) : Continuous (profitMin3 p c_m c δ x q) := by
  rw [profitMin3_def]; fun_prop

/-! ### 2. DRO Expectations, Ambiguity Balls, Policy Domains, and Reduced Objectives -/

/-- Expected profit `∫ y, profitFun p c_m c δ x q y ∂Q` under a market-size measure `Q`. -/
noncomputable def expectedProfit (p c_m c δ x q : ℝ) (Q : MeasureTheory.Measure ℝ) : ℝ :=
  ∫ y, profitFun p c_m c δ x q y ∂Q

/-- Unapplied definitional equation for `expectedProfit`. -/
theorem expectedProfit_def (p c_m c δ x q : ℝ) :
    expectedProfit p c_m c δ x q = fun Q ↦ ∫ y, profitFun p c_m c δ x q y ∂Q := by
  rfl

/-- Evaluation formula for `expectedProfit`. -/
theorem expectedProfit_apply (p c_m c δ x q : ℝ) (Q : MeasureTheory.Measure ℝ) :
    expectedProfit p c_m c δ x q Q = ∫ y, profitFun p c_m c δ x q y ∂Q := by
  rfl

/-- Worst-case expected profit `sInf ((expectedProfit p c_m c δ x q) '' P)` over an ambiguity set
`P` of probability measures on `ℝ`. -/
noncomputable def worstCaseProfit (p c_m c δ : ℝ) (P : Set (MeasureTheory.Measure ℝ))
    (x q : ℝ) : ℝ :=
  sInf ((fun Q : MeasureTheory.Measure ℝ ↦ expectedProfit p c_m c δ x q Q) '' P)

/-- Unapplied definitional equation for `worstCaseProfit`. -/
theorem worstCaseProfit_def (p c_m c δ : ℝ) (P : Set (MeasureTheory.Measure ℝ)) (x : ℝ) :
    worstCaseProfit p c_m c δ P x =
      fun q ↦ sInf ((fun Q : MeasureTheory.Measure ℝ ↦ expectedProfit p c_m c δ x q Q) '' P) := by
  rfl

/-- Evaluation formula for `worstCaseProfit`. -/
theorem worstCaseProfit_apply (p c_m c δ : ℝ) (P : Set (MeasureTheory.Measure ℝ)) (x q : ℝ) :
    worstCaseProfit p c_m c δ P x q =
      sInf ((fun Q : MeasureTheory.Measure ℝ ↦ expectedProfit p c_m c δ x q Q) '' P) := by
  rfl

/-- Type-2 Wasserstein ambiguity ball of radius `ε` supported on `Set.Icc yl yu` around the
empirical distribution `MeasureTheory.uniformProbMeasure yHat` of `N` market-size samples. -/
noncomputable def wassersteinBall2 {N : ℕ} (yl yu : ℝ) (yHat : Fin N → ℝ) (ε : ℝ) :
    Set (MeasureTheory.Measure ℝ) :=
  ChanceConstrained.wassersteinAmbiguityBall 2 (Set.Icc yl yu)
    (MeasureTheory.uniformProbMeasure yHat) ε

/-- Definitional equation for `wassersteinBall2`. -/
theorem wassersteinBall2_def {N : ℕ} (yl yu : ℝ) (yHat : Fin N → ℝ) (ε : ℝ) :
    wassersteinBall2 yl yu yHat ε =
      ChanceConstrained.wassersteinAmbiguityBall 2 (Set.Icc yl yu)
        (MeasureTheory.uniformProbMeasure yHat) ε := by
  rfl

/-- Membership characterization for `wassersteinBall2`. -/
@[simp, grind =]
theorem mem_wassersteinBall2_iff {N : ℕ} {yl yu : ℝ} {yHat : Fin N → ℝ} {ε : ℝ}
    {Q : MeasureTheory.Measure ℝ} :
    Q ∈ wassersteinBall2 yl yu yHat ε ↔
      MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0 ∧
        TauCeti.wassersteinEDist 2 Q (MeasureTheory.uniformProbMeasure yHat) ≤
          ENNReal.ofReal ε :=
  ChanceConstrained.mem_wassersteinAmbiguityBall_iff

/-- Compact triangular policy domain `{(x, q) | x ∈ [yl, yu] ∧ q ∈ [yl, yu] ∧ q ≤ x}`. -/
def intervalPolicySet (yl yu : ℝ) : Set (ℝ × ℝ) :=
  {xq | xq.1 ∈ Set.Icc yl yu ∧ xq.2 ∈ Set.Icc yl yu ∧ xq.2 ≤ xq.1}

/-- Definitional equation for `intervalPolicySet`. -/
theorem intervalPolicySet_def (yl yu : ℝ) :
    intervalPolicySet yl yu =
      {xq | xq.1 ∈ Set.Icc yl yu ∧ xq.2 ∈ Set.Icc yl yu ∧ xq.2 ≤ xq.1} := by
  rfl

/-- Membership characterization for `intervalPolicySet`. -/
@[simp, grind =]
theorem mem_intervalPolicySet_iff {yl yu : ℝ} {xq : ℝ × ℝ} :
    xq ∈ intervalPolicySet yl yu ↔
      xq.1 ∈ Set.Icc yl yu ∧ xq.2 ∈ Set.Icc yl yu ∧ xq.2 ≤ xq.1 := by
  rfl

/-- For `yl ≤ yu`, `intervalPolicySet yl yu` is nonempty (witnessed by `(yl, yl)`). -/
theorem intervalPolicySet_nonempty {yl yu : ℝ} (hy : yl ≤ yu) :
    (intervalPolicySet yl yu).Nonempty :=
  ⟨(yl, yl), ⟨le_rfl, hy⟩, ⟨le_rfl, hy⟩, le_rfl⟩

/-- Demand-scaled triangular policy domain `intervalPolicySet (realizedDemand p yl)
(realizedDemand p yu)`. -/
def demandPolicySet (p yl yu : ℝ) : Set (ℝ × ℝ) :=
  intervalPolicySet (realizedDemand p yl) (realizedDemand p yu)

/-- Definitional equation for `demandPolicySet`. -/
theorem demandPolicySet_def (p yl yu : ℝ) :
    demandPolicySet p yl yu =
      intervalPolicySet (realizedDemand p yl) (realizedDemand p yu) := by
  rfl

/-- Membership characterization for `demandPolicySet`. -/
@[simp, grind =]
theorem mem_demandPolicySet_iff {p yl yu : ℝ} {xq : ℝ × ℝ} :
    xq ∈ demandPolicySet p yl yu ↔
      xq.1 ∈ Set.Icc (realizedDemand p yl) (realizedDemand p yu) ∧
        xq.2 ∈ Set.Icc (realizedDemand p yl) (realizedDemand p yu) ∧ xq.2 ≤ xq.1 := by
  rfl

/-- Finite discrete candidate policy set `{(x, q) | x, q ∈ {d_yl, d_μ, d_yu} ∧ q ≤ x}` for the
mean–MAD quick-response problem. -/
def meanMADCandidateSet (p yl μ yu : ℝ) : Set (ℝ × ℝ) :=
  {xq | xq.1 ∈ ({realizedDemand p yl, realizedDemand p μ, realizedDemand p yu} : Set ℝ) ∧
    xq.2 ∈ ({realizedDemand p yl, realizedDemand p μ, realizedDemand p yu} : Set ℝ) ∧
    xq.2 ≤ xq.1}

/-- Definitional equation for `meanMADCandidateSet`. -/
theorem meanMADCandidateSet_def (p yl μ yu : ℝ) :
    meanMADCandidateSet p yl μ yu =
      {xq | xq.1 ∈ ({realizedDemand p yl, realizedDemand p μ, realizedDemand p yu} : Set ℝ) ∧
        xq.2 ∈ ({realizedDemand p yl, realizedDemand p μ, realizedDemand p yu} : Set ℝ) ∧
        xq.2 ≤ xq.1} := by
  rfl

/-- Membership characterization for `meanMADCandidateSet`. -/
@[simp, grind =]
theorem mem_meanMADCandidateSet_iff {p yl μ yu : ℝ} {xq : ℝ × ℝ} :
    xq ∈ meanMADCandidateSet p yl μ yu ↔
      (xq.1 = realizedDemand p yl ∨ xq.1 = realizedDemand p μ ∨ xq.1 = realizedDemand p yu) ∧
        (xq.2 = realizedDemand p yl ∨ xq.2 = realizedDemand p μ ∨ xq.2 = realizedDemand p yu) ∧
        xq.2 ≤ xq.1 := by
  simp [meanMADCandidateSet_def]

/-- When `p ≤ 1`, `yl ≤ μ`, and `μ ≤ yu`, `meanMADCandidateSet p yl μ yu` coincides with the six
ordered demand pairs `{(d_yl, d_yl), (d_μ, d_yl), (d_μ, d_μ), (d_yu, d_yl), (d_yu, d_μ),
(d_yu, d_yu)}`. -/
theorem meanMADCandidateSet_eq_six {p yl μ yu : ℝ}
    (hp : p ≤ 1) (hylμ : yl ≤ μ) (hμyu : μ ≤ yu) :
    meanMADCandidateSet p yl μ yu =
      {(realizedDemand p yl, realizedDemand p yl),
       (realizedDemand p μ, realizedDemand p yl),
       (realizedDemand p μ, realizedDemand p μ),
       (realizedDemand p yu, realizedDemand p yl),
       (realizedDemand p yu, realizedDemand p μ),
       (realizedDemand p yu, realizedDemand p yu)} := by
  have hd₁ : realizedDemand p yl ≤ realizedDemand p μ := realizedDemand_mono hp hylμ
  have hd₂ : realizedDemand p μ ≤ realizedDemand p yu := realizedDemand_mono hp hμyu
  ext ⟨x, q⟩
  simp only [mem_meanMADCandidateSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl, hqx⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, le_antisymm hqx hd₁⟩
    · exact Or.inl ⟨rfl, le_antisymm hqx (hd₁.trans hd₂)⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, le_antisymm hqx hd₂⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl, le_rfl⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl, hd₁⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), le_rfl⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl, hd₁.trans hd₂⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hd₂⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), le_rfl⟩

/-- When `p ≤ 1`, `yl ≤ μ`, and `μ ≤ yu`, every candidate pair in `meanMADCandidateSet p yl μ yu`
belongs to `demandPolicySet p yl yu`. -/
theorem meanMADCandidateSet_subset_demandPolicySet {p yl μ yu : ℝ}
    (hp : p ≤ 1) (hylμ : yl ≤ μ) (hμyu : μ ≤ yu) :
    meanMADCandidateSet p yl μ yu ⊆ demandPolicySet p yl yu := by
  have hd₁ : realizedDemand p yl ≤ realizedDemand p μ := realizedDemand_mono hp hylμ
  have hd₂ : realizedDemand p μ ≤ realizedDemand p yu := realizedDemand_mono hp hμyu
  rintro ⟨x, q⟩ hxq
  rw [mem_meanMADCandidateSet_iff] at hxq
  rw [mem_demandPolicySet_iff]
  rcases hxq with ⟨hx, hq, hqx⟩
  refine ⟨?_, ?_, hqx⟩
  · rcases hx with rfl | rfl | rfl
    · exact ⟨le_rfl, hd₁.trans hd₂⟩
    · exact ⟨hd₁, hd₂⟩
    · exact ⟨hd₁.trans hd₂, le_rfl⟩
  · rcases hq with rfl | rfl | rfl
    · exact ⟨le_rfl, hd₁.trans hd₂⟩
    · exact ⟨hd₁, hd₂⟩
    · exact ⟨hd₁.trans hd₂, le_rfl⟩

/-- Reduced three-point mean–MAD expected profit objective
`w_yl * profitPiece1 p c_m c x q yl + w_μ * profitFun p c_m c δ x q μ + w_yu * profitPiece3
p c_m c δ x q` with Ben–Tal–Hochman weights `Optimization.meanMADWeights yl yu μ σ`. -/
noncomputable def meanMADObj (p c_m c δ yl μ yu σ x q : ℝ) : ℝ :=
  Optimization.meanMADWeights yl yu μ σ 0 * profitPiece1 p c_m c x q yl +
    Optimization.meanMADWeights yl yu μ σ 1 * profitFun p c_m c δ x q μ +
    Optimization.meanMADWeights yl yu μ σ 2 * profitPiece3 p c_m c δ x q

/-- Unapplied definitional equation for `meanMADObj`. -/
theorem meanMADObj_def (p c_m c δ yl μ yu σ x : ℝ) :
    meanMADObj p c_m c δ yl μ yu σ x =
      fun q ↦ Optimization.meanMADWeights yl yu μ σ 0 * profitPiece1 p c_m c x q yl +
        Optimization.meanMADWeights yl yu μ σ 1 * profitFun p c_m c δ x q μ +
        Optimization.meanMADWeights yl yu μ σ 2 * profitPiece3 p c_m c δ x q := by rfl

/-- Evaluation formula for `meanMADObj`. -/
theorem meanMADObj_apply (p c_m c δ yl μ yu σ x q : ℝ) :
    meanMADObj p c_m c δ yl μ yu σ x q =
      Optimization.meanMADWeights yl yu μ σ 0 * profitPiece1 p c_m c x q yl +
        Optimization.meanMADWeights yl yu μ σ 1 * profitFun p c_m c δ x q μ +
        Optimization.meanMADWeights yl yu μ σ 2 * profitPiece3 p c_m c δ x q := by rfl

/-! ### 3. Waste-to-Consumption (WTC) Ratio and Surrogate Loss -/

/-- Unsold finished goods `max (q - realizedDemand p y) 0` discarded at the end of stage 2. -/
def unsoldGoods (p q y : ℝ) : ℝ := max (q - realizedDemand p y) 0

/-- Unapplied definitional equation for `unsoldGoods`. -/
theorem unsoldGoods_def (p q : ℝ) :
    unsoldGoods p q = fun y ↦ max (q - realizedDemand p y) 0 := by rfl

/-- Evaluation formula for `unsoldGoods`. -/
theorem unsoldGoods_apply (p q y : ℝ) :
    unsoldGoods p q y = max (q - realizedDemand p y) 0 := by rfl

/-- Unsold finished goods are always nonnegative. -/
theorem unsoldGoods_nonneg (p q y : ℝ) : 0 ≤ unsoldGoods p q y := le_max_right _ _

/-- Continuity of `unsoldGoods p q` in market size `y`. -/
@[fun_prop]
theorem continuous_unsoldGoods (p q : ℝ) : Continuous (unsoldGoods p q) := by
  rw [unsoldGoods_def]; fun_prop

/-- Unused stage-1 fabric inventory `max (x - q - quickResponseQty p x q y) 0` remaining after
stage-2 quick-response production. -/
def unusedFabric (p x q y : ℝ) : ℝ := max (x - q - quickResponseQty p x q y) 0

/-- Unapplied definitional equation for `unusedFabric`. -/
theorem unusedFabric_def (p x q : ℝ) :
    unusedFabric p x q = fun y ↦ max (x - q - quickResponseQty p x q y) 0 := by rfl

/-- Evaluation formula for `unusedFabric`. -/
theorem unusedFabric_apply (p x q y : ℝ) :
    unusedFabric p x q y = max (x - q - quickResponseQty p x q y) 0 := by rfl

/-- Unused fabric inventory is always nonnegative. -/
theorem unusedFabric_nonneg (p x q y : ℝ) : 0 ≤ unusedFabric p x q y := le_max_right _ _

/-- Continuity of `unusedFabric p x q` in market size `y`. -/
@[fun_prop]
theorem continuous_unusedFabric (p x q : ℝ) : Continuous (unusedFabric p x q) := by
  rw [unusedFabric_def]; fun_prop

/-- Expected waste-to-consumption (WTC) ratio
`((∫ unsoldGoods ∂Q) + (∫ unusedFabric ∂Q)) / (∫ fulfilledDemand ∂Q)` under a market-size
measure `Q`. -/
noncomputable def wtcRatio (p x q : ℝ) (Q : MeasureTheory.Measure ℝ) : ℝ :=
  ((∫ y, unsoldGoods p q y ∂Q) + ∫ y, unusedFabric p x q y ∂Q) /
    ∫ y, fulfilledDemand p x q y ∂Q

/-- Unapplied definitional equation for `wtcRatio`. -/
theorem wtcRatio_def (p x q : ℝ) :
    wtcRatio p x q =
      fun Q ↦ ((∫ y, unsoldGoods p q y ∂Q) + ∫ y, unusedFabric p x q y ∂Q) /
        ∫ y, fulfilledDemand p x q y ∂Q := by rfl

/-- Evaluation formula for `wtcRatio`. -/
theorem wtcRatio_apply (p x q : ℝ) (Q : MeasureTheory.Measure ℝ) :
    wtcRatio p x q Q =
      ((∫ y, unsoldGoods p q y ∂Q) + ∫ y, unusedFabric p x q y ∂Q) /
        ∫ y, fulfilledDemand p x q y ∂Q := by rfl

/-- Convex piecewise-affine WTC surrogate loss `max (x - (1 + τ) * realizedDemand p y) (-τ * x)`
for waste-to-consumption threshold `τ`. -/
def wtcLoss (p τ x y : ℝ) : ℝ := max (x - (1 + τ) * realizedDemand p y) (-τ * x)

/-- Unapplied definitional equation for `wtcLoss`. -/
theorem wtcLoss_def (p τ x : ℝ) :
    wtcLoss p τ x = fun y ↦ max (x - (1 + τ) * realizedDemand p y) (-τ * x) := by rfl

/-- Evaluation formula for `wtcLoss`. -/
theorem wtcLoss_apply (p τ x y : ℝ) :
    wtcLoss p τ x y = max (x - (1 + τ) * realizedDemand p y) (-τ * x) := by rfl

/-- Continuity of `wtcLoss p τ x` in market size `y`. -/
@[fun_prop]
theorem continuous_wtcLoss (p τ x : ℝ) : Continuous (wtcLoss p τ x) := by
  rw [wtcLoss_def]; fun_prop

/-- Reduced three-point mean–MAD WTC constraint left-hand side
`w_yl * (x - (1 + τ) * d_yl) + w_μ * max (x - (1 + τ) * d_μ) (-τ * x) - w_yu * τ * x`. -/
noncomputable def meanMADWTCLhs (p τ yl μ yu σ x : ℝ) : ℝ :=
  Optimization.meanMADWeights yl yu μ σ 0 * (x - (1 + τ) * realizedDemand p yl) +
    Optimization.meanMADWeights yl yu μ σ 1 *
      max (x - (1 + τ) * realizedDemand p μ) (-τ * x) -
    Optimization.meanMADWeights yl yu μ σ 2 * τ * x

/-- Unapplied definitional equation for `meanMADWTCLhs`. -/
theorem meanMADWTCLhs_def (p τ yl μ yu σ : ℝ) :
    meanMADWTCLhs p τ yl μ yu σ =
      fun x ↦ Optimization.meanMADWeights yl yu μ σ 0 * (x - (1 + τ) * realizedDemand p yl) +
        Optimization.meanMADWeights yl yu μ σ 1 *
          max (x - (1 + τ) * realizedDemand p μ) (-τ * x) -
        Optimization.meanMADWeights yl yu μ σ 2 * τ * x := by rfl

/-- Evaluation formula for `meanMADWTCLhs`. -/
theorem meanMADWTCLhs_apply (p τ yl μ yu σ x : ℝ) :
    meanMADWTCLhs p τ yl μ yu σ x =
      Optimization.meanMADWeights yl yu μ σ 0 * (x - (1 + τ) * realizedDemand p yl) +
        Optimization.meanMADWeights yl yu μ σ 1 *
          max (x - (1 + τ) * realizedDemand p μ) (-τ * x) -
        Optimization.meanMADWeights yl yu μ σ 2 * τ * x := by rfl

/-! ### 4. Second-Order Cone Carrier Bridge and 1D Quadratic-Interval Conic Duality -/

/-- Three-dimensional Lorentz cone vector `(t, (a, b))` in
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def socPoint2 (t a b : ℝ) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (t, WithLp.toLp 2 ![a, b])

/-- Unapplied definitional equation for `socPoint2`. -/
theorem socPoint2_def (t a : ℝ) :
    socPoint2 t a = fun b ↦ WithLp.toLp 2 (t, WithLp.toLp 2 ![a, b]) := by rfl

/-- Evaluation formula for `socPoint2`. -/
theorem socPoint2_apply (t a b : ℝ) :
    socPoint2 t a b = WithLp.toLp 2 (t, WithLp.toLp 2 ![a, b]) := by rfl

/-- Scalar coordinate of `socPoint2 t a b`. -/
@[simp, grind =]
theorem socPoint2_fst (t a b : ℝ) : (socPoint2 t a b).fst = t := by rfl

/-- Planar vector coordinate of `socPoint2 t a b`. -/
@[simp, grind =]
theorem socPoint2_snd (t a b : ℝ) : (socPoint2 t a b).snd = WithLp.toLp 2 ![a, b] := by rfl

/-- Membership of `socPoint2 t a b` in `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`
holds if and only if the Euclidean norm of `(a, b)` is at most `t`. -/
theorem mem_secondOrderCone_socPoint2_iff (t a b : ℝ) :
    socPoint2 t a b ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ t := by simp

/-- Euclidean norm formula `‖![a, b]‖₂ = √(a² + b²)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_fin2_eq_sqrt (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Hyperbolic-to-Lorentz cone equivalence: for `0 ≤ lam` and `0 ≤ c`, `(c + lam, (a, c - lam))`
lies in `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` if and only if
`a ^ 2 ≤ 4 * lam * c`. -/
theorem mem_secondOrderCone_socPoint2_iff_sq {a c lam : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) :
    socPoint2 (c + lam) a (c - lam) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      a ^ 2 ≤ 4 * lam * c := by
  rw [mem_secondOrderCone_socPoint2_iff, norm_fin2_eq_sqrt, Real.sqrt_le_iff]
  exact ⟨fun ⟨_, hsq⟩ ↦ by linarith, fun hsq ↦ ⟨by linarith, by linarith⟩⟩

private lemma quad_nonneg_of_sq_le {lam a c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (hdisc : a ^ 2 ≤ 4 * lam * c) (z : ℝ) :
    0 ≤ lam * z ^ 2 + a * z + c := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have ha0 : a = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg a))
    simp [ha0, hc]
  · have hmul : 0 ≤ 4 * lam * (lam * z ^ 2 + a * z + c) := by
      nlinarith [sq_nonneg (2 * lam * z + a)]
    nlinarith

/-- One-dimensional convex quadratic-interval infimum duality over `Set.Icc yl yu`: for `yl ≤ yu`
and `0 ≤ lam`, `γi` bounds `slope * z + constPart + lam * (z - yi) ^ 2` from below on `[yl, yu]`
if and only if there exist nonnegative dual multipliers `θ, η ≥ 0` satisfying the associated
second-order cone and nonnegativity constraints. -/
theorem le_csInf_quad_Icc_iff_soc {yl yu slope constPart yi γi lam : ℝ}
    (hy : yl ≤ yu) (hlam : 0 ≤ lam) :
    γi ≤ sInf ((fun z : ℝ ↦ slope * z + constPart + lam * (z - yi) ^ 2) '' Set.Icc yl yu) ↔
      ∃ θ ≥ 0, ∃ η ≥ 0,
        socPoint2 (lam * yi ^ 2 + constPart + θ * yl - η * yu - γi + lam)
          (slope - θ + η - 2 * lam * yi)
          (lam * yi ^ 2 + constPart + θ * yl - η * yu - γi - lam) ∈
            ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        0 ≤ lam * yi ^ 2 + constPart + θ * yl - η * yu - γi := by
  let f : ℝ → ℝ := fun z ↦ slope * z + constPart + lam * (z - yi) ^ 2
  have hne : (f '' Set.Icc yl yu).Nonempty := (Set.nonempty_Icc.mpr hy).image f
  have hbdd : BddBelow (f '' Set.Icc yl yu) :=
    (isCompact_Icc.image (by fun_prop : Continuous f)).bddBelow
  rw [le_csInf_iff hbdd hne]
  constructor
  · intro hforall
    have hz : ∀ z ∈ Set.Icc yl yu, γi ≤ slope * z + constPart + lam * (z - yi) ^ 2 :=
      fun z hz_mem ↦ hforall _ ⟨z, hz_mem, rfl⟩
    by_cases hleft : 0 ≤ slope + 2 * lam * (yl - yi)
    · refine ⟨slope + 2 * lam * (yl - yi), hleft, 0, le_rfl, ?_⟩
      have hyl := hz yl ⟨le_rfl, hy⟩
      have hc : 0 ≤ lam * yi ^ 2 + constPart +
          (slope + 2 * lam * (yl - yi)) * yl - 0 * yu - γi := by
        nlinarith [sq_nonneg yl]
      refine ⟨(mem_secondOrderCone_socPoint2_iff_sq hlam hc).mpr ?_, hc⟩
      nlinarith
    · by_cases hright : slope + 2 * lam * (yu - yi) ≤ 0
      · refine ⟨0, le_rfl, -(slope + 2 * lam * (yu - yi)), by linarith, ?_⟩
        have hyu := hz yu ⟨hy, le_rfl⟩
        have hc : 0 ≤ lam * yi ^ 2 + constPart + 0 * yl -
            (-(slope + 2 * lam * (yu - yi))) * yu - γi := by
          nlinarith [sq_nonneg yu]
        refine ⟨(mem_secondOrderCone_socPoint2_iff_sq hlam hc).mpr ?_, hc⟩
        nlinarith
      · push Not at hleft hright
        have hlam_pos : 0 < lam := by nlinarith
        let z₀ : ℝ := yi - slope / (2 * lam)
        have h2lam_ne : 2 * lam ≠ 0 := by positivity
        have hz₀_mem : z₀ ∈ Set.Icc yl yu := by
          refine ⟨?_, ?_⟩
          · have h1 : (z₀ - yl) * (2 * lam) = -(slope + 2 * lam * (yl - yi)) := by
              dsimp only [z₀]; field_simp; ring
            nlinarith
          · have h2 : (yu - z₀) * (2 * lam) = slope + 2 * lam * (yu - yi) := by
              dsimp only [z₀]; field_simp; ring
            nlinarith
        have hz₀ := hz z₀ hz₀_mem
        have hdisc_ident :
            4 * lam * (lam * yi ^ 2 + constPart + 0 * yl - 0 * yu - γi) -
              (slope - 0 + 0 - 2 * lam * yi) ^ 2 =
            4 * lam * (slope * z₀ + constPart + lam * (z₀ - yi) ^ 2 - γi) := by
          dsimp only [z₀]; field_simp; ring
        have hdisc : (slope - 0 + 0 - 2 * lam * yi) ^ 2 ≤
            4 * lam * (lam * yi ^ 2 + constPart + 0 * yl - 0 * yu - γi) := by
          nlinarith
        have hc : 0 ≤ lam * yi ^ 2 + constPart + 0 * yl - 0 * yu - γi := by
          nlinarith [sq_nonneg (slope - 0 + 0 - 2 * lam * yi)]
        exact ⟨0, le_rfl, 0, le_rfl,
          (mem_secondOrderCone_socPoint2_iff_sq hlam hc).mpr hdisc, hc⟩
  · rintro ⟨θ, hθ, η, hη, hsoc, hc⟩ _ ⟨z, ⟨hyl_z, hz_yu⟩, rfl⟩
    have hdisc := (mem_secondOrderCone_socPoint2_iff_sq hlam hc).mp hsoc
    have hquad := quad_nonneg_of_sq_le hlam hc hdisc z
    have hθz : 0 ≤ θ * (z - yl) := mul_nonneg hθ (sub_nonneg.mpr hyl_z)
    have hηz : 0 ≤ η * (yu - z) := mul_nonneg hη (sub_nonneg.mpr hz_yu)
    dsimp only [f]
    linarith [show lam * z ^ 2 + (slope - θ + η - 2 * lam * yi) * z +
        (lam * yi ^ 2 + constPart + θ * yl - η * yu - γi) =
      slope * z + constPart + lam * (z - yi) ^ 2 - γi - θ * (z - yl) - η * (yu - z) by ring]

/-- Companion one-dimensional concave quadratic-interval supremum duality over `Set.Icc yl yu`:
for `yl ≤ yu` and `0 ≤ α`, `constPart - slope * z - α * (z - yi) ^ 2 ≤ κi` throughout `[yl, yu]`
if and only if there exist nonnegative dual multipliers `β, ζ ≥ 0` satisfying the associated
second-order cone and nonnegativity constraints. -/
theorem csSup_affine_sub_quad_Icc_le_iff_soc {yl yu slope constPart yi κi α : ℝ}
    (hy : yl ≤ yu) (hα : 0 ≤ α) :
    sSup ((fun z : ℝ ↦ constPart - slope * z - α * (z - yi) ^ 2) '' Set.Icc yl yu) ≤ κi ↔
      ∃ β ≥ 0, ∃ ζ ≥ 0,
        socPoint2 (α * yi ^ 2 - constPart + β * yl - ζ * yu + κi + α)
          (slope - β + ζ - 2 * α * yi)
          (α * yi ^ 2 - constPart + β * yl - ζ * yu + κi - α) ∈
            ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        0 ≤ α * yi ^ 2 - constPart + β * yl - ζ * yu + κi := by
  let g : ℝ → ℝ := fun z ↦ constPart - slope * z - α * (z - yi) ^ 2
  let f : ℝ → ℝ := fun z ↦ slope * z + (-constPart) + α * (z - yi) ^ 2
  have hne_g : (g '' Set.Icc yl yu).Nonempty := (Set.nonempty_Icc.mpr hy).image g
  have hbdd_g : BddAbove (g '' Set.Icc yl yu) :=
    (isCompact_Icc.image (by fun_prop : Continuous g)).bddAbove
  have hne_f : (f '' Set.Icc yl yu).Nonempty := (Set.nonempty_Icc.mpr hy).image f
  have hbdd_f : BddBelow (f '' Set.Icc yl yu) :=
    (isCompact_Icc.image (by fun_prop : Continuous f)).bddBelow
  have hbridge : sSup (g '' Set.Icc yl yu) ≤ κi ↔ -κi ≤ sInf (f '' Set.Icc yl yu) := by
    rw [csSup_le_iff hbdd_g hne_g, le_csInf_iff hbdd_f hne_f]
    constructor
    · rintro hg _ ⟨z, hz, rfl⟩
      have hgz := hg _ ⟨z, hz, rfl⟩
      dsimp only [f, g] at hgz ⊢; linarith
    · rintro hf _ ⟨z, hz, rfl⟩
      have hfz := hf _ ⟨z, hz, rfl⟩
      dsimp only [f, g] at hfz ⊢; linarith
  rw [hbridge, le_csInf_quad_Icc_iff_soc hy hα]
  refine exists_congr fun β ↦ and_congr_right fun _ ↦ exists_congr fun ζ ↦
    and_congr_right fun _ ↦ ?_
  have heq₁ : α * yi ^ 2 + -constPart + β * yl - ζ * yu - -κi + α =
      α * yi ^ 2 - constPart + β * yl - ζ * yu + κi + α := by ring
  have heq₂ : α * yi ^ 2 + -constPart + β * yl - ζ * yu - -κi - α =
      α * yi ^ 2 - constPart + β * yl - ζ * yu + κi - α := by ring
  have heq₃ : α * yi ^ 2 + -constPart + β * yl - ζ * yu - -κi =
      α * yi ^ 2 - constPart + β * yl - ζ * yu + κi := by ring
  rw [heq₁, heq₂, heq₃]

/-- Dual SOCP objective `-ε ^ 2 * lam + (N : ℝ)⁻¹ * ∑ i : Fin N, γ i` for the empirical type-2
Wasserstein quick-response problem. -/
noncomputable def wassersteinSOCPObj {N : ℕ} (ε lam : ℝ) (γ : Fin N → ℝ) : ℝ :=
  -ε ^ 2 * lam + (N : ℝ)⁻¹ * ∑ i : Fin N, γ i

/-- Unapplied definitional equation for `wassersteinSOCPObj`. -/
theorem wassersteinSOCPObj_def {N : ℕ} (ε lam : ℝ) :
    wassersteinSOCPObj ε lam =
      fun γ : Fin N → ℝ ↦ -ε ^ 2 * lam + (N : ℝ)⁻¹ * ∑ i : Fin N, γ i := by rfl

/-- Evaluation formula for `wassersteinSOCPObj`. -/
theorem wassersteinSOCPObj_apply {N : ℕ} (ε lam : ℝ) (γ : Fin N → ℝ) :
    wassersteinSOCPObj ε lam γ = -ε ^ 2 * lam + (N : ℝ)⁻¹ * ∑ i : Fin N, γ i := by rfl

/-- Dual second-order cone and linear epigraphical constraints for the empirical type-2
Wasserstein quick-response profit maximization problem at stage-1 policy `(x, q)`. -/
def wassersteinSOCPConstraints {N : ℕ} (p c_m c δ yl yu : ℝ) (yHat : Fin N → ℝ)
    (x q lam : ℝ) (γ θ η φ ψ : Fin N → ℝ) : Prop :=
  0 ≤ lam ∧
    (∀ i, 0 ≤ θ i) ∧
    (∀ i, 0 ≤ η i) ∧
    (∀ i, 0 ≤ φ i) ∧
    (∀ i, 0 ≤ ψ i) ∧
    (∀ i, socPoint2 (lam * yHat i ^ 2 - c_m * x - c * q + θ i * yl - η i * yu - γ i + lam)
      (p * (1 - p) - θ i + η i - 2 * lam * yHat i)
      (lam * yHat i ^ 2 - c_m * x - c * q + θ i * yl - η i * yu - γ i - lam) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, 0 ≤ lam * yHat i ^ 2 - c_m * x - c * q + θ i * yl - η i * yu - γ i) ∧
    (∀ i, socPoint2 (lam * yHat i ^ 2 - c_m * x + δ * q + φ i * yl - ψ i * yu - γ i + lam)
      ((p - (c + δ)) * (1 - p) - φ i + ψ i - 2 * lam * yHat i)
      (lam * yHat i ^ 2 - c_m * x + δ * q + φ i * yl - ψ i * yu - γ i - lam) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, 0 ≤ lam * yHat i ^ 2 - c_m * x + δ * q + φ i * yl - ψ i * yu - γ i) ∧
    (∀ i, γ i ≤ profitPiece3 p c_m c δ x q)

/-- Definitional equation for `wassersteinSOCPConstraints`. -/
theorem wassersteinSOCPConstraints_def {N : ℕ} (p c_m c δ yl yu : ℝ) (yHat : Fin N → ℝ)
    (x q lam : ℝ) (γ θ η φ ψ : Fin N → ℝ) :
    wassersteinSOCPConstraints p c_m c δ yl yu yHat x q lam γ θ η φ ψ =
      (0 ≤ lam ∧
        (∀ i, 0 ≤ θ i) ∧
        (∀ i, 0 ≤ η i) ∧
        (∀ i, 0 ≤ φ i) ∧
        (∀ i, 0 ≤ ψ i) ∧
        (∀ i, socPoint2 (lam * yHat i ^ 2 - c_m * x - c * q + θ i * yl - η i * yu - γ i + lam)
          (p * (1 - p) - θ i + η i - 2 * lam * yHat i)
          (lam * yHat i ^ 2 - c_m * x - c * q + θ i * yl - η i * yu - γ i - lam) ∈
            ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, 0 ≤ lam * yHat i ^ 2 - c_m * x - c * q + θ i * yl - η i * yu - γ i) ∧
        (∀ i, socPoint2 (lam * yHat i ^ 2 - c_m * x + δ * q + φ i * yl - ψ i * yu - γ i + lam)
          ((p - (c + δ)) * (1 - p) - φ i + ψ i - 2 * lam * yHat i)
          (lam * yHat i ^ 2 - c_m * x + δ * q + φ i * yl - ψ i * yu - γ i - lam) ∈
            ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, 0 ≤ lam * yHat i ^ 2 - c_m * x + δ * q + φ i * yl - ψ i * yu - γ i) ∧
        (∀ i, γ i ≤ profitPiece3 p c_m c δ x q)) := by
  rfl

/-- Logical characterization of `wassersteinSOCPConstraints`. -/
@[simp, grind =]
theorem wassersteinSOCPConstraints_iff {N : ℕ} {p c_m c δ yl yu : ℝ} {yHat : Fin N → ℝ}
    {x q lam : ℝ} {γ θ η φ ψ : Fin N → ℝ} :
    wassersteinSOCPConstraints p c_m c δ yl yu yHat x q lam γ θ η φ ψ ↔
      0 ≤ lam ∧
        (∀ i, 0 ≤ θ i) ∧
        (∀ i, 0 ≤ η i) ∧
        (∀ i, 0 ≤ φ i) ∧
        (∀ i, 0 ≤ ψ i) ∧
        (∀ i, socPoint2 (lam * yHat i ^ 2 - c_m * x - c * q + θ i * yl - η i * yu - γ i + lam)
          (p * (1 - p) - θ i + η i - 2 * lam * yHat i)
          (lam * yHat i ^ 2 - c_m * x - c * q + θ i * yl - η i * yu - γ i - lam) ∈
            ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, 0 ≤ lam * yHat i ^ 2 - c_m * x - c * q + θ i * yl - η i * yu - γ i) ∧
        (∀ i, socPoint2 (lam * yHat i ^ 2 - c_m * x + δ * q + φ i * yl - ψ i * yu - γ i + lam)
          ((p - (c + δ)) * (1 - p) - φ i + ψ i - 2 * lam * yHat i)
          (lam * yHat i ^ 2 - c_m * x + δ * q + φ i * yl - ψ i * yu - γ i - lam) ∈
            ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, 0 ≤ lam * yHat i ^ 2 - c_m * x + δ * q + φ i * yl - ψ i * yu - γ i) ∧
        (∀ i, γ i ≤ profitPiece3 p c_m c δ x q) := by
  rfl

/-- Dual second-order cone and linear constraints for the empirical type-2 Wasserstein
waste-to-consumption (WTC) ratio constraint at stage-1 fabric procurement `x`. -/
def wassersteinWTCSOCPConstraints {N : ℕ} (p τ yl yu ε : ℝ) (yHat : Fin N → ℝ)
    (x α : ℝ) (κ β ζ : Fin N → ℝ) : Prop :=
  0 ≤ α ∧
    (∀ i, 0 ≤ β i) ∧
    (∀ i, 0 ≤ ζ i) ∧
    ε ^ 2 * α + (N : ℝ)⁻¹ * ∑ i : Fin N, κ i ≤ 0 ∧
    (∀ i, socPoint2 (α * yHat i ^ 2 - x + β i * yl - ζ i * yu + κ i + α)
      ((1 + τ) * (1 - p) - β i + ζ i - 2 * α * yHat i)
      (α * yHat i ^ 2 - x + β i * yl - ζ i * yu + κ i - α) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ i, 0 ≤ α * yHat i ^ 2 - x + β i * yl - ζ i * yu + κ i) ∧
    (∀ i, -τ * x ≤ κ i)

/-- Definitional equation for `wassersteinWTCSOCPConstraints`. -/
theorem wassersteinWTCSOCPConstraints_def {N : ℕ} (p τ yl yu ε : ℝ) (yHat : Fin N → ℝ)
    (x α : ℝ) (κ β ζ : Fin N → ℝ) :
    wassersteinWTCSOCPConstraints p τ yl yu ε yHat x α κ β ζ =
      (0 ≤ α ∧
        (∀ i, 0 ≤ β i) ∧
        (∀ i, 0 ≤ ζ i) ∧
        ε ^ 2 * α + (N : ℝ)⁻¹ * ∑ i : Fin N, κ i ≤ 0 ∧
        (∀ i, socPoint2 (α * yHat i ^ 2 - x + β i * yl - ζ i * yu + κ i + α)
          ((1 + τ) * (1 - p) - β i + ζ i - 2 * α * yHat i)
          (α * yHat i ^ 2 - x + β i * yl - ζ i * yu + κ i - α) ∈
            ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, 0 ≤ α * yHat i ^ 2 - x + β i * yl - ζ i * yu + κ i) ∧
        (∀ i, -τ * x ≤ κ i)) := by
  rfl

/-- Logical characterization of `wassersteinWTCSOCPConstraints`. -/
@[simp, grind =]
theorem wassersteinWTCSOCPConstraints_iff {N : ℕ} {p τ yl yu ε : ℝ} {yHat : Fin N → ℝ}
    {x α : ℝ} {κ β ζ : Fin N → ℝ} :
    wassersteinWTCSOCPConstraints p τ yl yu ε yHat x α κ β ζ ↔
      0 ≤ α ∧
        (∀ i, 0 ≤ β i) ∧
        (∀ i, 0 ≤ ζ i) ∧
        ε ^ 2 * α + (N : ℝ)⁻¹ * ∑ i : Fin N, κ i ≤ 0 ∧
        (∀ i, socPoint2 (α * yHat i ^ 2 - x + β i * yl - ζ i * yu + κ i + α)
          ((1 + τ) * (1 - p) - β i + ζ i - 2 * α * yHat i)
          (α * yHat i ^ 2 - x + β i * yl - ζ i * yu + κ i - α) ∈
            ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ i, 0 ≤ α * yHat i ^ 2 - x + β i * yl - ζ i * yu + κ i) ∧
        (∀ i, -τ * x ≤ κ i) := by
  rfl

end Papers.arxiv_2508_00541
