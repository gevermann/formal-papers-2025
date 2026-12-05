/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Sezik, Jacob Knight, Henry Alston,
   Connor Roberts, Thibault Bertrand, Gunnar Pruessner, Luca Cocconi, "Conditional splitting
   probabilities for hidden-state inference in drift-diffusive processes", arXiv:2508.07386,
   https://arxiv.org/abs/2508.07386, DOI: https://doi.org/10.1098/rspa.2025.0716. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.EuclideanExit
public import PaperLib.Probability.Diffusion.Generator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.ConditionalProbability

/-!
# Joint and Conditional Splitting Probability Formalism

This module formalizes the general formalism of Section 2 (`\label{s:formalism}`) of
Sezik, Knight, Alston, Roberts, Bertrand, Pruessner, and Cocconi,
*Conditional splitting probabilities for hidden-state inference in drift-diffusive processes*
(arXiv:2508.07386):

1. **Forward and backward Fokker--Planck operators (`\label{eq:forward_FP}`,
   `\label{eq:stat_kolm_back}`)**: the state-dependent forward drift-diffusion operators
   `forwardDriftDiffusionOpVar` / `forwardDriftDiffusionOp2D` (and constant-diffusivity
   specialization `forwardDriftDiffusionOp`), their exact $L^2$ integration-by-parts adjoint
   duality with `ProbabilityTheory.diffusionGenerator` / `backwardDriftDiffusionOp2D`, and the
   2D forward Fokker--Planck (`IsForwardFokkerPlanck2D`) and stationary Kolmogorov backward
   (`IsStationaryKolmogorovBackward2D`) equations with 2D adjoint duality.
2. **Exit boundaries and Dirichlet/Robin boundary conditions (`\label{eq:conditions}`,
   `\label{eq:permeable_bc}`, symmetric `-L/2` variant at `main.tex:266`)**: the exit boundary
   indicator `SplitSide`, absorbing Dirichlet conditions (`IsDirichletSplitBC`), partially
   permeable Robin conditions at `xMax` (`IsRobinSplitBC`) and `xMin` (`IsRobinLeftSplitBC`,
   related by reflection `isRobinLeftSplitBC_iff_isRobinSplitBC_reflect`), the fully permeable
   limit $\kappa \to \infty$, and the reflecting boundary limit $\kappa = 0$.
3. **Bayesian conditional splitting probabilities and exit normalization (`main.tex:149`,
   `\label{eq:cond_split_def1}`, `\label{eq:cond_split_def2}`)**: general exit normalization
   (`IsNormalizedJointSplit`, `probReal_exit_left_add_right`), measure-theoretic Bayes updating on
   exit events via `ProbabilityTheory.cond`, kernel/density pointwise and prior-averaged
   conditional splitting formulas (`marginalSplit`, `condSplitPointwise`, `condSplitPrior`),
   normalization, and the impermeable collapse $\Pi(y_{\mathrm{exit}} \mid x_{\mathrm{exit}}) =
   \Pi(y_{\mathrm{exit}})$.
4. **Brownian first-exit bridge**: almost-sure finiteness and frontier attainment of
   `MeasureTheory.firstExitTime` for 1D Brownian motion.

## Main declarations

* `Papers.«arxiv-2508.07386».SplitSide`, `Papers.«arxiv-2508.07386».SplitSide.other`,
  `Papers.«arxiv-2508.07386».SplitSide.sign`, `Papers.«arxiv-2508.07386».SplitSide.coord`.
* `Papers.«arxiv-2508.07386».forwardDriftDiffusionOpVar`,
  `Papers.«arxiv-2508.07386».forwardDriftDiffusionOp`,
  `Papers.«arxiv-2508.07386».forwardDriftDiffusionOp2D`,
  `Papers.«arxiv-2508.07386».backwardDriftDiffusionOp2D`,
  `Papers.«arxiv-2508.07386».IsForwardFokkerPlanck2D`,
  `Papers.«arxiv-2508.07386».IsStationaryKolmogorovBackward2D`,
  `Papers.«arxiv-2508.07386».integral_forwardDriftDiffusionOpVar_mul_eq`,
  `Papers.«arxiv-2508.07386».integral_forwardDriftDiffusionOp_mul_eq`,
  `Papers.«arxiv-2508.07386».integral_forward2D_eq_backward2D`.
* `Papers.«arxiv-2508.07386».IsDirichletSplitBC`, `Papers.«arxiv-2508.07386».IsRobinSplitBC`,
  `Papers.«arxiv-2508.07386».IsRobinLeftSplitBC`,
  `Papers.«arxiv-2508.07386».isRobinLeftSplitBC_iff_isRobinSplitBC_reflect`,
  `Papers.«arxiv-2508.07386».tendsto_isRobinSplitBC_dirichlet`,
  `Papers.«arxiv-2508.07386».tendsto_isRobinLeftSplitBC_dirichlet`,
  `Papers.«arxiv-2508.07386».isRobinSplitBC_zero_deriv_eq_zero`,
  `Papers.«arxiv-2508.07386».isRobinLeftSplitBC_zero_deriv_eq_zero`.
* `Papers.«arxiv-2508.07386».condExitProb`, `Papers.«arxiv-2508.07386».condExitProb_eq_div`,
  `Papers.«arxiv-2508.07386».condExitProb_univ_eq_one`,
  `Papers.«arxiv-2508.07386».condExitProb_eq_marginal_of_prob_one`,
  `Papers.«arxiv-2508.07386».probReal_exit_left_add_right`.
* `Papers.«arxiv-2508.07386».marginalSplit`, `Papers.«arxiv-2508.07386».IsNormalizedJointSplit`,
  `Papers.«arxiv-2508.07386».condSplitPointwise`, `Papers.«arxiv-2508.07386».condSplitPrior`,
  `Papers.«arxiv-2508.07386».integral_condSplitPointwise_eq_one`,
  `Papers.«arxiv-2508.07386».integral_condSplitPrior_eq_one`,
  `Papers.«arxiv-2508.07386».condSplitPrior_dirac_eq_condSplitPointwise`,
  `Papers.«arxiv-2508.07386».condSplitPrior_eq_of_marginal_ae_one`.
* `Papers.«arxiv-2508.07386».brownianIntervalProcess`,
  `Papers.«arxiv-2508.07386».ae_firstExitTime_lt_top_brownianIntervalProcess`,
  `Papers.«arxiv-2508.07386».ae_mem_frontier_firstExitTime_brownianIntervalProcess`,
  `Papers.«arxiv-2508.07386».exists_formalism_witness`.

## Source correspondence

* `main.tex` (`\label{s:formalism}`, lines 133--183, and
  symmetric left-boundary Robin variant at line 266):
  * `\label{eq:forward_FP}`, `\label{eq:stat_kolm_back}`: `forwardDriftDiffusionOpVar`,
    `forwardDriftDiffusionOp`, `forwardDriftDiffusionOp2D`, `backwardDriftDiffusionOp2D`,
    `IsForwardFokkerPlanck2D`, `IsStationaryKolmogorovBackward2D`,
    `integral_forwardDriftDiffusionOpVar_mul_eq`, `integral_forward2D_eq_backward2D`.
  * Exit normalization (`main.tex:149`): `IsNormalizedJointSplit`,
    `isNormalizedJointSplit_iff_sum_integral`, `probReal_exit_left_add_right`.
  * `\label{eq:conditions}`, `\label{eq:cond_same}`, `\label{eq:cond_diff}`:
    `IsDirichletSplitBC`.
  * `\label{eq:permeable_bc}` and symmetric left-boundary variant (`main.tex:266`):
    `IsRobinSplitBC`, `IsRobinLeftSplitBC`, `isRobinLeftSplitBC_iff_isRobinSplitBC_reflect`,
    `tendsto_isRobinSplitBC_dirichlet`, `tendsto_isRobinLeftSplitBC_dirichlet`,
    `isRobinSplitBC_zero_deriv_eq_zero`, `isRobinLeftSplitBC_zero_deriv_eq_zero`.
  * `\label{eq:cond_split_def1}`, `\label{eq:cond_split_def2}`: `condExitProb`,
    `marginalSplit`, `condSplitPointwise`, `condSplitPrior`, and normalization/impermeable-collapse
    theorems.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2508_07386

/-! ### 1. Exit Boundaries and Boundary Conditions -/

/-- Binary exit side of an open interval `(xMin, xMax)`. -/
inductive SplitSide : Type
  | left
  | right
  deriving DecidableEq, Repr

instance : Fintype SplitSide := ⟨{.left, .right}, fun s ↦ by cases s <;> simp⟩

instance : MeasurableSpace SplitSide := ⊤

instance : MeasurableSingletonClass SplitSide := ⟨fun _ ↦ trivial⟩

namespace SplitSide

/-- Opposite boundary of `(xMin, xMax)`. -/
def other : SplitSide → SplitSide
  | .left => .right
  | .right => .left

@[simp, grind =] lemma other_left : SplitSide.other .left = .right := rfl
@[simp, grind =] lemma other_right : SplitSide.other .right = .left := rfl
@[simp, grind =] lemma other_other (s : SplitSide) : s.other.other = s := by cases s <;> rfl

/-- Sign parameter `σ ∈ {-1, +1}` corresponding to the left (`-1`) or right (`+1`) boundary. -/
def sign : SplitSide → ℝ
  | .left => -1
  | .right => 1

@[simp, grind =] lemma sign_left : SplitSide.sign .left = -1 := rfl
@[simp, grind =] lemma sign_right : SplitSide.sign .right = 1 := rfl
@[simp, grind =] lemma sign_other (s : SplitSide) : s.other.sign = -s.sign := by
  cases s <;> norm_num

lemma sign_sq (s : SplitSide) : s.sign ^ 2 = 1 := by cases s <;> norm_num
lemma sign_ne_zero (s : SplitSide) : s.sign ≠ 0 := by cases s <;> norm_num

/-- Coordinate value of boundary `s` for an interval with endpoints `xMin`, `xMax`. -/
def coord (xMin xMax : ℝ) : SplitSide → ℝ
  | .left => xMin
  | .right => xMax

@[simp, grind =] lemma coord_left (xMin xMax : ℝ) : coord xMin xMax .left = xMin := rfl
@[simp, grind =] lemma coord_right (xMin xMax : ℝ) : coord xMin xMax .right = xMax := rfl

lemma coord_symm (L : ℝ) (s : SplitSide) : coord (-L / 2) (L / 2) s = s.sign * (L / 2) := by
  cases s <;> simp [coord, sign]; ring

end SplitSide

/-! ### 2. Forward and Backward Fokker--Planck Operators -/

/-- Forward 1D drift-diffusion Fokker--Planck operator with state-dependent diffusivity `D(x)` and
drift `W(x)` (`main.tex:139`): `L_F^{(X)} q = ∂_x (D(x) ∂_x q - W(x) q)`. -/
def forwardDriftDiffusionOpVar (D W q : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y ↦ D y * deriv q y - W y * q y) x

lemma forwardDriftDiffusionOpVar_def (D W q : ℝ → ℝ) :
    forwardDriftDiffusionOpVar D W q = fun x ↦ deriv (fun y ↦ D y * deriv q y - W y * q y) x :=
  rfl

@[simp, grind =] lemma forwardDriftDiffusionOpVar_apply (D W q : ℝ → ℝ) (x : ℝ) :
    forwardDriftDiffusionOpVar D W q x = deriv (fun y ↦ D y * deriv q y - W y * q y) x :=
  rfl

/-- Forward 1D drift-diffusion Fokker--Planck operator
`L_F^{(X)} q = ∂_x (D ∂_x q - W q)` with constant diffusivity `D` and drift `W`. -/
def forwardDriftDiffusionOp (D : ℝ) (W q : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y ↦ D * deriv q y - W y * q y) x

lemma forwardDriftDiffusionOp_def (D : ℝ) (W q : ℝ → ℝ) :
    forwardDriftDiffusionOp D W q = fun x ↦ deriv (fun y ↦ D * deriv q y - W y * q y) x :=
  rfl

@[simp, grind =] lemma forwardDriftDiffusionOp_apply (D : ℝ) (W q : ℝ → ℝ) (x : ℝ) :
    forwardDriftDiffusionOp D W q x = deriv (fun y ↦ D * deriv q y - W y * q y) x :=
  rfl

lemma forwardDriftDiffusionOp_eq_var (D : ℝ) (W q : ℝ → ℝ) :
    forwardDriftDiffusionOp D W q = forwardDriftDiffusionOpVar (fun _ ↦ D) W q :=
  rfl

/-- Formal $L^2$ adjoint duality between the state-dependent forward drift-diffusion operator
`Papers.«arxiv-2508.07386».forwardDriftDiffusionOpVar` and `ProbabilityTheory.diffusionGenerator`
on `[xMin, xMax]` (`main.tex:139, 146`):
`∫ φ · ∂_x(D q' - W q) = ∫ ((W + D') φ' + D φ'') · q`. -/
theorem integral_forwardDriftDiffusionOpVar_mul_eq {D W φ q : ℝ → ℝ} {xMin xMax : ℝ}
    (hD : ContDiff ℝ 1 D) (hW : ContDiff ℝ 1 W) (hφ : ContDiff ℝ 2 φ) (hq : ContDiff ℝ 2 q)
    (hφ_min : φ xMin = 0) (hφ_max : φ xMax = 0)
    (hdφ_min : deriv φ xMin = 0) (hdφ_max : deriv φ xMax = 0) :
    ∫ x in xMin..xMax, φ x * forwardDriftDiffusionOpVar D W q x =
      ∫ x in xMin..xMax,
        diffusionGenerator (fun y ↦ W y + deriv D y) (fun y ↦ 2 * D y) φ x * q x := by
  let J : ℝ → ℝ := fun y ↦ D y * deriv q y - W y * q y
  have hq1 : ContDiff ℝ 1 (deriv q) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hq |>.2.2
  have hJC1 : ContDiff ℝ 1 J :=
    (hD.mul hq1).sub (hW.mul (hq.of_le (by norm_num)))
  have hJ_diff : ∀ x ∈ uIcc xMin xMax, HasDerivAt J (forwardDriftDiffusionOpVar D W q x) x :=
    fun x _ ↦ (hJC1.differentiable one_ne_zero x).hasDerivAt
  have hφ_diff : ∀ x ∈ uIcc xMin xMax, HasDerivAt φ (deriv φ x) x := fun x _ ↦
    (hφ.differentiable (by decide) x).hasDerivAt
  have hJ_cont : Continuous (forwardDriftDiffusionOpVar D W q) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hJC1).2.2.continuous
  have hdφ1 : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hφ |>.2.2
  have hdφ_cont : Continuous (deriv φ) := hdφ1.continuous
  have hIBP1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hφ_diff hJ_diff
    (hdφ_cont.intervalIntegrable xMin xMax) (hJ_cont.intervalIntegrable xMin xMax)
  simp only [hφ_min, hφ_max, zero_mul, sub_zero] at hIBP1
  have hstep1 : ∫ x in xMin..xMax, φ x * forwardDriftDiffusionOpVar D W q x =
      -(∫ x in xMin..xMax, deriv φ x * J x) := by
    linarith
  have hdD_cont : Continuous (deriv D) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hD).2.2.continuous
  have hddφ_cont : Continuous (deriv (deriv φ)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hdφ1).2.2.continuous
  have hdq_cont : Continuous (deriv q) := hq1.continuous
  have hDφ_diff : ∀ x ∈ uIcc xMin xMax,
      HasDerivAt (fun y ↦ D y * deriv φ y)
        (deriv D x * deriv φ x + D x * deriv (deriv φ) x) x := fun x _ ↦
    (hD.differentiable one_ne_zero x).hasDerivAt.mul (hφ.differentiable_deriv_two x).hasDerivAt
  have hq_diff : ∀ x ∈ uIcc xMin xMax, HasDerivAt q (deriv q x) x := fun x _ ↦
    (hq.differentiable (by decide) x).hasDerivAt
  have hDφ'_cont : Continuous (fun x ↦ deriv D x * deriv φ x + D x * deriv (deriv φ) x) :=
    (hdD_cont.mul hdφ_cont).add (hD.continuous.mul hddφ_cont)
  have hIBP2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hDφ_diff hq_diff
    (hDφ'_cont.intervalIntegrable xMin xMax) (hdq_cont.intervalIntegrable xMin xMax)
  simp only [hdφ_min, hdφ_max, mul_zero, zero_mul, sub_zero] at hIBP2
  have hJ_split : ∫ x in xMin..xMax, deriv φ x * J x =
      (∫ x in xMin..xMax, (D x * deriv φ x) * deriv q x) -
        ∫ x in xMin..xMax, deriv φ x * (W x * q x) := by
    have heq : ∫ x in xMin..xMax, deriv φ x * J x =
        ∫ x in xMin..xMax, (D x * deriv φ x) * deriv q x - deriv φ x * (W x * q x) :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp [J]; ring
    rw [heq]
    exact intervalIntegral.integral_sub
      (((hD.continuous.mul hdφ_cont).mul hdq_cont).intervalIntegrable xMin xMax)
      ((hdφ_cont.mul (hW.continuous.mul hq.continuous)).intervalIntegrable xMin xMax)
  have hrhs : ∫ x in xMin..xMax,
        diffusionGenerator (fun y ↦ W y + deriv D y) (fun y ↦ 2 * D y) φ x * q x =
      ∫ x in xMin..xMax,
        deriv φ x * (W x * q x) + (deriv D x * deriv φ x + D x * deriv (deriv φ) x) * q x :=
    intervalIntegral.integral_congr fun x _ ↦ by simp [diffusionGenerator_apply]; ring
  rw [hstep1, hJ_split, hIBP2, hrhs]
  rw [intervalIntegral.integral_add
    (f := fun x ↦ deriv φ x * (W x * q x))
    (g := fun x ↦ (deriv D x * deriv φ x + D x * deriv (deriv φ) x) * q x)
    ((hdφ_cont.mul (hW.continuous.mul hq.continuous)).intervalIntegrable xMin xMax)
    ((hDφ'_cont.mul hq.continuous).intervalIntegrable xMin xMax)]
  ring

/-- Formal $L^2$ adjoint duality between `Papers.«arxiv-2508.07386».forwardDriftDiffusionOp` and
`ProbabilityTheory.diffusionGenerator` on `[xMin, xMax]` for $C^2$ test functions and densities
vanishing (with vanishing test derivative) at the boundary points. -/
theorem integral_forwardDriftDiffusionOp_mul_eq {D : ℝ} {W φ q : ℝ → ℝ} {xMin xMax : ℝ}
    (hW : ContDiff ℝ 1 W) (hφ : ContDiff ℝ 2 φ) (hq : ContDiff ℝ 2 q)
    (hφ_min : φ xMin = 0) (hφ_max : φ xMax = 0)
    (hdφ_min : deriv φ xMin = 0) (hdφ_max : deriv φ xMax = 0) :
    ∫ x in xMin..xMax, φ x * forwardDriftDiffusionOp D W q x =
      ∫ x in xMin..xMax, diffusionGenerator W (fun _ ↦ 2 * D) φ x * q x := by
  rw [forwardDriftDiffusionOp_eq_var,
    integral_forwardDriftDiffusionOpVar_mul_eq contDiff_const hW hφ hq hφ_min hφ_max
      hdφ_min hdφ_max]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp [diffusionGenerator_apply]

/-- Forward 2D spatial drift-diffusion operator `L_F^{(X)} q(x, y) = ∂_x(D(x,y) ∂_x q - W(x,y) q)`
with both diffusivity and drift depending on the internal state `y` (`main.tex:139`). -/
def forwardDriftDiffusionOp2D {𝕐 : Type*} (D W : ℝ → 𝕐 → ℝ) (q : ℝ → 𝕐 → ℝ)
    (x : ℝ) (y : 𝕐) : ℝ :=
  forwardDriftDiffusionOpVar (fun z ↦ D z y) (fun z ↦ W z y) (fun z ↦ q z y) x

@[simp, grind =] lemma forwardDriftDiffusionOp2D_apply {𝕐 : Type*} (D W : ℝ → 𝕐 → ℝ)
    (q : ℝ → 𝕐 → ℝ) (x : ℝ) (y : 𝕐) :
    forwardDriftDiffusionOp2D D W q x y =
      forwardDriftDiffusionOpVar (fun z ↦ D z y) (fun z ↦ W z y) (fun z ↦ q z y) x :=
  rfl

/-- Backward 2D spatial drift-diffusion operator `L_B^{(X)} = (L_F^{(X)})^\dagger` acting on
`x` for each fixed internal state `y` (`main.tex:144, 146`). -/
def backwardDriftDiffusionOp2D {𝕐 : Type*} (D W : ℝ → 𝕐 → ℝ) (φ : ℝ → 𝕐 → ℝ)
    (x : ℝ) (y : 𝕐) : ℝ :=
  diffusionGenerator (fun z ↦ W z y + deriv (fun w ↦ D w y) z) (fun z ↦ 2 * D z y)
    (fun z ↦ φ z y) x

@[simp, grind =] lemma backwardDriftDiffusionOp2D_apply {𝕐 : Type*} (D W : ℝ → 𝕐 → ℝ)
    (φ : ℝ → 𝕐 → ℝ) (x : ℝ) (y : 𝕐) :
    backwardDriftDiffusionOp2D D W φ x y =
      diffusionGenerator (fun z ↦ W z y + deriv (fun w ↦ D w y) z) (fun z ↦ 2 * D z y)
        (fun z ↦ φ z y) x :=
  rfl

/-- Time-dependent 2D forward Fokker--Planck equation (`\label{eq:forward_FP}`, `main.tex:137`):
`∂_t P(x, y; t) = L_F^{(X)} P(x, y; t) + L_F^{(Y)} P(x, y; t)`. -/
def IsForwardFokkerPlanck2D {𝕐 : Type*} (LFX LFY : (ℝ → 𝕐 → ℝ) → ℝ → 𝕐 → ℝ)
    (P : ℝ → ℝ → 𝕐 → ℝ) : Prop :=
  ∀ t x y, deriv (fun s ↦ P s x y) t = LFX (P t) x y + LFY (P t) x y

@[simp, grind =] lemma isForwardFokkerPlanck2D_iff {𝕐 : Type*}
    (LFX LFY : (ℝ → 𝕐 → ℝ) → ℝ → 𝕐 → ℝ) (P : ℝ → ℝ → 𝕐 → ℝ) :
    IsForwardFokkerPlanck2D LFX LFY P ↔
      ∀ t x y, deriv (fun s ↦ P s x y) t = LFX (P t) x y + LFY (P t) x y :=
  Iff.rfl

/-- Stationary 2D Kolmogorov backward equation (`\label{eq:stat_kolm_back}`, `main.tex:144`):
`L_B^{(X)} u(x, y) + L_B^{(Y)} u(x, y) = 0` on a spatial domain `I`. -/
def IsStationaryKolmogorovBackward2D {𝕐 : Type*} (LBX LBY : (ℝ → 𝕐 → ℝ) → ℝ → 𝕐 → ℝ)
    (u : ℝ → 𝕐 → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, ∀ y, LBX u x y + LBY u x y = 0

@[simp, grind =] lemma isStationaryKolmogorovBackward2D_iff {𝕐 : Type*}
    (LBX LBY : (ℝ → 𝕐 → ℝ) → ℝ → 𝕐 → ℝ) (u : ℝ → 𝕐 → ℝ) (I : Set ℝ) :
    IsStationaryKolmogorovBackward2D LBX LBY u I ↔
      ∀ x ∈ I, ∀ y, LBX u x y + LBY u x y = 0 :=
  Iff.rfl

/-- 2D $L^2$ adjoint duality (`main.tex:146`): if `LBX = (LFX)†` in `x` on `[xMin, xMax]` and
`LBY = (LFY)†` in `y` with respect to `μY`, then `LFX + LFY` and `LBX + LBY` are formal adjoints
on `[xMin, xMax] × 𝕐`. -/
theorem integral_forward2D_eq_backward2D {𝕐 : Type*} [MeasurableSpace 𝕐]
    {μY : Measure 𝕐} [SFinite μY] {xMin xMax : ℝ} (hxmin : xMin ≤ xMax)
    {LFX LBX LFY LBY : (ℝ → 𝕐 → ℝ) → ℝ → 𝕐 → ℝ} {φ q : ℝ → 𝕐 → ℝ}
    (hX : ∀ y, ∫ x in xMin..xMax, φ x y * LFX q x y = ∫ x in xMin..xMax, LBX φ x y * q x y)
    (hY : ∀ x ∈ Ioc xMin xMax,
      ∫ y, φ x y * LFY q x y ∂μY = ∫ y, LBY φ x y * q x y ∂μY)
    (hFX_int : ∀ y, IntervalIntegrable (fun x ↦ φ x y * LFX q x y) volume xMin xMax)
    (hFY_int : ∀ y, IntervalIntegrable (fun x ↦ φ x y * LFY q x y) volume xMin xMax)
    (hBX_int : ∀ y, IntervalIntegrable (fun x ↦ LBX φ x y * q x y) volume xMin xMax)
    (hBY_int : ∀ y, IntervalIntegrable (fun x ↦ LBY φ x y * q x y) volume xMin xMax)
    (hFX_y : Integrable (fun y ↦ ∫ x in xMin..xMax, φ x y * LFX q x y) μY)
    (hFY_prod : Integrable (fun p : 𝕐 × ℝ ↦ φ p.2 p.1 * LFY q p.2 p.1)
      (μY.prod (volume.restrict (Ioc xMin xMax))))
    (hBY_prod : Integrable (fun p : 𝕐 × ℝ ↦ LBY φ p.2 p.1 * q p.2 p.1)
      (μY.prod (volume.restrict (Ioc xMin xMax)))) :
    ∫ y, (∫ x in xMin..xMax, φ x y * (LFX q x y + LFY q x y)) ∂μY =
      ∫ y, (∫ x in xMin..xMax, (LBX φ x y + LBY φ x y) * q x y) ∂μY := by
  have hLHS_split :
      ∫ y, (∫ x in xMin..xMax, φ x y * (LFX q x y + LFY q x y)) ∂μY =
        (∫ y, (∫ x in xMin..xMax, φ x y * LFX q x y) ∂μY) +
          ∫ y, (∫ x in xMin..xMax, φ x y * LFY q x y) ∂μY := by
    have hcongr : ∀ y, ∫ x in xMin..xMax, φ x y * (LFX q x y + LFY q x y) =
        (∫ x in xMin..xMax, φ x y * LFX q x y) + ∫ x in xMin..xMax, φ x y * LFY q x y := by
      intro y
      rw [show (fun x ↦ φ x y * (LFX q x y + LFY q x y)) =
        fun x ↦ φ x y * LFX q x y + φ x y * LFY q x y from funext fun x ↦ mul_add ..]
      exact intervalIntegral.integral_add (hFX_int y) (hFY_int y)
    simp_rw [hcongr]
    have hFY_y : Integrable (fun y ↦ ∫ x in xMin..xMax, φ x y * LFY q x y) μY := by
      simpa only [intervalIntegral.integral_of_le hxmin] using hFY_prod.integral_prod_left
    exact integral_add hFX_y hFY_y
  have hRHS_split :
      ∫ y, (∫ x in xMin..xMax, (LBX φ x y + LBY φ x y) * q x y) ∂μY =
        (∫ y, (∫ x in xMin..xMax, LBX φ x y * q x y) ∂μY) +
          ∫ y, (∫ x in xMin..xMax, LBY φ x y * q x y) ∂μY := by
    have hcongr : ∀ y, ∫ x in xMin..xMax, (LBX φ x y + LBY φ x y) * q x y =
        (∫ x in xMin..xMax, LBX φ x y * q x y) + ∫ x in xMin..xMax, LBY φ x y * q x y := by
      intro y
      rw [show (fun x ↦ (LBX φ x y + LBY φ x y) * q x y) =
        fun x ↦ LBX φ x y * q x y + LBY φ x y * q x y from funext fun x ↦ add_mul ..]
      exact intervalIntegral.integral_add (hBX_int y) (hBY_int y)
    simp_rw [hcongr]
    have hBX_y : Integrable (fun y ↦ ∫ x in xMin..xMax, LBX φ x y * q x y) μY := by
      simpa only [← hX] using hFX_y
    have hBY_y : Integrable (fun y ↦ ∫ x in xMin..xMax, LBY φ x y * q x y) μY := by
      simpa only [intervalIntegral.integral_of_le hxmin] using hBY_prod.integral_prod_left
    exact integral_add hBX_y hBY_y
  have hX_int : ∫ y, (∫ x in xMin..xMax, φ x y * LFX q x y) ∂μY =
      ∫ y, (∫ x in xMin..xMax, LBX φ x y * q x y) ∂μY :=
    integral_congr_ae (Eventually.of_forall hX)
  have hY_int : ∫ y, (∫ x in xMin..xMax, φ x y * LFY q x y) ∂μY =
      ∫ y, (∫ x in xMin..xMax, LBY φ x y * q x y) ∂μY := by
    simp_rw [intervalIntegral.integral_of_le hxmin]
    rw [integral_integral_swap (f := fun y x ↦ φ x y * LFY q x y) hFY_prod,
      integral_integral_swap (f := fun y x ↦ LBY φ x y * q x y) hBY_prod]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ hY x hx
  rw [hLHS_split, hRHS_split, hX_int, hY_int]

/-- Coupling `\eqref{eq:forward_FP}` and `\eqref{eq:stat_kolm_back}`: if `P` evolves by the 2D
forward Fokker--Planck equation and `φ` solves the stationary 2D Kolmogorov backward equation on
`(xMin, xMax]`, then `∫∫ φ(x, y) ∂_t P(x, y; t) dx dμY(y) = 0`. -/
theorem integral_forward2D_eq_zero_of_stationaryBackward2D {𝕐 : Type*} [MeasurableSpace 𝕐]
    {μY : Measure 𝕐} [SFinite μY] {xMin xMax t : ℝ} (hxmin : xMin ≤ xMax)
    {LFX LBX LFY LBY : (ℝ → 𝕐 → ℝ) → ℝ → 𝕐 → ℝ} {P : ℝ → ℝ → 𝕐 → ℝ} {φ : ℝ → 𝕐 → ℝ}
    (hFP : IsForwardFokkerPlanck2D LFX LFY P)
    (hBack : IsStationaryKolmogorovBackward2D LBX LBY φ (Ioc xMin xMax))
    (hX : ∀ y, ∫ x in xMin..xMax, φ x y * LFX (P t) x y =
      ∫ x in xMin..xMax, LBX φ x y * P t x y)
    (hY : ∀ x ∈ Ioc xMin xMax,
      ∫ y, φ x y * LFY (P t) x y ∂μY = ∫ y, LBY φ x y * P t x y ∂μY)
    (hFX_int : ∀ y, IntervalIntegrable (fun x ↦ φ x y * LFX (P t) x y) volume xMin xMax)
    (hFY_int : ∀ y, IntervalIntegrable (fun x ↦ φ x y * LFY (P t) x y) volume xMin xMax)
    (hBX_int : ∀ y, IntervalIntegrable (fun x ↦ LBX φ x y * P t x y) volume xMin xMax)
    (hBY_int : ∀ y, IntervalIntegrable (fun x ↦ LBY φ x y * P t x y) volume xMin xMax)
    (hFX_y : Integrable (fun y ↦ ∫ x in xMin..xMax, φ x y * LFX (P t) x y) μY)
    (hFY_prod : Integrable (fun p : 𝕐 × ℝ ↦ φ p.2 p.1 * LFY (P t) p.2 p.1)
      (μY.prod (volume.restrict (Ioc xMin xMax))))
    (hBY_prod : Integrable (fun p : 𝕐 × ℝ ↦ LBY φ p.2 p.1 * P t p.2 p.1)
      (μY.prod (volume.restrict (Ioc xMin xMax)))) :
    ∫ y, (∫ x in xMin..xMax, φ x y * deriv (fun s ↦ P s x y) t) ∂μY = 0 := by
  have heq : ∀ y, ∫ x in xMin..xMax, φ x y * deriv (fun s ↦ P s x y) t =
      ∫ x in xMin..xMax, φ x y * (LFX (P t) x y + LFY (P t) x y) := fun y ↦
    intervalIntegral.integral_congr fun x _ ↦ by rw [hFP t x y]
  simp_rw [heq]
  rw [integral_forward2D_eq_backward2D hxmin hX hY hFX_int hFY_int hBX_int hBY_int hFX_y
    hFY_prod hBY_prod]
  have hzero : ∀ y, ∫ x in xMin..xMax, (LBX φ x y + LBY φ x y) * P t x y = 0 := by
    intro y
    rw [intervalIntegral.integral_of_le hxmin]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hBack x hx y, zero_mul]
  simp [hzero]

/-! ### 3. Dirichlet and Partially Permeable Robin Boundary Conditions -/

/-- Fully permeable (absorbing) Dirichlet boundary conditions (`\label{eq:conditions}`):
`u s (s.coord xMin xMax) = target` and `u s (s.other.coord xMin xMax) = 0` for `s ∈ {left, right}`.
-/
def IsDirichletSplitBC (xMin xMax target : ℝ) (u : SplitSide → ℝ → ℝ) : Prop :=
  ∀ s : SplitSide, u s (s.coord xMin xMax) = target ∧ u s (s.other.coord xMin xMax) = 0

lemma isDirichletSplitBC_def (xMin xMax target : ℝ) (u : SplitSide → ℝ → ℝ) :
    IsDirichletSplitBC xMin xMax target u ↔
      ∀ s : SplitSide, u s (s.coord xMin xMax) = target ∧ u s (s.other.coord xMin xMax) = 0 :=
  Iff.rfl

@[simp, grind =] lemma isDirichletSplitBC_iff (xMin xMax target : ℝ) (u : SplitSide → ℝ → ℝ) :
    IsDirichletSplitBC xMin xMax target u ↔
      ∀ s : SplitSide, u s (s.coord xMin xMax) = target ∧ u s (s.other.coord xMin xMax) = 0 :=
  Iff.rfl

/-- Partially permeable Robin boundary conditions at `xMax` with permeability `κ` and absorbing
boundary at `xMin` (`\label{eq:permeable_bc}`). -/
def IsRobinSplitBC (xMin xMax κ target : ℝ) (u : SplitSide → ℝ → ℝ) : Prop :=
  u .left xMin = target ∧
    deriv (u .left) xMax + κ * u .left xMax = 0 ∧
    u .right xMin = 0 ∧
    deriv (u .right) xMax + κ * u .right xMax = κ * target

lemma isRobinSplitBC_def (xMin xMax κ target : ℝ) (u : SplitSide → ℝ → ℝ) :
    IsRobinSplitBC xMin xMax κ target u ↔
      u .left xMin = target ∧
      deriv (u .left) xMax + κ * u .left xMax = 0 ∧
      u .right xMin = 0 ∧
      deriv (u .right) xMax + κ * u .right xMax = κ * target :=
  Iff.rfl

@[simp, grind =] lemma isRobinSplitBC_iff (xMin xMax κ target : ℝ) (u : SplitSide → ℝ → ℝ) :
    IsRobinSplitBC xMin xMax κ target u ↔
      u .left xMin = target ∧
      deriv (u .left) xMax + κ * u .left xMax = 0 ∧
      u .right xMin = 0 ∧
      deriv (u .right) xMax + κ * u .right xMax = κ * target :=
  Iff.rfl

/-- Dividing the Robin boundary conditions (`\label{eq:permeable_bc}`) by `κ` and taking
`κ → +∞` with bounded boundary derivatives recovers the Dirichlet absorbing boundary values
at `xMax`. -/
theorem tendsto_isRobinSplitBC_dirichlet {xMin xMax target : ℝ}
    {u : ℝ → SplitSide → ℝ → ℝ}
    (hrobin : ∀ᶠ κ in atTop, IsRobinSplitBC xMin xMax κ target (u κ))
    (hbddL : ∃ C : ℝ, ∀ᶠ κ in atTop, |deriv (u κ .left) xMax| ≤ C)
    (hbddR : ∃ C : ℝ, ∀ᶠ κ in atTop, |deriv (u κ .right) xMax| ≤ C) :
    Tendsto (fun κ ↦ u κ .left xMax) atTop (𝓝 0) ∧
      Tendsto (fun κ ↦ u κ .right xMax) atTop (𝓝 target) := by
  obtain ⟨CL, hCL⟩ := hbddL
  obtain ⟨CR, hCR⟩ := hbddR
  have hinv_zero : Tendsto (fun κ : ℝ ↦ κ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hL_lim : Tendsto (fun κ ↦ -deriv (u κ .left) xMax * κ⁻¹) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using ((tendsto_const_nhds (x := CL)).mul hinv_zero).neg)
      (by simpa using (tendsto_const_nhds (x := CL)).mul hinv_zero) ?_ ?_
    · filter_upwards [hCL, eventually_ge_atTop (1 : ℝ)] with κ hκ h1
      have hκ_pos : 0 < κ⁻¹ := inv_pos.mpr (by linarith)
      have hle : -CL ≤ -deriv (u κ .left) xMax := by linarith [(abs_le.mp hκ).2]
      simpa [neg_mul] using mul_le_mul_of_nonneg_right hle hκ_pos.le
    · filter_upwards [hCL, eventually_ge_atTop (1 : ℝ)] with κ hκ h1
      have hκ_pos : 0 < κ⁻¹ := inv_pos.mpr (by linarith)
      have hle : -deriv (u κ .left) xMax ≤ CL := by linarith [(abs_le.mp hκ).1]
      exact mul_le_mul_of_nonneg_right hle hκ_pos.le
  have hR_lim : Tendsto (fun κ ↦ target - deriv (u κ .right) xMax * κ⁻¹) atTop (𝓝 target) := by
    have h0 : Tendsto (fun κ ↦ deriv (u κ .right) xMax * κ⁻¹) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using ((tendsto_const_nhds (x := CR)).mul hinv_zero).neg)
        (by simpa using (tendsto_const_nhds (x := CR)).mul hinv_zero) ?_ ?_
      · filter_upwards [hCR, eventually_ge_atTop (1 : ℝ)] with κ hκ h1
        have hκ_pos : 0 < κ⁻¹ := inv_pos.mpr (by linarith)
        simpa [neg_mul] using mul_le_mul_of_nonneg_right (abs_le.mp hκ).1 hκ_pos.le
      · filter_upwards [hCR, eventually_ge_atTop (1 : ℝ)] with κ hκ h1
        have hκ_pos : 0 < κ⁻¹ := inv_pos.mpr (by linarith)
        exact mul_le_mul_of_nonneg_right (abs_le.mp hκ).2 hκ_pos.le
    simpa using tendsto_const_nhds.sub h0
  constructor
  · refine hL_lim.congr' ?_
    filter_upwards [hrobin, eventually_ge_atTop (1 : ℝ)] with κ hκ h1
    have hκ0 : κ ≠ 0 := by linarith
    have hL := (isRobinSplitBC_iff ..).mp hκ |>.2.1
    field_simp [hκ0]; linarith
  · refine hR_lim.congr' ?_
    filter_upwards [hrobin, eventually_ge_atTop (1 : ℝ)] with κ hκ h1
    have hκ0 : κ ≠ 0 := by linarith
    have hR := (isRobinSplitBC_iff ..).mp hκ |>.2.2.2
    field_simp [hκ0]; linarith

/-- In the impermeable limit `κ = 0`, the Robin boundary condition at `xMax` becomes homogeneous
Neumann (reflecting) for both exit sides. -/
theorem isRobinSplitBC_zero_deriv_eq_zero {xMin xMax target : ℝ} {u : SplitSide → ℝ → ℝ}
    (h : IsRobinSplitBC xMin xMax 0 target u) :
    deriv (u .left) xMax = 0 ∧ deriv (u .right) xMax = 0 := by
  rw [isRobinSplitBC_iff] at h
  exact ⟨by linarith [h.2.1], by linarith [h.2.2.2]⟩

/-- Symmetric partially permeable Robin boundary conditions at the left boundary `xMin` with
permeability `κ` and absorbing boundary at `xMax` (`main.tex:266`). Since the outward unit normal
at `xMin` points in the `-x` direction, the flux condition carries `-∂_x u(xMin)`. -/
def IsRobinLeftSplitBC (xMin xMax κ target : ℝ) (u : SplitSide → ℝ → ℝ) : Prop :=
  u .right xMax = target ∧
    -deriv (u .right) xMin + κ * u .right xMin = 0 ∧
    u .left xMax = 0 ∧
    -deriv (u .left) xMin + κ * u .left xMin = κ * target

lemma isRobinLeftSplitBC_def (xMin xMax κ target : ℝ) (u : SplitSide → ℝ → ℝ) :
    IsRobinLeftSplitBC xMin xMax κ target u ↔
      u .right xMax = target ∧
      -deriv (u .right) xMin + κ * u .right xMin = 0 ∧
      u .left xMax = 0 ∧
      -deriv (u .left) xMin + κ * u .left xMin = κ * target :=
  Iff.rfl

@[simp, grind =] lemma isRobinLeftSplitBC_iff (xMin xMax κ target : ℝ) (u : SplitSide → ℝ → ℝ) :
    IsRobinLeftSplitBC xMin xMax κ target u ↔
      u .right xMax = target ∧
      -deriv (u .right) xMin + κ * u .right xMin = 0 ∧
      u .left xMax = 0 ∧
      -deriv (u .left) xMin + κ * u .left xMin = κ * target :=
  Iff.rfl

/-- Spatial reflection `x ↦ -x` coupled with boundary swap `s ↦ s.other` transforms the left-Robin
condition `IsRobinLeftSplitBC xMin xMax κ target u` into the right-Robin condition
`IsRobinSplitBC (-xMax) (-xMin) κ target (fun s x ↦ u s.other (-x))` (`main.tex:266`). -/
theorem isRobinLeftSplitBC_iff_isRobinSplitBC_reflect {xMin xMax κ target : ℝ}
    {u : SplitSide → ℝ → ℝ}
    (hdL : DifferentiableAt ℝ (u .left) xMin) (hdR : DifferentiableAt ℝ (u .right) xMin) :
    IsRobinLeftSplitBC xMin xMax κ target u ↔
      IsRobinSplitBC (-xMax) (-xMin) κ target (fun s x ↦ u s.other (-x)) := by
  have hderiv_neg : ∀ (f : ℝ → ℝ), DifferentiableAt ℝ f xMin →
      deriv (fun x ↦ f (-x)) (-xMin) = -deriv f xMin := fun f hf ↦ by
    have hf' : HasDerivAt f (deriv f (-(-xMin))) (-(-xMin)) := by
      simpa [neg_neg] using hf.hasDerivAt
    have hcomp : HasDerivAt (fun x ↦ f (-x)) (deriv f (-(-xMin)) * (-1)) (-xMin) :=
      hf'.comp (-xMin) (hasDerivAt_neg (-xMin))
    simpa [neg_neg] using hcomp.deriv
  simp only [isRobinLeftSplitBC_iff, isRobinSplitBC_iff, SplitSide.other_left,
    SplitSide.other_right, neg_neg, hderiv_neg (u .right) hdR, hderiv_neg (u .left) hdL]

/-- In the impermeable limit `κ = 0`, the left-boundary Robin condition at `xMin` becomes
homogeneous Neumann (reflecting) for both exit sides. -/
theorem isRobinLeftSplitBC_zero_deriv_eq_zero {xMin xMax target : ℝ} {u : SplitSide → ℝ → ℝ}
    (h : IsRobinLeftSplitBC xMin xMax 0 target u) :
    deriv (u .left) xMin = 0 ∧ deriv (u .right) xMin = 0 := by
  rw [isRobinLeftSplitBC_iff] at h
  exact ⟨by linarith [h.2.2.2], by linarith [h.2.1]⟩

/-- Dividing the left-boundary Robin conditions (`main.tex:266`) by `κ` and taking `κ → +∞` with
bounded boundary derivatives at `xMin` recovers the Dirichlet absorbing boundary values at `xMin`.
-/
theorem tendsto_isRobinLeftSplitBC_dirichlet {xMin xMax target : ℝ}
    {u : ℝ → SplitSide → ℝ → ℝ}
    (hrobin : ∀ᶠ κ in atTop, IsRobinLeftSplitBC xMin xMax κ target (u κ))
    (hdL : ∀ᶠ κ in atTop, DifferentiableAt ℝ (u κ .left) xMin)
    (hdR : ∀ᶠ κ in atTop, DifferentiableAt ℝ (u κ .right) xMin)
    (hbddL : ∃ C : ℝ, ∀ᶠ κ in atTop, |deriv (u κ .left) xMin| ≤ C)
    (hbddR : ∃ C : ℝ, ∀ᶠ κ in atTop, |deriv (u κ .right) xMin| ≤ C) :
    Tendsto (fun κ ↦ u κ .left xMin) atTop (𝓝 target) ∧
      Tendsto (fun κ ↦ u κ .right xMin) atTop (𝓝 0) := by
  have hderiv_neg : ∀ (f : ℝ → ℝ), DifferentiableAt ℝ f xMin →
      deriv (fun x ↦ f (-x)) (-xMin) = -deriv f xMin := fun f hf ↦ by
    have hf' : HasDerivAt f (deriv f (-(-xMin))) (-(-xMin)) := by
      simpa [neg_neg] using hf.hasDerivAt
    have hcomp : HasDerivAt (fun x ↦ f (-x)) (deriv f (-(-xMin)) * (-1)) (-xMin) :=
      hf'.comp (-xMin) (hasDerivAt_neg (-xMin))
    simpa [neg_neg] using hcomp.deriv
  let v : ℝ → SplitSide → ℝ → ℝ := fun κ s x ↦ u κ s.other (-x)
  have hv_robin : ∀ᶠ κ in atTop, IsRobinSplitBC (-xMax) (-xMin) κ target (v κ) := by
    filter_upwards [hrobin, hdL, hdR] with κ hκ hL hR
    exact (isRobinLeftSplitBC_iff_isRobinSplitBC_reflect hL hR).mp hκ
  have hv_bddL : ∃ C : ℝ, ∀ᶠ κ in atTop, |deriv (v κ .left) (-xMin)| ≤ C := by
    obtain ⟨CR, hCR⟩ := hbddR
    refine ⟨CR, ?_⟩
    filter_upwards [hCR, hdR] with κ hκ hR
    simpa [v, hderiv_neg (u κ .right) hR, abs_neg] using hκ
  have hv_bddR : ∃ C : ℝ, ∀ᶠ κ in atTop, |deriv (v κ .right) (-xMin)| ≤ C := by
    obtain ⟨CL, hCL⟩ := hbddL
    refine ⟨CL, ?_⟩
    filter_upwards [hCL, hdL] with κ hκ hL
    simpa [v, hderiv_neg (u κ .left) hL, abs_neg] using hκ
  have hres := tendsto_isRobinSplitBC_dirichlet hv_robin hv_bddL hv_bddR
  exact ⟨by simpa [v] using hres.2, by simpa [v] using hres.1⟩

/-! ### 4. Bayesian Conditional Splitting Probabilities -/

/-- Measure-theoretic conditional exit probability of the hidden-state event `Yexit ∈ B` given
that the exit side equals `s`, defined via Mathlib's `ProbabilityTheory.cond`. -/
def condExitProb {Ω 𝕐 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xexit : Ω → SplitSide) (Yexit : Ω → 𝕐) (s : SplitSide) (B : Set 𝕐) : ℝ :=
  (P[|Xexit ⁻¹' {s}]).real (Yexit ⁻¹' B)

lemma condExitProb_def {Ω 𝕐 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xexit : Ω → SplitSide) (Yexit : Ω → 𝕐) (s : SplitSide) (B : Set 𝕐) :
    condExitProb P Xexit Yexit s B = (P[|Xexit ⁻¹' {s}]).real (Yexit ⁻¹' B) :=
  rfl

/-- Bayes' theorem for exit-triggered hidden-state inference:
`P(Y_exit ∈ B | X_exit = s) = P(X_exit = s, Y_exit ∈ B) / P(X_exit = s)`. -/
theorem condExitProb_eq_div {Ω 𝕐 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Xexit : Ω → SplitSide} (Yexit : Ω → 𝕐)
    (hX : Measurable Xexit) (s : SplitSide) (B : Set 𝕐) :
    condExitProb P Xexit Yexit s B =
      P.real (Xexit ⁻¹' {s} ∩ Yexit ⁻¹' B) / P.real (Xexit ⁻¹' {s}) := by
  have hS : MeasurableSet (Xexit ⁻¹' {s}) := hX (measurableSet_singleton s)
  rw [condExitProb_def, measureReal_def, cond_apply hS, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

/-- Normalization of `Papers.«arxiv-2508.07386».condExitProb` when the conditioning exit event has
positive
probability. -/
theorem condExitProb_univ_eq_one {Ω 𝕐 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Xexit : Ω → SplitSide} (Yexit : Ω → 𝕐)
    (s : SplitSide) (hpos : 0 < P.real (Xexit ⁻¹' {s})) :
    condExitProb P Xexit Yexit s Set.univ = 1 := by
  have hne : P (Xexit ⁻¹' {s}) ≠ 0 := by
    intro hz
    simp [measureReal_def, hz] at hpos
  have hprob : IsProbabilityMeasure (P[|Xexit ⁻¹' {s}]) :=
    cond_isProbabilityMeasure hne
  simp [condExitProb_def, probReal_univ]

/-- Measure-theoretic exit normalization (`main.tex:149`): for any measurable exit-side random
variable `Xexit : Ω → SplitSide` on a probability space, the left and right exit probabilities
sum to `1`. -/
theorem probReal_exit_left_add_right {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Xexit : Ω → SplitSide} (hX : Measurable Xexit) :
    P.real (Xexit ⁻¹' {.left}) + P.real (Xexit ⁻¹' {.right}) = 1 := by
  have hdisj : Disjoint (Xexit ⁻¹' {.left}) (Xexit ⁻¹' {.right}) :=
    Set.disjoint_left.mpr fun ω hL hR ↦ by
      simp only [mem_preimage, mem_singleton_iff] at hL hR
      exact SplitSide.noConfusion (hL.symm.trans hR)
  have hunion : Xexit ⁻¹' {.left} ∪ Xexit ⁻¹' {.right} = Set.univ := by
    ext ω
    simp only [mem_union, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    cases Xexit ω <;> simp
  rw [← measureReal_union hdisj (hX (measurableSet_singleton SplitSide.right)), hunion,
    probReal_univ]

/-- When exit through boundary `s` has probability `1` (as in the impermeable limit `κ = 0` for
the permeable boundary), conditioning on exit via `s` reduces identically to the unconditional
marginal law of `Yexit`. -/
theorem condExitProb_eq_marginal_of_prob_one {Ω 𝕐 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Xexit : Ω → SplitSide} (Yexit : Ω → 𝕐)
    (hX : Measurable Xexit) (s : SplitSide)
    (h1 : P.real (Xexit ⁻¹' {s}) = 1) (B : Set 𝕐) :
    condExitProb P Xexit Yexit s B = P.real (Yexit ⁻¹' B) := by
  have hS_meas : MeasurableSet (Xexit ⁻¹' {s}) := hX (measurableSet_singleton s)
  have hP_one : P (Xexit ⁻¹' {s}) = 1 := by
    have hlt : P (Xexit ⁻¹' {s}) ≠ ⊤ := measure_ne_top P _
    rw [measureReal_def] at h1
    exact (ENNReal.toReal_eq_one_iff _).mp h1
  have hcompl : P (Xexit ⁻¹' {s})ᶜ = 0 := by
    rw [measure_compl hS_meas (measure_ne_top P _), hP_one, measure_univ, tsub_self]
  have hsub : P (Xexit ⁻¹' {s} ∩ Yexit ⁻¹' B) = P (Yexit ⁻¹' B) := by
    have hle : P (Yexit ⁻¹' B) ≤ P (Xexit ⁻¹' {s} ∩ Yexit ⁻¹' B) + P (Xexit ⁻¹' {s})ᶜ := by
      calc P (Yexit ⁻¹' B)
          ≤ P ((Xexit ⁻¹' {s} ∩ Yexit ⁻¹' B) ∪ (Xexit ⁻¹' {s})ᶜ) :=
            measure_mono fun ω hω ↦ by
              by_cases hs : ω ∈ Xexit ⁻¹' {s}
              · exact Or.inl ⟨hs, hω⟩
              · exact Or.inr hs
        _ ≤ P (Xexit ⁻¹' {s} ∩ Yexit ⁻¹' B) + P (Xexit ⁻¹' {s})ᶜ := measure_union_le _ _
    rw [hcompl, add_zero] at hle
    exact le_antisymm (measure_mono inter_subset_right) hle
  rw [condExitProb_eq_div Yexit hX s B, h1, div_one, measureReal_def, measureReal_def, hsub]

section KernelBayes

variable {𝕐 : Type*} [MeasurableSpace 𝕐]

/-- Marginal splitting probability `P(x_exit | x_0, y_0) = ∫ y_exit, π(x_exit, y_exit | x_0, y_0)`
with respect to a reference measure `μY` on `𝕐` (`Measure.count` for discrete internal states,
Lebesgue `volume` for continuous real internal states). -/
def marginalSplit (μY : Measure 𝕐) (π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ)
    (s : SplitSide) (x0 : ℝ) (y0 : 𝕐) : ℝ :=
  ∫ y_exit, π s y_exit x0 y0 ∂μY

lemma marginalSplit_def (μY : Measure 𝕐) (π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ) :
    marginalSplit μY π = fun s x0 y0 ↦ ∫ y_exit, π s y_exit x0 y0 ∂μY :=
  rfl

@[simp, grind =] lemma marginalSplit_apply (μY : Measure 𝕐) (π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ)
    (s : SplitSide) (x0 : ℝ) (y0 : 𝕐) :
    marginalSplit μY π s x0 y0 = ∫ y_exit, π s y_exit x0 y0 ∂μY :=
  rfl

/-- General Section 2 joint splitting probability normalization (`main.tex:149`):
`∑_{s ∈ {left, right}} ∫ y_exit, π(s, y_exit | x_0, y_0) dμY = 1`. -/
def IsNormalizedJointSplit (μY : Measure 𝕐) (π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ)
    (x0 : ℝ) (y0 : 𝕐) : Prop :=
  marginalSplit μY π .left x0 y0 + marginalSplit μY π .right x0 y0 = 1

lemma isNormalizedJointSplit_def (μY : Measure 𝕐) (π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ)
    (x0 : ℝ) (y0 : 𝕐) :
    IsNormalizedJointSplit μY π x0 y0 ↔
      marginalSplit μY π .left x0 y0 + marginalSplit μY π .right x0 y0 = 1 :=
  Iff.rfl

@[simp, grind =] lemma isNormalizedJointSplit_iff (μY : Measure 𝕐)
    (π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ) (x0 : ℝ) (y0 : 𝕐) :
    IsNormalizedJointSplit μY π x0 y0 ↔
      marginalSplit μY π .left x0 y0 + marginalSplit μY π .right x0 y0 = 1 :=
  Iff.rfl

/-- Equivalence between `IsNormalizedJointSplit` and the `SplitSide`-summed integral
`∑ s : SplitSide, ∫ y_exit, π s y_exit x0 y0 ∂μY = 1` (`main.tex:149`). -/
theorem isNormalizedJointSplit_iff_sum_integral (μY : Measure 𝕐)
    (π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ) (x0 : ℝ) (y0 : 𝕐) :
    IsNormalizedJointSplit μY π x0 y0 ↔
      ∑ s : SplitSide, ∫ y_exit, π s y_exit x0 y0 ∂μY = 1 := by
  have hsum : (∑ s : SplitSide, ∫ y_exit, π s y_exit x0 y0 ∂μY) =
      (∫ y_exit, π .left y_exit x0 y0 ∂μY) + ∫ y_exit, π .right y_exit x0 y0 ∂μY := by
    change ∑ s ∈ ({.left, .right} : Finset SplitSide), ∫ y_exit, π s y_exit x0 y0 ∂μY = _
    rw [Finset.sum_pair (by decide)]
  rw [isNormalizedJointSplit_iff, marginalSplit_apply, marginalSplit_apply, hsum]

/-- Conditional splitting probability for a deterministic initial condition `(x_0, y_0)`
(`\label{eq:cond_split_def1}`):
`π(y_exit | x_exit; x_0, y_0) = π(x_exit, y_exit | x_0, y_0) / P(x_exit | x_0, y_0)`. -/
def condSplitPointwise (μY : Measure 𝕐) (π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ)
    (s : SplitSide) (y_exit : 𝕐) (x0 : ℝ) (y0 : 𝕐) : ℝ :=
  π s y_exit x0 y0 / marginalSplit μY π s x0 y0

lemma condSplitPointwise_def (μY : Measure 𝕐) (π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ) :
    condSplitPointwise μY π = fun s y_exit x0 y0 ↦ π s y_exit x0 y0 / marginalSplit μY π s x0 y0 :=
  rfl

@[simp, grind =] lemma condSplitPointwise_apply (μY : Measure 𝕐) (π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ)
    (s : SplitSide) (y_exit : 𝕐) (x0 : ℝ) (y0 : 𝕐) :
    condSplitPointwise μY π s y_exit x0 y0 = π s y_exit x0 y0 / marginalSplit μY π s x0 y0 :=
  rfl

/-- Conditional splitting probability averaged over an initial prior measure `μ0` on `ℝ × 𝕐`
(`\label{eq:cond_split_def2}`). -/
def condSplitPrior (μY : Measure 𝕐) (μ0 : Measure (ℝ × 𝕐)) (π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ)
    (s : SplitSide) (y_exit : 𝕐) : ℝ :=
  (∫ p : ℝ × 𝕐, π s y_exit p.1 p.2 ∂μ0) / (∫ p : ℝ × 𝕐, marginalSplit μY π s p.1 p.2 ∂μ0)

lemma condSplitPrior_def (μY : Measure 𝕐) (μ0 : Measure (ℝ × 𝕐))
    (π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ) :
    condSplitPrior μY μ0 π = fun s y_exit ↦
      (∫ p : ℝ × 𝕐, π s y_exit p.1 p.2 ∂μ0) /
        (∫ p : ℝ × 𝕐, marginalSplit μY π s p.1 p.2 ∂μ0) :=
  rfl

@[simp, grind =] lemma condSplitPrior_apply (μY : Measure 𝕐) (μ0 : Measure (ℝ × 𝕐))
    (π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ) (s : SplitSide) (y_exit : 𝕐) :
    condSplitPrior μY μ0 π s y_exit =
      (∫ p : ℝ × 𝕐, π s y_exit p.1 p.2 ∂μ0) /
        (∫ p : ℝ × 𝕐, marginalSplit μY π s p.1 p.2 ∂μ0) :=
  rfl

/-- Normalization of the pointwise conditional splitting probability (`\label{eq:cond_split_def1}`):
whenever `marginalSplit μY π s x0 y0 ≠ 0`, integrating over `y_exit` yields `1`. -/
theorem integral_condSplitPointwise_eq_one {μY : Measure 𝕐} {π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ}
    {s : SplitSide} {x0 : ℝ} {y0 : 𝕐} (hne : marginalSplit μY π s x0 y0 ≠ 0) :
    ∫ y_exit, condSplitPointwise μY π s y_exit x0 y0 ∂μY = 1 := by
  simp only [condSplitPointwise_apply, integral_div, marginalSplit_apply]
  exact div_self hne

/-- Equation (`\eqref{eq:cond_split_def1}`) is the Dirac-prior specialization
`μ0 = Measure.dirac (x0, y0)` of Eq. (`\eqref{eq:cond_split_def2}`). -/
theorem condSplitPrior_dirac_eq_condSplitPointwise [MeasurableSingletonClass 𝕐]
    (μY : Measure 𝕐) (π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ) (s : SplitSide) (y_exit : 𝕐)
    (x0 : ℝ) (y0 : 𝕐) :
    condSplitPrior μY (Measure.dirac (x0, y0)) π s y_exit =
      condSplitPointwise μY π s y_exit x0 y0 := by
  rw [condSplitPrior_apply, condSplitPointwise_apply, marginalSplit_apply,
    integral_dirac, integral_dirac]
  dsimp only
  simp only [marginalSplit_apply]

/-- Normalization of the prior-averaged conditional splitting probability
(`\label{eq:cond_split_def2}`) by Fubini's theorem. -/
theorem integral_condSplitPrior_eq_one {μY : Measure 𝕐} {μ0 : Measure (ℝ × 𝕐)}
    [SFinite μY] [SFinite μ0] {π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ} {s : SplitSide}
    (hint : Integrable (fun q : 𝕐 × (ℝ × 𝕐) ↦ π s q.1 q.2.1 q.2.2) (μY.prod μ0))
    (hne : (∫ p : ℝ × 𝕐, marginalSplit μY π s p.1 p.2 ∂μ0) ≠ 0) :
    ∫ y_exit, condSplitPrior μY μ0 π s y_exit ∂μY = 1 := by
  simp only [condSplitPrior_apply, integral_div]
  rw [integral_integral_swap hint]
  simpa only [marginalSplit_apply] using div_self hne

/-- Impermeable-limit trivialization of Eq. (`\eqref{eq:cond_split_def2}`): if exit via `s` has
marginal probability `1` almost everywhere under the probability prior `μ0`, then the conditional
splitting probability equals the prior-averaged exit probability `∫ π(s, y_exit | ·) dμ0`. -/
theorem condSplitPrior_eq_of_marginal_ae_one {μY : Measure 𝕐} {μ0 : Measure (ℝ × 𝕐)}
    [IsProbabilityMeasure μ0] {π : SplitSide → 𝕐 → ℝ → 𝕐 → ℝ} {s : SplitSide}
    (h1 : ∀ᵐ p ∂μ0, marginalSplit μY π s p.1 p.2 = 1) (y_exit : 𝕐) :
    condSplitPrior μY μ0 π s y_exit = ∫ p : ℝ × 𝕐, π s y_exit p.1 p.2 ∂μ0 := by
  rw [condSplitPrior_apply, integral_congr_ae h1, integral_const, probReal_univ, one_smul,
    div_one]

end KernelBayes

/-! ### 5. Brownian First-Exit-Time Bridge -/

section BrownianExitBridge

/-- 1D Brownian particle `X(t) = x_0 + √(2 D) B(t)` initialized at `x_0` with diffusivity `D`. -/
def brownianIntervalProcess {Ω : Type*} (x0 D : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  x0 + Real.sqrt (2 * D) * B t ω

lemma brownianIntervalProcess_def {Ω : Type*} (x0 D : ℝ) (B : ℝ≥0 → Ω → ℝ) :
    brownianIntervalProcess x0 D B = fun t ω ↦ x0 + Real.sqrt (2 * D) * B t ω :=
  rfl

@[simp, grind =] lemma brownianIntervalProcess_apply {Ω : Type*} (x0 D : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    brownianIntervalProcess x0 D B t ω = x0 + Real.sqrt (2 * D) * B t ω :=
  rfl

private lemma tendsto_gaussianReal_Icc_atTop_real (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ gaussianReal 0 ((n : ℝ≥0) + 1) (Icc a b)) atTop (𝓝 0) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  let R : ℝ := max |a| |b|
  have hR_nonneg : 0 ≤ R := (abs_nonneg a).trans (le_max_left _ _)
  have hsub (n : ℕ) :
      gaussianReal 0 ((n : ℝ≥0) + 1) (Icc a b) ≤
        gaussianReal 0 1 (Icc (-R / Real.sqrt ((n : ℝ) + 1)) (R / Real.sqrt ((n : ℝ) + 1))) := by
    have hsqrt : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hmap : (gaussianReal 0 ((n : ℝ≥0) + 1)).map
        (fun x : ℝ ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹ * x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · apply Subtype.ext
        change ((Real.sqrt ((n : ℝ) + 1))⁻¹) ^ 2 * (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ) = 1
        push_cast
        rw [inv_pow, Real.sq_sqrt (by positivity)]
        exact inv_mul_cancel₀ (by positivity)
    rw [← hmap, Measure.map_apply (measurable_const_mul _) measurableSet_Icc]
    refine measure_mono fun x hx ↦ ?_
    simp only [mem_Icc, mem_preimage] at hx ⊢
    have hxa : -R ≤ x := (neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hx.1)
    have hxb : x ≤ R := hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
    exact ⟨by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hxa (inv_nonneg.mpr hsqrt.le),
      by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hxb (inv_nonneg.mpr hsqrt.le)⟩
  have hanti : Antitone (fun n : ℕ ↦
      Icc (-R / Real.sqrt ((n : ℝ) + 1)) (R / Real.sqrt ((n : ℝ) + 1))) := by
    intro m n hmn x hx
    have hle : R / Real.sqrt ((n : ℝ) + 1) ≤ R / Real.sqrt ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left hR_nonneg (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hmn 1))
    simp only [mem_Icc, neg_div] at hx ⊢
    exact ⟨by linarith, by linarith⟩
  have hlim_zero : Tendsto (fun n : ℕ ↦ R / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hinter : (⋂ n : ℕ,
      Icc (-R / Real.sqrt ((n : ℝ) + 1)) (R / Real.sqrt ((n : ℝ) + 1))) = {0} := by
    ext x
    simp only [mem_iInter, mem_Icc, neg_div, mem_singleton_iff]
    constructor
    · intro hx
      have h1 : x ≤ 0 := ge_of_tendsto hlim_zero (Eventually.of_forall fun n ↦ (hx n).2)
      have h2 : 0 ≤ x := le_of_tendsto (by simpa using hlim_zero.neg)
        (Eventually.of_forall fun n ↦ (hx n).1)
      linarith
    · rintro rfl n
      have hnn : 0 ≤ R / Real.sqrt ((n : ℝ) + 1) := div_nonneg hR_nonneg (Real.sqrt_nonneg _)
      exact ⟨neg_nonpos.mpr hnn, hnn⟩
  have ht := tendsto_measure_iInter_atTop (μ := gaussianReal 0 1)
    (fun _ ↦ measurableSet_Icc.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h0 : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton 0
  rw [hinter, h0] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ bot_le) hsub

/-- Almost-sure finiteness of the first exit time of 1D Brownian motion `x_0 + √(2D) B(t)` from
any bounded open interval `(xMin, xMax)` for `D > 0`. -/
theorem ae_firstExitTime_lt_top_brownianIntervalProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {xMin xMax x0 D : ℝ} (hD : 0 < D) :
    ∀ᵐ ω ∂ P, firstExitTime (brownianIntervalProcess x0 D B) (Ioo xMin xMax) ω < ⊤ := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hs_pos : 0 < Real.sqrt (2 * D) := Real.sqrt_pos.mpr (by positivity)
  let lo : ℝ := (xMin - x0) / Real.sqrt (2 * D)
  let hi : ℝ := (xMax - x0) / Real.sqrt (2 * D)
  rw [ae_iff]
  have hle_n (n : ℕ) :
      P {ω | ¬ firstExitTime (brownianIntervalProcess x0 D B) (Ioo xMin xMax) ω < ⊤} ≤
        gaussianReal 0 ((n : ℝ≥0) + 1) (Icc lo hi) := by
    let tn : ℝ≥0 := (n : ℝ≥0) + 1
    have hsub :
        {ω | ¬ firstExitTime (brownianIntervalProcess x0 D B) (Ioo xMin xMax) ω < ⊤} ⊆
          B tn ⁻¹' Icc lo hi := by
      intro ω hω
      have hmem : brownianIntervalProcess x0 D B tn ω ∈ Ioo xMin xMax := by
        by_contra hnot
        exact hω ((firstExitTime_le_of_notMem hnot).trans_lt (WithTop.coe_lt_top tn))
      simp only [brownianIntervalProcess_apply, mem_Ioo, mem_preimage, mem_Icc] at hmem ⊢
      exact ⟨(div_le_iff₀' hs_pos).mpr (by linarith), (le_div_iff₀' hs_pos).mpr (by linarith)⟩
    have hlaw := hB.hasLaw_eval tn
    calc P {ω | ¬ firstExitTime (brownianIntervalProcess x0 D B) (Ioo xMin xMax) ω < ⊤}
        ≤ P (B tn ⁻¹' Icc lo hi) := measure_mono hsub
      _ = gaussianReal 0 tn (Icc lo hi) := by
          rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Icc, hlaw.map_eq]
  exact le_antisymm
    (ge_of_tendsto (tendsto_gaussianReal_Icc_atTop_real lo hi) (Eventually.of_forall hle_n)) zero_le

/-- Almost surely at exit time `τ`, the 1D Brownian process `x_0 + √(2D) B(t)` initialized in
`(xMin, xMax)` hits either `xMin` or `xMax`. -/
theorem ae_mem_frontier_firstExitTime_brownianIntervalProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {xMin xMax x0 D : ℝ} (hD : 0 < D) (hx0 : x0 ∈ Ioo xMin xMax) :
    ∀ᵐ ω ∂ P,
      let τ := firstExitTime (brownianIntervalProcess x0 D B) (Ioo xMin xMax) ω
      brownianIntervalProcess x0 D B (τ.untopD 0) ω = xMin ∨
        brownianIntervalProcess x0 D B (τ.untopD 0) ω = xMax := by
  have hfin := ae_firstExitTime_lt_top_brownianIntervalProcess hB hD (xMin := xMin) (xMax := xMax)
    (x0 := x0)
  filter_upwards [hfin, hB.cont, hB.eval_zero_ae_eq_zero] with ω hτ hcont h0
  have hcontX : Continuous (fun t ↦ brownianIntervalProcess x0 D B t ω) :=
    continuous_const.add (continuous_const.mul hcont)
  have hX0 : brownianIntervalProcess x0 D B 0 ω ∈ Ioo xMin xMax := by
    simpa [brownianIntervalProcess_apply, h0] using hx0
  have hfr := mem_frontier_of_firstExitTime_lt_top isOpen_Ioo hcontX hX0 hτ
  have hlt : xMin < xMax := hx0.1.trans hx0.2
  rwa [frontier_Ioo hlt, mem_insert_iff, mem_singleton_iff] at hfr

end BrownianExitBridge

/-- Concrete non-vacuity sanity witness on `ℝ` (`D = 1, κ = 2`, interval `[-1, 1]`): an affine
splitting profile satisfies `IsDirichletSplitBC`, a rescaled affine profile satisfies
`IsRobinSplitBC`, and `condSplitPointwise` exhibits nontrivial state and position dependence. -/
theorem exists_formalism_witness :
    ∃ (uDir uRob : SplitSide → ℝ → ℝ) (π : SplitSide → Bool → ℝ → Bool → ℝ),
      IsDirichletSplitBC (-1) 1 1 uDir ∧
      IsRobinSplitBC (-1) 1 2 1 uRob ∧
      condSplitPointwise Measure.count π .left true 0 true = 3 / 4 := by
  let uDir : SplitSide → ℝ → ℝ
    | .left, x => (1 - x) / 2
    | .right, x => (1 + x) / 2
  let uRob : SplitSide → ℝ → ℝ
    | .left, x => (3 - 2 * x) / 5
    | .right, x => (2 * x + 2) / 5
  let π : SplitSide → Bool → ℝ → Bool → ℝ := fun s y_exit x y0 ↦
    uDir s x * if y_exit = y0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)
  refine ⟨uDir, uRob, π, ?_, ?_, ?_⟩
  · intro s; cases s <;> simp [uDir]
  · rw [isRobinSplitBC_iff]
    have hdL : deriv (uRob .left) 1 = -(2 / 5 : ℝ) := by
      have h : HasDerivAt (fun x : ℝ ↦ (3 - 2 * x) / 5) (-2 / 5) 1 := by
        simpa using (((hasDerivAt_const (1 : ℝ) 3).sub
          ((hasDerivAt_id' (1 : ℝ)).const_mul 2)).div_const 5)
      have hfn : uRob .left = fun x ↦ (3 - 2 * x) / 5 := rfl
      rw [hfn, h.deriv]; norm_num
    have hdR : deriv (uRob .right) 1 = 2 / 5 := by
      have h : HasDerivAt (fun x : ℝ ↦ (2 * x + 2) / 5) (2 / 5) 1 := by
        simpa using ((((hasDerivAt_id' (1 : ℝ)).const_mul 2).add_const 2).div_const 5)
      have hfn : uRob .right = fun x ↦ (2 * x + 2) / 5 := rfl
      rw [hfn, h.deriv]
    refine ⟨by norm_num [uRob], by rw [hdL]; norm_num [uRob], by norm_num [uRob],
      by rw [hdR]; norm_num [uRob]⟩
  · simp [condSplitPointwise_apply, marginalSplit_apply, π, uDir, integral_fintype]
    norm_num


end Papers.arxiv_2508_07386
