module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Thomas Madden, Yang Zheng,
   "An accelerated proximal bundle method for convex optimization", arXiv:2512.04523 (v2),
   https://arxiv.org/abs/2512.04523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.Bounds.Basic

/-!
# Core Definitions for Accelerated Proximal Bundle Methods (`arXiv:2512.04523v2`)

Canonical definitions and algorithmic trajectory predicates for Feng-Yi Liao, Thomas Madden, and
Yang Zheng, *An accelerated proximal bundle method for convex optimization* (`arXiv:2512.04523v2`)
over an arbitrary real inner product space `E`.

## Main declarations

* `Papers.«arxiv-2512.04523».optSet`, `Papers.«arxiv-2512.04523».optVal`,
  `Papers.«arxiv-2512.04523».SatisfiesDescentTest`, `Papers.«arxiv-2512.04523».realSubdiff`,
  `Papers.«arxiv-2512.04523».realEpsSubdiff`: core optimization and subdifferential predicates.
* `Papers.«arxiv-2512.04523».IsProxSubproblemMinimizer`,
  `Papers.«arxiv-2512.04523».bundleSubproblemVal`,
  `Papers.«arxiv-2512.04523».IsBundleModelSeq`,
  `Papers.«arxiv-2512.04523».IsProxDescentOutput`,
  `Papers.«arxiv-2512.04523».twoCutModel`: bundle models and `ProxDescent` inner loop.
* `Papers.«arxiv-2512.04523».ahpeCumA`, `Papers.«arxiv-2512.04523».ahpeStepA`,
  `Papers.«arxiv-2512.04523».pbmCycleStart`,
  `Papers.«arxiv-2512.04523».IsSimplifiedAHPESeq`,
  `Papers.«arxiv-2512.04523».IsDoubleLoopPBMSeq`,
  `Papers.«arxiv-2512.04523».IsSingleLoopPBMSeq`,
  `Papers.«arxiv-2512.04523».IsNesterovAGDSeq`,
  `Papers.«arxiv-2512.04523».IsAcceleratedPBMSeq`: algorithm trajectory predicates.

## Source correspondence

Read against `main.tex` (`arXiv:2512.04523v2`):

* `\label{eq:opt-pb}`, `\label{eq:inexact-subdifferential}`, `\label{eq:testing-bundle}`:
  `optSet`, `optVal`, `realSubdiff`, `realEpsSubdiff`, `SatisfiesDescentTest`.
* `\label{eq:PBM-trial-point}`, `\label{assump:bm}`, `\label{alg:Proxi-descent-subproblem}`,
  `\label{eq:finite-memory-models}`: `IsProxSubproblemMinimizer`, `bundleSubproblemVal`,
  `IsBundleModelSeq`, `IsProxDescentOutput`, `twoCutModel`.
* `\label{alg:NGD}`, `\label{alg:A-PBM-main}`, `\label{alg:A-HPE-simplified}`, `\label{alg:bundle}`,
  `\label{alg:PBM-classical}`: `ahpeCumA`, `ahpeStepA`, `pbmCycleStart`, `IsNesterovAGDSeq`,
  `IsAcceleratedPBMSeq`, `IsSimplifiedAHPESeq`, `IsDoubleLoopPBMSeq`, `IsSingleLoopPBMSeq`.

## Formalization notes

None.
-/

public section
noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_04523

section CoreOptimization
variable {E : Type*}

/-- Global minimizer set $S = \arg\min_{x \in E} f(x)$ of `f : E → ℝ` (`eq:opt-pb`). -/
@[expose] def optSet (f : E → ℝ) : Set E :=
  {x : E | IsMinOn f univ x}

theorem optSet_def (f : E → ℝ) : optSet f = {x : E | IsMinOn f univ x} := rfl

/-- Optimal objective value $f^\star = \inf_{x \in E} f(x)$ (`eq:opt-pb`). -/
@[expose] def optVal (f : E → ℝ) : ℝ :=
  sInf (range f)

theorem optVal_def (f : E → ℝ) : optVal f = sInf (range f) := rfl

/-- Sufficient-decrease acceptance criterion (`eq:testing-bundle`):
`β * (f yₖ - fModel zNext) ≤ f yₖ - f zNext`. -/
@[expose] def SatisfiesDescentTest (f fModel : E → ℝ) (β : ℝ) (yₖ zNext : E) : Prop :=
  β * (f yₖ - fModel zNext) ≤ f yₖ - f zNext

theorem satisfiesDescentTest_def (f fModel : E → ℝ) (β : ℝ) (yₖ zNext : E) :
    SatisfiesDescentTest f fModel β yₖ zNext =
      (β * (f yₖ - fModel zNext) ≤ f yₖ - f zNext) := rfl

@[simp]
theorem satisfiesDescentTest_iff {f fModel : E → ℝ} {β : ℝ} {yₖ zNext : E} :
    SatisfiesDescentTest f fModel β yₖ zNext ↔
      β * (f yₖ - fModel zNext) ≤ f yₖ - f zNext := Iff.rfl

end CoreOptimization

section NormedDefs
variable {E : Type*} [NormedAddCommGroup E]

/-- Proximal subproblem optimality (`eq:PBM-trial-point`, `eq:subproblem`): `z` minimizes
`y ↦ φ y + (ρ / 2) * ‖y - yₖ‖ ^ 2` over `E`. -/
@[expose] def IsProxSubproblemMinimizer (φ : E → ℝ) (ρ : ℝ) (yₖ z : E) : Prop :=
  IsMinOn (fun y : E ↦ φ y + ρ / 2 * ‖y - yₖ‖ ^ 2) univ z

theorem isProxSubproblemMinimizer_def (φ : E → ℝ) (ρ : ℝ) (yₖ z : E) :
    IsProxSubproblemMinimizer φ ρ yₖ z =
      IsMinOn (fun y : E ↦ φ y + ρ / 2 * ‖y - yₖ‖ ^ 2) univ z := rfl

/-- Optimal value $\eta_j = \tilde{f}_j(z_{j+1}) + \frac{\rho}{2}\|z_{j+1} - y_k\|^2$ of the
`j`-th proximal bundle subproblem (`eq:PBM-trial-point`). -/
@[expose] def bundleSubproblemVal (fModel : ℕ → E → ℝ) (ρ : ℝ) (yₖ : E) (z : ℕ → E) (j : ℕ) : ℝ :=
  fModel j (z (j + 1)) + ρ / 2 * ‖z (j + 1) - yₖ‖ ^ 2

theorem bundleSubproblemVal_def (fModel : ℕ → E → ℝ) (ρ : ℝ) (yₖ : E) (z : ℕ → E) (j : ℕ) :
    bundleSubproblemVal fModel ρ yₖ z j =
      fModel j (z (j + 1)) + ρ / 2 * ‖z (j + 1) - yₖ‖ ^ 2 := rfl

end NormedDefs

section InnerDefs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex subdifferential $\partial f(x)$ of `f : E → ℝ` with respect to `innerₗ E`. -/
@[expose] def realSubdiff (f : E → ℝ) (x : E) : Set E :=
  TauCeti.subdifferential (innerₗ E) (fun z : E ↦ (f z : EReal)) x

theorem realSubdiff_def (f : E → ℝ) (x : E) :
    realSubdiff f x =
      TauCeti.subdifferential (innerₗ E) (fun z : E ↦ (f z : EReal)) x := rfl

/-- Inexact $\varepsilon$-subdifferential $\partial_\varepsilon f(x)$
(`eq:inexact-subdifferential`). -/
@[expose] def realEpsSubdiff (f : E → ℝ) (ε : ℝ) (x : E) : Set E :=
  TauCeti.epsSubdifferential (innerₗ E) (fun z : E ↦ (f z : EReal)) ε x

theorem realEpsSubdiff_def (f : E → ℝ) (ε : ℝ) (x : E) :
    realEpsSubdiff f ε x =
      TauCeti.epsSubdifferential (innerₗ E) (fun z : E ↦ (f z : EReal)) ε x := rfl

/-- Double-loop proximal bundle model sequence (`assump:bm` together with candidate point updates
`eq:PBM-trial-point`), indexed 0-based (`z 0 = yₖ`). -/
structure IsBundleModelSeq (f : E → ℝ) (ρ : ℝ) (yₖ : E) (z : ℕ → E) (fModel : ℕ → E → ℝ) :
    Prop where
  init_eq : z 0 = yₖ
  model_convex : ∀ j : ℕ, ConvexOn ℝ univ (fModel j)
  trial_min : ∀ j : ℕ, IsProxSubproblemMinimizer (fModel j) ρ yₖ (z (j + 1))
  lower_approx : ∀ j : ℕ, ∀ y : E, fModel j y ≤ f y
  subgrad_lower : ∀ j : ℕ, ∃ v ∈ realSubdiff f (z j),
    ∀ y : E, f (z j) + ⟪v, y - z j⟫ ≤ fModel j y
  agg_lower : ∀ j : ℕ, ∀ y : E,
    fModel j (z (j + 1)) + ⟪ρ • (yₖ - z (j + 1)), y - z (j + 1)⟫ ≤ fModel (j + 1) y

/-- Output specification of `ProxDescent(yₖ, β, ρ)` (`alg:Proxi-descent-subproblem`). -/
@[expose] def IsProxDescentOutput (f : E → ℝ) (β ρ : ℝ) (yₖ xNext : E) (numNullSteps : ℕ) : Prop :=
  ∃ (z : ℕ → E) (fModel : ℕ → E → ℝ),
    IsBundleModelSeq f ρ yₖ z fModel ∧
    (∀ j < numNullSteps, ¬ SatisfiesDescentTest f (fModel j) β yₖ (z (j + 1))) ∧
    SatisfiesDescentTest f (fModel numNullSteps) β yₖ (z (numNullSteps + 1)) ∧
    xNext = z (numNullSteps + 1)

@[simp]
theorem isProxDescentOutput_iff {f : E → ℝ} {β ρ : ℝ} {yₖ xNext : E} {numNullSteps : ℕ} :
    IsProxDescentOutput f β ρ yₖ xNext numNullSteps ↔
      ∃ (z : ℕ → E) (fModel : ℕ → E → ℝ),
        IsBundleModelSeq f ρ yₖ z fModel ∧
        (∀ j < numNullSteps, ¬ SatisfiesDescentTest f (fModel j) β yₖ (z (j + 1))) ∧
        SatisfiesDescentTest f (fModel numNullSteps) β yₖ (z (numNullSteps + 1)) ∧
        xNext = z (numNullSteps + 1) := Iff.rfl

/-- Concrete finite-memory two-cut bundle model update (`eq:finite-memory-models`). -/
@[expose] def twoCutModel (f fPrev : E → ℝ) (ρ : ℝ) (yₖ zCurr vCurr y : E) : ℝ :=
  max (f zCurr + ⟪vCurr, y - zCurr⟫) (fPrev zCurr + ⟪ρ • (yₖ - zCurr), y - zCurr⟫)

theorem twoCutModel_def (f fPrev : E → ℝ) (ρ : ℝ) (yₖ zCurr vCurr y : E) :
    twoCutModel f fPrev ρ yₖ zCurr vCurr y =
      max (f zCurr + ⟪vCurr, y - zCurr⟫) (fPrev zCurr + ⟪ρ • (yₖ - zCurr), y - zCurr⟫) := rfl

end InnerDefs

section AHPEAndAlgorithms
/-- Cumulative A-HPE weight sequence $A_0 = 0$,
$A_{k+1} = A_k + \frac{1 + \sqrt{1 + 4 A_k}}{2}$. -/
@[expose] def ahpeCumA : ℕ → ℝ
  | 0 => 0
  | k + 1 => ahpeCumA k + (1 + Real.sqrt (1 + 4 * ahpeCumA k)) / 2

/-- Step A-HPE weight $a_k = \frac{1 + \sqrt{1 + 4 A_k}}{2}$. -/
@[expose] def ahpeStepA (k : ℕ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * ahpeCumA k)) / 2

/-- Initial cumulative weight `ahpeCumA 0 = 0`. -/
@[simp] theorem ahpeCumA_zero : ahpeCumA 0 = 0 := rfl

/-- Cumulative weight recurrence `ahpeCumA (k + 1) = ahpeCumA k + ahpeStepA k`. -/
@[simp] theorem ahpeCumA_succ (k : ℕ) : ahpeCumA (k + 1) = ahpeCumA k + ahpeStepA k := rfl

/-- Definitional unfolding of `ahpeStepA`. -/
theorem ahpeStepA_def (k : ℕ) : ahpeStepA k = (1 + Real.sqrt (1 + 4 * ahpeCumA k)) / 2 := rfl

/-- Cumulative inner-iteration offset `T k` at the start of outer cycle `k`. -/
@[expose] def pbmCycleStart (numNullSteps : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => pbmCycleStart numNullSteps k + (numNullSteps k + 1)

@[simp]
theorem pbmCycleStart_zero (numNullSteps : ℕ → ℕ) : pbmCycleStart numNullSteps 0 = 0 := rfl

@[simp]
theorem pbmCycleStart_succ (numNullSteps : ℕ → ℕ) (k : ℕ) :
    pbmCycleStart numNullSteps (k + 1) = pbmCycleStart numNullSteps k + (numNullSteps k + 1) := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Trajectory predicate for Simplified A-HPE (`alg:A-HPE-simplified`, `eq:A-HPE-condition`). -/
structure IsSimplifiedAHPESeq (f : E → ℝ) (ρ : ℝ) (x y z v : ℕ → E) (eps : ℕ → ℝ) : Prop where
  z_zero : z 0 = x 0
  y_eq : ∀ k : ℕ, y k = (ahpeCumA k / ahpeCumA (k + 1)) • x k +
    (ahpeStepA k / ahpeCumA (k + 1)) • z k
  x_succ_eq : ∀ k : ℕ, x (k + 1) = y k - ρ⁻¹ • v k
  v_mem_epsSubdiff : ∀ k : ℕ, v k ∈ realEpsSubdiff f (eps (k + 1)) (x (k + 1))
  eps_bound : ∀ k : ℕ, 2 * eps (k + 1) ≤ ρ * ‖x (k + 1) - y k‖ ^ 2
  z_succ_eq : ∀ k : ℕ, z (k + 1) = z k - ahpeStepA k • (y k - x (k + 1))

/-- Double-loop proximal bundle method trajectory (`alg:bundle`). -/
@[expose] def IsDoubleLoopPBMSeq (f : E → ℝ) (β ρ : ℝ) (y : ℕ → E) (numNullSteps : ℕ → ℕ) :
    Prop :=
  ∀ k : ℕ, IsProxDescentOutput f β ρ (y k) (y (k + 1)) (numNullSteps k)

@[simp]
theorem isDoubleLoopPBMSeq_iff {f : E → ℝ} {β ρ : ℝ} {y : ℕ → E} {numNullSteps : ℕ → ℕ} :
    IsDoubleLoopPBMSeq f β ρ y numNullSteps ↔
      ∀ k : ℕ, IsProxDescentOutput f β ρ (y k) (y (k + 1)) (numNullSteps k) := Iff.rfl

/-- Classical single-loop proximal bundle method trajectory (`alg:PBM-classical`, `eq:test`,
`assumption:approximation-conditions`). -/
structure IsSingleLoopPBMSeq (f : E → ℝ) (β ρ : ℝ)
    (ySingle zSingle : ℕ → E) (fSingle : ℕ → E → ℝ) : Prop where
  init_eq : zSingle 0 = ySingle 0
  model_convex : ∀ t : ℕ, ConvexOn ℝ univ (fSingle t)
  trial_min : ∀ t : ℕ, IsProxSubproblemMinimizer (fSingle t) ρ (ySingle t) (zSingle (t + 1))
  lower_approx : ∀ t : ℕ, ∀ y : E, fSingle t y ≤ f y
  subgrad_lower : ∀ t : ℕ, ∃ v ∈ realSubdiff f (zSingle t),
    ∀ y : E, f (zSingle t) + ⟪v, y - zSingle t⟫ ≤ fSingle t y
  descent_update : ∀ t : ℕ,
    SatisfiesDescentTest f (fSingle t) β (ySingle t) (zSingle (t + 1)) →
      ySingle (t + 1) = zSingle (t + 1)
  null_update : ∀ t : ℕ,
    ¬ SatisfiesDescentTest f (fSingle t) β (ySingle t) (zSingle (t + 1)) →
      ySingle (t + 1) = ySingle t ∧
      ∀ y : E, fSingle t (zSingle (t + 1)) +
        ⟪ρ • (ySingle t - zSingle (t + 1)), y - zSingle (t + 1)⟫ ≤ fSingle (t + 1) y
/-- Nesterov's accelerated gradient descent trajectory (`alg:NGD`) with step size `1 / M`. -/
@[expose] def IsNesterovAGDSeq (g : E → E) (M : ℝ) (x y z : ℕ → E) : Prop :=
  z 0 = x 0 ∧
  ∀ k : ℕ,
    y k = (ahpeCumA k / ahpeCumA (k + 1)) • x k + (ahpeStepA k / ahpeCumA (k + 1)) • z k ∧
    x (k + 1) = y k - M⁻¹ • g (y k) ∧
    z (k + 1) = z k - ahpeStepA k • (y k - x (k + 1))

@[simp]
theorem isNesterovAGDSeq_iff {g : E → E} {M : ℝ} {x y z : ℕ → E} :
    IsNesterovAGDSeq g M x y z ↔
      z 0 = x 0 ∧
      ∀ k : ℕ,
        y k = (ahpeCumA k / ahpeCumA (k + 1)) • x k + (ahpeStepA k / ahpeCumA (k + 1)) • z k ∧
        x (k + 1) = y k - M⁻¹ • g (y k) ∧
        z (k + 1) = z k - ahpeStepA k • (y k - x (k + 1)) := Iff.rfl

/-- Accelerated proximal bundle method trajectory (`alg:A-PBM-main`). -/
structure IsAcceleratedPBMSeq (f : E → ℝ) (β ρ : ℝ) (x y z : ℕ → E)
    (numNullSteps : ℕ → ℕ) : Prop where
  init_eq : z 0 = x 0
  extrap_y : ∀ k : ℕ,
    y k = (ahpeCumA k / ahpeCumA (k + 1)) • x k + (ahpeStepA k / ahpeCumA (k + 1)) • z k
  prox_step : ∀ k : ℕ, IsProxDescentOutput f β ρ (y k) (x (k + 1)) (numNullSteps k)
  extrap_z : ∀ k : ℕ, z (k + 1) = z k - ahpeStepA k • (y k - x (k + 1))

end AHPEAndAlgorithms
end Papers.arxiv_2512_04523
