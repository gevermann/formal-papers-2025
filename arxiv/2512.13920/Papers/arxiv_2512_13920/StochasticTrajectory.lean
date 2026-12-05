module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H.
   Sayed, "DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax
   Optimization-Part I: Algorithm Development and Results", arXiv:2512.13920,
   https://arxiv.org/abs/2512.13920. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2512_13920.PrimalDualDescent

/-!
# Algorithm 4 Stochastic DAMA Trajectory and Sampling Specification

Coupled node-level stochastic execution of Algorithm 4 (**DAMA**), measurable space API for
`PrimalDualState`, i.i.d. local oracle predicates, and the joint multi-batch stochastic sampling
specification across online streaming (`I_online = 1`) and offline finite-sum (`I_online = 0`)
regimes.

## Main declarations

* `onlineIndicator`: regime indicator `I_online ∈ {0, 1}` for online vs offline setups.
* `instMeasurableSpacePrimalDualState`, `measurable_primalDualState_x`,
  `measurable_primalDualState_y`, `measurable_primalDualState_dx`, `measurable_primalDualState_dy`,
  `measurable_primalDualState_mk`, `aemeasurable_primalDualState`: product measurable space API
  for `PrimalDualState K d₁ d₂`.
* `DamaRandomInputs`, `damaStochasticRun`, `damaRunState`, `damaRunMx`, `damaRunMy`,
  `damaRunState_eq_damaTrajectory`, `damaStepHistory`: Algorithm 4 random input bundle, coupled
  primal-dual/GRACE trajectory, pathwise `damaTrajectory` bridge, and step-`i` history tuple.
* `LocalOracleAssumption`, `DamaStochasticSampling`: i.i.d. local stochastic gradient oracle model
  and multi-batch (`b₀`, `B`, `b`) shared-coin sampling specification.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Section 2.3 lines 974–1075, Sections 3.1–3.3):
  Algorithm 4, `\eqref{main:DAMA:largebatch}`,
  `\eqref{main:DAMA:minibatch}`, `\eqref{1050}`–`\eqref{1053}`, Assumptions 2–3, and
  `I_online` in Theorem 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_13920

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix.Norms.L2Operator ENNReal

noncomputable section

/-! ### 1. Regime Indicator & `PrimalDualState` Measurability API -/

/-- Indicator `I_online ∈ {0, 1}` for online (`true`) vs exact finite-sum (`false`) regimes. -/
def onlineIndicator (isOnline : Bool) : ℝ := if isOnline then 1 else 0

/-- Defining formula for `onlineIndicator`. -/
theorem onlineIndicator_def (isOnline : Bool) :
    onlineIndicator isOnline = if isOnline then 1 else 0 := by rfl

@[simp] theorem onlineIndicator_true : onlineIndicator true = 1 := by rfl
@[simp] theorem onlineIndicator_false : onlineIndicator false = 0 := by rfl

/-- Nonnegativity `0 ≤ onlineIndicator isOnline`. -/
theorem onlineIndicator_nonneg (isOnline : Bool) : 0 ≤ onlineIndicator isOnline := by
  cases isOnline <;> simp

/-- Upper bound `onlineIndicator isOnline ≤ 1`. -/
theorem onlineIndicator_le_one (isOnline : Bool) : onlineIndicator isOnline ≤ 1 := by
  cases isOnline <;> simp

/-- Product `MeasurableSpace` on `PrimalDualState K d₁ d₂` via `(x, y, dx, dy)`. -/
instance instMeasurableSpacePrimalDualState (K d₁ d₂ : ℕ) :
    MeasurableSpace (PrimalDualState K d₁ d₂) :=
  MeasurableSpace.comap (fun s ↦ (s.x, s.y, s.dx, s.dy)) inferInstance

/-- Measurability of extracting the tuple `(s.x, s.y, s.dx, s.dy)` from `PrimalDualState`. -/
theorem measurable_primalDualState_tuple {K d₁ d₂ : ℕ} :
    Measurable (fun s : PrimalDualState K d₁ d₂ ↦ (s.x, s.y, s.dx, s.dy)) :=
  Measurable.of_comap_le le_rfl

/-- Measurability of the primal projection `PrimalDualState.x`. -/
theorem measurable_primalDualState_x {K d₁ d₂ : ℕ} :
    Measurable (PrimalDualState.x (K := K) (d₁ := d₁) (d₂ := d₂)) :=
  measurable_fst.comp measurable_primalDualState_tuple

/-- Measurability of the dual projection `PrimalDualState.y`. -/
theorem measurable_primalDualState_y {K d₁ d₂ : ℕ} :
    Measurable (PrimalDualState.y (K := K) (d₁ := d₁) (d₂ := d₂)) :=
  (measurable_fst.comp measurable_snd).comp measurable_primalDualState_tuple

/-- Measurability of the primal multiplier projection `PrimalDualState.dx`. -/
theorem measurable_primalDualState_dx {K d₁ d₂ : ℕ} :
    Measurable (PrimalDualState.dx (K := K) (d₁ := d₁) (d₂ := d₂)) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp measurable_primalDualState_tuple

/-- Measurability of the dual multiplier projection `PrimalDualState.dy`. -/
theorem measurable_primalDualState_dy {K d₁ d₂ : ℕ} :
    Measurable (PrimalDualState.dy (K := K) (d₁ := d₁) (d₂ := d₂)) :=
  (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp measurable_primalDualState_tuple

/-- Measurability of constructing a `PrimalDualState` from measurable component maps. -/
theorem measurable_primalDualState_mk {α : Type*} [MeasurableSpace α] {K d₁ d₂ : ℕ}
    {fx : α → BlockVec K d₁} {fy : α → BlockVec K d₂}
    {fdx : α → BlockVec K d₁} {fdy : α → BlockVec K d₂}
    (hx : Measurable fx) (hy : Measurable fy) (hdx : Measurable fdx) (hdy : Measurable fdy) :
    Measurable (fun a ↦ (⟨fx a, fy a, fdx a, fdy a⟩ : PrimalDualState K d₁ d₂)) := by
  rw [measurable_iff_comap_le, instMeasurableSpacePrimalDualState, MeasurableSpace.comap_comp]
  exact (hx.prodMk (hy.prodMk (hdx.prodMk hdy))).comap_le

/-- `AEMeasurable` for a `PrimalDualState`-valued random variable whose components lie in `L²`. -/
theorem aemeasurable_primalDualState {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K d₁ d₂ : ℕ} {s : Ω → PrimalDualState K d₁ d₂}
    (hx : MemLp (fun ω ↦ (s ω).x) 2 μ) (hy : MemLp (fun ω ↦ (s ω).y) 2 μ)
    (hdx : MemLp (fun ω ↦ (s ω).dx) 2 μ) (hdy : MemLp (fun ω ↦ (s ω).dy) 2 μ) :
    AEMeasurable s μ :=
  (measurable_primalDualState_mk measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
    (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp_aemeasurable
    (hx.aestronglyMeasurable.aemeasurable.prodMk (hy.aestronglyMeasurable.aemeasurable.prodMk
      (hdx.aestronglyMeasurable.aemeasurable.prodMk hdy.aestronglyMeasurable.aemeasurable)))

/-! ### 2. Algorithm 4 (`DAMA`) Coupled Stochastic Trajectory -/

/-- Bundle of random inputs driving Algorithm 4 (**DAMA**). -/
structure DamaRandomInputs (Ω Ξ : Type*) (K d₁ d₂ b₀ B b : ℕ) where
  /-- Initial network primal-dual iterate `(𝒳_0, 𝒴_0, 𝒟_{x,0}, 𝒟_{y,0})`. -/
  init : Ω → PrimalDualState K d₁ d₂
  /-- Initial `b₀`-minibatch sample draws `ℰ_{k,0}` for each agent `k` (`\eqref{1050}`). -/
  initBatch : Ω → Fin K → Fin b₀ → Ξ
  /-- Shared-seed Bernoulli switching indicator `π_i` at round `i` (line 1057). -/
  coin : ℕ → Ω → Bool
  /-- Large-batch draws `ℰ_{k,i}` of size `B` at round `i` (`\eqref{main:DAMA:largebatch}`). -/
  largeBatch : ℕ → Ω → Fin K → Fin B → Ξ
  /-- Mini-batch draws `ℰ'_{k,i}` of size `b` at round `i` (`\eqref{main:DAMA:minibatch}`). -/
  miniBatch : ℕ → Ω → Fin K → Fin b → Ξ

section TrajectoryDefs

variable {Ω Ξ : Type*} {K d₁ d₂ b₀ B b : ℕ} (M : CombinationMatrices K d₁ d₂)
  (gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁)
  (gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂)
  (μx μy β : ℝ) (inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b)

/-- Coupled recursive stochastic execution `(s_i, Mx_i, My_i)` of Algorithm 4 (**DAMA**). -/
def damaStochasticRun : ℕ → Ω → PrimalDualState K d₁ d₂ × BlockVec K d₁ × BlockVec K d₂
  | 0, ω =>
      let s₀ := inp.init ω
      (s₀,
        blockCol fun k ↦
          damaInitGrad (gradXQ k) (blockSlice s₀.x k) (blockSlice s₀.y k) (inp.initBatch ω k),
        blockCol fun k ↦
          damaInitGrad (gradYQ k) (blockSlice s₀.x k) (blockSlice s₀.y k) (inp.initBatch ω k))
  | i + 1, ω =>
      let prev := damaStochasticRun i ω
      let sNext := damaPrimalDualStep M μx μy prev.1 prev.2.1 prev.2.2
      (sNext,
        damaBlockGraceStep gradXQ β (inp.coin i ω) prev.2.1
          prev.1.x sNext.x prev.1.y sNext.y (inp.largeBatch i ω) (inp.miniBatch i ω),
        damaBlockGraceStep gradYQ β (inp.coin i ω) prev.2.2
          prev.1.x sNext.x prev.1.y sNext.y (inp.largeBatch i ω) (inp.miniBatch i ω))

/-- Primal-dual state component `s_i(ω)` along `damaStochasticRun`. -/
def damaRunState (i : ℕ) (ω : Ω) : PrimalDualState K d₁ d₂ :=
  (damaStochasticRun M gradXQ gradYQ μx μy β inp i ω).1

/-- Defining formula for `damaRunState`. -/
theorem damaRunState_def (i : ℕ) (ω : Ω) : damaRunState M gradXQ gradYQ μx μy β inp i ω =
    (damaStochasticRun M gradXQ gradYQ μx μy β inp i ω).1 := by rfl

/-- Stacked primal **GRACE** estimator `Mx_i(ω)` along `damaStochasticRun`. -/
def damaRunMx (i : ℕ) (ω : Ω) : BlockVec K d₁ :=
  (damaStochasticRun M gradXQ gradYQ μx μy β inp i ω).2.1

/-- Defining formula for `damaRunMx`. -/
theorem damaRunMx_def (i : ℕ) (ω : Ω) : damaRunMx M gradXQ gradYQ μx μy β inp i ω =
    (damaStochasticRun M gradXQ gradYQ μx μy β inp i ω).2.1 := by rfl

/-- Stacked dual **GRACE** estimator `My_i(ω)` along `damaStochasticRun`. -/
def damaRunMy (i : ℕ) (ω : Ω) : BlockVec K d₂ :=
  (damaStochasticRun M gradXQ gradYQ μx μy β inp i ω).2.2

/-- Defining formula for `damaRunMy`. -/
theorem damaRunMy_def (i : ℕ) (ω : Ω) : damaRunMy M gradXQ gradYQ μx μy β inp i ω =
    (damaStochasticRun M gradXQ gradYQ μx μy β inp i ω).2.2 := by rfl

@[simp] theorem damaRunState_zero (ω : Ω) :
    damaRunState M gradXQ gradYQ μx μy β inp 0 ω = inp.init ω := by rfl
@[simp] theorem damaRunState_succ (i : ℕ) (ω : Ω) :
    damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω =
      damaPrimalDualStep M μx μy (damaRunState M gradXQ gradYQ μx μy β inp i ω)
        (damaRunMx M gradXQ gradYQ μx μy β inp i ω)
        (damaRunMy M gradXQ gradYQ μx μy β inp i ω) := by rfl

@[simp] theorem damaRunMx_zero (ω : Ω) :
    damaRunMx M gradXQ gradYQ μx μy β inp 0 ω = blockCol fun k ↦
      damaInitGrad (gradXQ k) (blockSlice (inp.init ω).x k) (blockSlice (inp.init ω).y k)
        (inp.initBatch ω k) := by rfl
@[simp] theorem damaRunMx_succ (i : ℕ) (ω : Ω) :
    damaRunMx M gradXQ gradYQ μx μy β inp (i + 1) ω =
      damaBlockGraceStep gradXQ β (inp.coin i ω) (damaRunMx M gradXQ gradYQ μx μy β inp i ω)
        (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
        (inp.largeBatch i ω) (inp.miniBatch i ω) := by rfl

@[simp] theorem damaRunMy_zero (ω : Ω) :
    damaRunMy M gradXQ gradYQ μx μy β inp 0 ω = blockCol fun k ↦
      damaInitGrad (gradYQ k) (blockSlice (inp.init ω).x k) (blockSlice (inp.init ω).y k)
        (inp.initBatch ω k) := by rfl
@[simp] theorem damaRunMy_succ (i : ℕ) (ω : Ω) :
    damaRunMy M gradXQ gradYQ μx μy β inp (i + 1) ω =
      damaBlockGraceStep gradYQ β (inp.coin i ω) (damaRunMy M gradXQ gradYQ μx μy β inp i ω)
        (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
        (inp.largeBatch i ω) (inp.miniBatch i ω) := by rfl

/-- **Trajectory bridge**: `damaRunState` agrees pathwise with `damaTrajectory`. -/
theorem damaRunState_eq_damaTrajectory (i : ℕ) (ω : Ω) :
    damaRunState M gradXQ gradYQ μx μy β inp i ω =
      damaTrajectory M μx μy (inp.init ω) (fun t ↦ damaRunMx M gradXQ gradYQ μx μy β inp t ω)
        (fun t ↦ damaRunMy M gradXQ gradYQ μx μy β inp t ω) i := by
  induction i with
  | zero => simp
  | succ i ih => simp [ih]

/-- Step-`i` history `(s_i, Mx_i, My_i, s_{i+1})` preceding round `i`'s **GRACE** draw. -/
def damaStepHistory (i : ℕ) (ω : Ω) :
    PrimalDualState K d₁ d₂ × BlockVec K d₁ × BlockVec K d₂ × PrimalDualState K d₁ d₂ :=
  (damaRunState M gradXQ gradYQ μx μy β inp i ω, damaRunMx M gradXQ gradYQ μx μy β inp i ω,
    damaRunMy M gradXQ gradYQ μx μy β inp i ω, damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω)

/-- Defining formula for `damaStepHistory`. -/
theorem damaStepHistory_def (i : ℕ) (ω : Ω) : damaStepHistory M gradXQ gradYQ μx μy β inp i ω =
    (damaRunState M gradXQ gradYQ μx μy β inp i ω, damaRunMx M gradXQ gradYQ μx μy β inp i ω,
      damaRunMy M gradXQ gradYQ μx μy β inp i ω,
      damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω) := by rfl

end TrajectoryDefs

/-! ### 3. Local Stochastic Oracle Model & Multi-Batch Sampling Specification -/

/-- Local stochastic gradient oracle model for Assumptions 2 and 3. -/
def LocalOracleAssumption {K d₁ d₂ : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν_data : Fin K → Measure Ξ)
    (gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁)
    (gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂)
    (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂) (L_f σ : ℝ) : Prop :=
  (∀ k, IsProbabilityMeasure (ν_data k)) ∧ 0 < L_f ∧ 0 ≤ σ ∧
    (∀ k x y, MemLp (gradXQ k x y) 2 (ν_data k)) ∧ (∀ k x y, MemLp (gradYQ k x y) 2 (ν_data k)) ∧
    (∀ k x₁ x₂ y₁ y₂, ∫ ξ, ‖gradXQ k x₁ y₁ ξ - gradXQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
      L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) ∧
    (∀ k x₁ x₂ y₁ y₂, ∫ ξ, ‖gradYQ k x₁ y₁ ξ - gradYQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
      L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) ∧
    (∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradXQ k p.1 p.2.1 p.2.2) ∧
    (∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradYQ k p.1 p.2.1 p.2.2) ∧
    (∀ k x y, ∫ ξ, gradXQ k x y ξ ∂(ν_data k) = gradXJ k x y) ∧
    (∀ k x y, ∫ ξ, gradYQ k x y ξ ∂(ν_data k) = gradYJ k x y) ∧
    (∀ k x y, ∫ ξ, ‖gradXQ k x y ξ - gradXJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2) ∧
    (∀ k x y, ∫ ξ, ‖gradYQ k x y ξ - gradYJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2)

/-- Equivalent expanded characterization of `LocalOracleAssumption`. -/
theorem localOracleAssumption_iff {K d₁ d₂ : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν_data : Fin K → Measure Ξ)
    (gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁)
    (gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂)
    (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂) (L_f σ : ℝ) :
    LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ ↔
      (∀ k, IsProbabilityMeasure (ν_data k)) ∧ 0 < L_f ∧ 0 ≤ σ ∧
        (∀ k x y, MemLp (gradXQ k x y) 2 (ν_data k)) ∧
        (∀ k x y, MemLp (gradYQ k x y) 2 (ν_data k)) ∧
        (∀ k x₁ x₂ y₁ y₂, ∫ ξ, ‖gradXQ k x₁ y₁ ξ - gradXQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
          L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) ∧
        (∀ k x₁ x₂ y₁ y₂, ∫ ξ, ‖gradYQ k x₁ y₁ ξ - gradYQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
          L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) ∧
        (∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradXQ k p.1 p.2.1 p.2.2) ∧
        (∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradYQ k p.1 p.2.1 p.2.2) ∧
        (∀ k x y, ∫ ξ, gradXQ k x y ξ ∂(ν_data k) = gradXJ k x y) ∧
        (∀ k x y, ∫ ξ, gradYQ k x y ξ ∂(ν_data k) = gradYJ k x y) ∧
        (∀ k x y, ∫ ξ, ‖gradXQ k x y ξ - gradXJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2) ∧
        (∀ k x y, ∫ ξ, ‖gradYQ k x y ξ - gradYJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2) := by rfl

/-- Genuine i.i.d. data-sampling specification for Algorithm 4 (**DAMA**)
over horizon `T` in online (`isOnline = true`) and finite-sum (`isOnline = false`) regimes. -/
structure DamaStochasticSampling {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} (μ : Measure Ω) (ν_data : Fin K → Measure Ξ)
    (M : CombinationMatrices K d₁ d₂)
    (gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁)
    (gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂)
    (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂)
    (μx μy β p : ℝ) (isOnline : Bool) (T : ℕ)
    (inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b) : Prop where
  /-- Bernoulli switching probability `p ∈ [0, 1]`. -/
  hp : p ∈ Set.Icc (0 : ℝ) 1
  /-- Square-integrability of initial primal iterate `𝒳_0`. -/
  hInitX : MemLp (fun ω ↦ (inp.init ω).x) 2 μ
  /-- Square-integrability of initial dual iterate `𝒴_0`. -/
  hInitY : MemLp (fun ω ↦ (inp.init ω).y) 2 μ
  /-- Consensus initialization `𝒳_0, 𝒴_0 ∈ Consensus` and `𝒟_{x,0} = 0, 𝒟_{y,0} = 0`. -/
  hInitCons : ∀ ω, IsInConsensus (inp.init ω).x ∧ IsInConsensus (inp.init ω).y ∧
    (inp.init ω).dx = 0 ∧ (inp.init ω).dy = 0
  /-- Measurability and `ν_data k` marginal law of initial `b₀`-minibatch draws. -/
  hInitLaw : ∀ k s, Measurable (fun ω ↦ inp.initBatch ω k s) ∧
    μ.map (fun ω ↦ inp.initBatch ω k s) = ν_data k
  /-- Independence of each initial draw from `(𝒳_0, 𝒴_0)`. -/
  hInitInd : ∀ k s, IndepFun (fun ω ↦ ((inp.init ω).x, (inp.init ω).y))
    (fun ω ↦ inp.initBatch ω k s) μ
  /-- Pairwise conditional independence across all `(k, s) ∈ Fin K × Fin b₀` initial draws. -/
  hInitPair : ∀ q₁ q₂ : Fin K × Fin b₀, q₁ ≠ q₂ →
    IndepFun (fun ω ↦ ((inp.init ω).x, (inp.init ω).y, inp.initBatch ω q₁.1 q₁.2))
      (fun ω ↦ inp.initBatch ω q₂.1 q₂.2) μ
  /-- Round-`i` (`i < T`) shared-coin, `b`-minibatch, and online/offline `B`-batch sampling laws. -/
  hStep : ∀ i < T,
    (Measurable (inp.coin i) ∧ μ.real {ω | inp.coin i ω = true} = p ∧
      μ.real {ω | inp.coin i ω = false} = 1 - p ∧
      IndepFun (inp.coin i) (fun ω ↦ (damaStepHistory M gradXQ gradYQ μx μy β inp i ω,
        inp.largeBatch i ω, inp.miniBatch i ω)) μ) ∧
    ((∀ k s, Measurable (fun ω ↦ inp.miniBatch i ω k s) ∧
        μ.map (fun ω ↦ inp.miniBatch i ω k s) = ν_data k) ∧
      (∀ k s, IndepFun (damaStepHistory M gradXQ gradYQ μx μy β inp i)
        (fun ω ↦ inp.miniBatch i ω k s) μ) ∧
      (∀ q₁ q₂ : Fin K × Fin b, q₁ ≠ q₂ →
        IndepFun (fun ω ↦ (damaStepHistory M gradXQ gradYQ μx μy β inp i ω,
            inp.miniBatch i ω q₁.1 q₁.2)) (fun ω ↦ inp.miniBatch i ω q₂.1 q₂.2) μ)) ∧
    (if isOnline then
      (∀ k s, Measurable (fun ω ↦ inp.largeBatch i ω k s) ∧
          μ.map (fun ω ↦ inp.largeBatch i ω k s) = ν_data k) ∧
        (∀ k s, IndepFun (damaStepHistory M gradXQ gradYQ μx μy β inp i)
          (fun ω ↦ inp.largeBatch i ω k s) μ) ∧
        (∀ q₁ q₂ : Fin K × Fin B, q₁ ≠ q₂ →
          IndepFun (fun ω ↦ (damaStepHistory M gradXQ gradYQ μx μy β inp i ω,
              inp.largeBatch i ω q₁.1 q₁.2)) (fun ω ↦ inp.largeBatch i ω q₂.1 q₂.2) μ)
    else
      ∀ ω k,
        batchAvg (fun s : Fin B ↦
            gradXQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
              (inp.largeBatch i ω k s)) =
          gradXJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k) ∧
        batchAvg (fun s : Fin B ↦
            gradYQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
              (inp.largeBatch i ω k s)) =
          gradYJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))

end

end Papers.arxiv_2512_13920
