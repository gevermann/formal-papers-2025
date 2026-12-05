module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
public import TauCeti.Probability.Process.MarkovChain
public import Papers.arxiv_2503_04448.WorkLaws

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.CompletelyMonotone.Laplace.Convolution
import TauCeti.Analysis.CompletelyMonotone.Limits
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.CompoundPoisson.Moments

/-!
# Globally Gated Cycle Time Kernel, LST, and Stationary Law

Markov transition kernel `ggCycleKernel`, functional iteration `deltaIter`, infinite-product
cycle-time Laplace–Stieltjes transform `ggCycleLST`, stationary cycle-time law `cycleLaw` via
Hausdorff–Bernstein–Widder, first and second stationary cycle moments (`meanCycle`, `secondCycle`),
and right/interior differentiability of `ggCycleLST` (`arXiv:2503.04448`, Section 3).

## Main declarations

* `Papers.«arxiv-2503.04448».PollingCircle.αNNReal`, `ggCycleKernel`, `ggCycleMarkovChain`.
* `Papers.«arxiv-2503.04448».PollingCircle.deltaOne`, `deltaIter`, `tsum_deltaIter_le`,
  `tsum_deltaIter_eq_add`.
* `Papers.«arxiv-2503.04448».PollingCircle.laplaceTransform_ggCycleKernel`,
  `laplaceTransform_comp_ggCycleKernel`, `tendsto_laplaceTransform_ggCycleMarkovChain`.
* `Papers.«arxiv-2503.04448».PollingCircle.ggCycleLST`, `ggCycleLST_eq`,
  `isContinuousCompletelyMonotoneOnIoi_ggCycleLST`.
* `Papers.«arxiv-2503.04448».PollingCircle.cycleLaw`, `laplaceTransform_cycleLaw`,
  `ggCycleKernel_comp_cycleLaw`, `cycleLaw_Iio_alpha`, `cycleLaw_singleton_zero`.
* `Papers.«arxiv-2503.04448».PollingCircle.meanCycle`, `secondCycle`, `meanCycle_eq`,
  `secondCycle_eq`, `hasDerivWithinAt_ggCycleLST_Ici`, `hasDerivAt_ggCycleLST`.

## Source correspondence

* Section 2 (`main.tex`, line 103): mean cycle length
  $\mathbb{E}[C] = \alpha / (1 - \rho)$.
* Section 3 (`main.tex`, lines 118–133, 144–146): cycle-time transition equation \eqref{eq:phiCEQ1},
  functional iteration $\delta_i(\omega)$, infinite-product LST $\phi_C(\omega)$, and second
  moment $\mathbb{E}[C^2]$.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

namespace PollingCircle

private lemma integrable_coe_of_integrable_sq {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (h : Integrable (fun c : ℝ≥0 ↦ (c : ℝ) ^ 2) μ) :
    Integrable (fun c : ℝ≥0 ↦ (c : ℝ)) μ := by
  refine ((integrable_const (1 : ℝ)).add h).mono' (by fun_prop) (ae_of_all _ fun c ↦ ?_)
  rw [Real.norm_of_nonneg c.coe_nonneg]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg ((c : ℝ) - 1)]

/-! ### Cycle Transition Kernel and Markov Chain -/

/-- Full-circle travel time $\alpha > 0$ coerced to `ℝ≥0`. -/
def αNNReal (pc : PollingCircle) : ℝ≥0 := ⟨pc.α, pc.hα.le⟩

/-- Definitional formula for `PollingCircle.αNNReal`. -/
theorem αNNReal_def (pc : PollingCircle) : pc.αNNReal = ⟨pc.α, pc.hα.le⟩ := (rfl)

@[simp]
theorem coe_αNNReal (pc : PollingCircle) : (pc.αNNReal : ℝ) = pc.α := by
  rw [αNNReal]; rfl

/-- Positivity of `pc.αNNReal`. -/
theorem αNNReal_pos (pc : PollingCircle) : 0 < pc.αNNReal := pc.hα

/-- One-step globally gated cycle-length transition kernel sending previous cycle length `c`
to $\alpha + W(c)$, where $W(c)$ is total compound Poisson work arriving during time `c`. -/
def ggCycleKernel (pc : PollingCircle) : ProbabilityTheory.Kernel ℝ≥0 ℝ≥0 :=
  Kernel.map ⟨pc.arrivalWorkMeasure, pc.measurable_arrivalWorkMeasure⟩ (fun x ↦ x + pc.αNNReal)

/-- Definitional formula for `PollingCircle.ggCycleKernel`. -/
theorem ggCycleKernel_def (pc : PollingCircle) :
    pc.ggCycleKernel =
      Kernel.map ⟨pc.arrivalWorkMeasure, pc.measurable_arrivalWorkMeasure⟩
        (fun x ↦ x + pc.αNNReal) :=
  (rfl)

/-- Evaluation of `pc.ggCycleKernel c` as a shifted pushforward of `pc.arrivalWorkMeasure c`. -/
theorem ggCycleKernel_apply (pc : PollingCircle) (c : ℝ≥0) :
    pc.ggCycleKernel c = (pc.arrivalWorkMeasure c).map (fun x ↦ x + pc.αNNReal) :=
  Kernel.map_apply _ (by fun_prop) c

/-- `pc.ggCycleKernel` is a Markov kernel. -/
instance instIsMarkovKernelGGCycleKernel (pc : PollingCircle) :
    IsMarkovKernel pc.ggCycleKernel := by
  refine ⟨fun c ↦ ?_⟩
  rw [pc.ggCycleKernel_apply c]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Every transition under `pc.ggCycleKernel` assigns zero mass below $\alpha$. -/
theorem ggCycleKernel_Iio_alpha (pc : PollingCircle) (c : ℝ≥0) :
    pc.ggCycleKernel c (Set.Iio pc.αNNReal) = 0 := by
  rw [pc.ggCycleKernel_apply c, Measure.map_apply (by fun_prop) measurableSet_Iio]
  have hpre : (fun x : ℝ≥0 ↦ x + pc.αNNReal) ⁻¹' Set.Iio pc.αNNReal = ∅ := by
    ext x; simp
  rw [hpre, measure_empty]

/-- Integrability of `(c' : ℝ)` under `pc.ggCycleKernel c`. -/
lemma integrable_coe_ggCycleKernel (pc : PollingCircle) (c : ℝ≥0) :
    Integrable (fun c' : ℝ≥0 ↦ (c' : ℝ)) (pc.ggCycleKernel c) := by
  rw [pc.ggCycleKernel_apply c, integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def, NNReal.coe_add, coe_αNNReal] using
    (pc.integrable_coe_arrivalWorkMeasure c).add (integrable_const pc.α)

/-- Integrability of `(c' : ℝ) ^ 2` under `pc.ggCycleKernel c`. -/
lemma integrable_sq_coe_ggCycleKernel (pc : PollingCircle) (c : ℝ≥0) :
    Integrable (fun c' : ℝ≥0 ↦ (c' : ℝ) ^ 2) (pc.ggCycleKernel c) := by
  rw [pc.ggCycleKernel_apply c, integrable_map_measure (by fun_prop) (by fun_prop)]
  have hadd : Integrable (fun w : ℝ≥0 ↦ (w : ℝ) ^ 2 + 2 * pc.α * (w : ℝ) + pc.α ^ 2)
      (pc.arrivalWorkMeasure c) :=
    ((pc.integrable_sq_coe_arrivalWorkMeasure c).add
      ((pc.integrable_coe_arrivalWorkMeasure c).const_mul (2 * pc.α))).add (integrable_const _)
  refine hadd.congr (ae_of_all _ fun w ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [NNReal.coe_add, coe_αNNReal]
  ring

/-- Conditional mean next-cycle length $\alpha + \rho c$ given current cycle length `c`. -/
theorem integral_coe_ggCycleKernel (pc : PollingCircle) (c : ℝ≥0) :
    ∫ c' : ℝ≥0, (c' : ℝ) ∂(pc.ggCycleKernel c) = pc.α + (c : ℝ) * pc.rho := by
  rw [pc.ggCycleKernel_apply c, integral_map (by fun_prop) (by fun_prop)]
  simp only [NNReal.coe_add, coe_αNNReal]
  rw [integral_add (pc.integrable_coe_arrivalWorkMeasure c) (integrable_const _),
    pc.integral_coe_arrivalWorkMeasure c, integral_const, smul_eq_mul, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_mul, add_comm]

/-- Conditional second moment of the next-cycle length given current cycle length `c`. -/
theorem integral_sq_coe_ggCycleKernel (pc : PollingCircle) (c : ℝ≥0) :
    ∫ c' : ℝ≥0, (c' : ℝ) ^ 2 ∂(pc.ggCycleKernel c) =
      pc.α ^ 2 + 2 * pc.rho * pc.α * (c : ℝ) +
        (c : ℝ) * pc.lam *
          (pc.meanBatch * pc.secondService + pc.secondFactBatch * pc.meanService ^ 2) +
        pc.rho ^ 2 * (c : ℝ) ^ 2 := by
  rw [pc.ggCycleKernel_apply c, integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun w : ℝ≥0 ↦ (((w + pc.αNNReal : ℝ≥0) : ℝ) ^ 2)) =
      fun w : ℝ≥0 ↦ (w : ℝ) ^ 2 + 2 * pc.α * (w : ℝ) + pc.α ^ 2 := by
    ext w; rw [NNReal.coe_add, coe_αNNReal]; ring
  have h12 : Integrable (fun w : ℝ≥0 ↦ (w : ℝ) ^ 2 + 2 * pc.α * (w : ℝ))
      (pc.arrivalWorkMeasure c) :=
    (pc.integrable_sq_coe_arrivalWorkMeasure c).add
      ((pc.integrable_coe_arrivalWorkMeasure c).const_mul (2 * pc.α))
  rw [heq, integral_add h12 (integrable_const _),
    integral_add (pc.integrable_sq_coe_arrivalWorkMeasure c)
      ((pc.integrable_coe_arrivalWorkMeasure c).const_mul (2 * pc.α)),
    integral_const_mul, pc.integral_sq_coe_arrivalWorkMeasure c,
    pc.integral_coe_arrivalWorkMeasure c, integral_const, smul_eq_mul, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_mul]
  ring

/-- Path law of the globally gated cycle-length Markov chain starting from initial law `ν₀`. -/
def ggCycleMarkovChain (pc : PollingCircle) (ν₀ : Measure ℝ≥0) : Measure (ℕ → ℝ≥0) :=
  TauCeti.Probability.markovChainLaw ν₀ pc.ggCycleKernel

/-- Definitional formula for `PollingCircle.ggCycleMarkovChain`. -/
theorem ggCycleMarkovChain_def (pc : PollingCircle) (ν₀ : Measure ℝ≥0) :
    pc.ggCycleMarkovChain ν₀ = TauCeti.Probability.markovChainLaw ν₀ pc.ggCycleKernel := (rfl)

/-- `pc.ggCycleMarkovChain ν₀` is a probability measure when `ν₀` is a probability measure. -/
instance instIsProbabilityMeasureGGCycleMarkovChain (pc : PollingCircle) (ν₀ : Measure ℝ≥0)
    [IsProbabilityMeasure ν₀] : IsProbabilityMeasure (pc.ggCycleMarkovChain ν₀) := by
  rw [ggCycleMarkovChain_def]; infer_instance

/-! ### Functional Iteration $\delta_i$ -/

/-- One-step LST argument map $\delta_1(\omega) = \lambda (1 - \tilde{K}(\phi_B(\omega)))$. -/
def deltaOne (pc : PollingCircle) (ω : ℝ) : ℝ := pc.lam * (1 - pc.pgfK (pc.lstB ω))

/-- Definitional formula for `PollingCircle.deltaOne`. -/
theorem deltaOne_def (pc : PollingCircle) (ω : ℝ) :
    pc.deltaOne ω = pc.lam * (1 - pc.pgfK (pc.lstB ω)) := (rfl)

/-- Iterated LST argument map $\delta_i(\omega)$ defined by $\delta_0(\omega) = \omega$ and
$\delta_{i+1}(\omega) = \delta_1(\delta_i(\omega))$. -/
def deltaIter (pc : PollingCircle) : ℕ → ℝ → ℝ
  | 0, ω => ω
  | n + 1, ω => pc.deltaOne (pc.deltaIter n ω)

@[simp]
theorem deltaIter_zero (pc : PollingCircle) (ω : ℝ) : pc.deltaIter 0 ω = ω := by
  rw [deltaIter]

/-- One-step recurrence $\delta_{n+1}(\omega) = \delta_1(\delta_n(\omega))$. -/
theorem deltaIter_succ (pc : PollingCircle) (n : ℕ) (ω : ℝ) :
    pc.deltaIter (n + 1) ω = pc.deltaOne (pc.deltaIter n ω) := by
  rw [deltaIter]

/-- Semigroup shift identity $\delta_{n+1}(\omega) = \delta_n(\delta_1(\omega))$. -/
theorem deltaIter_succ_comp (pc : PollingCircle) (n : ℕ) (ω : ℝ) :
    pc.deltaIter (n + 1) ω = pc.deltaIter n (pc.deltaOne ω) := by
  induction n with
  | zero => rw [deltaIter_succ, deltaIter_zero, deltaIter_zero]
  | succ n ih => rw [deltaIter_succ, ih, ← deltaIter_succ]

@[simp]
theorem deltaOne_zero (pc : PollingCircle) : pc.deltaOne 0 = 0 := by
  rw [deltaOne_def, lstB_zero, pgfK_one, sub_self, mul_zero]

@[simp]
theorem deltaIter_zero_arg (pc : PollingCircle) (n : ℕ) : pc.deltaIter n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [deltaIter_succ, ih, deltaOne_zero]

/-- Nonnegativity of $\delta_1(\omega)$ for $\omega \ge 0$. -/
theorem deltaOne_nonneg (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) : 0 ≤ pc.deltaOne ω := by
  have hB0 : 0 ≤ pc.lstB ω := pc.lstB_nonneg ω
  have hB1 : pc.lstB ω ≤ 1 := pc.lstB_le_one hω
  have hK1 : pc.pgfK (pc.lstB ω) ≤ 1 := pc.pgfK_le_one (abs_le.mpr ⟨by linarith, hB1⟩)
  rw [deltaOne_def]
  exact mul_nonneg pc.hlam.le (sub_nonneg.mpr hK1)

/-- Linear contraction bound $\delta_1(\omega) \le \rho \omega$ for $\omega \ge 0$. -/
theorem deltaOne_le (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) :
    pc.deltaOne ω ≤ pc.rho * ω := by
  have h1 : 1 - pc.pgfK (pc.lstB ω) ≤ pc.meanBatch * (1 - pc.lstB ω) :=
    pc.one_sub_pgfK_le (pc.lstB_nonneg ω) (pc.lstB_le_one hω)
  have h2 : 1 - pc.lstB ω ≤ pc.meanService * ω := pc.one_sub_lstB_le hω
  calc pc.deltaOne ω
        = pc.lam * (1 - pc.pgfK (pc.lstB ω)) := pc.deltaOne_def ω
    _ ≤ pc.lam * (pc.meanBatch * (1 - pc.lstB ω)) := mul_le_mul_of_nonneg_left h1 pc.hlam.le
    _ ≤ pc.lam * (pc.meanBatch * (pc.meanService * ω)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 pc.meanBatch_pos.le) pc.hlam.le
    _ = pc.rho * ω := by rw [rho_def]; ring

/-- Nonnegativity of $\delta_n(\omega)$ for $\omega \ge 0$. -/
theorem deltaIter_nonneg (pc : PollingCircle) (n : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    0 ≤ pc.deltaIter n ω := by
  induction n with
  | zero => exact hω
  | succ n ih => exact pc.deltaOne_nonneg ih

/-- Geometric bound $\delta_n(\omega) \le \rho^n \omega$ for $\omega \ge 0$. -/
theorem deltaIter_le (pc : PollingCircle) (n : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    pc.deltaIter n ω ≤ pc.rho ^ n * ω := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc pc.deltaIter (n + 1) ω
            = pc.deltaOne (pc.deltaIter n ω) := pc.deltaIter_succ n ω
        _ ≤ pc.rho * pc.deltaIter n ω := pc.deltaOne_le (pc.deltaIter_nonneg n hω)
        _ ≤ pc.rho * (pc.rho ^ n * ω) := mul_le_mul_of_nonneg_left ih pc.rho_pos.le
        _ = pc.rho ^ (n + 1) * ω := by rw [pow_succ']; ring

/-- Summability of $\sum_{i=0}^\infty \delta_i(\omega)$ for $\omega \ge 0$. -/
theorem summable_deltaIter (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) :
    Summable fun i : ℕ ↦ pc.deltaIter i ω := by
  have hgeom : Summable fun i : ℕ ↦ pc.rho ^ i * ω :=
    (summable_geometric_of_lt_one pc.rho_pos.le pc.rho_lt_one).mul_right ω
  exact Summable.of_nonneg_of_le (fun i ↦ pc.deltaIter_nonneg i hω)
    (fun i ↦ pc.deltaIter_le i hω) hgeom

/-- Nonnegativity of $\sum_{i=0}^\infty \delta_i(\omega)$ for $\omega \ge 0$. -/
theorem tsum_deltaIter_nonneg (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) :
    0 ≤ ∑' i : ℕ, pc.deltaIter i ω :=
  tsum_nonneg fun i ↦ pc.deltaIter_nonneg i hω

/-- Geometric upper bound $\sum_{i=0}^\infty \delta_i(\omega) \le \omega / (1 - \rho)$ for
$\omega \ge 0$. -/
theorem tsum_deltaIter_le (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) :
    ∑' i : ℕ, pc.deltaIter i ω ≤ ω / (1 - pc.rho) := by
  have hgeom : Summable fun i : ℕ ↦ pc.rho ^ i * ω :=
    (summable_geometric_of_lt_one pc.rho_pos.le pc.rho_lt_one).mul_right ω
  calc ∑' i : ℕ, pc.deltaIter i ω
        ≤ ∑' i : ℕ, pc.rho ^ i * ω :=
          (pc.summable_deltaIter hω).tsum_le_tsum (fun i ↦ pc.deltaIter_le i hω) hgeom
    _ = (∑' i : ℕ, pc.rho ^ i) * ω := tsum_mul_right
    _ = (1 - pc.rho)⁻¹ * ω := by rw [tsum_geometric_of_lt_one pc.rho_pos.le pc.rho_lt_one]
    _ = ω / (1 - pc.rho) := by rw [div_eq_inv_mul, mul_comm]

/-- Head-tail decomposition $\sum_{i=0}^\infty \delta_i(\omega) =
\omega + \sum_{i=0}^\infty \delta_i(\delta_1(\omega))$ for $\omega \ge 0$. -/
theorem tsum_deltaIter_eq_add (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) :
    ∑' i : ℕ, pc.deltaIter i ω = ω + ∑' i : ℕ, pc.deltaIter i (pc.deltaOne ω) := by
  rw [(pc.summable_deltaIter hω).tsum_eq_zero_add, deltaIter_zero]
  congr 1; exact tsum_congr fun i ↦ pc.deltaIter_succ_comp i ω

/-! ### Cycle LST Functional Equation, Convergence, and Stationary `cycleLaw` -/

/-- Laplace–Stieltjes transform of one transition step `pc.ggCycleKernel c` at $\omega \ge 0$. -/
theorem laplaceTransform_ggCycleKernel (pc : PollingCircle) (c : ℝ≥0) {ω : ℝ} (hω : 0 ≤ ω) :
    TauCeti.laplaceTransform (pc.ggCycleKernel c) ω =
      Real.exp (-(ω * pc.α)) * Real.exp (-((c : ℝ) * pc.deltaOne ω)) := by
  rw [pc.ggCycleKernel_apply c, TauCeti.laplaceTransform_map_add_const, coe_αNNReal,
    pc.laplaceTransform_arrivalWorkMeasure c hω, deltaOne_def]
  congr 1; ring_nf

/-- One-step cycle LST relation \eqref{eq:phiCEQ1} for any finite initial law $\nu$. -/
theorem laplaceTransform_comp_ggCycleKernel (pc : PollingCircle) (ν : Measure ℝ≥0)
    [IsFiniteMeasure ν] {ω : ℝ} (hω : 0 ≤ ω) :
    TauCeti.laplaceTransform (pc.ggCycleKernel ∘ₘ ν) ω =
      Real.exp (-(ω * pc.α)) * TauCeti.laplaceTransform ν (pc.deltaOne ω) := by
  rw [TauCeti.laplaceTransform_apply,
    Measure.integral_bind pc.ggCycleKernel.measurable.aemeasurable
      (TauCeti.integrable_exp_neg_mul (pc.ggCycleKernel ∘ₘ ν) hω)]
  simp_rw [← TauCeti.laplaceTransform_apply, pc.laplaceTransform_ggCycleKernel _ hω]
  rw [integral_const_mul, TauCeti.laplaceTransform_apply]
  congr 1; refine integral_congr_ae (ae_of_all _ fun c ↦ by dsimp only; rw [mul_comm])

/-- Time-step recursion \eqref{eq:phiCEQ1} for the Laplace–Stieltjes transform along the
globally gated cycle Markov chain. -/
theorem laplaceTransform_ggCycleMarkovChain_succ (pc : PollingCircle) (ν₀ : Measure ℝ≥0)
    [IsFiniteMeasure ν₀] (n : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    TauCeti.laplaceTransform ((pc.ggCycleMarkovChain ν₀).map fun w ↦ w (n + 1)) ω =
      Real.exp (-(ω * pc.α)) *
        TauCeti.laplaceTransform ((pc.ggCycleMarkovChain ν₀).map fun w ↦ w n) (pc.deltaOne ω) := by
  rw [ggCycleMarkovChain_def, TauCeti.Probability.markovChainLaw_map_eval_succ]
  have hfin : IsFiniteMeasure
      ((TauCeti.Probability.markovChainLaw ν₀ pc.ggCycleKernel).map fun w ↦ w n) :=
    Measure.isFiniteMeasure_map _ _
  exact pc.laplaceTransform_comp_ggCycleKernel _ hω

/-- Infinite-product Laplace–Stieltjes transform
$\phi_C(\omega) = \exp(-\alpha \sum_{i=0}^\infty \delta_i(\omega))$ of the stationary cycle time
under the globally gated discipline. -/
def ggCycleLST (pc : PollingCircle) (ω : ℝ) : ℝ :=
  Real.exp (-(pc.α * ∑' i : ℕ, pc.deltaIter i ω))

/-- Definitional formula for `PollingCircle.ggCycleLST`. -/
theorem ggCycleLST_def (pc : PollingCircle) (ω : ℝ) :
    pc.ggCycleLST ω = Real.exp (-(pc.α * ∑' i : ℕ, pc.deltaIter i ω)) := (rfl)

@[simp]
theorem ggCycleLST_zero (pc : PollingCircle) : pc.ggCycleLST 0 = 1 := by
  simp [ggCycleLST_def]

/-- Strict positivity of `pc.ggCycleLST ω`. -/
theorem ggCycleLST_pos (pc : PollingCircle) (ω : ℝ) : 0 < pc.ggCycleLST ω :=
  Real.exp_pos _

/-- Upper bound `pc.ggCycleLST ω ≤ 1` for $\omega \ge 0$. -/
theorem ggCycleLST_le_one (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) : pc.ggCycleLST ω ≤ 1 := by
  rw [ggCycleLST_def, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg pc.hα.le (pc.tsum_deltaIter_nonneg hω)

/-- Functional equation $\phi_C(\omega) = \exp(-\omega\alpha)\phi_C(\delta_1(\omega))$ for
$\omega \ge 0$. -/
theorem ggCycleLST_eq (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) :
    pc.ggCycleLST ω = Real.exp (-(ω * pc.α)) * pc.ggCycleLST (pc.deltaOne ω) := by
  rw [ggCycleLST_def, ggCycleLST_def, pc.tsum_deltaIter_eq_add hω, mul_add, neg_add, Real.exp_add]
  congr 2; ring

private lemma laplaceTransform_ggCycleMarkovChain (pc : PollingCircle) (ν₀ : Measure ℝ≥0)
    [IsFiniteMeasure ν₀] (n : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    TauCeti.laplaceTransform ((pc.ggCycleMarkovChain ν₀).map fun w ↦ w n) ω =
      Real.exp (-(pc.α * ∑ i ∈ Finset.range n, pc.deltaIter i ω)) *
        TauCeti.laplaceTransform ν₀ (pc.deltaIter n ω) := by
  induction n generalizing ω with
  | zero =>
      rw [ggCycleMarkovChain_def, TauCeti.Probability.markovChainLaw_map_eval_zero]
      simp
  | succ n ih =>
      rw [pc.laplaceTransform_ggCycleMarkovChain_succ ν₀ n hω, ih (pc.deltaOne_nonneg hω),
        ← mul_assoc, ← Real.exp_add, Finset.sum_range_succ']
      simp_rw [pc.deltaIter_succ_comp _ ω]
      rw [deltaIter_zero]
      congr 3; ring

/-- Convergence of the finite-horizon cycle-time LSTs along the Markov chain to `pc.ggCycleLST`
for any initial probability law `ν₀`. -/
theorem tendsto_laplaceTransform_ggCycleMarkovChain (pc : PollingCircle) (ν₀ : Measure ℝ≥0)
    [IsProbabilityMeasure ν₀] {ω : ℝ} (hω : 0 ≤ ω) :
    Tendsto (fun n ↦ TauCeti.laplaceTransform ((pc.ggCycleMarkovChain ν₀).map fun w ↦ w n) ω)
      atTop (𝓝 (pc.ggCycleLST ω)) := by
  have heq : (fun n ↦ TauCeti.laplaceTransform ((pc.ggCycleMarkovChain ν₀).map fun w ↦ w n) ω) =
      fun n ↦ Real.exp (-(pc.α * ∑ i ∈ Finset.range n, pc.deltaIter i ω)) *
        TauCeti.laplaceTransform ν₀ (pc.deltaIter n ω) :=
    funext fun n ↦ pc.laplaceTransform_ggCycleMarkovChain ν₀ n hω
  rw [heq]
  have hsum : Tendsto (fun n ↦ Real.exp (-(pc.α * ∑ i ∈ Finset.range n, pc.deltaIter i ω)))
      atTop (𝓝 (pc.ggCycleLST ω)) := by
    rw [ggCycleLST_def]
    exact (Real.continuous_exp.tendsto _).comp
      (((pc.summable_deltaIter hω).hasSum.tendsto_sum_nat.const_mul pc.α).neg)
  have hdelta_zero : Tendsto (fun n ↦ pc.deltaIter n ω) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n ↦ pc.rho ^ n * ω) atTop (𝓝 (0 * ω)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one pc.rho_pos.le pc.rho_lt_one).mul_const ω
    rw [zero_mul] at hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun n ↦ pc.deltaIter_nonneg n hω) (fun n ↦ pc.deltaIter_le n hω)
  have hcont : ContinuousWithinAt (TauCeti.laplaceTransform ν₀) (Set.Ici 0) 0 :=
    (TauCeti.continuousOn_Ici_laplaceTransform ν₀).continuousWithinAt (Set.mem_Ici.mpr le_rfl)
  have hnu : Tendsto (fun n ↦ TauCeti.laplaceTransform ν₀ (pc.deltaIter n ω)) atTop (𝓝 1) := by
    have hlim0 : Tendsto (fun n ↦ TauCeti.laplaceTransform ν₀ (pc.deltaIter n ω)) atTop
        (𝓝 (TauCeti.laplaceTransform ν₀ 0)) :=
      hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdelta_zero
        (Eventually.of_forall fun n ↦ Set.mem_Ici.mpr (pc.deltaIter_nonneg n hω)))
    simpa [TauCeti.laplaceTransform_zero] using hlim0
  simpa only [mul_one] using hsum.mul hnu

/-- `pc.ggCycleLST` is continuous on `[0, ∞)` and completely monotone on `(0, ∞)`. -/
theorem isContinuousCompletelyMonotoneOnIoi_ggCycleLST (pc : PollingCircle) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi pc.ggCycleLST := by
  let F : ℕ → ℝ → ℝ := fun n ω ↦
    TauCeti.laplaceTransform ((pc.ggCycleMarkovChain (Measure.dirac 0)).map fun w ↦ w n) ω
  have hF : ∀ n : ℕ, TauCeti.IsCompletelyMonotoneOnIoi (F n) := fun n ↦ by
    have hfin : IsFiniteMeasure ((pc.ggCycleMarkovChain (Measure.dirac 0)).map fun w ↦ w n) :=
      Measure.isFiniteMeasure_map _ _
    exact (TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform _).isCompletelyMonotoneOnIoi
  have hlim : ∀ ω : ℝ, 0 < ω → Tendsto (fun n ↦ F n ω) atTop (𝓝 (pc.ggCycleLST ω)) :=
    fun ω hω ↦ pc.tendsto_laplaceTransform_ggCycleMarkovChain (Measure.dirac 0) hω.le
  have hzero : ContinuousWithinAt pc.ggCycleLST (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, ggCycleLST_zero]
    have hlow : Tendsto (fun ω : ℝ ↦ Real.exp (-(pc.α * ω / (1 - pc.rho)))) (𝓝[Set.Ici 0] 0)
        (𝓝 1) := by
      have h : ContinuousAt (fun ω : ℝ ↦ Real.exp (-(pc.α * ω / (1 - pc.rho)))) 0 := by fun_prop
      simpa using h.continuousWithinAt.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ω hω
      rw [ggCycleLST_def, Real.exp_le_exp, neg_le_neg_iff]
      calc pc.α * ∑' i : ℕ, pc.deltaIter i ω
            ≤ pc.α * (ω / (1 - pc.rho)) :=
              mul_le_mul_of_nonneg_left (pc.tsum_deltaIter_le hω) pc.hα.le
        _ = pc.α * ω / (1 - pc.rho) := by ring
    · filter_upwards [self_mem_nhdsWithin] with ω hω
      exact pc.ggCycleLST_le_one hω
  exact TauCeti.isContinuousCompletelyMonotoneOnIoi_of_tendsto (Eventually.of_forall hF) hlim hzero

/-- Stationary cycle-length probability law $C \sim \text{cycleLaw}$ under the globally gated
discipline, obtained via the Hausdorff–Bernstein–Widder theorem from `pc.ggCycleLST`. -/
def cycleLaw (pc : PollingCircle) : Measure ℝ≥0 :=
  TauCeti.bernsteinMeasure pc.ggCycleLST

/-- Definitional formula for `PollingCircle.cycleLaw`. -/
theorem cycleLaw_def (pc : PollingCircle) :
    pc.cycleLaw = TauCeti.bernsteinMeasure pc.ggCycleLST := (rfl)

/-- `pc.cycleLaw` is a probability measure on `ℝ≥0`. -/
instance instIsProbabilityMeasureCycleLaw (pc : PollingCircle) :
    IsProbabilityMeasure pc.cycleLaw := by
  rw [cycleLaw_def]
  exact TauCeti.isProbabilityMeasure_bernsteinMeasure
    pc.isContinuousCompletelyMonotoneOnIoi_ggCycleLST pc.ggCycleLST_zero

/-- The Laplace–Stieltjes transform of `pc.cycleLaw` equals `pc.ggCycleLST` on `[0, ∞)`. -/
theorem laplaceTransform_cycleLaw (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) :
    TauCeti.laplaceTransform pc.cycleLaw ω = pc.ggCycleLST ω := by
  rw [cycleLaw_def]
  exact TauCeti.laplaceTransform_bernsteinMeasure
    pc.isContinuousCompletelyMonotoneOnIoi_ggCycleLST hω

/-- Stationarity of `pc.cycleLaw` under the globally gated cycle kernel `pc.ggCycleKernel`. -/
theorem ggCycleKernel_comp_cycleLaw (pc : PollingCircle) :
    pc.ggCycleKernel ∘ₘ pc.cycleLaw = pc.cycleLaw := by
  refine TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ ?_
  rw [pc.laplaceTransform_comp_ggCycleKernel pc.cycleLaw (Nat.cast_nonneg n),
    pc.laplaceTransform_cycleLaw (pc.deltaOne_nonneg (Nat.cast_nonneg n)),
    ← pc.ggCycleLST_eq (Nat.cast_nonneg n), pc.laplaceTransform_cycleLaw (Nat.cast_nonneg n)]

/-- `pc.cycleLaw` assigns zero mass to `[0, \alpha)`. -/
theorem cycleLaw_Iio_alpha (pc : PollingCircle) : pc.cycleLaw (Set.Iio pc.αNNReal) = 0 := by
  rw [← pc.ggCycleKernel_comp_cycleLaw,
    Measure.bind_apply measurableSet_Iio pc.ggCycleKernel.aemeasurable]
  simp_rw [pc.ggCycleKernel_Iio_alpha]
  simp

/-- `pc.cycleLaw` has no atom at `0`. -/
theorem cycleLaw_singleton_zero (pc : PollingCircle) : pc.cycleLaw {0} = 0 :=
  measure_mono_null (Set.singleton_subset_iff.mpr pc.αNNReal_pos) pc.cycleLaw_Iio_alpha

/-! ### Cycle Moments and Differentiability of `ggCycleLST` -/

private lemma integrable_coe_comp_ggCycleKernel (pc : PollingCircle) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure μ] (hμ : Integrable (fun c : ℝ≥0 ↦ (c : ℝ)) μ) :
    Integrable (fun c : ℝ≥0 ↦ (c : ℝ)) (pc.ggCycleKernel ∘ₘ μ) := by
  rw [Measure.integrable_bind_iff pc.ggCycleKernel.measurable (by fun_prop)]
  refine ⟨ae_of_all _ pc.integrable_coe_ggCycleKernel, ?_⟩
  have heq : (fun c : ℝ≥0 ↦ ∫ c' : ℝ≥0, ‖(c' : ℝ)‖ ∂pc.ggCycleKernel c) =
      fun c : ℝ≥0 ↦ pc.α + (c : ℝ) * pc.rho := by
    ext c
    simp_rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact pc.integral_coe_ggCycleKernel c
  rw [heq]
  exact (integrable_const pc.α).add (hμ.mul_const pc.rho)

private lemma integrable_sq_coe_comp_ggCycleKernel (pc : PollingCircle) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure μ] (hμ : Integrable (fun c : ℝ≥0 ↦ (c : ℝ) ^ 2) μ) :
    Integrable (fun c : ℝ≥0 ↦ (c : ℝ) ^ 2) (pc.ggCycleKernel ∘ₘ μ) := by
  have hμ₁ : Integrable (fun c : ℝ≥0 ↦ (c : ℝ)) μ := integrable_coe_of_integrable_sq hμ
  rw [Measure.integrable_bind_iff pc.ggCycleKernel.measurable (by fun_prop)]
  refine ⟨ae_of_all _ pc.integrable_sq_coe_ggCycleKernel, ?_⟩
  have heq : (fun c : ℝ≥0 ↦ ∫ c' : ℝ≥0, ‖(c' : ℝ) ^ 2‖ ∂pc.ggCycleKernel c) =
      fun c : ℝ≥0 ↦ pc.α ^ 2 + 2 * pc.rho * pc.α * (c : ℝ) +
        (c : ℝ) * pc.lam *
          (pc.meanBatch * pc.secondService + pc.secondFactBatch * pc.meanService ^ 2) +
        pc.rho ^ 2 * (c : ℝ) ^ 2 := by
    ext c
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pc.integral_sq_coe_ggCycleKernel c
  rw [heq]
  exact (((integrable_const _).add (hμ₁.const_mul _)).add
    ((hμ₁.mul_const _).mul_const _)).add (hμ.const_mul _)

private lemma integral_one_sub_exp_div_sq {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {h : ℝ}
    (hh : 0 < h) :
    ∫ c : ℝ≥0, ((1 - Real.exp (-(h * (c : ℝ)))) / h) ^ 2 ∂μ =
      (1 - 2 * TauCeti.laplaceTransform μ h + TauCeti.laplaceTransform μ (2 * h)) / h ^ 2 := by
  have hint1 : Integrable (fun c : ℝ≥0 ↦ Real.exp (-(h * (c : ℝ)))) μ :=
    TauCeti.integrable_exp_neg_mul μ hh.le
  have hint2 : Integrable (fun c : ℝ≥0 ↦ Real.exp (-((2 * h) * (c : ℝ)))) μ :=
    TauCeti.integrable_exp_neg_mul μ (by positivity)
  have heq : (fun c : ℝ≥0 ↦ ((1 - Real.exp (-(h * (c : ℝ)))) / h) ^ 2) =
      fun c : ℝ≥0 ↦ (1 - 2 * Real.exp (-(h * (c : ℝ))) +
        Real.exp (-((2 * h) * (c : ℝ)))) / h ^ 2 := by
    ext c
    have hexp2 : Real.exp (-(h * (c : ℝ))) ^ 2 = Real.exp (-((2 * h) * (c : ℝ))) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc ((1 - Real.exp (-(h * (c : ℝ)))) / h) ^ 2
          = (1 - 2 * Real.exp (-(h * (c : ℝ))) + Real.exp (-(h * (c : ℝ))) ^ 2) / h ^ 2 := by
            ring
      _ = (1 - 2 * Real.exp (-(h * (c : ℝ))) + Real.exp (-((2 * h) * (c : ℝ)))) / h ^ 2 := by
            rw [hexp2]
  have hint12 : Integrable (fun c : ℝ≥0 ↦ 1 - 2 * Real.exp (-(h * (c : ℝ)))) μ :=
    (integrable_const (1 : ℝ)).sub (hint1.const_mul 2)
  rw [heq, integral_div]
  change (∫ c : ℝ≥0, ((1 - 2 * Real.exp (-(h * (c : ℝ)))) +
      Real.exp (-((2 * h) * (c : ℝ)))) ∂μ) / h ^ 2 = _
  rw [integral_add hint12 hint2]
  change ((∫ c : ℝ≥0, ((1 : ℝ) - 2 * Real.exp (-(h * (c : ℝ)))) ∂μ) +
      ∫ c : ℝ≥0, Real.exp (-((2 * h) * (c : ℝ))) ∂μ) / h ^ 2 = _
  rw [integral_sub (integrable_const (1 : ℝ)) (hint1.const_mul 2), integral_const_mul,
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    ← TauCeti.laplaceTransform_apply, ← TauCeti.laplaceTransform_apply]

private lemma ggCycleMarkovChain_dirac_moments_le (pc : PollingCircle) (n : ℕ) :
    let ν : Measure ℝ≥0 := (pc.ggCycleMarkovChain (Measure.dirac 0)).map fun w ↦ w n
    let K₂ : ℝ :=
      pc.lam * (pc.meanBatch * pc.secondService + pc.secondFactBatch * pc.meanService ^ 2)
    let M₁ : ℝ := pc.α / (1 - pc.rho)
    let B₂ : ℝ := (pc.α ^ 2 + (2 * pc.rho * pc.α + K₂) * M₁) / (1 - pc.rho ^ 2)
    Integrable (fun c : ℝ≥0 ↦ (c : ℝ) ^ 2) ν ∧
      (∫ c : ℝ≥0, (c : ℝ) ∂ν ≤ M₁) ∧
      (∫ c : ℝ≥0, (c : ℝ) ^ 2 ∂ν ≤ B₂) := by
  dsimp only
  let ν : ℕ → Measure ℝ≥0 := fun k ↦ (pc.ggCycleMarkovChain (Measure.dirac 0)).map fun w ↦ w k
  let K₂ : ℝ := pc.lam * (pc.meanBatch * pc.secondService + pc.secondFactBatch * pc.meanService ^ 2)
  let M₁ : ℝ := pc.α / (1 - pc.rho)
  have h1_rho2 : 0 < 1 - pc.rho ^ 2 := by nlinarith [pc.rho_pos, pc.rho_lt_one]
  let B₂ : ℝ := (pc.α ^ 2 + (2 * pc.rho * pc.α + K₂) * M₁) / (1 - pc.rho ^ 2)
  have hK₂ : 0 ≤ K₂ :=
    mul_nonneg pc.hlam.le (add_nonneg (mul_nonneg pc.meanBatch_pos.le pc.secondService_nonneg)
      (mul_nonneg pc.secondFactBatch_nonneg (sq_nonneg _)))
  have hM₁ : 0 ≤ M₁ := div_nonneg pc.hα.le pc.one_sub_rho_pos.le
  have hB₂ : 0 ≤ B₂ := div_nonneg (add_nonneg (sq_nonneg _)
    (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two pc.rho_pos.le) pc.hα.le) hK₂)
      hM₁)) h1_rho2.le
  have hprob : ∀ k : ℕ, IsProbabilityMeasure (ν k) := fun k ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).mpr inferInstance
  induction n with
  | zero =>
      have h0 : ν 0 = Measure.dirac 0 := by
        simp only [ν, ggCycleMarkovChain_def, TauCeti.Probability.markovChainLaw_map_eval_zero]
      change Integrable (fun c : ℝ≥0 ↦ (c : ℝ) ^ 2) (ν 0) ∧
        (∫ c : ℝ≥0, (c : ℝ) ∂(ν 0) ≤ M₁) ∧ (∫ c : ℝ≥0, (c : ℝ) ^ 2 ∂(ν 0) ≤ B₂)
      rw [h0]
      refine ⟨integrable_dirac eNorm_lt_top, ?_, ?_⟩
      · simpa using hM₁
      · simpa using hB₂
  | succ k ih =>
      have hpk := hprob k
      have hsucc : ν (k + 1) = pc.ggCycleKernel ∘ₘ ν k := by
        simp only [ν, ggCycleMarkovChain_def, TauCeti.Probability.markovChainLaw_map_eval_succ]
      change Integrable (fun c : ℝ≥0 ↦ (c : ℝ) ^ 2) (ν (k + 1)) ∧
        (∫ c : ℝ≥0, (c : ℝ) ∂(ν (k + 1)) ≤ M₁) ∧ (∫ c : ℝ≥0, (c : ℝ) ^ 2 ∂(ν (k + 1)) ≤ B₂)
      rw [hsucc]
      have hcoe_k : Integrable (fun c : ℝ≥0 ↦ (c : ℝ)) (ν k) :=
        integrable_coe_of_integrable_sq ih.1
      have hsq_s : Integrable (fun c : ℝ≥0 ↦ (c : ℝ) ^ 2) (pc.ggCycleKernel ∘ₘ ν k) :=
        pc.integrable_sq_coe_comp_ggCycleKernel (ν k) ih.1
      have hcoe_s : Integrable (fun c : ℝ≥0 ↦ (c : ℝ)) (pc.ggCycleKernel ∘ₘ ν k) :=
        pc.integrable_coe_comp_ggCycleKernel (ν k) hcoe_k
      refine ⟨hsq_s, ?_, ?_⟩
      · rw [Measure.integral_bind pc.ggCycleKernel.measurable.aemeasurable hcoe_s]
        simp_rw [pc.integral_coe_ggCycleKernel]
        rw [integral_add (integrable_const _) (hcoe_k.mul_const _), integral_mul_const,
          integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
        have hstep : pc.α + (∫ c : ℝ≥0, (c : ℝ) ∂(ν k)) * pc.rho ≤ pc.α + M₁ * pc.rho := by
          gcongr
          · exact pc.rho_pos.le
          · exact ih.2.1
        have hM1_eq : pc.α + M₁ * pc.rho = M₁ := by
          dsimp only [M₁]; field_simp [pc.one_sub_rho_pos.ne']; ring
        linarith [hstep, hM1_eq]
      · rw [Measure.integral_bind pc.ggCycleKernel.measurable.aemeasurable hsq_s]
        have heq : (fun c : ℝ≥0 ↦ ∫ c' : ℝ≥0, (c' : ℝ) ^ 2 ∂pc.ggCycleKernel c) =
            fun c : ℝ≥0 ↦ (pc.α ^ 2 + (2 * pc.rho * pc.α + K₂) * (c : ℝ)) +
              pc.rho ^ 2 * (c : ℝ) ^ 2 := by
          ext c; rw [pc.integral_sq_coe_ggCycleKernel c]; dsimp only [K₂]; ring
        have hlin : Integrable (fun c : ℝ≥0 ↦ pc.α ^ 2 + (2 * pc.rho * pc.α + K₂) * (c : ℝ))
            (ν k) := (integrable_const _).add (hcoe_k.const_mul _)
        rw [heq, integral_add hlin (ih.1.const_mul _),
          integral_add (integrable_const _) (hcoe_k.const_mul _), integral_const_mul,
          integral_const_mul, integral_const, smul_eq_mul, measureReal_def, measure_univ,
          ENNReal.toReal_one, one_mul]
        have hstep : pc.α ^ 2 + (2 * pc.rho * pc.α + K₂) * (∫ c : ℝ≥0, (c : ℝ) ∂(ν k)) +
            pc.rho ^ 2 * (∫ c : ℝ≥0, (c : ℝ) ^ 2 ∂(ν k)) ≤
            pc.α ^ 2 + (2 * pc.rho * pc.α + K₂) * M₁ + pc.rho ^ 2 * B₂ := by
          gcongr
          · exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two pc.rho_pos.le) pc.hα.le) hK₂
          · exact ih.2.1
          · exact ih.2.2
        have hB2_eq : pc.α ^ 2 + (2 * pc.rho * pc.α + K₂) * M₁ + pc.rho ^ 2 * B₂ = B₂ := by
          dsimp only [B₂]; field_simp [h1_rho2.ne']; ring
        linarith [hstep, hB2_eq]

/-- Second-moment integrability of `pc.cycleLaw` via uniform $L^2$ bounds along the Markov chain
and Fatou's lemma. -/
lemma integrable_sq_coe_cycleLaw (pc : PollingCircle) :
    Integrable (fun c : ℝ≥0 ↦ (c : ℝ) ^ 2) pc.cycleLaw := by
  let ν : ℕ → Measure ℝ≥0 := fun n ↦ (pc.ggCycleMarkovChain (Measure.dirac 0)).map fun w ↦ w n
  let K₂ : ℝ := pc.lam * (pc.meanBatch * pc.secondService + pc.secondFactBatch * pc.meanService ^ 2)
  let M₁ : ℝ := pc.α / (1 - pc.rho)
  let B₂ : ℝ := (pc.α ^ 2 + (2 * pc.rho * pc.α + K₂) * M₁) / (1 - pc.rho ^ 2)
  have hprob : ∀ n : ℕ, IsProbabilityMeasure (ν n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply n).aemeasurable).mpr inferInstance
  have hbound : ∀ n : ℕ,
      Integrable (fun c : ℝ≥0 ↦ (c : ℝ) ^ 2) (ν n) ∧
        (∫ c : ℝ≥0, (c : ℝ) ∂(ν n) ≤ M₁) ∧
        (∫ c : ℝ≥0, (c : ℝ) ^ 2 ∂(ν n) ≤ B₂) :=
    fun n ↦ pc.ggCycleMarkovChain_dirac_moments_le n
  have hlst_bd : ∀ h : ℝ, 0 < h →
      (1 - 2 * pc.ggCycleLST h + pc.ggCycleLST (2 * h)) / h ^ 2 ≤ B₂ := fun h hh ↦ by
    have hseq_bd : ∀ n : ℕ,
        (1 - 2 * TauCeti.laplaceTransform (ν n) h +
          TauCeti.laplaceTransform (ν n) (2 * h)) / h ^ 2 ≤ B₂ := fun n ↦ by
      have hpn := hprob n
      rw [← integral_one_sub_exp_div_sq hh]
      refine (integral_mono ?_ (hbound n).1 fun c ↦ ?_).trans (hbound n).2.2
      · exact ((hbound n).1.mono' (by fun_prop) (ae_of_all _ fun c ↦ by
          have hc0 : 0 ≤ (1 - Real.exp (-(h * (c : ℝ)))) / h :=
            div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
              hh.le
          have hc1 : (1 - Real.exp (-(h * (c : ℝ)))) / h ≤ (c : ℝ) := by
            rw [div_le_iff₀ hh]; linarith [Real.add_one_le_exp (-(h * (c : ℝ)))]
          simp only [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ hc0 hc1 2))
      · have hc0 : 0 ≤ (1 - Real.exp (-(h * (c : ℝ)))) / h :=
          div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
            hh.le
        have hc1 : (1 - Real.exp (-(h * (c : ℝ)))) / h ≤ (c : ℝ) := by
          rw [div_le_iff₀ hh]; linarith [Real.add_one_le_exp (-(h * (c : ℝ)))]
        exact pow_le_pow_left₀ hc0 hc1 2
    have hlim1 : Tendsto (fun n ↦ TauCeti.laplaceTransform (ν n) h) atTop
        (𝓝 (pc.ggCycleLST h)) :=
      pc.tendsto_laplaceTransform_ggCycleMarkovChain (Measure.dirac 0) hh.le
    have hlim2 : Tendsto (fun n ↦ TauCeti.laplaceTransform (ν n) (2 * h)) atTop
        (𝓝 (pc.ggCycleLST (2 * h))) :=
      pc.tendsto_laplaceTransform_ggCycleMarkovChain (Measure.dirac 0) (by positivity)
    have hlim_q : Tendsto
        (fun n ↦ (1 - 2 * TauCeti.laplaceTransform (ν n) h +
          TauCeti.laplaceTransform (ν n) (2 * h)) / h ^ 2)
        atTop (𝓝 ((1 - 2 * pc.ggCycleLST h + pc.ggCycleLST (2 * h)) / h ^ 2)) :=
      (((tendsto_const_nhds.sub (hlim1.const_mul 2)).add hlim2)).div_const (h ^ 2)
    exact le_of_tendsto hlim_q (Eventually.of_forall hseq_bd)
  let hk : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hhk_pos : ∀ k : ℕ, 0 < hk k := fun k ↦ by dsimp only [hk]; positivity
  have hhk_lim : Tendsto hk atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let g : ℕ → ℝ≥0 → ℝ≥0∞ :=
    fun k c ↦ ENNReal.ofReal (((1 - Real.exp (-(hk k * (c : ℝ)))) / hk k) ^ 2)
  have hg_bd : ∀ k : ℕ, ∫⁻ c : ℝ≥0, g k c ∂pc.cycleLaw ≤ ENNReal.ofReal B₂ := fun k ↦ by
    have hpos_k : 0 < hk k := hhk_pos k
    have hint_g : Integrable (fun c : ℝ≥0 ↦ ((1 - Real.exp (-(hk k * (c : ℝ)))) / hk k) ^ 2)
        pc.cycleLaw :=
      (integrable_const ((2 / hk k) ^ 2)).mono' (by fun_prop) (ae_of_all _ fun c ↦ by
        have h1 : 0 ≤ 1 - Real.exp (-(hk k * (c : ℝ))) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
        have h2 : 1 - Real.exp (-(hk k * (c : ℝ))) ≤ 2 := by
          have : 0 < Real.exp (-(hk k * (c : ℝ))) := Real.exp_pos _
          linarith
        simp only [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (div_nonneg h1 hpos_k.le)
          (div_le_div_of_nonneg_right h2 hpos_k.le) 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ fun _ ↦ sq_nonneg _),
      integral_one_sub_exp_div_sq hpos_k, pc.laplaceTransform_cycleLaw hpos_k.le,
      pc.laplaceTransform_cycleLaw (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hlst_bd (hk k) hpos_k)
  have hg_lim : ∀ c : ℝ≥0, Tendsto (fun k ↦ g k c) atTop (𝓝 (ENNReal.ofReal ((c : ℝ) ^ 2))) :=
    fun c ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * (c : ℝ)))) (-(c : ℝ)) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (c : ℝ)).neg).exp
      have hsl : Tendsto (fun k ↦ -slope (fun t : ℝ ↦ Real.exp (-(t * (c : ℝ)))) 0 (hk k))
          atTop (𝓝 (c : ℝ)) := by
        have h0 := (hasDerivAt_iff_tendsto_slope.mp hd).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhk_lim
            (Eventually.of_forall fun k ↦ (hhk_pos k).ne'))
        simpa using h0.neg
      have hsl_eq : (fun k ↦ -slope (fun t : ℝ ↦ Real.exp (-(t * (c : ℝ)))) 0 (hk k)) =
          fun k ↦ (1 - Real.exp (-(hk k * (c : ℝ)))) / hk k := by
        ext k; simp only [slope_def_field, sub_zero, zero_mul, neg_zero, Real.exp_zero]; ring
      rw [hsl_eq] at hsl
      exact ENNReal.tendsto_ofReal (by simpa only [sq] using hsl.mul hsl)
  have hlin : ∫⁻ c : ℝ≥0, ENNReal.ofReal ((c : ℝ) ^ 2) ∂pc.cycleLaw ≤ ENNReal.ofReal B₂ := by
    have hliminf_eq : (fun c : ℝ≥0 ↦ ENNReal.ofReal ((c : ℝ) ^ 2)) =
        fun c : ℝ≥0 ↦ liminf (fun k ↦ g k c) atTop := by
      ext c; exact (hg_lim c).liminf_eq.symm
    rw [hliminf_eq]
    refine (lintegral_liminf_le' (fun k ↦ (by fun_prop : Measurable (g k)).aemeasurable)).trans ?_
    exact Filter.liminf_le_of_frequently_le' (Frequently.of_forall hg_bd)
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  have heq_en : (fun c : ℝ≥0 ↦ ‖(c : ℝ) ^ 2‖ₑ) = fun c : ℝ≥0 ↦ ENNReal.ofReal ((c : ℝ) ^ 2) := by
    ext c; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  rw [heq_en]
  exact hlin.trans_lt ENNReal.ofReal_lt_top

/-- First-moment integrability of `pc.cycleLaw`. -/
lemma integrable_coe_cycleLaw (pc : PollingCircle) :
    Integrable (fun c : ℝ≥0 ↦ (c : ℝ)) pc.cycleLaw :=
  integrable_coe_of_integrable_sq pc.integrable_sq_coe_cycleLaw

/-- Stationary mean cycle length $\mathbb{E}[C]$ under the globally gated discipline. -/
def meanCycle (pc : PollingCircle) : ℝ := ∫ c : ℝ≥0, (c : ℝ) ∂pc.cycleLaw

/-- Definitional formula for `PollingCircle.meanCycle`. -/
theorem meanCycle_def (pc : PollingCircle) :
    pc.meanCycle = ∫ c : ℝ≥0, (c : ℝ) ∂pc.cycleLaw := (rfl)

/-- Stationary second moment $\mathbb{E}[C^2]$ of the cycle length under the globally gated
discipline. -/
def secondCycle (pc : PollingCircle) : ℝ := ∫ c : ℝ≥0, (c : ℝ) ^ 2 ∂pc.cycleLaw

/-- Definitional formula for `PollingCircle.secondCycle`. -/
theorem secondCycle_def (pc : PollingCircle) :
    pc.secondCycle = ∫ c : ℝ≥0, (c : ℝ) ^ 2 ∂pc.cycleLaw := (rfl)

/-- Exact stationary mean cycle length $\mathbb{E}[C] = \alpha / (1 - \rho)$. -/
theorem meanCycle_eq (pc : PollingCircle) : pc.meanCycle = pc.α / (1 - pc.rho) := by
  have hint : Integrable (fun c' : ℝ≥0 ↦ (c' : ℝ)) (pc.ggCycleKernel ∘ₘ pc.cycleLaw) :=
    pc.ggCycleKernel_comp_cycleLaw.symm ▸ pc.integrable_coe_cycleLaw
  have heq : pc.meanCycle = pc.α + pc.rho * pc.meanCycle := by
    calc pc.meanCycle
          = ∫ c' : ℝ≥0, (c' : ℝ) ∂(pc.ggCycleKernel ∘ₘ pc.cycleLaw) := by
            rw [meanCycle_def, pc.ggCycleKernel_comp_cycleLaw]
      _ = ∫ c : ℝ≥0, ∫ c' : ℝ≥0, (c' : ℝ) ∂pc.ggCycleKernel c ∂pc.cycleLaw :=
            Measure.integral_bind pc.ggCycleKernel.measurable.aemeasurable hint
      _ = ∫ c : ℝ≥0, (pc.α + (c : ℝ) * pc.rho) ∂pc.cycleLaw := by
            simp_rw [pc.integral_coe_ggCycleKernel]
      _ = pc.α + pc.rho * pc.meanCycle := by
            rw [integral_add (integrable_const _) (pc.integrable_coe_cycleLaw.mul_const _),
              integral_mul_const, integral_const, smul_eq_mul, measureReal_def, measure_univ,
              ENNReal.toReal_one, one_mul, ← meanCycle_def, mul_comm _ pc.rho]
  have h1 : 1 - pc.rho ≠ 0 := pc.one_sub_rho_pos.ne'
  field_simp [h1]
  linarith [heq]

/-- Strict positivity of the stationary mean cycle length $\mathbb{E}[C] > 0$. -/
theorem meanCycle_pos (pc : PollingCircle) : 0 < pc.meanCycle := by
  rw [pc.meanCycle_eq]
  exact div_pos pc.hα pc.one_sub_rho_pos

/-- Exact stationary second moment $\mathbb{E}[C^2]$ of the globally gated cycle length. -/
theorem secondCycle_eq (pc : PollingCircle) :
    pc.secondCycle = (1 - pc.rho ^ 2)⁻¹ *
      (pc.α ^ 2 + 2 * pc.rho * pc.α * pc.meanCycle +
        pc.lam * pc.meanBatch * pc.secondService * pc.meanCycle +
        pc.lam * pc.meanService ^ 2 * pc.secondFactBatch * pc.meanCycle) := by
  have hint : Integrable (fun c' : ℝ≥0 ↦ (c' : ℝ) ^ 2) (pc.ggCycleKernel ∘ₘ pc.cycleLaw) :=
    pc.ggCycleKernel_comp_cycleLaw.symm ▸ pc.integrable_sq_coe_cycleLaw
  have heq : pc.secondCycle =
      pc.α ^ 2 + 2 * pc.rho * pc.α * pc.meanCycle +
        pc.lam * pc.meanBatch * pc.secondService * pc.meanCycle +
        pc.lam * pc.meanService ^ 2 * pc.secondFactBatch * pc.meanCycle +
        pc.rho ^ 2 * pc.secondCycle := by
    calc pc.secondCycle
          = ∫ c' : ℝ≥0, (c' : ℝ) ^ 2 ∂(pc.ggCycleKernel ∘ₘ pc.cycleLaw) := by
            rw [secondCycle_def, pc.ggCycleKernel_comp_cycleLaw]
      _ = ∫ c : ℝ≥0, ∫ c' : ℝ≥0, (c' : ℝ) ^ 2 ∂pc.ggCycleKernel c ∂pc.cycleLaw :=
            Measure.integral_bind pc.ggCycleKernel.measurable.aemeasurable hint
      _ = ∫ c : ℝ≥0, (pc.α ^ 2 + (2 * pc.rho * pc.α +
            pc.lam * (pc.meanBatch * pc.secondService +
              pc.secondFactBatch * pc.meanService ^ 2)) * (c : ℝ) +
            pc.rho ^ 2 * (c : ℝ) ^ 2) ∂pc.cycleLaw := by
            refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
            dsimp only; rw [pc.integral_sq_coe_ggCycleKernel c]; ring
      _ = pc.α ^ 2 + 2 * pc.rho * pc.α * pc.meanCycle +
            pc.lam * pc.meanBatch * pc.secondService * pc.meanCycle +
            pc.lam * pc.meanService ^ 2 * pc.secondFactBatch * pc.meanCycle +
            pc.rho ^ 2 * pc.secondCycle := by
            let K₂ : ℝ := pc.lam *
              (pc.meanBatch * pc.secondService + pc.secondFactBatch * pc.meanService ^ 2)
            have hlin : Integrable (fun c : ℝ≥0 ↦ pc.α ^ 2 + (2 * pc.rho * pc.α + K₂) * (c : ℝ))
                pc.cycleLaw :=
              (integrable_const _).add (pc.integrable_coe_cycleLaw.const_mul _)
            change ∫ c : ℝ≥0, (pc.α ^ 2 + (2 * pc.rho * pc.α + K₂) * (c : ℝ) +
                pc.rho ^ 2 * (c : ℝ) ^ 2) ∂pc.cycleLaw = _
            rw [integral_add hlin (pc.integrable_sq_coe_cycleLaw.const_mul _),
              integral_add (integrable_const _) (pc.integrable_coe_cycleLaw.const_mul _),
              integral_const_mul, integral_const_mul, integral_const, smul_eq_mul,
              measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
              ← meanCycle_def, ← secondCycle_def]
            dsimp only [K₂]; ring
  have h1 : 1 - pc.rho ^ 2 ≠ 0 := by nlinarith [pc.rho_pos, pc.rho_lt_one]
  field_simp [h1]
  linarith [heq]

/-- Right-differentiability of `pc.ggCycleLST` on `[0, ∞)` with derivative
$-\mathbb{E}[C \exp(-\omega C)]$. -/
theorem hasDerivWithinAt_ggCycleLST_Ici (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) :
    HasDerivWithinAt pc.ggCycleLST
      (- ∫ c : ℝ≥0, (c : ℝ) * Real.exp (-(ω * (c : ℝ))) ∂pc.cycleLaw) (Set.Ici 0) ω := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let l : Filter ℝ := 𝓝[Set.Ici (0 : ℝ) \ {ω}] ω
  have hslope_eq : (fun ω' ↦ slope pc.ggCycleLST ω ω') =ᶠ[l]
      fun ω' ↦ ∫ c : ℝ≥0, slope (fun t ↦ Real.exp (-(t * (c : ℝ)))) ω ω' ∂pc.cycleLaw := by
    filter_upwards [eventually_mem_nhdsWithin] with ω' hω'
    have h1 := TauCeti.integrable_exp_neg_mul pc.cycleLaw hω'.1
    have h2 := TauCeti.integrable_exp_neg_mul pc.cycleLaw hω
    rw [slope_def_field, div_eq_inv_mul, ← pc.laplaceTransform_cycleLaw hω'.1,
      ← pc.laplaceTransform_cycleLaw hω, TauCeti.laplaceTransform_apply,
      TauCeti.laplaceTransform_apply, ← integral_sub h1 h2, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun c ↦ by
      dsimp only; rw [slope_def_field, div_eq_inv_mul])
  have hlim : Tendsto
      (fun ω' ↦ ∫ c : ℝ≥0, slope (fun t ↦ Real.exp (-(t * (c : ℝ)))) ω ω' ∂pc.cycleLaw) l
      (𝓝 (- ∫ c : ℝ≥0, (c : ℝ) * Real.exp (-(ω * (c : ℝ))) ∂pc.cycleLaw)) := by
    rw [← integral_neg]
    refine tendsto_integral_filter_of_dominated_convergence (fun c : ℝ≥0 ↦ (c : ℝ))
      (Eventually.of_forall fun ω' ↦ by simp only [slope_def_field]; fun_prop) ?_
      pc.integrable_coe_cycleLaw ?_
    · filter_upwards [eventually_mem_nhdsWithin] with ω' hω'
      refine ae_of_all _ fun c ↦ ?_
      have hne : ω' ≠ ω := hω'.2
      have hder : ∀ t ∈ Set.Icc (min ω ω') (max ω ω'),
          HasDerivAt (fun x ↦ Real.exp (-(x * (c : ℝ))))
            (-(c : ℝ) * Real.exp (-(t * (c : ℝ)))) t := fun t _ ↦ by
        simpa [mul_comm] using (((hasDerivAt_id t).mul_const (c : ℝ)).neg).exp
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.exp (-(t * (c : ℝ))))
        (fun t ↦ -(c : ℝ) * Real.exp (-(t * (c : ℝ)))) (min_lt_max.mpr hne.symm)
        (Continuous.continuousOn (by fun_prop)) (fun t ht ↦ hder t ⟨ht.1.le, ht.2.le⟩)
      have hξ0 : 0 ≤ ξ := (lt_of_le_of_lt (le_min hω hω'.1) hξ_mem.1).le
      have hbd_ξ : |-(c : ℝ) * Real.exp (-(ξ * (c : ℝ)))| ≤ (c : ℝ) := by
        rw [abs_mul, abs_neg, abs_of_nonneg c.coe_nonneg, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right c.coe_nonneg
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hξ0 c.coe_nonneg)))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hξ_eq
        have hs : slope (fun t ↦ Real.exp (-(t * (c : ℝ)))) ω ω' =
            (Real.exp (-(ω * (c : ℝ))) - Real.exp (-(ω' * (c : ℝ)))) / (ω - ω') := by
          rw [slope_def_field]; field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring
        rw [Real.norm_eq_abs, hs, ← hξ_eq]; exact hbd_ξ
      · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hξ_eq
        rw [Real.norm_eq_abs, slope_def_field, ← hξ_eq]; exact hbd_ξ
    · refine ae_of_all _ fun c ↦ ?_
      have hd : HasDerivAt (fun t ↦ Real.exp (-(t * (c : ℝ))))
          (-((c : ℝ) * Real.exp (-(ω * (c : ℝ))))) ω := by
        simpa [neg_mul, mul_comm] using (((hasDerivAt_id ω).mul_const (c : ℝ)).neg).exp
      exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono ω (fun _ h ↦ h.2))
  exact hlim.congr' hslope_eq.symm

/-- Interior differentiability of `pc.ggCycleLST` on `(0, ∞)` with derivative
$-\mathbb{E}[C \exp(-\omega C)]$. -/
theorem hasDerivAt_ggCycleLST (pc : PollingCircle) {ω : ℝ} (hω : 0 < ω) :
    HasDerivAt pc.ggCycleLST
      (- ∫ c : ℝ≥0, (c : ℝ) * Real.exp (-(ω * (c : ℝ))) ∂pc.cycleLaw) ω :=
  (pc.hasDerivWithinAt_ggCycleLST_Ici hω.le).hasDerivAt (Ici_mem_nhds hω)

end PollingCircle

end Papers.arxiv_2503_04448
