module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19561.DeterministicLyapunov
public import Papers.arxiv_2509_19561.StochasticDefs
public import Mathlib.Analysis.Asymptotics.Defs

import Papers.arxiv_2509_19561.AuxLemmas
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Lyapunov Inequality and Convergence Rates for S-IGAHD

One-step conditional stochastic Lyapunov inequality, almost-sure Lyapunov convergence, objective
value rates in almost-sure and expectation senses, weighted gradient-norm summability and decay,
and supercritical weighted suboptimality summability for the Stochastic Inertial Gradient
Algorithm with Hessian Driven Damping (S-IGAHD), formalized over canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.19561».StochVarSummable`,
  `Papers.«arxiv-2509.19561».stochVarSummable_of_step_ratio`,
  `Papers.«arxiv-2509.19561».StochL2VarSummable`,
  `Papers.«arxiv-2509.19561».StochL2VarSummable.of_step_ratio`,
  `Papers.«arxiv-2509.19561».StochL2VarSummable.toStochVarSummable`,
  `Papers.«arxiv-2509.19561».ae_summable_timeScale_sq_stochErrorCoeff`,
  `Papers.«arxiv-2509.19561».summable_integral_timeScale_sq_stochErrorCoeff`: conditional and
  `L²` stochastic noise summability assumptions and variance-coefficient bridges.
* `Papers.«arxiv-2509.19561».stochLyapV_condExp_le`: conditional one-step stochastic Lyapunov
  inequality for `stochLyapV`.
* `Papers.«arxiv-2509.19561».stochLyapV_ae_tendsto`,
  `Papers.«arxiv-2509.19561».stoch_obj_ae_rate_le`,
  `Papers.«arxiv-2509.19561».stoch_obj_ae_rate_O`,
  `Papers.«arxiv-2509.19561».stoch_obj_exp_rate`: almost-sure Lyapunov convergence and
  almost-sure and expectation objective convergence rates.
* `Papers.«arxiv-2509.19561».stoch_condGrad_ae_summable`,
  `Papers.«arxiv-2509.19561».stoch_condGrad_ae_summable_of_step_bddBelow`,
  `Papers.«arxiv-2509.19561».stoch_grad_exp_summable_and_ae_o`,
  `Papers.«arxiv-2509.19561».stoch_grad_exp_summable_and_ae_o_of_step_bddBelow`:
  almost-sure and expectation weighted gradient-norm summability and decay rates.
* `Papers.«arxiv-2509.19561».stoch_obj_ae_summable`,
  `Papers.«arxiv-2509.19561».stoch_obj_exp_summable`: weighted objective-suboptimality
  summability in the supercritical regime `3 < α`.
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Asymptotics Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped InnerProductSpace

/-! ### Noise Sequence Assumptions and Variance Bridges -/

section NoiseAssumptions
variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}

section BasicNoise
variable [SeminormedAddCommGroup H]

/-- Almost-sure `ℓ²₊(ℱ)` weighted conditional-variance summability for the three stochastic
gradient residuals `(Mx, MxPrev, My)`, weighting `MxPrev k` by `s (k - 1) * k`. -/
def StochVarSummable (ℱ : Filtration ℕ mΩ) (μ : Measure[mΩ] Ω) (Mx MxPrev My : ℕ → Ω → H)
    (s : ℕ → ℝ) : Prop :=
  InEllPPlus ℱ μ 2 (fun k ω ↦ s k * (k : ℝ) * condStd (ℱ k) μ (Mx k) ω) ∧
    InEllPPlus ℱ μ 2 (fun k ω ↦ s (k - 1) * (k : ℝ) * condStd (ℱ k) μ (MxPrev k) ω) ∧
    InEllPPlus ℱ μ 2 (fun k ω ↦ s k * (k : ℝ) * condStd (ℱ k) μ (My k) ω)
/-- Defining formula for `StochVarSummable`. -/
theorem stochVarSummable_def (ℱ : Filtration ℕ mΩ) (μ : Measure[mΩ] Ω)
    (Mx MxPrev My : ℕ → Ω → H) (s : ℕ → ℝ) :
    StochVarSummable ℱ μ Mx MxPrev My s =
      (InEllPPlus ℱ μ 2 (fun k ω ↦ s k * (k : ℝ) * condStd (ℱ k) μ (Mx k) ω) ∧
        InEllPPlus ℱ μ 2 (fun k ω ↦ s (k - 1) * (k : ℝ) * condStd (ℱ k) μ (MxPrev k) ω) ∧
        InEllPPlus ℱ μ 2 (fun k ω ↦ s k * (k : ℝ) * condStd (ℱ k) μ (My k) ω)) := by rfl
/-- Characterization of `StochVarSummable`. -/
@[simp, grind =] theorem stochVarSummable_iff {ℱ : Filtration ℕ mΩ} {μ : Measure[mΩ] Ω}
    {Mx MxPrev My : ℕ → Ω → H} {s : ℕ → ℝ} :
    StochVarSummable ℱ μ Mx MxPrev My s ↔
      InEllPPlus ℱ μ 2 (fun k ω ↦ s k * (k : ℝ) * condStd (ℱ k) μ (Mx k) ω) ∧
        InEllPPlus ℱ μ 2 (fun k ω ↦ s (k - 1) * (k : ℝ) * condStd (ℱ k) μ (MxPrev k) ω) ∧
        InEllPPlus ℱ μ 2 (fun k ω ↦ s k * (k : ℝ) * condStd (ℱ k) μ (My k) ω) := by exact Iff.rfl

/-- If consecutive step-sizes have bounded ratio `s (k - 1) ≤ C * s k` for all `k ≥ 1`, then
uniform `s k * k`-weighted `ℓ²₊(ℱ)` summability of `Mx`, `MxPrev`, and `My` implies
`StochVarSummable`. -/
theorem stochVarSummable_of_step_ratio {ℱ : Filtration ℕ mΩ} {μ : Measure[mΩ] Ω}
    {Mx MxPrev My : ℕ → Ω → H} {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k)
    (hratio : ∃ C : ℝ, ∀ k ≥ 1, s (k - 1) ≤ C * s k)
    (hMx : InEllPPlus ℱ μ 2 (fun k ω ↦ s k * (k : ℝ) * condStd (ℱ k) μ (Mx k) ω))
    (hMxPrev : InEllPPlus ℱ μ 2 (fun k ω ↦ s k * (k : ℝ) * condStd (ℱ k) μ (MxPrev k) ω))
    (hMy : InEllPPlus ℱ μ 2 (fun k ω ↦ s k * (k : ℝ) * condStd (ℱ k) μ (My k) ω)) :
    StochVarSummable ℱ μ Mx MxPrev My s := by
  obtain ⟨C, hC⟩ := hratio; let C' : ℝ := max C 0
  refine stochVarSummable_iff.2 ⟨hMx, inEllPPlus_iff.2 ⟨by norm_num, inEllPlus_iff.2
    ⟨fun k ↦ (stronglyMeasurable_condStd (ℱ k) μ (MxPrev k)).const_mul _,
      fun k ω ↦ mul_nonneg (mul_nonneg (hs (k - 1)) (Nat.cast_nonneg k))
        (condStd_nonneg _ _ _ _)⟩, ?_⟩, hMy⟩
  filter_upwards [(inEllPPlus_iff.1 hMxPrev).2.2] with ω hω
  refine Summable.of_nonneg_of_le (fun k ↦ by rw [Real.rpow_two]; exact sq_nonneg _)
    (fun k ↦ ?_) (hω.mul_left (C' ^ 2))
  simp only [Real.rpow_two]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hsk : s (k - 1) ≤ C' * s k :=
      (hC k hk).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (hs k))
    have hmul : s (k - 1) * (k : ℝ) * condStd (ℱ k) μ (MxPrev k) ω ≤
        C' * (s k * (k : ℝ) * condStd (ℱ k) μ (MxPrev k) ω) := by
      have h1 := mul_le_mul_of_nonneg_right hsk
        (mul_nonneg (Nat.cast_nonneg k) (condStd_nonneg (ℱ k) μ (MxPrev k) ω))
      linarith [show s (k - 1) * ((k : ℝ) * condStd (ℱ k) μ (MxPrev k) ω) =
          s (k - 1) * (k : ℝ) * condStd (ℱ k) μ (MxPrev k) ω by ring,
        show C' * s k * ((k : ℝ) * condStd (ℱ k) μ (MxPrev k) ω) =
          C' * (s k * (k : ℝ) * condStd (ℱ k) μ (MxPrev k) ω) by ring]
    have hsq := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (hs (k - 1)) (Nat.cast_nonneg k)) (condStd_nonneg _ _ _ _)) hmul 2
    rwa [mul_pow C'] at hsq

/-- Global `L²(μ)` weighted variance summability for `(Mx, MxPrev, My)`. -/
def StochL2VarSummable (μ : Measure[mΩ] Ω) (Mx MxPrev My : ℕ → Ω → H) (s : ℕ → ℝ) : Prop :=
  Summable (fun k : ℕ ↦ (s k * (k : ℝ)) ^ 2 * ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ) ∧
    Summable (fun k : ℕ ↦ (s (k - 1) * (k : ℝ)) ^ 2 * ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ) ∧
    Summable (fun k : ℕ ↦ (s k * (k : ℝ)) ^ 2 * ∫ ω, ‖My k ω‖ ^ 2 ∂μ)
/-- Defining formula for `StochL2VarSummable`. -/
theorem stochL2VarSummable_def (μ : Measure[mΩ] Ω) (Mx MxPrev My : ℕ → Ω → H) (s : ℕ → ℝ) :
    StochL2VarSummable μ Mx MxPrev My s =
      (Summable (fun k : ℕ ↦ (s k * (k : ℝ)) ^ 2 * ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ) ∧
        Summable (fun k : ℕ ↦ (s (k - 1) * (k : ℝ)) ^ 2 * ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ) ∧
        Summable (fun k : ℕ ↦ (s k * (k : ℝ)) ^ 2 * ∫ ω, ‖My k ω‖ ^ 2 ∂μ)) := by rfl
/-- Characterization of `StochL2VarSummable`. -/
@[simp, grind =] theorem stochL2VarSummable_iff {μ : Measure[mΩ] Ω} {Mx MxPrev My : ℕ → Ω → H}
    {s : ℕ → ℝ} :
    StochL2VarSummable μ Mx MxPrev My s ↔
      Summable (fun k : ℕ ↦ (s k * (k : ℝ)) ^ 2 * ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ) ∧
        Summable (fun k : ℕ ↦ (s (k - 1) * (k : ℝ)) ^ 2 * ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ) ∧
        Summable (fun k : ℕ ↦ (s k * (k : ℝ)) ^ 2 * ∫ ω, ‖My k ω‖ ^ 2 ∂μ) := by exact Iff.rfl

private lemma inEllPPlus_two_of_summable_integral {ℱ : Filtration ℕ mΩ} {μ : Measure[mΩ] Ω}
    [IsFiniteMeasure μ] {M : ℕ → Ω → H} {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hsum : Summable (fun k : ℕ ↦ w k ^ 2 * ∫ ω, ‖M k ω‖ ^ 2 ∂μ)) :
    InEllPPlus ℱ μ 2 (fun k ω ↦ w k * condStd (ℱ k) μ (M k) ω) := by
  refine inEllPPlus_iff.2 ⟨by norm_num, inEllPlus_iff.2
    ⟨fun k ↦ (stronglyMeasurable_condStd (ℱ k) μ (M k)).const_mul _,
      fun k ω ↦ mul_nonneg (hw k) (condStd_nonneg _ _ _ _)⟩, ?_⟩
  have hint : ∀ k, ∫ ω, w k ^ 2 * condSqNorm (ℱ k) μ (M k) ω ∂μ = w k ^ 2 * ∫ ω, ‖M k ω‖ ^ 2 ∂μ :=
    fun k ↦ by rw [integral_const_mul, integral_condSqNorm (ℱ.le k) (M k)]
  filter_upwards [ae_summable_of_nonneg_of_summable_integral
    (fun k ↦ (integrable_condSqNorm (ℱ k) μ (M k)).const_mul (w k ^ 2))
    (fun k ↦ ae_of_all μ fun ω ↦ mul_nonneg (sq_nonneg (w k)) (condSqNorm_nonneg _ _ _ _))
    (by simpa only [hint] using hsum)] with ω hω
  simpa only [Real.rpow_two, mul_pow, condStd_sq] using hω

/-- Global `L²(μ)` variance summability implies almost-sure `ℓ²₊(ℱ)` conditional-variance
summability on any finite measure space. -/
theorem StochL2VarSummable.toStochVarSummable {ℱ : Filtration ℕ mΩ} {μ : Measure[mΩ] Ω}
    [IsFiniteMeasure μ] {Mx MxPrev My : ℕ → Ω → H} {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k)
    (hL2 : StochL2VarSummable μ Mx MxPrev My s) :
    StochVarSummable ℱ μ Mx MxPrev My s := by
  rcases stochL2VarSummable_iff.1 hL2 with ⟨h1, h2, h3⟩
  exact stochVarSummable_iff.2
    ⟨inEllPPlus_two_of_summable_integral (fun k ↦ mul_nonneg (hs k) (Nat.cast_nonneg k)) h1,
      inEllPPlus_two_of_summable_integral
        (fun k ↦ mul_nonneg (hs (k - 1)) (Nat.cast_nonneg k)) h2,
      inEllPPlus_two_of_summable_integral (fun k ↦ mul_nonneg (hs k) (Nat.cast_nonneg k)) h3⟩

/-- If consecutive step-sizes have bounded ratio `s (k - 1) ≤ C * s k` for all `k ≥ 1`, then
uniform `s k * k`-weighted `L²(μ)` summability of `Mx`, `MxPrev`, and `My` implies
`StochL2VarSummable`. -/
theorem StochL2VarSummable.of_step_ratio {μ : Measure[mΩ] Ω} {Mx MxPrev My : ℕ → Ω → H}
    {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) (hratio : ∃ C : ℝ, ∀ k ≥ 1, s (k - 1) ≤ C * s k)
    (hMx : Summable (fun k : ℕ ↦ (s k * (k : ℝ)) ^ 2 * ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ))
    (hMxPrev : Summable (fun k : ℕ ↦ (s k * (k : ℝ)) ^ 2 * ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ))
    (hMy : Summable (fun k : ℕ ↦ (s k * (k : ℝ)) ^ 2 * ∫ ω, ‖My k ω‖ ^ 2 ∂μ)) :
    StochL2VarSummable μ Mx MxPrev My s := by
  obtain ⟨C, hC⟩ := hratio
  let C' : ℝ := max C 0
  refine stochL2VarSummable_iff.2 ⟨hMx, ?_, hMy⟩
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
    (fun k ↦ ?_) (hMxPrev.mul_left (C' ^ 2))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hsk : s (k - 1) ≤ C' * s k :=
      (hC k hk).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (hs k))
    have hmul : s (k - 1) * (k : ℝ) ≤ C' * (s k * (k : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hsk (Nat.cast_nonneg k)
      linarith
    have hsq := pow_le_pow_left₀ (mul_nonneg (hs (k - 1)) (Nat.cast_nonneg k)) hmul 2
    rw [mul_pow C'] at hsq
    have hfin := mul_le_mul_of_nonneg_right hsq
      (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖MxPrev k ω‖)
    linarith [show C' ^ 2 * (s k * (k : ℝ)) ^ 2 * ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ =
      C' ^ 2 * ((s k * (k : ℝ)) ^ 2 * ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ) by ring]

private abbrev errCoeffStd (ℱ : Filtration ℕ mΩ) (μ : Measure[mΩ] Ω) (Mx MxPrev My : ℕ → Ω → H)
    (s β : ℕ → ℝ) : ℕ → Ω → ℝ :=
  stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (Mx n)) (fun n ↦ condStd (ℱ n) μ (MxPrev n))
    (fun n ↦ condStd (ℱ n) μ (My n)) s β

private abbrev objCoeff (s : ℕ → ℝ) (α : ℝ) (k : ℕ) : ℝ :=
  s k * (timeScale α k ^ 2 - timeScale α (k + 1) ^ 2 + timeScale α (k + 1))

private abbrev gradCoeff (s β : ℕ → ℝ) (α : ℝ) (k : ℕ) : ℝ :=
  (β k * (2 * √(s k) - β k) / 2) * s k * timeScale α (k + 1) ^ 2

private lemma integrable_errCoeffStd (ℱ : Filtration ℕ mΩ) (μ : Measure[mΩ] Ω)
    (Mx MxPrev My : ℕ → Ω → H) (s β : ℕ → ℝ) (k : ℕ) :
    Integrable (errCoeffStd ℱ μ Mx MxPrev My s β k) μ := by
  have heq : errCoeffStd ℱ μ Mx MxPrev My s β k = fun ω ↦
      (4 * β k ^ 2 * s k) * condSqNorm (ℱ k) μ (Mx k) ω +
        (β (k - 1) ^ 2 * s (k - 1)) * condSqNorm (ℱ k) μ (MxPrev k) ω +
        (4 * s k ^ 2) * condSqNorm (ℱ k) μ (My k) ω := by
    ext ω; simp only [stochErrorCoeff_apply, condStd_sq]
  rw [heq]
  exact (((integrable_condSqNorm (ℱ k) μ (Mx k)).const_mul _).add
    ((integrable_condSqNorm (ℱ k) μ (MxPrev k)).const_mul _)).add
    ((integrable_condSqNorm (ℱ k) μ (My k)).const_mul _)

private lemma integral_errCoeffStd (ℱ : Filtration ℕ mΩ) (μ : Measure[mΩ] Ω) [IsFiniteMeasure μ]
    (Mx MxPrev My : ℕ → Ω → H) (s β : ℕ → ℝ) (k : ℕ) :
    ∫ ω, errCoeffStd ℱ μ Mx MxPrev My s β k ω ∂μ =
      4 * β k ^ 2 * s k * (∫ ω, ‖Mx k ω‖ ^ 2 ∂μ) +
        β (k - 1) ^ 2 * s (k - 1) * (∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ) +
        4 * s k ^ 2 * (∫ ω, ‖My k ω‖ ^ 2 ∂μ) := by
  have h1 := (integrable_condSqNorm (ℱ k) μ (Mx k)).const_mul (4 * β k ^ 2 * s k)
  have h2 := (integrable_condSqNorm (ℱ k) μ (MxPrev k)).const_mul (β (k - 1) ^ 2 * s (k - 1))
  have h3 := (integrable_condSqNorm (ℱ k) μ (My k)).const_mul (4 * s k ^ 2)
  have h12 : Integrable (fun ω ↦ (4 * β k ^ 2 * s k) * condSqNorm (ℱ k) μ (Mx k) ω +
      (β (k - 1) ^ 2 * s (k - 1)) * condSqNorm (ℱ k) μ (MxPrev k) ω) μ := h1.add h2
  have heq : (fun ω ↦ errCoeffStd ℱ μ Mx MxPrev My s β k ω) = fun ω ↦
      ((4 * β k ^ 2 * s k) * condSqNorm (ℱ k) μ (Mx k) ω +
        (β (k - 1) ^ 2 * s (k - 1)) * condSqNorm (ℱ k) μ (MxPrev k) ω) +
        (4 * s k ^ 2) * condSqNorm (ℱ k) μ (My k) ω := by
    ext ω; simp only [stochErrorCoeff_apply, condStd_sq]
  rw [heq, integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_condSqNorm (ℱ.le k), integral_condSqNorm (ℱ.le k),
    integral_condSqNorm (ℱ.le k)]

end BasicNoise

section VarianceBridges
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
  {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H} {s β : ℕ → ℝ} {α L : ℝ}

private lemma beta_sq_mul_step_le
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (j : ℕ) :
    β j ^ 2 * s j ≤ s j ^ 2 / 4 := by
  have hsq : β j ^ 2 ≤ s j / 4 := by
    have h1 := pow_le_pow_left₀ (h.beta_nonneg j) (h.beta_lt_half_sqrt j).le 2
    rw [div_pow, Real.sq_sqrt (h.step_nonneg j)] at h1; linarith
  linarith [mul_le_mul_of_nonneg_right hsq (h.step_nonneg j),
    show s j / 4 * s j = s j ^ 2 / 4 by ring]

private lemma eps_max_pos (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (k : ℕ) : 0 < β k * (2 * √(s k) - β k) :=
  mul_pos (h.beta_pos k) (by linarith [h.beta_lt_half_sqrt k, Real.sqrt_pos.2 (h.step_pos k)])

private lemma errorCoeff_quad_le
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    timeScale α (k + 1) ^ 2 *
      (4 * β k ^ 2 * s k * a + β (k - 1) ^ 2 * s (k - 1) * b + 4 * s k ^ 2 * c) ≤
    (4 / (α - 1) ^ 2) *
      ((s k * (k : ℝ)) ^ 2 * a + (s (k - 1) * (k : ℝ)) ^ 2 * b + (s k * (k : ℝ)) ^ 2 * c) := by
  have hd : 0 < α - 1 := sub_pos.2 h.alpha_gt_one
  have h1 : 4 * β k ^ 2 * s k ≤ 4 * s k ^ 2 := by
    have := beta_sq_mul_step_le h k; nlinarith [sq_nonneg (s k)]
  have h2 : β (k - 1) ^ 2 * s (k - 1) ≤ 4 * s (k - 1) ^ 2 := by
    have := beta_sq_mul_step_le h (k - 1); nlinarith [sq_nonneg (s (k - 1))]
  have hsum : 4 * β k ^ 2 * s k * a + β (k - 1) ^ 2 * s (k - 1) * b + 4 * s k ^ 2 * c ≤
      4 * (s k ^ 2 * a + s (k - 1) ^ 2 * b + s k ^ 2 * c) := by
    linarith [mul_le_mul_of_nonneg_right h1 ha, mul_le_mul_of_nonneg_right h2 hb]
  rw [timeScale_succ]
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg ((k : ℝ) / (α - 1)))).trans (le_of_eq ?_)
  field_simp [hd.ne']

/-- Under `IsStochIGAHD` and `StochVarSummable`, the time-scale-weighted stochastic error
coefficient sequence `t_{k+1}² e_k` is almost surely summable. -/
theorem ae_summable_timeScale_sq_stochErrorCoeff
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hvar : StochVarSummable ℱ μ Mx MxPrev My s) :
    ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ timeScale α (k + 1) ^ 2 *
      stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (Mx n))
        (fun n ↦ condStd (ℱ n) μ (MxPrev n))
        (fun n ↦ condStd (ℱ n) μ (My n)) s β k ω) := by
  rcases stochVarSummable_iff.1 hvar with ⟨h1, h2, h3⟩
  filter_upwards [(inEllPPlus_iff.1 h1).2.2, (inEllPPlus_iff.1 h2).2.2,
    (inEllPPlus_iff.1 h3).2.2] with ω hω1 hω2 hω3
  simp only [Real.rpow_two] at hω1 hω2 hω3
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (sq_nonneg _) (stochErrorCoeff_nonneg h.step_nonneg k ω)) (fun k ↦ ?_)
    (((hω1.add hω2).add hω3).mul_left (4 / (α - 1) ^ 2))
  rw [stochErrorCoeff_apply]
  exact (errorCoeff_quad_le h (sq_nonneg _) (sq_nonneg _) k).trans (le_of_eq (by ring))

/-- Under `IsStochIGAHD` and `StochL2VarSummable`, the expected time-scale-weighted stochastic
error coefficients `t_{k+1}² E[e_k]` are summable. -/
theorem summable_integral_timeScale_sq_stochErrorCoeff [IsFiniteMeasure μ]
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hL2 : StochL2VarSummable μ Mx MxPrev My s) :
    Summable (fun k : ℕ ↦ timeScale α (k + 1) ^ 2 *
      ∫ ω, stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (Mx n))
        (fun n ↦ condStd (ℱ n) μ (MxPrev n))
        (fun n ↦ condStd (ℱ n) μ (My n)) s β k ω ∂μ) := by
  rcases stochL2VarSummable_iff.1 hL2 with ⟨h1, h2, h3⟩
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (sq_nonneg _)
      (integral_nonneg fun ω ↦ stochErrorCoeff_nonneg h.step_nonneg k ω))
    (fun k ↦ ?_) (((h1.add h2).add h3).mul_left (4 / (α - 1) ^ 2))
  rw [integral_errCoeffStd]
  exact errorCoeff_quad_le h (integral_nonneg fun ω ↦ sq_nonneg ‖Mx k ω‖)
    (integral_nonneg fun ω ↦ sq_nonneg ‖MxPrev k ω‖) k

end VarianceBridges
end NoiseAssumptions

/-! ### Pointwise and Conditional One-Step Stochastic Lyapunov Inequality -/

section OneStepStochLyap
variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
  {f : H → ℝ} {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H}
  {s β : ℕ → ℝ} {α L : ℝ}

private lemma memLp_gradf_comp [IsFiniteMeasure μ] (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {Z : Ω → H} (hZ : MemLp Z 2 μ) : MemLp (fun ω ↦ gradf (Z ω)) 2 μ := by
  refine MemLp.mono' ((hZ.norm.const_smul L).add (memLp_const ‖gradf 0‖))
    (hsmooth.continuous_grad.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (ae_of_all μ fun ω ↦ ?_)
  calc ‖gradf (Z ω)‖ = ‖(gradf (Z ω) - gradf 0) + gradf 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖gradf (Z ω) - gradf 0‖ + ‖gradf 0‖ := norm_add_le _ _
    _ ≤ L * ‖Z ω‖ + ‖gradf 0‖ := by linarith [by simpa [sub_zero] using hsmooth.lipschitz (Z ω) 0]

private lemma integrable_obj_sub [IsFiniteMeasure μ] (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (k : ℕ) :
    Integrable (fun ω ↦ f (x k ω) - f xStar) μ := by
  have hx := h.memLp_x hprob.hasLipschitzGrad k
  have hdom := ((hx.sub (memLp_const xStar)).integrable_norm_pow two_ne_zero).const_mul (L / 2)
  refine hdom.mono'
    ((hprob.hasLipschitzGrad.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable).sub
      aestronglyMeasurable_const) (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sub_nonneg_of_mem_argminSet hxStar (x k ω))]
  exact hprob.hasLipschitzGrad.sub_le_half_mul_norm_sub_sq_of_isMin hxStar (x k ω)

private lemma norm_gradf_x_succ_sq_le (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    ‖gradf (x (k + 1) ω)‖ ^ 2 ≤ 8 * ‖gradf (y k ω)‖ ^ 2 + 2 * ‖My k ω‖ ^ 2 := by
  have hdiff : x (k + 1) ω - y k ω = -(s k • (gradf (y k ω) + My k ω)) := by
    rw [h.x_step_grad_add_err hk ω]; abel
  have hlip : ‖gradf (x (k + 1) ω) - gradf (y k ω)‖ ≤ ‖gradf (y k ω)‖ + ‖My k ω‖ := by
    calc ‖gradf (x (k + 1) ω) - gradf (y k ω)‖
        ≤ L * ‖x (k + 1) ω - y k ω‖ := hprob.hasLipschitzGrad.lipschitz _ _
      _ = (s k * L) * ‖gradf (y k ω) + My k ω‖ := by
          rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (h.step_nonneg k)]; ring
      _ ≤ 1 * ‖gradf (y k ω) + My k ω‖ :=
          mul_le_mul_of_nonneg_right (h.step_mul_L_le_one k) (norm_nonneg _)
      _ ≤ ‖gradf (y k ω)‖ + ‖My k ω‖ := by rw [one_mul]; exact norm_add_le _ _
  have hnorm : ‖gradf (x (k + 1) ω)‖ ≤ 2 * ‖gradf (y k ω)‖ + ‖My k ω‖ := by
    calc ‖gradf (x (k + 1) ω)‖ = ‖(gradf (x (k + 1) ω) - gradf (y k ω)) + gradf (y k ω)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖gradf (x (k + 1) ω) - gradf (y k ω)‖ + ‖gradf (y k ω)‖ := norm_add_le _ _
      _ ≤ 2 * ‖gradf (y k ω)‖ + ‖My k ω‖ := by linarith
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2, sq_nonneg (2 * ‖gradf (y k ω)‖ - ‖My k ω‖)]

private def stochGradShiftCoeff (s : ℕ → ℝ) (α : ℝ) (k : ℕ) : ℝ :=
  (3 / 16 : ℝ) * s (k - 1) ^ 2 * timeScale α k ^ 2

private def stochGradLyapV (f : H → ℝ) (gradf : H → H) (x : ℕ → Ω → H)
    (s β : ℕ → ℝ) (α fStar : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  stochLyapV f gradf x s β α fStar k ω + stochGradShiftCoeff s α k * ‖gradf (x k ω)‖ ^ 2

private lemma stochGradLyapV_nonneg {f : H → ℝ} {gradf : H → H} {x : ℕ → Ω → H}
    {s β : ℕ → ℝ} {α : ℝ} {xStar : H} (hxStar : xStar ∈ argminSet f)
    {k : ℕ} (hs : 0 ≤ s k) (ω : Ω) :
    0 ≤ stochGradLyapV f gradf x s β α (f xStar) k ω :=
  add_nonneg (stochLyapV_nonneg hxStar hs ω)
    (mul_nonneg (by dsimp only [stochGradShiftCoeff]; positivity) (sq_nonneg _))

private lemma stronglyAdapted_stochGradLyapV (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (fStar : ℝ) :
    StronglyAdapted ℱ (stochGradLyapV f gradf x s β α fStar) := fun k ↦
  (h.stronglyAdapted_stochLyapV hprob.hasLipschitzGrad fStar k).add
    (((hprob.hasLipschitzGrad.continuous_grad.comp_stronglyMeasurable
      (h.stronglyMeasurable_x k)).norm.pow 2).const_mul _)

private lemma integrable_stochGradLyapV [IsFiniteMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (fStar : ℝ) (k : ℕ) :
    Integrable (stochGradLyapV f gradf x s β α fStar k) μ :=
  (h.integrable_stochLyapV hprob fStar k).add
    (((memLp_gradf_comp hprob.hasLipschitzGrad
      (h.memLp_x hprob.hasLipschitzGrad k)).integrable_norm_pow two_ne_zero).const_mul _)

private lemma stochLyapV_oneStep_le [CompleteSpace H] (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {k : ℕ} (hk : lyapStartIndex α ≤ k)
    {ε : ℝ} (hε : ε ≤ β k * (2 * √(s k) - β k)) (ω : Ω) :
    stochLyapV f gradf x s β α (f xStar) (k + 1) ω ≤
      stochLyapV f gradf x s β α (f xStar) k ω +
        s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
          (f (x k ω) - f xStar) -
        (ε / 2) * s k * timeScale α (k + 1) ^ 2 * ‖gradf (y k ω)‖ ^ 2 -
        ⟪stochZ gradf x s β α k ω -
            Optimization.metricProj (argminSet f) (stochZ gradf x s β α k ω),
          stochErrM Mx MxPrev My s β α k ω⟫_ℝ +
        s k ^ 2 * timeScale α (k + 1) ^ 2 * ⟪My k ω, gradf (y k ω)⟫_ℝ +
        (1 / 2 : ℝ) * ‖stochErrM Mx MxPrev My s β α k ω‖ ^ 2 +
        (s k ^ 2 / 2) * timeScale α (k + 1) ^ 2 * ‖My k ω‖ ^ 2 := by
  have hk1 : 1 ≤ k := (one_le_lyapStartIndex α).trans hk
  have ht43 := four_thirds_le_timeScale_succ_of_ge h.alpha_gt_one hk
  let P : H → H := Optimization.metricProj (argminSet f)
  let xStar_ω : H := P (stochZ gradf x s β α k ω)
  have hxStar_ω : xStar_ω ∈ argminSet f :=
    Optimization.metricProj_mem hprob.nonempty_argminSet hprob.isClosed_argminSet
      hprob.convex_argminSet _
  have hraw := oneStep_lyap_ineq_raw hprob.convexOn hprob.hasLipschitzGrad hxStar_ω h.alpha_gt_one
    hk1 (h.step_nonneg k) (h.step_mul_L_le_one k) (h.step_succ_le k) (by linarith)
    (h.y_step_grad_add_err hk1 ω) (h.x_step_grad_add_err hk1 ω)
  have hsub := oneStep_lyapVec_sub (xStar := xStar_ω) gradf h.alpha_gt_one hk1
    (h.y_step_grad_add_err hk1 ω) (h.x_step_grad_add_err hk1 ω)
  simp only [stepLyapEnergy_apply, stepLyapVec_apply] at hraw
  dsimp only at hsub
  set vCurr : H := x (k - 1) ω - xStar_ω + timeScale α k •
    (x k ω - x (k - 1) ω + (β (k - 1) * √(s (k - 1))) • gradf (x (k - 1) ω))
  set vNext : H := x k ω - xStar_ω + timeScale α (k + 1) •
    (x (k + 1) ω - x k ω + (β k * √(s k)) • gradf (x k ω))
  set MCurr : H := (β k * √(s k) * timeScale α (k + 1)) • Mx k ω -
    (β (k - 1) * √(s (k - 1)) * timeScale α k) • MxPrev k ω +
    (s k * timeScale α (k + 1)) • My k ω
  have hvCurr_eq : vCurr = stochZ gradf x s β α k ω - xStar_ω := by
    simp only [vCurr, stochZ_apply]; abel
  have hvNext_eq : vNext = stochZ gradf x s β α (k + 1) ω - xStar_ω := by
    simp only [vNext, stochZ_apply, Nat.add_sub_cancel]; abel
  have hMCurr_eq : MCurr = stochErrM Mx MxPrev My s β α k ω := by
    simp only [MCurr, stochErrM_apply]
  have hnorm_curr : ‖vCurr‖ = Metric.infDist (stochZ gradf x s β α k ω) (argminSet f) := by
    rw [hvCurr_eq, Metric.infDist_eq_iInf]
    simp_rw [dist_eq_norm]
    exact (norm_eq_iInf_iff_real_inner_le_zero hprob.convex_argminSet hxStar_ω).mpr fun _ hw ↦
      Optimization.inner_sub_metricProj_le_zero hprob.nonempty_argminSet hprob.isClosed_argminSet
        hprob.convex_argminSet _ hw
  have hnorm_next : Metric.infDist (stochZ gradf x s β α (k + 1) ω) (argminSet f) ^ 2 ≤
      ‖vNext‖ ^ 2 := pow_le_pow_left₀ Metric.infDist_nonneg (by
    rw [hvNext_eq]; simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxStar_ω) 2
  have hinner_rewrite : ⟪MCurr, vNext⟫_ℝ = ⟪vCurr, MCurr⟫_ℝ -
      s k * timeScale α (k + 1) * ⟪MCurr, gradf (y k ω)⟫_ℝ - ‖MCurr‖ ^ 2 := by
    have hvNext_id : vNext = vCurr - (s k * timeScale α (k + 1)) • gradf (y k ω) - MCurr := by
      have : vNext - vCurr = -((s k * timeScale α (k + 1)) • gradf (y k ω)) - MCurr := by
        simpa [neg_smul] using hsub
      calc vNext = vCurr + (vNext - vCurr) := by abel
        _ = vCurr - (s k * timeScale α (k + 1)) • gradf (y k ω) - MCurr := by rw [this]; abel
    rw [hvNext_id, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm MCurr vCurr]
  have hqf := mul_le_mul_of_nonneg_left
    (detQuadForm_ge_margin (h.step_pos k) (h.beta_nonneg k) (h.beta_lt_half_sqrt k).le
      ht43 hε (gradf (x k ω)) (gradf (y k ω)))
    (mul_nonneg (h.step_nonneg k) (by linarith : 0 ≤ timeScale α (k + 1)))
  rw [stochLyapV_apply, stochLyapV_apply, ← hnorm_curr, ← hvCurr_eq, ← hMCurr_eq]
  rw [f_val_eq_of_mem_argminSet hxStar_ω hxStar, hinner_rewrite] at hraw
  linarith

private lemma stochGradLyapV_oneStep_le [CompleteSpace H] (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {k : ℕ} (hk : lyapStartIndex α ≤ k) (ω : Ω) :
    stochGradLyapV f gradf x s β α (f xStar) (k + 1) ω ≤
      stochGradLyapV f gradf x s β α (f xStar) k ω +
        s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
          (f (x k ω) - f xStar) -
        (1 / 32 : ℝ) * s k ^ 2 * timeScale α (k + 1) ^ 2 * ‖gradf (y k ω)‖ ^ 2 -
        ⟪stochZ gradf x s β α k ω -
            Optimization.metricProj (argminSet f) (stochZ gradf x s β α k ω),
          stochErrM Mx MxPrev My s β α k ω⟫_ℝ +
        s k ^ 2 * timeScale α (k + 1) ^ 2 * ⟪My k ω, gradf (y k ω)⟫_ℝ +
        (1 / 2 : ℝ) * ‖stochErrM Mx MxPrev My s β α k ω‖ ^ 2 +
        s k ^ 2 * timeScale α (k + 1) ^ 2 * ‖My k ω‖ ^ 2 := by
  have hk1 : 1 ≤ k := (one_le_lyapStartIndex α).trans hk
  have hk2 : 2 ≤ k := (two_le_lyapStartIndex α).trans hk
  have ht43 := four_thirds_le_timeScale_succ_of_ge h.alpha_gt_one hk
  let P : H → H := Optimization.metricProj (argminSet f)
  let xStar_ω : H := P (stochZ gradf x s β α k ω)
  have hxStar_ω : xStar_ω ∈ argminSet f :=
    Optimization.metricProj_mem hprob.nonempty_argminSet hprob.isClosed_argminSet
      hprob.convex_argminSet _
  have hraw := oneStep_lyap_ineq_raw_coercive hprob.convexOn hprob.hasLipschitzGrad hxStar_ω
    h.alpha_gt_one hk1 (h.step_nonneg k) (h.step_mul_L_le_one k) (h.step_succ_le k)
    (by linarith) (h.y_step_grad_add_err hk1 ω) (h.x_step_grad_add_err hk1 ω)
  have hsub := oneStep_lyapVec_sub (xStar := xStar_ω) gradf h.alpha_gt_one hk1
    (h.y_step_grad_add_err hk1 ω) (h.x_step_grad_add_err hk1 ω)
  simp only [stepLyapEnergy_apply, stepLyapVec_apply] at hraw
  dsimp only at hsub
  set vCurr : H := x (k - 1) ω - xStar_ω + timeScale α k •
    (x k ω - x (k - 1) ω + (β (k - 1) * √(s (k - 1))) • gradf (x (k - 1) ω))
  set vNext : H := x k ω - xStar_ω + timeScale α (k + 1) •
    (x (k + 1) ω - x k ω + (β k * √(s k)) • gradf (x k ω))
  set MCurr : H := (β k * √(s k) * timeScale α (k + 1)) • Mx k ω -
    (β (k - 1) * √(s (k - 1)) * timeScale α k) • MxPrev k ω +
    (s k * timeScale α (k + 1)) • My k ω
  have hvCurr_eq : vCurr = stochZ gradf x s β α k ω - xStar_ω := by
    simp only [vCurr, stochZ_apply]; abel
  have hvNext_eq : vNext = stochZ gradf x s β α (k + 1) ω - xStar_ω := by
    simp only [vNext, stochZ_apply, Nat.add_sub_cancel]; abel
  have hMCurr_eq : MCurr = stochErrM Mx MxPrev My s β α k ω := by
    simp only [MCurr, stochErrM_apply]
  have hnorm_curr : ‖vCurr‖ = Metric.infDist (stochZ gradf x s β α k ω) (argminSet f) := by
    rw [hvCurr_eq, Metric.infDist_eq_iInf]
    simp_rw [dist_eq_norm]
    exact (norm_eq_iInf_iff_real_inner_le_zero hprob.convex_argminSet hxStar_ω).mpr fun _ hw ↦
      Optimization.inner_sub_metricProj_le_zero hprob.nonempty_argminSet hprob.isClosed_argminSet
        hprob.convex_argminSet _ hw
  have hnorm_next : Metric.infDist (stochZ gradf x s β α (k + 1) ω) (argminSet f) ^ 2 ≤
      ‖vNext‖ ^ 2 := pow_le_pow_left₀ Metric.infDist_nonneg (by
    rw [hvNext_eq]; simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxStar_ω) 2
  have hinner_rewrite : ⟪MCurr, vNext⟫_ℝ = ⟪vCurr, MCurr⟫_ℝ -
      s k * timeScale α (k + 1) * ⟪MCurr, gradf (y k ω)⟫_ℝ - ‖MCurr‖ ^ 2 := by
    have hvNext_id : vNext = vCurr - (s k * timeScale α (k + 1)) • gradf (y k ω) - MCurr := by
      have : vNext - vCurr = -((s k * timeScale α (k + 1)) • gradf (y k ω)) - MCurr := by
        simpa [neg_smul] using hsub
      calc vNext = vCurr + (vNext - vCurr) := by abel
        _ = vCurr - (s k * timeScale α (k + 1)) • gradf (y k ω) - MCurr := by rw [this]; abel
    rw [hvNext_id, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm MCurr vCurr]
  have hqf := mul_le_mul_of_nonneg_left
    (detQuadForm_add_shift_ge (h.step_pos k) (h.beta_nonneg k) (h.beta_lt_half_sqrt k).le
      ht43 (gradf (x k ω)) (gradf (y k ω)))
    (mul_nonneg (h.step_nonneg k) (by linarith : 0 ≤ timeScale α (k + 1)))
  have hs_prev : s k ^ 2 ≤ s (k - 1) ^ 2 := by
    have h1 := h.step_succ_le (k - 1)
    rw [Nat.sub_add_cancel hk1] at h1
    exact pow_le_pow_left₀ (h.step_nonneg k) h1 2
  have ht_prev : timeScale α (k + 1) ^ 2 ≤ 4 * timeScale α k ^ 2 := by
    have ht1 := timeScale_succ_le_two_mul h.alpha_gt_one hk2
    have hsq := pow_le_pow_left₀ (timeScale_nonneg h.alpha_gt_one _) ht1 2
    linarith
  have hshift_prev : (3 / 64 : ℝ) * s k ^ 2 * timeScale α (k + 1) ^ 2 ≤
      stochGradShiftCoeff s α k := by
    dsimp only [stochGradShiftCoeff]
    have hm := mul_le_mul hs_prev ht_prev (sq_nonneg _) (sq_nonneg _)
    linarith
  have hshift_prev_sq := mul_le_mul_of_nonneg_right hshift_prev (sq_nonneg ‖gradf (x k ω)‖)
  have hshift_next : stochGradShiftCoeff s α (k + 1) =
      (3 / 16 : ℝ) * s k ^ 2 * timeScale α (k + 1) ^ 2 := by
    simp only [stochGradShiftCoeff, Nat.add_sub_cancel]
  dsimp only [stochGradLyapV]
  rw [stochLyapV_apply, stochLyapV_apply, hshift_next, ← hnorm_curr, ← hvCurr_eq, ← hMCurr_eq]
  rw [f_val_eq_of_mem_argminSet hxStar_ω hxStar, hinner_rewrite] at hraw
  linarith [show 0 ≤ (1 / 16 : ℝ) * s k ^ 2 * timeScale α (k + 1) ^ 2 *
    ‖gradf (x (k + 1) ω)‖ ^ 2 by positivity]

private lemma condExp_lyap_cond_le [CompleteSpace H] [IsFiniteMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {k : ℕ} (hk : lyapStartIndex α ≤ k)
    {V : ℕ → Ω → ℝ} (hV_sm : ∀ n, StronglyMeasurable[ℱ n] (V n))
    (hV_int : ∀ n, Integrable (V n) μ) {c₂ c₄ : ℝ}
    (hc₄_le : c₄ ≤ (7 / 2 : ℝ) * s k ^ 2 * timeScale α (k + 1) ^ 2)
    (hpt : ∀ ω,
      V (k + 1) ω ≤ V k ω +
        s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
          (f (x k ω) - f xStar) -
        c₂ * ‖gradf (y k ω)‖ ^ 2 -
        ⟪stochZ gradf x s β α k ω -
            Optimization.metricProj (argminSet f) (stochZ gradf x s β α k ω),
          stochErrM Mx MxPrev My s β α k ω⟫_ℝ +
        s k ^ 2 * timeScale α (k + 1) ^ 2 * ⟪My k ω, gradf (y k ω)⟫_ℝ +
        (1 / 2 : ℝ) * ‖stochErrM Mx MxPrev My s β α k ω‖ ^ 2 +
        c₄ * ‖My k ω‖ ^ 2) :
    μ[V (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦
      V k ω +
        s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
          (f (x k ω) - f xStar) -
        c₂ * condSqNorm (ℱ k) μ (fun ω' ↦ gradf (y k ω')) ω +
        timeScale α (k + 1) ^ 2 *
          stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (Mx n))
            (fun n ↦ condStd (ℱ n) μ (MxPrev n))
            (fun n ↦ condStd (ℱ n) μ (My n)) s β k ω := by
  have hk1 : 1 ≤ k := (one_le_lyapStartIndex α).trans hk
  let P : H → H := Optimization.metricProj (argminSet f)
  let c₁ : ℝ := s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2)
  let c₃ : ℝ := s k ^ 2 * timeScale α (k + 1) ^ 2
  let gA : Ω → ℝ := fun ω ↦ V k ω + c₁ * (f (x k ω) - f xStar)
  let g₃ : Ω → ℝ := fun ω ↦ ‖gradf (y k ω)‖ ^ 2
  let g₄ : Ω → ℝ := fun ω ↦ ⟪stochZ gradf x s β α k ω - P (stochZ gradf x s β α k ω),
    stochErrM Mx MxPrev My s β α k ω⟫_ℝ
  let g₅ : Ω → ℝ := fun ω ↦ ⟪My k ω, gradf (y k ω)⟫_ℝ
  let g₆ : Ω → ℝ := fun ω ↦ ‖stochErrM Mx MxPrev My s β α k ω‖ ^ 2
  let g₇ : Ω → ℝ := fun ω ↦ ‖My k ω‖ ^ 2
  have hgA : Integrable gA μ := (hV_int k).add ((integrable_obj_sub hprob h hxStar k).const_mul c₁)
  have hgy_lp := memLp_gradf_comp hprob.hasLipschitzGrad (h.memLp_y hprob.hasLipschitzGrad hk1)
  have hg₃ : Integrable g₃ μ := hgy_lp.integrable_norm_pow two_ne_zero
  have hg₄ : Integrable g₄ μ := by
    have hZ_lp := h.memLp_stochZ hprob.hasLipschitzGrad k
    have hP_lp : MemLp (fun ω ↦ P (stochZ gradf x s β α k ω)) 2 μ := by
      refine MemLp.mono' ((hZ_lp.norm.const_smul (1 : ℝ)).add (memLp_const ‖P 0‖))
        ((Optimization.continuous_metricProj (argminSet f)).comp_aestronglyMeasurable
          hZ_lp.aestronglyMeasurable)
        (ae_of_all μ fun ω ↦ ?_)
      have hlip := (Optimization.lipschitzWith_one_metricProj (argminSet f)).dist_le_mul
        (stochZ gradf x s β α k ω) 0
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, sub_zero] at hlip
      calc ‖P (stochZ gradf x s β α k ω)‖ =
            ‖(P (stochZ gradf x s β α k ω) - P 0) + P 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖P (stochZ gradf x s β α k ω) - P 0‖ + ‖P 0‖ := norm_add_le _ _
        _ ≤ 1 * ‖stochZ gradf x s β α k ω‖ + ‖P 0‖ := by linarith
    exact memLp_two_inner_integrable (hZ_lp.sub hP_lp) (h.memLp_stochErrM k)
  have hg₅ : Integrable g₅ μ := memLp_two_inner_integrable (h.memLp_my k) hgy_lp
  have hg₆ : Integrable g₆ μ := (h.memLp_stochErrM k).integrable_norm_pow two_ne_zero
  have hg₇ : Integrable g₇ μ := (h.memLp_my k).integrable_norm_pow two_ne_zero
  let rhs : Ω → ℝ := (((gA - c₂ • g₃) - g₄) + c₃ • g₅) + ((1 / 2 : ℝ) • g₆ + c₄ • g₇)
  have hmono := condExp_mono (m := ℱ k) (hV_int (k + 1))
    ((((hgA.sub (hg₃.smul c₂)).sub hg₄).add (hg₅.smul c₃)).add
      ((hg₆.smul (1 / 2 : ℝ)).add (hg₇.smul c₄)))
    (ae_of_all μ fun ω ↦ by
      simpa only [rhs, P, gA, g₃, g₄, g₅, g₆, g₇, c₁, c₃, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, add_assoc] using hpt ω)
  have hgA_c : μ[gA | ℱ k] = gA := condExp_of_stronglyMeasurable (ℱ.le k)
    ((hV_sm k).add
      (((hprob.hasLipschitzGrad.continuous.comp_stronglyMeasurable (h.stronglyMeasurable_x k)).sub
        stronglyMeasurable_const).const_mul c₁)) hgA
  have ht_le : timeScale α k ^ 2 ≤ timeScale α (k + 1) ^ 2 :=
    pow_le_pow_left₀ (timeScale_nonneg h.alpha_gt_one k)
      (timeScale_mono h.alpha_gt_one (Nat.le_succ k)) 2
  filter_upwards [hmono,
    condExp_add (((hgA.sub (hg₃.smul c₂)).sub hg₄).add (hg₅.smul c₃))
      ((hg₆.smul (1 / 2 : ℝ)).add (hg₇.smul c₄)) (ℱ k),
    condExp_add ((hgA.sub (hg₃.smul c₂)).sub hg₄) (hg₅.smul c₃) (ℱ k),
    condExp_sub (hgA.sub (hg₃.smul c₂)) hg₄ (ℱ k), condExp_sub hgA (hg₃.smul c₂) (ℱ k),
    condExp_add (hg₆.smul (1 / 2 : ℝ)) (hg₇.smul c₄) (ℱ k),
    condExp_smul c₂ g₃ (ℱ k) (μ := μ), condExp_smul c₃ g₅ (ℱ k) (μ := μ),
    condExp_smul (1 / 2 : ℝ) g₆ (ℱ k) (μ := μ), condExp_smul c₄ g₇ (ℱ k) (μ := μ),
    h.condExp_inner_proj_stochErrM_eq_zero hprob k,
    h.condExp_inner_my_gradf_y_eq_zero hprob.hasLipschitzGrad hk1,
    h.condExp_norm_sq_stochErrM_eq k,
    condSqNorm_ae_eq_condExp (ℱ k) μ (fun ω ↦ gradf (y k ω)),
    condSqNorm_ae_eq_condExp (ℱ k) μ (Mx k), condSqNorm_ae_eq_condExp (ℱ k) μ (MxPrev k),
    condSqNorm_ae_eq_condExp (ℱ k) μ (My k)]
    with ω hle ha1 ha2 hs1 hs2 ha4 hsm2 hsm3 hsm4 hsm5 h0p h0y hM hgy hmx hmxp hmy
  simp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 hs1 hs2 ha4
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsm2 hsm3 hsm4 hsm5 h0p h0y
  have heq_rhs : μ[rhs | ℱ k] ω = gA ω - c₂ * condSqNorm (ℱ k) μ (fun ω' ↦ gradf (y k ω')) ω +
      ((1 / 2 : ℝ) * (β k ^ 2 * s k * timeScale α (k + 1) ^ 2 * condSqNorm (ℱ k) μ (Mx k) ω +
        β (k - 1) ^ 2 * s (k - 1) * timeScale α k ^ 2 * condSqNorm (ℱ k) μ (MxPrev k) ω +
        s k ^ 2 * timeScale α (k + 1) ^ 2 * condSqNorm (ℱ k) μ (My k) ω) +
        c₄ * condSqNorm (ℱ k) μ (My k) ω) := by
    rw [ha1, ha2, hs1, hs2, ha4, hsm2, hsm3, hsm4, hsm5, hgA_c,
      h0p, h0y, hM, ← hgy, ← hmx, ← hmxp, ← hmy]; ring
  rw [heq_rhs] at hle
  refine hle.trans ?_
  rw [stochErrorCoeff_apply, condStd_sq, condStd_sq, condStd_sq]
  have h1 := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (β k)) (h.step_nonneg k))
    (sq_nonneg (timeScale α (k + 1)))) (condSqNorm_nonneg (ℱ k) μ (Mx k) ω)
  have hc2 := mul_nonneg (mul_nonneg (sq_nonneg (β (k - 1))) (h.step_nonneg (k - 1)))
    (condSqNorm_nonneg (ℱ k) μ (MxPrev k) ω)
  have h2a := mul_le_mul_of_nonneg_left ht_le hc2
  have h2b := mul_nonneg hc2 (sq_nonneg (timeScale α (k + 1)))
  have h3 := mul_le_mul_of_nonneg_right hc₄_le (condSqNorm_nonneg (ℱ k) μ (My k) ω)
  dsimp only [gA, c₁]; linarith

/-- Conditional one-step stochastic Lyapunov inequality for `stochLyapV` at `k ≥ lyapStartIndex α`
and `ε ≤ β k * (2 * √(s k) - β k)`. -/
theorem stochLyapV_condExp_le [CompleteSpace H] [IsFiniteMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {k : ℕ} (hk : lyapStartIndex α ≤ k)
    {ε : ℝ} (hε : ε ≤ β k * (2 * √(s k) - β k)) :
    μ[stochLyapV f gradf x s β α (f xStar) (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦
      stochLyapV f gradf x s β α (f xStar) k ω +
        s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
          (f (x k ω) - f xStar) -
        (ε / 2) * s k * timeScale α (k + 1) ^ 2 *
          condSqNorm (ℱ k) μ (fun ω' ↦ gradf (y k ω')) ω +
        timeScale α (k + 1) ^ 2 *
          stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (Mx n))
            (fun n ↦ condStd (ℱ n) μ (MxPrev n))
            (fun n ↦ condStd (ℱ n) μ (My n)) s β k ω :=
  condExp_lyap_cond_le hprob h hxStar hk
    (h.stronglyAdapted_stochLyapV hprob.hasLipschitzGrad (f xStar))
    (h.integrable_stochLyapV hprob (f xStar))
    (by nlinarith [sq_nonneg (s k), sq_nonneg (timeScale α (k + 1))])
    (stochLyapV_oneStep_le hprob h hxStar hk hε)

private lemma stochGradLyapV_condExp_le [CompleteSpace H] [IsFiniteMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {k : ℕ} (hk : lyapStartIndex α ≤ k) :
    μ[stochGradLyapV f gradf x s β α (f xStar) (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦
      stochGradLyapV f gradf x s β α (f xStar) k ω +
        s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
          (f (x k ω) - f xStar) -
        (1 / 32 : ℝ) * s k ^ 2 * timeScale α (k + 1) ^ 2 *
          condSqNorm (ℱ k) μ (fun ω' ↦ gradf (y k ω')) ω +
        timeScale α (k + 1) ^ 2 *
          stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (Mx n))
            (fun n ↦ condStd (ℱ n) μ (MxPrev n))
            (fun n ↦ condStd (ℱ n) μ (My n)) s β k ω :=
  condExp_lyap_cond_le hprob h hxStar hk
    (stronglyAdapted_stochGradLyapV hprob h (f xStar))
    (integrable_stochGradLyapV hprob h (f xStar))
    (by nlinarith [sq_nonneg (s k), sq_nonneg (timeScale α (k + 1))])
    (stochGradLyapV_oneStep_le hprob h hxStar hk)

end OneStepStochLyap

/-! ### Shifted Almost-Supermartingale Setup and Integrated Telescoping -/

section RobbinsSiegmundAndTelescope
variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
  {f : H → ℝ} {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H}
  {s β : ℕ → ℝ} {α L : ℝ}

private def shiftFiltration (ℱ : Filtration ℕ mΩ) (k₀ : ℕ) : Filtration ℕ mΩ where
  seq n := ℱ (n + k₀)
  mono' _ _ hmn := ℱ.mono (Nat.add_le_add_right hmn k₀)
  le' n := ℱ.le (n + k₀)

private lemma stochLyapV_ae_summable_and_tendsto [IsFiniteMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hvar : StochVarSummable ℱ μ Mx MxPrev My s) {xStar : H} (hxStar : xStar ∈ argminSet f) :
    (∀ᵐ ω ∂μ, Summable (fun n ↦ objCoeff s α (n + lyapStartIndex α) *
      (f (x (n + lyapStartIndex α) ω) - f xStar))) ∧
    (∀ᵐ ω ∂μ, Summable (fun n ↦ gradCoeff s β α (n + lyapStartIndex α) *
      condSqNorm (ℱ (n + lyapStartIndex α)) μ
        (fun ω' ↦ gradf (y (n + lyapStartIndex α) ω')) ω)) ∧
    (∀ᵐ ω ∂μ, ∃ v ≥ 0, Tendsto (fun k ↦ stochLyapV f gradf x s β α (f xStar) k ω)
      atTop (𝓝 v)) := by
  let k₀ := lyapStartIndex α
  let D₁ : ℕ → Ω → ℝ := fun n ω ↦ objCoeff s α (n + k₀) * (f (x (n + k₀) ω) - f xStar)
  let D₂ : ℕ → Ω → ℝ := fun n ω ↦ gradCoeff s β α (n + k₀) *
    condSqNorm (ℱ (n + k₀)) μ (fun ω' ↦ gradf (y (n + k₀) ω')) ω
  let ξ : ℕ → Ω → ℝ := fun n ω ↦
    timeScale α (n + k₀ + 1) ^ 2 * errCoeffStd ℱ μ Mx MxPrev My s β (n + k₀) ω
  have hD₁_nn : ∀ n ω, 0 ≤ D₁ n ω := fun n ω ↦ by
    have hle := timeScale_sq_sub_le h.alpha_ge_three
      ((one_le_lyapStartIndex α).trans (Nat.le_add_left k₀ n))
    exact mul_nonneg (mul_nonneg (h.step_nonneg _) (by linarith))
      (sub_nonneg_of_mem_argminSet hxStar _)
  have hD₂_nn : ∀ n ω, 0 ≤ D₂ n ω := fun n ω ↦
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (eps_max_pos h _).le zero_le_two)
      (h.step_nonneg _)) (sq_nonneg _)) (condSqNorm_nonneg _ _ _ _)
  have hD_adapt : StronglyAdapted (shiftFiltration ℱ k₀) (fun n ω ↦ D₁ n ω + D₂ n ω) := fun n ↦
    (((hprob.hasLipschitzGrad.continuous.comp_stronglyMeasurable
      (h.stronglyMeasurable_x (n + k₀))).sub stronglyMeasurable_const).const_mul _).add
      ((stronglyMeasurable_condSqNorm (ℱ (n + k₀)) μ _).const_mul _)
  have hξ_adapt : StronglyAdapted (shiftFiltration ℱ k₀) ξ := fun n ↦ by
    rw [show ξ n = fun ω ↦ timeScale α (n + k₀ + 1) ^ 2 *
          ((4 * β (n + k₀) ^ 2 * s (n + k₀)) * condSqNorm (ℱ (n + k₀)) μ (Mx (n + k₀)) ω +
            (β (n + k₀ - 1) ^ 2 * s (n + k₀ - 1)) *
              condSqNorm (ℱ (n + k₀)) μ (MxPrev (n + k₀)) ω +
            (4 * s (n + k₀) ^ 2) * condSqNorm (ℱ (n + k₀)) μ (My (n + k₀)) ω) by
          ext ω; simp only [ξ, stochErrorCoeff_apply, condStd_sq]]
    exact ((((stronglyMeasurable_condSqNorm (ℱ (n + k₀)) μ _).const_mul _).add
      ((stronglyMeasurable_condSqNorm (ℱ (n + k₀)) μ _).const_mul _)).add
      ((stronglyMeasurable_condSqNorm (ℱ (n + k₀)) μ _).const_mul _)).const_mul _
  have hξ_sum : ∀ᵐ ω ∂μ, Summable (fun n ↦ ξ n ω) := by
    filter_upwards [ae_summable_timeScale_sq_stochErrorCoeff h hvar] with ω hω
    exact (summable_nat_add_iff k₀).2 hω
  obtain ⟨hD_sum, hV_lim⟩ := robbins_siegmund_almost_supermartingale
    (ℛ := shiftFiltration ℱ k₀)
    (fun n ↦ h.stronglyAdapted_stochLyapV hprob.hasLipschitzGrad (f xStar) (n + k₀))
    hD_adapt hξ_adapt
    (fun n ↦ h.integrable_stochLyapV hprob (f xStar) (n + k₀))
    (fun n ↦ ae_of_all μ fun ω ↦ stochLyapV_nonneg hxStar (h.step_nonneg _) ω)
    (fun n ↦ ae_of_all μ fun ω ↦ add_nonneg (hD₁_nn n ω) (hD₂_nn n ω))
    (fun n ↦ ae_of_all μ fun ω ↦
      mul_nonneg (sq_nonneg _) (stochErrorCoeff_nonneg h.step_nonneg _ ω))
    hξ_sum
    fun n ↦ by
      have hstep := stochLyapV_condExp_le hprob h hxStar (k := n + k₀) (Nat.le_add_left k₀ n) le_rfl
      change μ[fun ω ↦ stochLyapV f gradf x s β α (f xStar) (n + 1 + k₀) ω | ℱ (n + k₀)] ≤ᵐ[μ] _
      rw [show n + 1 + k₀ = n + k₀ + 1 by omega]
      filter_upwards [hstep] with ω hω
      simp only [D₁, D₂, ξ, objCoeff, gradCoeff, errCoeffStd]; linarith
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hD_sum] with ω hω
    exact Summable.of_nonneg_of_le (fun n ↦ hD₁_nn n ω)
      (fun n ↦ le_add_of_nonneg_right (hD₂_nn n ω)) hω
  · filter_upwards [hD_sum] with ω hω
    exact Summable.of_nonneg_of_le (fun n ↦ hD₂_nn n ω)
      (fun n ↦ le_add_of_nonneg_left (hD₁_nn n ω)) hω
  · filter_upwards [hV_lim] with ω ⟨v, hv0, hv⟩
    exact ⟨v, hv0, (tendsto_add_atTop_iff_nat k₀).1 hv⟩

private lemma stochGradLyapV_ae_summable [IsFiniteMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hvar : StochVarSummable ℱ μ Mx MxPrev My s) {xStar : H} (hxStar : xStar ∈ argminSet f) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ ((1 / 32 : ℝ) * s (n + lyapStartIndex α) ^ 2 *
      timeScale α (n + lyapStartIndex α + 1) ^ 2) *
      condSqNorm (ℱ (n + lyapStartIndex α)) μ
        (fun ω' ↦ gradf (y (n + lyapStartIndex α) ω')) ω) := by
  let k₀ := lyapStartIndex α
  let D₁ : ℕ → Ω → ℝ := fun n ω ↦ objCoeff s α (n + k₀) * (f (x (n + k₀) ω) - f xStar)
  let D₂ : ℕ → Ω → ℝ := fun n ω ↦ ((1 / 32 : ℝ) * s (n + k₀) ^ 2 *
    timeScale α (n + k₀ + 1) ^ 2) *
    condSqNorm (ℱ (n + k₀)) μ (fun ω' ↦ gradf (y (n + k₀) ω')) ω
  let ξ : ℕ → Ω → ℝ := fun n ω ↦
    timeScale α (n + k₀ + 1) ^ 2 * errCoeffStd ℱ μ Mx MxPrev My s β (n + k₀) ω
  have hD₁_nn : ∀ n ω, 0 ≤ D₁ n ω := fun n ω ↦ by
    have hle := timeScale_sq_sub_le h.alpha_ge_three
      ((one_le_lyapStartIndex α).trans (Nat.le_add_left k₀ n))
    exact mul_nonneg (mul_nonneg (h.step_nonneg _) (by linarith))
      (sub_nonneg_of_mem_argminSet hxStar _)
  have hD₂_nn : ∀ n ω, 0 ≤ D₂ n ω := fun n ω ↦
    mul_nonneg (by positivity) (condSqNorm_nonneg _ _ _ _)
  have hD_adapt : StronglyAdapted (shiftFiltration ℱ k₀) (fun n ω ↦ D₁ n ω + D₂ n ω) := fun n ↦
    (((hprob.hasLipschitzGrad.continuous.comp_stronglyMeasurable
      (h.stronglyMeasurable_x (n + k₀))).sub stronglyMeasurable_const).const_mul _).add
      ((stronglyMeasurable_condSqNorm (ℱ (n + k₀)) μ _).const_mul _)
  have hξ_adapt : StronglyAdapted (shiftFiltration ℱ k₀) ξ := fun n ↦ by
    rw [show ξ n = fun ω ↦ timeScale α (n + k₀ + 1) ^ 2 *
          ((4 * β (n + k₀) ^ 2 * s (n + k₀)) * condSqNorm (ℱ (n + k₀)) μ (Mx (n + k₀)) ω +
            (β (n + k₀ - 1) ^ 2 * s (n + k₀ - 1)) *
              condSqNorm (ℱ (n + k₀)) μ (MxPrev (n + k₀)) ω +
            (4 * s (n + k₀) ^ 2) * condSqNorm (ℱ (n + k₀)) μ (My (n + k₀)) ω) by
          ext ω; simp only [ξ, stochErrorCoeff_apply, condStd_sq]]
    exact ((((stronglyMeasurable_condSqNorm (ℱ (n + k₀)) μ _).const_mul _).add
      ((stronglyMeasurable_condSqNorm (ℱ (n + k₀)) μ _).const_mul _)).add
      ((stronglyMeasurable_condSqNorm (ℱ (n + k₀)) μ _).const_mul _)).const_mul _
  have hξ_sum : ∀ᵐ ω ∂μ, Summable (fun n ↦ ξ n ω) := by
    filter_upwards [ae_summable_timeScale_sq_stochErrorCoeff h hvar] with ω hω
    exact (summable_nat_add_iff k₀).2 hω
  obtain ⟨hD_sum, _⟩ := robbins_siegmund_almost_supermartingale
    (ℛ := shiftFiltration ℱ k₀)
    (fun n ↦ stronglyAdapted_stochGradLyapV hprob h (f xStar) (n + k₀))
    hD_adapt hξ_adapt
    (fun n ↦ integrable_stochGradLyapV hprob h (f xStar) (n + k₀))
    (fun n ↦ ae_of_all μ fun ω ↦ stochGradLyapV_nonneg hxStar (h.step_nonneg _) ω)
    (fun n ↦ ae_of_all μ fun ω ↦ add_nonneg (hD₁_nn n ω) (hD₂_nn n ω))
    (fun n ↦ ae_of_all μ fun ω ↦
      mul_nonneg (sq_nonneg _) (stochErrorCoeff_nonneg h.step_nonneg _ ω))
    hξ_sum
    fun n ↦ by
      have hstep := stochGradLyapV_condExp_le hprob h hxStar (k := n + k₀) (Nat.le_add_left k₀ n)
      change μ[fun ω ↦ stochGradLyapV f gradf x s β α (f xStar) (n + 1 + k₀) ω |
        ℱ (n + k₀)] ≤ᵐ[μ] _
      rw [show n + 1 + k₀ = n + k₀ + 1 by omega]
      filter_upwards [hstep] with ω hω
      simp only [D₁, D₂, ξ, objCoeff, errCoeffStd]
      linarith
  filter_upwards [hD_sum] with ω hω
  exact Summable.of_nonneg_of_le (fun n ↦ hD₂_nn n ω)
    (fun n ↦ le_add_of_nonneg_left (hD₁_nn n ω)) hω

private lemma integral_stochLyapV_telescope [IsFiniteMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {k : ℕ} (hk : lyapStartIndex α ≤ k) :
    (∫ ω, stochLyapV f gradf x s β α (f xStar) k ω ∂μ) +
      ∑ i ∈ Finset.Ico (lyapStartIndex α) k, objCoeff s α i * ∫ ω, (f (x i ω) - f xStar) ∂μ +
      ∑ i ∈ Finset.Ico (lyapStartIndex α) k, gradCoeff s β α i * ∫ ω, ‖gradf (y i ω)‖ ^ 2 ∂μ ≤
    (∫ ω, stochLyapV f gradf x s β α (f xStar) (lyapStartIndex α) ω ∂μ) +
      ∑ i ∈ Finset.Ico (lyapStartIndex α) k,
        timeScale α (i + 1) ^ 2 * ∫ ω, errCoeffStd ℱ μ Mx MxPrev My s β i ω ∂μ := by
  have hstep : ∀ i ≥ lyapStartIndex α,
      (∫ ω, stochLyapV f gradf x s β α (f xStar) (i + 1) ω ∂μ) -
        (∫ ω, stochLyapV f gradf x s β α (f xStar) i ω ∂μ) +
        objCoeff s α i * (∫ ω, (f (x i ω) - f xStar) ∂μ) +
        gradCoeff s β α i * (∫ ω, ‖gradf (y i ω)‖ ^ 2 ∂μ) ≤
      timeScale α (i + 1) ^ 2 * ∫ ω, errCoeffStd ℱ μ Mx MxPrev My s β i ω ∂μ := fun i hi ↦ by
    let c₁ : ℝ := s i * (timeScale α (i + 1) ^ 2 - timeScale α (i + 1) - timeScale α i ^ 2)
    have h1 := h.integrable_stochLyapV hprob (f xStar) i
    have h2 := (integrable_obj_sub hprob h hxStar i).const_mul c₁
    have h3 := (integrable_condSqNorm (ℱ i) μ (fun ω' ↦ gradf (y i ω'))).const_mul
      (gradCoeff s β α i)
    have h4 := (integrable_errCoeffStd ℱ μ Mx MxPrev My s β i).const_mul (timeScale α (i + 1) ^ 2)
    have h12 : Integrable (fun ω ↦ stochLyapV f gradf x s β α (f xStar) i ω +
        c₁ * (f (x i ω) - f xStar)) μ := h1.add h2
    have h123 : Integrable (fun ω ↦ stochLyapV f gradf x s β α (f xStar) i ω +
        c₁ * (f (x i ω) - f xStar) -
        gradCoeff s β α i * condSqNorm (ℱ i) μ (fun ω' ↦ gradf (y i ω')) ω) μ := h12.sub h3
    have hint := integral_mono_ae integrable_condExp (h123.add h4)
      (stochLyapV_condExp_le hprob h hxStar hi le_rfl)
    simp only [Pi.add_apply] at hint
    rw [integral_condExp (ℱ.le i), integral_add h123 h4, integral_sub h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_condSqNorm (ℱ.le i)]
      at hint
    dsimp only [c₁] at hint; linarith
  have hsum := Finset.sum_le_sum fun i (hi : i ∈ Finset.Ico (lyapStartIndex α) k) ↦
    hstep i (Finset.mem_Ico.1 hi).1
  have htel : ∑ i ∈ Finset.Ico (lyapStartIndex α) k,
      ((∫ ω, stochLyapV f gradf x s β α (f xStar) (i + 1) ω ∂μ) -
        (∫ ω, stochLyapV f gradf x s β α (f xStar) i ω ∂μ)) =
      (∫ ω, stochLyapV f gradf x s β α (f xStar) k ω ∂μ) -
        (∫ ω, stochLyapV f gradf x s β α (f xStar) (lyapStartIndex α) ω ∂μ) := by
    rw [Finset.sum_Ico_eq_sub _ hk,
      Finset.sum_range_sub (fun j ↦ ∫ ω, stochLyapV f gradf x s β α (f xStar) j ω ∂μ) k,
      Finset.sum_range_sub (fun j ↦ ∫ ω, stochLyapV f gradf x s β α (f xStar) j ω ∂μ)
        (lyapStartIndex α)]; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, htel] at hsum; linarith

private lemma summable_exp_grad_sq_uncond [IsFiniteMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hL2 : StochL2VarSummable μ Mx MxPrev My s) {xStar : H} (hxStar : xStar ∈ argminSet f) :
    Summable (fun n ↦ ((1 / 32 : ℝ) * s (n + lyapStartIndex α) ^ 2 *
      timeScale α (n + lyapStartIndex α + 1) ^ 2) *
      ∫ ω, ‖gradf (y (n + lyapStartIndex α) ω)‖ ^ 2 ∂μ) := by
  let k₀ := lyapStartIndex α
  let b : ℕ → ℝ := fun i ↦ ((1 / 32 : ℝ) * s i ^ 2 * timeScale α (i + 1) ^ 2) *
    ∫ ω, ‖gradf (y i ω)‖ ^ 2 ∂μ
  have hstep : ∀ i ≥ k₀,
      (∫ ω, stochGradLyapV f gradf x s β α (f xStar) (i + 1) ω ∂μ) -
        (∫ ω, stochGradLyapV f gradf x s β α (f xStar) i ω ∂μ) + b i ≤
      timeScale α (i + 1) ^ 2 * ∫ ω, errCoeffStd ℱ μ Mx MxPrev My s β i ω ∂μ := fun i hi ↦ by
    let c₁ : ℝ := s i * (timeScale α (i + 1) ^ 2 - timeScale α (i + 1) - timeScale α i ^ 2)
    let g₂ : ℝ := (1 / 32 : ℝ) * s i ^ 2 * timeScale α (i + 1) ^ 2
    have h1 := integrable_stochGradLyapV hprob h (f xStar) i
    have h2 := (integrable_obj_sub hprob h hxStar i).const_mul c₁
    have h3 := (integrable_condSqNorm (ℱ i) μ (fun ω' ↦ gradf (y i ω'))).const_mul g₂
    have h4 := (integrable_errCoeffStd ℱ μ Mx MxPrev My s β i).const_mul (timeScale α (i + 1) ^ 2)
    have h12 : Integrable (fun ω ↦ stochGradLyapV f gradf x s β α (f xStar) i ω +
        c₁ * (f (x i ω) - f xStar)) μ := h1.add h2
    have h123 : Integrable (fun ω ↦ stochGradLyapV f gradf x s β α (f xStar) i ω +
        c₁ * (f (x i ω) - f xStar) -
        g₂ * condSqNorm (ℱ i) μ (fun ω' ↦ gradf (y i ω')) ω) μ := h12.sub h3
    have hint := integral_mono_ae integrable_condExp (h123.add h4)
      (stochGradLyapV_condExp_le hprob h hxStar hi)
    simp only [Pi.add_apply] at hint
    rw [integral_condExp (ℱ.le i), integral_add h123 h4, integral_sub h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_condSqNorm (ℱ.le i)]
      at hint
    have hc₁_le : c₁ * ∫ ω, (f (x i ω) - f xStar) ∂μ ≤ 0 := by
      have hts := timeScale_sq_sub_le h.alpha_ge_three ((one_le_lyapStartIndex α).trans hi)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (h.step_nonneg i) hts)
        (integral_nonneg fun ω ↦ sub_nonneg_of_mem_argminSet hxStar (x i ω))
    dsimp only [b, c₁, g₂] at hint hc₁_le ⊢
    linarith
  have he_sum := summable_integral_timeScale_sq_stochErrorCoeff h hL2
  refine summable_of_sum_range_le
    (c := (∫ ω, stochGradLyapV f gradf x s β α (f xStar) k₀ ω ∂μ) +
      ∑' i, timeScale α (i + 1) ^ 2 * ∫ ω, errCoeffStd ℱ μ Mx MxPrev My s β i ω ∂μ)
    (fun n ↦ mul_nonneg (by positivity) (integral_nonneg fun ω ↦ sq_nonneg ‖gradf (y (n + k₀) ω)‖))
    fun N ↦ ?_
  have hsum := Finset.sum_le_sum fun i (hi : i ∈ Finset.Ico k₀ (k₀ + N)) ↦
    hstep i (Finset.mem_Ico.1 hi).1
  have htel : ∑ i ∈ Finset.Ico k₀ (k₀ + N),
      ((∫ ω, stochGradLyapV f gradf x s β α (f xStar) (i + 1) ω ∂μ) -
        (∫ ω, stochGradLyapV f gradf x s β α (f xStar) i ω ∂μ)) =
      (∫ ω, stochGradLyapV f gradf x s β α (f xStar) (k₀ + N) ω ∂μ) -
        (∫ ω, stochGradLyapV f gradf x s β α (f xStar) k₀ ω ∂μ) := by
    rw [Finset.sum_Ico_eq_sub _ (Nat.le_add_right k₀ N),
      Finset.sum_range_sub (fun j ↦ ∫ ω, stochGradLyapV f gradf x s β α (f xStar) j ω ∂μ) (k₀ + N),
      Finset.sum_range_sub (fun j ↦ ∫ ω, stochGradLyapV f gradf x s β α (f xStar) j ω ∂μ) k₀]
    ring
  have hVk_nn : 0 ≤ ∫ ω, stochGradLyapV f gradf x s β α (f xStar) (k₀ + N) ω ∂μ :=
    integral_nonneg fun ω ↦ stochGradLyapV_nonneg hxStar (h.step_nonneg _) ω
  have htsum_le := he_sum.sum_le_tsum (Finset.Ico k₀ (k₀ + N)) fun i _ ↦
    mul_nonneg (sq_nonneg _) (integral_nonneg fun ω ↦ stochErrorCoeff_nonneg h.step_nonneg i ω)
  have hshift : ∑ n ∈ Finset.range N, b (n + k₀) = ∑ i ∈ Finset.Ico k₀ (k₀ + N), b i := by
    refine Finset.sum_bij (fun n _ ↦ n + k₀) (fun n hn ↦ ?_) (fun _ _ _ _ heq ↦ by omega)
      (fun i hi ↦ ⟨i - k₀, Finset.mem_range.2 (by rw [Finset.mem_Ico] at hi; omega),
        by rw [Finset.mem_Ico] at hi; omega⟩) (fun _ _ ↦ rfl)
    rw [Finset.mem_range] at hn; rw [Finset.mem_Ico]; omega
  rw [Finset.sum_add_distrib, htel] at hsum
  linarith

private lemma summable_exp_dissip [IsFiniteMeasure μ] (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hL2 : StochL2VarSummable μ Mx MxPrev My s) {xStar : H} (hxStar : xStar ∈ argminSet f) :
    Summable (fun n ↦ objCoeff s α (n + lyapStartIndex α) *
      ∫ ω, (f (x (n + lyapStartIndex α) ω) - f xStar) ∂μ) ∧
    Summable (fun n ↦ gradCoeff s β α (n + lyapStartIndex α) *
      ∫ ω, ‖gradf (y (n + lyapStartIndex α) ω)‖ ^ 2 ∂μ) := by
  let k₀ := lyapStartIndex α
  let a : ℕ → ℝ := fun i ↦ objCoeff s α i * ∫ ω, (f (x i ω) - f xStar) ∂μ
  let b : ℕ → ℝ := fun i ↦ gradCoeff s β α i * ∫ ω, ‖gradf (y i ω)‖ ^ 2 ∂μ
  have ha_nn : ∀ i ≥ k₀, 0 ≤ a i := fun i hi ↦ by
    have hts := timeScale_sq_sub_le h.alpha_ge_three ((one_le_lyapStartIndex α).trans hi)
    exact mul_nonneg (mul_nonneg (h.step_nonneg i) (by linarith))
      (integral_nonneg fun ω ↦ sub_nonneg_of_mem_argminSet hxStar (x i ω))
  have hb_nn : ∀ i, 0 ≤ b i := fun i ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (div_nonneg (eps_max_pos h i).le zero_le_two) (h.step_nonneg i)) (sq_nonneg _))
    (integral_nonneg fun ω ↦ sq_nonneg ‖gradf (y i ω)‖)
  have he_sum := summable_integral_timeScale_sq_stochErrorCoeff h hL2
  have hcomb : Summable (fun n ↦ a (n + k₀) + b (n + k₀)) := by
    refine summable_of_sum_range_le
      (c := (∫ ω, stochLyapV f gradf x s β α (f xStar) k₀ ω ∂μ) +
        ∑' i, timeScale α (i + 1) ^ 2 * ∫ ω, errCoeffStd ℱ μ Mx MxPrev My s β i ω ∂μ)
      (fun n ↦ add_nonneg (ha_nn _ (Nat.le_add_left k₀ n)) (hb_nn _)) fun N ↦ ?_
    have htel := integral_stochLyapV_telescope hprob h hxStar
      (k := k₀ + N) (Nat.le_add_right k₀ N)
    have hVk_nn : 0 ≤ ∫ ω, stochLyapV f gradf x s β α (f xStar) (k₀ + N) ω ∂μ :=
      integral_nonneg fun ω ↦ stochLyapV_nonneg hxStar (h.step_nonneg _) ω
    have htsum_le := he_sum.sum_le_tsum (Finset.Ico k₀ (k₀ + N)) fun i _ ↦
      mul_nonneg (sq_nonneg _) (integral_nonneg fun ω ↦ stochErrorCoeff_nonneg h.step_nonneg i ω)
    have hshift : ∑ n ∈ Finset.range N, (a (n + k₀) + b (n + k₀)) =
        (∑ i ∈ Finset.Ico k₀ (k₀ + N), a i) + ∑ i ∈ Finset.Ico k₀ (k₀ + N), b i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_bij (fun n _ ↦ n + k₀) (fun n hn ↦ ?_) (fun _ _ _ _ heq ↦ by omega)
        (fun i hi ↦ ⟨i - k₀, Finset.mem_range.2 (by rw [Finset.mem_Ico] at hi; omega),
          by rw [Finset.mem_Ico] at hi; omega⟩) (fun _ _ ↦ rfl)
      rw [Finset.mem_range] at hn; rw [Finset.mem_Ico]; omega
    dsimp only [a, b] at hshift ⊢; linarith
  exact ⟨Summable.of_nonneg_of_le (fun n ↦ ha_nn _ (Nat.le_add_left k₀ n))
      (fun n ↦ le_add_of_nonneg_right (hb_nn _)) hcomb,
    Summable.of_nonneg_of_le (fun n ↦ hb_nn _)
      (fun n ↦ le_add_of_nonneg_left (ha_nn _ (Nat.le_add_left k₀ n))) hcomb⟩

end RobbinsSiegmundAndTelescope

/-! ### Stochastic Convergence Rates (`stochLyapV`, Objective, and Gradients) -/

section StochasticRates
variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
  {f : H → ℝ} {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H}
  {s β : ℕ → ℝ} {α L : ℝ}

/-- Almost-sure convergence of the stochastic Lyapunov energy `stochLyapV` to a nonnegative
random limit under `StochVarSummable`. -/
theorem stochLyapV_ae_tendsto [IsFiniteMeasure μ] (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hvar : StochVarSummable ℱ μ Mx MxPrev My s) {xStar : H} (hxStar : xStar ∈ argminSet f) :
    ∀ᵐ ω ∂μ, ∃ v ≥ 0, Tendsto (fun k : ℕ ↦ stochLyapV f gradf x s β α (f xStar) k ω)
      atTop (𝓝 v) :=
  (stochLyapV_ae_summable_and_tendsto hprob h hvar hxStar).2.2

/-- Explicit almost-sure `1 / (s_k k²)` objective suboptimality upper bound for all `k ≥ 1`. -/
theorem stoch_obj_ae_rate_le [IsFiniteMeasure μ] (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hvar : StochVarSummable ℱ μ Mx MxPrev My s) {xStar : H} (hxStar : xStar ∈ argminSet f) :
    ∀ᵐ ω ∂μ, ∃ C ≥ 0, ∀ k ≥ 1, f (x k ω) - f xStar ≤ C / (s k * (k : ℝ) ^ 2) := by
  have hd : 0 < α - 1 := sub_pos.2 h.alpha_gt_one
  filter_upwards [stochLyapV_ae_tendsto hprob h hvar hxStar] with ω ⟨_, _, hv⟩
  obtain ⟨M, hM⟩ := hv.bddAbove_range
  have hM0 : 0 ≤ M := (stochLyapV_nonneg hxStar (h.step_nonneg 0) ω).trans (hM ⟨0, rfl⟩)
  let C : ℝ := max (4 * (α - 1) ^ 2 * M) (s 1 * (f (x 1 ω) - f xStar))
  refine ⟨C, (by positivity : 0 ≤ 4 * (α - 1) ^ 2 * M).trans (le_max_left _ _), fun k hk ↦ ?_⟩
  rw [le_div_iff₀ (mul_pos (h.step_pos k) (sq_pos_of_pos (Nat.cast_pos.2 hk)))]
  rcases hk.eq_or_lt with rfl | hk2
  · rw [Nat.cast_one, one_pow, mul_one, mul_comm]; exact le_max_right _ _
  · have hVk : s k * timeScale α k ^ 2 * (f (x k ω) - f xStar) ≤ M := by
      have hle : stochLyapV f gradf x s β α (f xStar) k ω ≤ M := hM ⟨k, rfl⟩
      rw [stochLyapV_apply] at hle
      have hdist : 0 ≤ (1 / 2 : ℝ) *
          Metric.infDist (stochZ gradf x s β α k ω) (argminSet f) ^ 2 := by positivity
      linarith
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have htk : (k : ℝ) ^ 2 / (4 * (α - 1) ^ 2) ≤ timeScale α k ^ 2 := by
      rw [timeScale_of_pos α hk, div_pow]
      have hdiv := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith : (k : ℝ) / 2 ≤ (k : ℝ) - 1) 2)
        (sq_nonneg (α - 1))
      have heq : ((k : ℝ) / 2) ^ 2 / (α - 1) ^ 2 = (k : ℝ) ^ 2 / (4 * (α - 1) ^ 2) := by
        field_simp [hd.ne']; ring
      linarith
    have hlow : (f (x k ω) - f xStar) * (s k * (k : ℝ) ^ 2) / (4 * (α - 1) ^ 2) ≤ M := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htk (h.step_nonneg k))
        (sub_nonneg_of_mem_argminSet hxStar (x k ω))
      linarith [show s k * ((k : ℝ) ^ 2 / (4 * (α - 1) ^ 2)) * (f (x k ω) - f xStar) =
          (f (x k ω) - f xStar) * (s k * (k : ℝ) ^ 2) / (4 * (α - 1) ^ 2) by ring]
    exact ((div_le_iff₀ (by positivity)).1 hlow).trans (by rw [mul_comm]; exact le_max_left _ _)

/-- Almost-sure `O(1 / (s_k k²))` objective convergence rate under `StochVarSummable`. -/
theorem stoch_obj_ae_rate_O [IsFiniteMeasure μ] (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hvar : StochVarSummable ℱ μ Mx MxPrev My s) {xStar : H} (hxStar : xStar ∈ argminSet f) :
    ∀ᵐ ω ∂μ, (fun k : ℕ ↦ f (x k ω) - f xStar) =O[atTop]
      (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2)) := by
  filter_upwards [stoch_obj_ae_rate_le hprob h hvar hxStar] with ω ⟨C, _, hC⟩
  refine isBigO_iff.2 ⟨C, eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (sub_nonneg_of_mem_argminSet hxStar (x k ω)),
    Real.norm_of_nonneg (by have := h.step_nonneg k; positivity), mul_one_div]
  exact hC k hk

/-- Expectation objective convergence rate on `k ≥ lyapStartIndex α`, requiring no summability
assumption beyond `IsStochIGAHD`. -/
theorem stoch_obj_exp_rate [IsFiniteMeasure μ] (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {k : ℕ} (hk : lyapStartIndex α ≤ k) :
    ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
      ((α - 1) ^ 2 * ∫ ω, stochLyapV f gradf x s β α (f xStar) (lyapStartIndex α) ω ∂μ +
        ∑ i ∈ Finset.Ico (lyapStartIndex α) k, (i : ℝ) ^ 2 *
          ∫ ω, stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (Mx n))
            (fun n ↦ condStd (ℱ n) μ (MxPrev n))
            (fun n ↦ condStd (ℱ n) μ (My n)) s β i ω ∂μ) /
      (s k * ((k : ℝ) - 1) ^ 2) := by
  have hk2 : 2 ≤ k := (two_le_lyapStartIndex α).trans hk
  have hd : 0 < α - 1 := sub_pos.2 h.alpha_gt_one
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have htel := integral_stochLyapV_telescope hprob h hxStar hk
  have hsum1_nn : 0 ≤ ∑ i ∈ Finset.Ico (lyapStartIndex α) k,
      objCoeff s α i * ∫ ω, (f (x i ω) - f xStar) ∂μ := Finset.sum_nonneg fun i hi ↦ by
    have hts := timeScale_sq_sub_le h.alpha_ge_three
      ((one_le_lyapStartIndex α).trans (Finset.mem_Ico.1 hi).1)
    exact mul_nonneg (mul_nonneg (h.step_nonneg i) (by linarith))
      (integral_nonneg fun ω ↦ sub_nonneg_of_mem_argminSet hxStar (x i ω))
  have hsum2_nn : 0 ≤ ∑ i ∈ Finset.Ico (lyapStartIndex α) k,
      gradCoeff s β α i * ∫ ω, ‖gradf (y i ω)‖ ^ 2 ∂μ := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (eps_max_pos h i).le zero_le_two)
      (h.step_nonneg i)) (sq_nonneg _)) (integral_nonneg fun ω ↦ sq_nonneg ‖gradf (y i ω)‖)
  have hVk_ge : s k * timeScale α k ^ 2 * (∫ ω, (f (x k ω) - f xStar) ∂μ) ≤
      ∫ ω, stochLyapV f gradf x s β α (f xStar) k ω ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono ((integrable_obj_sub hprob h hxStar k).const_mul _)
      (h.integrable_stochLyapV hprob (f xStar) k) fun ω ↦ by
        rw [stochLyapV_apply]
        have hdist : 0 ≤ (1 / 2 : ℝ) *
            Metric.infDist (stochZ gradf x s β α k ω) (argminSet f) ^ 2 := by positivity
        linarith
  have hmul := mul_le_mul_of_nonneg_left (show s k * timeScale α k ^ 2 *
      (∫ ω, (f (x k ω) - f xStar) ∂μ) ≤
      (∫ ω, stochLyapV f gradf x s β α (f xStar) (lyapStartIndex α) ω ∂μ) +
        ∑ i ∈ Finset.Ico (lyapStartIndex α) k, timeScale α (i + 1) ^ 2 *
          ∫ ω, errCoeffStd ℱ μ Mx MxPrev My s β i ω ∂μ by linarith) (sq_nonneg (α - 1))
  rw [timeScale_of_pos α (by omega), div_pow, mul_add, Finset.mul_sum] at hmul
  have hlhs_eq : (α - 1) ^ 2 * (s k * (((k : ℝ) - 1) ^ 2 / (α - 1) ^ 2) *
      (∫ ω, (f (x k ω) - f xStar) ∂μ)) =
      (∫ ω, (f (x k ω) - f xStar) ∂μ) * (s k * ((k : ℝ) - 1) ^ 2) := by field_simp [hd.ne']
  have hsum_eq : ∑ i ∈ Finset.Ico (lyapStartIndex α) k, (α - 1) ^ 2 * (timeScale α (i + 1) ^ 2 *
        ∫ ω, errCoeffStd ℱ μ Mx MxPrev My s β i ω ∂μ) =
      ∑ i ∈ Finset.Ico (lyapStartIndex α) k, (i : ℝ) ^ 2 *
        ∫ ω, errCoeffStd ℱ μ Mx MxPrev My s β i ω ∂μ :=
    Finset.sum_congr rfl fun i _ ↦ by rw [timeScale_succ, div_pow]; field_simp [hd.ne']
  rw [hlhs_eq, hsum_eq] at hmul
  exact (le_div_iff₀ (mul_pos (h.step_pos k) (sq_pos_of_pos hk_sub_pos))).2 hmul

private lemma summable_div_step_of_bddBelow {a : ℕ → ℝ} {sMin : ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsMin : 0 < sMin) (hs_low : ∀ k, sMin ≤ s k) (hsum : Summable (fun k ↦ s k * a k)) :
    Summable a := by
  refine Summable.of_nonneg_of_le ha (fun k ↦ ?_) (hsum.mul_left (1 / sMin))
  have h1 : (1 : ℝ) ≤ (1 / sMin) * s k := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hsMin]; linarith [hs_low k]
  linarith [mul_le_mul_of_nonneg_right h1 (ha k),
    show (1 / sMin) * s k * a k = (1 / sMin) * (s k * a k) by ring]

/-- Almost-sure summability of `s_k² k² E[‖∇f(y_k)‖² | ℱ_k]` under `StochVarSummable` (without
requiring a uniform lower damping ratio `c √s_k ≤ β_k`). -/
theorem stoch_condGrad_ae_summable [IsFiniteMeasure μ] (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hvar : StochVarSummable ℱ μ Mx MxPrev My s) :
    ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 *
      condSqNorm (ℱ k) μ (fun ω' ↦ gradf (y k ω')) ω) := by
  obtain ⟨xStar, hxStar⟩ := hprob.nonempty_argminSet
  have hd : α - 1 ≠ 0 := (sub_pos.2 h.alpha_gt_one).ne'
  filter_upwards [stochGradLyapV_ae_summable hprob h hvar hxStar] with ω hω
  rw [← summable_nat_add_iff (lyapStartIndex α)]
  refine (hω.mul_left (32 * (α - 1) ^ 2)).congr fun n ↦ ?_
  rw [timeScale_succ]; field_simp [hd]

/-- Almost-sure summability of `s_k k² E[‖∇f(y_k)‖² | ℱ_k]` under `StochVarSummable` and a
uniform positive lower bound `sMin ≤ s_k` (no lower damping ratio `c √s_k ≤ β_k` required). -/
theorem stoch_condGrad_ae_summable_of_step_bddBelow [IsFiniteMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hvar : StochVarSummable ℱ μ Mx MxPrev My s) {sMin : ℝ} (hsMin : 0 < sMin)
    (hs_low : ∀ k, sMin ≤ s k) :
    ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 *
      condSqNorm (ℱ k) μ (fun ω' ↦ gradf (y k ω')) ω) := by
  filter_upwards [stoch_condGrad_ae_summable hprob h hvar] with ω hω
  refine summable_div_step_of_bddBelow (fun k ↦ mul_nonneg (mul_nonneg (h.step_nonneg k)
    (sq_nonneg _)) (condSqNorm_nonneg _ _ _ _)) hsMin hs_low ?_
  simpa only [sq, mul_assoc] using hω

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma ae_tendsto_zero_of_weighted_grad_summable
    {z : ℕ → Ω → H} {w : ℕ → ℝ} (hw0 : w 0 = 0) (hw : ∀ k, 0 ≤ w k)
    (hint : ∀ k ≥ 1, Integrable (fun ω ↦ ‖gradf (z k ω)‖ ^ 2) μ)
    (hsum : Summable (fun k : ℕ ↦ w k * ∫ ω, ‖gradf (z k ω)‖ ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ w k * ‖gradf (z k ω)‖ ^ 2) atTop (𝓝 0) := by
  refine ae_tendsto_zero_of_summable_integral_abs (fun k ↦ ?_) ?_
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hw0]
    · exact (hint k hk).const_mul (w k)
  · have heq : (fun k : ℕ ↦ ∫ ω, |w k * ‖gradf (z k ω)‖ ^ 2| ∂μ) =
        fun k : ℕ ↦ w k * ∫ ω, ‖gradf (z k ω)‖ ^ 2 ∂μ := by
      ext k; simp_rw [abs_of_nonneg (mul_nonneg (hw k) (sq_nonneg _))]
      exact integral_const_mul _ _
    rwa [heq]

/-- Expectation weighted gradient-norm square summability and almost-sure decay at the
unconditional `s_k² k²` scaling under `StochL2VarSummable` (without requiring a lower damping
ratio `c √s_k ≤ β_k` or step-size lower bound `sMin ≤ s_k`). -/
theorem stoch_grad_exp_summable_and_ae_o [IsFiniteMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hL2 : StochL2VarSummable μ Mx MxPrev My s) :
    Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ∫ ω, ‖gradf (y k ω)‖ ^ 2 ∂μ) ∧
      Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂μ) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)
        atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (x k ω)‖ ^ 2)
        atTop (𝓝 0)) := by
  obtain ⟨xStar, hxStar⟩ := hprob.nonempty_argminSet
  let k₀ := lyapStartIndex α
  have hd : α - 1 ≠ 0 := (sub_pos.2 h.alpha_gt_one).ne'
  have hgy_sum : Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ∫ ω, ‖gradf (y k ω)‖ ^ 2 ∂μ) := by
    rw [← summable_nat_add_iff k₀]
    refine ((summable_exp_grad_sq_uncond hprob h hL2 hxStar).mul_left
      (32 * (α - 1) ^ 2)).congr fun n ↦ ?_
    dsimp only [k₀]; rw [timeScale_succ]; field_simp [hd]
  have hgx_sum : Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂μ) := by
    rw [← summable_nat_add_iff 2]
    have hMy_sum := (summable_nat_add_iff 1).2 (stochL2VarSummable_iff.1 hL2).2.2
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (integral_nonneg fun ω ↦ sq_nonneg ‖gradf (x (j + 2) ω)‖)) (fun j ↦ ?_)
      ((((summable_nat_add_iff 1).2 hgy_sum).mul_left 32).add (hMy_sum.mul_left 8))
    have hk1 : 1 ≤ j + 1 := Nat.succ_pos j
    have hint_le : ∫ ω, ‖gradf (x (j + 2) ω)‖ ^ 2 ∂μ ≤
        8 * (∫ ω, ‖gradf (y (j + 1) ω)‖ ^ 2 ∂μ) + 2 * (∫ ω, ‖My (j + 1) ω‖ ^ 2 ∂μ) := by
      have hg_x := (memLp_gradf_comp hprob.hasLipschitzGrad
        (h.memLp_x hprob.hasLipschitzGrad (j + 2))).integrable_norm_pow two_ne_zero
      have hg_y := (memLp_gradf_comp hprob.hasLipschitzGrad
        (h.memLp_y hprob.hasLipschitzGrad hk1)).integrable_norm_pow two_ne_zero
      have hMy := (h.memLp_my (j + 1)).integrable_norm_pow two_ne_zero
      have hsum_int : Integrable (fun ω ↦ 8 * ‖gradf (y (j + 1) ω)‖ ^ 2 +
          2 * ‖My (j + 1) ω‖ ^ 2) μ := (hg_y.const_mul 8).add (hMy.const_mul 2)
      have hmono := integral_mono hg_x hsum_int (norm_gradf_x_succ_sq_le hprob h hk1)
      rwa [integral_add (hg_y.const_mul 8) (hMy.const_mul 2), integral_const_mul,
        integral_const_mul] at hmono
    have hs_sq := pow_le_pow_left₀ (h.step_nonneg (j + 2)) (h.step_succ_le (j + 1)) 2
    have hk_sq : ((j + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * ((j + 1 : ℕ) : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast (by omega : j + 2 ≤ 2 * (j + 1)) :
          ((j + 2 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ)) 2
      linarith [show (2 * ((j + 1 : ℕ) : ℝ)) ^ 2 = 4 * ((j + 1 : ℕ) : ℝ) ^ 2 by ring]
    have hcoeff : s (j + 2) ^ 2 * ((j + 2 : ℕ) : ℝ) ^ 2 ≤
        4 * (s (j + 1) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2) := by
      linarith [mul_le_mul hs_sq hk_sq (sq_nonneg _) (sq_nonneg _)]
    have hprod := mul_le_mul hcoeff hint_le
      (integral_nonneg fun ω ↦ sq_nonneg ‖gradf (x (j + 2) ω)‖) (by positivity)
    linarith [show 4 * (s (j + 1) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2) *
        (8 * (∫ ω, ‖gradf (y (j + 1) ω)‖ ^ 2 ∂μ) + 2 * (∫ ω, ‖My (j + 1) ω‖ ^ 2 ∂μ)) =
      32 * (s (j + 1) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 * ∫ ω, ‖gradf (y (j + 1) ω)‖ ^ 2 ∂μ) +
        8 * ((s (j + 1) * ((j + 1 : ℕ) : ℝ)) ^ 2 * ∫ ω, ‖My (j + 1) ω‖ ^ 2 ∂μ) by ring]
  exact ⟨hgy_sum, hgx_sum,
    ae_tendsto_zero_of_weighted_grad_summable (by simp) (fun _ ↦ by positivity)
      (fun k hk ↦ (memLp_gradf_comp hprob.hasLipschitzGrad
        (h.memLp_y hprob.hasLipschitzGrad hk)).integrable_norm_pow two_ne_zero) hgy_sum,
    ae_tendsto_zero_of_weighted_grad_summable (by simp) (fun _ ↦ by positivity)
      (fun k _ ↦ (memLp_gradf_comp hprob.hasLipschitzGrad
        (h.memLp_x hprob.hasLipschitzGrad k)).integrable_norm_pow two_ne_zero) hgx_sum⟩

private lemma isLittleO_inv_of_tendsto_mul_zero {a w : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hw_pos : ∀ k ≥ 1, 0 < w k) (hlim : Tendsto (fun k : ℕ ↦ w k * a k) atTop (𝓝 0)) :
    a =o[atTop] (fun k : ℕ ↦ 1 / w k) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [eventually_atTop.2 (Metric.tendsto_atTop.1 hlim c hc), eventually_ge_atTop 1]
    with k hk_lt hk1
  have hwk := hw_pos k hk1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hwk.le (ha k))] at hk_lt
  rw [Real.norm_of_nonneg (ha k), Real.norm_of_nonneg (by positivity), mul_one_div,
    le_div_iff₀ hwk, mul_comm]
  exact hk_lt.le

/-- Expectation gradient-norm summability and almost-sure `o(1 / (s_k k²))` decay under
`StochL2VarSummable` and a uniform positive step-size lower bound (no lower damping ratio
`c √s_k ≤ β_k` required). -/
theorem stoch_grad_exp_summable_and_ae_o_of_step_bddBelow [IsFiniteMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hL2 : StochL2VarSummable μ Mx MxPrev My s) {sMin : ℝ} (hsMin : 0 < sMin)
    (hs_low : ∀ k, sMin ≤ s k) :
    Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ∫ ω, ‖gradf (y k ω)‖ ^ 2 ∂μ) ∧
      Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂μ) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂μ) ∧
      (∀ᵐ ω ∂μ, (fun k : ℕ ↦ ‖gradf (y k ω)‖ ^ 2) =o[atTop]
        (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
      (∀ᵐ ω ∂μ, (fun k : ℕ ↦ ‖gradf (x k ω)‖ ^ 2) =o[atTop]
        (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))) := by
  obtain ⟨hgy_sq, hgx_sq, _, _⟩ := stoch_grad_exp_summable_and_ae_o hprob h hL2
  have hgy1 : Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ∫ ω, ‖gradf (y k ω)‖ ^ 2 ∂μ) :=
    summable_div_step_of_bddBelow (fun k ↦ mul_nonneg (mul_nonneg (h.step_nonneg k) (sq_nonneg _))
      (integral_nonneg fun ω ↦ sq_nonneg ‖gradf (y k ω)‖)) hsMin hs_low
      (by simpa only [sq, mul_assoc] using hgy_sq)
  have hgx1 : Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂μ) :=
    summable_div_step_of_bddBelow (fun k ↦ mul_nonneg (mul_nonneg (h.step_nonneg k) (sq_nonneg _))
      (integral_nonneg fun ω ↦ sq_nonneg ‖gradf (x k ω)‖)) hsMin hs_low
      (by simpa only [sq, mul_assoc] using hgx_sq)
  have hgx0 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂μ) :=
    summable_div_step_of_bddBelow (fun k ↦ mul_nonneg (sq_nonneg _)
      (integral_nonneg fun ω ↦ sq_nonneg ‖gradf (x k ω)‖)) hsMin hs_low
      (by simpa only [mul_assoc] using hgx1)
  have hgy_ae := ae_tendsto_zero_of_weighted_grad_summable (by simp)
    (fun k ↦ mul_nonneg (h.step_nonneg k) (sq_nonneg _))
    (fun k hk ↦ (memLp_gradf_comp hprob.hasLipschitzGrad
      (h.memLp_y hprob.hasLipschitzGrad hk)).integrable_norm_pow two_ne_zero) hgy1
  have hgx_ae := ae_tendsto_zero_of_weighted_grad_summable (by simp)
    (fun k ↦ mul_nonneg (h.step_nonneg k) (sq_nonneg _))
    (fun k _ ↦ (memLp_gradf_comp hprob.hasLipschitzGrad
      (h.memLp_x hprob.hasLipschitzGrad k)).integrable_norm_pow two_ne_zero) hgx1
  have hw_pos : ∀ k ≥ 1, 0 < s k * (k : ℝ) ^ 2 := fun k hk ↦
    mul_pos (h.step_pos k) (sq_pos_of_pos (Nat.cast_pos.2 hk))
  refine ⟨hgy1, hgx1, hgx0, ?_, ?_⟩
  · filter_upwards [hgy_ae] with ω hω
    exact isLittleO_inv_of_tendsto_mul_zero (fun _ ↦ sq_nonneg _) hw_pos hω
  · filter_upwards [hgx_ae] with ω hω
    exact isLittleO_inv_of_tendsto_mul_zero (fun _ ↦ sq_nonneg _) hw_pos hω

private lemma summable_linear_of_objCoeff {a : ℕ → ℝ} (hα : 3 < α) (hs : ∀ k, 0 ≤ s k)
    (ha : ∀ k, 0 ≤ a k) (hsum : Summable (fun n ↦ objCoeff s α (n + lyapStartIndex α) *
      a (n + lyapStartIndex α))) :
    Summable (fun k : ℕ ↦ s k * (k : ℝ) * a k) := by
  have hα3 : 0 < α - 3 := sub_pos.2 hα; have hα1 : 0 < α - 1 := by linarith
  rw [← summable_nat_add_iff (lyapStartIndex α)]
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (mul_nonneg (hs _) (Nat.cast_nonneg _)) (ha _))
    (fun n ↦ ?_) (hsum.mul_left (((α - 1) ^ 2) / (α - 3)))
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (timeScale_sq_sub_ge_linear hα ((one_le_lyapStartIndex α).trans (Nat.le_add_left _ n)))
      (hs (n + lyapStartIndex α))) (ha (n + lyapStartIndex α))
  exact le_trans (le_of_eq (by field_simp [hα3.ne', hα1.ne']))
    (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (α - 1) ^ 2 / (α - 3)))

/-- Almost-sure summability of weighted objective suboptimality `s_k k (f(x_k) - f(x*))` in the
supercritical regime `3 < α` under `StochVarSummable`. -/
theorem stoch_obj_ae_summable [IsFiniteMeasure μ] (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hvar : StochVarSummable ℱ μ Mx MxPrev My s) (hα : 3 < α)
    {xStar : H} (hxStar : xStar ∈ argminSet f) :
    ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k ω) - f xStar)) := by
  filter_upwards [(stochLyapV_ae_summable_and_tendsto hprob h hvar hxStar).1] with ω hω
  exact summable_linear_of_objCoeff hα h.step_nonneg
    (fun k ↦ sub_nonneg_of_mem_argminSet hxStar (x k ω)) hω

/-- Expectation summability of weighted objective suboptimality `s_k k E[f(x_k) - f(x*)]` in the
supercritical regime `3 < α` under `StochL2VarSummable`. -/
theorem stoch_obj_exp_summable [IsFiniteMeasure μ] (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hL2 : StochL2VarSummable μ Mx MxPrev My s) (hα : 3 < α)
    {xStar : H} (hxStar : xStar ∈ argminSet f) :
    Summable (fun k : ℕ ↦ s k * (k : ℝ) * ∫ ω, (f (x k ω) - f xStar) ∂μ) :=
  summable_linear_of_objCoeff hα h.step_nonneg
    (fun k ↦ integral_nonneg fun ω ↦ sub_nonneg_of_mem_argminSet hxStar (x k ω))
    (summable_exp_dissip hprob h hL2 hxStar).1

end StochasticRates

end Papers.arxiv_2509_19561

end
