module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bondesan, Marco Menale, Giuseppe
   Toscani, Mattia Zanella, "Lotka–Volterra-type kinetic equations for interacting species",
   arXiv:2502.04160 (v2), https://arxiv.org/abs/2502.04160v2, DOI:
   https://doi.org/10.1088/1361-6544/addfa1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LotkaVolterra.Classical
public import PaperLib.Analysis.ODE.LotkaVolterra.Logistic
public import Papers.arxiv_2502_04160.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Boltzmann-Type Kinetic Equations and Observable Evolution for Interacting Species

Weak Boltzmann kinetic operators, moment evaluations, variance rates, and Lotka–Volterra closures
for `arXiv:2502.04160v2`, verified under standard Lean axioms.

## Main declarations

- `weakRedistOp`, `weakPreyCollOp`, `weakPredatorCollOp`, `weakIntraPreyCollOp`,
  `IsZeroMeanNoise`, `IsHollingNoise`, `boltzmann_prey_variance_rate_p_one`,
  `boltzmann_predator_variance_rate_p_one`, `boltzmann_prey_variance_rate_p_half`,
  `boltzmann_predator_variance_rate_p_half`, `dirac_env_moments_and_quadratic_collapse`.
- `IsBoltzmannMomentClosure`, `IsWeakBoltzmannSol`, `IsWeakLogisticBoltzmannSol`,
  `mass_const_of_isWeakBoltzmannSol`, `isLotkaVolterraSol_of_isWeakBoltzmannSol`,
  `hasDerivAt_variance_p_one_of_isWeakBoltzmannSol`,
  `hasDerivAt_variance_p_half_of_isWeakBoltzmannSol`, `mass_const_of_isWeakLogisticBoltzmannSol`,
  `isLogisticLotkaVolterraSol_of_isWeakLogisticBoltzmannSol`,
  `boltzmann_p_one_predator_variance_discrepancy`, `boltzmann_p_half_cutoff_discrepancy`.

## Formalization Notes

`arXiv:2502.04160v2`, Sections 2.2, 2.3, and 4.1 (`Kinetic-Lotka-Volterra.tex`): (1) line 353
writes `-2 \nu^2 (\theta + 1) m_2^2` instead of `-2 \nu^2 \theta (\theta + 1) m_2^2` (off by 8
under Table 1 at `m_2 = 2`, `boltzmann_p_one_predator_variance_discrepancy`); (2) lines 361 and
365 write `+ \int_0^{s_0/2} x f_1 dx` and `+ \int_0^{s_0/2} y f_2 dy` instead of
`- \sigma_1 m_2 \int_0^{s_0/2} x f_1 dx` and `- \sigma_2 m_1 \int_0^{s_0/2} y f_2 dy`
(`boltzmann_p_half_cutoff_discrepancy`).
-/

public section
namespace Papers.arxiv_2502_04160
open MeasureTheory

/-! ### Weak redistribution, binary collision operators, and noise kernels -/
/-- Weak environmental redistribution integral operator acting on `φ`, `f`, and `env`. -/
noncomputable def weakRedistOp (rate coeff : ℝ) (φ : ℝ → ℝ) (f env : Measure ℝ) : ℝ :=
  ∫ x, ∫ z, (φ (redistributionUpdate rate coeff x z) - φ x) ∂env ∂f
theorem weakRedistOp_def : weakRedistOp = fun rate coeff φ f env ↦
    ∫ x, ∫ z, (φ (redistributionUpdate rate coeff x z) - φ x) ∂env ∂f := by rfl
@[simp, grind =] theorem weakRedistOp_apply (rate coeff : ℝ) (φ : ℝ → ℝ) (f env : Measure ℝ) :
    weakRedistOp rate coeff φ f env =
      ∫ x, ∫ z, (φ (redistributionUpdate rate coeff x z) - φ x) ∂env ∂f := by rfl
/-- Weak interspecific prey binary collision operator (`xBar = 1`) with noise kernel `ν₁`. -/
noncomputable def weakPreyCollOp (p s₀ β : ℝ) (ν₁ : ℝ → Measure ℝ) (φ : ℝ → ℝ)
    (f₁ f₂ : Measure ℝ) : ℝ :=
  ∫ x, ∫ y, interactionFreq y * (∫ η, (φ (microPreyUpdate p s₀ 1 β x y η) - φ x) ∂(ν₁ y)) ∂f₂ ∂f₁
theorem weakPreyCollOp_def : weakPreyCollOp = fun p s₀ β ν φ f₁ f₂ ↦ ∫ x, ∫ y, interactionFreq y *
    (∫ η, (φ (microPreyUpdate p s₀ 1 β x y η) - φ x) ∂(ν y)) ∂f₂ ∂f₁ := by rfl
@[simp, grind =] theorem weakPreyCollOp_apply (p s₀ β : ℝ) (ν₁ : ℝ → Measure ℝ) (φ : ℝ → ℝ)
    (f₁ f₂ : Measure ℝ) : weakPreyCollOp p s₀ β ν₁ φ f₁ f₂ = ∫ x, ∫ y, interactionFreq y *
      (∫ η, (φ (microPreyUpdate p s₀ 1 β x y η) - φ x) ∂(ν₁ y)) ∂f₂ ∂f₁ := by rfl
/-- Weak interspecific predator binary collision operator (`yBar = 1`) with noise kernel `ν₂`. -/
noncomputable def weakPredatorCollOp (p s₀ γ μ : ℝ) (ν₂ : ℝ → Measure ℝ) (ψ : ℝ → ℝ)
    (f₁ f₂ : Measure ℝ) : ℝ := ∫ x, ∫ y, interactionFreq x *
  (∫ η, (ψ (microPredatorUpdate p s₀ 1 γ μ x y η) - ψ y) ∂(ν₂ x)) ∂f₂ ∂f₁
theorem weakPredatorCollOp_def : weakPredatorCollOp = fun p s₀ γ μ ν₂ ψ f₁ f₂ ↦ ∫ x, ∫ y,
    interactionFreq x * (∫ η, (ψ (microPredatorUpdate p s₀ 1 γ μ x y η) - ψ y) ∂(ν₂ x))
      ∂f₂ ∂f₁ := by rfl
@[simp, grind =] theorem weakPredatorCollOp_apply (p s₀ γ μ : ℝ) (ν₂ : ℝ → Measure ℝ)
    (ψ : ℝ → ℝ) (f₁ f₂ : Measure ℝ) : weakPredatorCollOp p s₀ γ μ ν₂ ψ f₁ f₂ = ∫ x, ∫ y,
      interactionFreq x * (∫ η, (ψ (microPredatorUpdate p s₀ 1 γ μ x y η) - ψ y) ∂(ν₂ x))
        ∂f₂ ∂f₁ := by rfl
/-- Weak intraspecific logistic prey collision operator (`p = 1 / 2`, `xBar = 1`). -/
noncomputable def weakIntraPreyCollOp (s₀ α K : ℝ) (ν₁ : ℝ → Measure ℝ) (φ : ℝ → ℝ)
    (f₁ : Measure ℝ) : ℝ := ∫ x, ∫ u, interactionFreq u *
  (∫ η, (φ (microLogisticPreyUpdate s₀ α K x u η) - φ x) ∂(ν₁ u)) ∂f₁ ∂f₁
theorem weakIntraPreyCollOp_def : weakIntraPreyCollOp = fun s₀ α K ν₁ φ f₁ ↦ ∫ x, ∫ u,
    interactionFreq u * (∫ η, (φ (microLogisticPreyUpdate s₀ α K x u η) - φ x) ∂(ν₁ u))
      ∂f₁ ∂f₁ := by rfl
@[simp, grind =] theorem weakIntraPreyCollOp_apply (s₀ α K : ℝ) (ν₁ : ℝ → Measure ℝ) (φ : ℝ → ℝ)
    (f₁ : Measure ℝ) : weakIntraPreyCollOp s₀ α K ν₁ φ f₁ = ∫ x, ∫ u, interactionFreq u *
      (∫ η, (φ (microLogisticPreyUpdate s₀ α K x u η) - φ x) ∂(ν₁ u)) ∂f₁ ∂f₁ := by rfl
/-- Reduction of `weakIntraPreyCollOp` to `weakPreyCollOp (1 / 2)` with rate `α / K`. -/
theorem weakIntraPreyCollOp_eq_weakPreyCollOp (s₀ α K : ℝ) (ν₁ : ℝ → Measure ℝ) (φ : ℝ → ℝ)
    (f₁ : Measure ℝ) : weakIntraPreyCollOp s₀ α K ν₁ φ f₁ =
      weakPreyCollOp (1 / 2) s₀ (α / K) ν₁ φ f₁ f₁ := by
  simp_rw [weakIntraPreyCollOp_apply, weakPreyCollOp_apply, microLogisticPreyUpdate_apply,
    microPreyUpdate_apply, hollingPreyResponse_apply, hollingIntraspecificResponse_apply,
    show (1 - (1 / 2 : ℝ)) * s₀ = s₀ / 2 by ring, div_one, Real.sqrt_eq_rpow]
/-- State-dependent probability noise family on `[0, ∞)` with integrable zero mean. -/
def IsZeroMeanNoise (ν : ℝ → Measure ℝ) : Prop :=
  ∀ u ≥ 0, IsProbabilityMeasure (ν u) ∧ Integrable id (ν u) ∧ ∫ η, η ∂(ν u) = 0
@[simp, grind =] theorem isZeroMeanNoise_iff {ν : ℝ → Measure ℝ} : IsZeroMeanNoise ν ↔
    ∀ u ≥ 0, IsProbabilityMeasure (ν u) ∧ Integrable id (ν u) ∧ ∫ η, η ∂(ν u) = 0 := by rfl
/-- State-dependent zero-mean probability noise family on `[0, ∞)` with Holling-II variance. -/
def IsHollingNoise (σ : ℝ) (ν : ℝ → Measure ℝ) : Prop :=
  ∀ u ≥ 0, IsProbabilityMeasure (ν u) ∧ Integrable (· ^ 2) (ν u) ∧
    (∫ η, η ∂(ν u) = 0) ∧ ∫ η, η ^ 2 ∂(ν u) = σ * (u / (1 + u))
@[simp, grind =] theorem isHollingNoise_iff {σ : ℝ} {ν : ℝ → Measure ℝ} : IsHollingNoise σ ν ↔
    ∀ u ≥ 0, IsProbabilityMeasure (ν u) ∧ Integrable (· ^ 2) (ν u) ∧
      (∫ η, η ∂(ν u) = 0) ∧ ∫ η, η ^ 2 ∂(ν u) = σ * (u / (1 + u)) := by rfl
/-- `hollingNoiseMeasure σ` satisfies `IsZeroMeanNoise` for every `σ : ℝ`. -/
theorem isZeroMeanNoise_hollingNoiseMeasure (σ : ℝ) : IsZeroMeanNoise (hollingNoiseMeasure σ) :=
  fun u _ ↦ ⟨inferInstance, integrable_hollingNoiseMeasure σ u id,
    integral_id_hollingNoiseMeasure σ u⟩
/-- `hollingNoiseMeasure σ` satisfies `IsHollingNoise σ` whenever `0 ≤ σ`. -/
theorem isHollingNoise_hollingNoiseMeasure {σ : ℝ} (hσ : 0 ≤ σ) :
    IsHollingNoise σ (hollingNoiseMeasure σ) := fun u hu ↦
  ⟨inferInstance, integrable_hollingNoiseMeasure σ u _, integral_id_hollingNoiseMeasure σ u,
    integral_sq_hollingNoiseMeasure hσ hu⟩
/-! ### Bochner linearity helpers and zeroth- / first-moment evaluations -/
private lemma integrable_id_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsq : Integrable (· ^ 2) μ) : Integrable (fun x : ℝ ↦ x) μ :=
  ((integrable_const (1 : ℝ)).add hsq).mono' measurable_id.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_nonneg (|x| - 1), sq_abs x])
/-- Every `IsHollingNoise` family is in particular `IsZeroMeanNoise`. -/
theorem IsHollingNoise.isZeroMeanNoise {σ : ℝ} {ν : ℝ → Measure ℝ} (h : IsHollingNoise σ ν) :
    IsZeroMeanNoise ν := fun u hu ↦
  have hp := (h u hu).1; ⟨hp, integrable_id_of_integrable_sq (h u hu).2.1, (h u hu).2.2.1⟩
private lemma integral_linComb₂ {μ : Measure ℝ} {g₁ g₂ : ℝ → ℝ} (hg₁ : Integrable g₁ μ)
    (hg₂ : Integrable g₂ μ) (a b : ℝ) :
    ∫ x, (a * g₁ x + b * g₂ x) ∂μ = a * (∫ x, g₁ x ∂μ) + b * (∫ x, g₂ x ∂μ) := by
  rw [integral_add (hg₁.const_mul a) (hg₂.const_mul b), integral_const_mul, integral_const_mul]
private lemma integral_linComb₃ {μ : Measure ℝ} {g₁ g₂ g₃ : ℝ → ℝ} (hg₁ : Integrable g₁ μ)
    (hg₂ : Integrable g₂ μ) (hg₃ : Integrable g₃ μ) (a b c : ℝ) :
    ∫ x, (a * g₁ x + b * g₂ x + c * g₃ x) ∂μ =
      a * (∫ x, g₁ x ∂μ) + b * (∫ x, g₂ x ∂μ) + c * (∫ x, g₃ x ∂μ) := by
  have h12 : Integrable (fun x ↦ a * g₁ x + b * g₂ x) μ := (hg₁.const_mul a).add (hg₂.const_mul b)
  rw [integral_add h12 (hg₃.const_mul c), integral_linComb₂ hg₁ hg₂ a b, integral_const_mul]
private lemma integral_affine {μ : Measure ℝ} [IsProbabilityMeasure μ] (h1 : Integrable id μ)
    (a b : ℝ) : ∫ x, (a * x + b) ∂μ = a * (∫ x, x ∂μ) + b := by
  simpa [integral_const, probReal_univ] using
    integral_linComb₂ (show Integrable (fun x : ℝ ↦ x) μ from h1) (integrable_const (1 : ℝ)) a b
private lemma integral_quad {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsq : Integrable (· ^ 2) μ)
    (a b c : ℝ) :
    ∫ x, (a * x ^ 2 + b * x + c) ∂μ = a * (∫ x, x ^ 2 ∂μ) + b * (∫ x, x ∂μ) + c := by
  simpa [integral_const, probReal_univ] using
    integral_linComb₃ hsq (integrable_id_of_integrable_sq hsq) (integrable_const (1 : ℝ)) a b c
/-- Vanishing of `weakRedistOp` on the unit constant test function. -/
theorem weakRedistOp_const_one (rate coeff : ℝ) (f env : Measure ℝ) :
    weakRedistOp rate coeff (fun _ ↦ (1 : ℝ)) f env = 0 := by simp [weakRedistOp_apply]
/-- Vanishing of `weakPreyCollOp` on the unit constant test function. -/
theorem weakPreyCollOp_const_one (p s₀ β : ℝ) (ν₁ : ℝ → Measure ℝ) (f₁ f₂ : Measure ℝ) :
    weakPreyCollOp p s₀ β ν₁ (fun _ ↦ (1 : ℝ)) f₁ f₂ = 0 := by simp [weakPreyCollOp_apply]
/-- Vanishing of `weakPredatorCollOp` on the unit constant test function. -/
theorem weakPredatorCollOp_const_one (p s₀ γ μ : ℝ) (ν₂ : ℝ → Measure ℝ) (f₁ f₂ : Measure ℝ) :
    weakPredatorCollOp p s₀ γ μ ν₂ (fun _ ↦ 1) f₁ f₂ = 0 := by simp [weakPredatorCollOp_apply]
/-- Vanishing of `weakIntraPreyCollOp` on the unit constant test function. -/
theorem weakIntraPreyCollOp_const_one (s₀ α K : ℝ) (ν₁ : ℝ → Measure ℝ) (f₁ : Measure ℝ) :
    weakIntraPreyCollOp s₀ α K ν₁ (fun _ ↦ (1 : ℝ)) f₁ = 0 := by simp [weakIntraPreyCollOp_apply]
/-- First-moment action of `weakRedistOp` when `e₁` has mean `(χ + 1) * ∫ x, x ∂f₁`. -/
theorem weakRedistOp_id {α χ : ℝ} {f₁ e₁ : Measure ℝ} [IsProbabilityMeasure f₁]
    [IsProbabilityMeasure e₁] (hf₁ : Integrable id f₁) (he₁ : Integrable id e₁)
    (hmean : ∫ z, z ∂e₁ = (χ + 1) * ∫ x, x ∂f₁) : weakRedistOp α χ id f₁ e₁ = α * ∫ x, x ∂f₁ := by
  rw [weakRedistOp_apply]; simp_rw [id_eq]
  trans ∫ x, ((-α * χ) * x + α * (χ + 1) * ∫ u, u ∂f₁) ∂f₁
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [show (fun z ↦ redistributionUpdate α χ x z - x) = fun z ↦ α * z + (-α * χ * x) by
      ext z; rw [redistributionUpdate_apply]; ring, integral_affine he₁, hmean]; ring
  · rw [integral_affine hf₁]; ring
/-- First-moment action of `weakPreyCollOp` under zero-mean noise on `[0, ∞)`. -/
theorem weakPreyCollOp_id {p s₀ β : ℝ} {ν₁ : ℝ → Measure ℝ} {f₁ f₂ : Measure ℝ}
    (hf₂_nn : ∀ᵐ y ∂f₂, 0 ≤ y) (hν : IsZeroMeanNoise ν₁) :
    weakPreyCollOp p s₀ β ν₁ id f₁ f₂ = -β * (∫ x, x ∂f₁) * (∫ y, y ∂f₂) := by
  rw [weakPreyCollOp_apply]; simp_rw [id_eq]; trans ∫ x, (-β * ∫ y, y ∂f₂) * x ∂f₁
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    trans ∫ y, -(β * x) * y ∂f₂
    · refine integral_congr_ae (hf₂_nn.mono fun y hy ↦ ?_); dsimp only
      obtain ⟨_, hν_int, hν_zero⟩ := hν y hy
      rw [show (fun η ↦ microPreyUpdate p s₀ 1 β x y η - x) = fun η ↦
          ((x / 1) ^ p * (Set.Ici ((1 - p) * s₀)).indicator (fun _ ↦ (1 : ℝ)) x) * η +
            (-hollingPreyResponse β y * x) by ext η; rw [microPreyUpdate_apply]; ring,
        integral_affine hν_int, hν_zero, interactionFreq_apply]
      linarith [congrArg (· * x) (interactionFreq_mul_hollingPreyResponse (β := β) hy)]
    · rw [integral_const_mul]; ring
  · rw [integral_const_mul]; ring
/-- First-moment action of `weakPredatorCollOp` under zero-mean noise on `[0, ∞)`. -/
theorem weakPredatorCollOp_id {p s₀ γ μ : ℝ} {ν₂ : ℝ → Measure ℝ} {f₁ f₂ : Measure ℝ}
    [IsProbabilityMeasure f₁] (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x) (hf₁ : Integrable id f₁)
    (hν : IsZeroMeanNoise ν₂) : weakPredatorCollOp p s₀ γ μ ν₂ id f₁ f₂ =
      -(γ * μ) * (∫ y, y ∂f₂) + γ * (∫ x, x ∂f₁) * (∫ y, y ∂f₂) := by
  rw [weakPredatorCollOp_apply]; simp_rw [id_eq]
  trans ∫ x, ((γ * ∫ y, y ∂f₂) * x + (-γ * μ * ∫ y, y ∂f₂)) ∂f₁
  · refine integral_congr_ae (hf₁_nn.mono fun x hx ↦ ?_); dsimp only
    obtain ⟨_, hν_int, hν_zero⟩ := hν x hx; trans ∫ y, γ * (x - μ) * y ∂f₂
    · refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
      rw [show (fun η ↦ microPredatorUpdate p s₀ 1 γ μ x y η - y) = fun η ↦
          ((y / 1) ^ p * (Set.Ici ((1 - p) * s₀)).indicator (fun _ ↦ (1 : ℝ)) y) * η +
            hollingPredatorResponse γ μ x * y by ext η; rw [microPredatorUpdate_apply]; ring,
        integral_affine hν_int, hν_zero, interactionFreq_apply]
      have hpr := interactionFreq_mul_hollingPredatorResponse (γ := γ) (μ := μ) hx
      linarith [congrArg (· * y) hpr]
    · rw [integral_const_mul]; ring
  · rw [integral_affine hf₁]; ring
/-- First-moment action of `weakIntraPreyCollOp` under zero-mean noise on `[0, ∞)`. -/
theorem weakIntraPreyCollOp_id {s₀ α K : ℝ} {ν₁ : ℝ → Measure ℝ} {f₁ : Measure ℝ}
    (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x) (hν : IsZeroMeanNoise ν₁) :
    weakIntraPreyCollOp s₀ α K ν₁ id f₁ = -(α / K) * (∫ x, x ∂f₁) ^ 2 := by
  rw [weakIntraPreyCollOp_eq_weakPreyCollOp, weakPreyCollOp_id hf₁_nn hν]; ring
/-! ### Second-moment evaluations, Boltzmann variance rates, and Dirac environments -/
private noncomputable abbrev cutInd (p s₀ : ℝ) : ℝ → ℝ :=
  (Set.Ici ((1 - p) * s₀)).indicator fun _ ↦ (1 : ℝ)
private lemma integrable_sq_div_one_add {μ : Measure ℝ} (hnn : ∀ᵐ y ∂μ, 0 ≤ y)
    (hsq : Integrable (· ^ 2) μ) : Integrable (fun y : ℝ ↦ y ^ 2 / (1 + y)) μ :=
  hsq.mono' ((measurable_id.pow_const 2).div
    (measurable_const.add measurable_id)).aestronglyMeasurable (hnn.mono fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg y) (by linarith)),
        div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg y])
private lemma integrable_sub_sq_div_one_add {μ : Measure ℝ} [IsFiniteMeasure μ] (c : ℝ)
    (hnn : ∀ᵐ x ∂μ, 0 ≤ x) (hsq : Integrable (· ^ 2) μ) :
    Integrable (fun x : ℝ ↦ (x - c) ^ 2 / (1 + x)) μ :=
  ((hsq.add (integrable_const (c ^ 2))).const_mul 2).mono'
    (((measurable_id.sub_const c).pow_const 2).div
      (measurable_const.add measurable_id)).aestronglyMeasurable (hnn.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply,
          abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith)), div_le_iff₀ (by linarith)]
        nlinarith [sq_nonneg (x + c), mul_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg c)) hx])
private lemma centered_sq_integral_eq_sub_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsq : Integrable (· ^ 2) μ) :
    ∫ x, (x - ∫ u, u ∂μ) ^ 2 ∂μ = (∫ x, x ^ 2 ∂μ) - (∫ x, x ∂μ) ^ 2 := by
  rw [show (fun x : ℝ ↦ (x - ∫ u, u ∂μ) ^ 2) =
    fun x ↦ 1 * x ^ 2 + (-2 * ∫ u, u ∂μ) * x + (∫ u, u ∂μ) ^ 2 by ext x; ring,
    integral_quad hsq]; ring
private lemma integral_sq_shift_noise {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsq : Integrable (· ^ 2) ν) (hz : ∫ η, η ∂ν = 0) (u a d : ℝ) :
    ∫ η, ((u + a + d * η) ^ 2 - u ^ 2) ∂ν = 2 * u * a + a ^ 2 + d ^ 2 * ∫ η, η ^ 2 ∂ν := by
  rw [show (fun η ↦ (u + a + d * η) ^ 2 - u ^ 2) =
    fun η ↦ d ^ 2 * η ^ 2 + (2 * (u + a) * d) * η + (2 * u * a + a ^ 2) by ext η; ring,
    integral_quad hsq, hz]; ring
private lemma rpow_cutInd_sq {u : ℝ} (hu : 0 ≤ u) (p s₀ : ℝ) :
    ((u / 1) ^ p * cutInd p s₀ u) ^ 2 = u ^ (2 * p) * cutInd p s₀ u := by
  dsimp only [cutInd]; rw [div_one, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hu, mul_comm p]
  by_cases h : u ∈ Set.Ici ((1 - p) * s₀) <;> simp [h]
private lemma cutInd_p_one {μ : Measure ℝ} (hnn : ∀ᵐ u ∂μ, 0 ≤ u) (hsq : Integrable (· ^ 2) μ)
    (s₀ : ℝ) : Integrable (fun u : ℝ ↦ u ^ (2 * (1 : ℝ)) * cutInd 1 s₀ u) μ ∧
      ∫ u, u ^ (2 * (1 : ℝ)) * cutInd 1 s₀ u ∂μ = ∫ u, u ^ 2 ∂μ := by
  have hae : (fun u : ℝ ↦ u ^ (2 * (1 : ℝ)) * cutInd 1 s₀ u) =ᵐ[μ] (· ^ 2) :=
    hnn.mono fun u hu ↦ by dsimp only [cutInd]; rw [sub_self, zero_mul, Set.indicator_of_mem hu,
      mul_one, mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact ⟨hsq.congr hae.symm, integral_congr_ae hae⟩
private lemma cutInd_p_half {μ : Measure ℝ} (hnn : ∀ᵐ u ∂μ, 0 ≤ u) (h1 : Integrable id μ)
    (s₀ : ℝ) : Integrable (fun u : ℝ ↦ u ^ (2 * (1 / 2 : ℝ)) * cutInd (1 / 2) s₀ u) μ ∧
      ∫ u, u ^ (2 * (1 / 2 : ℝ)) * cutInd (1 / 2) s₀ u ∂μ =
        (∫ u, u ∂μ) - ∫ u in Set.Iio (s₀ / 2), u ∂μ := by
  have h1' : Integrable (fun u : ℝ ↦ u) μ := h1
  have hind := h1.indicator (measurableSet_Iio (a := s₀ / 2))
  have hae : (fun u : ℝ ↦ u ^ (2 * (1 / 2 : ℝ)) * cutInd (1 / 2) s₀ u) =ᵐ[μ]
      fun u ↦ 1 * u + (-1) * (Set.Iio (s₀ / 2)).indicator id u := hnn.mono fun u _ ↦ by
    dsimp only [cutInd]; rw [show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one,
      show (1 - (1 / 2 : ℝ)) * s₀ = s₀ / 2 by ring]
    by_cases h : s₀ / 2 ≤ u <;> simp [h, Set.mem_Ici, not_lt.mpr, lt_of_not_ge]
  refine ⟨((h1'.const_mul 1).add (hind.const_mul (-1))).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_linComb₂ h1' hind, integral_indicator measurableSet_Iio]
  simp only [id_eq]; ring
/-- Second-moment action of `weakRedistOp` when `e₁` has mean `(χ + 1) * ∫ x, x ∂f₁`. -/
theorem weakRedistOp_sq {α χ : ℝ} {f₁ e₁ : Measure ℝ} [IsProbabilityMeasure f₁]
    [IsProbabilityMeasure e₁] (hf₁_sq : Integrable (· ^ 2) f₁) (he₁_sq : Integrable (· ^ 2) e₁)
    (hmean : ∫ z, z ∂e₁ = (χ + 1) * ∫ x, x ∂f₁) :
    weakRedistOp α χ (· ^ 2) f₁ e₁ = (-2 * α * χ + α ^ 2 * χ ^ 2) * (∫ x, x ^ 2 ∂f₁) +
      2 * α * (1 - α * χ) * (χ + 1) * (∫ x, x ∂f₁) ^ 2 + α ^ 2 * ∫ z, z ^ 2 ∂e₁ := by
  rw [weakRedistOp_apply]; trans ∫ x, ((-2 * α * χ + α ^ 2 * χ ^ 2) * x ^ 2 +
      (2 * α * (1 - α * χ) * ((χ + 1) * ∫ u, u ∂f₁)) * x + α ^ 2 * ∫ z, z ^ 2 ∂e₁) ∂f₁
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [show (fun z ↦ (redistributionUpdate α χ x z) ^ 2 - x ^ 2) = fun z ↦ α ^ 2 * z ^ 2 +
      (2 * α * (1 - α * χ) * x) * z + (-2 * α * χ + α ^ 2 * χ ^ 2) * x ^ 2 by
        ext z; rw [redistributionUpdate_apply]; ring, integral_quad he₁_sq, hmean]; ring
  · rw [integral_quad hf₁_sq]; ring
private lemma weakPreyCollOp_sq_general {p s₀ β σ₁ : ℝ} {ν₁ : ℝ → Measure ℝ} {f₁ f₂ : Measure ℝ}
    (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x) (hf₂_nn : ∀ᵐ y ∂f₂, 0 ≤ y) (hf₁_sq : Integrable (· ^ 2) f₁)
    (hf₁_cut : Integrable (fun x : ℝ ↦ x ^ (2 * p) * cutInd p s₀ x) f₁) (hf₂_1 : Integrable id f₂)
    (hf₂_sq : Integrable (· ^ 2) f₂) (hν : IsHollingNoise σ₁ ν₁) :
    weakPreyCollOp p s₀ β ν₁ (· ^ 2) f₁ f₂ =
      (-2 * β * (∫ y, y ∂f₂) + β ^ 2 * (∫ y, y ^ 2 / (1 + y) ∂f₂)) * (∫ x, x ^ 2 ∂f₁) +
        (σ₁ * ∫ y, y ∂f₂) * ∫ x, x ^ (2 * p) * cutInd p s₀ x ∂f₁ := by
  rw [weakPreyCollOp_apply, ← integral_linComb₂ hf₁_sq hf₁_cut]
  refine integral_congr_ae (hf₁_nn.mono fun x hx ↦ ?_); dsimp only
  trans ∫ y, ((-2 * β * x ^ 2 + σ₁ * (x ^ (2 * p) * cutInd p s₀ x)) * y +
      (β ^ 2 * x ^ 2) * (y ^ 2 / (1 + y))) ∂f₂
  · refine integral_congr_ae (hf₂_nn.mono fun y hy ↦ ?_); dsimp only
    obtain ⟨_, hν_sq, hν_zero, hν_var⟩ := hν y hy
    rw [show (fun η ↦ (microPreyUpdate p s₀ 1 β x y η) ^ 2 - x ^ 2) = fun η ↦
        (x + (-hollingPreyResponse β y * x) + ((x / 1) ^ p * cutInd p s₀ x) * η) ^ 2 - x ^ 2 by
          ext η; rw [microPreyUpdate_apply]; dsimp only [cutInd]; ring,
      integral_sq_shift_noise hν_sq hν_zero, rpow_cutInd_sq hx, hν_var, interactionFreq_apply,
      hollingPreyResponse_apply]; field_simp [show 1 + y ≠ 0 by linarith]; ring
  · rw [integral_linComb₂ (show Integrable (fun y : ℝ ↦ y) f₂ from hf₂_1)
      (integrable_sq_div_one_add hf₂_nn hf₂_sq)]; ring
private lemma weakPredatorCollOp_sq_general {p s₀ γ μ σ₂ : ℝ} {ν₂ : ℝ → Measure ℝ}
    {f₁ f₂ : Measure ℝ} [IsProbabilityMeasure f₁] (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x)
    (hf₂_nn : ∀ᵐ y ∂f₂, 0 ≤ y) (hf₁_sq : Integrable (· ^ 2) f₁) (hf₂_sq : Integrable (· ^ 2) f₂)
    (hf₂_cut : Integrable (fun y : ℝ ↦ y ^ (2 * p) * cutInd p s₀ y) f₂)
    (hν : IsHollingNoise σ₂ ν₂) : weakPredatorCollOp p s₀ γ μ ν₂ (· ^ 2) f₁ f₂ =
      -2 * γ * (μ - ∫ x, x ∂f₁) * (∫ y, y ^ 2 ∂f₂) +
        γ ^ 2 * (∫ y, y ^ 2 ∂f₂) * (∫ x, (x - μ) ^ 2 / (1 + x) ∂f₁) +
        (σ₂ * ∫ x, x ∂f₁) * ∫ y, y ^ (2 * p) * cutInd p s₀ y ∂f₂ := by
  set Kcut := ∫ y, y ^ (2 * p) * cutInd p s₀ y ∂f₂; rw [weakPredatorCollOp_apply]
  trans ∫ x, ((2 * γ * (∫ y, y ^ 2 ∂f₂) + σ₂ * Kcut) * x + (-2 * γ * μ * ∫ y, y ^ 2 ∂f₂) * 1 +
      (γ ^ 2 * ∫ y, y ^ 2 ∂f₂) * ((x - μ) ^ 2 / (1 + x))) ∂f₁
  · refine integral_congr_ae (hf₁_nn.mono fun x hx ↦ ?_); dsimp only
    obtain ⟨_, hν_sq, hν_zero, hν_var⟩ := hν x hx
    trans ∫ y, ((2 * γ * (x - μ) + γ ^ 2 * ((x - μ) ^ 2 / (1 + x))) * y ^ 2 +
        (σ₂ * x) * (y ^ (2 * p) * cutInd p s₀ y)) ∂f₂
    · refine integral_congr_ae (hf₂_nn.mono fun y hy ↦ ?_); dsimp only
      rw [show (fun η ↦ (microPredatorUpdate p s₀ 1 γ μ x y η) ^ 2 - y ^ 2) = fun η ↦
          (y + hollingPredatorResponse γ μ x * y + ((y / 1) ^ p * cutInd p s₀ y) * η) ^ 2 -
            y ^ 2 by ext η; rw [microPredatorUpdate_apply],
        integral_sq_shift_noise hν_sq hν_zero, rpow_cutInd_sq hy, hν_var, interactionFreq_apply,
        hollingPredatorResponse_apply]; field_simp [show 1 + x ≠ 0 by linarith]
    · rw [integral_linComb₂ hf₂_sq hf₂_cut]; dsimp only [Kcut]; ring
  · rw [integral_linComb₃ (integrable_id_of_integrable_sq hf₁_sq) (integrable_const (1 : ℝ))
      (integrable_sub_sq_div_one_add μ hf₁_nn hf₁_sq), integral_const, probReal_univ, one_smul]
    ring
/-- Second-moment action of `weakPreyCollOp` at `p = 1` under Holling-II noise variance. -/
theorem weakPreyCollOp_sq_p_one {s₀ β σ₁ : ℝ} {ν₁ : ℝ → Measure ℝ} {f₁ f₂ : Measure ℝ}
    (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x) (hf₂_nn : ∀ᵐ y ∂f₂, 0 ≤ y) (hf₁_sq : Integrable (· ^ 2) f₁)
    (hf₂_1 : Integrable id f₂) (hf₂_sq : Integrable (· ^ 2) f₂) (hν : IsHollingNoise σ₁ ν₁) :
    weakPreyCollOp 1 s₀ β ν₁ (· ^ 2) f₁ f₂ = -(2 * β - σ₁) * (∫ y, y ∂f₂) * (∫ x, x ^ 2 ∂f₁) +
      β ^ 2 * (∫ x, x ^ 2 ∂f₁) * (∫ y, y ^ 2 / (1 + y) ∂f₂) := by
  obtain ⟨hc, hi⟩ := cutInd_p_one hf₁_nn hf₁_sq s₀
  rw [weakPreyCollOp_sq_general hf₁_nn hf₂_nn hf₁_sq hc hf₂_1 hf₂_sq hν, hi]; ring
/-- Second-moment action of `weakPredatorCollOp` at `p = 1` under Holling-II noise variance. -/
theorem weakPredatorCollOp_sq_p_one {s₀ γ μ σ₂ : ℝ} {ν₂ : ℝ → Measure ℝ} {f₁ f₂ : Measure ℝ}
    [IsProbabilityMeasure f₁] (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x) (hf₂_nn : ∀ᵐ y ∂f₂, 0 ≤ y)
    (hf₁_sq : Integrable (· ^ 2) f₁) (hf₂_sq : Integrable (· ^ 2) f₂)
    (hν : IsHollingNoise σ₂ ν₂) : weakPredatorCollOp 1 s₀ γ μ ν₂ (· ^ 2) f₁ f₂ =
      -(2 * γ * (μ - ∫ x, x ∂f₁) - σ₂ * ∫ x, x ∂f₁) * (∫ y, y ^ 2 ∂f₂) +
        γ ^ 2 * (∫ y, y ^ 2 ∂f₂) * (∫ x, (x - μ) ^ 2 / (1 + x) ∂f₁) := by
  obtain ⟨hc, hi⟩ := cutInd_p_one hf₂_nn hf₂_sq s₀
  rw [weakPredatorCollOp_sq_general hf₁_nn hf₂_nn hf₁_sq hf₂_sq hc hν, hi]; ring
/-- Second-moment action of `weakPreyCollOp` at `p = 1 / 2` under Holling noise variance. -/
theorem weakPreyCollOp_sq_p_half {s₀ β σ₁ : ℝ} {ν₁ : ℝ → Measure ℝ} {f₁ f₂ : Measure ℝ}
    (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x) (hf₂_nn : ∀ᵐ y ∂f₂, 0 ≤ y) (hf₁_1 : Integrable id f₁)
    (hf₁_sq : Integrable (· ^ 2) f₁) (hf₂_1 : Integrable id f₂) (hf₂_sq : Integrable (· ^ 2) f₂)
    (hν : IsHollingNoise σ₁ ν₁) : weakPreyCollOp (1 / 2) s₀ β ν₁ (· ^ 2) f₁ f₂ =
      -2 * β * (∫ y, y ∂f₂) * (∫ x, x ^ 2 ∂f₁) + σ₁ * (∫ x, x ∂f₁) * (∫ y, y ∂f₂) +
        β ^ 2 * (∫ x, x ^ 2 ∂f₁) * (∫ y, y ^ 2 / (1 + y) ∂f₂) -
        σ₁ * (∫ y, y ∂f₂) * (∫ x in Set.Iio (s₀ / 2), x ∂f₁) := by
  obtain ⟨hc, hi⟩ := cutInd_p_half hf₁_nn hf₁_1 s₀
  rw [weakPreyCollOp_sq_general hf₁_nn hf₂_nn hf₁_sq hc hf₂_1 hf₂_sq hν, hi]; ring
/-- Second-moment action of `weakPredatorCollOp` at `p = 1 / 2` under Holling noise variance. -/
theorem weakPredatorCollOp_sq_p_half {s₀ γ μ σ₂ : ℝ} {ν₂ : ℝ → Measure ℝ} {f₁ f₂ : Measure ℝ}
    [IsProbabilityMeasure f₁] (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x) (hf₂_nn : ∀ᵐ y ∂f₂, 0 ≤ y)
    (hf₁_sq : Integrable (· ^ 2) f₁) (hf₂_1 : Integrable id f₂) (hf₂_sq : Integrable (· ^ 2) f₂)
    (hν : IsHollingNoise σ₂ ν₂) : weakPredatorCollOp (1 / 2) s₀ γ μ ν₂ (· ^ 2) f₁ f₂ =
      -2 * γ * (μ - ∫ x, x ∂f₁) * (∫ y, y ^ 2 ∂f₂) + σ₂ * (∫ x, x ∂f₁) * (∫ y, y ∂f₂) +
        γ ^ 2 * (∫ y, y ^ 2 ∂f₂) * (∫ x, (x - μ) ^ 2 / (1 + x) ∂f₁) -
        σ₂ * (∫ x, x ∂f₁) * (∫ y in Set.Iio (s₀ / 2), y ∂f₂) := by
  obtain ⟨hc, hi⟩ := cutInd_p_half hf₂_nn hf₂_1 s₀
  rw [weakPredatorCollOp_sq_general hf₁_nn hf₂_nn hf₁_sq hf₂_sq hc hν, hi]; ring
/-- Exact Boltzmann prey variance evolution rate at `p = 1`. -/
theorem boltzmann_prey_variance_rate_p_one {s₀ α χ β σ₁ : ℝ} {ν₁ : ℝ → Measure ℝ}
    {f₁ f₂ e₁ : Measure ℝ} [IsProbabilityMeasure f₁] [IsProbabilityMeasure e₁]
    (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x) (hf₂_nn : ∀ᵐ y ∂f₂, 0 ≤ y) (hf₁_sq : Integrable (· ^ 2) f₁)
    (hf₂_1 : Integrable id f₂) (hf₂_sq : Integrable (· ^ 2) f₂) (he₁_sq : Integrable (· ^ 2) e₁)
    (hmean_e₁ : ∫ z, z ∂e₁ = (χ + 1) * ∫ x, x ∂f₁) (hν : IsHollingNoise σ₁ ν₁) :
    let m₁ := ∫ x, x ∂f₁; let m₂ := ∫ y, y ∂f₂; let v₁ := ∫ x, (x - m₁) ^ 2 ∂f₁
    weakRedistOp α χ (· ^ 2) f₁ e₁ + weakPreyCollOp 1 s₀ β ν₁ (· ^ 2) f₁ f₂ - 2 * m₁ *
        (weakRedistOp α χ id f₁ e₁ + weakPreyCollOp 1 s₀ β ν₁ id f₁ f₂) =
      -((2 * β - σ₁) * m₂ + 2 * α * χ) * v₁ + σ₁ * m₁ ^ 2 * m₂ + α ^ 2 * χ ^ 2 * (v₁ + m₁ ^ 2) -
        2 * α ^ 2 * χ * (χ + 1) * m₁ ^ 2 + α ^ 2 * (∫ z, z ^ 2 ∂e₁) +
        β ^ 2 * (v₁ + m₁ ^ 2) * (∫ y, y ^ 2 / (1 + y) ∂f₂) := by
  intro m₁ m₂ v₁; dsimp only [m₁, m₂, v₁]; rw [weakRedistOp_sq hf₁_sq he₁_sq hmean_e₁,
    weakPreyCollOp_sq_p_one hf₁_nn hf₂_nn hf₁_sq hf₂_1 hf₂_sq hν, weakRedistOp_id
      (integrable_id_of_integrable_sq hf₁_sq) (integrable_id_of_integrable_sq he₁_sq) hmean_e₁,
    weakPreyCollOp_id hf₂_nn hν.isZeroMeanNoise, centered_sq_integral_eq_sub_sq hf₁_sq]; ring
/-- Exact Boltzmann predator variance evolution rate at `p = 1`. -/
theorem boltzmann_predator_variance_rate_p_one {s₀ ν θ γ μ σ₂ : ℝ} {ν₂ : ℝ → Measure ℝ}
    {f₁ f₂ e₂ : Measure ℝ} [IsProbabilityMeasure f₁] [IsProbabilityMeasure f₂]
    [IsProbabilityMeasure e₂] (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x) (hf₂_nn : ∀ᵐ y ∂f₂, 0 ≤ y)
    (hf₁_sq : Integrable (· ^ 2) f₁) (hf₂_sq : Integrable (· ^ 2) f₂)
    (he₂_sq : Integrable (· ^ 2) e₂) (hmean_e₂ : ∫ z, z ∂e₂ = (θ + 1) * ∫ y, y ∂f₂)
    (hν : IsHollingNoise σ₂ ν₂) :
    let m₁ := ∫ x, x ∂f₁; let m₂ := ∫ y, y ∂f₂; let v₂ := ∫ y, (y - m₂) ^ 2 ∂f₂
    weakRedistOp ν θ (· ^ 2) f₂ e₂ + weakPredatorCollOp 1 s₀ γ μ ν₂ (· ^ 2) f₁ f₂ - 2 * m₂ *
        (weakRedistOp ν θ id f₂ e₂ + weakPredatorCollOp 1 s₀ γ μ ν₂ id f₁ f₂) =
      -(2 * γ * (μ - m₁) - σ₂ * m₁ + 2 * ν * θ) * v₂ + σ₂ * m₁ * m₂ ^ 2 +
        ν ^ 2 * θ ^ 2 * (v₂ + m₂ ^ 2) - 2 * ν ^ 2 * θ * (θ + 1) * m₂ ^ 2 +
        ν ^ 2 * (∫ z, z ^ 2 ∂e₂) + γ ^ 2 * (v₂ + m₂ ^ 2) * (∫ x, (x - μ) ^ 2 / (1 + x) ∂f₁) := by
  intro m₁ m₂ v₂; dsimp only [m₁, m₂, v₂]; rw [weakRedistOp_sq hf₂_sq he₂_sq hmean_e₂,
    weakPredatorCollOp_sq_p_one hf₁_nn hf₂_nn hf₁_sq hf₂_sq hν, weakRedistOp_id
      (integrable_id_of_integrable_sq hf₂_sq) (integrable_id_of_integrable_sq he₂_sq) hmean_e₂,
    weakPredatorCollOp_id hf₁_nn (integrable_id_of_integrable_sq hf₁_sq) hν.isZeroMeanNoise,
    centered_sq_integral_eq_sub_sq hf₂_sq]; ring
/-- Exact Boltzmann prey variance evolution rate at `p = 1 / 2`. -/
theorem boltzmann_prey_variance_rate_p_half {s₀ α χ β σ₁ : ℝ} {ν₁ : ℝ → Measure ℝ}
    {f₁ f₂ e₁ : Measure ℝ} [IsProbabilityMeasure f₁] [IsProbabilityMeasure e₁]
    (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x) (hf₂_nn : ∀ᵐ y ∂f₂, 0 ≤ y) (hf₁_sq : Integrable (· ^ 2) f₁)
    (hf₂_1 : Integrable id f₂) (hf₂_sq : Integrable (· ^ 2) f₂) (he₁_sq : Integrable (· ^ 2) e₁)
    (hmean_e₁ : ∫ z, z ∂e₁ = (χ + 1) * ∫ x, x ∂f₁) (hν : IsHollingNoise σ₁ ν₁) :
    let m₁ := ∫ x, x ∂f₁; let m₂ := ∫ y, y ∂f₂; let v₁ := ∫ x, (x - m₁) ^ 2 ∂f₁
    weakRedistOp α χ (· ^ 2) f₁ e₁ + weakPreyCollOp (1 / 2) s₀ β ν₁ (· ^ 2) f₁ f₂ - 2 * m₁ *
        (weakRedistOp α χ id f₁ e₁ + weakPreyCollOp (1 / 2) s₀ β ν₁ id f₁ f₂) =
      -2 * (β * m₂ + α * χ) * v₁ + σ₁ * m₁ * m₂ + α ^ 2 * χ ^ 2 * (v₁ + m₁ ^ 2) -
        2 * α ^ 2 * χ * (χ + 1) * m₁ ^ 2 + α ^ 2 * (∫ z, z ^ 2 ∂e₁) +
        β ^ 2 * (v₁ + m₁ ^ 2) * (∫ y, y ^ 2 / (1 + y) ∂f₂) -
        σ₁ * m₂ * (∫ x in Set.Iio (s₀ / 2), x ∂f₁) := by
  intro m₁ m₂ v₁; dsimp only [m₁, m₂, v₁]; have hf₁_1 := integrable_id_of_integrable_sq hf₁_sq
  rw [weakRedistOp_sq hf₁_sq he₁_sq hmean_e₁,
    weakPreyCollOp_sq_p_half hf₁_nn hf₂_nn hf₁_1 hf₁_sq hf₂_1 hf₂_sq hν,
    weakRedistOp_id hf₁_1 (integrable_id_of_integrable_sq he₁_sq) hmean_e₁,
    weakPreyCollOp_id hf₂_nn hν.isZeroMeanNoise, centered_sq_integral_eq_sub_sq hf₁_sq]; ring
/-- Exact Boltzmann predator variance evolution rate at `p = 1 / 2`. -/
theorem boltzmann_predator_variance_rate_p_half {s₀ ν θ γ μ σ₂ : ℝ} {ν₂ : ℝ → Measure ℝ}
    {f₁ f₂ e₂ : Measure ℝ} [IsProbabilityMeasure f₁] [IsProbabilityMeasure f₂]
    [IsProbabilityMeasure e₂] (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x) (hf₂_nn : ∀ᵐ y ∂f₂, 0 ≤ y)
    (hf₁_sq : Integrable (· ^ 2) f₁) (hf₂_sq : Integrable (· ^ 2) f₂)
    (he₂_sq : Integrable (· ^ 2) e₂) (hmean_e₂ : ∫ z, z ∂e₂ = (θ + 1) * ∫ y, y ∂f₂)
    (hν : IsHollingNoise σ₂ ν₂) :
    let m₁ := ∫ x, x ∂f₁; let m₂ := ∫ y, y ∂f₂; let v₂ := ∫ y, (y - m₂) ^ 2 ∂f₂
    weakRedistOp ν θ (· ^ 2) f₂ e₂ + weakPredatorCollOp (1 / 2) s₀ γ μ ν₂ (· ^ 2) f₁ f₂ - 2 * m₂ *
        (weakRedistOp ν θ id f₂ e₂ + weakPredatorCollOp (1 / 2) s₀ γ μ ν₂ id f₁ f₂) =
      -2 * (γ * (μ - m₁) + ν * θ) * v₂ + σ₂ * m₁ * m₂ + ν ^ 2 * θ ^ 2 * (v₂ + m₂ ^ 2) -
        2 * ν ^ 2 * θ * (θ + 1) * m₂ ^ 2 + ν ^ 2 * (∫ z, z ^ 2 ∂e₂) +
        γ ^ 2 * (v₂ + m₂ ^ 2) * (∫ x, (x - μ) ^ 2 / (1 + x) ∂f₁) -
        σ₂ * m₁ * (∫ y in Set.Iio (s₀ / 2), y ∂f₂) := by
  intro m₁ m₂ v₂; dsimp only [m₁, m₂, v₂]; have hf₁_1 := integrable_id_of_integrable_sq hf₁_sq
  have hf₂_1 := integrable_id_of_integrable_sq hf₂_sq
  rw [weakRedistOp_sq hf₂_sq he₂_sq hmean_e₂,
    weakPredatorCollOp_sq_p_half hf₁_nn hf₂_nn hf₁_sq hf₂_1 hf₂_sq hν,
    weakRedistOp_id hf₂_1 (integrable_id_of_integrable_sq he₂_sq) hmean_e₂,
    weakPredatorCollOp_id hf₁_nn hf₁_1 hν.isZeroMeanNoise,
    centered_sq_integral_eq_sub_sq hf₂_sq]; ring
/-- Moments of `Measure.dirac ((coeff + 1) * m)` and collapse to `rate ^ 2 * m ^ 2`. -/
theorem dirac_env_moments_and_quadratic_collapse (rate coeff m : ℝ) :
    (∫ z, z ∂Measure.dirac ((coeff + 1) * m) = (coeff + 1) * m) ∧
      (∫ z, z ^ 2 ∂Measure.dirac ((coeff + 1) * m) = ((coeff + 1) * m) ^ 2) ∧
      rate ^ 2 * coeff ^ 2 * m ^ 2 - 2 * rate ^ 2 * coeff * (coeff + 1) * m ^ 2 +
          rate ^ 2 * (∫ z, z ^ 2 ∂Measure.dirac ((coeff + 1) * m)) = rate ^ 2 * m ^ 2 := by
  refine ⟨integral_dirac _ _, integral_dirac _ _, ?_⟩; rw [integral_dirac]; ring
/-! ### Time-dependent weak Boltzmann evolution and Lotka–Volterra closures -/
/-- Nonnegativity, finite second moments, and environmental mean closure at a single instant. -/
def IsBoltzmannMomentClosure (χ θ : ℝ) (f₁ f₂ e₁ e₂ : Measure ℝ) : Prop :=
  IsFiniteMeasure f₁ ∧ IsFiniteMeasure f₂ ∧ IsFiniteMeasure e₁ ∧ IsFiniteMeasure e₂ ∧
    (∀ᵐ x ∂f₁, 0 ≤ x) ∧ (∀ᵐ y ∂f₂, 0 ≤ y) ∧ (∀ᵐ z ∂e₁, 0 ≤ z) ∧ (∀ᵐ z ∂e₂, 0 ≤ z) ∧
    Integrable (· ^ 2) f₁ ∧ Integrable (· ^ 2) f₂ ∧ Integrable (· ^ 2) e₁ ∧
    Integrable (· ^ 2) e₂ ∧ (∫ z, z ∂e₁ = (χ + 1) * ∫ x, x ∂f₁) ∧
    ∫ z, z ∂e₂ = (θ + 1) * ∫ y, y ∂f₂
@[simp, grind =] theorem isBoltzmannMomentClosure_iff {χ θ : ℝ} {f₁ f₂ e₁ e₂ : Measure ℝ} :
    IsBoltzmannMomentClosure χ θ f₁ f₂ e₁ e₂ ↔
      IsFiniteMeasure f₁ ∧ IsFiniteMeasure f₂ ∧ IsFiniteMeasure e₁ ∧ IsFiniteMeasure e₂ ∧
        (∀ᵐ x ∂f₁, 0 ≤ x) ∧ (∀ᵐ y ∂f₂, 0 ≤ y) ∧ (∀ᵐ z ∂e₁, 0 ≤ z) ∧ (∀ᵐ z ∂e₂, 0 ≤ z) ∧
        Integrable (· ^ 2) f₁ ∧ Integrable (· ^ 2) f₂ ∧ Integrable (· ^ 2) e₁ ∧
        Integrable (· ^ 2) e₂ ∧ (∫ z, z ∂e₁ = (χ + 1) * ∫ x, x ∂f₁) ∧
        ∫ z, z ∂e₂ = (θ + 1) * ∫ y, y ∂f₂ := by rfl
/-- Time-dependent weak solution of the Malthusian Boltzmann predator–prey system on `[0, ∞)`. -/
def IsWeakBoltzmannSol (p s₀ α χ ν θ β γ μ : ℝ) (ν₁ ν₂ f₁ f₂ e₁ e₂ : ℝ → Measure ℝ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), IsBoltzmannMomentClosure χ θ (f₁ t) (f₂ t) (e₁ t) (e₂ t) ∧
    ∀ φ : ℝ → ℝ, Continuous φ → (∃ C ≥ 0, ∀ x, |φ x| ≤ C * (1 + x ^ 2)) →
      HasDerivAt (fun s ↦ ∫ x, φ x ∂(f₁ s))
        (weakRedistOp α χ φ (f₁ t) (e₁ t) + weakPreyCollOp p s₀ β ν₁ φ (f₁ t) (f₂ t)) t ∧
      HasDerivAt (fun s ↦ ∫ y, φ y ∂(f₂ s))
        (weakRedistOp ν θ φ (f₂ t) (e₂ t) + weakPredatorCollOp p s₀ γ μ ν₂ φ (f₁ t) (f₂ t)) t
theorem isWeakBoltzmannSol_def : IsWeakBoltzmannSol = fun p s₀ α χ ν θ β γ μ ν₁ ν₂ f₁ f₂ e₁ e₂ ↦
    ∀ t ∈ Set.Ici (0 : ℝ), IsBoltzmannMomentClosure χ θ (f₁ t) (f₂ t) (e₁ t) (e₂ t) ∧
      ∀ φ : ℝ → ℝ, Continuous φ → (∃ C ≥ 0, ∀ x, |φ x| ≤ C * (1 + x ^ 2)) →
        HasDerivAt (fun s ↦ ∫ x, φ x ∂(f₁ s))
          (weakRedistOp α χ φ (f₁ t) (e₁ t) + weakPreyCollOp p s₀ β ν₁ φ (f₁ t) (f₂ t)) t ∧
        HasDerivAt (fun s ↦ ∫ y, φ y ∂(f₂ s)) (weakRedistOp ν θ φ (f₂ t) (e₂ t) +
          weakPredatorCollOp p s₀ γ μ ν₂ φ (f₁ t) (f₂ t)) t := by rfl
@[simp, grind =] theorem isWeakBoltzmannSol_iff {p s₀ α χ ν θ β γ μ : ℝ}
    {ν₁ ν₂ f₁ f₂ e₁ e₂ : ℝ → Measure ℝ} :
    IsWeakBoltzmannSol p s₀ α χ ν θ β γ μ ν₁ ν₂ f₁ f₂ e₁ e₂ ↔
      ∀ t ∈ Set.Ici (0 : ℝ), IsBoltzmannMomentClosure χ θ (f₁ t) (f₂ t) (e₁ t) (e₂ t) ∧
        ∀ φ : ℝ → ℝ, Continuous φ → (∃ C ≥ 0, ∀ x, |φ x| ≤ C * (1 + x ^ 2)) →
          HasDerivAt (fun s ↦ ∫ x, φ x ∂(f₁ s))
            (weakRedistOp α χ φ (f₁ t) (e₁ t) + weakPreyCollOp p s₀ β ν₁ φ (f₁ t) (f₂ t)) t ∧
          HasDerivAt (fun s ↦ ∫ y, φ y ∂(f₂ s)) (weakRedistOp ν θ φ (f₂ t) (e₂ t) +
            weakPredatorCollOp p s₀ γ μ ν₂ φ (f₁ t) (f₂ t)) t := by rfl
private lemma subq_const : ∃ C ≥ (0 : ℝ), ∀ x : ℝ, |(1 : ℝ)| ≤ C * (1 + x ^ 2) :=
  ⟨1, zero_le_one, fun x ↦ by rw [abs_one]; nlinarith [sq_nonneg x]⟩
private lemma subq_id : ∃ C ≥ (0 : ℝ), ∀ x : ℝ, |id x| ≤ C * (1 + x ^ 2) :=
  ⟨1, zero_le_one, fun x ↦ by rw [id_eq]; nlinarith [sq_nonneg (|x| - 1), sq_abs x]⟩
private lemma mass_const_core {f₁ f₂ : ℝ → Measure ℝ}
    (hfin : ∀ t ∈ Set.Ici (0 : ℝ), IsFiniteMeasure (f₁ t) ∧ IsFiniteMeasure (f₂ t))
    (hd₁ : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun u ↦ (f₁ u).real Set.univ) 0 s)
    (hd₂ : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun u ↦ (f₂ u).real Set.univ) 0 s)
    (hm₁₀ : (f₁ 0).real Set.univ = 1) (hm₂₀ : (f₂ 0).real Set.univ = 1) :
    ∀ t ≥ 0, (f₁ t).real Set.univ = 1 ∧ (f₂ t).real Set.univ = 1 ∧
      IsProbabilityMeasure (f₁ t) ∧ IsProbabilityMeasure (f₂ t) := fun t ht ↦ by
  obtain ⟨hfin₁, hfin₂⟩ := hfin t ht
  have hc : ∀ g : ℝ → ℝ, (∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g 0 s) → g t = g 0 := fun g hg ↦ by
    simpa [sub_eq_zero] using (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hg s hs).hasDerivWithinAt) (fun _ _ ↦ norm_zero.le) Set.self_mem_Ici ht
  have h₁ := (hc _ hd₁).trans hm₁₀; have h₂ := (hc _ hd₂).trans hm₂₀
  exact ⟨h₁, h₂, ⟨(ENNReal.toReal_eq_one_iff _).mp h₁⟩, ⟨(ENNReal.toReal_eq_one_iff _).mp h₂⟩⟩
/-- Conservation of total mass and probability-measure propagation along `IsWeakBoltzmannSol`. -/
theorem mass_const_of_isWeakBoltzmannSol {p s₀ α χ ν θ β γ μ : ℝ} {ν₁ ν₂ : ℝ → Measure ℝ}
    {f₁ f₂ e₁ e₂ : ℝ → Measure ℝ} (hsol : IsWeakBoltzmannSol p s₀ α χ ν θ β γ μ ν₁ ν₂ f₁ f₂ e₁ e₂)
    (hm₁₀ : (f₁ 0).real Set.univ = 1) (hm₂₀ : (f₂ 0).real Set.univ = 1) :
    ∀ t ≥ 0, (f₁ t).real Set.univ = 1 ∧ (f₂ t).real Set.univ = 1 ∧
      IsProbabilityMeasure (f₁ t) ∧ IsProbabilityMeasure (f₂ t) :=
  mass_const_core (fun t ht ↦ ⟨(hsol t ht).1.1, (hsol t ht).1.2.1⟩)
    (fun s hs ↦ by simpa [integral_const] using ((hsol s hs).2 _ continuous_const subq_const).1)
    (fun s hs ↦ by simpa [integral_const] using ((hsol s hs).2 _ continuous_const subq_const).2)
    hm₁₀ hm₂₀
/-- Macroscopic closure of `IsWeakBoltzmannSol` to `ODE.IsLotkaVolterraSol α β (γ * μ - ν) γ`. -/
theorem isLotkaVolterraSol_of_isWeakBoltzmannSol {p s₀ α χ ν θ β γ μ : ℝ}
    {ν₁ ν₂ f₁ f₂ g h : ℝ → Measure ℝ} [IsProbabilityMeasure (f₁ 0)] [IsProbabilityMeasure (f₂ 0)]
    (hsol : IsWeakBoltzmannSol p s₀ α χ ν θ β γ μ ν₁ ν₂ f₁ f₂ g h)
    (he₁ : ∀ t ≥ 0, IsProbabilityMeasure (g t)) (he₂ : ∀ t ≥ 0, IsProbabilityMeasure (h t))
    (hz₁ : IsZeroMeanNoise ν₁) (hz₂ : IsZeroMeanNoise ν₂) :
    ODE.IsLotkaVolterraSol α β (γ * μ - ν) γ
      (fun t ↦ ∫ x, x ∂(f₁ t)) (fun t ↦ ∫ y, y ∂(f₂ t)) := by
  rw [ODE.isLotkaVolterraSol_iff]; intro t ht; have hp₁ := he₁ t ht; have hp₂ := he₂ t ht
  obtain ⟨_, _, hpf₁, hpf₂⟩ :=
    mass_const_of_isWeakBoltzmannSol hsol probReal_univ probReal_univ t ht
  obtain ⟨⟨_, _, _, _, hf₁_nn, hf₂_nn, _, _, hf₁_sq, hf₂_sq, he₁_sq, he₂_sq, hmean₁, hmean₂⟩,
    hderiv⟩ := hsol t ht; have hf₁_1 := integrable_id_of_integrable_sq hf₁_sq
  have he₂_1 := integrable_id_of_integrable_sq he₂_sq; obtain ⟨hd₁, hd₂⟩ :=
    hderiv id continuous_id subq_id
  exact ⟨hd₁.congr_deriv (by rw [weakRedistOp_id hf₁_1 (integrable_id_of_integrable_sq he₁_sq)
      hmean₁, weakPreyCollOp_id hf₂_nn hz₁]; ring), hd₂.congr_deriv (by
        rw [weakRedistOp_id (integrable_id_of_integrable_sq hf₂_sq) he₂_1 hmean₂,
          weakPredatorCollOp_id hf₁_nn hf₁_1 hz₂]; ring)⟩
private lemma hasDerivAt_variance_raw {p s₀ α χ ν θ β γ μ : ℝ} {ν₁ ν₂ f₁ f₂ e₁ e₂ : ℝ → Measure ℝ}
    (hsol : IsWeakBoltzmannSol p s₀ α χ ν θ β γ μ ν₁ ν₂ f₁ f₂ e₁ e₂) {t r₁ r₂ : ℝ}
    (ht : t ∈ Set.Ici (0 : ℝ)) (hr₁ : weakRedistOp α χ (· ^ 2) (f₁ t) (e₁ t) +
      weakPreyCollOp p s₀ β ν₁ (· ^ 2) (f₁ t) (f₂ t) - 2 * (∫ x, x ∂(f₁ t)) *
        (weakRedistOp α χ id (f₁ t) (e₁ t) + weakPreyCollOp p s₀ β ν₁ id (f₁ t) (f₂ t)) = r₁)
    (hr₂ : weakRedistOp ν θ (· ^ 2) (f₂ t) (e₂ t) +
      weakPredatorCollOp p s₀ γ μ ν₂ (· ^ 2) (f₁ t) (f₂ t) - 2 * (∫ y, y ∂(f₂ t)) *
        (weakRedistOp ν θ id (f₂ t) (e₂ t) + weakPredatorCollOp p s₀ γ μ ν₂ id (f₁ t) (f₂ t)) =
          r₂) :
    HasDerivAt (fun s ↦ (∫ x, x ^ 2 ∂(f₁ s)) - (∫ x, x ∂(f₁ s)) ^ 2) r₁ t ∧
    HasDerivAt (fun s ↦ (∫ y, y ^ 2 ∂(f₂ s)) - (∫ y, y ∂(f₂ s)) ^ 2) r₂ t := by
  obtain ⟨hd₁_1, hd₂_1⟩ := (hsol t ht).2 id continuous_id subq_id
  obtain ⟨hd₁_2, hd₂_2⟩ := (hsol t ht).2 (· ^ 2) (continuous_id.pow 2)
    ⟨1, zero_le_one, fun x ↦ by rw [abs_of_nonneg (sq_nonneg x)]; nlinarith [sq_nonneg x]⟩
  exact ⟨(hd₁_2.sub (hd₁_1.pow 2)).congr_deriv (by rw [← hr₁]; simp only [id_eq]; ring),
    (hd₂_2.sub (hd₂_1.pow 2)).congr_deriv (by rw [← hr₂]; simp only [id_eq]; ring)⟩
/-- Time derivative of the species variances along `IsWeakBoltzmannSol` at `p = 1`. -/
theorem hasDerivAt_variance_p_one_of_isWeakBoltzmannSol {s₀ α χ ν θ β γ μ σ₁ σ₂ : ℝ}
    {ν₁ ν₂ f₁ f₂ g h : ℝ → Measure ℝ} [IsProbabilityMeasure (f₁ 0)] [IsProbabilityMeasure (f₂ 0)]
    (hsol : IsWeakBoltzmannSol 1 s₀ α χ ν θ β γ μ ν₁ ν₂ f₁ f₂ g h)
    (he₁ : ∀ t ≥ 0, IsProbabilityMeasure (g t)) (he₂ : ∀ t ≥ 0, IsProbabilityMeasure (h t))
    (hν₁ : IsHollingNoise σ₁ ν₁) (hν₂ : IsHollingNoise σ₂ ν₂) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    let m₁ := ∫ x, x ∂(f₁ t); let m₂ := ∫ y, y ∂(f₂ t)
    let v₁ := ∫ x, (x - m₁) ^ 2 ∂(f₁ t); let v₂ := ∫ y, (y - m₂) ^ 2 ∂(f₂ t)
    HasDerivAt (fun s ↦ (∫ x, x ^ 2 ∂(f₁ s)) - (∫ x, x ∂(f₁ s)) ^ 2)
      (-((2 * β - σ₁) * m₂ + 2 * α * χ) * v₁ + σ₁ * m₁ ^ 2 * m₂ + α ^ 2 * χ ^ 2 * (v₁ + m₁ ^ 2) -
        2 * α ^ 2 * χ * (χ + 1) * m₁ ^ 2 + α ^ 2 * (∫ z, z ^ 2 ∂(g t)) +
        β ^ 2 * (v₁ + m₁ ^ 2) * (∫ y, y ^ 2 / (1 + y) ∂(f₂ t))) t ∧
    HasDerivAt (fun s ↦ (∫ y, y ^ 2 ∂(f₂ s)) - (∫ y, y ∂(f₂ s)) ^ 2)
      (-(2 * γ * (μ - m₁) - σ₂ * m₁ + 2 * ν * θ) * v₂ + σ₂ * m₁ * m₂ ^ 2 +
        ν ^ 2 * θ ^ 2 * (v₂ + m₂ ^ 2) - 2 * ν ^ 2 * θ * (θ + 1) * m₂ ^ 2 +
        ν ^ 2 * (∫ z, z ^ 2 ∂(h t)) +
        γ ^ 2 * (v₂ + m₂ ^ 2) * (∫ x, (x - μ) ^ 2 / (1 + x) ∂(f₁ t))) t := by
  intro m₁ m₂ v₁ v₂; have hp₁ := he₁ t ht; have hp₂ := he₂ t ht
  obtain ⟨_, _, hpf₁, hpf₂⟩ :=
    mass_const_of_isWeakBoltzmannSol hsol probReal_univ probReal_univ t ht
  obtain ⟨⟨_, _, _, _, hf₁_nn, hf₂_nn, _, _, hf₁_sq, hf₂_sq, he₁_sq, he₂_sq, hmean₁, hmean₂⟩,
    _⟩ := hsol t ht
  exact hasDerivAt_variance_raw hsol ht (boltzmann_prey_variance_rate_p_one hf₁_nn hf₂_nn hf₁_sq
      (integrable_id_of_integrable_sq hf₂_sq) hf₂_sq he₁_sq hmean₁ hν₁)
    (boltzmann_predator_variance_rate_p_one hf₁_nn hf₂_nn hf₁_sq hf₂_sq he₂_sq hmean₂ hν₂)
/-- Time derivative of the species variances along `IsWeakBoltzmannSol` at `p = 1 / 2`. -/
theorem hasDerivAt_variance_p_half_of_isWeakBoltzmannSol {s₀ α χ ν θ β γ μ σ₁ σ₂ : ℝ}
    {ν₁ ν₂ f₁ f₂ g h : ℝ → Measure ℝ} [IsProbabilityMeasure (f₁ 0)] [IsProbabilityMeasure (f₂ 0)]
    (hsol : IsWeakBoltzmannSol (1 / 2) s₀ α χ ν θ β γ μ ν₁ ν₂ f₁ f₂ g h)
    (he₁ : ∀ t ≥ 0, IsProbabilityMeasure (g t)) (he₂ : ∀ t ≥ 0, IsProbabilityMeasure (h t))
    (hν₁ : IsHollingNoise σ₁ ν₁) (hν₂ : IsHollingNoise σ₂ ν₂) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    let m₁ := ∫ x, x ∂(f₁ t); let m₂ := ∫ y, y ∂(f₂ t)
    let v₁ := ∫ x, (x - m₁) ^ 2 ∂(f₁ t); let v₂ := ∫ y, (y - m₂) ^ 2 ∂(f₂ t)
    HasDerivAt (fun s ↦ (∫ x, x ^ 2 ∂(f₁ s)) - (∫ x, x ∂(f₁ s)) ^ 2)
      (-2 * (β * m₂ + α * χ) * v₁ + σ₁ * m₁ * m₂ + α ^ 2 * χ ^ 2 * (v₁ + m₁ ^ 2) -
        2 * α ^ 2 * χ * (χ + 1) * m₁ ^ 2 + α ^ 2 * (∫ z, z ^ 2 ∂(g t)) +
        β ^ 2 * (v₁ + m₁ ^ 2) * (∫ y, y ^ 2 / (1 + y) ∂(f₂ t)) -
        σ₁ * m₂ * (∫ x in Set.Iio (s₀ / 2), x ∂(f₁ t))) t ∧
    HasDerivAt (fun s ↦ (∫ y, y ^ 2 ∂(f₂ s)) - (∫ y, y ∂(f₂ s)) ^ 2)
      (-2 * (γ * (μ - m₁) + ν * θ) * v₂ + σ₂ * m₁ * m₂ + ν ^ 2 * θ ^ 2 * (v₂ + m₂ ^ 2) -
        2 * ν ^ 2 * θ * (θ + 1) * m₂ ^ 2 + ν ^ 2 * (∫ z, z ^ 2 ∂(h t)) +
        γ ^ 2 * (v₂ + m₂ ^ 2) * (∫ x, (x - μ) ^ 2 / (1 + x) ∂(f₁ t)) -
        σ₂ * m₁ * (∫ y in Set.Iio (s₀ / 2), y ∂(f₂ t))) t := by
  intro m₁ m₂ v₁ v₂; have hp₁ := he₁ t ht; have hp₂ := he₂ t ht
  obtain ⟨_, _, hpf₁, hpf₂⟩ :=
    mass_const_of_isWeakBoltzmannSol hsol probReal_univ probReal_univ t ht
  obtain ⟨⟨_, _, _, _, hf₁_nn, hf₂_nn, _, _, hf₁_sq, hf₂_sq, he₁_sq, he₂_sq, hmean₁, hmean₂⟩,
    _⟩ := hsol t ht
  exact hasDerivAt_variance_raw hsol ht (boltzmann_prey_variance_rate_p_half hf₁_nn hf₂_nn hf₁_sq
      (integrable_id_of_integrable_sq hf₂_sq) hf₂_sq he₁_sq hmean₁ hν₁)
    (boltzmann_predator_variance_rate_p_half hf₁_nn hf₂_nn hf₁_sq hf₂_sq he₂_sq hmean₂ hν₂)
/-- Time-dependent weak solution of the competitive (logistic) Boltzmann system on `[0, ∞)`. -/
def IsWeakLogisticBoltzmannSol (s₀ α K χ ν θ β γ μ : ℝ)
    (ν₁ ν₂ f₁ f₂ e₁ e₂ : ℝ → Measure ℝ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), IsBoltzmannMomentClosure χ θ (f₁ t) (f₂ t) (e₁ t) (e₂ t) ∧
    ∀ φ : ℝ → ℝ, Continuous φ → (∃ C ≥ 0, ∀ x, |φ x| ≤ C * (1 + x ^ 2)) →
      HasDerivAt (fun s ↦ ∫ x, φ x ∂(f₁ s)) (weakIntraPreyCollOp s₀ α K ν₁ φ (f₁ t) +
        weakRedistOp α χ φ (f₁ t) (e₁ t) + weakPreyCollOp (1 / 2) s₀ β ν₁ φ (f₁ t) (f₂ t)) t ∧
      HasDerivAt (fun s ↦ ∫ y, φ y ∂(f₂ s)) (weakRedistOp ν θ φ (f₂ t) (e₂ t) +
        weakPredatorCollOp (1 / 2) s₀ γ μ ν₂ φ (f₁ t) (f₂ t)) t
theorem isWeakLogisticBoltzmannSol_def : IsWeakLogisticBoltzmannSol =
    fun s₀ α K χ ν θ β γ μ ν₁ ν₂ f₁ f₂ e₁ e₂ ↦
      ∀ t ∈ Set.Ici (0 : ℝ), IsBoltzmannMomentClosure χ θ (f₁ t) (f₂ t) (e₁ t) (e₂ t) ∧
        ∀ φ : ℝ → ℝ, Continuous φ → (∃ C ≥ 0, ∀ x, |φ x| ≤ C * (1 + x ^ 2)) →
          HasDerivAt (fun s ↦ ∫ x, φ x ∂(f₁ s)) (weakIntraPreyCollOp s₀ α K ν₁ φ (f₁ t) +
            weakRedistOp α χ φ (f₁ t) (e₁ t) + weakPreyCollOp (1 / 2) s₀ β ν₁ φ (f₁ t) (f₂ t)) t ∧
          HasDerivAt (fun s ↦ ∫ y, φ y ∂(f₂ s)) (weakRedistOp ν θ φ (f₂ t) (e₂ t) +
            weakPredatorCollOp (1 / 2) s₀ γ μ ν₂ φ (f₁ t) (f₂ t)) t := by rfl
@[simp, grind =] theorem isWeakLogisticBoltzmannSol_iff {s₀ α K χ ν θ β γ μ : ℝ}
    {ν₁ ν₂ f₁ f₂ e₁ e₂ : ℝ → Measure ℝ} :
    IsWeakLogisticBoltzmannSol s₀ α K χ ν θ β γ μ ν₁ ν₂ f₁ f₂ e₁ e₂ ↔
      ∀ t ∈ Set.Ici (0 : ℝ), IsBoltzmannMomentClosure χ θ (f₁ t) (f₂ t) (e₁ t) (e₂ t) ∧
        ∀ φ : ℝ → ℝ, Continuous φ → (∃ C ≥ 0, ∀ x, |φ x| ≤ C * (1 + x ^ 2)) →
          HasDerivAt (fun s ↦ ∫ x, φ x ∂(f₁ s)) (weakIntraPreyCollOp s₀ α K ν₁ φ (f₁ t) +
            weakRedistOp α χ φ (f₁ t) (e₁ t) + weakPreyCollOp (1 / 2) s₀ β ν₁ φ (f₁ t) (f₂ t)) t ∧
          HasDerivAt (fun s ↦ ∫ y, φ y ∂(f₂ s)) (weakRedistOp ν θ φ (f₂ t) (e₂ t) +
            weakPredatorCollOp (1 / 2) s₀ γ μ ν₂ φ (f₁ t) (f₂ t)) t := by rfl
/-- Conservation of total mass along `IsWeakLogisticBoltzmannSol`. -/
theorem mass_const_of_isWeakLogisticBoltzmannSol {s₀ α K χ ν θ β γ μ : ℝ}
    {ν₁ ν₂ f₁ f₂ e₁ e₂ : ℝ → Measure ℝ}
    (hsol : IsWeakLogisticBoltzmannSol s₀ α K χ ν θ β γ μ ν₁ ν₂ f₁ f₂ e₁ e₂)
    (hm₁₀ : (f₁ 0).real Set.univ = 1) (hm₂₀ : (f₂ 0).real Set.univ = 1) :
    ∀ t ≥ 0, (f₁ t).real Set.univ = 1 ∧ (f₂ t).real Set.univ = 1 ∧
      IsProbabilityMeasure (f₁ t) ∧ IsProbabilityMeasure (f₂ t) :=
  mass_const_core (fun t ht ↦ ⟨(hsol t ht).1.1, (hsol t ht).1.2.1⟩)
    (fun s hs ↦ by simpa [integral_const] using ((hsol s hs).2 _ continuous_const subq_const).1)
    (fun s hs ↦ by simpa [integral_const] using ((hsol s hs).2 _ continuous_const subq_const).2)
    hm₁₀ hm₂₀
/-- Macroscopic closure of `IsWeakLogisticBoltzmannSol` to `ODE.IsLogisticLotkaVolterraSol`. -/
theorem isLogisticLotkaVolterraSol_of_isWeakLogisticBoltzmannSol {s₀ α K χ ν θ β γ μ : ℝ}
    {ν₁ ν₂ f₁ f₂ g h : ℝ → Measure ℝ} [IsProbabilityMeasure (f₁ 0)] [IsProbabilityMeasure (f₂ 0)]
    (hsol : IsWeakLogisticBoltzmannSol s₀ α K χ ν θ β γ μ ν₁ ν₂ f₁ f₂ g h)
    (he₁ : ∀ t ≥ 0, IsProbabilityMeasure (g t)) (he₂ : ∀ t ≥ 0, IsProbabilityMeasure (h t))
    (hz₁ : IsZeroMeanNoise ν₁) (hz₂ : IsZeroMeanNoise ν₂) :
    ODE.IsLogisticLotkaVolterraSol α K β (γ * μ - ν) γ
      (fun t ↦ ∫ x, x ∂(f₁ t)) (fun t ↦ ∫ y, y ∂(f₂ t)) := by
  rw [ODE.isLogisticLotkaVolterraSol_iff]; intro t ht; have hp₁ := he₁ t ht; have hp₂ := he₂ t ht
  obtain ⟨_, _, hpf₁, hpf₂⟩ :=
    mass_const_of_isWeakLogisticBoltzmannSol hsol probReal_univ probReal_univ t ht
  obtain ⟨⟨_, _, _, _, hf₁_nn, hf₂_nn, _, _, hf₁_sq, hf₂_sq, he₁_sq, he₂_sq, hmean₁, hmean₂⟩,
    hderiv⟩ := hsol t ht; have hf₁_1 := integrable_id_of_integrable_sq hf₁_sq
  have he₂_1 := integrable_id_of_integrable_sq he₂_sq; obtain ⟨hd₁, hd₂⟩ :=
    hderiv id continuous_id subq_id
  exact ⟨hd₁.congr_deriv (by rw [weakIntraPreyCollOp_id hf₁_nn hz₁,
      weakRedistOp_id hf₁_1 (integrable_id_of_integrable_sq he₁_sq) hmean₁,
      weakPreyCollOp_id hf₂_nn hz₁, div_eq_mul_inv, div_eq_mul_inv]; ring),
    hd₂.congr_deriv (by rw [weakRedistOp_id (integrable_id_of_integrable_sq hf₂_sq) he₂_1 hmean₂,
      weakPredatorCollOp_id hf₁_nn hf₁_1 hz₂]; ring)⟩
/-! ### Non-vacuity and discrepancy witnesses on genuine Gamma probability distributions -/
private lemma gamma_unit_moments {a : ℝ} (ha : 0 < a) :
    let f := ProbabilityTheory.gammaMeasure a 1
    IsProbabilityMeasure f ∧ (∀ᵐ x ∂f, 0 ≤ x) ∧ Integrable (· ^ 2) f ∧ ∫ x, x ∂f = a :=
  ⟨ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha one_pos,
    (TauCeti.Probability.ae_pos_gammaMeasure a 1).mono fun _ hx ↦ hx.le,
    TauCeti.Probability.integrable_pow_gammaMeasure ha one_pos 2,
    by rw [TauCeti.Probability.integral_id_gammaMeasure ha one_pos, div_one]⟩
/-- Non-degenerate Gamma and Dirac laws inhabit `IsBoltzmannMomentClosure`. -/
theorem isBoltzmannMomentClosure_gammaMeasure_dirac {a₁ a₂ χ θ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hχ : -1 ≤ χ) (hθ : -1 ≤ θ) : IsBoltzmannMomentClosure χ θ
      (ProbabilityTheory.gammaMeasure a₁ 1) (ProbabilityTheory.gammaMeasure a₂ 1)
      (Measure.dirac ((χ + 1) * a₁)) (Measure.dirac ((θ + 1) * a₂)) := by
  obtain ⟨hp₁, hnn₁, hsq₁, hm₁⟩ := gamma_unit_moments ha₁
  obtain ⟨hp₂, hnn₂, hsq₂, hm₂⟩ := gamma_unit_moments ha₂
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, hnn₁, hnn₂,
    (ae_dirac_iff measurableSet_Ici).mpr (mul_nonneg (by linarith) ha₁.le),
    (ae_dirac_iff measurableSet_Ici).mpr (mul_nonneg (by linarith) ha₂.le), hsq₁, hsq₂,
    integrable_dirac eNorm_lt_top, integrable_dirac eNorm_lt_top,
    by rw [integral_dirac, hm₁], by rw [integral_dirac, hm₂]⟩
/-- Under Table 1 on `gammaMeasure 2 1`, the exact `p = 1` predator variance rate exceeds the
expression omitting `θ` in `-2 * ν ^ 2 * θ * (θ + 1) * m₂ ^ 2` by 8. -/
theorem boltzmann_p_one_predator_variance_discrepancy (s₀ : ℝ) :
    let f := ProbabilityTheory.gammaMeasure 2 1; let e₂ := Measure.dirac ((table1Theta + 1) * 2)
    let ν₂ := hollingNoiseMeasure table1Sigma2; let m := ∫ y, y ∂f; let v := ∫ y, (y - m) ^ 2 ∂f
    let exactRate := weakRedistOp table1Nu table1Theta (· ^ 2) f e₂ +
      weakPredatorCollOp 1 s₀ table1Gamma table1Mu ν₂ (· ^ 2) f f - 2 * m *
        (weakRedistOp table1Nu table1Theta id f e₂ +
          weakPredatorCollOp 1 s₀ table1Gamma table1Mu ν₂ id f f)
    let printedRate :=
      -(2 * table1Gamma * (table1Mu - m) - table1Sigma2 * m + 2 * table1Nu * table1Theta) * v +
        table1Sigma2 * m * m ^ 2 + table1Nu ^ 2 * table1Theta ^ 2 * (v + m ^ 2) -
        2 * table1Nu ^ 2 * (table1Theta + 1) * m ^ 2 + table1Nu ^ 2 * (∫ z, z ^ 2 ∂e₂) +
        table1Gamma ^ 2 * (v + m ^ 2) * (∫ x, (x - table1Mu) ^ 2 / (1 + x) ∂f)
    exactRate - printedRate = 8 ∧ exactRate ≠ printedRate := by
  intro f e₂ ν₂ m v ex pr; obtain ⟨hpg, hnn, hsq, hm⟩ := gamma_unit_moments two_pos
  have hex := boltzmann_predator_variance_rate_p_one (s₀ := s₀) (ν := table1Nu) (θ := table1Theta)
    (γ := table1Gamma) (μ := table1Mu) (σ₂ := table1Sigma2) (ν₂ := ν₂) hnn hnn hsq hsq
    (integrable_dirac eNorm_lt_top) (by rw [integral_dirac, hm])
    (isHollingNoise_hollingNoiseMeasure (by simp [table1Sigma2_eq]))
  have hd : ex - pr = 8 := by
    dsimp only [ex, pr, m, v, f, e₂] at hex ⊢; rw [hex, hm, table1Theta_eq, table1Nu_eq]; ring
  exact ⟨hd, fun _ ↦ by linarith⟩
private lemma setIntegral_Iio_id_gammaMeasure_one_one_pos {c : ℝ} (hc : 0 < c) :
    0 < ∫ x in Set.Iio c, x ∂(ProbabilityTheory.gammaMeasure 1 1) := by
  rw [← integral_indicator measurableSet_Iio,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi one_pos one_pos]
  refine lt_of_lt_of_eq (b := ∫ x in Set.Ioc 0 c, x * Real.exp (-x)) ?_ ?_
  · have hderiv : ∀ x ∈ Set.uIcc 0 c,
        HasDerivAt (fun u ↦ -(u + 1) * Real.exp (-u)) (x * Real.exp (-x)) x := fun x _ ↦
      (((hasDerivAt_id x).add_const (1 : ℝ)).neg.mul
        ((hasDerivAt_id x).neg.exp)).congr_deriv (by simp; ring)
    have hi := (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable
      (μ := volume) 0 c
    rw [← intervalIntegral.integral_of_le hc.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
    have hlt := mul_lt_mul_of_pos_right (by linarith [Real.add_one_lt_exp hc.ne'] :
      c + 1 < Real.exp c) (Real.exp_pos (-c))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hlt
    simp only [zero_add, neg_zero, Real.exp_zero, mul_one]; linarith
  · rw [integral_Ioc_eq_integral_Ioo, ← Set.Ioi_inter_Iio,
      ← setIntegral_indicator measurableSet_Iio]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      by_cases hxc : x ∈ Set.Iio c <;> simp [hxc, Real.Gamma_one, mul_comm]
/-- Under Table 1 on `gammaMeasure 1 1` at `s₀ = 1 / 2`, `0 < ∫ x in Set.Iio (s₀ / 2), x ∂f` and
the exact `p = 1 / 2` prey variance rate differs from `+ ∫ x in Set.Iio (s₀ / 2), x ∂f`. -/
theorem boltzmann_p_half_cutoff_discrepancy :
    let s₀ : ℝ := 1 / 2; let f := ProbabilityTheory.gammaMeasure 1 1
    let e₁ := Measure.dirac ((table1Chi + 1) * 1); let ν₁ := hollingNoiseMeasure table1Sigma1
    let m := ∫ x, x ∂f; let v := ∫ x, (x - m) ^ 2 ∂f
    let exactRate := weakRedistOp table1Alpha table1Chi (· ^ 2) f e₁ +
      weakPreyCollOp (1 / 2) s₀ table1Beta ν₁ (· ^ 2) f f - 2 * m *
        (weakRedistOp table1Alpha table1Chi id f e₁ +
          weakPreyCollOp (1 / 2) s₀ table1Beta ν₁ id f f)
    let printedRate :=
      -2 * (table1Beta * m + table1Alpha * table1Chi) * v + table1Sigma1 * m * m +
        table1Alpha ^ 2 * table1Chi ^ 2 * (v + m ^ 2) -
        2 * table1Alpha ^ 2 * table1Chi * (table1Chi + 1) * m ^ 2 +
        table1Alpha ^ 2 * (∫ z, z ^ 2 ∂e₁) +
        table1Beta ^ 2 * (v + m ^ 2) * (∫ y, y ^ 2 / (1 + y) ∂f) + (∫ x in Set.Iio (s₀ / 2), x ∂f)
    0 < (∫ x in Set.Iio (s₀ / 2), x ∂f) ∧ exactRate ≠ printedRate := by
  intro s₀ f e₁ ν₁ m v ex pr; obtain ⟨hpg, hnn, hsq, hm⟩ := gamma_unit_moments one_pos
  have hex := boltzmann_prey_variance_rate_p_half (s₀ := s₀) (α := table1Alpha) (χ := table1Chi)
    (β := table1Beta) (σ₁ := table1Sigma1) (ν₁ := ν₁) hnn hnn hsq
    (integrable_id_of_integrable_sq hsq) hsq (integrable_dirac eNorm_lt_top)
    (by rw [integral_dirac, hm]) (isHollingNoise_hollingNoiseMeasure (by simp [table1Sigma1_eq]))
  have hpos : 0 < ∫ x in Set.Iio (s₀ / 2), x ∂f :=
    setIntegral_Iio_id_gammaMeasure_one_one_pos (by dsimp [s₀]; norm_num)
  refine ⟨hpos, fun heq ↦ ?_⟩
  have hdiff : ex - pr = -(1 + table1Sigma1 * m) * ∫ x in Set.Iio (s₀ / 2), x ∂f := by
    dsimp only [ex, pr, m, v, f, e₁] at hex ⊢; rw [hex]; ring
  rw [heq, sub_self, show m = 1 from hm, table1Sigma1_eq] at hdiff; linarith
end Papers.arxiv_2502_04160
end
