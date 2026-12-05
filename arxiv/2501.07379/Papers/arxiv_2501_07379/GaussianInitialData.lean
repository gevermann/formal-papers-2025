module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2501_07379.Defs
public import Papers.arxiv_2501_07379.ReproductionMoments

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Gaussian Initial Trait Profiles and Hyperbolic Reproduction Estimates

This module formalizes exponential tail bounds, exact central-moment identities, and initial
concentration certificates for the Gaussian initial trait density `approxGaussianDens`, together
with weighted `L¹`/`L∞` estimates for `reproductionOp` with respect to hyperbolic cosine weights
`coshWeight`, for `arXiv:2501.07379` (*Eco-evolutionary dynamics of trait-structured, sexually
reproducing interacting populations with time-dependent birth and mortality rates*, by Manh Hong
Duong, Fabian Spill, and Blaine van Rensburg). All proofs hold under standard Lean axioms.

## Main results

* `approxGaussianDens_pos`, `continuous_approxGaussianDens`,
  `approxGaussianDens_eq_offspringKernel_sub`, `approxGaussianDens_le_mul_exp_neg_abs`,
  `integrable_abs_pow_mul_approxGaussianDens`, `integral_mul_approxGaussianDens`,
  `integral_even_pow_sub_mul_approxGaussianDens`, `integral_odd_pow_sub_mul_approxGaussianDens`,
  `integral_sq_sub_mul_approxGaussianDens`, `meanTrait_of_approxGaussianDens`,
  `centralMoment_even_of_approxGaussianDens`, `isInitiallyConcentrated_approxGaussianDens`:
  positivity, continuity, arbitrary-rate exponential tail decay, exact central moments, and
  initial concentration `(H4)` for Gaussian densities `N(z, ε²)`.
* `coshWeight`, `clampR`, `uClamped`, `kernelExpConst`: hyperbolic cosine weights, truncation
  onto `[0, R_w]`, clamped exponentially-weighted densities, and offspring kernel exponential
  envelope constant, together with weighted reproduction operator bounds
  `coshWeight_mul_abs_reproductionOp_sub_le`, `coshWeight_mul_reproductionOp_le`,
  `coshWeight_two_mul_reproductionOp_le`, and `integral_coshWeight_mul_reproductionOp_le`.
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

/-! ### 1. Gaussian Initial Trait Density Tail Bounds and Exact Central Moments -/

/-- For `0 < ε`, the Gaussian density `approxGaussianDens ε z` is strictly positive everywhere. -/
theorem approxGaussianDens_pos {ε : ℝ} (hε : 0 < ε) (z x : ℝ) :
    0 < approxGaussianDens ε z x := by
  rw [approxGaussianDens_eq_of_pos hε]
  positivity

/-- Continuity of `approxGaussianDens ε z` on `ℝ`. -/
@[fun_prop]
theorem continuous_approxGaussianDens (ε z : ℝ) : Continuous (approxGaussianDens ε z) := by
  have heq : approxGaussianDens ε z =
      fun x ↦ (Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ * Real.exp (-(x - z) ^ 2 / (2 * ε ^ 2)) := by
    ext x; exact approxGaussianDens_eq ε z x
  rw [heq]; fun_prop

/-- For `0 < ε`, `approxGaussianDens ε z x` coincides with `offspringKernel (√2 * ε) (x - z)`. -/
theorem approxGaussianDens_eq_offspringKernel_sub {ε : ℝ} (hε : 0 < ε) (z x : ℝ) :
    approxGaussianDens ε z x = offspringKernel (Real.sqrt 2 * ε) (x - z) := by
  rw [approxGaussianDens_eq_of_pos hε, offspringKernel_apply]
  have hsq : (Real.sqrt 2 * ε) ^ 2 = 2 * ε ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  have hpre : Real.sqrt 2 * ε * Real.sqrt Real.pi = ε * Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul zero_le_two Real.pi]; ring
  rw [hsq, hpre]

/-- Every Gaussian density `approxGaussianDens ε z` (`0 < ε`) satisfies any linear exponential
decay rate `exp (-β * |x|)` (`0 < β`). -/
theorem approxGaussianDens_le_mul_exp_neg_abs {ε : ℝ} (hε : 0 < ε) (z : ℝ)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C ≥ 0, ∀ x, approxGaussianDens ε z x ≤ C * Real.exp (-β * |x|) := by
  let C : ℝ := (ε * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (β * |z| + β ^ 2 * ε ^ 2 / 2)
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  rw [approxGaussianDens_eq_of_pos hε]; dsimp only [C]; rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hε2 : 0 < 2 * ε ^ 2 := by positivity
  have htri : |x| ≤ |x - z| + |z| := by simpa using abs_add_le (x - z) z
  have hsq : 0 ≤ (|x - z| - β * ε ^ 2) ^ 2 / (2 * ε ^ 2) := div_nonneg (sq_nonneg _) hε2.le
  have hexpand : (|x - z| - β * ε ^ 2) ^ 2 / (2 * ε ^ 2) =
      (x - z) ^ 2 / (2 * ε ^ 2) - β * |x - z| + β ^ 2 * ε ^ 2 / 2 := by
    have habs2 : |x - z| ^ 2 = (x - z) ^ 2 := sq_abs (x - z)
    field_simp [hε.ne']; nlinarith [habs2]
  have hneg : -(x - z) ^ 2 / (2 * ε ^ 2) = -((x - z) ^ 2 / (2 * ε ^ 2)) := neg_div _ _
  nlinarith

/-- Every polynomial moment of `approxGaussianDens ε z` is integrable when `0 < ε`. -/
theorem integrable_abs_pow_mul_approxGaussianDens {ε : ℝ} (hε : 0 < ε) (z : ℝ) (m : ℕ) :
    Integrable (fun x ↦ |x| ^ m * approxGaussianDens ε z x) := by
  obtain ⟨C, _, hC⟩ := approxGaussianDens_le_mul_exp_neg_abs hε z one_pos
  exact integrable_abs_pow_mul_of_exp_decay (continuous_approxGaussianDens ε z).aestronglyMeasurable
    (approxGaussianDens_nonneg ε z) one_pos hC m

/-- First moment of `approxGaussianDens ε z` (`0 < ε`) equals `z`. -/
theorem integral_mul_approxGaussianDens {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    (∫ x, x * approxGaussianDens ε z x) = z := by
  have hs2 : 0 < Real.sqrt 2 * ε := by positivity
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun u : ℝ ↦ (u + z) * offspringKernel (Real.sqrt 2 * ε) u) z
  have hlhs : (∫ x, (x - z + z) * offspringKernel (Real.sqrt 2 * ε) (x - z)) =
      ∫ x, x * approxGaussianDens ε z x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [sub_add_cancel, approxGaussianDens_eq_offspringKernel_sub hε z x])
  rw [hlhs] at hshift; rw [hshift]
  have hsplit : (fun u : ℝ ↦ (u + z) * offspringKernel (Real.sqrt 2 * ε) u) =
      fun u ↦ u ^ (2 * 0 + 1) * offspringKernel (Real.sqrt 2 * ε) u +
        z * offspringKernel (Real.sqrt 2 * ε) u := by ext u; ring
  rw [hsplit, integral_add (integrable_pow_mul_offspringKernel _ 1)
    ((integrable_offspringKernel _).const_mul z),
    integral_odd_pow_mul_offspringKernel _ 0, integral_const_mul,
    integral_offspringKernel_eq_one hs2]
  ring

/-- Exact `2k`-th central moment of `approxGaussianDens ε z` (`0 < ε`). -/
theorem integral_even_pow_sub_mul_approxGaussianDens {ε : ℝ} (hε : 0 < ε) (z : ℝ) (k : ℕ) :
    (∫ x, (x - z) ^ (2 * k) * approxGaussianDens ε z x) =
      (2 : ℝ) ^ k * gaussianEvenMoment k * ε ^ (2 * k) := by
  have hs2 : 0 < Real.sqrt 2 * ε := by positivity
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun u : ℝ ↦ u ^ (2 * k) * offspringKernel (Real.sqrt 2 * ε) u) z
  have hlhs : (∫ x, (x - z) ^ (2 * k) * offspringKernel (Real.sqrt 2 * ε) (x - z)) =
      ∫ x, (x - z) ^ (2 * k) * approxGaussianDens ε z x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [approxGaussianDens_eq_offspringKernel_sub hε z x])
  rw [hlhs] at hshift
  rw [hshift, integral_even_pow_mul_offspringKernel hs2 k, mul_pow, pow_mul (Real.sqrt 2) 2 k,
    Real.sq_sqrt zero_le_two]
  ring

/-- Odd central moments of `approxGaussianDens ε z` (`0 < ε`) vanish by symmetry. -/
theorem integral_odd_pow_sub_mul_approxGaussianDens {ε : ℝ} (hε : 0 < ε) (z : ℝ) (k : ℕ) :
    (∫ x, (x - z) ^ (2 * k + 1) * approxGaussianDens ε z x) = 0 := by
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun u : ℝ ↦ u ^ (2 * k + 1) * offspringKernel (Real.sqrt 2 * ε) u) z
  have hlhs : (∫ x, (x - z) ^ (2 * k + 1) * offspringKernel (Real.sqrt 2 * ε) (x - z)) =
      ∫ x, (x - z) ^ (2 * k + 1) * approxGaussianDens ε z x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [approxGaussianDens_eq_offspringKernel_sub hε z x])
  rw [hlhs] at hshift; rw [hshift, integral_odd_pow_mul_offspringKernel]

/-- Exact variance `ε ^ 2` of `approxGaussianDens ε z` (`0 < ε`). -/
theorem integral_sq_sub_mul_approxGaussianDens {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    (∫ x, (x - z) ^ 2 * approxGaussianDens ε z x) = ε ^ 2 := by
  have h := integral_even_pow_sub_mul_approxGaussianDens hε z 1
  rw [gaussianEvenMoment_one] at h; linarith

/-- Mean trait of any distribution `q` coinciding at time `t` with `approxGaussianDens ε z`
(`0 < ε`) equals `z`. -/
theorem meanTrait_of_approxGaussianDens {ε z t : ℝ} (hε : 0 < ε) {q : ℝ → ℝ → ℝ}
    (hq : ∀ x, q x t = approxGaussianDens ε z x) :
    meanTrait q t = z := by
  rw [meanTrait_apply]
  have heq : (fun x ↦ x * q x t) = fun x ↦ x * approxGaussianDens ε z x := by ext x; rw [hq x]
  rw [heq, integral_mul_approxGaussianDens hε z]

/-- Even central moments of any distribution `q` coinciding at time `t` with
`approxGaussianDens ε z` (`0 < ε`). -/
theorem centralMoment_even_of_approxGaussianDens {ε z t : ℝ} (hε : 0 < ε) {q : ℝ → ℝ → ℝ}
    (hq : ∀ x, q x t = approxGaussianDens ε z x) (k : ℕ) :
    centralMoment q (2 * k) t = (2 : ℝ) ^ k * gaussianEvenMoment k * ε ^ (2 * k) := by
  rw [centralMoment_apply, meanTrait_of_approxGaussianDens hε hq]
  have heq : (fun x ↦ (x - z) ^ (2 * k) * q x t) =
      fun x ↦ (x - z) ^ (2 * k) * approxGaussianDens ε z x := by ext x; rw [hq x]
  rw [heq, integral_even_pow_sub_mul_approxGaussianDens hε z k]

/-- If `n(x, 0) = ρ₀ * approxGaussianDens ε z₀ x` with `0 < ρ₀` and `0 < ε`, then the initial
normalized trait density `traitDist n · 0` equals `approxGaussianDens ε z₀`. -/
theorem traitDist_eq_approxGaussianDens_of_mul {ε ρ₀ z₀ : ℝ} (hε : 0 < ε) (hρ₀ : 0 < ρ₀)
    {n : ℝ → ℝ → ℝ} (hn0 : ∀ x, n x 0 = ρ₀ * approxGaussianDens ε z₀ x) (x : ℝ) :
    traitDist n x 0 = approxGaussianDens ε z₀ x := by
  have hpop : popSize n 0 = ρ₀ := by
    rw [popSize_apply]
    have heq : (fun y ↦ n y 0) = fun y ↦ ρ₀ * approxGaussianDens ε z₀ y := by
      ext y; exact hn0 y
    rw [heq, integral_const_mul, integral_approxGaussianDens_eq_one hε z₀, mul_one]
  rw [traitDist_apply, hn0 x, hpop, mul_div_cancel_left₀ _ hρ₀.ne']

/-- Any initial trait profile matching `approxGaussianDens ε z₀` with `z₀ ∈ (-L, L)` satisfies
the initial concentration hypothesis `IsInitiallyConcentrated` with `β₀ = 1` and
`C₁ = 2 ^ k₀ * gaussianEvenMoment k₀`. -/
theorem isInitiallyConcentrated_approxGaussianDens {ε L r_L η : ℝ} {p k₀ : ℕ}
    {m : ℝ → ℝ → ℝ} {n : ℝ → ℝ → ℝ} {z₀ : ℝ}
    (hε : 0 < ε) (hp : p + 4 ≤ 2 * k₀) (hη : 0 < η)
    (hz₀ : z₀ ∈ Set.Ioo (-L) L)
    (hm : ∀ t ≥ 0, ∀ x ∈ Set.Icc (-L) L, m x t ≤ r_L * (1 - 2 / (4 : ℝ) ^ k₀) - η)
    (hn : ∀ x, traitDist n x 0 = approxGaussianDens ε z₀ x) :
    ∃ C₂ ≥ 0, IsInitiallyConcentrated ε L r_L η
      ((2 : ℝ) ^ k₀ * gaussianEvenMoment k₀) C₂ 1 p k₀ m (traitDist n) := by
  obtain ⟨C₂, hC₂, htail⟩ := approxGaussianDens_le_mul_exp_neg_abs hε z₀ one_pos
  refine ⟨C₂, hC₂, ?_⟩
  rw [isInitiallyConcentrated_iff]
  refine ⟨hp, hη, mul_nonneg (by positivity) (gaussianEvenMoment_nonneg k₀), hC₂, one_pos,
    ?_, ?_, hm, fun x ↦ ?_⟩
  · rw [meanTrait_of_approxGaussianDens hε hn]
    exact hz₀
  · rw [centralMoment_even_of_approxGaussianDens hε hn k₀]
  · rw [hn x]
    exact htail x

/-! ### 2. Hyperbolic Weights and Weighted Reproduction Operator Estimates -/

/-- Symmetric hyperbolic cosine weight `cosh(γ x) = (e^{γ x} + e^{-γ x}) / 2`. -/
noncomputable def coshWeight (γ x : ℝ) : ℝ :=
  (Real.exp (γ * x) + Real.exp (-(γ * x))) / 2

/-- Unapplied definitional equality for `coshWeight`. -/
theorem coshWeight_def :
    coshWeight = fun γ x ↦ (Real.exp (γ * x) + Real.exp (-(γ * x))) / 2 := by
  rfl

/-- Pointwise evaluation of `coshWeight`. -/
@[simp]
theorem coshWeight_apply (γ x : ℝ) :
    coshWeight γ x = (Real.exp (γ * x) + Real.exp (-(γ * x))) / 2 := by
  rfl

/-- Continuity of `coshWeight γ` on `ℝ`. -/
@[fun_prop]
theorem continuous_coshWeight (γ : ℝ) : Continuous (coshWeight γ) := by
  rw [coshWeight_def]; fun_prop

/-- `coshWeight γ x` is everywhere at least `1`. -/
theorem one_le_coshWeight (γ x : ℝ) : 1 ≤ coshWeight γ x := by
  rw [coshWeight_apply]
  have hprod : Real.exp (γ * x / 2) * Real.exp (-(γ * x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : Real.exp (γ * x / 2) ^ 2 = Real.exp (γ * x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(γ * x / 2)) ^ 2 = Real.exp (-(γ * x)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  nlinarith [sq_nonneg (Real.exp (γ * x / 2) - Real.exp (-(γ * x / 2)))]

/-- Strict positivity of `coshWeight γ x`. -/
theorem coshWeight_pos (γ x : ℝ) : 0 < coshWeight γ x :=
  lt_of_lt_of_le one_pos (one_le_coshWeight γ x)

/-- Continuity of the reciprocal weight `(coshWeight γ x)⁻¹`. -/
@[fun_prop]
theorem continuous_inv_coshWeight (γ : ℝ) : Continuous (fun x ↦ (coshWeight γ x)⁻¹) :=
  (continuous_coshWeight γ).inv₀ fun x ↦ (coshWeight_pos γ x).ne'

/-- Upper bound `coshWeight γ x ≤ exp (γ * |x|)` for `0 ≤ γ`. -/
theorem coshWeight_le_exp_abs {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) :
    coshWeight γ x ≤ Real.exp (γ * |x|) := by
  rw [coshWeight_apply]
  have h1 : Real.exp (γ * x) ≤ Real.exp (γ * |x|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self x) hγ)
  have h2 : Real.exp (-(γ * x)) ≤ Real.exp (γ * |x|) := by
    rw [← mul_neg]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs x) hγ)
  linarith

/-- Exponential lower bound `exp (γ * |x|) ≤ 2 * coshWeight γ x`. -/
theorem exp_abs_le_two_mul_coshWeight (γ x : ℝ) :
    Real.exp (γ * |x|) ≤ 2 * coshWeight γ x := by
  rw [coshWeight_apply]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(γ * x))]
  · rw [abs_of_nonpos hx, mul_neg]; linarith [Real.exp_pos (γ * x)]

/-- Exponential decay bound `(coshWeight γ x)⁻¹ ≤ 2 * exp (-γ * |x|)`. -/
theorem inv_coshWeight_le (γ x : ℝ) :
    (coshWeight γ x)⁻¹ ≤ 2 * Real.exp (-γ * |x|) := by
  rw [inv_le_iff_one_le_mul₀ (coshWeight_pos γ x)]
  have hmul := mul_le_mul_of_nonneg_left (exp_abs_le_two_mul_coshWeight γ x)
    (Real.exp_nonneg (-γ * |x|))
  have h1 : Real.exp (-γ * |x|) * Real.exp (γ * |x|) = 1 := by
    rw [← Real.exp_add, show -γ * |x| + γ * |x| = 0 by ring, Real.exp_zero]
  nlinarith

/-- Nonexpansiveness of `max c ·` on `ℝ`. -/
theorem abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb, sub_self] <;>
    constructor <;>
    linarith [neg_abs_le (a - b), le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]

/-- Nonexpansiveness of `min · c` on `ℝ`. -/
theorem abs_min_sub_min_le (c a b : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb, sub_self] <;>
    constructor <;>
    linarith [neg_abs_le (a - b), le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]

/-- Pointwise clamping of a real number onto `[0, R_w]` (`0 ≤ R_w`). -/
noncomputable def clampR (R_w a : ℝ) : ℝ := max 0 (min a R_w)

/-- Unapplied definitional equality for `clampR`. -/
theorem clampR_def : clampR = fun R_w a ↦ max 0 (min a R_w) := by
  rfl

/-- Pointwise evaluation of `clampR`. -/
@[simp]
theorem clampR_apply (R_w a : ℝ) : clampR R_w a = max 0 (min a R_w) := by
  rfl

/-- Continuity of `clampR R_w` on `ℝ`. -/
@[fun_prop]
theorem continuous_clampR (R_w : ℝ) : Continuous (clampR R_w) := by
  rw [clampR_def]; fun_prop

/-- Nonnegativity of `clampR R_w a`. -/
theorem clampR_nonneg (R_w a : ℝ) : 0 ≤ clampR R_w a := by
  rw [clampR_apply]; exact le_max_left 0 _

/-- Upper bound `clampR R_w a ≤ R_w` when `0 ≤ R_w`. -/
theorem clampR_le {R_w : ℝ} (hR : 0 ≤ R_w) (a : ℝ) : clampR R_w a ≤ R_w := by
  rw [clampR_apply]; exact max_le hR (min_le_right a R_w)

/-- `clampR R_w a = a` whenever `0 ≤ a ≤ R_w`. -/
theorem clampR_eq_self {R_w a : ℝ} (ha0 : 0 ≤ a) (haR : a ≤ R_w) : clampR R_w a = a := by
  simp [clampR_apply, min_eq_left haR, max_eq_right ha0]

/-- Lipschitz bound `|clampR R_w a - clampR R_w b| ≤ |a - b|`. -/
theorem abs_clampR_sub_le (R_w a b : ℝ) : |clampR R_w a - clampR R_w b| ≤ |a - b| := by
  rw [clampR_apply, clampR_apply]
  exact (abs_max_sub_max_le 0 _ _).trans (abs_min_sub_min_le R_w a b)

/-- Clamped nonnegative exponentially-weighted density `(coshWeight γ x)⁻¹ * clampR R_w (v x)`. -/
noncomputable def uClamped (γ R_w : ℝ) (v : ℝ →ᵇ ℝ) (x : ℝ) : ℝ :=
  (coshWeight γ x)⁻¹ * clampR R_w (v x)

/-- Unapplied definitional equality for `uClamped`. -/
theorem uClamped_def :
    uClamped = fun γ R_w v x ↦ (coshWeight γ x)⁻¹ * clampR R_w (v x) := by
  rfl

/-- Pointwise evaluation of `uClamped`. -/
@[simp]
theorem uClamped_apply (γ R_w : ℝ) (v : ℝ →ᵇ ℝ) (x : ℝ) :
    uClamped γ R_w v x = (coshWeight γ x)⁻¹ * clampR R_w (v x) := by
  rfl

/-- Nonnegativity of `uClamped`. -/
theorem uClamped_nonneg (γ R_w : ℝ) (v : ℝ →ᵇ ℝ) (x : ℝ) : 0 ≤ uClamped γ R_w v x := by
  rw [uClamped_apply]
  exact mul_nonneg (inv_nonneg.mpr (coshWeight_pos γ x).le) (clampR_nonneg R_w (v x))

/-- Exponential decay bound for `uClamped`. -/
theorem uClamped_le (γ : ℝ) {R_w : ℝ} (hR : 0 ≤ R_w) (v : ℝ →ᵇ ℝ) (x : ℝ) :
    uClamped γ R_w v x ≤ 2 * R_w * Real.exp (-γ * |x|) := by
  rw [uClamped_apply]
  calc (coshWeight γ x)⁻¹ * clampR R_w (v x) ≤ (2 * Real.exp (-γ * |x|)) * R_w :=
        mul_le_mul (inv_coshWeight_le γ x) (clampR_le hR (v x))
          (clampR_nonneg R_w (v x)) (by positivity)
    _ = 2 * R_w * Real.exp (-γ * |x|) := by ring

/-- Continuity of `uClamped γ R_w v` on `ℝ`. -/
@[fun_prop]
theorem continuous_uClamped (γ R_w : ℝ) (v : ℝ →ᵇ ℝ) : Continuous (uClamped γ R_w v) := by
  rw [uClamped_def]
  exact (continuous_inv_coshWeight γ).mul ((continuous_clampR R_w).comp v.continuous)

/-- Integrability of `uClamped γ R_w v` when `0 < γ` and `0 ≤ R_w`. -/
theorem integrable_uClamped {γ R_w : ℝ} (hγ : 0 < γ) (hR : 0 ≤ R_w) (v : ℝ →ᵇ ℝ) :
    Integrable (uClamped γ R_w v) := by
  refine ((TauCeti.integrable_exp_neg_mul_abs hγ).const_mul (2 * R_w)).mono'
    (continuous_uClamped γ R_w v).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (uClamped_nonneg γ R_w v x)]
  simpa [neg_mul] using uClamped_le γ hR v x

/-- Pointwise Lipschitz bound for `uClamped` with respect to `‖v₁ - v₂‖`. -/
theorem abs_uClamped_sub_le (γ R_w : ℝ) (v₁ v₂ : ℝ →ᵇ ℝ) (x : ℝ) :
    |uClamped γ R_w v₁ x - uClamped γ R_w v₂ x| ≤ 2 * ‖v₁ - v₂‖ * Real.exp (-γ * |x|) := by
  rw [uClamped_apply, uClamped_apply, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr (coshWeight_pos γ x))]
  have hv : |clampR R_w (v₁ x) - clampR R_w (v₂ x)| ≤ ‖v₁ - v₂‖ :=
    (abs_clampR_sub_le R_w (v₁ x) (v₂ x)).trans
      (BoundedContinuousFunction.norm_coe_le_norm (v₁ - v₂) x)
  calc (coshWeight γ x)⁻¹ * |clampR R_w (v₁ x) - clampR R_w (v₂ x)|
        ≤ (2 * Real.exp (-γ * |x|)) * ‖v₁ - v₂‖ :=
        mul_le_mul (inv_coshWeight_le γ x) hv (abs_nonneg _) (by positivity)
    _ = 2 * ‖v₁ - v₂‖ * Real.exp (-γ * |x|) := by ring

/-- `L¹` mass bound `∫ x, uClamped γ R_w v x ≤ 4 * R_w / γ`. -/
theorem integral_uClamped_le {γ R_w : ℝ} (hγ : 0 < γ) (hR : 0 ≤ R_w) (v : ℝ →ᵇ ℝ) :
    ∫ x, uClamped γ R_w v x ≤ 4 * R_w / γ := by
  calc ∫ x, uClamped γ R_w v x ≤ ∫ x, 2 * R_w * Real.exp (-(γ * |x|)) :=
        integral_mono (integrable_uClamped hγ hR v)
          ((TauCeti.integrable_exp_neg_mul_abs hγ).const_mul _) fun x ↦ by
          simpa [neg_mul] using uClamped_le γ hR v x
    _ = 4 * R_w / γ := by rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs hγ]; ring

/-- `L¹` Lipschitz bound for `uClamped` with respect to `‖v₁ - v₂‖`. -/
theorem integral_abs_uClamped_sub_le {γ R_w : ℝ} (hγ : 0 < γ) (hR : 0 ≤ R_w)
    (v₁ v₂ : ℝ →ᵇ ℝ) :
    ∫ x, |uClamped γ R_w v₁ x - uClamped γ R_w v₂ x| ≤ (4 / γ) * ‖v₁ - v₂‖ := by
  calc ∫ x, |uClamped γ R_w v₁ x - uClamped γ R_w v₂ x|
        ≤ ∫ x, 2 * ‖v₁ - v₂‖ * Real.exp (-(γ * |x|)) :=
        integral_mono (((integrable_uClamped hγ hR v₁).sub (integrable_uClamped hγ hR v₂)).abs)
          ((TauCeti.integrable_exp_neg_mul_abs hγ).const_mul _) fun x ↦ by
          simpa [neg_mul] using abs_uClamped_sub_le γ R_w v₁ v₂ x
    _ = (4 / γ) * ‖v₁ - v₂‖ := by
        rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs hγ]; ring

/-- Exponential envelope constant `(ε * √π)⁻¹ * exp (γ ^ 2 * ε ^ 2 / 4)` for
`offspringKernel ε z * exp (γ * |z|)`. -/
noncomputable def kernelExpConst (ε γ : ℝ) : ℝ :=
  (ε * Real.sqrt Real.pi)⁻¹ * Real.exp (γ ^ 2 * ε ^ 2 / 4)

/-- Unapplied definitional equality for `kernelExpConst`. -/
theorem kernelExpConst_def :
    kernelExpConst = fun ε γ ↦ (ε * Real.sqrt Real.pi)⁻¹ * Real.exp (γ ^ 2 * ε ^ 2 / 4) := by
  rfl

/-- Pointwise evaluation of `kernelExpConst`. -/
@[simp]
theorem kernelExpConst_apply (ε γ : ℝ) :
    kernelExpConst ε γ = (ε * Real.sqrt Real.pi)⁻¹ * Real.exp (γ ^ 2 * ε ^ 2 / 4) := by
  rfl

/-- Positivity of `kernelExpConst ε γ` when `0 < ε`. -/
theorem kernelExpConst_pos {ε : ℝ} (hε : 0 < ε) (γ : ℝ) : 0 < kernelExpConst ε γ := by
  rw [kernelExpConst_apply]; positivity

/-- Exponential decay envelope `offspringKernel ε z ≤ kernelExpConst ε γ * exp (-γ * |z|)`. -/
theorem offspringKernel_le_kernelExpConst_mul_exp {ε : ℝ} (hε : 0 < ε) (γ z : ℝ) :
    offspringKernel ε z ≤ kernelExpConst ε γ * Real.exp (-γ * |z|) := by
  rw [offspringKernel_apply, kernelExpConst_apply, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : 0 ≤ (|z| / ε - γ * ε / 2) ^ 2 := sq_nonneg _
  have hexpand : (|z| / ε - γ * ε / 2) ^ 2 = z ^ 2 / ε ^ 2 - γ * |z| + γ ^ 2 * ε ^ 2 / 4 := by
    have hz2 : |z| ^ 2 = z ^ 2 := sq_abs z
    field_simp [hε.ne']; nlinarith [hz2]
  have hneg : -(z ^ 2) / ε ^ 2 = -(z ^ 2 / ε ^ 2) := neg_div _ _
  linarith

/-- Integrability of `exp (α * |z|) * offspringKernel ε z` for any `α : ℝ` when `0 < ε`. -/
theorem integrable_exp_abs_mul_offspringKernel {ε : ℝ} (hε : 0 < ε) (α : ℝ) :
    Integrable (fun z ↦ Real.exp (α * |z|) * offspringKernel ε z) := by
  let γ := |α| + 1
  have hKpos := kernelExpConst_pos hε γ
  refine ((TauCeti.integrable_exp_neg_mul_abs one_pos).const_mul (kernelExpConst ε γ)).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (continuous_offspringKernel ε)).aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (offspringKernel_nonneg hε z))]
  calc Real.exp (α * |z|) * offspringKernel ε z
        ≤ Real.exp (α * |z|) * (kernelExpConst ε γ * Real.exp (-γ * |z|)) :=
        mul_le_mul_of_nonneg_left (offspringKernel_le_kernelExpConst_mul_exp hε γ z)
          (Real.exp_nonneg _)
    _ = kernelExpConst ε γ * Real.exp (α * |z| + -γ * |z|) := by
        rw [mul_left_comm, ← Real.exp_add]
    _ ≤ kernelExpConst ε γ * Real.exp (-(1 * |z|)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hKpos.le
        have hle : α ≤ |α| := le_abs_self α
        have hz : 0 ≤ |z| := abs_nonneg z
        have hγ : γ = |α| + 1 := rfl
        rw [hγ]; nlinarith

private lemma integrable_offspringKernel_prod {ε : ℝ} (hε : 0 < ε) {g : ℝ × ℝ → ℝ}
    (hg : Integrable g (volume.prod volume)) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ offspringKernel ε (x - (p.1 + p.2) / 2) * g p)
      (volume.prod volume) := by
  refine (hg.norm.const_mul (ε * Real.sqrt Real.pi)⁻¹).mono'
    ((((continuous_offspringKernel ε).comp
      (continuous_const.sub
        ((continuous_fst.add continuous_snd).div_const 2))).aestronglyMeasurable).mul
      hg.aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
  change ‖offspringKernel ε (x - (p.1 + p.2) / 2) * g p‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (offspringKernel_nonneg hε _)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [offspringKernel_apply]
  have hexp1 : Real.exp (-((x - (p.1 + p.2) / 2) ^ 2) / ε ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg ε))
  simpa using mul_le_mul_of_nonneg_left hexp1 (by positivity : 0 ≤ (ε * Real.sqrt Real.pi)⁻¹)

private lemma reproductionOp_eq_integral_prod {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq : Integrable q) (x : ℝ) :
    reproductionOp ε q x =
      ∫ p : ℝ × ℝ, offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2)
        ∂(volume.prod volume) := by
  rw [reproductionOp_apply,
    integral_prod _ (integrable_offspringKernel_prod hε (hq.mul_prod hq) x)]

/-- Weighted quadratic Lipschitz bound for `reproductionOp ε` in the `coshWeight γ` supremum
norm. -/
theorem coshWeight_mul_abs_reproductionOp_sub_le {ε γ B D : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hB : 0 ≤ B) (hD : 0 ≤ D) {q₁ q₂ : ℝ → ℝ}
    (hq₁_int : Integrable q₁) (hq₂_int : Integrable q₂)
    (hq₁_le : ∀ y, |q₁ y| ≤ 2 * B * Real.exp (-γ * |y|))
    (hq₂_le : ∀ y, |q₂ y| ≤ 2 * B * Real.exp (-γ * |y|))
    (hdiff : ∀ y, |q₁ y - q₂ y| ≤ 2 * D * Real.exp (-γ * |y|)) (x : ℝ) :
    coshWeight γ x * |reproductionOp ε q₁ x - reproductionOp ε q₂ x| ≤
      (128 * kernelExpConst ε γ / γ ^ 2) * B * D := by
  have hKpos := kernelExpConst_pos hε γ
  have hhalf : 0 < γ / 2 := half_pos hγ
  have hexp_int : Integrable (fun y : ℝ ↦ Real.exp (-(γ / 2 * |y|))) :=
    TauCeti.integrable_exp_neg_mul_abs hhalf
  have hexp_val : ∫ y : ℝ, Real.exp (-(γ / 2 * |y|)) = 4 / γ := by
    rw [TauCeti.integral_exp_neg_mul_abs hhalf]; field_simp [hγ.ne']; ring
  have hp1 := integrable_offspringKernel_prod hε (hq₁_int.mul_prod hq₁_int) x
  have hp2 := integrable_offspringKernel_prod hε (hq₂_int.mul_prod hq₂_int) x
  rw [reproductionOp_eq_integral_prod hε hq₁_int x, reproductionOp_eq_integral_prod hε hq₂_int x,
    ← integral_sub hp1 hp2, ← abs_of_pos (coshWeight_pos γ x), ← abs_mul, ← integral_const_mul]
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      (8 * B * D * kernelExpConst ε γ) *
        (Real.exp (-(γ / 2 * |p.1|)) * Real.exp (-(γ / 2 * |p.2|)))) (volume.prod volume) :=
    (hexp_int.mul_prod hexp_int).const_mul _
  have hint_lhs : Integrable (fun p : ℝ × ℝ ↦
      |coshWeight γ x * (offspringKernel ε (x - (p.1 + p.2) / 2) * (q₁ p.1 * q₁ p.2) -
        offspringKernel ε (x - (p.1 + p.2) / 2) * (q₂ p.1 * q₂ p.2))|) (volume.prod volume) :=
    ((hp1.sub hp2).const_mul (coshWeight γ x)).abs
  calc |∫ p : ℝ × ℝ, coshWeight γ x *
          (offspringKernel ε (x - (p.1 + p.2) / 2) * (q₁ p.1 * q₁ p.2) -
            offspringKernel ε (x - (p.1 + p.2) / 2) * (q₂ p.1 * q₂ p.2)) ∂(volume.prod volume)|
        ≤ ∫ p : ℝ × ℝ, |coshWeight γ x *
            (offspringKernel ε (x - (p.1 + p.2) / 2) * (q₁ p.1 * q₁ p.2) -
              offspringKernel ε (x - (p.1 + p.2) / 2) * (q₂ p.1 * q₂ p.2))|
            ∂(volume.prod volume) := abs_integral_le_integral_abs
    _ ≤ ∫ p : ℝ × ℝ, (8 * B * D * kernelExpConst ε γ) *
          (Real.exp (-(γ / 2 * |p.1|)) * Real.exp (-(γ / 2 * |p.2|))) ∂(volume.prod volume) := by
        refine integral_mono hint_lhs hdom fun p ↦ ?_
        dsimp only
        let z := x - (p.1 + p.2) / 2
        rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (coshWeight_pos γ x),
          abs_of_nonneg (offspringKernel_nonneg hε z)]
        have hx_le : |x| ≤ |z| + |p.1| / 2 + |p.2| / 2 := by
          have h1 : x = z + (p.1 + p.2) / 2 := by dsimp [z]; ring
          have h2 : |(p.1 + p.2) / 2| ≤ |p.1| / 2 + |p.2| / 2 := by
            rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), ← add_div]
            exact div_le_div_of_nonneg_right (abs_add_le p.1 p.2) zero_le_two
          exact (congrArg abs h1).le.trans ((abs_add_le _ _).trans (by linarith))
        have hqq : |q₁ p.1 * q₁ p.2 - q₂ p.1 * q₂ p.2| ≤
            8 * B * D * (Real.exp (-γ * |p.1|) * Real.exp (-γ * |p.2|)) := by
          rw [show q₁ p.1 * q₁ p.2 - q₂ p.1 * q₂ p.2 =
            (q₁ p.1 - q₂ p.1) * q₁ p.2 + q₂ p.1 * (q₁ p.2 - q₂ p.2) by ring]
          calc |(q₁ p.1 - q₂ p.1) * q₁ p.2 + q₂ p.1 * (q₁ p.2 - q₂ p.2)|
                ≤ |q₁ p.1 - q₂ p.1| * |q₁ p.2| + |q₂ p.1| * |q₁ p.2 - q₂ p.2| :=
                  (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
            _ ≤ (2 * D * Real.exp (-γ * |p.1|)) * (2 * B * Real.exp (-γ * |p.2|)) +
                  (2 * B * Real.exp (-γ * |p.1|)) * (2 * D * Real.exp (-γ * |p.2|)) :=
                add_le_add (mul_le_mul (hdiff p.1) (hq₁_le p.2) (abs_nonneg _) (by positivity))
                  (mul_le_mul (hq₂_le p.1) (hdiff p.2) (abs_nonneg _) (by positivity))
            _ = 8 * B * D * (Real.exp (-γ * |p.1|) * Real.exp (-γ * |p.2|)) := by ring
        have hexp_prod : Real.exp (γ * |x|) * Real.exp (-γ * |z|) *
            (Real.exp (-γ * |p.1|) * Real.exp (-γ * |p.2|)) ≤
            Real.exp (-(γ / 2 * |p.1|)) * Real.exp (-(γ / 2 * |p.2|)) := by
          simp_rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        have hK_nn : 0 ≤ 8 * B * D * kernelExpConst ε γ :=
          mul_nonneg (mul_nonneg (by positivity) hD) hKpos.le
        calc coshWeight γ x * (offspringKernel ε z * |q₁ p.1 * q₁ p.2 - q₂ p.1 * q₂ p.2|)
              ≤ Real.exp (γ * |x|) * ((kernelExpConst ε γ * Real.exp (-γ * |z|)) *
                  (8 * B * D * (Real.exp (-γ * |p.1|) * Real.exp (-γ * |p.2|)))) :=
                mul_le_mul (coshWeight_le_exp_abs hγ.le x)
                  (mul_le_mul (offspringKernel_le_kernelExpConst_mul_exp hε γ z) hqq
                    (abs_nonneg _) (mul_nonneg hKpos.le (Real.exp_nonneg _)))
                  (mul_nonneg (offspringKernel_nonneg hε z) (abs_nonneg _)) (Real.exp_nonneg _)
          _ = (8 * B * D * kernelExpConst ε γ) * (Real.exp (γ * |x|) * Real.exp (-γ * |z|) *
                (Real.exp (-γ * |p.1|) * Real.exp (-γ * |p.2|))) := by ring
          _ ≤ (8 * B * D * kernelExpConst ε γ) *
                (Real.exp (-(γ / 2 * |p.1|)) * Real.exp (-(γ / 2 * |p.2|))) :=
              mul_le_mul_of_nonneg_left hexp_prod hK_nn
    _ = (128 * kernelExpConst ε γ / γ ^ 2) * B * D := by
        rw [integral_const_mul, integral_prod_mul (fun y ↦ Real.exp (-(γ / 2 * |y|)))
          (fun y ↦ Real.exp (-(γ / 2 * |y|))), hexp_val]
        field_simp [hγ.ne']; ring

/-- Weighted supremum bound for `reproductionOp ε q` in the `coshWeight γ` norm. -/
theorem coshWeight_mul_reproductionOp_le {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hB : 0 ≤ B) {q : ℝ → ℝ}
    (hq_int : Integrable q) (hq_le : ∀ y, |q y| ≤ 2 * B * Real.exp (-γ * |y|)) (x : ℝ) :
    coshWeight γ x * |reproductionOp ε q x| ≤
      (128 * kernelExpConst ε γ / γ ^ 2) * B ^ 2 := by
  have hzero : reproductionOp ε 0 x = 0 := by simp [reproductionOp_apply]
  have h := coshWeight_mul_abs_reproductionOp_sub_le hε hγ hB hB hq_int
    (integrable_zero ℝ ℝ volume) hq_le (fun _ ↦ by rw [Pi.zero_apply, abs_zero]; positivity)
    (fun y ↦ by simpa using hq_le y) x
  rw [hzero, sub_zero] at h
  linarith [show (128 * kernelExpConst ε γ / γ ^ 2) * B * B =
    (128 * kernelExpConst ε γ / γ ^ 2) * B ^ 2 by ring]

/-- Lock-and-key `L¹(coshWeight α) → L∞(coshWeight (2α))` estimate for `reproductionOp ε`. -/
theorem coshWeight_two_mul_reproductionOp_le {ε α : ℝ}
    (hε : 0 < ε) (hα : 0 < α) {u : ℝ → ℝ} (hu_nn : ∀ y, 0 ≤ u y)
    (hu_int : Integrable u) (hu_cosh : Integrable (fun y ↦ coshWeight α y * u y)) (x : ℝ) :
    coshWeight (2 * α) x * reproductionOp ε u x ≤
      4 * kernelExpConst ε (2 * α) * (∫ y, coshWeight α y * u y) ^ 2 := by
  have hKpos := kernelExpConst_pos hε (2 * α)
  rw [reproductionOp_eq_integral_prod hε hu_int x, ← integral_const_mul]
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      (4 * kernelExpConst ε (2 * α)) * ((coshWeight α p.1 * u p.1) *
        (coshWeight α p.2 * u p.2))) (volume.prod volume) :=
    (hu_cosh.mul_prod hu_cosh).const_mul _
  calc ∫ p : ℝ × ℝ, coshWeight (2 * α) x *
          (offspringKernel ε (x - (p.1 + p.2) / 2) * (u p.1 * u p.2)) ∂(volume.prod volume)
        ≤ ∫ p : ℝ × ℝ, (4 * kernelExpConst ε (2 * α)) * ((coshWeight α p.1 * u p.1) *
            (coshWeight α p.2 * u p.2)) ∂(volume.prod volume) := by
          refine integral_mono ((integrable_offspringKernel_prod hε (hu_int.mul_prod hu_int)
            x).const_mul _) hdom fun p ↦ ?_
          dsimp only
          let z := x - (p.1 + p.2) / 2
          have hx_le : 2 * α * |x| ≤ 2 * α * |z| + α * |p.1| + α * |p.2| := by
            have h1 : x = z + (p.1 + p.2) / 2 := by dsimp [z]; ring
            have h2 : |(p.1 + p.2) / 2| ≤ |p.1| / 2 + |p.2| / 2 := by
              rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), ← add_div]
              exact div_le_div_of_nonneg_right (abs_add_le p.1 p.2) zero_le_two
            have h3 : |x| ≤ |z| + |p.1| / 2 + |p.2| / 2 :=
              (congrArg abs h1).le.trans ((abs_add_le _ _).trans (by linarith))
            nlinarith
          have hexp_le : coshWeight (2 * α) x * offspringKernel ε z ≤
              kernelExpConst ε (2 * α) * (2 * coshWeight α p.1) * (2 * coshWeight α p.2) := by
            calc coshWeight (2 * α) x * offspringKernel ε z
                  ≤ Real.exp (2 * α * |x|) *
                      (kernelExpConst ε (2 * α) * Real.exp (-(2 * α) * |z|)) :=
                    mul_le_mul (coshWeight_le_exp_abs (by positivity) x)
                      (offspringKernel_le_kernelExpConst_mul_exp hε (2 * α) z)
                      (offspringKernel_nonneg hε z) (Real.exp_nonneg _)
              _ = kernelExpConst ε (2 * α) * Real.exp (2 * α * |x| - 2 * α * |z|) := by
                    rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
              _ ≤ kernelExpConst ε (2 * α) * Real.exp (α * |p.1| + α * |p.2|) :=
                    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hKpos.le
              _ = kernelExpConst ε (2 * α) * Real.exp (α * |p.1|) * Real.exp (α * |p.2|) := by
                    rw [Real.exp_add]; ring
              _ ≤ kernelExpConst ε (2 * α) * (2 * coshWeight α p.1) * (2 * coshWeight α p.2) :=
                    mul_le_mul
                      (mul_le_mul_of_nonneg_left (exp_abs_le_two_mul_coshWeight α p.1) hKpos.le)
                      (exp_abs_le_two_mul_coshWeight α p.2) (Real.exp_nonneg _)
                      (mul_nonneg hKpos.le (mul_nonneg zero_le_two (coshWeight_pos α p.1).le))
          have hmul := mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (hu_nn p.1) (hu_nn p.2))
          linarith
    _ = 4 * kernelExpConst ε (2 * α) * (∫ y, coshWeight α y * u y) ^ 2 := by
        rw [integral_const_mul, integral_prod_mul (fun y ↦ coshWeight α y * u y)
          (fun y ↦ coshWeight α y * u y), sq]

/-- Linear exponential-moment bound for `reproductionOp ε` under weight `coshWeight α`. -/
theorem integral_coshWeight_mul_reproductionOp_le {ε α : ℝ}
    (hε : 0 < ε) (hα : 0 < α) {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_nn : ∀ y, 0 ≤ u y) {B : ℝ} (hu_le : ∀ y, u y ≤ B * Real.exp (-(2 * α) * |y|)) :
    ∫ x, coshWeight α x * reproductionOp ε u x ≤
      (∫ z, Real.exp (α * |z|) * offspringKernel ε z) *
        (∫ y, u y) * (∫ y, coshWeight α y * u y) := by
  have hu_int : Integrable u := by
    simpa using integrable_abs_pow_mul_of_exp_decay hu_cont.aestronglyMeasurable hu_nn
      (by positivity : 0 < 2 * α) hu_le 0
  have hu_cosh : Integrable (fun y ↦ coshWeight α y * u y) := by
    refine ((TauCeti.integrable_exp_neg_mul_abs hα).const_mul B).mono'
      ((continuous_coshWeight α).mul hu_cont).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (coshWeight_pos α y).le (hu_nn y))]
    calc coshWeight α y * u y ≤ Real.exp (α * |y|) * (B * Real.exp (-(2 * α) * |y|)) :=
          mul_le_mul (coshWeight_le_exp_abs hα.le y) (hu_le y) (hu_nn y) (Real.exp_nonneg _)
      _ = B * Real.exp (-(α * |y|)) := by
          rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
  set K₁ : ℝ := ∫ z, Real.exp (α * |z|) * offspringKernel ε z
  have hK₁_nn : 0 ≤ K₁ :=
    integral_nonneg fun z ↦ mul_nonneg (Real.exp_nonneg _) (offspringKernel_nonneg hε z)
  have hker_cosh : ∀ m : ℝ,
      ∫ x, coshWeight α x * offspringKernel ε (x - m) ≤ K₁ * coshWeight α m := by
    intro m
    have hshift := integral_sub_right_eq_self (μ := volume)
      (fun z : ℝ ↦ coshWeight α (z + m) * offspringKernel ε z) m
    have hlhs : (∫ x, coshWeight α (x - m + m) * offspringKernel ε (x - m)) =
        ∫ x, coshWeight α x * offspringKernel ε (x - m) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [sub_add_cancel])
    rw [hlhs] at hshift; rw [hshift]
    have hint_z : Integrable (fun z : ℝ ↦ coshWeight α (z + m) * offspringKernel ε z) := by
      refine ((integrable_exp_abs_mul_offspringKernel hε α).const_mul
          (Real.exp (α * |m|))).mono'
        (((continuous_coshWeight α).comp (continuous_id.add continuous_const)).mul
          (continuous_offspringKernel ε)).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (coshWeight_pos α _).le (offspringKernel_nonneg hε z))]
      calc coshWeight α (z + m) * offspringKernel ε z
            ≤ Real.exp (α * |z + m|) * offspringKernel ε z :=
            mul_le_mul_of_nonneg_right (coshWeight_le_exp_abs hα.le _) (offspringKernel_nonneg hε z)
        _ ≤ Real.exp (α * |z| + α * |m|) * offspringKernel ε z :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [abs_add_le z m]))
              (offspringKernel_nonneg hε z)
        _ = Real.exp (α * |m|) * (Real.exp (α * |z|) * offspringKernel ε z) := by
            rw [Real.exp_add]; ring
    calc ∫ z, coshWeight α (z + m) * offspringKernel ε z
          ≤ ∫ z, (Real.exp (α * |z|) * offspringKernel ε z) * coshWeight α m := by
            refine integral_mono hint_z
              ((integrable_exp_abs_mul_offspringKernel hε α).mul_const _) fun z ↦ ?_
            dsimp only
            calc coshWeight α (z + m) * offspringKernel ε z
                  ≤ (Real.exp (α * |z|) * coshWeight α m) * offspringKernel ε z := by
                    refine mul_le_mul_of_nonneg_right ?_ (offspringKernel_nonneg hε z)
                    rw [coshWeight_apply, coshWeight_apply]
                    have hp1 : Real.exp (α * (z + m)) ≤ Real.exp (α * |z|) * Real.exp (α * m) := by
                      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [le_abs_self z])
                    have hp2 :
                        Real.exp (-(α * (z + m))) ≤ Real.exp (α * |z|) * Real.exp (-(α * m)) := by
                      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [neg_le_abs z])
                    linarith
                _ = (Real.exp (α * |z|) * offspringKernel ε z) * coshWeight α m := by ring
      _ = K₁ * coshWeight α m := integral_mul_const _ _
  have hmid_cosh : ∀ y y' : ℝ,
      coshWeight α ((y + y') / 2) ≤ (coshWeight α y + coshWeight α y') / 2 := by
    intro y y'; rw [coshWeight_apply, coshWeight_apply, coshWeight_apply]
    have ham1 : Real.exp (α * ((y + y') / 2)) ≤ (Real.exp (α * y) + Real.exp (α * y')) / 2 := by
      have hsq1 : Real.exp (α * y / 2) ^ 2 = Real.exp (α * y) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsq2 : Real.exp (α * y' / 2) ^ 2 = Real.exp (α * y') := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hpr : Real.exp (α * y / 2) * Real.exp (α * y' / 2) =
          Real.exp (α * ((y + y') / 2)) := by rw [← Real.exp_add]; congr 1; ring
      nlinarith [sq_nonneg (Real.exp (α * y / 2) - Real.exp (α * y' / 2))]
    have ham2 : Real.exp (-(α * ((y + y') / 2))) ≤
        (Real.exp (-(α * y)) + Real.exp (-(α * y'))) / 2 := by
      have hsq1 : Real.exp (-(α * y / 2)) ^ 2 = Real.exp (-(α * y)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsq2 : Real.exp (-(α * y' / 2)) ^ 2 = Real.exp (-(α * y')) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hpr : Real.exp (-(α * y / 2)) * Real.exp (-(α * y' / 2)) =
          Real.exp (-(α * ((y + y') / 2))) := by rw [← Real.exp_add]; congr 1; ring
      nlinarith [sq_nonneg (Real.exp (-(α * y / 2)) - Real.exp (-(α * y' / 2)))]
    linarith
  have hdom_p : Integrable (fun p : ℝ × ℝ ↦
      (K₁ / 2) * ((coshWeight α p.1 * u p.1) * u p.2 +
        u p.1 * (coshWeight α p.2 * u p.2))) (volume.prod volume) :=
    ((hu_cosh.mul_prod hu_int).add (hu_int.mul_prod hu_cosh)).const_mul (K₁ / 2)
  have htriple : Integrable (fun r : (ℝ × ℝ) × ℝ ↦
      coshWeight α r.2 * (offspringKernel ε (r.2 - (r.1.1 + r.1.2) / 2) * (u r.1.1 * u r.1.2)))
      ((volume.prod volume).prod volume) := by
    have hmeas : AEStronglyMeasurable (fun r : (ℝ × ℝ) × ℝ ↦
        coshWeight α r.2 * (offspringKernel ε (r.2 - (r.1.1 + r.1.2) / 2) * (u r.1.1 * u r.1.2)))
        ((volume.prod volume).prod volume) :=
      (((continuous_coshWeight α).comp continuous_snd).mul
        (((continuous_offspringKernel ε).comp
          (continuous_snd.sub
            (((continuous_fst.comp continuous_fst).add
              (continuous_snd.comp continuous_fst)).div_const 2))).mul
          ((hu_cont.comp (continuous_fst.comp continuous_fst)).mul
            (hu_cont.comp (continuous_snd.comp continuous_fst))))).aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun p ↦ ?_, ?_⟩
    · have hdom_x : Integrable (fun x : ℝ ↦
          Real.exp (α * |(p.1 + p.2) / 2|) *
            (Real.exp (α * |x - (p.1 + p.2) / 2|) *
              offspringKernel ε (x - (p.1 + p.2) / 2))) :=
        ((integrable_exp_abs_mul_offspringKernel hε α).comp_sub_right
          ((p.1 + p.2) / 2)).const_mul _
      have hshift_int :
          Integrable (fun x : ℝ ↦ coshWeight α x * offspringKernel ε (x - (p.1 + p.2) / 2)) := by
        refine hdom_x.mono' (((continuous_coshWeight α).mul
          ((continuous_offspringKernel ε).comp
            (continuous_id.sub continuous_const))).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (coshWeight_pos α x).le (offspringKernel_nonneg hε _))]
        have htri : α * |x| ≤ α * |x - (p.1 + p.2) / 2| + α * |(p.1 + p.2) / 2| := by
          have h := abs_add_le (x - (p.1 + p.2) / 2) ((p.1 + p.2) / 2)
          rw [sub_add_cancel] at h
          nlinarith
        calc coshWeight α x * offspringKernel ε (x - (p.1 + p.2) / 2)
              ≤ Real.exp (α * |x - (p.1 + p.2) / 2| + α * |(p.1 + p.2) / 2|) *
                  offspringKernel ε (x - (p.1 + p.2) / 2) :=
                mul_le_mul_of_nonneg_right
                  ((coshWeight_le_exp_abs hα.le x).trans (Real.exp_le_exp.mpr htri))
                  (offspringKernel_nonneg hε _)
          _ = _ := by rw [Real.exp_add]; ring
      exact (hshift_int.mul_const (u p.1 * u p.2)).congr
        (Eventually.of_forall fun x ↦ by dsimp only; ring)
    · refine hdom_p.mono' hmeas.norm.integral_prod_right' (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq_p : (∫ x, ‖coshWeight α x *
            (offspringKernel ε (x - (p.1 + p.2) / 2) * (u p.1 * u p.2))‖) =
          (∫ x, coshWeight α x * offspringKernel ε (x - (p.1 + p.2) / 2)) * (u p.1 * u p.2) := by
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [Real.norm_of_nonneg (mul_nonneg (coshWeight_pos α x).le
          (mul_nonneg (offspringKernel_nonneg hε _) (mul_nonneg (hu_nn p.1) (hu_nn p.2))))]
        ring
      rw [heq_p]
      calc (∫ x, coshWeight α x * offspringKernel ε (x - (p.1 + p.2) / 2)) * (u p.1 * u p.2)
            ≤ (K₁ * ((coshWeight α p.1 + coshWeight α p.2) / 2)) * (u p.1 * u p.2) :=
              mul_le_mul_of_nonneg_right ((hker_cosh _).trans
                (mul_le_mul_of_nonneg_left (hmid_cosh p.1 p.2) hK₁_nn))
                (mul_nonneg (hu_nn p.1) (hu_nn p.2))
        _ = (K₁ / 2) * ((coshWeight α p.1 * u p.1) * u p.2 +
              u p.1 * (coshWeight α p.2 * u p.2)) := by ring
  have hrepr : ∀ x, coshWeight α x * reproductionOp ε u x =
      ∫ p : ℝ × ℝ, coshWeight α x *
        (offspringKernel ε (x - (p.1 + p.2) / 2) * (u p.1 * u p.2)) ∂(volume.prod volume) :=
    fun x ↦ by
      rw [reproductionOp_eq_integral_prod hε hu_int x, ← integral_const_mul]
  simp_rw [hrepr]
  rw [← integral_prod_symm _ htriple, integral_prod _ htriple]
  calc ∫ p : ℝ × ℝ, (∫ x, coshWeight α x *
          (offspringKernel ε (x - (p.1 + p.2) / 2) * (u p.1 * u p.2))) ∂(volume.prod volume)
        ≤ ∫ p : ℝ × ℝ, (K₁ / 2) * ((coshWeight α p.1 * u p.1) * u p.2 +
            u p.1 * (coshWeight α p.2 * u p.2)) ∂(volume.prod volume) := by
          refine integral_mono htriple.integral_prod_left hdom_p fun p ↦ ?_
          dsimp only
          have heq_p : (∫ x, coshWeight α x *
                (offspringKernel ε (x - (p.1 + p.2) / 2) * (u p.1 * u p.2))) =
              (∫ x, coshWeight α x * offspringKernel ε (x - (p.1 + p.2) / 2)) *
                (u p.1 * u p.2) := by
            rw [← integral_mul_const]
            exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)
          rw [heq_p]
          calc (∫ x, coshWeight α x * offspringKernel ε (x - (p.1 + p.2) / 2)) * (u p.1 * u p.2)
                ≤ (K₁ * ((coshWeight α p.1 + coshWeight α p.2) / 2)) * (u p.1 * u p.2) :=
                  mul_le_mul_of_nonneg_right ((hker_cosh _).trans
                    (mul_le_mul_of_nonneg_left (hmid_cosh p.1 p.2) hK₁_nn))
                    (mul_nonneg (hu_nn p.1) (hu_nn p.2))
            _ = (K₁ / 2) * ((coshWeight α p.1 * u p.1) * u p.2 +
                  u p.1 * (coshWeight α p.2 * u p.2)) := by ring
    _ = K₁ * (∫ y, u y) * (∫ y, coshWeight α y * u y) := by
        rw [integral_const_mul, integral_add (hu_cosh.mul_prod hu_int) (hu_int.mul_prod hu_cosh),
          integral_prod_mul (fun y ↦ coshWeight α y * u y) u,
          integral_prod_mul u (fun y ↦ coshWeight α y * u y)]
        ring

end Papers.arxiv_2501_07379
