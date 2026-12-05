module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devank Mishra, Sheerin Kayenat, and Amit K. Verma, "Generalized Non-Standard Finite Difference
Method for Fractional PDEs on Non-Uniform Grids", arXiv:2509.12209 (v1),
https://arxiv.org/abs/2509.12209. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_12209.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Non-Trivial Denominator Functions and Temporal Forward-Difference Consistency (`arxiv-2509.12209`)

Formalization of the admissible non-standard finite-difference (NSFD) temporal denominator
functions (`Papers.arxiv_2509_12209.IsDenominatorFunction`, defined in
`Papers.arxiv_2509_12209.Defs`), their affine and finite-sum combinations, the concrete
exponential, trigonometric, and tangent-sine-squared denominator families from the numerical
experiments, and the qualitative and quantitative $O(\Delta t)$ consistency of the non-standard
temporal forward-difference quotient from Devank Mishra, Sheerin Kayenat, and Amit K. Verma,
*Generalized Non-Standard Finite Difference Method for Fractional PDEs on Non-Uniform Grids*
(`arXiv:2509.12209`, `Devank_Intern_2025.tex`).

## Main declarations

- **Admissible denominator function properties**:
  `Papers.arxiv_2509_12209.isDenominatorFunction_tendsto_nhdsGT`,
  `Papers.arxiv_2509_12209.isDenominatorFunction_id`,
  `Papers.arxiv_2509_12209.isDenominatorFunction_affineComb`,
  `Papers.arxiv_2509_12209.isDenominatorFunction_finsetComb`,
  `Papers.arxiv_2509_12209.isDenominatorFunction_tendsto_zero`,
  `Papers.arxiv_2509_12209.isDenominatorFunction_eventually_ne_zero`,
  `Papers.arxiv_2509_12209.isDenominatorFunction_eventually_pos`.
- **Concrete Section 6 denominator families**: `Papers.arxiv_2509_12209.expDenom`,
  `Papers.arxiv_2509_12209.isDenominatorFunction_expDenom`,
  `Papers.arxiv_2509_12209.expDenom_pos`, `Papers.arxiv_2509_12209.sinDenom`,
  `Papers.arxiv_2509_12209.isDenominatorFunction_sinDenom`,
  `Papers.arxiv_2509_12209.sinDenom_pos`, `Papers.arxiv_2509_12209.tanSinSqDenom`,
  `Papers.arxiv_2509_12209.isDenominatorFunction_tanSinSqDenom`,
  `Papers.arxiv_2509_12209.tanSinSqDenom_pos`, `Papers.arxiv_2509_12209.example1DenomComb`,
  `Papers.arxiv_2509_12209.isDenominatorFunction_example1DenomComb`,
  `Papers.arxiv_2509_12209.example1DenomComb_pos`,
  `Papers.arxiv_2509_12209.example1DenomComb_witness`,
  `Papers.arxiv_2509_12209.example2DenomComb`,
  `Papers.arxiv_2509_12209.isDenominatorFunction_example2DenomComb`,
  `Papers.arxiv_2509_12209.example2DenomComb_pos`,
  `Papers.arxiv_2509_12209.example2DenomComb_witness`.
- **Temporal forward-difference consistency**:
  `Papers.arxiv_2509_12209.tendsto_nonstandardTimeQuot`,
  `Papers.arxiv_2509_12209.tendsto_nonstandardTimeQuot_nhdsGT`,
  `Papers.arxiv_2509_12209.abs_taylor_first_remainder_le`,
  `Papers.arxiv_2509_12209.abs_forwardDiff_sub_deriv_le`,
  `Papers.arxiv_2509_12209.abs_nonstandardTimeQuot_sub_deriv_le`,
  `Papers.arxiv_2509_12209.abs_nonstandardTimeQuot_sub_deriv_le_linear`,
  `Papers.arxiv_2509_12209.abs_sinDenom_sub_le`,
  `Papers.arxiv_2509_12209.abs_expDenom_sub_le`,
  `Papers.arxiv_2509_12209.abs_tanSinSqDenom_sub_le`,
  `Papers.arxiv_2509_12209.abs_example1DenomComb_sub_le`,
  `Papers.arxiv_2509_12209.abs_example2DenomComb_sub_le`.

## Source correspondence

In `Devank_Intern_2025.tex`:
- Section 2.3 (`\label{sec2.3}`, lines 226–230): forward temporal difference approximation
  (`Papers.arxiv_2509_12209.abs_forwardDiff_sub_deriv_le`).
- Section 3 (lines 236–255, including Note 1): affine and multi-function linear combinations of
  admissible denominator functions (`Papers.arxiv_2509_12209.isDenominatorFunction_affineComb`,
  `Papers.arxiv_2509_12209.isDenominatorFunction_finsetComb`).
- Section 4 (lines 284–285): consistency of the non-standard temporal difference quotient
  (`Papers.arxiv_2509_12209.tendsto_nonstandardTimeQuot`,
  `Papers.arxiv_2509_12209.abs_nonstandardTimeQuot_sub_deriv_le`).
- Section 6 (lines 373, 381, 392, 434, 441): exponential, sine, tangent-sine-squared, and
  combined denominator families for Examples 1 and 2 (`Papers.arxiv_2509_12209.expDenom`,
  `Papers.arxiv_2509_12209.sinDenom`, `Papers.arxiv_2509_12209.tanSinSqDenom`,
  `Papers.arxiv_2509_12209.example1DenomComb`,
  `Papers.arxiv_2509_12209.example2DenomComb`).

## Formalization notes

None for the denominator-function and temporal-consistency definitions and results formalized here.
-/

public section

namespace Papers.arxiv_2509_12209

open Filter
open scoped Topology

/-! ### Admissible Non-Standard Denominator Function Properties -/

/-- An admissible denominator function satisfies `φ(Δt) / Δt → 1` along `𝓝[>] 0`. -/
theorem isDenominatorFunction_tendsto_nhdsGT {φ : ℝ → ℝ} (hφ : IsDenominatorFunction φ) :
    Tendsto (fun dt : ℝ ↦ φ dt / dt) (𝓝[>] 0) (𝓝 1) :=
  ((isDenominatorFunction_iff φ).mp hφ).mono_left (nhdsGT_le_nhdsNE 0)

/-- The standard step-size denominator `id` (`Δt ↦ Δt`) is a denominator function. -/
theorem isDenominatorFunction_id : IsDenominatorFunction id := by
  rw [isDenominatorFunction_iff]
  refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dt hdt
  exact (div_self hdt).symm

/-- For any `α : ℝ`, the affine combination `α * φ₁(Δt) + (1 - α) * φ₂(Δt)` of two admissible
denominator functions is an admissible denominator function. -/
theorem isDenominatorFunction_affineComb {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IsDenominatorFunction φ₁) (h₂ : IsDenominatorFunction φ₂) (α : ℝ) :
    IsDenominatorFunction (fun dt ↦ α * φ₁ dt + (1 - α) * φ₂ dt) := by
  rw [isDenominatorFunction_iff] at h₁ h₂ ⊢
  have hlim : Tendsto (fun dt : ℝ ↦ α * (φ₁ dt / dt) + (1 - α) * (φ₂ dt / dt))
      (𝓝[≠] 0) (𝓝 (α * 1 + (1 - α) * 1)) :=
    (tendsto_const_nhds.mul h₁).add (tendsto_const_nhds.mul h₂)
  rw [mul_one, mul_one, add_sub_cancel] at hlim
  refine hlim.congr fun dt ↦ ?_
  rw [add_div, mul_div_assoc, mul_div_assoc]

/-- Any finite linear combination `∑ k ∈ s, α k * φ k Δt` of admissible denominator functions
whose weights sum to `1` is again an admissible denominator function. -/
theorem isDenominatorFunction_finsetComb {ι : Type*} {s : Finset ι} {α : ι → ℝ}
    {φ : ι → ℝ → ℝ} (hα : ∑ k ∈ s, α k = 1)
    (hφ : ∀ k ∈ s, IsDenominatorFunction (φ k)) :
    IsDenominatorFunction (fun dt ↦ ∑ k ∈ s, α k * φ k dt) := by
  simp_rw [isDenominatorFunction_iff] at hφ ⊢
  have hlim : Tendsto (fun dt : ℝ ↦ ∑ k ∈ s, α k * (φ k dt / dt))
      (𝓝[≠] 0) (𝓝 (∑ k ∈ s, α k * 1)) :=
    tendsto_finsetSum s fun k hk ↦ tendsto_const_nhds.mul (hφ k hk)
  simp only [mul_one, hα] at hlim
  refine hlim.congr fun dt ↦ ?_
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, div_eq_mul_inv]

/-- Every admissible denominator function satisfies `φ(Δt) → 0` as `Δt → 0` (`Δt ≠ 0`). -/
theorem isDenominatorFunction_tendsto_zero {φ : ℝ → ℝ} (hφ : IsDenominatorFunction φ) :
    Tendsto φ (𝓝[≠] 0) (𝓝 0) := by
  have hid : Tendsto (fun dt : ℝ ↦ dt) (𝓝[≠] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun dt : ℝ ↦ (φ dt / dt) * dt) (𝓝[≠] 0) (𝓝 (1 * 0)) :=
    ((isDenominatorFunction_iff φ).mp hφ).mul hid
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dt hdt
  exact div_mul_cancel₀ (φ dt) hdt

/-- Every admissible denominator function is eventually nonzero on `𝓝[≠] 0`. -/
theorem isDenominatorFunction_eventually_ne_zero {φ : ℝ → ℝ} (hφ : IsDenominatorFunction φ) :
    ∀ᶠ dt in 𝓝[≠] 0, φ dt ≠ 0 := by
  have hne := ((isDenominatorFunction_iff φ).mp hφ).eventually_ne one_ne_zero
  filter_upwards [hne] with dt hdiv hzero
  rw [hzero, zero_div] at hdiv
  exact hdiv rfl

/-- Every admissible denominator function is eventually strictly positive for small `Δt > 0`. -/
theorem isDenominatorFunction_eventually_pos {φ : ℝ → ℝ} (hφ : IsDenominatorFunction φ) :
    ∀ᶠ dt in 𝓝[>] 0, 0 < φ dt := by
  have hq : ∀ᶠ dt in 𝓝[>] 0, 0 < φ dt / dt :=
    (isDenominatorFunction_tendsto_nhdsGT hφ).eventually (isOpen_Ioi.mem_nhds zero_lt_one)
  filter_upwards [hq, self_mem_nhdsWithin] with dt hdiv hdt
  have hmul : 0 < (φ dt / dt) * dt := mul_pos hdiv hdt
  rwa [div_mul_cancel₀ (φ dt) (ne_of_gt hdt)] at hmul

/-! ### Concrete Section 6 Denominator Function Families -/

/-- Exponential non-standard denominator function `(exp (γ * dt) - 1) / γ`. -/
@[expose] noncomputable def expDenom (γ dt : ℝ) : ℝ :=
  (Real.exp (γ * dt) - 1) / γ

theorem expDenom_def (γ dt : ℝ) :
    expDenom γ dt = (Real.exp (γ * dt) - 1) / γ :=
  rfl

@[simp, grind =]
theorem expDenom_zero (γ : ℝ) : expDenom γ 0 = 0 := by
  simp [expDenom]

/-- For every `γ ≠ 0`, `expDenom γ` is an admissible denominator function. -/
theorem isDenominatorFunction_expDenom {γ : ℝ} (hγ : γ ≠ 0) :
    IsDenominatorFunction (expDenom γ) := by
  rw [isDenominatorFunction_iff]
  have hderiv : HasDerivAt (fun dt : ℝ ↦ Real.exp (γ * dt) - 1) γ 0 := by
    have hmul : HasDerivAt (fun dt : ℝ ↦ γ * dt) γ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul γ
    simpa [mul_zero] using ((Real.hasDerivAt_exp (γ * (0 : ℝ))).comp 0 hmul).sub_const 1
  have hslope : Tendsto (fun dt : ℝ ↦ (Real.exp (γ * dt) - 1) / dt) (𝓝[≠] 0) (𝓝 γ) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun dt ↦ by simp [slope_def_field]
  have hdiv : Tendsto (fun dt : ℝ ↦ ((Real.exp (γ * dt) - 1) / dt) / γ)
      (𝓝[≠] 0) (𝓝 (γ / γ)) :=
    hslope.div_const γ
  rw [div_self hγ] at hdiv
  refine hdiv.congr fun dt ↦ ?_
  simp only [expDenom, div_right_comm]

/-- For every `γ ≠ 0` and `0 < dt`, `expDenom γ dt > 0`. -/
theorem expDenom_pos {γ dt : ℝ} (hγ : γ ≠ 0) (hdt : 0 < dt) : 0 < expDenom γ dt := by
  rcases hγ.lt_or_gt with hneg | hpos
  · have hlt : Real.exp (γ * dt) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hneg hdt)
    exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) hneg
  · have hgt : 1 < Real.exp (γ * dt) := Real.one_lt_exp_iff.mpr (mul_pos hpos hdt)
    exact div_pos (sub_pos.mpr hgt) hpos

/-- Sine non-standard denominator function `sin (μ * dt) / μ`. -/
@[expose] noncomputable def sinDenom (μ dt : ℝ) : ℝ :=
  Real.sin (μ * dt) / μ

theorem sinDenom_def (μ dt : ℝ) : sinDenom μ dt = Real.sin (μ * dt) / μ :=
  rfl

@[simp, grind =]
theorem sinDenom_zero (μ : ℝ) : sinDenom μ 0 = 0 := by
  simp [sinDenom]

/-- For every `μ ≠ 0`, `sinDenom μ` is an admissible denominator function. -/
theorem isDenominatorFunction_sinDenom {μ : ℝ} (hμ : μ ≠ 0) :
    IsDenominatorFunction (sinDenom μ) := by
  rw [isDenominatorFunction_iff]
  have hmul : Tendsto (fun dt : ℝ ↦ μ * dt) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Tendsto (fun dt : ℝ ↦ μ * dt) (𝓝[≠] 0) (𝓝 (μ * 0)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hcont
    · filter_upwards [self_mem_nhdsWithin] with dt hdt
      exact mul_ne_zero hμ hdt
  have hlim := Real.tendsto_sin_div_nhdsNE_zero.comp hmul
  refine hlim.congr fun dt ↦ ?_
  simp only [Function.comp_apply, sinDenom, div_div]

/-- For `0 < μ`, `0 < dt`, and `μ * dt < π`, `sinDenom μ dt > 0`. -/
theorem sinDenom_pos {μ dt : ℝ} (hμ : 0 < μ) (hdt : 0 < dt) (hlt : μ * dt < Real.pi) :
    0 < sinDenom μ dt :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hμ hdt) hlt) hμ

/-- Tangent-sine-squared non-standard denominator function `tan dt - θ * (sin dt) ^ 2`. -/
@[expose] noncomputable def tanSinSqDenom (θ dt : ℝ) : ℝ :=
  Real.tan dt - θ * (Real.sin dt) ^ 2

theorem tanSinSqDenom_def (θ dt : ℝ) :
    tanSinSqDenom θ dt = Real.tan dt - θ * (Real.sin dt) ^ 2 :=
  rfl

@[simp, grind =]
theorem tanSinSqDenom_zero (θ : ℝ) : tanSinSqDenom θ 0 = 0 := by
  simp [tanSinSqDenom]

/-- For every `θ : ℝ`, `tanSinSqDenom θ` is an admissible denominator function. -/
theorem isDenominatorFunction_tanSinSqDenom (θ : ℝ) :
    IsDenominatorFunction (tanSinSqDenom θ) := by
  rw [isDenominatorFunction_iff]
  have hsin0 : Tendsto Real.sin (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Tendsto Real.sin (𝓝[≠] 0) (𝓝 (Real.sin 0)) :=
      Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hcont
  have hsub : Tendsto (fun dt : ℝ ↦ Real.tan dt / dt - θ * (Real.sin dt / dt) * Real.sin dt)
      (𝓝[≠] 0) (𝓝 (1 - θ * 1 * 0)) :=
    Real.tendsto_tan_div_nhdsNE_zero.sub
      ((tendsto_const_nhds.mul Real.tendsto_sin_div_nhdsNE_zero).mul hsin0)
  rw [mul_one, mul_zero, sub_zero] at hsub
  refine hsub.congr fun dt ↦ ?_
  simp only [tanSinSqDenom]
  ring

/-- For `0 < dt < π / 2` and `θ * dt ≤ 1`, `tanSinSqDenom θ dt > 0`. -/
theorem tanSinSqDenom_pos {θ dt : ℝ} (hdt : 0 < dt) (hlt : dt < Real.pi / 2)
    (hθ : θ * dt ≤ 1) : 0 < tanSinSqDenom θ dt := by
  have htan : dt < Real.tan dt := Real.lt_tan hdt hlt
  have hsin_sq : (Real.sin dt) ^ 2 < dt ^ 2 := Real.sin_sq_lt_sq hdt.ne'
  rw [tanSinSqDenom_def, sub_pos]
  rcases le_or_gt θ 0 with hθ0 | hθ0
  · have hnonpos : θ * (Real.sin dt) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθ0 (sq_nonneg _)
    exact hnonpos.trans_lt (hdt.trans htan)
  · have h1 : θ * (Real.sin dt) ^ 2 < θ * dt ^ 2 := mul_lt_mul_of_pos_left hsin_sq hθ0
    have h2 : θ * dt ^ 2 ≤ dt := by nlinarith
    exact (h1.trans_le h2).trans htan

/-- Combined exponential-sine denominator function `α * expDenom γ dt + (1 - α) * sinDenom μ dt`. -/
@[expose] noncomputable def example1DenomComb (α γ μ dt : ℝ) : ℝ :=
  α * expDenom γ dt + (1 - α) * sinDenom μ dt

theorem example1DenomComb_def (α γ μ dt : ℝ) :
    example1DenomComb α γ μ dt = α * expDenom γ dt + (1 - α) * sinDenom μ dt :=
  rfl

@[simp, grind =]
theorem example1DenomComb_zero (α γ μ : ℝ) : example1DenomComb α γ μ 0 = 0 := by
  simp [example1DenomComb]

/-- For every `α : ℝ`, `γ ≠ 0`, and `μ ≠ 0`, `example1DenomComb α γ μ` is an admissible
denominator function. -/
theorem isDenominatorFunction_example1DenomComb (α : ℝ) {γ μ : ℝ}
    (hγ : γ ≠ 0) (hμ : μ ≠ 0) : IsDenominatorFunction (example1DenomComb α γ μ) :=
  isDenominatorFunction_affineComb (isDenominatorFunction_expDenom hγ)
    (isDenominatorFunction_sinDenom hμ) α

private theorem convexComb_pos {α a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ha : 0 < a) (hb : 0 < b) : 0 < α * a + (1 - α) * b := by
  by_cases hα : α = 0
  · subst hα
    simpa using hb
  · have hpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
    have hnonneg : 0 ≤ (1 - α) * b := mul_nonneg (sub_nonneg.mpr hα1) hb.le
    exact add_pos_of_pos_of_nonneg (mul_pos hpos ha) hnonneg

/-- For `α ∈ [0, 1]`, `γ ≠ 0`, `μ > 0`, `dt > 0`, and `μ * dt < π`,
`example1DenomComb α γ μ dt > 0`. -/
theorem example1DenomComb_pos {α γ μ dt : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hγ : γ ≠ 0) (hμ : 0 < μ) (hdt : 0 < dt) (hlt : μ * dt < Real.pi) :
    0 < example1DenomComb α γ μ dt :=
  convexComb_pos hα0 hα1 (expDenom_pos hγ hdt) (sinDenom_pos hμ hdt hlt)

/-- Concrete positivity and admissibility witness for the parameter box `α ∈ [0, 1]`,
`γ ∈ [1, 10]`, `μ ∈ [1, 10]` at step size `dt = 1 / 10`. -/
theorem example1DenomComb_witness {α γ μ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ ∈ Set.Icc (1 : ℝ) 10) (hμ : μ ∈ Set.Icc (1 : ℝ) 10) :
    IsDenominatorFunction (example1DenomComb α γ μ) ∧ 0 < example1DenomComb α γ μ (1 / 10) := by
  have hγ0 : γ ≠ 0 := by linarith [hγ.1]
  have hμ0 : 0 < μ := by linarith [hμ.1]
  have hlt : μ * (1 / 10 : ℝ) < Real.pi := by linarith [hμ.2, Real.two_le_pi]
  exact ⟨isDenominatorFunction_example1DenomComb α hγ0 hμ0.ne',
    example1DenomComb_pos hα.1 hα.2 hγ0 hμ0 (by norm_num) hlt⟩

/-- Combined sine and tangent-sine-squared denominator function
`α * sinDenom γ dt + (1 - α) * tanSinSqDenom θ dt`. -/
@[expose] noncomputable def example2DenomComb (α γ θ dt : ℝ) : ℝ :=
  α * sinDenom γ dt + (1 - α) * tanSinSqDenom θ dt

theorem example2DenomComb_def (α γ θ dt : ℝ) :
    example2DenomComb α γ θ dt = α * sinDenom γ dt + (1 - α) * tanSinSqDenom θ dt :=
  rfl

@[simp, grind =]
theorem example2DenomComb_zero (α γ θ : ℝ) : example2DenomComb α γ θ 0 = 0 := by
  simp [example2DenomComb]

/-- For every `α, θ : ℝ` and `γ ≠ 0`, `example2DenomComb α γ θ` is an admissible denominator
function. -/
theorem isDenominatorFunction_example2DenomComb (α : ℝ) {γ : ℝ} (θ : ℝ) (hγ : γ ≠ 0) :
    IsDenominatorFunction (example2DenomComb α γ θ) :=
  isDenominatorFunction_affineComb (isDenominatorFunction_sinDenom hγ)
    (isDenominatorFunction_tanSinSqDenom θ) α

/-- For `α ∈ [0, 1]`, `γ > 0`, `0 < dt < π / 2`, `γ * dt < π`, and `θ * dt ≤ 1`,
`example2DenomComb α γ θ dt > 0`. -/
theorem example2DenomComb_pos {α γ θ dt : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hγ : 0 < γ) (hdt : 0 < dt) (hltγ : γ * dt < Real.pi)
    (hltt : dt < Real.pi / 2) (hθ : θ * dt ≤ 1) : 0 < example2DenomComb α γ θ dt :=
  convexComb_pos hα0 hα1 (sinDenom_pos hγ hdt hltγ) (tanSinSqDenom_pos hdt hltt hθ)

/-- Concrete positivity and admissibility witness for the parameter box `α ∈ [0, 1]`,
`γ ∈ [1 / 2, 10]`, `θ ∈ [0, 10]` at step size `dt = 1 / 10`. -/
theorem example2DenomComb_witness {α γ θ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ ∈ Set.Icc (1 / 2 : ℝ) 10) (hθ : θ ∈ Set.Icc (0 : ℝ) 10) :
    IsDenominatorFunction (example2DenomComb α γ θ) ∧ 0 < example2DenomComb α γ θ (1 / 10) := by
  have hγ0 : 0 < γ := by linarith [hγ.1]
  have hltγ : γ * (1 / 10 : ℝ) < Real.pi := by linarith [hγ.2, Real.two_le_pi]
  have hltt : (1 / 10 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
  have hθdt : θ * (1 / 10 : ℝ) ≤ 1 := by linarith [hθ.2]
  exact ⟨isDenominatorFunction_example2DenomComb α θ hγ0.ne',
    example2DenomComb_pos hα.1 hα.2 hγ0 (by norm_num) hltγ hltt hθdt⟩

/-! ### Temporal Forward-Difference Consistency and Quantitative Bounds -/

/-- If `φ` is an admissible denominator function and `v` has derivative `v'` at `t`, then the
non-standard forward-difference quotient `(v (t + Δt) - v t) / φ Δt` converges to `v'` along
`𝓝[≠] 0`. -/
theorem tendsto_nonstandardTimeQuot {φ v : ℝ → ℝ} {v' t : ℝ}
    (hφ : IsDenominatorFunction φ) (hv : HasDerivAt v v' t) :
    Tendsto (fun dt : ℝ ↦ (v (t + dt) - v t) / φ dt) (𝓝[≠] 0) (𝓝 v') := by
  have hslope : Tendsto (fun dt : ℝ ↦ (v (t + dt) - v t) / dt) (𝓝[≠] 0) (𝓝 v') := by
    simpa [smul_eq_mul, inv_mul_eq_div] using hv.tendsto_slope_zero
  have hquot : Tendsto (fun dt : ℝ ↦ ((v (t + dt) - v t) / dt) / (φ dt / dt))
      (𝓝[≠] 0) (𝓝 (v' / 1)) :=
    hslope.div ((isDenominatorFunction_iff φ).mp hφ) one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dt hdt
  exact div_div_div_cancel_right₀ hdt (v (t + dt) - v t) (φ dt)

/-- One-sided specialization of `tendsto_nonstandardTimeQuot` along `𝓝[>] 0`. -/
theorem tendsto_nonstandardTimeQuot_nhdsGT {φ v : ℝ → ℝ} {v' t : ℝ}
    (hφ : IsDenominatorFunction φ) (hv : HasDerivAt v v' t) :
    Tendsto (fun dt : ℝ ↦ (v (t + dt) - v t) / φ dt) (𝓝[>] 0) (𝓝 v') :=
  (tendsto_nonstandardTimeQuot hφ hv).mono_left (nhdsGT_le_nhdsNE 0)

/-- First-order Taylor remainder bound: if `v` has derivative `v'` on the closed interval between
`t` and `t + dt`, `v'` is continuous there, and `v'` has derivative `v''` bounded by `M` on the
open interval, then `|v (t + dt) - v t - v' t * dt| ≤ M * dt ^ 2 / 2`. -/
theorem abs_taylor_first_remainder_le {v v' v'' : ℝ → ℝ} {t dt M : ℝ}
    (hv : ∀ s ∈ Set.uIcc t (t + dt), HasDerivAt v (v' s) s)
    (hv'_cont : ContinuousOn v' (Set.uIcc t (t + dt)))
    (hv' : ∀ s ∈ Set.uIoo t (t + dt), HasDerivAt v' (v'' s) s)
    (hM : ∀ s ∈ Set.uIoo t (t + dt), |v'' s| ≤ M) :
    |(v (t + dt) - v t) - v' t * dt| ≤ M * dt ^ 2 / 2 := by
  by_cases hdt : dt = 0
  · subst hdt
    simp
  · set a := min t (t + dt)
    set b := max t (t + dt)
    have hne : t ≠ t + dt := fun h ↦ hdt (by linarith)
    have hab : a < b := min_lt_max.mpr hne
    let F : ℝ → ℝ := fun s ↦ v (t + dt) - v s - v' s * (t + dt - s)
    let F' : ℝ → ℝ := fun s ↦ -(v'' s * (t + dt - s))
    let G : ℝ → ℝ := fun s ↦ (t + dt - s) ^ 2 / 2
    let G' : ℝ → ℝ := fun s ↦ -(t + dt - s)
    have hv_cont : ContinuousOn v (Set.Icc a b) := fun s hs ↦
      (hv s hs).continuousAt.continuousWithinAt
    have hF_cont : ContinuousOn F (Set.Icc a b) :=
      (continuousOn_const.sub hv_cont).sub
        (hv'_cont.mul (continuousOn_const.sub continuousOn_id))
    have hG_cont : ContinuousOn G (Set.Icc a b) := by
      dsimp [G]
      fun_prop
    have hF_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt F (F' s) s := by
      intro s hs
      have hs_icc : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs
      have hlin : HasDerivAt (fun x : ℝ ↦ t + dt - x) (0 - 1) s :=
        (hasDerivAt_const s (t + dt)).sub (hasDerivAt_id s)
      have hprod := (hv' s hs).mul hlin
      have hsub := ((hasDerivAt_const s (v (t + dt))).sub (hv s hs_icc)).sub hprod
      convert hsub using 1
      dsimp [F']
      ring
    have hG_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt G (G' s) s := by
      intro s _
      have hlin : HasDerivAt (fun x : ℝ ↦ t + dt - x) (0 - 1) s :=
        (hasDerivAt_const s (t + dt)).sub (hasDerivAt_id s)
      have hpow := (hlin.mul hlin).div_const 2
      convert hpow using 1
      · ext x
        dsimp [G]
        ring
      · dsimp [G']
        ring
    obtain ⟨ξ, hξ, hratio⟩ :=
      exists_ratio_hasDerivAt_eq_ratio_slope F F' hab hF_cont hF_deriv G G' hG_cont hG_deriv
    have hξ_ne : t + dt - ξ ≠ 0 := by
      rcases le_or_gt t (t + dt) with h | h
      · have hξ_lt : ξ < t + dt := by simpa [b, max_eq_right h] using hξ.2
        exact sub_ne_zero.mpr (ne_of_gt hξ_lt)
      · have hlt_ξ : t + dt < ξ := by simpa [a, min_eq_right h.le] using hξ.1
        exact sub_ne_zero.mpr (ne_of_lt hlt_ξ)
    have hFt_eq : F t = v'' ξ * dt ^ 2 / 2 := by
      have hident : (t + dt - ξ) * (F t - v'' ξ * dt ^ 2 / 2) = 0 := by
        rcases le_or_gt t (t + dt) with h | h
        · have ha_eq : a = t := min_eq_left h
          have hb_eq : b = t + dt := max_eq_right h
          rw [ha_eq, hb_eq] at hratio
          have hFb : F (t + dt) = 0 := by simp [F]
          have hGb : G (t + dt) = 0 := by simp [G]
          have hGa : G t = dt ^ 2 / 2 := by simp [G]
          rw [hFb, hGb, hGa] at hratio
          dsimp [F', G'] at hratio
          linarith
        · have ha_eq : a = t + dt := min_eq_right h.le
          have hb_eq : b = t := max_eq_left h.le
          rw [ha_eq, hb_eq] at hratio
          have hFa : F (t + dt) = 0 := by simp [F]
          have hGa : G (t + dt) = 0 := by simp [G]
          have hGb : G t = dt ^ 2 / 2 := by simp [G]
          rw [hFa, hGa, hGb] at hratio
          dsimp [F', G'] at hratio
          linarith
      rcases mul_eq_zero.mp hident with h0 | h0
      · exact absurd h0 hξ_ne
      · exact sub_eq_zero.mp h0
    have hFt_lhs : F t = (v (t + dt) - v t) - v' t * dt := by
      dsimp [F]
      ring
    rw [← hFt_lhs, hFt_eq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg dt),
      abs_of_pos (a := (2 : ℝ)) two_pos]
    have hbd := hM ξ hξ
    have hnonneg : 0 ≤ dt ^ 2 / 2 := by positivity
    calc
      |v'' ξ| * dt ^ 2 / 2 = |v'' ξ| * (dt ^ 2 / 2) := by ring
      _ ≤ M * (dt ^ 2 / 2) := mul_le_mul_of_nonneg_right hbd hnonneg
      _ = M * dt ^ 2 / 2 := by ring

/-- Quantitative $O(\Delta t)$ bound for the standard forward-difference quotient
`(v (t + dt) - v t) / dt`. -/
theorem abs_forwardDiff_sub_deriv_le {v v' v'' : ℝ → ℝ} {t dt M : ℝ} (hdt : dt ≠ 0)
    (hv : ∀ s ∈ Set.uIcc t (t + dt), HasDerivAt v (v' s) s)
    (hv'_cont : ContinuousOn v' (Set.uIcc t (t + dt)))
    (hv' : ∀ s ∈ Set.uIoo t (t + dt), HasDerivAt v' (v'' s) s)
    (hM : ∀ s ∈ Set.uIoo t (t + dt), |v'' s| ≤ M) :
    |(v (t + dt) - v t) / dt - v' t| ≤ M * |dt| / 2 := by
  have hrem := abs_taylor_first_remainder_le hv hv'_cont hv' hM
  have hquot : (v (t + dt) - v t) / dt - v' t = ((v (t + dt) - v t) - v' t * dt) / dt := by
    field_simp [hdt]
  rw [hquot, abs_div]
  calc
    |(v (t + dt) - v t) - v' t * dt| / |dt|
        ≤ (M * dt ^ 2 / 2) / |dt| := div_le_div_of_nonneg_right hrem (abs_nonneg dt)
    _ = M * |dt| / 2 := by
        rw [← sq_abs dt]
        field_simp [abs_ne_zero.mpr hdt]

/-- Quantitative temporal consistency error bound for a positive non-standard denominator `φ dt`
satisfying a quadratic step-size deviation `|φ dt - dt| ≤ Cφ * dt ^ 2`. -/
theorem abs_nonstandardTimeQuot_sub_deriv_le {φ v : ℝ → ℝ} {v' t dt M Cφ : ℝ}
    (hφ : 0 < φ dt) (hv : |(v (t + dt) - v t) - v' * dt| ≤ M * dt ^ 2 / 2)
    (hφ_err : |φ dt - dt| ≤ Cφ * dt ^ 2) :
    |(v (t + dt) - v t) / φ dt - v'| ≤ (M / 2 + |v'| * Cφ) * dt ^ 2 / φ dt := by
  have hident : (v (t + dt) - v t) / φ dt - v' =
      (((v (t + dt) - v t) - v' * dt) + v' * (dt - φ dt)) / φ dt := by
    field_simp [hφ.ne']
    ring
  rw [hident, abs_div, abs_of_pos hφ]
  refine div_le_div_of_nonneg_right ?_ hφ.le
  calc
    |((v (t + dt) - v t) - v' * dt) + v' * (dt - φ dt)|
        ≤ |(v (t + dt) - v t) - v' * dt| + |v' * (dt - φ dt)| := abs_add_le _ _
    _ = |(v (t + dt) - v t) - v' * dt| + |v'| * |φ dt - dt| := by
        rw [abs_mul, abs_sub_comm dt (φ dt)]
    _ ≤ M * dt ^ 2 / 2 + |v'| * (Cφ * dt ^ 2) :=
        add_le_add hv (mul_le_mul_of_nonneg_left hφ_err (abs_nonneg v'))
    _ = (M / 2 + |v'| * Cφ) * dt ^ 2 := by ring

/-- Explicit $O(\Delta t)$ temporal consistency error bound when `0 < dt` and `Cφ * dt ≤ 1 / 2`,
implying `dt / 2 ≤ φ dt`. -/
theorem abs_nonstandardTimeQuot_sub_deriv_le_linear {φ v : ℝ → ℝ} {v' t dt M Cφ : ℝ}
    (hdt : 0 < dt) (hv : |(v (t + dt) - v t) - v' * dt| ≤ M * dt ^ 2 / 2)
    (hφ_err : |φ dt - dt| ≤ Cφ * dt ^ 2) (hstep : Cφ * dt ≤ 1 / 2) :
    |(v (t + dt) - v t) / φ dt - v'| ≤ (M + 2 * |v'| * Cφ) * dt := by
  have hdt_sub : dt - φ dt ≤ (1 / 2) * dt := by
    calc
      dt - φ dt ≤ |φ dt - dt| := by
          rw [abs_sub_comm]
          exact le_abs_self _
      _ ≤ Cφ * dt ^ 2 := hφ_err
      _ = (Cφ * dt) * dt := by ring
      _ ≤ (1 / 2) * dt := mul_le_mul_of_nonneg_right hstep hdt.le
  have hhalf : dt / 2 ≤ φ dt := by linarith
  have hφ : 0 < φ dt := lt_of_lt_of_le (half_pos hdt) hhalf
  have hM_nonneg : 0 ≤ M := by
    have h0 : 0 ≤ M * dt ^ 2 / 2 := (abs_nonneg _).trans hv
    nlinarith [sq_pos_of_pos hdt]
  have hCφ_nonneg : 0 ≤ Cφ := by
    have h0 : 0 ≤ Cφ * dt ^ 2 := (abs_nonneg _).trans hφ_err
    nlinarith [sq_pos_of_pos hdt]
  have hcoeff : 0 ≤ M / 2 + |v'| * Cφ := by positivity
  have hbase := abs_nonstandardTimeQuot_sub_deriv_le hφ hv hφ_err
  calc
    |(v (t + dt) - v t) / φ dt - v'|
        ≤ (M / 2 + |v'| * Cφ) * dt ^ 2 / φ dt := hbase
    _ ≤ (M / 2 + |v'| * Cφ) * dt ^ 2 / (dt / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hcoeff (sq_nonneg dt)) (half_pos hdt) hhalf
    _ = (M + 2 * |v'| * Cφ) * dt := by field_simp [hdt.ne']

/-- Quadratic step-size deviation bound for `sinDenom μ`: for `μ ≠ 0` and `|dt| ≤ R`,
`|sinDenom μ dt - dt| ≤ (μ ^ 2 * R / 6) * dt ^ 2`. -/
theorem abs_sinDenom_sub_le {μ dt R : ℝ} (hμ : μ ≠ 0) (hR : |dt| ≤ R) :
    |sinDenom μ dt - dt| ≤ (μ ^ 2 * R / 6) * dt ^ 2 := by
  have hident : sinDenom μ dt - dt = (Real.sin (μ * dt) - μ * dt) / μ := by
    rw [sinDenom_def]
    field_simp [hμ]
  rw [hident, abs_div, abs_sub_comm]
  have hsin := Real.abs_sub_sin_le (μ * dt)
  calc
    |μ * dt - Real.sin (μ * dt)| / |μ|
        ≤ (|μ * dt| ^ 3 / 6) / |μ| := div_le_div_of_nonneg_right hsin (abs_nonneg μ)
    _ = μ ^ 2 * |dt| * dt ^ 2 / 6 := by
        rw [abs_mul, mul_pow, ← sq_abs μ, ← sq_abs dt]
        field_simp [abs_ne_zero.mpr hμ]
    _ ≤ μ ^ 2 * R * dt ^ 2 / 6 := by
        have hnonneg : 0 ≤ μ ^ 2 * dt ^ 2 / 6 := by positivity
        nlinarith
    _ = (μ ^ 2 * R / 6) * dt ^ 2 := by ring

/-- Quadratic step-size deviation bound for `expDenom γ`: for `γ ≠ 0` and `|γ * dt| ≤ R`,
`|expDenom γ dt - dt| ≤ (|γ| * Real.exp R / 2) * dt ^ 2`. -/
theorem abs_expDenom_sub_le {γ dt R : ℝ} (hγ : γ ≠ 0) (hR : |γ * dt| ≤ R) :
    |expDenom γ dt - dt| ≤ (|γ| * Real.exp R / 2) * dt ^ 2 := by
  have hident : expDenom γ dt - dt = (Real.exp (γ * dt) - 1 - γ * dt) / γ := by
    rw [expDenom_def]
    field_simp [hγ]
  rw [hident, abs_div]
  have hexp_rem : |Real.exp (0 + γ * dt) - Real.exp 0 - Real.exp 0 * (γ * dt)| ≤
      Real.exp R * (γ * dt) ^ 2 / 2 := by
    refine abs_taylor_first_remainder_le (v := Real.exp) (v' := Real.exp) (v'' := Real.exp)
      (t := 0) (dt := γ * dt) ?_ Real.continuous_exp.continuousOn ?_ ?_
    · intro s _
      exact Real.hasDerivAt_exp s
    · intro s _
      exact Real.hasDerivAt_exp s
    · intro s hs
      rw [abs_of_pos (Real.exp_pos s)]
      refine Real.exp_le_exp.mpr ?_
      have hs_le : s ≤ max (0 : ℝ) (0 + γ * dt) := hs.2.le
      have hmax_le : max (0 : ℝ) (0 + γ * dt) ≤ |γ * dt| := by
        rw [zero_add]
        exact max_le (abs_nonneg _) (le_abs_self _)
      exact hs_le.trans (hmax_le.trans hR)
  simp only [zero_add, Real.exp_zero, one_mul] at hexp_rem
  calc
    |Real.exp (γ * dt) - 1 - γ * dt| / |γ|
        ≤ (Real.exp R * (γ * dt) ^ 2 / 2) / |γ| :=
        div_le_div_of_nonneg_right hexp_rem (abs_nonneg γ)
    _ = (|γ| * Real.exp R / 2) * dt ^ 2 := by
        have hsq : γ ^ 2 = |γ| ^ 2 := (sq_abs γ).symm
        calc
          Real.exp R * (γ * dt) ^ 2 / 2 / |γ|
              = Real.exp R * (|γ| ^ 2 * dt ^ 2) / 2 / |γ| := by
                rw [mul_pow, hsq]
          _ = (|γ| * Real.exp R / 2) * dt ^ 2 := by
                field_simp [abs_ne_zero.mpr hγ]

/-- Quadratic step-size deviation bound for `tanSinSqDenom θ` on `|dt| ≤ 1`:
`|tanSinSqDenom θ dt - dt| ≤ (4 / 3 + |θ|) * dt ^ 2`. -/
theorem abs_tanSinSqDenom_sub_le {θ dt : ℝ} (hdt : |dt| ≤ 1) :
    |tanSinSqDenom θ dt - dt| ≤ (4 / 3 + |θ|) * dt ^ 2 := by
  have hdt_sq : dt ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg dt]
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos dt := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := dt)]
  have hcos_pos : 0 < Real.cos dt := by linarith
  have hcos_sub : |1 - Real.cos dt| ≤ dt ^ 2 / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one dt))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := dt)]
  have hsin_sub : |Real.sin dt - dt| ≤ dt ^ 2 / 6 := by
    rw [abs_sub_comm]
    have h1 := Real.abs_sub_sin_le dt
    have h2 : |dt| ^ 3 ≤ dt ^ 2 := by
      rw [← sq_abs dt]
      nlinarith [abs_nonneg dt]
    linarith
  have htan_ident : Real.tan dt - dt =
      ((Real.sin dt - dt) + dt * (1 - Real.cos dt)) / Real.cos dt := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos_pos.ne']
    ring
  have htan_bound : |Real.tan dt - dt| ≤ (4 / 3 : ℝ) * dt ^ 2 := by
    rw [htan_ident, abs_div, abs_of_pos hcos_pos]
    have hnum : |(Real.sin dt - dt) + dt * (1 - Real.cos dt)| ≤ (2 / 3 : ℝ) * dt ^ 2 := by
      calc
        |(Real.sin dt - dt) + dt * (1 - Real.cos dt)|
            ≤ |Real.sin dt - dt| + |dt| * |1 - Real.cos dt| := by
              simpa [abs_mul] using abs_add_le (Real.sin dt - dt) (dt * (1 - Real.cos dt))
        _ ≤ dt ^ 2 / 6 + 1 * (dt ^ 2 / 2) :=
              add_le_add hsin_sub (mul_le_mul hdt hcos_sub (abs_nonneg _) zero_le_one)
        _ = (2 / 3 : ℝ) * dt ^ 2 := by ring
    calc
      |(Real.sin dt - dt) + dt * (1 - Real.cos dt)| / Real.cos dt
          ≤ ((2 / 3 : ℝ) * dt ^ 2) / Real.cos dt :=
            div_le_div_of_nonneg_right hnum hcos_pos.le
      _ ≤ ((2 / 3 : ℝ) * dt ^ 2) / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hcos_ge
      _ = (4 / 3 : ℝ) * dt ^ 2 := by ring
  have hsq_sin : |θ * (Real.sin dt) ^ 2| ≤ |θ| * dt ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin dt))]
    exact mul_le_mul_of_nonneg_left Real.sin_sq_le_sq (abs_nonneg θ)
  rw [tanSinSqDenom_def]
  calc
    |Real.tan dt - θ * (Real.sin dt) ^ 2 - dt|
        = |(Real.tan dt - dt) - θ * (Real.sin dt) ^ 2| := by ring_nf
    _ ≤ |Real.tan dt - dt| + |θ * (Real.sin dt) ^ 2| := abs_sub _ _
    _ ≤ (4 / 3 : ℝ) * dt ^ 2 + |θ| * dt ^ 2 := add_le_add htan_bound hsq_sin
    _ = (4 / 3 + |θ|) * dt ^ 2 := by ring

/-- Quadratic step-size deviation bound for `example1DenomComb α γ μ` when `α ∈ [0, 1]`,
`γ ≠ 0`, `μ ≠ 0`, `|γ * dt| ≤ Rγ`, and `|dt| ≤ R`. -/
theorem abs_example1DenomComb_sub_le {α γ μ dt Rγ R : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ ≠ 0) (hμ : μ ≠ 0) (hRγ : |γ * dt| ≤ Rγ) (hR : |dt| ≤ R) :
    |example1DenomComb α γ μ dt - dt| ≤
      (α * (|γ| * Real.exp Rγ / 2) + (1 - α) * (μ ^ 2 * R / 6)) * dt ^ 2 := by
  have hident : example1DenomComb α γ μ dt - dt =
      α * (expDenom γ dt - dt) + (1 - α) * (sinDenom μ dt - dt) := by
    rw [example1DenomComb_def]
    ring
  rw [hident]
  calc
    |α * (expDenom γ dt - dt) + (1 - α) * (sinDenom μ dt - dt)|
        ≤ α * |expDenom γ dt - dt| + (1 - α) * |sinDenom μ dt - dt| := by
          have h1 := abs_add_le (α * (expDenom γ dt - dt)) ((1 - α) * (sinDenom μ dt - dt))
          rwa [abs_mul, abs_mul, abs_of_nonneg hα.1, abs_of_nonneg (sub_nonneg.mpr hα.2)] at h1
    _ ≤ α * ((|γ| * Real.exp Rγ / 2) * dt ^ 2) +
          (1 - α) * ((μ ^ 2 * R / 6) * dt ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (abs_expDenom_sub_le hγ hRγ) hα.1)
            (mul_le_mul_of_nonneg_left (abs_sinDenom_sub_le hμ hR) (sub_nonneg.mpr hα.2))
    _ = (α * (|γ| * Real.exp Rγ / 2) + (1 - α) * (μ ^ 2 * R / 6)) * dt ^ 2 := by ring

/-- Quadratic step-size deviation bound for `example2DenomComb α γ θ` when `α ∈ [0, 1]`,
`γ ≠ 0`, and `|dt| ≤ 1`. -/
theorem abs_example2DenomComb_sub_le {α γ θ dt : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ ≠ 0) (hdt : |dt| ≤ 1) :
    |example2DenomComb α γ θ dt - dt| ≤
      (α * (γ ^ 2 / 6) + (1 - α) * (4 / 3 + |θ|)) * dt ^ 2 := by
  have hident : example2DenomComb α γ θ dt - dt =
      α * (sinDenom γ dt - dt) + (1 - α) * (tanSinSqDenom θ dt - dt) := by
    rw [example2DenomComb_def]
    ring
  have hsin : |sinDenom γ dt - dt| ≤ (γ ^ 2 / 6) * dt ^ 2 := by
    simpa [mul_one] using abs_sinDenom_sub_le hγ hdt
  rw [hident]
  calc
    |α * (sinDenom γ dt - dt) + (1 - α) * (tanSinSqDenom θ dt - dt)|
        ≤ α * |sinDenom γ dt - dt| + (1 - α) * |tanSinSqDenom θ dt - dt| := by
          have h1 := abs_add_le (α * (sinDenom γ dt - dt))
            ((1 - α) * (tanSinSqDenom θ dt - dt))
          rwa [abs_mul, abs_mul, abs_of_nonneg hα.1, abs_of_nonneg (sub_nonneg.mpr hα.2)] at h1
    _ ≤ α * ((γ ^ 2 / 6) * dt ^ 2) + (1 - α) * ((4 / 3 + |θ|) * dt ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hsin hα.1)
            (mul_le_mul_of_nonneg_left (abs_tanSinSqDenom_sub_le hdt) (sub_nonneg.mpr hα.2))
    _ = (α * (γ ^ 2 / 6) + (1 - α) * (4 / 3 + |θ|)) * dt ^ 2 := by ring

end Papers.arxiv_2509_12209
