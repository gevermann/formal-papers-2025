module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giuseppe Toscani,
   "Energy distance and evolution problems: a promising tool for kinetic equations",
   arXiv:2510.09123, https://arxiv.org/abs/2510.09123v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.FractionalDirichlet
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Fourier.Decay
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Energy Distance, Normalizing Constant, Fourier Representation, and 1D Reduction

This module formalizes the multidimensional energy distance of order `α ∈ (0, 2)` and its basic
analytic properties under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_09123.HasFiniteNormMoment`: finiteness of the `α`-th absolute moment
  `∫ x, ‖x‖ ^ α ∂μ`.
* `Papers.arxiv_2510_09123.energyDist`, `Papers.arxiv_2510_09123.energyDistDensity`: the energy
  distance `E_α(μ, ν)` between probability measures and between densities on a finite-dimensional
  real inner product space, together with symmetry (`energyDist_symm`), isometric invariance
  (`energyDist_map_linearIsometryEquiv`), translation invariance (`energyDist_map_add`), and
  homogeneity (`energyDist_map_smul`).
* `Papers.arxiv_2510_09123.energyDistConst`,
  `Papers.arxiv_2510_09123.energyDistConst_eq_fractionalKernelConst`,
  `Papers.arxiv_2510_09123.energyDistConst_pos`,
  `Papers.arxiv_2510_09123.energyDistConst_one_one`: the normalizing constant `c_{n,α}` and its
  identification with `MeasureTheory.fractionalKernelConst`.
* `Papers.arxiv_2510_09123.paperCharFunND`, `Papers.arxiv_2510_09123.paperCharFunDensity`:
  angular-frequency characteristic functions and Fourier transforms.
* `Papers.arxiv_2510_09123.energyDist_eq_fourier`,
  `Papers.arxiv_2510_09123.energyDistDensity_eq_fourier`: the Fourier representation of the
  energy distance of order `α ∈ (0, 2)`, proved unconditionally via Gaussian subordination and
  Tonelli's theorem.
* `Papers.arxiv_2510_09123.energyDist_nonneg`,
  `Papers.arxiv_2510_09123.energyDistDensity_nonneg`,
  `Papers.arxiv_2510_09123.energyDist_eq_zero_iff`: nonnegativity and definiteness of the
  energy distance.
* `Papers.arxiv_2510_09123.energyDist_one_real_eq_two_mul_integral_cdf_sub_sq`,
  `Papers.arxiv_2510_09123.energyDist_one_euclideanFinOne_eq_two_mul_integral_cdf_sub_sq`:
  the one-dimensional identity `E_1(μ, ν) = 2 ∫ (F(t) - G(t)) ^ 2 dt`.

## Source correspondence

`Energy-RM.tex`, Section 2:
* Lines 349–355: `energyDist`, `energyDistDensity`,
  `energyDistDensity_eq_three_terms`, `energyDist_withDensity_eq_energyDistDensity`.
* Lines 356–363: `energyDistConst`, `energyDist_eq_fourier`,
  `energyDistDensity_eq_fourier`.
* Line 364: `energyDist_nonneg`, `energyDistDensity_nonneg`.
* Lines 347–348: `energyDist_one_real_eq_two_mul_integral_cdf_sub_sq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Real ENNReal RealInnerProductSpace FourierTransform

namespace Papers.arxiv_2510_09123

section Moments

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Finiteness of the `α`-th absolute moment of a measure `μ` on a normed space. -/
def HasFiniteNormMoment (μ : Measure E) (α : ℝ) : Prop :=
  Integrable (fun x : E ↦ ‖x‖ ^ α) μ

lemma hasFiniteNormMoment_def (μ : Measure E) (α : ℝ) :
    HasFiniteNormMoment μ α ↔ Integrable (fun x : E ↦ ‖x‖ ^ α) μ := Iff.rfl

@[simp, grind =]
lemma hasFiniteNormMoment_iff (μ : Measure E) (α : ℝ) :
    HasFiniteNormMoment μ α ↔ Integrable (fun x : E ↦ ‖x‖ ^ α) μ := Iff.rfl

omit [MeasurableSpace E] in
private lemma norm_sub_rpow_le {x y : E} {α : ℝ} (hα : 0 ≤ α) :
    ‖x - y‖ ^ α ≤ (2 : ℝ) ^ α * (‖x‖ ^ α + ‖y‖ ^ α) := by
  have htri : ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ max ‖x‖ ‖y‖ + max ‖x‖ ‖y‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖x‖ ‖y‖ := by ring
  calc ‖x - y‖ ^ α ≤ (2 * max ‖x‖ ‖y‖) ^ α := Real.rpow_le_rpow (norm_nonneg _) htri hα
    _ = (2 : ℝ) ^ α * (max ‖x‖ ‖y‖) ^ α :=
        Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _))
    _ ≤ (2 : ℝ) ^ α * (‖x‖ ^ α + ‖y‖ ^ α) := by
        gcongr
        rcases le_total ‖x‖ ‖y‖ with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) α)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) α)

/-- Lower-order norm moments are finite whenever a higher-order norm moment is finite on a finite
measure space. -/
theorem HasFiniteNormMoment.mono [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) (hμ : HasFiniteNormMoment μ α) :
    HasFiniteNormMoment μ β := by
  refine ((integrable_const (1 : ℝ)).add hμ).mono'
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hβ).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) β)]
  rcases le_total ‖x‖ 1 with hx | hx
  · exact le_add_of_le_of_nonneg (Real.rpow_le_one (norm_nonneg x) hx hβ)
      (Real.rpow_nonneg (norm_nonneg x) α)
  · exact le_add_of_nonneg_of_le zero_le_one (Real.rpow_le_rpow_of_exponent_le hx hβα)

/-- On a second-countable Borel normed space, finite `α`-moments (`0 ≤ α`) of finite measures `μ`
and `ν` yield product integrability of `‖p.1 - p.2‖ ^ α`. -/
theorem HasFiniteNormMoment.integrable_norm_sub_rpow [BorelSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {α : ℝ} (hα : 0 ≤ α)
    (hμ : HasFiniteNormMoment μ α) (hν : HasFiniteNormMoment ν α) :
    Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α) (μ.prod ν) := by
  refine (((hμ.comp_fst ν).add (hν.comp_snd μ)).const_mul ((2 : ℝ) ^ α)).mono'
    ((continuous_fst.sub continuous_snd).norm.rpow_const fun _ ↦ Or.inr hα).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]
  exact norm_sub_rpow_le hα

/-- A nonnegative measurable function `f` on a finite-dimensional real inner product space yields a
measure `volume.withDensity (ENNReal.ofReal ∘ f)` with finite `α`-moment whenever `‖x‖ ^ α * f x`
is integrable. -/
theorem hasFiniteNormMoment_withDensity {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℝ} {α : ℝ} (hf_meas : AEStronglyMeasurable f volume) (hf0 : ∀ᵐ x, 0 ≤ f x)
    (hfα : Integrable (fun x : V ↦ ‖x‖ ^ α * f x)) :
    HasFiniteNormMoment (volume.withDensity (ENNReal.ofReal ∘ f)) α := by
  rw [hasFiniteNormMoment_iff]
  change Integrable (fun x : V ↦ ‖x‖ ^ α) (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
  rw [integrable_withDensity_iff_integrable_smul₀' hf_meas.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hfα.congr ?_
  filter_upwards [hf0] with x hx
  simp only [ENNReal.toReal_ofReal hx, smul_eq_mul]
  ring

end Moments

section EnergyDistanceDefs

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The energy distance of order `α` between two measures `μ` and `ν` on a normed space:
`2 ∫ ‖x - y‖^α d(μ × ν) - ∫ ‖x - y‖^α d(μ × μ) - ∫ ‖x - y‖^α d(ν × ν)`. -/
def energyDist (α : ℝ) (μ ν : Measure E) : ℝ :=
  2 * (∫ p : E × E, ‖p.1 - p.2‖ ^ α ∂(μ.prod ν)) -
    (∫ p : E × E, ‖p.1 - p.2‖ ^ α ∂(μ.prod μ)) -
    (∫ p : E × E, ‖p.1 - p.2‖ ^ α ∂(ν.prod ν))

lemma energyDist_def (α : ℝ) (μ ν : Measure E) :
    energyDist α μ ν =
      2 * (∫ p : E × E, ‖p.1 - p.2‖ ^ α ∂(μ.prod ν)) -
        (∫ p : E × E, ‖p.1 - p.2‖ ^ α ∂(μ.prod μ)) -
        (∫ p : E × E, ‖p.1 - p.2‖ ^ α ∂(ν.prod ν)) := rfl

@[simp]
theorem energyDist_self (α : ℝ) (μ : Measure E) : energyDist α μ μ = 0 := by
  rw [energyDist_def]; ring

/-- Symmetry of the energy distance: `E_α(μ, ν) = E_α(ν, μ)`. -/
theorem energyDist_symm (α : ℝ) (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    energyDist α μ ν = energyDist α ν μ := by
  rw [energyDist_def, energyDist_def]
  have hswap : ∫ p : E × E, ‖p.1 - p.2‖ ^ α ∂(μ.prod ν) =
      ∫ p : E × E, ‖p.1 - p.2‖ ^ α ∂(ν.prod μ) := by
    rw [← integral_prod_swap (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α)]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [norm_sub_rev])
  rw [hswap]; ring

/-- Invariance of the energy distance under linear isometric equivalences. -/
theorem energyDist_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace E] [BorelSpace F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (α : ℝ) (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    energyDist α (μ.map e) (ν.map e) = energyDist α μ ν := by
  have hemb : MeasurableEmbedding (Prod.map e e : E × E → F × F) :=
    (MeasurableEquiv.prodCongr e.toHomeomorph.toMeasurableEquiv
      e.toHomeomorph.toMeasurableEquiv).measurableEmbedding
  have hprod (ρ₁ ρ₂ : Measure E) [SFinite ρ₁] [SFinite ρ₂] :
      ∫ q : F × F, ‖q.1 - q.2‖ ^ α ∂((ρ₁.map e).prod (ρ₂.map e)) =
        ∫ p : E × E, ‖p.1 - p.2‖ ^ α ∂(ρ₁.prod ρ₂) := by
    rw [Measure.map_prod_map ρ₁ ρ₂ e.continuous.measurable e.continuous.measurable,
      hemb.integral_map]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    change ‖e p.1 - e p.2‖ ^ α = ‖p.1 - p.2‖ ^ α
    rw [← e.map_sub, e.norm_map]
  rw [energyDist_def, energyDist_def, hprod μ ν, hprod μ μ, hprod ν ν]

/-- Translation invariance of the energy distance: `E_α(μ(\cdot - a), ν(\cdot - a)) = E_α(μ, ν)`. -/
theorem energyDist_map_add [BorelSpace E]
    (a : E) (α : ℝ) (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    energyDist α (μ.map (· + a)) (ν.map (· + a)) = energyDist α μ ν := by
  have hemb : MeasurableEmbedding (Prod.map (· + a) (· + a) : E × E → E × E) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.addRight a)
      (MeasurableEquiv.addRight a)).measurableEmbedding
  have hprod (ρ₁ ρ₂ : Measure E) [SFinite ρ₁] [SFinite ρ₂] :
      ∫ q : E × E, ‖q.1 - q.2‖ ^ α ∂((ρ₁.map (· + a)).prod (ρ₂.map (· + a))) =
        ∫ p : E × E, ‖p.1 - p.2‖ ^ α ∂(ρ₁.prod ρ₂) := by
    rw [Measure.map_prod_map ρ₁ ρ₂ (by fun_prop : Continuous fun x : E ↦ x + a).measurable
        (by fun_prop : Continuous fun x : E ↦ x + a).measurable, hemb.integral_map]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    change ‖(p.1 + a) - (p.2 + a)‖ ^ α = ‖p.1 - p.2‖ ^ α
    rw [add_sub_add_right_eq_sub]
  rw [energyDist_def, energyDist_def, hprod μ ν, hprod μ μ, hprod ν ν]

/-- Homogeneity of the energy distance under spatial rescaling (`0 ≤ α`):
`E_α(c_* μ, c_* ν) = |c| ^ α E_α(μ, ν)`. -/
theorem energyDist_map_smul [BorelSpace E] [NormedSpace ℝ E] [SecondCountableTopology E]
    (c : ℝ) {α : ℝ} (hα : 0 ≤ α) (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    energyDist α (μ.map (c • ·)) (ν.map (c • ·)) = |c| ^ α * energyDist α μ ν := by
  let g : E → E := fun x ↦ c • x
  have hm : Measurable g := (continuous_const_smul c).measurable
  have hprod (ρ₁ ρ₂ : Measure E) [SFinite ρ₁] [SFinite ρ₂] :
      ∫ q : E × E, ‖q.1 - q.2‖ ^ α ∂((ρ₁.map g).prod (ρ₂.map g)) =
        |c| ^ α * ∫ p : E × E, ‖p.1 - p.2‖ ^ α ∂(ρ₁.prod ρ₂) := by
    have hae : AEStronglyMeasurable (fun q : E × E ↦ ‖q.1 - q.2‖ ^ α)
        ((ρ₁.prod ρ₂).map (Prod.map g g)) :=
      ((continuous_fst.sub continuous_snd).norm.rpow_const fun _ ↦
        Or.inr hα).aestronglyMeasurable
    rw [Measure.map_prod_map ρ₁ ρ₂ hm hm,
      integral_map (f := fun q : E × E ↦ ‖q.1 - q.2‖ ^ α)
        (Measurable.aemeasurable (hm.prodMap hm)) hae]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    change ‖c • p.1 - c • p.2‖ ^ α = |c| ^ α * ‖p.1 - p.2‖ ^ α
    rw [← smul_sub, norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg c) (norm_nonneg (p.1 - p.2))]
  change energyDist α (μ.map g) (ν.map g) = _
  rw [energyDist_def, energyDist_def, hprod μ ν, hprod μ μ, hprod ν ν]; ring

/-- The normalizing constant `c_{n, α} = α 2^α Γ((n + α) / 2) / (2 π^(n / 2) Γ((2 - α) / 2))`
appearing in the Fourier representation of the energy distance of order `α`. -/
def energyDistConst (n : ℕ) (α : ℝ) : ℝ :=
  α * (2 : ℝ) ^ α * Real.Gamma (((n : ℝ) + α) / 2) /
    (2 * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((2 - α) / 2))

lemma energyDistConst_def (n : ℕ) (α : ℝ) :
    energyDistConst n α =
      α * (2 : ℝ) ^ α * Real.Gamma (((n : ℝ) + α) / 2) /
        (2 * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((2 - α) / 2)) := rfl

/-- Identification of `energyDistConst n α` with `MeasureTheory.fractionalKernelConst n α`. -/
theorem energyDistConst_eq_fractionalKernelConst (n : ℕ) (α : ℝ) :
    energyDistConst n α = MeasureTheory.fractionalKernelConst n α := by
  rw [energyDistConst_def, MeasureTheory.fractionalKernelConst_def]
  have h2 : (2 : ℝ) ^ (α - 1) = (2 : ℝ) ^ α / 2 := by
    rw [Real.rpow_sub two_pos, Real.rpow_one]
  rw [h2, show (2 - α) / 2 = 1 - α / 2 by ring]
  ring

/-- Positivity of the normalizing constant `c_{n, α}` for `0 < α < 2`. -/
theorem energyDistConst_pos (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < energyDistConst n α := by
  rw [energyDistConst_eq_fractionalKernelConst]
  exact MeasureTheory.fractionalKernelConst_pos n hα0 hα2

/-- Exact value of the one-dimensional order-1 normalizing constant: `c_{1, 1} = 1 / π`. -/
theorem energyDistConst_one_one : energyDistConst 1 1 = 1 / Real.pi := by
  rw [energyDistConst_def]
  norm_num [Real.Gamma_one, Real.Gamma_one_half_eq]
  rw [← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  field_simp [Real.pi_ne_zero, Real.sqrt_ne_zero'.mpr Real.pi_pos]
  nlinarith [hsq]

end EnergyDistanceDefs

section DensityForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Product integrability of `‖p.1 - p.2‖ ^ α * (h₁ p.1 * h₂ p.2)` against Lebesgue volume on
`E × E` when `h₁, h₂` and their `α`-weighted norms are integrable. -/
theorem integrable_norm_sub_rpow_mul_prod {α : ℝ} (hα : 0 ≤ α) {h₁ h₂ : E → ℝ}
    (hh₁ : Integrable h₁) (hh₂ : Integrable h₂)
    (hh₁α : Integrable (fun x : E ↦ ‖x‖ ^ α * |h₁ x|))
    (hh₂α : Integrable (fun x : E ↦ ‖x‖ ^ α * |h₂ x|)) :
    Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α * (h₁ p.1 * h₂ p.2)) := by
  rw [Measure.volume_eq_prod E E]
  have hbound : Integrable (fun p : E × E ↦ (2 : ℝ) ^ α *
      ((‖p.1‖ ^ α * |h₁ p.1|) * |h₂ p.2| + |h₁ p.1| * (‖p.2‖ ^ α * |h₂ p.2|)))
      (volume.prod volume) :=
    ((hh₁α.mul_prod hh₂.norm).add (hh₁.norm.mul_prod hh₂α)).const_mul ((2 : ℝ) ^ α)
  refine hbound.mono' ?_ (ae_of_all _ fun p ↦ ?_)
  · exact ((continuous_fst.sub continuous_snd).norm.rpow_const fun _ ↦
      Or.inr hα).aestronglyMeasurable.mul
      (hh₁.aestronglyMeasurable.comp_fst.mul hh₂.aestronglyMeasurable.comp_snd)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]
    calc ‖p.1 - p.2‖ ^ α * (|h₁ p.1| * |h₂ p.2|)
        ≤ ((2 : ℝ) ^ α * (‖p.1‖ ^ α + ‖p.2‖ ^ α)) * (|h₁ p.1| * |h₂ p.2|) := by
          gcongr; exact norm_sub_rpow_le hα
      _ = (2 : ℝ) ^ α *
            ((‖p.1‖ ^ α * |h₁ p.1|) * |h₂ p.2| + |h₁ p.1| * (‖p.2‖ ^ α * |h₂ p.2|)) := by ring

/-- Density formulation of the energy distance of order `α`:
`- ∫_{E × E} ‖x - y‖^α (f(x) - g(x)) (f(y) - g(y)) dx dy`. -/
def energyDistDensity (α : ℝ) (f g : E → ℝ) : ℝ :=
  - ∫ p : E × E, ‖p.1 - p.2‖ ^ α * ((f p.1 - g p.1) * (f p.2 - g p.2))

lemma energyDistDensity_def (α : ℝ) (f g : E → ℝ) :
    energyDistDensity α f g =
      - ∫ p : E × E, ‖p.1 - p.2‖ ^ α * ((f p.1 - g p.1) * (f p.2 - g p.2)) := rfl

@[simp]
theorem energyDistDensity_self (α : ℝ) (f : E → ℝ) : energyDistDensity α f f = 0 := by
  simp [energyDistDensity_def]

theorem energyDistDensity_symm (α : ℝ) (f g : E → ℝ) :
    energyDistDensity α f g = energyDistDensity α g f := by
  rw [energyDistDensity_def, energyDistDensity_def]; congr 2 with p; ring

/-- Expansion of `energyDistDensity` into the three double-integral terms. -/
theorem energyDistDensity_eq_three_terms {α : ℝ} (hα : 0 ≤ α) {f g : E → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hfα : Integrable (fun x : E ↦ ‖x‖ ^ α * |f x|))
    (hgα : Integrable (fun x : E ↦ ‖x‖ ^ α * |g x|)) :
    energyDistDensity α f g =
      2 * (∫ p : E × E, ‖p.1 - p.2‖ ^ α * (f p.1 * g p.2)) -
        (∫ p : E × E, ‖p.1 - p.2‖ ^ α * (f p.1 * f p.2)) -
        (∫ p : E × E, ‖p.1 - p.2‖ ^ α * (g p.1 * g p.2)) := by
  have iff_ := integrable_norm_sub_rpow_mul_prod hα hf hf hfα hfα
  have igg := integrable_norm_sub_rpow_mul_prod hα hg hg hgα hgα
  have ifg := integrable_norm_sub_rpow_mul_prod hα hf hg hfα hgα
  have igf := integrable_norm_sub_rpow_mul_prod hα hg hf hgα hfα
  have hswap : ∫ p : E × E, ‖p.1 - p.2‖ ^ α * (g p.1 * f p.2) =
      ∫ p : E × E, ‖p.1 - p.2‖ ^ α * (f p.1 * g p.2) := by
    rw [Measure.volume_eq_prod E E,
      ← integral_prod_swap (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α * (f p.1 * g p.2))]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [norm_sub_rev, mul_comm])
  have h12 : Integrable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ α * (f p.1 * f p.2) + ‖p.1 - p.2‖ ^ α * (g p.1 * g p.2)) := iff_.add igg
  have h34 : Integrable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ α * (f p.1 * g p.2) + ‖p.1 - p.2‖ ^ α * (g p.1 * f p.2)) := ifg.add igf
  have hdecomp : (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α * ((f p.1 - g p.1) * (f p.2 - g p.2))) =
      fun p : E × E ↦ (‖p.1 - p.2‖ ^ α * (f p.1 * f p.2) + ‖p.1 - p.2‖ ^ α * (g p.1 * g p.2)) -
        (‖p.1 - p.2‖ ^ α * (f p.1 * g p.2) + ‖p.1 - p.2‖ ^ α * (g p.1 * f p.2)) := by
    ext p; ring
  rw [energyDistDensity_def, hdecomp, integral_sub h12 h34, integral_add iff_ igg,
    integral_add ifg igf, hswap]
  ring

/-- Equality between the measure-based `energyDist` and density-based `energyDistDensity` for
nonnegative integrable densities with finite `α`-moments. -/
theorem energyDist_withDensity_eq_energyDistDensity {α : ℝ} (hα : 0 ≤ α) {f g : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf0 : ∀ᵐ x, 0 ≤ f x) (hg0 : ∀ᵐ x, 0 ≤ g x) (hf : Integrable f) (hg : Integrable g)
    (hfα : Integrable (fun x : E ↦ ‖x‖ ^ α * f x))
    (hgα : Integrable (fun x : E ↦ ‖x‖ ^ α * g x)) :
    energyDist α (volume.withDensity (ENNReal.ofReal ∘ f))
        (volume.withDensity (ENNReal.ofReal ∘ g)) =
      energyDistDensity α f g := by
  have hf_abs : Integrable (fun x : E ↦ ‖x‖ ^ α * |f x|) :=
    hfα.congr (by filter_upwards [hf0] with x hx; rw [abs_of_nonneg hx])
  have hg_abs : Integrable (fun x : E ↦ ‖x‖ ^ α * |g x|) :=
    hgα.congr (by filter_upwards [hg0] with x hx; rw [abs_of_nonneg hx])
  have hterm {h₁ h₂ : E → ℝ} (h₁m : AEStronglyMeasurable h₁ volume)
      (h₂m : AEStronglyMeasurable h₂ volume) (h₁0 : ∀ᵐ x, 0 ≤ h₁ x) (h₂0 : ∀ᵐ x, 0 ≤ h₂ x) :
      ∫ p : E × E, ‖p.1 - p.2‖ ^ α ∂((volume.withDensity (ENNReal.ofReal ∘ h₁)).prod
          (volume.withDensity (ENNReal.ofReal ∘ h₂))) =
        ∫ p : E × E, ‖p.1 - p.2‖ ^ α * (h₁ p.1 * h₂ p.2) := by
    have hae₁ : AEMeasurable (ENNReal.ofReal ∘ h₁) volume := h₁m.aemeasurable.ennreal_ofReal
    have hae₂ : AEMeasurable (ENNReal.ofReal ∘ h₂) volume := h₂m.aemeasurable.ennreal_ofReal
    rw [prod_withDensity₀ hae₁ hae₂, ← Measure.volume_eq_prod E E]
    change (∫ p : E × E, ‖p.1 - p.2‖ ^ α
      ∂volume.withDensity fun p ↦ ENNReal.ofReal (h₁ p.1) * ENNReal.ofReal (h₂ p.2)) = _
    have hlt : ∀ᵐ p : E × E, (ENNReal.ofReal (h₁ p.1) * ENNReal.ofReal (h₂ p.2)) < ∞ :=
      ae_of_all _ fun _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have haeprod : AEMeasurable
        (fun p : E × E ↦ ENNReal.ofReal (h₁ p.1) * ENNReal.ofReal (h₂ p.2)) volume := by
      rw [Measure.volume_eq_prod E E]; exact (hae₁.comp_fst).mul (hae₂.comp_snd)
    rw [integral_withDensity_eq_integral_toReal_smul₀ haeprod hlt]
    refine integral_congr_ae ?_
    have h₁_ae : ∀ᵐ p : E × E, 0 ≤ h₁ p.1 := by
      rw [Measure.volume_eq_prod E E]; exact Measure.quasiMeasurePreserving_fst.ae h₁0
    have h₂_ae : ∀ᵐ p : E × E, 0 ≤ h₂ p.2 := by
      rw [Measure.volume_eq_prod E E]; exact Measure.quasiMeasurePreserving_snd.ae h₂0
    filter_upwards [h₁_ae, h₂_ae] with p hp1 hp2
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp1, ENNReal.toReal_ofReal hp2,
      smul_eq_mul]
    ring
  rw [energyDist_def, hterm hf_meas hg_meas hf0 hg0, hterm hf_meas hf_meas hf0 hf0,
    hterm hg_meas hg_meas hg0 hg0, energyDistDensity_eq_three_terms hα hf hg hf_abs hg_abs]

end DensityForm

section CharacteristicFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Angular-frequency characteristic function `ξ ↦ ∫ exp(-i ⟪x, ξ⟫) dμ(x)` of a measure `μ`. -/
def paperCharFunND (μ : Measure E) (ξ : E) : ℂ :=
  ∫ x : E, Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) ∂μ

lemma paperCharFunND_def (μ : Measure E) (ξ : E) :
    paperCharFunND μ ξ = ∫ x : E, Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) ∂μ := rfl

@[simp]
lemma paperCharFunND_zero (μ : Measure E) :
    paperCharFunND μ 0 = (μ.real Set.univ : ℂ) := by
  simp [paperCharFunND_def, Measure.real]

lemma norm_paperCharFunND_le (μ : Measure E) (ξ : E) :
    ‖paperCharFunND μ ξ‖ ≤ μ.real Set.univ := by
  rw [paperCharFunND_def]
  calc ‖∫ x : E, Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) ∂μ‖
      ≤ ∫ x : E, ‖Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ)))‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ _ : E, (1 : ℝ) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [Complex.norm_exp]; simp
    _ = μ.real Set.univ := by simp

theorem continuous_paperCharFunND [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] : Continuous (paperCharFunND μ) := by
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro ξ
    exact (by fun_prop : Continuous fun x : E ↦
      Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ)))).aestronglyMeasurable
  · intro ξ; exact ae_of_all _ fun x ↦ by rw [Complex.norm_exp]; simp
  · exact ae_of_all _ fun x ↦ by fun_prop

/-- Angular-frequency Fourier transform `ξ ↦ ∫ exp(-i ⟪x, ξ⟫) f(x) dx` of a density `f`. -/
def paperCharFunDensity [FiniteDimensional ℝ E] [BorelSpace E] (f : E → ℝ) (ξ : E) : ℂ :=
  ∫ x : E, Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) * (f x : ℂ)

lemma paperCharFunDensity_def [FiniteDimensional ℝ E] [BorelSpace E] (f : E → ℝ) (ξ : E) :
    paperCharFunDensity f ξ =
      ∫ x : E, Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) * (f x : ℂ) := rfl

/-- Relating `paperCharFunDensity f ξ` to Mathlib's `𝓕`. -/
theorem paperCharFunDensity_eq_fourier [FiniteDimensional ℝ E] [BorelSpace E]
    (f : E → ℝ) (ξ : E) :
    paperCharFunDensity f ξ = 𝓕 (fun x : E ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ • ξ) := by
  rw [paperCharFunDensity_def, ← TauCeti.integral_exp_smul_eq_fourier]
  congr 1 with x; rw [smul_eq_mul, mul_comm Complex.I]

/-- Relating `paperCharFunND` of an absolutely continuous measure to `paperCharFunDensity`. -/
theorem paperCharFunND_withDensity_eq_paperCharFunDensity [FiniteDimensional ℝ E] [BorelSpace E]
    {f : E → ℝ} (hf_meas : AEStronglyMeasurable f volume) (hf0 : ∀ᵐ x, 0 ≤ f x) (ξ : E) :
    paperCharFunND (volume.withDensity (ENNReal.ofReal ∘ f)) ξ = paperCharFunDensity f ξ := by
  rw [paperCharFunND_def, paperCharFunDensity_def]
  change (∫ x : E, Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ)))
    ∂volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf_meas.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hf0] with x hx
  simp only [ENNReal.toReal_ofReal hx, Complex.real_smul]
  ring

/-- Relating `paperCharFunND` to Mathlib's `MeasureTheory.charFun`. -/
lemma paperCharFunND_eq_charFun_neg (μ : Measure E) (ξ : E) :
    paperCharFunND μ ξ = charFun μ (-ξ) := by
  rw [paperCharFunND_def, charFun_apply]
  congr 1 with x
  congr 1
  rw [inner_neg_right, Complex.ofReal_neg, neg_mul, mul_comm Complex.I]

/-- Scaling property of `paperCharFunND` under pushforward by `c • ·`. -/
theorem paperCharFunND_map_smul [BorelSpace E] (μ : Measure E) (c : ℝ) (ξ : E) :
    paperCharFunND (μ.map (c • ·)) ξ = paperCharFunND μ (c • ξ) := by
  simp only [paperCharFunND_eq_charFun_neg, charFun_map_smul, smul_neg]

/-- Translation property of `paperCharFunND` under pushforward by `· + a`. -/
theorem paperCharFunND_map_add [BorelSpace E] (μ : Measure E) (a ξ : E) :
    paperCharFunND (μ.map (· + a)) ξ =
      Complex.exp (-(Complex.I * (⟪a, ξ⟫ : ℂ))) * paperCharFunND μ ξ := by
  rw [paperCharFunND_eq_charFun_neg, charFun_map_add_const, ← paperCharFunND_eq_charFun_neg,
    mul_comm (paperCharFunND μ ξ)]
  congr 2
  rw [inner_neg_right, Complex.ofReal_neg, neg_mul, mul_comm Complex.I]

end CharacteristicFunction

section SubordinationProof

private lemma integrable_and_integral_eq_of_lintegral_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {C : ℝ} (hf_m : AEStronglyMeasurable f μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hC : 0 ≤ C)
    (hl : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal C) :
    Integrable f μ ∧ ∫ x, f x ∂μ = C := by
  have hi : Integrable f μ :=
    ⟨hf_m, by rw [hasFiniteIntegral_iff_ofReal hf_nn, hl]; exact ENNReal.ofReal_lt_top⟩
  have hev := ofReal_integral_eq_lintegral_ofReal hi hf_nn
  rw [hl] at hev
  exact ⟨hi, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hf_nn) hC).mp hev⟩

private lemma integral_rpow_mul_one_sub_exp_Ioi {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr : 0 ≤ r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-1 - a) * (1 - Real.exp (-(r * t)))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-1 - a) * (1 - Real.exp (-(r * t))) =
        Real.Gamma (1 - a) / a * r ^ a := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp [Real.zero_rpow ha0.ne']
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hint_u (t : ℝ) : ∫ u in Ioo 0 r, t * Real.exp (-(u * t)) = 1 - Real.exp (-(r * t)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrpos.le]
    have hd : ∀ u ∈ Set.uIcc 0 r,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-(s * t))) (t * Real.exp (-(u * t))) u := fun u _ ↦ by
      simpa [neg_mul, mul_comm] using (((hasDerivAt_id u).mul_const t).fun_neg.exp).fun_neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ ↦ t * Real.exp (-(u * t))).intervalIntegrable 0 r)]
    simp [sub_eq_add_neg, add_comm]
  have htonelli : ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (-1 - a) * (1 - Real.exp (-(r * t)))) =
        ENNReal.ofReal (Real.Gamma (1 - a) / a * r ^ a) := by
    have hstep1 : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (-1 - a) * (1 - Real.exp (-(r * t)))) =
          ∫⁻ u in Ioo 0 r, ENNReal.ofReal (t ^ (-a) * Real.exp (-(u * t))) := by
      intro t (ht : 0 < t)
      have h_int : IntegrableOn (fun u ↦ t ^ (-1 - a) * (t * Real.exp (-(u * t)))) (Ioo 0 r) :=
        ((by fun_prop : Continuous fun u : ℝ ↦
          t ^ (-1 - a) * (t * Real.exp (-(u * t)))).continuousOn).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      rw [show t ^ (-1 - a) * (1 - Real.exp (-(r * t))) =
          ∫ u in Ioo 0 r, t ^ (-1 - a) * (t * Real.exp (-(u * t))) by
          rw [integral_const_mul, hint_u t],
        ofReal_integral_eq_lintegral_ofReal h_int
          (ae_of_all _ fun u ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
            (mul_nonneg ht.le (Real.exp_pos _).le))]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [← mul_assoc, show t ^ (-1 - a) * t = t ^ (-a) by
        rw [show t ^ (-1 - a) * t = t ^ (-1 - a) * t ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add ht]
        ring_nf]
    rw [setLIntegral_congr_fun measurableSet_Ioi hstep1, lintegral_lintegral_swap
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (p.1 ^ (-a) * Real.exp (-(p.2 * p.1)))).aemeasurable]
    have hinner : ∀ u ∈ Ioo (0 : ℝ) r,
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-a) * Real.exp (-(u * t))) =
          ENNReal.ofReal (Real.Gamma (1 - a) * u ^ (a - 1)) := by
      intro u hu
      have hu0 : 0 < u := hu.1
      have hi : IntegrableOn (fun t : ℝ ↦ t ^ (-a) * Real.exp (-(u * t))) (Ioi 0) := by
        simpa [sub_eq_add_neg, add_comm] using
          TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1 - a) (r := u) h1a hu0
      have heval : ∫ t in Ioi (0 : ℝ), t ^ (-a) * Real.exp (-(u * t)) =
          Real.Gamma (1 - a) * u ^ (a - 1) := by
        have h := Real.integral_rpow_mul_exp_neg_mul_Ioi h1a hu0
        rw [show (1 - a) - 1 = -a by ring] at h
        rw [h, one_div, Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le]; ring_nf
      rw [← ofReal_integral_eq_lintegral_ofReal hi, heval]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
    have hi_u : IntegrableOn (fun u : ℝ ↦ Real.Gamma (1 - a) * u ^ (a - 1)) (Ioo 0 r) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hrpos).mpr (by linarith)).const_mul _
    have heval_u : ∫ u in Ioo (0 : ℝ) r, Real.Gamma (1 - a) * u ^ (a - 1) =
        Real.Gamma (1 - a) / a * r ^ a := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hrpos.le,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < a - 1)),
        show a - 1 + 1 = a by ring, Real.zero_rpow ha0.ne', sub_zero]
      ring
    rw [← ofReal_integral_eq_lintegral_ofReal hi_u, heval_u]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_nonneg (Real.Gamma_pos_of_pos h1a).le (Real.rpow_nonneg hu.1.le _)
  refine integrable_and_integral_eq_of_lintegral_ofReal
    ((by fun_prop : Measurable fun t : ℝ ↦
      t ^ (-1 - a) * (1 - Real.exp (-(r * t)))).aestronglyMeasurable) ?_ ?_ htonelli
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg (Real.rpow_nonneg ht.le _)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
  · exact mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos h1a).le ha0.le) (Real.rpow_nonneg hr a)

private lemma integral_rpow_mul_one_sub_exp_div_Ioi {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (d : ℝ) (hd : 0 ≤ d) :
    IntegrableOn (fun s : ℝ ↦ (Real.pi / s) ^ ((n : ℝ) / 2) * s ^ (((n : ℝ) + α) / 2 - 1) *
        (1 - Real.exp (-d ^ 2 / (4 * s)))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (Real.pi / s) ^ ((n : ℝ) / 2) * s ^ (((n : ℝ) + α) / 2 - 1) *
          (1 - Real.exp (-d ^ 2 / (4 * s))) =
        (2 * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((2 - α) / 2) / (α * (2 : ℝ) ^ α)) *
          d ^ α := by
  obtain ⟨hi0, hev0⟩ := integral_rpow_mul_one_sub_exp_Ioi (half_pos hα0) (by linarith)
    (by positivity : 0 ≤ d ^ 2 / 4)
  have hcomp_i := (integrableOn_Ioi_comp_rpow_iff (p := -1) (fun t : ℝ ↦
    t ^ (-1 - α / 2) * (1 - Real.exp (-(d ^ 2 / 4 * t)))) (by norm_num)).mpr hi0
  have heq_on :
      EqOn (fun s : ℝ ↦ (Real.pi / s) ^ ((n : ℝ) / 2) * s ^ (((n : ℝ) + α) / 2 - 1) *
          (1 - Real.exp (-d ^ 2 / (4 * s))))
        (fun s : ℝ ↦ Real.pi ^ ((n : ℝ) / 2) * ((|-1| * s ^ ((-1 : ℝ) - 1)) •
          ((s ^ (-1 : ℝ)) ^ (-1 - α / 2) * (1 - Real.exp (-(d ^ 2 / 4 * s ^ (-1 : ℝ)))))))
        (Ioi 0) := by
    intro s (hs : 0 < s)
    simp only [smul_eq_mul, abs_neg, abs_one, one_mul, Real.rpow_neg_one]
    have hpow1 : (Real.pi / s) ^ ((n : ℝ) / 2) =
        Real.pi ^ ((n : ℝ) / 2) * s ^ (-((n : ℝ) / 2)) := by
      rw [Real.div_rpow Real.pi_pos.le hs.le, Real.rpow_neg hs.le, div_eq_mul_inv]
    have hpow2 : s ^ (-((n : ℝ) / 2)) * s ^ (((n : ℝ) + α) / 2 - 1) = s ^ (α / 2 - 1) := by
      rw [← Real.rpow_add hs]; congr 1; ring
    have hpow3 : s ^ ((-1 : ℝ) - 1) * (s⁻¹) ^ (-1 - α / 2) = s ^ (α / 2 - 1) := by
      rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]; congr 1; ring
    calc (Real.pi / s) ^ ((n : ℝ) / 2) * s ^ (((n : ℝ) + α) / 2 - 1) *
            (1 - Real.exp (-d ^ 2 / (4 * s)))
        = Real.pi ^ ((n : ℝ) / 2) * ((s ^ (-((n : ℝ) / 2)) * s ^ (((n : ℝ) + α) / 2 - 1)) *
            (1 - Real.exp (-d ^ 2 / (4 * s)))) := by rw [hpow1]; ring
      _ = Real.pi ^ ((n : ℝ) / 2) * ((s ^ ((-1 : ℝ) - 1) * (s⁻¹) ^ (-1 - α / 2)) *
            (1 - Real.exp (-(d ^ 2 / 4 * s⁻¹)))) := by
          rw [hpow2, ← hpow3, show -d ^ 2 / (4 * s) = -(d ^ 2 / 4 * s⁻¹) by ring]
      _ = Real.pi ^ ((n : ℝ) / 2) * (s ^ ((-1 : ℝ) - 1) *
            ((s⁻¹) ^ (-1 - α / 2) * (1 - Real.exp (-(d ^ 2 / 4 * s⁻¹))))) := by ring
  refine ⟨IntegrableOn.congr_fun (hcomp_i.const_mul (Real.pi ^ ((n : ℝ) / 2)))
    heq_on.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq_on, integral_const_mul,
    integral_comp_rpow_Ioi (fun t : ℝ ↦ t ^ (-1 - α / 2) * (1 - Real.exp (-(d ^ 2 / 4 * t))))
      (p := -1) (by norm_num), hev0]
  have hrpow_d : (d ^ 2 / 4) ^ (α / 2) = d ^ α / (2 : ℝ) ^ α := by
    rw [show d ^ 2 / 4 = (d / 2) ^ (2 : ℕ) by ring, ← Real.rpow_natCast (d / 2) 2,
      ← Real.rpow_mul (div_nonneg hd zero_le_two), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero, Real.div_rpow hd zero_le_two]
  rw [hrpow_d, show (1 - α / 2 : ℝ) = (2 - α) / 2 by ring]; ring

private lemma integral_cexp_neg_inner_mul_rexp_neg_mul_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 < s) (z : E) :
    ∫ ξ : E, Complex.exp (-(Complex.I * (⟪z, ξ⟫ : ℂ))) * (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ) =
      (((Real.pi / s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖z‖ ^ 2 / (4 * s)) : ℝ) : ℂ) := by
  have hfour :
      ∫ ξ : E, Complex.exp (-(Complex.I * (⟪z, ξ⟫ : ℂ))) * (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ) =
        𝓕 (fun ξ : E ↦ Complex.exp (-(s : ℂ) * ‖ξ‖ ^ 2)) ((2 * Real.pi)⁻¹ • z) := by
    rw [← TauCeti.integral_exp_smul_eq_fourier]
    congr 1 with ξ
    rw [smul_eq_mul, real_inner_comm z ξ, mul_comm Complex.I, Complex.ofReal_exp]
    congr 2; push_cast; ring
  rw [hfour, fourier_gaussian_innerProductSpace (show 0 < (s : ℂ).re from hs)]
  have hpi_s : ((Real.pi : ℂ) / s) ^ (Module.finrank ℝ E / 2 : ℂ) =
      (((Real.pi / s) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]; congr 1; push_cast; rfl
  have hexp : Complex.exp (-(Real.pi : ℂ) ^ 2 * ‖(2 * Real.pi)⁻¹ • z‖ ^ 2 / s) =
      ((Real.exp (-‖z‖ ^ 2 / (4 * s)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hs.ne']
    ring
  rw [hpi_s, hexp, Complex.ofReal_mul]

private lemma integrable_rexp_neg_mul_sq_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 < s) : Integrable (fun ξ : E ↦ Real.exp (-s * ‖ξ‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := (s : ℂ)) (by simpa using hs) 0 0
  have heq : (fun ξ : E ↦ Real.exp (-s * ‖ξ‖ ^ 2)) =
      fun ξ : E ↦ (Complex.exp (-(s : ℂ) * ‖ξ‖ ^ 2 + 0 * (⟪(0 : E), ξ⟫ : ℂ))).re := by
    ext ξ
    rw [zero_mul, add_zero, show -(s : ℂ) * (‖ξ‖ : ℂ) ^ 2 = ((-s * ‖ξ‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [heq]; exact Complex.reCLM.integrable_comp h

private lemma integral_paperCharFunND_mul_conj_exp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ρ₁ ρ₂ : Measure E) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {s : ℝ} (hs : 0 < s) :
    ∫ ξ : E, (paperCharFunND ρ₁ ξ * starRingEnd ℂ (paperCharFunND ρ₂ ξ)).re *
        Real.exp (-s * ‖ξ‖ ^ 2) =
      (Real.pi / s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        ∫ p : E × E, Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ∂(ρ₁.prod ρ₂) := by
  have hint_s := integrable_rexp_neg_mul_sq_norm (E := E) hs
  let F : (E × E) × E → ℂ := fun q ↦
    Complex.exp (-(Complex.I * (⟪q.1.1 - q.1.2, q.2⟫ : ℂ))) * (Real.exp (-s * ‖q.2‖ ^ 2) : ℂ)
  have hF_int : Integrable F ((ρ₁.prod ρ₂).prod volume) := by
    refine (hint_s.comp_snd (ρ₁.prod ρ₂)).mono'
      ((by fun_prop : Continuous F).aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(Complex.I * (⟪q.1.1 - q.1.2, q.2⟫ : ℂ))).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hswap := (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int)
  have hleft :
      ∫ p : E × E, ∫ ξ : E, F (p, ξ) ∂volume ∂(ρ₁.prod ρ₂) =
        (((Real.pi / s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          ∫ p : E × E, Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ∂(ρ₁.prod ρ₂) : ℝ) : ℂ) := by
    have hinner (p : E × E) : ∫ ξ : E, F (p, ξ) =
        (((Real.pi / s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) : ℝ) : ℂ) :=
      integral_cexp_neg_inner_mul_rexp_neg_mul_sq hs (p.1 - p.2)
    simp_rw [hinner, Complex.ofReal_mul]
    rw [integral_const_mul, integral_complex_ofReal]
  have hright :
      ∫ ξ : E, ∫ p : E × E, F (p, ξ) ∂(ρ₁.prod ρ₂) =
        ∫ ξ : E, (paperCharFunND ρ₁ ξ * starRingEnd ℂ (paperCharFunND ρ₂ ξ)) *
          (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hsplit : (fun p : E × E ↦ F (p, ξ)) = fun p : E × E ↦
        (Complex.exp (-(Complex.I * (⟪p.1, ξ⟫ : ℂ))) *
          Complex.exp (Complex.I * (⟪p.2, ξ⟫ : ℂ))) * (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ) := by
      ext p; dsimp only [F]
      rw [inner_sub_left, Complex.ofReal_sub, mul_sub, neg_sub, sub_eq_add_neg,
        add_comm (Complex.I * (⟪p.2, ξ⟫ : ℂ)), Complex.exp_add, neg_mul]
    dsimp only
    rw [hsplit, integral_mul_const,
      integral_prod_mul (fun x : E ↦ Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))))
        (fun y : E ↦ Complex.exp (Complex.I * (⟪y, ξ⟫ : ℂ))),
      paperCharFunND_def, paperCharFunND_def]
    congr 2; rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring_nf
  have hC := hright.symm.trans (hswap.symm.trans hleft)
  have hint_c : Integrable (fun ξ : E ↦
      (paperCharFunND ρ₁ ξ * starRingEnd ℂ (paperCharFunND ρ₂ ξ)) *
        (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ)) := by
    refine hint_s.mono' (((continuous_paperCharFunND ρ₁).mul
      (Complex.continuous_conj.comp (continuous_paperCharFunND ρ₂))).mul
      (Complex.continuous_ofReal.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_conj]
    have h1 : ‖paperCharFunND ρ₁ ξ‖ ≤ 1 := by
      simpa [Measure.real] using norm_paperCharFunND_le ρ₁ ξ
    have h2 : ‖paperCharFunND ρ₂ ξ‖ ≤ 1 := by
      simpa [Measure.real] using norm_paperCharFunND_le ρ₂ ξ
    calc ‖paperCharFunND ρ₁ ξ‖ * ‖paperCharFunND ρ₂ ξ‖ * Real.exp (-s * ‖ξ‖ ^ 2)
        ≤ 1 * 1 * Real.exp (-s * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) (Real.exp_pos _).le
      _ = Real.exp (-s * ‖ξ‖ ^ 2) := by ring
  have hre := congrArg Complex.re hC
  change Complex.reCLM (∫ ξ : E, (paperCharFunND ρ₁ ξ * starRingEnd ℂ (paperCharFunND ρ₂ ξ)) *
    (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ)) = _ at hre
  rw [← Complex.reCLM.integral_comp_comm hint_c] at hre
  refine (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)).trans (hre.trans (Complex.ofReal_re _))
  conv_rhs =>
    rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]

private lemma integral_norm_sub_paperCharFunND_sq_mul_exp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 < s) :
    ∫ ξ : E, ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2) =
      (Real.pi / s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (2 * (∫ p : E × E, 1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ∂(μ.prod ν)) -
          (∫ p : E × E, 1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ∂(μ.prod μ)) -
          (∫ p : E × E, 1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ∂(ν.prod ν))) := by
  have hint_s := integrable_rexp_neg_mul_sq_norm (E := E) hs
  have hint_term (ρ₁ ρ₂ : Measure E) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
      Integrable (fun ξ : E ↦
        (paperCharFunND ρ₁ ξ * starRingEnd ℂ (paperCharFunND ρ₂ ξ)).re *
          Real.exp (-s * ‖ξ‖ ^ 2)) := by
    refine hint_s.mono' ((Complex.continuous_re.comp ((continuous_paperCharFunND ρ₁).mul
      (Complex.continuous_conj.comp (continuous_paperCharFunND ρ₂)))).mul
      (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have h1 : ‖paperCharFunND ρ₁ ξ‖ ≤ 1 := by
      simpa [Measure.real] using norm_paperCharFunND_le ρ₁ ξ
    have h2 : ‖paperCharFunND ρ₂ ξ‖ ≤ 1 := by
      simpa [Measure.real] using norm_paperCharFunND_le ρ₂ ξ
    have hre_le : |(paperCharFunND ρ₁ ξ * starRingEnd ℂ (paperCharFunND ρ₂ ξ)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (by
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    exact mul_le_of_le_one_left (Real.exp_pos _).le hre_le
  have h12 : Integrable (fun ξ : E ↦
      (paperCharFunND μ ξ * starRingEnd ℂ (paperCharFunND μ ξ)).re * Real.exp (-s * ‖ξ‖ ^ 2) +
      (paperCharFunND ν ξ * starRingEnd ℂ (paperCharFunND ν ξ)).re * Real.exp (-s * ‖ξ‖ ^ 2)) :=
    (hint_term μ μ).add (hint_term ν ν)
  have h3 := (hint_term μ ν).const_mul 2
  have hexpand :
      (fun ξ : E ↦ ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2)) =
        fun ξ : E ↦
          ((paperCharFunND μ ξ * starRingEnd ℂ (paperCharFunND μ ξ)).re *
              Real.exp (-s * ‖ξ‖ ^ 2) +
            (paperCharFunND ν ξ * starRingEnd ℂ (paperCharFunND ν ξ)).re *
              Real.exp (-s * ‖ξ‖ ^ 2)) -
          2 * ((paperCharFunND μ ξ * starRingEnd ℂ (paperCharFunND ν ξ)).re *
            Real.exp (-s * ‖ξ‖ ^ 2)) := by
    ext ξ
    have hsq : ∀ z w : ℂ, ‖z - w‖ ^ 2 =
        (z * starRingEnd ℂ z).re + (w * starRingEnd ℂ w).re - 2 * (z * starRingEnd ℂ w).re := by
      intro z w; rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hsq]; ring
  rw [hexpand, integral_sub h12 h3, integral_add (hint_term μ μ) (hint_term ν ν),
    integral_const_mul, integral_paperCharFunND_mul_conj_exp μ μ hs,
    integral_paperCharFunND_mul_conj_exp ν ν hs,
    integral_paperCharFunND_mul_conj_exp μ ν hs]
  have hone_sub (P : Measure (E × E)) [IsProbabilityMeasure P] :
      ∫ p : E × E, 1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ∂P =
        1 - ∫ p : E × E, Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ∂P := by
    have hi : Integrable (fun p : E × E ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s))) P := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous fun p : E × E ↦
          Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s))).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    rw [integral_sub (integrable_const 1) hi, integral_const, smul_eq_mul, mul_one]
    simp [Measure.real]
  rw [hone_sub (μ.prod ν), hone_sub (μ.prod μ), hone_sub (ν.prod ν)]
  ring

private lemma hP_side_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (P : Measure (E × E)) [IsProbabilityMeasure P]
    (hP : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ α) P) :
    let n := Module.finrank ℝ E
    let K := 2 * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((2 - α) / 2) / (α * (2 : ℝ) ^ α)
    IntegrableOn (fun s : ℝ ↦ s ^ (((n : ℝ) + α) / 2 - 1) *
        ((Real.pi / s) ^ ((n : ℝ) / 2) *
          ∫ p : E × E, 1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ∂P)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), s ^ (((n : ℝ) + α) / 2 - 1) *
          ((Real.pi / s) ^ ((n : ℝ) / 2) *
            ∫ p : E × E, 1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ∂P) =
        K * ∫ p : E × E, ‖p.1 - p.2‖ ^ α ∂P := by
  intro n K
  have hK_pos : 0 < K := by positivity
  have htonelli :
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (((n : ℝ) + α) / 2 - 1) *
          ((Real.pi / s) ^ ((n : ℝ) / 2) *
            ∫ p : E × E, 1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ∂P)) =
        ENNReal.ofReal (K * ∫ p : E × E, ‖p.1 - p.2‖ ^ α ∂P) := by
    have hinner_s : ∀ s ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (((n : ℝ) + α) / 2 - 1) * ((Real.pi / s) ^ ((n : ℝ) / 2) *
          ∫ p : E × E, 1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ∂P)) =
          ∫⁻ p : E × E, ENNReal.ofReal ((Real.pi / s) ^ ((n : ℝ) / 2) *
            s ^ (((n : ℝ) + α) / 2 - 1) * (1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)))) ∂P := by
      intro s (hs : 0 < s)
      have hsub_nn (p : E × E) : 0 ≤ 1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      have hi_p : Integrable (fun p : E × E ↦ (Real.pi / s) ^ ((n : ℝ) / 2) *
          s ^ (((n : ℝ) + α) / 2 - 1) * (1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)))) P := by
        refine (integrable_const ((Real.pi / s) ^ ((n : ℝ) / 2) *
          s ^ (((n : ℝ) + α) / 2 - 1) * 1)).mono' (by fun_prop : Continuous fun p : E × E ↦
            (Real.pi / s) ^ ((n : ℝ) / 2) * s ^ (((n : ℝ) + α) / 2 - 1) *
              (1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)))).aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg hs.le _)) (hsub_nn p))]
        have hle1 : 1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ≤ 1 := by
          linarith [Real.exp_pos (-‖p.1 - p.2‖ ^ 2 / (4 * s))]
        gcongr
      rw [show s ^ (((n : ℝ) + α) / 2 - 1) * ((Real.pi / s) ^ ((n : ℝ) / 2) *
          ∫ p : E × E, 1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ∂P) =
          ∫ p : E × E, (Real.pi / s) ^ ((n : ℝ) / 2) * s ^ (((n : ℝ) + α) / 2 - 1) *
            (1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s))) ∂P by
          rw [← mul_assoc, mul_comm (s ^ (((n : ℝ) + α) / 2 - 1)), ← integral_const_mul],
        ofReal_integral_eq_lintegral_ofReal hi_p (ae_of_all _ fun p ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_nonneg hs.le _)) (hsub_nn p))]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_s, lintegral_lintegral_swap
      (by fun_prop : Measurable fun q : ℝ × (E × E) ↦ ENNReal.ofReal
        ((Real.pi / q.1) ^ ((n : ℝ) / 2) * q.1 ^ (((n : ℝ) + α) / 2 - 1) *
          (1 - Real.exp (-‖q.2.1 - q.2.2‖ ^ 2 / (4 * q.1))))).aemeasurable]
    have hinner_p (p : E × E) :
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((Real.pi / s) ^ ((n : ℝ) / 2) *
            s ^ (((n : ℝ) + α) / 2 - 1) * (1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)))) =
          ENNReal.ofReal (K * ‖p.1 - p.2‖ ^ α) := by
      obtain ⟨hi_s, hev_s⟩ :=
        integral_rpow_mul_one_sub_exp_div_Ioi (n := n) hα0 hα2 ‖p.1 - p.2‖ (norm_nonneg _)
      rw [← ofReal_integral_eq_lintegral_ofReal hi_s, hev_s]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg hs.le _)) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
    simp_rw [hinner_p]
    rw [← ofReal_integral_eq_lintegral_ofReal (hP.const_mul K), integral_const_mul]
    exact ae_of_all _ fun p ↦ mul_nonneg hK_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ s ^ (((n : ℝ) + α) / 2 - 1) *
      ((Real.pi / s) ^ ((n : ℝ) / 2) *
        ∫ p : E × E, 1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ∂P))
      (volume.restrict (Ioi 0)) := by
    have hm_prod : StronglyMeasurable (Function.uncurry fun (s : ℝ) (p : E × E) ↦
        s ^ (((n : ℝ) + α) / 2 - 1) * ((Real.pi / s) ^ ((n : ℝ) / 2) *
          (1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s))))) :=
      (by fun_prop : Measurable fun q : ℝ × (E × E) ↦ q.1 ^ (((n : ℝ) + α) / 2 - 1) *
        ((Real.pi / q.1) ^ ((n : ℝ) / 2) *
          (1 - Real.exp (-‖q.2.1 - q.2.2‖ ^ 2 / (4 * q.1))))).stronglyMeasurable
    rw [show (fun s : ℝ ↦ s ^ (((n : ℝ) + α) / 2 - 1) * ((Real.pi / s) ^ ((n : ℝ) / 2) *
        ∫ p : E × E, 1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ∂P)) =
        fun s : ℝ ↦ ∫ p : E × E, s ^ (((n : ℝ) + α) / 2 - 1) * ((Real.pi / s) ^ ((n : ℝ) / 2) *
          (1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)))) ∂P by
        ext s; rw [← integral_const_mul, ← integral_const_mul]]
    exact hm_prod.integral_prod_right.aestronglyMeasurable
  refine integrable_and_integral_eq_of_lintegral_ofReal hmeas ?_ ?_ htonelli
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact mul_nonneg (Real.rpow_nonneg hs.le _) (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (integral_nonneg fun p ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))))
  · exact mul_nonneg hK_pos.le (integral_nonneg fun p ↦ Real.rpow_nonneg (norm_nonneg _) _)

end SubordinationProof

section FourierRepresentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lintegral_s_norm_sub_paperCharFunND {α : ℝ} (hα0 : 0 < α)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Nontrivial E] :
    let n := Module.finrank ℝ E
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (((n : ℝ) + α) / 2 - 1) *
        ∫ ξ : E, ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2)) =
      ENNReal.ofReal (Real.Gamma (((n : ℝ) + α) / 2)) *
        ∫⁻ ξ : E, ENNReal.ofReal (‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 /
          ‖ξ‖ ^ ((n : ℝ) + α)) := by
  intro n
  have hna_pos : 0 < ((n : ℝ) + α) / 2 := by positivity
  have hΓna : 0 < Real.Gamma (((n : ℝ) + α) / 2) := Real.Gamma_pos_of_pos hna_pos
  have hinner_s : ∀ s ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ (((n : ℝ) + α) / 2 - 1) *
        ∫ ξ : E, ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2)) =
        ∫⁻ ξ : E, ENNReal.ofReal (s ^ (((n : ℝ) + α) / 2 - 1) *
          ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2)) := by
    intro s (hs : 0 < s)
    have hint_ξ : Integrable (fun ξ : E ↦ s ^ (((n : ℝ) + α) / 2 - 1) *
        ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2)) := by
      refine ((integrable_rexp_neg_mul_sq_norm (E := E) hs).const_mul
        (4 * s ^ (((n : ℝ) + α) / 2 - 1))).mono'
        ((((by fun_prop : Continuous fun _ : E ↦ s ^ (((n : ℝ) + α) / 2 - 1)).mul
          ((continuous_norm.comp ((continuous_paperCharFunND μ).sub
            (continuous_paperCharFunND ν))).pow 2)).mul (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (sq_nonneg _))
        (Real.exp_pos _).le)]
      have hdiff : ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ≤ 2 := by
        have h1 : ‖paperCharFunND μ ξ‖ ≤ 1 := by
          simpa [Measure.real] using norm_paperCharFunND_le μ ξ
        have h2 : ‖paperCharFunND ν ξ‖ ≤ 1 := by
          simpa [Measure.real] using norm_paperCharFunND_le ν ξ
        exact (norm_sub_le _ _).trans (by linarith)
      have hsq : ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (paperCharFunND μ ξ - paperCharFunND ν ξ)]
      calc s ^ (((n : ℝ) + α) / 2 - 1) * ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 *
            Real.exp (-s * ‖ξ‖ ^ 2)
          ≤ s ^ (((n : ℝ) + α) / 2 - 1) * 4 * Real.exp (-s * ‖ξ‖ ^ 2) := by gcongr
        _ = 4 * s ^ (((n : ℝ) + α) / 2 - 1) * Real.exp (-s * ‖ξ‖ ^ 2) := by ring
    rw [show s ^ (((n : ℝ) + α) / 2 - 1) *
        ∫ ξ : E, ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2) =
        ∫ ξ : E, s ^ (((n : ℝ) + α) / 2 - 1) *
          ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2) by
        rw [← integral_const_mul]; congr 1 with ξ; ring,
      ofReal_integral_eq_lintegral_ofReal hint_ξ (ae_of_all _ fun ξ ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (sq_nonneg _)) (Real.exp_pos _).le)]
  have hm : Measurable (fun q : ℝ × E ↦ ENNReal.ofReal (q.1 ^ (((n : ℝ) + α) / 2 - 1) *
      ‖paperCharFunND μ q.2 - paperCharFunND ν q.2‖ ^ 2 * Real.exp (-q.1 * ‖q.2‖ ^ 2))) := by
    have hcont : Continuous (fun q : ℝ × E ↦
        ‖paperCharFunND μ q.2 - paperCharFunND ν q.2‖ ^ 2) :=
      (continuous_norm.comp (((continuous_paperCharFunND μ).comp continuous_snd).sub
        ((continuous_paperCharFunND ν).comp continuous_snd))).pow 2
    exact ENNReal.measurable_ofReal.comp
      (((measurable_fst.pow_const _).mul hcont.measurable).mul
        ((measurable_fst.neg.mul
          ((continuous_norm.comp continuous_snd).measurable.pow_const 2)).exp))
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_s, lintegral_lintegral_swap hm.aemeasurable]
  have hinner_ξ : ∀ᵐ ξ ∂(volume : Measure E),
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (((n : ℝ) + α) / 2 - 1) *
          ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2)) =
        ENNReal.ofReal (Real.Gamma (((n : ℝ) + α) / 2)) *
          ENNReal.ofReal (‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with ξ (hξ : ξ ≠ 0)
    have hr : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    have hi_s : IntegrableOn (fun s : ℝ ↦ s ^ (((n : ℝ) + α) / 2 - 1) *
        ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2)) (Ioi 0) :=
      IntegrableOn.congr_fun
        ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hna_pos hr).const_mul
          (‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2))
        (fun s _ ↦ by rw [neg_mul, mul_comm s]; ring) measurableSet_Ioi
    have heval_s : ∫ s in Ioi (0 : ℝ), s ^ (((n : ℝ) + α) / 2 - 1) *
        ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2) =
        Real.Gamma (((n : ℝ) + α) / 2) *
          (‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α)) := by
      have heq_f : EqOn
          (fun s : ℝ ↦ s ^ (((n : ℝ) + α) / 2 - 1) *
            ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2))
          (fun s : ℝ ↦ ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 *
            (s ^ (((n : ℝ) + α) / 2 - 1) * Real.exp (-(‖ξ‖ ^ 2 * s)))) (Ioi 0) :=
        fun s _ ↦ by dsimp only; rw [neg_mul, mul_comm s]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq_f,
        integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hna_pos hr]
      have hrpow : (1 / ‖ξ‖ ^ 2) ^ (((n : ℝ) + α) / 2) = (‖ξ‖ ^ ((n : ℝ) + α))⁻¹ := by
        rw [one_div, Real.inv_rpow (sq_nonneg ‖ξ‖), ← Real.rpow_natCast ‖ξ‖ 2,
          ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
      rw [hrpow, div_eq_mul_inv]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hi_s, heval_s, ← ENNReal.ofReal_mul hΓna.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (sq_nonneg _)) (Real.exp_pos _).le
  rw [lintegral_congr_ae hinner_ξ, lintegral_const_mul]
  exact ENNReal.measurable_ofReal.comp
    (((continuous_norm.comp ((continuous_paperCharFunND μ).sub
      (continuous_paperCharFunND ν))).pow 2).measurable.div
      (continuous_norm.measurable.pow_const _))

private theorem integrable_and_energyDist_eq_fourier {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteNormMoment μ α) (hν : HasFiniteNormMoment ν α) :
    Integrable (fun ξ : E ↦
        ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 /
          ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + α)) ∧
      energyDist α μ ν = energyDistConst (Module.finrank ℝ E) α *
        ∫ ξ : E, ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 /
          ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + α) := by
  set n := Module.finrank ℝ E
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hfn : (fun ξ : E ↦ ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 /
        ‖ξ‖ ^ ((n : ℝ) + α)) = 0 := by
      ext ξ; simp [Subsingleton.elim ξ 0, Real.zero_rpow (by positivity : (n : ℝ) + α ≠ 0)]
    have hed : energyDist α μ ν = 0 := by
      have hzero (P : Measure (E × E)) : ∫ p : E × E, ‖p.1 - p.2‖ ^ α ∂P = 0 :=
        integral_eq_zero_of_ae (ae_of_all _ fun p ↦ by
          simp [Subsingleton.elim p.1 p.2, Real.zero_rpow hα0.ne'])
      rw [energyDist_def, hzero (μ.prod ν), hzero (μ.prod μ), hzero (ν.prod ν)]; ring
    rw [hfn, hed]; exact ⟨integrable_zero E ℝ volume, by simp⟩
  have hna_pos : 0 < ((n : ℝ) + α) / 2 := by positivity
  have hΓna : 0 < Real.Gamma (((n : ℝ) + α) / 2) := Real.Gamma_pos_of_pos hna_pos
  have hΓ2a : 0 < Real.Gamma ((2 - α) / 2) := Real.Gamma_pos_of_pos (by linarith)
  let K : ℝ := 2 * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((2 - α) / 2) / (α * (2 : ℝ) ^ α)
  have hK_pos : 0 < K := by positivity
  have hK_rel : Real.Gamma (((n : ℝ) + α) / 2) / K = energyDistConst n α := by
    rw [energyDistConst_def]; simp only [K]; field_simp [hΓ2a.ne', Real.pi_ne_zero, hα0.ne']
  obtain ⟨hi1, hev1⟩ := hP_side_integral hα0 hα2 (μ.prod ν)
    (hμ.integrable_norm_sub_rpow hα0.le hν)
  obtain ⟨hi2, hev2⟩ := hP_side_integral hα0 hα2 (μ.prod μ)
    (hμ.integrable_norm_sub_rpow hα0.le hμ)
  obtain ⟨hi3, hev3⟩ := hP_side_integral hα0 hα2 (ν.prod ν)
    (hν.integrable_norm_sub_rpow hα0.le hν)
  let T (P : Measure (E × E)) (s : ℝ) : ℝ := s ^ (((n : ℝ) + α) / 2 - 1) *
    ((Real.pi / s) ^ ((n : ℝ) / 2) * ∫ p : E × E, 1 - Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) ∂P)
  have heq_s : EqOn (fun s : ℝ ↦ s ^ (((n : ℝ) + α) / 2 - 1) *
        ∫ ξ : E, ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2))
      (fun s : ℝ ↦ 2 * T (μ.prod ν) s - T (μ.prod μ) s - T (ν.prod ν) s) (Ioi 0) := by
    intro s (hs : 0 < s); dsimp only [T]
    rw [integral_norm_sub_paperCharFunND_sq_mul_exp μ ν hs]; ring
  have hi12 : IntegrableOn (fun s : ℝ ↦ 2 * T (μ.prod ν) s - T (μ.prod μ) s) (Ioi 0) :=
    (hi1.const_mul 2).sub hi2
  have hi_lhs : IntegrableOn (fun s : ℝ ↦ s ^ (((n : ℝ) + α) / 2 - 1) *
      ∫ ξ : E, ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2)) (Ioi 0) :=
    (hi12.sub hi3).congr_fun heq_s.symm measurableSet_Ioi
  have heval_lhs : ∫ s in Ioi (0 : ℝ), s ^ (((n : ℝ) + α) / 2 - 1) *
      ∫ ξ : E, ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2) =
      K * energyDist α μ ν := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq_s, integral_sub hi12 hi3,
      integral_sub (hi1.const_mul 2) hi2, integral_const_mul]
    change 2 * (∫ s in Ioi 0, T (μ.prod ν) s) - (∫ s in Ioi 0, T (μ.prod μ) s) -
      (∫ s in Ioi 0, T (ν.prod ν) s) = _
    rw [hev1, hev2, hev3, energyDist_def]; ring
  have hnn_lhs : ∀ᵐ s ∂(volume.restrict (Ioi 0)), 0 ≤ s ^ (((n : ℝ) + α) / 2 - 1) *
      ∫ ξ : E, ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact mul_nonneg (Real.rpow_nonneg hs.le _)
      (integral_nonneg fun ξ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have h_eq_lint : ENNReal.ofReal (K * energyDist α μ ν) =
      ENNReal.ofReal (Real.Gamma (((n : ℝ) + α) / 2)) *
        ∫⁻ ξ : E, ENNReal.ofReal (‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 /
          ‖ξ‖ ^ ((n : ℝ) + α)) := by
    rw [← heval_lhs, ofReal_integral_eq_lintegral_ofReal hi_lhs hnn_lhs,
      lintegral_s_norm_sub_paperCharFunND hα0 μ ν]
  have hlt_top : ∫⁻ ξ : E, ENNReal.ofReal (‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 /
      ‖ξ‖ ^ ((n : ℝ) + α)) < ∞ := by
    have hprod_lt : ENNReal.ofReal (Real.Gamma (((n : ℝ) + α) / 2)) *
        ∫⁻ ξ : E, ENNReal.ofReal (‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 /
          ‖ξ‖ ^ ((n : ℝ) + α)) < ∞ := by rw [← h_eq_lint]; exact ENNReal.ofReal_lt_top
    have hγ_ne : ENNReal.ofReal (Real.Gamma (((n : ℝ) + α) / 2)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hΓna).ne'
    rcases ENNReal.mul_lt_top_iff.mp hprod_lt with ⟨_, h⟩ | h | h
    · exact h
    · exact (hγ_ne h).elim
    · simp [h]
  have hnn_fourier : ∀ᵐ ξ ∂(volume : Measure E),
      0 ≤ ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α) :=
    ae_of_all _ fun ξ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hint_fourier : Integrable (fun ξ : E ↦
      ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α)) :=
    ⟨(((continuous_norm.comp ((continuous_paperCharFunND μ).sub
      (continuous_paperCharFunND ν))).pow 2).measurable.div
      (continuous_norm.measurable.pow_const _)).aestronglyMeasurable,
      by rwa [hasFiniteIntegral_iff_ofReal hnn_fourier]⟩
  refine ⟨hint_fourier, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_fourier hnn_fourier,
    ← ENNReal.ofReal_mul hΓna.le] at h_eq_lint
  have heq_nn :=
    (ENNReal.ofReal_eq_ofReal_iff (heval_lhs ▸ integral_nonneg_of_ae hnn_lhs)
      (mul_nonneg hΓna.le (integral_nonneg fun ξ ↦
        div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)))).mp h_eq_lint
  calc energyDist α μ ν
      = (Real.Gamma (((n : ℝ) + α) / 2) / K) *
          ∫ ξ : E, ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α) := by
        rw [div_mul_eq_mul_div, ← heq_nn]; field_simp [hK_pos.ne']
    _ = energyDistConst n α *
          ∫ ξ : E, ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α) := by
        rw [hK_rel]

/-- Integrability of the weighted Fourier difference `‖f̂(ξ) - ĝ(ξ)‖^2 / ‖ξ‖^(n + α)` for
probability measures with finite `α`-moments (`0 < α < 2`). -/
theorem integrable_norm_sub_paperCharFunND_sq_div {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteNormMoment μ α) (hν : HasFiniteNormMoment ν α) :
    Integrable (fun ξ : E ↦
      ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 /
        ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + α)) :=
  (integrable_and_energyDist_eq_fourier hα0 hα2 μ ν hμ hν).1

/-- Fourier representation of the energy distance of order `α ∈ (0, 2)` for probability measures
with finite `α`-moments. -/
theorem energyDist_eq_fourier {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteNormMoment μ α) (hν : HasFiniteNormMoment ν α) :
    energyDist α μ ν = energyDistConst (Module.finrank ℝ E) α *
      ∫ ξ : E, ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 /
        ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + α) :=
  (integrable_and_energyDist_eq_fourier hα0 hα2 μ ν hμ hν).2

/-- Nonnegativity of the energy distance of order `α ∈ (0, 2)` for probability measures with
finite `α`-moments. -/
theorem energyDist_nonneg {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteNormMoment μ α) (hν : HasFiniteNormMoment ν α) :
    0 ≤ energyDist α μ ν := by
  rw [energyDist_eq_fourier hα0 hα2 μ ν hμ hν]
  refine mul_nonneg (energyDistConst_pos _ hα0 hα2).le ?_
  exact integral_nonneg fun ξ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Definiteness of the energy distance of order `α ∈ (0, 2)`: `E_α(μ, ν) = 0 ↔ μ = ν` for
probability measures with finite `α`-moments. -/
theorem energyDist_eq_zero_iff {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteNormMoment μ α) (hν : HasFiniteNormMoment ν α) :
    energyDist α μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h0
    rcases subsingleton_or_nontrivial E with hE | hE
    · ext s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by rwa [Subsingleton.elim y x]
        rw [hs]; simp
    have hconst : energyDistConst (Module.finrank ℝ E) α ≠ 0 :=
      (energyDistConst_pos _ hα0 hα2).ne'
    rw [energyDist_eq_fourier hα0 hα2 μ ν hμ hν, mul_eq_zero] at h0
    have hint0 : ∫ ξ : E, ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 /
        ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + α) = 0 := h0.resolve_left hconst
    have hae0 := (integral_eq_zero_iff_of_nonneg
      (fun ξ : E ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      (integrable_norm_sub_paperCharFunND_sq_div hα0 hα2 μ ν hμ hν)).mp hint0
    have hae_eq : paperCharFunND μ =ᵐ[volume] paperCharFunND ν := by
      filter_upwards [hae0, compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with ξ hξ0 hξne
      have hden : 0 < ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + α) :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr hξne) _
      dsimp only [Pi.zero_apply] at hξ0
      rw [div_eq_zero_iff] at hξ0
      have hsq : ‖paperCharFunND μ ξ - paperCharFunND ν ξ‖ ^ 2 = 0 :=
        hξ0.resolve_right hden.ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hfun : paperCharFunND μ = paperCharFunND ν :=
      Measure.eq_of_ae_eq hae_eq (continuous_paperCharFunND μ) (continuous_paperCharFunND ν)
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have ht := congrFun hfun (-t)
    simpa [paperCharFunND_eq_charFun_neg] using ht
  · rintro rfl
    exact energyDist_self α μ

/-- Fourier representation of `energyDistDensity` for probability densities with finite
`α`-moments (`0 < α < 2`). -/
theorem energyDistDensity_eq_fourier {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {f g : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf0 : ∀ᵐ x, 0 ≤ f x) (hg0 : ∀ᵐ x, 0 ≤ g x)
    (hf : Integrable f) (hg : Integrable g)
    (hf1 : ∫ x : E, f x = 1) (hg1 : ∫ x : E, g x = 1)
    (hfα : Integrable (fun x : E ↦ ‖x‖ ^ α * f x))
    (hgα : Integrable (fun x : E ↦ ‖x‖ ^ α * g x)) :
    energyDistDensity α f g = energyDistConst (Module.finrank ℝ E) α *
      ∫ ξ : E, ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
        ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + α) := by
  set μ := volume.withDensity (ENNReal.ofReal ∘ f)
  set ν := volume.withDensity (ENNReal.ofReal ∘ g)
  have isProb {h : E → ℝ} (h0 : ∀ᵐ x, 0 ≤ h x) (hi : Integrable h) (h1 : ∫ x : E, h x = 1) :
      IsProbabilityMeasure (volume.withDensity (ENNReal.ofReal ∘ h)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal hi h0, h1, ENNReal.ofReal_one]
  have hprobμ : IsProbabilityMeasure μ := isProb hf0 hf hf1
  have hprobν : IsProbabilityMeasure ν := isProb hg0 hg hg1
  have hμ : HasFiniteNormMoment μ α := hasFiniteNormMoment_withDensity hf_meas hf0 hfα
  have hν : HasFiniteNormMoment ν α := hasFiniteNormMoment_withDensity hg_meas hg0 hgα
  rw [← energyDist_withDensity_eq_energyDistDensity hα0.le hf_meas hg_meas hf0 hg0 hf hg hfα hgα,
    energyDist_eq_fourier hα0 hα2 μ ν hμ hν]
  congr 2; ext ξ
  rw [paperCharFunND_withDensity_eq_paperCharFunDensity hf_meas hf0 ξ,
    paperCharFunND_withDensity_eq_paperCharFunDensity hg_meas hg0 ξ]

/-- Nonnegativity of `energyDistDensity` for probability densities with finite `α`-moments
(`0 < α < 2`). -/
theorem energyDistDensity_nonneg {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {f g : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf0 : ∀ᵐ x, 0 ≤ f x) (hg0 : ∀ᵐ x, 0 ≤ g x)
    (hf : Integrable f) (hg : Integrable g)
    (hf1 : ∫ x : E, f x = 1) (hg1 : ∫ x : E, g x = 1)
    (hfα : Integrable (fun x : E ↦ ‖x‖ ^ α * f x))
    (hgα : Integrable (fun x : E ↦ ‖x‖ ^ α * g x)) :
    0 ≤ energyDistDensity α f g := by
  rw [energyDistDensity_eq_fourier hα0 hα2 hf_meas hg_meas hf0 hg0 hf hg hf1 hg1 hfα hgα]
  refine mul_nonneg (energyDistConst_pos _ hα0 hα2).le ?_
  exact integral_nonneg fun ξ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

end FourierRepresentation

section OneDimReduction

private def stepDiff (x t : ℝ) : ℝ :=
  (if x ≤ t then (1 : ℝ) else 0) - (if (0 : ℝ) ≤ t then 1 else 0)

private lemma measurable_stepDiff : Measurable (Function.uncurry stepDiff) :=
  (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    measurable_const measurable_const).sub
    (Measurable.ite (measurableSet_le measurable_const measurable_snd)
      measurable_const measurable_const)

private lemma abs_stepDiff_le_one (x t : ℝ) : |stepDiff x t| ≤ 1 := by
  dsimp only [stepDiff]; split_ifs <;> norm_num

private lemma stepDiff_sub_sq_eq_indicator (x y t : ℝ) :
    (stepDiff x t - stepDiff y t) ^ 2 =
      (Ico (min x y) (max x y)).indicator (fun _ ↦ (1 : ℝ)) t := by
  rw [show stepDiff x t - stepDiff y t =
    (if x ≤ t then (1 : ℝ) else 0) - (if y ≤ t then 1 else 0) by dsimp only [stepDiff]; ring]
  dsimp only [Set.indicator, Set.mem_Ico]
  rcases le_or_gt x y with hxy | hxy
  · rw [min_eq_left hxy, max_eq_right hxy]
    by_cases h1 : x ≤ t <;> by_cases h2 : y ≤ t <;> simp_all [not_le.mpr]
    linarith
  · rw [min_eq_right hxy.le, max_eq_left hxy.le]
    by_cases h1 : x ≤ t <;> by_cases h2 : y ≤ t <;> simp_all [not_le.mpr]
    linarith

private lemma stepDiff_sq_eq_abs (x t : ℝ) : stepDiff x t ^ 2 = |stepDiff x t| := by
  dsimp only [stepDiff]; split_ifs <;> norm_num

private lemma abs_stepDiff_eq_indicator (x t : ℝ) :
    |stepDiff x t| = (Ico (min x 0) (max x 0)).indicator (fun _ ↦ (1 : ℝ)) t := by
  rw [← stepDiff_sq_eq_abs]
  simpa [show ∀ s : ℝ, stepDiff 0 s = 0 by intro s; simp [stepDiff]] using
    stepDiff_sub_sq_eq_indicator x 0 t

private lemma integral_stepDiff_sub_sq (x y : ℝ) :
    ∫ t : ℝ, (stepDiff x t - stepDiff y t) ^ 2 = |x - y| := by
  simp_rw [stepDiff_sub_sq_eq_indicator]
  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ico]
  rcases le_or_gt x y with hxy | hxy
  · rw [min_eq_left hxy, max_eq_right hxy, max_eq_left (sub_nonneg.mpr hxy),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  · rw [min_eq_right hxy.le, max_eq_left hxy.le, max_eq_left (sub_nonneg.mpr hxy.le),
      abs_of_pos (sub_pos.mpr hxy)]

private lemma integral_stepDiff (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ∫ x : ℝ, stepDiff x t ∂μ = ProbabilityTheory.cdf μ t - (if (0 : ℝ) ≤ t then 1 else 0) := by
  have hi1 : Integrable (fun x : ℝ ↦ if x ≤ t then (1 : ℝ) else 0) μ :=
    (integrable_const (1 : ℝ)).mono' ((Measurable.ite (measurableSet_Iic)
      measurable_const measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by split_ifs <;> norm_num)
  change ∫ x : ℝ, (if x ≤ t then (1 : ℝ) else 0) - (if (0 : ℝ) ≤ t then 1 else 0) ∂μ = _
  rw [integral_sub hi1 (integrable_const _)]
  have h1 : ∫ x : ℝ, (if x ≤ t then (1 : ℝ) else 0) ∂μ = ProbabilityTheory.cdf μ t := by
    rw [show (fun x : ℝ ↦ if x ≤ t then (1 : ℝ) else 0) = (Iic t).indicator (fun _ ↦ (1 : ℝ)) by
        ext x; simp [Set.indicator, Set.mem_Iic],
      integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      ProbabilityTheory.cdf_eq_real]
  rw [h1, integral_const, smul_eq_mul]; simp [Measure.real]

private lemma integrable_abs_stepDiff_fst (ρ₁ ρ₂ : Measure ℝ)
    [IsProbabilityMeasure ρ₂] (hρ₁ : HasFiniteNormMoment ρ₁ 1) :
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦ |stepDiff q.1.1 q.2|) ((ρ₁.prod ρ₂).prod volume) := by
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ |stepDiff q.1.1 q.2|) :=
    (measurable_stepDiff.comp (measurable_fst.fst.prodMk measurable_snd)).norm
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [Real.eNorm_eq_ofReal_abs, abs_abs]
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  have hinner_p (p : ℝ × ℝ) :
      ∫⁻ t : ℝ, ENNReal.ofReal |stepDiff p.1 t| = ENNReal.ofReal |p.1| := by
    have hi_t : Integrable (fun t : ℝ ↦ |stepDiff p.1 t|) := by
      simp_rw [abs_stepDiff_eq_indicator]
      exact (integrableOn_const
        (measure_Ico_lt_top (μ := (volume : Measure ℝ))).ne).integrable_indicator
        measurableSet_Ico
    rw [← ofReal_integral_eq_lintegral_ofReal hi_t (ae_of_all _ fun _ ↦ abs_nonneg _)]
    congr 1
    simpa [stepDiff_sq_eq_abs, show ∀ s : ℝ, stepDiff 0 s = 0 by intro s; simp [stepDiff]] using
      integral_stepDiff_sub_sq p.1 0
  simp_rw [hinner_p]
  rw [lintegral_prod _ (continuous_fst.abs.measurable.ennreal_ofReal).aemeasurable]
  simp_rw [lintegral_const, measure_univ, mul_one]
  have h1 : Integrable (fun x : ℝ ↦ |x|) ρ₁ := by simpa [HasFiniteNormMoment] using hρ₁
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_lt_top

private lemma integrable_stepDiff_mul_prod (ρ₁ ρ₂ : Measure ℝ)
    [IsProbabilityMeasure ρ₂] (hρ₁ : HasFiniteNormMoment ρ₁ 1) :
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦ stepDiff q.1.1 q.2 * stepDiff q.1.2 q.2)
      ((ρ₁.prod ρ₂).prod volume) := by
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ stepDiff q.1.1 q.2 * stepDiff q.1.2 q.2) :=
    (measurable_stepDiff.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (measurable_stepDiff.comp (measurable_fst.snd.prodMk measurable_snd))
  refine (integrable_abs_stepDiff_fst ρ₁ ρ₂ hρ₁).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_stepDiff_le_one _ _)

private lemma integral_abs_sub_prod_eq_stepDiff (ρ₁ ρ₂ : Measure ℝ) [IsProbabilityMeasure ρ₁]
    [IsProbabilityMeasure ρ₂] (hρ₁ : HasFiniteNormMoment ρ₁ 1)
    (hρ₂ : HasFiniteNormMoment ρ₂ 1) :
    Integrable (fun t : ℝ ↦ (∫ x : ℝ, stepDiff x t ∂ρ₁) * (∫ y : ℝ, stepDiff y t ∂ρ₂)) ∧
      ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(ρ₁.prod ρ₂) =
        (∫ x : ℝ, |x| ∂ρ₁) + (∫ y : ℝ, |y| ∂ρ₂) -
          2 * ∫ t : ℝ, (∫ x : ℝ, stepDiff x t ∂ρ₁) * (∫ y : ℝ, stepDiff y t ∂ρ₂) := by
  have hint_prod := integrable_stepDiff_mul_prod ρ₁ ρ₂ hρ₁
  have heq_t (t : ℝ) : ∫ p : ℝ × ℝ, stepDiff p.1 t * stepDiff p.2 t ∂(ρ₁.prod ρ₂) =
      (∫ x : ℝ, stepDiff x t ∂ρ₁) * (∫ y : ℝ, stepDiff y t ∂ρ₂) :=
    integral_prod_mul (fun x ↦ stepDiff x t) (fun y ↦ stepDiff y t)
  refine ⟨hint_prod.integral_prod_right.congr (ae_of_all _ heq_t), ?_⟩
  have hint_sq1 : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ stepDiff q.1.1 q.2 ^ 2)
      ((ρ₁.prod ρ₂).prod volume) :=
    (integrable_abs_stepDiff_fst ρ₁ ρ₂ hρ₁).congr
      (ae_of_all _ fun q ↦ (stepDiff_sq_eq_abs q.1.1 q.2).symm)
  have hint_sq2 : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ stepDiff q.1.2 q.2 ^ 2)
      ((ρ₁.prod ρ₂).prod volume) := by
    have hswap_meas := (Measure.measurePreserving_swap (μ := ρ₁) (ν := ρ₂)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    have hint1 : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ stepDiff q.1.1 q.2 ^ 2)
        ((ρ₂.prod ρ₁).prod volume) :=
      (integrable_abs_stepDiff_fst ρ₂ ρ₁ hρ₂).congr
        (ae_of_all _ fun q ↦ (stepDiff_sq_eq_abs q.1.1 q.2).symm)
    simpa [Function.comp_def] using hswap_meas.integrable_comp_of_integrable hint1
  have hint_sum : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
      stepDiff q.1.1 q.2 ^ 2 + stepDiff q.1.2 q.2 ^ 2) ((ρ₁.prod ρ₂).prod volume) :=
    hint_sq1.add hint_sq2
  have hint_two : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
      2 * (stepDiff q.1.1 q.2 * stepDiff q.1.2 q.2)) ((ρ₁.prod ρ₂).prod volume) :=
    hint_prod.const_mul 2
  have heq_diff : (fun q : (ℝ × ℝ) × ℝ ↦ (stepDiff q.1.1 q.2 - stepDiff q.1.2 q.2) ^ 2) =
      fun q ↦ (stepDiff q.1.1 q.2 ^ 2 + stepDiff q.1.2 q.2 ^ 2) -
        2 * (stepDiff q.1.1 q.2 * stepDiff q.1.2 q.2) := by ext q; ring
  have hdiff_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ (stepDiff q.1.1 q.2 - stepDiff q.1.2 q.2) ^ 2)
      ((ρ₁.prod ρ₂).prod volume) := heq_diff ▸ (hint_sum.sub hint_two)
  have h1 : Integrable (fun x : ℝ ↦ |x|) ρ₁ := by simpa [HasFiniteNormMoment] using hρ₁
  have h2 : Integrable (fun y : ℝ ↦ |y|) ρ₂ := by simpa [HasFiniteNormMoment] using hρ₂
  calc ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(ρ₁.prod ρ₂)
      = ∫ p : ℝ × ℝ, (∫ t : ℝ, (stepDiff p.1 t - stepDiff p.2 t) ^ 2 ∂volume) ∂(ρ₁.prod ρ₂) :=
        integral_congr_ae (ae_of_all _ fun p ↦ (integral_stepDiff_sub_sq p.1 p.2).symm)
    _ = ∫ q : (ℝ × ℝ) × ℝ, (stepDiff q.1.1 q.2 - stepDiff q.1.2 q.2) ^ 2
          ∂((ρ₁.prod ρ₂).prod volume) := (integral_prod _ hdiff_int).symm
    _ = (∫ q : (ℝ × ℝ) × ℝ, stepDiff q.1.1 q.2 ^ 2 ∂((ρ₁.prod ρ₂).prod volume)) +
          (∫ q : (ℝ × ℝ) × ℝ, stepDiff q.1.2 q.2 ^ 2 ∂((ρ₁.prod ρ₂).prod volume)) -
          2 * ∫ q : (ℝ × ℝ) × ℝ, stepDiff q.1.1 q.2 * stepDiff q.1.2 q.2
            ∂((ρ₁.prod ρ₂).prod volume) := by
          rw [heq_diff, integral_sub hint_sum hint_two, integral_add hint_sq1 hint_sq2,
            integral_const_mul]
    _ = (∫ x : ℝ, |x| ∂ρ₁) + (∫ y : ℝ, |y| ∂ρ₂) -
          2 * ∫ t : ℝ, (∫ x : ℝ, stepDiff x t ∂ρ₁) * (∫ y : ℝ, stepDiff y t ∂ρ₂) := by
          rw [integral_prod _ hint_sq1, integral_prod _ hint_sq2, integral_prod_symm _ hint_prod]
          have ha : ∫ p : ℝ × ℝ, (∫ t : ℝ, stepDiff p.1 t ^ 2 ∂volume) ∂(ρ₁.prod ρ₂) =
              ∫ x : ℝ, |x| ∂ρ₁ := by
            simp_rw [show ∀ p : ℝ × ℝ, ∫ t : ℝ, stepDiff p.1 t ^ 2 = |p.1| by
              intro p; simpa [stepDiff] using integral_stepDiff_sub_sq p.1 0]
            rw [integral_prod _ (h1.comp_fst ρ₂)]; simp [Measure.real]
          have hb : ∫ p : ℝ × ℝ, (∫ t : ℝ, stepDiff p.2 t ^ 2 ∂volume) ∂(ρ₁.prod ρ₂) =
              ∫ y : ℝ, |y| ∂ρ₂ := by
            simp_rw [show ∀ p : ℝ × ℝ, ∫ t : ℝ, stepDiff p.2 t ^ 2 = |p.2| by
              intro p; simpa [stepDiff] using integral_stepDiff_sub_sq p.2 0]
            rw [integral_prod_symm _ (h2.comp_snd ρ₁)]; simp [Measure.real]
          rw [ha, hb, integral_congr_ae (ae_of_all _ heq_t)]

/-- Integrability of `(cdf μ t - cdf ν t) ^ 2` on `ℝ` for probability measures with finite
first absolute moment. -/
theorem integrable_cdf_sub_sq (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : HasFiniteNormMoment μ 1) (hν : HasFiniteNormMoment ν 1) :
    Integrable (fun t : ℝ ↦ (ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t) ^ 2) := by
  have hi12 := ((integral_abs_sub_prod_eq_stepDiff μ ν hμ hν).1).const_mul 2
  have hi11 := (integral_abs_sub_prod_eq_stepDiff μ μ hμ hμ).1
  have hi22 := (integral_abs_sub_prod_eq_stepDiff ν ν hν hν).1
  rw [show (fun t : ℝ ↦ (ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t) ^ 2) =
      fun t : ℝ ↦ ((∫ x : ℝ, stepDiff x t ∂μ) * (∫ x : ℝ, stepDiff x t ∂μ) +
        (∫ y : ℝ, stepDiff y t ∂ν) * (∫ y : ℝ, stepDiff y t ∂ν)) -
        2 * ((∫ x : ℝ, stepDiff x t ∂μ) * (∫ y : ℝ, stepDiff y t ∂ν)) by
      ext t; rw [integral_stepDiff μ t, integral_stepDiff ν t]; ring]
  exact (hi11.add hi22).sub hi12

/-- One-dimensional reduction at order `α = 1`: the energy distance equals twice the squared `L²`
distance between the cumulative distribution functions. -/
theorem energyDist_one_real_eq_two_mul_integral_cdf_sub_sq (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteNormMoment μ 1) (hν : HasFiniteNormMoment ν 1) :
    energyDist (1 : ℝ) μ ν =
      2 * ∫ t : ℝ, (ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t) ^ 2 := by
  obtain ⟨hi12, hev12⟩ := integral_abs_sub_prod_eq_stepDiff μ ν hμ hν
  obtain ⟨hi11, hev11⟩ := integral_abs_sub_prod_eq_stepDiff μ μ hμ hμ
  obtain ⟨hi22, hev22⟩ := integral_abs_sub_prod_eq_stepDiff ν ν hν hν
  have heq_rpow (ρ₁ ρ₂ : Measure ℝ) :
      ∫ p : ℝ × ℝ, ‖p.1 - p.2‖ ^ (1 : ℝ) ∂(ρ₁.prod ρ₂) =
        ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(ρ₁.prod ρ₂) :=
    integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [Real.rpow_one, Real.norm_eq_abs])
  rw [energyDist_def, heq_rpow μ ν, heq_rpow μ μ, heq_rpow ν ν, hev12, hev11, hev22]
  have hsum : Integrable (fun t : ℝ ↦
      (∫ x : ℝ, stepDiff x t ∂μ) * (∫ x : ℝ, stepDiff x t ∂μ) +
      (∫ y : ℝ, stepDiff y t ∂ν) * (∫ y : ℝ, stepDiff y t ∂ν)) := hi11.add hi22
  have htwo : Integrable (fun t : ℝ ↦
      2 * ((∫ x : ℝ, stepDiff x t ∂μ) * (∫ y : ℝ, stepDiff y t ∂ν))) := hi12.const_mul 2
  rw [show (fun t : ℝ ↦ (ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t) ^ 2) =
      fun t : ℝ ↦ ((∫ x : ℝ, stepDiff x t ∂μ) * (∫ x : ℝ, stepDiff x t ∂μ) +
        (∫ y : ℝ, stepDiff y t ∂ν) * (∫ y : ℝ, stepDiff y t ∂ν)) -
        2 * ((∫ x : ℝ, stepDiff x t ∂μ) * (∫ y : ℝ, stepDiff y t ∂ν)) by
      ext t; rw [integral_stepDiff μ t, integral_stepDiff ν t]; ring,
    integral_sub hsum htwo, integral_add hi11 hi22, integral_const_mul]
  ring

/-- Canonical linear isometric equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
def euclideanFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r := !₂[r]
  left_inv x := by ext i; fin_cases i; simp
  right_inv r := by simp
  map_add' x y := rfl
  map_smul' c x := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, Fin.sum_univ_one, sq_abs, Real.sqrt_sq_eq_abs]
    rfl

/-- One-dimensional reduction at order `α = 1` on `EuclideanSpace ℝ (Fin 1)` via the canonical
coordinate equivalence `euclideanFinOneEquiv`. -/
theorem energyDist_one_euclideanFinOne_eq_two_mul_integral_cdf_sub_sq
    (μ ν : Measure (EuclideanSpace ℝ (Fin 1)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteNormMoment μ 1) (hν : HasFiniteNormMoment ν 1) :
    energyDist (1 : ℝ) μ ν =
      2 * ∫ t : ℝ, (ProbabilityTheory.cdf (μ.map euclideanFinOneEquiv) t -
        ProbabilityTheory.cdf (ν.map euclideanFinOneEquiv) t) ^ 2 := by
  have he_meas : Measurable euclideanFinOneEquiv := euclideanFinOneEquiv.continuous.measurable
  have hmap_moment (ρ : Measure (EuclideanSpace ℝ (Fin 1))) (hρ : HasFiniteNormMoment ρ 1) :
      HasFiniteNormMoment (ρ.map euclideanFinOneEquiv) 1 := by
    rw [hasFiniteNormMoment_iff, integrable_map_measure
      (by fun_prop : Continuous fun x : ℝ ↦ ‖x‖ ^ (1 : ℝ)).aestronglyMeasurable
      he_meas.aemeasurable]
    refine hρ.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← euclideanFinOneEquiv.norm_map x]
  rw [← energyDist_map_linearIsometryEquiv euclideanFinOneEquiv 1 μ ν]
  exact energyDist_one_real_eq_two_mul_integral_cdf_sub_sq _ _
    (hmap_moment μ hμ) (hmap_moment ν hν)

end OneDimReduction

end Papers.arxiv_2510_09123
