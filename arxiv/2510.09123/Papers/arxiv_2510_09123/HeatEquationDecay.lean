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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2510_09123.EnergyDistance
public import Papers.arxiv_2510_09123.NegOrderEnergy
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Linear Diffusion Equation and Polynomial Decay of the Energy Distance

This module formalizes the Fourier interpolation estimates, monotonicity of the first-order
Fourier-based metric `d₁`, and polynomial ODE comparison lemmas for the multidimensional linear
diffusion equation `∂ₜ f = Δf` from Section 5 of Auricchio and Toscani, *"Energy distance and
evolution problems: a promising tool for kinetic equations"* (`arXiv:2510.09123`), in Lean with
standard axioms. Applications to `HeatEquationSol`, concrete heat-kernel solutions, and the
Eq. `(5.9)` counterexample live in `Papers/arxiv_2510_09123/HeatEquationExamples.lean`.

## Main declarations

* `Papers.arxiv_2510_09123.fourierDistOne`: the first-order Fourier-based distance
  `d₁(f, g) = sup_ξ ‖f̂(ξ) - ĝ(ξ)‖ / ‖ξ‖`.
* `Papers.arxiv_2510_09123.fourierDistOne_le_integral_norm_mul`: finiteness and first-moment
  control `d₁(f, g) ≤ ∫ ‖x‖ |f(x) - g(x)| dx` for equal-mass integrable densities.
* `Papers.arxiv_2510_09123.integral_closedBall_norm_rpow`: the radial integral of
  `‖ξ‖^{-(n + α - 2)}` over `closedBall 0 R`.
* `Papers.arxiv_2510_09123.heatInterpConstA`, `Papers.arxiv_2510_09123.heatInterpConstB`,
  `Papers.arxiv_2510_09123.heatInterpConstD`, `Papers.arxiv_2510_09123.heatDecayConst`:
  the interpolation constants `A_{n,α}`, `B_{n,α}`, `D_{n,α}`, and decay prefactor
  `C(α, n, d₁)`.
* `Papers.arxiv_2510_09123.low_freq_fourier_bound`,
  `Papers.arxiv_2510_09123.high_freq_fourier_bound_raw`,
  `Papers.arxiv_2510_09123.rpow_optimization_bound`,
  `Papers.arxiv_2510_09123.energyDistDensity_le_freq_split`,
  `Papers.arxiv_2510_09123.energyDistDensity_le_heatInterp`: frequency-splitting and
  optimal-radius interpolation bounds relating `E_α(f, g)`, `d₁(f, g)`, and `E_{-(2-α)}(f, g)`.
* `Papers.arxiv_2510_09123.paperCharFunDensity_laplacian`,
  `Papers.arxiv_2510_09123.paperCharFunDensity_heatKernel_convolution`,
  `Papers.arxiv_2510_09123.paperCharFunDensity_heat_eq`,
  `Papers.arxiv_2510_09123.fourierDistOne_heat_antitone`: Fourier evolution under the heat
  equation and monotonicity of `d₁`.
* `Papers.arxiv_2510_09123.rpow_decay_of_hasDerivAt_le`,
  `Papers.arxiv_2510_09123.rpow_decay_rate_of_hasDerivAt_le`: differential inequality comparison
  lemmas yielding the repaired polynomial `O(t^{-(2-α)/2})` decay bound.

## Source correspondence

`Energy-RM.tex`, Section 5 (`\label{sec:heat}`, lines 554–613):
* Lines 560–563: `fourierDistOne`, `fourierDistOne_le_integral_norm_mul`.
* Eqs. `(5.1)`–`(5.2)`: `integral_closedBall_norm_rpow`,
  `low_freq_fourier_bound`.
* Eq. `(5.3)`: `high_freq_fourier_bound_raw`.
* Eqs. `(5.4)`–`(5.6)`: `rpow_optimization_bound`,
  `heatInterpConstA`, `heatInterpConstB`, `heatInterpConstD`, `energyDistDensity_le_freq_split`,
  `energyDistDensity_le_heatInterp`.
* Lines 594–597: `paperCharFunDensity_heat_eq`, `fourierDistOne_heat_antitone`.
* Eqs. `(5.7)`–`(5.9)`: `heatDecayConst`,
  `rpow_decay_of_hasDerivAt_le`, `rpow_decay_rate_of_hasDerivAt_le`.

## Formalization Notes

In `Energy-RM.tex`, line 610 (Eq. `(5.9)`), the
exponent of `E_α(f₀, g₀)` in the denominator is printed as `(2 - α) / 2` instead of `2 / (2 - α)`;
`rpow_decay_of_hasDerivAt_le` formalizes the corrected bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter InnerProductSpace Laplacian
open scoped Real ENNReal RealInnerProductSpace FourierTransform Convolution Topology

namespace Papers.arxiv_2510_09123

/-! ### First-order Fourier distance `d₁` and first-moment bound -/

section FourierDistOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The first-order Fourier-based distance between two densities `f` and `g`:
`d₁(f, g) = sup_{ξ} ‖f̂(ξ) - ĝ(ξ)‖ / ‖ξ‖`. At `ξ = 0`, division by `0` in `ℝ` evaluates to `0`,
matching the supremum over `ξ ≠ 0` when `∫ f = ∫ g`. -/
def fourierDistOne (f g : E → ℝ) : ℝ :=
  sSup (Set.range fun ξ : E ↦ ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ / ‖ξ‖)

lemma fourierDistOne_def (f g : E → ℝ) :
    fourierDistOne f g =
      sSup (Set.range fun ξ : E ↦ ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ / ‖ξ‖) :=
  rfl

@[simp]
theorem fourierDistOne_self (f : E → ℝ) : fourierDistOne f f = 0 := by
  rw [fourierDistOne_def]
  have hr : (Set.range fun ξ : E ↦ ‖paperCharFunDensity f ξ - paperCharFunDensity f ξ‖ / ‖ξ‖) =
      {0} := by
    ext r; simp
  rw [hr, csSup_singleton]

theorem fourierDistOne_symm (f g : E → ℝ) : fourierDistOne f g = fourierDistOne g f := by
  rw [fourierDistOne_def, fourierDistOne_def]
  congr 1 with ξ
  simp [norm_sub_rev]

theorem fourierDistOne_nonneg (f g : E → ℝ) : 0 ≤ fourierDistOne f g := by
  rw [fourierDistOne_def]
  exact Real.sSup_nonneg fun r ⟨ξ, hξ⟩ ↦ hξ ▸ div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Linearity of `paperCharFunDensity` under subtraction for integrable densities. -/
theorem paperCharFunDensity_sub_eq {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g)
    (ξ : E) :
    paperCharFunDensity f ξ - paperCharFunDensity g ξ =
      paperCharFunDensity (fun x ↦ f x - g x) ξ := by
  rw [paperCharFunDensity_def, paperCharFunDensity_def, paperCharFunDensity_def]
  have hi (u : E → ℝ) (hu : Integrable u) :
      Integrable (fun x : E ↦ Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) * (u x : ℂ)) := by
    refine hu.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (by fun_prop : Continuous fun x : E ↦
        Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ)))).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_exp]; simp [Complex.norm_real]
  rw [← integral_sub (hi f hf) (hi g hg)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Complex.ofReal_sub]
  ring

@[simp]
theorem paperCharFunDensity_zero (f : E → ℝ) :
    paperCharFunDensity f 0 = ((∫ x : E, f x : ℝ) : ℂ) := by
  rw [paperCharFunDensity_def]
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
  exact integral_complex_ofReal

/-- Equal-mass integrable densities satisfy `‖f̂(ξ) - ĝ(ξ)‖ ≤ ‖ξ‖ ∫ ‖x‖ |f(x) - g(x)| dx`. -/
theorem norm_paperCharFunDensity_sub_le_norm_mul {f g : E → ℝ} (hf : Integrable f)
    (hg : Integrable g) (hmass : ∫ x : E, f x = ∫ x : E, g x)
    (hmom : Integrable (fun x : E ↦ ‖x‖ * |f x - g x|)) (ξ : E) :
    ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ≤
      ‖ξ‖ * ∫ x : E, ‖x‖ * |f x - g x| := by
  have hdiff_int : Integrable (fun x : E ↦ f x - g x) := hf.sub hg
  have hdiff_c : Integrable (fun x : E ↦ ((f x - g x : ℝ) : ℂ)) := hdiff_int.ofReal
  have hphase : Integrable (fun x : E ↦
      Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) * ((f x - g x : ℝ) : ℂ)) := by
    refine hdiff_int.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (by fun_prop : Continuous fun x : E ↦
        Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ)))).aestronglyMeasurable.mul
        hdiff_c.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]; simp
  have hzero : ∫ x : E, ((f x - g x : ℝ) : ℂ) = 0 := by
    rw [integral_complex_ofReal, integral_sub hf hg, hmass, sub_self, Complex.ofReal_zero]
  rw [paperCharFunDensity_sub_eq hf hg ξ, paperCharFunDensity_def]
  have hsub : ∫ x : E, Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) * ((f x - g x : ℝ) : ℂ) =
      ∫ x : E, (Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) - 1) * ((f x - g x : ℝ) : ℂ) := by
    have hsplit : (fun x : E ↦
        (Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) - 1) * ((f x - g x : ℝ) : ℂ)) =
        fun x ↦ Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) * ((f x - g x : ℝ) : ℂ) -
          ((f x - g x : ℝ) : ℂ) := by
      ext x; ring
    rw [hsplit, integral_sub hphase hdiff_c, hzero, sub_zero]
  rw [hsub]
  calc ‖∫ x : E, (Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) - 1) * ((f x - g x : ℝ) : ℂ)‖
      ≤ ∫ x : E, ‖(Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) - 1) * ((f x - g x : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : E, ‖ξ‖ * (‖x‖ * |f x - g x|) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hmom.const_mul ‖ξ‖)
          (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hexp : ‖Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) - 1‖ ≤ ‖x‖ * ‖ξ‖ := by
          have h1 : Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) =
              Complex.exp (Complex.I * ((-⟪x, ξ⟫ : ℝ) : ℂ)) := by
            congr 1; push_cast; ring
          rw [h1]
          calc ‖Complex.exp (Complex.I * ((-⟪x, ξ⟫ : ℝ) : ℂ)) - 1‖
              ≤ ‖-⟪x, ξ⟫‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
            _ = |⟪x, ξ⟫| := by rw [Real.norm_eq_abs, abs_neg]
            _ ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm x ξ
        calc ‖Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) - 1‖ * |f x - g x|
            ≤ (‖x‖ * ‖ξ‖) * |f x - g x| := mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
          _ = ‖ξ‖ * (‖x‖ * |f x - g x|) := by ring
    _ = ‖ξ‖ * ∫ x : E, ‖x‖ * |f x - g x| := integral_const_mul _ _

/-- Boundedness of the Fourier difference quotient for equal-mass integrable densities with
finite first moment. -/
theorem bddAbove_fourierDistOne_range {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hmass : ∫ x : E, f x = ∫ x : E, g x)
    (hmom : Integrable (fun x : E ↦ ‖x‖ * |f x - g x|)) :
    BddAbove (Set.range fun ξ : E ↦
      ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ / ‖ξ‖) := by
  refine ⟨∫ x : E, ‖x‖ * |f x - g x|, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [norm_zero, div_zero]
    exact integral_nonneg fun x ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _)
  · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [div_le_iff₀ hpos, mul_comm]
    exact norm_paperCharFunDensity_sub_le_norm_mul hf hg hmass hmom ξ

/-- Finiteness and first-moment upper bound for `d₁(f, g)`:
`d₁(f, g) ≤ ∫ ‖x‖ |f(x) - g(x)| dx`. -/
theorem fourierDistOne_le_integral_norm_mul {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hmass : ∫ x : E, f x = ∫ x : E, g x)
    (hmom : Integrable (fun x : E ↦ ‖x‖ * |f x - g x|)) :
    fourierDistOne f g ≤ ∫ x : E, ‖x‖ * |f x - g x| := by
  rw [fourierDistOne_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨ξ, rfl⟩
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [norm_zero, div_zero]
    exact integral_nonneg fun x ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _)
  · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [div_le_iff₀ hpos, mul_comm]
    exact norm_paperCharFunDensity_sub_le_norm_mul hf hg hmass hmom ξ

/-- Pointwise Fourier control `‖f̂(ξ) - ĝ(ξ)‖ ≤ d₁(f, g) ‖ξ‖` whenever the quotient is bounded
above and `∫ f = ∫ g`. -/
theorem norm_paperCharFunDensity_sub_le_fourierDistOne_mul {f g : E → ℝ}
    (hmass : ∫ x : E, f x = ∫ x : E, g x)
    (hbdd : BddAbove (Set.range fun ξ : E ↦
      ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ / ‖ξ‖))
    (ξ : E) :
    ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ≤ fourierDistOne f g * ‖ξ‖ := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [paperCharFunDensity_zero, hmass]
  · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [← div_le_iff₀ hpos, fourierDistOne_def]
    exact le_csSup hbdd ⟨ξ, rfl⟩

end FourierDistOne

/-! ### Frequency-splitting interpolation bounds -/

section InterpolationBounds

/-- Surface area of the unit sphere in dimension `n = dim E ≥ 1`:
`n * vol(B(0, 1)) = 2 π^{n/2} / Γ(n/2)`. -/
theorem finrank_mul_volume_real_unit_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) =
      2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) / Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  set n := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn2_pos : (0 : ℝ) < (n : ℝ) / 2 := half_pos hn_real
  have hvol : volume (ball (0 : E) 1) =
      ENNReal.ofReal (√Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) := by
    simpa using InnerProductSpace.volume_ball (0 : E) 1
  have hreal : volume.real (ball (0 : E) 1) = √Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
    rw [Measure.real_def, hvol, ENNReal.toReal_ofReal (by positivity)]
  have hΓ : Real.Gamma ((n : ℝ) / 2 + 1) = ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) :=
    Real.Gamma_add_one hn2_pos.ne'
  have hpi : √Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have hΓ_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hn2_pos).ne'
  rw [hreal, hΓ, hpi]
  field_simp [hn_real.ne', hΓ_ne]

/-- Exact radial integral of `‖ξ‖^{-(n + α - 2)}` on `closedBall 0 R` for `α < 2` and `R ≥ 0`. -/
theorem integral_closedBall_norm_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {α R : ℝ} (hα2 : α < 2) (hR : 0 ≤ R) :
    IntegrableOn (fun ξ : E ↦ ‖ξ‖ ^ (-((Module.finrank ℝ E : ℝ) + α - 2))) (closedBall 0 R) ∧
      ∫ ξ in closedBall (0 : E) R, ‖ξ‖ ^ (-((Module.finrank ℝ E : ℝ) + α - 2)) =
        (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) * (R ^ (2 - α) / (2 - α)) := by
  set n := Module.finrank ℝ E
  have hs : -(n : ℝ) < -((n : ℝ) + α - 2) := by linarith
  have hae : (closedBall (0 : E) R : Set E) =ᵐ[volume] ball (0 : E) R :=
    (volume : Measure E).addHaar_closedBall_ae_eq_ball 0 R
  have hint : IntegrableOn (fun ξ : E ↦ ‖ξ‖ ^ (-((n : ℝ) + α - 2))) (closedBall 0 R) := by
    rw [IntegrableOn, Measure.restrict_congr_set hae]
    exact TauCeti.integrableOn_norm_rpow_ball hs
  have hev : ∫ ξ in closedBall (0 : E) R, ‖ξ‖ ^ (-((n : ℝ) + α - 2)) =
      (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) * (R ^ (2 - α) / (2 - α)) := by
    rw [Measure.restrict_congr_set hae, TauCeti.integral_norm_rpow_ball hs hR,
      finrank_mul_volume_real_unit_ball]
    have hexp : (n : ℝ) + -((n : ℝ) + α - 2) = 2 - α := by ring
    change 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) *
        (R ^ ((n : ℝ) + -((n : ℝ) + α - 2)) / ((n : ℝ) + -((n : ℝ) + α - 2))) = _
    rw [hexp]
  exact ⟨hint, hev⟩

/-- Low-frequency interpolation constant `A_{n,α} = c_{n,α} · 2 π^{n/2} / Γ(n/2)`. -/
def heatInterpConstA (n : ℕ) (α : ℝ) : ℝ :=
  energyDistConst n α * (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2))

lemma heatInterpConstA_def (n : ℕ) (α : ℝ) :
    heatInterpConstA n α =
      energyDistConst n α * (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) := rfl

theorem heatInterpConstA_pos {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < heatInterpConstA n α := by
  rw [heatInterpConstA_def]
  have hc := energyDistConst_pos n hα0 hα2
  have hn2 : (0 : ℝ) < (n : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hn)
  have hΓ := Real.Gamma_pos_of_pos hn2
  positivity

/-- High-frequency interpolation constant `B_{n,α} = α (n - 2 + α) = c_{n,α} / d_{n,α}`. -/
def heatInterpConstB (n : ℕ) (α : ℝ) : ℝ :=
  α * ((n : ℝ) - 2 + α)

lemma heatInterpConstB_def (n : ℕ) (α : ℝ) :
    heatInterpConstB n α = α * ((n : ℝ) - 2 + α) := rfl

theorem heatInterpConstB_pos {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) :
    0 < heatInterpConstB n α := by
  rw [heatInterpConstB_def]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlin : 0 < (n : ℝ) - 2 + α := by linarith
  positivity

/-- Optimal interpolation constant
`D_{n,α} = A_{n,α}^{2/(4-α)} B_{n,α}^{(2-α)/(4-α)} (2^{(2-α)/(4-α)}/(2-α) + (1/2)^{2/(4-α)})`. -/
def heatInterpConstD (n : ℕ) (α : ℝ) : ℝ :=
  heatInterpConstA n α ^ (2 / (4 - α)) *
    heatInterpConstB n α ^ ((2 - α) / (4 - α)) *
    ((2 : ℝ) ^ ((2 - α) / (4 - α)) / (2 - α) + (1 / 2 : ℝ) ^ (2 / (4 - α)))

lemma heatInterpConstD_def (n : ℕ) (α : ℝ) :
    heatInterpConstD n α =
      heatInterpConstA n α ^ (2 / (4 - α)) *
        heatInterpConstB n α ^ ((2 - α) / (4 - α)) *
        ((2 : ℝ) ^ ((2 - α) / (4 - α)) / (2 - α) + (1 / 2 : ℝ) ^ (2 / (4 - α))) := rfl

theorem heatInterpConstD_pos {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < heatInterpConstD n α := by
  rw [heatInterpConstD_def]
  have hA := heatInterpConstA_pos (by omega : 1 ≤ n) hα0 hα2
  have hB := heatInterpConstB_pos hn hα0
  have h2a : 0 < 2 - α := by linarith
  positivity

/-- Decay prefactor `C(α, n, d₁) = 2 α (n - 2 + α) (D_{n,α} d₁^{4/(4-α)})^{-(4-α)/(2-α)}`. -/
def heatDecayConst (n : ℕ) (α d₁ : ℝ) : ℝ :=
  2 * α * ((n : ℝ) - 2 + α) * (heatInterpConstD n α * d₁ ^ (4 / (4 - α))) ^ (-((4 - α) / (2 - α)))

lemma heatDecayConst_def (n : ℕ) (α d₁ : ℝ) :
    heatDecayConst n α d₁ =
      2 * α * ((n : ℝ) - 2 + α) *
        (heatInterpConstD n α * d₁ ^ (4 / (4 - α))) ^ (-((4 - α) / (2 - α))) := rfl

theorem heatDecayConst_nonneg {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {d₁ : ℝ} (hd₁ : 0 ≤ d₁) :
    0 ≤ heatDecayConst n α d₁ := by
  rw [heatDecayConst_def]
  have hD := (heatInterpConstD_pos hn hα0 hα2).le
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlin : 0 ≤ (n : ℝ) - 2 + α := by linarith
  positivity

theorem heatDecayConst_pos {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {d₁ : ℝ} (hd₁ : 0 < d₁) :
    0 < heatDecayConst n α d₁ := by
  rw [heatDecayConst_def]
  have hD := heatInterpConstD_pos hn hα0 hα2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlin : 0 < (n : ℝ) - 2 + α := by linarith
  positivity

/-- Low-frequency energy-distance estimate on `closedBall 0 R`:
`c_{n,α} ∫_{|ξ| ≤ R} ‖f̂(ξ) - ĝ(ξ)‖² / ‖ξ‖^{n+α} dξ ≤ A_{n,α} d₁(f, g)² R^{2-α} / (2 - α)`. -/
theorem low_freq_fourier_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {α R : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hR : 0 ≤ R) {f g : E → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hmass : ∫ x : E, f x = ∫ x : E, g x)
    (hbdd : BddAbove (Set.range fun ξ : E ↦
      ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ / ‖ξ‖)) :
    IntegrableOn (fun ξ : E ↦
        ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
          ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + α)) (closedBall 0 R) ∧
      energyDistConst (Module.finrank ℝ E) α *
          ∫ ξ in closedBall (0 : E) R,
            ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
              ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + α) ≤
        heatInterpConstA (Module.finrank ℝ E) α * fourierDistOne f g ^ 2 *
          (R ^ (2 - α) / (2 - α)) := by
  set n := Module.finrank ℝ E
  obtain ⟨hint_rpow, hev_rpow⟩ := integral_closedBall_norm_rpow (E := E) hα2 hR
  have hcont_diff : Continuous (fun ξ : E ↦ paperCharFunDensity f ξ - paperCharFunDensity g ξ) := by
    rw [show (fun ξ : E ↦ paperCharFunDensity f ξ - paperCharFunDensity g ξ) =
        fun ξ : E ↦ paperCharFunDensity (fun x ↦ f x - g x) ξ from
      funext (paperCharFunDensity_sub_eq hf hg)]
    refine continuous_of_dominated (bound := fun x ↦ ‖f x - g x‖) ?_ ?_ (hf.sub hg).norm ?_
    · intro ξ
      exact (by fun_prop : Continuous fun x : E ↦
        Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ)))).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hf.sub hg).aestronglyMeasurable)
    · intro ξ; refine ae_of_all _ fun x ↦ ?_
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]; simp
    · exact ae_of_all _ fun x ↦ by fun_prop
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦
      ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α))
      (volume.restrict (closedBall 0 R)) :=
    (((continuous_norm.comp hcont_diff).pow 2).measurable.div
      (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
  have hpt : ∀ ξ : E, ‖‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
      ‖ξ‖ ^ ((n : ℝ) + α)‖ ≤ fourierDistOne f g ^ 2 * ‖ξ‖ ^ (-((n : ℝ) + α - 2)) := by
    intro ξ
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
    by_cases hξ : ξ = 0
    · subst hξ
      have hna : (n : ℝ) + α ≠ 0 := by positivity
      simp only [norm_zero, Real.zero_rpow hna, div_zero]
      positivity
    · have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hle := norm_paperCharFunDensity_sub_le_fourierDistOne_mul hmass hbdd ξ
      have hsq : ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 ≤
          (fourierDistOne f g * ‖ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hpow : ‖ξ‖ ^ (2 : ℕ) / ‖ξ‖ ^ ((n : ℝ) + α) = ‖ξ‖ ^ (-((n : ℝ) + α - 2)) := by
        rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_sub hnorm]; congr 1; ring
      calc ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α)
          ≤ (fourierDistOne f g ^ 2 * ‖ξ‖ ^ 2) / ‖ξ‖ ^ ((n : ℝ) + α) := by
            gcongr; linarith [hsq]
        _ = fourierDistOne f g ^ 2 * (‖ξ‖ ^ (2 : ℕ) / ‖ξ‖ ^ ((n : ℝ) + α)) := by ring
        _ = fourierDistOne f g ^ 2 * ‖ξ‖ ^ (-((n : ℝ) + α - 2)) := by rw [hpow]
  have hint : IntegrableOn (fun ξ : E ↦
      ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α))
      (closedBall 0 R) :=
    (hint_rpow.const_mul (fourierDistOne f g ^ 2)).mono' hmeas (ae_of_all _ hpt)
  refine ⟨hint, ?_⟩
  have hc : 0 < energyDistConst n α := energyDistConst_pos n hα0 hα2
  have hmono : ∫ ξ in closedBall (0 : E) R,
        ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α) ≤
      fourierDistOne f g ^ 2 *
        ((2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) * (R ^ (2 - α) / (2 - α))) := by
    calc ∫ ξ in closedBall (0 : E) R,
          ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α)
        ≤ ∫ ξ in closedBall (0 : E) R,
            fourierDistOne f g ^ 2 * ‖ξ‖ ^ (-((n : ℝ) + α - 2)) := by
          refine setIntegral_mono_on hint (hint_rpow.const_mul _) isClosed_closedBall.measurableSet
            fun ξ _ ↦ ?_
          have h := hpt ξ
          rwa [Real.norm_of_nonneg (div_nonneg (sq_nonneg _)
            (Real.rpow_nonneg (norm_nonneg _) _))] at h
      _ = fourierDistOne f g ^ 2 *
            ∫ ξ in closedBall (0 : E) R, ‖ξ‖ ^ (-((n : ℝ) + α - 2)) := integral_const_mul _ _
      _ = fourierDistOne f g ^ 2 *
            ((2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
              (R ^ (2 - α) / (2 - α))) := by rw [hev_rpow]
  calc energyDistConst n α *
        ∫ ξ in closedBall (0 : E) R,
          ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α)
      ≤ energyDistConst n α * (fourierDistOne f g ^ 2 *
          ((2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
            (R ^ (2 - α) / (2 - α)))) :=
        mul_le_mul_of_nonneg_left hmono hc.le
    _ = heatInterpConstA n α * fourierDistOne f g ^ 2 * (R ^ (2 - α) / (2 - α)) := by
        rw [heatInterpConstA_def]; ring

/-- High-frequency Fourier integral bound outside `closedBall 0 R`:
`∫_{|ξ| > R} ‖f̂(ξ) - ĝ(ξ)‖² / ‖ξ‖^{n+α} dξ ≤ R⁻² ∫ ‖f̂(ξ) - ĝ(ξ)‖² / ‖ξ‖^{n-2+α} dξ`. -/
theorem high_freq_fourier_bound_raw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α R : ℝ} (hR : 0 < R) {f g : E → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (h_int_neg : Integrable (fun ξ : E ↦
      ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
        ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) - 2 + α))) :
    IntegrableOn (fun ξ : E ↦
        ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
          ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + α)) (closedBall 0 R)ᶜ ∧
      ∫ ξ in (closedBall (0 : E) R)ᶜ,
          ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
            ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) + α) ≤
        (1 / R ^ 2) * ∫ ξ : E,
          ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
            ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) - 2 + α) := by
  set n := Module.finrank ℝ E
  have hcont_diff : Continuous (fun ξ : E ↦ paperCharFunDensity f ξ - paperCharFunDensity g ξ) := by
    rw [show (fun ξ : E ↦ paperCharFunDensity f ξ - paperCharFunDensity g ξ) =
        fun ξ : E ↦ paperCharFunDensity (fun x ↦ f x - g x) ξ from
      funext (paperCharFunDensity_sub_eq hf hg)]
    refine continuous_of_dominated (bound := fun x ↦ ‖f x - g x‖) ?_ ?_ (hf.sub hg).norm ?_
    · intro ξ
      exact (by fun_prop : Continuous fun x : E ↦
        Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ)))).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hf.sub hg).aestronglyMeasurable)
    · intro ξ; refine ae_of_all _ fun x ↦ ?_
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]; simp
    · exact ae_of_all _ fun x ↦ by fun_prop
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦
      ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α))
      (volume.restrict (closedBall 0 R)ᶜ) :=
    (((continuous_norm.comp hcont_diff).pow 2).measurable.div
      (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
  have hpt : ∀ ξ ∈ (closedBall (0 : E) R)ᶜ,
      ‖‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α)‖ ≤
        (1 / R ^ 2) * (‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
          ‖ξ‖ ^ ((n : ℝ) - 2 + α)) := by
    intro ξ hξ
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hξ
    have hnorm : 0 < ‖ξ‖ := hR.trans hξ
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hnorm.le _))]
    have hsplit : ‖ξ‖ ^ ((n : ℝ) + α) = ‖ξ‖ ^ 2 * ‖ξ‖ ^ ((n : ℝ) - 2 + α) := by
      rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_add hnorm]
      congr 1; norm_num; ring
    have hinv : (‖ξ‖ ^ 2)⁻¹ ≤ (R ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hR) (pow_le_pow_left₀ hR.le hξ.le 2)
    have hrew : ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α) =
        (‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) - 2 + α)) *
          (‖ξ‖ ^ 2)⁻¹ := by
      rw [hsplit]; ring
    rw [hrew, one_div]
    calc (‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
            ‖ξ‖ ^ ((n : ℝ) - 2 + α)) * (‖ξ‖ ^ 2)⁻¹
        ≤ (‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
            ‖ξ‖ ^ ((n : ℝ) - 2 + α)) * (R ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hnorm.le _))
      _ = (R ^ 2)⁻¹ * (‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
            ‖ξ‖ ^ ((n : ℝ) - 2 + α)) := by ring
  have hint_compl_neg : IntegrableOn (fun ξ : E ↦
      ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) - 2 + α))
      (closedBall 0 R)ᶜ :=
    h_int_neg.integrableOn
  have hint : IntegrableOn (fun ξ : E ↦
      ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α))
      (closedBall 0 R)ᶜ := by
    refine (hint_compl_neg.const_mul (1 / R ^ 2)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with ξ hξ
    exact hpt ξ hξ
  refine ⟨hint, ?_⟩
  have hmono1 : ∫ ξ in (closedBall (0 : E) R)ᶜ,
        ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α) ≤
      (1 / R ^ 2) * ∫ ξ in (closedBall (0 : E) R)ᶜ,
        ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) - 2 + α) := by
    calc ∫ ξ in (closedBall (0 : E) R)ᶜ,
          ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α)
        ≤ ∫ ξ in (closedBall (0 : E) R)ᶜ,
            (1 / R ^ 2) * (‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
              ‖ξ‖ ^ ((n : ℝ) - 2 + α)) := by
          refine setIntegral_mono_on hint (hint_compl_neg.const_mul _)
            isClosed_closedBall.measurableSet.compl fun ξ hξ ↦ ?_
          have h := hpt ξ hξ
          rwa [Real.norm_of_nonneg (div_nonneg (sq_nonneg _)
            (Real.rpow_nonneg (norm_nonneg _) _))] at h
      _ = (1 / R ^ 2) * ∫ ξ in (closedBall (0 : E) R)ᶜ,
            ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
              ‖ξ‖ ^ ((n : ℝ) - 2 + α) := integral_const_mul _ _
  have hmono2 : ∫ ξ in (closedBall (0 : E) R)ᶜ,
        ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) - 2 + α) ≤
      ∫ ξ : E,
        ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) - 2 + α) :=
    setIntegral_le_integral h_int_neg
      (ae_of_all _ fun ξ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  exact hmono1.trans (mul_le_mul_of_nonneg_left hmono2 (by positivity))

/-- Optimal-radius interpolation inequality: if
`E₊ ≤ A d₁² R^{2-α} / (2 - α) + B E₋ / R²` for every `R > 0`, then
`E₊ ≤ D d₁^{4/(4-α)} E₋^{(2-α)/(4-α)}` where
`D = A^{2/(4-α)} B^{(2-α)/(4-α)} (2^{(2-α)/(4-α)}/(2-α) + (1/2)^{2/(4-α)})`. -/
theorem rpow_optimization_bound {α A B d₁ E_pos E_neg : ℝ} (hα2 : α < 2)
    (hA : 0 < A) (hB : 0 < B) (hd₁ : 0 ≤ d₁) (hE_neg : 0 ≤ E_neg)
    (hbound : ∀ R : ℝ, 0 < R → E_pos ≤ A * d₁ ^ 2 * (R ^ (2 - α) / (2 - α)) + B * E_neg / R ^ 2) :
    E_pos ≤
      (A ^ (2 / (4 - α)) * B ^ ((2 - α) / (4 - α)) *
          ((2 : ℝ) ^ ((2 - α) / (4 - α)) / (2 - α) + (1 / 2 : ℝ) ^ (2 / (4 - α)))) *
        d₁ ^ (4 / (4 - α)) * E_neg ^ ((2 - α) / (4 - α)) := by
  have h4a : 0 < 4 - α := by linarith
  have h2a : 0 < 2 - α := by linarith
  rcases eq_or_lt_of_le hd₁ with rfl | hd₁_pos
  · have hzero : E_pos ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain hEn | hEn := eq_or_lt_of_le hE_neg
      · have h1 := hbound 1 zero_lt_one
        rw [← hEn] at h1
        linarith
      · set R := Real.sqrt (2 * B * E_neg / ε) + 1
        have hR : 0 < R := by positivity
        have hR_sq : 2 * B * E_neg / ε < R ^ 2 := by
          have hsq : 2 * B * E_neg / ε = (Real.sqrt (2 * B * E_neg / ε)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
          rw [hsq]
          nlinarith [Real.sqrt_nonneg (2 * B * E_neg / ε)]
        have h1 := hbound R hR
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
          zero_add] at h1
        have h2 : B * E_neg / R ^ 2 < ε := by
          rw [div_lt_iff₀ (sq_pos_of_pos hR)]
          calc B * E_neg < 2 * B * E_neg := by nlinarith
            _ = (2 * B * E_neg / ε) * ε := by field_simp [hε.ne']
            _ < R ^ 2 * ε := by gcongr
            _ = ε * R ^ 2 := by ring
        linarith
    have hpow0 : (0 : ℝ) ^ (4 / (4 - α)) = 0 := Real.zero_rpow (by positivity)
    simpa [hpow0] using hzero
  rcases eq_or_lt_of_le hE_neg with rfl | hEn_pos
  · have hzero : E_pos ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      rw [zero_add]
      set R := (ε * (2 - α) / (2 * A * d₁ ^ 2)) ^ (1 / (2 - α))
      have hR : 0 < R := by positivity
      have h1 := hbound R hR
      simp only [mul_zero, zero_div, add_zero] at h1
      have hRr : R ^ (2 - α) = ε * (2 - α) / (2 * A * d₁ ^ 2) := by
        dsimp only [R]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2a.ne', Real.rpow_one]
      rw [hRr] at h1
      have hterm : A * d₁ ^ 2 * (ε * (2 - α) / (2 * A * d₁ ^ 2) / (2 - α)) = ε / 2 := by
        field_simp [hA.ne', hd₁_pos.ne', h2a.ne']
      linarith
    have hpow0 : (0 : ℝ) ^ ((2 - α) / (4 - α)) = 0 := Real.zero_rpow (by positivity)
    simpa [hpow0] using hzero
  -- Positive interior case: optimize at `R = (2 B E₋ / (A d₁²))^{1 / (4 - α)}`.
  set M : ℝ := 2 * B * E_neg / (A * d₁ ^ 2)
  have hM : 0 < M := by positivity
  set R : ℝ := M ^ (1 / (4 - α))
  have hR : 0 < R := by positivity
  have h1 := hbound R hR
  have hR1 : R ^ (2 - α) = M ^ ((2 - α) / (4 - α)) := by
    dsimp only [R]
    rw [← Real.rpow_mul hM.le, one_div_mul_eq_div]
  have hR2 : (R ^ 2)⁻¹ = M ^ (-(2 / (4 - α))) := by
    dsimp only [R]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hM.le, ← Real.rpow_neg hM.le]
    congr 1; push_cast; ring
  have hM_eq1 : A * d₁ ^ 2 * (M ^ ((2 - α) / (4 - α)) / (2 - α)) =
      A ^ (2 / (4 - α)) * B ^ ((2 - α) / (4 - α)) *
        ((2 : ℝ) ^ ((2 - α) / (4 - α)) / (2 - α)) *
        d₁ ^ (4 / (4 - α)) * E_neg ^ ((2 - α) / (4 - α)) := by
    have hM_pow : M ^ ((2 - α) / (4 - α)) =
        (2 : ℝ) ^ ((2 - α) / (4 - α)) * B ^ ((2 - α) / (4 - α)) *
          E_neg ^ ((2 - α) / (4 - α)) *
          (A ^ (-((2 - α) / (4 - α))) * d₁ ^ (-(2 * (2 - α) / (4 - α)))) := by
      dsimp only [M]
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hEn_pos.le,
        Real.mul_rpow zero_le_two hB.le,
        Real.mul_rpow hA.le (sq_nonneg d₁),
        div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg hA.le, ← Real.rpow_neg (sq_nonneg d₁),
        ← Real.rpow_natCast d₁ 2, ← Real.rpow_mul hd₁_pos.le]
      congr 1; ring_nf
    rw [hM_pow]
    have hA_comb : A * A ^ (-((2 - α) / (4 - α))) = A ^ (2 / (4 - α)) := by
      nth_rw 1 [← Real.rpow_one A]
      rw [← Real.rpow_add hA]; congr 1; field_simp [h4a.ne']; ring
    have hd_comb : d₁ ^ 2 * d₁ ^ (-(2 * (2 - α) / (4 - α))) = d₁ ^ (4 / (4 - α)) := by
      rw [← Real.rpow_natCast d₁ 2, ← Real.rpow_add hd₁_pos]
      congr 1; push_cast; field_simp [h4a.ne']; ring
    calc A * d₁ ^ 2 * ((2 ^ ((2 - α) / (4 - α)) * B ^ ((2 - α) / (4 - α)) *
            E_neg ^ ((2 - α) / (4 - α)) * (A ^ (-((2 - α) / (4 - α))) *
            d₁ ^ (-(2 * (2 - α) / (4 - α))))) / (2 - α))
        = (A * A ^ (-((2 - α) / (4 - α)))) * (d₁ ^ 2 * d₁ ^ (-(2 * (2 - α) / (4 - α)))) *
            B ^ ((2 - α) / (4 - α)) * (2 ^ ((2 - α) / (4 - α)) / (2 - α)) *
            E_neg ^ ((2 - α) / (4 - α)) := by ring
      _ = A ^ (2 / (4 - α)) * B ^ ((2 - α) / (4 - α)) *
            ((2 : ℝ) ^ ((2 - α) / (4 - α)) / (2 - α)) *
            d₁ ^ (4 / (4 - α)) * E_neg ^ ((2 - α) / (4 - α)) := by
          rw [hA_comb, hd_comb]; ring
  have hM_eq2 : B * E_neg / R ^ 2 =
      A ^ (2 / (4 - α)) * B ^ ((2 - α) / (4 - α)) *
        ((1 / 2 : ℝ) ^ (2 / (4 - α))) *
        d₁ ^ (4 / (4 - α)) * E_neg ^ ((2 - α) / (4 - α)) := by
    rw [div_eq_mul_inv, hR2]
    have hM_pow : M ^ (-(2 / (4 - α))) =
        (1 / 2 : ℝ) ^ (2 / (4 - α)) * B ^ (-(2 / (4 - α))) *
          E_neg ^ (-(2 / (4 - α))) * (A ^ (2 / (4 - α)) * d₁ ^ (4 / (4 - α))) := by
      have hM_inv : M⁻¹ = (A * d₁ ^ 2) / (2 * B * E_neg) := by
        dsimp only [M]; rw [inv_div]
      calc M ^ (-(2 / (4 - α)))
          = M⁻¹ ^ (2 / (4 - α)) := by rw [Real.rpow_neg hM.le, ← Real.inv_rpow hM.le]
        _ = (A * d₁ ^ 2) ^ (2 / (4 - α)) / (2 * B * E_neg) ^ (2 / (4 - α)) := by
            rw [hM_inv, Real.div_rpow (by positivity) (by positivity)]
        _ = (A ^ (2 / (4 - α)) * (d₁ ^ 2) ^ (2 / (4 - α))) *
              ((2 : ℝ) ^ (2 / (4 - α)) * B ^ (2 / (4 - α)) * E_neg ^ (2 / (4 - α)))⁻¹ := by
            rw [Real.mul_rpow hA.le (sq_nonneg d₁), Real.mul_rpow (by positivity) hEn_pos.le,
              Real.mul_rpow zero_le_two hB.le, div_eq_mul_inv]
        _ = (1 / 2 : ℝ) ^ (2 / (4 - α)) * B ^ (-(2 / (4 - α))) *
              E_neg ^ (-(2 / (4 - α))) * (A ^ (2 / (4 - α)) * d₁ ^ (4 / (4 - α))) := by
            rw [mul_inv, mul_inv, ← Real.inv_rpow zero_le_two, one_div,
              ← Real.rpow_neg hB.le, ← Real.rpow_neg hEn_pos.le,
              ← Real.rpow_natCast d₁ 2, ← Real.rpow_mul hd₁_pos.le]
            have h4 : (2 : ℕ) * (2 / (4 - α)) = 4 / (4 - α) := by push_cast; ring
            rw [h4]
            ring
    rw [hM_pow]
    have hB_comb : B * B ^ (-(2 / (4 - α))) = B ^ ((2 - α) / (4 - α)) := by
      nth_rw 1 [← Real.rpow_one B]
      rw [← Real.rpow_add hB]; congr 1; field_simp [h4a.ne']; ring
    have hE_comb : E_neg * E_neg ^ (-(2 / (4 - α))) = E_neg ^ ((2 - α) / (4 - α)) := by
      nth_rw 1 [← Real.rpow_one E_neg]
      rw [← Real.rpow_add hEn_pos]; congr 1; field_simp [h4a.ne']; ring
    calc B * E_neg * ((1 / 2 : ℝ) ^ (2 / (4 - α)) * B ^ (-(2 / (4 - α))) *
            E_neg ^ (-(2 / (4 - α))) * (A ^ (2 / (4 - α)) * d₁ ^ (4 / (4 - α))))
        = A ^ (2 / (4 - α)) * (B * B ^ (-(2 / (4 - α)))) * ((1 / 2 : ℝ) ^ (2 / (4 - α))) *
            d₁ ^ (4 / (4 - α)) * (E_neg * E_neg ^ (-(2 / (4 - α)))) := by ring
      _ = A ^ (2 / (4 - α)) * B ^ ((2 - α) / (4 - α)) *
            ((1 / 2 : ℝ) ^ (2 / (4 - α))) *
            d₁ ^ (4 / (4 - α)) * E_neg ^ ((2 - α) / (4 - α)) := by
          rw [hB_comb, hE_comb]
  rw [hR1] at h1
  calc E_pos ≤ A * d₁ ^ 2 * (M ^ ((2 - α) / (4 - α)) / (2 - α)) + B * E_neg / R ^ 2 := h1
    _ = (A ^ (2 / (4 - α)) * B ^ ((2 - α) / (4 - α)) *
            ((2 : ℝ) ^ ((2 - α) / (4 - α)) / (2 - α) + (1 / 2 : ℝ) ^ (2 / (4 - α)))) *
          d₁ ^ (4 / (4 - α)) * E_neg ^ ((2 - α) / (4 - α)) := by
        rw [hM_eq1, hM_eq2]; ring

/-- Frequency-splitting upper bound relating `E_α(f, g)`, `d₁(f, g)`, and `E_{-(2-α)}(f, g)` for
`dim E ≥ 2`, `0 < α < 2`, and `R > 0`:
`E_α(f, g) ≤ A_{n,α} d₁(f, g)² R^{2-α} / (2 - α) + B_{n,α} E_{-(2-α)}(f, g) / R²`. -/
theorem energyDistDensity_le_freq_split {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 2 ≤ Module.finrank ℝ E) {α R : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hR : 0 < R)
    {f g : E → ℝ} (hf0 : ∀ᵐ x, 0 ≤ f x) (hg0 : ∀ᵐ x, 0 ≤ g x)
    (hf : Integrable f) (hg : Integrable g)
    (hf1 : ∫ x : E, f x = 1) (hg1 : ∫ x : E, g x = 1)
    (hfα : Integrable (fun x : E ↦ ‖x‖ ^ α * f x))
    (hgα : Integrable (fun x : E ↦ ‖x‖ ^ α * g x))
    (h_abs : Integrable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ (-(2 - α)) * |(f p.1 - g p.1) * (f p.2 - g p.2)|))
    (hbdd : BddAbove (Set.range fun ξ : E ↦
      ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ / ‖ξ‖)) :
    energyDistDensity α f g ≤
      heatInterpConstA (Module.finrank ℝ E) α * fourierDistOne f g ^ 2 *
        (R ^ (2 - α) / (2 - α)) +
      heatInterpConstB (Module.finrank ℝ E) α * negEnergyDistDensity α f g / R ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  set n := Module.finrank ℝ E
  obtain ⟨hint_neg, hev_neg⟩ := negEnergyDistDensity_eq_fourier hn hα0 hα2 hf hg h_abs
  obtain ⟨hint_low, hlow⟩ :=
    low_freq_fourier_bound hα0 hα2 hR.le hf hg (hf1.trans hg1.symm) hbdd
  obtain ⟨hint_high, hhigh⟩ := high_freq_fourier_bound_raw hR hf hg hint_neg
  have hint_all : Integrable (fun ξ : E ↦
      ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α)) := by
    rw [← integrableOn_univ, ← Set.union_compl_self (closedBall (0 : E) R)]
    exact hint_low.union hint_high
  have hsplit : ∫ ξ : E,
        ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α) =
      (∫ ξ in closedBall (0 : E) R,
        ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α)) +
      (∫ ξ in (closedBall (0 : E) R)ᶜ,
        ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α)) :=
    (integral_add_compl isClosed_closedBall.measurableSet hint_all).symm
  have hc_pos : 0 < energyDistConst n α := energyDistConst_pos n hα0 hα2
  have hd_pos : 0 < negOrderEnergyConst n α := negOrderEnergyConst_pos hn hα0 hα2
  have hev_high :
      energyDistConst n α * ∫ ξ in (closedBall (0 : E) R)ᶜ,
          ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α) ≤
        heatInterpConstB n α * negEnergyDistDensity α f g / R ^ 2 := by
    calc energyDistConst n α * ∫ ξ in (closedBall (0 : E) R)ᶜ,
            ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) + α)
        ≤ energyDistConst n α * ((1 / R ^ 2) * ∫ ξ : E,
            ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) - 2 + α)) :=
          mul_le_mul_of_nonneg_left hhigh hc_pos.le
      _ = (energyDistConst n α / negOrderEnergyConst n α) *
            (negOrderEnergyConst n α * ∫ ξ : E,
              ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
                ‖ξ‖ ^ ((n : ℝ) - 2 + α)) / R ^ 2 := by
          field_simp [hd_pos.ne', hR.ne']
      _ = heatInterpConstB n α * negEnergyDistDensity α f g / R ^ 2 := by
          rw [energyDistConst_div_negOrderEnergyConst hn hα0 hα2, ← hev_neg, heatInterpConstB_def]
  rw [energyDistDensity_eq_fourier hα0 hα2 hf.aestronglyMeasurable hg.aestronglyMeasurable
    hf0 hg0 hf hg hf1 hg1 hfα hgα, hsplit, mul_add]
  exact add_le_add hlow hev_high

/-- Interpolation inequality controlling `E_α(f, g)` by `d₁(f, g)` and `E_{-(2-α)}(f, g)` for
`dim E ≥ 2` and `0 < α < 2`:
`E_α(f, g) ≤ D_{n,α} d₁(f, g)^{4/(4-α)} E_{-(2-α)}(f, g)^{(2-α)/(4-α)}`. -/
theorem energyDistDensity_le_heatInterp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 2 ≤ Module.finrank ℝ E) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {f g : E → ℝ} (hf0 : ∀ᵐ x, 0 ≤ f x) (hg0 : ∀ᵐ x, 0 ≤ g x)
    (hf : Integrable f) (hg : Integrable g)
    (hf1 : ∫ x : E, f x = 1) (hg1 : ∫ x : E, g x = 1)
    (hfα : Integrable (fun x : E ↦ ‖x‖ ^ α * f x))
    (hgα : Integrable (fun x : E ↦ ‖x‖ ^ α * g x))
    (h_abs : Integrable (fun p : E × E ↦
      ‖p.1 - p.2‖ ^ (-(2 - α)) * |(f p.1 - g p.1) * (f p.2 - g p.2)|))
    (hbdd : BddAbove (Set.range fun ξ : E ↦
      ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ / ‖ξ‖)) :
    energyDistDensity α f g ≤
      heatInterpConstD (Module.finrank ℝ E) α *
        fourierDistOne f g ^ (4 / (4 - α)) *
        negEnergyDistDensity α f g ^ ((2 - α) / (4 - α)) := by
  have hbound := rpow_optimization_bound hα2
    (heatInterpConstA_pos (by omega : 1 ≤ Module.finrank ℝ E) hα0 hα2)
    (heatInterpConstB_pos hn hα0)
    (fourierDistOne_nonneg f g)
    (negEnergyDistDensity_nonneg hn hα0 hα2 hf hg h_abs)
    (fun R hR ↦ energyDistDensity_le_freq_split hn hα0 hα2 hR hf0 hg0 hf hg hf1 hg1 hfα hgα
      h_abs hbdd)
  simpa only [← heatInterpConstD_def] using hbound

end InterpolationBounds

/-! ### Heat-equation Fourier evolution and monotonicity of `d₁` -/

section HeatFourierEvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fourier transform of the Laplacian for an integrable `C²` function whose first and second
Fréchet derivatives are integrable:
`paperCharFunDensity (Δ u) ξ = -‖ξ‖² · paperCharFunDensity u ξ`. -/
theorem paperCharFunDensity_laplacian {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : Integrable u) (hu1 : Integrable (fderiv ℝ u))
    (hu2 : Integrable (iteratedFDeriv ℝ 2 u)) (ξ : E) :
    paperCharFunDensity (Δ u) ξ = ((-(‖ξ‖ ^ 2) : ℝ) : ℂ) * paperCharFunDensity u ξ := by
  set uC : E → ℂ := fun x ↦ (u x : ℂ)
  have huC_cd : ContDiff ℝ 2 uC := Complex.ofRealCLM.contDiff.comp hu
  have huC_int : ∀ m ≤ 2, Integrable (iteratedFDeriv ℝ m uC) := by
    intro m hm
    have hsm : AEStronglyMeasurable (iteratedFDeriv ℝ m uC) volume :=
      (huC_cd.continuous_iteratedFDeriv (by exact_mod_cast hm)).aestronglyMeasurable
    have hbnd : ∀ x : E, ‖iteratedFDeriv ℝ m uC x‖ ≤ ‖iteratedFDeriv ℝ m u x‖ := by
      intro x
      have hm' : (m : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hm
      have hle := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (f := u) (x := x)
        (n := m) (hu.of_le hm').contDiffAt le_rfl
      have hnorm : ‖Complex.ofRealCLM‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ ?_
        simp [Complex.norm_real]
      exact hle.trans (mul_le_of_le_one_left (norm_nonneg _) hnorm)
    interval_cases m
    · refine hu0.norm.mono' hsm (ae_of_all _ fun x ↦ ?_)
      simpa [norm_iteratedFDeriv_zero] using hbnd x
    · refine hu1.norm.mono' hsm (ae_of_all _ fun x ↦ ?_)
      simpa [norm_iteratedFDeriv_one] using hbnd x
    · exact hu2.norm.mono' hsm (ae_of_all _ fun x ↦ hbnd x)
  set b := stdOrthonormalBasis ℝ E
  have hΔC (x : E) : (Δ u x : ℂ) = ∑ i, iteratedFDeriv ℝ 2 uC x ![b i, b i] := by
    have hclm : Complex.ofRealCLM (Δ u x) = Δ (Complex.ofRealCLM ∘ u) x :=
      (hu.contDiffAt.laplacian_CLM_comp_left).symm
    change (Complex.ofRealCLM (Δ u x)) = _
    rw [hclm, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    rfl
  have hterm_int (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x : E ↦ iteratedFDeriv ℝ 2 uC x ![b i, b i]) := by
    refine (huC_int 2 le_rfl).norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℂ ![b i, b i]).continuous.comp
        (huC_cd.continuous_iteratedFDeriv le_rfl)).aestronglyMeasurable
    · have hprod : ∏ j : Fin 2, ‖![b i, b i] j‖ = 1 := by
        simp [b.norm_eq_one i]
      calc ‖iteratedFDeriv ℝ 2 uC x ![b i, b i]‖
          ≤ ‖iteratedFDeriv ℝ 2 uC x‖ * ∏ j : Fin 2, ‖![b i, b i] j‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 uC x‖ := by rw [hprod, mul_one]
  set w : E := (2 * Real.pi)⁻¹ • ξ
  have hfour_term (i : Fin (Module.finrank ℝ E)) :
      𝓕 (fun x : E ↦ iteratedFDeriv ℝ 2 uC x ![b i, b i]) w =
        ((-(4 * Real.pi ^ 2 * ⟪w, b i⟫_ℝ ^ 2) : ℝ) : ℂ) * 𝓕 uC w := by
    rw [← Real.fourier_continuousMultilinearMap_apply (huC_int 2 le_rfl),
      Real.fourier_iteratedFDeriv huC_cd (fun n hn ↦ huC_int n (by exact_mod_cast hn)) le_rfl,
      VectorFourier.fourierPowSMulRight_apply]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_apply,
      Complex.real_smul]
    rw [innerSL_apply_apply]
    push_cast
    rw [show (-(2 * (Real.pi : ℂ) * Complex.I)) ^ 2 = -4 * (Real.pi : ℂ) ^ 2 by
      ring_nf; rw [Complex.I_sq]; ring]
    ring
  rw [paperCharFunDensity_eq_fourier, paperCharFunDensity_eq_fourier]
  have heq_sum : (fun x : E ↦ (Δ u x : ℂ)) =
      fun x : E ↦ ∑ i, iteratedFDeriv ℝ 2 uC x ![b i, b i] := funext hΔC
  rw [heq_sum]
  change 𝓕 (fun x : E ↦ ∑ i, iteratedFDeriv ℝ 2 uC x ![b i, b i]) w = _
  have hfourier_sum :
      𝓕 (fun x : E ↦ ∑ i, iteratedFDeriv ℝ 2 uC x ![b i, b i]) w =
        ∑ i, 𝓕 (fun x : E ↦ iteratedFDeriv ℝ 2 uC x ![b i, b i]) w := by
    simp_rw [Real.fourier_eq]
    have hsm : (fun x : E ↦ (𝐞 (-⟪x, w⟫_ℝ)) • ∑ i, iteratedFDeriv ℝ 2 uC x ![b i, b i]) =
        fun x : E ↦ ∑ i, (𝐞 (-⟪x, w⟫_ℝ)) • iteratedFDeriv ℝ 2 uC x ![b i, b i] := by
      ext x; rw [Finset.smul_sum]
    rw [hsm, integral_finsetSum]
    intro i _
    exact (Real.fourierIntegral_convergent_iff w).mpr (hterm_int i)
  rw [hfourier_sum]
  simp_rw [hfour_term]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  have hsum_inner : ∑ i, -(4 * Real.pi ^ 2 * ⟪w, b i⟫_ℝ ^ 2) = -(‖ξ‖ ^ 2) := by
    simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hsq : ∑ i, ⟪w, b i⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
      have h := b.sum_sq_norm_inner_right w
      simpa [real_inner_comm w, Real.norm_eq_abs, sq_abs] using h
    rw [hsq]
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹),
      mul_pow]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hsum_inner]

/-- Fourier transform of a heat-kernel convolution:
`paperCharFunDensity (heatKernel t ⋆ f₀) ξ = exp(-t ‖ξ‖²) · paperCharFunDensity f₀ ξ`. -/
theorem paperCharFunDensity_heatKernel_convolution {t : ℝ} (ht : 0 < t) {f₀ : E → ℝ}
    (hf₀ : Integrable f₀) (ξ : E) :
    paperCharFunDensity (TauCeti.heatKernel t ⋆ f₀) ξ =
      Complex.exp ((-(t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * paperCharFunDensity f₀ ξ := by
  rw [paperCharFunDensity_eq_fourier, paperCharFunDensity_eq_fourier]
  have hconv_eq : (fun x : E ↦ ((TauCeti.heatKernel t ⋆ f₀) x : ℂ)) =
      (fun x : E ↦ (TauCeti.heatKernel t x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x : E ↦ (f₀ x : ℂ)) := by
    ext x
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply,
      ContinuousLinearMap.mul_apply', smul_eq_mul]
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp
  have hfour :
      𝓕 ((fun x : E ↦ (TauCeti.heatKernel t x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (fun x : E ↦ (f₀ x : ℂ))) ((2 * Real.pi)⁻¹ • ξ) =
        𝓕 (fun x : E ↦ (TauCeti.heatKernel t x : ℂ)) ((2 * Real.pi)⁻¹ • ξ) *
          𝓕 (fun x : E ↦ (f₀ x : ℂ)) ((2 * Real.pi)⁻¹ • ξ) := by
    convert Real.fourier_mul_convolution_eq
      (TauCeti.integrable_heatKernel ht).ofReal hf₀.ofReal ((2 * Real.pi)⁻¹ • ξ)
    infer_instance
  rw [hconv_eq, hfour, TauCeti.fourier_heatKernel ht, Complex.ofReal_exp]
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

/-- Time derivative of `paperCharFunDensity (f s) ξ` at positive times `t > 0` along a classical
solution of `∂ₜ f = Δf`. -/
theorem hasDerivAt_paperCharFunDensity_heat {f : ℝ → E → ℝ} {t : ℝ} (ht : 0 < t)
    (hf_int : ∀ s ≥ 0, Integrable (f s))
    (hf_cd : ∀ s ≥ 0, ContDiff ℝ 2 (f s))
    (hf1 : ∀ s ≥ 0, Integrable (fderiv ℝ (f s)))
    (hf2 : ∀ s ≥ 0, Integrable (iteratedFDeriv ℝ 2 (f s)))
    (hderiv : ∀ s ≥ 0, ∀ x : E, HasDerivAt (fun r ↦ f r x) (Δ (f s) x) s)
    (hdom : ∃ ε > 0, ∃ bound : E → ℝ, Integrable bound ∧
      (∀ᵐ x : E, ∀ s ∈ ball t ε ∩ Ici 0, ‖Δ (f s) x‖ ≤ bound x))
    (ξ : E) :
    HasDerivAt (fun s ↦ paperCharFunDensity (f s) ξ)
      (((-(‖ξ‖ ^ 2) : ℝ) : ℂ) * paperCharFunDensity (f t) ξ) t := by
  obtain ⟨ε, hε, bound, hb, hbd⟩ := hdom
  set δ := min ε t
  have hδ : 0 < δ := lt_min hε ht
  have hsub : ball t δ ⊆ ball t ε ∩ Ici 0 := fun s hs ↦ by
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    exact ⟨mem_ball.mpr (lt_of_lt_of_le (abs_lt.mpr hs) (min_le_left _ _)),
      mem_Ici.mpr (by linarith [hs.1, min_le_right ε t])⟩
  have hphase_int : ∀ u : E → ℝ, Integrable u →
      Integrable (fun x : E ↦ Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) * (u x : ℂ)) := by
    intro u hu
    refine hu.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (by fun_prop : Continuous fun x : E ↦
        Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ)))).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_exp]; simp [Real.norm_eq_abs]
  have hΔ_int : Integrable (Δ (f t)) := by
    refine hb.mono' (hf_cd t ht.le).continuous_laplacian.aestronglyMeasurable ?_
    filter_upwards [hbd] with x hx
    exact hx t ⟨mem_ball_self hε, mem_Ici.mpr ht.le⟩
  have hd_raw := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t hδ)
    (F := fun s x ↦ Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) * (f s x : ℂ))
    (F' := fun s x ↦ Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) * (Δ (f s) x : ℂ))
    (bound := bound)
    (Filter.Eventually.mono (ball_mem_nhds t hδ) fun s hs ↦
      (hphase_int (f s) (hf_int s (hsub hs).2)).aestronglyMeasurable)
    (hphase_int (f t) (hf_int t ht.le))
    (hphase_int (Δ (f t)) hΔ_int).aestronglyMeasurable
    (by
      filter_upwards [hbd] with x hx s hs
      rw [norm_mul, Complex.norm_exp]
      simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, neg_zero, Real.exp_zero, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact hx s (hsub hs))
    hb
    (ae_of_all _ fun x s hs ↦ by
      have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        (hderiv s (hsub hs).2 x)).const_mul
        (Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))))
      refine hd.congr_deriv ?_
      simp [Complex.ofRealCLM_apply])
  have heq : paperCharFunDensity (Δ (f t)) ξ =
      ((-(‖ξ‖ ^ 2) : ℝ) : ℂ) * paperCharFunDensity (f t) ξ :=
    paperCharFunDensity_laplacian (hf_cd t ht.le) (hf_int t ht.le) (hf1 t ht.le)
      (hf2 t ht.le) ξ
  have hd2 : HasDerivAt (fun s ↦ paperCharFunDensity (f s) ξ)
      (paperCharFunDensity (Δ (f t)) ξ) t := hd_raw.2
  rwa [heq] at hd2

/-- Right continuity of `s ↦ paperCharFunDensity (f s) ξ` at `s = 0` for a classical solution of
`∂ₜ f = Δf` with locally dominated `Δf` near `0`. -/
theorem continuousWithinAt_paperCharFunDensity_heat_zero {f : ℝ → E → ℝ}
    (hf_int : ∀ s ≥ 0, Integrable (f s))
    (hderiv : ∀ s ≥ 0, ∀ x : E, HasDerivAt (fun r ↦ f r x) (Δ (f s) x) s)
    (hdom0 : ∃ ε > 0, ∃ bound : E → ℝ, Integrable bound ∧
      (∀ᵐ x : E, ∀ s ∈ ball 0 ε ∩ Ici 0, ‖Δ (f s) x‖ ≤ bound x))
    (ξ : E) :
    ContinuousWithinAt (fun s ↦ paperCharFunDensity (f s) ξ) (Ici 0) 0 := by
  obtain ⟨ε, hε, bound, hb, hbd⟩ := hdom0
  have hphase_int : ∀ u : E → ℝ, Integrable u →
      Integrable (fun x : E ↦ Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) * (u x : ℂ)) := by
    intro u hu
    refine hu.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (by fun_prop : Continuous fun x : E ↦
        Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ)))).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_exp]; simp [Real.norm_eq_abs]
  have hmem : Ico (0 : ℝ) ε ∈ 𝓝[Ici (0 : ℝ)] 0 := by
    rw [← Set.Ici_inter_Iio]
    exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hε))
  simp_rw [paperCharFunDensity_def]
  refine continuousWithinAt_of_dominated (bound := fun x ↦ ‖f 0 x‖ + ε * bound x) ?_ ?_
    ((hf_int 0 le_rfl).norm.add (hb.const_mul ε)) ?_
  · refine Filter.Eventually.mono hmem fun s hs ↦
      (hphase_int (f s) (hf_int s hs.1)).aestronglyMeasurable
  · refine Filter.Eventually.mono hmem fun s hs ↦ ?_
    filter_upwards [hbd] with x hx
    have hsub_bound : ‖f s x - f 0 x‖ ≤ bound x * ‖s - 0‖ := by
      refine (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r ↦ f r x) (f' := fun r ↦ Δ (f r) x)
        (fun r (hr : r ∈ Icc 0 s) ↦ (hderiv r hr.1 x).hasDerivWithinAt)
        (fun r (hr : r ∈ Icc 0 s) ↦ hx r ⟨mem_ball_zero_iff.mpr (by
          rw [Real.norm_eq_abs, abs_of_nonneg hr.1]; exact hr.2.trans_lt hs.2),
          mem_Ici.mpr hr.1⟩)
        ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
    have hf_le : ‖f s x‖ ≤ ‖f 0 x‖ + ε * bound x := by
      have h0_nn : 0 ≤ bound x := (norm_nonneg _).trans
        (hx 0 ⟨mem_ball_self hε, mem_Ici.mpr le_rfl⟩)
      calc ‖f s x‖ ≤ ‖f 0 x‖ + ‖f s x - f 0 x‖ := by
            have : f s x = f 0 x + (f s x - f 0 x) := by ring
            calc ‖f s x‖ = ‖f 0 x + (f s x - f 0 x)‖ := by rw [← this]
              _ ≤ ‖f 0 x‖ + ‖f s x - f 0 x‖ := norm_add_le _ _
        _ ≤ ‖f 0 x‖ + bound x * ‖s - 0‖ := by gcongr
        _ = ‖f 0 x‖ + bound x * s := by rw [sub_zero, Real.norm_of_nonneg hs.1]
        _ ≤ ‖f 0 x‖ + bound x * ε := by gcongr; exact hs.2.le
        _ = ‖f 0 x‖ + ε * bound x := by ring
    rw [norm_mul, Complex.norm_exp]
    simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, neg_zero, Real.exp_zero, one_mul,
      Complex.norm_real]
    simpa [Real.norm_eq_abs] using hf_le
  · refine ae_of_all _ fun x ↦ ?_
    have hc := (hderiv 0 le_rfl x).continuousAt.continuousWithinAt (s := Ici 0)
    exact continuousWithinAt_const.mul
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hc)

/-- Explicit Fourier evolution along the heat equation `∂ₜ f = Δf`:
`paperCharFunDensity (f t) ξ = exp(-t ‖ξ‖²) · paperCharFunDensity (f 0) ξ` for all `t ≥ 0`. -/
theorem paperCharFunDensity_heat_eq {f : ℝ → E → ℝ}
    (hf_int : ∀ s ≥ 0, Integrable (f s))
    (hf_cd : ∀ s ≥ 0, ContDiff ℝ 2 (f s))
    (hf1 : ∀ s ≥ 0, Integrable (fderiv ℝ (f s)))
    (hf2 : ∀ s ≥ 0, Integrable (iteratedFDeriv ℝ 2 (f s)))
    (hderiv : ∀ s ≥ 0, ∀ x : E, HasDerivAt (fun r ↦ f r x) (Δ (f s) x) s)
    (hdom : ∀ t₀ ≥ 0, ∃ ε > 0, ∃ bound : E → ℝ, Integrable bound ∧
      (∀ᵐ x : E, ∀ s ∈ ball t₀ ε ∩ Ici 0, ‖Δ (f s) x‖ ≤ bound x))
    {t : ℝ} (ht : 0 ≤ t) (ξ : E) :
    paperCharFunDensity (f t) ξ =
      Complex.exp ((-(t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * paperCharFunDensity (f 0) ξ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let g : ℝ → ℂ := fun s ↦ Complex.exp ((s * ‖ξ‖ ^ 2 : ℝ) : ℂ) * paperCharFunDensity (f s) ξ
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have h0 := continuousWithinAt_paperCharFunDensity_heat_zero hf_int hderiv
        (hdom 0 le_rfl) ξ
      have hexp : ContinuousWithinAt (fun r : ℝ ↦ Complex.exp ((r * ‖ξ‖ ^ 2 : ℝ) : ℂ))
          (Icc 0 t) 0 := by fun_prop
      exact hexp.mul (h0.mono Icc_subset_Ici_self)
    · have hd := hasDerivAt_paperCharFunDensity_heat hs_pos hf_int hf_cd hf1 hf2 hderiv
        (hdom s hs.1) ξ
      have hexp : ContinuousAt (fun r : ℝ ↦ Complex.exp ((r * ‖ξ‖ ^ 2 : ℝ) : ℂ)) s := by
        fun_prop
      exact (hexp.mul hd.continuousAt).continuousWithinAt
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := by
    intro s hs
    have hd1 : HasDerivAt (fun r : ℝ ↦ Complex.exp ((r * ‖ξ‖ ^ 2 : ℝ) : ℂ))
        (((‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.exp ((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) s := by
      have hr : HasDerivAt (fun r : ℝ ↦ r * ‖ξ‖ ^ 2) (‖ξ‖ ^ 2) s := by
        simpa using (hasDerivAt_id s).mul_const (‖ξ‖ ^ 2)
      have hlin : HasDerivAt (fun r : ℝ ↦ ((r * ‖ξ‖ ^ 2 : ℝ) : ℂ)) (((‖ξ‖ ^ 2 : ℝ) : ℂ)) s :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr).congr_deriv (by simp)
      simpa [mul_comm] using hlin.cexp
    have hd2 := hasDerivAt_paperCharFunDensity_heat hs.1 hf_int hf_cd hf1 hf2 hderiv
      (hdom s hs.1.le) ξ
    refine (hd1.mul hd2).congr_deriv ?_
    push_cast
    ring
  have hconst_real : ∀ (h : ℝ → ℝ), ContinuousOn h (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, HasDerivAt h 0 s) → h t = h 0 := by
    intro h hc hd
    have hmono : MonotoneOn h (Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hc
        (fun s hs ↦ by rw [interior_Icc] at hs; exact (hd s hs).hasDerivWithinAt)
        (fun _ _ ↦ le_rfl)
    have hanti : AntitoneOn h (Icc 0 t) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hc
        (fun s hs ↦ by rw [interior_Icc] at hs; exact (hd s hs).hasDerivWithinAt)
        (fun _ _ ↦ le_rfl)
    exact le_antisymm (hanti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le)
      (hmono ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le)
  have hre := hconst_real (fun s ↦ (g s).re) (Complex.continuous_re.comp_continuousOn hg_cont)
    fun s hs ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hg_deriv s hs)).congr_deriv (by simp)
  have him := hconst_real (fun s ↦ (g s).im) (Complex.continuous_im.comp_continuousOn hg_cont)
    fun s hs ↦ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hg_deriv s hs)).congr_deriv (by simp)
  have hg_eq : g t = g 0 := Complex.ext hre him
  dsimp only [g] at hg_eq
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul] at hg_eq
  calc paperCharFunDensity (f t) ξ
      = Complex.exp ((-(t * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          (Complex.exp ((t * ‖ξ‖ ^ 2 : ℝ) : ℂ) * paperCharFunDensity (f t) ξ) := by
          rw [← mul_assoc, ← Complex.exp_add, ← Complex.ofReal_add]
          simp
    _ = Complex.exp ((-(t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * paperCharFunDensity (f 0) ξ := by rw [hg_eq]

/-- Monotonicity of `d₁(f(t), g(t))` along the heat equation `∂ₜ u = Δu`:
for `0 ≤ s ≤ t`, `d₁(f(t), g(t)) ≤ d₁(f(s), g(s))` whenever the quotient is bounded at time `s`. -/
theorem fourierDistOne_heat_antitone {f g : ℝ → E → ℝ}
    (hf_int : ∀ r ≥ 0, Integrable (f r)) (hg_int : ∀ r ≥ 0, Integrable (g r))
    (hf_cd : ∀ r ≥ 0, ContDiff ℝ 2 (f r)) (hg_cd : ∀ r ≥ 0, ContDiff ℝ 2 (g r))
    (hf1 : ∀ r ≥ 0, Integrable (fderiv ℝ (f r))) (hg1 : ∀ r ≥ 0, Integrable (fderiv ℝ (g r)))
    (hf2 : ∀ r ≥ 0, Integrable (iteratedFDeriv ℝ 2 (f r)))
    (hg2 : ∀ r ≥ 0, Integrable (iteratedFDeriv ℝ 2 (g r)))
    (hf_deriv : ∀ r ≥ 0, ∀ x : E, HasDerivAt (fun u ↦ f u x) (Δ (f r) x) r)
    (hg_deriv : ∀ r ≥ 0, ∀ x : E, HasDerivAt (fun u ↦ g u x) (Δ (g r) x) r)
    (hf_dom : ∀ t₀ ≥ 0, ∃ ε > 0, ∃ bound : E → ℝ, Integrable bound ∧
      (∀ᵐ x : E, ∀ r ∈ ball t₀ ε ∩ Ici 0, ‖Δ (f r) x‖ ≤ bound x))
    (hg_dom : ∀ t₀ ≥ 0, ∃ ε > 0, ∃ bound : E → ℝ, Integrable bound ∧
      (∀ᵐ x : E, ∀ r ∈ ball t₀ ε ∩ Ici 0, ‖Δ (g r) x‖ ≤ bound x))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hbdd : BddAbove (Set.range fun ξ : E ↦
      ‖paperCharFunDensity (f s) ξ - paperCharFunDensity (g s) ξ‖ / ‖ξ‖)) :
    BddAbove (Set.range fun ξ : E ↦
        ‖paperCharFunDensity (f t) ξ - paperCharFunDensity (g t) ξ‖ / ‖ξ‖) ∧
      fourierDistOne (f t) (g t) ≤ fourierDistOne (f s) (g s) := by
  have ht : 0 ≤ t := hs.trans hst
  have hpt (ξ : E) :
      ‖paperCharFunDensity (f t) ξ - paperCharFunDensity (g t) ξ‖ ≤
        ‖paperCharFunDensity (f s) ξ - paperCharFunDensity (g s) ξ‖ := by
    rw [paperCharFunDensity_heat_eq hf_int hf_cd hf1 hf2 hf_deriv hf_dom ht ξ,
      paperCharFunDensity_heat_eq hg_int hg_cd hg1 hg2 hg_deriv hg_dom ht ξ,
      paperCharFunDensity_heat_eq hf_int hf_cd hf1 hf2 hf_deriv hf_dom hs ξ,
      paperCharFunDensity_heat_eq hg_int hg_cd hg1 hg2 hg_deriv hg_dom hs ξ]
    have hfact : Complex.exp ((-(t * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
        Complex.exp ((-((t - s) * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          Complex.exp ((-(s * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.exp_add, ← Complex.ofReal_add]
      congr 2; ring
    rw [hfact, mul_assoc, mul_assoc, ← mul_sub, ← mul_sub, norm_mul]
    have hle1 : ‖Complex.exp ((-((t - s) * ‖ξ‖ ^ 2) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hst) (sq_nonneg _))
    exact mul_le_of_le_one_left (norm_nonneg _) hle1
  have hbdd_t : BddAbove (Set.range fun ξ : E ↦
      ‖paperCharFunDensity (f t) ξ - paperCharFunDensity (g t) ξ‖ / ‖ξ‖) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    calc ‖paperCharFunDensity (f t) ξ - paperCharFunDensity (g t) ξ‖ / ‖ξ‖
        ≤ ‖paperCharFunDensity (f s) ξ - paperCharFunDensity (g s) ξ‖ / ‖ξ‖ :=
          div_le_div_of_nonneg_right (hpt ξ) (norm_nonneg _)
      _ ≤ M := hM ⟨ξ, rfl⟩
  refine ⟨hbdd_t, ?_⟩
  rw [fourierDistOne_def, fourierDistOne_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨ξ, rfl⟩
  calc ‖paperCharFunDensity (f t) ξ - paperCharFunDensity (g t) ξ‖ / ‖ξ‖
      ≤ ‖paperCharFunDensity (f s) ξ - paperCharFunDensity (g s) ξ‖ / ‖ξ‖ :=
        div_le_div_of_nonneg_right (hpt ξ) (norm_nonneg _)
    _ ≤ sSup (Set.range fun ξ : E ↦
          ‖paperCharFunDensity (f s) ξ - paperCharFunDensity (g s) ξ‖ / ‖ξ‖) :=
        le_csSup hbdd ⟨ξ, rfl⟩

end HeatFourierEvolution

/-! ### Polynomial ODE comparison theorem -/

section ODEDecay

/-- Integration of the differential inequality `y'(t) ≤ -C y(t)^{(4-α)/(2-α)}` (`α < 2`,
`C ≥ 0`, `y ≥ 0`, `y(0) > 0`):
`y(t) ≤ (1 / y(0)^{2/(2-α)} + C · (2 / (2 - α)) · t)^{-(2-α)/2}` for all `t ≥ 0`. -/
theorem rpow_decay_of_hasDerivAt_le {y y' : ℝ → ℝ} {α C : ℝ}
    (hα2 : α < 2) (hC : 0 ≤ C)
    (hy_nn : ∀ t ≥ 0, 0 ≤ y t) (hy0 : 0 < y 0)
    (hderiv : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hle : ∀ t ≥ 0, y' t ≤ -C * y t ^ ((4 - α) / (2 - α)))
    {t : ℝ} (ht : 0 ≤ t) :
    y t ≤ (1 / y 0 ^ (2 / (2 - α)) + C * (2 / (2 - α)) * t) ^ (-(2 - α) / 2) := by
  have h2a : 0 < 2 - α := by linarith
  have h4a : 0 < 4 - α := by linarith
  have hq : 0 < 2 / (2 - α) := by positivity
  have hbase_pos : 0 < 1 / y 0 ^ (2 / (2 - α)) + C * (2 / (2 - α)) * t := by positivity
  rcases eq_or_lt_of_le (hy_nn t ht) with hyt0 | hyt_pos
  · rw [← hyt0]
    exact (Real.rpow_pos_of_pos hbase_pos _).le
  -- Since `y' ≤ 0` on `[0, t]`, `y` is antitone on `[0, t]`, hence strictly positive on `[0, t]`.
  have hy_anti : AntitoneOn y (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := y') (convex_Icc 0 t) ?_ ?_ ?_
    · intro s hs; exact (hderiv s hs.1).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hderiv s hs.1.le).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have h1 := hle s hs0
      have hnonneg : 0 ≤ C * y s ^ ((4 - α) / (2 - α)) :=
        mul_nonneg hC (Real.rpow_nonneg (hy_nn s hs0) _)
      linarith
  have hy_pos : ∀ s ∈ Icc 0 t, 0 < y s := fun s hs ↦
    lt_of_lt_of_le hyt_pos (hy_anti hs ⟨ht, le_rfl⟩ hs.2)
  let q : ℝ := 2 / (2 - α)
  let p : ℝ := (4 - α) / (2 - α)
  let z : ℝ → ℝ := fun s ↦ y s ^ (-q)
  let z' : ℝ → ℝ := fun s ↦ -q * y s ^ (-q - 1) * y' s
  have hz_cont : ContinuousOn z (Icc 0 t) := fun s hs ↦
    ((hderiv s hs.1).continuousAt.rpow_const (Or.inl (hy_pos s hs).ne')).continuousWithinAt
  have hz_deriv : ∀ s ∈ interior (Icc 0 t), HasDerivWithinAt z (z' s) (interior (Icc 0 t)) s := by
    intro s hs
    have hsI : s ∈ Icc 0 t := interior_subset hs
    exact (((hderiv s hsI.1).rpow_const (p := -q)
      (Or.inl (hy_pos s hsI).ne')).congr_deriv (by ring)).hasDerivWithinAt
  have hqp : -q - 1 = -p := by
    dsimp only [q, p]; field_simp [h2a.ne']; ring
  have hzm_deriv : ∀ s ∈ interior (Icc 0 t), HasDerivWithinAt (fun r ↦ z r - C * q * r)
      (z' s - C * q) (interior (Icc 0 t)) s := by
    intro s hs
    have hlin : HasDerivAt (fun r : ℝ ↦ C * q * r) (C * q) s := by
      simpa using (hasDerivAt_id s).const_mul (C * q)
    exact (hz_deriv s hs).sub hlin.hasDerivWithinAt
  have hz_nonneg : ∀ s ∈ interior (Icc 0 t), 0 ≤ z' s - C * q := by
    intro s hs
    have hsI : s ∈ Icc 0 t := interior_subset hs
    have hys : 0 < y s := hy_pos s hsI
    have h1 : y' s ≤ -C * y s ^ p := hle s hsI.1
    have hneg_coef : -q * y s ^ (-q - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (Real.rpow_nonneg hys.le _)
    have hmul := mul_le_mul_of_nonpos_left h1 hneg_coef
    have hprod : -q * y s ^ (-q - 1) * (-C * y s ^ p) = C * q := by
      rw [hqp, show -q * y s ^ (-p) * (-C * y s ^ p) = C * q * (y s ^ (-p) * y s ^ p) by ring,
        ← Real.rpow_add hys, neg_add_cancel, Real.rpow_zero, mul_one]
    linarith [hmul, hprod]
  have hmono : MonotoneOn (fun r ↦ z r - C * q * r) (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) ?_ hzm_deriv hz_nonneg
    exact hz_cont.sub (continuousOn_const.mul continuousOn_id)
  have hinc : z 0 + C * q * t ≤ z t := by
    have hle_m := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp only at hle_m
    linarith
  have hz0 : z 0 = 1 / y 0 ^ q := by
    dsimp only [z]; rw [Real.rpow_neg hy0.le, one_div]
  rw [hz0] at hinc
  have hpow_neg : -(2 - α) / 2 ≤ 0 := by linarith
  have hrpow := Real.rpow_le_rpow_of_nonpos hbase_pos hinc hpow_neg
  have hyt_eq : z t ^ (-(2 - α) / 2) = y t := by
    dsimp only [z, q]
    rw [← Real.rpow_mul hyt_pos.le,
      show -(2 / (2 - α)) * (-(2 - α) / 2) = 1 by field_simp [h2a.ne'], Real.rpow_one]
  rwa [hyt_eq] at hrpow

/-- Explicit asymptotic decay rate `O(t^{-(2-α)/2})` when `C > 0` and `t > 0`. -/
theorem rpow_decay_rate_of_hasDerivAt_le {y y' : ℝ → ℝ} {α C : ℝ}
    (hα2 : α < 2) (hC : 0 < C)
    (hy_nn : ∀ t ≥ 0, 0 ≤ y t) (hy0 : 0 < y 0)
    (hderiv : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hle : ∀ t ≥ 0, y' t ≤ -C * y t ^ ((4 - α) / (2 - α)))
    {t : ℝ} (ht : 0 < t) :
    y t ≤ (C * (2 / (2 - α))) ^ (-(2 - α) / 2) * t ^ (-(2 - α) / 2) := by
  have h2a : 0 < 2 - α := by linarith
  have hdec := rpow_decay_of_hasDerivAt_le hα2 hC.le hy_nn hy0 hderiv hle ht.le
  have hsub : C * (2 / (2 - α)) * t ≤ 1 / y 0 ^ (2 / (2 - α)) + C * (2 / (2 - α)) * t :=
    le_add_of_nonneg_left (by positivity)
  have hmono := Real.rpow_le_rpow_of_nonpos (by positivity) hsub (by linarith : -(2 - α) / 2 ≤ 0)
  refine hdec.trans (hmono.trans_eq ?_)
  exact Real.mul_rpow (by positivity) ht.le

end ODEDecay

end Papers.arxiv_2510_09123
