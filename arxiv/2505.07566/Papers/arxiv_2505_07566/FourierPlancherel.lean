module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laure Giovangigli,
   Quentin Goepfert, Pierre Millien, "Probing the speckle to estimate the effective speed of
   sound, a first step towards quantitative ultrasound imaging", arXiv:2505.07566,
   https://arxiv.org/abs/2505.07566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Fourier.LpSpace

import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Angular-Frequency Bochner--Fourier Plancherel Helper

Defines the paper-scoped angular-frequency Bochner--Fourier integral `bochnerFourier` and proves
its $L^2$ Plancherel identity on `L¹(E; H) ∩ L²(E; H)` directly from
`TauCeti.Analysis.Fourier.LpSpace` and `TauCeti.MeasureTheory.Function.Lp.Dilation`.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_07566

open MeasureTheory Real
open scoped ENNReal FourierTransform InnerProductSpace

section
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unitary angular-frequency Bochner--Fourier integral
`(2π)^{-d/2} • ∫ x, exp (-i ⟪x, ξ⟫) • f x`. -/
@[expose]
def bochnerFourier (f : E → H) (ξ : E) : H :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
    ∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x

/-- Definitional unfolding of `bochnerFourier`. -/
theorem bochnerFourier_def (f : E → H) (ξ : E) :
    bochnerFourier f ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x :=
  rfl

/-- Pointwise evaluation formula for `bochnerFourier`. -/
@[simp, grind =]
theorem bochnerFourier_apply (f : E → H) (ξ : E) :
    bochnerFourier f ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x :=
  rfl

/-- Rescaling relation between `bochnerFourier` and Mathlib's Fourier integral `𝓕`. -/
theorem bochnerFourier_eq_smul_fourier (f : E → H) (ξ : E) :
    bochnerFourier f ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (𝓕 f ((2 * Real.pi)⁻¹ • ξ)) := by
  rw [bochnerFourier_def, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  have hinner : ⟪x, (2 * Real.pi)⁻¹ • ξ⟫_ℝ = (2 * Real.pi)⁻¹ * ⟪x, ξ⟫_ℝ :=
    real_inner_smul_right x ξ (2 * Real.pi)⁻¹
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [hinner]
  push_cast
  field_simp [show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi]

variable [CompleteSpace H]

/-- Plancherel $L^2$ norm preservation for `bochnerFourier` on `L¹ ∩ L²`. -/
theorem eLpNorm_bochnerFourier_two_eq {f : E → H} (hf : Integrable f) (hf₂ : MemLp f 2) :
    eLpNorm (bochnerFourier f) 2 volume = eLpNorm f 2 volume := by
  have heq : bochnerFourier f =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        fun ξ : E ↦ 𝓕 f ((2 * Real.pi)⁻¹ • ξ) :=
    funext (bochnerFourier_eq_smul_fourier f)
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  rw [heq, eLpNorm_const_smul, Measure.eLpNorm_comp_inv_smul volume (𝓕 f) hpi_ne 2,
    hf.eLpNorm_fourier_two_eq hf₂, ← mul_assoc]
  have hen : ‖((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ)‖ₑ =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) :=
    Real.eNorm_eq_ofReal (Real.rpow_nonneg hpi_pos.le _)
  rw [hen, abs_of_pos hpi_pos, ENNReal.toReal_ofNat,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hpi_pos.le _),
    ← Real.rpow_add hpi_pos]
  have hzero : -(Module.finrank ℝ E : ℝ) / 2 + (Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
  rw [hzero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- The angular-frequency Bochner--Fourier transform of an `L¹ ∩ L²` function lies in `L²`. -/
theorem memLp_bochnerFourier_two {f : E → H} (hf : Integrable f) (hf₂ : MemLp f 2) :
    MemLp (bochnerFourier f) 2 volume := by
  rw [memLp_iff, eLpNorm_bochnerFourier_two_eq hf hf₂]
  exact hf₂.eLpNorm_lt_top

/-- **Plancherel Integral Identity** on `L¹(E; H) ∩ L²(E; H)`:
`∫ ξ, ‖bochnerFourier f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2`. -/
theorem integral_norm_sq_bochnerFourier_eq {f : E → H} (hf : Integrable f) (hf₂ : MemLp f 2) :
    ∫ ξ : E, ‖bochnerFourier f ξ‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
  have h1 : MemLp (bochnerFourier f) 2 volume := memLp_bochnerFourier_two hf hf₂
  have hnorm_sq_eq : ∀ g : Lp (α := E) H 2 volume, ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
    intro g
    have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (g x)
  have hnorm_eq : ‖h1.toLp (bochnerFourier f)‖ = ‖hf₂.toLp f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae h1.coeFn_toLp,
      eLpNorm_congr_ae hf₂.coeFn_toLp, eLpNorm_bochnerFourier_two_eq hf hf₂]
  have h1_eq : ‖h1.toLp (bochnerFourier f)‖ ^ 2 = ∫ ξ : E, ‖bochnerFourier f ξ‖ ^ 2 := by
    rw [hnorm_sq_eq]
    exact integral_congr_ae (h1.coeFn_toLp.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have h2_eq : ‖hf₂.toLp f‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
    rw [hnorm_sq_eq]
    exact integral_congr_ae (hf₂.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [← h1_eq, ← h2_eq, hnorm_eq]

end

end Papers.arxiv_2505_07566

end
