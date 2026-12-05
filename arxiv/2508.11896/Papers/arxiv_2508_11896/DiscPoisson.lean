module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arina Oberoi, "Solving the Laplace Equation
   and Applications in Imaging", arXiv:2508.11896, https://arxiv.org/abs/2508.11896. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_11896/README.md.
-/

public import Papers.arxiv_2508_11896.DiscSeparation
public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.Complex.Poisson.Series
public import TauCeti.Analysis.PDE.GreenFunction.Poisson

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# Poisson Integral, Green Representation, and Disc Dirichlet Solutions

Formalizes the Fourier-series and Poisson-integral theory on a planar disc of radius `R > 0`
under standard Lean axioms, building on `Papers/arxiv_2508_11896/DiscSeparation.lean`: Fourier
coefficients, separation-of-variables series, polar Poisson kernel and integral, kernel Fourier
expansion, equivalence of the Poisson integral and separation-of-variables series for
interval-integrable boundary data, `C^2` quadratic Fourier decay and uniform boundary recovery,
outward-normal-derivative Green representation, and the worked example `u(R, θ) = sin(2θ)`.

## Main declarations

- `Papers.arxiv_2508_11896.fourierConst`, `Papers.arxiv_2508_11896.fourierCosCoeff`,
  `Papers.arxiv_2508_11896.fourierSinCoeff`, `Papers.arxiv_2508_11896.discSeparationPolar`,
  `Papers.arxiv_2508_11896.polarPoissonKernel`, `Papers.arxiv_2508_11896.discPoissonPolar`,
  `Papers.arxiv_2508_11896.hasSum_polarPoissonKernel`,
  `Papers.arxiv_2508_11896.discPoissonPolar_eq_discSeparationPolar`:
  Fourier coefficients, separation series, polar Poisson kernel and integral, kernel Fourier
  expansion, and equivalence of the Poisson integral and separation-of-variables series on the open
  disc for interval-integrable boundary data.
- `Papers.arxiv_2508_11896.discSeparationCartesian`,
  `Papers.arxiv_2508_11896.harmonicOnNhd_discSeparationCartesian`,
  `Papers.arxiv_2508_11896.tendsto_discSeparationCartesian_boundary`:
  Cartesian separation-of-variables solution, harmonicity on `B(0, R)`, and interior-to-boundary
  continuity for continuous `2π`-periodic boundary data.
- `Papers.arxiv_2508_11896.abs_fourierCosCoeff_le_of_contDiff`,
  `Papers.arxiv_2508_11896.abs_fourierSinCoeff_le_of_contDiff`,
  `Papers.arxiv_2508_11896.discSeparationPolar_self_eq`,
  `Papers.arxiv_2508_11896.fourier_coeff_matching`:
  quadratic Fourier decay for `C^2` periodic data, uniform boundary recovery at `r = R`, and
  uniqueness of matched radial-trigonometric series coefficients.
- `Papers.arxiv_2508_11896.paperRawGreenFormula`,
  `Papers.arxiv_2508_11896.green_normal_deriv_representation`,
  `Papers.arxiv_2508_11896.sinTwoThetaSol`,
  `Papers.arxiv_2508_11896.sinTwoThetaSol_dirichlet_unique`:
  source-errata witnesses, sharp outward-normal-derivative Green representation on `B(0, R)`,
  and the unique closed-form harmonic solution for `u(R, θ) = sin(2θ)`.

## Source correspondence

- `main.tex`, Section 1.1 (lines 191–213): Combining solutions,
  boundedness near `r = 0`, and Fourier coefficient matching (`C^2` boundary regularity).
- `main.tex`, Section 1.3 (lines 316–363): Poisson integral
  formula, Dirichlet Green's function on a disc, and equivalence between the Poisson integral and
  separation of variables.
- `main.tex`, Section 1.4 (lines 365–388): Worked Dirichlet
  problem with boundary data `u(R, θ) = sin(2θ)`.

## Formalization Notes

1. **Green's function scaling and boundary integral in `main.tex` lines 324 & 328**
   (`arXiv:2508.11896v1`): line 324 omits the `R` scaling in `1 - 2 r r' cos(θ - φ) + r² r'²`,
   failing to vanish at `r = R ≠ 1` (`paperRawGreenFormula_ne_zero_at_radius_two`), and line 328
   integrates `G` itself on `r' = R` (where `G = 0`, giving `0 ≠ 1` on `u ≡ 1` in
   `integral_planarGreenKernelDisk_boundary_eq_zero`) instead of the inward normal derivative
   `-∂G/∂n` (`green_normal_deriv_representation`).
2. **Denominator vs Poisson-kernel series in `main.tex` line 342** (`arXiv:2508.11896v1`):
   `(R² - 2 r R cos(θ - φ) + r²)⁻¹` does not equal `∑_{n=0}^∞ (r/R)^n cos(n(θ - φ))`
   (`denominator_series_slip_witness`); the valid identity (`hasSum_polarPoissonKernel`) expands
   the full normalized Poisson kernel `(R² - r²) / (R² - 2 r R cos(θ - φ) + r²)` as in line 348.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_11896

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Real RealInnerProductSpace Interval

/-! ### 4. Fourier Coefficients, Separation Series, and Poisson Integral Equivalence -/

/-- Constant Fourier coefficient `a_0 / 2 = (2π)⁻¹ ∫_0^{2π} f(φ) dφ`. -/
def fourierConst (f : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ

theorem fourierConst_def (f : ℝ → ℝ) :
    fourierConst f = (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ := by
  rfl

/-- Cosine Fourier coefficient `a_n = π⁻¹ ∫_0^{2π} f(φ) cos(n φ) dφ`. -/
def fourierCosCoeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  Real.pi⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ * Real.cos ((n : ℝ) * φ)

theorem fourierCosCoeff_def (f : ℝ → ℝ) (n : ℕ) :
    fourierCosCoeff f n =
      Real.pi⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ * Real.cos ((n : ℝ) * φ) := by
  rfl

/-- Sine Fourier coefficient `b_n = π⁻¹ ∫_0^{2π} f(φ) sin(n φ) dφ`. -/
def fourierSinCoeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  Real.pi⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ * Real.sin ((n : ℝ) * φ)

theorem fourierSinCoeff_def (f : ℝ → ℝ) (n : ℕ) :
    fourierSinCoeff f n =
      Real.pi⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ * Real.sin ((n : ℝ) * φ) := by
  rfl

@[simp]
theorem fourierCosCoeff_zero_eq_two_mul_fourierConst (f : ℝ → ℝ) :
    fourierCosCoeff f 0 = 2 * fourierConst f := by
  rw [fourierCosCoeff_def, fourierConst_def]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
  ring

@[simp]
theorem fourierSinCoeff_zero (f : ℝ → ℝ) : fourierSinCoeff f 0 = 0 := by
  simp [fourierSinCoeff_def]

/-- Separation-of-variables Fourier series in polar coordinates `(r, θ)` on the disc of radius
`R`: `a_0 / 2 + ∑_{n=1}^∞ (r / R)^n (a_n cos(n θ) + b_n sin(n θ))`. -/
def discSeparationPolar (R : ℝ) (f : ℝ → ℝ) (r θ : ℝ) : ℝ :=
  fourierConst f + ∑' k : ℕ, (r / R) ^ (k + 1) *
    (fourierCosCoeff f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
      fourierSinCoeff f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ))

theorem discSeparationPolar_def (R : ℝ) (f : ℝ → ℝ) (r θ : ℝ) :
    discSeparationPolar R f r θ =
      fourierConst f + ∑' k : ℕ, (r / R) ^ (k + 1) *
        (fourierCosCoeff f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
          fourierSinCoeff f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)) := by
  rfl

@[simp]
theorem discSeparationPolar_zero_radius (R : ℝ) (f : ℝ → ℝ) (θ : ℝ) :
    discSeparationPolar R f 0 θ = fourierConst f := by
  simp [discSeparationPolar_def]

/-- Polar Poisson kernel `(R² - r²) / (R² - 2 r R cos(θ - φ) + r²)`. -/
def polarPoissonKernel (R r ψ : ℝ) : ℝ :=
  (R ^ 2 - r ^ 2) / (R ^ 2 - 2 * r * R * Real.cos ψ + r ^ 2)

theorem polarPoissonKernel_def (R r ψ : ℝ) :
    polarPoissonKernel R r ψ = (R ^ 2 - r ^ 2) / (R ^ 2 - 2 * r * R * Real.cos ψ + r ^ 2) := by
  rfl

/-- Polar Poisson integral `(2π)⁻¹ ∫_0^{2π} P_R(r, θ - φ) f(φ) dφ`. -/
def discPoissonPolar (R : ℝ) (f : ℝ → ℝ) (r θ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), polarPoissonKernel R r (θ - φ) * f φ

theorem discPoissonPolar_def (R : ℝ) (f : ℝ → ℝ) (r θ : ℝ) :
    discPoissonPolar R f r θ =
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), polarPoissonKernel R r (θ - φ) * f φ := by
  rfl

theorem polarPoissonKernel_denom_pos {R r : ℝ} (hr : |r| < R) (ψ : ℝ) :
    0 < R ^ 2 - 2 * r * R * Real.cos ψ + r ^ 2 := by
  have hdiff : 0 < (R - |r|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr)
  have hcos : r * Real.cos ψ ≤ |r| := by
    calc
      r * Real.cos ψ ≤ |r * Real.cos ψ| := le_abs_self _
      _ = |r| * |Real.cos ψ| := abs_mul r (Real.cos ψ)
      _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ψ) (abs_nonneg r)
      _ = |r| := mul_one _
  have hR_pos : 0 < R := (abs_nonneg r).trans_lt hr
  have hrR : 2 * r * R * Real.cos ψ ≤ 2 * |r| * R := by
    have := mul_le_mul_of_nonneg_right hcos (mul_nonneg zero_le_two hR_pos.le)
    linarith
  have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
  nlinarith

theorem polarPoissonKernel_pos {R r : ℝ} (hr : |r| < R) (ψ : ℝ) :
    0 < polarPoissonKernel R r ψ := by
  rw [polarPoissonKernel_def]
  refine div_pos ?_ (polarPoissonKernel_denom_pos hr ψ)
  have hR_pos : 0 < R := (abs_nonneg r).trans_lt hr
  have hsq : r ^ 2 < R ^ 2 := by
    rw [← sq_abs r]
    exact sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos hR_pos]; exact hr)
  linarith

@[simp]
theorem polarPoissonKernel_zero_radius {R : ℝ} (hR : R ≠ 0) (ψ : ℝ) :
    polarPoissonKernel R 0 ψ = 1 := by
  rw [polarPoissonKernel_def]
  field_simp [hR]
  ring

/-- Identification of `polarPoissonKernel R r (θ - φ)` with Mathlib's `poissonKernel 0` on
`polarComplex r θ` and `polarComplex R φ`. -/
theorem polarPoissonKernel_eq_poissonKernel (r θ φ : ℝ) {R : ℝ} :
    polarPoissonKernel R r (θ - φ) =
      poissonKernel 0 (polarComplex r θ) (polarComplex R φ) := by
  rw [polarPoissonKernel_def, poissonKernel_def]
  simp only [sub_zero, norm_polarComplex, sq_abs]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, polarComplex_def, polarComplex_def, Complex.normSq_sub]
  simp only [Complex.normSq_mul, Complex.normSq_ofReal]
  have hnorm1 : ∀ α : ℝ, Complex.normSq (Complex.exp ((α : ℂ) * Complex.I)) = 1 := by
    intro α
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [hnorm1 θ, hnorm1 φ, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [mul_one, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_neg]
  rw [Real.cos_sub]
  ring

/-- Bridge between the polar Poisson integral of `2π`-periodic data and
`TauCeti.planarPoissonIntegral` on the complex disc. -/
theorem discPoissonPolar_eq_planarPoissonIntegral {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (r θ : ℝ) :
    discPoissonPolar R f r θ =
      TauCeti.planarPoissonIntegral
        (fun z ↦ discBoundaryLift f (euclidFin2ToComplex.symm z)) 0 R (polarComplex r θ) := by
  rw [discPoissonPolar_def, TauCeti.planarPoissonIntegral_def, Real.circleAverage_def]
  simp only [smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [polarPoissonKernel_eq_poissonKernel, ← polarComplex_eq_circleMap]
  congr 1
  dsimp only
  rw [← euclidFin2ToComplex_polarPoint, LinearIsometryEquiv.symm_apply_apply,
    discBoundaryLift_polarPoint hf_per hR]

/-- Shifted-index (`k + 1`) form of the polar Poisson kernel Fourier expansion for `0 ≤ r < R`. -/
theorem hasSum_polarPoissonKernel_succ {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (ψ : ℝ) :
    HasSum (fun k : ℕ ↦ 2 * (r / R) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * ψ))
      (polarPoissonKernel R r ψ - 1) := by
  have hR_pos : 0 < R := hr0.trans_lt hrR
  have hlt : ‖polarComplex r ψ - 0‖ < ‖polarComplex R 0 - 0‖ := by
    rw [sub_zero, sub_zero, norm_polarComplex, norm_polarComplex, abs_of_nonneg hr0,
      abs_of_pos hR_pos]
    exact hrR
  have htau := TauCeti.hasSum_poissonKernel hlt
  rw [← sub_zero ψ, polarPoissonKernel_eq_poissonKernel, sub_zero]
  refine htau.congr_fun fun k ↦ ?_
  simp only [sub_zero, polarComplex_def, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  have hdiv : ((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) / (R : ℂ) =
      ((r / R : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hdiv, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
  have harg : ((k + 1 : ℕ) : ℂ) * ((ψ : ℂ) * Complex.I) =
      ((((k + 1 : ℕ) : ℝ) * ψ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, Complex.add_im,
    Complex.mul_im]
  push_cast
  ring

/-- Fourier series expansion of the polar Poisson kernel for `0 ≤ r < R`:
`1 + ∑_{k=0}^∞ 2 (r / R)^{k+1} cos((k+1) ψ) = polarPoissonKernel R r ψ`. -/
theorem hasSum_polarPoissonKernel {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℝ)
      else 2 * (r / R) ^ n * Real.cos ((n : ℝ) * ψ)) (polarPoissonKernel R r ψ) := by
  have hsucc := hasSum_polarPoissonKernel_succ hr0 hrR ψ
  rw [← hasSum_nat_add_iff' 1]
  simpa [Finset.sum_range_one] using hsucc

/-- Witness for the unnormalized-denominator series discrepancy: at
`R = 2`, `r = 1`, `θ = φ = 0`, `(R² - 2 r R cos 0 + r²)⁻¹ = 1`, whereas
`∑_{n=0}^∞ (r / R)^n cos 0 = 2 ≠ 1`. -/
theorem denominator_series_slip_witness :
    let R : ℝ := 2
    let r : ℝ := 1
    (R ^ 2 - 2 * r * R * Real.cos 0 + r ^ 2)⁻¹ = 1 ∧
      HasSum (fun n : ℕ ↦ (r / R) ^ n * Real.cos ((n : ℝ) * 0)) 2 ∧
      (R ^ 2 - 2 * r * R * Real.cos 0 + r ^ 2)⁻¹ ≠
        ∑' n : ℕ, (r / R) ^ n * Real.cos ((n : ℝ) * 0) := by
  have hgeom : HasSum (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n) (1 - (1 : ℝ) / 2)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : HasSum (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n * Real.cos ((n : ℝ) * 0)) 2 := by
    have h2 : (1 - (1 : ℝ) / 2)⁻¹ = 2 := by norm_num
    rw [h2] at hgeom
    simpa [mul_zero, Real.cos_zero, mul_one] using hgeom
  refine ⟨by norm_num, hsum, ?_⟩
  rw [hsum.tsum_eq]
  norm_num

/-- Summability of the separation-of-variables Fourier series inside the open disc `|r| < R` for
any interval-integrable boundary function `f` on `[0, 2π]`. -/
theorem summable_discSeparationPolar {R r : ℝ} (hr : |r| < R) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) (θ : ℝ) :
    Summable (fun k : ℕ ↦ (r / R) ^ (k + 1) *
      (fourierCosCoeff f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
        fourierSinCoeff f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ))) := by
  have hR_pos : 0 < R := (abs_nonneg r).trans_lt hr
  set M : ℝ := Real.pi⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), |f φ|
  have hM_nonneg : 0 ≤ M := mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun φ _ ↦ abs_nonneg _)
  have hcos_le : ∀ n : ℕ, |fourierCosCoeff f n| ≤ M := by
    intro n
    rw [fourierCosCoeff_def, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
    refine (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans ?_
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hf.mul_continuousOn (by fun_prop)).abs hf.abs fun φ _ ↦ ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsin_le : ∀ n : ℕ, |fourierSinCoeff f n| ≤ M := by
    intro n
    rw [fourierSinCoeff_def, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
    refine (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans ?_
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hf.mul_continuousOn (by fun_prop)).abs hf.abs fun φ _ ↦ ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hq_lt : |r / R| < 1 := by
    rw [abs_div, abs_of_pos hR_pos, div_lt_one hR_pos]
    exact hr
  have hgeom : Summable (fun k : ℕ ↦ (2 * M) * |r / R| ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (abs_nonneg _) hq_lt).comp_injective
      (add_left_injective 1)).mul_left (2 * M)
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have htrig : |fourierCosCoeff f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
      fourierSinCoeff f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)| ≤ 2 * M := by
    calc
      |fourierCosCoeff f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
          fourierSinCoeff f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)| ≤
        |fourierCosCoeff f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)| +
          |fourierSinCoeff f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)| := abs_add_le _ _
      _ = |fourierCosCoeff f (k + 1)| * |Real.cos (((k + 1 : ℕ) : ℝ) * θ)| +
          |fourierSinCoeff f (k + 1)| * |Real.sin (((k + 1 : ℕ) : ℝ) * θ)| := by
        rw [abs_mul, abs_mul]
      _ ≤ M * 1 + M * 1 := add_le_add
        (mul_le_mul (hcos_le _) (Real.abs_cos_le_one _) (abs_nonneg _) hM_nonneg)
        (mul_le_mul (hsin_le _) (Real.abs_sin_le_one _) (abs_nonneg _) hM_nonneg)
      _ = 2 * M := by ring
  calc
    |r / R| ^ (k + 1) * |fourierCosCoeff f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
        fourierSinCoeff f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)| ≤
      |r / R| ^ (k + 1) * (2 * M) :=
      mul_le_mul_of_nonneg_left htrig (pow_nonneg (abs_nonneg _) _)
    _ = 2 * M * |r / R| ^ (k + 1) := mul_comm _ _

/-- Equivalence of the polar Poisson integral and the separation-of-variables Fourier series on
`0 ≤ r < R` for any interval-integrable boundary function `f` on `[0, 2π]` (no continuity or `C^2`
assumption needed in the interior). -/
theorem discPoissonPolar_eq_discSeparationPolar {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) (θ : ℝ) :
    discPoissonPolar R f r θ = discSeparationPolar R f r θ := by
  have hR_pos : 0 < R := hr0.trans_lt hrR
  have hq0 : 0 ≤ r / R := div_nonneg hr0 hR_pos.le
  have hq1 : r / R < 1 := (div_lt_one hR_pos).mpr hrR
  let F : ℕ → ℝ → ℝ := fun n φ ↦
    if n = 0 then f φ else 2 * (r / R) ^ n * Real.cos ((n : ℝ) * (θ - φ)) * f φ
  let bnd : ℕ → ℝ → ℝ := fun n φ ↦ 2 * (r / R) ^ n * |f φ|
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ι 0 (2 * Real.pi))) :=
    (intervalIntegrable_iff.mp hf).aestronglyMeasurable
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ι 0 (2 * Real.pi))) := by
    intro n
    by_cases hn : n = 0
    · simpa [F, hn] using hf_meas
    · have hcont : Continuous (fun φ : ℝ ↦ 2 * (r / R) ^ n * Real.cos ((n : ℝ) * (θ - φ))) := by
        fun_prop
      have hmul := hcont.aestronglyMeasurable.mul hf_meas
      exact hmul.congr (Eventually.of_forall fun φ ↦ by simp [F, hn])
  have h_bound : ∀ n, ∀ᵐ φ ∂volume, φ ∈ Ι 0 (2 * Real.pi) → ‖F n φ‖ ≤ bnd n φ := by
    intro n
    refine Eventually.of_forall fun φ _ ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hn : n = 0
    · simp only [F, bnd, hn, ↓reduceIte, pow_zero, mul_one]
      linarith [abs_nonneg (f φ)]
    · simp only [F, bnd, hn, ↓reduceIte, abs_mul]
      rw [abs_of_pos zero_lt_two, abs_of_nonneg (pow_nonneg hq0 n)]
      have hc : |Real.cos ((n : ℝ) * (θ - φ))| * |f φ| ≤ 1 * |f φ| :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * (r / R) ^ n)]
  have hgeom : HasSum (fun n : ℕ ↦ (r / R) ^ n) (1 - r / R)⁻¹ :=
    hasSum_geometric_of_lt_one hq0 hq1
  have hbnd_hasSum : ∀ φ, HasSum (fun n : ℕ ↦ bnd n φ) (2 * (1 - r / R)⁻¹ * |f φ|) := by
    intro φ
    simpa [bnd, mul_assoc, mul_comm, mul_left_comm] using
      (hgeom.mul_left 2).mul_right |f φ|
  have hbnd_sum : ∀ᵐ φ ∂volume, φ ∈ Ι 0 (2 * Real.pi) → Summable (fun n ↦ bnd n φ) :=
    Eventually.of_forall fun φ _ ↦ (hbnd_hasSum φ).summable
  have hbnd_int : IntervalIntegrable (fun φ ↦ ∑' n, bnd n φ) volume 0 (2 * Real.pi) := by
    have heq : (fun φ ↦ ∑' n, bnd n φ) = fun φ ↦ (2 * (1 - r / R)⁻¹) * |f φ| :=
      funext fun φ ↦ (hbnd_hasSum φ).tsum_eq
    rw [heq]
    exact hf.abs.const_mul _
  have hF_lim : ∀ᵐ φ ∂volume, φ ∈ Ι 0 (2 * Real.pi) →
      HasSum (fun n ↦ F n φ) (polarPoissonKernel R r (θ - φ) * f φ) := by
    refine Eventually.of_forall fun φ _ ↦ ?_
    refine ((hasSum_polarPoissonKernel hr0 hrR (θ - φ)).mul_right (f φ)).congr_fun fun n ↦ ?_
    by_cases hn : n = 0 <;> simp [F, hn]
  have hterm : HasSum (fun n ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), F n φ)
      (∫ φ in (0 : ℝ)..(2 * Real.pi), polarPoissonKernel R r (θ - φ) * f φ) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence bnd hF_meas h_bound hbnd_sum
      hbnd_int hF_lim
  have hterm_scaled := hterm.mul_left (2 * Real.pi)⁻¹
  rw [← discPoissonPolar_def] at hterm_scaled
  have hshift := (hasSum_nat_add_iff' 1).mpr hterm_scaled
  simp only [Finset.sum_range_one] at hshift
  have h0_eq : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), F 0 φ = fourierConst f := by
    simp [F, fourierConst_def]
  have hsucc_eq : ∀ k : ℕ,
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), F (k + 1) φ =
        (r / R) ^ (k + 1) *
          (fourierCosCoeff f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
            fourierSinCoeff f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)) := by
    intro k
    set m : ℕ := k + 1
    have hF_succ : ∀ φ, F m φ = (2 * (r / R) ^ m) *
        (Real.cos ((m : ℝ) * θ) * (f φ * Real.cos ((m : ℝ) * φ)) +
          Real.sin ((m : ℝ) * θ) * (f φ * Real.sin ((m : ℝ) * φ))) := by
      intro φ
      have hm_ne : m ≠ 0 := Nat.succ_ne_zero k
      simp only [F, hm_ne, ↓reduceIte]
      have harg : (m : ℝ) * (θ - φ) = (m : ℝ) * θ - (m : ℝ) * φ := by ring
      rw [harg, Real.cos_sub]
      ring
    have hint_c : IntervalIntegrable (fun φ ↦ f φ * Real.cos ((m : ℝ) * φ))
        volume 0 (2 * Real.pi) := hf.mul_continuousOn (by fun_prop)
    have hint_s : IntervalIntegrable (fun φ ↦ f φ * Real.sin ((m : ℝ) * φ))
        volume 0 (2 * Real.pi) := hf.mul_continuousOn (by fun_prop)
    have hint_eq : ∫ φ in (0 : ℝ)..(2 * Real.pi), F m φ =
        (2 * (r / R) ^ m) *
          (Real.cos ((m : ℝ) * θ) *
              (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ * Real.cos ((m : ℝ) * φ)) +
            Real.sin ((m : ℝ) * θ) *
              (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ * Real.sin ((m : ℝ) * φ))) := by
      simp_rw [hF_succ]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hint_c.const_mul _) (hint_s.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hint_eq, fourierCosCoeff_def, fourierSinCoeff_def]
    field_simp [Real.pi_pos.ne']
  have hshift' : HasSum
      (fun k : ℕ ↦ (r / R) ^ (k + 1) *
        (fourierCosCoeff f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
          fourierSinCoeff f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)))
      (discPoissonPolar R f r θ - fourierConst f) := by
    rw [← h0_eq]
    exact hshift.congr_fun fun k ↦ (hsucc_eq k).symm
  rw [discSeparationPolar_def, hshift'.tsum_eq]
  ring

/-- Cartesian separation-of-variables solution on `EuclideanSpace ℝ (Fin 2)`. -/
def discSeparationCartesian (R : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  discSeparationPolar R f ‖x‖ (Complex.arg (euclidFin2ToComplex x))

theorem discSeparationCartesian_def (R : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    discSeparationCartesian R f x =
      discSeparationPolar R f ‖x‖ (Complex.arg (euclidFin2ToComplex x)) := by
  rfl

theorem discSeparationPolar_periodic (R : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    Function.Periodic (discSeparationPolar R f r) (2 * Real.pi) := by
  intro θ
  rw [discSeparationPolar_def, discSeparationPolar_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have harg : ((k + 1 : ℕ) : ℝ) * (θ + 2 * Real.pi) =
      ((k + 1 : ℕ) : ℝ) * θ + ((k + 1 : ℕ) : ℤ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem discSeparationCartesian_polarPoint {R : ℝ} (f : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    discSeparationCartesian R f (polarPoint r θ) = discSeparationPolar R f r θ := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [discSeparationCartesian_def]
  · rw [discSeparationCartesian_def, norm_polarPoint, abs_of_pos hr_pos,
      ← discBoundaryLift_def (discSeparationPolar R f r),
      discBoundaryLift_polarPoint (discSeparationPolar_periodic R f r) hr_pos]

private lemma euclidFin2_polar_decomp (x : EuclideanSpace ℝ (Fin 2)) :
    polarComplex ‖x‖ (Complex.arg (euclidFin2ToComplex x)) = euclidFin2ToComplex x := by
  rw [polarComplex_def, ← LinearIsometryEquiv.norm_map euclidFin2ToComplex x]
  exact Complex.norm_mul_exp_arg_mul_I (euclidFin2ToComplex x)

/-- Harmonicity of the separation-of-variables solution on the open Euclidean disc `B(0, R)` for
any `2π`-periodic interval-integrable boundary function `f`. -/
theorem harmonicOnNhd_discSeparationCartesian {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_int : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    HarmonicOnNhd (discSeparationCartesian R f) (Metric.ball 0 R) := by
  let g : ℂ → ℝ := fun z ↦ discBoundaryLift f (euclidFin2ToComplex.symm z)
  have hg_ci : CircleIntegrable g 0 R := by
    rw [CircleIntegrable]
    have heq : (fun θ ↦ g (circleMap 0 R θ)) = f := by
      funext θ
      dsimp [g]
      rw [← polarComplex_eq_circleMap, ← euclidFin2ToComplex_polarPoint,
        LinearIsometryEquiv.symm_apply_apply, discBoundaryLift_polarPoint hf_per hR]
    rwa [heq]
  have hharm_complex : HarmonicOnNhd (TauCeti.planarPoissonIntegral g 0 R) (Metric.ball 0 R) :=
    (TauCeti.harmonicOnNhd_planarPoissonIntegral hg_ci).mono fun z hz ↦ by
      rw [abs_of_pos hR]
      exact Set.disjoint_right.mp Metric.sphere_disjoint_ball hz
  have hharm_euclid : HarmonicOnNhd (TauCeti.planarPoissonIntegral g 0 R ∘ euclidFin2ToComplex)
      (Metric.ball 0 R) := by
    have hpre : euclidFin2ToComplex ⁻¹' Metric.ball (0 : ℂ) R = Metric.ball 0 R := by
      ext y
      rw [mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    rw [← hpre]
    exact (TauCeti.harmonicOnNhd_comp_affineIsometryEquiv_right_iff
      euclidFin2ToComplex.toAffineIsometryEquiv).mpr hharm_complex
  intro x hx
  have hev : discSeparationCartesian R f =ᶠ[𝓝 x]
      (TauCeti.planarPoissonIntegral g 0 R ∘ euclidFin2ToComplex) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hy_norm : ‖y‖ < R := mem_ball_zero_iff.mp hy
    rw [discSeparationCartesian_def, ← discPoissonPolar_eq_discSeparationPolar (norm_nonneg y)
      hy_norm hf_int, discPoissonPolar_eq_planarPoissonIntegral hR hf_per, Function.comp_apply,
      euclidFin2_polar_decomp]
  exact (harmonicAt_congr_nhds hev).mpr (hharm_euclid x hx)

/-- Interior-to-boundary continuity (and closed-disc extension) of the separation-of-variables
solution for continuous `2π`-periodic boundary data. -/
theorem tendsto_discSeparationCartesian_boundary {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ Metric.sphere 0 R) :
    Tendsto (discSeparationCartesian R f) (𝓝[Metric.ball 0 R] x₀) (𝓝 (discBoundaryLift f x₀)) := by
  let g : ℂ → ℝ := fun z ↦ discBoundaryLift f (euclidFin2ToComplex.symm z)
  have hg_cont : ContinuousOn g (Metric.sphere 0 |R|) := by
    rw [abs_of_pos hR]
    refine (continuousOn_discBoundaryLift_sphere hf_cont hf_per hR).comp
      euclidFin2ToComplex.symm.continuous.continuousOn fun z hz ↦ ?_
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp hz
  have hz₀ : euclidFin2ToComplex x₀ ∈ Metric.sphere 0 |R| := by
    rw [abs_of_pos hR, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp hx₀
  have htend_c := TauCeti.tendsto_planarPoissonIntegral hg_cont hz₀
  have hmap : Tendsto euclidFin2ToComplex (𝓝[Metric.ball 0 R] x₀)
      (𝓝[Metric.ball 0 |R|] (euclidFin2ToComplex x₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (euclidFin2ToComplex.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [abs_of_pos hR, mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_ball_zero_iff.mp hy
  have htend_comp := htend_c.comp hmap
  have hgx₀ : g (euclidFin2ToComplex x₀) = discBoundaryLift f x₀ := by
    dsimp [g]
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [hgx₀] at htend_comp
  refine htend_comp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy_norm : ‖y‖ < R := mem_ball_zero_iff.mp hy
  rw [Function.comp_apply, discSeparationCartesian_def,
    ← discPoissonPolar_eq_discSeparationPolar (norm_nonneg y) hy_norm
      (hf_cont.intervalIntegrable _ _),
    discPoissonPolar_eq_planarPoissonIntegral hR hf_per, euclidFin2_polar_decomp]

/-! ### 4b. `C^2` Boundary Regularity: Quadratic Fourier Decay and Coefficient Matching -/

private lemma sin_nat_mul_two_pi (n : ℕ) : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
  have h := Real.sin_add_int_mul_two_pi 0 n
  simpa only [zero_add, Int.cast_natCast, Real.sin_zero] using h

private lemma cos_nat_mul_two_pi (n : ℕ) : Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 := by
  have h := Real.cos_add_int_mul_two_pi 0 n
  simpa only [zero_add, Int.cast_natCast, Real.cos_zero] using h

private lemma periodic_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := by
  intro φ
  have hd := (hf.differentiable (by norm_num) (φ + 2 * Real.pi)).hasDerivAt.comp φ
    ((hasDerivAt_id φ).add_const (2 * Real.pi))
  rw [mul_one] at hd
  have heq : f ∘ (fun x ↦ id x + 2 * Real.pi) = f := funext fun x ↦ hper x
  rw [heq] at hd
  exact hd.deriv.symm

private lemma fourierCosCoeff_ibp_twice {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) {n : ℕ} (hn : 1 ≤ n) :
    fourierCosCoeff f n =
      -(Real.pi * (n : ℝ) ^ 2)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), deriv (deriv f) φ * Real.cos ((n : ℝ) * φ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hf2 : Continuous (deriv (deriv f)) := hf1.continuous_deriv le_rfl
  have hper' := periodic_deriv_of_contDiff hf hper
  have hu1 : ∀ x ∈ [[(0 : ℝ), 2 * Real.pi]], HasDerivAt f (deriv f x) x :=
    fun x _ ↦ (hf.differentiable (by norm_num) x).hasDerivAt
  have hv1 : ∀ x ∈ [[(0 : ℝ), 2 * Real.pi]],
      HasDerivAt (fun φ ↦ (n : ℝ)⁻¹ * Real.sin ((n : ℝ) * φ)) (Real.cos ((n : ℝ) * x)) x := by
    intro x _
    have hs := ((Real.hasDerivAt_sin ((n : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (n : ℝ))).const_mul (n : ℝ)⁻¹
    exact hs.congr_deriv (by field_simp [hn0])
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu1 hv1
    (hf1.continuous.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have hbd1 : f (2 * Real.pi) * ((n : ℝ)⁻¹ * Real.sin ((n : ℝ) * (2 * Real.pi))) -
      f 0 * ((n : ℝ)⁻¹ * Real.sin ((n : ℝ) * 0)) = 0 := by
    simp [sin_nat_mul_two_pi n]
  rw [hbd1, zero_sub] at hibp1
  have hu2 : ∀ x ∈ [[(0 : ℝ), 2 * Real.pi]], HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    fun x _ ↦ (hf1.differentiable one_ne_zero x).hasDerivAt
  have hv2 : ∀ x ∈ [[(0 : ℝ), 2 * Real.pi]],
      HasDerivAt (fun φ ↦ -((n : ℝ) ^ 2)⁻¹ * Real.cos ((n : ℝ) * φ))
        ((n : ℝ)⁻¹ * Real.sin ((n : ℝ) * x)) x := by
    intro x _
    have hc := ((Real.hasDerivAt_cos ((n : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (n : ℝ))).const_mul (-((n : ℝ) ^ 2)⁻¹)
    exact hc.congr_deriv (by field_simp [hn0])
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu2 hv2
    (hf2.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have hbd2 : deriv f (2 * Real.pi) * (-((n : ℝ) ^ 2)⁻¹ * Real.cos ((n : ℝ) * (2 * Real.pi))) -
      deriv f 0 * (-((n : ℝ) ^ 2)⁻¹ * Real.cos ((n : ℝ) * 0)) = 0 := by
    have hp0 : deriv f (2 * Real.pi) = deriv f 0 := by simpa using hper' 0
    rw [cos_nat_mul_two_pi n, hp0, mul_zero, Real.cos_zero, sub_self]
  rw [hbd2, zero_sub] at hibp2
  rw [fourierCosCoeff_def, hibp1, hibp2, neg_neg]
  have hpull : (∫ x in (0 : ℝ)..(2 * Real.pi),
      deriv (deriv f) x * (-((n : ℝ) ^ 2)⁻¹ * Real.cos ((n : ℝ) * x))) =
      -((n : ℝ) ^ 2)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi),
        deriv (deriv f) x * Real.cos ((n : ℝ) * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hpull, mul_inv]
  ring

private lemma fourierSinCoeff_ibp_twice {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) {n : ℕ} (hn : 1 ≤ n) :
    fourierSinCoeff f n =
      -(Real.pi * (n : ℝ) ^ 2)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), deriv (deriv f) φ * Real.sin ((n : ℝ) * φ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hf2 : Continuous (deriv (deriv f)) := hf1.continuous_deriv le_rfl
  have hu1 : ∀ x ∈ [[(0 : ℝ), 2 * Real.pi]], HasDerivAt f (deriv f x) x :=
    fun x _ ↦ (hf.differentiable (by norm_num) x).hasDerivAt
  have hv1 : ∀ x ∈ [[(0 : ℝ), 2 * Real.pi]],
      HasDerivAt (fun φ ↦ -(n : ℝ)⁻¹ * Real.cos ((n : ℝ) * φ)) (Real.sin ((n : ℝ) * x)) x := by
    intro x _
    have hc := ((Real.hasDerivAt_cos ((n : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (n : ℝ))).const_mul (-(n : ℝ)⁻¹)
    exact hc.congr_deriv (by field_simp [hn0])
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu1 hv1
    (hf1.continuous.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have hbd1 : f (2 * Real.pi) * (-(n : ℝ)⁻¹ * Real.cos ((n : ℝ) * (2 * Real.pi))) -
      f 0 * (-(n : ℝ)⁻¹ * Real.cos ((n : ℝ) * 0)) = 0 := by
    have hp0 : f (2 * Real.pi) = f 0 := by simpa using hper 0
    rw [cos_nat_mul_two_pi n, hp0, mul_zero, Real.cos_zero, sub_self]
  rw [hbd1, zero_sub] at hibp1
  have hu2 : ∀ x ∈ [[(0 : ℝ), 2 * Real.pi]], HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    fun x _ ↦ (hf1.differentiable one_ne_zero x).hasDerivAt
  have hv2 : ∀ x ∈ [[(0 : ℝ), 2 * Real.pi]],
      HasDerivAt (fun φ ↦ -((n : ℝ) ^ 2)⁻¹ * Real.sin ((n : ℝ) * φ))
        (-(n : ℝ)⁻¹ * Real.cos ((n : ℝ) * x)) x := by
    intro x _
    have hs := ((Real.hasDerivAt_sin ((n : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (n : ℝ))).const_mul (-((n : ℝ) ^ 2)⁻¹)
    exact hs.congr_deriv (by field_simp [hn0])
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu2 hv2
    (hf2.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have hbd2 : deriv f (2 * Real.pi) * (-((n : ℝ) ^ 2)⁻¹ * Real.sin ((n : ℝ) * (2 * Real.pi))) -
      deriv f 0 * (-((n : ℝ) ^ 2)⁻¹ * Real.sin ((n : ℝ) * 0)) = 0 := by
    simp [sin_nat_mul_two_pi n]
  rw [hbd2, zero_sub] at hibp2
  rw [fourierSinCoeff_def, hibp1, hibp2, neg_neg]
  have hpull : (∫ x in (0 : ℝ)..(2 * Real.pi),
      deriv (deriv f) x * (-((n : ℝ) ^ 2)⁻¹ * Real.sin ((n : ℝ) * x))) =
      -((n : ℝ) ^ 2)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi),
        deriv (deriv f) x * Real.sin ((n : ℝ) * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hpull, mul_inv]
  ring

/-- Quadratic decay bound `|a_n| ≤ (π n²)⁻¹ ∫_0^{2π} |f''(φ)| dφ` for `C^2`, `2π`-periodic
boundary data. -/
theorem abs_fourierCosCoeff_le_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) {n : ℕ} (hn : 1 ≤ n) :
    |fourierCosCoeff f n| ≤
      (Real.pi * (n : ℝ) ^ 2)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), |deriv (deriv f) φ| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
  have hf2 : Continuous (deriv (deriv f)) := hf.deriv'.continuous_deriv le_rfl
  rw [fourierCosCoeff_ibp_twice hf hper hn, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos hn_pos)))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (sq_nonneg _)))
  refine (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans ?_
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((hf2.mul (by fun_prop)).abs.intervalIntegrable _ _)
    (hf2.abs.intervalIntegrable _ _) fun φ _ ↦ ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Quadratic decay bound `|b_n| ≤ (π n²)⁻¹ ∫_0^{2π} |f''(φ)| dφ` for `C^2`, `2π`-periodic
boundary data. -/
theorem abs_fourierSinCoeff_le_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) {n : ℕ} (hn : 1 ≤ n) :
    |fourierSinCoeff f n| ≤
      (Real.pi * (n : ℝ) ^ 2)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), |deriv (deriv f) φ| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
  have hf2 : Continuous (deriv (deriv f)) := hf.deriv'.continuous_deriv le_rfl
  rw [fourierSinCoeff_ibp_twice hf hper hn, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos hn_pos)))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (sq_nonneg _)))
  refine (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans ?_
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((hf2.mul (by fun_prop)).abs.intervalIntegrable _ _)
    (hf2.abs.intervalIntegrable _ _) fun φ _ ↦ ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- Absolute Fourier summability `∑_{k=0}^∞ (|a_{k+1}| + |b_{k+1}|) < ∞` for `C^2`,
`2π`-periodic boundary data. -/
theorem summable_abs_fourierCoeffs_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    Summable (fun k : ℕ ↦ |fourierCosCoeff f (k + 1)| + |fourierSinCoeff f (k + 1)|) := by
  set C : ℝ := 2 * Real.pi⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), |deriv (deriv f) φ|
  have hsum_sq : Summable (fun k : ℕ ↦ C * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    exact (hp.comp_injective (add_left_injective 1)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_sq
  have hc := abs_fourierCosCoeff_le_of_contDiff hf hper (Nat.succ_le_succ (Nat.zero_le k))
  have hs := abs_fourierSinCoeff_le_of_contDiff hf hper (Nat.succ_le_succ (Nat.zero_le k))
  have hrhs : 2 * ((Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), |deriv (deriv f) φ|) =
      C * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    dsimp [C]
    rw [mul_inv]
    ring
  linarith

/-- Uniform boundary evaluation at `r = R`: for `C^2`, `2π`-periodic boundary data `f`,
`discSeparationPolar R f R θ = f θ` for every `θ : ℝ`. -/
theorem discSeparationPolar_self_eq {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) (θ : ℝ) :
    discSeparationPolar R f R θ = f θ := by
  have hsum := summable_abs_fourierCoeffs_of_contDiff hf hper
  let term : ℕ → ℝ → ℝ := fun k r ↦ (r / R) ^ (k + 1) *
    (fourierCosCoeff f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
      fourierSinCoeff f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ))
  have hcont_tsum : ContinuousOn (fun r : ℝ ↦ ∑' k : ℕ, term k r) (Set.Icc 0 R) := by
    refine continuousOn_tsum (fun k ↦ by dsimp [term]; fun_prop) hsum (fun k r hr ↦ ?_)
    have hq_nonneg : 0 ≤ r / R := div_nonneg hr.1 hR.le
    have hq_le : r / R ≤ 1 := (div_le_one hR).mpr hr.2
    have hpow_le : (r / R) ^ (k + 1) ≤ 1 := pow_le_one₀ hq_nonneg hq_le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq_nonneg _)]
    have htrig : |fourierCosCoeff f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
        fourierSinCoeff f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)| ≤
        |fourierCosCoeff f (k + 1)| + |fourierSinCoeff f (k + 1)| := by
      calc
        |fourierCosCoeff f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
            fourierSinCoeff f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)| ≤
          |fourierCosCoeff f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)| +
            |fourierSinCoeff f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)| := abs_add_le _ _
        _ = |fourierCosCoeff f (k + 1)| * |Real.cos (((k + 1 : ℕ) : ℝ) * θ)| +
            |fourierSinCoeff f (k + 1)| * |Real.sin (((k + 1 : ℕ) : ℝ) * θ)| := by
          rw [abs_mul, abs_mul]
        _ ≤ |fourierCosCoeff f (k + 1)| * 1 + |fourierSinCoeff f (k + 1)| * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
        _ = |fourierCosCoeff f (k + 1)| + |fourierSinCoeff f (k + 1)| := by ring
    calc
      (r / R) ^ (k + 1) * |fourierCosCoeff f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
          fourierSinCoeff f (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)| ≤
        1 * (|fourierCosCoeff f (k + 1)| + |fourierSinCoeff f (k + 1)|) :=
        mul_le_mul hpow_le htrig (abs_nonneg _) zero_le_one
      _ = |fourierCosCoeff f (k + 1)| + |fourierSinCoeff f (k + 1)| := one_mul _
  have hcont_sep : ContinuousOn (fun r : ℝ ↦ discSeparationPolar R f r θ) (Set.Icc 0 R) := by
    change ContinuousOn (fun r : ℝ ↦ fourierConst f + ∑' k : ℕ, term k r) (Set.Icc 0 R)
    exact continuousOn_const.add hcont_tsum
  have htend1 : Tendsto (fun r : ℝ ↦ discSeparationPolar R f r θ)
      (𝓝[Set.Ioo 0 R] R) (𝓝 (discSeparationPolar R f R θ)) :=
    (hcont_sep.continuousWithinAt ⟨hR.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_mono R Ioo_subset_Icc_self)
  have htend_bdry := tendsto_discSeparationCartesian_boundary hR hf.continuous hper
    (x₀ := polarPoint R θ) (by rw [mem_sphere_zero_iff_norm, norm_polarPoint, abs_of_pos hR])
  rw [discBoundaryLift_polarPoint hper hR] at htend_bdry
  have hcurve : Tendsto (fun r : ℝ ↦ polarPoint r θ) (𝓝[Set.Ioo 0 R] R)
      (𝓝[Metric.ball 0 R] (polarPoint R θ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun r : ℝ ↦ polarPoint r θ) := by
        simp_rw [polarPoint_def]
        exact continuous_id.smul continuous_const
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      rw [mem_ball_zero_iff, norm_polarPoint, abs_of_pos hr.1]
      exact hr.2
  have htend2 : Tendsto (fun r : ℝ ↦ discSeparationPolar R f r θ)
      (𝓝[Set.Ioo 0 R] R) (𝓝 (f θ)) := by
    refine (htend_bdry.comp hcurve).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact discSeparationCartesian_polarPoint f hr.1.le θ
  have hnebot : (𝓝[Set.Ioo 0 R] R).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hR.ne]
    exact ⟨hR.le, le_rfl⟩
  exact tendsto_nhds_unique htend1 htend2

private lemma integral_cos_nat_zero {m : ℕ} (hm : 1 ≤ m) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ) = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hd : ∀ θ ∈ [[(0 : ℝ), 2 * Real.pi]],
      HasDerivAt (fun t ↦ (m : ℝ)⁻¹ * Real.sin ((m : ℝ) * t)) (Real.cos ((m : ℝ) * θ)) θ := by
    intro θ _
    exact (((Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (m : ℝ))).const_mul (m : ℝ)⁻¹).congr_deriv (by field_simp [hm0])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp [sin_nat_mul_two_pi m]

private lemma integral_sin_nat_zero (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * θ) = 0 := by
  by_cases hm : m = 0
  · simp [hm]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hd : ∀ θ ∈ [[(0 : ℝ), 2 * Real.pi]],
      HasDerivAt (fun t ↦ -(m : ℝ)⁻¹ * Real.cos ((m : ℝ) * t)) (Real.sin ((m : ℝ) * θ)) θ := by
    intro θ _
    exact (((Real.hasDerivAt_cos ((m : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (m : ℝ))).const_mul (-(m : ℝ)⁻¹)).congr_deriv
      (by field_simp [hm0])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp [cos_nat_mul_two_pi m]

private lemma integral_cos_int_sub {m n : ℕ} (hmn : m ≠ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (((m : ℝ) - (n : ℝ)) * θ) = 0 := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hneg : ∀ θ, Real.cos (((m : ℝ) - (n : ℝ)) * θ) =
        Real.cos (((n - m : ℕ) : ℝ) * θ) := by
      intro θ
      rw [Nat.cast_sub hlt.le, ← Real.cos_neg]
      congr 1; ring
    simp_rw [hneg]
    exact integral_cos_nat_zero (by lia)
  · rw [(Nat.cast_sub hgt.le).symm]
    exact integral_cos_nat_zero (by lia)

private lemma integral_cos_mul_cos_nat {m n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      if m = n then Real.pi else 0 := by
  have hid : ∀ θ : ℝ, Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      2⁻¹ * (Real.cos (((m : ℝ) - (n : ℝ)) * θ) + Real.cos (((m : ℝ) + (n : ℝ)) * θ)) := by
    intro θ
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp_rw [hid]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hsum_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (((m : ℝ) + (n : ℝ)) * θ) = 0 := by
    rw [show (m : ℝ) + (n : ℝ) = ((m + n : ℕ) : ℝ) by push_cast; rfl]
    exact integral_cos_nat_zero (by lia)
  rw [hsum_zero, add_zero]
  split_ifs with hmn
  · subst hmn
    simp [sub_self, intervalIntegral.integral_const]
  · rw [integral_cos_int_sub hmn, mul_zero]

private lemma integral_sin_mul_sin_nat {m n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) =
      if m = n then Real.pi else 0 := by
  have hid : ∀ θ : ℝ, Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) =
      2⁻¹ * (Real.cos (((m : ℝ) - (n : ℝ)) * θ) - Real.cos (((m : ℝ) + (n : ℝ)) * θ)) := by
    intro θ
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp_rw [hid]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hsum_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (((m : ℝ) + (n : ℝ)) * θ) = 0 := by
    rw [show (m : ℝ) + (n : ℝ) = ((m + n : ℕ) : ℝ) by push_cast; rfl]
    exact integral_cos_nat_zero (by lia)
  rw [hsum_zero, sub_zero]
  split_ifs with hmn
  · subst hmn
    simp [sub_self, intervalIntegral.integral_const]
  · rw [integral_cos_int_sub hmn, mul_zero]

private lemma integral_sin_mul_cos_nat (m n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) = 0 := by
  have hid : ∀ θ : ℝ, Real.sin ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      2⁻¹ * (Real.sin (((m : ℝ) + (n : ℝ)) * θ) + Real.sin (((m : ℝ) - (n : ℝ)) * θ)) := by
    intro θ
    rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
  simp_rw [hid]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin (((m : ℝ) + (n : ℝ)) * θ) = 0 := by
    rw [show (m : ℝ) + (n : ℝ) = ((m + n : ℕ) : ℝ) by push_cast; rfl]
    exact integral_sin_nat_zero (m + n)
  have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin (((m : ℝ) - (n : ℝ)) * θ) = 0 := by
    rcases le_or_gt n m with hle | hgt
    · rw [(Nat.cast_sub hle).symm]
      exact integral_sin_nat_zero (m - n)
    · have hneg : ∀ θ, Real.sin (((m : ℝ) - (n : ℝ)) * θ) =
          -Real.sin (((n - m : ℕ) : ℝ) * θ) := by
        intro θ
        rw [Nat.cast_sub hgt.le, ← Real.sin_neg]
        congr 1; ring
      simp_rw [hneg]
      rw [intervalIntegral.integral_neg, integral_sin_nat_zero, neg_zero]
  rw [h1, h2, add_zero, mul_zero]

/-- Matching of radial-trigonometric series coefficients at `r = R`:
if `c_0 + ∑_{k=0}^∞ R^{k+1} (A_{k+1} cos((k+1) θ) + B_{k+1} sin((k+1) θ)) = f θ` with
absolutely summable boundary weights `∑ R^{k+1} (|A_{k+1}| + |B_{k+1}|) < ∞`, then `c_0`,
`A_n`, `B_n` are uniquely determined by the Fourier formulas `c_0 = fourierConst f`,
`A_n = fourierCosCoeff f n / R^n`, and `B_n = fourierSinCoeff f n / R^n`. -/
theorem fourier_coeff_matching {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} {c₀ : ℝ} {A B : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ R ^ (k + 1) * (|A (k + 1)| + |B (k + 1)|)))
    (hmatch : ∀ θ : ℝ,
      c₀ + ∑' k : ℕ, R ^ (k + 1) *
        (A (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
          B (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)) = f θ) :
    c₀ = fourierConst f ∧
      (∀ n : ℕ, 1 ≤ n → A n = fourierCosCoeff f n / R ^ n) ∧
      (∀ n : ℕ, 1 ≤ n → B n = fourierSinCoeff f n / R ^ n) := by
  let g : ℕ → ℝ → ℝ := fun k θ ↦ R ^ (k + 1) *
    (A (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
      B (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ))
  have hg_le : ∀ k θ, ‖g k θ‖ ≤ R ^ (k + 1) * (|A (k + 1)| + |B (k + 1)|) := by
    intro k θ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hR _)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hR.le _)
    calc
      |A (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
          B (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)| ≤
        |A (k + 1)| * |Real.cos (((k + 1 : ℕ) : ℝ) * θ)| +
          |B (k + 1)| * |Real.sin (((k + 1 : ℕ) : ℝ) * θ)| := by
        simpa [abs_mul] using abs_add_le
          (A (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ))
          (B (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ))
      _ ≤ |A (k + 1)| * 1 + |B (k + 1)| * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
      _ = |A (k + 1)| + |B (k + 1)| := by ring
  have htsum_cont : Continuous (fun θ : ℝ ↦ ∑' k : ℕ, g k θ) := by
    rw [← continuousOn_univ]
    exact continuousOn_tsum (fun k ↦ by dsimp [g]; fun_prop) hsum fun k θ _ ↦ hg_le k θ
  have hf_eq : f = fun θ ↦ c₀ + ∑' k : ℕ, g k θ := funext fun θ ↦ (hmatch θ).symm
  have hswap : ∀ w : ℝ → ℝ, Continuous w → (∀ θ, |w θ| ≤ 1) →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (∑' k : ℕ, g k θ) * w θ =
        ∑' k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), g k θ * w θ := by
    intro w hw hw_le
    have hpt : ∀ θ, ∑' k : ℕ, g k θ * w θ = (∑' k : ℕ, g k θ) * w θ := fun _ ↦ tsum_mul_right
    simp_rw [← hpt]
    let gw : ℕ → C(ℝ, ℝ) := fun k ↦ ⟨fun θ ↦ g k θ * w θ, by dsimp [g]; fun_prop⟩
    let K_uIcc : TopologicalSpace.Compacts ℝ := ⟨uIcc 0 (2 * Real.pi), isCompact_uIcc⟩
    have hgw_sum : Summable fun k : ℕ ↦ ‖(gw k).restrict K_uIcc‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
      refine (ContinuousMap.norm_le _ (mul_nonneg (pow_nonneg hR.le _) (by positivity))).mpr ?_
      rintro ⟨θ, -⟩
      have hgw_eval : ‖(gw k).restrict K_uIcc ⟨θ, ‹_›⟩‖ = |g k θ| * |w θ| := by
        change |g k θ * w θ| = |g k θ| * |w θ|
        exact abs_mul _ _
      rw [hgw_eval]
      calc
        |g k θ| * |w θ| ≤ (R ^ (k + 1) * (|A (k + 1)| + |B (k + 1)|)) * 1 :=
          mul_le_mul (by simpa [Real.norm_eq_abs] using hg_le k θ) (hw_le θ)
            (abs_nonneg _) (mul_nonneg (pow_nonneg hR.le _) (by positivity))
        _ = R ^ (k + 1) * (|A (k + 1)| + |B (k + 1)|) := mul_one _
    exact (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hgw_sum).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [fourierConst_def, hf_eq]
    rw [intervalIntegral.integral_add intervalIntegrable_const (htsum_cont.intervalIntegrable _ _)]
    have h1 := hswap (fun _ ↦ 1) continuous_const (fun _ ↦ by norm_num)
    simp only [mul_one] at h1
    rw [h1]
    have hg0 : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), g k θ = 0 := by
      intro k
      dsimp [g]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_nat_zero (Nat.succ_le_succ (Nat.zero_le k)),
        integral_sin_nat_zero (k + 1)]
      ring
    simp only [hg0, tsum_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_pos.ne']
  · intro n hn
    rw [fourierCosCoeff_def, hf_eq]
    have hadd : ∀ θ, (c₀ + ∑' k : ℕ, g k θ) * Real.cos ((n : ℝ) * θ) =
        c₀ * Real.cos ((n : ℝ) * θ) + (∑' k : ℕ, g k θ) * Real.cos ((n : ℝ) * θ) :=
      fun _ ↦ add_mul _ _ _
    simp_rw [hadd]
    have hc_int : IntervalIntegrable (fun φ ↦ c₀ * Real.cos ((n : ℝ) * φ))
        volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hs_int : IntervalIntegrable (fun φ ↦ (∑' k : ℕ, g k φ) * Real.cos ((n : ℝ) * φ))
        volume 0 (2 * Real.pi) := (htsum_cont.mul (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hc_int hs_int,
      intervalIntegral.integral_const_mul, integral_cos_nat_zero hn, mul_zero, zero_add,
      hswap (fun θ ↦ Real.cos ((n : ℝ) * θ)) (by fun_prop) (fun θ ↦ Real.abs_cos_le_one _)]
    have hterm_c : ∀ k : ℕ,
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g k θ * Real.cos ((n : ℝ) * θ) =
          if k = n - 1 then R ^ n * A n * Real.pi else 0 := by
      intro k
      have hg_exp : ∀ θ, g k θ * Real.cos ((n : ℝ) * θ) =
          R ^ (k + 1) * A (k + 1) * (Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) +
            R ^ (k + 1) * B (k + 1) *
              (Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) := by
        intro θ; dsimp [g]; ring
      simp_rw [hg_exp]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_mul_cos_nat hn, integral_sin_mul_cos_nat, mul_zero, add_zero]
      by_cases hk : k = n - 1
      · subst hk
        have hkn : n - 1 + 1 = n := Nat.sub_add_cancel hn
        simp [hkn]
      · have hkn : k + 1 ≠ n := by lia
        simp [hk, hkn]
    simp_rw [hterm_c, tsum_ite_eq]
    field_simp [Real.pi_pos.ne', (pow_pos hR n).ne']
  · intro n hn
    rw [fourierSinCoeff_def, hf_eq]
    have hadd : ∀ θ, (c₀ + ∑' k : ℕ, g k θ) * Real.sin ((n : ℝ) * θ) =
        c₀ * Real.sin ((n : ℝ) * θ) + (∑' k : ℕ, g k θ) * Real.sin ((n : ℝ) * θ) :=
      fun _ ↦ add_mul _ _ _
    simp_rw [hadd]
    have hc_int : IntervalIntegrable (fun φ ↦ c₀ * Real.sin ((n : ℝ) * φ))
        volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hs_int : IntervalIntegrable (fun φ ↦ (∑' k : ℕ, g k φ) * Real.sin ((n : ℝ) * φ))
        volume 0 (2 * Real.pi) := (htsum_cont.mul (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hc_int hs_int,
      intervalIntegral.integral_const_mul, integral_sin_nat_zero n, mul_zero, zero_add,
      hswap (fun θ ↦ Real.sin ((n : ℝ) * θ)) (by fun_prop) (fun θ ↦ Real.abs_sin_le_one _)]
    have hterm_s : ∀ k : ℕ,
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g k θ * Real.sin ((n : ℝ) * θ) =
          if k = n - 1 then R ^ n * B n * Real.pi else 0 := by
      intro k
      have hg_exp : ∀ θ, g k θ * Real.sin ((n : ℝ) * θ) =
          R ^ (k + 1) * A (k + 1) * (Real.sin ((n : ℝ) * θ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) +
            R ^ (k + 1) * B (k + 1) *
              (Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) := by
        intro θ; dsimp [g]; ring
      simp_rw [hg_exp]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_sin_mul_cos_nat, mul_zero, zero_add, integral_sin_mul_sin_nat hn]
      by_cases hk : k = n - 1
      · subst hk
        have hkn : n - 1 + 1 = n := Nat.sub_add_cancel hn
        simp [hkn]
      · have hkn : k + 1 ≠ n := by lia
        simp [hk, hkn]
    simp_rw [hterm_s, tsum_ite_eq]
    field_simp [Real.pi_pos.ne', (pow_pos hR n).ne']

/-! ### 5. Green's Function Representation, Errata Witnesses, and Worked Example `sin(2θ)` -/

/-- Unscaled polar logarithmic expression `-(2π)⁻¹ log ((1 - 2 r r' cos(θ - φ) + r² r'²) /
(r² + r'² - 2 r r' cos(θ - φ)))`, which omits the disc radius `R` in the reflected numerator. -/
def paperRawGreenFormula (r θ r' φ : ℝ) : ℝ :=
  -(2 * Real.pi)⁻¹ * Real.log
    ((1 - 2 * r * r' * Real.cos (θ - φ) + r ^ 2 * r' ^ 2) /
      (r ^ 2 + r' ^ 2 - 2 * r * r' * Real.cos (θ - φ)))

theorem paperRawGreenFormula_def (r θ r' φ : ℝ) :
    paperRawGreenFormula r θ r' φ =
      -(2 * Real.pi)⁻¹ * Real.log
        ((1 - 2 * r * r' * Real.cos (θ - φ) + r ^ 2 * r' ^ 2) /
          (r ^ 2 + r' ^ 2 - 2 * r * r' * Real.cos (θ - φ))) := by
  rfl

/-- Witness for the missing `R`-scaling in `paperRawGreenFormula`: on the disc of radius `R = 2`,
evaluating at boundary point `r = 2`, `θ = 0` and disc center `r' = 0`, `φ = 0` gives a
nonzero value `(2π)⁻¹ log 4` rather than vanishing on `∂B(0, 2)`. -/
theorem paperRawGreenFormula_ne_zero_at_radius_two :
    paperRawGreenFormula 2 0 0 0 ≠ 0 := by
  rw [paperRawGreenFormula_def]
  have harg : (1 - 2 * (2 : ℝ) * 0 * Real.cos (0 - 0) + 2 ^ 2 * 0 ^ 2) /
      (2 ^ 2 + 0 ^ 2 - 2 * 2 * 0 * Real.cos (0 - 0)) = (4 : ℝ)⁻¹ := by
    norm_num
  rw [harg, Real.log_inv]
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hpi : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
  exact mul_ne_zero (neg_ne_zero.mpr hpi.ne') (neg_ne_zero.mpr hlog.ne')

/-- Integrating the Dirichlet Green kernel `G` itself (rather than its inward normal derivative
`-∂G/∂n`) against `u` around `r' = R` yields `0`, which disagrees with `1` on `u ≡ 1`. -/
theorem integral_planarGreenKernelDisk_boundary_eq_zero {R : ℝ} (hR : 0 < R)
    {a : ℂ} (u : ℂ → ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      u (polarComplex R φ) * TauCeti.planarGreenKernelDisk 0 R a (polarComplex R φ) * R) = 0 ∧
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (1 : ℝ) * TauCeti.planarGreenKernelDisk 0 R a (polarComplex R φ) * R) ≠ 1 := by
  have hzero : ∀ φ : ℝ, TauCeti.planarGreenKernelDisk 0 R a (polarComplex R φ) = 0 := by
    intro φ
    apply TauCeti.planarGreenKernelDisk_eq_zero_of_norm_sub_eq hR
    rw [sub_zero, norm_polarComplex, abs_of_pos hR]
  have hint : ∀ v : ℂ → ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        v (polarComplex R φ) * TauCeti.planarGreenKernelDisk 0 R a (polarComplex R φ) * R) = 0 := by
    intro v
    simp [hzero]
  exact ⟨hint u, by rw [hint (fun _ ↦ 1)]; norm_num⟩

/-- Outward radial-derivative identity on `∂B(0, R)`: `-2π` times the radial derivative of
`TauCeti.planarGreenKernelDisk 0 R (polarComplex r θ)` equals `polarPoissonKernel R r (θ - φ)`. -/
theorem neg_two_pi_fderiv_planarGreenKernelDisk_eq_polarPoissonKernel {R r : ℝ} (hR : 0 < R)
    (hr : |r| < R) (θ φ : ℝ) :
    -(2 * Real.pi) * R *
        (fderiv ℝ (TauCeti.planarGreenKernelDisk 0 R (polarComplex r θ)) (polarComplex R φ))
          ((R : ℂ)⁻¹ * polarComplex R φ) =
      polarPoissonKernel R r (θ - φ) := by
  have ha : ‖polarComplex r θ - 0‖ < R := by
    simpa [norm_polarComplex] using hr
  have hz : ‖polarComplex R φ - 0‖ = R := by
    rw [sub_zero, norm_polarComplex, abs_of_pos hR]
  have hfd := TauCeti.fderiv_planarGreenKernelDisk_normal hR ha hz
  simp only [sub_zero] at hfd
  rw [hfd, polarPoissonKernel_eq_poissonKernel]
  field_simp [Real.pi_pos.ne', hR.ne']

/-- Sharp repaired Green representation formula on the disc `B(0, R)`: for `u` harmonic on
`B(0, R)` and continuous on its closure, `u` at an interior polar point `(r, θ)` (`|r| < R`)
equals the boundary integral against the inward normal derivative `-∂G/∂n` with arc-length element
`R dφ`. -/
theorem green_normal_deriv_representation {R r : ℝ} (hR : 0 < R) (hr : |r| < R)
    {u : ℂ → ℝ} (hu : HarmonicContOnCl u (Metric.ball 0 R)) (θ : ℝ) :
    u (polarComplex r θ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        u (polarComplex R φ) *
          (-(fderiv ℝ (TauCeti.planarGreenKernelDisk 0 R (polarComplex r θ)) (polarComplex R φ))
            ((R : ℂ)⁻¹ * polarComplex R φ)) * R := by
  have hw : polarComplex r θ ∈ Metric.ball (0 : ℂ) R := by
    simpa [mem_ball_zero_iff, norm_polarComplex] using hr
  have hpoisson := hu.circleAverage_poissonKernel_smul hw
  rw [Real.circleAverage_def] at hpoisson
  rw [← hpoisson]
  simp only [smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [← polarComplex_eq_circleMap]
  change (2 * Real.pi)⁻¹ * (poissonKernel 0 (polarComplex r θ) (polarComplex R φ) *
      u (polarComplex R φ)) =
    u (polarComplex R φ) *
      -(fderiv ℝ (TauCeti.planarGreenKernelDisk 0 R (polarComplex r θ)) (polarComplex R φ))
        ((R : ℂ)⁻¹ * polarComplex R φ) * R
  rw [← polarPoissonKernel_eq_poissonKernel,
    ← neg_two_pi_fderiv_planarGreenKernelDisk_eq_polarPoissonKernel hR hr θ φ]
  field_simp [Real.pi_pos.ne']

/-- Closed-form Cartesian solution `(r / R)² sin(2θ) = 2 x y / R²` for the Dirichlet problem on a
disc of radius `R` with boundary condition `u(R, θ) = sin(2θ)`. -/
def sinTwoThetaSol (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * x 0 * x 1 / R ^ 2

theorem sinTwoThetaSol_def (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sinTwoThetaSol R x = 2 * x 0 * x 1 / R ^ 2 := by
  rfl

/-- Polar expression of `sinTwoThetaSol`: `sinTwoThetaSol R (polarPoint r θ) = (r / R)² sin(2θ)`. -/
theorem sinTwoThetaSol_polarPoint (R r θ : ℝ) :
    sinTwoThetaSol R (polarPoint r θ) = (r / R) ^ 2 * Real.sin (2 * θ) := by
  rw [sinTwoThetaSol_def, polarPoint_apply, polarPoint_apply, Real.sin_two_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Boundary values of `sinTwoThetaSol` at radius `r = R > 0`: `u(R, θ) = sin(2θ)`. -/
@[simp]
theorem sinTwoThetaSol_boundary {R : ℝ} (hR : R ≠ 0) (θ : ℝ) :
    sinTwoThetaSol R (polarPoint R θ) = Real.sin (2 * θ) := by
  rw [sinTwoThetaSol_polarPoint, div_self hR, one_pow, one_mul]

/-- Global harmonicity of `sinTwoThetaSol R` on `EuclideanSpace ℝ (Fin 2)` (as the scaled
imaginary part of `z ↦ z²`). -/
theorem harmonicOnNhd_sinTwoThetaSol (R : ℝ) :
    HarmonicOnNhd (sinTwoThetaSol R) Set.univ := by
  let F : ℂ → ℂ := fun z ↦ (((R ^ 2)⁻¹ : ℝ) : ℂ) * z ^ 2
  have hF_ana : ∀ z : ℂ, AnalyticAt ℂ F z := fun z ↦ by
    dsimp [F]
    fun_prop
  have hF_harm : HarmonicOnNhd (fun z : ℂ ↦ (F z).im) Set.univ :=
    fun z _ ↦ (hF_ana z).harmonicAt_im
  have heq : sinTwoThetaSol R = (fun z : ℂ ↦ (F z).im) ∘ euclidFin2ToComplex := by
    ext x
    simp only [sinTwoThetaSol_def, Function.comp_apply, F, sq, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, euclidFin2ToComplex_re,
      euclidFin2ToComplex_im]
    ring
  rw [heq]
  have hpre : euclidFin2ToComplex ⁻¹' (Set.univ : Set ℂ) = Set.univ := rfl
  rw [← hpre]
  exact (TauCeti.harmonicOnNhd_comp_affineIsometryEquiv_right_iff
    euclidFin2ToComplex.toAffineIsometryEquiv).mpr hF_harm

/-- Unique Dirichlet solution for `u(R, θ) = sin(2θ)`: `sinTwoThetaSol R` is harmonic on
`B(0, R)`, continuous on `closedBall 0 R`, matches `discBoundaryLift (fun θ ↦ sin(2θ))` on
`sphere 0 R`, agrees with both the separation-of-variables series and the Poisson integral, and is
the unique `HarmonicContOnCl` solution on `B(0, R)` with those boundary values. -/
theorem sinTwoThetaSol_dirichlet_unique {R : ℝ} (hR : 0 < R) :
    HarmonicContOnCl (sinTwoThetaSol R) (Metric.ball 0 R) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R,
        sinTwoThetaSol R x = discBoundaryLift (fun θ ↦ Real.sin (2 * θ)) x) ∧
      (∀ r θ : ℝ, 0 ≤ r → r ≤ R →
        discSeparationPolar R (fun φ ↦ Real.sin (2 * φ)) r θ =
          (r / R) ^ 2 * Real.sin (2 * θ)) ∧
      (∀ r θ : ℝ, 0 ≤ r → r < R →
        discPoissonPolar R (fun φ ↦ Real.sin (2 * φ)) r θ =
          (r / R) ^ 2 * Real.sin (2 * θ)) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2) → ℝ,
        HarmonicContOnCl v (Metric.ball 0 R) →
        (∀ x ∈ Metric.sphere 0 R, v x = discBoundaryLift (fun θ ↦ Real.sin (2 * θ)) x) →
        Set.EqOn v (sinTwoThetaSol R) (Metric.closedBall 0 R)) := by
  have hcont_sol : Continuous (sinTwoThetaSol R) := by
    rw [funext (sinTwoThetaSol_def R)]
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj 0).continuous
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj 1).continuous
    fun_prop
  have hharm_cl : HarmonicContOnCl (sinTwoThetaSol R) (Metric.ball 0 R) :=
    ⟨(harmonicOnNhd_sinTwoThetaSol R).mono (subset_univ _), hcont_sol.continuousOn⟩
  have hbdry : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R,
      sinTwoThetaSol R x = discBoundaryLift (fun θ ↦ Real.sin (2 * θ)) x := by
    intro x hx
    have hx_norm : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
    have hpx : polarPoint R (Complex.arg (euclidFin2ToComplex x)) = x := by
      apply euclidFin2ToComplex.injective
      rw [euclidFin2ToComplex_polarPoint, ← hx_norm, euclidFin2_polar_decomp]
    calc
      sinTwoThetaSol R x = sinTwoThetaSol R (polarPoint R (Complex.arg (euclidFin2ToComplex x))) :=
        congrArg (sinTwoThetaSol R) hpx.symm
      _ = Real.sin (2 * Complex.arg (euclidFin2ToComplex x)) := sinTwoThetaSol_boundary hR.ne' _
      _ = discBoundaryLift (fun θ ↦ Real.sin (2 * θ)) x :=
        (discBoundaryLift_def (fun θ ↦ Real.sin (2 * θ)) x).symm
  have hsep_val : ∀ r θ : ℝ, 0 ≤ r → r ≤ R →
      discSeparationPolar R (fun φ ↦ Real.sin (2 * φ)) r θ =
        (r / R) ^ 2 * Real.sin (2 * θ) := by
    intro r θ _ _
    have hc0 : fourierConst (fun φ ↦ Real.sin (2 * φ)) = 0 := by
      rw [fourierConst_def]
      have h : (fun φ : ℝ ↦ Real.sin (2 * φ)) = fun φ ↦ Real.sin (((2 : ℕ) : ℝ) * φ) := by
        ext φ; norm_num
      rw [h, integral_sin_nat_zero 2, mul_zero]
    have hcos_all : ∀ k : ℕ, fourierCosCoeff (fun φ ↦ Real.sin (2 * φ)) (k + 1) = 0 := by
      intro k
      rw [fourierCosCoeff_def]
      have h : (fun φ : ℝ ↦ Real.sin (2 * φ) * Real.cos (((k + 1 : ℕ) : ℝ) * φ)) =
          fun φ ↦ Real.sin (((2 : ℕ) : ℝ) * φ) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
        ext φ; norm_num
      rw [h, integral_sin_mul_cos_nat 2 (k + 1), mul_zero]
    have hsin_all : ∀ k : ℕ, fourierSinCoeff (fun φ ↦ Real.sin (2 * φ)) (k + 1) =
        if k = 1 then 1 else 0 := by
      intro k
      rw [fourierSinCoeff_def]
      have h : (fun φ : ℝ ↦ Real.sin (2 * φ) * Real.sin (((k + 1 : ℕ) : ℝ) * φ)) =
          fun φ ↦ Real.sin (((2 : ℕ) : ℝ) * φ) * Real.sin (((k + 1 : ℕ) : ℝ) * φ) := by
        ext φ; norm_num
      rw [h, integral_sin_mul_sin_nat (Nat.succ_le_succ (Nat.zero_le k))]
      split_ifs with h1 h2
      · field_simp [Real.pi_pos.ne']
      · lia
      · lia
      · simp
    rw [discSeparationPolar_def, hc0, zero_add]
    have hterm : ∀ k : ℕ, (r / R) ^ (k + 1) *
        (fourierCosCoeff (fun φ ↦ Real.sin (2 * φ)) (k + 1) *
            Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
          fourierSinCoeff (fun φ ↦ Real.sin (2 * φ)) (k + 1) *
            Real.sin (((k + 1 : ℕ) : ℝ) * θ)) =
        if k = 1 then (r / R) ^ 2 * Real.sin (2 * θ) else 0 := by
      intro k
      rw [hcos_all k, zero_mul, zero_add, hsin_all k]
      split_ifs with hk
      · subst hk; norm_num
      · simp
    simp_rw [hterm, tsum_ite_eq]
  have hpois_val : ∀ r θ : ℝ, 0 ≤ r → r < R →
      discPoissonPolar R (fun φ ↦ Real.sin (2 * φ)) r θ =
        (r / R) ^ 2 * Real.sin (2 * θ) := by
    intro r θ hr0 hrR
    rw [discPoissonPolar_eq_discSeparationPolar hr0 hrR
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    exact hsep_val r θ hr0 hrR.le
  refine ⟨hharm_cl, hbdry, hsep_val, hpois_val, ?_⟩
  intro v hv hv_bdry x hx
  have hle := hv.1.subharmonicOn.le_of_le_sphere hv.continuousOn_ball hharm_cl.1
    hharm_cl.continuousOn_ball (fun y hy ↦ by rw [hv_bdry y hy, hbdry y hy]) x hx
  have hge := hharm_cl.1.subharmonicOn.le_of_le_sphere hharm_cl.continuousOn_ball hv.1
    hv.continuousOn_ball (fun y hy ↦ by rw [hv_bdry y hy, hbdry y hy]) x hx
  exact le_antisymm hle hge

end Papers.arxiv_2508_11896
