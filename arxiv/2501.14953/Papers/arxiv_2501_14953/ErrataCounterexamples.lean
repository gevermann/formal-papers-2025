module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Desmond A. Johnston,
   "Partition Function Zeros of Paths and Normalization Zeros of ASEPS", arXiv:2501.14953 (v1),
   https://arxiv.org/abs/2501.14953v1, DOI: https://doi.org/10.3390/e27020183. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14953.Defs
public import Papers.arxiv_2501_14953.DyckLocus
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Papers.arxiv_2501_14953.AsepSteadyState
import Papers.arxiv_2501_14953.RandomAllocation
import Papers.arxiv_2501_14953.RandomAllocationElectrostatics
import Papers.arxiv_2501_14953.RandomAllocationLimits
import Papers.arxiv_2501_14953.RandomAllocationSaddle
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Errata Counterexamples for Partition Function Zeros of Paths and ASEPs

Rigorous formal counterexamples, refutations, and sharp corrections for the typographical
discrepancies identified in `arXiv:2501.14953v1`:

1. **Equation (6) (Section 1, line 73)**: writes $\nabla^2 \Phi(u) = (2\pi)^{-1} \rho(u)$ rather
   than $2\pi \rho(u)$; Gauss's radial-flux law around any circle enclosing zeros gives
   $2\pi \cdot \#\{i \mid \|u_i - z_0\| < r\} / S \ne$
   $(2\pi)^{-1} \cdot \#\{i \mid \|u_i - z_0\| < r\} / S$.
2. **Equation (7) (`\label{density}`, Section 1, line 81)**: dividing
   $\mathrm{Im}[\psi'_+(\gamma(s)) - \psi'_-(\gamma(s))]$ by $2\pi i$ instead of $2\pi$ yields a
   purely imaginary number with nonzero imaginary part and zero real part whenever the imaginary
   derivative jump is nonzero, contradicting `lineZeroDensityFromDeriv` and Equation (35).
3. **Equation (10) (`\label{fnsaddle}`, Section 2, line 122)**: omitting $\ln$ in the saddle-point
   exponent $\exp[\ln f(z) - (n + 1) z]$ instead of $\exp[\ln f(z) - (n + 1) \ln z]$ makes the
   integrand entire for $f(z) \equiv 1$ at $n = 0$, giving $0$ instead of $[z^0] f(z) = 1$ from
   Equation (9).
4. **Section 4 prose (line 306)**: writes $\exp(S(z_0(u) + o(1)))$ instead of
   $\exp(S(-\ln z_0(u) + o(1)))$, giving growth rate $\mathrm{Re}\, z_0(u)$ instead of
   $-\ln \|z_0(u)\|$ (`ramThermoPotential_tendsto_outside`).
5. **Equation (50) (Section 5, line 497)**: extends the subcritical formula $v / (-1 + v)^2$ to
   $v \le 1/2$, whereas `dyckOrderParam` is non-differentiable at $v = 1/2$ and the scaled variance
   converges to $4 - \pi \ne 2$.
6. **Equations (51)--(52) (`\label{vs}`, Section 5, lines 511, 525, 527)**:
   expanding $\Delta v = \gamma(s) - 1/2$ for the Dyck critical curve $\gamma(s) = f_D(e^{is}/4)$
   as $s \to 0^+$ yields $\Delta v = \tfrac{1}{2} e^{i 3\pi/4} \sqrt{s} + o(\sqrt{s})$ rather than
   $e^{i 3\pi/4} \sqrt{s} + o(\sqrt{s})$, so $|\Delta v| \sim \tfrac{1}{2}\sqrt{s}$ and
   $\mu(|\Delta v|) \sim 4|\Delta v|/\pi$ rather than $|\Delta v|/\pi$.
7. **Equation (60) (Section 7, line 763)**: omitting $\ln$ in
   $F = \lim_{N \to \infty} Z_N(\alpha, \beta) / N$ causes divergence to $+\infty$ at
   $(\alpha, \beta) = (1, 1)$ (maximal-current phase, where $F_3 = \ln 4$ in Equation (61)
   `\label{eq:fsdef}`) since $Z_N(1, 1) \ge 2 C_{N-1} \ge 2^{N-1}$.

## Main declarations

- `Papers.arxiv_2501_14953.erratum_eq6_radialFlux_ne_inv_two_pi`,
  `Papers.arxiv_2501_14953.erratum_eq6_radialFlux_witness`: Equation (6) `2π ≠ (2π)⁻¹`
  refutation.
- `Papers.arxiv_2501_14953.erratum_eq7_purely_imaginary`,
  `Papers.arxiv_2501_14953.erratum_eq7_concrete_jump`,
  `Papers.arxiv_2501_14953.erratum_eq7_ne_lineZeroDensity`: Equation (7) spurious `i` refutation.
- `Papers.arxiv_2501_14953.erratum_eq10_counterexample`,
  `Papers.arxiv_2501_14953.erratum_eq10_ne_coeff`: Equation (10) missing `\ln` counterexample.
- `Papers.arxiv_2501_14953.erratum_sec4_L306_ne_rate`,
  `Papers.arxiv_2501_14953.erratum_sec4_L306_unit_witness`: Section 4 line 306 omitted `-ln`
  counterexample.
- `Papers.arxiv_2501_14953.erratum_eq50_formula_at_half`,
  `Papers.arxiv_2501_14953.erratum_eq50_orderParam_not_differentiableAt_half`,
  `Papers.arxiv_2501_14953.erratum_eq50_refutation`: Equation (50) non-differentiability and
  `4 - π ≠ 2` refutation at `v = 1/2`.
- `Papers.arxiv_2501_14953.dyckCriticalCurve_sub_half_polar`,
  `Papers.arxiv_2501_14953.erratum_eq51_52_asymptotic`,
  `Papers.arxiv_2501_14953.erratum_eq52_density_ratio`,
  `Papers.arxiv_2501_14953.erratum_eq51_refutation`,
  `Papers.arxiv_2501_14953.erratum_eq52_refutation`: Equations (51)--(52) asymptotic corrections
  and `¬ Tendsto` refutations.
- `Papers.arxiv_2501_14953.catalan_ge_two_pow`,
  `Papers.arxiv_2501_14953.asepNormPoly_one_one_ge_two_pow`,
  `Papers.arxiv_2501_14953.erratum_eq60_div_tendsto_atTop`,
  `Papers.arxiv_2501_14953.erratum_eq60_refutation`: Equation (60) missing `\ln` divergence and
  refutation.

## Source correspondence

- `arxiv-final.tex` (`arXiv:2501.14953v1`), Equation (6)
  (line 73), Equation (7) (`\label{density}`, line 81), Equation (9) (`\label{fn}`, line 117),
  Equation (10) (`\label{fnsaddle}`, line 122), Section 4 (line 306), Equation (35) (`\label{mus}`,
  line 324), Equation (50) (line 497), Equations (51)--(52) (`\label{vs}`,
  lines 511, 525, 527), Equation (60) (line 763), and Equation (61) (`\label{eq:fsdef}`,
  lines 770--780).
-/

public section

namespace Papers.arxiv_2501_14953

open scoped Topology NNReal
open Filter

/-! ### Erratum: Factor `(2π)⁻¹` vs `2π` in Equation (6) -/

/-- Explicit refutation of the `(2π)⁻¹` constant in Equation (6) (line 73): for any circle
`C(z₀, r)` (`r > 0`) avoiding the zeros and enclosing at least one zero of `polyFromZeros A zeros`,
the Gauss radial flux of `Φ(u) = Re(ln Z_S(u) / S)` equals `2π * q` (with enclosed charge fraction
`q > 0`), which is strictly unequal to `(2π)⁻¹ * q`. -/
theorem erratum_eq6_radialFlux_ne_inv_two_pi {S : ℕ} (hS : 1 ≤ S) {A : ℂ} (hA : A ≠ 0)
    {zeros : Fin S → ℂ} (hzeros0 : ∀ i : Fin S, zeros i ≠ 0) (z₀ : ℂ) {r : ℝ} (hr : 0 < r)
    (hcirc : ∀ i : Fin S, ‖zeros i - z₀‖ ≠ r) (henc : ∃ i : Fin S, ‖zeros i - z₀‖ < r) :
    let q : ℝ := ((Finset.univ.filter fun i : Fin S ↦ ‖zeros i - z₀‖ < r).card : ℝ) / (S : ℝ)
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      r * deriv (fun ρ : ℝ ↦
        electrostaticPotential
          (finiteThermoPotential (fun _ v ↦ polyFromZeros A zeros v) S)
          (z₀ + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) r) = 2 * Real.pi * q ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      r * deriv (fun ρ : ℝ ↦
        electrostaticPotential
          (finiteThermoPotential (fun _ v ↦ polyFromZeros A zeros v) S)
          (z₀ + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) r) ≠ (2 * Real.pi)⁻¹ * q := by
  intro q
  have hflux := electrostaticPotential_polyFromZeros_radialFlux hS hA hzeros0 z₀ hr hcirc
  have hflux_q :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * deriv (fun ρ : ℝ ↦
          electrostaticPotential
            (finiteThermoPotential (fun _ v ↦ polyFromZeros A zeros v) S)
            (z₀ + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) r) = 2 * Real.pi * q := by
    simpa [q, mul_div_assoc] using hflux
  refine ⟨hflux_q, fun heq ↦ ?_⟩
  rw [hflux_q] at heq
  obtain ⟨i₀, hi₀⟩ := henc
  have hcard_pos : 0 < (Finset.univ.filter fun i : Fin S ↦ ‖zeros i - z₀‖ < r).card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hcard_pos) (Nat.cast_pos.mpr hS)
  have h2pi_eq : 2 * Real.pi = (2 * Real.pi)⁻¹ := mul_right_cancel₀ hq_pos.ne' heq
  have hpi_gt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hinv_lt : (2 * Real.pi)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpi_gt
  linarith

/-- Concrete witness for Equation (6): for `S = 1`, `A = 1`, `zeros _ = 1`, `z₀ = 1`, and
`r = 1 / 2`, the Gauss radial flux equals `2π`, whereas `(2π)⁻¹` is strictly smaller. -/
theorem erratum_eq6_radialFlux_witness :
    let zeros : Fin 1 → ℂ := fun _ ↦ 1
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 / 2 : ℝ) * deriv (fun ρ : ℝ ↦
        electrostaticPotential
          (finiteThermoPotential (fun _ v ↦ polyFromZeros 1 zeros v) 1)
          (1 + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (1 / 2)) = 2 * Real.pi ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 / 2 : ℝ) * deriv (fun ρ : ℝ ↦
        electrostaticPotential
          (finiteThermoPotential (fun _ v ↦ polyFromZeros 1 zeros v) 1)
          (1 + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (1 / 2)) ≠ (2 * Real.pi)⁻¹ := by
  intro zeros
  have h := erratum_eq6_radialFlux_ne_inv_two_pi (S := 1) le_rfl (A := 1) one_ne_zero
    (zeros := zeros) (fun _ ↦ one_ne_zero) (z₀ := 1) (r := 1 / 2) (by norm_num)
    (fun _ ↦ by simp [zeros]) ⟨0, by simp [zeros]⟩
  have hq : (Finset.univ.filter fun i : Fin 1 ↦ ‖zeros i - 1‖ < 1 / 2).card = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ ‖zeros i - 1‖ < 1 / 2) = Finset.univ := by
      ext i; simp [zeros]
    rw [hfilt]; rfl
  dsimp only at h
  simp only [hq, Nat.cast_one, div_one, mul_one] at h
  exact h

/-! ### Erratum: Spurious Factor of `i` in Equation (7) -/

/-- Dividing a nonzero real imaginary-part jump `ΔIm` by `2 * π * I` (as written in Equation (7))
yields a purely imaginary complex number with zero real part and imaginary part `-ΔIm / (2 * π)`.
This contradicts the real-valued line density `lineZeroDensityFromDeriv` and Equation (35). -/
theorem erratum_eq7_purely_imaginary {ΔIm : ℝ} (hΔ : ΔIm ≠ 0) :
    ((ΔIm : ℂ) / (2 * Real.pi * Complex.I)).re = 0 ∧
      ((ΔIm : ℂ) / (2 * Real.pi * Complex.I)).im = -ΔIm / (2 * Real.pi) ∧
      ((ΔIm : ℂ) / (2 * Real.pi * Complex.I)).im ≠ 0 := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hrew : (ΔIm : ℂ) / (2 * Real.pi * Complex.I) =
      ((-ΔIm / (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    rw [div_mul_eq_div_div, Complex.div_I, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hrew]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_self]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, ne_eq, div_eq_zero_iff, neg_eq_zero, hΔ, false_or]
    exact mul_ne_zero two_ne_zero Real.pi_ne_zero

/-- Concrete witness for Equation (7): for `ψPlus z = -I * z`, `ψMinus z = 0`, `γ s = s`, and
unit normal `n s = I`, the real line density `lineZeroDensityFromDeriv ψPlus ψMinus γ n s` equals
`(2 * π)⁻¹ > 0`, whereas dividing `(deriv ψPlus (γ s) - deriv ψMinus (γ s)).im` by `2 * π * I`
yields a purely imaginary number with real part `0`. -/
theorem erratum_eq7_concrete_jump (s : ℝ) :
    let ψPlus : ℂ → ℂ := fun z ↦ -Complex.I * z
    let ψMinus : ℂ → ℂ := fun _ ↦ 0
    let γ : ℝ → ℂ := fun t ↦ (t : ℂ)
    let n : ℝ → ℂ := fun _ ↦ Complex.I
    let ΔIm : ℝ := (deriv ψPlus (γ s) - deriv ψMinus (γ s)).im
    lineZeroDensityFromDeriv ψPlus ψMinus γ n s = (2 * Real.pi)⁻¹ ∧
      0 < lineZeroDensityFromDeriv ψPlus ψMinus γ n s ∧
      ((ΔIm : ℂ) / (2 * Real.pi * Complex.I)).re = 0 ∧
      ((ΔIm : ℂ) / (2 * Real.pi * Complex.I)).im ≠ 0 := by
  intro ψPlus ψMinus γ n ΔIm
  have hderivPlus : ∀ z : ℂ, deriv ψPlus z = -Complex.I := fun z ↦ by
    have h1 : HasDerivAt ψPlus (-Complex.I * 1) z :=
      (hasDerivAt_id z).const_mul (-Complex.I)
    have h2 : deriv ψPlus z = -Complex.I * 1 := h1.deriv
    simpa using h2
  have hderivMinus : ∀ z : ℂ, deriv ψMinus z = 0 := fun z ↦ by simp [ψMinus]
  have hderivGamma : deriv γ s = 1 := by
    simpa [γ] using (hasDerivAt_id s).ofReal_comp.deriv
  have hΔ : ΔIm = -1 := by simp [ΔIm, hderivPlus, hderivMinus]
  have hlim :
      Filter.Tendsto (fun δ : ℝ ↦
        ((deriv ψPlus (γ s + (δ : ℂ) * n s) -
          deriv ψMinus (γ s - (δ : ℂ) * n s)) * n s).re)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 : ℝ)) := by
    have hconst : ∀ δ : ℝ,
        ((deriv ψPlus (γ s + (δ : ℂ) * n s) -
          deriv ψMinus (γ s - (δ : ℂ) * n s)) * n s).re = 1 := fun δ ↦ by
      rw [hderivPlus, hderivMinus, sub_zero]
      simp [n]
    simp_rw [hconst]
    exact tendsto_const_nhds
  have hdens : lineZeroDensityFromDeriv ψPlus ψMinus γ n s = (2 * Real.pi)⁻¹ := by
    rw [lineZeroDensityFromDeriv_apply, hlim.limUnder_eq, hderivGamma, norm_one, mul_one, one_div]
  have hpos : 0 < lineZeroDensityFromDeriv ψPlus ψMinus γ n s := by
    rw [hdens]
    exact inv_pos.mpr (mul_pos two_pos Real.pi_pos)
  have himag := erratum_eq7_purely_imaginary (ΔIm := ΔIm) (by simp [hΔ])
  exact ⟨hdens, hpos, himag.1, himag.2.2⟩

/-- Explicit refutation of Equation (7): whenever `(deriv ψPlus (γ s) - deriv ψMinus (γ s)).im ≠ 0`,
the Equation (7) expression with `2 * π * I` in the denominator cannot equal the real-valued line
density `lineZeroDensityFromDeriv ψPlus ψMinus γ n s` consistent with Equation (35). -/
theorem erratum_eq7_ne_lineZeroDensity {ψPlus ψMinus : ℂ → ℂ} {γ n : ℝ → ℂ} {s : ℝ}
    (hΔ : (deriv ψPlus (γ s) - deriv ψMinus (γ s)).im ≠ 0) :
    ((deriv ψPlus (γ s) - deriv ψMinus (γ s)).im : ℂ) / (2 * Real.pi * Complex.I) ≠
      (lineZeroDensityFromDeriv ψPlus ψMinus γ n s : ℂ) := by
  intro heq
  have him := congrArg Complex.im heq
  rw [Complex.ofReal_im] at him
  exact (erratum_eq7_purely_imaginary hΔ).2.2 him

/-! ### Erratum 2: Missing `\ln` in Equation (10) -/

/-- Counterexample for Equation (10): for the constant analytic function
`f z = 1` at `n = 0` and any circle radius `ε > 0`, the literal Equation (10) integrand
`exp(ln f(z) - (0 + 1) * z) = exp(-z)` is entire and has circle integral `0`, whereas the
repaired integrand `exp(ln f(z) - (0 + 1) * ln z)` recovers `[z^0] f(z) = 1` as in
Equation (9). -/
theorem erratum_eq10_counterexample {ε : ℝ} (hε : 0 < ε) :
    let f : ℂ → ℂ := fun _ ↦ 1
    let p : FormalMultilinearSeries ℂ ℂ ℂ :=
      FormalMultilinearSeries.ofScalars ℂ fun n ↦ if n = 0 then 1 else 0
    HasFPowerSeriesOnBall f p 0 ⊤ ∧
      p 0 (fun _ ↦ 1) = 1 ∧
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, ε),
          Complex.exp (Complex.log (f z) - ((0 + 1 : ℕ) : ℂ) * z)) = 0 ∧
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, ε),
          Complex.exp (Complex.log (f z) - ((0 + 1 : ℕ) : ℂ) * Complex.log z)) = 1 := by
  intro f p
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_forall_image_add_eq_zero 1 fun n ↦ ?_
    ext
    simp [p]
  have hfps : HasFPowerSeriesOnBall f p 0 ⊤ := by
    refine ⟨le_of_eq hrad.symm, WithTop.top_pos, fun {y} _ ↦ ?_⟩
    have h0 : p 0 (fun _ ↦ y) = f (0 + y) := by
      rw [FormalMultilinearSeries.ofScalars_apply_eq]
      simp [f]
    rw [← h0]
    refine hasSum_single 0 fun n hn ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp [hn]
  have hp0 : p 0 (fun _ ↦ 1) = 1 := by
    rw [FormalMultilinearSeries.ofScalars_apply_eq]; simp
  have hzero :
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, ε),
          Complex.exp (Complex.log (f z) - ((0 + 1 : ℕ) : ℂ) * z)) = 0 := by
    have hsimp : (fun z : ℂ ↦ Complex.exp (Complex.log (f z) - ((0 + 1 : ℕ) : ℂ) * z)) =
        fun z : ℂ ↦ Complex.exp (-z) := by
      ext z; simp [f]
    have hdiff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (-z)) :=
      Complex.differentiable_exp.comp differentiable_neg
    rw [hsimp, hdiff.diffContOnCl.circleIntegral_eq_zero hε.le, mul_zero]
  have hone :
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, ε),
          Complex.exp (Complex.log (f z) - ((0 + 1 : ℕ) : ℂ) * Complex.log z)) = 1 := by
    let ε₀ : ℝ≥0 := ⟨ε, hε.le⟩
    have hε₀ : 0 < ε₀ := hε
    have hc := cauchy_coeff_extraction_exp_log (g := f) (p := p) (r := ⊤) (ε := ε₀)
      hε₀ ENNReal.coe_lt_top hfps (fun _ _ ↦ one_ne_zero) 0
    have hεeq : (ε₀ : ℝ) = ε := rfl
    have hcast : ((0 + 1 : ℕ) : ℂ) = ((0 : ℕ) + 1 : ℂ) := by norm_num
    rw [hp0, hεeq, ← hcast] at hc
    exact hc
  exact ⟨hfps, hp0, hzero, hone⟩

/-- Explicit refutation of Equation (10): for `f z = 1` at `n = 0` and any `ε > 0`, the literal
Equation (10) contour integral without `\ln z` does not equal the repaired Equation (10) contour
integral. -/
theorem erratum_eq10_ne_coeff {ε : ℝ} (hε : 0 < ε) :
    let f : ℂ → ℂ := fun _ ↦ 1
    (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, ε), Complex.exp (Complex.log (f z) - ((0 + 1 : ℕ) : ℂ) * z)) ≠
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, ε),
          Complex.exp (Complex.log (f z) - ((0 + 1 : ℕ) : ℂ) * Complex.log z)) := by
  intro f heq
  obtain ⟨_, _, h0, h1⟩ := erratum_eq10_counterexample hε
  change (2 * Real.pi * Complex.I)⁻¹ *
      (∮ z in C(0, ε), Complex.exp (Complex.log (f z) - ((0 + 1 : ℕ) : ℂ) * z)) =
    (2 * Real.pi * Complex.I)⁻¹ *
      (∮ z in C(0, ε),
        Complex.exp (Complex.log (f z) - ((0 + 1 : ℕ) : ℂ) * Complex.log z)) at heq
  rw [h0, h1] at heq
  exact zero_ne_one heq

/-! ### Erratum: Omitted `-ln` in Section 4 Asymptotic (Line 306) -/

/-- Explicit refutation of the Section 4 prose formula (line 306) writing
`exp(S * (z₀(u) + o(1)))` instead of `exp(S * (-ln z₀(u) + o(1)))`: under the hypotheses of
`ramThermoPotential_tendsto_outside`, the logarithmic thermodynamic limit is `-ln ‖z₀‖`, which
contradicts convergence to `Re z₀` whenever `-ln ‖z₀‖ ≠ Re z₀`. -/
theorem erratum_sec4_L306_ne_rate {w : ℕ → ℂ} {R : ℝ≥0} (hR : 0 < R)
    (hw : Summable (fun s : ℕ ↦ ‖w (s + 1)‖ * (R : ℝ) ^ (s + 1))) {u z₀ : ℂ} (hu : u ≠ 0)
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R) (hzero : 1 - u * boxGeneratingFun w z₀ = 0)
    (hderiv : deriv (fun z : ℂ ↦ 1 - u * boxGeneratingFun w z) z₀ ≠ 0)
    (huniq : ∀ z ∈ Metric.ball (0 : ℂ) R, 1 - u * boxGeneratingFun w z = 0 → z = z₀)
    (hne : -Real.log ‖z₀‖ ≠ z₀.re) :
    ¬ Tendsto (fun S : ℕ ↦ (finiteThermoPotential (fixedParticlePartition w) S u).re)
      atTop (nhds z₀.re) := by
  intro hbad
  have hlim := (ramThermoPotential_tendsto_outside hR hw hu hz₀ hzero hderiv huniq).2.2.2
  exact hne (tendsto_nhds_unique hlim hbad)

/-- Concrete unit-weight witness for Section 4 line 306 (`w(s) = 1` for `s ≥ 1`, `u = 1`,
`z₀ = 1/2`): `Z_S(1) = 2^{S - 1}` for all `S ≥ 1`, so `Re(ln Z_S(1) / S) → ln 2` (`= -ln(1/2)`),
refuting convergence to `Re z₀ = 1 / 2`. -/
theorem erratum_sec4_L306_unit_witness :
    let w : ℕ → ℂ := fun s ↦ if s = 0 then 0 else 1
    (∀ S : ℕ, 1 ≤ S → fixedParticlePartition w S 1 = (2 : ℂ) ^ (S - 1)) ∧
      Tendsto (fun S : ℕ ↦ (finiteThermoPotential (fixedParticlePartition w) S 1).re)
        atTop (nhds (Real.log 2)) ∧
      ¬ Tendsto (fun S : ℕ ↦ (finiteThermoPotential (fixedParticlePartition w) S 1).re)
        atTop (nhds (1 / 2 : ℝ)) := by
  intro w
  have hZ : ∀ S : ℕ, 1 ≤ S → fixedParticlePartition w S 1 = (2 : ℂ) ^ (S - 1) := fun S hS ↦ by
    rw [fixedParticlePartition_def]
    have hsum : ∑ N ∈ Finset.Icc 1 S, canonicalPartition w S N * (1 : ℂ) ^ N =
        ∑ k ∈ Finset.range S, (((S - 1).choose k : ℕ) : ℂ) := by
      refine Finset.sum_nbij' (fun N ↦ N - 1) (fun k ↦ k + 1)
        (fun _ hN ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hN ⊢; omega)
        (fun _ hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
        (fun _ hN ↦ by simp only [Finset.mem_Icc] at hN; omega)
        (fun _ _ ↦ by omega) fun N hN ↦ by
          obtain ⟨hN1, hNS⟩ := Finset.mem_Icc.mp hN
          rw [one_pow, mul_one, canonicalPartition_unit_eq_choose hN1 hNS]
    have hsum2 : ∑ k ∈ Finset.range S, (S - 1).choose k = 2 ^ (S - 1) := by
      nth_rw 1 [show S = (S - 1) + 1 by omega]
      exact Nat.sum_range_choose (S - 1)
    rw [hsum, ← Nat.cast_sum, hsum2, Nat.cast_pow, Nat.cast_ofNat]
  have hlim : Tendsto (fun S : ℕ ↦ (finiteThermoPotential (fixedParticlePartition w) S 1).re)
      atTop (nhds (Real.log 2)) := by
    have hlin : Tendsto (fun S : ℕ ↦ ((S : ℝ) - 1) / (S : ℝ) * Real.log 2)
        atTop (nhds (1 * Real.log 2)) := by
      have h1 : Tendsto (fun S : ℕ ↦ (1 : ℝ) - 1 / (S : ℝ)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      have h1' : Tendsto (fun S : ℕ ↦ ((S : ℝ) - 1) / (S : ℝ)) atTop (nhds 1) :=
        h1.congr' ((eventually_ge_atTop 1).mono fun S hS ↦ by
          have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hS0])
      exact h1'.mul_const (Real.log 2)
    rw [one_mul] at hlin
    refine hlin.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with S hS
    have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [finiteThermoPotential_apply, hZ S hS, show (S : ℂ) = ((S : ℝ) : ℂ) by rfl,
      Complex.div_ofReal_re, Complex.log_re,
      show (2 : ℂ) ^ (S - 1) = (((2 : ℝ) ^ (S - 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.log_pow, Nat.cast_sub hS, Nat.cast_one]
    ring
  have hne : Real.log 2 ≠ (1 / 2 : ℝ) := by
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [hsq]; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog_gt : (1 / 2 : ℝ) < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_half
    exact hlog_gt.ne'
  exact ⟨hZ, hlim, fun hbad ↦ hne (tendsto_nhds_unique hlim hbad)⟩

/-! ### Erratum: Boundary Formula and Non-Differentiability in Equation (50) -/

/-- At `v = 1 / 2`, the subcritical formula `v / (-1 + v)^2` written in Equation (50) evaluates
to `2`, whereas the true critical susceptibility `dyckSusceptibility (1 / 2) = 4 - π` satisfies
`4 - π ≠ 2`. -/
theorem erratum_eq50_formula_at_half :
    (1 / 2 : ℝ) / (-1 + 1 / 2) ^ 2 = 2 ∧
      dyckSusceptibility (1 / 2) = 4 - Real.pi ∧
      (4 - Real.pi : ℝ) ≠ 2 := by
  refine ⟨by norm_num, dyckSusceptibility_at_half, ?_⟩
  linarith [Real.pi_gt_three]

/-- Non-differentiability of `dyckOrderParam` at `v = 1 / 2`: the left derivative at `1 / 2` is
`-4` while the right derivative is `0` (refuting `-v m'(v)` at `v = 1 / 2` in Eq. (50)). -/
theorem erratum_eq50_orderParam_not_differentiableAt_half :
    ¬ DifferentiableAt ℝ dyckOrderParam (1 / 2) := by
  intro hdiff
  have hd := hdiff.hasDerivAt
  have hleft_ev : dyckOrderParam =ᶠ[𝓝[≤] (1 / 2 : ℝ)]
      fun v : ℝ ↦ (1 - 2 * v) / (1 - v) := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [dyckOrderParam_def, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hv) h]
  have hleft_d : HasDerivAt (fun v : ℝ ↦ (1 - 2 * v) / (1 - v)) (-4) (1 / 2) := by
    have h := ((hasDerivAt_const (1 / 2 : ℝ) 1).sub
      ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2)).div
      ((hasDerivAt_const (1 / 2 : ℝ) 1).sub (hasDerivAt_id (1 / 2 : ℝ))) (by norm_num)
    convert h using 1
    · ext v; simp
    · norm_num
  have hm_half : dyckOrderParam (1 / 2) = (1 - 2 * (1 / 2 : ℝ)) / (1 - 1 / 2) := by
    rw [dyckOrderParam_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  have hval_left : deriv dyckOrderParam (1 / 2) = -4 :=
    UniqueDiffWithinAt.eq_deriv (Set.Iic (1 / 2)) (uniqueDiffWithinAt_Iic (1 / 2))
      (hd.hasDerivWithinAt.congr_of_eventuallyEq hleft_ev.symm hm_half.symm)
      hleft_d.hasDerivWithinAt
  have hright_ev : dyckOrderParam =ᶠ[𝓝[≥] (1 / 2 : ℝ)] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [Set.mem_Ici] at hv
    rcases eq_or_lt_of_le hv with rfl | hgt
    · rw [dyckOrderParam_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; norm_num
    · rw [dyckOrderParam_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
  have hm_zero : dyckOrderParam (1 / 2) = 0 := dyckOrderParam_continuousAt_half.2
  have hval_right : deriv dyckOrderParam (1 / 2) = 0 :=
    UniqueDiffWithinAt.eq_deriv (Set.Ici (1 / 2)) (uniqueDiffWithinAt_Ici (1 / 2))
      (hd.hasDerivWithinAt.congr_of_eventuallyEq hright_ev.symm hm_zero.symm)
      (hasDerivWithinAt_const (1 / 2) (Set.Ici (1 / 2)) 0)
  linarith

/-- Explicit refutation of Equation (50) at `v = 1 / 2`: the scaled variance
`(⟨N^2⟩_{S,1/2} - ⟨N⟩_{S,1/2}^2) / S` converges to `4 - π` rather than
`(1/2) / (-1 + 1/2)^2 = 2`. -/
theorem erratum_eq50_refutation :
    ¬ Tendsto (fun S : ℕ ↦
        (dyckMeanSqExcursions S (1 / 2) - dyckMeanExcursions S (1 / 2) ^ 2) / (S : ℝ))
      atTop (nhds ((1 / 2 : ℝ) / (-1 + 1 / 2) ^ 2)) := by
  intro hbad
  have hne := erratum_eq50_formula_at_half.2.2
  rw [erratum_eq50_formula_at_half.1] at hbad
  exact hne (tendsto_nhds_unique dyckVariance_tendsto_half hbad)

/-! ### Erratum 3: Missing Factor of `1 / 2` in Equations (51)--(52) -/

/-- Trigonometric polar factorization of `1 - exp(I * s)` for `s : ℝ`. -/
private lemma one_sub_exp_I_mul_polar (s : ℝ) :
    1 - Complex.exp (Complex.I * (s : ℂ)) =
      ((2 * Real.sin (s / 2) : ℝ) : ℂ) *
        Complex.exp (((s / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  have hcexp1 : Complex.exp ((s : ℂ) * Complex.I) =
      ((Real.cos s : ℝ) : ℂ) + ((Real.sin s : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hcexp2 : Complex.exp (((s / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      ((Real.cos (s / 2 - Real.pi / 2) : ℝ) : ℂ) +
        ((Real.sin (s / 2 - Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hcos : Real.cos (s / 2 - Real.pi / 2) = Real.sin (s / 2) := by
    rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub]
  have hsin : Real.sin (s / 2 - Real.pi / 2) = -Real.cos (s / 2) := by
    rw [← neg_neg (s / 2 - Real.pi / 2), Real.sin_neg, neg_sub, Real.sin_pi_div_two_sub]
  have h1c : 1 - Real.cos s = 2 * Real.sin (s / 2) ^ 2 := by
    have := Real.cos_two_mul (s / 2)
    have h2 : 2 * (s / 2) = s := by ring
    rw [h2] at this
    have hsq := Real.sin_sq_add_cos_sq (s / 2)
    linarith
  have hs2 : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
    have := Real.sin_two_mul (s / 2)
    have h2 : 2 * (s / 2) = s := by ring
    rwa [h2] at this
  rw [mul_comm Complex.I (s : ℂ), hcexp1, hcexp2, hcos, hsin]
  calc
    1 - (((Real.cos s : ℝ) : ℂ) + ((Real.sin s : ℝ) : ℂ) * Complex.I)
        = (((1 - Real.cos s : ℝ) : ℂ) - ((Real.sin s : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
    _ = (((2 * Real.sin (s / 2) ^ 2 : ℝ) : ℂ) -
          ((2 * Real.sin (s / 2) * Real.cos (s / 2) : ℝ) : ℂ) * Complex.I) := by
          rw [h1c, hs2]
    _ = ((2 * Real.sin (s / 2) : ℝ) : ℂ) *
          (((Real.sin (s / 2) : ℝ) : ℂ) + ((-Real.cos (s / 2) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring

/-- Principal argument and norm of `1 - exp(I * s)` for `s ∈ (0, π)`. -/
private lemma norm_and_arg_one_sub_exp_I_mul {s : ℝ} (hs0 : 0 < s) (hspi : s < Real.pi) :
    ‖1 - Complex.exp (Complex.I * (s : ℂ))‖ = 2 * Real.sin (s / 2) ∧
      Complex.arg (1 - Complex.exp (Complex.I * (s : ℂ))) = s / 2 - Real.pi / 2 := by
  have hsin_pos : 0 < 2 * Real.sin (s / 2) := by
    have : 0 < Real.sin (s / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  have hpol := one_sub_exp_I_mul_polar s
  have hnorm : ‖1 - Complex.exp (Complex.I * (s : ℂ))‖ = 2 * Real.sin (s / 2) := by
    rw [hpol, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsin_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have harg : Complex.arg (1 - Complex.exp (Complex.I * (s : ℂ))) = s / 2 - Real.pi / 2 := by
    rw [hpol, Complex.arg_real_mul _ hsin_pos, Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith [Real.pi_pos]
  exact ⟨hnorm, harg⟩

/-- Exact polar formula for `dyckCriticalCurve s - 1 / 2` on `(0, π)` (repaired Eq. (51)). -/
theorem dyckCriticalCurve_sub_half_polar {s : ℝ} (hs0 : 0 < s) (hspi : s < Real.pi) :
    dyckCriticalCurve s - 1 / 2 =
      ((1 / 2 : ℂ) * (Real.sqrt (2 * Real.sin (s / 2)) : ℂ)) *
        Complex.exp (Complex.I * ((s / 4 + 3 * Real.pi / 4 : ℝ) : ℂ)) := by
  rw [dyckCriticalCurve_apply, dyckExcursionGenFun_apply]
  have hfour : 4 * (Complex.exp (Complex.I * (s : ℂ)) / 4) =
      Complex.exp (Complex.I * (s : ℂ)) := by ring
  rw [hfour]
  set w : ℂ := 1 - Complex.exp (Complex.I * (s : ℂ))
  obtain ⟨hnorm, harg⟩ := norm_and_arg_one_sub_exp_I_mul hs0 hspi
  change ‖w‖ = 2 * Real.sin (s / 2) at hnorm
  change w.arg = s / 2 - Real.pi / 2 at harg
  have hsin_pos : 0 < 2 * Real.sin (s / 2) := by
    have : 0 < Real.sin (s / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    linarith
  have hcpow : w ^ ((1 / 2 : ℝ) : ℂ) =
      (Real.sqrt (2 * Real.sin (s / 2)) : ℂ) *
        Complex.exp (((s / 4 - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hw_ne]
    have hlog : Complex.log w =
        (Real.log (2 * Real.sin (s / 2)) : ℂ) +
          ((s / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.log_re, hnorm]
      · simp [Complex.log_im, harg]
    have hmul : Complex.log w * ((1 / 2 : ℝ) : ℂ) =
        ((Real.log (2 * Real.sin (s / 2)) / 2 : ℝ) : ℂ) +
          ((s / 4 - Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      rw [hlog]
      push_cast
      ring
    rw [hmul, Complex.exp_add, ← Complex.ofReal_exp, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hsin_pos]
    congr 3
    ring
  have hneg_exp : -Complex.exp (((s / 4 - Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((s / 4 + 3 * Real.pi / 4 : ℝ) : ℂ)) := by
    have hpi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
    calc
      -Complex.exp (((s / 4 - Real.pi / 4 : ℝ) : ℂ) * Complex.I)
          = Complex.exp ((Real.pi : ℂ) * Complex.I) *
              Complex.exp (((s / 4 - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
            rw [hpi]; ring
      _ = Complex.exp (Complex.I * ((s / 4 + 3 * Real.pi / 4 : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
  calc
    (1 - w ^ ((1 / 2 : ℝ) : ℂ)) / 2 - 1 / 2
        = -(1 / 2 : ℂ) * w ^ ((1 / 2 : ℝ) : ℂ) := by ring
    _ = (1 / 2 : ℂ) * (Real.sqrt (2 * Real.sin (s / 2)) : ℂ) *
          (-Complex.exp (((s / 4 - Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by
          rw [hcpow]; ring
    _ = ((1 / 2 : ℂ) * (Real.sqrt (2 * Real.sin (s / 2)) : ℂ)) *
          Complex.exp (Complex.I * ((s / 4 + 3 * Real.pi / 4 : ℝ) : ℂ)) := by
          rw [hneg_exp]

/-- Sharp small-`s` asymptotic for Equations (51)--(52) as `s → 0⁺`:
`(dyckCriticalCurve s - 1 / 2) / Real.sqrt s → (1 / 2) * exp(I * 3π/4)` and
`‖dyckCriticalCurve s - 1 / 2‖ / Real.sqrt s → 1 / 2`, correcting the missing factor `1 / 2` in
Equation (51) (`Δv = e^{i 3π/4} √s + o(√s)`) and the resulting `|Δv|/π` coefficient in
Equation (52). -/
theorem erratum_eq51_52_asymptotic :
    Tendsto (fun s : ℝ ↦ (dyckCriticalCurve s - 1 / 2) / (Real.sqrt s : ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℂ) * Complex.exp (Complex.I * (3 * Real.pi / 4)))) ∧
    Tendsto (fun s : ℝ ↦ ‖dyckCriticalCurve s - 1 / 2‖ / Real.sqrt s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
  have hlim1 := dyckCriticalCurve_impact_asymptotic
  have hnorm_lim : Tendsto (fun s : ℝ ↦ ‖(dyckCriticalCurve s - 1 / 2) / (Real.sqrt s : ℂ)‖)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ‖(1 / 2 : ℂ) * Complex.exp (Complex.I * (3 * Real.pi / 4))‖) :=
    (continuous_norm.tendsto _).comp hlim1
  have htarget_norm : ‖(1 / 2 : ℂ) * Complex.exp (Complex.I * (3 * Real.pi / 4))‖ = 1 / 2 := by
    have hrew : Complex.I * (3 * Real.pi / 4) =
        ((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, hrew, Complex.norm_exp_ofReal_mul_I, mul_one]
    norm_num
  rw [htarget_norm] at hnorm_lim
  have hlim2 : Tendsto (fun s : ℝ ↦ ‖dyckCriticalCurve s - 1 / 2‖ / Real.sqrt s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
    refine hnorm_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_Ioi] at hs
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s)]
  exact ⟨hlim1, hlim2⟩

/-- Comparison of the true distance-parametrized zero density `4 * |Δv| / π` against the
erroneous formula `|Δv| / π` in Equation (52): since `|Δv| ~ (1/2) √s`, the cumulative density
ratio `(s / (2π)) / (|Δv|^2 / (2π)) = s / |Δv|^2` approaches `4` as `s → 0⁺`, confirming that
Equation (52) underestimates the zero density by a factor of `4`. -/
theorem erratum_eq52_density_ratio :
    Tendsto (fun s : ℝ ↦ (s / (2 * Real.pi)) / (‖dyckCriticalCurve s - 1 / 2‖ ^ 2 / (2 * Real.pi)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 4) := by
  have hnorm := erratum_eq51_52_asymptotic.2
  have hsq : Tendsto (fun s : ℝ ↦ (‖dyckCriticalCurve s - 1 / 2‖ / Real.sqrt s) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2 : ℝ) ^ 2)) :=
    hnorm.pow 2
  have hinv : Tendsto (fun s : ℝ ↦ ((‖dyckCriticalCurve s - 1 / 2‖ / Real.sqrt s) ^ 2)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((1 / 2 : ℝ) ^ 2)⁻¹)) :=
    hsq.inv₀ (by norm_num)
  have hfour : (((1 / 2 : ℝ) ^ 2)⁻¹) = 4 := by norm_num
  rw [hfour] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Set.mem_Ioi] at hs
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  rw [div_pow, hsq_s, inv_div]
  field_simp

/-- Explicit refutation of Equation (51): `(dyckCriticalCurve s - 1/2) / √s` does
not tend to `exp(i 3π/4)` as `s → 0⁺`, since its actual limit `(1/2) exp(i 3π/4)` has norm
`1/2 ≠ 1`. -/
theorem erratum_eq51_refutation :
    ¬ Tendsto (fun s : ℝ ↦ (dyckCriticalCurve s - 1 / 2) / (Real.sqrt s : ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Complex.exp (Complex.I * (3 * Real.pi / 4)))) := by
  intro hbad
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have heq := tendsto_nhds_unique dyckCriticalCurve_impact_asymptotic hbad
  have hnorm := congrArg norm heq
  have hrew : Complex.I * (3 * Real.pi / 4) =
      ((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, hrew, Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
  norm_num at hnorm

/-- Explicit refutation of Equation (52): `dyckCurveZeroDensity s / |Δv|` does
not tend to `1 / π` as `s → 0⁺`, since its actual limit is `4 / π ≠ 1 / π`. -/
theorem erratum_eq52_refutation :
    ¬ Tendsto (fun s : ℝ ↦ dyckCurveZeroDensity s / ‖dyckCriticalCurve s - 1 / 2‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.pi)) := by
  intro hbad
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have heq := tendsto_nhds_unique dyckCriticalCurve_density_ratio_limit hbad
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h41 : (4 : ℝ) = 1 := by
    calc
      (4 : ℝ) = (4 / Real.pi) * Real.pi := by field_simp [hpi]
      _ = (1 / Real.pi) * Real.pi := by rw [heq]
      _ = 1 := by field_simp [hpi]
  norm_num at h41

/-! ### Erratum 4: Missing `\ln` in Equation (60) -/

/-- Exponential lower bound `2 ^ (k - 1) ≤ catalan k` for all `k ≥ 1`. -/
theorem catalan_ge_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 ^ (k - 1) ≤ catalan k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_pos m
      have ih' := ih hm
      have hrec : (m + 3) * catalan (m + 2) = 2 * (2 * (m + 1) + 1) * catalan (m + 1) := by
        have hmul :
            (m + 2) * ((m + 3) * catalan (m + 2)) =
              (m + 2) * (2 * (2 * (m + 1) + 1) * catalan (m + 1)) := by
          calc
            (m + 2) * ((m + 3) * catalan (m + 2))
                = (m + 2) * Nat.centralBinom (m + 2) := by
                  rw [succ_mul_catalan_eq_centralBinom (m + 2)]
            _ = 2 * (2 * (m + 1) + 1) * Nat.centralBinom (m + 1) :=
                  Nat.succ_mul_centralBinom_succ (m + 1)
            _ = 2 * (2 * (m + 1) + 1) * ((m + 2) * catalan (m + 1)) := by
                  rw [succ_mul_catalan_eq_centralBinom (m + 1)]
            _ = (m + 2) * (2 * (2 * (m + 1) + 1) * catalan (m + 1)) := by ring
        exact Nat.mul_left_cancel (Nat.succ_pos (m + 1)) hmul
      have hdouble : 2 * catalan (m + 1) ≤ catalan (m + 2) := by
        refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos (m + 2))
        rw [hrec]
        have hcoef : 2 * (m + 3) ≤ 2 * (2 * (m + 1) + 1) := by omega
        calc
          (m + 3) * (2 * catalan (m + 1))
              = 2 * (m + 3) * catalan (m + 1) := by ring
          _ ≤ 2 * (2 * (m + 1) + 1) * catalan (m + 1) := Nat.mul_le_mul_right _ hcoef
      calc
        2 ^ (m + 1 + 1 - 1) = 2 * 2 ^ (m + 1 - 1) := by
          rw [show m + 1 + 1 - 1 = (m + 1 - 1) + 1 by omega, pow_succ']
        _ ≤ 2 * catalan (m + 1) := Nat.mul_le_mul_left 2 ih'
        _ ≤ catalan (m + 2) := hdouble

/-- Exponential lower bound `(2 : ℝ) ^ (N - 1) ≤ (asepNormPoly N 1 1).re` for `N ≥ 2` at the
maximal-current point `(α, β) = (1, 1)`. -/
theorem asepNormPoly_one_one_ge_two_pow {N : ℕ} (hN : 2 ≤ N) :
    (2 : ℝ) ^ (N - 1) ≤ (asepNormPoly N 1 1).re := by
  have hre : (asepNormPoly N 1 1).re =
      ∑ p ∈ Finset.Icc 1 N, (ballotTriangle N p : ℝ) * ((p : ℝ) + 1) := by
    rw [asepNormPoly_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsum : (∑ k ∈ Finset.range (p + 1), (1 : ℂ)⁻¹ ^ k * (1 : ℂ)⁻¹ ^ (p - k)) =
        (((p : ℝ) + 1 : ℝ) : ℂ) := by
      simp only [inv_one, one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h1mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hterm : (ballotTriangle N 1 : ℝ) * ((1 : ℝ) + 1) ≤ (asepNormPoly N 1 1).re := by
    rw [hre]
    have hle := Finset.single_le_sum (f := fun p ↦ (ballotTriangle N p : ℝ) * ((p : ℝ) + 1))
      (fun p _ ↦ by positivity) h1mem
    simpa using hle
  have hcat : ballotTriangle N 1 = catalan (N - 1) := by
    have hN1 : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hN1]
    exact ballotTriangle_one_eq_catalan (N - 1)
  have hpow : (2 : ℝ) ^ (N - 2) ≤ (catalan (N - 1) : ℝ) := by
    have hnat := catalan_ge_two_pow (show 1 ≤ N - 1 by omega)
    rw [show N - 1 - 1 = N - 2 by omega] at hnat
    exact_mod_cast hnat
  calc
    (2 : ℝ) ^ (N - 1) = (2 : ℝ) ^ (N - 2) * 2 := by
      rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]
    _ ≤ (catalan (N - 1) : ℝ) * 2 := by linarith
    _ = (ballotTriangle N 1 : ℝ) * ((1 : ℝ) + 1) := by rw [hcat]; ring
    _ ≤ (asepNormPoly N 1 1).re := hterm

private lemma nat_sq_le_two_pow : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | n + 5, _ => by
    have ih := nat_sq_le_two_pow (n + 4) (by omega)
    have hpow : 2 ^ (n + 5) = 2 * 2 ^ (n + 4) := by ring
    nlinarith

/-- Divergence of the literal Equation (60) expression `Z_N(1, 1) / N → +∞` as `N → ∞`, due to
the omitted logarithm in `lim_{N → ∞} (ln Z_N(α, β)) / N`. -/
theorem erratum_eq60_div_tendsto_atTop :
    Tendsto (fun N : ℕ ↦ (asepNormPoly N 1 1).re / (N : ℝ)) atTop atTop := by
  have hlin : Tendsto (fun N : ℕ ↦ (N : ℝ) / 4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 5] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsq : (N - 1) ^ 2 ≤ 2 ^ (N - 1) := nat_sq_le_two_pow (N - 1) (by omega)
  have hbound : N ^ 2 ≤ 4 * 2 ^ (N - 1) := by
    have h2 : N ≤ 2 * (N - 1) := by omega
    calc
      N ^ 2 ≤ (2 * (N - 1)) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 4 * (N - 1) ^ 2 := by ring
      _ ≤ 4 * 2 ^ (N - 1) := Nat.mul_le_mul_left 4 hsq
  have hboundR : (N : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ (N - 1) := by exact_mod_cast hbound
  have hasep : (2 : ℝ) ^ (N - 1) ≤ (asepNormPoly N 1 1).re :=
    asepNormPoly_one_one_ge_two_pow (by omega)
  rw [div_le_div_iff₀ (by norm_num) hNpos]
  nlinarith

/-- Explicit refutation of Equation (60) (line 763): at `(α, β) = (1, 1)` in the maximal-current
phase (where Equation (61) gives `asepFreeEnergy 1 1 = Real.log 4`), the un-logarithmized ratio
`Z_N(1, 1) / N` does not converge to `asepFreeEnergy 1 1`. -/
theorem erratum_eq60_refutation :
    ¬ Tendsto (fun N : ℕ ↦ (asepNormPoly N 1 1).re / (N : ℝ)) atTop
      (nhds (asepFreeEnergy 1 1)) := by
  intro hconv
  have h1 := (tendsto_atTop.mp erratum_eq60_div_tendsto_atTop) (asepFreeEnergy 1 1 + 1)
  have h2 := hconv (Iio_mem_nhds (lt_add_one (asepFreeEnergy 1 1)))
  obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
  exact not_lt_of_ge hN1 hN2

end Papers.arxiv_2501_14953
