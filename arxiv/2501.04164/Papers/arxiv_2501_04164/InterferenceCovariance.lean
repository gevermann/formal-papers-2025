module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Kaijun
   Cao, Chao Xu, Harald Haas, Lajos Hanzo, "Holographic Metasurface-Based Beamforming for
   Multi-Altitude LEO Satellite Networks", arXiv:2501.04164 (v1),
   https://arxiv.org/abs/2501.04164v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2501_04164.ConstellationDistribution
public import Papers.arxiv_2501_04164.HolographicBeamforming
public import Papers.arxiv_2501_04164.SystemModel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interfering Satellite Channel Covariance Matrix and Closed-Form Path-Loss Integrals

This module formalizes Theorem 3 (`\label{Theorem_3}`, equations–) and Appendix C
(`\label{Appendix_C}`, equations–) of
`arXiv:2501.04164v1`, together with a joint non-vacuity witness on the simulation parameters of
Table I.

## Main declarations
- `Papers.arxiv_2501_04164.hadamardIdentity`,
  `Papers.arxiv_2501_04164.hadamardIdentity_posSemidef`,
  `Papers.arxiv_2501_04164.conjTranspose_mul_self_hadamardIdentity_posSemidef`: the matrix
  $\mathbf{M} + \mathbf{M} \odot \mathbf{I}$ and preservation of positive semidefiniteness.
- `Papers.arxiv_2501_04164.integral_lorentzianWeight`,
  `Papers.arxiv_2501_04164.integral_lorentzianWeight_mul_conj`,
  `Papers.arxiv_2501_04164.integral_lorentzianWeight_mul_conj_offDiag`,
  `Papers.arxiv_2501_04164.expectedDiagLorentzianConj_eq_quarter_hadamardIdentity`: uniform-phase
  moments of Lorentzian metasurface weights and the Hadamard-identity reduction of.
- `Papers.arxiv_2501_04164.NetworkGeometry.condInterferingPathLoss`,
  `Papers.arxiv_2501_04164.NetworkGeometry.pathLossAntideriv₁`,
  `Papers.arxiv_2501_04164.NetworkGeometry.pathLossAntideriv₂`,
  `Papers.arxiv_2501_04164.NetworkGeometry.pathLossAntideriv₃`,
  `Papers.arxiv_2501_04164.NetworkGeometry.pathLossAntideriv₄`,
  `Papers.arxiv_2501_04164.NetworkGeometry.condInterferingPathLoss_eq_closedForm`,
  `Papers.arxiv_2501_04164.NetworkGeometry.condInterferingPathLoss_pos`: conditional expected
  path loss $\mathcal{L}(d_0)$, piecewise closed-form antiderivatives
  (`Beamforming_Design_20`–`27`), exact fundamental-theorem-of-calculus evaluation, and strict
  positivity.
- `Papers.arxiv_2501_04164.avgVisibleInterferers`,
  `Papers.arxiv_2501_04164.interferingChannelCovMatrix`,
  `Papers.arxiv_2501_04164.theorem_3_interfering_covariance_eq`,
  `Papers.arxiv_2501_04164.interferingChannelCovMatrix_posSemidef`,
  `Papers.arxiv_2501_04164.tableOne_nonvacuity_witness`: closed-form interfering baseband
  channel covariance matrix $\mathbf{R}_{\mathrm{I}}'$ (`Beamforming_Design_19`), positive
  semidefiniteness, and joint non-vacuity witness on Table I parameters.

## Source correspondence
- `TAMS.tex` Section III.B (`\label{Theorem_3}`, `\label{Beamforming_Design_19}`–`27`),
  Section IV, and Appendix C (`\label{Appendix_C_1}`–`3`).

## Formalization Notes
- In and, the third branch
  prints $-\frac{\pi}{2R_{\mathrm{e}}} + \frac{\pi}{R_{\mathrm{e}}}\tilde{H}_2^2 \ln d_0$,
  omitting the factor $d_0^2$ in the first term; the exact antiderivative on
  $(\max(\tilde{H}_1, H_2), \tilde{H}_2)$ is
  $-\frac{\pi}{2R_{\mathrm{e}}} d^2 + \frac{\pi}{R_{\mathrm{e}}}\tilde{H}_2^2 \ln d$, verified in
  `NetworkGeometry.pathLossAntideriv₄_hasDerivAt`.
- Equations– display only the
  unnormalized indefinite antiderivatives evaluated at the lower limit $d_0$, omitting both the
  upper boundary terms and the normalizing denominator $V'(1 - F_{D'}(d_0))$. Theorem
  `NetworkGeometry.source_unnormalized_lowerLimit_neg` exhibits that for $\alpha = 4$, the
  printed lower-limit expression $-2\pi / d_0$ is strictly negative whereas the normalized
  conditional path loss $\mathcal{L}(d_0)$ is strictly positive.
- In–, the branch conditions
  are printed as $d \in [\cdot, \cdot)$ instead of $d_0 \in [\cdot, \cdot)$, and line 603 writes
  $\mathcal{L}(r_0)$ for $\mathcal{L}(d_0)$.
-/

public section

namespace Papers.arxiv_2501_04164

open MeasureTheory Set
open scoped ComplexOrder Matrix Real

/-! ### Hadamard Identity Matrix and Uniform-Phase Expectations (`Appendix_C_1`) -/

/-- The Hadamard-identity sum $\mathbf{M} + \mathbf{M} \odot \mathbf{I}$, doubling the diagonal
entries of $\mathbf{M}$ while preserving off-diagonal entries (`Beamforming_Design_19`,
`Appendix_C_1`). -/
def hadamardIdentity {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  M + M ⊙ 1

lemma hadamardIdentity_def {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ) :
    hadamardIdentity M = M + M ⊙ 1 := by rfl

@[simp]
lemma hadamardIdentity_eq_add_diagonal {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ) :
    hadamardIdentity M = M + Matrix.diagonal M.diag := by
  rw [hadamardIdentity_def, Matrix.hadamard_one]

@[simp]
lemma hadamardIdentity_apply {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ) (i j : ι) :
    hadamardIdentity M i j = if i = j then 2 * M i i else M i j := by
  rw [hadamardIdentity_eq_add_diagonal, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; simp [two_mul]
  · simp

/-- If $\mathbf{M}$ is positive semidefinite, then $\mathbf{M} + \mathbf{M} \odot \mathbf{I}$
is positive semidefinite. -/
theorem hadamardIdentity_posSemidef {ι : Type*} [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : (hadamardIdentity M).PosSemidef := by
  rw [hadamardIdentity_eq_add_diagonal]
  exact hM.add (Matrix.PosSemidef.diagonal fun _ ↦ hM.diag_nonneg)

/-- For any coupling matrix $\mathbf{C}$, $(\mathbf{C}\mathbf{C}^{\mathsf{H}}) +
(\mathbf{C}\mathbf{C}^{\mathsf{H}}) \odot \mathbf{I}$ is positive semidefinite. -/
theorem conjTranspose_mul_self_hadamardIdentity_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) : (hadamardIdentity (C * Cᴴ)).PosSemidef :=
  hadamardIdentity_posSemidef (Matrix.posSemidef_self_mul_conjTranspose C)

private lemma lorentzianWeight_eq_trig (φ : ℝ) :
    lorentzianWeight φ =
      (Complex.I / 2) + ((Real.cos φ : ℝ) : ℂ) / 2 +
        ((Real.sin φ : ℝ) : ℂ) * (Complex.I / 2) := by
  rw [lorentzianWeight_def]
  have hexp : Complex.exp (Complex.I * (φ : ℂ)) =
      ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp]; ring

private lemma lorentzianWeight_mul_conj_eq (φ : ℝ) :
    lorentzianWeight φ * star (lorentzianWeight φ) = (((1 + Real.sin φ) / 2 : ℝ) : ℂ) := by
  rw [lorentzianWeight_eq_trig]
  simp only [star_add, star_div₀, star_mul', RCLike.star_def, Complex.conj_I,
    Complex.conj_ofReal, star_ofNat]
  have htrig : (((Real.cos φ : ℝ) : ℂ) ^ 2 + ((Real.sin φ : ℝ) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  have hprod :
      (Complex.I / 2 + (Real.cos φ : ℂ) / 2 + (Real.sin φ : ℂ) * (Complex.I / 2)) *
          (-Complex.I / 2 + (Real.cos φ : ℂ) / 2 + (Real.sin φ : ℂ) * (-Complex.I / 2)) =
        (((Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2) + 1 + 2 * (Real.sin φ : ℂ)) / 4 -
          (Complex.I ^ 2 + 1) * (1 + (Real.sin φ : ℂ)) ^ 2 / 4 := by ring
  rw [hprod, Complex.I_sq, htrig]; push_cast; ring

private lemma integral_lorentzian_linear_comb (a b : ℂ) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (a + (((Real.cos φ : ℝ) : ℂ) / 2 + ((Real.sin φ : ℝ) : ℂ) * b)) = a := by
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ a) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hint2 :
      IntervalIntegrable (fun φ : ℝ ↦ ((Real.cos φ : ℝ) : ℂ) / 2) volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)).div_const 2
  have hint3 :
      IntervalIntegrable (fun φ : ℝ ↦ ((Real.sin φ : ℝ) : ℂ) * b) volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)).mul_const _
  rw [intervalIntegral.integral_add hint1 (hint2.add hint3),
    intervalIntegral.integral_add hint2 hint3, intervalIntegral.integral_const, sub_zero,
    intervalIntegral.integral_div, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    integral_cos, integral_sin]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  simp only [Real.sin_two_pi, Real.sin_zero, sub_self, Complex.ofReal_zero, zero_div,
    Real.cos_two_pi, Real.cos_zero, zero_mul, add_zero, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hpi]

/-- First uniform-phase moment $\frac{1}{2\pi}\int_0^{2\pi} \beta(\phi)\,\mathrm{d}\phi =
\frac{\mathrm{i}}{2}$ of a Lorentzian-constrained metasurface weight. -/
theorem integral_lorentzianWeight :
    (1 / (2 * Real.pi : ℂ)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), lorentzianWeight φ =
      Complex.I / 2 := by
  have hcongr :
      ∫ φ in (0 : ℝ)..(2 * Real.pi), lorentzianWeight φ =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ((Complex.I / 2 : ℂ) +
            (((Real.cos φ : ℝ) : ℂ) / 2 + ((Real.sin φ : ℝ) : ℂ) * (Complex.I / 2))) :=
    intervalIntegral.integral_congr fun φ _ ↦ by rw [lorentzianWeight_eq_trig, add_assoc]
  rw [hcongr]
  exact integral_lorentzian_linear_comb (Complex.I / 2) (Complex.I / 2)

/-- Diagonal uniform-phase second moment
$\frac{1}{2\pi}\int_0^{2\pi} |\beta(\phi)|^2\,\mathrm{d}\phi = \frac{1}{2}$
(`Appendix_C_1`). -/
theorem integral_lorentzianWeight_mul_conj :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), lorentzianWeight φ * star (lorentzianWeight φ) = 1 / 2 := by
  have hfun : (fun φ : ℝ ↦ lorentzianWeight φ * star (lorentzianWeight φ)) =
      (fun φ : ℝ ↦ (((1 + Real.sin φ) / 2 : ℝ) : ℂ)) := funext lorentzianWeight_mul_conj_eq
  rw [hfun, intervalIntegral.integral_ofReal]
  have hint : ∫ φ in (0 : ℝ)..(2 * Real.pi), (1 + Real.sin φ) / 2 = Real.pi := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable Real.continuous_sin 0 (2 * Real.pi)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_sin]
    simp only [Real.cos_two_pi, Real.cos_zero]; ring
  rw [hint]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Off-diagonal independent uniform-phase second moment
$\frac{1}{(2\pi)^2}\int_0^{2\pi}\int_0^{2\pi} \beta(\phi)\overline{\beta(\psi)}\,\mathrm{d}\psi
\,\mathrm{d}\phi = \frac{1}{4}$ (`Appendix_C_1`). -/
theorem integral_lorentzianWeight_mul_conj_offDiag :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (1 / (2 * Real.pi : ℂ)) *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), lorentzianWeight φ * star (lorentzianWeight ψ) =
      1 / 4 := by
  have hconj_int :
      (1 / (2 * Real.pi : ℂ)) *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), star (lorentzianWeight ψ) = -Complex.I / 2 := by
    have hcongr :
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), star (lorentzianWeight ψ) =
          ∫ ψ in (0 : ℝ)..(2 * Real.pi),
            ((-Complex.I / 2 : ℂ) +
              (((Real.cos ψ : ℝ) : ℂ) / 2 + ((Real.sin ψ : ℝ) : ℂ) * (-Complex.I / 2))) := by
      refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
      rw [lorentzianWeight_eq_trig]
      simp only [star_add, star_div₀, star_mul', RCLike.star_def, Complex.conj_I,
        Complex.conj_ofReal, star_ofNat]
      ring
    rw [hcongr]; exact integral_lorentzian_linear_comb (-Complex.I / 2) (-Complex.I / 2)
  have hinner :
      (fun φ : ℝ ↦
        (1 / (2 * Real.pi : ℂ)) *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), lorentzianWeight φ * star (lorentzianWeight ψ)) =
      (fun φ : ℝ ↦ lorentzianWeight φ * (-Complex.I / 2)) := by
    ext φ
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi : ℂ)),
      mul_assoc, hconj_int]
  rw [hinner, intervalIntegral.integral_mul_const, ← mul_assoc, integral_lorentzianWeight]
  calc (Complex.I / 2) * (-Complex.I / 2) = -(Complex.I ^ 2) / 4 := by ring
    _ = 1 / 4 := by rw [Complex.I_sq]; ring

/-- Uniform-phase second-moment matrix $\mathbf{E} \in \mathbb{C}^{\iota \times \iota}$ with
diagonal entries $1/2$ and off-diagonal entries $1/4$ (`Appendix_C_1`). -/
noncomputable def lorentzianPhaseSecondMomentMatrix (ι : Type*) [DecidableEq ι] :
    Matrix ι ι ℂ :=
  Matrix.of fun j k ↦ if j = k then (1 / 2 : ℂ) else (1 / 4 : ℂ)

lemma lorentzianPhaseSecondMomentMatrix_eq_integral (ι : Type*) [DecidableEq ι] (j k : ι) :
    lorentzianPhaseSecondMomentMatrix ι j k =
      if j = k then
        (1 / (2 * Real.pi : ℂ)) *
          ∫ φ in (0 : ℝ)..(2 * Real.pi), lorentzianWeight φ * star (lorentzianWeight φ)
      else
        (1 / (2 * Real.pi : ℂ)) *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            (1 / (2 * Real.pi : ℂ)) *
              ∫ ψ in (0 : ℝ)..(2 * Real.pi), lorentzianWeight φ * star (lorentzianWeight ψ) := by
  simp only [lorentzianPhaseSecondMomentMatrix, Matrix.of_apply]
  split_ifs
  · exact integral_lorentzianWeight_mul_conj.symm
  · exact integral_lorentzianWeight_mul_conj_offDiag.symm

/-- Entrywise multiplication by the uniform-phase second-moment matrix $\mathbf{E}$ reduces to
$\frac{1}{4}(\mathbf{M} + \mathbf{M} \odot \mathbf{I})$ (`Appendix_C_1`). -/
theorem expectedDiagLorentzianConj_eq_quarter_hadamardIdentity {ι : Type*} [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    Matrix.of (fun j k ↦ lorentzianPhaseSecondMomentMatrix ι j k * M j k) =
      (1 / 4 : ℂ) • hadamardIdentity M := by
  ext j k
  simp only [Matrix.of_apply, lorentzianPhaseSecondMomentMatrix, Matrix.smul_apply,
    hadamardIdentity_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

namespace NetworkGeometry

/-! ### Conditional Interfering Path Loss and Closed-Form Antiderivatives -/

/-- Normalized conditional expected path loss
$\mathcal{L}(d_0) = \int_{d_0}^{\tilde{H}_2} d^{-\alpha} f_{D_{\mathrm{I}}' \mid D_0}(d \mid d_0)\,
\mathrm{d}d$ of an interfering visible satellite given serving-satellite distance
$D_0 = d_0 \in [H_1, \tilde{H}_2)$. -/
noncomputable def condInterferingPathLoss (g : NetworkGeometry) (α d₀ : ℝ) : ℝ :=
  ∫ d in d₀..g.outerHorizonDist, d ^ (-α) * g.condInterferingDistancePdf d₀ d

lemma condInterferingPathLoss_def (g : NetworkGeometry) (α d₀ : ℝ) :
    g.condInterferingPathLoss α d₀ =
      ∫ d in d₀..g.outerHorizonDist, d ^ (-α) * g.condInterferingDistancePdf d₀ d := by rfl

/-- Closed-form indefinite antiderivative of $d^{-\alpha} V' f_{D'}(d)$ on the lower distance
interval $(H_1, \min(\tilde{H}_1, H_2))$ across all four exponent regimes
(`Beamforming_Design_20`–`27`). -/
noncomputable def pathLossAntideriv₁ (g : NetworkGeometry) (α d : ℝ) : ℝ :=
  if α = 2 then
    (Real.pi / (2 * g.earthRadius)) * d ^ 2 + 2 * Real.pi * d -
      (Real.pi * g.innerHorizonDist ^ 2 / g.earthRadius) * Real.log d
  else if α = 3 then
    (Real.pi / g.earthRadius) * d + 2 * Real.pi * Real.log d +
      (Real.pi * g.innerHorizonDist ^ 2 / g.earthRadius) * (1 / d)
  else if α = 4 then
    (Real.pi / g.earthRadius) * Real.log d - 2 * Real.pi * (1 / d) +
      (Real.pi * g.innerHorizonDist ^ 2 / (2 * g.earthRadius)) * (1 / d ^ 2)
  else
    (Real.pi / ((4 - α) * g.earthRadius)) * d ^ (4 - α) +
      (2 * Real.pi / (3 - α)) * d ^ (3 - α) -
      (Real.pi * g.innerHorizonDist ^ 2 / ((2 - α) * g.earthRadius)) * d ^ (2 - α)

/-- Closed-form indefinite antiderivative of $d^{-\alpha} V' f_{D'}(d)$ on the middle distance
interval $(\tilde{H}_1, H_2)$ in the non-overlapping horizon regime $\tilde{H}_1 \le H_2$
(`Beamforming_Design_20`, `22`, `24`, `26`). -/
noncomputable def pathLossAntideriv₂ (_g : NetworkGeometry) (α d : ℝ) : ℝ :=
  if α = 2 then 2 * Real.pi * d
  else if α = 3 then 2 * Real.pi * Real.log d
  else if α = 4 then -2 * Real.pi * (1 / d)
  else (2 * Real.pi / (3 - α)) * d ^ (3 - α)

/-- Closed-form indefinite antiderivative of $d^{-\alpha} V' f_{D'}(d)$ on the middle distance
interval $(H_2, \tilde{H}_1)$ in the overlapping horizon regime $H_2 < \tilde{H}_1$
(`Beamforming_Design_21`, `23`, `25`, `27`). -/
noncomputable def pathLossAntideriv₃ (g : NetworkGeometry) (α d : ℝ) : ℝ :=
  if α = 2 then
    (Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) / g.earthRadius) * Real.log d
  else if α = 3 then
    -(Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) / g.earthRadius) * (1 / d)
  else if α = 4 then
    -(Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) / (2 * g.earthRadius)) *
      (1 / d ^ 2)
  else
    (Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) /
      ((2 - α) * g.earthRadius)) * d ^ (2 - α)

/-- Closed-form indefinite antiderivative of $d^{-\alpha} V' f_{D'}(d)$ on the upper distance
interval $(\max(\tilde{H}_1, H_2), \tilde{H}_2)$ across all four exponent regimes, with the
missing $d^2$ factor restored for $\alpha = 2$ (`Beamforming_Design_20`–`27`). -/
noncomputable def pathLossAntideriv₄ (g : NetworkGeometry) (α d : ℝ) : ℝ :=
  if α = 2 then
    -(Real.pi / (2 * g.earthRadius)) * d ^ 2 +
      (Real.pi * g.outerHorizonDist ^ 2 / g.earthRadius) * Real.log d
  else if α = 3 then
    -(Real.pi / g.earthRadius) * d -
      (Real.pi * g.outerHorizonDist ^ 2 / g.earthRadius) * (1 / d)
  else if α = 4 then
    -(Real.pi / g.earthRadius) * Real.log d -
      (Real.pi * g.outerHorizonDist ^ 2 / (2 * g.earthRadius)) * (1 / d ^ 2)
  else
    -(Real.pi / ((4 - α) * g.earthRadius)) * d ^ (4 - α) +
      (Real.pi * g.outerHorizonDist ^ 2 / ((2 - α) * g.earthRadius)) * d ^ (2 - α)

private lemma hasDerivAt_one_div {d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 1 / x) (-(1 / d ^ 2)) d := by
  have hfun : (fun x : ℝ ↦ 1 / x) = (fun x : ℝ ↦ x⁻¹) := funext one_div
  rw [hfun]; refine (hasDerivAt_inv hd).congr_deriv ?_; field_simp [hd]

private lemma hasDerivAt_one_div_sq {d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 1 / x ^ 2) (-(2 / d ^ 3)) d := by
  have hfun : (fun x : ℝ ↦ 1 / x ^ 2) = (fun x : ℝ ↦ (x ^ 2)⁻¹) := funext fun _ ↦ one_div _
  rw [hfun]
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * d ^ 1) d := hasDerivAt_pow 2 d
  refine (hpow.inv (pow_ne_zero 2 hd)).congr_deriv ?_; field_simp [hd]

private lemma hasDerivAt_rpow_term (c₁ c₂ p α d : ℝ) (hc : c₁ * (p - α) = c₂) (hd : 0 < d) :
    HasDerivAt (fun x : ℝ ↦ c₁ * x ^ (p - α)) (d ^ (-α) * (c₂ * d ^ (p - 1))) d := by
  refine ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hd)) (p := p - α)).const_mul
    c₁).congr_deriv ?_
  have he : p - α - 1 = -α + (p - 1) := by ring
  rw [he, Real.rpow_add hd, ← hc]; ring

private lemma rpow_neg_two {d : ℝ} (hd : 0 < d) : d ^ (-(2 : ℝ)) = 1 / d ^ 2 := by
  rw [Real.rpow_neg hd.le, Real.rpow_two, one_div]

private lemma rpow_neg_three {d : ℝ} (hd : 0 < d) : d ^ (-(3 : ℝ)) = 1 / d ^ 3 := by
  rw [Real.rpow_neg hd.le]; norm_cast; rw [one_div]

private lemma rpow_neg_four {d : ℝ} (hd : 0 < d) : d ^ (-(4 : ℝ)) = 1 / d ^ 4 := by
  rw [Real.rpow_neg hd.le]; norm_cast; rw [one_div]

/-- Derivative verification of `pathLossAntideriv₁` for all $d > 0$ and $\alpha \in \mathbb{R}$. -/
theorem pathLossAntideriv₁_hasDerivAt (g : NetworkGeometry) (α : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (g.pathLossAntideriv₁ α)
      (d ^ (-α) *
        ((Real.pi / g.earthRadius) * d ^ 3 + 2 * Real.pi * d ^ 2 -
          (Real.pi * g.innerHorizonDist ^ 2 / g.earthRadius) * d)) d := by
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hRe : g.earthRadius ≠ 0 := ne_of_gt g.earthRadius_pos
  unfold pathLossAntideriv₁
  split_ifs with h2 h3 h4
  · subst h2
    refine ((((hasDerivAt_pow 2 d).const_mul (Real.pi / (2 * g.earthRadius))).add
        ((hasDerivAt_id d).const_mul (2 * Real.pi))).sub
      ((Real.hasDerivAt_log hd0).const_mul
        (Real.pi * g.innerHorizonDist ^ 2 / g.earthRadius))).congr_deriv ?_
    rw [rpow_neg_two hd]; field_simp [hRe, hd0]; ring
  · subst h3
    refine ((((hasDerivAt_id d).const_mul (Real.pi / g.earthRadius)).add
        ((Real.hasDerivAt_log hd0).const_mul (2 * Real.pi))).add
      ((hasDerivAt_one_div hd0).const_mul
        (Real.pi * g.innerHorizonDist ^ 2 / g.earthRadius))).congr_deriv ?_
    rw [rpow_neg_three hd]; field_simp [hRe, hd0]; ring
  · subst h4
    refine ((((Real.hasDerivAt_log hd0).const_mul (Real.pi / g.earthRadius)).sub
        ((hasDerivAt_one_div hd0).const_mul (2 * Real.pi))).add
      ((hasDerivAt_one_div_sq hd0).const_mul
        (Real.pi * g.innerHorizonDist ^ 2 / (2 * g.earthRadius)))).congr_deriv ?_
    rw [rpow_neg_four hd]; field_simp [hRe, hd0]; ring
  · have h2' : 2 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
    have h3' : 3 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
    have h4' : 4 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h4)
    have ht4 := hasDerivAt_rpow_term (Real.pi / ((4 - α) * g.earthRadius))
      (Real.pi / g.earthRadius) 4 α d (by field_simp [hRe, h4']) hd
    have ht3 := hasDerivAt_rpow_term (2 * Real.pi / (3 - α)) (2 * Real.pi) 3 α d
      (by field_simp [h3']) hd
    have ht2 := hasDerivAt_rpow_term
      (Real.pi * g.innerHorizonDist ^ 2 / ((2 - α) * g.earthRadius))
      (Real.pi * g.innerHorizonDist ^ 2 / g.earthRadius) 2 α d (by field_simp [hRe, h2']) hd
    refine ((ht4.add ht3).sub ht2).congr_deriv ?_
    have hp3 : d ^ ((4 : ℝ) - 1) = d ^ 3 := by norm_num
    have hp2 : d ^ ((3 : ℝ) - 1) = d ^ 2 := by norm_num
    have hp1 : d ^ ((2 : ℝ) - 1) = d := by norm_num
    rw [hp3, hp2, hp1]; ring

/-- Derivative verification of `pathLossAntideriv₂` for all $d > 0$ and $\alpha \in \mathbb{R}$. -/
theorem pathLossAntideriv₂_hasDerivAt (g : NetworkGeometry) (α : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (g.pathLossAntideriv₂ α) (d ^ (-α) * (2 * Real.pi * d ^ 2)) d := by
  have hd0 : d ≠ 0 := ne_of_gt hd
  unfold pathLossAntideriv₂
  split_ifs with h2 h3 h4
  · subst h2
    refine ((hasDerivAt_id d).const_mul (2 * Real.pi)).congr_deriv ?_
    rw [rpow_neg_two hd]; field_simp [hd0]
  · subst h3
    refine ((Real.hasDerivAt_log hd0).const_mul (2 * Real.pi)).congr_deriv ?_
    rw [rpow_neg_three hd]; field_simp [hd0]
  · subst h4
    refine ((hasDerivAt_one_div hd0).const_mul (-2 * Real.pi)).congr_deriv ?_
    rw [rpow_neg_four hd]; field_simp [hd0]
  · have h3' : 3 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
    refine (hasDerivAt_rpow_term (2 * Real.pi / (3 - α)) (2 * Real.pi) 3 α d
      (by field_simp [h3']) hd).congr_deriv ?_
    have hp2 : d ^ ((3 : ℝ) - 1) = d ^ 2 := by norm_num
    rw [hp2]

/-- Derivative verification of `pathLossAntideriv₃` for all $d > 0$ and $\alpha \in \mathbb{R}$. -/
theorem pathLossAntideriv₃_hasDerivAt (g : NetworkGeometry) (α : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (g.pathLossAntideriv₃ α)
      (d ^ (-α) *
        ((Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) / g.earthRadius) * d)) d := by
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hRe : g.earthRadius ≠ 0 := ne_of_gt g.earthRadius_pos
  unfold pathLossAntideriv₃
  split_ifs with h2 h3 h4
  · subst h2
    refine ((Real.hasDerivAt_log hd0).const_mul
      (Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) / g.earthRadius)).congr_deriv ?_
    rw [rpow_neg_two hd]; field_simp [hRe, hd0]
  · subst h3
    refine ((hasDerivAt_one_div hd0).const_mul
      (-(Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) /
        g.earthRadius))).congr_deriv ?_
    rw [rpow_neg_three hd]; field_simp [hRe, hd0]
  · subst h4
    refine ((hasDerivAt_one_div_sq hd0).const_mul
      (-(Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) /
        (2 * g.earthRadius)))).congr_deriv ?_
    rw [rpow_neg_four hd]; field_simp [hRe, hd0]
  · have h2' : 2 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
    refine (hasDerivAt_rpow_term
      (Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) / ((2 - α) * g.earthRadius))
      (Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) / g.earthRadius) 2 α d
      (by field_simp [hRe, h2']) hd).congr_deriv ?_
    have hp1 : d ^ ((2 : ℝ) - 1) = d := by norm_num
    rw [hp1]

/-- Derivative verification of `pathLossAntideriv₄` for all $d > 0$ and $\alpha \in \mathbb{R}$. -/
theorem pathLossAntideriv₄_hasDerivAt (g : NetworkGeometry) (α : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (g.pathLossAntideriv₄ α)
      (d ^ (-α) *
        (-(Real.pi / g.earthRadius) * d ^ 3 +
          (Real.pi * g.outerHorizonDist ^ 2 / g.earthRadius) * d)) d := by
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hRe : g.earthRadius ≠ 0 := ne_of_gt g.earthRadius_pos
  unfold pathLossAntideriv₄
  split_ifs with h2 h3 h4
  · subst h2
    refine (((hasDerivAt_pow 2 d).const_mul (-(Real.pi / (2 * g.earthRadius)))).add
      ((Real.hasDerivAt_log hd0).const_mul
        (Real.pi * g.outerHorizonDist ^ 2 / g.earthRadius))).congr_deriv ?_
    rw [rpow_neg_two hd]; field_simp [hRe, hd0]; ring
  · subst h3
    refine (((hasDerivAt_id d).const_mul (-(Real.pi / g.earthRadius))).sub
      ((hasDerivAt_one_div hd0).const_mul
        (Real.pi * g.outerHorizonDist ^ 2 / g.earthRadius))).congr_deriv ?_
    rw [rpow_neg_three hd]; field_simp [hRe, hd0]; ring
  · subst h4
    refine (((Real.hasDerivAt_log hd0).const_mul (-(Real.pi / g.earthRadius))).sub
      ((hasDerivAt_one_div_sq hd0).const_mul
        (Real.pi * g.outerHorizonDist ^ 2 / (2 * g.earthRadius)))).congr_deriv ?_
    rw [rpow_neg_four hd]; field_simp [hRe, hd0]; ring
  · have h2' : 2 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
    have h4' : 4 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h4)
    have ht4 := hasDerivAt_rpow_term (-(Real.pi / ((4 - α) * g.earthRadius)))
      (-(Real.pi / g.earthRadius)) 4 α d (by field_simp [hRe, h4']) hd
    have ht2 := hasDerivAt_rpow_term
      (Real.pi * g.outerHorizonDist ^ 2 / ((2 - α) * g.earthRadius))
      (Real.pi * g.outerHorizonDist ^ 2 / g.earthRadius) 2 α d (by field_simp [hRe, h2']) hd
    refine (ht4.add ht2).congr_deriv ?_
    have hp3 : d ^ ((4 : ℝ) - 1) = d ^ 3 := by norm_num
    have hp1 : d ^ ((2 : ℝ) - 1) = d := by norm_num
    rw [hp3, hp1]; ring

private lemma continuousOn_rpow_neg_mul_poly (α c₃ c₂ c₁ : ℝ) :
    ContinuousOn (fun d : ℝ ↦ d ^ (-α) * (c₃ * d ^ 3 + c₂ * d ^ 2 + c₁ * d)) (Ioi 0) := by
  have hr : ContinuousOn (fun d : ℝ ↦ d ^ (-α)) (Ioi 0) := fun (x : ℝ) (hx : x ∈ Ioi 0) ↦
    (Real.continuousAt_rpow_const x (-α) (Or.inl (ne_of_gt hx))).continuousWithinAt
  have hp : ContinuousOn (fun d : ℝ ↦ c₃ * d ^ 3 + c₂ * d ^ 2 + c₁ * d) (Ioi 0) := by fun_prop
  exact hr.mul hp

private lemma ftc_cond_subinterval (g : NetworkGeometry) {d₀ a b : ℝ} (α : ℝ)
    (hd₀_lo : g.minAltitude ≤ d₀) (hd₀_a : d₀ ≤ a) (hab : a ≤ b) {F f : ℝ → ℝ}
    (hder : ∀ {d : ℝ}, 0 < d → HasDerivAt F (f d) d) (hf_cont : ContinuousOn f (Ioi 0))
    (hcongr :
      EqOn (fun d : ℝ ↦ g.visibleShellVolume * (1 - g.distanceCdf d₀) *
          (d ^ (-α) * g.condInterferingDistancePdf d₀ d)) f (Ioo a b)) :
    IntervalIntegrable
        (fun d : ℝ ↦ g.visibleShellVolume * (1 - g.distanceCdf d₀) *
          (d ^ (-α) * g.condInterferingDistancePdf d₀ d)) volume a b ∧
      ∫ d in a..b, g.visibleShellVolume * (1 - g.distanceCdf d₀) *
        (d ^ (-α) * g.condInterferingDistancePdf d₀ d) = F b - F a := by
  have ha : 0 < a := lt_of_lt_of_le g.minAltitude_pos (hd₀_lo.trans hd₀_a)
  have hF_cont : ContinuousOn F (Icc a b) := fun (x : ℝ) (hx : x ∈ Icc a b) ↦
    (hder (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  have hf_int : IntervalIntegrable f volume a b :=
    (hf_cont.mono fun (x : ℝ) (hx : x ∈ Icc a b) ↦ lt_of_lt_of_le ha hx.1).intervalIntegrable_of_Icc
      hab
  refine ⟨hf_int.congr_uIoo fun x hx ↦ (hcongr (uIoo_of_le hab ▸ hx)).symm, ?_⟩
  rw [intervalIntegral.integral_congr_uIoo (by rwa [uIoo_of_le hab])]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont
    (fun x hx ↦ hder (lt_trans ha hx.1)) hf_int

private lemma condPdf_branch₄ (g : NetworkGeometry) (hlt : g.minAltitude < g.maxAltitude)
    {d₀ d : ℝ} (hd₀_d : d₀ ≤ d) (hd_hi : d < g.outerHorizonDist)
    (hd_ht1 : g.innerHorizonDist ≤ d) (hd_H2 : g.maxAltitude ≤ d) :
    g.visibleShellVolume * (1 - g.distanceCdf d₀) * g.condInterferingDistancePdf d₀ d =
      -(Real.pi / g.earthRadius) * d ^ 3 +
        (Real.pi * g.outerHorizonDist ^ 2 / g.earthRadius) * d := by
  have hV : g.visibleShellVolume ≠ 0 := ne_of_gt (g.visibleShellVolume_pos hlt)
  have hden : 1 - g.distanceCdf d₀ ≠ 0 :=
    ne_of_gt (sub_pos.mpr (g.distanceCdf_lt_one_of_lt hlt (lt_of_le_of_lt hd₀_d hd_hi)))
  have hd_lo : g.minAltitude ≤ d := hlt.le.trans hd_H2
  by_cases hreg : g.innerHorizonDist ≤ g.maxAltitude
  · rw [g.condInterferingDistancePdf_nonoverlapping hreg hd₀_d,
      ite_eq_right (by push Not; exact ⟨hd_lo, hd_hi⟩),
      ite_eq_right (not_lt.mpr hd_ht1), ite_eq_right (not_lt.mpr hd_H2)]
    field_simp [hV, hden]
  · rw [g.condInterferingDistancePdf_overlapping (not_le.mp hreg) hd₀_d,
      ite_eq_right (by push Not; exact ⟨hd_lo, hd_hi⟩),
      ite_eq_right (not_lt.mpr hd_H2), ite_eq_right (not_lt.mpr hd_ht1)]
    field_simp [hV, hden]

/-- Closed-form definite numerator of $\mathcal{L}(d_0)$ obtained by evaluating the piecewise
antiderivatives (`Beamforming_Design_20`–`27`) across all subintervals of $[d_0, \tilde{H}_2]$. -/
noncomputable def closedFormPathLossIntegral (g : NetworkGeometry) (α d₀ : ℝ) : ℝ :=
  if g.innerHorizonDist ≤ g.maxAltitude then
    if d₀ < g.innerHorizonDist then
      (g.pathLossAntideriv₁ α g.innerHorizonDist - g.pathLossAntideriv₁ α d₀) +
        (g.pathLossAntideriv₂ α g.maxAltitude - g.pathLossAntideriv₂ α g.innerHorizonDist) +
        (g.pathLossAntideriv₄ α g.outerHorizonDist - g.pathLossAntideriv₄ α g.maxAltitude)
    else if d₀ < g.maxAltitude then
      (g.pathLossAntideriv₂ α g.maxAltitude - g.pathLossAntideriv₂ α d₀) +
        (g.pathLossAntideriv₄ α g.outerHorizonDist - g.pathLossAntideriv₄ α g.maxAltitude)
    else
      g.pathLossAntideriv₄ α g.outerHorizonDist - g.pathLossAntideriv₄ α d₀
  else
    if d₀ < g.maxAltitude then
      (g.pathLossAntideriv₁ α g.maxAltitude - g.pathLossAntideriv₁ α d₀) +
        (g.pathLossAntideriv₃ α g.innerHorizonDist - g.pathLossAntideriv₃ α g.maxAltitude) +
        (g.pathLossAntideriv₄ α g.outerHorizonDist - g.pathLossAntideriv₄ α g.innerHorizonDist)
    else if d₀ < g.innerHorizonDist then
      (g.pathLossAntideriv₃ α g.innerHorizonDist - g.pathLossAntideriv₃ α d₀) +
        (g.pathLossAntideriv₄ α g.outerHorizonDist - g.pathLossAntideriv₄ α g.innerHorizonDist)
    else
      g.pathLossAntideriv₄ α g.outerHorizonDist - g.pathLossAntideriv₄ α d₀

private lemma ftc_cond_pieces (g : NetworkGeometry) (hlt : g.minAltitude < g.maxAltitude)
    {d₀ : ℝ} (hd₀_lo : g.minAltitude ≤ d₀) (hd₀_hi : d₀ < g.outerHorizonDist) (α : ℝ) :
    IntervalIntegrable
        (fun d : ℝ ↦ g.visibleShellVolume * (1 - g.distanceCdf d₀) *
          (d ^ (-α) * g.condInterferingDistancePdf d₀ d)) volume d₀ g.outerHorizonDist ∧
      ∫ d in d₀..g.outerHorizonDist, g.visibleShellVolume * (1 - g.distanceCdf d₀) *
        (d ^ (-α) * g.condInterferingDistancePdf d₀ d) = g.closedFormPathLossIntegral α d₀ := by
  have hV : g.visibleShellVolume ≠ 0 := ne_of_gt (g.visibleShellVolume_pos hlt)
  have hden : 1 - g.distanceCdf d₀ ≠ 0 :=
    ne_of_gt (sub_pos.mpr (g.distanceCdf_lt_one_of_lt hlt hd₀_hi))
  have hc₁ : ContinuousOn
      (fun d : ℝ ↦ d ^ (-α) * ((Real.pi / g.earthRadius) * d ^ 3 + 2 * Real.pi * d ^ 2 -
        (Real.pi * g.innerHorizonDist ^ 2 / g.earthRadius) * d)) (Ioi 0) := by
    convert continuousOn_rpow_neg_mul_poly α (Real.pi / g.earthRadius) (2 * Real.pi)
      (-(Real.pi * g.innerHorizonDist ^ 2 / g.earthRadius)) using 2; ring
  have hc₂ : ContinuousOn (fun d : ℝ ↦ d ^ (-α) * (2 * Real.pi * d ^ 2)) (Ioi 0) := by
    convert continuousOn_rpow_neg_mul_poly α 0 (2 * Real.pi) 0 using 2; ring
  have hc₃ : ContinuousOn (fun d : ℝ ↦ d ^ (-α) *
      ((Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) / g.earthRadius) * d))
      (Ioi 0) := by
    convert continuousOn_rpow_neg_mul_poly α 0 0
      (Real.pi * (g.outerHorizonDist ^ 2 - g.innerHorizonDist ^ 2) / g.earthRadius) using 2; ring
  have hc₄ : ContinuousOn (fun d : ℝ ↦ d ^ (-α) *
      (-(Real.pi / g.earthRadius) * d ^ 3 +
        (Real.pi * g.outerHorizonDist ^ 2 / g.earthRadius) * d)) (Ioi 0) := by
    convert continuousOn_rpow_neg_mul_poly α (-(Real.pi / g.earthRadius)) 0
      (Real.pi * g.outerHorizonDist ^ 2 / g.earthRadius) using 2; ring
  have h4 {a : ℝ} (hd₀_a : d₀ ≤ a) (ha_ht1 : g.innerHorizonDist ≤ a)
      (ha_H2 : g.maxAltitude ≤ a) (hb : a ≤ g.outerHorizonDist) :=
    g.ftc_cond_subinterval α hd₀_lo hd₀_a hb (g.pathLossAntideriv₄_hasDerivAt α) hc₄
      fun d hd ↦ by
        dsimp only
        have hpdf := g.condPdf_branch₄ hlt (hd₀_a.trans hd.1.le) hd.2
          (ha_ht1.trans hd.1.le) (ha_H2.trans hd.1.le)
        calc g.visibleShellVolume * (1 - g.distanceCdf d₀) *
              (d ^ (-α) * g.condInterferingDistancePdf d₀ d)
            = d ^ (-α) * (g.visibleShellVolume * (1 - g.distanceCdf d₀) *
                g.condInterferingDistancePdf d₀ d) := by ring
          _ = _ := by rw [hpdf]
  unfold closedFormPathLossIntegral
  by_cases hreg : g.innerHorizonDist ≤ g.maxAltitude
  · rw [ite_eq_left hreg]
    have h2 {a b : ℝ} (hd₀_a : d₀ ≤ a) (ha : g.innerHorizonDist ≤ a) (hab : a ≤ b)
        (hb : b ≤ g.maxAltitude) :=
      g.ftc_cond_subinterval α hd₀_lo hd₀_a hab (g.pathLossAntideriv₂_hasDerivAt α) hc₂
        fun d hd ↦ by
          dsimp only
          rw [g.condInterferingDistancePdf_nonoverlapping hreg (hd₀_a.trans hd.1.le),
            ite_eq_right (by push Not; exact ⟨hd₀_lo.trans (hd₀_a.trans hd.1.le),
              (lt_of_lt_of_le hd.2 hb).trans g.maxAltitude_lt_outerHorizonDist⟩),
            ite_eq_right (not_lt.mpr (ha.trans hd.1.le)), ite_eq_left (lt_of_lt_of_le hd.2 hb)]
          field_simp [hV, hden]
    by_cases hd1 : d₀ < g.innerHorizonDist
    · rw [ite_eq_left hd1]
      have h1 := g.ftc_cond_subinterval α hd₀_lo le_rfl hd1.le
        (g.pathLossAntideriv₁_hasDerivAt α) hc₁ fun d hd ↦ by
          dsimp only
          rw [g.condInterferingDistancePdf_nonoverlapping hreg hd.1.le,
            ite_eq_right (by push Not; exact ⟨hd₀_lo.trans hd.1.le,
              hd.2.trans_le (hreg.trans g.maxAltitude_lt_outerHorizonDist.le)⟩),
            ite_eq_left hd.2]
          field_simp [hV, hden]
      have h2' := h2 hd1.le le_rfl hreg le_rfl
      have h4' := h4 (hd1.le.trans hreg) hreg le_rfl g.maxAltitude_lt_outerHorizonDist.le
      refine ⟨(h1.1.trans h2'.1).trans h4'.1, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.1.trans h2'.1) h4'.1,
        ← intervalIntegral.integral_add_adjacent_intervals h1.1 h2'.1, h1.2, h2'.2, h4'.2]
    · rw [ite_eq_right hd1]; push Not at hd1
      by_cases hd2 : d₀ < g.maxAltitude
      · rw [ite_eq_left hd2]
        have h2' := h2 le_rfl hd1 hd2.le le_rfl
        have h4' := h4 hd2.le hreg le_rfl g.maxAltitude_lt_outerHorizonDist.le
        refine ⟨h2'.1.trans h4'.1, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals h2'.1 h4'.1, h2'.2, h4'.2]
      · rw [ite_eq_right hd2]; push Not at hd2
        exact h4 le_rfl (hreg.trans hd2) hd2 hd₀_hi.le
  · rw [ite_eq_right hreg]; push Not at hreg
    have h3 {a b : ℝ} (hd₀_a : d₀ ≤ a) (ha : g.maxAltitude ≤ a) (hab : a ≤ b)
        (hb : b ≤ g.innerHorizonDist) :=
      g.ftc_cond_subinterval α hd₀_lo hd₀_a hab (g.pathLossAntideriv₃_hasDerivAt α) hc₃
        fun d hd ↦ by
          dsimp only
          rw [g.condInterferingDistancePdf_overlapping hreg (hd₀_a.trans hd.1.le),
            ite_eq_right (by push Not; exact ⟨hd₀_lo.trans (hd₀_a.trans hd.1.le),
              (lt_of_lt_of_le hd.2 hb).trans_le g.innerHorizonDist_le_outerHorizonDist⟩),
            ite_eq_right (not_lt.mpr (ha.trans hd.1.le)), ite_eq_left (lt_of_lt_of_le hd.2 hb)]
          field_simp [hV, hden]
    by_cases hd1 : d₀ < g.maxAltitude
    · rw [ite_eq_left hd1]
      have h1 := g.ftc_cond_subinterval α hd₀_lo le_rfl hd1.le
        (g.pathLossAntideriv₁_hasDerivAt α) hc₁ fun d hd ↦ by
          dsimp only
          rw [g.condInterferingDistancePdf_overlapping hreg hd.1.le,
            ite_eq_right (by push Not; exact ⟨hd₀_lo.trans hd.1.le,
              hd.2.trans g.maxAltitude_lt_outerHorizonDist⟩),
            ite_eq_left hd.2]
          field_simp [hV, hden]
      have h3' := h3 hd1.le le_rfl hreg.le le_rfl
      have h4' := h4 (hd1.le.trans hreg.le) le_rfl hreg.le g.innerHorizonDist_le_outerHorizonDist
      refine ⟨(h1.1.trans h3'.1).trans h4'.1, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.1.trans h3'.1) h4'.1,
        ← intervalIntegral.integral_add_adjacent_intervals h1.1 h3'.1, h1.2, h3'.2, h4'.2]
    · rw [ite_eq_right hd1]; push Not at hd1
      by_cases hd2 : d₀ < g.innerHorizonDist
      · rw [ite_eq_left hd2]
        have h3' := h3 le_rfl hd1 hd2.le le_rfl
        have h4' := h4 hd2.le le_rfl hreg.le g.innerHorizonDist_le_outerHorizonDist
        refine ⟨h3'.1.trans h4'.1, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals h3'.1 h4'.1, h3'.2, h4'.2]
      · rw [ite_eq_right hd2]; push Not at hd2
        exact h4 le_rfl hd2 (hreg.le.trans hd2) hd₀_hi.le

/-- Exact fundamental-theorem-of-calculus evaluation of the conditional interfering path loss
$\mathcal{L}(d_0)$ across all exponent regimes and both altitude regimes
(`Beamforming_Design_20`–`27`). -/
theorem condInterferingPathLoss_eq_closedForm (g : NetworkGeometry)
    (hlt : g.minAltitude < g.maxAltitude) {d₀ : ℝ}
    (hd₀_lo : g.minAltitude ≤ d₀) (hd₀_hi : d₀ < g.outerHorizonDist) (α : ℝ) :
    g.condInterferingPathLoss α d₀ =
      g.closedFormPathLossIntegral α d₀ / (g.visibleShellVolume * (1 - g.distanceCdf d₀)) := by
  have hden : g.visibleShellVolume * (1 - g.distanceCdf d₀) ≠ 0 :=
    ne_of_gt (mul_pos (g.visibleShellVolume_pos hlt)
      (sub_pos.mpr (g.distanceCdf_lt_one_of_lt hlt hd₀_hi)))
  have hmul := (g.ftc_cond_pieces hlt hd₀_lo hd₀_hi α).2
  rw [intervalIntegral.integral_const_mul, ← condInterferingPathLoss_def] at hmul
  exact (eq_div_iff hden).mpr (by linarith)

/-- Strict positivity $\mathcal{L}(d_0) > 0$ of the normalized conditional interfering path loss
for every $d_0 \in [H_1, \tilde{H}_2)$ and $\alpha \in \mathbb{R}$ when $H_1 < H_2$. -/
theorem condInterferingPathLoss_pos (g : NetworkGeometry) (hlt : g.minAltitude < g.maxAltitude)
    {d₀ : ℝ} (hd₀_lo : g.minAltitude ≤ d₀) (hd₀_hi : d₀ < g.outerHorizonDist) (α : ℝ) :
    0 < g.condInterferingPathLoss α d₀ := by
  have hV : 0 < g.visibleShellVolume := g.visibleShellVolume_pos hlt
  have hden_pos : 0 < g.visibleShellVolume * (1 - g.distanceCdf d₀) :=
    mul_pos hV (sub_pos.mpr (g.distanceCdf_lt_one_of_lt hlt hd₀_hi))
  have hfull_int := (g.ftc_cond_pieces hlt hd₀_lo hd₀_hi α).1
  suffices hnum : 0 < ∫ d in d₀..g.outerHorizonDist, g.visibleShellVolume *
      (1 - g.distanceCdf d₀) * (d ^ (-α) * g.condInterferingDistancePdf d₀ d) by
    rw [intervalIntegral.integral_const_mul, ← condInterferingPathLoss_def] at hnum
    exact pos_of_mul_pos_right hnum hden_pos.le
  set u := max d₀ (max g.innerHorizonDist g.maxAltitude)
  have hd₀_u : d₀ ≤ u := le_max_left _ _
  have hu_lt : u < g.outerHorizonDist := max_lt hd₀_hi
    (max_lt (g.innerHorizonDist_lt_outerHorizonDist hlt) g.maxAltitude_lt_outerHorizonDist)
  have hu_ge : max g.innerHorizonDist g.maxAltitude ≤ u := le_max_right _ _
  have hu_mem : u ∈ uIcc d₀ g.outerHorizonDist :=
    uIcc_of_le hd₀_hi.le ▸ mem_Icc.mpr ⟨hd₀_u, hu_lt.le⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hfull_int.mono_set (uIcc_subset_uIcc_left hu_mem))
    (hfull_int.mono_set (uIcc_subset_uIcc_right hu_mem))
  have hnonneg₁ : 0 ≤ ∫ d in d₀..u, g.visibleShellVolume * (1 - g.distanceCdf d₀) *
      (d ^ (-α) * g.condInterferingDistancePdf d₀ d) :=
    intervalIntegral.integral_nonneg hd₀_u fun d hd ↦ mul_nonneg hden_pos.le (mul_nonneg
      (Real.rpow_nonneg (le_trans (le_trans g.minAltitude_pos.le hd₀_lo) hd.1) _)
      (g.condInterferingDistancePdf_nonneg d₀ d))
  set m := (u + g.outerHorizonDist) / 2
  have hum : u < m := by dsimp [m]; linarith
  have hm_lt : m < g.outerHorizonDist := by dsimp [m]; linarith
  have hu_pos : 0 < u := lt_of_lt_of_le g.maxAltitude_pos ((le_max_right _ _).trans hu_ge)
  have hm_pos : 0 < m := lt_trans hu_pos hum
  have hm_mem : m ∈ uIcc u g.outerHorizonDist :=
    uIcc_of_le hu_lt.le ▸ mem_Icc.mpr ⟨hum.le, hm_lt.le⟩
  have hur_int := hfull_int.mono_set (uIcc_subset_uIcc_right hu_mem)
  have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals
    (hur_int.mono_set (uIcc_subset_uIcc_left hm_mem))
    (hur_int.mono_set (uIcc_subset_uIcc_right hm_mem))
  have hnonneg₂ : 0 ≤ ∫ d in m..g.outerHorizonDist, g.visibleShellVolume * (1 - g.distanceCdf d₀) *
      (d ^ (-α) * g.condInterferingDistancePdf d₀ d) :=
    intervalIntegral.integral_nonneg hm_lt.le fun d hd ↦ mul_nonneg hden_pos.le (mul_nonneg
      (Real.rpow_nonneg (le_trans hm_pos.le hd.1) _) (g.condInterferingDistancePdf_nonneg d₀ d))
  set rmin := min (u ^ (-α)) (m ^ (-α))
  have hrmin_pos : 0 < rmin :=
    lt_min (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_pos_of_pos hm_pos _)
  set c := rmin * ((Real.pi * u / g.earthRadius) * (g.outerHorizonDist - m) * g.outerHorizonDist)
  have hc_pos : 0 < c := by
    have hRe := g.earthRadius_pos; have hsub : 0 < g.outerHorizonDist - m := sub_pos.mpr hm_lt
    have hht2 : 0 < g.outerHorizonDist := g.outerHorizonDist_pos; positivity
  have hlow_int : ∫ d in u..m, c ≤ ∫ d in u..m, g.visibleShellVolume * (1 - g.distanceCdf d₀) *
      (d ^ (-α) * g.condInterferingDistancePdf d₀ d) := by
    refine intervalIntegral.integral_mono_on hum.le intervalIntegrable_const
      (hur_int.mono_set (uIcc_subset_uIcc_left hm_mem)) fun d hd ↦ ?_
    have hd_pos : 0 < d := lt_of_lt_of_le hu_pos hd.1
    have hpdf := g.condPdf_branch₄ hlt (hd₀_u.trans hd.1) (lt_of_le_of_lt hd.2 hm_lt)
      ((le_max_left _ _).trans (hu_ge.trans hd.1)) ((le_max_right _ _).trans (hu_ge.trans hd.1))
    have hr_le : rmin ≤ d ^ (-α) := by
      rcases le_total (-α) 0 with hα | hα
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hd_pos hd.2 hα)
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow hu_pos.le hd.1 hα)
    have hRe := g.earthRadius_pos
    have hsub_m : 0 ≤ g.outerHorizonDist - m := by linarith
    have hsub_d : 0 ≤ g.outerHorizonDist - d := by linarith [hd.2]
    have hht2 : 0 ≤ g.outerHorizonDist := g.outerHorizonDist_nonneg
    have hpoly_le :
        (Real.pi * u / g.earthRadius) * (g.outerHorizonDist - m) * g.outerHorizonDist ≤
          (Real.pi * d / g.earthRadius) * (g.outerHorizonDist - d) * (g.outerHorizonDist + d) := by
      have h1 : Real.pi * u / g.earthRadius ≤ Real.pi * d / g.earthRadius := by
        gcongr; exact hd.1
      have h2 : g.outerHorizonDist - m ≤ g.outerHorizonDist - d := by linarith [hd.2]
      have h3 : g.outerHorizonDist ≤ g.outerHorizonDist + d := by linarith
      exact mul_le_mul (mul_le_mul h1 h2 hsub_m (by positivity)) h3 hht2
        (mul_nonneg (by positivity) hsub_d)
    have hrearr :
        g.visibleShellVolume * (1 - g.distanceCdf d₀) *
            (d ^ (-α) * g.condInterferingDistancePdf d₀ d) =
          d ^ (-α) * ((Real.pi * d / g.earthRadius) * (g.outerHorizonDist - d) *
            (g.outerHorizonDist + d)) := by
      calc g.visibleShellVolume * (1 - g.distanceCdf d₀) *
            (d ^ (-α) * g.condInterferingDistancePdf d₀ d)
          = d ^ (-α) * (g.visibleShellVolume * (1 - g.distanceCdf d₀) *
              g.condInterferingDistancePdf d₀ d) := by ring
        _ = _ := by rw [hpdf]; field_simp [ne_of_gt hRe]; ring
    rw [hrearr]; dsimp only [c]
    exact mul_le_mul hr_le hpoly_le (by positivity) (le_of_lt (Real.rpow_pos_of_pos hd_pos _))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow_int
  have hpos_um : 0 < (m - u) * c := mul_pos (sub_pos.mpr hum) hc_pos
  linarith

/-- Disproof showing that for $\alpha = 4$ on $[\tilde{H}_1, H_2)$, the unnormalized lower-limit
antiderivative $-2\pi / d_0$ printed in (`Beamforming_Design_24`) is strictly negative, whereas
the normalized conditional path loss $\mathcal{L}(d_0)$ is strictly positive. -/
theorem source_unnormalized_lowerLimit_neg (g : NetworkGeometry)
    (hlt : g.minAltitude < g.maxAltitude) {d₀ : ℝ}
    (hd₀_lo : g.minAltitude ≤ d₀) (hd₀_hi : d₀ < g.outerHorizonDist) :
    g.pathLossAntideriv₂ 4 d₀ = -2 * Real.pi * (1 / d₀) ∧
      -2 * Real.pi * (1 / d₀) < 0 ∧
      0 < g.condInterferingPathLoss 4 d₀ := by
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le g.minAltitude_pos hd₀_lo
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨by unfold pathLossAntideriv₂; norm_num, ?_,
    g.condInterferingPathLoss_pos hlt hd₀_lo hd₀_hi 4⟩
  have hpos : 0 < 2 * Real.pi * (1 / d₀) := by positivity
  linarith

end NetworkGeometry

/-! ### Interfering Channel Covariance Matrix (`Theorem_3`, `Beamforming_Design_19`) -/

/-- Average number of interfering satellites $|\mathcal{A}'| = (|\mathcal{A}| - 1) P_{\mathrm{I}}$
located in the visible shell $\Omega'$ (`Appendix_C_2`). -/
noncomputable def avgVisibleInterferers (g : NetworkGeometry) (numSats : ℕ) (d₀ : ℝ) : ℝ :=
  ((numSats : ℝ) - 1) * g.interferingSatVisibleProb d₀

lemma avgVisibleInterferers_def (g : NetworkGeometry) (numSats : ℕ) (d₀ : ℝ) :
    avgVisibleInterferers g numSats d₀ = ((numSats : ℝ) - 1) * g.interferingSatVisibleProb d₀ := by
  rfl

lemma avgVisibleInterferers_nonneg (g : NetworkGeometry) {numSats : ℕ} (hnum : 1 ≤ numSats)
    (d₀ : ℝ) : 0 ≤ avgVisibleInterferers g numSats d₀ := by
  rw [avgVisibleInterferers_def]
  exact mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hnum))
    (g.interferingSatVisibleProb_nonneg d₀)

/-- Single-interferer baseband covariance matrix
$\mathbb{E}[\mathbf{h}^{(l)}\mathbf{h}^{(l)\mathsf{H}}]$ (`Appendix_C_1`). -/
noncomputable def singleInterfererCovMatrix {M N : ℕ} (g : NetworkGeometry)
    (rainAtten antennaGain wavelength α d₀ : ℝ)
    (q : Fin M → Fin N → ℂ) (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  (((rainAtten * antennaGain * (wavelength / (4 * Real.pi)) ^ 2 *
      g.condInterferingPathLoss α d₀ / 4 : ℝ) : ℂ)) •
    (waveguideBlockMatrix q * hadamardIdentity (C * Cᴴ) * (waveguideBlockMatrix q)ᴴ)

/-- Interfering-satellite baseband channel covariance matrix $\mathbf{R}_{\mathrm{I}}'$
(`Theorem_3`, `Beamforming_Design_19`). -/
noncomputable def interferingChannelCovMatrix {M N : ℕ} (g : NetworkGeometry) (numSats : ℕ)
    (rainAtten antennaGain wavelength α d₀ : ℝ)
    (q : Fin M → Fin N → ℂ) (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  (((rainAtten * antennaGain * (wavelength / (4 * Real.pi)) ^ 2 *
      avgVisibleInterferers g numSats d₀ * g.condInterferingPathLoss α d₀ / 4 : ℝ) : ℂ)) •
    (waveguideBlockMatrix q * hadamardIdentity (C * Cᴴ) * (waveguideBlockMatrix q)ᴴ)

/-- `Theorem_3` (`Beamforming_Design_19`, `Appendix_C_1`–`3`): factorization of the aggregate
interfering baseband covariance matrix $\mathbf{R}_{\mathrm{I}}'$ as
$|\mathcal{A}'| \cdot \mathbb{E}[\mathbf{h}^{(l)}\mathbf{h}^{(l)\mathsf{H}}]$ and expansion in
terms of the uniform-phase second-moment Hadamard product. -/
theorem theorem_3_interfering_covariance_eq {M N : ℕ} (g : NetworkGeometry) (numSats : ℕ)
    (rainAtten antennaGain wavelength α d₀ : ℝ)
    (q : Fin M → Fin N → ℂ) (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    interferingChannelCovMatrix g numSats rainAtten antennaGain wavelength α d₀ q C =
        ((avgVisibleInterferers g numSats d₀ : ℝ) : ℂ) •
          singleInterfererCovMatrix g rainAtten antennaGain wavelength α d₀ q C ∧
      interferingChannelCovMatrix g numSats rainAtten antennaGain wavelength α d₀ q C =
        (((rainAtten * antennaGain * (wavelength / (4 * Real.pi)) ^ 2 *
            (((numSats : ℝ) - 1) * g.interferingSatVisibleProb d₀) *
            g.condInterferingPathLoss α d₀ : ℝ) : ℂ)) •
          (waveguideBlockMatrix q *
            (lorentzianPhaseSecondMomentMatrix (Fin M × Fin N) ⊙ (C * Cᴴ)) *
            (waveguideBlockMatrix q)ᴴ) ∧
      interferingChannelCovMatrix g numSats rainAtten antennaGain wavelength α d₀ q C =
        (((rainAtten * antennaGain * (wavelength / (4 * Real.pi)) ^ 2 *
            (((numSats : ℝ) - 1) * g.interferingSatVisibleProb d₀) *
            g.condInterferingPathLoss α d₀ / 4 : ℝ) : ℂ)) •
          (waveguideBlockMatrix q * ((C * Cᴴ) + (C * Cᴴ) ⊙ 1) *
            (waveguideBlockMatrix q)ᴴ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold interferingChannelCovMatrix singleInterfererCovMatrix
    rw [smul_smul]; congr 1; push_cast; ring
  · unfold interferingChannelCovMatrix
    have heq : lorentzianPhaseSecondMomentMatrix (Fin M × Fin N) ⊙ (C * Cᴴ) =
        Matrix.of (fun j k ↦
          lorentzianPhaseSecondMomentMatrix (Fin M × Fin N) j k * (C * Cᴴ) j k) := rfl
    rw [heq, expectedDiagLorentzianConj_eq_quarter_hadamardIdentity (C * Cᴴ),
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, avgVisibleInterferers_def]
    congr 1; push_cast; ring
  · unfold interferingChannelCovMatrix
    rw [hadamardIdentity_def, avgVisibleInterferers_def]

/-- Positive semidefiniteness of the interfering-satellite covariance matrix
$\mathbf{R}_{\mathrm{I}}'$ under physically non-negative link parameters and constellation
size $|\mathcal{A}| \ge 1$ for $d_0 \in [H_1, \tilde{H}_2)$. -/
theorem interferingChannelCovMatrix_posSemidef {M N : ℕ} (g : NetworkGeometry) (numSats : ℕ)
    (rainAtten antennaGain wavelength α d₀ : ℝ)
    (q : Fin M → Fin N → ℂ) (C : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (hrain : 0 ≤ rainAtten) (hgain : 0 ≤ antennaGain) (hnum : 1 ≤ numSats)
    (hlt : g.minAltitude < g.maxAltitude)
    (hd₀_lo : g.minAltitude ≤ d₀) (hd₀_hi : d₀ < g.outerHorizonDist) :
    (interferingChannelCovMatrix g numSats rainAtten antennaGain
      wavelength α d₀ q C).PosSemidef := by
  unfold interferingChannelCovMatrix
  have hpi : 0 ≤ (wavelength / (4 * Real.pi)) ^ 2 := sq_nonneg _
  have havg : 0 ≤ avgVisibleInterferers g numSats d₀ := avgVisibleInterferers_nonneg g hnum d₀
  have hpl : 0 ≤ g.condInterferingPathLoss α d₀ :=
    le_of_lt (g.condInterferingPathLoss_pos hlt hd₀_lo hd₀_hi α)
  have hcoeff :
      0 ≤ rainAtten * antennaGain * (wavelength / (4 * Real.pi)) ^ 2 *
        avgVisibleInterferers g numSats d₀ * g.condInterferingPathLoss α d₀ / 4 := by
    positivity
  have hmat :
      (waveguideBlockMatrix q * hadamardIdentity (C * Cᴴ) * (waveguideBlockMatrix q)ᴴ).PosSemidef :=
    (conjTranspose_mul_self_hadamardIdentity_posSemidef C).mul_mul_conjTranspose_same
      (waveguideBlockMatrix q)
  exact hmat.smul (by exact_mod_cast hcoeff)

/-- Joint non-vacuity witness on the simulation parameters of Table I (`\label{Table_Simulation}`:
$R_{\mathrm{e}} = 6371, H_1 = 160, H_2 = 2000, |\mathcal{A}| = 720, M = 4, N = 8, \alpha = 2$),
verifying that all hypotheses of Theorems 1–3 and Corollaries 1–3 hold simultaneously. -/
theorem tableOne_nonvacuity_witness :
    ∃ (g : NetworkGeometry) (d₀ : ℝ) (q : Fin 4 → Fin 8 → ℂ)
      (C : Matrix (Fin 4 × Fin 8) (Fin 4 × Fin 8) ℂ),
      g.earthRadius = 6371 ∧ g.minAltitude = 160 ∧ g.maxAltitude = 2000 ∧
      g.minAltitude < g.maxAltitude ∧ g.innerHorizonDist ≤ g.maxAltitude ∧
      g.minAltitude ≤ d₀ ∧ d₀ < g.outerHorizonDist ∧
      (∫ d in g.minAltitude..g.outerHorizonDist, g.distancePdf d = 1) ∧
      0 < g.singleSatVisibleProb ∧ 0 < g.servingSatVisibleProb 720 ∧
      g.servingSatVisibleProb 720 < 1 ∧ 0 < g.interferingSatVisibleProb d₀ ∧
      g.interferingSatVisibleProb d₀ ≤ 1 ∧
      (∫ d in d₀..g.outerHorizonDist, g.condInterferingDistancePdf d₀ d = 1) ∧
      0 < g.condInterferingPathLoss 2 d₀ ∧ 0 < avgVisibleInterferers g 720 d₀ ∧
      (interferingChannelCovMatrix g 720 1 1 1 2 d₀ q C).PosSemidef := by
  let g : NetworkGeometry :=
    { earthRadius := 6371, minAltitude := 160, maxAltitude := 2000,
      earthRadius_pos := by norm_num, minAltitude_pos := by norm_num,
      altitude_le := by norm_num }
  have hlt : g.minAltitude < g.maxAltitude := by norm_num [g]
  have hreg : g.innerHorizonDist ≤ g.maxAltitude := by
    have hsq : g.innerHorizonDist ^ 2 ≤ g.maxAltitude ^ 2 := by
      rw [g.innerHorizonDist_sq]; norm_num [g]
    nlinarith [g.innerHorizonDist_nonneg, g.maxAltitude_pos]
  have hd₀_lo : g.minAltitude ≤ (1500 : ℝ) := by norm_num [g]
  have hd₀_hi : (1500 : ℝ) < g.outerHorizonDist :=
    lt_trans (by norm_num [g] : (1500 : ℝ) < g.maxAltitude) g.maxAltitude_lt_outerHorizonDist
  have hp1 : 0 < g.singleSatVisibleProb := g.singleSatVisibleProb_pos hlt
  have hp1_le : g.singleSatVisibleProb ≤ 1 / 2 := g.singleSatVisibleProb_le_half
  have hps_pos : 0 < g.servingSatVisibleProb 720 := by
    rw [g.servingSatVisibleProb_def]
    have h1 : 0 ≤ 1 - g.singleSatVisibleProb := sub_nonneg.mpr (hp1_le.trans (by norm_num))
    have h2 : 1 - g.singleSatVisibleProb < 1 := sub_lt_self 1 hp1
    exact sub_pos.mpr (pow_lt_one₀ h1 h2 (by decide))
  have hpi_pos : 0 < g.interferingSatVisibleProb 1500 := by
    rw [g.interferingSatVisibleProb_def]
    have hV := g.visibleShellVolume_pos hlt
    have hVT := g.visibleShellVolume_le_half_totalShellVolume
    have hcdf := g.distanceCdf_lt_one_of_lt hlt hd₀_hi
    have hnum : 0 < g.visibleShellVolume - g.visibleShellVolume * g.distanceCdf 1500 := by nlinarith
    exact div_pos hnum (by linarith)
  have havg_pos : 0 < avgVisibleInterferers g 720 1500 := by
    rw [avgVisibleInterferers_def]
    have h719 : (0 : ℝ) < (720 : ℕ) - 1 := by norm_num
    exact mul_pos h719 hpi_pos
  refine ⟨g, 1500, fun _ _ ↦ 1, 1, rfl, rfl, rfl, hlt, hreg, hd₀_lo, hd₀_hi,
    g.integral_distancePdf_eq_one hlt, hp1, hps_pos, g.servingSatVisibleProb_lt_one hlt 720,
    hpi_pos, g.interferingSatVisibleProb_le_one 1500,
    g.integral_condInterferingDistancePdf_eq_one hlt hd₀_lo hd₀_hi,
    g.condInterferingPathLoss_pos hlt hd₀_lo hd₀_hi 2, havg_pos,
    interferingChannelCovMatrix_posSemidef g 720 1 1 1 2 1500 _ _
      zero_le_one zero_le_one (by decide) hlt hd₀_lo hd₀_hi⟩

end Papers.arxiv_2501_04164
