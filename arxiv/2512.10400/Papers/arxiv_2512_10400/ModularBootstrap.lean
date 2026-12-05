module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Downing, Jesper Lykke Jacobsen,
   Rongvoram Nivesvivat, Sylvain Ribault, Hubert Saleur, "Reflecting boundary conditions in
   critical loop models", arXiv:2512.10400 (v3), https://arxiv.org/abs/2512.10400. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_10400/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Papers.arxiv_2512_10400.BulkStructure
public import Papers.arxiv_2512_10400.DiscOnePoint

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Modular Bootstrap on the Annulus for Critical Loop Models

Formalization of Section 3.4 (`sec:modular`, `diag_bdy.tex`, lines 974–1038) and Section 2.3
(`\eqref{tab:bndry fields}`, line 501) of *Reflecting boundary conditions in critical loop models*
(`diag_bdy.tex`, `arXiv:2512.10400v3`), under standard Lean axioms.

## Main declarations

* Virasoro characters & `S`-transformation: `virasoroChar`, `degVirasoroChar`, `eta_modular_S`,
  `integrable_cos_mul_virasoroChar_S`, `virasoroChar_modular_S`.
* Annulus partition & spectral density: `annulusPartition`, `annulusPartition_eq_series_ratio`,
  `spectralDensitySummand`, `spectralDensityPartial`, `spectralDensity`,
  `summable_annulusPartition`, `annulusPartition_eq_tsum_integral_spectralDensity`,
  `annulusPartition_partial_eq_integral_spectralDensity`,
  `annulusPartition_eq_integral_spectralDensity`, `annulusPartition_hypotheses_nonvacuous`.
* Distributional Poisson-summation pairing (`\eqref{eq:delta}`, line 1013): `gaussianTest`,
  `deltaSum_pairing`.
* Trig & discrete annulus: `sin_mul_sin_div_sin_eq_sum`, `sin_mul_sin_div_sin_nat_eq_sum`,
  `annulusPartition_discrete_right`, `annulusPartition_discrete_both`, `degBdySpectrum`,
  `mem_degBdySpectrum_iff_bounds`, `mem_degBdySpectrum_iff_half_add_one`,
  `annulusPartition_discrete_diag`.

## Source correspondence

* Section 2.3 (`sec:bndry fields`, `diag_bdy.tex`, lines 494–508): `\eqref{tab:bndry fields}`
  (line 501, degenerate boundary field condition `S ≥ (s + 1) / 2`, proved equivalent to
  `degBdySpectrum S` in `mem_degBdySpectrum_iff_half_add_one`).
* Section 3.4 (`sec:modular`, `diag_bdy.tex`, lines 974–1038): `\eqref{zsisi}`, `\eqref{zbulk}`,
  character `S`-transformation (lines 1003–1005), `\eqref{eq:rho}` (partial-sum convergence; `ρ` is
  not in `L¹`), `\eqref{eq:delta}` (lines 1012–1014, paired against `gaussianTest` in
  `deltaSum_pairing`), trigonometric sum identities (lines 1016–1020), `Z_{σ₁,S₂}`
  (lines 1022–1024), `\eqref{zss}` (lines 1026–1029), and `\eqref{ss}` (line 1034, matching
  `\eqref{tab:bndry fields}` at line 501).

## Formalization notes

* The Gaussian Poisson-summation identity `deltaSum_pairing` and the exact discrete annulus
  `S`-transformation identities (`annulusPartition_discrete_right`,
  `annulusPartition_discrete_both`, `annulusPartition_discrete_diag`) take `{β : ℝ} (hβ : 0 < β)`,
  which guarantees Gaussian and theta-series convergence uniformly for all `τ : UpperHalfPlane`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_10400

open Filter MeasureTheory
open scoped Real Topology

/-! ### Virasoro characters and modular S-transformation -/

/-- Virasoro character `χ_P(τ) = exp(2πi τ P²) / η(τ)` on the upper half-plane. -/
def virasoroChar (P : ℂ) (τ : UpperHalfPlane) : ℂ :=
  Complex.exp (2 * ↑π * Complex.I * (τ : ℂ) * P ^ 2) / ModularForm.eta (τ : ℂ)

/-- Defining equation for `virasoroChar`. -/
theorem virasoroChar_def : virasoroChar = fun (P : ℂ) (τ : UpperHalfPlane) ↦
    Complex.exp (2 * ↑π * Complex.I * (τ : ℂ) * P ^ 2) / ModularForm.eta (τ : ℂ) := by rfl

/-- Evaluation formula for `virasoroChar`. -/
@[simp] theorem virasoroChar_apply (P : ℂ) (τ : UpperHalfPlane) : virasoroChar P τ =
    Complex.exp (2 * ↑π * Complex.I * (τ : ℂ) * P ^ 2) / ModularForm.eta (τ : ℂ) := by rfl

/-- Degenerate Virasoro character `χ^d_{\langle r,s\rangle} = χ_{P_{(r,s)}} - χ_{P_{(r,-s)}}`. -/
def degVirasoroChar (β r s : ℂ) (τ : UpperHalfPlane) : ℂ :=
  virasoroChar (kacMomentum β r s) τ - virasoroChar (kacMomentum β r (-s)) τ

/-- Defining equation for `degVirasoroChar`. -/
theorem degVirasoroChar_def : degVirasoroChar = fun (β r s : ℂ) (τ : UpperHalfPlane) ↦
    virasoroChar (kacMomentum β r s) τ - virasoroChar (kacMomentum β r (-s)) τ := by rfl

/-- Evaluation formula for `degVirasoroChar`. -/
@[simp] theorem degVirasoroChar_apply (β r s : ℂ) (τ : UpperHalfPlane) :
    degVirasoroChar β r s τ =
      virasoroChar (kacMomentum β r s) τ - virasoroChar (kacMomentum β r (-s)) τ := by rfl

/-- Virasoro characters are even in the momentum `P`. -/
theorem virasoroChar_neg (P : ℂ) (τ : UpperHalfPlane) :
    virasoroChar (-P) τ = virasoroChar P τ := by simp only [virasoroChar_apply, neg_sq]

/-- Degenerate Virasoro characters vanish at `r = 0`. -/
theorem degVirasoroChar_zero_left (β s : ℂ) (τ : UpperHalfPlane) :
    degVirasoroChar β 0 s τ = 0 := by
  rw [degVirasoroChar_apply, show kacMomentum β 0 (-s) = -kacMomentum β 0 s by
    simp only [kacMomentum_apply]; ring, virasoroChar_neg, sub_self]

/-- Negating `r` negates the degenerate Virasoro character. -/
theorem degVirasoroChar_neg_left (β r s : ℂ) (τ : UpperHalfPlane) :
    degVirasoroChar β (-r) s τ = -degVirasoroChar β r s τ := by
  rw [degVirasoroChar_apply, degVirasoroChar_apply,
    show kacMomentum β (-r) s = -kacMomentum β r (-s) by simp only [kacMomentum_apply]; ring,
    kacMomentum_neg, virasoroChar_neg, virasoroChar_neg]; ring

/-- Negating `s` negates the degenerate Virasoro character. -/
theorem degVirasoroChar_neg_right (β r s : ℂ) (τ : UpperHalfPlane) :
    degVirasoroChar β r (-s) τ = -degVirasoroChar β r s τ := by
  rw [degVirasoroChar_apply, degVirasoroChar_apply, neg_neg]; ring

private lemma cpow_half_mul_ofReal_pos {w : ℂ} (hw : 0 < w.re) {c : ℝ} (hc : 0 < c) :
    (w * (c : ℂ)) ^ (1 / 2 : ℂ) = w ^ (1 / 2 : ℂ) * (Real.sqrt c : ℂ) := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hw0 (Complex.ofReal_ne_zero.mpr hc.ne')),
    Complex.cpow_def_of_ne_zero hw0, mul_comm w (c : ℂ), Complex.log_ofReal_mul hc hw0, add_mul,
    Complex.exp_add, mul_comm, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hc, Complex.ofReal_exp,
    Complex.ofReal_mul]; norm_num

/-- Dedekind eta modular `S`-transformation `η(-1/τ) = (-iτ)^{1/2} η(τ)`. -/
theorem eta_modular_S (τ : UpperHalfPlane) :
    ModularForm.eta ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * ModularForm.eta (τ : ℂ) := by
  have he := ModularForm.eta_comp_eq_csqrt_I_inv τ.im_pos
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at he
  have hsqrtI : (Complex.sqrt Complex.I)⁻¹ = Complex.sqrt (-Complex.I) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [Complex.sqrt_I, Complex.sqrt_neg_I, mul_assoc, mul_left_comm (1 + Complex.I),
      ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    ring_nf; rw [Complex.I_sq]; norm_num
  have hmI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hlog : Complex.log (-Complex.I * (τ : ℂ)) =
      Complex.log (-Complex.I) + Complex.log (τ : ℂ) := by
    refine Complex.log_mul hmI (UpperHalfPlane.ne_zero τ) ?_
    have h2 : 0 ≤ Complex.arg (τ : ℂ) := Complex.arg_of_im_pos τ.im_pos ▸ Real.arccos_nonneg _
    have h3 : Complex.arg (τ : ℂ) < π := Complex.arg_lt_pi_iff.mpr (Or.inr τ.im_pos.ne')
    exact ⟨by linarith [Complex.arg_neg_I], by linarith [Complex.arg_neg_I]⟩
  have hcpow : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) =
      Complex.sqrt (-Complex.I) * Complex.sqrt (τ : ℂ) := by
    rw [Complex.sqrt, Complex.sqrt, show (2⁻¹ : ℂ) = 1 / 2 by norm_num,
      Complex.cpow_def_of_ne_zero (mul_ne_zero hmI (UpperHalfPlane.ne_zero τ)),
      Complex.cpow_def_of_ne_zero hmI,
      Complex.cpow_def_of_ne_zero (UpperHalfPlane.ne_zero τ), hlog, add_mul, Complex.exp_add]
  rw [show ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) = -1 / (τ : ℂ) by
      rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, neg_div, one_div, inv_neg],
    he, hsqrtI, ← mul_assoc, hcpow]

private lemma re_neg_two_pi_I_S_smul_pos (τ : UpperHalfPlane) :
    0 < (-2 * (π : ℂ) * Complex.I * ((ModularGroup.S • τ : UpperHalfPlane) : ℂ)).re := by
  rw [show (-2 * (π : ℂ) * Complex.I * ((ModularGroup.S • τ : UpperHalfPlane) : ℂ)).re =
    2 * π * (ModularGroup.S • τ).im by simp [Complex.mul_re, Complex.I_re, Complex.I_im]]
  exact mul_pos (mul_pos two_pos Real.pi_pos) (ModularGroup.S • τ).im_pos

private lemma cos_mul_virasoroChar_S_eq (P : ℂ) (τ : UpperHalfPlane) (P' : ℝ) :
    Complex.cos (4 * ↑π * P * P') * virasoroChar P' (ModularGroup.S • τ) =
      (Complex.exp (Complex.I * (4 * ↑π * P) * P') * Complex.exp (-(-2 * (π : ℂ) * Complex.I *
          ((ModularGroup.S • τ : UpperHalfPlane) : ℂ)) * (P' : ℂ) ^ 2) +
        Complex.exp (Complex.I * (-4 * ↑π * P) * P') * Complex.exp (-(-2 * (π : ℂ) * Complex.I *
          ((ModularGroup.S • τ : UpperHalfPlane) : ℂ)) * (P' : ℂ) ^ 2)) /
        (2 * ModularForm.eta ((ModularGroup.S • τ : UpperHalfPlane) : ℂ)) := by
  rw [virasoroChar_apply, Complex.cos,
    show 4 * ↑π * P * (P' : ℂ) * Complex.I = Complex.I * (4 * ↑π * P) * P' by ring,
    show -(4 * ↑π * P * (P' : ℂ)) * Complex.I = Complex.I * (-4 * ↑π * P) * P' by ring,
    show 2 * ↑π * Complex.I * ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) * (P' : ℂ) ^ 2 =
      -(-2 * (π : ℂ) * Complex.I * ((ModularGroup.S • τ : UpperHalfPlane) : ℂ)) *
        (P' : ℂ) ^ 2 by ring]; ring

private lemma integrable_exp_mul_cexp_neg {b : ℂ} (hb : 0 < b.re) (t : ℂ) :
    Integrable fun x : ℝ ↦ Complex.exp (Complex.I * t * x) * Complex.exp (-b * (x : ℂ) ^ 2) :=
  (integrable_cexp_quadratic hb (Complex.I * t) 0).congr (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [← Complex.exp_add]; congr 1; ring)

/-- Integrability of `P' ↦ cos(4π P P') χ_{P'}(-1/τ)` on `ℝ`. -/
theorem integrable_cos_mul_virasoroChar_S (P : ℂ) (τ : UpperHalfPlane) :
    Integrable fun P' : ℝ ↦
      Complex.cos (4 * ↑π * P * P') * virasoroChar P' (ModularGroup.S • τ) :=
  (((integrable_exp_mul_cexp_neg (re_neg_two_pi_I_S_smul_pos τ) (4 * ↑π * P)).add
    (integrable_exp_mul_cexp_neg (re_neg_two_pi_I_S_smul_pos τ) (-4 * ↑π * P))).div_const
    (2 * ModularForm.eta ((ModularGroup.S • τ : UpperHalfPlane) : ℂ))).congr
    (Filter.Eventually.of_forall fun P' ↦ (cos_mul_virasoroChar_S_eq P τ P').symm)

/-- Modular `S`-transformation of the Virasoro character. -/
theorem virasoroChar_modular_S (P : ℂ) (τ : UpperHalfPlane) :
    virasoroChar P τ = (Real.sqrt 2 : ℂ) *
      ∫ P' : ℝ, Complex.cos (4 * ↑π * P * P') * virasoroChar P' (ModularGroup.S • τ) := by
  let Sτ : ℂ := ((ModularGroup.S • τ : UpperHalfPlane) : ℂ)
  let b : ℂ := -2 * ↑π * Complex.I * Sτ
  have hb : 0 < b.re := re_neg_two_pi_I_S_smul_pos τ
  have hτ_ne : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hS : Sτ = -(τ : ℂ)⁻¹ := by
    simp only [Sτ, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg]
  have hw_re : 0 < (-Complex.I * (τ : ℂ)).re := by simpa [Complex.mul_re] using τ.im_pos
  have hw0 : (-Complex.I * (τ : ℂ)) ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hw_re; exact hw_re.false
  simp_rw [cos_mul_virasoroChar_S_eq P τ]
  rw [integral_div, integral_add (integrable_exp_mul_cexp_neg hb _)
    (integrable_exp_mul_cexp_neg hb _), fourierIntegral_gaussian hb (4 * ↑π * P),
    fourierIntegral_gaussian hb (-4 * ↑π * P),
    show -(-4 * ↑π * P) ^ 2 / (4 * b) = -(4 * ↑π * P) ^ 2 / (4 * b) by ring,
    show -(4 * ↑π * P) ^ 2 / (4 * b) = 2 * ↑π * Complex.I * (τ : ℂ) * P ^ 2 by
      simp only [b, hS]; field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hτ_ne]
      rw [Complex.I_sq]; ring,
    show (↑π / b) ^ (1 / 2 : ℂ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt 2 : ℂ) by
      rw [show ↑π / b = (-Complex.I * (τ : ℂ)) * ((2⁻¹ : ℝ) : ℂ) by
          simp only [b, hS, Complex.ofReal_inv, Complex.ofReal_ofNat]
          field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hτ_ne]; rw [Complex.I_sq]; ring,
        cpow_half_mul_ofReal_pos hw_re (by norm_num : (0 : ℝ) < 2⁻¹), Real.sqrt_inv,
        Complex.ofReal_inv, ← div_eq_mul_inv], eta_modular_S τ, virasoroChar_apply]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos),
    Complex.cpow_ne_zero_iff.mpr (Or.inl hw0), ModularForm.eta_ne_zero τ.im_pos]; norm_num

/-! ### Annulus partition function and spectral density -/

/-- Annulus partition function `Z_{σ₁,σ₂}(τ)` in the bulk channel. -/
def annulusPartition (β P₀ σ₁ σ₂ : ℂ) (τ : UpperHalfPlane) : ℂ :=
  -(Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹)) *
    ∑' n : ℤ, (Complex.sin (4 * ↑π * σ₁ * (P₀ + β⁻¹ * n)) *
        Complex.sin (4 * ↑π * σ₂ * (P₀ + β⁻¹ * n))) / (Complex.sin (2 * ↑π * β * (P₀ + β⁻¹ * n)) *
          Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n))) * virasoroChar (P₀ + β⁻¹ * n) τ

/-- Defining equation for `annulusPartition`. -/
theorem annulusPartition_def : annulusPartition = fun (β P₀ σ₁ σ₂ : ℂ) (τ : UpperHalfPlane) ↦
    -(Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹)) *
      ∑' n : ℤ, (Complex.sin (4 * ↑π * σ₁ * (P₀ + β⁻¹ * n)) *
        Complex.sin (4 * ↑π * σ₂ * (P₀ + β⁻¹ * n))) / (Complex.sin (2 * ↑π * β * (P₀ + β⁻¹ * n)) *
          Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n))) * virasoroChar (P₀ + β⁻¹ * n) τ := by rfl

/-- Evaluation formula for `annulusPartition`. -/
@[simp] theorem annulusPartition_apply (β P₀ σ₁ σ₂ : ℂ) (τ : UpperHalfPlane) :
    annulusPartition β P₀ σ₁ σ₂ τ = -(Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹)) *
      ∑' n : ℤ, (Complex.sin (4 * ↑π * σ₁ * (P₀ + β⁻¹ * n)) * Complex.sin (4 * ↑π * σ₂ *
        (P₀ + β⁻¹ * n))) / (Complex.sin (2 * ↑π * β * (P₀ + β⁻¹ * n)) *
          Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n))) * virasoroChar (P₀ + β⁻¹ * n) τ := by rfl

/-- Equivalence between the bulk annulus series and the disc-1-point / sphere-2-point series. -/
theorem annulusPartition_eq_series_ratio (β P₀ σ₁ σ₂ : ℂ) (τ : UpperHalfPlane) :
    annulusPartition β P₀ σ₁ σ₂ τ = ∑' n : ℤ,
      (discOnePoint σ₁ (P₀ + β⁻¹ * n) * discOnePoint σ₂ (P₀ + β⁻¹ * n)) /
        sphereTwoPoint β (P₀ + β⁻¹ * n) * virasoroChar (P₀ + β⁻¹ * n) τ := by
  rw [annulusPartition_apply, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by
    rw [discOnePoint_apply, discOnePoint_apply, sphereTwoPoint_apply, div_neg,
      div_div_eq_mul_div]; ring

/-- Summand of the boundary spectral density. -/
def spectralDensitySummand (β P₀ σ₁ σ₂ : ℂ) (P' : ℝ) (n : ℤ) : ℂ :=
  (Complex.sin (4 * ↑π * σ₁ * (P₀ + β⁻¹ * n)) *
    Complex.sin (4 * ↑π * σ₂ * (P₀ + β⁻¹ * n))) /
    Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n)) * Complex.cos (4 * ↑π * (P₀ + β⁻¹ * n) * P')

/-- Defining equation for `spectralDensitySummand`. -/
theorem spectralDensitySummand_def : spectralDensitySummand = fun (β P₀ σ₁ σ₂ : ℂ) (P' : ℝ)
    (n : ℤ) ↦ (Complex.sin (4 * ↑π * σ₁ * (P₀ + β⁻¹ * n)) *
    Complex.sin (4 * ↑π * σ₂ * (P₀ + β⁻¹ * n))) / Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n)) *
    Complex.cos (4 * ↑π * (P₀ + β⁻¹ * n) * P') := by rfl

/-- Evaluation formula for `spectralDensitySummand`. -/
@[simp] theorem spectralDensitySummand_apply (β P₀ σ₁ σ₂ : ℂ) (P' : ℝ) (n : ℤ) :
    spectralDensitySummand β P₀ σ₁ σ₂ P' n =
      (Complex.sin (4 * ↑π * σ₁ * (P₀ + β⁻¹ * n)) * Complex.sin (4 * ↑π * σ₂ * (P₀ + β⁻¹ * n))) /
        Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n)) *
        Complex.cos (4 * ↑π * (P₀ + β⁻¹ * n) * P') := by rfl

/-- Finite truncation of the boundary spectral density over `s : Finset ℤ`. -/
def spectralDensityPartial (β P₀ σ₁ σ₂ : ℂ) (s : Finset ℤ) (P' : ℝ) : ℂ :=
  -((Real.sqrt 2 : ℂ) * Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹) /
    Complex.sin (2 * ↑π * P₀ * β)) * ∑ n ∈ s, spectralDensitySummand β P₀ σ₁ σ₂ P' n

/-- Defining equation for `spectralDensityPartial`. -/
theorem spectralDensityPartial_def : spectralDensityPartial =
    fun (β P₀ σ₁ σ₂ : ℂ) (s : Finset ℤ) (P' : ℝ) ↦
      -((Real.sqrt 2 : ℂ) * Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹) /
        Complex.sin (2 * ↑π * P₀ * β)) * ∑ n ∈ s, spectralDensitySummand β P₀ σ₁ σ₂ P' n := by rfl

/-- Evaluation formula for `spectralDensityPartial`. -/
@[simp] theorem spectralDensityPartial_apply (β P₀ σ₁ σ₂ : ℂ) (s : Finset ℤ) (P' : ℝ) :
    spectralDensityPartial β P₀ σ₁ σ₂ s P' =
      -((Real.sqrt 2 : ℂ) * Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹) /
        Complex.sin (2 * ↑π * P₀ * β)) * ∑ n ∈ s, spectralDensitySummand β P₀ σ₁ σ₂ P' n := by rfl

/-- Formal boundary spectral density `ρ_{σ₁,σ₂}(P')`. -/
def spectralDensity (β P₀ σ₁ σ₂ : ℂ) (P' : ℝ) : ℂ :=
  -((Real.sqrt 2 : ℂ) * Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹) /
    Complex.sin (2 * ↑π * P₀ * β)) * ∑' n : ℤ, spectralDensitySummand β P₀ σ₁ σ₂ P' n

/-- Defining equation for `spectralDensity`. -/
theorem spectralDensity_def : spectralDensity = fun (β P₀ σ₁ σ₂ : ℂ) (P' : ℝ) ↦
    -((Real.sqrt 2 : ℂ) * Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹) /
      Complex.sin (2 * ↑π * P₀ * β)) * ∑' n : ℤ, spectralDensitySummand β P₀ σ₁ σ₂ P' n := by rfl

/-- Evaluation formula for `spectralDensity`. -/
@[simp] theorem spectralDensity_apply (β P₀ σ₁ σ₂ : ℂ) (P' : ℝ) :
    spectralDensity β P₀ σ₁ σ₂ P' = -((Real.sqrt 2 : ℂ) * Complex.sin (↑π * β ^ 2) *
      Complex.sin (↑π * (β ^ 2)⁻¹) / Complex.sin (2 * ↑π * P₀ * β)) *
      ∑' n : ℤ, spectralDensitySummand β P₀ σ₁ σ₂ P' n := by rfl

private lemma sin_two_pi_beta_add_int {β : ℂ} (hβ : β ≠ 0) (P₀ : ℂ) (n : ℤ) :
    Complex.sin (2 * ↑π * β * (P₀ + β⁻¹ * n)) = Complex.sin (2 * ↑π * P₀ * β) := by
  rw [show 2 * ↑π * β * (P₀ + β⁻¹ * n) = 2 * ↑π * P₀ * β + n * (2 * ↑π) by field_simp [hβ],
    Complex.sin_add_int_mul_two_pi]

private lemma summable_exp_quadratic_int {a : ℂ} (ha : a.re < 0) (b c : ℂ) :
    Summable fun n : ℤ ↦ Complex.exp (a * (n : ℂ) ^ 2 + b * (n : ℂ) + c) :=
  ((summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)) (by
    simpa [Function.comp_def] using (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact
      ha b (-2)).isBigO.comp_tendsto Int.tendsto_coe_cofinite)).mul_right
      (Complex.exp c)).congr fun n ↦ (Complex.exp_add _ _).symm

private lemma complex_sin_eq_exp_sub (z : ℂ) :
    Complex.sin z = (Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I)) /
      (2 * Complex.I) := by
  rw [Complex.sin]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring

private lemma complex_sin_mul_eq (a b : ℂ) :
    Complex.sin a * b = (Complex.exp (a * Complex.I) * b - Complex.exp (-a * Complex.I) * b) /
      (2 * Complex.I) := by rw [complex_sin_eq_exp_sub]; ring

private lemma sin_four_pi_mul (q P w : ℂ) :
    Complex.sin (4 * ↑π * q * P) * w =
      (Complex.exp (4 * ↑π * Complex.I * q * P) * w -
        Complex.exp (4 * ↑π * Complex.I * (-q) * P) * w) / (2 * Complex.I) := by
  rw [complex_sin_mul_eq, show 4 * ↑π * q * P * Complex.I = 4 * ↑π * Complex.I * q * P by ring,
    show -(4 * ↑π * q * P) * Complex.I = 4 * ↑π * Complex.I * (-q) * P by ring]

private lemma summable_sin_mul_sin_mul_exp {a : ℂ} (ha : a.re < 0) (b c u₁ v₁ u₂ v₂ : ℂ) :
    Summable fun n : ℤ ↦ Complex.sin (u₁ * n + v₁) * Complex.sin (u₂ * n + v₂) *
      Complex.exp (a * (n : ℂ) ^ 2 + b * n + c) := by
  have hs : ∀ s₁ s₂ : ℂ, Summable fun n : ℤ ↦ Complex.exp (s₁ * ((u₁ * n + v₁) * Complex.I)) *
      Complex.exp (s₂ * ((u₂ * n + v₂) * Complex.I)) *
      Complex.exp (a * (n : ℂ) ^ 2 + b * n + c) :=
    fun s₁ s₂ ↦ (summable_exp_quadratic_int ha (b + s₁ * u₁ * Complex.I + s₂ * u₂ * Complex.I)
      (c + s₁ * v₁ * Complex.I + s₂ * v₂ * Complex.I)).congr fun n ↦ by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  refine (((((hs 1 1).sub (hs 1 (-1))).sub (hs (-1) 1)).add (hs (-1) (-1))).div_const
    ((2 * Complex.I) * (2 * Complex.I))).congr fun n ↦ ?_
  rw [complex_sin_eq_exp_sub, complex_sin_eq_exp_sub]; simp only [one_mul, neg_mul]; ring

/-- Summability of the bulk-channel series for `annulusPartition` when
`Im(τ β⁻²) > 0` and `(sin(2π β⁻¹ (P₀ + β⁻¹ n)))⁻¹` is uniformly bounded. -/
theorem summable_annulusPartition {β P₀ σ₁ σ₂ : ℂ} {τ : UpperHalfPlane}
    (hβ : β ≠ 0) (him : 0 < ((τ : ℂ) * (β ^ 2)⁻¹).im)
    (hbd : ∃ C : ℝ, ∀ n : ℤ, ‖(Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n)))⁻¹‖ ≤ C) :
    Summable fun n : ℤ ↦ (Complex.sin (4 * ↑π * σ₁ * (P₀ + β⁻¹ * n)) *
        Complex.sin (4 * ↑π * σ₂ * (P₀ + β⁻¹ * n))) /
        (Complex.sin (2 * ↑π * β * (P₀ + β⁻¹ * n)) *
          Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n))) * virasoroChar (P₀ + β⁻¹ * n) τ := by
  obtain ⟨C, hC⟩ := hbd
  let a : ℂ := 2 * ↑π * Complex.I * ((τ : ℂ) * (β ^ 2)⁻¹)
  have ha : a.re < 0 := by
    rw [show a.re = -(2 * π * ((τ : ℂ) * (β ^ 2)⁻¹).im) by
      simp [a, Complex.mul_re, Complex.I_re, Complex.I_im], neg_lt_zero]
    exact mul_pos (mul_pos two_pos Real.pi_pos) him
  refine Summable.of_norm_bounded ((summable_sin_mul_sin_mul_exp ha
    (4 * ↑π * Complex.I * (τ : ℂ) * P₀ * β⁻¹) (2 * ↑π * Complex.I * (τ : ℂ) * P₀ ^ 2)
    (4 * ↑π * σ₁ * β⁻¹) (4 * ↑π * σ₁ * P₀) (4 * ↑π * σ₂ * β⁻¹)
    (4 * ↑π * σ₂ * P₀)).norm.mul_left
    (‖(Complex.sin (2 * ↑π * P₀ * β) * ModularForm.eta (τ : ℂ))⁻¹‖ * C)) fun n ↦ ?_
  rw [virasoroChar_apply, sin_two_pi_beta_add_int hβ,
    show 4 * ↑π * σ₁ * (P₀ + β⁻¹ * n) = 4 * ↑π * σ₁ * β⁻¹ * n + 4 * ↑π * σ₁ * P₀ by ring,
    show 4 * ↑π * σ₂ * (P₀ + β⁻¹ * n) = 4 * ↑π * σ₂ * β⁻¹ * n + 4 * ↑π * σ₂ * P₀ by ring,
    show 2 * ↑π * Complex.I * (τ : ℂ) * (P₀ + β⁻¹ * n) ^ 2 = a * (n : ℂ) ^ 2 +
      4 * ↑π * Complex.I * (τ : ℂ) * P₀ * β⁻¹ * n + 2 * ↑π * Complex.I * (τ : ℂ) * P₀ ^ 2 by
      simp [a]; ring]
  simp only [div_eq_mul_inv, mul_inv, norm_mul, norm_inv]
  have hCn := hC n; rw [norm_inv] at hCn
  calc _ = (‖Complex.sin (2 * ↑π * P₀ * β)‖⁻¹ * ‖ModularForm.eta (τ : ℂ)‖⁻¹) *
        ‖Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n))‖⁻¹ *
        (‖Complex.sin (4 * ↑π * σ₁ * β⁻¹ * n + 4 * ↑π * σ₁ * P₀)‖ *
          ‖Complex.sin (4 * ↑π * σ₂ * β⁻¹ * n + 4 * ↑π * σ₂ * P₀)‖ *
          ‖Complex.exp (a * (n : ℂ) ^ 2 + 4 * ↑π * Complex.I * (τ : ℂ) * P₀ * β⁻¹ * n +
            2 * ↑π * Complex.I * (τ : ℂ) * P₀ ^ 2)‖) := by ring
    _ ≤ (‖Complex.sin (2 * ↑π * P₀ * β)‖⁻¹ * ‖ModularForm.eta (τ : ℂ)‖⁻¹) * C * _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCn (by positivity)) (by positivity)
    _ = _ := by ring

private lemma annulusPartition_term_eq_integral {β P₀ σ₁ σ₂ : ℂ} (τ : UpperHalfPlane)
    (hβ : β ≠ 0) (n : ℤ) :
    -(Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹)) *
      ((Complex.sin (4 * ↑π * σ₁ * (P₀ + β⁻¹ * n)) * Complex.sin (4 * ↑π * σ₂ * (P₀ + β⁻¹ * n))) /
        (Complex.sin (2 * ↑π * β * (P₀ + β⁻¹ * n)) *
          Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n))) * virasoroChar (P₀ + β⁻¹ * n) τ) =
      ∫ P' : ℝ, -((Real.sqrt 2 : ℂ) * Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹) /
          Complex.sin (2 * ↑π * P₀ * β)) *
          spectralDensitySummand β P₀ σ₁ σ₂ P' n * virasoroChar P' (ModularGroup.S • τ) := by
  rw [virasoroChar_modular_S (P₀ + β⁻¹ * n) τ, sin_two_pi_beta_add_int hβ,
    ← mul_assoc _ (Real.sqrt 2 : ℂ), ← mul_assoc, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun P' ↦ by
    simp only [spectralDensitySummand_apply]; ring)

/-- Termwise modular `S`-representation of `annulusPartition` via `spectralDensitySummand`. -/
theorem annulusPartition_eq_tsum_integral_spectralDensity {β P₀ σ₁ σ₂ : ℂ} (τ : UpperHalfPlane)
    (hβ : β ≠ 0) :
    annulusPartition β P₀ σ₁ σ₂ τ = ∑' n : ℤ, ∫ P' : ℝ,
      -((Real.sqrt 2 : ℂ) * Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹) /
        Complex.sin (2 * ↑π * P₀ * β)) *
        spectralDensitySummand β P₀ σ₁ σ₂ P' n * virasoroChar P' (ModularGroup.S • τ) := by
  rw [annulusPartition_apply, ← tsum_mul_left]
  exact tsum_congr fun n ↦ annulusPartition_term_eq_integral τ hβ n

/-- Finite-truncation integral identity for `spectralDensityPartial`. -/
theorem annulusPartition_partial_eq_integral_spectralDensity {β P₀ σ₁ σ₂ : ℂ}
    (τ : UpperHalfPlane) (hβ : β ≠ 0) (s : Finset ℤ) :
    -(Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹)) *
      ∑ n ∈ s, (Complex.sin (4 * ↑π * σ₁ * (P₀ + β⁻¹ * n)) *
          Complex.sin (4 * ↑π * σ₂ * (P₀ + β⁻¹ * n))) /
          (Complex.sin (2 * ↑π * β * (P₀ + β⁻¹ * n)) *
            Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n))) * virasoroChar (P₀ + β⁻¹ * n) τ =
      ∫ P' : ℝ, spectralDensityPartial β P₀ σ₁ σ₂ s P' *
        virasoroChar P' (ModularGroup.S • τ) := by
  rw [Finset.mul_sum]; simp_rw [annulusPartition_term_eq_integral τ hβ]
  let c : ℤ → ℂ := fun n ↦ -((Real.sqrt 2 : ℂ) * Complex.sin (↑π * β ^ 2) *
    Complex.sin (↑π * (β ^ 2)⁻¹) / Complex.sin (2 * ↑π * P₀ * β)) *
    ((Complex.sin (4 * ↑π * σ₁ * (P₀ + β⁻¹ * n)) * Complex.sin (4 * ↑π * σ₂ * (P₀ + β⁻¹ * n))) /
      Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n)))
  rw [← integral_finsetSum s fun n _ ↦ ((integrable_cos_mul_virasoroChar_S (P₀ + β⁻¹ * n)
    τ).const_mul (c n)).congr (Filter.Eventually.of_forall fun P' ↦ by
      simp only [c, spectralDensitySummand_apply]; ring)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun P' ↦ by
    simp only [spectralDensityPartial_apply, Finset.sum_mul, Finset.mul_sum])

/-- Distributional/partial-sum convergence of the boundary-channel spectral-density integral to
`annulusPartition`. -/
theorem annulusPartition_eq_integral_spectralDensity {β P₀ σ₁ σ₂ : ℂ} {τ : UpperHalfPlane}
    (hβ : β ≠ 0) (him : 0 < ((τ : ℂ) * (β ^ 2)⁻¹).im)
    (hbd : ∃ C : ℝ, ∀ n : ℤ, ‖(Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n)))⁻¹‖ ≤ C) :
    Tendsto (fun s : Finset ℤ ↦
        ∫ P' : ℝ, spectralDensityPartial β P₀ σ₁ σ₂ s P' * virasoroChar P' (ModularGroup.S • τ))
      atTop (𝓝 (annulusPartition β P₀ σ₁ σ₂ τ)) := by
  have h := ((summable_annulusPartition (σ₁ := σ₁) (σ₂ := σ₂) hβ him hbd).mul_left
    (-(Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹)))).hasSum
  rw [tsum_mul_left, ← annulusPartition_apply] at h
  exact h.congr fun s ↦ by
    rw [← Finset.mul_sum, annulusPartition_partial_eq_integral_spectralDensity τ hβ s]

/-- Concrete intended-domain witness inhabiting all nonvanishing, imaginary-part, and boundedness
hypotheses for the bulk-channel and spectral-density annulus identities. -/
theorem annulusPartition_hypotheses_nonvacuous :
    let β : ℂ := (2 : ℂ) / 3; let P₀ : ℂ := (1 : ℂ) / 4
    let τ : UpperHalfPlane := ⟨Complex.I, by simp⟩
    β ≠ 0 ∧ 0 < ((τ : ℂ) * (β ^ 2)⁻¹).im ∧ Complex.sin (↑π * β ^ 2) ≠ 0 ∧
      Complex.sin (↑π * (β ^ 2)⁻¹) ≠ 0 ∧ Complex.sin (2 * ↑π * P₀ * β) ≠ 0 ∧
      (∀ n : ℤ, Complex.sin (2 * ↑π * β * (P₀ + β⁻¹ * n)) ≠ 0) ∧
      (∀ n : ℤ, Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n)) ≠ 0) ∧
      (∃ C : ℝ, ∀ n : ℤ, ‖(Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n)))⁻¹‖ ≤ C) := by
  intro β P₀ τ
  have hβ : β ≠ 0 := by norm_num [β]
  have hreal_ne : ∀ r : ℝ, 0 < r → r < π → Complex.sin (r : ℂ) ≠ 0 := fun r hr0 hrpi h0 ↦ by
    rw [← Complex.ofReal_sin, Complex.ofReal_eq_zero] at h0
    exact (Real.sin_pos_of_pos_of_lt_pi hr0 hrpi).ne' h0
  have hsin0 : Complex.sin (2 * ↑π * P₀ * β) ≠ 0 := by
    rw [show (2 * ↑π * P₀ * β : ℂ) = ((π / 3 : ℝ) : ℂ) by simp only [P₀, β]; push_cast; ring]
    exact hreal_ne _ (by positivity) (by linarith [Real.pi_pos])
  have habs_pi : ∀ (a : ℝ) (k : ℤ), |Real.sin (a + k * π)| = |Real.sin a| := fun a k ↦ by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show a + ((m + m : ℤ) : ℝ) * π = a + m * (2 * π) by push_cast; ring,
        Real.sin_add_int_mul_two_pi]
    · rw [show a + ((2 * m + 1 : ℤ) : ℝ) * π = a + π + m * (2 * π) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_add_pi, abs_neg]
  have hnorm_eq : ∀ n : ℤ, ‖Complex.sin (2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n))‖ = Real.sqrt 2 / 2 := by
    intro n
    rw [show 2 * ↑π * β⁻¹ * (P₀ + β⁻¹ * n) = (((3 * π / 4 : ℝ) + (n : ℝ) * (π / 2) : ℝ) : ℂ) +
        (2 * n : ℤ) * (2 * ↑π) by simp only [P₀, β]; push_cast; ring,
      Complex.sin_add_int_mul_two_pi, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show 3 * π / 4 + ((m + m : ℤ) : ℝ) * (π / 2) = 3 * π / 4 + (m : ℤ) * π by
        push_cast; ring, habs_pi, show 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four, abs_of_nonneg (by positivity)]
    · rw [show 3 * π / 4 + ((2 * m + 1 : ℤ) : ℝ) * (π / 2) = π / 4 + (m + 1 : ℤ) * π by
        push_cast; ring, habs_pi, Real.sin_pi_div_four, abs_of_nonneg (by positivity)]
  refine ⟨hβ, by simp only [τ, β]; norm_num,
    by rw [show (↑π * β ^ 2 : ℂ) = ((π * (4 / 9 : ℝ) : ℝ) : ℂ) by simp only [β]; push_cast; ring]
       exact hreal_ne _ (mul_pos Real.pi_pos (by norm_num)) (by linarith [Real.pi_pos]),
    by rw [show (↑π * (β ^ 2)⁻¹ : ℂ) = (((π / 4 : ℝ) : ℂ) + (1 : ℤ) * (2 * ↑π)) by
         simp only [β]; push_cast; ring, Complex.sin_add_int_mul_two_pi]
       exact hreal_ne _ (by positivity) (by linarith [Real.pi_pos]),
    hsin0, fun n ↦ by rw [sin_two_pi_beta_add_int hβ]; exact hsin0, fun n h0 ↦ by
      have hn := hnorm_eq n; rw [h0, norm_zero] at hn; linarith [Real.sqrt_pos.mpr two_pos],
    ⟨(Real.sqrt 2 / 2)⁻¹, fun n ↦ by rw [norm_inv, hnorm_eq n]⟩⟩

/-! ### Distributional Poisson-summation pairing (`\eqref{eq:delta}`) -/

/-- Gaussian test function `φ_t(P') = exp(-2π t P'²)` used for Poisson summation pairing. -/
def gaussianTest (t : ℝ) (P' : ℂ) : ℂ := Complex.exp (-2 * ↑π * (t : ℂ) * P' ^ 2)

/-- Defining equation for `gaussianTest`. -/
theorem gaussianTest_def : gaussianTest =
    fun (t : ℝ) (P' : ℂ) ↦ Complex.exp (-2 * ↑π * (t : ℂ) * P' ^ 2) := by rfl

/-- Evaluation formula for `gaussianTest`. -/
@[simp] theorem gaussianTest_apply (t : ℝ) (P' : ℂ) :
    gaussianTest t P' = Complex.exp (-2 * ↑π * (t : ℂ) * P' ^ 2) := by rfl

/-- Distributional Poisson-summation identity (`\eqref{eq:delta}`, `diag_bdy.tex:1013`) paired
against `gaussianTest t`. -/
theorem deltaSum_pairing {β : ℝ} (hβ : 0 < β) (P₀ : ℂ) {t : ℝ} (ht : 0 < t) :
    ∑' n : ℤ, ∫ P' : ℝ,
        Complex.exp (4 * ↑π * Complex.I * (P₀ + (β : ℂ)⁻¹ * n) * P') * gaussianTest t P' =
      ((β : ℂ) / 2) * ∑' r : ℤ,
        Complex.exp (-4 * ↑π * Complex.I * P₀ * kacMomentum β r 0) *
          gaussianTest t (-kacMomentum β r 0) := by
  let b : ℂ := 2 * ↑π * (t : ℂ); let a : ℂ := ((2 / (t * β ^ 2) : ℝ) : ℂ)
  let c : ℂ := -2 * P₀ / ((t : ℂ) * (β : ℂ))
  have hb : 0 < b.re := by rw [show b.re = 2 * π * t by simp [b]]; positivity
  have ha : 0 < a.re := by simp only [a, Complex.ofReal_re]; positivity
  have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  simp_rw [show ∀ n : ℤ, ∫ P' : ℝ, Complex.exp (4 * ↑π * Complex.I * (P₀ +
        (β : ℂ)⁻¹ * n) * P') * gaussianTest t P' = ((Real.sqrt (2 * t) : ℂ)⁻¹ *
      Complex.exp (-2 * ↑π * P₀ ^ 2 / t)) * Complex.exp (-↑π * a * (n : ℂ) ^ 2 +
        2 * ↑π * c * n) from fun n ↦ by
    rw [show (fun P' : ℝ ↦ Complex.exp (4 * ↑π * Complex.I * (P₀ + (β : ℂ)⁻¹ * n) * P') *
        gaussianTest t P') = fun P' : ℝ ↦ Complex.exp (Complex.I * (4 * ↑π * (P₀ +
        (β : ℂ)⁻¹ * n)) * P') * Complex.exp (-b * (P' : ℂ) ^ 2) by
      ext P'; simp only [gaussianTest_apply, b]; congr 2 <;> ring, fourierIntegral_gaussian hb _,
      show (↑π / b) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * t) : ℂ)⁻¹ by
        rw [show ↑π / b = (((2 * t)⁻¹ : ℝ) : ℂ) by simp only [b, Complex.ofReal_inv,
              Complex.ofReal_mul, Complex.ofReal_ofNat]; field_simp [Real.pi_ne_zero, ht.ne'],
          hh, ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow,
          Real.inv_rpow (by positivity), Complex.ofReal_inv],
      show -(4 * ↑π * (P₀ + (β : ℂ)⁻¹ * n)) ^ 2 / (4 * b) =
        (-2 * ↑π * P₀ ^ 2 / t) + (-↑π * a * (n : ℂ) ^ 2 + 2 * ↑π * c * n) by
        simp only [b, a, c]; push_cast; field_simp [Real.pi_ne_zero, ht.ne', hβ.ne']; ring,
      Complex.exp_add]; ring]
  rw [tsum_mul_left, Complex.tsum_exp_neg_quadratic ha c]
  have hpre : (Real.sqrt (2 * t) : ℂ)⁻¹ * (1 / a ^ (1 / 2 : ℂ)) = (β : ℂ) / 2 := by
    rw [show a ^ (1 / 2 : ℂ) = (Real.sqrt (2 / (t * β ^ 2)) : ℂ) by
        rw [hh, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow],
      one_div, ← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
      show 2 * t * (2 / (t * β ^ 2)) = (2 / β) ^ 2 by field_simp [ht.ne', hβ.ne'],
      Real.sqrt_sq (by positivity), Complex.ofReal_div, Complex.ofReal_ofNat, inv_div]
  rw [← mul_assoc, mul_right_comm _ (Complex.exp _), hpre, mul_assoc, ← tsum_mul_left]
  congr 1; rw [← (Equiv.neg ℤ).tsum_eq]; refine tsum_congr fun r ↦ ?_
  rw [Equiv.neg_apply, Int.cast_neg, kacMomentum_apply, gaussianTest_apply, ← Complex.exp_add,
    ← Complex.exp_add]; congr 1; simp only [a, c]; push_cast; field_simp [hβ.ne', ht.ne']
  ring_nf; simp only [Complex.I_sq]; ring

/-! ### Trigonometric identities -/

private lemma two_mul_sin_mul_sin (x y : ℂ) :
    2 * Complex.sin x * Complex.sin y = Complex.cos (y - x) - Complex.cos (y + x) := by
  rw [Complex.cos_sub, Complex.cos_add]; ring

/-- First trigonometric sum identity for `S₁ : ℂ`, `S₂ : ℕ`. -/
theorem sin_mul_sin_div_sin_eq_sum (S₁ : ℂ) (S₂ : ℕ) {x : ℂ} (hx : Complex.sin x ≠ 0) :
    Complex.sin (S₁ * x) * Complex.sin ((S₂ : ℂ) * x) / Complex.sin x =
      ∑ k ∈ Finset.range S₂, Complex.sin ((S₁ + (1 - (S₂ : ℂ) + 2 * k)) * x) := by
  have hsum : 2 * Complex.sin x *
      ∑ k ∈ Finset.range S₂, Complex.sin ((S₁ + (1 - (S₂ : ℂ) + 2 * k)) * x) =
      2 * Complex.sin (S₁ * x) * Complex.sin ((S₂ : ℂ) * x) := by
    rw [Finset.mul_sum]
    simp_rw [show ∀ k : ℕ, 2 * Complex.sin x * Complex.sin ((S₁ + (1 - (S₂ : ℂ) + 2 * k)) * x) =
      Complex.cos ((S₁ - S₂ + 2 * (k : ℂ)) * x) -
        Complex.cos ((S₁ - S₂ + 2 * ((k + 1 : ℕ) : ℂ)) * x) by
      intro k; rw [two_mul_sin_mul_sin]; congr 2 <;> push_cast <;> ring,
      Finset.sum_range_sub' (fun k : ℕ ↦ Complex.cos ((S₁ - S₂ + 2 * (k : ℂ)) * x)) S₂,
      show (S₁ - (S₂ : ℂ) + 2 * ((0 : ℕ) : ℂ)) * x = S₁ * x - S₂ * x by simp; ring,
      show (S₁ - (S₂ : ℂ) + 2 * (S₂ : ℂ)) * x = S₁ * x + S₂ * x by ring, two_mul_sin_mul_sin,
      show S₂ * x - S₁ * x = -(S₁ * x - S₂ * x) by ring, Complex.cos_neg, add_comm (S₂ * x)]
  rw [div_eq_iff hx]
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by rw [← mul_assoc, ← hsum]; ring)

/-- Second trigonometric sum identity for `S₁, S₂ : ℕ`. -/
theorem sin_mul_sin_div_sin_nat_eq_sum (S₁ S₂ : ℕ) {x : ℂ} (hx : Complex.sin x ≠ 0) :
    Complex.sin ((S₁ : ℂ) * x) * Complex.sin ((S₂ : ℂ) * x) / Complex.sin x =
      ∑ k ∈ Finset.range (min S₁ S₂),
        Complex.sin (((Int.natAbs ((S₁ : ℤ) - S₂) + 1 + 2 * k : ℕ) : ℂ) * x) := by
  rcases le_total S₂ S₁ with hle | hle
  · rw [sin_mul_sin_div_sin_eq_sum (S₁ : ℂ) S₂ hx, min_eq_right hle]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have habs : Int.natAbs ((S₁ : ℤ) - S₂) = S₁ - S₂ := by omega
    congr 2; push_cast [habs, hle]; ring
  · rw [mul_comm (Complex.sin ((S₁ : ℂ) * x)), sin_mul_sin_div_sin_eq_sum (S₂ : ℂ) S₁ hx,
      min_eq_left hle]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have habs : Int.natAbs ((S₁ : ℤ) - S₂) = S₂ - S₁ := by omega
    congr 2; push_cast [habs, hle]; ring

/-! ### Exact modular transformations of discrete annulus partition functions -/

private lemma re_two_pi_I_S_smul_half_beta_sq_neg {β : ℝ} (hβ : 0 < β) (τ : UpperHalfPlane) :
    (2 * (π : ℂ) * Complex.I * ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) *
      ((β : ℂ) / 2) ^ 2).re < 0 := by
  let r : ℝ := 2 * π * (β / 2) ^ 2
  have hre : (2 * (π : ℂ) * Complex.I * ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) *
      ((β : ℂ) / 2) ^ 2).re = -(r * (ModularGroup.S • τ).im) := by
    rw [show 2 * (π : ℂ) * Complex.I * ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) *
      ((β : ℂ) / 2) ^ 2 = (r : ℂ) * Complex.I * ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) by
      simp only [r]; push_cast; ring]; simp [Complex.mul_re]
  rw [hre, neg_lt_zero]; exact mul_pos (by positivity) (ModularGroup.S • τ).im_pos

private lemma summable_exp_mul_virasoroChar_S {β : ℝ} (hβ : 0 < β) (P₀ σ₁ s : ℂ)
    (τ : UpperHalfPlane) :
    Summable fun r : ℤ ↦ Complex.exp (2 * ↑π * Complex.I * r * P₀ * β) *
      virasoroChar (σ₁ + kacMomentum β r s) (ModularGroup.S • τ) := by
  let Sτ : ℂ := ((ModularGroup.S • τ : UpperHalfPlane) : ℂ)
  let q₀ : ℂ := σ₁ - (β : ℂ)⁻¹ * s / 2
  refine ((summable_exp_quadratic_int (re_two_pi_I_S_smul_half_beta_sq_neg hβ τ)
    (2 * ↑π * Complex.I * P₀ * β + 2 * ↑π * Complex.I * Sτ * q₀ * β)
    (2 * ↑π * Complex.I * Sτ * q₀ ^ 2)).div_const (ModularForm.eta Sτ)).congr fun r ↦ ?_
  rw [virasoroChar_apply, mul_div_assoc', ← Complex.exp_add]; congr 2
  rw [show σ₁ + kacMomentum β r s = q₀ + (β : ℂ) / 2 * r by
    rw [kacMomentum_apply]; simp only [q₀]; ring]; ring

private lemma tsum_exp_mul_virasoroChar {β : ℝ} (hβ : 0 < β) (P₀ q : ℂ) (τ : UpperHalfPlane) :
    ∑' n : ℤ, Complex.exp (4 * ↑π * Complex.I * q * (P₀ + (β : ℂ)⁻¹ * n)) *
        virasoroChar (P₀ + (β : ℂ)⁻¹ * n) τ =
      ((β : ℂ) / (Real.sqrt 2 : ℂ)) * ∑' r : ℤ, Complex.exp (2 * ↑π * Complex.I * r * P₀ * β) *
        virasoroChar (kacMomentum β r 0 - q) (ModularGroup.S • τ) := by
  have hS : ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) = -(τ : ℂ)⁻¹ := by
    simp only [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg]
  have hw_re : 0 < (-Complex.I * (τ : ℂ)).re := by simpa [Complex.mul_re] using τ.im_pos
  have hw0 : (-Complex.I * (τ : ℂ)) ≠ 0 :=
    fun h ↦ by rw [h, Complex.zero_re] at hw_re; exact hw_re.false
  let a : ℂ := (-Complex.I * (τ : ℂ)) * ((2 / β ^ 2 : ℝ) : ℂ)
  have ha : 0 < a.re := by
    rw [show a.re = (-Complex.I * (τ : ℂ)).re * (2 / β ^ 2) by
      simp only [a, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]]
    exact mul_pos hw_re (by positivity)
  let b : ℂ := 2 * Complex.I * (β : ℂ)⁻¹ * ((τ : ℂ) * P₀ + q)
  let E : ℂ := Complex.exp (2 * ↑π * Complex.I * (τ : ℂ) * P₀ ^ 2 + 4 * ↑π * Complex.I * q * P₀)
  simp_rw [show ∀ n : ℤ, Complex.exp (4 * ↑π * Complex.I * q * (P₀ + (β : ℂ)⁻¹ * n)) *
      virasoroChar (P₀ + (β : ℂ)⁻¹ * n) τ = ((ModularForm.eta (τ : ℂ))⁻¹ * E) *
        Complex.exp (-↑π * a * (n : ℂ) ^ 2 + 2 * ↑π * b * n) from fun n ↦ by
    rw [virasoroChar_apply, div_eq_mul_inv, ← mul_assoc,
      mul_comm _ (ModularForm.eta (τ : ℂ))⁻¹, ← Complex.exp_add,
      show 4 * ↑π * Complex.I * q * (P₀ + (β : ℂ)⁻¹ * n) + 2 * ↑π * Complex.I * (τ : ℂ) *
        (P₀ + (β : ℂ)⁻¹ * n) ^ 2 = (2 * ↑π * Complex.I * (τ : ℂ) * P₀ ^ 2 + 4 * ↑π * Complex.I *
        q * P₀) + (-↑π * a * (n : ℂ) ^ 2 + 2 * ↑π * b * n) by
        simp only [a, b]; push_cast; ring_nf, Complex.exp_add]; simp only [E]; ring]
  rw [tsum_mul_left, Complex.tsum_exp_neg_quadratic ha b]
  have hpref : (ModularForm.eta (τ : ℂ))⁻¹ * (1 / a ^ (1 / 2 : ℂ)) =
      ((β : ℂ) / (Real.sqrt 2 : ℂ)) *
        (ModularForm.eta ((ModularGroup.S • τ : UpperHalfPlane) : ℂ))⁻¹ := by
    rw [show a ^ (1 / 2 : ℂ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ) /
        (β : ℂ)) by rw [cpow_half_mul_ofReal_pos hw_re (by positivity), Real.sqrt_div
          two_pos.le, Real.sqrt_sq hβ.le, Complex.ofReal_div], eta_modular_S τ]
    field_simp [ModularForm.eta_ne_zero τ.im_pos, Complex.cpow_ne_zero_iff.mpr (Or.inl hw0),
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos),
      Complex.ofReal_ne_zero.mpr hβ.ne']
  simp only [← tsum_mul_left]; refine tsum_congr fun r ↦ ?_
  rw [mul_mul_mul_comm, hpref, mul_assoc]; congr 1
  rw [virasoroChar_apply, ← mul_div_assoc, div_eq_inv_mul _ (ModularForm.eta _)]; congr 1
  dsimp only [E]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
  rw [kacMomentum_apply, hS]; simp only [a, b]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hβ.ne', UpperHalfPlane.ne_zero τ, Complex.I_ne_zero]
  ring_nf; simp only [Complex.I_sq, show (Complex.I : ℂ) ^ 4 = 1 by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num]; ring

private lemma summable_exp_mul_virasoroChar {β : ℝ} (hβ : 0 < β) (P₀ q : ℂ)
    (τ : UpperHalfPlane) :
    Summable fun n : ℤ ↦ Complex.exp (4 * ↑π * Complex.I * q * (P₀ + (β : ℂ)⁻¹ * n)) *
      virasoroChar (P₀ + (β : ℂ)⁻¹ * n) τ := by
  let rβ : ℝ := 2 * π * (β⁻¹) ^ 2; let a : ℂ := (rβ : ℂ) * Complex.I * (τ : ℂ)
  have ha : a.re < 0 := by
    rw [show a.re = -(rβ * (τ : ℂ).im) by simp [a, Complex.mul_re], neg_lt_zero]
    exact mul_pos (by positivity) τ.im_pos
  refine ((summable_exp_quadratic_int ha
    (4 * ↑π * Complex.I * q * (β : ℂ)⁻¹ + 4 * ↑π * Complex.I * (τ : ℂ) * P₀ * (β : ℂ)⁻¹)
    (4 * ↑π * Complex.I * q * P₀ + 2 * ↑π * Complex.I * (τ : ℂ) * P₀ ^ 2)).div_const
    (ModularForm.eta (τ : ℂ))).congr fun n ↦ ?_
  rw [virasoroChar_apply, mul_div_assoc', ← Complex.exp_add]; congr 2; simp only [a, rβ]
  push_cast; ring

private lemma summable_sin_mul_virasoroChar {β : ℝ} (hβ : 0 < β) (P₀ q : ℂ)
    (τ : UpperHalfPlane) :
    Summable fun n : ℤ ↦ Complex.sin (4 * ↑π * q * (P₀ + (β : ℂ)⁻¹ * n)) *
      virasoroChar (P₀ + (β : ℂ)⁻¹ * n) τ :=
  (((summable_exp_mul_virasoroChar hβ P₀ q τ).sub
    (summable_exp_mul_virasoroChar hβ P₀ (-q) τ)).div_const (2 * Complex.I)).congr
    fun n ↦ by rw [sin_four_pi_mul]

private lemma tsum_sin_mul_virasoroChar_sub {β : ℝ} (hβ : 0 < β) (P₀ σ₁ s : ℂ)
    (τ : UpperHalfPlane) :
    ∑' n : ℤ, Complex.sin (4 * ↑π * (σ₁ - kacMomentum β 0 s) * (P₀ + (β : ℂ)⁻¹ * n)) *
        virasoroChar (P₀ + (β : ℂ)⁻¹ * n) τ =
      -((β : ℂ) / (Real.sqrt 2 : ℂ)) * ∑' r : ℤ, Complex.sin (2 * ↑π * r * P₀ * β) *
        virasoroChar (σ₁ + kacMomentum β r (-s)) (ModularGroup.S • τ) := by
  set q := σ₁ - kacMomentum β 0 s
  simp_rw [sin_four_pi_mul, tsum_div_const]
  rw [(summable_exp_mul_virasoroChar hβ P₀ q τ).tsum_sub
    (summable_exp_mul_virasoroChar hβ P₀ (-q) τ), tsum_exp_mul_virasoroChar hβ P₀ q τ,
    tsum_exp_mul_virasoroChar hβ P₀ (-q) τ, ← mul_sub]
  simp_rw [show ∀ r : ℤ, kacMomentum β r 0 - (-q) = σ₁ + kacMomentum β r (-s) by
    intro r; simp only [q, kacMomentum_apply]; ring]
  rw [show ∑' r : ℤ, Complex.exp (2 * ↑π * Complex.I * r * P₀ * β) *
        virasoroChar (kacMomentum β r 0 - q) (ModularGroup.S • τ) =
      ∑' r : ℤ, Complex.exp (-2 * ↑π * Complex.I * r * P₀ * β) *
        virasoroChar (σ₁ + kacMomentum β r (-s)) (ModularGroup.S • τ) by
    rw [← (Equiv.neg ℤ).tsum_eq]; refine tsum_congr fun r ↦ ?_
    rw [Equiv.neg_apply, Int.cast_neg, show kacMomentum β (-(r : ℤ) : ℂ) 0 - q =
      -(σ₁ + kacMomentum β r (-s)) by simp only [q, kacMomentum_apply]; ring, virasoroChar_neg]
    congr 2; congr 1; ring]
  rw [← ((summable_exp_mul_virasoroChar_S hβ (-P₀) σ₁ (-s) τ).congr fun r ↦ by
        congr 2; ring).tsum_sub (summable_exp_mul_virasoroChar_S hβ P₀ σ₁ (-s) τ), div_eq_mul_inv,
    mul_comm _ (2 * Complex.I)⁻¹, ← mul_assoc, mul_comm (2 * Complex.I)⁻¹,
    mul_assoc ((β : ℂ) / (Real.sqrt 2 : ℂ)), ← tsum_mul_left,
    neg_mul ((β : ℂ) / (Real.sqrt 2 : ℂ)), neg_mul_eq_mul_neg, ← tsum_neg]
  congr 1; refine tsum_congr fun r ↦ ?_
  rw [complex_sin_mul_eq, show 2 * ↑π * (r : ℂ) * P₀ * β * Complex.I =
      2 * ↑π * Complex.I * r * P₀ * β by ring, show -(2 * ↑π * (r : ℂ) * P₀ * β) * Complex.I =
      -2 * ↑π * Complex.I * r * P₀ * β by ring]; ring

private lemma natCast_sub_one_sub {N k : ℕ} (hk : k < N) :
    ((N - 1 - k : ℕ) : ℂ) = (N : ℂ) - 1 - k := by
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

/-- Exact modular `S`-transformation of the annulus partition function with one discrete
boundary (`σ₂ = P_{(0,S₂)}`). -/
theorem annulusPartition_discrete_right {β : ℝ} (hβ : 0 < β) (P₀ σ₁ : ℂ) (S₂ : ℕ)
    (τ : UpperHalfPlane)
    (hden : ∀ n : ℤ, Complex.sin (2 * ↑π * (β : ℂ)⁻¹ * (P₀ + (β : ℂ)⁻¹ * n)) ≠ 0) :
    annulusPartition β P₀ σ₁ (kacMomentum β 0 S₂) τ =
      -((β : ℂ) * Complex.sin (↑π * (β : ℂ) ^ 2) * Complex.sin (↑π * ((β : ℂ) ^ 2)⁻¹) /
          (Real.sqrt 2 * Complex.sin (2 * ↑π * P₀ * β))) *
        ∑ k ∈ Finset.range S₂, ∑' r : ℤ, Complex.sin (2 * ↑π * r * P₀ * β) *
          virasoroChar (σ₁ + kacMomentum β r (1 - (S₂ : ℂ) + 2 * k))
            (ModularGroup.S • τ) := by
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  let q : ℕ → ℂ := fun k ↦ σ₁ - kacMomentum β 0 (1 - (S₂ : ℂ) + 2 * k)
  rw [annulusPartition_apply]; simp_rw [show ∀ n : ℤ,
      (Complex.sin (4 * ↑π * σ₁ * (P₀ + (β : ℂ)⁻¹ * n)) *
        Complex.sin (4 * ↑π * kacMomentum β 0 S₂ * (P₀ + (β : ℂ)⁻¹ * n))) /
        (Complex.sin (2 * ↑π * β * (P₀ + (β : ℂ)⁻¹ * n)) *
          Complex.sin (2 * ↑π * (β : ℂ)⁻¹ * (P₀ + (β : ℂ)⁻¹ * n))) *
        virasoroChar (P₀ + (β : ℂ)⁻¹ * n) τ =
      -(Complex.sin (2 * ↑π * P₀ * β))⁻¹ * ∑ k ∈ Finset.range S₂,
        Complex.sin (4 * ↑π * q k * (P₀ + (β : ℂ)⁻¹ * n)) *
          virasoroChar (P₀ + (β : ℂ)⁻¹ * n) τ from fun n ↦ by
      rw [sin_two_pi_beta_add_int hβ_ne]
      let x : ℂ := 2 * ↑π * (β : ℂ)⁻¹ * (P₀ + (β : ℂ)⁻¹ * n)
      have htrig := sin_mul_sin_div_sin_eq_sum (2 * σ₁ * β) S₂ (hden n)
      rw [show ∑ k ∈ Finset.range S₂, Complex.sin ((2 * σ₁ * β + (1 - (S₂ : ℂ) + 2 * k)) * x) =
          ∑ k ∈ Finset.range S₂, Complex.sin (4 * ↑π * q k * (P₀ + (β : ℂ)⁻¹ * n)) from
        Finset.sum_congr rfl fun k _ ↦ congrArg Complex.sin
          (by simp only [q, x, kacMomentum_apply]; field_simp [hβ_ne]; ring)] at htrig
      rw [show 4 * ↑π * σ₁ * (P₀ + (β : ℂ)⁻¹ * n) = (2 * σ₁ * β) * x by
          simp only [x]; field_simp [hβ_ne]; ring,
        show 4 * ↑π * kacMomentum β 0 (S₂ : ℂ) * (P₀ + (β : ℂ)⁻¹ * n) = -((S₂ : ℂ) * x) by
          rw [kacMomentum_apply]; simp only [x]; ring, Complex.sin_neg,
        show Complex.sin (2 * σ₁ * β * x) * (-Complex.sin ((S₂ : ℂ) * x)) /
            (Complex.sin (2 * ↑π * P₀ * β) * Complex.sin x) =
          -(Complex.sin (2 * ↑π * P₀ * β))⁻¹ *
            (Complex.sin (2 * σ₁ * β * x) * Complex.sin ((S₂ : ℂ) * x) / Complex.sin x) by ring,
        htrig, mul_assoc, Finset.sum_mul],
    tsum_mul_left, Summable.tsum_finsetSum (s := Finset.range S₂)
      (fun k _ ↦ summable_sin_mul_virasoroChar hβ P₀ (q k) τ)]
  dsimp only [q]
  simp_rw [tsum_sin_mul_virasoroChar_sub hβ P₀ σ₁ _ τ, ← Finset.mul_sum, ← mul_assoc]
  rw [show -(Complex.sin (↑π * (β : ℂ) ^ 2) * Complex.sin (↑π * ((β : ℂ) ^ 2)⁻¹)) *
      -(Complex.sin (2 * ↑π * P₀ * β))⁻¹ * -((β : ℂ) / (Real.sqrt 2 : ℂ)) =
      -((β : ℂ) * Complex.sin (↑π * (β : ℂ) ^ 2) * Complex.sin (↑π * ((β : ℂ) ^ 2)⁻¹) /
        (Real.sqrt 2 * Complex.sin (2 * ↑π * P₀ * β))) by ring]
  congr 1; rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp_rw [show -(1 - (S₂ : ℂ) + 2 * ((S₂ - 1 - k : ℕ) : ℂ)) = 1 - (S₂ : ℂ) + 2 * k by
    rw [natCast_sub_one_sub (Finset.mem_range.mp hk)]; ring]

private lemma summable_sin_mul_virasoroChar_S_nat {β : ℝ} (hβ : 0 < β) (P₀ σ₁ s : ℂ)
    (τ : UpperHalfPlane) :
    Summable fun r : ℤ ↦ Complex.sin (2 * ↑π * r * P₀ * β) *
      virasoroChar (σ₁ + kacMomentum β r s) (ModularGroup.S • τ) := by
  refine (((summable_exp_mul_virasoroChar_S hβ P₀ σ₁ s τ).sub
    (summable_exp_mul_virasoroChar_S hβ (-P₀) σ₁ s τ)).div_const (2 * Complex.I)).congr fun r ↦ ?_
  rw [complex_sin_mul_eq, show 2 * ↑π * (r : ℂ) * P₀ * β * Complex.I =
      2 * ↑π * Complex.I * r * P₀ * β by ring, show -(2 * ↑π * (r : ℂ) * P₀ * β) * Complex.I =
      2 * ↑π * Complex.I * r * (-P₀) * β by ring]

private lemma tsum_sin_virasoroChar_eq_nat_deg {β : ℝ} (hβ : 0 < β) (P₀ s : ℂ)
    (τ : UpperHalfPlane) :
    ∑' r : ℤ, Complex.sin (2 * ↑π * r * P₀ * β) *
        virasoroChar (kacMomentum β r s) (ModularGroup.S • τ) =
      ∑' r : ℕ, Complex.sin (2 * ↑π * ((r + 1 : ℕ) : ℂ) * P₀ * β) *
        degVirasoroChar β ((r + 1 : ℕ) : ℂ) s (ModularGroup.S • τ) := by
  let f : ℤ → ℂ := fun r ↦ Complex.sin (2 * ↑π * r * P₀ * β) *
    virasoroChar (kacMomentum β r s) (ModularGroup.S • τ)
  have hsum : Summable f :=
    (summable_sin_mul_virasoroChar_S_nat hβ P₀ 0 s τ).congr fun r ↦ by simp [f]
  have hp : Summable fun r : ℕ ↦ f ((r : ℤ) + 1) := hsum.comp_injective fun _ _ h ↦ by omega
  have hn : Summable fun r : ℕ ↦ f (-((r : ℤ) + 1)) := hsum.comp_injective fun _ _ h ↦ by omega
  change ∑' r : ℤ, f r = _
  rw [tsum_of_add_one_of_neg_add_one hp hn, show f 0 = 0 by simp [f], add_zero, ← hp.tsum_add hn]
  refine tsum_congr fun r ↦ ?_; simp only [f]
  rw [show Complex.sin (2 * ↑π * ((-((r : ℤ) + 1) : ℤ) : ℂ) * P₀ * β) =
      -Complex.sin (2 * ↑π * ((r + 1 : ℕ) : ℂ) * P₀ * β) by
      rw [← Complex.sin_neg]; congr 1; push_cast; ring,
    show kacMomentum β ((-((r : ℤ) + 1) : ℤ) : ℂ) s = -kacMomentum β ((r + 1 : ℕ) : ℂ) (-s) by
      simp only [kacMomentum_apply]; push_cast; ring,
    virasoroChar_neg, degVirasoroChar_apply]; push_cast; ring

/-- Exact modular `S`-transformation of the annulus partition function with two discrete
boundaries (`σ₁ = P_{(0,S₁)}`, `σ₂ = P_{(0,S₂)}`). -/
theorem annulusPartition_discrete_both {β : ℝ} (hβ : 0 < β) (P₀ : ℂ) (S₁ S₂ : ℕ)
    (τ : UpperHalfPlane)
    (hden : ∀ n : ℤ, Complex.sin (2 * ↑π * (β : ℂ)⁻¹ * (P₀ + (β : ℂ)⁻¹ * n)) ≠ 0) :
    annulusPartition β P₀ (kacMomentum β 0 S₁) (kacMomentum β 0 S₂) τ =
      -((β : ℂ) * Complex.sin (↑π * (β : ℂ) ^ 2) * Complex.sin (↑π * ((β : ℂ) ^ 2)⁻¹) /
          (Real.sqrt 2 * Complex.sin (2 * ↑π * P₀ * β))) *
        ∑ k ∈ Finset.range (min S₁ S₂), ∑' r : ℕ,
          Complex.sin (2 * ↑π * ((r + 1 : ℕ) : ℂ) * P₀ * β) *
            degVirasoroChar β ((r + 1 : ℕ) : ℂ)
              (((Int.natAbs ((S₁ : ℤ) - S₂) + 1 + 2 * k : ℕ) : ℂ)) (ModularGroup.S • τ) := by
  rw [annulusPartition_discrete_right hβ P₀ (kacMomentum β 0 S₁) S₂ τ hden]; congr 1
  let f : ℂ → ℂ := fun s ↦ ∑' r : ℕ, Complex.sin (2 * ↑π * ((r + 1 : ℕ) : ℂ) * P₀ * β) *
    degVirasoroChar β ((r + 1 : ℕ) : ℂ) s (ModularGroup.S • τ)
  simp_rw [show ∀ (k : ℕ) (r : ℤ), kacMomentum β 0 S₁ + kacMomentum β r (1 - (S₂ : ℂ) + 2 * k) =
      kacMomentum β r ((S₁ : ℂ) + (1 - (S₂ : ℂ) + 2 * k)) by
    intro k r; simp only [kacMomentum_apply]; ring, tsum_sin_virasoroChar_eq_nat_deg hβ P₀ _ τ]
  change ∑ k ∈ Finset.range S₂, f ((S₁ : ℂ) + (1 - (S₂ : ℂ) + 2 * k)) =
    ∑ k ∈ Finset.range (min S₁ S₂), f (((Int.natAbs ((S₁ : ℤ) - S₂) + 1 + 2 * k : ℕ) : ℂ))
  have hf_neg : ∀ s : ℂ, f (-s) = -f s := fun s ↦ by
    simp only [f, ← tsum_neg]; exact tsum_congr fun r ↦ by rw [degVirasoroChar_neg_right, mul_neg]
  rcases le_total S₂ S₁ with hle | hle
  · rw [min_eq_right hle]; refine Finset.sum_congr rfl fun k _ ↦ congrArg f ?_
    have habs : Int.natAbs ((S₁ : ℤ) - S₂) = S₁ - S₂ := by omega
    push_cast [habs, hle]; ring
  · let d : ℕ := S₂ - S₁; have hS₂ : S₂ = d + S₁ := by omega
    rw [min_eq_left hle, hS₂, Finset.sum_range_add]
    simp_rw [show ∀ k : ℕ, (S₁ : ℂ) + (1 - ((d + S₁ : ℕ) : ℂ) + 2 * k) =
      1 - (d : ℂ) + 2 * k by intro k; push_cast; ring]
    have hrefl : ∑ k ∈ Finset.range d, f (1 - (d : ℂ) + 2 * k) = 0 := by
      have h1 := Finset.sum_range_reflect (fun k ↦ f (1 - (d : ℂ) + 2 * k)) d
      rw [Finset.sum_congr rfl fun k hk ↦ by
        rw [show 1 - (d : ℂ) + 2 * ((d - 1 - k : ℕ) : ℂ) = -(1 - (d : ℂ) + 2 * k) by
          rw [natCast_sub_one_sub (Finset.mem_range.mp hk)]; ring, hf_neg],
        Finset.sum_neg_distrib] at h1
      exact (mul_eq_zero.mp (by linear_combination h1.symm)).resolve_left two_ne_zero
    rw [hrefl, zero_add]; refine Finset.sum_congr rfl fun j _ ↦ congrArg f ?_
    have habs : Int.natAbs ((S₁ : ℤ) - (d + S₁ : ℕ)) = d := by omega
    rw [habs]; push_cast; ring

/-- Degenerate boundary spectrum `𝒮_S = { (r, s) | r ∈ ℕ*, s ∈ {1, 3, ..., 2S - 1} }`. -/
def degBdySpectrum (S : ℕ) : Set (ℕ × ℕ) := {p | 1 ≤ p.1 ∧ ∃ k : ℕ, k < S ∧ p.2 = 2 * k + 1}

/-- Defining equation for `degBdySpectrum`. -/
theorem degBdySpectrum_def : degBdySpectrum = fun S : ℕ ↦
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ ∃ k : ℕ, k < S ∧ p.2 = 2 * k + 1} := by rfl

/-- Membership characterization for `degBdySpectrum`. -/
@[simp] theorem mem_degBdySpectrum_iff (S : ℕ) (p : ℕ × ℕ) :
    p ∈ degBdySpectrum S ↔ 1 ≤ p.1 ∧ ∃ k : ℕ, k < S ∧ p.2 = 2 * k + 1 := by rfl

/-- Equivalence between `degBdySpectrum S` and the odd-integer interval `1 ≤ s ≤ 2S - 1` for
positive `S`. -/
theorem mem_degBdySpectrum_iff_bounds {S : ℕ} (hS : 1 ≤ S) (p : ℕ × ℕ) :
    p ∈ degBdySpectrum S ↔ 1 ≤ p.1 ∧ Odd p.2 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * S - 1 := by
  rw [mem_degBdySpectrum_iff]
  exact ⟨fun ⟨hp1, k, hk, hp2⟩ ↦ ⟨hp1, ⟨k, by omega⟩, by omega, by omega⟩,
    fun ⟨hp1, ⟨k, hk⟩, _, hle⟩ ↦ ⟨hp1, k, by omega, hk⟩⟩

/-- Equivalence between `degBdySpectrum S` (`\eqref{ss}`, `diag_bdy.tex:1034`) and the
degenerate boundary-field condition `S ≥ (s + 1) / 2` in `\eqref{tab:bndry fields}`
(`diag_bdy.tex:501`). -/
theorem mem_degBdySpectrum_iff_half_add_one (S : ℕ) (p : ℕ × ℕ) :
    p ∈ degBdySpectrum S ↔ 1 ≤ p.1 ∧ Odd p.2 ∧ 1 ≤ p.2 ∧ (p.2 + 1) / 2 ≤ S := by
  rw [mem_degBdySpectrum_iff]
  exact ⟨fun ⟨hp1, k, hk, hp2⟩ ↦ ⟨hp1, ⟨k, hp2⟩, by omega, by omega⟩,
    fun ⟨hp1, ⟨k, hk⟩, _, hle⟩ ↦ ⟨hp1, k, by omega, hk⟩⟩

/-- Diagonal specialization `S₁ = S₂ = S` of `annulusPartition_discrete_both`, producing the
degenerate boundary spectrum `degBdySpectrum S`. -/
theorem annulusPartition_discrete_diag {β : ℝ} (hβ : 0 < β) (P₀ : ℂ) (S : ℕ)
    (τ : UpperHalfPlane)
    (hden : ∀ n : ℤ, Complex.sin (2 * ↑π * (β : ℂ)⁻¹ * (P₀ + (β : ℂ)⁻¹ * n)) ≠ 0) :
    annulusPartition β P₀ (kacMomentum β 0 S) (kacMomentum β 0 S) τ =
      -((β : ℂ) * Complex.sin (↑π * (β : ℂ) ^ 2) * Complex.sin (↑π * ((β : ℂ) ^ 2)⁻¹) /
          (Real.sqrt 2 * Complex.sin (2 * ↑π * P₀ * β))) *
        ∑ k ∈ Finset.range S, ∑' r : ℕ, Complex.sin (2 * ↑π * ((r + 1 : ℕ) : ℂ) * P₀ * β) *
          degVirasoroChar β ((r + 1 : ℕ) : ℂ) ((2 * k + 1 : ℕ) : ℂ) (ModularGroup.S • τ) ∧
      ∀ k ∈ Finset.range S, ∀ r : ℕ, (r + 1, 2 * k + 1) ∈ degBdySpectrum S :=
  ⟨by simpa [sub_self, min_self, Nat.one_add] using
      annulusPartition_discrete_both hβ P₀ S S τ hden,
   fun k hk _ ↦ by
     rw [mem_degBdySpectrum_iff]; exact ⟨by omega, k, Finset.mem_range.mp hk, rfl⟩⟩

end Papers.arxiv_2512_10400

end
