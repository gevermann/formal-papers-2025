module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Theoretical analysis of a two-dimensional bilayer
   convection-diffusion-reaction-source problem", arXiv:2511.07453 (v1),
   https://arxiv.org/abs/2511.07453, DOI: https://doi.org/10.1016/j.ijthermalsci.2025.110381.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.IntegratingFactor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_07453.Eigenmodes
public import Papers.arxiv_2511_07453.NondimEquivalence
public import Papers.arxiv_2511_07453.ShiftEquivalence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consistency with Krishnan-Jain Adiabatic Bilayer Solution and Erratum 5

Formalizes Section 4 (`Consistencia`, `\eqref{Par_nuevos_simp}`–`\eqref{CI_simp}`) of Umbricht,
Rubio, and Tarzia (`arXiv:2511.07453v1`), showing how the general 2D bilayer CDRS model and its
separated-variable solution specialize when advection, internal sources, thermal contact
resistance, and lateral heat transfer vanish (`β₁ = β₂ = 0`, `s₁ = s₂ = 0`, `R = 0`,
`h₁ = h₂ = 0`), and refutes two typographical errors in `\eqref{An_simp}` and `\eqref{Bn__simp}`.

## Main declarations

* `Papers.arxiv_2511_07453.IsKrishnanJainParams`,
  `Papers.arxiv_2511_07453.krishnanJain_dimless_eq`,
  `Papers.arxiv_2511_07453.krishnanJain_shifted_eq`,
  `Papers.arxiv_2511_07453.krishnanJain_scaledInterface_eq`: parameter reductions
  `\eqref{Par_nuevos_simp}`.
* `Papers.arxiv_2511_07453.krishnanJain_lateralEigenEq_eq`,
  `Papers.arxiv_2511_07453.krishnanJain_lateral_eigenvalue_iff`,
  `Papers.arxiv_2511_07453.krishnanJain_uMode_eq`,
  `Papers.arxiv_2511_07453.krishnanJain_omegas_eq`,
  `Papers.arxiv_2511_07453.krishnanJain_b2Coeff_eq`,
  `Papers.arxiv_2511_07453.krishnanJain_a2CoeffPaper_eq`: lateral and longitudinal modal
  reductions (`\eqref{Par_nuevos_simp2}`–`\eqref{fs2_simp}`).
* `Papers.arxiv_2511_07453.a2CoeffPaperSimp`, `Papers.arxiv_2511_07453.b2CoeffPaperSimp`,
  `Papers.arxiv_2511_07453.b2CoeffPaperSimp_eq_of_q_one`,
  `Papers.arxiv_2511_07453.erratum_bn_simp_counterexample`,
  `Papers.arxiv_2511_07453.erratum_an_simp_counterexample`: Erratum 5 typo refutations.
* `Papers.arxiv_2511_07453.krishnanJainInitCoeff`,
  `Papers.arxiv_2511_07453.krishnanJain_initCoeff_eq`,
  `Papers.arxiv_2511_07453.krishnanJain_modalTime_eq`,
  `Papers.arxiv_2511_07453.krishnanJain_homogMode_isBilayerCDRSSolution`: reduced Fourier
  initial-condition weight `\eqref{CI_simp}`, homogeneous time-factor reduction, and full
  dimensional solution verification `\eqref{SolNoHomegeneo2b}`.

## Source correspondence & errata

- `Paper_GUDRDT_5NOV2025.tex`, Section 4 (`\label{Consistencia}`,
  `\label{Par_nuevos_simp}`–`\label{CI_simp}`, lines 649–737).
- Minor index notation notes: `\eqref{Par_nuevos_simp2}` (line 675) writes `n π / w̄` on the
  right-hand side of `ε_p` (`p` vs `n`), and the `p = 0` mode `ε₀ = 0, u₀(ȳ) = 1` also satisfies
  the adiabatic Neumann problem `u'' = 0, u'(0) = u'(w̄) = 0`; `\eqref{CI_simp}` (line 732)
  writes `u_{2,p}` in one integral while using `u_p` in the other three.
- Erratum 5 (`Paper_GUDRDT_5NOV2025.tex:690-704`): `\eqref{An_simp}` retains a spurious factor
  `ω_{1,n,p}` cancelling `1 / ω_{1,n,p}` (refuted by `erratum_an_simp_counterexample`), and
  `\eqref{Bn__simp}` omits `φ̄` on `cos(ω_{1,n,p} x̄₁)` (agrees at `q = 1`, refuted at `q = 2`
  by `erratum_bn_simp_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07453

open Filter Set TopologicalSpace
open scoped intervalIntegral

/-! ### 1. Krishnan-Jain Parameter Reduction (`\eqref{Par_nuevos_simp}`) -/

/-- Hypothesis bundle for the source-free, non-advective, zero-resistance, laterally adiabatic
Krishnan-Jain configuration (`β₁ = β₂ = 0`, `R = 0`, `h₁ = h₂ = 0`). -/
def IsKrishnanJainParams (L1 L2 : ThermalLayer) (bc : BilayerConvection) : Prop :=
  L1.beta = 0 ∧ L2.beta = 0 ∧ bc.R = 0 ∧ bc.h1 = 0 ∧ bc.h2 = 0

theorem isKrishnanJainParams_def : IsKrishnanJainParams = fun L1 L2 bc ↦
    L1.beta = 0 ∧ L2.beta = 0 ∧ bc.R = 0 ∧ bc.h1 = 0 ∧ bc.h2 = 0 := by rfl

theorem isKrishnanJainParams_iff (L1 L2 : ThermalLayer) (bc : BilayerConvection) :
    IsKrishnanJainParams L1 L2 bc ↔
      L1.beta = 0 ∧ L2.beta = 0 ∧ bc.R = 0 ∧ bc.h1 = 0 ∧ bc.h2 = 0 := Iff.rfl

/-- Dimensionless source vanishes when the physical source vanishes (`\bar{s}_m = 0`). -/
theorem krishnanJain_dimlessSource_zero (g : BilayerGeometry) (L2 : ThermalLayer) (Tr : ℝ) :
    dimlessSource g L2 Tr 0 = 0 := by
  ext ⟨pBar, tau⟩
  simp [dimlessSource_apply]

/-- Dimensionless parameter reductions (`\eqref{Par_nuevos_simp}`) under
`IsKrishnanJainParams`. -/
theorem krishnanJain_dimless_eq (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) (hkj : IsKrishnanJainParams L1 L2 bc) :
    let d := mkDimlessCoefficients g L1 L2 bc
    d.pe1 = 0 ∧ d.pe2 = 0 ∧ d.rBar = 0 ∧ d.bi1 = 0 ∧ d.bi2 = 0 ∧
      d.biAStar = d.biA / d.kappaBar ∧ d.biBStar = -d.biB ∧
      d.bi10Star = 0 ∧ d.bi1wStar = 0 ∧ d.bi20Star = 0 ∧ d.bi2wStar = 0 ∧
      d.sigma = d.kappaBar ∧ d.gamma = 0 := by
  rw [isKrishnanJainParams_iff] at hkj
  rcases hkj with ⟨hb1, hb2, hR, hh1, hh2⟩
  intro d
  have hpe1 : d.pe1 = 0 := by simp [d, mkDimlessCoefficients_pe1, hb1]
  have hpe2 : d.pe2 = 0 := by simp [d, mkDimlessCoefficients_pe2, hb2]
  have hr : d.rBar = 0 := by simp [d, mkDimlessCoefficients_rBar, hR]
  have hbi1 : d.bi1 = 0 := by simp [d, mkDimlessCoefficients_bi1, hh1]
  have hbi2 : d.bi2 = 0 := by simp [d, mkDimlessCoefficients_bi2, hh2]
  refine ⟨hpe1, hpe2, hr, hbi1, hbi2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DimlessCoefficients.biAStar_eq, hpe1]
  · simp [DimlessCoefficients.biBStar_eq, hpe2]
  · simp [DimlessCoefficients.bi10Star_eq, hpe1, hbi1]
  · simp [DimlessCoefficients.bi1wStar_eq, hpe1, hbi1]
  · simp [DimlessCoefficients.bi20Star_eq, hpe2, hbi2]
  · simp [DimlessCoefficients.bi2wStar_eq, hpe2, hbi2]
  · simp [DimlessCoefficients.sigma_eq, hr, hpe2]
  · simp [DimlessCoefficients.gamma_eq, hpe1, hpe2]

/-- Shifted-parameter, compatibility, weight, and identity-map reductions
(`\eqref{Par_nuevos_simp}`, `\eqref{CI_simp}`) under `IsKrishnanJainParams`. -/
theorem krishnanJain_shifted_eq (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) (hkj : IsKrishnanJainParams L1 L2 bc) :
    let d := mkDimlessCoefficients g L1 L2 bc
    let sp := mkShiftedCoefficients d
    sp.chi1 = 0 ∧ sp.chi2 = 0 ∧ sp.psi1 = d.nu1Bar ∧ sp.psi2 = d.nu2Bar ∧
      sp.xi = 1 ∧ sp.delta = 1 ∧ sp.phi = 1 ∧ sp.mu = 0 ∧ sp.eta = 0 ∧
      sp.varphi = d.kappaBar ∧
      sp.bi10Bar = 0 ∧ sp.bi1wBar = 0 ∧ sp.bi20Bar = 0 ∧ sp.bi2wBar = 0 ∧
      sp.biABar = d.biAStar ∧ sp.biBBar = d.biBStar ∧
      hasCompatibleLateralBiot d ∧
      (sp.phi * sp.varphi - sp.eta * sp.mu) / d.alphaBar = d.kappaBar / d.alphaBar ∧
      (∀ Θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ,
        shiftedField sp.chi1 Θ = Θ ∧ shiftedField sp.chi2 Θ = Θ) ∧
      (shiftedSource sp.chi1 0 = 0 ∧ shiftedSource sp.chi2 0 = 0) ∧
      (∀ θ0 : EuclideanSpace ℝ (Fin 2) → ℝ,
        shiftedInit sp.chi1 θ0 = θ0 ∧ shiftedInit sp.chi2 θ0 = θ0) := by
  intro d sp
  obtain ⟨hpe1, hpe2, hr, hbi1, hbi2, _, _, h10, h1w, h20, h2w, hsig, hgam⟩ :=
    krishnanJain_dimless_eq g L1 L2 bc hkj
  dsimp only [d, sp] at *
  have hc1 : sp.chi1 = 0 := by simp [sp, d, mkShiftedCoefficients_chi1, hpe1]
  have hc2 : sp.chi2 = 0 := by simp [sp, d, mkShiftedCoefficients_chi2, hpe2]
  have hpsi1 : sp.psi1 = d.nu1Bar := by simp [sp, d, mkShiftedCoefficients_psi1, hc1]
  have hpsi2 : sp.psi2 = d.nu2Bar := by simp [sp, d, mkShiftedCoefficients_psi2, hc2]
  have hxi : sp.xi = 1 := by simp [sp, d, mkShiftedCoefficients_xi, hc1, hc2]
  have hdel : sp.delta = 1 := by simp [sp, d, mkShiftedCoefficients_delta, hr, hc1]
  have hphi : sp.phi = 1 := by simp [sp, d, mkShiftedCoefficients_phi, hdel, hxi]
  have hmu : sp.mu = 0 := by simp [sp, d, mkShiftedCoefficients_mu, hr, hxi]
  have heta : sp.eta = 0 := by simp [sp, d, mkShiftedCoefficients_eta, hxi, hgam, hc1, hc2]
  have hvarphi : sp.varphi = d.kappaBar := by
    simp [sp, d, mkShiftedCoefficients_varphi, hxi, hsig, hr, hc2]
  have hb10 : sp.bi10Bar = 0 := by simp [sp, d, mkShiftedCoefficients_bi10Bar, h10, hc1]
  have hb1w : sp.bi1wBar = 0 := by simp [sp, d, mkShiftedCoefficients_bi1wBar, h1w, hc1]
  have hb20 : sp.bi20Bar = 0 := by simp [sp, d, mkShiftedCoefficients_bi20Bar, h20, hc2]
  have hb2w : sp.bi2wBar = 0 := by simp [sp, d, mkShiftedCoefficients_bi2wBar, h2w, hc2]
  have hbA : sp.biABar = d.biAStar := by simp [sp, d, mkShiftedCoefficients_biABar, hc1]
  have hbB : sp.biBBar = d.biBStar := by simp [sp, d, mkShiftedCoefficients_biBBar, hc2]
  have hcomp : hasCompatibleLateralBiot d := by
    rw [hasCompatibleLateralBiot_def, hbi1, hbi2, mul_zero]
  refine ⟨hc1, hc2, hpsi1, hpsi2, hxi, hdel, hphi, hmu, heta, hvarphi,
    hb10, hb1w, hb20, hb2w, hbA, hbB, hcomp, ?_, ?_, ?_, ?_⟩
  · rw [hphi, hvarphi, heta, hmu]; ring
  · intro Θ
    refine ⟨by ext ⟨p, tau⟩; rw [shiftedField_apply, hc1]; simp,
      by ext ⟨p, tau⟩; rw [shiftedField_apply, hc2]; simp⟩
  · refine ⟨by ext ⟨p, tau⟩; simp, by ext ⟨p, tau⟩; simp⟩
  · intro θ0
    refine ⟨by ext p; rw [shiftedInit_apply, hc1]; simp,
      by ext p; rw [shiftedInit_apply, hc2]; simp⟩

/-- Scaled interface parameter reduction (`\eqref{Par_nuevos_simp}`) under
`IsKrishnanJainParams`. -/
theorem krishnanJain_scaledInterface_eq (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) (hkj : IsKrishnanJainParams L1 L2 bc) (q : ℝ) :
    let d := mkDimlessCoefficients g L1 L2 bc
    let si := mkScaledInterface (mkShiftedCoefficients d) q
    si.muBar = 0 ∧ si.etaBar = 0 ∧ si.phiBar = 1 / q ∧ si.varphiBar = d.kappaBar / q := by
  intro d si
  obtain ⟨_, _, _, _, _, _, hphi, hmu, heta, hvarphi, _⟩ :=
    krishnanJain_shifted_eq g L1 L2 bc hkj
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [si, d, mkScaledInterface_muBar, hmu]
  · simp [si, d, mkScaledInterface_etaBar, heta]
  · simp [si, d, mkScaledInterface_phiBar, hphi]
  · simp [si, d, mkScaledInterface_varphiBar, hvarphi]

/-! ### 2. Adiabatic Lateral Eigenproblem and Longitudinal Reduction -/

/-- Lateral characteristic function under adiabatic boundary conditions `a = b = 0`. -/
theorem krishnanJain_lateralEigenEq_eq (wBar eps : ℝ) :
    lateralEigenEq 0 0 wBar eps = eps ^ 2 * Real.sin (eps * wBar) := by
  rw [lateralEigenEq_apply]
  ring

/-- Characterization of positive lateral eigenvalues for the adiabatic Neumann boundary
conditions (`\eqref{Par_nuevos_simp2}`). -/
theorem krishnanJain_lateral_eigenvalue_iff {wBar eps : ℝ} (hw : 0 < wBar) (heps : 0 < eps) :
    lateralEigenEq 0 0 wBar eps = 0 ↔ ∃ n : ℕ, 0 < n ∧ eps = (n : ℝ) * Real.pi / wBar := by
  rw [krishnanJain_lateralEigenEq_eq, mul_eq_zero, pow_eq_zero_iff (by norm_num),
    or_iff_right heps.ne', Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hmul : 0 < (k : ℝ) * Real.pi := by rw [hk]; exact mul_pos heps hw
    have hk_pos : 0 < k := by
      by_contra hle
      have hle' : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hle
      have hprod : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' Real.pi_pos.le
      linarith
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk_pos.le
    refine ⟨n, by omega, ?_⟩
    exact (eq_div_iff hw.ne').mpr (by simpa using hk.symm)
  · rintro ⟨n, _, rfl⟩
    refine ⟨(n : ℤ), ?_⟩
    push_cast
    field_simp [hw.ne']

/-- Lateral eigenfunction simplification `uMode 0 eps yBar = cos(eps * yBar)`
(`\eqref{Par_nuevos_simp2}`). -/
theorem krishnanJain_uMode_eq (eps yBar : ℝ) :
    uMode 0 eps yBar = Real.cos (eps * yBar) := by
  rw [uMode_apply, zero_div, zero_mul, add_zero]

/-- The `p = 0` constant mode `u₀(ȳ) = 1` (`ε₀ = 0`, matching `uMode 0 0`) satisfies the
adiabatic Neumann eigenvalue ODE `u'' + 0² u = 0` and boundary conditions `u'(0) = u'(w̄) = 0`. -/
theorem krishnanJain_const_uMode_solves (wBar : ℝ) :
    uMode 0 0 = (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (∀ y : ℝ, deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) y + 0 ^ 2 * (1 : ℝ) = 0) ∧
      deriv (fun _ : ℝ ↦ (1 : ℝ)) 0 = 0 ∧
      deriv (fun _ : ℝ ↦ (1 : ℝ)) wBar = 0 := by
  refine ⟨funext fun y ↦ by rw [krishnanJain_uMode_eq]; simp, fun y ↦ by simp, by simp, by simp⟩

/-- Longitudinal wavenumber simplification (`\eqref{Omegas_simp}`) under
`IsKrishnanJainParams`. -/
theorem krishnanJain_omegas_eq (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) (hkj : IsKrishnanJainParams L1 L2 bc) (lam eps : ℝ) :
    let d := mkDimlessCoefficients g L1 L2 bc
    let sp := mkShiftedCoefficients d
    omega1 d sp lam eps = Real.sqrt ((lam ^ 2 + d.nu1Bar) / d.alphaBar - eps ^ 2) ∧
      omega2 sp lam eps = Real.sqrt (lam ^ 2 + d.nu2Bar - eps ^ 2) := by
  intro d sp
  obtain ⟨_, _, hpsi1, hpsi2, _⟩ := krishnanJain_shifted_eq g L1 L2 bc hkj
  exact ⟨by dsimp only [d, sp]; rw [omega1_apply, hpsi1],
    by dsimp only [d, sp]; rw [omega2_apply, hpsi2]⟩

/-- Simplified form of `b2Coeff` (`\eqref{Bn}`) when `μ̄ = 0` and `η̄ = 0`. -/
theorem krishnanJain_b2Coeff_eq {si : ScaledInterface} (hmu : si.muBar = 0)
    (heta : si.etaBar = 0) (biABar w1 w2 x1Bar : ℝ) :
    b2Coeff w2 x1Bar (interfaceValJ1 si biABar w1 x1Bar)
        (interfaceFluxJ2 si biABar w1 x1Bar) =
      Real.sin (w2 * x1Bar) *
          (Real.sin (w1 * x1Bar) * (si.phiBar * (biABar / w1)) +
            Real.cos (w1 * x1Bar) * si.phiBar) +
        (Real.cos (w2 * x1Bar) / w2) *
          (Real.sin (w1 * x1Bar) * (-si.varphiBar * w1) +
            Real.cos (w1 * x1Bar) * (si.varphiBar * biABar)) := by
  rw [b2Coeff_apply, interfaceValJ1_apply, interfaceFluxJ2_apply, f1Mode_apply, hmu, heta]
  ring

/-- Simplified form of `a2CoeffPaper` (`\eqref{An}`) when `μ̄ = 0`. -/
theorem krishnanJain_a2CoeffPaper_eq {si : ScaledInterface} (hmu : si.muBar = 0)
    (biABar w1 w2 x1Bar : ℝ) :
    a2CoeffPaper si biABar w1 w2 x1Bar =
      Real.sin (w1 * x1Bar) / Real.cos (w2 * x1Bar) * (si.phiBar * (biABar / w1)) +
        Real.cos (w1 * x1Bar) / Real.cos (w2 * x1Bar) * si.phiBar -
        Real.tan (w2 * x1Bar) * b2Coeff w2 x1Bar (interfaceValJ1 si biABar w1 x1Bar)
          (interfaceFluxJ2 si biABar w1 x1Bar) := by
  rw [a2CoeffPaper_apply, hmu]
  ring

/-! ### 3. Erratum 5: Typos in `\eqref{An_simp}` and `\eqref{Bn__simp}` -/

/-- Literal formula printed as `\eqref{An_simp}` (`Paper_GUDRDT_5NOV2025.tex:692-694`), which
erroneously retains a multiplying factor `ω₁` on `φ̄ * (Bī_A / ω₁)`. -/
def a2CoeffPaperSimp (phiBar biABar w1 w2 x1Bar b2 : ℝ) : ℝ :=
  Real.sin (w1 * x1Bar) / Real.cos (w2 * x1Bar) * (phiBar * (biABar / w1) * w1) +
    Real.cos (w1 * x1Bar) / Real.cos (w2 * x1Bar) * phiBar -
    Real.tan (w2 * x1Bar) * b2

theorem a2CoeffPaperSimp_def : a2CoeffPaperSimp = fun phiBar biABar w1 w2 x1Bar b2 ↦
    Real.sin (w1 * x1Bar) / Real.cos (w2 * x1Bar) * (phiBar * (biABar / w1) * w1) +
      Real.cos (w1 * x1Bar) / Real.cos (w2 * x1Bar) * phiBar -
      Real.tan (w2 * x1Bar) * b2 := by rfl

@[simp] theorem a2CoeffPaperSimp_apply (phiBar biABar w1 w2 x1Bar b2 : ℝ) :
    a2CoeffPaperSimp phiBar biABar w1 w2 x1Bar b2 =
      Real.sin (w1 * x1Bar) / Real.cos (w2 * x1Bar) * (phiBar * (biABar / w1) * w1) +
        Real.cos (w1 * x1Bar) / Real.cos (w2 * x1Bar) * phiBar -
        Real.tan (w2 * x1Bar) * b2 := by rfl

/-- Literal formula printed as `\eqref{Bn__simp}` (`Paper_GUDRDT_5NOV2025.tex:701-702`), which
omits `φ̄` on `cos(ω₁ x̄₁)`. -/
def b2CoeffPaperSimp (phiBar varphiBar biABar w1 w2 x1Bar : ℝ) : ℝ :=
  Real.sin (w2 * x1Bar) *
      (Real.sin (w1 * x1Bar) * (phiBar * (biABar / w1)) + Real.cos (w1 * x1Bar)) +
    (Real.cos (w2 * x1Bar) / w2) *
      (Real.sin (w1 * x1Bar) * (-varphiBar * w1) +
        Real.cos (w1 * x1Bar) * (varphiBar * biABar))

theorem b2CoeffPaperSimp_def : b2CoeffPaperSimp = fun phiBar varphiBar biABar w1 w2 x1Bar ↦
    Real.sin (w2 * x1Bar) *
        (Real.sin (w1 * x1Bar) * (phiBar * (biABar / w1)) + Real.cos (w1 * x1Bar)) +
      (Real.cos (w2 * x1Bar) / w2) *
        (Real.sin (w1 * x1Bar) * (-varphiBar * w1) +
          Real.cos (w1 * x1Bar) * (varphiBar * biABar)) := by rfl

@[simp] theorem b2CoeffPaperSimp_apply (phiBar varphiBar biABar w1 w2 x1Bar : ℝ) :
    b2CoeffPaperSimp phiBar varphiBar biABar w1 w2 x1Bar =
      Real.sin (w2 * x1Bar) *
          (Real.sin (w1 * x1Bar) * (phiBar * (biABar / w1)) + Real.cos (w1 * x1Bar)) +
        (Real.cos (w2 * x1Bar) / w2) *
          (Real.sin (w1 * x1Bar) * (-varphiBar * w1) +
            Real.cos (w1 * x1Bar) * (varphiBar * biABar)) := by rfl

/-- When `q = 1` (`φ̄ = 1`) under `IsKrishnanJainParams`, `\eqref{Bn__simp}` happens to coincide
with the true `b2Coeff`. -/
theorem b2CoeffPaperSimp_eq_of_q_one (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) (hkj : IsKrishnanJainParams L1 L2 bc) (w1 w2 x1Bar : ℝ) :
    let d := mkDimlessCoefficients g L1 L2 bc
    let sp := mkShiftedCoefficients d
    let si := mkScaledInterface sp 1
    b2CoeffPaperSimp si.phiBar si.varphiBar sp.biABar w1 w2 x1Bar =
      b2Coeff w2 x1Bar (interfaceValJ1 si sp.biABar w1 x1Bar)
        (interfaceFluxJ2 si sp.biABar w1 x1Bar) := by
  intro d sp si
  obtain ⟨hmu, heta, hphi, _⟩ := krishnanJain_scaledInterface_eq g L1 L2 bc hkj 1
  rw [krishnanJain_b2Coeff_eq hmu heta, b2CoeffPaperSimp_apply, hphi, div_one, mul_one]

private def kjWitnessGeom : BilayerGeometry where
  x1 := 1 / 2
  x2 := 1
  w := 1
  x1_pos := by norm_num
  x1_lt_x2 := by norm_num
  w_pos := by norm_num

private def kjWitnessLayer : ThermalLayer where
  alpha := 1
  kappa := 1
  rho := 1
  cHeat := 1
  nu := 0
  beta := 0
  alpha_pos := by norm_num
  kappa_pos := by norm_num
  rho_pos := by norm_num
  cHeat_pos := by norm_num
  diffusivity_eq := by norm_num

private def kjWitnessBC : BilayerConvection where
  hA := 1
  hB := Real.pi ^ 2 / 4
  h1 := 0
  h2 := 0
  R := 0

private theorem kjWitness_spec (q : ℝ) (hq : q ≠ 0) :
    let d := mkDimlessCoefficients kjWitnessGeom kjWitnessLayer kjWitnessLayer kjWitnessBC
    let sp := mkShiftedCoefficients d
    let si := mkScaledInterface sp q
    let eps : ℝ := Real.pi
    let lam : ℝ := Real.sqrt (Real.pi ^ 2 + (Real.pi / 2) ^ 2)
    let w1 := omega1 d sp lam eps
    let w2 := omega2 sp lam eps
    let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
    let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
    IsKrishnanJainParams kjWitnessLayer kjWitnessLayer kjWitnessBC ∧
      0 < kjWitnessBC.hA ∧ 0 < kjWitnessBC.hB ∧ 0 < eps ∧ 0 < lam ∧
      lateralEigenEq sp.bi10Bar sp.bi1wBar d.wBar eps = 0 ∧
      0 < (lam ^ 2 + sp.psi1) / d.alphaBar - eps ^ 2 ∧
      0 < lam ^ 2 + sp.psi2 - eps ^ 2 ∧
      w1 = Real.pi / 2 ∧ w2 = Real.pi / 2 ∧
      Real.cos (w2 * d.x1Bar) ≠ 0 ∧
      a2Coeff w2 d.x1Bar j1 j2 = 1 / q ∧
      b2Coeff w2 d.x1Bar j1 j2 = 2 / (q * Real.pi) ∧
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0 := by
  intro d sp si eps lam w1 w2 j1 j2
  have hkj : IsKrishnanJainParams kjWitnessLayer kjWitnessLayer kjWitnessBC := by
    rw [isKrishnanJainParams_iff]; simp [kjWitnessLayer, kjWitnessBC]
  have hd_eq := krishnanJain_dimless_eq kjWitnessGeom kjWitnessLayer kjWitnessLayer kjWitnessBC hkj
  have hsp_eq := krishnanJain_shifted_eq kjWitnessGeom kjWitnessLayer kjWitnessLayer kjWitnessBC hkj
  have hsi_eq := krishnanJain_scaledInterface_eq kjWitnessGeom kjWitnessLayer kjWitnessLayer
    kjWitnessBC hkj q
  have hlam_sq : lam ^ 2 = Real.pi ^ 2 + (Real.pi / 2) ^ 2 := Real.sq_sqrt (by positivity)
  have hx1 : d.x1Bar = 1 / 2 := by simp [d, mkDimlessCoefficients_x1Bar, kjWitnessGeom]
  have hwBar : d.wBar = 1 := by simp [d, mkDimlessCoefficients_wBar, kjWitnessGeom]
  have haBar : d.alphaBar = 1 := by simp [d, mkDimlessCoefficients_alphaBar, kjWitnessLayer]
  have hkBar : d.kappaBar = 1 := by simp [d, mkDimlessCoefficients_kappaBar, kjWitnessLayer]
  have hnu1 : d.nu1Bar = 0 := by simp [d, mkDimlessCoefficients_nu1Bar, kjWitnessLayer]
  have hnu2 : d.nu2Bar = 0 := by simp [d, mkDimlessCoefficients_nu2Bar, kjWitnessLayer]
  have hbiA : sp.biABar = 1 := by
    rw [hsp_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd_eq.2.2.2.2.2.1, hkBar, div_one]
    simp [mkDimlessCoefficients_biA, kjWitnessGeom, kjWitnessLayer, kjWitnessBC]
  have hbiB : sp.biBBar = -(Real.pi ^ 2 / 4) := by
    rw [hsp_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd_eq.2.2.2.2.2.2.1]
    simp [mkDimlessCoefficients_biB, kjWitnessGeom, kjWitnessLayer, kjWitnessBC]
  have hw1_pos_rad : 0 < (lam ^ 2 + sp.psi1) / d.alphaBar - eps ^ 2 := by
    rw [hsp_eq.2.2.1, hnu1, haBar, hlam_sq]; norm_num [eps]; positivity
  have hw2_pos_rad : 0 < lam ^ 2 + sp.psi2 - eps ^ 2 := by
    rw [hsp_eq.2.2.2.1, hnu2, hlam_sq]; norm_num [eps]; positivity
  have hw1_eq : w1 = Real.pi / 2 := by
    change omega1 d sp lam eps = Real.pi / 2
    rw [omega1_apply, hsp_eq.2.2.1, hnu1, haBar, hlam_sq]
    have hrad : (Real.pi ^ 2 + (Real.pi / 2) ^ 2 + 0) / 1 - eps ^ 2 = (Real.pi / 2) ^ 2 := by
      dsimp only [eps]; ring
    rw [hrad, Real.sqrt_sq (by positivity)]
  have hw2_eq : w2 = Real.pi / 2 := by
    change omega2 sp lam eps = Real.pi / 2
    rw [omega2_apply, hsp_eq.2.2.2.1, hnu2, hlam_sq]
    have hrad : Real.pi ^ 2 + (Real.pi / 2) ^ 2 + 0 - eps ^ 2 = (Real.pi / 2) ^ 2 := by
      dsimp only [eps]; ring
    rw [hrad, Real.sqrt_sq (by positivity)]
  have harg : w1 * d.x1Bar = Real.pi / 4 := by rw [hw1_eq, hx1]; ring
  have harg2 : w2 * d.x1Bar = Real.pi / 4 := by rw [hw2_eq, hx1]; ring
  have hrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hj1_val : j1 = 1 / q * (Real.sqrt 2 / 2 + 2 / Real.pi * (Real.sqrt 2 / 2)) := by
    dsimp only [j1]
    rw [interfaceValJ1_apply, f1Mode_apply, hsi_eq.1, hsi_eq.2.2.1, hbiA, harg, hw1_eq,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    field_simp [Real.pi_ne_zero, hq]
    ring
  have hj2_val : j2 = 1 / q * (Real.sqrt 2 / 2 - Real.pi / 2 * (Real.sqrt 2 / 2)) := by
    dsimp only [j2]
    rw [interfaceFluxJ2_apply, hsi_eq.2.1, hsi_eq.2.2.2, hkBar, hbiA, harg, hw1_eq,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have ha2_val : a2Coeff w2 d.x1Bar j1 j2 = 1 / q := by
    rw [a2Coeff_apply, hj1_val, hj2_val, harg2, hw2_eq, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    have hpi := Real.pi_ne_zero
    field_simp [hpi, hq]
    rw [hrt2]
    ring
  have hb2_val : b2Coeff w2 d.x1Bar j1 j2 = 2 / (q * Real.pi) := by
    rw [b2Coeff_apply, hj1_val, hj2_val, harg2, hw2_eq, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    have hpi := Real.pi_ne_zero
    field_simp [hpi, hq]
    rw [hrt2]
    ring
  refine ⟨hkj, by norm_num [kjWitnessBC], by dsimp [kjWitnessBC]; positivity, Real.pi_pos,
    Real.sqrt_pos.mpr (by positivity), ?_, hw1_pos_rad, hw2_pos_rad, hw1_eq, hw2_eq, ?_,
    ha2_val, hb2_val, ?_⟩
  · rw [hsp_eq.2.2.2.2.2.2.2.2.2.2.1, hsp_eq.2.2.2.2.2.2.2.2.2.2.2.1,
      krishnanJain_lateralEigenEq_eq, hwBar]
    simp [eps]
  · rw [harg2, Real.cos_pi_div_four]
    positivity
  · rw [longitudinalEigenEq_apply, ha2_val, hb2_val, hw2_eq, hbiB,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hpi := Real.pi_ne_zero
    field_simp [hpi, hq]
    ring

/-- **Erratum 5 (`\eqref{Bn__simp}`)** (`Paper_GUDRDT_5NOV2025.tex:699-704`): when `q = 2`
(`φ̄ = 1/2`), the literal formula `b2CoeffPaperSimp` fails `b2Coeff` on genuine Krishnan-Jain
parameters and exact lateral/longitudinal eigenvalues (`B₂ = 1/π` vs `B₂^{simp} = 1/π + 1/4`). -/
theorem erratum_bn_simp_counterexample :
    ∃ (g : BilayerGeometry) (L1 L2 : ThermalLayer) (bc : BilayerConvection) (eps lam : ℝ),
      let d := mkDimlessCoefficients g L1 L2 bc
      let sp := mkShiftedCoefficients d
      let si := mkScaledInterface sp 2
      let w1 := omega1 d sp lam eps
      let w2 := omega2 sp lam eps
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      IsKrishnanJainParams L1 L2 bc ∧ 0 < bc.hA ∧ 0 < bc.hB ∧ 0 < eps ∧ 0 < lam ∧
      lateralEigenEq sp.bi10Bar sp.bi1wBar d.wBar eps = 0 ∧
      0 < (lam ^ 2 + sp.psi1) / d.alphaBar - eps ^ 2 ∧
      0 < lam ^ 2 + sp.psi2 - eps ^ 2 ∧
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0 ∧
      b2CoeffPaperSimp si.phiBar si.varphiBar sp.biABar w1 w2 d.x1Bar ≠
        b2Coeff w2 d.x1Bar j1 j2 := by
  refine ⟨kjWitnessGeom, kjWitnessLayer, kjWitnessLayer, kjWitnessBC,
    Real.pi, Real.sqrt (Real.pi ^ 2 + (Real.pi / 2) ^ 2), ?_⟩
  obtain ⟨hkj, hhA, hhB, heps, hlam, hlat, hw1r, hw2r, hw1, hw2, _, _, hb2, hlon⟩ :=
    kjWitness_spec 2 (by norm_num)
  refine ⟨hkj, hhA, hhB, heps, hlam, hlat, hw1r, hw2r, hlon, ?_⟩
  set d := mkDimlessCoefficients kjWitnessGeom kjWitnessLayer kjWitnessLayer kjWitnessBC
  set sp := mkShiftedCoefficients d
  set si := mkScaledInterface sp 2
  set eps : ℝ := Real.pi
  set lam : ℝ := Real.sqrt (Real.pi ^ 2 + (Real.pi / 2) ^ 2)
  set w1 := omega1 d sp lam eps
  set w2 := omega2 sp lam eps
  have hsi := krishnanJain_scaledInterface_eq kjWitnessGeom kjWitnessLayer kjWitnessLayer
    kjWitnessBC hkj 2
  have hsp := krishnanJain_shifted_eq kjWitnessGeom kjWitnessLayer kjWitnessLayer kjWitnessBC hkj
  have hd := krishnanJain_dimless_eq kjWitnessGeom kjWitnessLayer kjWitnessLayer kjWitnessBC hkj
  have hx1 : d.x1Bar = 1 / 2 := by simp [d, mkDimlessCoefficients_x1Bar, kjWitnessGeom]
  have hkBar : d.kappaBar = 1 := by simp [d, mkDimlessCoefficients_kappaBar, kjWitnessLayer]
  have hbiA : sp.biABar = 1 := by
    rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.1, hkBar, div_one]
    simp [mkDimlessCoefficients_biA, kjWitnessGeom, kjWitnessLayer, kjWitnessBC]
  have harg : w1 * d.x1Bar = Real.pi / 4 := by rw [hw1, hx1]; ring
  have harg2 : w2 * d.x1Bar = Real.pi / 4 := by rw [hw2, hx1]; ring
  have hrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsimp : b2CoeffPaperSimp si.phiBar si.varphiBar sp.biABar w1 w2 d.x1Bar =
      1 / Real.pi + 1 / 4 := by
    rw [b2CoeffPaperSimp_apply, hsi.2.2.1, hsi.2.2.2, hkBar, hbiA, harg, harg2, hw1, hw2,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hpi := Real.pi_ne_zero
    field_simp [hpi]
    rw [hrt2]
    ring
  change b2CoeffPaperSimp si.phiBar si.varphiBar sp.biABar w1 w2 d.x1Bar ≠
    b2Coeff w2 d.x1Bar (interfaceValJ1 si sp.biABar w1 d.x1Bar)
      (interfaceFluxJ2 si sp.biABar w1 d.x1Bar)
  rw [hsimp, hb2]
  intro heq
  have hq : (1 : ℝ) / Real.pi + 1 / 4 = 1 / Real.pi := by
    calc
      1 / Real.pi + 1 / 4 = 2 / (2 * Real.pi) := heq
      _ = 1 / Real.pi := by ring
  linarith

/-- **Erratum 5 (`\eqref{An_simp}`)** (`Paper_GUDRDT_5NOV2025.tex:690-696`): on genuine
Krishnan-Jain physical parameters and exact eigenvalues (`q = 1`, `h_A = 1`, `x₁ = 1/2`, `x₂ = 1`,
`w = 1`, `ω₁ = ω₂ = π/2`), the literal formula `a2CoeffPaperSimp` disagrees with both
`a2CoeffPaper` (`\eqref{An}`) and `a2Coeff` (`2 - 2/π ≠ 1`). -/
theorem erratum_an_simp_counterexample :
    ∃ (g : BilayerGeometry) (L1 L2 : ThermalLayer) (bc : BilayerConvection) (eps lam : ℝ),
      let d := mkDimlessCoefficients g L1 L2 bc
      let sp := mkShiftedCoefficients d
      let si := mkScaledInterface sp 1
      let w1 := omega1 d sp lam eps
      let w2 := omega2 sp lam eps
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      let b2 := b2Coeff w2 d.x1Bar j1 j2
      IsKrishnanJainParams L1 L2 bc ∧ 0 < bc.hA ∧ 0 < bc.hB ∧ 0 < eps ∧ 0 < lam ∧
      lateralEigenEq sp.bi10Bar sp.bi1wBar d.wBar eps = 0 ∧
      0 < (lam ^ 2 + sp.psi1) / d.alphaBar - eps ^ 2 ∧
      0 < lam ^ 2 + sp.psi2 - eps ^ 2 ∧
      Real.cos (w2 * d.x1Bar) ≠ 0 ∧
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2) b2 = 0 ∧
      a2CoeffPaperSimp si.phiBar sp.biABar w1 w2 d.x1Bar b2 ≠
        a2CoeffPaper si sp.biABar w1 w2 d.x1Bar ∧
      a2CoeffPaperSimp si.phiBar sp.biABar w1 w2 d.x1Bar b2 ≠
        a2Coeff w2 d.x1Bar j1 j2 := by
  refine ⟨kjWitnessGeom, kjWitnessLayer, kjWitnessLayer, kjWitnessBC,
    Real.pi, Real.sqrt (Real.pi ^ 2 + (Real.pi / 2) ^ 2), ?_⟩
  obtain ⟨hkj, hhA, hhB, heps, hlam, hlat, hw1r, hw2r, hw1, hw2, hcos, ha2, hb2, hlon⟩ :=
    kjWitness_spec 1 (by norm_num)
  refine ⟨hkj, hhA, hhB, heps, hlam, hlat, hw1r, hw2r, hcos, hlon, ?_⟩
  set d := mkDimlessCoefficients kjWitnessGeom kjWitnessLayer kjWitnessLayer kjWitnessBC
  set sp := mkShiftedCoefficients d
  set si := mkScaledInterface sp 1
  set eps : ℝ := Real.pi
  set lam : ℝ := Real.sqrt (Real.pi ^ 2 + (Real.pi / 2) ^ 2)
  set w1 := omega1 d sp lam eps
  set w2 := omega2 sp lam eps
  set j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
  set j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
  set b2 := b2Coeff w2 d.x1Bar j1 j2
  have hsi := krishnanJain_scaledInterface_eq kjWitnessGeom kjWitnessLayer kjWitnessLayer
    kjWitnessBC hkj 1
  have hsp := krishnanJain_shifted_eq kjWitnessGeom kjWitnessLayer kjWitnessLayer kjWitnessBC hkj
  have hd := krishnanJain_dimless_eq kjWitnessGeom kjWitnessLayer kjWitnessLayer kjWitnessBC hkj
  have hx1 : d.x1Bar = 1 / 2 := by simp [d, mkDimlessCoefficients_x1Bar, kjWitnessGeom]
  have hkBar : d.kappaBar = 1 := by simp [d, mkDimlessCoefficients_kappaBar, kjWitnessLayer]
  have hbiA : sp.biABar = 1 := by
    rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.1, hkBar, div_one]
    simp [mkDimlessCoefficients_biA, kjWitnessGeom, kjWitnessLayer, kjWitnessBC]
  have harg : w1 * d.x1Bar = Real.pi / 4 := by rw [hw1, hx1]; ring
  have harg2 : w2 * d.x1Bar = Real.pi / 4 := by rw [hw2, hx1]; ring
  have hsimp : a2CoeffPaperSimp si.phiBar sp.biABar w1 w2 d.x1Bar b2 = 2 - 2 / Real.pi := by
    rw [a2CoeffPaperSimp_apply, hb2, hsi.2.2.1, hbiA, harg, harg2, hw1,
      Real.tan_eq_sin_div_cos, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hs2_ne : Real.sqrt 2 / 2 ≠ 0 := by positivity
    have hpi := Real.pi_ne_zero
    field_simp [hs2_ne, hpi]
    ring
  have ha2_eq : a2Coeff w2 d.x1Bar j1 j2 = 1 := by simpa using ha2
  have hpaper_eq : a2CoeffPaper si sp.biABar w1 w2 d.x1Bar = 1 := by
    rw [a2CoeffPaper_eq_a2Coeff si hcos, ha2_eq]
  have hne : (2 : ℝ) - 2 / Real.pi ≠ 1 := by
    intro h
    have hpi_eq : Real.pi = 2 := by
      have hdiv : 2 / Real.pi = 1 := by linarith
      have hpi := Real.pi_ne_zero
      field_simp [hpi] at hdiv
      linarith
    linarith [Real.pi_gt_three]
  change a2CoeffPaperSimp si.phiBar sp.biABar w1 w2 d.x1Bar b2 ≠
      a2CoeffPaper si sp.biABar w1 w2 d.x1Bar ∧
    a2CoeffPaperSimp si.phiBar sp.biABar w1 w2 d.x1Bar b2 ≠ a2Coeff w2 d.x1Bar j1 j2
  rw [hsimp, hpaper_eq, ha2_eq]
  exact ⟨hne, hne⟩

/-! ### 4. Reduced `\eqref{CI_simp}` Weight and `\eqref{SolNoHomegeneo2b}` Solution -/

/-- Krishnan-Jain reduced modal Fourier initial coefficient (`\eqref{CI_simp}`) with layer-1
weight `κ̄ / ᾱ`. -/
def krishnanJainInitCoeff (d : DimlessCoefficients)
    (theta10 theta20 : EuclideanSpace ℝ (Fin 2) → ℝ) (f1 f2 u : ℝ → ℝ) : ℝ :=
  ((d.kappaBar / d.alphaBar) *
      (∫ x in (0 : ℝ)..d.x1Bar, ∫ y in (0 : ℝ)..d.wBar,
        theta10 (pt x y) * f1 x * u y) +
    (∫ x in d.x1Bar..(1 : ℝ), ∫ y in (0 : ℝ)..d.wBar,
      theta20 (pt x y) * f2 x * u y)) /
  ((d.kappaBar / d.alphaBar) *
      (∫ x in (0 : ℝ)..d.x1Bar, ∫ y in (0 : ℝ)..d.wBar, (f1 x * u y) ^ 2) +
    (∫ x in d.x1Bar..(1 : ℝ), ∫ y in (0 : ℝ)..d.wBar, (f2 x * u y) ^ 2))

theorem krishnanJainInitCoeff_def : krishnanJainInitCoeff = fun d theta10 theta20 f1 f2 u ↦
    ((d.kappaBar / d.alphaBar) *
        (∫ x in (0 : ℝ)..d.x1Bar, ∫ y in (0 : ℝ)..d.wBar,
          theta10 (pt x y) * f1 x * u y) +
      (∫ x in d.x1Bar..(1 : ℝ), ∫ y in (0 : ℝ)..d.wBar,
        theta20 (pt x y) * f2 x * u y)) /
    ((d.kappaBar / d.alphaBar) *
        (∫ x in (0 : ℝ)..d.x1Bar, ∫ y in (0 : ℝ)..d.wBar, (f1 x * u y) ^ 2) +
      (∫ x in d.x1Bar..(1 : ℝ), ∫ y in (0 : ℝ)..d.wBar, (f2 x * u y) ^ 2)) := by rfl

@[simp] theorem krishnanJainInitCoeff_apply (d : DimlessCoefficients)
    (theta10 theta20 : EuclideanSpace ℝ (Fin 2) → ℝ) (f1 f2 u : ℝ → ℝ) :
    krishnanJainInitCoeff d theta10 theta20 f1 f2 u =
      ((d.kappaBar / d.alphaBar) *
          (∫ x in (0 : ℝ)..d.x1Bar, ∫ y in (0 : ℝ)..d.wBar,
            theta10 (pt x y) * f1 x * u y) +
        (∫ x in d.x1Bar..(1 : ℝ), ∫ y in (0 : ℝ)..d.wBar,
          theta20 (pt x y) * f2 x * u y)) /
      ((d.kappaBar / d.alphaBar) *
          (∫ x in (0 : ℝ)..d.x1Bar, ∫ y in (0 : ℝ)..d.wBar, (f1 x * u y) ^ 2) +
        (∫ x in d.x1Bar..(1 : ℝ), ∫ y in (0 : ℝ)..d.wBar, (f2 x * u y) ^ 2)) := by rfl

/-- Under `IsKrishnanJainParams`, the general initial-condition ratio formula `\eqref{CI}` with
weight `(φ ϕ - η μ) / ᾱ` and shifted initial data reduces identically to `krishnanJainInitCoeff`
(`\eqref{CI_simp}`). -/
theorem krishnanJain_initCoeff_eq (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) (hkj : IsKrishnanJainParams L1 L2 bc)
    (theta10 theta20 : EuclideanSpace ℝ (Fin 2) → ℝ) (f1 f2 u : ℝ → ℝ) :
    let d := mkDimlessCoefficients g L1 L2 bc
    let sp := mkShiftedCoefficients d
    krishnanJainInitCoeff d theta10 theta20 f1 f2 u =
      ((sp.phi * sp.varphi - sp.eta * sp.mu) / d.alphaBar *
          (∫ x in (0 : ℝ)..d.x1Bar, ∫ y in (0 : ℝ)..d.wBar,
            shiftedInit sp.chi1 theta10 (pt x y) * f1 x * u y) +
        (∫ x in d.x1Bar..(1 : ℝ), ∫ y in (0 : ℝ)..d.wBar,
          shiftedInit sp.chi2 theta20 (pt x y) * f2 x * u y)) /
      ((sp.phi * sp.varphi - sp.eta * sp.mu) / d.alphaBar *
          (∫ x in (0 : ℝ)..d.x1Bar, ∫ y in (0 : ℝ)..d.wBar, (f1 x * u y) ^ 2) +
        (∫ x in d.x1Bar..(1 : ℝ), ∫ y in (0 : ℝ)..d.wBar, (f2 x * u y) ^ 2)) := by
  intro d sp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw, _, _, hinit⟩ :=
    krishnanJain_shifted_eq g L1 L2 bc hkj
  rw [krishnanJainInitCoeff_apply, hw, (hinit theta10).1, (hinit theta20).2]

/-- Reduced homogeneous modal time factor (`\eqref{SolNoHomegeneo2b}`, line 716): when `ŝ = 0`,
the integrating-factor ODE solution `forwardIntegratingFactor 0 (fun _ ↦ -λ²) 0 K τ` reduces
to `K * exp (-λ² τ)`. -/
theorem krishnanJain_modalTime_eq (lam K tau : ℝ) :
    ODE.forwardIntegratingFactor 0 (fun _ ↦ -lam ^ 2) 0 K tau = K * Real.exp (-lam ^ 2 * tau) := by
  rw [ODE.forwardIntegratingFactor_hom, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_comm tau]

/-- Under `IsKrishnanJainParams` and any positive lateral eigenvalue `ε` (`lateralEigenEq = 0`)
with longitudinal compatibility `longitudinalEigenEq = 0`, the separated Krishnan-Jain mode
`Θ_m(p̄, τ) = K f_m(p̄ 0) cos(ε p̄ 1) exp(-λ² τ)` induces a classical dimensional
`IsBilayerCDRSSolution` with `dimlessField = shiftedField = Θ_m`. -/
theorem krishnanJain_homogMode_isBilayerCDRSSolution_of_lateral (g : BilayerGeometry)
    (L1 L2 : ThermalLayer) (bc : BilayerConvection) (hkj : IsKrishnanJainParams L1 L2 bc)
    {Tr : ℝ} (hTr : Tr ≠ 0) {eps lam K : ℝ} (heps : 0 < eps)
    (hlat : lateralEigenEq 0 0 (mkDimlessCoefficients g L1 L2 bc).wBar eps = 0)
    (hlam1 : 0 < (lam ^ 2 + (mkDimlessCoefficients g L1 L2 bc).nu1Bar) /
      (mkDimlessCoefficients g L1 L2 bc).alphaBar - eps ^ 2)
    (hlam2 : 0 < lam ^ 2 + (mkDimlessCoefficients g L1 L2 bc).nu2Bar - eps ^ 2)
    (hlon :
      let d := mkDimlessCoefficients g L1 L2 bc
      let sp := mkShiftedCoefficients d
      let si := mkScaledInterface sp 1
      let w1 := omega1 d sp lam eps
      let w2 := omega2 sp lam eps
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq (-d.biB) w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0) :
    let d := mkDimlessCoefficients g L1 L2 bc
    let sp := mkShiftedCoefficients d
    let si := mkScaledInterface sp 1
    let w1 := omega1 d sp lam eps
    let w2 := omega2 sp lam eps
    let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
    let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
    let f1 := f1Mode (d.biA / d.kappaBar) w1
    let f2 := f2Mode (a2Coeff w2 d.x1Bar j1 j2) (b2Coeff w2 d.x1Bar j1 j2) w2
    let Theta1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ K * f1 (q.1 0) * Real.cos (eps * q.1 1) * Real.exp (-lam ^ 2 * q.2)
    let Theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ K * f2 (q.1 0) * Real.cos (eps * q.1 1) * Real.exp (-lam ^ 2 * q.2)
    let sol1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ Tr * Theta1 (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
    let sol2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ Tr * Theta2 (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
    dimlessField g L2 Tr sol1 = Theta1 ∧ dimlessField g L2 Tr sol2 = Theta2 ∧
      shiftedField sp.chi1 Theta1 = Theta1 ∧ shiftedField sp.chi2 Theta2 = Theta2 ∧
      IsBilayerCDRSSolution g L1 L2 bc 0 0 (fun p ↦ sol1 (p, 0)) (fun p ↦ sol2 (p, 0))
        sol1 sol2 := by
  intro d sp si w1 w2 j1 j2 f1 f2 Theta1 Theta2 sol1 sol2
  obtain ⟨hpe1, hpe2, _, _, _, hbiAS, hbiBS, _, _, _, _, _, _⟩ :=
    krishnanJain_dimless_eq g L1 L2 bc hkj
  obtain ⟨hc1, hc2, hpsi1, hpsi2, _, _, _, _, _, _, hb10, hb1w, _, _, hbA, hbB,
    hcomp, _, hsf, hss, hsi⟩ := krishnanJain_shifted_eq g L1 L2 bc hkj
  have hpe : d.pe1 1 = d.alphaBar * d.pe2 1 := by
    dsimp only [d]; rw [hpe1, hpe2]; simp
  have hlat' : lateralEigenEq sp.bi10Bar sp.bi1wBar d.wBar eps = 0 := by
    dsimp only [d, sp]; rw [hb10, hb1w]; exact hlat
  have hlam1' : 0 < (lam ^ 2 + sp.psi1) / d.alphaBar - eps ^ 2 := by
    dsimp only [d, sp]; rw [hpsi1]; exact hlam1
  have hlam2' : 0 < lam ^ 2 + sp.psi2 - eps ^ 2 := by
    dsimp only [d, sp]; rw [hpsi2]; exact hlam2
  have hlon' : longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
      (b2Coeff w2 d.x1Bar j1 j2) = 0 := by
    dsimp only [d, sp, si, w1, w2, j1, j2]; rw [hbB, hbiBS]; exact hlon
  have hhom :=
    homogMode_isShiftedBilayerSolution d hpe hcomp (K := K) heps hlat' hlam1' hlam2' hlon'
  have hf1_eq : f1 = f1Mode sp.biABar w1 := by dsimp only [f1, d, sp]; rw [hbA, hbiAS]
  have hu_eq : (fun yBar ↦ Real.cos (eps * yBar)) = uMode sp.bi10Bar eps := by
    ext yBar; dsimp only [sp, d]; rw [hb10, krishnanJain_uMode_eq]
  have hT1_eq : Theta1 = fun q ↦ K * f1Mode sp.biABar w1 (q.1 0) * uMode sp.bi10Bar eps (q.1 1) *
      Real.exp (-lam ^ 2 * q.2) := by
    ext q; dsimp only [Theta1]; rw [← hf1_eq, ← hu_eq]
  have hT2_eq : Theta2 = fun q ↦ K * f2 (q.1 0) * uMode sp.bi10Bar eps (q.1 1) *
      Real.exp (-lam ^ 2 * q.2) := by
    ext q; dsimp only [Theta2]; rw [← hu_eq]
  have hdim1 : dimlessField g L2 Tr sol1 = Theta1 := by
    ext ⟨pBar, tau⟩
    simp only [dimlessField_apply, sol1]
    rw [smul_smul, inv_mul_cancel₀ g.x2_ne_zero, one_smul]
    have ht : L2.alpha / g.x2 ^ 2 * (g.x2 ^ 2 / L2.alpha * tau) = tau := by
      field_simp [g.x2_ne_zero, L2.alpha_ne_zero]
    rw [ht, mul_div_cancel_left₀ _ hTr]
  have hdim2 : dimlessField g L2 Tr sol2 = Theta2 := by
    ext ⟨pBar, tau⟩
    simp only [dimlessField_apply, sol2]
    rw [smul_smul, inv_mul_cancel₀ g.x2_ne_zero, one_smul]
    have ht : L2.alpha / g.x2 ^ 2 * (g.x2 ^ 2 / L2.alpha * tau) = tau := by
      field_simp [g.x2_ne_zero, L2.alpha_ne_zero]
    rw [ht, mul_div_cancel_left₀ _ hTr]
  have hinit1 : dimlessInit g Tr (fun p ↦ sol1 (p, 0)) = fun p ↦ Theta1 (p, 0) := by
    ext p
    simp only [dimlessInit_apply, sol1, mul_zero, smul_smul, inv_mul_cancel₀ g.x2_ne_zero,
      one_smul, mul_div_cancel_left₀ _ hTr]
  have hinit2 : dimlessInit g Tr (fun p ↦ sol2 (p, 0)) = fun p ↦ Theta2 (p, 0) := by
    ext p
    simp only [dimlessInit_apply, sol2, mul_zero, smul_smul, inv_mul_cancel₀ g.x2_ne_zero,
      one_smul, mul_div_cancel_left₀ _ hTr]
  have hsh1 : unshiftedField sp.chi1 Theta1 = Theta1 := by
    ext ⟨p, tau⟩; dsimp only [d, sp]; simp [hc1]
  have hsh2 : unshiftedField sp.chi2 Theta2 = Theta2 := by
    ext ⟨p, tau⟩; dsimp only [d, sp]; simp [hc2]
  have hsh_sol : IsShiftedBilayerSolution d sp
      (shiftedSource sp.chi1 0) (shiftedSource sp.chi2 0)
      (shiftedInit sp.chi1 (fun p ↦ Theta1 (p, 0)))
      (shiftedInit sp.chi2 (fun p ↦ Theta2 (p, 0)))
      (unshiftedField sp.chi1 Theta1) (unshiftedField sp.chi2 Theta2) := by
    dsimp only [d, sp] at hss hsi ⊢
    rw [hss.1, hss.2, (hsi _).1, (hsi _).2, hsh1, hsh2, hT1_eq, hT2_eq]
    exact hhom
  have hdim_sol : IsDimlessBilayerSolution d 0 0 (fun p ↦ Theta1 (p, 0))
      (fun p ↦ Theta2 (p, 0)) Theta1 Theta2 :=
    (isShiftedBilayerSolution_iff d 0 0 (fun p ↦ Theta1 (p, 0))
      (fun p ↦ Theta2 (p, 0)) Theta1 Theta2).mp hsh_sol
  rw [← hinit1, ← hinit2, ← hdim1, ← hdim2, ← krishnanJain_dimlessSource_zero g L2 Tr] at hdim_sol
  dsimp only [d, sp] at hsf ⊢
  exact ⟨hdim1, hdim2, (hsf Theta1).1, (hsf Theta2).2,
    (isDimlessBilayerSolution_iff g L1 L2 bc hTr 0 0 (fun p ↦ sol1 (p, 0))
      (fun p ↦ sol2 (p, 0)) sol1 sol2).mp hdim_sol⟩

/-- **Krishnan-Jain Separated Solution Theorem** (`\eqref{Par_nuevos_simp2}`–
`\eqref{SolNoHomegeneo2b}`): for every mode index `n > 0` (`ε = n π / w̄`) and longitudinal
eigenvalue `λ` under `IsKrishnanJainParams`, the separated mode
`Θ_m(p̄, τ) = K f_m(p̄ 0) cos(ε p̄ 1) exp(-λ² τ)` induces a classical dimensional
`IsBilayerCDRSSolution` via `dimlessField = shiftedField`. -/
theorem krishnanJain_homogMode_isBilayerCDRSSolution (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) (hkj : IsKrishnanJainParams L1 L2 bc) {Tr : ℝ} (hTr : Tr ≠ 0)
    {n : ℕ} (hn : 0 < n) {lam K : ℝ}
    (hlam1 : 0 < (lam ^ 2 + (mkDimlessCoefficients g L1 L2 bc).nu1Bar) /
      (mkDimlessCoefficients g L1 L2 bc).alphaBar -
      ((n : ℝ) * Real.pi / (mkDimlessCoefficients g L1 L2 bc).wBar) ^ 2)
    (hlam2 : 0 < lam ^ 2 + (mkDimlessCoefficients g L1 L2 bc).nu2Bar -
      ((n : ℝ) * Real.pi / (mkDimlessCoefficients g L1 L2 bc).wBar) ^ 2)
    (hlon :
      let d := mkDimlessCoefficients g L1 L2 bc
      let sp := mkShiftedCoefficients d
      let si := mkScaledInterface sp 1
      let eps := (n : ℝ) * Real.pi / d.wBar
      let w1 := omega1 d sp lam eps
      let w2 := omega2 sp lam eps
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq (-d.biB) w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0) :
    let d := mkDimlessCoefficients g L1 L2 bc
    let sp := mkShiftedCoefficients d
    let si := mkScaledInterface sp 1
    let eps := (n : ℝ) * Real.pi / d.wBar
    let w1 := omega1 d sp lam eps
    let w2 := omega2 sp lam eps
    let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
    let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
    let f1 := f1Mode (d.biA / d.kappaBar) w1
    let f2 := f2Mode (a2Coeff w2 d.x1Bar j1 j2) (b2Coeff w2 d.x1Bar j1 j2) w2
    let Theta1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ K * f1 (q.1 0) * Real.cos (eps * q.1 1) * Real.exp (-lam ^ 2 * q.2)
    let Theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ K * f2 (q.1 0) * Real.cos (eps * q.1 1) * Real.exp (-lam ^ 2 * q.2)
    let sol1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ Tr * Theta1 (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
    let sol2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ Tr * Theta2 (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
    dimlessField g L2 Tr sol1 = Theta1 ∧ dimlessField g L2 Tr sol2 = Theta2 ∧
      shiftedField sp.chi1 Theta1 = Theta1 ∧ shiftedField sp.chi2 Theta2 = Theta2 ∧
      IsBilayerCDRSSolution g L1 L2 bc 0 0 (fun p ↦ sol1 (p, 0)) (fun p ↦ sol2 (p, 0))
        sol1 sol2 := by
  intro d sp si eps
  have heps : 0 < eps := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_pos (mul_pos hn_pos Real.pi_pos) d.wBar_pos
  have hlat : lateralEigenEq 0 0 d.wBar eps = 0 :=
    (krishnanJain_lateral_eigenvalue_iff d.wBar_pos heps).mpr ⟨n, hn, rfl⟩
  exact krishnanJain_homogMode_isBilayerCDRSSolution_of_lateral g L1 L2 bc hkj hTr heps
    hlat hlam1 hlam2 hlon

/-- Non-vacuity witness showing that `krishnanJain_homogMode_isBilayerCDRSSolution` yields a
nontrivial (`sol1 ≠ 0`, `sol2 ≠ 0`) dimensional `IsBilayerCDRSSolution` on genuine physical
parameters with nonzero left/right convection (`h_A = 1`, `h_B = π² / 4`). -/
theorem krishnanJain_homogMode_nonempty :
    ∃ (g : BilayerGeometry) (L1 L2 : ThermalLayer) (bc : BilayerConvection)
      (T10 T20 : EuclideanSpace ℝ (Fin 2) → ℝ)
      (sol1 sol2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ),
      IsKrishnanJainParams L1 L2 bc ∧ 0 < bc.hA ∧ 0 < bc.hB ∧
        sol1 (pt 0 0, 0) ≠ 0 ∧ sol2 (pt 1 0, 0) ≠ 0 ∧
        IsBilayerCDRSSolution g L1 L2 bc 0 0 T10 T20 sol1 sol2 := by
  obtain ⟨hkj, hhA, hhB, _, _, _, hw1r, hw2r, _, hw2, _, _, hb2, hlon⟩ :=
    kjWitness_spec 1 (by norm_num)
  set d := mkDimlessCoefficients kjWitnessGeom kjWitnessLayer kjWitnessLayer kjWitnessBC
  set sp := mkShiftedCoefficients d
  set si := mkScaledInterface sp 1
  set lam : ℝ := Real.sqrt (Real.pi ^ 2 + (Real.pi / 2) ^ 2)
  set eps : ℝ := Real.pi
  set w1 := omega1 d sp lam eps
  set w2 := omega2 sp lam eps
  set j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
  set j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
  have hsp := krishnanJain_shifted_eq kjWitnessGeom kjWitnessLayer kjWitnessLayer kjWitnessBC hkj
  have hd := krishnanJain_dimless_eq kjWitnessGeom kjWitnessLayer kjWitnessLayer kjWitnessBC hkj
  have hwBar : d.wBar = 1 := by simp [d, mkDimlessCoefficients_wBar, kjWitnessGeom]
  have heps_n : ((1 : ℕ) : ℝ) * Real.pi / d.wBar = eps := by rw [hwBar]; simp [eps]
  have hlam1 : 0 < (lam ^ 2 + d.nu1Bar) / d.alphaBar -
      ((1 : ℕ) * Real.pi / d.wBar) ^ 2 := by
    rw [heps_n, ← hsp.2.2.1]; exact hw1r
  have hlam2 : 0 < lam ^ 2 + d.nu2Bar - ((1 : ℕ) * Real.pi / d.wBar) ^ 2 := by
    rw [heps_n, ← hsp.2.2.2.1]; exact hw2r
  have hlon' :
      let eps' := ((1 : ℕ) : ℝ) * Real.pi / d.wBar
      let w1' := omega1 d sp lam eps'
      let w2' := omega2 sp lam eps'
      let j1' := interfaceValJ1 si sp.biABar w1' d.x1Bar
      let j2' := interfaceFluxJ2 si sp.biABar w1' d.x1Bar
      longitudinalEigenEq (-d.biB) w2' (a2Coeff w2' d.x1Bar j1' j2')
        (b2Coeff w2' d.x1Bar j1' j2') = 0 := by
    dsimp only
    rw [heps_n, ← hd.2.2.2.2.2.2.1, ← hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact hlon
  obtain ⟨_, _, _, _, hsol⟩ := krishnanJain_homogMode_isBilayerCDRSSolution kjWitnessGeom
    kjWitnessLayer kjWitnessLayer kjWitnessBC hkj (Tr := 1) one_ne_zero
    (n := 1) one_pos (lam := lam) (K := 1) hlam1 hlam2 hlon'
  refine ⟨kjWitnessGeom, kjWitnessLayer, kjWitnessLayer, kjWitnessBC, _, _, _, _,
    hkj, hhA, hhB, ?_, ?_, hsol⟩
  · simp [kjWitnessGeom, kjWitnessLayer, f1Mode_apply]
  · dsimp only
    rw [heps_n]
    have hb2' : b2Coeff w2 d.x1Bar j1 j2 = 2 / Real.pi := by simpa using hb2
    change 1 * (1 * f2Mode (a2Coeff w2 d.x1Bar j1 j2) (b2Coeff w2 d.x1Bar j1 j2) w2
        ((kjWitnessGeom.x2⁻¹ • pt 1 0) 0) *
      Real.cos (eps * ((kjWitnessGeom.x2⁻¹ • pt 1 0) 1)) *
      Real.exp (-lam ^ 2 * (kjWitnessLayer.alpha / kjWitnessGeom.x2 ^ 2 * 0))) ≠ 0
    rw [hb2']
    simp only [kjWitnessGeom, kjWitnessLayer, f2Mode_apply, inv_one, one_smul, pt_zero, pt_one,
      mul_zero, Real.cos_zero, Real.exp_zero, mul_one, one_mul]
    rw [show w2 = Real.pi / 2 from hw2, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num [Real.pi_ne_zero]

end Papers.arxiv_2511_07453
