module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. S. Glavatskiy, "Non-equilibrium
   distribution function in ultra-fast processes", arXiv:2502.11530 (v1),
   https://arxiv.org/abs/2502.11530. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11530.Differential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inertial Heat Conduction and Non-Equilibrium Work in Ultra-Fast Processes

This module formalizes the two physical applications of Glavatskiy's transient non-equilibrium
thermodynamics (`arXiv:2502.11530v1`), building directly on `nonEq_gibbs_relation`
(Eq. (10)), `meanPressure`, and `internalPressure` from `Differential.lean`:

1. **Inertial heat conduction** (Eqs. (12)–(16)): derivation of the two-body
   entropy balance $T_{1,2}\dot{S}_{1,2} = \dot{\langle E \rangle}_{1,2} +
   \tau_E \ddot{\langle E \rangle}_{1,2}$ from `nonEq_gibbs_relation` at constant volume and
   particle number, total entropy production $\dot{S}_1 + \dot{S}_2$ under energy conservation
   (Eq. (12)), validation of the Maxwell–Cattaneo–Vernotte (MCV) constitutive law via the
   second law of thermodynamics, and a bivariate `ContDiff ℝ 2` spacetime derivation of the
   hyperbolic telegrapher wave equation via mixed-partial symmetry (`IsSymmSndFDerivAt`) together
   with the shift-time formula $\tau_E = \kappa / (c_v u^2)$ and an explicit damped wave witness.
2. **Non-equilibrium work** (Eqs. (9), (17)–(19)): relation between external
   mechanical pressure $p = \mathrm{meanPressure}$ and internal thermodynamic pressure
   $P = \mathrm{internalPressure}$ via the adiabatic compressibility
   $\beta_S = -V^{-1}(\partial p/\partial V)|_S = 1/(\rho_m c^2)$, and derivation of the adiabatic
   non-equilibrium work differential $\mathrm{d}A|_S$ directly from `nonEq_gibbs_relation`.

## Main declarations

- `Papers.«arxiv-2502.11530».counterexample_eq23_printed_sign`: counterexample showing the sign
  discrepancy in the printed two-body entropy production formula (Eq. (14)) under energy
  balance (Eq. (12)).
- `Papers.«arxiv-2502.11530».twoBody_entropyProduction_of_gibbs`,
  `Papers.«arxiv-2502.11530».twoBody_entropyProduction_eq`,
  `Papers.«arxiv-2502.11530».twoBody_entropyProduction_of_deriv`: two-body entropy production
  $\dot{S}_1 + \dot{S}_2 = (J + \tau_E \dot{J})(T_1 - T_2)/(T_1 T_2)$ derived from
  `nonEq_gibbs_relation` and Eq. (12).
- `Papers.«arxiv-2502.11530».twoBody_entropyProduction_mcv`,
  `Papers.«arxiv-2502.11530».twoBody_entropyProduction_mcv_nonneg`,
  `Papers.«arxiv-2502.11530».twoBody_entropyProduction_mcv_eq_zero_iff`,
  `Papers.«arxiv-2502.11530».twoBody_entropyProduction_fourier`: second-law non-negativity and
  Fourier limit under the MCV constitutive law $J + \tau_E \dot{J} = K(T_1 - T_2)$.
- `Papers.«arxiv-2502.11530».partialT`, `Papers.«arxiv-2502.11530».partialX`,
  `Papers.«arxiv-2502.11530».partialT_partialX_eq_partialX_partialT`,
  `Papers.«arxiv-2502.11530».telegrapher_pde_of_contDiff`,
  `Papers.«arxiv-2502.11530».thermalWaveSpeed`,
  `Papers.«arxiv-2502.11530».shiftTime_eq_conductivity_div_speed_sq`,
  `Papers.«arxiv-2502.11530».exists_telegrapher_wave_solution`: bivariate `ContDiff ℝ 2` PDE
  derivation of the telegrapher equation, shift-time formula (Eq. (16)), and explicit damped
  thermal wave solution.
- `Papers.«arxiv-2502.11530».mechanicalWorkIncrement`,
  `Papers.«arxiv-2502.11530».counterexample_eq28_compressibility_inversion`,
  `Papers.«arxiv-2502.11530».internalPressure_sub_meanPressure_div_volume`,
  `Papers.«arxiv-2502.11530».adiabatic_nonEq_work_of_gibbs`,
  `Papers.«arxiv-2502.11530».adiabatic_quasiEq_work_of_gibbs`: internal vs. external pressure
  compressibility relations and adiabatic non-equilibrium work differential derived from
  `nonEq_gibbs_relation`.

## Source correspondence

- Eqs. (12)–(14) (`submit-arxiv.tex:220-240`):
  `counterexample_eq23_printed_sign`, `twoBody_entropyProduction_of_gibbs`,
  `twoBody_entropyProduction_eq`, `twoBody_entropyProduction_of_deriv`.
- Eq. (15) (`submit-arxiv.tex:218, 244-246`): `twoBody_entropyProduction_mcv`,
  `twoBody_entropyProduction_mcv_nonneg`, `twoBody_entropyProduction_mcv_eq_zero_iff`,
  `twoBody_entropyProduction_fourier`.
- Eq. (16) (`submit-arxiv.tex:250-255`): `partialT`, `partialX`,
  `partialT_partialX_eq_partialX_partialT`, `telegrapher_pde_of_contDiff`,
  `telegrapher_pde_zero_shift`, `thermalWaveSpeed`, `shiftTime_eq_conductivity_div_speed_sq`,
  `exists_telegrapher_wave_solution`.
- Eqs. (9), (17) (`submit-arxiv.tex:173-179`, `265-267`):
  `mechanicalWorkIncrement`.
- Eqs. (18)–(19) (`submit-arxiv.tex:273-277`, `281-283`):
  `counterexample_eq28_compressibility_inversion`, `internalPressure_sub_meanPressure_div_volume`,
  `adiabatic_nonEq_work_of_gibbs`, `adiabatic_quasiEq_work_of_gibbs`.

## Formalization notes

- Sign convention in Eq. (14) (`submit-arxiv.tex:239`) and Eq. (15) / Fourier's law
  (`submit-arxiv.tex:218, 245`): with $\dot{\langle E \rangle}_1 = -J$ and
  $\dot{\langle E \rangle}_2 = +J$ (Eq. (12)), substituting
  $\dot{S}_{1,2} = (\dot{\langle E \rangle}_{1,2} + \tau_E \ddot{\langle E \rangle}_{1,2})/T_{1,2}$
  yields $\dot{S}_1 + \dot{S}_2 = +(J + \tau_E \dot{J})(T_1 - T_2)/(T_1 T_2)$, rather than
  $-(J + \tau_E \dot{J})(T_1 - T_2)/(T_1 T_2)$; correspondingly, heat flow from $T_1 > T_2$
  ($J > 0$) with non-negative entropy production requires
  $J + \tau_E \dot{J} = +K(T_1 - T_2)$.
- Compressibility inversion in Eq. (18) (`submit-arxiv.tex:273-277`): substituting
  $\beta_S = -V^{-1}(\partial p/\partial V)|_S = 1/(\rho_m c^2)$ gives
  $(\partial p/\partial V)|_S = -V/(\rho_m c^2)$ and hence
  $(P - p)/V = -\tau_E (\dot{V}/(\rho_m c^2))$, whereas $(P - p)/(\rho_m c^2) = -\tau_E (\dot{V}/V)$
  holds when $-V^{-1}(\partial p/\partial V)|_S = \rho_m c^2$.
- Duplicate LaTeX label key `eq/28` on `submit-arxiv.tex:273` (Eq. (18)) and `submit-arxiv.tex:281`
  (Eq. (19)): both identities are formalized separately below. See
  `Papers/arxiv-2502.11530/README.md`.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2502_11530

/-! ### Inertial Heat Conduction and Maxwell–Cattaneo–Vernotte Law -/

/-- Counterexample showing that Eq. (12) ($\dot{E}_1 = -J, \dot{E}_2 = +J$) and
Eq. (13) ($T_{1,2}\dot{S}_{1,2} = \dot{E}_{1,2} + \tau_E \ddot{E}_{1,2}$) do not imply the
printed sign $-(J + \tau_E \dot{J})(T_1 - T_2)/(T_1 T_2)$ in Eq. (14)
(`submit-arxiv.tex:239`) for two bodies at $T_1 = 2 > T_2 = 1 > 0$ with $J = 1 > 0$. -/
theorem counterexample_eq23_printed_sign :
    ∃ (T₁ T₂ τE J dJ dE₁ dE₂ ddE₁ ddE₂ dS₁ dS₂ : ℝ),
      0 < T₂ ∧ T₂ < T₁ ∧ 0 < J ∧
      dE₁ = -J ∧ dE₂ = J ∧ ddE₁ = -dJ ∧ ddE₂ = dJ ∧
      T₁ * dS₁ = dE₁ + τE * ddE₁ ∧
      T₂ * dS₂ = dE₂ + τE * ddE₂ ∧
      dS₁ + dS₂ ≠ -(J + τE * dJ) * (T₁ - T₂) / (T₁ * T₂) := by
  refine ⟨2, 1, 0, 1, 0, -1, 1, 0, 0, -(1 / 2 : ℝ), 1, ?_⟩
  norm_num

/-- **Two-body transient entropy production** (amended Eq. (14)): given energy balance
$\dot{E}_1 = -J$, $\dot{E}_2 = +J$ (Eq. (12)), second derivatives $\ddot{E}_1 = -\dot{J}$,
$\ddot{E}_2 = +\dot{J}$, and the fast Gibbs relations $T_{1,2}\dot{S}_{1,2} = \dot{E}_{1,2} +
\tau_E \ddot{E}_{1,2}$ (Eq. (13)) with $T_1, T_2 \neq 0$, total entropy production is
$\dot{S}_1 + \dot{S}_2 = (J + \tau_E \dot{J})(T_1 - T_2)/(T_1 T_2)$. -/
theorem twoBody_entropyProduction_eq {T₁ T₂ τE J dJ dE₁ dE₂ ddE₁ ddE₂ dS₁ dS₂ : ℝ}
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hbal₁ : dE₁ = -J) (hbal₂ : dE₂ = J)
    (hddE₁ : ddE₁ = -dJ) (hddE₂ : ddE₂ = dJ)
    (hgibbs₁ : T₁ * dS₁ = dE₁ + τE * ddE₁)
    (hgibbs₂ : T₂ * dS₂ = dE₂ + τE * ddE₂) :
    dS₁ + dS₂ = (J + τE * dJ) * (T₁ - T₂) / (T₁ * T₂) := by
  rw [hbal₁, hddE₁] at hgibbs₁
  rw [hbal₂, hddE₂] at hgibbs₂
  have hdS₁ : dS₁ = -(J + τE * dJ) / T₁ := by
    rw [eq_div_iff hT₁]
    linarith
  have hdS₂ : dS₂ = (J + τE * dJ) / T₂ := by
    rw [eq_div_iff hT₂]
    linarith
  rw [hdS₁, hdS₂]
  field_simp
  ring

/-- **Two-body entropy production derived directly from the non-equilibrium Gibbs relation**
(Eq. (10) $\to$ Eq. (13) $\to$ Eq. (14)): specializing `nonEq_gibbs_relation`
at constant volume and particle number ($\mathrm{d}V = \mathrm{d}\dot{V} = \mathrm{d}\langle N
\rangle = \mathrm{d}\dot{\langle N \rangle} = 0$) for each body yields Eq. (13), and
combining with energy conservation (Eq. (12)) yields
$\dot{S}_1 + \dot{S}_2 = (J + \tau_E \dot{J})(T_1 - T_2)/(T_1 T_2)$. -/
theorem twoBody_entropyProduction_of_gibbs
    {T₁ T₂ S₁ S₂ μ₁ μ₂ τE τN meanN₁ meanN₂ meanDE₁ meanDE₂ meanDN₁ meanDN₂ P₁ P₂ p₁ p₂
      dT₁ dT₂ dS₁ dS₂ dμ₁ dμ₂ dτE dτN dE₁ dE₂ ddE₁ ddE₂ dΩ₁ dΩ₂ J dJ : ℝ}
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hΩ₁_diff : dΩ₁ = -(T₁ * dS₁ + S₁ * dT₁) + dE₁ - (μ₁ * 0 + meanN₁ * dμ₁) +
      (τE * ddE₁ + meanDE₁ * dτE) - (μ₁ * τN * 0 + meanDN₁ * (μ₁ * dτN + τN * dμ₁)))
    (hΩ₁_10 : dΩ₁ = -S₁ * dT₁ - meanN₁ * dμ₁ - P₁ * 0 - p₁ * τE * 0 -
      meanDN₁ * (μ₁ * dτN + τN * dμ₁) + meanDE₁ * dτE)
    (hΩ₂_diff : dΩ₂ = -(T₂ * dS₂ + S₂ * dT₂) + dE₂ - (μ₂ * 0 + meanN₂ * dμ₂) +
      (τE * ddE₂ + meanDE₂ * dτE) - (μ₂ * τN * 0 + meanDN₂ * (μ₂ * dτN + τN * dμ₂)))
    (hΩ₂_10 : dΩ₂ = -S₂ * dT₂ - meanN₂ * dμ₂ - P₂ * 0 - p₂ * τE * 0 -
      meanDN₂ * (μ₂ * dτN + τN * dμ₂) + meanDE₂ * dτE)
    (hbal₁ : dE₁ = -J) (hbal₂ : dE₂ = J)
    (hddE₁ : ddE₁ = -dJ) (hddE₂ : ddE₂ = dJ) :
    dS₁ + dS₂ = (J + τE * dJ) * (T₁ - T₂) / (T₁ * T₂) := by
  have hg₁ := nonEq_gibbs_relation (dMeanN := 0) (dMeanDN := 0) (dV := 0) (ddV := 0)
    hΩ₁_diff hΩ₁_10
  have hg₂ := nonEq_gibbs_relation (dMeanN := 0) (dMeanDN := 0) (dV := 0) (ddV := 0)
    hΩ₂_diff hΩ₂_10
  simp only [mul_zero, sub_zero, add_zero] at hg₁ hg₂
  exact twoBody_entropyProduction_eq hT₁ hT₂ hbal₁ hbal₂ hddE₁ hddE₂ hg₁ hg₂

/-- Differential-calculus version of `twoBody_entropyProduction_eq` deriving
$\ddot{E}_{1,2} = \mp \dot{J}$ directly from time-differentiable flux
$J : \mathbb{R} \to \mathbb{R}$ and energy balance (Eq. (12)). -/
theorem twoBody_entropyProduction_of_deriv {J dE₁ dE₂ : ℝ → ℝ} {t T₁ T₂ τE dJ dS₁ dS₂ : ℝ}
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hbal₁ : ∀ s, dE₁ s = -J s) (hbal₂ : ∀ s, dE₂ s = J s)
    (hJ : HasDerivAt J dJ t)
    (hgibbs₁ : T₁ * dS₁ = dE₁ t + τE * deriv dE₁ t)
    (hgibbs₂ : T₂ * dS₂ = dE₂ t + τE * deriv dE₂ t) :
    dS₁ + dS₂ = (J t + τE * dJ) * (T₁ - T₂) / (T₁ * T₂) := by
  have hd1 : deriv dE₁ t = -dJ := by
    have hfun : dE₁ = fun s ↦ -J s := funext hbal₁
    rw [hfun]
    exact (hJ.neg).deriv
  have hd2 : deriv dE₂ t = dJ := by
    have hfun : dE₂ = J := funext hbal₂
    rw [hfun]
    exact hJ.deriv
  exact twoBody_entropyProduction_eq hT₁ hT₂ (hbal₁ t) (hbal₂ t) hd1 hd2 hgibbs₁ hgibbs₂

/-- **Entropy production under the Maxwell–Cattaneo–Vernotte (MCV) constitutive law**
(amended Eq. (15)): substituting $J + \tau_E \dot{J} = K(T_1 - T_2)$ into
`twoBody_entropyProduction_eq` yields $\dot{S}_1 + \dot{S}_2 = K(T_1 - T_2)^2 / (T_1 T_2)$. -/
theorem twoBody_entropyProduction_mcv {T₁ T₂ τE K J dJ dE₁ dE₂ ddE₁ ddE₂ dS₁ dS₂ : ℝ}
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hbal₁ : dE₁ = -J) (hbal₂ : dE₂ = J)
    (hddE₁ : ddE₁ = -dJ) (hddE₂ : ddE₂ = dJ)
    (hgibbs₁ : T₁ * dS₁ = dE₁ + τE * ddE₁)
    (hgibbs₂ : T₂ * dS₂ = dE₂ + τE * ddE₂)
    (hmcv : J + τE * dJ = K * (T₁ - T₂)) :
    dS₁ + dS₂ = K * (T₁ - T₂) ^ 2 / (T₁ * T₂) := by
  rw [twoBody_entropyProduction_eq hT₁ hT₂ hbal₁ hbal₂ hddE₁ hddE₂ hgibbs₁ hgibbs₂, hmcv]
  ring

/-- **Second law of thermodynamics for MCV inertial heat conduction**: for $K \ge 0$ and
$T_1, T_2 > 0$, total entropy production is non-negative. -/
theorem twoBody_entropyProduction_mcv_nonneg {T₁ T₂ τE K J dJ dE₁ dE₂ ddE₁ ddE₂ dS₁ dS₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hK : 0 ≤ K)
    (hbal₁ : dE₁ = -J) (hbal₂ : dE₂ = J)
    (hddE₁ : ddE₁ = -dJ) (hddE₂ : ddE₂ = dJ)
    (hgibbs₁ : T₁ * dS₁ = dE₁ + τE * ddE₁)
    (hgibbs₂ : T₂ * dS₂ = dE₂ + τE * ddE₂)
    (hmcv : J + τE * dJ = K * (T₁ - T₂)) :
    0 ≤ dS₁ + dS₂ := by
  rw [twoBody_entropyProduction_mcv hT₁.ne' hT₂.ne' hbal₁ hbal₂ hddE₁ hddE₂ hgibbs₁ hgibbs₂ hmcv]
  exact div_nonneg (mul_nonneg hK (sq_nonneg _)) (mul_pos hT₁ hT₂).le

/-- Equilibrium characterization: for strict conductance $K > 0$ and $T_1, T_2 > 0$, total entropy
production vanishes if and only if $T_1 = T_2$. -/
theorem twoBody_entropyProduction_mcv_eq_zero_iff
    {T₁ T₂ τE K J dJ dE₁ dE₂ ddE₁ ddE₂ dS₁ dS₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hK : 0 < K)
    (hbal₁ : dE₁ = -J) (hbal₂ : dE₂ = J)
    (hddE₁ : ddE₁ = -dJ) (hddE₂ : ddE₂ = dJ)
    (hgibbs₁ : T₁ * dS₁ = dE₁ + τE * ddE₁)
    (hgibbs₂ : T₂ * dS₂ = dE₂ + τE * ddE₂)
    (hmcv : J + τE * dJ = K * (T₁ - T₂)) :
    dS₁ + dS₂ = 0 ↔ T₁ = T₂ := by
  rw [twoBody_entropyProduction_mcv hT₁.ne' hT₂.ne' hbal₁ hbal₂ hddE₁ hddE₂ hgibbs₁ hgibbs₂ hmcv,
    div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  have hden : T₁ * T₂ ≠ 0 := (mul_pos hT₁ hT₂).ne'
  simp [hK.ne', hden]

/-- Slow-process reduction ($\tau_E = 0$): under Fourier's law $J = K(T_1 - T_2)$, total entropy
production is $J(T_1 - T_2)/(T_1 T_2)$. -/
theorem twoBody_entropyProduction_fourier {T₁ T₂ K J dE₁ dE₂ ddE₁ ddE₂ dS₁ dS₂ : ℝ}
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hbal₁ : dE₁ = -J) (hbal₂ : dE₂ = J)
    (hgibbs₁ : T₁ * dS₁ = dE₁ + 0 * ddE₁)
    (hgibbs₂ : T₂ * dS₂ = dE₂ + 0 * ddE₂)
    (hfourier : J = K * (T₁ - T₂)) :
    dS₁ + dS₂ = J * (T₁ - T₂) / (T₁ * T₂) := by
  have h := twoBody_entropyProduction_mcv (τE := 0) (dJ := 0) (ddE₁ := 0) (ddE₂ := 0)
    hT₁ hT₂ hbal₁ hbal₂ (by ring) rfl
    (by simpa using hgibbs₁) (by simpa using hgibbs₂) (by simpa using hfourier)
  rw [h, hfourier]
  ring

/-! ### Bivariate Spacetime Derivation of the Telegrapher Wave Equation (Eq. (16)) -/

/-- Temporal partial derivative $\partial_t u(t, x)$ of a spacetime scalar field
$u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
noncomputable def partialT (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ u p (1, 0)

/-- Spatial partial derivative $\partial_x u(t, x)$ of a spacetime scalar field
$u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
noncomputable def partialX (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ u p (0, 1)

private lemma hasDerivAt_sliceT {u : ℝ × ℝ → ℝ} {t x : ℝ} (hu : DifferentiableAt ℝ u (t, x)) :
    HasDerivAt (fun s ↦ u (s, x)) (partialT u (t, x)) t := by
  have hmap : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hu.hasFDerivAt.comp_hasDerivAt t hmap).congr_deriv (by simp [partialT])

private lemma hasDerivAt_sliceX {u : ℝ × ℝ → ℝ} {t x : ℝ} (hu : DifferentiableAt ℝ u (t, x)) :
    HasDerivAt (fun y ↦ u (t, y)) (partialX u (t, x)) x := by
  have hmap : HasDerivAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact (hu.hasFDerivAt.comp_hasDerivAt x hmap).congr_deriv (by simp [partialX])

private lemma fderiv_apply_eq_iteratedFDeriv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiff ℝ 2 u) (v w : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ u q v) p w = iteratedFDeriv ℝ 2 u p ![w, v] := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) p :=
    ((ContDiff.fderiv_right (m := 1) hu (by norm_num)).differentiable
      (by norm_num)).differentiableAt
  have hclm : HasFDerivAt (fun q ↦ fderiv ℝ u q v)
      ((fderiv ℝ (fderiv ℝ u) p).flip v) p :=
    (hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).congr_fderiv (by simp)
  rw [hclm.fderiv]
  simp [iteratedFDeriv_two_apply]

/-- **Commutation of mixed spacetime partial derivatives**
$\partial_t \partial_x u(t, x) = \partial_x \partial_t u(t, x)$ for any $C^2$ field
$u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, derived from Schwarz's theorem
(`ContDiffAt.isSymmSndFDerivAt`). -/
theorem partialT_partialX_eq_partialX_partialT {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (p : ℝ × ℝ) :
    partialT (partialX u) p = partialX (partialT u) p := by
  have hsymm : IsSymmSndFDerivAt ℝ u p :=
    hu.contDiffAt.isSymmSndFDerivAt (by simp)
  unfold partialT partialX
  rw [fderiv_apply_eq_iteratedFDeriv hu (0, 1) (1, 0),
    fderiv_apply_eq_iteratedFDeriv hu (1, 0) (0, 1)]
  exact hsymm.iteratedFDeriv_cons

/-- **Telegrapher (damped hyperbolic wave) PDE for inertial heat transport**
(`submit-arxiv.tex:250`): for $C^2$ spacetime temperature and heat-flux fields
$T, J : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ satisfying local energy conservation
$c_v\,\partial_t T(t, x) + \partial_x J(t, x) = 0$ and the Maxwell–Cattaneo–Vernotte constitutive
law $J(t, x) + \tau_E\,\partial_t J(t, x) = -\kappa\,\partial_x T(t, x)$ everywhere with
$c_v \neq 0$, the temperature field solves
$\tau_E\,\partial_t^2 T(t, x) + \partial_t T(t, x) = (\kappa / c_v)\,\partial_x^2 T(t, x)$. -/
theorem telegrapher_pde_of_contDiff {Tfield Jfield : ℝ × ℝ → ℝ}
    (hT : ContDiff ℝ 2 Tfield) (hJ : ContDiff ℝ 2 Jfield)
    {cᵥ κ τE : ℝ} (hcᵥ : cᵥ ≠ 0)
    (henergy : ∀ t x, cᵥ * partialT Tfield (t, x) + partialX Jfield (t, x) = 0)
    (hmcv : ∀ t x, Jfield (t, x) + τE * partialT Jfield (t, x) = -κ * partialX Tfield (t, x))
    (t x : ℝ) :
    τE * partialT (partialT Tfield) (t, x) + partialT Tfield (t, x) =
      (κ / cᵥ) * partialX (partialX Tfield) (t, x) := by
  have hT_dt : Differentiable ℝ (partialT Tfield) := fun p ↦
    (((ContDiff.fderiv_right (m := 1) hT (by norm_num)).differentiable
      (by norm_num)).differentiableAt.clm_apply (differentiableAt_const _))
  have hT_dx : Differentiable ℝ (partialX Tfield) := fun p ↦
    (((ContDiff.fderiv_right (m := 1) hT (by norm_num)).differentiable
      (by norm_num)).differentiableAt.clm_apply (differentiableAt_const _))
  have hJ_dt : Differentiable ℝ (partialT Jfield) := fun p ↦
    (((ContDiff.fderiv_right (m := 1) hJ (by norm_num)).differentiable
      (by norm_num)).differentiableAt.clm_apply (differentiableAt_const _))
  have hJ_dx : Differentiable ℝ (partialX Jfield) := fun p ↦
    (((ContDiff.fderiv_right (m := 1) hJ (by norm_num)).differentiable
      (by norm_num)).differentiableAt.clm_apply (differentiableAt_const _))
  have henergy_t :
      cᵥ * partialT (partialT Tfield) (t, x) + partialT (partialX Jfield) (t, x) = 0 := by
    have h1 : HasDerivAt (fun s ↦ cᵥ * partialT Tfield (s, x) + partialX Jfield (s, x))
        (cᵥ * partialT (partialT Tfield) (t, x) + partialT (partialX Jfield) (t, x)) t :=
      ((hasDerivAt_sliceT (hT_dt (t, x))).const_mul cᵥ).add (hasDerivAt_sliceT (hJ_dx (t, x)))
    have h0 : (fun s ↦ cᵥ * partialT Tfield (s, x) + partialX Jfield (s, x)) = fun _ ↦ 0 :=
      funext fun s ↦ henergy s x
    rw [h0] at h1
    exact h1.unique (hasDerivAt_const t (0 : ℝ))
  have hmcv_x : partialX Jfield (t, x) + τE * partialX (partialT Jfield) (t, x) =
      -κ * partialX (partialX Tfield) (t, x) := by
    have h1 : HasDerivAt (fun y ↦ Jfield (t, y) + τE * partialT Jfield (t, y))
        (partialX Jfield (t, x) + τE * partialX (partialT Jfield) (t, x)) x :=
      (hasDerivAt_sliceX ((ContDiff.differentiable hJ (by norm_num)) (t, x))).add
        ((hasDerivAt_sliceX (hJ_dt (t, x))).const_mul τE)
    have h2 : HasDerivAt (fun y ↦ -κ * partialX Tfield (t, y))
        (-κ * partialX (partialX Tfield) (t, x)) x :=
      (hasDerivAt_sliceX (hT_dx (t, x))).const_mul (-κ)
    have hfun : (fun y ↦ Jfield (t, y) + τE * partialT Jfield (t, y)) =
        fun y ↦ -κ * partialX Tfield (t, y) :=
      funext fun y ↦ hmcv t y
    rw [hfun] at h1
    exact h1.unique h2
  have hcomm : partialT (partialX Jfield) (t, x) = partialX (partialT Jfield) (t, x) :=
    partialT_partialX_eq_partialX_partialT hJ (t, x)
  have he : cᵥ * partialT Tfield (t, x) + partialX Jfield (t, x) = 0 := henergy t x
  have h1 : partialX (partialT Jfield) (t, x) =
      -cᵥ * partialT (partialT Tfield) (t, x) := by linarith
  have h2 : partialX Jfield (t, x) = -cᵥ * partialT Tfield (t, x) := by linarith
  rw [h2, h1] at hmcv_x
  rw [div_mul_eq_mul_div, eq_div_iff hcᵥ]
  linarith

/-- Quasi-equilibrium parabolic limit ($\tau_E = 0$): the telegrapher PDE reduces to Fourier's
diffusion equation $\partial_t T(t, x) = (\kappa / c_v)\,\partial_x^2 T(t, x)$. -/
theorem telegrapher_pde_zero_shift {Tfield Jfield : ℝ × ℝ → ℝ}
    (hT : ContDiff ℝ 2 Tfield) (hJ : ContDiff ℝ 2 Jfield)
    {cᵥ κ : ℝ} (hcᵥ : cᵥ ≠ 0)
    (henergy : ∀ t x, cᵥ * partialT Tfield (t, x) + partialX Jfield (t, x) = 0)
    (hmcv : ∀ t x, Jfield (t, x) + 0 * partialT Jfield (t, x) = -κ * partialX Tfield (t, x))
    (t x : ℝ) :
    partialT Tfield (t, x) = (κ / cᵥ) * partialX (partialX Tfield) (t, x) := by
  have h := telegrapher_pde_of_contDiff hT hJ hcᵥ henergy hmcv t x
  simpa using h

/-- Thermal wave propagation speed $u = \sqrt{\kappa / (c_v \tau_E)}$ (`submit-arxiv.tex:250`). -/
noncomputable def thermalWaveSpeed (κ cᵥ τE : ℝ) : ℝ :=
  Real.sqrt (κ / (cᵥ * τE))

theorem thermalWaveSpeed_def (κ cᵥ τE : ℝ) :
    thermalWaveSpeed κ cᵥ τE = Real.sqrt (κ / (cᵥ * τE)) :=
  rfl

/-- **Shift-time formula** (Eq. (16)): for $\kappa > 0$, $c_v > 0$, and $\tau_E > 0$, the
relaxation shift time satisfies $\tau_E = \kappa / (c_v u^2)$ where $u = \sqrt{\kappa/(c_v\tau_E)}$
is the thermal propagation speed. -/
theorem shiftTime_eq_conductivity_div_speed_sq {κ cᵥ τE : ℝ}
    (hκ : 0 < κ) (hcᵥ : 0 < cᵥ) (hτE : 0 < τE) :
    τE = κ / (cᵥ * thermalWaveSpeed κ cᵥ τE ^ 2) := by
  rw [thermalWaveSpeed_def]
  have hpos : 0 ≤ κ / (cᵥ * τE) := div_nonneg hκ.le (mul_pos hcᵥ hτE).le
  rw [Real.sq_sqrt hpos]
  field_simp

/-- Explicit damped thermal wave solution $T(t, x) = \exp(-t/2)\cos x$,
$J(t, x) = 2\exp(-t/2)\sin x$ solving the coupled energy-conservation and MCV system (and hence the
telegrapher PDE) with $c_v = 4, \kappa = 1, \tau_E = 1$. -/
theorem exists_telegrapher_wave_solution :
    ∃ (Tfield Jfield : ℝ × ℝ → ℝ) (cᵥ κ τE : ℝ),
      ContDiff ℝ 2 Tfield ∧ ContDiff ℝ 2 Jfield ∧
      0 < cᵥ ∧ 0 < κ ∧ 0 < τE ∧
      (∀ t x, cᵥ * partialT Tfield (t, x) + partialX Jfield (t, x) = 0) ∧
      (∀ t x, Jfield (t, x) + τE * partialT Jfield (t, x) = -κ * partialX Tfield (t, x)) ∧
      (∀ t x, τE * partialT (partialT Tfield) (t, x) + partialT Tfield (t, x) =
        (κ / cᵥ) * partialX (partialX Tfield) (t, x)) := by
  let Tfield : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-p.1 / 2) * Real.cos p.2
  let Jfield : ℝ × ℝ → ℝ := fun p ↦ 2 * Real.exp (-p.1 / 2) * Real.sin p.2
  have hT_smooth : ContDiff ℝ 2 Tfield :=
    ((contDiff_fst.neg.div_const 2).exp).mul contDiff_snd.cos
  have hJ_smooth : ContDiff ℝ 2 Jfield :=
    (contDiff_const.mul ((contDiff_fst.neg.div_const 2).exp)).mul contDiff_snd.sin
  have hT_dt : ∀ t x, partialT Tfield (t, x) = -(1 / 2 : ℝ) * Real.exp (-t / 2) * Real.cos x := by
    intro t x
    have h1 : HasDerivAt (fun s ↦ Real.exp (-s / 2) * Real.cos x)
        (Real.exp (-t / 2) * (-1 / 2 : ℝ) * Real.cos x) t := by
      have hexp : HasDerivAt (fun s ↦ Real.exp (-s / 2)) (Real.exp (-t / 2) * (-1 / 2 : ℝ)) t :=
        (by simpa [div_eq_mul_inv] using (hasDerivAt_id t).neg.div_const (2 : ℝ) :
          HasDerivAt (fun s ↦ -s / 2) (-1 / 2 : ℝ) t).exp
      exact hexp.mul_const (Real.cos x)
    have h2 := hasDerivAt_sliceT ((ContDiff.differentiable hT_smooth (by norm_num)) (t, x))
    rw [h2.unique h1]
    ring
  have hT_dx : ∀ t x, partialX Tfield (t, x) = -Real.exp (-t / 2) * Real.sin x := by
    intro t x
    have h1 : HasDerivAt (fun y ↦ Real.exp (-t / 2) * Real.cos y)
        (Real.exp (-t / 2) * (-Real.sin x)) x :=
      (Real.hasDerivAt_cos x).const_mul (Real.exp (-t / 2))
    have h2 := hasDerivAt_sliceX ((ContDiff.differentiable hT_smooth (by norm_num)) (t, x))
    rw [h2.unique h1]
    ring
  have hJ_dt : ∀ t x, partialT Jfield (t, x) = -Real.exp (-t / 2) * Real.sin x := by
    intro t x
    have h1 : HasDerivAt (fun s ↦ 2 * Real.exp (-s / 2) * Real.sin x)
        (2 * (Real.exp (-t / 2) * (-1 / 2 : ℝ)) * Real.sin x) t := by
      have hexp : HasDerivAt (fun s ↦ Real.exp (-s / 2)) (Real.exp (-t / 2) * (-1 / 2 : ℝ)) t :=
        (by simpa [div_eq_mul_inv] using (hasDerivAt_id t).neg.div_const (2 : ℝ) :
          HasDerivAt (fun s ↦ -s / 2) (-1 / 2 : ℝ) t).exp
      exact (hexp.const_mul (2 : ℝ)).mul_const (Real.sin x)
    have h2 := hasDerivAt_sliceT ((ContDiff.differentiable hJ_smooth (by norm_num)) (t, x))
    rw [h2.unique h1]
    ring
  have hJ_dx : ∀ t x, partialX Jfield (t, x) = 2 * Real.exp (-t / 2) * Real.cos x := by
    intro t x
    have h1 : HasDerivAt (fun y ↦ 2 * Real.exp (-t / 2) * Real.sin y)
        (2 * Real.exp (-t / 2) * Real.cos x) x :=
      (Real.hasDerivAt_sin x).const_mul (2 * Real.exp (-t / 2))
    have h2 := hasDerivAt_sliceX ((ContDiff.differentiable hJ_smooth (by norm_num)) (t, x))
    exact h2.unique h1
  have henergy : ∀ t x, (4 : ℝ) * partialT Tfield (t, x) + partialX Jfield (t, x) = 0 := by
    intro t x
    rw [hT_dt, hJ_dx]
    ring
  have hmcv : ∀ t x,
      Jfield (t, x) + (1 : ℝ) * partialT Jfield (t, x) = -(1 : ℝ) * partialX Tfield (t, x) := by
    intro t x
    dsimp only [Jfield]
    rw [hJ_dt, hT_dx]
    ring
  refine ⟨Tfield, Jfield, 4, 1, 1, hT_smooth, hJ_smooth,
    by norm_num, zero_lt_one, zero_lt_one, henergy, hmcv, fun t x ↦ ?_⟩
  exact telegrapher_pde_of_contDiff hT_smooth hJ_smooth (by norm_num) henergy hmcv t x

/-! ### Non-Equilibrium Work and Internal vs. External Pressure -/

/-- Mechanical work differential performed by the environment on the system (Eq. (17)):
$\mathrm{d}A = -p\,\mathrm{d}V$. -/
def mechanicalWorkIncrement (p dV : ℝ) : ℝ :=
  -p * dV

theorem mechanicalWorkIncrement_def (p dV : ℝ) :
    mechanicalWorkIncrement p dV = -p * dV :=
  rfl

/-- Counterexample showing that substituting adiabatic compressibility
$\beta_S = -V^{-1}(\partial p/\partial V)|_S = 1/(\rho_m c^2)$ into Eq. (9) yields
$(P - p)/V = -\tau_E (\dot{V}/(\rho_m c^2))$ rather than the inverted ratio
$(P - p)/(\rho_m c^2) = -\tau_E (\dot{V}/V)$ printed in Eq. (18) (`submit-arxiv.tex:274`). -/
theorem counterexample_eq28_compressibility_inversion :
    ∃ (μ : Measure Unit) (π dπV : Unit → ℝ) (τE dV V ρm c : ℝ),
      V ≠ 0 ∧ ρm ≠ 0 ∧ c ≠ 0 ∧
      -V⁻¹ * (∫ γ, dπV γ ∂μ) = (ρm * c ^ 2)⁻¹ ∧
      (internalPressure μ π dπV τE dV - meanPressure μ π) / (ρm * c ^ 2) ≠
        -τE * (dV / V) := by
  refine ⟨Measure.count, fun _ ↦ 1, fun _ ↦ -2, 1, 1, 2, 1, 1,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · simp
  · simp [internalPressure_def, meanPressure_def]
    norm_num

/-- **Specific pressure difference relation** (amended Eq. (18),
`submit-arxiv.tex:273-277`): expressed directly in terms of `meanPressure` $p$ and
`internalPressure` $P$ from Eq. (9), substituting
$\beta_S = -V^{-1}\langle \partial\pi/\partial V \rangle_\mu = 1/(\rho_m c^2)$ yields
$(P - p)/V = -\tau_E (\dot{V} / (\rho_m c^2))$. -/
theorem internalPressure_sub_meanPressure_div_volume {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (π dπV : X → ℝ) {τE dV V ρm c : ℝ}
    (hV : V ≠ 0) (hρ : ρm ≠ 0) (hc : c ≠ 0)
    (hcomp : -V⁻¹ * (∫ γ, dπV γ ∂μ) = (ρm * c ^ 2)⁻¹) :
    (internalPressure μ π dπV τE dV - meanPressure μ π) / V =
      -τE * (dV / (ρm * c ^ 2)) := by
  have hdpi : ∫ γ, dπV γ ∂μ = -V / (ρm * c ^ 2) := by
    have h1 : ∫ γ, dπV γ ∂μ = -V * (-V⁻¹ * (∫ γ, dπV γ ∂μ)) := by
      field_simp
    rw [h1, hcomp]
    field_simp
  rw [internalPressure_def, hdpi]
  field_simp
  ring

/-- **Adiabatic non-equilibrium work differential** (Eq. (19), `submit-arxiv.tex:281`):
derived directly from `nonEq_gibbs_relation` (Eq. (10)) and $\mathrm{d}A = -p\,\mathrm{d}V$
(Eq. (17)) in an adiabatic constant-particle process ($\mathrm{d}S = 0$,
$\mathrm{d}\langle N \rangle = 0$, $\mathrm{d}\dot{\langle N \rangle} = 0$), yielding
$\mathrm{d}A|_S = \mathrm{d}\langle E \rangle + (P - p)\,\mathrm{d}V +
\tau_E(\mathrm{d}\dot{\langle E \rangle} + p\,\mathrm{d}\dot{V})$. -/
theorem adiabatic_nonEq_work_of_gibbs
    {T S μ τE τN meanN meanDE meanDN P p dT dS dμ dτE dτN dMeanE dMeanN dMeanDE dMeanDN
      dV ddV dΩ : ℝ}
    (hΩ_diff : dΩ = -(T * dS + S * dT) + dMeanE - (μ * dMeanN + meanN * dμ) +
      (τE * dMeanDE + meanDE * dτE) - (μ * τN * dMeanDN + meanDN * (μ * dτN + τN * dμ)))
    (hΩ_10 : dΩ = -S * dT - meanN * dμ - P * dV - p * τE * ddV -
      meanDN * (μ * dτN + τN * dμ) + meanDE * dτE)
    (hdS : dS = 0) (hdN : dMeanN = 0) (hddN : dMeanDN = 0) :
    mechanicalWorkIncrement p dV = dMeanE + (P - p) * dV + τE * (dMeanDE + p * ddV) := by
  have hgibbs := nonEq_gibbs_relation hΩ_diff hΩ_10
  rw [hdS, hdN, hddN] at hgibbs
  rw [mechanicalWorkIncrement_def]
  linarith

/-- Quasi-equilibrium adiabatic energy conservation ($\tau_E = 0$, $P = p$): external
mechanical work converts entirely into internal energy change,
$\mathrm{d}A_{\mathrm{eq}} = \mathrm{d}\langle E \rangle$. -/
theorem adiabatic_quasiEq_work_of_gibbs
    {T S μ τN meanN meanDE meanDN p dT dS dμ dτE dτN dMeanE dMeanN dMeanDE dMeanDN
      dV ddV dΩ : ℝ}
    (hΩ_diff : dΩ = -(T * dS + S * dT) + dMeanE - (μ * dMeanN + meanN * dμ) +
      (0 * dMeanDE + meanDE * dτE) - (μ * τN * dMeanDN + meanDN * (μ * dτN + τN * dμ)))
    (hΩ_10 : dΩ = -S * dT - meanN * dμ - p * dV - p * 0 * ddV -
      meanDN * (μ * dτN + τN * dμ) + meanDE * dτE)
    (hdS : dS = 0) (hdN : dMeanN = 0) (hddN : dMeanDN = 0) :
    mechanicalWorkIncrement p dV = dMeanE := by
  have h := adiabatic_nonEq_work_of_gibbs (τE := 0) (P := p) hΩ_diff hΩ_10 hdS hdN hddN
  simpa using h

end Papers.arxiv_2502_11530

end
