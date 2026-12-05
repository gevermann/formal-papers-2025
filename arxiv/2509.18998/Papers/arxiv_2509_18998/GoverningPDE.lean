module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Schenk, Jacobo Ayensa Jiménez,
   and Ignacio Romero, "Bayesian Calibration and Model Assessment of Cell Migration Dynamics with
   Surrogate Model Integration", arXiv:2509.18998 (v1), https://arxiv.org/abs/2509.18998v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FisherKPP.TravelingWave
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_18998.ModelCorrections

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Governing Glioblastoma PDE System, Fisher–KPP Speed, and Anoxic Solutions

Formalizes the governing nonlinear reaction–diffusion–chemotaxis PDE system, initial/boundary
conditions, physical parameters, Table 1 configurations, population balance, Fisher–KPP wave speed
theory, and an explicit smooth anoxic Robin IBVP solution family from Sections 2.1, 2.2, 2.4,
and 4.2 of `arXiv:2509.18998v1`.

## Main declarations

* `Papers.arxiv_2509_18998.GbmPdeParams`, `Papers.arxiv_2509_18998.GbmPdeParams.IsPhysical`,
  `Papers.arxiv_2509_18998.GbmPdeParams.IsStrictlyOxygenated`,
  `Papers.arxiv_2509_18998.CalibrationTheta`,
  `Papers.arxiv_2509_18998.CalibrationTheta.IsPositive`,
  `Papers.arxiv_2509_18998.CalibrationTheta.equivLp`,
  `Papers.arxiv_2509_18998.GbmPdeParams.withTheta`, `Papers.arxiv_2509_18998.litDO2`,
  `Papers.arxiv_2509_18998.litKm`, `Papers.arxiv_2509_18998.chamberLengthCm`,
  `Papers.arxiv_2509_18998.refCalibrationTheta`, `Papers.arxiv_2509_18998.biMapTheta`,
  `Papers.arxiv_2509_18998.bcdMapTheta`,
  `Papers.arxiv_2509_18998.table1_parameter_comparisons`.
* `Papers.arxiv_2509_18998.liveCellFlux`, `Papers.arxiv_2509_18998.liveCellReaction`,
  `Papers.arxiv_2509_18998.deadCellSource`, `Papers.arxiv_2509_18998.oxygenPdeRhs`,
  `Papers.arxiv_2509_18998.SolvesGbmPdeSystem`, `Papers.arxiv_2509_18998.ObeysGbmInitialCond`,
  `Papers.arxiv_2509_18998.ObeysGbmBoundaryCond`,
  `Papers.arxiv_2509_18998.parametricForwardProfile`.
* `Papers.arxiv_2509_18998.dead_cell_rate_nonneg`, `Papers.arxiv_2509_18998.dead_cell_rate_pos`,
  `Papers.arxiv_2509_18998.monotoneOn_dead_cell_density`,
  `Papers.arxiv_2509_18998.dead_cell_accumulation_eq`,
  `Papers.arxiv_2509_18998.chamber_cell_balance`,
  `Papers.arxiv_2509_18998.boundary_extravasation_nonpos`,
  `Papers.arxiv_2509_18998.boundary_extravasation_neg`.
* `Papers.arxiv_2509_18998.minimalFisherSpeed`, `Papers.arxiv_2509_18998.printedFisherSpeed`,
  `Papers.arxiv_2509_18998.fisherDiffusionFromSpeed`,
  `Papers.arxiv_2509_18998.IsDimensionalFisherFront`,
  `Papers.arxiv_2509_18998.isDimensionalFisherFront_solves_pde`,
  `Papers.arxiv_2509_18998.isDimensionalFisherFront_iff_isTravelingFront`,
  `Papers.arxiv_2509_18998.exists_isDimensionalFisherFront_minimalSpeed`,
  `Papers.arxiv_2509_18998.minimalFisherSpeed_le_of_isDimensionalFisherFront`,
  `Papers.arxiv_2509_18998.not_exists_isDimensionalFisherFront_printedSpeed`,
  `Papers.arxiv_2509_18998.not_exists_isDimensionalFisherFront_printedSpeed_unit`,
  `Papers.arxiv_2509_18998.printedFisherSpeed_ne_minimalFisherSpeed`,
  `Papers.arxiv_2509_18998.printedFisherSpeed_ne_minimalFisherSpeed_refTheta`.
* `Papers.arxiv_2509_18998.robinWaveNumber`, `Papers.arxiv_2509_18998.robinWaveNumber_spec`,
  `Papers.arxiv_2509_18998.anoxicRobinLive`, `Papers.arxiv_2509_18998.anoxicRobinDead`,
  `Papers.arxiv_2509_18998.anoxicRobinOxygen`,
  `Papers.arxiv_2509_18998.anoxicRobinSolution_joint_spec`,
  `Papers.arxiv_2509_18998.anoxicRobinSolution_table1_witnesses`.

## Source correspondence

* `ex_article.tex` (`arXiv:2509.18998v1`):
  * Section 2.1 (`\label{eq::governing}`, lines 209–215): `liveCellFlux`, `liveCellReaction`,
    `deadCellSource`, `oxygenPdeRhs`, `SolvesGbmPdeSystem`, `liveCellReaction_zero_dead`.
  * Section 2.2 (`\label{eq::initial}`, lines 240–262):
    `ObeysGbmInitialCond`, `ObeysGbmBoundaryCond`.
  * Section 2.4 (`\label{subs-param_model}`, lines 353–376) and Section 4.2
    (`\label{table:parameters}`, lines 601–605 & 738–754): `GbmPdeParams`, `CalibrationTheta`,
    `withTheta`, `litDO2`, `litKm`, `chamberLengthCm`, `refCalibrationTheta`, `biMapTheta`,
    `bcdMapTheta`, `table1_parameter_comparisons`, `parametricForwardProfile`,
    `minimalFisherSpeed`, `printedFisherSpeed`, `fisherDiffusionFromSpeed`,
    `IsDimensionalFisherFront`, `exists_isDimensionalFisherFront_minimalSpeed`,
    `minimalFisherSpeed_le_of_isDimensionalFisherFront`.

## Formalization Notes

Section 2.4 (`ex_article.tex`, line 362, `arXiv:2509.18998v1`) prints
Fisher's wave velocity as $V = 2\sqrt{D_n \tau_n}$ (`printedFisherSpeed`). By dimensional analysis
and exact scaling of $\frac{1}{\tau_n}(1 - u / c_{\mathrm{sat}})u$, the minimal traveling-front
speed is $V_* = 2\sqrt{D_n / \tau_n}$ (`minimalFisherSpeed`), differing from
`printedFisherSpeed` for all $\tau_n \ne 1$ (`printedFisherSpeed_ne_minimalFisherSpeed`,
`printedFisherSpeed_ne_minimalFisherSpeed_refTheta`) and admitting no traveling front when
$0 < \tau_n < 1$ (`not_exists_isDimensionalFisherFront_printedSpeed`,
`not_exists_isDimensionalFisherFront_printedSpeed_unit`). Eq. (2.1a) writes $F_{\mathrm{gr}}(u)$
for Eq. (2.4a)'s $F_{\mathrm{gr}}(u, v)$ (`liveCellReaction_zero_dead`), and Table 1 writes $J$ for
$j$ of `\label{eq::boundary}`.
-/

@[expose] public section

namespace Papers.arxiv_2509_18998

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Parameters, Calibration Vector $\boldsymbol{\theta}$, and Table 1 Configurations -/

section Parameters

/-- Physical and domain parameter vector of the 1D microfluidic glioblastoma IBVP from Sections
2.1, 2.2, and 2.4 of `arXiv:2509.18998v1`. -/
@[ext]
structure GbmPdeParams where
  /-- Non-oxygen-mediated random cell motility (pedesis) diffusivity $D_n$. -/
  dN : ℝ
  /-- Oxygen diffusion coefficient $D_{O_2}$. -/
  dO2 : ℝ
  /-- Chemotaxis sensitivity coefficient $\chi$. -/
  chi : ℝ
  /-- Characteristic cell proliferation timescale $\tau_n$. -/
  tauN : ℝ
  /-- Characteristic cell death timescale $\tau_d$. -/
  tauD : ℝ
  /-- Oxygen consumption rate $\alpha$. -/
  alpha : ℝ
  /-- Cell crowding carrying capacity $c_{\mathrm{sat}}$. -/
  cSat : ℝ
  /-- Hypoxia go-or-grow switching threshold $h_1$. -/
  h1 : ℝ
  /-- Anoxia cell-death threshold $h_2$. -/
  h2 : ℝ
  /-- Anoxia sensitivity scale $\Delta h_2$. -/
  deltaH2 : ℝ
  /-- Michaelis–Menten half-saturation constant $k_{\mathrm{m}}$. -/
  km : ℝ
  /-- Lateral-channel Robin boundary permeability parameter $j$. -/
  j : ℝ
  /-- Ambient lateral-channel and initial homogeneous oxygen concentration $w_0$. -/
  w0 : ℝ
  /-- Spatial length $L$ of the central microfluidic chamber $[0, L]$. -/
  L : ℝ

/-- Four-component calibrated parameter vector $\boldsymbol{\theta} = (\tau_n, \chi, b, j)$ from
Section 2.4 of `arXiv:2509.18998v1`, where $b = 1 / h_1$. -/
@[ext]
structure CalibrationTheta where
  /-- Proliferation timescale $\tau_n$ ($\mathrm{s}$). -/
  tauN : ℝ
  /-- Chemotaxis coefficient $\chi$ ($\mathrm{cm^2 \cdot mmHg^{-1} \cdot s^{-1}}$). -/
  chi : ℝ
  /-- Inverse hypoxic threshold $b = 1 / h_1$ ($\mathrm{mmHg}^{-1}$). -/
  b : ℝ
  /-- Boundary permeability constant $j$ ($\mathrm{s \cdot cm^{-1}}$). -/
  j : ℝ

namespace CalibrationTheta

/-- Componentwise strict positivity predicate for a calibrated vector $\boldsymbol{\theta}$. -/
def IsPositive (θ : CalibrationTheta) : Prop :=
  0 < θ.tauN ∧ 0 < θ.chi ∧ 0 < θ.b ∧ 0 < θ.j

theorem isPositive_def (θ : CalibrationTheta) :
    θ.IsPositive = (0 < θ.tauN ∧ 0 < θ.chi ∧ 0 < θ.b ∧ 0 < θ.j) := rfl

@[simp, grind =]
theorem isPositive_iff {θ : CalibrationTheta} :
    θ.IsPositive ↔ 0 < θ.tauN ∧ 0 < θ.chi ∧ 0 < θ.b ∧ 0 < θ.j := Iff.rfl

/-- Canonical bijection identifying `CalibrationTheta` with `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def equivLp : CalibrationTheta ≃ EuclideanSpace ℝ (Fin 4) where
  toFun θ := WithLp.toLp 2 ![θ.tauN, θ.chi, θ.b, θ.j]
  invFun x := ⟨x 0, x 1, x 2, x 3⟩
  left_inv θ := by ext <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl

theorem equivLp_def (θ : CalibrationTheta) :
    θ.equivLp = WithLp.toLp 2 ![θ.tauN, θ.chi, θ.b, θ.j] := rfl

@[simp, grind =] theorem equivLp_apply (θ : CalibrationTheta) (i : Fin 4) :
    θ.equivLp i = ![θ.tauN, θ.chi, θ.b, θ.j] i := rfl

@[simp, grind =] theorem equivLp_symm_apply (x : EuclideanSpace ℝ (Fin 4)) :
    equivLp.symm x = ⟨x 0, x 1, x 2, x 3⟩ := rfl

end CalibrationTheta

namespace GbmPdeParams

/-- Physical admissibility of `GbmPdeParams`: all 11 PDE parameters, $j$, and $L$ are strictly
positive, while ambient oxygen satisfies $0 \le w_0$ (allowing oxygenated $w_0 > 0$ and anoxic
$w_0 = 0$ regimes). -/
def IsPhysical (p : GbmPdeParams) : Prop :=
  0 < p.dN ∧ 0 < p.dO2 ∧ 0 < p.chi ∧ 0 < p.tauN ∧ 0 < p.tauD ∧ 0 < p.alpha ∧
    0 < p.cSat ∧ 0 < p.h1 ∧ 0 < p.h2 ∧ 0 < p.deltaH2 ∧ 0 < p.km ∧
    0 < p.j ∧ 0 ≤ p.w0 ∧ 0 < p.L

theorem isPhysical_def (p : GbmPdeParams) :
    p.IsPhysical = (0 < p.dN ∧ 0 < p.dO2 ∧ 0 < p.chi ∧ 0 < p.tauN ∧ 0 < p.tauD ∧ 0 < p.alpha ∧
      0 < p.cSat ∧ 0 < p.h1 ∧ 0 < p.h2 ∧ 0 < p.deltaH2 ∧ 0 < p.km ∧
      0 < p.j ∧ 0 ≤ p.w0 ∧ 0 < p.L) := rfl

@[simp, grind =]
theorem isPhysical_iff {p : GbmPdeParams} :
    p.IsPhysical ↔ 0 < p.dN ∧ 0 < p.dO2 ∧ 0 < p.chi ∧ 0 < p.tauN ∧ 0 < p.tauD ∧ 0 < p.alpha ∧
      0 < p.cSat ∧ 0 < p.h1 ∧ 0 < p.h2 ∧ 0 < p.deltaH2 ∧ 0 < p.km ∧
      0 < p.j ∧ 0 ≤ p.w0 ∧ 0 < p.L := Iff.rfl

namespace IsPhysical
theorem dN_pos {p : GbmPdeParams} (hp : p.IsPhysical) : 0 < p.dN := hp.1
theorem dO2_pos {p : GbmPdeParams} (hp : p.IsPhysical) : 0 < p.dO2 := hp.2.1
theorem chi_pos {p : GbmPdeParams} (hp : p.IsPhysical) : 0 < p.chi := hp.2.2.1
theorem tauN_pos {p : GbmPdeParams} (hp : p.IsPhysical) : 0 < p.tauN := hp.2.2.2.1
theorem tauD_pos {p : GbmPdeParams} (hp : p.IsPhysical) : 0 < p.tauD := hp.2.2.2.2.1
theorem alpha_pos {p : GbmPdeParams} (hp : p.IsPhysical) : 0 < p.alpha := hp.2.2.2.2.2.1
theorem cSat_pos {p : GbmPdeParams} (hp : p.IsPhysical) : 0 < p.cSat := hp.2.2.2.2.2.2.1
theorem h1_pos {p : GbmPdeParams} (hp : p.IsPhysical) : 0 < p.h1 := hp.2.2.2.2.2.2.2.1
theorem h2_pos {p : GbmPdeParams} (hp : p.IsPhysical) : 0 < p.h2 := hp.2.2.2.2.2.2.2.2.1
theorem deltaH2_pos {p : GbmPdeParams} (hp : p.IsPhysical) : 0 < p.deltaH2 :=
  hp.2.2.2.2.2.2.2.2.2.1
theorem km_pos {p : GbmPdeParams} (hp : p.IsPhysical) : 0 < p.km := hp.2.2.2.2.2.2.2.2.2.2.1
theorem j_pos {p : GbmPdeParams} (hp : p.IsPhysical) : 0 < p.j := hp.2.2.2.2.2.2.2.2.2.2.2.1
theorem w0_nonneg {p : GbmPdeParams} (hp : p.IsPhysical) : 0 ≤ p.w0 :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem L_pos {p : GbmPdeParams} (hp : p.IsPhysical) : 0 < p.L := hp.2.2.2.2.2.2.2.2.2.2.2.2.2
end IsPhysical

/-- Strictly oxygenated physical admissibility requiring positive ambient oxygen $w_0 > 0$. -/
def IsStrictlyOxygenated (p : GbmPdeParams) : Prop := p.IsPhysical ∧ 0 < p.w0

theorem isStrictlyOxygenated_def (p : GbmPdeParams) :
    p.IsStrictlyOxygenated = (p.IsPhysical ∧ 0 < p.w0) := rfl

@[simp, grind =] theorem isStrictlyOxygenated_iff {p : GbmPdeParams} :
    p.IsStrictlyOxygenated ↔ p.IsPhysical ∧ 0 < p.w0 := Iff.rfl

/-- Every strictly oxygenated parameter configuration is physically admissible. -/
theorem IsStrictlyOxygenated.isPhysical {p : GbmPdeParams} (hp : p.IsStrictlyOxygenated) :
    p.IsPhysical := hp.1

/-- Update `p : GbmPdeParams` with $\boldsymbol{\theta} = (\tau_n, \chi, b, j)$, setting
$h_1 = 1 / b$. -/
noncomputable def withTheta (p : GbmPdeParams) (θ : CalibrationTheta) : GbmPdeParams :=
  { p with tauN := θ.tauN, chi := θ.chi, h1 := 1 / θ.b, j := θ.j }

theorem withTheta_def (p : GbmPdeParams) (θ : CalibrationTheta) :
    p.withTheta θ = { p with tauN := θ.tauN, chi := θ.chi, h1 := 1 / θ.b, j := θ.j } := rfl

@[simp, grind =] theorem withTheta_dN (p : GbmPdeParams) (θ : CalibrationTheta) :
    (p.withTheta θ).dN = p.dN := rfl
@[simp, grind =] theorem withTheta_dO2 (p : GbmPdeParams) (θ : CalibrationTheta) :
    (p.withTheta θ).dO2 = p.dO2 := rfl
@[simp, grind =] theorem withTheta_chi (p : GbmPdeParams) (θ : CalibrationTheta) :
    (p.withTheta θ).chi = θ.chi := rfl
@[simp, grind =] theorem withTheta_tauN (p : GbmPdeParams) (θ : CalibrationTheta) :
    (p.withTheta θ).tauN = θ.tauN := rfl
@[simp, grind =] theorem withTheta_tauD (p : GbmPdeParams) (θ : CalibrationTheta) :
    (p.withTheta θ).tauD = p.tauD := rfl
@[simp, grind =] theorem withTheta_alpha (p : GbmPdeParams) (θ : CalibrationTheta) :
    (p.withTheta θ).alpha = p.alpha := rfl
@[simp, grind =] theorem withTheta_cSat (p : GbmPdeParams) (θ : CalibrationTheta) :
    (p.withTheta θ).cSat = p.cSat := rfl
@[simp, grind =] theorem withTheta_h1 (p : GbmPdeParams) (θ : CalibrationTheta) :
    (p.withTheta θ).h1 = 1 / θ.b := rfl
@[simp, grind =] theorem withTheta_h2 (p : GbmPdeParams) (θ : CalibrationTheta) :
    (p.withTheta θ).h2 = p.h2 := rfl
@[simp, grind =] theorem withTheta_deltaH2 (p : GbmPdeParams) (θ : CalibrationTheta) :
    (p.withTheta θ).deltaH2 = p.deltaH2 := rfl
@[simp, grind =] theorem withTheta_km (p : GbmPdeParams) (θ : CalibrationTheta) :
    (p.withTheta θ).km = p.km := rfl
@[simp, grind =] theorem withTheta_j (p : GbmPdeParams) (θ : CalibrationTheta) :
    (p.withTheta θ).j = θ.j := rfl
@[simp, grind =] theorem withTheta_w0 (p : GbmPdeParams) (θ : CalibrationTheta) :
    (p.withTheta θ).w0 = p.w0 := rfl
@[simp, grind =] theorem withTheta_L (p : GbmPdeParams) (θ : CalibrationTheta) :
    (p.withTheta θ).L = p.L := rfl

/-- Updating a physical configuration with a positive `θ` preserves `IsPhysical`. -/
theorem withTheta_isPhysical {p : GbmPdeParams} {θ : CalibrationTheta}
    (hp : p.IsPhysical) (hθ : θ.IsPositive) : (p.withTheta θ).IsPhysical :=
  ⟨hp.dN_pos, hp.dO2_pos, hθ.2.1, hθ.1, hp.tauD_pos, hp.alpha_pos, hp.cSat_pos,
    one_div_pos.mpr hθ.2.2.1, hp.h2_pos, hp.deltaH2_pos, hp.km_pos, hθ.2.2.2, hp.w0_nonneg,
    hp.L_pos⟩

/-- Updating a strictly oxygenated configuration with a positive `θ` preserves
`IsStrictlyOxygenated`. -/
theorem withTheta_isStrictlyOxygenated {p : GbmPdeParams} {θ : CalibrationTheta}
    (hp : p.IsStrictlyOxygenated) (hθ : θ.IsPositive) : (p.withTheta θ).IsStrictlyOxygenated :=
  ⟨withTheta_isPhysical hp.isPhysical hθ, hp.2⟩

end GbmPdeParams

/-- Literature oxygen diffusivity $D_{O_2} = 1 \times 10^{-5}\,\mathrm{cm^2 \cdot s^{-1}}$. -/
def litDO2 : ℝ := 1e-5

/-- Literature Michaelis–Menten constant $k_{\mathrm{m}} = 2.5\,\mathrm{mmHg}$. -/
def litKm : ℝ := 2.5

/-- Microfluidic chamber length $L = 2\,\mathrm{cm}$ from Section 4.2. -/
def chamberLengthCm : ℝ := 2

/-- Reference literature parameter vector from Table 1. -/
def refCalibrationTheta : CalibrationTheta := ⟨7.5e5, 7.5e-9, 0.14, 1e6⟩

/-- Bayesian Inference (BI) MAP parameter estimate from Table 1. -/
def biMapTheta : CalibrationTheta := ⟨6.5e5, 20e-9, 0.14, 2.1e6⟩

/-- Bayesian Calibration with Discrepancy (BCD) MAP estimate from Table 1. -/
def bcdMapTheta : CalibrationTheta := ⟨6.1e5, 5.8e-9, 0.16, 0.6e6⟩

/-- Strict positivity of the Table 1 reference configuration `refCalibrationTheta`. -/
theorem refCalibrationTheta_isPositive : refCalibrationTheta.IsPositive := by
  rw [CalibrationTheta.isPositive_iff]; dsimp only [refCalibrationTheta]; norm_num

/-- Strict positivity of the Table 1 BI MAP configuration `biMapTheta`. -/
theorem biMapTheta_isPositive : biMapTheta.IsPositive := by
  rw [CalibrationTheta.isPositive_iff]; dsimp only [biMapTheta]; norm_num

/-- Strict positivity of the Table 1 BCD MAP configuration `bcdMapTheta`. -/
theorem bcdMapTheta_isPositive : bcdMapTheta.IsPositive := by
  rw [CalibrationTheta.isPositive_iff]; dsimp only [bcdMapTheta]; norm_num

/-- Quantitative Table 1 parameter ordering from Section 4.2: BI
overestimates $\chi$ and $j$ relative to both the reference and BCD estimates, while BCD gives a
lower hypoxia threshold $h_1 = 1 / b$ than BI. -/
theorem table1_parameter_comparisons :
    bcdMapTheta.chi < refCalibrationTheta.chi ∧ refCalibrationTheta.chi < biMapTheta.chi ∧
      bcdMapTheta.j < refCalibrationTheta.j ∧ refCalibrationTheta.j < biMapTheta.j ∧
      1 / bcdMapTheta.b < 1 / biMapTheta.b := by
  dsimp only [bcdMapTheta, refCalibrationTheta, biMapTheta]; norm_num

/-- Nominal chamber parameter template anchored at `litDO2`, `litKm`, and `chamberLengthCm = 2`,
parameterized by ambient oxygen `w0` and calibrated vector `θ`. -/
noncomputable def nominalChamberParams (w0 : ℝ) (θ : CalibrationTheta) : GbmPdeParams :=
  ({ dN := 1e-6, dO2 := litDO2, chi := 1, tauN := 1, tauD := 1e5, alpha := 1e-6, cSat := 1,
     h1 := 1, h2 := 1, deltaH2 := 1, km := litKm, j := 1, w0 := w0,
     L := chamberLengthCm } : GbmPdeParams).withTheta θ

/-- Physical admissibility of `nominalChamberParams w0 θ` for `0 ≤ w0` and `θ.IsPositive`. -/
theorem nominalChamberParams_isPhysical {w0 : ℝ} (hw0 : 0 ≤ w0) {θ : CalibrationTheta}
    (hθ : θ.IsPositive) : (nominalChamberParams w0 θ).IsPhysical := by
  refine GbmPdeParams.withTheta_isPhysical ?_ hθ
  rw [GbmPdeParams.isPhysical_iff]; dsimp only [litDO2, litKm, chamberLengthCm]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hw0, by norm_num⟩

/-- Concrete strictly oxygenated witness instantiating `IsStrictlyOxygenated` on Table 1's
reference configuration `refCalibrationTheta` with ambient oxygen $w_0 = 1$. -/
theorem nominalChamberParams_one_isStrictlyOxygenated {θ : CalibrationTheta}
    (hθ : θ.IsPositive) : (nominalChamberParams 1 θ).IsStrictlyOxygenated :=
  ⟨nominalChamberParams_isPhysical zero_le_one hθ, by simp [nominalChamberParams]⟩

end Parameters

/-! ### 2. Governing Reaction–Diffusion–Chemotaxis PDEs, Initial and Boundary Conditions -/

section GoverningSystem

/-- Live-cell migration flux $f_u(x, t) = D_n \partial_x u(x, t) -
\chi F_{\mathrm{go}}(u(x, t)) \Pi_{\mathrm{go}}(w(x, t)) u(x, t) \partial_x w(x, t)$
from Eq. (2.1a) and Eq. (2.3c) of `arXiv:2509.18998v1`. -/
noncomputable def liveCellFlux (p : GbmPdeParams) (u w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  p.dN * deriv (fun x' ↦ u x' t) x -
    p.chi * goSatFactor p.cSat (u x t) * piecewiseGoSwitch p.h1 (w x t) * u x t *
      deriv (fun x' ↦ w x' t) x

theorem liveCellFlux_def (p : GbmPdeParams) (u w : ℝ → ℝ → ℝ) (x t : ℝ) :
    liveCellFlux p u w x t = p.dN * deriv (fun x' ↦ u x' t) x -
      p.chi * goSatFactor p.cSat (u x t) * piecewiseGoSwitch p.h1 (w x t) * u x t *
        deriv (fun x' ↦ w x' t) x := rfl

/-- Spatially constant oxygen eliminates chemotaxis, reducing `liveCellFlux` to Fickian
diffusion $D_n \partial_x u(x, t)$. -/
theorem liveCellFlux_eq_fickian_of_oxygen_const (p : GbmPdeParams) (u : ℝ → ℝ → ℝ)
    {w : ℝ → ℝ → ℝ} {w0 x t : ℝ} (hw : ∀ x', w x' t = w0) :
    liveCellFlux p u w x t = p.dN * deriv (fun x' ↦ u x' t) x := by
  have hconst : (fun x' ↦ w x' t) = fun _ ↦ w0 := funext hw
  rw [liveCellFlux_def, hconst, deriv_const', mul_zero, sub_zero]

/-- Above the hypoxia threshold ($w(x, t) > h_1$), $\Pi_{\mathrm{go}}(w(x, t)) = 0$ and
`liveCellFlux` reduces to pure Fickian diffusion $D_n \partial_x u(x, t)$. -/
theorem liveCellFlux_eq_fickian_of_gt_h1 (p : GbmPdeParams) (u w : ℝ → ℝ → ℝ) {x t : ℝ}
    (hw : p.h1 < w x t) :
    liveCellFlux p u w x t = p.dN * deriv (fun x' ↦ u x' t) x := by
  rw [liveCellFlux_def, piecewiseGoSwitch_of_gt hw, mul_zero, zero_mul, zero_mul, sub_zero]

/-- Live-cell reaction term $\frac{1}{\tau_n} F_{\mathrm{gr}}(u, v) \Pi_{\mathrm{gr}}(w) u -
\frac{1}{\tau_d} \Pi_{\mathrm{d}}(w) u$ from Eq. (2.1a). -/
noncomputable def liveCellReaction (p : GbmPdeParams) (uVal vVal wVal : ℝ) : ℝ :=
  (1 / p.tauN) * growthSatFactor p.cSat uVal vVal * piecewiseGrowSwitch p.h1 wVal * uVal -
    (1 / p.tauD) * anoxiaDeathMod p.h2 p.deltaH2 wVal * uVal

theorem liveCellReaction_def (p : GbmPdeParams) (uVal vVal wVal : ℝ) :
    liveCellReaction p uVal vVal wVal =
      (1 / p.tauN) * growthSatFactor p.cSat uVal vVal * piecewiseGrowSwitch p.h1 wVal * uVal -
        (1 / p.tauD) * anoxiaDeathMod p.h2 p.deltaH2 wVal * uVal := rfl

/-- At $v = 0$, $F_{\mathrm{gr}}(u, 0) = F_{\mathrm{go}}(u)$, reconciling Eq. (2.1a)'s shorthand
$F_{\mathrm{gr}}(u)$ with Section 2.3.1's $F_{\mathrm{gr}}(u, v)$. -/
theorem liveCellReaction_zero_dead (p : GbmPdeParams) (uVal wVal : ℝ) :
    liveCellReaction p uVal 0 wVal =
      (1 / p.tauN) * goSatFactor p.cSat uVal * piecewiseGrowSwitch p.h1 wVal * uVal -
        (1 / p.tauD) * anoxiaDeathMod p.h2 p.deltaH2 wVal * uVal := by
  rw [liveCellReaction_def, growthSatFactor_zero_right]

/-- Dead-cell source term $\frac{1}{\tau_d} \Pi_{\mathrm{d}}(w) u$ from Eq. (2.1b). -/
noncomputable def deadCellSource (p : GbmPdeParams) (uVal wVal : ℝ) : ℝ :=
  (1 / p.tauD) * anoxiaDeathMod p.h2 p.deltaH2 wVal * uVal

theorem deadCellSource_def (p : GbmPdeParams) (uVal wVal : ℝ) :
    deadCellSource p uVal wVal = (1 / p.tauD) * anoxiaDeathMod p.h2 p.deltaH2 wVal * uVal := rfl

/-- Nonnegativity of `deadCellSource` for $0 < \tau_d$, $0 < \Delta h_2$, and $0 \le u$. -/
theorem deadCellSource_nonneg {p : GbmPdeParams} (htauD : 0 < p.tauD) (hdelta : 0 < p.deltaH2)
    {uVal wVal : ℝ} (hu : 0 ≤ uVal) : 0 ≤ deadCellSource p uVal wVal := by
  rw [deadCellSource_def]
  exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr htauD.le) (anoxiaDeathMod_pos hdelta wVal).le) hu

/-- Strict positivity of `deadCellSource` for $0 < \tau_d$, $0 < \Delta h_2$, and $0 < u$. -/
theorem deadCellSource_pos {p : GbmPdeParams} (htauD : 0 < p.tauD) (hdelta : 0 < p.deltaH2)
    {uVal wVal : ℝ} (hu : 0 < uVal) : 0 < deadCellSource p uVal wVal := by
  rw [deadCellSource_def]
  exact mul_pos (mul_pos (one_div_pos.mpr htauD) (anoxiaDeathMod_pos hdelta wVal)) hu

/-- Oxygen PDE right-hand side
$\partial_x (D_{O_2} \partial_x w(x, t)) - \alpha \Pi_{\mathrm{c}}(w(x, t)) u(x, t)$
from Eq. (2.1c). -/
noncomputable def oxygenPdeRhs (p : GbmPdeParams) (u w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun x' ↦ p.dO2 * deriv (fun y ↦ w y t) x') x -
    p.alpha * michaelisMenten p.km (w x t) * u x t

theorem oxygenPdeRhs_def (p : GbmPdeParams) (u w : ℝ → ℝ → ℝ) (x t : ℝ) :
    oxygenPdeRhs p u w x t = deriv (fun x' ↦ p.dO2 * deriv (fun y ↦ w y t) x') x -
      p.alpha * michaelisMenten p.km (w x t) * u x t := rfl

/-- Under complete anoxia $w \equiv 0$ with $k_{\mathrm{m}} > 0$, `oxygenPdeRhs` vanishes. -/
theorem oxygenPdeRhs_eq_zero_of_anoxic (p : GbmPdeParams) (hkm : 0 < p.km) (u : ℝ → ℝ → ℝ)
    (x t : ℝ) : oxygenPdeRhs p u (fun _ _ ↦ 0) x t = 0 := by
  rw [oxygenPdeRhs_def, michaelisMenten_zero hkm]; simp [deriv_const']

/-- Classical solution predicate for `\label{eq::governing}` on $[0, L] \times [0, T]$: requires
pointwise differentiability in time of $u, v, w$ and in space of $u, w$, $f_u$, and
$D_{O_2} \partial_x w$, together with Eqs. (2.1a)–(2.1c). -/
def SolvesGbmPdeSystem (p : GbmPdeParams) (T : ℝ) (u v w : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T,
    DifferentiableAt ℝ (u x) t ∧ DifferentiableAt ℝ (v x) t ∧ DifferentiableAt ℝ (w x) t ∧
      DifferentiableAt ℝ (fun x' ↦ u x' t) x ∧ DifferentiableAt ℝ (fun x' ↦ w x' t) x ∧
      DifferentiableAt ℝ (fun x' ↦ liveCellFlux p u w x' t) x ∧
      DifferentiableAt ℝ (fun x' ↦ p.dO2 * deriv (fun y ↦ w y t) x') x ∧
      deriv (u x) t =
        deriv (fun x' ↦ liveCellFlux p u w x' t) x + liveCellReaction p (u x t) (v x t) (w x t) ∧
      deriv (v x) t = deadCellSource p (u x t) (w x t) ∧
      deriv (w x) t = oxygenPdeRhs p u w x t

theorem solvesGbmPdeSystem_def (p : GbmPdeParams) (T : ℝ) (u v w : ℝ → ℝ → ℝ) :
    SolvesGbmPdeSystem p T u v w = ∀ x ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T,
      DifferentiableAt ℝ (u x) t ∧ DifferentiableAt ℝ (v x) t ∧ DifferentiableAt ℝ (w x) t ∧
        DifferentiableAt ℝ (fun x' ↦ u x' t) x ∧ DifferentiableAt ℝ (fun x' ↦ w x' t) x ∧
        DifferentiableAt ℝ (fun x' ↦ liveCellFlux p u w x' t) x ∧
        DifferentiableAt ℝ (fun x' ↦ p.dO2 * deriv (fun y ↦ w y t) x') x ∧
        deriv (u x) t = deriv (fun x' ↦ liveCellFlux p u w x' t) x +
          liveCellReaction p (u x t) (v x t) (w x t) ∧
        deriv (v x) t = deadCellSource p (u x t) (w x t) ∧
        deriv (w x) t = oxygenPdeRhs p u w x t := rfl

@[simp, grind =] theorem solvesGbmPdeSystem_iff {p : GbmPdeParams} {T : ℝ} {u v w : ℝ → ℝ → ℝ} :
    SolvesGbmPdeSystem p T u v w ↔ ∀ x ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T,
      DifferentiableAt ℝ (u x) t ∧ DifferentiableAt ℝ (v x) t ∧ DifferentiableAt ℝ (w x) t ∧
        DifferentiableAt ℝ (fun x' ↦ u x' t) x ∧ DifferentiableAt ℝ (fun x' ↦ w x' t) x ∧
        DifferentiableAt ℝ (fun x' ↦ liveCellFlux p u w x' t) x ∧
        DifferentiableAt ℝ (fun x' ↦ p.dO2 * deriv (fun y ↦ w y t) x') x ∧
        deriv (u x) t = deriv (fun x' ↦ liveCellFlux p u w x' t) x +
          liveCellReaction p (u x t) (v x t) (w x t) ∧
        deriv (v x) t = deadCellSource p (u x t) (w x t) ∧
        deriv (w x) t = oxygenPdeRhs p u w x t := Iff.rfl

/-- Initial conditions `\label{eq::initial}` on $x \in [0, L]$:
$u(x, 0) = u_0(x)$, $v(x, 0) = v_0(x)$, and $w(x, 0) = w_0$. -/
def ObeysGbmInitialCond (p : GbmPdeParams) (u0 v0 : ℝ → ℝ) (u v w : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc 0 p.L, u x 0 = u0 x ∧ v x 0 = v0 x ∧ w x 0 = p.w0

theorem obeysGbmInitialCond_def (p : GbmPdeParams) (u0 v0 : ℝ → ℝ) (u v w : ℝ → ℝ → ℝ) :
    ObeysGbmInitialCond p u0 v0 u v w =
      ∀ x ∈ Icc 0 p.L, u x 0 = u0 x ∧ v x 0 = v0 x ∧ w x 0 = p.w0 := rfl

@[simp, grind =] theorem obeysGbmInitialCond_iff {p : GbmPdeParams} {u0 v0 : ℝ → ℝ}
    {u v w : ℝ → ℝ → ℝ} : ObeysGbmInitialCond p u0 v0 u v w ↔
      ∀ x ∈ Icc 0 p.L, u x 0 = u0 x ∧ v x 0 = v0 x ∧ w x 0 = p.w0 := Iff.rfl

/-- Boundary conditions `\label{eq::boundary}` on $t \in [0, T]$: Robin extravasation for $u$
and Dirichlet ambient oxygen $w(0, t) = w(L, t) = w_0$. -/
def ObeysGbmBoundaryCond (p : GbmPdeParams) (T : ℝ) (u w : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, u 0 t - p.j * liveCellFlux p u w 0 t = 0 ∧
    u p.L t + p.j * liveCellFlux p u w p.L t = 0 ∧ w 0 t = p.w0 ∧ w p.L t = p.w0

theorem obeysGbmBoundaryCond_def (p : GbmPdeParams) (T : ℝ) (u w : ℝ → ℝ → ℝ) :
    ObeysGbmBoundaryCond p T u w = ∀ t ∈ Icc 0 T, u 0 t - p.j * liveCellFlux p u w 0 t = 0 ∧
      u p.L t + p.j * liveCellFlux p u w p.L t = 0 ∧ w 0 t = p.w0 ∧ w p.L t = p.w0 := rfl

@[simp, grind =] theorem obeysGbmBoundaryCond_iff {p : GbmPdeParams} {T : ℝ} {u w : ℝ → ℝ → ℝ} :
    ObeysGbmBoundaryCond p T u w ↔ ∀ t ∈ Icc 0 T, u 0 t - p.j * liveCellFlux p u w 0 t = 0 ∧
      u p.L t + p.j * liveCellFlux p u w p.L t = 0 ∧ w 0 t = p.w0 ∧ w p.L t = p.w0 := Iff.rfl

/-- Parametric forward model evaluation
$\eta(x; \boldsymbol{\theta}) = \hat{u}(x, T; \boldsymbol{\theta})$ from Eq. (2.8)
(`ex_article.tex`, line 373). -/
def parametricForwardProfile {Θ : Type*} (uSol : Θ → ℝ → ℝ → ℝ) (T x : ℝ) (θ : Θ) : ℝ :=
  uSol θ x T

theorem parametricForwardProfile_def {Θ : Type*} (uSol : Θ → ℝ → ℝ → ℝ) (T x : ℝ) (θ : Θ) :
    parametricForwardProfile uSol T x θ = uSol θ x T := rfl

@[simp, grind =] theorem parametricForwardProfile_apply {Θ : Type*} (uSol : Θ → ℝ → ℝ → ℝ)
    (T x : ℝ) (θ : Θ) : parametricForwardProfile uSol T x θ = uSol θ x T := rfl

end GoverningSystem

/-! ### 3. Dead-Cell Accumulation and Exact Chamber Cell-Population Balance -/

section PopulationBalance

/-- For any classical solution of Eq. (2.1b) with $\tau_d > 0$, $\Delta h_2 > 0$, and
$u(x, t) \ge 0$, the dead-cell rate satisfies $\partial_t v(x, t) \ge 0$. -/
theorem dead_cell_rate_nonneg {p : GbmPdeParams} {T : ℝ} {u v w : ℝ → ℝ → ℝ}
    (hsol : SolvesGbmPdeSystem p T u v w) (htauD : 0 < p.tauD) (hdelta : 0 < p.deltaH2)
    {x t : ℝ} (hx : x ∈ Icc 0 p.L) (ht : t ∈ Icc 0 T) (hu : 0 ≤ u x t) : 0 ≤ deriv (v x) t := by
  rw [(hsol x hx t ht).2.2.2.2.2.2.2.2.1]; exact deadCellSource_nonneg htauD hdelta hu

/-- For any classical solution of Eq. (2.1b) with $\tau_d > 0$, $\Delta h_2 > 0$, and $u(x, t) > 0$,
the dead-cell production rate is strictly positive: $\partial_t v(x, t) > 0$. -/
theorem dead_cell_rate_pos {p : GbmPdeParams} {T : ℝ} {u v w : ℝ → ℝ → ℝ}
    (hsol : SolvesGbmPdeSystem p T u v w) (htauD : 0 < p.tauD) (hdelta : 0 < p.deltaH2)
    {x t : ℝ} (hx : x ∈ Icc 0 p.L) (ht : t ∈ Icc 0 T) (hu : 0 < u x t) : 0 < deriv (v x) t := by
  rw [(hsol x hx t ht).2.2.2.2.2.2.2.2.1]; exact deadCellSource_pos htauD hdelta hu

/-- Nonnegativity of $u(x, t) \ge 0$ on $[0, T]$ implies $t \mapsto v(x, t)$ is non-decreasing. -/
theorem monotoneOn_dead_cell_density {p : GbmPdeParams} {T : ℝ} {u v w : ℝ → ℝ → ℝ}
    (hsol : SolvesGbmPdeSystem p T u v w) (htauD : 0 < p.tauD) (hdelta : 0 < p.deltaH2)
    {x : ℝ} (hx : x ∈ Icc 0 p.L) (hu : ∀ t ∈ Icc 0 T, 0 ≤ u x t) :
    MonotoneOn (v x) (Icc 0 T) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    (fun t ht ↦ (hsol x hx t ht).2.1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hsol x hx t (interior_subset ht)).2.1.differentiableWithinAt) fun t ht ↦
      dead_cell_rate_nonneg hsol htauD hdelta hx (interior_subset ht) (hu t (interior_subset ht))

/-- Integral accumulation of dead-cell density over $[0, T]$ ($0 \le T$):
$v(x, T) = v(x, 0) + \int_0^T \frac{1}{\tau_d} \Pi_{\mathrm{d}}(w(x, t)) u(x, t)\,\mathrm{d}t$. -/
theorem dead_cell_accumulation_eq {p : GbmPdeParams} {T : ℝ} {u v w : ℝ → ℝ → ℝ}
    (hsol : SolvesGbmPdeSystem p T u v w) (hT : 0 ≤ T) {x : ℝ} (hx : x ∈ Icc 0 p.L)
    (hcont : ContinuousOn (fun t ↦ deadCellSource p (u x t) (w x t)) (Icc 0 T)) :
    v x T = v x 0 + ∫ t in (0 : ℝ)..T, deadCellSource p (u x t) (w x t) := by
  have hv_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt (v x) (deadCellSource p (u x t) (w x t)) t := by
    intro t ht
    have htIcc := Ioo_subset_Icc_self ht
    rw [← (hsol x hx t htIcc).2.2.2.2.2.2.2.2.1]; exact (hsol x hx t htIcc).2.1.hasDerivAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (fun t ht ↦ (hsol x hx t ht).2.1.continuousAt.continuousWithinAt) hv_deriv
    (hcont.intervalIntegrable_of_Icc hT)
  linarith

/-- Exact chamber cell-population balance identity over $x \in [0, L]$ ($0 \le L$, $0 < j$,
$t \in [0, T]$): the death-transfer terms $\pm \frac{1}{\tau_d}\Pi_{\mathrm{d}}(w) u$ cancel in
$\partial_t u + \partial_t v$, and FTC with the Robin boundary conditions yields the boundary
outflow $-(u(0, t) + u(L, t)) / j$. -/
theorem chamber_cell_balance {p : GbmPdeParams} {T : ℝ} {u v w : ℝ → ℝ → ℝ}
    (hsol : SolvesGbmPdeSystem p T u v w) (hbc : ObeysGbmBoundaryCond p T u w)
    (hL : 0 ≤ p.L) (hj : 0 < p.j) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hintFlux : IntervalIntegrable (fun x ↦ deriv (fun x' ↦ liveCellFlux p u w x' t) x)
      volume 0 p.L)
    (hintGrowth : IntervalIntegrable (fun x ↦ (1 / p.tauN) * growthSatFactor p.cSat (u x t)
      (v x t) * piecewiseGrowSwitch p.h1 (w x t) * u x t) volume 0 p.L) :
    (∫ x in (0 : ℝ)..p.L, (deriv (u x) t + deriv (v x) t)) = -(u 0 t + u p.L t) / p.j +
      (1 / p.tauN) * ∫ x in (0 : ℝ)..p.L,
        growthSatFactor p.cSat (u x t) (v x t) * piecewiseGrowSwitch p.h1 (w x t) * u x t := by
  have hpoint : EqOn (fun x ↦ deriv (u x) t + deriv (v x) t)
      (fun x ↦ deriv (fun x' ↦ liveCellFlux p u w x' t) x + (1 / p.tauN) *
        growthSatFactor p.cSat (u x t) (v x t) * piecewiseGrowSwitch p.h1 (w x t) * u x t)
      (uIcc 0 p.L) := by
    intro x hx; rw [uIcc_of_le hL] at hx; have hs := hsol x hx t ht; dsimp only
    rw [hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, liveCellReaction_def, deadCellSource_def]; ring
  have hftc : (∫ x in (0 : ℝ)..p.L, deriv (fun x' ↦ liveCellFlux p u w x' t) x) =
      liveCellFlux p u w p.L t - liveCellFlux p u w 0 t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL
      (fun x hx ↦ (hsol x hx t ht).2.2.2.2.2.1.continuousAt.continuousWithinAt)
      (fun x hx ↦ (hsol x (Ioo_subset_Icc_self hx) t ht).2.2.2.2.2.1.hasDerivAt) hintFlux
  have hbc0 : liveCellFlux p u w 0 t = u 0 t / p.j := by
    have h0 := (hbc t ht).1; field_simp [hj.ne']; linarith
  have hbcL : liveCellFlux p u w p.L t = -(u p.L t) / p.j := by
    have hL' := (hbc t ht).2.1; field_simp [hj.ne']; linarith
  have hgrowth_mul :
      (∫ x in (0 : ℝ)..p.L, (1 / p.tauN) * growthSatFactor p.cSat (u x t) (v x t) *
        piecewiseGrowSwitch p.h1 (w x t) * u x t) =
      (1 / p.tauN) * ∫ x in (0 : ℝ)..p.L,
        growthSatFactor p.cSat (u x t) (v x t) * piecewiseGrowSwitch p.h1 (w x t) * u x t := by
    rw [show (fun x ↦ (1 / p.tauN) * growthSatFactor p.cSat (u x t) (v x t) *
        piecewiseGrowSwitch p.h1 (w x t) * u x t) = fun x ↦ (1 / p.tauN) *
          (growthSatFactor p.cSat (u x t) (v x t) * piecewiseGrowSwitch p.h1 (w x t) * u x t)
      from by ext x; ring, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_congr hpoint, intervalIntegral.integral_add hintFlux hintGrowth,
    hftc, hbc0, hbcL, hgrowth_mul]; ring

/-- Nonnegativity of boundary densities and $j > 0$ imply nonpositive extravasation
$-(u(0, t) + u(L, t)) / j \le 0$. -/
theorem boundary_extravasation_nonpos (p : GbmPdeParams) {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hj : 0 < p.j) (hu0 : 0 ≤ u 0 t) (huL : 0 ≤ u p.L t) : -(u 0 t + u p.L t) / p.j ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg hu0 huL)) hj.le

/-- Strictly positive total boundary density $u(0, t) + u(L, t) > 0$ with $j > 0$ yields strictly
negative lateral-channel extravasation $-(u(0, t) + u(L, t)) / j < 0$. -/
theorem boundary_extravasation_neg (p : GbmPdeParams) {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hj : 0 < p.j) (hu : 0 < u 0 t + u p.L t) : -(u 0 t + u p.L t) / p.j < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos hu) hj

end PopulationBalance

/-! ### 4. Full-Oxygenation Reduction to Fisher–KPP and Sharp Minimal Wave Velocity -/

section FisherKppReduction

/-- Under full oxygenation ($w > h_1$) and zero dead cells ($v = 0$), the growth reaction reduces
to the logistic Fisher–KPP term $\frac{1}{\tau_n} (1 - u / c_{\mathrm{sat}}) u$. -/
theorem growth_reaction_full_oxygen_zero_dead (p : GbmPdeParams) {uVal wVal : ℝ}
    (hw : p.h1 < wVal) :
    (1 / p.tauN) * growthSatFactor p.cSat uVal 0 * piecewiseGrowSwitch p.h1 wVal * uVal =
      (1 / p.tauN) * (1 - uVal / p.cSat) * uVal := by
  rw [growthSatFactor_zero_right, goSatFactor_def, piecewiseGrowSwitch_of_gt hw, mul_one]

/-- Exact minimal Fisher–KPP traveling-front velocity $V_* = 2 \sqrt{D_n / \tau_n}$. -/
noncomputable def minimalFisherSpeed (dN tauN : ℝ) : ℝ := 2 * √(dN / tauN)

theorem minimalFisherSpeed_def (dN tauN : ℝ) : minimalFisherSpeed dN tauN = 2 * √(dN / tauN) := rfl

/-- Positivity of `minimalFisherSpeed dN tauN` for $D_n > 0$ and $\tau_n > 0$. -/
theorem minimalFisherSpeed_pos {dN tauN : ℝ} (hdN : 0 < dN) (htauN : 0 < tauN) :
    0 < minimalFisherSpeed dN tauN := mul_pos two_pos (Real.sqrt_pos.mpr (div_pos hdN htauN))

/-- Square of the minimal Fisher–KPP velocity: $V_*^2 = 4 D_n / \tau_n$ ($0 \le D_n$, $0 < \tau_n$).
-/
theorem minimalFisherSpeed_sq {dN tauN : ℝ} (hdN : 0 ≤ dN) (htauN : 0 < tauN) :
    minimalFisherSpeed dN tauN ^ 2 = 4 * dN / tauN := by
  rw [minimalFisherSpeed_def, mul_pow, Real.sq_sqrt (div_nonneg hdN htauN.le)]; ring

/-- Misprinted Fisher speed formula $2 \sqrt{D_n \tau_n}$ from Section 2.4 (`ex_article.tex`,
line 362) of `arXiv:2509.18998v1`. -/
noncomputable def printedFisherSpeed (dN tauN : ℝ) : ℝ := 2 * √(dN * tauN)

theorem printedFisherSpeed_def (dN tauN : ℝ) : printedFisherSpeed dN tauN = 2 * √(dN * tauN) := rfl

/-- Pedesis diffusivity $D_n = \tau_n V^2 / 4$ recovered from minimal wave speed $V$ and
proliferation timescale $\tau_n$. -/
noncomputable def fisherDiffusionFromSpeed (tauN V : ℝ) : ℝ := tauN * V ^ 2 / 4

theorem fisherDiffusionFromSpeed_def (tauN V : ℝ) :
    fisherDiffusionFromSpeed tauN V = tauN * V ^ 2 / 4 := rfl

/-- Inversion identity: `minimalFisherSpeed (fisherDiffusionFromSpeed tauN V) tauN = V` for
$\tau_n > 0$ and $V \ge 0$. -/
theorem minimalFisherSpeed_fisherDiffusionFromSpeed {tauN V : ℝ} (htauN : 0 < tauN)
    (hV : 0 ≤ V) : minimalFisherSpeed (fisherDiffusionFromSpeed tauN V) tauN = V := by
  rw [minimalFisherSpeed_def, fisherDiffusionFromSpeed_def,
    show tauN * V ^ 2 / 4 / tauN = (V / 2) ^ 2 from by field_simp [htauN.ne']; ring,
    Real.sqrt_sq (div_nonneg hV zero_le_two)]; ring

/-- Forward recovery: `fisherDiffusionFromSpeed tauN (minimalFisherSpeed dN tauN) = dN` for
$D_n > 0$ and $\tau_n > 0$. -/
theorem fisherDiffusionFromSpeed_minimalFisherSpeed {dN tauN : ℝ} (hdN : 0 < dN)
    (htauN : 0 < tauN) : fisherDiffusionFromSpeed tauN (minimalFisherSpeed dN tauN) = dN := by
  rw [fisherDiffusionFromSpeed_def, minimalFisherSpeed_sq hdN.le htauN]; field_simp [htauN.ne']

/-- Dimensional Fisher–KPP traveling front of speed $V$: a $C^2$ strictly decreasing profile
$U : \mathbb{R} \to (0, c_{\mathrm{sat}})$ connecting $c_{\mathrm{sat}}$ at $-\infty$ to $0$ at
$+\infty$ and solving $D_n U''(\xi) + V U'(\xi) + \frac{1}{\tau_n}(1 - U(\xi)/c_{\mathrm{sat}})
U(\xi) = 0$. -/
def IsDimensionalFisherFront (dN tauN cSat V : ℝ) (U : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧ (∀ ξ, U ξ ∈ Ioo 0 cSat) ∧ StrictAnti U ∧
    Tendsto U atBot (𝓝 cSat) ∧ Tendsto U atTop (𝓝 0) ∧
    ∀ ξ, dN * deriv (deriv U) ξ + V * deriv U ξ + (1 / tauN) * (1 - U ξ / cSat) * U ξ = 0

theorem isDimensionalFisherFront_def (dN tauN cSat V : ℝ) (U : ℝ → ℝ) :
    IsDimensionalFisherFront dN tauN cSat V U = (ContDiff ℝ 2 U ∧ (∀ ξ, U ξ ∈ Ioo 0 cSat) ∧
      StrictAnti U ∧ Tendsto U atBot (𝓝 cSat) ∧ Tendsto U atTop (𝓝 0) ∧
      ∀ ξ, dN * deriv (deriv U) ξ + V * deriv U ξ + (1 / tauN) * (1 - U ξ / cSat) * U ξ = 0) :=
  rfl

@[simp, grind =] theorem isDimensionalFisherFront_iff {dN tauN cSat V : ℝ} {U : ℝ → ℝ} :
    IsDimensionalFisherFront dN tauN cSat V U ↔ ContDiff ℝ 2 U ∧ (∀ ξ, U ξ ∈ Ioo 0 cSat) ∧
      StrictAnti U ∧ Tendsto U atBot (𝓝 cSat) ∧ Tendsto U atTop (𝓝 0) ∧
      ∀ ξ, dN * deriv (deriv U) ξ + V * deriv U ξ + (1 / tauN) * (1 - U ξ / cSat) * U ξ = 0 :=
  Iff.rfl

private lemma differentiable_deriv_of_contDiff2 {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Differentiable ℝ (deriv g) :=
  (contDiff_succ_iff_deriv.mp (by exact_mod_cast hg : ContDiff ℝ ((1 : ℕ) + 1) g)).2.2
    |>.differentiable (by norm_num)

namespace IsDimensionalFisherFront
variable {dN tauN cSat V : ℝ} {U : ℝ → ℝ}
theorem contDiff (hU : IsDimensionalFisherFront dN tauN cSat V U) : ContDiff ℝ 2 U := hU.1
theorem differentiable (hU : IsDimensionalFisherFront dN tauN cSat V U) : Differentiable ℝ U :=
  hU.1.differentiable (by norm_num)
theorem differentiable_deriv (hU : IsDimensionalFisherFront dN tauN cSat V U) :
    Differentiable ℝ (deriv U) := differentiable_deriv_of_contDiff2 hU.1
theorem mem_Ioo (hU : IsDimensionalFisherFront dN tauN cSat V U) (ξ : ℝ) : U ξ ∈ Ioo 0 cSat :=
  hU.2.1 ξ
theorem strictAnti (hU : IsDimensionalFisherFront dN tauN cSat V U) : StrictAnti U := hU.2.2.1
theorem tendsto_atBot (hU : IsDimensionalFisherFront dN tauN cSat V U) : Tendsto U atBot (𝓝 cSat) :=
  hU.2.2.2.1
theorem tendsto_atTop (hU : IsDimensionalFisherFront dN tauN cSat V U) : Tendsto U atTop (𝓝 0) :=
  hU.2.2.2.2.1
theorem ode (hU : IsDimensionalFisherFront dN tauN cSat V U) (ξ : ℝ) :
    dN * deriv (deriv U) ξ + V * deriv U ξ + (1 / tauN) * (1 - U ξ / cSat) * U ξ = 0 :=
  hU.2.2.2.2.2 ξ
end IsDimensionalFisherFront

/-- Every dimensional traveling front $U$ yields a classical space-time solution
$u(x, t) = U(x - V t)$ of $\partial_t u = D_n \partial_{xx} u +
\frac{1}{\tau_n} (1 - u / c_{\mathrm{sat}}) u$ everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem isDimensionalFisherFront_solves_pde {dN tauN cSat V : ℝ} {U : ℝ → ℝ}
    (hU : IsDimensionalFisherFront dN tauN cSat V U) (x t : ℝ) :
    deriv (fun s ↦ U (x - V * s)) t =
      dN * deriv (fun x' ↦ deriv (fun y ↦ U (y - V * t)) x') x +
        (1 / tauN) * (1 - U (x - V * t) / cSat) * U (x - V * t) := by
  have ht_inner : HasDerivAt (fun s ↦ x - V * s) (-V) t := by
    simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul V)
  have ht : deriv (fun s ↦ U (x - V * s)) t = -V * deriv U (x - V * t) := by
    simpa [Function.comp_def, mul_comm] using
      ((hU.differentiable (x - V * t)).hasDerivAt.comp t ht_inner).deriv
  have hx1 : deriv (fun y ↦ U (y - V * t)) = fun x' ↦ deriv U (x' - V * t) := funext fun x' ↦ by
    simpa [Function.comp_def] using
      ((hU.differentiable (x' - V * t)).hasDerivAt.comp x' ((hasDerivAt_id x').sub_const _)).deriv
  have hx2 : deriv (fun x' ↦ deriv (fun y ↦ U (y - V * t)) x') x =
      deriv (deriv U) (x - V * t) := by
    rw [hx1]
    simpa [Function.comp_def] using
      ((hU.differentiable_deriv (x - V * t)).hasDerivAt.comp x
        ((hasDerivAt_id x).sub_const _)).deriv
  rw [ht, hx2]; linarith [hU.ode (x - V * t)]

/-- The scaled logistic reaction $s \mapsto r s (1 - s)$ satisfies `TauCeti.PDE.IsFisherKPP` for
every $r > 0$. -/
theorem isFisherKPP_scaledLogistic {r : ℝ} (hr : 0 < r) :
    TauCeti.PDE.IsFisherKPP (fun s : ℝ ↦ r * s * (1 - s)) := by
  rw [TauCeti.PDE.isFisherKPP_iff]
  refine ⟨(contDiffOn_const.mul contDiffOn_id).mul (contDiffOn_const.sub contDiffOn_id),
    by ring, by ring, fun s hs ↦ mul_pos (mul_pos hr hs.1) (sub_pos.mpr hs.2),
    fun a ha b hb hab ↦ ?_⟩
  dsimp only; rw [show r * a * (1 - a) / a = r * (1 - a) from by field_simp [ha.1.ne'],
    show r * b * (1 - b) / b = r * (1 - b) from by field_simp [hb.1.ne']]; nlinarith

/-- Right-hand derivative at $0$ of $s \mapsto r s (1 - s)$. -/
theorem kppDerivZero_scaledLogistic (r : ℝ) :
    TauCeti.PDE.kppDerivZero (fun s : ℝ ↦ r * s * (1 - s)) = r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ r * s) (r * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul r
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
  have hderiv : HasDerivWithinAt (fun s : ℝ ↦ r * s * (1 - s)) r (Icc 0 1) 0 := by
    convert (h1.mul h2).hasDerivWithinAt using 1; ring
  rw [TauCeti.PDE.kppDerivZero_def]
  exact hderiv.derivWithin ((uniqueDiffOn_Icc zero_lt_one) 0 (left_mem_Icc.mpr zero_le_one))

/-- Minimal dimensionless spreading speed of $s \mapsto r s (1 - s)$ equals $2 \sqrt{r}$. -/
theorem kppMinimalSpeed_scaledLogistic (r : ℝ) :
    TauCeti.PDE.kppMinimalSpeed (fun s : ℝ ↦ r * s * (1 - s)) = 2 * √r := by
  rw [TauCeti.PDE.kppMinimalSpeed_def, kppDerivZero_scaledLogistic]

private lemma deriv_const_mul_comp {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c a s : ℝ) :
    deriv (fun t ↦ c * g (a * t)) s = (c * a) * deriv g (a * s) := by
  have h := ((hg (a * s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_mul a)).const_mul c
  rw [show (fun t ↦ c * g (a * t)) = fun t ↦ c * (g ∘ fun y ↦ a * y) t from rfl, h.deriv]; ring

/-- Exact scaling equivalence between dimensional Fisher–KPP traveling fronts of speed $V$
(`IsDimensionalFisherFront`) and dimensionless traveling fronts of speed $V / \sqrt{D_n}$
(`TauCeti.PDE.IsTravelingFront`) via $\varphi(s) = U(\sqrt{D_n} s) / c_{\mathrm{sat}}$. -/
theorem isDimensionalFisherFront_iff_isTravelingFront {dN tauN cSat V : ℝ}
    (hdN : 0 < dN) (hcSat : 0 < cSat) (U : ℝ → ℝ) :
    IsDimensionalFisherFront dN tauN cSat V U ↔
      TauCeti.PDE.IsTravelingFront (fun s : ℝ ↦ (1 / tauN) * s * (1 - s)) (V / √dN)
        (fun s ↦ U (√dN * s) / cSat) := by
  set α := √dN; have hα_pos : 0 < α := Real.sqrt_pos.mpr hdN
  have hα_sq : α * α = dN := Real.mul_self_sqrt hdN.le
  set φ : ℝ → ℝ := fun s ↦ U (α * s) / cSat
  have hU_eq : U = fun ξ ↦ cSat * φ (ξ / α) := by
    ext ξ; dsimp only [φ]; rw [mul_div_cancel₀ ξ hα_pos.ne', mul_div_cancel₀ _ hcSat.ne']
  rw [isDimensionalFisherFront_iff, TauCeti.PDE.isTravelingFront_iff]; constructor
  · rintro ⟨hcd, hmem, hanti, hbot, htop, hode⟩
    have hUd : Differentiable ℝ U := hcd.differentiable (by norm_num)
    have hUd' := differentiable_deriv_of_contDiff2 hcd
    have hφ_mem : ∀ s, φ s ∈ Ioo 0 1 := fun s ↦
      ⟨div_pos (hmem (α * s)).1 hcSat, (div_lt_one hcSat).mpr (hmem (α * s)).2⟩
    have hφ_d1 : deriv φ = fun s ↦ (1 / cSat * α) * deriv U (α * s) := funext fun s ↦ by
      rw [show φ = fun t ↦ (1 / cSat) * U (α * t) from funext fun t ↦ by ring]
      exact deriv_const_mul_comp hUd (1 / cSat) α s
    refine ⟨(hcd.comp (contDiff_const.mul contDiff_id)).div_const cSat, hφ_mem,
      fun s₁ s₂ hs ↦ div_lt_div_of_pos_right (hanti (mul_lt_mul_of_pos_left hs hα_pos)) hcSat, ?_,
      ?_, fun s ↦ ?_⟩
    · simpa [φ, div_self hcSat.ne'] using
        (hbot.comp (tendsto_id.const_mul_atBot hα_pos)).div_const cSat
    · simpa [φ, zero_div] using (htop.comp (tendsto_id.const_mul_atTop hα_pos)).div_const cSat
    · have hd1 : deriv φ s = (α / cSat) * deriv U (α * s) := by rw [congrFun hφ_d1 s]; ring
      have hd2 : deriv (deriv φ) s = (dN / cSat) * deriv (deriv U) (α * s) := by
        rw [hφ_d1, deriv_const_mul_comp hUd' (1 / cSat * α) α s,
          show 1 / cSat * α * α = 1 / cSat * (α * α) from by ring, hα_sq]; ring
      rw [hd1, hd2, TauCeti.PDE.kppExt_of_mem_Icc (Ioo_subset_Icc_self (hφ_mem s))]
      rw [show (dN / cSat) * deriv (deriv U) (α * s) + (V / α) * ((α / cSat) * deriv U (α * s)) +
          (1 / tauN) * φ s * (1 - φ s) = (1 / cSat) * (dN * deriv (deriv U) (α * s) +
            V * deriv U (α * s) + (1 / tauN) * (1 - U (α * s) / cSat) * U (α * s)) from by
          dsimp only [φ]; field_simp [hcSat.ne', hα_pos.ne'], hode (α * s), mul_zero]
  · rintro ⟨hcd, hmem, hanti, hbot, htop, hode⟩
    have hφd : Differentiable ℝ φ := hcd.differentiable (by norm_num)
    have hφd' := differentiable_deriv_of_contDiff2 hcd
    have hUd1 : deriv U = fun ξ ↦ (cSat * α⁻¹) * deriv φ (α⁻¹ * ξ) := funext fun ξ ↦ by
      rw [show U = fun y ↦ cSat * φ (α⁻¹ * y) from by rw [hU_eq]; ext y; simp [div_eq_inv_mul]]
      exact deriv_const_mul_comp hφd cSat α⁻¹ ξ
    refine ⟨by rw [hU_eq]; exact contDiff_const.mul (hcd.comp (contDiff_id.div_const α)),
      fun ξ ↦ by rw [hU_eq]; exact ⟨mul_pos hcSat (hmem _).1, by nlinarith [(hmem (ξ / α)).2]⟩,
      fun ξ₁ ξ₂ hlt ↦ by
        rw [hU_eq]; exact mul_lt_mul_of_pos_left (hanti (div_lt_div_of_pos_right hlt hα_pos)) hcSat,
      ?_, ?_, fun ξ ↦ ?_⟩
    · rw [hU_eq]; simpa using tendsto_const_nhds.mul (hbot.comp (tendsto_id.atBot_div_const hα_pos))
    · rw [hU_eq]; simpa using tendsto_const_nhds.mul (htop.comp (tendsto_id.atTop_div_const hα_pos))
    · have hd1 : deriv U ξ = (cSat / α) * deriv φ (ξ / α) := by
        rw [congrFun hUd1 ξ, show α⁻¹ * ξ = ξ / α from (div_eq_inv_mul ξ α).symm]; ring
      have hd2 : deriv (deriv U) ξ = (cSat / dN) * deriv (deriv φ) (ξ / α) := by
        rw [hUd1, deriv_const_mul_comp hφd' (cSat * α⁻¹) α⁻¹ ξ,
          show cSat * α⁻¹ * α⁻¹ = cSat * (α⁻¹ * α⁻¹) from by ring,
          show α⁻¹ * α⁻¹ = dN⁻¹ from by rw [← mul_inv, hα_sq], ← div_eq_mul_inv,
          show α⁻¹ * ξ = ξ / α from (div_eq_inv_mul ξ α).symm]
      have hode' := hode (ξ / α)
      rw [TauCeti.PDE.kppExt_of_mem_Icc (Ioo_subset_Icc_self (hmem (ξ / α)))] at hode'
      rw [show dN * deriv (deriv U) ξ + V * deriv U ξ + (1 / tauN) * (1 - U ξ / cSat) * U ξ =
          cSat * (deriv (deriv φ) (ξ / α) + (V / α) * deriv φ (ξ / α) +
            (1 / tauN) * φ (ξ / α) * (1 - φ (ξ / α))) from by
          rw [hd1, hd2, show U ξ = cSat * φ (ξ / α) from by rw [hU_eq]]
          field_simp [hdN.ne', hα_pos.ne', hcSat.ne'], hode', mul_zero]

/-- Existence of a dimensional Fisher–KPP traveling front at $V_* = 2\sqrt{D_n / \tau_n}$ for all
$D_n > 0$, $\tau_n > 0$, and $c_{\mathrm{sat}} > 0$. -/
theorem exists_isDimensionalFisherFront_minimalSpeed {dN tauN cSat : ℝ}
    (hdN : 0 < dN) (htauN : 0 < tauN) (hcSat : 0 < cSat) :
    ∃ U : ℝ → ℝ, IsDimensionalFisherFront dN tauN cSat (minimalFisherSpeed dN tauN) U := by
  have hf := isFisherKPP_scaledLogistic (one_div_pos.mpr htauN)
  obtain ⟨φ, hφ, _⟩ := TauCeti.PDE.exists_isTravelingFront_minimalSpeed hf
  have hα : √dN ≠ 0 := (Real.sqrt_pos.mpr hdN).ne'
  rw [show TauCeti.PDE.kppMinimalSpeed (fun s : ℝ ↦ (1 / tauN) * s * (1 - s)) =
      minimalFisherSpeed dN tauN / √dN from by
    rw [kppMinimalSpeed_scaledLogistic, minimalFisherSpeed_def, Real.sqrt_div hdN.le,
      one_div, Real.sqrt_inv]; field_simp [hα]] at hφ
  refine ⟨fun ξ ↦ cSat * φ (ξ / √dN), ?_⟩
  rw [isDimensionalFisherFront_iff_isTravelingFront hdN hcSat,
    show (fun s ↦ cSat * φ (√dN * s / √dN) / cSat) = φ from by
      ext s; field_simp [hcSat.ne', hα]]
  exact hφ

private lemma no_travelingFront_subcritical {r c : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : TauCeti.PDE.IsTravelingFront (fun s : ℝ ↦ r * s * (1 - s)) c φ)
    (hc : c < 2 * √r) : False := by
  have hf := isFisherKPP_scaledLogistic hr
  have hφd := hφ.differentiable; have hφd' := hφ.differentiable_deriv
  have hφ_ode : ∀ s, deriv (deriv φ) s + c * deriv φ s + r * φ s * (1 - φ s) = 0 := fun s ↦ by
    have h := hφ.ode s
    rwa [TauCeti.PDE.kppExt_of_mem_Icc (Ioo_subset_Icc_self (hφ.mem_Ioo s))] at h
  rcases le_or_gt c 0 with hc_nonpos | hc_pos
  · have hd_anti : Antitone (deriv φ) := antitone_of_deriv_nonpos hφd' fun s ↦ by
      have hm := hφ.mem_Ioo s
      have h1 : 0 < r * φ s * (1 - φ s) := mul_pos (mul_pos hr hm.1) (sub_pos.mpr hm.2)
      have h2 : 0 ≤ c * deriv φ s := mul_nonneg_of_nonpos_of_nonpos hc_nonpos (hφ.deriv_neg hf s).le
      linarith [hφ_ode s]
    set m : ℝ := deriv φ 0; have hm_neg : m < 0 := hφ.deriv_neg hf 0
    have hsub_anti : AntitoneOn (fun s ↦ φ s - m * s) (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (hφ.continuous.sub (continuous_const.mul continuous_id)).continuousOn
        (fun s _ ↦ ((hφd s).sub (differentiableAt_id.const_mul m)).differentiableWithinAt)
        fun s hs ↦ by
          have hds : HasDerivAt (fun t ↦ φ t - m * t) (deriv φ s - m) s := by
            simpa using (hφd s).hasDerivAt.fun_sub ((hasDerivAt_id s).const_mul m)
          rw [hds.deriv]; exact sub_nonpos.mpr (hd_anti (interior_subset hs : (0 : ℝ) ≤ s))
    set s₀ : ℝ := max 1 (-(φ 0 / m) + 1)
    have hs₀_pos : 0 < s₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hs₀_bound := hsub_anti self_mem_Ici hs₀_pos.le hs₀_pos.le
    have hmul : m * s₀ ≤ m * (-(φ 0 / m) + 1) :=
      mul_le_mul_of_nonpos_left (le_max_right _ _) hm_neg.le
    have hsimp : m * (-(φ 0 / m) + 1) = -φ 0 + m := by field_simp [hm_neg.ne]
    linarith [(hφ.mem_Ioo s₀).1]
  · set r₀ : ℝ := (c ^ 2 / 4 + r) / 2
    have hcsq_lt : c ^ 2 / 4 < r := by
      have hsq : c ^ 2 < (2 * √r) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt hr.le] at hsq; linarith
    have hr₀_gt : c ^ 2 / 4 < r₀ := by dsimp only [r₀]; linarith
    have hr₀_lt : r₀ < r := by dsimp only [r₀]; linarith
    set ω : ℝ := √(r₀ - c ^ 2 / 4)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (sub_pos.mpr hr₀_gt)
    have hω_sq : ω ^ 2 = r₀ - c ^ 2 / 4 := Real.sq_sqrt (sub_pos.mpr hr₀_gt).le
    obtain ⟨S, hS⟩ := eventually_atTop.mp
      (hφ.tendsto_atTop.eventually (Iio_mem_nhds (sub_pos.mpr ((div_lt_one hr).mpr hr₀_lt))))
    have hφ_ineq : ∀ s ≥ S, deriv (deriv φ) s + c * deriv φ s + r₀ * φ s ≤ 0 := fun s hs ↦ by
      have hr_gt : r₀ < r * (1 - φ s) := by
        rw [mul_comm]; exact (div_lt_iff₀ hr).mp (by linarith [hS s hs])
      have hmul : r₀ * φ s ≤ r * φ s * (1 - φ s) := by nlinarith [(hφ.mem_Ioo s).1]
      linarith [hφ_ode s]
    set ψ : ℝ → ℝ := fun s ↦ Real.exp ((c / 2) * s) * φ s
    have hψ_d : ∀ s, HasDerivAt ψ (Real.exp ((c / 2) * s) * (deriv φ s + (c / 2) * φ s)) s :=
      fun s ↦ by convert (hasDerivAt_const_mul (c / 2)).exp.fun_mul (hφd s).hasDerivAt using 1; ring
    have hψ'_eq : deriv ψ = fun s ↦ Real.exp ((c / 2) * s) * (deriv φ s + (c / 2) * φ s) :=
      funext fun s ↦ (hψ_d s).deriv
    have hψ_d2 : ∀ s, HasDerivAt (deriv ψ) (Real.exp ((c / 2) * s) *
        (deriv (deriv φ) s + c * deriv φ s + (c ^ 2 / 4) * φ s)) s := fun s ↦ by
      rw [hψ'_eq]
      have hlin : HasDerivAt (fun t ↦ deriv φ t + (c / 2) * φ t)
          (deriv (deriv φ) s + (c / 2) * deriv φ s) s := by
        simpa using (hφd' s).hasDerivAt.fun_add ((hφd s).hasDerivAt.const_mul (c / 2))
      convert (hasDerivAt_const_mul (c / 2)).exp.fun_mul hlin using 1; ring
    have hψ_ode : ∀ s ≥ S, deriv (deriv ψ) s + ω ^ 2 * ψ s ≤ 0 := fun s hs ↦ by
      rw [(hψ_d2 s).deriv, show Real.exp ((c / 2) * s) * (deriv (deriv φ) s + c * deriv φ s +
          (c ^ 2 / 4) * φ s) + ω ^ 2 * ψ s = Real.exp ((c / 2) * s) *
          (deriv (deriv φ) s + c * deriv φ s + r₀ * φ s) from by dsimp only [ψ]; rw [hω_sq]; ring]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hφ_ineq s hs)
    set W : ℝ → ℝ := fun s ↦ deriv ψ s * Real.sin (ω * (s - S)) - ω * ψ s * Real.cos (ω * (s - S))
    have hW_d : ∀ s, HasDerivAt W ((deriv (deriv ψ) s + ω ^ 2 * ψ s) * Real.sin (ω * (s - S))) s :=
      fun s ↦ by
        have harg : HasDerivAt (fun t ↦ ω * (t - S)) (ω * 1) s :=
          ((hasDerivAt_id' s).sub_const S).const_mul ω
        convert ((hψ_d2 s).fun_mul harg.sin).fun_sub (((hψ_d s).const_mul ω).fun_mul harg.cos)
          using 1
        rw [(hψ_d2 s).deriv, (hψ_d s).deriv]; ring
    have hW_anti : AntitoneOn W (Icc S (S + Real.pi / ω)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun s _ ↦ (hW_d s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hW_d s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          have hsIcc := interior_subset hs; rw [(hW_d s).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (hψ_ode s hsIcc.1)
            (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hω_pos.le (sub_nonneg.mpr hsIcc.1))
              (calc ω * (s - S) ≤ ω * (Real.pi / ω) :=
                    mul_le_mul_of_nonneg_left (by linarith [hsIcc.2]) hω_pos.le
                _ = Real.pi := mul_div_cancel₀ Real.pi hω_pos.ne'))
    have hS_le : S ≤ S + Real.pi / ω := le_add_of_nonneg_right (div_pos Real.pi_pos hω_pos).le
    have hW_le := hW_anti (left_mem_Icc.mpr hS_le) (right_mem_Icc.mpr hS_le) hS_le
    rw [show W S = -ω * ψ S from by dsimp only [W]; simp [sub_self],
      show W (S + Real.pi / ω) = ω * ψ (S + Real.pi / ω) from by
        dsimp only [W]; rw [show ω * (S + Real.pi / ω - S) = Real.pi from by
          field_simp [hω_pos.ne']; ring, Real.sin_pi, Real.cos_pi]; ring] at hW_le
    have hψ_pos : ∀ s, 0 < ψ s := fun s ↦ mul_pos (Real.exp_pos _) (hφ.mem_Ioo s).1
    linarith [mul_neg_of_neg_of_pos (neg_neg_of_pos hω_pos) (hψ_pos S),
      mul_pos hω_pos (hψ_pos (S + Real.pi / ω))]

/-- Sharp minimal-speed lower bound: every dimensional Fisher–KPP traveling front of speed $V$
($D_n > 0$, $\tau_n > 0$, $c_{\mathrm{sat}} > 0$) satisfies $2\sqrt{D_n / \tau_n} \le V$. -/
theorem minimalFisherSpeed_le_of_isDimensionalFisherFront {dN tauN cSat V : ℝ}
    (hdN : 0 < dN) (htauN : 0 < tauN) (hcSat : 0 < cSat) {U : ℝ → ℝ}
    (hU : IsDimensionalFisherFront dN tauN cSat V U) :
    minimalFisherSpeed dN tauN ≤ V := by
  have hr : 0 < (1 / tauN : ℝ) := one_div_pos.mpr htauN
  have hφ := (isDimensionalFisherFront_iff_isTravelingFront hdN hcSat U).mp hU
  have hc_ge : 2 * √(1 / tauN) ≤ V / √dN := by
    by_contra hlt; push Not at hlt; exact no_travelingFront_subcritical hr hφ hlt
  rw [minimalFisherSpeed_def, Real.sqrt_div hdN.le,
    show 2 * (√dN / √tauN) = (2 * √(1 / tauN)) * √dN from by
      rw [one_div, Real.sqrt_inv]; ring]
  calc (2 * √(1 / tauN)) * √dN ≤ (V / √dN) * √dN :=
        mul_le_mul_of_nonneg_right hc_ge (Real.sqrt_nonneg dN)
    _ = V := div_mul_cancel₀ V (Real.sqrt_pos.mpr hdN).ne'

/-- Source erratum counterexample (`\label{subs-param_model}`, line 362): for $0 < \tau_n < 1$,
$2\sqrt{D_n \tau_n} < 2\sqrt{D_n / \tau_n}$ and no dimensional Fisher–KPP traveling front exists at
velocity `printedFisherSpeed dN tauN`. -/
theorem not_exists_isDimensionalFisherFront_printedSpeed {dN tauN cSat : ℝ}
    (hdN : 0 < dN) (htauN : 0 < tauN) (htauN_lt : tauN < 1) (hcSat : 0 < cSat) :
    printedFisherSpeed dN tauN < minimalFisherSpeed dN tauN ∧
      ¬ ∃ U : ℝ → ℝ, IsDimensionalFisherFront dN tauN cSat (printedFisherSpeed dN tauN) U := by
  have hlt : dN * tauN < dN / tauN := by
    rw [lt_div_iff₀ htauN]
    have hmul : dN * (tauN * tauN) < dN * 1 := mul_lt_mul_of_pos_left (by nlinarith) hdN; linarith
  have hspeed : printedFisherSpeed dN tauN < minimalFisherSpeed dN tauN := by
    rw [printedFisherSpeed_def, minimalFisherSpeed_def]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (mul_pos hdN htauN).le hlt) two_pos
  exact ⟨hspeed, fun ⟨U, hU⟩ ↦
    hspeed.not_ge (minimalFisherSpeed_le_of_isDimensionalFisherFront hdN htauN hcSat hU)⟩

/-- Explicit rational witness (`dN = 1`, `tauN = 1 / 4`, `cSat = 1`) refuting existence of a
Fisher–KPP front at `printedFisherSpeed 1 (1 / 4) = 1 < 4 = minimalFisherSpeed 1 (1 / 4)`. -/
theorem not_exists_isDimensionalFisherFront_printedSpeed_unit :
    printedFisherSpeed 1 (1 / 4) = 1 ∧ minimalFisherSpeed 1 (1 / 4) = 4 ∧
      ¬ ∃ U : ℝ → ℝ, IsDimensionalFisherFront 1 (1 / 4) 1 (printedFisherSpeed 1 (1 / 4)) U := by
  have hp : printedFisherSpeed (1 : ℝ) (1 / 4) = 1 := by
    rw [printedFisherSpeed_def, show (1 : ℝ) * (1 / 4) = (1 / 2) ^ 2 from by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hm : minimalFisherSpeed (1 : ℝ) (1 / 4) = 4 := by
    rw [minimalFisherSpeed_def, show (1 : ℝ) / (1 / 4) = 2 ^ 2 from by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨hp, hm, (not_exists_isDimensionalFisherFront_printedSpeed
    one_pos (by norm_num) (by norm_num) one_pos).2⟩

/-- For all $D_n > 0$ and $\tau_n > 0$ with $\tau_n \ne 1$, `printedFisherSpeed dN tauN`
disagrees with `minimalFisherSpeed dN tauN`. -/
theorem printedFisherSpeed_ne_minimalFisherSpeed {dN tauN : ℝ}
    (hdN : 0 < dN) (htauN : 0 < tauN) (hne : tauN ≠ 1) :
    printedFisherSpeed dN tauN ≠ minimalFisherSpeed dN tauN := by
  intro heq
  have hsq : printedFisherSpeed dN tauN ^ 2 = minimalFisherSpeed dN tauN ^ 2 := by rw [heq]
  rw [printedFisherSpeed_def, mul_pow, Real.sq_sqrt (mul_pos hdN htauN).le,
    minimalFisherSpeed_sq hdN.le htauN, show (2 : ℝ) ^ 2 = 4 from by norm_num] at hsq
  have hmul : 4 * (dN * tauN) * tauN = (4 * dN / tauN) * tauN := by rw [hsq]
  rw [div_mul_cancel₀ _ htauN.ne'] at hmul
  have htau_sq : tauN ^ 2 = 1 := mul_left_cancel₀ (by positivity : (4 * dN : ℝ) ≠ 0) (by linarith)
  exact hne (by nlinarith)

/-- Explicit instantiation of the speed-formula discrepancy on `refCalibrationTheta.tauN = 7.5e5`
for every $D_n > 0$. -/
theorem printedFisherSpeed_ne_minimalFisherSpeed_refTheta {dN : ℝ} (hdN : 0 < dN) :
    printedFisherSpeed dN refCalibrationTheta.tauN ≠
      minimalFisherSpeed dN refCalibrationTheta.tauN :=
  printedFisherSpeed_ne_minimalFisherSpeed hdN refCalibrationTheta_isPositive.1
    (by dsimp only [refCalibrationTheta]; norm_num)

end FisherKppReduction

/-! ### 5. Smooth Non-Degenerate Classical IBVP Solution Family (`anoxicRobinSolution`) -/

section AnoxicRobinSolution

/-- Transcendental Robin eigenvalue residual
$\kappa j D_n \sin(\kappa L / 2) - \cos(\kappa L / 2)$ for $\kappa \in [0, \pi / L]$. -/
noncomputable def robinResidual (dN j L κ : ℝ) : ℝ :=
  κ * j * dN * Real.sin (κ * L / 2) - Real.cos (κ * L / 2)

theorem robinResidual_def (dN j L κ : ℝ) :
    robinResidual dN j L κ = κ * j * dN * Real.sin (κ * L / 2) - Real.cos (κ * L / 2) := rfl

/-- Existence of a fundamental Robin spatial wave number $\kappa \in (0, \pi / L)$ satisfying
$\cos(\kappa L / 2) = j D_n \kappa \sin(\kappa L / 2)$ for any $D_n, j, L > 0$. -/
theorem exists_robinWaveNumber {dN j L : ℝ} (hdN : 0 < dN) (hj : 0 < j) (hL : 0 < L) :
    ∃ κ ∈ Ioo 0 (Real.pi / L), Real.cos (κ * L / 2) = j * dN * κ * Real.sin (κ * L / 2) := by
  have hcont : ContinuousOn (robinResidual dN j L) (Icc 0 (Real.pi / L)) := by
    unfold robinResidual; fun_prop
  have htop_pos : 0 < Real.pi / L := div_pos Real.pi_pos hL
  have h0 : robinResidual dN j L 0 = -1 := by rw [robinResidual_def]; simp
  have hend : robinResidual dN j L (Real.pi / L) = (Real.pi / L) * j * dN := by
    rw [robinResidual_def, show (Real.pi / L) * L / 2 = Real.pi / 2 from by field_simp [hL.ne'],
      Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hmem : (0 : ℝ) ∈ Icc (robinResidual dN j L 0) (robinResidual dN j L (Real.pi / L)) := by
    rw [h0, hend]; exact ⟨by norm_num, mul_nonneg (mul_nonneg htop_pos.le hj.le) hdN.le⟩
  obtain ⟨κ, hκIcc, hκ0⟩ := intermediate_value_Icc htop_pos.le hcont hmem
  have hκ_gt : 0 < κ := lt_of_le_of_ne hκIcc.1 fun h ↦ by rw [← h, h0] at hκ0; norm_num at hκ0
  have hκ_lt : κ < Real.pi / L := lt_of_le_of_ne hκIcc.2 fun h ↦ by
    rw [h, hend] at hκ0; linarith [mul_pos (mul_pos htop_pos hj) hdN]
  rw [robinResidual_def] at hκ0; exact ⟨κ, ⟨hκ_gt, hκ_lt⟩, by linarith⟩

/-- Canonical first Robin spatial wave number $\kappa \in (0, \pi / L)$ when $D_n, j, L > 0$, and
$0$ otherwise. -/
noncomputable def robinWaveNumber (dN j L : ℝ) : ℝ :=
  @dite _ (0 < dN ∧ 0 < j ∧ 0 < L) (Classical.propDecidable _)
    (fun h ↦ (exists_robinWaveNumber h.1 h.2.1 h.2.2).choose) (fun _ ↦ 0)

/-- Specification of `robinWaveNumber dN j L` for $D_n, j, L > 0$. -/
theorem robinWaveNumber_spec {dN j L : ℝ} (hdN : 0 < dN) (hj : 0 < j) (hL : 0 < L) :
    robinWaveNumber dN j L ∈ Ioo 0 (Real.pi / L) ∧
      Real.cos (robinWaveNumber dN j L * L / 2) =
        j * dN * robinWaveNumber dN j L * Real.sin (robinWaveNumber dN j L * L / 2) := by
  have h : 0 < dN ∧ 0 < j ∧ 0 < L := ⟨hdN, hj, hL⟩
  rw [robinWaveNumber, dite_eq_left h]; exact (exists_robinWaveNumber hdN hj hL).choose_spec

/-- Strict positivity of $\cos(\kappa (x - L / 2))$ on $x \in [0, L]$ for $D_n, j, L > 0$. -/
theorem cos_robinWaveNumber_pos {dN j L x : ℝ} (hdN : 0 < dN) (hj : 0 < j) (hL : 0 < L)
    (hx : x ∈ Icc 0 L) : 0 < Real.cos (robinWaveNumber dN j L * (x - L / 2)) := by
  have hκ := (robinWaveNumber_spec hdN hj hL).1
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have hmul : robinWaveNumber dN j L * (-(L / 2)) > -(Real.pi / L) * (L / 2) := by
      nlinarith [hκ.2, hL]
    have hpi : -(Real.pi / L) * (L / 2) = -(Real.pi / 2) := by field_simp [hL.ne']
    nlinarith [hx.1, hκ.1]
  · have hmul : robinWaveNumber dN j L * (L / 2) < (Real.pi / L) * (L / 2) :=
      mul_lt_mul_of_pos_right hκ.2 (half_pos hL)
    have hpi : (Real.pi / L) * (L / 2) = Real.pi / 2 := by field_simp [hL.ne']
    nlinarith [hx.2, hκ.1]

/-- Effective anoxic cell-death rate $\lambda_d = \frac{1}{\tau_d} \Pi_{\mathrm{d}}(0)$. -/
noncomputable def anoxicDeathRate (p : GbmPdeParams) : ℝ :=
  (1 / p.tauD) * anoxiaDeathMod p.h2 p.deltaH2 0

theorem anoxicDeathRate_def (p : GbmPdeParams) :
    anoxicDeathRate p = (1 / p.tauD) * anoxiaDeathMod p.h2 p.deltaH2 0 := rfl

theorem anoxicDeathRate_pos {p : GbmPdeParams} (htauD : 0 < p.tauD) (hdelta : 0 < p.deltaH2) :
    0 < anoxicDeathRate p := mul_pos (one_div_pos.mpr htauD) (anoxiaDeathMod_pos hdelta 0)

/-- Exponential decay rate $\mu = D_n \kappa^2 + \lambda_d$ of the anoxic Robin mode. -/
noncomputable def anoxicDecayRate (p : GbmPdeParams) : ℝ :=
  p.dN * robinWaveNumber p.dN p.j p.L ^ 2 + anoxicDeathRate p

theorem anoxicDecayRate_def (p : GbmPdeParams) :
    anoxicDecayRate p = p.dN * robinWaveNumber p.dN p.j p.L ^ 2 + anoxicDeathRate p := rfl

theorem anoxicDeathRate_lt_anoxicDecayRate {p : GbmPdeParams} (hp : p.IsPhysical) :
    anoxicDeathRate p < anoxicDecayRate p := by
  rw [anoxicDecayRate_def]
  have hκ := (robinWaveNumber_spec hp.dN_pos hp.j_pos hp.L_pos).1
  linarith [mul_pos hp.dN_pos (sq_pos_of_pos hκ.1)]

theorem anoxicDecayRate_pos {p : GbmPdeParams} (hp : p.IsPhysical) : 0 < anoxicDecayRate p :=
  (anoxicDeathRate_pos hp.tauD_pos hp.deltaH2_pos).trans (anoxicDeathRate_lt_anoxicDecayRate hp)

/-- Smooth live-cell field $u(x, t) = A e^{-\mu t} \cos(\kappa (x - L / 2))$ of the anoxic Robin
solution family. -/
noncomputable def anoxicRobinLive (p : GbmPdeParams) (A x t : ℝ) : ℝ :=
  A * Real.exp (-anoxicDecayRate p * t) * Real.cos (robinWaveNumber p.dN p.j p.L * (x - p.L / 2))

theorem anoxicRobinLive_def (p : GbmPdeParams) (A x t : ℝ) :
    anoxicRobinLive p A x t = A * Real.exp (-anoxicDecayRate p * t) *
      Real.cos (robinWaveNumber p.dN p.j p.L * (x - p.L / 2)) := rfl

/-- Smooth dead-cell field
$v(x, t) = \frac{\lambda_d}{\mu} A (1 - e^{-\mu t}) \cos(\kappa (x - L / 2))$ of the anoxic Robin
solution family. -/
noncomputable def anoxicRobinDead (p : GbmPdeParams) (A x t : ℝ) : ℝ :=
  (anoxicDeathRate p / anoxicDecayRate p) * A * (1 - Real.exp (-anoxicDecayRate p * t)) *
    Real.cos (robinWaveNumber p.dN p.j p.L * (x - p.L / 2))

theorem anoxicRobinDead_def (p : GbmPdeParams) (A x t : ℝ) :
    anoxicRobinDead p A x t = (anoxicDeathRate p / anoxicDecayRate p) * A *
      (1 - Real.exp (-anoxicDecayRate p * t)) *
      Real.cos (robinWaveNumber p.dN p.j p.L * (x - p.L / 2)) := rfl

/-- Anoxic oxygen field $w(x, t) = 0$. -/
def anoxicRobinOxygen (_ : GbmPdeParams) (_ _ : ℝ) : ℝ := 0

theorem anoxicRobinOxygen_def (p : GbmPdeParams) (x t : ℝ) : anoxicRobinOxygen p x t = 0 := rfl

/-- Joint non-vacuity and classical IBVP specification for `anoxicRobinSolution`: for EVERY
physical `p` with `p.w0 = 0`, `T ≥ 0`, and `A ∈ (0, cSat / 2)`, `(anoxicRobinLive p A,
anoxicRobinDead p A, anoxicRobinOxygen p)` simultaneously solves `\label{eq::governing}`, obeys
`\label{eq::initial}` and `\label{eq::boundary}`, preserves $0 < u$, $0 \le v$, $u + v <
c_{\mathrm{sat}}$ on $[0, L] \times [0, T]$ (including the terminal horizon $t = T$), and has
strictly negative lateral-channel outflow $-(u(0, t) + u(L, t)) / j < 0$. -/
theorem anoxicRobinSolution_joint_spec {p : GbmPdeParams} (hp : p.IsPhysical) (hw0 : p.w0 = 0)
    {T A : ℝ} (hT : 0 ≤ T) (hA : A ∈ Ioo 0 (p.cSat / 2)) :
    let u := anoxicRobinLive p A
    let v := anoxicRobinDead p A
    let w := anoxicRobinOxygen p
    SolvesGbmPdeSystem p T u v w ∧
      ObeysGbmInitialCond p (fun x ↦ A * Real.cos (robinWaveNumber p.dN p.j p.L * (x - p.L / 2)))
        (fun _ ↦ 0) u v w ∧ ObeysGbmBoundaryCond p T u w ∧
      (∀ x ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T, 0 < u x t ∧ 0 ≤ v x t ∧ u x t + v x t < p.cSat) ∧
      (∀ t ∈ Icc 0 T, -(u 0 t + u p.L t) / p.j < 0) ∧
      (∀ x ∈ Icc 0 p.L, 0 < u x T ∧ 0 ≤ v x T ∧ u x T + v x T < p.cSat) := by
  intro u v w
  set κ := robinWaveNumber p.dN p.j p.L; set lam := anoxicDeathRate p; set μ := anoxicDecayRate p
  have hκ_spec := robinWaveNumber_spec hp.dN_pos hp.j_pos hp.L_pos
  have hlam_pos : 0 < lam := anoxicDeathRate_pos hp.tauD_pos hp.deltaH2_pos
  have hlam_lt : lam < μ := anoxicDeathRate_lt_anoxicDecayRate hp
  have hμ_pos : 0 < μ := anoxicDecayRate_pos hp; have hw_eq : w = fun _ _ ↦ 0 := rfl
  have hu_t : ∀ x t, HasDerivAt (u x) (-μ * u x t) t := fun x t ↦ by
    rw [show u x = fun s ↦ A * Real.exp (-μ * s) * Real.cos (κ * (x - p.L / 2)) from rfl]
    convert (((hasDerivAt_const_mul (-μ)).exp).const_mul A).mul_const
      (Real.cos (κ * (x - p.L / 2))) using 1; dsimp only [u, anoxicRobinLive]; ring
  have hv_t : ∀ x t, HasDerivAt (v x) (lam * u x t) t := fun x t ↦ by
    rw [show v x = fun s ↦ (lam / μ) * A * (1 - Real.exp (-μ * s)) *
        Real.cos (κ * (x - p.L / 2)) from rfl]
    convert (((hasDerivAt_const_mul (-μ)).exp.const_sub 1).const_mul ((lam / μ) * A)).mul_const
      (Real.cos (κ * (x - p.L / 2))) using 1
    dsimp only [u, anoxicRobinLive]
    rw [show anoxicDecayRate p = μ from rfl, show robinWaveNumber p.dN p.j p.L = κ from rfl]
    field_simp [hμ_pos.ne']
  have hu_x : ∀ x t, HasDerivAt (fun x' ↦ u x' t)
      (-κ * A * Real.exp (-μ * t) * Real.sin (κ * (x - p.L / 2))) x := fun x t ↦ by
    rw [show (fun x' ↦ u x' t) = fun x' ↦ (A * Real.exp (-μ * t)) *
        Real.cos (κ * (x' - p.L / 2)) from rfl]
    convert (((hasDerivAt_id' x).sub_const (p.L / 2)).const_mul κ).cos.const_mul
      (A * Real.exp (-μ * t)) using 1; ring
  have hflux_eq : ∀ t, (fun x' ↦ liveCellFlux p u w x' t) =
      fun x' ↦ -p.dN * κ * A * Real.exp (-μ * t) * Real.sin (κ * (x' - p.L / 2)) := fun t ↦ by
    ext x'; rw [liveCellFlux_eq_fickian_of_oxygen_const p u (w0 := 0) (fun _ ↦ rfl),
      (hu_x x' t).deriv]; ring
  have hflux_x : ∀ x t, HasDerivAt (fun x' ↦ liveCellFlux p u w x' t)
      (-p.dN * κ ^ 2 * u x t) x := fun x t ↦ by
    rw [hflux_eq t]
    convert (((hasDerivAt_id' x).sub_const (p.L / 2)).const_mul κ).sin.const_mul
      (-p.dN * κ * A * Real.exp (-μ * t)) using 1; dsimp only [u, anoxicRobinLive]; ring
  have ho2_x : ∀ x t, HasDerivAt (fun x' ↦ p.dO2 * deriv (fun y ↦ w y t) x') 0 x := fun x t ↦ by
    rw [show (fun x' ↦ p.dO2 * deriv (fun y ↦ w y t) x') = fun _ ↦ 0 from by
      ext x'; rw [hw_eq, deriv_const', mul_zero]]; exact hasDerivAt_const x 0
  have hbounds : ∀ x ∈ Icc 0 p.L, ∀ t ∈ Icc 0 T,
      0 < u x t ∧ 0 ≤ v x t ∧ u x t + v x t < p.cSat := fun x hx t ht ↦ by
    have hcos_pos := cos_robinWaveNumber_pos hp.dN_pos hp.j_pos hp.L_pos hx
    have hexp_pos : 0 < Real.exp (-μ * t) := Real.exp_pos _
    have hexp_le : Real.exp (-μ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ_pos.le) ht.1)
    have hweight : Real.exp (-μ * t) + (lam / μ) * (1 - Real.exp (-μ * t)) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right ((div_le_one hμ_pos).mpr hlam_lt.le)
        (sub_nonneg.mpr hexp_le)
      linarith
    have hprod_le : u x t + v x t ≤ A := by
      rw [show u x t + v x t = A * Real.cos (κ * (x - p.L / 2)) *
          (Real.exp (-μ * t) + (lam / μ) * (1 - Real.exp (-μ * t))) from by
        dsimp only [u, v, anoxicRobinLive, anoxicRobinDead]; ring]
      have h1 := mul_le_mul_of_nonneg_left hweight (mul_nonneg hA.1.le hcos_pos.le)
      have h2 : A * Real.cos (κ * (x - p.L / 2)) * 1 ≤ A * 1 := by
        nlinarith [hA.1, Real.cos_le_one (κ * (x - p.L / 2))]
      linarith
    exact ⟨mul_pos (mul_pos hA.1 hexp_pos) hcos_pos,
      mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hlam_pos.le hμ_pos.le) hA.1.le)
        (sub_nonneg.mpr hexp_le)) hcos_pos.le,
      lt_of_le_of_lt hprod_le (lt_trans hA.2 (half_lt_self hp.cSat_pos))⟩
  refine ⟨?_, ?_, ?_, hbounds, ?_, fun x hx ↦ hbounds x hx T (right_mem_Icc.mpr hT)⟩
  · intro x _ t _
    refine ⟨(hu_t x t).differentiableAt, (hv_t x t).differentiableAt,
      (hasDerivAt_const t (0 : ℝ)).differentiableAt, (hu_x x t).differentiableAt,
      (hasDerivAt_const x (0 : ℝ)).differentiableAt, (hflux_x x t).differentiableAt,
      (ho2_x x t).differentiableAt, ?_, ?_, ?_⟩
    · rw [(hu_t x t).deriv, (hflux_x x t).deriv, hw_eq, liveCellReaction_def,
        piecewiseGrowSwitch_zero hp.h1_pos, show μ = p.dN * κ ^ 2 + lam from anoxicDecayRate_def p]
      dsimp only [lam]; rw [anoxicDeathRate_def]; ring
    · rw [(hv_t x t).deriv, hw_eq, deadCellSource_def]; rfl
    · rw [show deriv (w x) t = 0 from by rw [hw_eq, deriv_const'], hw_eq,
        oxygenPdeRhs_eq_zero_of_anoxic p hp.km_pos]
  · intro x _; dsimp only [u, v, w, anoxicRobinLive, anoxicRobinDead, anoxicRobinOxygen, κ]
    exact ⟨by simp [mul_zero, Real.exp_zero], by simp [mul_zero, Real.exp_zero], hw0.symm⟩
  · intro t _; refine ⟨?_, ?_, hw0.symm, hw0.symm⟩
    · rw [congrFun (hflux_eq t) 0]; dsimp only [u, anoxicRobinLive]
      rw [show κ * (0 - p.L / 2) = -(κ * p.L / 2) from by ring, Real.cos_neg, Real.sin_neg,
        hκ_spec.2]; ring
    · rw [congrFun (hflux_eq t) p.L]; dsimp only [u, anoxicRobinLive]
      rw [show κ * (p.L - p.L / 2) = κ * p.L / 2 from by ring, hκ_spec.2]; ring
  · intro t _
    have hexp_pos : 0 < Real.exp (-μ * t) := Real.exp_pos _
    exact boundary_extravasation_neg p hp.j_pos (add_pos
      (mul_pos (mul_pos hA.1 hexp_pos)
        (cos_robinWaveNumber_pos hp.dN_pos hp.j_pos hp.L_pos (left_mem_Icc.mpr hp.L_pos.le)))
      (mul_pos (mul_pos hA.1 hexp_pos)
        (cos_robinWaveNumber_pos hp.dN_pos hp.j_pos hp.L_pos (right_mem_Icc.mpr hp.L_pos.le))))

/-- Explicit Table 1 instantiation of `anoxicRobinSolution_joint_spec` across
`refCalibrationTheta`, `biMapTheta`, and `bcdMapTheta` on $[0, 2]$ ($L = 2\,\mathrm{cm}$) up to
horizon $T = 1$ with amplitude $A = 1 / 4$. -/
theorem anoxicRobinSolution_table1_witnesses :
    ∀ θ ∈ ({refCalibrationTheta, biMapTheta, bcdMapTheta} : Set CalibrationTheta),
      let p := nominalChamberParams 0 θ
      let u := anoxicRobinLive p (1 / 4)
      let v := anoxicRobinDead p (1 / 4)
      let w := anoxicRobinOxygen p
      p.L = 2 ∧ SolvesGbmPdeSystem p 1 u v w ∧
        ObeysGbmInitialCond p
          (fun x ↦ (1 / 4 : ℝ) * Real.cos (robinWaveNumber p.dN p.j p.L * (x - p.L / 2)))
          (fun _ ↦ 0) u v w ∧ ObeysGbmBoundaryCond p 1 u w ∧
        (∀ x ∈ Icc 0 p.L, ∀ t ∈ Icc 0 1, 0 < u x t ∧ 0 ≤ v x t ∧ u x t + v x t < p.cSat) ∧
        (∀ t ∈ Icc 0 1, -(u 0 t + u p.L t) / p.j < 0) ∧
        (∀ x ∈ Icc 0 p.L, 0 < u x 1 ∧ 0 ≤ v x 1 ∧ u x 1 + v x 1 < p.cSat) := by
  intro θ hθ
  have hθ_pos : θ.IsPositive := by
    rcases hθ with rfl | rfl | rfl
    · exact refCalibrationTheta_isPositive
    · exact biMapTheta_isPositive
    · exact bcdMapTheta_isPositive
  have hp := nominalChamberParams_isPhysical le_rfl hθ_pos
  have hL : (nominalChamberParams 0 θ).L = 2 := by
    dsimp only [nominalChamberParams, chamberLengthCm]; norm_num
  have hA : (1 / 4 : ℝ) ∈ Ioo 0 ((nominalChamberParams 0 θ).cSat / 2) := by
    rw [show (nominalChamberParams 0 θ).cSat = 1 from rfl]; norm_num
  exact ⟨hL, anoxicRobinSolution_joint_spec hp rfl zero_le_one hA⟩

end AnoxicRobinSolution

end Papers.arxiv_2509_18998
