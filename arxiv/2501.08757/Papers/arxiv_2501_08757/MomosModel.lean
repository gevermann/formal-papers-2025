

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fasma Diele, Andrew L. Krause, Deborah
   Lacitignola, Carmela Marangi, Angela Monti, Edgardo Villar-Sepúlveda, "Transient Instability
   and Patterns of Reactivity in Diffusive-Chemotaxis Soil Carbon Dynamics", arXiv:2501.08757,
   https://arxiv.org/abs/2501.08757, DOI: https://doi.org/10.1007/s11538-025-01543-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2501_08757.AmplificationBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Two-Compartment Diffusive-Chemotaxis MOMOS Soil Carbon Model

This module formalizes Section 4 (`\label{Sec_patterns}`) of Diele et al., instantiating the
general reaction–diffusion–chemotaxis framework of `LinearStability` and `TransientDynamics` on the
two-compartment MOMOS bacterial biomass and soil organic matter PDE (`\label{eq:model}`).

## Main declarations

- `Papers.arxiv_2501_08757.MomosParameters`,
  `Papers.arxiv_2501_08757.MomosParameters.HasPosKinetics`,
  `Papers.arxiv_2501_08757.MomosParameters.HasPosParams`,
  `Papers.arxiv_2501_08757.MomosParameters.withBeta`,
  `Papers.arxiv_2501_08757.MomosParameters.momosBenchmark`,
  `Papers.arxiv_2501_08757.MomosParameters.toChemotaxisPDE`,
  `Papers.arxiv_2501_08757.MomosParameters.pdeRhsU_toChemotaxisPDE_eq`,
  `Papers.arxiv_2501_08757.MomosParameters.pdeRhsV_toChemotaxisPDE_eq`.
- `Papers.arxiv_2501_08757.MomosParameters.posEquilibU`,
  `Papers.arxiv_2501_08757.MomosParameters.posEquilibV`,
  `Papers.arxiv_2501_08757.MomosParameters.negEquilibU`,
  `Papers.arxiv_2501_08757.MomosParameters.negEquilibV`,
  `Papers.arxiv_2501_08757.MomosParameters.isEquilibrium_iff`,
  `Papers.arxiv_2501_08757.MomosParameters.isEquilibrium_posEquilib`,
  `Papers.arxiv_2501_08757.MomosParameters.eq_posEquilib_of_isEquilibrium_of_pos`.
- `Papers.arxiv_2501_08757.MomosParameters.reactJacobian_posEquilib_eq`,
  `Papers.arxiv_2501_08757.MomosParameters.det_reactJacobian_posEquilib`,
  `Papers.arxiv_2501_08757.MomosParameters.trace_reactJacobian_posEquilib`,
  `Papers.arxiv_2501_08757.MomosParameters.isHomogStable_posEquilib`,
  `Papers.arxiv_2501_08757.MomosParameters.modeJacobian_posEquilib_eq`.
- `Papers.arxiv_2501_08757.MomosParameters.critBeta`,
  `Papers.arxiv_2501_08757.MomosParameters.hasTuringCond_posEquilib_iff_chemCond`,
  `Papers.arxiv_2501_08757.MomosParameters.hasTuringCond_posEquilib_iff_critBeta_lt`,
  `Papers.arxiv_2501_08757.MomosParameters.exists_unstable_mode_posEquilib_iff`,
  `Papers.arxiv_2501_08757.MomosParameters.isHurwitzStable_modeJacobian_of_lt_critBeta`,
  `Papers.arxiv_2501_08757.MomosParameters.no_turing_at_beta_zero`.
- `Papers.arxiv_2501_08757.MomosParameters.reactivityThresholdBeta`,
  `Papers.arxiv_2501_08757.MomosParameters.hermitianDispersionQuadCoeff_posEquilib_lt_zero_iff`,
  `Papers.arxiv_2501_08757.MomosParameters.isReactive_reactJacobian_posEquilib_iff`,
  `Papers.arxiv_2501_08757.MomosParameters.isReactive_reactJacobian_posEquilib_iff_rpow`,
  `Papers.arxiv_2501_08757.MomosParameters.not_exists_reactive_mode_of_momosCase3`,
  `Papers.arxiv_2501_08757.MomosParameters.exists_reactive_mode_posEquilib_iff`,
  `Papers.arxiv_2501_08757.MomosParameters.exists_stable_reactive_mode_of_momosCase1`, and
  parametric comparative-statics monotonicity theorems in `q`, `c`, `D_u`, and `D_v`.
- `Papers.arxiv_2501_08757.heterogeneity1D`, `Papers.arxiv_2501_08757.squareDomain`,
  `Papers.arxiv_2501_08757.heterogeneity2D`,
  `Papers.arxiv_2501_08757.heterogeneity1D_eq_zero_of_const`,
  `Papers.arxiv_2501_08757.heterogeneity2D_eq_zero_of_const`,
  `Papers.arxiv_2501_08757.heterogeneity1D_cos_eq`, and
  `Papers.arxiv_2501_08757.momosParameters_nonvacuous_intended`.

## Source correspondence

- `main_arxiv.tex`, Section `\label{Sec_patterns}` (lines
  538–621), Section `\label{Sec_Discussion}` (lines 975, 983):
  - `\label{eq:model}`: `MomosParameters`, `toChemotaxisPDE`, `pdeRhsU_toChemotaxisPDE_eq`,
    `pdeRhsV_toChemotaxisPDE_eq`.
  - Lines 552–574: `posEquilibU`, `posEquilibV`, `negEquilibU`, `negEquilibV`,
    `isEquilibrium_iff`, `reactJacobian_posEquilib_eq`, `isHomogStable_posEquilib`.
  - `\label{eq:chem_cond_momos}` & `\label{bifurcation_curve}`: `critBeta`,
    `hasTuringCond_posEquilib_iff_chemCond`, `hasTuringCond_posEquilib_iff_critBeta_lt`,
    `no_turing_at_beta_zero`.
  - Lines 588–610: `modeJacobian_posEquilib_eq`, `reactivityThresholdBeta`,
    `exists_reactive_mode_posEquilib_iff`, comparative statics in `q`, `c`, `D_u`, `D_v`.
  - `\label{heterogeneity_functional}`: `heterogeneity1D`, `squareDomain`, `heterogeneity2D`,
    `heterogeneity1D_cos_eq`.
-/

@[expose] public section

noncomputable section

open InnerProductSpace Laplacian Gradient Filter Set MeasureTheory
open scoped InnerProductSpace Topology Gradient Interval

namespace Papers.arxiv_2501_08757

/-! ### 1. MOMOS Parameter Carrier and Reduction to `ChemotaxisPDE` (`\label{eq:model}`) -/

/-- Parameters of the simplified two-compartment diffusive–chemotaxis MOMOS soil carbon model
(`Du`, `Dv`: diffusion rates of biomass `u` and soil organic matter `v`;
`beta`: chemotactic sensitivity; `k1`: microbial mortality rate; `k2`: carbon degradation rate;
`q`: metabolic quotient; `c`: soil carbon input). -/
@[ext]
structure MomosParameters where
  /-- Diffusion coefficient `D_u` of microbial biomass `u`. -/
  Du : ℝ
  /-- Diffusion coefficient `D_v` of soil organic matter `v`. -/
  Dv : ℝ
  /-- Chemotactic sensitivity `β`. -/
  beta : ℝ
  /-- Microbial mortality rate `k₁`. -/
  k1 : ℝ
  /-- Soil carbon degradation rate `k₂`. -/
  k2 : ℝ
  /-- Metabolic quotient `q`. -/
  q : ℝ
  /-- Soil organic carbon input rate `c`. -/
  c : ℝ

namespace MomosParameters

/-- Replace the chemotactic sensitivity parameter `β` while keeping all other parameters fixed. -/
def withBeta (M : MomosParameters) (β : ℝ) : MomosParameters :=
  { M with beta := β }

theorem withBeta_def (M : MomosParameters) (β : ℝ) :
    M.withBeta β = { M with beta := β } := by rfl

@[simp, grind =] theorem withBeta_Du (M : MomosParameters) (β : ℝ) :
    (M.withBeta β).Du = M.Du := by rfl
@[simp, grind =] theorem withBeta_Dv (M : MomosParameters) (β : ℝ) :
    (M.withBeta β).Dv = M.Dv := by rfl
@[simp, grind =] theorem withBeta_beta (M : MomosParameters) (β : ℝ) :
    (M.withBeta β).beta = β := by rfl
@[simp, grind =] theorem withBeta_k1 (M : MomosParameters) (β : ℝ) :
    (M.withBeta β).k1 = M.k1 := by rfl
@[simp, grind =] theorem withBeta_k2 (M : MomosParameters) (β : ℝ) :
    (M.withBeta β).k2 = M.k2 := by rfl
@[simp, grind =] theorem withBeta_q (M : MomosParameters) (β : ℝ) :
    (M.withBeta β).q = M.q := by rfl
@[simp, grind =] theorem withBeta_c (M : MomosParameters) (β : ℝ) :
    (M.withBeta β).c = M.c := by rfl

@[simp]
theorem withBeta_withBeta (M : MomosParameters) (β₁ β₂ : ℝ) :
    (M.withBeta β₁).withBeta β₂ = M.withBeta β₂ := by rfl

/-- Benchmark MOMOS parameter family with `D_u = D_v = 0.6`, `k₁ = 0.4`, `k₂ = 0.6`, and `c = 0.8`,
parameterized by `(q, β)`. -/
def momosBenchmark (q β : ℝ) : MomosParameters :=
  ⟨3 / 5, 3 / 5, β, 2 / 5, 3 / 5, q, 4 / 5⟩

theorem momosBenchmark_def (q β : ℝ) :
    momosBenchmark q β = ⟨3 / 5, 3 / 5, β, 2 / 5, 3 / 5, q, 4 / 5⟩ := by rfl

@[simp, grind =] theorem momosBenchmark_Du (q β : ℝ) : (momosBenchmark q β).Du = 3 / 5 := by rfl
@[simp, grind =] theorem momosBenchmark_Dv (q β : ℝ) : (momosBenchmark q β).Dv = 3 / 5 := by rfl
@[simp, grind =] theorem momosBenchmark_beta (q β : ℝ) : (momosBenchmark q β).beta = β := by rfl
@[simp, grind =] theorem momosBenchmark_k1 (q β : ℝ) : (momosBenchmark q β).k1 = 2 / 5 := by rfl
@[simp, grind =] theorem momosBenchmark_k2 (q β : ℝ) : (momosBenchmark q β).k2 = 3 / 5 := by rfl
@[simp, grind =] theorem momosBenchmark_q (q β : ℝ) : (momosBenchmark q β).q = q := by rfl
@[simp, grind =] theorem momosBenchmark_c (q β : ℝ) : (momosBenchmark q β).c = 4 / 5 := by rfl

/-- Positivity of the diffusion and kinetic parameters `D_u, D_v, k₁, k₂, q, c > 0`, allowing
`β = 0` or general `β : ℝ`. -/
def HasPosKinetics (M : MomosParameters) : Prop :=
  0 < M.Du ∧ 0 < M.Dv ∧ 0 < M.k1 ∧ 0 < M.k2 ∧ 0 < M.q ∧ 0 < M.c

theorem hasPosKinetics_def (M : MomosParameters) :
    M.HasPosKinetics = (0 < M.Du ∧ 0 < M.Dv ∧ 0 < M.k1 ∧ 0 < M.k2 ∧ 0 < M.q ∧ 0 < M.c) := by
  rfl

@[simp, grind =]
theorem hasPosKinetics_iff {M : MomosParameters} :
    M.HasPosKinetics ↔ 0 < M.Du ∧ 0 < M.Dv ∧ 0 < M.k1 ∧ 0 < M.k2 ∧ 0 < M.q ∧ 0 < M.c := by
  rfl

/-- Positivity of all MOMOS model parameters (`D_u, D_v, k₁, k₂, q, c > 0`), including `0 < β`. -/
def HasPosParams (M : MomosParameters) : Prop :=
  M.HasPosKinetics ∧ 0 < M.beta

theorem hasPosParams_def (M : MomosParameters) :
    M.HasPosParams = (M.HasPosKinetics ∧ 0 < M.beta) := by rfl

@[simp, grind =]
theorem hasPosParams_iff {M : MomosParameters} :
    M.HasPosParams ↔ M.HasPosKinetics ∧ 0 < M.beta := by rfl

theorem HasPosParams.hasPosKinetics {M : MomosParameters} (h : M.HasPosParams) :
    M.HasPosKinetics := h.1

theorem hasPosKinetics_withBeta {M : MomosParameters} (h : M.HasPosKinetics) (β : ℝ) :
    (M.withBeta β).HasPosKinetics := h

theorem hasPosParams_withBeta {M : MomosParameters} (h : M.HasPosKinetics) {β : ℝ} (hβ : 0 < β) :
    (M.withBeta β).HasPosParams := ⟨h, hβ⟩

theorem hasPosKinetics_momosBenchmark {q : ℝ} (hq : 0 < q) (β : ℝ) :
    (momosBenchmark q β).HasPosKinetics := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hq, by norm_num⟩

theorem hasPosParams_momosBenchmark {q β : ℝ} (hq : 0 < q) (hβ : 0 < β) :
    (momosBenchmark q β).HasPosParams :=
  ⟨hasPosKinetics_momosBenchmark hq β, hβ⟩

/-- Canonical realization of `M : MomosParameters` as a `ChemotaxisPDE` with linear chemotactic
sensitivity `ℓ(u) = u` and MOMOS reaction kinetics. -/
def toChemotaxisPDE (M : MomosParameters) : ChemotaxisPDE where
  Du := M.Du
  Dv := M.Dv
  beta := M.beta
  f u v := -M.k1 * u - M.q * u ^ 2 + M.k2 * v
  g u v := M.k1 * u - M.k2 * v + M.c
  ell := id

theorem toChemotaxisPDE_def (M : MomosParameters) :
    M.toChemotaxisPDE =
      ⟨M.Du, M.Dv, M.beta, (fun u v ↦ -M.k1 * u - M.q * u ^ 2 + M.k2 * v),
        (fun u v ↦ M.k1 * u - M.k2 * v + M.c), id⟩ := by rfl

@[simp, grind =] theorem toChemotaxisPDE_Du (M : MomosParameters) :
    M.toChemotaxisPDE.Du = M.Du := by rfl
@[simp, grind =] theorem toChemotaxisPDE_Dv (M : MomosParameters) :
    M.toChemotaxisPDE.Dv = M.Dv := by rfl
@[simp, grind =] theorem toChemotaxisPDE_beta (M : MomosParameters) :
    M.toChemotaxisPDE.beta = M.beta := by rfl
@[simp, grind =] theorem toChemotaxisPDE_f (M : MomosParameters) (u v : ℝ) :
    M.toChemotaxisPDE.f u v = -M.k1 * u - M.q * u ^ 2 + M.k2 * v := by rfl
@[simp, grind =] theorem toChemotaxisPDE_g (M : MomosParameters) (u v : ℝ) :
    M.toChemotaxisPDE.g u v = M.k1 * u - M.k2 * v + M.c := by rfl
@[simp, grind =] theorem toChemotaxisPDE_ell (M : MomosParameters) (u : ℝ) :
    M.toChemotaxisPDE.ell u = u := by rfl

theorem hasPosDiff_toChemotaxisPDE {M : MomosParameters} (h : M.HasPosKinetics) :
    M.toChemotaxisPDE.HasPosDiff :=
  ⟨h.1, h.2.1⟩

theorem hasPosParams_toChemotaxisPDE {M : MomosParameters} (h : M.HasPosParams) :
    M.toChemotaxisPDE.HasPosParams :=
  ⟨h.1.1, h.1.2.1, h.2⟩

/-- Explicit MOMOS PDE right-hand side for the microbial biomass `u`. -/
theorem pdeRhsU_toChemotaxisPDE_eq (M : MomosParameters) (u v : Space2D → ℝ) (x : Space2D) :
    M.toChemotaxisPDE.pdeRhsU u v x =
      M.Du * Δ u x - M.beta * chemotaxisDiv (fun y ↦ u y • ∇ v y) x -
        M.k1 * u x - M.q * (u x) ^ 2 + M.k2 * v x := by
  rw [ChemotaxisPDE.pdeRhsU_def, toChemotaxisPDE_Du, toChemotaxisPDE_beta, toChemotaxisPDE_f]
  have hflux : chemotaxisFlux M.toChemotaxisPDE.ell u v = fun y ↦ u y • ∇ v y := by
    ext y i; rfl
  rw [hflux]
  ring

/-- Explicit MOMOS PDE right-hand side for the soil organic carbon `v`. -/
theorem pdeRhsV_toChemotaxisPDE_eq (M : MomosParameters) (u v : Space2D → ℝ) (x : Space2D) :
    M.toChemotaxisPDE.pdeRhsV u v x =
      M.Dv * Δ v x + M.k1 * u x - M.k2 * v x + M.c := by
  rw [ChemotaxisPDE.pdeRhsV_def, toChemotaxisPDE_Dv, toChemotaxisPDE_g]
  ring

/-! ### 2. Homogeneous Equilibria, `J₀`, and Unconditional Homogeneous Stability -/

/-- Positive homogeneous equilibrium biomass component `u₀ = √(c / q)`. -/
def posEquilibU (M : MomosParameters) : ℝ :=
  Real.sqrt (M.c / M.q)

theorem posEquilibU_def (M : MomosParameters) :
    M.posEquilibU = Real.sqrt (M.c / M.q) := by rfl

/-- Positive equilibrium soil carbon component `v₀ = (k₁ / k₂) √(c / q) + c / k₂`. -/
def posEquilibV (M : MomosParameters) : ℝ :=
  M.k1 / M.k2 * Real.sqrt (M.c / M.q) + M.c / M.k2

theorem posEquilibV_def (M : MomosParameters) :
    M.posEquilibV = M.k1 / M.k2 * Real.sqrt (M.c / M.q) + M.c / M.k2 := by rfl

/-- Negative equilibrium biomass component `u₁ = -√(c / q)`. -/
def negEquilibU (M : MomosParameters) : ℝ :=
  -Real.sqrt (M.c / M.q)

theorem negEquilibU_def (M : MomosParameters) :
    M.negEquilibU = -Real.sqrt (M.c / M.q) := by rfl

/-- Second component `v₁ = -(k₁ / k₂) √(c / q) + c / k₂` of the negative equilibrium. -/
def negEquilibV (M : MomosParameters) : ℝ :=
  -(M.k1 / M.k2) * Real.sqrt (M.c / M.q) + M.c / M.k2

theorem negEquilibV_def (M : MomosParameters) :
    M.negEquilibV = -(M.k1 / M.k2) * Real.sqrt (M.c / M.q) + M.c / M.k2 := by rfl

theorem posEquilibU_pos {M : MomosParameters} (h : M.HasPosKinetics) : 0 < M.posEquilibU := by
  rw [posEquilibU_def]
  exact Real.sqrt_pos.mpr (div_pos h.2.2.2.2.2 h.2.2.2.2.1)

theorem posEquilibV_pos {M : MomosParameters} (h : M.HasPosKinetics) : 0 < M.posEquilibV := by
  rw [posEquilibV_def]
  have h1 : 0 ≤ M.k1 / M.k2 * Real.sqrt (M.c / M.q) :=
    mul_nonneg (div_pos h.2.2.1 h.2.2.2.1).le (Real.sqrt_nonneg _)
  have h2 : 0 < M.c / M.k2 := div_pos h.2.2.2.2.2 h.2.2.2.1
  linarith

theorem negEquilibU_neg {M : MomosParameters} (h : M.HasPosKinetics) : M.negEquilibU < 0 := by
  rw [negEquilibU_def]
  exact neg_lt_zero.mpr (by simpa [posEquilibU_def] using posEquilibU_pos h)

theorem posEquilibV_eq_formula {M : MomosParameters} (h : M.HasPosKinetics) :
    M.posEquilibV = M.posEquilibU * (M.q * M.posEquilibU + M.k1) / M.k2 := by
  rw [posEquilibU_def, posEquilibV_def]
  have hsq : M.q * Real.sqrt (M.c / M.q) ^ 2 = M.c := by
    rw [Real.sq_sqrt (div_pos h.2.2.2.2.2 h.2.2.2.2.1).le]
    field_simp [h.2.2.2.2.1.ne']
  field_simp [h.2.2.2.1.ne']
  linear_combination -hsq

theorem negEquilibV_eq_formula {M : MomosParameters} (h : M.HasPosKinetics) :
    M.negEquilibV = M.negEquilibU * (M.q * M.negEquilibU + M.k1) / M.k2 := by
  rw [negEquilibU_def, negEquilibV_def]
  have hsq : M.q * Real.sqrt (M.c / M.q) ^ 2 = M.c := by
    rw [Real.sq_sqrt (div_pos h.2.2.2.2.2 h.2.2.2.2.1).le]
    field_simp [h.2.2.2.2.1.ne']
  field_simp [h.2.2.2.1.ne']
  linear_combination -hsq

/-- Exact classification of homogeneous equilibria `(u, v)`: under positive kinetics,
the equilibria are precisely `(u₀, v₀)` and `(u₁, v₁)`. -/
theorem isEquilibrium_iff {M : MomosParameters} (h : M.HasPosKinetics) (u v : ℝ) :
    M.toChemotaxisPDE.IsEquilibrium u v ↔
      (u = M.posEquilibU ∧ v = M.posEquilibV) ∨
        (u = M.negEquilibU ∧ v = M.negEquilibV) := by
  have hk2 : M.k2 ≠ 0 := h.2.2.2.1.ne'
  have hq : M.q ≠ 0 := h.2.2.2.2.1.ne'
  have hc_q : 0 ≤ M.c / M.q := (div_pos h.2.2.2.2.2 h.2.2.2.2.1).le
  rw [ChemotaxisPDE.isEquilibrium_iff, toChemotaxisPDE_f, toChemotaxisPDE_g]
  constructor
  · rintro ⟨hf, hg⟩
    have hv : v = (M.k1 * u + M.c) / M.k2 := by
      have : M.k2 * v = M.k1 * u + M.c := by linarith
      field_simp [hk2]
      linarith
    have hu_sq : u ^ 2 = M.c / M.q := by
      have hsum : -M.q * u ^ 2 + M.c = 0 := by linarith
      field_simp [hq]
      linarith
    have hu_cases : u = M.posEquilibU ∨ u = M.negEquilibU := by
      rw [posEquilibU_def, negEquilibU_def]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hu_sq, Real.sq_sqrt hc_q])
    rcases hu_cases with rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      rw [hv, posEquilibU_def, posEquilibV_def]
      ring
    · right
      refine ⟨rfl, ?_⟩
      rw [hv, negEquilibU_def, negEquilibV_def]
      ring
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [posEquilibU_def, posEquilibV_def]
      have h1 : M.q * Real.sqrt (M.c / M.q) ^ 2 = M.c := by
        rw [Real.sq_sqrt hc_q]; field_simp [hq]
      refine ⟨?_, ?_⟩ <;> field_simp [hk2] <;> nlinarith
    · rw [negEquilibU_def, negEquilibV_def]
      have h1 : M.q * Real.sqrt (M.c / M.q) ^ 2 = M.c := by
        rw [Real.sq_sqrt hc_q]; field_simp [hq]
      refine ⟨?_, ?_⟩ <;> field_simp [hk2] <;> nlinarith

theorem isEquilibrium_posEquilib {M : MomosParameters} (h : M.HasPosKinetics) :
    M.toChemotaxisPDE.IsEquilibrium M.posEquilibU M.posEquilibV :=
  (isEquilibrium_iff h _ _).mpr (Or.inl ⟨rfl, rfl⟩)

theorem isEquilibrium_negEquilib {M : MomosParameters} (h : M.HasPosKinetics) :
    M.toChemotaxisPDE.IsEquilibrium M.negEquilibU M.negEquilibV :=
  (isEquilibrium_iff h _ _).mpr (Or.inr ⟨rfl, rfl⟩)

/-- Uniqueness of the positive homogeneous equilibrium `P₀ = (u₀, v₀)`. -/
theorem eq_posEquilib_of_isEquilibrium_of_pos {M : MomosParameters} (h : M.HasPosKinetics)
    {u v : ℝ} (hu : 0 < u) (heq : M.toChemotaxisPDE.IsEquilibrium u v) :
    u = M.posEquilibU ∧ v = M.posEquilibV := by
  rcases (isEquilibrium_iff h u v).mp heq with hpos | ⟨rfl, _⟩
  · exact hpos
  · exact absurd (hu.trans (negEquilibU_neg h)) (lt_irrefl _)

private lemma mul_sqrt_div_self {c q : ℝ} (hq : 0 < q) :
    q * Real.sqrt (c / q) = Real.sqrt (c * q) := by
  have heq : Real.sqrt (q ^ 2 * (c / q)) = Real.sqrt (c * q) := by
    congr 1; field_simp [hq.ne']
  rw [← heq, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.le]

/-- Exact reaction Jacobian `J₀` evaluated at `P₀` under positive kinetics. -/
theorem reactJacobian_posEquilib_eq {M : MomosParameters} (h : M.HasPosKinetics) :
    M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV =
      !![-M.k1 - 2 * Real.sqrt (M.c * M.q), M.k2; M.k1, -M.k2] := by
  have hfu : HasDerivAt (fun s ↦ M.toChemotaxisPDE.f s M.posEquilibV)
      (-M.k1 - 2 * M.q * M.posEquilibU) M.posEquilibU := by
    have heq : (fun s : ℝ ↦ M.toChemotaxisPDE.f s M.posEquilibV) =
        fun s ↦ -M.k1 * s - M.q * s ^ 2 + M.k2 * M.posEquilibV := rfl
    rw [heq]
    have h1 : HasDerivAt (fun s : ℝ ↦ -M.k1 * s) (-M.k1) M.posEquilibU := by
      simpa using (hasDerivAt_id M.posEquilibU).const_mul (-M.k1)
    have h2 : HasDerivAt (fun s : ℝ ↦ M.q * s ^ 2) (2 * M.q * M.posEquilibU) M.posEquilibU := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * M.posEquilibU ^ 1) M.posEquilibU :=
        hasDerivAt_pow 2 M.posEquilibU
      simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using hp.const_mul M.q
    exact ((h1.sub h2).add (hasDerivAt_const M.posEquilibU (M.k2 * M.posEquilibV))).congr_deriv
      (by ring)
  have hfv : HasDerivAt (fun t ↦ M.toChemotaxisPDE.f M.posEquilibU t) M.k2 M.posEquilibV := by
    have heq : (fun t : ℝ ↦ M.toChemotaxisPDE.f M.posEquilibU t) =
        fun t ↦ -M.k1 * M.posEquilibU - M.q * M.posEquilibU ^ 2 + M.k2 * t := rfl
    rw [heq]
    have h2 : HasDerivAt (fun t : ℝ ↦ M.k2 * t) M.k2 M.posEquilibV := by
      simpa using (hasDerivAt_id M.posEquilibV).const_mul M.k2
    exact ((hasDerivAt_const M.posEquilibV
      (-M.k1 * M.posEquilibU - M.q * M.posEquilibU ^ 2)).add h2).congr_deriv (by ring)
  have hgu : HasDerivAt (fun s ↦ M.toChemotaxisPDE.g s M.posEquilibV) M.k1 M.posEquilibU := by
    have heq : (fun s : ℝ ↦ M.toChemotaxisPDE.g s M.posEquilibV) =
        fun s ↦ M.k1 * s - M.k2 * M.posEquilibV + M.c := rfl
    rw [heq]
    have h1 : HasDerivAt (fun s : ℝ ↦ M.k1 * s) M.k1 M.posEquilibU := by
      simpa using (hasDerivAt_id M.posEquilibU).const_mul M.k1
    exact ((h1.sub (hasDerivAt_const M.posEquilibU (M.k2 * M.posEquilibV))).add
      (hasDerivAt_const M.posEquilibU M.c)).congr_deriv (by ring)
  have hgv : HasDerivAt (fun t ↦ M.toChemotaxisPDE.g M.posEquilibU t) (-M.k2) M.posEquilibV := by
    have heq : (fun t : ℝ ↦ M.toChemotaxisPDE.g M.posEquilibU t) =
        fun t ↦ M.k1 * M.posEquilibU - M.k2 * t + M.c := rfl
    rw [heq]
    have h2 : HasDerivAt (fun t : ℝ ↦ M.k2 * t) M.k2 M.posEquilibV := by
      simpa using (hasDerivAt_id M.posEquilibV).const_mul M.k2
    exact (((hasDerivAt_const M.posEquilibV (M.k1 * M.posEquilibU)).sub h2).add
      (hasDerivAt_const M.posEquilibV M.c)).congr_deriv (by ring)
  rw [ChemotaxisPDE.reactJacobian_eq_of_hasDerivAt hfu hfv hgu hgv]
  have hqu : M.q * M.posEquilibU = Real.sqrt (M.c * M.q) := by
    rw [posEquilibU_def]
    exact mul_sqrt_div_self h.2.2.2.2.1
  have hqu' : M.q * M.posEquilibU = Real.sqrt (M.q * M.c) := by rw [hqu, mul_comm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  nlinarith [hqu, hqu']

theorem reactJacobian_posEquilib_zero_zero {M : MomosParameters} (h : M.HasPosKinetics) :
    M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV 0 0 =
      -M.k1 - 2 * Real.sqrt (M.c * M.q) := by
  rw [reactJacobian_posEquilib_eq h]; simp

theorem reactJacobian_posEquilib_zero_one {M : MomosParameters} (h : M.HasPosKinetics) :
    M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV 0 1 = M.k2 := by
  rw [reactJacobian_posEquilib_eq h]; simp

theorem reactJacobian_posEquilib_one_zero {M : MomosParameters} (h : M.HasPosKinetics) :
    M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV 1 0 = M.k1 := by
  rw [reactJacobian_posEquilib_eq h]; simp

theorem reactJacobian_posEquilib_one_one {M : MomosParameters} (h : M.HasPosKinetics) :
    M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV 1 1 = -M.k2 := by
  rw [reactJacobian_posEquilib_eq h]; simp

theorem det_reactJacobian_posEquilib {M : MomosParameters} (h : M.HasPosKinetics) :
    (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).det =
      2 * M.k2 * Real.sqrt (M.c * M.q) := by
  rw [Matrix.det_fin_two, reactJacobian_posEquilib_zero_zero h,
    reactJacobian_posEquilib_zero_one h, reactJacobian_posEquilib_one_zero h,
    reactJacobian_posEquilib_one_one h]
  ring

theorem trace_reactJacobian_posEquilib {M : MomosParameters} (h : M.HasPosKinetics) :
    (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).trace =
      -2 * Real.sqrt (M.c * M.q) - M.k1 - M.k2 := by
  rw [Matrix.trace_fin_two, reactJacobian_posEquilib_zero_zero h,
    reactJacobian_posEquilib_one_one h]
  ring

/-- Unconditional homogeneous linear stability of `P₀`: `tr(J₀) < 0` and
`det(J₀) > 0` for all positive kinetic parameters, regardless of `D_u`, `D_v`, and `β`. -/
theorem isHomogStable_posEquilib {M : MomosParameters} (h : M.HasPosKinetics) :
    M.toChemotaxisPDE.IsHomogStable M.posEquilibU M.posEquilibV := by
  rw [ChemotaxisPDE.isHomogStable_iff, reactJacobian_posEquilib_zero_zero h,
    reactJacobian_posEquilib_zero_one h, reactJacobian_posEquilib_one_zero h,
    reactJacobian_posEquilib_one_one h]
  have hs : 0 < Real.sqrt (M.c * M.q) := Real.sqrt_pos.mpr (mul_pos h.2.2.2.2.2 h.2.2.2.2.1)
  refine ⟨?_, ?_⟩
  · linarith [h.2.2.1, h.2.2.2.1]
  · nlinarith [h.2.2.2.1, hs]

/-- Explicit MOMOS spatial mode Jacobian `J_k` at `P₀` under positive kinetics. -/
theorem modeJacobian_posEquilib_eq {M : MomosParameters} (h : M.HasPosKinetics) (k2 : ℝ) :
    M.toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV k2 =
      !![-M.k1 - 2 * Real.sqrt (M.c * M.q) - k2 * M.Du,
          M.k2 + k2 * M.beta * Real.sqrt (M.c / M.q);
         M.k1, -M.k2 - k2 * M.Dv] := by
  rw [ChemotaxisPDE.modeJacobian_def, reactJacobian_posEquilib_eq h,
    ChemotaxisPDE.diffChemotaxisMat_def, toChemotaxisPDE_Du, toChemotaxisPDE_Dv,
    toChemotaxisPDE_beta, toChemotaxisPDE_ell, posEquilibU_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp; ring

/-! ### 3. Critical Chemotactic Bifurcation Curve (`\label{bifurcation_curve}`) -/

/-- Critical chemotactic sensitivity `β_c` above which
the positive homogeneous equilibrium `P₀` undergoes a chemotaxis-driven Turing instability. -/
def critBeta (M : MomosParameters) : ℝ :=
  Real.sqrt M.q / (M.k1 * Real.sqrt M.c) *
    (M.Du * M.k2 + M.Dv * M.k1 + 2 * M.Dv * Real.sqrt (M.c * M.q) +
      Real.sqrt (8 * M.Du * M.Dv * M.k2 * Real.sqrt (M.c * M.q)))

theorem critBeta_def (M : MomosParameters) :
    M.critBeta =
      Real.sqrt M.q / (M.k1 * Real.sqrt M.c) *
        (M.Du * M.k2 + M.Dv * M.k1 + 2 * M.Dv * Real.sqrt (M.c * M.q) +
          Real.sqrt (8 * M.Du * M.Dv * M.k2 * Real.sqrt (M.c * M.q))) := by rfl

theorem critBeta_pos {M : MomosParameters} (h : M.HasPosKinetics) : 0 < M.critBeta := by
  obtain ⟨hDu, hDv, hk1, hk2, hq, hc⟩ := (hasPosKinetics_iff).mp h
  rw [critBeta_def]
  have hs1 : 0 < Real.sqrt (M.c * M.q) := Real.sqrt_pos.mpr (mul_pos hc hq)
  positivity

private lemma sqrt_eight_eq_two_mul_sqrt_two (x : ℝ) :
    Real.sqrt (8 * x) = 2 * Real.sqrt (2 * x) := by
  rw [show 8 * x = 2 ^ 2 * (2 * x) by ring, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]

/-- Exact factorization of the MOMOS Turing instability margin in terms of `β - β_c`. -/
theorem turingMargin_eq {M : MomosParameters} (h : M.HasPosKinetics) :
    M.toChemotaxisPDE.dispersionA M.posEquilibU M.posEquilibV +
        M.toChemotaxisPDE.beta *
          M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV 1 0 *
          M.toChemotaxisPDE.ell M.posEquilibU -
        2 * Real.sqrt (M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv *
          (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).det) =
      M.k1 * Real.sqrt (M.c / M.q) * (M.beta - M.critBeta) := by
  obtain ⟨hDu, hDv, hk1, hk2, hq, hc⟩ := (hasPosKinetics_iff).mp h
  rw [ChemotaxisPDE.dispersionA_def, det_reactJacobian_posEquilib h,
    reactJacobian_posEquilib_zero_zero h, reactJacobian_posEquilib_one_zero h,
    reactJacobian_posEquilib_one_one h, toChemotaxisPDE_Du, toChemotaxisPDE_Dv,
    toChemotaxisPDE_beta, toChemotaxisPDE_ell, posEquilibU_def, critBeta_def]
  have hsq : Real.sqrt (M.c / M.q) = Real.sqrt M.c / Real.sqrt M.q := Real.sqrt_div hc.le M.q
  have hsq_pos : 0 < Real.sqrt M.q := Real.sqrt_pos.mpr hq
  have hsc_pos : 0 < Real.sqrt M.c := Real.sqrt_pos.mpr hc
  have hrt : 2 * Real.sqrt (M.Du * M.Dv * (2 * M.k2 * Real.sqrt (M.c * M.q))) =
      Real.sqrt (8 * M.Du * M.Dv * M.k2 * Real.sqrt (M.c * M.q)) := by
    rw [show 8 * M.Du * M.Dv * M.k2 * Real.sqrt (M.c * M.q) =
      8 * (M.Du * M.Dv * M.k2 * Real.sqrt (M.c * M.q)) by ring,
      sqrt_eight_eq_two_mul_sqrt_two]
    congr 2
    ring
  rw [hrt, hsq]
  field_simp [hk1.ne', hsq_pos.ne', hsc_pos.ne']
  ring

/-- Exact algebraic equivalence for the MOMOS Turing instability condition at `P₀`. -/
theorem hasTuringCond_posEquilib_iff_chemCond {M : MomosParameters} (h : M.HasPosKinetics) :
    M.toChemotaxisPDE.HasTuringCond M.posEquilibU M.posEquilibV ↔
      2 * Real.sqrt (2 * M.Du * M.Dv * M.k2 * Real.sqrt (M.c * M.q)) <
        -M.Du * M.k2 - M.Dv * (M.k1 + 2 * Real.sqrt (M.c * M.q)) +
          M.k1 * M.beta * Real.sqrt (M.c / M.q) := by
  rw [ChemotaxisPDE.hasTuringCond_iff, ChemotaxisPDE.dispersionA_def,
    det_reactJacobian_posEquilib h, reactJacobian_posEquilib_zero_zero h,
    reactJacobian_posEquilib_one_zero h, reactJacobian_posEquilib_one_one h,
    toChemotaxisPDE_Du, toChemotaxisPDE_Dv, toChemotaxisPDE_beta, toChemotaxisPDE_ell,
    posEquilibU_def]
  have h1 : M.Du * M.Dv * (2 * M.k2 * Real.sqrt (M.c * M.q)) =
      2 * M.Du * M.Dv * M.k2 * Real.sqrt (M.c * M.q) := by ring
  have h2 : M.Du * (-M.k2) + M.Dv * (-M.k1 - 2 * Real.sqrt (M.c * M.q)) +
      M.beta * M.k1 * Real.sqrt (M.c / M.q) =
      -M.Du * M.k2 - M.Dv * (M.k1 + 2 * Real.sqrt (M.c * M.q)) +
        M.k1 * M.beta * Real.sqrt (M.c / M.q) := by ring
  rw [h1, h2]

/-- **MOMOS Turing bifurcation curve equivalence**:
under positive kinetics, `P₀` satisfies the Turing instability condition iff `β_c < β`. -/
theorem hasTuringCond_posEquilib_iff_critBeta_lt {M : MomosParameters} (h : M.HasPosKinetics) :
    M.toChemotaxisPDE.HasTuringCond M.posEquilibU M.posEquilibV ↔ M.critBeta < M.beta := by
  obtain ⟨_, _, hk1, _, hq, hc⟩ := (hasPosKinetics_iff).mp h
  have hfac_pos : 0 < M.k1 * Real.sqrt (M.c / M.q) := by positivity
  rw [ChemotaxisPDE.hasTuringCond_iff, ← sub_pos, turingMargin_eq h,
    mul_pos_iff_of_pos_left hfac_pos, sub_pos]

/-- Existence of an unstable spatial mode about `P₀` under positive kinetics iff `β_c < β`. -/
theorem exists_unstable_mode_posEquilib_iff {M : MomosParameters} (h : M.HasPosKinetics) :
    (∃ k : ℝ, 0 < k ∧
        0 < (M.toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV (k ^ 2)).spectralAbscissa) ↔
      M.critBeta < M.beta := by
  rw [ChemotaxisPDE.exists_unstable_mode_iff_turingCond (hasPosDiff_toChemotaxisPDE h)
    (isHomogStable_posEquilib h), hasTuringCond_posEquilib_iff_critBeta_lt h]

/-- Subcritical asymptotic stability: when `β < β_c`, every spatial mode `J_k` (`k² ≥ 0`)
around `P₀` is Hurwitz stable. -/
theorem isHurwitzStable_modeJacobian_of_lt_critBeta {M : MomosParameters} (h : M.HasPosKinetics)
    (hβ : M.beta < M.critBeta) {k2 : ℝ} (hk : 0 ≤ k2) :
    (M.toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV k2).IsHurwitzStable := by
  obtain ⟨_, _, hk1, _, hq, hc⟩ := (hasPosKinetics_iff).mp h
  have hfac_pos : 0 < M.k1 * Real.sqrt (M.c / M.q) := by positivity
  have hnot_exists : ¬ (∃ k : ℝ, 0 < k ∧
      ¬ (M.toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV (k ^ 2)).IsHurwitzStable) := by
    rw [ChemotaxisPDE.exists_not_isHurwitzStable_mode_iff (hasPosDiff_toChemotaxisPDE h)
      (isHomogStable_posEquilib h), ← sub_nonneg, turingMargin_eq h,
      mul_nonneg_iff_of_pos_left hfac_pos, sub_nonneg]
    exact hβ.not_ge
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · rw [ChemotaxisPDE.modeJacobian_zero]
    exact isHomogStable_posEquilib h
  · push Not at hnot_exists
    simpa [Real.sq_sqrt hk_pos.le] using hnot_exists (Real.sqrt k2) (Real.sqrt_pos.mpr hk_pos)

/-- No Turing instability without chemotaxis: at `β = 0`, `HasTuringCond` fails
and every mode `J_k` (`k² ≥ 0`) is Hurwitz stable. -/
theorem no_turing_at_beta_zero {M : MomosParameters} (h : M.HasPosKinetics) (hβ : M.beta = 0) :
    ¬ M.toChemotaxisPDE.HasTuringCond M.posEquilibU M.posEquilibV ∧
      ∀ k2 : ℝ, 0 ≤ k2 →
        (M.toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV k2).IsHurwitzStable := by
  refine ⟨?_, ?_⟩
  · rw [hasTuringCond_posEquilib_iff_critBeta_lt h, hβ, not_lt]
    exact (critBeta_pos h).le
  · intro k2 hk2
    exact isHurwitzStable_modeJacobian_of_lt_critBeta h (hβ.symm ▸ critBeta_pos h) hk2

/-! ### 4. MOMOS Reactivity Thresholds and Comparative Statics (`lines 595–610, 975, 983`) -/

/-- Chemotaxis-dominated reactivity threshold `β_r = 2 √(D_u D_v q / c)`, equivalent to
`|β| / √q = 2 √(D_u D_v / c)` when `|β| > β_r`. -/
def reactivityThresholdBeta (M : MomosParameters) : ℝ :=
  2 * Real.sqrt (M.Du * M.Dv * M.q / M.c)

theorem reactivityThresholdBeta_def (M : MomosParameters) :
    M.reactivityThresholdBeta = 2 * Real.sqrt (M.Du * M.Dv * M.q / M.c) := by rfl

theorem reactivityThresholdBeta_pos {M : MomosParameters} (h : M.HasPosKinetics) :
    0 < M.reactivityThresholdBeta := by
  obtain ⟨hDu, hDv, _, _, hq, hc⟩ := (hasPosKinetics_iff).mp h
  rw [reactivityThresholdBeta_def]
  positivity

theorem abs_beta_div_sqrt_q_iff_reactivityThresholdBeta {M : MomosParameters}
    (h : M.HasPosKinetics) :
    2 * Real.sqrt (M.Du * M.Dv / M.c) < |M.beta| / Real.sqrt M.q ↔
      M.reactivityThresholdBeta < |M.beta| := by
  have hsq : 0 < Real.sqrt M.q := Real.sqrt_pos.mpr h.2.2.2.2.1
  rw [reactivityThresholdBeta_def, lt_div_iff₀ hsq, mul_assoc,
    ← Real.sqrt_mul (div_pos (mul_pos h.1 h.2.1) h.2.2.2.2.2).le]
  have heq : M.Du * M.Dv / M.c * M.q = M.Du * M.Dv * M.q / M.c := by ring
  rw [heq]

/-- Exact factorization of the Hermitian dispersion quadratic leading coefficient for MOMOS. -/
theorem hermitianDispersionQuadCoeff_posEquilib_eq {M : MomosParameters} (h : M.HasPosKinetics) :
    M.toChemotaxisPDE.hermitianDispersionQuadCoeff M.posEquilibU =
      M.c / (4 * M.q) * (M.reactivityThresholdBeta ^ 2 - M.beta ^ 2) := by
  obtain ⟨hDu, hDv, _, _, hq, hc⟩ := (hasPosKinetics_iff).mp h
  rw [ChemotaxisPDE.hermitianDispersionQuadCoeff_def, toChemotaxisPDE_Du, toChemotaxisPDE_Dv,
    toChemotaxisPDE_beta, toChemotaxisPDE_ell, posEquilibU_def, reactivityThresholdBeta_def,
    mul_pow, Real.sq_sqrt (div_pos hc hq).le, mul_pow,
    Real.sq_sqrt (div_pos (mul_pos (mul_pos hDu hDv) hq) hc).le]
  field_simp [hq.ne', hc.ne']
  ring

/-- Leading-coefficient sign condition for `\tilde{h}(k²)` at `P₀`:
`\tilde{h}(k²)` has negative `k⁴` coefficient iff `|β| > 2 √(D_u D_v q / c)`. -/
theorem hermitianDispersionQuadCoeff_posEquilib_lt_zero_iff {M : MomosParameters}
    (h : M.HasPosKinetics) :
    M.toChemotaxisPDE.hermitianDispersionQuadCoeff M.posEquilibU < 0 ↔
      M.reactivityThresholdBeta < |M.beta| := by
  obtain ⟨_, _, _, _, hq, hc⟩ := (hasPosKinetics_iff).mp h
  have hc_pos : 0 < M.c / (4 * M.q) := by positivity
  have hiff : M.c / (4 * M.q) * (M.reactivityThresholdBeta ^ 2 - M.beta ^ 2) < 0 ↔
      M.reactivityThresholdBeta ^ 2 < M.beta ^ 2 :=
    ⟨fun hh ↦ by nlinarith, fun hh ↦ mul_neg_of_pos_of_neg hc_pos (sub_neg.mpr hh)⟩
  rw [hermitianDispersionQuadCoeff_posEquilib_eq h, hiff, ← sq_abs M.beta]
  exact ⟨fun hh ↦ (sq_lt_sq₀ (reactivityThresholdBeta_pos h).le (abs_nonneg _)).mp hh,
    fun hh ↦ pow_lt_pow_left₀ hh (reactivityThresholdBeta_pos h).le (by norm_num : (2 : ℕ) ≠ 0)⟩

/-- Exact algebraic characterization of homogeneous reactivity `J₀.IsReactive` for MOMOS:
`J₀` is reactive iff `8 k₂ √(c q) < (k₂ - k₁)²`. -/
theorem isReactive_reactJacobian_posEquilib_iff {M : MomosParameters} (h : M.HasPosKinetics) :
    (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).IsReactive ↔
      8 * M.k2 * Real.sqrt (M.c * M.q) < (M.k2 - M.k1) ^ 2 := by
  have hstab := isHomogStable_posEquilib h
  have htr : (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).trace < 0 := by
    rw [ChemotaxisPDE.isHomogStable_def, Matrix.isHurwitzStable_fin_two_iff] at hstab
    exact hstab.1
  rw [ChemotaxisPDE.isReactive_reactJacobian_iff htr.le,
    reactJacobian_posEquilib_zero_zero h, reactJacobian_posEquilib_zero_one h,
    reactJacobian_posEquilib_one_zero h, reactJacobian_posEquilib_one_one h]
  constructor <;> intro hh <;> linarith

/-- Fractional-power form of MOMOS homogeneous reactivity under positive kinetics:
`J₀.IsReactive ↔ q ^ (1/4) < |k₂ - k₁| / √(8 k₂ √c)`. -/
theorem isReactive_reactJacobian_posEquilib_iff_rpow {M : MomosParameters} (h : M.HasPosKinetics) :
    (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).IsReactive ↔
      M.q ^ ((1 : ℝ) / 4) < |M.k2 - M.k1| / Real.sqrt (8 * M.k2 * Real.sqrt M.c) := by
  rw [isReactive_reactJacobian_posEquilib_iff h]
  have hk2 : 0 < M.k2 := h.2.2.2.1
  have hq : 0 < M.q := h.2.2.2.2.1
  have hc : 0 < M.c := h.2.2.2.2.2
  have hden_pos : 0 < Real.sqrt (8 * M.k2 * Real.sqrt M.c) := by positivity
  have hq_nn : 0 ≤ M.q := hq.le
  have hrpow : (M.q ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt M.q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_nn, Real.sqrt_eq_rpow]
    norm_num
  have hden_sq : Real.sqrt (8 * M.k2 * Real.sqrt M.c) ^ 2 = 8 * M.k2 * Real.sqrt M.c :=
    Real.sq_sqrt (by positivity)
  have hq_rpow_pos : 0 < M.q ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hq _
  have hcq : Real.sqrt (M.c * M.q) = Real.sqrt M.c * Real.sqrt M.q := Real.sqrt_mul hc.le M.q
  rw [lt_div_iff₀ hden_pos]
  constructor
  · intro hlt
    have hsq : (M.q ^ ((1 : ℝ) / 4) * Real.sqrt (8 * M.k2 * Real.sqrt M.c)) ^ 2 <
        |M.k2 - M.k1| ^ 2 := by
      rw [mul_pow, hrpow, hden_sq, sq_abs]
      rw [hcq] at hlt
      linarith
    exact (sq_lt_sq₀ (mul_pos hq_rpow_pos hden_pos).le (abs_nonneg _)).mp hsq
  · intro hlt
    have hsq := pow_lt_pow_left₀ hlt (mul_pos hq_rpow_pos hden_pos).le (by norm_num : (2 : ℕ) ≠ 0)
    rw [mul_pow, hrpow, hden_sq, sq_abs] at hsq
    rw [hcq]
    linarith

theorem not_isReactive_reactJacobian_of_k1_eq_k2 {M : MomosParameters} (h : M.HasPosKinetics)
    (heq : M.k1 = M.k2) :
    ¬ (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).IsReactive := by
  rw [isReactive_reactJacobian_posEquilib_iff h, heq, sub_self, sq, mul_zero, not_lt]
  have hs : 0 ≤ Real.sqrt (M.c * M.q) := Real.sqrt_nonneg _
  exact mul_nonneg (mul_nonneg (by norm_num) h.2.2.2.1.le) hs

/-- **MOMOS non-reactive mode exclusion**: when `|β| ≤ 2 √(D_u D_v q / c)` and
`(k₂ - k₁)² ≤ 8 k₂ √(c q)` (so `J₀` is non-reactive), no mode `J_k` (`k² ≥ 0`) is reactive. -/
theorem not_exists_reactive_mode_of_momosCase3 {M : MomosParameters} (h : M.HasPosKinetics)
    (hbeta : |M.beta| ≤ M.reactivityThresholdBeta)
    (hkin : (M.k2 - M.k1) ^ 2 ≤ 8 * M.k2 * Real.sqrt (M.c * M.q)) (k2 : ℝ) (hk : 0 ≤ k2) :
    ¬ (M.toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV k2).IsReactive := by
  have htr : (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).trace < 0 := by
    have hstab := isHomogStable_posEquilib h
    rw [ChemotaxisPDE.isHomogStable_def, Matrix.isHurwitzStable_fin_two_iff] at hstab
    exact hstab.1
  have hnr : ¬ (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).IsReactive := by
    rw [isReactive_reactJacobian_posEquilib_iff h, not_lt]
    exact hkin
  have hcase : |M.toChemotaxisPDE.beta * M.toChemotaxisPDE.ell M.posEquilibU| ≤
      2 * Real.sqrt (M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv) := by
    have hquad_nn : 0 ≤ M.toChemotaxisPDE.hermitianDispersionQuadCoeff M.posEquilibU :=
      not_lt.mp ((hermitianDispersionQuadCoeff_posEquilib_lt_zero_iff h).not.mpr (not_lt.mpr hbeta))
    rw [ChemotaxisPDE.hermitianDispersionQuadCoeff_def] at hquad_nn
    have hsq : (M.toChemotaxisPDE.beta * M.toChemotaxisPDE.ell M.posEquilibU) ^ 2 ≤
        (2 * Real.sqrt (M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv)) ^ 2 := by
      have hDuDv : 0 ≤ M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv :=
        mul_nonneg (toChemotaxisPDE_Du M ▸ h.1.le) (toChemotaxisPDE_Dv M ▸ h.2.1.le)
      rw [mul_pow, mul_pow, Real.sq_sqrt hDuDv]
      linarith
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
  exact (ChemotaxisPDE.not_isReactive_modeJacobian_of_not_isReactive_reactJacobian
    h.1.le h.2.1.le htr hnr hcase).2.2 k2 hk

/-- **Sharp MOMOS spatial reactivity classification**: under positive kinetics, some positive mode
`k > 0` makes `J_k` reactive iff either `2 √(D_u D_v q / c) < |β|` or
`8 k₂ √(c q) < (k₂ - k₁)²`. -/
theorem exists_reactive_mode_posEquilib_iff {M : MomosParameters} (h : M.HasPosKinetics) :
    (∃ k : ℝ, 0 < k ∧
        (M.toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV (k ^ 2)).IsReactive) ↔
      M.reactivityThresholdBeta < |M.beta| ∨
        8 * M.k2 * Real.sqrt (M.c * M.q) < (M.k2 - M.k1) ^ 2 := by
  have htr : (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).trace < 0 := by
    have hstab := isHomogStable_posEquilib h
    rw [ChemotaxisPDE.isHomogStable_def, Matrix.isHurwitzStable_fin_two_iff] at hstab
    exact hstab.1
  rw [ChemotaxisPDE.exists_reactive_mode_iff h.1.le h.2.1.le htr,
    isReactive_reactJacobian_posEquilib_iff h]
  have h1 : 2 * Real.sqrt (M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv) <
      |M.toChemotaxisPDE.beta * M.toChemotaxisPDE.ell M.posEquilibU| ↔
      M.reactivityThresholdBeta < |M.beta| := by
    rw [← hermitianDispersionQuadCoeff_posEquilib_lt_zero_iff h,
      ChemotaxisPDE.hermitianDispersionQuadCoeff_def]
    have hDuDv : 0 ≤ M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv :=
      (mul_pos h.1 h.2.1).le
    have hrhs : (2 * Real.sqrt (M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv)) ^ 2 =
        4 * (M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv) := by
      rw [mul_pow, Real.sq_sqrt hDuDv]; ring
    constructor
    · intro hlt
      have hsq : 4 * (M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv) <
          (M.toChemotaxisPDE.beta * M.toChemotaxisPDE.ell M.posEquilibU) ^ 2 := by
        rw [← hrhs, ← sq_abs (M.toChemotaxisPDE.beta * M.toChemotaxisPDE.ell M.posEquilibU)]
        exact pow_lt_pow_left₀ hlt (by positivity) (by norm_num : (2 : ℕ) ≠ 0)
      linarith
    · intro hlt
      have hsq : (2 * Real.sqrt (M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv)) ^ 2 <
          |M.toChemotaxisPDE.beta * M.toChemotaxisPDE.ell M.posEquilibU| ^ 2 := by
        rw [hrhs, sq_abs]; linarith
      exact (sq_lt_sq₀ (by positivity) (abs_nonneg _)).mp hsq
  rw [h1]

/-- Subcritical chemotaxis-driven transient instability regime: whenever
`2 √(D_u D_v q / c) < |β|` and `β < β_c`, every spatial mode is Hurwitz stable while at least one
positive mode is reactive. -/
theorem exists_stable_reactive_mode_of_momosCase1 {M : MomosParameters} (h : M.HasPosKinetics)
    (hr : M.reactivityThresholdBeta < |M.beta|) (hs : M.beta < M.critBeta) :
    (∀ k2 : ℝ, 0 ≤ k2 →
        (M.toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV k2).IsHurwitzStable) ∧
      (∃ k : ℝ, 0 < k ∧
        (M.toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV (k ^ 2)).IsReactive) :=
  ⟨fun _ hk ↦ isHurwitzStable_modeJacobian_of_lt_critBeta h hs hk,
    (exists_reactive_mode_posEquilib_iff h).mpr (Or.inl hr)⟩

/-! #### Parametric Comparative Statics in `q`, `c`, `D_u`, and `D_v` (`lines 607–610, 975, 983`) -/

private lemma sqrt_mul_strictMonoOn {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun x : ℝ ↦ Real.sqrt (a * x)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  exact Real.sqrt_lt_sqrt (mul_pos ha hx).le (mul_lt_mul_of_pos_left hxy ha)

/-- Critical Turing sensitivity `β_c` is strictly increasing in `q > 0`. -/
theorem critBeta_strictMonoOn_q {Du Dv beta k1 k2 c : ℝ}
    (hDu : 0 < Du) (hDv : 0 < Dv) (hk1 : 0 < k1) (hk2 : 0 < k2) (hc : 0 < c) :
    StrictMonoOn (fun q : ℝ ↦ (⟨Du, Dv, beta, k1, k2, q, c⟩ : MomosParameters).critBeta)
      (Set.Ioi 0) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  dsimp only
  rw [critBeta_def, critBeta_def]
  have hq1 : (0 : ℝ) < q₁ := hq₁
  have hden : 0 < k1 * Real.sqrt c := mul_pos hk1 (Real.sqrt_pos.mpr hc)
  have hpre : Real.sqrt q₁ / (k1 * Real.sqrt c) < Real.sqrt q₂ / (k1 * Real.sqrt c) :=
    div_lt_div_of_pos_right (Real.sqrt_lt_sqrt hq1.le hlt) hden
  have hpre_pos : 0 < Real.sqrt q₁ / (k1 * Real.sqrt c) :=
    div_pos (Real.sqrt_pos.mpr hq1) hden
  have hcq_lt : Real.sqrt (c * q₁) < Real.sqrt (c * q₂) :=
    sqrt_mul_strictMonoOn hc hq₁ hq₂ hlt
  have hrt_lt : Real.sqrt (8 * Du * Dv * k2 * Real.sqrt (c * q₁)) <
      Real.sqrt (8 * Du * Dv * k2 * Real.sqrt (c * q₂)) :=
    Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left hcq_lt (by positivity))
  have hsum_le : Du * k2 + Dv * k1 + 2 * Dv * Real.sqrt (c * q₁) +
        Real.sqrt (8 * Du * Dv * k2 * Real.sqrt (c * q₁)) ≤
      Du * k2 + Dv * k1 + 2 * Dv * Real.sqrt (c * q₂) +
        Real.sqrt (8 * Du * Dv * k2 * Real.sqrt (c * q₂)) := by
    nlinarith [hrt_lt, hcq_lt]
  have hsum_pos : 0 < Du * k2 + Dv * k1 + 2 * Dv * Real.sqrt (c * q₁) +
      Real.sqrt (8 * Du * Dv * k2 * Real.sqrt (c * q₁)) := by positivity
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hpre hsum_pos)
    (mul_le_mul_of_nonneg_left hsum_le (by positivity))

/-- Critical Turing sensitivity `β_c` is strictly decreasing in `c > 0`. -/
theorem critBeta_strictAntiOn_c {Du Dv beta k1 k2 q : ℝ}
    (hDu : 0 < Du) (hDv : 0 < Dv) (hk1 : 0 < k1) (hk2 : 0 < k2) (hq : 0 < q) :
    StrictAntiOn (fun c : ℝ ↦ (⟨Du, Dv, beta, k1, k2, q, c⟩ : MomosParameters).critBeta)
      (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  dsimp only
  rw [critBeta_def, critBeta_def]
  have hc1 : (0 : ℝ) < c₁ := hc₁
  have hc2 : (0 : ℝ) < c₂ := hc₂
  have hs1 : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc1
  have hs2 : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr hc2
  have hs_lt : Real.sqrt c₁ < Real.sqrt c₂ := Real.sqrt_lt_sqrt hc1.le hlt
  have hsplit : ∀ c : ℝ, 0 < c →
      Real.sqrt q / (k1 * Real.sqrt c) *
          (Du * k2 + Dv * k1 + 2 * Dv * Real.sqrt (c * q) +
            Real.sqrt (8 * Du * Dv * k2 * Real.sqrt (c * q))) =
        (Real.sqrt q * (Du * k2 + Dv * k1) / k1) / Real.sqrt c +
          (2 * Dv * q / k1) +
          Real.sqrt (8 * Du * Dv * k2 * Real.sqrt q ^ 3 / (k1 ^ 2 * Real.sqrt c)) := by
    intro c hc
    have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hcq : Real.sqrt (c * q) = Real.sqrt c * Real.sqrt q := Real.sqrt_mul hc.le q
    have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
    have hterm1 : Real.sqrt q / (k1 * Real.sqrt c) * (2 * Dv * Real.sqrt (c * q)) =
        2 * Dv * q / k1 := by
      rw [hcq]
      field_simp [hk1.ne', hsc.ne']
      rw [hsq]
    have hterm2 : Real.sqrt q / (k1 * Real.sqrt c) *
          Real.sqrt (8 * Du * Dv * k2 * Real.sqrt (c * q)) =
        Real.sqrt (8 * Du * Dv * k2 * Real.sqrt q ^ 3 / (k1 ^ 2 * Real.sqrt c)) := by
      have hpre_nn : 0 ≤ Real.sqrt q / (k1 * Real.sqrt c) := by positivity
      rw [← Real.sqrt_sq hpre_nn, ← Real.sqrt_mul (sq_nonneg _), hcq]
      congr 1
      field_simp [hk1.ne', hsc.ne']
    calc Real.sqrt q / (k1 * Real.sqrt c) *
          (Du * k2 + Dv * k1 + 2 * Dv * Real.sqrt (c * q) +
            Real.sqrt (8 * Du * Dv * k2 * Real.sqrt (c * q)))
      _ = Real.sqrt q / (k1 * Real.sqrt c) * (Du * k2 + Dv * k1) +
            Real.sqrt q / (k1 * Real.sqrt c) * (2 * Dv * Real.sqrt (c * q)) +
            Real.sqrt q / (k1 * Real.sqrt c) *
              Real.sqrt (8 * Du * Dv * k2 * Real.sqrt (c * q)) := by ring
      _ = (Real.sqrt q * (Du * k2 + Dv * k1) / k1) / Real.sqrt c +
            (2 * Dv * q / k1) +
            Real.sqrt (8 * Du * Dv * k2 * Real.sqrt q ^ 3 / (k1 ^ 2 * Real.sqrt c)) := by
          rw [hterm1, hterm2]; ring
  rw [hsplit c₁ hc1, hsplit c₂ hc2]
  have ha1 : (Real.sqrt q * (Du * k2 + Dv * k1) / k1) / Real.sqrt c₂ <
      (Real.sqrt q * (Du * k2 + Dv * k1) / k1) / Real.sqrt c₁ :=
    div_lt_div_of_pos_left (by positivity) hs1 hs_lt
  have ha2 : Real.sqrt (8 * Du * Dv * k2 * Real.sqrt q ^ 3 / (k1 ^ 2 * Real.sqrt c₂)) <
      Real.sqrt (8 * Du * Dv * k2 * Real.sqrt q ^ 3 / (k1 ^ 2 * Real.sqrt c₁)) :=
    Real.sqrt_lt_sqrt (by positivity)
      (div_lt_div_of_pos_left (by positivity) (by positivity)
        (mul_lt_mul_of_pos_left hs_lt (sq_pos_of_pos hk1)))
  linarith

/-- Critical Turing sensitivity `β_c` is strictly increasing in `D_u > 0`. -/
theorem critBeta_strictMonoOn_Du {Dv beta k1 k2 q c : ℝ}
    (hDv : 0 < Dv) (hk1 : 0 < k1) (hk2 : 0 < k2) (hq : 0 < q) (hc : 0 < c) :
    StrictMonoOn (fun Du : ℝ ↦ (⟨Du, Dv, beta, k1, k2, q, c⟩ : MomosParameters).critBeta)
      (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  dsimp only
  rw [critBeta_def, critBeta_def]
  have hd1 : (0 : ℝ) < d₁ := hd₁
  have hpre : 0 < Real.sqrt q / (k1 * Real.sqrt c) :=
    div_pos (Real.sqrt_pos.mpr hq) (mul_pos hk1 (Real.sqrt_pos.mpr hc))
  have h1 : d₁ * k2 < d₂ * k2 := mul_lt_mul_of_pos_right hlt hk2
  have h2 : Real.sqrt (8 * d₁ * Dv * k2 * Real.sqrt (c * q)) <
      Real.sqrt (8 * d₂ * Dv * k2 * Real.sqrt (c * q)) := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hcoeff : 0 < 8 * Dv * k2 * Real.sqrt (c * q) := by
      have := Real.sqrt_pos.mpr (mul_pos hc hq); positivity
    nlinarith
  exact mul_lt_mul_of_pos_left (by linarith) hpre

/-- Critical Turing sensitivity `β_c` is strictly increasing in `D_v > 0`. -/
theorem critBeta_strictMonoOn_Dv {Du beta k1 k2 q c : ℝ}
    (hDu : 0 < Du) (hk1 : 0 < k1) (hk2 : 0 < k2) (hq : 0 < q) (hc : 0 < c) :
    StrictMonoOn (fun Dv : ℝ ↦ (⟨Du, Dv, beta, k1, k2, q, c⟩ : MomosParameters).critBeta)
      (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  dsimp only
  rw [critBeta_def, critBeta_def]
  have hd1 : (0 : ℝ) < d₁ := hd₁
  have hpre : 0 < Real.sqrt q / (k1 * Real.sqrt c) :=
    div_pos (Real.sqrt_pos.mpr hq) (mul_pos hk1 (Real.sqrt_pos.mpr hc))
  have h1 : d₁ * k1 < d₂ * k1 := mul_lt_mul_of_pos_right hlt hk1
  have hcq : 0 ≤ Real.sqrt (c * q) := Real.sqrt_nonneg _
  have h2 : 2 * d₁ * Real.sqrt (c * q) ≤ 2 * d₂ * Real.sqrt (c * q) := by nlinarith
  have h3 : Real.sqrt (8 * Du * d₁ * k2 * Real.sqrt (c * q)) <
      Real.sqrt (8 * Du * d₂ * k2 * Real.sqrt (c * q)) := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hcoeff : 0 < 8 * Du * k2 * Real.sqrt (c * q) := by
      have := Real.sqrt_pos.mpr (mul_pos hc hq); positivity
    calc 8 * Du * d₁ * k2 * Real.sqrt (c * q)
      _ = d₁ * (8 * Du * k2 * Real.sqrt (c * q)) := by ring
      _ < d₂ * (8 * Du * k2 * Real.sqrt (c * q)) := mul_lt_mul_of_pos_right hlt hcoeff
      _ = 8 * Du * d₂ * k2 * Real.sqrt (c * q) := by ring
  exact mul_lt_mul_of_pos_left (by linarith) hpre

/-- Reactivity threshold `β_r = 2 √(D_u D_v q / c)` is strictly increasing in `q > 0`. -/
theorem reactivityThresholdBeta_strictMonoOn_q {Du Dv beta k1 k2 c : ℝ}
    (hDu : 0 < Du) (hDv : 0 < Dv) (hc : 0 < c) :
    StrictMonoOn
      (fun q : ℝ ↦ (⟨Du, Dv, beta, k1, k2, q, c⟩ : MomosParameters).reactivityThresholdBeta)
      (Set.Ioi 0) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  dsimp only
  rw [reactivityThresholdBeta_def, reactivityThresholdBeta_def]
  have hq1 : (0 : ℝ) < q₁ := hq₁
  have hm : 0 < Du * Dv / c := div_pos (mul_pos hDu hDv) hc
  have hsqrt := Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left hlt (mul_pos hDu hDv)) hc)
  linarith

/-- Reactivity threshold `β_r = 2 √(D_u D_v q / c)` is strictly decreasing in `c > 0`. -/
theorem reactivityThresholdBeta_strictAntiOn_c {Du Dv beta k1 k2 q : ℝ}
    (hDu : 0 < Du) (hDv : 0 < Dv) (hq : 0 < q) :
    StrictAntiOn
      (fun c : ℝ ↦ (⟨Du, Dv, beta, k1, k2, q, c⟩ : MomosParameters).reactivityThresholdBeta)
      (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  dsimp only
  rw [reactivityThresholdBeta_def, reactivityThresholdBeta_def]
  have hc1 : (0 : ℝ) < c₁ := hc₁
  have hnum : 0 < Du * Dv * q := mul_pos (mul_pos hDu hDv) hq
  have hsqrt := Real.sqrt_lt_sqrt (div_pos hnum (hc1.trans hlt)).le
    (div_lt_div_of_pos_left hnum hc1 hlt)
  linarith

/-- Reactivity threshold `β_r = 2 √(D_u D_v q / c)` is strictly increasing in `D_u > 0`. -/
theorem reactivityThresholdBeta_strictMonoOn_Du {Dv beta k1 k2 q c : ℝ}
    (hDv : 0 < Dv) (hq : 0 < q) (hc : 0 < c) :
    StrictMonoOn
      (fun Du : ℝ ↦ (⟨Du, Dv, beta, k1, k2, q, c⟩ : MomosParameters).reactivityThresholdBeta)
      (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  dsimp only
  rw [reactivityThresholdBeta_def, reactivityThresholdBeta_def]
  have hd1 : (0 : ℝ) < d₁ := hd₁
  have hsqrt := Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hDv) hq) hc)
  linarith

/-- Reactivity threshold `β_r = 2 √(D_u D_v q / c)` is strictly increasing in `D_v > 0`. -/
theorem reactivityThresholdBeta_strictMonoOn_Dv {Du beta k1 k2 q c : ℝ}
    (hDu : 0 < Du) (hq : 0 < q) (hc : 0 < c) :
    StrictMonoOn
      (fun Dv : ℝ ↦ (⟨Du, Dv, beta, k1, k2, q, c⟩ : MomosParameters).reactivityThresholdBeta)
      (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  dsimp only
  rw [reactivityThresholdBeta_def, reactivityThresholdBeta_def]
  have hd1 : (0 : ℝ) < d₁ := hd₁
  have hsqrt := Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hDu) hq) hc)
  linarith

/-- Equilibrium carbon level `v₀` increases strictly in the soil carbon input `c > 0`. -/
theorem posEquilibV_strictMonoOn_c {Du Dv beta k1 k2 q : ℝ}
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hq : 0 < q) :
    StrictMonoOn
      (fun c : ℝ ↦ (⟨Du, Dv, beta, k1, k2, q, c⟩ : MomosParameters).posEquilibV)
      (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  dsimp only
  rw [posEquilibV_def, posEquilibV_def]
  have hc1 : (0 : ℝ) < c₁ := hc₁
  have h1 : k1 / k2 * Real.sqrt (c₁ / q) < k1 / k2 * Real.sqrt (c₂ / q) :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (div_pos hc1 hq).le (div_lt_div_of_pos_right hlt hq))
      (div_pos hk1 hk2)
  have h2 : c₁ / k2 < c₂ / k2 := div_lt_div_of_pos_right hlt hk2
  linarith

end MomosParameters

/-! ### 5. Spatial Heterogeneity Functional (`\label{heterogeneity_functional}`) & Non-Vacuity -/

/-- One-dimensional `H¹`-seminorm heterogeneity functional on `[0, L]`:
`E(u) = (∫_[0, L] (u'(x))² dx)^{1/2}`. -/
def heterogeneity1D (L : ℝ) (u : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in Set.Icc 0 L, (deriv u x) ^ 2)

theorem heterogeneity1D_def (L : ℝ) (u : ℝ → ℝ) :
    heterogeneity1D L u = Real.sqrt (∫ x in Set.Icc 0 L, (deriv u x) ^ 2) := by rfl

theorem heterogeneity1D_nonneg (L : ℝ) (u : ℝ → ℝ) : 0 ≤ heterogeneity1D L u :=
  Real.sqrt_nonneg _

/-- Two-dimensional square spatial domain `[0, L] × [0, L] ⊆ Space2D`. -/
def squareDomain (L : ℝ) : Set Space2D :=
  {x : Space2D | x.ofLp 0 ∈ Set.Icc 0 L ∧ x.ofLp 1 ∈ Set.Icc 0 L}

theorem squareDomain_def (L : ℝ) :
    squareDomain L = {x : Space2D | x.ofLp 0 ∈ Set.Icc 0 L ∧ x.ofLp 1 ∈ Set.Icc 0 L} := by rfl

@[simp, grind =]
theorem mem_squareDomain_iff {L : ℝ} {x : Space2D} :
    x ∈ squareDomain L ↔ x.ofLp 0 ∈ Set.Icc 0 L ∧ x.ofLp 1 ∈ Set.Icc 0 L := by rfl

/-- Two-dimensional `L²`-gradient heterogeneity functional on `[0, L]²`:
`E(u) = (∫_[0, L]² ‖∇ u(x)‖² dx)^{1/2}`. -/
def heterogeneity2D (L : ℝ) (u : Space2D → ℝ) : ℝ :=
  Real.sqrt (∫ x in squareDomain L, ‖∇ u x‖ ^ 2)

theorem heterogeneity2D_def (L : ℝ) (u : Space2D → ℝ) :
    heterogeneity2D L u = Real.sqrt (∫ x in squareDomain L, ‖∇ u x‖ ^ 2) := by rfl

theorem heterogeneity2D_nonneg (L : ℝ) (u : Space2D → ℝ) : 0 ≤ heterogeneity2D L u :=
  Real.sqrt_nonneg _

/-- Vanishing of the 1D heterogeneity functional on spatially homogeneous states. -/
@[simp]
theorem heterogeneity1D_eq_zero_of_const (L u₀ : ℝ) :
    heterogeneity1D L (fun _ ↦ u₀) = 0 := by
  simp [heterogeneity1D_def]

/-- Vanishing of the 2D heterogeneity functional on spatially homogeneous states. -/
@[simp]
theorem heterogeneity2D_eq_zero_of_const (L u₀ : ℝ) :
    heterogeneity2D L (fun _ ↦ u₀) = 0 := by
  have hgrad0 : ∇ (fun _ : Space2D ↦ u₀) = 0 := by
    ext x i; simp
  simp [heterogeneity2D_def, hgrad0]

/-- Equivalence of `heterogeneity1D` with the Lebesgue interval integral over `0..L` for `L ≥ 0`. -/
theorem heterogeneity1D_eq_intervalIntegral {L : ℝ} (hL : 0 ≤ L) (u : ℝ → ℝ) :
    heterogeneity1D L u = Real.sqrt (∫ x in (0 : ℝ)..L, (deriv u x) ^ 2) := by
  rw [heterogeneity1D_def, intervalIntegral.integral_of_le hL,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Exact evaluation of `heterogeneity1D` on a 1D Neumann cosine eigenmode `u₀ + a cos(k x)`
with `k L = m π` (`m : ℕ`) and `0 ≤ L`: `E(u) = |a k| √(L / 2)`. -/
theorem heterogeneity1D_cos_eq {L u₀ a k : ℝ} (hL : 0 ≤ L) (hk : k ≠ 0) {m : ℕ}
    (hm : k * L = (m : ℝ) * Real.pi) :
    heterogeneity1D L (fun x ↦ u₀ + a * Real.cos (k * x)) = |a * k| * Real.sqrt (L / 2) := by
  rw [heterogeneity1D_eq_intervalIntegral hL]
  have hderiv : ∀ x : ℝ, deriv (fun y ↦ u₀ + a * Real.cos (k * y)) x =
      -(a * k) * Real.sin (k * x) := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ k * y) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have h2 := ((Real.hasDerivAt_cos (k * x)).comp x h1).const_mul a
    have h3 : HasDerivAt (fun y ↦ u₀ + a * Real.cos (k * y)) (-(a * k) * Real.sin (k * x)) x :=
      ((hasDerivAt_const x u₀).add h2).congr_deriv (by ring)
    exact h3.deriv
  have hint_fn : (fun x : ℝ ↦ deriv (fun y ↦ u₀ + a * Real.cos (k * y)) x ^ 2) =
      fun x ↦ (a * k) ^ 2 * Real.sin (k * x) ^ 2 := by
    ext x; rw [hderiv x]; ring
  rw [hint_fn, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ Real.sin t ^ 2) hk,
    smul_eq_mul, mul_zero, integral_sin_sq, Real.sin_zero, zero_mul, sub_zero, zero_sub]
  have hsin_Lk : Real.sin (k * L) = 0 := by
    rw [hm, Real.sin_nat_mul_pi]
  rw [hsin_Lk, zero_mul, neg_zero, zero_add]
  have hval : (a * k) ^ 2 * (k⁻¹ * (k * L / 2)) = (a * k) ^ 2 * (L / 2) := by
    field_simp [hk]
  rw [hval, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Intended-domain joint non-vacuity for the MOMOS PDE framework:
`momosBenchmark (1 / 20) (1 / 2)` inhabits `HasPosParams`, `IsEquilibrium`, `IsHomogStable`,
and simultaneously lies in the subcritical reactive regime `2 √(D_u D_v q / c) < β < β_c`
where every mode `k² ≥ 0` is Hurwitz stable while at least one positive wavenumber is reactive. -/
theorem momosParameters_nonvacuous_intended :
    let M := MomosParameters.momosBenchmark (1 / 20) (1 / 2)
    M.HasPosParams ∧
      M.toChemotaxisPDE.HasPosParams ∧
      M.toChemotaxisPDE.IsEquilibrium M.posEquilibU M.posEquilibV ∧
      M.toChemotaxisPDE.IsHomogStable M.posEquilibU M.posEquilibV ∧
      M.reactivityThresholdBeta < M.beta ∧
      M.beta < M.critBeta ∧
      (∀ k2 : ℝ, 0 ≤ k2 →
        (M.toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV k2).IsHurwitzStable) ∧
      (∃ k : ℝ, 0 < k ∧
        (M.toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV (k ^ 2)).IsReactive) := by
  intro M
  have hk_pos : M.HasPosKinetics := MomosParameters.hasPosKinetics_momosBenchmark (by norm_num) _
  have hp_pos : M.HasPosParams :=
    MomosParameters.hasPosParams_momosBenchmark (by norm_num) (by norm_num)
  have hthresh : M.reactivityThresholdBeta < M.beta := by
    rw [MomosParameters.reactivityThresholdBeta_def]
    simp only [M, MomosParameters.momosBenchmark_Du, MomosParameters.momosBenchmark_Dv,
      MomosParameters.momosBenchmark_q, MomosParameters.momosBenchmark_c,
      MomosParameters.momosBenchmark_beta]
    have h9 : Real.sqrt (3 / 5 * (3 / 5) * (1 / 20) / (4 / 5)) = 3 / 20 := by
      rw [show (3 / 5 * (3 / 5) * (1 / 20) / (4 / 5) : ℝ) = (3 / 20) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h9]
    norm_num
  have hcrit : M.beta < M.critBeta := by
    rw [MomosParameters.critBeta_def]
    simp only [M, MomosParameters.momosBenchmark_Du, MomosParameters.momosBenchmark_Dv,
      MomosParameters.momosBenchmark_k1, MomosParameters.momosBenchmark_k2,
      MomosParameters.momosBenchmark_q, MomosParameters.momosBenchmark_c,
      MomosParameters.momosBenchmark_beta]
    have hc1 : Real.sqrt (4 / 5 * (1 / 20)) = 1 / 5 := by
      rw [show (4 / 5 * (1 / 20) : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hc2 : Real.sqrt (1 / 20 : ℝ) / (2 / 5 * Real.sqrt (4 / 5)) = 5 / 8 := by
      have hr : Real.sqrt (1 / 20 : ℝ) / Real.sqrt (4 / 5) = 1 / 4 := by
        rw [← Real.sqrt_div (by norm_num), show (1 / 20 / (4 / 5) : ℝ) = (1 / 4) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      calc Real.sqrt (1 / 20 : ℝ) / (2 / 5 * Real.sqrt (4 / 5))
        _ = (Real.sqrt (1 / 20 : ℝ) / Real.sqrt (4 / 5)) * (5 / 2) := by ring
        _ = (1 / 4) * (5 / 2) := by rw [hr]
        _ = 5 / 8 := by norm_num
    rw [hc1, hc2]
    have hnn : 0 ≤ Real.sqrt (8 * (3 / 5) * (3 / 5) * (3 / 5) * (1 / 5)) := Real.sqrt_nonneg _
    linarith
  have hsub := MomosParameters.exists_stable_reactive_mode_of_momosCase1 hk_pos
    (by simpa [abs_of_pos hp_pos.2] using hthresh) hcrit
  exact ⟨hp_pos, MomosParameters.hasPosParams_toChemotaxisPDE hp_pos,
    MomosParameters.isEquilibrium_posEquilib hk_pos,
    MomosParameters.isHomogStable_posEquilib hk_pos,
    hthresh, hcrit, hsub.1, hsub.2⟩

end Papers.arxiv_2501_08757

end
