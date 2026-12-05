module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moein Khalighi, Leo Lahti, Faïçal Ndaïrou,
   Peter Rashkov, Delfim F. M. Torres, "Fractional modelling of COVID-19 transmission
   incorporating asymptomatic and super-spreader individuals", arXiv:2501.03428 (v1),
   https://arxiv.org/abs/2501.03428, DOI: https://doi.org/10.1016/j.mbs.2024.109373. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Core Definitions for the 8-Compartment COVID-19 Fractional Transmission Model

This module defines the parameter structures, compartment coordinates, force of infection,
8-compartment vector field, feasible region $\Omega$, and matrix splitting $A_1, A_2$ for
Section 3 and Section 4 of Khalighi, Lahti, Ndaïrou, Rashkov,
and Torres, *Fractional modelling of COVID-19 transmission incorporating asymptomatic and
super-spreader individuals* (`arXiv:2501.03428v1`).

## Main declarations

- `CovidParams`, `CovidParams.IsValid`, `CovidParams.IsNonneg`, `CovidParams.varpiE`..`varpiH`.
- `stateS`..`stateF`, `totalPopulation`, `forceOfInfection`, `covidVectorField`,
  `sum_covidVectorField_eq_zero`, `contDiff_covidVectorField`.
- `feasibleRegion`, `convex_feasibleRegion`, `isClosed_feasibleRegion`, `isCompact_feasibleRegion`.
- `matrixA1`, `matrixA2`, `linMapA1`, `linMapA2`, `covidVectorField_eq_matrixA1_add_matrixA2`,
  `covidVectorField_inward_on_nonnegOrthant`, `lipschitzOnWith_covidVectorField_boxCube`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2501_03428

private lemma forall_fin8_defs {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (i : Fin 8) : P i := by
  fin_cases i <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7

/-! ### Section 3: 8-Compartment COVID-19 Model Parameters and Vector Field -/

/-- Parameter bundle for the 8-compartment COVID-19 transmission model. -/
@[ext] structure CovidParams where
  /-- Infection rate from symptomatic infected individuals. -/ β : ℝ
  /-- Infection rate due to super-spreaders. -/ β' : ℝ
  /-- Infection rate due to asymptomatic individuals. -/ β'' : ℝ
  /-- Relative transmissibility from hospitalized patients. -/ l : ℝ
  /-- Rate of exposed individuals becoming infectious. -/ κ : ℝ
  /-- Fraction of exposed individuals becoming symptomatic infectious. -/ ρ₁ : ℝ
  /-- Fraction of exposed individuals becoming super-spreaders. -/ ρ₂ : ℝ
  /-- Rate of hospitalization. -/ γa : ℝ
  /-- Recovery rate of non-hospitalized cases. -/ γi : ℝ
  /-- Recovery rate of hospitalized cases. -/ γr : ℝ
  /-- Death rate of symptomatic infected individuals. -/ δi : ℝ
  /-- Death rate of super-spreaders. -/ δp : ℝ
  /-- Death rate of hospitalized individuals. -/ δh : ℝ
  /-- Death rate of asymptomatic individuals. -/ δa : ℝ
  /-- Total population size parameter. -/ N : ℝ

/-- Strict positivity and branching-fraction validity conditions for the full 8-compartment
COVID-19 model. -/
@[mk_iff] structure CovidParams.IsValid (p : CovidParams)
  : Prop where
  β_pos : 0 < p.β
  β'_pos : 0 < p.β'
  β''_pos : 0 < p.β''
  l_pos : 0 < p.l
  κ_pos : 0 < p.κ
  ρ₁_pos : 0 < p.ρ₁
  ρ₂_pos : 0 < p.ρ₂
  ρ_sum_lt_one : p.ρ₁ + p.ρ₂ < 1
  γa_pos : 0 < p.γa
  γi_pos : 0 < p.γi
  γr_pos : 0 < p.γr
  δi_pos : 0 < p.δi
  δp_pos : 0 < p.δp
  δh_pos : 0 < p.δh
  δa_pos : 0 < p.δa
  N_pos : 0 < p.N

/-- Nonnegative parameter conditions allowing zero submodel parameters with $N > 0$. -/
@[mk_iff] structure CovidParams.IsNonneg (p : CovidParams)
  : Prop where
  β_nonneg : 0 ≤ p.β
  β'_nonneg : 0 ≤ p.β'
  β''_nonneg : 0 ≤ p.β''
  l_nonneg : 0 ≤ p.l
  κ_nonneg : 0 ≤ p.κ
  ρ₁_nonneg : 0 ≤ p.ρ₁
  ρ₂_nonneg : 0 ≤ p.ρ₂
  ρ_sum_le_one : p.ρ₁ + p.ρ₂ ≤ 1
  γa_nonneg : 0 ≤ p.γa
  γi_nonneg : 0 ≤ p.γi
  γr_nonneg : 0 ≤ p.γr
  δi_nonneg : 0 ≤ p.δi
  δp_nonneg : 0 ≤ p.δp
  δh_nonneg : 0 ≤ p.δh
  δa_nonneg : 0 ≤ p.δa
  N_pos : 0 < p.N

theorem CovidParams.IsValid.isNonneg {p : CovidParams} (hp : p.IsValid) : p.IsNonneg :=
  ⟨hp.β_pos.le, hp.β'_pos.le, hp.β''_pos.le, hp.l_pos.le, hp.κ_pos.le, hp.ρ₁_pos.le,
    hp.ρ₂_pos.le, hp.ρ_sum_lt_one.le, hp.γa_pos.le, hp.γi_pos.le, hp.γr_pos.le,
    hp.δi_pos.le, hp.δp_pos.le, hp.δh_pos.le, hp.δa_pos.le, hp.N_pos⟩

theorem CovidParams.IsValid.one_sub_ρ_pos {p : CovidParams} (hp : p.IsValid) :
    0 < 1 - p.ρ₁ - p.ρ₂ := by linarith [hp.ρ_sum_lt_one]

theorem CovidParams.IsNonneg.one_sub_ρ_nonneg {p : CovidParams} (hp : p.IsNonneg) :
    0 ≤ 1 - p.ρ₁ - p.ρ₂ := by linarith [hp.ρ_sum_le_one]

/-- Progression rate $\varpi_e = \kappa (1 - \rho_1 - \rho_2)$. -/
def CovidParams.varpiE (p : CovidParams) : ℝ := p.κ * (1 - p.ρ₁ - p.ρ₂)
theorem CovidParams.varpiE_def (p : CovidParams) : p.varpiE = p.κ * (1 - p.ρ₁ - p.ρ₂) := rfl
/-- Total removal rate $\varpi_i = \gamma_a + \gamma_i + \delta_i$. -/
def CovidParams.varpiI (p : CovidParams) : ℝ := p.γa + p.γi + p.δi
theorem CovidParams.varpiI_def (p : CovidParams) : p.varpiI = p.γa + p.γi + p.δi := rfl
/-- Total removal rate $\varpi_p = \gamma_a + \gamma_i + \delta_p$. -/
def CovidParams.varpiP (p : CovidParams) : ℝ := p.γa + p.γi + p.δp
theorem CovidParams.varpiP_def (p : CovidParams) : p.varpiP = p.γa + p.γi + p.δp := rfl
/-- Total removal rate $\varpi_h = \gamma_r + \delta_h$. -/
def CovidParams.varpiH (p : CovidParams) : ℝ := p.γr + p.δh
theorem CovidParams.varpiH_def (p : CovidParams) : p.varpiH = p.γr + p.δh := rfl

theorem CovidParams.IsValid.varpiE_pos {p : CovidParams} (hp : p.IsValid) : 0 < p.varpiE :=
  mul_pos hp.κ_pos hp.one_sub_ρ_pos
theorem CovidParams.IsValid.varpiI_pos {p : CovidParams} (hp : p.IsValid) : 0 < p.varpiI := by
  unfold CovidParams.varpiI; linarith [hp.γa_pos, hp.γi_pos, hp.δi_pos]
theorem CovidParams.IsValid.varpiP_pos {p : CovidParams} (hp : p.IsValid) : 0 < p.varpiP := by
  unfold CovidParams.varpiP; linarith [hp.γa_pos, hp.γi_pos, hp.δp_pos]
theorem CovidParams.IsValid.varpiH_pos {p : CovidParams} (hp : p.IsValid) : 0 < p.varpiH := by
  unfold CovidParams.varpiH; linarith [hp.γr_pos, hp.δh_pos]

/-- Susceptible population coordinate $S = X_0$. -/
def stateS (X : EuclideanSpace ℝ (Fin 8)) : ℝ := X 0
/-- Exposed population coordinate $E = X_1$. -/
def stateE (X : EuclideanSpace ℝ (Fin 8)) : ℝ := X 1
/-- Symptomatic infectious population coordinate $I = X_2$. -/
def stateI (X : EuclideanSpace ℝ (Fin 8)) : ℝ := X 2
/-- Super-spreader population coordinate $P = X_3$. -/
def stateP (X : EuclideanSpace ℝ (Fin 8)) : ℝ := X 3
/-- Asymptomatic infectious population coordinate $A = X_4$. -/
def stateA (X : EuclideanSpace ℝ (Fin 8)) : ℝ := X 4
/-- Hospitalized population coordinate $H = X_5$. -/
def stateH (X : EuclideanSpace ℝ (Fin 8)) : ℝ := X 5
/-- Recovered population coordinate $R = X_6$. -/
def stateR (X : EuclideanSpace ℝ (Fin 8)) : ℝ := X 6
/-- Fatality coordinate $F = X_7$. -/
def stateF (X : EuclideanSpace ℝ (Fin 8)) : ℝ := X 7

theorem stateS_def (X : EuclideanSpace ℝ (Fin 8)) : stateS X = X 0 := rfl
theorem stateE_def (X : EuclideanSpace ℝ (Fin 8)) : stateE X = X 1 := rfl
theorem stateI_def (X : EuclideanSpace ℝ (Fin 8)) : stateI X = X 2 := rfl
theorem stateP_def (X : EuclideanSpace ℝ (Fin 8)) : stateP X = X 3 := rfl
theorem stateA_def (X : EuclideanSpace ℝ (Fin 8)) : stateA X = X 4 := rfl
theorem stateH_def (X : EuclideanSpace ℝ (Fin 8)) : stateH X = X 5 := rfl
theorem stateR_def (X : EuclideanSpace ℝ (Fin 8)) : stateR X = X 6 := rfl
theorem stateF_def (X : EuclideanSpace ℝ (Fin 8)) : stateF X = X 7 := rfl

/-- Total population sum $\sum_{i=1}^8 X_i = S + E + I + P + A + H + R + F$. -/
def totalPopulation (X : EuclideanSpace ℝ (Fin 8)) : ℝ := ∑ i : Fin 8, X i
theorem totalPopulation_def (X : EuclideanSpace ℝ (Fin 8)) :
    totalPopulation X = ∑ i : Fin 8, X i := rfl
theorem totalPopulation_eq (X : EuclideanSpace ℝ (Fin 8)) :
    totalPopulation X =
      stateS X + stateE X + stateI X + stateP X + stateA X + stateH X + stateR X + stateF X := by
  rw [totalPopulation_def, Fin.sum_univ_eight]; rfl

/-- Force of infection
$\Lambda(X) = \beta \frac{I}{N} S + l \beta \frac{H}{N} S + \beta' \frac{P}{N} S +
\beta'' \frac{A}{N} S$. -/
noncomputable def forceOfInfection (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  p.β * (stateI X / p.N) * stateS X + p.l * p.β * (stateH X / p.N) * stateS X +
    p.β' * (stateP X / p.N) * stateS X + p.β'' * (stateA X / p.N) * stateS X
theorem forceOfInfection_def (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) :
    forceOfInfection p X =
      p.β * (stateI X / p.N) * stateS X + p.l * p.β * (stateH X / p.N) * stateS X +
        p.β' * (stateP X / p.N) * stateS X + p.β'' * (stateA X / p.N) * stateS X := rfl
theorem forceOfInfection_eq_mul_stateS (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) :
    forceOfInfection p X = (stateS X / p.N) *
      (p.β * stateI X + p.l * p.β * stateH X + p.β' * stateP X + p.β'' * stateA X) := by
  rw [forceOfInfection_def]; ring
theorem forceOfInfection_nonneg {p : CovidParams} (hp : p.IsNonneg)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ ODE.nonnegOrthant (Fin 8)) :
    0 ≤ forceOfInfection p X := by
  rw [forceOfInfection_eq_mul_stateS]
  have hS : 0 ≤ stateS X := hX 0; have hI : 0 ≤ stateI X := hX 2
  have hP : 0 ≤ stateP X := hX 3; have hA : 0 ≤ stateA X := hX 4; have hH : 0 ≤ stateH X := hX 5
  have := hp.N_pos; have := hp.β_nonneg; have := hp.β'_nonneg; have := hp.β''_nonneg
  have := hp.l_nonneg; positivity

/-- The right-hand side vector field $F : \mathbb{R}^8 \to \mathbb{R}^8$ of the 8-compartment
COVID-19 transmission model. -/
noncomputable def covidVectorField (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) :
    EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun i : Fin 8 ↦
    if i = 0 then
      -(p.β * (stateI X / p.N) * stateS X + p.l * p.β * (stateH X / p.N) * stateS X +
        p.β' * (stateP X / p.N) * stateS X + p.β'' * (stateA X / p.N) * stateS X)
    else if i = 1 then
      p.β * (stateI X / p.N) * stateS X + p.l * p.β * (stateH X / p.N) * stateS X +
        p.β' * (stateP X / p.N) * stateS X + p.β'' * (stateA X / p.N) * stateS X - p.κ * stateE X
    else if i = 2 then p.κ * p.ρ₁ * stateE X - (p.γa + p.γi) * stateI X - p.δi * stateI X
    else if i = 3 then p.κ * p.ρ₂ * stateE X - (p.γa + p.γi) * stateP X - p.δp * stateP X
    else if i = 4 then p.κ * (1 - p.ρ₁ - p.ρ₂) * stateE X - p.δa * stateA X
    else if i = 5 then p.γa * (stateI X + stateP X) - p.γr * stateH X - p.δh * stateH X
    else if i = 6 then p.γi * (stateI X + stateP X) + p.γr * stateH X
    else p.δi * stateI X + p.δp * stateP X + p.δa * stateA X + p.δh * stateH X

@[simp, grind =] theorem covidVectorField_apply_zero (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) :
    covidVectorField p X 0 =
      -(p.β * (stateI X / p.N) * stateS X + p.l * p.β * (stateH X / p.N) * stateS X +
        p.β' * (stateP X / p.N) * stateS X + p.β'' * (stateA X / p.N) * stateS X) := rfl
@[simp, grind =] theorem covidVectorField_apply_one (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) :
    covidVectorField p X 1 =
      p.β * (stateI X / p.N) * stateS X + p.l * p.β * (stateH X / p.N) * stateS X +
        p.β' * (stateP X / p.N) * stateS X + p.β'' * (stateA X / p.N) * stateS X -
        p.κ * stateE X := rfl
@[simp, grind =] theorem covidVectorField_apply_two (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) :
    covidVectorField p X 2 = p.κ * p.ρ₁ * stateE X - (p.γa + p.γi) * stateI X - p.δi * stateI X :=
  rfl
@[simp, grind =] theorem covidVectorField_apply_three (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) :
    covidVectorField p X 3 = p.κ * p.ρ₂ * stateE X - (p.γa + p.γi) * stateP X - p.δp * stateP X :=
  rfl
@[simp, grind =] theorem covidVectorField_apply_four (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) :
    covidVectorField p X 4 = p.κ * (1 - p.ρ₁ - p.ρ₂) * stateE X - p.δa * stateA X := rfl
@[simp, grind =] theorem covidVectorField_apply_five (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) :
    covidVectorField p X 5 = p.γa * (stateI X + stateP X) - p.γr * stateH X - p.δh * stateH X := rfl
@[simp, grind =] theorem covidVectorField_apply_six (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) :
    covidVectorField p X 6 = p.γi * (stateI X + stateP X) + p.γr * stateH X := rfl
@[simp, grind =] theorem covidVectorField_apply_seven (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) :
    covidVectorField p X 7 =
      p.δi * stateI X + p.δp * stateP X + p.δa * stateA X + p.δh * stateH X := rfl

theorem stateS_covidVectorField (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) :
    stateS (covidVectorField p X) = -forceOfInfection p X := rfl
theorem stateE_covidVectorField (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) :
    stateE (covidVectorField p X) = forceOfInfection p X - p.κ * stateE X := rfl
theorem stateI_covidVectorField (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) :
    stateI (covidVectorField p X) = p.κ * p.ρ₁ * stateE X - p.varpiI * stateI X := by
  simp only [stateI_def, covidVectorField_apply_two, CovidParams.varpiI_def]; ring
theorem stateP_covidVectorField (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) :
    stateP (covidVectorField p X) = p.κ * p.ρ₂ * stateE X - p.varpiP * stateP X := by
  simp only [stateP_def, covidVectorField_apply_three, CovidParams.varpiP_def]; ring
theorem stateA_covidVectorField (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) :
    stateA (covidVectorField p X) = p.varpiE * stateE X - p.δa * stateA X := by
  simp only [stateA_def, covidVectorField_apply_four, CovidParams.varpiE_def]
theorem stateH_covidVectorField (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) :
    stateH (covidVectorField p X) = p.γa * (stateI X + stateP X) - p.varpiH * stateH X := by
  simp only [stateH_def, covidVectorField_apply_five, CovidParams.varpiH_def]; ring
theorem stateR_covidVectorField (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) :
    stateR (covidVectorField p X) = p.γi * (stateI X + stateP X) + p.γr * stateH X := rfl
theorem stateF_covidVectorField (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) :
    stateF (covidVectorField p X) =
      p.δi * stateI X + p.δp * stateP X + p.δa * stateA X + p.δh * stateH X := rfl

/-- The 8-compartment COVID-19 vector field has vanishing total coordinate sum everywhere on
$\mathbb{R}^8$. -/
@[simp]
theorem sum_covidVectorField_eq_zero (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) :
    ∑ i : Fin 8, covidVectorField p X i = 0 := by
  rw [Fin.sum_univ_eight]
  simp only [covidVectorField_apply_zero, covidVectorField_apply_one, covidVectorField_apply_two,
    covidVectorField_apply_three, covidVectorField_apply_four, covidVectorField_apply_five,
    covidVectorField_apply_six, covidVectorField_apply_seven]; ring

/-- The polynomial vector field `covidVectorField p` is $C^n$ for every smoothness order $n$. -/
theorem contDiff_covidVectorField (p : CovidParams) {n : WithTop ℕ∞} :
    ContDiff ℝ n (covidVectorField p) := by
  have hpi : ContDiff ℝ n (fun (X : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) ↦
      covidVectorField p X i) := by
    rw [contDiff_pi]
    have hproj (j : Fin 8) : ContDiff ℝ n (fun X : EuclideanSpace ℝ (Fin 8) ↦ X j) :=
      ContinuousLinearMap.contDiff (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ)
    have h0 := hproj 0; have h1 := hproj 1; have h2 := hproj 2
    have h3 := hproj 3; have h4 := hproj 4; have h5 := hproj 5
    refine forall_fin8_defs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change ContDiff ℝ n fun X : EuclideanSpace ℝ (Fin 8) ↦
        -(p.β * (X 2 / p.N) * X 0 + p.l * p.β * (X 5 / p.N) * X 0 +
          p.β' * (X 3 / p.N) * X 0 + p.β'' * (X 4 / p.N) * X 0); fun_prop
    · change ContDiff ℝ n fun X : EuclideanSpace ℝ (Fin 8) ↦
        p.β * (X 2 / p.N) * X 0 + p.l * p.β * (X 5 / p.N) * X 0 +
          p.β' * (X 3 / p.N) * X 0 + p.β'' * (X 4 / p.N) * X 0 - p.κ * X 1; fun_prop
    · change ContDiff ℝ n fun X : EuclideanSpace ℝ (Fin 8) ↦
        p.κ * p.ρ₁ * X 1 - (p.γa + p.γi) * X 2 - p.δi * X 2; fun_prop
    · change ContDiff ℝ n fun X : EuclideanSpace ℝ (Fin 8) ↦
        p.κ * p.ρ₂ * X 1 - (p.γa + p.γi) * X 3 - p.δp * X 3; fun_prop
    · change ContDiff ℝ n fun X : EuclideanSpace ℝ (Fin 8) ↦
        p.κ * (1 - p.ρ₁ - p.ρ₂) * X 1 - p.δa * X 4; fun_prop
    · change ContDiff ℝ n fun X : EuclideanSpace ℝ (Fin 8) ↦
        p.γa * (X 2 + X 3) - p.γr * X 5 - p.δh * X 5; fun_prop
    · change ContDiff ℝ n fun X : EuclideanSpace ℝ (Fin 8) ↦
        p.γi * (X 2 + X 3) + p.γr * X 5; fun_prop
    · change ContDiff ℝ n fun X : EuclideanSpace ℝ (Fin 8) ↦
        p.δi * X 2 + p.δp * X 3 + p.δa * X 4 + p.δh * X 5; fun_prop
  exact (EuclideanSpace.equiv (Fin 8) ℝ).symm.contDiff.comp hpi

/-! ### Section 4: Feasible Region $\Omega$ and Matrix Splitting $A_1, A_2$ -/

/-- The biologically feasible region
$\Omega = \{X \in \mathbb{R}_+^8 : \sum_{i=1}^8 X_i \le N\}$. -/
def feasibleRegion (N : ℝ) : Set (EuclideanSpace ℝ (Fin 8)) :=
  {X | (∀ i : Fin 8, 0 ≤ X i) ∧ totalPopulation X ≤ N}
theorem feasibleRegion_def (N : ℝ) :
    feasibleRegion N = {X : EuclideanSpace ℝ (Fin 8) | (∀ i, 0 ≤ X i) ∧ totalPopulation X ≤ N} :=
  rfl
@[simp, grind =] theorem mem_feasibleRegion_iff {N : ℝ} {X : EuclideanSpace ℝ (Fin 8)} :
    X ∈ feasibleRegion N ↔ (∀ i : Fin 8, 0 ≤ X i) ∧ totalPopulation X ≤ N := Iff.rfl
theorem massSimplex_subset_feasibleRegion (N : ℝ) :
    ODE.massSimplex (Fin 8) N ⊆ feasibleRegion N := fun _ hX ↦ ⟨hX.1, hX.2.le⟩
theorem feasibleRegion_subset_nonnegOrthant (N : ℝ) :
    feasibleRegion N ⊆ ODE.nonnegOrthant (Fin 8) := fun _ hX ↦ hX.1
theorem coord_le_of_mem_feasibleRegion {N : ℝ} {X : EuclideanSpace ℝ (Fin 8)}
    (hX : X ∈ feasibleRegion N) (i : Fin 8) : X i ≤ N :=
  (Finset.single_le_sum (fun j _ ↦ hX.1 j) (Finset.mem_univ i)).trans hX.2
theorem feasibleRegion_subset_boxCube (N : ℝ) :
    feasibleRegion N ⊆ ODE.boxCube (Fin 8) 0 N :=
  fun _ hX i ↦ ⟨hX.1 i, coord_le_of_mem_feasibleRegion hX i⟩
theorem abs_stateS_div_le_one_of_mem_feasibleRegion {N : ℝ} (hN : 0 < N)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ feasibleRegion N) : |stateS X / N| ≤ 1 := by
  rw [stateS_def, abs_of_nonneg (div_nonneg (hX.1 0) hN.le), div_le_one hN]
  exact coord_le_of_mem_feasibleRegion hX 0

theorem norm_le_of_mem_feasibleRegion {N : ℝ} (hN : 0 ≤ N)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ feasibleRegion N) : ‖X‖ ≤ N := by
  have hsum_nn : 0 ≤ totalPopulation X := Finset.sum_nonneg fun i _ ↦ hX.1 i
  rw [← sq_le_sq₀ (norm_nonneg X) hN, EuclideanSpace.real_norm_sq_eq]
  have hle1 : ∑ i : Fin 8, X i ^ 2 ≤ (totalPopulation X) ^ 2 := by
    rw [totalPopulation_def, sq, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ hX.1 j) (Finset.mem_univ i)) (hX.1 i)
  exact hle1.trans ((sq_le_sq₀ hsum_nn hN).mpr hX.2)

theorem convex_feasibleRegion (N : ℝ) : Convex ℝ (feasibleRegion N) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [totalPopulation_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  calc a * ∑ i : Fin 8, x i + b * ∑ i : Fin 8, y i
      ≤ a * N + b * N := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = N := by rw [← add_mul, hab, one_mul]

theorem isClosed_feasibleRegion (N : ℝ) : IsClosed (feasibleRegion N) := by
  have hproj (i : Fin 8) : Continuous (fun x : EuclideanSpace ℝ (Fin 8) ↦ x i) :=
    (EuclideanSpace.proj i).continuous
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 8) ↦ totalPopulation x) := by
    change Continuous fun x : EuclideanSpace ℝ (Fin 8) ↦ ∑ i : Fin 8, x i; fun_prop
  exact (ODE.isClosed_nonnegOrthant (Fin 8)).inter (isClosed_le hcont continuous_const)

theorem isCompact_feasibleRegion (N : ℝ) : IsCompact (feasibleRegion N) := by
  by_cases hN : 0 ≤ N
  · exact isCompact_of_isClosed_isBounded (isClosed_feasibleRegion N)
      (isBounded_iff_forall_norm_le.mpr ⟨N, fun x hx ↦ norm_le_of_mem_feasibleRegion hN hx⟩)
  · have hempty : feasibleRegion N = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      hN ((Finset.sum_nonneg fun i _ ↦ hx.1 i).trans hx.2)
    exact hempty ▸ isCompact_empty

/-- The $8 \times 8$ transmission matrix $A_1$ from $F(X) = \frac{S}{N} A_1 X + A_2 X$. -/
def matrixA1 (p : CovidParams) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j : Fin 8 ↦
    if i = 0 then
      if j = 2 then -p.β else if j = 3 then -p.β'
      else if j = 4 then -p.β'' else if j = 5 then -(p.l * p.β) else 0
    else if i = 1 then
      if j = 2 then p.β else if j = 3 then p.β'
      else if j = 4 then p.β'' else if j = 5 then p.l * p.β else 0
    else 0

theorem matrixA1_def (p : CovidParams) :
    matrixA1 p = Matrix.of fun i j : Fin 8 ↦
      if i = 0 then
        if j = 2 then -p.β else if j = 3 then -p.β'
        else if j = 4 then -p.β'' else if j = 5 then -(p.l * p.β) else 0
      else if i = 1 then
        if j = 2 then p.β else if j = 3 then p.β'
        else if j = 4 then p.β'' else if j = 5 then p.l * p.β else 0
      else 0 := rfl

theorem matrixA1_apply (p : CovidParams) (i j : Fin 8) :
    matrixA1 p i j =
      if i = 0 then
        if j = 2 then -p.β else if j = 3 then -p.β'
        else if j = 4 then -p.β'' else if j = 5 then -(p.l * p.β) else 0
      else if i = 1 then
        if j = 2 then p.β else if j = 3 then p.β'
        else if j = 4 then p.β'' else if j = 5 then p.l * p.β else 0
      else 0 := rfl

/-- The $8 \times 8$ linear transition matrix $A_2$ from $F(X) = \frac{S}{N} A_1 X + A_2 X$. -/
def matrixA2 (p : CovidParams) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j : Fin 8 ↦
    if i = 1 then if j = 1 then -p.κ else 0
    else if i = 2 then if j = 1 then p.κ * p.ρ₁ else if j = 2 then -p.varpiI else 0
    else if i = 3 then if j = 1 then p.κ * p.ρ₂ else if j = 3 then -p.varpiP else 0
    else if i = 4 then if j = 1 then p.varpiE else if j = 4 then -p.δa else 0
    else if i = 5 then if j = 2 ∨ j = 3 then p.γa else if j = 5 then -p.varpiH else 0
    else if i = 6 then if j = 2 ∨ j = 3 then p.γi else if j = 5 then p.γr else 0
    else if i = 7 then
      if j = 2 then p.δi else if j = 3 then p.δp
      else if j = 4 then p.δa else if j = 5 then p.δh else 0
    else 0

theorem matrixA2_def (p : CovidParams) :
    matrixA2 p = Matrix.of fun i j : Fin 8 ↦
      if i = 1 then if j = 1 then -p.κ else 0
      else if i = 2 then if j = 1 then p.κ * p.ρ₁ else if j = 2 then -p.varpiI else 0
      else if i = 3 then if j = 1 then p.κ * p.ρ₂ else if j = 3 then -p.varpiP else 0
      else if i = 4 then if j = 1 then p.varpiE else if j = 4 then -p.δa else 0
      else if i = 5 then if j = 2 ∨ j = 3 then p.γa else if j = 5 then -p.varpiH else 0
      else if i = 6 then if j = 2 ∨ j = 3 then p.γi else if j = 5 then p.γr else 0
      else if i = 7 then
        if j = 2 then p.δi else if j = 3 then p.δp
        else if j = 4 then p.δa else if j = 5 then p.δh else 0
      else 0 := rfl

theorem matrixA2_apply (p : CovidParams) (i j : Fin 8) :
    matrixA2 p i j =
      if i = 1 then if j = 1 then -p.κ else 0
      else if i = 2 then if j = 1 then p.κ * p.ρ₁ else if j = 2 then -p.varpiI else 0
      else if i = 3 then if j = 1 then p.κ * p.ρ₂ else if j = 3 then -p.varpiP else 0
      else if i = 4 then if j = 1 then p.varpiE else if j = 4 then -p.δa else 0
      else if i = 5 then if j = 2 ∨ j = 3 then p.γa else if j = 5 then -p.varpiH else 0
      else if i = 6 then if j = 2 ∨ j = 3 then p.γi else if j = 5 then p.γr else 0
      else if i = 7 then
        if j = 2 then p.δi else if j = 3 then p.δp
        else if j = 4 then p.δa else if j = 5 then p.δh else 0
      else 0 := rfl

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin 8)` associated to `matrixA1 p`. -/
noncomputable def linMapA1 (p : CovidParams) :
    EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
  (Matrix.toEuclideanLin (matrixA1 p)).toContinuousLinearMap
/-- Continuous linear operator on `EuclideanSpace ℝ (Fin 8)` associated to `matrixA2 p`. -/
noncomputable def linMapA2 (p : CovidParams) :
    EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
  (Matrix.toEuclideanLin (matrixA2 p)).toContinuousLinearMap
theorem linMapA1_apply (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    linMapA1 p X i = ∑ j : Fin 8, matrixA1 p i j * X j := by
  change (matrixA1 p).mulVec X.ofLp i = _; simp [Matrix.mulVec, dotProduct]
theorem linMapA2_apply (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    linMapA2 p X i = ∑ j : Fin 8, matrixA2 p i j * X j := by
  change (matrixA2 p).mulVec X.ofLp i = _; simp [Matrix.mulVec, dotProduct]

/-- **Matrix decomposition of the COVID-19 vector field**: for $N \ne 0$ and every
$X \in \mathbb{R}^8$, $F(X) = \frac{S}{N} A_1 X + A_2 X$. -/
theorem covidVectorField_eq_matrixA1_add_matrixA2 (p : CovidParams) (hN : p.N ≠ 0)
    (X : EuclideanSpace ℝ (Fin 8)) :
    covidVectorField p X = (stateS X / p.N) • linMapA1 p X + linMapA2 p X := by
  ext i; revert i
  refine forall_fin8_defs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> {
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, linMapA1_apply, linMapA2_apply,
      Fin.sum_univ_eight, Fin.sum_univ_eight]
    simp only [covidVectorField, matrixA1, matrixA2, Matrix.of_apply,
      CovidParams.varpiE, CovidParams.varpiI, CovidParams.varpiP, CovidParams.varpiH,
      stateS, stateE, stateI, stateP, stateA, stateH, Fin.isValue, Fin.reduceEq,
      or_self, or_true, true_or, ↓reduceIte]
    field_simp [hN]; ring }

/-- **Inward-pointing boundary condition on the nonnegative orthant**: under
`CovidParams.IsNonneg`, whenever $X \in \mathbb{R}_+^8$ has $X_i = 0$, the $i$-th component of
`covidVectorField p X` is nonnegative. -/
theorem covidVectorField_inward_on_nonnegOrthant {p : CovidParams} (hp : p.IsNonneg)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ ODE.nonnegOrthant (Fin 8))
    (i : Fin 8) (hXi : X i = 0) :
    0 ≤ covidVectorField p X i := by
  have hS : 0 ≤ stateS X := hX 0; have hE : 0 ≤ stateE X := hX 1; have hI : 0 ≤ stateI X := hX 2
  have hP : 0 ≤ stateP X := hX 3; have hA : 0 ≤ stateA X := hX 4; have hH : 0 ≤ stateH X := hX 5
  have := hp.κ_nonneg; have := hp.ρ₁_nonneg; have := hp.ρ₂_nonneg; have := hp.one_sub_ρ_nonneg
  have := hp.γa_nonneg; have := hp.γi_nonneg; have := hp.γr_nonneg
  have := hp.δi_nonneg; have := hp.δp_nonneg; have := hp.δh_nonneg; have := hp.δa_nonneg
  revert i; refine forall_fin8_defs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hS0; change 0 ≤ -forceOfInfection p X; have h0 : stateS X = 0 := hS0
    rw [forceOfInfection_eq_mul_stateS, h0, zero_div, zero_mul, neg_zero]
  · intro hE0; change 0 ≤ forceOfInfection p X - p.κ * stateE X
    have h1 : stateE X = 0 := hE0; rw [h1, mul_zero, sub_zero]; exact forceOfInfection_nonneg hp hX
  · intro hI0; change 0 ≤ p.κ * p.ρ₁ * stateE X - (p.γa + p.γi) * stateI X - p.δi * stateI X
    have h2 : stateI X = 0 := hI0; rw [h2]; simp only [mul_zero, sub_zero]; positivity
  · intro hP0; change 0 ≤ p.κ * p.ρ₂ * stateE X - (p.γa + p.γi) * stateP X - p.δp * stateP X
    have h3 : stateP X = 0 := hP0; rw [h3]; simp only [mul_zero, sub_zero]; positivity
  · intro hA0; change 0 ≤ p.κ * (1 - p.ρ₁ - p.ρ₂) * stateE X - p.δa * stateA X
    have h4 : stateA X = 0 := hA0; rw [h4]; simp only [mul_zero, sub_zero]; positivity
  · intro hH0; change 0 ≤ p.γa * (stateI X + stateP X) - p.γr * stateH X - p.δh * stateH X
    have h5 : stateH X = 0 := hH0; rw [h5]; simp only [mul_zero, sub_zero]; positivity
  · intro _; change 0 ≤ p.γi * (stateI X + stateP X) + p.γr * stateH X; positivity
  · intro _; change 0 ≤ p.δi * stateI X + p.δp * stateP X + p.δa * stateA X + p.δh * stateH X
    positivity

/-- Explicit Lipschitz bound for `covidVectorField p` on `ODE.boxCube (Fin 8) 0 N₀`. -/
theorem lipschitzOnWith_covidVectorField_boxCube (p : CovidParams) (hN : 0 < p.N)
    {N₀ : ℝ} (hN₀ : 0 ≤ N₀) :
    LipschitzOnWith ((4 * N₀ / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖).toNNReal
      (covidVectorField p) (ODE.boxCube (Fin 8) 0 N₀) := by
  have hK_nn : 0 ≤ (4 * N₀ / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖ := by positivity
  refine LipschitzOnWith.of_dist_le_mul fun X hX Y hY ↦ ?_
  rw [Real.coe_toNNReal _ hK_nn, dist_eq_norm, dist_eq_norm,
    covidVectorField_eq_matrixA1_add_matrixA2 p hN.ne' X,
    covidVectorField_eq_matrixA1_add_matrixA2 p hN.ne' Y]
  have hdecomp :
      ((stateS X / p.N) • linMapA1 p X + linMapA2 p X) -
        ((stateS Y / p.N) • linMapA1 p Y + linMapA2 p Y) =
      (stateS X / p.N) • linMapA1 p (X - Y) +
        ((stateS X - stateS Y) / p.N) • linMapA1 p Y + linMapA2 p (X - Y) := by
    simp only [map_sub, sub_div, sub_smul, smul_sub]; abel
  have hSX : |stateS X / p.N| ≤ N₀ / p.N := by
    rw [stateS_def, abs_of_nonneg (div_nonneg (hX 0).1 hN.le)]
    exact div_le_div_of_nonneg_right (hX 0).2 hN.le
  have hSdiff : |(stateS X - stateS Y) / p.N| ≤ ‖X - Y‖ / p.N := by
    rw [abs_div, abs_of_pos hN]
    have h0 : |stateS X - stateS Y| ≤ ‖X - Y‖ := by
      simpa only [stateS_def, PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (X - Y) 0
    exact div_le_div_of_nonneg_right h0 hN.le
  have hY_norm : ‖Y‖ ≤ 3 * N₀ := by
    rw [← sq_le_sq₀ (norm_nonneg Y) (by positivity), EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin 8, Y i ^ 2
        ≤ ∑ _i : Fin 8, N₀ ^ 2 := Finset.sum_le_sum fun i _ ↦
          (sq_le_sq₀ (hY i).1 hN₀).mpr (hY i).2
      _ = 8 * N₀ ^ 2 := by simp
      _ ≤ (3 * N₀) ^ 2 := by nlinarith
  have h1 : ‖(stateS X / p.N) • linMapA1 p (X - Y)‖ ≤
      (N₀ / p.N) * ‖linMapA1 p‖ * ‖X - Y‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul hSX ((linMapA1 p).le_opNorm (X - Y)) (norm_nonneg _) (by positivity)
  have h2 : ‖((stateS X - stateS Y) / p.N) • linMapA1 p Y‖ ≤
      (3 * N₀ / p.N) * ‖linMapA1 p‖ * ‖X - Y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hAY : ‖linMapA1 p Y‖ ≤ ‖linMapA1 p‖ * (3 * N₀) :=
      ((linMapA1 p).le_opNorm Y).trans (mul_le_mul_of_nonneg_left hY_norm (norm_nonneg _))
    calc |(stateS X - stateS Y) / p.N| * ‖linMapA1 p Y‖
        ≤ (‖X - Y‖ / p.N) * (‖linMapA1 p‖ * (3 * N₀)) :=
          mul_le_mul hSdiff hAY (norm_nonneg _) (by positivity)
      _ = (3 * N₀ / p.N) * ‖linMapA1 p‖ * ‖X - Y‖ := by ring
  have h3 : ‖linMapA2 p (X - Y)‖ ≤ ‖linMapA2 p‖ * ‖X - Y‖ := (linMapA2 p).le_opNorm (X - Y)
  rw [hdecomp]
  have htri :
      ‖(stateS X / p.N) • linMapA1 p (X - Y) +
          ((stateS X - stateS Y) / p.N) • linMapA1 p Y + linMapA2 p (X - Y)‖ ≤
        ‖(stateS X / p.N) • linMapA1 p (X - Y)‖ +
          ‖((stateS X - stateS Y) / p.N) • linMapA1 p Y‖ + ‖linMapA2 p (X - Y)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hring :
      (N₀ / p.N) * ‖linMapA1 p‖ * ‖X - Y‖ +
        (3 * N₀ / p.N) * ‖linMapA1 p‖ * ‖X - Y‖ + ‖linMapA2 p‖ * ‖X - Y‖ =
      ((4 * N₀ / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) * ‖X - Y‖ := by ring
  linarith

end Papers.arxiv_2501_03428
