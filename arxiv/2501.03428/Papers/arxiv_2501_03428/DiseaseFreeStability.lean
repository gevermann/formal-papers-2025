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

public import Papers.arxiv_2501_03428.ModelAndReproduction

/-!
# Disease-Free Equilibrium, Lyapunov Analysis, and Global Convergence to $\mathcal{E}_{\mathrm{DF}}$

This module formalizes Theorem 4.3 (lines 555–645) of Section 4 of
Khalighi, Lahti, Ndaïrou, Rashkov, and Torres, *Fractional modelling of COVID-19 transmission
incorporating asymptomatic and super-spreader individuals* (`arXiv:2501.03428v1`), together with
the exact global-attractivity erratum and its strict-Lyapunov convergence repair:

1. **Disease-Free Equilibrium $DFE$ and Equilibrium Manifold $\mathcal{E}_{\mathrm{DF}}$**:
   `diseaseFreeEquilibrium`, `diseaseFreeManifold`, `covidVectorField_eq_zero_iff_on_nonneg`,
   `diseaseFree_invariance_characterization`.
2. **Paper Linear Lyapunov Function $V$**: `lyapunovB0`..`B4`, `lyapunovV`,
   `lyapunovDirectionalDeriv`, `lyapunovDirectionalDeriv_eq`,
   `lyapunovDirectionalDeriv_le_on_feasibleRegion`, `caputoDeriv_lyapunovV_le_on_feasibleRegion`,
   `lyapunovV_volterra_le_initial`.
3. **Case-2 Disproofs for Theorem 4.3 (Non-Isolated Disease-Free Equilibria)**:
   `recoveredDiseaseFreeState`, `errata_theorem4_3_stationary_equilibrium_ne_dfe`,
   `theorem4_3_standing_hypotheses_nonvacuous`,
   `theorem4_3_dfe_not_globally_asymptotically_stable`,
   `theorem4_3_dfe_not_globally_asymptotically_stable_fractional`, and
   `theorem4_3_dfe_not_locally_attracting_on_simplex`, showing that stationary disease-free
   states $(N - \varepsilon, 0, 0, 0, 0, 0, \varepsilon, 0)$ remain at constant positive distance
   $\sqrt{2}\,\varepsilon$ from $DFE$ even when $\mathcal{R}_0 < 1$.
4. **Repaired Global Convergence to $\mathcal{E}_{\mathrm{DF}}$ ($\mathcal{R}_0 < 1$)**:
   perturbed strict linear Lyapunov function `perturbedLyapunovV` satisfying
   $\dot V_\eta(X) \le -c V_\eta(X)$ ($c > 0$) on $\Omega$, yielding exponential decay
   `ode_perturbedLyapunovV_exp_decay`, convergence of all five infected compartments to $0$
   (`ode_infected_tendsto_zero_of_R0_lt_one`), convergence of every global integer-order trajectory
   in $\Omega$ to a specific equilibrium in $\mathcal{E}_{\mathrm{DF}}$
   (`ode_exists_limit_in_diseaseFreeManifold_of_R0_lt_one`), and a uniform fractional integral
   decay bound for commensurate orders $\alpha > 0$
   (`volterra_riemannLiouvilleIntegral_perturbedLyapunovV_le`).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2501_03428

private lemma forall_fin8_dfs {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (i : Fin 8) : P i := by
  fin_cases i <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7

/-! ### 1. Disease-Free Equilibrium $DFE$ and Equilibrium Manifold $\mathcal{E}_{\mathrm{DF}}$ -/

/-- The disease-free equilibrium $DFE = (N, 0, 0, 0, 0, 0, 0, 0)$. -/
noncomputable def diseaseFreeEquilibrium (N : ℝ) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun i : Fin 8 ↦ if i = 0 then N else 0
@[simp, grind =] theorem stateS_diseaseFreeEquilibrium (N : ℝ) :
    stateS (diseaseFreeEquilibrium N) = N := rfl
@[simp, grind =] theorem stateE_diseaseFreeEquilibrium (N : ℝ) :
    stateE (diseaseFreeEquilibrium N) = 0 := rfl
@[simp, grind =] theorem stateI_diseaseFreeEquilibrium (N : ℝ) :
    stateI (diseaseFreeEquilibrium N) = 0 := rfl
@[simp, grind =] theorem stateP_diseaseFreeEquilibrium (N : ℝ) :
    stateP (diseaseFreeEquilibrium N) = 0 := rfl
@[simp, grind =] theorem stateA_diseaseFreeEquilibrium (N : ℝ) :
    stateA (diseaseFreeEquilibrium N) = 0 := rfl
@[simp, grind =] theorem stateH_diseaseFreeEquilibrium (N : ℝ) :
    stateH (diseaseFreeEquilibrium N) = 0 := rfl
@[simp, grind =] theorem stateR_diseaseFreeEquilibrium (N : ℝ) :
    stateR (diseaseFreeEquilibrium N) = 0 := rfl
@[simp, grind =] theorem stateF_diseaseFreeEquilibrium (N : ℝ) :
    stateF (diseaseFreeEquilibrium N) = 0 := rfl
@[simp] theorem totalPopulation_diseaseFreeEquilibrium (N : ℝ) :
    totalPopulation (diseaseFreeEquilibrium N) = N := by rw [totalPopulation_eq]; simp
theorem diseaseFreeEquilibrium_mem_massSimplex {N : ℝ} (hN : 0 ≤ N) :
    diseaseFreeEquilibrium N ∈ ODE.massSimplex (Fin 8) N := by
  refine ⟨fun i ↦ ?_, totalPopulation_diseaseFreeEquilibrium N⟩
  by_cases hi : i = 0 <;> simp [diseaseFreeEquilibrium, hi, hN]
theorem diseaseFreeEquilibrium_mem_feasibleRegion {N : ℝ} (hN : 0 ≤ N) :
    diseaseFreeEquilibrium N ∈ feasibleRegion N :=
  massSimplex_subset_feasibleRegion N (diseaseFreeEquilibrium_mem_massSimplex hN)
@[simp] theorem covidVectorField_diseaseFreeEquilibrium (p : CovidParams) :
    covidVectorField p (diseaseFreeEquilibrium p.N) = 0 := by
  ext i; revert i
  refine forall_fin8_dfs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [PiLp.zero_apply, covidVectorField_apply_zero, covidVectorField_apply_one,
      covidVectorField_apply_two, covidVectorField_apply_three, covidVectorField_apply_four,
      covidVectorField_apply_five, covidVectorField_apply_six, covidVectorField_apply_seven,
      stateS_diseaseFreeEquilibrium, stateE_diseaseFreeEquilibrium, stateI_diseaseFreeEquilibrium,
      stateP_diseaseFreeEquilibrium, stateA_diseaseFreeEquilibrium, stateH_diseaseFreeEquilibrium,
      zero_div, mul_zero, zero_mul, add_zero, sub_zero, neg_zero]

/-- The disease-free equilibrium manifold $\{X \in \Omega : E = I = P = A = H = 0\}$. -/
def diseaseFreeManifold (N : ℝ) : Set (EuclideanSpace ℝ (Fin 8)) :=
  {X ∈ feasibleRegion N |
    stateE X = 0 ∧ stateI X = 0 ∧ stateP X = 0 ∧ stateA X = 0 ∧ stateH X = 0}
@[simp, grind =] theorem mem_diseaseFreeManifold_iff {N : ℝ} {X : EuclideanSpace ℝ (Fin 8)} :
    X ∈ diseaseFreeManifold N ↔
      X ∈ feasibleRegion N ∧
        stateE X = 0 ∧ stateI X = 0 ∧ stateP X = 0 ∧ stateA X = 0 ∧ stateH X = 0 := Iff.rfl

/-- On $\mathbb{R}_+^8$, for valid parameters $p$, `covidVectorField p X = 0` iff
$E = I = P = A = H = 0$. -/
theorem covidVectorField_eq_zero_iff_on_nonneg {p : CovidParams} (hp : p.IsValid)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ ODE.nonnegOrthant (Fin 8)) :
    covidVectorField p X = 0 ↔
      stateE X = 0 ∧ stateI X = 0 ∧ stateP X = 0 ∧ stateA X = 0 ∧ stateH X = 0 := by
  constructor
  · intro hF
    have hF7 : covidVectorField p X 7 = 0 := by rw [hF]; rfl
    have hF1 : covidVectorField p X 1 = 0 := by rw [hF]; rfl
    rw [covidVectorField_apply_seven] at hF7
    have hI_nn : 0 ≤ stateI X := hX 2; have hP_nn : 0 ≤ stateP X := hX 3
    have hA_nn : 0 ≤ stateA X := hX 4; have hH_nn : 0 ≤ stateH X := hX 5
    have h1 := mul_nonneg hp.δi_pos.le hI_nn; have h2 := mul_nonneg hp.δp_pos.le hP_nn
    have h3 := mul_nonneg hp.δa_pos.le hA_nn; have h4 := mul_nonneg hp.δh_pos.le hH_nn
    have hI0 := (mul_eq_zero.mp (by linarith : p.δi * stateI X = 0)).resolve_left hp.δi_pos.ne'
    have hP0 := (mul_eq_zero.mp (by linarith : p.δp * stateP X = 0)).resolve_left hp.δp_pos.ne'
    have hA0 := (mul_eq_zero.mp (by linarith : p.δa * stateA X = 0)).resolve_left hp.δa_pos.ne'
    have hH0 := (mul_eq_zero.mp (by linarith : p.δh * stateH X = 0)).resolve_left hp.δh_pos.ne'
    rw [covidVectorField_apply_one, hI0, hP0, hA0, hH0] at hF1
    have hκE : p.κ * stateE X = 0 := by
      have : p.β * (0 / p.N) * stateS X + p.l * p.β * (0 / p.N) * stateS X +
          p.β' * (0 / p.N) * stateS X + p.β'' * (0 / p.N) * stateS X = 0 := by ring
      linarith
    exact ⟨(mul_eq_zero.mp hκE).resolve_left hp.κ_pos.ne', hI0, hP0, hA0, hH0⟩
  · rintro ⟨hE, hI, hP, hA, hH⟩; ext i; revert i
    refine forall_fin8_dfs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [PiLp.zero_apply, covidVectorField_apply_zero, covidVectorField_apply_one,
        covidVectorField_apply_two, covidVectorField_apply_three, covidVectorField_apply_four,
        covidVectorField_apply_five, covidVectorField_apply_six, covidVectorField_apply_seven,
        hE, hI, hP, hA, hH, zero_div, mul_zero, zero_mul, add_zero, sub_zero, neg_zero]

/-! ### 2. Linear Lyapunov Function $V$ of Theorem 4.3 -/

/-- First Lyapunov coefficient $b_0 = \delta_a \varpi_i \varpi_p \varpi_h$. -/
def CovidParams.lyapunovB0 (p : CovidParams) : ℝ := p.δa * p.varpiI * p.varpiP * p.varpiH
/-- Second Lyapunov coefficient
$b_1 = \left(\beta + \frac{\beta \gamma_a l}{\varpi_h}\right) \delta_a \varpi_h \varpi_p$. -/
noncomputable def CovidParams.lyapunovB1 (p : CovidParams) : ℝ :=
  (p.β + p.β * p.γa * p.l / p.varpiH) * p.δa * p.varpiH * p.varpiP
/-- Third Lyapunov coefficient
$b_2 = \left(\beta' + \frac{\beta \gamma_a l}{\varpi_h}\right) \delta_a \varpi_i \varpi_h$. -/
noncomputable def CovidParams.lyapunovB2 (p : CovidParams) : ℝ :=
  (p.β' + p.β * p.γa * p.l / p.varpiH) * p.δa * p.varpiI * p.varpiH
/-- Fourth Lyapunov coefficient $b_3 = \beta'' \varpi_i \varpi_h \varpi_p$. -/
def CovidParams.lyapunovB3 (p : CovidParams) : ℝ := p.β'' * p.varpiI * p.varpiH * p.varpiP
/-- Fifth Lyapunov coefficient $b_4 = \beta l \delta_a \varpi_i \varpi_p$. -/
def CovidParams.lyapunovB4 (p : CovidParams) : ℝ := p.β * p.l * p.δa * p.varpiI * p.varpiP

theorem CovidParams.IsValid.lyapunovB0_pos {p : CovidParams} (hp : p.IsValid) :
    0 < p.lyapunovB0 := by
  unfold CovidParams.lyapunovB0
  have := hp.δa_pos; have := hp.varpiI_pos; have := hp.varpiP_pos; have := hp.varpiH_pos; positivity
theorem CovidParams.IsValid.lyapunovB1_pos {p : CovidParams} (hp : p.IsValid) :
    0 < p.lyapunovB1 := by
  unfold CovidParams.lyapunovB1
  have := hp.β_pos; have := hp.γa_pos; have := hp.l_pos
  have := hp.δa_pos; have := hp.varpiP_pos; have := hp.varpiH_pos; positivity
theorem CovidParams.IsValid.lyapunovB2_pos {p : CovidParams} (hp : p.IsValid) :
    0 < p.lyapunovB2 := by
  unfold CovidParams.lyapunovB2
  have := hp.β_pos; have := hp.β'_pos; have := hp.γa_pos; have := hp.l_pos
  have := hp.δa_pos; have := hp.varpiI_pos; have := hp.varpiH_pos; positivity
theorem CovidParams.IsValid.lyapunovB3_pos {p : CovidParams} (hp : p.IsValid) :
    0 < p.lyapunovB3 := by
  unfold CovidParams.lyapunovB3
  have := hp.β''_pos; have := hp.varpiI_pos; have := hp.varpiP_pos; have := hp.varpiH_pos
  positivity
theorem CovidParams.IsValid.lyapunovB4_pos {p : CovidParams} (hp : p.IsValid) :
    0 < p.lyapunovB4 := by
  unfold CovidParams.lyapunovB4
  have := hp.β_pos; have := hp.l_pos; have := hp.δa_pos
  have := hp.varpiI_pos; have := hp.varpiP_pos; positivity

/-- The linear Lyapunov function $V(X) = b_0 E + b_1 I + b_2 P + b_3 A + b_4 H$. -/
noncomputable def lyapunovV (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  p.lyapunovB0 * stateE X + p.lyapunovB1 * stateI X + p.lyapunovB2 * stateP X +
    p.lyapunovB3 * stateA X + p.lyapunovB4 * stateH X
theorem lyapunovV_def (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) :
    lyapunovV p X =
      p.lyapunovB0 * stateE X + p.lyapunovB1 * stateI X + p.lyapunovB2 * stateP X +
        p.lyapunovB3 * stateA X + p.lyapunovB4 * stateH X := rfl

theorem lyapunovV_nonneg {p : CovidParams} (hp : p.IsValid)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ ODE.nonnegOrthant (Fin 8)) :
    0 ≤ lyapunovV p X := by
  rw [lyapunovV_def]
  have := hp.lyapunovB0_pos; have := hp.lyapunovB1_pos; have := hp.lyapunovB2_pos
  have := hp.lyapunovB3_pos; have := hp.lyapunovB4_pos
  have h1 : 0 ≤ stateE X := hX 1; have h2 : 0 ≤ stateI X := hX 2; have h3 : 0 ≤ stateP X := hX 3
  have h4 : 0 ≤ stateA X := hX 4; have h5 : 0 ≤ stateH X := hX 5; positivity

theorem lyapunovV_eq_zero_iff_on_nonneg {p : CovidParams} (hp : p.IsValid)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ ODE.nonnegOrthant (Fin 8)) :
    lyapunovV p X = 0 ↔
      stateE X = 0 ∧ stateI X = 0 ∧ stateP X = 0 ∧ stateA X = 0 ∧ stateH X = 0 := by
  rw [lyapunovV_def]
  have hb0 := hp.lyapunovB0_pos; have hb1 := hp.lyapunovB1_pos; have hb2 := hp.lyapunovB2_pos
  have hb3 := hp.lyapunovB3_pos; have hb4 := hp.lyapunovB4_pos
  have hE_nn : 0 ≤ stateE X := hX 1; have hI_nn : 0 ≤ stateI X := hX 2
  have hP_nn : 0 ≤ stateP X := hX 3; have hA_nn : 0 ≤ stateA X := hX 4
  have hH_nn : 0 ≤ stateH X := hX 5
  have h1 := mul_nonneg hb0.le hE_nn; have h2 := mul_nonneg hb1.le hI_nn
  have h3 := mul_nonneg hb2.le hP_nn; have h4 := mul_nonneg hb3.le hA_nn
  have h5 := mul_nonneg hb4.le hH_nn
  constructor
  · intro hV
    refine ⟨(mul_eq_zero.mp (by linarith : p.lyapunovB0 * stateE X = 0)).resolve_left hb0.ne',
      (mul_eq_zero.mp (by linarith : p.lyapunovB1 * stateI X = 0)).resolve_left hb1.ne',
      (mul_eq_zero.mp (by linarith : p.lyapunovB2 * stateP X = 0)).resolve_left hb2.ne',
      (mul_eq_zero.mp (by linarith : p.lyapunovB3 * stateA X = 0)).resolve_left hb3.ne',
      (mul_eq_zero.mp (by linarith : p.lyapunovB4 * stateH X = 0)).resolve_left hb4.ne'⟩
  · rintro ⟨hE, hI, hP, hA, hH⟩; simp [hE, hI, hP, hA, hH]

theorem lyapunov_coeff_I (p : CovidParams) (hH : p.varpiH ≠ 0) :
    p.lyapunovB0 * p.β + p.lyapunovB4 * p.γa - p.lyapunovB1 * p.varpiI = 0 := by
  unfold CovidParams.lyapunovB0 CovidParams.lyapunovB4 CovidParams.lyapunovB1
  field_simp [hH]; ring
theorem lyapunov_coeff_H (p : CovidParams) :
    p.lyapunovB0 * p.β * p.l - p.lyapunovB4 * p.varpiH = 0 := by
  unfold CovidParams.lyapunovB0 CovidParams.lyapunovB4; ring
theorem lyapunov_coeff_P (p : CovidParams) (hH : p.varpiH ≠ 0) :
    p.lyapunovB0 * p.β' + p.lyapunovB4 * p.γa - p.lyapunovB2 * p.varpiP = 0 := by
  unfold CovidParams.lyapunovB0 CovidParams.lyapunovB4 CovidParams.lyapunovB2
  field_simp [hH]; ring
theorem lyapunov_coeff_A (p : CovidParams) :
    p.lyapunovB0 * p.β'' - p.lyapunovB3 * p.δa = 0 := by
  unfold CovidParams.lyapunovB0 CovidParams.lyapunovB3; ring
theorem lyapunov_coeff_E (p : CovidParams) (hI : p.varpiI ≠ 0) (hP : p.varpiP ≠ 0)
    (hδa : p.δa ≠ 0) (hH : p.varpiH ≠ 0) :
    p.lyapunovB1 * p.ρ₁ + p.lyapunovB2 * p.ρ₂ + p.lyapunovB3 * (1 - p.ρ₁ - p.ρ₂) -
        p.lyapunovB0 =
      p.δa * p.varpiI * p.varpiP * p.varpiH * (basicReproductionNumber p - 1) := by
  unfold CovidParams.lyapunovB0 CovidParams.lyapunovB1 CovidParams.lyapunovB2
    CovidParams.lyapunovB3 basicReproductionNumber
  field_simp [hI, hP, hδa, hH]; ring

/-- Directional derivative of `lyapunovV` along `covidVectorField p`. -/
noncomputable def lyapunovDirectionalDeriv (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  p.lyapunovB0 * covidVectorField p X 1 + p.lyapunovB1 * covidVectorField p X 2 +
    p.lyapunovB2 * covidVectorField p X 3 + p.lyapunovB3 * covidVectorField p X 4 +
    p.lyapunovB4 * covidVectorField p X 5

/-- **Exact algebraic decomposition of `lyapunovDirectionalDeriv`**:
$\dot{V}(X) = \kappa \delta_a \varpi_i \varpi_p \varpi_h (\mathcal{R}_0 - 1) E -
b_0 \left(1 - \frac{S}{N}\right) (\beta I + l\beta H + \beta' P + \beta'' A)$. -/
theorem lyapunovDirectionalDeriv_eq {p : CovidParams} (hp : p.IsValid)
    (X : EuclideanSpace ℝ (Fin 8)) :
    lyapunovDirectionalDeriv p X =
      p.κ * p.δa * p.varpiI * p.varpiP * p.varpiH *
        (basicReproductionNumber p - 1) * stateE X -
      p.lyapunovB0 * (1 - stateS X / p.N) *
        (p.β * stateI X + p.l * p.β * stateH X + p.β' * stateP X + p.β'' * stateA X) := by
  have hI_c := lyapunov_coeff_I p hp.varpiH_pos.ne'; have hH_c := lyapunov_coeff_H p
  have hP_c := lyapunov_coeff_P p hp.varpiH_pos.ne'; have hA_c := lyapunov_coeff_A p
  have hE_c := lyapunov_coeff_E p hp.varpiI_pos.ne' hp.varpiP_pos.ne' hp.δa_pos.ne'
    hp.varpiH_pos.ne'
  have hsplit :
      lyapunovDirectionalDeriv p X =
        (p.lyapunovB0 * p.β + p.lyapunovB4 * p.γa - p.lyapunovB1 * p.varpiI) * stateI X +
        (p.lyapunovB0 * p.β * p.l - p.lyapunovB4 * p.varpiH) * stateH X +
        (p.lyapunovB0 * p.β' + p.lyapunovB4 * p.γa - p.lyapunovB2 * p.varpiP) * stateP X +
        (p.lyapunovB0 * p.β'' - p.lyapunovB3 * p.δa) * stateA X +
        p.κ * (p.lyapunovB1 * p.ρ₁ + p.lyapunovB2 * p.ρ₂ +
          p.lyapunovB3 * (1 - p.ρ₁ - p.ρ₂) - p.lyapunovB0) * stateE X -
        p.lyapunovB0 * (1 - stateS X / p.N) *
          (p.β * stateI X + p.l * p.β * stateH X + p.β' * stateP X + p.β'' * stateA X) := by
    unfold lyapunovDirectionalDeriv
    simp only [covidVectorField_apply_one, covidVectorField_apply_two,
      covidVectorField_apply_three, covidVectorField_apply_four, covidVectorField_apply_five,
      CovidParams.varpiI_def, CovidParams.varpiP_def, CovidParams.varpiH_def]; ring
  rw [hsplit, hI_c, hH_c, hP_c, hA_c, hE_c]; ring

/-- **Lyapunov upper bound on the feasible region $\Omega$**:
$\dot{V}(X) \le \kappa \delta_a \varpi_i \varpi_p \varpi_h (\mathcal{R}_0 - 1) E$. -/
theorem lyapunovDirectionalDeriv_le_on_feasibleRegion {p : CovidParams} (hp : p.IsValid)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ feasibleRegion p.N) :
    lyapunovDirectionalDeriv p X ≤
      p.κ * p.δa * p.varpiI * p.varpiP * p.varpiH *
        (basicReproductionNumber p - 1) * stateE X := by
  rw [lyapunovDirectionalDeriv_eq hp X]
  have h1S : 0 ≤ 1 - stateS X / p.N :=
    sub_nonneg.mpr ((div_le_one hp.N_pos).mpr (coord_le_of_mem_feasibleRegion hX 0))
  have := hp.lyapunovB0_pos; have := hp.β_pos; have := hp.l_pos
  have := hp.β'_pos; have := hp.β''_pos
  have hI : 0 ≤ stateI X := hX.1 2; have hP : 0 ≤ stateP X := hX.1 3
  have hA : 0 ≤ stateA X := hX.1 4; have hH : 0 ≤ stateH X := hX.1 5
  have hrem : 0 ≤ p.lyapunovB0 * (1 - stateS X / p.N) *
      (p.β * stateI X + p.l * p.β * stateH X + p.β' * stateP X + p.β'' * stateA X) := by
    positivity
  linarith

theorem lyapunovDirectionalDeriv_nonpos_of_R0_lt_one {p : CovidParams} (hp : p.IsValid)
    (hR0 : basicReproductionNumber p < 1) {X : EuclideanSpace ℝ (Fin 8)}
    (hX : X ∈ feasibleRegion p.N) :
    lyapunovDirectionalDeriv p X ≤ 0 := by
  refine (lyapunovDirectionalDeriv_le_on_feasibleRegion hp hX).trans ?_
  have hcoeff_pos : 0 < p.κ * p.δa * p.varpiI * p.varpiP * p.varpiH := by
    have := hp.κ_pos; have := hp.δa_pos
    have := hp.varpiI_pos; have := hp.varpiP_pos; have := hp.varpiH_pos; positivity
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hcoeff_pos.le (sub_nonpos.mpr hR0.le)) (hX.1 1)

/-- On `feasibleRegion p.N`, when $\mathcal{R}_0 < 1$, `lyapunovDirectionalDeriv p X = 0` iff
$E = I = P = A = H = 0$. -/
theorem lyapunovDirectionalDeriv_eq_zero_iff_on_feasibleRegion {p : CovidParams} (hp : p.IsValid)
    (hR0 : basicReproductionNumber p < 1) {X : EuclideanSpace ℝ (Fin 8)}
    (hX : X ∈ feasibleRegion p.N) :
    lyapunovDirectionalDeriv p X = 0 ↔
      stateE X = 0 ∧ stateI X = 0 ∧ stateP X = 0 ∧ stateA X = 0 ∧ stateH X = 0 := by
  constructor
  · intro h0
    rw [lyapunovDirectionalDeriv_eq hp X] at h0
    have hcoeff_pos : 0 < p.κ * p.δa * p.varpiI * p.varpiP * p.varpiH := by
      have := hp.κ_pos; have := hp.δa_pos
      have := hp.varpiI_pos; have := hp.varpiP_pos; have := hp.varpiH_pos; positivity
    have hR0_neg : basicReproductionNumber p - 1 < 0 := sub_neg.mpr hR0
    have hS_nn : 0 ≤ stateS X := hX.1 0; have hE_nn : 0 ≤ stateE X := hX.1 1
    have hI_nn : 0 ≤ stateI X := hX.1 2; have hP_nn : 0 ≤ stateP X := hX.1 3
    have hA_nn : 0 ≤ stateA X := hX.1 4; have hH_nn : 0 ≤ stateH X := hX.1 5
    have hR_nn : 0 ≤ stateR X := hX.1 6; have hF_nn : 0 ≤ stateF X := hX.1 7
    have h1S : 0 ≤ 1 - stateS X / p.N :=
      sub_nonneg.mpr ((div_le_one hp.N_pos).mpr (coord_le_of_mem_feasibleRegion hX 0))
    have hb0 := hp.lyapunovB0_pos; have hβ := hp.β_pos; have hl := hp.l_pos
    have hβ' := hp.β'_pos; have hβ'' := hp.β''_pos
    have hterm1_nonpos :
        p.κ * p.δa * p.varpiI * p.varpiP * p.varpiH *
          (basicReproductionNumber p - 1) * stateE X ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hcoeff_pos.le hR0_neg.le) hE_nn
    have hterm2_nonneg :
        0 ≤ p.lyapunovB0 * (1 - stateS X / p.N) *
          (p.β * stateI X + p.l * p.β * stateH X + p.β' * stateP X + p.β'' * stateA X) := by
      positivity
    have hE_term :
        p.κ * p.δa * p.varpiI * p.varpiP * p.varpiH *
          (basicReproductionNumber p - 1) * stateE X = 0 := by linarith
    have hE0 : stateE X = 0 :=
      (mul_eq_zero.mp hE_term).resolve_left (mul_neg_of_pos_of_neg hcoeff_pos hR0_neg).ne
    have hrem0 :
        p.lyapunovB0 * (1 - stateS X / p.N) *
          (p.β * stateI X + p.l * p.β * stateH X + p.β' * stateP X + p.β'' * stateA X) = 0 := by
      linarith
    rcases mul_eq_zero.mp hrem0 with h1 | hinf0
    · have h1S0 : 1 - stateS X / p.N = 0 := (mul_eq_zero.mp h1).resolve_left hb0.ne'
      have hSN : stateS X = p.N :=
        (div_eq_one_iff_eq hp.N_pos.ne').mp (by linarith : stateS X / p.N = 1)
      have htot := hX.2; rw [totalPopulation_eq, hSN] at htot
      exact ⟨hE0, by linarith, by linarith, by linarith, by linarith⟩
    · have hI_t := mul_nonneg hβ.le hI_nn; have hP_t := mul_nonneg hβ'.le hP_nn
      have hH_t := mul_nonneg (mul_nonneg hl.le hβ.le) hH_nn
      have hA_t := mul_nonneg hβ''.le hA_nn; have hlb_pos := mul_pos hl hβ
      exact ⟨hE0,
        (mul_eq_zero.mp (by linarith : p.β * stateI X = 0)).resolve_left hβ.ne',
        (mul_eq_zero.mp (by linarith : p.β' * stateP X = 0)).resolve_left hβ'.ne',
        (mul_eq_zero.mp (by linarith : p.β'' * stateA X = 0)).resolve_left hβ''.ne',
        (mul_eq_zero.mp (by linarith : p.l * p.β * stateH X = 0)).resolve_left hlb_pos.ne'⟩
  · rintro ⟨hE, hI, hP, hA, hH⟩; rw [lyapunovDirectionalDeriv_eq hp X, hE, hI, hP, hA, hH]; ring

private lemma riemannLiouvilleIntegral_linComb5 (c0 c1 c2 c3 c4 : ℝ) {α t : ℝ}
    {f : Fin 8 → ℝ → ℝ} (hint : ∀ i : Fin 8, RiemannLiouvilleIntegrable α 0 (f i) t) :
    riemannLiouvilleIntegral α 0
        (fun s ↦ c0 * f 1 s + c1 * f 2 s + c2 * f 3 s + c3 * f 4 s + c4 * f 5 s) t =
      c0 * riemannLiouvilleIntegral α 0 (f 1) t +
        c1 * riemannLiouvilleIntegral α 0 (f 2) t +
        c2 * riemannLiouvilleIntegral α 0 (f 3) t +
        c3 * riemannLiouvilleIntegral α 0 (f 4) t +
        c4 * riemannLiouvilleIntegral α 0 (f 5) t := by
  have h1 := (hint 1).smul c0; have h2 := (hint 2).smul c1
  have h3 := (hint 3).smul c2; have h4 := (hint 4).smul c3; have h5 := (hint 5).smul c4
  change riemannLiouvilleIntegral α 0
    (c0 • f 1 + c1 • f 2 + c2 • f 3 + c3 • f 4 + c4 • f 5) t = _
  rw [riemannLiouvilleIntegral_add (((h1.add h2).add h3).add h4) h5,
    riemannLiouvilleIntegral_add ((h1.add h2).add h3) h4,
    riemannLiouvilleIntegral_add (h1.add h2) h3, riemannLiouvilleIntegral_add h1 h2,
    riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_const_smul,
    riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_const_smul,
    riemannLiouvilleIntegral_const_smul]; simp [smul_eq_mul]

/-- **Commensurate Caputo fractional derivative of the Lyapunov function**. -/
theorem caputoDeriv_lyapunovV_le_on_feasibleRegion {p : CovidParams} (hp : p.IsValid)
    {α t : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 8)} (hXt : X t ∈ feasibleRegion p.N)
    (hdiff : ∀ i : Fin 8, ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ (fun u ↦ X u i) s)
    (hint : ∀ i : Fin 8, RiemannLiouvilleIntegrable (1 - α) 0 (deriv fun u ↦ X u i) t)
    (hcap : ∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 8)),
      caputoDeriv α 0 (fun u ↦ X u i) t = covidVectorField p (X t) i) :
    caputoDeriv α 0 (fun u ↦ lyapunovV p (X u)) t = lyapunovDirectionalDeriv p (X t) ∧
      caputoDeriv α 0 (fun u ↦ lyapunovV p (X u)) t ≤
        p.κ * p.δa * p.varpiI * p.varpiP * p.varpiH *
          (basicReproductionNumber p - 1) * stateE (X t) := by
  have hderiv_eq : EqOn (deriv fun u ↦ lyapunovV p (X u))
      (fun s ↦ p.lyapunovB0 * deriv (fun u ↦ X u 1) s +
        p.lyapunovB1 * deriv (fun u ↦ X u 2) s + p.lyapunovB2 * deriv (fun u ↦ X u 3) s +
        p.lyapunovB3 * deriv (fun u ↦ X u 4) s + p.lyapunovB4 * deriv (fun u ↦ X u 5) s)
      (Ioo 0 t) := fun s hs ↦ by
    have hd (i : Fin 8) := (hdiff i s hs).hasDerivAt
    unfold lyapunovV
    simp_rw [stateE_def, stateI_def, stateP_def, stateA_def, stateH_def]
    exact ((((((hd 1).const_mul p.lyapunovB0).add ((hd 2).const_mul p.lyapunovB1)).add
      ((hd 3).const_mul p.lyapunovB2)).add ((hd 4).const_mul p.lyapunovB3)).add
      ((hd 5).const_mul p.lyapunovB4)).deriv
  have heq : caputoDeriv α 0 (fun u ↦ lyapunovV p (X u)) t = lyapunovDirectionalDeriv p (X t) := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_congr hderiv_eq,
      riemannLiouvilleIntegral_linComb5 p.lyapunovB0 p.lyapunovB1 p.lyapunovB2 p.lyapunovB3
        p.lyapunovB4 (f := fun i ↦ deriv fun u ↦ X u i) hint]
    simp only [← caputoDeriv_def, hcap 1 (by decide), hcap 2 (by decide), hcap 3 (by decide),
      hcap 4 (by decide), hcap 5 (by decide), lyapunovDirectionalDeriv]
  exact ⟨heq, heq.le.trans (lyapunovDirectionalDeriv_le_on_feasibleRegion hp hXt)⟩

/-- **Commensurate Volterra Lyapunov stability bound**: under $\mathcal{R}_0 \le 1$, any
commensurate Volterra trajectory in `feasibleRegion p.N` satisfies
$0 \le V(X(t)) \le V(X(0))$. -/
theorem lyapunovV_volterra_le_initial {p : CovidParams} (hp : p.IsValid)
    (hR0 : basicReproductionNumber p ≤ 1) {α T t : ℝ} (hα : 0 < α) (ht : t ∈ Icc 0 T)
    {X : ℝ → EuclideanSpace ℝ (Fin 8)} (hX_cont : ContinuousOn X (Icc 0 T))
    (hX_feas : ∀ s ∈ Icc 0 T, X s ∈ feasibleRegion p.N)
    (hsol : ∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 8)),
      X t i = X 0 i + riemannLiouvilleIntegral α 0 (fun s ↦ covidVectorField p (X s) i) t) :
    0 ≤ lyapunovV p (X t) ∧ lyapunovV p (X t) ≤ lyapunovV p (X 0) := by
  refine ⟨lyapunovV_nonneg hp (hX_feas t ht).1, ?_⟩
  have hint (i : Fin 8) :
      RiemannLiouvilleIntegrable α 0 (fun s ↦ covidVectorField p (X s) i) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα
      ((((EuclideanSpace.proj i).continuous.comp
        (contDiff_covidVectorField p (n := ⊤)).continuous).comp_continuousOn hX_cont).mono
          (Icc_subset_Icc_right ht.2))
  have hV_diff :
      lyapunovV p (X t) - lyapunovV p (X 0) =
        riemannLiouvilleIntegral α 0 (fun s ↦ lyapunovDirectionalDeriv p (X s)) t := by
    unfold lyapunovV
    simp only [stateE_def, stateI_def, stateP_def, stateA_def, stateH_def]
    rw [hsol 1 (by decide), hsol 2 (by decide), hsol 3 (by decide), hsol 4 (by decide),
      hsol 5 (by decide)]
    unfold lyapunovDirectionalDeriv
    rw [riemannLiouvilleIntegral_linComb5 p.lyapunovB0 p.lyapunovB1 p.lyapunovB2 p.lyapunovB3
      p.lyapunovB4 (f := fun i s ↦ covidVectorField p (X s) i) hint]
    ring
  have hnonpos : riemannLiouvilleIntegral α 0 (fun s ↦ lyapunovDirectionalDeriv p (X s)) t ≤ 0 := by
    rw [← neg_nonneg, ← riemannLiouvilleIntegral_neg]
    refine riemannLiouvilleIntegral_nonneg hα fun s hs ↦ neg_nonneg.mpr ?_
    have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    refine (lyapunovDirectionalDeriv_le_on_feasibleRegion hp (hX_feas s hs_mem)).trans ?_
    have hcoeff_pos : 0 < p.κ * p.δa * p.varpiI * p.varpiP * p.varpiH := by
      have := hp.κ_pos; have := hp.δa_pos
      have := hp.varpiI_pos; have := hp.varpiP_pos; have := hp.varpiH_pos; positivity
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hcoeff_pos.le (sub_nonpos.mpr hR0))
      ((hX_feas s hs_mem).1 1)
  linarith

/-! ### 3. Erratum 3 (Theorem 4.3) and Invariance Characterization -/

/-- Concrete valid parameter tuple satisfying $\mathcal{R}_0 < 1$. -/
noncomputable def sampleSubcriticalParams : CovidParams :=
  ⟨1 / 10, 1 / 10, 1 / 10, 1, 1, 1 / 4, 1 / 4, 1, 1, 1, 1, 1, 1, 1, 100⟩
theorem sampleSubcriticalParams_isValid_and_R0_lt_one :
    sampleSubcriticalParams.IsValid ∧ basicReproductionNumber sampleSubcriticalParams < 1 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    norm_num [sampleSubcriticalParams, basicReproductionNumber_def, CovidParams.varpiH_def,
      CovidParams.varpiI_def, CovidParams.varpiP_def]

/-- Disease-free stationary state $X_\varepsilon = (N - \varepsilon, 0, 0, 0, 0, 0, \varepsilon, 0)$
with recovered subpopulation $\varepsilon$. -/
noncomputable def recoveredDiseaseFreeState (N ε : ℝ) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun i : Fin 8 ↦ if i = 0 then N - ε else if i = 6 then ε else 0

/-- For any parameters $p$ and any $0 < \varepsilon \le p.N$, the constant trajectory
$X(t) \equiv X_\varepsilon = (p.N - \varepsilon, 0, 0, 0, 0, 0, \varepsilon, 0)$ lies in
`feasibleRegion p.N` with $\mathrm{totalPopulation}\,X_\varepsilon = p.N$, is a stationary
equilibrium of the COVID-19 system, and satisfies $\|X(t) - DFE\| = \sqrt{2}\,\varepsilon > 0$ for
all $t$, hence does not converge to $DFE$. -/
theorem errata_theorem4_3_stationary_equilibrium_ne_dfe (p : CovidParams)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ p.N) :
    let Xε := recoveredDiseaseFreeState p.N ε
    Xε ∈ feasibleRegion p.N ∧ totalPopulation Xε = p.N ∧ covidVectorField p Xε = 0 ∧
      lyapunovV p Xε = 0 ∧ lyapunovDirectionalDeriv p Xε = 0 ∧
      (∀ α : Fin 8 → ℝ, ∀ t : ℝ, ∀ i : Fin 8,
        caputoDeriv (α i) 0 (fun _ ↦ Xε i) t = covidVectorField p Xε i) ∧
      ‖Xε - diseaseFreeEquilibrium p.N‖ = Real.sqrt 2 * ε ∧
      0 < ‖Xε - diseaseFreeEquilibrium p.N‖ := by
  intro Xε
  have htot : totalPopulation Xε = p.N := by
    rw [totalPopulation_def, Fin.sum_univ_eight]
    simp only [Xε, recoveredDiseaseFreeState, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  have hmem : Xε ∈ feasibleRegion p.N := ⟨by
    refine forall_fin8_dfs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [Xε, recoveredDiseaseFreeState, hε_pos.le, sub_nonneg.mpr hε_le], htot.le⟩
  have hvec : covidVectorField p Xε = 0 := by
    ext i; revert i
    refine forall_fin8_dfs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [PiLp.zero_apply, covidVectorField_apply_zero, covidVectorField_apply_one,
        covidVectorField_apply_two, covidVectorField_apply_three, covidVectorField_apply_four,
        covidVectorField_apply_five, covidVectorField_apply_six, covidVectorField_apply_seven,
        stateS_def, stateE_def, stateI_def, stateP_def, stateA_def, stateH_def,
        Xε, recoveredDiseaseFreeState, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        zero_div, mul_zero, zero_mul, add_zero, sub_zero, neg_zero]
  have hV : lyapunovV p Xε = 0 := by
    simp only [lyapunovV, stateE_def, stateI_def, stateP_def, stateA_def, stateH_def,
      Xε, recoveredDiseaseFreeState, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, add_zero]
  have hdV : lyapunovDirectionalDeriv p Xε = 0 := by simp [lyapunovDirectionalDeriv, hvec]
  have hcap : ∀ α : Fin 8 → ℝ, ∀ t : ℝ, ∀ i : Fin 8,
      caputoDeriv (α i) 0 (fun _ ↦ Xε i) t = covidVectorField p Xε i := fun α t i ↦ by
    rw [caputoDeriv_const, hvec, PiLp.zero_apply]
  have hnorm : ‖Xε - diseaseFreeEquilibrium p.N‖ = Real.sqrt 2 * ε := by
    have hsq : ‖Xε - diseaseFreeEquilibrium p.N‖ ^ 2 = (Real.sqrt 2 * ε) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_eight, mul_pow, Real.sq_sqrt (by norm_num)]
      simp only [Xε, recoveredDiseaseFreeState, diseaseFreeEquilibrium, PiLp.sub_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  exact ⟨hmem, htot, hvec, hV, hdV, hcap, hnorm, hnorm ▸ by positivity⟩

/-- **Standing-hypothesis non-vacuity for Theorem 4.3**: there exists a strictly valid parameter
tuple $p$ with $\mathcal{R}_0(p) < 1$. -/
theorem theorem4_3_standing_hypotheses_nonvacuous :
    ∃ p : CovidParams, p.IsValid ∧ basicReproductionNumber p < 1 :=
  ⟨sampleSubcriticalParams, sampleSubcriticalParams_isValid_and_R0_lt_one⟩

/-- **Case-2 refutation of Theorem 4.3 (global asymptotic stability of $DFE$ for
$\mathcal{R}_0 < 1$)**: under all standing hypotheses of the model (`p.IsValid` and
$\mathcal{R}_0(p) < 1$), it is false that every integer-order trajectory starting in
`feasibleRegion p.N` converges to the single point $DFE = (N, 0, 0, 0, 0, 0, 0, 0)$. -/
theorem theorem4_3_dfe_not_globally_asymptotically_stable :
    ¬ (∀ p : CovidParams, p.IsValid → basicReproductionNumber p < 1 →
      ∀ X₀ ∈ feasibleRegion p.N,
        ∃ X : ℝ → EuclideanSpace ℝ (Fin 8),
          ContinuousOn X (Ici 0) ∧ X 0 = X₀ ∧
          (∀ t > 0, HasDerivAt X (covidVectorField p (X t)) t) ∧
          Tendsto X atTop (𝓝 (diseaseFreeEquilibrium p.N))) := by
  intro hGAS
  obtain ⟨hp, hR0⟩ := sampleSubcriticalParams_isValid_and_R0_lt_one
  set p := sampleSubcriticalParams
  let X₀ : EuclideanSpace ℝ (Fin 8) := recoveredDiseaseFreeState p.N p.N
  have hstat := errata_theorem4_3_stationary_equilibrium_ne_dfe p hp.N_pos le_rfl
  dsimp only at hstat
  have hX₀_mem : X₀ ∈ feasibleRegion p.N := hstat.1
  have hX₀_vec : covidVectorField p X₀ = 0 := hstat.2.2.1
  have hX₀_norm_pos : 0 < ‖X₀ - diseaseFreeEquilibrium p.N‖ := hstat.2.2.2.2.2.2.2
  have hX₀_ne : X₀ ≠ diseaseFreeEquilibrium p.N :=
    sub_ne_zero.mp (norm_pos_iff.mp hX₀_norm_pos)
  obtain ⟨X, hX_cont, hX0, hX_deriv, hX_lim⟩ := hGAS p hp hR0 X₀ hX₀_mem
  have hX_eq : ∀ t ≥ 0, X t = X₀ := by
    intro t ht
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hX_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
    let R : ℝ := max (|M| + 1) (p.N + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let L : ℝ := (4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖
    have hlip : ∀ u ∈ ODE.boxCube (Fin 8) (-R) R, ∀ w ∈ ODE.boxCube (Fin 8) (-R) R,
        ‖covidVectorField p u - covidVectorField p w‖ ≤ L * ‖u - w‖ := by
      intro u hu w hw
      rw [covidVectorField_eq_matrixA1_add_matrixA2 p hp.N_pos.ne' u,
        covidVectorField_eq_matrixA1_add_matrixA2 p hp.N_pos.ne' w]
      have hdecomp :
          ((stateS u / p.N) • linMapA1 p u + linMapA2 p u) -
            ((stateS w / p.N) • linMapA1 p w + linMapA2 p w) =
          (stateS u / p.N) • linMapA1 p (u - w) +
            ((stateS u - stateS w) / p.N) • linMapA1 p w + linMapA2 p (u - w) := by
        simp only [map_sub, sub_div, sub_smul, smul_sub]; abel
      have hSu : |stateS u / p.N| ≤ R / p.N := by
        rw [abs_div, abs_of_pos hp.N_pos]
        exact div_le_div_of_nonneg_right (abs_le.mpr (hu 0)) hp.N_pos.le
      have hSdiff : |(stateS u - stateS w) / p.N| ≤ ‖u - w‖ / p.N := by
        rw [abs_div, abs_of_pos hp.N_pos]
        have h0 : |stateS u - stateS w| ≤ ‖u - w‖ := by
          simpa only [stateS_def, PiLp.sub_apply, Real.norm_eq_abs] using
            PiLp.norm_apply_le (u - w) 0
        exact div_le_div_of_nonneg_right h0 hp.N_pos.le
      have hw_norm : ‖w‖ ≤ 3 * R := by
        rw [← sq_le_sq₀ (norm_nonneg w) (by positivity), EuclideanSpace.real_norm_sq_eq]
        calc ∑ i : Fin 8, w i ^ 2
            ≤ ∑ _i : Fin 8, R ^ 2 := Finset.sum_le_sum fun i _ ↦
              sq_le_sq.mpr (by simpa [abs_of_pos hR_pos] using abs_le.mpr (hw i))
          _ = 8 * R ^ 2 := by simp
          _ ≤ (3 * R) ^ 2 := by nlinarith
      have h1 : ‖(stateS u / p.N) • linMapA1 p (u - w)‖ ≤
          (R / p.N) * ‖linMapA1 p‖ * ‖u - w‖ := by
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul hSu ((linMapA1 p).le_opNorm (u - w)) (norm_nonneg _)
          (div_nonneg hR_pos.le hp.N_pos.le)
      have h2 : ‖((stateS u - stateS w) / p.N) • linMapA1 p w‖ ≤
          (3 * R / p.N) * ‖linMapA1 p‖ * ‖u - w‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hAw : ‖linMapA1 p w‖ ≤ ‖linMapA1 p‖ * (3 * R) :=
          ((linMapA1 p).le_opNorm w).trans (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _))
        calc |(stateS u - stateS w) / p.N| * ‖linMapA1 p w‖
            ≤ (‖u - w‖ / p.N) * (‖linMapA1 p‖ * (3 * R)) :=
              mul_le_mul hSdiff hAw (norm_nonneg _) (div_nonneg (norm_nonneg _) hp.N_pos.le)
          _ = (3 * R / p.N) * ‖linMapA1 p‖ * ‖u - w‖ := by ring
      have h3 : ‖linMapA2 p (u - w)‖ ≤ ‖linMapA2 p‖ * ‖u - w‖ := (linMapA2 p).le_opNorm (u - w)
      rw [hdecomp]
      have htri :
          ‖(stateS u / p.N) • linMapA1 p (u - w) +
              ((stateS u - stateS w) / p.N) • linMapA1 p w + linMapA2 p (u - w)‖ ≤
            ‖(stateS u / p.N) • linMapA1 p (u - w)‖ +
              ‖((stateS u - stateS w) / p.N) • linMapA1 p w‖ + ‖linMapA2 p (u - w)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hring :
          (R / p.N) * ‖linMapA1 p‖ * ‖u - w‖ +
            (3 * R / p.N) * ‖linMapA1 p‖ * ‖u - w‖ + ‖linMapA2 p‖ * ‖u - w‖ =
          L * ‖u - w‖ := by dsimp only [L]; ring
      linarith
    have hXs_box : ∀ s ∈ Ioo 0 t, X s ∈ ODE.boxCube (Fin 8) (-R) R := by
      intro s hs i
      have hsi : |X s i| ≤ R :=
        ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X s) i : |X s i| ≤ ‖X s‖).trans
          (hM s (Ioo_subset_Icc_self hs))).trans ((le_abs_self M).trans
            ((by linarith : |M| ≤ |M| + 1).trans (le_max_left _ _)))
      exact abs_le.mp hsi
    have hX₀_box : X₀ ∈ ODE.boxCube (Fin 8) (-R) R := fun i ↦
      ⟨by linarith [hX₀_mem.1 i, hR_pos],
        (coord_le_of_mem_feasibleRegion hX₀_mem i).trans
          ((by linarith : p.N ≤ p.N + 1).trans (le_max_right _ _))⟩
    have hgr := ODE.norm_sol_sub_le_of_perturbed
      (v₁ := fun _ ↦ covidVectorField p) (v₂ := fun _ ↦ covidVectorField p)
      (s := fun _ ↦ ODE.boxCube (Fin 8) (-R) R)
      (a := 0) (b := t) (L := L) (δ := 0)
      (hX_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
      (fun s hs ↦ hX_deriv s hs.1) hXs_box
      continuousOn_const
      (fun s _ ↦ hX₀_vec ▸ hasDerivAt_const s X₀) (fun _ _ ↦ hX₀_box)
      (fun _ _ u hu w hw ↦ hlip u hu w hw)
      (fun _ _ ↦ by simp) t ⟨ht, le_rfl⟩
    rw [hX0, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
  have hlim_const : Tendsto (fun _ : ℝ ↦ X₀) atTop (𝓝 (diseaseFreeEquilibrium p.N)) :=
    hX_lim.congr' (eventually_atTop.mpr ⟨0, hX_eq⟩)
  exact hX₀_ne (tendsto_nhds_unique tendsto_const_nhds hlim_const)

/-- **Case-2 refutation of Theorem 4.3 for incommensurate fractional orders
$\alpha_i \in (0, 1)$ (global asymptotic stability of $DFE$ for $\mathcal{R}_0 < 1$)**: under
all standing hypotheses of the model (`p.IsValid` and $\mathcal{R}_0(p) < 1$), for any
fractional orders $\alpha_i \in (0, 1)$ it is false that every global Volterra solution starting
in `feasibleRegion p.N` converges to the single point $DFE = (N, 0, 0, 0, 0, 0, 0, 0)$. -/
theorem theorem4_3_dfe_not_globally_asymptotically_stable_fractional
    (α : Fin 8 → ℝ) (hα : ∀ i, α i ∈ Ioo 0 1) :
    ¬ (∀ p : CovidParams, p.IsValid → basicReproductionNumber p < 1 →
      ∀ X₀ ∈ feasibleRegion p.N,
        ∃ X : ℝ → EuclideanSpace ℝ (Fin 8),
          IsIncommensurateVolterraSolution α (fun _ ↦ covidVectorField p) X₀ X ∧
          Tendsto X atTop (𝓝 (diseaseFreeEquilibrium p.N))) := by
  intro hGAS
  obtain ⟨hp, hR0⟩ := sampleSubcriticalParams_isValid_and_R0_lt_one
  set p := sampleSubcriticalParams
  let X₀ : EuclideanSpace ℝ (Fin 8) := recoveredDiseaseFreeState p.N p.N
  have hstat := errata_theorem4_3_stationary_equilibrium_ne_dfe p hp.N_pos le_rfl
  dsimp only at hstat
  have hX₀_mem : X₀ ∈ feasibleRegion p.N := hstat.1
  have hX₀_vec : covidVectorField p X₀ = 0 := hstat.2.2.1
  have hX₀_norm_pos : 0 < ‖X₀ - diseaseFreeEquilibrium p.N‖ := hstat.2.2.2.2.2.2.2
  have hX₀_ne : X₀ ≠ diseaseFreeEquilibrium p.N :=
    sub_ne_zero.mp (norm_pos_iff.mp hX₀_norm_pos)
  obtain ⟨X, hX_sol, hX_lim⟩ := hGAS p hp hR0 X₀ hX₀_mem
  let Y : ℝ → EuclideanSpace ℝ (Fin 8) := fun _ ↦ X₀
  have hY_sol : IsIncommensurateVolterraSolution α (fun _ ↦ covidVectorField p) X₀ Y := by
    refine ⟨continuousOn_const, fun _ _ ↦ rfl, fun t _ ↦ ?_⟩
    ext i
    dsimp only [Y]
    rw [incommensurateVolterraOp_apply, hX₀_vec, PiLp.zero_apply]
    change X₀ i = X₀ i + MeasureTheory.riemannLiouvilleIntegral (α i) 0 (0 : ℝ → ℝ) t
    rw [MeasureTheory.riemannLiouvilleIntegral_zero, add_zero]
  have hX_eq : ∀ t ≥ 0, X t = X₀ := fun t ht ↦
    eqOn_covid_volterra_solutionOn p hp.N_pos (fun i ↦ (hα i).1)
      (hX_sol.restrict t) (hY_sol.restrict t) ⟨ht, le_rfl⟩
  have hlim_const : Tendsto (fun _ : ℝ ↦ X₀) atTop (𝓝 (diseaseFreeEquilibrium p.N)) :=
    hX_lim.congr' (eventually_atTop.mpr ⟨0, hX_eq⟩)
  exact hX₀_ne (tendsto_nhds_unique tendsto_const_nhds hlim_const)

/-- **Failure of local attractivity of $DFE$ on the population simplex**: for any valid parameter
tuple $p$ and any radius $\delta > 0$, there exists a stationary state $X_0 \in \Delta_N \setminus
\{DFE\}$ within distance $\delta$ of $DFE$ whose constant trajectory solves both the integer-order
ODE and every incommensurate Caputo Volterra system without converging to $DFE$. -/
theorem theorem4_3_dfe_not_locally_attracting_on_simplex
    (p : CovidParams) (hp : p.IsValid) :
    ∀ δ > 0, ∃ X₀ ∈ ODE.massSimplex (Fin 8) p.N,
      ‖X₀ - diseaseFreeEquilibrium p.N‖ < δ ∧
      X₀ ≠ diseaseFreeEquilibrium p.N ∧
      (let X : ℝ → EuclideanSpace ℝ (Fin 8) := fun _ ↦ X₀
       (∀ t : ℝ, HasDerivAt X (covidVectorField p (X t)) t) ∧
       (∀ α : Fin 8 → ℝ,
         IsIncommensurateVolterraSolution α (fun _ ↦ covidVectorField p) X₀ X) ∧
       ¬ Tendsto X atTop (𝓝 (diseaseFreeEquilibrium p.N))) := by
  intro δ hδ
  let ε : ℝ := min (p.N / 2) (δ / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hp.N_pos) (by linarith)
  have hε_le_N : ε ≤ p.N := (min_le_left _ _).trans (by linarith [hp.N_pos])
  have hε_le_δ : ε ≤ δ / 4 := min_le_right _ _
  let X₀ : EuclideanSpace ℝ (Fin 8) := recoveredDiseaseFreeState p.N ε
  have hstat := errata_theorem4_3_stationary_equilibrium_ne_dfe p hε_pos hε_le_N
  dsimp only at hstat
  have hX₀_simp : X₀ ∈ ODE.massSimplex (Fin 8) p.N := ⟨hstat.1.1, hstat.2.1⟩
  have hX₀_vec : covidVectorField p X₀ = 0 := hstat.2.2.1
  have hX₀_norm : ‖X₀ - diseaseFreeEquilibrium p.N‖ = Real.sqrt 2 * ε := hstat.2.2.2.2.2.2.1
  have hX₀_norm_pos : 0 < ‖X₀ - diseaseFreeEquilibrium p.N‖ := hstat.2.2.2.2.2.2.2
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hX₀_dist : ‖X₀ - diseaseFreeEquilibrium p.N‖ < δ := by
    rw [hX₀_norm]
    nlinarith
  have hX₀_ne : X₀ ≠ diseaseFreeEquilibrium p.N :=
    sub_ne_zero.mp (norm_pos_iff.mp hX₀_norm_pos)
  refine ⟨X₀, hX₀_simp, hX₀_dist, hX₀_ne, ?_⟩
  intro X
  refine ⟨fun t ↦ hX₀_vec ▸ hasDerivAt_const t X₀, fun α ↦ ?_,
    fun hlim ↦ hX₀_ne (tendsto_nhds_unique tendsto_const_nhds hlim)⟩
  refine ⟨continuousOn_const, fun _ _ ↦ rfl, fun t _ ↦ ?_⟩
  ext i
  dsimp only [X]
  rw [incommensurateVolterraOp_apply, hX₀_vec, PiLp.zero_apply]
  change X₀ i = X₀ i + MeasureTheory.riemannLiouvilleIntegral (α i) 0 (0 : ℝ → ℝ) t
  rw [MeasureTheory.riemannLiouvilleIntegral_zero, add_zero]

/-- **Repaired disease-free invariance characterization**: for valid parameters $p$ and any state
$X \in \mathrm{feasibleRegion}\,p.N$ with $E = I = P = H = 0$, if either
(a) `covidVectorField p X 1 = 0` and $S > 0$, or (b) `covidVectorField p X 4 = 0`, then $A = 0$ and
$X \in \mathrm{diseaseFreeManifold}\,p.N$; moreover, $X \in \mathrm{diseaseFreeManifold}\,p.N$
equals $DFE$ if and only if $S = p.N \land R = 0 \land F = 0$. -/
theorem diseaseFree_invariance_characterization {p : CovidParams} (hp : p.IsValid)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ feasibleRegion p.N)
    (hE : stateE X = 0) (hI : stateI X = 0) (hP : stateP X = 0) (hH : stateH X = 0)
    (hinv : (covidVectorField p X 1 = 0 ∧ 0 < stateS X) ∨ covidVectorField p X 4 = 0) :
    stateA X = 0 ∧ X ∈ diseaseFreeManifold p.N ∧
      (X = diseaseFreeEquilibrium p.N ↔ stateS X = p.N ∧ stateR X = 0 ∧ stateF X = 0) := by
  have hA : stateA X = 0 := by
    rcases hinv with ⟨hF1, hSpos⟩ | hF4
    · rw [covidVectorField_apply_one, hE, hI, hP, hH] at hF1
      simp only [zero_div, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at hF1
      have hpos : 0 < p.β'' * stateS X / p.N := div_pos (mul_pos hp.β''_pos hSpos) hp.N_pos
      have hrew : (p.β'' * stateS X / p.N) * stateA X = 0 := by
        calc (p.β'' * stateS X / p.N) * stateA X = p.β'' * (stateA X / p.N) * stateS X := by ring
          _ = 0 := hF1
      exact (mul_eq_zero.mp hrew).resolve_left hpos.ne'
    · rw [covidVectorField_apply_four, hE] at hF4
      exact (mul_eq_zero.mp (by linarith : p.δa * stateA X = 0)).resolve_left hp.δa_pos.ne'
  refine ⟨hA, ⟨hX, hE, hI, hP, hA, hH⟩, ⟨fun hEq ↦ by subst hEq; simp, ?_⟩⟩
  rintro ⟨hS, hR, hF⟩; ext i; revert i
  refine forall_fin8_dfs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hS
  · exact hE
  · exact hI
  · exact hP
  · exact hA
  · exact hH
  · exact hR
  · exact hF

/-! ### 4. Perturbed Strict Lyapunov Function and Global Convergence to
$\mathcal{E}_{\mathrm{DF}}$ -/

/-- Perturbation parameter $\eta = \frac{1 - \mathcal{R}_0}{2 \mathcal{R}_0}$ used to build a
strict linear Lyapunov function on $\Omega$ whenever $\mathcal{R}_0 < 1$. -/
noncomputable def CovidParams.lyapunovEta (p : CovidParams) : ℝ :=
  (1 - basicReproductionNumber p) / (2 * basicReproductionNumber p)

theorem CovidParams.IsValid.lyapunovEta_pos {p : CovidParams} (hp : p.IsValid)
    (hR0 : basicReproductionNumber p < 1) : 0 < p.lyapunovEta :=
  div_pos (sub_pos.mpr hR0) (mul_pos two_pos (basicReproductionNumber_pos hp))

/-- Perturbed strict linear Lyapunov function
$V_\eta(X) = b_0 E + (1 + \eta) b_1 I + (1 + \eta) b_2 P + (1 + \eta) b_3 A +
(1 + \eta / 2) b_4 H$. -/
noncomputable def perturbedLyapunovV (p : CovidParams) (X : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  p.lyapunovB0 * stateE X + (1 + p.lyapunovEta) * p.lyapunovB1 * stateI X +
    (1 + p.lyapunovEta) * p.lyapunovB2 * stateP X +
    (1 + p.lyapunovEta) * p.lyapunovB3 * stateA X +
    (1 + p.lyapunovEta / 2) * p.lyapunovB4 * stateH X

/-- Directional derivative of `perturbedLyapunovV p` along `covidVectorField p`. -/
noncomputable def perturbedLyapunovDirectionalDeriv (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  p.lyapunovB0 * covidVectorField p X 1 +
    (1 + p.lyapunovEta) * p.lyapunovB1 * covidVectorField p X 2 +
    (1 + p.lyapunovEta) * p.lyapunovB2 * covidVectorField p X 3 +
    (1 + p.lyapunovEta) * p.lyapunovB3 * covidVectorField p X 4 +
    (1 + p.lyapunovEta / 2) * p.lyapunovB4 * covidVectorField p X 5

/-- Explicit exponential decay rate $c > 0$ for `perturbedLyapunovV p` when $\mathcal{R}_0 < 1$. -/
noncomputable def CovidParams.lyapunovDecayRate (p : CovidParams) : ℝ :=
  let η := p.lyapunovEta
  min (p.κ * (1 - basicReproductionNumber p) / 2)
    (min (η * p.varpiI / (2 * (1 + η)))
      (min (η * p.varpiP / (2 * (1 + η)))
        (min (η * p.δa / (1 + η)) (η * p.varpiH / (2 * (1 + η / 2))))))

theorem CovidParams.IsValid.lyapunovDecayRate_pos {p : CovidParams} (hp : p.IsValid)
    (hR0 : basicReproductionNumber p < 1) : 0 < p.lyapunovDecayRate := by
  have hη := hp.lyapunovEta_pos hR0
  have h1R : 0 < 1 - basicReproductionNumber p := sub_pos.mpr hR0
  have := hp.κ_pos; have := hp.varpiI_pos; have := hp.varpiP_pos
  have := hp.δa_pos; have := hp.varpiH_pos
  unfold CovidParams.lyapunovDecayRate
  refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))

theorem perturbedLyapunovV_nonneg {p : CovidParams} (hp : p.IsValid)
    (hR0 : basicReproductionNumber p < 1) {X : EuclideanSpace ℝ (Fin 8)}
    (hX : X ∈ ODE.nonnegOrthant (Fin 8)) : 0 ≤ perturbedLyapunovV p X := by
  have hη := hp.lyapunovEta_pos hR0
  have := hp.lyapunovB0_pos; have := hp.lyapunovB1_pos; have := hp.lyapunovB2_pos
  have := hp.lyapunovB3_pos; have := hp.lyapunovB4_pos
  have hE : 0 ≤ stateE X := hX 1; have hI : 0 ≤ stateI X := hX 2; have hP : 0 ≤ stateP X := hX 3
  have hA : 0 ≤ stateA X := hX 4; have hH : 0 ≤ stateH X := hX 5
  unfold perturbedLyapunovV; positivity

theorem lyapunovV_le_perturbedLyapunovV {p : CovidParams} (hp : p.IsValid)
    (hR0 : basicReproductionNumber p < 1) {X : EuclideanSpace ℝ (Fin 8)}
    (hX : X ∈ ODE.nonnegOrthant (Fin 8)) :
    lyapunovV p X ≤ perturbedLyapunovV p X := by
  have hη := hp.lyapunovEta_pos hR0
  have := hp.lyapunovB1_pos; have := hp.lyapunovB2_pos
  have := hp.lyapunovB3_pos; have := hp.lyapunovB4_pos
  have hI : 0 ≤ stateI X := hX 2; have hP : 0 ≤ stateP X := hX 3
  have hA : 0 ≤ stateA X := hX 4; have hH : 0 ≤ stateH X := hX 5
  unfold lyapunovV perturbedLyapunovV
  nlinarith [mul_nonneg hη.le (mul_nonneg hp.lyapunovB1_pos.le hI),
    mul_nonneg hη.le (mul_nonneg hp.lyapunovB2_pos.le hP),
    mul_nonneg hη.le (mul_nonneg hp.lyapunovB3_pos.le hA),
    mul_nonneg (half_pos hη).le (mul_nonneg hp.lyapunovB4_pos.le hH)]

/-- **Strict Lyapunov dissipation inequality on $\Omega$**: whenever $\mathcal{R}_0 < 1$,
$\dot V_\eta(X) \le -c \, V_\eta(X)$ for every $X \in \mathrm{feasibleRegion}\,p.N$. -/
theorem perturbedLyapunovDirectionalDeriv_le_neg_mul {p : CovidParams} (hp : p.IsValid)
    (hR0 : basicReproductionNumber p < 1) {X : EuclideanSpace ℝ (Fin 8)}
    (hX : X ∈ feasibleRegion p.N) :
    perturbedLyapunovDirectionalDeriv p X ≤ -p.lyapunovDecayRate * perturbedLyapunovV p X := by
  set η := p.lyapunovEta; set c := p.lyapunovDecayRate
  have hη : 0 < η := hp.lyapunovEta_pos hR0
  have hR0_pos : 0 < basicReproductionNumber p := basicReproductionNumber_pos hp
  have hE_nn : 0 ≤ stateE X := hX.1 1; have hI_nn : 0 ≤ stateI X := hX.1 2
  have hP_nn : 0 ≤ stateP X := hX.1 3; have hA_nn : 0 ≤ stateA X := hX.1 4
  have hH_nn : 0 ≤ stateH X := hX.1 5
  have h1S : 0 ≤ 1 - stateS X / p.N :=
    sub_nonneg.mpr ((div_le_one hp.N_pos).mpr (coord_le_of_mem_feasibleRegion hX 0))
  have hI_c := lyapunov_coeff_I p hp.varpiH_pos.ne'
  have hH_c := lyapunov_coeff_H p
  have hP_c := lyapunov_coeff_P p hp.varpiH_pos.ne'
  have hA_c := lyapunov_coeff_A p
  have hE_c := lyapunov_coeff_E p hp.varpiI_pos.ne' hp.varpiP_pos.ne' hp.δa_pos.ne'
    hp.varpiH_pos.ne'
  have hsplit :
      perturbedLyapunovDirectionalDeriv p X =
        p.κ * ((1 + η) * (p.lyapunovB1 * p.ρ₁ + p.lyapunovB2 * p.ρ₂ +
          p.lyapunovB3 * (1 - p.ρ₁ - p.ρ₂)) - p.lyapunovB0) * stateE X +
        (p.lyapunovB0 * p.β + (1 + η / 2) * p.lyapunovB4 * p.γa -
          (1 + η) * p.lyapunovB1 * p.varpiI) * stateI X +
        (p.lyapunovB0 * p.β' + (1 + η / 2) * p.lyapunovB4 * p.γa -
          (1 + η) * p.lyapunovB2 * p.varpiP) * stateP X +
        (p.lyapunovB0 * p.β'' - (1 + η) * p.lyapunovB3 * p.δa) * stateA X +
        (p.lyapunovB0 * p.β * p.l - (1 + η / 2) * p.lyapunovB4 * p.varpiH) * stateH X -
        p.lyapunovB0 * (1 - stateS X / p.N) *
          (p.β * stateI X + p.l * p.β * stateH X + p.β' * stateP X + p.β'' * stateA X) := by
    unfold perturbedLyapunovDirectionalDeriv
    simp only [covidVectorField_apply_one, covidVectorField_apply_two,
      covidVectorField_apply_three, covidVectorField_apply_four, covidVectorField_apply_five,
      CovidParams.varpiI_def, CovidParams.varpiP_def, CovidParams.varpiH_def]; ring
  have hrem_nn : 0 ≤ p.lyapunovB0 * (1 - stateS X / p.N) *
      (p.β * stateI X + p.l * p.β * stateH X + p.β' * stateP X + p.β'' * stateA X) := by
    have := hp.lyapunovB0_pos; have := hp.β_pos; have := hp.l_pos
    have := hp.β'_pos; have := hp.β''_pos; positivity
  have hsum_rho :
      p.lyapunovB1 * p.ρ₁ + p.lyapunovB2 * p.ρ₂ + p.lyapunovB3 * (1 - p.ρ₁ - p.ρ₂) =
        p.lyapunovB0 * basicReproductionNumber p := by
    have hb0 : p.lyapunovB0 = p.δa * p.varpiI * p.varpiP * p.varpiH := rfl
    rw [← hb0] at hE_c; linarith
  have hcE_eq :
      p.κ * ((1 + η) * (p.lyapunovB1 * p.ρ₁ + p.lyapunovB2 * p.ρ₂ +
        p.lyapunovB3 * (1 - p.ρ₁ - p.ρ₂)) - p.lyapunovB0) =
      -(p.κ * (1 - basicReproductionNumber p) / 2) * p.lyapunovB0 := by
    rw [hsum_rho]; dsimp only [η, CovidParams.lyapunovEta]; field_simp [hR0_pos.ne']; ring
  have hcI_le :
      p.lyapunovB0 * p.β + (1 + η / 2) * p.lyapunovB4 * p.γa -
        (1 + η) * p.lyapunovB1 * p.varpiI ≤ -(η / 2) * (p.lyapunovB1 * p.varpiI) := by
    have h0 : 0 ≤ (η / 2) * (p.lyapunovB0 * p.β) := by
      have := hp.lyapunovB0_pos; have := hp.β_pos; positivity
    have h1 : (1 + η / 2) * (p.lyapunovB0 * p.β + p.lyapunovB4 * p.γa -
        p.lyapunovB1 * p.varpiI) = 0 := by rw [hI_c, mul_zero]
    linarith
  have hcP_le :
      p.lyapunovB0 * p.β' + (1 + η / 2) * p.lyapunovB4 * p.γa -
        (1 + η) * p.lyapunovB2 * p.varpiP ≤ -(η / 2) * (p.lyapunovB2 * p.varpiP) := by
    have h0 : 0 ≤ (η / 2) * (p.lyapunovB0 * p.β') := by
      have := hp.lyapunovB0_pos; have := hp.β'_pos; positivity
    have h1 : (1 + η / 2) * (p.lyapunovB0 * p.β' + p.lyapunovB4 * p.γa -
        p.lyapunovB2 * p.varpiP) = 0 := by rw [hP_c, mul_zero]
    linarith
  have hcA_eq :
      p.lyapunovB0 * p.β'' - (1 + η) * p.lyapunovB3 * p.δa = -(η * p.lyapunovB3 * p.δa) := by
    linarith
  have hcH_eq :
      p.lyapunovB0 * p.β * p.l - (1 + η / 2) * p.lyapunovB4 * p.varpiH =
        -(η / 2 * p.lyapunovB4 * p.varpiH) := by linarith
  have hc_E : c ≤ p.κ * (1 - basicReproductionNumber p) / 2 := min_le_left _ _
  have hc_I : c ≤ η * p.varpiI / (2 * (1 + η)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hc_P : c ≤ η * p.varpiP / (2 * (1 + η)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc_A : c ≤ η * p.δa / (1 + η) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc_H : c ≤ η * p.varpiH / (2 * (1 + η / 2)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have h1η : (0 : ℝ) < 1 + η := by linarith
  have h1η2 : (0 : ℝ) < 1 + η / 2 := by linarith
  have h_I : c * (1 + η) ≤ η / 2 * p.varpiI := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * (1 + η))).mp hc_I; linarith
  have h_P : c * (1 + η) ≤ η / 2 * p.varpiP := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * (1 + η))).mp hc_P; linarith
  have h_A : c * (1 + η) ≤ η * p.δa := (le_div_iff₀ h1η).mp hc_A
  have h_H : c * (1 + η / 2) ≤ η / 2 * p.varpiH := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * (1 + η / 2))).mp hc_H; linarith
  have hb0 := hp.lyapunovB0_pos; have hb1 := hp.lyapunovB1_pos; have hb2 := hp.lyapunovB2_pos
  have hb3 := hp.lyapunovB3_pos; have hb4 := hp.lyapunovB4_pos
  have htE : -(p.κ * (1 - basicReproductionNumber p) / 2) * p.lyapunovB0 * stateE X ≤
      -c * (p.lyapunovB0 * stateE X) := by
    have h1 := mul_le_mul_of_nonneg_right (neg_le_neg hc_E) (mul_nonneg hb0.le hE_nn)
    linarith
  have htI : -(η / 2) * (p.lyapunovB1 * p.varpiI) * stateI X ≤
      -c * ((1 + η) * p.lyapunovB1 * stateI X) := by
    have h1 := mul_le_mul_of_nonneg_right (neg_le_neg h_I) (mul_nonneg hb1.le hI_nn)
    linarith
  have htP : -(η / 2) * (p.lyapunovB2 * p.varpiP) * stateP X ≤
      -c * ((1 + η) * p.lyapunovB2 * stateP X) := by
    have h1 := mul_le_mul_of_nonneg_right (neg_le_neg h_P) (mul_nonneg hb2.le hP_nn)
    linarith
  have htA : -(η * p.lyapunovB3 * p.δa) * stateA X ≤
      -c * ((1 + η) * p.lyapunovB3 * stateA X) := by
    have h1 := mul_le_mul_of_nonneg_right (neg_le_neg h_A) (mul_nonneg hb3.le hA_nn)
    linarith
  have htH : -(η / 2 * p.lyapunovB4 * p.varpiH) * stateH X ≤
      -c * ((1 + η / 2) * p.lyapunovB4 * stateH X) := by
    have h1 := mul_le_mul_of_nonneg_right (neg_le_neg h_H) (mul_nonneg hb4.le hH_nn)
    linarith
  rw [hsplit, hcE_eq, hcA_eq, hcH_eq]
  unfold perturbedLyapunovV
  have hI_m := mul_le_mul_of_nonneg_right hcI_le hI_nn
  have hP_m := mul_le_mul_of_nonneg_right hcP_le hP_nn
  linarith

/-- **Exponential decay of the perturbed strict Lyapunov function** for any integer-order ODE
solution $X : \mathbb{R} \to \mathbb{R}^8$ in `feasibleRegion p.N` on $[0, \infty)$ when
$\mathcal{R}_0 < 1$. -/
theorem ode_perturbedLyapunovV_exp_decay {p : CovidParams} (hp : p.IsValid)
    (hR0 : basicReproductionNumber p < 1) {X : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hX_cont : ContinuousOn X (Ici 0))
    (hX_feas : ∀ t ≥ 0, X t ∈ feasibleRegion p.N)
    (hX_deriv : ∀ t > 0, HasDerivAt X (covidVectorField p (X t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    perturbedLyapunovV p (X t) ≤
      Real.exp (-p.lyapunovDecayRate * t) * perturbedLyapunovV p (X 0) := by
  set c := p.lyapunovDecayRate
  let g : ℝ → ℝ := fun s ↦ Real.exp (c * s) * perturbedLyapunovV p (X s)
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    have hV_cont : ContinuousOn (fun s ↦ perturbedLyapunovV p (X s)) (Icc 0 t) := by
      have hp_c (i : Fin 8) : ContinuousOn (fun s ↦ X s i) (Icc 0 t) :=
        ((EuclideanSpace.proj i).continuous.comp_continuousOn hX_cont).mono Icc_subset_Ici_self
      unfold perturbedLyapunovV
      simp_rw [stateE_def, stateI_def, stateP_def, stateA_def, stateH_def]
      exact ((((continuousOn_const.mul (hp_c 1)).add (continuousOn_const.mul (hp_c 2))).add
        (continuousOn_const.mul (hp_c 3))).add (continuousOn_const.mul (hp_c 4))).add
        (continuousOn_const.mul (hp_c 5))
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      hV_cont
  have hg_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt g (Real.exp (c * s) *
        (c * perturbedLyapunovV p (X s) + perturbedLyapunovDirectionalDeriv p (X s))) s := by
    intro s hs
    have hcoord (i : Fin 8) : HasDerivAt (fun u ↦ X u i) (covidVectorField p (X s) i) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hX_deriv s hs.1)
    have hV_d : HasDerivAt (fun u ↦ perturbedLyapunovV p (X u))
        (perturbedLyapunovDirectionalDeriv p (X s)) s := by
      unfold perturbedLyapunovV perturbedLyapunovDirectionalDeriv
      simp_rw [stateE_def, stateI_def, stateP_def, stateA_def, stateH_def]
      exact (((((hcoord 1).const_mul _).add ((hcoord 2).const_mul _)).add
        ((hcoord 3).const_mul _)).add ((hcoord 4).const_mul _)).add ((hcoord 5).const_mul _)
    have hexp_d : HasDerivAt (fun u ↦ Real.exp (c * u)) (Real.exp (c * s) * c) s := by
      simpa [mul_one] using ((hasDerivAt_id s).const_mul c).exp
    convert hexp_d.mul hV_d using 1; ring
  have hg_anti : AntitoneOn g (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont
      (fun s hs ↦
        (hg_deriv s (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hs' : s ∈ Ioo 0 t := by simpa [interior_Icc] using hs
        rw [(hg_deriv s hs').deriv]
        have hle := perturbedLyapunovDirectionalDeriv_le_neg_mul hp hR0 (hX_feas s hs'.1.le)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
  have hgt_le : g t ≤ g 0 := hg_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [g] at hgt_le
  rw [mul_zero, Real.exp_zero, one_mul] at hgt_le
  have hexp_inv : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc perturbedLyapunovV p (X t)
      = Real.exp (-c * t) * (Real.exp (c * t) * perturbedLyapunovV p (X t)) := by
        rw [← mul_assoc, hexp_inv, one_mul]
    _ ≤ Real.exp (-c * t) * perturbedLyapunovV p (X 0) :=
        mul_le_mul_of_nonneg_left hgt_le (Real.exp_pos _).le

/-- **Repaired Theorem 4.3 (asymptotic extinction of all infected compartments when
$\mathcal{R}_0 < 1$)**: for any global integer-order trajectory $X$ in `feasibleRegion p.N`,
all five infected compartments $(E(t), I(t), P(t), A(t), H(t))$ converge exponentially to $0$
as $t \to +\infty$. -/
theorem ode_infected_tendsto_zero_of_R0_lt_one {p : CovidParams} (hp : p.IsValid)
    (hR0 : basicReproductionNumber p < 1) {X : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hX_cont : ContinuousOn X (Ici 0))
    (hX_feas : ∀ t ≥ 0, X t ∈ feasibleRegion p.N)
    (hX_deriv : ∀ t > 0, HasDerivAt X (covidVectorField p (X t)) t) :
    Tendsto (fun t ↦ stateE (X t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ stateI (X t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ stateP (X t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ stateA (X t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ stateH (X t)) atTop (𝓝 0) := by
  have hc : 0 < p.lyapunovDecayRate := hp.lyapunovDecayRate_pos hR0
  have hV_lim : Tendsto (fun t ↦ perturbedLyapunovV p (X t)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun t ↦ Real.exp (-p.lyapunovDecayRate * t) *
        perturbedLyapunovV p (X 0)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ -p.lyapunovDecayRate * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).mul_const (perturbedLyapunovV p (X 0))
    exact squeeze_zero'
      (eventually_atTop.mpr ⟨0, fun t ht ↦ perturbedLyapunovV_nonneg hp hR0 (hX_feas t ht).1⟩)
      (eventually_atTop.mpr ⟨0, fun t ht ↦
        ode_perturbedLyapunovV_exp_decay hp hR0 hX_cont hX_feas hX_deriv ht⟩)
      hupper
  have hcoord_lim : ∀ {b : ℝ} {f : EuclideanSpace ℝ (Fin 8) → ℝ}, 0 < b →
      (∀ t ≥ 0, 0 ≤ f (X t)) → (∀ t ≥ 0, b * f (X t) ≤ perturbedLyapunovV p (X t)) →
      Tendsto (fun t ↦ f (X t)) atTop (𝓝 0) := fun {b f} hb hnn hle ↦ by
    have hscaled : Tendsto (fun t ↦ perturbedLyapunovV p (X t) / b) atTop (𝓝 0) := by
      simpa [zero_div] using hV_lim.div_const b
    exact squeeze_zero' (eventually_atTop.mpr ⟨0, hnn⟩)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ (le_div_iff₀' hb).mpr (hle t ht)⟩) hscaled
  have hV_ge (t : ℝ) (ht : 0 ≤ t) : lyapunovV p (X t) ≤ perturbedLyapunovV p (X t) :=
    lyapunovV_le_perturbedLyapunovV hp hR0 (hX_feas t ht).1
  have hb0 := hp.lyapunovB0_pos; have hb1 := hp.lyapunovB1_pos; have hb2 := hp.lyapunovB2_pos
  have hb3 := hp.lyapunovB3_pos; have hb4 := hp.lyapunovB4_pos
  refine ⟨hcoord_lim hb0 (fun t ht ↦ (hX_feas t ht).1 1) (fun t ht ↦ ?_),
    hcoord_lim hb1 (fun t ht ↦ (hX_feas t ht).1 2) (fun t ht ↦ ?_),
    hcoord_lim hb2 (fun t ht ↦ (hX_feas t ht).1 3) (fun t ht ↦ ?_),
    hcoord_lim hb3 (fun t ht ↦ (hX_feas t ht).1 4) (fun t ht ↦ ?_),
    hcoord_lim hb4 (fun t ht ↦ (hX_feas t ht).1 5) (fun t ht ↦ ?_)⟩ <;>
  · have h1 : 0 ≤ stateE (X t) := (hX_feas t ht).1 1
    have h2 : 0 ≤ stateI (X t) := (hX_feas t ht).1 2
    have h3 : 0 ≤ stateP (X t) := (hX_feas t ht).1 3
    have h4 : 0 ≤ stateA (X t) := (hX_feas t ht).1 4
    have h5 : 0 ≤ stateH (X t) := (hX_feas t ht).1 5
    have := hV_ge t ht; unfold lyapunovV at this
    linarith [mul_nonneg hb0.le h1, mul_nonneg hb1.le h2, mul_nonneg hb2.le h3,
      mul_nonneg hb3.le h4, mul_nonneg hb4.le h5]

/-- **Repaired Theorem 4.3 (global convergence to the disease-free manifold
$\mathcal{E}_{\mathrm{DF}}$)**: for any global integer-order trajectory $X$ in
`feasibleRegion p.N` when $\mathcal{R}_0 < 1$, there exists a disease-free equilibrium
$X_\infty \in \mathrm{diseaseFreeManifold}\,p.N$ such that $X(t) \to X_\infty$ as
$t \to +\infty$. -/
theorem ode_exists_limit_in_diseaseFreeManifold_of_R0_lt_one {p : CovidParams} (hp : p.IsValid)
    (hR0 : basicReproductionNumber p < 1) {X : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hX_cont : ContinuousOn X (Ici 0))
    (hX_feas : ∀ t ≥ 0, X t ∈ feasibleRegion p.N)
    (hX_deriv : ∀ t > 0, HasDerivAt X (covidVectorField p (X t)) t) :
    ∃ X_inf ∈ diseaseFreeManifold p.N, Tendsto X atTop (𝓝 X_inf) := by
  obtain ⟨hE, hI, hP, hA, hH⟩ :=
    ode_infected_tendsto_zero_of_R0_lt_one hp hR0 hX_cont hX_feas hX_deriv
  have hcoord_cont (i : Fin 8) : ContinuousOn (fun t ↦ X t i) (Ici 0) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hX_cont
  have hcoord_deriv (i : Fin 8) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun u ↦ X u i) (covidVectorField p (X t) i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hX_deriv t ht)
  have hS_anti : AntitoneOn (fun t ↦ stateS (X t)) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (hcoord_cont 0)
      (fun t ht ↦
        (hcoord_deriv 0 t (by simpa [interior_Ici] using ht)).differentiableAt
          |>.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : 0 < t := by simpa [interior_Ici] using ht
        simp_rw [stateS_def]
        rw [(hcoord_deriv 0 t ht').deriv, covidVectorField_apply_zero]
        exact neg_nonpos.mpr (forceOfInfection_nonneg hp.isNonneg (hX_feas t ht'.le).1))
  have hR_mono : MonotoneOn (fun t ↦ stateR (X t)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (hcoord_cont 6)
      (fun t ht ↦
        (hcoord_deriv 6 t (by simpa [interior_Ici] using ht)).differentiableAt
          |>.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : 0 < t := by simpa [interior_Ici] using ht
        simp_rw [stateR_def]
        rw [(hcoord_deriv 6 t ht').deriv, covidVectorField_apply_six]
        have := hp.γi_pos; have := hp.γr_pos
        have h1 : 0 ≤ stateI (X t) := (hX_feas t ht'.le).1 2
        have h2 : 0 ≤ stateP (X t) := (hX_feas t ht'.le).1 3
        have h3 : 0 ≤ stateH (X t) := (hX_feas t ht'.le).1 5; positivity)
  have hF_mono : MonotoneOn (fun t ↦ stateF (X t)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (hcoord_cont 7)
      (fun t ht ↦
        (hcoord_deriv 7 t (by simpa [interior_Ici] using ht)).differentiableAt
          |>.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : 0 < t := by simpa [interior_Ici] using ht
        simp_rw [stateF_def]
        rw [(hcoord_deriv 7 t ht').deriv, covidVectorField_apply_seven]
        have := hp.δi_pos; have := hp.δp_pos; have := hp.δa_pos; have := hp.δh_pos
        have h1 : 0 ≤ stateI (X t) := (hX_feas t ht'.le).1 2
        have h2 : 0 ≤ stateP (X t) := (hX_feas t ht'.le).1 3
        have h3 : 0 ≤ stateA (X t) := (hX_feas t ht'.le).1 4
        have h4 : 0 ≤ stateH (X t) := (hX_feas t ht'.le).1 5; positivity)
  have hS_lim : ∃ S_inf : ℝ, Tendsto (fun t ↦ stateS (X t)) atTop (𝓝 S_inf) := by
    let fS : ℝ → ℝ := fun t ↦ stateS (X (max t 0))
    have hfS_anti : Antitone fS := fun a b hab ↦
      hS_anti (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hab)
    have hfS_bdd : BddBelow (range fS) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact (hX_feas _ (le_max_right _ _)).1 0⟩
    refine ⟨⨅ t, fS t, (tendsto_atTop_ciInf hfS_anti hfS_bdd).congr' ?_⟩
    exact eventually_atTop.mpr ⟨0, fun t ht ↦ by simp [fS, max_eq_left ht]⟩
  have hR_lim : ∃ R_inf : ℝ, Tendsto (fun t ↦ stateR (X t)) atTop (𝓝 R_inf) := by
    let fR : ℝ → ℝ := fun t ↦ stateR (X (max t 0))
    have hfR_mono : Monotone fR := fun a b hab ↦
      hR_mono (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hab)
    have hfR_bdd : BddAbove (range fR) := ⟨p.N, by
      rintro _ ⟨t, rfl⟩
      exact coord_le_of_mem_feasibleRegion (hX_feas _ (le_max_right _ _)) 6⟩
    refine ⟨⨆ t, fR t, (tendsto_atTop_ciSup hfR_mono hfR_bdd).congr' ?_⟩
    exact eventually_atTop.mpr ⟨0, fun t ht ↦ by simp [fR, max_eq_left ht]⟩
  have hF_lim : ∃ F_inf : ℝ, Tendsto (fun t ↦ stateF (X t)) atTop (𝓝 F_inf) := by
    let fF : ℝ → ℝ := fun t ↦ stateF (X (max t 0))
    have hfF_mono : Monotone fF := fun a b hab ↦
      hF_mono (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hab)
    have hfF_bdd : BddAbove (range fF) := ⟨p.N, by
      rintro _ ⟨t, rfl⟩
      exact coord_le_of_mem_feasibleRegion (hX_feas _ (le_max_right _ _)) 7⟩
    refine ⟨⨆ t, fF t, (tendsto_atTop_ciSup hfF_mono hfF_bdd).congr' ?_⟩
    exact eventually_atTop.mpr ⟨0, fun t ht ↦ by simp [fF, max_eq_left ht]⟩
  obtain ⟨S_inf, hS⟩ := hS_lim; obtain ⟨R_inf, hR⟩ := hR_lim; obtain ⟨F_inf, hF⟩ := hF_lim
  let X_inf : EuclideanSpace ℝ (Fin 8) :=
    WithLp.toLp 2 fun i : Fin 8 ↦
      if i = 0 then S_inf else if i = 6 then R_inf else if i = 7 then F_inf else 0
  have hX_lim : Tendsto X atTop (𝓝 X_inf) := by
    have hpi : Tendsto (fun t (i : Fin 8) ↦ X t i) atTop (𝓝 fun i : Fin 8 ↦ X_inf i) := by
      rw [tendsto_pi_nhds]; refine forall_fin8_dfs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hS
      · exact hE
      · exact hI
      · exact hP
      · exact hA
      · exact hH
      · exact hR
      · exact hF
    exact ((EuclideanSpace.equiv (Fin 8) ℝ).symm.continuous.tendsto _).comp hpi
  have hX_inf_feas : X_inf ∈ feasibleRegion p.N :=
    (isClosed_feasibleRegion p.N).mem_of_tendsto hX_lim
      (eventually_atTop.mpr ⟨0, fun t ht ↦ hX_feas t ht⟩)
  exact ⟨X_inf, ⟨hX_inf_feas, rfl, rfl, rfl, rfl, rfl⟩, hX_lim⟩

/-- **Commensurate fractional integral decay bound ($\alpha > 0$, $\mathcal{R}_0 < 1$)**: for any
commensurate Volterra trajectory $X$ in `feasibleRegion p.N` on $[0, T]$, the Riemann–Liouville
integral of the strict Lyapunov function is uniformly bounded by
$I_{0^+}^\alpha (V_\eta \circ X)(t) \le V_\eta(X(0)) / c$ for all $t \in [0, T]$. -/
theorem volterra_riemannLiouvilleIntegral_perturbedLyapunovV_le {p : CovidParams} (hp : p.IsValid)
    (hR0 : basicReproductionNumber p < 1) {α T t : ℝ} (hα : 0 < α) (ht : t ∈ Icc 0 T)
    {X : ℝ → EuclideanSpace ℝ (Fin 8)} (hX_cont : ContinuousOn X (Icc 0 T))
    (hX_feas : ∀ s ∈ Icc 0 T, X s ∈ feasibleRegion p.N)
    (hsol : ∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 8)),
      X t i = X 0 i + riemannLiouvilleIntegral α 0 (fun s ↦ covidVectorField p (X s) i) t) :
    riemannLiouvilleIntegral α 0 (fun s ↦ perturbedLyapunovV p (X s)) t ≤
      perturbedLyapunovV p (X 0) / p.lyapunovDecayRate := by
  set c := p.lyapunovDecayRate
  have hc : 0 < c := hp.lyapunovDecayRate_pos hR0
  have hint (i : Fin 8) :
      RiemannLiouvilleIntegrable α 0 (fun s ↦ covidVectorField p (X s) i) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα
      ((((EuclideanSpace.proj i).continuous.comp
        (contDiff_covidVectorField p (n := ⊤)).continuous).comp_continuousOn hX_cont).mono
          (Icc_subset_Icc_right ht.2))
  have hV_int : RiemannLiouvilleIntegrable α 0 (fun s ↦ perturbedLyapunovV p (X s)) t := by
    have hp_c (i : Fin 8) : ContinuousOn (fun s ↦ X s i) (Icc 0 t) :=
      ((EuclideanSpace.proj i).continuous.comp_continuousOn hX_cont).mono
        (Icc_subset_Icc_right ht.2)
    refine ContinuousOn.riemannLiouvilleIntegrable hα ?_
    unfold perturbedLyapunovV
    simp_rw [stateE_def, stateI_def, stateP_def, stateA_def, stateH_def]
    exact ((((continuousOn_const.mul (hp_c 1)).add (continuousOn_const.mul (hp_c 2))).add
      (continuousOn_const.mul (hp_c 3))).add (continuousOn_const.mul (hp_c 4))).add
      (continuousOn_const.mul (hp_c 5))
  have hdV_int :
      RiemannLiouvilleIntegrable α 0 (fun s ↦ perturbedLyapunovDirectionalDeriv p (X s)) t := by
    have h1 := (hint 1).smul p.lyapunovB0
    have h2 := (hint 2).smul ((1 + p.lyapunovEta) * p.lyapunovB1)
    have h3 := (hint 3).smul ((1 + p.lyapunovEta) * p.lyapunovB2)
    have h4 := (hint 4).smul ((1 + p.lyapunovEta) * p.lyapunovB3)
    have h5 := (hint 5).smul ((1 + p.lyapunovEta / 2) * p.lyapunovB4)
    exact (((h1.add h2).add h3).add h4).add h5
  have hV_diff :
      perturbedLyapunovV p (X t) - perturbedLyapunovV p (X 0) =
        riemannLiouvilleIntegral α 0 (fun s ↦ perturbedLyapunovDirectionalDeriv p (X s)) t := by
    unfold perturbedLyapunovV
    simp only [stateE_def, stateI_def, stateP_def, stateA_def, stateH_def]
    rw [hsol 1 (by decide), hsol 2 (by decide), hsol 3 (by decide), hsol 4 (by decide),
      hsol 5 (by decide)]
    unfold perturbedLyapunovDirectionalDeriv
    rw [riemannLiouvilleIntegral_linComb5 p.lyapunovB0 ((1 + p.lyapunovEta) * p.lyapunovB1)
      ((1 + p.lyapunovEta) * p.lyapunovB2) ((1 + p.lyapunovEta) * p.lyapunovB3)
      ((1 + p.lyapunovEta / 2) * p.lyapunovB4)
      (f := fun i s ↦ covidVectorField p (X s) i) hint]
    ring
  have hmono := riemannLiouvilleIntegral_mono_on hα hdV_int (hV_int.smul (-c))
    (fun s hs ↦ perturbedLyapunovDirectionalDeriv_le_neg_mul hp hR0
      (hX_feas s ⟨hs.1.le, hs.2.le.trans ht.2⟩))
  rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul] at hmono
  have hVt_nn : 0 ≤ perturbedLyapunovV p (X t) :=
    perturbedLyapunovV_nonneg hp hR0 (hX_feas t ht).1
  rw [le_div_iff₀ hc]
  nlinarith

end Papers.arxiv_2501_03428
