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
# Portugal Calibration, Six Model Variants, RMSD Goodness-of-Fit, and $\mathcal{R}_0$ Sensitivity

This module formalizes Section 5 and Subsection 5.1 of Khalighi, Lahti,
Ndaïrou, Rashkov, and Torres, *Fractional modelling of COVID-19 transmission incorporating
asymptomatic and super-spreader individuals* (`arXiv:2501.03428v1`):

1. **Portugal Calibration Data, Initial Conditions, and Six Model Variants**:
   `portugalInitialPopulation`, `portugalInitialState`, `CovidParams.HasTable1FixedRates`,
   `CovidParams.IsModelM1`, `CovidParams.IsModelM2`, `stateP_eq_zero_of_isModelM1_volterra`,
   `stateA_eq_zero_of_isModelM2_volterra`, `paramsM1`..`paramsFM3`, `ordersM1`..`ordersFM3`, and
   submodel reductions of `basicReproductionNumber`.
2. **Root Mean Square Deviation (RMSD) and Goodness-of-Fit Comparisons**:
   `rmsd`, `rmsd_nonneg`, `rmsd_self`, `rmsd_comm`, `rmsd_eq_zero_iff`, reported RMSD errors
   `rmsdReportedM1`..`rmsdReportedFM3`, and the fractional-vs-integer and compartment-inclusion
   ordering theorems.
3. **Sensitivity Analysis of the Basic Reproduction Number $\mathcal{R}_0$**:
   `forwardSensitivityIndex`, the parameter sensitivity indices
   `sensitivityBeta`..`sensitivityKappa`, exact closed-form rational formulas proved via
   `HasDerivAt`, analytical sign and homogeneity laws, the complete parameter influence rankings
   across all six calibrated models, and the Table 3 sensitivity erratum witnesses
   `errata_table3_deltaA_contradicts_exact_identity` and
   `errata_table3_printed_row_deltaA_violates_sum_rule`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2501_03428

private lemma forall_fin8 {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (i : Fin 8) : P i := by
  fin_cases i <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7

/-! ### Section 5: Portugal Calibration Data and Initial Conditions -/

/-- Scaled initial total population $N_0 = 10280000 / 1363$ for the Portugal COVID-19
calibration. -/
noncomputable def portugalInitialPopulation : ℝ := 10280000 / 1363

/-- Unfolding lemma for `portugalInitialPopulation`. -/
theorem portugalInitialPopulation_def : portugalInitialPopulation = 10280000 / 1363 := rfl

/-- The Portugal initial population $N_0 = 10280000 / 1363$ is strictly positive. -/
theorem portugalInitialPopulation_pos : 0 < portugalInitialPopulation := by
  unfold portugalInitialPopulation; norm_num

/-- The Portugal initial population $N_0 = 10280000 / 1363$ strictly exceeds the initial infected
count $5$. -/
theorem five_lt_portugalInitialPopulation : 5 < portugalInitialPopulation := by
  unfold portugalInitialPopulation; norm_num

/-- Initial state vector
$X_0 = (N_0 - 5, 0, 4, 1, 0, 0, 0, 0) \in \mathbb{R}^8$ for the Portugal COVID-19 simulation. -/
noncomputable def portugalInitialState : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun i : Fin 8 ↦
    if i = 0 then portugalInitialPopulation - 5
    else if i = 2 then 4 else if i = 3 then 1 else 0

/-- Initial susceptible population $S_0 = N_0 - 5$. -/
@[simp, grind =] theorem stateS_portugalInitialState :
    stateS portugalInitialState = portugalInitialPopulation - 5 := rfl
/-- Initial exposed population $E_0 = 0$. -/
@[simp, grind =] theorem stateE_portugalInitialState : stateE portugalInitialState = 0 := rfl
/-- Initial symptomatic infectious population $I_0 = 4$. -/
@[simp, grind =] theorem stateI_portugalInitialState : stateI portugalInitialState = 4 := rfl
/-- Initial super-spreader population $P_0 = 1$. -/
@[simp, grind =] theorem stateP_portugalInitialState : stateP portugalInitialState = 1 := rfl
/-- Initial asymptomatic population $A_0 = 0$. -/
@[simp, grind =] theorem stateA_portugalInitialState : stateA portugalInitialState = 0 := rfl
/-- Initial hospitalized population $H_0 = 0$. -/
@[simp, grind =] theorem stateH_portugalInitialState : stateH portugalInitialState = 0 := rfl
/-- Initial recovered population $R_0 = 0$. -/
@[simp, grind =] theorem stateR_portugalInitialState : stateR portugalInitialState = 0 := rfl
/-- Initial fatality count $F_0 = 0$. -/
@[simp, grind =] theorem stateF_portugalInitialState : stateF portugalInitialState = 0 := rfl

/-- The coordinates of `portugalInitialState` sum to `portugalInitialPopulation`. -/
@[simp] theorem totalPopulation_portugalInitialState :
    totalPopulation portugalInitialState = portugalInitialPopulation := by
  rw [totalPopulation_eq]; simp; ring

/-- The Portugal initial state lies in the mass simplex of total population $N_0$. -/
theorem portugalInitialState_mem_massSimplex :
    portugalInitialState ∈ ODE.massSimplex (Fin 8) portugalInitialPopulation := by
  refine ⟨?_, totalPopulation_portugalInitialState⟩
  have h5 := five_lt_portugalInitialPopulation
  refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [portugalInitialState, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> linarith

/-- The Portugal initial state lies in the biologically feasible region $\Omega(N_0)$. -/
theorem portugalInitialState_mem_feasibleRegion :
    portugalInitialState ∈ feasibleRegion portugalInitialPopulation :=
  massSimplex_subset_feasibleRegion portugalInitialPopulation portugalInitialState_mem_massSimplex

/-! ### Section 5: Six Model Variants (M1, FM1, M2, FM2, M3, FM3) -/

/-- Unfolding lemma for `reproductionTermI`. -/
theorem reproductionTermI_def (p : CovidParams) :
    reproductionTermI p = p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) := rfl

/-- Unfolding lemma for `reproductionTermP`. -/
theorem reproductionTermP_def (p : CovidParams) :
    reproductionTermP p = p.ρ₂ * (p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP) :=
  rfl

/-- Unfolding lemma for `reproductionTermA`. -/
theorem reproductionTermA_def (p : CovidParams) :
    reproductionTermA p = p.β'' * (1 - p.ρ₁ - p.ρ₂) / p.δa := rfl

/-- Structural constraint for submodels M1 and FM1 lacking super-spreader individuals
($\beta' = 0$, $\rho_2 = 0$, $\delta_p = 0$). -/
def CovidParams.IsModelM1 (p : CovidParams) : Prop := p.β' = 0 ∧ p.ρ₂ = 0 ∧ p.δp = 0

/-- Unfolding lemma for `CovidParams.IsModelM1`. -/
theorem CovidParams.isModelM1_def (p : CovidParams) :
    p.IsModelM1 ↔ p.β' = 0 ∧ p.ρ₂ = 0 ∧ p.δp = 0 := Iff.rfl

/-- Under `CovidParams.IsModelM1`, the super-spreader contribution $\mathcal{R}_{0, P}$ to the basic
reproduction number vanishes. -/
theorem reproductionTermP_eq_zero_of_isModelM1 {p : CovidParams} (hp : p.IsModelM1) :
    reproductionTermP p = 0 := by rw [reproductionTermP_def, hp.2.1, zero_mul, zero_div]

/-- Under `CovidParams.IsModelM1`, the asymptomatic contribution $\mathcal{R}_{0, A}$ simplifies to
$\frac{\beta'' (1 - \rho_1)}{\delta_a}$. -/
theorem reproductionTermA_of_isModelM1 {p : CovidParams} (hp : p.IsModelM1) :
    reproductionTermA p = p.β'' * (1 - p.ρ₁) / p.δa := by
  rw [reproductionTermA_def, hp.2.1, sub_zero]

/-- Under `CovidParams.IsModelM1`, the basic reproduction number $\mathcal{R}_0$ reduces to the sum
of the symptomatic and asymptomatic reproduction terms
$\frac{\beta \rho_1 (\gamma_a l + \varpi_h)}{\varpi_h \varpi_i} +
\frac{\beta'' (1 - \rho_1)}{\delta_a}$. -/
theorem basicReproductionNumber_of_isModelM1 {p : CovidParams} (hp : p.IsModelM1) :
    basicReproductionNumber p =
      p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) +
        p.β'' * (1 - p.ρ₁) / p.δa := by
  rw [basicReproductionNumber_eq_add_three, reproductionTermP_eq_zero_of_isModelM1 hp,
    reproductionTermA_of_isModelM1 hp, add_zero]; rfl

/-- Under `CovidParams.IsModelM1`, the super-spreader plane $P = 0$ is invariant under the vector
field (`stateP (covidVectorField p X) = 0` whenever `stateP X = 0`). -/
theorem stateP_covidVectorField_eq_zero_of_isModelM1 {p : CovidParams} (hp : p.IsModelM1)
    {X : EuclideanSpace ℝ (Fin 8)} (hP : stateP X = 0) :
    stateP (covidVectorField p X) = 0 := by
  rw [stateP_covidVectorField, hp.2.1, hP, mul_zero, zero_mul, mul_zero, sub_zero]

/-- Under `CovidParams.IsModelM1`, any continuous Volterra trajectory on $[0, T]$ with
$P(0) = 0$ and order $\alpha_P > 0$ satisfies $P(t) = 0$ for all $t \in [0, T]$
(Summary Box, lines 997–998). -/
theorem stateP_eq_zero_of_isModelM1_volterra {p : CovidParams} (hp : p.IsModelM1)
    {αP T : ℝ} (hαP : 0 < αP)
    {X : ℝ → EuclideanSpace ℝ (Fin 8)} (hX_cont : ContinuousOn X (Icc 0 T))
    (hP0 : stateP (X 0) = 0)
    (hsol : ∀ t ∈ Icc 0 T,
      stateP (X t) = stateP (X 0) +
        riemannLiouvilleIntegral αP 0 (fun s ↦ stateP (covidVectorField p (X s))) t) :
    ∀ t ∈ Icc 0 T, stateP (X t) = 0 := by
  let u : ℝ → ℝ := fun t ↦ |stateP (X t)|
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    ((EuclideanSpace.proj (3 : Fin 8)).continuous.comp_continuousOn hX_cont).abs
  have hu_nn : ∀ t ∈ Icc 0 T, 0 ≤ u t := fun _ _ ↦ abs_nonneg _
  have hG : 0 < Real.Gamma αP := Real.Gamma_pos_of_pos hαP
  have hq₀ : 0 ≤ |p.varpiP| / Real.Gamma αP := div_nonneg (abs_nonneg _) hG.le
  have hF_P : ∀ s, stateP (covidVectorField p (X s)) = -p.varpiP * stateP (X s) := fun s ↦ by
    rw [stateP_covidVectorField, hp.2.1, mul_zero, zero_mul, zero_sub, neg_mul]
  have hstep : ∀ r ∈ Icc 0 T,
      u r ≤ (|p.varpiP| / Real.Gamma αP) * ∫ s in (0 : ℝ)..r, (r - s) ^ (αP - 1) * u s := by
    intro r hr
    have hint_dom : IntervalIntegrable
        (fun s ↦ (r - s) ^ (αP - 1) * (|p.varpiP| * u s)) volume 0 r :=
      intervalIntegrable_sub_rpow_mul_of_continuousOn (by linarith) hr.1
        (continuousOn_const.mul (hu_cont.mono (Icc_subset_Icc_right hr.2)))
    have hdom_Ioo : IntegrableOn
        (fun s ↦ (r - s) ^ (αP - 1) * (|p.varpiP| * u s)) (Ioo 0 r) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mp hint_dom
    have hr_eq : stateP (X r) =
        (Real.Gamma αP)⁻¹ *
          ∫ s in Ioo 0 r, (r - s) ^ (αP - 1) * stateP (covidVectorField p (X s)) := by
      rw [hsol r hr, hP0, zero_add, MeasureTheory.riemannLiouvilleIntegral_def,
        ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul, div_eq_inv_mul, mul_assoc]
    have habs_int :
        |∫ s in Ioo 0 r, (r - s) ^ (αP - 1) * stateP (covidVectorField p (X s))| ≤
          ∫ s in Ioo 0 r, (r - s) ^ (αP - 1) * (|p.varpiP| * u s) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hdom_Ioo ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < r - s := sub_pos.mpr hs.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hts _),
        hF_P s, abs_mul, abs_neg]
    have hpull :
        ∫ s in Ioo 0 r, (r - s) ^ (αP - 1) * (|p.varpiP| * u s) =
          |p.varpiP| * ∫ s in (0 : ℝ)..r, (r - s) ^ (αP - 1) * u s := by
      rw [intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      ring
    calc u r = |stateP (X r)| := rfl
      _ = (Real.Gamma αP)⁻¹ *
            |∫ s in Ioo 0 r, (r - s) ^ (αP - 1) * stateP (covidVectorField p (X s))| := by
          rw [hr_eq, abs_mul, abs_of_pos (inv_pos.mpr hG)]
      _ ≤ (Real.Gamma αP)⁻¹ *
            ∫ s in Ioo 0 r, (r - s) ^ (αP - 1) * (|p.varpiP| * u s) :=
          mul_le_mul_of_nonneg_left habs_int (inv_nonneg.mpr hG.le)
      _ = (|p.varpiP| / Real.Gamma αP) * ∫ s in (0 : ℝ)..r, (r - s) ^ (αP - 1) * u s := by
          rw [hpull]; ring
  intro t ht
  exact abs_eq_zero.mp (eq_zero_of_fractional_gronwall_zero hαP hq₀ hu_cont hu_nn hstep ht)

/-- Structural constraint for submodels M2 and FM2 lacking asymptomatic individuals
($\beta'' = 0$, $\delta_a = 0$, $\rho_2 = 1 - \rho_1$). -/
def CovidParams.IsModelM2 (p : CovidParams) : Prop := p.β'' = 0 ∧ p.δa = 0 ∧ p.ρ₂ = 1 - p.ρ₁

/-- Unfolding lemma for `CovidParams.IsModelM2`. -/
theorem CovidParams.isModelM2_def (p : CovidParams) :
    p.IsModelM2 ↔ p.β'' = 0 ∧ p.δa = 0 ∧ p.ρ₂ = 1 - p.ρ₁ := Iff.rfl

/-- Under `CovidParams.IsModelM2`, the progression rate $\varpi_e = \kappa (1 - \rho_1 - \rho_2)$
into the asymptomatic compartment vanishes. -/
theorem varpiE_eq_zero_of_isModelM2 {p : CovidParams} (hp : p.IsModelM2) :
    p.varpiE = 0 := by rw [CovidParams.varpiE_def, hp.2.2]; ring

/-- Under `CovidParams.IsModelM2`, the asymptomatic contribution $\mathcal{R}_{0, A}$ to the basic
reproduction number vanishes. -/
theorem reproductionTermA_eq_zero_of_isModelM2 {p : CovidParams} (hp : p.IsModelM2) :
    reproductionTermA p = 0 := by rw [reproductionTermA_def, hp.1, zero_mul, zero_div]

/-- Under `CovidParams.IsModelM2`, the super-spreader contribution $\mathcal{R}_{0, P}$ simplifies
to $\frac{(1 - \rho_1) (\beta \gamma_a l + \beta' \varpi_h)}{\varpi_h \varpi_p}$. -/
theorem reproductionTermP_of_isModelM2 {p : CovidParams} (hp : p.IsModelM2) :
    reproductionTermP p =
      (1 - p.ρ₁) * (p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP) := by
  rw [reproductionTermP_def, hp.2.2]

/-- Under `CovidParams.IsModelM2`, the basic reproduction number $\mathcal{R}_0$ reduces to the sum
of the symptomatic and super-spreader reproduction terms
$\frac{\beta \rho_1 (\gamma_a l + \varpi_h)}{\varpi_h \varpi_i} +
\frac{(1 - \rho_1) (\beta \gamma_a l + \beta' \varpi_h)}{\varpi_h \varpi_p}$. -/
theorem basicReproductionNumber_of_isModelM2 {p : CovidParams} (hp : p.IsModelM2) :
    basicReproductionNumber p =
      p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) +
        (1 - p.ρ₁) * (p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP) := by
  rw [basicReproductionNumber_eq_add_three, reproductionTermA_eq_zero_of_isModelM2 hp,
    reproductionTermP_of_isModelM2 hp, add_zero]; rfl

/-- Under `CovidParams.IsModelM2`, the asymptomatic rate of change `stateA (covidVectorField p X)`
vanishes identically on $\mathbb{R}^8$. -/
theorem stateA_covidVectorField_eq_zero_of_isModelM2 {p : CovidParams} (hp : p.IsModelM2)
    (X : EuclideanSpace ℝ (Fin 8)) :
    stateA (covidVectorField p X) = 0 := by
  rw [stateA_covidVectorField, varpiE_eq_zero_of_isModelM2 hp, hp.2.1, zero_mul, zero_mul, sub_zero]

/-- Under `CovidParams.IsModelM2`, any Volterra trajectory on $[0, T]$ with $A(0) = 0$ satisfies
$A(t) = 0$ for all $t \in [0, T]$ (Summary Box, lines 999–1000). -/
theorem stateA_eq_zero_of_isModelM2_volterra {p : CovidParams} (hp : p.IsModelM2)
    {αA T : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 8)} (hA0 : stateA (X 0) = 0)
    (hsol : ∀ t ∈ Icc 0 T,
      stateA (X t) = stateA (X 0) +
        riemannLiouvilleIntegral αA 0 (fun s ↦ stateA (covidVectorField p (X s))) t) :
    ∀ t ∈ Icc 0 T, stateA (X t) = 0 := by
  intro t ht
  have hfun : (fun s ↦ stateA (covidVectorField p (X s))) = (0 : ℝ → ℝ) :=
    funext fun s ↦ stateA_covidVectorField_eq_zero_of_isModelM2 hp (X s)
  rw [hsol t ht, hA0, zero_add, hfun, riemannLiouvilleIntegral_zero]

/-- Calibrated parameter bundle for integer-order Model M1 (lacking super-spreader individuals)
fitted to Portugal COVID-19 data. -/
noncomputable def paramsM1 : CovidParams :=
  { β := 3.3687, β' := 0, β'' := 4.9091, l := 1.6054, κ := 0.0366,
    ρ₁ := 0.7010, ρ₂ := 0, γa := 0.1375, γi := 0.0560, γr := 0.9180,
    δi := 0.0442, δp := 0, δh := 0.0038, δa := 0.0055, N := portugalInitialPopulation }

/-- Calibrated parameter bundle for fractional-order Model FM1 (lacking super-spreader individuals)
fitted to Portugal COVID-19 data. -/
noncomputable def paramsFM1 : CovidParams :=
  { β := 3.4956, β' := 0, β'' := 5.0111, l := 1.6054, κ := 0.0366,
    ρ₁ := 0.6002, ρ₂ := 0, γa := 0.1375, γi := 0.0560, γr := 0.9180,
    δi := 0.0442, δp := 0, δh := 0.0038, δa := 0.0061, N := portugalInitialPopulation }

/-- Calibrated parameter bundle for integer-order Model M2 (lacking asymptomatic individuals, with
$\rho_2 = 1 - \rho_1$) fitted to Portugal COVID-19 data. -/
noncomputable def paramsM2 : CovidParams :=
  { β := 3.1300, β' := 7.9889, β'' := 0, l := 1.6054, κ := 0.0366,
    ρ₁ := 0.8760, ρ₂ := 1 - 0.8760, γa := 0.1375, γi := 0.0560, γr := 0.9180,
    δi := 0.0442, δp := 0.0197, δh := 0.0038, δa := 0, N := portugalInitialPopulation }

/-- Calibrated parameter bundle for fractional-order Model FM2 (lacking asymptomatic individuals,
with $\rho_2 = 1 - \rho_1$) fitted to Portugal COVID-19 data. -/
noncomputable def paramsFM2 : CovidParams :=
  { β := 3.5122, β' := 7.7403, β'' := 0, l := 1.6054, κ := 0.0366,
    ρ₁ := 0.8311, ρ₂ := 1 - 0.8311, γa := 0.1375, γi := 0.0560, γr := 0.9180,
    δi := 0.0442, δp := 0.0400, δh := 0.0038, δa := 0, N := portugalInitialPopulation }

/-- Calibrated parameter bundle for integer-order Model M3 (full 8-compartment model with both
super-spreader and asymptomatic individuals) fitted to Portugal COVID-19 data. -/
noncomputable def paramsM3 : CovidParams :=
  { β := 3.1221, β' := 5.0792, β'' := 4.6831, l := 1.6054, κ := 0.0366,
    ρ₁ := 0.5990, ρ₂ := 0.1500, γa := 0.1375, γi := 0.0560, γr := 0.9180,
    δi := 0.0442, δp := 0.0010, δh := 0.0038, δa := 0.0097, N := portugalInitialPopulation }

/-- Calibrated parameter bundle for fractional-order Model FM3 (full 8-compartment model with both
super-spreader and asymptomatic individuals) fitted to Portugal COVID-19 data. -/
noncomputable def paramsFM3 : CovidParams :=
  { β := 2.9763, β' := 7.8959, β'' := 2.7722, l := 1.6054, κ := 0.0366,
    ρ₁ := 0.5273, ρ₂ := 0.2509, γa := 0.1375, γi := 0.0560, γr := 0.9180,
    δi := 0.0442, δp := 0.0017, δh := 0.0038, δa := 0.0204, N := portugalInitialPopulation }

/-- Derivative orders $\alpha = (1, 1, 1, 1, 1, 1, 1, 1)$ for integer-order Model M1. -/
def ordersM1 : Fin 8 → ℝ := fun _ ↦ 1

/-- Fitted fractional derivative orders
$\alpha = (0.9035, 1, 1, 0.8500, 1, 1, 1, 0.8998)$ for Model FM1. -/
noncomputable def ordersFM1 : Fin 8 → ℝ := fun i ↦
  if i = 0 then 0.9035 else if i = 3 then 0.8500 else if i = 7 then 0.8998 else 1.0000

/-- Derivative orders $\alpha = (1, 1, 1, 1, 1, 1, 1, 1)$ for integer-order Model M2. -/
def ordersM2 : Fin 8 → ℝ := fun _ ↦ 1

/-- Fitted fractional derivative orders
$\alpha = (1, 0.9776, 0.8932, 1, 0.8500, 1, 1, 1)$ for Model FM2. -/
noncomputable def ordersFM2 : Fin 8 → ℝ := fun i ↦
  if i = 1 then 0.9776 else if i = 2 then 0.8932 else if i = 4 then 0.8500 else 1.0000

/-- Derivative orders $\alpha = (1, 1, 1, 1, 1, 1, 1, 1)$ for integer-order Model M3. -/
def ordersM3 : Fin 8 → ℝ := fun _ ↦ 1

/-- Fitted fractional derivative orders
$\alpha = (0.9786, 1, 1, 1, 1, 1, 1, 0.9399)$ for Model FM3. -/
noncomputable def ordersFM3 : Fin 8 → ℝ := fun i ↦
  if i = 0 then 0.9786 else if i = 7 then 0.9399 else 1.0000

/-- All derivative orders of Model M1 lie in $(0, 1]$. -/
theorem ordersM1_mem_Ioc (i : Fin 8) : ordersM1 i ∈ Ioc 0 1 := by simp [ordersM1]

/-- All fitted fractional derivative orders of Model FM1 lie in $(0, 1]$. -/
theorem ordersFM1_mem_Ioc (i : Fin 8) : ordersFM1 i ∈ Ioc 0 1 := by
  revert i; refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [ordersFM1, mem_Ioc, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    constructor <;> norm_num

/-- All derivative orders of Model M2 lie in $(0, 1]$. -/
theorem ordersM2_mem_Ioc (i : Fin 8) : ordersM2 i ∈ Ioc 0 1 := by simp [ordersM2]

/-- All fitted fractional derivative orders of Model FM2 lie in $(0, 1]$. -/
theorem ordersFM2_mem_Ioc (i : Fin 8) : ordersFM2 i ∈ Ioc 0 1 := by
  revert i; refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [ordersFM2, mem_Ioc, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    constructor <;> norm_num

/-- All derivative orders of Model M3 lie in $(0, 1]$. -/
theorem ordersM3_mem_Ioc (i : Fin 8) : ordersM3 i ∈ Ioc 0 1 := by simp [ordersM3]

/-- All fitted fractional derivative orders of Model FM3 lie in $(0, 1]$. -/
theorem ordersFM3_mem_Ioc (i : Fin 8) : ordersFM3 i ∈ Ioc 0 1 := by
  revert i; refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [ordersFM3, mem_Ioc, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    constructor <;> norm_num

/-- The calibrated parameter bundle `paramsM1` satisfies the Model M1 structural constraints. -/
theorem paramsM1_isModelM1 : paramsM1.IsModelM1 := ⟨rfl, rfl, rfl⟩
/-- The calibrated parameter bundle `paramsFM1` satisfies the Model M1 structural constraints. -/
theorem paramsFM1_isModelM1 : paramsFM1.IsModelM1 := ⟨rfl, rfl, rfl⟩
/-- The calibrated parameter bundle `paramsM2` satisfies the Model M2 structural constraints. -/
theorem paramsM2_isModelM2 : paramsM2.IsModelM2 := ⟨rfl, rfl, rfl⟩
/-- The calibrated parameter bundle `paramsFM2` satisfies the Model M2 structural constraints. -/
theorem paramsFM2_isModelM2 : paramsFM2.IsModelM2 := ⟨rfl, rfl, rfl⟩

/-- The calibrated parameter bundle `paramsM3` satisfies `CovidParams.IsValid`. -/
theorem paramsM3_isValid : paramsM3.IsValid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [paramsM3, portugalInitialPopulation]

/-- The calibrated parameter bundle `paramsFM3` satisfies `CovidParams.IsValid`. -/
theorem paramsFM3_isValid : paramsFM3.IsValid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [paramsFM3, portugalInitialPopulation]

/-- The calibrated parameter bundle `paramsM1` satisfies `CovidParams.IsNonneg`. -/
theorem paramsM1_isNonneg : paramsM1.IsNonneg := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [paramsM1, portugalInitialPopulation]

/-- The calibrated parameter bundle `paramsFM1` satisfies `CovidParams.IsNonneg`. -/
theorem paramsFM1_isNonneg : paramsFM1.IsNonneg := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [paramsFM1, portugalInitialPopulation]

/-- The calibrated parameter bundle `paramsM2` satisfies `CovidParams.IsNonneg`. -/
theorem paramsM2_isNonneg : paramsM2.IsNonneg := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [paramsM2, portugalInitialPopulation]

/-- The calibrated parameter bundle `paramsFM2` satisfies `CovidParams.IsNonneg`. -/
theorem paramsFM2_isNonneg : paramsFM2.IsNonneg := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [paramsFM2, portugalInitialPopulation]

/-- The calibrated parameter bundle `paramsM3` satisfies `CovidParams.IsNonneg`. -/
theorem paramsM3_isNonneg : paramsM3.IsNonneg := paramsM3_isValid.isNonneg
/-- The calibrated parameter bundle `paramsFM3` satisfies `CovidParams.IsNonneg`. -/
theorem paramsFM3_isNonneg : paramsFM3.IsNonneg := paramsFM3_isValid.isNonneg

/-- Fixed literature parameter values reported in Table 1 (`\label{tab:parCovid}`, lines 380–402)
and shared across all six calibrated models M1, FM1, M2, FM2, M3, and FM3:
$l = 1.6054$, $\kappa = 0.0366$, $\gamma_a = 0.1375$, $\gamma_i = 0.0560$, $\gamma_r = 0.9180$,
$\delta_i = 0.0442$, and $\delta_h = 0.0038$. -/
def CovidParams.HasTable1FixedRates (p : CovidParams) : Prop :=
  p.l = 1.6054 ∧ p.κ = 0.0366 ∧ p.γa = 0.1375 ∧ p.γi = 0.0560 ∧
    p.γr = 0.9180 ∧ p.δi = 0.0442 ∧ p.δh = 0.0038

/-- Definitional equivalence for `CovidParams.HasTable1FixedRates`. -/
@[simp, grind =]
theorem CovidParams.hasTable1FixedRates_iff (p : CovidParams) :
    p.HasTable1FixedRates ↔
      p.l = 1.6054 ∧ p.κ = 0.0366 ∧ p.γa = 0.1375 ∧ p.γi = 0.0560 ∧
        p.γr = 0.9180 ∧ p.δi = 0.0442 ∧ p.δh = 0.0038 := Iff.rfl

/-- The calibrated parameter bundle `paramsM1` uses the fixed Table 1 baseline rates. -/
theorem paramsM1_hasTable1FixedRates : paramsM1.HasTable1FixedRates :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The calibrated parameter bundle `paramsFM1` uses the fixed Table 1 baseline rates. -/
theorem paramsFM1_hasTable1FixedRates : paramsFM1.HasTable1FixedRates :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The calibrated parameter bundle `paramsM2` uses the fixed Table 1 baseline rates. -/
theorem paramsM2_hasTable1FixedRates : paramsM2.HasTable1FixedRates :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The calibrated parameter bundle `paramsFM2` uses the fixed Table 1 baseline rates. -/
theorem paramsFM2_hasTable1FixedRates : paramsFM2.HasTable1FixedRates :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The calibrated parameter bundle `paramsM3` uses the fixed Table 1 baseline rates. -/
theorem paramsM3_hasTable1FixedRates : paramsM3.HasTable1FixedRates :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The calibrated parameter bundle `paramsFM3` uses the fixed Table 1 baseline rates. -/
theorem paramsFM3_hasTable1FixedRates : paramsFM3.HasTable1FixedRates :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Section 5: Root Mean Square Deviation (RMSD) and Goodness-of-Fit Comparisons -/

/-- Root mean square deviation
$\mathrm{RMSD}(x, \widehat{x}) = \sqrt{\frac{1}{n} \sum_{t=1}^n (x_t - \widehat{x}_t)^2}$
between approximated values $x$ and observed data $\widehat{x}$ over $n$ sample points. -/
noncomputable def rmsd {n : ℕ} (x xHat : Fin n → ℝ) : ℝ :=
  Real.sqrt ((∑ t : Fin n, (x t - xHat t) ^ 2) / (n : ℝ))

/-- Unfolding lemma for `rmsd`. -/
theorem rmsd_def {n : ℕ} (x xHat : Fin n → ℝ) :
    rmsd x xHat = Real.sqrt ((∑ t : Fin n, (x t - xHat t) ^ 2) / (n : ℝ)) := rfl

/-- The root mean square deviation is always nonnegative. -/
theorem rmsd_nonneg {n : ℕ} (x xHat : Fin n → ℝ) : 0 ≤ rmsd x xHat := Real.sqrt_nonneg _

/-- The root mean square deviation of any time series with itself is zero. -/
@[simp] theorem rmsd_self {n : ℕ} (x : Fin n → ℝ) : rmsd x x = 0 := by simp [rmsd]

/-- The root mean square deviation is symmetric in its two arguments. -/
theorem rmsd_comm {n : ℕ} (x xHat : Fin n → ℝ) : rmsd x xHat = rmsd xHat x := by
  unfold rmsd; congr 2; exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- The square of `rmsd x xHat` equals the mean squared error
$\frac{1}{n} \sum_{t=1}^n (x_t - \widehat{x}_t)^2$. -/
theorem rmsd_sq {n : ℕ} (x xHat : Fin n → ℝ) :
    (rmsd x xHat) ^ 2 = (∑ t : Fin n, (x t - xHat t) ^ 2) / (n : ℝ) :=
  Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n))

/-- For a nonempty sample ($n \ne 0$), `rmsd x xHat = 0` if and only if $x = \widehat{x}$. -/
theorem rmsd_eq_zero_iff {n : ℕ} [NeZero n] (x xHat : Fin n → ℝ) :
    rmsd x xHat = 0 ↔ x = xHat := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum_nn : 0 ≤ ∑ t : Fin n, (x t - xHat t) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [rmsd_def, Real.sqrt_eq_zero (div_nonneg hsum_nn hn.le), div_eq_zero_iff,
    or_iff_left hn.ne', Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, sq_eq_zero_iff, sub_eq_zero, true_implies, funext_iff]

/-- Reported RMSD fitting error for integer-order Model M1 on Portugal COVID-19 data. -/
noncomputable def rmsdReportedM1 : ℝ := 123.3005
/-- Reported RMSD fitting error for fractional-order Model FM1 on Portugal COVID-19 data. -/
noncomputable def rmsdReportedFM1 : ℝ := 107.4498
/-- Reported RMSD fitting error for integer-order Model M2 on Portugal COVID-19 data. -/
noncomputable def rmsdReportedM2 : ℝ := 116.4057
/-- Reported RMSD fitting error for fractional-order Model FM2 on Portugal COVID-19 data. -/
noncomputable def rmsdReportedFM2 : ℝ := 109.8153
/-- Reported RMSD fitting error for integer-order Model M3 on Portugal COVID-19 data. -/
noncomputable def rmsdReportedM3 : ℝ := 108.2076
/-- Reported RMSD fitting error for fractional-order Model FM3 on Portugal COVID-19 data. -/
noncomputable def rmsdReportedFM3 : ℝ := 99.3987

/-- Fractional derivative orders strictly improve the RMSD fit of Model M1
($\mathrm{RMSD}(\mathrm{FM1}) < \mathrm{RMSD}(\mathrm{M1})$). -/
theorem rmsdReportedFM1_lt_rmsdReportedM1 : rmsdReportedFM1 < rmsdReportedM1 := by
  unfold rmsdReportedFM1 rmsdReportedM1; norm_num

/-- Fractional derivative orders strictly improve the RMSD fit of Model M2
($\mathrm{RMSD}(\mathrm{FM2}) < \mathrm{RMSD}(\mathrm{M2})$). -/
theorem rmsdReportedFM2_lt_rmsdReportedM2 : rmsdReportedFM2 < rmsdReportedM2 := by
  unfold rmsdReportedFM2 rmsdReportedM2; norm_num

/-- Fractional derivative orders strictly improve the RMSD fit of Model M3
($\mathrm{RMSD}(\mathrm{FM3}) < \mathrm{RMSD}(\mathrm{M3})$). -/
theorem rmsdReportedFM3_lt_rmsdReportedM3 : rmsdReportedFM3 < rmsdReportedM3 := by
  unfold rmsdReportedFM3 rmsdReportedM3; norm_num

/-- The RMSD reduction achieved by passing from integer to fractional order is strictly smaller for
Model M2 than for Model M1
($\mathrm{RMSD}(\mathrm{M2}) - \mathrm{RMSD}(\mathrm{FM2}) <
\mathrm{RMSD}(\mathrm{M1}) - \mathrm{RMSD}(\mathrm{FM1})$). -/
theorem rmsdReported_fractional_improvement_FM2_lt_FM1 :
    rmsdReportedM2 - rmsdReportedFM2 < rmsdReportedM1 - rmsdReportedFM1 := by
  unfold rmsdReportedM2 rmsdReportedFM2 rmsdReportedM1 rmsdReportedFM1; norm_num

/-- Among the integer-order models, Model M3 (incorporating both super-spreader and asymptomatic
individuals) strictly outperforms Model M2, which in turn strictly outperforms Model M1. -/
theorem rmsdReported_integer_order_ranking :
    rmsdReportedM3 < rmsdReportedM2 ∧ rmsdReportedM2 < rmsdReportedM1 := by
  unfold rmsdReportedM3 rmsdReportedM2 rmsdReportedM1; constructor <;> norm_num

/-- Among the fractional-order models, Model FM3 strictly outperforms Model FM1, which in turn
strictly outperforms Model FM2. -/
theorem rmsdReported_fractional_order_ranking :
    rmsdReportedFM3 < rmsdReportedFM1 ∧ rmsdReportedFM1 < rmsdReportedFM2 := by
  unfold rmsdReportedFM3 rmsdReportedFM1 rmsdReportedFM2; constructor <;> norm_num

/-- Complete strict RMSD ordering across all six calibrated models:
$\mathrm{FM3} < \mathrm{FM1} < \mathrm{M3} < \mathrm{FM2} < \mathrm{M2} < \mathrm{M1}$. -/
theorem rmsdReported_full_ranking :
    rmsdReportedFM3 < rmsdReportedFM1 ∧ rmsdReportedFM1 < rmsdReportedM3 ∧
      rmsdReportedM3 < rmsdReportedFM2 ∧ rmsdReportedFM2 < rmsdReportedM2 ∧
      rmsdReportedM2 < rmsdReportedM1 := by
  unfold rmsdReportedFM3 rmsdReportedFM1 rmsdReportedM3 rmsdReportedFM2 rmsdReportedM2
    rmsdReportedM1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Fractional-order Model FM3 achieves the strict minimum RMSD across all five competing models
M1, FM1, M2, FM2, and M3. -/
theorem rmsdReportedFM3_strict_minimum :
    rmsdReportedFM3 < rmsdReportedM1 ∧ rmsdReportedFM3 < rmsdReportedFM1 ∧
      rmsdReportedFM3 < rmsdReportedM2 ∧ rmsdReportedFM3 < rmsdReportedFM2 ∧
      rmsdReportedFM3 < rmsdReportedM3 := by
  unfold rmsdReportedFM3 rmsdReportedM1 rmsdReportedFM1 rmsdReportedM2 rmsdReportedFM2
    rmsdReportedM3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Subsection 5.1: Sensitivity Analysis of the Basic Reproduction Number $\mathcal{R}_0$ -/

/-- Forward normalized sensitivity index (elasticity)
$\mathcal{S}_q^f = \frac{\partial f}{\partial q} \frac{q}{f(q)}$ of a quantity $f$ with respect to
a parameter $q$. -/
noncomputable def forwardSensitivityIndex (f : ℝ → ℝ) (q : ℝ) : ℝ := deriv f q * (q / f q)

/-- Unfolding lemma for `forwardSensitivityIndex`. -/
theorem forwardSensitivityIndex_def (f : ℝ → ℝ) (q : ℝ) :
    forwardSensitivityIndex f q = deriv f q * (q / f q) := rfl

/-- Evaluation of `forwardSensitivityIndex f q` from a `HasDerivAt` certificate. -/
theorem forwardSensitivityIndex_of_hasDerivAt {f : ℝ → ℝ} {q f' : ℝ} (hf : HasDerivAt f f' q) :
    forwardSensitivityIndex f q = f' * (q / f q) := by
  rw [forwardSensitivityIndex_def, hf.deriv]

/-- Forward normalized sensitivity index $\mathcal{S}_\beta^{\mathcal{R}_0}$ of $\mathcal{R}_0$
with respect to the symptomatic transmission rate $\beta$. -/
noncomputable def sensitivityBeta (p : CovidParams) : ℝ :=
  forwardSensitivityIndex (fun v ↦ basicReproductionNumber { p with β := v }) p.β

/-- Forward normalized sensitivity index $\mathcal{S}_{\beta'}^{\mathcal{R}_0}$ of $\mathcal{R}_0$
with respect to the super-spreader transmission rate $\beta'$. -/
noncomputable def sensitivityBetaPrime (p : CovidParams) : ℝ :=
  forwardSensitivityIndex (fun v ↦ basicReproductionNumber { p with β' := v }) p.β'

/-- Forward normalized sensitivity index $\mathcal{S}_{\beta''}^{\mathcal{R}_0}$ of $\mathcal{R}_0$
with respect to the asymptomatic transmission rate $\beta''$. -/
noncomputable def sensitivityBetaDoublePrime (p : CovidParams) : ℝ :=
  forwardSensitivityIndex (fun v ↦ basicReproductionNumber { p with β'' := v }) p.β''

/-- Forward normalized sensitivity index $\mathcal{S}_l^{\mathcal{R}_0}$ of $\mathcal{R}_0$
with respect to the relative hospitalized transmissibility $l$. -/
noncomputable def sensitivityL (p : CovidParams) : ℝ :=
  forwardSensitivityIndex (fun v ↦ basicReproductionNumber { p with l := v }) p.l

/-- Forward normalized sensitivity index $\mathcal{S}_{\rho_1}^{\mathcal{R}_0}$ of $\mathcal{R}_0$
with respect to the symptomatic branching fraction $\rho_1$ (with $\rho_2$ independent). -/
noncomputable def sensitivityRho1 (p : CovidParams) : ℝ :=
  forwardSensitivityIndex (fun v ↦ basicReproductionNumber { p with ρ₁ := v }) p.ρ₁

/-- Forward normalized sensitivity index $\mathcal{S}_{\rho_1}^{\mathcal{R}_0}$ of $\mathcal{R}_0$
with respect to $\rho_1$ in submodels M2 and FM2 (where $A = 0$ and $\rho_2 = 1 - \rho_1$). -/
noncomputable def sensitivityRho1M2 (p : CovidParams) : ℝ :=
  forwardSensitivityIndex
    (fun v ↦ basicReproductionNumber { p with ρ₁ := v, ρ₂ := 1 - v, β'' := 0, δa := 0 }) p.ρ₁

/-- Forward normalized sensitivity index $\mathcal{S}_{\rho_2}^{\mathcal{R}_0}$ of $\mathcal{R}_0$
with respect to the super-spreader branching fraction $\rho_2$. -/
noncomputable def sensitivityRho2 (p : CovidParams) : ℝ :=
  forwardSensitivityIndex (fun v ↦ basicReproductionNumber { p with ρ₂ := v }) p.ρ₂

/-- Forward normalized sensitivity index $\mathcal{S}_{\gamma_a}^{\mathcal{R}_0}$ of
$\mathcal{R}_0$ with respect to the hospitalization rate $\gamma_a$. -/
noncomputable def sensitivityGammaA (p : CovidParams) : ℝ :=
  forwardSensitivityIndex (fun v ↦ basicReproductionNumber { p with γa := v }) p.γa

/-- Forward normalized sensitivity index $\mathcal{S}_{\gamma_i}^{\mathcal{R}_0}$ of
$\mathcal{R}_0$ with respect to the non-hospitalized recovery rate $\gamma_i$. -/
noncomputable def sensitivityGammaI (p : CovidParams) : ℝ :=
  forwardSensitivityIndex (fun v ↦ basicReproductionNumber { p with γi := v }) p.γi

/-- Forward normalized sensitivity index $\mathcal{S}_{\gamma_r}^{\mathcal{R}_0}$ of
$\mathcal{R}_0$ with respect to the hospitalized recovery rate $\gamma_r$. -/
noncomputable def sensitivityGammaR (p : CovidParams) : ℝ :=
  forwardSensitivityIndex (fun v ↦ basicReproductionNumber { p with γr := v }) p.γr

/-- Forward normalized sensitivity index $\mathcal{S}_{\delta_i}^{\mathcal{R}_0}$ of
$\mathcal{R}_0$ with respect to the symptomatic death rate $\delta_i$. -/
noncomputable def sensitivityDeltaI (p : CovidParams) : ℝ :=
  forwardSensitivityIndex (fun v ↦ basicReproductionNumber { p with δi := v }) p.δi

/-- Forward normalized sensitivity index $\mathcal{S}_{\delta_p}^{\mathcal{R}_0}$ of
$\mathcal{R}_0$ with respect to the super-spreader death rate $\delta_p$. -/
noncomputable def sensitivityDeltaP (p : CovidParams) : ℝ :=
  forwardSensitivityIndex (fun v ↦ basicReproductionNumber { p with δp := v }) p.δp

/-- Forward normalized sensitivity index $\mathcal{S}_{\delta_h}^{\mathcal{R}_0}$ of
$\mathcal{R}_0$ with respect to the hospitalized death rate $\delta_h$. -/
noncomputable def sensitivityDeltaH (p : CovidParams) : ℝ :=
  forwardSensitivityIndex (fun v ↦ basicReproductionNumber { p with δh := v }) p.δh

/-- Forward normalized sensitivity index $\mathcal{S}_{\delta_a}^{\mathcal{R}_0}$ of
$\mathcal{R}_0$ with respect to the asymptomatic death rate $\delta_a$. -/
noncomputable def sensitivityDeltaA (p : CovidParams) : ℝ :=
  forwardSensitivityIndex (fun v ↦ basicReproductionNumber { p with δa := v }) p.δa

/-- Forward normalized sensitivity index $\mathcal{S}_\kappa^{\mathcal{R}_0}$ of $\mathcal{R}_0$
with respect to the latent progression rate $\kappa$. -/
noncomputable def sensitivityKappa (p : CovidParams) : ℝ :=
  forwardSensitivityIndex (fun v ↦ basicReproductionNumber { p with κ := v }) p.κ

private lemma hasDerivAt_affine {f : ℝ → ℝ} {a b q : ℝ} (h : ∀ v, f v = a * v + b) :
    HasDerivAt f a q := by
  have h1 : HasDerivAt (fun v : ℝ ↦ a * v + b) a q := by
    simpa using ((hasDerivAt_id q).const_mul a).add_const b
  exact h1.congr_of_eventuallyEq (Eventually.of_forall h)

private lemma hasDerivAt_linear_div_add (m c a q : ℝ) (haq : a + q ≠ 0) :
    HasDerivAt (fun v : ℝ ↦ (m * v + c) / (a + v)) ((m * a - c) / (a + q) ^ 2) q := by
  have hnum : HasDerivAt (fun v : ℝ ↦ m * v + c) m q := by
    simpa using ((hasDerivAt_id q).const_mul m).add_const c
  have hden : HasDerivAt (fun v : ℝ ↦ a + v) 1 q := by
    simpa using (hasDerivAt_id q).const_add a
  convert hnum.div hden haq using 1; ring

private lemma hasDerivAt_div_add_const {f : ℝ → ℝ} {c a b q : ℝ} (haq : a + q ≠ 0)
    (h : ∀ v, f v = c / (a + v) + b) :
    HasDerivAt f (-c / (a + q) ^ 2) q := by
  have h1 := (hasDerivAt_linear_div_add 0 c a q haq).add_const b
  simp only [zero_mul, zero_add, zero_sub] at h1
  exact h1.congr_of_eventuallyEq (Eventually.of_forall h)

private lemma hasDerivAt_two_linear_div_add {f : ℝ → ℝ}
    {m₁ c₁ a₁ m₂ c₂ a₂ b q : ℝ} (ha₁ : a₁ + q ≠ 0) (ha₂ : a₂ + q ≠ 0)
    (h : ∀ v, f v = (m₁ * v + c₁) / (a₁ + v) + (m₂ * v + c₂) / (a₂ + v) + b) :
    HasDerivAt f ((m₁ * a₁ - c₁) / (a₁ + q) ^ 2 + (m₂ * a₂ - c₂) / (a₂ + q) ^ 2) q := by
  have h1 := ((hasDerivAt_linear_div_add m₁ c₁ a₁ q ha₁).add
    (hasDerivAt_linear_div_add m₂ c₂ a₂ q ha₂)).add_const b
  exact h1.congr_of_eventuallyEq (Eventually.of_forall h)

/-- The basic reproduction number $\mathcal{R}_0$ is independent of the latent progression rate
$\kappa$, so $\mathcal{S}_\kappa^{\mathcal{R}_0} = 0$. -/
@[simp] theorem sensitivityKappa_eq_zero (p : CovidParams) : sensitivityKappa p = 0 := by
  have hd : HasDerivAt (fun v ↦ basicReproductionNumber { p with κ := v }) 0 p.κ :=
    hasDerivAt_affine (b := basicReproductionNumber p) fun v ↦ by
      simp [basicReproductionNumber_def, CovidParams.varpiH_def, CovidParams.varpiI_def,
        CovidParams.varpiP_def]
  rw [sensitivityKappa, forwardSensitivityIndex_of_hasDerivAt hd, zero_mul]

/-- Closed-form formula for the sensitivity index $\mathcal{S}_\beta^{\mathcal{R}_0}$:
$\mathcal{S}_\beta^{\mathcal{R}_0} =
\frac{1}{\mathcal{R}_0}\left(\frac{\beta \rho_1 (\gamma_a l + \varpi_h)}{\varpi_h \varpi_i} +
\frac{\rho_2 \beta \gamma_a l}{\varpi_h \varpi_p}\right)$. -/
theorem sensitivityBeta_eq (p : CovidParams) :
    sensitivityBeta p =
      (p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) +
        p.ρ₂ * p.β * p.γa * p.l / (p.varpiH * p.varpiP)) / basicReproductionNumber p := by
  have hd : HasDerivAt (fun v ↦ basicReproductionNumber { p with β := v })
      (p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) +
        p.ρ₂ * p.γa * p.l / (p.varpiH * p.varpiP)) p.β :=
    hasDerivAt_affine
      (b := p.ρ₂ * p.β' * p.varpiH / (p.varpiH * p.varpiP) + p.β'' * (1 - p.ρ₁ - p.ρ₂) / p.δa)
      fun v ↦ by
        simp only [basicReproductionNumber_def, CovidParams.varpiH_def, CovidParams.varpiI_def,
          CovidParams.varpiP_def]; ring
  rw [sensitivityBeta, forwardSensitivityIndex_of_hasDerivAt hd]
  change _ = _ / basicReproductionNumber p; ring

/-- Closed-form formula for the sensitivity index $\mathcal{S}_{\beta'}^{\mathcal{R}_0}$:
$\mathcal{S}_{\beta'}^{\mathcal{R}_0} =
\frac{\rho_2 \beta' \varpi_h}{\varpi_h \varpi_p \mathcal{R}_0}$. -/
theorem sensitivityBetaPrime_eq (p : CovidParams) :
    sensitivityBetaPrime p =
      (p.ρ₂ * p.β' * p.varpiH / (p.varpiH * p.varpiP)) / basicReproductionNumber p := by
  have hd : HasDerivAt (fun v ↦ basicReproductionNumber { p with β' := v })
      (p.ρ₂ * p.varpiH / (p.varpiH * p.varpiP)) p.β' :=
    hasDerivAt_affine
      (b := p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) +
        p.ρ₂ * p.β * p.γa * p.l / (p.varpiH * p.varpiP) + p.β'' * (1 - p.ρ₁ - p.ρ₂) / p.δa)
      fun v ↦ by
        simp only [basicReproductionNumber_def, CovidParams.varpiH_def, CovidParams.varpiI_def,
          CovidParams.varpiP_def]; ring
  rw [sensitivityBetaPrime, forwardSensitivityIndex_of_hasDerivAt hd]
  change _ = _ / basicReproductionNumber p; ring

/-- Closed-form formula for the sensitivity index $\mathcal{S}_{\beta''}^{\mathcal{R}_0}$:
$\mathcal{S}_{\beta''}^{\mathcal{R}_0} = \frac{\mathcal{R}_{0, A}}{\mathcal{R}_0} =
\frac{\beta'' (1 - \rho_1 - \rho_2)}{\delta_a \mathcal{R}_0}$. -/
theorem sensitivityBetaDoublePrime_eq (p : CovidParams) :
    sensitivityBetaDoublePrime p = reproductionTermA p / basicReproductionNumber p := by
  have hd : HasDerivAt (fun v ↦ basicReproductionNumber { p with β'' := v })
      ((1 - p.ρ₁ - p.ρ₂) / p.δa) p.β'' :=
    hasDerivAt_affine
      (b := p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) +
        p.ρ₂ * (p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP))
      fun v ↦ by
        simp only [basicReproductionNumber_def, CovidParams.varpiH_def, CovidParams.varpiI_def,
          CovidParams.varpiP_def]; ring
  rw [sensitivityBetaDoublePrime, forwardSensitivityIndex_of_hasDerivAt hd]
  change _ = (p.β'' * (1 - p.ρ₁ - p.ρ₂) / p.δa) / basicReproductionNumber p; ring

/-- Closed-form formula for the sensitivity index $\mathcal{S}_l^{\mathcal{R}_0}$:
$\mathcal{S}_l^{\mathcal{R}_0} =
\frac{1}{\mathcal{R}_0}\left(\frac{\beta \rho_1 \gamma_a l}{\varpi_h \varpi_i} +
\frac{\rho_2 \beta \gamma_a l}{\varpi_h \varpi_p}\right)$. -/
theorem sensitivityL_eq (p : CovidParams) :
    sensitivityL p =
      (p.β * p.ρ₁ * p.γa * p.l / (p.varpiH * p.varpiI) +
        p.ρ₂ * p.β * p.γa * p.l / (p.varpiH * p.varpiP)) / basicReproductionNumber p := by
  have hd : HasDerivAt (fun v ↦ basicReproductionNumber { p with l := v })
      (p.β * p.ρ₁ * p.γa / (p.varpiH * p.varpiI) +
        p.ρ₂ * p.β * p.γa / (p.varpiH * p.varpiP)) p.l :=
    hasDerivAt_affine
      (b := p.β * p.ρ₁ * p.varpiH / (p.varpiH * p.varpiI) +
        p.ρ₂ * p.β' * p.varpiH / (p.varpiH * p.varpiP) + p.β'' * (1 - p.ρ₁ - p.ρ₂) / p.δa)
      fun v ↦ by
        simp only [basicReproductionNumber_def, CovidParams.varpiH_def, CovidParams.varpiI_def,
          CovidParams.varpiP_def]; ring
  rw [sensitivityL, forwardSensitivityIndex_of_hasDerivAt hd]
  change _ = _ / basicReproductionNumber p; ring

/-- Closed-form formula for the sensitivity index $\mathcal{S}_{\rho_1}^{\mathcal{R}_0}$:
$\mathcal{S}_{\rho_1}^{\mathcal{R}_0} =
\frac{\rho_1}{\mathcal{R}_0}\left(\frac{\beta (\gamma_a l + \varpi_h)}{\varpi_h \varpi_i} -
\frac{\beta''}{\delta_a}\right)$. -/
theorem sensitivityRho1_eq (p : CovidParams) :
    sensitivityRho1 p =
      p.ρ₁ * (p.β * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) - p.β'' / p.δa) /
        basicReproductionNumber p := by
  have hd : HasDerivAt (fun v ↦ basicReproductionNumber { p with ρ₁ := v })
      (p.β * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) - p.β'' / p.δa) p.ρ₁ :=
    hasDerivAt_affine
      (b := p.ρ₂ * (p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP) +
        p.β'' * (1 - p.ρ₂) / p.δa)
      fun v ↦ by
        simp only [basicReproductionNumber_def, CovidParams.varpiH_def, CovidParams.varpiI_def,
          CovidParams.varpiP_def]; ring
  rw [sensitivityRho1, forwardSensitivityIndex_of_hasDerivAt hd]
  change _ = _ / basicReproductionNumber p; ring

/-- Closed-form formula for the Model M2/FM2 sensitivity index
$\mathcal{S}_{\rho_1, \mathrm{M2}}^{\mathcal{R}_0}$ under `CovidParams.IsModelM2`:
$\mathcal{S}_{\rho_1, \mathrm{M2}}^{\mathcal{R}_0} =
\frac{\rho_1}{\mathcal{R}_0}\left(\frac{\beta (\gamma_a l + \varpi_h)}{\varpi_h \varpi_i} -
\frac{\beta \gamma_a l + \beta' \varpi_h}{\varpi_h \varpi_p}\right)$. -/
theorem sensitivityRho1M2_eq {p : CovidParams} (hp : p.IsModelM2) :
    sensitivityRho1M2 p =
      p.ρ₁ * (p.β * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) -
        (p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP)) /
        basicReproductionNumber p := by
  have hd : HasDerivAt
      (fun v ↦ basicReproductionNumber { p with ρ₁ := v, ρ₂ := 1 - v, β'' := 0, δa := 0 })
      (p.β * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) -
        (p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP)) p.ρ₁ :=
    hasDerivAt_affine (b := (p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP))
      fun v ↦ by
        simp only [basicReproductionNumber_def, CovidParams.varpiH_def, CovidParams.varpiI_def,
          CovidParams.varpiP_def]; ring
  have hbase :
      basicReproductionNumber { p with ρ₁ := p.ρ₁, ρ₂ := 1 - p.ρ₁, β'' := 0, δa := 0 } =
        basicReproductionNumber p := by congr 1; ext <;> simp [hp.1, hp.2.1, hp.2.2]
  rw [sensitivityRho1M2, forwardSensitivityIndex_of_hasDerivAt hd, hbase]; ring

/-- Closed-form formula for the sensitivity index $\mathcal{S}_{\rho_2}^{\mathcal{R}_0}$:
$\mathcal{S}_{\rho_2}^{\mathcal{R}_0} =
\frac{\rho_2}{\mathcal{R}_0}\left(\frac{\beta \gamma_a l + \beta' \varpi_h}{\varpi_h \varpi_p} -
\frac{\beta''}{\delta_a}\right)$. -/
theorem sensitivityRho2_eq (p : CovidParams) :
    sensitivityRho2 p =
      p.ρ₂ * ((p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP) - p.β'' / p.δa) /
        basicReproductionNumber p := by
  have hd : HasDerivAt (fun v ↦ basicReproductionNumber { p with ρ₂ := v })
      ((p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP) - p.β'' / p.δa) p.ρ₂ :=
    hasDerivAt_affine
      (b := p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) +
        p.β'' * (1 - p.ρ₁) / p.δa)
      fun v ↦ by
        simp only [basicReproductionNumber_def, CovidParams.varpiH_def, CovidParams.varpiI_def,
          CovidParams.varpiP_def]; ring
  rw [sensitivityRho2, forwardSensitivityIndex_of_hasDerivAt hd]
  change _ = _ / basicReproductionNumber p; ring

/-- Closed-form formula for the sensitivity index $\mathcal{S}_{\delta_i}^{\mathcal{R}_0}$ when
$\varpi_i \ne 0$:
$\mathcal{S}_{\delta_i}^{\mathcal{R}_0} =
-\frac{\delta_i \mathcal{R}_{0, I}}{\varpi_i \mathcal{R}_0}$. -/
theorem sensitivityDeltaI_eq (p : CovidParams) (hI : p.varpiI ≠ 0) :
    sensitivityDeltaI p =
      -(p.δi * reproductionTermI p / p.varpiI) / basicReproductionNumber p := by
  have haq : (p.γa + p.γi) + p.δi ≠ 0 := hI
  have hd : HasDerivAt (fun v ↦ basicReproductionNumber { p with δi := v })
      (-(p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / p.varpiH) / ((p.γa + p.γi) + p.δi) ^ 2) p.δi :=
    hasDerivAt_div_add_const haq (b := reproductionTermP p + reproductionTermA p) fun v ↦ by
      simp only [basicReproductionNumber_def, reproductionTermP_def, reproductionTermA_def,
        CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def,
        div_mul_eq_div_div]; ring
  rw [sensitivityDeltaI, forwardSensitivityIndex_of_hasDerivAt hd]
  have h1 : (p.γa + p.γi) + p.δi = p.varpiI := rfl
  rw [h1, sq, reproductionTermI_def]; simp only [div_mul_eq_div_div]; ring

/-- Closed-form formula for the sensitivity index $\mathcal{S}_{\delta_p}^{\mathcal{R}_0}$ when
$\varpi_p \ne 0$:
$\mathcal{S}_{\delta_p}^{\mathcal{R}_0} =
-\frac{\delta_p \mathcal{R}_{0, P}}{\varpi_p \mathcal{R}_0}$. -/
theorem sensitivityDeltaP_eq (p : CovidParams) (hP : p.varpiP ≠ 0) :
    sensitivityDeltaP p =
      -(p.δp * reproductionTermP p / p.varpiP) / basicReproductionNumber p := by
  have haq : (p.γa + p.γi) + p.δp ≠ 0 := hP
  have hd : HasDerivAt (fun v ↦ basicReproductionNumber { p with δp := v })
      (-(p.ρ₂ * (p.β * p.γa * p.l + p.β' * p.varpiH) / p.varpiH) /
        ((p.γa + p.γi) + p.δp) ^ 2) p.δp :=
    hasDerivAt_div_add_const haq (b := reproductionTermI p + reproductionTermA p) fun v ↦ by
      simp only [basicReproductionNumber_def, reproductionTermI_def, reproductionTermA_def,
        CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def,
        div_mul_eq_div_div]; ring
  rw [sensitivityDeltaP, forwardSensitivityIndex_of_hasDerivAt hd]
  have h1 : (p.γa + p.γi) + p.δp = p.varpiP := rfl
  rw [h1, sq, reproductionTermP_def]; simp only [div_mul_eq_div_div]; ring

/-- Closed-form formula for the sensitivity index $\mathcal{S}_{\delta_a}^{\mathcal{R}_0}$ when
$\delta_a \ne 0$:
$\mathcal{S}_{\delta_a}^{\mathcal{R}_0} = -\frac{\mathcal{R}_{0, A}}{\mathcal{R}_0} =
-\frac{\beta'' (1 - \rho_1 - \rho_2)}{\delta_a \mathcal{R}_0}$. -/
theorem sensitivityDeltaA_eq (p : CovidParams) (hδa : p.δa ≠ 0) :
    sensitivityDeltaA p = -reproductionTermA p / basicReproductionNumber p := by
  have haq : 0 + p.δa ≠ 0 := by simpa using hδa
  have hd : HasDerivAt (fun v ↦ basicReproductionNumber { p with δa := v })
      (-(p.β'' * (1 - p.ρ₁ - p.ρ₂)) / (0 + p.δa) ^ 2) p.δa :=
    hasDerivAt_div_add_const haq (b := reproductionTermI p + reproductionTermP p) fun v ↦ by
      simp only [basicReproductionNumber_def, reproductionTermI_def, reproductionTermP_def,
        CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def, zero_add]; ring
  rw [sensitivityDeltaA, forwardSensitivityIndex_of_hasDerivAt hd]
  change _ = -(p.β'' * (1 - p.ρ₁ - p.ρ₂) / p.δa) / basicReproductionNumber p
  rw [zero_add, sq]; field_simp [hδa]

/-- Closed-form formula for the sensitivity index $\mathcal{S}_{\gamma_i}^{\mathcal{R}_0}$ when
$\varpi_i \ne 0$ and $\varpi_p \ne 0$:
$\mathcal{S}_{\gamma_i}^{\mathcal{R}_0} =
-\frac{\gamma_i}{\mathcal{R}_0}\left(\frac{\mathcal{R}_{0, I}}{\varpi_i} +
\frac{\mathcal{R}_{0, P}}{\varpi_p}\right)$. -/
theorem sensitivityGammaI_eq (p : CovidParams) (hI : p.varpiI ≠ 0) (hP : p.varpiP ≠ 0) :
    sensitivityGammaI p =
      -(p.γi * (reproductionTermI p / p.varpiI + reproductionTermP p / p.varpiP)) /
        basicReproductionNumber p := by
  have ha₁ : (p.γa + p.δi) + p.γi ≠ 0 := by intro h; apply hI; rw [CovidParams.varpiI_def]; linarith
  have ha₂ : (p.γa + p.δp) + p.γi ≠ 0 := by intro h; apply hP; rw [CovidParams.varpiP_def]; linarith
  have hd := hasDerivAt_two_linear_div_add
    (f := fun v ↦ basicReproductionNumber { p with γi := v })
    (m₁ := 0) (c₁ := p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / p.varpiH) (a₁ := p.γa + p.δi)
    (m₂ := 0) (c₂ := p.ρ₂ * (p.β * p.γa * p.l + p.β' * p.varpiH) / p.varpiH) (a₂ := p.γa + p.δp)
    (b := reproductionTermA p) ha₁ ha₂ fun v ↦ by
      have hd1 : p.γa + v + p.δi = (p.γa + p.δi) + v := by ring
      have hd2 : p.γa + v + p.δp = (p.γa + p.δp) + v := by ring
      simp only [basicReproductionNumber_def, reproductionTermA_def, CovidParams.varpiH_def,
        CovidParams.varpiI_def, CovidParams.varpiP_def, hd1, hd2, div_mul_eq_div_div]; ring
  rw [sensitivityGammaI, forwardSensitivityIndex_of_hasDerivAt hd]
  have h1 : (p.γa + p.δi) + p.γi = p.varpiI := by rw [CovidParams.varpiI_def]; ring
  have h2 : (p.γa + p.δp) + p.γi = p.varpiP := by rw [CovidParams.varpiP_def]; ring
  rw [h1, h2, sq, sq, reproductionTermI_def, reproductionTermP_def]
  simp only [div_mul_eq_div_div]; ring

/-- Closed-form formula for the sensitivity index $\mathcal{S}_{\gamma_r}^{\mathcal{R}_0}$ when
$\varpi_h \ne 0$:
$\mathcal{S}_{\gamma_r}^{\mathcal{R}_0} = -\frac{\gamma_r}{\varpi_h \mathcal{R}_0}
\left(\frac{\beta \rho_1 \gamma_a l}{\varpi_h \varpi_i} +
\frac{\rho_2 \beta \gamma_a l}{\varpi_h \varpi_p}\right) =
-\frac{\gamma_r}{\varpi_h} \mathcal{S}_l^{\mathcal{R}_0}$. -/
theorem sensitivityGammaR_eq (p : CovidParams) (hH : p.varpiH ≠ 0) :
    sensitivityGammaR p =
      -(p.γr / p.varpiH) *
        ((p.β * p.ρ₁ * p.γa * p.l / (p.varpiH * p.varpiI) +
          p.ρ₂ * p.β * p.γa * p.l / (p.varpiH * p.varpiP)) / basicReproductionNumber p) := by
  have ha : p.δh + p.γr ≠ 0 := by intro h; apply hH; rw [CovidParams.varpiH_def]; linarith
  have hd := hasDerivAt_two_linear_div_add
    (f := fun v ↦ basicReproductionNumber { p with γr := v })
    (m₁ := p.β * p.ρ₁ / p.varpiI) (c₁ := p.β * p.ρ₁ * (p.γa * p.l + p.δh) / p.varpiI) (a₁ := p.δh)
    (m₂ := p.ρ₂ * p.β' / p.varpiP) (c₂ := p.ρ₂ * (p.β * p.γa * p.l + p.β' * p.δh) / p.varpiP)
    (a₂ := p.δh) (b := reproductionTermA p) ha ha fun v ↦ by
      simp only [basicReproductionNumber_def, reproductionTermA_def, CovidParams.varpiH_def,
        CovidParams.varpiI_def, CovidParams.varpiP_def, div_mul_eq_div_div]; ring
  rw [sensitivityGammaR, forwardSensitivityIndex_of_hasDerivAt hd]
  change _ = -(p.γr / p.varpiH) *
    ((p.β * p.ρ₁ * p.γa * p.l / (p.varpiH * p.varpiI) +
      p.ρ₂ * p.β * p.γa * p.l / (p.varpiH * p.varpiP)) / basicReproductionNumber p)
  have h1 : p.δh + p.γr = p.varpiH := by rw [CovidParams.varpiH_def]; ring
  rw [h1, sq]; simp only [div_mul_eq_div_div]; ring

/-- Closed-form formula for the sensitivity index $\mathcal{S}_{\delta_h}^{\mathcal{R}_0}$ when
$\varpi_h \ne 0$:
$\mathcal{S}_{\delta_h}^{\mathcal{R}_0} = -\frac{\delta_h}{\varpi_h \mathcal{R}_0}
\left(\frac{\beta \rho_1 \gamma_a l}{\varpi_h \varpi_i} +
\frac{\rho_2 \beta \gamma_a l}{\varpi_h \varpi_p}\right) =
-\frac{\delta_h}{\varpi_h} \mathcal{S}_l^{\mathcal{R}_0}$. -/
theorem sensitivityDeltaH_eq (p : CovidParams) (hH : p.varpiH ≠ 0) :
    sensitivityDeltaH p =
      -(p.δh / p.varpiH) *
        ((p.β * p.ρ₁ * p.γa * p.l / (p.varpiH * p.varpiI) +
          p.ρ₂ * p.β * p.γa * p.l / (p.varpiH * p.varpiP)) / basicReproductionNumber p) := by
  have ha : p.γr + p.δh ≠ 0 := hH
  have hd := hasDerivAt_two_linear_div_add
    (f := fun v ↦ basicReproductionNumber { p with δh := v })
    (m₁ := p.β * p.ρ₁ / p.varpiI) (c₁ := p.β * p.ρ₁ * (p.γa * p.l + p.γr) / p.varpiI) (a₁ := p.γr)
    (m₂ := p.ρ₂ * p.β' / p.varpiP) (c₂ := p.ρ₂ * (p.β * p.γa * p.l + p.β' * p.γr) / p.varpiP)
    (a₂ := p.γr) (b := reproductionTermA p) ha ha fun v ↦ by
      simp only [basicReproductionNumber_def, reproductionTermA_def, CovidParams.varpiH_def,
        CovidParams.varpiI_def, CovidParams.varpiP_def, div_mul_eq_div_div]; ring
  rw [sensitivityDeltaH, forwardSensitivityIndex_of_hasDerivAt hd]
  change _ = -(p.δh / p.varpiH) *
    ((p.β * p.ρ₁ * p.γa * p.l / (p.varpiH * p.varpiI) +
      p.ρ₂ * p.β * p.γa * p.l / (p.varpiH * p.varpiP)) / basicReproductionNumber p)
  have h1 : p.γr + p.δh = p.varpiH := rfl
  rw [h1, sq]; simp only [div_mul_eq_div_div]; ring

/-- Closed-form formula for the sensitivity index $\mathcal{S}_{\gamma_a}^{\mathcal{R}_0}$ when
$\varpi_i \ne 0$ and $\varpi_p \ne 0$:
$\mathcal{S}_{\gamma_a}^{\mathcal{R}_0} = \frac{\gamma_a}{\mathcal{R}_0}
\left(\frac{\beta \rho_1 (l (\gamma_i + \delta_i) - \varpi_h)}{\varpi_h \varpi_i^2} +
\frac{\rho_2 (\beta l (\gamma_i + \delta_p) - \beta' \varpi_h)}{\varpi_h \varpi_p^2}\right)$. -/
theorem sensitivityGammaA_eq (p : CovidParams) (hI : p.varpiI ≠ 0) (hP : p.varpiP ≠ 0) :
    sensitivityGammaA p =
      p.γa * (p.β * p.ρ₁ * (p.l * (p.γi + p.δi) - p.varpiH) / (p.varpiH * p.varpiI ^ 2) +
        p.ρ₂ * (p.β * p.l * (p.γi + p.δp) - p.β' * p.varpiH) / (p.varpiH * p.varpiP ^ 2)) /
        basicReproductionNumber p := by
  have ha₁ : (p.γi + p.δi) + p.γa ≠ 0 := by intro h; apply hI; rw [CovidParams.varpiI_def]; linarith
  have ha₂ : (p.γi + p.δp) + p.γa ≠ 0 := by intro h; apply hP; rw [CovidParams.varpiP_def]; linarith
  have hd := hasDerivAt_two_linear_div_add
    (f := fun v ↦ basicReproductionNumber { p with γa := v })
    (m₁ := p.β * p.ρ₁ * p.l / p.varpiH) (c₁ := p.β * p.ρ₁ * p.varpiH / p.varpiH)
    (a₁ := p.γi + p.δi) (m₂ := p.ρ₂ * p.β * p.l / p.varpiH)
    (c₂ := p.ρ₂ * p.β' * p.varpiH / p.varpiH) (a₂ := p.γi + p.δp)
    (b := reproductionTermA p) ha₁ ha₂ fun v ↦ by
      have hd1 : v + p.γi + p.δi = (p.γi + p.δi) + v := by ring
      have hd2 : v + p.γi + p.δp = (p.γi + p.δp) + v := by ring
      simp only [basicReproductionNumber_def, reproductionTermA_def, CovidParams.varpiH_def,
        CovidParams.varpiI_def, CovidParams.varpiP_def, hd1, hd2, div_mul_eq_div_div]; ring
  rw [sensitivityGammaA, forwardSensitivityIndex_of_hasDerivAt hd]
  change _ = p.γa * (p.β * p.ρ₁ * (p.l * (p.γi + p.δi) - p.varpiH) / (p.varpiH * p.varpiI ^ 2) +
    p.ρ₂ * (p.β * p.l * (p.γi + p.δp) - p.β' * p.varpiH) / (p.varpiH * p.varpiP ^ 2)) /
    basicReproductionNumber p
  have h1 : (p.γi + p.δi) + p.γa = p.varpiI := by rw [CovidParams.varpiI_def]; ring
  have h2 : (p.γi + p.δp) + p.γa = p.varpiP := by rw [CovidParams.varpiP_def]; ring
  rw [h1, h2, sq, sq]; simp only [div_mul_eq_div_div]; ring

/-! ### Subsection 5.1: General Analytical Sign and Homogeneity Laws for $\mathcal{R}_0$ -/

/-- For valid parameters $p$, the sensitivity index $\mathcal{S}_\beta^{\mathcal{R}_0}$ is strictly
positive. -/
theorem sensitivityBeta_pos {p : CovidParams} (hp : p.IsValid) : 0 < sensitivityBeta p := by
  rw [sensitivityBeta_eq]
  have := hp.β_pos; have := hp.ρ₁_pos; have := hp.ρ₂_pos; have := hp.γa_pos; have := hp.l_pos
  have := hp.varpiH_pos; have := hp.varpiI_pos; have := hp.varpiP_pos
  have := basicReproductionNumber_pos hp; positivity

/-- For valid parameters $p$, the sensitivity index $\mathcal{S}_{\beta'}^{\mathcal{R}_0}$ is
strictly positive. -/
theorem sensitivityBetaPrime_pos {p : CovidParams} (hp : p.IsValid) :
    0 < sensitivityBetaPrime p := by
  rw [sensitivityBetaPrime_eq]
  have := hp.ρ₂_pos; have := hp.β'_pos; have := hp.varpiH_pos; have := hp.varpiP_pos
  have := basicReproductionNumber_pos hp; positivity

/-- For valid parameters $p$, the sensitivity index $\mathcal{S}_{\beta''}^{\mathcal{R}_0}$ is
strictly positive. -/
theorem sensitivityBetaDoublePrime_pos {p : CovidParams} (hp : p.IsValid) :
    0 < sensitivityBetaDoublePrime p := by
  rw [sensitivityBetaDoublePrime_eq]
  exact div_pos (reproductionTermA_pos hp) (basicReproductionNumber_pos hp)

/-- For valid parameters $p$, the sensitivity index $\mathcal{S}_l^{\mathcal{R}_0}$ is strictly
positive. -/
theorem sensitivityL_pos {p : CovidParams} (hp : p.IsValid) : 0 < sensitivityL p := by
  rw [sensitivityL_eq]
  have := hp.β_pos; have := hp.ρ₁_pos; have := hp.ρ₂_pos; have := hp.γa_pos; have := hp.l_pos
  have := hp.varpiH_pos; have := hp.varpiI_pos; have := hp.varpiP_pos
  have := basicReproductionNumber_pos hp; positivity

/-- For valid parameters $p$, the sensitivity index $\mathcal{S}_{\gamma_i}^{\mathcal{R}_0}$ is
strictly negative. -/
theorem sensitivityGammaI_neg {p : CovidParams} (hp : p.IsValid) : sensitivityGammaI p < 0 := by
  rw [sensitivityGammaI_eq p hp.varpiI_pos.ne' hp.varpiP_pos.ne', neg_div, neg_lt_zero]
  have := hp.γi_pos; have := reproductionTermI_pos hp; have := reproductionTermP_pos hp
  have := hp.varpiI_pos; have := hp.varpiP_pos; have := basicReproductionNumber_pos hp; positivity

/-- For valid parameters $p$, the sensitivity index $\mathcal{S}_{\gamma_r}^{\mathcal{R}_0}$ is
strictly negative. -/
theorem sensitivityGammaR_neg {p : CovidParams} (hp : p.IsValid) : sensitivityGammaR p < 0 := by
  rw [sensitivityGammaR_eq p hp.varpiH_pos.ne', ← sensitivityL_eq, neg_mul, neg_lt_zero]
  have := hp.γr_pos; have := hp.varpiH_pos; have := sensitivityL_pos hp; positivity

/-- For valid parameters $p$, the sensitivity index $\mathcal{S}_{\delta_i}^{\mathcal{R}_0}$ is
strictly negative. -/
theorem sensitivityDeltaI_neg {p : CovidParams} (hp : p.IsValid) : sensitivityDeltaI p < 0 := by
  rw [sensitivityDeltaI_eq p hp.varpiI_pos.ne', neg_div, neg_lt_zero]
  have := hp.δi_pos; have := reproductionTermI_pos hp; have := hp.varpiI_pos
  have := basicReproductionNumber_pos hp; positivity

/-- For valid parameters $p$, the sensitivity index $\mathcal{S}_{\delta_p}^{\mathcal{R}_0}$ is
strictly negative. -/
theorem sensitivityDeltaP_neg {p : CovidParams} (hp : p.IsValid) : sensitivityDeltaP p < 0 := by
  rw [sensitivityDeltaP_eq p hp.varpiP_pos.ne', neg_div, neg_lt_zero]
  have := hp.δp_pos; have := reproductionTermP_pos hp; have := hp.varpiP_pos
  have := basicReproductionNumber_pos hp; positivity

/-- For valid parameters $p$, the sensitivity index $\mathcal{S}_{\delta_h}^{\mathcal{R}_0}$ is
strictly negative. -/
theorem sensitivityDeltaH_neg {p : CovidParams} (hp : p.IsValid) : sensitivityDeltaH p < 0 := by
  rw [sensitivityDeltaH_eq p hp.varpiH_pos.ne', ← sensitivityL_eq, neg_mul, neg_lt_zero]
  have := hp.δh_pos; have := hp.varpiH_pos; have := sensitivityL_pos hp; positivity

/-- For valid parameters $p$, the sensitivity index $\mathcal{S}_{\delta_a}^{\mathcal{R}_0}$ is
strictly negative. -/
theorem sensitivityDeltaA_neg {p : CovidParams} (hp : p.IsValid) : sensitivityDeltaA p < 0 := by
  rw [sensitivityDeltaA_eq p hp.δa_pos.ne', neg_div, neg_lt_zero]
  exact div_pos (reproductionTermA_pos hp) (basicReproductionNumber_pos hp)

/-- Exact sign condition for $\mathcal{S}_{\rho_1}^{\mathcal{R}_0} < 0$: for valid parameters $p$,
$\mathcal{S}_{\rho_1}^{\mathcal{R}_0} < 0$ if and only if the per-case symptomatic transmission
contribution $\frac{\beta (\gamma_a l + \varpi_h)}{\varpi_h \varpi_i}$ is strictly smaller than the
per-case asymptomatic transmission contribution $\frac{\beta''}{\delta_a}$. -/
theorem sensitivityRho1_neg_iff {p : CovidParams} (hp : p.IsValid) :
    sensitivityRho1 p < 0 ↔
      p.β * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) < p.β'' / p.δa := by
  rw [sensitivityRho1_eq, div_lt_iff₀ (basicReproductionNumber_pos hp), zero_mul,
    mul_neg_iff, or_iff_left (by rintro ⟨h1, _⟩; linarith [hp.ρ₁_pos]),
    and_iff_right hp.ρ₁_pos, sub_lt_zero]

/-- Exact sign condition for $\mathcal{S}_{\rho_1}^{\mathcal{R}_0} < 0$ under sufficient per-case
asymptomatic dominance. -/
theorem sensitivityRho1_neg {p : CovidParams} (hp : p.IsValid)
    (hdom : p.β * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) < p.β'' / p.δa) :
    sensitivityRho1 p < 0 :=
  (sensitivityRho1_neg_iff hp).mpr hdom

/-- Exact sign condition for $\mathcal{S}_{\rho_2}^{\mathcal{R}_0} < 0$: for valid parameters $p$,
$\mathcal{S}_{\rho_2}^{\mathcal{R}_0} < 0$ if and only if the per-case super-spreader transmission
contribution $\frac{\beta \gamma_a l + \beta' \varpi_h}{\varpi_h \varpi_p}$ is strictly smaller than
the per-case asymptomatic transmission contribution $\frac{\beta''}{\delta_a}$. -/
theorem sensitivityRho2_neg_iff {p : CovidParams} (hp : p.IsValid) :
    sensitivityRho2 p < 0 ↔
      (p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP) < p.β'' / p.δa := by
  rw [sensitivityRho2_eq, div_lt_iff₀ (basicReproductionNumber_pos hp), zero_mul,
    mul_neg_iff, or_iff_left (by rintro ⟨h1, _⟩; linarith [hp.ρ₂_pos]),
    and_iff_right hp.ρ₂_pos, sub_lt_zero]

/-- Exact sign condition for $\mathcal{S}_{\rho_2}^{\mathcal{R}_0} < 0$ under sufficient per-case
asymptomatic dominance. -/
theorem sensitivityRho2_neg {p : CovidParams} (hp : p.IsValid)
    (hdom : (p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP) < p.β'' / p.δa) :
    sensitivityRho2 p < 0 :=
  (sensitivityRho2_neg_iff hp).mpr hdom

/-- For valid parameters $p$, when $l (\gamma_i + \delta_i) < \varpi_h$ and
$\beta l (\gamma_i + \delta_p) \le \beta' \varpi_h$, the hospitalization sensitivity index
$\mathcal{S}_{\gamma_a}^{\mathcal{R}_0}$ is strictly negative. -/
theorem sensitivityGammaA_neg {p : CovidParams} (hp : p.IsValid)
    (hI_dom : p.l * (p.γi + p.δi) < p.varpiH)
    (hP_dom : p.β * p.l * (p.γi + p.δp) ≤ p.β' * p.varpiH) :
    sensitivityGammaA p < 0 := by
  rw [sensitivityGammaA_eq p hp.varpiI_pos.ne' hp.varpiP_pos.ne',
    div_lt_iff₀ (basicReproductionNumber_pos hp), zero_mul]
  have h1 : p.β * p.ρ₁ * (p.l * (p.γi + p.δi) - p.varpiH) / (p.varpiH * p.varpiI ^ 2) < 0 :=
    div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hp.β_pos hp.ρ₁_pos) (sub_neg.mpr hI_dom))
      (mul_pos hp.varpiH_pos (sq_pos_of_pos hp.varpiI_pos))
  have h2 : p.ρ₂ * (p.β * p.l * (p.γi + p.δp) - p.β' * p.varpiH) /
      (p.varpiH * p.varpiP ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hp.ρ₂_pos.le (sub_nonpos.mpr hP_dom))
      (mul_pos hp.varpiH_pos (sq_pos_of_pos hp.varpiP_pos)).le
  exact mul_neg_of_pos_of_neg hp.γa_pos (add_lt_of_lt_of_nonpos h1 h2)

/-- **Euler degree-1 homogeneity of $\mathcal{R}_0$ in the transmission rates
$(\beta, \beta', \beta'')$**: whenever $\mathcal{R}_0 \ne 0$,
$\mathcal{S}_\beta^{\mathcal{R}_0} + \mathcal{S}_{\beta'}^{\mathcal{R}_0} +
\mathcal{S}_{\beta''}^{\mathcal{R}_0} = 1$. -/
theorem sensitivityBeta_add_prime_add_doublePrime (p : CovidParams)
    (hR0 : basicReproductionNumber p ≠ 0) :
    sensitivityBeta p + sensitivityBetaPrime p + sensitivityBetaDoublePrime p = 1 := by
  rw [sensitivityBeta_eq, sensitivityBetaPrime_eq, sensitivityBetaDoublePrime_eq,
    ← add_div, ← add_div, div_eq_one_iff_eq hR0, basicReproductionNumber_def,
    reproductionTermA_def]; ring

/-- **Exact balance between asymptomatic transmission and removal sensitivities**: when
$\delta_a \ne 0$,
$\mathcal{S}_{\beta''}^{\mathcal{R}_0} + \mathcal{S}_{\delta_a}^{\mathcal{R}_0} = 0$. -/
theorem sensitivityBetaDoublePrime_add_deltaA (p : CovidParams) (hδa : p.δa ≠ 0) :
    sensitivityBetaDoublePrime p + sensitivityDeltaA p = 0 := by
  rw [sensitivityBetaDoublePrime_eq, sensitivityDeltaA_eq p hδa, neg_div, add_neg_cancel]

/-- **Exact balance between hospitalized transmissibility and hospital removal sensitivities**:
when $\varpi_h \ne 0$,
$\mathcal{S}_l^{\mathcal{R}_0} + \mathcal{S}_{\gamma_r}^{\mathcal{R}_0} +
\mathcal{S}_{\delta_h}^{\mathcal{R}_0} = 0$. -/
theorem sensitivityL_add_gammaR_add_deltaH (p : CovidParams) (hH : p.varpiH ≠ 0) :
    sensitivityL p + sensitivityGammaR p + sensitivityDeltaH p = 0 := by
  rw [sensitivityGammaR_eq p hH, sensitivityDeltaH_eq p hH, ← sensitivityL_eq]
  have hsum : 1 - p.γr / p.varpiH - p.δh / p.varpiH = 0 := by
    rw [sub_sub, ← add_div, ← CovidParams.varpiH_def, div_self hH, sub_self]
  linarith [congrArg (· * sensitivityL p) hsum]

/-- **Euler degree-(-1) homogeneity of $\mathcal{R}_0$ in the seven transition/removal rates
$(\gamma_a, \gamma_i, \gamma_r, \delta_i, \delta_p, \delta_h, \delta_a)$**: for valid parameters
$p$, the seven rate sensitivity indices sum to $-1$. -/
theorem sensitivity_removal_rates_sum_eq_neg_one {p : CovidParams} (hp : p.IsValid) :
    sensitivityGammaA p + sensitivityGammaI p + sensitivityGammaR p +
      sensitivityDeltaI p + sensitivityDeltaP p + sensitivityDeltaH p +
      sensitivityDeltaA p = -1 := by
  have hI := hp.varpiI_pos.ne'; have hP := hp.varpiP_pos.ne'
  have hH := hp.varpiH_pos.ne'; have hδa := hp.δa_pos.ne'
  have hR0 := (basicReproductionNumber_pos hp).ne'
  have hGRDH : sensitivityGammaR p + sensitivityDeltaH p = -sensitivityL p := by
    linarith [sensitivityL_add_gammaR_add_deltaH p hH]
  have hsum :
      sensitivityGammaA p + sensitivityGammaI p + sensitivityGammaR p +
        sensitivityDeltaI p + sensitivityDeltaP p + sensitivityDeltaH p +
        sensitivityDeltaA p =
      sensitivityGammaA p + sensitivityGammaI p + sensitivityDeltaI p +
        sensitivityDeltaP p - sensitivityL p + sensitivityDeltaA p := by linarith
  rw [hsum, sensitivityGammaA_eq p hI hP, sensitivityGammaI_eq p hI hP,
    sensitivityDeltaI_eq p hI, sensitivityDeltaP_eq p hP, sensitivityL_eq p,
    sensitivityDeltaA_eq p hδa, ← add_div, ← add_div, ← add_div, ← sub_div, ← add_div,
    div_eq_iff hR0, basicReproductionNumber_def, reproductionTermI_def,
    reproductionTermP_def, reproductionTermA_def]
  simp only [CovidParams.varpiI_def, CovidParams.varpiP_def, CovidParams.varpiH_def] at hI hP hH ⊢
  field_simp [hI, hP, hH, hδa]; ring

/-! ### Subsection 5.1: Calibrated Parameter Sensitivity Rankings Across All Six Models -/

/-- **Model M1 positive sensitivity ranking**: in calibrated Model M1, the asymptomatic transmission
rate $\beta''$ has the largest positive sensitivity index
($\mathcal{S}_{\beta''}^{\mathcal{R}_0} > \mathcal{S}_\beta^{\mathcal{R}_0} >
\mathcal{S}_l^{\mathcal{R}_0} > \mathcal{S}_{\beta'}^{\mathcal{R}_0} = 0$). -/
theorem sensitivity_positive_ranking_paramsM1 :
    sensitivityBetaPrime paramsM1 = 0 ∧ 0 < sensitivityL paramsM1 ∧
      sensitivityL paramsM1 < sensitivityBeta paramsM1 ∧
      sensitivityBeta paramsM1 < sensitivityBetaDoublePrime paramsM1 := by
  rw [sensitivityBetaPrime_eq, sensitivityL_eq, sensitivityBeta_eq, sensitivityBetaDoublePrime_eq]
  norm_num [paramsM1, basicReproductionNumber_def, reproductionTermA_def,
    CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def]

/-- **Model FM1 positive sensitivity ranking**: in calibrated Model FM1, the asymptomatic
transmission rate $\beta''$ has the largest positive sensitivity index
($\mathcal{S}_{\beta''}^{\mathcal{R}_0} > \mathcal{S}_\beta^{\mathcal{R}_0} >
\mathcal{S}_l^{\mathcal{R}_0} > \mathcal{S}_{\beta'}^{\mathcal{R}_0} = 0$). -/
theorem sensitivity_positive_ranking_paramsFM1 :
    sensitivityBetaPrime paramsFM1 = 0 ∧ 0 < sensitivityL paramsFM1 ∧
      sensitivityL paramsFM1 < sensitivityBeta paramsFM1 ∧
      sensitivityBeta paramsFM1 < sensitivityBetaDoublePrime paramsFM1 := by
  rw [sensitivityBetaPrime_eq, sensitivityL_eq, sensitivityBeta_eq, sensitivityBetaDoublePrime_eq]
  norm_num [paramsFM1, basicReproductionNumber_def, reproductionTermA_def,
    CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def]

/-- **Model M2 positive sensitivity ranking**: in calibrated Model M2 (lacking asymptomatic
individuals), the symptomatic transmission rate $\beta$ has the largest positive sensitivity index
($\mathcal{S}_\beta^{\mathcal{R}_0} > \mathcal{S}_{\beta'}^{\mathcal{R}_0} >
\mathcal{S}_l^{\mathcal{R}_0} > \mathcal{S}_{\beta''}^{\mathcal{R}_0} = 0$). -/
theorem sensitivity_positive_ranking_paramsM2 :
    sensitivityBetaDoublePrime paramsM2 = 0 ∧ 0 < sensitivityL paramsM2 ∧
      sensitivityL paramsM2 < sensitivityBetaPrime paramsM2 ∧
      sensitivityBetaPrime paramsM2 < sensitivityBeta paramsM2 := by
  rw [sensitivityBetaDoublePrime_eq, sensitivityL_eq, sensitivityBetaPrime_eq, sensitivityBeta_eq]
  norm_num [paramsM2, basicReproductionNumber_def, reproductionTermA_def,
    CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def]

/-- **Model FM2 positive sensitivity ranking**: in calibrated Model FM2 (lacking asymptomatic
individuals), the symptomatic transmission rate $\beta$ has the largest positive sensitivity index
($\mathcal{S}_\beta^{\mathcal{R}_0} > \mathcal{S}_{\beta'}^{\mathcal{R}_0} >
\mathcal{S}_l^{\mathcal{R}_0} > \mathcal{S}_{\beta''}^{\mathcal{R}_0} = 0$). -/
theorem sensitivity_positive_ranking_paramsFM2 :
    sensitivityBetaDoublePrime paramsFM2 = 0 ∧ 0 < sensitivityL paramsFM2 ∧
      sensitivityL paramsFM2 < sensitivityBetaPrime paramsFM2 ∧
      sensitivityBetaPrime paramsFM2 < sensitivityBeta paramsFM2 := by
  rw [sensitivityBetaDoublePrime_eq, sensitivityL_eq, sensitivityBetaPrime_eq, sensitivityBeta_eq]
  norm_num [paramsFM2, basicReproductionNumber_def, reproductionTermA_def,
    CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def]

/-- **Model M3 positive sensitivity ranking**: in calibrated integer-order Model M3, the
asymptomatic transmission rate $\beta''$ has the largest positive sensitivity index
($\mathcal{S}_{\beta''}^{\mathcal{R}_0} > \mathcal{S}_\beta^{\mathcal{R}_0} >
\mathcal{S}_{\beta'}^{\mathcal{R}_0} > \mathcal{S}_l^{\mathcal{R}_0} > 0$). -/
theorem sensitivity_positive_ranking_paramsM3 :
    0 < sensitivityL paramsM3 ∧ sensitivityL paramsM3 < sensitivityBetaPrime paramsM3 ∧
      sensitivityBetaPrime paramsM3 < sensitivityBeta paramsM3 ∧
      sensitivityBeta paramsM3 < sensitivityBetaDoublePrime paramsM3 := by
  rw [sensitivityL_eq, sensitivityBetaPrime_eq, sensitivityBeta_eq, sensitivityBetaDoublePrime_eq]
  norm_num [paramsM3, basicReproductionNumber_def, reproductionTermA_def,
    CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def]

/-- **Model FM3 positive sensitivity ranking**: in calibrated fractional-order Model FM3, the
asymptomatic transmission rate $\beta''$ has the largest positive sensitivity index
($\mathcal{S}_{\beta''}^{\mathcal{R}_0} > \mathcal{S}_{\beta'}^{\mathcal{R}_0} >
\mathcal{S}_\beta^{\mathcal{R}_0} > \mathcal{S}_l^{\mathcal{R}_0} > 0$). -/
theorem sensitivity_positive_ranking_paramsFM3 :
    0 < sensitivityL paramsFM3 ∧ sensitivityL paramsFM3 < sensitivityBeta paramsFM3 ∧
      sensitivityBeta paramsFM3 < sensitivityBetaPrime paramsFM3 ∧
      sensitivityBetaPrime paramsFM3 < sensitivityBetaDoublePrime paramsFM3 := by
  rw [sensitivityL_eq, sensitivityBeta_eq, sensitivityBetaPrime_eq, sensitivityBetaDoublePrime_eq]
  norm_num [paramsFM3, basicReproductionNumber_def, reproductionTermA_def,
    CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def]

/-- **Model M1 negative sensitivity ranking**: in calibrated Model M1, $\rho_1$ is the most
influential parameter reducing $\mathcal{R}_0$ ($\mathcal{S}_{\rho_1}^{\mathcal{R}_0} < -2 < -1$),
strictly more negative than every other parameter sensitivity index. -/
theorem sensitivity_negative_ranking_paramsM1 :
    sensitivityRho1 paramsM1 < -2 ∧ sensitivityRho1 paramsM1 < sensitivityDeltaA paramsM1 ∧
      sensitivityDeltaA paramsM1 < sensitivityGammaA paramsM1 ∧
      sensitivityGammaA paramsM1 < sensitivityGammaI paramsM1 ∧
      sensitivityGammaI paramsM1 < sensitivityGammaR paramsM1 ∧
      sensitivityGammaR paramsM1 < sensitivityDeltaI paramsM1 ∧
      sensitivityDeltaI paramsM1 < sensitivityDeltaH paramsM1 ∧
      sensitivityDeltaH paramsM1 < 0 := by
  have hI : paramsM1.varpiI ≠ 0 := by norm_num [paramsM1, CovidParams.varpiI_def]
  have hP : paramsM1.varpiP ≠ 0 := by norm_num [paramsM1, CovidParams.varpiP_def]
  have hH : paramsM1.varpiH ≠ 0 := by norm_num [paramsM1, CovidParams.varpiH_def]
  have hδa : paramsM1.δa ≠ 0 := by norm_num [paramsM1]
  rw [sensitivityRho1_eq, sensitivityDeltaA_eq paramsM1 hδa, sensitivityGammaA_eq paramsM1 hI hP,
    sensitivityGammaI_eq paramsM1 hI hP, sensitivityGammaR_eq paramsM1 hH,
    sensitivityDeltaI_eq paramsM1 hI, sensitivityDeltaH_eq paramsM1 hH]
  norm_num [paramsM1, basicReproductionNumber_def, reproductionTermI_def, reproductionTermP_def,
    reproductionTermA_def, CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def]

/-- **Model FM1 negative sensitivity ranking**: in calibrated Model FM1, $\rho_1$ is the most
influential parameter reducing $\mathcal{R}_0$ ($\mathcal{S}_{\rho_1}^{\mathcal{R}_0} < -1$),
strictly more negative than every other parameter sensitivity index. -/
theorem sensitivity_negative_ranking_paramsFM1 :
    sensitivityRho1 paramsFM1 < -1 ∧ sensitivityRho1 paramsFM1 < sensitivityDeltaA paramsFM1 ∧
      sensitivityDeltaA paramsFM1 < sensitivityGammaA paramsFM1 ∧
      sensitivityGammaA paramsFM1 < sensitivityGammaI paramsFM1 ∧
      sensitivityGammaI paramsFM1 < sensitivityGammaR paramsFM1 ∧
      sensitivityGammaR paramsFM1 < sensitivityDeltaI paramsFM1 ∧
      sensitivityDeltaI paramsFM1 < sensitivityDeltaH paramsFM1 ∧
      sensitivityDeltaH paramsFM1 < 0 := by
  have hI : paramsFM1.varpiI ≠ 0 := by norm_num [paramsFM1, CovidParams.varpiI_def]
  have hP : paramsFM1.varpiP ≠ 0 := by norm_num [paramsFM1, CovidParams.varpiP_def]
  have hH : paramsFM1.varpiH ≠ 0 := by norm_num [paramsFM1, CovidParams.varpiH_def]
  have hδa : paramsFM1.δa ≠ 0 := by norm_num [paramsFM1]
  rw [sensitivityRho1_eq, sensitivityDeltaA_eq paramsFM1 hδa, sensitivityGammaA_eq paramsFM1 hI hP,
    sensitivityGammaI_eq paramsFM1 hI hP, sensitivityGammaR_eq paramsFM1 hH,
    sensitivityDeltaI_eq paramsFM1 hI, sensitivityDeltaH_eq paramsFM1 hH]
  norm_num [paramsFM1, basicReproductionNumber_def, reproductionTermI_def, reproductionTermP_def,
    reproductionTermA_def, CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def]

/-- **Model M2 negative sensitivity ranking**: in calibrated Model M2, $\rho_1$ is the most
influential parameter reducing $\mathcal{R}_0$
($\mathcal{S}_{\rho_1, \mathrm{M2}}^{\mathcal{R}_0} < -1$), strictly more negative than every
other parameter sensitivity index. -/
theorem sensitivity_negative_ranking_paramsM2 :
    sensitivityRho1M2 paramsM2 < -1 ∧ sensitivityRho1M2 paramsM2 < sensitivityGammaA paramsM2 ∧
      sensitivityGammaA paramsM2 < sensitivityGammaI paramsM2 ∧
      sensitivityGammaI paramsM2 < sensitivityGammaR paramsM2 ∧
      sensitivityGammaR paramsM2 < sensitivityDeltaI paramsM2 ∧
      sensitivityDeltaI paramsM2 < sensitivityDeltaP paramsM2 ∧
      sensitivityDeltaP paramsM2 < sensitivityDeltaH paramsM2 ∧
      sensitivityDeltaH paramsM2 < 0 := by
  have hI : paramsM2.varpiI ≠ 0 := by norm_num [paramsM2, CovidParams.varpiI_def]
  have hP : paramsM2.varpiP ≠ 0 := by norm_num [paramsM2, CovidParams.varpiP_def]
  have hH : paramsM2.varpiH ≠ 0 := by norm_num [paramsM2, CovidParams.varpiH_def]
  rw [sensitivityRho1M2_eq paramsM2_isModelM2, sensitivityGammaA_eq paramsM2 hI hP,
    sensitivityGammaI_eq paramsM2 hI hP, sensitivityGammaR_eq paramsM2 hH,
    sensitivityDeltaI_eq paramsM2 hI, sensitivityDeltaP_eq paramsM2 hP,
    sensitivityDeltaH_eq paramsM2 hH]
  norm_num [paramsM2, basicReproductionNumber_def, reproductionTermI_def, reproductionTermP_def,
    CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def]

/-- **Model FM2 negative sensitivity ranking**: in calibrated Model FM2, $\rho_1$ is the most
influential parameter reducing $\mathcal{R}_0$, strictly more negative than every other parameter
sensitivity index. -/
theorem sensitivity_negative_ranking_paramsFM2 :
    sensitivityRho1M2 paramsFM2 < sensitivityGammaA paramsFM2 ∧
      sensitivityGammaA paramsFM2 < sensitivityGammaI paramsFM2 ∧
      sensitivityGammaI paramsFM2 < sensitivityGammaR paramsFM2 ∧
      sensitivityGammaR paramsFM2 < sensitivityDeltaI paramsFM2 ∧
      sensitivityDeltaI paramsFM2 < sensitivityDeltaP paramsFM2 ∧
      sensitivityDeltaP paramsFM2 < sensitivityDeltaH paramsFM2 ∧
      sensitivityDeltaH paramsFM2 < 0 := by
  have hI : paramsFM2.varpiI ≠ 0 := by norm_num [paramsFM2, CovidParams.varpiI_def]
  have hP : paramsFM2.varpiP ≠ 0 := by norm_num [paramsFM2, CovidParams.varpiP_def]
  have hH : paramsFM2.varpiH ≠ 0 := by norm_num [paramsFM2, CovidParams.varpiH_def]
  rw [sensitivityRho1M2_eq paramsFM2_isModelM2, sensitivityGammaA_eq paramsFM2 hI hP,
    sensitivityGammaI_eq paramsFM2 hI hP, sensitivityGammaR_eq paramsFM2 hH,
    sensitivityDeltaI_eq paramsFM2 hI, sensitivityDeltaP_eq paramsFM2 hP,
    sensitivityDeltaH_eq paramsFM2 hH]
  norm_num [paramsFM2, basicReproductionNumber_def, reproductionTermI_def, reproductionTermP_def,
    CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def]

/-- **Model M3 negative sensitivity ranking**: in calibrated integer-order Model M3, $\rho_1$ is the
most influential parameter reducing $\mathcal{R}_0$
($\mathcal{S}_{\rho_1}^{\mathcal{R}_0} < -2 < -1$), strictly more negative than every other
parameter sensitivity index. -/
theorem sensitivity_negative_ranking_paramsM3 :
    sensitivityRho1 paramsM3 < -2 ∧ sensitivityRho1 paramsM3 < sensitivityDeltaA paramsM3 ∧
      sensitivityDeltaA paramsM3 < sensitivityRho2 paramsM3 ∧
      sensitivityRho2 paramsM3 < sensitivityGammaA paramsM3 ∧
      sensitivityGammaA paramsM3 < sensitivityGammaI paramsM3 ∧
      sensitivityGammaI paramsM3 < sensitivityGammaR paramsM3 ∧
      sensitivityGammaR paramsM3 < sensitivityDeltaI paramsM3 ∧
      sensitivityDeltaI paramsM3 < sensitivityDeltaP paramsM3 ∧
      sensitivityDeltaP paramsM3 < sensitivityDeltaH paramsM3 ∧
      sensitivityDeltaH paramsM3 < 0 := by
  have hI := paramsM3_isValid.varpiI_pos.ne'; have hP := paramsM3_isValid.varpiP_pos.ne'
  have hH := paramsM3_isValid.varpiH_pos.ne'; have hδa := paramsM3_isValid.δa_pos.ne'
  rw [sensitivityRho1_eq, sensitivityDeltaA_eq paramsM3 hδa, sensitivityRho2_eq,
    sensitivityGammaA_eq paramsM3 hI hP, sensitivityGammaI_eq paramsM3 hI hP,
    sensitivityGammaR_eq paramsM3 hH, sensitivityDeltaI_eq paramsM3 hI,
    sensitivityDeltaP_eq paramsM3 hP, sensitivityDeltaH_eq paramsM3 hH]
  norm_num [paramsM3, basicReproductionNumber_def, reproductionTermI_def, reproductionTermP_def,
    reproductionTermA_def, CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def]

/-- **Model FM3 negative sensitivity ranking**: in calibrated fractional-order Model FM3, $\rho_1$
is the most influential parameter reducing $\mathcal{R}_0$
($\mathcal{S}_{\rho_1}^{\mathcal{R}_0} < -1$), strictly more negative than every other parameter
sensitivity index. -/
theorem sensitivity_negative_ranking_paramsFM3 :
    sensitivityRho1 paramsFM3 < -1 ∧ sensitivityRho1 paramsFM3 < sensitivityDeltaA paramsFM3 ∧
      sensitivityDeltaA paramsFM3 < sensitivityRho2 paramsFM3 ∧
      sensitivityRho2 paramsFM3 < sensitivityGammaA paramsFM3 ∧
      sensitivityGammaA paramsFM3 < sensitivityGammaI paramsFM3 ∧
      sensitivityGammaI paramsFM3 < sensitivityGammaR paramsFM3 ∧
      sensitivityGammaR paramsFM3 < sensitivityDeltaI paramsFM3 ∧
      sensitivityDeltaI paramsFM3 < sensitivityDeltaP paramsFM3 ∧
      sensitivityDeltaP paramsFM3 < sensitivityDeltaH paramsFM3 ∧
      sensitivityDeltaH paramsFM3 < 0 := by
  have hI := paramsFM3_isValid.varpiI_pos.ne'; have hP := paramsFM3_isValid.varpiP_pos.ne'
  have hH := paramsFM3_isValid.varpiH_pos.ne'; have hδa := paramsFM3_isValid.δa_pos.ne'
  rw [sensitivityRho1_eq, sensitivityDeltaA_eq paramsFM3 hδa, sensitivityRho2_eq,
    sensitivityGammaA_eq paramsFM3 hI hP, sensitivityGammaI_eq paramsFM3 hI hP,
    sensitivityGammaR_eq paramsFM3 hH, sensitivityDeltaI_eq paramsFM3 hI,
    sensitivityDeltaP_eq paramsFM3 hP, sensitivityDeltaH_eq paramsFM3 hH]
  norm_num [paramsFM3, basicReproductionNumber_def, reproductionTermI_def, reproductionTermP_def,
    reproductionTermA_def, CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def]

/-- **Erratum 5 (Table 3, lines 1114 & 1124)**: because $\mathcal{R}_0$
depends on $\beta''$ and $\delta_a$ solely through their ratio $\beta'' / \delta_a$, the exact
identity $\mathcal{S}_{\beta''}^{\mathcal{R}_0} + \mathcal{S}_{\delta_a}^{\mathcal{R}_0} = 0$
holds for every model with $\delta_a \ne 0$. Consequently, on the calibrated parameters of Table 2,
$\mathcal{S}_{\delta_a}^{\mathcal{R}_0}$ equals $-\mathcal{S}_{\beta''}^{\mathcal{R}_0}$
($\approx -0.9559, -0.9678, -0.8948, -0.6103$ for M1, FM1, M3, FM3), contradicting the printed
Table 3 entries $-0.3415, -0.3674, -0.4403, -0.4096$ by more than $0.20$ in every case and
inverting the Table 3 ordering between $\delta_a$ and $\rho_2$ in M3 and FM3. -/
theorem errata_table3_deltaA_contradicts_exact_identity :
    (∀ p : CovidParams, p.δa ≠ 0 →
      sensitivityBetaDoublePrime p + sensitivityDeltaA p = 0) ∧
      |sensitivityDeltaA paramsM1 - (-0.3415)| > 0.61 ∧
      |sensitivityDeltaA paramsFM1 - (-0.3674)| > 0.60 ∧
      |sensitivityDeltaA paramsM3 - (-0.4403)| > 0.45 ∧
      |sensitivityDeltaA paramsFM3 - (-0.4096)| > 0.20 ∧
      sensitivityDeltaA paramsM3 < sensitivityRho2 paramsM3 ∧
      sensitivityDeltaA paramsFM3 < sensitivityRho2 paramsFM3 := by
  have hId : ∀ p : CovidParams, p.δa ≠ 0 →
      sensitivityBetaDoublePrime p + sensitivityDeltaA p = 0 := fun p hδa ↦
    sensitivityBetaDoublePrime_add_deltaA p hδa
  have hδaM1 : paramsM1.δa ≠ 0 := by norm_num [paramsM1]
  have hδaFM1 : paramsFM1.δa ≠ 0 := by norm_num [paramsFM1]
  have hδaM3 : paramsM3.δa ≠ 0 := paramsM3_isValid.δa_pos.ne'
  have hδaFM3 : paramsFM3.δa ≠ 0 := paramsFM3_isValid.δa_pos.ne'
  refine ⟨hId, ?_, ?_, ?_, ?_,
    sensitivity_negative_ranking_paramsM3.2.2.1,
    sensitivity_negative_ranking_paramsFM3.2.2.1⟩ <;>
  · rw [sensitivityDeltaA_eq _ (by assumption)]
    norm_num [paramsM1, paramsFM1, paramsM3, paramsFM3, basicReproductionNumber_def,
      reproductionTermI_def, reproductionTermP_def, reproductionTermA_def,
      CovidParams.varpiH_def, CovidParams.varpiI_def, CovidParams.varpiP_def]

/-- **Erratum 5 (Table 3, lines 1114 & 1124 — direct printed-row
sum-rule violation)**: for every model with $\delta_a \ne 0$, the exact sensitivity sum rule
$\mathcal{S}_{\beta''}^{\mathcal{R}_0} + \mathcal{S}_{\delta_a}^{\mathcal{R}_0} = 0$ holds,
whereas the printed Table 3 pairs $(\mathcal{S}_{\beta''}^{\mathcal{R}_0},
\mathcal{S}_{\delta_a}^{\mathcal{R}_0})$ in M1 `(0.9565, -0.3415)`, FM1 `(0.9676, -0.3674)`,
M3 `(0.8944, -0.4403)`, and FM3 `(0.6102, -0.4096)` each violate $|s_{\beta''} + s_{\delta_a}| = 0$
by more than $0.20$ (with sums $0.6150, 0.6002, 0.4541, 0.2006$). -/
theorem errata_table3_printed_row_deltaA_violates_sum_rule :
    (∀ p : CovidParams, p.δa ≠ 0 →
      sensitivityBetaDoublePrime p + sensitivityDeltaA p = 0) ∧
      |(0.9565 : ℝ) + (-0.3415)| > 0.20 ∧
      |(0.9676 : ℝ) + (-0.3674)| > 0.20 ∧
      |(0.8944 : ℝ) + (-0.4403)| > 0.20 ∧
      |(0.6102 : ℝ) + (-0.4096)| > 0.20 := by
  refine ⟨fun p hδa ↦ sensitivityBetaDoublePrime_add_deltaA p hδa, ?_, ?_, ?_, ?_⟩ <;>
    norm_num

end Papers.arxiv_2501_03428
