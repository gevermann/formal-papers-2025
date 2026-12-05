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

public import PaperLib.Analysis.IntegralEquation.Volterra.FractionalPositivity
public import PaperLib.LinearAlgebra.Matrix.NextGeneration
public import Papers.arxiv_2501_03428.Defs
public import Papers.arxiv_2501_03428.FractionalPreliminaries

import PaperLib.LinearAlgebra.Matrix.HMatrixSplitting
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Existence, Positivity, and Next-Generation Reproduction Number $\mathcal{R}_0$

This module formalizes Theorems 4.1 and 4.2 and Remark 1 of Section 4 of
Khalighi, Lahti, Ndaïrou, Rashkov, and Torres, *Fractional modelling of COVID-19 transmission
incorporating asymptomatic and super-spreader individuals* (`arXiv:2501.03428v1`):

1. **Theorem 4.1 (`\label{theo:uniq}`, lines 424–495) — Existence, Uniqueness, Positivity, and
   Feasible-Region Bounds**: linear growth on $\Omega$, commensurate fractional total-population
   conservation, integer-order ($\alpha = 1$) global existence/uniqueness/invariance in $\Omega$,
   quadratic growth counterexample on unrestricted $\mathbb{R}^8$, both Picard and genuine
   Volterra-solution exit counterexamples for incommensurate orders $0 < \alpha_E < \alpha_S$, and
   nonnegativity and strict positivity preservation on $\mathbb{R}_+^8$ for all incommensurate
   fractional orders $\alpha_i \in (0, 1]$.
2. **Theorem 4.2 (`\label{ro}`, lines 503–536) & Remark 1 (lines 538–547) — Basic Reproduction
   Number $\mathcal{R}_0$ and Next-Generation Matrix**: $F$, $V$, $V^{-1}$, $K = F V^{-1}$,
   canonical `PaperLib.LinearAlgebra.Matrix.NextGeneration` wiring (`IsEntrywiseNonneg`,
   `IsNonsingularMMatrix`, `Matrix.nextGenerationNumber`, complex Perron root / spectral radius
   $\rho(F V^{-1}) = \mathcal{R}_0$, infected-block Jacobian identity at $DFE$, and Hurwitz
   stability equivalence $(F - V).\mathrm{IsHurwitzStable} \leftrightarrow \mathcal{R}_0 < 1$).

## Main declarations

- `norm_covidVectorField_le_on_feasibleRegion`,
  `norm_covidVectorField_lt_add_mul_norm_on_feasibleRegion`,
  `totalPopulation_eq_of_commensurate_volterra`, `existsUnique_ode_solution_mem_feasibleRegion`,
  `errata_theorem4_1_no_global_linear_growth_on_univ`,
  `errata_theorem4_1_incommensurate_picard_sum_exceeds_N`,
  `errata_theorem4_1_incommensurate_sum_exceeds_N`,
  `errata_theorem4_1_exists_incommensurate_volterra_exits_feasibleRegion`,
  `lipschitzOnWith_covidVectorField_symmBox`, `eqOn_covid_volterra_solutionOn`,
  `existsUnique_global_covid_volterra_solution`, `covid_volterraOn_mem_nonnegOrthant`,
  `covid_volterra_mem_nonnegOrthant`, `covid_volterraOn_pos_of_pos_init`,
  `covid_volterra_pos_of_pos_init`, `aprioriCovidVolterraBound`,
  `norm_le_aprioriCovidVolterraBound`,
  `existsUnique_commensurate_covid_volterra_mem_feasibleRegion`,
  `theorem4_1_standing_hypotheses_nonvacuous`, `theorem4_1_not_feasibleRegion_invariant`.
- `reproductionTermI`, `reproductionTermP`, `reproductionTermA`, `basicReproductionNumber`,
  `basicReproductionNumber_gt_without_asymptomatic`, `nextGenF`, `nextGenV`, `nextGenVInv`,
  `nextGenMatrix`, `det_nextGenV`, `nextGenV_isNonsingularMMatrix`,
  `nextGenerationNumber_eq_basicReproductionNumber`,
  `perronRoot_nextGenMatrix_eq_basicReproductionNumber`,
  `infectedBlock_matrixA1_add_matrixA2_eq_nextGenF_sub_nextGenV`,
  `isHurwitzStable_nextGenF_sub_nextGenV_iff`, `isEigenvalue_nextGenMatrix_iff`,
  `spectralRadius_nextGenMatrix_eq_basicReproductionNumber`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric PaperLib.MeasureTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2501_03428

private lemma forall_fin5 {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (i : Fin 5) : P i := by
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4

private lemma forall_fin8_mr {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (i : Fin 8) : P i := by
  fin_cases i <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7

/-! ### Section 4: Theorem 4.1 — Growth Bounds, Invariance, and Incommensurate Exit -/

/-- **Linear growth bound on the feasible region $\Omega$**: for every
$X \in \mathrm{feasibleRegion}\,p.N$ with $p.N > 0$,
$\|F(X)\| \le \|A_1 X\| + \|A_2 X\|$. -/
theorem norm_covidVectorField_le_on_feasibleRegion (p : CovidParams) (hN : 0 < p.N)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ feasibleRegion p.N) :
    ‖covidVectorField p X‖ ≤ ‖linMapA1 p X‖ + ‖linMapA2 p X‖ := by
  rw [covidVectorField_eq_matrixA1_add_matrixA2 p hN.ne' X]
  have h1 : ‖(stateS X / p.N) • linMapA1 p X‖ ≤ ‖linMapA1 p X‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (abs_stateS_div_le_one_of_mem_feasibleRegion hN hX)
  exact (norm_add_le _ _).trans (add_le_add h1 le_rfl)

/-- For every $X \in \mathrm{feasibleRegion}\,p.N$ ($p.N > 0$) and every $\varepsilon > 0$,
$\|F(X)\| < \varepsilon + (\|A_1\| + \|A_2\|)\|X\|$. -/
theorem norm_covidVectorField_lt_add_mul_norm_on_feasibleRegion (p : CovidParams) (hN : 0 < p.N)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ feasibleRegion p.N) {ε : ℝ} (hε : 0 < ε) :
    ‖covidVectorField p X‖ < ε + (‖linMapA1 p‖ + ‖linMapA2 p‖) * ‖X‖ := by
  have h1 := norm_covidVectorField_le_on_feasibleRegion p hN hX
  have h2 : ‖linMapA1 p X‖ + ‖linMapA2 p X‖ ≤ (‖linMapA1 p‖ + ‖linMapA2 p‖) * ‖X‖ := by
    rw [add_mul]; exact add_le_add ((linMapA1 p).le_opNorm X) ((linMapA2 p).le_opNorm X)
  linarith

private lemma riemannLiouvilleIntegrable_finset_sum {ι : Type*} (s : Finset ι)
    {α a x : ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, RiemannLiouvilleIntegrable α a (f i) x) :
    RiemannLiouvilleIntegrable α a (fun t ↦ ∑ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact riemannLiouvilleIntegrable_zero α a x
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma riemannLiouvilleIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {α a x : ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, RiemannLiouvilleIntegrable α a (f i) x) :
    riemannLiouvilleIntegral α a (fun t ↦ ∑ i ∈ s, f i t) x =
      ∑ i ∈ s, riemannLiouvilleIntegral α a (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact riemannLiouvilleIntegral_zero α a x
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    rw [← ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    exact riemannLiouvilleIntegral_add (hf j (Finset.mem_insert_self j s))
      (riemannLiouvilleIntegrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Commensurate fractional total-population conservation**: if a continuous trajectory
$X : \mathbb{R} \to \mathbb{R}^8$ on $[0, T]$ satisfies the commensurate Volterra integral equation
$X_i(t) = X_i(0) + (I_{0^+}^\alpha (s \mapsto F_i(X(s))))(t)$ of order $\alpha > 0$ for all eight
compartments, then $\sum_{i=1}^8 X_i(t) = \sum_{i=1}^8 X_i(0)$ for all $t \in [0, T]$. -/
theorem totalPopulation_eq_of_commensurate_volterra (p : CovidParams) {α T t : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 8)} (hα : 0 < α) (ht : t ∈ Icc 0 T)
    (hX_cont : ContinuousOn X (Icc 0 T))
    (hsol : ∀ i : Fin 8,
      X t i = X 0 i + riemannLiouvilleIntegral α 0 (fun s ↦ covidVectorField p (X s) i) t) :
    totalPopulation (X t) = totalPopulation (X 0) := by
  have hint (i : Fin 8) :
      RiemannLiouvilleIntegrable α 0 (fun s ↦ covidVectorField p (X s) i) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα
      ((((EuclideanSpace.proj i).continuous.comp
        (contDiff_covidVectorField p (n := ⊤)).continuous).comp_continuousOn hX_cont).mono
          (Icc_subset_Icc_right ht.2))
  simp only [totalPopulation_def, hsol, Finset.sum_add_distrib,
    ← riemannLiouvilleIntegral_finset_sum Finset.univ (fun i _ ↦ hint i),
    sum_covidVectorField_eq_zero]
  change ∑ i : Fin 8, X 0 i + riemannLiouvilleIntegral α 0 (0 : ℝ → ℝ) t = ∑ i : Fin 8, X 0 i
  rw [riemannLiouvilleIntegral_zero, add_zero]

/-- **Integer-order ($\alpha = 1$, Model M3) global existence, uniqueness, and forward invariance of
$\Omega$**: for any nonnegative parameters $p$, horizon $T \ge 0$, and initial state
$X_0 \in \mathrm{feasibleRegion}\,p.N$, there exists a unique continuous trajectory on $[0, T]$
solving $X'(t) = \mathrm{covidVectorField}\,p\,(X(t))$ with $X(0) = X_0$ that remains in
$\mathrm{feasibleRegion}\,p.N$ for all $t \in [0, T]$. -/
theorem existsUnique_ode_solution_mem_feasibleRegion {p : CovidParams} (hp : p.IsNonneg)
    {T : ℝ} (hT : 0 ≤ T) {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : X₀ ∈ feasibleRegion p.N) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 8),
      ContinuousOn X (Icc 0 T) ∧ X 0 = X₀ ∧
      (∀ t ∈ Icc 0 T, X t ∈ feasibleRegion p.N) ∧
      (∀ t ∈ Icc 0 T, totalPopulation (X t) = totalPopulation X₀) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt X (covidVectorField p (X t)) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt X (covidVectorField p (X t)) t) ∧
      ∀ Y : ℝ → EuclideanSpace ℝ (Fin 8), ContinuousOn Y (Icc 0 T) → Y 0 = X₀ →
        (∀ t ∈ Ioo 0 T, Y t ∈ ODE.boxCube (Fin 8) 0 (totalPopulation X₀)) →
        (∀ t ∈ Ioo 0 T, HasDerivAt Y (covidVectorField p (Y t)) t) → EqOn Y X (Icc 0 T) := by
  let N₀ := totalPopulation X₀
  have hN₀_nn : 0 ≤ N₀ := Finset.sum_nonneg fun i _ ↦ hX₀.1 i
  have hX₀_simp : X₀ ∈ ODE.massSimplex (Fin 8) N₀ := ⟨hX₀.1, rfl⟩
  have hL := lipschitzOnWith_covidVectorField_boxCube p hp.N_pos hN₀_nn
  obtain ⟨X, hX_cont, hX_0, hX_simp, hX_dIcc, hX_dIoo, hX_uniq⟩ :=
    ODE.existsUnique_simplex_sol_on_Icc (v := fun _ ↦ covidVectorField p) hT hN₀_nn hX₀_simp
      (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ hL)
      (fun _ _ x _ ↦ sum_covidVectorField_eq_zero p x)
      (fun _ _ x hx i hxi ↦ covidVectorField_inward_on_nonnegOrthant hp (fun j ↦ (hx j).1) i hxi)
  refine ⟨X, hX_cont, hX_0, fun t ht ↦ ⟨(hX_simp t ht).1, (hX_simp t ht).2.trans_le hX₀.2⟩,
    fun t ht ↦ (hX_simp t ht).2, hX_dIcc, hX_dIoo, hX_uniq⟩

/-- For any valid parameter tuple $p$, the polynomial vector field `covidVectorField p` is
quadratic on unrestricted $\mathbb{R}^8$ and does not satisfy any global linear growth bound
$\|F(X)\| \le C_1 + C_2 \|X\|$ for all $X \in \mathbb{R}^8$. -/
theorem errata_theorem4_1_no_global_linear_growth_on_univ (p : CovidParams) (hp : p.IsValid) :
    ¬ ∃ C₁ C₂ : ℝ, ∀ X : EuclideanSpace ℝ (Fin 8),
      ‖covidVectorField p X‖ ≤ C₁ + C₂ * ‖X‖ := by
  rintro ⟨C₁, C₂, hbound⟩
  let c : ℝ := p.β / p.N; have hc : 0 < c := div_pos hp.β_pos hp.N_pos
  let r : ℝ := max 1 ((|C₁| + 2 * |C₂| + 1) / c)
  have hr1 : 1 ≤ r := le_max_left _ _; have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hr_c : |C₁| + 2 * |C₂| + 1 ≤ r * c := (div_le_iff₀ hc).mp (le_max_right _ _)
  let X : EuclideanSpace ℝ (Fin 8) :=
    WithLp.toLp 2 fun i : Fin 8 ↦ if i = 0 then r else if i = 2 then r else 0
  have hX_norm : ‖X‖ ≤ 2 * r := by
    rw [← sq_le_sq₀ (norm_nonneg X) (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_eight]
    simp only [X, Fin.isValue, Fin.reduceEq, ↓reduceIte]; nlinarith
  have hF0 : c * r ^ 2 ≤ ‖covidVectorField p X‖ := by
    have hcoord := PiLp.norm_apply_le (covidVectorField p X) 0
    have hieval : covidVectorField p X 0 = -(c * r ^ 2) := by
      simp only [covidVectorField_apply_zero, stateS_def, stateI_def, stateP_def, stateA_def,
        stateH_def, X, Fin.isValue, Fin.reduceEq, ↓reduceIte, c]; ring
    rw [hieval, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)] at hcoord; exact hcoord
  have hlin : C₁ + C₂ * ‖X‖ ≤ |C₁| * r + 2 * |C₂| * r := by
    have h1 : C₁ ≤ |C₁| * r := (le_abs_self C₁).trans (le_mul_of_one_le_right (abs_nonneg C₁) hr1)
    have h2 : C₂ * ‖X‖ ≤ |C₂| * (2 * r) := (le_abs_self _).trans <| by
      rw [abs_mul, abs_of_nonneg (norm_nonneg X)]
      exact mul_le_mul_of_nonneg_left hX_norm (abs_nonneg C₂)
    linarith
  have h1 : (|C₁| + 2 * |C₂| + 1) * r ≤ c * r ^ 2 := by
    calc (|C₁| + 2 * |C₂| + 1) * r ≤ (r * c) * r := mul_le_mul_of_nonneg_right hr_c hr_pos.le
      _ = c * r ^ 2 := by ring
  nlinarith [hbound X]

/-- First Picard iterate for the incommensurate Caputo Volterra system with fractional orders
$\alpha : \mathrm{Fin}\,8 \to \mathbb{R}$ starting at $X_0$. -/
noncomputable def incommensuratePicardIterate1 (p : CovidParams) (α : Fin 8 → ℝ)
    (X₀ : EuclideanSpace ℝ (Fin 8)) (t : ℝ) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun i : Fin 8 ↦
    X₀ i + riemannLiouvilleIntegral (α i) 0 (fun _ ↦ covidVectorField p X₀ i) t

private lemma rpow_div_gamma_lt_of_lt {αE αS K t : ℝ} (hαE : 0 < αE) (hαES : αE < αS)
    (hK : 1 ≤ K) (ht_pos : 0 < t)
    (ht_lt : t < (Real.Gamma (αS + 1) / (K * Real.Gamma (αE + 1))) ^ ((αS - αE)⁻¹)) :
    K * (t ^ αS / Real.Gamma (αS + 1)) < t ^ αE / Real.Gamma (αE + 1) := by
  have hG_E : 0 < Real.Gamma (αE + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG_S : 0 < Real.Gamma (αS + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hdiff_pos : 0 < αS - αE := sub_pos.mpr hαES; have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hrpow_lt : t ^ (αS - αE) < Real.Gamma (αS + 1) / (K * Real.Gamma (αE + 1)) := by
    calc t ^ (αS - αE)
        < ((Real.Gamma (αS + 1) / (K * Real.Gamma (αE + 1))) ^ ((αS - αE)⁻¹)) ^ (αS - αE) :=
          Real.rpow_lt_rpow ht_pos.le ht_lt hdiff_pos
      _ = Real.Gamma (αS + 1) / (K * Real.Gamma (αE + 1)) := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hdiff_pos.ne', Real.rpow_one]
  have h1 : t ^ αS = t ^ αE * t ^ (αS - αE) := by rw [← Real.rpow_add ht_pos, add_sub_cancel]
  have htE_pos : 0 < t ^ αE := Real.rpow_pos_of_pos ht_pos αE
  rw [h1, mul_div_assoc', div_lt_iff₀ hG_S]
  calc K * (t ^ αE * t ^ (αS - αE))
      < K * (t ^ αE * (Real.Gamma (αS + 1) / (K * Real.Gamma (αE + 1)))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hrpow_lt htE_pos) hK_pos
    _ = t ^ αE / Real.Gamma (αE + 1) * Real.Gamma (αS + 1) := by field_simp [hK_pos.ne', hG_E.ne']

/-- For any parameters $p$, initial state $X_0$ with $\sum_{i=1}^8 (X_0)_i = p.N$ and
$\mathrm{forceOfInfection}\,p\,X_0 > p.\kappa \cdot E_0$, and incommensurate orders
$\alpha_1 = \alpha_E$, $\alpha_i = \alpha_S$ ($i \ne 1$) with $0 < \alpha_E < \alpha_S$, there
exists $\delta > 0$ such that for all $t \in (0, \delta)$, the first Picard iterate exits
`feasibleRegion p.N` with $\mathrm{totalPopulation}\,(X^{(1)}(t)) > p.N$. -/
theorem errata_theorem4_1_incommensurate_picard_sum_exceeds_N (p : CovidParams)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hsum₀ : totalPopulation X₀ = p.N)
    (hFE : p.κ * stateE X₀ < forceOfInfection p X₀)
    {αE αS : ℝ} (hαE : 0 < αE) (hαES : αE < αS) :
    let α : Fin 8 → ℝ := fun i ↦ if i = 1 then αE else αS
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      p.N < totalPopulation (incommensuratePicardIterate1 p α X₀ t) ∧
      incommensuratePicardIterate1 p α X₀ t ∉ feasibleRegion p.N := by
  intro α; have hαS : 0 < αS := hαE.trans hαES
  have hG_E : 0 < Real.Gamma (αE + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG_S : 0 < Real.Gamma (αS + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨(Real.Gamma (αS + 1) / (1 * Real.Gamma (αE + 1))) ^ ((αS - αE)⁻¹),
    Real.rpow_pos_of_pos (by positivity) _, fun t ht ↦ ?_⟩
  have hkernel_gt : t ^ αS / Real.Gamma (αS + 1) < t ^ αE / Real.Gamma (αE + 1) := by
    simpa only [one_mul] using rpow_div_gamma_lt_of_lt hαE hαES le_rfl ht.1 ht.2
  have hconst (i : Fin 8) :
      riemannLiouvilleIntegral (α i) 0 (fun _ ↦ covidVectorField p X₀ i) t =
        (t ^ (α i) / Real.Gamma (α i + 1)) * covidVectorField p X₀ i := by
    rw [riemannLiouvilleIntegral_const (by by_cases hi : i = 1 <;> simp [α, hi, hαE, hαS])
      ht.1.le, sub_zero, smul_eq_mul]
  have hzero := sum_covidVectorField_eq_zero p X₀
  rw [Fin.sum_univ_eight] at hzero; rw [totalPopulation_def, Fin.sum_univ_eight] at hsum₀
  have hsum_t : totalPopulation (incommensuratePicardIterate1 p α X₀ t) =
      p.N + (forceOfInfection p X₀ - p.κ * stateE X₀) *
        (t ^ αE / Real.Gamma (αE + 1) - t ^ αS / Real.Gamma (αS + 1)) := by
    rw [totalPopulation_def, Fin.sum_univ_eight]
    simp only [incommensuratePicardIterate1, hconst, α, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hF1 : forceOfInfection p X₀ - p.κ * stateE X₀ = covidVectorField p X₀ 1 := rfl
    have hlin : t ^ αS / Real.Gamma (αS + 1) *
        (covidVectorField p X₀ 0 + covidVectorField p X₀ 1 + covidVectorField p X₀ 2 +
          covidVectorField p X₀ 3 + covidVectorField p X₀ 4 + covidVectorField p X₀ 5 +
          covidVectorField p X₀ 6 + covidVectorField p X₀ 7) = 0 := by rw [hzero, mul_zero]
    rw [hF1, ← hsum₀]; linarith
  have hgt : p.N < totalPopulation (incommensuratePicardIterate1 p α X₀ t) := by
    rw [hsum_t]; have := mul_pos (sub_pos.mpr hFE) (sub_pos.mpr hkernel_gt); linarith
  exact ⟨hgt, fun hmem ↦ hgt.not_ge hmem.2⟩

/-- For any parameters $p$, initial state $X_0$ with $\mathrm{totalPopulation}\,X_0 = p.N$ and
$\mathrm{forceOfInfection}\,p\,X_0 > p.\kappa \cdot E_0$, incommensurate orders
$\alpha_1 = \alpha_E$, $\alpha_i = \alpha_S$ ($i \ne 1$) with $0 < \alpha_E < \alpha_S$, and any
continuous curve $X : \mathbb{R} \to \mathbb{R}^8$ on $[0, T]$ ($T > 0$) with $X(0) = X_0$ solving
the incommensurate Volterra system, there exists $t \in (0, T]$ such that
$\mathrm{totalPopulation}\,(X(t)) > p.N$ and $X(t) \notin \mathrm{feasibleRegion}\,p.N$. -/
theorem errata_theorem4_1_incommensurate_sum_exceeds_N (p : CovidParams)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hsum₀ : totalPopulation X₀ = p.N)
    (hFE : p.κ * stateE X₀ < forceOfInfection p X₀)
    {αE αS T : ℝ} (hαE : 0 < αE) (hαES : αE < αS) (hT : 0 < T)
    {X : ℝ → EuclideanSpace ℝ (Fin 8)} (hX_cont : ContinuousOn X (Icc 0 T)) (hX₀ : X 0 = X₀)
    (hsol : ∀ t ∈ Icc 0 T, ∀ i : Fin 8,
      X t i = X₀ i + riemannLiouvilleIntegral (if i = 1 then αE else αS) 0
        (fun s ↦ covidVectorField p (X s) i) t) :
    ∃ t ∈ Ioc 0 T, p.N < totalPopulation (X t) ∧ X t ∉ feasibleRegion p.N := by
  have hαS : 0 < αS := hαE.trans hαES
  let c : ℝ := covidVectorField p X₀ 1; have hc : 0 < c := sub_pos.mpr hFE
  let g : ℝ → ℝ := fun s ↦ covidVectorField p (X s) 1
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    ((EuclideanSpace.proj (1 : Fin 8)).continuous.comp
      (contDiff_covidVectorField p (n := ⊤)).continuous).comp_continuousOn hX_cont
  have hg0 : g 0 = c := by simp [g, c, hX₀]
  have hcont0 : ContinuousWithinAt g (Icc 0 T) 0 := hg_cont 0 ⟨le_rfl, hT.le⟩
  rw [ContinuousWithinAt, nhdsWithin] at hcont0
  have hnhds : Ioo (c / 2) (2 * c) ∈ 𝓝 (g 0) := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨U, hU_nhds, V, hV_sub, hUV⟩ := Filter.mem_inf_iff.mp (hcont0 hnhds)
  obtain ⟨r, hr_pos, hr_U⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hG_E : 0 < Real.Gamma (αE + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG_S : 0 < Real.Gamma (αS + 1) := Real.Gamma_pos_of_pos (by linarith)
  let B : ℝ := (Real.Gamma (αS + 1) / (4 * Real.Gamma (αE + 1))) ^ ((αS - αE)⁻¹)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  let t : ℝ := min (min T (r / 2)) (B / 2)
  have ht_pos : 0 < t := lt_min (lt_min hT (half_pos hr_pos)) (half_pos hB_pos)
  have ht_le_T : t ≤ T := (min_le_left _ _).trans (min_le_left _ _)
  have ht_lt_r : t < r :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr_pos)
  have ht_lt_B : t < B := (min_le_right _ _).trans_lt (half_lt_self hB_pos)
  have hg_bounds : ∀ s ∈ Ioo 0 t, c / 2 ≤ g s ∧ g s ≤ 2 * c := fun s hs ↦ by
    have hs_U : s ∈ U := hr_U (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans ht_lt_r)
    have hs_img : g s ∈ Ioo (c / 2) (2 * c) := by
      have : s ∈ U ∩ V := ⟨hs_U, hV_sub ⟨hs.1.le, hs.2.le.trans ht_le_T⟩⟩
      rw [← hUV] at this; exact this
    exact ⟨hs_img.1.le, hs_img.2.le⟩
  have hF_int (α : ℝ) (hα : 0 < α) (i : Fin 8) :
      RiemannLiouvilleIntegrable α 0 (fun s ↦ covidVectorField p (X s) i) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα
      ((((EuclideanSpace.proj i).continuous.comp
        (contDiff_covidVectorField p (n := ⊤)).continuous).comp_continuousOn hX_cont).mono
          (Icc_subset_Icc_right ht_le_T))
  have hsum_diff : totalPopulation (X t) - p.N =
      riemannLiouvilleIntegral αE 0 g t - riemannLiouvilleIntegral αS 0 g t := by
    rw [← hsum₀, totalPopulation_def, totalPopulation_def]; simp_rw [hsol t ⟨ht_pos.le, ht_le_T⟩]
    rw [Finset.sum_add_distrib, add_sub_cancel_left]
    have hsum_S :
        ∑ i : Fin 8, riemannLiouvilleIntegral αS 0 (fun s ↦ covidVectorField p (X s) i) t = 0 := by
      rw [← riemannLiouvilleIntegral_finset_sum Finset.univ (fun i _ ↦ hF_int αS hαS i)]
      simp only [sum_covidVectorField_eq_zero]; exact riemannLiouvilleIntegral_zero αS 0 t
    rw [Fin.sum_univ_eight] at hsum_S ⊢
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, g] at hsum_S ⊢; linarith
  have hlow : (c / 2) * (t ^ αE / Real.Gamma (αE + 1)) ≤ riemannLiouvilleIntegral αE 0 g t := by
    have h1 := riemannLiouvilleIntegral_mono_on hαE
      (ContinuousOn.riemannLiouvilleIntegrable hαE continuousOn_const)
      (hF_int αE hαE 1) (fun s hs ↦ (hg_bounds s hs).1)
    rw [riemannLiouvilleIntegral_const hαE ht_pos.le, sub_zero, smul_eq_mul, mul_comm] at h1
    exact h1
  have hhigh : riemannLiouvilleIntegral αS 0 g t ≤ (2 * c) * (t ^ αS / Real.Gamma (αS + 1)) := by
    have h1 := riemannLiouvilleIntegral_mono_on hαS (hF_int αS hαS 1)
      (ContinuousOn.riemannLiouvilleIntegrable hαS continuousOn_const)
      (fun s hs ↦ (hg_bounds s hs).2)
    rw [riemannLiouvilleIntegral_const hαS ht_pos.le, sub_zero, smul_eq_mul, mul_comm] at h1
    exact h1
  have hker := rpow_div_gamma_lt_of_lt hαE hαES (by norm_num : (1 : ℝ) ≤ 4) ht_pos ht_lt_B
  refine ⟨t, ⟨ht_pos, ht_le_T⟩, by nlinarith, fun hmem ↦ by nlinarith [hmem.2]⟩

/-- Explicit Lipschitz bound for `covidVectorField p` on the symmetric hypercube
`ODE.boxCube (Fin 8) (-R) R` for $R \ge 0$ and $p.N > 0$. -/
theorem lipschitzOnWith_covidVectorField_symmBox (p : CovidParams) (hN : 0 < p.N)
    {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith ((4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖).toNNReal
      (covidVectorField p) (ODE.boxCube (Fin 8) (-R) R) := by
  have hK_nn : 0 ≤ (4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖ := by positivity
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
  have hSX : |stateS X / p.N| ≤ R / p.N := by
    rw [stateS_def, abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right (abs_le.mpr (hX 0)) hN.le
  have hSdiff : |(stateS X - stateS Y) / p.N| ≤ ‖X - Y‖ / p.N := by
    rw [abs_div, abs_of_pos hN]
    have h0 : |stateS X - stateS Y| ≤ ‖X - Y‖ := by
      simpa only [stateS_def, PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (X - Y) 0
    exact div_le_div_of_nonneg_right h0 hN.le
  have hY_norm : ‖Y‖ ≤ 3 * R := by
    rw [← sq_le_sq₀ (norm_nonneg Y) (by positivity), EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin 8, Y i ^ 2
        ≤ ∑ _i : Fin 8, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs (Y i)]
          exact (sq_le_sq₀ (abs_nonneg _) hR).mpr (abs_le.mpr (hY i))
      _ = 8 * R ^ 2 := by simp
      _ ≤ (3 * R) ^ 2 := by nlinarith
  have h1 : ‖(stateS X / p.N) • linMapA1 p (X - Y)‖ ≤ (R / p.N) * ‖linMapA1 p‖ * ‖X - Y‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul hSX ((linMapA1 p).le_opNorm (X - Y)) (norm_nonneg _) (by positivity)
  have h2 : ‖((stateS X - stateS Y) / p.N) • linMapA1 p Y‖ ≤
      (3 * R / p.N) * ‖linMapA1 p‖ * ‖X - Y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hAY : ‖linMapA1 p Y‖ ≤ ‖linMapA1 p‖ * (3 * R) :=
      ((linMapA1 p).le_opNorm Y).trans (mul_le_mul_of_nonneg_left hY_norm (norm_nonneg _))
    calc |(stateS X - stateS Y) / p.N| * ‖linMapA1 p Y‖
        ≤ (‖X - Y‖ / p.N) * (‖linMapA1 p‖ * (3 * R)) :=
          mul_le_mul hSdiff hAY (norm_nonneg _) (by positivity)
      _ = (3 * R / p.N) * ‖linMapA1 p‖ * ‖X - Y‖ := by ring
  have h3 : ‖linMapA2 p (X - Y)‖ ≤ ‖linMapA2 p‖ * ‖X - Y‖ := (linMapA2 p).le_opNorm (X - Y)
  rw [hdecomp]
  have htri := (norm_add_le ((stateS X / p.N) • linMapA1 p (X - Y) +
      ((stateS X - stateS Y) / p.N) • linMapA1 p Y) (linMapA2 p (X - Y))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have hring :
      (R / p.N) * ‖linMapA1 p‖ * ‖X - Y‖ + (3 * R / p.N) * ‖linMapA1 p‖ * ‖X - Y‖ +
          ‖linMapA2 p‖ * ‖X - Y‖ =
        ((4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) * ‖X - Y‖ := by ring
  linarith

/-- **Unconditional non-vacuous counterexample to Theorem 4.1 for
incommensurate orders**: for any parameters $p$ with $p.N > 0$, initial state
$X_0 \in \mathrm{feasibleRegion}\,p.N$ with $\sum_i (X_0)_i = p.N$ and
$p.\kappa E_0 < \Lambda(X_0)$, and orders $0 < \alpha_E < \alpha_S$, there exist a positive horizon
$T > 0$ and a genuine unclamped continuous Volterra solution $X$ of the incommensurate COVID-19
system on $[0, T]$ starting at $X_0$ that exits `feasibleRegion p.N` at some $t \in (0, T]$ with
$\mathrm{totalPopulation}\,(X(t)) > p.N$. -/
theorem errata_theorem4_1_exists_incommensurate_volterra_exits_feasibleRegion (p : CovidParams)
    (hN : 0 < p.N) {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : X₀ ∈ feasibleRegion p.N)
    (hsum₀ : totalPopulation X₀ = p.N) (hFE : p.κ * stateE X₀ < forceOfInfection p X₀)
    {αE αS : ℝ} (hαE : 0 < αE) (hαES : αE < αS) :
    let α : Fin 8 → ℝ := fun i ↦ if i = 1 then αE else αS
    ∃ (T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 8)),
      0 < T ∧
      IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T X ∧
      ∃ t ∈ Ioc 0 T, p.N < totalPopulation (X t) ∧ X t ∉ feasibleRegion p.N := by
  intro α
  have hαS : 0 < αS := hαE.trans hαES
  have hα_pos : ∀ i : Fin 8, 0 < α i := fun i ↦ by by_cases hi : i = 1 <;> simp [α, hi, hαE, hαS]
  let R : ℝ := 2 * p.N
  have hR_le : -R ≤ R := by dsimp only [R]; linarith
  let fClamp : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8) :=
    fun Z ↦ covidVectorField p (ODE.clampCube hR_le Z)
  have hbox := lipschitzOnWith_covidVectorField_symmBox p hN (R := R) (by dsimp only [R]; linarith)
  have hfClamp_lip : LipschitzWith ((4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖).toNNReal fClamp :=
    LipschitzWith.of_dist_le_mul fun X Y ↦
      (hbox.dist_le_mul _ (ODE.clampCube_mem_boxCube hR_le X) _
        (ODE.clampCube_mem_boxCube hR_le Y)).trans <|
      mul_le_mul_of_nonneg_left (by
        simpa only [NNReal.coe_one, one_mul] using
          (ODE.lipschitzWith_one_clampCube hR_le).dist_le_mul X Y) (NNReal.coe_nonneg _)
  obtain ⟨X, hX_clamp, -⟩ := existsUnique_incommensurateVolterraSolutionOn_of_lipschitz
    (α := α) (f := fun _ ↦ fClamp) (T := 1) hα_pos zero_le_one
    (fun _ ↦ continuousOn_const) (fun _ _ ↦ hfClamp_lip) X₀
  have hX0_eq : X 0 = X₀ := by
    rw [hX_clamp.2 0 ⟨le_rfl, zero_le_one⟩, incommensurateVolterraOp_zero_time]
  have hcont0 : ContinuousWithinAt X (Icc 0 1) 0 := hX_clamp.1 0 ⟨le_rfl, zero_le_one⟩
  rw [ContinuousWithinAt, nhdsWithin, hX0_eq] at hcont0
  obtain ⟨U, hU_nhds, V, hV_sub, hUV⟩ := Filter.mem_inf_iff.mp (hcont0 (Metric.ball_mem_nhds X₀ hN))
  obtain ⟨r, hr_pos, hr_U⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let T : ℝ := min 1 (r / 2)
  have hT_pos : 0 < T := lt_min zero_lt_one (half_pos hr_pos)
  have hT_le1 : T ≤ 1 := min_le_left _ _
  have hT_lt_r : T < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  have hX_box : ∀ s ∈ Icc 0 T, X s ∈ ODE.boxCube (Fin 8) (-R) R := fun s hs ↦ by
    have hs_U : s ∈ U := hr_U (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt hT_lt_r)
    have hs_ball : X s ∈ Metric.ball X₀ p.N := by
      have : s ∈ U ∩ V := ⟨hs_U, hV_sub ⟨hs.1, hs.2.trans hT_le1⟩⟩
      rw [← hUV] at this; exact this
    intro i
    have hcoord : |X s i - X₀ i| ≤ ‖X s - X₀‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (X s - X₀) i
    have hnorm : ‖X s - X₀‖ < p.N := by simpa only [Metric.mem_ball, dist_eq_norm] using hs_ball
    have habs : |X s i - X₀ i| < p.N := hcoord.trans_lt hnorm
    have hX0_i : 0 ≤ X₀ i ∧ X₀ i ≤ p.N := ⟨hX₀.1 i, coord_le_of_mem_feasibleRegion hX₀ i⟩
    have hle := abs_lt.mp habs
    dsimp only [R]; constructor <;> linarith
  have hX_sol : IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T X := by
    refine ⟨hX_clamp.1.mono (Icc_subset_Icc_right hT_le1), fun t ht ↦ ?_⟩
    rw [hX_clamp.2 t ⟨ht.1, ht.2.trans hT_le1⟩]
    ext i
    rw [incommensurateVolterraOp_apply, incommensurateVolterraOp_apply]; congr 1
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    dsimp only [fClamp]
    rw [ODE.clampCube_eq_self hR_le (hX_box s ⟨hs.1.le, hs.2.le.trans ht.2⟩)]
  have hX_comp : ∀ t ∈ Icc 0 T, ∀ i : Fin 8,
      X t i = X₀ i + riemannLiouvilleIntegral (if i = 1 then αE else αS) 0
        (fun s ↦ covidVectorField p (X s) i) t := fun t ht i ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v i) (hX_sol.2 t ht)
    simpa only [incommensurateVolterraOp_apply, α] using this
  obtain ⟨t, ht_mem, hgt, hnot⟩ :=
    errata_theorem4_1_incommensurate_sum_exceeds_N p hsum₀ hFE hαE hαES hT_pos
      hX_sol.1 hX0_eq hX_comp
  exact ⟨T, X, hT_pos, hX_sol, t, ht_mem, hgt, hnot⟩

/-- Concrete non-vacuity witness for
`errata_theorem4_1_exists_incommensurate_volterra_exits_feasibleRegion`: there exist a valid
parameter tuple $p$, initial state $X_0 \in \mathrm{feasibleRegion}\,p.N$ with
$\mathrm{totalPopulation}\,X_0 = p.N$, incommensurate orders $\alpha_i \in (0, 1)$, horizon
$T > 0$, and genuine unclamped Volterra solution $X$ on $[0, T]$ exiting
$\mathrm{feasibleRegion}\,p.N$ with $\mathrm{totalPopulation}\,(X(t)) > p.N$. -/
theorem errata_theorem4_1_concrete_incommensurate_exit :
    ∃ (p : CovidParams) (X₀ : EuclideanSpace ℝ (Fin 8)) (α : Fin 8 → ℝ) (T : ℝ)
      (X : ℝ → EuclideanSpace ℝ (Fin 8)),
      p.IsValid ∧ X₀ ∈ feasibleRegion p.N ∧ totalPopulation X₀ = p.N ∧
      (∀ i, α i ∈ Ioo 0 1) ∧ 0 < T ∧
      IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T X ∧
      ∃ t ∈ Ioc 0 T, p.N < totalPopulation (X t) ∧ X t ∉ feasibleRegion p.N := by
  let p : CovidParams :=
    { β := 1, β' := 1, β'' := 1, l := 1, κ := 1, ρ₁ := 1 / 4, ρ₂ := 1 / 4,
      γa := 1, γi := 1, γr := 1, δi := 1, δp := 1, δh := 1, δa := 1, N := 2 }
  have hp : p.IsValid :=
    { β_pos := by norm_num [p], β'_pos := by norm_num [p], β''_pos := by norm_num [p],
      l_pos := by norm_num [p], κ_pos := by norm_num [p], ρ₁_pos := by norm_num [p],
      ρ₂_pos := by norm_num [p], ρ_sum_lt_one := by norm_num [p], γa_pos := by norm_num [p],
      γi_pos := by norm_num [p], γr_pos := by norm_num [p], δi_pos := by norm_num [p],
      δp_pos := by norm_num [p], δh_pos := by norm_num [p], δa_pos := by norm_num [p],
      N_pos := by norm_num [p] }
  let X₀ : EuclideanSpace ℝ (Fin 8) :=
    WithLp.toLp 2 fun i : Fin 8 ↦ if i = 0 then 1 else if i = 2 then 1 else 0
  have hsum₀ : totalPopulation X₀ = p.N := by
    rw [totalPopulation_def, Fin.sum_univ_eight]
    simp only [X₀, p, Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num
  have hX₀ : X₀ ∈ feasibleRegion p.N := by
    refine ⟨fun i ↦ ?_, hsum₀.le⟩
    dsimp only [X₀]; split_ifs <;> norm_num
  have hFE : p.κ * stateE X₀ < forceOfInfection p X₀ := by
    rw [forceOfInfection_def, stateS_def, stateE_def, stateI_def, stateP_def, stateA_def,
      stateH_def]
    simp only [X₀, p, Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num
  let α : Fin 8 → ℝ := fun i ↦ if i = 1 then 1 / 2 else 3 / 4
  have hα_mem : ∀ i : Fin 8, α i ∈ Ioo 0 1 := fun i ↦ by
    dsimp only [α]; split_ifs <;> constructor <;> norm_num
  obtain ⟨T, X, hT, hsol, t, ht, hgt, hnot⟩ :=
    errata_theorem4_1_exists_incommensurate_volterra_exits_feasibleRegion p hp.N_pos hX₀ hsum₀ hFE
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 3 / 4)
  exact ⟨p, X₀, α, T, X, hp, hX₀, hsum₀, hα_mem, hT, hsol, t, ht, hgt, hnot⟩

/-- **Finite-horizon uniqueness of unclamped incommensurate COVID-19 Volterra solutions**:
any two continuous Volterra solutions of `covidVectorField p` on $[0, T]$ with the same initial
condition $X_0$ coincide on $[0, T]$. -/
theorem eqOn_covid_volterra_solutionOn (p : CovidParams) (hN : 0 < p.N)
    {α : Fin 8 → ℝ} (hα : ∀ i, 0 < α i) {X₀ : EuclideanSpace ℝ (Fin 8)} {T : ℝ}
    {X Y : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hX : IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T X)
    (hY : IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T Y) :
    EqOn X Y (Icc 0 T) := by
  obtain ⟨MX, hMX⟩ := isCompact_Icc.exists_bound_of_continuousOn hX.1
  obtain ⟨MY, hMY⟩ := isCompact_Icc.exists_bound_of_continuousOn hY.1
  let R : ℝ := max (max MX MY) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hXR : ∀ t ∈ Icc 0 T, ‖X t‖ ≤ R := fun t ht ↦
    (hMX t ht).trans ((le_max_left MX MY).trans (le_max_left _ 0))
  have hYR : ∀ t ∈ Icc 0 T, ‖Y t‖ ≤ R := fun t ht ↦
    (hMY t ht).trans ((le_max_right MX MY).trans (le_max_left _ 0))
  have hmem : ∀ {Z : EuclideanSpace ℝ (Fin 8)}, ‖Z‖ ≤ R → Z ∈ ODE.boxCube (Fin 8) (-R) R :=
    fun {Z} hZ ↦ ODE.mem_boxCube_iff.mpr fun i ↦ abs_le.mp <|
      ((Real.norm_eq_abs (Z i)).symm.trans_le (PiLp.norm_apply_le Z i)).trans hZ
  have hlip := lipschitzOnWith_covidVectorField_symmBox p hN hR
  exact eqOn_incommensurateVolterraSolutionOn_of_lipschitzOnWith
    (f := fun _ ↦ covidVectorField p) hα (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ hlip) hX hY
    (fun t ht ↦ hmem (hXR t ht)) (fun t ht ↦ hmem (hYR t ht))

private def posPartVec (Z : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun i : Fin 8 ↦ max (Z i) 0

private lemma norm_posPartVec_le (Z : EuclideanSpace ℝ (Fin 8)) : ‖posPartVec Z‖ ≤ ‖Z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change max (Z i) 0 ^ 2 ≤ Z i ^ 2
  rcases le_total 0 (Z i) with hi | hi
  · rw [max_eq_left hi]
  · rw [max_eq_right hi, zero_pow two_ne_zero]; exact sq_nonneg _

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rw [abs_le]
  have h1 : x - y ≤ |x - y| := le_abs_self _
  have h2 : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _
  have hnn : 0 ≤ |x - y| := abs_nonneg _
  constructor <;> simp only [max_def] <;> split_ifs <;> linarith

private lemma abs_projIcc_sub_le {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    |(Set.projIcc a b hab x : ℝ) - (Set.projIcc a b hab y : ℝ)| ≤ |x - y| := by
  rw [Set.coe_projIcc, Set.coe_projIcc, abs_le]
  have h1 : x - y ≤ |x - y| := le_abs_self _
  have h2 : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _
  have hnn : 0 ≤ |x - y| := abs_nonneg _
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

private lemma norm_posPartVec_sub_le (X Y : EuclideanSpace ℝ (Fin 8)) :
    ‖posPartVec X - posPartVec Y‖ ≤ ‖X - Y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [PiLp.sub_apply, PiLp.sub_apply, ← sq_abs, ← sq_abs (X i - Y i)]
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (abs_max_zero_sub_le (X i) (Y i))

private noncomputable def posPartInfectionRate (p : CovidParams)
    (Z : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  (p.β * max (Z 2) 0 + p.l * p.β * max (Z 5) 0 +
    p.β' * max (Z 3) 0 + p.β'' * max (Z 4) 0) / p.N

private noncomputable def posPartCovidVectorField (p : CovidParams) (B : ℝ) (hB : 0 ≤ B)
    (Z : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun i : Fin 8 ↦
    if i = 0 then -(posPartInfectionRate p Z * (Set.projIcc 0 B hB (Z 0) : ℝ))
    else if i = 1 then
      posPartInfectionRate p Z * (Set.projIcc 0 B hB (Z 0) : ℝ) - p.κ * max (Z 1) 0
    else if i = 2 then p.κ * p.ρ₁ * max (Z 1) 0 - p.varpiI * max (Z 2) 0
    else if i = 3 then p.κ * p.ρ₂ * max (Z 1) 0 - p.varpiP * max (Z 3) 0
    else if i = 4 then p.varpiE * max (Z 1) 0 - p.δa * max (Z 4) 0
    else if i = 5 then p.γa * (max (Z 2) 0 + max (Z 3) 0) - p.varpiH * max (Z 5) 0
    else if i = 6 then p.γi * (max (Z 2) 0 + max (Z 3) 0) + p.γr * max (Z 5) 0
    else p.δi * max (Z 2) 0 + p.δp * max (Z 3) 0 + p.δa * max (Z 4) 0 + p.δh * max (Z 5) 0

private lemma posPartCovidVectorField_eq_matrix (p : CovidParams) (hN : p.N ≠ 0) (B : ℝ)
    (hB : 0 ≤ B) (Z : EuclideanSpace ℝ (Fin 8)) :
    posPartCovidVectorField p B hB Z =
      ((Set.projIcc 0 B hB (Z 0) : ℝ) / p.N) • linMapA1 p (posPartVec Z) +
        linMapA2 p (posPartVec Z) := by
  ext i; revert i
  refine forall_fin8_mr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> {
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, linMapA1_apply, linMapA2_apply,
      Fin.sum_univ_eight, Fin.sum_univ_eight]
    simp only [posPartCovidVectorField, posPartInfectionRate, posPartVec, matrixA1_apply,
      matrixA2_apply, Fin.isValue, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte]
    field_simp [hN]; ring }

private lemma posPartCovidVectorField_eq_covidVectorField {p : CovidParams} (hN : p.N ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) {Z : EuclideanSpace ℝ (Fin 8)}
    (hZ_nn : ∀ i : Fin 8, 0 ≤ Z i) (hZ0 : Z 0 ≤ B) :
    posPartCovidVectorField p B hB Z = covidVectorField p Z := by
  rw [posPartCovidVectorField_eq_matrix p hN B hB Z,
    covidVectorField_eq_matrixA1_add_matrixA2 p hN Z]
  have hpos : posPartVec Z = Z := by
    ext i; exact max_eq_left (hZ_nn i)
  have hproj : (Set.projIcc 0 B hB (Z 0) : ℝ) = stateS Z := by
    rw [stateS_def, Set.projIcc_of_mem hB ⟨hZ_nn 0, hZ0⟩]
  rw [hpos, hproj]

private lemma norm_posPartCovidVectorField_le (p : CovidParams) (hN : 0 < p.N) (B : ℝ)
    (hB : 0 ≤ B) (Z : EuclideanSpace ℝ (Fin 8)) :
    ‖posPartCovidVectorField p B hB Z‖ ≤
      0 + ((B / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) * ‖Z‖ := by
  rw [zero_add, posPartCovidVectorField_eq_matrix p hN.ne' B hB Z]
  have hproj_mem := (Set.projIcc 0 B hB (Z 0)).2
  have hscal : |(Set.projIcc 0 B hB (Z 0) : ℝ) / p.N| ≤ B / p.N := by
    rw [abs_of_nonneg (div_nonneg hproj_mem.1 hN.le)]
    exact div_le_div_of_nonneg_right hproj_mem.2 hN.le
  have h1 : ‖((Set.projIcc 0 B hB (Z 0) : ℝ) / p.N) • linMapA1 p (posPartVec Z)‖ ≤
      (B / p.N) * ‖linMapA1 p‖ * ‖Z‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul hscal (((linMapA1 p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_posPartVec_le Z) (norm_nonneg _)))
      (norm_nonneg _) (by positivity)
  have h2 : ‖linMapA2 p (posPartVec Z)‖ ≤ ‖linMapA2 p‖ * ‖Z‖ :=
    ((linMapA2 p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_posPartVec_le Z) (norm_nonneg _))
  calc ‖((Set.projIcc 0 B hB (Z 0) : ℝ) / p.N) • linMapA1 p (posPartVec Z) +
          linMapA2 p (posPartVec Z)‖
      ≤ ‖((Set.projIcc 0 B hB (Z 0) : ℝ) / p.N) • linMapA1 p (posPartVec Z)‖ +
          ‖linMapA2 p (posPartVec Z)‖ := norm_add_le _ _
    _ ≤ (B / p.N) * ‖linMapA1 p‖ * ‖Z‖ + ‖linMapA2 p‖ * ‖Z‖ := add_le_add h1 h2
    _ = ((B / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) * ‖Z‖ := by ring

private lemma lipschitzOnWith_posPartCovidVectorField_symmBox (p : CovidParams) (hN : 0 < p.N)
    (B : ℝ) (hB : 0 ≤ B) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (((B + 3 * R) / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖).toNNReal
      (posPartCovidVectorField p B hB) (ODE.boxCube (Fin 8) (-R) R) := by
  have hK_nn : 0 ≤ ((B + 3 * R) / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖ := by positivity
  refine LipschitzOnWith.of_dist_le_mul fun X _ Y hY ↦ ?_
  rw [Real.coe_toNNReal _ hK_nn, dist_eq_norm, dist_eq_norm,
    posPartCovidVectorField_eq_matrix p hN.ne' B hB X,
    posPartCovidVectorField_eq_matrix p hN.ne' B hB Y]
  let cX : ℝ := Set.projIcc 0 B hB (X 0)
  let cY : ℝ := Set.projIcc 0 B hB (Y 0)
  have hdecomp :
      ((cX / p.N) • linMapA1 p (posPartVec X) + linMapA2 p (posPartVec X)) -
        ((cY / p.N) • linMapA1 p (posPartVec Y) + linMapA2 p (posPartVec Y)) =
      (cX / p.N) • linMapA1 p (posPartVec X - posPartVec Y) +
        ((cX - cY) / p.N) • linMapA1 p (posPartVec Y) +
        linMapA2 p (posPartVec X - posPartVec Y) := by
    simp only [map_sub, sub_div, sub_smul, smul_sub]; abel
  have hcX_le : |cX / p.N| ≤ B / p.N := by
    have hm := (Set.projIcc 0 B hB (X 0)).2
    rw [abs_of_nonneg (div_nonneg hm.1 hN.le)]
    exact div_le_div_of_nonneg_right hm.2 hN.le
  have hcdiff : |(cX - cY) / p.N| ≤ ‖X - Y‖ / p.N := by
    rw [abs_div, abs_of_pos hN]
    have h0 : |X 0 - Y 0| ≤ ‖X - Y‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (X - Y) 0
    exact div_le_div_of_nonneg_right ((abs_projIcc_sub_le hB (X 0) (Y 0)).trans h0) hN.le
  have hY_norm : ‖posPartVec Y‖ ≤ 3 * R := by
    refine (norm_posPartVec_le Y).trans ?_
    rw [← sq_le_sq₀ (norm_nonneg Y) (by positivity), EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin 8, Y i ^ 2
        ≤ ∑ _i : Fin 8, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs (Y i)]
          exact (sq_le_sq₀ (abs_nonneg _) hR).mpr (abs_le.mpr (hY i))
      _ = 8 * R ^ 2 := by simp
      _ ≤ (3 * R) ^ 2 := by nlinarith
  have h1 : ‖(cX / p.N) • linMapA1 p (posPartVec X - posPartVec Y)‖ ≤
      (B / p.N) * ‖linMapA1 p‖ * ‖X - Y‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul hcX_le (((linMapA1 p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_posPartVec_sub_le X Y) (norm_nonneg _)))
      (norm_nonneg _) (by positivity)
  have h2 : ‖((cX - cY) / p.N) • linMapA1 p (posPartVec Y)‖ ≤
      (3 * R / p.N) * ‖linMapA1 p‖ * ‖X - Y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hAY : ‖linMapA1 p (posPartVec Y)‖ ≤ ‖linMapA1 p‖ * (3 * R) :=
      ((linMapA1 p).le_opNorm _).trans (mul_le_mul_of_nonneg_left hY_norm (norm_nonneg _))
    calc |(cX - cY) / p.N| * ‖linMapA1 p (posPartVec Y)‖
        ≤ (‖X - Y‖ / p.N) * (‖linMapA1 p‖ * (3 * R)) :=
          mul_le_mul hcdiff hAY (norm_nonneg _) (by positivity)
      _ = (3 * R / p.N) * ‖linMapA1 p‖ * ‖X - Y‖ := by ring
  have h3 : ‖linMapA2 p (posPartVec X - posPartVec Y)‖ ≤ ‖linMapA2 p‖ * ‖X - Y‖ :=
    ((linMapA2 p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_posPartVec_sub_le X Y) (norm_nonneg _))
  change ‖((cX / p.N) • linMapA1 p (posPartVec X) + linMapA2 p (posPartVec X)) -
      ((cY / p.N) • linMapA1 p (posPartVec Y) + linMapA2 p (posPartVec Y))‖ ≤ _
  rw [hdecomp]
  have htri := (norm_add_le ((cX / p.N) • linMapA1 p (posPartVec X - posPartVec Y) +
      ((cX - cY) / p.N) • linMapA1 p (posPartVec Y))
      (linMapA2 p (posPartVec X - posPartVec Y))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have hring :
      (B / p.N) * ‖linMapA1 p‖ * ‖X - Y‖ + (3 * R / p.N) * ‖linMapA1 p‖ * ‖X - Y‖ +
          ‖linMapA2 p‖ * ‖X - Y‖ =
        (((B + 3 * R) / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) * ‖X - Y‖ := by ring
  linarith

private lemma posPartInfectionRate_nonneg {p : CovidParams} (hp : p.IsNonneg)
    (Z : EuclideanSpace ℝ (Fin 8)) : 0 ≤ posPartInfectionRate p Z := by
  dsimp only [posPartInfectionRate]
  have := hp.β_nonneg; have := hp.l_nonneg; have := hp.β'_nonneg; have := hp.β''_nonneg
  have := hp.N_pos; have h2 : 0 ≤ max (Z 2) 0 := le_max_right _ _
  have h3 : 0 ≤ max (Z 3) 0 := le_max_right _ _; have h4 : 0 ≤ max (Z 4) 0 := le_max_right _ _
  have h5 : 0 ≤ max (Z 5) 0 := le_max_right _ _; positivity

private lemma posPartCovid_volterraOn_bounds {p : CovidParams} (hp : p.IsNonneg)
    {B : ℝ} (hB : 0 ≤ B) {α : Fin 8 → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i ≤ 1)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 8)) (hX₀_B : X₀ 0 ≤ B)
    {T : ℝ} (hT : 0 ≤ T) {X : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hX : IsIncommensurateVolterraSolutionOn α (fun _ ↦ posPartCovidVectorField p B hB) X₀ T X) :
    ∀ t ∈ Icc 0 T, X t ∈ ODE.nonnegOrthant (Fin 8) ∧ X t 0 ≤ X₀ 0 := by
  have hcomp (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin 8) :
      X t i = X₀ i + riemannLiouvilleIntegral (α i) 0
        (fun s ↦ posPartCovidVectorField p B hB (X s) i) t := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v i) (hX.2 t ht)
    simpa only [incommensurateVolterraOp_apply] using this
  have hcoord_cont (i : Fin 8) : ContinuousOn (fun s ↦ X s i) (Icc 0 T) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hX.1
  have hmax_cont (i : Fin 8) : ContinuousOn (fun s ↦ max (X s i) 0) (Icc 0 T) :=
    (continuous_id.max continuous_const).comp_continuousOn (hcoord_cont i)
  have hL_cont : ContinuousOn (fun s ↦ posPartInfectionRate p (X s)) (Icc 0 T) := by
    dsimp only [posPartInfectionRate]
    exact (((continuousOn_const.mul (hmax_cont 2)).add
      (continuousOn_const.mul (hmax_cont 5))).add
      (continuousOn_const.mul (hmax_cont 3))).add
      (continuousOn_const.mul (hmax_cont 4)) |>.div_const _
  have hc0_cont : ContinuousOn (fun s ↦ (Set.projIcc 0 B hB (X s 0) : ℝ)) (Icc 0 T) :=
    (continuous_subtype_val.comp continuous_projIcc).comp_continuousOn (hcoord_cont 0)
  have hS_le : ∀ t ∈ Icc 0 T, X t 0 ≤ X₀ 0 := fun t ht ↦ by
    have h0 := hcomp t ht 0
    have hneg : (fun s ↦ posPartCovidVectorField p B hB (X s) 0) =
        -(fun s ↦ posPartInfectionRate p (X s) * (Set.projIcc 0 B hB (X s 0) : ℝ)) := by
      ext s; rfl
    rw [hneg, riemannLiouvilleIntegral_neg] at h0
    have hnn : 0 ≤ riemannLiouvilleIntegral (α 0) 0
        (fun s ↦ posPartInfectionRate p (X s) * (Set.projIcc 0 B hB (X s 0) : ℝ)) t :=
      riemannLiouvilleIntegral_nonneg (hα0 0) fun s _ ↦
        mul_nonneg (posPartInfectionRate_nonneg hp (X s)) (Set.projIcc 0 B hB (X s 0)).2.1
    linarith
  have h0_nn : ∀ t ∈ Icc 0 T, 0 ≤ X t 0 :=
    nonneg_of_volterra_sub_mul_nonneg (hα0 0) (hα1 0) hT (hX₀ 0)
      continuousOn_const (fun _ _ ↦ le_rfl) hL_cont
      (hcoord_cont 0) fun t ht ↦ by
        rw [hcomp t ht 0]; congr 1
        refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
        have hs_leB : X s 0 ≤ B := (hS_le s ⟨hs.1.le, hs.2.le.trans ht.2⟩).trans hX₀_B
        have hc : (Set.projIcc 0 B hB (X s 0) : ℝ) = max (X s 0) 0 := by
          rw [Set.coe_projIcc, min_eq_right hs_leB, max_comm]
        change -(posPartInfectionRate p (X s) * (Set.projIcc 0 B hB (X s 0) : ℝ)) =
          0 - posPartInfectionRate p (X s) * max (X s 0) 0
        rw [hc, zero_sub]
  have h1_nn : ∀ t ∈ Icc 0 T, 0 ≤ X t 1 :=
    nonneg_of_volterra_sub_mul_nonneg (hα0 1) (hα1 1) hT (hX₀ 1)
      (hL_cont.mul hc0_cont)
      (fun s _ ↦ mul_nonneg (posPartInfectionRate_nonneg hp (X s))
        (Set.projIcc 0 B hB (X s 0)).2.1)
      continuousOn_const (hcoord_cont 1) fun t ht ↦ hcomp t ht 1
  have hvarpiE_nn : 0 ≤ p.varpiE := by
    rw [CovidParams.varpiE_def]; exact mul_nonneg hp.κ_nonneg hp.one_sub_ρ_nonneg
  have h2_nn : ∀ t ∈ Icc 0 T, 0 ≤ X t 2 :=
    nonneg_of_volterra_sub_mul_nonneg (hα0 2) (hα1 2) hT (hX₀ 2)
      (continuousOn_const.mul (hmax_cont 1))
      (fun s _ ↦ mul_nonneg (mul_nonneg hp.κ_nonneg hp.ρ₁_nonneg) (le_max_right _ _))
      continuousOn_const (hcoord_cont 2) fun t ht ↦ hcomp t ht 2
  have h3_nn : ∀ t ∈ Icc 0 T, 0 ≤ X t 3 :=
    nonneg_of_volterra_sub_mul_nonneg (hα0 3) (hα1 3) hT (hX₀ 3)
      (continuousOn_const.mul (hmax_cont 1))
      (fun s _ ↦ mul_nonneg (mul_nonneg hp.κ_nonneg hp.ρ₂_nonneg) (le_max_right _ _))
      continuousOn_const (hcoord_cont 3) fun t ht ↦ hcomp t ht 3
  have h4_nn : ∀ t ∈ Icc 0 T, 0 ≤ X t 4 :=
    nonneg_of_volterra_sub_mul_nonneg (hα0 4) (hα1 4) hT (hX₀ 4)
      (continuousOn_const.mul (hmax_cont 1))
      (fun s _ ↦ mul_nonneg hvarpiE_nn (le_max_right _ _))
      continuousOn_const (hcoord_cont 4) fun t ht ↦ hcomp t ht 4
  have h5_nn : ∀ t ∈ Icc 0 T, 0 ≤ X t 5 :=
    nonneg_of_volterra_sub_mul_nonneg (hα0 5) (hα1 5) hT (hX₀ 5)
      (continuousOn_const.mul ((hmax_cont 2).add (hmax_cont 3)))
      (fun s _ ↦ mul_nonneg hp.γa_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)))
      continuousOn_const (hcoord_cont 5) fun t ht ↦ hcomp t ht 5
  have h6_nn : ∀ t ∈ Icc 0 T, 0 ≤ X t 6 := fun t ht ↦ by
    rw [hcomp t ht 6]
    have hnn : 0 ≤ riemannLiouvilleIntegral (α 6) 0
        (fun s ↦ posPartCovidVectorField p B hB (X s) 6) t :=
      riemannLiouvilleIntegral_nonneg (hα0 6) fun s _ ↦ by
        change 0 ≤ p.γi * (max (X s 2) 0 + max (X s 3) 0) + p.γr * max (X s 5) 0
        have := hp.γi_nonneg; have := hp.γr_nonneg
        have h2 : 0 ≤ max (X s 2) 0 := le_max_right _ _
        have h3 : 0 ≤ max (X s 3) 0 := le_max_right _ _
        have h5 : 0 ≤ max (X s 5) 0 := le_max_right _ _; positivity
    linarith [hX₀ 6]
  have h7_nn : ∀ t ∈ Icc 0 T, 0 ≤ X t 7 := fun t ht ↦ by
    rw [hcomp t ht 7]
    have hnn : 0 ≤ riemannLiouvilleIntegral (α 7) 0
        (fun s ↦ posPartCovidVectorField p B hB (X s) 7) t :=
      riemannLiouvilleIntegral_nonneg (hα0 7) fun s _ ↦ by
        change 0 ≤ p.δi * max (X s 2) 0 + p.δp * max (X s 3) 0 +
          p.δa * max (X s 4) 0 + p.δh * max (X s 5) 0
        have := hp.δi_nonneg; have := hp.δp_nonneg; have := hp.δa_nonneg; have := hp.δh_nonneg
        have h2 : 0 ≤ max (X s 2) 0 := le_max_right _ _
        have h3 : 0 ≤ max (X s 3) 0 := le_max_right _ _
        have h4 : 0 ≤ max (X s 4) 0 := le_max_right _ _
        have h5 : 0 ≤ max (X s 5) 0 := le_max_right _ _; positivity
    linarith [hX₀ 7]
  exact fun t ht ↦ ⟨forall_fin8_mr (h0_nn t ht) (h1_nn t ht) (h2_nn t ht) (h3_nn t ht)
    (h4_nn t ht) (h5_nn t ht) (h6_nn t ht) (h7_nn t ht), hS_le t ht⟩

private lemma exists_global_covid_volterra_with_bounds {p : CovidParams} (hp : p.IsNonneg)
    {α : Fin 8 → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i ≤ 1)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 8)) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 8),
      IsIncommensurateVolterraSolution α (fun _ ↦ covidVectorField p) X₀ X ∧
      ∀ t ≥ 0, X t ∈ ODE.nonnegOrthant (Fin 8) ∧ X t 0 ≤ X₀ 0 := by
  let B : ℝ := X₀ 0
  have hB : 0 ≤ B := hX₀ 0
  have hL_nn : 0 ≤ (B / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖ := by
    have := hp.N_pos; positivity
  obtain ⟨X, hX_pos, -⟩ := existsUnique_global_incommensurateVolterraSolution_of_locallyLipschitz
    (α := α) (f := fun _ ↦ posPartCovidVectorField p B hB)
    (w₀ := 0) (l₀ := (B / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖)
    hα0 le_rfl hL_nn (fun _ ↦ continuousOn_const)
    (fun _ _ R hR ↦ ⟨_, fun _ _ ↦
      lipschitzOnWith_posPartCovidVectorField_symmBox p hp.N_pos B hB hR.le⟩)
    (fun _ _ Z ↦ norm_posPartCovidVectorField_le p hp.N_pos B hB Z) X₀
  have hbounds : ∀ t ≥ 0, X t ∈ ODE.nonnegOrthant (Fin 8) ∧ X t 0 ≤ X₀ 0 := fun t ht ↦
    posPartCovid_volterraOn_bounds hp hB hα0 hα1 hX₀ le_rfl ht (hX_pos.restrict t) t ⟨ht, le_rfl⟩
  have hX_sol : IsIncommensurateVolterraSolution α (fun _ ↦ covidVectorField p) X₀ X := by
    refine ⟨hX_pos.1, hX_pos.2.1, fun t ht ↦ ?_⟩
    rw [hX_pos.2.2 t ht]; ext i
    rw [incommensurateVolterraOp_apply, incommensurateVolterraOp_apply]; congr 1
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    have hb := hbounds s hs.1.le
    rw [posPartCovidVectorField_eq_covidVectorField hp.N_pos.ne' hB hb.1 hb.2]
  exact ⟨X, hX_sol, hbounds⟩

/-- **Theorem 4.1 — Global existence and uniqueness on $\mathbb{R}_+^8$**:
for any nonnegative parameters $p$ (`p.IsNonneg`), incommensurate fractional orders
$\alpha_i \in (0, 1]$, and nonnegative initial state $X_0 \in \mathbb{R}_+^8$, there exists a
unique global continuous Volterra solution $X : \mathbb{R} \to \mathbb{R}^8$ of the unclamped
8-compartment COVID-19 system on $[0, +\infty)$. -/
theorem existsUnique_global_covid_volterra_solution {p : CovidParams} (hp : p.IsNonneg)
    {α : Fin 8 → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i ≤ 1)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 8)) :
    ∃! X : ℝ → EuclideanSpace ℝ (Fin 8),
      IsIncommensurateVolterraSolution α (fun _ ↦ covidVectorField p) X₀ X := by
  obtain ⟨X, hX_sol, -⟩ := exists_global_covid_volterra_with_bounds hp hα0 hα1 hX₀
  refine ⟨X, hX_sol, fun Y hY ↦ ?_⟩
  ext t i
  rcases le_or_gt t 0 with ht | ht
  · rw [hY.2.1 t ht, hX_sol.2.1 t ht]
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v i)
      (eqOn_covid_volterra_solutionOn p hp.N_pos hα0 (hY.restrict t) (hX_sol.restrict t)
        ⟨ht.le, le_rfl⟩)

/-- **Nonnegativity preservation on $[0, T]$** for any continuous Volterra solution of the
unclamped incommensurate COVID-19 system ($\alpha_i \in (0, 1]$, $X_0 \in \mathbb{R}_+^8$). -/
theorem covid_volterraOn_mem_nonnegOrthant {p : CovidParams} (hp : p.IsNonneg)
    {α : Fin 8 → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i ≤ 1)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 8))
    {T : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hX : IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T X) :
    ∀ t ∈ Icc 0 T, X t ∈ ODE.nonnegOrthant (Fin 8) := by
  obtain ⟨Y, hY_sol, hY_bd⟩ := exists_global_covid_volterra_with_bounds hp hα0 hα1 hX₀
  intro t ht
  rw [eqOn_covid_volterra_solutionOn p hp.N_pos hα0 hX (hY_sol.restrict T) ht]
  exact (hY_bd t ht.1).1

/-- **Global nonnegativity preservation on $[0, +\infty)$** for any global Volterra solution of
the unclamped incommensurate COVID-19 system ($\alpha_i \in (0, 1]$, $X_0 \in \mathbb{R}_+^8$). -/
theorem covid_volterra_mem_nonnegOrthant {p : CovidParams} (hp : p.IsNonneg)
    {α : Fin 8 → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i ≤ 1)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 8))
    {X : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hX : IsIncommensurateVolterraSolution α (fun _ ↦ covidVectorField p) X₀ X) :
    ∀ t ≥ 0, X t ∈ ODE.nonnegOrthant (Fin 8) := fun t ht ↦
  covid_volterraOn_mem_nonnegOrthant hp hα0 hα1 hX₀ (hX.restrict t) t ⟨ht, le_rfl⟩

/-- **Strict positivity preservation on $[0, T]$** for any continuous Volterra solution of the
unclamped incommensurate COVID-19 system ($\alpha_i \in (0, 1]$, $X_0 \in (0, +\infty)^8$). -/
theorem covid_volterraOn_pos_of_pos_init {p : CovidParams} (hp : p.IsNonneg)
    {α : Fin 8 → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i ≤ 1)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : ∀ i : Fin 8, 0 < X₀ i)
    {T : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hX : IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T X) :
    ∀ t ∈ Icc 0 T, ∀ i : Fin 8, 0 < X t i := by
  intro t ht
  have hX_nn : ∀ s ∈ Icc 0 T, X s ∈ ODE.nonnegOrthant (Fin 8) :=
    covid_volterraOn_mem_nonnegOrthant hp hα0 hα1 (fun i ↦ (hX₀ i).le) hX
  have hcomp (r : ℝ) (hr : r ∈ Icc 0 T) (i : Fin 8) :
      X r i = X₀ i + riemannLiouvilleIntegral (α i) 0
        (fun s ↦ covidVectorField p (X s) i) r := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v i) (hX.2 r hr)
    simpa only [incommensurateVolterraOp_apply] using this
  have hcoord_cont (i : Fin 8) : ContinuousOn (fun s ↦ X s i) (Icc 0 T) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hX.1
  have hvarpiE_nn : 0 ≤ p.varpiE := by
    rw [CovidParams.varpiE_def]; exact mul_nonneg hp.κ_nonneg hp.one_sub_ρ_nonneg
  have hrate_cont : ContinuousOn (fun s ↦
      (p.β * X s 2 + p.l * p.β * X s 5 + p.β' * X s 3 + p.β'' * X s 4) / p.N) (Icc 0 T) :=
    ((((continuousOn_const.mul (hcoord_cont 2)).add
      (continuousOn_const.mul (hcoord_cont 5))).add
      (continuousOn_const.mul (hcoord_cont 3))).add
      (continuousOn_const.mul (hcoord_cont 4))).div_const _
  have h0_pos : 0 < X t 0 :=
    pos_of_volterra_linear_sub (hα0 0) (hα1 0) (hX₀ 0) continuousOn_const (fun _ _ ↦ le_rfl)
      hrate_cont (hcoord_cont 0)
      (fun r hr ↦ by
        rw [hcomp r hr 0]; congr 1
        refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
        simp only [covidVectorField_apply_zero, stateS_def, stateI_def, stateP_def,
          stateA_def, stateH_def]; ring) t ht
  have hfoi_cont : ContinuousOn (fun s ↦ forceOfInfection p (X s)) (Icc 0 T) := by
    have hfn : (fun s ↦ forceOfInfection p (X s)) =
        fun s ↦ ((p.β * X s 2 + p.l * p.β * X s 5 + p.β' * X s 3 + p.β'' * X s 4) / p.N) *
          X s 0 := by
      ext s; rw [forceOfInfection_eq_mul_stateS, stateS_def, stateI_def, stateP_def,
        stateA_def, stateH_def]; ring
    rw [hfn]; exact hrate_cont.mul (hcoord_cont 0)
  have h1_pos : 0 < X t 1 :=
    pos_of_volterra_linear_sub (hα0 1) (hα1 1) (hX₀ 1)
      hfoi_cont (fun s hs ↦ forceOfInfection_nonneg hp (hX_nn s hs))
      continuousOn_const (hcoord_cont 1)
      (fun r hr ↦ by rw [hcomp r hr 1]; congr 1) t ht
  have h2_pos : 0 < X t 2 :=
    pos_of_volterra_linear_sub (hα0 2) (hα1 2) (hX₀ 2)
      (continuousOn_const.mul (hcoord_cont 1))
      (fun s hs ↦ mul_nonneg (mul_nonneg hp.κ_nonneg hp.ρ₁_nonneg) (hX_nn s hs 1))
      continuousOn_const (hcoord_cont 2)
      (fun r hr ↦ by
        rw [hcomp r hr 2]; congr 1
        refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
        exact stateI_covidVectorField p (X s)) t ht
  have h3_pos : 0 < X t 3 :=
    pos_of_volterra_linear_sub (hα0 3) (hα1 3) (hX₀ 3)
      (continuousOn_const.mul (hcoord_cont 1))
      (fun s hs ↦ mul_nonneg (mul_nonneg hp.κ_nonneg hp.ρ₂_nonneg) (hX_nn s hs 1))
      continuousOn_const (hcoord_cont 3)
      (fun r hr ↦ by
        rw [hcomp r hr 3]; congr 1
        refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
        exact stateP_covidVectorField p (X s)) t ht
  have h4_pos : 0 < X t 4 :=
    pos_of_volterra_linear_sub (hα0 4) (hα1 4) (hX₀ 4)
      (continuousOn_const.mul (hcoord_cont 1))
      (fun s hs ↦ mul_nonneg hvarpiE_nn (hX_nn s hs 1))
      continuousOn_const (hcoord_cont 4)
      (fun r hr ↦ by rw [hcomp r hr 4]; congr 1) t ht
  have h5_pos : 0 < X t 5 :=
    pos_of_volterra_linear_sub (hα0 5) (hα1 5) (hX₀ 5)
      (continuousOn_const.mul ((hcoord_cont 2).add (hcoord_cont 3)))
      (fun s hs ↦ mul_nonneg hp.γa_nonneg (add_nonneg (hX_nn s hs 2) (hX_nn s hs 3)))
      continuousOn_const (hcoord_cont 5)
      (fun r hr ↦ by
        rw [hcomp r hr 5]; congr 1
        refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
        exact stateH_covidVectorField p (X s)) t ht
  have h6_pos : 0 < X t 6 := by
    rw [hcomp t ht 6]
    have hnn : 0 ≤ riemannLiouvilleIntegral (α 6) 0 (fun s ↦ covidVectorField p (X s) 6) t :=
      riemannLiouvilleIntegral_nonneg (hα0 6) fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        rw [covidVectorField_apply_six, stateI_def, stateP_def, stateH_def]
        have := hp.γi_nonneg; have := hp.γr_nonneg
        have := hX_nn s hsT 2; have := hX_nn s hsT 3; have := hX_nn s hsT 5; positivity
    linarith [hX₀ 6]
  have h7_pos : 0 < X t 7 := by
    rw [hcomp t ht 7]
    have hnn : 0 ≤ riemannLiouvilleIntegral (α 7) 0 (fun s ↦ covidVectorField p (X s) 7) t :=
      riemannLiouvilleIntegral_nonneg (hα0 7) fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        rw [covidVectorField_apply_seven, stateI_def, stateP_def, stateA_def, stateH_def]
        have := hp.δi_nonneg; have := hp.δp_nonneg; have := hp.δa_nonneg; have := hp.δh_nonneg
        have := hX_nn s hsT 2; have := hX_nn s hsT 3; have := hX_nn s hsT 4; have := hX_nn s hsT 5
        positivity
    linarith [hX₀ 7]
  exact forall_fin8_mr h0_pos h1_pos h2_pos h3_pos h4_pos h5_pos h6_pos h7_pos

/-- **Global strict positivity preservation on $[0, +\infty)$** for any global Volterra solution
of the unclamped incommensurate COVID-19 system ($\alpha_i \in (0, 1]$,
$X_0 \in (0, +\infty)^8$). -/
theorem covid_volterra_pos_of_pos_init {p : CovidParams} (hp : p.IsNonneg)
    {α : Fin 8 → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i ≤ 1)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : ∀ i : Fin 8, 0 < X₀ i)
    {X : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hX : IsIncommensurateVolterraSolution α (fun _ ↦ covidVectorField p) X₀ X) :
    ∀ t ≥ 0, ∀ i : Fin 8, 0 < X t i := fun t ht ↦
  covid_volterraOn_pos_of_pos_init hp hα0 hα1 hX₀ (hX.restrict t) t ⟨ht, le_rfl⟩

/-- Explicit a priori fractional Gronwall bound on the Euclidean norm of any nonnegative-initial
COVID-19 Volterra solution on $[0, T]$, using the monotone bound $0 \le S(t) \le S_0$. -/
noncomputable def aprioriCovidVolterraBound (p : CovidParams) (α : Fin 8 → ℝ)
    (X₀ : EuclideanSpace ℝ (Fin 8)) (T : ℝ) : ℝ :=
  aprioriVolterraBound α X₀ 0 ((stateS X₀ / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) T

/-- Definitional unfolding of `aprioriCovidVolterraBound`. -/
theorem aprioriCovidVolterraBound_def (p : CovidParams) (α : Fin 8 → ℝ)
    (X₀ : EuclideanSpace ℝ (Fin 8)) (T : ℝ) :
    aprioriCovidVolterraBound p α X₀ T =
      aprioriVolterraBound α X₀ 0 ((stateS X₀ / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) T := rfl

/-- **A priori fractional Gronwall bound and hypercube enclosure** on $[0, T]$ for any continuous
Volterra solution of the unclamped incommensurate COVID-19 system with $X_0 \in \mathbb{R}_+^8$. -/
theorem norm_le_aprioriCovidVolterraBound {p : CovidParams} (hp : p.IsNonneg)
    {α : Fin 8 → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i ≤ 1)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 8))
    {T : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hX : IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T X)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖X t‖ ≤ aprioriCovidVolterraBound p α X₀ T ∧
      X t ∈ ODE.boxCube (Fin 8) 0 (aprioriCovidVolterraBound p α X₀ T) := by
  obtain ⟨Y, hY_sol, hY_bd⟩ := exists_global_covid_volterra_with_bounds hp hα0 hα1 hX₀
  have hXY := eqOn_covid_volterra_solutionOn p hp.N_pos hα0 hX (hY_sol.restrict T)
  have hX_bd : ∀ s ∈ Icc 0 T, X s ∈ ODE.nonnegOrthant (Fin 8) ∧ X s 0 ≤ X₀ 0 := fun s hs ↦ by
    rw [hXY hs]; exact hY_bd s hs.1
  have hL_nn : 0 ≤ (stateS X₀ / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖ := by
    have : 0 ≤ stateS X₀ := hX₀ 0; have := hp.N_pos; positivity
  have hfx_cont : ContinuousOn (fun s ↦ covidVectorField p (X s)) (Icc 0 T) :=
    (contDiff_covidVectorField p (n := ⊤)).continuous.comp_continuousOn hX.1
  have hgrowth : ∀ s ∈ Icc 0 T,
      ‖covidVectorField p (X s)‖ ≤
        0 + ((stateS X₀ / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) * ‖X s‖ := fun s hs ↦ by
    rw [zero_add, covidVectorField_eq_matrixA1_add_matrixA2 p hp.N_pos.ne' (X s)]
    have hS_scal : |stateS (X s) / p.N| ≤ stateS X₀ / p.N := by
      rw [stateS_def, stateS_def, abs_of_nonneg (div_nonneg ((hX_bd s hs).1 0) hp.N_pos.le)]
      exact div_le_div_of_nonneg_right (hX_bd s hs).2 hp.N_pos.le
    have h1 : ‖(stateS (X s) / p.N) • linMapA1 p (X s)‖ ≤
        (stateS X₀ / p.N) * ‖linMapA1 p‖ * ‖X s‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul hS_scal ((linMapA1 p).le_opNorm (X s)) (norm_nonneg _)
        (div_nonneg (hX₀ 0) hp.N_pos.le)
    have h2 : ‖linMapA2 p (X s)‖ ≤ ‖linMapA2 p‖ * ‖X s‖ := (linMapA2 p).le_opNorm (X s)
    calc ‖(stateS (X s) / p.N) • linMapA1 p (X s) + linMapA2 p (X s)‖
        ≤ ‖(stateS (X s) / p.N) • linMapA1 p (X s)‖ + ‖linMapA2 p (X s)‖ := norm_add_le _ _
      _ ≤ (stateS X₀ / p.N) * ‖linMapA1 p‖ * ‖X s‖ + ‖linMapA2 p‖ * ‖X s‖ := add_le_add h1 h2
      _ = ((stateS X₀ / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) * ‖X s‖ := by ring
  have hnorm : ‖X t‖ ≤ aprioriCovidVolterraBound p α X₀ T :=
    norm_le_aprioriVolterraBound_of_linear_growth hα0 le_rfl hL_nn hX hfx_cont hgrowth ht
  refine ⟨hnorm, fun i ↦ ⟨(hX_bd t ht).1 i, ?_⟩⟩
  have hi : |X t i| ≤ ‖X t‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X t) i
  exact (le_abs_self (X t i)).trans (hi.trans hnorm)

/-- **Commensurate Theorem 4.1 — Global existence, uniqueness, and forward
invariance of $\Omega$**: for any nonnegative parameters $p$, common fractional order
$\alpha_0 \in (0, 1]$, and initial state $X_0 \in \mathrm{feasibleRegion}\,p.N$, there exists a
unique global continuous Volterra solution $X$ on $[0, +\infty)$, and it remains in
`feasibleRegion p.N` with constant total population $\sum_{i=1}^8 X_i(t) = \sum_{i=1}^8 (X_0)_i$
for all $t \ge 0$. -/
theorem existsUnique_commensurate_covid_volterra_mem_feasibleRegion {p : CovidParams}
    (hp : p.IsNonneg) {α₀ : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : X₀ ∈ feasibleRegion p.N) :
    ∃! X : ℝ → EuclideanSpace ℝ (Fin 8),
      IsIncommensurateVolterraSolution (fun _ ↦ α₀) (fun _ ↦ covidVectorField p) X₀ X ∧
        ∀ t ≥ 0, X t ∈ feasibleRegion p.N ∧ totalPopulation (X t) = totalPopulation X₀ := by
  obtain ⟨X, hX_sol, hX_uniq⟩ :=
    existsUnique_global_covid_volterra_solution hp (fun _ ↦ hα0) (fun _ ↦ hα1) hX₀.1
  have hX0_eq : X 0 = X₀ := hX_sol.2.1 0 le_rfl
  have hinv : ∀ t ≥ 0, X t ∈ feasibleRegion p.N ∧ totalPopulation (X t) = totalPopulation X₀ := by
    intro t ht
    have hnn := covid_volterra_mem_nonnegOrthant hp (fun _ ↦ hα0) (fun _ ↦ hα1) hX₀.1 hX_sol t ht
    have hpop : totalPopulation (X t) = totalPopulation X₀ := by
      rw [← hX0_eq]
      refine totalPopulation_eq_of_commensurate_volterra p hα0 ⟨ht, le_rfl⟩ (hX_sol.restrict t).1
        fun i ↦ ?_
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v i) (hX_sol.2.2 t ht)
      simpa only [incommensurateVolterraOp_apply, hX0_eq] using hi
    exact ⟨⟨hnn, hpop.le.trans hX₀.2⟩, hpop⟩
  exact ⟨X, ⟨hX_sol, hinv⟩, fun Y hY ↦ hX_uniq Y hY.1⟩

/-- **Non-vacuity witness for the standing hypotheses of Theorem 4.1**:
there exist valid parameters $p$, incommensurate orders $\alpha_i \in (0, 1)$, a nonzero initial
state $X_0 \in \mathrm{feasibleRegion}\,p.N$, a positive horizon $T > 0$, and an unclamped
continuous Volterra solution $X$ of `covidVectorField p` on $[0, T]$. -/
theorem theorem4_1_standing_hypotheses_nonvacuous :
    ∃ (p : CovidParams) (α : Fin 8 → ℝ) (X₀ : EuclideanSpace ℝ (Fin 8)) (T : ℝ)
      (X : ℝ → EuclideanSpace ℝ (Fin 8)),
      p.IsValid ∧ (∀ i : Fin 8, α i ∈ Ioo 0 1) ∧ X₀ ∈ feasibleRegion p.N ∧ 0 ≤ T ∧
        IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T X ∧
        0 < T ∧ X₀ ≠ 0 := by
  obtain ⟨p, X₀, α, T, X, hp, hX₀, hsum₀, hα, hT, hsol, -⟩ :=
    errata_theorem4_1_concrete_incommensurate_exit
  have hX₀_ne : X₀ ≠ 0 := fun h0 ↦ by
    rw [h0, totalPopulation_def] at hsum₀
    simp only [PiLp.zero_apply, Finset.sum_const_zero] at hsum₀
    linarith [hp.N_pos]
  exact ⟨p, α, X₀, T, X, hp, hα, hX₀, hT.le, hsol, hT, hX₀_ne⟩

/-- **Disproof of incommensurate $\Omega$-invariance in Theorem 4.1**:
under all standing hypotheses ($p$ valid, $\alpha_i \in (0, 1)$, $X_0 \in
\mathrm{feasibleRegion}\,p.N$,
$T \ge 0$, and $X$ a continuous unclamped Volterra solution on $[0, T]$), forward invariance of
`feasibleRegion p.N` fails. -/
theorem theorem4_1_not_feasibleRegion_invariant :
    ¬ ∀ (p : CovidParams), p.IsValid →
      ∀ (α : Fin 8 → ℝ), (∀ i : Fin 8, α i ∈ Ioo 0 1) →
      ∀ (X₀ : EuclideanSpace ℝ (Fin 8)), X₀ ∈ feasibleRegion p.N →
      ∀ (T : ℝ), 0 ≤ T →
      ∀ (X : ℝ → EuclideanSpace ℝ (Fin 8)),
        IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T X →
        ∀ t ∈ Icc 0 T, X t ∈ feasibleRegion p.N := by
  intro hall
  obtain ⟨p, X₀, α, T, X, hp, hX₀, _, hα, hT, hsol, t, ht, _, hnot⟩ :=
    errata_theorem4_1_concrete_incommensurate_exit
  exact hnot (hall p hp α hα X₀ hX₀ T hT.le X hsol t ⟨ht.1.le, ht.2⟩)

/-! ### Section 4: Basic Reproduction Number $\mathcal{R}_0$, Next-Generation Matrices, and
Remark 1 -/

/-- Symptomatic contribution
$\mathcal{R}_{0, I} = \frac{\beta \rho_1 (\gamma_a l + \varpi_h)}{\varpi_h \varpi_i}$. -/
noncomputable def reproductionTermI (p : CovidParams) : ℝ :=
  p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI)
/-- Super-spreader contribution
$\mathcal{R}_{0, P} = \frac{\rho_2 (\beta \gamma_a l + \beta' \varpi_h)}{\varpi_h \varpi_p}$. -/
noncomputable def reproductionTermP (p : CovidParams) : ℝ :=
  p.ρ₂ * (p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP)
/-- Asymptomatic contribution
$\mathcal{R}_{0, A} = \frac{\beta'' (1 - \rho_1 - \rho_2)}{\delta_a}$. -/
noncomputable def reproductionTermA (p : CovidParams) : ℝ :=
  p.β'' * (1 - p.ρ₁ - p.ρ₂) / p.δa
/-- The basic reproduction number
$\mathcal{R}_0 = \frac{\beta \rho_1 (\gamma_a l + \varpi_h)}{\varpi_h \varpi_i} +
\frac{\rho_2 (\beta \gamma_a l + \beta' \varpi_h)}{\varpi_h \varpi_p} +
\frac{\beta'' (1 - \rho_1 - \rho_2)}{\delta_a}$. -/
noncomputable def basicReproductionNumber (p : CovidParams) : ℝ :=
  p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) +
    p.ρ₂ * (p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP) +
    p.β'' * (1 - p.ρ₁ - p.ρ₂) / p.δa
theorem basicReproductionNumber_def (p : CovidParams) :
    basicReproductionNumber p =
      p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) +
        p.ρ₂ * (p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP) +
        p.β'' * (1 - p.ρ₁ - p.ρ₂) / p.δa := rfl
theorem basicReproductionNumber_eq_add_three (p : CovidParams) :
    basicReproductionNumber p =
      reproductionTermI p + reproductionTermP p + reproductionTermA p := rfl

theorem reproductionTermI_pos {p : CovidParams} (hp : p.IsValid) : 0 < reproductionTermI p := by
  unfold reproductionTermI
  have := hp.β_pos; have := hp.ρ₁_pos; have := hp.γa_pos; have := hp.l_pos
  have := hp.varpiH_pos; have := hp.varpiI_pos; positivity
theorem reproductionTermP_pos {p : CovidParams} (hp : p.IsValid) : 0 < reproductionTermP p := by
  unfold reproductionTermP
  have := hp.ρ₂_pos; have := hp.β_pos; have := hp.β'_pos; have := hp.γa_pos; have := hp.l_pos
  have := hp.varpiH_pos; have := hp.varpiP_pos; positivity
theorem reproductionTermA_pos {p : CovidParams} (hp : p.IsValid) : 0 < reproductionTermA p := by
  unfold reproductionTermA
  have := hp.β''_pos; have := hp.one_sub_ρ_pos; have := hp.δa_pos; positivity
theorem basicReproductionNumber_pos {p : CovidParams} (hp : p.IsValid) :
    0 < basicReproductionNumber p := by
  rw [basicReproductionNumber_eq_add_three]
  linarith [reproductionTermI_pos hp, reproductionTermP_pos hp, reproductionTermA_pos hp]
/-- **Remark 1 (lines 538–547)**: for valid parameters $p$, the asymptomatic contribution strictly
increases $\mathcal{R}_0$ above $\mathcal{R}_{0, I} + \mathcal{R}_{0, P}$. -/
theorem basicReproductionNumber_gt_without_asymptomatic {p : CovidParams} (hp : p.IsValid) :
    reproductionTermI p + reproductionTermP p < basicReproductionNumber p := by
  rw [basicReproductionNumber_eq_add_three]; linarith [reproductionTermA_pos hp]

/-- The $5 \times 5$ new-infection matrix $F$ on $(E, I, P, A, H)$. -/
def nextGenF (p : CovidParams) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    if i = 0 then
      if j = 1 then p.β else if j = 2 then p.β'
      else if j = 3 then p.β'' else if j = 4 then p.l * p.β else 0
    else 0
/-- The $5 \times 5$ compartment transition matrix $V$ on $(E, I, P, A, H)$. -/
def nextGenV (p : CovidParams) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    if i = 0 then if j = 0 then p.κ else 0
    else if i = 1 then if j = 0 then -(p.κ * p.ρ₁) else if j = 1 then p.varpiI else 0
    else if i = 2 then if j = 0 then -(p.κ * p.ρ₂) else if j = 2 then p.varpiP else 0
    else if i = 3 then if j = 0 then -p.varpiE else if j = 3 then p.δa else 0
    else if j = 1 ∨ j = 2 then -p.γa else if j = 4 then p.varpiH else 0
/-- Explicit inverse matrix $V^{-1}$ of `nextGenV p`. -/
noncomputable def nextGenVInv (p : CovidParams) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    if i = 0 then if j = 0 then 1 / p.κ else 0
    else if i = 1 then if j = 0 then p.ρ₁ / p.varpiI else if j = 1 then 1 / p.varpiI else 0
    else if i = 2 then if j = 0 then p.ρ₂ / p.varpiP else if j = 2 then 1 / p.varpiP else 0
    else if i = 3 then if j = 0 then (1 - p.ρ₁ - p.ρ₂) / p.δa else if j = 3 then 1 / p.δa else 0
    else if j = 0 then p.γa * p.ρ₁ / (p.varpiI * p.varpiH) + p.γa * p.ρ₂ / (p.varpiP * p.varpiH)
    else if j = 1 then p.γa / (p.varpiI * p.varpiH)
    else if j = 2 then p.γa / (p.varpiP * p.varpiH)
    else if j = 4 then 1 / p.varpiH else 0

theorem nextGenV_mul_nextGenVInv (p : CovidParams) (hκ : p.κ ≠ 0) (hI : p.varpiI ≠ 0)
    (hP : p.varpiP ≠ 0) (hδa : p.δa ≠ 0) (hH : p.varpiH ≠ 0) :
    nextGenV p * nextGenVInv p = 1 := by
  ext i j; revert i j
  refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> {
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    simp only [nextGenV, nextGenVInv, Matrix.of_apply, Matrix.one_apply, CovidParams.varpiE_def,
      Fin.isValue, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte]
    field_simp [hκ, hI, hP, hδa, hH]; ring }
theorem nextGenVInv_mul_nextGenV (p : CovidParams) (hκ : p.κ ≠ 0) (hI : p.varpiI ≠ 0)
    (hP : p.varpiP ≠ 0) (hδa : p.δa ≠ 0) (hH : p.varpiH ≠ 0) :
    nextGenVInv p * nextGenV p = 1 := by
  ext i j; revert i j
  refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> {
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    simp only [nextGenV, nextGenVInv, Matrix.of_apply, Matrix.one_apply, CovidParams.varpiE_def,
      Fin.isValue, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte]
    field_simp [hκ, hI, hP, hδa, hH]; ring }
theorem det_nextGenV (p : CovidParams) :
    (nextGenV p).det = p.κ * p.varpiI * p.varpiP * p.δa * p.varpiH := by
  have htri : (nextGenV p).IsLowerTriangular := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
      intro hij <;> (try exact absurd hij (by decide)) <;> rfl
  rw [Matrix.det_of_isLowerTriangular (nextGenV p) htri, Fin.prod_univ_five]
  simp only [nextGenV, Matrix.of_apply, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte]
theorem inv_nextGenV_eq_nextGenVInv {p : CovidParams} (hp : p.IsValid) :
    (nextGenV p)⁻¹ = nextGenVInv p :=
  Matrix.inv_eq_right_inv
    (nextGenV_mul_nextGenVInv p hp.κ_pos.ne' hp.varpiI_pos.ne' hp.varpiP_pos.ne' hp.δa_pos.ne'
      hp.varpiH_pos.ne')

/-- For valid parameters $p$, the new-infection matrix `nextGenF p` is entrywise nonnegative. -/
theorem nextGenF_isEntrywiseNonneg {p : CovidParams} (hp : p.IsValid) :
    (nextGenF p).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]
  have := hp.β_pos; have := hp.β'_pos; have := hp.β''_pos; have := hp.l_pos
  refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
    simp only [nextGenF, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> positivity

/-- For valid parameters $p$, the transition matrix `nextGenV p` is a Z-matrix. -/
theorem nextGenV_isZMatrix {p : CovidParams} (hp : p.IsValid) :
    (nextGenV p).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  have hκ := hp.κ_pos; have hρ₁ := hp.ρ₁_pos; have hρ₂ := hp.ρ₂_pos
  have hve := hp.varpiE_pos; have hγa := hp.γa_pos
  refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
    intro hij <;> (try exact absurd rfl hij) <;>
    simp only [nextGenV, Matrix.of_apply, Fin.isValue, Fin.reduceEq, or_self, or_true, true_or,
      ↓reduceIte] <;> nlinarith

/-- For valid parameters $p$, the explicit inverse `nextGenVInv p` is entrywise nonnegative. -/
theorem nextGenVInv_isEntrywiseNonneg {p : CovidParams} (hp : p.IsValid) :
    (nextGenVInv p).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]
  have := hp.κ_pos; have := hp.ρ₁_pos; have := hp.ρ₂_pos; have := hp.one_sub_ρ_pos
  have := hp.γa_pos; have := hp.δa_pos
  have := hp.varpiI_pos; have := hp.varpiP_pos; have := hp.varpiH_pos
  refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
    simp only [nextGenVInv, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> positivity

/-- For valid parameters $p$, `nextGenV p` is a nonsingular M-matrix in the canonical
`PaperLib.LinearAlgebra.Matrix.MMatrix` sense. -/
theorem nextGenV_isNonsingularMMatrix {p : CovidParams} (hp : p.IsValid) :
    (nextGenV p).IsNonsingularMMatrix := by
  rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg]
  have hunit : IsUnit (nextGenV p) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_nextGenV]
    have := hp.κ_pos; have := hp.varpiI_pos; have := hp.varpiP_pos
    have := hp.δa_pos; have := hp.varpiH_pos
    exact isUnit_iff_ne_zero.mpr (by positivity)
  refine ⟨nextGenV_isZMatrix hp, hunit, ?_⟩
  rw [inv_nextGenV_eq_nextGenVInv hp]
  exact nextGenVInv_isEntrywiseNonneg hp

/-- **Infected-block Jacobian identity at $DFE$**: restricting the linearized operator
$A_1 + A_2$ (the Jacobian of `covidVectorField p` at $DFE = (N, 0, \dots, 0)$) to the five
infected compartments $(E, I, P, A, H)$ (indices $1, 2, 3, 4, 5$) yields exactly
`nextGenF p - nextGenV p`. -/
theorem infectedBlock_matrixA1_add_matrixA2_eq_nextGenF_sub_nextGenV (p : CovidParams)
    (i j : Fin 5) :
    (matrixA1 p + matrixA2 p) i.succ.castSucc.castSucc j.succ.castSucc.castSucc =
      (nextGenF p - nextGenV p) i j := by
  revert i j
  refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> {
    simp only [Matrix.add_apply, Matrix.sub_apply, matrixA1_apply, matrixA2_apply, nextGenF,
      nextGenV, Matrix.of_apply, Fin.isValue, Fin.reduceSucc, Fin.reduceCastSucc, Fin.reduceEq,
      or_self, or_true, true_or, ↓reduceIte]
    ring }

/-- The $5 \times 5$ next-generation matrix $K = F V^{-1}$. -/
noncomputable def nextGenMatrix (p : CovidParams) : Matrix (Fin 5) (Fin 5) ℝ :=
  nextGenF p * nextGenVInv p
theorem nextGenMatrix_eq_mul_inv {p : CovidParams} (hp : p.IsValid) :
    nextGenMatrix p = nextGenF p * (nextGenV p)⁻¹ := by
  rw [nextGenMatrix, inv_nextGenV_eq_nextGenVInv hp]
/-- For valid parameters $p$, `nextGenMatrix p` coincides with the canonical
`Matrix.nextGenerationMatrix (nextGenF p) (nextGenV p)`. -/
theorem nextGenerationMatrix_eq_nextGenMatrix {p : CovidParams} (hp : p.IsValid) :
    Matrix.nextGenerationMatrix (nextGenF p) (nextGenV p) = nextGenMatrix p := by
  rw [Matrix.nextGenerationMatrix_def, nextGenMatrix_eq_mul_inv hp]

theorem nextGenMatrix_zero_zero (p : CovidParams) (hH : p.varpiH ≠ 0) :
    nextGenMatrix p 0 0 = basicReproductionNumber p := by
  rw [nextGenMatrix, Matrix.mul_apply, Fin.sum_univ_five, basicReproductionNumber_def]
  simp only [nextGenF, nextGenVInv, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have h1 : p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiH * p.varpiI) =
      p.β * p.ρ₁ * p.γa * p.l / (p.varpiH * p.varpiI) +
        (p.β * p.ρ₁ * p.varpiH) / (p.varpiI * p.varpiH) := by ring
  have h2 : p.ρ₂ * (p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiH * p.varpiP) =
      p.ρ₂ * p.β * p.γa * p.l / (p.varpiH * p.varpiP) +
        (p.ρ₂ * p.β' * p.varpiH) / (p.varpiP * p.varpiH) := by ring
  rw [h1, h2, mul_div_mul_right _ _ hH, mul_div_mul_right _ _ hH]; ring
theorem nextGenMatrix_of_ne_zero (p : CovidParams) {i : Fin 5} (hi : i ≠ 0) (j : Fin 5) :
    nextGenMatrix p i j = 0 := by
  rw [nextGenMatrix, Matrix.mul_apply, Fin.sum_univ_five]; simp [nextGenF, hi]
theorem trace_nextGenMatrix (p : CovidParams) (hH : p.varpiH ≠ 0) :
    (nextGenMatrix p).trace = basicReproductionNumber p := by
  rw [Matrix.trace, Fin.sum_univ_five]
  simp only [Matrix.diag_apply, nextGenMatrix_zero_zero p hH,
    nextGenMatrix_of_ne_zero p (by decide : (1 : Fin 5) ≠ 0),
    nextGenMatrix_of_ne_zero p (by decide : (2 : Fin 5) ≠ 0),
    nextGenMatrix_of_ne_zero p (by decide : (3 : Fin 5) ≠ 0),
    nextGenMatrix_of_ne_zero p (by decide : (4 : Fin 5) ≠ 0), add_zero]

/-- **Theorem 4.2 (`\label{ro}`, lines 503–536) via canonical `Matrix.nextGenerationNumber`**:
for valid parameters $p$, the van den Driessche–Watmough next-generation reproduction number
`Matrix.nextGenerationNumber (nextGenF p) (nextGenV p)` (the complex spectral radius
$\rho(F V^{-1})$) equals `basicReproductionNumber p`. -/
theorem nextGenerationNumber_eq_basicReproductionNumber {p : CovidParams} (hp : p.IsValid) :
    Matrix.nextGenerationNumber (nextGenF p) (nextGenV p) = basicReproductionNumber p := by
  rw [Matrix.nextGenerationNumber_eq_of_row_support (i₀ := 0) (nextGenF_isEntrywiseNonneg hp)
      (nextGenV_isNonsingularMMatrix hp) (fun i hi j ↦ by simp [nextGenF, hi]),
    inv_nextGenV_eq_nextGenVInv hp]
  have hmul : ∑ j : Fin 5, nextGenF p 0 j * nextGenVInv p j 0 = nextGenMatrix p 0 0 := rfl
  rw [hmul, nextGenMatrix_zero_zero p hp.varpiH_pos.ne']

/-- The canonical complex Perron root / spectral radius `Matrix.perronRoot (nextGenMatrix p)`
equals `basicReproductionNumber p`. -/
theorem perronRoot_nextGenMatrix_eq_basicReproductionNumber {p : CovidParams} (hp : p.IsValid) :
    Matrix.perronRoot (nextGenMatrix p) = basicReproductionNumber p := by
  rw [← nextGenerationMatrix_eq_nextGenMatrix hp, ← Matrix.nextGenerationNumber_eq_perronRoot,
    nextGenerationNumber_eq_basicReproductionNumber hp]

/-- **van den Driessche–Watmough local stability threshold**: for valid parameters $p$, the
infected-compartment linearized Jacobian `nextGenF p - nextGenV p` at $DFE$ is Hurwitz stable
(all complex eigenvalues have strictly negative real part) if and only if
`basicReproductionNumber p < 1`. -/
theorem isHurwitzStable_nextGenF_sub_nextGenV_iff {p : CovidParams} (hp : p.IsValid) :
    (nextGenF p - nextGenV p).IsHurwitzStable ↔ basicReproductionNumber p < 1 := by
  rw [Matrix.isHurwitzStable_sub_iff_nextGenerationNumber_lt_one (nextGenF_isEntrywiseNonneg hp)
    (nextGenV_isNonsingularMMatrix hp), nextGenerationNumber_eq_basicReproductionNumber hp]

/-- **Supercritical instability ($\mathcal{R}_0 > 1$)**: if `1 < basicReproductionNumber p`, then
`nextGenF p - nextGenV p` has a strictly positive real eigenvalue equal to its spectral bound and
is not Hurwitz stable. -/
theorem exists_pos_real_eigenvalue_nextGenF_sub_nextGenV_of_R0_gt_one {p : CovidParams}
    (hp : p.IsValid) (hR0 : 1 < basicReproductionNumber p) :
    0 < Matrix.spectralBound (nextGenF p - nextGenV p) ∧
      Polynomial.aeval (Matrix.spectralBound (nextGenF p - nextGenV p) : ℂ)
        (nextGenF p - nextGenV p).charpoly = 0 ∧
      ¬ (nextGenF p - nextGenV p).IsHurwitzStable := by
  have hgt : 1 < Matrix.nextGenerationNumber (nextGenF p) (nextGenV p) := by
    rwa [nextGenerationNumber_eq_basicReproductionNumber hp]
  have h1 := Matrix.exists_pos_real_eigenvalue_sub_of_one_lt_nextGenerationNumber
    (nextGenF_isEntrywiseNonneg hp) (nextGenV_isNonsingularMMatrix hp) hgt
  refine ⟨h1.1, h1.2.1, ?_⟩
  rw [isHurwitzStable_nextGenF_sub_nextGenV_iff hp]; linarith

/-- **Eigenvalue characterization of the next-generation matrix $F V^{-1}$**: for valid parameters
$p$, a scalar $\mu \in \mathbb{R}$ is an eigenvalue of `nextGenMatrix p` if and only if
$\mu = \mathcal{R}_0$ or $\mu = 0$. -/
theorem isEigenvalue_nextGenMatrix_iff {p : CovidParams} (hp : p.IsValid) (μ : ℝ) :
    (∃ v : Fin 5 → ℝ, v ≠ 0 ∧ (nextGenMatrix p).mulVec v = μ • v) ↔
      μ = basicReproductionNumber p ∨ μ = 0 := by
  have h00 := nextGenMatrix_zero_zero p hp.varpiH_pos.ne'
  constructor
  · rintro ⟨v, hv_ne, hv_eq⟩
    by_cases hμ : μ = 0
    · exact Or.inr hμ
    · left
      have hvi_zero : ∀ i : Fin 5, i ≠ 0 → v i = 0 := fun i hi ↦ by
        have hrow := congrFun hv_eq i
        simp only [Matrix.mulVec, dotProduct, nextGenMatrix_of_ne_zero p hi, zero_mul,
          Finset.sum_const_zero, Pi.smul_apply, smul_eq_mul] at hrow
        exact (mul_eq_zero.mp hrow.symm).resolve_left hμ
      have hv0_ne : v 0 ≠ 0 := fun hv0 ↦ hv_ne <| by
        ext i; revert i
        exact forall_fin5 hv0 (hvi_zero 1 (by decide)) (hvi_zero 2 (by decide))
          (hvi_zero 3 (by decide)) (hvi_zero 4 (by decide))
      have hrow0 := congrFun hv_eq 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        hvi_zero 1 (by decide), hvi_zero 2 (by decide), hvi_zero 3 (by decide),
        hvi_zero 4 (by decide), mul_zero, add_zero, h00, Pi.smul_apply, smul_eq_mul] at hrow0
      exact mul_right_cancel₀ hv0_ne hrow0.symm
  · rintro (rfl | rfl)
    · let e₀ : Fin 5 → ℝ := fun k ↦ if k = 0 then 1 else 0
      refine ⟨e₀, fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
      ext i; revert i; refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · simp [Matrix.mulVec, dotProduct, e₀, h00]
      · simp [Matrix.mulVec, dotProduct, nextGenMatrix_of_ne_zero p (by decide : (1 : Fin 5) ≠ 0),
          e₀]
      · simp [Matrix.mulVec, dotProduct, nextGenMatrix_of_ne_zero p (by decide : (2 : Fin 5) ≠ 0),
          e₀]
      · simp [Matrix.mulVec, dotProduct, nextGenMatrix_of_ne_zero p (by decide : (3 : Fin 5) ≠ 0),
          e₀]
      · simp [Matrix.mulVec, dotProduct, nextGenMatrix_of_ne_zero p (by decide : (4 : Fin 5) ≠ 0),
          e₀]
    · let v : Fin 5 → ℝ := fun k ↦
        if k = 3 then nextGenMatrix p 0 4 else if k = 4 then -nextGenMatrix p 0 3 else 0
      have h04_pos : 0 < nextGenMatrix p 0 4 := by
        rw [nextGenMatrix, Matrix.mul_apply, Fin.sum_univ_five]
        simp only [nextGenF, nextGenVInv, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          mul_zero, zero_add]
        have := hp.l_pos; have := hp.β_pos; have := hp.varpiH_pos; positivity
      refine ⟨v, fun hv ↦ h04_pos.ne' (congrFun hv 3), ?_⟩
      ext i; revert i; refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, v, Pi.smul_apply, zero_smul,
          Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
      · simp [Matrix.mulVec, dotProduct, nextGenMatrix_of_ne_zero p (by decide : (1 : Fin 5) ≠ 0)]
      · simp [Matrix.mulVec, dotProduct, nextGenMatrix_of_ne_zero p (by decide : (2 : Fin 5) ≠ 0)]
      · simp [Matrix.mulVec, dotProduct, nextGenMatrix_of_ne_zero p (by decide : (3 : Fin 5) ≠ 0)]
      · simp [Matrix.mulVec, dotProduct, nextGenMatrix_of_ne_zero p (by decide : (4 : Fin 5) ≠ 0)]

/-- **Real-eigenvalue spectral radius characterization of $\mathcal{R}_0$**: for valid parameters
$p$, `basicReproductionNumber p` is an eigenvalue of `nextGenMatrix p`, and every real eigenvalue
$\mu$ of `nextGenMatrix p` satisfies $|\mu| \le \mathcal{R}_0$. -/
theorem spectralRadius_nextGenMatrix_eq_basicReproductionNumber {p : CovidParams}
    (hp : p.IsValid) :
    (∃ v : Fin 5 → ℝ, v ≠ 0 ∧ (nextGenMatrix p).mulVec v = basicReproductionNumber p • v) ∧
      ∀ μ : ℝ, (∃ v : Fin 5 → ℝ, v ≠ 0 ∧ (nextGenMatrix p).mulVec v = μ • v) →
        |μ| ≤ basicReproductionNumber p := by
  refine ⟨(isEigenvalue_nextGenMatrix_iff hp (basicReproductionNumber p)).mpr (Or.inl rfl),
    fun μ hμ ↦ ?_⟩
  rcases (isEigenvalue_nextGenMatrix_iff hp μ).mp hμ with rfl | rfl
  · rw [abs_of_pos (basicReproductionNumber_pos hp)]
  · rw [abs_zero]; exact (basicReproductionNumber_pos hp).le

end Papers.arxiv_2501_03428
