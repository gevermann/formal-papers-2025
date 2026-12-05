module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihan Wang, Vladimir Shikhman, "Ramsey
   model of optimal growth with Allee effect", arXiv:2509.14876v1,
   https://arxiv.org/abs/2509.14876v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14876.Model
public import Papers.arxiv_2509_14876.EquilibriumDichotomy

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_14876.AlleePopulation

/-!
# Ramsey Optimal Growth with Allee Effect: Comparative Statics and Ratio ODE

Equilibrium comparative statics across Allee population regimes and transformed `(z, x)` ratio ODE
analysis from Section 3.3 of Wang and Shikhman (`arXiv:2509.14876v1`), proved in generalized
`_of_exists` form and specialized to Inada production functions.

## Source correspondence

* `AIMS_template.tex`: Section 3.3 (comparative statics across
  Allee regimes, eq., Corollary 3.6, and the `D_x` and `h'(k)` formulas).
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2509_14876

/-! ## Equilibrium Capital and Consumption Comparisons Across Allee Regimes -/

/-- **Case I Equilibrium Capital Comparison (existence form)**:
Assuming Solow steady states exist at `n_inf = -A.r` and `n_inf = 0`, Solow steady-state capital
is strictly higher under diminishing (`n_inf = -A.r`) than stabilizing (`n_inf = 0`) population. -/
theorem caseI_capital_lt_of_exists
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    (hexS_r : ∃ k₀ > 0, perCapitaOutput P k₀ / k₀ = R.δ + (-A.r))
    (hexS_0 : ∃ k₀ > 0, perCapitaOutput P k₀ / k₀ = R.δ + 0) :
    solowSteadyState P R.δ 0 < solowSteadyState P R.δ (-A.r) :=
  solowSteadyState_lt_of_lt P hexS_r hexS_0 (neg_lt_zero.mpr A.r_pos)

/-- **Case I Equilibrium Capital Comparison**:
Under Inada conditions and `A.r < R.δ`, Solow steady-state capital is strictly higher when the
population diminishes (`n_inf = -A.r`) than when it stabilizes (`n_inf = 0`). -/
theorem caseI_capital_lt
    {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} (hrδ : A.r < R.δ) :
    solowSteadyState P R.δ 0 < solowSteadyState P R.δ (-A.r) :=
  caseI_capital_lt_of_exists
    ⟨_, solowSteadyState_spec P hIn (by linarith)⟩
    ⟨_, solowSteadyState_spec P hIn (by linarith [R.δ_pos])⟩

/-- **Case II Equilibrium Capital Comparison (existence form)**:
Assuming modified golden-rule steady states exist at `n_inf = -A.r` and `n_inf = 0`, Case II
steady-state capital is strictly higher for `n_inf = -A.r` than for `n_inf = 0`. -/
theorem caseII_capital_lt_of_exists
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    (hexR_r : ∃ k₀ > 0, deriv (perCapitaOutput P) k₀ = R.ρ + R.δ + (-A.r))
    (hexR_0 : ∃ k₀ > 0, deriv (perCapitaOutput P) k₀ = R.ρ + R.δ + 0) :
    ramseySteadyState P R.ρ R.δ 0 < ramseySteadyState P R.ρ R.δ (-A.r) :=
  ramseySteadyState_lt_of_lt P hexR_r hexR_0 (neg_lt_zero.mpr A.r_pos)

/-- **Case II Equilibrium Capital Comparison**:
Under Inada conditions and `A.r < R.δ`, modified golden-rule steady-state capital per labour is
strictly higher when the population diminishes (`n_inf = -A.r`) than when it stabilizes (`0`). -/
theorem caseII_capital_lt
    {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} (hrδ : A.r < R.δ) :
    ramseySteadyState P R.ρ R.δ 0 < ramseySteadyState P R.ρ R.δ (-A.r) :=
  caseII_capital_lt_of_exists
    ⟨_, ramseySteadyState_spec P hIn (by linarith [R.ρ_pos])⟩
    ⟨_, ramseySteadyState_spec P hIn (by linarith [R.ρ_pos, R.δ_pos])⟩

/-- **Quantitative Lower Bound on Case II Consumption Difference `D_c` (existence form)**:
Assuming modified golden-rule steady states exist at `n_inf = -A.r` and `n_inf = 0`,
`R.ρ * (k_neg_r - k_zero) + A.r * k_zero ≤ c_neg_r - c_zero`. -/
theorem caseII_consumption_diff_ge_of_exists
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    (hexR_r : ∃ k₀ > 0, deriv (perCapitaOutput P) k₀ = R.ρ + R.δ + (-A.r))
    (hexR_0 : ∃ k₀ > 0, deriv (perCapitaOutput P) k₀ = R.ρ + R.δ + 0) :
    let k_neg_r := ramseySteadyState P R.ρ R.δ (-A.r)
    let k_zero := ramseySteadyState P R.ρ R.δ 0
    let c_neg_r := perCapitaOutput P k_neg_r - (R.δ - A.r) * k_neg_r
    let c_zero := perCapitaOutput P k_zero - R.δ * k_zero
    R.ρ * (k_neg_r - k_zero) + A.r * k_zero ≤ c_neg_r - c_zero := by
  intro k_neg_r k_zero c_neg_r c_zero
  have hspec_r := ramseySteadyState_spec_of_exists P hexR_r
  have hspec_0 := ramseySteadyState_spec_of_exists P hexR_0
  have hk_lt : k_zero < k_neg_r := caseII_capital_lt_of_exists hexR_r hexR_0
  have hk0_pos : 0 < k_zero := hspec_0.1
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (perCapitaOutput P) hk_lt
    ((continuousOn_perCapitaOutput P).mono fun _ hx ↦ hk0_pos.le.trans hx.1)
    (fun x hx ↦ (hasDerivAt_perCapitaOutput P (hk0_pos.trans hx.1)).differentiableAt
      |>.differentiableWithinAt)
  have hderiv_lt : deriv (perCapitaOutput P) k_neg_r < deriv (perCapitaOutput P) ξ :=
    strictAntiOn_deriv_perCapitaOutput P (hk0_pos.trans hξ.1) hspec_r.1 hξ.2
  have hf_diff : perCapitaOutput P k_neg_r - perCapitaOutput P k_zero =
      deriv (perCapitaOutput P) ξ * (k_neg_r - k_zero) := by
    rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hk_lt).ne']
  have hmul_le := mul_le_mul_of_nonneg_right hderiv_lt.le (sub_pos.mpr hk_lt).le
  change R.ρ * (k_neg_r - k_zero) + A.r * k_zero ≤
    (perCapitaOutput P k_neg_r - (R.δ - A.r) * k_neg_r) - (perCapitaOutput P k_zero - R.δ * k_zero)
  nlinarith [hspec_r.2]

/-- **Quantitative Lower Bound on Case II Consumption Difference `D_c`**:
Under Inada conditions and `A.r < R.δ`, steady-state consumption difference satisfies
`R.ρ * (k_neg_r - k_zero) + A.r * k_zero ≤ c_neg_r - c_zero`. -/
theorem caseII_consumption_diff_ge
    {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} (hrδ : A.r < R.δ) :
    let k_neg_r := ramseySteadyState P R.ρ R.δ (-A.r)
    let k_zero := ramseySteadyState P R.ρ R.δ 0
    let c_neg_r := perCapitaOutput P k_neg_r - (R.δ - A.r) * k_neg_r
    let c_zero := perCapitaOutput P k_zero - R.δ * k_zero
    R.ρ * (k_neg_r - k_zero) + A.r * k_zero ≤ c_neg_r - c_zero :=
  caseII_consumption_diff_ge_of_exists
    ⟨_, ramseySteadyState_spec P hIn (by linarith [R.ρ_pos])⟩
    ⟨_, ramseySteadyState_spec P hIn (by linarith [R.ρ_pos, R.δ_pos])⟩

/-- **Case II Equilibrium Consumption Comparison (existence form)**:
Assuming modified golden-rule steady states exist at `n_inf = -A.r` and `n_inf = 0`, Case II
steady-state consumption per labour is strictly higher for `n_inf = -A.r` than for `0`. -/
theorem caseII_consumption_lt_of_exists
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    (hexR_r : ∃ k₀ > 0, deriv (perCapitaOutput P) k₀ = R.ρ + R.δ + (-A.r))
    (hexR_0 : ∃ k₀ > 0, deriv (perCapitaOutput P) k₀ = R.ρ + R.δ + 0) :
    let k_neg_r := ramseySteadyState P R.ρ R.δ (-A.r)
    let k_zero := ramseySteadyState P R.ρ R.δ 0
    perCapitaOutput P k_zero - R.δ * k_zero <
      perCapitaOutput P k_neg_r - (R.δ - A.r) * k_neg_r := by
  intro k_neg_r k_zero
  have hge := caseII_consumption_diff_ge_of_exists hexR_r hexR_0
  dsimp only at hge
  have hk_lt : k_zero < k_neg_r := caseII_capital_lt_of_exists hexR_r hexR_0
  have hk0_pos : 0 < k_zero := (ramseySteadyState_spec_of_exists P hexR_0).1
  have hpos : 0 < R.ρ * (k_neg_r - k_zero) + A.r * k_zero :=
    add_pos (mul_pos R.ρ_pos (sub_pos.mpr hk_lt)) (mul_pos A.r_pos hk0_pos)
  linarith

/-- **Case II Equilibrium Consumption Comparison**:
Under Inada conditions and `A.r < R.δ`, steady-state consumption per labour is strictly higher
when the population diminishes (`n_inf = -A.r`) than when it stabilizes (`n_inf = 0`). -/
theorem caseII_consumption_lt
    {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} (hrδ : A.r < R.δ) :
    let k_neg_r := ramseySteadyState P R.ρ R.δ (-A.r)
    let k_zero := ramseySteadyState P R.ρ R.δ 0
    perCapitaOutput P k_zero - R.δ * k_zero <
      perCapitaOutput P k_neg_r - (R.δ - A.r) * k_neg_r :=
  caseII_consumption_lt_of_exists
    ⟨_, ramseySteadyState_spec P hIn (by linarith [R.ρ_pos])⟩
    ⟨_, ramseySteadyState_spec P hIn (by linarith [R.ρ_pos, R.δ_pos])⟩

/-! ## Transformed `(z, x)` Ratio ODE System and Limiting Ratio Analysis -/

/-- **Output-to-Capital Share ODE for `z(t) = k(t) / f(k(t))`**:
Along a solution `(k, c, L)` of the Ramsey–Allee ODE on `[0, ∞)`, for every `t > 0`,
`z'(t) = z(t) * (1 - f'(k(t)) * z(t)) * (z(t)⁻¹ - (δ + n(t)) - c(t) / k(t))`. -/
theorem hasDerivAt_outputCapitalRatio
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    let z : ℝ → ℝ := fun s ↦ k s / perCapitaOutput P (k s)
    HasDerivAt z
      (z t * (1 - deriv (perCapitaOutput P) (k t) * z t) *
        ((z t)⁻¹ - (R.δ + alleeGrowthRate A (L t)) - c t / k t)) t := by
  intro z
  rcases (isRamseyAlleeSolOn_iff P R A k c L 0).mp hsol with ⟨_, _, _, hk_pos, _, hk', _⟩
  have hkt_pos : 0 < k t := hk_pos t ht.le
  have hfkt_pos : 0 < perCapitaOutput P (k t) := perCapitaOutput_pos P hkt_pos
  have hf_deriv : HasDerivAt (fun s ↦ perCapitaOutput P (k s))
      (deriv (perCapitaOutput P) (k t) *
        (perCapitaOutput P (k t) - (R.δ + alleeGrowthRate A (L t)) * k t - c t)) t :=
    (hasDerivAt_perCapitaOutput P hkt_pos).comp t (hk' t ht)
  refine ((hk' t ht).div hf_deriv hfkt_pos.ne').congr_deriv ?_
  have hkt_ne : k t ≠ 0 := hkt_pos.ne'
  have hfkt_ne : perCapitaOutput P (k t) ≠ 0 := hfkt_pos.ne'
  dsimp only [z]
  rw [inv_div]
  generalize perCapitaOutput P (k t) = f at hfkt_ne ⊢
  generalize deriv (perCapitaOutput P) (k t) = f'
  generalize alleeGrowthRate A (L t) = n
  field_simp [hkt_ne, hfkt_ne]

/-- **Consumption-to-Capital Ratio ODE for `x(t) = c(t) / k(t)`**:
Along a solution `(k, c, L)` of the Ramsey–Allee ODE on `[0, ∞)` with `0 < c t`, for every
`t > 0`, `x'(t) = x(t) * ((σ * f'(k(t)) - z(t)⁻¹) + (1 - σ) * (δ + n(t)) - σ * ρ + x(t))`. -/
theorem hasDerivAt_consumptionCapitalRatio
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) (hct : 0 < c t) :
    HasDerivAt (fun s ↦ c s / k s)
      ((c t / k t) *
        ((R.σ * deriv (perCapitaOutput P) (k t) - (k t / perCapitaOutput P (k t))⁻¹) +
          (1 - R.σ) * (R.δ + alleeGrowthRate A (L t)) - R.σ * R.ρ + c t / k t)) t := by
  rcases (isRamseyAlleeSolOn_iff P R A k c L 0).mp hsol with ⟨_, _, _, hk_pos, _, hk', hc'⟩
  have hkt_ne : k t ≠ 0 := (hk_pos t ht.le).ne'
  refine ((hc' t ht).div (hk' t ht) hkt_ne).congr_deriv ?_
  rw [inv_div]
  generalize perCapitaOutput P (k t) = f
  generalize deriv (perCapitaOutput P) (k t) = f'
  generalize alleeGrowthRate A (L t) = n
  field_simp [hkt_ne, hct.ne']
  ring

/-- **Direct Algebraic Recovery of Case II Steady State from the `(z, x)` Ratio ODE**:
At any positive steady state `(z_inf, x_inf)` with `z_inf = k_inf / f(k_inf)`, concavity yields
`f'(k_inf) * z_inf < 1`, `(z_inf)⁻¹ - (δ + n_inf) - x_inf = 0`, `f'(k_inf) = ρ + δ + n_inf`,
`x_inf = f(k_inf) / k_inf - (δ + n_inf)`, and `ρ < x_inf`. -/
theorem steadyState_equilibrium_of_ratioODE
    (P : NeoclassicalProduction) (R : RamseyParams) {n_inf k_inf x_inf z_inf : ℝ}
    (hk_pos : 0 < k_inf)
    (hz_eq : z_inf = k_inf / perCapitaOutput P k_inf)
    (heq1 : (1 - deriv (perCapitaOutput P) k_inf * z_inf) *
      ((z_inf)⁻¹ - (R.δ + n_inf) - x_inf) = 0)
    (heq2 : (R.σ * deriv (perCapitaOutput P) k_inf - (z_inf)⁻¹) +
      (1 - R.σ) * (R.δ + n_inf) - R.σ * R.ρ + x_inf = 0) :
    deriv (perCapitaOutput P) k_inf * z_inf < 1 ∧
      (z_inf)⁻¹ - (R.δ + n_inf) - x_inf = 0 ∧
      deriv (perCapitaOutput P) k_inf = R.ρ + R.δ + n_inf ∧
      x_inf = perCapitaOutput P k_inf / k_inf - (R.δ + n_inf) ∧
      R.ρ < x_inf := by
  have hf_pos : 0 < perCapitaOutput P k_inf := perCapitaOutput_pos P hk_pos
  have hlt_div := deriv_perCapitaOutput_lt_div P hk_pos
  have hprod_lt : deriv (perCapitaOutput P) k_inf * z_inf < 1 := by
    rw [hz_eq, ← mul_div_assoc, div_lt_one hf_pos]
    exact (lt_div_iff₀ hk_pos).mp hlt_div
  have hfac2_zero : (z_inf)⁻¹ - (R.δ + n_inf) - x_inf = 0 :=
    (mul_eq_zero.mp heq1).resolve_left (sub_ne_zero.mpr hprod_lt.ne')
  have hz_inv : (z_inf)⁻¹ = perCapitaOutput P k_inf / k_inf := by rw [hz_eq, inv_div]
  have hx_eq : x_inf = perCapitaOutput P k_inf / k_inf - (R.δ + n_inf) := by linarith
  have hσ_mul : R.σ * (deriv (perCapitaOutput P) k_inf - (R.ρ + R.δ + n_inf)) = 0 := by
    linarith
  have hderiv_eq : deriv (perCapitaOutput P) k_inf = R.ρ + R.δ + n_inf :=
    sub_eq_zero.mp ((mul_eq_zero.mp hσ_mul).resolve_left R.σ_pos.ne')
  exact ⟨hprod_lt, hfac2_zero, hderiv_eq, hx_eq, by linarith⟩

private theorem ratioODE_steadyState_equations_of_tendsto
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    (hc0 : 0 < c 0)
    {k_inf : ℝ} (hk_pos : 0 < k_inf) (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    let n_inf : ℝ := if L 0 < A.N then -A.r else 0
    let c_inf : ℝ := perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf
    let x_inf : ℝ := c_inf / k_inf
    let z_inf : ℝ := k_inf / perCapitaOutput P k_inf
    Tendsto c atTop (𝓝 c_inf) → 0 < c_inf →
      (∀ t ∈ Ici (0 : ℝ), 0 < c t) ∧
        Tendsto (fun t ↦ c t / k t) atTop (𝓝 x_inf) ∧
        Tendsto (fun t ↦ k t / perCapitaOutput P (k t)) atTop (𝓝 z_inf) ∧
        (1 - deriv (perCapitaOutput P) k_inf * z_inf) *
          ((z_inf)⁻¹ - (R.δ + n_inf) - x_inf) = 0 ∧
        (R.σ * deriv (perCapitaOutput P) k_inf - (z_inf)⁻¹) +
          (1 - R.σ) * (R.δ + n_inf) - R.σ * R.ρ + x_inf = 0 := by
  intro n_inf c_inf x_inf z_inf hc_lim hc_inf_pos
  rcases (isRamseyAlleeSolOn_iff P R A k c L 0).mp hsol with ⟨hL, hkC, hcC, hk_on_pos, _, _, _⟩
  have hn_lim := tendsto_alleeGrowthRate_of_isAlleePopulationOn hL
  have hc_on_pos : ∀ t ∈ Ici (0 : ℝ), 0 < c t := fun t ht ↦ by
    rw [consumption_eq_mul_exp_integral hsol ht]
    exact mul_pos hc0 (Real.exp_pos _)
  have hfkt_pos : 0 < perCapitaOutput P k_inf := perCapitaOutput_pos P hk_pos
  have hz_pos : 0 < z_inf := div_pos hk_pos hfkt_pos
  have hx_pos : 0 < x_inf := div_pos hc_inf_pos hk_pos
  let x : ℝ → ℝ := fun t ↦ c t / k t
  let z : ℝ → ℝ := fun t ↦ k t / perCapitaOutput P (k t)
  have hxC : ContinuousOn x (Ici 0) := hcC.div hkC fun t ht ↦ (hk_on_pos t ht).ne'
  have hzC : ContinuousOn z (Ici 0) :=
    hkC.div (fun t ht ↦ ((continuousOn_perCapitaOutput P).continuousAt
      (Ici_mem_nhds (hk_on_pos t ht))).comp_continuousWithinAt (hkC t ht))
      fun t ht ↦ (perCapitaOutput_pos P (hk_on_pos t ht)).ne'
  have hf_lim : Tendsto (fun t ↦ perCapitaOutput P (k t)) atTop (𝓝 (perCapitaOutput P k_inf)) :=
    ((continuousOn_perCapitaOutput P).continuousAt (Ici_mem_nhds hk_pos)).tendsto.comp hk_lim
  have hx_lim : Tendsto x atTop (𝓝 x_inf) := hc_lim.div hk_lim hk_pos.ne'
  have hz_lim : Tendsto z atTop (𝓝 z_inf) := hk_lim.div hf_lim hfkt_pos.ne'
  have hderiv_lim : Tendsto (fun t ↦ deriv (perCapitaOutput P) (k t)) atTop
      (𝓝 (deriv (perCapitaOutput P) k_inf)) :=
    (hasDerivAt_deriv_perCapitaOutput P hk_pos).continuousAt.tendsto.comp hk_lim
  let z' : ℝ → ℝ := fun t ↦
    z t * (1 - deriv (perCapitaOutput P) (k t) * z t) *
      ((z t)⁻¹ - (R.δ + alleeGrowthRate A (L t)) - x t)
  have hz'_lim : Tendsto z' atTop
      (𝓝 (z_inf * (1 - deriv (perCapitaOutput P) k_inf * z_inf) *
        ((z_inf)⁻¹ - (R.δ + n_inf) - x_inf))) :=
    (hz_lim.mul (tendsto_const_nhds.sub (hderiv_lim.mul hz_lim))).mul
      (((hz_lim.inv₀ hz_pos.ne').sub (tendsto_const_nhds.add hn_lim)).sub hx_lim)
  have hz_prod_zero : z_inf * ((1 - deriv (perCapitaOutput P) k_inf * z_inf) *
      ((z_inf)⁻¹ - (R.δ + n_inf) - x_inf)) = 0 := by
    rw [← mul_assoc]
    exact eq_zero_of_tendsto_of_hasDerivAt_tendsto hzC hz_lim
      (fun t ht ↦ hasDerivAt_outputCapitalRatio hsol ht) hz'_lim
  let x' : ℝ → ℝ := fun t ↦
    x t * ((R.σ * deriv (perCapitaOutput P) (k t) - (z t)⁻¹) +
      (1 - R.σ) * (R.δ + alleeGrowthRate A (L t)) - R.σ * R.ρ + x t)
  have hx'_lim : Tendsto x' atTop
      (𝓝 (x_inf * ((R.σ * deriv (perCapitaOutput P) k_inf - (z_inf)⁻¹) +
        (1 - R.σ) * (R.δ + n_inf) - R.σ * R.ρ + x_inf))) :=
    hx_lim.mul (((((tendsto_const_nhds.mul hderiv_lim).sub (hz_lim.inv₀ hz_pos.ne')).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.add hn_lim))).sub tendsto_const_nhds).add hx_lim)
  have hx_prod_zero := eq_zero_of_tendsto_of_hasDerivAt_tendsto hxC hx_lim
    (fun t ht ↦ hasDerivAt_consumptionCapitalRatio hsol ht (hc_on_pos t ht.le)) hx'_lim
  exact ⟨hc_on_pos, hx_lim, hz_lim, (mul_eq_zero.mp hz_prod_zero).resolve_left hz_pos.ne',
    (mul_eq_zero.mp hx_prod_zero).resolve_left hx_pos.ne'⟩

/-- **Full Section 3.3 Case II and Ratio-ODE Synthesis (existence form)**:
Assuming Solow and modified golden-rule steady states exist at `n_inf`, if `(k, c, L)` solves the
Ramsey–Allee ODE on `[0, ∞)` with `0 < c 0`, satisfies transversality, and `k t → k_inf`, then
Case II holds together with the transformed `(z, x)` ratio ODE, steady-state equations, and
`R.ρ < x_inf`. -/
theorem ramsey_tendsto_steadyState_caseII_and_ratio_of_exists
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    (hexS : ∃ k₀ > 0, perCapitaOutput P k₀ / k₀ = R.δ + if L 0 < A.N then -A.r else 0)
    (hexR : ∃ k₀ > 0,
      deriv (perCapitaOutput P) k₀ = R.ρ + R.δ + if L 0 < A.N then -A.r else 0)
    (hc0 : 0 < c 0) (htrans : SatisfiesTransversality R k c)
    {k_inf : ℝ} (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    let n_inf : ℝ := if L 0 < A.N then -A.r else 0
    let c_inf : ℝ := perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf
    let x_inf : ℝ := c_inf / k_inf
    let z_inf : ℝ := k_inf / perCapitaOutput P k_inf
    k_inf = ramseySteadyState P R.ρ R.δ n_inf ∧
      Tendsto c atTop (𝓝 c_inf) ∧
      0 < c_inf ∧
      (∀ t ∈ Ici (0 : ℝ), 0 < c t) ∧
      (∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun s ↦ k s / perCapitaOutput P (k s))
          ((k t / perCapitaOutput P (k t)) *
            (1 - deriv (perCapitaOutput P) (k t) * (k t / perCapitaOutput P (k t))) *
            ((k t / perCapitaOutput P (k t))⁻¹ -
              (R.δ + alleeGrowthRate A (L t)) - c t / k t)) t) ∧
      (∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun s ↦ c s / k s)
          ((c t / k t) *
            ((R.σ * deriv (perCapitaOutput P) (k t) - (k t / perCapitaOutput P (k t))⁻¹) +
              (1 - R.σ) * (R.δ + alleeGrowthRate A (L t)) - R.σ * R.ρ + c t / k t)) t) ∧
      Tendsto (fun t ↦ c t / k t) atTop (𝓝 x_inf) ∧
      Tendsto (fun t ↦ k t / perCapitaOutput P (k t)) atTop (𝓝 z_inf) ∧
      (1 - deriv (perCapitaOutput P) k_inf * z_inf) *
        ((z_inf)⁻¹ - (R.δ + n_inf) - x_inf) = 0 ∧
      ((R.σ * deriv (perCapitaOutput P) k_inf - (z_inf)⁻¹) +
        (1 - R.σ) * (R.δ + n_inf) - R.σ * R.ρ + x_inf) = 0 ∧
      deriv (perCapitaOutput P) k_inf * z_inf < 1 ∧
      (z_inf)⁻¹ - (R.δ + n_inf) - x_inf = 0 ∧
      deriv (perCapitaOutput P) k_inf = R.ρ + R.δ + n_inf ∧
      x_inf = perCapitaOutput P k_inf / k_inf - (R.δ + n_inf) ∧
      R.ρ < x_inf := by
  intro n_inf c_inf x_inf z_inf
  have hk_pos := steadyState_capital_pos_of_tendsto_of_exists hsol hexS hexR hk_lim
  obtain ⟨hk_ramsey, hc_lim⟩ :=
    ramsey_tendsto_steadyState_caseII_of_exists hsol hexS hexR hc0 htrans hk_lim
  have hc_inf_pos := caseII_steadyState_consumption_pos_of_exists hexR hk_ramsey
  obtain ⟨hc_on_pos, hx_lim, hz_lim, heq1, heq2⟩ :=
    ratioODE_steadyState_equations_of_tendsto hsol hc0 hk_pos hk_lim hc_lim hc_inf_pos
  obtain ⟨hprod_lt, hfac2_zero, hderiv_eq, hx_eq, hgt_rho⟩ :=
    steadyState_equilibrium_of_ratioODE P R hk_pos rfl heq1 heq2
  exact ⟨hk_ramsey, hc_lim, hc_inf_pos, hc_on_pos,
    fun t ht ↦ hasDerivAt_outputCapitalRatio hsol ht,
    fun t ht ↦ hasDerivAt_consumptionCapitalRatio hsol ht (hc_on_pos t ht.le),
    hx_lim, hz_lim, heq1, heq2, hprod_lt, hfac2_zero, hderiv_eq, hx_eq, hgt_rho⟩

/-- **Full Section 3.3 Case II and Ratio-ODE Synthesis (Theorem 3.3 and Corollary 3.6)**:
Under Inada conditions and `A.r < R.δ`, if `(k, c, L)` solves the Ramsey–Allee ODE on `[0, ∞)`
with `0 < c 0`, satisfies discounted transversality, and `k t → k_inf` as `t → ∞`, then Case II
holds together with the transformed ratio ODE on `(0, ∞)`, its steady-state equations,
`f'(k_inf) = R.ρ + R.δ + n_inf`, `x_inf = f(k_inf) / k_inf - (R.δ + n_inf)`, and `R.ρ < x_inf`. -/
theorem ramsey_tendsto_steadyState_caseII_and_ratio
    {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} (hrδ : A.r < R.δ)
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    (hc0 : 0 < c 0) (htrans : SatisfiesTransversality R k c)
    {k_inf : ℝ} (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    let n_inf : ℝ := if L 0 < A.N then -A.r else 0
    let c_inf : ℝ := perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf
    let x_inf : ℝ := c_inf / k_inf
    let z_inf : ℝ := k_inf / perCapitaOutput P k_inf
    k_inf = ramseySteadyState P R.ρ R.δ n_inf ∧
      Tendsto c atTop (𝓝 c_inf) ∧
      0 < c_inf ∧
      (∀ t ∈ Ici (0 : ℝ), 0 < c t) ∧
      (∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun s ↦ k s / perCapitaOutput P (k s))
          ((k t / perCapitaOutput P (k t)) *
            (1 - deriv (perCapitaOutput P) (k t) * (k t / perCapitaOutput P (k t))) *
            ((k t / perCapitaOutput P (k t))⁻¹ -
              (R.δ + alleeGrowthRate A (L t)) - c t / k t)) t) ∧
      (∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun s ↦ c s / k s)
          ((c t / k t) *
            ((R.σ * deriv (perCapitaOutput P) (k t) - (k t / perCapitaOutput P (k t))⁻¹) +
              (1 - R.σ) * (R.δ + alleeGrowthRate A (L t)) - R.σ * R.ρ + c t / k t)) t) ∧
      Tendsto (fun t ↦ c t / k t) atTop (𝓝 x_inf) ∧
      Tendsto (fun t ↦ k t / perCapitaOutput P (k t)) atTop (𝓝 z_inf) ∧
      (1 - deriv (perCapitaOutput P) k_inf * z_inf) *
        ((z_inf)⁻¹ - (R.δ + n_inf) - x_inf) = 0 ∧
      ((R.σ * deriv (perCapitaOutput P) k_inf - (z_inf)⁻¹) +
        (1 - R.σ) * (R.δ + n_inf) - R.σ * R.ρ + x_inf) = 0 ∧
      deriv (perCapitaOutput P) k_inf * z_inf < 1 ∧
      (z_inf)⁻¹ - (R.δ + n_inf) - x_inf = 0 ∧
      deriv (perCapitaOutput P) k_inf = R.ρ + R.δ + n_inf ∧
      x_inf = perCapitaOutput P k_inf / k_inf - (R.δ + n_inf) ∧
      R.ρ < x_inf :=
  ramsey_tendsto_steadyState_caseII_and_ratio_of_exists hsol
    ⟨_, solowSteadyState_spec P hIn (by split_ifs <;> linarith [R.δ_pos])⟩
    ⟨_, ramseySteadyState_spec P hIn (by split_ifs <;> linarith [R.ρ_pos, R.δ_pos])⟩
    hc0 htrans hk_lim

/-- **Limiting Consumption-to-Capital Ratio Exceeds Discount Rate (existence form)**:
Under the hypotheses of `ramsey_tendsto_steadyState_caseII_of_exists`, `x t → x_inf`,
`z t → z_inf`, `(z_inf, x_inf)` solves both steady-state ratio-ODE equations,
`x_inf = f(k_inf) / k_inf - (R.δ + n_inf)`, and `R.ρ < x_inf`. -/
theorem consumptionCapitalRatio_tendsto_and_gt_rho_of_exists
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    (hexS : ∃ k₀ > 0, perCapitaOutput P k₀ / k₀ = R.δ + if L 0 < A.N then -A.r else 0)
    (hexR : ∃ k₀ > 0,
      deriv (perCapitaOutput P) k₀ = R.ρ + R.δ + if L 0 < A.N then -A.r else 0)
    (hc0 : 0 < c 0) (htrans : SatisfiesTransversality R k c)
    {k_inf : ℝ} (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    let n_inf : ℝ := if L 0 < A.N then -A.r else 0
    let c_inf : ℝ := perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf
    let x_inf : ℝ := c_inf / k_inf
    let z_inf : ℝ := k_inf / perCapitaOutput P k_inf
    Tendsto (fun t ↦ c t / k t) atTop (𝓝 x_inf) ∧
      Tendsto (fun t ↦ k t / perCapitaOutput P (k t)) atTop (𝓝 z_inf) ∧
      (1 - deriv (perCapitaOutput P) k_inf * z_inf) * ((z_inf)⁻¹ - (R.δ + n_inf) - x_inf) = 0 ∧
      ((R.σ * deriv (perCapitaOutput P) k_inf - (z_inf)⁻¹) +
        (1 - R.σ) * (R.δ + n_inf) - R.σ * R.ρ + x_inf) = 0 ∧
      x_inf = perCapitaOutput P k_inf / k_inf - (R.δ + n_inf) ∧ R.ρ < x_inf := by
  intro n_inf c_inf x_inf z_inf
  obtain ⟨_, _, _, _, _, _, hx_lim, hz_lim, heq1, heq2, _, _, _, hx_eq, hgt_rho⟩ :=
    ramsey_tendsto_steadyState_caseII_and_ratio_of_exists hsol hexS hexR hc0 htrans hk_lim
  exact ⟨hx_lim, hz_lim, heq1, heq2, hx_eq, hgt_rho⟩

/-- **Limiting Consumption-to-Capital Ratio Exceeds Discount Rate**:
Under the hypotheses of `ramsey_tendsto_steadyState_caseII`, `x t → x_inf`, `z t → z_inf`,
`(z_inf, x_inf)` solves both steady-state ratio-ODE equations,
`x_inf = perCapitaOutput P k_inf / k_inf - (R.δ + n_inf)`, and `R.ρ < x_inf`. -/
theorem consumptionCapitalRatio_tendsto_and_gt_rho
    {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} (hrδ : A.r < R.δ)
    {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    (hc0 : 0 < c 0) (htrans : SatisfiesTransversality R k c)
    {k_inf : ℝ} (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    let n_inf : ℝ := if L 0 < A.N then -A.r else 0
    let c_inf : ℝ := perCapitaOutput P k_inf - (R.δ + n_inf) * k_inf
    let x_inf : ℝ := c_inf / k_inf
    let z_inf : ℝ := k_inf / perCapitaOutput P k_inf
    Tendsto (fun t ↦ c t / k t) atTop (𝓝 x_inf) ∧
      Tendsto (fun t ↦ k t / perCapitaOutput P (k t)) atTop (𝓝 z_inf) ∧
      (1 - deriv (perCapitaOutput P) k_inf * z_inf) * ((z_inf)⁻¹ - (R.δ + n_inf) - x_inf) = 0 ∧
      ((R.σ * deriv (perCapitaOutput P) k_inf - (z_inf)⁻¹) +
        (1 - R.σ) * (R.δ + n_inf) - R.σ * R.ρ + x_inf) = 0 ∧
      x_inf = perCapitaOutput P k_inf / k_inf - (R.δ + n_inf) ∧ R.ρ < x_inf :=
  consumptionCapitalRatio_tendsto_and_gt_rho_of_exists hsol
    ⟨_, solowSteadyState_spec P hIn (by split_ifs <;> linarith [R.δ_pos])⟩
    ⟨_, ramseySteadyState_spec P hIn (by split_ifs <;> linarith [R.ρ_pos, R.δ_pos])⟩
    hc0 htrans hk_lim

/-! ## Steady-State Consumption-to-Capital Ratio Difference `D_x` and `h'(k)` -/

/-- **Steady-State Consumption-to-Capital Ratio Difference `D_x` (existence form)**:
Assuming modified golden-rule steady states exist at `n_inf = -A.r` and `n_inf = 0`,
`D_x = c_neg_r / k_neg_r - c_zero / k_zero = h(k_neg_r) - h(k_zero)` for `h(k) = f(k)/k - f'(k)`. -/
theorem steadyStateRatioDiff_eq_of_exists
    {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    (hexR_r : ∃ k₀ > 0, deriv (perCapitaOutput P) k₀ = R.ρ + R.δ + (-A.r))
    (hexR_0 : ∃ k₀ > 0, deriv (perCapitaOutput P) k₀ = R.ρ + R.δ + 0) :
    let k_neg_r := ramseySteadyState P R.ρ R.δ (-A.r)
    let k_zero := ramseySteadyState P R.ρ R.δ 0
    let c_neg_r := perCapitaOutput P k_neg_r - (R.δ - A.r) * k_neg_r
    let c_zero := perCapitaOutput P k_zero - R.δ * k_zero
    c_neg_r / k_neg_r - c_zero / k_zero =
      (perCapitaOutput P k_neg_r / k_neg_r - deriv (perCapitaOutput P) k_neg_r) -
        (perCapitaOutput P k_zero / k_zero - deriv (perCapitaOutput P) k_zero) := by
  intro k_neg_r k_zero c_neg_r c_zero
  have hspec_r := ramseySteadyState_spec_of_exists P hexR_r
  have hspec_0 := ramseySteadyState_spec_of_exists P hexR_0
  change (perCapitaOutput P k_neg_r - (R.δ - A.r) * k_neg_r) / k_neg_r -
      (perCapitaOutput P k_zero - R.δ * k_zero) / k_zero =
    (perCapitaOutput P k_neg_r / k_neg_r - deriv (perCapitaOutput P) k_neg_r) -
      (perCapitaOutput P k_zero / k_zero - deriv (perCapitaOutput P) k_zero)
  rw [sub_div, mul_div_cancel_right₀ _ hspec_r.1.ne', sub_div,
    mul_div_cancel_right₀ _ hspec_0.1.ne', hspec_r.2, hspec_0.2]
  ring

/-- **Steady-State Consumption-to-Capital Ratio Difference `D_x`**:
Under Inada conditions and `A.r < R.δ`, `D_x = c_neg_r / k_neg_r - c_zero / k_zero` equals
`h(k_neg_r) - h(k_zero)`, where `h(k) = f(k) / k - f'(k)`. -/
theorem steadyStateRatioDiff_eq
    {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} (hrδ : A.r < R.δ) :
    let k_neg_r := ramseySteadyState P R.ρ R.δ (-A.r)
    let k_zero := ramseySteadyState P R.ρ R.δ 0
    let c_neg_r := perCapitaOutput P k_neg_r - (R.δ - A.r) * k_neg_r
    let c_zero := perCapitaOutput P k_zero - R.δ * k_zero
    c_neg_r / k_neg_r - c_zero / k_zero =
      (perCapitaOutput P k_neg_r / k_neg_r - deriv (perCapitaOutput P) k_neg_r) -
        (perCapitaOutput P k_zero / k_zero - deriv (perCapitaOutput P) k_zero) :=
  steadyStateRatioDiff_eq_of_exists
    ⟨_, ramseySteadyState_spec P hIn (by linarith [R.ρ_pos])⟩
    ⟨_, ramseySteadyState_spec P hIn (by linarith [R.ρ_pos, R.δ_pos])⟩

/-- **Derivative and Sign Decomposition of `h(k) = f(k) / k - f'(k)`**:
For any `k > 0`, `h(k) = perCapitaOutput P k / k - deriv (perCapitaOutput P) k` has derivative
`(k * f'(k) - f(k)) / k ^ 2 - f''(k)`, with `(k * f'(k) - f(k)) / k ^ 2 < 0` and `0 < -f''(k)`. -/
theorem hasDerivAt_perCapitaDivSubDeriv
    (P : NeoclassicalProduction) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun s ↦ perCapitaOutput P s / s - deriv (perCapitaOutput P) s)
      ((k * deriv (perCapitaOutput P) k - perCapitaOutput P k) / k ^ 2 -
        deriv (deriv (perCapitaOutput P)) k) k ∧
      (k * deriv (perCapitaOutput P) k - perCapitaOutput P k) / k ^ 2 < 0 ∧
      0 < -deriv (deriv (perCapitaOutput P)) k := by
  have hd_div : HasDerivAt (fun s ↦ perCapitaOutput P s / s)
      ((k * deriv (perCapitaOutput P) k - perCapitaOutput P k) / k ^ 2) k := by
    refine ((hasDerivAt_perCapitaOutput P hk).div (hasDerivAt_id k) hk.ne').congr_deriv ?_
    simp only [id_eq]
    ring
  refine ⟨hd_div.sub (hasDerivAt_deriv_perCapitaOutput P hk), ?_, ?_⟩
  · exact div_neg_of_neg_of_pos (sub_neg.mpr (mul_deriv_lt_perCapitaOutput P hk))
      (sq_pos_of_pos hk)
  · exact neg_pos.mpr (deriv2_perCapitaOutput_neg P hk)

end Papers.arxiv_2509_14876

end
