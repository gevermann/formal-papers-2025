module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphanie M. C. Abo, Ruth E. Baker,
   "Survival and invasion dynamics in cell populations: an analytical framework for threshold
   behaviour in nonlinear age-structured models", arXiv:2511.17279 (v1),
   https://arxiv.org/abs/2511.17279. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2511_17279.Model

/-!
# Steady-State Age Distributions and Cell-Cycle-Time Distributions

Formalization of Sections 3 and 4 (`sec:ssd`, `sec:cctd`) and Tables 3–4 (`tab:comparison-Fa`,
`tab:comparison-CCTD`) of Abo & Baker (`arXiv:2511.17279v1`) under standard Lean axioms:

- Closed-form cumulative removal hazard `∫₀^a [μ(a', P̄) + β(a', P̄)] da'` across all six model
  regimes (Cases 1, 1b, 2, 3, 4, and 5).
- Explicit steady-state age distributions (SSADs) `F(a) = F(0) S(a, P̄)` (Equation (2.2),
  Table 3) and mean population age `ā_pop` (Equation (3.2)).
- Unnormalised and normalised cell-cycle-time distributions (CCTDs) `f̃(a) = β(a, P̄) S(a, P̄)`
  and `f(a)` (Equation (4.2), Table 4), together with mean division age `ā_div` (Equation (4.4)).
- Exact equivalence between the CCTD and the division-weighted SSAD
  `f(a) = β(a, P̄) F(a) / ∫₀^∞ β(a', P̄) F(a') da' = 2 β(a, P̄) F(a) / F(0)` (Equation (4.3)).
- Explicit Case 1 equilibrium formulas and equality of mean population and division ages.
-/

open MeasureTheory Set Filter Real
open scoped Topology

@[expose] public section

namespace Papers.arxiv_2511_17279

/-- Closed-form cumulative hazard `∫₀^a [μ(a', P̄) + β(a', P̄)] da'` for each model case
(Tables 3 and 4). -/
noncomputable def cumulativeHazard (c : ModelCase) (p : CaseParams) (Pbar a : ℝ) : ℝ :=
  match c with
  | .case1 => p.μ * a + p.β * a * (1 - Pbar)
  | .case1b => p.μ * a * Pbar + p.β * a * (1 - Pbar)
  | .case2 => p.μ * a + p.β * (1 - Pbar) / p.α * (1 - Real.exp (-p.α * a))
  | .case3 => p.μ * a + p.β * (1 - Pbar) / p.α ^ 2 * (1 - Real.exp (-p.α * a) * (1 + p.α * a))
  | .case4 => p.μ * a * Pbar +
      p.β * (1 - Pbar) / p.α ^ 2 * (1 - Real.exp (-p.α * a) * (1 + p.α * a))
  | .case5 => p.μ * a * Pbar -
      p.γ * Pbar / p.α ^ 2 * (1 - Real.exp (-p.α * a) * (1 + p.α * a)) +
      p.β * (1 - Pbar) / p.α ^ 2 * (1 - Real.exp (-p.α * a) * (1 + p.α * a))

@[simp] lemma cumulativeHazard_case1 (p : CaseParams) (Pbar a : ℝ) :
    cumulativeHazard .case1 p Pbar a = p.μ * a + p.β * a * (1 - Pbar) := rfl

@[simp] lemma cumulativeHazard_case1b (p : CaseParams) (Pbar a : ℝ) :
    cumulativeHazard .case1b p Pbar a = p.μ * a * Pbar + p.β * a * (1 - Pbar) := rfl

@[simp] lemma cumulativeHazard_case2 (p : CaseParams) (Pbar a : ℝ) :
    cumulativeHazard .case2 p Pbar a =
      p.μ * a + p.β * (1 - Pbar) / p.α * (1 - Real.exp (-p.α * a)) := rfl

@[simp] lemma cumulativeHazard_case3 (p : CaseParams) (Pbar a : ℝ) :
    cumulativeHazard .case3 p Pbar a =
      p.μ * a + p.β * (1 - Pbar) / p.α ^ 2 * (1 - Real.exp (-p.α * a) * (1 + p.α * a)) := rfl

@[simp] lemma cumulativeHazard_case4 (p : CaseParams) (Pbar a : ℝ) :
    cumulativeHazard .case4 p Pbar a =
      p.μ * a * Pbar +
        p.β * (1 - Pbar) / p.α ^ 2 * (1 - Real.exp (-p.α * a) * (1 + p.α * a)) := rfl

@[simp] lemma cumulativeHazard_case5 (p : CaseParams) (Pbar a : ℝ) :
    cumulativeHazard .case5 p Pbar a =
      p.μ * a * Pbar -
        p.γ * Pbar / p.α ^ 2 * (1 - Real.exp (-p.α * a) * (1 + p.α * a)) +
        p.β * (1 - Pbar) / p.α ^ 2 * (1 - Real.exp (-p.α * a) * (1 + p.α * a)) := rfl

@[simp] lemma cumulativeHazard_zero (c : ModelCase) (p : CaseParams) (Pbar : ℝ) :
    cumulativeHazard c p Pbar 0 = 0 := by
  cases c <;> simp

/-- Steady-state survival function `S(a, P̄) = exp(-∫₀^a [μ(a', P̄) + β(a', P̄)] da')`
(Equation (2.2)). -/
noncomputable def survivalFunction (c : ModelCase) (p : CaseParams) (Pbar a : ℝ) : ℝ :=
  Real.exp (-∫ a' in (0 : ℝ)..a, (deathRate c p a' Pbar + divisionRate c p a' Pbar))

lemma survivalFunction_def (c : ModelCase) (p : CaseParams) (Pbar a : ℝ) :
    survivalFunction c p Pbar a =
      Real.exp (-∫ a' in (0 : ℝ)..a, (deathRate c p a' Pbar + divisionRate c p a' Pbar)) := rfl

/-- Explicit closed-form steady-state age distribution `F(a) = F₀ exp(-H(a))` (Table 3). -/
noncomputable def explicitSSAD (c : ModelCase) (p : CaseParams) (F₀ Pbar a : ℝ) : ℝ :=
  F₀ * Real.exp (-cumulativeHazard c p Pbar a)

lemma explicitSSAD_def (c : ModelCase) (p : CaseParams) (F₀ Pbar a : ℝ) :
    explicitSSAD c p F₀ Pbar a = F₀ * Real.exp (-cumulativeHazard c p Pbar a) := rfl

@[simp] lemma explicitSSAD_zero (c : ModelCase) (p : CaseParams) (F₀ Pbar : ℝ) :
    explicitSSAD c p F₀ Pbar 0 = F₀ := by
  simp [explicitSSAD]

/-- Mean population age `ā_pop = (∫₀^∞ a F(a) da) / (∫₀^∞ F(a) da)` (Equation (3.2)). -/
noncomputable def meanPopulationAge (F : ℝ → ℝ) : ℝ :=
  (∫ a in Ioi (0 : ℝ), a * F a) / ∫ a in Ioi (0 : ℝ), F a

lemma meanPopulationAge_def (F : ℝ → ℝ) :
    meanPopulationAge F = (∫ a in Ioi (0 : ℝ), a * F a) / ∫ a in Ioi (0 : ℝ), F a := rfl

/-- Unnormalised cell-cycle-time density `f̃(a) = β(a, P̄) S(a, P̄)` (Section 4). -/
noncomputable def unnormCCTD (c : ModelCase) (p : CaseParams) (Pbar a : ℝ) : ℝ :=
  divisionRate c p a Pbar *
    Real.exp (-∫ a' in (0 : ℝ)..a, (deathRate c p a' Pbar + divisionRate c p a' Pbar))

lemma unnormCCTD_def (c : ModelCase) (p : CaseParams) (Pbar a : ℝ) :
    unnormCCTD c p Pbar a = divisionRate c p a Pbar *
      Real.exp (-∫ a' in (0 : ℝ)..a, (deathRate c p a' Pbar + divisionRate c p a' Pbar)) := rfl

/-- Normalised cell-cycle-time distribution `f(a) = f̃(a) / ∫₀^∞ f̃(a') da'` (Equation (4.2)). -/
noncomputable def normCCTD (c : ModelCase) (p : CaseParams) (Pbar a : ℝ) : ℝ :=
  unnormCCTD c p Pbar a / ∫ a' in Ioi (0 : ℝ), unnormCCTD c p Pbar a'

lemma normCCTD_def (c : ModelCase) (p : CaseParams) (Pbar a : ℝ) :
    normCCTD c p Pbar a =
      unnormCCTD c p Pbar a / ∫ a' in Ioi (0 : ℝ), unnormCCTD c p Pbar a' := rfl

/-- Mean division age `ā_div = ∫₀^∞ a f(a) da` (Equation (4.4)). -/
noncomputable def meanDivisionAge (f : ℝ → ℝ) : ℝ :=
  ∫ a in Ioi (0 : ℝ), a * f a

lemma meanDivisionAge_def (f : ℝ → ℝ) :
    meanDivisionAge f = ∫ a in Ioi (0 : ℝ), a * f a := rfl

private lemma hasDerivAt_exp_neg_mul (α a : ℝ) :
    HasDerivAt (fun s => Real.exp (-α * s)) (-α * Real.exp (-α * a)) a := by
  simpa [mul_comm] using ((hasDerivAt_id a).const_mul (-α)).exp

private lemma hasDerivAt_one_sub_exp_neg_mul (α a : ℝ) :
    HasDerivAt (fun s => 1 - Real.exp (-α * s)) (α * Real.exp (-α * a)) a := by
  convert (hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_exp_neg_mul α a) using 1
  ring

private lemma hasDerivAt_gamma_cumulative (α a : ℝ) :
    HasDerivAt (fun s => 1 - Real.exp (-α * s) * (1 + α * s))
      (α ^ 2 * a * Real.exp (-α * a)) a := by
  have hlin : HasDerivAt (fun s => 1 + α * s) α a := by
    convert (hasDerivAt_const a (1 : ℝ)).add ((hasDerivAt_id a).const_mul α) using 1
    · ext s; simp
    · ring
  have hprod : HasDerivAt (fun s => Real.exp (-α * s) * (1 + α * s))
      ((-α * Real.exp (-α * a)) * (1 + α * a) + Real.exp (-α * a) * α) a :=
    (hasDerivAt_exp_neg_mul α a).mul hlin
  convert (hasDerivAt_const a (1 : ℝ)).sub hprod using 1
  ring

private lemma hasDerivAt_cumulativeHazard (c : ModelCase) (p : CaseParams)
    (hα : p.α ≠ 0) (Pbar a : ℝ) :
    HasDerivAt (cumulativeHazard c p Pbar)
      (deathRate c p a Pbar + divisionRate c p a Pbar) a := by
  have hα2 : p.α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  cases c with
  | case1 =>
    have hd : HasDerivAt (fun s => p.μ * s + p.β * s * (1 - Pbar))
        (p.μ * 1 + (p.β * 1 * (1 - Pbar) + p.β * a * 0)) a :=
      ((hasDerivAt_id a).const_mul p.μ).add
        (((hasDerivAt_id a).const_mul p.β).mul (hasDerivAt_const a (1 - Pbar)))
    convert hd using 1
    · ext s; simp [cumulativeHazard]
    · simp only [deathRate_case1, divisionRate_case1]; ring
  | case1b =>
    have hd : HasDerivAt (fun s => p.μ * s * Pbar + p.β * s * (1 - Pbar))
        ((p.μ * 1 * Pbar + p.μ * a * 0) +
          (p.β * 1 * (1 - Pbar) + p.β * a * 0)) a :=
      (((hasDerivAt_id a).const_mul p.μ).mul (hasDerivAt_const a Pbar)).add
        (((hasDerivAt_id a).const_mul p.β).mul (hasDerivAt_const a (1 - Pbar)))
    convert hd using 1
    · ext s; simp [cumulativeHazard]
    · simp only [deathRate_case1b, divisionRate_case1b]; ring
  | case2 =>
    have hd := ((hasDerivAt_id a).const_mul p.μ).add
      ((hasDerivAt_one_sub_exp_neg_mul p.α a).const_mul (p.β * (1 - Pbar) / p.α))
    convert hd using 1
    · ext s; simp [cumulativeHazard]
    · simp only [deathRate_case2, divisionRate_case2]; field_simp
  | case3 =>
    have hd := ((hasDerivAt_id a).const_mul p.μ).add
      ((hasDerivAt_gamma_cumulative p.α a).const_mul (p.β * (1 - Pbar) / p.α ^ 2))
    convert hd using 1
    · ext s; simp [cumulativeHazard]
    · simp only [deathRate_case3, divisionRate_case3]; field_simp
  | case4 =>
    have hd := (((hasDerivAt_id a).const_mul p.μ).mul (hasDerivAt_const a Pbar)).add
      ((hasDerivAt_gamma_cumulative p.α a).const_mul (p.β * (1 - Pbar) / p.α ^ 2))
    convert hd using 1
    · ext s; simp [cumulativeHazard]
    · simp only [deathRate_case4, divisionRate_case4]; field_simp; ring
  | case5 =>
    have h1 := ((hasDerivAt_id a).const_mul p.μ).mul (hasDerivAt_const a Pbar)
    have h2 := (hasDerivAt_gamma_cumulative p.α a).const_mul (p.γ * Pbar / p.α ^ 2)
    have h3 := (hasDerivAt_gamma_cumulative p.α a).const_mul (p.β * (1 - Pbar) / p.α ^ 2)
    convert (h1.sub h2).add h3 using 1
    · ext s; simp [cumulativeHazard]
    · simp only [deathRate_case5, divisionRate_case5]; field_simp; ring

private lemma continuous_hazard (c : ModelCase) (p : CaseParams) (Pbar : ℝ) :
    Continuous (fun a => deathRate c p a Pbar + divisionRate c p a Pbar) := by
  cases c with
  | case1 => simp only [deathRate_case1, divisionRate_case1]; fun_prop
  | case1b => simp only [deathRate_case1b, divisionRate_case1b]; fun_prop
  | case2 => simp only [deathRate_case2, divisionRate_case2]; fun_prop
  | case3 => simp only [deathRate_case3, divisionRate_case3]; fun_prop
  | case4 => simp only [deathRate_case4, divisionRate_case4]; fun_prop
  | case5 => simp only [deathRate_case5, divisionRate_case5]; fun_prop

/-- Closed-form evaluation of the cumulative hazard integral
`∫₀^a [μ(a', P̄) + β(a', P̄)] da'` for every model case (Tables 3 and 4). -/
theorem integral_hazard_eq_cumulativeHazard (c : ModelCase) (p : CaseParams)
    (hα : p.α ≠ 0) (Pbar a : ℝ) :
    ∫ a' in (0 : ℝ)..a, (deathRate c p a' Pbar + divisionRate c p a' Pbar) =
      cumulativeHazard c p Pbar a := by
  have hint : IntervalIntegrable
      (fun a' => deathRate c p a' Pbar + divisionRate c p a' Pbar) volume 0 a :=
    (continuous_hazard c p Pbar).intervalIntegrable 0 a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_cumulativeHazard c p hα Pbar x) hint,
    cumulativeHazard_zero, sub_zero]

/-- Equivalence of the integral steady-state survival function `S(a, P̄)` and the closed-form
exponential `exp(-cumulativeHazard c p Pbar a)`. -/
theorem survivalFunction_eq_exp_neg_cumulativeHazard (c : ModelCase) (p : CaseParams)
    (hα : p.α ≠ 0) (Pbar a : ℝ) :
    survivalFunction c p Pbar a = Real.exp (-cumulativeHazard c p Pbar a) := by
  rw [survivalFunction_def, integral_hazard_eq_cumulativeHazard c p hα Pbar a]

/-- **Table 3 (`tab:comparison-Fa`)**: The integral steady-state age distribution
`F₀ exp(-∫₀^a [μ(a', P̄) + β(a', P̄)] da')` coincides with `explicitSSAD c p F₀ Pbar a`. -/
theorem ssad_eq_explicitSSAD (c : ModelCase) (p : CaseParams)
    (hα : p.α ≠ 0) (F₀ Pbar a : ℝ) :
    F₀ * Real.exp (-∫ a' in (0 : ℝ)..a, (deathRate c p a' Pbar + divisionRate c p a' Pbar)) =
      explicitSSAD c p F₀ Pbar a := by
  rw [integral_hazard_eq_cumulativeHazard c p hα Pbar a, explicitSSAD_def]

/-- **Table 4 (`tab:comparison-CCTD`)**: Closed-form expression for the unnormalised
cell-cycle-time density `f̃(a) = β(a, P̄) exp(-cumulativeHazard c p Pbar a)`. -/
theorem unnormCCTD_eq_explicit (c : ModelCase) (p : CaseParams)
    (hα : p.α ≠ 0) (Pbar a : ℝ) :
    unnormCCTD c p Pbar a =
      divisionRate c p a Pbar * Real.exp (-cumulativeHazard c p Pbar a) := by
  rw [unnormCCTD_def, integral_hazard_eq_cumulativeHazard c p hα Pbar a]

/-- **Equation (4.2)**: Whenever the normalising constant `Z = ∫₀^∞ f̃(a') da'` is positive,
the normalised cell-cycle-time distribution integrates to `1` on `(0, ∞)`. -/
theorem integral_normCCTD_eq_one (c : ModelCase) (p : CaseParams) (Pbar : ℝ)
    (hZ : 0 < ∫ a' in Ioi (0 : ℝ), unnormCCTD c p Pbar a') :
    ∫ a in Ioi (0 : ℝ), normCCTD c p Pbar a = 1 := by
  simp only [normCCTD_def]
  rw [integral_div, div_self hZ.ne']

/-- **Equation (4.3), first equality**: When `F(a) = F₀ S(a, P̄)` with `F₀ ≠ 0`, the normalised
CCTD equals the division-weighted SSAD `β(a, P̄) F(a) / ∫₀^∞ β(a', P̄) F(a') da'`. -/
theorem normCCTD_eq_ssad_ratio (c : ModelCase) (p : CaseParams)
    {F : ℝ → ℝ} {F₀ Pbar : ℝ} (hF₀ : F₀ ≠ 0)
    (hF : ∀ a, F a = F₀ *
      Real.exp (-∫ a' in (0 : ℝ)..a, (deathRate c p a' Pbar + divisionRate c p a' Pbar)))
    (a : ℝ) :
    normCCTD c p Pbar a =
      (divisionRate c p a Pbar * F a) /
        ∫ a' in Ioi (0 : ℝ), divisionRate c p a' Pbar * F a' := by
  have h_pt : ∀ s, divisionRate c p s Pbar * F s = F₀ * unnormCCTD c p Pbar s := by
    intro s
    rw [hF s, unnormCCTD_def]
    ring
  have h_int : (∫ a' in Ioi (0 : ℝ), divisionRate c p a' Pbar * F a') =
      F₀ * ∫ a' in Ioi (0 : ℝ), unnormCCTD c p Pbar a' := by
    simp_rw [h_pt]
    rw [integral_const_mul]
  rw [h_pt a, h_int, mul_div_mul_left _ _ hF₀, normCCTD_def]

/-- **Equation (4.3), second equality**: Under the renewal boundary condition
`F₀ = 2 ∫₀^∞ β(a, P̄) F(a) da` with `F₀ ≠ 0`, `f(a) = 2 β(a, P̄) F(a) / F(0) = 2 f̃(a)`. -/
theorem normCCTD_eq_two_mul_ssad_div (c : ModelCase) (p : CaseParams)
    {F : ℝ → ℝ} {F₀ Pbar : ℝ} (hF₀ : F₀ ≠ 0)
    (hF : ∀ a, F a = F₀ *
      Real.exp (-∫ a' in (0 : ℝ)..a, (deathRate c p a' Pbar + divisionRate c p a' Pbar)))
    (h_renew : F₀ = 2 * ∫ a' in Ioi (0 : ℝ), divisionRate c p a' Pbar * F a')
    (a : ℝ) :
    normCCTD c p Pbar a = 2 * divisionRate c p a Pbar * F a / F 0 ∧
      normCCTD c p Pbar a = 2 * unnormCCTD c p Pbar a := by
  have h_pt : ∀ s, divisionRate c p s Pbar * F s = F₀ * unnormCCTD c p Pbar s := by
    intro s
    rw [hF s, unnormCCTD_def]
    ring
  have h_int : (∫ a' in Ioi (0 : ℝ), divisionRate c p a' Pbar * F a') =
      F₀ * ∫ a' in Ioi (0 : ℝ), unnormCCTD c p Pbar a' := by
    simp_rw [h_pt]
    rw [integral_const_mul]
  have hF_zero : F 0 = F₀ := by simp [hF 0]
  have hZ : ∫ a' in Ioi (0 : ℝ), unnormCCTD c p Pbar a' = 1 / 2 := by
    have h1 : F₀ * 1 = F₀ * (2 * ∫ a' in Ioi (0 : ℝ), unnormCCTD c p Pbar a') := by
      calc
        F₀ * 1 = F₀ := mul_one F₀
        _ = 2 * ∫ a' in Ioi (0 : ℝ), divisionRate c p a' Pbar * F a' := h_renew
        _ = 2 * (F₀ * ∫ a' in Ioi (0 : ℝ), unnormCCTD c p Pbar a') := by rw [h_int]
        _ = F₀ * (2 * ∫ a' in Ioi (0 : ℝ), unnormCCTD c p Pbar a') := by ring
    have h2 : 1 = 2 * ∫ a' in Ioi (0 : ℝ), unnormCCTD c p Pbar a' := mul_left_cancel₀ hF₀ h1
    linarith
  have h_two_unnorm : normCCTD c p Pbar a = 2 * unnormCCTD c p Pbar a := by
    rw [normCCTD_def, hZ]
    ring
  refine ⟨?_, h_two_unnorm⟩
  rw [h_two_unnorm, hF_zero]
  calc
    2 * unnormCCTD c p Pbar a = (F₀ * (2 * unnormCCTD c p Pbar a)) / F₀ := by
      rw [mul_div_cancel_left₀ _ hF₀]
    _ = 2 * (F₀ * unnormCCTD c p Pbar a) / F₀ := by ring
    _ = 2 * divisionRate c p a Pbar * F a / F₀ := by rw [← h_pt a]; ring

private lemma tendsto_exp_neg_mul_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a => Real.exp (-r * a)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hr) tendsto_id)

private lemma tendsto_mul_exp_neg_mul_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a => a * Real.exp (-r * a)) atTop (𝓝 0) := by
  have hr2 : 0 < r / 2 := half_pos hr
  have htop : Tendsto (fun a => (r / 2 * Real.exp 1)⁻¹ * Real.exp (-(r / 2) * a)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hr2).const_mul ((r / 2 * Real.exp 1)⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact mul_nonneg ha (Real.exp_nonneg _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a _
    have hexp : Real.exp (-r * a) = Real.exp (-(r / 2) * a) * Real.exp (-(r / 2) * a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      a * Real.exp (-r * a)
          = (a * Real.exp (-(r / 2) * a)) * Real.exp (-(r / 2) * a) := by rw [hexp]; ring
      _ ≤ (r / 2 * Real.exp 1)⁻¹ * Real.exp (-(r / 2) * a) :=
        mul_le_mul_of_nonneg_right (mul_exp_neg_le hr2) (Real.exp_nonneg _)

private lemma integral_Ioi_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    ∫ a in Ioi (0 : ℝ), Real.exp (-r * a) = r⁻¹ := by
  have hrne : r ≠ 0 := hr.ne'
  have hcont : ContinuousWithinAt (fun a => -r⁻¹ * Real.exp (-r * a)) (Ici 0) 0 :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousWithinAt
  have hderiv : ∀ a ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s => -r⁻¹ * Real.exp (-r * s)) (Real.exp (-r * a)) a := by
    intro a _
    convert (hasDerivAt_exp_neg_mul r a).const_mul (-r⁻¹) using 1
    field_simp
  have htend : Tendsto (fun a => -r⁻¹ * Real.exp (-r * a)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hr).const_mul (-r⁻¹)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv (fun a _ => Real.exp_nonneg _) htend]
  simp

private lemma integral_Ioi_mul_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    ∫ a in Ioi (0 : ℝ), a * Real.exp (-r * a) = (r ^ 2)⁻¹ := by
  have hrne : r ≠ 0 := hr.ne'
  let g : ℝ → ℝ := fun a => -(r * a + 1) / r ^ 2 * Real.exp (-r * a)
  have hcont : ContinuousWithinAt g (Ici 0) 0 := by
    dsimp [g]
    fun_prop
  have hderiv : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt g (a * Real.exp (-r * a)) a := by
    intro a _
    dsimp [g]
    have hpoly : HasDerivAt (fun s => -(r * s + 1) / r ^ 2) (-r / r ^ 2) a := by
      have h1 : HasDerivAt (fun s => -(r * s + 1)) (-r) a := by
        convert (((hasDerivAt_id a).const_mul r).add_const 1).neg using 1
        · ext s; simp
        · ring
      simpa [div_eq_mul_inv] using h1.mul_const (r ^ 2)⁻¹
    convert hpoly.mul (hasDerivAt_exp_neg_mul r a) using 1
    field_simp
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have h_eq : g = fun a => (-r⁻¹) * (a * Real.exp (-r * a)) +
        (-(r ^ 2)⁻¹) * Real.exp (-r * a) := by
      ext a
      dsimp [g]
      field_simp
      ring
    rw [h_eq]
    simpa using ((tendsto_mul_exp_neg_mul_atTop hr).const_mul (-r⁻¹)).add
      ((tendsto_exp_neg_mul_atTop hr).const_mul (-(r ^ 2)⁻¹))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
    (fun a ha => mul_nonneg ha.out.le (Real.exp_nonneg _)) htend]
  dsimp [g]
  simp [div_eq_mul_inv]

/-- Scaling invariance of mean population age: `ā_pop` depends only on the survival profile
`S(a, P̄)` and is independent of the renewal amplitude `F₀ ≠ 0` (Equation (3.2)). -/
theorem meanPopulationAge_const_mul {F₀ : ℝ} (hF₀ : F₀ ≠ 0) (S : ℝ → ℝ) :
    meanPopulationAge (fun a => F₀ * S a) = meanPopulationAge S := by
  simp only [meanPopulationAge_def]
  have h1 : (∫ a in Ioi (0 : ℝ), a * (F₀ * S a)) = F₀ * ∫ a in Ioi (0 : ℝ), a * S a := by
    rw [← integral_const_mul]; congr 1; ext a; ring
  rw [h1, integral_const_mul, mul_div_mul_left _ _ hF₀]

/-- **Case 1 equilibrium benchmark**: At the positive steady state `P̄ = 1 - μ / β` (`0 < μ < β`)
with renewal amplitude `F₀ = 2 β (1 - P̄) P̄`, the total removal hazard is `2 μ`, yielding
`f(a) = 2 μ e^{-2μ a}`, `F(a) = F₀ e^{-2μ a}`, and `ā_div = ā_pop = (2 μ)⁻¹`. -/
theorem case1_equilibrium_cctd_and_means (p : CaseParams) (hμ : 0 < p.μ) (hμβ : p.μ < p.β)
    {Pbar F₀ : ℝ} (hP : Pbar = 1 - p.μ / p.β) (hF₀ : F₀ = 2 * p.β * (1 - Pbar) * Pbar) :
    (∀ a, normCCTD .case1 p Pbar a = 2 * p.μ * Real.exp (-2 * p.μ * a)) ∧
      (∀ a, explicitSSAD .case1 p F₀ Pbar a = F₀ * Real.exp (-2 * p.μ * a)) ∧
      meanDivisionAge (normCCTD .case1 p Pbar) = (2 * p.μ)⁻¹ ∧
      meanPopulationAge (explicitSSAD .case1 p F₀ Pbar) = (2 * p.μ)⁻¹ := by
  have hβ : 0 < p.β := lt_trans hμ hμβ
  have hβne : p.β ≠ 0 := hβ.ne'
  have hμ2 : 0 < 2 * p.μ := by linarith
  have hμ2ne : 2 * p.μ ≠ 0 := hμ2.ne'
  have h1P : p.β * (1 - Pbar) = p.μ := by rw [hP]; field_simp; ring
  have h_haz : ∀ a, cumulativeHazard .case1 p Pbar a = 2 * p.μ * a := fun a => by
    simp only [cumulativeHazard_case1]
    calc p.μ * a + p.β * a * (1 - Pbar) = p.μ * a + (p.β * (1 - Pbar)) * a := by ring
      _ = 2 * p.μ * a := by rw [h1P]; ring
  have h_ssad : ∀ a, explicitSSAD .case1 p F₀ Pbar a = F₀ * Real.exp (-2 * p.μ * a) := fun a => by
    rw [explicitSSAD_def, h_haz a]; ring_nf
  have h_int_haz : ∀ a,
      ∫ a' in (0 : ℝ)..a, (deathRate .case1 p a' Pbar + divisionRate .case1 p a' Pbar) =
        2 * p.μ * a := fun a => by
    have h_const : (fun a' : ℝ => deathRate .case1 p a' Pbar + divisionRate .case1 p a' Pbar) =
        fun _ => 2 * p.μ := by ext a'; simp only [deathRate_case1, divisionRate_case1]; linarith
    rw [h_const, intervalIntegral.integral_const]; simp [smul_eq_mul, mul_comm]
  have h_unnorm : ∀ a, unnormCCTD .case1 p Pbar a = p.μ * Real.exp (-(2 * p.μ) * a) := fun a => by
    rw [unnormCCTD_def, h_int_haz a, divisionRate_case1, h1P]; ring_nf
  have hZ : (∫ a' in Ioi (0 : ℝ), unnormCCTD .case1 p Pbar a') = 1 / 2 := by
    simp_rw [h_unnorm]; rw [integral_const_mul, integral_Ioi_exp_neg_mul hμ2]; field_simp
  have h_cctd : ∀ a, normCCTD .case1 p Pbar a = 2 * p.μ * Real.exp (-2 * p.μ * a) := fun a => by
    rw [normCCTD_def, h_unnorm a, hZ]; ring
  have h_div_mean : meanDivisionAge (normCCTD .case1 p Pbar) = (2 * p.μ)⁻¹ := by
    rw [meanDivisionAge_def]
    have h_eq : (fun a => a * normCCTD .case1 p Pbar a) =
        fun a => (2 * p.μ) * (a * Real.exp (-(2 * p.μ) * a)) := by ext a; rw [h_cctd a]; ring
    rw [h_eq, integral_const_mul, integral_Ioi_mul_exp_neg_mul hμ2]; field_simp
  have hPbar_pos : 0 < Pbar := by rw [hP, sub_pos, div_lt_one hβ]; exact hμβ
  have hF₀_ne : F₀ ≠ 0 := by
    have : F₀ = 2 * p.μ * Pbar := by
      rw [hF₀]; calc 2 * p.β * (1 - Pbar) * Pbar = 2 * (p.β * (1 - Pbar)) * Pbar := by ring
        _ = 2 * p.μ * Pbar := by rw [h1P]
    nlinarith
  have h_pop_mean : meanPopulationAge (explicitSSAD .case1 p F₀ Pbar) = (2 * p.μ)⁻¹ := by
    have h_fn : explicitSSAD .case1 p F₀ Pbar = fun a => F₀ * Real.exp (-(2 * p.μ) * a) := by
      ext a; rw [h_ssad a]; ring_nf
    rw [h_fn, meanPopulationAge_const_mul hF₀_ne, meanPopulationAge_def,
      integral_Ioi_mul_exp_neg_mul hμ2, integral_Ioi_exp_neg_mul hμ2]
    field_simp
  exact ⟨h_cctd, h_ssad, h_div_mean, h_pop_mean⟩

end Papers.arxiv_2511_17279
