module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, "Function recovery and optimal
   sampling in the presence of nonuniform evaluation costs", arXiv:2502.10613,
   https://arxiv.org/abs/2502.10613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10613.FirstApproach

import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cost-Agnostic Subdomain Chebyshev Sampling (Second Approach) and Remark 1

Formalizes Section 4.3 (`\label{ss:poly-approach2}`, Theorem 4 `\label{thm:second-approach}`,
`\eqref{mu-sigma-adjust}`, and Remark 1 on exponential Remez growth for subquadratic `σ` decay) of
Ben Adcock, *Function recovery and optimal sampling in the presence of nonuniform evaluation costs*
(`arXiv:2502.10613`), under standard Lean axioms:

1. **Subdomain Chebyshev (arcsine) sampling measure (`\eqref{mu-sigma-adjust}`)**:
   `dμ(x) = ((1 - σ) π)⁻¹ (1 - (x / (1 - σ))²)^(-1/2) 𝟙_{(-(1-σ), 1-σ)}(x) dx` with
   `σ = sigmaOpt n = (2^(1/n) - 1)² / 16`, proved to be a `NoAtoms` probability measure on `ℝ`
   with subdomain weighted Christoffel constant `κ_w(𝒫, L²_ϱ(Ω)) ≤ 2 n`.
2. **Cost-agnostic polynomial recovery and sharp expected cost (Theorem 4)**: under `c(x) ≤ C_c
(1 - x²)^(-α)` on `(-1, 1)` (`α ≥ 0`),
   choosing `m = ⌈8 κ_w log(3 n / ε)⌉` yields unique WLS recovery with probability at least `1 - ε`
   and expected evaluation cost:
   - `C_exp ≤ C₀ n log(3 n / ε)` for `0 ≤ α < 1 / 2`,
   - `C_exp ≤ C_{1/2} n (1 + log n) log(3 n / ε)` for `α = 1 / 2`, and
   - `C_exp ≤ C_{hi} n^(2 α) log(3 n / ε)` for `α > 1 / 2`.
3. **Exponential Remez blowup under subquadratic margin decay (Remark 1)**:
   for `0 < σ < 1`, `ρ_σ ≥ exp(√σ / 2)`, so if `σ⁻¹ = c₀ n^β` with `0 < β < 2`, then
   `(ρ_σ)^n ≥ exp((2 √c₀)⁻¹ n^(1 - β / 2))`.

## Main declarations

* `Papers.arxiv_2502_10613.sigmaOpt_pos`, `Papers.arxiv_2502_10613.sigmaOpt_le_one_sixteenth`.
* `Papers.arxiv_2502_10613.secondApproachDensity`,
  `Papers.arxiv_2502_10613.integral_secondApproachDensity`,
  `Papers.arxiv_2502_10613.subdomainWeightedChristoffelConst_secondApproach_le`.
* `Papers.arxiv_2502_10613.second_approach_recovery_and_cost`.
* `Papers.arxiv_2502_10613.rhoSigma_ge_exp_half_sqrt`,
  `Papers.arxiv_2502_10613.rhoSigma_rpow_n_ge_exp_of_subquadratic_decay`.

## Source correspondence

* `CostFunctionsMCQMC2024-rev-v4-clean.tex` (`arXiv:2502.10613`):
  - Section 4.3 (`\label{ss:poly-approach2}`, `\eqref{mu-sigma-adjust}`):
    `secondApproachDensity`, `integral_secondApproachDensity`,
    `subdomainWeightedChristoffelConst_secondApproach_le`, `second_approach_recovery_and_cost`.
  - Section 4.3, Remark 1 (lines 778–784): `rhoSigma_ge_exp_half_sqrt`,
    `rhoSigma_rpow_n_ge_exp_of_subquadratic_decay`.

## Formalization Notes

* Section 4.3, Theorem 4 (`\label{thm:second-approach}`, lines 715–725) and proof (lines 763–767):
  at `α = 1 / 2`, the antiderivative `(1 - σ^(1/2 - α)) / (1/2 - α)` of `∫_σ^1 y^(-α - 1/2) dy`
  divides by zero, and the true integral `∫_σ^1 y⁻¹ dy = log(1/σ) ≍ log n` produces an additional
  `log n` factor (`C_exp ≤ C_{1/2} n (1 + log n) log(3 n / ε)` rather than `O(n log(3 n / ε))`).
  For all `α ≠ 1 / 2`, Theorem 4 holds as stated.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ComplexConjugate InnerProductSpace Polynomial

namespace Papers.arxiv_2502_10613

/-! ### 1. Subdomain Chebyshev Sampling Measure (`\eqref{mu-sigma-adjust}`) and `κ_w ≤ 2 n` -/

section SecondApproachSetup

local instance instIsProbUniformNegOneOneS :
    IsProbabilityMeasure (uniformMeasure (-1) 1) :=
  isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)

/-- Strict positivity of `sigmaOpt n = (2^(1/n) - 1)² / 16` for `n ≥ 1`. -/
theorem sigmaOpt_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sigmaOpt n :=
  lt_of_lt_of_le (by positivity) (sigmaOpt_lower_bound hn)

/-- Uniform upper bound `sigmaOpt n ≤ 1 / 16` for all `n ≥ 1`. -/
theorem sigmaOpt_le_one_sixteenth {n : ℕ} (hn : 1 ≤ n) : sigmaOpt n ≤ 1 / 16 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn)
  have hrpow_le : (2 : ℝ) ^ ((n : ℝ)⁻¹) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hinv_le
  have hrpow_ge : 1 ≤ (2 : ℝ) ^ ((n : ℝ)⁻¹) :=
    Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity)
  have hsq : ((2 : ℝ) ^ ((n : ℝ)⁻¹) - 1) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [sigmaOpt_def]
  linarith

/-- Radon–Nikodym density `v = dμ/dϱ` with respect to `ϱ = uniformMeasure (-1) 1` for the
cost-agnostic subdomain Chebyshev sampling measure `\eqref{mu-sigma-adjust}`:
`v(x) = 2 ((1 - σ) π)⁻¹ (1 - (x / (1 - σ))²)^(-1/2) 𝟙_{(-(1-σ), 1-σ)}(x)`. -/
def secondApproachDensity (n : ℕ) (x : ℝ) : ℝ :=
  2 * (1 - sigmaOpt n)⁻¹ * chebyshevArcsineDensity (x / (1 - sigmaOpt n))

/-- Definitional unfolding of `secondApproachDensity`. -/
lemma secondApproachDensity_def (n : ℕ) (x : ℝ) :
    secondApproachDensity n x =
      2 * (1 - sigmaOpt n)⁻¹ * chebyshevArcsineDensity (x / (1 - sigmaOpt n)) :=
  rfl

/-- Nonnegativity of `secondApproachDensity n`. -/
lemma secondApproachDensity_nonneg (n : ℕ) (x : ℝ) : 0 ≤ secondApproachDensity n x := by
  have h1σ : 0 ≤ 1 - sigmaOpt n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sigmaOpt_def]
    · have := sigmaOpt_le_one_sixteenth hn
      linarith
  exact mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr h1σ)) (chebyshevArcsineDensity_nonneg _)

/-- Borel measurability of `secondApproachDensity n`. -/
theorem measurable_secondApproachDensity (n : ℕ) : Measurable (secondApproachDensity n) :=
  measurable_const.mul (measurable_chebyshevArcsineDensity.comp (measurable_id.div_const _))

/-- Total mass of `secondApproachDensity n` under `uniformMeasure (-1) 1` equals `1`. -/
theorem integral_secondApproachDensity {n : ℕ} (hn : 1 ≤ n) :
    ∫ y, secondApproachDensity n y ∂uniformMeasure (-1) 1 = 1 := by
  have hσ0 := sigmaOpt_pos hn
  have hσ16 := sigmaOpt_le_one_sixteenth hn
  have ha : 0 < 1 - sigmaOpt n := by linarith
  rw [integral_uniformMeasure_real_eq_half_setIntegral_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hfac : ∫ y in (-1 : ℝ)..1, secondApproachDensity n y =
      2 * (1 - sigmaOpt n)⁻¹ *
        ∫ y in (-1 : ℝ)..1, chebyshevArcsineDensity ((1 - sigmaOpt n)⁻¹ * y) := by
    have hfun : secondApproachDensity n = fun y : ℝ ↦
        2 * (1 - sigmaOpt n)⁻¹ * chebyshevArcsineDensity ((1 - sigmaOpt n)⁻¹ * y) := by
      ext y; simp [secondApproachDensity, div_eq_mul_inv, mul_comm y]
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hfac]
  have hsub := intervalIntegral.integral_comp_mul_left chebyshevArcsineDensity
    (a := -1) (b := 1) (inv_ne_zero ha.ne')
  rw [inv_inv] at hsub
  rw [hsub, smul_eq_mul]
  have hsupp : ∫ t in ((1 - sigmaOpt n)⁻¹ * -1)..((1 - sigmaOpt n)⁻¹ * 1),
      chebyshevArcsineDensity t = ∫ t in (-1 : ℝ)..1, chebyshevArcsineDensity t := by
    have hlo : (1 - sigmaOpt n)⁻¹ * -1 ≤ -1 := by
      have h1 : 1 ≤ (1 - sigmaOpt n)⁻¹ := (one_le_inv₀ ha).mpr (by linarith)
      linarith
    have hhi : (1 : ℝ) ≤ (1 - sigmaOpt n)⁻¹ * 1 := by
      simpa using (one_le_inv₀ ha).mpr (by linarith)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (a := (1 - sigmaOpt n)⁻¹ * -1) (b := -1) (c := (1 - sigmaOpt n)⁻¹ * 1)
      integrable_chebyshevArcsineDensity.intervalIntegrable
      integrable_chebyshevArcsineDensity.intervalIntegrable
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (a := -1) (b := 1) (c := (1 - sigmaOpt n)⁻¹ * 1)
      integrable_chebyshevArcsineDensity.intervalIntegrable
      integrable_chebyshevArcsineDensity.intervalIntegrable
    have hz_left : ∫ t in ((1 - sigmaOpt n)⁻¹ * -1)..(-1 : ℝ), chebyshevArcsineDensity t = 0 := by
      rw [intervalIntegral.integral_of_le hlo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [chebyshevArcsineDensity_def, Set.indicator_of_notMem]
      intro hmem; linarith [ht.2, hmem.1]
    have hz_right : ∫ t in (1 : ℝ)..((1 - sigmaOpt n)⁻¹ * 1), chebyshevArcsineDensity t = 0 := by
      rw [intervalIntegral.integral_of_le hhi]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [chebyshevArcsineDensity_def, Set.indicator_of_notMem]
      intro hmem; linarith [ht.1, hmem.2]
    linarith
  rw [hsupp, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have htot' : ∫ t in Set.Ioo (-1 : ℝ) 1, chebyshevArcsineDensity t = 1 := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
    have hind : (Set.Ioo (-1 : ℝ) 1).indicator chebyshevArcsineDensity =
        chebyshevArcsineDensity := by
      ext t; by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [chebyshevArcsineDensity_def, ht]
    rw [hind]
    exact integral_chebyshevArcsineDensity
  rw [htot']
  field_simp [ha.ne']

/-- Subdomain weighted Christoffel bound `κ_w(𝒫, L²_ϱ(Ω)) ≤ 2 n` on `Ω = (-(1 - σ), 1 - σ)`
for `secondApproachDensity n` (proof of Theorem 4, line 745). -/
theorem subdomainWeightedChristoffelConst_secondApproach_le (n : ℕ) (hn : 1 ≤ n) :
    subdomainWeightedChristoffelConst (polyApproxSpace n hn)
      (Set.Ioo (-(1 - sigmaOpt n)) (1 - sigmaOpt n))
      (weightFn (secondApproachDensity n)) ≤ 2 * (n : ℝ) := by
  let σ := sigmaOpt n
  let Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
  have hσ0 := sigmaOpt_pos hn
  have hσ16 := sigmaOpt_le_one_sixteenth hn
  have ha : 0 < 1 - σ := by linarith
  have hae : ∀ᵐ y ∂((uniformMeasure (-1) 1).restrict Ω),
      weightFn (secondApproachDensity n) y *
        subdomainChristoffelFun (polyApproxSpace n hn) Ω y ≤ 2 * (n : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    have hy_div : y / (1 - σ) ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [Set.mem_Ioo, lt_div_iff₀ ha, div_lt_iff₀ ha]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1t : 0 < 1 - (y / (1 - σ)) ^ 2 := by nlinarith [hy_div.1, hy_div.2]
    have hs_ne : Real.sqrt (1 - (y / (1 - σ)) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
    have hw_eq : weightFn (secondApproachDensity n) y =
        (1 / 2 : ℝ) * (1 - σ) * Real.pi * Real.sqrt (1 - (y / (1 - σ)) ^ 2) := by
      rw [weightFn_def]
      simp only [secondApproachDensity, chebyshevArcsineDensity_def, Set.indicator_of_mem hy_div, σ]
      set s := Real.sqrt (1 - (y / (1 - σ)) ^ 2)
      field_simp [ha.ne', Real.pi_pos.ne', hs_ne]
    have hK_le : subdomainChristoffelFun (polyApproxSpace n hn) Ω y ≤
        (1 - σ)⁻¹ * (4 * (n : ℝ) / (Real.pi * (1 - (y / (1 - σ)) ^ 2) ^ (1 / 2 : ℝ))) :=
      (subdomainChristoffelFun_polyApproxSpace_Ioo_le n hn hσ0.le (by linarith) y).trans
        (mul_le_mul_of_nonneg_left (christoffelFun_polyApproxSpace_le_envelope n hn hy_div)
          (inv_nonneg.mpr ha.le))
    rw [← Real.sqrt_eq_rpow] at hK_le
    rw [hw_eq]
    set s := Real.sqrt (1 - (y / (1 - σ)) ^ 2)
    calc (1 / 2 : ℝ) * (1 - σ) * Real.pi * s *
          subdomainChristoffelFun (polyApproxSpace n hn) Ω y
        ≤ (1 / 2 : ℝ) * (1 - σ) * Real.pi * s *
            ((1 - σ)⁻¹ * (4 * (n : ℝ) / (Real.pi * s))) :=
          mul_le_mul_of_nonneg_left hK_le (by positivity)
      _ = 2 * (n : ℝ) := by
          field_simp [ha.ne', Real.pi_pos.ne', hs_ne]; norm_num
  rw [subdomainWeightedChristoffelConst_def]
  have hess_le : essSup (fun y ↦ ENNReal.ofReal (weightFn (secondApproachDensity n) y *
      subdomainChristoffelFun (polyApproxSpace n hn) Ω y)) ((uniformMeasure (-1) 1).restrict Ω) ≤
      ENNReal.ofReal (2 * (n : ℝ)) :=
    essSup_le_of_ae_le _ (by
      filter_upwards [hae] with y hy
      exact ENNReal.ofReal_le_ofReal hy)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hess_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end SecondApproachSetup

/-! ### 2. Cost Integral Estimates and Theorem 4 -/

section TheoremFour

local instance instIsProbUniformNegOneOneT4 :
    IsProbabilityMeasure (uniformMeasure (-1) 1) :=
  isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)

private lemma integral_Ioo_one_sub_rpow_le_of_lt_half {α : ℝ} (hα_lt : α < 1 / 2)
    {σ : ℝ} (hσ0 : 0 < σ) :
    ∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-α - 1 / 2) ≤ (1 / 2 - α)⁻¹ := by
  have hγ : -1 < -α - 1 / 2 := by linarith
  have hp : 0 < 1 / 2 - α := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ -((1 - t) ^ (1 / 2 - α) / (1 / 2 - α)))
      (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.neg (ContinuousOn.div_const ?_ _)
    exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hp.le
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ (1 / 2 - α) / (1 / 2 - α)))
        ((1 - x) ^ (-α - 1 / 2)) x := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hd2 := ((HasDerivAt.rpow_const hd1 (p := 1 / 2 - α)
      (Or.inl h1x.ne')).div_const (1 / 2 - α))
    refine hd2.neg.congr_deriv ?_
    have hexp : 1 / 2 - α - 1 = -α - 1 / 2 := by ring
    rw [hexp]
    have hsimp : -(-1 * (1 / 2 - α) * (1 - x) ^ (-α - 1 / 2) / (1 / 2 - α)) =
        ((1 / 2 - α) / (1 / 2 - α)) * (1 - x) ^ (-α - 1 / 2) := by ring
    rw [hsimp, div_self hp.ne', one_mul]
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 1) hcont hderiv
    (fun x hx ↦ Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
  have hint1 : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-α - 1 / 2)) (Set.Ioo (0 : ℝ) 1) volume :=
    (_root_.intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv
      (fun x hx ↦ Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)).mono_set Set.Ioo_subset_Ioc_self
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  have hval : -((1 - (1 : ℝ)) ^ (1 / 2 - α) / (1 / 2 - α)) -
      -((1 - (0 : ℝ)) ^ (1 / 2 - α) / (1 / 2 - α)) = (1 / 2 - α)⁻¹ := by
    rw [sub_self, sub_zero, Real.zero_rpow hp.ne', Real.one_rpow]
    ring
  rw [hval] at hftc
  calc ∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-α - 1 / 2)
      ≤ ∫ x in Set.Ioo (0 : ℝ) 1, (1 - x) ^ (-α - 1 / 2) :=
        setIntegral_mono_set hint1
          (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
            Real.rpow_nonneg (by linarith [hx.2]) _)
          (Filter.Eventually.of_forall fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
    _ = (1 / 2 - α)⁻¹ := hftc

private lemma integral_Ioo_one_sub_inv_eq_neg_log {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-1 : ℝ) = -Real.log σ := by
  have ha : 0 < 1 - σ := sub_pos.mpr hσ1
  have hcont : ContinuousOn (fun t : ℝ ↦ -Real.log (1 - t)) (Set.Icc (0 : ℝ) (1 - σ)) := by
    refine ContinuousOn.neg (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) ?_)
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [ht.2]
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 - σ),
      HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) ((1 - x) ^ (-1 : ℝ)) x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    refine (hd1.log h1x.ne').neg.congr_deriv ?_
    rw [Real.rpow_neg_one]; field_simp [h1x.ne']
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    ha.le hcont hderiv (fun x hx ↦ Real.rpow_nonneg (by linarith [hx.2]) _)
  rw [intervalIntegral.integral_of_le ha.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  have hval : -Real.log (1 - (1 - σ)) - -Real.log (1 - 0) = -Real.log σ := by
    simp [sub_sub_cancel]
  rwa [hval] at hftc

private lemma integral_Ioo_one_sub_rpow_le_of_gt_half {α : ℝ} (hα_gt : 1 / 2 < α)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-α - 1 / 2) ≤ (α - 1 / 2)⁻¹ * σ ^ (1 / 2 - α) := by
  have ha : 0 < 1 - σ := sub_pos.mpr hσ1
  have hp : 0 < α - 1 / 2 := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (1 / 2 - α) / (α - 1 / 2))
      (Set.Icc (0 : ℝ) (1 - σ)) := by
    refine ContinuousOn.div_const ?_ _
    refine (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦ Or.inl ?_
    dsimp only [Pi.sub_apply, id_eq]
    linarith [ht.2]
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 - σ),
      HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (1 / 2 - α) / (α - 1 / 2)) ((1 - x) ^ (-α - 1 / 2)) x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    refine ((HasDerivAt.rpow_const hd1 (p := 1 / 2 - α)
      (Or.inl h1x.ne')).div_const (α - 1 / 2)).congr_deriv ?_
    have hexp : 1 / 2 - α - 1 = -α - 1 / 2 := by ring
    rw [hexp]
    have hsimp : -1 * (1 / 2 - α) * (1 - x) ^ (-α - 1 / 2) / (α - 1 / 2) =
        ((α - 1 / 2) / (α - 1 / 2)) * (1 - x) ^ (-α - 1 / 2) := by ring
    rw [hsimp, div_self hp.ne', one_mul]
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    ha.le hcont hderiv (fun x hx ↦ Real.rpow_nonneg (by linarith [hx.2]) _)
  rw [intervalIntegral.integral_of_le ha.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  have hval : (1 - (1 - σ)) ^ (1 / 2 - α) / (α - 1 / 2) - (1 - 0) ^ (1 / 2 - α) / (α - 1 / 2) =
      (α - 1 / 2)⁻¹ * σ ^ (1 / 2 - α) - (α - 1 / 2)⁻¹ := by
    simp [sub_sub_cancel, Real.one_rpow, div_eq_inv_mul]
  rw [hval] at hftc
  linarith [inv_nonneg.mpr hp.le]

private lemma integrableOn_shift_inv_sqrt {σ : ℝ} :
    IntegrableOn (fun x : ℝ ↦ (1 - σ - x) ^ (-(1 / 2 : ℝ)))
      (Set.Ioo (1 - 2 * σ) (1 - σ)) volume := by
  have hcont : ContinuousOn (fun t : ℝ ↦ -(2 * Real.sqrt (1 - σ - t)))
      (Set.Icc (1 - 2 * σ) (1 - σ)) :=
    ContinuousOn.neg (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).sqrt))
  have hderiv : ∀ x ∈ Set.Ioo (1 - 2 * σ) (1 - σ),
      HasDerivAt (fun t : ℝ ↦ -(2 * Real.sqrt (1 - σ - t)))
        ((1 - σ - x) ^ (-(1 / 2 : ℝ))) x := by
    intro x hx
    have hpos : 0 < 1 - σ - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - σ - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 - σ)
    refine ((hd1.sqrt hpos.ne').const_mul 2).neg.congr_deriv ?_
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
  exact (_root_.intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv
    (fun x hx ↦ Real.rpow_nonneg (by linarith [hx.2]) _)).mono_set Set.Ioo_subset_Ioc_self

private lemma integral_Ioo_shift_inv_sqrt {σ : ℝ} (hσ0 : 0 < σ) :
    ∫ x in Set.Ioo (1 - 2 * σ) (1 - σ), (1 - σ - x) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt σ := by
  have hle : 1 - 2 * σ ≤ 1 - σ := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ -(2 * Real.sqrt (1 - σ - t)))
      (Set.Icc (1 - 2 * σ) (1 - σ)) :=
    ContinuousOn.neg (continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).sqrt))
  have hderiv : ∀ x ∈ Set.Ioo (1 - 2 * σ) (1 - σ),
      HasDerivAt (fun t : ℝ ↦ -(2 * Real.sqrt (1 - σ - t)))
        ((1 - σ - x) ^ (-(1 / 2 : ℝ))) x := by
    intro x hx
    have hpos : 0 < 1 - σ - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - σ - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 - σ)
    refine ((hd1.sqrt hpos.ne').const_mul 2).neg.congr_deriv ?_
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    hle hcont hderiv (fun x hx ↦ Real.rpow_nonneg (by linarith [hx.2]) _)
  rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  have hval : -(2 * Real.sqrt (1 - σ - (1 - σ))) - -(2 * Real.sqrt (1 - σ - (1 - 2 * σ))) =
      2 * Real.sqrt σ := by
    have h1 : 1 - σ - (1 - σ) = 0 := by ring
    have h2 : 1 - σ - (1 - 2 * σ) = σ := by ring
    rw [h1, h2, Real.sqrt_zero]
    ring
  rwa [hval] at hftc

private lemma integral_Ioo_cost_kernel_le {α : ℝ} (hα : 0 ≤ α) {σ : ℝ}
    (hσ0 : 0 < σ) (hσ16 : σ ≤ 1 / 16) :
    ∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)) ≤
      Real.sqrt 2 * (∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-α - 1 / 2)) +
        2 * σ ^ (1 / 2 - α) := by
  have h12 : 0 < 1 - 2 * σ := by linarith
  have h21 : 1 - 2 * σ < 1 - σ := by linarith
  have hint_left : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)))
      (Set.Ioo (0 : ℝ) (1 - 2 * σ)) volume := by
    have hcont : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)))
        (Set.Icc (0 : ℝ) (1 - 2 * σ)) := by
      refine ContinuousOn.mul ?_ ?_
      · refine (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦ Or.inl ?_
        dsimp only [Pi.sub_apply, id_eq]; linarith [ht.2]
      · refine (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦ Or.inl ?_
        dsimp only [Pi.sub_apply, id_eq]; linarith [ht.2]
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint_right : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)))
      (Set.Ioo (1 - 2 * σ) (1 - σ)) volume := by
    have hdom := (integrableOn_shift_inv_sqrt (σ := σ)).const_mul (σ ^ (-α))
    refine hdom.mono' ?_ ?_
    · exact (((continuous_const.sub continuous_id).measurable.pow_const (-α)).mul
        ((continuous_const.sub continuous_id).measurable.pow_const
          (-(1 / 2 : ℝ)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h1x : σ ≤ 1 - x := by linarith [hx.2]
      have hpos : 0 < 1 - σ - x := by linarith [hx.2]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg hpos.le _))]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hpos.le _)
      rw [Real.rpow_neg (by linarith), Real.rpow_neg hσ0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hσ0 _) (Real.rpow_le_rpow hσ0.le h1x hα)
  have hsplit : Set.Ioo (0 : ℝ) (1 - σ) =
      Set.Ioo (0 : ℝ) (1 - 2 * σ) ∪ Set.Ioo (1 - 2 * σ) (1 - σ) ∪ {1 - 2 * σ} := by
    ext x
    simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx1, hx2⟩
      rcases lt_trichotomy x (1 - 2 * σ) with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hx1, hlt⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨hgt, hx2⟩)
    · rintro ((⟨hx1, hx0⟩ | ⟨hx0, hx2⟩) | rfl) <;> constructor <;> linarith
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 - 2 * σ)) (Set.Ioo (1 - 2 * σ) (1 - σ)) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
  conv_lhs =>
    rw [hsplit, setIntegral_union (Disjoint.union_left (by simp) (by simp))
      (measurableSet_singleton _) (hint_left.union hint_right)
      (integrableOn_singleton (hx := by simp)),
      setIntegral_measure_zero _ (measure_singleton _), add_zero,
      setIntegral_union hdisj measurableSet_Ioo hint_left hint_right]
  have hleft_le : ∫ x in Set.Ioo (0 : ℝ) (1 - 2 * σ),
      (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)) ≤
      Real.sqrt 2 * ∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-α - 1 / 2) := by
    have hdom2 : IntegrableOn (fun x : ℝ ↦ Real.sqrt 2 * (1 - x) ^ (-α - 1 / 2))
        (Set.Ioo (0 : ℝ) (1 - σ)) volume := by
      have hcont : ContinuousOn (fun x : ℝ ↦ Real.sqrt 2 * (1 - x) ^ (-α - 1 / 2))
          (Set.Icc (0 : ℝ) (1 - σ)) := by
        refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
          fun t ht ↦ Or.inl ?_)
        dsimp only [Pi.sub_apply, id_eq]; linarith [ht.2]
      exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hpt1 : ∀ x ∈ Set.Ioo (0 : ℝ) (1 - 2 * σ),
        (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)) ≤
          Real.sqrt 2 * (1 - x) ^ (-α - 1 / 2) := by
      intro x hx
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have hshift : 0 < 1 - σ - x := by linarith [hx.2]
      have hcmp : 1 - x ≤ 2 * (1 - σ - x) := by linarith [hx.2]
      have hsq : (1 - σ - x) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 * (1 - x) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hshift.le, Real.rpow_neg h1x.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        have hsqrt_le : Real.sqrt (1 - x) ≤ Real.sqrt 2 * Real.sqrt (1 - σ - x) := by
          rw [← Real.sqrt_mul zero_le_two]
          exact Real.sqrt_le_sqrt hcmp
        rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hshift)]
        calc 1 = Real.sqrt (1 - x) * (Real.sqrt (1 - x))⁻¹ :=
              (mul_inv_cancel₀ (Real.sqrt_pos.mpr h1x).ne').symm
          _ ≤ (Real.sqrt 2 * Real.sqrt (1 - σ - x)) * (Real.sqrt (1 - x))⁻¹ :=
              mul_le_mul_of_nonneg_right hsqrt_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
          _ = Real.sqrt (1 - σ - x) * (Real.sqrt 2 * (Real.sqrt (1 - x))⁻¹) := by ring
          _ = (Real.sqrt 2 * (Real.sqrt (1 - x))⁻¹) * Real.sqrt (1 - σ - x) := mul_comm _ _
      calc (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ))
          ≤ (1 - x) ^ (-α) * (Real.sqrt 2 * (1 - x) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg h1x.le _)
        _ = Real.sqrt 2 * ((1 - x) ^ (-α) * (1 - x) ^ (-(1 / 2 : ℝ))) := by ring
        _ = Real.sqrt 2 * (1 - x) ^ (-α - 1 / 2) := by
            rw [← Real.rpow_add h1x]; ring_nf
    calc ∫ x in Set.Ioo (0 : ℝ) (1 - 2 * σ), (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ))
        ≤ ∫ x in Set.Ioo (0 : ℝ) (1 - 2 * σ), Real.sqrt 2 * (1 - x) ^ (-α - 1 / 2) :=
          setIntegral_mono_on hint_left (hdom2.mono_set (fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩))
            measurableSet_Ioo hpt1
      _ ≤ ∫ x in Set.Ioo (0 : ℝ) (1 - σ), Real.sqrt 2 * (1 - x) ^ (-α - 1 / 2) :=
          setIntegral_mono_set hdom2
            (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
              mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith [hx.2]) _))
            (Filter.Eventually.of_forall fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
      _ = Real.sqrt 2 * ∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-α - 1 / 2) :=
          integral_const_mul _ _
  have hright_le : ∫ x in Set.Ioo (1 - 2 * σ) (1 - σ),
      (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)) ≤ 2 * σ ^ (1 / 2 - α) := by
    have hdom3 := (integrableOn_shift_inv_sqrt (σ := σ)).const_mul (σ ^ (-α))
    calc ∫ x in Set.Ioo (1 - 2 * σ) (1 - σ), (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ))
        ≤ ∫ x in Set.Ioo (1 - 2 * σ) (1 - σ), σ ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)) := by
          refine setIntegral_mono_on hint_right hdom3 measurableSet_Ioo fun x hx ↦ ?_
          have h1x : σ ≤ 1 - x := by linarith [hx.2]
          have hpos : 0 < 1 - σ - x := by linarith [hx.2]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hpos.le _)
          rw [Real.rpow_neg (by linarith), Real.rpow_neg hσ0.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hσ0 _) (Real.rpow_le_rpow hσ0.le h1x hα)
      _ = σ ^ (-α) * (2 * Real.sqrt σ) := by
          rw [integral_const_mul, integral_Ioo_shift_inv_sqrt hσ0]
      _ = 2 * σ ^ (1 / 2 - α) := by
          rw [Real.sqrt_eq_rpow, ← mul_assoc, mul_comm (σ ^ (-α)) 2, mul_assoc,
            ← Real.rpow_add hσ0]
          ring_nf
  linarith

private lemma secondApproach_cost_integral_le {α C_c : ℝ} (hα : 0 ≤ α) (hCc : 0 ≤ C_c)
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ → ℝ}
    (hc_bound : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, c x ≤ C_c * (1 - x ^ 2) ^ (-α)) :
    let σ := sigmaOpt n
    let v := secondApproachDensity n
    ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 ≤
      (4 * C_c / Real.pi) *
        (Real.sqrt 2 * (∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-α - 1 / 2)) +
          2 * σ ^ (1 / 2 - α)) := by
  dsimp only
  set σ := sigmaOpt n
  set Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
  set v : ℝ → ℝ := secondApproachDensity n
  have hσ0 := sigmaOpt_pos hn
  have hσ16 := sigmaOpt_le_one_sixteenth hn
  have ha : 0 < 1 - σ := by linarith
  have hΩ_sub : Ω ⊆ Set.Ioo (-1 : ℝ) 1 := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hv_meas : Measurable v := measurable_secondApproachDensity n
  rw [uniformMeasure_eq_smul, Measure.restrict_smul, MeasureTheory.integral_smul_measure,
    show (ENNReal.ofReal (1 - -1))⁻¹.toReal = (1 / 2 : ℝ) by
      rw [show (1 : ℝ) - -1 = 2 by norm_num, ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.toReal_ofReal (by norm_num)]; norm_num,
    smul_eq_mul, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hsub_pos : {x | 0 < v x} = Ω := by
    ext x
    by_cases hx : x ∈ Ω
    · refine iff_of_true ?_ hx
      have hx' : x ∈ Set.Ioo (-(1 - sigmaOpt n)) (1 - sigmaOpt n) := hx
      have hx_div : x / (1 - sigmaOpt n) ∈ Set.Ioo (-1 : ℝ) 1 := by
        rw [Set.mem_Ioo, lt_div_iff₀ ha, div_lt_iff₀ ha]
        exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      have h1t : 0 < 1 - (x / (1 - sigmaOpt n)) ^ 2 := by nlinarith [hx_div.1, hx_div.2]
      simp only [Set.mem_ofPred_eq, v, secondApproachDensity, chebyshevArcsineDensity_def,
        Set.indicator_of_mem hx_div]
      positivity
    · refine iff_of_false ?_ hx
      have hx' : x ∉ Set.Ioo (-(1 - sigmaOpt n)) (1 - sigmaOpt n) := hx
      have hx_div : x / (1 - sigmaOpt n) ∉ Set.Ioo (-1 : ℝ) 1 := by
        rw [Set.mem_Ioo, lt_div_iff₀ ha, div_lt_iff₀ ha]
        intro hmem; apply hx'; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      simp only [Set.mem_ofPred_eq, v, secondApproachDensity, chebyshevArcsineDensity_def,
        Set.indicator_of_notMem hx_div, mul_zero, lt_self_iff_false, not_false_eq_true]
  rw [Measure.restrict_restrict (measurableSet_lt measurable_const hv_meas),
    hsub_pos, Set.inter_eq_left.mpr hΩ_sub]
  by_cases hint_c : IntegrableOn (fun x : ℝ ↦ c x / weightFn v x) Ω volume
  · have hpt_sym : ∀ x ∈ Ω,
        c x / weightFn v x ≤ (2 * C_c / ((1 - σ) ^ (1 / 2 : ℝ) * Real.pi)) *
          ((1 - |x|) ^ (-α) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ))) := by
      intro x hx
      have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := hΩ_sub hx
      have hx_div : x / (1 - σ) ∈ Set.Ioo (-1 : ℝ) 1 := by
        rw [Set.mem_Ioo, lt_div_iff₀ ha, div_lt_iff₀ ha]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx_Ioo.1, hx_Ioo.2]
      have h1t : 0 < 1 - (x / (1 - σ)) ^ 2 := by nlinarith [hx_div.1, hx_div.2]
      have h1ax : 0 < 1 - |x| := by linarith [abs_lt.mpr hx_Ioo]
      have hshift : 0 < 1 - σ - |x| := by linarith [abs_lt.mpr hx]
      have h1x_ge : 1 - |x| ≤ 1 - x ^ 2 := by
        have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        have habs_le : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx_Ioo.1], by linarith [hx_Ioo.2]⟩
        nlinarith [abs_nonneg x]
      have h1t_ge : (1 - σ - |x|) / (1 - σ) ≤ 1 - (x / (1 - σ)) ^ 2 := by
        have hsq : (x / (1 - σ)) ^ 2 = (|x| / (1 - σ)) ^ 2 := by
          rw [← sq_abs, abs_div, abs_of_pos ha]
        have habs_le : |x| / (1 - σ) ≤ 1 :=
          (div_le_one ha).mpr (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        rw [hsq, div_pow]
        have hnum : (1 - σ) * (1 - σ - |x|) ≤ (1 - σ) ^ 2 - |x| ^ 2 := by
          nlinarith [abs_nonneg x]
        have h1_sub : 1 - |x| ^ 2 / (1 - σ) ^ 2 = ((1 - σ) ^ 2 - |x| ^ 2) / (1 - σ) ^ 2 := by
          field_simp [(sq_pos_of_pos ha).ne']
        rw [h1_sub, div_le_div_iff₀ ha (sq_pos_of_pos ha)]
        nlinarith
      rw [weightFn_def, div_inv_eq_mul]
      simp only [v, secondApproachDensity, chebyshevArcsineDensity_def,
        Set.indicator_of_mem hx_div, σ]
      have hc_le : c x ≤ C_c * (1 - |x|) ^ (-α) := by
        refine (hc_bound x hx_Ioo).trans (mul_le_mul_of_nonneg_left ?_ hCc)
        rw [Real.rpow_neg h1x.le, Real.rpow_neg h1ax.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos h1ax _) (Real.rpow_le_rpow h1ax.le h1x_ge hα)
      have hden_le : (Real.pi * Real.sqrt (1 - (x / (1 - σ)) ^ 2))⁻¹ ≤
          Real.pi⁻¹ * ((1 - σ) ^ (1 / 2 : ℝ) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ))) := by
        rw [mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg h1t.le]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
        have hpow1 : (1 - (x / (1 - σ)) ^ 2) ^ (-(1 / 2 : ℝ)) ≤
            ((1 - σ - |x|) / (1 - σ)) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg h1t.le, Real.rpow_neg (div_nonneg hshift.le ha.le)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos hshift ha) _)
            (Real.rpow_le_rpow (div_nonneg hshift.le ha.le) h1t_ge (by norm_num))
        have hpow2 : ((1 - σ - |x|) / (1 - σ)) ^ (-(1 / 2 : ℝ)) =
            (1 - σ) ^ (1 / 2 : ℝ) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow hshift.le (inv_nonneg.mpr ha.le),
            Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, neg_neg, mul_comm]
        exact hpow1.trans_eq hpow2
      calc c x * (2 * (1 - σ)⁻¹ * (Real.pi * Real.sqrt (1 - (x / (1 - σ)) ^ 2))⁻¹)
          ≤ (C_c * (1 - |x|) ^ (-α)) *
              (2 * (1 - σ)⁻¹ *
                (Real.pi⁻¹ * ((1 - σ) ^ (1 / 2 : ℝ) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ))))) :=
            mul_le_mul hc_le (mul_le_mul_of_nonneg_left hden_le (by positivity))
              (by positivity) (by positivity)
        _ = (2 * C_c / Real.pi) * ((1 - σ)⁻¹ * (1 - σ) ^ (1 / 2 : ℝ)) *
              ((1 - |x|) ^ (-α) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ (2 * C_c / ((1 - σ) ^ (1 / 2 : ℝ) * Real.pi)) *
              ((1 - |x|) ^ (-α) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ))) := by
            have hinv_eq : (1 - σ)⁻¹ * (1 - σ) ^ (1 / 2 : ℝ) = ((1 - σ) ^ (1 / 2 : ℝ))⁻¹ := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add ha, ← Real.rpow_neg ha.le]
              ring_nf
            rw [hinv_eq]
            ring_nf
            exact le_rfl
    have hint_pos : IntegrableOn
        (fun x : ℝ ↦ (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)))
        (Set.Ioo (0 : ℝ) (1 - σ)) volume := by
      have h12 : 0 < 1 - 2 * σ := by linarith
      have hsplit2 : Set.Ioo (0 : ℝ) (1 - σ) =
          Set.Ioo (0 : ℝ) (1 - 2 * σ) ∪ Set.Ioo (1 - 2 * σ) (1 - σ) ∪ {1 - 2 * σ} := by
        ext x; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hx1, hx2⟩
          rcases lt_trichotomy x (1 - 2 * σ) with hlt | rfl | hgt
          · exact Or.inl (Or.inl ⟨hx1, hlt⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨hgt, hx2⟩)
        · rintro ((⟨hx1, hx0⟩ | ⟨hx0, hx2⟩) | rfl) <;> constructor <;> linarith
      rw [hsplit2]
      refine ((IntegrableOn.union ?_ ?_).union (integrableOn_singleton (hx := by simp)))
      · have hcont : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)))
            (Set.Icc (0 : ℝ) (1 - 2 * σ)) := by
          refine ContinuousOn.mul ?_ ?_
          · refine (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦ Or.inl ?_
            dsimp only [Pi.sub_apply, id_eq]; linarith [ht.2]
          · refine (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦ Or.inl ?_
            dsimp only [Pi.sub_apply, id_eq]; linarith [ht.2]
        exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      · have hdom_shift := (integrableOn_shift_inv_sqrt (σ := σ)).const_mul (σ ^ (-α))
        refine hdom_shift.mono'
          (((continuous_const.sub continuous_id).measurable.pow_const (-α)).mul
            ((continuous_const.sub continuous_id).measurable.pow_const
              (-(1 / 2 : ℝ)))).aestronglyMeasurable
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            have h1x : σ ≤ 1 - x := by linarith [hx.2]
            have hpos : 0 < 1 - σ - x := by linarith [hx.2]
            rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
              (Real.rpow_nonneg hpos.le _))]
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hpos.le _)
            rw [Real.rpow_neg (by linarith), Real.rpow_neg hσ0.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hσ0 _) (Real.rpow_le_rpow hσ0.le h1x hα))
    have hint_pos_abs : IntegrableOn
        (fun x : ℝ ↦ (1 - |x|) ^ (-α) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ)))
        (Set.Ioo (0 : ℝ) (1 - σ)) volume :=
      hint_pos.congr_fun (fun x hx ↦ by simp [abs_of_pos hx.1]) measurableSet_Ioo
    have hint_neg_abs : IntegrableOn
        (fun x : ℝ ↦ (1 - |x|) ^ (-α) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ)))
        (Set.Ioo (-(1 - σ)) 0) volume := by
      have hcomp := hint_pos_abs.comp_neg
      simpa [abs_neg] using hcomp
    have hsplit : Ω = Set.Ioo (-(1 - σ)) 0 ∪ Set.Ioo (0 : ℝ) (1 - σ) ∪ {0} := by
      ext x; simp only [Ω, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx1, hx2⟩
        rcases lt_trichotomy x 0 with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨hx1, hlt⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨hgt, hx2⟩)
      · rintro ((⟨hx1, hx0⟩ | ⟨hx0, hx2⟩) | rfl) <;> constructor <;> linarith
    have hsing0 : IntegrableOn
        (fun x : ℝ ↦ (1 - |x|) ^ (-α) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ))) {0} volume :=
      integrableOn_singleton (hx := by simp)
    have hdom_even : IntegrableOn
        (fun x : ℝ ↦ (2 * C_c / ((1 - σ) ^ (1 / 2 : ℝ) * Real.pi)) *
          ((1 - |x|) ^ (-α) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ)))) Ω volume := by
      rw [hsplit]
      exact (((hint_neg_abs.union hint_pos_abs).union hsing0).const_mul _)
    have hsym_int : ∫ x in Ω, (1 - |x|) ^ (-α) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ)) =
        2 * ∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)) := by
      have hdisj : Disjoint (Set.Ioo (-(1 - σ)) 0) (Set.Ioo (0 : ℝ) (1 - σ)) := by
        rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
      have hdisj0 : Disjoint (Set.Ioo (-(1 - σ)) 0 ∪ Set.Ioo (0 : ℝ) (1 - σ)) {0} :=
        Disjoint.union_left (by simp) (by simp)
      conv_lhs =>
        rw [hsplit, setIntegral_union hdisj0 (measurableSet_singleton _)
          (hint_neg_abs.union hint_pos_abs) hsing0,
          setIntegral_measure_zero _ (measure_singleton _), add_zero,
          setIntegral_union hdisj measurableSet_Ioo hint_neg_abs hint_pos_abs]
      have hneg_eq : ∫ x in Set.Ioo (-(1 - σ)) 0,
          (1 - |x|) ^ (-α) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ)) =
          ∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith : -(1 - σ) ≤ 0),
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ha.le]
        have hc := intervalIntegral.integral_comp_neg
          (fun x : ℝ ↦ (1 - |x|) ^ (-α) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ)))
          (a := -(1 - σ)) (b := 0)
        simp only [neg_zero, neg_neg, abs_neg] at hc
        rw [hc]
        simp only [intervalIntegral.integral_of_le ha.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by simp [abs_of_pos hx.1]
      have hpos_eq : ∫ x in Set.Ioo (0 : ℝ) (1 - σ),
          (1 - |x|) ^ (-α) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ)) =
          ∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)) :=
        setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by simp [abs_of_pos hx.1]
      linarith
    have hmain : ∫ x in Ω, c x / weightFn v x ≤
        (2 * C_c / ((1 - σ) ^ (1 / 2 : ℝ) * Real.pi)) *
          (2 * ∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ))) := by
      calc ∫ x in Ω, c x / weightFn v x
          ≤ ∫ x in Ω, (2 * C_c / ((1 - σ) ^ (1 / 2 : ℝ) * Real.pi)) *
              ((1 - |x|) ^ (-α) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ))) :=
            setIntegral_mono_on hint_c hdom_even measurableSet_Ioo hpt_sym
        _ = (2 * C_c / ((1 - σ) ^ (1 / 2 : ℝ) * Real.pi)) *
              (2 * ∫ x in Set.Ioo (0 : ℝ) (1 - σ),
                (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ))) := by
            rw [integral_const_mul, hsym_int]
    have h12_half : (1 / 2 : ℝ) * (2 * C_c / ((1 - σ) ^ (1 / 2 : ℝ) * Real.pi) * 2) ≤
        4 * C_c / Real.pi := by
      have hden_ge : 1 / 2 ≤ (1 - σ) ^ (1 / 2 : ℝ) := by
        have h1 : (1 / 4 : ℝ) ≤ 1 - σ := by linarith
        calc (1 / 2 : ℝ) = ((1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
          _ ≤ (1 - σ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
      have hdiv : C_c / ((1 - σ) ^ (1 / 2 : ℝ) * Real.pi) ≤ 2 * C_c / Real.pi := by
        rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
        have hCπ : 0 ≤ C_c * Real.pi := mul_nonneg hCc Real.pi_pos.le
        nlinarith
      calc (1 / 2 : ℝ) * (2 * C_c / ((1 - σ) ^ (1 / 2 : ℝ) * Real.pi) * 2)
          = 2 * (C_c / ((1 - σ) ^ (1 / 2 : ℝ) * Real.pi)) := by ring
        _ ≤ 2 * (2 * C_c / Real.pi) := mul_le_mul_of_nonneg_left hdiv zero_le_two
        _ = 4 * C_c / Real.pi := by ring
    have hkern := integral_Ioo_cost_kernel_le hα hσ0 hσ16
    have hkern_nn : 0 ≤ ∫ x in Set.Ioo (0 : ℝ) (1 - σ),
        (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)) :=
      setIntegral_nonneg measurableSet_Ioo fun x hx ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _)
          (Real.rpow_nonneg (by linarith [hx.2]) _)
    calc (1 / 2 : ℝ) * ∫ x in Ω, c x / weightFn v x
        ≤ (1 / 2 : ℝ) * ((2 * C_c / ((1 - σ) ^ (1 / 2 : ℝ) * Real.pi)) *
            (2 * ∫ x in Set.Ioo (0 : ℝ) (1 - σ),
              (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmain (by norm_num)
      _ = ((1 / 2 : ℝ) * (2 * C_c / ((1 - σ) ^ (1 / 2 : ℝ) * Real.pi) * 2)) *
            ∫ x in Set.Ioo (0 : ℝ) (1 - σ),
              (1 - x) ^ (-α) * (1 - σ - x) ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ (4 * C_c / Real.pi) *
            (Real.sqrt 2 * (∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-α - 1 / 2)) +
              2 * σ ^ (1 / 2 - α)) :=
          mul_le_mul h12_half hkern hkern_nn (by positivity)
  · rw [integral_undef hint_c, mul_zero]
    have hpos1 : 0 ≤ ∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-α - 1 / 2) :=
      setIntegral_nonneg measurableSet_Ioo fun x hx ↦ Real.rpow_nonneg (by linarith [hx.2]) _
    positivity

private lemma secondApproach_cost_lt_half {α C_c : ℝ} (hα : 0 ≤ α) (hα_lt : α < 1 / 2)
    (hCc : 0 ≤ C_c) {n : ℕ} (hn : 1 ≤ n) {c : ℝ → ℝ}
    (hc_bound : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, c x ≤ C_c * (1 - x ^ 2) ^ (-α)) :
    let v := secondApproachDensity n
    ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 ≤
      (4 * C_c / Real.pi) * (Real.sqrt 2 * |1 / 2 - α|⁻¹ + 2) := by
  dsimp only
  set σ := sigmaOpt n
  have hσ0 := sigmaOpt_pos hn
  have hσ16 := sigmaOpt_le_one_sixteenth hn
  have hσ_rpow : σ ^ (1 / 2 - α) ≤ 1 :=
    Real.rpow_le_one hσ0.le (by linarith) (by linarith)
  have h1 := integral_Ioo_one_sub_rpow_le_of_lt_half hα_lt hσ0
  change ∫ x in Set.Ioo 0 (1 - σ), (1 - x) ^ (-α - 1 / 2) ≤ (1 / 2 - α)⁻¹ at h1
  have hsq1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
  have h2σ : 2 * σ ^ (1 / 2 - α) ≤ 2 := by
    simpa using mul_le_mul_of_nonneg_left hσ_rpow (by norm_num : (0 : ℝ) ≤ 2)
  rw [abs_of_pos (by linarith : 0 < 1 / 2 - α)]
  exact (secondApproach_cost_integral_le hα hCc hn hc_bound).trans
    (mul_le_mul_of_nonneg_left (add_le_add hsq1 h2σ) (by positivity))

private lemma secondApproach_cost_eq_half {C_c : ℝ} (hCc : 0 ≤ C_c)
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ → ℝ}
    (hc_bound : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, c x ≤ C_c * (1 - x ^ 2) ^ (-(1 / 2 : ℝ))) :
    let v := secondApproachDensity n
    ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 ≤
      (4 * C_c / Real.pi) * (Real.sqrt 2 * (Real.log (16 / (Real.log 2) ^ 2) + 2) + 2) *
        (1 + Real.log (n : ℝ)) := by
  dsimp only
  set σ := sigmaOpt n
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hσ0 := sigmaOpt_pos hn
  have hσ16 := sigmaOpt_le_one_sixteenth hn
  have hσ_lb : (Real.log 2) ^ 2 / (16 * (n : ℝ) ^ 2) ≤ σ := sigmaOpt_lower_bound hn
  have hinv_σ : σ⁻¹ ≤ (16 / (Real.log 2) ^ 2) * (n : ℝ) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hσ0]
    have hmul := mul_le_mul_of_nonneg_left hσ_lb
      (by positivity : 0 ≤ (16 / (Real.log 2) ^ 2) * (n : ℝ) ^ 2)
    have hcancel : (16 / (Real.log 2) ^ 2) * (n : ℝ) ^ 2 *
        ((Real.log 2) ^ 2 / (16 * (n : ℝ) ^ 2)) = 1 := by
      field_simp [hlog2_pos.ne', (Nat.cast_pos.mpr hn).ne']
    linarith
  have hlog_inv : -Real.log σ ≤
      (Real.log (16 / (Real.log 2) ^ 2) + 2) * (1 + Real.log (n : ℝ)) := by
    rw [← Real.log_inv]
    have hle1 : Real.log σ⁻¹ ≤ Real.log ((16 / (Real.log 2) ^ 2) * (n : ℝ) ^ 2) :=
      Real.log_le_log (inv_pos.mpr hσ0) hinv_σ
    rw [Real.log_mul (by positivity) (pow_ne_zero 2 (Nat.cast_pos.mpr hn).ne'),
      Real.log_pow] at hle1
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    have hconst_nn : 0 ≤ Real.log (16 / (Real.log 2) ^ 2) := by
      refine Real.log_nonneg ?_
      have hlog2_lt1 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have hsq_le1 : (Real.log 2) ^ 2 ≤ 1 := by nlinarith
      rw [one_le_div (sq_pos_of_pos hlog2_pos)]; linarith
    push_cast at hle1
    nlinarith
  have hmaster := secondApproach_cost_integral_le (by norm_num : (0 : ℝ) ≤ 1 / 2) hCc hn hc_bound
  dsimp only at hmaster
  have h1' : ∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-(1 / 2 : ℝ) - 1 / 2) = -Real.log σ := by
    convert integral_Ioo_one_sub_inv_eq_neg_log hσ0 (by linarith) using 2
    ext x; congr 1; norm_num
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hpow0 : σ ^ (1 / 2 - (1 / 2 : ℝ)) = 1 := by simp
  rw [h1', hpow0] at hmaster
  refine hmaster.trans ?_
  have h2_le : (2 : ℝ) ≤ 2 * (1 + Real.log (n : ℝ)) := by linarith
  calc (4 * C_c / Real.pi) * (Real.sqrt 2 * -Real.log σ + 2 * 1)
      ≤ (4 * C_c / Real.pi) *
          (Real.sqrt 2 * ((Real.log (16 / (Real.log 2) ^ 2) + 2) * (1 + Real.log (n : ℝ))) +
            2 * (1 + Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_nonneg 2]) (by positivity)
    _ = (4 * C_c / Real.pi) * (Real.sqrt 2 * (Real.log (16 / (Real.log 2) ^ 2) + 2) + 2) *
          (1 + Real.log (n : ℝ)) := by ring

private lemma secondApproach_cost_gt_half {α C_c : ℝ} (hα_gt : 1 / 2 < α)
    (hCc : 0 ≤ C_c) {n : ℕ} (hn : 1 ≤ n) {c : ℝ → ℝ}
    (hc_bound : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, c x ≤ C_c * (1 - x ^ 2) ^ (-α)) :
    let v := secondApproachDensity n
    ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 ≤
      (4 * C_c / Real.pi) * (Real.sqrt 2 * |α - 1 / 2|⁻¹ + 2) *
        (16 / (Real.log 2) ^ 2) ^ |α - 1 / 2| * (n : ℝ) ^ (2 * α - 1) := by
  dsimp only
  set σ := sigmaOpt n
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hσ0 := sigmaOpt_pos hn
  have hσ16 := sigmaOpt_le_one_sixteenth hn
  have hσ_lb : (Real.log 2) ^ 2 / (16 * (n : ℝ) ^ 2) ≤ σ := sigmaOpt_lower_bound hn
  have hinv_σ : σ⁻¹ ≤ (16 / (Real.log 2) ^ 2) * (n : ℝ) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hσ0]
    have hmul := mul_le_mul_of_nonneg_left hσ_lb
      (by positivity : 0 ≤ (16 / (Real.log 2) ^ 2) * (n : ℝ) ^ 2)
    have hcancel : (16 / (Real.log 2) ^ 2) * (n : ℝ) ^ 2 *
        ((Real.log 2) ^ 2 / (16 * (n : ℝ) ^ 2)) = 1 := by
      field_simp [hlog2_pos.ne', (Nat.cast_pos.mpr hn).ne']
    linarith
  have hp : 0 < α - 1 / 2 := by linarith
  have hσ_pow : σ ^ (1 / 2 - α) ≤
      (16 / (Real.log 2) ^ 2) ^ |α - 1 / 2| * (n : ℝ) ^ (2 * α - 1) := by
    rw [abs_of_pos hp, show 1 / 2 - α = -(α - 1 / 2) by ring, Real.rpow_neg hσ0.le,
      ← Real.inv_rpow hσ0.le]
    calc (σ⁻¹) ^ (α - 1 / 2) ≤ ((16 / (Real.log 2) ^ 2) * (n : ℝ) ^ 2) ^ (α - 1 / 2) :=
          Real.rpow_le_rpow (inv_nonneg.mpr hσ0.le) hinv_σ hp.le
      _ = (16 / (Real.log 2) ^ 2) ^ (α - 1 / 2) * ((n : ℝ) ^ 2) ^ (α - 1 / 2) :=
          Real.mul_rpow (by positivity) (sq_nonneg _)
      _ = (16 / (Real.log 2) ^ 2) ^ (α - 1 / 2) * (n : ℝ) ^ (2 * α - 1) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
          push_cast; ring_nf
  have h1 := integral_Ioo_one_sub_rpow_le_of_gt_half hα_gt hσ0 (by linarith)
  change ∫ x in Set.Ioo 0 (1 - σ), (1 - x) ^ (-α - 1 / 2) ≤
    (α - 1 / 2)⁻¹ * σ ^ (1 / 2 - α) at h1
  have hsq1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
  rw [abs_of_pos hp] at hσ_pow ⊢
  calc ∫ x in {x | 0 < secondApproachDensity n x},
        c x / weightFn (secondApproachDensity n) x ∂uniformMeasure (-1) 1
      ≤ (4 * C_c / Real.pi) *
          (Real.sqrt 2 * ((α - 1 / 2)⁻¹ * σ ^ (1 / 2 - α)) + 2 * σ ^ (1 / 2 - α)) :=
        (secondApproach_cost_integral_le (by linarith) hCc hn hc_bound).trans
          (mul_le_mul_of_nonneg_left (add_le_add_left hsq1 _) (by positivity))
    _ = (4 * C_c / Real.pi) * (Real.sqrt 2 * (α - 1 / 2)⁻¹ + 2) * σ ^ (1 / 2 - α) := by ring
    _ ≤ (4 * C_c / Real.pi) * (Real.sqrt 2 * (α - 1 / 2)⁻¹ + 2) *
          ((16 / (Real.log 2) ^ 2) ^ (α - 1 / 2) * (n : ℝ) ^ (2 * α - 1)) :=
        mul_le_mul_of_nonneg_left hσ_pow (by positivity)
    _ = (4 * C_c / Real.pi) * (Real.sqrt 2 * (α - 1 / 2)⁻¹ + 2) *
          (16 / (Real.log 2) ^ 2) ^ (α - 1 / 2) * (n : ℝ) ^ (2 * α - 1) := by ring

/-- **Theorem 4 (`\label{thm:second-approach}`, sharp across all `α ≥ 0`)**:
Using the cost-agnostic subdomain Chebyshev sampling measure `\eqref{mu-sigma-adjust}` with
`σ = sigmaOpt n = (2^(1/n) - 1)² / 16` and `m = ⌈8 κ_w log(3 n / ε)⌉` samples
(`n ≥ log(2) / log(1 + √8)`), under `c(x) ≤ C_c (1 - x²)^(-α)` on `(-1, 1)` (`α ≥ 0`, `C_c ≥ 0`),
there exist constants `C₀, C_{1/2}, C_{hi} > 0` independent of `n, ε` such that:
1. `C_exp ≤ C₀ n log(3 n / ε)` for `0 ≤ α < 1 / 2`,
   `C_exp ≤ C_{1/2} n (1 + log n) log(3 n / ε)` for `α = 1 / 2`, and
   `C_exp ≤ C_{hi} n^(2 α) log(3 n / ε)` for `α > 1 / 2`;
2. With probability at least `1 - ε`, for every `e ∈ ℂ^m`, the weighted least-squares estimator
   `pHat ∈ 𝒫` is **unique** (`∃! pHat`) and satisfies the quasi-best `L²_ϱ(D)` and `L^∞_ϱ(D)`
   bounds with error constant `16 n / √ε`. -/
theorem second_approach_recovery_and_cost {α C_c : ℝ} (hα : 0 ≤ α) (hCc : 0 ≤ C_c) :
    ∃ (C₀ C_half C_hi : ℝ), 0 < C₀ ∧ 0 < C_half ∧ 0 < C_hi ∧
      ∀ (n : ℕ) (hn : 1 ≤ n),
        Real.log 2 / Real.log (1 + Real.sqrt 8) ≤ (n : ℝ) →
        ∀ {c : ℝ → ℝ}, (∀ y, 0 ≤ c y) →
          (∀ x ∈ Set.Ioo (-1 : ℝ) 1, c x ≤ C_c * (1 - x ^ 2) ^ (-α)) →
          ∀ {f : ℝ → ℂ}, Measurable f → ∀ (hf : MemLp f 2 (uniformMeasure (-1) 1)),
            eLpNorm (f - ((polyApproxSpace n hn).bestApprox hf).1) ⊤
              (uniformMeasure (-1) 1) ≠ ⊤ →
            ∀ {ε : ℝ}, 0 < ε → ε < 1 →
              let P := polyApproxSpace n hn
              let σ := sigmaOpt n
              let Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
              let v : ℝ → ℝ := secondApproachDensity n
              let m : ℕ := Nat.ceil (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
                Real.log (3 * (P.dim : ℝ) / ε))
              (α < 1 / 2 →
                expectedCost c (samplingMeasure (uniformMeasure (-1) 1) v) m ≤
                  C₀ * (n : ℝ) * Real.log (3 * (n : ℝ) / ε)) ∧
              (α = 1 / 2 →
                expectedCost c (samplingMeasure (uniformMeasure (-1) 1) v) m ≤
                  C_half * (n : ℝ) * (1 + Real.log (n : ℝ)) * Real.log (3 * (n : ℝ) / ε)) ∧
              (1 / 2 < α →
                expectedCost c (samplingMeasure (uniformMeasure (-1) 1) v) m ≤
                  C_hi * (n : ℝ) ^ (2 * α) * Real.log (3 * (n : ℝ) / ε)) ∧
              1 - ε ≤
                (Measure.pi (fun _ : Fin m ↦ samplingMeasure (uniformMeasure (-1) 1) v)).real
                  {x : Fin m → ℝ | ∀ (e : Fin m → ℂ),
                    (∃! pHat : P.carrier,
                      IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat) ∧
                    ∀ (pHat : P.carrier),
                      IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat →
                      subdomainL2Norm (f - pHat.1) Set.univ (uniformMeasure (-1) 1) ≤
                        subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
                          (16 * (n : ℝ) / Real.sqrt ε) *
                            (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ
                              (uniformMeasure (-1) 1) +
                              Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) ∧
                      subdomainEssSupNorm (f - pHat.1) Set.univ (uniformMeasure (-1) 1) ≤
                        subdomainEssSupNorm (f - (P.bestApprox hf).1) Set.univ
                          (uniformMeasure (-1) 1) +
                          (16 * (n : ℝ) / Real.sqrt ε) *
                            (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ
                              (uniformMeasure (-1) 1) +
                              Real.sqrt (∑ i : Fin m, Complex.normSq (e i)))} := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B_pref : ℝ := 16 + 1 / Real.log 3
  let A₀ : ℝ := (4 * C_c / Real.pi) * (Real.sqrt 2 * |1 / 2 - α|⁻¹ + 2)
  let A_half : ℝ := (4 * C_c / Real.pi) *
    (Real.sqrt 2 * (Real.log (16 / (Real.log 2) ^ 2) + 2) + 2)
  let A_hi : ℝ := (4 * C_c / Real.pi) *
    (Real.sqrt 2 * |α - 1 / 2|⁻¹ + 2) * (16 / (Real.log 2) ^ 2) ^ |α - 1 / 2|
  let K₀ : ℝ := B_pref * A₀ + 1
  let K_half : ℝ := B_pref * A_half + 1
  let K_hi : ℝ := B_pref * A_hi + 1
  have hB_nn : 0 ≤ B_pref := by dsimp only [B_pref]; positivity
  have hA0_nn : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hAhalf_nn : 0 ≤ A_half := by
    dsimp only [A_half]
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hconst_nn : 0 ≤ Real.log (16 / (Real.log 2) ^ 2) := by
      refine Real.log_nonneg ?_
      have hsq_le1 : (Real.log 2) ^ 2 ≤ 1 := by nlinarith
      rw [one_le_div (sq_pos_of_pos hlog2_pos)]; linarith
    positivity
  have hAhi_nn : 0 ≤ A_hi := by
    dsimp only [A_hi]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have hK0_pos : 0 < K₀ := by dsimp only [K₀]; linarith [mul_nonneg hB_nn hA0_nn]
  have hKhalf_pos : 0 < K_half := by dsimp only [K_half]; linarith [mul_nonneg hB_nn hAhalf_nn]
  have hKhi_pos : 0 < K_hi := by dsimp only [K_hi]; linarith [mul_nonneg hB_nn hAhi_nn]
  refine ⟨K₀, K_half, K_hi, hK0_pos, hKhalf_pos, hKhi_pos, ?_⟩
  intro n hn hn_log c hc_nn hc_bound f hf_meas hf hf_ess ε hε0 hε1
  dsimp only
  set σ := sigmaOpt n
  set Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
  set v : ℝ → ℝ := secondApproachDensity n
  set P := polyApproxSpace n hn
  have hσ0 := sigmaOpt_pos hn
  have hσ16 := sigmaOpt_le_one_sixteenth hn
  have ha : 0 < 1 - σ := by linarith
  have hv_meas : Measurable v := measurable_secondApproachDensity n
  have hv_nn : ∀ y, 0 ≤ v y := secondApproachDensity_nonneg n
  have hv_int : ∫ y, v y ∂uniformMeasure (-1) 1 = 1 := integral_secondApproachDensity hn
  have hv_pos_Ω : ∀ᵐ y ∂((uniformMeasure (-1) 1).restrict Ω), 0 < v y := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    have hy_div : y / (1 - σ) ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [Set.mem_Ioo, lt_div_iff₀ ha, div_lt_iff₀ ha]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1t : 0 < 1 - (y / (1 - σ)) ^ 2 := by nlinarith [hy_div.1, hy_div.2]
    simp only [v, secondApproachDensity, chebyshevArcsineDensity_def,
      Set.indicator_of_mem hy_div, σ]
    positivity
  have hκw_le : subdomainWeightedChristoffelConst P Ω (weightFn v) ≤ 2 * (n : ℝ) :=
    subdomainWeightedChristoffelConst_secondApproach_le n hn
  have hκw_fin : essSup (fun y ↦ ENNReal.ofReal (weightFn v y * subdomainChristoffelFun P Ω y))
      ((uniformMeasure (-1) 1).restrict Ω) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * (n : ℝ)))
      (essSup_le_of_ae_le (ENNReal.ofReal (2 * (n : ℝ))) ?_)
    change ∀ᵐ y ∂((uniformMeasure (-1) 1).restrict Ω),
      ENNReal.ofReal (weightFn v y * subdomainChristoffelFun P Ω y) ≤ ENNReal.ofReal (2 * (n : ℝ))
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    have hy_div : y / (1 - σ) ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [Set.mem_Ioo, lt_div_iff₀ ha, div_lt_iff₀ ha]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1t : 0 < 1 - (y / (1 - σ)) ^ 2 := by nlinarith [hy_div.1, hy_div.2]
    have hs_ne : Real.sqrt (1 - (y / (1 - σ)) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
    have hw_eq : weightFn v y =
        (1 / 2 : ℝ) * (1 - σ) * Real.pi * Real.sqrt (1 - (y / (1 - σ)) ^ 2) := by
      rw [weightFn_def]
      simp only [v, secondApproachDensity, chebyshevArcsineDensity_def,
        Set.indicator_of_mem hy_div, σ]
      set s := Real.sqrt (1 - (y / (1 - σ)) ^ 2)
      field_simp [ha.ne', Real.pi_pos.ne', hs_ne]
    have hK_le : subdomainChristoffelFun P Ω y ≤
        (1 - σ)⁻¹ * (4 * (n : ℝ) / (Real.pi * (1 - (y / (1 - σ)) ^ 2) ^ (1 / 2 : ℝ))) :=
      (subdomainChristoffelFun_polyApproxSpace_Ioo_le n hn hσ0.le (by linarith) y).trans
        (mul_le_mul_of_nonneg_left (christoffelFun_polyApproxSpace_le_envelope n hn hy_div)
          (inv_nonneg.mpr ha.le))
    rw [← Real.sqrt_eq_rpow] at hK_le
    rw [hw_eq]
    set s := Real.sqrt (1 - (y / (1 - σ)) ^ 2)
    calc (1 / 2 : ℝ) * (1 - σ) * Real.pi * s * subdomainChristoffelFun P Ω y
        ≤ (1 / 2 : ℝ) * (1 - σ) * Real.pi * s *
            ((1 - σ)⁻¹ * (4 * (n : ℝ) / (Real.pi * s))) :=
          mul_le_mul_of_nonneg_left hK_le (by positivity)
      _ = 2 * (n : ℝ) := by
          field_simp [ha.ne', Real.pi_pos.ne', hs_ne]; norm_num
  obtain ⟨hrec, hcost⟩ := main_example_recovery_and_cost n hn (by norm_num : (1 : ℝ) < 2)
    hn_log hσ0.le (le_rfl : σ ≤ ((2 : ℝ) ^ ((n : ℝ)⁻¹) - 1) ^ 2 / 16)
    hv_meas hv_nn hv_int hv_pos_Ω hc_nn hκw_fin hf_meas hf hf_ess hε0 hε1
  have hdim_eq : (P.dim : ℝ) = (n : ℝ) := by exact_mod_cast polyApproxSpace_dim n hn
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 3 ≤ Real.log (3 * (P.dim : ℝ) / ε) := by
    have hn_ge1 : (1 : ℝ) ≤ (P.dim : ℝ) := Nat.one_le_cast.mpr P.one_le_dim
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hε0]
    nlinarith
  have hlog_pos : 0 < Real.log (3 * (n : ℝ) / ε) := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    refine Real.log_pos ?_; rw [one_lt_div hε0]; linarith
  have hbracket : 8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
      Real.log (3 * (P.dim : ℝ) / ε) + 1 ≤
      B_pref * (n : ℝ) * Real.log (3 * (n : ℝ) / ε) := by
    rw [hdim_eq] at hlog_ge ⊢
    have h1 : 8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
        Real.log (3 * (n : ℝ) / ε) ≤ 16 * (n : ℝ) * Real.log (3 * (n : ℝ) / ε) := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hκw_le (by norm_num : (0 : ℝ) ≤ 8)) hlog_pos.le
      linarith [show 8 * (2 * (n : ℝ)) * Real.log (3 * (n : ℝ) / ε) =
        16 * (n : ℝ) * Real.log (3 * (n : ℝ) / ε) by ring]
    have h2 : 1 ≤ (1 / Real.log 3) * (n : ℝ) * Real.log (3 * (n : ℝ) / ε) := by
      have hprod : 1 ≤ (1 / Real.log 3) * Real.log (3 * (n : ℝ) / ε) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog3_pos]; linarith
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      nlinarith [mul_nonneg (inv_nonneg.mpr hlog3_pos.le) hlog_pos.le]
    dsimp only [B_pref]
    linarith [show (16 + 1 / Real.log 3) * (n : ℝ) * Real.log (3 * (n : ℝ) / ε) =
      16 * (n : ℝ) * Real.log (3 * (n : ℝ) / ε) +
      (1 / Real.log 3) * (n : ℝ) * Real.log (3 * (n : ℝ) / ε) by ring]
  have hint_nn : 0 ≤ ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 :=
    setIntegral_nonneg (measurableSet_lt measurable_const hv_meas) fun x _ ↦
      div_nonneg (hc_nn x) (weightFn_nonneg hv_nn x)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  refine ⟨fun hα_lt ↦ ?_, fun hα_eq ↦ ?_, fun hα_gt ↦ ?_, ?_⟩
  · have hint_le : ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 ≤ A₀ :=
      secondApproach_cost_lt_half hα hα_lt hCc hn hc_bound
    calc expectedCost c (samplingMeasure (uniformMeasure (-1) 1) v) _
        ≤ (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
            Real.log (3 * (P.dim : ℝ) / ε) + 1) *
            ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 := hcost
      _ ≤ (B_pref * (n : ℝ) * Real.log (3 * (n : ℝ) / ε)) * A₀ :=
          mul_le_mul hbracket hint_le hint_nn (by positivity)
      _ = (B_pref * A₀) * ((n : ℝ) * Real.log (3 * (n : ℝ) / ε)) := by ring
      _ ≤ K₀ * ((n : ℝ) * Real.log (3 * (n : ℝ) / ε)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [K₀]; linarith)
            (mul_nonneg (Nat.cast_nonneg n) hlog_pos.le)
      _ = K₀ * (n : ℝ) * Real.log (3 * (n : ℝ) / ε) := by ring
  · subst hα_eq
    have hint_le : ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 ≤
        A_half * (1 + Real.log (n : ℝ)) :=
      secondApproach_cost_eq_half hCc hn hc_bound
    calc expectedCost c (samplingMeasure (uniformMeasure (-1) 1) v) _
        ≤ (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
            Real.log (3 * (P.dim : ℝ) / ε) + 1) *
            ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 := hcost
      _ ≤ (B_pref * (n : ℝ) * Real.log (3 * (n : ℝ) / ε)) *
            (A_half * (1 + Real.log (n : ℝ))) :=
          mul_le_mul hbracket hint_le hint_nn (by positivity)
      _ = (B_pref * A_half) * ((n : ℝ) * (1 + Real.log (n : ℝ)) * Real.log (3 * (n : ℝ) / ε)) := by
          ring
      _ ≤ K_half * ((n : ℝ) * (1 + Real.log (n : ℝ)) * Real.log (3 * (n : ℝ) / ε)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [K_half]; linarith)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) hlog_pos.le)
      _ = K_half * (n : ℝ) * (1 + Real.log (n : ℝ)) * Real.log (3 * (n : ℝ) / ε) := by ring
  · have hint_le : ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 ≤
        A_hi * (n : ℝ) ^ (2 * α - 1) :=
      secondApproach_cost_gt_half hα_gt hCc hn hc_bound
    have hn_2α : (n : ℝ) * (n : ℝ) ^ (2 * α - 1) = (n : ℝ) ^ (2 * α) := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add (Nat.cast_pos.mpr hn)]
      ring_nf
    calc expectedCost c (samplingMeasure (uniformMeasure (-1) 1) v) _
        ≤ (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
            Real.log (3 * (P.dim : ℝ) / ε) + 1) *
            ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 := hcost
      _ ≤ (B_pref * (n : ℝ) * Real.log (3 * (n : ℝ) / ε)) *
            (A_hi * (n : ℝ) ^ (2 * α - 1)) :=
          mul_le_mul hbracket hint_le hint_nn (by positivity)
      _ = (B_pref * A_hi) * (((n : ℝ) * (n : ℝ) ^ (2 * α - 1)) * Real.log (3 * (n : ℝ) / ε)) := by
          ring
      _ = (B_pref * A_hi) * ((n : ℝ) ^ (2 * α) * Real.log (3 * (n : ℝ) / ε)) := by rw [hn_2α]
      _ ≤ K_hi * ((n : ℝ) ^ (2 * α) * Real.log (3 * (n : ℝ) / ε)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [K_hi]; linarith)
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hlog_pos.le)
      _ = K_hi * (n : ℝ) ^ (2 * α) * Real.log (3 * (n : ℝ) / ε) := by ring
  · dsimp only [σ, Ω, v, P] at hv_meas hv_nn hv_int hv_pos_Ω hκw_fin hlog_ge hrec ⊢
    exact poly_recovery_and_uniqueness_prob n hn hσ0.le (by linarith)
      hv_meas hv_nn hv_int hv_pos_Ω hκw_fin hf hlog_ge hrec

end TheoremFour

/-! ### 3. Remark 1: Exponential Remez Growth under Subquadratic `σ` Decay -/

section RemarkOne

/-- Lower bound `exp(√σ / 2) ≤ ρ_σ` for `0 < σ < 1` (Section 4.3, Remark 1). -/
theorem rhoSigma_ge_exp_half_sqrt {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    Real.exp (Real.sqrt σ / 2) ≤ rhoSigma σ := by
  have hden : 0 < 1 - σ := sub_pos.mpr hσ1
  have hrad_ge : σ ≤ 2 * σ - σ ^ 2 := by nlinarith
  have hsqrt_le_rad : Real.sqrt σ ≤ Real.sqrt (2 * σ - σ ^ 2) := Real.sqrt_le_sqrt hrad_ge
  have hρ_ge : 1 + Real.sqrt σ ≤ rhoSigma σ := by
    rw [rhoSigma_def]
    calc 1 + Real.sqrt σ = (1 + Real.sqrt σ) / 1 := (div_one _).symm
      _ ≤ (1 + Real.sqrt σ) / (1 - σ) :=
          div_le_div_of_nonneg_left (by positivity) hden (by linarith)
      _ ≤ (1 + Real.sqrt (2 * σ - σ ^ 2)) / (1 - σ) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
  have hsqrt_lt1 : Real.sqrt σ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hσ0.le hσ1
  have hexp_le : Real.exp (Real.sqrt σ / 2) ≤ 1 + Real.sqrt σ := by
    have ht0 : 0 ≤ Real.sqrt σ / 2 := by positivity
    have ht1 : Real.sqrt σ / 2 ≤ 1 / 2 := by linarith
    have hexp_neg := Real.add_one_le_exp (-(Real.sqrt σ / 2))
    have hinv : Real.exp (Real.sqrt σ / 2) = (Real.exp (-(Real.sqrt σ / 2)))⁻¹ := by
      rw [Real.exp_neg, inv_inv]
    rw [hinv, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h1 : 1 - Real.sqrt σ / 2 ≤ Real.exp (-(Real.sqrt σ / 2)) := by linarith
    calc (1 : ℝ) ≤ (1 + Real.sqrt σ) * (1 - Real.sqrt σ / 2) := by
          nlinarith [Real.sqrt_nonneg σ]
      _ ≤ (1 + Real.sqrt σ) * Real.exp (-(Real.sqrt σ / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  exact hexp_le.trans hρ_ge

/-- **Remark 1 (Section 4.3, lines 783–784)**: if `σ⁻¹ = c₀ n^β` with `c₀ > 0` and `0 < β < 2`,
then `(ρ_σ)^n ≥ exp((2 √c₀)⁻¹ n^(1 - β / 2))`, showing exponential blowup whenever `σ` decays
slower than `1 / n²`. -/
theorem rhoSigma_rpow_n_ge_exp_of_subquadratic_decay {n : ℕ} (hn : 1 ≤ n)
    {c₀ β : ℝ} (hc₀ : 0 < c₀) (hβ : β < 2)
    (hσ_lt1 : (c₀ * (n : ℝ) ^ β)⁻¹ < 1) :
    Real.exp ((2 * Real.sqrt c₀)⁻¹ * (n : ℝ) ^ (1 - β / 2)) ≤
      (rhoSigma ((c₀ * (n : ℝ) ^ β)⁻¹)) ^ n := by
  have h1β : 0 < 1 - β / 2 := by linarith [hβ]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hσ0 : 0 < (c₀ * (n : ℝ) ^ β)⁻¹ := by positivity
  have hexp1 := pow_le_pow_left₀ (Real.exp_pos _).le (rhoSigma_ge_exp_half_sqrt hσ0 hσ_lt1) n
  rw [← Real.exp_nat_mul] at hexp1
  have hexp_eq : (n : ℝ) * (Real.sqrt ((c₀ * (n : ℝ) ^ β)⁻¹) / 2) =
      (2 * Real.sqrt c₀)⁻¹ * (n : ℝ) ^ (1 - β / 2) := by
    rw [Real.sqrt_inv, Real.sqrt_mul hc₀.le, Real.sqrt_eq_rpow ((n : ℝ) ^ β),
      ← Real.rpow_mul hn_pos.le, mul_inv, mul_inv,
      ← Real.rpow_neg hn_pos.le]
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    have hmul : (n : ℝ) ^ (1 : ℝ) * ((Real.sqrt c₀)⁻¹ * (n : ℝ) ^ (-(β * (1 / 2))) / 2) =
        (2 * Real.sqrt c₀)⁻¹ * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(β * (1 / 2)))) := by
      rw [mul_inv]; ring
    rw [hmul, ← Real.rpow_add hn_pos]
    ring_nf
  rwa [hexp_eq] at hexp1

end RemarkOne

end Papers.arxiv_2502_10613
