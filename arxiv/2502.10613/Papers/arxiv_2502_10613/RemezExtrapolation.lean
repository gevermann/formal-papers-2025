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

public import Papers.arxiv_2502_10613.FullDomainRecovery
public import Papers.arxiv_2502_10613.LegendrePolynomials

import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Remez Constant Estimates and Subdomain-to-Full-Domain Polynomial Recovery

Formalizes Section 4.1 (Lemma 2, and Corollary 1) of Ben Adcock, *Function recovery and optimal
sampling in the
presence of nonuniform evaluation costs* (`arXiv:2502.10613`), under standard Lean axioms:

1. **Conformal Joukowski radius `rhoSigma` (`\eqref{rho-sigma-def}`)**:
   `ρ_σ = (1 + √(2σ - σ²)) / (1 - σ)`, solving `(ρ_σ + ρ_σ⁻¹) / 2 = 1 / (1 - σ)` in `(1, ∞)`,
   together with `(√(1 - σ))⁻¹ ≤ ρ_σ` and `ρ_σ ≤ 1 + 4 √σ` for `0 < σ ≤ 1 / 2`.
2. **Orthonormal rescaled Legendre basis on `(-(1 - σ), 1 - σ)`**:
   `Φ_i(x) = (1 - σ)^(-1/2) ϕ_i(x / (1 - σ))` forms an orthonormal basis of `L²_ϱ(Ω)`.
3. **Remez constant bounds (Lemma 2)**:
   `ℛ(𝒫, L²_ϱ(Ω), L²_ϱ(D)) ≤ ℛ(𝒫, L^∞_ϱ(Ω), L²_ϱ(D)) ≤ (1 - σ)^(-1/2) n ρ_σ^(n - 1) ≤ n ρ_σ^n`.
4. **Main example recovery and cost corollary (Corollary 1)**:
   when `0 ≤ σ ≤ (r^(1/n) - 1)² / 16` and `n ≥ log(r) / log(1 + √8)`, `ρ_σ^n ≤ r`, yielding
   quasi-best `L²_ϱ(D)` and `L^∞_ϱ(D)` recovery with error constant `8 r n / √ε`.

## Main declarations

* `Papers.arxiv_2502_10613.rhoSigma`, `Papers.arxiv_2502_10613.one_lt_rhoSigma`,
  `Papers.arxiv_2502_10613.half_rhoSigma_add_inv`,
  `Papers.arxiv_2502_10613.rhoSigma_le_one_add_four_mul_sqrt`.
* `Papers.arxiv_2502_10613.rescaledLegendreFun`,
  `Papers.arxiv_2502_10613.orthonormal_rescaledLegendreLp`.
* `Papers.arxiv_2502_10613.remezConst_polyApproxSpace_le`,
  `Papers.arxiv_2502_10613.remezConst_polyApproxSpace_le_rpow_n`.
* `Papers.arxiv_2502_10613.sigma_le_half_of_le_rpow_sub_sq`,
  `Papers.arxiv_2502_10613.main_example_recovery_and_cost`.

## Source correspondence

* `CostFunctionsMCQMC2024-rev-v4-clean.tex` (`arXiv:2502.10613`):
  - Section 4.1 (`\label{lem:Remez}`, `\eqref{rho-sigma-def}`): `rhoSigma`,
    `half_rhoSigma_add_inv`, `remezConst_polyApproxSpace_le`,
    `remezConst_polyApproxSpace_le_rpow_n`.
  - Section 4.1 (`\label{cor:main-examp-recov}`, `\eqref{sigma-scale-n}`, `\eqref{C-exp-bd-poly}`):
    `sigma_le_half_of_le_rpow_sub_sq`, `main_example_recovery_and_cost`.

## Formalization Notes

* Section 4.1, Lemma 2 (`\label{lem:Remez}`, lines 566–595): the proof defines the orthonormal
  basis `Φ_i(x) = (1 - σ)^(-1/2) ϕ_i(x / (1 - σ))` of `L²_ϱ(Ω)` (line 581) but omits the factor
  `(1 - σ)^(-1/2)` when evaluating `‖Φ_i‖_{L^∞_ϱ(D)}` (line 589), stating the upper bound as
  `n (ρ_σ)^(n - 1)` instead of `(1 - σ)^(-1/2) n (ρ_σ)^(n - 1)`. At `n = 1` (`𝒫 = ℙ₀`), the
  constant function `p(x) = (1 - σ)^(-1/2)` has `‖p‖_{L²_ϱ(Ω)} = 1` and
  `‖p‖_{L^∞_ϱ(D)} = (1 - σ)^(-1/2) > 1 = 1 · (ρ_σ)^0` for all `0 < σ < 1`. Restoring
  `(1 - σ)^(-1/2)` (`remezConst_polyApproxSpace_le`) and using `(1 - σ)^(-1/2) ≤ ρ_σ` gives
  `ℛ ≤ n (ρ_σ)^n` (`remezConst_polyApproxSpace_le_rpow_n`), preserving Corollary 1 intact.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ComplexConjugate InnerProductSpace Polynomial

namespace Papers.arxiv_2502_10613

/-! ### 1. Conformal Joukowski Radius `ρ_σ` (`\eqref{rho-sigma-def}`) -/

section RhoSigma

/-- Conformal Joukowski parameter `\eqref{rho-sigma-def}`:
`ρ_σ = (1 + √(2σ - σ²)) / (1 - σ)`. -/
def rhoSigma (σ : ℝ) : ℝ :=
  (1 + Real.sqrt (2 * σ - σ ^ 2)) / (1 - σ)

/-- Definitional unfolding of `rhoSigma`. -/
lemma rhoSigma_def (σ : ℝ) :
    rhoSigma σ = (1 + Real.sqrt (2 * σ - σ ^ 2)) / (1 - σ) := rfl

/-- At `σ = 0`, `rhoSigma 0 = 1`. -/
@[simp] lemma rhoSigma_zero : rhoSigma 0 = 1 := by
  simp [rhoSigma_def]

/-- For `0 < σ < 1`, `1 < rhoSigma σ`. -/
theorem one_lt_rhoSigma {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : 1 < rhoSigma σ := by
  have hrad : 0 < 2 * σ - σ ^ 2 := by nlinarith
  have hden : 0 < 1 - σ := sub_pos.mpr hσ1
  rw [rhoSigma_def, one_lt_div hden]
  linarith [Real.sqrt_pos.mpr hrad]

/-- Joukowski equation `(ρ_σ + ρ_σ⁻¹) / 2 = 1 / (1 - σ)` for `0 ≤ σ < 1`. -/
theorem half_rhoSigma_add_inv {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    (rhoSigma σ + (rhoSigma σ)⁻¹) / 2 = 1 / (1 - σ) := by
  have hrad : 0 ≤ 2 * σ - σ ^ 2 := by nlinarith
  have hden : 0 < 1 - σ := sub_pos.mpr hσ1
  set s : ℝ := Real.sqrt (2 * σ - σ ^ 2)
  have hs_sq : s ^ 2 = 2 * σ - σ ^ 2 := Real.sq_sqrt hrad
  have h1s_pos : 0 < 1 + s := by linarith [Real.sqrt_nonneg (2 * σ - σ ^ 2)]
  have hprod : (1 + s) * (1 - s) = (1 - σ) ^ 2 := by
    linarith [show (1 + s) * (1 - s) = 1 - s ^ 2 by ring]
  have hinv : (rhoSigma σ)⁻¹ = (1 - s) / (1 - σ) := by
    rw [rhoSigma_def, inv_div, div_eq_div_iff h1s_pos.ne' hden.ne']
    linarith
  rw [hinv, rhoSigma_def]
  change ((1 + s) / (1 - σ) + (1 - s) / (1 - σ)) / 2 = 1 / (1 - σ)
  field_simp [hden.ne']
  ring

/-- For `0 ≤ σ < 1`, `(√(1 - σ))⁻¹ ≤ rhoSigma σ`. -/
theorem inv_sqrt_one_sub_le_rhoSigma {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    (Real.sqrt (1 - σ))⁻¹ ≤ rhoSigma σ := by
  have hden : 0 < 1 - σ := sub_pos.mpr hσ1
  have hrad : 0 ≤ 2 * σ - σ ^ 2 := by nlinarith
  have hrew : (Real.sqrt (1 - σ))⁻¹ = Real.sqrt (1 - σ) / (1 - σ) := by
    rw [eq_div_iff hden.ne', inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hden).ne',
      Real.mul_self_sqrt hden.le]
  have hsqrt_le1 : Real.sqrt (1 - σ) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
  rw [hrew, rhoSigma_def]
  exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (2 * σ - σ ^ 2)]) hden.le

/-- Asymptotic small-`σ` upper bound `ρ_σ ≤ 1 + 4 √σ` for `0 ≤ σ ≤ 1 / 2`. -/
theorem rhoSigma_le_one_add_four_mul_sqrt {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ_half : σ ≤ 1 / 2) :
    rhoSigma σ ≤ 1 + 4 * Real.sqrt σ := by
  have hden : 0 < 1 - σ := by linarith
  have hrad : 0 ≤ 2 * σ - σ ^ 2 := by nlinarith
  have h2sqrt_ge : σ ≤ 2 * Real.sqrt σ := by
    have hsq : σ ^ 2 ≤ (2 * Real.sqrt σ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hσ0]; nlinarith
    nlinarith [Real.sqrt_nonneg σ]
  have hs_le : Real.sqrt (2 * σ - σ ^ 2) ≤ 2 * Real.sqrt σ - σ := by
    have h4s : 2 * Real.sqrt σ ≤ 1 + σ := by
      have hsq : (2 * Real.sqrt σ) ^ 2 ≤ (1 + σ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hσ0]; nlinarith
      nlinarith [Real.sqrt_nonneg σ]
    have hsq : (Real.sqrt (2 * σ - σ ^ 2)) ^ 2 ≤ (2 * Real.sqrt σ - σ) ^ 2 := by
      rw [Real.sq_sqrt hrad]
      have hexp : (2 * Real.sqrt σ - σ) ^ 2 =
          4 * (Real.sqrt σ) ^ 2 - 2 * σ * (2 * Real.sqrt σ) + σ ^ 2 := by ring
      rw [hexp, Real.sq_sqrt hσ0]
      nlinarith
    nlinarith [Real.sqrt_nonneg (2 * σ - σ ^ 2)]
  rw [rhoSigma_def, div_le_iff₀ hden]
  have h1s : 1 + Real.sqrt (2 * σ - σ ^ 2) ≤ 1 + 2 * Real.sqrt σ - σ := by linarith
  have hmul : 2 * Real.sqrt σ ≤ 4 * Real.sqrt σ * (1 - σ) := by nlinarith [Real.sqrt_nonneg σ]
  linarith [show (1 + 4 * Real.sqrt σ) * (1 - σ) = 1 - σ + 4 * Real.sqrt σ * (1 - σ) by ring]

end RhoSigma

/-! ### 2. Orthonormal Rescaled Legendre Basis on `(-(1 - σ), 1 - σ)` -/

section RescaledLegendre

local instance instIsProbUniformNegOneOne :
    IsProbabilityMeasure (uniformMeasure (-1) 1) :=
  isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)

/-- Rescaled orthonormal Legendre polynomial `Φ_k(x) = (1 - σ)^(-1/2) ϕ_k(x / (1 - σ))` on
`(-(1 - σ), 1 - σ)` (proof of Lemma 2). -/
def rescaledLegendreFun (σ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt (1 - σ))⁻¹ * orthonormalLegendreFun k (x / (1 - σ))

/-- Complex polynomial representing `rescaledLegendreFun σ k`. -/
def rescaledLegendreComplexPoly (σ : ℝ) (k : ℕ) : ℂ[X] :=
  Polynomial.C ((Real.sqrt (1 - σ))⁻¹ : ℂ) *
    ((orthonormalLegendreComplexPoly k).comp (Polynomial.C ((1 - σ)⁻¹ : ℂ) * Polynomial.X))

/-- `rescaledLegendreComplexPoly σ k` has degree at most `n - 1` when `k < n`. -/
theorem rescaledLegendreComplexPoly_mem_degreeLE (σ : ℝ) {n k : ℕ} (hk : k < n) :
    rescaledLegendreComplexPoly σ k ∈ Polynomial.degreeLE ℂ ((n - 1 : ℕ)) := by
  rw [Polynomial.mem_degreeLE]
  have hlin_nat : (Polynomial.C ((1 - σ)⁻¹ : ℂ) * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
  have hk_nat : (orthonormalLegendreComplexPoly k).natDegree ≤ k := by
    have hm := orthonormalLegendreComplexPoly_mem_degreeLE (n := k + 1) (Nat.lt_succ_self k)
    rw [Polynomial.mem_degreeLE, Nat.add_sub_cancel] at hm
    exact Polynomial.natDegree_le_of_degree_le hm
  have hcomp : ((orthonormalLegendreComplexPoly k).comp
      (Polynomial.C ((1 - σ)⁻¹ : ℂ) * Polynomial.X)).degree ≤ (k : WithBot ℕ) := by
    refine Polynomial.degree_le_of_natDegree_le (Polynomial.natDegree_comp_le.trans ?_)
    calc (orthonormalLegendreComplexPoly k).natDegree *
          (Polynomial.C ((1 - σ)⁻¹ : ℂ) * Polynomial.X).natDegree
        ≤ k * 1 := Nat.mul_le_mul hk_nat hlin_nat
      _ = k := mul_one k
  have hdegC : (Polynomial.C ((Real.sqrt (1 - σ))⁻¹ : ℂ)).degree ≤ (0 : WithBot ℕ) :=
    Polynomial.degree_C_le
  have htot : (rescaledLegendreComplexPoly σ k).degree ≤ (k : WithBot ℕ) := by
    refine (Polynomial.degree_mul_le _ _).trans ?_
    simpa using add_le_add hdegC hcomp
  exact htot.trans (WithBot.coe_le_coe.mpr (Nat.le_sub_one_of_lt hk))

/-- Real evaluation of `rescaledLegendreComplexPoly σ k` equals
`(rescaledLegendreFun σ k x : ℂ)`. -/
theorem rescaledLegendreComplexPoly_eval_ofReal (σ : ℝ) (k : ℕ) (x : ℝ) :
    (rescaledLegendreComplexPoly σ k).eval (x : ℂ) = (rescaledLegendreFun σ k x : ℂ) := by
  simp only [rescaledLegendreComplexPoly, rescaledLegendreFun, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X, div_eq_mul_inv]
  have harg : ((1 - (σ : ℂ))⁻¹ * (x : ℂ)) = ((x * (1 - σ)⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, orthonormalLegendreComplexPoly_eval_ofReal]
  push_cast
  rfl

/-- `rescaledLegendreFun σ i.1` viewed in `(polyApproxSpace n hn).carrier`. -/
def rescaledLegendreCarrier (n : ℕ) (hn : 1 ≤ n) (σ : ℝ) (i : Fin n) :
    (polyApproxSpace n hn).carrier :=
  ⟨fun x : ℝ ↦ (rescaledLegendreFun σ i.1 x : ℂ),
    ⟨⟨rescaledLegendreComplexPoly σ i.1, rescaledLegendreComplexPoly_mem_degreeLE σ i.2⟩,
      funext fun x ↦ rescaledLegendreComplexPoly_eval_ofReal σ i.1 x⟩⟩

/-- Pointwise evaluation of `rescaledLegendreCarrier`. -/
@[simp, grind =]
lemma rescaledLegendreCarrier_apply (n : ℕ) (hn : 1 ≤ n) (σ : ℝ) (i : Fin n) (x : ℝ) :
    (rescaledLegendreCarrier n hn σ i).1 x = (rescaledLegendreFun σ i.1 x : ℂ) := rfl

/-- `rescaledLegendreCarrier n hn σ i` restricted to `L²_ϱ(Ω)` on `Ω = (-(1 - σ), 1 - σ)`. -/
def rescaledLegendreSubdomainLp (n : ℕ) (hn : 1 ≤ n) (σ : ℝ) (i : Fin n) :
    (polyApproxSpace n hn).subdomainLpSubmodule (Set.Ioo (-(1 - σ)) (1 - σ)) :=
  ⟨(polyApproxSpace n hn).toSubdomainLp (Set.Ioo (-(1 - σ)) (1 - σ))
      (rescaledLegendreCarrier n hn σ i),
    ⟨rescaledLegendreCarrier n hn σ i, rfl⟩⟩

private lemma setIntegral_Ioo_rescaledLegendreFun_mul {σ : ℝ} (hσ1 : σ < 1) (i j : ℕ) :
    ∫ x in Set.Ioo (-(1 - σ)) (1 - σ),
      rescaledLegendreFun σ i x * rescaledLegendreFun σ j x =
    ∫ y in Set.Ioo (-1 : ℝ) 1,
      orthonormalLegendreFun i y * orthonormalLegendreFun j y := by
  have ha : 0 < 1 - σ := sub_pos.mpr hσ1
  have hle_a : -(1 - σ) ≤ 1 - σ := by linarith
  have hle_1 : (-1 : ℝ) ≤ 1 := by norm_num
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hle_a,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hle_1]
  have hfac : (fun x : ℝ ↦ rescaledLegendreFun σ i x * rescaledLegendreFun σ j x) =
      fun x : ℝ ↦ (1 - σ)⁻¹ *
        (orthonormalLegendreFun i ((1 - σ)⁻¹ * x) *
          orthonormalLegendreFun j ((1 - σ)⁻¹ * x)) := by
    ext x
    simp only [rescaledLegendreFun, div_eq_mul_inv]
    have hsq : (Real.sqrt (1 - σ))⁻¹ * (Real.sqrt (1 - σ))⁻¹ = (1 - σ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt ha.le]
    rw [mul_comm x (1 - σ)⁻¹]
    calc (Real.sqrt (1 - σ))⁻¹ * orthonormalLegendreFun i ((1 - σ)⁻¹ * x) *
          ((Real.sqrt (1 - σ))⁻¹ * orthonormalLegendreFun j ((1 - σ)⁻¹ * x))
        = ((Real.sqrt (1 - σ))⁻¹ * (Real.sqrt (1 - σ))⁻¹) *
            (orthonormalLegendreFun i ((1 - σ)⁻¹ * x) *
              orthonormalLegendreFun j ((1 - σ)⁻¹ * x)) := by ring
      _ = (1 - σ)⁻¹ *
            (orthonormalLegendreFun i ((1 - σ)⁻¹ * x) *
              orthonormalLegendreFun j ((1 - σ)⁻¹ * x)) := by rw [hsq]
  rw [hfac, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun y : ℝ ↦ orthonormalLegendreFun i y * orthonormalLegendreFun j y)
    (a := -(1 - σ)) (b := 1 - σ) (inv_ne_zero ha.ne')
  have hlim1 : (1 - σ)⁻¹ * -(1 - σ) = -1 := by field_simp [ha.ne']
  have hlim2 : (1 - σ)⁻¹ * (1 - σ) = 1 := by field_simp [ha.ne']
  rw [hlim1, hlim2, inv_inv] at hsub
  rw [hsub, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

/-- Orthonormality of `{Φ_i}_{i < n}` in `L²_ϱ(Ω)` on `Ω = (-(1 - σ), 1 - σ)` for `0 ≤ σ < 1`. -/
theorem orthonormal_rescaledLegendreSubdomainLp (n : ℕ) (hn : 1 ≤ n) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    Orthonormal ℂ (rescaledLegendreSubdomainLp n hn σ) := by
  let Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
  have hΩ_sub : Ω ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hinner : ∀ i j : Fin n,
      ⟪rescaledLegendreSubdomainLp n hn σ i, rescaledLegendreSubdomainLp n hn σ j⟫_ℂ =
        if i = j then 1 else 0 := by
    intro i j
    change ⟪(polyApproxSpace n hn).toSubdomainLp Ω (rescaledLegendreCarrier n hn σ i),
      (polyApproxSpace n hn).toSubdomainLp Ω (rescaledLegendreCarrier n hn σ j)⟫_ℂ = _
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x : ℝ ↦
        ⟪((polyApproxSpace n hn).toSubdomainLp Ω (rescaledLegendreCarrier n hn σ i)) x,
          ((polyApproxSpace n hn).toSubdomainLp Ω (rescaledLegendreCarrier n hn σ j)) x⟫_ℂ) =ᵐ[
            (uniformMeasure (-1) 1).restrict Ω]
        fun x : ℝ ↦ ((rescaledLegendreFun σ i.1 x * rescaledLegendreFun σ j.1 x : ℝ) : ℂ) := by
      have hi := (((polyApproxSpace n hn).memLp_two _
        (rescaledLegendreCarrier n hn σ i).2).restrict Ω).coeFn_toLp
      have hj := (((polyApproxSpace n hn).memLp_two _
        (rescaledLegendreCarrier n hn σ j).2).restrict Ω).coeFn_toLp
      filter_upwards [hi, hj] with x hxi hxj
      change ⟪(((polyApproxSpace n hn).memLp_two _
          (rescaledLegendreCarrier n hn σ i).2).restrict Ω).toLp _ x,
        (((polyApproxSpace n hn).memLp_two _
          (rescaledLegendreCarrier n hn σ j).2).restrict Ω).toLp _ x⟫_ℂ = _
      rw [hxi, hxj, rescaledLegendreCarrier_apply, rescaledLegendreCarrier_apply,
        RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
    rw [integral_congr_ae hae, integral_complex_ofReal]
    have hrest : (uniformMeasure (-1) 1).restrict Ω =
        ((1 / 2 : ℝ≥0∞)) • volume.restrict Ω := by
      rw [uniformMeasure_eq_smul, Measure.restrict_smul,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr (hΩ_sub.trans Set.Ioo_subset_Ioc_self)]
      norm_num
    rw [hrest, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      smul_eq_mul, setIntegral_Ioo_rescaledLegendreFun_mul hσ1 i.1 j.1]
    have horth := Polynomial.integral_probLegendreFun_mul_uniformMeasure
      (by norm_num : (-1 : ℝ) < 1) i.1 j.1
    rw [integral_uniformMeasure_real_eq_half_setIntegral_Ioo] at horth
    simp only [orthonormalLegendreFun_def]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte] at horth ⊢
      have h2 : (1 / 2 : ℝ) * ∫ y in Set.Ioo (-1 : ℝ) 1,
          Polynomial.probLegendreFun (-1) 1 i.1 y *
            Polynomial.probLegendreFun (-1) 1 i.1 y = 1 := horth
      exact (congr_arg Complex.ofReal h2).trans Complex.ofReal_one
    · have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      simp only [hij, ↓reduceIte, hval] at horth ⊢
      have h0 : (1 / 2 : ℝ) * ∫ y in Set.Ioo (-1 : ℝ) 1,
          Polynomial.probLegendreFun (-1) 1 i.1 y *
            Polynomial.probLegendreFun (-1) 1 j.1 y = 0 := horth
      exact (congr_arg Complex.ofReal h0).trans Complex.ofReal_zero
  rw [orthonormal_iff_ite]
  exact hinner

/-- Orthonormal basis `{Φ_i}_{i < n}` of `(polyApproxSpace n hn).subdomainLpSubmodule Ω`. -/
def rescaledLegendreBasis (n : ℕ) (hn : 1 ≤ n) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    OrthonormalBasis (Fin n) ℂ
      ((polyApproxSpace n hn).subdomainLpSubmodule (Set.Ioo (-(1 - σ)) (1 - σ))) :=
  have horth := orthonormal_rescaledLegendreSubdomainLp n hn hσ0 hσ1
  have hdim : Module.finrank ℂ
      ((polyApproxSpace n hn).subdomainLpSubmodule (Set.Ioo (-(1 - σ)) (1 - σ))) = n := by
    have hle := ((polyApproxSpace n hn).finrank_subdomainLpSubmodule_le
      (Set.Ioo (-(1 - σ)) (1 - σ))).trans_eq (polyApproxSpace_dim n hn)
    have hge : n ≤ Module.finrank ℂ
        ((polyApproxSpace n hn).subdomainLpSubmodule (Set.Ioo (-(1 - σ)) (1 - σ))) := by
      simpa using horth.linearIndependent.fintype_card_le_finrank
    omega
  mkOrthonormalBasisFin hn (rescaledLegendreSubdomainLp n hn σ) horth hdim

/-- Evaluating `rescaledLegendreBasis n hn hσ0 hσ1` at `i` gives
`rescaledLegendreSubdomainLp n hn σ i`. -/
@[simp]
theorem rescaledLegendreBasis_apply (n : ℕ) (hn : 1 ≤ n) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (i : Fin n) :
    rescaledLegendreBasis n hn hσ0 hσ1 i = rescaledLegendreSubdomainLp n hn σ i := by
  unfold rescaledLegendreBasis
  exact mkOrthonormalBasisFin_apply hn (rescaledLegendreSubdomainLp n hn σ) _ _ i

end RescaledLegendre

/-! ### 3. Remez Constant Bounds (Lemma 2) -/

section RemezLemma

local instance instIsProbUniformNegOneOne' :
    IsProbabilityMeasure (uniformMeasure (-1) 1) :=
  isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)

private lemma sum_range_odd_eq_sq (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Pointwise exterior bound on `[-1, 1]` for any `p ∈ polyApproxSpace n hn` in terms of its
`L²_ϱ(Ω)` norm on `Ω = (-(1 - σ), 1 - σ)` (`0 < σ < 1`). -/
theorem norm_eval_le_inv_sqrt_mul_rhoSigma_mul_subdomainL2Norm (n : ℕ) (hn : 1 ≤ n)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (p : (polyApproxSpace n hn).carrier)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖p.1 x‖ ≤ (Real.sqrt (1 - σ))⁻¹ * (n : ℝ) * (rhoSigma σ) ^ (n - 1) *
      subdomainL2Norm p.1 (Set.Ioo (-(1 - σ)) (1 - σ)) (uniformMeasure (-1) 1) := by
  let Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
  let b := rescaledLegendreBasis n hn hσ0.le hσ1
  have hb_apply : ∀ i : Fin n, b i = rescaledLegendreSubdomainLp n hn σ i :=
    rescaledLegendreBasis_apply n hn hσ0.le hσ1
  have hinj : Function.Injective ((polyApproxSpace n hn).toSubdomainLp Ω) := by
    rw [← LinearMap.ker_eq_bot]
    have hrank := LinearMap.finrank_range_add_finrank_ker ((polyApproxSpace n hn).toSubdomainLp Ω)
    have hdim_dom : Module.finrank ℂ (polyApproxSpace n hn).carrier = n := polyApproxSpace_dim n hn
    have hdim_rng : Module.finrank ℂ (LinearMap.range ((polyApproxSpace n hn).toSubdomainLp Ω)) =
        n :=
      (Module.finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin n)
    rw [hdim_dom, hdim_rng] at hrank
    exact Submodule.finrank_eq_zero.mp (by omega)
  let c : Fin n → ℂ := fun i ↦
    ⟪(b i : Lp ℂ 2 ((uniformMeasure (-1) 1).restrict Ω)),
      (polyApproxSpace n hn).toSubdomainLp Ω p⟫_ℂ
  have hp_eq : p = ∑ i : Fin n, c i • rescaledLegendreCarrier n hn σ i := by
    apply hinj
    simp only [map_sum, map_smul]
    have hterm : ∀ i : Fin n,
        c i • (polyApproxSpace n hn).toSubdomainLp Ω (rescaledLegendreCarrier n hn σ i) =
          (b.repr ⟨(polyApproxSpace n hn).toSubdomainLp Ω p, ⟨p, rfl⟩⟩ i • b i :
            (polyApproxSpace n hn).subdomainLpSubmodule Ω).1 := by
      intro i
      rw [hb_apply i, b.repr_apply_apply]
      rfl
    simp_rw [hterm, ← Submodule.coe_sum, b.sum_repr]
  have hc_norm_sq : ∑ i : Fin n, ‖c i‖ ^ 2 =
      (subdomainL2Norm p.1 Ω (uniformMeasure (-1) 1)) ^ 2 := by
    have hpar := congr_arg (fun t : ℝ ↦ t ^ 2)
      (b.repr.norm_map ⟨(polyApproxSpace n hn).toSubdomainLp Ω p, ⟨p, rfl⟩⟩)
    rw [EuclideanSpace.norm_sq_eq] at hpar
    have hsub_norm :
        ‖(⟨(polyApproxSpace n hn).toSubdomainLp Ω p, ⟨p, rfl⟩⟩ :
          (polyApproxSpace n hn).subdomainLpSubmodule Ω)‖ =
        subdomainL2Norm p.1 Ω (uniformMeasure (-1) 1) :=
      (polyApproxSpace n hn).norm_toSubdomainLp Ω p
    rw [hsub_norm] at hpar
    have hterm_c : ∀ i : Fin n,
        ‖b.repr ⟨(polyApproxSpace n hn).toSubdomainLp Ω p, ⟨p, rfl⟩⟩ i‖ ^ 2 = ‖c i‖ ^ 2 := by
      intro i
      rw [b.repr_apply_apply]
      rfl
    simp_rw [hterm_c] at hpar
    exact hpar
  have hden : 0 < 1 - σ := sub_pos.mpr hσ1
  have hρ1 : 1 < rhoSigma σ := one_lt_rhoSigma hσ0 hσ1
  have hphi_bound : ∀ i : Fin n,
      |rescaledLegendreFun σ i.1 x| ≤
        (Real.sqrt (1 - σ))⁻¹ * Real.sqrt (2 * (i.1 : ℝ) + 1) * (rhoSigma σ) ^ (n - 1) := by
    intro i
    rw [rescaledLegendreFun, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hy : |x / (1 - σ)| ≤ (rhoSigma σ + (rhoSigma σ)⁻¹) / 2 := by
      rw [half_rhoSigma_add_inv hσ0.le hσ1, abs_div, abs_of_pos hden]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hx.1, hx.2⟩) hden.le
    have hdeg_i : (orthonormalLegendreComplexPoly i.1).natDegree ≤ i.1 := by
      have hm := orthonormalLegendreComplexPoly_mem_degreeLE (n := i.1 + 1) (Nat.lt_succ_self i.1)
      rw [Polynomial.mem_degreeLE, Nat.add_sub_cancel] at hm
      exact Polynomial.natDegree_le_of_degree_le hm
    have hbound_Icc : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        ‖(orthonormalLegendreComplexPoly i.1).eval (t : ℂ)‖ ≤ Real.sqrt (2 * (i.1 : ℝ) + 1) := by
      intro t ht
      rw [orthonormalLegendreComplexPoly_eval_ofReal, Complex.norm_real, Real.norm_eq_abs]
      exact abs_orthonormalLegendreFun_le_sqrt i.1 ht
    have hbern := norm_eval_le_mul_rpow_of_le_half_add_inv hdeg_i hbound_Icc hρ1 hy
    rw [orthonormalLegendreComplexPoly_eval_ofReal, Complex.norm_real, Real.norm_eq_abs] at hbern
    have hpow : (rhoSigma σ) ^ i.1 ≤ (rhoSigma σ) ^ (n - 1) :=
      pow_le_pow_right₀ hρ1.le (by omega)
    calc (Real.sqrt (1 - σ))⁻¹ * |orthonormalLegendreFun i.1 (x / (1 - σ))|
        ≤ (Real.sqrt (1 - σ))⁻¹ * (Real.sqrt (2 * (i.1 : ℝ) + 1) * (rhoSigma σ) ^ i.1) :=
            mul_le_mul_of_nonneg_left hbern (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ ≤ (Real.sqrt (1 - σ))⁻¹ *
            (Real.sqrt (2 * (i.1 : ℝ) + 1) * (rhoSigma σ) ^ (n - 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _))
              (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = (Real.sqrt (1 - σ))⁻¹ * Real.sqrt (2 * (i.1 : ℝ) + 1) * (rhoSigma σ) ^ (n - 1) := by
            ring
  have hsum_phi : ∑ i : Fin n, (rescaledLegendreFun σ i.1 x) ^ 2 ≤
      ((Real.sqrt (1 - σ))⁻¹ * (n : ℝ) * (rhoSigma σ) ^ (n - 1)) ^ 2 := by
    calc ∑ i : Fin n, (rescaledLegendreFun σ i.1 x) ^ 2
        ≤ ∑ i : Fin n,
            ((Real.sqrt (1 - σ))⁻¹ * Real.sqrt (2 * (i.1 : ℝ) + 1) *
              (rhoSigma σ) ^ (n - 1)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hphi_bound i) 2
      _ = ((Real.sqrt (1 - σ))⁻¹ * (rhoSigma σ) ^ (n - 1)) ^ 2 *
            ∑ i : Fin n, (2 * (i.1 : ℝ) + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (i.1 : ℝ) + 1)]
          ring
      _ = ((Real.sqrt (1 - σ))⁻¹ * (n : ℝ) * (rhoSigma σ) ^ (n - 1)) ^ 2 := by
          have hsum_odd : ∑ i : Fin n, (2 * (i.1 : ℝ) + 1) = (n : ℝ) ^ 2 := by
            rw [Finset.sum_fin_eq_sum_range]
            have h1 : ∑ i ∈ Finset.range n,
                (if h : i < n then 2 * ((⟨i, h⟩ : Fin n).1 : ℝ) + 1 else 0) =
                ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) :=
              Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mem_range] at hi; simp [hi]
            rw [h1, sum_range_odd_eq_sq]
          rw [hsum_odd]; ring
  have hcs_sq : ‖p.1 x‖ ^ 2 ≤
      ((Real.sqrt (1 - σ))⁻¹ * (n : ℝ) * (rhoSigma σ) ^ (n - 1) *
        subdomainL2Norm p.1 Ω (uniformMeasure (-1) 1)) ^ 2 := by
    have heval_p : p.1 x = ∑ i : Fin n, c i * (rescaledLegendreFun σ i.1 x : ℂ) := by
      rw [hp_eq]
      simp [Finset.sum_apply]
    rw [heval_p]
    calc ‖∑ i : Fin n, c i * (rescaledLegendreFun σ i.1 x : ℂ)‖ ^ 2
        ≤ (∑ i : Fin n, ‖c i * (rescaledLegendreFun σ i.1 x : ℂ)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ i : Fin n, ‖c i‖ * |rescaledLegendreFun σ i.1 x|) ^ 2 := by
            simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (∑ i : Fin n, ‖c i‖ ^ 2) * (∑ i : Fin n, (rescaledLegendreFun σ i.1 x) ^ 2) := by
            simpa only [sq_abs] using
              Finset.sum_mul_sq_le_sq_mul_sq univ (fun i : Fin n ↦ ‖c i‖)
                (fun i : Fin n ↦ |rescaledLegendreFun σ i.1 x|)
      _ ≤ (subdomainL2Norm p.1 Ω (uniformMeasure (-1) 1)) ^ 2 *
            ((Real.sqrt (1 - σ))⁻¹ * (n : ℝ) * (rhoSigma σ) ^ (n - 1)) ^ 2 := by
            rw [hc_norm_sq]
            exact mul_le_mul_of_nonneg_left hsum_phi (sq_nonneg _)
      _ = ((Real.sqrt (1 - σ))⁻¹ * (n : ℝ) * (rhoSigma σ) ^ (n - 1) *
            subdomainL2Norm p.1 Ω (uniformMeasure (-1) 1)) ^ 2 := by ring
  have hrhs_nn : 0 ≤ (Real.sqrt (1 - σ))⁻¹ * (n : ℝ) * (rhoSigma σ) ^ (n - 1) *
      subdomainL2Norm p.1 Ω (uniformMeasure (-1) 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (1 - σ)))
      (Nat.cast_nonneg n)) (pow_nonneg (zero_le_one.trans hρ1.le) (n - 1)))
      (subdomainL2Norm_nonneg p.1 Ω (uniformMeasure (-1) 1))
  nlinarith [norm_nonneg (p.1 x), hrhs_nn]

/-- **Lemma 2 (`\label{lem:Remez}`, sharp form)**: for `1 ≤ n`, `0 < σ < 1`, and
`Ω = (-(1 - σ), 1 - σ)`, both `remezSet`s are bounded above and
`ℛ(𝒫, L²_ϱ(Ω), L²_ϱ(D)) ≤ ℛ(𝒫, L^∞_ϱ(Ω), L²_ϱ(D)) ≤ (1 - σ)^(-1/2) n ρ_σ^(n - 1)`. -/
theorem remezConst_polyApproxSpace_le (n : ℕ) (hn : 1 ≤ n) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    let Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
    BddAbove (remezSet (polyApproxSpace n hn) Ω 2 2) ∧
    BddAbove (remezSet (polyApproxSpace n hn) Ω ⊤ 2) ∧
    remezConst (polyApproxSpace n hn) Ω 2 2 ≤ remezConst (polyApproxSpace n hn) Ω ⊤ 2 ∧
    remezConst (polyApproxSpace n hn) Ω ⊤ 2 ≤
      (Real.sqrt (1 - σ))⁻¹ * (n : ℝ) * (rhoSigma σ) ^ (n - 1) := by
  intro Ω
  let C : ℝ := (Real.sqrt (1 - σ))⁻¹ * (n : ℝ) * (rhoSigma σ) ^ (n - 1)
  have hC_nn : 0 ≤ C := by
    have hρ1 := one_lt_rhoSigma hσ0 hσ1
    positivity
  have hlinf_le : ∀ p : (polyApproxSpace n hn).carrier,
      (eLpNorm p.1 ⊤ (uniformMeasure (-1) 1)).toReal ≤
        C * (eLpNorm p.1 2 ((uniformMeasure (-1) 1).restrict Ω)).toReal := by
    intro p
    have hae : ∀ᵐ x ∂(uniformMeasure (-1) 1),
        ‖p.1 x‖ₑ ≤ ENNReal.ofReal (C * subdomainL2Norm p.1 Ω (uniformMeasure (-1) 1)) := by
      have hae_Ioc : ∀ᵐ x ∂(uniformMeasure (-1) 1), x ∈ Set.Ioc (-1 : ℝ) 1 := by
        rw [ae_iff, uniformMeasure_apply]
        have hinter : {x : ℝ | ¬ x ∈ Set.Ioc (-1 : ℝ) 1} ∩ Set.Ioc (-1 : ℝ) 1 = ∅ := by
          ext x; simp
        rw [hinter, measure_empty, mul_zero]
      filter_upwards [hae_Ioc] with x hx
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        (norm_eval_le_inv_sqrt_mul_rhoSigma_mul_subdomainL2Norm n hn hσ0 hσ1 p
          (Set.Ioc_subset_Icc_self hx))
    have hess : eLpNorm p.1 ⊤ (uniformMeasure (-1) 1) ≤
        ENNReal.ofReal (C * subdomainL2Norm p.1 Ω (uniformMeasure (-1) 1)) := by
      rw [eLpNorm_exponent_top ((polyApproxSpace n hn).memLp_two p.1 p.2).aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_eNorm_bound hae
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hess).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC_nn (subdomainL2Norm_nonneg _ _ _)))
  have hl2_le_linf : ∀ p : (polyApproxSpace n hn).carrier,
      (eLpNorm p.1 2 (uniformMeasure (-1) 1)).toReal ≤
        (eLpNorm p.1 ⊤ (uniformMeasure (-1) 1)).toReal := by
    intro p
    have htop : eLpNorm p.1 ⊤ (uniformMeasure (-1) 1) ≠ ⊤ := by
      have hae : ∀ᵐ x ∂(uniformMeasure (-1) 1),
          ‖p.1 x‖ₑ ≤ ENNReal.ofReal (C * subdomainL2Norm p.1 Ω (uniformMeasure (-1) 1)) := by
        have hae_Ioc : ∀ᵐ x ∂(uniformMeasure (-1) 1), x ∈ Set.Ioc (-1 : ℝ) 1 := by
          rw [ae_iff, uniformMeasure_apply]
          have hinter : {x : ℝ | ¬ x ∈ Set.Ioc (-1 : ℝ) 1} ∩ Set.Ioc (-1 : ℝ) 1 = ∅ := by
            ext x; simp
          rw [hinter, measure_empty, mul_zero]
        filter_upwards [hae_Ioc] with x hx
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal
          (norm_eval_le_inv_sqrt_mul_rhoSigma_mul_subdomainL2Norm n hn hσ0 hσ1 p
            (Set.Ioc_subset_Icc_self hx))
      rw [eLpNorm_exponent_top ((polyApproxSpace n hn).memLp_two p.1 p.2).aestronglyMeasurable]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (eLpNormEssSup_le_of_ae_eNorm_bound hae)
    exact ENNReal.toReal_mono htop
      (eLpNorm_le_eLpNorm_of_exponent_le le_top)
  have hl2_le : ∀ p : (polyApproxSpace n hn).carrier,
      (eLpNorm p.1 2 (uniformMeasure (-1) 1)).toReal ≤
        C * (eLpNorm p.1 2 ((uniformMeasure (-1) 1).restrict Ω)).toReal := fun p ↦
    (hl2_le_linf p).trans (hlinf_le p)
  have hbdd2 := bddAbove_remezSet_of_mul_le (polyApproxSpace n hn) Ω 2 2 hC_nn hl2_le
  have hbddInf := bddAbove_remezSet_of_mul_le (polyApproxSpace n hn) Ω ⊤ 2 hC_nn hlinf_le
  refine ⟨hbdd2, hbddInf, ?_, remezConst_le_of_mul_le (polyApproxSpace n hn) Ω ⊤ 2 hC_nn hlinf_le⟩
  rw [remezConst_def]
  by_cases hne : (remezSet (polyApproxSpace n hn) Ω 2 2).Nonempty
  · refine csSup_le hne ?_
    rintro s ⟨p, hr0, hr1, rfl⟩
    exact (hl2_le_linf p).trans (le_csSup hbddInf ⟨p, hr0, hr1, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]
    exact remezConst_nonneg _ _ _ _

/-- Unified Remez bound `ℛ(𝒫, L^∞_ϱ(Ω), L²_ϱ(D)) ≤ n ρ_σ^n` valid for all `0 ≤ σ < 1`
(including `σ = 0`). -/
theorem remezConst_polyApproxSpace_le_rpow_n (n : ℕ) (hn : 1 ≤ n) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    let Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
    BddAbove (remezSet (polyApproxSpace n hn) Ω 2 2) ∧
    BddAbove (remezSet (polyApproxSpace n hn) Ω ⊤ 2) ∧
    remezConst (polyApproxSpace n hn) Ω 2 2 ≤ (n : ℝ) * (rhoSigma σ) ^ n ∧
    remezConst (polyApproxSpace n hn) Ω ⊤ 2 ≤ (n : ℝ) * (rhoSigma σ) ^ n := by
  intro Ω
  rcases eq_or_lt_of_le hσ0 with rfl | hσ_pos
  · have hΩ_eq : Ω = Set.Ioo (-1 : ℝ) 1 := by simp [Ω]
    have hrest_eq : (uniformMeasure (-1) 1).restrict Ω = uniformMeasure (-1) 1 := by
      rw [hΩ_eq, uniformMeasure_eq_smul, Measure.restrict_smul,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr Set.Ioo_subset_Ioc_self,
        MeasureTheory.Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hlinf_le : ∀ p : (polyApproxSpace n hn).carrier,
        (eLpNorm p.1 ⊤ (uniformMeasure (-1) 1)).toReal ≤
          (n : ℝ) * (eLpNorm p.1 2 ((uniformMeasure (-1) 1).restrict Ω)).toReal := by
      intro p
      have hκ_fin : essSup (fun x ↦ ENNReal.ofReal
          (subdomainChristoffelFun (polyApproxSpace n hn) Set.univ x))
          ((uniformMeasure (-1) 1).restrict Set.univ) ≠ ⊤ := by
        rw [Measure.restrict_univ]
        refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (n : ℝ) ^ 2))
          (essSup_le_of_ae_le _ ?_)
        have hae_Ioc : ∀ᵐ x ∂(uniformMeasure (-1) 1), x ∈ Set.Ioc (-1 : ℝ) 1 := by
          rw [ae_iff, uniformMeasure_apply]
          have hinter : {x : ℝ | ¬ x ∈ Set.Ioc (-1 : ℝ) 1} ∩ Set.Ioc (-1 : ℝ) 1 = ∅ := by
            ext x; simp
          rw [hinter, measure_empty, mul_zero]
        filter_upwards [hae_Ioc] with x hx
        rw [subdomainChristoffelFun_univ]
        exact ENNReal.ofReal_le_ofReal
          (christoffelFun_polyApproxSpace_le_sq n hn (Set.Ioc_subset_Icc_self hx))
      obtain ⟨_, hbound⟩ :=
        subdomainEssSupNorm_le_sqrt_mul_subdomainL2Norm (polyApproxSpace n hn) Set.univ hκ_fin p
      rw [subdomainEssSupNorm_univ, subdomainWeightedChristoffelConst_univ,
        subdomainL2Norm_univ] at hbound
      rw [hrest_eq]
      have hκ_le : weightedChristoffelConst (polyApproxSpace n hn) (fun _ ↦ 1) ≤ (n : ℝ) ^ 2 := by
        refine weightedChristoffelConst_le_of_ae _ (sq_nonneg _) ?_
        have hae_Ioc : ∀ᵐ x ∂(uniformMeasure (-1) 1), x ∈ Set.Ioc (-1 : ℝ) 1 := by
          rw [ae_iff, uniformMeasure_apply]
          have hinter : {x : ℝ | ¬ x ∈ Set.Ioc (-1 : ℝ) 1} ∩ Set.Ioc (-1 : ℝ) 1 = ∅ := by
            ext x; simp
          rw [hinter, measure_empty, mul_zero]
        filter_upwards [hae_Ioc] with x hx
        rw [one_mul]
        exact christoffelFun_polyApproxSpace_le_sq n hn (Set.Ioc_subset_Icc_self hx)
      have hsqrt_le : Real.sqrt (weightedChristoffelConst (polyApproxSpace n hn) (fun _ ↦ 1)) ≤
          (n : ℝ) := by
        calc Real.sqrt (weightedChristoffelConst (polyApproxSpace n hn) (fun _ ↦ 1))
            ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt hκ_le
          _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)
      exact hbound.trans (mul_le_mul_of_nonneg_right hsqrt_le ENNReal.toReal_nonneg)
    have hl2_le : ∀ p : (polyApproxSpace n hn).carrier,
        (eLpNorm p.1 2 (uniformMeasure (-1) 1)).toReal ≤
          (n : ℝ) * (eLpNorm p.1 2 ((uniformMeasure (-1) 1).restrict Ω)).toReal := by
      intro p
      rw [hrest_eq]
      exact le_mul_of_one_le_left ENNReal.toReal_nonneg (Nat.one_le_cast.mpr hn)
    simp only [rhoSigma_zero, one_pow, mul_one]
    exact ⟨bddAbove_remezSet_of_mul_le _ _ 2 2 (Nat.cast_nonneg n) hl2_le,
      bddAbove_remezSet_of_mul_le _ _ ⊤ 2 (Nat.cast_nonneg n) hlinf_le,
      remezConst_le_of_mul_le _ _ 2 2 (Nat.cast_nonneg n) hl2_le,
      remezConst_le_of_mul_le _ _ ⊤ 2 (Nat.cast_nonneg n) hlinf_le⟩
  · obtain ⟨hbdd2, hbddInf, h2_le_inf, hinf_le⟩ :=
      remezConst_polyApproxSpace_le n hn hσ_pos hσ1
    have hinv_le := inv_sqrt_one_sub_le_rhoSigma hσ0 hσ1
    have hpow_eq : (rhoSigma σ) ^ n = rhoSigma σ * (rhoSigma σ) ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    have hstep : (Real.sqrt (1 - σ))⁻¹ * (n : ℝ) * (rhoSigma σ) ^ (n - 1) ≤
        (n : ℝ) * (rhoSigma σ) ^ n := by
      rw [hpow_eq]
      calc (Real.sqrt (1 - σ))⁻¹ * (n : ℝ) * (rhoSigma σ) ^ (n - 1)
          = (n : ℝ) * ((Real.sqrt (1 - σ))⁻¹ * (rhoSigma σ) ^ (n - 1)) := by ring
        _ ≤ (n : ℝ) * (rhoSigma σ * (rhoSigma σ) ^ (n - 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hinv_le
                (pow_nonneg (zero_le_one.trans (one_lt_rhoSigma hσ_pos hσ1).le) _))
              (Nat.cast_nonneg n)
    refine ⟨hbdd2, hbddInf, h2_le_inf.trans (hinf_le.trans hstep), hinf_le.trans hstep⟩

end RemezLemma

/-! ### 4. Main Example Recovery and Cost Corollary (Corollary 1) -/

section CorollaryOne

local instance instIsProbUniformNegOneOne'' :
    IsProbabilityMeasure (uniformMeasure (-1) 1) :=
  isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)

/-- Under `\eqref{sigma-scale-n}`, `0 ≤ σ ≤ (r^(1/n) - 1)² / 16` with `r > 1` and
`n ≥ log(r) / log(1 + √8)` implies `σ ≤ 1 / 2` and `(ρ_σ)^n ≤ r`. -/
theorem sigma_le_half_of_le_rpow_sub_sq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 1 < r)
    (hn_log : Real.log r / Real.log (1 + Real.sqrt 8) ≤ (n : ℝ)) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ_ub : σ ≤ (r ^ ((n : ℝ)⁻¹) - 1) ^ 2 / 16) :
    σ ≤ 1 / 2 ∧ (rhoSigma σ) ^ n ≤ r := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hbase_gt1 : 1 < 1 + Real.sqrt 8 := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)]
  have hlog_base_pos : 0 < Real.log (1 + Real.sqrt 8) := Real.log_pos hbase_gt1
  have hr_rpow_ge1 : 1 ≤ r ^ ((n : ℝ)⁻¹) := Real.one_le_rpow hr.le (by positivity)
  have hr_rpow_le : r ^ ((n : ℝ)⁻¹) ≤ 1 + Real.sqrt 8 := by
    rw [← Real.exp_log hr_pos, ← Real.exp_mul,
      ← Real.exp_log (zero_lt_one.trans hbase_gt1), Real.exp_le_exp]
    have hmul : Real.log r ≤ (n : ℝ) * Real.log (1 + Real.sqrt 8) :=
      (div_le_iff₀ hlog_base_pos).mp hn_log
    calc Real.log r * (n : ℝ)⁻¹ ≤ ((n : ℝ) * Real.log (1 + Real.sqrt 8)) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = Real.log (1 + Real.sqrt 8) := by field_simp [hn_pos.ne']
  have hσ_half : σ ≤ 1 / 2 := by
    have hsq : (r ^ ((n : ℝ)⁻¹) - 1) ^ 2 ≤ (Real.sqrt 8) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] at hsq
    linarith
  have hρ_le : rhoSigma σ ≤ r ^ ((n : ℝ)⁻¹) := by
    have hsqrt_le : Real.sqrt σ ≤ (r ^ ((n : ℝ)⁻¹) - 1) / 4 := by
      have hsq : (Real.sqrt σ) ^ 2 ≤ ((r ^ ((n : ℝ)⁻¹) - 1) / 4) ^ 2 := by
        rw [Real.sq_sqrt hσ0]
        linarith [show ((r ^ ((n : ℝ)⁻¹) - 1) / 4) ^ 2 = (r ^ ((n : ℝ)⁻¹) - 1) ^ 2 / 16 by ring]
      nlinarith [Real.sqrt_nonneg σ]
    linarith [rhoSigma_le_one_add_four_mul_sqrt hσ0 hσ_half]
  have hρ_pow : (rhoSigma σ) ^ n ≤ r := by
    have hρ_nn : 0 ≤ rhoSigma σ := by
      have hden : 0 < 1 - σ := by linarith
      have hrad : 0 ≤ 2 * σ - σ ^ 2 := by nlinarith
      exact div_nonneg (by linarith [Real.sqrt_nonneg (2 * σ - σ ^ 2)]) hden.le
    calc (rhoSigma σ) ^ n ≤ (r ^ ((n : ℝ)⁻¹)) ^ n := pow_le_pow_left₀ hρ_nn hρ_le n
      _ = (r ^ ((n : ℝ)⁻¹)) ^ (n : ℝ) := (Real.rpow_natCast _ n).symm
      _ = r ^ ((n : ℝ)⁻¹ * (n : ℝ)) := (Real.rpow_mul hr_pos.le _ _).symm
      _ = r ^ (1 : ℝ) := by field_simp [hn_pos.ne']
      _ = r := Real.rpow_one r
  exact ⟨hσ_half, hρ_pow⟩

/-- **Corollary 1**: On the main example `D = (-1, 1)` with uniform
measure `ϱ` and `𝒫 = ℙ_{n-1}`, let `r > 1`, `n ≥ log(r) / log(1 + √8)`, and
`0 ≤ σ ≤ (r^(1/n) - 1)² / 16`. If `v = dμ/dϱ` is strictly positive almost everywhere on
`Ω = (-(1 - σ), 1 - σ)` with `κ_w(𝒫, L²_ϱ(Ω)) < ∞`, then choosing
`m = ⌈8 κ_w(𝒫, L²_ϱ(Ω)) log(3 n / ε)⌉` achieves expected evaluation cost
`C_exp ≤ (8 κ_w(𝒫, L²_ϱ(Ω)) log(3 n / ε) + 1) ∫_{v > 0} (c(x) / w(x)) dϱ(x)`
while guaranteeing with probability at least `1 - ε` that every weighted least-squares minimizer
`pHat ∈ 𝒫` satisfies
1. `‖f - pHat‖_{L²_ϱ(D)} ≤ ‖f - f_n‖_{L²_ϱ(D)} + (8 r n / √ε) (‖f - f_n‖_{L²_ϱ(D)} + ‖e‖₂)`, and
2. `‖f - pHat‖_{L^∞_ϱ(D)} ≤ ‖f - f_n‖_{L^∞_ϱ(D)} + (8 r n / √ε) (‖f - f_n‖_{L²_ϱ(D)} + ‖e‖₂)`. -/
theorem main_example_recovery_and_cost (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : 1 < r)
    (hn_log : Real.log r / Real.log (1 + Real.sqrt 8) ≤ (n : ℝ)) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ_ub : σ ≤ (r ^ ((n : ℝ)⁻¹) - 1) ^ 2 / 16)
    {v c : ℝ → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ y, 0 ≤ v y)
    (hv_int : ∫ y, v y ∂uniformMeasure (-1) 1 = 1)
    (hv_pos : ∀ᵐ y ∂((uniformMeasure (-1) 1).restrict (Set.Ioo (-(1 - σ)) (1 - σ))), 0 < v y)
    (hc_nonneg : ∀ y, 0 ≤ c y)
    (hκw_fin : essSup (fun y ↦ ENNReal.ofReal
      (weightFn v y * subdomainChristoffelFun (polyApproxSpace n hn)
        (Set.Ioo (-(1 - σ)) (1 - σ)) y))
      ((uniformMeasure (-1) 1).restrict (Set.Ioo (-(1 - σ)) (1 - σ))) ≠ ⊤)
    {f : ℝ → ℂ} (hf_meas : Measurable f) (hf : MemLp f 2 (uniformMeasure (-1) 1))
    (hf_ess : eLpNorm (f - ((polyApproxSpace n hn).bestApprox hf).1) ⊤
      (uniformMeasure (-1) 1) ≠ ⊤)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let P := polyApproxSpace n hn
    let Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
    let m : ℕ := Nat.ceil (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
      Real.log (3 * (P.dim : ℝ) / ε))
    1 - ε ≤
      (Measure.pi (fun _ : Fin m ↦ samplingMeasure (uniformMeasure (-1) 1) v)).real
        {x : Fin m → ℝ | ∀ (e : Fin m → ℂ) (pHat : P.carrier),
          IsWlsMinimizer P (weightFn v) x (fun i ↦ f (x i) + e i) pHat →
          subdomainL2Norm (f - pHat.1) Set.univ (uniformMeasure (-1) 1) ≤
            subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
              (8 * r * (n : ℝ) / Real.sqrt ε) *
                (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
                  Real.sqrt (∑ i : Fin m, Complex.normSq (e i))) ∧
          subdomainEssSupNorm (f - pHat.1) Set.univ (uniformMeasure (-1) 1) ≤
            subdomainEssSupNorm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
              (8 * r * (n : ℝ) / Real.sqrt ε) *
                (subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
                  Real.sqrt (∑ i : Fin m, Complex.normSq (e i)))} ∧
      expectedCost c (samplingMeasure (uniformMeasure (-1) 1) v) m ≤
        (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
          Real.log (3 * (P.dim : ℝ) / ε) + 1) *
          ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 := by
  intro P Ω m
  have : IsProbabilityMeasure (samplingMeasure (uniformMeasure (-1) 1) v) :=
    isProbabilityMeasure_samplingMeasure hv_nonneg hv_int
  obtain ⟨hσ_half, hρ_pow⟩ := sigma_le_half_of_le_rpow_sub_sq hn hr hn_log hσ0 hσ_ub
  have hσ1 : σ < 1 := by linarith
  have hΩ_ne : NeZero ((uniformMeasure (-1) 1).restrict Ω) := by
    refine ⟨fun h0 ↦ ?_⟩
    have hmeas : (uniformMeasure (-1) 1) Ω = 0 := by
      simpa [Measure.restrict_apply measurableSet_Ioo] using congr_fun (congr_arg DFunLike.coe h0) Ω
    have hsub_Ioc : Ω ⊆ Set.Ioc (-1 : ℝ) 1 :=
      fun x (hx : x ∈ Set.Ioo (-(1 - σ)) (1 - σ)) ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [uniformMeasure_apply, Set.inter_eq_left.mpr hsub_Ioc, Real.volume_Ioo] at hmeas
    have hpos1 : (ENNReal.ofReal ((1 : ℝ) - -1))⁻¹ ≠ 0 := by
      rw [ne_eq, ENNReal.inv_eq_zero]; exact ENNReal.ofReal_ne_top
    have hpos2 : ENNReal.ofReal ((1 - σ) - -(1 - σ)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    exact mul_ne_zero hpos1 hpos2 hmeas
  have hP_linf_top : ∀ p : P.carrier, eLpNorm p.1 ⊤ (uniformMeasure (-1) 1) ≠ ⊤ := by
    intro p
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_of_mem_polyApproxSpace n hn p.2).continuousOn
    have hae_Ioc : ∀ᵐ x ∂(uniformMeasure (-1) 1), x ∈ Set.Ioc (-1 : ℝ) 1 := by
      rw [ae_iff, uniformMeasure_apply]
      have hinter : {x : ℝ | ¬ x ∈ Set.Ioc (-1 : ℝ) 1} ∩ Set.Ioc (-1 : ℝ) 1 = ∅ := by
        ext x; simp
      rw [hinter, measure_empty, mul_zero]
    have hae : ∀ᵐ x ∂(uniformMeasure (-1) 1), ‖p.1 x‖ₑ ≤ ENNReal.ofReal C := by
      filter_upwards [hae_Ioc] with x hx
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC x (Set.Ioc_subset_Icc_self hx))
    rw [eLpNorm_exponent_top (P.memLp_two p.1 p.2).aestronglyMeasurable]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_eNorm_bound hae)
  obtain ⟨hbdd2, hbddInf, hrem2_le, hremInf_le⟩ :=
    remezConst_polyApproxSpace_le_rpow_n n hn hσ0 hσ1
  have hrem2_rn : remezConst P Ω 2 2 ≤ r * (n : ℝ) :=
    hrem2_le.trans
      ((mul_le_mul_of_nonneg_left hρ_pow (Nat.cast_nonneg n)).trans_eq (mul_comm _ _))
  have hremInf_rn : remezConst P Ω ⊤ 2 ≤ r * (n : ℝ) :=
    hremInf_le.trans
      ((mul_le_mul_of_nonneg_left hρ_pow (Nat.cast_nonneg n)).trans_eq (mul_comm _ _))
  obtain ⟨hm_ge, hcost_le⟩ :=
    general_recipe_expectedCost_le P Ω hv_meas hv_nonneg hc_nonneg hε0 hε1
  refine ⟨?_, hcost_le⟩
  have hfull := accuracy_fullDomain P (fun _ hp ↦ measurable_of_mem_polyApproxSpace n hn hp)
    measurableSet_Ioo hv_meas hv_nonneg hv_int hv_pos hκw_fin hP_linf_top hbdd2 hbddInf
    hf_meas hf hf_ess hε0 hε1 hm_ge
  refine hfull.trans (measureReal_mono fun x hx e pHat hmin ↦ ?_)
  obtain ⟨h1, h2⟩ := hx e pHat hmin
  have herr_nn :
      0 ≤ subdomainL2Norm (f - (P.bestApprox hf).1) Set.univ (uniformMeasure (-1) 1) +
        Real.sqrt (∑ i : Fin m, Complex.normSq (e i)) :=
    add_nonneg (subdomainL2Norm_nonneg _ _ _) (Real.sqrt_nonneg _)
  have hc2 : 8 * remezConst P Ω 2 2 / Real.sqrt ε ≤ 8 * r * (n : ℝ) / Real.sqrt ε := by
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hrem2_rn (by norm_num : (0 : ℝ) ≤ 8)]
  have hcInf : 8 * remezConst P Ω ⊤ 2 / Real.sqrt ε ≤ 8 * r * (n : ℝ) / Real.sqrt ε := by
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hremInf_rn (by norm_num : (0 : ℝ) ≤ 8)]
  exact ⟨h1.trans (by linarith [mul_le_mul_of_nonneg_right hc2 herr_nn]),
    h2.trans (by linarith [mul_le_mul_of_nonneg_right hcInf herr_nn])⟩

end CorollaryOne

end Papers.arxiv_2502_10613
