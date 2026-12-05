module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. G. van Eck, Pieter Kleer, Johan S.
   H. van Leeuwaarden, "Robust Competitive Ratio for Deterministic Monopoly Pricing",
   arXiv:2509.06619, https://arxiv.org/abs/2509.06619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06619.Decomposition
public import Papers.arxiv_2509_06619.VarianceOpt

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Optimal Robust Pricing under Variance Dispersion

Connects the general competitive ratio decomposition on `MeasureTheory.Measure ℝ` to the
mean-variance-support ambiguity set `P(μ, σ, β) = P(μ, μ^2 + σ^2, β, x ↦ x^2)`, establishing the
explicit piecewise worst-case competitive ratio formula, the restriction of optimal posted prices
to `{p_l^*, p_h^*}`, and the complete dispersion-threshold characterization of optimal robust
prices under standard Lean axioms.

## Main declarations

- `varianceAmbiguitySet`, `mem_varianceAmbiguitySet_iff`, `mem_varianceAmbiguitySet_iff_variance`,
  `varianceAmbiguitySet_nonempty_iff`: measure-theoretic mean-variance-support ambiguity set and
  its variance and non-emptiness characterizations.
- `strictConvexOn_sq_Icc`, `differentiableOn_sq_Icc`, `tauOne_variance_eq`, `tauTwo_variance_eq`,
  `alphaParam_variance_low`, `vAlpha_variance_low`, `p_div_alpha_variance_low`,
  `wBeta_div_wP_add_wBeta_variance_mid`: specialization of the general moment-duality parameters
  to `φ(x) = x^2` and `s = μ^2 + σ^2`.
- `infCompRatio_varianceAmbiguitySet`, `infCompRatio_varianceAmbiguitySet_low`,
  `infCompRatio_varianceAmbiguitySet_mid`, `infCompRatio_varianceAmbiguitySet_high`: closed-form
  worst-case competitive ratio over `varianceAmbiguitySet μ σ β`.
- `variance_optPrice_mem_pair`: every global maximizer of `infCompRatio` over `p > 0` lies in
  `{varLowPrice μ σ, varHighPrice μ σ β}`.
- `optimal_price_variance_low`, `optimal_price_variance_low_unique`,
  `optimal_price_variance_high`, `optimal_price_variance_high_unique`,
  `optimal_price_variance_threshold_eq`, `optimal_price_variance_threshold_iff`,
  `varOptPrice`, `isMaxOn_varOptPrice`, `optimal_price_variance`: full measure-theoretic
  characterization of optimal robust pricing under variance dispersion.

## Source correspondence

- `Main.tex` (`arXiv:2509.06619`), Section `sec:var`
  (Theorem `th:optimal_price_variance`) and Appendix `appendix_variance` (Lemma `lemma:price1`
  and the subsequent threshold-switching lemma).

## Formalization Notes

1. In `Theorem th:optimal_price_variance` of `arXiv:2509.06619`, the Cardano radical for `p_l^*`
   writes `8/27 + μ / (2σ)` instead of `8/27 + (μ / (2σ))^2`; `varLowPrice` uses the squared term
   from `VarianceOpt`.
2. In `Theorem th:optimal_price_variance`, defining `σ^*` solely by the equation
   `R(p_l^*, σ^*) = R(p_h^*, σ^*)` admits a second root `σ₀ < σ^*` whenever `β > (3/2) μ` at
   which `p_l^*(σ₀) = p_h^*(σ₀) < τ₁`; `varThreshold` equates the two regime maxima
   `M₁(σ^*) = M₂(σ^*)`, which is equivalent to `R(p_l^*, σ^*) = R(p_h^*, σ^*)` together with
   `p_l^*(σ^*) ≤ τ₁(σ^*) ≤ p_h^*(σ^*)` (`optimal_price_variance_threshold_iff`).
-/

public section

namespace Papers.arxiv_2509_06619

open MeasureTheory Set

/-! ### Mean-Variance-Support Ambiguity Set -/

/-- Ambiguity set `P(μ, σ, β)` of probability measures supported on `[0, β]` with mean `μ` and
second moment `μ ^ 2 + σ ^ 2` (equivalently, variance `σ ^ 2`). -/
def varianceAmbiguitySet (μ σ β : ℝ) : Set (Measure ℝ) :=
  ambiguitySet μ (μ ^ 2 + σ ^ 2) β (fun x ↦ x ^ 2)

/-- Definitional unfolding lemma for `varianceAmbiguitySet`. -/
lemma varianceAmbiguitySet_def (μ σ β : ℝ) :
    varianceAmbiguitySet μ σ β = ambiguitySet μ (μ ^ 2 + σ ^ 2) β (fun x ↦ x ^ 2) := by rfl

/-- Membership characterization of `varianceAmbiguitySet μ σ β` in terms of first and second
moments. -/
@[simp]
lemma mem_varianceAmbiguitySet_iff {μ σ β : ℝ} {P : Measure ℝ} :
    P ∈ varianceAmbiguitySet μ σ β ↔
      IsProbabilityMeasure P ∧ P (Icc 0 β)ᶜ = 0 ∧ Integrable (fun x : ℝ ↦ x ^ 2) P ∧
        ∫ x, x ∂P = μ ∧ ∫ x, x ^ 2 ∂P = μ ^ 2 + σ ^ 2 := by
  rw [varianceAmbiguitySet_def, mem_ambiguitySet_iff]

private lemma integral_sub_sq_eq {μ β : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hsupp : P (Icc 0 β)ᶜ = 0) (hsq : Integrable (fun x : ℝ ↦ x ^ 2) P)
    (hmean : ∫ x, x ∂P = μ) :
    ∫ x, (x - μ) ^ 2 ∂P = (∫ x, x ^ 2 ∂P) - μ ^ 2 := by
  have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_of_support_Icc hsupp
  have hlin : Integrable (fun x : ℝ ↦ 2 * μ * x) P := hid.const_mul (2 * μ)
  have hd : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * μ * x) P := hsq.sub hlin
  calc ∫ x, (x - μ) ^ 2 ∂P
      = ∫ x, ((x ^ 2 - 2 * μ * x) + μ ^ 2) ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    _ = (∫ x, (x ^ 2 - 2 * μ * x) ∂P) + ∫ _, μ ^ 2 ∂P :=
        integral_add hd (integrable_const (μ ^ 2))
    _ = ((∫ x, x ^ 2 ∂P) - ∫ x, (2 * μ * x) ∂P) + ∫ _, μ ^ 2 ∂P := by
        rw [integral_sub hsq hlin]
    _ = (∫ x, x ^ 2 ∂P) - μ ^ 2 := by
        rw [integral_const_mul, integral_const, hmean]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        ring

/-- Equivalence between `varianceAmbiguitySet μ σ β` and the set of probability measures on
`[0, β]` with mean `μ` and centered variance `∫ (x - μ)^2 dP = σ^2`. -/
theorem mem_varianceAmbiguitySet_iff_variance {μ σ β : ℝ} {P : Measure ℝ} :
    P ∈ varianceAmbiguitySet μ σ β ↔
      IsProbabilityMeasure P ∧ P (Icc 0 β)ᶜ = 0 ∧
        ∫ x, x ∂P = μ ∧ ∫ x, (x - μ) ^ 2 ∂P = σ ^ 2 := by
  rw [mem_varianceAmbiguitySet_iff]
  constructor
  · rintro ⟨hprob, hsupp, hsq, hmean, hm2⟩
    refine ⟨hprob, hsupp, hmean, ?_⟩
    rw [integral_sub_sq_eq hsupp hsq hmean, hm2]
    ring
  · rintro ⟨hprob, hsupp, hmean, hvar⟩
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) P :=
      integrable_of_continuousOn_Icc hsupp (continuous_pow 2).continuousOn
    refine ⟨hprob, hsupp, hsq, hmean, ?_⟩
    linarith [integral_sub_sq_eq hsupp hsq hmean]

/-! ### Convexity, Differentiability, and Parameter Matching for `φ(x) = x ^ 2` -/

/-- Strict convexity of the quadratic dispersion function `x ↦ x ^ 2` on `[0, β]`. -/
theorem strictConvexOn_sq_Icc {β : ℝ} :
    StrictConvexOn ℝ (Icc 0 β) (fun x : ℝ ↦ x ^ 2) := by
  refine ⟨convex_Icc 0 β, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
      a * b * (x - y) ^ 2 + (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) := by ring
  rw [hab, sub_self, zero_mul, add_zero] at hid
  linarith

/-- Differentiability of `x ↦ x ^ 2` on `[0, β]`. -/
theorem differentiableOn_sq_Icc {β : ℝ} :
    DifferentiableOn ℝ (fun x : ℝ ↦ x ^ 2) (Icc 0 β) :=
  differentiableOn_pow 2

/-- Non-emptiness of `varianceAmbiguitySet μ σ β` for `0 < μ ≤ β` holds if and only if
`σ ^ 2 ≤ μ * (β - μ)`. -/
theorem varianceAmbiguitySet_nonempty_iff {μ σ β : ℝ} (hμ : 0 < μ) (hμβ : μ ≤ β) :
    (varianceAmbiguitySet μ σ β).Nonempty ↔ σ ^ 2 ≤ μ * (β - μ) := by
  have hβ : 0 < β := hμ.trans_le hμβ
  rw [varianceAmbiguitySet_def,
    ambiguitySet_nonempty_iff_bounds hμ hμβ strictConvexOn_sq_Icc
      differentiableOn_sq_Icc.continuousOn,
    div_le_div_iff₀ hμ hβ]
  constructor
  · rintro ⟨_, h⟩; nlinarith
  · intro h; exact ⟨by linarith [sq_nonneg σ], by nlinarith⟩

private lemma sq_disp_lo {μ σ : ℝ} (hσ : 0 < σ) :
    (fun x : ℝ ↦ x ^ 2) μ < μ ^ 2 + σ ^ 2 := by
  dsimp only
  linarith [sq_pos_of_pos hσ]

private lemma sq_disp_hi {μ σ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    ((μ ^ 2 + σ ^ 2) - (fun x : ℝ ↦ x ^ 2) 0) / μ <
      ((fun x : ℝ ↦ x ^ 2) β - (fun x : ℝ ↦ x ^ 2) 0) / β := by
  have hβ : 0 < β := hμ.trans hμβ
  dsimp only
  rw [div_lt_div_iff₀ hμ hβ]
  nlinarith

private lemma sq_lt_of_pos_lt_sqrt {μ σ β : ℝ} (hσ : 0 < σ)
    (hlt : σ < Real.sqrt (μ * (β - μ))) :
    σ ^ 2 < μ * (β - μ) := by
  have hprod : 0 < μ * (β - μ) := lt_of_not_ge fun h ↦ by
    linarith [Real.sqrt_eq_zero_of_nonpos h]
  have hsq : σ ^ 2 < (Real.sqrt (μ * (β - μ))) ^ 2 := by nlinarith
  rwa [Real.sq_sqrt hprod.le] at hsq

/-- For `φ(x) = x ^ 2` and `s = μ ^ 2 + σ ^ 2`, the general threshold `tauOne` equals
`varTau1 μ σ β = μ - σ ^ 2 / (β - μ)`. -/
theorem tauOne_variance_eq {μ σ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    tauOne μ (μ ^ 2 + σ ^ 2) β (fun x ↦ x ^ 2) = varTau1 μ σ β := by
  symm
  refine tauOne_unique hμ hμβ strictConvexOn_sq_Icc differentiableOn_sq_Icc.continuousOn
    (sq_disp_lo hσ) (sq_disp_hi hμ hμβ hσ2)
    ⟨(varTau1_pos hμβ hσ2).le, varTau1_lt_mu hμβ hσ⟩ ?_
  have hbm : β - μ ≠ 0 := (sub_pos.mpr hμβ).ne'
  have hbt : β - varTau1 μ σ β ≠ 0 :=
    (sub_pos.mpr ((varTau1_lt_mu hμβ hσ).trans hμβ)).ne'
  field_simp [hbt]
  rw [varTau1_def]
  field_simp [hbm]
  ring

/-- For `φ(x) = x ^ 2` and `s = μ ^ 2 + σ ^ 2`, the general threshold `tauTwo` equals
`varTau2 μ σ = μ + σ ^ 2 / μ`. -/
theorem tauTwo_variance_eq {μ σ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    tauTwo μ (μ ^ 2 + σ ^ 2) β (fun x ↦ x ^ 2) = varTau2 μ σ := by
  symm
  have hτ2_pos : 0 < varTau2 μ σ := hμ.trans (mu_lt_varTau2 hμ hσ)
  refine tauTwo_unique hμ hμβ strictConvexOn_sq_Icc differentiableOn_sq_Icc.continuousOn
    (sq_disp_lo hσ) (sq_disp_hi hμ hμβ hσ2)
    ⟨hτ2_pos, (varTau2_lt_beta hμ hσ2).le⟩ ?_
  field_simp [hμ.ne', hτ2_pos.ne']
  rw [varTau2_def]
  field_simp [hμ.ne']
  ring

/-- On `[0, varTau1 μ σ β]`, the two-point support partner `alphaParam` for variance dispersion
equals `μ + σ ^ 2 / (μ - p)`. -/
theorem alphaParam_variance_low {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) (hp : p ∈ Icc 0 (varTau1 μ σ β)) :
    alphaParam μ (μ ^ 2 + σ ^ 2) β (fun x ↦ x ^ 2) p = μ + σ ^ 2 / (μ - p) := by
  have hp' : p ∈ Icc 0 (tauOne μ (μ ^ 2 + σ ^ 2) β (fun x ↦ x ^ 2)) := by
    rwa [tauOne_variance_eq hμ hμβ hσ hσ2]
  have hμp : 0 < μ - p := sub_pos.mpr (hp.2.trans_lt (varTau1_lt_mu hμβ hσ))
  have hbm : 0 < β - μ := sub_pos.mpr hμβ
  set a := μ + σ ^ 2 / (μ - p)
  have ha_gt : μ < a := lt_add_of_pos_right μ (div_pos (sq_pos_of_pos hσ) hμp)
  have ha_le : a ≤ β := by
    have h1 : σ ^ 2 / (β - μ) ≤ μ - p := by linarith [hp.2, varTau1_def μ σ β]
    have h2 : σ ^ 2 ≤ (μ - p) * (β - μ) := (div_le_iff₀ hbm).mp h1
    have h3 : σ ^ 2 / (μ - p) ≤ β - μ := (div_le_iff₀ hμp).mpr (by linarith)
    dsimp [a]; linarith
  symm
  refine alphaParam_unique_low hμ hμβ strictConvexOn_sq_Icc
    differentiableOn_sq_Icc.continuousOn (sq_disp_lo hσ) (sq_disp_hi hμ hμβ hσ2)
    hp' ⟨ha_gt, ha_le⟩ ?_
  have hap : a - p ≠ 0 := (by linarith : 0 < a - p).ne'
  field_simp [hap]
  dsimp [a]
  field_simp [hμp.ne']
  ring

/-- On `(0, varTau1 μ σ β]`, the two-point upper weight `vAlpha` equals `varF1a μ σ p`. -/
theorem vAlpha_variance_low {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) (hp : p ∈ Ioc 0 (varTau1 μ σ β)) :
    vAlpha μ (μ ^ 2 + σ ^ 2) β (fun x ↦ x ^ 2) p = varF1a μ σ p := by
  have hμp : 0 < μ - p := sub_pos.mpr (hp.2.trans_lt (varTau1_lt_mu hμβ hσ))
  rw [vAlpha_def, alphaParam_variance_low hμ hμβ hσ hσ2 ⟨hp.1.le, hp.2⟩, varF1a_def,
    show μ + σ ^ 2 / (μ - p) - p = ((μ - p) ^ 2 + σ ^ 2) / (μ - p) by field_simp [hμp.ne']; ring,
    div_div_eq_mul_div, sq]

/-- On `(0, varTau1 μ σ β]`, the ratio `p / alphaParam` equals `varF1b μ σ p`. -/
theorem p_div_alpha_variance_low {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) (hp : p ∈ Ioc 0 (varTau1 μ σ β)) :
    p / alphaParam μ (μ ^ 2 + σ ^ 2) β (fun x ↦ x ^ 2) p = varF1b μ σ p := by
  have hμp : 0 < μ - p := sub_pos.mpr (hp.2.trans_lt (varTau1_lt_mu hμβ hσ))
  rw [alphaParam_variance_low hμ hμβ hσ hσ2 ⟨hp.1.le, hp.2⟩, varF1b_def,
    show μ + σ ^ 2 / (μ - p) = (μ * (μ - p) + σ ^ 2) / (μ - p) by field_simp [hμp.ne'],
    div_div_eq_mul_div]

/-- On `[varTau1 μ σ β, varTau2 μ σ]`, the three-point tail weight ratio `wBeta / (wP + wBeta)`
equals `varF2a μ σ β p`. -/
theorem wBeta_div_wP_add_wBeta_variance_mid {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ2 : σ ^ 2 < μ * (β - μ))
    (hp : p ∈ Icc (varTau1 μ σ β) (varTau2 μ σ)) :
    wBeta μ (μ ^ 2 + σ ^ 2) β (fun x ↦ x ^ 2) p /
        (wP μ (μ ^ 2 + σ ^ 2) β (fun x ↦ x ^ 2) p +
          wBeta μ (μ ^ 2 + σ ^ 2) β (fun x ↦ x ^ 2) p) =
      varF2a μ σ β p := by
  have hp0 : 0 < p := (varTau1_pos hμβ hσ2).trans_le hp.1
  have hpβ : p < β := hp.2.trans_lt (varTau2_lt_beta hμ hσ2)
  have hden : threePointDenom β (fun x ↦ x ^ 2) p ≠ 0 :=
    (threePointDenom_pos hp0 hpβ strictConvexOn_sq_Icc).ne'
  rw [wBeta_def, wP_def, ← add_div, div_div_div_cancel_right₀ hden, varF2a_def]
  congr 1 <;> ring

/-! ### Closed-Form Worst-Case Competitive Ratio -/

/-- Closed-form worst-case competitive ratio over `varianceAmbiguitySet μ σ β` for every posted
price `p > 0`. -/
theorem infCompRatio_varianceAmbiguitySet {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : 0 < σ) (hσ2 : σ ^ 2 < μ * (β - μ)) (hp : 0 < p) :
    infCompRatio (varianceAmbiguitySet μ σ β) p = varCompRatio μ σ β p := by
  by_cases hpβ : p ≤ β
  · rw [varianceAmbiguitySet_def,
      infCompRatio_formula hμ hμβ strictConvexOn_sq_Icc differentiableOn_sq_Icc
        (sq_disp_lo hσ) (sq_disp_hi hμ hμβ hσ2) ⟨hp, hpβ⟩,
      tauOne_variance_eq hμ hμβ hσ hσ2, tauTwo_variance_eq hμ hμβ hσ hσ2,
      varCompRatio_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp))]
    split_ifs with hp₁ hp₂
    · rw [vAlpha_variance_low hμ hμβ hσ hσ2 ⟨hp, hp₁⟩,
        p_div_alpha_variance_low hμ hμβ hσ hσ2 ⟨hp, hp₁⟩]
    · push Not at hp₁
      rw [wBeta_div_wP_add_wBeta_variance_mid hμ hμβ hσ2 ⟨hp₁.le, hp₂⟩, varF2b_def]
    · rfl
  · push Not at hpβ
    have hzero : ∀ P ∈ varianceAmbiguitySet μ σ β, compRatio p P = 0 := fun P hP ↦ by
      rcases mem_varianceAmbiguitySet_iff.mp hP with ⟨_, hsupp, _, _, _⟩
      rw [compRatio_def, rev_eq_zero_of_gt_beta hsupp hpβ, zero_div]
    obtain ⟨P₀, hP₀⟩ := (varianceAmbiguitySet_nonempty_iff hμ hμβ.le).mpr hσ2.le
    have himg : (fun P : Measure ℝ ↦ compRatio p P) '' varianceAmbiguitySet μ σ β = {0} := by
      ext y
      constructor
      · rintro ⟨P, hP, rfl⟩; exact mem_singleton_iff.mpr (hzero P hP)
      · intro hy; rw [mem_singleton_iff.mp hy]; exact ⟨P₀, hP₀, hzero P₀ hP₀⟩
    have hτ₁ : varTau1 μ σ β < p := ((varTau1_lt_mu hμβ hσ).trans hμβ).trans hpβ
    have hτ₂ : varTau2 μ σ < p := (varTau2_lt_beta hμ hσ2).trans hpβ
    rw [infCompRatio_def, himg, csInf_singleton, varCompRatio_def]
    simp [not_le.mpr hp, not_le.mpr hτ₁, not_le.mpr hτ₂]

/-- Low-branch evaluation of `infCompRatio (varianceAmbiguitySet μ σ β)` on
`(0, varTau1 μ σ β]`. -/
theorem infCompRatio_varianceAmbiguitySet_low {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : 0 < σ) (hσ2 : σ ^ 2 < μ * (β - μ)) (hp : p ∈ Ioc 0 (varTau1 μ σ β)) :
    infCompRatio (varianceAmbiguitySet μ σ β) p = min (varF1a μ σ p) (varF1b μ σ p) := by
  rw [infCompRatio_varianceAmbiguitySet hμ hμβ hσ hσ2 hp.1, varCompRatio_eq_min_regime1 hp]

/-- Middle-branch evaluation of `infCompRatio (varianceAmbiguitySet μ σ β)` on
`[varTau1 μ σ β, varTau2 μ σ]`. -/
theorem infCompRatio_varianceAmbiguitySet_mid {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : 0 < σ) (hσ2 : σ ^ 2 < μ * (β - μ))
    (hp : p ∈ Icc (varTau1 μ σ β) (varTau2 μ σ)) :
    infCompRatio (varianceAmbiguitySet μ σ β) p = min (varF2a μ σ β p) (varF2b β p) := by
  rw [infCompRatio_varianceAmbiguitySet hμ hμβ hσ hσ2 ((varTau1_pos hμβ hσ2).trans_le hp.1),
    varCompRatio_eq_min_regime2 hμ hμβ hσ hσ2 hp]

/-- High-branch evaluation of `infCompRatio (varianceAmbiguitySet μ σ β)` for
`p ≥ varTau2 μ σ`. -/
theorem infCompRatio_varianceAmbiguitySet_high {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : 0 < σ) (hσ2 : σ ^ 2 < μ * (β - μ)) (hp : varTau2 μ σ ≤ p) :
    infCompRatio (varianceAmbiguitySet μ σ β) p = 0 := by
  have hp0 : 0 < p := (hμ.trans (mu_lt_varTau2 hμ hσ)).trans_le hp
  have hτ₁ : varTau1 μ σ β < p :=
    ((varTau1_lt_mu hμβ hσ).trans (mu_lt_varTau2 hμ hσ)).trans_le hp
  rw [infCompRatio_varianceAmbiguitySet hμ hμβ hσ hσ2 hp0, varCompRatio_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp0)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hτ₁))]
  rcases hp.eq_or_lt with rfl | hgt
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), varF2a_eq_tau2 hμ.ne', varF2b_def]
    simp only [sub_self, mul_zero, zero_div]
    exact min_eq_left (div_nonneg hp0.le (hμ.trans hμβ).le)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt))]

/-! ### Restriction of Optimal Prices to `{p_l^*, p_h^*}` and Threshold Optimality -/

private lemma infCompRatio_nonpos_of_nonpos {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ2 : σ ^ 2 < μ * (β - μ)) (hp : p ≤ 0) :
    infCompRatio (varianceAmbiguitySet μ σ β) p ≤ 0 := by
  rw [infCompRatio_def]
  set S := (fun P : Measure ℝ ↦ compRatio p P) '' varianceAmbiguitySet μ σ β
  by_cases hbdd : BddBelow S
  · obtain ⟨P₀, hP₀⟩ := (varianceAmbiguitySet_nonempty_iff hμ hμβ.le).mpr hσ2.le
    refine (csInf_le hbdd ⟨P₀, hP₀, rfl⟩).trans ?_
    rcases mem_varianceAmbiguitySet_iff.mp hP₀ with ⟨_, hsupp, _, hmean, _⟩
    dsimp only
    rw [compRatio_def]
    exact div_nonpos_of_nonpos_of_nonneg
      (by rw [rev_def]; exact mul_nonpos_of_nonpos_of_nonneg hp measureReal_nonneg)
      (optRev_pos hμ (hμ.trans hμβ) hsupp hmean).le
  · rw [Real.sInf_of_not_bddBelow hbdd]

/-- Every global maximizer of the worst-case competitive ratio
`infCompRatio (varianceAmbiguitySet μ σ β)` on `(0, ∞)` belongs to
`{varLowPrice μ σ, varHighPrice μ σ β}`. -/
theorem variance_optPrice_mem_pair {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ))
    (hmax : IsMaxOn (infCompRatio (varianceAmbiguitySet μ σ β)) (Ioi 0) p) :
    p = varLowPrice μ σ ∨ p = varHighPrice μ σ β := by
  have hτ1_pos : 0 < varTau1 μ σ β := varTau1_pos hμβ hσ2
  have hτ1_val : 0 < infCompRatio (varianceAmbiguitySet μ σ β) (varTau1 μ σ β) := by
    rw [infCompRatio_varianceAmbiguitySet hμ hμβ hσ hσ2 hτ1_pos,
      varCompRatio_eq_min_regime1 ⟨hτ1_pos, le_rfl⟩]
    have hμτ : 0 < μ - varTau1 μ σ β := sub_pos.mpr (varTau1_lt_mu hμβ hσ)
    exact lt_min (by rw [varF1a_def]; positivity) (by rw [varF1b_def]; positivity)
  have hp_pos : 0 < p := lt_of_not_ge fun hle ↦
    not_lt.mpr (infCompRatio_nonpos_of_nonpos hμ hμβ hσ2 hle)
      (hτ1_val.trans_le (hmax hτ1_pos))
  refine varCompRatio_isMaxOn_mem_pair hμ hμβ hσ hσ2 fun q hq ↦ ?_
  change varCompRatio μ σ β q ≤ varCompRatio μ σ β p
  rw [← infCompRatio_varianceAmbiguitySet hμ hμβ hσ hσ2 hq,
    ← infCompRatio_varianceAmbiguitySet hμ hμβ hσ hσ2 hp_pos]
  exact hmax hq

/-- Low-dispersion optimality: for `0 < σ ≤ varThreshold μ β`, `varLowPrice μ σ` globally
maximizes `infCompRatio (varianceAmbiguitySet μ σ β)` over `(0, ∞)`. -/
theorem optimal_price_variance_low {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : 0 < σ) (hle : σ ≤ varThreshold μ β) :
    IsMaxOn (infCompRatio (varianceAmbiguitySet μ σ β)) (Ioi 0) (varLowPrice μ σ) := by
  have hσ2 : σ ^ 2 < μ * (β - μ) :=
    sq_lt_of_pos_lt_sqrt hσ (hle.trans_lt (varThreshold_mem_Ioo hμ hμβ).2)
  have hpl_pos : 0 < varLowPrice μ σ := (varLowPrice_mem_Ioo hμ hσ).1
  intro p hp
  change infCompRatio (varianceAmbiguitySet μ σ β) p ≤
    infCompRatio (varianceAmbiguitySet μ σ β) (varLowPrice μ σ)
  rw [infCompRatio_varianceAmbiguitySet hμ hμβ hσ hσ2 hp,
    infCompRatio_varianceAmbiguitySet hμ hμβ hσ hσ2 hpl_pos]
  exact varLowPrice_isMaxOn_of_le_threshold hμ hμβ hσ hle hp

/-- Strict uniqueness of the low-dispersion optimal price: for `0 < σ < varThreshold μ β`,
`varLowPrice μ σ` is the unique global maximizer of `infCompRatio (varianceAmbiguitySet μ σ β)`
on `(0, ∞)`. -/
theorem optimal_price_variance_low_unique {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : 0 < σ) (hlt : σ < varThreshold μ β) :
    ∀ p ∈ Ioi 0, p ≠ varLowPrice μ σ →
      infCompRatio (varianceAmbiguitySet μ σ β) p <
        infCompRatio (varianceAmbiguitySet μ σ β) (varLowPrice μ σ) := by
  have hσ2 : σ ^ 2 < μ * (β - μ) :=
    sq_lt_of_pos_lt_sqrt hσ (hlt.trans (varThreshold_mem_Ioo hμ hμβ).2)
  have hpl_pos : 0 < varLowPrice μ σ := (varLowPrice_mem_Ioo hμ hσ).1
  intro p hp hne
  rw [infCompRatio_varianceAmbiguitySet hμ hμβ hσ hσ2 hp,
    infCompRatio_varianceAmbiguitySet hμ hμβ hσ hσ2 hpl_pos]
  exact varLowPrice_isUniqueMax_of_lt_threshold hμ hμβ hσ hlt p hp hne

/-- High-dispersion optimality: for `varThreshold μ β ≤ σ < √(μ(β - μ))`, `varHighPrice μ σ β`
globally maximizes `infCompRatio (varianceAmbiguitySet μ σ β)` over `(0, ∞)`. -/
theorem optimal_price_variance_high {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hge : varThreshold μ β ≤ σ) (hlt : σ < Real.sqrt (μ * (β - μ))) :
    IsMaxOn (infCompRatio (varianceAmbiguitySet μ σ β)) (Ioi 0) (varHighPrice μ σ β) := by
  have hσ : 0 < σ := (varThreshold_mem_Ioo hμ hμβ).1.trans_le hge
  have hσ2 : σ ^ 2 < μ * (β - μ) := sq_lt_of_pos_lt_sqrt hσ hlt
  have hph_pos : 0 < varHighPrice μ σ β := (varHighPrice_mem_Ioo hμ hσ hσ2).1
  intro p hp
  change infCompRatio (varianceAmbiguitySet μ σ β) p ≤
    infCompRatio (varianceAmbiguitySet μ σ β) (varHighPrice μ σ β)
  rw [infCompRatio_varianceAmbiguitySet hμ hμβ hσ hσ2 hp,
    infCompRatio_varianceAmbiguitySet hμ hμβ hσ hσ2 hph_pos]
  exact varHighPrice_isMaxOn_of_ge_threshold hμ hμβ hge hlt hp

/-- Strict uniqueness of the high-dispersion optimal price: for
`varThreshold μ β < σ < √(μ(β - μ))`, `varHighPrice μ σ β` is the unique global maximizer of
`infCompRatio (varianceAmbiguitySet μ σ β)` on `(0, ∞)`. -/
theorem optimal_price_variance_high_unique {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hgt : varThreshold μ β < σ) (hlt : σ < Real.sqrt (μ * (β - μ))) :
    ∀ p ∈ Ioi 0, p ≠ varHighPrice μ σ β →
      infCompRatio (varianceAmbiguitySet μ σ β) p <
        infCompRatio (varianceAmbiguitySet μ σ β) (varHighPrice μ σ β) := by
  have hσ : 0 < σ := (varThreshold_mem_Ioo hμ hμβ).1.trans hgt
  have hσ2 : σ ^ 2 < μ * (β - μ) := sq_lt_of_pos_lt_sqrt hσ hlt
  have hph_pos : 0 < varHighPrice μ σ β := (varHighPrice_mem_Ioo hμ hσ hσ2).1
  intro p hp hne
  rw [infCompRatio_varianceAmbiguitySet hμ hμβ hσ hσ2 hp,
    infCompRatio_varianceAmbiguitySet hμ hμβ hσ hσ2 hph_pos]
  exact varHighPrice_isUniqueMax_of_gt_threshold hμ hμβ hgt hlt p hp hne

/-- At the critical dispersion threshold `σ^* = varThreshold μ β`, the low and high candidate
prices achieve equal worst-case competitive ratio on `varianceAmbiguitySet`. -/
theorem optimal_price_variance_threshold_eq {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    infCompRatio (varianceAmbiguitySet μ (varThreshold μ β) β)
        (varLowPrice μ (varThreshold μ β)) =
      infCompRatio (varianceAmbiguitySet μ (varThreshold μ β) β)
        (varHighPrice μ (varThreshold μ β) β) := by
  have hth := varThreshold_mem_Ioo hμ hμβ
  have hσ2 : (varThreshold μ β) ^ 2 < μ * (β - μ) := sq_lt_of_pos_lt_sqrt hth.1 hth.2
  rw [infCompRatio_varianceAmbiguitySet hμ hμβ hth.1 hσ2 (varLowPrice_mem_Ioo hμ hth.1).1,
    infCompRatio_varianceAmbiguitySet hμ hμβ hth.1 hσ2
      (varHighPrice_mem_Ioo hμ hth.1 hσ2).1,
    varCompRatio_eq_at_varThreshold hμ hμβ]

/-- Exact characterization of `varThreshold μ β` on `(0, √(μ(β - μ)))` via equality of
`infCompRatio` at `varLowPrice` and `varHighPrice` together with regime inclusion
`varLowPrice ≤ varTau1 ≤ varHighPrice`. -/
theorem optimal_price_variance_threshold_iff {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ)))) :
    σ = varThreshold μ β ↔
      varLowPrice μ σ ≤ varTau1 μ σ β ∧
        varTau1 μ σ β ≤ varHighPrice μ σ β ∧
        infCompRatio (varianceAmbiguitySet μ σ β) (varLowPrice μ σ) =
          infCompRatio (varianceAmbiguitySet μ σ β) (varHighPrice μ σ β) := by
  constructor
  · rintro rfl
    exact ⟨varLowPrice_le_varTau1_of_le_threshold hμ hμβ hσ.1 le_rfl,
      varTau1_le_varHighPrice_of_ge_threshold hμ hμβ le_rfl hσ.2,
      optimal_price_variance_threshold_eq hμ hμβ⟩
  · rintro ⟨h1, h2, heq⟩
    have hσ2 : σ ^ 2 < μ * (β - μ) := sq_lt_of_pos_lt_sqrt hσ.1 hσ.2
    have hpl := varLowPrice_mem_Ioo hμ hσ.1
    have hph := varHighPrice_mem_Ioo hμ hσ.1 hσ2
    rw [infCompRatio_varianceAmbiguitySet_low hμ hμβ hσ.1 hσ2 ⟨hpl.1, h1⟩,
      min_eq_left (varF1a_eq_varF1b_at_varLowPrice hμ hσ.1).le, ← varRegime1Max_def,
      infCompRatio_varianceAmbiguitySet_mid hμ hμβ hσ.1 hσ2 ⟨h2, hph.2.le⟩,
      ← varRegime2Max_def] at heq
    exact varThreshold_unique hμ hμβ hσ heq

/-- Piecewise optimal robust posted price selector `p^*_(μ, σ, β)` choosing `varLowPrice μ σ`
for `σ ≤ varThreshold μ β` and `varHighPrice μ σ β` otherwise. -/
noncomputable def varOptPrice (μ σ β : ℝ) : ℝ :=
  if σ ≤ varThreshold μ β then varLowPrice μ σ else varHighPrice μ σ β

/-- Definitional unfolding lemma for `varOptPrice`. -/
lemma varOptPrice_def (μ σ β : ℝ) :
    varOptPrice μ σ β =
      if σ ≤ varThreshold μ β then varLowPrice μ σ else varHighPrice μ σ β := by rfl

/-- Positivity of `varOptPrice μ σ β` on the non-degenerate parameter domain. -/
theorem varOptPrice_pos {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    0 < varOptPrice μ σ β := by
  rw [varOptPrice_def]
  split_ifs
  · exact (varLowPrice_mem_Ioo hμ hσ).1
  · exact (varHighPrice_mem_Ioo hμ hσ hσ2).1

/-- Global optimality of `varOptPrice μ σ β` for `infCompRatio (varianceAmbiguitySet μ σ β)`
on `(0, ∞)`. -/
theorem isMaxOn_varOptPrice {μ σ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    IsMaxOn (infCompRatio (varianceAmbiguitySet μ σ β)) (Ioi 0) (varOptPrice μ σ β) := by
  rw [varOptPrice_def]
  split_ifs with hle
  · exact optimal_price_variance_low hμ hμβ hσ hle
  · exact optimal_price_variance_high hμ hμβ (le_of_not_ge hle) (Real.lt_sqrt_of_sq_lt hσ2)

/-- Complete characterization of optimal robust pricing under variance dispersion:
`varLowPrice μ σ` is optimal for `σ ≤ varThreshold μ β` (uniquely for `σ < varThreshold μ β`),
`varHighPrice μ σ β` is optimal for `σ ≥ varThreshold μ β` (uniquely for `σ > varThreshold μ β`),
and the two candidate prices achieve equal worst-case competitive ratio at `varThreshold μ β`. -/
theorem optimal_price_variance {μ σ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    (σ ≤ varThreshold μ β →
      IsMaxOn (infCompRatio (varianceAmbiguitySet μ σ β)) (Ioi 0) (varLowPrice μ σ)) ∧
    (σ < varThreshold μ β →
      ∀ p ∈ Ioi 0, p ≠ varLowPrice μ σ →
        infCompRatio (varianceAmbiguitySet μ σ β) p <
          infCompRatio (varianceAmbiguitySet μ σ β) (varLowPrice μ σ)) ∧
    (varThreshold μ β ≤ σ →
      IsMaxOn (infCompRatio (varianceAmbiguitySet μ σ β)) (Ioi 0) (varHighPrice μ σ β)) ∧
    (varThreshold μ β < σ →
      ∀ p ∈ Ioi 0, p ≠ varHighPrice μ σ β →
        infCompRatio (varianceAmbiguitySet μ σ β) p <
          infCompRatio (varianceAmbiguitySet μ σ β) (varHighPrice μ σ β)) ∧
    infCompRatio (varianceAmbiguitySet μ (varThreshold μ β) β)
        (varLowPrice μ (varThreshold μ β)) =
      infCompRatio (varianceAmbiguitySet μ (varThreshold μ β) β)
        (varHighPrice μ (varThreshold μ β) β) :=
  ⟨optimal_price_variance_low hμ hμβ hσ,
    optimal_price_variance_low_unique hμ hμβ hσ,
    fun hge ↦ optimal_price_variance_high hμ hμβ hge (Real.lt_sqrt_of_sq_lt hσ2),
    fun hgt ↦ optimal_price_variance_high_unique hμ hμβ hgt (Real.lt_sqrt_of_sq_lt hσ2),
    optimal_price_variance_threshold_eq hμ hμβ⟩

end Papers.arxiv_2509_06619
