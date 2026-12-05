module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soufiane Atouani, Olivier Marchal, Julyan
   Arbel, "Optimal sub-Gaussian variance proxy for 3-mass distributions", arXiv:2510.06132,
   https://arxiv.org/abs/2510.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06132.AsymmetricThreeMassBasic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymmetric 3-Mass Distributions: Regime 2 (`4 √(p₁ p₂) < 1 - p₁ - p₂`)

Formalization of the asymmetric 3-mass distribution supported on `{-a, 0, a}` in the regime
`4 √(p₁ p₂) < 1 - p₁ - p₂`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_06132.asymRootMinus`, `Papers.arxiv_2510_06132.asymRootPlus`,
  `Papers.arxiv_2510_06132.lemma_lambda_ordering_repaired`: exact roots `λ_- < λ₀ < λ_+` of
  `asymN`, sign intervals, and positive-root threshold `0 < λ_+ ↔ asymN p₁ p₂ 0 < 0`.
* `Papers.arxiv_2510_06132.asymF`, `Papers.arxiv_2510_06132.asymCritProxy`,
  `Papers.arxiv_2510_06132.asymCritProxyNegSet`: critical-point equation and positive
  half-line threshold characterization.
* `Papers.arxiv_2510_06132.theoRegime2_repaired`,
  `Papers.arxiv_2510_06132.tendsto_asymF_atTop`,
  `Papers.arxiv_2510_06132.asymF_exists_pos_zero_of_moments`,
  `Papers.arxiv_2510_06132.theoRegime2_symmetric_case`: optimal variance proxy characterization,
  moment sufficient conditions, and recovery of the symmetric non-strict regime.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_06132

open MeasureTheory ProbabilityTheory Real Filter Topology Set

/-- Smaller root `λ_-` of `asymN p₁ p₂` in the regime `4 √(p₁ p₂) < 1 - p₁ - p₂`. -/
def asymRootMinus (p₁ p₂ : ℝ) : ℝ :=
  Real.log (((1 - p₁ - p₂) ^ 2 - 8 * p₁ * p₂ - Real.sqrt (asymDelta p₁ p₂)) /
    (2 * p₂ * (1 - p₁ - p₂)))

/-- Larger root `λ_+` of `asymN p₁ p₂` in the regime `4 √(p₁ p₂) < 1 - p₁ - p₂`. -/
def asymRootPlus (p₁ p₂ : ℝ) : ℝ :=
  Real.log (((1 - p₁ - p₂) ^ 2 - 8 * p₁ * p₂ + Real.sqrt (asymDelta p₁ p₂)) /
    (2 * p₂ * (1 - p₁ - p₂)))

/-- Unfolding lemma for `asymRootMinus`. -/
lemma asymRootMinus_def (p₁ p₂ : ℝ) :
    asymRootMinus p₁ p₂ = Real.log (((1 - p₁ - p₂) ^ 2 - 8 * p₁ * p₂ -
      Real.sqrt (asymDelta p₁ p₂)) / (2 * p₂ * (1 - p₁ - p₂))) := by rfl

/-- Unfolding lemma for `asymRootPlus`. -/
lemma asymRootPlus_def (p₁ p₂ : ℝ) :
    asymRootPlus p₁ p₂ = Real.log (((1 - p₁ - p₂) ^ 2 - 8 * p₁ * p₂ +
      Real.sqrt (asymDelta p₁ p₂)) / (2 * p₂ * (1 - p₁ - p₂))) := by rfl

private lemma exp_two_mul_lambdaZero' {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    exp (2 * asymLambdaZero p₁ p₂) = p₁ / p₂ := by
  rw [asymLambdaZero_def, show 2 * (-(1 / 2) * log (p₂ / p₁)) = -log (p₂ / p₁) by ring,
    exp_neg, exp_log (div_pos hp₂ hp₁), inv_div]

/-- Repaired root ordering and sign analysis for `asymN p₁ p₂` when `p₁, p₂ ∈ (0, 1)`,
`p₁ + p₂ < 1`, `p₁ ≤ p₂`, and `4 √(p₁ p₂) < 1 - p₁ - p₂`: `asymRootMinus < asymLambdaZero ≤ 0`
always holds, `asymLambdaZero < asymRootPlus`,
`asymRootMinus + asymRootPlus = 2 * asymLambdaZero`,
and `0 < asymRootPlus ↔ asymN p₁ p₂ 0 < 0`. -/
theorem lemma_lambda_ordering_repaired {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (hp₁₂ : p₁ + p₂ < 1) (hp_le : p₁ ≤ p₂)
    (hreg : 4 * Real.sqrt (p₁ * p₂) < 1 - p₁ - p₂) :
    (∀ x : ℝ, asymP p₁ p₂ x =
        p₂ * (1 - p₁ - p₂) * (x - exp (asymRootMinus p₁ p₂)) *
          (x - exp (asymRootPlus p₁ p₂))) ∧
      (asymN p₁ p₂ (asymRootMinus p₁ p₂) = 0 ∧ asymN p₁ p₂ (asymRootPlus p₁ p₂) = 0) ∧
      (∀ lam : ℝ, asymN p₁ p₂ lam = 0 ↔
        lam = asymRootMinus p₁ p₂ ∨ lam = asymRootPlus p₁ p₂) ∧
      asymRootMinus p₁ p₂ < asymLambdaZero p₁ p₂ ∧
      (asymLambdaZero p₁ p₂ ≤ 0 ∧ (p₁ < p₂ → asymLambdaZero p₁ p₂ < 0)) ∧
      asymLambdaZero p₁ p₂ < asymRootPlus p₁ p₂ ∧
      asymRootMinus p₁ p₂ + asymRootPlus p₁ p₂ = 2 * asymLambdaZero p₁ p₂ ∧
      (0 < asymRootPlus p₁ p₂ ↔ asymN p₁ p₂ 0 < 0) ∧
      (∀ lam < asymRootMinus p₁ p₂, 0 < asymN p₁ p₂ lam) ∧
      (∀ lam ∈ Ioo (asymRootMinus p₁ p₂) (asymRootPlus p₁ p₂), asymN p₁ p₂ lam < 0) ∧
      (∀ lam > asymRootPlus p₁ p₂, 0 < asymN p₁ p₂ lam) := by
  set p₃ := 1 - p₁ - p₂
  have hp₃ : 0 < p₃ := by linarith
  have hsq : 16 * p₁ * p₂ < p₃ ^ 2 := by
    nlinarith [mul_self_lt_mul_self (by positivity) hreg, sq_sqrt (mul_pos hp₁.1 hp₂.1).le]
  have hdelta : 0 < asymDelta p₁ p₂ := by rw [asymDelta_def]; nlinarith [mul_pos hp₁.1 hp₂.1]
  set b := p₃ ^ 2 - 8 * p₁ * p₂; set d := sqrt (asymDelta p₁ p₂); set den := 2 * p₂ * p₃
  have hb_pos : 0 < b := by nlinarith [mul_pos hp₁.1 hp₂.1]
  have hden_pos : 0 < den := mul_pos (mul_pos two_pos hp₂.1) hp₃
  have hbd_sq : b ^ 2 - asymDelta p₁ p₂ = 4 * p₁ * p₂ * p₃ ^ 2 := by
    rw [asymDelta_def]; dsimp [b, p₃]; ring
  have hd_pos : 0 < d := sqrt_pos.mpr hdelta
  have hd_lt_b : d < b := (sqrt_lt' hb_pos).mpr <| by
    nlinarith [mul_pos (mul_pos hp₁.1 hp₂.1) (sq_pos_of_pos hp₃)]
  have hr_minus_pos : 0 < (b - d) / den := div_pos (sub_pos.mpr hd_lt_b) hden_pos
  have hr_plus_pos : 0 < (b + d) / den := div_pos (add_pos hb_pos hd_pos) hden_pos
  have hr_lt : (b - d) / den < (b + d) / den := div_lt_div_of_pos_right (by linarith) hden_pos
  have hexp_m : exp (asymRootMinus p₁ p₂) = (b - d) / den := by
    rw [asymRootMinus_def]; exact exp_log hr_minus_pos
  have hexp_p : exp (asymRootPlus p₁ p₂) = (b + d) / den := by
    rw [asymRootPlus_def]; exact exp_log hr_plus_pos
  have hfac : ∀ x : ℝ, asymP p₁ p₂ x = p₂ * (1 - p₁ - p₂) * (x - exp (asymRootMinus p₁ p₂)) *
      (x - exp (asymRootPlus p₁ p₂)) := fun x ↦ by
    have hdsq : d ^ 2 = asymDelta p₁ p₂ := sq_sqrt hdelta.le
    rw [asymDelta_def] at hdsq
    rw [hexp_m, hexp_p, asymP_def]; dsimp [den, b, p₃] at *
    field_simp [hp₂.1.ne', hp₃.ne']; linear_combination hdsq
  have hN_fac (lam : ℝ) : exp lam * asymN p₁ p₂ lam =
      p₂ * p₃ * (exp lam - exp (asymRootMinus p₁ p₂)) *
        (exp lam - exp (asymRootPlus p₁ p₂)) := by rw [exp_mul_asymN, hfac]
  have hroots : asymN p₁ p₂ (asymRootMinus p₁ p₂) = 0 ∧
      asymN p₁ p₂ (asymRootPlus p₁ p₂) = 0 := by
    refine ⟨mul_left_cancel₀ (exp_pos (asymRootMinus p₁ p₂)).ne' ?_,
      mul_left_cancel₀ (exp_pos (asymRootPlus p₁ p₂)).ne' ?_⟩ <;>
      [rw [hN_fac, sub_self, mul_zero, zero_mul, mul_zero];
       rw [hN_fac, sub_self, mul_zero, mul_zero]]
  have hiff : ∀ lam : ℝ, asymN p₁ p₂ lam = 0 ↔
      lam = asymRootMinus p₁ p₂ ∨ lam = asymRootPlus p₁ p₂ := fun lam ↦ by
    constructor
    · intro hN
      have h0 : p₂ * p₃ * (exp lam - exp (asymRootMinus p₁ p₂)) *
          (exp lam - exp (asymRootPlus p₁ p₂)) = 0 := by rw [← hN_fac, hN, mul_zero]
      rcases mul_eq_zero.mp h0 with h01 | h02
      · rcases mul_eq_zero.mp h01 with h00 | h01'
        · exact False.elim ((mul_pos hp₂.1 hp₃).ne' h00)
        · exact Or.inl (exp_injective (sub_eq_zero.mp h01'))
      · exact Or.inr (exp_injective (sub_eq_zero.mp h02))
    · rintro (rfl | rfl) <;> [exact hroots.1; exact hroots.2]
  have hsum : asymRootMinus p₁ p₂ + asymRootPlus p₁ p₂ = 2 * asymLambdaZero p₁ p₂ := by
    apply exp_injective
    rw [exp_add, hexp_m, hexp_p, exp_two_mul_lambdaZero' hp₁.1 hp₂.1]
    have hdsq : d ^ 2 = asymDelta p₁ p₂ := sq_sqrt hdelta.le
    dsimp [den, b]
    rw [div_mul_div_comm, show (b - d) * (b + d) = b ^ 2 - d ^ 2 by ring, hdsq,
      show b ^ 2 - asymDelta p₁ p₂ = 4 * p₁ * p₂ * p₃ ^ 2 from hbd_sq]
    field_simp [hp₂.1.ne', hp₃.ne']; ring
  have hmp : asymRootMinus p₁ p₂ < asymRootPlus p₁ p₂ := by
    rw [asymRootMinus_def, asymRootPlus_def]; exact log_lt_log hr_minus_pos hr_lt
  have hm0 : asymRootMinus p₁ p₂ < asymLambdaZero p₁ p₂ := by linarith
  have h0p : asymLambdaZero p₁ p₂ < asymRootPlus p₁ p₂ := by linarith
  have hl0_le : asymLambdaZero p₁ p₂ ≤ 0 := by
    rw [asymLambdaZero_def]; linarith [log_nonneg ((one_le_div hp₁.1).mpr hp_le)]
  have hm_neg : asymRootMinus p₁ p₂ < 0 := hm0.trans_le hl0_le
  have h0_iff : 0 < asymRootPlus p₁ p₂ ↔ asymN p₁ p₂ 0 < 0 := by
    have h0 := hN_fac 0; rw [exp_zero, one_mul] at h0
    have hlead : 0 < p₂ * p₃ * (1 - exp (asymRootMinus p₁ p₂)) :=
      mul_pos (mul_pos hp₂.1 hp₃) (sub_pos.mpr (exp_lt_one_iff.mpr hm_neg))
    rw [h0, mul_neg_iff]
    refine ⟨fun hp ↦ Or.inl ⟨hlead, sub_neg.mpr (one_lt_exp_iff.mpr hp)⟩, fun h ↦ ?_⟩
    rcases h with ⟨_, hlt⟩ | ⟨hgt, _⟩
    · exact one_lt_exp_iff.mp (sub_neg.mp hlt)
    · exact False.elim (hlead.not_gt hgt)
  refine ⟨hfac, hroots, hiff, hm0, ⟨hl0_le, fun h ↦ (asymLambdaZero_neg_iff hp₁.1 hp₂.1).mpr h⟩,
    h0p, hsum, h0_iff, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · have hmul := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hp₂.1 hp₃)
      (sub_neg.mpr (exp_lt_exp.mpr hlam))) (sub_neg.mpr (exp_lt_exp.mpr (hlam.trans hmp)))
    rw [← hN_fac] at hmul; exact pos_of_mul_pos_right hmul (exp_pos lam).le
  · have hmul := mul_neg_of_pos_of_neg (mul_pos (mul_pos hp₂.1 hp₃)
      (sub_pos.mpr (exp_lt_exp.mpr hlam.1))) (sub_neg.mpr (exp_lt_exp.mpr hlam.2))
    rw [← hN_fac] at hmul; exact neg_of_mul_neg_right hmul (exp_pos lam).le
  · have hmul := mul_pos (mul_pos (mul_pos hp₂.1 hp₃)
      (sub_pos.mpr (exp_lt_exp.mpr (hmp.trans hlam)))) (sub_pos.mpr (exp_lt_exp.mpr hlam))
    rw [← hN_fac] at hmul; exact pos_of_mul_pos_right hmul (exp_pos lam).le

/-- Critical-point numerator `F(λ) = λ u₁(λ) - 2 u₀(λ) log u₀(λ) + λ u₀(λ) (p₂ - p₁)`. -/
def asymF (p₁ p₂ lam : ℝ) : ℝ :=
  lam * asymU1 p₁ p₂ lam - 2 * asymU0 p₁ p₂ lam * Real.log (asymU0 p₁ p₂ lam) +
    lam * asymU0 p₁ p₂ lam * (p₂ - p₁)

/-- Unfolding lemma for `asymF`. -/
lemma asymF_def (p₁ p₂ lam : ℝ) : asymF p₁ p₂ lam =
    lam * asymU1 p₁ p₂ lam - 2 * asymU0 p₁ p₂ lam * Real.log (asymU0 p₁ p₂ lam) +
      lam * asymU0 p₁ p₂ lam * (p₂ - p₁) := by rfl

/-- Value of `asymF` at `0` is `0`. -/
@[simp] lemma asymF_zero (p₁ p₂ : ℝ) : asymF p₁ p₂ 0 = 0 := by
  rw [asymF_def, asymU0_zero, log_one]; ring

private lemma contDiff_asymU0 (p₁ p₂ : ℝ) : ContDiff ℝ ⊤ (asymU0 p₁ p₂) := by
  rw [show asymU0 p₁ p₂ = fun t ↦ p₁ * exp (-t) + p₂ * exp t + (1 - p₁ - p₂) from
    funext (asymU0_def p₁ p₂)]
  exact (((contDiff_const.mul (contDiff_id.neg.exp)).add
    (contDiff_const.mul contDiff_id.exp)).add contDiff_const)

private lemma contDiff_asymU1 (p₁ p₂ : ℝ) : ContDiff ℝ ⊤ (asymU1 p₁ p₂) := by
  rw [show asymU1 p₁ p₂ = fun t ↦ -p₁ * exp (-t) + p₂ * exp t from funext (asymU1_def p₁ p₂)]
  exact ((contDiff_const.mul (contDiff_id.neg.exp)).add (contDiff_const.mul contDiff_id.exp))

/-- Smoothness (`ContDiff ℝ ⊤`) of `asymF p₁ p₂` for valid probability weights. -/
lemma contDiff_asymF {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1) :
    ContDiff ℝ ⊤ (asymF p₁ p₂) := by
  rw [show asymF p₁ p₂ = fun t ↦ t * asymU1 p₁ p₂ t -
      2 * asymU0 p₁ p₂ t * Real.log (asymU0 p₁ p₂ t) + t * asymU0 p₁ p₂ t * (p₂ - p₁) from
    funext (asymF_def p₁ p₂)]
  have hu0 := contDiff_asymU0 p₁ p₂; have hu1 := contDiff_asymU1 p₁ p₂
  have hlog := hu0.log fun t ↦ (asymU0_pos hp₁ hp₂ hp₃ t).ne'
  exact (((contDiff_id.mul hu1).sub ((contDiff_const.mul hu0).mul hlog)).add
    ((contDiff_id.mul hu0).mul contDiff_const))

/-- Continuity of `asymF p₁ p₂` for valid probability weights. -/
lemma continuous_asymF {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1) :
    Continuous (asymF p₁ p₂) := (contDiff_asymF hp₁ hp₂ hp₃).continuous

/-- Candidate critical variance proxy `(u₁(λ) / u₀(λ) - (p₂ - p₁)) / λ` at `λ ≠ 0`. -/
def asymCritProxy (p₁ p₂ lam : ℝ) : ℝ :=
  (asymU1 p₁ p₂ lam / asymU0 p₁ p₂ lam - (p₂ - p₁)) / lam

/-- Unfolding lemma for `asymCritProxy`. -/
lemma asymCritProxy_def (p₁ p₂ lam : ℝ) :
    asymCritProxy p₁ p₂ lam = (asymU1 p₁ p₂ lam / asymU0 p₁ p₂ lam - (p₂ - p₁)) / lam := by rfl

/-- Strict positivity of `asymCritProxy p₁ p₂ lam` for every `lam ≠ 0` when `0 < p₁`, `0 < p₂`,
and `p₁ + p₂ ≤ 1`. -/
lemma asymCritProxy_pos {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : p₁ + p₂ ≤ 1)
    {lam : ℝ} (hlam : lam ≠ 0) : 0 < asymCritProxy p₁ p₂ lam := by
  let φ : ℝ → ℝ := fun t ↦ asymU1 p₁ p₂ t / asymU0 p₁ p₂ t - (p₂ - p₁)
  have hφ_deriv (t : ℝ) : HasDerivAt φ
      ((asymU2 p₁ p₂ t * asymU0 p₁ p₂ t - asymU1 p₁ p₂ t ^ 2) / asymU0 p₁ p₂ t ^ 2) t := by
    convert ((hasDerivAt_asymU1 p₁ p₂ t).fun_div (hasDerivAt_asymU0 p₁ p₂ t)
      (asymU0_pos hp₁.le hp₂.le hp₃ t).ne').sub_const (p₂ - p₁) using 1; ring
  have h13 : 0 ≤ 1 - p₁ - p₂ := by linarith
  have hφ_pos_deriv (t : ℝ) : 0 < (asymU2 p₁ p₂ t * asymU0 p₁ p₂ t - asymU1 p₁ p₂ t ^ 2) /
      asymU0 p₁ p₂ t ^ 2 := by
    rw [asymU2_eq_sub, asymU1_sq_eq]
    have hnum : (asymU0 p₁ p₂ t - (1 - p₁ - p₂)) * asymU0 p₁ p₂ t -
        ((asymU0 p₁ p₂ t - (1 - p₁ - p₂)) ^ 2 - 4 * p₁ * p₂) =
        (p₁ * exp (-t) + p₂ * exp t) * (1 - p₁ - p₂) + 4 * p₁ * p₂ := by rw [asymU0_def]; ring
    rw [hnum]; exact div_pos (by positivity) (sq_pos_of_pos (asymU0_pos hp₁.le hp₂.le hp₃ t))
  have hmono : StrictMono φ := strictMono_of_deriv_pos fun t ↦ by
    rw [(hφ_deriv t).deriv]; exact hφ_pos_deriv t
  have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [asymU0_zero, div_one, asymU1_def]; simp; ring
  rw [asymCritProxy_def]
  exact (lt_or_gt_of_ne hlam).elim (fun hn ↦ div_pos_of_neg_of_neg (hφ0 ▸ hmono hn) hn)
    fun hp ↦ div_pos (hφ0 ▸ hmono hp) hp

/-- Negative-half-line critical variance-proxy set `S_{c,-}^*` for `threeMassMeasure 1 p₁ p₂`. -/
def asymCritProxyNegSet (p₁ p₂ : ℝ) : Set ℝ :=
  asymCritProxy p₁ p₂ '' {lam : ℝ | lam < 0 ∧ asymF p₁ p₂ lam = 0 ∧
    IsLocalMin (gFun id (threeMassMeasure 1 p₁ p₂) (asymCritProxy p₁ p₂ lam)) lam}

/-- Unfolding lemma for `asymCritProxyNegSet`. -/
lemma asymCritProxyNegSet_def (p₁ p₂ : ℝ) :
    asymCritProxyNegSet p₁ p₂ = asymCritProxy p₁ p₂ '' {lam : ℝ | lam < 0 ∧ asymF p₁ p₂ lam = 0 ∧
      IsLocalMin (gFun id (threeMassMeasure 1 p₁ p₂) (asymCritProxy p₁ p₂ lam)) lam} := by rfl

/-- Derivative of `centeredCGF id (threeMassMeasure 1 p₁ p₂)`. -/
lemma deriv_centeredCGF_threeMassMeasure {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp₃ : p₁ + p₂ ≤ 1) (lam : ℝ) :
    deriv (centeredCGF id (threeMassMeasure 1 p₁ p₂)) lam =
      asymU1 p₁ p₂ lam / asymU0 p₁ p₂ lam - (p₂ - p₁) := by
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁ hp₂ hp₃
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁ hp₂ hp₃
  linarith [deriv_gFun hexp 0 lam, deriv_gFun_asym hp₁ hp₂ hp₃ 0 lam]

/-- Equivalence between `asymF p₁ p₂ lam = 0` and the critical equation
`lam * M_Y'(lam) - 2 M_Y(lam) = 0` for `threeMassMeasure 1 p₁ p₂`. -/
lemma asymF_eq_zero_iff {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1)
    (lam : ℝ) : asymF p₁ p₂ lam = 0 ↔
      lam * deriv (centeredCGF id (threeMassMeasure 1 p₁ p₂)) lam -
        2 * centeredCGF id (threeMassMeasure 1 p₁ p₂) lam = 0 := by
  have hu0 : asymU0 p₁ p₂ lam ≠ 0 := (asymU0_pos hp₁ hp₂ hp₃ lam).ne'
  rw [deriv_centeredCGF_threeMassMeasure hp₁ hp₂ hp₃ lam,
    centeredCGF_threeMassMeasure hp₁ hp₂ hp₃ lam]
  have hid : lam * (asymU1 p₁ p₂ lam / asymU0 p₁ p₂ lam - (p₂ - p₁)) -
      2 * (Real.log (asymU0 p₁ p₂ lam) - lam * (p₂ - p₁)) =
      asymF p₁ p₂ lam / asymU0 p₁ p₂ lam := by rw [asymF_def]; field_simp [hu0]; ring
  rw [hid, div_eq_zero_iff]
  exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right hu0⟩

/-- Equivalence of `g_Y(λ; s) = 0 = g_Y'(λ; s)` (`λ ≠ 0`) with `s = asymCritProxy p₁ p₂ λ` and
`asymF p₁ p₂ λ = 0`. -/
lemma gFun_eq_zero_and_deriv_eq_zero_iff_asymF {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp₃ : p₁ + p₂ ≤ 1) {s lam : ℝ} (hlam : lam ≠ 0) :
    (gFun id (threeMassMeasure 1 p₁ p₂) s lam = 0 ∧
        deriv (gFun id (threeMassMeasure 1 p₁ p₂) s) lam = 0) ↔
      (s = asymCritProxy p₁ p₂ lam ∧ asymF p₁ p₂ lam = 0) := by
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁ hp₂ hp₃
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁ hp₂ hp₃
  rw [gFun_def, deriv_gFun hexp s lam, asymCritProxy_def, asymF_eq_zero_iff hp₁ hp₂ hp₃ lam,
    deriv_centeredCGF_threeMassMeasure hp₁ hp₂ hp₃ lam]
  set d := asymU1 p₁ p₂ lam / asymU0 p₁ p₂ lam - (p₂ - p₁)
  set c := centeredCGF id (threeMassMeasure 1 p₁ p₂) lam
  constructor
  · rintro ⟨hg, hd⟩
    have hs : s = d / lam := by field_simp [hlam]; linarith
    refine ⟨hs, ?_⟩
    rw [hs] at hg; field_simp [hlam] at hg ⊢; linarith
  · rintro ⟨rfl, hF⟩
    refine ⟨?_, ?_⟩ <;> [field_simp [hlam]; field_simp [hlam]] <;> linarith

private lemma exists_unique_zero_on {f : ℝ → ℝ} {S : Set ℝ}
    (h : StrictMonoOn f S ∨ StrictAntiOn f S) : ∃ z : ℝ, ∀ x ∈ S, f x = 0 → x = z :=
  (em (∃ z ∈ S, f z = 0)).elim (fun ⟨z, hz, hz0⟩ ↦ ⟨z, fun _ hx fx ↦ h.elim
    (·.injOn hx hz (fx.trans hz0.symm)) (·.injOn hx hz (fx.trans hz0.symm))⟩)
    fun hn ↦ ⟨0, fun x hx fx ↦ absurd ⟨x, hx, fx⟩ hn⟩

private lemma gFun_d2_strictAnti_Icc {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (hp₁₂ : p₁ + p₂ < 1) (hp_le : p₁ ≤ p₂) (hreg : 4 * Real.sqrt (p₁ * p₂) < 1 - p₁ - p₂)
    (s : ℝ) : StrictAntiOn (iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s))
      (Icc 0 (asymRootPlus p₁ p₂)) := by
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁.1.le hp₂.1.le hp₁₂.le
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁.1.le hp₂.1.le hp₁₂.le
  obtain ⟨_, _, _, hm0, ⟨hl0_le, _⟩, _, _, _, _, hN_neg, _⟩ :=
    lemma_lambda_ordering_repaired hp₁ hp₂ hp₁₂ hp_le hreg
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((contDiff_gFun (X := id) hexp s).continuous_iteratedDeriv 2 (by simp)).continuousOn
    fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [← iteratedDeriv_succ, iteratedDeriv_three_gFun_asym hp₁.1.le hp₂.1.le hp₁₂.le]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    ((asymU1_pos_iff hp₁.1 hp₂.1).mpr (hl0_le.trans_lt ht.1))
    (hN_neg t ⟨(hm0.trans_le hl0_le).trans ht.1, ht.2⟩))
    (pow_pos (asymU0_pos hp₁.1.le hp₂.1.le hp₁₂.le t) 3)

private lemma gFun_d2_strictMono_Ici {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (hp₁₂ : p₁ + p₂ < 1) (hp_le : p₁ ≤ p₂) (hreg : 4 * Real.sqrt (p₁ * p₂) < 1 - p₁ - p₂)
    {a : ℝ} (ha0 : 0 ≤ a) (hap : asymRootPlus p₁ p₂ ≤ a) (s : ℝ) :
    StrictMonoOn (iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s)) (Ici a) := by
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁.1.le hp₂.1.le hp₁₂.le
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁.1.le hp₂.1.le hp₁₂.le
  obtain ⟨_, _, _, _, ⟨hl0_le, _⟩, _, _, _, _, _, hN_pos⟩ :=
    lemma_lambda_ordering_repaired hp₁ hp₂ hp₁₂ hp_le hreg
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    ((contDiff_gFun (X := id) hexp s).continuous_iteratedDeriv 2 (by simp)).continuousOn
    fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [← iteratedDeriv_succ, iteratedDeriv_three_gFun_asym hp₁.1.le hp₂.1.le hp₁₂.le]
  exact div_pos (mul_pos ((asymU1_pos_iff hp₁.1 hp₂.1).mpr (hl0_le.trans_lt (ha0.trans_lt ht)))
    (hN_pos t (hap.trans_lt ht))) (pow_pos (asymU0_pos hp₁.1.le hp₂.1.le hp₁₂.le t) 3)

/-- On `(0, ∞)`, `g_Y''(·; s)` has at most two zeros in Regime 2 (`4 √(p₁ p₂) < 1 - p₁ - p₂`). -/
lemma iteratedDeriv_two_gFun_atMostTwo_pos {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) (hp₁₂ : p₁ + p₂ < 1) (hp_le : p₁ ≤ p₂)
    (hreg : 4 * Real.sqrt (p₁ * p₂) < 1 - p₁ - p₂) (s : ℝ) :
    ∃ z₁ z₂ : ℝ, ∀ lam > 0,
      iteratedDeriv 2 (gFun id (threeMassMeasure 1 p₁ p₂) s) lam = 0 →
        lam = z₁ ∨ lam = z₂ := by
  obtain ⟨_, _, _, _, _, _, _, h0_iff, _, _, _⟩ :=
    lemma_lambda_ordering_repaired hp₁ hp₂ hp₁₂ hp_le hreg
  by_cases hN0 : asymN p₁ p₂ 0 < 0
  · have hlp_pos : 0 < asymRootPlus p₁ p₂ := h0_iff.mpr hN0
    obtain ⟨z₁, hz₁⟩ := exists_unique_zero_on
      (Or.inr (gFun_d2_strictAnti_Icc hp₁ hp₂ hp₁₂ hp_le hreg s))
    obtain ⟨z₂, hz₂⟩ := exists_unique_zero_on
      (Or.inl (gFun_d2_strictMono_Ici hp₁ hp₂ hp₁₂ hp_le hreg hlp_pos.le le_rfl s))
    exact ⟨z₁, z₂, fun lam hlam h0 ↦ (le_total lam (asymRootPlus p₁ p₂)).elim
      (fun h ↦ Or.inl (hz₁ lam ⟨hlam.le, h⟩ h0)) fun h ↦ Or.inr (hz₂ lam h h0)⟩
  · have hlp_le : asymRootPlus p₁ p₂ ≤ 0 := not_lt.mp fun h ↦ hN0 (h0_iff.mp h)
    obtain ⟨z₁, hz₁⟩ := exists_unique_zero_on
      (Or.inl (gFun_d2_strictMono_Ici hp₁ hp₂ hp₁₂ hp_le hreg le_rfl hlp_le s))
    exact ⟨z₁, z₁, fun lam hlam h0 ↦ Or.inl (hz₁ lam hlam.le h0)⟩

/-- At `s = Var[id; μ₃]`, the simultaneous equations `g_Y = 0 = g_Y'` have no solution on
`(0, ∞)` in Regime 2. -/
lemma no_pos_crit_at_variance {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (hp₁₂ : p₁ + p₂ < 1) (hp_le : p₁ ≤ p₂) (hreg : 4 * Real.sqrt (p₁ * p₂) < 1 - p₁ - p₂) :
    ¬ ∃ lam > 0, gFun id (threeMassMeasure 1 p₁ p₂) Var[id; threeMassMeasure 1 p₁ p₂] lam = 0 ∧
      deriv (gFun id (threeMassMeasure 1 p₁ p₂) Var[id; threeMassMeasure 1 p₁ p₂]) lam = 0 := by
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁.1.le hp₂.1.le hp₁₂.le
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁.1.le hp₂.1.le hp₁₂.le
  have ho := tendsto_centeredCGF_div_sq_threeMassMeasure 1 hp₁.1.le hp₂.1.le hp₁₂.le
  have hv_pos := variance_threeMassMeasure_pos one_pos hp₁ hp₂ hp₁₂ HasLaw.id
  rintro ⟨lam, hlam, hg, hd⟩
  exact (lemmaMerged_repaired_pos hexp ho
    (fun s _ ↦ iteratedDeriv_two_gFun_atMostTwo_pos hp₁ hp₂ hp₁₂ hp_le hreg s)).1
    lam _ hlam hv_pos le_rfl ⟨hg, hd⟩

/-- Positive half-line variation analysis in Regime 2 (`4 √(p₁ p₂) < 1 - p₁ - p₂`): `asymF p₁ p₂`
has at most one positive zero, any positive zero `λ_c` satisfies `Var[id; μ₃] < asymCritProxy`
and gives the exact nonnegativity threshold of `g_Y(·; t)` on `[0, ∞)`, and absence of a positive
zero implies nonnegativity of `g_Y(·; t)` on `[0, ∞)` for all `t ≥ Var[id; μ₃]`. -/
theorem asymRegime2_pos_halfline {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (hp₁₂ : p₁ + p₂ < 1) (hp_le : p₁ ≤ p₂) (hreg : 4 * Real.sqrt (p₁ * p₂) < 1 - p₁ - p₂) :
    let μ₃ := threeMassMeasure 1 p₁ p₂
    (∀ lam₁ > 0, ∀ lam₂ > 0, asymF p₁ p₂ lam₁ = 0 → asymF p₁ p₂ lam₂ = 0 → lam₁ = lam₂) ∧
      (∀ lam_c > 0, asymF p₁ p₂ lam_c = 0 →
        Var[id; μ₃] < asymCritProxy p₁ p₂ lam_c ∧
          ∀ t ≥ Var[id; μ₃], (∀ x ≥ 0, 0 ≤ gFun id μ₃ t x) ↔ asymCritProxy p₁ p₂ lam_c ≤ t) ∧
      ((¬ ∃ lam > 0, asymF p₁ p₂ lam = 0) →
        ∀ t ≥ Var[id; μ₃], ∀ x ≥ 0, 0 ≤ gFun id μ₃ t x) := by
  dsimp only; set μ₃ := threeMassMeasure 1 p₁ p₂
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁.1.le hp₂.1.le hp₁₂.le
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁.1.le hp₂.1.le hp₁₂.le
  have ho := tendsto_centeredCGF_div_sq_threeMassMeasure 1 hp₁.1.le hp₂.1.le hp₁₂.le
  obtain ⟨hno_le, huniq, hthresh, hnosol⟩ := lemmaMerged_repaired_pos hexp ho
    fun s _ ↦ iteratedDeriv_two_gFun_atMostTwo_pos hp₁ hp₂ hp₁₂ hp_le hreg s
  have hvar_gt : ∀ lam > 0, asymF p₁ p₂ lam = 0 →
      Var[id; μ₃] < asymCritProxy p₁ p₂ lam := fun lam hlam hF ↦ by
    obtain ⟨hg, hd⟩ := (gFun_eq_zero_and_deriv_eq_zero_iff_asymF hp₁.1.le hp₂.1.le hp₁₂.le
      hlam.ne').mpr ⟨rfl, hF⟩
    exact not_le.mp fun hle ↦
      hno_le lam _ hlam (asymCritProxy_pos hp₁.1 hp₂.1 hp₁₂.le hlam.ne') hle ⟨hg, hd⟩
  refine ⟨fun lam₁ h₁ lam₂ h₂ hF₁ hF₂ ↦ ?_, fun lam_c hlc hFc ↦ ?_, fun hno ↦ ?_⟩
  · obtain ⟨hg₁, hd₁⟩ := (gFun_eq_zero_and_deriv_eq_zero_iff_asymF hp₁.1.le hp₂.1.le hp₁₂.le
      h₁.ne').mpr ⟨rfl, hF₁⟩
    obtain ⟨hg₂, hd₂⟩ := (gFun_eq_zero_and_deriv_eq_zero_iff_asymF hp₁.1.le hp₂.1.le hp₁₂.le
      h₂.ne').mpr ⟨rfl, hF₂⟩
    exact (huniq lam₁ _ lam₂ _ h₁ (asymCritProxy_pos hp₁.1 hp₂.1 hp₁₂.le h₁.ne') hg₁ hd₁
      h₂ (asymCritProxy_pos hp₁.1 hp₂.1 hp₁₂.le h₂.ne') hg₂ hd₂).1
  · obtain ⟨hg, hd⟩ := (gFun_eq_zero_and_deriv_eq_zero_iff_asymF hp₁.1.le hp₂.1.le hp₁₂.le
      hlc.ne').mpr ⟨rfl, hFc⟩
    exact ⟨hvar_gt lam_c hlc hFc,
      hthresh lam_c (asymCritProxy p₁ p₂ lam_c) hlc
        (asymCritProxy_pos hp₁.1 hp₂.1 hp₁₂.le hlc.ne') hg hd⟩
  · refine hnosol fun ⟨lam, s, hlam, _, hg, hd⟩ ↦ hno ⟨lam, hlam, ?_⟩
    exact ((gFun_eq_zero_and_deriv_eq_zero_iff_asymF hp₁.1.le hp₂.1.le hp₁₂.le hlam.ne').mp
      ⟨hg, hd⟩).2

private lemma bddAbove_critProxySet_threeMass {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp₃ : p₁ + p₂ ≤ 1) : BddAbove (critProxySet id (threeMassMeasure 1 p₁ p₂)) := by
  set μ₃ := threeMassMeasure 1 p₁ p₂
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁ hp₂ hp₃
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁ hp₂ hp₃
  obtain ⟨v₀, hv₀⟩ := isSubgaussian_threeMassMeasure hp₁ hp₂ hp₃ (HasLaw.id (μ := μ₃))
  refine ⟨v₀, ?_⟩
  rintro s ⟨lam, ⟨hlam0, hsys, _⟩, rfl⟩
  have hg0 : gFun id μ₃ (deriv (centeredCGF id μ₃) lam / lam) lam = 0 := by
    rw [gFun_def]; field_simp [hlam0]; linarith
  have hv_nn := (isVarianceProxy_iff_gFun_nonneg (X := id) hexp hv₀.1).mp hv₀ lam
  have hdiff : gFun id μ₃ v₀ lam - gFun id μ₃ (deriv (centeredCGF id μ₃) lam / lam) lam =
      1 / 2 * lam ^ 2 * (v₀ - deriv (centeredCGF id μ₃) lam / lam) := by
    rw [gFun_def, gFun_def]; ring
  nlinarith [sq_pos_of_ne_zero hlam0]

private lemma asymCritProxyNegSet_eq_neg_critProxySet {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp₃ : p₁ + p₂ ≤ 1) : asymCritProxyNegSet p₁ p₂ = (fun lam ↦
      deriv (centeredCGF id (threeMassMeasure 1 p₁ p₂)) lam / lam) ''
      {lam ∈ critLambdaSet id (threeMassMeasure 1 p₁ p₂) | lam < 0} := by
  ext s; rw [asymCritProxyNegSet_def]
  simp only [mem_image, mem_ofPred_eq, mem_critLambdaSet_iff]
  constructor
  · rintro ⟨lam, ⟨hlam, hF, hmin⟩, rfl⟩
    have hd := deriv_centeredCGF_threeMassMeasure hp₁ hp₂ hp₃ lam
    refine ⟨lam, ⟨⟨hlam.ne, (asymF_eq_zero_iff hp₁ hp₂ hp₃ lam).mp hF, ?_⟩, hlam⟩, ?_⟩
    · rwa [hd, ← asymCritProxy_def]
    · rw [asymCritProxy_def, hd]
  · rintro ⟨lam, ⟨⟨_, hsys, hmin⟩, hlam⟩, rfl⟩
    have hd := deriv_centeredCGF_threeMassMeasure hp₁ hp₂ hp₃ lam
    have h_eq : deriv (centeredCGF id (threeMassMeasure 1 p₁ p₂)) lam / lam =
        asymCritProxy p₁ p₂ lam := by rw [asymCritProxy_def, hd]
    exact ⟨lam, ⟨hlam, (asymF_eq_zero_iff hp₁ hp₂ hp₃ lam).mpr hsys, h_eq ▸ hmin⟩, h_eq.symm⟩

/-- Repaired optimal variance proxy characterization in Regime 2 (`4 √(p₁ p₂) < 1 - p₁ - p₂`)
for `X ~ threeMassMeasure a p₁ p₂` (`a > 0`, `p₁, p₂ ∈ (0, 1)`, `p₁ + p₂ < 1`, `p₁ ≤ p₂`). -/
theorem theoRegime2_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {a p₁ p₂ : ℝ} (ha : 0 < a) (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) (hp₁₂ : p₁ + p₂ < 1)
    (hp_le : p₁ ≤ p₂) (hreg : 4 * Real.sqrt (p₁ * p₂) < 1 - p₁ - p₂)
    (hX : HasLaw X (threeMassMeasure a p₁ p₂) P) :
    let μ₃ := threeMassMeasure 1 p₁ p₂
    (∀ lam₁ > 0, ∀ lam₂ > 0, asymF p₁ p₂ lam₁ = 0 → asymF p₁ p₂ lam₂ = 0 → lam₁ = lam₂) ∧
      (∀ lam_c > 0, asymF p₁ p₂ lam_c = 0 →
        Var[id; μ₃] < asymCritProxy p₁ p₂ lam_c ∧
        optimalVarianceProxy X P = a ^ 2 * max (max Var[id; μ₃]
          (sSup (asymCritProxyNegSet p₁ p₂))) (asymCritProxy p₁ p₂ lam_c)) ∧
      ((¬ ∃ lam > 0, asymF p₁ p₂ lam = 0) →
        (∀ t ≥ Var[id; μ₃], ∀ x ≥ 0, 0 ≤ gFun id μ₃ t x) ∧
        optimalVarianceProxy X P = a ^ 2 * max Var[id; μ₃] (sSup (asymCritProxyNegSet p₁ p₂))) ∧
      (p₁ < p₂ → a ^ 2 * (2 * (p₂ - p₁) / (Real.log p₂ - Real.log p₁)) ≤
        optimalVarianceProxy X P) := by
  dsimp only; set μ₃ := threeMassMeasure 1 p₁ p₂
  have := isProbabilityMeasure_threeMassMeasure (a := 1) hp₁.1.le hp₂.1.le hp₁₂.le
  have hexp := integrableExpSet_sub_mean_threeMassMeasure 1 hp₁.1.le hp₂.1.le hp₁₂.le
  have ho := tendsto_centeredCGF_div_sq_threeMassMeasure 1 hp₁.1.le hp₂.1.le hp₁₂.le
  have hscale := optimalVarianceProxy_threeMassMeasure_scale ha.ne' hp₁.1.le hp₂.1.le hp₁₂.le hX
  have hgen := generalCharac (X := id) (P := μ₃) hexp ho
  obtain ⟨huniq, hpos_half, hno_half⟩ := asymRegime2_pos_halfline hp₁ hp₂ hp₁₂ hp_le hreg
  have hneg_sub : asymCritProxyNegSet p₁ p₂ ⊆ critProxySet id μ₃ := by
    rw [asymCritProxyNegSet_eq_neg_critProxySet hp₁.1.le hp₂.1.le hp₁₂.le, critProxySet_def]
    exact image_mono fun _ h ↦ h.1
  have hbdd_neg : BddAbove (asymCritProxyNegSet p₁ p₂) :=
    (bddAbove_critProxySet_threeMass hp₁.1.le hp₂.1.le hp₁₂.le).mono hneg_sub
  refine ⟨huniq, fun lam_c hlc hFc ↦ ?_, fun hno ↦ ?_, fun hp12 ↦ ?_⟩
  · obtain ⟨hvar_lt, hthresh⟩ := hpos_half lam_c hlc hFc
    have hset : critProxySet id μ₃ = asymCritProxyNegSet p₁ p₂ ∪ {asymCritProxy p₁ p₂ lam_c} := by
      ext s
      rw [mem_union, mem_singleton_iff,
        asymCritProxyNegSet_eq_neg_critProxySet hp₁.1.le hp₂.1.le hp₁₂.le, critProxySet_def]
      simp only [mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨lam, hlam, rfl⟩
        rcases lt_or_gt_of_ne (mem_critLambdaSet_iff.mp hlam).1 with hn | hp
        · exact Or.inl ⟨lam, ⟨hlam, hn⟩, rfl⟩
        · have heq := huniq lam hp lam_c hlc ((asymF_eq_zero_iff hp₁.1.le hp₂.1.le
            hp₁₂.le lam).mpr (mem_critLambdaSet_iff.mp hlam).2.1) hFc
          subst heq
          exact Or.inr (by rw [asymCritProxy_def, deriv_centeredCGF_threeMassMeasure hp₁.1.le
            hp₂.1.le hp₁₂.le])
      · rintro (⟨lam, ⟨hlam, _⟩, rfl⟩ | rfl)
        · exact ⟨lam, hlam, rfl⟩
        · have hnonneg : ∀ x ≥ 0, 0 ≤ gFun id μ₃ (asymCritProxy p₁ p₂ lam_c) x :=
            (hthresh _ hvar_lt.le).mpr le_rfl
          have hg0 : gFun id μ₃ (asymCritProxy p₁ p₂ lam_c) lam_c = 0 :=
            ((gFun_eq_zero_and_deriv_eq_zero_iff_asymF hp₁.1.le hp₂.1.le hp₁₂.le hlc.ne').mpr
              ⟨rfl, hFc⟩).1
          have hd := deriv_centeredCGF_threeMassMeasure hp₁.1.le hp₂.1.le hp₁₂.le lam_c
          have hmin : IsLocalMin (gFun id μ₃ (asymCritProxy p₁ p₂ lam_c)) lam_c :=
            Filter.Eventually.mono (Ioo_mem_nhds hlc (by linarith : lam_c < lam_c + 1))
              fun x hx ↦ hg0 ▸ hnonneg x hx.1.le
          refine ⟨lam_c, (mem_critLambdaSet_iff).mpr ⟨hlc.ne', (asymF_eq_zero_iff hp₁.1.le
            hp₂.1.le hp₁₂.le lam_c).mp hFc, ?_⟩, ?_⟩
          · dsimp only [μ₃]; rwa [hd, ← asymCritProxy_def]
          · dsimp only [μ₃]; rw [asymCritProxy_def, hd]
    have hmax : max Var[id; μ₃] (sSup (critProxySet id μ₃)) =
        max (max Var[id; μ₃] (sSup (asymCritProxyNegSet p₁ p₂))) (asymCritProxy p₁ p₂ lam_c) := by
      rw [hset]
      by_cases hne : (asymCritProxyNegSet p₁ p₂).Nonempty
      · rw [csSup_union hbdd_neg hne bddAbove_singleton (singleton_nonempty _), csSup_singleton,
          max_assoc]
      · rw [not_nonempty_iff_eq_empty] at hne
        rw [hne, empty_union, csSup_singleton, Real.sSup_empty,
          max_eq_left (variance_nonneg id μ₃)]
    exact ⟨hvar_lt, by rw [hscale, hgen, hmax]⟩
  · refine ⟨hno_half hno, ?_⟩
    have hset : critProxySet id μ₃ = asymCritProxyNegSet p₁ p₂ := by
      ext s
      rw [asymCritProxyNegSet_eq_neg_critProxySet hp₁.1.le hp₂.1.le hp₁₂.le, critProxySet_def]
      simp only [mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨lam, hlam, hs⟩ ↦ (lt_or_gt_of_ne (mem_critLambdaSet_iff.mp hlam).1).elim
        (fun hn ↦ ⟨lam, ⟨hlam, hn⟩, hs⟩) fun hp ↦ False.elim (hno ⟨lam, hp,
          (asymF_eq_zero_iff hp₁.1.le hp₂.1.le hp₁₂.le lam).mpr
            (mem_critLambdaSet_iff.mp hlam).2.1⟩),
        fun ⟨lam, ⟨hlam, _⟩, hs⟩ ↦ ⟨lam, hlam, hs⟩⟩
    rw [hscale, hgen, hset]
  · rw [hscale]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
    set s_sym := 2 * (p₂ - p₁) / (Real.log p₂ - Real.log p₁)
    have hopt := hasSubgaussianMGF_optimalVarianceProxy
      (isSubgaussian_threeMassMeasure (a := 1) hp₁.1.le hp₂.1.le hp₁₂.le (HasLaw.id (μ := μ₃)))
    have hlam0_neg : 2 * asymLambdaZero p₁ p₂ < 0 := by
      linarith [(asymLambdaZero_neg_iff hp₁.1 hp₂.1).mpr hp12]
    have hmgf := hopt.cgf_le (2 * asymLambdaZero p₁ p₂)
    rw [Real.coe_toNNReal _ optimalVarianceProxy_nonneg] at hmgf
    have hg_nonneg : 0 ≤ gFun id μ₃ (optimalVarianceProxy id μ₃) (2 * asymLambdaZero p₁ p₂) := by
      rw [gFun_def, centeredCGF_def]; linarith
    have h0 := gFun_two_mul_lambdaZero hp₁.1 hp₂.1 hp₁₂.le hp12.ne
    have hdiff : gFun id μ₃ (optimalVarianceProxy id μ₃) (2 * asymLambdaZero p₁ p₂) -
        gFun id μ₃ s_sym (2 * asymLambdaZero p₁ p₂) =
        1 / 2 * (2 * asymLambdaZero p₁ p₂) ^ 2 * (optimalVarianceProxy id μ₃ - s_sym) := by
      rw [gFun_def, gFun_def]; ring
    nlinarith [sq_pos_of_ne_zero hlam0_neg.ne]

/-- Asymptotic divergence `asymF p₁ p₂ λ → -∞` as `λ → +∞`. -/
lemma tendsto_asymF_atTop {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₁₂ : p₁ + p₂ < 1) :
    Tendsto (asymF p₁ p₂) atTop atBot := by
  have hexp2 : Tendsto (fun lam : ℝ ↦ p₁ * exp (-2 * lam)) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (by norm_num : (-2 : ℝ) < 0))).const_mul p₁)
  have h1 : Tendsto (fun lam : ℝ ↦ asymU1 p₁ p₂ lam / exp lam) atTop (𝓝 p₂) := by
    rw [show (fun lam : ℝ ↦ asymU1 p₁ p₂ lam / exp lam) = fun lam ↦ p₂ - p₁ * exp (-2 * lam) from
      funext fun lam ↦ by
        rw [asymU1_def, show -2 * lam = -lam - lam by ring, exp_sub]
        field_simp [(exp_pos lam).ne']; ring]
    simpa using tendsto_const_nhds.sub hexp2
  have h0 : Tendsto (fun lam : ℝ ↦ asymU0 p₁ p₂ lam / exp lam) atTop (𝓝 p₂) := by
    rw [show (fun lam : ℝ ↦ asymU0 p₁ p₂ lam / exp lam) =
        fun lam ↦ p₂ + p₁ * exp (-2 * lam) + (1 - p₁ - p₂) * exp (-lam) from
      funext fun lam ↦ by
        rw [asymU0_def, show -2 * lam = -lam - lam by ring, exp_sub, exp_neg]
        field_simp [(exp_pos lam).ne']; ring]
    have h2b : Tendsto (fun lam : ℝ ↦ (1 - p₁ - p₂) * exp (-lam)) atTop (𝓝 0) := by
      simpa using ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (1 - p₁ - p₂))
    simpa using ((tendsto_const_nhds.add hexp2).add h2b)
  have hlog : Tendsto (fun lam : ℝ ↦ Real.log (asymU0 p₁ p₂ lam) / lam) atTop (𝓝 1) := by
    have heq : ∀ᶠ lam : ℝ in atTop,
        1 + Real.log (asymU0 p₁ p₂ lam / exp lam) / lam = Real.log (asymU0 p₁ p₂ lam) / lam := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [log_div (asymU0_pos hp₁.le hp₂.le hp₁₂.le lam).ne' (exp_pos lam).ne', log_exp]
      field_simp [hlam.ne']; ring
    have hc : Tendsto (fun lam ↦ Real.log (asymU0 p₁ p₂ lam / exp lam)) atTop (𝓝 (Real.log p₂)) :=
      (Real.continuousAt_log hp₂.ne').tendsto.comp h0
    exact Filter.Tendsto.congr' heq
      (by simpa using tendsto_const_nhds.add (hc.div_atTop tendsto_id))
  have hquot : Tendsto (fun lam : ℝ ↦ asymF p₁ p₂ lam / (lam * exp lam)) atTop
      (𝓝 (-p₂ * (1 + p₁ - p₂))) := by
    have heq : ∀ᶠ lam : ℝ in atTop, asymU1 p₁ p₂ lam / exp lam -
        2 * (asymU0 p₁ p₂ lam / exp lam) * (Real.log (asymU0 p₁ p₂ lam) / lam) +
        (asymU0 p₁ p₂ lam / exp lam) * (p₂ - p₁) = asymF p₁ p₂ lam / (lam * exp lam) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [asymF_def]; field_simp [hlam.ne', (exp_pos lam).ne']
    have hlim : Tendsto (fun lam : ℝ ↦ asymU1 p₁ p₂ lam / exp lam -
        2 * (asymU0 p₁ p₂ lam / exp lam) * (Real.log (asymU0 p₁ p₂ lam) / lam) +
        (asymU0 p₁ p₂ lam / exp lam) * (p₂ - p₁)) atTop (𝓝 (-p₂ * (1 + p₁ - p₂))) := by
      convert ((h1.sub ((h0.const_mul 2).mul hlog)).add (h0.mul_const (p₂ - p₁))) using 2; ring
    exact Filter.Tendsto.congr' heq hlim
  have hneg : -p₂ * (1 + p₁ - p₂) < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hp₂) (by linarith)
  have hmul := Filter.Tendsto.neg_mul_atTop hneg hquot
    (tendsto_id.atTop_mul_atTop₀ tendsto_exp_atTop)
  refine Filter.Tendsto.congr' ?_ hmul
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact div_mul_cancel₀ _ (mul_pos hlam (exp_pos lam)).ne'

private def asymF1 (p₁ p₂ t : ℝ) : ℝ :=
  t * asymU2 p₁ p₂ t - asymU1 p₁ p₂ t + (p₂ - p₁) * asymU0 p₁ p₂ t +
    (p₂ - p₁) * t * asymU1 p₁ p₂ t - 2 * asymU1 p₁ p₂ t * Real.log (asymU0 p₁ p₂ t)

private def asymF2 (p₁ p₂ t : ℝ) : ℝ :=
  t * asymU1 p₁ p₂ t + 2 * (p₂ - p₁) * asymU1 p₁ p₂ t + (p₂ - p₁) * t * asymU2 p₁ p₂ t -
    2 * asymU2 p₁ p₂ t * Real.log (asymU0 p₁ p₂ t) - 2 * asymU1 p₁ p₂ t ^ 2 / asymU0 p₁ p₂ t

private def asymF3 (p₁ p₂ t : ℝ) : ℝ :=
  asymU1 p₁ p₂ t + t * asymU2 p₁ p₂ t + 3 * (p₂ - p₁) * asymU2 p₁ p₂ t +
    (p₂ - p₁) * t * asymU1 p₁ p₂ t - 2 * asymU1 p₁ p₂ t * Real.log (asymU0 p₁ p₂ t) -
    6 * asymU1 p₁ p₂ t * asymU2 p₁ p₂ t / asymU0 p₁ p₂ t +
    2 * asymU1 p₁ p₂ t ^ 3 / asymU0 p₁ p₂ t ^ 2

private lemma hasDerivAt_asymF {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1)
    (t : ℝ) : HasDerivAt (asymF p₁ p₂) (asymF1 p₁ p₂ t) t := by
  have hu0 := hasDerivAt_asymU0 p₁ p₂ t; have hu1 := hasDerivAt_asymU1 p₁ p₂ t
  have hu0_pos := (asymU0_pos hp₁ hp₂ hp₃ t).ne'
  convert (((hasDerivAt_id' t).fun_mul hu1).fun_sub ((hu0.const_mul 2).fun_mul
    (hu0.log hu0_pos))).fun_add (((hasDerivAt_id' t).fun_mul hu0).mul_const (p₂ - p₁)) using 1
  · ext x; rw [asymF_def]
  · dsimp [asymF1]; field_simp [hu0_pos]; ring

private lemma hasDerivAt_asymF1 {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1)
    (t : ℝ) : HasDerivAt (asymF1 p₁ p₂) (asymF2 p₁ p₂ t) t := by
  have hu0 := hasDerivAt_asymU0 p₁ p₂ t; have hu1 := hasDerivAt_asymU1 p₁ p₂ t
  have hu2 := hasDerivAt_asymU2 p₁ p₂ t; rw [asymU3_def] at hu2
  have hu0_pos := (asymU0_pos hp₁ hp₂ hp₃ t).ne'
  convert (((((hasDerivAt_id' t).fun_mul hu2).fun_sub hu1).fun_add
    (hu0.const_mul (p₂ - p₁))).fun_add (((hasDerivAt_id' t).const_mul (p₂ - p₁)).fun_mul
      hu1)).fun_sub ((hu1.const_mul 2).fun_mul (hu0.log hu0_pos)) using 1
  · rfl
  · dsimp [asymF2]; field_simp [hu0_pos]; ring

private lemma hasDerivAt_asymF2 {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1)
    (t : ℝ) : HasDerivAt (asymF2 p₁ p₂) (asymF3 p₁ p₂ t) t := by
  have hu0 := hasDerivAt_asymU0 p₁ p₂ t; have hu1 := hasDerivAt_asymU1 p₁ p₂ t
  have hu2 := hasDerivAt_asymU2 p₁ p₂ t; rw [asymU3_def] at hu2
  have hu0_pos := (asymU0_pos hp₁ hp₂ hp₃ t).ne'
  have hd_sq := ((hu1.fun_pow 2).const_mul 2).fun_div hu0 hu0_pos
  convert (((((hasDerivAt_id' t).fun_mul hu1).fun_add (hu1.const_mul (2 * (p₂ - p₁)))).fun_add
    (((hasDerivAt_id' t).const_mul (p₂ - p₁)).fun_mul hu2)).fun_sub
    ((hu2.const_mul 2).fun_mul (hu0.log hu0_pos))).fun_sub hd_sq using 1
  · rfl
  · dsimp [asymF3]; norm_num; field_simp [hu0_pos]; ring

/-- Taylor derivatives of `asymF p₁ p₂` at `0` in terms of central moments `M₃` and `M₄` of
`threeMassMeasure 1 p₁ p₂`. -/
lemma iteratedDeriv_asymF_zero {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : p₁ + p₂ ≤ 1) :
    let μ₃ := threeMassMeasure 1 p₁ p₂
    let M₃ := ∫ x, (x - (p₂ - p₁)) ^ 3 ∂μ₃
    let M₄ := ∫ x, (x - (p₂ - p₁)) ^ 4 ∂μ₃
    asymF p₁ p₂ 0 = 0 ∧ deriv (asymF p₁ p₂) 0 = 0 ∧ iteratedDeriv 2 (asymF p₁ p₂) 0 = 0 ∧
      iteratedDeriv 3 (asymF p₁ p₂) 0 = M₃ ∧
      iteratedDeriv 4 (asymF p₁ p₂) 0 =
        4 * (p₂ - p₁) * M₃ + 6 * (1 / 3 * M₄ - Var[id; μ₃] ^ 2) := by
  dsimp only
  set μ₃ := threeMassMeasure 1 p₁ p₂; set μ := p₂ - p₁; set m₂ := p₁ + p₂
  have hM3 : ∫ x, (x - μ) ^ 3 ∂μ₃ = μ - 3 * μ * m₂ + 2 * μ ^ 3 := by
    rw [integral_threeMassMeasure hp₁ hp₂ hp₃]; dsimp [μ, m₂]; ring
  have hM4 : ∫ x, (x - μ) ^ 4 ∂μ₃ = m₂ - 4 * μ ^ 2 + 6 * μ ^ 2 * m₂ - 3 * μ ^ 4 := by
    rw [integral_threeMassMeasure hp₁ hp₂ hp₃]; dsimp [μ, m₂]; ring
  have hV : Var[id; μ₃] = m₂ - μ ^ 2 := by
    rw [variance_threeMassMeasure_eq hp₁ hp₂ hp₃ HasLaw.id]; dsimp [μ, m₂]; ring
  have h1 : deriv (asymF p₁ p₂) = asymF1 p₁ p₂ :=
    funext fun t ↦ (hasDerivAt_asymF hp₁ hp₂ hp₃ t).deriv
  have h2 : iteratedDeriv 2 (asymF p₁ p₂) = asymF2 p₁ p₂ := by
    ext t
    rw [iteratedDeriv_succ', iteratedDeriv_one, h1, (hasDerivAt_asymF1 hp₁ hp₂ hp₃ t).deriv]
  have h3 : iteratedDeriv 3 (asymF p₁ p₂) = asymF3 p₁ p₂ := by
    ext t; rw [iteratedDeriv_succ, h2, (hasDerivAt_asymF2 hp₁ hp₂ hp₃ t).deriv]
  have hu0_0 : asymU0 p₁ p₂ 0 = 1 := asymU0_zero p₁ p₂
  have hu1_0 : asymU1 p₁ p₂ 0 = μ := by rw [asymU1_def]; simp [μ]; ring
  have hu2_0 : asymU2 p₁ p₂ 0 = m₂ := by rw [asymU2_def]; simp [m₂]
  have hu0' := hasDerivAt_asymU0 p₁ p₂ 0; have hu1' := hasDerivAt_asymU1 p₁ p₂ 0
  have hu2' := hasDerivAt_asymU2 p₁ p₂ 0; rw [asymU3_def] at hu2'
  have hu0_ne : asymU0 p₁ p₂ 0 ≠ 0 := by rw [hu0_0]; exact one_ne_zero
  have hd_log := (hu1'.const_mul 2).fun_mul (hu0'.log hu0_ne)
  have hd_q1 := (((hu1'.const_mul 6).fun_mul hu2').fun_div hu0' hu0_ne)
  have hd_q2 := ((hu1'.fun_pow 3).const_mul 2).fun_div (hu0'.fun_pow 2) (pow_ne_zero 2 hu0_ne)
  have hd3_0 : HasDerivAt (asymF3 p₁ p₂)
      (2 * m₂ - 4 * μ ^ 2 - 6 * m₂ ^ 2 + 12 * μ ^ 2 * m₂ - 4 * μ ^ 4) 0 := by
    convert (((((hu1'.fun_add ((hasDerivAt_id' 0).fun_mul hu2')).fun_add
      (hu2'.const_mul (3 * μ))).fun_add (((hasDerivAt_id' 0).const_mul μ).fun_mul hu1')).fun_sub
        hd_log).fun_sub hd_q1).fun_add hd_q2 using 1
    · rfl
    · rw [hu0_0, hu1_0, hu2_0, log_one]; norm_num; ring
  refine ⟨asymF_zero p₁ p₂, ?_, ?_, ?_, ?_⟩
  · rw [h1]; dsimp [asymF1]; rw [hu0_0, hu1_0, log_one]; ring
  · rw [h2]; dsimp [asymF2]; rw [hu0_0, hu1_0, hu2_0, log_one]; ring
  · rw [h3, hM3]; dsimp [asymF3]; rw [hu0_0, hu1_0, hu2_0, log_one]; ring
  · rw [iteratedDeriv_succ, h3, hd3_0.deriv, hM3, hM4, hV]; ring

private lemma pos_on_Ioc_of_iteratedDeriv_pos {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hk0 : iteratedDeriv k f 0 = 0)
    (hk1 : ∀ t ∈ Ioo 0 δ, 0 < iteratedDeriv (k + 1) f t) :
    ∀ t ∈ Ioc 0 δ, 0 < iteratedDeriv k f t := by
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 δ)
    (hf.continuous_iteratedDeriv k (by simp)).continuousOn
    fun t ht ↦ by rw [interior_Icc] at ht; rw [← iteratedDeriv_succ]; exact hk1 t ht
  exact fun t ht ↦ hk0 ▸ hmono ⟨le_rfl, hδ.le⟩ ⟨ht.1.le, ht.2⟩ ht.1

/-- Sufficient condition for a positive zero of `asymF p₁ p₂` via third and fourth central
moments `M₃` and `M₄` of `threeMassMeasure 1 p₁ p₂`. -/
theorem asymF_exists_pos_zero_of_moments {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp₁₂ : p₁ + p₂ < 1) :
    let μ₃ := threeMassMeasure 1 p₁ p₂
    let M₃ := ∫ x, (x - (p₂ - p₁)) ^ 3 ∂μ₃
    let M₄ := ∫ x, (x - (p₂ - p₁)) ^ 4 ∂μ₃
    (0 < M₃ ∨ (M₃ = 0 ∧ 0 < 1 / 3 * M₄ - Var[id; μ₃] ^ 2)) →
      ∃ lam > 0, asymF p₁ p₂ lam = 0 := by
  dsimp only; intro hcond
  have hc := contDiff_asymF hp₁.le hp₂.le hp₁₂.le
  obtain ⟨hf0, hf1, hf2, hf3, hf4⟩ := iteratedDeriv_asymF_zero hp₁.le hp₂.le hp₁₂.le
  have h_pos_3 : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, 0 < iteratedDeriv 3 (asymF p₁ p₂) t := by
    rcases hcond with hM3 | ⟨hM3, hM4⟩
    · obtain ⟨δ, hδ, hpos3⟩ := Metric.mem_nhds_iff.mp
        ((hc.continuous_iteratedDeriv 3 (by simp)).continuousAt.eventually
          (lt_mem_nhds (hf3 ▸ hM3)))
      exact ⟨δ, hδ, fun t ht ↦ hpos3 (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2)⟩
    · have h4pos : 0 < iteratedDeriv 4 (asymF p₁ p₂) 0 := by rw [hf4, hM3]; linarith
      obtain ⟨δ, hδ, hpos4⟩ := Metric.mem_nhds_iff.mp
        ((hc.continuous_iteratedDeriv 4 (by simp)).continuousAt.eventually (lt_mem_nhds h4pos))
      have h3_ioc := pos_on_Ioc_of_iteratedDeriv_pos hc 3 hδ (hf3.trans hM3) fun t ht ↦
        hpos4 (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2)
      exact ⟨δ, hδ, fun t ht ↦ h3_ioc t (Ioo_subset_Ioc_self ht)⟩
  obtain ⟨δ, hδ, h3⟩ := h_pos_3
  have h2 := pos_on_Ioc_of_iteratedDeriv_pos hc 2 hδ hf2 h3
  have h1 := pos_on_Ioc_of_iteratedDeriv_pos hc 1 hδ (by rw [iteratedDeriv_one]; exact hf1)
    fun t ht ↦ h2 t (Ioo_subset_Ioc_self ht)
  have h0 := pos_on_Ioc_of_iteratedDeriv_pos hc 0 hδ (by rw [iteratedDeriv_zero]; exact hf0)
    fun t ht ↦ h1 t (Ioo_subset_Ioc_self ht)
  have hFa : 0 < asymF p₁ p₂ (δ / 2) := by
    simpa [iteratedDeriv_zero] using h0 (δ / 2) ⟨by positivity, by linarith⟩
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_asymF_atTop hp₁ hp₂ hp₁₂).eventually (eventually_lt_atBot (0 : ℝ)))
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc'
    (by linarith [le_max_right R (δ / 2 + 1)])
    (continuous_asymF hp₁.le hp₂.le hp₁₂.le).continuousOn
    ⟨(hR _ (le_max_left R (δ / 2 + 1))).le, hFa.le⟩
  exact ⟨lam, lt_of_lt_of_le (by positivity) hlam_mem.1, hlam_eq⟩

/-- Symmetric specialization (`p₁ = p₂ = p`, `0 < p < 1/6`) of Regime 2: `asymF p p` is even,
admits a unique positive zero `λ_c > 0`, and `optimalVarianceProxy` is `a² * asymCritProxy`. -/
theorem theoRegime2_symmetric_case {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {a p : ℝ} (ha : 0 < a) (hp0 : 0 < p) (hp16 : p < 1 / 6)
    (hX : HasLaw X (threeMassMeasure a p p) P) :
    (∀ lam : ℝ, asymF p p (-lam) = asymF p p lam) ∧
      ∃ lam_c : ℝ, 0 < lam_c ∧ asymF p p lam_c = 0 ∧
        (∀ lam > 0, asymF p p lam = 0 → lam = lam_c) ∧
        Var[id; threeMassMeasure 1 p p] < asymCritProxy p p lam_c ∧
        optimalVarianceProxy X P = a ^ 2 * asymCritProxy p p lam_c := by
  have hp_mem : p ∈ Ioo 0 1 := ⟨hp0, by linarith⟩
  have hp12 : p + p < 1 := by linarith
  have hreg : 4 * Real.sqrt (p * p) < 1 - p - p := by rw [sqrt_mul_self hp0.le]; linarith
  have hevenF : ∀ lam : ℝ, asymF p p (-lam) = asymF p p lam := fun lam ↦ by
    rw [asymF_def, asymF_def, asymU0_def, asymU0_def, asymU1_def, asymU1_def]
    simp only [neg_neg, sub_self, mul_zero, add_zero]
    rw [show p * exp lam + p * exp (-lam) + (1 - p - p) =
      p * exp (-lam) + p * exp lam + (1 - p - p) by ring]; ring
  have hevenCrit : ∀ lam : ℝ, asymCritProxy p p (-lam) = asymCritProxy p p lam := fun lam ↦ by
    rw [asymCritProxy_def, asymCritProxy_def, asymU0_def, asymU0_def, asymU1_def, asymU1_def]
    simp only [neg_neg, sub_self, sub_zero]
    rw [show p * exp lam + p * exp (-lam) + (1 - p - p) =
      p * exp (-lam) + p * exp lam + (1 - p - p) by ring]; ring
  set μ₃ := threeMassMeasure 1 p p
  have hM3 : ∫ x, (x - (p - p)) ^ 3 ∂μ₃ = 0 := by
    rw [integral_threeMassMeasure hp0.le hp0.le hp12.le]; ring
  have hM4 : ∫ x, (x - (p - p)) ^ 4 ∂μ₃ = 2 * p := by
    rw [integral_threeMassMeasure hp0.le hp0.le hp12.le]; ring
  have hvar : Var[id; μ₃] = 2 * p := by
    rw [variance_threeMassMeasure_eq hp0.le hp0.le hp12.le HasLaw.id]; ring
  obtain ⟨lam_c, hlc, hFc⟩ := asymF_exists_pos_zero_of_moments hp0 hp0 hp12 (Or.inr ⟨hM3, by
    rw [hM4, hvar]; nlinarith⟩)
  obtain ⟨huniq, hpos_res, _, _⟩ := theoRegime2_repaired ha hp_mem hp_mem hp12 le_rfl hreg hX
  obtain ⟨hvar_lt, hopt⟩ := hpos_res lam_c hlc hFc
  have hneg_le : sSup (asymCritProxyNegSet p p) ≤ asymCritProxy p p lam_c := by
    by_cases hne : (asymCritProxyNegSet p p).Nonempty
    · refine csSup_le hne ?_
      rintro s ⟨lam, ⟨hlam_neg, hFlam, _⟩, rfl⟩
      have heq := huniq (-lam) (neg_pos.mpr hlam_neg) lam_c hlc ((hevenF lam).trans hFlam) hFc
      rw [show lam = -lam_c by linarith, hevenCrit]
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, Real.sSup_empty]
      exact (asymCritProxy_pos hp0 hp0 hp12.le hlc.ne').le
  refine ⟨hevenF, lam_c, hlc, hFc, fun lam hl hFl ↦ huniq lam hl lam_c hlc hFl hFc, hvar_lt, ?_⟩
  rw [hopt, max_eq_right (max_le hvar_lt.le hneg_le)]

end Papers.arxiv_2510_06132
