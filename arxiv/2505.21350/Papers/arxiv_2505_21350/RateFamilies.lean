module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Heidergott, Frank den Hollander, Ines
   Lindner, Azadeh Parvaneh, "Optimal Structure of Signal Networks for Efficient Information
   Aggregation", arXiv:2505.21350, https://arxiv.org/abs/2505.21350. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21350.KeyNodesLyapunov

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Rate-Function Families and Exact Constant-Rate Evaluations

Rate-function families and exact constant-rate evaluations for Section 4 of `arXiv:2505.21350`
(`Signal_network.tex`), building on `Papers.arxiv_2505_21350.KeyNodesLyapunov`:

1. **Five benchmark rate pairs (`\label{tab:merged}`, Section 4.1)**: constant
   (`constLam`/`constMu`), exponential-constant (`expConstLam`/`expConstMu`), constant-exponential
   (`constExpLam`/`constExpMu`), power-law-constant (`powerConstLam`/`powerConstMu`), and
   logarithmic (`logLam`/`logMu`), together with monotonicity, Lipschitz regularity on `[0, 1]`,
   positivity, and strict dominance `lam a < mu a` on `(0, 1]`.
2. **Aging dynamics rate pair (`\eqref{rate-aging}`, Section 4.2)**: `agingLam`/`agingMu`,
   Lipschitz regularity and positivity on `[0, 1]`, and failure of the dominance condition
   `∀ a ∈ Ioc 0 1, agingLam a < agingMu a`.
3. **Concrete `k = 1` counterexample and exact constant-rate closed forms**:
   - Concrete `k = 1` mass-conservation counterexample at `(constLam, constMu) = (9/20, 13/20)`
     (`not_sum_eq_one_of_unguarded_k_eq_one_ode_const`),
   - Closed-form mean-field activation fraction `â(t) = (λ/(λ+μ))(1 - e^{-(λ+μ)t})`
     (`activationFraction_const`),
   - Exact deterministic trigger time `meanFieldTriggerTime constLam constMu (2/5) =
     ENNReal.ofReal (Real.log 45 / (11/10))` (`meanFieldTriggerTime_const_two_fifths`),
   - Exact mean time-to-absorption integrals `∫_0^∞ (1 - p_k(t)) dt` for `k = 1` (`20/9`) and
     `k = 2` (`400/81`) at `(9/20, 13/20)`.

## Main declarations

* `Papers.arxiv_2505_21350.constLam`, `Papers.arxiv_2505_21350.constMu`,
  `Papers.arxiv_2505_21350.expConstLam`, `Papers.arxiv_2505_21350.expConstMu`,
  `Papers.arxiv_2505_21350.constExpLam`, `Papers.arxiv_2505_21350.constExpMu`,
  `Papers.arxiv_2505_21350.powerConstLam`, `Papers.arxiv_2505_21350.powerConstMu`,
  `Papers.arxiv_2505_21350.logLam`, `Papers.arxiv_2505_21350.logMu`,
  `Papers.arxiv_2505_21350.agingLam`, `Papers.arxiv_2505_21350.agingMu`.
* `Papers.arxiv_2505_21350.constLam_constMu_props`,
  `Papers.arxiv_2505_21350.expConstLam_expConstMu_props`,
  `Papers.arxiv_2505_21350.constExpLam_constExpMu_props`,
  `Papers.arxiv_2505_21350.powerConstLam_powerConstMu_props`,
  `Papers.arxiv_2505_21350.logLam_logMu_props`,
  `Papers.arxiv_2505_21350.agingLam_agingMu_props`.
* `Papers.arxiv_2505_21350.not_sum_eq_one_of_unguarded_k_eq_one_ode_const`,
  `Papers.arxiv_2505_21350.activationFraction_const`,
  `Papers.arxiv_2505_21350.meanFieldTriggerTime_const_two_fifths`,
  `Papers.arxiv_2505_21350.integral_one_sub_keyNodesAbsorbedProb_const_one`,
  `Papers.arxiv_2505_21350.integral_one_sub_keyNodesAbsorbedProb_const_two`.

## Source correspondence

`Signal_network.tex` (`arXiv:2505.21350`):
* Section 4.1: `constLam`/`constMu`, `expConstLam`/`expConstMu`,
  `constExpLam`/`constExpMu`, `powerConstLam`/`powerConstMu`, `logLam`/`logMu`.
* Section 4.2 (`\eqref{rate-aging}`): `agingLam`/`agingMu`.
* Exact constant-rate evaluations (`\label{tab:merged}`, column 1, `γ = 2/5`):
  `activationFraction_const`, `meanFieldTriggerTime_const_two_fifths`,
  `integral_one_sub_keyNodesAbsorbedProb_const_one`,
  `integral_one_sub_keyNodesAbsorbedProb_const_two`.

## Formalization Notes

* In Table 1 for constant rates `(9/20, 13/20)`, the exact absorbed
  `k = 1` expectation is `20/9 ≈ 2.222` (`integral_one_sub_keyNodesAbsorbedProb_const_one`) rather
  than the printed `1.37` (which stems from integrating the unguarded `k = 1` ODE up to the point
  where `p₁` crosses `1`), whereas `k = 2` matches `400/81 ≈ 4.938`
  (`integral_one_sub_keyNodesAbsorbedProb_const_two`).
-/

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2505_21350

section BenchmarkRates

/-- Constant activation rate `λ(a) = 9/20`. -/
noncomputable def constLam : ℝ → ℝ := fun _ ↦ 9 / 20
/-- Constant deactivation rate `μ(a) = 13/20`. -/
noncomputable def constMu : ℝ → ℝ := fun _ ↦ 13 / 20
/-- Exponential-constant activation rate `λ(a) = exp(-a)`. -/
noncomputable def expConstLam (a : ℝ) : ℝ := Real.exp (-a)
/-- Exponential-constant deactivation rate `μ(a) = 1`. -/
def expConstMu : ℝ → ℝ := fun _ ↦ 1
/-- Constant-exponential activation rate `λ(a) = 1`. -/
def constExpLam : ℝ → ℝ := fun _ ↦ 1
/-- Constant-exponential deactivation rate `μ(a) = exp(a)`. -/
noncomputable def constExpMu (a : ℝ) : ℝ := Real.exp a
/-- Power-constant activation rate `λ(a) = (a + 1)⁻¹`. -/
noncomputable def powerConstLam (a : ℝ) : ℝ := (a + 1)⁻¹
/-- Power-constant deactivation rate `μ(a) = 1`. -/
def powerConstMu : ℝ → ℝ := fun _ ↦ 1
/-- Logarithmic activation rate `λ(a) = (log (3 + a))⁻¹`. -/
noncomputable def logLam (a : ℝ) : ℝ := (Real.log (3 + a))⁻¹
/-- Logarithmic deactivation rate `μ(a) = log (3 + a)`. -/
noncomputable def logMu (a : ℝ) : ℝ := Real.log (3 + a)
/-- Aging-network activation rate `λ(a) = 0.00113 * exp(10.27 * a)`. -/
noncomputable def agingLam (a : ℝ) : ℝ := (113 / 100000 : ℝ) * Real.exp ((1027 / 100 : ℝ) * a)
/-- Aging-network deactivation rate `μ(a) = (0.00113 / 1.5) * exp(-6.5 * a)`. -/
noncomputable def agingMu (a : ℝ) : ℝ :=
  ((113 / 100000 : ℝ) / (3 / 2 : ℝ)) * Real.exp (-(13 / 2 : ℝ) * a)

/-- Evaluation formula for `constLam`. -/
@[simp, grind =] theorem constLam_apply (a : ℝ) : constLam a = 9 / 20 := rfl
/-- Evaluation formula for `constMu`. -/
@[simp, grind =] theorem constMu_apply (a : ℝ) : constMu a = 13 / 20 := rfl
/-- Evaluation formula for `expConstLam`. -/
@[simp, grind =] theorem expConstLam_apply (a : ℝ) : expConstLam a = Real.exp (-a) := rfl
/-- Evaluation formula for `expConstMu`. -/
@[simp, grind =] theorem expConstMu_apply (a : ℝ) : expConstMu a = 1 := rfl
/-- Evaluation formula for `constExpLam`. -/
@[simp, grind =] theorem constExpLam_apply (a : ℝ) : constExpLam a = 1 := rfl
/-- Evaluation formula for `constExpMu`. -/
@[simp, grind =] theorem constExpMu_apply (a : ℝ) : constExpMu a = Real.exp a := rfl
/-- Evaluation formula for `powerConstLam`. -/
@[simp, grind =] theorem powerConstLam_apply (a : ℝ) : powerConstLam a = (a + 1)⁻¹ := rfl
/-- Evaluation formula for `powerConstMu`. -/
@[simp, grind =] theorem powerConstMu_apply (a : ℝ) : powerConstMu a = 1 := rfl
/-- Evaluation formula for `logLam`. -/
@[simp, grind =] theorem logLam_apply (a : ℝ) : logLam a = (Real.log (3 + a))⁻¹ := rfl
/-- Evaluation formula for `logMu`. -/
@[simp, grind =] theorem logMu_apply (a : ℝ) : logMu a = Real.log (3 + a) := rfl
/-- Evaluation formula for `agingLam`. -/
@[simp, grind =] theorem agingLam_apply (a : ℝ) :
    agingLam a = (113 / 100000 : ℝ) * Real.exp ((1027 / 100 : ℝ) * a) := rfl
/-- Evaluation formula for `agingMu`. -/
@[simp, grind =] theorem agingMu_apply (a : ℝ) :
    agingMu a = ((113 / 100000 : ℝ) / (3 / 2 : ℝ)) * Real.exp (-(13 / 2 : ℝ) * a) := rfl

/-- Regularity, monotonicity, positivity, and strict dominance for `constLam`/`constMu`. -/
theorem constLam_constMu_props :
    LipschitzOnWith 0 constLam (Icc 0 1) ∧ LipschitzOnWith 0 constMu (Icc 0 1) ∧
    AntitoneOn constLam (Icc 0 1) ∧ MonotoneOn constMu (Icc 0 1) ∧
    (∀ a ∈ Icc 0 1, 0 < constLam a ∧ 0 < constMu a) ∧
    (∀ a ∈ Ioc 0 1, constLam a < constMu a) :=
  ⟨(LipschitzWith.const _).lipschitzOnWith, (LipschitzWith.const _).lipschitzOnWith,
    fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl,
    fun _ _ ↦ by norm_num [constLam, constMu], fun _ _ ↦ by norm_num [constLam, constMu]⟩

/-- Concrete `k = 1` counterexample specialized to the benchmark constant rates `(9/20, 13/20)`. -/
theorem not_sum_eq_one_of_unguarded_k_eq_one_ode_const :
    ¬ ∃ p₀ p₁ : ℝ → ℝ, p₀ 0 = 1 ∧ p₁ 0 = 0 ∧
      (∀ t ≥ 0, HasDerivAt p₀
        (p₁ t * constMu (activationFraction constLam constMu t) -
          p₀ t * constLam (activationFraction constLam constMu t)) t) ∧
      (∀ t ≥ 0, HasDerivAt p₁ (p₀ t * constLam (activationFraction constLam constMu t)) t) ∧
      (∀ t ≥ 0, p₀ t + p₁ t = 1) :=
  not_sum_eq_one_of_unguarded_k_eq_one_ode constLam_constMu_props.1 constLam_constMu_props.2.1
    (fun a ha ↦ ⟨(constLam_constMu_props.2.2.2.2.1 a ha).1.le,
      (constLam_constMu_props.2.2.2.2.1 a ha).2⟩) (by norm_num [constLam])

/-- Regularity, monotonicity, positivity, and strict dominance for `expConstLam`/`expConstMu`. -/
theorem expConstLam_expConstMu_props :
    LipschitzOnWith 1 expConstLam (Icc 0 1) ∧ LipschitzOnWith 0 expConstMu (Icc 0 1) ∧
    AntitoneOn expConstLam (Icc 0 1) ∧ MonotoneOn expConstMu (Icc 0 1) ∧
    (∀ a ∈ Icc 0 1, 0 < expConstLam a ∧ 0 < expConstMu a) ∧
    (∀ a ∈ Ioc 0 1, expConstLam a < expConstMu a) := by
  refine ⟨?_, (LipschitzWith.const _).lipschitzOnWith,
    fun _ _ _ _ hab ↦ Real.exp_le_exp.mpr (neg_le_neg hab), fun _ _ _ _ _ ↦ le_rfl,
    fun _ _ ↦ ⟨Real.exp_pos _, by norm_num [expConstMu]⟩,
    fun a ha ↦ Real.exp_lt_one_iff.mpr (by linarith [ha.1])⟩
  refine (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun a ↦ -Real.exp (-a)) (fun a _ ↦ ?_) fun a ha ↦ ?_
  · exact (((hasDerivAt_id' a).neg.exp).congr_deriv (by simp)).hasDerivWithinAt
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [ha.1])

/-- Regularity, monotonicity, positivity, and strict dominance for `constExpLam`/`constExpMu`. -/
theorem constExpLam_constExpMu_props :
    LipschitzOnWith 0 constExpLam (Icc 0 1) ∧ LipschitzOnWith 3 constExpMu (Icc 0 1) ∧
    AntitoneOn constExpLam (Icc 0 1) ∧ MonotoneOn constExpMu (Icc 0 1) ∧
    (∀ a ∈ Icc 0 1, 0 < constExpLam a ∧ 0 < constExpMu a) ∧
    (∀ a ∈ Ioc 0 1, constExpLam a < constExpMu a) := by
  refine ⟨(LipschitzWith.const _).lipschitzOnWith, ?_, fun _ _ _ _ _ ↦ le_rfl,
    fun _ _ _ _ hab ↦ Real.exp_le_exp.mpr hab,
    fun _ _ ↦ ⟨by norm_num [constExpLam], Real.exp_pos _⟩,
    fun a ha ↦ Real.one_lt_exp_iff.mpr ha.1⟩
  refine (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun a _ ↦ (Real.hasDerivAt_exp a).hasDerivWithinAt) fun a ha ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact ((Real.exp_le_exp.mpr ha.2).trans Real.exp_one_lt_d9.le).trans (by norm_num)

/-- Regularity, monotonicity, positivity, and dominance for `powerConstLam`/`powerConstMu`. -/
theorem powerConstLam_powerConstMu_props :
    LipschitzOnWith 1 powerConstLam (Icc 0 1) ∧ LipschitzOnWith 0 powerConstMu (Icc 0 1) ∧
    AntitoneOn powerConstLam (Icc 0 1) ∧ MonotoneOn powerConstMu (Icc 0 1) ∧
    (∀ a ∈ Icc 0 1, 0 < powerConstLam a ∧ 0 < powerConstMu a) ∧
    (∀ a ∈ Ioc 0 1, powerConstLam a < powerConstMu a) := by
  refine ⟨?_, (LipschitzWith.const _).lipschitzOnWith,
    fun a ha _ _ hab ↦ inv_anti₀ (by linarith [ha.1]) (by linarith),
    fun _ _ _ _ _ ↦ le_rfl,
    fun a ha ↦ ⟨inv_pos.mpr (by linarith [ha.1]), by norm_num [powerConstMu]⟩,
    fun a ha ↦ inv_lt_one_of_one_lt₀ (by linarith [ha.1])⟩
  refine (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun a ↦ -(1 : ℝ) / (a + 1) ^ 2) (fun a ha ↦ ?_) fun a ha ↦ ?_
  · exact (((hasDerivAt_id' a).add_const 1).inv (by linarith [ha.1] : a + 1 ≠ 0)).hasDerivWithinAt
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, neg_div, abs_neg, abs_div, abs_one,
      abs_of_pos (sq_pos_of_pos (by linarith [ha.1] : 0 < a + 1)), NNReal.coe_one,
      div_le_one (sq_pos_of_pos (by linarith [ha.1] : 0 < a + 1))]
    nlinarith [ha.1]

/-- Regularity, monotonicity, positivity, and strict dominance for `logLam`/`logMu`. -/
theorem logLam_logMu_props :
    LipschitzOnWith 1 logLam (Icc 0 1) ∧ LipschitzOnWith 1 logMu (Icc 0 1) ∧
    AntitoneOn logLam (Icc 0 1) ∧ MonotoneOn logMu (Icc 0 1) ∧
    (∀ a ∈ Icc 0 1, 0 < logLam a ∧ 0 < logMu a) ∧
    (∀ a ∈ Ioc 0 1, logLam a < logMu a) := by
  have hlog_gt1 : ∀ a ∈ Icc (0 : ℝ) 1, 1 < Real.log (3 + a) := fun a ha ↦ by
    rw [← Real.exp_lt_exp, Real.exp_log (by linarith [ha.1])]
    exact Real.exp_one_lt_d9.trans (by linarith [ha.1])
  refine ⟨?_, ?_,
    fun a ha _ _ hab ↦ inv_anti₀ (by linarith [hlog_gt1 a ha])
      (Real.log_le_log (by linarith [ha.1]) (by linarith)),
    fun a ha _ _ hab ↦ Real.log_le_log (by linarith [ha.1]) (by linarith),
    fun a ha ↦ ⟨inv_pos.mpr (by linarith [hlog_gt1 a ha]),
      by rw [logMu_apply]; linarith [hlog_gt1 a ha]⟩,
    fun a ha ↦ ?_⟩
  · refine (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun a ↦ -(1 / (3 + a)) / (Real.log (3 + a)) ^ 2) (fun a ha ↦ ?_) fun a ha ↦ ?_
    · have hd := ((hasDerivAt_id' a).const_add 3).log (by linarith [ha.1])
      exact (hd.inv (by linarith [hlog_gt1 a ha])).hasDerivWithinAt
    · have h3a : (0 : ℝ) < 3 + a := by linarith [ha.1]
      have hlog_pos : 0 < Real.log (3 + a) := by linarith [hlog_gt1 a ha]
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, neg_div, abs_neg, abs_div,
        abs_of_pos (div_pos one_pos h3a), abs_of_pos (sq_pos_of_pos hlog_pos), NNReal.coe_one,
        div_le_one (sq_pos_of_pos hlog_pos)]
      have h1 : 1 / (3 + a) ≤ 1 := by rw [div_le_one h3a]; linarith [ha.1]
      have h2 : 1 ≤ Real.log (3 + a) ^ 2 := by nlinarith [hlog_gt1 a ha]
      exact h1.trans h2
  · refine (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun a ↦ 1 / (3 + a)) (fun a ha ↦ ?_) fun a ha ↦ ?_
    · exact (((hasDerivAt_id' a).const_add 3).log (by linarith [ha.1])).hasDerivWithinAt
    · have h3a : (0 : ℝ) < 3 + a := by linarith [ha.1]
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (div_pos one_pos h3a),
        NNReal.coe_one, div_le_one h3a]; linarith [ha.1]
  · have hgt : 1 < Real.log (3 + a) := hlog_gt1 a (Ioc_subset_Icc_self ha)
    exact (inv_lt_one_of_one_lt₀ hgt).trans hgt

/-- Regularity, positivity, and failure of `∀ a ∈ Ioc 0 1, agingLam a < agingMu a`. -/
theorem agingLam_agingMu_props :
    (∃ L_lam L_mu : ℝ≥0, LipschitzOnWith L_lam agingLam (Icc 0 1) ∧
      LipschitzOnWith L_mu agingMu (Icc 0 1)) ∧
    (∀ a ∈ Icc 0 1, 0 < agingLam a ∧ 0 < agingMu a) ∧
    ¬ (∀ a ∈ Ioc 0 1, agingLam a < agingMu a) := by
  refine ⟨⟨Real.toNNReal ((113 / 100000 : ℝ) * (1027 / 100 : ℝ) * Real.exp (1027 / 100)),
      Real.toNNReal ((113 / 100000 : ℝ) / (3 / 2 : ℝ) * (13 / 2 : ℝ)), ?_, ?_⟩,
    fun a _ ↦ ⟨mul_pos (by norm_num) (Real.exp_pos _), mul_pos (by norm_num) (Real.exp_pos _)⟩, ?_⟩
  · refine (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun a _ ↦ (((hasDerivAt_id' a).const_mul (1027 / 100 : ℝ)).exp.const_mul
        (113 / 100000 : ℝ)).hasDerivWithinAt) fun a ha ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal _ (by positivity), abs_of_pos (by positivity)]
    have hexp : Real.exp ((1027 / 100 : ℝ) * a) ≤ Real.exp (1027 / 100) :=
      Real.exp_le_exp.mpr (by nlinarith [ha.2])
    nlinarith [show (0 : ℝ) < 113 / 100000 * (1027 / 100) by norm_num]
  · refine (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun a _ ↦ (((hasDerivAt_id' a).const_mul (-(13 / 2 : ℝ))).exp.const_mul
        ((113 / 100000 : ℝ) / (3 / 2 : ℝ))).hasDerivWithinAt) fun a ha ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)]
    have hexp : Real.exp (-(13 / 2 : ℝ) * a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ha.1])
    have hneg : ((113 / 100000 : ℝ) / (3 / 2 : ℝ)) *
        (Real.exp (-(13 / 2 : ℝ) * a) * (-(13 / 2 : ℝ) * 1)) < 0 := by
      have : 0 < Real.exp (-(13 / 2 : ℝ) * a) := Real.exp_pos _; nlinarith
    rw [abs_of_neg hneg]; nlinarith
  · intro h
    have h1 := h 1 ⟨by norm_num, le_rfl⟩
    have hlam1 : 1 < agingLam 1 := by
      rw [agingLam_apply, mul_one]
      have h8 : (2000 : ℝ) < Real.exp 8 := by
        have he := Real.exp_one_gt_d9
        calc (2000 : ℝ) < (2.7 : ℝ) ^ 8 := by norm_num
          _ < (Real.exp 1) ^ 8 := by gcongr; linarith
          _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
      linarith [lt_of_lt_of_le h8 (Real.exp_le_exp.mpr (by norm_num : (8 : ℝ) ≤ 1027 / 100))]
    have hmu1 : agingMu 1 < 1 := by
      rw [agingMu_apply, mul_one]
      have hexp : Real.exp (-(13 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      nlinarith
    linarith

/-- Explicit closed-form solution for constant rates `(λ, μ)` with `λ, μ ≥ 0` and `0 < λ + μ`:
`activationFraction (fun _ ↦ lam) (fun _ ↦ mu) t =
(lam / (lam + mu)) * (1 - exp (-(lam + mu) * t))`. -/
theorem activationFraction_const {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hsum : 0 < lam + mu) {t : ℝ} (ht : 0 ≤ t) :
    activationFraction (fun _ ↦ lam) (fun _ ↦ mu) t =
      (lam / (lam + mu)) * (1 - Real.exp (-(lam + mu) * t)) := by
  let u : ℝ → ℝ := fun s ↦ (lam / (lam + mu)) * (1 - Real.exp (-(lam + mu) * s))
  symm
  refine eq_activationFraction_of_hasDerivAt (u := u) (LipschitzWith.const lam).lipschitzOnWith
    (LipschitzWith.const mu).lipschitzOnWith (fun _ _ ↦ ⟨hlam, hmu⟩)
    (by dsimp only [u]; rw [mul_zero, Real.exp_zero, sub_self, mul_zero]) ?_ ?_ ht
  · intro s hs
    have hexp1 : Real.exp (-(lam + mu) * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs)
    have hle1 : lam / (lam + mu) ≤ 1 := (div_le_one hsum).mpr (by linarith)
    exact ⟨mul_nonneg (div_nonneg hlam hsum.le) (by linarith),
      by dsimp only [u]; nlinarith [div_nonneg hlam hsum.le, Real.exp_pos (-(lam + mu) * s)]⟩
  · intro s _
    have hderiv_exp : HasDerivAt (fun r ↦ Real.exp (-(lam + mu) * r))
        (-(lam + mu) * Real.exp (-(lam + mu) * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-(lam + mu))).exp
    refine (((hasDerivAt_const s (1 : ℝ)).sub hderiv_exp).const_mul (lam / (lam + mu))).congr_deriv
      ?_
    dsimp only [u, meanFieldDrift_apply]; field_simp [hsum.ne']; ring

/-- Exact deterministic trigger time for `(constLam, constMu) = (9/20, 13/20)` at threshold
`γ = 2/5`: `meanFieldTriggerTime constLam constMu (2/5) = ENNReal.ofReal (Real.log 45 / (11/10))`.
-/
theorem meanFieldTriggerTime_const_two_fifths :
    meanFieldTriggerTime constLam constMu (2 / 5) =
      ENNReal.ofReal (Real.log 45 / (11 / 10)) := by
  let τ : ℝ := Real.log 45 / (11 / 10)
  have hτ_pos : 0 < τ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have ha_eq : ∀ t ≥ 0, activationFraction constLam constMu t =
      (9 / 22 : ℝ) * (1 - Real.exp (-(11 / 10 : ℝ) * t)) := fun t ht ↦ by
    have h := activationFraction_const (lam := 9 / 20) (mu := 13 / 20)
      (by norm_num) (by norm_num) (by norm_num) ht
    have hfn : activationFraction constLam constMu t =
        activationFraction (fun _ ↦ 9 / 20) (fun _ ↦ 13 / 20) t := rfl
    rw [hfn, h]
    norm_num
  have hτ_val : activationFraction constLam constMu τ = 2 / 5 := by
    rw [ha_eq τ hτ_pos.le, show -(11 / 10 : ℝ) * τ = -Real.log 45 by dsimp [τ]; field_simp,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine le_antisymm ?_ ?_
  · let τ₀ : ℝ≥0 := ⟨τ, hτ_pos.le⟩
    have hmem : (2 / 5 : ℝ) ≤ activationFraction constLam constMu (τ₀ : ℝ) := by
      change (2 / 5 : ℝ) ≤ activationFraction constLam constMu τ; exact hτ_val.ge
    calc meanFieldTriggerTime constLam constMu (2 / 5)
      _ ≤ (τ₀ : ℝ≥0∞) := iInf_le (fun s : {s : ℝ≥0 | (2 / 5 : ℝ) ≤
            activationFraction constLam constMu (s : ℝ)} ↦ (s.1 : ℝ≥0∞)) ⟨τ₀, hmem⟩
      _ = ENNReal.ofReal τ := ENNReal.ofReal_coe_nnreal.symm
  · rw [meanFieldTriggerTime_def, le_iInf_iff]
    intro t
    have ht_ge : (2 / 5 : ℝ) ≤ activationFraction constLam constMu (t.1 : ℝ) := t.2
    rw [ha_eq (t.1 : ℝ) t.1.2] at ht_ge
    have hexp_le : Real.exp (-(11 / 10 : ℝ) * (t.1 : ℝ)) ≤ 1 / 45 := by linarith
    have hlog : -(11 / 10 : ℝ) * (t.1 : ℝ) ≤ -Real.log 45 := by
      rw [← Real.exp_le_exp, Real.exp_neg, Real.exp_log (by norm_num)]
      simpa [one_div] using hexp_le
    calc ENNReal.ofReal τ ≤ ENNReal.ofReal (t.1 : ℝ) :=
          ENNReal.ofReal_le_ofReal (by dsimp [τ]; linarith)
      _ = (t.1 : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- Exact closed-form expected time to absorption at `k = 1` for
`(constLam, constMu) = (9/20, 13/20)`: `∫_{0}^{∞} (1 - p₁(t)) dt = 20 / 9`. -/
theorem integral_one_sub_keyNodesAbsorbedProb_const_one :
    ∫ t in Ioi (0 : ℝ), (1 - keyNodesAbsorbedProb 1 constLam constMu t (Fin.last 1)) = 20 / 9 := by
  let p : ℝ → Fin 2 → ℝ := fun t j ↦ match j with
    | 0 => Real.exp (-(9 / 20 : ℝ) * t)
    | 1 => 1 - Real.exp (-(9 / 20 : ℝ) * t)
  have hp_eq : ∀ t ≥ 0, ∀ j : Fin 2, p t j = keyNodesAbsorbedProb 1 constLam constMu t j := by
    intro t ht
    refine eqOn_keyNodesAbsorbedProb_of_hasDerivAt constLam_constMu_props.1
      constLam_constMu_props.2.1 (fun a ha ↦
        ⟨(constLam_constMu_props.2.2.2.2.1 a ha).1.le,
         (constLam_constMu_props.2.2.2.2.1 a ha).2.le⟩) ht ?_ (by simp [p]) ?_ ?_ t ⟨ht, le_rfl⟩
    · intro j; fin_cases j
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      · exact (continuous_const.sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    · intro j hj; fin_cases j
      · exact absurd rfl hj
      · simp [p]
    · intro s hs j
      have hmax : max s 0 = s := max_eq_left hs.1.le
      have hexp : HasDerivAt (fun r ↦ Real.exp (-(9 / 20 : ℝ) * r))
          (-(9 / 20 : ℝ) * Real.exp (-(9 / 20 : ℝ) * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-(9 / 20 : ℝ))).exp
      fin_cases j
      · refine hexp.congr_deriv ?_
        rw [Fin.sum_univ_one]; simp [p, absorbedKeyNodesGen_def, constLam, hmax]; ring
      · refine ((hasDerivAt_const s (1 : ℝ)).sub hexp).congr_deriv ?_
        rw [Fin.sum_univ_one]; simp [p, absorbedKeyNodesGen_def, constLam, hmax]; ring
  have hcongr : EqOn (fun t ↦ 1 - keyNodesAbsorbedProb 1 constLam constMu t (Fin.last 1))
      (fun t ↦ Real.exp (-(9 / 20 : ℝ) * t)) (Ioi 0) := fun t ht ↦ by
    have he := hp_eq t ht.le (Fin.last 1)
    change 1 - keyNodesAbsorbedProb 1 constLam constMu t (Fin.last 1) =
      Real.exp (-(9 / 20 : ℝ) * t)
    rw [← he, show Fin.last 1 = (1 : Fin 2) from rfl]; dsimp only [p]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun r ↦ -(20 / 9 : ℝ) * Real.exp (-(9 / 20 : ℝ) * r))
        (Real.exp (-(9 / 20 : ℝ) * x)) x := fun x _ ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-(9 / 20 : ℝ) * r))
        (-(9 / 20 : ℝ) * Real.exp (-(9 / 20 : ℝ) * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (-(9 / 20 : ℝ))).exp
    exact (hexp.const_mul (-(20 / 9 : ℝ))).congr_deriv (by ring)
  have htend : Tendsto (fun r ↦ -(20 / 9 : ℝ) * Real.exp (-(9 / 20 : ℝ) * r)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun r ↦ -(20 / 9 : ℝ) * Real.exp (-(9 / 20 : ℝ) * r)) atTop
        (𝓝 (-(20 / 9 : ℝ) * 0)) :=
      tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (by norm_num : -(9 / 20 : ℝ) < 0)))
    simpa only [mul_zero] using hmul
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrableOn_exp_mul_Ioi (by norm_num : -(9 / 20 : ℝ) < 0) 0) htend]
  norm_num

/-- Exact closed-form expected time to absorption at `k = 2` for
`(constLam, constMu) = (9/20, 13/20)`: `∫_{0}^{∞} (1 - p₂(t)) dt = 400 / 81`. -/
theorem integral_one_sub_keyNodesAbsorbedProb_const_two :
    ∫ t in Ioi (0 : ℝ), (1 - keyNodesAbsorbedProb 2 constLam constMu t (Fin.last 2)) =
      400 / 81 := by
  have hnonneg : ∀ a ∈ Icc (0 : ℝ) 1, 0 ≤ constLam a ∧ 0 ≤ constMu a := fun _ _ ↦ by
    norm_num [constLam, constMu]
  have hlam_pos : ∀ a ∈ Icc (0 : ℝ) 1, 0 < constLam a := fun _ _ ↦ by norm_num [constLam]
  have hmu_nn : ∀ a ∈ Icc (0 : ℝ) 1, 0 ≤ constMu a := fun _ _ ↦ by norm_num [constMu]
  let F : ℝ → ℝ := fun s ↦ -((400 / 81 : ℝ) * keyNodesAbsorbedProb 2 constLam constMu s 0 +
    (310 / 81 : ℝ) * keyNodesAbsorbedProb 2 constLam constMu s 1)
  have hF_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt F
      (1 - keyNodesAbsorbedProb 2 constLam constMu x (Fin.last 2)) (Ici 0) x := by
    intro x hx
    have h0 := (hasDerivWithinAt_keyNodesAbsorbedProb_zero_of_two_le (k := 2) le_rfl
      constLam_constMu_props.1 constLam_constMu_props.2.1 hnonneg hx).const_mul (400 / 81 : ℝ)
    have h1 := (hasDerivWithinAt_keyNodesAbsorbedProb_pred_last (k := 2) (by omega)
      constLam_constMu_props.1 constLam_constMu_props.2.1 hnonneg hx).const_mul (310 / 81 : ℝ)
    refine (h0.add h1).neg.congr_deriv ?_
    have htot := sum_keyNodesAbsorbedProb_eq_one (k := 2) constLam_constMu_props.1
      constLam_constMu_props.2.1 hnonneg hx
    rw [Fin.sum_univ_three] at htot
    simp only [constLam_apply, constMu_apply, Nat.cast_ofNat, Nat.reduceSub, Nat.cast_one]
    have hfin0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
    have hfin1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
    have hfin2 : Fin.last 2 = 2 := rfl
    rw [hfin0, hfin1, hfin2]
    linarith
  have hF_int : IntegrableOn (fun t ↦ 1 - keyNodesAbsorbedProb 2 constLam constMu t (Fin.last 2))
      (Ioi 0) :=
    integrableOn_one_sub_keyNodesAbsorbedProb_last (by omega) constLam_constMu_props.1
      constLam_constMu_props.2.1 hlam_pos hmu_nn
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 := by
    have h0c := (hasDerivWithinAt_keyNodesAbsorbedProb_zero_of_two_le (k := 2) le_rfl
      constLam_constMu_props.1 constLam_constMu_props.2.1 hnonneg le_rfl).continuousWithinAt
    have h1c := (hasDerivWithinAt_keyNodesAbsorbedProb_pred_last (k := 2) (by omega)
      constLam_constMu_props.1 constLam_constMu_props.2.1 hnonneg le_rfl).continuousWithinAt
    exact ((h0c.const_mul (400 / 81 : ℝ)).add (h1c.const_mul (310 / 81 : ℝ))).neg
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have hsurv_tend : Tendsto (fun s ↦ 1 - keyNodesAbsorbedProb 2 constLam constMu s (Fin.last 2))
        atTop (𝓝 0) := by
      have htend := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_keyNodesAbsorbedProb_last_atTop (k := 2) (by decide) constLam_constMu_props.1
          constLam_constMu_props.2.1 hlam_pos hmu_nn)
      simpa only [sub_self] using htend
    have hcoord (j : Fin 3) (hj : j ≠ Fin.last 2) :
        Tendsto (fun s ↦ keyNodesAbsorbedProb 2 constLam constMu s j) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsurv_tend
        (eventually_ge_atTop 0 |>.mono fun s hs ↦
          (keyNodesAbsorbedProb_mem_Icc constLam_constMu_props.1 constLam_constMu_props.2.1
            hnonneg hs j).1)
        (eventually_ge_atTop 0 |>.mono fun s hs ↦ by
          have htot := sum_keyNodesAbsorbedProb_eq_one (k := 2) constLam_constMu_props.1
            constLam_constMu_props.2.1 hnonneg hs
          have hmem : j ∈ Finset.univ.erase (Fin.last 2) :=
            Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
          have hle := Finset.single_le_sum
            (fun i _ ↦ (keyNodesAbsorbedProb_mem_Icc constLam_constMu_props.1
              constLam_constMu_props.2.1 hnonneg hs i).1) hmem
          have hs' := Finset.add_sum_erase Finset.univ
            (fun i ↦ keyNodesAbsorbedProb 2 constLam constMu s i) (Finset.mem_univ (Fin.last 2))
          linarith)
    simpa [F] using (((hcoord 0 (by decide)).const_mul (400 / 81 : ℝ)).add
      ((hcoord 1 (by decide)).const_mul (310 / 81 : ℝ))).neg
  have hftc_ioi := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont
    (fun x hx ↦ (hF_deriv x (mem_Ioi.mp hx).le).hasDerivAt (Ici_mem_nhds hx)) hF_int hF_tend
  rw [hftc_ioi]
  simp [F]

end BenchmarkRates

end Papers.arxiv_2505_21350
