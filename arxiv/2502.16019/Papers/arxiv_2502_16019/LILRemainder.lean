module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter M. Koolen, Muriel Felipe
   Pérez-Ortiz, Tyron Lardy, "A Generalisation of Ville's Inequality to Monotonic Lower Bounds
   and Thresholds", arXiv:2502.16019, https://arxiv.org/abs/2502.16019. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2502_16019.GaussianRewrite
public import Papers.arxiv_2502_16019.LILThreshold
public import Papers.arxiv_2502_16019.PotentialInversion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Explicit Finite-Time LIL Remainders and Asymptotics

This module defines the calibrated parameter `lilCalibratedDelta`, the implicit LIL threshold
`lilTau`, and the exact and printed explicit LIL remainders `explicit_lil_remainder` and
`explicit_lil_printed_remainder` from Lemma `\label{lem:explicit_lil}` of Koolen, Pérez-Ortiz,
and Lardy (`arXiv:2502.16019v1`), establishing monotonicity, upper bounds, asymptotic
equivalences, and the counterexample to monotonicity of the printed `2√2` remainder.

## Main declarations

* `Papers.arxiv_2502_16019.lilCalibratedDelta` and
  `Papers.arxiv_2502_16019.lilTau`.
* `Papers.arxiv_2502_16019.explicit_lil_remainder` and
  `Papers.arxiv_2502_16019.explicit_lil_printed_remainder`.
* `Papers.arxiv_2502_16019.explicit_lil_remainder_le_inv_sqrt_two`,
  `Papers.arxiv_2502_16019.strictMono_explicit_lil_remainder`,
  `Papers.arxiv_2502_16019.not_monotone_explicit_lil_printed_remainder`,
  `Papers.arxiv_2502_16019.isEquivalent_explicit_lil_remainder_sub_atTop`, and
  `Papers.arxiv_2502_16019.isEquivalent_explicit_lil_remainder_atTop`.
-/

@[expose] public section

noncomputable section

open Filter Set Real Asymptotics
open scoped Topology

namespace Papers.arxiv_2502_16019

/-! ### Calibrated parameters and LIL threshold expressions -/

/-- Calibrated parameter `δ' = -ln(1 - δ)`. -/
def lilCalibratedDelta (δ : ℝ) : ℝ := -Real.log (1 - δ)

/-- Defining formula for `lilCalibratedDelta`. -/
theorem lilCalibratedDelta_def (δ : ℝ) : lilCalibratedDelta δ = -Real.log (1 - δ) := rfl

/-- For `0 < δ ≤ 3/5`, `0 < lilCalibratedDelta δ`. -/
theorem lilCalibratedDelta_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    0 < lilCalibratedDelta δ := by
  rw [lilCalibratedDelta_def, neg_pos]
  exact Real.log_neg (by linarith) (by linarith)

/-- For `δ ≤ 3/5`, `lilCalibratedDelta δ < 1`. -/
theorem lilCalibratedDelta_lt_one {δ : ℝ} (hδ₁ : δ ≤ 3 / 5) :
    lilCalibratedDelta δ < 1 := by
  rw [lilCalibratedDelta_def, neg_lt]
  have h1 : Real.exp (-1 : ℝ) < 2 / 5 := by
    have hlt := Real.exp_one_gt_d9
    have hinv : Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    rw [hinv]
    have h2 : (5 / 2 : ℝ) < Real.exp 1 := by linarith
    calc (Real.exp 1)⁻¹ < (5 / 2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h2
      _ = 2 / 5 := by norm_num
  have h2 : Real.exp (-1 : ℝ) < 1 - δ := by linarith
  simpa using Real.log_lt_log (Real.exp_pos (-1)) h2

/-- For `δ ≤ 1 - exp (-1)`, `lilCalibratedDelta δ ≤ 1`. -/
theorem lilCalibratedDelta_le_one {δ : ℝ} (hδ₁ : δ ≤ 1 - Real.exp (-1)) :
    lilCalibratedDelta δ ≤ 1 := by
  rw [lilCalibratedDelta_def, neg_le]
  have hpos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos (-1)
  have hle : Real.exp (-1 : ℝ) ≤ 1 - δ := by linarith
  simpa using Real.log_le_log hpos hle

/-- Exponential identity `1 - exp (-lilCalibratedDelta δ) = δ` for `δ < 1`. -/
theorem one_sub_exp_neg_lilCalibratedDelta {δ : ℝ} (hδ : δ < 1) :
    1 - Real.exp (-lilCalibratedDelta δ) = δ := by
  rw [lilCalibratedDelta_def, neg_neg, Real.exp_log (sub_pos.mpr hδ)]
  ring

/-- The right-hand side `τ_δ(n) = (ln(n + 1) / √(2π) + e) / δ' * ln(ln(n + 1) / √(2π) + e) ^ 2`
of the implicit LIL bound. -/
def lilTau (δ : ℝ) (n : ℕ) : ℝ :=
  (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) + Real.exp 1) / lilCalibratedDelta δ *
    Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) + Real.exp 1) ^ 2

/-- Defining formula for `lilTau`. -/
theorem lilTau_def (δ : ℝ) (n : ℕ) :
    lilTau δ n =
      (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) + Real.exp 1) / lilCalibratedDelta δ *
        Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) + Real.exp 1) ^ 2 := rfl

/-- `lilTau δ n` coincides with `lilUpperAux (lilCalibratedDelta δ) (lilFloor n)`. -/
theorem lilTau_eq_lilUpperAux (δ : ℝ) (n : ℕ) :
    lilTau δ n = lilUpperAux (lilCalibratedDelta δ) (lilFloor n) := by
  rw [lilTau_def, lilUpperAux_lilFloor_eq]

/-- `lilTau δ n` is strictly positive for `0 < δ ≤ 3/5`. -/
theorem lilTau_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) (n : ℕ) : 0 < lilTau δ n := by
  rw [lilTau_eq_lilUpperAux]
  exact lilUpperAux_pos (lilCalibratedDelta_pos hδ₀ hδ₁) (lilFloor_nonneg (Nat.cast_nonneg n))

/-- Algebraic identity equating the printed inside-log expression
`1 + (ln(n + 1) / √π + e √2) / δ' * ln^2(...)` with `1 + √2 * lilTau δ n`. -/
theorem one_add_sqrt_two_mul_lilTau (δ : ℝ) (n : ℕ) :
    1 + Real.sqrt 2 * lilTau δ n =
      1 + (Real.log ((n : ℝ) + 1) / Real.sqrt Real.pi + Real.exp 1 * Real.sqrt 2) /
          lilCalibratedDelta δ *
        Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) + Real.exp 1) ^ 2 := by
  rw [lilTau_def]
  have hpi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul two_pos.le Real.pi
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hpi]
  field_simp [hs2, hspi]

/-- Strict monotonicity of `n ↦ lilTau δ n` for `0 < δ ≤ 3/5`. -/
theorem strictMono_lilTau {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    StrictMono (lilTau δ) := by
  have hd_pos : 0 < lilCalibratedDelta δ := lilCalibratedDelta_pos hδ₀ hδ₁
  have hu_mono : StrictMonoOn (lilUpperAux (lilCalibratedDelta δ)) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro x hx
      exact (hasDerivAt_lilUpperAux _
        (by linarith [Real.exp_pos 1, hx.out])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_lilUpperAux _ (by linarith [Real.exp_pos 1, hx.out])).deriv]
      have hlog : 1 ≤ Real.log (Real.exp 1 + x) :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (by linarith [hx.out]))
      positivity
  intro m n hmn
  rw [lilTau_eq_lilUpperAux, lilTau_eq_lilUpperAux]
  exact hu_mono (lilFloor_nonneg (Nat.cast_nonneg m)) (lilFloor_nonneg (Nat.cast_nonneg n))
    (strictMonoOn_lilFloor_Ici (Nat.cast_nonneg m) (Nat.cast_nonneg n) (Nat.cast_lt.mpr hmn))

/-- `lilTau δ n → +∞` as `n → +∞` for `0 < δ ≤ 3/5`. -/
theorem tendsto_lilTau_atTop {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    Tendsto (lilTau δ) atTop atTop := by
  have hd_pos : 0 < lilCalibratedDelta δ := lilCalibratedDelta_pos hδ₀ hδ₁
  have heq : lilTau δ = fun n : ℕ ↦ lilUpperAux (lilCalibratedDelta δ) (lilFloor n) :=
    funext (lilTau_eq_lilUpperAux δ)
  rw [heq]
  have hfl : Tendsto (fun n : ℕ ↦ lilFloor n) atTop atTop :=
    tendsto_lilFloor_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (Real.exp 1 + lilFloor n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop hfl)
  have hlog2 : Tendsto (fun n : ℕ ↦ Real.log (Real.exp 1 + lilFloor n) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog
  have hprod : Tendsto
      (fun n : ℕ ↦ (Real.exp 1 + lilFloor n) * Real.log (Real.exp 1 + lilFloor n) ^ 2)
      atTop atTop :=
    (tendsto_const_nhds.add_atTop hfl).atTop_mul_atTop₀ hlog2
  simpa [lilUpperAux_def] using hprod.atTop_div_const hd_pos


/-! ### Explicit finite-time LIL remainders and asymptotic behavior -/

/-- Exact remainder `R(n) = invertRemainder (lilTau δ n)` for the explicit finite-time LIL. -/
def explicit_lil_remainder (δ : ℝ) (n : ℕ) : ℝ :=
  invertRemainder (lilTau δ n)

/-- Defining formula for `explicit_lil_remainder`. -/
theorem explicit_lil_remainder_def (δ : ℝ) (n : ℕ) :
    explicit_lil_remainder δ n = invertRemainder (lilTau δ n) := rfl

/-- Printed remainder `printedInvertRemainder (lilTau δ n)` from Lemma `\label{lem:explicit_lil}`
(carrying `2√2` in place of `1/√2`). -/
def explicit_lil_printed_remainder (δ : ℝ) (n : ℕ) : ℝ :=
  printedInvertRemainder (lilTau δ n)

/-- Defining formula for `explicit_lil_printed_remainder`. -/
theorem explicit_lil_printed_remainder_def (δ : ℝ) (n : ℕ) :
    explicit_lil_printed_remainder δ n = printedInvertRemainder (lilTau δ n) := rfl

/-- `0 < explicit_lil_remainder δ n` for `0 < δ ≤ 3/5`. -/
theorem explicit_lil_remainder_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) (n : ℕ) :
    0 < explicit_lil_remainder δ n :=
  invertRemainder_pos (lilTau_pos hδ₀ hδ₁ n)

/-- `explicit_lil_remainder δ n < 1 / √2` for `0 < δ ≤ 3/5`. -/
theorem explicit_lil_remainder_lt_inv_sqrt_two {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) (n : ℕ) :
    explicit_lil_remainder δ n < 1 / Real.sqrt 2 :=
  invertRemainder_lt_inv_sqrt_two (lilTau_pos hδ₀ hδ₁ n)

/-- `explicit_lil_remainder δ n ≤ 1 / √2` for `0 < δ ≤ 3/5`. -/
theorem explicit_lil_remainder_le_inv_sqrt_two {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) (n : ℕ) :
    explicit_lil_remainder δ n ≤ 1 / Real.sqrt 2 :=
  (explicit_lil_remainder_lt_inv_sqrt_two hδ₀ hδ₁ n).le

/-- `explicit_lil_remainder δ` is strictly increasing in `n` for `0 < δ ≤ 3/5`. -/
theorem strictMono_explicit_lil_remainder {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    StrictMono (explicit_lil_remainder δ) := fun _ _ hmn ↦
  strictMonoOn_invertRemainder_Ioi (lilTau_pos hδ₀ hδ₁ _) (lilTau_pos hδ₀ hδ₁ _)
    (strictMono_lilTau hδ₀ hδ₁ hmn)

/-- `explicit_lil_remainder δ n < explicit_lil_printed_remainder δ n` for `0 < δ ≤ 3/5`. -/
theorem explicit_lil_remainder_lt_printed {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) (n : ℕ) :
    explicit_lil_remainder δ n < explicit_lil_printed_remainder δ n :=
  invertRemainder_lt_printedInvertRemainder (lilTau_pos hδ₀ hδ₁ n)

/-- `explicit_lil_printed_remainder δ n < 1 / √2` for `0 < δ ≤ 3/5`. -/
theorem explicit_lil_printed_remainder_lt_inv_sqrt_two {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5)
    (n : ℕ) : explicit_lil_printed_remainder δ n < 1 / Real.sqrt 2 :=
  printedInvertRemainder_lt_inv_sqrt_two (lilTau_pos hδ₀ hδ₁ n)

private lemma tendsto_log_lilTau_div_log_log_atTop {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    Tendsto (fun n : ℕ ↦ Real.log (lilTau δ n) / Real.log (Real.log n)) atTop (𝓝 1) := by
  have hd_pos : 0 < lilCalibratedDelta δ := lilCalibratedDelta_pos hδ₀ hδ₁
  let f : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) + Real.exp 1
  have hf_atTop : Tendsto f atTop atTop :=
    (((Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_div_const
        (by positivity)).atTop_add tendsto_const_nhds)
  have hf_div_log :
      Tendsto (fun n : ℕ ↦ f n / Real.log n) atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
    have hlog1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / Real.log n) atTop (𝓝 1) := by
      have heq : (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / Real.log n) =ᶠ[atTop]
          fun n : ℕ ↦ 1 + Real.log (1 + 1 / (n : ℝ)) / Real.log n := by
        filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
        have hn_pos : (0 : ℝ) < n := by positivity
        have hlog_ne : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).ne'
        have hprod : (n : ℝ) + 1 = (n : ℝ) * (1 + 1 / (n : ℝ)) := by field_simp
        rw [hprod, Real.log_mul hn_pos.ne' (by positivity), add_div, div_self hlog_ne]
      refine Tendsto.congr' heq.symm ?_
      have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rw [Real.log_one] at h2
      have h3 := h2.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add h3
    have hdiv1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) / Real.log n)
        atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
      simpa only [div_right_comm] using hlog1.div_const (Real.sqrt (2 * Real.pi))
    have hconst : Tendsto (fun n : ℕ ↦ Real.exp 1 / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hsum := hdiv1.add hconst
    simpa [f, add_div] using hsum
  have hlog_f : Tendsto (fun n : ℕ ↦ Real.log (f n) / Real.log (Real.log n)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ Real.log (f n) / Real.log (Real.log n)) =ᶠ[atTop]
        fun n : ℕ ↦ 1 + Real.log (f n / Real.log n) / Real.log (Real.log n) := by
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hlogn_gt1 : 1 < Real.log n := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1)
          (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hn3)
      have hll_pos : 0 < Real.log (Real.log n) := Real.log_pos hlogn_gt1
      have hf_pos : 0 < f n := by
        have h1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
        have := Real.exp_pos 1
        dsimp [f]; positivity
      have hne : Real.log n ≠ 0 := (zero_lt_one.trans hlogn_gt1).ne'
      have hprod : f n = Real.log n * (f n / Real.log n) := (mul_div_cancel₀ (f n) hne).symm
      calc Real.log (f n) / Real.log (Real.log n)
          = Real.log (Real.log n * (f n / Real.log n)) / Real.log (Real.log n) := by
            rw [← hprod]
        _ = (Real.log (Real.log n) + Real.log (f n / Real.log n)) / Real.log (Real.log n) := by
            rw [Real.log_mul hne (div_pos hf_pos (zero_lt_one.trans hlogn_gt1)).ne']
        _ = 1 + Real.log (f n / Real.log n) / Real.log (Real.log n) := by
            rw [add_div, div_self hll_pos.ne']
    refine Tendsto.congr' heq.symm ?_
    have hpos : (1 / Real.sqrt (2 * Real.pi)) ≠ 0 := by positivity
    have hl := (Real.continuousAt_log hpos).tendsto.comp hf_div_log
    have hll : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hdiv := hl.div_atTop hll
    simpa using tendsto_const_nhds.add hdiv
  have heq_tau' : (fun n : ℕ ↦ Real.log (lilTau δ n) / Real.log (Real.log n)) =ᶠ[atTop]
      fun n : ℕ ↦ Real.log (f n) / Real.log (Real.log n) +
        (2 * Real.log (Real.log (f n)) - Real.log (lilCalibratedDelta δ)) /
          Real.log (Real.log n) := by
    filter_upwards [hf_atTop.eventually_gt_atTop (Real.exp 1)] with n hn
    have hf_pos : 0 < f n := lt_trans (Real.exp_pos 1) hn
    have hlogf_pos : 0 < Real.log (f n) :=
      lt_of_lt_of_le zero_lt_one
        ((Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hn.le))
    rw [lilTau_def]
    change Real.log (f n / lilCalibratedDelta δ * Real.log (f n) ^ 2) / Real.log (Real.log n) = _
    rw [Real.log_mul (div_pos hf_pos hd_pos).ne' (pow_pos hlogf_pos 2).ne',
      Real.log_div hf_pos.ne' hd_pos.ne', Real.log_pow]
    simp only [Nat.cast_ofNat]
    ring
  refine Tendsto.congr' heq_tau'.symm ?_
  have hll_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hrem_zero : Tendsto (fun n : ℕ ↦
      (2 * Real.log (Real.log (f n)) - Real.log (lilCalibratedDelta δ)) / Real.log (Real.log n))
      atTop (𝓝 0) := by
    have hlog_log_f : Tendsto (fun n : ℕ ↦ Real.log (Real.log (f n)) / Real.log (Real.log n))
        atTop (𝓝 0) := by
      have hev : (fun n : ℕ ↦ Real.log (Real.log (f n)) / Real.log (Real.log n)) =ᶠ[atTop]
          fun n : ℕ ↦ (Real.log (Real.log (f n)) / Real.log (f n)) *
            (Real.log (f n) / Real.log (Real.log n)) := by
        filter_upwards [hf_atTop.eventually_gt_atTop (Real.exp 1)] with n hn
        have hlogf_ne : Real.log (f n) ≠ 0 := by
          have := (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) hn)
          linarith
        field_simp
      refine Tendsto.congr' hev.symm ?_
      have hlog_x_div_x : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
        have hl : Real.log =o[atTop] (fun y : ℝ ↦ y ^ (1 : ℝ)) :=
          isLittleO_log_rpow_atTop zero_lt_one
        simpa [Real.rpow_one] using hl.tendsto_div_nhds_zero
      have hlogf_top : Tendsto (fun n : ℕ ↦ Real.log (f n)) atTop atTop :=
        Real.tendsto_log_atTop.comp hf_atTop
      simpa using (hlog_x_div_x.comp hlogf_top).mul hlog_f
    have hc : Tendsto (fun n : ℕ ↦ Real.log (lilCalibratedDelta δ) / Real.log (Real.log n))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hll_top
    have hsub := (hlog_log_f.const_mul 2).sub hc
    have hsub' : Tendsto
        (fun x : ℕ ↦ (2 * Real.log (Real.log (f x)) - Real.log (lilCalibratedDelta δ)) /
          Real.log (Real.log x))
        atTop (𝓝 0) := by
      refine hsub.congr' (Eventually.of_forall fun x ↦ ?_) |>.trans_eq (by simp)
      ring
    exact hsub'
  simpa using hlog_f.add hrem_zero

/-- Second-order asymptotic equivalence for `explicit_lil_remainder`:
`(explicit_lil_remainder δ n - 1 / √2) ~[atTop] (-1 / √(2 log (log n)))` as `n → ∞`. -/
theorem isEquivalent_explicit_lil_remainder_sub_atTop {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    (fun n : ℕ ↦ explicit_lil_remainder δ n - 1 / Real.sqrt 2) ~[atTop]
      (fun n : ℕ ↦ -1 / Real.sqrt (2 * Real.log (Real.log n))) := by
  have h1 : (fun n : ℕ ↦ explicit_lil_remainder δ n - 1 / Real.sqrt 2) ~[atTop]
      (fun n : ℕ ↦ -1 / (Real.sqrt 2 * Real.sqrt (Real.log (lilTau δ n)))) := by
    refine isEquivalent_invertRemainder_sub_atTop.comp_tendsto (tendsto_lilTau_atTop hδ₀ hδ₁)
  have h2 : (fun n : ℕ ↦ -1 / (Real.sqrt 2 * Real.sqrt (Real.log (lilTau δ n)))) ~[atTop]
      (fun n : ℕ ↦ -1 / Real.sqrt (2 * Real.log (Real.log n))) := by
    refine isEquivalent_of_tendsto_one ?_
    have hsqrt_div : Tendsto
        (fun n : ℕ ↦ Real.sqrt (Real.log (Real.log n)) / Real.sqrt (Real.log (lilTau δ n)))
        atTop (𝓝 1) := by
      have hinv := (tendsto_log_lilTau_div_log_log_atTop hδ₀ hδ₁).inv₀ one_ne_zero
      have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp
        (by simpa [Function.comp_def, inv_div] using hinv)
      refine Tendsto.congr' ?_ (by simpa using hsq)
      filter_upwards [eventually_ge_atTop (3 : ℕ),
          (tendsto_lilTau_atTop hδ₀ hδ₁).eventually_gt_atTop 1]
        with n hn htau
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hlogn_gt1 : 1 < Real.log n := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1)
          (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hn3)
      have hll_pos : 0 < Real.log (Real.log n) := Real.log_pos hlogn_gt1
      rw [Function.comp_apply, Real.sqrt_div hll_pos.le]
    refine Tendsto.congr' ?_ hsqrt_div
    filter_upwards [eventually_ge_atTop (3 : ℕ),
        (tendsto_lilTau_atTop hδ₀ hδ₁).eventually_gt_atTop 1]
      with n hn htau
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hlogn_gt1 : 1 < Real.log n := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1)
        (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hn3)
    have hll_pos : 0 < Real.log (Real.log n) := Real.log_pos hlogn_gt1
    have hlt_pos : 0 < Real.log (lilTau δ n) := Real.log_pos htau
    simp only [Pi.div_apply]
    rw [Real.sqrt_mul two_pos.le]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsr1 : Real.sqrt (Real.log (lilTau δ n)) ≠ 0 := (Real.sqrt_pos.mpr hlt_pos).ne'
    have hsr2 : Real.sqrt (Real.log (Real.log n)) ≠ 0 := (Real.sqrt_pos.mpr hll_pos).ne'
    field_simp
  exact h1.trans h2

/-- First-order asymptotic equivalence matching Lemma `\label{lem:explicit_lil}`:
`explicit_lil_remainder δ n ~[atTop] (1 / √2) * (1 - 1 / √(2 log (log n)))` as `n → ∞`. -/
theorem isEquivalent_explicit_lil_remainder_atTop {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 3 / 5) :
    explicit_lil_remainder δ ~[atTop]
      (fun n : ℕ ↦ (1 / Real.sqrt 2) * (1 - 1 / Real.sqrt (2 * Real.log (Real.log n)))) := by
  have hlim1 : Tendsto (explicit_lil_remainder δ) atTop (𝓝 (1 / Real.sqrt 2)) :=
    tendsto_invertRemainder_atTop.comp (tendsto_lilTau_atTop hδ₀ hδ₁)
  have hlim2 : Tendsto
      (fun n : ℕ ↦ (1 / Real.sqrt 2) * (1 - 1 / Real.sqrt (2 * Real.log (Real.log n))))
      atTop (𝓝 (1 / Real.sqrt 2)) := by
    have hll : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * Real.log (Real.log n))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (hll.const_mul_atTop two_pos)
    have hinv : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (2 * Real.log (Real.log n))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / Real.sqrt (2 * Real.log (Real.log n)))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv
    simpa using hsub.const_mul (1 / Real.sqrt 2)
  have hne : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hdiv := hlim1.div hlim2 hne
  rw [div_self hne] at hdiv
  exact isEquivalent_of_tendsto_one hdiv

private lemma printedInvertRemainder_lilTau_0_gt :
    (581 / 1000 : ℝ) < explicit_lil_printed_remainder (3 / 5) 0 * Real.sqrt 2 := by
  have hδ₀ : (0 : ℝ) < 3 / 5 := by norm_num
  have hδ₁ : (3 / 5 : ℝ) ≤ 3 / 5 := le_rfl
  set τ₀ := lilTau (3 / 5) 0
  have hτ₀_pos : 0 < τ₀ := lilTau_pos hδ₀ hδ₁ 0
  have hs2_gt : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_lt : Real.sqrt 2 < 14143 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have he1_gt : (27182818283 / 10000000000 : ℝ) < Real.exp 1 :=
    lt_of_eq_of_lt (by norm_num) Real.exp_one_gt_d9
  have he1_lt : Real.exp 1 < 27182818286 / 10000000000 :=
    lt_of_lt_of_eq Real.exp_one_lt_d9 (by norm_num)
  have hlog2_gt : (6931471803 / 10000000000 : ℝ) < Real.log 2 :=
    lt_of_eq_of_lt (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 6931471808 / 10000000000 :=
    lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
  have hlog5_gt : (16094379123 / 10000000000 : ℝ) < Real.log 5 :=
    lt_of_eq_of_lt (by norm_num) Real.log_five_gt_d9
  have hlog5_lt : Real.log 5 < 16094379126 / 10000000000 :=
    lt_of_lt_of_eq Real.log_five_lt_d9 (by norm_num)
  have hd_eq : lilCalibratedDelta (3 / 5) = Real.log 5 - Real.log 2 := by
    rw [lilCalibratedDelta_def, show 1 - (3 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num,
      Real.log_inv, neg_neg, Real.log_div (by norm_num) (by norm_num)]
  have hd_gt : (916290 / 1000000 : ℝ) < lilCalibratedDelta (3 / 5) := by rw [hd_eq]; linarith
  have hd_lt : lilCalibratedDelta (3 / 5) < 916291 / 1000000 := by rw [hd_eq]; linarith
  have hτ₀_eq : τ₀ = Real.exp 1 / lilCalibratedDelta (3 / 5) := by
    simp only [τ₀, lilTau_def, Nat.cast_zero, zero_add, Real.log_one, zero_div, zero_add,
      Real.log_exp, one_pow, mul_one]
  have hτ₀_gt : (2966 / 1000 : ℝ) < τ₀ := by
    rw [hτ₀_eq, lt_div_iff₀ (by linarith)]; linarith
  have hτ₀_lt : τ₀ < 2967 / 1000 := by
    rw [hτ₀_eq, div_lt_iff₀ (by linarith)]; linarith
  set L₀ : ℝ := Real.log (1 + Real.sqrt 2 * τ₀)
  set s₀ : ℝ := Real.sqrt (τ₀ / (τ₀ + 2 * Real.sqrt 2))
  have harg0_gt : (519 / 100 : ℝ) < 1 + Real.sqrt 2 * τ₀ := by
    have : (14142 / 10000 : ℝ) * (2966 / 1000) < Real.sqrt 2 * τ₀ :=
      mul_lt_mul' hs2_gt.le hτ₀_gt (by positivity) (by positivity)
    linarith
  have harg0_lt : 1 + Real.sqrt 2 * τ₀ < 520 / 100 := by
    have : Real.sqrt 2 * τ₀ < (14143 / 10000 : ℝ) * (2967 / 1000) :=
      mul_lt_mul' hs2_lt.le hτ₀_lt hτ₀_pos.le (by positivity)
    linarith
  have hL₀_gt : (1646 / 1000 : ℝ) < L₀ := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (1 + Real.sqrt 2 * τ₀) / 5 by
      linarith)
    have hrew : Real.log ((1 + Real.sqrt 2 * τ₀) / 5) = L₀ - Real.log 5 := by
      simpa [L₀] using Real.log_div (by linarith) (by norm_num : (5 : ℝ) ≠ 0)
    have hinv_le : ((1 + Real.sqrt 2 * τ₀) / 5)⁻¹ ≤ ((519 / 100 : ℝ) / 5)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith)
    linarith [h1, hrew, hinv_le, hlog5_gt]
  have hL₀_lt : L₀ < 1650 / 1000 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 + Real.sqrt 2 * τ₀) / 5 by
      linarith)
    have hrew : Real.log ((1 + Real.sqrt 2 * τ₀) / 5) = L₀ - Real.log 5 := by
      simpa [L₀] using Real.log_div (by linarith) (by norm_num : (5 : ℝ) ≠ 0)
    linarith [h1, hrew, harg0_lt, hlog5_lt]
  have hsL₀_lt : Real.sqrt L₀ < 1285 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hs₀_gt : (715 / 1000 : ℝ) < s₀ := by
    rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (by positivity)]
    have h1 : (715 / 1000 : ℝ) ^ 2 * (τ₀ + 2 * Real.sqrt 2) =
        (715 / 1000 : ℝ) ^ 2 * τ₀ + 2 * (715 / 1000 : ℝ) ^ 2 * Real.sqrt 2 := by ring
    linarith [hτ₀_gt, hs2_lt, h1]
  have hs₀_lt : s₀ < 716 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]
    have h1 : (716 / 1000 : ℝ) ^ 2 * (τ₀ + 2 * Real.sqrt 2) =
        (716 / 1000 : ℝ) ^ 2 * τ₀ + 2 * (716 / 1000 : ℝ) ^ 2 * Real.sqrt 2 := by ring
    linarith [hτ₀_lt, hs2_gt, h1]
  rw [explicit_lil_printed_remainder_def, printedInvertRemainder_eq_fraction hτ₀_pos]
  change (581 / 1000 : ℝ) < (1 / Real.sqrt 2) * (8 * Real.sqrt L₀ * s₀ * (Real.sqrt L₀ - s₀) /
      (3 * L₀ + (5 * L₀ - 4) * s₀ ^ 2)) * Real.sqrt 2
  rw [mul_assoc, mul_comm (8 * Real.sqrt L₀ * s₀ * (Real.sqrt L₀ - s₀) /
      (3 * L₀ + (5 * L₀ - 4) * s₀ ^ 2)) (Real.sqrt 2), ← mul_assoc,
    one_div_mul_cancel hs2_pos.ne', one_mul]
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < 3 * L₀ + (5 * L₀ - 4) * s₀ ^ 2 := by
    have : 0 < 5 * L₀ - 4 := by linarith
    positivity
  rw [lt_div_iff₀ hden_pos]
  have hid : 8 * Real.sqrt L₀ * s₀ * (Real.sqrt L₀ - s₀) =
      8 * L₀ * s₀ - 8 * Real.sqrt L₀ * s₀ ^ 2 := by
    rw [mul_sub, show 8 * Real.sqrt L₀ * s₀ * Real.sqrt L₀ = 8 * Real.sqrt L₀ ^ 2 * s₀ by ring,
      Real.sq_sqrt (by linarith)]; ring
  have hL₀s₀ : (1646 / 1000 : ℝ) * (715 / 1000) < L₀ * s₀ :=
    mul_lt_mul' hL₀_gt.le hs₀_gt (by norm_num) (by linarith)
  have hs₀2_lt : s₀ ^ 2 < (716 / 1000 : ℝ) ^ 2 := by nlinarith only [hs₀_lt, hs₀_pos]
  have hsqrt_s₀2 : Real.sqrt L₀ * s₀ ^ 2 < (1285 / 1000 : ℝ) * (716 / 1000) ^ 2 :=
    mul_lt_mul' hsL₀_lt.le hs₀2_lt (sq_nonneg s₀) (by positivity)
  have hnum_gt : (8 * (1646 / 1000) * (715 / 1000) - 8 * (1285 / 1000) * (716 / 1000) ^ 2) <
      8 * Real.sqrt L₀ * s₀ * (Real.sqrt L₀ - s₀) := by linarith [hid, hL₀s₀, hsqrt_s₀2]
  have hden_prod : (5 * L₀ - 4) * s₀ ^ 2 < (5 * (1650 / 1000) - 4) * (716 / 1000) ^ 2 :=
    mul_lt_mul' (by linarith) hs₀2_lt (sq_nonneg s₀) (by norm_num)
  have hden_lt : 3 * L₀ + (5 * L₀ - 4) * s₀ ^ 2 <
      3 * (1650 / 1000) + (5 * (1650 / 1000) - 4) * (716 / 1000) ^ 2 := by linarith
  have hnum_const : (581 / 1000 : ℝ) *
      (3 * (1650 / 1000) + (5 * (1650 / 1000) - 4) * (716 / 1000) ^ 2) <
      8 * (1646 / 1000) * (715 / 1000) - 8 * (1285 / 1000) * (716 / 1000) ^ 2 := by norm_num
  have hmul_den : (581 / 1000 : ℝ) * (3 * L₀ + (5 * L₀ - 4) * s₀ ^ 2) <
      (581 / 1000 : ℝ) *
        (3 * (1650 / 1000) + (5 * (1650 / 1000) - 4) * (716 / 1000) ^ 2) :=
    mul_lt_mul_of_pos_left hden_lt (by norm_num)
  exact (hmul_den.trans hnum_const).trans hnum_gt

private lemma printedInvertRemainder_lilTau_15_lt :
    explicit_lil_printed_remainder (3 / 5) 15 * Real.sqrt 2 < 580 / 1000 := by
  have hδ₀ : (0 : ℝ) < 3 / 5 := by norm_num
  have hδ₁ : (3 / 5 : ℝ) ≤ 3 / 5 := le_rfl
  set τ₁ := lilTau (3 / 5) 15
  have hτ₁_pos : 0 < τ₁ := lilTau_pos hδ₀ hδ₁ 15
  have hs2_gt : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_lt : Real.sqrt 2 < 14143 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have he1_gt : (27182818283 / 10000000000 : ℝ) < Real.exp 1 :=
    lt_of_eq_of_lt (by norm_num) Real.exp_one_gt_d9
  have he1_lt : Real.exp 1 < 27182818286 / 10000000000 :=
    lt_of_lt_of_eq Real.exp_one_lt_d9 (by norm_num)
  have hlog2_gt : (6931471803 / 10000000000 : ℝ) < Real.log 2 :=
    lt_of_eq_of_lt (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 6931471808 / 10000000000 :=
    lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
  have hlog3_gt : (10986122885 / 10000000000 : ℝ) < Real.log 3 :=
    lt_of_eq_of_lt (by norm_num) Real.log_three_gt_d9
  have hlog3_lt : Real.log 3 < 10986122888 / 10000000000 :=
    lt_of_lt_of_eq Real.log_three_lt_d9 (by norm_num)
  have hlog5_gt : (16094379123 / 10000000000 : ℝ) < Real.log 5 :=
    lt_of_eq_of_lt (by norm_num) Real.log_five_gt_d9
  have hlog5_lt : Real.log 5 < 16094379126 / 10000000000 :=
    lt_of_lt_of_eq Real.log_five_lt_d9 (by norm_num)
  have hd_eq : lilCalibratedDelta (3 / 5) = Real.log 5 - Real.log 2 := by
    rw [lilCalibratedDelta_def, show 1 - (3 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num,
      Real.log_inv, neg_neg, Real.log_div (by norm_num) (by norm_num)]
  have hd_gt : (916290 / 1000000 : ℝ) < lilCalibratedDelta (3 / 5) := by rw [hd_eq]; linarith
  have hd_lt : lilCalibratedDelta (3 / 5) < 916291 / 1000000 := by rw [hd_eq]; linarith
  have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by
    simpa [show (31415 / 10000 : ℝ) = 3.1415 by norm_num] using Real.pi_gt_d4
  have hpi_lt : Real.pi < 31416 / 10000 := by
    simpa [show (31416 / 10000 : ℝ) = 3.1416 by norm_num] using Real.pi_lt_d4
  have hsqrt_pi_gt : (25065 / 10000 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hsqrt_pi_lt : Real.sqrt (2 * Real.pi) < 25067 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  set y₁ := Real.log ((15 : ℕ) + 1 : ℝ) / Real.sqrt (2 * Real.pi) + Real.exp 1
  have hlog16 : Real.log ((15 : ℕ) + 1 : ℝ) = 4 * Real.log 2 := by
    rw [show ((15 : ℕ) + 1 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hy₁_gt : (3824 / 1000 : ℝ) < y₁ := by
    dsimp only [y₁]; rw [hlog16]
    have hq : (4 * (6931471803 / 10000000000 : ℝ)) / (25067 / 10000) <
        4 * Real.log 2 / Real.sqrt (2 * Real.pi) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      have ha : (4 * (6931471803 / 10000000000 : ℝ)) * Real.sqrt (2 * Real.pi) <
          (4 * (6931471803 / 10000000000 : ℝ)) * (25067 / 10000) := by gcongr
      have hb : (4 * (6931471803 / 10000000000 : ℝ)) * (25067 / 10000) <
          (4 * Real.log 2) * (25067 / 10000) := by gcongr
      exact ha.trans hb
    linarith
  have hy₁_lt : y₁ < 3825 / 1000 := by
    dsimp only [y₁]; rw [hlog16]
    have hq : 4 * Real.log 2 / Real.sqrt (2 * Real.pi) <
        (4 * (6931471808 / 10000000000 : ℝ)) / (25065 / 10000) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have ha : (4 * Real.log 2) * (25065 / 10000) <
          (4 * (6931471808 / 10000000000 : ℝ)) * (25065 / 10000) := by gcongr
      have hb : (4 * (6931471808 / 10000000000 : ℝ)) * (25065 / 10000) <
          (4 * (6931471808 / 10000000000 : ℝ)) * Real.sqrt (2 * Real.pi) := by gcongr
      exact ha.trans hb
    linarith
  have hlogy₁_gt : (1340 / 1000 : ℝ) < Real.log y₁ := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < y₁ / 4 by linarith)
    have hrew : Real.log (y₁ / 4) = Real.log y₁ - 2 * Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
        Real.log_pow]
      norm_num
    have hinv_le : (y₁ / 4)⁻¹ ≤ ((3824 / 1000 : ℝ) / 4)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    linarith [h1, hrew, hinv_le, hlog2_gt]
  have hlogy₁_lt : Real.log y₁ < 1343 / 1000 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < y₁ / 4 by linarith)
    have hrew : Real.log (y₁ / 4) = Real.log y₁ - 2 * Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
        Real.log_pow]
      norm_num
    linarith [h1, hrew, hy₁_lt, hlog2_lt]
  have hτ₁_gt : (749 / 100 : ℝ) < τ₁ := by
    change (749 / 100 : ℝ) < (y₁ / lilCalibratedDelta (3 / 5)) * Real.log y₁ ^ 2
    have hq : (3824 / 1000 : ℝ) / (916291 / 1000000) < y₁ / lilCalibratedDelta (3 / 5) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      have ha : (3824 / 1000 : ℝ) * lilCalibratedDelta (3 / 5) <
          (3824 / 1000 : ℝ) * (916291 / 1000000) := by gcongr
      have hb : (3824 / 1000 : ℝ) * (916291 / 1000000) < y₁ * (916291 / 1000000) := by gcongr
      exact ha.trans hb
    have hsq : (1340 / 1000 : ℝ) ^ 2 < Real.log y₁ ^ 2 := by nlinarith only [hlogy₁_gt]
    have hm : ((3824 / 1000 : ℝ) / (916291 / 1000000)) * (1340 / 1000 : ℝ) ^ 2 <
        (y₁ / lilCalibratedDelta (3 / 5)) * Real.log y₁ ^ 2 :=
      mul_lt_mul' hq.le hsq (by positivity) (by positivity)
    linarith
  have hτ₁_lt : τ₁ < 754 / 100 := by
    change (y₁ / lilCalibratedDelta (3 / 5)) * Real.log y₁ ^ 2 < 754 / 100
    have hq : y₁ / lilCalibratedDelta (3 / 5) < (3825 / 1000 : ℝ) / (916290 / 1000000) := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      have ha : y₁ * (916290 / 1000000) < (3825 / 1000 : ℝ) * (916290 / 1000000) := by gcongr
      have hb : (3825 / 1000 : ℝ) * (916290 / 1000000) <
          (3825 / 1000 : ℝ) * lilCalibratedDelta (3 / 5) := by gcongr
      exact ha.trans hb
    have hsq : Real.log y₁ ^ 2 < (1343 / 1000 : ℝ) ^ 2 := by nlinarith only [hlogy₁_gt, hlogy₁_lt]
    have hm : (y₁ / lilCalibratedDelta (3 / 5)) * Real.log y₁ ^ 2 <
        ((3825 / 1000 : ℝ) / (916290 / 1000000)) * (1343 / 1000 : ℝ) ^ 2 :=
      mul_lt_mul' hq.le hsq (sq_nonneg _) (by positivity)
    linarith
  set L₁ : ℝ := Real.log (1 + Real.sqrt 2 * τ₁)
  set s₁ : ℝ := Real.sqrt (τ₁ / (τ₁ + 2 * Real.sqrt 2))
  have harg1_gt : (1159 / 100 : ℝ) < 1 + Real.sqrt 2 * τ₁ := by
    have : (14142 / 10000 : ℝ) * (749 / 100) < Real.sqrt 2 * τ₁ :=
      mul_lt_mul' hs2_gt.le hτ₁_gt (by positivity) (by positivity)
    linarith
  have harg1_lt : 1 + Real.sqrt 2 * τ₁ < 1167 / 100 := by
    have : Real.sqrt 2 * τ₁ < (14143 / 10000 : ℝ) * (754 / 100) :=
      mul_lt_mul' hs2_lt.le hτ₁_lt hτ₁_pos.le (by positivity)
    linarith
  have hL₁_gt : (2449 / 1000 : ℝ) < L₁ := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (1 + Real.sqrt 2 * τ₁) / 12 by
      linarith)
    have hrew : Real.log ((1 + Real.sqrt 2 * τ₁) / 12) = L₁ - (Real.log 3 + 2 * Real.log 2) := by
      rw [Real.log_div (by linarith) (by norm_num),
        show (12 : ℝ) = 3 * 2 ^ (2 : ℕ) by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      change Real.log (1 + Real.sqrt 2 * τ₁) - (Real.log 3 + ↑2 * Real.log 2) = _
      norm_num; rfl
    have hinv_le : ((1 + Real.sqrt 2 * τ₁) / 12)⁻¹ ≤ ((1159 / 100 : ℝ) / 12)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith)
    linarith [h1, hrew, hinv_le, hlog3_gt, hlog2_gt]
  have hL₁_lt : L₁ < 2458 / 1000 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 + Real.sqrt 2 * τ₁) / 12 by
      linarith)
    have hrew : Real.log ((1 + Real.sqrt 2 * τ₁) / 12) = L₁ - (Real.log 3 + 2 * Real.log 2) := by
      rw [Real.log_div (by linarith) (by norm_num),
        show (12 : ℝ) = 3 * 2 ^ (2 : ℕ) by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      change Real.log (1 + Real.sqrt 2 * τ₁) - (Real.log 3 + ↑2 * Real.log 2) = _
      norm_num; rfl
    linarith [h1, hrew, harg1_lt, hlog3_lt, hlog2_lt]
  have hsL₁_gt : (1564 / 1000 : ℝ) < Real.sqrt L₁ := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hs₁_gt : (851 / 1000 : ℝ) < s₁ := by
    rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (by positivity)]
    have h1 : (851 / 1000 : ℝ) ^ 2 * (τ₁ + 2 * Real.sqrt 2) =
        (851 / 1000 : ℝ) ^ 2 * τ₁ + 2 * (851 / 1000 : ℝ) ^ 2 * Real.sqrt 2 := by ring
    linarith [hτ₁_gt, hs2_lt, h1]
  have hs₁_lt : s₁ < 853 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]
    have h1 : (853 / 1000 : ℝ) ^ 2 * (τ₁ + 2 * Real.sqrt 2) =
        (853 / 1000 : ℝ) ^ 2 * τ₁ + 2 * (853 / 1000 : ℝ) ^ 2 * Real.sqrt 2 := by ring
    linarith [hτ₁_lt, hs2_gt, h1]
  rw [explicit_lil_printed_remainder_def, printedInvertRemainder_eq_fraction hτ₁_pos]
  change (1 / Real.sqrt 2) * (8 * Real.sqrt L₁ * s₁ * (Real.sqrt L₁ - s₁) /
      (3 * L₁ + (5 * L₁ - 4) * s₁ ^ 2)) * Real.sqrt 2 < 580 / 1000
  rw [mul_assoc, mul_comm (8 * Real.sqrt L₁ * s₁ * (Real.sqrt L₁ - s₁) /
      (3 * L₁ + (5 * L₁ - 4) * s₁ ^ 2)) (Real.sqrt 2), ← mul_assoc,
    one_div_mul_cancel hs2_pos.ne', one_mul]
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
  have hden_pos1 : 0 < 3 * L₁ + (5 * L₁ - 4) * s₁ ^ 2 := by
    have : 0 < 5 * L₁ - 4 := by linarith only [hL₁_gt]
    positivity
  rw [div_lt_iff₀ hden_pos1]
  have hid : 8 * Real.sqrt L₁ * s₁ * (Real.sqrt L₁ - s₁) =
      8 * L₁ * s₁ - 8 * Real.sqrt L₁ * s₁ ^ 2 := by
    have : 8 * Real.sqrt L₁ * s₁ * Real.sqrt L₁ = 8 * Real.sqrt L₁ ^ 2 * s₁ := by ring
    rw [mul_sub, this, Real.sq_sqrt (by linarith only [hL₁_gt])]; ring
  have hL₁s₁ : L₁ * s₁ < (2458 / 1000 : ℝ) * (853 / 1000) :=
    mul_lt_mul' hL₁_lt.le hs₁_lt (by positivity) (by positivity)
  have hs₁2_gt : (851 / 1000 : ℝ) ^ 2 < s₁ ^ 2 := by nlinarith only [hs₁_gt]
  have hsqrt_s₁2 : (1564 / 1000 : ℝ) * (851 / 1000) ^ 2 < Real.sqrt L₁ * s₁ ^ 2 :=
    mul_lt_mul' hsL₁_gt.le hs₁2_gt (by positivity) (by positivity)
  have hnum_lt : 8 * Real.sqrt L₁ * s₁ * (Real.sqrt L₁ - s₁) <
      8 * (2458 / 1000) * (853 / 1000) - 8 * (1564 / 1000) * (851 / 1000) ^ 2 := by
    linarith only [hid, hL₁s₁, hsqrt_s₁2]
  have hden_prod : (5 * (2449 / 1000) - 4) * (851 / 1000) ^ 2 < (5 * L₁ - 4) * s₁ ^ 2 :=
    mul_lt_mul' (by linarith only [hL₁_gt]) hs₁2_gt (by positivity) (by linarith only [hL₁_gt])
  have hden_gt : 3 * (2449 / 1000) + (5 * (2449 / 1000) - 4) * (851 / 1000) ^ 2 <
      3 * L₁ + (5 * L₁ - 4) * s₁ ^ 2 := by linarith only [hL₁_gt, hden_prod]
  have hnum_const : 8 * (2458 / 1000) * (853 / 1000) - 8 * (1564 / 1000) * (851 / 1000) ^ 2 <
      (580 / 1000 : ℝ) *
        (3 * (2449 / 1000) + (5 * (2449 / 1000) - 4) * (851 / 1000) ^ 2) := by norm_num
  have hmul_den : (580 / 1000 : ℝ) *
      (3 * (2449 / 1000) + (5 * (2449 / 1000) - 4) * (851 / 1000) ^ 2) <
      (580 / 1000 : ℝ) * (3 * L₁ + (5 * L₁ - 4) * s₁ ^ 2) :=
    mul_lt_mul_of_pos_left hden_gt (by norm_num)
  exact (hnum_lt.trans hnum_const).trans hmul_den

/-- Counterexample showing that the printed remainder `n ↦ explicit_lil_printed_remainder (3 / 5) n`
is not monotone increasing: `explicit_lil_printed_remainder (3 / 5) 15 <
explicit_lil_printed_remainder (3 / 5) 0`. -/
theorem not_monotone_explicit_lil_printed_remainder :
    ¬ Monotone (explicit_lil_printed_remainder (3 / 5)) := by
  intro hmono
  have hle := hmono (Nat.zero_le 15)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hmul : explicit_lil_printed_remainder (3 / 5) 15 * Real.sqrt 2 <
      explicit_lil_printed_remainder (3 / 5) 0 * Real.sqrt 2 :=
    (printedInvertRemainder_lilTau_15_lt.trans (by norm_num)).trans
      printedInvertRemainder_lilTau_0_gt
  have hle_mul := mul_le_mul_of_nonneg_right hle hs2_pos.le
  linarith only [hmul, hle_mul]

end Papers.arxiv_2502_16019
