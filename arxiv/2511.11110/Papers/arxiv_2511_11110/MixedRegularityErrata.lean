module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11110.BijectionMTheta

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness Counterexamples for Lower-Order Mixed Partial Regularity

This module constructs compiling genuine-carrier counterexamples showing why
`HasContMixedPartialsOn` cannot be weakened to continuity of only the top-order mixed partial
derivative in Theorems 3.2 and 3.3, Lemma 3.4, Section 3.2 / Remark 3.7, and the deterministic
differential kernels of Lemmas 4.1(b) and 4.2 in `versio6.tex` (`arXiv:2511.11110`), all proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_11110.oscillatoryInvLog` and
  `Papers.arxiv_2511_11110.continuous_oscillatoryInvLog`: continuous univariate witness
  `u ↦ sin(u⁻²) / log(2 + u⁻²)` (`0` at `u = 0`).
* `Papers.arxiv_2511_11110.not_exists_hasOrientedRSIntegral_oscillatorySnd2D_mul_invLog`:
  non-existence of `∫_0^1 oscillatorySnd2D(x) * w(x) d(x_0 * oscillatoryInvLog(x_1))` for any
  uniformly positive weight `w` on `[0, 1]^2`.
* `Papers.arxiv_2511_11110.not_exists_hasOrientedRSIntegral_theorem32_lemma34_oscillatory`:
  witness showing continuity of `g_t` alone (`oscillatorySnd2D` has everywhere-existing first
  partials and identically zero mixed second partials in both differentiation orders) is
  insufficient for Theorem 3.2, Lemma 3.4, and the `h_t`-continuity hypothesis of Theorem 3.3.
* `Papers.arxiv_2511_11110.not_integrable_theorem33_section32_oscillatorySnd2D`:
  witness showing continuity of `f_t` alone fails both integrability and the equality of Theorem 3.3
  as well as integrability of the `v = {1}` term in Section 3.2 / Remark 3.7.
* `Papers.arxiv_2511_11110.not_exists_hasOrientedRSIntegral_expRSApprox_det_oscillatory` and
  `Papers.arxiv_2511_11110.not_exists_hasOrientedRSIntegral_mTheta_det_oscillatory`:
  analogous `g_t`-continuity counterexamples for the exponential-weighted Riemann-Stieltjes
  integrals in the deterministic kernels of Lemmas 4.1(b) and 4.2.

## Source correspondence

* Section 3.1 (`Theorem 3.2`, `Theorem 3.3`, `Lemma 3.4`, `versio6.tex`, lines 500–707):
  `not_exists_hasOrientedRSIntegral_theorem32_lemma34_oscillatory`,
  `not_integrable_theorem33_section32_oscillatorySnd2D`.
* Section 3.2 (`Remark 3.7`, lines 745–847, 941–970):
  `not_integrable_theorem33_section32_oscillatorySnd2D`.
* Section 4 (`Lemma 4.1(b)`, line 1046; `Lemma 4.2`, line 1124):
  `not_exists_hasOrientedRSIntegral_expRSApprox_det_oscillatory`,
  `not_exists_hasOrientedRSIntegral_mTheta_det_oscillatory`.

## Formalization notes

* See `Papers/arxiv_2511_11110/README.md` (`## Formalization Notes`, §1) for the statement
  clarifications covering Lemma 2.17, Theorem 3.1, Theorem 3.2, Theorem 3.3, Lemma 3.4, Section
  3.2 / Remark 3.7, Lemma 4.1(b), and Lemma 4.2 in `arXiv:2511.11110`.
-/

open MeasureTheory Set Filter
open scoped Topology

public section

namespace Papers.arxiv_2511_11110

section MixedPartialRegularityErrata

/-- Continuous univariate test integrand `u ↦ sin(u⁻²) / log(2 + u⁻²)` (`0` at `u = 0`) whose
variation against `oscillatoryPrimitive` diverges even though both `oscillatoryInvLog` and
`oscillatoryPrimitive` are continuous everywhere. -/
noncomputable def oscillatoryInvLog (u : ℝ) : ℝ :=
  if u = 0 then 0 else Real.sin ((u ^ 2)⁻¹) / Real.log (2 + (u ^ 2)⁻¹)

@[simp]
theorem oscillatoryInvLog_zero : oscillatoryInvLog 0 = 0 := by
  simp [oscillatoryInvLog]

theorem oscillatoryInvLog_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    oscillatoryInvLog u = Real.sin ((u ^ 2)⁻¹) / Real.log (2 + (u ^ 2)⁻¹) := by
  simp [oscillatoryInvLog, hu]

/-- `oscillatoryInvLog` is continuous everywhere on `ℝ`. -/
theorem continuous_oscillatoryInvLog : Continuous oscillatoryInvLog := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, oscillatoryInvLog_zero, Metric.tendsto_nhds_nhds]
    intro ε hε
    let B : ℝ := Real.exp (2 / ε)
    have hB_pos : 0 < B := Real.exp_pos _
    have hrt_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
    refine ⟨(Real.sqrt B)⁻¹, inv_pos.mpr hrt_pos, fun {u} hu ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hu ⊢
    by_cases hu0 : u = 0
    · simpa [hu0, oscillatoryInvLog_zero] using hε
    · have hu_abs : 0 < |u| := abs_pos.mpr hu0
      have hmul_lt : |u| * Real.sqrt B < 1 := by
        rw [inv_eq_one_div] at hu
        exact (lt_div_iff₀ hrt_pos).mp hu
      have hrt_lt : Real.sqrt B < |u|⁻¹ := by
        rw [inv_eq_one_div]
        exact (lt_div_iff₀ hu_abs).mpr (by linarith)
      have hsq_lt : B < (u ^ 2)⁻¹ := by
        have h1 : Real.sqrt B ^ 2 < (|u|⁻¹) ^ 2 :=
          pow_lt_pow_left₀ hrt_lt (Real.sqrt_nonneg B) (by norm_num : 2 ≠ 0)
        rw [Real.sq_sqrt hB_pos.le, inv_pow, sq_abs] at h1
        exact h1
      have hlog_gt : 2 / ε < Real.log (2 + (u ^ 2)⁻¹) := by
        have hlt := Real.log_lt_log hB_pos (by linarith : B < 2 + (u ^ 2)⁻¹)
        rwa [show B = Real.exp (2 / ε) from rfl, Real.log_exp] at hlt
      have h2ε_pos : 0 < 2 / ε := div_pos zero_lt_two hε
      have hlog_pos : 0 < Real.log (2 + (u ^ 2)⁻¹) := h2ε_pos.trans hlog_gt
      rw [oscillatoryInvLog_of_ne_zero hu0, abs_div, abs_of_pos hlog_pos]
      have hdiv_le : |Real.sin ((u ^ 2)⁻¹)| / Real.log (2 + (u ^ 2)⁻¹) ≤ 1 / (2 / ε) :=
        div_le_div₀ zero_le_one (Real.abs_sin_le_one _) h2ε_pos hlog_gt.le
      have hhalf : 1 / (2 / ε) = ε / 2 := by field_simp
      linarith
  · have hne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have hpos_sq : 0 < (x ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero hx)
    have hlog_ne : Real.log (2 + (x ^ 2)⁻¹) ≠ 0 :=
      (Real.log_pos (by linarith : 1 < 2 + (x ^ 2)⁻¹)).ne'
    have harg_ne : 2 + (x ^ 2)⁻¹ ≠ 0 := by linarith
    have hinv : ContinuousAt (fun u : ℝ ↦ (u ^ 2)⁻¹) x := (continuousAt_id.pow 2).inv₀ hne
    have hadd : ContinuousAt (fun u : ℝ ↦ 2 + (u ^ 2)⁻¹) x := continuousAt_const.add hinv
    have hsin : ContinuousAt (fun u : ℝ ↦ Real.sin ((u ^ 2)⁻¹)) x :=
      Real.continuous_sin.continuousAt.comp hinv
    have hlog : ContinuousAt (fun u : ℝ ↦ Real.log (2 + (u ^ 2)⁻¹)) x :=
      hadd.log harg_ne
    have hcont : ContinuousAt
        (fun u : ℝ ↦ Real.sin ((u ^ 2)⁻¹) / Real.log (2 + (u ^ 2)⁻¹)) x :=
      hsin.div hlog hlog_ne
    refine hcont.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with u hu
    exact (oscillatoryInvLog_of_ne_zero hu).symm

private noncomputable def peakPhase (n : ℕ) : ℝ := (2 * (n : ℝ) + 1 / 2) * Real.pi
private noncomputable def zeroPhase (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) * Real.pi
private noncomputable def peakTime (n : ℕ) : ℝ := (Real.sqrt (peakPhase n))⁻¹
private noncomputable def zeroTime (n : ℕ) : ℝ := (Real.sqrt (zeroPhase n))⁻¹

private theorem one_le_peakPhase (n : ℕ) : 1 ≤ peakPhase n := by
  have hpi := Real.two_le_pi
  dsimp only [peakPhase]
  nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

private theorem peakPhase_pos (n : ℕ) : 0 < peakPhase n :=
  lt_of_lt_of_le zero_lt_one (one_le_peakPhase n)

private theorem peakPhase_lt_zeroPhase (n : ℕ) : peakPhase n < zeroPhase n := by
  dsimp only [peakPhase, zeroPhase]
  nlinarith [Real.pi_pos]

private theorem zeroPhase_lt_peakPhase_succ (n : ℕ) : zeroPhase n < peakPhase (n + 1) := by
  dsimp only [zeroPhase, peakPhase]
  push_cast
  nlinarith [Real.pi_pos]

private theorem peakPhase_mono : Monotone peakPhase := fun m n hmn ↦ by
  dsimp only [peakPhase]
  have hcast : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  nlinarith [Real.pi_pos]

private theorem zeroPhase_pos (n : ℕ) : 0 < zeroPhase n :=
  (peakPhase_pos n).trans (peakPhase_lt_zeroPhase n)

private theorem zeroTime_pos (n : ℕ) : 0 < zeroTime n :=
  inv_pos.mpr (Real.sqrt_pos.mpr (zeroPhase_pos n))

private theorem peakTime_le_one (n : ℕ) : peakTime n ≤ 1 := by
  have h1 : 1 ≤ Real.sqrt (peakPhase n) := Real.one_le_sqrt.mpr (one_le_peakPhase n)
  simpa only [peakTime, one_div, inv_one] using one_div_le_one_div_of_le zero_lt_one h1

private theorem zeroTime_lt_peakTime (n : ℕ) : zeroTime n < peakTime n := by
  have hrt : Real.sqrt (peakPhase n) < Real.sqrt (zeroPhase n) :=
    Real.sqrt_lt_sqrt (peakPhase_pos n).le (peakPhase_lt_zeroPhase n)
  simpa only [zeroTime, peakTime, one_div] using
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (peakPhase_pos n)) hrt

private theorem peakTime_succ_lt_zeroTime (n : ℕ) : peakTime (n + 1) < zeroTime n := by
  have hrt : Real.sqrt (zeroPhase n) < Real.sqrt (peakPhase (n + 1)) :=
    Real.sqrt_lt_sqrt (zeroPhase_pos n).le (zeroPhase_lt_peakPhase_succ n)
  simpa only [zeroTime, peakTime, one_div] using
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (zeroPhase_pos n)) hrt

private theorem peakTime_antitone : Antitone peakTime := fun m n hmn ↦ by
  have hrt : Real.sqrt (peakPhase m) ≤ Real.sqrt (peakPhase n) :=
    Real.sqrt_le_sqrt (peakPhase_mono hmn)
  simpa only [peakTime, one_div] using
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (peakPhase_pos m)) hrt

private theorem zeroTime_antitone : Antitone zeroTime := fun m n hmn ↦ by
  have hle : zeroPhase m ≤ zeroPhase n := by
    dsimp only [zeroPhase]
    have hcast : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    nlinarith [Real.pi_pos]
  have hrt : Real.sqrt (zeroPhase m) ≤ Real.sqrt (zeroPhase n) := Real.sqrt_le_sqrt hle
  simpa only [zeroTime, one_div] using
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (zeroPhase_pos m)) hrt

private theorem peakTime_sq_inv (n : ℕ) : (peakTime n ^ 2)⁻¹ = peakPhase n := by
  rw [peakTime, inv_pow, Real.sq_sqrt (peakPhase_pos n).le, inv_inv]

private theorem zeroTime_sq_inv (n : ℕ) : (zeroTime n ^ 2)⁻¹ = zeroPhase n := by
  rw [zeroTime, inv_pow, Real.sq_sqrt (zeroPhase_pos n).le, inv_inv]

private theorem sin_peakTime_sq_inv (n : ℕ) : Real.sin ((peakTime n ^ 2)⁻¹) = 1 := by
  rw [peakTime_sq_inv]
  have hph : peakPhase n = Real.pi / 2 + ((2 * n : ℕ) : ℝ) * Real.pi := by
    dsimp only [peakPhase]; push_cast; ring
  rw [hph, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
  simp [pow_mul]

private theorem sin_zeroTime_sq_inv (n : ℕ) : Real.sin ((zeroTime n ^ 2)⁻¹) = 0 := by
  rw [zeroTime_sq_inv]
  have hph : zeroPhase n = ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by
    dsimp only [zeroPhase]; push_cast; ring
  rw [hph, Real.sin_nat_mul_pi]

private theorem oscillatoryPrimitive_peakTime (n : ℕ) :
    TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (peakTime n) = (peakPhase n)⁻¹ := by
  rw [TauCeti.BoxIntegral.Examples.oscillatoryPrimitive_apply, sin_peakTime_sq_inv, mul_one,
    peakTime, inv_pow, Real.sq_sqrt (peakPhase_pos n).le]

private theorem oscillatoryPrimitive_zeroTime (n : ℕ) :
    TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (zeroTime n) = 0 := by
  rw [TauCeti.BoxIntegral.Examples.oscillatoryPrimitive_apply, sin_zeroTime_sq_inv, mul_zero]

private theorem oscillatoryInvLog_zeroTime (n : ℕ) : oscillatoryInvLog (zeroTime n) = 0 := by
  rw [oscillatoryInvLog_of_ne_zero (zeroTime_pos n).ne', sin_zeroTime_sq_inv, zero_div]

private theorem oscillatoryInvLog_peakTime (n : ℕ) :
    oscillatoryInvLog (peakTime n) = (Real.log (2 + peakPhase n))⁻¹ := by
  have hpt_pos : 0 < peakTime n := (zeroTime_pos n).trans (zeroTime_lt_peakTime n)
  rw [oscillatoryInvLog_of_ne_zero hpt_pos.ne', sin_peakTime_sq_inv, peakTime_sq_inv, one_div]

private theorem exists_peak_invLog_sum_gt (B : ℝ) (M₀ : ℕ) :
    ∃ K : ℕ, M₀ ≤ K ∧
      B < ∑ n ∈ Finset.Icc M₀ K, (peakPhase n * Real.log (2 + peakPhase n))⁻¹ := by
  let m₀ : ℕ := max M₀ 1
  have hm₀_pos : 1 ≤ m₀ := le_max_right M₀ 1
  have hM₀_le : M₀ ≤ 2 ^ m₀ := (le_max_left M₀ 1).trans
    (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  let c : ℝ := (24 * Real.pi * Real.log 2)⁻¹
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := by positivity
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ (peakPhase n * Real.log (2 + peakPhase n))⁻¹ := fun n ↦ by
    have hp := peakPhase_pos n
    have hl : 0 < Real.log (2 + peakPhase n) := Real.log_pos (by linarith)
    positivity
  have hblock : ∀ k : ℕ, 1 ≤ k →
      c * (k : ℝ)⁻¹ ≤
        ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          (peakPhase n * Real.log (2 + peakPhase n))⁻¹ := by
    intro k hk
    have hpow_pos : (1 : ℝ) ≤ (2 ^ k : ℕ) := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hle_term : ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        c * ((2 ^ k : ℕ) : ℝ)⁻¹ * (k : ℝ)⁻¹ ≤
          (peakPhase n * Real.log (2 + peakPhase n))⁻¹ := by
      intro n hn
      have hn_lt : n < 2 ^ (k + 1) := (Finset.mem_Ico.mp hn).2
      have hn_real : (n : ℝ) + 1 ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
        have h : n + 1 ≤ 2 ^ (k + 1) := hn_lt
        have h' : ((n + 1 : ℕ) : ℝ) ≤ (2 ^ (k + 1) : ℕ) := Nat.cast_le.mpr h
        rw [pow_succ'] at h'
        push_cast at h' ⊢
        linarith
      have hphase_le : peakPhase n ≤ 4 * Real.pi * ((2 ^ k : ℕ) : ℝ) := by
        dsimp only [peakPhase]
        nlinarith [Real.pi_pos]
      have h2phase_le : 2 + peakPhase n ≤ (2 : ℝ) ^ (6 * k) := by
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hle1 : 2 + peakPhase n ≤ 2 + 16 * ((2 ^ k : ℕ) : ℝ) := by nlinarith
        have hle2 : 2 + 16 * ((2 ^ k : ℕ) : ℝ) ≤ 32 * ((2 ^ k : ℕ) : ℝ) := by linarith
        have h32 : (32 : ℝ) * ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k + 5) := by
          push_cast; rw [pow_add]; ring
        have hexp : k + 5 ≤ 6 * k := by omega
        have hpow : (2 : ℝ) ^ (k + 5) ≤ (2 : ℝ) ^ (6 * k) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
        linarith
      have hlog_pos : 0 < Real.log (2 + peakPhase n) :=
        Real.log_pos (by linarith [peakPhase_pos n])
      have hlog_le : Real.log (2 + peakPhase n) ≤ (6 * (k : ℝ)) * Real.log 2 := by
        have hl := Real.log_le_log (by linarith [peakPhase_pos n]) h2phase_le
        rw [Real.log_pow] at hl
        push_cast at hl ⊢
        linarith
      have hprod_le : peakPhase n * Real.log (2 + peakPhase n) ≤
          24 * Real.pi * Real.log 2 * ((2 ^ k : ℕ) : ℝ) * (k : ℝ) := by
        have hmul := mul_le_mul hphase_le hlog_le hlog_pos.le (by positivity)
        linarith [hmul]
      have hinv := one_div_le_one_div_of_le (mul_pos (peakPhase_pos n) hlog_pos) hprod_le
      simpa only [one_div, c, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] using hinv
    have hsum_ge := Finset.sum_le_sum hle_term
    have hcard : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
      rw [Nat.card_Ico, pow_succ', two_mul, Nat.add_sub_cancel]
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_ge
    have h2k_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    have hcancel : ((2 ^ k : ℕ) : ℝ) * (c * ((2 ^ k : ℕ) : ℝ)⁻¹ * (k : ℝ)⁻¹) =
        c * (k : ℝ)⁻¹ := by
      field_simp [h2k_ne]
    rwa [hcancel] at hsum_ge
  let H0 : ℝ := (harmonic (m₀ - 1) : ℝ)
  let target : ℝ := (max B 0 + 1) / c + H0
  have hlim : Tendsto (fun K₀ : ℕ ↦ Real.log (K₀ : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K₁, hK₁⟩ := (hlim.eventually (eventually_gt_atTop target)).exists
  let K₀ : ℕ := max K₁ (m₀ + 1)
  have hm₀_lt_K₀ : m₀ < K₀ := lt_of_lt_of_le (Nat.lt_succ_self m₀) (le_max_right K₁ (m₀ + 1))
  have hK₀_pos : 1 ≤ K₀ := (hm₀_pos.trans_lt hm₀_lt_K₀).le
  have hlog_gt : target < Real.log (K₀ : ℝ) :=
    hK₁.trans_le (Real.log_le_log (by
      by_contra hle
      have h0 : K₁ = 0 := by
        have : (K₁ : ℝ) ≤ 0 := not_lt.mp hle
        exact_mod_cast le_antisymm this (Nat.cast_nonneg K₁)
      have hbad : target < Real.log 0 := by simpa [h0] using hK₁
      rw [Real.log_zero] at hbad
      have hH0 : 0 ≤ H0 := by
        dsimp only [H0]
        simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        positivity
      have ht_pos : 0 < target := by positivity
      linarith) (Nat.cast_le.mpr (le_max_left K₁ (m₀ + 1))))
  let K : ℕ := 2 ^ K₀
  have hMK : M₀ ≤ K := hM₀_le.trans (Nat.pow_le_pow_right (by norm_num) hm₀_lt_K₀.le)
  refine ⟨K, hMK, ?_⟩
  have hIco_sub : ∀ k ∈ Finset.Ico m₀ K₀, Finset.Ico (2 ^ k) (2 ^ (k + 1)) ⊆ Finset.Icc M₀ K := by
    intro k hk n hn
    rcases Finset.mem_Ico.mp hk with ⟨hmk, hkK⟩
    rcases Finset.mem_Ico.mp hn with ⟨hn1, hn2⟩
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact hM₀_le.trans ((Nat.pow_le_pow_right (by norm_num) hmk).trans hn1)
    · exact hn2.le.trans (Nat.pow_le_pow_right (by norm_num) hkK)
  have hdisj : (Finset.Ico m₀ K₀ : Set ℕ).PairwiseDisjoint
      fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun_apply, Finset.disjoint_left]
    intro n hn₁ hn₂
    rcases Finset.mem_Ico.mp hn₁ with ⟨ha₁, hb₁⟩
    rcases Finset.mem_Ico.mp hn₂ with ⟨ha₂, hb₂⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hsub_bi : (Finset.Ico m₀ K₀).biUnion (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))) ⊆
      Finset.Icc M₀ K :=
    Finset.biUnion_subset.mpr hIco_sub
  have hsum_bi : ∑ k ∈ Finset.Ico m₀ K₀, c * (k : ℝ)⁻¹ ≤
      ∑ n ∈ Finset.Icc M₀ K, (peakPhase n * Real.log (2 + peakPhase n))⁻¹ := by
    calc
      ∑ k ∈ Finset.Ico m₀ K₀, c * (k : ℝ)⁻¹ ≤
          ∑ k ∈ Finset.Ico m₀ K₀, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
            (peakPhase n * Real.log (2 + peakPhase n))⁻¹ :=
        Finset.sum_le_sum fun k hk ↦ hblock k (hm₀_pos.trans (Finset.mem_Ico.mp hk).1)
      _ = ∑ n ∈ (Finset.Ico m₀ K₀).biUnion (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))),
            (peakPhase n * Real.log (2 + peakPhase n))⁻¹ :=
        (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ n ∈ Finset.Icc M₀ K, (peakPhase n * Real.log (2 + peakPhase n))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_bi fun n _ _ ↦ hterm_nonneg n
  have hharm_eq : ∑ k ∈ Finset.Ico m₀ K₀, (k : ℝ)⁻¹ = (harmonic (K₀ - 1) : ℝ) - H0 := by
    have hsplit : ∑ k ∈ Finset.Ico 1 m₀, (k : ℝ)⁻¹ + ∑ k ∈ Finset.Ico m₀ K₀, (k : ℝ)⁻¹ =
        ∑ k ∈ Finset.Ico 1 K₀, (k : ℝ)⁻¹ :=
      Finset.sum_Ico_consecutive _ hm₀_pos hm₀_lt_K₀.le
    have hform : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.Ico 1 m, (k : ℝ)⁻¹ = (harmonic (m - 1) : ℝ) := fun m _ ↦ by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring
    rw [hform m₀ hm₀_pos, hform K₀ hK₀_pos] at hsplit
    linarith [show H0 = (harmonic (m₀ - 1) : ℝ) from rfl]
  have hlog_K₀ : Real.log (K₀ : ℝ) ≤ (harmonic (K₀ - 1) : ℝ) := by
    have := log_add_one_le_harmonic (K₀ - 1)
    rwa [Nat.sub_add_cancel hK₀_pos] at this
  have hsum_inv_gt : (max B 0 + 1) / c < ∑ k ∈ Finset.Ico m₀ K₀, (k : ℝ)⁻¹ := by
    rw [hharm_eq]
    dsimp only [target] at hlog_gt
    linarith
  have hB_lt : B < ∑ k ∈ Finset.Ico m₀ K₀, c * (k : ℝ)⁻¹ := by
    rw [← Finset.mul_sum]
    have hmul := mul_lt_mul_of_pos_left hsum_inv_gt hc_pos
    have hc_eq : c * ((max B 0 + 1) / c) = max B 0 + 1 := by field_simp [hc_pos.ne']
    rw [hc_eq] at hmul
    linarith [le_max_left B 0]
  exact hB_lt.trans_le hsum_bi

private theorem partition1D_ofFinset_exists_cell {a b x y : ℝ} (S : Finset ℝ) (ha : a ∈ S)
    (hb : b ∈ S) (hIcc : ∀ z ∈ S, z ∈ Set.Icc a b) (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y)
    (hgap : ∀ z ∈ S, z ≤ x ∨ y ≤ z) :
    ∃ c : Fin (Partition1D.ofFinset S ha hb hIcc).n,
      (Partition1D.ofFinset S ha hb hIcc).lower c = x ∧
      (Partition1D.ofFinset S ha hb hIcc).upper c = y := by
  let P := Partition1D.ofFinset S ha hb hIcc
  have hP_strict : IsStrictPartition1D P := Partition1D.isStrictPartition1D_ofFinset S ha hb hIcc
  have hxP : x ∈ P.pointSet := by simpa [P] using hx
  have hyP : y ∈ P.pointSet := by simpa [P] using hy
  obtain ⟨ix, hix⟩ := P.mem_pointSet_iff.mp hxP
  obtain ⟨iy, hiy⟩ := P.mem_pointSet_iff.mp hyP
  have hix_lt_iy : ix < iy :=
    StrictMono.lt_iff_lt (isStrictPartition1D_iff.mp hP_strict) |>.mp (by rw [hix, hiy]; exact hxy)
  have hix_lt_last : ix.1 < P.n := lt_of_lt_of_le hix_lt_iy (Fin.is_le iy)
  let c : Fin P.n := ⟨ix.1, hix_lt_last⟩
  have hc_cast : c.castSucc = ix := Fin.ext rfl
  have hlow : P.lower c = x := by rw [P.lower_apply, hc_cast, hix]
  have hup_mem : P.upper c ∈ S := by
    have : P.upper c ∈ P.pointSet := P.upper_mem_pointSet c
    simpa [P] using this
  have hlow_lt_up : x < P.upper c := hlow ▸ P.lower_lt_upper_of_strict hP_strict c
  have hy_le_up : y ≤ P.upper c :=
    (hgap _ hup_mem).elim (fun h ↦ (not_le_of_gt hlow_lt_up h).elim) id
  have hsucc_le : c.succ ≤ iy := Nat.succ_le_of_lt hix_lt_iy
  have hup_le_y : P.upper c ≤ y := by
    rw [P.upper_apply, ← hiy]
    exact P.mono hsucc_le
  exact ⟨c, hlow, le_antisymm hup_le_y hy_le_up⟩

private theorem exists_strictPartition1D_peakZero_gap (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P₁ : Partition1D 0 1) (M K : ℕ),
      M ≤ K ∧ IsStrictPartition1D P₁ ∧ P₁.mesh < δ ∧
      (∀ n ∈ Finset.Icc M K, ∃ c : Fin P₁.n, P₁.lower c = zeroTime n ∧ P₁.upper c = peakTime n) ∧
      B < ∑ n ∈ Finset.Icc M K, (peakPhase n * Real.log (2 + peakPhase n))⁻¹ := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((2 / δ) ^ 2)
  let M : ℕ := max M₀ 1
  have hM_pos : 1 ≤ M := le_max_right M₀ 1
  have hpeakM_lt_half_δ : peakTime M < δ / 2 := by
    have hgt : (2 / δ) ^ 2 < peakPhase M := by
      have hM0_lt : (2 / δ) ^ 2 < (M : ℝ) :=
        hM₀.trans_le (Nat.cast_le.mpr (le_max_left M₀ 1))
      dsimp only [peakPhase]
      nlinarith [Real.two_le_pi]
    have hrt : 2 / δ < Real.sqrt (peakPhase M) := by
      have hsq : Real.sqrt ((2 / δ) ^ 2) < Real.sqrt (peakPhase M) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) hgt
      rwa [Real.sqrt_sq (by positivity)] at hsq
    have h2δ_pos : 0 < 2 / δ := by positivity
    have hinv := one_div_lt_one_div_of_lt h2δ_pos hrt
    have hhalf : 1 / (2 / δ) = δ / 2 := by field_simp
    simpa only [peakTime, one_div, hhalf] using hinv
  have hpeakM_lt_one : peakTime M < 1 := by
    have hph_gt : 1 < peakPhase M := by
      have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM_pos
      dsimp only [peakPhase]
      nlinarith [Real.two_le_pi]
    have hrt : 1 < Real.sqrt (peakPhase M) := by
      simpa using Real.sqrt_lt_sqrt zero_le_one hph_gt
    simpa only [peakTime, one_div, inv_one] using one_div_lt_one_div_of_lt zero_lt_one hrt
  obtain ⟨K, hMK, hsum_gt⟩ := exists_peak_invLog_sum_gt B M
  obtain ⟨QU, hQU_strict, hQU_mesh⟩ := GridPartition.exists_strict_mesh_lt
    (s := (fun _ : Fin 1 ↦ peakTime M)) (t := (fun _ : Fin 1 ↦ 1))
    (fun _ ↦ hpeakM_lt_one.le) (half_pos hδ)
  let U : Partition1D (peakTime M) 1 := QU 0
  have hU_strict : IsStrictPartition1D U := (isStrictGridPartition_iff.mp hQU_strict) 0
  have hU_mesh : U.mesh < δ / 2 := (QU.coord_mesh_le 0).trans_lt hQU_mesh
  let S : Finset ℝ :=
    ({0, 1} : Finset ℝ) ∪ ((Finset.Icc M K).image zeroTime) ∪
      ((Finset.Icc M K).image peakTime) ∪ U.pointSet
  have h0S : (0 : ℝ) ∈ S := by simp [S]
  have h1S : (1 : ℝ) ∈ S := by simp [S]
  have hIcc_S : ∀ z ∈ S, z ∈ Set.Icc (0 : ℝ) 1 := fun z hz ↦ by
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hz
    rcases hz with (((rfl | rfl) | ⟨n, _, rfl⟩) | ⟨n, _, rfl⟩) | hzU
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(zeroTime_pos n).le, (zeroTime_lt_peakTime n).le.trans (peakTime_le_one n)⟩
    · exact ⟨((zeroTime_pos n).trans (zeroTime_lt_peakTime n)).le, peakTime_le_one n⟩
    · have hzU' := U.pointSet_subset_Icc hzU
      have hpeak_pos : 0 < peakTime M := (zeroTime_pos M).trans (zeroTime_lt_peakTime M)
      exact ⟨hpeak_pos.le.trans hzU'.1, hzU'.2⟩
  let P₁ : Partition1D 0 1 := Partition1D.ofFinset S h0S h1S hIcc_S
  have hP₁_strict : IsStrictPartition1D P₁ :=
    Partition1D.isStrictPartition1D_ofFinset S h0S h1S hIcc_S
  have hpeakM_S : peakTime M ∈ S := by
    simp only [S, Finset.mem_union]
    exact Or.inr U.left_mem_pointSet
  have hpeakM_P₁ : peakTime M ∈ P₁.pointSet := by simpa [P₁] using hpeakM_S
  obtain ⟨j₀, hj₀⟩ := P₁.mem_pointSet_iff.mp hpeakM_P₁
  have hS_ge_peakM : ∀ z ∈ S, peakTime M ≤ z → z ∈ U.pointSet := fun z hzS hz_ge ↦ by
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hzS
    rcases hzS with (((rfl | rfl) | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩) | hzU
    · exact ((not_le_of_gt ((zeroTime_pos M).trans (zeroTime_lt_peakTime M))) hz_ge).elim
    · exact U.right_mem_pointSet
    · have hlt : zeroTime n < peakTime M :=
        (zeroTime_lt_peakTime n).trans_le (peakTime_antitone (Finset.mem_Icc.mp hn).1)
      exact ((not_le_of_gt hlt) hz_ge).elim
    · have hle : peakTime n ≤ peakTime M := peakTime_antitone (Finset.mem_Icc.mp hn).1
      rcases eq_or_lt_of_le hle with heq | hlt
      · simpa [heq] using U.left_mem_pointSet
      · exact ((not_le_of_gt hlt) hz_ge).elim
    · exact hzU
  have hU_sub_P₁ : U.pointSet ⊆ P₁.pointSet := by
    intro z hz; simp only [P₁, Partition1D.pointSet_ofFinset, S, Finset.mem_union]; exact Or.inr hz
  have hP₁_mesh : P₁.mesh < δ := by
    refine lt_of_le_of_lt ((P₁.mesh_le_iff (div_nonneg hδ.le zero_lt_two.le)).mpr fun c ↦ ?_)
      (half_lt_self hδ)
    have hnonneg : 0 ≤ P₁.upper c - P₁.lower c := sub_nonneg.mpr (P₁.lower_le_upper c)
    rw [abs_of_nonneg hnonneg]
    rcases le_or_gt c.succ j₀ with hc_le | hj₀_lt
    · have hlow_ge : 0 ≤ P₁.lower c := (P₁.lower_mem_Icc c).1
      have hup_le : P₁.upper c ≤ peakTime M := by
        rw [P₁.upper_apply, ← hj₀]
        exact P₁.mono hc_le
      linarith [hpeakM_lt_half_δ]
    · have hj₀_le : j₀ ≤ c.castSucc := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hj₀_lt)
      have hlow_ge : peakTime M ≤ P₁.lower c := by
        rw [P₁.lower_apply, ← hj₀]
        exact P₁.mono hj₀_le
      have hlow_S : P₁.lower c ∈ S := by
        have := P₁.lower_mem_pointSet c; simpa [P₁] using this
      have hlow_U : P₁.lower c ∈ U.pointSet := hS_ge_peakM _ hlow_S hlow_ge
      obtain ⟨iu, hiu⟩ := U.mem_pointSet_iff.mp hlow_U
      have hiu_lt_last : iu < Fin.last U.n := by
        by_contra hnot
        have heq : iu = Fin.last U.n := le_antisymm (Fin.le_last iu) (not_lt.mp hnot)
        have hlow_one : P₁.lower c = 1 := by rw [← hiu, heq, U.last_eq]
        have hlt := P₁.lower_lt_upper_of_strict hP₁_strict c
        have hup1 := (P₁.upper_mem_Icc c).2
        linarith
      let ku : Fin U.n := ⟨iu.1, hiu_lt_last⟩
      have hku_cast : ku.castSucc = iu := Fin.ext rfl
      have hU_low : U.lower ku = P₁.lower c := by rw [U.lower_apply, hku_cast, hiu]
      have hU_up_lt : P₁.lower c < U.upper ku := hU_low ▸ U.lower_lt_upper_of_strict hU_strict ku
      have hU_up_P₁ : U.upper ku ∈ P₁.pointSet := hU_sub_P₁ (U.upper_mem_pointSet ku)
      obtain ⟨jp, hjp⟩ := P₁.mem_pointSet_iff.mp hU_up_P₁
      have hcast_lt_jp : c.castSucc < jp :=
        StrictMono.lt_iff_lt (isStrictPartition1D_iff.mp hP₁_strict) |>.mp
          (by rw [← P₁.lower_apply, hjp]; exact hU_up_lt)
      have hup_le : P₁.upper c ≤ U.upper ku := by
        rw [P₁.upper_apply, ← hjp]
        exact P₁.mono (Nat.succ_le_of_lt hcast_lt_jp)
      have hdiff_le : U.upper ku - U.lower ku ≤ U.mesh :=
        (le_abs_self _).trans (U.abs_sub_le_mesh ku)
      linarith [hU_mesh]
  have hcells : ∀ n ∈ Finset.Icc M K,
      ∃ c : Fin P₁.n, P₁.lower c = zeroTime n ∧ P₁.upper c = peakTime n := by
    intro n hn
    have hzS : zeroTime n ∈ S := by
      simp only [S, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨n, hn, rfl⟩))
    have hpS : peakTime n ∈ S := by
      simp only [S, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨n, hn, rfl⟩)
    refine partition1D_ofFinset_exists_cell S h0S h1S hIcc_S hzS hpS (zeroTime_lt_peakTime n)
      fun z hzS' ↦ ?_
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hzS'
    rcases hzS' with (((rfl | rfl) | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩) | hzU
    · exact Or.inl (zeroTime_pos n).le
    · exact Or.inr (peakTime_le_one n)
    · rcases le_or_gt n m with hnm | hmn
      · exact Or.inl (zeroTime_antitone hnm)
      · exact Or.inr ((peakTime_antitone (Nat.succ_le_of_lt hmn)).trans
          (peakTime_succ_lt_zeroTime m).le)
    · rcases le_or_gt m n with hmn | hnm
      · exact Or.inr (peakTime_antitone hmn)
      · exact Or.inl ((peakTime_antitone (Nat.succ_le_of_lt hnm)).trans
          (peakTime_succ_lt_zeroTime n).le)
    · exact Or.inr
        ((peakTime_antitone (Finset.mem_Icc.mp hn).1).trans (U.pointSet_subset_Icc hzU).1)
  exact ⟨P₁, M, K, hMK, hP₁_strict, hP₁_mesh, hcells, hsum_gt⟩

private theorem sum_peakZero_cells_ge {P₁ : Partition1D 0 1} {M K : ℕ} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hcells : ∀ n ∈ Finset.Icc M K,
      ∃ c : Fin P₁.n, P₁.lower c = zeroTime n ∧ P₁.upper c = peakTime n) :
    ∑ n ∈ Finset.Icc M K, c₀ * (peakPhase n * Real.log (2 + peakPhase n))⁻¹ ≤
      ∑ c1 : Fin P₁.n,
        if h : ∃ n ∈ Finset.Icc M K, P₁.lower c1 = zeroTime n ∧ P₁.upper c1 = peakTime n then
          c₀ * (peakPhase h.choose * Real.log (2 + peakPhase h.choose))⁻¹
        else 0 := by
  classical
  choose cell_of hcell_of using hcells
  have huniq : ∀ {n₁ n₂ : ℕ}, zeroTime n₁ = zeroTime n₂ → n₁ = n₂ := by
    intro n₁ n₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (zeroTime_lt_peakTime n₂).trans
        ((peakTime_antitone (Nat.succ_le_of_lt hlt)).trans_lt (peakTime_succ_lt_zeroTime n₁))
      linarith
    · have := (zeroTime_lt_peakTime n₁).trans
        ((peakTime_antitone (Nat.succ_le_of_lt hgt)).trans_lt (peakTime_succ_lt_zeroTime n₂))
      linarith
  have hP₁_pos : 0 < P₁.n := P₁.pos_of_lt zero_lt_one
  let cellOf : ℕ → Fin P₁.n := fun n ↦
    if hn : n ∈ Finset.Icc M K then cell_of n hn else ⟨0, hP₁_pos⟩
  have hcellOf_spec : ∀ {n : ℕ} (hn : n ∈ Finset.Icc M K),
      P₁.lower (cellOf n) = zeroTime n ∧ P₁.upper (cellOf n) = peakTime n := fun hn ↦ by
    simp only [cellOf, hn, ↓reduceDIte]
    exact hcell_of _ hn
  have hsum_eq :
      ∑ n ∈ Finset.Icc M K, c₀ * (peakPhase n * Real.log (2 + peakPhase n))⁻¹ =
        ∑ c1 ∈ (Finset.Icc M K).image cellOf,
          if h : ∃ n ∈ Finset.Icc M K, P₁.lower c1 = zeroTime n ∧ P₁.upper c1 = peakTime n then
            c₀ * (peakPhase h.choose * Real.log (2 + peakPhase h.choose))⁻¹
          else 0 := by
    refine Finset.sum_bij (fun n _ ↦ cellOf n) (fun _ hn ↦ Finset.mem_image_of_mem cellOf hn)
      (fun n₁ hn₁ n₂ hn₂ heq ↦ huniq (by
        rw [← (hcellOf_spec hn₁).1, ← (hcellOf_spec hn₂).1, heq]))
      (fun c1 hc1 ↦ by
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hc1
        exact ⟨n, hn, rfl⟩)
      (fun n hn ↦ by
        have hex : ∃ m ∈ Finset.Icc M K,
            P₁.lower (cellOf n) = zeroTime m ∧ P₁.upper (cellOf n) = peakTime m :=
          ⟨n, hn, hcellOf_spec hn⟩
        simp only [hex, ↓reduceDIte]
        rw [huniq ((hex.choose_spec.2.1).symm.trans (hcellOf_spec hn).1)])
  rw [hsum_eq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c1 _ _ ↦ ?_
  by_cases hex : ∃ n ∈ Finset.Icc M K, P₁.lower c1 = zeroTime n ∧ P₁.upper c1 = peakTime n
  · simp only [hex, ↓reduceDIte]
    have hl : 0 < Real.log (2 + peakPhase hex.choose) :=
      Real.log_pos (by linarith [peakPhase_pos hex.choose])
    have hp := peakPhase_pos hex.choose
    positivity
  · simp only [hex, ↓reduceDIte, le_rfl]

private theorem oscPrim_eq_peakInv_of_eq (n : ℕ) {b : ℝ} (hb : b = peakTime n) :
    TauCeti.BoxIntegral.Examples.oscillatoryPrimitive b = (peakPhase n)⁻¹ := by
  subst hb
  exact oscillatoryPrimitive_peakTime n

private theorem invLog_sub_invLog_of_eq (n : ℕ) {a b : ℝ} (ha : a = zeroTime n)
    (hb : b = peakTime n) :
    oscillatoryInvLog b - oscillatoryInvLog a = (Real.log (2 + peakPhase n))⁻¹ := by
  subst ha hb
  rw [oscillatoryInvLog_peakTime, oscillatoryInvLog_zeroTime, sub_zero]

private theorem oscPrim_invLog_cell_eq (n : ℕ) {a b : ℝ} (ha : a = zeroTime n)
    (hb : b = peakTime n) :
    (TauCeti.BoxIntegral.Examples.oscillatoryPrimitive b -
        TauCeti.BoxIntegral.Examples.oscillatoryPrimitive a) *
      (oscillatoryInvLog b - oscillatoryInvLog a) =
    (peakPhase n * Real.log (2 + peakPhase n))⁻¹ := by
  subst ha hb
  rw [oscillatoryPrimitive_peakTime, oscillatoryPrimitive_zeroTime,
    oscillatoryInvLog_peakTime, oscillatoryInvLog_zeroTime, sub_zero, sub_zero, ← mul_inv]

/-- Non-existence of the weighted bivariate oriented Riemann-Stieltjes integral
`∫_0^1 oscillatorySnd2D(x) * w(x) d(x_0 * oscillatoryInvLog(x_1))` for every uniformly positive
weight `w` on `[0, 1]^2`. -/
theorem not_exists_hasOrientedRSIntegral_oscillatorySnd2D_mul_invLog
    {w : (Fin 2 → ℝ) → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hw : ∀ x ∈ hyperrect (0 : Fin 2 → ℝ) 1, c₀ ≤ w x) :
    ¬ ∃ I, HasOrientedRSIntegral (fun x ↦ oscillatorySnd2D x * w x)
      (fun x ↦ x 0 * oscillatoryInvLog (x 1)) 0 1 I := by
  rintro ⟨I, hI⟩
  have hle : ∀ m : Fin 2, (0 : Fin 2 → ℝ) m ≤ (1 : Fin 2 → ℝ) m := fun _ ↦ zero_le_one
  rw [hasOrientedRSIntegral_of_le_iff hle, hasRestrictedRSIntegral_def] at hI
  have huniv : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨_, hlim⟩ := (hasSubRestrictedRSIntegral_of_nonempty_iff huniv).mp hI
  obtain ⟨δ, hδ_pos, hP_lim⟩ := hlim (1 / 2) (by norm_num)
  obtain ⟨QP, hQP_strict, hQP_mesh⟩ := GridPartition.exists_strict_mesh_lt
    (s := (0 : Fin 1 → ℝ)) (t := (1 : Fin 1 → ℝ)) (fun _ ↦ zero_le_one) hδ_pos
  let P₀ : Partition1D 0 1 := QP 0
  have hP₀_strict : IsStrictPartition1D P₀ := (isStrictGridPartition_iff.mp hQP_strict) 0
  have hP₀_mesh : P₀.mesh < δ := (QP.coord_mesh_le 0).trans_lt hQP_mesh
  obtain ⟨P₁, M, K, _, hP₁_strict, hP₁_mesh, hcells, hsum_gt⟩ :=
    exists_strictPartition1D_peakZero_gap (1 / c₀) hδ_pos
  let P : SubGridPartition (Finset.univ : Finset (Fin 2)) 0 1 :=
    fun m ↦ if m.1 = 0 then P₀ else P₁
  have hP_strict : IsStrictSubGridPartition P := by
    rw [isStrictSubGridPartition_iff]
    intro m; fin_cases m
    · exact hP₀_strict
    · exact hP₁_strict
  have hP_mesh : P.mesh < δ := by
    have hle_m : P.mesh ≤ max P₀.mesh P₁.mesh := by
      rw [P.mesh_le_iff (le_max_of_le_right P₁.mesh_nonneg)]
      intro m; fin_cases m
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact hle_m.trans_lt (max_lt hP₀_mesh hP₁_mesh)
  let m0 : ↥(Finset.univ : Finset (Fin 2)) := ⟨0, Finset.mem_univ 0⟩
  let m1 : ↥(Finset.univ : Finset (Fin 2)) := ⟨1, Finset.mem_univ 1⟩
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ oscillatorySnd2D x * w x
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * oscillatoryInvLog (x 1)
  classical
  let τ_plus : ∀ m : ↥(Finset.univ : Finset (Fin 2)), Fin (P m).n → ℝ := fun m k ↦
    if m.1 = 0 then (P m).lower k
    else if ∃ n ∈ Finset.Icc M K, (P m).lower k = zeroTime n ∧ (P m).upper k = peakTime n
      then (P m).upper k else (P m).lower k
  let τ_minus : ∀ m : ↥(Finset.univ : Finset (Fin 2)), Fin (P m).n → ℝ := fun m k ↦
    (P m).lower k
  have hvalid_plus : IsValidProdSubTag P τ_plus := isValidProdSubTag_iff.mpr fun m k ↦ by
    dsimp only [τ_plus]
    split_ifs <;>
      first | exact ⟨le_rfl, (P m).lower_le_upper k⟩ | exact ⟨(P m).lower_le_upper k, le_rfl⟩
  have hb_plus := hP_lim P hP_strict hP_mesh τ_plus hvalid_plus
  have hb_minus := hP_lim P hP_strict hP_mesh τ_minus (isValidProdSubTag_lower P)
  have hdiff_lt : subProdRSSum Finset.univ g f 1 P τ_plus -
      subProdRSSum Finset.univ g f 1 P τ_minus < 1 := by
    have htri := abs_sub_le (subProdRSSum Finset.univ g f 1 P τ_plus) I
      (subProdRSSum Finset.univ g f 1 P τ_minus)
    have hle_abs := le_abs_self (subProdRSSum Finset.univ g f 1 P τ_plus -
      subProdRSSum Finset.univ g f 1 P τ_minus)
    rw [abs_sub_comm I (subProdRSSum Finset.univ g f 1 P τ_minus)] at htri
    linarith
  have hf_inc : ∀ c : P.Idx,
      subRectIncrement Finset.univ f (P.cellLower c 1) (P.cellUpper c 1) 1 =
        (P₀.upper (c m0) - P₀.lower (c m0)) *
          (oscillatoryInvLog (P₁.upper (c m1)) - oscillatoryInvLog (P₁.lower (c m1))) := by
    intro c
    rw [subRectIncrement_univ]
    let φ : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x else oscillatoryInvLog x
    have hf_prod : f = fun u : Fin 2 → ℝ ↦ ∏ i : Fin 2, φ i (u i) := by
      ext u; simp [f, φ, Fin.prod_univ_two]
    rw [hf_prod, rectIncrement_prod, Fin.prod_univ_two]
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    simp only [φ, ↓reduceIte, h10,
      P.cellLower_of_mem c 1 (Finset.mem_univ 0), P.cellUpper_of_mem c 1 (Finset.mem_univ 0),
      P.cellLower_of_mem c 1 (Finset.mem_univ 1), P.cellUpper_of_mem c 1 (Finset.mem_univ 1)]
    rfl
  let eProd : Fin P₀.n × Fin P₁.n ≃ P.Idx :=
    { toFun := fun ⟨c0, c1⟩ m ↦
        if hm : m.1 = 0 then Fin.cast (by simp [P, hm]) c0
        else Fin.cast (by
          have hm1 : m.1 = 1 := by fin_cases m <;> simp_all
          simp [P, hm1]) c1
      invFun := fun c ↦ (c m0, c m1)
      left_inv := fun ⟨c0, c1⟩ ↦ Prod.ext (by ext; simp [m0]) (by ext; simp [m1])
      right_inv := fun c ↦ funext fun m ↦ by fin_cases m <;> rfl }
  have hcell_ge : ∀ (c0 : Fin P₀.n) (c1 : Fin P₁.n),
      (if h : ∃ n ∈ Finset.Icc M K, P₁.lower c1 = zeroTime n ∧ P₁.upper c1 = peakTime n then
        c₀ * (peakPhase h.choose * Real.log (2 + peakPhase h.choose))⁻¹ *
          (P₀.upper c0 - P₀.lower c0)
      else 0) ≤
        (g (prodTagPoint P 1 τ_plus (eProd (c0, c1))) -
          g (prodTagPoint P 1 τ_minus (eProd (c0, c1)))) *
        subRectIncrement Finset.univ f (P.cellLower (eProd (c0, c1)) 1)
          (P.cellUpper (eProd (c0, c1)) 1) 1 := by
    intro c0 c1
    set c := eProd (c0, c1)
    have hcm0 : c m0 = c0 := by simp [c, eProd, m0]
    have hcm1 : c m1 = c1 := by simp [c, eProd, m1]
    rw [hf_inc c, hcm0, hcm1]
    have hp0 : prodTagPoint P 1 τ_plus c 0 = P₀.lower c0 := by
      rw [prodTagPoint_of_mem P 1 τ_plus c (Finset.mem_univ 0)]
      change τ_plus m0 (c m0) = P₀.lower c0
      simp [τ_plus, m0, hcm0, P]
    have hm0' : prodTagPoint P 1 τ_minus c 0 = P₀.lower c0 := by
      rw [prodTagPoint_of_mem P 1 τ_minus c (Finset.mem_univ 0)]
      change τ_minus m0 (c m0) = P₀.lower c0
      simp [τ_minus, m0, hcm0, P]
    have hp1 : prodTagPoint P 1 τ_plus c 1 =
        if ∃ n ∈ Finset.Icc M K, P₁.lower c1 = zeroTime n ∧ P₁.upper c1 = peakTime n
        then P₁.upper c1 else P₁.lower c1 := by
      rw [prodTagPoint_of_mem P 1 τ_plus c (Finset.mem_univ 1)]
      change τ_plus m1 (c m1) = _
      simp [τ_plus, m1, hcm1, P]
    have hm1' : prodTagPoint P 1 τ_minus c 1 = P₁.lower c1 := by
      rw [prodTagPoint_of_mem P 1 τ_minus c (Finset.mem_univ 1)]
      change τ_minus m1 (c m1) = P₁.lower c1
      simp [τ_minus, m1, hcm1, P]
    by_cases hex : ∃ n ∈ Finset.Icc M K, P₁.lower c1 = zeroTime n ∧ P₁.upper c1 = peakTime n
    · obtain ⟨_, hlow_eq, hup_eq⟩ := hex.choose_spec
      simp only [hex, ↓reduceDIte]
      have hg_minus : g (prodTagPoint P 1 τ_minus c) = 0 := by
        dsimp only [g]
        rw [oscillatorySnd2D_apply, hm1', hlow_eq, oscillatoryPrimitive_zeroTime, zero_mul]
      have hmem_box : prodTagPoint P 1 τ_plus c ∈ hyperrect (0 : Fin 2 → ℝ) 1 := by
        have h0mem : prodTagPoint P 1 τ_plus c 0 ∈ Set.Icc (0 : ℝ) 1 :=
          hp0 ▸ P₀.lower_mem_Icc c0
        have h1mem : prodTagPoint P 1 τ_plus c 1 ∈ Set.Icc (0 : ℝ) 1 := by
          rw [hp1]; simp only [hex, ↓reduceIte]; exact P₁.upper_mem_Icc c1
        rw [mem_hyperrect_iff]
        intro i; fin_cases i
        · exact h0mem
        · exact h1mem
      have hw_lb : c₀ ≤ w (prodTagPoint P 1 τ_plus c) := hw _ hmem_box
      have hg_plus : c₀ * (peakPhase hex.choose)⁻¹ ≤ g (prodTagPoint P 1 τ_plus c) := by
        dsimp only [g]
        rw [oscillatorySnd2D_apply, hp1]
        simp only [hex, ↓reduceIte]
        have hprim := oscPrim_eq_peakInv_of_eq hex.choose hup_eq
        rw [hprim, mul_comm c₀]
        exact mul_le_mul_of_nonneg_left hw_lb (inv_pos.mpr (peakPhase_pos hex.choose)).le
      have hlog_inv_eq : oscillatoryInvLog (P₁.upper c1) - oscillatoryInvLog (P₁.lower c1) =
          (Real.log (2 + peakPhase hex.choose))⁻¹ :=
        invLog_sub_invLog_of_eq hex.choose hlow_eq hup_eq
      rw [hg_minus, sub_zero, hlog_inv_eq]
      have hpos_rhs :
          0 ≤ (P₀.upper c0 - P₀.lower c0) * (Real.log (2 + peakPhase hex.choose))⁻¹ := by
        have h0 : 0 ≤ P₀.upper c0 - P₀.lower c0 := sub_nonneg.mpr (P₀.lower_le_upper c0)
        have h1 : 0 < Real.log (2 + peakPhase hex.choose) :=
          Real.log_pos (by linarith [peakPhase_pos hex.choose])
        positivity
      calc
        c₀ * (peakPhase hex.choose * Real.log (2 + peakPhase hex.choose))⁻¹ *
            (P₀.upper c0 - P₀.lower c0) =
          (c₀ * (peakPhase hex.choose)⁻¹) *
            ((P₀.upper c0 - P₀.lower c0) * (Real.log (2 + peakPhase hex.choose))⁻¹) := by
          rw [mul_inv]; ring
        _ ≤ g (prodTagPoint P 1 τ_plus c) *
            ((P₀.upper c0 - P₀.lower c0) * (Real.log (2 + peakPhase hex.choose))⁻¹) :=
          mul_le_mul_of_nonneg_right hg_plus hpos_rhs
    · simp only [hex, ↓reduceDIte]
      have hpt_eq : prodTagPoint P 1 τ_plus c = prodTagPoint P 1 τ_minus c := by
        ext i; fin_cases i
        · exact hp0.trans hm0'.symm
        · have h1eq : prodTagPoint P 1 τ_plus c 1 = prodTagPoint P 1 τ_minus c 1 := by
            rw [hp1, hm1']; simp only [hex, ↓reduceIte]
          exact h1eq
      rw [hpt_eq, sub_self, zero_mul]
  have hsum_ge : 1 < subProdRSSum Finset.univ g f 1 P τ_plus -
      subProdRSSum Finset.univ g f 1 P τ_minus := by
    rw [subProdRSSum_def, subProdRSSum_def, subRSSum_def, subRSSum_def, ← Finset.sum_sub_distrib,
      ← Equiv.sum_comp eProd, Fintype.sum_prod_type]
    have hstep1 : ∑ c0 : Fin P₀.n, ∑ c1 : Fin P₁.n,
          (if h : ∃ n ∈ Finset.Icc M K, P₁.lower c1 = zeroTime n ∧ P₁.upper c1 = peakTime n then
            c₀ * (peakPhase h.choose * Real.log (2 + peakPhase h.choose))⁻¹ *
              (P₀.upper c0 - P₀.lower c0)
          else 0) ≤
        ∑ c0 : Fin P₀.n, ∑ c1 : Fin P₁.n,
          (g (prodTagPoint P 1 τ_plus (eProd (c0, c1))) *
              subRectIncrement Finset.univ f (P.cellLower (eProd (c0, c1)) 1)
                (P.cellUpper (eProd (c0, c1)) 1) 1 -
            g (prodTagPoint P 1 τ_minus (eProd (c0, c1))) *
              subRectIncrement Finset.univ f (P.cellLower (eProd (c0, c1)) 1)
                (P.cellUpper (eProd (c0, c1)) 1) 1) := by
      refine Finset.sum_le_sum fun c0 _ ↦ Finset.sum_le_sum fun c1 _ ↦ ?_
      simpa [sub_mul] using hcell_ge c0 c1
    have hfactor : (∑ c0 : Fin P₀.n, ∑ c1 : Fin P₁.n,
          (if h : ∃ n ∈ Finset.Icc M K, P₁.lower c1 = zeroTime n ∧ P₁.upper c1 = peakTime n then
            c₀ * (peakPhase h.choose * Real.log (2 + peakPhase h.choose))⁻¹ *
              (P₀.upper c0 - P₀.lower c0)
          else 0)) =
        ∑ c1 : Fin P₁.n,
          (if h : ∃ n ∈ Finset.Icc M K, P₁.lower c1 = zeroTime n ∧ P₁.upper c1 = peakTime n then
            c₀ * (peakPhase h.choose * Real.log (2 + peakPhase h.choose))⁻¹
          else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c1 _ ↦ ?_
      by_cases hex : ∃ n ∈ Finset.Icc M K, P₁.lower c1 = zeroTime n ∧ P₁.upper c1 = peakTime n
      · simp only [hex, ↓reduceDIte, ← Finset.mul_sum]
        have hsum0 : (∑ c0 : Fin P₀.n, (P₀.upper c0 - P₀.lower c0)) = 1 := by
          have hcd := P₀.sum_coordDiff (N := 1) 0 (fun x ↦ x 0) 0
          simpa only [coordDiff_apply, Function.update_self, sub_zero] using hcd
        rw [hsum0, mul_one]
      · simp only [hex, ↓reduceDIte, Finset.sum_const_zero]
    have hbij := sum_peakZero_cells_ge c₀ hc₀ hcells
    have hgt1 : 1 < ∑ n ∈ Finset.Icc M K, c₀ * (peakPhase n * Real.log (2 + peakPhase n))⁻¹ := by
      rw [← Finset.mul_sum]
      have hmul := mul_lt_mul_of_pos_left hsum_gt hc₀
      rwa [mul_one_div_cancel hc₀.ne'] at hmul
    linarith
  linarith

/-- Non-existence of the `{0}ᶜ` (`= {1}`) sub-grid integral of `oscillatorySnd2D` with respect to
`x ↦ oscillatoryInvLog (x 1)` on `[0, 1]^2` for every anchor `z : Fin 2 → ℝ`. -/
theorem not_exists_hasOrientedSubRSIntegral_compl_oscillatorySnd2D_invLog (z : Fin 2 → ℝ) :
    ¬ ∃ I, HasOrientedSubRSIntegral ({0}ᶜ : Finset (Fin 2))
      oscillatorySnd2D (fun x ↦ oscillatoryInvLog (x 1)) 0 1 z I := by
  rintro ⟨I, hI⟩
  have hcomp : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
  rw [hcomp] at hI
  have hle : ∀ m ∈ ({1} : Finset (Fin 2)), (0 : Fin 2 → ℝ) m ≤ (1 : Fin 2 → ℝ) m :=
    fun _ _ ↦ zero_le_one
  rw [hasOrientedSubRSIntegral_of_le_iff hle] at hI
  have hne : ({1} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 1
  obtain ⟨_, hlim⟩ := (hasSubRestrictedRSIntegral_of_nonempty_iff hne).mp hI
  obtain ⟨δ, hδ_pos, hP_lim⟩ := hlim (1 / 2) (by norm_num)
  obtain ⟨P₁, M, K, _, hP₁_strict, hP₁_mesh, hcells, hsum_gt⟩ :=
    exists_strictPartition1D_peakZero_gap 1 hδ_pos
  let P : SubGridPartition ({1} : Finset (Fin 2)) 0 1 := fun _ ↦ P₁
  have hP_strict : IsStrictSubGridPartition P :=
    isStrictSubGridPartition_iff.mpr fun _ ↦ hP₁_strict
  have hP_mesh : P.mesh < δ := by
    refine lt_of_le_of_lt ?_ hP₁_mesh
    rw [P.mesh_le_iff P₁.mesh_nonneg]
    intro _; exact le_rfl
  let m1 : ↥({1} : Finset (Fin 2)) := ⟨1, Finset.mem_singleton_self 1⟩
  let g : (Fin 2 → ℝ) → ℝ := oscillatorySnd2D
  let f₀ : (Fin 2 → ℝ) → ℝ := fun x ↦ oscillatoryInvLog (x 1)
  classical
  let τ_plus : ∀ m : ↥({1} : Finset (Fin 2)), Fin (P m).n → ℝ := fun m k ↦
    if ∃ n ∈ Finset.Icc M K, (P m).lower k = zeroTime n ∧ (P m).upper k = peakTime n
      then (P m).upper k else (P m).lower k
  let τ_minus : ∀ m : ↥({1} : Finset (Fin 2)), Fin (P m).n → ℝ := fun m k ↦ (P m).lower k
  have hvalid_plus : IsValidProdSubTag P τ_plus := isValidProdSubTag_iff.mpr fun m k ↦ by
    dsimp only [τ_plus]
    split_ifs <;>
      first | exact ⟨le_rfl, (P m).lower_le_upper k⟩ | exact ⟨(P m).lower_le_upper k, le_rfl⟩
  have hb_plus := hP_lim P hP_strict hP_mesh τ_plus hvalid_plus
  have hb_minus := hP_lim P hP_strict hP_mesh τ_minus (isValidProdSubTag_lower P)
  have hdiff_lt : subProdRSSum {1} g f₀ z P τ_plus -
      subProdRSSum {1} g f₀ z P τ_minus < 1 := by
    have htri := abs_sub_le (subProdRSSum {1} g f₀ z P τ_plus) I
      (subProdRSSum {1} g f₀ z P τ_minus)
    have hle_abs := le_abs_self (subProdRSSum {1} g f₀ z P τ_plus -
      subProdRSSum {1} g f₀ z P τ_minus)
    rw [abs_sub_comm I (subProdRSSum {1} g f₀ z P τ_minus)] at htri
    linarith
  let e1 : Fin P₁.n ≃ P.Idx :=
    { toFun := fun k _ ↦ k
      invFun := fun c ↦ c m1
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ funext fun m ↦ by
        have hm1 : m = m1 := Subtype.ext (Finset.mem_singleton.mp m.2)
        subst hm1; rfl }
  have hcell_ge : ∀ c1 : Fin P₁.n,
      (if h : ∃ n ∈ Finset.Icc M K, P₁.lower c1 = zeroTime n ∧ P₁.upper c1 = peakTime n then
        (peakPhase h.choose * Real.log (2 + peakPhase h.choose))⁻¹
      else 0) ≤
        (g (prodTagPoint P z τ_plus (e1 c1)) - g (prodTagPoint P z τ_minus (e1 c1))) *
          subRectIncrement {1} f₀ (P.cellLower (e1 c1) z) (P.cellUpper (e1 c1) z) z := by
    intro c1
    set c := e1 c1
    have hinc : subRectIncrement {1} f₀ (P.cellLower c z) (P.cellUpper c z) z =
        oscillatoryInvLog (P₁.upper c1) - oscillatoryInvLog (P₁.lower c1) := by
      rw [subRectIncrement_singleton, coordDiff_apply]
      simp [f₀, P, e1, c]
    have hp1 : prodTagPoint P z τ_plus c 1 =
        if ∃ n ∈ Finset.Icc M K, P₁.lower c1 = zeroTime n ∧ P₁.upper c1 = peakTime n
        then P₁.upper c1 else P₁.lower c1 := by
      rw [prodTagPoint_of_mem P z τ_plus c (Finset.mem_singleton_self 1)]
      rfl
    have hm1' : prodTagPoint P z τ_minus c 1 = P₁.lower c1 := by
      rw [prodTagPoint_of_mem P z τ_minus c (Finset.mem_singleton_self 1)]
      rfl
    rw [hinc]
    by_cases hex : ∃ n ∈ Finset.Icc M K, P₁.lower c1 = zeroTime n ∧ P₁.upper c1 = peakTime n
    · obtain ⟨_, hlow_eq, hup_eq⟩ := hex.choose_spec
      simp only [hex, ↓reduceDIte]
      dsimp only [g]
      rw [oscillatorySnd2D_apply, oscillatorySnd2D_apply, hp1, hm1']
      simp only [hex, ↓reduceIte]
      exact (oscPrim_invLog_cell_eq hex.choose hlow_eq hup_eq).ge
    · simp only [hex, ↓reduceDIte]
      have h1eq : g (prodTagPoint P z τ_plus c) = g (prodTagPoint P z τ_minus c) := by
        dsimp only [g]
        rw [oscillatorySnd2D_apply, oscillatorySnd2D_apply, hp1, hm1']
        simp only [hex, ↓reduceIte]
      rw [h1eq, sub_self, zero_mul]
  have hsum_ge : 1 < subProdRSSum {1} g f₀ z P τ_plus - subProdRSSum {1} g f₀ z P τ_minus := by
    rw [subProdRSSum_def, subProdRSSum_def, subRSSum_def, subRSSum_def, ← Finset.sum_sub_distrib,
      ← Equiv.sum_comp e1]
    have hstep1 : ∑ c1 : Fin P₁.n,
          (if h : ∃ n ∈ Finset.Icc M K, P₁.lower c1 = zeroTime n ∧ P₁.upper c1 = peakTime n then
            (peakPhase h.choose * Real.log (2 + peakPhase h.choose))⁻¹
          else 0) ≤
        ∑ c1 : Fin P₁.n,
          (g (prodTagPoint P z τ_plus (e1 c1)) *
              subRectIncrement {1} f₀ (P.cellLower (e1 c1) z) (P.cellUpper (e1 c1) z) z -
            g (prodTagPoint P z τ_minus (e1 c1)) *
              subRectIncrement {1} f₀ (P.cellLower (e1 c1) z) (P.cellUpper (e1 c1) z) z) := by
      refine Finset.sum_le_sum fun c1 _ ↦ ?_
      simpa [sub_mul] using hcell_ge c1
    have hbij := sum_peakZero_cells_ge 1 zero_lt_one hcells
    simp only [one_mul] at hbij
    linarith
  linarith

private theorem orientedSubBoxIntegral_singleton_zero_const {φ : (Fin 2 → ℝ) → ℝ}
    {x : Fin 2 → ℝ} {c : ℝ} (hφ : ∀ p : ({0} : Finset (Fin 2)) → ℝ,
      φ (subBoxSplice ({0} : Finset (Fin 2)) x p) = c) :
    orientedSubBoxIntegral ({0} : Finset (Fin 2)) φ 0 x x = x 0 * c := by
  have hvol_pos : MeasureTheory.volume (Set.Icc (min (0 : ℝ) (x 0)) (max 0 (x 0))) =
      ENNReal.ofReal (|x 0|) := by
    rw [Real.volume_Icc]
    congr 1
    rcases le_total 0 (x 0) with hx | hx
    · simp [min_eq_left hx, max_eq_right hx, abs_of_nonneg hx]
    · simp [min_eq_right hx, max_eq_left hx, abs_of_nonpos hx]
  have hconst_int : ∫ p in subBoxIcc ({0} : Finset (Fin 2)) (0 ⊓ x) (0 ⊔ x),
        φ (subBoxSplice ({0} : Finset (Fin 2)) x p) =
      ∫ _p in subBoxIcc ({0} : Finset (Fin 2)) (0 ⊓ x) (0 ⊔ x), c := by
    rw [subBoxIcc_def]
    exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun p _ ↦ hφ p
  have hmeas_box : volume (subBoxIcc ({0} : Finset (Fin 2)) (0 ⊓ x) (0 ⊔ x)) =
      ENNReal.ofReal (|x 0|) := by
    let e : ℝ ≃ᵐ (↥({0} : Finset (Fin 2)) → ℝ) :=
      (MeasurableEquiv.funUnique (↥({0} : Finset (Fin 2))) ℝ).symm
    have hmp : MeasurePreserving e volume volume :=
      (MeasureTheory.volume_preserving_funUnique (↥({0} : Finset (Fin 2))) ℝ).symm
    have hpre : e ⁻¹' subBoxIcc ({0} : Finset (Fin 2)) (0 ⊓ x) (0 ⊔ x) =
        Set.Icc (min 0 (x 0)) (max 0 (x 0)) := by
      ext y; simp only [Set.mem_preimage, subBoxIcc_def, Set.mem_univ_pi, Set.mem_Icc, e,
        MeasurableEquiv.funUnique_symm_apply]
      exact ⟨fun h ↦ h ⟨0, Finset.mem_singleton_self 0⟩, fun h ⟨i, hi⟩ ↦ by
        have hi0 : i = 0 := Finset.mem_singleton.mp hi; subst hi0; simpa using h⟩
    rw [← hmp.measure_preimage_emb e.measurableEmbedding, hpre, hvol_pos]
  have horig : orientationSign ({0} : Finset (Fin 2)) 0 x = if x 0 < 0 then -1 else 1 := by
    simp only [orientationSign_def]
    by_cases hx : x 0 < 0
    · have hfilt : {i ∈ ({0} : Finset (Fin 2)) | x i < 0} = {0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hx⟩⟩
      simp [hx, hfilt]
    · have hfilt : {i ∈ ({0} : Finset (Fin 2)) | x i < 0} = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
          iff_false, not_and]; rintro rfl; exact hx
      simp [hx, hfilt]
  rw [orientedSubBoxIntegral_def, subBoxSetIntegral_def, hconst_int, setIntegral_const,
    MeasureTheory.measureReal_def, hmeas_box, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
    horig]
  by_cases hx : x 0 < 0
  · simp only [hx, ↓reduceIte, abs_of_neg hx]; ring
  · simp only [hx, ↓reduceIte, abs_of_nonneg (not_lt.mp hx)]; ring

/-- Sharpness counterexample showing that continuity of `g_t` alone (even with `g` continuous,
everywhere-existing first partials, and identically zero mixed second partials in both orders) is
insufficient for Theorem 3.2, Lemma 3.4, and the `h_t`-continuity hypothesis of Theorem 3.3:
on `[0, 1]^2` with `v = {0}`, `g := oscillatorySnd2D`, `f₀ x := oscillatoryInvLog (x 1)`, and
`f x := x 0 * oscillatoryInvLog (x 1)`, all printed regularity hypotheses hold yet both sides of
Theorem 3.2 and Lemma 3.4 (and the LHS of Theorem 3.3 with `h = g, f₁ = 1, g₁ = f`) fail to exist
even in the restricted product-tag sense. -/
theorem not_exists_hasOrientedRSIntegral_theorem32_lemma34_oscillatory :
    let g : (Fin 2 → ℝ) → ℝ := oscillatorySnd2D
    let f₀ : (Fin 2 → ℝ) → ℝ := fun x ↦ oscillatoryInvLog (x 1)
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * oscillatoryInvLog (x 1)
    Continuous g ∧
      (∀ x, HasDerivAt (fun c ↦ g (Function.update x 0 c)) 0 (x 0)) ∧
      (∀ x, HasDerivAt (fun c ↦ g (Function.update x 1 c))
        (deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (x 1)) (x 1)) ∧
      (∀ x, HasDerivAt (fun c ↦ coordDeriv 0 g (Function.update x 1 c)) 0 (x 1)) ∧
      (∀ x, HasDerivAt (fun c ↦ coordDeriv 1 g (Function.update x 0 c)) 0 (x 0)) ∧
      mixedPartial (Finset.univ : Finset (Fin 2)) g = (fun _ ↦ 0) ∧
      Continuous f₀ ∧
      HasContMixedPartialsOn ({0} : Finset (Fin 2)) f Set.univ ∧
      mixedPartial ({0} : Finset (Fin 2)) f = f₀ ∧
      (fun x ↦ orientedSubBoxIntegral ({0} : Finset (Fin 2)) f₀ 0 x x) = f ∧
      (fun x ↦ orientedSubBoxIntegral ({0} : Finset (Fin 2))
        (fun r ↦ subRectIncrement ({0}ᶜ : Finset (Fin 2)) f₀ 0 x r) 0 x x) = f ∧
      (¬ ∃ I, HasOrientedRSIntegral g f 0 1 I) ∧
      (¬ ∃ I, HasUnrestrictedRSIntegral g f 0 1 I) ∧
      (∀ z : Fin 2 → ℝ, ¬ ∃ I, HasOrientedSubRSIntegral ({0}ᶜ : Finset (Fin 2))
        g (mixedPartial ({0} : Finset (Fin 2)) f) 0 1 z I) ∧
      (¬ ∃ I, HasOrientedRSIntegral g
        (fun x ↦ orientedSubBoxIntegral ({0} : Finset (Fin 2)) f₀ 0 x x) 0 1 I) ∧
      (¬ ∃ I, HasOrientedRSIntegral g
        (fun x ↦ orientedSubBoxIntegral ({0} : Finset (Fin 2))
          (fun r ↦ subRectIncrement ({0}ᶜ : Finset (Fin 2)) f₀ 0 x r) 0 x x) 0 1 I) := by
  intro g f₀ f
  have hf₀_cont : Continuous f₀ := continuous_oscillatoryInvLog.comp (continuous_apply 1)
  have hf_cont : Continuous f := (continuous_apply 0).mul hf₀_cont
  have hf_smooth : HasContMixedPartialsOn ({0} : Finset (Fin 2)) f Set.univ := by
    refine hasContMixedPartialsOn_of_family isOpen_univ Subset.rfl
      (D := fun w x ↦ if w = ∅ then f x else f₀ x) (fun _ _ ↦ rfl) (fun w _ ↦ ?_)
      (fun w hw i hi hiw x _ ↦ ?_)
    · split_ifs
      · exact hf_cont.continuousOn
      · exact hf₀_cont.continuousOn
    · have hi0 : i = 0 := Finset.mem_singleton.mp hi
      subst hi0
      have hw_empty : w = ∅ := by
        rw [Finset.subset_singleton_iff] at hw
        rcases hw with rfl | rfl
        · rfl
        · exact (hiw (Finset.mem_singleton_self 0)).elim
      subst hw_empty
      simp only [↓reduceIte, Finset.insert_ne_empty]
      have hupd : (fun c : ℝ ↦ f (Function.update x 0 c)) =
          fun c ↦ c * oscillatoryInvLog (x 1) := by
        ext c; simp [f]
      rw [hupd]
      simpa [f₀] using (hasDerivAt_id (x 0)).mul_const (oscillatoryInvLog (x 1))
  have hmp_f : mixedPartial ({0} : Finset (Fin 2)) f = f₀ := by
    ext x
    rw [mixedPartial_singleton, coordDeriv_apply]
    have hupd : (fun c : ℝ ↦ f (Function.update x 0 c)) =
        fun c ↦ c * oscillatoryInvLog (x 1) := by
      ext c; simp [f]
    rw [hupd]
    exact ((hasDerivAt_id (x 0)).mul_const (oscillatoryInvLog (x 1))).deriv.trans (by simp [f₀])
  have hbox1 : (fun x ↦ orientedSubBoxIntegral ({0} : Finset (Fin 2)) f₀ 0 x x) = f := by
    ext x
    refine orientedSubBoxIntegral_singleton_zero_const fun p ↦ ?_
    dsimp only [f₀]
    rw [subBoxSplice_def]
    have h10 : ((1 : Fin 2) ∈ ({0} : Finset (Fin 2))) ↔ False := by decide
    simp [h10]
  have hbox2 : (fun x ↦ orientedSubBoxIntegral ({0} : Finset (Fin 2))
      (fun r ↦ subRectIncrement ({0}ᶜ : Finset (Fin 2)) f₀ 0 x r) 0 x x) = f := by
    ext x
    refine orientedSubBoxIntegral_singleton_zero_const fun p ↦ ?_
    have hcomp : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
    rw [hcomp, subRectIncrement_singleton, coordDiff_apply]
    simp [f₀, Function.update_self, oscillatoryInvLog_zero]
  have hnot_or : ¬ ∃ I, HasOrientedRSIntegral g f 0 1 I := by
    have h := not_exists_hasOrientedRSIntegral_oscillatorySnd2D_mul_invLog (w := fun _ ↦ 1)
      zero_lt_one (fun _ _ ↦ le_rfl)
    have hmul : (fun x ↦ oscillatorySnd2D x * (1 : ℝ)) = g := funext fun x ↦ mul_one _
    rwa [hmul] at h
  have hnot_unr : ¬ ∃ I, HasUnrestrictedRSIntegral g f 0 1 I := fun ⟨I, hI⟩ ↦
    hnot_or ⟨I, hI.to_oriented fun _ ↦ zero_le_one⟩
  have hnot_sub : ∀ z : Fin 2 → ℝ, ¬ ∃ I, HasOrientedSubRSIntegral ({0}ᶜ : Finset (Fin 2))
      g (mixedPartial ({0} : Finset (Fin 2)) f) 0 1 z I := fun z ↦ by
    rw [hmp_f]
    exact not_exists_hasOrientedSubRSIntegral_compl_oscillatorySnd2D_invLog z
  refine ⟨continuous_oscillatorySnd2D, hasDerivAt_oscillatorySnd2D_zero,
    hasDerivAt_oscillatorySnd2D_one, hasDerivAt_coordDeriv_zero_oscillatorySnd2D,
    hasDerivAt_coordDeriv_one_oscillatorySnd2D, mixedPartial_univ_oscillatorySnd2D, hf₀_cont,
    hf_smooth, hmp_f, hbox1, hbox2, hnot_or, hnot_unr, hnot_sub, ?_, ?_⟩
  · simpa [hbox1] using hnot_or
  · simpa [hbox2] using hnot_or

/-- Sharpness counterexamples showing continuity of `f_t` alone fails Theorem 3.3 (even when
`f_t = 0` and `h_t = 0` everywhere, both LHS and RHS integrability along `u = {1}` and the
equality fail) and fails Section 3.2 / Remark 3.7 (non-integrability of `f_{t_1}` over both
`hypertriangleSub {1} ![0, 1]` and `boundingSubCube {1} ![0, 1]`). -/
theorem not_integrable_theorem33_section32_oscillatorySnd2D :
    let f : (Fin 2 → ℝ) → ℝ := oscillatorySnd2D
    let g : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
    let h : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
    let t01 : Fin 2 → ℝ := ![0, 1]
    mixedPartial (Finset.univ : Finset (Fin 2)) f = (fun _ ↦ 0) ∧
      ¬ IntegrableOn (fun p : ({1} : Finset (Fin 2)) → ℝ ↦
        subRSIntegral ({1}ᶜ : Finset (Fin 2))
          (fun r ↦ h r * mixedPartial ({1} : Finset (Fin 2)) f r) g 0 1
          (subBoxSplice ({1} : Finset (Fin 2)) 1 p))
        (subBoxIcc ({1} : Finset (Fin 2)) 0 1) ∧
      rsIntegral h (fun r ↦ f r * g r) 0 1 ≠
        ∑ u : Finset (Fin 2), mixedRSIntegral u (fun r ↦ h r * mixedPartial u f r) g 0 1 ∧
      ¬ IntegrableOn (fun u : ({1} : Finset (Fin 2)) → ℝ ↦
        mixedPartial ({1} : Finset (Fin 2)) f (subEmbed ({1} : Finset (Fin 2)) u t01) * 1)
        (hypertriangleSub ({1} : Finset (Fin 2)) t01) ∧
      ¬ IntegrableOn (fun u : ({1} : Finset (Fin 2)) → ℝ ↦
        mixedPartial ({1} : Finset (Fin 2)) f (subEmbed ({1} : Finset (Fin 2)) u t01) * 1)
        (boundingSubCube ({1} : Finset (Fin 2)) t01) := by
  intro f g h t01
  have hnot_1 : ¬ IntegrableOn
      (fun p : ({1} : Finset (Fin 2)) → ℝ ↦
        mixedPartial ({1} : Finset (Fin 2)) oscillatorySnd2D (subBoxSplice {1} 1 p))
      (subBoxIcc ({1} : Finset (Fin 2)) 0 1) :=
    not_integrable_mixedPartial_singleton_oscillatorySnd2D.2.2.2.1
  have hinner_eq : ∀ p : ({1} : Finset (Fin 2)) → ℝ,
      subRSIntegral ({1}ᶜ : Finset (Fin 2))
          (fun r ↦ h r * mixedPartial ({1} : Finset (Fin 2)) f r) g 0 1
          (subBoxSplice ({1} : Finset (Fin 2)) 1 p) =
        mixedPartial ({1} : Finset (Fin 2)) oscillatorySnd2D (subBoxSplice {1} 1 p) := by
    intro p
    let z := subBoxSplice ({1} : Finset (Fin 2)) 1 p
    have hcomp : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide
    have hconst_fn : (fun r ↦ h r * mixedPartial ({1} : Finset (Fin 2)) f r) =
        fun r ↦ deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (r 1) := by
      ext r
      simp only [h, one_mul, f, mixedPartial_singleton, coordDeriv_apply]
      have hupd : (fun c' : ℝ ↦ oscillatorySnd2D (Function.update r 1 c')) =
          TauCeti.BoxIntegral.Examples.oscillatoryPrimitive := by ext c'; simp
      rw [hupd]
    have hconst_pt : ∀ r, h r * mixedPartial ({1} : Finset (Fin 2)) f r =
        deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (r 1) :=
      fun r ↦ congrFun hconst_fn r
    have hsub_val : HasOrientedSubRSIntegral ({1}ᶜ : Finset (Fin 2))
        (fun r ↦ h r * mixedPartial ({1} : Finset (Fin 2)) f r) g 0 1 z
        (deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (z 1)) := by
      rw [hcomp]
      have hle0 : ∀ m ∈ ({0} : Finset (Fin 2)), (0 : Fin 2 → ℝ) m ≤ (1 : Fin 2 → ℝ) m :=
        fun _ _ ↦ zero_le_one
      rw [hasOrientedSubRSIntegral_of_le_iff hle0]
      have h1 := hasSubUnrestrictedRSIntegral_one ({0} : Finset (Fin 2)) g
        (s := 0) (t := 1) z hle0
      have hconst := (h1.const_mul_left
        (deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (z 1))).to_restricted
      have hinc : subRectIncrement ({0} : Finset (Fin 2)) g 0 1 z = 1 := by
        rw [subRectIncrement_singleton, coordDiff_apply]
        simp [g, Function.update_self]
      rw [hinc, mul_one] at hconst
      have hne0 : ({0} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
      rw [hasSubRestrictedRSIntegral_of_nonempty_iff hne0] at hconst ⊢
      refine ⟨hconst.1, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hP⟩ := hconst.2 ε hε
      refine ⟨δ, hδ, fun P hPs hPm τ hτ ↦ ?_⟩
      have hsum_eq : subProdRSSum {0}
          (fun r ↦ h r * mixedPartial ({1} : Finset (Fin 2)) f r) g z P τ =
          subProdRSSum {0}
            (fun _ ↦ deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (z 1)) g z P τ := by
        rw [subProdRSSum_def, subProdRSSum_def, subRSSum_def, subRSSum_def]
        refine Finset.sum_congr rfl fun cell _ ↦ congrArg (· * _) ?_
        have h1_notMem : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
        have hpt1 : prodTagPoint P z τ cell 1 = z 1 := prodTagPoint_of_notMem P z τ cell h1_notMem
        rw [hconst_pt, hpt1]
      rw [hsum_eq]
      exact hP P hPs hPm τ hτ
    have hmp_p : mixedPartial ({1} : Finset (Fin 2)) oscillatorySnd2D z =
        deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (z 1) := by
      rw [mixedPartial_singleton, coordDeriv_apply]
      have hupd : (fun c' : ℝ ↦ oscillatorySnd2D (Function.update z 1 c')) =
          TauCeti.BoxIntegral.Examples.oscillatoryPrimitive := by ext c'; simp
      rw [hupd]
    rw [hsub_val.subRSIntegral_eq, hmp_p]
  have hnot_int_lhs : ¬ IntegrableOn (fun p : ({1} : Finset (Fin 2)) → ℝ ↦
      subRSIntegral ({1}ᶜ : Finset (Fin 2))
        (fun r ↦ h r * mixedPartial ({1} : Finset (Fin 2)) f r) g 0 1
        (subBoxSplice ({1} : Finset (Fin 2)) 1 p))
      (subBoxIcc ({1} : Finset (Fin 2)) 0 1) := by
    have hfn : (fun p : ({1} : Finset (Fin 2)) → ℝ ↦
        subRSIntegral ({1}ᶜ : Finset (Fin 2))
          (fun r ↦ h r * mixedPartial ({1} : Finset (Fin 2)) f r) g 0 1
          (subBoxSplice ({1} : Finset (Fin 2)) 1 p)) =
        fun p : ({1} : Finset (Fin 2)) → ℝ ↦
          mixedPartial ({1} : Finset (Fin 2)) oscillatorySnd2D (subBoxSplice {1} 1 p) :=
      funext hinner_eq
    rw [hfn]
    exact hnot_1
  have hlhs_val : rsIntegral h (fun r ↦ f r * g r) 0 1 = Real.sin 1 := by
    have h1 := hasOrientedRSIntegral_one (fun r ↦ f r * g r) 0 1
    have hinc : rectIncrement (fun r ↦ f r * g r) 0 1 = Real.sin 1 := by
      let φ : Fin 2 → ℝ → ℝ := fun i x ↦
        if i = 0 then x else TauCeti.BoxIntegral.Examples.oscillatoryPrimitive x
      have hprod : (fun r ↦ f r * g r) = fun r ↦ ∏ i : Fin 2, φ i (r i) := by
        ext r; simp [f, g, φ, Fin.prod_univ_two, mul_comm]
      rw [hprod, rectIncrement_prod, Fin.prod_univ_two]
      simp [φ, TauCeti.BoxIntegral.Examples.oscillatoryPrimitive_zero,
        TauCeti.BoxIntegral.Examples.oscillatoryPrimitive_one]
    rw [h1.rsIntegral_eq, hinc]
  have hrhs_val : (∑ u : Finset (Fin 2),
      mixedRSIntegral u (fun r ↦ h r * mixedPartial u f r) g 0 1) = 0 := by
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    have h01 : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
    have h0_zero : mixedPartial ({0} : Finset (Fin 2)) f = fun _ ↦ 0 := by
      ext r; rw [mixedPartial_singleton, coordDeriv_apply]
      exact (hasDerivAt_oscillatorySnd2D_zero r).deriv
    have hm_empty : mixedRSIntegral ∅ (fun r ↦ h r * mixedPartial ∅ f r) g 0 1 = 0 := by
      rw [mixedRSIntegral_empty]
      have hz := hasOrientedRSIntegral_zero_of_indep (1 : Fin 2)
        (fun r ↦ h r * mixedPartial ∅ f r) (f := g) (fun x c ↦ by simp [g]) 0 1
      exact hz.rsIntegral_eq
    have hm_zero : ∀ {u : Finset (Fin 2)}, mixedPartial u f = (fun _ ↦ 0) →
        mixedRSIntegral u (fun r ↦ h r * mixedPartial u f r) g 0 1 = 0 := by
      intro u hu
      rw [mixedRSIntegral_def, orientedSubBoxIntegral_def, subBoxSetIntegral_def]
      have hfn0 : ∀ z : Fin 2 → ℝ,
          subRSIntegral uᶜ (fun r ↦ h r * mixedPartial u f r) g 0 1 z = 0 := fun z ↦ by
        have hconst : (fun r ↦ h r * mixedPartial u f r) = fun _ ↦ 0 := by
          ext r; simp [hu]
        rw [hconst]
        by_cases huc : uᶜ = ∅
        · rw [huc, subRSIntegral_empty]; simp
        · have h1 := hasOrientedSubRSIntegral_one uᶜ g 0 1 z
          simpa using (h1.const_mul_left 0).subRSIntegral_eq
      simp only [hfn0, integral_zero, mul_zero]
    have hm_one : mixedRSIntegral ({1} : Finset (Fin 2))
        (fun r ↦ h r * mixedPartial ({1} : Finset (Fin 2)) f r) g 0 1 = 0 := by
      rw [mixedRSIntegral_def, orientedSubBoxIntegral_def, subBoxSetIntegral_def]
      have hinf0 : (0 : Fin 2 → ℝ) ⊓ 1 = 0 := by ext i; simp
      have hsup1 : (0 : Fin 2 → ℝ) ⊔ 1 = 1 := by ext i; simp
      rw [hinf0, hsup1, MeasureTheory.integral_undef hnot_int_lhs, mul_zero]
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hm_empty, hm_zero h0_zero,
      hm_one, hm_zero (h01 ▸ mixedPartial_univ_oscillatorySnd2D)]
    ring
  have hneq : rsIntegral h (fun r ↦ f r * g r) 0 1 ≠
      ∑ u : Finset (Fin 2), mixedRSIntegral u (fun r ↦ h r * mixedPartial u f r) g 0 1 := by
    rw [hlhs_val, hrhs_val]
    have hpos : 0 < Real.sin 1 := by
      rw [← TauCeti.BoxIntegral.Examples.oscillatoryPrimitive_one]
      exact TauCeti.BoxIntegral.Examples.oscillatoryPrimitive_one_pos
    exact hpos.ne'
  have hcs : coordSum t01 = 1 := by
    rw [coordSum_def, Fin.sum_univ_two]
    norm_num [t01]
  have hdual : dualCorner t01 = ![-1, 0] := by
    ext i
    rw [dualCorner_apply_eq_sub_coordSum, hcs]
    fin_cases i <;> norm_num [t01]
  have hdom_eq_hyp : hypertriangleSub ({1} : Finset (Fin 2)) t01 =
      subBoxIcc ({1} : Finset (Fin 2)) 0 1 := by
    ext u
    rw [hypertriangleSub_of_nonneg _ (by linarith [hcs]), mem_hypertriangleSubNonneg_iff,
      subBoxIcc_def, Set.mem_univ_pi]
    have hcomp1 : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide
    have hum : ∀ m : ({1} : Finset (Fin 2)), m = ⟨1, Finset.mem_singleton_self 1⟩ :=
      fun ⟨i, hi⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hi)
    have hsum_v : (∑ j : ({1} : Finset (Fin 2)), u j) =
        u ⟨1, Finset.mem_singleton_self 1⟩ :=
      Fintype.sum_eq_single ⟨1, Finset.mem_singleton_self 1⟩ fun m hm ↦ (hm (hum m)).elim
    have hsum_c : (∑ l ∈ ({1} : Finset (Fin 2))ᶜ, t01 l) = 0 := by
      rw [hcomp1, Finset.sum_singleton]; rfl
    rw [hsum_v, hsum_c, add_zero]
    simp only [Set.mem_Icc]
    have ht1 : t01 1 = 1 := rfl
    constructor
    · rintro ⟨hle, hsum⟩ m
      rw [hum m]
      exact ⟨hsum, (hle ⟨1, Finset.mem_singleton_self 1⟩).trans ht1.le⟩
    · intro h
      have hm1 := h ⟨1, Finset.mem_singleton_self 1⟩
      refine ⟨fun m ↦ ?_, hm1.1⟩
      rw [hum m, ht1]
      exact hm1.2
  have hdom_eq_box : boundingSubCube ({1} : Finset (Fin 2)) t01 =
      subBoxIcc ({1} : Finset (Fin 2)) 0 1 := by
    ext u
    rw [boundingSubCube_of_nonneg _ (by linarith [hcs]), Set.mem_Icc, subBoxIcc_def,
      Set.mem_univ_pi]
    have hum : ∀ m : ({1} : Finset (Fin 2)), m = ⟨1, Finset.mem_singleton_self 1⟩ :=
      fun ⟨i, hi⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hi)
    constructor
    · rintro ⟨hl, hu⟩ m
      rw [hum m]
      have hl1 := hl ⟨1, Finset.mem_singleton_self 1⟩
      have hu1 := hu ⟨1, Finset.mem_singleton_self 1⟩
      rw [subProj_apply, hdual] at hl1
      rw [subProj_apply] at hu1
      exact ⟨hl1, hu1⟩
    · intro h
      have hm1 := h ⟨1, Finset.mem_singleton_self 1⟩
      refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
      · rw [hum m, subProj_apply, hdual]; exact hm1.1
      · rw [hum m, subProj_apply]; exact hm1.2
  have hfn_sub : (fun u : ({1} : Finset (Fin 2)) → ℝ ↦
        mixedPartial ({1} : Finset (Fin 2)) f (subEmbed ({1} : Finset (Fin 2)) u t01) * 1) =
      fun p : ({1} : Finset (Fin 2)) → ℝ ↦
        mixedPartial ({1} : Finset (Fin 2)) oscillatorySnd2D (subBoxSplice {1} 1 p) := by
    ext u
    rw [mul_one, mixedPartial_singleton, coordDeriv_apply, coordDeriv_apply]
    have h1u : subEmbed ({1} : Finset (Fin 2)) u t01 1 = u ⟨1, Finset.mem_singleton_self 1⟩ :=
      subEmbed_apply_of_mem {1} u t01 (Finset.mem_singleton_self 1)
    have h1p : subBoxSplice ({1} : Finset (Fin 2)) 1 u 1 = u ⟨1, Finset.mem_singleton_self 1⟩ := by
      simp [subBoxSplice_def]
    have hupd1 : (fun c : ℝ ↦
        f (Function.update (subEmbed ({1} : Finset (Fin 2)) u t01) 1 c)) =
        TauCeti.BoxIntegral.Examples.oscillatoryPrimitive := by ext c; simp [f]
    have hupd2 : (fun c : ℝ ↦ oscillatorySnd2D (Function.update (subBoxSplice {1} 1 u) 1 c)) =
        TauCeti.BoxIntegral.Examples.oscillatoryPrimitive := by ext c; simp
    rw [hupd1, hupd2, h1u, h1p]
  have hnot_hyp : ¬ IntegrableOn (fun u : ({1} : Finset (Fin 2)) → ℝ ↦
      mixedPartial ({1} : Finset (Fin 2)) f (subEmbed ({1} : Finset (Fin 2)) u t01) * 1)
      (hypertriangleSub ({1} : Finset (Fin 2)) t01) := by
    rw [hdom_eq_hyp, hfn_sub]
    exact hnot_1
  have hnot_box : ¬ IntegrableOn (fun u : ({1} : Finset (Fin 2)) → ℝ ↦
      mixedPartial ({1} : Finset (Fin 2)) f (subEmbed ({1} : Finset (Fin 2)) u t01) * 1)
      (boundingSubCube ({1} : Finset (Fin 2)) t01) := by
    rw [hdom_eq_box, hfn_sub]
    exact hnot_1
  exact ⟨mixedPartial_univ_oscillatorySnd2D, hnot_int_lhs, hneq, hnot_hyp, hnot_box⟩

/-- Counterexample illustrating why `Lemma 4.1(b)` (`rsIntegral_expRSApprox_det`) strengthens
`$g_t$ continuous` to `HasContMixedPartialsOn Finset.univ g`: with `Θ = (1, 1)`, continuous
`G(x) = x_0 * oscillatoryInvLog(x_1)`, and `g = oscillatorySnd2D` (`g_t = 0` everywhere), the
right-hand integral `∫_0^1 g(r) exp(Θ · r) dG(r)` fails to exist. -/
theorem not_exists_hasOrientedRSIntegral_expRSApprox_det_oscillatory :
    let Θ : Fin 2 → ℝ := fun _ ↦ 1
    let g : (Fin 2 → ℝ) → ℝ := oscillatorySnd2D
    let G : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * oscillatoryInvLog (x 1)
    IsPosParam Θ ∧ Continuous G ∧ Continuous g ∧
      mixedPartial (Finset.univ : Finset (Fin 2)) g = (fun _ ↦ 0) ∧
      ¬ ∃ I, HasOrientedRSIntegral
        (fun r ↦ g r * Real.exp (∑ i, Θ i * r i)) G 0 1 I := by
  intro Θ g G
  refine ⟨isPosParam_iff.mpr fun _ ↦ zero_lt_one,
    (continuous_apply 0).mul (continuous_oscillatoryInvLog.comp (continuous_apply 1)),
    continuous_oscillatorySnd2D, mixedPartial_univ_oscillatorySnd2D, ?_⟩
  refine not_exists_hasOrientedRSIntegral_oscillatorySnd2D_mul_invLog (c₀ := 1) zero_lt_one
    fun x hx ↦ ?_
  have hnn : 0 ≤ ∑ i : Fin 2, Θ i * x i := Finset.sum_nonneg fun i _ ↦
    mul_nonneg zero_le_one (mem_hyperrect_iff.mp hx i).1
  exact Real.one_le_exp hnn

/-- Counterexample illustrating why `Lemma 4.2` (`mTheta_rsIntegral_det`) strengthens
`$g_t$ continuous` to `HasContMixedPartialsOn Finset.univ g`: with `Θ = (1, 1)`, continuous
`fY(x) = x_0 * oscillatoryInvLog(x_1)`, and `g = oscillatorySnd2D` (`g_t = 0` everywhere), the
right-hand integral `∫_0^1 g(r) exp(-Θ · r) dfY(r)` fails to exist. -/
theorem not_exists_hasOrientedRSIntegral_mTheta_det_oscillatory :
    let Θ : Fin 2 → ℝ := fun _ ↦ 1
    let g : (Fin 2 → ℝ) → ℝ := oscillatorySnd2D
    let fY : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * oscillatoryInvLog (x 1)
    IsPosParam Θ ∧ Continuous fY ∧ Continuous g ∧
      mixedPartial (Finset.univ : Finset (Fin 2)) g = (fun _ ↦ 0) ∧
      ¬ ∃ I, HasOrientedRSIntegral
        (fun r ↦ g r * Real.exp (-∑ i, Θ i * r i)) fY 0 1 I := by
  intro Θ g fY
  refine ⟨isPosParam_iff.mpr fun _ ↦ zero_lt_one,
    (continuous_apply 0).mul (continuous_oscillatoryInvLog.comp (continuous_apply 1)),
    continuous_oscillatorySnd2D, mixedPartial_univ_oscillatorySnd2D, ?_⟩
  refine not_exists_hasOrientedRSIntegral_oscillatorySnd2D_mul_invLog (c₀ := Real.exp (-2))
    (Real.exp_pos (-2)) fun x hx ↦ ?_
  have hle : ∑ i : Fin 2, Θ i * x i ≤ 2 := by
    have h0 : x 0 ≤ 1 := (mem_hyperrect_iff.mp hx 0).2
    have h1 : x 1 ≤ 1 := (mem_hyperrect_iff.mp hx 1).2
    simp only [Θ, one_mul, Fin.sum_univ_two]
    linarith
  exact Real.exp_le_exp.mpr (by linarith)

end MixedPartialRegularityErrata

end Papers.arxiv_2511_11110

end
