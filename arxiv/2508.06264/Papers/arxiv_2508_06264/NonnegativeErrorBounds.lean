module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randal E. Bryant, "Numerical Considerations
   in Weighted Model Counting", arXiv:2508.06264 (v1), https://arxiv.org/abs/2508.06264v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06264.ApproximationAndIntervals
public import Papers.arxiv_2508_06264.ExtendedRangeDouble
public import Papers.arxiv_2508_06264.WeightedModelCounting

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonnegative Weight Error Propagation and Rounding-Depth Calculus (`arXiv:2508.06264v1`)

Formalizes the nonnegative-weight rounding-error calculus and multiplicative rounding-depth bounds
of Randal E. Bryant, *Numerical Considerations in Weighted Model Counting* (`arXiv:2508.06264v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_06264.approxError_mul_le`,
  `Papers.arxiv_2508_06264.approxError_rnd_mul_le_quadratic`,
  `Papers.arxiv_2508_06264.approxError_rnd_mul_le_of_cross_le_one`,
  `Papers.arxiv_2508_06264.exists_rnBinade53_mul_approxError_gt`,
  `Papers.arxiv_2508_06264.approxError_add_pos_weighted`,
  `Papers.arxiv_2508_06264.approxError_add_le_max`,
  `Papers.arxiv_2508_06264.approxError_rnd_add_le_quadratic`,
  `Papers.arxiv_2508_06264.approxError_rnd_add_le_add_two`,
  `Papers.arxiv_2508_06264.exists_rnBinade53_add_approxError_gt`.
- `Papers.arxiv_2508_06264.HasRoundDepth`,
  `Papers.arxiv_2508_06264.hasRoundDepth_flArithEvalFrom`,
  `Papers.arxiv_2508_06264.lemma_approx_pos`,
  `Papers.arxiv_2508_06264.lemma_approx_pos_flArithEval`,
  `Papers.arxiv_2508_06264.hasRoundDepth_padVars`,
  `Papers.arxiv_2508_06264.hasRoundDepth_toSmooth`,
  `Papers.arxiv_2508_06264.hasRoundDepth_toSmoothFull`,
  `Papers.arxiv_2508_06264.ProdTree`,
  `Papers.arxiv_2508_06264.hasRoundDepth_flProdFrom`,
  `Papers.arxiv_2508_06264.lemma_approx_product`.

## Source correspondence

From `wmc-arxiv.tex` (`arXiv:2508.06264v1`):
- `\label{sect:nonneg}` (lines 627–678): `approxError_mul_le`, `approxError_rnd_mul_le_quadratic`,
  `approxError_rnd_mul_le_of_cross_le_one`, `exists_rnBinade53_mul_approxError_gt`,
  `approxError_add_pos_weighted`, `approxError_add_le_max`, `approxError_rnd_add_le_quadratic`,
  `approxError_rnd_add_le_add_two`, `exists_rnBinade53_add_approxError_gt`.
- `\label{sect:error:formula}` (`\label{lemma:approx:pos}`,
  lines 679–745): `HasRoundDepth`, `hasRoundDepth_flArithEvalFrom`, `lemma_approx_pos`,
  `lemma_approx_pos_flArithEval`, `hasRoundDepth_padVars`, `hasRoundDepth_toSmooth`,
  `hasRoundDepth_toSmoothFull`, `ProdTree`, `hasRoundDepth_flProdFrom`, `lemma_approx_product`.

## Formalization notes

1. Lines 648–655 (`arXiv:2508.06264v1`): rounding $\hat{v}\hat{w}$ adds $(s+t+1)\varepsilon^2$;
   under `rnBinade 53` at $s=2^{26}, t=2^{27}$,
   $\delta[\mathrm{rnd}(\hat{v}\hat{w}), vw] > (s+t+2)\varepsilon$
   (`exists_rnBinade53_mul_approxError_gt`), while `HasRoundDepth` proves
   `\label{lemma:approx:pos}`, and `\label{thm:approx:pos}`
   unchanged.
2. Lines 669–675 (`arXiv:2508.06264v1`): rounding $\hat{v}+\hat{w}$ adds $\max(s,t)\varepsilon^2$;
   under `rnBinade 53` at $s=t=2^{52}$,
   $\delta[\mathrm{rnd}(\hat{v}+\hat{w}), v+w] > (\max(s,t)+1)\varepsilon$
   (`exists_rnBinade53_add_approxError_gt`), while $(\max(s,t)+2)\varepsilon$ holds.
-/

public section

namespace Papers.arxiv_2508_06264

open BooleanCircuit FloatingPoint NumericalAnalysis

/-! ### Multiplication and addition error propagation with sharpness counterexamples -/

private lemma lower_mul_nonneg_sandwich {v w vHat wHat a b : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hvHat : 0 ≤ vHat) (hwHat : 0 ≤ wHat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo_v : (1 - a) * v ≤ vHat) (hlo_w : (1 - b) * w ≤ wHat) :
    (1 - (a + b)) * (v * w) ≤ vHat * wHat := by
  by_cases ha1 : 1 - a ≤ 0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hv hw))
      (mul_nonneg hvHat hwHat)
  · by_cases hb1 : 1 - b ≤ 0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hv hw))
        (mul_nonneg hvHat hwHat)
    · push Not at ha1 hb1
      have hprod := mul_le_mul hlo_v hlo_w (mul_nonneg hb1.le hw) hvHat
      have hab : 0 ≤ a * b * (v * w) := mul_nonneg (mul_nonneg ha hb) (mul_nonneg hv hw)
      linarith [show ((1 - a) * v) * ((1 - b) * w) =
        (1 - (a + b)) * (v * w) + a * b * (v * w) by ring]

/-- Unrounded nonnegative multiplication error bound: if `approxError vHat v ≤ s * ε`,
`approxError wHat w ≤ t * ε`, zeros match, and `s * t ≤ 1 / ε` with `0 < ε`, then
`approxError (vHat * wHat) (v * w) ≤ (s + t + 1) * ε`. -/
theorem approxError_mul_le {v w vHat wHat s t ε : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hvHat : 0 ≤ vHat)
    (hwHat : 0 ≤ wHat) (hs : 0 ≤ s) (ht : 0 ≤ t) (hε : 0 < ε) (herr_v : approxError vHat v ≤ s * ε)
    (herr_w : approxError wHat w ≤ t * ε) (hz_v : v = 0 ↔ vHat = 0) (hz_w : w = 0 ↔ wHat = 0)
    (hst : s * t ≤ 1 / ε) : approxError (vHat * wHat) (v * w) ≤ (s + t + 1) * ε := by
  obtain ⟨hlo_v, hhi_v⟩ := (approxError_le_iff_of_nonneg hv (mul_nonneg hs hε.le) hz_v).mp herr_v
  obtain ⟨hlo_w, hhi_w⟩ := (approxError_le_iff_of_nonneg hw (mul_nonneg ht hε.le) hz_w).mp herr_w
  have hz_vw : v * w = 0 ↔ vHat * wHat = 0 := by simp [mul_eq_zero, hz_v, hz_w]
  rw [approxError_le_iff_of_nonneg (mul_nonneg hv hw) (by positivity) hz_vw]
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hv hw))
    (lower_mul_nonneg_sandwich hv hw hvHat hwHat (mul_nonneg hs hε.le) (mul_nonneg ht hε.le)
      hlo_v hlo_w), ?_⟩
  have hprod := mul_le_mul hhi_v hhi_w hwHat (by positivity)
  have hquad : s * t * ε ^ 2 ≤ ε := by
    have := mul_le_mul_of_nonneg_right ((le_div_iff₀ hε).mp hst) hε.le; nlinarith
  have hvw : 0 ≤ v * w := mul_nonneg hv hw
  exact le_trans hprod (by nlinarith [show ((1 + s * ε) * v) * ((1 + t * ε) * w) =
    (1 + (s + t) * ε + s * t * ε ^ 2) * (v * w) by ring])

/-- Sharp quadratic rounded multiplication error bound `(s + t + 2) * ε + (s + t + 1) * ε ^ 2`
under `IsValidRounding ε rnd`, `0 < ε < 1`, and `s * t ≤ 1 / ε`. -/
theorem approxError_rnd_mul_le_quadratic {v w vHat wHat s t ε : ℝ} {rnd : ℝ → ℝ}
    (hrnd : IsValidRounding ε rnd) (hε : 0 < ε) (hε1 : ε < 1) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hvHat : 0 ≤ vHat) (hwHat : 0 ≤ wHat) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (herr_v : approxError vHat v ≤ s * ε) (herr_w : approxError wHat w ≤ t * ε)
    (hz_v : v = 0 ↔ vHat = 0) (hz_w : w = 0 ↔ wHat = 0) (hst : s * t ≤ 1 / ε) :
    approxError (rnd (vHat * wHat)) (v * w) ≤ (s + t + 2) * ε + (s + t + 1) * ε ^ 2 := by
  have hunr := approxError_mul_le hv hw hvHat hwHat hs ht hε herr_v herr_w hz_v hz_w hst
  have hz_vw : v * w = 0 ↔ vHat * wHat = 0 := by simp [mul_eq_zero, hz_v, hz_w]
  obtain ⟨hlo_p, hhi_p⟩ :=
    (approxError_le_iff_of_nonneg (mul_nonneg hv hw) (by positivity) hz_vw).mp hunr
  obtain ⟨hlo_r, hhi_r⟩ := hrnd.bounds_of_nonneg hε1 (mul_nonneg hvHat hwHat)
  rw [approxError_le_iff_of_nonneg (mul_nonneg hv hw) (by positivity)
    (hz_vw.trans (hrnd.rnd_eq_zero_iff hε1).symm)]
  refine ⟨?_, ?_⟩
  · have hlo := lower_mul_nonneg_sandwich (mul_nonneg hv hw) zero_le_one (mul_nonneg hvHat hwHat)
      (sub_nonneg.mpr hε1.le) (by positivity : 0 ≤ (s + t + 1) * ε) hε.le hlo_p (by linarith)
    rw [mul_one, mul_comm (vHat * wHat)] at hlo
    have hq : 0 ≤ (s + t + 1) * ε ^ 2 := by positivity
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hv hw))
      (le_trans hlo hlo_r)
  · calc rnd (vHat * wHat) ≤ (1 + ε) * ((1 + (s + t + 1) * ε) * (v * w)) :=
          le_trans hhi_r (mul_le_mul_of_nonneg_left hhi_p (by positivity))
      _ = (1 + ((s + t + 2) * ε + (s + t + 1) * ε ^ 2)) * (v * w) := by ring

/-- Strengthened linear rounded multiplication bound `(s + t + 2) * ε` when
`(s + t) * ε + s * t * ε * (1 + ε) ≤ 1`. -/
theorem approxError_rnd_mul_le_of_cross_le_one {v w vHat wHat s t ε : ℝ} {rnd : ℝ → ℝ}
    (hrnd : IsValidRounding ε rnd) (hε : 0 ≤ ε) (hε1 : ε < 1) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hvHat : 0 ≤ vHat) (hwHat : 0 ≤ wHat) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (herr_v : approxError vHat v ≤ s * ε) (herr_w : approxError wHat w ≤ t * ε)
    (hz_v : v = 0 ↔ vHat = 0) (hz_w : w = 0 ↔ wHat = 0)
    (hcross : (s + t) * ε + s * t * ε * (1 + ε) ≤ 1) :
    approxError (rnd (vHat * wHat)) (v * w) ≤ (s + t + 2) * ε := by
  obtain ⟨hlo_v, hhi_v⟩ := (approxError_le_iff_of_nonneg hv (mul_nonneg hs hε) hz_v).mp herr_v
  obtain ⟨hlo_w, hhi_w⟩ := (approxError_le_iff_of_nonneg hw (mul_nonneg ht hε) hz_w).mp herr_w
  obtain ⟨hlo_r, hhi_r⟩ := hrnd.bounds_of_nonneg hε1 (mul_nonneg hvHat hwHat)
  have hz_vw : v * w = 0 ↔ vHat * wHat = 0 := by simp [mul_eq_zero, hz_v, hz_w]
  rw [approxError_le_iff_of_nonneg (mul_nonneg hv hw) (by positivity)
    (hz_vw.trans (hrnd.rnd_eq_zero_iff hε1).symm)]
  refine ⟨?_, ?_⟩
  · have hlo_p := lower_mul_nonneg_sandwich hv hw hvHat hwHat (mul_nonneg hs hε)
      (mul_nonneg ht hε) hlo_v hlo_w
    have hlo_all := lower_mul_nonneg_sandwich (mul_nonneg hv hw) zero_le_one
      (mul_nonneg hvHat hwHat) (sub_nonneg.mpr hε1.le) (by positivity) hε hlo_p (by linarith)
    rw [mul_one, mul_comm (vHat * wHat)] at hlo_all
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hv hw))
      (le_trans hlo_all hlo_r)
  · have hprod := mul_le_mul hhi_v hhi_w hwHat (by positivity)
    have hcoeff : (1 + ε) * (1 + s * ε) * (1 + t * ε) ≤ 1 + (s + t + 2) * ε := by
      rw [show (1 + ε) * (1 + s * ε) * (1 + t * ε) =
        1 + (s + t + 1) * ε + ((s + t) * ε + s * t * ε * (1 + ε)) * ε by ring]; nlinarith
    calc rnd (vHat * wHat) ≤ (1 + ε) * (((1 + s * ε) * v) * ((1 + t * ε) * w)) :=
          le_trans hhi_r (mul_le_mul_of_nonneg_left hprod (by positivity))
      _ = ((1 + ε) * (1 + s * ε) * (1 + t * ε)) * (v * w) := by ring
      _ ≤ (1 + (s + t + 2) * ε) * (v * w) := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hv hw)

private lemma rnBinade53_one_add_eq_one_add_machineEps {δ : ℝ}
    (hlo : unitRoundoff 53 < δ) (hhi : δ ≤ machineEps 53) :
    rnBinade 53 (1 + δ) = 1 + (2 : ℝ) ^ (-52 : ℤ) := by
  have hp : 1 ≤ 53 := by omega
  have hle : rnBinade 53 (1 + δ) ≤ 1 + machineEps 53 := (rnBinade_mono hp (by linarith)).trans
    (rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_one_add_machineEps hp)).le
  rw [le_antisymm hle (one_add_machineEps_le_rnBinade_one_add_of_gt hp hlo), machineEps_def]
  norm_num

/-- Counterexample in IEEE-754 double precision (`rnBinade 53`) showing that `s = 2 ^ 26`,
`t = 2 ^ 27` (`s * t = 1 / unitRoundoff 53`) can exceed `(s + t + 2) * unitRoundoff 53`. -/
theorem exists_rnBinade53_mul_approxError_gt :
    ∃ (v w : ℚ) (vHat wHat : ℝ),
      0 < v ∧ 0 < w ∧ IsBinaryFloat 53 vHat ∧ IsBinaryFloat 53 wHat ∧
      approxError vHat (v : ℝ) ≤ (2 ^ 26 : ℝ) * unitRoundoff 53 ∧
      approxError wHat (w : ℝ) ≤ (2 ^ 27 : ℝ) * unitRoundoff 53 ∧
      (2 ^ 26 : ℝ) * (2 ^ 27 : ℝ) = 1 / unitRoundoff 53 ∧
      (2 ^ 26 + 2 ^ 27 + 2 : ℝ) * unitRoundoff 53 <
        approxError (rnBinade 53 (vHat * wHat)) ((v : ℝ) * (w : ℝ)) := by
  let M : ℤ := 2 ^ 52 + 47453133; let N : ℤ := 2 ^ 53 - 94906264
  let vHat : ℝ := (M : ℝ) * (2 : ℝ) ^ (-52 : ℤ); let wHat : ℝ := (N : ℝ) * (2 : ℝ) ^ (-53 : ℤ)
  let v : ℚ := ((M : ℚ) * (2 : ℚ) ^ (-52 : ℤ)) / (1 + (2 : ℚ) ^ (-27 : ℤ))
  let w : ℚ := ((N : ℚ) * (2 : ℚ) ^ (-53 : ℤ)) / (1 + (2 : ℚ) ^ (-26 : ℤ))
  have hv_pos : 0 < v := by dsimp [v, M]; norm_num
  have hw_pos : 0 < w := by dsimp [w, N]; norm_num
  have hvHat_fl : IsBinaryFloat 53 vHat := (isBinaryFloat_iff 53 vHat).mpr
    (Or.inr ⟨0, M, by dsimp [M]; norm_num, by dsimp [M]; norm_num, rfl⟩)
  have hwHat_fl : IsBinaryFloat 53 wHat := (isBinaryFloat_iff 53 wHat).mpr
    (Or.inr ⟨-1, N, by dsimp [N]; norm_num, by dsimp [N]; norm_num, rfl⟩)
  have hv_rel : vHat = (v : ℝ) * (1 + (2 : ℝ) ^ (-27 : ℤ)) := by
    dsimp [vHat, v, M]; push_cast; norm_num
  have hw_rel : wHat = (w : ℝ) * (1 + (2 : ℝ) ^ (-26 : ℤ)) := by
    dsimp [wHat, w, N]; push_cast; norm_num
  have hvR_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv_pos
  have hwR_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
  have herr_v : approxError vHat (v : ℝ) ≤ (2 ^ 26 : ℝ) * unitRoundoff 53 := by
    rw [approxError_of_ne_zero hvR_pos.ne', hv_rel, abs_of_pos hvR_pos,
      show (v : ℝ) * (1 + (2 : ℝ) ^ (-27 : ℤ)) - (v : ℝ) = (2 : ℝ) ^ (-27 : ℤ) * (v : ℝ) by ring,
      abs_mul, abs_of_pos hvR_pos, mul_div_cancel_right₀ _ hvR_pos.ne', unitRoundoff_def]; norm_num
  have herr_w : approxError wHat (w : ℝ) ≤ (2 ^ 27 : ℝ) * unitRoundoff 53 := by
    rw [approxError_of_ne_zero hwR_pos.ne', hw_rel, abs_of_pos hwR_pos,
      show (w : ℝ) * (1 + (2 : ℝ) ^ (-26 : ℤ)) - (w : ℝ) = (2 : ℝ) ^ (-26 : ℤ) * (w : ℝ) by ring,
      abs_mul, abs_of_pos hwR_pos, mul_div_cancel_right₀ _ hwR_pos.ne', unitRoundoff_def]; norm_num
  have hrn : rnBinade 53 (vHat * wHat) = 1 + (2 : ℝ) ^ (-52 : ℤ) := by
    rw [show vHat * wHat = 1 + (vHat * wHat - 1) by ring]
    exact rnBinade53_one_add_eq_one_add_machineEps
      (by rw [unitRoundoff_def]; dsimp [vHat, wHat, M, N]; push_cast; norm_num)
      (by rw [machineEps_def]; dsimp [vHat, wHat, M, N]; push_cast; norm_num)
  have hvw_pos : 0 < (v : ℝ) * (w : ℝ) := mul_pos hvR_pos hwR_pos
  have hstrict : (2 ^ 26 + 2 ^ 27 + 2 : ℝ) * unitRoundoff 53 <
      approxError (rnBinade 53 (vHat * wHat)) ((v : ℝ) * (w : ℝ)) := by
    rw [hrn, approxError_of_ne_zero hvw_pos.ne', abs_of_pos hvw_pos, lt_div_iff₀ hvw_pos]
    have hlt : (1 + (2 ^ 26 + 2 ^ 27 + 2 : ℝ) * unitRoundoff 53) * ((v : ℝ) * (w : ℝ)) <
        1 + (2 : ℝ) ^ (-52 : ℤ) := by rw [unitRoundoff_def]; dsimp [v, w, M, N]; push_cast; norm_num
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  exact ⟨v, w, vHat, wHat, hv_pos, hw_pos, hvHat_fl, hwHat_fl, herr_v, herr_w,
    by rw [unitRoundoff_def]; norm_num, hstrict⟩

/-- Weighted-average sandwich bound for unrounded addition of positive quantities. -/
theorem approxError_add_pos_weighted {v w vHat wHat s t ε : ℝ} (hv : 0 < v) (hw : 0 < w)
    (herr_v : approxError vHat v ≤ s * ε) (herr_w : approxError wHat w ≤ t * ε) :
    let r := (s * v + t * w) / (v + w)
    r ≤ max s t ∧ (v + w) * (1 - r * ε) ≤ vHat + wHat ∧ vHat + wHat ≤ (v + w) * (1 + r * ε) := by
  intro r
  rw [approxError_of_ne_zero hv.ne', abs_of_pos hv, div_le_iff₀ hv, abs_le] at herr_v
  rw [approxError_of_ne_zero hw.ne', abs_of_pos hw, div_le_iff₀ hw, abs_le] at herr_w
  have hvw_pos : 0 < v + w := add_pos hv hw
  have hr_mul : (v + w) * r = s * v + t * w := mul_div_cancel₀ _ hvw_pos.ne'
  refine ⟨(div_le_iff₀ hvw_pos).mpr (by
    linarith [mul_le_mul_of_nonneg_right (le_max_left s t) hv.le,
      mul_le_mul_of_nonneg_right (le_max_right s t) hw.le]), ?_, ?_⟩
  · linarith [show (v + w) * (1 - r * ε) = (1 - s * ε) * v + (1 - t * ε) * w by
      rw [show (v + w) * (1 - r * ε) = (v + w) - ((v + w) * r) * ε by ring, hr_mul]; ring]
  · linarith [show (v + w) * (1 + r * ε) = (1 + s * ε) * v + (1 + t * ε) * w by
      rw [show (v + w) * (1 + r * ε) = (v + w) + ((v + w) * r) * ε by ring, hr_mul]; ring]

/-- Unrounded nonnegative addition error bound `approxError (vHat + wHat) (v + w) ≤ max s t * ε`. -/
theorem approxError_add_le_max {v w vHat wHat s t ε : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hvHat : 0 ≤ vHat) (hwHat : 0 ≤ wHat) (hs : 0 ≤ s) (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (herr_v : approxError vHat v ≤ s * ε) (herr_w : approxError wHat w ≤ t * ε)
    (hz_v : v = 0 ↔ vHat = 0) (hz_w : w = 0 ↔ wHat = 0) :
    approxError (vHat + wHat) (v + w) ≤ max s t * ε := by
  obtain ⟨hlo_v, hhi_v⟩ := (approxError_le_iff_of_nonneg hv (mul_nonneg hs hε) hz_v).mp herr_v
  obtain ⟨hlo_w, hhi_w⟩ := (approxError_le_iff_of_nonneg hw (mul_nonneg ht hε) hz_w).mp herr_w
  have hz_sum : v + w = 0 ↔ vHat + wHat = 0 :=
    ⟨fun h ↦ by rw [hz_v.mp (by linarith), hz_w.mp (by linarith), add_zero],
      fun h ↦ by rw [hz_v.mpr (by linarith), hz_w.mpr (by linarith), add_zero]⟩
  rw [approxError_le_iff_of_nonneg (add_nonneg hv hw)
    (mul_nonneg (le_trans hs (le_max_left s t)) hε) hz_sum]
  have hsv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left s t) hε) hv
  have htw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right s t) hε) hw
  exact ⟨by linarith, by linarith⟩

/-- Sharp quadratic rounded addition error bound `(max s t + 1 + max s t * ε) * ε`. -/
theorem approxError_rnd_add_le_quadratic {v w vHat wHat s t ε : ℝ} {rnd : ℝ → ℝ}
    (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hs1 : s * ε < 1) (ht1 : t * ε < 1) (herr_v : approxError vHat v ≤ s * ε)
    (herr_w : approxError wHat w ≤ t * ε) :
    approxError (rnd (vHat + wHat)) (v + w) ≤ (max s t + 1 + max s t * ε) * ε := by
  have hε := hrnd.eps_nonneg
  have hv_lt1 := lt_of_le_of_lt herr_v hs1; have hw_lt1 := lt_of_le_of_lt herr_w ht1
  have hvHat := nonneg_of_approxError_lt_one hv hv_lt1
  have hwHat := nonneg_of_approxError_lt_one hw hw_lt1
  have hz_v := (zero_iff_of_approxError_lt_one hv_lt1).symm
  have hz_w := (zero_iff_of_approxError_lt_one hw_lt1).symm
  have hunr := approxError_add_le_max hv hw hvHat hwHat hs ht hε herr_v herr_w hz_v hz_w
  have hz_sum : v + w = 0 ↔ vHat + wHat = 0 :=
    ⟨fun h ↦ by rw [hz_v.mp (by linarith), hz_w.mp (by linarith), add_zero],
      fun h ↦ by rw [hz_v.mpr (by linarith), hz_w.mpr (by linarith), add_zero]⟩
  have hm_nn : 0 ≤ max s t := le_trans hs (le_max_left s t)
  obtain ⟨hlo_s, hhi_s⟩ :=
    (approxError_le_iff_of_nonneg (add_nonneg hv hw) (mul_nonneg hm_nn hε) hz_sum).mp hunr
  obtain ⟨hlo_r, hhi_r⟩ := hrnd.bounds_of_nonneg hε1 (add_nonneg hvHat hwHat)
  rw [approxError_le_iff_of_nonneg (add_nonneg hv hw) (by positivity)
    (hz_sum.trans (hrnd.rnd_eq_zero_iff hε1).symm)]
  refine ⟨?_, ?_⟩
  · have hlo_all := lower_mul_nonneg_sandwich (add_nonneg hv hw) zero_le_one
      (add_nonneg hvHat hwHat) (sub_nonneg.mpr hε1.le) (mul_nonneg hm_nn hε) hε hlo_s (by linarith)
    rw [mul_one, mul_comm (vHat + wHat)] at hlo_all
    have hq : 0 ≤ max s t * ε ^ 2 := mul_nonneg hm_nn (sq_nonneg ε)
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hv hw))
      (le_trans hlo_all hlo_r)
  · calc rnd (vHat + wHat) ≤ (1 + ε) * ((1 + max s t * ε) * (v + w)) :=
          le_trans hhi_r (mul_le_mul_of_nonneg_left hhi_s (by positivity))
      _ = (1 + (max s t + 1 + max s t * ε) * ε) * (v + w) := by ring

/-- Linear upper bound `(max s t + 2) * ε` on rounded nonnegative addition when `s * ε < 1` and
`t * ε < 1`. -/
theorem approxError_rnd_add_le_add_two {v w vHat wHat s t ε : ℝ} {rnd : ℝ → ℝ}
    (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hs1 : s * ε < 1) (ht1 : t * ε < 1) (herr_v : approxError vHat v ≤ s * ε)
    (herr_w : approxError wHat w ≤ t * ε) :
    approxError (rnd (vHat + wHat)) (v + w) ≤ (max s t + 2) * ε := by
  have hm1 : max s t * ε ≤ 1 := by rcases max_choice s t with h | h <;> rw [h] <;> linarith
  exact le_trans (approxError_rnd_add_le_quadratic hrnd hε1 hv hw hs ht hs1 ht1 herr_v herr_w)
    (mul_le_mul_of_nonneg_right (by linarith) hrnd.eps_nonneg)

/-- Counterexample in IEEE-754 double precision (`rnBinade 53`) showing that `s = t = 2 ^ 52`
(`s * unitRoundoff 53 = 1 / 2 < 1`) can exceed `(max s t + 1) * unitRoundoff 53`. -/
theorem exists_rnBinade53_add_approxError_gt :
    ∃ (v w : ℚ) (vHat wHat : ℝ),
      0 < v ∧ 0 < w ∧ IsBinaryFloat 53 vHat ∧ IsBinaryFloat 53 wHat ∧
      (2 ^ 52 : ℝ) * unitRoundoff 53 < 1 ∧
      approxError vHat (v : ℝ) ≤ (2 ^ 52 : ℝ) * unitRoundoff 53 ∧
      approxError wHat (w : ℝ) ≤ (2 ^ 52 : ℝ) * unitRoundoff 53 ∧
      (max (2 ^ 52 : ℝ) (2 ^ 52 : ℝ) + 1) * unitRoundoff 53 <
        approxError (rnBinade 53 (vHat + wHat)) ((v : ℝ) + (w : ℝ)) := by
  let vHat : ℝ := 1; let wHat : ℝ := (2 : ℝ) ^ (-53 : ℤ) + (2 : ℝ) ^ (-100 : ℤ)
  let v : ℚ := 2 / 3; let w : ℚ := ((2 : ℚ) ^ (-53 : ℤ) + (2 : ℚ) ^ (-100 : ℤ)) / (3 / 2)
  have hwHat_fl : IsBinaryFloat 53 wHat := (isBinaryFloat_iff 53 wHat).mpr
    (Or.inr ⟨-53, (2 ^ 47 + 1) * 2 ^ 5, by norm_num, by norm_num, by dsimp [wHat]; norm_num⟩)
  have hrn : rnBinade 53 (vHat + wHat) = 1 + (2 : ℝ) ^ (-52 : ℤ) :=
    rnBinade53_one_add_eq_one_add_machineEps
      (by rw [unitRoundoff_def]; norm_num) (by rw [machineEps_def]; norm_num)
  have herr_v : approxError vHat (v : ℝ) ≤ (2 ^ 52 : ℝ) * unitRoundoff 53 := by
    rw [approxError_of_ne_zero (by dsimp [v]; norm_num), unitRoundoff_def]
    dsimp [vHat, v]; norm_num
  have herr_w : approxError wHat (w : ℝ) ≤ (2 ^ 52 : ℝ) * unitRoundoff 53 := by
    rw [approxError_of_ne_zero (by dsimp [w]; norm_num), unitRoundoff_def]
    dsimp [wHat, w]; push_cast; norm_num
  have hsum_pos : (0 : ℝ) < (v : ℝ) + (w : ℝ) := by dsimp [v, w]; push_cast; norm_num
  have hstrict : (max (2 ^ 52 : ℝ) (2 ^ 52 : ℝ) + 1) * unitRoundoff 53 <
      approxError (rnBinade 53 (vHat + wHat)) ((v : ℝ) + (w : ℝ)) := by
    rw [hrn, max_self, approxError_of_ne_zero hsum_pos.ne', abs_of_pos hsum_pos,
      lt_div_iff₀ hsum_pos]
    have hlt : ((2 ^ 52 : ℝ) + 1) * unitRoundoff 53 * ((v : ℝ) + (w : ℝ)) <
        1 + (2 : ℝ) ^ (-52 : ℤ) - ((v : ℝ) + (w : ℝ)) := by
      rw [unitRoundoff_def]; dsimp [v, w]; push_cast; norm_num
    exact lt_of_lt_of_le hlt (le_abs_self _)
  exact ⟨v, w, vHat, wHat, by dsimp [v]; norm_num, by dsimp [w]; norm_num,
    isBinaryFloat_one (by omega), hwHat_fl, by rw [unitRoundoff_def]; norm_num, herr_v, herr_w,
    hstrict⟩

/-! ### Multiplicative rounding-depth calculus (`HasRoundDepth`), Decision-DNNF, and `ProdTree` -/

/-- Multiplicative rounding-depth invariant of depth `m` at unit roundoff `ε`: `0 ≤ v`,
`v = 0 ↔ vHat = 0`, and `(1 - ε) ^ m * v ≤ vHat ≤ (1 + ε) ^ m * v`. -/
def HasRoundDepth (ε : ℝ) (m : ℕ) (vHat v : ℝ) : Prop :=
  0 ≤ v ∧ (v = 0 ↔ vHat = 0) ∧ (1 - ε) ^ m * v ≤ vHat ∧ vHat ≤ (1 + ε) ^ m * v
theorem hasRoundDepth_def (ε : ℝ) (m : ℕ) (vHat v : ℝ) : HasRoundDepth ε m vHat v =
    (0 ≤ v ∧ (v = 0 ↔ vHat = 0) ∧ (1 - ε) ^ m * v ≤ vHat ∧ vHat ≤ (1 + ε) ^ m * v) := by rfl
@[simp, grind =] theorem hasRoundDepth_iff (ε : ℝ) (m : ℕ) (vHat v : ℝ) : HasRoundDepth ε m vHat v ↔
    0 ≤ v ∧ (v = 0 ↔ vHat = 0) ∧ (1 - ε) ^ m * v ≤ vHat ∧ vHat ≤ (1 + ε) ^ m * v := by rfl

/-- When `ε ≤ 1`, `HasRoundDepth ε m vHat v` implies `0 ≤ vHat`. -/
theorem HasRoundDepth.nonneg_left {ε : ℝ} {m : ℕ} {vHat v : ℝ}
    (h : HasRoundDepth ε m vHat v) (hε1 : ε ≤ 1) : 0 ≤ vHat :=
  le_trans (mul_nonneg (pow_nonneg (sub_nonneg.mpr hε1) m) h.1) h.2.2.1

/-- `HasRoundDepth` is monotone in the depth `m` when `0 ≤ ε ≤ 1`. -/
theorem HasRoundDepth.mono {ε : ℝ} {m₁ m₂ : ℕ} {vHat v : ℝ}
    (h : HasRoundDepth ε m₁ vHat v) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hm : m₁ ≤ m₂) :
    HasRoundDepth ε m₂ vHat v :=
  ⟨h.1, h.2.1, le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (sub_nonneg.mpr hε1) (by linarith) hm) h.1) h.2.2.1,
    le_trans h.2.2.2 (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hm) h.1)⟩

/-- Any nonnegative value approximated with `approxError vHat v ≤ ε < 1` has rounding depth `1`. -/
theorem hasRoundDepth_one_of_approxError_le {ε vHat v : ℝ}
    (hv : 0 ≤ v) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (herr : approxError vHat v ≤ ε) :
    HasRoundDepth ε 1 vHat v := by
  have hz : v = 0 ↔ vHat = 0 := (zero_iff_of_approxError_lt_one (lt_of_le_of_lt herr hε1)).symm
  obtain ⟨hlo, hhi⟩ := (approxError_le_iff_of_nonneg hv hε0 hz).mp herr
  exact ⟨hv, hz, by simpa using hlo, by simpa using hhi⟩

/-- Rounding a nonnegative value via `IsValidRounding ε rnd` (`ε < 1`) has rounding depth `1`. -/
theorem IsValidRounding.hasRoundDepth_one {ε : ℝ} {rnd : ℝ → ℝ}
    (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1) {v : ℝ} (hv : 0 ≤ v) :
    HasRoundDepth ε 1 (rnd v) v :=
  hasRoundDepth_one_of_approxError_le hv hrnd.eps_nonneg hε1 ((isValidRounding_iff ε rnd).mp hrnd v)

/-- Rounded product of depth-`m₁` and depth-`m₂` approximations has rounding depth `m₁ + m₂ + 1`. -/
theorem HasRoundDepth.rnd_mul {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1)
    {m₁ m₂ : ℕ} {vHat v wHat w : ℝ} (hv : HasRoundDepth ε m₁ vHat v)
    (hw : HasRoundDepth ε m₂ wHat w) :
    HasRoundDepth ε (m₁ + m₂ + 1) (rnd (vHat * wHat)) (v * w) := by
  have hε0 := hrnd.eps_nonneg
  have hvHat := hv.nonneg_left hε1.le; have hwHat := hw.nonneg_left hε1.le
  obtain ⟨hlo_r, hhi_r⟩ := hrnd.bounds_of_nonneg hε1 (mul_nonneg hvHat hwHat)
  have hz_vw : v * w = 0 ↔ rnd (vHat * wHat) = 0 :=
    (by simp [mul_eq_zero, hv.2.1, hw.2.1] : v * w = 0 ↔ vHat * wHat = 0).trans
      (hrnd.rnd_eq_zero_iff hε1).symm
  refine ⟨mul_nonneg hv.1 hw.1, hz_vw, ?_, ?_⟩
  · have hp := mul_le_mul hv.2.2.1 hw.2.2.1
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr hε1.le) m₂) hw.1) hvHat
    calc (1 - ε) ^ (m₁ + m₂ + 1) * (v * w)
        = (1 - ε) * (((1 - ε) ^ m₁ * v) * ((1 - ε) ^ m₂ * w)) := by
          rw [pow_add, pow_add, pow_one]; ring
      _ ≤ rnd (vHat * wHat) := le_trans (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hε1.le)) hlo_r
  · have hp := mul_le_mul hv.2.2.2 hw.2.2.2 hwHat (mul_nonneg (pow_nonneg (by linarith) m₁) hv.1)
    calc rnd (vHat * wHat) ≤ (1 + ε) * (((1 + ε) ^ m₁ * v) * ((1 + ε) ^ m₂ * w)) :=
          le_trans hhi_r (mul_le_mul_of_nonneg_left hp (by linarith))
      _ = (1 + ε) ^ (m₁ + m₂ + 1) * (v * w) := by rw [pow_add, pow_add, pow_one]; ring

/-- Rounded sum of depth-`m₁` and depth-`m₂` approximations has depth `max m₁ m₂ + 1`. -/
theorem HasRoundDepth.rnd_add {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1)
    {m₁ m₂ : ℕ} {vHat v wHat w : ℝ} (hv : HasRoundDepth ε m₁ vHat v)
    (hw : HasRoundDepth ε m₂ wHat w) :
    HasRoundDepth ε (max m₁ m₂ + 1) (rnd (vHat + wHat)) (v + w) := by
  have hε0 := hrnd.eps_nonneg; set m := max m₁ m₂
  have hv' := hv.mono hε0 hε1.le (le_max_left m₁ m₂)
  have hw' := hw.mono hε0 hε1.le (le_max_right m₁ m₂)
  obtain ⟨hlo_r, hhi_r⟩ :=
    hrnd.bounds_of_nonneg hε1 (add_nonneg (hv'.nonneg_left hε1.le) (hw'.nonneg_left hε1.le))
  have hz_sum : v + w = 0 ↔ vHat + wHat = 0 :=
    ⟨fun h ↦ by rw [hv'.2.1.mp (by linarith [hv'.1, hw'.1]),
      hw'.2.1.mp (by linarith [hv'.1, hw'.1]), add_zero],
      fun h ↦ by rw [hv'.2.1.mpr (by linarith [hv'.nonneg_left hε1.le, hw'.nonneg_left hε1.le]),
        hw'.2.1.mpr (by linarith [hv'.nonneg_left hε1.le, hw'.nonneg_left hε1.le]), add_zero]⟩
  refine ⟨add_nonneg hv'.1 hw'.1, hz_sum.trans (hrnd.rnd_eq_zero_iff hε1).symm, ?_, ?_⟩
  · calc (1 - ε) ^ (m + 1) * (v + w) = (1 - ε) * ((1 - ε) ^ m * v + (1 - ε) ^ m * w) := by
          rw [pow_succ]; ring
      _ ≤ rnd (vHat + wHat) := le_trans
          (mul_le_mul_of_nonneg_left (add_le_add hv'.2.2.1 hw'.2.2.1) (sub_nonneg.mpr hε1.le)) hlo_r
  · calc rnd (vHat + wHat) ≤ (1 + ε) * ((1 + ε) ^ m * v + (1 + ε) ^ m * w) :=
          le_trans hhi_r (mul_le_mul_of_nonneg_left (add_le_add hv'.2.2.2 hw'.2.2.2) (by linarith))
      _ = (1 + ε) ^ (m + 1) * (v + w) := by rw [pow_succ]; ring

private lemma one_sub_mul_le_pow_sub {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * ε ≤ (1 - ε) ^ m
  | 0 => by simp
  | m + 1 => by
    have hm := mul_le_mul_of_nonneg_right (one_sub_mul_le_pow_sub hε0 hε1 m) (sub_nonneg.mpr hε1)
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sq_nonneg ε)]

private lemma one_add_pow_le_inv_one_sub {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ {m : ℕ}, (m : ℝ) * ε < 1 → (1 + ε) ^ m ≤ 1 / (1 - (m : ℝ) * ε)
  | 0, _ => by simp
  | m + 1, hm1 => by
    have hm : (m : ℝ) * ε < 1 := by push_cast at hm1; linarith
    have ih := one_add_pow_le_inv_one_sub hε0 hm
    calc (1 + ε) ^ (m + 1) ≤ (1 / (1 - (m : ℝ) * ε)) * (1 + ε) := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + ε) / (1 - (m : ℝ) * ε) := by ring
      _ ≤ 1 / (1 - ((m + 1 : ℕ) : ℝ) * ε) := by
          rw [div_le_div_iff₀ (sub_pos.mpr hm) (sub_pos.mpr hm1)]; push_cast
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) (sq_nonneg ε)]

/-- Rational linearization `(1 + ε) ^ m - 1 ≤ (m * ε) / (1 - m * ε)` for `0 ≤ ε` and `m * ε < 1`. -/
theorem one_add_pow_sub_one_le_div {ε : ℝ} {m : ℕ} (hε0 : 0 ≤ ε) (hm : (m : ℝ) * ε < 1) :
    (1 + ε) ^ m - 1 ≤ ((m : ℝ) * ε) / (1 - (m : ℝ) * ε) := by
  have hpos : 0 < 1 - (m : ℝ) * ε := sub_pos.mpr hm
  have hid : 1 / (1 - (m : ℝ) * ε) - 1 = ((m : ℝ) * ε) / (1 - (m : ℝ) * ε) := by
    field_simp [hpos.ne']; ring
  linarith [one_add_pow_le_inv_one_sub hε0 hm]

/-- Depth-`m` approximation bound `approxError vHat v ≤ (m * ε) / (1 - m * ε)` when `m * ε < 1`. -/
theorem HasRoundDepth.approxError_le_div {ε : ℝ} {m : ℕ} {vHat v : ℝ}
    (h : HasRoundDepth ε m vHat v) (hε0 : 0 ≤ ε) (hm : (m : ℝ) * ε < 1) :
    approxError vHat v ≤ ((m : ℝ) * ε) / (1 - (m : ℝ) * ε) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · obtain ⟨_, _, hlo, hhi⟩ := h
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero, div_one] at hlo hhi ⊢
    rw [le_antisymm hhi hlo, approxError_self]
  · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    have hε1 : ε ≤ 1 := by nlinarith
    have hpos : 0 < 1 - (m : ℝ) * ε := sub_pos.mpr hm
    set B := ((m : ℝ) * ε) / (1 - (m : ℝ) * ε)
    rw [approxError_le_iff_of_nonneg h.1 (div_nonneg (by positivity) hpos.le) h.2.1]
    have hm_le_B : (m : ℝ) * ε ≤ B := by
      rw [le_div_iff₀ hpos]; nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hε0]
    exact ⟨le_trans (mul_le_mul_of_nonneg_right
        (le_trans (by linarith) (one_sub_mul_le_pow_sub hε0 hε1 m)) h.1) h.2.2.1,
      le_trans h.2.2.2 (mul_le_mul_of_nonneg_right
        (by linarith [one_add_pow_sub_one_le_div hε0 hm]) h.1)⟩

private lemma four_mul_sq_eps_le_one {n : ℕ} {ε : ℝ} (hn1 : 1 ≤ n) (hε : 0 < ε)
    (hn : (n : ℝ) ≤ 1 / (2 * Real.sqrt ε)) :
    4 * (n : ℝ) ^ 2 * ε ≤ 1 ∧ ε ≤ 1 / 4 := by
  have hm : (n : ℝ) * (2 * Real.sqrt ε) ≤ 1 := (le_div_iff₀ (by positivity)).mp hn
  have hsq := pow_le_pow_left₀ (by positivity) hm 2
  rw [show ((n : ℝ) * (2 * Real.sqrt ε)) ^ 2 = 4 * (n : ℝ) ^ 2 * (Real.sqrt ε) ^ 2 by ring,
    Real.sq_sqrt hε.le, one_pow] at hsq
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  exact ⟨hsq, by nlinarith [sq_nonneg ((n : ℝ) - 1)]⟩

/-- Decision-DNNF rounding depth: if `IsDecisionDNNF φ`, `n = (nnfVars φ).card`, `ε < 1`,
`∀ ℓ, 0 ≤ W ℓ`, and `∀ ℓ, approxError (WHat ℓ) (W ℓ) ≤ ε`, then `flArithEvalFrom rnd WHat φ` has
rounding depth `3 * n - 2` relative to `arithEval W φ`. -/
theorem hasRoundDepth_flArithEvalFrom {X : Type*} [DecidableEq X] {φ : NNFFormula X}
    (hφ : IsDecisionDNNF φ) {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1)
    {W WHat : Literal X → ℝ} (hW : ∀ ℓ, 0 ≤ W ℓ) (hWHat : ∀ ℓ, approxError (WHat ℓ) (W ℓ) ≤ ε) :
    HasRoundDepth ε (3 * (nnfVars φ).card - 2) (flArithEvalFrom rnd WHat φ) (arithEval W φ) := by
  have hε0 : 0 ≤ ε := hrnd.eps_nonneg
  induction hφ with
  | posVar x =>
    simpa using hasRoundDepth_one_of_approxError_le (hW (.pos x)) hε0 hε1 (hWHat (.pos x))
  | negVar x =>
    simpa using hasRoundDepth_one_of_approxError_le (hW (.neg x)) hε0 hε1 (hWHat (.neg x))
  | @inf φ₁ φ₂ hdisj h₁ h₂ ih₁ ih₂ =>
    have hc : (nnfVars (.inf φ₁ φ₂)).card = (nnfVars φ₁).card + (nnfVars φ₂).card := by
      rw [nnfVars_inf, Finset.card_union_of_disjoint hdisj]
    have := h₁.one_le_card_nnfVars; have := h₂.one_le_card_nnfVars
    simp only [flArithEvalFrom_inf, arithEval_inf]
    exact (ih₁.rnd_mul hrnd hε1 ih₂).mono hε0 hε1.le (by omega)
  | @decision x φ₁ φ₂ hx₁ hx₂ h₁ h₂ ih₁ ih₂ =>
    have hvars : nnfVars (.sup (.inf (.posVar x) φ₁) (.inf (.negVar x) φ₂)) =
        insert x (nnfVars φ₁ ∪ nnfVars φ₂) := by ext y; simp
    have hcard : (nnfVars (.sup (.inf (.posVar x) φ₁) (.inf (.negVar x) φ₂))).card =
        1 + (nnfVars φ₁ ∪ nnfVars φ₂).card := by
      rw [hvars, Finset.card_insert_of_notMem (by simp [hx₁, hx₂])]; omega
    have := Finset.card_le_card (Finset.subset_union_left (s₁ := nnfVars φ₁) (s₂ := nnfVars φ₂))
    have := Finset.card_le_card (Finset.subset_union_right (s₁ := nnfVars φ₁) (s₂ := nnfVars φ₂))
    have := h₁.one_le_card_nnfVars; have := h₂.one_le_card_nnfVars
    have hl₁ := hasRoundDepth_one_of_approxError_le (hW (.pos x)) hε0 hε1 (hWHat (.pos x))
    have hl₂ := hasRoundDepth_one_of_approxError_le (hW (.neg x)) hε0 hε1 (hWHat (.neg x))
    simp only [flArithEvalFrom_sup, flArithEvalFrom_inf, flArithEvalFrom_posVar,
      flArithEvalFrom_negVar, arithEval_sup, arithEval_inf, arithEval_posVar, arithEval_negVar]
    exact ((hl₁.rnd_mul hrnd hε1 ih₁).rnd_add hrnd hε1 (hl₂.rnd_mul hrnd hε1 ih₂)).mono
      hε0 hε1.le (by omega)
  | @decision_symm x φ₁ φ₂ hx₁ hx₂ h₁ h₂ ih₁ ih₂ =>
    have hvars : nnfVars (.sup (.inf (.negVar x) φ₁) (.inf (.posVar x) φ₂)) =
        insert x (nnfVars φ₁ ∪ nnfVars φ₂) := by ext y; simp
    have hcard : (nnfVars (.sup (.inf (.negVar x) φ₁) (.inf (.posVar x) φ₂))).card =
        1 + (nnfVars φ₁ ∪ nnfVars φ₂).card := by
      rw [hvars, Finset.card_insert_of_notMem (by simp [hx₁, hx₂])]; omega
    have := Finset.card_le_card (Finset.subset_union_left (s₁ := nnfVars φ₁) (s₂ := nnfVars φ₂))
    have := Finset.card_le_card (Finset.subset_union_right (s₁ := nnfVars φ₁) (s₂ := nnfVars φ₂))
    have := h₁.one_le_card_nnfVars; have := h₂.one_le_card_nnfVars
    have hl₁ := hasRoundDepth_one_of_approxError_le (hW (.neg x)) hε0 hε1 (hWHat (.neg x))
    have hl₂ := hasRoundDepth_one_of_approxError_le (hW (.pos x)) hε0 hε1 (hWHat (.pos x))
    simp only [flArithEvalFrom_sup, flArithEvalFrom_inf, flArithEvalFrom_posVar,
      flArithEvalFrom_negVar, arithEval_sup, arithEval_inf, arithEval_posVar, arithEval_negVar]
    exact ((hl₁.rnd_mul hrnd hε1 ih₁).rnd_add hrnd hε1 (hl₂.rnd_mul hrnd hε1 ih₂)).mono
      hε0 hε1.le (by omega)
  | @decision_pos_left x φ₁ hx₁ h₁ ih₁ =>
    have hvars : nnfVars (.sup (.inf (.posVar x) φ₁) (.negVar x)) = insert x (nnfVars φ₁) := by
      ext y; simp
    have hcard : (nnfVars (.sup (.inf (.posVar x) φ₁) (.negVar x))).card =
        1 + (nnfVars φ₁).card := by
      rw [hvars, Finset.card_insert_of_notMem hx₁]; omega
    have := h₁.one_le_card_nnfVars
    have hl₁ := hasRoundDepth_one_of_approxError_le (hW (.pos x)) hε0 hε1 (hWHat (.pos x))
    have hl₂ := hasRoundDepth_one_of_approxError_le (hW (.neg x)) hε0 hε1 (hWHat (.neg x))
    simp only [flArithEvalFrom_sup, flArithEvalFrom_inf, flArithEvalFrom_posVar,
      flArithEvalFrom_negVar, arithEval_sup, arithEval_inf, arithEval_posVar, arithEval_negVar]
    exact ((hl₁.rnd_mul hrnd hε1 ih₁).rnd_add hrnd hε1 hl₂).mono hε0 hε1.le (by omega)
  | @decision_pos_right x φ₂ hx₂ h₂ ih₂ =>
    have hvars : nnfVars (.sup (.posVar x) (.inf (.negVar x) φ₂)) = insert x (nnfVars φ₂) := by
      ext y; simp
    have hcard : (nnfVars (.sup (.posVar x) (.inf (.negVar x) φ₂))).card =
        1 + (nnfVars φ₂).card := by
      rw [hvars, Finset.card_insert_of_notMem hx₂]; omega
    have := h₂.one_le_card_nnfVars
    have hl₁ := hasRoundDepth_one_of_approxError_le (hW (.pos x)) hε0 hε1 (hWHat (.pos x))
    have hl₂ := hasRoundDepth_one_of_approxError_le (hW (.neg x)) hε0 hε1 (hWHat (.neg x))
    simp only [flArithEvalFrom_sup, flArithEvalFrom_inf, flArithEvalFrom_posVar,
      flArithEvalFrom_negVar, arithEval_sup, arithEval_inf, arithEval_posVar, arithEval_negVar]
    exact (hl₁.rnd_add hrnd hε1 (hl₂.rnd_mul hrnd hε1 ih₂)).mono hε0 hε1.le (by omega)
  | @decision_neg_left x φ₁ hx₁ h₁ ih₁ =>
    have hvars : nnfVars (.sup (.inf (.negVar x) φ₁) (.posVar x)) = insert x (nnfVars φ₁) := by
      ext y; simp
    have hcard : (nnfVars (.sup (.inf (.negVar x) φ₁) (.posVar x))).card =
        1 + (nnfVars φ₁).card := by
      rw [hvars, Finset.card_insert_of_notMem hx₁]; omega
    have := h₁.one_le_card_nnfVars
    have hl₁ := hasRoundDepth_one_of_approxError_le (hW (.neg x)) hε0 hε1 (hWHat (.neg x))
    have hl₂ := hasRoundDepth_one_of_approxError_le (hW (.pos x)) hε0 hε1 (hWHat (.pos x))
    simp only [flArithEvalFrom_sup, flArithEvalFrom_inf, flArithEvalFrom_posVar,
      flArithEvalFrom_negVar, arithEval_sup, arithEval_inf, arithEval_posVar, arithEval_negVar]
    exact ((hl₁.rnd_mul hrnd hε1 ih₁).rnd_add hrnd hε1 hl₂).mono hε0 hε1.le (by omega)
  | @decision_neg_right x φ₂ hx₂ h₂ ih₂ =>
    have hvars : nnfVars (.sup (.negVar x) (.inf (.posVar x) φ₂)) = insert x (nnfVars φ₂) := by
      ext y; simp
    have hcard : (nnfVars (.sup (.negVar x) (.inf (.posVar x) φ₂))).card =
        1 + (nnfVars φ₂).card := by
      rw [hvars, Finset.card_insert_of_notMem hx₂]; omega
    have := h₂.one_le_card_nnfVars
    have hl₁ := hasRoundDepth_one_of_approxError_le (hW (.neg x)) hε0 hε1 (hWHat (.neg x))
    have hl₂ := hasRoundDepth_one_of_approxError_le (hW (.pos x)) hε0 hε1 (hWHat (.pos x))
    simp only [flArithEvalFrom_sup, flArithEvalFrom_inf, flArithEvalFrom_posVar,
      flArithEvalFrom_negVar, arithEval_sup, arithEval_inf, arithEval_posVar, arithEval_negVar]
    exact (hl₁.rnd_add hrnd hε1 (hl₂.rnd_mul hrnd hε1 ih₂)).mono hε0 hε1.le (by omega)

/-- Floating-point evaluation of a Decision-DNNF formula `φ` over `n = (nnfVars φ).card` variables
with `n ≤ 1 / (2 * √ε)` and nonnegative literal weights `W` has `approxError` at most
`(4 * n - 2) * ε`. -/
theorem lemma_approx_pos {X : Type*} [DecidableEq X] {φ : NNFFormula X}
    (hφ : IsDecisionDNNF φ) {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd) (hε : 0 < ε)
    (hn : ((nnfVars φ).card : ℝ) ≤ 1 / (2 * Real.sqrt ε))
    {W WHat : Literal X → ℝ} (hW : ∀ ℓ, 0 ≤ W ℓ) (hWHat : ∀ ℓ, approxError (WHat ℓ) (W ℓ) ≤ ε) :
    approxError (flArithEvalFrom rnd WHat φ) (arithEval W φ) ≤
      (4 * ((nnfVars φ).card : ℝ) - 2) * ε := by
  set n := (nnfVars φ).card; have hn1 : 1 ≤ n := hφ.one_le_card_nnfVars
  obtain ⟨h4n2, hε4⟩ := four_mul_sq_eps_le_one hn1 hε hn
  have hdepth := hasRoundDepth_flArithEvalFrom hφ hrnd (by linarith) hW hWHat
  have hm_cast : ((3 * n - 2 : ℕ) : ℝ) = 3 * (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 3 * n), Nat.cast_mul]; norm_num
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hm_lt1 : ((3 * n - 2 : ℕ) : ℝ) * ε < 1 := by
    rw [hm_cast]; nlinarith [sq_nonneg ((n : ℝ) - 1)]
  refine le_trans (hdepth.approxError_le_div hε.le hm_lt1) ?_
  rw [hm_cast, div_le_iff₀ (sub_pos.mpr (by rwa [hm_cast] at hm_lt1))]
  have hpoly : (4 * (n : ℝ) - 2) * (3 * (n : ℝ) - 2) ≤ 4 * (n : ℝ) ^ 3 := by
    nlinarith [sq_nonneg ((n : ℝ) - 1),
      show 4 * (n : ℝ) ^ 3 - (4 * (n : ℝ) - 2) * (3 * (n : ℝ) - 2) =
        ((n : ℝ) - 1) * (4 * ((n : ℝ) - 1) ^ 2 + 2) + 2 by ring]
  have hmul : (4 * (n : ℝ) - 2) * (3 * (n : ℝ) - 2) * ε ≤ (n : ℝ) := by
    calc (4 * (n : ℝ) - 2) * (3 * (n : ℝ) - 2) * ε ≤ 4 * (n : ℝ) ^ 3 * ε :=
          mul_le_mul_of_nonneg_right hpoly hε.le
      _ = (n : ℝ) * (4 * (n : ℝ) ^ 2 * ε) := by ring
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left h4n2 (by linarith)
      _ = (n : ℝ) := mul_one _
  nlinarith

/-- Specialization of `lemma_approx_pos` to `flArithEval rnd W φ`. -/
theorem lemma_approx_pos_flArithEval {X : Type*} [DecidableEq X] {φ : NNFFormula X}
    (hφ : IsDecisionDNNF φ) {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd) (hε : 0 < ε)
    (hn : ((nnfVars φ).card : ℝ) ≤ 1 / (2 * Real.sqrt ε))
    {W : Literal X → ℝ} (hW : ∀ ℓ, 0 ≤ W ℓ) :
    approxError (flArithEval rnd W φ) (arithEval W φ) ≤
      (4 * ((nnfVars φ).card : ℝ) - 2) * ε := by
  rw [flArithEval_def]
  exact lemma_approx_pos hφ hrnd hε hn hW (fun ℓ ↦ (isValidRounding_iff ε rnd).mp hrnd (W ℓ))

private lemma hasRoundDepth_padVarsList {X : Type*} {ε : ℝ} {d : ℕ} {rnd : ℝ → ℝ}
    (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1) {W WHat : Literal X → ℝ}
    (hW : ∀ ℓ, 0 ≤ W ℓ) (hWHat : ∀ ℓ, approxError (WHat ℓ) (W ℓ) ≤ ε)
    {φ : NNFFormula X} (hd : HasRoundDepth ε d (flArithEvalFrom rnd WHat φ) (arithEval W φ)) :
    ∀ xs : List X, HasRoundDepth ε (d + 3 * xs.length)
      (flArithEvalFrom rnd WHat (padVarsList xs φ)) (arithEval W (padVarsList xs φ))
  | [] => by rw [padVarsList_nil]; exact hd
  | x :: xs => by
    have hs : HasRoundDepth ε 2
        (flArithEvalFrom rnd WHat (smoothTerm x)) (arithEval W (smoothTerm x)) := by
      have h1 := hasRoundDepth_one_of_approxError_le (hW (.pos x)) hrnd.eps_nonneg hε1
        (hWHat (.pos x))
      have h2 := hasRoundDepth_one_of_approxError_le (hW (.neg x)) hrnd.eps_nonneg hε1
        (hWHat (.neg x))
      rw [smoothTerm_def, flArithEvalFrom_sup, flArithEvalFrom_posVar, flArithEvalFrom_negVar,
        arithEval_sup, arithEval_posVar, arithEval_negVar]
      exact h1.rnd_add hrnd hε1 h2
    have hmul := hs.rnd_mul hrnd hε1 (hasRoundDepth_padVarsList hrnd hε1 hW hWHat hd xs)
    have heq : 2 + (d + 3 * xs.length) + 1 = d + 3 * (x :: xs).length := by simp; omega
    rw [padVarsList_cons, flArithEvalFrom_inf, arithEval_inf, ← heq]
    exact hmul

private lemma hasRoundDepth_padVars_sdiff {X : Type*} [DecidableEq X] (S : Finset X)
    {ε : ℝ} {d : ℕ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1)
    {W WHat : Literal X → ℝ} (hW : ∀ ℓ, 0 ≤ W ℓ)
    (hWHat : ∀ ℓ, approxError (WHat ℓ) (W ℓ) ≤ ε) {φ : NNFFormula X}
    (hd : HasRoundDepth ε d (flArithEvalFrom rnd WHat φ) (arithEval W φ)) :
    HasRoundDepth ε (d + 3 * (S \ nnfVars φ).card)
      (flArithEvalFrom rnd WHat (padVars S φ)) (arithEval W (padVars S φ)) := by
  rw [padVars_def]
  simpa [Finset.length_toList] using
    hasRoundDepth_padVarsList hrnd hε1 hW hWHat hd (S \ nnfVars φ).toList

/-- Padding variables from `S` disjoint from `nnfVars φ` increases rounding depth by `3 * S.card`
(`2` for each `x ∨ ¬x` sum plus `1` for each conjunction multiplication). -/
theorem hasRoundDepth_padVars {X : Type*} [DecidableEq X] (S : Finset X)
    {φ : NNFFormula X} (hdisj : Disjoint S (nnfVars φ)) {ε : ℝ} {d : ℕ}
    {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1)
    {W WHat : Literal X → ℝ} (hW : ∀ ℓ, 0 ≤ W ℓ)
    (hWHat : ∀ ℓ, approxError (WHat ℓ) (W ℓ) ≤ ε)
    (hd : HasRoundDepth ε d (flArithEvalFrom rnd WHat φ) (arithEval W φ)) :
    HasRoundDepth ε (d + 3 * S.card)
      (flArithEvalFrom rnd WHat (padVars S φ)) (arithEval W (padVars S φ)) := by
  have h := hasRoundDepth_padVars_sdiff S hrnd hε1 hW hWHat hd
  rwa [hdisj.sdiff_eq_left] at h

private lemma hasRoundDepth_toSmooth_lit_inf {X : Type*} [DecidableEq X]
    {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1)
    {W WHat : Literal X → ℝ} (hW : ∀ ℓ, 0 ≤ W ℓ)
    (hWHat : ∀ ℓ, approxError (WHat ℓ) (W ℓ) ≤ ε)
    (ℓ : Literal X) {φ : NNFFormula X} (h1 : 1 ≤ (nnfVars φ).card)
    (ih : HasRoundDepth ε (if (nnfVars φ).card ≤ 1 then 1 else 3 * (nnfVars φ).card - 1)
      (flArithEvalFrom rnd WHat (toSmooth φ)) (arithEval W (toSmooth φ))) :
    HasRoundDepth ε (3 * (nnfVars φ).card + 1)
      (flArithEvalFrom rnd WHat (toSmooth (.inf (litToNNF ℓ) φ)))
      (arithEval W (toSmooth (.inf (litToNNF ℓ) φ))) := by
  have hl := hasRoundDepth_one_of_approxError_le (hW ℓ) hrnd.eps_nonneg hε1 (hWHat ℓ)
  have hℓ_eq : toSmooth (litToNNF ℓ) = litToNNF ℓ := by cases ℓ <;> simp
  rw [toSmooth_inf, hℓ_eq, flArithEvalFrom_inf, flArithEvalFrom_litToNNF,
    arithEval_inf, arithEval_litToNNF]
  exact (hl.rnd_mul hrnd hε1 ih).mono hrnd.eps_nonneg hε1.le (by split_ifs <;> omega)

private lemma hasRoundDepth_toSmooth_sup_of_le {X : Type*} [DecidableEq X]
    {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1)
    {W WHat : Literal X → ℝ} (hW : ∀ ℓ, 0 ≤ W ℓ)
    (hWHat : ∀ ℓ, approxError (WHat ℓ) (W ℓ) ≤ ε)
    {a b : NNFFormula X} (da db : ℕ)
    (ha : HasRoundDepth ε da (flArithEvalFrom rnd WHat (toSmooth a)) (arithEval W (toSmooth a)))
    (hb : HasRoundDepth ε db (flArithEvalFrom rnd WHat (toSmooth b)) (arithEval W (toSmooth b)))
    (hbound_a : da + 3 * ((nnfVars (toSmooth a) ∪ nnfVars (toSmooth b)) \
      nnfVars (toSmooth a)).card ≤ 3 * (nnfVars (.sup a b)).card - 2)
    (hbound_b : db + 3 * ((nnfVars (toSmooth a) ∪ nnfVars (toSmooth b)) \
      nnfVars (toSmooth b)).card ≤ 3 * (nnfVars (.sup a b)).card - 2)
    (hcard2 : 2 ≤ (nnfVars (.sup a b)).card) :
    HasRoundDepth ε (if (nnfVars (.sup a b)).card ≤ 1 then 1 else 3 * (nnfVars (.sup a b)).card - 1)
      (flArithEvalFrom rnd WHat (toSmooth (.sup a b))) (arithEval W (toSmooth (.sup a b))) := by
  set V := nnfVars (toSmooth a) ∪ nnfVars (toSmooth b)
  have hpa := (hasRoundDepth_padVars_sdiff V hrnd hε1 hW hWHat ha).mono
    hrnd.eps_nonneg hε1.le hbound_a
  have hpb := (hasRoundDepth_padVars_sdiff V hrnd hε1 hW hWHat hb).mono
    hrnd.eps_nonneg hε1.le hbound_b
  rw [ite_eq_right_iff.mpr (by omega), toSmooth_sup]
  dsimp only
  simp only [flArithEvalFrom_sup, arithEval_sup]
  exact (hpa.rnd_add hrnd hε1 hpb).mono hrnd.eps_nonneg hε1.le (by omega)

/-- Smoothing a Decision-DNNF formula `φ` over `n = (nnfVars φ).card` variables satisfies
rounding depth `if n ≤ 1 then 1 else 3 * n - 1`. -/
theorem hasRoundDepth_toSmooth {X : Type*} [DecidableEq X] {φ : NNFFormula X}
    (hφ : IsDecisionDNNF φ) {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1)
    {W WHat : Literal X → ℝ} (hW : ∀ ℓ, 0 ≤ W ℓ)
    (hWHat : ∀ ℓ, approxError (WHat ℓ) (W ℓ) ≤ ε) :
    HasRoundDepth ε (if (nnfVars φ).card ≤ 1 then 1 else 3 * (nnfVars φ).card - 1)
      (flArithEvalFrom rnd WHat (toSmooth φ)) (arithEval W (toSmooth φ)) := by
  have hε0 : 0 ≤ ε := hrnd.eps_nonneg
  induction hφ with
  | posVar x =>
    simpa using hasRoundDepth_one_of_approxError_le (hW (.pos x)) hε0 hε1 (hWHat (.pos x))
  | negVar x =>
    simpa using hasRoundDepth_one_of_approxError_le (hW (.neg x)) hε0 hε1 (hWHat (.neg x))
  | @inf φ₁ φ₂ hdisj h₁ h₂ ih₁ ih₂ =>
    have hc : (nnfVars (.inf φ₁ φ₂)).card = (nnfVars φ₁).card + (nnfVars φ₂).card := by
      rw [nnfVars_inf, Finset.card_union_of_disjoint hdisj]
    have := h₁.one_le_card_nnfVars; have := h₂.one_le_card_nnfVars
    simp only [toSmooth_inf, flArithEvalFrom_inf, arithEval_inf]
    exact (ih₁.rnd_mul hrnd hε1 ih₂).mono hε0 hε1.le (by split_ifs <;> omega)
  | @decision x φ₁ φ₂ hx₁ hx₂ h₁ h₂ ih₁ ih₂ =>
    have hV : nnfVars (toSmooth (.inf (.posVar x) φ₁)) ∪
        nnfVars (toSmooth (.inf (.negVar x) φ₂)) =
        nnfVars (.sup (.inf (.posVar x) φ₁) (.inf (.negVar x) φ₂)) := by
      simp [nnfVars_toSmooth]
    have ha_sub : nnfVars (toSmooth (.inf (.posVar x) φ₁)) ⊆
        nnfVars (.sup (.inf (.posVar x) φ₁) (.inf (.negVar x) φ₂)) := by
      rw [← hV]; exact Finset.subset_union_left
    have hb_sub : nnfVars (toSmooth (.inf (.negVar x) φ₂)) ⊆
        nnfVars (.sup (.inf (.posVar x) φ₁) (.inf (.negVar x) φ₂)) := by
      rw [← hV]; exact Finset.subset_union_right
    have ha_card : (nnfVars (toSmooth (.inf (.posVar x) φ₁))).card = 1 + (nnfVars φ₁).card := by
      rw [nnfVars_toSmooth, nnfVars_inf, nnfVars_posVar, Finset.singleton_union,
        Finset.card_insert_of_notMem hx₁]; omega
    have hb_card : (nnfVars (toSmooth (.inf (.negVar x) φ₂))).card = 1 + (nnfVars φ₂).card := by
      rw [nnfVars_toSmooth, nnfVars_inf, nnfVars_negVar, Finset.singleton_union,
        Finset.card_insert_of_notMem hx₂]; omega
    have ha_sdiff := Finset.card_sdiff_add_card_eq_card ha_sub
    have hb_sdiff := Finset.card_sdiff_add_card_eq_card hb_sub
    have h1 := h₁.one_le_card_nnfVars; have h2 := h₂.one_le_card_nnfVars
    have hcard_le : 1 + (nnfVars φ₁).card ≤
        (nnfVars (.sup (.inf (.posVar x) φ₁) (.inf (.negVar x) φ₂))).card := by
      rw [← ha_card]; exact Finset.card_le_card ha_sub
    have ha := hasRoundDepth_toSmooth_lit_inf hrnd hε1 hW hWHat (.pos x) h1 ih₁
    have hb := hasRoundDepth_toSmooth_lit_inf hrnd hε1 hW hWHat (.neg x) h2 ih₂
    rw [litToNNF_pos] at ha; rw [litToNNF_neg] at hb
    exact hasRoundDepth_toSmooth_sup_of_le hrnd hε1 hW hWHat
      (3 * (nnfVars φ₁).card + 1) (3 * (nnfVars φ₂).card + 1) ha hb
      (by rw [hV]; omega) (by rw [hV]; omega) (by omega)
  | @decision_symm x φ₁ φ₂ hx₁ hx₂ h₁ h₂ ih₁ ih₂ =>
    have hV : nnfVars (toSmooth (.inf (.negVar x) φ₁)) ∪
        nnfVars (toSmooth (.inf (.posVar x) φ₂)) =
        nnfVars (.sup (.inf (.negVar x) φ₁) (.inf (.posVar x) φ₂)) := by
      simp [nnfVars_toSmooth]
    have ha_sub : nnfVars (toSmooth (.inf (.negVar x) φ₁)) ⊆
        nnfVars (.sup (.inf (.negVar x) φ₁) (.inf (.posVar x) φ₂)) := by
      rw [← hV]; exact Finset.subset_union_left
    have hb_sub : nnfVars (toSmooth (.inf (.posVar x) φ₂)) ⊆
        nnfVars (.sup (.inf (.negVar x) φ₁) (.inf (.posVar x) φ₂)) := by
      rw [← hV]; exact Finset.subset_union_right
    have ha_card : (nnfVars (toSmooth (.inf (.negVar x) φ₁))).card = 1 + (nnfVars φ₁).card := by
      rw [nnfVars_toSmooth, nnfVars_inf, nnfVars_negVar, Finset.singleton_union,
        Finset.card_insert_of_notMem hx₁]; omega
    have hb_card : (nnfVars (toSmooth (.inf (.posVar x) φ₂))).card = 1 + (nnfVars φ₂).card := by
      rw [nnfVars_toSmooth, nnfVars_inf, nnfVars_posVar, Finset.singleton_union,
        Finset.card_insert_of_notMem hx₂]; omega
    have ha_sdiff := Finset.card_sdiff_add_card_eq_card ha_sub
    have hb_sdiff := Finset.card_sdiff_add_card_eq_card hb_sub
    have h1 := h₁.one_le_card_nnfVars; have h2 := h₂.one_le_card_nnfVars
    have hcard_le : 1 + (nnfVars φ₁).card ≤
        (nnfVars (.sup (.inf (.negVar x) φ₁) (.inf (.posVar x) φ₂))).card := by
      rw [← ha_card]; exact Finset.card_le_card ha_sub
    have ha := hasRoundDepth_toSmooth_lit_inf hrnd hε1 hW hWHat (.neg x) h1 ih₁
    have hb := hasRoundDepth_toSmooth_lit_inf hrnd hε1 hW hWHat (.pos x) h2 ih₂
    rw [litToNNF_neg] at ha; rw [litToNNF_pos] at hb
    exact hasRoundDepth_toSmooth_sup_of_le hrnd hε1 hW hWHat
      (3 * (nnfVars φ₁).card + 1) (3 * (nnfVars φ₂).card + 1) ha hb
      (by rw [hV]; omega) (by rw [hV]; omega) (by omega)
  | @decision_pos_left x φ₁ hx₁ h₁ ih₁ =>
    have hV : nnfVars (toSmooth (.inf (.posVar x) φ₁)) ∪ nnfVars (toSmooth (.negVar x)) =
        nnfVars (.sup (.inf (.posVar x) φ₁) (.negVar x)) := by
      simp [nnfVars_toSmooth]
    have htot : (nnfVars (.sup (.inf (.posVar x) φ₁) (.negVar x))).card =
        1 + (nnfVars φ₁).card := by
      have hv : nnfVars (.sup (.inf (.posVar x) φ₁) (.negVar x)) = insert x (nnfVars φ₁) := by
        ext y; simp
      rw [hv, Finset.card_insert_of_notMem hx₁]; omega
    have ha_card : (nnfVars (toSmooth (.inf (.posVar x) φ₁))).card = 1 + (nnfVars φ₁).card := by
      rw [nnfVars_toSmooth, nnfVars_inf, nnfVars_posVar, Finset.singleton_union,
        Finset.card_insert_of_notMem hx₁]; omega
    have hb_sub : nnfVars (toSmooth (.negVar x)) ⊆
        nnfVars (.sup (.inf (.posVar x) φ₁) (.negVar x)) := by
      rw [← hV]; exact Finset.subset_union_right
    have ha_sdiff : (nnfVars (.sup (.inf (.posVar x) φ₁) (.negVar x)) \
        nnfVars (toSmooth (.inf (.posVar x) φ₁))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, ← hV]
      intro y hy
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact hy1
      · simp only [nnfVars_toSmooth, nnfVars_negVar, Finset.mem_singleton] at hy2
        subst hy2
        simp [nnfVars_toSmooth]
    have hb_sdiff := Finset.card_sdiff_add_card_eq_card hb_sub
    have hb_card : (nnfVars (toSmooth (.negVar x))).card = 1 := by
      rw [nnfVars_toSmooth, nnfVars_negVar, Finset.card_singleton]
    have h1 := h₁.one_le_card_nnfVars
    have ha := hasRoundDepth_toSmooth_lit_inf hrnd hε1 hW hWHat (.pos x) h1 ih₁
    rw [litToNNF_pos] at ha
    have hl : HasRoundDepth ε 1
        (flArithEvalFrom rnd WHat (toSmooth (.negVar x))) (arithEval W (toSmooth (.negVar x))) := by
      rw [toSmooth_negVar, flArithEvalFrom_negVar, arithEval_negVar]
      exact hasRoundDepth_one_of_approxError_le (hW (.neg x)) hε0 hε1 (hWHat (.neg x))
    exact hasRoundDepth_toSmooth_sup_of_le hrnd hε1 hW hWHat
      (3 * (nnfVars φ₁).card + 1) 1 ha hl
      (by rw [hV, ha_sdiff]; omega) (by rw [hV]; omega) (by omega)
  | @decision_pos_right x φ₂ hx₂ h₂ ih₂ =>
    have hV : nnfVars (toSmooth (.posVar x)) ∪ nnfVars (toSmooth (.inf (.negVar x) φ₂)) =
        nnfVars (.sup (.posVar x) (.inf (.negVar x) φ₂)) := by
      simp [nnfVars_toSmooth]
    have htot : (nnfVars (.sup (.posVar x) (.inf (.negVar x) φ₂))).card =
        1 + (nnfVars φ₂).card := by
      have hv : nnfVars (.sup (.posVar x) (.inf (.negVar x) φ₂)) = insert x (nnfVars φ₂) := by
        ext y; simp
      rw [hv, Finset.card_insert_of_notMem hx₂]; omega
    have ha_sub : nnfVars (toSmooth (.posVar x)) ⊆
        nnfVars (.sup (.posVar x) (.inf (.negVar x) φ₂)) := by
      rw [← hV]; exact Finset.subset_union_left
    have hb_sdiff : (nnfVars (.sup (.posVar x) (.inf (.negVar x) φ₂)) \
        nnfVars (toSmooth (.inf (.negVar x) φ₂))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, ← hV]
      intro y hy
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · simp only [nnfVars_toSmooth, nnfVars_posVar, Finset.mem_singleton] at hy1
        subst hy1
        simp [nnfVars_toSmooth]
      · exact hy2
    have ha_sdiff := Finset.card_sdiff_add_card_eq_card ha_sub
    have ha_card : (nnfVars (toSmooth (.posVar x))).card = 1 := by
      rw [nnfVars_toSmooth, nnfVars_posVar, Finset.card_singleton]
    have h2 := h₂.one_le_card_nnfVars
    have hl : HasRoundDepth ε 1
        (flArithEvalFrom rnd WHat (toSmooth (.posVar x))) (arithEval W (toSmooth (.posVar x))) := by
      rw [toSmooth_posVar, flArithEvalFrom_posVar, arithEval_posVar]
      exact hasRoundDepth_one_of_approxError_le (hW (.pos x)) hε0 hε1 (hWHat (.pos x))
    have hb := hasRoundDepth_toSmooth_lit_inf hrnd hε1 hW hWHat (.neg x) h2 ih₂
    rw [litToNNF_neg] at hb
    exact hasRoundDepth_toSmooth_sup_of_le hrnd hε1 hW hWHat
      1 (3 * (nnfVars φ₂).card + 1) hl hb
      (by rw [hV]; omega) (by rw [hV, hb_sdiff]; omega) (by omega)
  | @decision_neg_left x φ₁ hx₁ h₁ ih₁ =>
    have hV : nnfVars (toSmooth (.inf (.negVar x) φ₁)) ∪ nnfVars (toSmooth (.posVar x)) =
        nnfVars (.sup (.inf (.negVar x) φ₁) (.posVar x)) := by
      simp [nnfVars_toSmooth]
    have htot : (nnfVars (.sup (.inf (.negVar x) φ₁) (.posVar x))).card =
        1 + (nnfVars φ₁).card := by
      have hv : nnfVars (.sup (.inf (.negVar x) φ₁) (.posVar x)) = insert x (nnfVars φ₁) := by
        ext y; simp
      rw [hv, Finset.card_insert_of_notMem hx₁]; omega
    have hb_sub : nnfVars (toSmooth (.posVar x)) ⊆
        nnfVars (.sup (.inf (.negVar x) φ₁) (.posVar x)) := by
      rw [← hV]; exact Finset.subset_union_right
    have ha_sdiff : (nnfVars (.sup (.inf (.negVar x) φ₁) (.posVar x)) \
        nnfVars (toSmooth (.inf (.negVar x) φ₁))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, ← hV]
      intro y hy
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact hy1
      · simp only [nnfVars_toSmooth, nnfVars_posVar, Finset.mem_singleton] at hy2
        subst hy2
        simp [nnfVars_toSmooth]
    have hb_sdiff := Finset.card_sdiff_add_card_eq_card hb_sub
    have hb_card : (nnfVars (toSmooth (.posVar x))).card = 1 := by
      rw [nnfVars_toSmooth, nnfVars_posVar, Finset.card_singleton]
    have h1 := h₁.one_le_card_nnfVars
    have ha := hasRoundDepth_toSmooth_lit_inf hrnd hε1 hW hWHat (.neg x) h1 ih₁
    rw [litToNNF_neg] at ha
    have hl : HasRoundDepth ε 1
        (flArithEvalFrom rnd WHat (toSmooth (.posVar x))) (arithEval W (toSmooth (.posVar x))) := by
      rw [toSmooth_posVar, flArithEvalFrom_posVar, arithEval_posVar]
      exact hasRoundDepth_one_of_approxError_le (hW (.pos x)) hε0 hε1 (hWHat (.pos x))
    exact hasRoundDepth_toSmooth_sup_of_le hrnd hε1 hW hWHat
      (3 * (nnfVars φ₁).card + 1) 1 ha hl
      (by rw [hV, ha_sdiff]; omega) (by rw [hV]; omega) (by omega)
  | @decision_neg_right x φ₂ hx₂ h₂ ih₂ =>
    have hV : nnfVars (toSmooth (.negVar x)) ∪ nnfVars (toSmooth (.inf (.posVar x) φ₂)) =
        nnfVars (.sup (.negVar x) (.inf (.posVar x) φ₂)) := by
      simp [nnfVars_toSmooth]
    have htot : (nnfVars (.sup (.negVar x) (.inf (.posVar x) φ₂))).card =
        1 + (nnfVars φ₂).card := by
      have hv : nnfVars (.sup (.negVar x) (.inf (.posVar x) φ₂)) = insert x (nnfVars φ₂) := by
        ext y; simp
      rw [hv, Finset.card_insert_of_notMem hx₂]; omega
    have ha_sub : nnfVars (toSmooth (.negVar x)) ⊆
        nnfVars (.sup (.negVar x) (.inf (.posVar x) φ₂)) := by
      rw [← hV]; exact Finset.subset_union_left
    have hb_sdiff : (nnfVars (.sup (.negVar x) (.inf (.posVar x) φ₂)) \
        nnfVars (toSmooth (.inf (.posVar x) φ₂))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, ← hV]
      intro y hy
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · simp only [nnfVars_toSmooth, nnfVars_negVar, Finset.mem_singleton] at hy1
        subst hy1
        simp [nnfVars_toSmooth]
      · exact hy2
    have ha_sdiff := Finset.card_sdiff_add_card_eq_card ha_sub
    have ha_card : (nnfVars (toSmooth (.negVar x))).card = 1 := by
      rw [nnfVars_toSmooth, nnfVars_negVar, Finset.card_singleton]
    have h2 := h₂.one_le_card_nnfVars
    have hl : HasRoundDepth ε 1
        (flArithEvalFrom rnd WHat (toSmooth (.negVar x))) (arithEval W (toSmooth (.negVar x))) := by
      rw [toSmooth_negVar, flArithEvalFrom_negVar, arithEval_negVar]
      exact hasRoundDepth_one_of_approxError_le (hW (.neg x)) hε0 hε1 (hWHat (.neg x))
    have hb := hasRoundDepth_toSmooth_lit_inf hrnd hε1 hW hWHat (.pos x) h2 ih₂
    rw [litToNNF_pos] at hb
    exact hasRoundDepth_toSmooth_sup_of_le hrnd hε1 hW hWHat
      1 (3 * (nnfVars φ₂).card + 1) hl hb
      (by rw [hV]; omega) (by rw [hV, hb_sdiff]; omega) (by omega)

/-- Full ambient smoothing `toSmoothFull φ` over finite `X` has rounding depth
`if Fintype.card X ≤ 1 then 1 else 3 * Fintype.card X - 1` when `IsDecisionDNNF φ`. -/
theorem hasRoundDepth_toSmoothFull {X : Type*} [Fintype X] [DecidableEq X]
    {φ : NNFFormula X} (hφ : IsDecisionDNNF φ) {ε : ℝ} {rnd : ℝ → ℝ}
    (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1)
    {W WHat : Literal X → ℝ} (hW : ∀ ℓ, 0 ≤ W ℓ)
    (hWHat : ∀ ℓ, approxError (WHat ℓ) (W ℓ) ≤ ε) :
    HasRoundDepth ε (if Fintype.card X ≤ 1 then 1 else 3 * Fintype.card X - 1)
      (flArithEvalFrom rnd WHat (toSmoothFull φ)) (arithEval W (toSmoothFull φ)) := by
  have h1 := hφ.one_le_card_nnfVars
  have hle : (nnfVars φ).card ≤ Fintype.card X := Finset.card_le_univ _
  have hs : (nnfVars φ).card + ((Finset.univ : Finset X) \ nnfVars (toSmooth φ)).card =
      Fintype.card X := by
    rw [nnfVars_toSmooth, ← Finset.card_univ, add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (nnfVars φ))
  have hpad := hasRoundDepth_padVars_sdiff Finset.univ hrnd hε1 hW hWHat
    (hasRoundDepth_toSmooth hφ hrnd hε1 hW hWHat)
  rw [toSmoothFull_def]
  exact hpad.mono hrnd.eps_nonneg hε1.le (by split_ifs <;> omega)

/-- Non-empty binary association tree representing an arbitrary parenthesization of a product. -/
inductive ProdTree (α : Type*) : Type _ where
  /-- Single-factor leaf `a`. -/
  | leaf (a : α) : ProdTree α
  /-- Binary product node multiplying left and right subtrees. -/
  | node (l r : ProdTree α) : ProdTree α

namespace ProdTree
variable {α : Type*}
/-- Left-to-right list of leaf labels in a `ProdTree`. -/
def leaves : ProdTree α → List α
  | .leaf a => [a] | .node l r => l.leaves ++ r.leaves
@[simp, grind =] lemma leaves_leaf (a : α) : (leaf a).leaves = [a] := by rfl
@[simp, grind =] lemma leaves_node (l r : ProdTree α) :
    (node l r).leaves = l.leaves ++ r.leaves := by rfl
/-- Every `ProdTree` has at least one leaf. -/
theorem one_le_length_leaves (t : ProdTree α) : 1 ≤ t.leaves.length := by
  induction t with | leaf _ => simp | node _ _ ihl _ => simp; omega
/-- Exact real product over a `ProdTree`. -/
def exactProd (s : α → ℝ) : ProdTree α → ℝ
  | .leaf a => s a | .node l r => l.exactProd s * r.exactProd s
@[simp, grind =] lemma exactProd_leaf (s : α → ℝ) (a : α) : (leaf a).exactProd s = s a := by rfl
@[simp, grind =] lemma exactProd_node (s : α → ℝ) (l r : ProdTree α) :
    (node l r).exactProd s = l.exactProd s * r.exactProd s := by rfl
/-- `exactProd` equals `(t.leaves.map s).prod`. -/
theorem exactProd_eq_list_prod (s : α → ℝ) (t : ProdTree α) :
    t.exactProd s = (t.leaves.map s).prod := by
  induction t with | leaf _ => simp | node _ _ ihl ihr => simp [ihl, ihr]
/-- `exactProd` depends only on the permutation class of `t.leaves`. -/
theorem exactProd_eq_of_perm (s : α → ℝ) {t : ProdTree α} {xs : List α}
    (hp : t.leaves.Perm xs) : t.exactProd s = (xs.map s).prod :=
  (exactProd_eq_list_prod s t).trans (hp.map s).prod_eq
/-- Rounded floating-point product over `ProdTree` from pre-rounded leaf values `sHat`. -/
def flProdFrom (rnd : ℝ → ℝ) (sHat : α → ℝ) : ProdTree α → ℝ
  | .leaf a => sHat a | .node l r => rnd (l.flProdFrom rnd sHat * r.flProdFrom rnd sHat)
@[simp, grind =] lemma flProdFrom_leaf (rnd : ℝ → ℝ) (sHat : α → ℝ) (a : α) :
    (leaf a).flProdFrom rnd sHat = sHat a := by rfl
@[simp, grind =] lemma flProdFrom_node (rnd : ℝ → ℝ) (sHat : α → ℝ) (l r : ProdTree α) :
    (node l r).flProdFrom rnd sHat =
      rnd (l.flProdFrom rnd sHat * r.flProdFrom rnd sHat) := by rfl
/-- Rounded floating-point product over `ProdTree` rounding each leaf `s a` via `rnd`. -/
def flProd (rnd : ℝ → ℝ) (s : α → ℝ) (t : ProdTree α) : ℝ := t.flProdFrom rnd (fun a ↦ rnd (s a))
lemma flProd_def (rnd : ℝ → ℝ) (s : α → ℝ) (t : ProdTree α) :
    t.flProd rnd s = t.flProdFrom rnd (fun a ↦ rnd (s a)) := by rfl
/-- Right-associated `ProdTree` built from a non-empty list. -/
def ofNonemptyList : (xs : List α) → xs ≠ [] → ProdTree α
  | [a], _ => .leaf a
  | a :: b :: rest, _ => .node (.leaf a) (ofNonemptyList (b :: rest) (List.cons_ne_nil b rest))
@[simp, grind =] lemma ofNonemptyList_singleton (a : α) (h : [a] ≠ []) :
    ofNonemptyList [a] h = .leaf a := by rfl
@[simp, grind =] lemma ofNonemptyList_cons_cons (a b : α) (rest : List α) (h) :
    ofNonemptyList (a :: b :: rest) h =
      .node (.leaf a) (ofNonemptyList (b :: rest) (List.cons_ne_nil b rest)) := by rfl
@[simp, grind =] theorem leaves_ofNonemptyList (xs : List α) (h : xs ≠ []) :
    (ofNonemptyList xs h).leaves = xs := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with | nil => rfl | cons b rest' => simp [ofNonemptyList, ih (List.cons_ne_nil _ _)]
/-- If `rnd 0 = 0` and some leaf `a ∈ t.leaves` has `sHat a = 0`, then
`t.flProdFrom rnd sHat = 0`. -/
theorem flProdFrom_eq_zero_of_mem {rnd : ℝ → ℝ} (hr0 : rnd 0 = 0) {sHat : α → ℝ}
    {t : ProdTree α} {a : α} (ha : a ∈ t.leaves) (hz : sHat a = 0) :
    t.flProdFrom rnd sHat = 0 := by
  induction t with
  | leaf b => rcases List.mem_singleton.mp ha with rfl; exact hz
  | node l r ihl ihr =>
    rcases List.mem_append.mp ha with hl | hr
    · rw [flProdFrom_node, ihl hl, zero_mul, hr0]
    · rw [flProdFrom_node, ihr hr, mul_zero, hr0]
/-- `ERD` product over a `ProdTree`. -/
noncomputable def erdProd (s : α → ℝ) : ProdTree α → ERD
  | .leaf a => ERD.ofReal (s a) | .node l r => ERD.mul (l.erdProd s) (r.erdProd s)
@[simp, grind =] theorem toReal_erdProd (s : α → ℝ) (t : ProdTree α) :
    (t.erdProd s).toReal = t.flProd (rnBinade 53) s := by
  rw [flProd_def]
  induction t with | leaf _ => simp [erdProd] | node _ _ ihl ihr => simp [erdProd, ihl, ihr]
end ProdTree

/-- Rounding depth of an arbitrary binary product tree `t` with `n = t.leaves.length` leaves is
`2 * n - 1`. -/
theorem hasRoundDepth_flProdFrom {α : Type*} (t : ProdTree α) {ε : ℝ} {rnd : ℝ → ℝ}
    (hrnd : IsValidRounding ε rnd) (hε1 : ε < 1) {s sHat : α → ℝ}
    (hs : ∀ a, 0 ≤ s a) (hsHat : ∀ a, approxError (sHat a) (s a) ≤ ε) :
    HasRoundDepth ε (2 * t.leaves.length - 1) (t.flProdFrom rnd sHat) (t.exactProd s) := by
  have hε0 : 0 ≤ ε := hrnd.eps_nonneg
  induction t with
  | leaf a => simpa using hasRoundDepth_one_of_approxError_le (hs a) hε0 hε1 (hsHat a)
  | node l r ihl ihr =>
    have := l.one_le_length_leaves; have := r.one_le_length_leaves
    have heq : (2 * l.leaves.length - 1) + (2 * r.leaves.length - 1) + 1 =
        2 * (l.leaves ++ r.leaves).length - 1 := by simp; omega
    simpa [heq] using ihl.rnd_mul hrnd hε1 ihr

/-- Floating-point product over any binary association tree `t` of `n = t.leaves.length` nonnegative
factors with `n ≤ 1 / (2 * √ε)` has `approxError` at most `(3 * n - 2) * ε`. -/
theorem lemma_approx_product {α : Type*} (t : ProdTree α) {ε : ℝ} {rnd : ℝ → ℝ}
    (hrnd : IsValidRounding ε rnd) (hε : 0 < ε)
    (hn : (t.leaves.length : ℝ) ≤ 1 / (2 * Real.sqrt ε))
    {s sHat : α → ℝ} (hs : ∀ a, 0 ≤ s a) (hsHat : ∀ a, approxError (sHat a) (s a) ≤ ε) :
    approxError (t.flProdFrom rnd sHat) (t.exactProd s) ≤
      (3 * (t.leaves.length : ℝ) - 2) * ε := by
  cases t with
  | leaf a =>
    rw [ProdTree.flProdFrom_leaf, ProdTree.exactProd_leaf, ProdTree.leaves_leaf,
      List.length_singleton, Nat.cast_one]
    linarith [hsHat a]
  | node l r =>
    set n := (ProdTree.node l r).leaves.length
    have hn2 : 2 ≤ n := by
      have := l.one_le_length_leaves; have := r.one_le_length_leaves; dsimp [n]; simp; omega
    obtain ⟨h4n2, hε4⟩ := four_mul_sq_eps_le_one (by omega : 1 ≤ n) hε hn
    have hdepth := hasRoundDepth_flProdFrom (.node l r) hrnd (by linarith) hs hsHat
    have hm_cast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul]; norm_num
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hm_lt1 : ((2 * n - 1 : ℕ) : ℝ) * ε < 1 := by
      rw [hm_cast]; nlinarith [sq_nonneg ((n : ℝ) - 2)]
    refine le_trans (hdepth.approxError_le_div hε.le hm_lt1) ?_
    rw [hm_cast, div_le_iff₀ (sub_pos.mpr (by rwa [hm_cast] at hm_lt1))]
    set k : ℝ := (n : ℝ) - 2
    have hk : 0 ≤ k := by dsimp [k]; linarith
    have hpoly : (3 * (n : ℝ) - 2) * (2 * (n : ℝ) - 1) ≤ 4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
      nlinarith [pow_nonneg hk 3, sq_nonneg k,
        show 4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) - (3 * (n : ℝ) - 2) * (2 * (n : ℝ) - 1) =
          4 * k ^ 3 + 14 * k ^ 2 + 15 * k + 4 by dsimp [k]; ring]
    have hmul : (3 * (n : ℝ) - 2) * (2 * (n : ℝ) - 1) * ε ≤ (n : ℝ) - 1 := by
      calc (3 * (n : ℝ) - 2) * (2 * (n : ℝ) - 1) * ε
          ≤ 4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ε := mul_le_mul_of_nonneg_right hpoly hε.le
        _ = ((n : ℝ) - 1) * (4 * (n : ℝ) ^ 2 * ε) := by ring
        _ ≤ ((n : ℝ) - 1) * 1 := mul_le_mul_of_nonneg_left h4n2 (by linarith)
        _ = (n : ℝ) - 1 := mul_one _
    nlinarith

end Papers.arxiv_2508_06264
