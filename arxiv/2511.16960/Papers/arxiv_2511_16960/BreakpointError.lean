module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibshankar Dey, Sanjay Mehrotra, Anirudh
   Subramanyam, "On Solving Chance-Constrained Models with Gaussian Mixture Distribution",
   arXiv:2511.16960, https://arxiv.org/abs/2511.16960v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16960.PwlInnerApprox
public import PaperLib.Probability.GaussianTail.NormalCdfCurvature

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Breakpoint Error Bounds for Outer and Inner PWL Normal CDF Approximations

This module formalizes the second-derivative curvature monotonicity property (`Proposition 4`),
the breakpoint-to-error bounds for the outer and inner piecewise linear approximations `\bar{\Phi}`
(`Lemma 1`) and `\underline{\Phi}` (`Lemma 5`), and explicit counterexamples showing that the
tail assumptions `1 - \Phi(\check{z}_R) \le \tau` and `\Phi(\check{z}_{-L}) \le \tau` cannot be
omitted from `Lemma 1` or `Lemma 5`.

## Main declarations

- `Papers.arxiv_2511_16960.normalCdfCurvatureBound_pos_of_lt`,
  `Papers.arxiv_2511_16960.normalCdfCurvatureBound_neg`: positivity and reflection symmetry of
  `normalCdfCurvatureBound`.
- `Papers.arxiv_2511_16960.curvature_piecewise_monotone`: piecewise monotonicity and global
  extrema of `\Phi''` (`Proposition 4`).
- `Papers.arxiv_2511_16960.barPhi_sub_cdf_le_of_Icc_zPos`,
  `Papers.arxiv_2511_16960.barPhi_sub_cdf_le_of_Icc_zNeg`,
  `Papers.arxiv_2511_16960.barPhi_sub_cdf_le_of_ge_zPos_last`,
  `Papers.arxiv_2511_16960.barPhi_sub_cdf_le_of_le_zNeg_last`,
  `Papers.arxiv_2511_16960.barPhi_sub_cdf_le_of_nonneg`,
  `Papers.arxiv_2511_16960.barPhi_sub_cdf_le_of_neg`,
  `barPhi_sub_cdf_le_global`: repaired `Lemma 1` with explicit tail hypotheses.
- `Papers.arxiv_2511_16960.cdf_sub_underPhi_le_of_Icc_zPos`,
  `Papers.arxiv_2511_16960.cdf_sub_underPhi_le_of_Icc_zNeg`,
  `Papers.arxiv_2511_16960.cdf_sub_underPhi_le_of_ge_zPos_last`,
  `Papers.arxiv_2511_16960.cdf_sub_underPhi_le_of_le_zNeg_last`,
  `Papers.arxiv_2511_16960.cdf_sub_underPhi_le_of_nonneg`,
  `Papers.arxiv_2511_16960.cdf_sub_underPhi_le_of_neg`,
  `cdf_sub_underPhi_le_global`: repaired `Lemma 5` with explicit tail hypotheses.
- `Papers.arxiv_2511_16960.lemma1_omitted_tail_counterexample`,
  `Papers.arxiv_2511_16960.lemma5_omitted_tail_counterexample`: counterexamples showing failure of
  literal `Lemma 1` and `Lemma 5` when the tail conditions are omitted.

## Source correspondence

Anchored to `INFORMS-IJOC-Template.tex` (`arXiv:2511.16960v1`):
- `Lemma 1` `\label{lem: epsilon-reltn-z-phi-outer}` (L669–L676, proof L1438–L1556).
- `Proposition 4` `\label{prop: curv-property}` (L1564–L1597).
- `Lemma 5` `\label{lem: epsilon-reltn-z-phi-inner}` (L1666–L1677).

## Formalization Notes

- `Lemma 1` (L669–L676) and `Lemma 5` (L1666–L1673) omit the tail bounds
  `1 - \Phi(\check{z}_R) \le \tau` on `z \ge 0` and `\Phi(\check{z}_{-L}) \le \tau` on `z < 0`,
  despite motivating them in the preceding prose; `lemma1_omitted_tail_counterexample` and
  `lemma5_omitted_tail_counterexample` witness failure on `[-0.1, 0.1]` at `\tau = 0.01`.
-/

public section

noncomputable section

open ProbabilityTheory Set

namespace Papers.arxiv_2511_16960

/-! ### 1. Curvature Helpers, Symmetry, and Piecewise Monotonicity -/

/-- On any nondegenerate closed interval `[a, b]` with `a < b`, the compact-interval curvature
bound `normalCdfCurvatureBound a b` is strictly positive. -/
theorem normalCdfCurvatureBound_pos_of_lt {a b : ℝ} (hab : a < b) :
    0 < normalCdfCurvatureBound a b := by
  by_cases ha : a = 0
  · have hb : 0 < b := ha ▸ hab
    have hneg : normalCdfSecondDeriv b < 0 := normalCdfSecondDeriv_neg_of_pos hb
    exact (abs_pos.mpr hneg.ne).trans_le
      (abs_normalCdfSecondDeriv_le_curvatureBound ⟨hab.le, le_rfl⟩)
  · have hne : normalCdfSecondDeriv a ≠ 0 := by
      rw [normalCdfSecondDeriv_def]
      exact mul_ne_zero (neg_ne_zero.mpr ha) (gaussianPDFReal_pos 0 1 a one_ne_zero).ne'
    exact (abs_pos.mpr hne).trans_le
      (abs_normalCdfSecondDeriv_le_curvatureBound ⟨le_rfl, hab.le⟩)

/-- Reflection symmetry of the compact-interval curvature bound:
`normalCdfCurvatureBound (-b) (-a) = normalCdfCurvatureBound a b`. -/
theorem normalCdfCurvatureBound_neg {a b : ℝ} :
    normalCdfCurvatureBound (-b) (-a) = normalCdfCurvatureBound a b := by
  refine le_antisymm ?_ ?_
  · refine normalCdfCurvatureBound_le_of_forall (normalCdfCurvatureBound_nonneg a b) fun z hz ↦ ?_
    rw [← abs_neg, ← normalCdfSecondDeriv_neg]
    exact abs_normalCdfSecondDeriv_le_curvatureBound ⟨by linarith [hz.2], by linarith [hz.1]⟩
  · refine normalCdfCurvatureBound_le_of_forall
        (normalCdfCurvatureBound_nonneg (-b) (-a)) fun z hz ↦ ?_
    rw [← abs_neg, ← normalCdfSecondDeriv_neg]
    exact abs_normalCdfSecondDeriv_le_curvatureBound ⟨by linarith [hz.2], by linarith [hz.1]⟩

/-- Evaluation of the second derivative of the standard normal CDF at `1`. -/
theorem normalCdfSecondDeriv_one :
    normalCdfSecondDeriv 1 = -gaussianPDFReal 0 1 1 := by
  rw [normalCdfSecondDeriv_def, neg_one_mul]

/-- Evaluation of the second derivative of the standard normal CDF at `-1`. -/
theorem normalCdfSecondDeriv_neg_one :
    normalCdfSecondDeriv (-1) = gaussianPDFReal 0 1 1 := by
  rw [normalCdfSecondDeriv_neg, normalCdfSecondDeriv_one, neg_neg]

/-- Global upper bound `Φ''(z) ≤ Φ''(-1)` for all `z : ℝ`. -/
theorem normalCdfSecondDeriv_le_neg_one (z : ℝ) :
    normalCdfSecondDeriv z ≤ normalCdfSecondDeriv (-1) := by
  rw [normalCdfSecondDeriv_neg_one]
  exact (le_abs_self _).trans (abs_normalCdfSecondDeriv_le z)

/-- Global lower bound `Φ''(1) ≤ Φ''(z)` for all `z : ℝ`. -/
theorem normalCdfSecondDeriv_one_le (z : ℝ) :
    normalCdfSecondDeriv 1 ≤ normalCdfSecondDeriv z := by
  rw [normalCdfSecondDeriv_one]
  linarith [neg_le_of_abs_le (abs_normalCdfSecondDeriv_le z)]

/-- Piecewise monotonicity of the second derivative `Φ''(z)` on `(-∞, -1]`, `[-1, 1]`, and
`[1, ∞)`, together with its maximum `Φ''(-1) = φ(1)` on `(-∞, 0]` and minimum `Φ''(1) = -φ(1)` on
`[0, ∞)`. -/
theorem curvature_piecewise_monotone :
    StrictMonoOn normalCdfSecondDeriv (Set.Iic (-1 : ℝ)) ∧
      StrictAntiOn normalCdfSecondDeriv (Set.Icc (-1 : ℝ) 1) ∧
      StrictMonoOn normalCdfSecondDeriv (Set.Ici (1 : ℝ)) ∧
      IsGreatest (normalCdfSecondDeriv '' Set.Iic (0 : ℝ)) (normalCdfSecondDeriv (-1)) ∧
      normalCdfSecondDeriv (-1) = gaussianPDFReal 0 1 1 ∧
      IsLeast (normalCdfSecondDeriv '' Set.Ici (0 : ℝ)) (normalCdfSecondDeriv 1) ∧
      normalCdfSecondDeriv 1 = -gaussianPDFReal 0 1 1 := by
  refine ⟨strictMonoOn_normalCdfSecondDeriv_Iic, strictAntiOn_normalCdfSecondDeriv_Icc,
    strictMonoOn_normalCdfSecondDeriv_Ici, ?_, normalCdfSecondDeriv_neg_one, ?_,
    normalCdfSecondDeriv_one⟩
  · refine ⟨⟨-1, by norm_num, rfl⟩, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact normalCdfSecondDeriv_le_neg_one z
  · refine ⟨⟨1, by norm_num, rfl⟩, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact normalCdfSecondDeriv_one_le z

/-! ### Private Step-Size Algebraic Helpers -/

private lemma mul_sq_div_two_le_of_le_sqrt {C d τ : ℝ} (hC : 0 < C) (hd : 0 ≤ d)
    (hτ : 0 ≤ τ) (hstep : d ≤ Real.sqrt (2 * τ / C)) :
    C * d ^ 2 / 2 ≤ τ := by
  have hsq : d ^ 2 ≤ 2 * τ / C := by
    calc d ^ 2 ≤ (Real.sqrt (2 * τ / C)) ^ 2 := pow_le_pow_left₀ hd hstep 2
      _ = 2 * τ / C := Real.sq_sqrt (by positivity)
  calc C * d ^ 2 / 2 ≤ C * (2 * τ / C) / 2 := by gcongr
    _ = τ := by field_simp [hC.ne']

private lemma mul_sq_div_eight_le_of_le_two_mul_sqrt {C d τ : ℝ} (hC : 0 < C) (hd : 0 ≤ d)
    (hτ : 0 ≤ τ) (hstep : d ≤ 2 * Real.sqrt (2 * τ / C)) :
    C * d ^ 2 / 8 ≤ τ := by
  have hsq : d ^ 2 ≤ 4 * (2 * τ / C) := by
    calc d ^ 2 ≤ (2 * Real.sqrt (2 * τ / C)) ^ 2 := pow_le_pow_left₀ hd hstep 2
      _ = 4 * (Real.sqrt (2 * τ / C)) ^ 2 := by ring
      _ = 4 * (2 * τ / C) := by rw [Real.sq_sqrt (by positivity)]
  calc C * d ^ 2 / 8 ≤ C * (4 * (2 * τ / C)) / 8 := by gcongr
    _ = τ := by field_simp [hC.ne']; ring

/-! ### 2. Outer PWL Breakpoint Error Bounds -/

/-- Interval tangent-error bound on `[zPos i, zPos (i + 1)]` for the outer approximation
`\bar{\Phi}`. -/
theorem barPhi_sub_cdf_le_of_Icc_zPos {L R : ℕ} (B : ValidBreakpoints L R) {τ : ℝ}
    (hτ : 0 ≤ τ) (i : Fin R)
    (hstep : B.zPos i.succ - B.zPos i.castSucc ≤
      Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zPos i.castSucc) (B.zPos i.succ)))
    {z : ℝ} (hz : z ∈ Set.Icc (B.zPos i.castSucc) (B.zPos i.succ)) :
    0 ≤ barPhi B z - cdf (gaussianReal 0 1) z ∧ barPhi B z - cdf (gaussianReal 0 1) z ≤ τ := by
  refine ⟨sub_nonneg.mpr (cdf_le_barPhi B z), ?_⟩
  set a := B.zPos i.castSucc
  set b := B.zPos i.succ
  set C := normalCdfCurvatureBound a b
  have hab : a < b := B.zPos_castSucc_lt_succ i
  have ha_nn : 0 ≤ a := B.zPos_nonneg i.castSucc
  have hz_nn : 0 ≤ z := ha_nn.trans hz.1
  have hC_pos : 0 < C := normalCdfCurvatureBound_pos_of_lt hab
  have hbar_le :
      barPhi B z ≤ outerSlopeRight B i.castSucc * z + outerInterceptRight B i.castSucc := by
    rw [barPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hz_nn h]
    exact (min_le_right _ _).trans
      (Finset.inf'_le (fun j : Fin (R + 1) ↦ outerSlopeRight B j * z + outerInterceptRight B j)
        (Finset.mem_univ i.castSucc))
  have htan_eq :
      outerSlopeRight B i.castSucc * z + outerInterceptRight B i.castSucc =
        cdf (gaussianReal 0 1) a + deriv (cdf (gaussianReal 0 1)) a * (z - a) := by
    rw [outerInterceptRight_def, outerSlopeRight_def, deriv_cdf_gaussianReal_zero_one]
    ring
  have htan := tangent_sub_le_of_concaveOn hab.le
    ⟨convex_Icc a b, fun u hu v hv ↦
      concaveOn_cdf_gaussianReal_zero_one.2 (ha_nn.trans hu.1) (ha_nn.trans hv.1)⟩
    (fun u _ ↦ (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := 2) one_ne_zero).contDiffAt)
    (fun u hu ↦ by
      rw [iteratedDeriv_two_cdf_gaussianReal_zero_one]
      exact abs_normalCdfSecondDeriv_le_curvatureBound hu)
    ⟨le_rfl, hab.le⟩ hz
  have hstep_bd : C * (b - a) ^ 2 / 2 ≤ τ :=
    mul_sq_div_two_le_of_le_sqrt hC_pos (sub_nonneg.mpr hab.le) hτ hstep
  linarith

/-- Interval secant-error bound on `[zNeg (i + 1), zNeg i]` for the outer approximation
`\bar{\Phi}`. -/
theorem barPhi_sub_cdf_le_of_Icc_zNeg {L R : ℕ} (B : ValidBreakpoints L R) {τ : ℝ}
    (hτ : 0 ≤ τ) (i : Fin L)
    (hstep : B.zNeg i.castSucc - B.zNeg i.succ ≤
      2 * Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zNeg i.succ) (B.zNeg i.castSucc)))
    {z : ℝ} (hz : z ∈ Set.Icc (B.zNeg i.succ) (B.zNeg i.castSucc)) :
    0 ≤ barPhi B z - cdf (gaussianReal 0 1) z ∧ barPhi B z - cdf (gaussianReal 0 1) z ≤ τ := by
  refine ⟨sub_nonneg.mpr (cdf_le_barPhi B z), ?_⟩
  set a := B.zNeg i.succ
  set b := B.zNeg i.castSucc
  set C := normalCdfCurvatureBound a b
  have hab : a < b := B.zNeg_succ_lt_castSucc i
  have hb_np : b ≤ 0 := B.zNeg_nonpos i.castSucc
  have hC_pos : 0 < C := normalCdfCurvatureBound_pos_of_lt hab
  have hbar_eq : barPhi B z =
      cdf (gaussianReal 0 1) a +
        (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) / (b - a) * (z - a) := by
    rw [barPhi_eq_secant_on B i hz, outerInterceptLeft_def, outerSlopeLeft_def]
    ring
  have hsec := secant_sub_le_of_convexOn hab
    ⟨convex_Icc a b, fun u hu v hv ↦
      convexOn_cdf_gaussianReal_zero_one.2 (hu.2.trans hb_np) (hv.2.trans hb_np)⟩
    (fun u _ ↦ (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := 2) one_ne_zero).contDiffAt)
    (fun u hu ↦ by
      rw [iteratedDeriv_two_cdf_gaussianReal_zero_one]
      exact abs_normalCdfSecondDeriv_le_curvatureBound hu)
    hz
  have hstep_bd : C * (b - a) ^ 2 / 8 ≤ τ :=
    mul_sq_div_eight_le_of_le_two_mul_sqrt hC_pos (sub_nonneg.mpr hab.le) hτ hstep
  linarith

/-- Right-tail error bound for `\bar{\Phi}` when `z ≥ zPos (Fin.last R)` under the tail condition
`1 - Φ(zPos (Fin.last R)) ≤ τ`. -/
theorem barPhi_sub_cdf_le_of_ge_zPos_last {L R : ℕ} (B : ValidBreakpoints L R) {τ : ℝ}
    (htail : 1 - cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) ≤ τ)
    {z : ℝ} (hz : B.zPos (Fin.last R) ≤ z) :
    0 ≤ barPhi B z - cdf (gaussianReal 0 1) z ∧ barPhi B z - cdf (gaussianReal 0 1) z ≤ τ := by
  refine ⟨sub_nonneg.mpr (cdf_le_barPhi B z), ?_⟩
  have hbar : barPhi B z ≤ 1 := barPhi_le_one B z
  have hcdf : cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) ≤ cdf (gaussianReal 0 1) z :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hz
  linarith

/-- Left-tail error bound for `\bar{\Phi}` when `z ≤ zNeg (Fin.last L)` under the tail condition
`Φ(zNeg (Fin.last L)) ≤ τ`. -/
theorem barPhi_sub_cdf_le_of_le_zNeg_last {L R : ℕ} (B : ValidBreakpoints L R) {τ : ℝ}
    (htail : cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) ≤ τ)
    {z : ℝ} (hz : z ≤ B.zNeg (Fin.last L)) :
    0 ≤ barPhi B z - cdf (gaussianReal 0 1) z ∧ barPhi B z - cdf (gaussianReal 0 1) z ≤ τ := by
  refine ⟨sub_nonneg.mpr (cdf_le_barPhi B z), ?_⟩
  rw [barPhi_eq_cdf_zNeg_last_of_le B hz]
  have hpos : 0 < cdf (gaussianReal 0 1) z :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z
  linarith

/-- Repaired outer approximation error bound on `z ≥ 0` under the step conditions and the
right-tail hypothesis `1 - Φ(zPos (Fin.last R)) ≤ τ`. -/
theorem barPhi_sub_cdf_le_of_nonneg {L R : ℕ} (B : ValidBreakpoints L R) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : ∀ i : Fin R, B.zPos i.succ - B.zPos i.castSucc ≤
      Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zPos i.castSucc) (B.zPos i.succ)))
    (htail : 1 - cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) ≤ τ)
    {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ barPhi B z - cdf (gaussianReal 0 1) z ∧ barPhi B z - cdf (gaussianReal 0 1) z ≤ τ := by
  by_cases hzR : B.zPos (Fin.last R) ≤ z
  · exact barPhi_sub_cdf_le_of_ge_zPos_last B htail hzR
  · obtain ⟨i, hi⟩ := B.exists_zPos_Icc hz (lt_of_not_ge hzR).le
    exact barPhi_sub_cdf_le_of_Icc_zPos B hτ i (hstep i) hi

/-- Repaired outer approximation error bound on `z < 0` under the step conditions and the
left-tail hypothesis `Φ(zNeg (Fin.last L)) ≤ τ`. -/
theorem barPhi_sub_cdf_le_of_neg {L R : ℕ} (B : ValidBreakpoints L R) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : ∀ i : Fin L, B.zNeg i.castSucc - B.zNeg i.succ ≤
      2 * Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zNeg i.succ) (B.zNeg i.castSucc)))
    (htail : cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) ≤ τ)
    {z : ℝ} (hz : z < 0) :
    0 ≤ barPhi B z - cdf (gaussianReal 0 1) z ∧ barPhi B z - cdf (gaussianReal 0 1) z ≤ τ := by
  by_cases hzL : z ≤ B.zNeg (Fin.last L)
  · exact barPhi_sub_cdf_le_of_le_zNeg_last B htail hzL
  · obtain ⟨i, hi⟩ := B.exists_zNeg_Icc (lt_of_not_ge hzL).le hz.le
    exact barPhi_sub_cdf_le_of_Icc_zNeg B hτ i (hstep i) hi

/-- Combined global error bound `0 ≤ \bar{\Phi}(z) - Φ(z) ≤ τ` for all `z : ℝ`. -/
theorem barPhi_sub_cdf_le_global {L R : ℕ} (B : ValidBreakpoints L R) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstepR : ∀ i : Fin R, B.zPos i.succ - B.zPos i.castSucc ≤
      Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zPos i.castSucc) (B.zPos i.succ)))
    (htailR : 1 - cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) ≤ τ)
    (hstepL : ∀ i : Fin L, B.zNeg i.castSucc - B.zNeg i.succ ≤
      2 * Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zNeg i.succ) (B.zNeg i.castSucc)))
    (htailL : cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) ≤ τ)
    (z : ℝ) :
    0 ≤ barPhi B z - cdf (gaussianReal 0 1) z ∧ barPhi B z - cdf (gaussianReal 0 1) z ≤ τ := by
  by_cases hz : 0 ≤ z
  · exact barPhi_sub_cdf_le_of_nonneg B hτ hstepR htailR hz
  · exact barPhi_sub_cdf_le_of_neg B hτ hstepL htailL (lt_of_not_ge hz)

/-! ### 3. Inner PWL Breakpoint Error Bounds -/

/-- Interval secant-error bound on `[zPos i, zPos (i + 1)]` for the inner approximation
`\underline{\Phi}`. -/
theorem cdf_sub_underPhi_le_of_Icc_zPos {L R : ℕ} (B : ValidBreakpoints L R) {τ : ℝ}
    (hτ : 0 ≤ τ) (i : Fin R)
    (hstep : B.zPos i.succ - B.zPos i.castSucc ≤
      2 * Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zPos i.castSucc) (B.zPos i.succ)))
    {z : ℝ} (hz : z ∈ Set.Icc (B.zPos i.castSucc) (B.zPos i.succ)) :
    0 ≤ cdf (gaussianReal 0 1) z - underPhi B z ∧ cdf (gaussianReal 0 1) z - underPhi B z ≤ τ := by
  refine ⟨sub_nonneg.mpr (underPhi_le_cdf B z), ?_⟩
  set a := B.zPos i.castSucc
  set b := B.zPos i.succ
  set C := normalCdfCurvatureBound a b
  have hab : a < b := B.zPos_castSucc_lt_succ i
  have ha_nn : 0 ≤ a := B.zPos_nonneg i.castSucc
  have hC_pos : 0 < C := normalCdfCurvatureBound_pos_of_lt hab
  have hund_eq : underPhi B z =
      cdf (gaussianReal 0 1) a +
        (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) / (b - a) * (z - a) := by
    rw [underPhi_eq_secant_on B i hz, innerInterceptRight_def, innerSlopeRight_def]
    ring
  have hsec := sub_secant_le_of_concaveOn hab
    ⟨convex_Icc a b, fun u hu v hv ↦
      concaveOn_cdf_gaussianReal_zero_one.2 (ha_nn.trans hu.1) (ha_nn.trans hv.1)⟩
    (fun u _ ↦ (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := 2) one_ne_zero).contDiffAt)
    (fun u hu ↦ by
      rw [iteratedDeriv_two_cdf_gaussianReal_zero_one]
      exact abs_normalCdfSecondDeriv_le_curvatureBound hu)
    hz
  have hstep_bd : C * (b - a) ^ 2 / 8 ≤ τ :=
    mul_sq_div_eight_le_of_le_two_mul_sqrt hC_pos (sub_nonneg.mpr hab.le) hτ hstep
  linarith

/-- Interval tangent-error bound on `[zNeg (i + 1), zNeg i]` for the inner approximation
`\underline{\Phi}`. -/
theorem cdf_sub_underPhi_le_of_Icc_zNeg {L R : ℕ} (B : ValidBreakpoints L R) {τ : ℝ}
    (hτ : 0 ≤ τ) (i : Fin L)
    (hstep : B.zNeg i.castSucc - B.zNeg i.succ ≤
      Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zNeg i.succ) (B.zNeg i.castSucc)))
    {z : ℝ} (hz : z ∈ Set.Icc (B.zNeg i.succ) (B.zNeg i.castSucc)) :
    0 ≤ cdf (gaussianReal 0 1) z - underPhi B z ∧ cdf (gaussianReal 0 1) z - underPhi B z ≤ τ := by
  refine ⟨sub_nonneg.mpr (underPhi_le_cdf B z), ?_⟩
  set a := B.zNeg i.succ
  set b := B.zNeg i.castSucc
  set C := normalCdfCurvatureBound a b
  have hab : a < b := B.zNeg_succ_lt_castSucc i
  have hb_np : b ≤ 0 := B.zNeg_nonpos i.castSucc
  have hC_pos : 0 < C := normalCdfCurvatureBound_pos_of_lt hab
  have hz_Icc0 : z ∈ Set.Icc (B.zNeg (Fin.last L)) 0 :=
    ⟨(B.zNeg_last_le_zNeg i.succ).trans hz.1, hz.2.trans hb_np⟩
  have htan_le : innerSlopeLeft B i.succ * z + innerInterceptLeft B i.succ ≤ underPhi B z := by
    rw [underPhi_eq_sup_tangent_of_Icc B hz_Icc0]
    exact Finset.le_sup' (fun j : Fin (L + 1) ↦ innerSlopeLeft B j * z + innerInterceptLeft B j)
      (Finset.mem_univ i.succ)
  have htan_eq :
      innerSlopeLeft B i.succ * z + innerInterceptLeft B i.succ =
        cdf (gaussianReal 0 1) a + deriv (cdf (gaussianReal 0 1)) a * (z - a) := by
    rw [innerInterceptLeft_def, innerSlopeLeft_def, deriv_cdf_gaussianReal_zero_one]
    ring
  have htan := sub_tangent_le_of_convexOn hab.le
    ⟨convex_Icc a b, fun u hu v hv ↦
      convexOn_cdf_gaussianReal_zero_one.2 (hu.2.trans hb_np) (hv.2.trans hb_np)⟩
    (fun u _ ↦ (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := 2) one_ne_zero).contDiffAt)
    (fun u hu ↦ by
      rw [iteratedDeriv_two_cdf_gaussianReal_zero_one]
      exact abs_normalCdfSecondDeriv_le_curvatureBound hu)
    ⟨le_rfl, hab.le⟩ hz
  have hstep_bd : C * (b - a) ^ 2 / 2 ≤ τ :=
    mul_sq_div_two_le_of_le_sqrt hC_pos (sub_nonneg.mpr hab.le) hτ hstep
  linarith

/-- Right-tail error bound for `\underline{\Phi}` when `z ≥ zPos (Fin.last R)` under the tail
condition `1 - Φ(zPos (Fin.last R)) ≤ τ`. -/
theorem cdf_sub_underPhi_le_of_ge_zPos_last {L R : ℕ} (B : ValidBreakpoints L R) {τ : ℝ}
    (htail : 1 - cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) ≤ τ)
    {z : ℝ} (hz : B.zPos (Fin.last R) ≤ z) :
    0 ≤ cdf (gaussianReal 0 1) z - underPhi B z ∧ cdf (gaussianReal 0 1) z - underPhi B z ≤ τ := by
  refine ⟨sub_nonneg.mpr (underPhi_le_cdf B z), ?_⟩
  rw [underPhi_eq_cdf_zPos_last_of_ge B hz]
  have hcdf : cdf (gaussianReal 0 1) z ≤ 1 := cdf_le_one _ _
  linarith

/-- Left-tail error bound for `\underline{\Phi}` when `z ≤ zNeg (Fin.last L)` under the tail
condition `Φ(zNeg (Fin.last L)) ≤ τ`. -/
theorem cdf_sub_underPhi_le_of_le_zNeg_last {L R : ℕ} (B : ValidBreakpoints L R) {τ : ℝ}
    (htail : cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) ≤ τ)
    {z : ℝ} (hz : z ≤ B.zNeg (Fin.last L)) :
    0 ≤ cdf (gaussianReal 0 1) z - underPhi B z ∧ cdf (gaussianReal 0 1) z - underPhi B z ≤ τ := by
  refine ⟨sub_nonneg.mpr (underPhi_le_cdf B z), ?_⟩
  have hnn : 0 ≤ underPhi B z := zero_le_underPhi B z
  have hcdf : cdf (gaussianReal 0 1) z ≤ cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hz
  linarith

/-- Repaired inner approximation error bound on `z ≥ 0` under the step conditions and the
right-tail hypothesis `1 - Φ(zPos (Fin.last R)) ≤ τ`. -/
theorem cdf_sub_underPhi_le_of_nonneg {L R : ℕ} (B : ValidBreakpoints L R) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : ∀ i : Fin R, B.zPos i.succ - B.zPos i.castSucc ≤
      2 * Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zPos i.castSucc) (B.zPos i.succ)))
    (htail : 1 - cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) ≤ τ)
    {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ cdf (gaussianReal 0 1) z - underPhi B z ∧ cdf (gaussianReal 0 1) z - underPhi B z ≤ τ := by
  by_cases hzR : B.zPos (Fin.last R) ≤ z
  · exact cdf_sub_underPhi_le_of_ge_zPos_last B htail hzR
  · obtain ⟨i, hi⟩ := B.exists_zPos_Icc hz (lt_of_not_ge hzR).le
    exact cdf_sub_underPhi_le_of_Icc_zPos B hτ i (hstep i) hi

/-- Repaired inner approximation error bound on `z < 0` under the step conditions and the
left-tail hypothesis `Φ(zNeg (Fin.last L)) ≤ τ`. -/
theorem cdf_sub_underPhi_le_of_neg {L R : ℕ} (B : ValidBreakpoints L R) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : ∀ i : Fin L, B.zNeg i.castSucc - B.zNeg i.succ ≤
      Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zNeg i.succ) (B.zNeg i.castSucc)))
    (htail : cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) ≤ τ)
    {z : ℝ} (hz : z < 0) :
    0 ≤ cdf (gaussianReal 0 1) z - underPhi B z ∧ cdf (gaussianReal 0 1) z - underPhi B z ≤ τ := by
  by_cases hzL : z ≤ B.zNeg (Fin.last L)
  · exact cdf_sub_underPhi_le_of_le_zNeg_last B htail hzL
  · obtain ⟨i, hi⟩ := B.exists_zNeg_Icc (lt_of_not_ge hzL).le hz.le
    exact cdf_sub_underPhi_le_of_Icc_zNeg B hτ i (hstep i) hi

/-- Combined global error bound `0 ≤ Φ(z) - \underline{\Phi}(z) ≤ τ` for all `z : ℝ`. -/
theorem cdf_sub_underPhi_le_global {L R : ℕ} (B : ValidBreakpoints L R) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstepR : ∀ i : Fin R, B.zPos i.succ - B.zPos i.castSucc ≤
      2 * Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zPos i.castSucc) (B.zPos i.succ)))
    (htailR : 1 - cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) ≤ τ)
    (hstepL : ∀ i : Fin L, B.zNeg i.castSucc - B.zNeg i.succ ≤
      Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zNeg i.succ) (B.zNeg i.castSucc)))
    (htailL : cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) ≤ τ)
    (z : ℝ) :
    0 ≤ cdf (gaussianReal 0 1) z - underPhi B z ∧ cdf (gaussianReal 0 1) z - underPhi B z ≤ τ := by
  by_cases hz : 0 ≤ z
  · exact cdf_sub_underPhi_le_of_nonneg B hτ hstepR htailR hz
  · exact cdf_sub_underPhi_le_of_neg B hτ hstepL htailL (lt_of_not_ge hz)

/-! ### 4. Errata Counterexamples for Omitted Tail Conditions -/

private noncomputable def bpTenth : ValidBreakpoints 1 1 where
  hL := one_pos
  hR := one_pos
  zNeg := ![0, -(1 / 10)]
  zPos := ![0, 1 / 10]
  zNeg_zero := rfl
  zPos_zero := rfl
  strictAnti_zNeg := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  strictMono_zPos := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma tenth_le_sqrt_bound :
    (1 : ℝ) / 10 ≤ Real.sqrt (2 * (1 / 100) / normalCdfCurvatureBound 0 (1 / 10)) := by
  have hC_pos : 0 < normalCdfCurvatureBound 0 (1 / 10) :=
    normalCdfCurvatureBound_pos_of_lt (by norm_num)
  have hC_le : normalCdfCurvatureBound 0 (1 / 10) ≤ gaussianPDFReal 0 1 1 :=
    normalCdfCurvatureBound_le_phi_one _ _
  have hφ_lt : gaussianPDFReal 0 1 1 < 1 / 2 := by
    rw [gaussianPDFReal_zero_one_one_eq]
    have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hsq : (2 : ℝ) < Real.sqrt (2 * Real.pi) :=
      Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    linarith
  have hquot : (1 : ℝ) / 25 < 2 * (1 / 100) / normalCdfCurvatureBound 0 (1 / 10) :=
    (lt_div_iff₀ hC_pos).mpr (by linarith)
  have hsqrt : (1 : ℝ) / 5 ≤ Real.sqrt (2 * (1 / 100) / normalCdfCurvatureBound 0 (1 / 10)) :=
    Real.le_sqrt_of_sq_le (le_trans (by norm_num) hquot.le)
  linarith

private lemma bpTenth_step_bounds :
    (∀ i : Fin 1, bpTenth.zPos i.succ - bpTenth.zPos i.castSucc ≤
      Real.sqrt (2 * (1 / 100) /
        normalCdfCurvatureBound (bpTenth.zPos i.castSucc) (bpTenth.zPos i.succ))) ∧
    (∀ i : Fin 1, bpTenth.zNeg i.castSucc - bpTenth.zNeg i.succ ≤
      2 * Real.sqrt (2 * (1 / 100) /
        normalCdfCurvatureBound (bpTenth.zNeg i.succ) (bpTenth.zNeg i.castSucc))) ∧
    (∀ i : Fin 1, bpTenth.zPos i.succ - bpTenth.zPos i.castSucc ≤
      2 * Real.sqrt (2 * (1 / 100) /
        normalCdfCurvatureBound (bpTenth.zPos i.castSucc) (bpTenth.zPos i.succ))) ∧
    (∀ i : Fin 1, bpTenth.zNeg i.castSucc - bpTenth.zNeg i.succ ≤
      Real.sqrt (2 * (1 / 100) /
        normalCdfCurvatureBound (bpTenth.zNeg i.succ) (bpTenth.zNeg i.castSucc))) := by
  have hpos : ∀ i : Fin 1, bpTenth.zPos i.succ - bpTenth.zPos i.castSucc = 1 / 10 := fun i ↦ by
    fin_cases i; norm_num [bpTenth]
  have hneg : ∀ i : Fin 1, bpTenth.zNeg i.castSucc - bpTenth.zNeg i.succ = 1 / 10 := fun i ↦ by
    fin_cases i; norm_num [bpTenth]
  have hCpos : ∀ i : Fin 1, normalCdfCurvatureBound (bpTenth.zPos i.castSucc)
      (bpTenth.zPos i.succ) = normalCdfCurvatureBound 0 (1 / 10) := fun i ↦ by
    fin_cases i; simp [bpTenth]
  have hCneg : ∀ i : Fin 1, normalCdfCurvatureBound (bpTenth.zNeg i.succ)
      (bpTenth.zNeg i.castSucc) = normalCdfCurvatureBound 0 (1 / 10) := fun i ↦ by
    fin_cases i
    change normalCdfCurvatureBound (bpTenth.zNeg (Fin.succ 0))
      (bpTenth.zNeg (Fin.castSucc 0)) = normalCdfCurvatureBound 0 (1 / 10)
    have h0 : bpTenth.zNeg (Fin.castSucc 0) = 0 := rfl
    have h1 : bpTenth.zNeg (Fin.succ 0) = -(1 / 10) := rfl
    rw [h0, h1]
    simpa only [neg_zero] using (normalCdfCurvatureBound_neg (a := 0) (b := 1 / 10))
  have hbd := tenth_le_sqrt_bound
  have hnn : 0 ≤ Real.sqrt (2 * (1 / 100) / normalCdfCurvatureBound 0 (1 / 10)) :=
    Real.sqrt_nonneg _
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hpos i, hCpos i]; exact hbd
  · rw [hneg i, hCneg i]; linarith
  · rw [hpos i, hCpos i]; linarith
  · rw [hneg i, hCneg i]; exact hbd

private lemma tangentHit_lt_three_halves :
    (1 : ℝ) / 10 + (1 - cdf (gaussianReal 0 1) (1 / 10)) / gaussianPDFReal 0 1 (1 / 10) <
      3 / 2 := by
  have hmills : millsRatio (1 / 10) < 4 / 3 := by
    have hmit := millsRatio_lt_mitrinovic (by norm_num : (0 : ℝ) < 1 / 10)
    have hdiv : (2 : ℝ) < 8 / Real.pi :=
      (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    have hrad : (7 : ℝ) / 5 < Real.sqrt (((1 : ℝ) / 10) ^ 2 + 8 / Real.pi) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hden : (3 : ℝ) / 2 < 1 / 10 + Real.sqrt (((1 : ℝ) / 10) ^ 2 + 8 / Real.pi) := by
      linarith
    have hquot : 2 / (1 / 10 + Real.sqrt (((1 : ℝ) / 10) ^ 2 + 8 / Real.pi)) < 4 / 3 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    exact hmit.trans hquot
  rw [millsRatio_def, gaussianQ_eq_one_sub_cdf] at hmills
  linarith

private lemma gaussianQ_three_halves_gt : (49 : ℝ) / 1536 < gaussianQ (3 / 2) := by
  have hQ := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (3 / 2)
  have hrad : Real.sqrt (((3 : ℝ) / 2) ^ 2 + 4) = 5 / 2 := by
    rw [show ((3 : ℝ) / 2) ^ 2 + 4 = (5 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp : (49 : ℝ) / 256 ≤ Real.exp (-(9 / 8 : ℝ)) := by
    have h1 : (7 : ℝ) / 16 ≤ Real.exp (-(9 / 16 : ℝ)) := by
      have := Real.add_one_le_exp (-(9 / 16 : ℝ))
      linarith
    have hsq : ((7 : ℝ) / 16) ^ 2 ≤ (Real.exp (-(9 / 16 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h1 2
    rw [sq (Real.exp (-(9 / 16 : ℝ))), ← Real.exp_add,
      show -(9 / 16 : ℝ) + -(9 / 16) = -(9 / 8) by norm_num] at hsq
    linarith
  have hsq2pi : Real.sqrt (2 * Real.pi) < 3 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by linarith [Real.pi_lt_four])
  have hφ : (49 : ℝ) / 768 < gaussianPDFReal 0 1 (3 / 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      show -(((3 : ℝ) / 2) ^ 2 / 2) = -(9 / 8 : ℝ) by norm_num]
    rw [inv_mul_eq_div]
    exact (lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr (by nlinarith)
  rw [hrad] at hQ
  linarith

private lemma gaussianQ_tenth_sub_ten_gt :
    (1 : ℝ) / 100 < gaussianQ (1 / 10) - gaussianQ 10 := by
  have hq1 : (49 : ℝ) / 1536 < gaussianQ (1 / 10) :=
    gaussianQ_three_halves_gt.trans (strictAnti_gaussianQ (by norm_num))
  have hq10 : gaussianQ 10 ≤ 1 / 102 := by
    have hc := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := 10) (by norm_num)
    have hexp50 : (51 : ℝ) ≤ Real.exp 50 := by
      have := Real.add_one_le_exp (50 : ℝ)
      linarith
    have hexp_neg : Real.exp (-(10 : ℝ) ^ 2 / 2) ≤ 1 / 51 := by
      rw [show -(10 : ℝ) ^ 2 / 2 = -50 by norm_num, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 50)).mpr (by linarith)
    linarith
  linarith

/-- Counterexample showing that literal `Lemma 1` fails on both half-lines when the tail bounds
`1 - Φ(\check{z}_R) ≤ τ` and `Φ(\check{z}_{-L}) ≤ τ` are omitted. -/
theorem lemma1_omitted_tail_counterexample :
    ∃ (B : ValidBreakpoints 1 1) (τ : ℝ), 0 < τ ∧
      (∀ i : Fin 1, B.zPos i.succ - B.zPos i.castSucc ≤
        Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zPos i.castSucc) (B.zPos i.succ))) ∧
      (∀ i : Fin 1, B.zNeg i.castSucc - B.zNeg i.succ ≤
        2 * Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zNeg i.succ) (B.zNeg i.castSucc))) ∧
      (∃ zPos ≥ (0 : ℝ), τ < barPhi B zPos - cdf (gaussianReal 0 1) zPos) ∧
      (∃ zNeg < (0 : ℝ), τ < barPhi B zNeg - cdf (gaussianReal 0 1) zNeg) := by
  refine ⟨bpTenth, 1 / 100, by norm_num, bpTenth_step_bounds.1, bpTenth_step_bounds.2.1, ?_, ?_⟩
  · let zPos : ℝ :=
      bpTenth.zPos (Fin.last 1) +
        (1 - cdf (gaussianReal 0 1) (bpTenth.zPos (Fin.last 1))) /
          gaussianPDFReal 0 1 (bpTenth.zPos (Fin.last 1))
    have hz_nn : 0 ≤ zPos := by
      have h1 : (0 : ℝ) ≤ bpTenth.zPos (Fin.last 1) := bpTenth.zPos_last_pos.le
      have h2 : 0 ≤ 1 - cdf (gaussianReal 0 1) (bpTenth.zPos (Fin.last 1)) :=
        sub_nonneg.mpr (cdf_le_one _ _)
      have h3 : 0 < gaussianPDFReal 0 1 (bpTenth.zPos (Fin.last 1)) :=
        gaussianPDFReal_pos 0 1 _ one_ne_zero
      positivity
    have hbar : barPhi bpTenth zPos = 1 := barPhi_eq_one_of_ge bpTenth le_rfl
    have hz_lt : zPos < 3 / 2 := by
      simpa [zPos, bpTenth] using tangentHit_lt_three_halves
    have hQ : (49 : ℝ) / 1536 < 1 - cdf (gaussianReal 0 1) zPos := by
      rw [← gaussianQ_eq_one_sub_cdf]
      exact gaussianQ_three_halves_gt.trans (strictAnti_gaussianQ hz_lt)
    exact ⟨zPos, hz_nn, by rw [hbar]; linarith⟩
  · have hbar : barPhi bpTenth (-10) = cdf (gaussianReal 0 1) (-(1 / 10)) := by
      have hzle : (-10 : ℝ) ≤ bpTenth.zNeg (Fin.last 1) := by norm_num [bpTenth]
      simpa [bpTenth] using barPhi_eq_cdf_zNeg_last_of_le bpTenth hzle
    refine ⟨-10, by norm_num, ?_⟩
    rw [hbar, ← gaussianQ_eq_cdf_neg (1 / 10), ← gaussianQ_eq_cdf_neg 10]
    exact gaussianQ_tenth_sub_ten_gt

/-- Counterexample showing that literal `Lemma 5` fails on both half-lines when the tail bounds
`1 - Φ(\check{z}_R) ≤ τ` and `Φ(\check{z}_{-L}) ≤ τ` are omitted. -/
theorem lemma5_omitted_tail_counterexample :
    ∃ (B : ValidBreakpoints 1 1) (τ : ℝ), 0 < τ ∧
      (∀ i : Fin 1, B.zPos i.succ - B.zPos i.castSucc ≤
        2 * Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zPos i.castSucc) (B.zPos i.succ))) ∧
      (∀ i : Fin 1, B.zNeg i.castSucc - B.zNeg i.succ ≤
        Real.sqrt (2 * τ / normalCdfCurvatureBound (B.zNeg i.succ) (B.zNeg i.castSucc))) ∧
      (∃ zPos ≥ (0 : ℝ), τ < cdf (gaussianReal 0 1) zPos - underPhi B zPos) ∧
      (∃ zNeg < (0 : ℝ), τ < cdf (gaussianReal 0 1) zNeg - underPhi B zNeg) := by
  refine ⟨bpTenth, 1 / 100, by norm_num, bpTenth_step_bounds.2.2.1, bpTenth_step_bounds.2.2.2,
    ?_, ?_⟩
  · have hund : underPhi bpTenth 10 = cdf (gaussianReal 0 1) (1 / 10) := by
      simpa [bpTenth] using underPhi_eq_cdf_zPos_last_of_ge bpTenth
        (by norm_num [bpTenth] : bpTenth.zPos (Fin.last 1) ≤ 10)
    refine ⟨10, by norm_num, ?_⟩
    rw [hund, show cdf (gaussianReal 0 1) 10 - cdf (gaussianReal 0 1) (1 / 10) =
      (1 - cdf (gaussianReal 0 1) (1 / 10)) - (1 - cdf (gaussianReal 0 1) 10) by ring,
      ← gaussianQ_eq_one_sub_cdf, ← gaussianQ_eq_one_sub_cdf]
    exact gaussianQ_tenth_sub_ten_gt
  · let zNeg : ℝ :=
      bpTenth.zNeg (Fin.last 1) -
        cdf (gaussianReal 0 1) (bpTenth.zNeg (Fin.last 1)) /
          gaussianPDFReal 0 1 (bpTenth.zNeg (Fin.last 1))
    have hlast : bpTenth.zNeg (Fin.last 1) = -(1 / 10) := rfl
    have hpdf_pos : 0 < gaussianPDFReal 0 1 (bpTenth.zNeg (Fin.last 1)) :=
      gaussianPDFReal_pos 0 1 _ one_ne_zero
    have hcdf_pos : 0 < cdf (gaussianReal 0 1) (bpTenth.zNeg (Fin.last 1)) :=
      TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
    have hz_le : zNeg ≤ bpTenth.zNeg (Fin.last 1) := by
      have hdiv : 0 ≤ cdf (gaussianReal 0 1) (bpTenth.zNeg (Fin.last 1)) /
          gaussianPDFReal 0 1 (bpTenth.zNeg (Fin.last 1)) :=
        div_nonneg hcdf_pos.le hpdf_pos.le
      linarith
    have hz_neg : zNeg < 0 := hz_le.trans_lt bpTenth.zNeg_last_neg
    have htan_zero :
        innerSlopeLeft bpTenth (Fin.last 1) * zNeg + innerInterceptLeft bpTenth (Fin.last 1) =
          0 := by
      rw [innerInterceptLeft_def, innerSlopeLeft_def]
      dsimp only [zNeg]
      have hne : gaussianPDFReal 0 1 (bpTenth.zNeg (Fin.last 1)) ≠ 0 := hpdf_pos.ne'
      field_simp [hne]
      ring
    have hund : underPhi bpTenth zNeg = 0 := by
      rw [underPhi_eq_max_zero_tangent_last_of_le bpTenth hz_le, htan_zero, max_self]
    have hneg_zNeg : -zNeg < 3 / 2 := by
      have hcdf_eq : cdf (gaussianReal 0 1) (-(1 / 10)) = 1 - cdf (gaussianReal 0 1) (1 / 10) :=
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg (1 / 10)
      have hpdf_eq : gaussianPDFReal 0 1 (-(1 / 10)) = gaussianPDFReal 0 1 (1 / 10) :=
        TauCeti.Probability.gaussianPDFReal_zero_neg 1 (1 / 10)
      have hz_eq : -zNeg = 1 / 10 +
          (1 - cdf (gaussianReal 0 1) (1 / 10)) / gaussianPDFReal 0 1 (1 / 10) := by
        dsimp only [zNeg]
        rw [hlast, hcdf_eq, hpdf_eq]
        ring
      rw [hz_eq]
      exact tangentHit_lt_three_halves
    have hQ : (49 : ℝ) / 1536 < cdf (gaussianReal 0 1) zNeg := by
      rw [show zNeg = -(-zNeg) by ring, ← gaussianQ_eq_cdf_neg]
      exact gaussianQ_three_halves_gt.trans (strictAnti_gaussianQ hneg_zNeg)
    exact ⟨zNeg, hz_neg, by rw [hund]; linarith⟩

end Papers.arxiv_2511_16960
