module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Papers.arxiv_2504_17285.IntegralEstimates

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Annular Integral Estimates for $J_5$ (Lemma 2.8)

This module formalizes all seven parts of Lemma 2.8 (`\eqref{ine2.14}`–`\eqref{ine2.20}`) of
Dong–Zhang (`arXiv:2504.17285v1`), bounding the bilinear interaction integral
$$J_5 = \frac{1}{t - s} \int_{B_t \setminus B_s} |v| \, |\theta - \overline{\theta}_R| \, dx$$
across nested 3D annuli $\frac{3R}{2} \le s < t \le 2R$ in all four exponent regimes
$(q, r) \in [1, 2) \times [1, 2)$, $[1, 2) \times [2, 6]$, $[2, 6] \times [1, 2)$, and
$[2, 6] \times [2, 6]$, in both interpolated and Young-absorbed forms with uniform constants.

## Main declarations

* `Papers.«arxiv-2504.17285».exists_termJ5_le_young_lt_two`: Young-absorbed bound `\eqref{ine2.14}`
  for $1 \le q < 2$ and $1 \le r < 2$.
* `Papers.«arxiv-2504.17285».termJ5_le_interp_lt_two`: interpolated $L^q$–$L^6$ bound
  `\eqref{ine2.15}` for $1 \le q < 2$ and $1 \le r < 2$.
* `Papers.«arxiv-2504.17285».exists_termJ5_le_young_left`: Young-absorbed bound `\eqref{ine2.16}`
  for $1 \le q < 2$ and $2 \le r \le 6$.
* `Papers.«arxiv-2504.17285».exists_termJ5_le_interp_left`: interpolated bound `\eqref{ine2.17}`
  for $1 \le q < 2$ and $2 \le r \le 6$.
* `Papers.«arxiv-2504.17285».exists_termJ5_le_young_right`: symmetric Young-absorbed bound
  `\eqref{ine2.18}` for $2 \le q \le 6$ and $1 \le r < 2$.
* `Papers.«arxiv-2504.17285».exists_termJ5_le_interp_right`: symmetric interpolated bound
  `\eqref{ine2.19}` for $2 \le q \le 6$ and $1 \le r < 2$.
* `Papers.«arxiv-2504.17285».exists_termJ5_le_of_ge_two`: direct Hölder bound `\eqref{ine2.20}`
  for $2 \le q \le 6$ and $2 \le r \le 6$.

## Source correspondence

* Section 2, Lemma 2.8 (`\label{Lem2.8}`, `\eqref{ine2.14}`–`\eqref{ine2.20}`, lines 508–555) of
  `main.tex` (`arXiv:2504.17285v1`).

## Formalization notes
None.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2504_17285

/-! ## Annular `MemLp`, measure monotonicity, and volume estimates -/

private lemma isFiniteMeasure_annulusSet (r₁ r₂ : ℝ) :
    IsFiniteMeasure (volume.restrict (annulusSet r₁ r₂)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top

private lemma memLp_annulusSet_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : Continuous f) (r₁ r₂ : ℝ) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (annulusSet r₁ r₂)) := by
  have : IsFiniteMeasure (volume.restrict (annulusSet r₁ r₂)) :=
    isFiniteMeasure_annulusSet r₁ r₂
  let M : ℝ := max 0 r₂
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) M).exists_bound_of_continuousOn
      hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable (max C 0) ?_
  rw [ae_restrict_iff' (measurableSet_annulusSet r₁ r₂)]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  have hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) M := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hxlt : ‖x‖ < r₂ := by
      simpa [annulusSet_def, Metric.mem_ball, dist_zero_right] using hx.1
    exact hxlt.le.trans (le_max_right 0 r₂)
  exact (hC x hx_ball).trans (le_max_left C 0)

private lemma annulusSet_sub_annulusSet_of_le {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    annulusSet a₁ b₁ ⊆ annulusSet a₂ b₂ := by
  intro x hx
  rcases hx with ⟨hxb, hxa⟩
  refine ⟨?_, ?_⟩
  · exact Metric.ball_subset_ball hb hxb
  · intro hxa₂
    exact hxa (Metric.ball_subset_ball ha hxa₂)

private lemma lpNorm_annulusSet_mono_of_subset {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : Continuous f) {a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (p : ℝ≥0∞) :
    lpNorm f p (volume.restrict (annulusSet a₁ b₁)) ≤
      lpNorm f p (volume.restrict (annulusSet a₂ b₂)) := by
  have hmem : MemLp f p (volume.restrict (annulusSet a₂ b₂)) :=
    memLp_annulusSet_of_continuous hf a₂ b₂ p
  have hmeas : volume.restrict (annulusSet a₁ b₁) ≤ volume.restrict (annulusSet a₂ b₂) :=
    Measure.restrict_mono (annulusSet_sub_annulusSet_of_le ha hb) le_rfl
  exact ENNReal.toReal_mono hmem.eLpNorm_ne_top (eLpNorm_mono_measure f hmeas)

private def unitBallVol3 : ℝ :=
  8 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)

private lemma unitBallVol3_pos : 0 < unitBallVol3 := by
  rw [unitBallVol3]
  have hb : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
      measure_ball_lt_top.ne
  linarith

private lemma volume_real_annulusSet_rt_le {R t : ℝ} (hR : 0 < R) (ht : t ≤ 2 * R) :
    volume.real (annulusSet R t) ≤ unitBallVol3 * R ^ 3 := by
  have hsub : annulusSet R t ⊆ annulusSet R (2 * R) :=
    annulusSet_sub_annulusSet_of_le le_rfl ht
  have hfin : volume (annulusSet R (2 * R)) ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hmono : volume.real (annulusSet R t) ≤ volume.real (annulusSet R (2 * R)) :=
    measureReal_mono hsub hfin
  have h2R : volume.real (annulusSet R (2 * R)) ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * (2 * R) ^ 3 :=
    volume_real_annulusSet_le (by linarith)
  calc
    volume.real (annulusSet R t)
        ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * (2 * R) ^ 3 :=
          hmono.trans h2R
    _ = unitBallVol3 * R ^ 3 := by
          rw [unitBallVol3]
          ring

private lemma volume_real_annulusSet_rt_pos {R t : ℝ} (hR : 0 < R) (ht : 3 * R / 2 ≤ t) :
    0 < volume.real (annulusSet R t) := by
  let c : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) ((5 / 4 : ℝ) * R)
  have hsub : Metric.ball c (R / 8) ⊆ annulusSet R t := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hc : ‖c‖ = (5 / 4 : ℝ) * R := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    have hlt : ‖x‖ < t := by
      have htri : ‖x‖ ≤ ‖x - c‖ + ‖c‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub x c 0
      linarith
    have hge : R ≤ ‖x‖ := by
      have htri : ‖c‖ ≤ ‖c - x‖ + ‖x‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub c x 0
      rw [norm_sub_rev] at htri
      linarith
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hlt,
      by simpa [Metric.mem_ball, dist_zero_right] using hge⟩
  have hfin : volume (annulusSet R t) ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hpos_ball : 0 < volume.real (Metric.ball c (R / 8)) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume c (by positivity)).ne'
      measure_ball_lt_top.ne
  exact hpos_ball.trans_le (measureReal_mono hsub hfin)

private lemma integral_annulusSet_st_le_lpNorm2
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : EuclideanSpace ℝ (Fin 3) → E₁} {g : EuclideanSpace ℝ (Fin 3) → E₂}
    (hf : Continuous f) (hg : Continuous g) {R s t : ℝ} (hR : 0 < R) (hs : 3 * R / 2 ≤ s) :
    ∫ x in annulusSet s t, ‖f x‖ * ‖g x‖ ≤
      lpNorm f 2 (volume.restrict (annulusSet R t)) *
        lpNorm g 2 (volume.restrict (annulusSet R t)) := by
  let μ := volume.restrict (annulusSet R t)
  have hcont_prod : Continuous (fun x ↦ ‖f x‖ * ‖g x‖) :=
    (continuous_norm.comp hf).mul (continuous_norm.comp hg)
  have hint_prod : IntegrableOn (fun x ↦ ‖f x‖ * ‖g x‖) (annulusSet R t) volume := by
    have : IsFiniteMeasure (volume.restrict (annulusSet R t)) :=
      isFiniteMeasure_annulusSet R t
    have hmem := memLp_annulusSet_of_continuous hcont_prod R t 1
    simpa [IntegrableOn] using hmem.integrable le_rfl
  have hmono_int : ∫ x in annulusSet s t, ‖f x‖ * ‖g x‖ ≤
      ∫ x in annulusSet R t, ‖f x‖ * ‖g x‖ := by
    refine setIntegral_mono_set hint_prod ?_ ?_
    · exact Filter.Eventually.of_forall fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact Filter.Eventually.of_forall (annulusSet_sub_annulusSet_of_le (by linarith) le_rfl)
  have hpq : Real.HolderConjugate (2 : ℝ) 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hmem_f : MemLp (fun x ↦ ‖f x‖) (ENNReal.ofReal 2) μ :=
    memLp_annulusSet_of_continuous (continuous_norm.comp hf) R t _
  have hmem_g : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal 2) μ :=
    memLp_annulusSet_of_continuous (continuous_norm.comp hg) R t _
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ ‖f x‖ := Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ ‖g x‖ := Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
  have hholder : ∫ x in annulusSet R t, ‖f x‖ * ‖g x‖ ≤
      (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    simpa [Real.norm_eq_abs] using
      integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf_nn hg_nn hmem_f hmem_g
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h2_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h2_inv : (2 : ℝ)⁻¹ = (1 / 2 : ℝ) := by norm_num
  rw [lpNorm_eq_integral_norm_rpow_toReal h2_ne_zero h2_ne_top hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal h2_ne_zero h2_ne_top hg.aestronglyMeasurable,
    h2_toReal, h2_inv]
  exact hmono_int.trans hholder

/-! ## `L^p` interpolation and finite-volume `L^r → L^2` embedding -/

private lemma lpNorm_two_le_lpNorm_rpow_six {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : Continuous f) {q R t : ℝ}
    (hq₁ : 1 ≤ q) (hq₂ : q < 2) :
    lpNorm f 2 (volume.restrict (annulusSet R t)) ≤
      lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) ^ (2 * q / (6 - q)) *
        lpNorm f 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - q) / (6 - q)) := by
  let μ := volume.restrict (annulusSet R t)
  have h6q_pos : 0 < 6 - q := by linarith
  have h2q_pos : 0 < 2 - q := by linarith
  have hq_pos : 0 < q := by linarith
  let p₁ : ℝ := (6 - q) / 4
  let q₁ : ℝ := (6 - q) / (2 - q)
  have hp₁_gt : 1 < p₁ := by dsimp [p₁]; linarith
  have hpq₁ : Real.HolderConjugate p₁ q₁ := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp₁_gt, ?_⟩
    dsimp [p₁, q₁]
    field_simp
    ring
  let α : ℝ := 4 * q / (6 - q)
  let β : ℝ := 6 * (2 - q) / (6 - q)
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hαβ : α + β = 2 := by dsimp [α, β]; field_simp; ring
  let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖f x‖ ^ α
  let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖f x‖ ^ β
  have hF_cont : Continuous F := (continuous_norm.comp hf).rpow_const fun _ ↦ Or.inr hα_pos.le
  have hG_cont : Continuous G := (continuous_norm.comp hf).rpow_const fun _ ↦ Or.inr hβ_pos.le
  have hFG_eq : (fun x ↦ ‖f x‖ ^ (2 : ℝ)) = fun x ↦ F x * G x := by
    ext x; dsimp [F, G]
    rw [← hαβ, Real.rpow_add_of_nonneg (norm_nonneg _) hα_pos.le hβ_pos.le]
  have hF_nn : ∀ᵐ x ∂μ, 0 ≤ F x :=
    Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) α
  have hG_nn : ∀ᵐ x ∂μ, 0 ≤ G x :=
    Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) β
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq₁ hF_nn hG_nn
    (memLp_annulusSet_of_continuous hF_cont R t _)
    (memLp_annulusSet_of_continuous hG_cont R t _)
  have hq_ne_zero : ENNReal.ofReal q ≠ 0 := by simp [hq_pos]
  have hF_int : (∫ x, F x ^ p₁ ∂μ) ^ (1 / p₁) =
      lpNorm f (ENNReal.ofReal q) μ ^ (4 * q / (6 - q)) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hq_ne_zero ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le]
    have hint_eq : (∫ x, F x ^ p₁ ∂μ) = ∫ x, ‖f x‖ ^ q ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [F]; rw [← Real.rpow_mul (norm_nonneg _)]; congr 1; dsimp [α, p₁]; field_simp
    rw [hint_eq, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1; dsimp [p₁]; field_simp
  have hG_int : (∫ x, G x ^ q₁ ∂μ) ^ (1 / q₁) =
      lpNorm f 6 μ ^ (6 * (2 - q) / (6 - q)) := by
    have h6_ne_zero : (6 : ℝ≥0∞) ≠ 0 := by norm_num
    have h6_ne_top : (6 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have h6_toReal : (6 : ℝ≥0∞).toReal = 6 := by norm_num
    rw [lpNorm_eq_integral_norm_rpow_toReal h6_ne_zero h6_ne_top hf.aestronglyMeasurable,
      h6_toReal]
    have hint_eq : (∫ x, G x ^ q₁ ∂μ) = ∫ x, ‖f x‖ ^ (6 : ℝ) ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [G]; rw [← Real.rpow_mul (norm_nonneg _)]; congr 1; dsimp [β, q₁]; field_simp
    rw [hint_eq, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1; dsimp [q₁]; field_simp
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h2_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [lpNorm_eq_integral_norm_rpow_toReal h2_ne_zero h2_ne_top hf.aestronglyMeasurable,
    h2_toReal, hFG_eq]
  rw [hF_int, hG_int] at hholder
  calc
    (∫ x, F x * G x ∂μ) ^ (2 : ℝ)⁻¹
        ≤ (lpNorm f (ENNReal.ofReal q) μ ^ (4 * q / (6 - q)) *
            lpNorm f 6 μ ^ (6 * (2 - q) / (6 - q))) ^ (2 : ℝ)⁻¹ :=
          Real.rpow_le_rpow (integral_nonneg fun x ↦ mul_nonneg
            (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
            hholder (by norm_num)
    _ = (lpNorm f (ENNReal.ofReal q) μ ^ (4 * q / (6 - q))) ^ (2 : ℝ)⁻¹ *
          (lpNorm f 6 μ ^ (6 * (2 - q) / (6 - q))) ^ (2 : ℝ)⁻¹ :=
          Real.mul_rpow (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg lpNorm_nonneg _)
    _ = lpNorm f (ENNReal.ofReal q) μ ^ (2 * q / (6 - q)) *
          lpNorm f 6 μ ^ (3 * (2 - q) / (6 - q)) := by
          rw [← Real.rpow_mul lpNorm_nonneg, ← Real.rpow_mul lpNorm_nonneg]
          congr 1
          · congr 1; field_simp; ring
          · congr 1; field_simp; ring

private lemma lpNorm_two_le_lpNorm_rpow_annulusSet_rt {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : Continuous f) {r R t : ℝ}
    (hr : 2 ≤ r) (hR : 0 < R) (ht₁ : 3 * R / 2 ≤ t) (ht₂ : t ≤ 2 * R) :
    lpNorm f 2 (volume.restrict (annulusSet R t)) ≤
      unitBallVol3 ^ (1 / 2 - 1 / r) * R ^ (3 * (1 / 2 - 1 / r)) *
        lpNorm f (ENNReal.ofReal r) (volume.restrict (annulusSet R t)) := by
  let μ := volume.restrict (annulusSet R t)
  have hr_pos : 0 < r := by linarith
  have h2_le_r : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hr
  have hel := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) h2_le_r hf.aestronglyMeasurable
  have hmem_r : MemLp f (ENNReal.ofReal r) μ := memLp_annulusSet_of_continuous hf R t _
  have hfin_univ : μ Set.univ ≠ ⊤ := by
    have := isFiniteMeasure_annulusSet R t
    exact measure_ne_top μ Set.univ
  have hexp_nonneg : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal r).toReal := by
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, ENNReal.toReal_ofReal hr_pos.le]
    have : 1 / r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr
    linarith
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hmem_r.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp_nonneg hfin_univ))
    hel
  simp only [toReal_eLpNorm, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hr_pos.le] at htoReal
  have huniv_eq : (μ Set.univ ^ (1 / 2 - 1 / r)).toReal =
      volume.real (annulusSet R t) ^ (1 / 2 - 1 / r) := by
    dsimp [μ, Measure.real]
    rw [Measure.restrict_apply_univ, ENNReal.toReal_rpow]
  rw [huniv_eq] at htoReal
  have hexp : 0 ≤ 1 / 2 - 1 / r := by
    have : 1 / r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr
    linarith
  have hvol_pos : 0 < volume.real (annulusSet R t) := volume_real_annulusSet_rt_pos hR ht₁
  have hvol_le : volume.real (annulusSet R t) ≤ unitBallVol3 * R ^ 3 :=
    volume_real_annulusSet_rt_le hR ht₂
  have hrpow_le : volume.real (annulusSet R t) ^ (1 / 2 - 1 / r) ≤
      unitBallVol3 ^ (1 / 2 - 1 / r) * R ^ (3 * (1 / 2 - 1 / r)) := by
    calc
      volume.real (annulusSet R t) ^ (1 / 2 - 1 / r)
          ≤ (unitBallVol3 * R ^ 3) ^ (1 / 2 - 1 / r) :=
            Real.rpow_le_rpow hvol_pos.le hvol_le hexp
      _ = unitBallVol3 ^ (1 / 2 - 1 / r) * (R ^ (3 : ℕ)) ^ (1 / 2 - 1 / r) := by
            rw [Real.mul_rpow unitBallVol3_pos.le (by positivity)]
      _ = unitBallVol3 ^ (1 / 2 - 1 / r) * R ^ (3 * (1 / 2 - 1 / r)) := by
            rw [← Real.rpow_natCast R 3, ← Real.rpow_mul hR.le]
            norm_num
  calc
    lpNorm f 2 μ
        ≤ lpNorm f (ENNReal.ofReal r) μ * volume.real (annulusSet R t) ^ (1 / 2 - 1 / r) :=
          htoReal
    _ ≤ lpNorm f (ENNReal.ofReal r) μ *
          (unitBallVol3 ^ (1 / 2 - 1 / r) * R ^ (3 * (1 / 2 - 1 / r))) :=
          mul_le_mul_of_nonneg_left hrpow_le lpNorm_nonneg
    _ = unitBallVol3 ^ (1 / 2 - 1 / r) * R ^ (3 * (1 / 2 - 1 / r)) *
          lpNorm f (ENNReal.ofReal r) μ := by ring

/-! ## Weighted Young inequalities and general mixed-regime bounds -/

private lemma young_two_weighted {w₁ w₂ δ A K : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1)
    (hδ : 0 < δ) (hA : 0 ≤ A) (hK : 0 ≤ K) :
    K * A ^ (2 * w₁) ≤ δ * A ^ 2 + (w₂ * (w₁ / δ) ^ (w₁ / w₂)) * K ^ (1 / w₂) := by
  let p₁ : ℝ := (δ / w₁) * A ^ 2
  let p₂ : ℝ := (w₁ / δ) ^ (w₁ / w₂) * K ^ (1 / w₂)
  have hp₁ : 0 ≤ p₁ := mul_nonneg (div_nonneg hδ.le hw₁.le) (sq_nonneg A)
  have hp₂ : 0 ≤ p₂ :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg hw₁.le hδ.le) _) (Real.rpow_nonneg hK _)
  have ham := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hp₁ hp₂ hw
  have hp₁_pow : p₁ ^ w₁ = (δ / w₁) ^ w₁ * A ^ (2 * w₁) := by
    dsimp [p₁]
    rw [Real.mul_rpow (div_nonneg hδ.le hw₁.le) (sq_nonneg A), ← Real.rpow_natCast A 2,
      ← Real.rpow_mul hA]
    norm_num
  have hp₂_pow : p₂ ^ w₂ = (w₁ / δ) ^ w₁ * K := by
    dsimp [p₂]
    rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hw₁.le hδ.le) _) (Real.rpow_nonneg hK _),
      ← Real.rpow_mul (div_nonneg hw₁.le hδ.le), ← Real.rpow_mul hK,
      div_mul_cancel₀ _ hw₂.ne', one_div_mul_cancel hw₂.ne', Real.rpow_one]
  have hcancel : (δ / w₁) ^ w₁ * (w₁ / δ) ^ w₁ = 1 := by
    rw [← Real.mul_rpow (div_nonneg hδ.le hw₁.le) (div_nonneg hw₁.le hδ.le),
      show (δ / w₁) * (w₁ / δ) = 1 by field_simp, Real.one_rpow]
  have hlhs : p₁ ^ w₁ * p₂ ^ w₂ = K * A ^ (2 * w₁) := by
    rw [hp₁_pow, hp₂_pow]
    calc
      ((δ / w₁) ^ w₁ * A ^ (2 * w₁)) * ((w₁ / δ) ^ w₁ * K)
          = ((δ / w₁) ^ w₁ * (w₁ / δ) ^ w₁) * (K * A ^ (2 * w₁)) := by ring
      _ = K * A ^ (2 * w₁) := by rw [hcancel, one_mul]
  have hrhs : w₁ * p₁ + w₂ * p₂ = δ * A ^ 2 + (w₂ * (w₁ / δ) ^ (w₁ / w₂)) * K ^ (1 / w₂) := by
    dsimp [p₁, p₂]
    rw [show w₁ * ((δ / w₁) * A ^ 2) = δ * A ^ 2 by field_simp]
    ring
  rw [hlhs, hrhs] at ham
  exact ham

private lemma young_three_weighted {w₁ w₂ w₃ δ σ A B K : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hw : w₁ + w₂ + w₃ = 1)
    (hδ : 0 < δ) (hσ : 0 < σ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    K * A ^ (2 * w₁) * B ^ (2 * w₂) ≤
      δ * A ^ 2 + σ * B ^ 2 +
        (w₃ * ((w₁ / δ) ^ (w₁ / w₃) * (w₂ / σ) ^ (w₂ / w₃))) * K ^ (1 / w₃) := by
  let w₁₂ : ℝ := w₁ + w₂
  have hw₁₂ : 0 < w₁₂ := by dsimp [w₁₂]; linarith
  have hw₁₂₃ : w₁₂ + w₃ = 1 := by dsimp [w₁₂]; linarith
  let u₁ : ℝ := w₁ / w₁₂
  let u₂ : ℝ := w₂ / w₁₂
  have hu₁ : 0 < u₁ := div_pos hw₁ hw₁₂
  have hu₂ : 0 < u₂ := div_pos hw₂ hw₁₂
  have hu : u₁ + u₂ = 1 := by dsimp [u₁, u₂, w₁₂]; field_simp
  let p₁ : ℝ := (δ / w₁) * A ^ 2
  let p₂ : ℝ := (σ / w₂) * B ^ 2
  have hp₁ : 0 ≤ p₁ := mul_nonneg (div_nonneg hδ.le hw₁.le) (sq_nonneg A)
  have hp₂ : 0 ≤ p₂ := mul_nonneg (div_nonneg hσ.le hw₂.le) (sq_nonneg B)
  have ham12 := Real.geom_mean_le_arith_mean2_weighted hu₁.le hu₂.le hp₁ hp₂ hu
  have ham12_pow : (p₁ ^ u₁ * p₂ ^ u₂) ^ w₁₂ ≤ (u₁ * p₁ + u₂ * p₂) ^ w₁₂ :=
    Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hp₁ _) (Real.rpow_nonneg hp₂ _))
      ham12 hw₁₂.le
  have hlhs12 : (p₁ ^ u₁ * p₂ ^ u₂) ^ w₁₂ = p₁ ^ w₁ * p₂ ^ w₂ := by
    rw [Real.mul_rpow (Real.rpow_nonneg hp₁ _) (Real.rpow_nonneg hp₂ _),
      ← Real.rpow_mul hp₁, ← Real.rpow_mul hp₂]
    dsimp [u₁, u₂]
    rw [div_mul_cancel₀ _ hw₁₂.ne', div_mul_cancel₀ _ hw₁₂.ne']
  let q₁ : ℝ := u₁ * p₁ + u₂ * p₂
  let q₂ : ℝ := ((w₁ / δ) ^ (w₁ / w₃) * (w₂ / σ) ^ (w₂ / w₃)) * K ^ (1 / w₃)
  have hq₁ : 0 ≤ q₁ := add_nonneg (mul_nonneg hu₁.le hp₁) (mul_nonneg hu₂.le hp₂)
  have hq₂ : 0 ≤ q₂ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg hw₁.le hδ.le) _)
      (Real.rpow_nonneg (div_nonneg hw₂.le hσ.le) _)) (Real.rpow_nonneg hK _)
  have ham3 := Real.geom_mean_le_arith_mean2_weighted hw₁₂.le hw₃.le hq₁ hq₂ hw₁₂₃
  have hstep : p₁ ^ w₁ * p₂ ^ w₂ * q₂ ^ w₃ ≤ w₁₂ * q₁ + w₃ * q₂ := by
    calc
      p₁ ^ w₁ * p₂ ^ w₂ * q₂ ^ w₃
          ≤ q₁ ^ w₁₂ * q₂ ^ w₃ :=
            mul_le_mul_of_nonneg_right (hlhs12 ▸ ham12_pow) (Real.rpow_nonneg hq₂ _)
      _ ≤ w₁₂ * q₁ + w₃ * q₂ := ham3
  have hp₁_pow : p₁ ^ w₁ = (δ / w₁) ^ w₁ * A ^ (2 * w₁) := by
    dsimp [p₁]
    rw [Real.mul_rpow (div_nonneg hδ.le hw₁.le) (sq_nonneg A), ← Real.rpow_natCast A 2,
      ← Real.rpow_mul hA]
    norm_num
  have hp₂_pow : p₂ ^ w₂ = (σ / w₂) ^ w₂ * B ^ (2 * w₂) := by
    dsimp [p₂]
    rw [Real.mul_rpow (div_nonneg hσ.le hw₂.le) (sq_nonneg B), ← Real.rpow_natCast B 2,
      ← Real.rpow_mul hB]
    norm_num
  have hq₂_pow : q₂ ^ w₃ = (w₁ / δ) ^ w₁ * (w₂ / σ) ^ w₂ * K := by
    dsimp [q₂]
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (div_nonneg hw₁.le hδ.le) _)
      (Real.rpow_nonneg (div_nonneg hw₂.le hσ.le) _)) (Real.rpow_nonneg hK _),
      Real.mul_rpow (Real.rpow_nonneg (div_nonneg hw₁.le hδ.le) _)
        (Real.rpow_nonneg (div_nonneg hw₂.le hσ.le) _),
      ← Real.rpow_mul (div_nonneg hw₁.le hδ.le), ← Real.rpow_mul (div_nonneg hw₂.le hσ.le),
      ← Real.rpow_mul hK, div_mul_cancel₀ _ hw₃.ne', div_mul_cancel₀ _ hw₃.ne',
      one_div_mul_cancel hw₃.ne', Real.rpow_one]
  have hcancel1 : (δ / w₁) ^ w₁ * (w₁ / δ) ^ w₁ = 1 := by
    rw [← Real.mul_rpow (div_nonneg hδ.le hw₁.le) (div_nonneg hw₁.le hδ.le),
      show (δ / w₁) * (w₁ / δ) = 1 by field_simp, Real.one_rpow]
  have hcancel2 : (σ / w₂) ^ w₂ * (w₂ / σ) ^ w₂ = 1 := by
    rw [← Real.mul_rpow (div_nonneg hσ.le hw₂.le) (div_nonneg hw₂.le hσ.le),
      show (σ / w₂) * (w₂ / σ) = 1 by field_simp, Real.one_rpow]
  have hlhs_final : p₁ ^ w₁ * p₂ ^ w₂ * q₂ ^ w₃ = K * A ^ (2 * w₁) * B ^ (2 * w₂) := by
    rw [hp₁_pow, hp₂_pow, hq₂_pow]
    calc
      ((δ / w₁) ^ w₁ * A ^ (2 * w₁)) * ((σ / w₂) ^ w₂ * B ^ (2 * w₂)) *
          ((w₁ / δ) ^ w₁ * (w₂ / σ) ^ w₂ * K)
          = ((δ / w₁) ^ w₁ * (w₁ / δ) ^ w₁) * ((σ / w₂) ^ w₂ * (w₂ / σ) ^ w₂) *
              (K * A ^ (2 * w₁) * B ^ (2 * w₂)) := by ring
      _ = K * A ^ (2 * w₁) * B ^ (2 * w₂) := by rw [hcancel1, hcancel2, one_mul, one_mul]
  have hrhs_final : w₁₂ * q₁ + w₃ * q₂ =
      δ * A ^ 2 + σ * B ^ 2 +
        (w₃ * ((w₁ / δ) ^ (w₁ / w₃) * (w₂ / σ) ^ (w₂ / w₃))) * K ^ (1 / w₃) := by
    dsimp [q₁, q₂, u₁, u₂, p₁, p₂]
    rw [show w₁₂ * (w₁ / w₁₂ * ((δ / w₁) * A ^ 2) + w₂ / w₁₂ * ((σ / w₂) * B ^ 2)) =
        δ * A ^ 2 + σ * B ^ 2 by field_simp]
    ring
  rw [hlhs_final, hrhs_final] at hstep
  exact hstep

private lemma general_interp_left {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : EuclideanSpace ℝ (Fin 3) → E₁} {g : EuclideanSpace ℝ (Fin 3) → E₂}
    (hf : Continuous f) (hg : Continuous g) {p sExp R s t : ℝ}
    (hp₁ : 1 ≤ p) (hp₂ : p < 2) (hs₁ : 2 ≤ sExp)
    (hR : 0 < R) (hs : 3 * R / 2 ≤ s) (hst : s < t) (ht : t ≤ 2 * R) :
    (1 / (t - s)) * ∫ x in annulusSet s t, ‖f x‖ * ‖g x‖ ≤
      (unitBallVol3 ^ (1 / 2 - 1 / sExp) / (t - s)) * R ^ (3 * (1 / 2 - 1 / sExp)) *
        lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ^ (2 * p / (6 - p)) *
        lpNorm g (ENNReal.ofReal sExp) (volume.restrict (annulusSet R t)) *
        lpNorm f 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - p) / (6 - p)) := by
  have hts : 0 < 1 / (t - s) := one_div_pos.2 (sub_pos.2 hst)
  have hint := integral_annulusSet_st_le_lpNorm2 hf hg (t := t) hR hs
  have hf2 := lpNorm_two_le_lpNorm_rpow_six hf (R := R) (t := t) hp₁ hp₂
  have hg2 := lpNorm_two_le_lpNorm_rpow_annulusSet_rt hg hs₁ hR (by linarith) ht
  calc
    (1 / (t - s)) * ∫ x in annulusSet s t, ‖f x‖ * ‖g x‖
        ≤ (1 / (t - s)) * (lpNorm f 2 (volume.restrict (annulusSet R t)) *
            lpNorm g 2 (volume.restrict (annulusSet R t))) :=
          mul_le_mul_of_nonneg_left hint hts.le
    _ ≤ (1 / (t - s)) *
          ((lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ^ (2 * p / (6 - p)) *
              lpNorm f 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - p) / (6 - p))) *
            (unitBallVol3 ^ (1 / 2 - 1 / sExp) * R ^ (3 * (1 / 2 - 1 / sExp)) *
              lpNorm g (ENNReal.ofReal sExp) (volume.restrict (annulusSet R t)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hf2 hg2 lpNorm_nonneg
              (mul_nonneg (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg lpNorm_nonneg _)))
            hts.le
    _ = (unitBallVol3 ^ (1 / 2 - 1 / sExp) / (t - s)) * R ^ (3 * (1 / 2 - 1 / sExp)) *
          lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ^ (2 * p / (6 - p)) *
          lpNorm g (ENNReal.ofReal sExp) (volume.restrict (annulusSet R t)) *
          lpNorm f 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - p) / (6 - p)) := by ring

private lemma exists_general_young_left {p sExp η : ℝ}
    (hp₁ : 1 ≤ p) (hp₂ : p < 2) (hs₁ : 2 ≤ sExp) (hη : 0 < η) :
    ∃ C_η : ℝ, 0 < C_η ∧
      ∀ {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
        {f : EuclideanSpace ℝ (Fin 3) → E₁} {g : EuclideanSpace ℝ (Fin 3) → E₂}
        {R s t : ℝ},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R → Continuous f → Continuous g →
        (1 / (t - s)) * ∫ x in annulusSet s t, ‖f x‖ * ‖g x‖ ≤
          η * lpNorm f 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_η / (t - s) ^ (2 * (6 - p) / (6 + p))) *
            R ^ (3 * (sExp - 2) * (6 - p) / (sExp * (6 + p))) *
            lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^
              (4 * p / (6 + p)) *
            lpNorm g (ENNReal.ofReal sExp) (volume.restrict (annulusSet R (2 * R))) ^
              (2 * (6 - p) / (6 + p)) := by
  let C₀ : ℝ := unitBallVol3 ^ (1 / 2 - 1 / sExp)
  have hC₀ : 0 < C₀ := Real.rpow_pos_of_pos unitBallVol3_pos _
  have h6p : 0 < 6 - p := by linarith
  have h2p : 0 < 2 - p := by linarith
  have h6pp : 0 < 6 + p := by linarith
  have hp_pos : 0 < p := by linarith
  have hs_pos : 0 < sExp := by linarith
  let w₁ : ℝ := 3 * (2 - p) / (2 * (6 - p))
  let w₂ : ℝ := (6 + p) / (2 * (6 - p))
  have hw₁ : 0 < w₁ := by dsimp [w₁]; positivity
  have hw₂ : 0 < w₂ := by dsimp [w₂]; positivity
  have hw : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp; ring
  have h1w₂ : 1 / w₂ = 2 * (6 - p) / (6 + p) := by dsimp [w₂]; field_simp
  refine ⟨w₂ * (w₁ / η) ^ (w₁ / w₂) * C₀ ^ (1 / w₂), by positivity, ?_⟩
  intro E₁ E₂ _ _ f g R s t hR hs hst ht hf hg
  let A : ℝ := lpNorm f 6 (volume.restrict (annulusSet R t))
  let U : ℝ := lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R)))
  let V : ℝ := lpNorm g (ENNReal.ofReal sExp) (volume.restrict (annulusSet R (2 * R)))
  have hts : 0 < t - s := sub_pos.2 hst
  let K : ℝ := (C₀ / (t - s)) * R ^ (3 * (1 / 2 - 1 / sExp)) * U ^ (2 * p / (6 - p)) * V
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hC₀.le hts.le) (Real.rpow_nonneg hR.le _))
      (Real.rpow_nonneg lpNorm_nonneg _)) lpNorm_nonneg
  have hU_mono : lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ≤ U :=
    lpNorm_annulusSet_mono_of_subset hf le_rfl ht _
  have hV_mono : lpNorm g (ENNReal.ofReal sExp) (volume.restrict (annulusSet R t)) ≤ V :=
    lpNorm_annulusSet_mono_of_subset hg le_rfl ht _
  have hstep1 : (1 / (t - s)) * ∫ x in annulusSet s t, ‖f x‖ * ‖g x‖ ≤ K * A ^ (2 * w₁) := by
    rw [show 2 * w₁ = 3 * (2 - p) / (6 - p) by dsimp [w₁]; field_simp]
    dsimp [K, A, C₀]
    calc
      (1 / (t - s)) * ∫ x in annulusSet s t, ‖f x‖ * ‖g x‖
          ≤ (unitBallVol3 ^ (1 / 2 - 1 / sExp) / (t - s)) * R ^ (3 * (1 / 2 - 1 / sExp)) *
              lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ^ (2 * p / (6 - p)) *
              lpNorm g (ENNReal.ofReal sExp) (volume.restrict (annulusSet R t)) *
              lpNorm f 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - p) / (6 - p)) :=
            general_interp_left hf hg hp₁ hp₂ hs₁ hR hs hst ht
      _ ≤ (unitBallVol3 ^ (1 / 2 - 1 / sExp) / (t - s)) * R ^ (3 * (1 / 2 - 1 / sExp)) *
            U ^ (2 * p / (6 - p)) * V *
            lpNorm f 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - p) / (6 - p)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow lpNorm_nonneg hU_mono (by positivity))
                (mul_nonneg (div_nonneg hC₀.le hts.le) (Real.rpow_nonneg hR.le _)))
              hV_mono lpNorm_nonneg
              (mul_nonneg (mul_nonneg (div_nonneg hC₀.le hts.le) (Real.rpow_nonneg hR.le _))
                (Real.rpow_nonneg lpNorm_nonneg _)))
            (Real.rpow_nonneg lpNorm_nonneg _)
  have hyoung := young_two_weighted (A := A) hw₁ hw₂ hw hη lpNorm_nonneg hK
  have hC0_eq : C₀ ^ (2 * (6 - p) / (6 + p)) = C₀ ^ (1 / w₂) := by rw [h1w₂]
  have hR_exp : 3 * (1 / 2 - 1 / sExp) * (2 * (6 - p) / (6 + p)) =
      3 * (sExp - 2) * (6 - p) / (sExp * (6 + p)) := by field_simp
  have hU_exp : 2 * p / (6 - p) * (2 * (6 - p) / (6 + p)) = 4 * p / (6 + p) := by
    field_simp; ring
  have hK_pow : K ^ (1 / w₂) =
      (C₀ ^ (1 / w₂) / (t - s) ^ (2 * (6 - p) / (6 + p))) *
        R ^ (3 * (sExp - 2) * (6 - p) / (sExp * (6 + p))) *
        U ^ (4 * p / (6 + p)) * V ^ (2 * (6 - p) / (6 + p)) := by
    dsimp [K]
    rw [Real.mul_rpow
      (mul_nonneg (mul_nonneg (div_nonneg hC₀.le hts.le) (Real.rpow_nonneg hR.le _))
        (Real.rpow_nonneg lpNorm_nonneg _)) lpNorm_nonneg,
      Real.mul_rpow
        (mul_nonneg (div_nonneg hC₀.le hts.le) (Real.rpow_nonneg hR.le _))
        (Real.rpow_nonneg lpNorm_nonneg _),
      Real.mul_rpow (div_nonneg hC₀.le hts.le) (Real.rpow_nonneg hR.le _),
      Real.div_rpow hC₀.le hts.le,
      ← Real.rpow_mul hR.le, ← Real.rpow_mul lpNorm_nonneg, h1w₂,
      hC0_eq, hR_exp, hU_exp]
  calc
    (1 / (t - s)) * ∫ x in annulusSet s t, ‖f x‖ * ‖g x‖
        ≤ K * A ^ (2 * w₁) := hstep1
    _ ≤ η * A ^ 2 + (w₂ * (w₁ / η) ^ (w₁ / w₂)) * K ^ (1 / w₂) := hyoung
    _ = η * A ^ 2 +
          (w₂ * (w₁ / η) ^ (w₁ / w₂) * C₀ ^ (1 / w₂) /
              (t - s) ^ (2 * (6 - p) / (6 + p))) *
            R ^ (3 * (sExp - 2) * (6 - p) / (sExp * (6 + p))) *
            U ^ (4 * p / (6 + p)) * V ^ (2 * (6 - p) / (6 + p)) := by
          rw [hK_pow]; ring

/-! ## Lemma 2.8 (i)–(vii): Estimates for $J_5$ -/

/-- Lemma 2.8(ii) (`\eqref{ine2.15}`): for $1 \le q < 2$ and $1 \le r < 2$,
$$J_5 \le \frac{1}{t - s} \|v\|_{L^q(B_t \setminus B_R)}^{\frac{2q}{6 - q}}
  \|\theta - \overline{\theta}_R\|_{L^r(B_t \setminus B_R)}^{\frac{2r}{6 - r}}
  \|v\|_{L^6(B_t \setminus B_R)}^{\frac{3(2 - q)}{6 - q}}
  \|\theta - \overline{\theta}_R\|_{L^6(B_t \setminus B_R)}^{\frac{3(2 - r)}{6 - r}}.$$ -/
theorem termJ5_le_interp_lt_two {q r R s t : ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hq₁ : 1 ≤ q) (hq₂ : q < 2) (hr₁ : 1 ≤ r) (hr₂ : r < 2)
    (hR : 0 < R) (hs : 3 * R / 2 ≤ s) (hst : s < t)
    (hv : Continuous v) (hθ : Continuous θ) :
    termJ5 R s t v θ ≤
      (1 / (t - s)) *
        lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) ^ (2 * q / (6 - q)) *
        lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
          (volume.restrict (annulusSet R t)) ^ (2 * r / (6 - r)) *
        lpNorm v 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - q) / (6 - q)) *
        lpNorm (fun x ↦ θ x - thetaMean R θ) 6
          (volume.restrict (annulusSet R t)) ^ (3 * (2 - r) / (6 - r)) := by
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ θ x - thetaMean R θ
  have hψ : Continuous ψ := hθ.sub continuous_const
  have hts : 0 < 1 / (t - s) := one_div_pos.2 (sub_pos.2 hst)
  have hint : ∫ x in annulusSet s t, ‖v x‖ * |ψ x| ≤
      lpNorm v 2 (volume.restrict (annulusSet R t)) *
        lpNorm ψ 2 (volume.restrict (annulusSet R t)) := by
    simpa [Real.norm_eq_abs] using integral_annulusSet_st_le_lpNorm2 hv hψ hR hs
  have hv2 := lpNorm_two_le_lpNorm_rpow_six hv (R := R) (t := t) hq₁ hq₂
  have hψ2 := lpNorm_two_le_lpNorm_rpow_six hψ (R := R) (t := t) hr₁ hr₂
  rw [termJ5_def]
  calc
    (1 / (t - s)) * ∫ x in annulusSet s t, ‖v x‖ * |ψ x|
        ≤ (1 / (t - s)) * (lpNorm v 2 (volume.restrict (annulusSet R t)) *
            lpNorm ψ 2 (volume.restrict (annulusSet R t))) :=
          mul_le_mul_of_nonneg_left hint hts.le
    _ ≤ (1 / (t - s)) *
          ((lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) ^ (2 * q / (6 - q)) *
              lpNorm v 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - q) / (6 - q))) *
            (lpNorm ψ (ENNReal.ofReal r) (volume.restrict (annulusSet R t)) ^ (2 * r / (6 - r)) *
              lpNorm ψ 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - r) / (6 - r)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hv2 hψ2 lpNorm_nonneg
              (mul_nonneg (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg lpNorm_nonneg _)))
            hts.le
    _ = (1 / (t - s)) *
          lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) ^ (2 * q / (6 - q)) *
          lpNorm ψ (ENNReal.ofReal r) (volume.restrict (annulusSet R t)) ^ (2 * r / (6 - r)) *
          lpNorm v 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - q) / (6 - q)) *
          lpNorm ψ 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - r) / (6 - r)) := by ring

/-- Lemma 2.8(i) (`\eqref{ine2.14}`): for $1 \le q < 2$, $1 \le r < 2$, and $\delta, \sigma > 0$,
there exists a uniform constant $C_{\delta,\sigma} > 0$ such that
$$J_5 \le \delta \|v\|_{L^6(B_t \setminus B_R)}^2 +
  \sigma \|\theta - \overline{\theta}_R\|_{L^6(B_t \setminus B_R)}^2 +
  \frac{C_{\delta,\sigma}}{(t - s)^{\frac{(6 - q)(6 - r)}{q(6 - r) + r(6 - q)}}}
  \|v\|_{L^q(B_{2R} \setminus B_R)}^{\frac{2q(6 - r)}{q(6 - r) + r(6 - q)}}
  \|\theta - \overline{\theta}_R\|_{L^r(B_{2R} \setminus B_R)}^
    {\frac{2r(6 - q)}{q(6 - r) + r(6 - q)}}.$$ -/
theorem exists_termJ5_le_young_lt_two {q r δ σ : ℝ}
    (hq₁ : 1 ≤ q) (hq₂ : q < 2) (hr₁ : 1 ≤ r) (hr₂ : r < 2) (hδ : 0 < δ) (hσ : 0 < σ) :
    ∃ C_ds : ℝ, 0 < C_ds ∧
      ∀ {R s t : ℝ} {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {θ : EuclideanSpace ℝ (Fin 3) → ℝ},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R → Continuous v → Continuous θ →
        termJ5 R s t v θ ≤
          δ * lpNorm v 6 (volume.restrict (annulusSet R t)) ^ 2 +
          σ * lpNorm (fun x ↦ θ x - thetaMean R θ) 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_ds / (t - s) ^ ((6 - q) * (6 - r) / (q * (6 - r) + r * (6 - q)))) *
            lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^
              (2 * q * (6 - r) / (q * (6 - r) + r * (6 - q))) *
            lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
              (volume.restrict (annulusSet R (2 * R))) ^
              (2 * r * (6 - q) / (q * (6 - r) + r * (6 - q))) := by
  have h6q : 0 < 6 - q := by linarith
  have h6r : 0 < 6 - r := by linarith
  have h2q : 0 < 2 - q := by linarith
  have h2r : 0 < 2 - r := by linarith
  have hq_pos : 0 < q := by linarith
  have hr_pos : 0 < r := by linarith
  let D : ℝ := q * (6 - r) + r * (6 - q)
  have hD : 0 < D := by dsimp [D]; positivity
  let w₁ : ℝ := 3 * (2 - q) / (2 * (6 - q))
  let w₂ : ℝ := 3 * (2 - r) / (2 * (6 - r))
  let w₃ : ℝ := D / ((6 - q) * (6 - r))
  have hw₁ : 0 < w₁ := by dsimp [w₁]; positivity
  have hw₂ : 0 < w₂ := by dsimp [w₂]; positivity
  have hw₃ : 0 < w₃ := by dsimp [w₃]; positivity
  have hw : w₁ + w₂ + w₃ = 1 := by dsimp [w₁, w₂, w₃, D]; field_simp; ring
  refine ⟨w₃ * ((w₁ / δ) ^ (w₁ / w₃) * (w₂ / σ) ^ (w₂ / w₃)), by positivity, ?_⟩
  intro R s t v θ hR hs hst ht hv hθ
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ θ x - thetaMean R θ
  have hψ : Continuous ψ := hθ.sub continuous_const
  let A : ℝ := lpNorm v 6 (volume.restrict (annulusSet R t))
  let B : ℝ := lpNorm ψ 6 (volume.restrict (annulusSet R t))
  let U : ℝ := lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R)))
  let V : ℝ := lpNorm ψ (ENNReal.ofReal r) (volume.restrict (annulusSet R (2 * R)))
  have hts : 0 < t - s := sub_pos.2 hst
  let K : ℝ := (1 / (t - s)) * U ^ (2 * q / (6 - q)) * V ^ (2 * r / (6 - r))
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg (one_div_nonneg.2 hts.le) (Real.rpow_nonneg lpNorm_nonneg _))
      (Real.rpow_nonneg lpNorm_nonneg _)
  have hU_mono : lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) ≤ U :=
    lpNorm_annulusSet_mono_of_subset hv le_rfl ht _
  have hV_mono : lpNorm ψ (ENNReal.ofReal r) (volume.restrict (annulusSet R t)) ≤ V :=
    lpNorm_annulusSet_mono_of_subset hψ le_rfl ht _
  have hinterp := termJ5_le_interp_lt_two hq₁ hq₂ hr₁ hr₂ hR hs hst hv hθ
  have hstep1 : termJ5 R s t v θ ≤ K * A ^ (2 * w₁) * B ^ (2 * w₂) := by
    rw [show 2 * w₁ = 3 * (2 - q) / (6 - q) by dsimp [w₁]; field_simp,
      show 2 * w₂ = 3 * (2 - r) / (6 - r) by dsimp [w₂]; field_simp]
    dsimp [K, A, B, ψ]
    calc
      termJ5 R s t v θ
          ≤ (1 / (t - s)) *
              lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) ^ (2 * q / (6 - q)) *
              lpNorm ψ (ENNReal.ofReal r) (volume.restrict (annulusSet R t)) ^ (2 * r / (6 - r)) *
              lpNorm v 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - q) / (6 - q)) *
              lpNorm ψ 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - r) / (6 - r)) := hinterp
      _ ≤ (1 / (t - s)) * U ^ (2 * q / (6 - q)) * V ^ (2 * r / (6 - r)) *
            lpNorm v 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - q) / (6 - q)) *
            lpNorm ψ 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - r) / (6 - r)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow lpNorm_nonneg hU_mono (by positivity))
                  (one_div_nonneg.2 hts.le))
                (Real.rpow_le_rpow lpNorm_nonneg hV_mono (by positivity))
                (Real.rpow_nonneg lpNorm_nonneg _)
                (mul_nonneg (one_div_nonneg.2 hts.le) (Real.rpow_nonneg lpNorm_nonneg _)))
              (Real.rpow_nonneg lpNorm_nonneg _))
            (Real.rpow_nonneg lpNorm_nonneg _)
  have hA_nn : 0 ≤ A := lpNorm_nonneg
  have hB_nn : 0 ≤ B := lpNorm_nonneg
  have hyoung := young_three_weighted hw₁ hw₂ hw₃ hw hδ hσ hA_nn hB_nn hK
  have h1w₃ : 1 / w₃ = (6 - q) * (6 - r) / D := by dsimp [w₃]; field_simp
  have hU_exp : 2 * q / (6 - q) * ((6 - q) * (6 - r) / D) = 2 * q * (6 - r) / D := by
    field_simp
  have hV_exp : 2 * r / (6 - r) * ((6 - q) * (6 - r) / D) = 2 * r * (6 - q) / D := by
    field_simp
  have hK_pow : K ^ (1 / w₃) =
      (1 / (t - s) ^ ((6 - q) * (6 - r) / D)) *
        U ^ (2 * q * (6 - r) / D) * V ^ (2 * r * (6 - q) / D) := by
    dsimp [K]
    rw [Real.mul_rpow (mul_nonneg (one_div_nonneg.2 hts.le) (Real.rpow_nonneg lpNorm_nonneg _))
      (Real.rpow_nonneg lpNorm_nonneg _),
      Real.mul_rpow (one_div_nonneg.2 hts.le) (Real.rpow_nonneg lpNorm_nonneg _),
      Real.div_rpow zero_le_one hts.le, Real.one_rpow,
      ← Real.rpow_mul lpNorm_nonneg, ← Real.rpow_mul lpNorm_nonneg, h1w₃, hU_exp, hV_exp]
  calc
    termJ5 R s t v θ
        ≤ K * A ^ (2 * w₁) * B ^ (2 * w₂) := hstep1
    _ ≤ δ * A ^ 2 + σ * B ^ 2 +
          (w₃ * ((w₁ / δ) ^ (w₁ / w₃) * (w₂ / σ) ^ (w₂ / w₃))) * K ^ (1 / w₃) := hyoung
    _ = δ * A ^ 2 + σ * B ^ 2 +
          (w₃ * ((w₁ / δ) ^ (w₁ / w₃) * (w₂ / σ) ^ (w₂ / w₃)) /
              (t - s) ^ ((6 - q) * (6 - r) / D)) *
            U ^ (2 * q * (6 - r) / D) * V ^ (2 * r * (6 - q) / D) := by
          rw [hK_pow]; ring

/-- Lemma 2.8(iv) (`\eqref{ine2.17}`): for $1 \le q < 2$ and $2 \le r \le 6$, there exists a
uniform constant $C > 0$ such that
$$J_5 \le \frac{C}{t - s} R^{3(\frac{1}{2} - \frac{1}{r})}
  \|v\|_{L^q(B_t \setminus B_R)}^{\frac{2q}{6 - q}}
  \|\theta - \overline{\theta}_R\|_{L^r(B_t \setminus B_R)}
  \|v\|_{L^6(B_t \setminus B_R)}^{\frac{3(2 - q)}{6 - q}}.$$ -/
theorem exists_termJ5_le_interp_left {q r : ℝ}
    (hq₁ : 1 ≤ q) (hq₂ : q < 2) (hr₁ : 2 ≤ r) (_hr₂ : r ≤ 6) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R s t : ℝ} {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {θ : EuclideanSpace ℝ (Fin 3) → ℝ},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R → Continuous v → Continuous θ →
        termJ5 R s t v θ ≤
          (C / (t - s)) * R ^ (3 * (1 / 2 - 1 / r)) *
            lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) ^ (2 * q / (6 - q)) *
            lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
              (volume.restrict (annulusSet R t)) *
            lpNorm v 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - q) / (6 - q)) := by
  refine ⟨unitBallVol3 ^ (1 / 2 - 1 / r), Real.rpow_pos_of_pos unitBallVol3_pos _, ?_⟩
  intro R s t v θ hR hs hst ht hv hθ
  have hψ : Continuous (fun x ↦ θ x - thetaMean R θ) := hθ.sub continuous_const
  rw [termJ5_def]
  simpa [Real.norm_eq_abs] using
    general_interp_left hv hψ hq₁ hq₂ hr₁ hR hs hst ht

/-- Lemma 2.8(iii) (`\eqref{ine2.16}`): for $1 \le q < 2$, $2 \le r \le 6$, and $\delta > 0$,
there exists a uniform constant $C_\delta > 0$ such that
$$J_5 \le \delta \|v\|_{L^6(B_t \setminus B_R)}^2 +
  \frac{C_\delta}{(t - s)^{\frac{2(6 - q)}{6 + q}}} R^{\frac{3(r - 2)(6 - q)}{r(6 + q)}}
  \|v\|_{L^q(B_{2R} \setminus B_R)}^{\frac{4q}{6 + q}}
  \|\theta - \overline{\theta}_R\|_{L^r(B_{2R} \setminus B_R)}^{\frac{2(6 - q)}{6 + q}}.$$ -/
theorem exists_termJ5_le_young_left {q r δ : ℝ}
    (hq₁ : 1 ≤ q) (hq₂ : q < 2) (hr₁ : 2 ≤ r) (_hr₂ : r ≤ 6) (hδ : 0 < δ) :
    ∃ C_δ : ℝ, 0 < C_δ ∧
      ∀ {R s t : ℝ} {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {θ : EuclideanSpace ℝ (Fin 3) → ℝ},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R → Continuous v → Continuous θ →
        termJ5 R s t v θ ≤
          δ * lpNorm v 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_δ / (t - s) ^ (2 * (6 - q) / (6 + q))) * R ^ (3 * (r - 2) * (6 - q) / (r * (6 + q))) *
            lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^
              (4 * q / (6 + q)) *
            lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
              (volume.restrict (annulusSet R (2 * R))) ^ (2 * (6 - q) / (6 + q)) := by
  obtain ⟨C_δ, hC, hgen⟩ := exists_general_young_left hq₁ hq₂ hr₁ hδ
  refine ⟨C_δ, hC, ?_⟩
  intro R s t v θ hR hs hst ht hv hθ
  have hψ : Continuous (fun x ↦ θ x - thetaMean R θ) := hθ.sub continuous_const
  rw [termJ5_def]
  simpa [Real.norm_eq_abs] using hgen hR hs hst ht hv hψ

/-- Lemma 2.8(vi) (`\eqref{ine2.19}`): symmetric counterpart of Lemma 2.8(iv) for $2 \le q \le 6$
and $1 \le r < 2$, yielding a uniform constant $C > 0$ such that
$$J_5 \le \frac{C}{t - s} R^{3(\frac{1}{2} - \frac{1}{q})}
  \|v\|_{L^q(B_t \setminus B_R)}
  \|\theta - \overline{\theta}_R\|_{L^r(B_t \setminus B_R)}^{\frac{2r}{6 - r}}
  \|\theta - \overline{\theta}_R\|_{L^6(B_t \setminus B_R)}^{\frac{3(2 - r)}{6 - r}}.$$ -/
theorem exists_termJ5_le_interp_right {q r : ℝ}
    (hq₁ : 2 ≤ q) (_hq₂ : q ≤ 6) (hr₁ : 1 ≤ r) (hr₂ : r < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R s t : ℝ} {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {θ : EuclideanSpace ℝ (Fin 3) → ℝ},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R → Continuous v → Continuous θ →
        termJ5 R s t v θ ≤
          (C / (t - s)) * R ^ (3 * (1 / 2 - 1 / q)) *
            lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) *
            lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
              (volume.restrict (annulusSet R t)) ^ (2 * r / (6 - r)) *
            lpNorm (fun x ↦ θ x - thetaMean R θ) 6
              (volume.restrict (annulusSet R t)) ^ (3 * (2 - r) / (6 - r)) := by
  let C : ℝ := unitBallVol3 ^ (1 / 2 - 1 / q)
  refine ⟨C, Real.rpow_pos_of_pos unitBallVol3_pos _, ?_⟩
  intro R s t v θ hR hs hst ht hv hθ
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ θ x - thetaMean R θ
  have hswap : (1 / (t - s)) * ∫ x in annulusSet s t, ‖v x‖ * |ψ x| =
      (1 / (t - s)) * ∫ x in annulusSet s t, ‖ψ x‖ * ‖v x‖ := by
    congr 1
    refine setIntegral_congr_fun (measurableSet_annulusSet s t) fun x _ ↦ ?_
    rw [Real.norm_eq_abs, mul_comm]
  rw [termJ5_def]
  change (1 / (t - s)) * ∫ x in annulusSet s t, ‖v x‖ * |ψ x| ≤ _
  rw [hswap]
  calc
    (1 / (t - s)) * ∫ x in annulusSet s t, ‖ψ x‖ * ‖v x‖
        ≤ (C / (t - s)) * R ^ (3 * (1 / 2 - 1 / q)) *
            lpNorm ψ (ENNReal.ofReal r) (volume.restrict (annulusSet R t)) ^ (2 * r / (6 - r)) *
            lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) *
            lpNorm ψ 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - r) / (6 - r)) :=
          general_interp_left (hθ.sub continuous_const) hv hr₁ hr₂ hq₁ hR hs hst ht
    _ = (C / (t - s)) * R ^ (3 * (1 / 2 - 1 / q)) *
          lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) *
          lpNorm ψ (ENNReal.ofReal r) (volume.restrict (annulusSet R t)) ^ (2 * r / (6 - r)) *
          lpNorm ψ 6 (volume.restrict (annulusSet R t)) ^ (3 * (2 - r) / (6 - r)) := by ring

/-- Lemma 2.8(v) (`\eqref{ine2.18}`): symmetric counterpart of Lemma 2.8(iii) for $2 \le q \le 6$,
$1 \le r < 2$, and $\sigma > 0$, yielding a uniform constant $C_\sigma > 0$ such that
$$J_5 \le \sigma \|\theta - \overline{\theta}_R\|_{L^6(B_t \setminus B_R)}^2 +
  \frac{C_\sigma}{(t - s)^{\frac{2(6 - r)}{6 + r}}} R^{\frac{3(q - 2)(6 - r)}{q(6 + r)}}
  \|v\|_{L^q(B_{2R} \setminus B_R)}^{\frac{2(6 - r)}{6 + r}}
  \|\theta - \overline{\theta}_R\|_{L^r(B_{2R} \setminus B_R)}^{\frac{4r}{6 + r}}.$$ -/
theorem exists_termJ5_le_young_right {q r σ : ℝ}
    (hq₁ : 2 ≤ q) (_hq₂ : q ≤ 6) (hr₁ : 1 ≤ r) (hr₂ : r < 2) (hσ : 0 < σ) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ {R s t : ℝ} {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {θ : EuclideanSpace ℝ (Fin 3) → ℝ},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R → Continuous v → Continuous θ →
        termJ5 R s t v θ ≤
          σ * lpNorm (fun x ↦ θ x - thetaMean R θ) 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_σ / (t - s) ^ (2 * (6 - r) / (6 + r))) * R ^ (3 * (q - 2) * (6 - r) / (q * (6 + r))) *
            lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^
              (2 * (6 - r) / (6 + r)) *
            lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
              (volume.restrict (annulusSet R (2 * R))) ^ (4 * r / (6 + r)) := by
  obtain ⟨C_σ, hC, hgen⟩ := exists_general_young_left hr₁ hr₂ hq₁ hσ
  refine ⟨C_σ, hC, ?_⟩
  intro R s t v θ hR hs hst ht hv hθ
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ θ x - thetaMean R θ
  have hswap : (1 / (t - s)) * ∫ x in annulusSet s t, ‖v x‖ * |ψ x| =
      (1 / (t - s)) * ∫ x in annulusSet s t, ‖ψ x‖ * ‖v x‖ := by
    congr 1
    refine setIntegral_congr_fun (measurableSet_annulusSet s t) fun x _ ↦ ?_
    rw [Real.norm_eq_abs, mul_comm]
  rw [termJ5_def]
  change (1 / (t - s)) * ∫ x in annulusSet s t, ‖v x‖ * |ψ x| ≤ _
  rw [hswap]
  calc
    (1 / (t - s)) * ∫ x in annulusSet s t, ‖ψ x‖ * ‖v x‖
        ≤ σ * lpNorm ψ 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_σ / (t - s) ^ (2 * (6 - r) / (6 + r))) *
            R ^ (3 * (q - 2) * (6 - r) / (q * (6 + r))) *
            lpNorm ψ (ENNReal.ofReal r) (volume.restrict (annulusSet R (2 * R))) ^
              (4 * r / (6 + r)) *
            lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^
              (2 * (6 - r) / (6 + r)) :=
          hgen hR hs hst ht (hθ.sub continuous_const) hv
    _ = σ * lpNorm ψ 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_σ / (t - s) ^ (2 * (6 - r) / (6 + r))) *
            R ^ (3 * (q - 2) * (6 - r) / (q * (6 + r))) *
            lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^
              (2 * (6 - r) / (6 + r)) *
            lpNorm ψ (ENNReal.ofReal r) (volume.restrict (annulusSet R (2 * R))) ^
              (4 * r / (6 + r)) := by ring

/-- Lemma 2.8(vii) (`\eqref{ine2.20}`): for $2 \le q \le 6$ and $2 \le r \le 6$, there exists a
uniform constant $C > 0$ such that
$$J_5 \le \frac{C}{t - s} R^{3(1 - \frac{1}{q} - \frac{1}{r})}
  \|v\|_{L^q(B_{2R} \setminus B_R)}
  \|\theta - \overline{\theta}_R\|_{L^r(B_{2R} \setminus B_R)}.$$ -/
theorem exists_termJ5_le_of_ge_two {q r : ℝ}
    (hq₁ : 2 ≤ q) (_hq₂ : q ≤ 6) (hr₁ : 2 ≤ r) (_hr₂ : r ≤ 6) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R s t : ℝ} {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {θ : EuclideanSpace ℝ (Fin 3) → ℝ},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R → Continuous v → Continuous θ →
        termJ5 R s t v θ ≤
          (C / (t - s)) * R ^ (3 * (1 - 1 / q - 1 / r)) *
            lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) *
            lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
              (volume.restrict (annulusSet R (2 * R))) := by
  let C : ℝ := unitBallVol3 ^ (1 - 1 / q - 1 / r)
  refine ⟨C, Real.rpow_pos_of_pos unitBallVol3_pos _, ?_⟩
  intro R s t v θ hR hs hst ht hv hθ
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ θ x - thetaMean R θ
  have hψ : Continuous ψ := hθ.sub continuous_const
  have hts : 0 < 1 / (t - s) := one_div_pos.2 (sub_pos.2 hst)
  have hint : ∫ x in annulusSet s t, ‖v x‖ * |ψ x| ≤
      lpNorm v 2 (volume.restrict (annulusSet R t)) *
        lpNorm ψ 2 (volume.restrict (annulusSet R t)) := by
    simpa [Real.norm_eq_abs] using integral_annulusSet_st_le_lpNorm2 hv hψ hR hs
  have hv2 := lpNorm_two_le_lpNorm_rpow_annulusSet_rt hv hq₁ hR (by linarith) ht
  have hψ2 := lpNorm_two_le_lpNorm_rpow_annulusSet_rt hψ hr₁ hR (by linarith) ht
  have hU_mono : lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) ≤
      lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) :=
    lpNorm_annulusSet_mono_of_subset hv le_rfl ht _
  have hV_mono : lpNorm ψ (ENNReal.ofReal r) (volume.restrict (annulusSet R t)) ≤
      lpNorm ψ (ENNReal.ofReal r) (volume.restrict (annulusSet R (2 * R))) :=
    lpNorm_annulusSet_mono_of_subset hψ le_rfl ht _
  have hC_split : unitBallVol3 ^ (1 / 2 - 1 / q) * unitBallVol3 ^ (1 / 2 - 1 / r) = C := by
    dsimp [C]; rw [← Real.rpow_add unitBallVol3_pos]; congr 1; ring
  have hR_split : R ^ (3 * (1 / 2 - 1 / q)) * R ^ (3 * (1 / 2 - 1 / r)) =
      R ^ (3 * (1 - 1 / q - 1 / r)) := by
    rw [← Real.rpow_add hR]; congr 1; ring
  rw [termJ5_def]
  calc
    (1 / (t - s)) * ∫ x in annulusSet s t, ‖v x‖ * |ψ x|
        ≤ (1 / (t - s)) * (lpNorm v 2 (volume.restrict (annulusSet R t)) *
            lpNorm ψ 2 (volume.restrict (annulusSet R t))) :=
          mul_le_mul_of_nonneg_left hint hts.le
    _ ≤ (1 / (t - s)) *
          ((unitBallVol3 ^ (1 / 2 - 1 / q) * R ^ (3 * (1 / 2 - 1 / q)) *
              lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R t))) *
            (unitBallVol3 ^ (1 / 2 - 1 / r) * R ^ (3 * (1 / 2 - 1 / r)) *
              lpNorm ψ (ENNReal.ofReal r) (volume.restrict (annulusSet R t)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hv2 hψ2 lpNorm_nonneg
              (mul_nonneg (mul_nonneg (Real.rpow_nonneg unitBallVol3_pos.le _)
                (Real.rpow_nonneg hR.le _)) lpNorm_nonneg))
            hts.le
    _ ≤ (1 / (t - s)) *
          ((unitBallVol3 ^ (1 / 2 - 1 / q) * R ^ (3 * (1 / 2 - 1 / q)) *
              lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R)))) *
            (unitBallVol3 ^ (1 / 2 - 1 / r) * R ^ (3 * (1 / 2 - 1 / r)) *
              lpNorm ψ (ENNReal.ofReal r) (volume.restrict (annulusSet R (2 * R))))) := by
          refine mul_le_mul_of_nonneg_left ?_ hts.le
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hU_mono
              (mul_nonneg (Real.rpow_nonneg unitBallVol3_pos.le _) (Real.rpow_nonneg hR.le _)))
            (mul_le_mul_of_nonneg_left hV_mono
              (mul_nonneg (Real.rpow_nonneg unitBallVol3_pos.le _) (Real.rpow_nonneg hR.le _)))
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg unitBallVol3_pos.le _)
              (Real.rpow_nonneg hR.le _)) lpNorm_nonneg)
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg unitBallVol3_pos.le _)
              (Real.rpow_nonneg hR.le _)) lpNorm_nonneg)
    _ = (C / (t - s)) * R ^ (3 * (1 - 1 / q - 1 / r)) *
          lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) *
          lpNorm ψ (ENNReal.ofReal r) (volume.restrict (annulusSet R (2 * R))) := by
          rw [← hC_split, ← hR_split]; ring

end Papers.arxiv_2504_17285
