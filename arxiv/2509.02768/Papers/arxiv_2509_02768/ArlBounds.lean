module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Ruizhi Zhang, "Sequential Change
   Detection With Differential Privacy", arXiv:2509.02768, https://arxiv.org/abs/2509.02768,
   DOI: https://doi.org/10.1109/tit.2025.3644744. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02768.AppendixLemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Average Run Length Lower Bounds and Threshold Calibration (`arXiv:2509.02768`)

Pre-change average run length (ARL) lower bounds and threshold calibration for DP-CUSUM,
warm-start relaxed DP-CUSUM (`n > n₀`), and unbounded-LLR $\delta$-DP-CUSUM in Liyan Xie and
Ruizhi Zhang, *Sequential Change Detection with Differential Privacy*
(`TIT_final.tex`, `arXiv:2509.02768`).

## Main declarations

- **Master warm-start ARL lower bound**: `Papers.arxiv_2509_02768.relaxedDpCusum_arl_ge`.
- **DP-CUSUM and $\delta$-DP-CUSUM ARL lower bounds**:
  `Papers.arxiv_2509_02768.dpCusum_arl_ge`,
  `Papers.arxiv_2509_02768.dpCusum_arl_ge_of_pdf`,
  `Papers.arxiv_2509_02768.deltaDpCusum_arl_ge`,
  `Papers.arxiv_2509_02768.deltaDpCusum_arl_ge_of_pdf`.
- **Threshold calibration and asymptotic scaling**:
  `Papers.arxiv_2509_02768.exists_calibratedThreshold`,
  `Papers.arxiv_2509_02768.calibratedThreshold`,
  `Papers.arxiv_2509_02768.calibratedThreshold_def`,
  `Papers.arxiv_2509_02768.calibratedThreshold_gt_two`,
  `Papers.arxiv_2509_02768.calibratedThreshold_spec`,
  `Papers.arxiv_2509_02768.calibratedThreshold_eq_of_eq`,
  `Papers.arxiv_2509_02768.calibratedThreshold_mono`,
  `Papers.arxiv_2509_02768.tendsto_threshold_div_log_div`,
  `Papers.arxiv_2509_02768.tendsto_calibratedThreshold_div_log_div`,
  `Papers.arxiv_2509_02768.dpCusum_arl_calibrated_ge`,
  `Papers.arxiv_2509_02768.dpCusum_arl_calibrated_ge_of_pdf`,
  `Papers.arxiv_2509_02768.deltaDpCusum_arl_calibrated_ge`,
  `Papers.arxiv_2509_02768.deltaDpCusum_arl_calibrated_ge_of_pdf`.

## Source correspondence

From `TIT_final.tex`:

- `\label{thm:arl}` and `\label{eq:arl}`: `Papers.arxiv_2509_02768.dpCusum_arl_ge`,
  `Papers.arxiv_2509_02768.dpCusum_arl_ge_of_pdf`.
- Remark 1 (warm-start relaxed DP for $n > n_0$):
  `Papers.arxiv_2509_02768.relaxedDpCusum_arl_ge`.
- `\label{thm:arl2}` and `\label{eq:arl2}`: `Papers.arxiv_2509_02768.deltaDpCusum_arl_ge`,
  `Papers.arxiv_2509_02768.deltaDpCusum_arl_ge_of_pdf`.
- `\label{eq:threshold}` and `\label{eq:threshold2}`:
  `Papers.arxiv_2509_02768.exists_calibratedThreshold`,
  `Papers.arxiv_2509_02768.calibratedThreshold`,
  `Papers.arxiv_2509_02768.calibratedThreshold_gt_two`,
  `Papers.arxiv_2509_02768.calibratedThreshold_spec`,
  `Papers.arxiv_2509_02768.tendsto_threshold_div_log_div`,
  `Papers.arxiv_2509_02768.tendsto_calibratedThreshold_div_log_div`,
  `Papers.arxiv_2509_02768.dpCusum_arl_calibrated_ge`,
  `Papers.arxiv_2509_02768.dpCusum_arl_calibrated_ge_of_pdf`,
  `Papers.arxiv_2509_02768.deltaDpCusum_arl_calibrated_ge`,
  `Papers.arxiv_2509_02768.deltaDpCusum_arl_calibrated_ge_of_pdf`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_02768

/-! ### Conditional ARL lower bound given the threshold noise $W = w$ -/

section ConditionalArlLowerBound

variable {E : Type*} [MeasurableSpace E]

private lemma scale_mul_lam_le_one {scale lam : ℝ} (hscale : 0 ≤ scale)
    (hlam_inv : 0 < scale → lam < scale⁻¹) : scale * lam ≤ 1 := by
  rcases hscale.eq_or_lt with rfl | hpos
  · norm_num
  · have hlt := hlam_inv hpos
    rw [inv_eq_one_div, lt_div_iff₀ hpos, mul_comm] at hlt
    exact hlt.le

private lemma one_sub_sq_mul_sq_pos {scale lam : ℝ} (hscale : 0 ≤ scale) (hlam0 : 0 < lam)
    (hlam_inv : 0 < scale → lam < scale⁻¹) : 0 < 1 - scale ^ 2 * lam ^ 2 := by
  rcases hscale.eq_or_lt with rfl | hpos
  · norm_num
  · have hlt := hlam_inv hpos
    rw [inv_eq_one_div, lt_div_iff₀ hpos, mul_comm] at hlt
    nlinarith [mul_nonneg hscale hlam0.le]

private lemma measurable_relaxedDpCusumStat {ℓ : E → ℝ} (hℓ : Measurable ℓ) (n₀ t : ℕ) :
    Measurable (fun p : (ℕ → E) × (ℕ → ℝ) ↦ relaxedDpCusumStat ℓ n₀ t p) := by
  cases t with
  | zero => simp [relaxedDpCusumStat_zero]
  | succ k =>
    have hS : Measurable (fun x : ℕ → E ↦ cusumStat ℓ (k + 1) x) :=
      ((stronglyAdapted_cusumStat hℓ (k + 1)).mono ((dataFiltration E).le (k + 1))).measurable
    have hZ : Measurable (fun z : ℕ → ℝ ↦ if n₀ < k + 1 then z k else 0) := by
      split_ifs <;> [exact measurable_pi_apply k; exact measurable_const]
    simp_rw [show (fun p : (ℕ → E) × (ℕ → ℝ) ↦ relaxedDpCusumStat ℓ n₀ (k + 1) p) =
        fun p ↦ cusumStat ℓ (k + 1) p.1 + if n₀ < k + 1 then p.2 k else 0 from
      funext fun ⟨x, z⟩ ↦ relaxedDpCusumStat_succ ℓ n₀ k x z]
    exact (hS.comp measurable_fst).add (hZ.comp measurable_snd)

private lemma lintegral_exp_mul_dpNoiseMeasure_le {scale lam : ℝ} (hscale : 0 ≤ scale)
    (hlam0 : 0 < lam) (hlam_inv : 0 < scale → lam < scale⁻¹) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (lam * y)) ∂(dpNoiseMeasure scale) ≤
      ENNReal.ofReal (1 / (1 - scale ^ 2 * lam ^ 2)) := by
  rcases hscale.eq_or_lt with rfl | hpos
  · simp
  · have hmem : lam ∈ Set.Ioo (-scale⁻¹) scale⁻¹ :=
      ⟨lt_trans (neg_lt_zero.mpr (inv_pos.mpr hpos)) hlam0, hlam_inv hpos⟩
    have hint : Integrable (fun y : ℝ ↦ Real.exp (lam * y))
        (TauCeti.Probability.laplaceMeasure 0 scale) :=
      (TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff hpos 0 lam).mpr hmem
    have hmgf : ∫ y, Real.exp (lam * y) ∂(TauCeti.Probability.laplaceMeasure 0 scale) =
        1 / (1 - scale ^ 2 * lam ^ 2) := by
      simpa only [zero_mul, Real.exp_zero, mgf, id_eq] using
        TauCeti.Probability.mgf_id_laplaceMeasure 0 hmem
    rw [dpNoiseMeasure_of_pos hpos, ← hmgf,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]

private lemma lintegral_exp_mul_relaxedDpCusumNoise_le {scale lam : ℝ} (hscale : 0 ≤ scale)
    (hlam0 : 0 < lam) (hlam_inv : 0 < scale → lam < scale⁻¹) (n₀ k : ℕ) :
    ∫⁻ z : ℕ → ℝ, ENNReal.ofReal (Real.exp (lam * if n₀ < k + 1 then z k else 0))
        ∂(Measure.infinitePi fun _ ↦ dpNoiseMeasure scale) ≤
      ENNReal.ofReal (1 / (1 - scale ^ 2 * lam ^ 2)) := by
  have hden := one_sub_sq_mul_sq_pos hscale hlam0 hlam_inv
  by_cases hn₀ : n₀ < k + 1
  · simp only [ite_eq_left hn₀]
    have hm : Measurable (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (lam * y))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    have h_map : ∫⁻ z : ℕ → ℝ, ENNReal.ofReal (Real.exp (lam * z k))
        ∂(Measure.infinitePi fun _ ↦ dpNoiseMeasure scale) =
        ∫⁻ y, ENNReal.ofReal (Real.exp (lam * y)) ∂(dpNoiseMeasure scale) :=
      (lintegral_map hm (measurable_pi_apply k)).symm.trans
        (by rw [Measure.infinitePi_map_eval (fun _ ↦ dpNoiseMeasure scale) k])
    exact h_map.le.trans (lintegral_exp_mul_dpNoiseMeasure_le hscale hlam0 hlam_inv)
  · simp only [ite_eq_right hn₀, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const,
      measure_univ, one_mul]
    exact ENNReal.one_le_ofReal.mpr ((one_le_div hden).mpr
      (by nlinarith [mul_nonneg (sq_nonneg scale) (sq_nonneg lam)]))

private lemma measure_relaxedDpCusumStat_ge_le {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) (n₀ : ℕ) {b w scale lam : ℝ}
    (hscale : 0 ≤ scale) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hlam_inv : 0 < scale → lam < scale⁻¹) (k : ℕ) :
    ((preChangeStreamLaw μ₀).prod (Measure.infinitePi fun _ ↦ dpNoiseMeasure scale))
        {p : (ℕ → E) × (ℕ → ℝ) | b + w ≤ relaxedDpCusumStat ℓ n₀ (k + 1) p} ≤
      ENNReal.ofReal (Real.exp (-lam * (b + w)) / ((1 - lam) * (1 - scale ^ 2 * lam ^ 2))) := by
  let P₀ := preChangeStreamLaw μ₀
  let Zlaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ dpNoiseMeasure scale
  let f₁ : (ℕ → E) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (lam * cusumStat ℓ (k + 1) x))
  let f₂ : (ℕ → ℝ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (lam * if n₀ < k + 1 then z k else 0))
  have hf₁_meas : Measurable f₁ := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      ((stronglyAdapted_cusumStat hℓ (k + 1)).mono ((dataFiltration E).le (k + 1))).measurable))
  have hf₂_meas : Measurable f₂ :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul (by
      by_cases hn₀ : n₀ < k + 1
      · simp only [ite_eq_left hn₀]; exact measurable_pi_apply k
      · simp only [ite_eq_right hn₀]; exact measurable_const)))
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam * (b + w)))
  have hsub : {p : (ℕ → E) × (ℕ → ℝ) | b + w ≤ relaxedDpCusumStat ℓ n₀ (k + 1) p} ⊆
      {p : (ℕ → E) × (ℕ → ℝ) | c ≤ f₁ p.1 * f₂ p.2} := fun ⟨x, z⟩ hx ↦ by
    change b + w ≤ relaxedDpCusumStat ℓ n₀ (k + 1) (x, z) at hx
    rw [relaxedDpCusumStat_succ] at hx; change c ≤ f₁ x * f₂ z; dsimp [c, f₁, f₂]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam0.le))
  have hS_int : ∫⁻ x, f₁ x ∂P₀ ≤ ENNReal.ofReal (1 / (1 - lam)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_mul_cusumStat hℓ h_int h_le (k + 1) ⟨hlam0, hlam1⟩)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal
      (integral_exp_mul_cusumStat_le hℓ h_int h_le (k + 1) ⟨hlam0, hlam1⟩)
  have hprod_le : c * (P₀.prod Zlaw) {p | b + w ≤ relaxedDpCusumStat ℓ n₀ (k + 1) p} ≤
      ENNReal.ofReal (1 / ((1 - lam) * (1 - scale ^ 2 * lam ^ 2))) := calc
    c * (P₀.prod Zlaw) {p | b + w ≤ relaxedDpCusumStat ℓ n₀ (k + 1) p}
        ≤ c * (P₀.prod Zlaw) {p | c ≤ f₁ p.1 * f₂ p.2} := by gcongr
      _ ≤ ∫⁻ p, f₁ p.1 * f₂ p.2 ∂(P₀.prod Zlaw) := mul_meas_ge_le_lintegral₀
          (hf₁_meas.comp measurable_fst |>.mul (hf₂_meas.comp measurable_snd)).aemeasurable c
      _ = (∫⁻ x, f₁ x ∂P₀) * (∫⁻ z, f₂ z ∂Zlaw) :=
          lintegral_prod_mul hf₁_meas.aemeasurable hf₂_meas.aemeasurable
      _ ≤ ENNReal.ofReal (1 / (1 - lam)) * ENNReal.ofReal (1 / (1 - scale ^ 2 * lam ^ 2)) :=
          mul_le_mul hS_int
            (lintegral_exp_mul_relaxedDpCusumNoise_le hscale hlam0 hlam_inv n₀ k) zero_le zero_le
      _ = ENNReal.ofReal (1 / ((1 - lam) * (1 - scale ^ 2 * lam ^ 2))) := by
          rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one (sub_pos.mpr hlam1).le),
            one_div_mul_one_div]
  calc (P₀.prod Zlaw) {p | b + w ≤ relaxedDpCusumStat ℓ n₀ (k + 1) p}
      = ENNReal.ofReal (Real.exp (-lam * (b + w))) *
          (c * (P₀.prod Zlaw) {p | b + w ≤ relaxedDpCusumStat ℓ n₀ (k + 1) p}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-lam * (b + w)) / ((1 - lam) * (1 - scale ^ 2 * lam ^ 2))) := by
        rw [← mul_one_div (Real.exp _), ENNReal.ofReal_mul (Real.exp_pos _).le]; gcongr

private lemma inner_arl_ge_of_x {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) (n₀ : ℕ) {b w scale lam x : ℝ}
    (hscale : 0 ≤ scale) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hlam_inv : 0 < scale → lam < scale⁻¹) (hx0 : 0 ≤ x) :
    let u := Real.exp (-lam * (b + w)) / ((1 - lam) * (1 - scale ^ 2 * lam ^ 2))
    ENNReal.ofReal (x * (1 - x * u)) ≤
      ∫⁻ p : (ℕ → E) × (ℕ → ℝ), ENat.toENNReal (relaxedDpCusumStop ℓ n₀ b (p.1, p.2, w))
        ∂((preChangeStreamLaw μ₀).prod (Measure.infinitePi fun _ ↦ dpNoiseMeasure scale)) := by
  intro u
  let Q : Measure ((ℕ → E) × (ℕ → ℝ)) :=
    (preChangeStreamLaw μ₀).prod (Measure.infinitePi fun _ ↦ dpNoiseMeasure scale)
  let N : ℕ := Nat.floor x
  let A : ℕ → Set ((ℕ → E) × (ℕ → ℝ)) := fun n ↦ {p | b + w ≤ relaxedDpCusumStat ℓ n₀ n p}
  let U : Set ((ℕ → E) × (ℕ → ℝ)) := ⋃ n ∈ Finset.Icc 1 N, A n
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion (Finset.Icc 1 N) fun n _ ↦
    measurableSet_le measurable_const (measurable_relaxedDpCusumStat hℓ n₀ n)
  have hqu_nn : 0 ≤ x * u := mul_nonneg hx0 (div_nonneg (Real.exp_pos _).le
    (mul_pos (sub_pos.mpr hlam1) (one_sub_sq_mul_sq_pos hscale hlam0 hlam_inv)).le)
  have hQU_le : Q U ≤ ENNReal.ofReal (x * u) := by
    calc Q U ≤ ∑ n ∈ Finset.Icc 1 N, Q (A n) := measure_biUnion_finset_le (Finset.Icc 1 N) A
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, ENNReal.ofReal u := Finset.sum_le_sum fun n hn ↦ by
          obtain ⟨k, rfl⟩ :=
            Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1)
          exact measure_relaxedDpCusumStat_ge_le hℓ h_int h_le n₀ hscale hlam0 hlam1 hlam_inv k
      _ ≤ ENNReal.ofReal x * ENNReal.ofReal u := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast N]
          gcongr; exact Nat.floor_le hx0
      _ = ENNReal.ofReal (x * u) := (ENNReal.ofReal_mul hx0).symm
  have hQUc_ge : ENNReal.ofReal (1 - x * u) ≤ Q Uᶜ := by
    rw [measure_compl hU_meas (measure_ne_top Q U), measure_univ]
    calc ENNReal.ofReal (1 - x * u) ≤ 1 - ENNReal.ofReal (x * u) := by
          rcases le_or_gt (x * u) 1 with hxu | hxu
          · rw [ENNReal.ofReal_sub _ hqu_nn, ENNReal.ofReal_one]
          · simp [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hxu.le)]
      _ ≤ 1 - Q U := tsub_le_tsub_left hQU_le 1
  have h_on_Uc : ∀ p ∈ Uᶜ, ENNReal.ofReal x ≤
      ENat.toENNReal (relaxedDpCusumStop ℓ n₀ b (p.1, p.2, w)) := fun p hpU ↦ by
    have hlt : (N : WithTop ℕ) < relaxedDpCusumStop ℓ n₀ b (p.1, p.2, w) := not_le.mp fun hle ↦ by
      obtain ⟨k, hk0, hkN, hge⟩ := relaxedDpCusumStop_le_iff.mp hle
      exact hpU (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hk0, hkN⟩) hge)
    cases hstop : relaxedDpCusumStop ℓ n₀ b (p.1, p.2, w) with
    | top =>
      change ENNReal.ofReal x ≤ ENat.toENNReal (⊤ : ℕ∞)
      rw [ENat.toENNReal_top]; exact le_top
    | coe m =>
      rw [hstop] at hlt
      change ENNReal.ofReal x ≤ ENat.toENNReal (m : ℕ∞); rw [ENat.toENNReal_coe]
      exact (ENNReal.ofReal_le_ofReal ((Nat.lt_floor_add_one x).le.trans
        (by exact_mod_cast Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hlt)))).trans_eq
        (ENNReal.ofReal_natCast m)
  calc ENNReal.ofReal (x * (1 - x * u))
      = ENNReal.ofReal x * ENNReal.ofReal (1 - x * u) := ENNReal.ofReal_mul hx0
    _ ≤ ENNReal.ofReal x * Q Uᶜ := by gcongr
    _ = ∫⁻ _ in Uᶜ, ENNReal.ofReal x ∂Q := (setLIntegral_const Uᶜ _).symm
    _ ≤ ∫⁻ p, ENat.toENNReal (relaxedDpCusumStop ℓ n₀ b (p.1, p.2, w)) ∂Q :=
        (setLIntegral_mono' hU_meas.compl h_on_Uc).trans (setLIntegral_le_lintegral _ _)

private lemma inner_arl_ge_of_lam {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) (n₀ : ℕ) {b w scale lam : ℝ}
    (hscale : 0 ≤ scale) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hlam_inv : 0 < scale → lam < scale⁻¹) :
    ENNReal.ofReal (Real.exp (lam * (b + w)) / 4 * (1 - lam) * (1 - scale * lam)) ≤
      ∫⁻ p : (ℕ → E) × (ℕ → ℝ), ENat.toENNReal (relaxedDpCusumStop ℓ n₀ b (p.1, p.2, w))
        ∂((preChangeStreamLaw μ₀).prod (Measure.infinitePi fun _ ↦ dpNoiseMeasure scale)) := by
  let u := Real.exp (-lam * (b + w)) / ((1 - lam) * (1 - scale ^ 2 * lam ^ 2))
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam1
  have h2 := one_sub_sq_mul_sq_pos hscale hlam0 hlam_inv
  have hu_pos : 0 < u := div_pos (Real.exp_pos _) (mul_pos h1 h2)
  have hx_nn : 0 ≤ 1 / (2 * u) := div_nonneg zero_le_one (mul_pos two_pos hu_pos).le
  have h_eq : (1 / (2 * u)) * (1 - (1 / (2 * u)) * u) =
      Real.exp (lam * (b + w)) / 4 * (1 - lam) * (1 - scale ^ 2 * lam ^ 2) := by
    have hu_ne : u ≠ 0 := hu_pos.ne'
    rw [show (1 / (2 * u)) * (1 - (1 / (2 * u)) * u) = 1 / (4 * u) by field_simp; ring]
    dsimp [u]; have h1ne := h1.ne'; have h2ne := h2.ne'
    rw [neg_mul, Real.exp_neg]; field_simp
  have h_sq_le : 1 - scale * lam ≤ 1 - scale ^ 2 * lam ^ 2 := by
    have hsl0 : 0 ≤ scale * lam := mul_nonneg hscale hlam0.le
    nlinarith [mul_le_of_le_one_right hsl0 (scale_mul_lam_le_one hscale hlam_inv)]
  have h_le_real : Real.exp (lam * (b + w)) / 4 * (1 - lam) * (1 - scale * lam) ≤
      (1 / (2 * u)) * (1 - (1 / (2 * u)) * u) := by
    rw [h_eq]
    exact mul_le_mul_of_nonneg_left h_sq_le
      (mul_nonneg (div_nonneg (Real.exp_pos _).le (by norm_num)) h1.le)
  exact (ENNReal.ofReal_le_ofReal h_le_real).trans
    (inner_arl_ge_of_x hℓ h_int h_le n₀ (b := b) (w := w) hscale hlam0 hlam1 hlam_inv hx_nn)

end ConditionalArlLowerBound

/-! ### Master ARL lower bound for warm-start relaxed DP-CUSUM -/

section MasterArlHelpers

variable {E : Type*} [MeasurableSpace E]

private lemma arl_eq_lintegral_dpNoiseMeasure {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (n₀ : ℕ) (b scale : ℝ) :
    arl μ₀ (dpNoiseLaw scale) (fun x ωₙ ↦ relaxedDpCusumStop ℓ n₀ b (x, ωₙ)) =
      ∫⁻ w : ℝ, ∫⁻ p : (ℕ → E) × (ℕ → ℝ),
        ENat.toENNReal (relaxedDpCusumStop ℓ n₀ b (p.1, p.2, w))
          ∂((preChangeStreamLaw μ₀).prod (Measure.infinitePi fun _ ↦ dpNoiseMeasure scale))
        ∂(dpNoiseMeasure scale) := by
  let Zlaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ dpNoiseMeasure scale
  let f : (ℕ → E) × (ℕ → ℝ) × ℝ → ℝ≥0∞ := fun ω ↦ ENat.toENNReal (relaxedDpCusumStop ℓ n₀ b ω)
  have hf_meas : Measurable f :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      (isStoppingTime_relaxedDpCusumStop hℓ n₀ b).measurable'
  have hmp := measurePreserving_prodAssoc (preChangeStreamLaw μ₀) Zlaw (dpNoiseMeasure scale)
  rw [arl_def, dpNoiseLaw_def,
    ← hmp.lintegral_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding f]
  exact lintegral_prod_symm' _ (hf_meas.comp MeasurableEquiv.prodAssoc.measurable)

private lemma arl_ge_of_scale_zero {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) {b : ℝ} (hb : 2 < b) (n₀ : ℕ) :
    ENNReal.ofReal (Real.exp (b - 2) / (4 * (b + 1) ^ 2)) ≤
      arl μ₀ (dpNoiseLaw 0) (fun x ωₙ ↦ relaxedDpCusumStop ℓ n₀ b (x, ωₙ)) := by
  rw [arl_eq_lintegral_dpNoiseMeasure hℓ n₀ b 0, dpNoiseMeasure_of_nonpos le_rfl, lintegral_dirac]
  have hb0 : 0 < b := by linarith
  have h_inner := inner_arl_ge_of_lam hℓ h_int h_le n₀ (b := b) (w := 0) (scale := 0)
    (lam := 1 - 2 / b) le_rfl (sub_pos.mpr ((div_lt_one hb0).mpr hb))
    (by linarith [div_pos two_pos hb0]) (fun h ↦ absurd h (lt_irrefl 0))
  have h_eq : Real.exp ((1 - 2 / b) * (b + 0)) / 4 * (1 - (1 - 2 / b)) * (1 - 0 * (1 - 2 / b)) =
      Real.exp (b - 2) / (2 * b) := by
    rw [show (1 - 2 / b) * (b + 0) = b - 2 by rw [add_zero]; field_simp]; ring
  have h_le_real : Real.exp (b - 2) / (4 * (b + 1) ^ 2) ≤ Real.exp (b - 2) / (2 * b) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by nlinarith)
  refine (ENNReal.ofReal_le_ofReal h_le_real).trans ?_
  rw [← h_eq]; simpa only [dpNoiseMeasure_of_nonpos le_rfl] using h_inner

private lemma arl_ge_of_one_le_scale {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) {b scale : ℝ} (hscale : 1 ≤ scale) (hb : 2 < b)
    (n₀ : ℕ) :
    ENNReal.ofReal (Real.exp (scale⁻¹ * b - 2) / (4 * (b + 1) ^ 2)) ≤
      arl μ₀ (dpNoiseLaw scale) (fun x ωₙ ↦ relaxedDpCusumStop ℓ n₀ b (x, ωₙ)) := by
  have hs_pos : 0 < scale := zero_lt_one.trans_le hscale
  let φ : ℝ → ℝ := fun w ↦ Real.exp (scale⁻¹ * b + scale⁻¹ * w - 2) * scale ^ 2 / (b + w) ^ 2
  have h_pointwise : ∀ w ∈ Set.Ioi (2 * scale), ENNReal.ofReal (φ w) ≤
      ∫⁻ p : (ℕ → E) × (ℕ → ℝ), ENat.toENNReal (relaxedDpCusumStop ℓ n₀ b (p.1, p.2, w))
        ∂((preChangeStreamLaw μ₀).prod (Measure.infinitePi fun _ ↦ dpNoiseMeasure scale)) := by
    intro w hw
    have hbw_gt : 2 * scale < b + w := by linarith [Set.mem_Ioi.mp hw]
    have hbw_pos : 0 < b + w := by linarith
    let lam : ℝ := scale⁻¹ - 2 / (b + w)
    have hlam_inv : lam < scale⁻¹ := sub_lt_self _ (div_pos two_pos hbw_pos)
    have hlam1 : lam < 1 := hlam_inv.trans_le (inv_le_one_of_one_le₀ hscale)
    have hlam0 : 0 < lam := sub_pos.mpr ((div_lt_iff₀ hbw_pos).mpr (by
      rw [inv_eq_one_div, one_div_mul_eq_div, lt_div_iff₀ hs_pos]; linarith))
    have h_sl : 1 - scale * lam ≤ 1 - lam := by
      have : lam ≤ scale * lam := le_mul_of_one_le_left hlam0.le hscale; linarith
    have h_exp : lam * (b + w) = scale⁻¹ * b + scale⁻¹ * w - 2 := by dsimp [lam]; field_simp
    have h_one_sub : 1 - scale * lam = 2 * scale / (b + w) := by dsimp [lam]; field_simp; ring
    have hφ_le : φ w ≤ Real.exp (lam * (b + w)) / 4 * (1 - lam) * (1 - scale * lam) := by
      have h_eq : φ w = Real.exp (lam * (b + w)) / 4 * (1 - scale * lam) * (1 - scale * lam) := by
        dsimp [φ]; rw [h_exp, h_one_sub]; have := hbw_pos.ne'; field_simp; ring
      rw [h_eq]; have hsl_nn : 0 ≤ 1 - scale * lam := by rw [h_one_sub]; positivity
      have hexp_nn : 0 ≤ Real.exp (lam * (b + w)) / 4 := by positivity
      gcongr
    exact (ENNReal.ofReal_le_ofReal hφ_le).trans
      (inner_arl_ge_of_lam hℓ h_int h_le n₀ hs_pos.le hlam0 hlam1 (fun _ ↦ hlam_inv))
  let c : ℝ := Real.exp (scale⁻¹ * b - 2) * (scale / 2)
  have hint0 := integrableOn_add_rpow_Ioi_of_lt (a := -2) (c := 2 * scale) (m := b)
    (by norm_num) (by linarith)
  have hval_rpow : ∫ w in Set.Ioi (2 * scale), (w + b) ^ (-2 : ℝ) = (2 * scale + b)⁻¹ := by
    have hd : ∀ w ∈ Set.Ici (2 * scale),
        HasDerivAt (fun t : ℝ ↦ -((t + b)⁻¹)) ((w + b) ^ (-2 : ℝ)) w := fun w hw ↦ by
      have hpos : 0 < w + b := by linarith [Set.mem_Ici.mp hw]
      have hd0 := (((hasDerivAt_id w).add_const b).inv hpos.ne').neg
      change HasDerivAt (fun t : ℝ ↦ -((t + b)⁻¹)) _ w at hd0
      convert hd0 using 1; dsimp only [id_eq]
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]
      field_simp
    have h_ftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint0
      (by simpa using (tendsto_atTop_add_const_right _ b tendsto_id).inv_tendsto_atTop.neg)
    simpa only [zero_sub, neg_neg] using h_ftc
  have h_congr : (fun w : ℝ ↦ TauCeti.Probability.laplacePDF 0 scale w * ENNReal.ofReal (φ w)) =ᵐ[
      volume.restrict (Set.Ioi (2 * scale))]
      fun w : ℝ ↦ ENNReal.ofReal (c * (w + b) ^ (-2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw_pos : 0 < w := by linarith [Set.mem_Ioi.mp hw]
    have hwb_pos : 0 < w + b := by linarith
    rw [TauCeti.Probability.laplacePDF_eq_ofReal,
      ← ENNReal.ofReal_mul (TauCeti.Probability.laplacePDFReal_nonneg 0 scale w),
      TauCeti.Probability.laplacePDFReal_of_pos hs_pos]
    congr 1; dsimp [φ, c]
    rw [sub_zero, abs_of_pos hw_pos, show (-2 : ℝ) = -(2 : ℕ) by norm_num,
      Real.rpow_neg hwb_pos.le, Real.rpow_natCast]
    have h_exp : Real.exp (-w / scale) * Real.exp (scale⁻¹ * b + scale⁻¹ * w - 2) =
        Real.exp (scale⁻¹ * b - 2) := by rw [← Real.exp_add]; congr 1; field_simp; ring
    have hs_ne : scale ≠ 0 := hs_pos.ne'
    calc (2 * scale)⁻¹ * Real.exp (-w / scale) *
          (Real.exp (scale⁻¹ * b + scale⁻¹ * w - 2) * scale ^ 2 / (b + w) ^ 2)
        = ((2 * scale)⁻¹ * scale ^ 2) * (Real.exp (-w / scale) *
            Real.exp (scale⁻¹ * b + scale⁻¹ * w - 2)) * ((w + b) ^ 2)⁻¹ := by
          rw [add_comm b w, div_eq_mul_inv]; ring
      _ = Real.exp (scale⁻¹ * b - 2) * (scale / 2) * ((w + b) ^ 2)⁻¹ := by rw [h_exp]; field_simp
  have h_final_le : Real.exp (scale⁻¹ * b - 2) / (4 * (b + 1) ^ 2) ≤ c * (2 * scale + b)⁻¹ := by
    dsimp [c]; rw [mul_assoc, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← div_eq_mul_inv, inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h_lin : 2 * scale + b ≤ scale * (b + 2) := by nlinarith
    have h_sq : 2 * (b + 2) ≤ 4 * (b + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h_sq hs_pos.le]
  have hφ_meas : Measurable (fun w : ℝ ↦ ENNReal.ofReal (φ w)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  calc ENNReal.ofReal (Real.exp (scale⁻¹ * b - 2) / (4 * (b + 1) ^ 2))
      ≤ ENNReal.ofReal (∫ w in Set.Ioi (2 * scale), c * (w + b) ^ (-2 : ℝ)) := by
        rw [integral_const_mul, hval_rpow]; exact ENNReal.ofReal_le_ofReal h_final_le
    _ = ∫⁻ w in Set.Ioi (2 * scale), ENNReal.ofReal (c * (w + b) ^ (-2 : ℝ)) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint0.const_mul c)
          ((ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ mul_nonneg (by positivity)
            (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hw]) _))]
    _ = ∫⁻ w in Set.Ioi (2 * scale), ENNReal.ofReal (φ w) ∂(dpNoiseMeasure scale) := by
        rw [lintegral_congr_ae h_congr.symm, dpNoiseMeasure_of_pos hs_pos,
          TauCeti.Probability.laplaceMeasure_eq_withDensity,
          setLIntegral_withDensity_eq_setLIntegral_mul volume
            (TauCeti.Probability.measurable_laplacePDF 0 scale) hφ_meas measurableSet_Ioi]
        rfl
    _ ≤ arl μ₀ (dpNoiseLaw scale) (fun x ωₙ ↦ relaxedDpCusumStop ℓ n₀ b (x, ωₙ)) := by
        rw [arl_eq_lintegral_dpNoiseMeasure hℓ n₀ b scale]
        exact (setLIntegral_mono' measurableSet_Ioi h_pointwise).trans
          (setLIntegral_le_lintegral _ _)

private lemma arl_ge_of_scale_lt_one {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) {b scale : ℝ} (hscale0 : 0 < scale)
    (hscale1 : scale < 1) (hb : 2 < b) (n₀ : ℕ) :
    ENNReal.ofReal (Real.exp (b - 2) / (4 * (b + 1) ^ 2)) ≤
      arl μ₀ (dpNoiseLaw scale) (fun x ωₙ ↦ relaxedDpCusumStop ℓ n₀ b (x, ωₙ)) := by
  have h_pointwise : ∀ w ∈ Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (Real.exp (b - 2) / (b + 1) ^ 2) ≤
        ∫⁻ p : (ℕ → E) × (ℕ → ℝ), ENat.toENNReal (relaxedDpCusumStop ℓ n₀ b (p.1, p.2, w))
          ∂((preChangeStreamLaw μ₀).prod (Measure.infinitePi fun _ ↦ dpNoiseMeasure scale)) := by
    intro w hw
    have hw0 : 0 < w := hw.1
    have hw1 : w ≤ 1 := hw.2
    have hbw_pos : 0 < b + w := by linarith
    let lam : ℝ := 1 - 2 / (b + w)
    have hlam1 : lam < 1 := sub_lt_self _ (div_pos two_pos hbw_pos)
    have hlam0 : 0 < lam := sub_pos.mpr ((div_lt_one hbw_pos).mpr (by linarith))
    have h_inner := inner_arl_ge_of_lam hℓ h_int h_le n₀ (b := b) (w := w) (scale := scale)
      hscale0.le hlam0 hlam1 (fun _ ↦ hlam1.trans ((one_lt_inv₀ hscale0).mpr hscale1))
    have h_exp : lam * (b + w) = b + w - 2 := by dsimp [lam]; field_simp
    have h_one_sub : 1 - lam = 2 / (b + w) := by dsimp [lam]; ring
    have h_sl : 1 - lam ≤ 1 - scale * lam := by
      have : scale * lam ≤ lam := mul_le_of_le_one_left hlam0.le hscale1.le; linarith
    have h_const_le : Real.exp (b - 2) / (b + 1) ^ 2 ≤
        Real.exp (lam * (b + w)) / 4 * (1 - lam) * (1 - scale * lam) := by
      have h1 : Real.exp (b - 2) / (b + 1) ^ 2 ≤ Real.exp (b + w - 2) / (b + w) ^ 2 :=
        div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) (by positivity)
          (by nlinarith)
      have h2 : Real.exp (b + w - 2) / (b + w) ^ 2 =
          Real.exp (lam * (b + w)) / 4 * (1 - lam) * (1 - lam) := by
        rw [h_exp, h_one_sub]; have := hbw_pos.ne'; field_simp; ring
      have hnn : 0 ≤ Real.exp (lam * (b + w)) / 4 * (1 - lam) := by rw [h_one_sub]; positivity
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h_sl hnn)
    exact (ENNReal.ofReal_le_ofReal h_const_le).trans h_inner
  have hp_prob := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hscale0 0
  have hIoc_eq : Set.Ioc (0 : ℝ) 1 = Set.Ioi 0 \ Set.Ioi 1 := by
    ext x; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Ioi, not_lt]
  have h_meas_ge :
      (1 / 4 : ℝ) ≤ (TauCeti.Probability.laplaceMeasure 0 scale).real (Set.Ioc 0 1) := by
    let μL := TauCeti.Probability.laplaceMeasure 0 scale
    have hdiff : μL (Set.Ioc 0 1) = μL (Set.Ioi 0) - μL (Set.Ioi 1) := by
      rw [hIoc_eq]
      exact measure_sdiff (Set.Ioi_subset_Ioi zero_le_one) measurableSet_Ioi.nullMeasurableSet
        (measure_ne_top μL _)
    have h_eq : μL.real (Set.Ioc 0 1) = (1 - Real.exp (-scale⁻¹)) / 2 := by
      rw [measureReal_def, hdiff, ENNReal.toReal_sub_of_le
          (measure_mono (Set.Ioi_subset_Ioi zero_le_one)) (measure_ne_top μL _),
        ← measureReal_def, ← measureReal_def,
        TauCeti.Probability.measureReal_Ioi_laplaceMeasure hscale0 le_rfl,
        TauCeti.Probability.measureReal_Ioi_laplaceMeasure hscale0 zero_le_one]
      simp only [sub_zero, zero_div, neg_div, one_div]; rw [neg_zero, Real.exp_zero]; ring
    rw [h_eq]
    have h_exp_lt : Real.exp (-scale⁻¹) < 1 / 2 :=
      (Real.exp_lt_exp.mpr (neg_lt_neg ((one_lt_inv₀ hscale0).mpr hscale1))).trans
        Real.exp_neg_one_lt_half
    linarith
  have h_enn_ge : ENNReal.ofReal (1 / 4) ≤ (dpNoiseMeasure scale) (Set.Ioc 0 1) := by
    rw [dpNoiseMeasure_of_pos hscale0]
    exact (ENNReal.ofReal_le_ofReal h_meas_ge).trans_eq
      (by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)])
  calc ENNReal.ofReal (Real.exp (b - 2) / (4 * (b + 1) ^ 2))
      = ENNReal.ofReal (Real.exp (b - 2) / (b + 1) ^ 2) * ENNReal.ofReal (1 / 4) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
    _ ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (b - 2) / (b + 1) ^ 2)
          ∂(dpNoiseMeasure scale) := by
        rw [setLIntegral_const]; gcongr
    _ ≤ arl μ₀ (dpNoiseLaw scale) (fun x ωₙ ↦ relaxedDpCusumStop ℓ n₀ b (x, ωₙ)) := by
        rw [arl_eq_lintegral_dpNoiseMeasure hℓ n₀ b scale]
        exact (setLIntegral_mono' measurableSet_Ioc h_pointwise).trans
          (setLIntegral_le_lintegral _ _)

end MasterArlHelpers

/-- Master pre-change ARL lower bound for warm-start relaxed DP-CUSUM (`n > n₀`, Remark 1, and
`\label{thm:arl}` when `n₀ = 0`): for any `ε > 0`, `0 ≤ Δ`, `2 < b`, and warm-up horizon `n₀`,
`arl μ₀ (dpNoiseLaw (2 * Δ / ε)) (relaxedDpCusumStop ℓ n₀ b) ≥
ENNReal.ofReal (exp (privacyFactor ε Δ * b - 2) / (4 * (b + 1) ^ 2))`. -/
theorem relaxedDpCusum_arl_ge {E : Type*} [MeasurableSpace E] {μ₀ : Measure E}
    [IsProbabilityMeasure μ₀] {ℓ : E → ℝ} (hℓ : Measurable ℓ)
    (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) {ε Δ b : ℝ} (hε : 0 < ε) (hΔ : 0 ≤ Δ)
    (hb : 2 < b) (n₀ : ℕ) :
    ENNReal.ofReal (Real.exp (privacyFactor ε Δ * b - 2) / (4 * (b + 1) ^ 2)) ≤
      arl μ₀ (dpNoiseLaw (2 * Δ / ε)) (fun x ωₙ ↦ relaxedDpCusumStop ℓ n₀ b (x, ωₙ)) := by
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · simpa [privacyFactor_of_nonpos ε le_rfl] using arl_ge_of_scale_zero hℓ h_int h_le hb n₀
  · let scale : ℝ := 2 * Δ / ε
    have hscale_pos : 0 < scale := div_pos (mul_pos two_pos hΔ_pos) hε
    by_cases hle : ε ≤ 2 * Δ
    · have hfac : privacyFactor ε Δ = scale⁻¹ := by
        rw [privacyFactor_of_pos ε hΔ_pos,
          min_eq_left ((div_le_one (mul_pos two_pos hΔ_pos)).mpr hle)]
        dsimp [scale]; rw [inv_div]
      rw [hfac]
      exact arl_ge_of_one_le_scale hℓ h_int h_le ((one_le_div hε).mpr hle) hb n₀
    · push Not at hle
      have hfac : privacyFactor ε Δ = 1 := by
        rw [privacyFactor_of_pos ε hΔ_pos,
          min_eq_right ((one_le_div (mul_pos two_pos hΔ_pos)).mpr hle.le)]
      rw [hfac, one_mul]
      exact arl_ge_of_scale_lt_one hℓ h_int h_le hscale_pos ((div_lt_one hε).mpr hle) hb n₀

/-! ### DP-CUSUM and $\delta$-DP-CUSUM ARL lower bounds -/

section TheoremAndCorollary

variable {E : Type*} [MeasurableSpace E]

/-- Pre-change ARL lower bound for DP-CUSUM: for `ε > 0`
and `b > 2`, with $\Delta = \mathrm{llrSensitivity}\,\ell$,
`arl μ₀ (dpNoiseLaw (2 * Δ / ε)) (dpCusumStop ℓ b) ≥
ENNReal.ofReal (exp (privacyFactor ε Δ * b - 2) / (4 * (b + 1) ^ 2))`
(for `ℓ` with unbounded sensitivity, `llrSensitivity ℓ = 0`, matching classical CUSUM). -/
theorem dpCusum_arl_ge {μ₀ : Measure E} [IsProbabilityMeasure μ₀] {ℓ : E → ℝ}
    (hℓ : Measurable ℓ) (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) {ε b : ℝ} (hε : 0 < ε) (hb : 2 < b) :
    ENNReal.ofReal (Real.exp (privacyFactor ε (llrSensitivity ℓ) * b - 2) / (4 * (b + 1) ^ 2)) ≤
      arl μ₀ (dpNoiseLaw (2 * llrSensitivity ℓ / ε)) (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) := by
  simpa only [dpCusumStop_def] using
    relaxedDpCusum_arl_ge hℓ h_int h_le hε (llrSensitivity_nonneg ℓ) hb 0

/-- PDF specialization of the pre-change ARL lower bound for DP-CUSUM under nonnegative
probability densities `f₀, f₁` sharing their zero-set. -/
theorem dpCusum_arl_ge_of_pdf (ν : Measure E) {f₀ f₁ ℓ : E → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hsupp : ∀ x, f₀ x = 0 ↔ f₁ x = 0) (hf₀_int : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂ν = 1)
    (hf₁_int : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂ν = 1) (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x))
    {ε b : ℝ} (hε : 0 < ε) (hb : 2 < b) :
    ENNReal.ofReal (Real.exp (privacyFactor ε (llrSensitivity ℓ) * b - 2) / (4 * (b + 1) ^ 2)) ≤
      arl (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
        (dpNoiseLaw (2 * llrSensitivity ℓ / ε)) (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) := by
  have hprob := isProbabilityMeasure_withDensity_ofReal ν hf₀_int
  exact dpCusum_arl_ge (measurable_llr_of_pdf hf₀ hf₁ hℓ)
    (integrable_exp_llr_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ)
    (integral_exp_llr_eq_one_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ).le hε hb

/-- Pre-change ARL lower bound for $\delta$-DP-CUSUM:
for `ε > 0` and `b > 2`, with $A_\delta = \mathrm{tailQuantileLevel}\,\mu_0\,\mu_1\,\ell\,\delta$,
`arl μ₀ (dpNoiseLaw (2 * A_δ / ε)) (dpCusumStop ℓ b) ≥
ENNReal.ofReal (exp (privacyFactor ε A_δ * b - 2) / (4 * (b + 1) ^ 2))`. -/
theorem deltaDpCusum_arl_ge {μ₀ : Measure E} [IsProbabilityMeasure μ₀] (μ₁ : Measure E)
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) {ε δ b : ℝ} (hε : 0 < ε) (hb : 2 < b) :
    ENNReal.ofReal
        (Real.exp (privacyFactor ε (tailQuantileLevel μ₀ μ₁ ℓ δ) * b - 2) / (4 * (b + 1) ^ 2)) ≤
      arl μ₀ (dpNoiseLaw (2 * tailQuantileLevel μ₀ μ₁ ℓ δ / ε))
        (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) := by
  simpa only [dpCusumStop_def] using
    relaxedDpCusum_arl_ge hℓ h_int h_le hε (tailQuantileLevel_nonneg μ₀ μ₁ ℓ δ) hb 0

/-- PDF specialization of the pre-change ARL lower bound for $\delta$-DP-CUSUM under nonnegative
probability densities `f₀, f₁` sharing their zero-set. -/
theorem deltaDpCusum_arl_ge_of_pdf (ν : Measure E) {f₀ f₁ ℓ : E → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hsupp : ∀ x, f₀ x = 0 ↔ f₁ x = 0) (hf₀_int : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂ν = 1)
    (hf₁_int : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂ν = 1) (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x))
    {ε δ b : ℝ} (hε : 0 < ε) (hb : 2 < b) :
    ENNReal.ofReal
        (Real.exp (privacyFactor ε (tailQuantileLevel
          (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
          (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) ℓ δ) * b - 2) / (4 * (b + 1) ^ 2)) ≤
      arl (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
        (dpNoiseLaw (2 * tailQuantileLevel
          (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
          (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) ℓ δ / ε))
        (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) := by
  have hprob := isProbabilityMeasure_withDensity_ofReal ν hf₀_int
  exact deltaDpCusum_arl_ge (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
    (measurable_llr_of_pdf hf₀ hf₁ hℓ)
    (integrable_exp_llr_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ)
    (integral_exp_llr_eq_one_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ).le hε hb

end TheoremAndCorollary

/-! ### Threshold calibration and asymptotic scaling -/

section ThresholdCalibration

private noncomputable def arlLowerFn (h b : ℝ) : ℝ :=
  Real.exp (h * b - 2) / (4 * (b + 1) ^ 2)

private lemma arlLowerFn_strictMonoOn {h : ℝ} (hh : 0 < h) :
    StrictMonoOn (arlLowerFn h) (Set.Ioi (2 / h - 1)) := by
  have hd : ∀ b, 2 / h - 1 < b →
      HasDerivAt (arlLowerFn h) (arlLowerFn h b * (h - 2 / (b + 1))) b := fun b hb ↦ by
    have hb1 : 0 < b + 1 := by linarith [div_pos two_pos hh]
    have hdiv := ((hasDerivAt_id b).const_mul h |>.sub_const 2).exp.div
      ((((hasDerivAt_id b).add_const 1).pow 2).const_mul 4)
      (by simp only [Pi.pow_apply, id_eq]; positivity)
    change HasDerivAt (arlLowerFn h) _ b at hdiv
    convert hdiv using 1; dsimp [arlLowerFn]; have hne : b + 1 ≠ 0 := hb1.ne'; field_simp
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun b hb ↦ (hd b (Set.mem_Ioi.mp hb)).continuousAt.continuousWithinAt) fun b hb ↦ ?_
  have hb' : 2 / h - 1 < b := by simpa [interior_Ioi] using hb
  rw [(hd b hb').deriv]
  have hb1 : 0 < b + 1 := by linarith [div_pos two_pos hh]
  have hpos : 0 < h - 2 / (b + 1) := sub_pos.mpr ((div_lt_iff₀ hb1).mpr (by
    have := (div_lt_iff₀ hh).mp (by linarith : 2 / h < b + 1); linarith))
  exact mul_pos (div_pos (Real.exp_pos _) (by positivity)) hpos

private lemma mem_Ioi_of_arlLowerFn_gt_one {h b : ℝ} (hh : 0 < h) (hb : 2 < b)
    (hgt : 1 < Real.exp (h * b - 2) / (4 * (b + 1) ^ 2)) : b ∈ Set.Ioi (2 / h - 1) := by
  refine Set.mem_Ioi.mpr (by_contra fun hle ↦ ?_); push Not at hle
  have hexp : h * b - 2 ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hle hh.le
    have h_eq : h * (2 / h - 1) = 2 - h := by field_simp [hh.ne']
    linarith
  have hle1 : Real.exp (h * b - 2) / (4 * (b + 1) ^ 2) ≤ 1 / 36 :=
    div_le_div₀ zero_le_one (Real.exp_le_one_iff.mpr hexp) (by norm_num) (by nlinarith)
  linarith

/-- Existence of a calibrated threshold `b > 2` solving `exp (h * b - 2) / (4 * (b + 1) ^ 2) = γ`
for `h ∈ (0, 1]` and `γ > 1`. -/
theorem exists_calibratedThreshold {h γ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hγ : 1 < γ) :
    ∃ b : ℝ, 2 < b ∧ Real.exp (h * b - 2) / (4 * (b + 1) ^ 2) = γ := by
  have hcont : ContinuousOn (arlLowerFn h) (Set.Ici 2) := fun b hb ↦ by
    have hb1 : b + 1 ≠ 0 := by linarith [Set.mem_Ici.mp hb]
    exact ((Continuous.continuousAt (by fun_prop)).div
      (Continuous.continuousAt (by fun_prop)) (by positivity)).continuousWithinAt
  have htend : Tendsto (arlLowerFn h) atTop atTop := by
    have h_eq : arlLowerFn h = fun b ↦
        (Real.exp (-(h + 2)) / 4) * (Real.exp (h * (b + 1)) / (b + 1) ^ (2 : ℝ)) := by
      ext b; dsimp [arlLowerFn]
      rw [Real.rpow_two, show h * b - 2 = -(h + 2) + h * (b + 1) by ring, Real.exp_add]; field_simp
    rw [h_eq]
    exact ((tendsto_exp_mul_div_rpow_atTop 2 h hh).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_id)).const_mul_atTop (by positivity)
  have hat2 : arlLowerFn h 2 < γ := by
    have hle : arlLowerFn h 2 ≤ 1 / 36 := by
      dsimp [arlLowerFn]
      have hexp : Real.exp (h * 2 - 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    linarith
  obtain ⟨b, hb_mem, hbeq⟩ := isPreconnected_Ici.intermediate_value_Ici
    (Set.mem_Ici.mpr le_rfl) (Filter.le_principal_iff.mpr (eventually_ge_atTop 2))
    hcont htend (Set.mem_Ici.mpr hat2.le)
  exact ⟨b, lt_of_le_of_ne (Set.mem_Ici.mp hb_mem) (by rintro rfl; exact hat2.ne hbeq), hbeq⟩

/-- Calibrated threshold $b_\gamma > 2$ solving $\exp(h b - 2) / (4 (b + 1)^2) = \gamma$ for
$h \in (0, 1]$ and $\gamma > 1$ (defaulting to `3` outside that domain). -/
noncomputable def calibratedThreshold (h γ : ℝ) : ℝ :=
  if hh : 0 < h ∧ h ≤ 1 ∧ 1 < γ then
    Classical.choose (exists_calibratedThreshold hh.1 hh.2.1 hh.2.2)
  else 3

lemma calibratedThreshold_def (h γ : ℝ) :
    calibratedThreshold h γ = if hh : 0 < h ∧ h ≤ 1 ∧ 1 < γ then
      Classical.choose (exists_calibratedThreshold hh.1 hh.2.1 hh.2.2) else 3 := rfl

lemma calibratedThreshold_gt_two {h γ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hγ : 1 < γ) :
    2 < calibratedThreshold h γ := by
  rw [calibratedThreshold_def, dite_eq_left ⟨hh, hh1, hγ⟩]
  exact (Classical.choose_spec (exists_calibratedThreshold hh hh1 hγ)).1

lemma calibratedThreshold_spec {h γ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hγ : 1 < γ) :
    Real.exp (h * calibratedThreshold h γ - 2) / (4 * (calibratedThreshold h γ + 1) ^ 2) = γ := by
  rw [calibratedThreshold_def, dite_eq_left ⟨hh, hh1, hγ⟩]
  exact (Classical.choose_spec (exists_calibratedThreshold hh hh1 hγ)).2

/-- Any solution `b > 2` to `exp (h * b - 2) / (4 * (b + 1) ^ 2) = γ` for `h ∈ (0, 1]` and `γ > 1`
equals `calibratedThreshold h γ`. -/
lemma calibratedThreshold_eq_of_eq {h γ b : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hγ : 1 < γ)
    (hb : 2 < b) (hbeq : Real.exp (h * b - 2) / (4 * (b + 1) ^ 2) = γ) :
    b = calibratedThreshold h γ :=
  (arlLowerFn_strictMonoOn hh).injOn
    (mem_Ioi_of_arlLowerFn_gt_one hh hb (hbeq ▸ hγ))
    (mem_Ioi_of_arlLowerFn_gt_one hh (calibratedThreshold_gt_two hh hh1 hγ)
      ((calibratedThreshold_spec hh hh1 hγ).symm ▸ hγ))
    (hbeq.trans (calibratedThreshold_spec hh hh1 hγ).symm)

/-- Monotonicity of `calibratedThreshold h γ` in the target ARL `γ > 1`. -/
lemma calibratedThreshold_mono {h γ₁ γ₂ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hγ₁ : 1 < γ₁)
    (hγ : γ₁ ≤ γ₂) : calibratedThreshold h γ₁ ≤ calibratedThreshold h γ₂ := by
  have hγ₂ : 1 < γ₂ := hγ₁.trans_le hγ
  refine (arlLowerFn_strictMonoOn hh).le_iff_le
    (mem_Ioi_of_arlLowerFn_gt_one hh (calibratedThreshold_gt_two hh hh1 hγ₁)
      ((calibratedThreshold_spec hh hh1 hγ₁).symm ▸ hγ₁))
    (mem_Ioi_of_arlLowerFn_gt_one hh (calibratedThreshold_gt_two hh hh1 hγ₂)
      ((calibratedThreshold_spec hh hh1 hγ₂).symm ▸ hγ₂)) |>.mp ?_
  simpa only [arlLowerFn, calibratedThreshold_spec hh hh1 hγ₁, calibratedThreshold_spec hh hh1 hγ₂]

/-- Asymptotic scaling: any family `b γ` that
eventually satisfies `2 < b γ` and `exp (h * b γ - 2) / (4 * (b γ + 1) ^ 2) = γ` obeys
`b γ / (Real.log γ / h) → 1` as `γ → ∞`. -/
theorem tendsto_threshold_div_log_div {h : ℝ} (hh : 0 < h) {b : ℝ → ℝ}
    (hb : ∀ᶠ γ in atTop, 2 < b γ ∧ Real.exp (h * b γ - 2) / (4 * (b γ + 1) ^ 2) = γ) :
    Tendsto (fun γ ↦ b γ / (Real.log γ / h)) atTop (𝓝 1) := by
  have hb_atTop : Tendsto b atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((Real.tendsto_log_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).atTop_div_const hh)
    filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with γ ⟨hb2, hbeq⟩ hγ
    have h_exp_ge : γ ≤ Real.exp (h * b γ - 2) := by
      have hden : 1 ≤ 4 * (b γ + 1) ^ 2 := by nlinarith
      exact hbeq.symm.trans_le ((div_le_div_of_nonneg_left (Real.exp_pos _).le
        zero_lt_one hden).trans_eq (div_one _))
    exact (div_le_iff₀ hh).mpr (by linarith [(by
      simpa only [Real.log_exp] using
        Real.log_le_log (zero_lt_one.trans hγ) h_exp_ge : Real.log γ ≤ h * b γ - 2)])
  have h_log_div_b : Tendsto (fun γ ↦ Real.log (b γ + 1) / b γ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun γ ↦ Real.log (b γ + 1) / (b γ + 1)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (hb_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have h2 : Tendsto (fun γ ↦ (b γ + 1) / b γ) atTop (𝓝 1) := by
      have h_inv : Tendsto (fun γ ↦ 1 + (b γ)⁻¹) atTop (𝓝 ((1 : ℝ) + 0)) :=
        tendsto_const_nhds.add hb_atTop.inv_tendsto_atTop
      rw [add_zero] at h_inv
      exact h_inv.congr' (by filter_upwards [hb_atTop.eventually_gt_atTop 0] with γ hγ
                             field_simp [hγ.ne'])
    have hmul := h1.mul h2; rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hb_atTop.eventually_gt_atTop 0] with γ hγ
    have hne : b γ + 1 ≠ 0 := by linarith
    field_simp [hne, hγ.ne']
  have h_logγ_div_b : Tendsto (fun γ ↦ Real.log γ / b γ) atTop (𝓝 h) := by
    have h_rhs : Tendsto (fun γ ↦ h - (2 + Real.log 4) / b γ - 2 * (Real.log (b γ + 1) / b γ))
        atTop (𝓝 (h - 0 - 2 * 0)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hb_atTop)).sub
        (tendsto_const_nhds.mul h_log_div_b)
    rw [sub_zero, mul_zero, sub_zero] at h_rhs
    refine h_rhs.congr' ?_
    filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with γ ⟨hb2, hbeq⟩ hγ
    have hb0 : 0 < b γ := by linarith
    have hb1 : 0 < b γ + 1 := by linarith
    have hlog := congrArg Real.log ((div_eq_iff (by positivity)).mp hbeq)
    rw [Real.log_exp, Real.log_mul (zero_lt_one.trans hγ).ne' (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    push_cast at hlog; field_simp [hb0.ne']; linarith
  have h_div : Tendsto (fun γ ↦ h / (Real.log γ / b γ)) atTop (𝓝 (h / h)) :=
    tendsto_const_nhds.div h_logγ_div_b hh.ne'
  rw [div_self hh.ne'] at h_div
  refine h_div.congr' ?_
  filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with γ ⟨hb2, _⟩ hγ
  have hb0 : b γ ≠ 0 := by linarith
  have hlog0 : Real.log γ ≠ 0 := (Real.log_pos hγ).ne'
  field_simp [hh.ne', hb0, hlog0]

/-- Asymptotic scaling for `calibratedThreshold`:
for `h ∈ (0, 1]`, `calibratedThreshold h γ / (Real.log γ / h) → 1` as `γ → ∞`. -/
theorem tendsto_calibratedThreshold_div_log_div {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    Tendsto (fun γ ↦ calibratedThreshold h γ / (Real.log γ / h)) atTop (𝓝 1) :=
  tendsto_threshold_div_log_div hh <| by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ
    exact ⟨calibratedThreshold_gt_two hh hh1 hγ, calibratedThreshold_spec hh hh1 hγ⟩

private lemma arl_calibrated_ge_of_nonneg {E : Type*} [MeasurableSpace E] {μ₀ : Measure E}
    [IsProbabilityMeasure μ₀] {ℓ : E → ℝ} (hℓ : Measurable ℓ)
    (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) {ε Δ γ : ℝ} (hε : 0 < ε) (hΔ : 0 ≤ Δ)
    (hγ : 1 < γ) :
    ENNReal.ofReal γ ≤ arl μ₀ (dpNoiseLaw (2 * Δ / ε))
      (fun x ωₙ ↦ dpCusumStop ℓ (calibratedThreshold (privacyFactor ε Δ) γ) (x, ωₙ)) := by
  have hh := privacyFactor_pos hε Δ; have hh1 := privacyFactor_le_one ε Δ
  conv_lhs => rw [← calibratedThreshold_spec hh hh1 hγ]
  simpa only [dpCusumStop_def] using
    relaxedDpCusum_arl_ge hℓ h_int h_le hε hΔ (calibratedThreshold_gt_two hh hh1 hγ) 0

/-- Calibrated DP-CUSUM ARL guarantee: choosing
`b = calibratedThreshold (privacyFactor ε (llrSensitivity ℓ)) γ` for `γ > 1` ensures pre-change
ARL at least `γ`. -/
theorem dpCusum_arl_calibrated_ge {E : Type*} [MeasurableSpace E] {μ₀ : Measure E}
    [IsProbabilityMeasure μ₀] {ℓ : E → ℝ} (hℓ : Measurable ℓ)
    (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) {ε γ : ℝ} (hε : 0 < ε) (hγ : 1 < γ) :
    ENNReal.ofReal γ ≤
      arl μ₀ (dpNoiseLaw (2 * llrSensitivity ℓ / ε))
        (fun x ωₙ ↦ dpCusumStop ℓ (calibratedThreshold (privacyFactor ε (llrSensitivity ℓ)) γ)
          (x, ωₙ)) :=
  arl_calibrated_ge_of_nonneg hℓ h_int h_le hε (llrSensitivity_nonneg ℓ) hγ

/-- PDF specialization of `dpCusum_arl_calibrated_ge`. -/
theorem dpCusum_arl_calibrated_ge_of_pdf {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {f₀ f₁ ℓ : E → ℝ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hsupp : ∀ x, f₀ x = 0 ↔ f₁ x = 0) (hf₀_int : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂ν = 1)
    (hf₁_int : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂ν = 1) (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x))
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 1 < γ) :
    ENNReal.ofReal γ ≤
      arl (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
        (dpNoiseLaw (2 * llrSensitivity ℓ / ε))
        (fun x ωₙ ↦ dpCusumStop ℓ (calibratedThreshold (privacyFactor ε (llrSensitivity ℓ)) γ)
          (x, ωₙ)) := by
  have hprob := isProbabilityMeasure_withDensity_ofReal ν hf₀_int
  exact dpCusum_arl_calibrated_ge (measurable_llr_of_pdf hf₀ hf₁ hℓ)
    (integrable_exp_llr_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ)
    (integral_exp_llr_eq_one_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ).le hε hγ

/-- Calibrated $\delta$-DP-CUSUM ARL guarantee: choosing
`b = calibratedThreshold (privacyFactor ε (tailQuantileLevel μ₀ μ₁ ℓ δ)) γ` for `γ > 1` ensures
pre-change ARL at least `γ`. -/
theorem deltaDpCusum_arl_calibrated_ge {E : Type*} [MeasurableSpace E] {μ₀ : Measure E}
    [IsProbabilityMeasure μ₀] (μ₁ : Measure E) {ℓ : E → ℝ} (hℓ : Measurable ℓ)
    (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) {ε δ γ : ℝ} (hε : 0 < ε) (hγ : 1 < γ) :
    ENNReal.ofReal γ ≤
      arl μ₀ (dpNoiseLaw (2 * tailQuantileLevel μ₀ μ₁ ℓ δ / ε))
        (fun x ωₙ ↦ dpCusumStop ℓ
          (calibratedThreshold (privacyFactor ε (tailQuantileLevel μ₀ μ₁ ℓ δ)) γ) (x, ωₙ)) :=
  arl_calibrated_ge_of_nonneg hℓ h_int h_le hε (tailQuantileLevel_nonneg μ₀ μ₁ ℓ δ) hγ

/-- PDF specialization of `deltaDpCusum_arl_calibrated_ge`. -/
theorem deltaDpCusum_arl_calibrated_ge_of_pdf {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {f₀ f₁ ℓ : E → ℝ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hsupp : ∀ x, f₀ x = 0 ↔ f₁ x = 0) (hf₀_int : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂ν = 1)
    (hf₁_int : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂ν = 1) (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x))
    {ε δ γ : ℝ} (hε : 0 < ε) (hγ : 1 < γ) :
    ENNReal.ofReal γ ≤
      arl (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
        (dpNoiseLaw (2 * tailQuantileLevel
          (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
          (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) ℓ δ / ε))
        (fun x ωₙ ↦ dpCusumStop ℓ
          (calibratedThreshold
            (privacyFactor ε (tailQuantileLevel
              (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
              (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) ℓ δ)) γ)
          (x, ωₙ)) := by
  have hprob := isProbabilityMeasure_withDensity_ofReal ν hf₀_int
  exact deltaDpCusum_arl_calibrated_ge (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
    (measurable_llr_of_pdf hf₀ hf₁ hℓ)
    (integrable_exp_llr_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ)
    (integral_exp_llr_eq_one_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ).le hε hγ

end ThresholdCalibration

end Papers.arxiv_2509_02768
