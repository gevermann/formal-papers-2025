module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Majka, El-Mahdi El-Mhamdi, "The
   Strong, Weak and Benign Goodhart's law. An independence-free and paradigm-agnostic
   formalisation", arXiv:2505.23445 (v2), https://arxiv.org/abs/2505.23445v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Papers.arxiv_2505_23445.Definitions
public import Papers.arxiv_2505_23445.LightTailConditioning

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Pareto
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Heavy-Tailed Goal and Light-Tailed Discrepancy

Formalizes Section 4.2 (`results.tex:44-125`), Theorem 4.1 (,
`results.tex:50-112`, Figure 1  at `results.tex:79-108`), and Appendix 6.8
(`appendix.tex:867-982`) of Majka and El-Mhamdi (`arXiv:2505.23445v2`).

## Main declarations

* `condExpAboveEReal`, `condExpAboveEReal_def`, `condExpAboveEReal_eq_coe`: extended-real
  conditional expectation in `EReal`, agreeing with `condExpAbove` when integrable.
* `isSlowlyVarying_of_tendsto_div_of_survival`, `rightEndpoint_map_of_heavyTail`,
  `rightEndpoint_map_add_of_heavyTail_lightTail`: slow-variation and `rightEndpoint = ⊤` lemmas.
* `thm_HTLT_no_goodhart_ereal`, `integrableOn_heavyGoal_proxy_gt`, `thm_HTLT_no_goodhart`,
  `thm_HTLT_no_goodhart_of_isSlowlyVarying`: Theorem 4.1 in `EReal` (`γ > 0`) and `ℝ` (`γ < 1`).
* `exists_thm_HTLT_witness`, `not_thm_HTLT_of_s_eq_zero`,
  `not_integrableOn_heavyGoal_of_gamma_gt_one`: joint witness and sharpness counterexamples.

## Formalization notes

* **Positivity `s > 0` (`results.tex:52`, `appendix.tex:869`)**: `\exists s \in \mathbb{R}`
  admits `s = 0`, which holds trivially for any `ξ`; `not_thm_HTLT_of_s_eq_zero` gives
  `condExpAbove P G (G + ξ) m = 2` for `m ≥ 0`. Requiring `s > 0` repairs Theorem 4.1.
* **Finite-mean `0 < γ < 1` vs. `EReal` (`results.tex:52-55`)**: at `γ = 2 > 1`
  (`not_integrableOn_heavyGoal_of_gamma_gt_one`), `G` is non-integrable on `{m < G + ξ}` so
  `condExpAbove = 0`, while `condExpAboveEReal = ⊤` and `thm_HTLT_no_goodhart_ereal` holds for all
  `γ > 0`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology ProbabilityTheory ENNReal NNReal

namespace Papers.arxiv_2505_23445

section ExtendedCondExp

/-- Extended-real conditional expectation of `X` given `m < M` in `EReal`. -/
def condExpAboveEReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X M : Ω → ℝ)
    (m : ℝ) : EReal :=
  ((∫⁻ ω in {ω | m < M ω}, ENNReal.ofReal (X ω) ∂P).toEReal -
    (∫⁻ ω in {ω | m < M ω}, ENNReal.ofReal (-X ω) ∂P).toEReal) /
    (P {ω | m < M ω}).toEReal

/-- Definitional unfolding of `condExpAboveEReal`. -/
theorem condExpAboveEReal_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X M : Ω → ℝ)
    (m : ℝ) :
    condExpAboveEReal P X M m =
      ((∫⁻ ω in {ω | m < M ω}, ENNReal.ofReal (X ω) ∂P).toEReal -
        (∫⁻ ω in {ω | m < M ω}, ENNReal.ofReal (-X ω) ∂P).toEReal) /
        (P {ω | m < M ω}).toEReal := by
  rfl

private lemma ennreal_toEReal_eq_coe_toReal {a : ℝ≥0∞} (ha : a ≠ ∞) :
    a.toEReal = (a.toReal : EReal) := by lift a to ℝ≥0 using ha; rfl

/-- When `P` is finite, `P {m < M} ≠ 0`, and `X` is integrable on `{m < M}`,
`condExpAboveEReal P X M m = (condExpAbove P X M m : EReal)`. -/
theorem condExpAboveEReal_eq_coe {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X M : Ω → ℝ} {m : ℝ}
    (hX : IntegrableOn X {ω | m < M ω} P) (hm : P {ω | m < M ω} ≠ 0) :
    condExpAboveEReal P X M m = (condExpAbove P X M m : EReal) := by
  have h_pos : ∫⁻ ω in {ω | m < M ω}, ENNReal.ofReal (X ω) ∂P < ∞ :=
    (lintegral_mono fun ω ↦ (Real.eNorm_eq_ofReal_abs _).symm ▸
      ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt hX.2
  have h_neg : ∫⁻ ω in {ω | m < M ω}, ENNReal.ofReal (-X ω) ∂P < ∞ :=
    (lintegral_mono fun ω ↦ (eNorm_neg (X ω) ▸ Real.eNorm_eq_ofReal_abs (-X ω)).symm ▸
      ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt hX.2
  have hmul := measureReal_mul_condExpAbove (P := P) X M m
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hX] at hmul
  have hcond : condExpAbove P X M m =
      ((∫⁻ ω in {ω | m < M ω}, ENNReal.ofReal (X ω) ∂P).toReal -
        (∫⁻ ω in {ω | m < M ω}, ENNReal.ofReal (-X ω) ∂P).toReal) /
        (P {ω | m < M ω}).toReal := by
    rw [← Measure.real_def]
    exact eq_div_of_mul_eq (ENNReal.toReal_pos hm (measure_ne_top P _)).ne'
      (by linarith only [hmul])
  rw [condExpAboveEReal_def, ennreal_toEReal_eq_coe_toReal h_pos.ne,
    ennreal_toEReal_eq_coe_toReal h_neg.ne, ennreal_toEReal_eq_coe_toReal (measure_ne_top P _),
    ← EReal.coe_sub, ← EReal.coe_div, ← hcond]

end ExtendedCondExp

section SurvivalAndEndpoints

/-- A survival slowly varying factor `l` with `l(at)/l(t) → 1` and `P.real {t < G} = l t / t^(1/γ)`
eventually is `Asymptotics.IsSlowlyVarying l`. -/
theorem isSlowlyVarying_of_tendsto_div_of_survival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ} {γ : ℝ} (_hγ : 0 < γ) {l : ℝ → ℝ}
    (hl : ∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1))
    (hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ)) :
    Asymptotics.IsSlowlyVarying l := by
  refine ⟨?_, hl⟩
  filter_upwards [(hl 1 zero_lt_one).eventually (Ioi_mem_nhds zero_lt_one), hSG,
    eventually_gt_atTop (0 : ℝ)] with t ht1 htSG ht0
  rw [one_mul] at ht1
  have hne : l t ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at ht1; exact lt_irrefl 0 ht1
  have hmul := mul_nonneg (htSG ▸ measureReal_nonneg : 0 ≤ l t / t ^ (1 / γ))
    (Real.rpow_pos_of_pos ht0 (1 / γ)).le
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht0 (1 / γ)).ne'] at hmul
  exact lt_of_le_of_ne hmul hne.symm

/-- A heavy-tailed random variable `G` with slowly varying survival factor has
`rightEndpoint = ⊤`. -/
theorem rightEndpoint_map_of_heavyTail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → ℝ} (hG : Measurable G) {γ : ℝ} (hγ : 0 < γ) {l : ℝ → ℝ}
    (hl : ∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1))
    (hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ)) :
    rightEndpoint (P.map G) = ⊤ := by
  have _ := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr ‹_›
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((isSlowlyVarying_of_tendsto_div_of_survival hγ hl
    hSG).eventually_pos.and (hSG.and (eventually_gt_atTop 0)))
  rw [rightEndpoint_eq_top_iff]; intro x
  obtain ⟨hlt, hSGt, ht0⟩ := hT (max x T) (le_max_right x T)
  have hpos_x : 0 < P.real {ω | x < G ω} := (hSGt ▸ div_pos hlt (Real.rpow_pos_of_pos ht0
    (1 / γ))).trans_le (measureReal_mono (fun _ hω ↦ (le_max_left x T).trans_lt hω)
    (measure_ne_top P _))
  have hcdf : 1 - cdf (P.map G) x = P.real {ω | x < G ω} := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, map_measureReal_apply hG measurableSet_Ioi]; rfl
  linarith only [hpos_x, hcdf]

private noncomputable def tailSurrogate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Ω → ℝ) (γ t : ℝ) : ℝ := t ^ (1 / γ) * P.real {ω | t < G ω}

private lemma measurable_tailSurrogate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (G : Ω → ℝ) (γ : ℝ) :
    Measurable (tailSurrogate P G γ) :=
  (measurable_id.pow_const (1 / γ)).mul (show Antitone (fun t : ℝ ↦ P.real {ω | t < G ω}) from
    fun _ _ hst ↦ measureReal_mono (fun _ hω ↦ hst.trans_lt hω) (measure_ne_top P _)).measurable

private lemma isSlowlyVarying_tailSurrogate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ} {γ : ℝ} (hγ : 0 < γ) {l : ℝ → ℝ}
    (hl : ∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1))
    (hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ)) :
    Asymptotics.IsSlowlyVarying (tailSurrogate P G γ) := by
  refine (isSlowlyVarying_of_tendsto_div_of_survival hγ hl hSG).congr ?_
  filter_upwards [hSG, eventually_gt_atTop (0 : ℝ)] with t htSG ht0
  dsimp only [tailSurrogate]; rw [htSG, mul_div_cancel₀ _ (Real.rpow_pos_of_pos ht0 (1 / γ)).ne']

private lemma tailSurrogate_mul_rpow_neg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Ω → ℝ) (γ : ℝ) {x : ℝ} (hx : 0 < x) :
    P.real {ω | x < G ω} = tailSurrogate P G γ x * x ^ (-(1 / γ)) := by
  dsimp only [tailSurrogate]
  rw [mul_comm (x ^ (1 / γ)), mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero,
    mul_one]

end SurvivalAndEndpoints

section CoreLowerHelpers

private noncomputable def shiftCutoff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Ω → ℝ) (γ s m : ℝ) : ℝ :=
  2 * Real.log m / (γ * (s / 2)) - Real.log (tailSurrogate P G γ m) / (s / 2)

private lemma mul_one_add_div {m k a : ℝ} (hm : m ≠ 0) : m * (1 + k * (a / m)) = m + k * a := by
  rw [mul_add, mul_one, mul_left_comm, mul_div_cancel₀ _ hm]

private noncomputable def lowerNum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G ξ : Ω → ℝ) (γ s m : ℝ) : ℝ :=
  (m + shiftCutoff P G γ s m) * (P.real {ω | m + shiftCutoff P G γ s m < G ω} -
    P.real {ω | ξ ω < -shiftCutoff P G γ s m}) -
    (∫⁻ ω in {ω | G ω < 0 ∧ m < G ω + ξ ω}, ENNReal.ofReal (-G ω) ∂P).toReal

private noncomputable def upperDen {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G ξ : Ω → ℝ) (γ s m : ℝ) : ℝ :=
  P.real {ω | m - shiftCutoff P G γ s m < G ω} + P.real {ω | shiftCutoff P G γ s m < ξ ω}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {G ξ : Ω → ℝ} {γ s : ℝ} {l : ℝ → ℝ}

private lemma shiftCutoff_props (hγ : 0 < γ) (hs : 0 < s)
    (hl : ∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1))
    (hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ)) :
    Tendsto (shiftCutoff P G γ s) atTop atTop ∧
      Tendsto (fun m : ℝ ↦ shiftCutoff P G γ s m / m) atTop (𝓝 0) ∧
      ∀ᶠ m : ℝ in atTop, 0 < m ∧ 0 < tailSurrogate P G γ m ∧
        m ^ (-(1 / γ)) ≤ tailSurrogate P G γ m ∧
        Real.exp (-(s / 2) * shiftCutoff P G γ s m) = tailSurrogate P G γ m * m ^ (-(2 / γ)) := by
  let l' := tailSurrogate P G γ; let c := s / 2
  have hc0 : 0 < c := half_pos hs; have hγc : 0 < γ * c := mul_pos hγ hc0
  have hl' := isSlowlyVarying_tailSurrogate hγ hl hSG; have hm := measurable_tailSurrogate P G γ
  have hb : ∀ᶠ m : ℝ in atTop, 0 < m ∧ 0 < l' m ∧ m ^ (-(1 / γ)) ≤ l' m ∧
      Real.log m / (γ * c) ≤ shiftCutoff P G γ s m ∧
      shiftCutoff P G γ s m ≤ 3 * Real.log m / (γ * c) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hl'.eventually_pos,
      (hl'.tendsto_rpow_mul_atTop hm (one_div_pos.mpr hγ)).eventually_ge_atTop 1,
      (hl'.tendsto_rpow_neg_mul_nhds_zero hm (one_div_pos.mpr hγ)).eventually
        (Iic_mem_nhds one_pos)] with m hm1 hlm hlow hup
    have hm0 : 0 < m := zero_lt_one.trans hm1; have hp := Real.rpow_pos_of_pos hm0 (1 / γ)
    have hlow' : m ^ (-(1 / γ)) ≤ l' m := by
      rw [Real.rpow_neg hm0.le]
      exact (inv_le_iff_one_le_mul₀' hp).mpr hlow
    have hup' : l' m ≤ m ^ (1 / γ) := by
      have : m ^ (-(1 / γ)) * l' m ≤ 1 := hup
      rwa [mul_comm, Real.rpow_neg hm0.le, ← div_eq_mul_inv, div_le_one hp] at this
    have hl1 : -(Real.log m / (γ * c)) ≤ Real.log (l' m) / c :=
      (show -(Real.log m / (γ * c)) = (-(1 / γ) * Real.log m) / c by ring) ▸
        div_le_div_of_nonneg_right ((Real.log_rpow hm0 _).symm.trans_le
          (Real.log_le_log (Real.rpow_pos_of_pos hm0 _) hlow')) hc0.le
    have hl2 : Real.log (l' m) / c ≤ Real.log m / (γ * c) :=
      (show Real.log m / (γ * c) = ((1 / γ) * Real.log m) / c by ring) ▸
        div_le_div_of_nonneg_right ((Real.log_le_log hlm hup').trans_eq (Real.log_rpow hm0 _))
          hc0.le
    refine ⟨hm0, hlm, hlow', ?_, ?_⟩
    · have h2 : 2 * Real.log m / (γ * c) =
          Real.log m / (γ * c) + Real.log m / (γ * c) := by ring
      dsimp only [shiftCutoff, c, l'] at hl1 hl2 h2 ⊢; linarith only [hl2, h2]
    · have h2 : 2 * Real.log m / (γ * c) + Real.log m / (γ * c) =
          3 * Real.log m / (γ * c) := by ring
      dsimp only [shiftCutoff, c, l'] at hl1 hl2 h2 ⊢; linarith only [hl1, h2]
  refine ⟨tendsto_atTop_mono' atTop (hb.mono fun _ h ↦ h.2.2.2.1)
    (Real.tendsto_log_atTop.atTop_div_const hγc),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (3 / (γ * c)))
      (eventually_gt_atTop (1 : ℝ) |>.and hb |>.mono fun _ ⟨hm1, h⟩ ↦
        div_nonneg ((div_nonneg (Real.log_pos hm1).le hγc.le).trans h.2.2.2.1) h.1.le)
      (hb.mono fun _ h ↦ (div_le_div_of_nonneg_right h.2.2.2.2 h.1.le).trans_eq
        (by dsimp only [id]; ring)),
    hb.mono fun m ⟨hm0, hlm, hlow, _, _⟩ ↦ ⟨hm0, hlm, hlow, ?_⟩⟩
  have heq : -c * shiftCutoff P G γ s m = Real.log (l' m) + Real.log m * -(2 / γ) := by
    dsimp only [shiftCutoff, c]; field_simp [hc0.ne']; ring
  rw [show -(s / 2) = -c from rfl, heq, Real.exp_add, Real.exp_log hlm, ← Real.rpow_def_of_pos hm0]

private lemma survival_shift_div_tendsto_one (hγ : 0 < γ) (hs : 0 < s)
    (hl : ∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1))
    (hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ)) {k : ℝ} (hk : |k| ≤ 1) :
    (∀ᶠ m : ℝ in atTop, 0 < m + k * shiftCutoff P G γ s m ∧
      0 < P.real {ω | m + k * shiftCutoff P G γ s m < G ω}) ∧
      Tendsto (fun m : ℝ ↦ P.real {ω | m + k * shiftCutoff P G γ s m < G ω} /
        (tailSurrogate P G γ m * m ^ (-(1 / γ)))) atTop (𝓝 1) := by
  let l' := tailSurrogate P G γ; let t := shiftCutoff P G γ s
  obtain ⟨_, ht_div, h_ev⟩ := shiftCutoff_props (P := P) (G := G) hγ hs hl hSG
  have h_unif := Metric.tendstoUniformlyOn_iff.mp
    ((isSlowlyVarying_tailSurrogate hγ hl hSG).tendstoUniformlyOn_div_mul_right
      (measurable_tailSurrogate P G γ) (a := (1 / 2 : ℝ)) (b := (2 : ℝ)) (by norm_num))
  have h_mem : ∀ᶠ m : ℝ in atTop, 1 + k * (t m / m) ∈ Icc (1 / 2 : ℝ) 2 := by
    filter_upwards [ht_div.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
    rw [Real.dist_eq, sub_zero] at hm
    have h_abs : |k * (t m / m)| < 1 / 2 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hk).trans_lt hm
    obtain ⟨h1, h2⟩ := abs_lt.mp h_abs
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have h_pos_s : ∀ᶠ m : ℝ in atTop, 0 < 1 + k * (t m / m) ∧ 0 < m + k * t m := by
    filter_upwards [h_ev, h_mem] with m ⟨hm0, _⟩ hmem
    have h1 : 0 < 1 + k * (t m / m) := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hmem.1
    exact ⟨h1, mul_one_add_div hm0.ne' ▸ mul_pos hm0 h1⟩
  have hl'_s : Tendsto (fun m : ℝ ↦ l' (m + k * t m) / l' m) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (h_ev.and (h_mem.and (h_unif ε hε)))
    refine ⟨M₀, fun m hm ↦ ?_⟩; obtain ⟨⟨hm0, _⟩, hmem, hunif⟩ := hM₀ m hm
    simpa only [dist_comm, mul_one_add_div hm0.ne'] using hunif (1 + k * (t m / m)) hmem
  have h_eq : (fun m : ℝ ↦ P.real {ω | m + k * t m < G ω} / (l' m * m ^ (-(1 / γ)))) =ᶠ[atTop]
      fun m ↦ (l' (m + k * t m) / l' m) * (1 + k * (t m / m)) ^ (-(1 / γ)) := by
    filter_upwards [h_ev, h_pos_s] with m ⟨hm0, hlm, _⟩ ⟨h1, hmk⟩
    rw [tailSurrogate_mul_rpow_neg P G γ hmk, ← mul_one_add_div hm0.ne',
      Real.mul_rpow hm0.le h1.le]
    dsimp only [l']
    field_simp [(Real.rpow_pos_of_pos hm0 _).ne', hlm.ne']
  have h_base : Tendsto (fun m : ℝ ↦ (1 + k * (t m / m)) ^ (-(1 / γ))) atTop (𝓝 1) := by
    have h_inner : Tendsto (fun m : ℝ ↦ 1 + k * (t m / m)) atTop (𝓝 (1 + k * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul ht_div)
    have h_rpow :=
      h_inner.rpow_const (p := -(1 / γ)) (Or.inl (by norm_num : (1 : ℝ) + k * 0 ≠ 0))
    simpa only [mul_zero, add_zero, Real.one_rpow] using h_rpow
  have h_tend : Tendsto (fun m : ℝ ↦ P.real {ω | m + k * t m < G ω} /
      (l' m * m ^ (-(1 / γ)))) atTop (𝓝 1) := by
    simpa only [mul_one] using (hl'_s.mul h_base).congr' h_eq.symm
  refine ⟨?_, h_tend⟩
  filter_upwards [h_ev, h_pos_s, h_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with m ⟨hm0, hlm, _⟩ ⟨_, hmk⟩ ht1
  refine ⟨hmk, ?_⟩; by_contra h
  exact absurd (div_nonpos_of_nonpos_of_nonneg (not_lt.mp h)
    (mul_pos hlm (Real.rpow_pos_of_pos hm0 _)).le)
    (not_le.mpr ((by norm_num : (0 : ℝ) < 1 / 2).trans ht1))

private lemma exp_neg_half_shiftCutoff_div_tendsto_zero (hγ : 0 < γ) (hs : 0 < s)
    (hl : ∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1))
    (hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ)) :
    (∀ᶠ m : ℝ in atTop, 0 < P.real {ω | m + shiftCutoff P G γ s m < G ω}) ∧
      Tendsto (fun m : ℝ ↦ Real.exp (-(s / 2) * shiftCutoff P G γ s m) /
        P.real {ω | m + shiftCutoff P G γ s m < G ω}) atTop (𝓝 0) := by
  let l' := tailSurrogate P G γ; let t := shiftCutoff P G γ s
  obtain ⟨_, _, h_ev⟩ := shiftCutoff_props (P := P) (G := G) hγ hs hl hSG
  obtain ⟨h_k1, h_lim1⟩ := survival_shift_div_tendsto_one (P := P) (G := G) hγ hs hl hSG (k := 1)
    (by norm_num)
  simp only [one_mul] at h_k1 h_lim1
  have h_eq : (fun m : ℝ ↦ Real.exp (-(s / 2) * t m) / P.real {ω | m + t m < G ω}) =ᶠ[atTop]
      fun m ↦ ((l' m * m ^ (-(1 / γ))) / P.real {ω | m + t m < G ω}) * m ^ (-(1 / γ)) := by
    filter_upwards [h_ev] with m ⟨hm0, _, _, hexp⟩
    rw [hexp, show -(2 / γ) = -(1 / γ) + -(1 / γ) by ring, Real.rpow_add hm0, ← mul_assoc,
      mul_div_right_comm]
  have h_inv : Tendsto (fun m : ℝ ↦ (l' m * m ^ (-(1 / γ))) / P.real {ω | m + t m < G ω})
      atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using h_lim1.inv₀ one_ne_zero
  exact ⟨h_k1.mono fun _ h ↦ h.2, (by simpa only [one_mul] using
    (h_inv.mul (tendsto_rpow_neg_atTop (one_div_pos.mpr hγ))).congr' h_eq.symm)⟩

private lemma div_tendsto_zero_of_bound {f e d : ℝ → ℝ}
    (hf0 : ∀ᶠ m : ℝ in atTop, 0 ≤ f m) (hd : ∀ᶠ m : ℝ in atTop, 0 < d m)
    (hbd : ∀ᶠ m : ℝ in atTop, f m ≤ e m) (he : Tendsto (fun m ↦ e m / d m) atTop (𝓝 0)) :
    Tendsto (fun m ↦ f m / d m) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (hf0.and hd |>.mono fun _ ⟨h1, h2⟩ ↦ div_nonneg h1 h2.le)
    (hbd.and hd |>.mono fun _ ⟨h1, h2⟩ ↦ div_le_div_of_nonneg_right h1 h2.le)

private lemma measureReal_shifted_diff_pos (hγ : 0 < γ) (hs : 0 < s)
    (hl : ∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1))
    (hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ))
    (hξ_left : HasLeftExpTailRate P ξ s) :
    Tendsto (fun m : ℝ ↦ P.real {ω | ξ ω < -shiftCutoff P G γ s m} /
        P.real {ω | m + shiftCutoff P G γ s m < G ω}) atTop (𝓝 0) ∧
      ∀ᶠ m : ℝ in atTop, 0 < P.real {ω | m + shiftCutoff P G γ s m < G ω} -
          P.real {ω | ξ ω < -shiftCutoff P G γ s m} ∧
        P.real {ω | m + shiftCutoff P G γ s m < G ω} -
          P.real {ω | ξ ω < -shiftCutoff P G γ s m} ≤ P.real {ω | m < G ω + ξ ω} := by
  let t := shiftCutoff P G γ s
  obtain ⟨ht_top, _, _⟩ := shiftCutoff_props (P := P) (G := G) hγ hs hl hSG
  obtain ⟨h_pos, h_exp⟩ := exp_neg_half_shiftCutoff_div_tendsto_zero (P := P) (G := G) hγ hs hl hSG
  have h_zero := div_tendsto_zero_of_bound (e := fun m ↦ Real.exp (-(s / 2) * t m))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) h_pos
    (ht_top.eventually (hξ_left.eventually_measureReal_Iio_neg_le (c := s / 2) (by linarith))) h_exp
  refine ⟨h_zero, ?_⟩
  filter_upwards [h_pos, h_zero.eventually (Iio_mem_nhds zero_lt_one)] with m hm hlt
  refine ⟨by linarith only [(div_lt_one hm).mp hlt], ?_⟩
  have hsub : {ω | m + t m < G ω} ⊆ {ω | m < G ω + ξ ω} ∪ {ω | ξ ω < -t m} := fun ω hω ↦ by
    have hω' : m + t m < G ω := hω
    by_cases hξ : ξ ω < -t m
    · exact Or.inr hξ
    · exact Or.inl (show m < G ω + ξ ω by
        have hξ' : -t m ≤ ξ ω := not_lt.mp hξ
        dsimp only [t] at hω' hξ'; linarith only [hω', hξ'])
  linarith only [(measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_union_le (μ := P) _ _)]

private lemma lintegral_neg_goal_div_tendsto_zero (hG : Measurable G) (hξ : Measurable ξ)
    (hγ : 0 < γ) (hs : 0 < s) (hl : ∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1))
    (hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ))
    (hξ_right : HasRightExpTailRate P ξ s) :
    Tendsto (fun m : ℝ ↦ (∫⁻ ω in {ω | G ω < 0 ∧ m < G ω + ξ ω}, ENNReal.ofReal (-G ω) ∂P).toReal /
        (m * P.real {ω | m + shiftCutoff P G γ s m < G ω})) atTop (𝓝 0) := by
  let t := shiftCutoff P G γ s; let k : ℕ := Nat.ceil (max (2 / γ - 1) 0)
  obtain ⟨_, _, h_ev⟩ := shiftCutoff_props (P := P) (G := G) hγ hs hl hSG
  obtain ⟨h_k1, h_lim1⟩ := survival_shift_div_tendsto_one (P := P) (G := G) hγ hs hl hSG (k := 1)
    (by norm_num)
  simp only [one_mul] at h_k1 h_lim1
  have h_I_o := hξ_right.lintegral_ofReal_neg_goal_toReal_isLittleO_exp hG hξ hs (c := s / 2)
    (by linarith only [hs])
  have h_k : Tendsto (fun m : ℝ ↦ 2 * (Real.exp (-(s / 2) * m) * m ^ k)) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.const_mul_atTop (half_pos hs))).const_mul (2 * ((s / 2) ^ k)⁻¹)
    rw [mul_zero] at h1
    refine h1.congr' (Eventually.of_forall fun m ↦ ?_)
    dsimp only [Function.comp_apply, id]
    rw [mul_pow, neg_mul]
    field_simp [(half_pos hs).ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_k
    (h_ev.and h_k1 |>.mono fun _ ⟨h1, h2⟩ ↦ div_nonneg ENNReal.toReal_nonneg (mul_pos h1.1 h2.2).le)
    ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), h_ev, h_k1, h_I_o.bound zero_lt_one,
    h_lim1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with m hm1 ⟨hm0, hlm, hlow, _⟩ _ hI hr
  have hm_low : (1 / 2 : ℝ) * m ^ (1 - 2 / γ) ≤ m * P.real {ω | m + t m < G ω} := by
    have h1 : (1 / 2 : ℝ) * (tailSurrogate P G γ m * m ^ (-(1 / γ))) <
        P.real {ω | m + t m < G ω} :=
      (lt_div_iff₀ (mul_pos hlm (Real.rpow_pos_of_pos hm0 _))).mp hr
    have h2 : (1 / 2 : ℝ) * (m ^ (-(1 / γ)) * m ^ (-(1 / γ))) ≤ P.real {ω | m + t m < G ω} :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlow
        (Real.rpow_pos_of_pos hm0 _).le) (by norm_num)).trans h1.le
    have hpow : m ^ (1 - 2 / γ) = m * (m ^ (-(1 / γ)) * m ^ (-(1 / γ))) := by
      conv_rhs => arg 1; rw [← Real.rpow_one m]
      rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]
      congr 1; ring
    exact (by rw [hpow]; ring : (1 / 2 : ℝ) * m ^ (1 - 2 / γ) =
      m * ((1 / 2 : ℝ) * (m ^ (-(1 / γ)) * m ^ (-(1 / γ))))).symm ▸
      mul_le_mul_of_nonneg_left h2 hm0.le
  have hI' : (∫⁻ ω in {ω | G ω < 0 ∧ m < G ω + ξ ω}, ENNReal.ofReal (-G ω) ∂P).toReal ≤
      Real.exp (-(s / 2) * m) := by
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at hI; exact hI
  have hrp : m ^ (2 / γ - 1) ≤ (m ^ k : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hm1 ((le_max_left _ 0).trans (Nat.le_ceil _))).trans_eq
      (Real.rpow_natCast m k)
  calc (∫⁻ ω in {ω | G ω < 0 ∧ m < G ω + ξ ω}, ENNReal.ofReal (-G ω) ∂P).toReal /
        (m * P.real {ω | m + t m < G ω})
      ≤ Real.exp (-(s / 2) * m) / ((1 / 2 : ℝ) * m ^ (1 - 2 / γ)) :=
        div_le_div₀ (Real.exp_pos _).le hI'
          (mul_pos (by norm_num) (Real.rpow_pos_of_pos hm0 _)) hm_low
    _ = 2 * (Real.exp (-(s / 2) * m) * m ^ (2 / γ - 1)) := by
        rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hm0.le, show -(1 - 2 / γ) = 2 / γ - 1 by
          ring]; norm_num; ring
    _ ≤ 2 * (Real.exp (-(s / 2) * m) * m ^ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrp (Real.exp_pos _).le) (by norm_num)

private lemma core_lower_ratio_tendsto_one (hG : Measurable G) (hξ : Measurable ξ)
    (hγ : 0 < γ) (hs : 0 < s) (hl : ∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1))
    (hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ))
    (hξ_right : HasRightExpTailRate P ξ s) (hξ_left : HasLeftExpTailRate P ξ s) :
    Tendsto (fun m : ℝ ↦ (lowerNum P G ξ γ s m / upperDen P G ξ γ s m) / m) atTop (𝓝 1) ∧
      ∀ᶠ m : ℝ in atTop, 0 ≤ lowerNum P G ξ γ s m ∧ 0 < upperDen P G ξ γ s m ∧
        0 ≤ m + shiftCutoff P G γ s m := by
  let t := shiftCutoff P G γ s
  obtain ⟨ht_top, ht_div, h_ev⟩ := shiftCutoff_props (P := P) (G := G) hγ hs hl hSG
  obtain ⟨h_k1, h_lim1⟩ := survival_shift_div_tendsto_one (P := P) (G := G) hγ hs hl hSG (k := 1)
    (by norm_num)
  obtain ⟨_, h_lim_m1⟩ := survival_shift_div_tendsto_one (P := P) (G := G) hγ hs hl hSG (k := -1)
    (by norm_num)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h_k1 h_lim1 h_lim_m1
  obtain ⟨h_pos, h_exp⟩ := exp_neg_half_shiftCutoff_div_tendsto_zero (P := P) (G := G) hγ hs hl hSG
  have h_left := (measureReal_shifted_diff_pos (P := P) hγ hs hl hSG hξ_left).1
  have h_I_neg := lintegral_neg_goal_div_tendsto_zero (P := P) hG hξ hγ hs hl hSG hξ_right
  have h_sub : Tendsto (fun m : ℝ ↦ P.real {ω | m - t m < G ω} / P.real {ω | m + t m < G ω})
      atTop (𝓝 1) := by
    have h_div : Tendsto (fun m : ℝ ↦
        (P.real {ω | m - t m < G ω} / (tailSurrogate P G γ m * m ^ (-(1 / γ)))) /
          (P.real {ω | m + t m < G ω} / (tailSurrogate P G γ m * m ^ (-(1 / γ)))))
        atTop (𝓝 1) := by
      dsimp only [t]
      simpa only [Pi.div_def, div_one] using h_lim_m1.div h_lim1 one_ne_zero
    refine h_div.congr' (h_ev.mono fun m ⟨hm0, hlm, _⟩ ↦ ?_)
    dsimp only [t]
    exact div_div_div_cancel_right₀ (mul_pos hlm (Real.rpow_pos_of_pos hm0 _)).ne' _ _
  have h_right := div_tendsto_zero_of_bound (e := fun m ↦ Real.exp (-(s / 2) * t m))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) h_pos
    (ht_top.eventually (hξ_right.eventually_measureReal_Ioi_le (c := s / 2) (by linarith))) h_exp
  have h_num : Tendsto (fun m : ℝ ↦ lowerNum P G ξ γ s m / (m * P.real {ω | m + t m < G ω}))
      atTop (𝓝 1) := by
    have h_eq : (fun m ↦ lowerNum P G ξ γ s m / (m * P.real {ω | m + t m < G ω})) =ᶠ[atTop]
        fun m ↦ (1 + t m / m) * (1 - P.real {ω | ξ ω < -t m} / P.real {ω | m + t m < G ω}) -
          (∫⁻ ω in {ω | G ω < 0 ∧ m < G ω + ξ ω}, ENNReal.ofReal (-G ω) ∂P).toReal /
            (m * P.real {ω | m + t m < G ω}) := by
      filter_upwards [h_ev, h_pos] with m ⟨hm0, _⟩ hm
      dsimp only [lowerNum, t] at hm ⊢
      rw [sub_div, mul_div_mul_comm, ← one_add_div hm0.ne',
        show (P.real {ω | m + shiftCutoff P G γ s m < G ω} -
            P.real {ω | ξ ω < -shiftCutoff P G γ s m}) /
            P.real {ω | m + shiftCutoff P G γ s m < G ω} =
          1 - P.real {ω | ξ ω < -shiftCutoff P G γ s m} /
            P.real {ω | m + shiftCutoff P G γ s m < G ω} by rw [sub_div, div_self hm.ne']]
    have h_lim_rhs : Tendsto (fun m : ℝ ↦ (1 + t m / m) *
        (1 - P.real {ω | ξ ω < -t m} / P.real {ω | m + t m < G ω}) -
        (∫⁻ ω in {ω | G ω < 0 ∧ m < G ω + ξ ω}, ENNReal.ofReal (-G ω) ∂P).toReal /
          (m * P.real {ω | m + t m < G ω})) atTop (𝓝 1) := by
      dsimp only [t]
      simpa only [add_zero, sub_zero, mul_one] using
        (((tendsto_const_nhds (x := (1 : ℝ))).add ht_div).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub h_left)).sub h_I_neg
    exact h_lim_rhs.congr' h_eq.symm
  have h_den : Tendsto (fun m : ℝ ↦ upperDen P G ξ γ s m / P.real {ω | m + t m < G ω})
      atTop (𝓝 1) := by
    rw [show (fun m : ℝ ↦ upperDen P G ξ γ s m / P.real {ω | m + t m < G ω}) =
        fun m ↦ P.real {ω | m - t m < G ω} / P.real {ω | m + t m < G ω} +
          P.real {ω | t m < ξ ω} / P.real {ω | m + t m < G ω} from funext fun m ↦ add_div _ _ _]
    dsimp only [t]
    simpa only [add_zero] using h_sub.add h_right
  have h_den_pos : ∀ᶠ m : ℝ in atTop, 0 < upperDen P G ξ γ s m := by
    filter_upwards [h_pos, h_den.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with m hm hd
    by_contra h
    exact absurd (div_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hm.le)
      (not_le.mpr ((by norm_num : (0 : ℝ) < 1 / 2).trans hd))
  have h_num_nonneg : ∀ᶠ m : ℝ in atTop, 0 ≤ lowerNum P G ξ γ s m := by
    filter_upwards [h_ev, h_pos, h_num.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with m ⟨hm0, _⟩ hm hn
    by_contra h
    exact absurd (div_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (mul_pos hm0 hm).le)
      (not_le.mpr ((by norm_num : (0 : ℝ) < 1 / 2).trans hn))
  have h_ratio_eq : (fun m : ℝ ↦ (lowerNum P G ξ γ s m / upperDen P G ξ γ s m) / m) =ᶠ[atTop]
      fun m ↦ (lowerNum P G ξ γ s m / (m * P.real {ω | m + t m < G ω})) /
        (upperDen P G ξ γ s m / P.real {ω | m + t m < G ω}) := by
    filter_upwards [h_ev, h_pos, h_den_pos] with m ⟨hm0, _⟩ hm hden
    dsimp only [t]
    field_simp [hm0.ne', hm.ne', hden.ne']
  have h_final : Tendsto (fun m : ℝ ↦ (lowerNum P G ξ γ s m / upperDen P G ξ γ s m) / m)
      atTop (𝓝 1) := by
    simpa only [div_one] using (h_num.div h_den one_ne_zero).congr' h_ratio_eq.symm
  exact ⟨h_final, h_num_nonneg.and (h_den_pos.and (h_k1.mono fun _ h ↦ h.1.le))⟩

end CoreLowerHelpers

section CoreLowerBound

/-- Under heavy-tailed goal `G` (`γ > 0`) and two-sided light-tailed discrepancy `ξ` (`s > 0`),
`M = G + ξ` has `rightEndpoint = ⊤` and `P {m < G + ξ} ≠ 0` eventually. -/
theorem rightEndpoint_map_add_of_heavyTail_lightTail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G ξ : Ω → ℝ} (hG : Measurable G) (hξ : Measurable ξ)
    {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) {l : ℝ → ℝ}
    (hl : ∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1))
    (hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ))
    (hξ_left : HasLeftExpTailRate P ξ s) :
    rightEndpoint (P.map (fun ω ↦ G ω + ξ ω)) = ⊤ ∧
      ∀ᶠ m : ℝ in atTop, P {ω | m < G ω + ξ ω} ≠ 0 := by
  have hM : Measurable (fun ω ↦ G ω + ξ ω) := hG.add hξ
  have _ := (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr ‹_›
  have h_pos_M : ∀ᶠ m : ℝ in atTop, 0 < P.real {ω | m < G ω + ξ ω} :=
    (measureReal_shifted_diff_pos (P := P) hγ hs hl hSG hξ_left).2.mono fun _ ⟨h1, h2⟩ ↦
      h1.trans_le h2
  refine ⟨?_, h_pos_M.mono fun m hm h0 ↦ by
    rw [Measure.real_def, h0, ENNReal.toReal_zero] at hm; exact lt_irrefl 0 hm⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp h_pos_M
  rw [rightEndpoint_eq_top_iff]; intro x
  have hpos_x : 0 < P.real {ω | x < G ω + ξ ω} := (hT (max x T) (le_max_right x T)).trans_le
    (measureReal_mono (fun _ hω ↦ (le_max_left x T).trans_lt hω) (measure_ne_top P _))
  have hcdf : 1 - cdf (P.map (fun ω ↦ G ω + ξ ω)) x = P.real {ω | x < G ω + ξ ω} := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, map_measureReal_apply hM measurableSet_Ioi]; rfl
  linarith only [hpos_x, hcdf]

private lemma condExpAboveEReal_lower_ratio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G ξ : Ω → ℝ} (hG : Measurable G) (hξ : Measurable ξ) {γ s : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) {l : ℝ → ℝ}
    (hl : ∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1))
    (hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ))
    (hξ_right : HasRightExpTailRate P ξ s) (hξ_left : HasLeftExpTailRate P ξ s) :
    ∀ᶠ m : ℝ in atTop, ((lowerNum P G ξ γ s m / upperDen P G ξ γ s m : ℝ) : EReal) ≤
      condExpAboveEReal P G (fun ω ↦ G ω + ξ ω) m := by
  let M := fun ω ↦ G ω + ξ ω; let t := shiftCutoff P G γ s
  filter_upwards [(core_lower_ratio_tendsto_one (P := P) hG hξ hγ hs hl hSG hξ_right hξ_left).2,
    (rightEndpoint_map_add_of_heavyTail_lightTail hG hξ hγ hs hl hSG hξ_left).2]
    with m ⟨hnum, hden, hm_add⟩ hm_ne
  have hm_pos : 0 < P.real {ω | m < M ω} := ENNReal.toReal_pos hm_ne (measure_ne_top P _)
  let I_pos := ∫⁻ ω in {ω | m < M ω}, ENNReal.ofReal (G ω) ∂P
  let I_neg' := ∫⁻ ω in {ω | m < M ω}, ENNReal.ofReal (-G ω) ∂P
  let I_neg := ∫⁻ ω in {ω | G ω < 0 ∧ m < M ω}, ENNReal.ofReal (-G ω) ∂P
  have hI_neg'_le : I_neg' ≤ I_neg := by
    have hMm : MeasurableSet {ω | m < M ω} := measurableSet_lt measurable_const (hG.add hξ)
    have hGm : MeasurableSet {ω | G ω < 0 ∧ m < M ω} :=
      (measurableSet_lt hG measurable_const).inter hMm
    dsimp only [I_neg', I_neg]
    rw [← lintegral_indicator hMm, ← lintegral_indicator hGm]
    refine lintegral_mono fun ω ↦ ?_
    by_cases hω : m < M ω
    · by_cases hg : G ω < 0
      · simp [hω, hg]
      · simp [hω, hg, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (not_lt.mp hg))]
    · simp [hω]
  have hI_neg_lt : I_neg < ∞ := lintegral_ofReal_neg_goal_lt_top hG hξ hs hξ_right m
  have hI_neg'_lt : I_neg' < ∞ := hI_neg'_le.trans_lt hI_neg_lt
  rcases eq_or_lt_of_le (le_top : I_pos ≤ ⊤) with htop | hfin
  · rw [condExpAboveEReal_def]
    change _ ≤ (I_pos.toEReal - I_neg'.toEReal) / (P {ω | m < M ω}).toEReal
    rw [htop, show (⊤ : ℝ≥0∞).toEReal = ⊤ from rfl,
      ennreal_toEReal_eq_coe_toReal hI_neg'_lt.ne, EReal.top_sub_coe,
      ennreal_toEReal_eq_coe_toReal (measure_ne_top P _), ← Measure.real_def,
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hm_pos) (EReal.coe_ne_top _)]
    exact le_top
  · have hS_pos : (m + t m) * P.real ({ω | m + t m < G ω} ∩ {ω | m < M ω}) ≤ I_pos.toReal := by
      have h_le : ENNReal.ofReal (m + t m) * P ({ω | m + t m < G ω} ∩ {ω | m < M ω}) ≤ I_pos := by
        rw [← setLIntegral_const]
        exact (setLIntegral_mono' ((measurableSet_lt measurable_const hG).inter
          (measurableSet_lt measurable_const (hG.add hξ))) fun _ hω ↦
          ENNReal.ofReal_le_ofReal hω.1.le).trans (lintegral_mono_set inter_subset_right)
      have h_real := ENNReal.toReal_mono hfin.ne h_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm_add, ← Measure.real_def] at h_real
    have h_sub_S : P.real {ω | m + t m < G ω} - P.real {ω | ξ ω < -t m} ≤
        P.real ({ω | m + t m < G ω} ∩ {ω | m < M ω}) := by
      have hsub : {ω | m + t m < G ω} ⊆ ({ω | m + t m < G ω} ∩ {ω | m < M ω}) ∪
          {ω | ξ ω < -t m} := fun ω hω ↦ by
        have hω' : m + t m < G ω := hω
        by_cases hξ : ξ ω < -t m
        · exact Or.inr hξ
        · refine Or.inl ⟨hω', ?_⟩
          have hξ' : -t m ≤ ξ ω := not_lt.mp hξ
          change m < G ω + ξ ω
          linarith only [hω', hξ']
      linarith only [(measureReal_mono hsub (measure_ne_top P _)).trans
        (measureReal_union_le (μ := P) _ _)]
    have h_num_le : lowerNum P G ξ γ s m ≤ I_pos.toReal - I_neg'.toReal := by
      have h1 := (mul_le_mul_of_nonneg_left h_sub_S hm_add).trans hS_pos
      have h2 := ENNReal.toReal_mono hI_neg_lt.ne hI_neg'_le
      dsimp only [lowerNum, I_neg, t]; linarith only [h1, h2]
    have h_den_le : P.real {ω | m < M ω} ≤ upperDen P G ξ γ s m := by
      have hsub : {ω | m < M ω} ⊆ {ω | m - t m < G ω} ∪ {ω | t m < ξ ω} := fun ω hω ↦ by
        have hω' : m < G ω + ξ ω := hω
        by_cases hξ : t m < ξ ω
        · exact Or.inr hξ
        · refine Or.inl ?_
          have hξ' : ξ ω ≤ t m := not_lt.mp hξ
          change m - t m < G ω
          linarith only [hω', hξ']
      exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le (μ := P) _ _)
    rw [condExpAboveEReal_def, ennreal_toEReal_eq_coe_toReal hfin.ne,
      ennreal_toEReal_eq_coe_toReal hI_neg'_lt.ne,
      ennreal_toEReal_eq_coe_toReal (measure_ne_top P _),
      ← Measure.real_def, ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff]
    exact div_le_div₀ (hnum.trans h_num_le) h_num_le hm_pos h_den_le

end CoreLowerBound

section MainTheorems

/-- Theorem 4.1 in `EReal` for every tail index `γ > 0`
and two-sided light-tail rate `s > 0`. -/
theorem thm_HTLT_no_goodhart_ereal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G ξ : Ω → ℝ} (hG : Measurable G) (hξ : Measurable ξ) {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s)
    {l : ℝ → ℝ} (hl : ∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1))
    (hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ))
    (hξ_right : HasRightExpTailRate P ξ s) (hξ_left : HasLeftExpTailRate P ξ s) :
    (∀ ε > 0, ∀ᶠ m : ℝ in atTop,
      (((1 - ε) * m : ℝ) : EReal) ≤ condExpAboveEReal P G (fun ω ↦ G ω + ξ ω) m) ∧
      Tendsto (condExpAboveEReal P G (fun ω ↦ G ω + ξ ω)) atTop (𝓝 ⊤) := by
  obtain ⟨h_lim, _⟩ := core_lower_ratio_tendsto_one (P := P) hG hξ hγ hs hl hSG hξ_right hξ_left
  have h_low := condExpAboveEReal_lower_ratio hG hξ hγ hs hl hSG hξ_right hξ_left
  have h_eps : ∀ ε > 0, ∀ᶠ m : ℝ in atTop,
      (((1 - ε) * m : ℝ) : EReal) ≤ condExpAboveEReal P G (fun ω ↦ G ω + ξ ω) m := by
    intro ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ), h_low,
      h_lim.eventually (Ioi_mem_nhds (sub_lt_self 1 hε))] with m hm0 hle hgt
    exact (EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hm0).mp hgt.le)).trans hle
  refine ⟨h_eps, EReal.tendsto_nhds_top_iff_real.mpr fun x ↦ ?_⟩
  filter_upwards [h_eps (1 / 2) (by norm_num), eventually_gt_atTop (2 * x)] with m hm1 hm2
  exact (EReal.coe_lt_coe_iff.mpr (by linarith only [hm2] : x < (1 - 1 / 2 : ℝ) * m)).trans_le hm1

/-- When `0 < γ < 1` and `s > 0`, `G` is Bochner integrable on `{m < G + ξ}` for all `m`. -/
theorem integrableOn_heavyGoal_proxy_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G ξ : Ω → ℝ} (hG : Measurable G) (hξ : Measurable ξ)
    {γ s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hs : 0 < s)
    {l : ℝ → ℝ} (hl : ∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1))
    (hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ))
    (hξ_right : HasRightExpTailRate P ξ s) :
    ∀ᶠ m : ℝ in atTop, IntegrableOn G {ω | m < G ω + ξ ω} P := by
  let l' := tailSurrogate P G γ; have hl' := isSlowlyVarying_tailSurrogate hγ0 hl hSG
  have h1γ : 1 < 1 / γ := one_lt_one_div hγ0 hγ1
  have h_tail_bd : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} ≤ t ^ (-((1 / γ + 1) / 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (hl'.tendsto_rpow_neg_mul_nhds_zero (measurable_tailSurrogate P G γ)
        (by linarith only [h1γ] : 0 < (1 / γ - 1) / 2)).eventually (Iic_mem_nhds one_pos)]
      with t ht0 hle
    have hl'_le : l' t ≤ t ^ ((1 / γ - 1) / 2) := by
      have h1 : t ^ (-((1 / γ - 1) / 2)) * l' t ≤ 1 := hle
      rwa [mul_comm, Real.rpow_neg ht0.le, ← div_eq_mul_inv,
        div_le_one (Real.rpow_pos_of_pos ht0 _)] at h1
    rw [tailSurrogate_mul_rpow_neg P G γ ht0]
    exact (mul_le_mul_of_nonneg_right hl'_le (Real.rpow_pos_of_pos ht0 _).le).trans_eq
      (by rw [← Real.rpow_add ht0, show (1 / γ - 1) / 2 + -(1 / γ) = -((1 / γ + 1) / 2) by ring])
  obtain ⟨N₀, hN⟩ := eventually_atTop.mp h_tail_bd
  obtain ⟨N, hN_nat⟩ := exists_nat_ge N₀
  have h_sum_real : Summable (fun n : ℕ ↦ P.real {ω | (n : ℝ) < G ω}) := by
    rw [← summable_nat_add_iff N]
    refine (Real.summable_nat_rpow.mpr
        (show -((1 / γ + 1) / 2) < -1 by linarith only [h1γ])).comp_injective
        (add_right_injective N) |>.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
    exact (hN (k + N : ℕ) (hN_nat.trans (by exact_mod_cast Nat.le_add_left N k))).trans_eq
      (by dsimp only [Function.comp_apply]; rw [add_comm N k])
  have h_sum_enn : ∑' n : ℕ, P {ω | (n : ℝ) < G ω} < ∞ := by
    have h_fn : (fun n : ℕ ↦ P {ω | (n : ℝ) < G ω}) =
        fun n : ℕ ↦ ENNReal.ofReal (P.real {ω | (n : ℝ) < G ω}) :=
      funext fun n ↦ by rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [h_fn, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) h_sum_real]
    exact ENNReal.ofReal_lt_top
  have h_pos_int : ∫⁻ ω, ENNReal.ofReal (G ω) ∂P < ∞ := by
    have hpt : ∀ ω, ENNReal.ofReal (G ω) ≤
        ∑' n : ℕ, {ω | (n : ℝ) < G ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := fun ω ↦ by
      by_cases h0 : G ω ≤ 0
      · rw [ENNReal.ofReal_of_nonpos h0]; exact bot_le
      · refine ((ENNReal.ofReal_le_ofReal (Nat.le_ceil _)).trans_eq
          (ENNReal.ofReal_natCast _)).trans ?_
        rw [← Finset.card_range (Nat.ceil (G ω)), ← mul_one ((Finset.range _).card : ℝ≥0∞),
          ← nsmul_eq_mul, ← Finset.sum_const]
        have h_sum_eq :
            ∑ _ ∈ Finset.range (Nat.ceil (G ω)), (1 : ℝ≥0∞) =
              ∑ n ∈ Finset.range (Nat.ceil (G ω)),
                {ω | (n : ℝ) < G ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
          Finset.sum_congr rfl fun n hn ↦ by
            have hmem : ω ∈ {ω | (n : ℝ) < G ω} := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
            rw [Set.indicator_of_mem hmem]
        rw [h_sum_eq]
        exact sum_le_tsum (Finset.range (Nat.ceil (G ω)))
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_tsum (fun n ↦
      (measurable_const.indicator (measurableSet_lt measurable_const hG)).aemeasurable)]
    have h_ind_eq :
        (fun n : ℕ ↦ ∫⁻ ω, {ω | (n : ℝ) < G ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P) =
          fun n : ℕ ↦ P {ω | (n : ℝ) < G ω} :=
      funext fun n ↦ by
        rw [lintegral_indicator (measurableSet_lt measurable_const hG), setLIntegral_const,
          one_mul]
    rw [h_ind_eq]
    exact h_sum_enn
  refine Filter.Eventually.of_forall fun m ↦ ⟨hG.aestronglyMeasurable.restrict, ?_⟩
  have h_enorm : ∀ ω ∈ {ω | m < G ω + ξ ω}, ‖G ω‖ₑ ≤ ENNReal.ofReal (G ω) +
      {ω | G ω < 0 ∧ m < G ω + ξ ω}.indicator (fun ω ↦ ENNReal.ofReal (-G ω)) ω := by
    intro ω hω; rw [Real.eNorm_eq_ofReal_abs]
    rcases le_total (G ω) 0 with hle | hge
    · rw [abs_of_nonpos hle, ENNReal.ofReal_of_nonpos hle, zero_add]
      rcases hle.eq_or_lt with heq | hlt
      · simp [heq]
      · simp [Set.indicator_of_mem (show ω ∈ {ω | G ω < 0 ∧ m < G ω + ξ ω} from ⟨hlt, hω⟩)]
    · rw [abs_of_nonneg hge]; exact le_self_add
  have h_neg_ms : MeasurableSet {ω | G ω < 0 ∧ m < G ω + ξ ω} :=
    (measurableSet_lt hG measurable_const).inter (measurableSet_lt measurable_const (hG.add hξ))
  calc ∫⁻ ω in {ω | m < G ω + ξ ω}, ‖G ω‖ₑ ∂P
      ≤ ∫⁻ ω in {ω | m < G ω + ξ ω}, (ENNReal.ofReal (G ω) +
          {ω | G ω < 0 ∧ m < G ω + ξ ω}.indicator (fun ω ↦ ENNReal.ofReal (-G ω)) ω) ∂P :=
        setLIntegral_mono' (measurableSet_lt measurable_const (hG.add hξ)) h_enorm
    _ = (∫⁻ ω in {ω | m < G ω + ξ ω}, ENNReal.ofReal (G ω) ∂P) +
          ∫⁻ ω in {ω | m < G ω + ξ ω},
            {ω | G ω < 0 ∧ m < G ω + ξ ω}.indicator (fun ω ↦ ENNReal.ofReal (-G ω)) ω ∂P :=
        lintegral_add_left (measurable_id.ennreal_ofReal.comp hG) _
    _ ≤ (∫⁻ ω, ENNReal.ofReal (G ω) ∂P) +
          ∫⁻ ω, {ω | G ω < 0 ∧ m < G ω + ξ ω}.indicator (fun ω ↦ ENNReal.ofReal (-G ω)) ω ∂P :=
        add_le_add (setLIntegral_le_lintegral _ _) (setLIntegral_le_lintegral _ _)
    _ = (∫⁻ ω, ENNReal.ofReal (G ω) ∂P) +
          ∫⁻ ω in {ω | G ω < 0 ∧ m < G ω + ξ ω}, ENNReal.ofReal (-G ω) ∂P := by
        rw [lintegral_indicator h_neg_ms]
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨h_pos_int,
      lintegral_ofReal_neg_goal_lt_top hG hξ hs hξ_right m⟩

/-- Theorem 4.1 in the finite-mean regime `0 < γ < 1`, `s > 0`. -/
theorem thm_HTLT_no_goodhart
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G ξ : Ω → ℝ} (hG : Measurable G) (hξ : Measurable ξ)
    {γ s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hs : 0 < s)
    {l : ℝ → ℝ} (hl : ∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1))
    (hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ))
    (hξ_right : HasRightExpTailRate P ξ s) (hξ_left : HasLeftExpTailRate P ξ s) :
    (∃ r : ℝ → ℝ, r =o[atTop] id ∧
      ∀ᶠ m : ℝ in atTop, m + r m ≤ condExpAbove P G (fun ω ↦ G ω + ξ ω) m) ∧
      Tendsto (condExpAbove P G (fun ω ↦ G ω + ξ ω)) atTop atTop ∧
      ¬ WeakGoodhart P G (fun ω ↦ G ω + ξ ω) ∧ ¬ StrongGoodhart P G (fun ω ↦ G ω + ξ ω) := by
  let M := fun ω ↦ G ω + ξ ω
  obtain ⟨h_lim, _⟩ := core_lower_ratio_tendsto_one (P := P) hG hξ hγ0 hs hl hSG hξ_right hξ_left
  obtain ⟨hM_top, hM_ne⟩ := rightEndpoint_map_add_of_heavyTail_lightTail hG hξ hγ0 hs hl hSG hξ_left
  let r : ℝ → ℝ := fun m ↦ lowerNum P G ξ γ s m / upperDen P G ξ γ s m - m
  have hr_o : r =o[atTop] id := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have h_sub_lim : Tendsto (fun m ↦ lowerNum P G ξ γ s m / upperDen P G ξ γ s m / m - 1)
        atTop (𝓝 0) := by
      simpa only [sub_self] using h_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      h_sub_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) hc)] with m hm0 hm
    rw [Real.dist_eq, sub_zero,
      show lowerNum P G ξ γ s m / upperDen P G ξ γ s m / m - 1 = r m / m by
        dsimp only [r]; rw [sub_div, div_self hm0.ne'], abs_div, abs_of_pos hm0,
      div_lt_iff₀ hm0] at hm
    simpa only [Real.norm_eq_abs, id, abs_of_pos hm0] using hm.le
  have h_cond_ge : ∀ᶠ m : ℝ in atTop, m + r m ≤ condExpAbove P G M m := by
    filter_upwards [condExpAboveEReal_lower_ratio hG hξ hγ0 hs hl hSG hξ_right hξ_left,
      integrableOn_heavyGoal_proxy_gt hG hξ hγ0 hγ1 hs hl hSG hξ_right, hM_ne] with m hle hint hne
    rw [condExpAboveEReal_eq_coe hint hne, EReal.coe_le_coe_iff] at hle
    simpa only [r, add_sub_cancel] using hle
  have h_tend_top : Tendsto (condExpAbove P G M) atTop atTop := by
    have h_half : ∀ᶠ m : ℝ in atTop, (1 / 2 : ℝ) * m ≤ condExpAbove P G M m := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hr_o.bound (by norm_num : (0 : ℝ) < 1 / 2),
        h_cond_ge] with m hm0 hb hge
      rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos hm0] at hb
      linarith only [neg_le_of_abs_le hb, hge]
    exact tendsto_atTop_mono' atTop h_half
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨⟨r, hr_o, h_cond_ge⟩, h_tend_top, ?_, ?_⟩
  · intro hw; rw [weakGoodhart_iff_of_rightEndpoint_eq_top hM_top] at hw
    obtain ⟨L, _, _, m₀, _, hle⟩ := hw
    obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (h_tend_top.eventually_ge_atTop (L + 1))
    linarith only [hm₁ (max (m₀ + 1) m₁) (le_max_right _ _),
      hle (max (m₀ + 1) m₁) (lt_of_lt_of_le (lt_add_one m₀) (le_max_left _ _))]
  · intro hs'; rw [strongGoodhart_iff, rightEndpointLeftFilter_of_eq_top hM_top] at hs'
    have h_ereal_top : Tendsto (fun m : ℝ ↦ (condExpAbove P G M m : EReal)) atTop (𝓝 ⊤) :=
      EReal.tendsto_nhds_top_iff_real.mpr fun x ↦
        (h_tend_top.eventually_gt_atTop x).mono fun _ h ↦ EReal.coe_lt_coe_iff.mpr h
    have _ := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr ‹_›
    obtain ⟨x₀, hx₀⟩ : (P.map G).support.Nonempty := by
      rw [Set.nonempty_iff_ne_empty, ne_eq, Measure.support_eq_empty_iff]
      exact IsProbabilityMeasure.ne_zero (P.map G)
    have hle : leftEndpoint (P.map G) ≤ (x₀ : EReal) := by
      rw [leftEndpoint_def]
      exact sInf_le ⟨x₀, hx₀, rfl⟩
    have hlt : leftEndpoint (P.map G) < ⊤ := hle.trans_lt (EReal.coe_lt_top x₀)
    exact hlt.ne (tendsto_nhds_unique hs' h_ereal_top)

/-- Convenience wrapper for `thm_HTLT_no_goodhart` taking `Asymptotics.IsSlowlyVarying l` and
`IsLightTailedTwoSided P ξ`. -/
theorem thm_HTLT_no_goodhart_of_isSlowlyVarying
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G ξ : Ω → ℝ} (hG : Measurable G) (hξ : Measurable ξ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l)
    (hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ))
    (hξ_light : IsLightTailedTwoSided P ξ) :
    (∃ r : ℝ → ℝ, r =o[atTop] id ∧
      ∀ᶠ m : ℝ in atTop, m + r m ≤ condExpAbove P G (fun ω ↦ G ω + ξ ω) m) ∧
      Tendsto (condExpAbove P G (fun ω ↦ G ω + ξ ω)) atTop atTop ∧
      ¬ WeakGoodhart P G (fun ω ↦ G ω + ξ ω) ∧ ¬ StrongGoodhart P G (fun ω ↦ G ω + ξ ω) := by
  rw [isLightTailedTwoSided_iff] at hξ_light
  obtain ⟨s, hs, hξ_right, hξ_left⟩ := hξ_light
  exact thm_HTLT_no_goodhart hG hξ hγ0 hγ1 hs hl.2 hSG hξ_right hξ_left

end MainTheorems

section WitnessesAndCounterexamples

private lemma ae_paretoMeasure_ge_one (r : ℝ) : ∀ᵐ x : ℝ ∂paretoMeasure 1 r, 1 ≤ x :=
  ae_paretoMeasure_mem_Ici 1 r

private lemma pareto_measureReal_Ioi {r t : ℝ} (hr : 0 < r) (ht : 1 ≤ t) :
    (paretoMeasure 1 r).real (Ioi t) = 1 / t ^ r := by
  have _ := isProbabilityMeasure_paretoMeasure one_pos hr
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_paretoMeasure_eq one_pos hr t,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht)), sub_sub_cancel, one_div,
    Real.inv_rpow (zero_lt_one.trans_le ht).le, inv_eq_one_div]

private lemma integral_id_paretoMeasure_one_two : ∫ x : ℝ, x ∂paretoMeasure 1 2 = 2 := by
  have h := integral_id_paretoMeasure one_pos (by norm_num : (1 : ℝ) < 2)
  norm_num at h
  exact h

private lemma not_integrable_id_paretoMeasure_half :
    ¬ Integrable id (paretoMeasure 1 (1 / 2)) :=
  not_integrable_id_paretoMeasure one_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)

private lemma pareto2_exp1_survival :
    IsProbabilityMeasure ((paretoMeasure 1 2).prod (expMeasure 1)) ∧
      (∀ a > 0, Tendsto (fun t : ℝ ↦ (fun _ : ℝ ↦ (1 : ℝ)) (a * t) /
        (fun _ : ℝ ↦ (1 : ℝ)) t) atTop (𝓝 1)) ∧
      ∀ᶠ t : ℝ in atTop, ((paretoMeasure 1 2).prod (expMeasure 1)).real {ω : ℝ × ℝ | t < ω.1} =
        1 / t ^ (1 / (1 / 2 : ℝ)) := by
  have _ := isProbabilityMeasure_paretoMeasure one_pos (by norm_num : (0 : ℝ) < 2)
  have _ := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  refine ⟨inferInstance, fun _ _ ↦ by simpa only [div_one] using tendsto_const_nhds, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [show {ω : ℝ × ℝ | t < ω.1} = Ioi t ×ˢ univ from by ext; simp, measureReal_prod_prod,
    probReal_univ, mul_one, pareto_measureReal_Ioi (by norm_num) ht]
  norm_num

private lemma not_o_add_le_const (f : ℝ → ℝ) (C : ℝ) (hC : ∀ m ≥ 0, f m ≤ C) :
    ¬ (∃ r : ℝ → ℝ, r =o[atTop] id ∧ ∀ᶠ m : ℝ in atTop, m + r m ≤ f m) := by
  rintro ⟨r, hr, hle⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_ge_atTop (0 : ℝ) |>.and
    ((hr.bound (by norm_num : (0 : ℝ) < 1 / 2)).and hle))
  let m := max M (2 * |C| + 2); obtain ⟨hm0, hrb, hm_le⟩ := hM m (le_max_left _ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg hm0] at hrb
  have h1 : (1 / 2 : ℝ) * m ≤ C := (by linarith only [neg_le_of_abs_le hrb] :
    (1 / 2 : ℝ) * m ≤ m + r m).trans (hm_le.trans (hC m hm0))
  linarith only [h1, le_max_right M (2 * |C| + 2), le_abs_self C]

/-- Non-vacuity witness inhabiting every hypothesis and conclusion of `thm_HTLT_no_goodhart`. -/
theorem exists_thm_HTLT_witness :
    ∃ (P : Measure (ℝ × ℝ)) (G ξ : ℝ × ℝ → ℝ) (γ s : ℝ) (l : ℝ → ℝ),
      IsProbabilityMeasure P ∧ Measurable G ∧ Measurable ξ ∧ 0 < γ ∧ γ < 1 ∧ 0 < s ∧
      (∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1)) ∧
      (∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ)) ∧
      HasRightExpTailRate P ξ s ∧ HasLeftExpTailRate P ξ s ∧
      (∃ r : ℝ → ℝ, r =o[atTop] id ∧
        ∀ᶠ m : ℝ in atTop, m + r m ≤ condExpAbove P G (fun ω ↦ G ω + ξ ω) m) ∧
      Tendsto (condExpAbove P G (fun ω ↦ G ω + ξ ω)) atTop atTop ∧
      ¬ WeakGoodhart P G (fun ω ↦ G ω + ξ ω) ∧ ¬ StrongGoodhart P G (fun ω ↦ G ω + ξ ω) := by
  let P : Measure (ℝ × ℝ) := (paretoMeasure 1 2).prod (expMeasure 1)
  have _ := isProbabilityMeasure_paretoMeasure one_pos (by norm_num : (0 : ℝ) < 2)
  have _ := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨hP, hl, hSG⟩ := pareto2_exp1_survival
  have hξ_right : HasRightExpTailRate P Prod.snd (1 / 2) := by
    rw [hasRightExpTailRate_iff]
    have h_eq : (fun t : ℝ ↦ Real.exp (-(1 / 2) * t)) =ᶠ[atTop]
        fun t : ℝ ↦ P.real {ω : ℝ × ℝ | t < ω.2} / Real.exp (-(1 / 2) * t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [show {ω : ℝ × ℝ | t < ω.2} = univ ×ˢ Ioi t from by ext; simp, measureReal_prod_prod,
        probReal_univ, one_mul, Measure.measureReal_Ioi_eq_one_sub_cdf,
        cdf_expMeasure_eq one_pos t, ite_eq_left_iff.mpr (fun h ↦ absurd ht h), sub_sub_cancel,
        one_mul, show -t = -(1 / 2) * t + -(1 / 2) * t by ring, Real.exp_add,
        mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    exact (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (by norm_num : -(1 / 2 : ℝ) < 0))).congr' h_eq
  have hξ_left : HasLeftExpTailRate P Prod.snd (1 / 2) := by
    rw [hasLeftExpTailRate_iff]
    have h_eq : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[atBot]
        fun t : ℝ ↦ P.real {ω : ℝ × ℝ | ω.2 < t} / Real.exp (-(1 / 2) * |t|) := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      have h0 : (expMeasure 1).real (Iio t) = 0 := le_antisymm
        ((measureReal_mono Iio_subset_Iic_self (measure_ne_top _ _)).trans
          (by rw [← cdf_eq_real, cdf_expMeasure_eq one_pos t,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))]))
        measureReal_nonneg
      rw [show {ω : ℝ × ℝ | ω.2 < t} = univ ×ˢ Iio t from by ext; simp, measureReal_prod_prod,
        h0, mul_zero, zero_div]
    exact tendsto_const_nhds.congr' h_eq
  obtain ⟨h1, h2, h3, h4⟩ := thm_HTLT_no_goodhart measurable_fst measurable_snd
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    hl hSG hξ_right hξ_left
  exact ⟨P, Prod.fst, Prod.snd, 1 / 2, 1 / 2, fun _ ↦ 1, hP, measurable_fst, measurable_snd,
    by norm_num, by norm_num, by norm_num, hl, hSG, hξ_right, hξ_left, h1, h2, h3, h4⟩

/-- Case-1 sharpness counterexample: `s = 0` (`\exists s \in \mathbb{R}` in `results.tex:52`,
`appendix.tex:869`) breaks Theorem 4.1. -/
theorem not_thm_HTLT_of_s_eq_zero :
    ∃ (P : Measure (ℝ × ℝ)) (G ξ : ℝ × ℝ → ℝ) (γ : ℝ) (l : ℝ → ℝ),
      IsProbabilityMeasure P ∧ Measurable G ∧ Measurable ξ ∧ 0 < γ ∧ γ < 1 ∧
      (∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1)) ∧
      (∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ)) ∧
      HasRightExpTailRate P ξ 0 ∧ HasLeftExpTailRate P ξ 0 ∧
      (∀ m ≥ 0, condExpAbove P G (fun ω ↦ G ω + ξ ω) m = 2) ∧
      ¬ (∃ r : ℝ → ℝ, r =o[atTop] id ∧
        ∀ᶠ m : ℝ in atTop, m + r m ≤ condExpAbove P G (fun ω ↦ G ω + ξ ω) m) ∧
      ¬ Tendsto (condExpAbove P G (fun ω ↦ G ω + ξ ω)) atTop atTop := by
  let P : Measure (ℝ × ℝ) := (paretoMeasure 1 2).prod (expMeasure 1)
  have _ := isProbabilityMeasure_paretoMeasure one_pos (by norm_num : (0 : ℝ) < 2)
  have _ := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨hP, hl, hSG⟩ := pareto2_exp1_survival
  let ξ : ℝ × ℝ → ℝ := fun p ↦ p.2 - p.1; have hξ : Measurable ξ :=
    measurable_snd.sub measurable_fst
  have _ := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr hP
  have hξ_right : HasRightExpTailRate P ξ 0 := by
    rw [hasRightExpTailRate_iff, show (fun t : ℝ ↦ P.real {ω | t < ξ ω} / Real.exp (-0 * t)) =
        fun t ↦ 1 - cdf (P.map ξ) t from funext fun t ↦ by
      rw [neg_zero, zero_mul, Real.exp_zero, div_one, ← Measure.measureReal_Ioi_eq_one_sub_cdf,
        map_measureReal_apply hξ measurableSet_Ioi]; rfl]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (μ := P.map ξ))
  have hξ_left : HasLeftExpTailRate P ξ 0 := by
    rw [hasLeftExpTailRate_iff, show (fun t : ℝ ↦ P.real {ω | ξ ω < t} / Real.exp (-0 * |t|)) =
        fun t ↦ P.real {ω | ξ ω < t} from funext fun t ↦ by simp]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_cdf_atBot (μ := P.map ξ)) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun t ↦ ?_)
    calc P.real {ω | ξ ω < t} = (P.map ξ).real (Iio t) := by
          rw [map_measureReal_apply hξ measurableSet_Iio]; rfl
      _ ≤ (P.map ξ).real (Iic t) := measureReal_mono Iio_subset_Iic_self (measure_ne_top _ _)
      _ = cdf (P.map ξ) t := (cdf_eq_real (P.map ξ) t).symm
  have h_const : ∀ m ≥ 0, condExpAbove P Prod.fst (fun ω ↦ ω.1 + ξ ω) m = 2 := by
    intro m hm
    have hmul := measureReal_mul_condExpAbove (P := P) Prod.fst (fun ω ↦ ω.1 + ξ ω) m
    rw [show {ω : ℝ × ℝ | m < ω.1 + ξ ω} = univ ×ˢ Ioi m from by ext ω; simp [ξ]] at hmul
    have h_int : ∫ ω in univ ×ˢ Ioi m, ω.1 ∂P = P.real (univ ×ˢ Ioi m) * 2 := by
      dsimp only [P]
      rw [show (fun ω : ℝ × ℝ ↦ ω.1) = fun ω ↦ (fun x : ℝ ↦ x) ω.1 * (fun _ : ℝ ↦ (1 : ℝ)) ω.2
          from funext fun _ ↦ (mul_one _).symm,
        MeasureTheory.setIntegral_prod_mul (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (1 : ℝ)) univ (Ioi m),
        setIntegral_univ, setIntegral_const, smul_eq_mul, mul_one,
        integral_id_paretoMeasure_one_two, measureReal_prod_prod, probReal_univ, one_mul,
        mul_comm]
    have h_meas_pos : 0 < P.real (univ ×ˢ Ioi m) := by
      rw [measureReal_prod_prod, probReal_univ, one_mul,
        Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_expMeasure_eq one_pos m,
        ite_eq_left_iff.mpr (fun h ↦ absurd hm h), sub_sub_cancel, one_mul]
      exact Real.exp_pos _
    exact mul_left_cancel₀ h_meas_pos.ne' (hmul.trans h_int)
  have h_nlim : ¬ Tendsto (condExpAbove P Prod.fst (fun ω ↦ ω.1 + ξ ω)) atTop atTop := by
    intro ht; obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((ht.eventually_ge_atTop (3 : ℝ)).and (eventually_ge_atTop (0 : ℝ)))
    linarith only [h_const M (hM M le_rfl).2, (hM M le_rfl).1]
  exact ⟨P, Prod.fst, ξ, 1 / 2, fun _ ↦ 1, hP, measurable_fst, hξ, by norm_num, by norm_num, hl,
    hSG, hξ_right, hξ_left, h_const, not_o_add_le_const _ 2 (fun m hm ↦ (h_const m hm).le),
    h_nlim⟩

/-- Sharpness counterexample showing why `γ < 1` is required for Bochner `condExpAbove`:
at `γ = 2 > 1` (`P = paretoMeasure 1 (1 / 2)`, `G = id`, `ξ = 0`, `s = 1`), `G` fails
`IntegrableOn` on `{m < G + ξ}`, so `condExpAbove = 0` while `condExpAboveEReal = ⊤`. -/
theorem not_integrableOn_heavyGoal_of_gamma_gt_one :
    ∃ (P : Measure ℝ) (G ξ : ℝ → ℝ) (γ s : ℝ) (l : ℝ → ℝ),
      IsProbabilityMeasure P ∧ Measurable G ∧ Measurable ξ ∧ 1 < γ ∧ 0 < s ∧
      (∀ a > 0, Tendsto (fun t : ℝ ↦ l (a * t) / l t) atTop (𝓝 1)) ∧
      (∀ᶠ t : ℝ in atTop, P.real {ω | t < G ω} = l t / t ^ (1 / γ)) ∧
      HasRightExpTailRate P ξ s ∧ HasLeftExpTailRate P ξ s ∧
      (∀ m : ℝ, ¬ IntegrableOn G {ω | m < G ω + ξ ω} P) ∧
      (∀ m : ℝ, condExpAbove P G (fun ω ↦ G ω + ξ ω) m = 0) ∧
      (∀ m : ℝ, condExpAboveEReal P G (fun ω ↦ G ω + ξ ω) m = ⊤) := by
  let P : Measure ℝ := paretoMeasure 1 (1 / 2)
  have _ := isProbabilityMeasure_paretoMeasure one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hl : ∀ a > 0, Tendsto (fun t : ℝ ↦ (fun _ : ℝ ↦ (1 : ℝ)) (a * t) /
      (fun _ : ℝ ↦ (1 : ℝ)) t) atTop (𝓝 1) := fun _ _ ↦ by
    simpa only [div_one] using tendsto_const_nhds
  have hSG : ∀ᶠ t : ℝ in atTop, P.real {ω | t < id ω} = 1 / t ^ (1 / (2 : ℝ)) :=
    (eventually_ge_atTop (1 : ℝ)).mono fun _ ht ↦ pareto_measureReal_Ioi (by norm_num) ht
  have hξ_right : HasRightExpTailRate P (0 : ℝ → ℝ) 1 := by
    rw [hasRightExpTailRate_iff]
    have h_eq : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[atTop]
        fun t : ℝ ↦ P.real {ω : ℝ | t < (0 : ℝ → ℝ) ω} / Real.exp (-1 * t) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h_empty : {ω : ℝ | t < (0 : ℝ → ℝ) ω} = ∅ := by ext x; simp [not_lt.mpr ht.le]
      rw [h_empty, measureReal_empty, zero_div]
    exact tendsto_const_nhds.congr' h_eq
  have hξ_left : HasLeftExpTailRate P (0 : ℝ → ℝ) 1 := by
    rw [hasLeftExpTailRate_iff]
    have h_eq : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[atBot]
        fun t : ℝ ↦ P.real {ω : ℝ | (0 : ℝ → ℝ) ω < t} / Real.exp (-1 * |t|) := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      have h_empty : {ω : ℝ | (0 : ℝ → ℝ) ω < t} = ∅ := by ext x; simp [not_lt.mpr ht.le]
      rw [h_empty, measureReal_empty, zero_div]
    exact tendsto_const_nhds.congr' h_eq
  have h_not_int : ∀ m : ℝ, ¬ IntegrableOn id {ω | m < id ω + (0 : ℝ → ℝ) ω} P := by
    intro m hint
    rw [show {ω : ℝ | m < id ω + (0 : ℝ → ℝ) ω} = Ioi m from by ext x; simp] at hint
    have h_bd : IntegrableOn id (Iic m) P := by
      refine Integrable.mono' (integrable_const (max 1 |m|))
        measurable_id.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic,
        ae_mono Measure.restrict_le_self (ae_paretoMeasure_ge_one (1 / 2))] with x hx h1
      dsimp only [id]
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith only [h1] : (0 : ℝ) ≤ x)]
      exact le_max_of_le_right (hx.trans (le_abs_self m))
    exact not_integrable_id_paretoMeasure_half
      (integrableOn_univ.mp (by rw [← Iic_union_Ioi (a := m)]; exact h_bd.union hint))
  have hm_pos : ∀ m : ℝ, 0 < P.real {ω | m < id ω + (0 : ℝ → ℝ) ω} := fun m ↦ by
    rw [show {ω : ℝ | m < id ω + (0 : ℝ → ℝ) ω} = Ioi m from by ext x; simp]
    have ht : 0 < P.real (Ioi (max 1 m)) := by
      rw [pareto_measureReal_Ioi (by norm_num) (le_max_left 1 m)]; positivity
    exact ht.trans_le (measureReal_mono (Ioi_subset_Ioi (le_max_right 1 m)) (measure_ne_top P _))
  have h_cond_zero : ∀ m : ℝ, condExpAbove P id (fun ω ↦ id ω + (0 : ℝ → ℝ) ω) m = 0 := fun m ↦
    mul_left_cancel₀ (hm_pos m).ne' <|
      (measureReal_mul_condExpAbove (P := P) id _ m).trans <|
        (integral_undef (h_not_int m)).trans (mul_zero _).symm
  have h_cond_ereal : ∀ m : ℝ, condExpAboveEReal P id (fun ω ↦ id ω + (0 : ℝ → ℝ) ω) m = ⊤ := by
    intro m
    have hae : ∀ᵐ x ∂P.restrict {ω | m < id ω + (0 : ℝ → ℝ) ω}, 1 ≤ x :=
      ae_mono Measure.restrict_le_self (ae_paretoMeasure_ge_one (1 / 2))
    have h_neg_zero : ∫⁻ x in {ω | m < id ω + (0 : ℝ → ℝ) ω}, ENNReal.ofReal (-id x) ∂P = 0 := by
      rw [← lintegral_zero (μ := P.restrict {ω | m < id ω + (0 : ℝ → ℝ) ω})]
      exact lintegral_congr_ae (hae.mono fun x hx ↦ by
        simp [ENNReal.ofReal_of_nonpos (by linarith only [hx] : -x ≤ 0)])
    have h_pos_top : ∫⁻ x in {ω | m < id ω + (0 : ℝ → ℝ) ω}, ENNReal.ofReal (id x) ∂P = ⊤ := by
      by_contra hne
      apply h_not_int m ⟨measurable_id.aestronglyMeasurable.restrict, ?_⟩
      rw [HasFiniteIntegral]
      have h_eq :
          ∫⁻ x in {ω | m < id ω + (0 : ℝ → ℝ) ω}, ‖id x‖ₑ ∂P =
            ∫⁻ x in {ω | m < id ω + (0 : ℝ → ℝ) ω}, ENNReal.ofReal (id x) ∂P :=
        lintegral_congr_ae (hae.mono fun x hx ↦ by
          dsimp only [id]
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by linarith only [hx] : (0 : ℝ) ≤ x)])
      rw [h_eq]
      exact lt_top_iff_ne_top.mpr hne
    rw [condExpAboveEReal_def, h_pos_top, h_neg_zero]
    change (⊤ - (0 : EReal)) / (P {ω | m < id ω + (0 : ℝ → ℝ) ω}).toEReal = ⊤
    rw [sub_zero, ennreal_toEReal_eq_coe_toReal (measure_ne_top P _), ← Measure.real_def,
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr (hm_pos m)) (EReal.coe_ne_top _)]
  exact ⟨P, id, 0, 2, 1, fun _ ↦ 1, inferInstance, measurable_id, measurable_zero, by norm_num,
    by norm_num, hl, hSG, hξ_right, hξ_left, h_not_int, h_cond_zero, h_cond_ereal⟩

end WitnessesAndCounterexamples

end Papers.arxiv_2505_23445

end
