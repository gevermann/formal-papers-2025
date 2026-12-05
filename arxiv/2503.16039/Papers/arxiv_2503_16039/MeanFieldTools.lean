module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16039.MeanFieldWealthIdentity

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableIntegral
import Papers.arxiv_2503_16039.MeyerMarket
import Papers.arxiv_2503_16039.MultiAgentPeerLevy

/-!
# Mean-Field Technical Tools and Dominating Jump-Utility Bounds

Section 3.2 of arXiv:2503.16039 (Bank & Sedrakjan):

* Pointwise good type set `exists_goodMFTypeSet` (`(T₁)–(T₆)`).
* Interval endpoints `mfBarPhiLeft`, `mfBarPhiRight`, and uniform jump return lower bound
  `mfBarPhi_jump_lower_bound`.
* Mean-field technical tools `mf_tools_strategy_bound`, `mf_tools_meanJump_lower`,
  `mf_tools_meanJump_majorant`, `mf_env_utility_majorant`, and `mf_tools_utility_majorant`
  (`\label{lemma:mf_tools}` with repaired `(iv)`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

/-! ### 1. Pointwise Good Type Set and Mean-Field Technical Tools (`lemma:mf_tools`) -/

private lemma integrable_rpow_of_nonneg_of_le_const {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [IsFiniteMeasure ν] {η : E → ℝ} (hη : Measurable η)
    (hnn : NonnegJumpCond ν η) {M_η : ℝ} (hle : ∀ᵐ e ∂ν, η e ≤ M_η) {p : ℝ} (hp : 0 < p) :
    Integrable (fun e ↦ (1 + η e) ^ p) ν := by
  have hge : ∀ᵐ e ∂ν, -1 ≤ η e := by
    rw [ae_iff]; simpa only [not_le] using (nonnegJumpCond_iff ν η).mp hnn
  refine (integrable_const ((1 + max 0 M_η) ^ p)).mono'
    ((measurable_const.add hη).pow_const p).stronglyMeasurable.aestronglyMeasurable ?_
  filter_upwards [hge, hle] with e he1 heM
  have h0 : 0 ≤ 1 + η e := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 p)]
  exact Real.rpow_le_rpow h0 (by linarith [le_max_right (0 : ℝ) M_η]) hp.le

private lemma mf_pointwise_jump_lower_of_mem_Icc {E : Type*} [MeasurableSpace E]
    (ν : Measure E) {η ζ : E → ℝ} {K : ℝ → Measure E} {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    {z y φ : ℝ} (hy_low : etaUnder ν η ζ K z ≤ (y : EReal))
    (hy_high : (y : EReal) ≤ etaOver ν η ζ K z)
    (hφ : φ ∈ Set.Icc (-(1 - a) * erealInvReal (etaOver ν η ζ K z))
      (-(1 - b) * erealInvReal (etaUnder ν η ζ K z))) : min a b ≤ 1 + φ * y := by
  have h1b : 0 ≤ 1 - b := sub_nonneg.mpr hb1
  obtain ⟨hφl, hφu⟩ := hφ
  rcases lt_trichotomy 0 y with hy_pos | rfl | hy_neg
  · have h_over_pos : 0 < etaOver ν η ζ K z := lt_of_lt_of_le (EReal.coe_pos.mpr hy_pos) hy_high
    induction ho : etaOver ν η ζ K z using EReal.rec with
    | bot => rw [ho] at h_over_pos; exact absurd h_over_pos (not_lt_of_ge bot_le)
    | top =>
      have hxl : 0 ≤ φ := by simpa [ho] using hφl
      exact ((min_le_left a b).trans ha1).trans (le_add_of_nonneg_right (mul_nonneg hxl hy_pos.le))
    | coe u_r =>
      rw [ho] at h_over_pos hy_high hφl
      have hu_pos : 0 < u_r := EReal.coe_pos.mp h_over_pos
      have hyu : y ≤ u_r := EReal.coe_le_coe_iff.mp hy_high
      simp only [erealInvReal_coe] at hφl
      have h1 : -(1 - a) = (-(1 - a) * u_r⁻¹) * u_r := by field_simp [hu_pos.ne']
      have hmul : -(1 - a) ≤ φ * y := by
        by_cases hφ0 : 0 ≤ φ
        · nlinarith [mul_le_mul_of_nonneg_right hφl hu_pos.le,
            mul_le_mul_of_nonneg_left (hy_pos.le.trans hyu) hφ0]
        · push Not at hφ0; nlinarith [mul_nonpos_of_nonpos_of_nonneg hφ0.le hy_pos.le]
      linarith [min_le_left a b]
  · simp [(min_le_left a b).trans ha1]
  · have h_under_neg : etaUnder ν η ζ K z < 0 := lt_of_le_of_lt hy_low (EReal.coe_neg'.mpr hy_neg)
    induction hu : etaUnder ν η ζ K z using EReal.rec with
    | bot =>
      have hxu : φ ≤ 0 := by simpa [hu] using hφu
      exact ((min_le_left a b).trans ha1).trans
        (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hxu hy_neg.le))
    | top => rw [hu] at h_under_neg; exact absurd h_under_neg (not_lt_of_ge le_top)
    | coe l_r =>
      rw [hu] at h_under_neg hy_low hφu
      have hl_neg : l_r < 0 := EReal.coe_neg'.mp h_under_neg
      have hly : l_r ≤ y := EReal.coe_le_coe_iff.mp hy_low
      simp only [erealInvReal_coe] at hφu
      have hφ_le : φ ≤ (1 - b) * (-l_r)⁻¹ := by
        have : -(1 - b) * l_r⁻¹ = (1 - b) * (-l_r)⁻¹ := by rw [inv_neg]; ring
        rwa [this] at hφu
      have hmul : -(1 - b) ≤ φ * y := by
        by_cases hφ0 : φ ≤ 0
        · nlinarith [mul_nonneg_of_nonpos_of_nonpos hφ0 hy_neg.le]
        · push Not at hφ0
          have h1 : φ * (-y) ≤ (1 - b) * (-l_r)⁻¹ * (-l_r) := mul_le_mul hφ_le (by linarith)
            (by linarith) (mul_nonneg h1b (inv_pos.mpr (neg_pos.mpr hl_neg)).le)
          have h2 : (1 - b) * (-l_r)⁻¹ * (-l_r) = 1 - b := by field_simp [hl_neg.ne]
          linarith
      linarith [min_le_right a b]

section GoodTypeSet

variable {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

/-- Pointwise type admissibility predicate combining `(T₁)–(T₆)` on `t : T`. -/
def IsGoodMFType (ν : Measure E) [IsFiniteMeasure ν] (τ : T → InvestorType E)
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (M c₀ : ℝ) (t : T) : Prop :=
  NonnegJumpCond ν (τ t).η ∧
  (∀ z ∈ Set.range (τ t).ζ \ {0}, mfEtaUnder ν τ hη hζ t z < 0 ∧ 0 < mfEtaOver ν τ hη hζ t z) ∧
  NoArbitrageJumpCond ν (τ t).η (τ t).ζ (fun z' ↦ mfTypeKernel ν τ hη hζ (t, z')) ∧
  (Set.range (τ t).ζ).Finite ∧
  |(τ t).r| + |(τ t).κ| + (τ t).σ + (τ t).σ₀ + (τ t).α ≤ M ∧
  (∀ z : ℝ, (c₀ : EReal) ≤ mfEtaOver ν τ hη hζ t z ∧
    mfEtaUnder ν τ hη hζ t z ≤ ((-c₀ : ℝ) : EReal)) ∧
  (∀ p : ℝ, 0 < p → Integrable (fun e ↦ (1 + (τ t).η e) ^ p) ν)

@[simp]
theorem isGoodMFType_iff (ν : Measure E) [IsFiniteMeasure ν] (τ : T → InvestorType E)
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (M c₀ : ℝ) (t : T) :
    IsGoodMFType ν τ hη hζ M c₀ t ↔
      NonnegJumpCond ν (τ t).η ∧
      (∀ z ∈ Set.range (τ t).ζ \ {0},
        mfEtaUnder ν τ hη hζ t z < 0 ∧ 0 < mfEtaOver ν τ hη hζ t z) ∧
      NoArbitrageJumpCond ν (τ t).η (τ t).ζ (fun z' ↦ mfTypeKernel ν τ hη hζ (t, z')) ∧
      (Set.range (τ t).ζ).Finite ∧
      |(τ t).r| + |(τ t).κ| + (τ t).σ + (τ t).σ₀ + (τ t).α ≤ M ∧
      (∀ z : ℝ, (c₀ : EReal) ≤ mfEtaOver ν τ hη hζ t z ∧
        mfEtaUnder ν τ hη hζ t z ≤ ((-c₀ : ℝ) : EReal)) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun e ↦ (1 + (τ t).η e) ^ p) ν) := Iff.rfl

/-- Construct a measurable full-`𝕋`-measure subset `goodT ⊆ T` on which `(T₁)–(T₆)` hold
pointwise (`IsGoodMFType`). -/
theorem exists_goodMFTypeSet {𝕋 : Measure T} {ν : Measure E}
    [IsFiniteMeasure ν] {τ : T → InvestorType E}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 ν τ hη hζ) :
    ∃ (goodT : Set T) (M c₀ : ℝ), MeasurableSet goodT ∧ 𝕋 goodTᶜ = 0 ∧ 0 < c₀ ∧
      ∀ t ∈ goodT, IsGoodMFType ν τ hη hζ M c₀ t := by
  have hadm' := (isAdmissibleMFTypeDist_iff 𝕋 ν τ hη hζ).mp hadm
  obtain ⟨M, hM_ae⟩ := hadm'.2.2.2.1.1
  obtain ⟨c₀, hc₀_pos, hc₀_ae⟩ := hadm'.2.2.2.2.1
  have h_ae_int : ∀ᵐ t ∂𝕋, ∀ p : ℝ, 0 < p → Integrable (fun e ↦ (1 + (τ t).η e) ^ p) ν := by
    by_cases hfin : HasFiniteMeasureSupport 𝕋
    · obtain ⟨S, hS, hS_mom⟩ := hadm'.2.2.2.2.2.1 hfin
      exact (ae_iff.mpr hS).mono fun t ht ↦ hS_mom t ht
    · obtain ⟨M_η, hM_η⟩ := hadm'.2.2.2.2.2.2 hfin
      have hm_le : MeasurableSet {q : T × E | (τ q.1).η q.2 ≤ M_η} :=
        measurableSet_le hη measurable_const
      rw [Measure.ae_prod_iff_ae_ae hm_le] at hM_η
      filter_upwards [hadm'.1, hM_η] with t hnn hle p hp
      exact integrable_rpow_of_nonneg_of_le_const (τ t).η_meas hnn hle hp
  have h_ae_good : ∀ᵐ t ∂𝕋, IsGoodMFType ν τ hη hζ M c₀ t := by
    filter_upwards [hadm'.1, hadm'.2.1, hadm.ae_noArbitrageJumpCond, hadm'.2.2.1, hM_ae,
      hc₀_ae, h_ae_int] with t h1 h2 hna h3 h4 h5 h6
    exact ⟨h1, h2, hna, h3, h4, h5, h6⟩
  let Bad : Set T := toMeasurable 𝕋 {t | ¬ IsGoodMFType ν τ hη hζ M c₀ t}
  refine ⟨Badᶜ, M, c₀, (measurableSet_toMeasurable 𝕋 _).compl, ?_, hc₀_pos, fun t ht ↦ ?_⟩
  · rw [compl_compl]; exact (measure_toMeasurable _).trans (ae_iff.mp h_ae_good)
  · by_contra hnot; exact ht (subset_toMeasurable 𝕋 _ hnot)

/-- Left endpoint of `mfBarPhi`. -/
def mfBarPhiLeft (𝕋 : Measure T) (ν : Measure E) [IsFiniteMeasure ν] (τ : T → InvestorType E)
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (aFin : T → ℝ) (aInf : ℝ) (t : T)
    (z : ℝ) : ℝ := by
  classical exact -(1 - if HasFiniteMeasureSupport 𝕋 then aFin t else aInf) *
    erealInvReal (mfEtaOver ν τ hη hζ t z)

/-- Right endpoint of `mfBarPhi`. -/
def mfBarPhiRight (𝕋 : Measure T) (ν : Measure E) [IsFiniteMeasure ν] (τ : T → InvestorType E)
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (bFin : T → ℝ) (bInf : ℝ) (t : T)
    (z : ℝ) : ℝ := by
  classical exact -(1 - if HasFiniteMeasureSupport 𝕋 then bFin t else bInf) *
    erealInvReal (mfEtaUnder ν τ hη hζ t z)

theorem mfBarPhiLeft_def (𝕋 : Measure T) (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (aFin : T → ℝ) (aInf : ℝ) (t : T)
    (z : ℝ) : mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf t z = by
      classical exact -(1 - if HasFiniteMeasureSupport 𝕋 then aFin t else aInf) *
        erealInvReal (mfEtaOver ν τ hη hζ t z) := by rfl

theorem mfBarPhiRight_def (𝕋 : Measure T) (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (bFin : T → ℝ) (bInf : ℝ) (t : T)
    (z : ℝ) : mfBarPhiRight 𝕋 ν τ hη hζ bFin bInf t z = by
      classical exact -(1 - if HasFiniteMeasureSupport 𝕋 then bFin t else bInf) *
        erealInvReal (mfEtaUnder ν τ hη hζ t z) := by rfl

theorem mfBarPhi_eq_Icc (𝕋 : Measure T) (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (aFin bFin : T → ℝ) (aInf bInf : ℝ)
    (t : T) (z : ℝ) : mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t z =
      Set.Icc (mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf t z)
        (mfBarPhiRight 𝕋 ν τ hη hζ bFin bInf t z) := by
  classical
  by_cases hfin : HasFiniteMeasureSupport 𝕋
  · rw [mfBarPhi_of_hasFiniteMeasureSupport hfin, mfBarPhiFinite_def,
      mfBarPhiLeft_def, mfBarPhiRight_def]; simp only [hfin, ↓reduceIte]
  · rw [mfBarPhi_of_not_hasFiniteMeasureSupport hfin, mfBarPhiInfinite_def,
      mfBarPhiLeft_def, mfBarPhiRight_def]; simp only [hfin, ↓reduceIte]

theorem measurable_uncurry_mfBarPhiLeft (𝕋 : Measure T) (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) {aFin : T → ℝ} (haFin : Measurable aFin)
    (aInf : ℝ) : Measurable (Function.uncurry (mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf)) := by
  have hinv := measurable_erealInvReal.comp (measurable_uncurry_mfEtaOver ν τ hη hζ)
  by_cases hfin : HasFiniteMeasureSupport 𝕋
  · rw [show Function.uncurry (mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf) = fun q : T × ℝ ↦
        -(1 - aFin q.1) * (erealInvReal ∘ Function.uncurry (mfEtaOver ν τ hη hζ)) q from by
      funext ⟨t, z⟩; simp only [Function.uncurry_apply_pair, Function.comp_apply, mfBarPhiLeft_def]
      exact congrArg (fun x ↦ -(1 - x) * _) (ite_eq_left hfin)]
    exact ((measurable_const.sub (haFin.comp measurable_fst)).neg).mul hinv
  · rw [show Function.uncurry (mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf) = fun q : T × ℝ ↦
        -(1 - aInf) * (erealInvReal ∘ Function.uncurry (mfEtaOver ν τ hη hζ)) q from by
      funext ⟨t, z⟩; simp only [Function.uncurry_apply_pair, Function.comp_apply, mfBarPhiLeft_def]
      exact congrArg (fun x ↦ -(1 - x) * _) (ite_eq_right hfin)]
    exact measurable_const.mul hinv

theorem measurable_uncurry_mfBarPhiRight (𝕋 : Measure T) (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) {bFin : T → ℝ} (hbFin : Measurable bFin)
    (bInf : ℝ) : Measurable (Function.uncurry (mfBarPhiRight 𝕋 ν τ hη hζ bFin bInf)) := by
  have hinv := measurable_erealInvReal.comp (measurable_uncurry_mfEtaUnder ν τ hη hζ)
  by_cases hfin : HasFiniteMeasureSupport 𝕋
  · rw [show Function.uncurry (mfBarPhiRight 𝕋 ν τ hη hζ bFin bInf) = fun q : T × ℝ ↦
        -(1 - bFin q.1) * (erealInvReal ∘ Function.uncurry (mfEtaUnder ν τ hη hζ)) q from by
      funext ⟨t, z⟩; simp only [Function.uncurry_apply_pair, Function.comp_apply, mfBarPhiRight_def]
      exact congrArg (fun x ↦ -(1 - x) * _) (ite_eq_left hfin)]
    exact ((measurable_const.sub (hbFin.comp measurable_fst)).neg).mul hinv
  · rw [show Function.uncurry (mfBarPhiRight 𝕋 ν τ hη hζ bFin bInf) = fun q : T × ℝ ↦
        -(1 - bInf) * (erealInvReal ∘ Function.uncurry (mfEtaUnder ν τ hη hζ)) q from by
      funext ⟨t, z⟩; simp only [Function.uncurry_apply_pair, Function.comp_apply, mfBarPhiRight_def]
      exact congrArg (fun x ↦ -(1 - x) * _) (ite_eq_right hfin)]
    exact measurable_const.mul hinv

theorem zero_mem_mfBarPhi_of_c0 {𝕋 : Measure T} {ν : Measure E} [IsFiniteMeasure ν]
    {τ : T → InvestorType E} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {t : T} {z : ℝ} (h_over : (c₀ : EReal) ≤ mfEtaOver ν τ hη hζ t z)
    (h_under : mfEtaUnder ν τ hη hζ t z ≤ ((-c₀ : ℝ) : EReal)) :
    (0 : ℝ) ∈ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t z := by
  have hl0 : 0 ≤ erealInvReal (mfEtaOver ν τ hη hζ t z) := by
    induction ho : mfEtaOver ν τ hη hζ t z using EReal.rec with
    | bot => rw [ho] at h_over; exact absurd h_over (EReal.bot_lt_coe c₀).not_ge
    | top => simp
    | coe r =>
      rw [ho, EReal.coe_le_coe_iff] at h_over; simp [inv_nonneg.mpr (hc₀.le.trans h_over)]
  have hu0 : erealInvReal (mfEtaUnder ν τ hη hζ t z) ≤ 0 := by
    induction hu : mfEtaUnder ν τ hη hζ t z using EReal.rec with
    | bot => simp
    | top => rw [hu] at h_under; exact absurd h_under (EReal.coe_lt_top (-c₀)).not_ge
    | coe r =>
      rw [hu, EReal.coe_le_coe_iff] at h_under; simp only [erealInvReal_coe]
      exact inv_nonpos.mpr (by linarith)
  by_cases hfin : HasFiniteMeasureSupport 𝕋
  · rw [mfBarPhi_of_hasFiniteMeasureSupport hfin, mfBarPhiFinite_def, Set.mem_Icc]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (haFin t).2)) hl0,
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr (hbFin t).2)) hu0⟩
  · rw [mfBarPhi_of_not_hasFiniteMeasureSupport hfin, mfBarPhiInfinite_def, Set.mem_Icc]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr haInf.2)) hl0,
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr hbInf.2)) hu0⟩

theorem mfBarPhi_Icc_of_nonempty {𝕋 : Measure T} {ν : Measure E} [IsFiniteMeasure ν]
    {τ : T → InvestorType E} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    {t : T} {z : ℝ} (hne : (mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t z).Nonempty) :
    mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf t z ≤ mfBarPhiRight 𝕋 ν τ hη hζ bFin bInf t z := by
  rw [mfBarPhi_eq_Icc] at hne; exact nonempty_Icc.mp hne

/-- Uniform-in-`φ` jump factor lower bound on `{ζ^t = 0}` and active `mfTypeKernel (t, z)`. -/
theorem mfBarPhi_jump_lower_bound {𝕋 : Measure T} {ν : Measure E} [IsFiniteMeasure ν]
    {τ : T → InvestorType E} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) (t : T) :
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      (∀ᵐ e ∂(ν.restrict {e | (τ t).ζ e = 0}), ∀ φ ∈ barPhi t 0, δ₀ ≤ 1 + φ * (τ t).η e) ∧
      (∀ z : ℝ, z ≠ 0 → 0 < ν {e | (τ t).ζ e = z} →
        ∀ᵐ e ∂(mfTypeKernel ν τ hη hζ (t, z)), ∀ φ ∈ barPhi t z, δ₀ ≤ 1 + φ * (τ t).η e) := by
  classical
  let K := fun z' ↦ mfTypeKernel ν τ hη hζ (t, z')
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  let a : ℝ := if HasFiniteMeasureSupport 𝕋 then aFin t else aInf
  let b : ℝ := if HasFiniteMeasureSupport 𝕋 then bFin t else bInf
  have ha : 0 < a ∧ a ≤ 1 := by dsimp only [a]; split_ifs <;> [exact haFin t; exact haInf]
  have hb : 0 < b ∧ b ≤ 1 := by dsimp only [b]; split_ifs <;> [exact hbFin t; exact hbInf]
  have hmem_Icc (z φ : ℝ) (hφ : φ ∈ barPhi t z) :
      φ ∈ Set.Icc (-(1 - a) * erealInvReal (etaOver ν (τ t).η (τ t).ζ K z))
        (-(1 - b) * erealInvReal (etaUnder ν (τ t).η (τ t).ζ K z)) := by
    dsimp only [barPhi] at hφ
    by_cases hfin : HasFiniteMeasureSupport 𝕋
    · rw [mfBarPhi_of_hasFiniteMeasureSupport hfin, mfBarPhiFinite_def,
        mfEtaOver_def, mfEtaUnder_def] at hφ
      simpa only [a, b, hfin, ↓reduceIte] using hφ
    · rw [mfBarPhi_of_not_hasFiniteMeasureSupport hfin, mfBarPhiInfinite_def,
        mfEtaOver_def, mfEtaUnder_def] at hφ
      simpa only [a, b, hfin, ↓reduceIte] using hφ
  refine ⟨min a b, lt_min ha.1 hb.1, (min_le_left _ _).trans ha.2, ?_, ?_⟩
  · have hinf0 : ∀ᵐ e ∂(ν.restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0}),
        etaUnder ν (τ t).η (τ t).ζ K 0 ≤ ((τ t).η e : EReal) := by
      rw [etaUnder_zero, jumpEssInf_def]; exact ae_essInf_le (f := fun e ↦ ((τ t).η e : EReal))
    have hsup0 : ∀ᵐ e ∂(ν.restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0}),
        ((τ t).η e : EReal) ≤ etaOver ν (τ t).η (τ t).ζ K 0 := by
      rw [etaOver_zero, jumpEssSup_def]; exact ae_le_essSup (f := fun e ↦ ((τ t).η e : EReal))
    have hres := (ae_restrict_iff' (((τ t).ζ_meas (measurableSet_singleton 0)).inter
      ((τ t).η_meas (measurableSet_singleton 0).compl))).mp (hinf0.and hsup0)
    refine (ae_restrict_iff' ((τ t).ζ_meas (measurableSet_singleton 0))).mpr ?_
    filter_upwards [hres] with e he hζ0 φ hφ
    by_cases hη0 : (τ t).η e = 0
    · simp [hη0, (min_le_left a b).trans ha.2]
    · obtain ⟨hl, hu⟩ := he ⟨hζ0, hη0⟩
      exact mf_pointwise_jump_lower_of_mem_Icc ν ha.2 hb.2 hl hu (hmem_Icc 0 φ hφ)
  · intro z hz _
    have hinfz : ∀ᵐ e ∂(K z), etaUnder ν (τ t).η (τ t).ζ K z ≤ ((τ t).η e : EReal) := by
      rw [etaUnder_of_ne_zero _ _ _ _ hz, jumpEssInf_def]
      exact ae_essInf_le (f := fun e ↦ ((τ t).η e : EReal))
    have hsupz : ∀ᵐ e ∂(K z), ((τ t).η e : EReal) ≤ etaOver ν (τ t).η (τ t).ζ K z := by
      rw [etaOver_of_ne_zero _ _ _ _ hz, jumpEssSup_def]
      exact ae_le_essSup (f := fun e ↦ ((τ t).η e : EReal))
    filter_upwards [hinfz, hsupz] with e hl hu φ hφ
    exact mf_pointwise_jump_lower_of_mem_Icc ν ha.2 hb.2 hl hu (hmem_Icc z φ hφ)

/-- **Lemma `lemma:mf_tools` `(i)`**: signal-driven strategies are uniformly bounded in `(t, z)`. -/
theorem mf_tools_strategy_bound {𝕋 : Measure T} {ν : Measure E} [IsFiniteMeasure ν]
    {τ : T → InvestorType E} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 ν τ hη hζ) {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ π : T → ℝ → ℝ,
      IsSignalDrivenMFStrategy (mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf) π →
      ∀ᵐ t ∂𝕋, ∀ z : ℝ, |π t z| ≤ C := by
  obtain ⟨c₀, hc₀_pos, hc₀_ae⟩ :=
    ((isAdmissibleMFTypeDist_iff 𝕋 ν τ hη hζ).mp hadm).2.2.2.2.1
  refine ⟨c₀⁻¹, inv_pos.mpr hc₀_pos, fun π hπ ↦ ?_⟩
  have hπ' := (isSignalDrivenMFStrategy_iff _ π).mp hπ
  exact hc₀_ae.mono fun t ht z ↦ abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀_pos ht (hπ'.2 t z)

private lemma integrable_mfEta_pos_part {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {ν : Measure E}
    [IsFiniteMeasure ν] {τ : T → InvestorType E}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 ν τ hη hζ) :
    Integrable (fun q : T × E ↦ max 0 ((τ q.1).η q.2)) (𝕋.prod ν) := by
  have hadm' := (isAdmissibleMFTypeDist_iff 𝕋 ν τ hη hζ).mp hadm
  by_cases hfin : HasFiniteMeasureSupport 𝕋
  · obtain ⟨S, hS, hS_mom⟩ := hadm'.2.2.2.2.2.1 hfin
    have h_slice : ∀ᵐ t₀ ∂𝕋, Integrable (fun e ↦ max 0 ((τ t₀).η e)) ν := by
      filter_upwards [ae_iff.mpr hS, hadm'.1] with t₀ htS hnn_t
      have h1 : Integrable (fun e ↦ 1 + (τ t₀).η e) ν := by simpa using hS_mom t₀ htS 1 zero_lt_one
      refine h1.mono' (measurable_const.max (τ t₀).η_meas).aestronglyMeasurable ?_
      have h_ge : ∀ᵐ e ∂ν, -1 ≤ (τ t₀).η e := by
        rw [ae_iff]; simpa only [not_le] using (nonnegJumpCond_iff ν (τ t₀).η).mp hnn_t
      filter_upwards [h_ge] with e he1
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (by linarith) (by linarith)
    let B_S : ℝ := ∑ t₀ ∈ S, ∫ e, max 0 ((τ t₀).η e) ∂ν
    rw [show (fun q : T × E ↦ max 0 ((τ q.1).η q.2)) =
          fun q ↦ max 0 (Function.uncurry (fun t ↦ (τ t).η) q) from rfl,
      integrable_prod_iff (measurable_const.max hη).aestronglyMeasurable]
    refine ⟨h_slice, Integrable.of_bound
      ((measurable_const.max hη).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable)
      B_S ?_⟩
    filter_upwards [ae_iff.mpr hS] with t₀ htS
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    change (∫ e, ‖max 0 ((τ t₀).η e)‖ ∂ν) ≤ B_S
    rw [integral_congr_ae (ae_of_all ν fun e ↦ Real.norm_of_nonneg (le_max_left _ _))]
    exact Finset.single_le_sum
      (fun u _ ↦ integral_nonneg fun e ↦ le_max_left (0 : ℝ) ((τ u).η e)) htS
  · obtain ⟨M_η, hM_η⟩ := hadm'.2.2.2.2.2.2 hfin
    refine Integrable.of_bound (measurable_const.max hη).aestronglyMeasurable (max 0 M_η) ?_
    filter_upwards [hM_η] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]; exact max_le_max_left 0 hq

end GoodTypeSet

private lemma measurable_mfJumpArg_prod {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] {τ : T → InvestorType (Ec × Ei)}
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    {π : T → ℝ → ℝ} (hπ : Measurable (Function.uncurry π)) :
    Measurable (fun q : T × (Ec × Ei) ↦ 1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2) :=
  measurable_const.add ((hπ.comp (measurable_fst.prodMk hζ)).mul hη)

private lemma measurable_mfJumpArg_swap {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] {τ : T → InvestorType (Ec × Ei)}
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    {π : T → ℝ → ℝ} (hπ : Measurable (Function.uncurry π)) :
    Measurable (fun q : Ec × (T × Ei) ↦
      1 + π q.2.1 ((τ q.2.1).ζ (q.1, q.2.2)) * (τ q.2.1).η (q.1, q.2.2)) :=
  (measurable_mfJumpArg_prod hη hζ hπ).comp
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- Borel measurability of `mfMeanJump 𝕋 νi τ π : Ec → ℝ`. -/
theorem measurable_mfMeanJump {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] (𝕋 : Measure T) [SFinite 𝕋] (νi : Measure Ei) [SFinite νi]
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) {π : T → ℝ → ℝ}
    (hπ : Measurable (Function.uncurry π)) : Measurable (mfMeanJump 𝕋 νi τ π) := by
  have h_arg := Real.measurable_log.comp (measurable_mfJumpArg_swap hη hζ hπ)
  rw [show mfMeanJump 𝕋 νi τ π = fun ec ↦ Real.exp (∫ q : T × Ei, Real.log
      (1 + π q.1 ((τ q.1).ζ (ec, q.2)) * (τ q.1).η (ec, q.2)) ∂(𝕋.prod νi)) from
    funext fun ec ↦ mfMeanJump_def 𝕋 νi τ π ec]
  exact Real.measurable_exp.comp h_arg.stronglyMeasurable.integral_prod_right'.measurable

private lemma mf_measurePreserving_swap_prod {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [MeasurableSpace Ei] (𝕋 : Measure T) [IsProbabilityMeasure 𝕋]
    (νc : Measure Ec) [IsProbabilityMeasure νc] (νi : Measure Ei) [IsProbabilityMeasure νi] :
    MeasurePreserving (fun q : Ec × (T × Ei) ↦ (q.2.1, (q.1, q.2.2)))
      (νc.prod (𝕋.prod νi)) (𝕋.prod (νc.prod νi)) :=
  ((measurePreserving_prodAssoc 𝕋 νc νi).comp
    ((Measure.measurePreserving_swap (μ := νc) (ν := 𝕋)).prod (MeasurePreserving.id νi))).comp
    ((measurePreserving_prodAssoc νc 𝕋 νi).symm MeasurableEquiv.prodAssoc)

private lemma jump_mul_le_majorant {a b c : ℝ} (hb : -1 ≤ b) (hc : 0 ≤ c) (ha : |a| ≤ c) :
    1 + a * b ≤ 1 + (1 + c) * (1 + max 0 b) := by
  have habs : |b| ≤ 1 + max 0 b := by
    rw [abs_le]; constructor <;> linarith [le_max_left (0 : ℝ) b, le_max_right (0 : ℝ) b]
  have h1 : 1 + a * b ≤ 1 + c * (1 + max 0 b) := by
    have := mul_le_mul ha habs (abs_nonneg b) hc
    linarith [(le_abs_self (a * b)).trans_eq (abs_mul a b)]
  have h2 : c * (1 + max 0 b) ≤ (1 + c) * (1 + max 0 b) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith [le_max_left (0 : ℝ) b])
  linarith

private lemma ae_prod_eta_ge_neg_one {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] {𝕋 : Measure T} {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec}
    [SFinite νc] {νi : Measure Ei} [SFinite νi] {τ : T → InvestorType (Ec × Ei)}
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (h1 : ∀ᵐ t ∂𝕋, NonnegJumpCond (lam • νc.prod νi) (τ t).η) :
    ∀ᵐ q ∂(𝕋.prod (νc.prod νi)), -1 ≤ (τ q.1).η q.2 := by
  have hm_ge : MeasurableSet {q : T × (Ec × Ei) | -1 ≤ (τ q.1).η q.2} :=
    measurableSet_le measurable_const hη
  rw [Measure.ae_prod_iff_ae_ae hm_ge]
  filter_upwards [h1] with t ht
  have h0 := (nonnegJumpCond_iff (lam • νc.prod νi) (τ t).η).mp ht
  rw [show (lam • νc.prod νi) {e | (τ t).η e < -1} =
      (lam : ℝ≥0∞) * (νc.prod νi) {e | (τ t).η e < -1} from rfl,
    mul_eq_zero, or_iff_right (ENNReal.coe_ne_zero.mpr hlam.ne')] at h0
  rw [ae_iff]; simpa only [not_le] using h0

section GoodTypeSetTCE

variable {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec] [StandardBorelSpace Ec]
  [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]

private lemma ae_prod_pi_abs_le {𝕋 : Measure T} {ν : Measure (Ec × Ei)} [IsFiniteMeasure ν]
    {μ : Measure (Ec × Ei)} [SFinite μ] {τ : T → InvestorType (Ec × Ei)}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc₀_ae : ∀ᵐ t ∂𝕋, ∀ z : ℝ,
      (c₀ : EReal) ≤ mfEtaOver ν τ hη hζ t z ∧ mfEtaUnder ν τ hη hζ t z ≤ ((-c₀ : ℝ) : EReal))
    {π : T → ℝ → ℝ} (hπ_m : Measurable (Function.uncurry π))
    (hπ_mem : ∀ t z, π t z ∈ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t z) :
    ∀ᵐ q ∂(𝕋.prod μ), |π q.1 ((τ q.1).ζ q.2)| ≤ c₀⁻¹ := by
  have hm : MeasurableSet {q : T × (Ec × Ei) | |π q.1 ((τ q.1).ζ q.2)| ≤ c₀⁻¹} :=
    measurableSet_le (continuous_abs.measurable.comp (hπ_m.comp (measurable_fst.prodMk hζ)))
      measurable_const
  rw [Measure.ae_prod_iff_ae_ae hm]
  exact hc₀_ae.mono fun t₀ ht₀ ↦ ae_of_all _ fun e ↦
    abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀ ht₀ (hπ_mem t₀ ((τ t₀).ζ e))

private lemma integrable_mfLogJump_all {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0}
    (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei}
    [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) :
    ∃ c_low : ℝ, 0 < c_low ∧ ∀ π : T → ℝ → ℝ,
      IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π →
      (∀ᵐ q ∂(𝕋.prod (νc.prod νi)), c_low ≤ 1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2) ∧
      Integrable (fun q : T × (Ec × Ei) ↦
        Real.log (1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2)) (𝕋.prod (νc.prod νi)) := by
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  have hadm' := (isAdmissibleMFTypeDist_iff 𝕋 ν τ hη hζ).mp hadm
  obtain ⟨c₀, hc₀_pos, hc₀_ae⟩ := hadm'.2.2.2.2.1
  let ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) :=
    ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_top⟩
  obtain ⟨c_low, hc_low_pos, hc_low_all⟩ :=
    mf_jump_return_lower_bound ℱ₀ 0 τ hη hζ hadm haFin hbFin haInf hbInf
  have hη_pos_int := integrable_mfEta_pos_part hadm
  refine ⟨c_low, hc_low_pos, fun π hπ ↦ ?_⟩
  have hπ' := (isSignalDrivenMFStrategy_iff _ π).mp hπ
  have hsm : 𝕋.prod ν = (lam : ℝ≥0∞) • 𝕋.prod (νc.prod νi) := by simp [ν, Measure.prod_smul_right]
  have hc_low_ν := hc_low_all (mfSignalDrivenLift T Unit π)
    (hπ.isAdmissibleMFStrategy_lift ℱ₀ 0) 0 le_rfl ()
  have hL_m := Real.measurable_log.comp (measurable_mfJumpArg_prod hη hζ hπ'.1)
  have hη_ge : ∀ᵐ q ∂(𝕋.prod ν), -1 ≤ (τ q.1).η q.2 := by
    have hm_ge : MeasurableSet {q : T × (Ec × Ei) | -1 ≤ (τ q.1).η q.2} :=
      measurableSet_le measurable_const hη
    rw [Measure.ae_prod_iff_ae_ae hm_ge]
    exact hadm'.1.mono fun t₀ ht₀ ↦ by
      rw [ae_iff]; simpa only [not_le] using (nonnegJumpCond_iff ν (τ t₀).η).mp ht₀
  have hπ_prod := ae_prod_pi_abs_le (μ := ν) haFin hbFin haInf hbInf hc₀_pos hc₀_ae hπ'.1 hπ'.2
  have hL_int_ν : Integrable (fun q : T × (Ec × Ei) ↦
      Real.log (1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2)) (𝕋.prod ν) := by
    have hdom : Integrable (fun q : T × (Ec × Ei) ↦
        |Real.log c_low| + (1 + c₀⁻¹) * (1 + max 0 ((τ q.1).η q.2))) (𝕋.prod ν) :=
      (integrable_const _).add (((integrable_const 1).add hη_pos_int).const_mul (1 + c₀⁻¹))
    refine hdom.mono' hL_m.aestronglyMeasurable ?_
    filter_upwards [hc_low_ν, hη_ge, hπ_prod] with q hlow hηq hπq
    have hlow' : c_low ≤ 1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2 := by
      simpa only [mfSignalDrivenLift_apply] using hlow
    have h1_pos : 0 < 1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2 := hc_low_pos.trans_le hlow'
    have hlog_lb := Real.log_le_log hc_low_pos hlow'
    have hlog_ub : Real.log (1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2) ≤
        (1 + c₀⁻¹) * (1 + max 0 ((τ q.1).η q.2)) :=
      (Real.log_le_sub_one_of_pos h1_pos).trans
        (by linarith [jump_mul_le_majorant hηq (inv_nonneg.mpr hc₀_pos.le) hπq])
    rw [Real.norm_eq_abs, abs_le]
    have hnn_rhs : 0 ≤ (1 + c₀⁻¹) * (1 + max 0 ((τ q.1).η q.2)) :=
      mul_nonneg (by positivity) (by linarith [le_max_left (0 : ℝ) ((τ q.1).η q.2)])
    exact ⟨by linarith [hlog_lb, neg_abs_le (Real.log c_low), hnn_rhs],
      by linarith [abs_nonneg (Real.log c_low)]⟩
  have hlow_prod : ∀ᵐ q ∂(𝕋.prod (νc.prod νi)),
      c_low ≤ 1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2 := by
    have hlow' : ∀ᵐ q ∂(𝕋.prod ν), c_low ≤ 1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2 :=
      hc_low_ν.mono fun q hq ↦ by simpa only [mfSignalDrivenLift_apply] using hq
    rwa [hsm, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
      or_iff_right (ENNReal.coe_ne_zero.mpr hlam.ne'), ← ae_iff] at hlow'
  rw [hsm] at hL_int_ν
  exact ⟨hlow_prod, (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hlam.ne')
    ENNReal.coe_ne_top).mp hL_int_ν⟩

/-- **Lemma `lemma:mf_tools` `(ii)`**: uniform positive lower bound on `mfMeanJump 𝕋 νi τ π`. -/
theorem mf_tools_meanJump_lower {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0}
    (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei}
    [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) :
    ∃ c_bar : ℝ, 0 < c_bar ∧ ∀ π : T → ℝ → ℝ,
      IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π →
      (c_bar : EReal) ≤ jumpEssInf νc (mfMeanJump 𝕋 νi τ π) ∧
        ∀ᵐ ec ∂νc, c_bar ≤ mfMeanJump 𝕋 νi τ π ec := by
  obtain ⟨c_low, hc_low_pos, h_all⟩ :=
    integrable_mfLogJump_all hlam hadm haFin hbFin haInf hbInf
  refine ⟨c_low, hc_low_pos, fun π hπ ↦ ?_⟩
  obtain ⟨hlow_prod, hL_int⟩ := h_all π hπ
  have hπ' := (isSignalDrivenMFStrategy_iff _ π).mp hπ
  have hmp := mf_measurePreserving_swap_prod 𝕋 νc νi
  have hL_swap : Integrable (fun q : Ec × (T × Ei) ↦
      Real.log (1 + π q.2.1 ((τ q.2.1).ζ (q.1, q.2.2)) * (τ q.2.1).η (q.1, q.2.2)))
      (νc.prod (𝕋.prod νi)) := hmp.integrable_comp_of_integrable hL_int
  have hlow_swap := hmp.quasiMeasurePreserving.ae hlow_prod
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const
    (measurable_mfJumpArg_swap hη hζ hπ'.1))] at hlow_swap
  have hae_ec : ∀ᵐ ec ∂νc, c_low ≤ mfMeanJump 𝕋 νi τ π ec := by
    filter_upwards [hL_swap.prod_right_ae, hlow_swap] with ec hec_int hec_low
    rw [mfMeanJump_def]
    have hlog_le : Real.log c_low ≤ ∫ q : T × Ei,
        Real.log (1 + π q.1 ((τ q.1).ζ (ec, q.2)) * (τ q.1).η (ec, q.2)) ∂(𝕋.prod νi) :=
      calc Real.log c_low = ∫ _ : T × Ei, Real.log c_low ∂(𝕋.prod νi) := by simp
        _ ≤ _ := integral_mono_ae (integrable_const _) hec_int
            (hec_low.mono fun q hq ↦ Real.log_le_log hc_low_pos hq)
    simpa only [Real.exp_log hc_low_pos] using Real.exp_le_exp.mpr hlog_le
  refine ⟨?_, hae_ec⟩
  rw [jumpEssInf_def]
  exact le_essInf_of_ae_le (c_low : EReal) (hae_ec.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h)

/-- **Lemma `lemma:mf_tools` `(iii)`**: `π`-independent majorant `f_c : Ec → ℝ` in all
`L^p(νc)` (`p > 0`) dominating `mfMeanJump 𝕋 νi τ π` `νc`-a.e. -/
theorem mf_tools_meanJump_majorant {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0}
    (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei}
    [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) :
    ∃ f_c : Ec → ℝ, Measurable f_c ∧ (∀ ec, 1 ≤ f_c ec) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc) ∧
      ∀ π : T → ℝ → ℝ, IsSignalDrivenMFStrategy
          (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π →
        ∀ᵐ ec ∂νc, mfMeanJump 𝕋 νi τ π ec ≤ f_c ec := by
  classical
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  have hadm' := (isAdmissibleMFTypeDist_iff 𝕋 ν τ hη hζ).mp hadm
  obtain ⟨c₀, hc₀_pos, hc₀_ae⟩ := hadm'.2.2.2.2.1
  obtain ⟨c_low, hc_low_pos, hlog_all⟩ :=
    integrable_mfLogJump_all hlam hadm haFin hbFin haInf hbInf
  have hsm : 𝕋.prod ν = (lam : ℝ≥0∞) • 𝕋.prod (νc.prod νi) := by simp [ν, Measure.prod_smul_right]
  have hmp := mf_measurePreserving_swap_prod 𝕋 νc νi
  have hη_ge := ae_prod_eta_ge_neg_one hlam hη hadm'.1
  by_cases hfin : HasFiniteMeasureSupport 𝕋
  · obtain ⟨S, hS, hS_mom⟩ := hadm'.2.2.2.2.2.1 hfin
    let GoodT (t : T) : Prop := NonnegJumpCond ν (τ t).η ∧ ∀ z : ℝ,
      (c₀ : EReal) ≤ mfEtaOver ν τ hη hζ t z ∧ mfEtaUnder ν τ hη hζ t z ≤ ((-c₀ : ℝ) : EReal)
    let S' : Finset T := S.filter GoodT
    have hS'_null : 𝕋 (S' : Set T)ᶜ = 0 := by
      have hsub : (S' : Set T)ᶜ ⊆ (S : Set T)ᶜ ∪ {t | ¬ GoodT t} := fun t ht ↦
        if htS : t ∈ S then Or.inr fun hg ↦ ht
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨htS, hg⟩))
        else Or.inl htS
      exact measure_mono_null hsub (measure_union_null hS (ae_iff.mp (hadm'.1.and hc₀_ae)))
    let g_t (t : T) (e : Ec × Ei) : ℝ := 1 + max 0 ((τ t).η e)
    let I_t (t : T) (ec : Ec) : ℝ := ∫ ei, g_t t (ec, ei) ∂νi
    let f_c (ec : Ec) : ℝ := 1 + (1 + c₀⁻¹) * ∑ t ∈ S', I_t t ec
    have hg_m (t : T) : Measurable (g_t t) :=
      measurable_const.add (measurable_const.max (τ t).η_meas)
    have hf_m : Measurable f_c := measurable_const.add (measurable_const.mul
      (Finset.measurable_sum _ fun t _ ↦
        (hg_m t).stronglyMeasurable.integral_prod_right'.measurable))
    have hI_nn (t : T) (ec : Ec) : 0 ≤ I_t t ec :=
      integral_nonneg fun ei ↦ by dsimp [g_t]; linarith [le_max_left (0 : ℝ) ((τ t).η (ec, ei))]
    have hf_ge1 (ec : Ec) : 1 ≤ f_c ec :=
      le_add_of_nonneg_right
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ hI_nn t ec))
    have hg_rpow_int (t : T) (ht : t ∈ S') (p : ℝ) (hp : 1 ≤ p) :
        Integrable (fun e ↦ (g_t t e) ^ p) (νc.prod νi) := by
      have hge : ∀ᵐ e ∂ν, -1 ≤ (τ t).η e := by
        rw [ae_iff]; simpa only [not_le] using
          (nonnegJumpCond_iff ν (τ t).η).mp (Finset.mem_filter.mp ht).2.1
      refine (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hlam.ne') ENNReal.coe_ne_top).mp ?_
      refine (((integrable_const (1 : ℝ)).add (hS_mom t (Finset.mem_filter.mp ht).1 p
        (zero_lt_one.trans_le hp))).const_mul (2 ^ p)).mono'
        ((hg_m t).pow_const p).stronglyMeasurable.aestronglyMeasurable ?_
      filter_upwards [hge] with e he
      have hg0 : 0 ≤ g_t t e := by dsimp [g_t]; linarith [le_max_left (0 : ℝ) ((τ t).η e)]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hg0 p)]
      have hle : g_t t e ≤ 1 + (1 + (τ t).η e) := by
        dsimp [g_t]; rcases le_total 0 ((τ t).η e) with h | h
        · simp [h]
        · simp [h]; linarith
      exact (Real.rpow_le_rpow hg0 hle (zero_lt_one.trans_le hp).le).trans
        ((rpow_add_le_const_mul zero_le_one (by linarith) (zero_lt_one.trans_le hp)).trans_eq
          (by rw [Real.one_rpow]; rfl))
    have hf_int : ∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc := by
      have hf_ge1_int (p : ℝ) (hp : 1 ≤ p) : Integrable (fun ec ↦ (f_c ec) ^ p) νc := by
        have hI_int (t : T) (ht : t ∈ S') : Integrable (fun ec ↦ (I_t t ec) ^ p) νc := by
          have hgp := hg_rpow_int t ht p hp
          have h_ae : ∀ᵐ ec ∂νc, (I_t t ec) ^ p ≤ ∫ ei, (g_t t (ec, ei)) ^ p ∂νi := by
            filter_upwards [hgp.prod_right_ae, (hg_rpow_int t ht 1 le_rfl).prod_right_ae]
              with ec he_p he_1
            exact (convexOn_rpow hp).map_integral_le
              (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_le_one.trans hp))
              isClosed_Ici (ae_of_all _ fun ei ↦ by
                change (0 : ℝ) ≤ g_t t (ec, ei); dsimp [g_t]
                linarith [le_max_left (0 : ℝ) ((τ t).η (ec, ei))])
              (by simpa using he_1) he_p
          refine hgp.integral_prod_left.mono' (((hg_m t).stronglyMeasurable.integral_prod_right'
            |>.measurable.pow_const p).stronglyMeasurable.aestronglyMeasurable) ?_
          exact h_ae.mono fun ec hec ↦
            by rwa [Real.norm_of_nonneg (Real.rpow_nonneg (hI_nn t ec) p)]
        have hdom : Integrable (fun ec ↦ 2 ^ p * (1 + (1 + c₀⁻¹) ^ p * (S'.card : ℝ) ^ p *
            ∑ t ∈ S', (I_t t ec) ^ p)) νc := ((integrable_const (1 : ℝ)).add
          ((integrable_finsetSum S' hI_int).const_mul _)).const_mul (2 ^ p)
        refine hdom.mono' (hf_m.pow_const p).stronglyMeasurable.aestronglyMeasurable
          (ae_of_all _ fun ec ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hf_ge1 ec)) p)]
        have hsum_nn : 0 ≤ (1 + c₀⁻¹) * ∑ t ∈ S', I_t t ec :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ hI_nn t ec)
        refine (rpow_add_le_const_mul zero_le_one hsum_nn (zero_lt_one.trans_le hp)).trans ?_
        rw [Real.one_rpow, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun t _ ↦ hI_nn t ec)]
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.rpow_nonneg (by norm_num) p)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (rpow_finset_sum_le S' (fun t _ ↦ hI_nn t ec)
          (zero_lt_one.trans_le hp)) (Real.rpow_nonneg (by positivity) p)
      intro p hp
      rcases le_or_gt 1 p with hp1 | hp1
      · exact hf_ge1_int p hp1
      · refine (hf_ge1_int 1 le_rfl).mono'
          (hf_m.pow_const p).stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun ec ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hf_ge1 ec)) p)]
        exact Real.rpow_le_rpow_of_exponent_le (hf_ge1 ec) hp1.le
    refine ⟨f_c, hf_m, hf_ge1, hf_int, fun π hπ ↦ ?_⟩
    obtain ⟨hlow_prod, hL_int⟩ := hlog_all π hπ
    have hπ' := (isSignalDrivenMFStrategy_iff _ π).mp hπ
    have hL_swap := hmp.integrable_comp_of_integrable hL_int
    have hH_prod : Integrable (fun q : T × (Ec × Ei) ↦
        1 + (1 + c₀⁻¹) * (1 + max 0 ((τ q.1).η q.2))) (𝕋.prod (νc.prod νi)) :=
      (integrable_const 1).add (((integrable_const 1).add
        ((integrable_smul_measure (ENNReal.coe_ne_zero.mpr hlam.ne') ENNReal.coe_ne_top).mp
          (hsm ▸ integrable_mfEta_pos_part hadm))).const_mul _)
    have hH_swap := hmp.integrable_comp_of_integrable hH_prod
    have h_good_q : ∀ᵐ q ∂(𝕋.prod (νc.prod νi)),
        0 < 1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2 ∧
        1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2 ≤
          1 + (1 + c₀⁻¹) * (1 + max 0 ((τ q.1).η q.2)) := by
      have hS'_prod : ∀ᵐ q ∂(𝕋.prod (νc.prod νi)), q.1 ∈ S' :=
        (measurePreserving_fst (μ := 𝕋) (ν := νc.prod νi)).quasiMeasurePreserving.ae
          (ae_iff.mpr hS'_null)
      filter_upwards [hlow_prod, hS'_prod, hη_ge] with q hlow hqS hηq
      exact ⟨hc_low_pos.trans_le hlow, jump_mul_le_majorant hηq (inv_nonneg.mpr hc₀_pos.le)
        (abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀_pos
          (Finset.mem_filter.mp hqS).2.2 (hπ'.2 q.1 ((τ q.1).ζ q.2)))⟩
    have h_good_swap := hmp.quasiMeasurePreserving.ae h_good_q
    have hm_set : MeasurableSet {q : Ec × (T × Ei) |
        0 < 1 + π q.2.1 ((τ q.2.1).ζ (q.1, q.2.2)) * (τ q.2.1).η (q.1, q.2.2) ∧
        1 + π q.2.1 ((τ q.2.1).ζ (q.1, q.2.2)) * (τ q.2.1).η (q.1, q.2.2) ≤
          1 + (1 + c₀⁻¹) * (1 + max 0 ((τ q.2.1).η (q.1, q.2.2)))} :=
      (measurableSet_lt measurable_const (measurable_mfJumpArg_swap hη hζ hπ'.1)).inter
        (measurableSet_le (measurable_mfJumpArg_swap hη hζ hπ'.1)
          (measurable_const.add (measurable_const.mul (measurable_const.add (measurable_const.max
            (hη.comp ((measurable_fst.comp measurable_snd).prodMk
              (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))))))
    rw [Measure.ae_prod_iff_ae_ae hm_set] at h_good_swap
    have hgt_all_ec : ∀ᵐ ec ∂νc, ∀ t ∈ S', Integrable (fun ei ↦ g_t t (ec, ei)) νi :=
      (ae_ball_iff S'.countable_toSet).mpr fun t ht ↦
        (hg_rpow_int t ht 1 le_rfl).prod_right_ae.mono fun ec hec ↦ by simpa using hec
    filter_upwards [hL_swap.prod_right_ae, hH_swap.prod_right_ae, h_good_swap, hgt_all_ec]
      with ec hecL hecH hec_good hec_gt
    let H_ec (q : T × Ei) : ℝ := 1 + (1 + c₀⁻¹) * (1 + max 0 ((τ q.1).η (ec, q.2)))
    let I_ec : ℝ := ∫ q : T × Ei, H_ec q ∂(𝕋.prod νi)
    have hI_ge1 : 1 ≤ I_ec := by
      rw [show (1 : ℝ) = ∫ _ : T × Ei, (1 : ℝ) ∂(𝕋.prod νi) from by simp]
      exact integral_mono (integrable_const _) hecH fun q ↦ le_add_of_nonneg_right
        (mul_nonneg (by positivity) (by linarith [le_max_left (0 : ℝ) ((τ q.1).η (ec, q.2))]))
    have hI_pos : 0 < I_ec := zero_lt_one.trans_le hI_ge1
    have h_log_le : ∫ q : T × Ei,
        Real.log (1 + π q.1 ((τ q.1).ζ (ec, q.2)) * (τ q.1).η (ec, q.2)) ∂(𝕋.prod νi) ≤
        Real.log I_ec := by
      have h_sub_le := integral_mono_ae (hecL.sub (integrable_const (Real.log I_ec)))
        ((hecH.div_const I_ec).sub (integrable_const (1 : ℝ)))
        (hec_good.mono fun q ⟨hp, hle⟩ ↦
          calc Real.log (1 + π q.1 ((τ q.1).ζ (ec, q.2)) * (τ q.1).η (ec, q.2)) - Real.log I_ec
              = Real.log ((1 + π q.1 ((τ q.1).ζ (ec, q.2)) * (τ q.1).η (ec, q.2)) / I_ec) :=
                (Real.log_div hp.ne' hI_pos.ne').symm
            _ ≤ (1 + π q.1 ((τ q.1).ζ (ec, q.2)) * (τ q.1).η (ec, q.2)) / I_ec - 1 :=
                Real.log_le_sub_one_of_pos (div_pos hp hI_pos)
            _ ≤ H_ec q / I_ec - 1 := sub_le_sub_right (div_le_div_of_nonneg_right hle hI_pos.le) 1)
      simp only [Pi.sub_apply] at h_sub_le
      have hI_swap : ∫ a : T × Ei,
          ((fun q : T × (Ec × Ei) ↦ 1 + (1 + c₀⁻¹) * (1 + max 0 ((τ q.1).η q.2))) ∘
            fun q ↦ (q.2.1, (q.1, q.2.2))) (ec, a) ∂(𝕋.prod νi) = I_ec := rfl
      rw [integral_sub hecL (integrable_const _), integral_const, probReal_univ, one_smul,
        integral_sub (hecH.div_const _) (integrable_const _), integral_div, hI_swap,
        integral_const, probReal_univ, one_smul, div_self hI_pos.ne', sub_self] at h_sub_le
      dsimp only [Function.comp_def] at h_sub_le
      exact sub_nonpos.mp h_sub_le
    have hI_le_fc : I_ec ≤ f_c ec := by
      change (∫ q : T × Ei, H_ec q ∂(𝕋.prod νi)) ≤ f_c ec
      rw [integral_prod H_ec hecH]
      have h_le_ae : ∀ᵐ t ∂𝕋, ∫ ei : Ei, H_ec (t, ei) ∂νi ≤ f_c ec := by
        filter_upwards [ae_iff.mpr hS'_null] with t ht
        have heq_t : ∫ ei : Ei, H_ec (t, ei) ∂νi = 1 + (1 + c₀⁻¹) * I_t t ec := by
          rw [show (fun ei : Ei ↦ H_ec (t, ei)) = fun ei ↦ 1 + (1 + c₀⁻¹) * g_t t (ec, ei) from rfl,
            integral_add (integrable_const _) ((hec_gt t ht).const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
        rw [heq_t]
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun u _ ↦ hI_nn u ec) ht) (by positivity)) 1
      exact (integral_mono_ae hecH.integral_prod_left (integrable_const _) h_le_ae).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    rw [mfMeanJump_def]
    exact ((Real.exp_le_exp.mpr h_log_le).trans_eq (Real.exp_log hI_pos)).trans hI_le_fc
  · obtain ⟨M_η, hM_η⟩ := hadm'.2.2.2.2.2.2 hfin
    let C_bound : ℝ := 1 + (1 + c₀⁻¹) * (1 + max 0 M_η)
    have hC1 : 1 ≤ C_bound :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith [le_max_left (0 : ℝ) M_η]))
    refine ⟨fun _ ↦ C_bound, measurable_const, fun _ ↦ hC1,
      fun _ _ ↦ integrable_const _, fun π hπ ↦ ?_⟩
    obtain ⟨hlow_prod, hL_int⟩ := hlog_all π hπ
    have hπ' := (isSignalDrivenMFStrategy_iff _ π).mp hπ
    have hL_swap := hmp.integrable_comp_of_integrable hL_int
    have hπ_prod :=
      ae_prod_pi_abs_le (μ := νc.prod νi) haFin hbFin haInf hbInf hc₀_pos hc₀_ae hπ'.1 hπ'.2
    have hη_le : ∀ᵐ q ∂(𝕋.prod (νc.prod νi)), (τ q.1).η q.2 ≤ M_η := by
      rwa [hsm, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
        or_iff_right (ENNReal.coe_ne_zero.mpr hlam.ne'), ← ae_iff] at hM_η
    have h_ub_prod : ∀ᵐ q ∂(𝕋.prod (νc.prod νi)),
        c_low ≤ 1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2 ∧
        1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2 ≤ C_bound := by
      filter_upwards [hlow_prod, hπ_prod, hη_le, hη_ge] with q hlow hπq hle hηq
      refine ⟨hlow, (jump_mul_le_majorant hηq (inv_nonneg.mpr hc₀_pos.le) hπq).trans ?_⟩
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (add_le_add_right (max_le_max_left 0 hle) 1) (by positivity)) 1
    have h_ub_swap := hmp.quasiMeasurePreserving.ae h_ub_prod
    have hm_ub : MeasurableSet {q : Ec × (T × Ei) |
        c_low ≤ 1 + π q.2.1 ((τ q.2.1).ζ (q.1, q.2.2)) * (τ q.2.1).η (q.1, q.2.2) ∧
        1 + π q.2.1 ((τ q.2.1).ζ (q.1, q.2.2)) * (τ q.2.1).η (q.1, q.2.2) ≤ C_bound} :=
      (measurableSet_le measurable_const (measurable_mfJumpArg_swap hη hζ hπ'.1)).inter
        (measurableSet_le (measurable_mfJumpArg_swap hη hζ hπ'.1) measurable_const)
    rw [Measure.ae_prod_iff_ae_ae hm_ub] at h_ub_swap
    filter_upwards [hL_swap.prod_right_ae, h_ub_swap] with ec hecL hec_bd
    rw [mfMeanJump_def]
    have hlog_le : ∫ q : T × Ei,
        Real.log (1 + π q.1 ((τ q.1).ζ (ec, q.2)) * (τ q.1).η (ec, q.2)) ∂(𝕋.prod νi) ≤
        Real.log C_bound :=
      (integral_mono_ae hecL (integrable_const _) (hec_bd.mono fun q ⟨hql, hqu⟩ ↦
        Real.log_le_log (hc_low_pos.trans_le hql) hqu)).trans_eq (by simp)
    exact (Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log (zero_lt_one.trans_le hC1))

/-- Fixed-`p` version of `mf_tools_meanJump_majorant` (`Lemma lemma:mf_tools` `(iii)`). -/
theorem mf_tools_meanJump_majorant_rpow {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0}
    (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei}
    [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {p : ℝ} (hp : 0 < p) :
    ∃ f_c : Ec → ℝ, Measurable f_c ∧ (∀ ec, 1 ≤ f_c ec) ∧
      Integrable (fun ec ↦ (f_c ec) ^ p) νc ∧ ∀ π : T → ℝ → ℝ,
        IsSignalDrivenMFStrategy
          (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π →
        ∀ᵐ ec ∂νc, mfMeanJump 𝕋 νi τ π ec ≤ f_c ec :=
  let ⟨f_c, hm, h1, hint, hmaj⟩ :=
    mf_tools_meanJump_majorant hlam hadm haFin hbFin haInf hbInf
  ⟨f_c, hm, h1, hint p hp, hmaj⟩

end GoodTypeSetTCE

private lemma zero_mfRestrict_null {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {S A : Set E} (hA : ν A = 0) : ν.restrict S A = 0 :=
  le_antisymm ((Measure.restrict_le_self A).trans_eq hA) bot_le

private lemma ae_mu_of_ae_nuc {Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    {lam : ℝ≥0} {νc : Measure Ec} {νi : Measure Ei} [IsProbabilityMeasure νi]
    {μ : Measure (Ec × Ei)} (hμ_null : ∀ {A : Set (Ec × Ei)}, (lam • νc.prod νi) A = 0 → μ A = 0)
    {P : Ec → Prop} (hP : ∀ᵐ ec ∂νc, P ec) : ∀ᵐ e ∂μ, P e.1 := by
  let B : Set Ec := toMeasurable νc {ec | ¬ P ec}
  have hprod0 : (lam • νc.prod νi) (B ×ˢ Set.univ) = 0 := by
    rw [show (lam • νc.prod νi) (B ×ˢ Set.univ) =
        (lam : ℝ≥0∞) * (νc.prod νi) (B ×ˢ Set.univ) from rfl,
      Measure.prod_prod, (measure_toMeasurable _).trans (ae_iff.mp hP), zero_mul, mul_zero]
  have hB0 : μ {e : Ec × Ei | e.1 ∈ B} = 0 :=
    (show {e : Ec × Ei | e.1 ∈ B} = B ×ˢ Set.univ by ext e; simp) ▸ hμ_null hprod0
  have hae : ∀ᵐ e ∂μ, e.1 ∉ B := by rw [ae_iff]; simpa only [not_not] using hB0
  exact hae.mono fun e he ↦ by_contra fun hn ↦ he (subset_toMeasurable νc _ hn)

private lemma integrable_nu_of_nuc {Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (lam : ℝ≥0) {νc : Measure Ec} {νi : Measure Ei} [IsProbabilityMeasure νi] {g : Ec → ℝ}
    (hg : Integrable g νc) : Integrable (fun e : Ec × Ei ↦ g e.1) (lam • νc.prod νi) :=
  (hg.comp_fst νi).smul_measure ENNReal.coe_ne_top

section UtilityMajorant

variable {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec] [StandardBorelSpace Ec]
  [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]

private lemma zero_mfTypeKernel_null (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) {t : T} {z : ℝ} (hz : z ≠ 0)
    (hzpos : 0 < ν {e | (τ t).ζ e = z}) {A : Set (Ec × Ei)} (hA : ν A = 0) :
    mfTypeKernel ν τ hη hζ (t, z) A = 0 := by
  rw [mfTypeKernel_of_ne_zero_of_pos ν τ hη hζ hz hzpos, smul_apply, smul_eq_mul,
    zero_mfRestrict_null ν hA, mul_zero]

private lemma zero_mfTypeKernel_int (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) {t : T} {z : ℝ} (hz : z ≠ 0)
    (hzpos : 0 < ν {e | (τ t).ζ e = z}) {g : Ec × Ei → ℝ} (hg : Integrable g ν) :
    Integrable g (mfTypeKernel ν τ hη hζ (t, z)) := by
  rw [mfTypeKernel_of_ne_zero_of_pos ν τ hη hζ hz hzpos]
  exact hg.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hzpos.ne')

/-- **Environment-parameterized utility majorant (`lemma:mf_tools` `(iv)` repaired)**:
for any `t` satisfying `IsGoodMFType`, there exists a single `ν`-integrable majorant
`g : Ec × Ei → ℝ` independent of `z`, `φ ∈ barPhi t z`, and `mc` (uniformly over
`c_lo ≤ mc ≤ f_c`). -/
theorem mf_env_utility_majorant {𝕋 : Measure T} {lam : ℝ≥0} {νc : Measure Ec} [IsFiniteMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {M c₀ : ℝ} (hc₀ : 0 < c₀) {t : T}
    (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {c_lo : ℝ} (hc_lo : 0 < c_lo)
    {f_c : Ec → ℝ} (hf_m : Measurable f_c) (hf_ge1 : ∀ ec, 1 ≤ f_c ec)
    (hf_int : ∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    ∃ g : Ec × Ei → ℝ, Measurable g ∧ Integrable g ν ∧
      ∀ mc : Ec → ℝ, (∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec) →
        (∀ᵐ e ∂(ν.restrict {e | (τ t).ζ e = 0}), ∀ φ ∈ barPhi t 0,
          0 < 1 + φ * (τ t).η e ∧ 0 < mc e.1 ∧
          |relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mc e.1)| ≤ g e ∧
          ‖relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mc e.1) -
            relUtilityReal (τ t).α (τ t).θ 1 1‖ ≤ g e) ∧
        (∀ z : ℝ, z ≠ 0 → 0 < ν {e | (τ t).ζ e = z} →
          ∀ᵐ e ∂(mfTypeKernel ν τ hη hζ (t, z)), ∀ φ ∈ barPhi t z,
            0 < 1 + φ * (τ t).η e ∧ 0 < mc e.1 ∧
            |relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mc e.1)| ≤ g e ∧
            ‖relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mc e.1) -
              relUtilityReal (τ t).α (τ t).θ 1 1‖ ≤ g e) := by
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  obtain ⟨δ₀, hδ₀_pos, _, hδ₀_zero, hδ₀_nz⟩ :=
    mfBarPhi_jump_lower_bound (𝕋 := 𝕋) (ν := ν) (τ := τ) (hη := hη) (hζ := hζ)
      haFin hbFin haInf hbInf t
  have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht
  let α := (τ t).α; let θ := (τ t).θ
  have hα_ne : α ≠ 1 := (τ t).α_ne_one
  have hp_abs : 0 < |1 - α| := abs_pos.mpr (sub_ne_zero.mpr hα_ne.symm)
  let f_t : Ec × Ei → ℝ := fun e ↦ 1 + c₀⁻¹ * (1 + max 0 (1 + (τ t).η e))
  have hf_t_m : Measurable f_t := measurable_const.add (measurable_const.mul
    (measurable_const.add (measurable_const.max (measurable_const.add (τ t).η_meas))))
  have hf_t_ge1 : ∀ e, 1 ≤ f_t e := fun e ↦ le_add_of_nonneg_right
    (mul_nonneg (inv_nonneg.mpr hc₀.le) (by linarith [le_max_left (0 : ℝ) (1 + (τ t).η e)]))
  have hge_nu : ∀ᵐ e ∂ν, -1 ≤ (τ t).η e := by
    rw [ae_iff]; simpa only [not_le] using (nonnegJumpCond_iff ν (τ t).η).mp ht'.1
  have hf_t_int : Integrable (fun e ↦ (f_t e) ^ |1 - α|) ν := by
    have hdom := ((integrable_const (1 : ℝ)).add
      ((((integrable_const (1 : ℝ)).add (ht'.2.2.2.2.2.2 |1 - α| hp_abs)).const_mul
        (2 ^ |1 - α|)).const_mul ((1 + c₀⁻¹) ^ |1 - α|))).const_mul (2 ^ |1 - α|)
    refine hdom.mono' (hf_t_m.pow_const |1 - α|).stronglyMeasurable.aestronglyMeasurable ?_
    filter_upwards [hge_nu] with e he
    have h0 : 0 ≤ 1 + (τ t).η e := by linarith
    have hf0 : 0 ≤ f_t e := zero_le_one.trans (hf_t_ge1 e)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hf0 _)]
    have hle1 : f_t e ≤ 1 + (1 + c₀⁻¹) * (1 + (1 + (τ t).η e)) := by
      dsimp [f_t]; rw [max_eq_right h0]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) 1
    refine (Real.rpow_le_rpow hf0 hle1 hp_abs.le).trans
      ((rpow_add_le_const_mul zero_le_one (mul_nonneg (by positivity) (by linarith)) hp_abs).trans
        ?_)
    rw [Real.one_rpow, Real.mul_rpow (by positivity) (by linarith)]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((rpow_add_le_const_mul zero_le_one h0 hp_abs).trans_eq (by rw [Real.one_rpow]; rfl))
      (Real.rpow_nonneg (by positivity) _))) (Real.rpow_nonneg (by norm_num) _)
  let C₀ : ℝ := max (c_lo ^ (-θ * (1 - α))) (δ₀ ^ (1 - α)) / |1 - α|
  let g : Ec × Ei → ℝ := fun e ↦ C₀ * ((f_t e) ^ |1 - α| + (f_c e.1) ^ |1 - α|) + |1 - α|⁻¹
  have hg_m : Measurable g := (measurable_const.mul ((hf_t_m.pow_const _).add
    ((hf_m.comp measurable_fst).pow_const _))).add measurable_const
  have hg_int : Integrable g ν :=
    ((hf_t_int.add (integrable_nu_of_nuc lam (hf_int |1 - α| hp_abs))).const_mul C₀).add
      (integrable_const _)
  have h_top_nu : ∀ᵐ e ∂ν, ∀ z : ℝ, ∀ φ ∈ barPhi t z, 1 + φ * (τ t).η e ≤ f_t e := by
    filter_upwards [hge_nu] with e he z φ hφ
    have hφ_le := abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀ ht'.2.2.2.2.2.1 hφ
    have hη_le : |(τ t).η e| ≤ 1 + max 0 (1 + (τ t).η e) := by
      rw [max_eq_right (by linarith : 0 ≤ 1 + (τ t).η e), abs_le]; constructor <;> linarith
    have hmul : φ * (τ t).η e ≤ c₀⁻¹ * (1 + max 0 (1 + (τ t).η e)) :=
      (le_abs_self _).trans ((abs_mul φ _).le.trans
        (mul_le_mul hφ_le hη_le (abs_nonneg _) (inv_nonneg.mpr hc₀.le)))
    dsimp [f_t]; linarith
  have hpoint {e : Ec × Ei} {mc : Ec → ℝ} (hmc_lo : c_lo ≤ mc e.1) (hmc_hi : mc e.1 ≤ f_c e.1)
      {φ : ℝ} (ha_lo : δ₀ ≤ 1 + φ * (τ t).η e) (ha_hi : 1 + φ * (τ t).η e ≤ f_t e) :
      0 < 1 + φ * (τ t).η e ∧ 0 < mc e.1 ∧
        |relUtilityReal α θ (1 + φ * (τ t).η e) (mc e.1)| ≤ g e ∧
        ‖relUtilityReal α θ (1 + φ * (τ t).η e) (mc e.1) - relUtilityReal α θ 1 1‖ ≤ g e := by
    have ha_pos : 0 < 1 + φ * (τ t).η e := hδ₀_pos.trans_le ha_lo
    have hb_pos : 0 < mc e.1 := hc_lo.trans_le hmc_lo
    let a := 1 + φ * (τ t).η e; let b := mc e.1
    have hsum_ge : (f_t e) ^ |1 - α| ≤ (f_t e) ^ |1 - α| + (f_c e.1) ^ |1 - α| :=
      le_add_of_nonneg_right (Real.rpow_nonneg (zero_le_one.trans (hf_ge1 e.1)) _)
    have hsum_ge' : (f_c e.1) ^ |1 - α| ≤ (f_t e) ^ |1 - α| + (f_c e.1) ^ |1 - α| :=
      le_add_of_nonneg_left (Real.rpow_nonneg (zero_le_one.trans (hf_t_ge1 e)) _)
    have hnorm : |relUtilityReal α θ a b| ≤ C₀ * ((f_t e) ^ |1 - α| + (f_c e.1) ^ |1 - α|) := by
      rw [relUtilityReal_apply, abs_div, Real.mul_rpow ha_pos.le (Real.rpow_pos_of_pos hb_pos _).le,
        ← Real.rpow_mul hb_pos.le,
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hb_pos _)),
        show C₀ * ((f_t e) ^ |1 - α| + (f_c e.1) ^ |1 - α|) =
          (max (c_lo ^ (-θ * (1 - α))) (δ₀ ^ (1 - α)) *
            ((f_t e) ^ |1 - α| + (f_c e.1) ^ |1 - α|)) / |1 - α| from div_mul_eq_mul_div _ _ _]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      rcases lt_or_gt_of_ne hα_ne with hlt | hgt
      · have h1α : 0 < 1 - α := sub_pos.mpr hlt
        have ha_le : a ^ (1 - α) ≤ (f_t e) ^ |1 - α| + (f_c e.1) ^ |1 - α| :=
          calc a ^ (1 - α) ≤ (f_t e) ^ (1 - α) := Real.rpow_le_rpow ha_pos.le ha_hi h1α.le
            _ = (f_t e) ^ |1 - α| := by rw [abs_of_pos h1α]
            _ ≤ _ := hsum_ge
        have hb_le := Real.rpow_le_rpow_of_nonpos hc_lo hmc_lo
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (τ t).θ_nonneg) h1α.le)
        exact (mul_comm (a ^ (1 - α)) _).trans_le (mul_le_mul (hb_le.trans (le_max_left _ _))
          ha_le (Real.rpow_pos_of_pos ha_pos _).le
          (le_max_of_le_left (Real.rpow_nonneg hc_lo.le _)))
      · have h1α : 1 - α < 0 := sub_neg.mpr hgt
        have ha_le := Real.rpow_le_rpow_of_nonpos hδ₀_pos ha_lo h1α.le
        have hexp_le : -θ * (1 - α) ≤ |1 - α| := by
          rw [abs_of_neg h1α]; nlinarith [(τ t).θ_nonneg, (τ t).θ_le_one]
        have hb_le : b ^ (-θ * (1 - α)) ≤ (f_t e) ^ |1 - α| + (f_c e.1) ^ |1 - α| :=
          ((Real.rpow_le_rpow hb_pos.le hmc_hi (mul_nonneg_of_nonpos_of_nonpos
            (neg_nonpos.mpr (τ t).θ_nonneg) h1α.le)).trans
            (Real.rpow_le_rpow_of_exponent_le (hf_ge1 e.1) hexp_le)).trans hsum_ge'
        exact mul_le_mul (ha_le.trans (le_max_right _ _)) hb_le
          (Real.rpow_pos_of_pos hb_pos _).le (le_max_of_le_right (Real.rpow_nonneg hδ₀_pos.le _))
    refine ⟨ha_pos, hb_pos,
      hnorm.trans (le_add_of_nonneg_right (inv_nonneg.mpr (abs_nonneg _))), ?_⟩
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add hnorm (by rw [relUtilityReal_one_one, abs_inv]))
  refine ⟨g, hg_m, hg_int, fun mc hmc ↦ ?_⟩
  have hmc_nu : ∀ᵐ e ∂ν, c_lo ≤ mc e.1 ∧ mc e.1 ≤ f_c e.1 := ae_mu_of_ae_nuc (fun h ↦ h) hmc
  refine ⟨?_, fun z hz hzpos ↦ ?_⟩
  · filter_upwards [hδ₀_zero, ae_restrict_of_ae h_top_nu, ae_restrict_of_ae hmc_nu]
      with e hlo hhi ⟨hm1, hm2⟩ φ hφ
    exact hpoint hm1 hm2 (hlo φ hφ) (hhi 0 φ hφ)
  · have h_K_top : ∀ᵐ e ∂(mfTypeKernel ν τ hη hζ (t, z)),
        ∀ w : ℝ, ∀ φ ∈ barPhi t w, 1 + φ * (τ t).η e ≤ f_t e :=
      ae_iff.mpr (zero_mfTypeKernel_null ν τ hη hζ hz hzpos (ae_iff.mp h_top_nu))
    have h_K_mc : ∀ᵐ e ∂(mfTypeKernel ν τ hη hζ (t, z)), c_lo ≤ mc e.1 ∧ mc e.1 ≤ f_c e.1 :=
      ae_iff.mpr (zero_mfTypeKernel_null ν τ hη hζ hz hzpos (ae_iff.mp hmc_nu))
    filter_upwards [hδ₀_nz z hz hzpos, h_K_top, h_K_mc] with e hlo hhi ⟨hm1, hm2⟩ φ hφ
    exact hpoint hm1 hm2 (hlo φ hφ) (hhi z φ hφ)

/-- **Lemma `lemma:mf_tools` `(iv)` repaired**: `π`-independent dominating `L¹(ν)` majorant
for `𝕋`-almost every `t` across all `φ ∈ barPhi t z`. -/
theorem mf_tools_utility_majorant {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0}
    (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei}
    [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    ∀ᵐ t ∂𝕋, ∃ g : Ec × Ei → ℝ, Measurable g ∧ Integrable g ν ∧
      ∀ π : T → ℝ → ℝ, IsSignalDrivenMFStrategy barPhi π →
        (∀ᵐ e ∂(ν.restrict {e | (τ t).ζ e = 0}), ∀ φ ∈ barPhi t 0,
          0 < 1 + φ * (τ t).η e ∧ 0 < mfMeanJump 𝕋 νi τ π e.1 ∧
          |relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mfMeanJump 𝕋 νi τ π e.1)| ≤ g e ∧
          ‖relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mfMeanJump 𝕋 νi τ π e.1) -
            relUtilityReal (τ t).α (τ t).θ 1 1‖ ≤ g e) ∧
        (∀ z : ℝ, z ≠ 0 → 0 < ν {e | (τ t).ζ e = z} →
          ∀ᵐ e ∂(mfTypeKernel ν τ hη hζ (t, z)), ∀ φ ∈ barPhi t z,
            0 < 1 + φ * (τ t).η e ∧ 0 < mfMeanJump 𝕋 νi τ π e.1 ∧
            |relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mfMeanJump 𝕋 νi τ π e.1)| ≤
              g e ∧
            ‖relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e) (mfMeanJump 𝕋 νi τ π e.1) -
              relUtilityReal (τ t).α (τ t).θ 1 1‖ ≤ g e) := by
  obtain ⟨_, M, c₀, _, hgood_null, hc₀_pos, hgood⟩ := exists_goodMFTypeSet hadm
  obtain ⟨c_bar, hc_bar_pos, h_low⟩ := mf_tools_meanJump_lower hlam hadm haFin hbFin haInf hbInf
  obtain ⟨f_c, hf_m, hf_ge1, hf_int, h_maj⟩ :=
    mf_tools_meanJump_majorant hlam hadm haFin hbFin haInf hbInf
  filter_upwards [ae_iff.mpr hgood_null] with t ht
  obtain ⟨g, hg_m, hg_int, hg_env⟩ := mf_env_utility_majorant (𝕋 := 𝕋) hc₀_pos (hgood t ht)
    haFin hbFin haInf hbInf hc_bar_pos hf_m hf_ge1 hf_int
  exact ⟨g, hg_m, hg_int, fun π hπ ↦
    hg_env (mfMeanJump 𝕋 νi τ π) ((h_low π hπ).2.and (h_maj π hπ))⟩

end UtilityMajorant

end Papers.arxiv_2503_16039

end
