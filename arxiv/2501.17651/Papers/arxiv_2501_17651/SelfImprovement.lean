module

/-
Source paper attribution (adapted work):
Adapted from Juha Kinnunen, Juha Lehrbäck, Antti V. Vähäkangas, and Dachun Yang,
"Self-improving properties of weighted norm inequalities on metric measure spaces",
arXiv:2501.17651 (v1), https://arxiv.org/abs/2501.17651 (Copyright © 2025 the authors),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties
per Section 5). Lean 4 formalization adapted by AI; no endorsement by the authors is implied.
See Papers/arxiv_2501_17651/README.md.
-/

public import Papers.arxiv_2501_17651.MaximalEstimates
public import Papers.arxiv_2501_17651.WhitneyTruncation

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Self-Improvement of Weighted Norm Inequalities and Muckenhoupt Weights

This module formalizes the second half of Section 5 and the main equivalence of Section 1 of
Kinnunen, Lehrbäck, Vähäkangas, and Yang (`arXiv:2501.17651v1`), proving the self-improving
property of weighted $L^p(w\,d\mu)$ norm inequalities for the uncentered Hardy–Littlewood maximal
operator and of Muckenhoupt $A_p$ weights on open-ball doubling metric measure spaces directly via
Whitney Calderón–Zygmund truncations, Tonelli's theorem, and Fatou's lemma — without reverse
Hölder inequalities — together with concrete non-constant power-weight witnesses on
$(\mathbb{R}, \mathrm{volume})$.

## Main declarations

- `Papers.arxiv_2501_17651.selfImproveExp`, `Papers.arxiv_2501_17651.selfImproveExp_def`,
  `Papers.arxiv_2501_17651.selfImproveExp_pos`,
  `Papers.arxiv_2501_17651.selfImproveExp_lt_sub_one`,
  `Papers.arxiv_2501_17651.selfImproveConst`, `Papers.arxiv_2501_17651.selfImproveConst_def`,
  `Papers.arxiv_2501_17651.selfImproveConst_pos`,
  `Papers.arxiv_2501_17651.lintegral_uncenteredMaximalFunction_rpow_sub_selfImproveExp_le`,
  `Papers.arxiv_2501_17651.exists_selfImprove_boundedSupport`: explicit exponent shift
  $\varepsilon(c_\mu, p, C_1) \in (0, p - 1)$ and constant $C(c_\mu, p, C_1)$, and direct
  Whitney–Tonelli–Fatou self-improvement of weighted $L^p(w\,d\mu)$ maximal inequalities on
  nonnegative boundedly supported $L^\infty(\mu)$ functions.
- `Papers.arxiv_2501_17651.apSelfImproveExp`, `Papers.arxiv_2501_17651.apSelfImproveExp_def`,
  `Papers.arxiv_2501_17651.apSelfImproveExp_pos`,
  `Papers.arxiv_2501_17651.apSelfImproveExp_lt_sub_one`,
  `Papers.arxiv_2501_17651.apSelfImproveConst`, `Papers.arxiv_2501_17651.apSelfImproveConst_def`,
  `Papers.arxiv_2501_17651.apSelfImproveConst_pos`,
  `Papers.arxiv_2501_17651.IsMuckenhouptApWeight.selfImprove_of_apCharacteristic_le`,
  `Papers.arxiv_2501_17651.IsMuckenhouptApWeight.selfImprove`,
  `Papers.arxiv_2501_17651.IsMuckenhouptApWeight.exists_selfImprove`: quantitative self-improvement
  $w \in A_p \implies w \in A_{p - \varepsilon}$ with $[w]_{A_{p - \varepsilon}} \le C$ and
  strong-type $(p - \varepsilon, p - \varepsilon)$ weighted maximal boundedness.
- `Papers.arxiv_2501_17651.selfImprove_of_boundedSupport_bound`,
  `Papers.arxiv_2501_17651.exists_selfImprove_of_boundedSupport_bound`: full
  $L^{p - \varepsilon}(w\,d\mu)$ self-improvement of weighted maximal norm inequalities assumed only
  for nonnegative boundedly supported $L^\infty(\mu)$ test functions.
- `Papers.arxiv_2501_17651.tfae_weighted_maximal_muckenhoupt`: three-way equivalence between
  weighted $L^p(w\,d\mu)$ maximal bounds on boundedly supported $L^\infty(\mu)$ functions,
  membership $w \in A_p(\mu)$, and weighted strong-type $(p, p)$ maximal boundedness on all of
  $L^p(w\,d\mu)$.
- `Papers.arxiv_2501_17651.isMuckenhouptApWeight_two_realAbsSqrt`,
  `Papers.arxiv_2501_17651.not_isMuckenhouptApWeight_three_halves_realAbsSqrt`,
  `Papers.arxiv_2501_17651.exists_selfImprove_realAbsSqrt`,
  `Papers.arxiv_2501_17651.isMetricWeight_real_abs`,
  `Papers.arxiv_2501_17651.not_isMuckenhouptApWeight_two_real_abs`: non-constant power-weight
  witnesses $w(x) = |x|^{1/2} \in A_2(\mathbb{R}) \setminus A_{3/2}(\mathbb{R})$ (forcing
  $0 < \varepsilon < 1/2$) and $w(x) = |x| \notin A_2(\mathbb{R})$ on
  $(\mathbb{R}, \mathrm{volume})$.

## Source correspondence

- `arXiv:2501.17651v1`, Section 1:
  - Lines 282–293 (`\label{as1}`, `\label{as2}`, `\label{as3}`, `\eqref{e.Bint1}`):
    `Papers.arxiv_2501_17651.tfae_weighted_maximal_muckenhoupt`.
- `arXiv:2501.17651v1`, Section 5 (`\label{s.si_wne}`):
  - Lines 884–980 (`\label{l.max_impro}`, `\eqref{e.assumed_M}`, `\eqref{e.star}`,
    `\eqref{e.collash}`, `\eqref{e.collas}`): `Papers.arxiv_2501_17651.selfImproveExp`,
    `Papers.arxiv_2501_17651.selfImproveConst`,
    `Papers.arxiv_2501_17651.lintegral_uncenteredMaximalFunction_rpow_sub_selfImproveExp_le`,
    `Papers.arxiv_2501_17651.exists_selfImprove_boundedSupport`.
  - Lines 985–1009 (`\label{t.max_impro_ap}`, `\eqref{e.final}`):
    `Papers.arxiv_2501_17651.apSelfImproveExp`, `Papers.arxiv_2501_17651.apSelfImproveConst`,
    `Papers.arxiv_2501_17651.IsMuckenhouptApWeight.selfImprove_of_apCharacteristic_le`,
    `Papers.arxiv_2501_17651.IsMuckenhouptApWeight.selfImprove`,
    `Papers.arxiv_2501_17651.IsMuckenhouptApWeight.exists_selfImprove`.
  - Lines 1028–1041 (`\label{c.other_way}`):
    `Papers.arxiv_2501_17651.selfImprove_of_boundedSupport_bound`,
    `Papers.arxiv_2501_17651.exists_selfImprove_of_boundedSupport_bound`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_17651

/-! ### 1. Direct Whitney–Tonelli–Fatou Self-Improvement on Bounded-Support Functions -/

section BoundedSupportSelfImprovement

/-- Explicit self-improvement exponent shift `ε(cμ, p, C₁)` depending only on the open-ball
doubling constant `cμ`, the exponent `p`, and the weighted $L^p$ maximal constant `C₁`. -/
noncomputable def selfImproveExp (cμ p C₁ : ℝ) : ℝ :=
  let K := max 1 (cμ ^ (9 * p) * C₁)
  min ((p - 1) / 2) (p / (2 * K + 1))

/-- Definitional unfolding of `MeasureTheory.selfImproveExp`. -/
theorem selfImproveExp_def (cμ p C₁ : ℝ) :
    selfImproveExp cμ p C₁ =
      let K := max 1 (cμ ^ (9 * p) * C₁); min ((p - 1) / 2) (p / (2 * K + 1)) := rfl

/-- Strict positivity `0 < selfImproveExp cμ p C₁` whenever `1 < p`. -/
theorem selfImproveExp_pos {cμ p C₁ : ℝ} (hp : 1 < p) : 0 < selfImproveExp cμ p C₁ := by
  rw [selfImproveExp_def]
  have hK : 1 ≤ max 1 (cμ ^ (9 * p) * C₁) := le_max_left _ _
  exact lt_min (half_pos (sub_pos.mpr hp)) (div_pos (zero_lt_one.trans hp) (by linarith))

/-- Upper bound `selfImproveExp cμ p C₁ < p - 1` whenever `1 < p`. -/
theorem selfImproveExp_lt_sub_one {cμ p C₁ : ℝ} (hp : 1 < p) :
    selfImproveExp cμ p C₁ < p - 1 :=
  (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hp))

/-- Explicit self-improvement constant `C(cμ, p, C₁)` depending only on `cμ`, `p`, and `C₁`. -/
noncomputable def selfImproveConst (cμ p C₁ : ℝ) : ℝ := 2 * max 1 (cμ ^ (9 * p) * C₁)

/-- Definitional unfolding of `MeasureTheory.selfImproveConst`. -/
theorem selfImproveConst_def (cμ p C₁ : ℝ) :
    selfImproveConst cμ p C₁ = 2 * max 1 (cμ ^ (9 * p) * C₁) := rfl

/-- Strict positivity `0 < selfImproveConst cμ p C₁` for all real parameters. -/
theorem selfImproveConst_pos (cμ p C₁ : ℝ) : 0 < selfImproveConst cμ p C₁ := by
  rw [selfImproveConst_def]
  linarith [le_max_left 1 (cμ ^ (9 * p) * C₁)]

private lemma selfImproveExp_mul_div_le_half {cμ p C₁ : ℝ} (hp : 1 < p) :
    max 1 (cμ ^ (9 * p) * C₁) *
        (selfImproveExp cμ p C₁ / (p - selfImproveExp cμ p C₁)) ≤ 1 / 2 := by
  let K := max 1 (cμ ^ (9 * p) * C₁); let ε := selfImproveExp cμ p C₁
  have h2K1 : 0 < 2 * K + 1 := by linarith [le_max_left 1 (cμ ^ (9 * p) * C₁)]
  have hpε_pos : 0 < p - ε := by linarith [selfImproveExp_lt_sub_one (cμ := cμ) (C₁ := C₁) hp]
  have hmul : ε * (2 * K + 1) ≤ p := (le_div_iff₀ h2K1).mp (min_le_right _ _)
  rw [show K * (ε / (p - ε)) = K * ε / (p - ε) by ring, div_le_div_iff₀ hpε_pos zero_lt_two]
  linarith

private lemma memLp_top_metricWeightMeasure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {E : Type*} [NormedAddCommGroup E] {μ : Measure X} {w : X → ℝ}
    (hw : IsMetricWeight μ w) {f : X → E} (hf : MemLp f ⊤ μ) :
    MemLp f ⊤ (metricWeightMeasure μ w) := by
  have hf_meas : AEStronglyMeasurable f (metricWeightMeasure μ w) :=
    hw.aestronglyMeasurable_metricWeightMeasure_iff.mpr hf.aestronglyMeasurable
  rw [memLp_iff, eLpNorm_exponent_top hf_meas, eLpNormEssSup_eq_essSup_eNorm]
  have hae_μ : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f ⊤ μ := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  have hae_ν : ∀ᵐ x ∂metricWeightMeasure μ w, ‖f x‖ₑ ≤ eLpNorm f ⊤ μ :=
    hw.ae_metricWeightMeasure_iff.mpr hae_μ
  exact (essSup_le_of_ae_le _ hae_ν).trans_lt (memLp_iff.mp hf)

private lemma lintegral_enorm_rpow_lt_top_of_memLp {X : Type*} [MeasurableSpace X]
    {E : Type*} [NormedAddCommGroup E] {ν : Measure X} {p : ℝ} (hp : 0 < p) {g : X → E}
    (hg : MemLp g (ENNReal.ofReal p) ν) :
    ∫⁻ x, ‖g x‖ₑ ^ p ∂ν < ∞ := by
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hq_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have heLp := memLp_iff.mp hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le] at heLp
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at heLp
  exact lt_irrefl ∞ heLp

private lemma memLp_of_lintegral_enorm_rpow_lt_top {X : Type*} [MeasurableSpace X]
    {E : Type*} [NormedAddCommGroup E] {ν : Measure X} {p : ℝ} (hp : 0 < p) {g : X → E}
    (hg_meas : AEStronglyMeasurable g ν) (hg_int : ∫⁻ x, ‖g x‖ₑ ^ p ∂ν < ∞) :
    MemLp g (ENNReal.ofReal p) ν := by
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hq_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hg_meas,
    ENNReal.toReal_ofReal hp.le]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hg_int.ne

section Helpers

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

private lemma setLIntegral_compl_maxSuperlevelSet_rpow_le [IsBorelRegularMetricMeasure μ]
    {cμ p C₁ : ℝ} (hdoub : IsOpenBallDoubling cμ μ) (hp : 1 < p) {w : X → ℝ}
    (hw : IsMetricWeight μ w)
    (hM : ∀ g : X → ℝ, MemLp g (ENNReal.ofReal p) (metricWeightMeasure μ w) →
      ∫⁻ x, TauCeti.uncenteredMaximalFunction μ g x ^ p ∂metricWeightMeasure μ w ≤
        ENNReal.ofReal C₁ * ∫⁻ x, ‖g x‖ₑ ^ p ∂metricWeightMeasure μ w)
    {f : X → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_bdd : MemLp f ⊤ μ) (hf_supp : HasBoundedSupport f)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in (maxSuperlevelSet μ f t)ᶜ,
        TauCeti.uncenteredMaximalFunction μ f x ^ p ∂metricWeightMeasure μ w ≤
      ENNReal.ofReal (max 1 (cμ ^ (9 * p) * C₁)) *
        ((∫⁻ x in (maxSuperlevelSet μ f t)ᶜ,
            ENNReal.ofReal (f x) ^ p ∂metricWeightMeasure μ w) +
          ENNReal.ofReal (t ^ p) * metricWeightMeasure μ w (maxSuperlevelSet μ f t)) := by
  let ν := metricWeightMeasure μ w
  let E := maxSuperlevelSet μ f t
  let K := max 1 (cμ ^ (9 * p) * C₁)
  have hp_pos : 0 < p := zero_lt_one.trans hp
  by_cases hEt : E = Set.univ
  · simp [E, hEt]
  · let ft := whitneyTruncation hdoub f t
    have hE_meas : MeasurableSet E := measurableSet_maxSuperlevelSet μ f t
    have hf_top_ν : MemLp f ⊤ ν := memLp_top_metricWeightMeasure hw hf_bdd
    have hf_Lp : MemLp f (ENNReal.ofReal p) ν :=
      hf_supp.memLp_of_memLp_top hf_top_ν hw.metricWeightMeasure_ball_lt_top (ENNReal.ofReal p)
    have hf_int : ∫⁻ x, ‖f x‖ₑ ^ p ∂ν < ∞ := lintegral_enorm_rpow_lt_top_of_memLp hp_pos hf_Lp
    have hMf_int : ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂ν < ∞ :=
      (hM f hf_Lp).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_int)
    have hνE_lt_top : ν E < ∞ := by
      have htp_pos : ENNReal.ofReal (t ^ p) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht p)).ne'
      have hmarkov : ENNReal.ofReal (t ^ p) * ν E ≤
          ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂ν := by
        calc ENNReal.ofReal (t ^ p) * ν E
          _ = ∫⁻ _ in E, ENNReal.ofReal (t ^ p) ∂ν := (setLIntegral_const E _).symm
          _ ≤ ∫⁻ x in E, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂ν := by
              refine setLIntegral_mono' hE_meas fun x hx ↦ ?_
              rw [← ENNReal.ofReal_rpow_of_pos ht]
              exact ENNReal.rpow_le_rpow (mem_maxSuperlevelSet_iff.mp hx).le hp_pos.le
          _ ≤ ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂ν := setLIntegral_le_lintegral _ _
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top htp_pos] at hmarkov
      exact lt_irrefl ∞ (hmarkov.trans_lt hMf_int)
    have hft_Ec : ∫⁻ x in Eᶜ, ‖ft x‖ₑ ^ p ∂ν = ∫⁻ x in Eᶜ, ENNReal.ofReal (f x) ^ p ∂ν :=
      setLIntegral_congr_fun hE_meas.compl fun x hx ↦ by
        dsimp [ft]; rw [whitneyTruncation_of_notMem hdoub f t hx, Real.eNorm_eq_ofReal (hf_nn x)]
    have hc4p_eq : ((cμ ^ 4 : ℝ) * t) ^ p = cμ ^ (4 * p) * t ^ p := by
      rw [Real.mul_rpow (pow_nonneg hdoub.pos.le 4) ht.le, ← Real.rpow_natCast cμ 4,
        ← Real.rpow_mul hdoub.pos.le, Nat.cast_ofNat]
    have hft_E : ∫⁻ x in E, ‖ft x‖ₑ ^ p ∂ν ≤
        ENNReal.ofReal (cμ ^ (4 * p)) * (ENNReal.ofReal (t ^ p) * ν E) := by
      calc ∫⁻ x in E, ‖ft x‖ₑ ^ p ∂ν
        _ ≤ ∫⁻ _ in E, ENNReal.ofReal (((cμ ^ 4 : ℝ) * t) ^ p) ∂ν := by
            refine setLIntegral_mono' hE_meas fun x hx ↦ ?_
            have hft_nn : 0 ≤ ft x := whitneyTruncation_nonneg hdoub hf_nn t x
            rw [Real.eNorm_eq_ofReal hft_nn, ENNReal.ofReal_rpow_of_nonneg hft_nn hp_pos.le]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hft_nn
              (whitneyTruncation_le_on_maxSuperlevelSet hdoub ht.le hEt hx) hp_pos.le)
        _ = ENNReal.ofReal (cμ ^ (4 * p)) * (ENNReal.ofReal (t ^ p) * ν E) := by
            rw [setLIntegral_const, hc4p_eq,
              ENNReal.ofReal_mul (Real.rpow_nonneg hdoub.pos.le _), mul_assoc]
    have hft_split : ∫⁻ x, ‖ft x‖ₑ ^ p ∂ν =
        (∫⁻ x in E, ‖ft x‖ₑ ^ p ∂ν) + ∫⁻ x in Eᶜ, ‖ft x‖ₑ ^ p ∂ν :=
      (lintegral_add_compl _ hE_meas).symm
    have hft_int_lt_top : ∫⁻ x, ‖ft x‖ₑ ^ p ∂ν < ∞ := by
      rw [hft_split]
      refine ENNReal.add_lt_top.mpr ⟨hft_E.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hνE_lt_top)), ?_⟩
      have heq_Ec : ∫⁻ x in Eᶜ, ‖ft x‖ₑ ^ p ∂ν = ∫⁻ x in Eᶜ, ‖f x‖ₑ ^ p ∂ν :=
        setLIntegral_congr_fun hE_meas.compl fun x hx ↦ by
          dsimp [ft]; rw [whitneyTruncation_of_notMem hdoub f t hx]
      exact heq_Ec.trans_lt ((setLIntegral_le_lintegral _ _).trans_lt hf_int)
    have hft_Lp : MemLp ft (ENNReal.ofReal p) ν :=
      memLp_of_lintegral_enorm_rpow_lt_top hp_pos
        (aestronglyMeasurable_whitneyTruncation hdoub hf_top_ν.aestronglyMeasurable t)
        hft_int_lt_top
    have hc5p_dom : ∫⁻ x in Eᶜ, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂ν ≤
        ENNReal.ofReal (cμ ^ (5 * p)) * ∫⁻ x, TauCeti.uncenteredMaximalFunction μ ft x ^ p ∂ν := by
      calc ∫⁻ x in Eᶜ, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂ν
        _ ≤ ∫⁻ x in Eᶜ, ENNReal.ofReal (cμ ^ (5 * p)) *
              TauCeti.uncenteredMaximalFunction μ ft x ^ p ∂ν := by
            refine setLIntegral_mono' hE_meas.compl fun x hx ↦ ?_
            have hdom := hdoub.uncenteredMaximalFunction_le_mul_whitneyTruncation hf_bdd hf_nn hx
            refine (ENNReal.rpow_le_rpow hdom hp_pos.le).trans_eq ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
              ENNReal.ofReal_rpow_of_pos (pow_pos hdoub.pos 5),
              ← Real.rpow_natCast cμ 5, ← Real.rpow_mul hdoub.pos.le, Nat.cast_ofNat]
        _ = ENNReal.ofReal (cμ ^ (5 * p)) *
              ∫⁻ x in Eᶜ, TauCeti.uncenteredMaximalFunction μ ft x ^ p ∂ν :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (cμ ^ (5 * p)) * ∫⁻ x, TauCeti.uncenteredMaximalFunction μ ft x ^ p ∂ν :=
            mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    rcases le_or_gt C₁ 0 with hC₁ | hC₁
    · have hM0 : ∫⁻ x, TauCeti.uncenteredMaximalFunction μ ft x ^ p ∂ν = 0 :=
        nonpos_iff_eq_zero.mp ((hM ft hft_Lp).trans_eq (by simp [ENNReal.ofReal_of_nonpos hC₁]))
      exact (hc5p_dom.trans_eq (by rw [hM0, mul_zero])).trans zero_le
    · have hft_tot : ∫⁻ x, ‖ft x‖ₑ ^ p ∂ν ≤ ENNReal.ofReal (cμ ^ (4 * p)) *
          ((∫⁻ x in Eᶜ, ENNReal.ofReal (f x) ^ p ∂ν) + ENNReal.ofReal (t ^ p) * ν E) := by
        have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (cμ ^ (4 * p)) :=
          ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
            (Real.one_le_rpow hdoub.one_le (by positivity))
        rw [hft_split, hft_Ec, add_comm, mul_add]
        exact add_le_add (by simpa only [one_mul] using mul_le_mul_left h1_le _) hft_E
      have hprod_le : ENNReal.ofReal (cμ ^ (5 * p)) *
          (ENNReal.ofReal C₁ * ENNReal.ofReal (cμ ^ (4 * p))) ≤ ENNReal.ofReal K := by
        rw [← ENNReal.ofReal_mul hC₁.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hdoub.pos.le _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow9 : cμ ^ (5 * p) * (C₁ * cμ ^ (4 * p)) = cμ ^ (9 * p) * C₁ := by
          rw [show cμ ^ (5 * p) * (C₁ * cμ ^ (4 * p)) = (cμ ^ (5 * p) * cμ ^ (4 * p)) * C₁ by ring,
            ← Real.rpow_add hdoub.pos, show 5 * p + 4 * p = 9 * p by ring]
        exact hpow9.trans_le (le_max_right _ _)
      refine (hc5p_dom.trans (mul_le_mul_right ((hM ft hft_Lp).trans
        (mul_le_mul_right hft_tot _)) _)).trans ?_
      rw [← mul_assoc _ _ ((∫⁻ x in Eᶜ, ENNReal.ofReal (f x) ^ p ∂ν) + _), ← mul_assoc]
      exact mul_le_mul_left (by simpa only [mul_assoc] using hprod_le) _

private lemma setLIntegral_Ioi_compl_maxSuperlevelSet_eq {ν : Measure X} [SigmaFinite ν]
    {f : X → ℝ} (hf_bdd : MemLp f ⊤ μ) {u : X → ℝ≥0∞} (hu : AEMeasurable u ν) {t₀ ε : ℝ}
    (ht₀ : 0 < t₀) (hε : 0 < ε) :
    ∫⁻ t in Ioi t₀, ENNReal.ofReal (t ^ (-1 - ε)) *
        ∫⁻ x in (maxSuperlevelSet μ f t)ᶜ, u x ∂ν =
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ x, u x *
          ENNReal.ofReal (max t₀ (TauCeti.uncenteredMaximalFunction μ f x).toReal ^ (-ε)) ∂ν := by
  let M : X → ℝ≥0∞ := TauCeti.uncenteredMaximalFunction μ f
  have hM_meas : Measurable M := TauCeti.measurable_uncenteredMaximalFunction μ f
  let u₀ : X → ℝ≥0∞ := hu.mk u
  have hu₀ : Measurable u₀ := hu.measurable_mk
  have hu_ae : u =ᵐ[ν] u₀ := hu.ae_eq_mk
  let F : ℝ → X → ℝ≥0∞ := fun t x ↦
    ENNReal.ofReal (t ^ (-1 - ε)) * (maxSuperlevelSet μ f t)ᶜ.indicator u₀ x
  have hF_uncurry : Measurable (Function.uncurry F) := by
    have hset : MeasurableSet {q : ℝ × X | M q.2 ≤ ENNReal.ofReal q.1} :=
      measurableSet_le (hM_meas.comp measurable_snd) measurable_fst.ennreal_ofReal
    have heq : Function.uncurry F = fun q : ℝ × X ↦
        ENNReal.ofReal (q.1 ^ (-1 - ε)) *
          {q : ℝ × X | M q.2 ≤ ENNReal.ofReal q.1}.indicator (fun q ↦ u₀ q.2) q := by
      ext ⟨t, x⟩
      have hmem : x ∈ (maxSuperlevelSet μ f t)ᶜ ↔ M x ≤ ENNReal.ofReal t := by
        simp [M, mem_maxSuperlevelSet_iff]
      by_cases hx : M x ≤ ENNReal.ofReal t <;> simp [F, hmem, hx]
    rw [heq]
    exact (measurable_fst.pow_const (-1 - ε)).ennreal_ofReal.mul
      ((hu₀.comp measurable_snd).indicator hset)
  have hlhs_eq : (∫⁻ t in Ioi t₀, ENNReal.ofReal (t ^ (-1 - ε)) *
        ∫⁻ x in (maxSuperlevelSet μ f t)ᶜ, u x ∂ν) = ∫⁻ t in Ioi t₀, ∫⁻ x, F t x ∂ν := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hS : MeasurableSet (maxSuperlevelSet μ f t)ᶜ :=
      (measurableSet_maxSuperlevelSet μ f t).compl
    rw [setLIntegral_congr_fun_ae hS (hu_ae.mono fun _ hx _ ↦ hx), ← lintegral_indicator hS,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hlhs_eq, lintegral_lintegral_swap hF_uncurry.aemeasurable]
  have hinner : ∀ x : X, ∫⁻ t in Ioi t₀, F t x =
      ENNReal.ofReal ε⁻¹ * (u₀ x * ENNReal.ofReal (max t₀ (M x).toReal ^ (-ε))) := fun x ↦ by
    let mx := (M x).toReal
    have hMx_ne_top : M x ≠ ∞ := (uncenteredMaximalFunction_lt_top_of_memLp_top hf_bdd x).ne
    have hne : ∀ᵐ t ∂volume.restrict (Ioi t₀), t ≠ mx :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (μ := volume) mx))
    have hae_ind : (fun t ↦ F t x) =ᵐ[volume.restrict (Ioi t₀)] fun t ↦
        (Ioi (max t₀ mx)).indicator (fun s ↦ ENNReal.ofReal (s ^ (-1 - ε))) t * u₀ x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with t ht₀t ht_ne
      have hSc : x ∈ (maxSuperlevelSet μ f t)ᶜ ↔ mx ≤ t := by
        rw [mem_compl_iff, mem_maxSuperlevelSet_iff, not_lt]
        exact ENNReal.le_ofReal_iff_toReal_le hMx_ne_top (ht₀.trans ht₀t).le
      have hIoi : t ∈ Ioi (max t₀ mx) ↔ mx ≤ t := by
        rw [mem_Ioi, max_lt_iff, and_iff_right (mem_Ioi.mp ht₀t)]
        exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle ht_ne.symm⟩
      dsimp [F]
      by_cases hmx : mx ≤ t
      · rw [indicator_of_mem (hSc.mpr hmx), indicator_of_mem (hIoi.mpr hmx)]
      · rw [indicator_of_notMem (mt hSc.mp hmx), indicator_of_notMem (mt hIoi.mp hmx),
          mul_zero, zero_mul]
    have hmax_pos : 0 < max t₀ mx := ht₀.trans_le (le_max_left _ _)
    have hind_meas : Measurable ((Ioi (max t₀ mx)).indicator
        fun s : ℝ ↦ ENNReal.ofReal (s ^ (-1 - ε))) :=
      ((measurable_id.pow_const (-1 - ε)).ennreal_ofReal).indicator measurableSet_Ioi
    rw [lintegral_congr_ae hae_ind, lintegral_mul_const (u₀ x) hind_meas,
      lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi (le_max_left t₀ mx)),
      TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith : -1 - ε < -1) hmax_pos]
    have hval : -(max t₀ mx) ^ (-1 - ε + 1) / (-1 - ε + 1) = ε⁻¹ * max t₀ mx ^ (-ε) := by
      rw [show -1 - ε + 1 = -ε by ring]; field_simp [hε.ne']
    rw [hval, ENNReal.ofReal_mul (inv_nonneg.mpr hε.le)]; ring
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact congrArg _ (lintegral_congr_ae (hu_ae.symm.mono fun x hx ↦ by dsimp [M]; rw [hx]))

private lemma setLIntegral_Ioi_maxSuperlevelSet_le {ν : Measure X} [SigmaFinite ν]
    {f : X → ℝ} (hf_bdd : MemLp f ⊤ μ) {p t₀ ε : ℝ} (ht₀ : 0 < t₀) (hε_lt : ε < p - 1) :
    ∫⁻ t in Ioi t₀, ENNReal.ofReal (t ^ (p - 1 - ε)) * ν (maxSuperlevelSet μ f t) ≤
      ENNReal.ofReal (p - ε)⁻¹ * ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p *
        ENNReal.ofReal (max t₀ (TauCeti.uncenteredMaximalFunction μ f x).toReal ^ (-ε)) ∂ν := by
  let M : X → ℝ≥0∞ := TauCeti.uncenteredMaximalFunction μ f
  have hM_meas : Measurable M := TauCeti.measurable_uncenteredMaximalFunction μ f
  have hpε_pos : 0 < p - ε := by linarith
  let G : ℝ → X → ℝ≥0∞ := fun t x ↦
    (maxSuperlevelSet μ f t).indicator (fun _ ↦ ENNReal.ofReal (t ^ (p - 1 - ε))) x
  have hG_uncurry : Measurable (Function.uncurry G) := by
    have hset : MeasurableSet {q : ℝ × X | ENNReal.ofReal q.1 < M q.2} :=
      measurableSet_lt measurable_fst.ennreal_ofReal (hM_meas.comp measurable_snd)
    have heq : Function.uncurry G = {q : ℝ × X | ENNReal.ofReal q.1 < M q.2}.indicator
        (fun q ↦ ENNReal.ofReal (q.1 ^ (p - 1 - ε))) := by
      ext ⟨t, x⟩; by_cases hx : ENNReal.ofReal t < M x <;> simp [G, M, mem_maxSuperlevelSet_iff, hx]
    rw [heq]
    exact ((measurable_fst.pow_const (p - 1 - ε)).ennreal_ofReal).indicator hset
  have hlhs_eq : (∫⁻ t in Ioi t₀, ENNReal.ofReal (t ^ (p - 1 - ε)) *
        ν (maxSuperlevelSet μ f t)) = ∫⁻ t in Ioi t₀, ∫⁻ x, G t x ∂ν :=
    setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [lintegral_indicator (measurableSet_maxSuperlevelSet μ f t), setLIntegral_const, mul_comm]
  rw [hlhs_eq, lintegral_lintegral_swap hG_uncurry.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  let mx := (M x).toReal
  have hMx_lt_top : M x < ∞ := uncenteredMaximalFunction_lt_top_of_memLp_top hf_bdd x
  rcases le_or_gt mx t₀ with hle | hgt
  · have hzero : ∫⁻ t in Ioi t₀, G t x = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioi
        (g := fun _ ↦ 0) fun t (ht : t₀ < t) ↦ ?_).trans lintegral_zero
      refine indicator_of_notMem (fun hmem ↦ ?_) _
      have hlt : M x ≤ ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_toReal hMx_lt_top.ne]; exact ENNReal.ofReal_le_ofReal (hle.trans ht.le)
      exact not_lt_of_ge hlt (mem_maxSuperlevelSet_iff.mp hmem)
    rw [hzero]; exact zero_le
  · have hmx_pos : 0 < mx := ht₀.trans hgt
    have hind_eq : ∫⁻ t in Ioi t₀, G t x = ∫⁻ t in Ioo t₀ mx, ENNReal.ofReal (t ^ (p - 1 - ε)) := by
      have hcongr : ∫⁻ t in Ioi t₀, G t x = ∫⁻ t in Ioi t₀,
          (Ioo t₀ mx).indicator (fun s ↦ ENNReal.ofReal (s ^ (p - 1 - ε))) t := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : t₀ < t) ↦ ?_
        have hiff : x ∈ maxSuperlevelSet μ f t ↔ t ∈ Ioo t₀ mx := by
          rw [mem_maxSuperlevelSet_iff,
            ENNReal.ofReal_lt_iff_lt_toReal (ht₀.trans ht).le hMx_lt_top.ne, mem_Ioo]
          exact ⟨fun h ↦ ⟨ht, h⟩, fun h ↦ h.2⟩
        dsimp [G]
        by_cases htm : t ∈ Ioo t₀ mx
        · rw [indicator_of_mem (hiff.mpr htm), indicator_of_mem htm]
        · rw [indicator_of_notMem (mt hiff.mp htm), indicator_of_notMem htm]
      rw [hcongr, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (fun s (hs : s ∈ Ioo t₀ mx) ↦ hs.1)]
    have hsub : Ioo t₀ mx ⊆ Ioo 0 mx := fun s hs ↦ ⟨ht₀.trans hs.1, hs.2⟩
    rw [hind_eq]
    refine (lintegral_mono_set hsub).trans_eq ?_
    rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : -1 < p - 1 - ε) hmx_pos.le,
      show p - 1 - ε + 1 = p - ε by ring, max_eq_right hgt.le, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr hpε_pos.le)]
    congr 1
    rw [show p - ε = p + (-ε) by ring, Real.rpow_add hmx_pos,
      ENNReal.ofReal_mul (Real.rpow_nonneg hmx_pos.le p),
      ← ENNReal.ofReal_rpow_of_pos hmx_pos, ENNReal.ofReal_toReal hMx_lt_top.ne]

private lemma lintegral_mul_max_rpow_uncenteredMaximalFunction_le
    [IsBorelRegularMetricMeasure μ] [Nonempty X] {cμ p C₁ : ℝ}
    (hdoub : IsOpenBallDoubling cμ μ) (hp : 1 < p) {w : X → ℝ} (hw : IsMetricWeight μ w)
    (hM : ∀ g : X → ℝ, MemLp g (ENNReal.ofReal p) (metricWeightMeasure μ w) →
      ∫⁻ x, TauCeti.uncenteredMaximalFunction μ g x ^ p ∂metricWeightMeasure μ w ≤
        ENNReal.ofReal C₁ * ∫⁻ x, ‖g x‖ₑ ^ p ∂metricWeightMeasure μ w)
    {f : X → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_bdd : MemLp f ⊤ μ) (hf_supp : HasBoundedSupport f)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p *
        ENNReal.ofReal (max t₀ (TauCeti.uncenteredMaximalFunction μ f x).toReal ^
          (-selfImproveExp cμ p C₁)) ∂metricWeightMeasure μ w ≤
      ENNReal.ofReal (selfImproveConst cμ p C₁) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ (p - selfImproveExp cμ p C₁) ∂metricWeightMeasure μ w := by
  let ν := metricWeightMeasure μ w
  have : SigmaFinite ν := hw.sigmaFinite_metricWeightMeasure
  let K := max 1 (cμ ^ (9 * p) * C₁); let ε := selfImproveExp cμ p C₁
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hε_pos : 0 < ε := selfImproveExp_pos hp
  have hε_lt : ε < p - 1 := selfImproveExp_lt_sub_one hp
  have hpε_pos : 0 < p - ε := by linarith
  have hK_pos : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let M : X → ℝ≥0∞ := TauCeti.uncenteredMaximalFunction μ f
  let m : X → ℝ := fun x ↦ (M x).toReal
  have hM_meas : Measurable M := TauCeti.measurable_uncenteredMaximalFunction μ f
  let J : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (f x) ^ (p - ε) ∂ν
  let I : ℝ≥0∞ := ∫⁻ x, M x ^ p * ENNReal.ofReal (max t₀ (m x) ^ (-ε)) ∂ν
  have hf_top_ν : MemLp f ⊤ ν := memLp_top_metricWeightMeasure hw hf_bdd
  have hf_Lp : MemLp f (ENNReal.ofReal p) ν :=
    hf_supp.memLp_of_memLp_top hf_top_ν hw.metricWeightMeasure_ball_lt_top (ENNReal.ofReal p)
  have hMf_int : ∫⁻ x, M x ^ p ∂ν < ∞ := (hM f hf_Lp).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_enorm_rpow_lt_top_of_memLp hp_pos hf_Lp))
  have hcollash : (∫⁻ t in Ioi t₀, ENNReal.ofReal (t ^ (-1 - ε)) *
        ∫⁻ x in (maxSuperlevelSet μ f t)ᶜ, M x ^ p ∂ν) ≤
      ENNReal.ofReal K * ((∫⁻ t in Ioi t₀, ENNReal.ofReal (t ^ (-1 - ε)) *
          ∫⁻ x in (maxSuperlevelSet μ f t)ᶜ, ENNReal.ofReal (f x) ^ p ∂ν) +
        ∫⁻ t in Ioi t₀, ENNReal.ofReal (t ^ (p - 1 - ε)) * ν (maxSuperlevelSet μ f t)) := by
    have hant : Antitone (fun t : ℝ ↦ ν (maxSuperlevelSet μ f t)) :=
      fun _ _ hle ↦ measure_mono fun _ hx ↦ (ENNReal.ofReal_le_ofReal hle).trans_lt hx
    have hterm2_meas : Measurable (fun t : ℝ ↦
        ENNReal.ofReal (t ^ (p - 1 - ε)) * ν (maxSuperlevelSet μ f t)) :=
      (measurable_id.pow_const _).ennreal_ofReal.mul hant.measurable
    rw [← lintegral_add_right' _ hterm2_meas.aemeasurable.restrict,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun t (ht : t₀ < t) ↦ ?_
    have ht_pos : 0 < t := ht₀.trans ht
    have hstar := setLIntegral_compl_maxSuperlevelSet_rpow_le hdoub hp hw hM hf_nn hf_bdd
      hf_supp ht_pos
    have ht_pow : ENNReal.ofReal (t ^ (-1 - ε)) * ENNReal.ofReal (t ^ p) =
        ENNReal.ofReal (t ^ (p - 1 - ε)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_add ht_pos,
        show -1 - ε + p = p - 1 - ε by ring]
    refine (mul_le_mul_right hstar _).trans_eq (by rw [← ht_pow]; ring)
  have hswap1 := setLIntegral_Ioi_compl_maxSuperlevelSet_eq (ν := ν) hf_bdd
    (hM_meas.pow_const p).aemeasurable ht₀ hε_pos
  have hswap2 := setLIntegral_Ioi_compl_maxSuperlevelSet_eq (ν := ν) hf_bdd
    ((hf_top_ν.aestronglyMeasurable.aemeasurable.ennreal_ofReal).pow_const p) ht₀ hε_pos
  have hdom_f : ∫⁻ x, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (max t₀ (m x) ^ (-ε)) ∂ν ≤ J := by
    refine lintegral_mono_ae ((hw.ae_metricWeightMeasure_iff.mpr
      (hdoub.ae_le_toReal_uncenteredMaximalFunction hf_bdd hf_supp hf_nn)).mono fun x hx ↦ ?_)
    rcases (hf_nn x).eq_or_lt with h0 | hpos
    · simp [← h0, ENNReal.zero_rpow_of_pos hp_pos, ENNReal.zero_rpow_of_pos hpε_pos]
    · have hpow_le : max t₀ (m x) ^ (-ε) ≤ f x ^ (-ε) :=
        Real.rpow_le_rpow_of_nonpos hpos (hx.trans (le_max_right t₀ (m x)))
          (neg_nonpos.mpr hε_pos.le)
      refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hpow_le) _).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le p),
        ← Real.rpow_add hpos, ← sub_eq_add_neg, ← ENNReal.ofReal_rpow_of_pos hpos]
  have hswap3 := setLIntegral_Ioi_maxSuperlevelSet_le (ν := ν) hf_bdd ht₀ hε_lt
  rw [hswap1, hswap2] at hcollash
  have hcomb1 : ENNReal.ofReal ε⁻¹ * I ≤
      ENNReal.ofReal K * (ENNReal.ofReal ε⁻¹ * J + ENNReal.ofReal (p - ε)⁻¹ * I) :=
    hcollash.trans (mul_le_mul_right (add_le_add (mul_le_mul_right hdom_f _) hswap3) _)
  have hε_inv : ENNReal.ofReal ε * ENNReal.ofReal ε⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hε_pos.le, mul_inv_cancel₀ hε_pos.ne', ENNReal.ofReal_one]
  have hcollas : I ≤ ENNReal.ofReal K * J + (2 : ℝ≥0∞)⁻¹ * I := by
    have hmulε := mul_le_mul_right hcomb1 (ENNReal.ofReal ε)
    have h2 : ENNReal.ofReal K * (ENNReal.ofReal ε * ENNReal.ofReal (p - ε)⁻¹) =
        ENNReal.ofReal (K * (ε / (p - ε))) := by
      rw [← ENNReal.ofReal_mul hε_pos.le, ← ENNReal.ofReal_mul hK_pos.le, div_eq_mul_inv]
    have hrhs : ENNReal.ofReal ε *
        (ENNReal.ofReal K * (ENNReal.ofReal ε⁻¹ * J + ENNReal.ofReal (p - ε)⁻¹ * I)) =
        ENNReal.ofReal K * J + ENNReal.ofReal (K * (ε / (p - ε))) * I := by
      rw [show ENNReal.ofReal ε *
          (ENNReal.ofReal K * (ENNReal.ofReal ε⁻¹ * J + ENNReal.ofReal (p - ε)⁻¹ * I)) =
        ENNReal.ofReal K * (ENNReal.ofReal ε * ENNReal.ofReal ε⁻¹) * J +
          (ENNReal.ofReal K * (ENNReal.ofReal ε * ENNReal.ofReal (p - ε)⁻¹)) * I by ring,
        hε_inv, mul_one, h2]
    rw [← mul_assoc, hε_inv, one_mul, hrhs] at hmulε
    have hhalf : ENNReal.ofReal (K * (ε / (p - ε))) ≤ (2 : ℝ≥0∞)⁻¹ :=
      (ENNReal.ofReal_le_ofReal (selfImproveExp_mul_div_le_half hp)).trans_eq
        (by rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat])
    exact hmulε.trans (add_le_add le_rfl (mul_le_mul_left hhalf _))
  have hI_lt_top : I < ∞ := by
    have hle : I ≤ (∫⁻ x, M x ^ p ∂ν) * ENNReal.ofReal (t₀ ^ (-ε)) := by
      rw [← lintegral_mul_const _ (hM_meas.pow_const p)]
      exact lintegral_mono fun x ↦ mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos ht₀ (le_max_left t₀ (m x)) (neg_nonpos.mpr hε_pos.le))) _
    exact hle.trans_lt (ENNReal.mul_lt_top hMf_int ENNReal.ofReal_lt_top)
  have hmul2 : I + I ≤ (2 * ENNReal.ofReal K * J) + I := by
    refine ((two_mul I).symm.trans_le (mul_le_mul_right hcollas 2)).trans_eq ?_
    rw [mul_add, ← mul_assoc 2 2⁻¹, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_mul, ← mul_assoc]
  have habs : I ≤ 2 * ENNReal.ofReal K * J := (ENNReal.add_le_add_iff_right hI_lt_top.ne).mp hmul2
  rwa [show (2 : ℝ≥0∞) * ENNReal.ofReal K = ENNReal.ofReal (selfImproveConst cμ p C₁) by
    rw [selfImproveConst_def, ENNReal.ofReal_mul zero_le_two,
      show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]] at habs

end Helpers

/-- **Quantitative self-improvement of weighted maximal norm inequalities on boundedly supported
$L^\infty$ functions**: on an opens-measurable pseudometric space carrying an open-ball doubling,
Borel-regular metric measure `μ` with constant `cμ`, if `1 < p`, `w` is a metric weight, and
`∫⁻ x, (M^* g x)^p d(w dμ) ≤ ENNReal.ofReal C₁ * ∫⁻ x, ‖g x‖ₑ^p d(w dμ)` holds for every
`g ∈ L^p(w dμ)`, then for `ε = selfImproveExp cμ p C₁` and `C = selfImproveConst cμ p C₁`, every
nonnegative `f ∈ L^∞(μ)` with bounded support satisfies
`∫⁻ x, (M^* f x)^{p - ε} d(w dμ) ≤ ENNReal.ofReal C * ∫⁻ x, (f x)^{p - ε} d(w dμ)`. -/
theorem lintegral_uncenteredMaximalFunction_rpow_sub_selfImproveExp_le {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsBorelRegularMetricMeasure μ] {cμ : ℝ} (hdoub : IsOpenBallDoubling cμ μ) {p : ℝ}
    (hp : 1 < p) {w : X → ℝ} (hw : IsMetricWeight μ w) {C₁ : ℝ}
    (hM : ∀ g : X → ℝ, MemLp g (ENNReal.ofReal p) (metricWeightMeasure μ w) →
      ∫⁻ x, TauCeti.uncenteredMaximalFunction μ g x ^ p ∂metricWeightMeasure μ w ≤
        ENNReal.ofReal C₁ * ∫⁻ x, ‖g x‖ₑ ^ p ∂metricWeightMeasure μ w)
    {f : X → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_bdd : MemLp f ⊤ μ) (hf_supp : HasBoundedSupport f) :
    ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ (p - selfImproveExp cμ p C₁)
        ∂metricWeightMeasure μ w ≤
      ENNReal.ofReal (selfImproveConst cμ p C₁) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ (p - selfImproveExp cμ p C₁)
          ∂metricWeightMeasure μ w := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  let ν := metricWeightMeasure μ w
  let ε := selfImproveExp cμ p C₁
  have hε_lt : ε < p - 1 := selfImproveExp_lt_sub_one hp
  have hpε_pos : 0 < p - ε := by linarith
  let M : X → ℝ≥0∞ := TauCeti.uncenteredMaximalFunction μ f
  let m : X → ℝ := fun x ↦ (M x).toReal
  have hM_meas : Measurable M := TauCeti.measurable_uncenteredMaximalFunction μ f
  let tseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have htseq_pos : ∀ n, 0 < tseq n := fun n ↦ by dsimp [tseq]; positivity
  let φ : ℕ → X → ℝ≥0∞ := fun n x ↦ M x ^ p * ENNReal.ofReal (max (tseq n) (m x) ^ (-ε))
  have hφ_meas : ∀ n, Measurable (φ n) := fun n ↦
    (hM_meas.pow_const p).mul
      (((measurable_const.max hM_meas.ennreal_toReal).pow_const (-ε)).ennreal_ofReal)
  have hpt_liminf : ∀ x : X, M x ^ (p - ε) ≤ liminf (fun n ↦ φ n x) atTop := fun x ↦ by
    have hMx_lt_top : M x < ∞ := uncenteredMaximalFunction_lt_top_of_memLp_top hf_bdd x
    rcases (ENNReal.toReal_nonneg : 0 ≤ m x).eq_or_lt with hm0 | hm_pos
    · have hMx0 : M x = 0 := by
        rw [← ENNReal.ofReal_toReal hMx_lt_top.ne, ← hm0, ENNReal.ofReal_zero]
      simp [hMx0, ENNReal.zero_rpow_of_pos hpε_pos]
    · obtain ⟨N, hN⟩ := exists_nat_gt (m x)⁻¹
      have hev : ∀ᶠ n in atTop, φ n x = M x ^ (p - ε) := by
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have ht_le : tseq n ≤ m x := by
          have h1 : (m x)⁻¹ < (n : ℝ) + 1 :=
            hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
          rw [show tseq n = ((n : ℝ) + 1)⁻¹ from one_div _]
          exact ((inv_lt_comm₀ hm_pos (by positivity)).mp h1).le
        dsimp [φ]
        rw [max_eq_right ht_le, ← ENNReal.ofReal_toReal hMx_lt_top.ne,
          ENNReal.ofReal_rpow_of_pos hm_pos, ← ENNReal.ofReal_mul (Real.rpow_nonneg hm_pos.le p),
          ← Real.rpow_add hm_pos, ENNReal.ofReal_rpow_of_pos hm_pos, sub_eq_add_neg]
      rw [liminf_congr hev, liminf_const]
  calc ∫⁻ x, M x ^ (p - ε) ∂ν
    _ ≤ ∫⁻ x, liminf (fun n ↦ φ n x) atTop ∂ν := lintegral_mono hpt_liminf
    _ ≤ liminf (fun n ↦ ∫⁻ x, φ n x ∂ν) atTop := lintegral_liminf_le hφ_meas
    _ ≤ ENNReal.ofReal (selfImproveConst cμ p C₁) *
          ∫⁻ x, ENNReal.ofReal (f x) ^ (p - ε) ∂ν := by
        rw [liminf_eq]
        refine sSup_le fun a ha ↦ ?_
        obtain ⟨n, han, hnb⟩ := (ha.and (.of_forall fun n ↦
          lintegral_mul_max_rpow_uncenteredMaximalFunction_le hdoub hp hw hM hf_nn hf_bdd hf_supp
            (htseq_pos n))).exists
        exact han.trans hnb

/-- **Existential bounded-support self-improvement of weighted maximal norm inequalities**: if
`1 < p`, `w` is a metric weight on an open-ball doubling Borel-regular metric measure space
`(X, μ)`, and `M^*` is bounded on `L^p(w dμ)` with constant `C₁`, then there exist `ε, C : ℝ` with
`0 < ε < p - 1` and `0 < C` such that
`∫⁻ x, (M^* f x)^{p - ε} d(w dμ) ≤ ENNReal.ofReal C * ∫⁻ x, (f x)^{p - ε} d(w dμ)` holds for every
nonnegative `f ∈ L^∞(μ)` with bounded support. -/
theorem exists_selfImprove_boundedSupport {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsBorelRegularMetricMeasure μ]
    {cμ : ℝ} (hdoub : IsOpenBallDoubling cμ μ) {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMetricWeight μ w) {C₁ : ℝ}
    (hM : ∀ g : X → ℝ, MemLp g (ENNReal.ofReal p) (metricWeightMeasure μ w) →
      ∫⁻ x, TauCeti.uncenteredMaximalFunction μ g x ^ p ∂metricWeightMeasure μ w ≤
        ENNReal.ofReal C₁ * ∫⁻ x, ‖g x‖ₑ ^ p ∂metricWeightMeasure μ w) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < p - 1 ∧ 0 < C ∧
      ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → MemLp f ⊤ μ → HasBoundedSupport f →
        ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ (p - ε) ∂metricWeightMeasure μ w ≤
          ENNReal.ofReal C *
            ∫⁻ x, ENNReal.ofReal (f x) ^ (p - ε) ∂metricWeightMeasure μ w :=
  ⟨selfImproveExp cμ p C₁, selfImproveConst cμ p C₁, selfImproveExp_pos hp,
    selfImproveExp_lt_sub_one hp, selfImproveConst_pos cμ p C₁, fun _ hf_nn hf_bdd hf_supp ↦
      lintegral_uncenteredMaximalFunction_rpow_sub_selfImproveExp_le hdoub hp hw hM hf_nn hf_bdd
        hf_supp⟩

end BoundedSupportSelfImprovement

/-! ### 2. Self-Improving Property of Muckenhoupt $A_p$ Weights -/

section MuckenhouptSelfImprovement

/-- Explicit Muckenhoupt $A_p$ self-improvement exponent shift `apSelfImproveExp cμ p κ` depending
only on the open-ball doubling constant `cμ`, the exponent `p`, and an upper bound `κ` on
`[w]_{A_p}`. -/
noncomputable def apSelfImproveExp (cμ p κ : ℝ) : ℝ :=
  selfImproveExp cμ p (lernerMaximalConst cμ p κ)

/-- Definitional unfolding of `MeasureTheory.apSelfImproveExp`. -/
theorem apSelfImproveExp_def (cμ p κ : ℝ) :
    apSelfImproveExp cμ p κ = selfImproveExp cμ p (lernerMaximalConst cμ p κ) :=
  rfl

/-- Strict positivity `0 < apSelfImproveExp cμ p κ` whenever `1 < p`. -/
theorem apSelfImproveExp_pos {cμ p κ : ℝ} (hp : 1 < p) :
    0 < apSelfImproveExp cμ p κ :=
  selfImproveExp_pos hp

/-- Upper bound `apSelfImproveExp cμ p κ < p - 1` whenever `1 < p`. -/
theorem apSelfImproveExp_lt_sub_one {cμ p κ : ℝ} (hp : 1 < p) :
    apSelfImproveExp cμ p κ < p - 1 :=
  selfImproveExp_lt_sub_one hp

/-- Explicit Muckenhoupt $A_p$ self-improvement constant `apSelfImproveConst cμ p κ` bounding both
`[w]_{A_{p - ε}}` and the strong-type $(p - \varepsilon, p - \varepsilon)$ weighted maximal norm,
depending only on `cμ`, `p`, and `κ`. -/
noncomputable def apSelfImproveConst (cμ p κ : ℝ) : ℝ :=
  let C₂ := selfImproveConst cμ p (lernerMaximalConst cμ p κ)
  max C₂ (lernerMaximalConst cμ (p - apSelfImproveExp cμ p κ) C₂)

/-- Definitional unfolding of `MeasureTheory.apSelfImproveConst`. -/
theorem apSelfImproveConst_def (cμ p κ : ℝ) :
    apSelfImproveConst cμ p κ =
      let C₂ := selfImproveConst cμ p (lernerMaximalConst cμ p κ)
      max C₂ (lernerMaximalConst cμ (p - apSelfImproveExp cμ p κ) C₂) :=
  rfl

/-- Strict positivity `0 < apSelfImproveConst cμ p κ` for all real parameters. -/
theorem apSelfImproveConst_pos (cμ p κ : ℝ) :
    0 < apSelfImproveConst cμ p κ :=
  (selfImproveConst_pos cμ p (lernerMaximalConst cμ p κ)).trans_le (le_max_left _ _)

namespace IsMuckenhouptApWeight

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsBorelRegularMetricMeasure μ]

/-- **Quantitative self-improving property of Muckenhoupt $A_p$ weights** (`[w]_{A_p} ≤ κ` form):
on an open-ball doubling Borel-regular metric measure space `(X, μ)` with constant `cμ`, if `1 < p`
and `w ∈ A_p(μ)` satisfies `(apCharacteristic μ p w).toReal ≤ κ`, then for
`ε = apSelfImproveExp cμ p κ` and `C = apSelfImproveConst cμ p κ`, we have `w ∈ A_{p - ε}(μ)`,
`apCharacteristic μ (p - ε) w ≤ ENNReal.ofReal C`, `(apCharacteristic μ (p - ε) w).toReal ≤ C`, and
the strong-type $(p - \varepsilon, p - \varepsilon)$ weighted maximal inequality holds on all of
`L^{p - ε}(w dμ)` with constant `C`. -/
theorem selfImprove_of_apCharacteristic_le {cμ : ℝ} (hdoub : IsOpenBallDoubling cμ μ) {p : ℝ}
    (hp : 1 < p) {w : X → ℝ} (hw : IsMuckenhouptApWeight μ p w) {κ : ℝ}
    (hκ : (apCharacteristic μ p w).toReal ≤ κ) :
    IsMuckenhouptApWeight μ (p - apSelfImproveExp cμ p κ) w ∧
      apCharacteristic μ (p - apSelfImproveExp cμ p κ) w ≤
        ENNReal.ofReal (apSelfImproveConst cμ p κ) ∧
      (apCharacteristic μ (p - apSelfImproveExp cμ p κ) w).toReal ≤ apSelfImproveConst cμ p κ ∧
      ∀ f : X → ℝ,
        MemLp f (ENNReal.ofReal (p - apSelfImproveExp cμ p κ)) (metricWeightMeasure μ w) →
        ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ (p - apSelfImproveExp cμ p κ)
            ∂metricWeightMeasure μ w ≤
          ENNReal.ofReal (apSelfImproveConst cμ p κ) *
            ∫⁻ x, ‖f x‖ₑ ^ (p - apSelfImproveExp cμ p κ) ∂metricWeightMeasure μ w := by
  let ε := apSelfImproveExp cμ p κ
  let C := apSelfImproveConst cμ p κ
  have hC_pos : 0 < C := apSelfImproveConst_pos cμ p κ
  rcases isEmpty_or_nonempty X with hX | hX
  · have hap0 : apCharacteristic μ (p - apSelfImproveExp cμ p κ) w = 0 :=
      le_antisymm (apCharacteristic_le_iff.mpr fun x ↦ IsEmpty.elim hX x) zero_le
    exact ⟨⟨hw.isMetricWeight, by simp [hap0]⟩, by simp [hap0],
      by rw [hap0, ENNReal.toReal_zero]; exact hC_pos.le, fun _ _ ↦ by simp⟩
  let C₁ := lernerMaximalConst cμ p κ
  let C₂ := selfImproveConst cμ p C₁
  have hpε : 1 < p - ε := by
    have := apSelfImproveExp_lt_sub_one (cμ := cμ) (κ := κ) hp
    linarith
  have hlerner1 : ∀ g : X → ℝ, MemLp g (ENNReal.ofReal p) (metricWeightMeasure μ w) →
      ∫⁻ x, TauCeti.uncenteredMaximalFunction μ g x ^ p ∂metricWeightMeasure μ w ≤
        ENNReal.ofReal C₁ * ∫⁻ x, ‖g x‖ₑ ^ p ∂metricWeightMeasure μ w :=
    fun _ hg ↦ lintegral_uncenteredMaximalFunction_rpow_le_of_apCharacteristic_le hdoub hp hw hκ hg
  have hbnd : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → MemLp f ⊤ μ → HasBoundedSupport f →
      ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ (p - ε) ∂metricWeightMeasure μ w ≤
        ENNReal.ofReal C₂ *
          ∫⁻ x, ENNReal.ofReal (f x) ^ (p - ε) ∂metricWeightMeasure μ w :=
    fun _ hf_nn hf_bdd hf_supp ↦
      lintegral_uncenteredMaximalFunction_rpow_sub_selfImproveExp_le hdoub hp hw.isMetricWeight
        hlerner1 hf_nn hf_bdd hf_supp
  obtain ⟨-, hw_sub, hap_C₂, htoReal_C₂⟩ :=
    isMuckenhouptApWeight_of_boundedSupport_bound hpε hw.isMetricWeight hbnd
  have hC₂_le : C₂ ≤ C := le_max_left _ _
  have hlerner_le : lernerMaximalConst cμ (p - ε) C₂ ≤ C := le_max_right _ _
  refine ⟨hw_sub, hap_C₂.trans (ENNReal.ofReal_le_ofReal hC₂_le), htoReal_C₂.trans hC₂_le,
    fun f hf ↦ ?_⟩
  exact (lintegral_uncenteredMaximalFunction_rpow_le_of_apCharacteristic_le hdoub hpε hw_sub
    htoReal_C₂ hf).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hlerner_le) _)

/-- **Quantitative self-improving property of Muckenhoupt $A_p$ weights**: for `1 < p` and
`w ∈ A_p(μ)` on an open-ball doubling Borel-regular metric measure space `(X, μ)` with constant
`cμ`, setting `ε = apSelfImproveExp cμ p (apCharacteristic μ p w).toReal` and
`C = apSelfImproveConst cμ p (apCharacteristic μ p w).toReal` yields `w ∈ A_{p - ε}(μ)`,
`apCharacteristic μ (p - ε) w ≤ ENNReal.ofReal C`, and the weighted strong-type
$(p - \varepsilon, p - \varepsilon)$ maximal inequality with constant `C`. -/
theorem selfImprove {cμ : ℝ} (hdoub : IsOpenBallDoubling cμ μ) {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMuckenhouptApWeight μ p w) :
    IsMuckenhouptApWeight μ (p - apSelfImproveExp cμ p (apCharacteristic μ p w).toReal) w ∧
      apCharacteristic μ (p - apSelfImproveExp cμ p (apCharacteristic μ p w).toReal) w ≤
        ENNReal.ofReal (apSelfImproveConst cμ p (apCharacteristic μ p w).toReal) ∧
      (apCharacteristic μ (p - apSelfImproveExp cμ p (apCharacteristic μ p w).toReal) w).toReal ≤
        apSelfImproveConst cμ p (apCharacteristic μ p w).toReal ∧
      ∀ f : X → ℝ,
        MemLp f (ENNReal.ofReal (p - apSelfImproveExp cμ p (apCharacteristic μ p w).toReal))
          (metricWeightMeasure μ w) →
        ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^
            (p - apSelfImproveExp cμ p (apCharacteristic μ p w).toReal)
            ∂metricWeightMeasure μ w ≤
          ENNReal.ofReal (apSelfImproveConst cμ p (apCharacteristic μ p w).toReal) *
            ∫⁻ x, ‖f x‖ₑ ^ (p - apSelfImproveExp cμ p (apCharacteristic μ p w).toReal)
              ∂metricWeightMeasure μ w :=
  hw.selfImprove_of_apCharacteristic_le hdoub hp le_rfl

/-- **Self-improving property of Muckenhoupt $A_p$ weights** (existential form): on an open-ball
doubling Borel-regular metric measure space `(X, μ)`, if `1 < p` and `w ∈ A_p(μ)`, then there exist
`ε, C : ℝ` such that `0 < ε < p - 1`, `w ∈ A_{p - ε}(μ)`,
`apCharacteristic μ (p - ε) w ≤ ENNReal.ofReal C`, and `M^*` satisfies the strong-type
$(p - \varepsilon, p - \varepsilon)$ weighted norm inequality with constant `C` for every
`f ∈ L^{p - ε}(w dμ)`. -/
theorem exists_selfImprove {cμ : ℝ} (hdoub : IsOpenBallDoubling cμ μ) {p : ℝ} (hp : 1 < p)
    {w : X → ℝ} (hw : IsMuckenhouptApWeight μ p w) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < p - 1 ∧
      IsMuckenhouptApWeight μ (p - ε) w ∧
      apCharacteristic μ (p - ε) w ≤ ENNReal.ofReal C ∧
      ∀ f : X → ℝ, MemLp f (ENNReal.ofReal (p - ε)) (metricWeightMeasure μ w) →
        ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ (p - ε) ∂metricWeightMeasure μ w ≤
          ENNReal.ofReal C *
            ∫⁻ x, ‖f x‖ₑ ^ (p - ε) ∂metricWeightMeasure μ w := by
  obtain ⟨hw', hap', -, hmax'⟩ := hw.selfImprove hdoub hp
  exact ⟨apSelfImproveExp cμ p (apCharacteristic μ p w).toReal,
    apSelfImproveConst cμ p (apCharacteristic μ p w).toReal,
    apSelfImproveExp_pos hp, apSelfImproveExp_lt_sub_one hp, hw', hap', hmax'⟩

end IsMuckenhouptApWeight

end MuckenhouptSelfImprovement

/-! ### 3. Full $L^{p-\varepsilon}(w\,d\mu)$ Self-Improvement from Bounded-Support Bounds -/

section CorollaryFullLp

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsBorelRegularMetricMeasure μ]

/-- **Quantitative full $L^{p - \varepsilon}(w\,d\mu)$ self-improvement from bounded-support test
bounds**: on an open-ball doubling Borel-regular metric measure space `(X, μ)` with constant `cμ`,
if `1 < p`, `w` is a metric weight, and
`∫⁻ x, (M^* g x)^p d(w dμ) ≤ ENNReal.ofReal C₁ * ∫⁻ x, (g x)^p d(w dμ)` holds for every nonnegative
boundedly supported `g ∈ L^∞(μ)`, then for `ε = apSelfImproveExp cμ p C₁` and
`C = apSelfImproveConst cμ p C₁` (depending strictly on `cμ`, `p`, and `C₁`), `w ∈ A_{p - ε}(μ)`,
`apCharacteristic μ (p - ε) w ≤ ENNReal.ofReal C`, and
`∫⁻ x, (M^* f x)^{p - ε} d(w dμ) ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ^{p - ε} d(w dμ)` holds for every
`f ∈ L^{p - ε}(w dμ)`. -/
theorem selfImprove_of_boundedSupport_bound {cμ : ℝ} (hdoub : IsOpenBallDoubling cμ μ) {p : ℝ}
    (hp : 1 < p) {w : X → ℝ} (hw : IsMetricWeight μ w) {C₁ : ℝ}
    (hbound : ∀ g : X → ℝ, (∀ x, 0 ≤ g x) → MemLp g ⊤ μ → HasBoundedSupport g →
      ∫⁻ x, TauCeti.uncenteredMaximalFunction μ g x ^ p ∂metricWeightMeasure μ w ≤
        ENNReal.ofReal C₁ * ∫⁻ x, ENNReal.ofReal (g x) ^ p ∂metricWeightMeasure μ w) :
    IsMuckenhouptApWeight μ (p - apSelfImproveExp cμ p C₁) w ∧
      apCharacteristic μ (p - apSelfImproveExp cμ p C₁) w ≤
        ENNReal.ofReal (apSelfImproveConst cμ p C₁) ∧
      ∀ f : X → ℝ,
        MemLp f (ENNReal.ofReal (p - apSelfImproveExp cμ p C₁)) (metricWeightMeasure μ w) →
        ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ (p - apSelfImproveExp cμ p C₁)
            ∂metricWeightMeasure μ w ≤
          ENNReal.ofReal (apSelfImproveConst cμ p C₁) *
            ∫⁻ x, ‖f x‖ₑ ^ (p - apSelfImproveExp cμ p C₁) ∂metricWeightMeasure μ w := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have hap0 : apCharacteristic μ (p - apSelfImproveExp cμ p C₁) w = 0 :=
      le_antisymm (apCharacteristic_le_iff.mpr fun x ↦ IsEmpty.elim hX x) zero_le
    exact ⟨⟨hw, by simp [hap0]⟩, by simp [hap0], fun _ _ ↦ by simp⟩
  obtain ⟨-, hw_Ap, -, htoReal⟩ := isMuckenhouptApWeight_of_boundedSupport_bound hp hw hbound
  obtain ⟨hw', hap', -, hmax'⟩ := hw_Ap.selfImprove_of_apCharacteristic_le hdoub hp htoReal
  exact ⟨hw', hap', hmax'⟩

/-- **Existential full $L^{p - \varepsilon}(w\,d\mu)$ self-improvement from bounded-support test
bounds**: if `1 < p`, `w` is a metric weight on an open-ball doubling Borel-regular metric measure
space `(X, μ)`, and `∫⁻ x, (M^* g x)^p d(w dμ) ≤ ENNReal.ofReal C₁ * ∫⁻ x, (g x)^p d(w dμ)` holds
for all nonnegative boundedly supported `g ∈ L^∞(μ)`, then there exist `ε, C : ℝ` with
`0 < ε < p - 1` such that
`∫⁻ x, (M^* f x)^{p - ε} d(w dμ) ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ^{p - ε} d(w dμ)` holds for every
`f ∈ L^{p - ε}(w dμ)`. -/
theorem exists_selfImprove_of_boundedSupport_bound {cμ : ℝ} (hdoub : IsOpenBallDoubling cμ μ)
    {p : ℝ} (hp : 1 < p) {w : X → ℝ} (hw : IsMetricWeight μ w) {C₁ : ℝ}
    (hbound : ∀ g : X → ℝ, (∀ x, 0 ≤ g x) → MemLp g ⊤ μ → HasBoundedSupport g →
      ∫⁻ x, TauCeti.uncenteredMaximalFunction μ g x ^ p ∂metricWeightMeasure μ w ≤
        ENNReal.ofReal C₁ * ∫⁻ x, ENNReal.ofReal (g x) ^ p ∂metricWeightMeasure μ w) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < p - 1 ∧
      ∀ f : X → ℝ, MemLp f (ENNReal.ofReal (p - ε)) (metricWeightMeasure μ w) →
        ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ (p - ε) ∂metricWeightMeasure μ w ≤
          ENNReal.ofReal C *
            ∫⁻ x, ‖f x‖ₑ ^ (p - ε) ∂metricWeightMeasure μ w :=
  ⟨apSelfImproveExp cμ p C₁, apSelfImproveConst cμ p C₁, apSelfImproveExp_pos hp,
    apSelfImproveExp_lt_sub_one hp,
    (selfImprove_of_boundedSupport_bound hdoub hp hw hbound).2.2⟩

end CorollaryFullLp

/-! ### 4. Equivalence of Weighted Maximal Norm Inequalities and $A_p$ Membership -/

section EquivalenceTFAE

/-- **Three-way equivalence between weighted maximal norm inequalities and $A_p$ membership**: on an
open-ball doubling Borel-regular metric measure space `(X, μ)` (with open sets measurable), for
`1 < p` and any metric weight `w`, the following assertions are equivalent:
1. `(A)` There exists `C > 0` such that `∫⁻ x, (M^* f x)^p d(w dμ) ≤ ENNReal.ofReal C *
   ∫⁻ x, ‖f x‖ₑ^p d(w dμ)` for every `f ∈ L^∞(μ)` with bounded support.
2. `(B)` `w` belongs to the Muckenhoupt class `IsMuckenhouptApWeight μ p w`.
3. `(C)` There exists `C > 0` such that `∫⁻ x, (M^* f x)^p d(w dμ) ≤ ENNReal.ofReal C *
   ∫⁻ x, ‖f x‖ₑ^p d(w dμ)` for every `f ∈ L^p(w dμ)`. -/
theorem tfae_weighted_maximal_muckenhoupt {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsBorelRegularMetricMeasure μ] {cμ : ℝ}
    (hdoub : IsOpenBallDoubling cμ μ) {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMetricWeight μ w) :
    List.TFAE
      [∃ C > (0 : ℝ), ∀ f : X → ℝ, MemLp f ⊤ μ → HasBoundedSupport f →
          ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂metricWeightMeasure μ w ≤
            ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ p ∂metricWeightMeasure μ w,
       IsMuckenhouptApWeight μ p w,
       ∃ C > (0 : ℝ), ∀ f : X → ℝ, MemLp f (ENNReal.ofReal p) (metricWeightMeasure μ w) →
          ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂metricWeightMeasure μ w ≤
            ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ p ∂metricWeightMeasure μ w] := by
  tfae_have 1 → 2 := by
    rintro ⟨C, -, hC⟩
    rcases isEmpty_or_nonempty X with hX | hX
    · have hap0 : apCharacteristic μ p w = 0 :=
        le_antisymm (apCharacteristic_le_iff.mpr fun x ↦ IsEmpty.elim hX x) zero_le
      exact ⟨hw, by simp [hap0]⟩
    refine (isMuckenhouptApWeight_of_boundedSupport_bound (C₁ := C) hp hw
      fun f hf_nn hf_bdd hf_supp ↦ ?_).2.1
    exact (hC f hf_bdd hf_supp).trans_eq
      (congrArg _ (lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal (hf_nn x)]))
  tfae_have 2 → 3 := fun hwAp ↦
    ⟨max 1 (lernerMaximalConst cμ p (apCharacteristic μ p w).toReal),
      zero_lt_one.trans_le (le_max_left _ _), fun f hf ↦
        (lintegral_uncenteredMaximalFunction_rpow_le_of_isMuckenhouptApWeight hdoub hp hwAp
          hf).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)⟩
  tfae_have 3 → 1 := fun ⟨C, hC_pos, hC⟩ ↦
    ⟨C, hC_pos, fun f hf_bdd hf_supp ↦ hC f
      (hf_supp.memLp_of_memLp_top (memLp_top_metricWeightMeasure hw hf_bdd)
        hw.metricWeightMeasure_ball_lt_top (ENNReal.ofReal p))⟩
  tfae_finish

end EquivalenceTFAE

/-! ### 5. Non-Constant Power-Weight Witnesses on `(ℝ, volume)` -/

section RealPowerWeightWitnesses

private lemma ofReal_abs_rpow_eq_realPowerWeight {γ : ℝ} (hγ : 0 ≤ γ) :
    (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ γ)) = realPowerWeight γ := by
  ext x
  rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) hγ, ← Real.norm_eq_abs, ofReal_norm,
    realPowerWeight_apply]

/-- On `(ℝ, volume)`, the non-constant power weight `x ↦ |x| ^ (1 / 2 : ℝ)` belongs to
`IsMuckenhouptApWeight volume 2`. -/
theorem isMuckenhouptApWeight_two_realAbsSqrt :
    IsMuckenhouptApWeight (volume : Measure ℝ) 2 (fun x : ℝ ↦ |x| ^ (1 / 2 : ℝ)) := by
  have := isBorelRegularMetricMeasure_real_volume
  have hpos : ∀ᵐ x ∂(volume : Measure ℝ), 0 < |x| ^ (1 / 2 : ℝ) :=
    (Measure.ae_ne volume (0 : ℝ)).mono fun _ hx ↦ Real.rpow_pos_of_pos (abs_pos.mpr hx) _
  have hmuck : IsMuckenhouptWeight (volume : Measure ℝ) 2
      (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ (1 / 2 : ℝ))) := by
    rw [ofReal_abs_rpow_eq_realPowerWeight (by norm_num)]
    exact isMuckenhouptWeight_realPowerWeight one_lt_two (by norm_num) (by norm_num)
  exact isMuckenhouptApWeight_of_isMuckenhouptWeight (continuous_abs.measurable.pow_const _) hpos
    one_lt_two hmuck

/-- Sharp endpoint failure on `(ℝ, volume)`: the power weight `x ↦ |x| ^ (1 / 2 : ℝ)` does not
belong to `IsMuckenhouptApWeight volume (3 / 2)`. -/
theorem not_isMuckenhouptApWeight_three_halves_realAbsSqrt :
    ¬ IsMuckenhouptApWeight (volume : Measure ℝ) (3 / 2)
      (fun x : ℝ ↦ |x| ^ (1 / 2 : ℝ)) := fun hw ↦ by
  have hmuck := hw.isMuckenhouptWeight
  rw [ofReal_abs_rpow_eq_realPowerWeight (by norm_num)] at hmuck
  exact not_isMuckenhouptWeight_realPowerWeight_of_ge (by norm_num) (by norm_num) hmuck

/-- Concrete instantiation of Muckenhoupt self-improvement on `(ℝ, volume)` for the non-constant
weight `w(x) = |x| ^ (1 / 2 : ℝ)` at `p = 2`: there exist `ε, C : ℝ` with `0 < ε < 1 / 2` and
`0 < C` such that `w ∈ A_{2 - ε}(ℝ)` and the uncentered maximal operator satisfies the weighted
strong-type $(2 - \varepsilon, 2 - \varepsilon)$ norm inequality with constant `C`. -/
theorem exists_selfImprove_realAbsSqrt :
    ∃ ε C : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 0 < C ∧
      IsMuckenhouptApWeight (volume : Measure ℝ) (2 - ε) (fun x : ℝ ↦ |x| ^ (1 / 2 : ℝ)) ∧
      ∀ f : ℝ → ℝ,
        MemLp f (ENNReal.ofReal (2 - ε))
          (metricWeightMeasure volume (fun x : ℝ ↦ |x| ^ (1 / 2 : ℝ))) →
        ∫⁻ x, TauCeti.uncenteredMaximalFunction volume f x ^ (2 - ε)
            ∂metricWeightMeasure volume (fun x : ℝ ↦ |x| ^ (1 / 2 : ℝ)) ≤
          ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ (2 - ε)
            ∂metricWeightMeasure volume (fun x : ℝ ↦ |x| ^ (1 / 2 : ℝ)) := by
  have := isBorelRegularMetricMeasure_real_volume
  let w : ℝ → ℝ := fun x ↦ |x| ^ (1 / 2 : ℝ)
  let κ : ℝ := (apCharacteristic volume 2 w).toReal
  let ε : ℝ := apSelfImproveExp 2 2 κ; let C : ℝ := apSelfImproveConst 2 2 κ
  obtain ⟨hw_sub, -, -, hmax⟩ :=
    isMuckenhouptApWeight_two_realAbsSqrt.selfImprove isOpenBallDoubling_two_real_volume one_lt_two
  have hε_lt_one : ε < 2 - 1 := apSelfImproveExp_lt_sub_one one_lt_two
  have hε_lt_half : ε < 1 / 2 := by
    by_contra! hge
    exact not_isMuckenhouptApWeight_three_halves_realAbsSqrt
      (hw_sub.mono_exponent (by linarith) (by linarith))
  exact ⟨ε, C, apSelfImproveExp_pos one_lt_two, hε_lt_half, apSelfImproveConst_pos 2 2 κ, hw_sub,
    hmax⟩

private lemma ofReal_abs_eq_realPowerWeight_one :
    (fun x : ℝ ↦ ENNReal.ofReal (abs x)) = realPowerWeight 1 := by
  ext x
  simpa only [show abs x = |x| from rfl, Real.rpow_one] using
    congrFun (ofReal_abs_rpow_eq_realPowerWeight zero_le_one) x

/-- On `(ℝ, volume)`, `abs` (`x ↦ |x|`) is a metric weight (`IsMetricWeight volume abs`). -/
theorem isMetricWeight_real_abs : IsMetricWeight (volume : Measure ℝ) abs := by
  have := isBorelRegularMetricMeasure_real_volume
  have hmuck : IsMuckenhouptWeight (volume : Measure ℝ) 3 (fun x : ℝ ↦ ENNReal.ofReal (abs x)) := by
    rw [ofReal_abs_eq_realPowerWeight_one]
    exact isMuckenhouptWeight_realPowerWeight (by norm_num) (by norm_num) (by norm_num)
  have hpos : ∀ᵐ x ∂(volume : Measure ℝ), 0 < abs x :=
    (Measure.ae_ne volume (0 : ℝ)).mono fun _ hx ↦ abs_pos.mpr hx
  exact (isMuckenhouptApWeight_of_isMuckenhouptWeight continuous_abs.measurable hpos
    (by norm_num) hmuck).isMetricWeight

/-- Non-tautology witness on `(ℝ, volume)`: although `abs` is a metric weight, `abs` does not
belong to `IsMuckenhouptApWeight volume 2`. -/
theorem not_isMuckenhouptApWeight_two_real_abs :
    ¬ IsMuckenhouptApWeight (volume : Measure ℝ) 2 abs := fun hw ↦ by
  have hmuck := hw.isMuckenhouptWeight
  rw [ofReal_abs_eq_realPowerWeight_one] at hmuck
  exact not_isMuckenhouptWeight_realPowerWeight_of_ge one_lt_two (by norm_num) hmuck

end RealPowerWeightWitnesses

end Papers.arxiv_2501_17651
