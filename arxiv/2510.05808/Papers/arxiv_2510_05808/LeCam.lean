module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Amirreza Zamani, Tobias J.
   Oechtering, Mikael Skoglund, "Risk level dependent Minimax Quantile lower bounds for
   Interactive Statistical Decision Making", arXiv:2510.05808 (v1),
   https://arxiv.org/abs/2510.05808v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2510_05808.ISDM

import PaperLib.InformationTheory.FDivergence.Kernel
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# High-Probability Le Cam Lower Bounds for Interactive Statistical Decision Making

Formalization of Section 3.3 (Theorem 4(a)–(b)) of Raghav Bongole,
Amirreza Zamani, Tobias J. Oechtering, and Mikael Skoglund, *Risk level dependent Minimax Quantile
lower bounds for Interactive Statistical Decision Making* (`arXiv:2510.05808v1`, `ICASSP.tex`).

## Main declarations

- `Papers.arxiv_2510_05808.leCam_tv_le_isdmLowerMinimaxQuantile`,
  `Papers.arxiv_2510_05808.leCam_tv_le_isdmMinimaxQuantile`,
  `Papers.arxiv_2510_05808.leCam_tv_forall_le_isdmLowerMinimaxQuantile`,
  `Papers.arxiv_2510_05808.leCam_tv_forall_le_isdmMinimaxQuantile`: interactive Le Cam bounds
  under uniform total variation (and pointwise total variation on finite algorithm classes).
- `Papers.arxiv_2510_05808.leCam_kl_le_isdmLowerMinimaxQuantile`,
  `Papers.arxiv_2510_05808.leCam_kl_forall_le_isdmLowerMinimaxQuantile`,
  `Papers.arxiv_2510_05808.leCam_kl_le_isdmMinimaxQuantile`,
  `Papers.arxiv_2510_05808.leCam_kl_forall_le_isdmMinimaxQuantile`: interactive Le Cam bounds
  under supremum and pointwise Kullback–Leibler conditions.
- `Papers.arxiv_2510_05808.exists_leCam_pointwise_tv_counterexample`,
  `Papers.arxiv_2510_05808.exists_leCam_positive_witness`: pointwise TV counterexample on
  `Bool` outcomes with `ℕ`-indexed algorithms, and positive non-vacuity witness on `Bool`.

## Source correspondence

- `ICASSP.tex` Section 3.3, Theorem 4(a) (`\label{thm:hp-lecam}`, lines 286–291, 296–312):
  `leCam_tv_le_isdmLowerMinimaxQuantile`, `leCam_tv_le_isdmMinimaxQuantile`,
  `leCam_tv_forall_le_isdmLowerMinimaxQuantile`, `leCam_tv_forall_le_isdmMinimaxQuantile`,
  `exists_leCam_pointwise_tv_counterexample`.
- `ICASSP.tex` Section 3.3, Theorem 4(b) (`\label{thm:hp-lecam}`, lines 286–292, 313–315):
  `leCam_kl_le_isdmLowerMinimaxQuantile`, `leCam_kl_forall_le_isdmLowerMinimaxQuantile`,
  `leCam_kl_le_isdmMinimaxQuantile`, `leCam_kl_forall_le_isdmMinimaxQuantile`.

## Formalization notes

In `ICASSP.tex` Theorem 4 (`\label{thm:hp-lecam}`, lines 286–294), $\mathrm{ALG}$ is unquantified
in parts (a) and (b). For part (a) (line 291), a pointwise condition
($\forall\,\mathrm{ALG},\ \mathrm{TV}(\mathbb{P}^{M_1,\mathrm{ALG}},
\mathbb{P}^{M_2,\mathrm{ALG}}) < 1 - 2\delta$) over an infinite algorithm class $\mathcal{D}$ is
insufficient because passing to $\inf_{\mathrm{ALG}}$ in lines 308–310 requires
$\sup_{\mathrm{ALG}} \mathrm{TV}(\mathbb{P}^{M_1,\mathrm{ALG}},
\mathbb{P}^{M_2,\mathrm{ALG}}) < 1 - 2\delta$; `exists_leCam_pointwise_tv_counterexample` exhibits
a counterexample on `D = ℕ`, while `leCam_tv_le_isdmLowerMinimaxQuantile` proves the uniform
statement (and `leCam_tv_forall_le_isdmLowerMinimaxQuantile` recovers the pointwise statement when
`D` is finite). For part (b) (line 292), $\log(1 / (4\delta(1-\delta)))$ lies strictly below
$\mathrm{KL}(\mathrm{Bern}(1-\delta) \Vert \mathrm{Bern}(\delta))$ by
$2(\log 2 - H_2(\delta)) > 0$ for $\delta \in (0, 1/2)$, so both supremum and pointwise KL
conditions hold unconditionally. See `Papers/arxiv_2510_05808/README.md`.
-/

namespace Papers.arxiv_2510_05808

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

public section

private lemma ofReal_le_of_forall_pos_lt {Δ : ℝ} {q : ℝ≥0∞}
    (h : ∀ r : ℝ, 0 < r → r < Δ → ENNReal.ofReal r ≤ q) :
    ENNReal.ofReal Δ ≤ q := by
  rcases le_or_gt Δ 0 with hΔ | hΔ
  · rw [ENNReal.ofReal_of_nonpos hΔ]; exact zero_le
  · by_contra! hlt
    obtain ⟨r, hr₁, hr₂⟩ := exists_between (ENNReal.toReal_lt_of_lt_ofReal hlt)
    exact absurd (h r (ENNReal.toReal_nonneg.trans_lt hr₁) hr₂)
      (not_le.2 ((ENNReal.lt_ofReal_iff_toReal_lt hlt.ne_top).2 hr₁))

private lemma threshold_event_compl_subset {X : Type*} (L₁ L₂ : X → ℝ)
    (hL₁_nn : ∀ x, 0 ≤ L₁ x) {r Δ : ℝ} (hr : 0 ≤ r) (hrΔ : r < Δ)
    (h_sep : ∀ x, 2 * Δ ≤ L₁ x + L₂ x) :
    {x | ENNReal.ofReal r < ENNReal.ofReal (L₁ x)}ᶜ ⊆
      {x | ENNReal.ofReal r < ENNReal.ofReal (L₂ x)} := by
  intro x hx
  rw [mem_compl_iff, mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr, not_lt] at hx
  have h2 : r < L₂ x := by linarith [h_sep x]
  rw [mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff ((hL₁_nn x).trans_lt (hx.trans_lt h2))]
  exact h2

private lemma one_sub_half_tvDist_le_measureReal_add
    {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A₁ A₂ : Set X} (hA₁ : MeasurableSet A₁) (hsub : A₁ᶜ ⊆ A₂) :
    1 - tvDist μ ν / 2 ≤ μ.real A₁ + ν.real A₂ := by
  have htv_event : μ A₁ᶜ ≤ ν A₁ᶜ + etvDist μ ν / 2 := by
    refine (etvDist_le_two_mul_iff (μ := μ) (ν := ν) (by simp)).mp ?_ A₁ᶜ hA₁.compl
    rw [ENNReal.mul_div_cancel (by norm_num) (by simp)]
  have htv_real : μ.real A₁ᶜ ≤ ν.real A₁ᶜ + tvDist μ ν / 2 := by
    have hdiv_ne : etvDist μ ν / 2 ≠ ∞ := ENNReal.div_ne_top (etvDist_ne_top μ ν) (by norm_num)
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν A₁ᶜ, hdiv_ne⟩)
      htv_event
    rwa [ENNReal.toReal_add (measure_ne_top ν A₁ᶜ) hdiv_ne, ENNReal.toReal_div,
      ENNReal.toReal_ofNat] at hr
  have hcompl : μ.real A₁ᶜ = 1 - μ.real A₁ := probReal_compl_eq_one_sub hA₁
  have hmono : ν.real A₁ᶜ ≤ ν.real A₂ := measureReal_mono hsub
  linarith

private lemma tail_iInf_iSup_ge_of_forall_alg_max_ge
    {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) [∀ m alg, IsProbabilityMeasure (P m alg)]
    (L : M → X → ℝ) (M₁ M₂ : M) {r η : ℝ}
    (hmax : ∀ alg : D, η ≤ max
      ((P M₁ alg).real {x | ENNReal.ofReal r < ENNReal.ofReal (L M₁ x)})
      ((P M₂ alg).real {x | ENNReal.ofReal r < ENNReal.ofReal (L M₂ x)})) :
    ENNReal.ofReal η ≤
      ⨅ alg : D, ⨆ m : M, P m alg {x | ENNReal.ofReal r < ENNReal.ofReal (L m x)} := by
  refine le_iInf fun alg ↦ ?_
  have h_le : ∀ m : M, η ≤ (P m alg).real {x | ENNReal.ofReal r < ENNReal.ofReal (L m x)} →
      ENNReal.ofReal η ≤ ⨆ m' : M, P m' alg {x | ENNReal.ofReal r < ENNReal.ofReal (L m' x)} :=
    fun m hm ↦ (ENNReal.ofReal_le_ofReal hm).trans (by
      rw [ofReal_measureReal]
      exact le_iSup (fun m' ↦ P m' alg {x | ENNReal.ofReal r < ENNReal.ofReal (L m' x)}) m)
  exact (le_max_iff.1 (hmax alg)).elim (h_le M₁) (h_le M₂)

/-- **High-probability interactive Le Cam bound (uniform TV condition)**: if
$\sup_{\mathrm{ALG}} \mathrm{TV}(\mathbb{P}^{M_1,\mathrm{ALG}},
\mathbb{P}^{M_2,\mathrm{ALG}}) < 1 - 2\delta$ for $\delta \in (0, 1/2)$ and
$L(M_1, x) + L(M_2, x) \ge 2\Delta$ for all $x$, then the lower minimax quantile satisfies
$\mathfrak{M}_{-}(\delta) \ge \Delta$. -/
theorem leCam_tv_le_isdmLowerMinimaxQuantile {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) [∀ m alg, IsProbabilityMeasure (P m alg)] (L : M → X → ℝ)
    (hL_meas : ∀ m, Measurable (L m)) (hL_nn : ∀ m x, 0 ≤ L m x) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (M₁ M₂ : M) {Δ : ℝ} (h_sep : ∀ x, 2 * Δ ≤ L M₁ x + L M₂ x)
    (h_tv : (⨆ alg : D, tvDist (P M₁ alg) (P M₂ alg) / 2) < 1 - 2 * δ) :
    ENNReal.ofReal Δ ≤ isdmLowerMinimaxQuantile P L δ := by
  rcases isEmpty_or_nonempty D with hD | _
  · simp
  · set c : ℝ := ⨆ alg : D, tvDist (P M₁ alg) (P M₂ alg) / 2
    have h_bdd : BddAbove (Set.range fun alg : D ↦ tvDist (P M₁ alg) (P M₂ alg) / 2) := by
      refine ⟨1, Set.forall_mem_range.2 fun alg ↦ ?_⟩
      have hetv : etvDist (P M₁ alg) (P M₂ alg) ≤ 2 :=
        (etvDist_le_add).trans_eq (by simp; norm_num)
      have htv_le : tvDist (P M₁ alg) (P M₂ alg) ≤ 2 := by
        simpa [tvDist] using ENNReal.toReal_mono (by norm_num) hetv
      linarith
    have h_two_delta : 2 * δ < 1 := by
      rw [two_mul]; exact (add_lt_add hδ1 hδ1).trans_eq (add_halves 1)
    have hη_gt : δ < (1 - c) / 2 := by linarith [h_tv, h_two_delta]
    have hη_pos : 0 < (1 - c) / 2 := hδ0.trans hη_gt
    refine ofReal_le_of_forall_pos_lt fun r hr hrΔ ↦ ?_
    refine le_isdmLowerMinimaxQuantile_of_lt_iInf_iSup_tail P L δ r ?_
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hη_pos).2 hη_gt) ?_
    refine tail_iInf_iSup_ge_of_forall_alg_max_ge P L M₁ M₂ fun alg ↦ ?_
    have hsum := one_sub_half_tvDist_le_measureReal_add (P M₁ alg) (P M₂ alg)
      (measurableSet_lt measurable_const (hL_meas M₁).ennreal_ofReal)
      (threshold_event_compl_subset (L M₁) (L M₂) (hL_nn M₁) hr.le hrΔ h_sep)
    have halg_le : tvDist (P M₁ alg) (P M₂ alg) / 2 ≤ c := le_ciSup h_bdd alg
    linarith [le_max_left ((P M₁ alg).real {x | ENNReal.ofReal r < ENNReal.ofReal (L M₁ x)})
        ((P M₂ alg).real {x | ENNReal.ofReal r < ENNReal.ofReal (L M₂ x)}),
      le_max_right ((P M₁ alg).real {x | ENNReal.ofReal r < ENNReal.ofReal (L M₁ x)})
        ((P M₂ alg).real {x | ENNReal.ofReal r < ENNReal.ofReal (L M₂ x)})]

/-- **High-probability interactive Le Cam bound for strict minimax quantiles (TV condition)**:
under the hypotheses of `leCam_tv_le_isdmLowerMinimaxQuantile`,
$\mathfrak{M}(\delta) \ge \Delta$. -/
theorem leCam_tv_le_isdmMinimaxQuantile {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) [∀ m alg, IsProbabilityMeasure (P m alg)] (L : M → X → ℝ)
    (hL_meas : ∀ m, Measurable (L m)) (hL_nn : ∀ m x, 0 ≤ L m x) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (M₁ M₂ : M) {Δ : ℝ} (h_sep : ∀ x, 2 * Δ ≤ L M₁ x + L M₂ x)
    (h_tv : (⨆ alg : D, tvDist (P M₁ alg) (P M₂ alg) / 2) < 1 - 2 * δ) :
    ENNReal.ofReal Δ ≤ isdmMinimaxQuantile P L δ :=
  (leCam_tv_le_isdmLowerMinimaxQuantile P L hL_meas hL_nn hδ0 hδ1 M₁ M₂ h_sep h_tv).trans
    (isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile P L δ)

/-- **Pointwise TV Le Cam bound on finite algorithm classes**: when `D` is finite, pointwise
total-variation closeness $\forall\,\mathrm{alg},\ \mathrm{TV}(\mathbb{P}^{M_1,\mathrm{alg}},
\mathbb{P}^{M_2,\mathrm{alg}}) < 1 - 2\delta$ suffices to guarantee
$\mathfrak{M}_{-}(\delta) \ge \Delta$. -/
theorem leCam_tv_forall_le_isdmLowerMinimaxQuantile {X M D : Type*} [MeasurableSpace X] [Finite D]
    (P : M → D → Measure X) [∀ m alg, IsProbabilityMeasure (P m alg)] (L : M → X → ℝ)
    (hL_meas : ∀ m, Measurable (L m)) (hL_nn : ∀ m x, 0 ≤ L m x) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (M₁ M₂ : M) {Δ : ℝ} (h_sep : ∀ x, 2 * Δ ≤ L M₁ x + L M₂ x)
    (h_tv : ∀ alg : D, tvDist (P M₁ alg) (P M₂ alg) / 2 < 1 - 2 * δ) :
    ENNReal.ofReal Δ ≤ isdmLowerMinimaxQuantile P L δ := by
  rcases isEmpty_or_nonempty D with _ | hD
  · simp
  · have : Nonempty D := hD
    obtain ⟨alg₀, halg₀⟩ := Finite.exists_max fun alg : D ↦ tvDist (P M₁ alg) (P M₂ alg) / 2
    exact leCam_tv_le_isdmLowerMinimaxQuantile P L hL_meas hL_nn hδ0 hδ1 M₁ M₂ h_sep
      ((ciSup_le halg₀).trans_lt (h_tv alg₀))

/-- **Pointwise TV Le Cam bound for strict minimax quantiles on finite algorithm classes**:
under the hypotheses of `leCam_tv_forall_le_isdmLowerMinimaxQuantile`,
$\mathfrak{M}(\delta) \ge \Delta$. -/
theorem leCam_tv_forall_le_isdmMinimaxQuantile {X M D : Type*} [MeasurableSpace X] [Finite D]
    (P : M → D → Measure X) [∀ m alg, IsProbabilityMeasure (P m alg)] (L : M → X → ℝ)
    (hL_meas : ∀ m, Measurable (L m)) (hL_nn : ∀ m x, 0 ≤ L m x) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (M₁ M₂ : M) {Δ : ℝ} (h_sep : ∀ x, 2 * Δ ≤ L M₁ x + L M₂ x)
    (h_tv : ∀ alg : D, tvDist (P M₁ alg) (P M₂ alg) / 2 < 1 - 2 * δ) :
    ENNReal.ofReal Δ ≤ isdmMinimaxQuantile P L δ :=
  (leCam_tv_forall_le_isdmLowerMinimaxQuantile P L hL_meas hL_nn hδ0 hδ1 M₁ M₂ h_sep h_tv).trans
    (isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile P L δ)

/-- **High-probability interactive Le Cam bound (supremum KL condition)**: if
$\sup_{\mathrm{ALG}} \mathrm{KL}(\mathbb{P}^{M_1,\mathrm{ALG}} \Vert
\mathbb{P}^{M_2,\mathrm{ALG}}) < \log(1 / (4\delta(1-\delta)))$ for $\delta \in (0, 1/2)$ and
$L(M_1, x) + L(M_2, x) \ge 2\Delta$ for all $x$, then $\mathfrak{M}_{-}(\delta) \ge \Delta$. -/
theorem leCam_kl_le_isdmLowerMinimaxQuantile {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) [∀ m alg, IsProbabilityMeasure (P m alg)] (L : M → X → ℝ)
    (hL_meas : ∀ m, Measurable (L m)) (hL_nn : ∀ m x, 0 ≤ L m x) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (M₁ M₂ : M) {Δ : ℝ} (h_sep : ∀ x, 2 * Δ ≤ L M₁ x + L M₂ x)
    (h_kl : (⨆ alg : D, InformationTheory.klDiv (P M₁ alg) (P M₂ alg)) <
      ENNReal.ofReal (Real.log (1 / (4 * δ * (1 - δ))))) :
    ENNReal.ofReal Δ ≤ isdmLowerMinimaxQuantile P L δ := by
  rcases isEmpty_or_nonempty D with _ | hD
  · simp
  · have : Nonempty D := hD
    refine leCam_tv_le_isdmLowerMinimaxQuantile P L hL_meas hL_nn hδ0 hδ1 M₁ M₂ h_sep ?_
    set K : ℝ≥0∞ := ⨆ alg : D, InformationTheory.klDiv (P M₁ alg) (P M₂ alg)
    have hK_top : K ≠ ⊤ := h_kl.ne_top
    have h_exp_gt : 4 * δ * (1 - δ) < Real.exp (-K.toReal) := by
      have h1 : Real.log (4 * δ * (1 - δ)) < -K.toReal := by
        have hlt := ENNReal.toReal_lt_of_lt_ofReal h_kl
        rw [one_div, Real.log_inv] at hlt; linarith
      simpa only [Real.exp_log (by nlinarith : 0 < 4 * δ * (1 - δ))] using Real.exp_lt_exp.2 h1
    have h_sqrt_lt : √(1 - Real.exp (-K.toReal)) < 1 - 2 * δ := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - 2 * δ)]
      exact Real.sqrt_lt_sqrt
        (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ENNReal.toReal_nonneg))) (by nlinarith)
    refine (ciSup_le fun alg ↦ ?_).trans_lt h_sqrt_lt
    have hkl_le : InformationTheory.klDiv (P M₁ alg) (P M₂ alg) ≤ K :=
      le_iSup (fun a ↦ InformationTheory.klDiv (P M₁ a) (P M₂ a)) alg
    have hexp_le : Real.exp (-K.toReal) ≤
        Real.exp (-(InformationTheory.klDiv (P M₁ alg) (P M₂ alg)).toReal) :=
      Real.exp_le_exp.2 (neg_le_neg (ENNReal.toReal_mono hK_top hkl_le))
    rw [← Real.sqrt_sq (div_nonneg tvDist_nonneg (by norm_num))]
    exact Real.sqrt_le_sqrt (by
      linarith [InformationTheory.tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv
        (μ := P M₁ alg) (ν := P M₂ alg) (ne_top_of_le_ne_top hK_top hkl_le)])

private lemma mul_log_div_le_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log (b / a) ≤ b - a := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rwa [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at h

private lemma binaryKL_mono_right_of_pos_of_le {u v q : unitInterval}
    (hu0 : 0 < (u : ℝ)) (huv : (u : ℝ) ≤ v) (hvq : (v : ℝ) ≤ q) :
    InformationTheory.binaryKL u v ≤ InformationTheory.binaryKL u q := by
  rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
  · rw [show u = 1 from Subtype.ext hu1,
      show v = 1 from Subtype.ext (show (v : ℝ) = 1 from le_antisymm v.2.2 (by linarith)),
      show q = 1 from Subtype.ext (show (q : ℝ) = 1 from le_antisymm q.2.2 (by linarith))]
  rcases eq_or_lt_of_le q.2.2 with hq1 | hq1
  · rw [show q = 1 from Subtype.ext hq1, InformationTheory.binaryKL_one_right u,
      ite_eq_right (fun h ↦ hu1.ne (congrArg Subtype.val h))]
    exact le_top
  · have hv0 : 0 < (v : ℝ) := hu0.trans_le huv
    have hv1 : (v : ℝ) < 1 := hvq.trans_lt hq1
    have hq0 : 0 < (q : ℝ) := hv0.trans_le hvq
    rw [InformationTheory.binaryKL_of_pos_of_lt_one u hv0 hv1,
      InformationTheory.binaryKL_of_pos_of_lt_one u hq0 hq1]
    refine ENNReal.ofReal_le_ofReal ?_
    set u' : ℝ := (u : ℝ); set v' : ℝ := (v : ℝ); set q' : ℝ := (q : ℝ)
    have h1v : 0 < 1 - v' := sub_pos.2 hv1
    have h1q : 0 < 1 - q' := sub_pos.2 hq1
    have h_ident :
        (u' * Real.log (u' / q') + (1 - u') * Real.log ((1 - u') / (1 - q'))) -
          (u' * Real.log (u' / v') + (1 - u') * Real.log ((1 - u') / (1 - v'))) =
          (v' - u') * (Real.log (q' / v') + Real.log ((1 - v') / (1 - q'))) -
            (v' * Real.log (q' / v') + (1 - v') * Real.log ((1 - q') / (1 - v'))) := by
      rw [Real.log_div hu0.ne' hq0.ne', Real.log_div (sub_pos.2 hu1).ne' h1q.ne',
        Real.log_div hu0.ne' hv0.ne', Real.log_div (sub_pos.2 hu1).ne' h1v.ne',
        Real.log_div hq0.ne' hv0.ne', Real.log_div h1v.ne' h1q.ne',
        Real.log_div h1q.ne' h1v.ne']
      ring
    have h1 : 0 ≤ (v' - u') * (Real.log (q' / v') + Real.log ((1 - v') / (1 - q'))) :=
      mul_nonneg (sub_nonneg.2 huv) (add_nonneg
        (Real.log_nonneg ((one_le_div hv0).2 hvq))
        (Real.log_nonneg ((one_le_div h1q).2 (by linarith))))
    have h2 := mul_log_div_le_sub hv0 hq0
    have h3 := mul_log_div_le_sub h1v h1q
    linarith only [h_ident, h1, h2, h3]

private lemma binaryKL_le_of_le_of_le {p u v q : unitInterval}
    (hu0 : 0 < (u : ℝ)) (huv : (u : ℝ) ≤ v) (hpu : (p : ℝ) ≤ u) (hvq : (v : ℝ) ≤ q) :
    InformationTheory.binaryKL u v ≤ InformationTheory.binaryKL p q := by
  refine (binaryKL_mono_right_of_pos_of_le hu0 huv hvq).trans ?_
  simpa only [InformationTheory.fDiv_mul_log, ← InformationTheory.binaryKL_def] using
    InformationTheory.fDiv_bernoulliMeasure_antitone_left_of_le
      (Real.convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ)))
      (by simp) q u p hpu (huv.trans hvq)

private lemma exists_binaryKL_slack_of_lt_half {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ (η : ℝ) (_ : 0 < η) (_ : δ + η < 1 / 2),
      ENNReal.ofReal (Real.log (1 / (4 * δ * (1 - δ)))) <
        InformationTheory.binaryKL
          ⟨δ + η, by linarith, by linarith⟩
          ⟨1 - (δ + η), by linarith, by linarith⟩ := by
  let φ : ℝ → ℝ := fun t ↦ (1 - t) * Real.log ((1 - t) / t) + t * Real.log (t / (1 - t))
  have h1δ : 0 < 1 - δ := by linarith
  have h_gap : φ δ - Real.log (1 / (4 * δ * (1 - δ))) = 2 * (Real.log 2 - Real.binEntropy δ) := by
    dsimp [φ]
    rw [Real.log_div h1δ.ne' hδ0.ne', Real.log_div hδ0.ne' h1δ.ne', one_div, Real.log_inv,
      Real.log_mul (by positivity) h1δ.ne', Real.log_mul (by norm_num) hδ0.ne',
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    push_cast; ring
  have h_cont : ContinuousAt φ δ :=
    ((continuous_const.sub continuous_id).continuousAt.mul
      (ContinuousAt.comp (f := fun t : ℝ ↦ (1 - t) / t) (g := Real.log)
        (Real.continuousAt_log (div_pos h1δ hδ0).ne')
        ((continuous_const.sub continuous_id).continuousAt.div continuousAt_id hδ0.ne'))).add
      (continuousAt_id.mul (ContinuousAt.comp (f := fun t : ℝ ↦ t / (1 - t)) (g := Real.log)
        (Real.continuousAt_log (div_pos hδ0 h1δ).ne')
        (continuousAt_id.div (continuous_const.sub continuous_id).continuousAt h1δ.ne')))
  obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff.1 (Filter.Tendsto.eventually_lt
    (tendsto_const_nhds (x := Real.log (1 / (4 * δ * (1 - δ))))) h_cont
    (by linarith [Real.binEntropy_lt_log_two.2 (by linarith : δ ≠ 2⁻¹)]))
  let η : ℝ := min (ε / 2) ((1 / 2 - δ) / 2)
  have hη0 : 0 < η := lt_min (half_pos hε0) (half_pos (sub_pos.2 hδ1))
  have hη_le : η ≤ (1 / 2 - δ) / 2 := min_le_right _ _
  have hη_half : δ + η < 1 / 2 := by linarith
  have h_phi_gt : Real.log (1 / (4 * δ * (1 - δ))) < φ (δ + η) := hε (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη0]
    exact (min_le_left _ _).trans_lt (half_lt_self hε0))
  refine ⟨η, hη0, hη_half, ?_⟩
  rw [InformationTheory.binaryKL_of_pos_of_lt_one _ (by dsimp; linarith) (by dsimp; linarith),
    show ((⟨δ + η, by linarith, by linarith⟩ : unitInterval) : ℝ) *
      Real.log ((δ + η) / (1 - (δ + η))) +
      (1 - (δ + η)) * Real.log ((1 - (δ + η)) / (1 - (1 - (δ + η)))) = φ (δ + η) by
      dsimp [φ]; ring_nf]
  exact (ENNReal.ofReal_lt_ofReal_iff
    ((Real.log_pos ((one_lt_div (by nlinarith)).2 (by nlinarith))).trans h_phi_gt)).2 h_phi_gt

/-- **High-probability interactive Le Cam bound (pointwise KL condition)**: for the KL
condition, even the pointwise-in-`alg` hypothesis
$\forall\,\mathrm{ALG},\ \mathrm{KL}(\mathbb{P}^{M_1,\mathrm{ALG}} \Vert
\mathbb{P}^{M_2,\mathrm{ALG}}) < \log(1 / (4\delta(1-\delta)))$ implies
$\mathfrak{M}_{-}(\delta) \ge \Delta$. -/
theorem leCam_kl_forall_le_isdmLowerMinimaxQuantile {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) [∀ m alg, IsProbabilityMeasure (P m alg)] (L : M → X → ℝ)
    (hL_meas : ∀ m, Measurable (L m)) (hL_nn : ∀ m x, 0 ≤ L m x) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (M₁ M₂ : M) {Δ : ℝ} (h_sep : ∀ x, 2 * Δ ≤ L M₁ x + L M₂ x)
    (h_kl : ∀ alg : D, InformationTheory.klDiv (P M₁ alg) (P M₂ alg) <
      ENNReal.ofReal (Real.log (1 / (4 * δ * (1 - δ))))) :
    ENNReal.ofReal Δ ≤ isdmLowerMinimaxQuantile P L δ := by
  obtain ⟨η, hη0, hη_half, h_kl_gap⟩ := exists_binaryKL_slack_of_lt_half hδ0 hδ1
  let u : unitInterval := ⟨δ + η, by linarith, by linarith⟩
  let v : unitInterval := ⟨1 - (δ + η), by linarith, by linarith⟩
  refine ofReal_le_of_forall_pos_lt fun r hr hrΔ ↦ ?_
  refine le_isdmLowerMinimaxQuantile_of_lt_iInf_iSup_tail P L δ r ?_
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < δ + η)).2
    (lt_add_of_pos_right δ hη0)) ?_
  refine tail_iInf_iSup_ge_of_forall_alg_max_ge P L M₁ M₂ fun alg ↦ ?_
  by_contra! hlt
  let A₁ := {x | ENNReal.ofReal r < ENNReal.ofReal (L M₁ x)}
  let p₁ : unitInterval := ⟨(P M₁ alg).real A₁, by simp⟩
  let q₁ : unitInterval := ⟨(P M₂ alg).real A₁, by simp⟩
  have h1 : (p₁ : ℝ) ≤ u := (le_max_left _ _).trans hlt.le
  have h2 : (P M₂ alg).real {x | ENNReal.ofReal r < ENNReal.ofReal (L M₂ x)} ≤ δ + η :=
    (le_max_right _ _).trans hlt.le
  have hA₁ : MeasurableSet A₁ := measurableSet_lt measurable_const (hL_meas M₁).ennreal_ofReal
  have hcompl : (P M₂ alg).real A₁ᶜ ≤ δ + η := (measureReal_mono
    (threshold_event_compl_subset (L M₁) (L M₂) (hL_nn M₁) hr.le hrΔ h_sep)).trans h2
  rw [probReal_compl_eq_one_sub hA₁] at hcompl
  have hvq : (v : ℝ) ≤ q₁ := by dsimp [v, q₁]; linarith
  have hbin := binaryKL_le_of_le_of_le (by dsimp [u]; linarith) (by dsimp [u, v]; linarith) h1 hvq
  have hdp := InformationTheory.binaryKL_measureReal_le_klDiv (P M₁ alg) (P M₂ alg) hA₁
  exact absurd (h_kl_gap.trans_le (hbin.trans hdp)) (not_lt.2 (h_kl alg).le)

/-- **High-probability interactive Le Cam bound for strict minimax quantiles (supremum KL
condition)**: under the hypotheses of `leCam_kl_le_isdmLowerMinimaxQuantile`,
$\mathfrak{M}(\delta) \ge \Delta$. -/
theorem leCam_kl_le_isdmMinimaxQuantile {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) [∀ m alg, IsProbabilityMeasure (P m alg)] (L : M → X → ℝ)
    (hL_meas : ∀ m, Measurable (L m)) (hL_nn : ∀ m x, 0 ≤ L m x) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (M₁ M₂ : M) {Δ : ℝ} (h_sep : ∀ x, 2 * Δ ≤ L M₁ x + L M₂ x)
    (h_kl : (⨆ alg : D, InformationTheory.klDiv (P M₁ alg) (P M₂ alg)) <
      ENNReal.ofReal (Real.log (1 / (4 * δ * (1 - δ))))) :
    ENNReal.ofReal Δ ≤ isdmMinimaxQuantile P L δ :=
  (leCam_kl_le_isdmLowerMinimaxQuantile P L hL_meas hL_nn hδ0 hδ1 M₁ M₂ h_sep h_kl).trans
    (isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile P L δ)

/-- **High-probability interactive Le Cam bound for strict minimax quantiles (pointwise KL
condition)**: under the hypotheses of `leCam_kl_forall_le_isdmLowerMinimaxQuantile`,
$\mathfrak{M}(\delta) \ge \Delta$. -/
theorem leCam_kl_forall_le_isdmMinimaxQuantile {X M D : Type*} [MeasurableSpace X]
    (P : M → D → Measure X) [∀ m alg, IsProbabilityMeasure (P m alg)] (L : M → X → ℝ)
    (hL_meas : ∀ m, Measurable (L m)) (hL_nn : ∀ m x, 0 ≤ L m x) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (M₁ M₂ : M) {Δ : ℝ} (h_sep : ∀ x, 2 * Δ ≤ L M₁ x + L M₂ x)
    (h_kl : ∀ alg : D, InformationTheory.klDiv (P M₁ alg) (P M₂ alg) <
      ENNReal.ofReal (Real.log (1 / (4 * δ * (1 - δ))))) :
    ENNReal.ofReal Δ ≤ isdmMinimaxQuantile P L δ :=
  (leCam_kl_forall_le_isdmLowerMinimaxQuantile P L hL_meas hL_nn hδ0 hδ1 M₁ M₂ h_sep h_kl).trans
    (isdmLowerMinimaxQuantile_le_isdmMinimaxQuantile P L δ)

private lemma bernoulli_singleton_true (p : unitInterval) :
    bernoulliMeasure true false p {true} = ENNReal.ofReal p := by
  rw [← ofReal_measureReal,
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]

private lemma bernoulli_singleton_false (p : unitInterval) :
    bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [← ofReal_measureReal,
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]

private def boolIndicatorLoss : Bool → Bool → ℝ
  | true, x => if x then 1 else 0
  | false, x => if x then 0 else 1

private lemma measurable_boolIndicatorLoss (m : Bool) : Measurable (boolIndicatorLoss m) :=
  Measurable.of_discrete

private lemma boolIndicatorLoss_nonneg (m x : Bool) : 0 ≤ boolIndicatorLoss m x := by
  cases m <;> cases x <;> norm_num [boolIndicatorLoss]

private lemma one_le_boolIndicatorLoss_add (x : Bool) :
    2 * (1 / 2 : ℝ) ≤ boolIndicatorLoss true x + boolIndicatorLoss false x := by
  cases x <;> norm_num [boolIndicatorLoss]

/-- **Counterexample to the pointwise total-variation Le Cam bound**: on `Bool` outcomes and models
indexed by `ℕ` algorithms, there exist probability laws `P`, a non-negative measurable loss `L`,
$\delta = 1/4 \in (0, 1/2)$, and $\Delta = 1/2 > 0$ satisfying
$L(\mathrm{true}, x) + L(\mathrm{false}, x) \ge 2\Delta$ for all $x$ and
$\mathrm{TV}(\mathbb{P}^{\mathrm{true}, n}, \mathbb{P}^{\mathrm{false}, n}) < 1 - 2\delta$
for every $n \in \mathbb{N}$, while $\mathfrak{M}_{-}(\delta) = 0 < \Delta$. -/
theorem exists_leCam_pointwise_tv_counterexample :
    ∃ (P : Bool → ℕ → Measure Bool) (L : Bool → Bool → ℝ) (δ Δ : ℝ),
      (∀ m alg, IsProbabilityMeasure (P m alg)) ∧
      (∀ m, Measurable (L m)) ∧
      (∀ m x, 0 ≤ L m x) ∧
      δ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      0 < Δ ∧
      (∀ x, 2 * Δ ≤ L true x + L false x) ∧
      (∀ alg : ℕ, tvDist (P true alg) (P false alg) / 2 < 1 - 2 * δ) ∧
      isdmLowerMinimaxQuantile P L δ = 0 ∧
      isdmLowerMinimaxQuantile P L δ < ENNReal.ofReal Δ := by
  let ε : ℕ → ℝ := fun n ↦ 1 / (2 * ((n : ℝ) + 2))
  have hε_le : ∀ n : ℕ, ε n ≤ 1 / 4 := fun n ↦
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let pTrue : ℕ → unitInterval := fun n ↦ ⟨1 / 4 + ε n, by positivity, by linarith [hε_le n]⟩
  let pFalse : ℕ → unitInterval := fun n ↦
    ⟨3 / 4 - ε n, by linarith [hε_le n], by linarith [(by positivity : 0 ≤ ε n)]⟩
  let P : Bool → ℕ → Measure Bool := fun m n ↦
    Bool.rec (bernoulliMeasure true false (pFalse n)) (bernoulliMeasure true false (pTrue n)) m
  refine ⟨P, boolIndicatorLoss, 1 / 4, 1 / 2,
    fun m _ ↦ by cases m <;> dsimp [P] <;> infer_instance,
    measurable_boolIndicatorLoss, boolIndicatorLoss_nonneg,
    ⟨by norm_num, by norm_num⟩, by norm_num, one_le_boolIndicatorLoss_add, ?_, ?_⟩
  · intro n
    let c : ℝ := 1 / 2 - 1 / ((n : ℝ) + 2)
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hc_nn : 0 ≤ c := by dsimp [c]; linarith
    have hc_lt : c < 1 / 2 := by dsimp [c]; linarith [(by positivity : 0 < 1 / ((n : ℝ) + 2))]
    have hetv : etvDist (P true n) (P false n) ≤ 2 * ENNReal.ofReal c := by
      refine (etvDist_le_two_mul_iff (μ := P true n) (ν := P false n)
        (by rw [measure_univ, measure_univ])).2 fun A _ ↦ ?_
      by_cases ht : true ∈ A <;> by_cases hf : false ∈ A
      · rw [show A = Set.univ from eq_univ_iff_forall.2 fun b ↦ by cases b <;> assumption,
          measure_univ, measure_univ]
        exact le_self_add
      · rw [show A = {true} by ext b; cases b <;> simp [ht, hf],
          bernoulli_singleton_true, bernoulli_singleton_true]
        exact le_add_of_le_of_nonneg
          (ENNReal.ofReal_le_ofReal (by dsimp [pTrue, pFalse]; linarith [hε_le n])) zero_le
      · rw [show A = {false} by ext b; cases b <;> simp [ht, hf],
          bernoulli_singleton_false, bernoulli_singleton_false,
          ← ENNReal.ofReal_add (sub_nonneg.2 (pFalse n).2.2) hc_nn]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp [pTrue, pFalse, ε, c]; field_simp; ring))
      · rw [show A = ∅ by ext b; cases b <;> simp [ht, hf], measure_empty, measure_empty]
        exact zero_le
    have htv_le : tvDist (P true n) (P false n) ≤ 2 * c := by
      simpa [tvDist, ENNReal.toReal_mul, hc_nn] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hetv
    linarith
  · have hle : isdmLowerMinimaxQuantile P boolIndicatorLoss (1 / 4) ≤ 0 := by
      refine (isdmLowerMinimaxQuantile_le_iff P boolIndicatorLoss (1 / 4) 0).2 fun r' _ ↦ ?_
      have h_inf_le :
          (⨅ n : ℕ, ⨆ m : Bool, P m n {x | r' < ENNReal.ofReal (boolIndicatorLoss m x)}) ≤
            ⨅ n : ℕ, ENNReal.ofReal (1 / 4 + ε n) := by
        refine iInf_mono fun n ↦ iSup_le fun m ↦ ?_
        cases m
        · refine (measure_mono (t := {false}) fun x hx ↦ by
            rw [mem_ofPred_eq] at hx; cases x <;> simp_all [boolIndicatorLoss]).trans ?_
          rw [bernoulli_singleton_false]
          exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp [pFalse]; ring))
        · refine (measure_mono (t := {true}) fun x hx ↦ by
            rw [mem_ofPred_eq] at hx; cases x <;> simp_all [boolIndicatorLoss]).trans ?_
          rw [bernoulli_singleton_true]
      refine h_inf_le.trans ?_
      by_contra! hlt
      have htop : (⨅ n : ℕ, ENNReal.ofReal (1 / 4 + ε n)) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ 0)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2
        ((ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) htop).1 hlt))
      have hlt_n : 1 / 4 + ε n < (⨅ k : ℕ, ENNReal.ofReal (1 / 4 + ε k)).toReal := by
        dsimp [ε]
        linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (n : ℝ) + 1)
          (by linarith [Nat.cast_nonneg (α := ℝ) n] : (n : ℝ) + 1 < 2 * ((n : ℝ) + 2))]
      exact absurd (iInf_le (fun k : ℕ ↦ ENNReal.ofReal (1 / 4 + ε k)) n)
        (not_le.2 ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop).2 hlt_n))
    have h0 : isdmLowerMinimaxQuantile P boolIndicatorLoss (1 / 4) = 0 := le_antisymm hle zero_le
    exact ⟨h0, h0 ▸ ENNReal.ofReal_pos.2 (by norm_num)⟩

/-- **Positive non-vacuity witness on `Bool`**: concrete ISDM instance satisfying all hypotheses
of `leCam_kl_le_isdmLowerMinimaxQuantile` with
$0 < \Delta \le \mathfrak{M}_{-}(\delta) < \infty$. -/
theorem exists_leCam_positive_witness :
    ∃ (P : Bool → Bool → Measure Bool) (L : Bool → Bool → ℝ) (δ Δ : ℝ),
      (∀ m alg, IsProbabilityMeasure (P m alg)) ∧
      (∀ m, Measurable (L m)) ∧
      (∀ m x, 0 ≤ L m x) ∧
      δ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      0 < Δ ∧
      (∀ x, 2 * Δ ≤ L true x + L false x) ∧
      (⨆ alg : Bool, InformationTheory.klDiv (P true alg) (P false alg)) <
        ENNReal.ofReal (Real.log (1 / (4 * δ * (1 - δ)))) ∧
      0 < ENNReal.ofReal Δ ∧
      ENNReal.ofReal Δ ≤ isdmLowerMinimaxQuantile P L δ ∧
      isdmLowerMinimaxQuantile P L δ < ⊤ := by
  let p₁ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₂ : unitInterval := ⟨5 / 8, by norm_num, by norm_num⟩
  let P : Bool → Bool → Measure Bool := fun m _ ↦
    Bool.rec (bernoulliMeasure true false p₂) (bernoulliMeasure true false p₁) m
  have hP : ∀ m alg, IsProbabilityMeasure (P m alg) := fun m _ ↦ by
    cases m <;> dsimp [P] <;> infer_instance
  have h_kl : (⨆ alg : Bool, InformationTheory.klDiv (P true alg) (P false alg)) <
      ENNReal.ofReal (Real.log (1 / (4 * (1 / 4 : ℝ) * (1 - 1 / 4)))) := by
    dsimp [P]
    rw [ciSup_const, ← InformationTheory.binaryKL_def,
      InformationTheory.binaryKL_of_pos_of_lt_one p₁ (by norm_num [p₂]) (by norm_num [p₂]),
      show (1 : ℝ) / (4 * (1 / 4) * (1 - 1 / 4)) = 4 / 3 by norm_num]
    refine (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num))).2 ?_
    have h_eq : (p₁ : ℝ) * Real.log ((p₁ : ℝ) / p₂) +
        (1 - (p₁ : ℝ)) * Real.log ((1 - (p₁ : ℝ)) / (1 - p₂)) =
        (1 / 2 : ℝ) * Real.log (16 / 15) := by
      rw [show (p₁ : ℝ) = 1 / 2 from rfl, show (p₂ : ℝ) = 5 / 8 from rfl,
        show (1 / 2 : ℝ) / (5 / 8) = 4 / 5 by norm_num,
        show (1 - (1 / 2 : ℝ)) / (1 - 5 / 8) = 4 / 3 by norm_num,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← mul_add,
        ← Real.log_mul (by norm_num) (by norm_num),
        show (4 / 5 : ℝ) * (4 / 3) = 16 / 15 by norm_num]
    linarith [(Real.log_lt_log (by norm_num) (by norm_num) :
      Real.log (16 / 15) < Real.log ((4 / 3) ^ (2 : ℝ))).trans_eq
      (Real.log_rpow (by norm_num : (0 : ℝ) < 4 / 3) 2)]
  have h_lower : ENNReal.ofReal (1 / 2) ≤ isdmLowerMinimaxQuantile P boolIndicatorLoss (1 / 4) :=
    @leCam_kl_le_isdmLowerMinimaxQuantile Bool Bool Bool _ P hP boolIndicatorLoss
      measurable_boolIndicatorLoss boolIndicatorLoss_nonneg
      (1 / 4) (by norm_num) (by norm_num) true false (1 / 2) one_le_boolIndicatorLoss_add h_kl
  have h_upper : isdmLowerMinimaxQuantile P boolIndicatorLoss (1 / 4) ≤ ENNReal.ofReal 1 := by
    refine (isdmLowerMinimaxQuantile_le_iff P boolIndicatorLoss (1 / 4) (ENNReal.ofReal 1)).2
      fun r' hr' ↦ iInf_le_of_le true (iSup_le fun m ↦ ?_)
    rw [show {x | r' < ENNReal.ofReal (boolIndicatorLoss m x)} = ∅ from
      eq_empty_of_forall_notMem fun x hx ↦ by
        rw [mem_ofPred_eq] at hx
        exact not_lt.2 ((ENNReal.ofReal_le_ofReal
          (by cases m <;> cases x <;> norm_num [boolIndicatorLoss])).trans hr'.le) hx,
      measure_empty]
    exact zero_le
  exact ⟨P, boolIndicatorLoss, 1 / 4, 1 / 2, hP, measurable_boolIndicatorLoss,
    boolIndicatorLoss_nonneg, ⟨by norm_num, by norm_num⟩, by norm_num,
    one_le_boolIndicatorLoss_add, h_kl, ENNReal.ofReal_pos.2 (by norm_num), h_lower,
    h_upper.trans_lt ENNReal.ofReal_lt_top⟩

end

end Papers.arxiv_2510_05808
