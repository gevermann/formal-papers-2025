module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan R. Pearse, Howard Bondell,
   "Power-divergence copulas: A new class of Archimedean copulas, with an insurance
   application", arXiv:2510.06177 (v1), https://arxiv.org/abs/2510.06177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06177.AbsoluteContinuity
public import Papers.arxiv_2510_06177.TailDependence
public import PaperLib.Statistics.Dependence.Concordance.ArchimedeanKendall

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ZetaValues

/-!
# Kendall's Tau, Exact Evaluations, Monotonicity, and Inversion for PD Copulas

This module formalizes Kendall's rank correlation $\tau(\lambda)$ for the bivariate
power-divergence copula family $C_\lambda$ (Section 3.7, Equation (13) and Proposition 3.3 of
Pearse and Bondell, `arXiv:2510.06177v1`), establishing:

1. **Definition and generator-ratio representation** (`pdKendallsTau`): closed-form values
   $3 - 4\log 2$ at $\lambda = 0$ and $7 - 2\pi^2/3$ at $\lambda = -1$, integral formula for
   $\lambda \notin \{-1, 0\}$, and the unified Archimedean identity
   $\tau(\lambda) = 1 + 4 \int_0^1 \phi_\lambda(s) / \phi_\lambda'(s)\,ds =
   3 - 4 \int_0^1 K_\lambda(s)\,ds$ across all $\lambda \in \mathbb{R}$.
2. **Population Kendall's tau identity**: `ProbabilityTheory.kendallTau (pdCopula lam).measure =
   pdKendallsTau lam` for every $\lambda \in \mathbb{R}$, proved via layer-cake integration of
   `pdKendallFun` against `(pdCopula lam).measure`.
3. **Strict monotonicity, continuity, limits, and unique inversion** (`prop_Kendalls_tau_lambda`,
   `strictAnti_pdKendallsTau`, `continuous_pdKendallsTau`, `tendsto_pdKendallsTau_atTop`,
   `tendsto_pdKendallsTau_atBot`, `range_pdKendallsTau`, `existsUnique_pdKendallsTau_eq`):
   $\tau : \mathbb{R} \to (-1, 1)$ is continuous and strictly decreasing with
   $\lim_{\lambda \to \infty} \tau(\lambda) = -1$ and
   $\lim_{\lambda \to -\infty} \tau(\lambda) = 1$, giving a unique method-of-moments inverse
   $\hat{\lambda}$ for every target $\tau_0 \in (-1, 1)$.

## Main declarations

* `Papers.arxiv_2510_06177.pdKendallsTau`,
  `Papers.arxiv_2510_06177.pdKendallsTau_zero_param`,
  `Papers.arxiv_2510_06177.pdKendallsTau_neg_one_param`,
  `Papers.arxiv_2510_06177.pdKendallsTau_eq_one_add_four_mul_integral`,
  `Papers.arxiv_2510_06177.pdKendallsTau_eq_three_sub_four_mul_integral`:
  Kendall's tau of `pdCopula lam`, special values at `0` and `-1`, and Archimedean integral
  representations.
* `Papers.arxiv_2510_06177.kendallTau_pdCopula_measure`:
  equivalence between `ProbabilityTheory.kendallTau (pdCopula lam).measure` and
  `pdKendallsTau lam`.
* `Papers.arxiv_2510_06177.strictAnti_pdKendallsTau`,
  `Papers.arxiv_2510_06177.continuous_pdKendallsTau`,
  `Papers.arxiv_2510_06177.tendsto_pdKendallsTau_atTop`,
  `Papers.arxiv_2510_06177.tendsto_pdKendallsTau_atBot`,
  `Papers.arxiv_2510_06177.pdKendallsTau_mem_Ioo`,
  `Papers.arxiv_2510_06177.range_pdKendallsTau`,
  `Papers.arxiv_2510_06177.existsUnique_pdKendallsTau_eq`,
  `Papers.arxiv_2510_06177.prop_Kendalls_tau_lambda`:
  strict decrease, continuity, Fréchet–Hoeffding limits $\pm 1$, range $(-1, 1)$, and unique
  inversion on $(-1, 1)$.

## Source correspondence

* Section 3.7 (`\label{sec:dependence_measures}`, Equation (13) `\eqref{eqn:Kendalls_tau}`,
  Proposition 3.3 `\label{prop:Kendalls_tau_lambda}`, lines 337–352) in
  `PearseBondell_ArchCopula_Arxiv.tex` (`arXiv:2510.06177v1`).

## Formalization notes

* **Formalization note** (Section 3.7, `PearseBondell_ArchCopula_Arxiv.tex`, `arXiv:2510.06177v1`,
  line 351): The exposition states that there is a unique $\hat{\lambda}$ for every
  $\bar{\tau}_n \in [-1, 1]$. For finite $\lambda \in \mathbb{R}$, $\tau(\lambda)$ takes values
  strictly inside the open interval $(-1, 1)$ (`pdKendallsTau_mem_Ioo`), approaching $-1$ and $1$
  only in the limits $\lambda \to \infty$ and $\lambda \to -\infty$; hence unique inversion in
  $\mathbb{R}$ holds on $(-1, 1)$ (`existsUnique_pdKendallsTau_eq`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2510_06177

/-! ### 1. Kendall's Tau Definition and Elementary Integrability -/

/-- Population Kendall's tau $\tau(\lambda)$ of the bivariate power-divergence copula $C_\lambda$:
* $\tau(0) = 3 - 4 \log 2$,
* $\tau(-1) = 7 - 2 \pi^2 / 3$,
* $\tau(\lambda) = 1 + \frac{2}{\lambda + 1} - \frac{4\lambda}{\lambda + 1}
  \int_0^1 \frac{s - 1}{s^\lambda - 1}\,ds$ for $\lambda \notin \{-1, 0\}$. -/
def pdKendallsTau (lam : ℝ) : ℝ :=
  if lam = 0 then 3 - 4 * Real.log 2
  else if lam = -1 then 7 - 2 * Real.pi ^ 2 / 3
  else 1 + 2 / (lam + 1) - (4 * lam / (lam + 1)) * ∫ s in (0 : ℝ)..1, (s - 1) / (s ^ lam - 1)

/-- Definitional unfolding of `pdKendallsTau`. -/
theorem pdKendallsTau_def (lam : ℝ) :
    pdKendallsTau lam =
      if lam = 0 then 3 - 4 * Real.log 2
      else if lam = -1 then 7 - 2 * Real.pi ^ 2 / 3
      else 1 + 2 / (lam + 1) - (4 * lam / (lam + 1)) * ∫ s in (0 : ℝ)..1, (s - 1) / (s ^ lam - 1) :=
  (rfl)

/-- Closed-form value $\tau(0) = 3 - 4 \log 2$. -/
theorem pdKendallsTau_zero_param : pdKendallsTau 0 = 3 - 4 * Real.log 2 := by
  simp [pdKendallsTau_def]

/-- Closed-form value $\tau(-1) = 7 - 2 \pi^2 / 3$. -/
theorem pdKendallsTau_neg_one_param : pdKendallsTau (-1) = 7 - 2 * Real.pi ^ 2 / 3 := by
  simp [pdKendallsTau_def]

/-- General branch evaluation of `pdKendallsTau` when $\lambda \notin \{-1, 0\}$. -/
theorem pdKendallsTau_of_ne {lam : ℝ} (h0 : lam ≠ 0) (h1 : lam ≠ -1) :
    pdKendallsTau lam =
      1 + 2 / (lam + 1) - (4 * lam / (lam + 1)) * ∫ s in (0 : ℝ)..1, (s - 1) / (s ^ lam - 1) := by
  simp [pdKendallsTau_def, h0, h1]

private lemma sub_div_rpow_sub_pos_of_pos {lam s : ℝ} (hpos : 0 < lam)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (s - 1) / (s ^ lam - 1) :=
  div_pos_of_neg_of_neg (by linarith [hs.2])
    (sub_neg.mpr (Real.rpow_lt_one hs.1.le hs.2 hpos))

private lemma sub_div_rpow_sub_neg_of_neg {lam s : ℝ} (hneg : lam < 0)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (s - 1) / (s ^ lam - 1) < 0 := by
  have hlt : 1 < s ^ lam := by
    have h1 : s ^ (-lam) < 1 := Real.rpow_lt_one hs.1.le hs.2 (neg_pos.mpr hneg)
    have h2 : 0 < s ^ (-lam) := Real.rpow_pos_of_pos hs.1 (-lam)
    rw [← neg_neg lam, Real.rpow_neg hs.1.le]
    exact (one_lt_inv₀ h2).mpr h1
  exact div_neg_of_neg_of_pos (by linarith [hs.2]) (by linarith)

private lemma one_sub_div_one_sub_rpow_le_one_of_one_le {lam s : ℝ} (hlam : 1 ≤ lam)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - s) / (1 - s ^ lam) ≤ 1 := by
  have hpos : 0 < lam := by linarith
  have hlt : s ^ lam < 1 := Real.rpow_lt_one hs.1.le hs.2 hpos
  have hle : s ^ lam ≤ s := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.le hlam
  rw [div_le_one (by linarith)]
  linarith

private lemma abs_sub_div_rpow_sub_le_max {lam s : ℝ} (h0 : lam ≠ 0) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    |(s - 1) / (s ^ lam - 1)| ≤ max 1 (1 / |lam|) := by
  rcases le_or_gt 1 lam with hge1 | hlt1
  · rw [abs_of_pos (sub_div_rpow_sub_pos_of_pos (by linarith) hs),
      ← neg_div_neg_eq, neg_sub, neg_sub]
    exact (one_sub_div_one_sub_rpow_le_one_of_one_le hge1 hs).trans (le_max_left _ _)
  · rcases lt_or_gt_of_ne h0 with hneg | hpos
    · rw [abs_of_neg (sub_div_rpow_sub_neg_of_neg hneg hs), ← neg_div, neg_sub]
      rcases le_or_gt (-1) lam with hge_neg1 | hlt_neg1
      · have hcont : ContinuousOn (fun x : ℝ ↦ x ^ lam) (Set.Icc s 1) :=
          continuousOn_id.rpow_const fun x hx ↦ Or.inl (hs.1.trans_le hx.1).ne'
        have hderiv : ∀ x ∈ Set.Ioo s 1, HasDerivAt (fun y : ℝ ↦ y ^ lam) (lam * x ^ (lam - 1)) x :=
          fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (hs.1.trans hx.1).ne')
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ lam)
          (fun x ↦ lam * x ^ (lam - 1)) hs.2 hcont hderiv
        rw [Real.one_rpow] at hξ_eq
        have hξ_ge : 1 ≤ ξ ^ (lam - 1) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hs.1.trans hξ.1) hξ.2.le (by linarith)
        have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
        have hslam_gt : 1 < s ^ lam := by
          have h1 : s ^ (-lam) < 1 := Real.rpow_lt_one hs.1.le hs.2 (neg_pos.mpr hneg)
          have h2 : 0 < s ^ (-lam) := Real.rpow_pos_of_pos hs.1 (-lam)
          rw [← neg_neg lam, Real.rpow_neg hs.1.le]
          exact (one_lt_inv₀ h2).mpr h1
        have hslope_mul : 1 - s ^ lam = (lam * ξ ^ (lam - 1)) * (1 - s) := by
          rw [hξ_eq, div_mul_cancel₀ _ h1s_pos.ne']
        have hden_ge : (-lam) * (1 - s) ≤ s ^ lam - 1 := by
          have h1 : (-lam) * 1 ≤ (-lam) * ξ ^ (lam - 1) :=
            mul_le_mul_of_nonneg_left hξ_ge (by linarith)
          nlinarith
        have habs : |lam| = -lam := abs_of_neg hneg
        have hdiv : (1 - s) / (s ^ lam - 1) ≤ 1 / (-lam) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        rw [habs]
        exact hdiv.trans (le_max_right _ _)
      · have hneg_gt1 : 1 < -lam := by linarith
        have hsp_pos : 0 < s ^ (-lam) := Real.rpow_pos_of_pos hs.1 (-lam)
        have hsp_lt1 : s ^ (-lam) < 1 := Real.rpow_lt_one hs.1.le hs.2 (by linarith)
        have hid : (1 - s) / (s ^ lam - 1) = s ^ (-lam) * ((1 - s) / (1 - s ^ (-lam))) := by
          have hinv : s ^ lam = (s ^ (-lam))⁻¹ := by
            rw [← Real.rpow_neg hs.1.le, neg_neg]
          rw [hinv]
          field_simp [hsp_pos.ne', (show 1 - s ^ (-lam) ≠ 0 by linarith)]
        have hsub_le : (1 - s) / (1 - s ^ (-lam)) ≤ 1 :=
          one_sub_div_one_sub_rpow_le_one_of_one_le hneg_gt1.le hs
        have hnn : 0 ≤ (1 - s) / (1 - s ^ (-lam)) :=
          div_nonneg (by linarith [hs.2]) (by linarith)
        rw [hid]
        have h1 : s ^ (-lam) * ((1 - s) / (1 - s ^ (-lam))) ≤ 1 * 1 :=
          mul_le_mul hsp_lt1.le hsub_le hnn zero_le_one
        linarith [le_max_left (1 : ℝ) (1 / |lam|)]
    · rw [abs_of_pos (sub_div_rpow_sub_pos_of_pos hpos hs)]
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ lam) (Set.Icc s 1) :=
        continuousOn_id.rpow_const fun x hx ↦ Or.inl (hs.1.trans_le hx.1).ne'
      have hderiv : ∀ x ∈ Set.Ioo s 1, HasDerivAt (fun y : ℝ ↦ y ^ lam) (lam * x ^ (lam - 1)) x :=
        fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (hs.1.trans hx.1).ne')
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ lam)
        (fun x ↦ lam * x ^ (lam - 1)) hs.2 hcont hderiv
      rw [Real.one_rpow] at hξ_eq
      have hξ_ge : 1 ≤ ξ ^ (lam - 1) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hs.1.trans hξ.1) hξ.2.le (by linarith)
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
      have hslam_lt : s ^ lam < 1 := Real.rpow_lt_one hs.1.le hs.2 hpos
      have hslope_mul : 1 - s ^ lam = (lam * ξ ^ (lam - 1)) * (1 - s) := by
        rw [hξ_eq, div_mul_cancel₀ _ h1s_pos.ne']
      have hden_ge : lam * (1 - s) ≤ 1 - s ^ lam := by
        have h1 : lam * 1 ≤ lam * ξ ^ (lam - 1) := mul_le_mul_of_nonneg_left hξ_ge hpos.le
        nlinarith
      have habs : |lam| = lam := abs_of_pos hpos
      have hpos_form : (s - 1) / (s ^ lam - 1) = (1 - s) / (1 - s ^ lam) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      have hdiv : (s - 1) / (s ^ lam - 1) ≤ 1 / lam := by
        rw [hpos_form, div_le_div_iff₀ (by linarith) hpos]
        nlinarith
      rw [habs]
      exact hdiv.trans (le_max_right _ _)

private lemma abs_sub_div_rpow_sub_le_one_of_one_le_abs {lam s : ℝ} (hlam : 1 ≤ |lam|)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    |(s - 1) / (s ^ lam - 1)| ≤ 1 := by
  have h0 : lam ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hlam)
  have h1 : 1 / |lam| ≤ 1 := (div_le_one (by linarith)).mpr hlam
  exact (abs_sub_div_rpow_sub_le_max h0 hs).trans (max_le le_rfl h1)

private lemma intervalIntegrable_sub_div_rpow_sub {lam : ℝ} (h0 : lam ≠ 0) :
    IntervalIntegrable (fun s : ℝ ↦ (s - 1) / (s ^ lam - 1)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ (max 1 (1 / |lam|)) ?_
  · have hcont : ContinuousOn (fun s : ℝ ↦ (s - 1) / (s ^ lam - 1)) (Set.Ioo 0 1) := by
      refine ((continuous_id.sub continuous_const).continuousOn).div
        (((continuousOn_id (α := ℝ)).rpow_const fun s (hs : s ∈ Set.Ioo (0 : ℝ) 1) ↦
          Or.inl hs.1.ne').sub continuousOn_const) ?_
      intro s hs hsub
      have hne : s ^ lam ≠ 1 := by
        rcases lt_or_gt_of_ne h0 with hneg | hpos
        · have h1 : s ^ (-lam) < 1 := Real.rpow_lt_one hs.1.le hs.2 (neg_pos.mpr hneg)
          have h2 : 0 < s ^ (-lam) := Real.rpow_pos_of_pos hs.1 (-lam)
          rw [← neg_neg lam, Real.rpow_neg hs.1.le]
          exact ((one_lt_inv₀ h2).mpr h1).ne'
        · exact (Real.rpow_lt_one hs.1.le hs.2 hpos).ne
      exact hne (sub_eq_zero.mp hsub)
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs]
    exact abs_sub_div_rpow_sub_le_max h0 hs

private lemma ae_mem_Ioc_imp_Ioo :
    ∀ᵐ s : ℝ, s ∈ Set.Ioc (0 : ℝ) 1 → s ∈ Set.Ioo (0 : ℝ) 1 :=
  Ioo_ae_eq_Ioc.mono fun _ h hs ↦ h.mpr hs

/-! ### 2. Exact Integral Evaluations at `λ = 0` and `λ = -1` -/

private lemma integral_rpow_right_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, s ^ t) = (s - 1) / Real.log s := by
  have hlog_ne : Real.log s ≠ 0 := (Real.log_neg hs.1 hs.2).ne
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ s ^ x / Real.log s) (s ^ t) t := by
    intro t _
    have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (x * Real.log s))
        (Real.exp (t * Real.log s) * (1 * Real.log s)) t :=
      (((hasDerivAt_id t).mul_const (Real.log s)).exp)
    have hfun : (fun x : ℝ ↦ s ^ x / Real.log s) =
        fun x : ℝ ↦ Real.exp (x * Real.log s) / Real.log s := by
      ext x; rw [Real.rpow_def_of_pos hs.1, mul_comm]
    rw [hfun]
    refine (hd.div_const (Real.log s)).congr_deriv ?_
    rw [Real.rpow_def_of_pos hs.1, mul_comm t]
    field_simp [hlog_ne]
  have hint : IntervalIntegrable (fun t : ℝ ↦ s ^ t) volume 0 1 :=
    (continuous_const.rpow continuous_id fun _ ↦ Or.inl hs.1.ne').intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    Real.rpow_one, Real.rpow_zero]
  ring

private lemma integral_rpow_left_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1, s ^ t) = 1 / (t + 1) := by
  have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (t + 1) / (t + 1)) (Set.Icc 0 1) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith [ht.1])).div_const _
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x ^ (t + 1) / (t + 1)) (s ^ t) s := by
    intro s hs
    have hd := (Real.hasDerivAt_rpow_const (p := t + 1) (Or.inl hs.1.ne')).div_const (t + 1)
    refine hd.congr_deriv ?_
    rw [add_sub_cancel_right]
    field_simp [ht1]
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ t) volume 0 1 :=
    ((continuous_id (X := ℝ)).rpow_const fun _ ↦ Or.inr ht.1.le).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint,
    Real.one_rpow, Real.zero_rpow ht1, zero_div, sub_zero]

/-- Exact evaluation $\int_0^1 \frac{s - 1}{\log s}\,ds = \log 2$ via Tonelli's theorem on
$(0, 1)^2$ applied to $(s, t) \mapsto s^t$. -/
theorem integral_sub_div_log_eq_log_two :
    (∫ s in (0 : ℝ)..1, (s - 1) / Real.log s) = Real.log 2 := by
  let Q : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  let g : ℝ × ℝ → ℝ≥0∞ := Q.indicator fun p ↦ ENNReal.ofReal (Real.exp (p.2 * Real.log p.1))
  have hg_meas : Measurable g := by
    refine Measurable.indicator ?_ hQ
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_snd.mul (Real.measurable_log.comp measurable_fst)))
  have h_lhs_tonelli :
      (∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((s - 1) / Real.log s)) =
        ∫⁻ s in Set.Ioo (0 : ℝ) 1, ∫⁻ t in Set.Ioo (0 : ℝ) 1, g (s, t) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hint_t : IntegrableOn (fun t : ℝ ↦ s ^ t) (Set.Ioo 0 1) :=
      ((continuous_const.rpow continuous_id fun _ ↦
        Or.inl hs.1.ne').intervalIntegrable 0 1).1.mono_set Set.Ioo_subset_Ioc_self
    have hnn_t : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ s ^ t :=
      Eventually.of_forall fun t ↦ Real.rpow_nonneg hs.1.le t
    have hval : (∫ t in Set.Ioo (0 : ℝ) 1, s ^ t) = (s - 1) / Real.log s := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact integral_rpow_right_of_mem_Ioo hs
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_t hnn_t]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hp : (s, t) ∈ Q := ⟨hs, ht⟩
    simp only [g, indicator_of_mem hp, Real.rpow_def_of_pos hs.1, mul_comm]
  have h_rhs_tonelli :
      (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (t + 1))) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) 1, g (s, t) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ t) (Set.Ioo 0 1) :=
      (((continuous_id (X := ℝ)).rpow_const fun _ ↦
        Or.inr ht.1.le).intervalIntegrable 0 1).1.mono_set Set.Ioo_subset_Ioc_self
    have hnn_s : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ s ^ t :=
      ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦ Real.rpow_nonneg hs.1.le t
    have hval : (∫ s in Set.Ioo (0 : ℝ) 1, s ^ t) = 1 / (t + 1) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact integral_rpow_left_of_mem_Ioo ht
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_s hnn_s]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hp : (s, t) ∈ Q := ⟨hs, ht⟩
    simp only [g, indicator_of_mem hp, Real.rpow_def_of_pos hs.1, mul_comm]
  have hswap : (∫⁻ s in Set.Ioo (0 : ℝ) 1, ∫⁻ t in Set.Ioo (0 : ℝ) 1, g (s, t)) =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) 1, g (s, t) :=
    lintegral_lintegral_swap hg_meas.aemeasurable
  have h_int_rhs : (∫ t in (0 : ℝ)..1, 1 / (t + 1)) = Real.log 2 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.log (t + 1)) (Set.Icc 0 1) :=
      Real.continuousOn_log.comp ((continuous_id (X := ℝ)).add continuous_const).continuousOn
        fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦ by
          simp only [mem_compl_iff, mem_singleton_iff]
          linarith [ht.1]
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ Real.log (x + 1)) (1 / (t + 1)) t := by
      intro t ht
      have hne : t + 1 ≠ 0 := by linarith [ht.1]
      simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).log hne
    have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (t + 1)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_const.div ((continuous_id (X := ℝ)).add continuous_const).continuousOn
        fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦ by dsimp; linarith [ht.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
    norm_num
  have hint_lhs : IntegrableOn (fun s : ℝ ↦ (s - 1) / Real.log s) (Set.Ioo 0 1) := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ 1 ?_
    · have hcont : ContinuousOn (fun s : ℝ ↦ (s - 1) / Real.log s) (Set.Ioo 0 1) :=
        ((continuous_id.sub continuous_const).continuousOn).div
          (Real.continuousOn_log.mono fun _ (hs : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hs.1.ne')
          fun s (hs : s ∈ Set.Ioo (0 : ℝ) 1) ↦ (Real.log_neg hs.1 hs.2).ne
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hmem := pdKendallFun_mem_Ioo_of_mem_Ioo 0 hs
      rw [pdKendallFun_zero_param hs] at hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (hs.1.trans hmem.1).le]
      exact hmem.2.le
  have hint_rhs' : IntegrableOn (fun t : ℝ ↦ 1 / (t + 1)) (Set.Ioo 0 1) := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ 1 ?_
    · exact (continuousOn_const.div ((continuous_id (X := ℝ)).add continuous_const).continuousOn
        fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) ↦ by dsimp; linarith [ht.1]).aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (by linarith [ht.1]))]
      exact (div_le_one (by linarith [ht.1])).mpr (by linarith [ht.1])
  have hof_eq : ENNReal.ofReal (∫ s in (0 : ℝ)..1, (s - 1) / Real.log s) =
      ENNReal.ofReal (Real.log 2) := by
    rw [← h_int_rhs, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      ofReal_integral_eq_lintegral_ofReal hint_lhs
        (ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦
          div_nonneg_of_nonpos (by linarith [hs.2]) (Real.log_neg hs.1 hs.2).le),
      ofReal_integral_eq_lintegral_ofReal hint_rhs'
        (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦
          div_nonneg zero_le_one (by linarith [ht.1])),
      h_lhs_tonelli, hswap, ← h_rhs_tonelli]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simp
      · rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · simp
        · exact div_nonneg_of_nonpos (by linarith) (Real.log_neg hs0 hs1).le)
    (Real.log_nonneg (by norm_num))).mp hof_eq

private lemma integral_neg_pow_mul_log (n : ℕ) :
    (∫ s in (0 : ℝ)..1, -(s ^ (n + 1) * Real.log s)) = 1 / ((n : ℝ) + 2) ^ 2 := by
  let m : ℝ := (n : ℝ) + 2
  have hm_pos : 0 < m := by positivity
  let F : ℝ → ℝ := fun s ↦ if s = 0 then 0 else s ^ (n + 2) / m ^ 2 - s ^ (n + 2) * Real.log s / m
  have hF_lim0 : Tendsto (fun s : ℝ ↦ s ^ (n + 2) / m ^ 2 - s ^ (n + 2) * Real.log s / m)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ s ^ (n + 2) / m ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ s ^ (n + 2) / m ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ ↦ s ^ (n + 2) * Real.log s / m) (𝓝[>] 0) (𝓝 0) := by
      have hl : Tendsto (fun s : ℝ ↦ Real.log s * s ^ ((n + 2 : ℕ) : ℝ)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_log_mul_rpow_nhdsGT_zero (by positivity)
      have hl' : Tendsto (fun s : ℝ ↦ s ^ (n + 2) * Real.log s) (𝓝[>] 0) (𝓝 0) :=
        hl.congr fun s ↦ by rw [Real.rpow_natCast, mul_comm]
      simpa using hl'.div_const m
    simpa using h1.sub h2
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hsub : Set.Icc (0 : ℝ) 1 ⊆ insert (0 : ℝ) (Set.Ioi 0) := fun x hx ↦
        hx.1.eq_or_lt.imp_left Eq.symm
      refine ContinuousWithinAt.mono ?_ hsub
      rw [ContinuousWithinAt, nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_nhds F 0, ?_⟩
      simp only [F, ↓reduceIte]
      refine hF_lim0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simp [hx.ne']
    · have hca : ContinuousAt
          (fun x : ℝ ↦ x ^ (n + 2) / m ^ 2 - x ^ (n + 2) * Real.log x / m) s := by
        refine ((continuousAt_id.pow (n + 2)).div_const _).sub ?_
        exact ((continuousAt_id.pow (n + 2)).mul (Real.continuousAt_log hs_pos.ne')).div_const _
      refine (hca.congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hs_pos] with x (hx : 0 < x)
      simp [F, hx.ne']
  have hF_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (-(s ^ (n + 1) * Real.log s)) s := by
    intro s hs
    have hd0 : HasDerivAt (fun x : ℝ ↦ x ^ (n + 2) / m ^ 2 - x ^ (n + 2) * Real.log x / m)
        (-(s ^ (n + 1) * Real.log s)) s := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ (n + 2)) (m * s ^ (n + 1)) s := by
        simpa [m, Nat.cast_add] using hasDerivAt_pow (n + 2) s
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (n + 2) / m ^ 2) (m * s ^ (n + 1) / m ^ 2) s :=
        hp.div_const (m ^ 2)
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (n + 2) * Real.log x / m)
          ((m * s ^ (n + 1) * Real.log s + s ^ (n + 2) * s⁻¹) / m) s :=
        (hp.mul (Real.hasDerivAt_log hs.1.ne')).div_const m
      refine (h1.sub h2).congr_deriv ?_
      have hpow : s ^ (n + 2) * s⁻¹ = s ^ (n + 1) := by
        rw [pow_succ, mul_assoc, mul_inv_cancel₀ hs.1.ne', mul_one]
      rw [hpow]
      field_simp [hm_pos.ne']
      ring
    refine hd0.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs.1] with x (hx : 0 < x)
    simp [F, hx.ne']
  have hint : IntervalIntegrable (fun s : ℝ ↦ -(s ^ (n + 1) * Real.log s)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ 1 ?_
    · have hcont : ContinuousOn (fun s : ℝ ↦ -(s ^ (n + 1) * Real.log s)) (Set.Ioo 0 1) :=
        (((continuous_pow (n + 1)).continuousOn).mul
          (Real.continuousOn_log.mono fun _ (hs : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hs.1.ne')).neg
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hlog_np : Real.log s ≤ 0 := Real.log_nonpos hs.1.le hs.2.le
      have hnn : 0 ≤ -(s ^ (n + 1) * Real.log s) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs.1.le _) hlog_np)
      have hle1 : -(s ^ (n + 1) * Real.log s) ≤ 1 := by
        have h1 : s ^ (n + 1) ≤ s ^ (1 : ℕ) :=
          pow_le_pow_of_le_one hs.1.le hs.2.le (Nat.le_add_left 1 n)
        have hmem := pdKendallFun_mem_Ioo_of_mem_Ioo (-1) hs
        rw [pdKendallFun_neg_one_param hs] at hmem
        have h2 : -(s * Real.log s) ≤ 1 - s := by
          have hdiv := (div_le_one_of_neg (by linarith [hs.2] : s - 1 < 0)).mp hmem.2.le
          linarith
        have h3 : -(s ^ (n + 1) * Real.log s) ≤ -(s * Real.log s) := by
          have hmul := mul_le_mul_of_nonpos_right (by simpa using h1 : s ^ (n + 1) ≤ s) hlog_np
          linarith
        linarith [hs.1]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hint]
  simp [F, m]

/-- Exact evaluation $\int_0^1 \frac{-s \log s}{1 - s}\,ds = \frac{\pi^2}{6} - 1$ via geometric
series expansion and Basel's identity $\sum_{n=0}^\infty 1/n^2 = \pi^2/6$. -/
theorem integral_neg_mul_log_div_one_sub_eq :
    (∫ s in (0 : ℝ)..1, (-s * Real.log s) / (1 - s)) = Real.pi ^ 2 / 6 - 1 := by
  let f : ℕ → ℝ → ℝ := fun n s ↦ -(s ^ (n + 1) * Real.log s)
  have hf_meas : ∀ n : ℕ, Measurable fun s : ℝ ↦ ENNReal.ofReal (f n s) := fun n ↦
    ENNReal.measurable_ofReal.comp
      (((measurable_id.pow_const (n + 1)).mul Real.measurable_log).neg)
  have hsum_pt : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, ENNReal.ofReal (f n s)) = ENNReal.ofReal ((-s * Real.log s) / (1 - s)) := by
    intro s hs
    have hgeom : HasSum (fun n : ℕ ↦ f n s) ((-s * Real.log s) / (1 - s)) := by
      have h1 := (hasSum_geometric_of_lt_one hs.1.le hs.2).mul_left (-s * Real.log s)
      refine h1.congr_fun fun n ↦ ?_
      dsimp [f]
      rw [pow_succ']
      ring
    have hnn : ∀ n : ℕ, 0 ≤ f n s := fun n ↦
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs.1.le _)
        (Real.log_nonpos hs.1.le hs.2.le))
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hgeom.summable, hgeom.tsum_eq]
  have hlint_term : ∀ n : ℕ,
      (∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f n s)) =
        ENNReal.ofReal (1 / ((n : ℝ) + 2) ^ 2) := by
    intro n
    have hint_n : IntegrableOn (f n) (Set.Ioo 0 1) := by
      have hii : IntervalIntegrable (f n) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ 1 ?_
        · exact (((continuous_pow (n + 1)).continuousOn).mul
            (Real.continuousOn_log.mono fun _ (hs : _ ∈ Set.Ioo (0 : ℝ) 1) ↦
              hs.1.ne')).neg.aestronglyMeasurable
            measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hlog_np : Real.log s ≤ 0 := Real.log_nonpos hs.1.le hs.2.le
          have hnn : 0 ≤ f n s :=
            neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs.1.le _) hlog_np)
          have h1 : s ^ (n + 1) ≤ s ^ (1 : ℕ) :=
            pow_le_pow_of_le_one hs.1.le hs.2.le (Nat.le_add_left 1 n)
          have hmem := pdKendallFun_mem_Ioo_of_mem_Ioo (-1) hs
          rw [pdKendallFun_neg_one_param hs] at hmem
          have h2 : -(s * Real.log s) ≤ 1 - s := by
            have hdiv := (div_le_one_of_neg (by linarith [hs.2] : s - 1 < 0)).mp hmem.2.le
            linarith
          have h3 : -(s ^ (n + 1) * Real.log s) ≤ -(s * Real.log s) := by
            have hmul := mul_le_mul_of_nonpos_right (by simpa using h1 : s ^ (n + 1) ≤ s) hlog_np
            linarith
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          dsimp [f]
          linarith [hs.1]
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hii
    have hnn_n : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ f n s :=
      ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs.1.le _)
          (Real.log_nonpos hs.1.le hs.2.le))
    have hval_n : (∫ s in Set.Ioo (0 : ℝ) 1, f n s) = 1 / ((n : ℝ) + 2) ^ 2 := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact integral_neg_pow_mul_log n
    rw [← hval_n, ofReal_integral_eq_lintegral_ofReal hint_n hnn_n]
  have hzeta_shift : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have hz0 : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)
        ((Real.pi ^ 2 / 6 - 1) + ∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ 2) := by
      convert hasSum_zeta_two using 1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one]
      norm_num
    have hz := (hasSum_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 2).mpr hz0
    refine hz.congr_fun fun n ↦ ?_
    push_cast
    rfl
  have hint_lhs : IntegrableOn (fun s : ℝ ↦ (-s * Real.log s) / (1 - s)) (Set.Ioo 0 1) := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ 1 ?_
    · have hcont : ContinuousOn (fun s : ℝ ↦ (-s * Real.log s) / (1 - s)) (Set.Ioo 0 1) :=
        ((continuous_neg.continuousOn).mul
          (Real.continuousOn_log.mono fun _ (hs : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hs.1.ne')).div
          (continuous_const.sub continuous_id).continuousOn fun _ (hs : _ ∈ Set.Ioo (0 : ℝ) 1) ↦
            (sub_pos.mpr hs.2).ne'
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hmem := pdKendallFun_mem_Ioo_of_mem_Ioo (-1) hs
      rw [pdKendallFun_neg_one_param hs] at hmem
      have heq : (-s * Real.log s) / (1 - s) = s * Real.log s / (s - 1) := by
        rw [← neg_div_neg_eq, neg_sub]
        ring
      rw [heq, Real.norm_eq_abs, abs_of_nonneg (hs.1.trans hmem.1).le]
      exact hmem.2.le
  have hof_eq : ENNReal.ofReal (∫ s in (0 : ℝ)..1, (-s * Real.log s) / (1 - s)) =
      ENNReal.ofReal (Real.pi ^ 2 / 6 - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      ofReal_integral_eq_lintegral_ofReal hint_lhs
        (ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦
          div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [hs.1])
            (Real.log_nonpos hs.1.le hs.2.le)) (by linarith [hs.2])),
      ← setLIntegral_congr_fun measurableSet_Ioo hsum_pt,
      lintegral_tsum fun n ↦ (hf_meas n).aemeasurable]
    simp_rw [hlint_term]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hzeta_shift.summable,
      hzeta_shift.tsum_eq]
  have hpi_ge : 0 ≤ Real.pi ^ 2 / 6 - 1 := hzeta_shift.nonneg fun _ ↦ by positivity
  exact (ENNReal.ofReal_eq_ofReal_iff
    (intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simp
      · rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · simp
        · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith)
            (Real.log_nonpos hs0.le hs1.le)) (by linarith))
    hpi_ge).mp hof_eq

/-! ### 3. Unified Integral Representations and Population Kendall's Tau -/

/-- Integrability of the generator ratio $s \mapsto \phi_\lambda(s) / \phi_\lambda'(s)$ on
$0..1$ for every $\lambda \in \mathbb{R}$. -/
theorem intervalIntegrable_pdGen_div_pdGenDeriv (lam : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ pdGen lam s / pdGenDeriv lam s) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ 1 ?_
  · have hcont : ContinuousOn (fun s : ℝ ↦ pdGen lam s / pdGenDeriv lam s) (Set.Ioo 0 1) :=
      ContinuousOn.div
        (fun s (hs : s ∈ Set.Ioo (0 : ℝ) 1) ↦
          (hasDerivAt_pdGen lam hs.1).continuousAt.continuousWithinAt)
        (fun s (hs : s ∈ Set.Ioo (0 : ℝ) 1) ↦
          (hasDerivAt_pdGenDeriv lam hs.1).continuousAt.continuousWithinAt)
        fun s (hs : s ∈ Set.Ioo (0 : ℝ) 1) ↦ (pdGenDeriv_neg_of_mem_Ioo lam hs).ne
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hmem := pdKendallFun_mem_Ioo_of_mem_Ioo lam hs
    rw [pdKendallFun_eq_sub_div lam hs] at hmem
    have hneg : pdGen lam s / pdGenDeriv lam s < 0 := by linarith [hmem.1]
    rw [Real.norm_eq_abs, abs_of_neg hneg]
    linarith [hs.1, hmem.2]

/-- Unified Archimedean generator-ratio formula for Kendall's tau across all
$\lambda \in \mathbb{R}$:
`pdKendallsTau lam = 1 + 4 * ∫ s in (0 : ℝ)..1, pdGen lam s / pdGenDeriv lam s`. -/
theorem pdKendallsTau_eq_one_add_four_mul_integral (lam : ℝ) :
    pdKendallsTau lam = 1 + 4 * ∫ s in (0 : ℝ)..1, pdGen lam s / pdGenDeriv lam s := by
  by_cases h0 : lam = 0
  · subst h0
    rw [pdKendallsTau_zero_param]
    have hcongr : EqOn (fun s : ℝ ↦ pdGen 0 s / pdGenDeriv 0 s)
        (fun s : ℝ ↦ s - (s - 1) / Real.log s) (Set.Ioo 0 1) := by
      intro s hs
      have hlog_ne : Real.log s ≠ 0 := (Real.log_neg hs.1 hs.2).ne
      simp only [pdGen_zero_param, pdGenDeriv_zero_param]
      field_simp [hlog_ne]
      ring
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ (s - 1) / Real.log s) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ 1 ?_
      · exact (((continuous_id.sub continuous_const).continuousOn).div
          (Real.continuousOn_log.mono fun _ (hs : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hs.1.ne')
          fun s (hs : s ∈ Set.Ioo (0 : ℝ) 1) ↦ (Real.log_neg hs.1 hs.2).ne).aestronglyMeasurable
          measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hmem := pdKendallFun_mem_Ioo_of_mem_Ioo 0 hs
        rw [pdKendallFun_zero_param hs] at hmem
        rw [Real.norm_eq_abs, abs_of_nonneg (hs.1.trans hmem.1).le]
        exact hmem.2.le
    rw [intervalIntegral.integral_congr_ae
          (ae_mem_Ioc_imp_Ioo.mono fun s h_imp hs_ioc ↦
            hcongr (h_imp ((Set.uIoc_of_le (zero_le_one (α := ℝ))) ▸ hs_ioc))),
      intervalIntegral.integral_sub hint1 hint2, integral_id,
      integral_sub_div_log_eq_log_two]
    norm_num
    ring
  · by_cases h1 : lam = -1
    · subst h1
      rw [pdKendallsTau_neg_one_param]
      have hcongr : EqOn (fun s : ℝ ↦ pdGen (-1) s / pdGenDeriv (-1) s)
          (fun s : ℝ ↦ s - (-s * Real.log s) / (1 - s)) (Set.Ioo 0 1) := by
        intro s hs
        have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
        have hs1_ne : s - 1 ≠ 0 := (sub_neg.mpr hs.2).ne
        simp only [pdGen_neg_one_param, pdGenDeriv_neg_one_param]
        field_simp [hs.1.ne', h1s_ne, hs1_ne]
        ring
      have hint1 : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 1 :=
        continuous_id.intervalIntegrable 0 1
      have hint2 : IntervalIntegrable (fun s : ℝ ↦ (-s * Real.log s) / (1 - s)) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ 1 ?_
        · exact (((continuous_neg.continuousOn).mul
            (Real.continuousOn_log.mono fun _ (hs : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hs.1.ne')).div
            (continuous_const.sub continuous_id).continuousOn
            fun _ (hs : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ (sub_pos.mpr hs.2).ne').aestronglyMeasurable
            measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hmem := pdKendallFun_mem_Ioo_of_mem_Ioo (-1) hs
          rw [pdKendallFun_neg_one_param hs] at hmem
          have heq : (-s * Real.log s) / (1 - s) = s * Real.log s / (s - 1) := by
            rw [← neg_div_neg_eq, neg_sub]; ring
          rw [heq, Real.norm_eq_abs, abs_of_nonneg (hs.1.trans hmem.1).le]
          exact hmem.2.le
      rw [intervalIntegral.integral_congr_ae
            (ae_mem_Ioc_imp_Ioo.mono fun s h_imp hs_ioc ↦
              hcongr (h_imp ((Set.uIoc_of_le (zero_le_one (α := ℝ))) ▸ hs_ioc))),
        intervalIntegral.integral_sub hint1 hint2, integral_id,
        integral_neg_mul_log_div_one_sub_eq]
      norm_num
      ring
    · have h1' : lam + 1 ≠ 0 := fun h ↦ h1 (eq_neg_of_add_eq_zero_left h)
      rw [pdKendallsTau_of_ne h0 h1]
      have hcongr : EqOn (fun s : ℝ ↦ pdGen lam s / pdGenDeriv lam s)
          (fun s : ℝ ↦ (1 / (lam + 1)) * s - (lam / (lam + 1)) * ((s - 1) / (s ^ lam - 1)))
          (Set.Ioo 0 1) := by
        intro s hs
        have hpow_ne : s ^ lam - 1 ≠ 0 := by
          have hd := pdGenDeriv_neg_of_mem_Ioo lam hs
          rw [pdGenDeriv_of_ne h0 h1] at hd
          intro hsub; simp [hsub] at hd
        simp only [pdGen_of_ne h0 h1, pdGenDeriv_of_ne h0 h1]
        rw [Real.rpow_add hs.1, Real.rpow_one]
        field_simp [h0, h1', hpow_ne]
        ring
      have hint1 : IntervalIntegrable (fun s : ℝ ↦ (1 / (lam + 1)) * s) volume 0 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable
          (fun s : ℝ ↦ (lam / (lam + 1)) * ((s - 1) / (s ^ lam - 1))) volume 0 1 :=
        (intervalIntegrable_sub_div_rpow_sub h0).const_mul (lam / (lam + 1))
      rw [intervalIntegral.integral_congr_ae
            (ae_mem_Ioc_imp_Ioo.mono fun s h_imp hs_ioc ↦
              hcongr (h_imp ((Set.uIoc_of_le (zero_le_one (α := ℝ))) ▸ hs_ioc))),
        intervalIntegral.integral_sub hint1 hint2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id]
      norm_num
      ring

/-- Kendall-function expectation formula for `pdKendallsTau`:
`pdKendallsTau lam = 3 - 4 * ∫ s in (0 : ℝ)..1, pdKendallFun lam s`. -/
theorem pdKendallsTau_eq_three_sub_four_mul_integral (lam : ℝ) :
    pdKendallsTau lam = 3 - 4 * ∫ s in (0 : ℝ)..1, pdKendallFun lam s := by
  have hint_id : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have hint_div : IntervalIntegrable (fun s : ℝ ↦ pdGen lam s / pdGenDeriv lam s) volume 0 1 :=
    intervalIntegrable_pdGen_div_pdGenDeriv lam
  have hcongr : EqOn (pdKendallFun lam) (fun s : ℝ ↦ s - pdGen lam s / pdGenDeriv lam s)
      (Set.Ioo 0 1) := fun _ hs ↦ pdKendallFun_eq_sub_div lam hs
  rw [intervalIntegral.integral_congr_ae
        (ae_mem_Ioc_imp_Ioo.mono fun s h_imp hs_ioc ↦
          hcongr (h_imp ((Set.uIoc_of_le (zero_le_one (α := ℝ))) ▸ hs_ioc))),
    intervalIntegral.integral_sub hint_id hint_div, integral_id,
    pdKendallsTau_eq_one_add_four_mul_integral]
  norm_num
  ring

/-- **Population Kendall's tau of `pdCopula lam`**: for every $\lambda \in \mathbb{R}$,
`ProbabilityTheory.kendallTau (pdCopula lam).measure = pdKendallsTau lam`. -/
theorem kendallTau_pdCopula_measure (lam : ℝ) :
    ProbabilityTheory.kendallTau (pdCopula lam).measure = pdKendallsTau lam := by
  let π : Measure (ℝ × ℝ) := (pdCopula lam).measure
  let Z : ℝ × ℝ → ℝ := fun p ↦ (pdCopula lam).cdf p.1 p.2
  have hZ_cont : Continuous Z := (pdCopula lam).continuous_uncurry_cdf
  have hZ_nn_pt : ∀ p : ℝ × ℝ, 0 ≤ Z p := fun p ↦ by
    dsimp [Z]; rw [Copula.cdf_def]; exact (pdCopula lam).nonneg _ _
  have hZ_le1_pt : ∀ p : ℝ × ℝ, Z p ≤ 1 := fun p ↦ by
    dsimp [Z]; rw [Copula.cdf_def]; exact (pdCopula lam).le_one _ _
  have hZ_int : Integrable Z π :=
    Integrable.of_bound hZ_cont.aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn_pt p)]
        exact hZ_le1_pt p)
  have hZ_nn : 0 ≤ᵐ[π] Z := Eventually.of_forall hZ_nn_pt
  have hZ_lint : (∫⁻ t in Set.Ioi (0 : ℝ), π {p | t < Z p}) =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - pdKendallFun lam t) := by
    have hsplit : (∫⁻ t in Set.Ioi (0 : ℝ), π {p | t < Z p}) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, π {p | t < Z p} := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1
      · simp [ht_ioo, ht_ioo.1]
      · by_cases ht_ioi : t ∈ Set.Ioi (0 : ℝ)
        · have ht1 : 1 ≤ t := by
            by_contra hlt; push Not at hlt; exact ht_ioo ⟨ht_ioi, hlt⟩
          have hemp : {p : ℝ × ℝ | t < Z p} = ∅ :=
            Set.eq_empty_of_forall_notMem fun p hp ↦
              not_lt_of_ge ((hZ_le1_pt p).trans ht1) hp
          simp [ht_ioo, ht_ioi, hemp]
        · simp [ht_ioo, ht_ioi]
    rw [hsplit]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hmeas_le : MeasurableSet {p : ℝ × ℝ | Z p ≤ t} :=
      measurableSet_le hZ_cont.measurable measurable_const
    have hcompl : {p : ℝ × ℝ | t < Z p} = {p : ℝ × ℝ | Z p ≤ t}ᶜ := by
      ext p; simp
    rw [hcompl, prob_compl_eq_one_sub hmeas_le, ← ofReal_measureReal, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ measureReal_nonneg,
      measureReal_cdf_le_eq_pdKendallFun lam ⟨ht.1.le, ht.2.le⟩]
  have hint_K : IntervalIntegrable (pdKendallFun lam) volume 0 1 :=
    (isUnitCdf_pdKendallFun lam).monotone.intervalIntegrable
  have hint_one : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hint_sub : IntegrableOn (fun t : ℝ ↦ 1 - pdKendallFun lam t) (Set.Ioo 0 1) :=
    (hint_one.sub hint_K).1.mono_set Set.Ioo_subset_Ioc_self
  have hnn_sub : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ 1 - pdKendallFun lam t :=
    ae_restrict_mem measurableSet_Ioo |>.mono fun t _ ↦
      sub_nonneg.mpr (pdKendallFun_mem_Icc lam t).2
  have hZ_eq : (∫ p, Z p ∂π) = 1 - ∫ t in (0 : ℝ)..1, pdKendallFun lam t := by
    have hof : ENNReal.ofReal (∫ p, Z p ∂π) =
        ENNReal.ofReal (1 - ∫ t in (0 : ℝ)..1, pdKendallFun lam t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hZ_int hZ_nn,
        lintegral_eq_lintegral_meas_lt π hZ_nn hZ_cont.aemeasurable, hZ_lint,
        ← ofReal_integral_eq_lintegral_ofReal hint_sub hnn_sub,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub hint_one hint_K,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hZ_nn_pt)
      (by
        have hle : (∫ t in (0 : ℝ)..1, pdKendallFun lam t) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one hint_K hint_one
            fun t _ ↦ (pdKendallFun_mem_Icc lam t).2
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hle
        linarith)).mp hof
  rw [kendallTau_eq_four_mul_integral_jointCdf_sub_one π]
  have hcongrZ : (fun p : ℝ × ℝ ↦ jointCdf π p.1 p.2) = Z := funext fun p ↦
    (pdCopula lam).jointCdf_measure p.1 p.2
  rw [hcongrZ, hZ_eq, pdKendallsTau_eq_three_sub_four_mul_integral]
  ring

/-! ### 4. Strict Decrease, Continuity, Limits, and Unique Inversion (Proposition 3.3) -/

private lemma pdGenSecondDeriv_eq_rpow (lam s : ℝ) :
    pdGenSecondDeriv lam s = s ^ (lam - 1) := by
  by_cases h0 : lam = 0
  · subst h0
    rw [pdGenSecondDeriv_zero_param, zero_sub, Real.rpow_neg_one]
  · by_cases h1 : lam = -1
    · subst h1
      rw [pdGenSecondDeriv_neg_one_param, show (-1 : ℝ) - 1 = (-2 : ℤ) by norm_num,
        Real.rpow_intCast, zpow_neg, inv_pow]
      norm_num
    · exact pdGenSecondDeriv_of_ne h0 h1 s

private lemma pdGenSecondDeriv_div_eq_rpow (lam₁ lam₂ : ℝ) {s : ℝ} (hs : 0 < s) :
    pdGenSecondDeriv lam₂ s / pdGenSecondDeriv lam₁ s = s ^ (lam₂ - lam₁) := by
  rw [pdGenSecondDeriv_eq_rpow lam₂ s, pdGenSecondDeriv_eq_rpow lam₁ s, ← Real.rpow_sub hs]
  ring_nf

private lemma strictMonoOn_pdGenDeriv_div {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂) :
    StrictMonoOn (fun x ↦ pdGenDeriv lam₂ x / pdGenDeriv lam₁ x) (Set.Ioo 0 1) := by
  refine (monotoneOn_pdGenDeriv_div hlam).strictMonoOn_of_injOn fun x hx y hy heq ↦ ?_
  by_contra hne
  wlog hxy : x < y generalizing x y
  · exact this y hy x hx heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hxy) (Ne.symm hne))
  have hcont : ContinuousOn (fun z ↦ pdGenDeriv lam₂ z / pdGenDeriv lam₁ z) (Set.Icc x y) := by
    refine ContinuousOn.div
      (fun z (hz : z ∈ Set.Icc x y) ↦ (hasDerivAt_pdGenDeriv lam₂
        (hx.1.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z (hz : z ∈ Set.Icc x y) ↦ (hasDerivAt_pdGenDeriv lam₁
        (hx.1.trans_le hz.1)).continuousAt.continuousWithinAt) ?_
    intro z hz
    exact (pdGenDeriv_neg_of_mem_Ioo lam₁ ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩).ne
  have hhas : ∀ z ∈ Set.Ioo x y,
      HasDerivAt (fun w ↦ pdGenDeriv lam₂ w / pdGenDeriv lam₁ w)
        ((pdGenSecondDeriv lam₂ z * pdGenDeriv lam₁ z -
          pdGenDeriv lam₂ z * pdGenSecondDeriv lam₁ z) / pdGenDeriv lam₁ z ^ 2) z :=
    fun z hz ↦ (hasDerivAt_pdGenDeriv lam₂ (hx.1.trans hz.1)).div
      (hasDerivAt_pdGenDeriv lam₁ (hx.1.trans hz.1))
      (pdGenDeriv_neg_of_mem_Ioo lam₁ ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩).ne
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope
    (fun z ↦ pdGenDeriv lam₂ z / pdGenDeriv lam₁ z) _ hxy hcont hhas
  dsimp only at heq
  rw [heq, sub_self, zero_div] at hξ_eq
  have hξ_mem : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans hξ.1, hξ.2.trans hy.2⟩
  have hden_pos : 0 < pdGenDeriv lam₁ ξ ^ 2 :=
    sq_pos_of_ne_zero (pdGenDeriv_neg_of_mem_Ioo lam₁ hξ_mem).ne
  have hnum_zero : pdGenSecondDeriv lam₂ ξ * pdGenDeriv lam₁ ξ -
      pdGenDeriv lam₂ ξ * pdGenSecondDeriv lam₁ ξ = 0 :=
    (div_eq_zero_iff.mp hξ_eq).resolve_right hden_pos.ne'
  obtain ⟨η, hη, hη_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (pdGenDeriv lam₂) (pdGenSecondDeriv lam₂) hxy
    (fun z hz ↦ (hasDerivAt_pdGenDeriv lam₂
      (hx.1.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz ↦ hasDerivAt_pdGenDeriv lam₂ (hx.1.trans hz.1))
    (pdGenDeriv lam₁) (pdGenSecondDeriv lam₁)
    (fun z hz ↦ (hasDerivAt_pdGenDeriv lam₁
      (hx.1.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz ↦ hasDerivAt_pdGenDeriv lam₁ (hx.1.trans hz.1))
  have hη_mem : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans hη.1, hη.2.trans hy.2⟩
  have hd1_y : pdGenDeriv lam₁ y ≠ 0 := (pdGenDeriv_neg_of_mem_Ioo lam₁ hy).ne
  have hd1_x : pdGenDeriv lam₁ x ≠ 0 := (pdGenDeriv_neg_of_mem_Ioo lam₁ hx).ne
  have hd1_sub : pdGenDeriv lam₁ y - pdGenDeriv lam₁ x ≠ 0 :=
    sub_ne_zero.mpr (strictMonoOn_pdGenDeriv_Ioi lam₁ hx.1 hy.1 hxy).ne'
  have h2_y : pdGenDeriv lam₂ y = (pdGenDeriv lam₂ x / pdGenDeriv lam₁ x) * pdGenDeriv lam₁ y :=
    (div_eq_iff hd1_y).mp heq.symm
  have hη_mul : (pdGenDeriv lam₁ y - pdGenDeriv lam₁ x) * pdGenSecondDeriv lam₂ η =
      (pdGenDeriv lam₁ y - pdGenDeriv lam₁ x) *
        ((pdGenDeriv lam₂ x / pdGenDeriv lam₁ x) * pdGenSecondDeriv lam₁ η) := by
    rw [hη_eq, h2_y]
    field_simp [hd1_x]
  have hη_ratio : pdGenSecondDeriv lam₂ η =
      (pdGenDeriv lam₂ x / pdGenDeriv lam₁ x) * pdGenSecondDeriv lam₁ η :=
    mul_left_cancel₀ hd1_sub hη_mul
  have h1 : pdGenSecondDeriv lam₂ η / pdGenSecondDeriv lam₁ η = η ^ (lam₂ - lam₁) :=
    pdGenSecondDeriv_div_eq_rpow lam₁ lam₂ hη_mem.1
  by_cases hξη : ξ = η
  · subst hξη
    obtain ⟨ξ', hξ', hξ'_eq⟩ := exists_hasDerivAt_eq_slope
      (fun z ↦ pdGenDeriv lam₂ z / pdGenDeriv lam₁ z) _ hξ.1
      (hcont.mono (Set.Icc_subset_Icc_right hξ.2.le))
      (fun z hz ↦ hhas z ⟨hz.1, hz.2.trans hξ.2⟩)
    have hval_ξ : pdGenDeriv lam₂ ξ / pdGenDeriv lam₁ ξ =
        pdGenDeriv lam₂ x / pdGenDeriv lam₁ x := by
      have hge := monotoneOn_pdGenDeriv_div hlam hx hξ_mem hξ.1.le
      have hle := monotoneOn_pdGenDeriv_div hlam hξ_mem hy hξ.2.le
      linarith
    rw [hval_ξ, sub_self, zero_div] at hξ'_eq
    have hξ'_mem : ξ' ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans hξ'.1, (hξ'.2.trans hξ.2).trans hy.2⟩
    have hden'_pos : 0 < pdGenDeriv lam₁ ξ' ^ 2 :=
      sq_pos_of_ne_zero (pdGenDeriv_neg_of_mem_Ioo lam₁ hξ'_mem).ne
    have hnum'_zero : pdGenSecondDeriv lam₂ ξ' * pdGenDeriv lam₁ ξ' -
        pdGenDeriv lam₂ ξ' * pdGenSecondDeriv lam₁ ξ' = 0 :=
      (div_eq_zero_iff.mp hξ'_eq).resolve_right hden'_pos.ne'
    have hrat_ξ : pdGenSecondDeriv lam₂ ξ / pdGenSecondDeriv lam₁ ξ =
        pdGenDeriv lam₂ ξ / pdGenDeriv lam₁ ξ := by
      rw [div_eq_div_iff (pdGenSecondDeriv_pos lam₁ hξ_mem.1).ne'
        (pdGenDeriv_neg_of_mem_Ioo lam₁ hξ_mem).ne]
      linarith
    have hrat_ξ' : pdGenSecondDeriv lam₂ ξ' / pdGenSecondDeriv lam₁ ξ' =
        pdGenDeriv lam₂ ξ' / pdGenDeriv lam₁ ξ' := by
      rw [div_eq_div_iff (pdGenSecondDeriv_pos lam₁ hξ'_mem.1).ne'
        (pdGenDeriv_neg_of_mem_Ioo lam₁ hξ'_mem).ne]
      linarith
    have hval_ξ' : pdGenDeriv lam₂ ξ' / pdGenDeriv lam₁ ξ' =
        pdGenDeriv lam₂ x / pdGenDeriv lam₁ x := by
      have hge := monotoneOn_pdGenDeriv_div hlam hx hξ'_mem hξ'.1.le
      have hle := monotoneOn_pdGenDeriv_div hlam hξ'_mem hy (hξ'.2.trans hξ.2).le
      linarith
    have h2 : pdGenSecondDeriv lam₂ ξ' / pdGenSecondDeriv lam₁ ξ' = ξ' ^ (lam₂ - lam₁) :=
      pdGenSecondDeriv_div_eq_rpow lam₁ lam₂ hξ'_mem.1
    have hpow_eq : ξ' ^ (lam₂ - lam₁) = ξ ^ (lam₂ - lam₁) := by
      rw [← h2, ← h1, hrat_ξ', hrat_ξ, hval_ξ', hval_ξ]
    have hpow_lt : ξ' ^ (lam₂ - lam₁) < ξ ^ (lam₂ - lam₁) :=
      Real.rpow_lt_rpow hξ'_mem.1.le hξ'.2 (sub_pos.mpr hlam)
    linarith
  · have hrat_ξ : pdGenSecondDeriv lam₂ ξ / pdGenSecondDeriv lam₁ ξ =
        pdGenDeriv lam₂ ξ / pdGenDeriv lam₁ ξ := by
      rw [div_eq_div_iff (pdGenSecondDeriv_pos lam₁ hξ_mem.1).ne'
        (pdGenDeriv_neg_of_mem_Ioo lam₁ hξ_mem).ne]
      linarith
    have hval_ξ : pdGenDeriv lam₂ ξ / pdGenDeriv lam₁ ξ =
        pdGenDeriv lam₂ x / pdGenDeriv lam₁ x := by
      have hge := monotoneOn_pdGenDeriv_div hlam hx hξ_mem hξ.1.le
      have hle := monotoneOn_pdGenDeriv_div hlam hξ_mem hy hξ.2.le
      linarith
    have h2 : pdGenSecondDeriv lam₂ ξ / pdGenSecondDeriv lam₁ ξ = ξ ^ (lam₂ - lam₁) :=
      pdGenSecondDeriv_div_eq_rpow lam₁ lam₂ hξ_mem.1
    have hrat_η : pdGenSecondDeriv lam₂ η / pdGenSecondDeriv lam₁ η =
        pdGenDeriv lam₂ x / pdGenDeriv lam₁ x := by
      rw [div_eq_iff (pdGenSecondDeriv_pos lam₁ hη_mem.1).ne']
      exact hη_ratio
    have hpow_eq : ξ ^ (lam₂ - lam₁) = η ^ (lam₂ - lam₁) := by
      rw [← h2, ← h1, hrat_ξ, hval_ξ, hrat_η]
    rcases lt_or_gt_of_ne hξη with hlt | hgt
    · exact (Real.rpow_lt_rpow hξ_mem.1.le hlt (sub_pos.mpr hlam)).ne hpow_eq
    · exact (Real.rpow_lt_rpow hη_mem.1.le hgt (sub_pos.mpr hlam)).ne hpow_eq.symm

private lemma pdGen_div_pdGenDeriv_lt_of_lt {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    pdGen lam₂ s / pdGenDeriv lam₂ s < pdGen lam₁ s / pdGenDeriv lam₁ s := by
  let r : ℝ := pdGenDeriv lam₂ s / pdGenDeriv lam₁ s
  have hr_pos : 0 < r :=
    div_pos_of_neg_of_neg (pdGenDeriv_neg_of_mem_Ioo lam₂ hs) (pdGenDeriv_neg_of_mem_Ioo lam₁ hs)
  have hcont_diff : ContinuousOn (fun x : ℝ ↦ r * pdGenDeriv lam₁ x - pdGenDeriv lam₂ x)
      (Set.Icc s 1) :=
    (continuousOn_const.mul fun x (hx : x ∈ Set.Icc s 1) ↦
      (hasDerivAt_pdGenDeriv lam₁ (hs.1.trans_le hx.1)).continuousAt.continuousWithinAt).sub
      (fun x (hx : x ∈ Set.Icc s 1) ↦
        (hasDerivAt_pdGenDeriv lam₂ (hs.1.trans_le hx.1)).continuousAt.continuousWithinAt)
  have hpos_diff : ∀ x ∈ Set.Ioo s 1, 0 < r * pdGenDeriv lam₁ x - pdGenDeriv lam₂ x := by
    intro x hx
    have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1.trans hx.1, hx.2⟩
    have hlt := strictMonoOn_pdGenDeriv_div hlam hs hx_mem hx.1
    dsimp only at hlt
    have hd1_neg : pdGenDeriv lam₁ x < 0 := pdGenDeriv_neg_of_mem_Ioo lam₁ hx_mem
    have hmul : pdGenDeriv lam₂ x < r * pdGenDeriv lam₁ x :=
      (lt_div_iff_of_neg hd1_neg).mp hlt
    linarith
  have hnonneg_ioc : ∀ x ∈ Set.Ioc s 1, 0 ≤ r * pdGenDeriv lam₁ x - pdGenDeriv lam₂ x := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · have hcl : (1 : ℝ) ∈ closure (Set.Ioo s 1) :=
        closure_Ioo hs.2.ne ▸ Set.right_mem_Icc.mpr hs.2.le
      have : NeBot (𝓝[Set.Ioo s 1] (1 : ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
      have htend : Tendsto (fun x : ℝ ↦ r * pdGenDeriv lam₁ x - pdGenDeriv lam₂ x)
          (𝓝[Set.Ioo s 1] 1) (𝓝 (r * pdGenDeriv lam₁ 1 - pdGenDeriv lam₂ 1)) :=
        (hcont_diff 1 (Set.right_mem_Icc.mpr hs.2.le)).mono_left
          (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)
      exact ge_of_tendsto htend
        (eventually_nhdsWithin_of_forall fun y hy ↦ (hpos_diff y hy).le)
    · exact (hpos_diff x ⟨hx.1, hx1⟩).le
  have h_int_pos : 0 < ∫ x in s..1, (r * pdGenDeriv lam₁ x - pdGenDeriv lam₂ x) :=
    intervalIntegral.integral_pos hs.2 hcont_diff hnonneg_ioc
      ⟨(s + 1) / 2, ⟨by linarith [hs.2], by linarith [hs.2]⟩,
        hpos_diff ((s + 1) / 2) ⟨by linarith [hs.2], by linarith [hs.2]⟩⟩
  have hftc1 : (∫ x in s..1, pdGenDeriv lam₁ x) = -pdGen lam₁ s := by
    have hc : ContinuousOn (pdGen lam₁) (Set.Icc s 1) :=
      fun x (hx : x ∈ Set.Icc s 1) ↦
        (hasDerivAt_pdGen lam₁ (hs.1.trans_le hx.1)).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Set.Ioo s 1, HasDerivAt (pdGen lam₁) (pdGenDeriv lam₁ x) x :=
      fun x hx ↦ hasDerivAt_pdGen lam₁ (hs.1.trans hx.1)
    have hi : IntervalIntegrable (pdGenDeriv lam₁) volume s 1 := hc_deriv_int lam₁ hs
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2.le hc hd hi, pdGen_one, zero_sub]
  have hftc2 : (∫ x in s..1, pdGenDeriv lam₂ x) = -pdGen lam₂ s := by
    have hc : ContinuousOn (pdGen lam₂) (Set.Icc s 1) :=
      fun x (hx : x ∈ Set.Icc s 1) ↦
        (hasDerivAt_pdGen lam₂ (hs.1.trans_le hx.1)).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Set.Ioo s 1, HasDerivAt (pdGen lam₂) (pdGenDeriv lam₂ x) x :=
      fun x hx ↦ hasDerivAt_pdGen lam₂ (hs.1.trans hx.1)
    have hi : IntervalIntegrable (pdGenDeriv lam₂) volume s 1 := hc_deriv_int lam₂ hs
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2.le hc hd hi, pdGen_one, zero_sub]
  rw [intervalIntegral.integral_sub ((hc_deriv_int lam₁ hs).const_mul r) (hc_deriv_int lam₂ hs),
    intervalIntegral.integral_const_mul, hftc1, hftc2] at h_int_pos
  have hd2_neg : pdGenDeriv lam₂ s < 0 := pdGenDeriv_neg_of_mem_Ioo lam₂ hs
  have hmul_ineq : r * pdGen lam₁ s < pdGen lam₂ s := by linarith
  have hmul_eq : r * pdGen lam₁ s =
      (pdGen lam₁ s / pdGenDeriv lam₁ s) * pdGenDeriv lam₂ s := by
    dsimp [r]
    field_simp [(pdGenDeriv_neg_of_mem_Ioo lam₁ hs).ne, hd2_neg.ne]
  rw [hmul_eq] at hmul_ineq
  exact (div_lt_iff_of_neg hd2_neg).mpr hmul_ineq
where
  hc_deriv_int (lam : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
      IntervalIntegrable (pdGenDeriv lam) volume s 1 :=
    ContinuousOn.intervalIntegrable_of_Icc hs.2.le
      fun x (hx : x ∈ Set.Icc s 1) ↦
        (hasDerivAt_pdGenDeriv lam (hs.1.trans_le hx.1)).continuousAt.continuousWithinAt

/-- **Strict decrease of Kendall's tau (`StrictAnti pdKendallsTau`)**: for all
$\lambda_1 < \lambda_2$, $\tau(\lambda_2) < \tau(\lambda_1)$. -/
theorem strictAnti_pdKendallsTau : StrictAnti pdKendallsTau := by
  intro lam₁ lam₂ hlam
  rw [pdKendallsTau_eq_one_add_four_mul_integral lam₁,
    pdKendallsTau_eq_one_add_four_mul_integral lam₂]
  let g : ℝ → ℝ := fun s ↦ pdGen lam₁ s / pdGenDeriv lam₁ s - pdGen lam₂ s / pdGenDeriv lam₂ s
  have hint_g : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_pdGen_div_pdGenDeriv lam₁).sub
      (intervalIntegrable_pdGen_div_pdGenDeriv lam₂)
  have hg_cont : ContinuousOn g (Set.Ioo 0 1) :=
    (ContinuousOn.div
      (fun s (hs : s ∈ Set.Ioo (0 : ℝ) 1) ↦
        (hasDerivAt_pdGen lam₁ hs.1).continuousAt.continuousWithinAt)
      (fun s (hs : s ∈ Set.Ioo (0 : ℝ) 1) ↦
        (hasDerivAt_pdGenDeriv lam₁ hs.1).continuousAt.continuousWithinAt)
      fun s (hs : s ∈ Set.Ioo (0 : ℝ) 1) ↦ (pdGenDeriv_neg_of_mem_Ioo lam₁ hs).ne).sub
      (ContinuousOn.div
        (fun s (hs : s ∈ Set.Ioo (0 : ℝ) 1) ↦
          (hasDerivAt_pdGen lam₂ hs.1).continuousAt.continuousWithinAt)
        (fun s (hs : s ∈ Set.Ioo (0 : ℝ) 1) ↦
          (hasDerivAt_pdGenDeriv lam₂ hs.1).continuousAt.continuousWithinAt)
        fun s (hs : s ∈ Set.Ioo (0 : ℝ) 1) ↦ (pdGenDeriv_neg_of_mem_Ioo lam₂ hs).ne)
  have hg_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < g s := fun s hs ↦
    sub_pos.mpr (pdGen_div_pdGenDeriv_lt_of_lt hlam hs)
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..(1 / 4), g s := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      (hg_pos s ⟨hs.1, hs.2.trans_lt (by norm_num)⟩).le
  have h2 : 0 < ∫ s in (1 / 4 : ℝ)..(3 / 4), g s := by
    have hsub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ Set.Ioo 0 1 := fun s hs ↦
      ⟨lt_of_lt_of_le (by norm_num) hs.1, lt_of_le_of_lt hs.2 (by norm_num)⟩
    refine intervalIntegral.integral_pos (by norm_num) (hg_cont.mono hsub)
      (fun s hs ↦ (hg_pos s (hsub ⟨hs.1.le, hs.2⟩)).le)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hg_pos (1 / 2) ⟨by norm_num, by norm_num⟩⟩
  have h3 : 0 ≤ ∫ s in (3 / 4 : ℝ)..1, g s := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · simp [g, pdGenDeriv_one]
    · exact (hg_pos s ⟨lt_trans (by norm_num) hs.1, hs1⟩).le
  have hsplit1 : (∫ s in (0 : ℝ)..(3 / 4), g s) =
      (∫ s in (0 : ℝ)..(1 / 4), g s) + ∫ s in (1 / 4 : ℝ)..(3 / 4), g s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_g.mono_set (Set.uIcc_subset_uIcc_left (by norm_num)))
      (hint_g.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))).symm
  have hsplit2 : (∫ s in (0 : ℝ)..1, g s) =
      (∫ s in (0 : ℝ)..(3 / 4), g s) + ∫ s in (3 / 4 : ℝ)..1, g s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_g.mono_set (Set.uIcc_subset_uIcc_left (by norm_num)))
      (hint_g.mono_set (Set.uIcc_subset_uIcc_right (by norm_num)))).symm
  have hsub_eq : (∫ s in (0 : ℝ)..1, g s) =
      (∫ s in (0 : ℝ)..1, pdGen lam₁ s / pdGenDeriv lam₁ s) -
        ∫ s in (0 : ℝ)..1, pdGen lam₂ s / pdGenDeriv lam₂ s :=
    intervalIntegral.integral_sub
      (intervalIntegrable_pdGen_div_pdGenDeriv lam₁)
      (intervalIntegrable_pdGen_div_pdGenDeriv lam₂)
  linarith

/-- Antitonicity of `pdKendallsTau` on $\mathbb{R}$. -/
theorem antitone_pdKendallsTau : Antitone pdKendallsTau :=
  strictAnti_pdKendallsTau.antitone

private lemma tendsto_rpow_sub_one_div_nhds_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun h : ℝ ↦ (s ^ h - 1) / h) (𝓝[≠] 0) (𝓝 (Real.log s)) := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (x * Real.log s)) (Real.log s) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (Real.log s)).exp)
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  rw [slope_def_field, Real.rpow_def_of_pos hs, mul_comm h (Real.log s)]
  simp

private lemma continuous_pdGenDeriv_param {s : ℝ} (hs : 0 < s) :
    Continuous fun lam : ℝ ↦ pdGenDeriv lam s := by
  rw [continuous_iff_continuousAt]
  intro lam₀
  by_cases h0 : lam₀ = 0
  · subst h0
    rw [ContinuousAt, pdGenDeriv_zero_param, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_rpow_sub_one_div_nhds_zero hs) ε hε
    refine Metric.eventually_nhds_iff.mpr
      ⟨min (1 / 2) δ, lt_min (by norm_num) hδ_pos, fun lam hlam ↦ ?_⟩
    by_cases hlam0 : lam = 0
    · subst hlam0; simp [pdGenDeriv_zero_param, hε]
    · have hlam1 : lam ≠ -1 := by
        rw [Real.dist_eq, sub_zero] at hlam
        have hlt : |lam| < 1 / 2 := hlam.trans_le (min_le_left _ _)
        linarith [(abs_lt.mp hlt).1]
      rw [pdGenDeriv_of_ne hlam0 hlam1]
      apply hδ hlam0
      rw [Real.dist_eq, sub_zero] at hlam ⊢
      exact hlam.trans_le (min_le_right _ _)
  · by_cases h1 : lam₀ = -1
    · subst h1
      have hc : ContinuousAt (fun lam : ℝ ↦ (s ^ lam - 1) / lam) (-1) :=
        ((continuousAt_const.rpow continuousAt_id (Or.inl hs.ne')).sub continuousAt_const).div
          continuousAt_id (by norm_num)
      have hev : (fun lam : ℝ ↦ pdGenDeriv lam s) =ᶠ[𝓝 (-1)]
          fun lam : ℝ ↦ (s ^ lam - 1) / lam := by
        filter_upwards [isOpen_ne.mem_nhds (by norm_num : (-1 : ℝ) ≠ 0)] with lam hlam0
        by_cases hlam1 : lam = -1
        · subst hlam1
          rw [pdGenDeriv_neg_one_param, Real.rpow_neg_one]
          field_simp [hs.ne']
          ring
        · rw [pdGenDeriv_of_ne hlam0 hlam1]
      exact hc.congr_of_eventuallyEq hev
    · have hc : ContinuousAt (fun lam : ℝ ↦ (s ^ lam - 1) / lam) lam₀ :=
        ((continuousAt_const.rpow continuousAt_id (Or.inl hs.ne')).sub continuousAt_const).div
          continuousAt_id h0
      have hev : (fun lam : ℝ ↦ pdGenDeriv lam s) =ᶠ[𝓝 lam₀]
          fun lam : ℝ ↦ (s ^ lam - 1) / lam := by
        filter_upwards [(isOpen_ne.inter isOpen_ne).mem_nhds ⟨h0, h1⟩] with lam ⟨hlam0, hlam1⟩
        rw [pdGenDeriv_of_ne hlam0 hlam1]
      exact hc.congr_of_eventuallyEq hev

private lemma continuous_pdGen_param {s : ℝ} (hs : 0 < s) :
    Continuous fun lam : ℝ ↦ pdGen lam s := by
  rw [continuous_iff_continuousAt]
  intro lam₀
  by_cases h1 : lam₀ = -1
  · subst h1
    have hlim : Tendsto (fun lam : ℝ ↦ (1 / lam) * ((s ^ (lam + 1) - 1) / (lam + 1) + (1 - s)))
        (𝓝[≠] (-1)) (𝓝 (pdGen (-1) s)) := by
      have h_inv : Tendsto (fun lam : ℝ ↦ 1 / lam) (𝓝[≠] (-1)) (𝓝 (-1)) := by
        have hc : ContinuousAt (fun lam : ℝ ↦ 1 / lam) (-1) :=
          continuousAt_const.div continuousAt_id (by norm_num)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have h_shift : Tendsto (fun lam : ℝ ↦ lam + 1) (𝓝[≠] (-1)) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun lam : ℝ ↦ lam + 1) := by fun_prop
          simpa using (hc.tendsto (-1)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with lam (hlam : lam ≠ -1)
          exact fun h ↦ hlam (by simp only [mem_singleton_iff] at h; linarith)
      have h_slope := (tendsto_rpow_sub_one_div_nhds_zero hs).comp h_shift
      have h_prod := h_inv.mul (h_slope.add (tendsto_const_nhds (x := 1 - s)))
      convert h_prod using 1
      · ext lam; dsimp [Function.comp_def]
      · rw [pdGen_neg_one_param s]
        congr 1
        ring
    have hlim' : Tendsto (fun lam : ℝ ↦ pdGen lam s) (𝓝[≠] (-1)) (𝓝 (pdGen (-1) s)) := by
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-1 : ℝ) ≠ 0))] with lam hlam1 hlam0
      simp only [mem_compl_iff, mem_singleton_iff] at hlam1
      have h1' : lam + 1 ≠ 0 := fun h ↦ hlam1 (by linarith)
      rw [pdGen_of_ne hlam0 hlam1]
      field_simp [hlam0, h1']
      ring
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim' ε hε
    refine ⟨δ, hδ_pos, fun {lam} hlam ↦ ?_⟩
    by_cases hlam1 : lam = -1
    · subst hlam1; simpa using hε
    · exact hδ hlam1 hlam
  · have h1₀ : lam₀ + 1 ≠ 0 := fun h ↦ h1 (by linarith)
    have hc : ContinuousAt (fun lam : ℝ ↦ (s * pdGenDeriv lam s + (1 - s)) / (lam + 1)) lam₀ :=
      ((continuousAt_const.mul (continuous_pdGenDeriv_param hs).continuousAt).add
        continuousAt_const).div (continuousAt_id.add continuousAt_const) h1₀
    have hev : (fun lam : ℝ ↦ pdGen lam s) =ᶠ[𝓝 lam₀]
        fun lam : ℝ ↦ (s * pdGenDeriv lam s + (1 - s)) / (lam + 1) := by
      filter_upwards [isOpen_ne.mem_nhds h1] with lam hlam1
      have h1' : lam + 1 ≠ 0 := fun h ↦ hlam1 (by linarith)
      by_cases hlam0 : lam = 0
      · subst hlam0; rw [pdGen_zero_param, pdGenDeriv_zero_param]; ring
      · rw [pdGen_of_ne hlam0 hlam1, pdGenDeriv_of_ne hlam0 hlam1, Real.rpow_add hs, Real.rpow_one]
        field_simp [hlam0, h1']
    exact hc.congr_of_eventuallyEq hev

/-- Continuity of `pdKendallsTau` on $\mathbb{R}$, proved via dominated convergence on
$(0, 1)$. -/
theorem continuous_pdKendallsTau : Continuous pdKendallsTau := by
  have heq : pdKendallsTau =
      fun lam : ℝ ↦ 1 + 4 * ∫ s in (0 : ℝ)..1, pdGen lam s / pdGenDeriv lam s :=
    funext pdKendallsTau_eq_one_add_four_mul_integral
  rw [heq]
  refine continuous_const.add (continuous_const.mul ?_)
  have hae_ne1 : ∀ᵐ s : ℝ, s ≠ 1 := ae_iff.mpr (by simp [measure_singleton])
  refine intervalIntegral.continuous_of_dominated_interval
    (bound := fun _ ↦ (1 : ℝ))
    (fun lam ↦ by
      rw [Set.uIoc_of_le zero_le_one]
      exact (intervalIntegrable_pdGen_div_pdGenDeriv lam).1.aestronglyMeasurable)
    (fun lam ↦ ?_)
    intervalIntegrable_const
    ?_
  · filter_upwards [hae_ne1] with s hs1 hs_mem
    rw [Set.uIoc_of_le zero_le_one] at hs_mem
    have hs_ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs1⟩
    have hmem := pdKendallFun_mem_Ioo_of_mem_Ioo lam hs_ioo
    rw [pdKendallFun_eq_sub_div lam hs_ioo] at hmem
    have hneg : pdGen lam s / pdGenDeriv lam s < 0 := by linarith [hmem.1]
    rw [Real.norm_eq_abs, abs_of_neg hneg]
    linarith [hs_ioo.1, hmem.2]
  · filter_upwards [hae_ne1] with s hs1 hs_mem
    rw [Set.uIoc_of_le zero_le_one] at hs_mem
    have hs_ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs1⟩
    exact (continuous_pdGen_param hs_ioo.1).div (continuous_pdGenDeriv_param hs_ioo.1)
      fun lam ↦ (pdGenDeriv_neg_of_mem_Ioo lam hs_ioo).ne

/-- Limiting Fréchet–Hoeffding lower value $\lim_{\lambda \to \infty} \tau(\lambda) = -1$. -/
theorem tendsto_pdKendallsTau_atTop : Tendsto pdKendallsTau atTop (𝓝 (-1)) := by
  have hint_top : Tendsto (fun lam : ℝ ↦ ∫ s in (0 : ℝ)..1, (s - 1) / (s ^ lam - 1))
      atTop (𝓝 (1 / 2)) := by
    have hhalf : (∫ s in (0 : ℝ)..1, (1 - s)) = 1 / 2 := by
      have hint_x : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 1 :=
        continuous_id.intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ))) hint_x,
        intervalIntegral.integral_const, integral_id]
      norm_num
    rw [← hhalf]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have hae_ne1 : ∀ᵐ s : ℝ, s ≠ 1 := ae_iff.mpr (by simp [measure_singleton])
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun lam (s : ℝ) ↦ (s - 1) / (s ^ lam - 1)) (bound := fun _ ↦ (1 : ℝ))
      ?_ ?_ (integrableOn_const (μ := (volume : Measure ℝ)) (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [Ici_mem_atTop (1 : ℝ)] with lam hlam
      have hge1 : 1 ≤ lam := mem_Ici.mp hlam
      exact (intervalIntegrable_sub_div_rpow_sub (by linarith)).1.aestronglyMeasurable
    · filter_upwards [Ici_mem_atTop (1 : ℝ)] with lam hlam
      have hge1 : 1 ≤ lam := mem_Ici.mp hlam
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae hae_ne1] with s hs hs1
      have hs_ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
      rw [Real.norm_eq_abs]
      exact abs_sub_div_rpow_sub_le_one_of_one_le_abs
        (by rw [abs_of_pos (by linarith)]; linarith) hs_ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae hae_ne1] with s hs hs1
      have hs_ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
      have hpow0 : Tendsto (fun lam : ℝ ↦ s ^ lam) atTop (𝓝 0) :=
        tendsto_rpow_atTop_of_base_lt_one s (by linarith [hs_ioo.1]) hs_ioo.2
      have hlim : Tendsto (fun lam : ℝ ↦ (s - 1) / (s ^ lam - 1))
          atTop (𝓝 ((s - 1) / (0 - 1))) :=
        tendsto_const_nhds.div (hpow0.sub tendsto_const_nhds) (by norm_num)
      convert hlim using 2
      ring
  have h1 : Tendsto (fun lam : ℝ ↦ 2 / (lam + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun lam : ℝ ↦ 4 * lam / (lam + 1)) atTop (𝓝 4) := by
    have hsub : Tendsto (fun lam : ℝ ↦ 4 - 4 / (lam + 1)) atTop (𝓝 4) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub
        (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
    refine hsub.congr' ?_
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with lam hlam
    have hge1 : 1 ≤ lam := mem_Ici.mp hlam
    have h1' : lam + 1 ≠ 0 := by linarith
    field_simp [h1']
    ring
  have hcomb : Tendsto
      (fun lam : ℝ ↦
        1 + 2 / (lam + 1) - (4 * lam / (lam + 1)) * ∫ s in (0 : ℝ)..1, (s - 1) / (s ^ lam - 1))
      atTop (𝓝 (-1)) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).add h1 |>.sub (h2.mul hint_top) using 2
    norm_num
  refine hcomb.congr' ?_
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with lam hlam
  have hge1 : 1 ≤ lam := mem_Ici.mp hlam
  exact (pdKendallsTau_of_ne (by linarith) (by linarith)).symm

/-- Limiting Fréchet–Hoeffding upper value $\lim_{\lambda \to -\infty} \tau(\lambda) = 1$. -/
theorem tendsto_pdKendallsTau_atBot : Tendsto pdKendallsTau atBot (𝓝 1) := by
  have hint_bot : Tendsto (fun lam : ℝ ↦ ∫ s in (0 : ℝ)..1, (s - 1) / (s ^ lam - 1))
      atBot (𝓝 0) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have hzero : (∫ _ in Set.Ioc (0 : ℝ) 1, (0 : ℝ)) = 0 := by simp
    have hae_ne1 : ∀ᵐ s : ℝ, s ≠ 1 := ae_iff.mpr (by simp [measure_singleton])
    convert tendsto_integral_filter_of_dominated_convergence
      (F := fun lam (s : ℝ) ↦ (s - 1) / (s ^ lam - 1)) (bound := fun _ ↦ (1 : ℝ))
      (l := (atBot : Filter ℝ))
      ?_ ?_ (integrableOn_const (μ := (volume : Measure ℝ)) (hs := measure_Ioc_lt_top.ne)) ?_
      using 2
    · exact hzero.symm
    · filter_upwards [Iic_mem_atBot (-2 : ℝ)] with lam hlam
      have hle2 : lam ≤ -2 := mem_Iic.mp hlam
      exact (intervalIntegrable_sub_div_rpow_sub (by linarith)).1.aestronglyMeasurable
    · filter_upwards [Iic_mem_atBot (-2 : ℝ)] with lam hlam
      have hle2 : lam ≤ -2 := mem_Iic.mp hlam
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae hae_ne1] with s hs hs1
      have hs_ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
      rw [Real.norm_eq_abs]
      exact abs_sub_div_rpow_sub_le_one_of_one_le_abs
        (by rw [abs_of_neg (by linarith)]; linarith) hs_ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae hae_ne1] with s hs hs1
      have hs_ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
      have hpow_top : Tendsto (fun lam : ℝ ↦ s ^ lam) atBot atTop := by
        have h1 : Tendsto (fun u : ℝ ↦ s ^ (-u)) atTop atTop := by
          have hinv : 1 < s⁻¹ := one_lt_inv₀ hs_ioo.1 |>.mpr hs_ioo.2
          have h2 := tendsto_rpow_atTop_of_base_gt_one s⁻¹ hinv
          refine h2.congr fun u ↦ ?_
          rw [Real.inv_rpow hs_ioo.1.le, ← Real.rpow_neg hs_ioo.1.le]
        simpa [Function.comp_def] using h1.comp tendsto_neg_atBot_atTop
      have hsub_bot : Tendsto (fun lam : ℝ ↦ s ^ lam - 1) atBot atTop :=
        hpow_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
      have hinv0 : Tendsto (fun lam : ℝ ↦ (s ^ lam - 1)⁻¹) atBot (𝓝 0) :=
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hsub_bot
      have hlim : Tendsto (fun lam : ℝ ↦ (s - 1) * (s ^ lam - 1)⁻¹) atBot (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := s - 1)).mul hinv0
      refine hlim.congr fun lam ↦ ?_
      rw [div_eq_mul_inv]
  have h1 : Tendsto (fun lam : ℝ ↦ 2 / (lam + 1)) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atBot (tendsto_id.atBot_add tendsto_const_nhds)
  have h2 : Tendsto (fun lam : ℝ ↦ 4 * lam / (lam + 1)) atBot (𝓝 4) := by
    have hsub : Tendsto (fun lam : ℝ ↦ 4 - 4 / (lam + 1)) atBot (𝓝 4) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub
        (tendsto_const_nhds.div_atBot (tendsto_id.atBot_add tendsto_const_nhds))
    refine hsub.congr' ?_
    filter_upwards [Iic_mem_atBot (-2 : ℝ)] with lam hlam
    have hle2 : lam ≤ -2 := mem_Iic.mp hlam
    have h1' : lam + 1 ≠ 0 := by linarith
    field_simp [h1']
    ring
  have hcomb : Tendsto
      (fun lam : ℝ ↦
        1 + 2 / (lam + 1) - (4 * lam / (lam + 1)) * ∫ s in (0 : ℝ)..1, (s - 1) / (s ^ lam - 1))
      atBot (𝓝 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).add h1 |>.sub (h2.mul hint_bot) using 2
    norm_num
  refine hcomb.congr' ?_
  filter_upwards [Iic_mem_atBot (-2 : ℝ)] with lam hlam
  have hle2 : lam ≤ -2 := mem_Iic.mp hlam
  exact (pdKendallsTau_of_ne (by linarith) (by linarith)).symm

/-- For every finite parameter $\lambda \in \mathbb{R}$, $\tau(\lambda)$ lies strictly inside
the open interval $(-1, 1)$. -/
theorem pdKendallsTau_mem_Ioo (lam : ℝ) : pdKendallsTau lam ∈ Set.Ioo (-1) 1 := by
  refine ⟨?_, ?_⟩
  · have hle1 : -1 ≤ pdKendallsTau (lam + 1) :=
      le_of_tendsto tendsto_pdKendallsTau_atTop
        ((eventually_gt_atTop (lam + 1)).mono fun _ hμ ↦ (strictAnti_pdKendallsTau hμ).le)
    linarith [strictAnti_pdKendallsTau (lt_add_one lam)]
  · have hge1 : pdKendallsTau (lam - 1) ≤ 1 :=
      ge_of_tendsto tendsto_pdKendallsTau_atBot
        ((eventually_lt_atBot (lam - 1)).mono fun _ hμ ↦ (strictAnti_pdKendallsTau hμ).le)
    linarith [strictAnti_pdKendallsTau (sub_one_lt lam)]

/-- Exact image of `pdKendallsTau : ℝ → ℝ` is the open interval `Set.Ioo (-1) 1`. -/
theorem range_pdKendallsTau : Set.range pdKendallsTau = Set.Ioo (-1) 1 := by
  ext τ₀
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, rfl⟩
    exact pdKendallsTau_mem_Ioo lam
  · rintro ⟨hgt, hlt⟩
    obtain ⟨a, ha⟩ := (tendsto_pdKendallsTau_atBot.eventually (Ioi_mem_nhds hlt)).exists
    obtain ⟨b, hb⟩ := (tendsto_pdKendallsTau_atTop.eventually (Iio_mem_nhds hgt)).exists
    have hab : a ≤ b := by
      by_contra hba; push Not at hba
      have hanti := strictAnti_pdKendallsTau hba
      linarith
    have hmem : τ₀ ∈ Set.Icc (pdKendallsTau b) (pdKendallsTau a) := ⟨hb.le, ha.le⟩
    obtain ⟨lam, _, hlam⟩ :=
      intermediate_value_Icc' hab continuous_pdKendallsTau.continuousOn hmem
    exact ⟨lam, hlam⟩

/-- **Unique method-of-moments inversion**: for every target $\tau_0 \in (-1, 1)$, there exists a
unique $\lambda \in \mathbb{R}$ such that `pdKendallsTau lam = τ₀`. -/
theorem existsUnique_pdKendallsTau_eq {τ₀ : ℝ} (hτ : τ₀ ∈ Set.Ioo (-1) 1) :
    ∃! lam : ℝ, pdKendallsTau lam = τ₀ := by
  have hmem : τ₀ ∈ Set.range pdKendallsTau := by rwa [range_pdKendallsTau]
  obtain ⟨lam, hlam⟩ := hmem
  exact ⟨lam, hlam, fun μ hμ ↦ strictAnti_pdKendallsTau.injective (hμ.trans hlam.symm)⟩

/-- `pdKendallsTau` is strictly decreasing and continuous on $\mathbb{R}$, converges to $-1$ as
$\lambda \to \infty$ and to $1$ as $\lambda \to -\infty$, and maps $\mathbb{R}$ bijectively onto
$(-1, 1)$. -/
theorem prop_Kendalls_tau_lambda :
    StrictAnti pdKendallsTau ∧ Continuous pdKendallsTau ∧
      Tendsto pdKendallsTau atTop (𝓝 (-1)) ∧ Tendsto pdKendallsTau atBot (𝓝 1) ∧
      Set.range pdKendallsTau = Set.Ioo (-1) 1 :=
  ⟨strictAnti_pdKendallsTau, continuous_pdKendallsTau,
    tendsto_pdKendallsTau_atTop, tendsto_pdKendallsTau_atBot, range_pdKendallsTau⟩

end Papers.arxiv_2510_06177
