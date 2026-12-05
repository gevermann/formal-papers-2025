module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Lan Dinh, G. S. Matthijs Jansen, D.
   Russell Luke, "Cyclic Relaxed Douglas-Rachford Splitting for Inconsistent Nonconvex
   Feasibility", arXiv:2502.12285 (v1), https://arxiv.org/abs/2502.12285, DOI:
   https://doi.org/10.1007/s10957-026-02996-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2502_12285.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Gauge Functions, Metric Subregularity, and Local Convergence of Set-Valued Iterations

Gauge functions $\rho : [0, \infty) \to [0, \infty)$, nonnegative inverses $\rho^{-1}$, contraction
gauges $\theta_{\alpha,\varepsilon}(t) = \sqrt{(1 + \varepsilon) t^2 - \frac{1-\alpha}{\alpha}
(\rho^{-1}(t))^2}$, sublinear and summable iterate conditions, local convergence of pointwise
almost $\alpha$-firmly nonexpansive set-valued iterations under metric subregularity, errata
disproofs, and local R-linear convergence (`main.tex`, Section 4,
lines 1433--1590).

## Main declarations

- **Gauges & inverses**: `IsGaugeFun`, `IsGaugeFun.bijOn_Ici_zero`, `isGaugeFun_mul_left`,
  `gaugeInv`, `IsGaugeFun.apply_gaugeInv`, `IsGaugeFun.gaugeInv_apply`,
  `IsGaugeFun.strictMonoOn_gaugeInv`, `gaugeInv_mul_left`.
- **Contraction gauge & iterate conditions**: `thetaGauge`,
  `apply_sqrt_eq_and_sq_le_iff_eq_thetaGauge`, `apply_sqrt_eq_iff_eq_thetaGauge`,
  `IsContractionGaugeOn`, `IsGaugeFun.isContractionGaugeOn`, `HasSublinearThetaCond`,
  `HasSummableThetaCond`.
- **Linear gauge calculus**: `thetaGauge_linear`, `iterate_thetaGauge_linear`,
  `thetaGauge_linear_rate_lt_one_iff`, `thetaGauge_linear_rate_mem_Ioo_iff`,
  `not_theta_linear_rate_mem_Ioo_of_eq_endpoints`, `hasSummableThetaCond_mul_left`,
  `hasSummableThetaCond_linear`.
- **Metric subregularity & errata disproof**: `infDist_le_thetaGauge_of_mem`,
  `exists_nhdsSet_tendsto_of_sublinearTheta`, `exists_nhdsSet_tendsto_of_hasSublinearThetaCond`,
  `exists_nhdsSet_tendsto_of_summableTheta`,
  `not_metric_subreg_convergence_of_not_isClosed_fixSet_inter`.
- **R-linear convergence**: `exists_nhdsSet_rLinear_convergence_of_eps`,
  `exists_nhdsSet_rLinear_convergence`, `exists_nhdsSet_fixSet_rLinear_convergence`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2502.12285v1`):
- `\eqref{eq:gauge}`--`\eqref{eq:theta_tau_eps}` (lines 1436--1455): `IsGaugeFun`,
  `IsGaugeFun.bijOn_Ici_zero`, `gaugeInv`, `thetaGauge`,
  `apply_sqrt_eq_and_sq_le_iff_eq_thetaGauge`, `apply_sqrt_eq_iff_eq_thetaGauge`,
  `IsContractionGaugeOn`, `IsGaugeFun.isContractionGaugeOn`.
- Assumption `\label{a:msr convergence}` (`\label{t:msr convergence, necessary sublin}`,
  `\eqref{eq:theta to zero}`,
  `\eqref{eq:theta summable}`, lines 1460--1480): `HasSublinearThetaCond`, `HasSummableThetaCond`.
- `\eqref{eq:theta linear}` (lines 1482--1500): `isGaugeFun_mul_left`, `gaugeInv_mul_left`,
  `thetaGauge_linear`, `iterate_thetaGauge_linear`, `thetaGauge_linear_rate_lt_one_iff`,
  `thetaGauge_linear_rate_mem_Ioo_iff`, `not_theta_linear_rate_mem_Ioo_of_eq_endpoints`,
  `hasSummableThetaCond_mul_left`, `hasSummableThetaCond_linear`.
- Proposition `\label{t:metric.subreg.convergence}` and `\eqref{e:msr}` (lines 1507--1539):
  `infDist_le_thetaGauge_of_mem`, `exists_nhdsSet_tendsto_of_sublinearTheta`,
  `exists_nhdsSet_tendsto_of_hasSublinearThetaCond`, `exists_nhdsSet_tendsto_of_summableTheta`,
  `not_metric_subreg_convergence_of_not_isClosed_fixSet_inter`.
- Corollary `\label{t:msr convergence lin}` (lines 1557--1577):
  `exists_nhdsSet_rLinear_convergence_of_eps`, `exists_nhdsSet_rLinear_convergence`,
  `exists_nhdsSet_fixSet_rLinear_convergence`.

## Formalization Notes

1. **`\eqref{eq:theta linear}` (lines 1493--1496)**: At the lower/upper endpoints $\gamma = 0$ and
   $\gamma = 1$, violating $0 < \gamma < 1$; disproved in
   `not_theta_linear_rate_mem_Ioo_of_eq_endpoints` and repaired with strict bounds in
   `thetaGauge_linear_rate_lt_one_iff` and `thetaGauge_linear_rate_mem_Ioo_iff`.
2. **Proposition `\label{t:metric.subreg.convergence}` & Corollary `\label{t:msr convergence lin}`
   closedness (lines 1507--1571)**: Without `IsClosed (fixSet T ∩ Λ)`, orbits can converge to
   points in $\mathrm{Fix}\,T \setminus \Lambda$; disproved in
   `not_metric_subreg_convergence_of_not_isClosed_fixSet_inter` and repaired by
   `IsClosed (fixSet T ∩ Λ)` (and `IsClosed Λ` for `V ∈ nhdsSet (fixSet T)`).
-/

@[expose] public section

open Asymptotics Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2502_12285

/-! ### Gauge functions, inverses, and contraction gauges -/

section GaugeCalculus

/-- A function `ρ : ℝ → ℝ` is a gauge function on `[0, ∞)` if it is continuous and strictly
increasing on `[0, ∞)` with `ρ 0 = 0` and `lim_{t → ∞} ρ(t) = ∞`. -/
def IsGaugeFun (ρ : ℝ → ℝ) : Prop :=
  ContinuousOn ρ (Ici 0) ∧ StrictMonoOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ atTop atTop
theorem isGaugeFun_def (ρ : ℝ → ℝ) : IsGaugeFun ρ =
    (ContinuousOn ρ (Ici 0) ∧ StrictMonoOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ atTop atTop) := rfl
@[simp, grind =] theorem isGaugeFun_iff {ρ : ℝ → ℝ} : IsGaugeFun ρ ↔
    ContinuousOn ρ (Ici 0) ∧ StrictMonoOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ atTop atTop := Iff.rfl
theorem IsGaugeFun.nonneg_of_nonneg {ρ : ℝ → ℝ} (hρ : IsGaugeFun ρ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ρ t := hρ.2.2.1 ▸ hρ.2.1.monotoneOn (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
theorem IsGaugeFun.pos_of_pos {ρ : ℝ → ℝ} (hρ : IsGaugeFun ρ) {t : ℝ} (ht : 0 < t) :
    0 < ρ t := hρ.2.2.1 ▸ hρ.2.1 (le_rfl : (0 : ℝ) ∈ Ici 0) ht.le ht

/-- Positive linear scaling `s ↦ κ * s` (`0 < κ`) defines a gauge function. -/
theorem isGaugeFun_mul_left {κ : ℝ} (hκ : 0 < κ) : IsGaugeFun (fun s ↦ κ * s) :=
  ⟨(continuous_const.mul continuous_id).continuousOn,
    fun _ _ _ _ hab ↦ mul_lt_mul_of_pos_left hab hκ,
    mul_zero κ, Tendsto.const_mul_atTop hκ tendsto_id⟩

/-- Every gauge function restricts to a bijection from `[0, ∞)` onto `[0, ∞)`. -/
theorem IsGaugeFun.bijOn_Ici_zero {ρ : ℝ → ℝ} (hρ : IsGaugeFun ρ) : BijOn ρ (Ici 0) (Ici 0) := by
  refine ⟨fun _ ht ↦ hρ.nonneg_of_nonneg ht, hρ.2.1.injOn, fun y hy ↦ ?_⟩
  obtain ⟨a, ha⟩ := tendsto_atTop_atTop.mp hρ.2.2.2 y
  have hy_mem : y ∈ Icc (ρ 0) (ρ (max a 0)) :=
    ⟨by rw [hρ.2.2.1]; exact hy, ha (max a 0) (le_max_left a 0)⟩
  obtain ⟨s, hs, hρs⟩ := intermediate_value_Icc (le_max_right a 0)
    (hρ.1.mono Icc_subset_Ici_self) hy_mem
  exact ⟨s, hs.1, hρs⟩

/-- Nonnegative inverse of `ρ : ℝ → ℝ` on `[0, ∞)`, returning `0` when no nonnegative preimage
exists. -/
noncomputable def gaugeInv (ρ : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical exact if h : ∃ s ∈ Ici (0 : ℝ), ρ s = t then Classical.choose h else 0
theorem gaugeInv_def (ρ : ℝ → ℝ) (t : ℝ) : gaugeInv ρ t =
    by classical exact if h : ∃ s ∈ Ici (0 : ℝ), ρ s = t then Classical.choose h else 0 := rfl
theorem gaugeInv_nonneg (ρ : ℝ → ℝ) (t : ℝ) : 0 ≤ gaugeInv ρ t := by
  classical rw [gaugeInv_def]; split_ifs with h; exacts [(Classical.choose_spec h).1, le_rfl]

/-- Right-inverse identity `ρ (gaugeInv ρ t) = t` for a gauge function `ρ` and `0 ≤ t`. -/
theorem IsGaugeFun.apply_gaugeInv {ρ : ℝ → ℝ} (hρ : IsGaugeFun ρ) {t : ℝ} (ht : 0 ≤ t) :
    ρ (gaugeInv ρ t) = t := by
  classical
  have hex : ∃ s ∈ Ici (0 : ℝ), ρ s = t := hρ.bijOn_Ici_zero.surjOn ht
  rw [gaugeInv_def]; simp only [hex, ↓reduceDIte]; exact (Classical.choose_spec hex).2
/-- Left-inverse identity `gaugeInv ρ (ρ s) = s` for a gauge function `ρ` and `0 ≤ s`. -/
theorem IsGaugeFun.gaugeInv_apply {ρ : ℝ → ℝ} (hρ : IsGaugeFun ρ) {s : ℝ} (hs : 0 ≤ s) :
    gaugeInv ρ (ρ s) = s :=
  hρ.bijOn_Ici_zero.injOn (gaugeInv_nonneg ρ (ρ s)) hs (hρ.apply_gaugeInv (hρ.nonneg_of_nonneg hs))
theorem IsGaugeFun.gaugeInv_nonneg {ρ : ℝ → ℝ} (hρ : IsGaugeFun ρ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ gaugeInv ρ t := by
  obtain ⟨s, hs, rfl⟩ := hρ.bijOn_Ici_zero.surjOn ht; rwa [hρ.gaugeInv_apply hs]
theorem IsGaugeFun.gaugeInv_zero {ρ : ℝ → ℝ} (hρ : IsGaugeFun ρ) : gaugeInv ρ 0 = 0 := by
  conv_lhs => rw [← hρ.2.2.1]
  exact hρ.gaugeInv_apply le_rfl
/-- For any gauge function `ρ`, `gaugeInv ρ` is strictly increasing on `[0, ∞)`. -/
theorem IsGaugeFun.strictMonoOn_gaugeInv {ρ : ℝ → ℝ} (hρ : IsGaugeFun ρ) :
    StrictMonoOn (gaugeInv ρ) (Ici 0) := by
  intro a ha b hb hab; by_contra! hle
  have hba : b ≤ a := by
    rw [← hρ.apply_gaugeInv hb, ← hρ.apply_gaugeInv ha]
    exact hρ.2.1.monotoneOn (hρ.gaugeInv_nonneg hb) (hρ.gaugeInv_nonneg ha) hle
  exact hab.not_ge hba
theorem IsGaugeFun.gaugeInv_le_iff {ρ : ℝ → ℝ} (hρ : IsGaugeFun ρ) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) : gaugeInv ρ t ≤ s ↔ t ≤ ρ s := by
  conv_lhs => rw [← hρ.gaugeInv_apply hs]
  exact hρ.strictMonoOn_gaugeInv.le_iff_le ht (hρ.nonneg_of_nonneg hs)
/-- Explicit inverse of a linear gauge `s ↦ κ * s` (`0 < κ`) on `[0, ∞)`. -/
theorem gaugeInv_mul_left {κ t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) :
    gaugeInv (fun s ↦ κ * s) t = t / κ := by
  simpa only [mul_div_cancel₀ t hκ.ne'] using
    (isGaugeFun_mul_left hκ).gaugeInv_apply (div_nonneg ht hκ.le)

/-- Contraction gauge $\theta_{\alpha,\varepsilon}(t) =
\sqrt{(1 + \varepsilon) t^2 - \frac{1 - \alpha}{\alpha} (\rho^{-1}(t))^2}$ associated to `ρ`. -/
noncomputable def thetaGauge (ρ : ℝ → ℝ) (α ε t : ℝ) : ℝ :=
  √((1 + ε) * t ^ 2 - ((1 - α) / α) * (gaugeInv ρ t) ^ 2)
theorem thetaGauge_def (ρ : ℝ → ℝ) (α ε t : ℝ) :
    thetaGauge ρ α ε t = √((1 + ε) * t ^ 2 - ((1 - α) / α) * (gaugeInv ρ t) ^ 2) := rfl
@[simp, grind =] theorem thetaGauge_apply (ρ : ℝ → ℝ) (α ε t : ℝ) :
    thetaGauge ρ α ε t = √((1 + ε) * t ^ 2 - ((1 - α) / α) * (gaugeInv ρ t) ^ 2) := rfl
theorem thetaGauge_zero {ρ : ℝ → ℝ} (hρ : IsGaugeFun ρ) (α ε : ℝ) :
    thetaGauge ρ α ε 0 = 0 := by simp [hρ.gaugeInv_zero]

/-- Joint domain-and-value equivalence between the implicit gauge equation
$\rho(\sqrt{((1 + \varepsilon) t^2 - \theta^2) / ((1 - \alpha)/\alpha)}) = t$ and
$\theta = \theta_{\alpha,\varepsilon}(t)$ for `α ∈ (0, 1)`, `0 ≤ t`, and `0 ≤ θ`. -/
theorem apply_sqrt_eq_and_sq_le_iff_eq_thetaGauge {ρ : ℝ → ℝ} (hρ : IsGaugeFun ρ)
    {α ε t θ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) (hθ : 0 ≤ θ) :
    ρ (√(((1 + ε) * t ^ 2 - θ ^ 2) / ((1 - α) / α))) = t ∧ θ ^ 2 ≤ (1 + ε) * t ^ 2 ↔
      θ = thetaGauge ρ α ε t ∧ ((1 - α) / α) * (gaugeInv ρ t) ^ 2 ≤ (1 + ε) * t ^ 2 := by
  have hc : 0 < (1 - α) / α := div_pos (sub_pos.mpr hα.2) hα.1
  constructor
  · rintro ⟨hρ_eq, hθSq⟩
    have hinv : √(((1 + ε) * t ^ 2 - θ ^ 2) / ((1 - α) / α)) = gaugeInv ρ t := by
      rw [← hρ_eq, hρ.gaugeInv_apply (Real.sqrt_nonneg _), hρ_eq]
    have hsq : ((1 + ε) * t ^ 2 - θ ^ 2) / ((1 - α) / α) = (gaugeInv ρ t) ^ 2 := by
      rw [← hinv, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hθSq) hc.le)]
    have hmul : (1 + ε) * t ^ 2 - θ ^ 2 = ((1 - α) / α) * (gaugeInv ρ t) ^ 2 :=
      ((div_eq_iff hc.ne').mp hsq).trans (mul_comm _ _)
    have hθ_eq : θ ^ 2 = (1 + ε) * t ^ 2 - ((1 - α) / α) * (gaugeInv ρ t) ^ 2 := by linarith
    exact ⟨by rw [thetaGauge_def, ← hθ_eq, Real.sqrt_sq hθ], by nlinarith [sq_nonneg θ]⟩
  · rintro ⟨rfl, hrad⟩
    have hsq : (thetaGauge ρ α ε t) ^ 2 =
        (1 + ε) * t ^ 2 - ((1 - α) / α) * (gaugeInv ρ t) ^ 2 := by
      rw [thetaGauge_def, Real.sq_sqrt (sub_nonneg.mpr hrad)]
    have hsub : (1 + ε) * t ^ 2 - (thetaGauge ρ α ε t) ^ 2 =
        ((1 - α) / α) * (gaugeInv ρ t) ^ 2 := by linarith
    have hdiv : ((1 + ε) * t ^ 2 - (thetaGauge ρ α ε t) ^ 2) / ((1 - α) / α) =
        (gaugeInv ρ t) ^ 2 := by rw [hsub, mul_div_cancel_left₀ _ hc.ne']
    exact ⟨by rw [hdiv, Real.sqrt_sq (hρ.gaugeInv_nonneg ht), hρ.apply_gaugeInv ht],
      by nlinarith [sq_nonneg (gaugeInv ρ t), hc.le]⟩

/-- Equivalence between $\rho(\sqrt{((1 + \varepsilon) t^2 - \theta^2) / ((1 - \alpha)/\alpha)})
= t$ and $\theta = \theta_{\alpha,\varepsilon}(t)$ under nonnegative radicands. -/
theorem apply_sqrt_eq_iff_eq_thetaGauge {ρ : ℝ → ℝ} (hρ : IsGaugeFun ρ)
    {α ε t θ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (hθSq : θ ^ 2 ≤ (1 + ε) * t ^ 2)
    (hrad : ((1 - α) / α) * (gaugeInv ρ t) ^ 2 ≤ (1 + ε) * t ^ 2) :
    ρ (√(((1 + ε) * t ^ 2 - θ ^ 2) / ((1 - α) / α))) = t ↔ θ = thetaGauge ρ α ε t := by
  have hiff := apply_sqrt_eq_and_sq_le_iff_eq_thetaGauge (ε := ε) hρ hα ht hθ
  exact ⟨fun h ↦ (hiff.mp ⟨h, hθSq⟩).1, fun h ↦ (hiff.mpr ⟨h, hrad⟩).1⟩

/-- Contraction gauge property for `θ : ℝ → ℝ` on `[0, tBar]`: `0 < tBar`, `θ 0 = 0`, `θ` is
monotone on `[0, tBar]`, and `0 < θ t < t` for all `t ∈ (0, tBar)`. -/
def IsContractionGaugeOn (θ : ℝ → ℝ) (tBar : ℝ) : Prop :=
  0 < tBar ∧ θ 0 = 0 ∧ MonotoneOn θ (Icc 0 tBar) ∧ ∀ t ∈ Ioo 0 tBar, 0 < θ t ∧ θ t < t
theorem isContractionGaugeOn_def (θ : ℝ → ℝ) (tBar : ℝ) : IsContractionGaugeOn θ tBar =
    (0 < tBar ∧ θ 0 = 0 ∧ MonotoneOn θ (Icc 0 tBar) ∧
      ∀ t ∈ Ioo 0 tBar, 0 < θ t ∧ θ t < t) := rfl
@[simp, grind =] theorem isContractionGaugeOn_iff {θ : ℝ → ℝ} {tBar : ℝ} :
    IsContractionGaugeOn θ tBar ↔ 0 < tBar ∧ θ 0 = 0 ∧ MonotoneOn θ (Icc 0 tBar) ∧
      ∀ t ∈ Ioo 0 tBar, 0 < θ t ∧ θ t < t := Iff.rfl

/-- Every gauge function `θ` satisfying `θ t < t` on `(0, tBar)` with `0 < tBar` satisfies
`IsContractionGaugeOn θ tBar`. -/
theorem IsGaugeFun.isContractionGaugeOn {θ : ℝ → ℝ} (hθ : IsGaugeFun θ) {tBar : ℝ}
    (htBar : 0 < tBar) (hlt : ∀ t ∈ Ioo 0 tBar, θ t < t) : IsContractionGaugeOn θ tBar :=
  ⟨htBar, hθ.2.2.1, hθ.2.1.monotoneOn.mono Icc_subset_Ici_self,
    fun t ht ↦ ⟨hθ.pos_of_pos ht.1, hlt t ht⟩⟩

private lemma IsContractionGaugeOn.iterate_mem_Ioo {θ : ℝ → ℝ} {tBar : ℝ}
    (h : IsContractionGaugeOn θ tBar) {t : ℝ} (ht : t ∈ Ioo 0 tBar) (k : ℕ) :
    θ^[k] t ∈ Ioo 0 tBar := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    rw [Function.iterate_succ_apply']; exact ⟨(h.2.2.2 _ ih).1, (h.2.2.2 _ ih).2.trans ih.2⟩
private lemma IsContractionGaugeOn.mapsTo_Ico {θ : ℝ → ℝ} {tBar : ℝ}
    (h : IsContractionGaugeOn θ tBar) : MapsTo θ (Ico 0 tBar) (Ico 0 tBar) := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · rw [h.2.1]; exact ⟨le_rfl, h.1⟩
  · exact ⟨(h.2.2.2 t ⟨hpos, ht.2⟩).1.le, (h.2.2.2 t ⟨hpos, ht.2⟩).2.trans ht.2⟩
private lemma IsContractionGaugeOn.iterate_mapsTo_Ico {θ : ℝ → ℝ} {tBar : ℝ}
    (h : IsContractionGaugeOn θ tBar) (k : ℕ) : MapsTo (θ^[k]) (Ico 0 tBar) (Ico 0 tBar) := by
  induction k with
  | zero => exact fun _ ht ↦ ht
  | succ k ih => intro t ht; rw [Function.iterate_succ_apply']; exact h.mapsTo_Ico (ih ht)
private lemma IsContractionGaugeOn.monotoneOn_iterate_Ico {θ : ℝ → ℝ} {tBar : ℝ}
    (h : IsContractionGaugeOn θ tBar) (k : ℕ) : MonotoneOn (θ^[k]) (Ico 0 tBar) := by
  induction k with
  | zero => exact fun _ _ _ _ hab ↦ hab
  | succ k ih =>
    intro a ha b hb hab; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h.2.2.1 (Ico_subset_Icc_self (h.iterate_mapsTo_Ico k ha))
      (Ico_subset_Icc_self (h.iterate_mapsTo_Ico k hb)) (ih ha hb hab)
private lemma IsContractionGaugeOn.le_iterate_of_step {θ : ℝ → ℝ} {tBar : ℝ}
    (h : IsContractionGaugeOn θ tBar) {d : ℕ → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd0 : d 0 < tBar) (hstep : ∀ k, d (k + 1) ≤ θ (d k)) (k : ℕ) : d k ≤ θ^[k] (d 0) := by
  have hd0_mem : d 0 ∈ Ico 0 tBar := ⟨hd_nonneg 0, hd0⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hiter_mem : θ^[k] (d 0) ∈ Ico 0 tBar := h.iterate_mapsTo_Ico k hd0_mem
    exact (hstep k).trans (h.2.2.1 (Ico_subset_Icc_self ⟨hd_nonneg k, ih.trans_lt hiter_mem.2⟩)
      (Ico_subset_Icc_self hiter_mem) ih)

/-- Summable iterate condition on `[0, tBar]`: `IsContractionGaugeOn θ tBar` and
$\sum_{j=1}^\infty \theta^{(j)}(t) < \infty$ for all $t \in (0, \bar t)$. -/
def HasSummableThetaCond (θ : ℝ → ℝ) (tBar : ℝ) : Prop :=
  IsContractionGaugeOn θ tBar ∧ ∀ t ∈ Ioo 0 tBar, Summable (fun j : ℕ ↦ θ^[j + 1] t)
theorem hasSummableThetaCond_def (θ : ℝ → ℝ) (tBar : ℝ) : HasSummableThetaCond θ tBar =
    (IsContractionGaugeOn θ tBar ∧ ∀ t ∈ Ioo 0 tBar, Summable (fun j : ℕ ↦ θ^[j + 1] t)) := rfl
@[simp, grind =] theorem hasSummableThetaCond_iff {θ : ℝ → ℝ} {tBar : ℝ} :
    HasSummableThetaCond θ tBar ↔
      IsContractionGaugeOn θ tBar ∧ ∀ t ∈ Ioo 0 tBar, Summable (fun j : ℕ ↦ θ^[j + 1] t) := Iff.rfl
end GaugeCalculus

section SublinearThetaCond

variable {E : Type*} [PseudoMetricSpace E]
/-- Sublinear iterate condition on `[0, tBar]` coupled with Fejér monotonicity of `xSeq` with
respect to `fixSet T`. -/
def HasSublinearThetaCond (θ : ℝ → ℝ) (tBar : ℝ) (T : E → Set E) (xSeq : ℕ → E) : Prop :=
  IsContractionGaugeOn θ tBar ∧ (∀ t ∈ Ioo 0 tBar, Tendsto (fun k ↦ θ^[k] t) atTop (𝓝 0)) ∧
    Metric.IsFejerMonotone (fixSet T) xSeq
theorem hasSublinearThetaCond_def (θ : ℝ → ℝ) (tBar : ℝ) (T : E → Set E) (xSeq : ℕ → E) :
    HasSublinearThetaCond θ tBar T xSeq = (IsContractionGaugeOn θ tBar ∧
      (∀ t ∈ Ioo 0 tBar, Tendsto (fun k ↦ θ^[k] t) atTop (𝓝 0)) ∧
      Metric.IsFejerMonotone (fixSet T) xSeq) := rfl
@[simp, grind =]
theorem hasSublinearThetaCond_iff {θ : ℝ → ℝ} {tBar : ℝ} {T : E → Set E} {xSeq : ℕ → E} :
    HasSublinearThetaCond θ tBar T xSeq ↔ IsContractionGaugeOn θ tBar ∧
      (∀ t ∈ Ioo 0 tBar, Tendsto (fun k ↦ θ^[k] t) atTop (𝓝 0)) ∧
      Metric.IsFejerMonotone (fixSet T) xSeq := Iff.rfl
end SublinearThetaCond

/-! ### Linear gauge calculus and endpoint sharpness -/

section LinearGaugeCalculus
/-- Closed-form linear contraction gauge: for `0 < κ` and `0 ≤ t`,
`thetaGauge (fun s ↦ κ * s) α ε t = √(1 + ε - (1 - α) / (α * κ ^ 2)) * t`. -/
theorem thetaGauge_linear {κ α ε t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) :
    thetaGauge (fun s ↦ κ * s) α ε t = √(1 + ε - (1 - α) / (α * κ ^ 2)) * t := by
  rw [thetaGauge_def, gaugeInv_mul_left hκ ht]
  have hring : (1 + ε) * t ^ 2 - ((1 - α) / α) * (t / κ) ^ 2 =
      (1 + ε - (1 - α) / (α * κ ^ 2)) * t ^ 2 := by
    simp only [div_eq_mul_inv, mul_pow, mul_inv]; ring
  rw [hring]
  rcases le_or_gt 0 (1 + ε - (1 - α) / (α * κ ^ 2)) with hc | hc
  · rw [Real.sqrt_mul hc, Real.sqrt_sq ht]
  · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg t)),
      Real.sqrt_eq_zero_of_nonpos hc.le, zero_mul]
/-- Iterates of `thetaGauge (fun s ↦ κ * s) α ε` on `[0, ∞)` scale by powers of
`√(1 + ε - (1 - α) / (α * κ ^ 2))`. -/
theorem iterate_thetaGauge_linear {κ α ε t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (k : ℕ) :
    (thetaGauge (fun s ↦ κ * s) α ε)^[k] t = (√(1 + ε - (1 - α) / (α * κ ^ 2))) ^ k * t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      thetaGauge_linear hκ (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) k) ht), pow_succ']
    ring
/-- Sharp parameter characterization of strict linear contraction `0 < γ < 1` for
`γ = √(1 + ε - (1 - α) / (α * κ ^ 2))` when `α ∈ (0, 1)`, `0 < ε`, and `0 < κ`. -/
theorem thetaGauge_linear_rate_lt_one_iff {α ε κ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hε : 0 < ε) (hκ : 0 < κ) :
    0 < 1 + ε - (1 - α) / (α * κ ^ 2) ∧ √(1 + ε - (1 - α) / (α * κ ^ 2)) < 1 ↔
      √((1 - α) / (α * (1 + ε))) < κ ∧ κ < √((1 - α) / (α * ε)) := by
  have hακ : 0 < α * κ ^ 2 := mul_pos hα.1 (sq_pos_of_pos hκ)
  have hα1ε : 0 < α * (1 + ε) := mul_pos hα.1 (by linarith)
  have hαε : 0 < α * ε := mul_pos hα.1 hε
  have hlow : 0 < 1 + ε - (1 - α) / (α * κ ^ 2) ↔ √((1 - α) / (α * (1 + ε))) < κ := by
    rw [sub_pos, div_lt_iff₀ hακ, Real.sqrt_lt' hκ, div_lt_iff₀ hα1ε]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  refine ⟨fun ⟨hpos, hlt1⟩ ↦ ⟨hlow.mp hpos, ?_⟩, fun ⟨hk_low, hk_high⟩ ↦ ?_⟩
  · have hsq1 : 1 + ε - (1 - α) / (α * κ ^ 2) < 1 ^ 2 := (Real.sqrt_lt' zero_lt_one).mp hlt1
    have hmul : ε * (α * κ ^ 2) < 1 - α := (lt_div_iff₀ hακ).mp (by linarith)
    rw [Real.lt_sqrt hκ.le, lt_div_iff₀ hαε]; nlinarith
  · have hpos : 0 < 1 + ε - (1 - α) / (α * κ ^ 2) := hlow.mpr hk_low
    refine ⟨hpos, (Real.sqrt_lt' zero_lt_one).mpr ?_⟩
    have hmul := (lt_div_iff₀ hαε).mp ((Real.lt_sqrt hκ.le).mp hk_high)
    have hdiv : ε < (1 - α) / (α * κ ^ 2) := (lt_div_iff₀ hακ).mpr (by nlinarith)
    linarith
/-- Interval-membership form of the sharp linear gauge contraction characterization. -/
theorem thetaGauge_linear_rate_mem_Ioo_iff {α ε κ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hε : 0 < ε) (hκ : 0 < κ) :
    √(1 + ε - (1 - α) / (α * κ ^ 2)) ∈ Ioo (0 : ℝ) 1 ↔
      √((1 - α) / (α * (1 + ε))) < κ ∧ κ < √((1 - α) / (α * ε)) := by
  rw [mem_Ioo, Real.sqrt_pos]; exact thetaGauge_linear_rate_lt_one_iff hα hε hκ
/-- Boundary disproof for non-strict inequalities on `κ`: at `κ = √((1 - α) / (α * (1 + ε)))` the
rate equals `0`, and at `κ = √((1 - α) / (α * ε))` the rate equals `1`. -/
theorem not_theta_linear_rate_mem_Ioo_of_eq_endpoints {α ε : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hε : 0 < ε) :
    √(1 + ε - (1 - α) / (α * (√((1 - α) / (α * (1 + ε)))) ^ 2)) = 0 ∧
      √(1 + ε - (1 - α) / (α * (√((1 - α) / (α * ε))) ^ 2)) = 1 ∧
      √(1 + ε - (1 - α) / (α * (√((1 - α) / (α * (1 + ε)))) ^ 2)) ∉ Ioo (0 : ℝ) 1 ∧
      √(1 + ε - (1 - α) / (α * (√((1 - α) / (α * ε))) ^ 2)) ∉ Ioo (0 : ℝ) 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hsq_low : (√((1 - α) / (α * (1 + ε)))) ^ 2 = (1 - α) / (α * (1 + ε)) :=
    Real.sq_sqrt (div_pos h1α (mul_pos hα.1 (by linarith))).le
  have hsq_high : (√((1 - α) / (α * ε))) ^ 2 = (1 - α) / (α * ε) :=
    Real.sq_sqrt (div_pos h1α (mul_pos hα.1 hε)).le
  have h1 : α ≠ 0 := hα.1.ne'; have h2 : 1 + ε ≠ 0 := by linarith
  have h3 : 1 - α ≠ 0 := h1α.ne'; have h4 : ε ≠ 0 := hε.ne'
  have hval_low : √(1 + ε - (1 - α) / (α * (√((1 - α) / (α * (1 + ε)))) ^ 2)) = 0 := by
    have hsub : 1 + ε - (1 - α) / (α * (√((1 - α) / (α * (1 + ε)))) ^ 2) = 0 := by
      rw [hsq_low]; field_simp; ring
    rw [hsub, Real.sqrt_zero]
  have hval_high : √(1 + ε - (1 - α) / (α * (√((1 - α) / (α * ε))) ^ 2)) = 1 := by
    have hsub : 1 + ε - (1 - α) / (α * (√((1 - α) / (α * ε))) ^ 2) = 1 := by
      rw [hsq_high]; field_simp; ring
    rw [hsub, Real.sqrt_one]
  exact ⟨hval_low, hval_high, by simp [hval_low], by simp [hval_high]⟩
/-- Any strict linear contraction `t ↦ γ * t` (`γ ∈ (0, 1)`) satisfies `HasSummableThetaCond`. -/
theorem hasSummableThetaCond_mul_left {γ tBar : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (htBar : 0 < tBar) :
    HasSummableThetaCond (fun t ↦ γ * t) tBar := by
  refine ⟨(isGaugeFun_mul_left hγ.1).isContractionGaugeOn htBar fun t ht ↦ by
      nlinarith [ht.1, hγ.2], fun t _ ↦ ?_⟩
  have hind : ∀ n : ℕ, (fun s ↦ γ * s)^[n] t = γ ^ n * t := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']; ring
  have hiter : (fun j : ℕ ↦ (fun s ↦ γ * s)^[j + 1] t) = fun j : ℕ ↦ (γ * t) * γ ^ j :=
    funext fun j ↦ by rw [hind (j + 1), pow_succ']; ring
  exact hiter ▸ (summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left (γ * t)
/-- When `0 < κ`, `0 < tBar`, and `√(1 + ε - (1 - α) / (α * κ ^ 2)) ∈ (0, 1)`, the linear
contraction gauge `thetaGauge (fun s ↦ κ * s) α ε` satisfies `HasSummableThetaCond`. -/
theorem hasSummableThetaCond_linear {κ α ε tBar : ℝ} (hκ : 0 < κ) (htBar : 0 < tBar)
    (hγ : √(1 + ε - (1 - α) / (α * κ ^ 2)) ∈ Ioo (0 : ℝ) 1) :
    HasSummableThetaCond (thetaGauge (fun s ↦ κ * s) α ε) tBar := by
  set γ := √(1 + ε - (1 - α) / (α * κ ^ 2))
  have hContr : IsContractionGaugeOn (thetaGauge (fun s ↦ κ * s) α ε) tBar := by
    refine ⟨htBar, thetaGauge_zero (isGaugeFun_mul_left hκ) α ε, ?_, fun t ht ↦ ?_⟩
    · intro a ha b hb hab; rw [thetaGauge_linear hκ ha.1, thetaGauge_linear hκ hb.1]
      exact mul_le_mul_of_nonneg_left hab hγ.1.le
    · rw [thetaGauge_linear hκ ht.1.le]; exact ⟨mul_pos hγ.1 ht.1, by nlinarith [ht.1, hγ.2]⟩
  refine ⟨hContr, fun t ht ↦ ?_⟩
  have hiter : (fun j : ℕ ↦ (thetaGauge (fun s ↦ κ * s) α ε)^[j + 1] t) =
      fun j : ℕ ↦ (γ * t) * γ ^ j :=
    funext fun j ↦ by rw [iterate_thetaGauge_linear hκ ht.1.le (j + 1), pow_succ']; ring
  exact hiter ▸ (summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left (γ * t)
end LinearGaugeCalculus

/-! ### Metric subregularity one-step contraction and local convergence -/

section MetricSubregConvergence
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
variable {T : E → Set E} {Λ U : Set E} {ρ : ℝ → ℝ} {α ε tBar : ℝ}

/-- One-step distance contraction and step-length bound for pointwise almost `α`-firmly
nonexpansive set-valued operators satisfying gauge metric subregularity on `U ∩ Λ`. -/
theorem infDist_le_thetaGauge_of_mem
    (hne : (fixSet T ∩ Λ).Nonempty) (hcl : IsClosed (fixSet T ∩ Λ))
    (hα : α ∈ Ioo (0 : ℝ) 1) (hρ : IsGaugeFun ρ)
    (ha : ∀ y ∈ fixSet T ∩ Λ, IsPointwiseAlmostAlphaFNEWith U y α ε T)
    (hb : ∀ x ∈ U ∩ Λ, infDist x (fixSet T ∩ Λ) ≤ ρ (infDist x (T x)))
    {x xPlus : E} (hx : x ∈ U ∩ Λ) (hxPlus : xPlus ∈ T x) :
    infDist xPlus (fixSet T ∩ Λ) ≤ thetaGauge ρ α ε (infDist x (fixSet T ∩ Λ)) ∧
      ‖xPlus - x‖ ≤ √(α * (1 + ε) / (1 - α)) * infDist x (fixSet T ∩ Λ) := by
  obtain ⟨y, hy, hyd⟩ := hcl.exists_infDist_eq_dist hne x
  have hfne := (isPointwiseAlmostAlphaFNEWith_iff.mp (ha y hy)) x hx.1 xPlus hxPlus y
    (mem_fixSet_iff.mp hy.1)
  rw [sub_self, sub_zero, ← dist_eq_norm x y, ← hyd] at hfne
  set t := infDist x (fixSet T ∩ Λ)
  have ht : 0 ≤ t := infDist_nonneg
  have hc : 0 < (1 - α) / α := div_pos (sub_pos.mpr hα.2) hα.1
  have hinv_le : gaugeInv ρ t ≤ ‖xPlus - x‖ := by
    have h1 := (hρ.gaugeInv_le_iff ht infDist_nonneg).mpr (hb x hx)
    have h2 : infDist x (T x) ≤ dist x xPlus := infDist_le_dist_of_mem hxPlus
    rw [dist_comm, dist_eq_norm] at h2; exact h1.trans h2
  have hsq_y : ‖xPlus - y‖ ^ 2 ≤ (1 + ε) * t ^ 2 - ((1 - α) / α) * (gaugeInv ρ t) ^ 2 := by
    have hsq_inv := pow_le_pow_left₀ (hρ.gaugeInv_nonneg ht) hinv_le 2
    nlinarith [mul_le_mul_of_nonneg_left hsq_inv hc.le]
  have htheta : infDist xPlus (fixSet T ∩ Λ) ≤ thetaGauge ρ α ε t :=
    (infDist_le_dist_of_mem hy).trans
      ((dist_eq_norm xPlus y).trans_le (thetaGauge_def ρ α ε t ▸ Real.le_sqrt_of_sq_le hsq_y))
  have hstep : ‖xPlus - x‖ ≤ √(α * (1 + ε) / (1 - α)) * t := by
    have hmul_le : ((1 - α) / α) * ‖xPlus - x‖ ^ 2 ≤ (1 + ε) * t ^ 2 := by
      nlinarith [sq_nonneg ‖xPlus - y‖]
    rcases eq_or_lt_of_le ht with hzero | ht_pos
    · rw [← hzero] at hmul_le ⊢
      have hx0 : ‖xPlus - x‖ = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
      simp [hx0]
    · have h1ε : 0 ≤ 1 + ε := nonneg_of_mul_nonneg_left
        (le_trans (mul_nonneg hc.le (sq_nonneg _)) hmul_le) (sq_pos_of_pos ht_pos)
      have h1α : 0 < 1 - α := sub_pos.mpr hα.2
      have hα0 : 0 < α := hα.1
      have hsq_step : ‖xPlus - x‖ ^ 2 ≤ (√(α * (1 + ε) / (1 - α)) * t) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hα0.le h1ε) h1α.le)]
        have hdiv : ‖xPlus - x‖ ^ 2 ≤ (1 + ε) * t ^ 2 / ((1 - α) / α) :=
          (le_div_iff₀' hc).mpr hmul_le
        have heq : (1 + ε) * t ^ 2 / ((1 - α) / α) = α * (1 + ε) / (1 - α) * t ^ 2 := by
          have ha_ne : α ≠ 0 := hα0.ne'; have h1a_ne : 1 - α ≠ 0 := h1α.ne'; field_simp
        rwa [heq] at hdiv
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) ht)
        (by simpa only [sq] using hsq_step)
  exact ⟨htheta, hstep⟩

private lemma orbit_mem_of_image_subset {X : Type*} {Q : X → Set X} {S : Set X}
    (hQS : SetValuedMap.image Q S ⊆ S) {xSeq : ℕ → X} (hx0 : xSeq 0 ∈ S)
    (hstep : ∀ k, xSeq (k + 1) ∈ Q (xSeq k)) (k : ℕ) : xSeq k ∈ S := by
  induction k with
  | zero => exact hx0
  | succ k ih => exact hQS (SetValuedMap.mem_image_iff.mpr ⟨xSeq k, ih, hstep k⟩)

/-- Local convergence of Fejér monotone `T`-orbits to `fixSet T ∩ Λ` with sublinear rate
`O((thetaGauge ρ α ε)^[k] (infDist (xSeq 0) (fixSet T ∩ Λ)))`. -/
theorem exists_nhdsSet_tendsto_of_sublinearTheta (hTΛ : SetValuedMap.image T Λ ⊆ Λ)
    (hcl : IsClosed (fixSet T ∩ Λ))
    (hU : U ∈ nhdsSet (fixSet T ∩ Λ)) (hα : α ∈ Ioo (0 : ℝ) 1) (hρ : IsGaugeFun ρ)
    (ha : ∀ y ∈ fixSet T ∩ Λ, IsPointwiseAlmostAlphaFNEWith U y α ε T)
    (hb : ∀ x ∈ U ∩ Λ, infDist x (fixSet T ∩ Λ) ≤ ρ (infDist x (T x)))
    (hContr : IsContractionGaugeOn (thetaGauge ρ α ε) tBar)
    (hZero : ∀ t ∈ Ioo 0 tBar, Tendsto (fun k ↦ (thetaGauge ρ α ε)^[k] t) atTop (𝓝 0)) :
    ∃ V ∈ nhdsSet (fixSet T ∩ Λ), ∀ xSeq : ℕ → E,
      xSeq 0 ∈ V ∩ Λ → (∀ k, xSeq (k + 1) ∈ T (xSeq k)) →
      Metric.IsFejerMonotone (fixSet T) xSeq →
      (∀ k, infDist (xSeq (k + 1)) (fixSet T ∩ Λ) ≤
        thetaGauge ρ α ε (infDist (xSeq k) (fixSet T ∩ Λ))) ∧
      ∃ xBar ∈ fixSet T ∩ Λ, Tendsto xSeq atTop (𝓝 xBar) ∧
        (fun k ↦ ‖xSeq k - xBar‖) =O[atTop]
          (fun k ↦ (thetaGauge ρ α ε)^[k] (infDist (xSeq 0) (fixSet T ∩ Λ))) := by
  rcases (fixSet T ∩ Λ).eq_empty_or_nonempty with hEmpty | hne
  · exact ⟨∅, isOpen_empty.mem_nhdsSet.mpr hEmpty.le, fun _ hx0 _ _ ↦ False.elim hx0.1⟩
  classical
  have hex_rad : ∀ y : E, ∃ R > 0, y ∈ fixSet T ∩ Λ → ball y R ⊆ U := fun y ↦ by
    by_cases hy : y ∈ fixSet T ∩ Λ
    · obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (mem_nhdsSet_iff_forall.mp hU y hy)
      exact ⟨R, hR, fun _ ↦ hsub⟩
    · exact ⟨1, zero_lt_one, fun h ↦ False.elim (hy h)⟩
  choose rad hrad_pos hball_sub using hex_rad
  let V : Set E := ⋃ y ∈ fixSet T ∩ Λ, ball y (min (rad y) (tBar / 2))
  have hV_mem : V ∈ nhdsSet (fixSet T ∩ Λ) :=
    (isOpen_biUnion fun y _ ↦ isOpen_ball).mem_nhdsSet.mpr
      fun y hy ↦ mem_biUnion hy (mem_ball_self (lt_min (hrad_pos y) (half_pos hContr.1)))
  refine ⟨V, hV_mem, fun xSeq hx0 hstep hFejer ↦ ?_⟩
  obtain ⟨y₀, hy₀, hx0_ball⟩ := mem_iUnion₂.mp hx0.1
  have hx_mem_Λ : ∀ k, xSeq k ∈ Λ := orbit_mem_of_image_subset hTΛ hx0.2 hstep
  have hx_mem_U : ∀ k, xSeq k ∈ U := fun k ↦ by
    have hdk : dist (xSeq k) y₀ ≤ dist (xSeq 0) y₀ := hFejer.dist_le_of_le hy₀.1 (Nat.zero_le k)
    exact hball_sub y₀ hy₀ (mem_ball.mpr
      (by linarith [mem_ball.mp hx0_ball, min_le_left (rad y₀) (tBar / 2)]))
  have hcontr : ∀ k, infDist (xSeq (k + 1)) (fixSet T ∩ Λ) ≤
      thetaGauge ρ α ε (infDist (xSeq k) (fixSet T ∩ Λ)) := fun k ↦
    (infDist_le_thetaGauge_of_mem hne hcl hα hρ ha hb ⟨hx_mem_U k, hx_mem_Λ k⟩ (hstep k)).1
  set θ := thetaGauge ρ α ε; set t₀ := infDist (xSeq 0) (fixSet T ∩ Λ)
  have ht₀_lt : t₀ < tBar := by
    linarith [infDist_le_dist_of_mem hy₀ (x := xSeq 0), mem_ball.mp hx0_ball,
      min_le_right (rad y₀) (tBar / 2), half_lt_self hContr.1]
  have hdom : ∀ k, infDist (xSeq k) (fixSet T ∩ Λ) ≤ θ^[k] t₀ :=
    hContr.le_iterate_of_step (fun _ ↦ infDist_nonneg) ht₀_lt hcontr
  have hθ_tendsto : Tendsto (fun k ↦ θ^[k] t₀) atTop (𝓝 0) := by
    have ht₀_nn : 0 ≤ t₀ := infDist_nonneg
    rcases eq_or_lt_of_le ht₀_nn with h0 | hpos
    · have hconst : (fun k ↦ θ^[k] t₀) = fun _ ↦ 0 := by
        ext k; rw [← h0, Function.iterate_fixed hContr.2.1]
      rw [hconst]; exact tendsto_const_nhds
    · exact hZero t₀ ⟨hpos, ht₀_lt⟩
  have hinf_zero : Tendsto (fun k ↦ infDist (xSeq k) (fixSet T ∩ Λ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ infDist_nonneg) hdom hθ_tendsto
  obtain ⟨xBar, hxBar_mem, hxBar_lim⟩ :=
    ((hFejer.mono inter_subset_left).exists_mem_and_tendsto_iff_tendsto_infDist_zero hne hcl).mpr
      hinf_zero
  refine ⟨hcontr, xBar, hxBar_mem, hxBar_lim, IsBigO.of_bound 2 (Eventually.of_forall fun k ↦ ?_)⟩
  obtain ⟨pk, hpk_mem, hpk_dist⟩ := hcl.exists_infDist_eq_dist hne (xSeq k)
  have hlim_le : dist xBar pk ≤ dist (xSeq k) pk := by
    refine le_of_tendsto (hxBar_lim.dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop k] with m hm; exact hFejer.dist_le_of_le hpk_mem.1 hm
  have hnorm_le : ‖xSeq k - xBar‖ ≤ 2 * θ^[k] t₀ := by
    calc ‖xSeq k - xBar‖ = dist (xSeq k) xBar := (dist_eq_norm _ _).symm
      _ ≤ dist (xSeq k) pk + dist xBar pk := by rw [dist_comm xBar pk]; exact dist_triangle _ _ _
      _ ≤ 2 * infDist (xSeq k) (fixSet T ∩ Λ) := by rw [← hpk_dist]; linarith
      _ ≤ 2 * θ^[k] t₀ := mul_le_mul_of_nonneg_left (hdom k) zero_le_two
  have hθ_nonneg : 0 ≤ θ^[k] t₀ := (hContr.iterate_mapsTo_Ico k ⟨infDist_nonneg, ht₀_lt⟩).1
  simpa only [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hθ_nonneg] using hnorm_le

/-- Bundled `HasSublinearThetaCond` interface for local convergence of `T`-orbits. -/
theorem exists_nhdsSet_tendsto_of_hasSublinearThetaCond (hTΛ : SetValuedMap.image T Λ ⊆ Λ)
    (hcl : IsClosed (fixSet T ∩ Λ))
    (hU : U ∈ nhdsSet (fixSet T ∩ Λ)) (hα : α ∈ Ioo (0 : ℝ) 1) (hρ : IsGaugeFun ρ)
    (ha : ∀ y ∈ fixSet T ∩ Λ, IsPointwiseAlmostAlphaFNEWith U y α ε T)
    (hb : ∀ x ∈ U ∩ Λ, infDist x (fixSet T ∩ Λ) ≤ ρ (infDist x (T x)))
    (hContr : IsContractionGaugeOn (thetaGauge ρ α ε) tBar)
    (hZero : ∀ t ∈ Ioo 0 tBar, Tendsto (fun k ↦ (thetaGauge ρ α ε)^[k] t) atTop (𝓝 0)) :
    ∃ V ∈ nhdsSet (fixSet T ∩ Λ), ∀ xSeq : ℕ → E,
      xSeq 0 ∈ V ∩ Λ → (∀ k, xSeq (k + 1) ∈ T (xSeq k)) →
      HasSublinearThetaCond (thetaGauge ρ α ε) tBar T xSeq →
      ∃ xBar ∈ fixSet T ∩ Λ, Tendsto xSeq atTop (𝓝 xBar) ∧
        (fun k ↦ ‖xSeq k - xBar‖) =O[atTop]
          (fun k ↦ (thetaGauge ρ α ε)^[k] (infDist (xSeq 0) (fixSet T ∩ Λ))) := by
  obtain ⟨V, hV, hconv⟩ :=
    exists_nhdsSet_tendsto_of_sublinearTheta hTΛ hcl hU hα hρ ha hb hContr hZero
  exact ⟨V, hV, fun xSeq hx0 hstep hSub ↦ (hconv xSeq hx0 hstep hSub.2.2).2⟩

/-- Local convergence of `T`-orbits (without assuming Fejér monotonicity) to `fixSet T ∩ Λ` with
quantitative tail-sum bound and `O(∑' j, (thetaGauge ρ α ε)^[k + j] t₀)` rate under
`HasSummableThetaCond`. -/
theorem exists_nhdsSet_tendsto_of_summableTheta (hTΛ : SetValuedMap.image T Λ ⊆ Λ)
    (hcl : IsClosed (fixSet T ∩ Λ))
    (hU : U ∈ nhdsSet (fixSet T ∩ Λ)) (hα : α ∈ Ioo (0 : ℝ) 1) (hρ : IsGaugeFun ρ)
    (ha : ∀ y ∈ fixSet T ∩ Λ, IsPointwiseAlmostAlphaFNEWith U y α ε T)
    (hb : ∀ x ∈ U ∩ Λ, infDist x (fixSet T ∩ Λ) ≤ ρ (infDist x (T x)))
    (hSumCond : HasSummableThetaCond (thetaGauge ρ α ε) tBar) :
    ∃ V ∈ nhdsSet (fixSet T ∩ Λ), ∀ xSeq : ℕ → E,
      xSeq 0 ∈ V ∩ Λ → (∀ k, xSeq (k + 1) ∈ T (xSeq k)) →
      (∀ k, infDist (xSeq (k + 1)) (fixSet T ∩ Λ) ≤
        thetaGauge ρ α ε (infDist (xSeq k) (fixSet T ∩ Λ))) ∧
      Summable (fun j : ℕ ↦ (thetaGauge ρ α ε)^[j] (infDist (xSeq 0) (fixSet T ∩ Λ))) ∧
      ∃ xBar ∈ fixSet T ∩ Λ, Tendsto xSeq atTop (𝓝 xBar) ∧
        (∀ k, ‖xSeq k - xBar‖ ≤ √(α * (1 + ε) / (1 - α)) *
          ∑' j : ℕ, (thetaGauge ρ α ε)^[k + j] (infDist (xSeq 0) (fixSet T ∩ Λ))) ∧
        (fun k ↦ ‖xSeq k - xBar‖) =O[atTop]
          (fun k ↦ ∑' j : ℕ, (thetaGauge ρ α ε)^[k + j] (infDist (xSeq 0) (fixSet T ∩ Λ))) := by
  rcases (fixSet T ∩ Λ).eq_empty_or_nonempty with hEmpty | hne
  · exact ⟨∅, isOpen_empty.mem_nhdsSet.mpr hEmpty.le, fun _ hx0 _ ↦ False.elim hx0.1⟩
  classical
  obtain ⟨hContr, hSum⟩ := hasSummableThetaCond_iff.mp hSumCond
  set θ := thetaGauge ρ α ε; set C := √(α * (1 + ε) / (1 - α)); set tStar := tBar / 2
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have htStar : tStar ∈ Ioo 0 tBar := ⟨half_pos hContr.1, half_lt_self hContr.1⟩
  have hSum_star : Summable (fun j : ℕ ↦ θ^[j] tStar) :=
    (summable_nat_add_iff 1).mp (hSum tStar htStar)
  have hStar_nn : ∀ j, 0 ≤ θ^[j] tStar := fun j ↦ (hContr.iterate_mem_Ioo htStar j).1.le
  set S : ℕ → ℝ := fun n ↦ ∑' j : ℕ, θ^[n + j] tStar
  have hS_tendsto : Tendsto S atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := ∑' j, θ^[j] tStar)).sub
      hSum_star.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub; refine hsub.congr fun n ↦ ?_
    have heq := hSum_star.sum_add_tsum_nat_add n
    have hcomm : (∑' j : ℕ, θ^[j + n] tStar) = S n := tsum_congr fun j ↦ by rw [Nat.add_comm]
    linarith
  have hCS_tendsto : Tendsto (fun n ↦ (C + 1) * S n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hS_tendsto.const_mul (C + 1)
  have hex_nbhd : ∀ y : E, ∃ δ > 0, ∃ N : ℕ,
      y ∈ fixSet T ∩ Λ → ball y δ ⊆ U ∧ (C + 1) * S N < δ / 2 := fun y ↦ by
    by_cases hy : y ∈ fixSet T ∩ Λ
    · obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_nhdsSet_iff_forall.mp hU y hy)
      obtain ⟨N, hN⟩ := ((tendsto_order.mp hCS_tendsto).2 (δ / 2) (half_pos hδ_pos)).exists
      exact ⟨δ, hδ_pos, N, fun _ ↦ ⟨hball, hN⟩⟩
    · exact ⟨1, zero_lt_one, 0, fun h ↦ False.elim (hy h)⟩
  choose δ hδ_pos idxN hnbhd using hex_nbhd
  let V : Set E := ⋃ y ∈ fixSet T ∩ Λ, ball y (min (δ y / 2) (θ^[idxN y] tStar))
  have hV_mem : V ∈ nhdsSet (fixSet T ∩ Λ) :=
    (isOpen_biUnion fun y _ ↦ isOpen_ball).mem_nhdsSet.mpr fun y hy ↦ mem_biUnion hy
      (mem_ball_self (lt_min (half_pos (hδ_pos y)) (hContr.iterate_mem_Ioo htStar (idxN y)).1))
  refine ⟨V, hV_mem, fun xSeq hx0 hstep ↦ ?_⟩
  obtain ⟨y₀, hy₀, hx0_ball⟩ := mem_iUnion₂.mp hx0.1
  obtain ⟨hball_U, hCS_lt⟩ := hnbhd y₀ hy₀
  have hx_mem_Λ : ∀ k, xSeq k ∈ Λ := orbit_mem_of_image_subset hTΛ hx0.2 hstep
  set t₀ := infDist (xSeq 0) (fixSet T ∩ Λ)
  have ht₀_le_iter : t₀ ≤ θ^[idxN y₀] tStar := (infDist_le_dist_of_mem hy₀).trans
    ((mem_ball.mp hx0_ball).le.trans (min_le_right _ _))
  have hiter_mem : θ^[idxN y₀] tStar ∈ Ico 0 tBar :=
    Ioo_subset_Ico_self (hContr.iterate_mem_Ioo htStar (idxN y₀))
  have ht₀_mem : t₀ ∈ Ico 0 tBar := ⟨infDist_nonneg, ht₀_le_iter.trans_lt hiter_mem.2⟩
  have hθ_dom_star : ∀ j, θ^[j] t₀ ≤ θ^[idxN y₀ + j] tStar := fun j ↦
    (hContr.monotoneOn_iterate_Ico j ht₀_mem hiter_mem ht₀_le_iter).trans_eq
      (by rw [← Function.iterate_add_apply, Nat.add_comm])
  have hsum_shift : Summable (fun j : ℕ ↦ θ^[idxN y₀ + j] tStar) :=
    ((summable_nat_add_iff (idxN y₀)).mpr hSum_star).congr fun j ↦ by rw [Nat.add_comm]
  have hind : ∀ K : ℕ,
      (∀ k < K, infDist (xSeq (k + 1)) (fixSet T ∩ Λ) ≤ θ (infDist (xSeq k) (fixSet T ∩ Λ)) ∧
        ‖xSeq (k + 1) - xSeq k‖ ≤ C * infDist (xSeq k) (fixSet T ∩ Λ)) ∧
      (∀ k ≤ K, infDist (xSeq k) (fixSet T ∩ Λ) ≤ θ^[k] t₀ ∧ dist (xSeq k) y₀ < δ y₀) := by
    intro K; induction K with
    | zero =>
      refine ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      have hd0 : dist (xSeq 0) y₀ < δ y₀ := by
        linarith [mem_ball.mp hx0_ball,
          min_le_left (δ y₀ / 2) (θ^[idxN y₀] tStar), half_lt_self (hδ_pos y₀)]
      exact ⟨le_rfl, hd0⟩
    | succ K ih =>
      have hxK_U : xSeq K ∈ U := hball_U (mem_ball.mpr (ih.2 K le_rfl).2)
      have hone := infDist_le_thetaGauge_of_mem hne hcl hα hρ ha hb ⟨hxK_U, hx_mem_Λ K⟩ (hstep K)
      have hstep_all : ∀ k < K + 1,
          infDist (xSeq (k + 1)) (fixSet T ∩ Λ) ≤ θ (infDist (xSeq k) (fixSet T ∩ Λ)) ∧
          ‖xSeq (k + 1) - xSeq k‖ ≤ C * infDist (xSeq k) (fixSet T ∩ Λ) := fun k hk ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl; exacts [ih.1 k hlt, hone]
      refine ⟨hstep_all, fun k hk ↦ ?_⟩
      rcases Nat.of_le_succ hk with hle | rfl
      · exact ih.2 k hle
      · have hdK_le : infDist (xSeq K) (fixSet T ∩ Λ) ≤ θ^[K] t₀ := (ih.2 K le_rfl).1
        have hθK_mem : θ^[K] t₀ ∈ Ico 0 tBar := hContr.iterate_mapsTo_Ico K ht₀_mem
        have hdK1 : infDist (xSeq (K + 1)) (fixSet T ∩ Λ) ≤ θ^[K + 1] t₀ := by
          rw [Function.iterate_succ_apply']
          exact hone.1.trans (hContr.2.2.1
            (Ico_subset_Icc_self ⟨infDist_nonneg, hdK_le.trans_lt hθK_mem.2⟩)
            (Ico_subset_Icc_self hθK_mem) hdK_le)
        have htel : dist (xSeq 0) (xSeq (K + 1)) ≤ ∑ j ∈ Finset.range (K + 1), C * θ^[j] t₀ := by
          refine dist_le_range_sum_of_dist_le (K + 1) fun {j} hj ↦ ?_
          rw [dist_comm, dist_eq_norm]
          exact ((hstep_all j hj).2).trans
            (mul_le_mul_of_nonneg_left (ih.2 j (Nat.lt_succ_iff.mp hj)).1 hC)
        have hS_nn : 0 ≤ S (idxN y₀) := tsum_nonneg fun j ↦ hStar_nn (idxN y₀ + j)
        have hsum_bound : ∑ j ∈ Finset.range (K + 1), C * θ^[j] t₀ < δ y₀ / 2 := by
          calc ∑ j ∈ Finset.range (K + 1), C * θ^[j] t₀
              = C * ∑ j ∈ Finset.range (K + 1), θ^[j] t₀ := (Finset.mul_sum _ _ _).symm
            _ ≤ C * ∑ j ∈ Finset.range (K + 1), θ^[idxN y₀ + j] tStar :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hθ_dom_star j) hC
            _ ≤ C * S (idxN y₀) := mul_le_mul_of_nonneg_left
                (hsum_shift.sum_le_tsum (Finset.range (K + 1))
                  fun j _ ↦ hStar_nn (idxN y₀ + j)) hC
            _ ≤ (C + 1) * S (idxN y₀) := by rw [add_mul, one_mul]; linarith only [hS_nn]
            _ < δ y₀ / 2 := hCS_lt
        refine ⟨hdK1, ?_⟩
        have hd0_lt : dist (xSeq 0) y₀ < δ y₀ / 2 := by
          linarith [mem_ball.mp hx0_ball, min_le_left (δ y₀ / 2) (θ^[idxN y₀] tStar)]
        have htri := dist_triangle (xSeq (K + 1)) (xSeq 0) y₀
        rw [dist_comm (xSeq (K + 1)) (xSeq 0)] at htri
        linarith
  have hcontr : ∀ k, infDist (xSeq (k + 1)) (fixSet T ∩ Λ) ≤
      θ (infDist (xSeq k) (fixSet T ∩ Λ)) := fun k ↦ ((hind (k + 1)).1 k (Nat.lt_succ_self k)).1
  have hdom : ∀ k, infDist (xSeq k) (fixSet T ∩ Λ) ≤ θ^[k] t₀ := fun k ↦ ((hind k).2 k le_rfl).1
  have hstep_norm : ∀ k, dist (xSeq k) (xSeq (k + 1)) ≤ C * θ^[k] t₀ := fun k ↦ by
    rw [dist_comm, dist_eq_norm]
    exact (((hind (k + 1)).1 k (Nat.lt_succ_self k)).2).trans
      (mul_le_mul_of_nonneg_left (hdom k) hC)
  have hθ_nn : ∀ j, 0 ≤ θ^[j] t₀ := fun j ↦ (hContr.iterate_mapsTo_Ico j ht₀_mem).1
  have hSum_t0 : Summable (fun j : ℕ ↦ θ^[j] t₀) :=
    Summable.of_nonneg_of_le hθ_nn hθ_dom_star hsum_shift
  obtain ⟨xBar, hxBar_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable (fun k ↦ C * θ^[k] t₀) hstep_norm (hSum_t0.mul_left C))
  have hinf_zero := squeeze_zero (fun _ ↦ infDist_nonneg) hdom hSum_t0.tendsto_atTop_zero
  have hinf_lim := ((continuous_infDist_pt (fixSet T ∩ Λ)).tendsto xBar).comp hxBar_lim
  have hxBar_mem : xBar ∈ fixSet T ∩ Λ :=
    (hcl.mem_iff_infDist_zero hne).mpr (tendsto_nhds_unique hinf_lim hinf_zero)
  have hbound : ∀ k, ‖xSeq k - xBar‖ ≤ C * ∑' j : ℕ, θ^[k + j] t₀ := fun k ↦ by
    have hd := dist_le_tsum_of_dist_le_of_tendsto (fun n ↦ C * θ^[n] t₀) hstep_norm
      (hSum_t0.mul_left C) hxBar_lim k
    rwa [dist_eq_norm, tsum_mul_left] at hd
  refine ⟨hcontr, hSum_t0, xBar, hxBar_mem, hxBar_lim, hbound,
    IsBigO.of_bound C (Eventually.of_forall fun k ↦ ?_)⟩
  have htsum_nn : 0 ≤ ∑' j : ℕ, θ^[k + j] t₀ := tsum_nonneg fun j ↦ hθ_nn (k + j)
  simpa only [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg htsum_nn] using hbound k
end MetricSubregConvergence

/-! ### Compiling errata disproof for metric subregularity convergence -/

section ErrataDisproofs
private lemma norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]

/-- Disproof of convergence to `fixSet T ∩ Λ` when `IsClosed (fixSet T ∩ Λ)` is omitted: for every
`V ∈ nhdsSet (fixSet T)` and `δ > 0`, there is a Fejér monotone `T`-orbit starting in `V ∩ Λ` with
`infDist (xSeq 0) (fixSet T ∩ Λ) < δ` converging to `0 ∉ fixSet T ∩ Λ`. -/
theorem not_metric_subreg_convergence_of_not_isClosed_fixSet_inter :
    ∃ (T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (Λ : Set (EuclideanSpace ℝ (Fin 2))),
      SetValuedMap.image T Λ ⊆ Λ ∧
      (fixSet T).Nonempty ∧ IsClosed (fixSet T) ∧ (fixSet T ∩ Λ).Nonempty ∧
      (∀ y ∈ fixSet T ∩ Λ, IsPointwiseAlmostAlphaFNEWith univ y (1 / 2) 0 T) ∧
      (∀ x ∈ Λ, infDist x (fixSet T ∩ Λ) ≤ 2 * infDist x (T x)) ∧
      HasSummableThetaCond (thetaGauge (fun t ↦ 2 * t) (1 / 2) 0) 1 ∧
      ∀ V ∈ nhdsSet (fixSet T), ∀ δ > 0, ∃ xSeq : ℕ → EuclideanSpace ℝ (Fin 2),
        xSeq 0 ∈ V ∩ Λ ∧ infDist (xSeq 0) (fixSet T ∩ Λ) < δ ∧
        (∀ k, xSeq (k + 1) ∈ T (xSeq k)) ∧ Metric.IsFejerMonotone (fixSet T) xSeq ∧
        Tendsto xSeq atTop (𝓝 0) ∧ ¬ ∃ xBar ∈ fixSet T ∩ Λ, Tendsto xSeq atTop (𝓝 xBar) := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 0, x 1 / 2]
  let T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := fun x ↦ {f x}
  let Λ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 0 < x 0 ∧ x 1 = 0} ∪ {x | x 0 = 0 ∧ 0 < x 1}
  have hf0 : ∀ x, (f x) 0 = x 0 := fun _ ↦ rfl
  have hf1 : ∀ x, (f x) 1 = x 1 / 2 := fun _ ↦ rfl
  have hfix : fixSet T = {x | x 1 = 0} := by
    ext x; simp only [mem_fixSet_iff, T, mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun hx1 ↦ ?_⟩
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx; rw [hf1] at h1; linarith
    · ext i; fin_cases i; exacts [(hf0 x).symm, by simp [hf1, hx1]]
  have hinter : fixSet T ∩ Λ = {x | 0 < x 0 ∧ x 1 = 0} := by
    rw [hfix]; ext x; simp only [mem_inter_iff, Λ, mem_union, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun hr ↦ False.elim (by linarith [hr.2]), fun h ↦ ⟨h.2, Or.inl h⟩⟩
  have hTΛ : SetValuedMap.image T Λ ⊆ Λ := by
    intro y hy; obtain ⟨x, hx, hyT⟩ := SetValuedMap.mem_image_iff.mp hy
    rw [mem_singleton_iff] at hyT; subst hyT
    rcases hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · exact Or.inl ⟨by simpa [hf0] using hx0, by simp [hf1, hx1]⟩
    · exact Or.inr ⟨by simp [hf0, hx0], by rw [hf1]; positivity⟩
  have hfix_cl : IsClosed (fixSet T) :=
    hfix ▸ isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hinter_ne : (fixSet T ∩ Λ).Nonempty :=
    ⟨WithLp.toLp 2 ![1, 0], by rw [hinter]; exact ⟨zero_lt_one, rfl⟩⟩
  have hfne : ∀ y ∈ fixSet T ∩ Λ, IsPointwiseAlmostAlphaFNEWith univ y (1 / 2) 0 T := by
    intro y hy; rw [isPointwiseAlmostAlphaFNEWith_iff]; rintro x - xPlus hxPlus yPlus hyPlus
    rw [mem_singleton_iff] at hxPlus hyPlus; subst hxPlus hyPlus
    have hy1 : y 1 = 0 := (hinter ▸ hy).2
    have hcoeff : ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 := by norm_num
    rw [hcoeff, one_mul, add_zero, one_mul, norm_sq_fin_two, norm_sq_fin_two, norm_sq_fin_two]
    simp only [PiLp.sub_apply, hf0, hf1, hy1]; nlinarith [sq_nonneg (x 1)]
  have hbound_inf : ∀ c > 0, infDist (WithLp.toLp 2 ![0, c]) (fixSet T ∩ Λ) ≤ c := fun c hc ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε, 0]
    have hz : z ∈ fixSet T ∩ Λ := by rw [hinter]; exact ⟨hε, rfl⟩
    refine (infDist_le_dist_of_mem hz).trans ?_; rw [dist_eq_norm]
    have hsq : ‖WithLp.toLp 2 ![0, c] - z‖ ^ 2 ≤ (c + ε) ^ 2 := by
      rw [norm_sq_fin_two]; change ((0 : ℝ) - ε) ^ 2 + (c - 0) ^ 2 ≤ (c + ε) ^ 2; nlinarith
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
  have hmsr : ∀ x ∈ Λ, infDist x (fixSet T ∩ Λ) ≤ 2 * infDist x (T x) := fun x hx ↦ by
    rcases hx with hleft | ⟨hx0, hx1⟩
    · have hx_mem : x ∈ fixSet T ∩ Λ := by rwa [hinter]
      rw [infDist_zero_of_mem hx_mem]; exact mul_nonneg zero_le_two infDist_nonneg
    · have hx_eq : x = WithLp.toLp 2 ![0, x 1] := by ext i; fin_cases i; exacts [hx0, rfl]
      have hdist_Tx : infDist x (T x) = x 1 / 2 := by
        rw [infDist_singleton, dist_eq_norm]
        have hsq : ‖x - f x‖ ^ 2 = (x 1 / 2) ^ 2 := by
          rw [norm_sq_fin_two]; simp only [PiLp.sub_apply, hf0, hf1]; ring
        have hnn : 0 ≤ x 1 / 2 := by positivity
        nlinarith [norm_nonneg (x - f x)]
      rw [hdist_Tx, show 2 * (x 1 / 2) = x 1 by ring, hx_eq]; exact hbound_inf (x 1) hx1
  have hsum : HasSummableThetaCond (thetaGauge (fun t ↦ 2 * t) (1 / 2) 0) 1 := by
    refine hasSummableThetaCond_linear zero_lt_two zero_lt_one ?_
    have hval : 1 + (0 : ℝ) - (1 - 1 / 2) / ((1 / 2) * (2 : ℝ) ^ 2) = 3 / 4 := by norm_num
    rw [hval, mem_Ioo, Real.sqrt_pos]
    exact ⟨by norm_num, (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)⟩
  refine ⟨T, Λ, hTΛ, ⟨0, by simp [hfix]⟩, hfix_cl, hinter_ne, hfne, hmsr, hsum, fun V hV δ hδ ↦ ?_⟩
  obtain ⟨r, hr_pos, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_nhdsSet_iff_forall.mp hV 0 (by simp [hfix]))
  let η : ℝ := min (r / 2) (δ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hr_pos) (half_pos hδ)
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![0, η / 2 ^ k]
  have hxSeq_norm : ∀ k, ‖xSeq k‖ = η / 2 ^ k := fun k ↦ by
    have hnn : 0 ≤ η / 2 ^ k := by positivity
    have hsq : ‖xSeq k‖ ^ 2 = (η / 2 ^ k) ^ 2 := by
      rw [norm_sq_fin_two]; change (0 : ℝ) ^ 2 + (η / 2 ^ k) ^ 2 = _; ring
    nlinarith [norm_nonneg (xSeq k)]
  have hx0_V : xSeq 0 ∈ V := hball (by
    rw [mem_ball_zero_iff, hxSeq_norm 0, pow_zero, div_one]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos))
  have hx0_inf : infDist (xSeq 0) (fixSet T ∩ Λ) < δ := by
    have hx0_eq : xSeq 0 = WithLp.toLp 2 ![0, η] := by ext i; fin_cases i <;> simp [xSeq]
    rw [hx0_eq]
    exact (hbound_inf η hη_pos).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
  have hstep : ∀ k, xSeq (k + 1) ∈ T (xSeq k) := fun k ↦ by
    rw [mem_singleton_iff]; ext i; fin_cases i
    · rfl
    · change η / 2 ^ (k + 1) = (η / 2 ^ k) / 2; rw [div_div, ← pow_succ]
  have hFejer : Metric.IsFejerMonotone (fixSet T) xSeq := by
    rw [Metric.isFejerMonotone_iff]; intro z hz k
    have hz1 : z 1 = 0 := by rwa [hfix, Set.mem_ofPred_eq] at hz
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖xSeq (k + 1) - z‖ ^ 2 ≤ ‖xSeq k - z‖ ^ 2 := by
      rw [norm_sq_fin_two, norm_sq_fin_two]
      have hle : η / 2 ^ (k + 1) ≤ η / 2 ^ k := by
        rw [pow_succ, ← div_div]; have hnn : 0 ≤ η / 2 ^ k := by positivity
        linarith
      have hpow := pow_le_pow_left₀ (by positivity) hle 2
      change (0 - z 0) ^ 2 + (η / 2 ^ (k + 1) - z 1) ^ 2 ≤
        (0 - z 0) ^ 2 + (η / 2 ^ k - z 1) ^ 2
      rw [hz1, sub_zero, sub_zero]; linarith
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)
  have hlim0 : Tendsto xSeq atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have heq : (fun k ↦ ‖xSeq k - 0‖) = fun k ↦ η * (1 / 2 : ℝ) ^ k := by
      ext k; rw [sub_zero, hxSeq_norm k, div_eq_mul_inv, ← inv_pow, one_div]
    rw [heq]; simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul η
  refine ⟨xSeq, ⟨hx0_V, Or.inr ⟨rfl, by simp [xSeq, hη_pos]⟩⟩, hx0_inf, hstep, hFejer, hlim0, ?_⟩
  rintro ⟨xBar, hxBar_mem, hxBar_lim⟩
  rw [tendsto_nhds_unique hxBar_lim hlim0, hinter] at hxBar_mem; exact lt_irrefl 0 hxBar_mem.1
end ErrataDisproofs

/-! ### Local R-linear convergence under linear metric subregularity -/

section LinearMetricSubregConvergence
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
variable {T : E → Set E} {Λ U₀ : Set E} {α κ : ℝ}

/-- Local R-linear convergence with explicit violation `ε > 0` when
`0 < 1 + ε - (1 - α) / (κ ^ 2 * α)` and `ε < (1 - α) / (κ ^ 2 * α)`. -/
theorem exists_nhdsSet_rLinear_convergence_of_eps {Uε : Set E} {ε : ℝ}
    (hTΛ : SetValuedMap.image T Λ ⊆ Λ)
    (hcl : IsClosed (fixSet T ∩ Λ)) (hα : α ∈ Ioo (0 : ℝ) 1) (hκ : 0 < κ)
    (hU₀ : U₀ ∈ nhdsSet (fixSet T ∩ Λ))
    (hb : ∀ x ∈ U₀ ∩ Λ, infDist x (fixSet T ∩ Λ) ≤ κ * infDist x (T x))
    (hUε : Uε ∈ nhdsSet (fixSet T ∩ Λ))
    (ha : ∀ y ∈ fixSet T ∩ Λ, IsPointwiseAlmostAlphaFNEWith Uε y α ε T)
    (hpos : 0 < 1 + ε - (1 - α) / (κ ^ 2 * α)) (hεLt : ε < (1 - α) / (κ ^ 2 * α)) :
    ∃ cBar ∈ Ioo (0 : ℝ) 1, cBar = √(1 + ε - (1 - α) / (κ ^ 2 * α)) ∧
      ∃ V ∈ nhdsSet (fixSet T ∩ Λ), ∀ xSeq : ℕ → E,
        xSeq 0 ∈ V ∩ Λ → (∀ k, xSeq (k + 1) ∈ T (xSeq k)) →
        (∀ k, infDist (xSeq (k + 1)) (fixSet T ∩ Λ) ≤ cBar * infDist (xSeq k) (fixSet T ∩ Λ)) ∧
        ∃ xBar ∈ fixSet T ∩ Λ, Tendsto xSeq atTop (𝓝 xBar) ∧
          (∃ C ≥ 0, ∀ k, ‖xSeq k - xBar‖ ≤ C * cBar ^ k) ∧
          (fun k ↦ ‖xSeq k - xBar‖) =O[atTop] (fun k ↦ cBar ^ k) := by
  set cBar := √(1 + ε - (1 - α) / (κ ^ 2 * α))
  have hcomm : α * κ ^ 2 = κ ^ 2 * α := mul_comm α (κ ^ 2)
  have hcBar_mem : cBar ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hpos, (Real.sqrt_lt' zero_lt_one).mpr (by linarith)⟩
  have hγ_mem : √(1 + ε - (1 - α) / (α * κ ^ 2)) ∈ Ioo (0 : ℝ) 1 := by rwa [hcomm]
  obtain ⟨V, hV, haux⟩ := exists_nhdsSet_tendsto_of_summableTheta hTΛ hcl
    (Filter.inter_mem hU₀ hUε) hα (isGaugeFun_mul_left hκ)
    (fun y hy ↦ (ha y hy).mono_set inter_subset_right) (fun x hx ↦ hb x ⟨hx.1.1, hx.2⟩)
    (hasSummableThetaCond_linear hκ zero_lt_one hγ_mem)
  refine ⟨cBar, hcBar_mem, rfl, V, hV, fun xSeq hx0 hstep ↦ ?_⟩
  obtain ⟨hcontr, -, xBar, hxBar_mem, hxBar_lim, hbound, -⟩ := haux xSeq hx0 hstep
  have hcontr_lin : ∀ k, infDist (xSeq (k + 1)) (fixSet T ∩ Λ) ≤
      cBar * infDist (xSeq k) (fixSet T ∩ Λ) := fun k ↦ by
    have h1 := hcontr k; rwa [thetaGauge_linear hκ infDist_nonneg, hcomm] at h1
  set t₀ := infDist (xSeq 0) (fixSet T ∩ Λ)
  set C₀ := √(α * (1 + ε) / (1 - α)) * t₀ / (1 - cBar)
  have hC₀_nn : 0 ≤ C₀ :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) infDist_nonneg) (sub_nonneg.mpr hcBar_mem.2.le)
  have hnorm_le : ∀ k, ‖xSeq k - xBar‖ ≤ C₀ * cBar ^ k := fun k ↦ by
    have htsum_eq : (∑' j : ℕ, (thetaGauge (fun s ↦ κ * s) α ε)^[k + j] t₀) =
        (t₀ / (1 - cBar)) * cBar ^ k := by
      have hfun : (fun j : ℕ ↦ (thetaGauge (fun s ↦ κ * s) α ε)^[k + j] t₀) =
          fun j : ℕ ↦ (t₀ * cBar ^ k) * cBar ^ j := by
        ext j; rw [iterate_thetaGauge_linear hκ infDist_nonneg (k + j), hcomm, pow_add]; ring
      rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hcBar_mem.1.le hcBar_mem.2]; ring
    calc ‖xSeq k - xBar‖ ≤ √(α * (1 + ε) / (1 - α)) *
            ∑' j : ℕ, (thetaGauge (fun s ↦ κ * s) α ε)^[k + j] t₀ := hbound k
      _ = C₀ * cBar ^ k := by rw [htsum_eq]; dsimp only [C₀]; ring
  refine ⟨hcontr_lin, xBar, hxBar_mem, hxBar_lim, ⟨C₀, hC₀_nn, hnorm_le⟩,
    IsBigO.of_bound C₀ (Eventually.of_forall fun k ↦ ?_)⟩
  simpa only [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (pow_nonneg hcBar_mem.1.le k)] using hnorm_le k

/-- Unconditional local R-linear convergence under linear metric subregularity with arbitrary
`0 < κ` and arbitrarily small pointwise almost `α`-firm nonexpansiveness violation. -/
theorem exists_nhdsSet_rLinear_convergence
    (hTΛ : SetValuedMap.image T Λ ⊆ Λ)
    (hcl : IsClosed (fixSet T ∩ Λ)) (hα : α ∈ Ioo (0 : ℝ) 1) (hκ : 0 < κ)
    (hU₀ : U₀ ∈ nhdsSet (fixSet T ∩ Λ))
    (hb : ∀ x ∈ U₀ ∩ Λ, infDist x (fixSet T ∩ Λ) ≤ κ * infDist x (T x))
    (ha : ∀ ε > 0, ∃ Uε ∈ nhdsSet (fixSet T ∩ Λ),
      ∀ y ∈ fixSet T ∩ Λ, IsPointwiseAlmostAlphaFNEWith Uε y α ε T) :
    ∃ κ' ≥ κ, ∃ ε > 0, ∃ cBar ∈ Ioo (0 : ℝ) 1, cBar = √(1 + ε - (1 - α) / (κ' ^ 2 * α)) ∧
      ∃ V ∈ nhdsSet (fixSet T ∩ Λ), ∀ xSeq : ℕ → E,
        xSeq 0 ∈ V ∩ Λ → (∀ k, xSeq (k + 1) ∈ T (xSeq k)) →
        (∀ k, infDist (xSeq (k + 1)) (fixSet T ∩ Λ) ≤ cBar * infDist (xSeq k) (fixSet T ∩ Λ)) ∧
        ∃ xBar ∈ fixSet T ∩ Λ, Tendsto xSeq atTop (𝓝 xBar) ∧
          (∃ C ≥ 0, ∀ k, ‖xSeq k - xBar‖ ≤ C * cBar ^ k) ∧
          (fun k ↦ ‖xSeq k - xBar‖) =O[atTop] (fun k ↦ cBar ^ k) := by
  let κ' : ℝ := max κ (√((1 - α) / α) + 1)
  have hκ_le : κ ≤ κ' := le_max_left _ _; have hκ'_pos : 0 < κ' := hκ.trans_le hκ_le
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2; have hα0 : 0 < α := hα.1
  have hsqrt_lt : √((1 - α) / α) < κ' := (lt_add_one _).trans_le (le_max_right _ _)
  have hdiv_lt_sq : (1 - α) / α < κ' ^ 2 := by
    have hsq := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (div_pos h1α hα0).le] at hsq
  set q := (1 - α) / (κ' ^ 2 * α)
  have hq_pos : 0 < q := div_pos h1α (mul_pos (sq_pos_of_pos hκ'_pos) hα0)
  have hq_lt_one : q < 1 :=
    (div_lt_one (mul_pos (sq_pos_of_pos hκ'_pos) hα0)).mpr ((div_lt_iff₀ hα0).mp hdiv_lt_sq)
  obtain ⟨Uε, hUε, ha_ε⟩ := ha (q / 2) (half_pos hq_pos)
  have hb' : ∀ x ∈ U₀ ∩ Λ, infDist x (fixSet T ∩ Λ) ≤ κ' * infDist x (T x) := fun x hx ↦
    (hb x hx).trans (mul_le_mul_of_nonneg_right hκ_le infDist_nonneg)
  have hpos : 0 < 1 + q / 2 - (1 - α) / (κ' ^ 2 * α) := by change 0 < 1 + q / 2 - q; linarith
  exact ⟨κ', hκ_le, q / 2, half_pos hq_pos, exists_nhdsSet_rLinear_convergence_of_eps hTΛ hcl
    hα hκ'_pos hU₀ hb' hUε ha_ε hpos (half_lt_self hq_pos)⟩

/-- Neighborhood-of-`fixSet T` formulation of local R-linear convergence when both `fixSet T` and
`Λ` are closed: the basin `V` belongs to `nhdsSet (fixSet T)`. -/
theorem exists_nhdsSet_fixSet_rLinear_convergence
    (hTΛ : SetValuedMap.image T Λ ⊆ Λ)
    (hFix_cl : IsClosed (fixSet T)) (hΛClosed : IsClosed Λ)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hκ : 0 < κ) (hU₀ : U₀ ∈ nhdsSet (fixSet T))
    (hb : ∀ x ∈ U₀ ∩ Λ, infDist x (fixSet T ∩ Λ) ≤ κ * infDist x (T x))
    (ha : ∀ ε > 0, ∃ Uε ∈ nhdsSet (fixSet T),
      ∀ y ∈ fixSet T ∩ Λ, IsPointwiseAlmostAlphaFNEWith Uε y α ε T) :
    ∃ κ' ≥ κ, ∃ ε > 0, ∃ cBar ∈ Ioo (0 : ℝ) 1, cBar = √(1 + ε - (1 - α) / (κ' ^ 2 * α)) ∧
      ∃ V ∈ nhdsSet (fixSet T), ∀ xSeq : ℕ → E,
        xSeq 0 ∈ V ∩ Λ → (∀ k, xSeq (k + 1) ∈ T (xSeq k)) →
        (∀ k, infDist (xSeq (k + 1)) (fixSet T ∩ Λ) ≤ cBar * infDist (xSeq k) (fixSet T ∩ Λ)) ∧
        ∃ xBar ∈ fixSet T ∩ Λ, Tendsto xSeq atTop (𝓝 xBar) ∧
          (∃ C ≥ 0, ∀ k, ‖xSeq k - xBar‖ ≤ C * cBar ^ k) ∧
          (fun k ↦ ‖xSeq k - xBar‖) =O[atTop] (fun k ↦ cBar ^ k) := by
  obtain ⟨κ', hκ', ε, hε, cBar, hcBar, hcBar_eq, V₀, hV₀, hconv⟩ :=
    exists_nhdsSet_rLinear_convergence hTΛ (hFix_cl.inter hΛClosed) hα hκ
      (nhdsSet_mono inter_subset_left hU₀) hb fun δ hδ ↦
      let ⟨Uδ, hUδ, haδ⟩ := ha δ hδ; ⟨Uδ, nhdsSet_mono inter_subset_left hUδ, haδ⟩
  let V : Set E := interior V₀ ∪ Λᶜ
  have hV_nhds : V ∈ nhdsSet (fixSet T) := by
    refine (isOpen_interior.union hΛClosed.isOpen_compl).mem_nhdsSet.mpr fun y hy ↦ ?_
    by_cases hyΛ : y ∈ Λ
    · exact Or.inl (subset_interior_iff_mem_nhdsSet.mpr hV₀ ⟨hy, hyΛ⟩)
    · exact Or.inr hyΛ
  refine ⟨κ', hκ', ε, hε, cBar, hcBar, hcBar_eq, V, hV_nhds, fun xSeq hx0 hstep ↦ ?_⟩
  exact hx0.1.elim (fun hin ↦ hconv xSeq ⟨interior_subset hin, hx0.2⟩ hstep)
    fun hcompl ↦ False.elim (hcompl hx0.2)
end LinearMetricSubregConvergence
end Papers.arxiv_2502_12285
