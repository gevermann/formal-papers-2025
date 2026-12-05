module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.OperatorCalculus
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Analytic Helpers for Radial Operators and Characteristic Exponents

Provides the analytic toolkit supporting radial operator representations and characteristic
exponent root characterizations:

* `Papers.«arxiv-2501.08657».symm_second_diff_le`,
  `Papers.«arxiv-2501.08657».rpow_one_add_symm_diff_le`,
  `Papers.«arxiv-2501.08657».rpow_le_rpow_add_rpow`: symmetrized second-order mean-value and
  power-sum estimates.
* `Papers.«arxiv-2501.08657».neg_log_le_inv_mul_rpow_neg`,
  `Papers.«arxiv-2501.08657».abs_log_le_rpow_add_inv_rpow`,
  `Papers.«arxiv-2501.08657».abs_log_le_four_mul_abs_sub_one`: quantitative logarithmic bounds.
* `Papers.«arxiv-2501.08657».integral_Ioo_eq_sub_of_hasDerivAt_of_tendsto`,
  `Papers.«arxiv-2501.08657».integral_Ioi_eq_sub_of_hasDerivAt_of_tendsto`,
  `Papers.«arxiv-2501.08657».integral_Ioi_rpow_sub_two_eq_zero`: improper fundamental theorem of
  calculus helpers and the unified vanishing power-difference integral for `0 < α < 2`.
* `Papers.«arxiv-2501.08657».seriesIntegralJ`,
  `Papers.«arxiv-2501.08657».seriesIntegralJ_def`,
  `Papers.«arxiv-2501.08657».integrableOn_seriesIntegralJ`,
  `Papers.«arxiv-2501.08657».seriesIntegralJ_one_half`,
  `Papers.«arxiv-2501.08657».seriesIntegralJ_strictMonoOn`,
  `Papers.«arxiv-2501.08657».seriesIntegralJ_neg_of_lt_half`,
  `Papers.«arxiv-2501.08657».seriesIntegralJ_nonneg_of_half_le`: logarithmic principal-value
  integral $J(s)$ and its sign and monotonicity on $(0, 1)$.
* `Papers.«arxiv-2501.08657».strictConvexOn_zero_root_unique`,
  `Papers.«arxiv-2501.08657».exists_root_of_strictConvexOn`,
  `Papers.«arxiv-2501.08657».exists_neg_of_hasDerivAt_neg`,
  `Papers.«arxiv-2501.08657».pos_of_strictConvexOn_deriv_nonneg`: existence, uniqueness, and sign
  characterization of positive roots of strictly convex functions vanishing at `0`.

All results are proved under standard Lean axioms.

## Source correspondence

Supports `arXiv:2501.08657` (`main.tex`): radial representations (`\eqref{301224eq1}`–
`\eqref{301224eq3}`, `\eqref{3110eq1}`), Section 3.3 (`\eqref{811eq1}`, `\eqref{811eq2}`), and
Section 4.2 (`\eqref{0801eq2}`, `\eqref{0701peq1}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Analytic helpers -/

section Helpers

private lemma contDiffAt_deriv_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (deriv f) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  have heq : deriv f = fun t ↦ fderiv ℝ f t 1 := by
    ext t; exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ)).symm
  rw [heq]; exact hd.clm_apply contDiffAt_const

private lemma continuousAt_deriv2_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (deriv (deriv f)) x := by
  have hd : ContDiffAt ℝ 0 (fderiv ℝ (deriv f)) x :=
    (contDiffAt_deriv_of_two hf).fderiv_right (m := 0) (by norm_num)
  have heq : deriv (deriv f) = fun t ↦ fderiv ℝ (deriv f) t 1 := by
    ext t; exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ)).symm
  rw [heq]; exact (hd.clm_apply contDiffAt_const).continuousAt

/-- Symmetrized second-order mean-value estimate on `[-a, a]`. -/
lemma symm_second_diff_le {h h' h'' : ℝ → ℝ} {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hh' : ∀ t ∈ Icc (-a) a, HasDerivAt h (h' t) t)
    (hh'' : ∀ t ∈ Icc (-a) a, HasDerivAt h' (h'' t) t)
    (hbd : ∀ t ∈ Icc (-a) a, |h'' t| ≤ M) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτa : τ ≤ a) :
    |h τ + h (-τ) - 2 * h 0| ≤ 2 * M * τ ^ 2 := by
  let Q : ℝ → ℝ := fun t ↦ h t + h (-t) - 2 * h 0
  let Q' : ℝ → ℝ := fun t ↦ h' t - h' (-t)
  have hQdiff : ∀ t ∈ Icc 0 τ, HasDerivWithinAt Q (Q' t) (Icc 0 τ) t := fun t ht ↦ by
    have ht1 : t ∈ Icc (-a) a := ⟨by linarith [ht.1, ha], ht.2.trans hτa⟩
    have ht2 : -t ∈ Icc (-a) a := ⟨by linarith [ht.2, hτa], by linarith [ht.1, ha]⟩
    have d2 : HasDerivAt (fun u : ℝ ↦ h (-u)) (-h' (-t)) t :=
      ((hh' (-t) ht2).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    exact (((hh' t ht1).add d2).sub_const (2 * h 0)).congr_deriv (by dsimp [Q']; ring)
      |>.hasDerivWithinAt
  have hQ'bd : ∀ t ∈ Icc 0 τ, ‖Q' t‖ ≤ 2 * M * τ := fun t ht ↦ by
    have hmv := (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hh'' u hu).hasDerivWithinAt)
      (fun u hu ↦ by simpa [Real.norm_eq_abs] using hbd u hu)
      (⟨by linarith [ht.2, hτa], by linarith [ht.1, ha]⟩ : -t ∈ Icc (-a) a)
      (⟨by linarith [ht.1, ha], ht.2.trans hτa⟩ : t ∈ Icc (-a) a)
    have hdist : ‖t - (-t)‖ ≤ 2 * τ := by
      rw [sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    calc ‖Q' t‖ = ‖h' t - h' (-t)‖ := rfl
      _ ≤ M * ‖t - (-t)‖ := hmv
      _ ≤ M * (2 * τ) := mul_le_mul_of_nonneg_left hdist hM
      _ = 2 * M * τ := by ring
  have hmvQ := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le
    hQdiff hQ'bd (left_mem_Icc.mpr hτ₀) (right_mem_Icc.mpr hτ₀)
  have hQ0 : Q 0 = 0 := by simp [Q]; ring
  rw [hQ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg hτ₀] at hmvQ
  calc |h τ + h (-τ) - 2 * h 0| = |Q τ| := rfl
    _ ≤ 2 * M * τ * τ := hmvQ
    _ = 2 * M * τ ^ 2 := by ring

lemma rpow_one_add_symm_diff_le (β : ℝ) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτh : τ ≤ 1 / 2) :
    |(1 + τ) ^ β + (1 - τ) ^ β - 2| ≤
      2 * (|β * (β - 1)| * max (2 ^ (2 - β)) (2 ^ (β - 2))) * τ ^ 2 := by
  let M : ℝ := |β * (β - 1)| * max (2 ^ (2 - β)) (2 ^ (β - 2))
  have hle : |(1 + τ) ^ β + (1 + -τ) ^ β - 2 * (1 + 0) ^ β| ≤ 2 * M * τ ^ 2 := by
    refine symm_second_diff_le (h := fun t ↦ (1 + t) ^ β)
      (h' := fun t ↦ β * (1 + t) ^ (β - 1))
      (h'' := fun t ↦ β * (β - 1) * (1 + t) ^ (β - 2))
      (a := 1 / 2) (M := M) (by norm_num) (by positivity)
      (fun t ht ↦ by
        have ht0 : 1 + t ≠ 0 := by linarith [ht.1]
        exact (((hasDerivAt_id' t).const_add 1).rpow_const (Or.inl ht0)).congr_deriv (by ring))
      (fun t ht ↦ by
        have ht0 : 1 + t ≠ 0 := by linarith [ht.1]
        refine ((((hasDerivAt_id' t).const_add 1).rpow_const
          (Or.inl ht0)).const_mul β).congr_deriv ?_
        rw [show β - 1 - 1 = β - 2 by ring]; ring)
      (fun t ht ↦ ?_) hτ₀ hτh
    have ht1 : 1 / 2 ≤ 1 + t := by linarith [ht.1]
    have ht2 : 1 + t ≤ 2 := by linarith [ht.2]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases le_or_gt (β - 2) 0 with hb | hb
    · have h1 : (1 + t) ^ (β - 2) ≤ (1 / 2 : ℝ) ^ (β - 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) ht1 hb
      have h2 : (1 / 2 : ℝ) ^ (β - 2) = 2 ^ (2 - β) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
      exact (h1.trans_eq h2).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (by positivity) ht2 hb.le).trans (le_max_right _ _)
  simpa [sub_eq_add_neg, M] using hle

lemma rpow_le_rpow_add_rpow {a γ₁ γ γ₂ : ℝ} (ha : 0 < a) (h₁ : γ₁ ≤ γ) (h₂ : γ ≤ γ₂) :
    a ^ γ ≤ a ^ γ₁ + a ^ γ₂ := by
  rcases le_total 1 a with ha1 | ha1
  · exact (Real.rpow_le_rpow_of_exponent_le ha1 h₂).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg ha.le _))
  · exact (Real.rpow_le_rpow_of_exponent_ge ha ha1 h₁).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg ha.le _))

lemma neg_log_le_inv_mul_rpow_neg {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    -Real.log x ≤ a⁻¹ * x ^ (-a) := by
  have hlog : Real.log ((x⁻¹) ^ a) ≤ (x⁻¹) ^ a :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.2 hx) a)).trans (by linarith)
  have heq : -Real.log x = a⁻¹ * Real.log ((x⁻¹) ^ a) := by
    rw [Real.log_rpow (inv_pos.2 hx), Real.log_inv]; field_simp [ha.ne']
  have hpow : (x⁻¹) ^ a = x ^ (-a) := by
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
  rw [heq, hpow]
  exact mul_le_mul_of_nonneg_left (hpow ▸ hlog) (inv_pos.2 ha).le

lemma abs_log_le_rpow_add_inv_rpow {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    |Real.log x| ≤ a⁻¹ * (x ^ a + x ^ (-a)) := by
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [abs_of_nonneg (Real.log_nonneg hx1)]
    have h1 : Real.log (x ^ a) ≤ x ^ a :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)).trans (by linarith)
    have heq : Real.log x = a⁻¹ * Real.log (x ^ a) := by
      rw [Real.log_rpow hx]; field_simp [ha.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left (h1.trans (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _)))
      (inv_pos.2 ha).le
  · rw [abs_of_nonpos (Real.log_nonpos hx.le hx1.le)]
    exact (neg_log_le_inv_mul_rpow_neg ha hx).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _))
        (inv_pos.2 ha).le)

lemma abs_log_le_four_mul_abs_sub_one {x : ℝ} (hx : 1 / 4 ≤ x) :
    |Real.log x| ≤ 4 * |x - 1| := by
  have hx0 : 0 < x := by linarith
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (sub_nonneg.2 hx1)]
    linarith [Real.log_le_sub_one_of_pos hx0]
  · rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1.le), abs_of_neg (sub_neg.2 hx1), neg_sub,
      ← Real.log_inv]
    have h2 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hx0)
    have h3 : x⁻¹ - 1 = (1 - x) / x := by field_simp [hx0.ne']
    have h4 : (1 - x) / x ≤ (1 - x) / (1 / 4) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hx
    linarith

lemma integral_Ioo_eq_sub_of_hasDerivAt_of_tendsto {f f' : ℝ → ℝ} {a b L₀ L₁ : ℝ}
    (hab : a < b) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'int : IntegrableOn f' (Ioo a b))
    (hL₀ : Tendsto f (𝓝[>] a) (𝓝 L₀)) (hL₁ : Tendsto f (𝓝[<] b) (𝓝 L₁)) :
    ∫ x in Ioo a b, f' x = L₁ - L₀ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hf'int) hL₀ hL₁

lemma integral_Ioi_eq_sub_of_hasDerivAt_of_tendsto {f f' : ℝ → ℝ} {a L₀ L₁ : ℝ}
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x) (hf'int : IntegrableOn f' (Ioi a))
    (hL₀ : Tendsto f (𝓝[>] a) (𝓝 L₀)) (hL₁ : Tendsto f atTop (𝓝 L₁)) :
    ∫ x in Ioi a, f' x = L₁ - L₀ := by
  let g : ℝ → ℝ := Function.update f a L₀
  have hga : g a = L₀ := Function.update_self a L₀ f
  have hcont : ContinuousWithinAt g (Ici a) a := by
    rw [ContinuousWithinAt, hga]
    have hgt : Tendsto g (𝓝[>] a) (𝓝 L₀) := hL₀.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
      exact (Function.update_of_ne hx.ne' L₀ f).symm)
    have hci : Ici a = insert a (Ioi a) := by
      ext x; simp [Set.mem_Ici, le_iff_lt_or_eq, or_comm]
    rw [hci, nhdsWithin_insert]
    exact tendsto_sup.2 ⟨by simpa [hga] using tendsto_pure_nhds g a, hgt⟩
  have hg_deriv : ∀ x ∈ Ioi a, HasDerivAt g (f' x) x := fun x (hx : a < x) ↦
    (hderiv x hx).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : a < y)
      exact Function.update_of_ne hy.ne' L₀ f)
  have hg_top : Tendsto g atTop (𝓝 L₁) := hL₁.congr' (by
    filter_upwards [Ioi_mem_atTop a] with x (hx : a < x)
    exact (Function.update_of_ne hx.ne' L₀ f).symm)
  simpa [hga] using
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hg_deriv hf'int hg_top

/-- Unified vanishing integral identity for `0 < α < 2`. -/
lemma integral_Ioi_rpow_sub_two_eq_zero {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    IntegrableOn (fun τ : ℝ ↦ ((1 + τ) ^ (α - 1) + |1 - τ| ^ (α - 1) - 2) / τ ^ (1 + α))
      (Set.Ioi 0) ∧
    ∫ τ in Set.Ioi (0 : ℝ), ((1 + τ) ^ (α - 1) + |1 - τ| ^ (α - 1) - 2) / τ ^ (1 + α) = 0 := by
  let f : ℝ → ℝ := fun τ ↦ ((1 + τ) ^ (α - 1) + |1 - τ| ^ (α - 1) - 2) / τ ^ (1 + α)
  have hf_meas : Measurable f :=
    ((((measurable_const.add measurable_id).pow_const _).add
      ((continuous_const.sub continuous_id).abs.measurable.pow_const _)).sub measurable_const).div
      (measurable_id.pow_const _)
  have hint_small : IntegrableOn f (Ioo 0 (1 / 2)) := by
    let M : ℝ := |(α - 1) * (α - 2)| * max (2 ^ (2 - (α - 1))) (2 ^ (α - 1 - 2))
    have hpow : IntegrableOn (fun τ : ℝ ↦ 2 * M * τ ^ (1 - α)) (Ioo 0 (1 / 2)) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
        (by linarith)).1.mono_set Ioo_subset_Ioc_self).const_mul (2 * M)
    refine hpow.mono' hf_meas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_
    have hdiff := rpow_one_add_symm_diff_le (α - 1) hτ.1.le hτ.2.le
    rw [show (α - 1 - 1 : ℝ) = α - 2 by ring] at hdiff
    rw [Real.norm_eq_abs]
    dsimp only [f]
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _),
      abs_of_pos (show 0 < 1 - τ by linarith [hτ.2])]
    calc |(1 + τ) ^ (α - 1) + (1 - τ) ^ (α - 1) - 2| / τ ^ (1 + α)
        ≤ (2 * M * τ ^ 2) / τ ^ (1 + α) :=
          div_le_div_of_nonneg_right hdiff (Real.rpow_nonneg hτ.1.le _)
      _ = 2 * M * τ ^ (1 - α) := by
          rw [mul_div_assoc, ← Real.rpow_natCast τ 2, ← Real.rpow_sub hτ.1]
          congr 2; ring
  have hint_mid : IntegrableOn f (Icc (1 / 2) 2) := by
    have h1 :
        IntegrableOn (fun τ : ℝ ↦ ((1 + τ) ^ (α - 1) - 2) / τ ^ (1 + α)) (Icc (1 / 2) 2) :=
      ContinuousOn.integrableOn_Icc (ContinuousOn.div
        (((continuousOn_const.add continuousOn_id).rpow_const
          (fun τ hτ ↦ Or.inl (by dsimp; linarith [hτ.1]))).sub continuousOn_const)
        (continuousOn_id.rpow_const (fun τ hτ ↦ Or.inl (by dsimp; linarith [hτ.1])))
        fun τ hτ ↦ (Real.rpow_pos_of_pos (by linarith [hτ.1]) _).ne')
    have h2 : IntegrableOn (fun τ : ℝ ↦ |1 - τ| ^ (α - 1) / τ ^ (1 + α)) (Icc (1 / 2) 2) := by
      have habs : IntegrableOn (fun τ : ℝ ↦ |τ - 1| ^ (α - 1)) (Icc (1 / 2) 2) := by
        have hI1 : IntegrableOn (fun τ : ℝ ↦ |τ - 1| ^ (α - 1)) (Ioc (1 / 2) 1) := by
          simpa using (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
            (p := 1 / 2) (q := 1) (α := 0) (β := α - 1) (by norm_num) (by linarith)).1
        have hI2 : IntegrableOn (fun τ : ℝ ↦ |τ - 1| ^ (α - 1)) (Ioc 1 2) := by
          simpa using (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
            (p := 1) (q := 2) (α := α - 1) (β := 0) (by linarith) (by norm_num)).1
        rw [integrableOn_Icc_iff_integrableOn_Ioc,
          ← Ioc_union_Ioc_eq_Ioc (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)]
        exact hI1.union hI2
      refine (habs.const_mul ((1 / 2 : ℝ) ^ (-(1 + α)))).mono' ?_ ?_
      · exact ((continuous_const.sub continuous_id).abs.measurable.pow_const _ |>.div
          (measurable_id.pow_const _)).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ ?_
        have hτ0 : 0 < τ := by linarith [hτ.1]
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_pos (Real.rpow_pos_of_pos hτ0 _), abs_sub_comm 1 τ, div_eq_mul_inv,
          mul_comm _ ((τ ^ (1 + α))⁻¹), ← Real.rpow_neg hτ0.le]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hτ.1 (by linarith))
          (Real.rpow_nonneg (abs_nonneg _) _)
    exact (h1.add h2).congr_fun (fun τ _ ↦ by dsimp [f]; ring) measurableSet_Icc
  have hint_tail : IntegrableOn f (Ioi 2) := by
    have hpow1 : IntegrableOn (fun τ : ℝ ↦
        (max 1 (2 ^ (α - 1)) + max 1 (2 ^ (1 - α))) * τ ^ (-2 : ℝ)) (Ioi 2) :=
      (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) (by norm_num)).const_mul _
    have hpow2 : IntegrableOn (fun τ : ℝ ↦ (2 : ℝ) * τ ^ (-(1 + α))) (Ioi 2) :=
      (integrableOn_Ioi_rpow_of_lt (a := -(1 + α)) (by linarith) (by norm_num)).const_mul _
    refine (hpow1.add hpow2).mono' hf_meas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ (hτ : 2 < τ) ↦ ?_
    have hτ0 : 0 < τ := by linarith
    have h1 : (1 + τ) ^ (α - 1) ≤ max 1 (2 ^ (α - 1)) * τ ^ (α - 1) := by
      rcases le_or_gt (α - 1) 0 with h | h
      · refine (Real.rpow_le_rpow_of_nonpos hτ0 (by linarith) h).trans ?_
        simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (2 ^ (α - 1)))
          (Real.rpow_nonneg hτ0.le _)
      · calc (1 + τ) ^ (α - 1) ≤ (2 * τ) ^ (α - 1) :=
            Real.rpow_le_rpow (by linarith) (by linarith) h.le
          _ = 2 ^ (α - 1) * τ ^ (α - 1) := Real.mul_rpow (by norm_num) hτ0.le
          _ ≤ max 1 (2 ^ (α - 1)) * τ ^ (α - 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hτ0.le _)
    have h2 : |1 - τ| ^ (α - 1) ≤ max 1 (2 ^ (1 - α)) * τ ^ (α - 1) := by
      rw [abs_of_neg (by linarith), neg_sub]
      rcases le_or_gt (α - 1) 0 with h | h
      · calc (τ - 1) ^ (α - 1) ≤ (τ / 2) ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) h
          _ = 2 ^ (1 - α) * τ ^ (α - 1) := by
            rw [div_eq_mul_inv, Real.mul_rpow hτ0.le (by norm_num), Real.inv_rpow (by norm_num),
              ← Real.rpow_neg (by norm_num), mul_comm]; congr 2; ring
          _ ≤ max 1 (2 ^ (1 - α)) * τ ^ (α - 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hτ0.le _)
      · calc (τ - 1) ^ (α - 1) ≤ τ ^ (α - 1) :=
            Real.rpow_le_rpow (by linarith) (by linarith) h.le
          _ ≤ max 1 (2 ^ (1 - α)) * τ ^ (α - 1) := by
            simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (2 ^ (1 - α)))
              (Real.rpow_nonneg hτ0.le _)
    have hnum : |(1 + τ) ^ (α - 1) + |1 - τ| ^ (α - 1) - 2| ≤
        (max 1 (2 ^ (α - 1)) + max 1 (2 ^ (1 - α))) * τ ^ (α - 1) + 2 := by
      have hp1 : 0 ≤ (1 + τ) ^ (α - 1) := Real.rpow_nonneg (by linarith) _
      have hp2 : 0 ≤ |1 - τ| ^ (α - 1) := Real.rpow_nonneg (abs_nonneg _) _
      calc |(1 + τ) ^ (α - 1) + |1 - τ| ^ (α - 1) - 2|
          ≤ |(1 + τ) ^ (α - 1) + |1 - τ| ^ (α - 1)| + |(2 : ℝ)| := abs_sub _ _
        _ = (1 + τ) ^ (α - 1) + |1 - τ| ^ (α - 1) + 2 := by
            rw [abs_of_nonneg (add_nonneg hp1 hp2), abs_two]
        _ ≤ (max 1 (2 ^ (α - 1)) + max 1 (2 ^ (1 - α))) * τ ^ (α - 1) + 2 := by linarith
    rw [Real.norm_eq_abs]; dsimp [f]; rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ0 _)]
    calc |(1 + τ) ^ (α - 1) + |1 - τ| ^ (α - 1) - 2| / τ ^ (1 + α)
        ≤ ((max 1 (2 ^ (α - 1)) + max 1 (2 ^ (1 - α))) * τ ^ (α - 1) + 2) / τ ^ (1 + α) :=
          div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hτ0.le _)
      _ = (max 1 (2 ^ (α - 1)) + max 1 (2 ^ (1 - α))) * τ ^ (-2 : ℝ) + 2 * τ ^ (-(1 + α)) := by
          rw [add_div, mul_div_assoc, ← Real.rpow_sub hτ0, div_eq_mul_inv, ← Real.rpow_neg hτ0.le]
          ring_nf
  have hint_all : IntegrableOn f (Ioi 0) := by
    have hI : Ioi (0 : ℝ) = Ioo 0 (1 / 2) ∪ Icc (1 / 2) 2 ∪ Ioi 2 := by
      ext τ; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Icc]
      constructor
      · intro hτ
        rcases lt_or_ge τ (1 / 2) with h | h
        · exact Or.inl (Or.inl ⟨hτ, h⟩)
        · rcases le_or_gt τ 2 with h2 | h2
          · exact Or.inl (Or.inr ⟨h, h2⟩)
          · exact Or.inr h2
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | h) <;> linarith
    rw [hI]; exact (hint_small.union hint_mid).union hint_tail
  refine ⟨hint_all, ?_⟩
  let F₁ : ℝ → ℝ := fun τ ↦ α⁻¹ * τ ^ (-α) * (2 - (1 + τ) ^ α - (1 - τ) ^ α)
  let F₂ : ℝ → ℝ := fun τ ↦ α⁻¹ * τ ^ (-α) * (2 - (1 + τ) ^ α + (τ - 1) ^ α)
  have hF₁_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt F₁ (f τ) τ := fun τ hτ ↦ by
    have hτ0 : τ ≠ 0 := hτ.1.ne'
    have h1p : 1 + τ ≠ 0 := by linarith [hτ.1]
    have h1m : 1 - τ ≠ 0 := by linarith [hτ.2]
    have d0 : HasDerivAt (fun t : ℝ ↦ α⁻¹ * t ^ (-α)) (-τ ^ (-α - 1)) τ :=
      ((Real.hasDerivAt_rpow_const (Or.inl hτ0)).const_mul α⁻¹).congr_deriv (by
        field_simp [hτ0, hα₀.ne'])
    have d1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ α) (α * (1 + τ) ^ (α - 1)) τ :=
      (((hasDerivAt_id' τ).const_add 1).rpow_const (Or.inl h1p)).congr_deriv (by ring)
    have d2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ α) (-α * (1 - τ) ^ (α - 1)) τ :=
      (((hasDerivAt_id' τ).const_sub 1).rpow_const (Or.inl h1m)).congr_deriv (by ring)
    have dnum := ((hasDerivAt_const τ (2 : ℝ)).sub d1).sub d2
    refine (d0.mul dnum).congr_deriv ?_
    have hpow1 : (1 + τ) ^ α = (1 + τ) * (1 + τ) ^ (α - 1) := by
      nth_rw 1 [show α = 1 + (α - 1) by ring, Real.rpow_add (by linarith [hτ.1]), Real.rpow_one]
    have hpow2 : (1 - τ) ^ α = (1 - τ) * (1 - τ) ^ (α - 1) := by
      nth_rw 1 [show α = 1 + (α - 1) by ring, Real.rpow_add (by linarith [hτ.2]), Real.rpow_one]
    have hpow3 : τ ^ (-α - 1) = τ ^ (-α) * τ⁻¹ := by
      rw [show -α - 1 = -α + -1 by ring, Real.rpow_add hτ.1, Real.rpow_neg_one]
    have hpow4 : τ ^ (-(1 + α)) = τ ^ (-α) * τ⁻¹ := by
      rw [show -(1 + α) = -α + -1 by ring, Real.rpow_add hτ.1, Real.rpow_neg_one]
    dsimp [f]
    rw [abs_of_pos (by linarith [hτ.2]), div_eq_mul_inv, ← Real.rpow_neg hτ.1.le,
      hpow4, hpow3, hpow1, hpow2]
    field_simp [hα₀.ne', hτ0]; ring
  have hF₂_deriv : ∀ τ ∈ Ioi (1 : ℝ), HasDerivAt F₂ (f τ) τ := fun τ (hτ : 1 < τ) ↦ by
    have hτpos : 0 < τ := by linarith
    have h1m : τ - 1 ≠ 0 := by linarith
    have d0 : HasDerivAt (fun t : ℝ ↦ α⁻¹ * t ^ (-α)) (-τ ^ (-α - 1)) τ :=
      ((Real.hasDerivAt_rpow_const (Or.inl hτpos.ne')).const_mul α⁻¹).congr_deriv (by
        field_simp [hτpos.ne', hα₀.ne'])
    have d1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ α) (α * (1 + τ) ^ (α - 1)) τ :=
      (((hasDerivAt_id' τ).const_add 1).rpow_const (Or.inl (by linarith))).congr_deriv (by ring)
    have d2 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ α) (α * (τ - 1) ^ (α - 1)) τ :=
      (((hasDerivAt_id' τ).sub_const 1).rpow_const (Or.inl h1m)).congr_deriv (by ring)
    refine (d0.mul (((hasDerivAt_const τ (2 : ℝ)).sub d1).add d2)).congr_deriv ?_
    have hpow1 : (1 + τ) ^ α = (1 + τ) * (1 + τ) ^ (α - 1) := by
      nth_rw 1 [show α = 1 + (α - 1) by ring, Real.rpow_add (by linarith), Real.rpow_one]
    have hpow2 : (τ - 1) ^ α = (τ - 1) * (τ - 1) ^ (α - 1) := by
      nth_rw 1 [show α = 1 + (α - 1) by ring, Real.rpow_add (by linarith), Real.rpow_one]
    have hpow3 : τ ^ (-α - 1) = τ ^ (-α) * τ⁻¹ := by
      rw [show -α - 1 = -α + -1 by ring, Real.rpow_add hτpos, Real.rpow_neg_one]
    have hpow4 : τ ^ (-(1 + α)) = τ ^ (-α) * τ⁻¹ := by
      rw [show -(1 + α) = -α + -1 by ring, Real.rpow_add hτpos, Real.rpow_neg_one]
    dsimp [f]
    rw [abs_of_neg (by linarith), neg_sub, div_eq_mul_inv, ← Real.rpow_neg hτpos.le,
      hpow4, hpow3, hpow1, hpow2]
    field_simp [hα₀.ne', hτpos.ne']; ring
  have hF₁_zero : Tendsto F₁ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let M : ℝ := |α * (α - 1)| * max (2 ^ (2 - α)) (2 ^ (α - 2))
    have hbound : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖F₁ τ‖ ≤ α⁻¹ * (2 * M) * τ ^ (2 - α) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with τ hτ
      have hdiff := rpow_one_add_symm_diff_le α hτ.1.le hτ.2.le
      rw [Real.norm_eq_abs]; dsimp [F₁]
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hα₀), abs_of_pos (Real.rpow_pos_of_pos hτ.1 _),
        show |2 - (1 + τ) ^ α - (1 - τ) ^ α| = |(1 + τ) ^ α + (1 - τ) ^ α - 2| by
          rw [← abs_neg]; congr 1; ring]
      calc α⁻¹ * τ ^ (-α) * |(1 + τ) ^ α + (1 - τ) ^ α - 2|
          ≤ α⁻¹ * τ ^ (-α) * (2 * M * τ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff
              (mul_nonneg (inv_pos.2 hα₀).le (Real.rpow_nonneg hτ.1.le _))
        _ = α⁻¹ * (2 * M) * τ ^ (2 - α) := by
            rw [← Real.rpow_natCast τ 2, mul_comm (2 * M), ← mul_assoc, mul_assoc α⁻¹,
              ← Real.rpow_add hτ.1]; ring_nf
    have htend : Tendsto (fun τ : ℝ ↦ α⁻¹ * (2 * M) * τ ^ (2 - α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ht :
          Tendsto (fun τ : ℝ ↦ τ ^ (2 - α)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (2 - α))) :=
        ((Real.continuous_rpow_const (show 0 ≤ 2 - α by linarith)).tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds
      have h2 : Tendsto (fun τ : ℝ ↦ τ ^ (2 - α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Real.zero_rpow (show 2 - α ≠ 0 by linarith)] using ht
      simpa using h2.const_mul (α⁻¹ * (2 * M))
    exact squeeze_zero_norm' hbound htend
  have hF₁_one : Tendsto F₁ (𝓝[<] (1 : ℝ)) (𝓝 (α⁻¹ * (2 - (2 : ℝ) ^ α))) := by
    have hc : ContinuousAt F₁ 1 :=
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl one_ne_zero))).mul
        ((continuousAt_const.sub ((continuousAt_const.add continuousAt_id).rpow_const
          (Or.inl (by norm_num)))).sub
          ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hα₀.le)))
    have hval : F₁ 1 = α⁻¹ * (2 - (2 : ℝ) ^ α) := by
      simp [F₁, Real.zero_rpow hα₀.ne']; norm_num
    rw [← hval]; exact hc.continuousWithinAt.tendsto
  have hF₂_one : Tendsto F₂ (𝓝[>] (1 : ℝ)) (𝓝 (α⁻¹ * (2 - (2 : ℝ) ^ α))) := by
    have hc : ContinuousAt F₂ 1 :=
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl one_ne_zero))).mul
        ((continuousAt_const.sub ((continuousAt_const.add continuousAt_id).rpow_const
          (Or.inl (by norm_num)))).add
          ((continuousAt_id.sub continuousAt_const).rpow_const (Or.inr hα₀.le)))
    have hval : F₂ 1 = α⁻¹ * (2 - (2 : ℝ) ^ α) := by
      simp [F₂, Real.zero_rpow hα₀.ne']; norm_num
    rw [← hval]; exact hc.continuousWithinAt.tendsto
  have hF₂_top : Tendsto F₂ atTop (𝓝 0) := by
    have heq : ∀ᶠ τ in atTop, F₂ τ =
        α⁻¹ * (2 * τ ^ (-α) - ((1 + τ⁻¹) ^ α - (1 - τ⁻¹) ^ α)) := by
      filter_upwards [Ioi_mem_atTop (1 : ℝ)] with τ (hτ : 1 < τ)
      have hτ0 : 0 < τ := by linarith
      have h1 : (1 + τ) ^ α = τ ^ α * (1 + τ⁻¹) ^ α := by
        rw [← Real.mul_rpow hτ0.le (by positivity), mul_add, mul_one, mul_inv_cancel₀ hτ0.ne',
          add_comm]
      have h2 : (τ - 1) ^ α = τ ^ α * (1 - τ⁻¹) ^ α := by
        rw [← Real.mul_rpow hτ0.le (sub_nonneg.2 (inv_le_one_of_one_le₀ hτ.le)), mul_sub, mul_one,
          mul_inv_cancel₀ hτ0.ne']
      have hmul : τ ^ (-α) * τ ^ α = 1 := by
        rw [← Real.rpow_add hτ0, neg_add_cancel, Real.rpow_zero]
      dsimp [F₂]; rw [h1, h2]
      calc α⁻¹ * τ ^ (-α) * (2 - τ ^ α * (1 + τ⁻¹) ^ α + τ ^ α * (1 - τ⁻¹) ^ α)
          = α⁻¹ * (2 * τ ^ (-α) - (τ ^ (-α) * τ ^ α) * ((1 + τ⁻¹) ^ α - (1 - τ⁻¹) ^ α)) := by
              ring
        _ = α⁻¹ * (2 * τ ^ (-α) - ((1 + τ⁻¹) ^ α - (1 - τ⁻¹) ^ α)) := by rw [hmul, one_mul]
    have ht1 : Tendsto (fun τ : ℝ ↦ 2 * τ ^ (-α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα₀).const_mul 2
    have hinv : Tendsto (fun τ : ℝ ↦ τ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have ht2 : Tendsto (fun τ : ℝ ↦ (1 + τ⁻¹) ^ α - (1 - τ⁻¹) ^ α) atTop (𝓝 (1 - 1)) := by
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ α) 1 :=
        continuousAt_id.rpow_const (Or.inl one_ne_zero)
      have h1 : Tendsto (fun τ : ℝ ↦ 1 + τ⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      have h2 : Tendsto (fun τ : ℝ ↦ 1 - τ⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      have ha : Tendsto (fun τ : ℝ ↦ (1 + τ⁻¹) ^ α) atTop (𝓝 1) := by
        simpa [Function.comp_def] using hc.tendsto.comp h1
      have hb : Tendsto (fun τ : ℝ ↦ (1 - τ⁻¹) ^ α) atTop (𝓝 1) := by
        simpa [Function.comp_def] using hc.tendsto.comp h2
      simpa using ha.sub hb
    exact ((ht1.sub ht2).const_mul α⁻¹).congr'
      (by filter_upwards [heq] with τ h; simpa using h.symm)
      |> fun h ↦ by simpa using h
  have hint1 := integral_Ioo_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hF₁_deriv
    (hint_all.mono_set Ioo_subset_Ioi_self) hF₁_zero hF₁_one
  have hint2 := integral_Ioi_eq_sub_of_hasDerivAt_of_tendsto hF₂_deriv
    (hint_all.mono_set (Ioi_subset_Ioi zero_le_one)) hF₂_one hF₂_top
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_eq_integral_Ioo, hint1, hint2]
  ring

/-- Logarithmic integral $J(s) = \int_0^\infty (-\log |1 - \tau^2|) \, \tau^{-(1 + 2s)} \, d\tau$
for $s \in (0, 1)$. -/
def seriesIntegralJ (s : ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), (-Real.log |1 - τ ^ 2|) / τ ^ (1 + 2 * s)

theorem seriesIntegralJ_def (s : ℝ) :
    seriesIntegralJ s =
      ∫ τ in Set.Ioi (0 : ℝ), (-Real.log |1 - τ ^ 2|) / τ ^ (1 + 2 * s) := rfl

private lemma integrableOn_neg_log_one_sub_sq_mul_rpow {p : ℝ} (hp : -3 < p) :
    IntegrableOn (fun u : ℝ ↦ (-Real.log (1 - u ^ 2)) * u ^ p) (Ioo 0 1) := by
  have hm : Measurable (fun u : ℝ ↦ (-Real.log (1 - u ^ 2)) * u ^ p) :=
    (Real.measurable_log.comp
      (measurable_const.sub (measurable_id.pow_const 2))).neg.mul (measurable_id.pow_const _)
  have h1 : IntegrableOn (fun u : ℝ ↦ (-Real.log (1 - u ^ 2)) * u ^ p) (Ioo 0 (1 / 2)) := by
    have hpow : IntegrableOn (fun u : ℝ ↦ 2 * u ^ (p + 2)) (Ioo 0 (1 / 2)) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
        (by linarith)).1.mono_set Ioo_subset_Ioc_self).const_mul 2
    refine hpow.mono' hm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hlog : -Real.log (1 - u ^ 2) ≤ 2 * u ^ 2 := by
      rw [← Real.log_inv]
      have hsub := Real.log_le_sub_one_of_pos (inv_pos.2 h1u)
      have heq : (1 - u ^ 2)⁻¹ - 1 = u ^ 2 / (1 - u ^ 2) := by field_simp [h1u.ne']; ring
      have hdiv : u ^ 2 / (1 - u ^ 2) ≤ u ^ 2 / (1 / 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [hu.1, hu.2])
      linarith
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (neg_nonneg.2 (Real.log_nonpos h1u.le (by nlinarith [hu.1]))),
      abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
    calc (-Real.log (1 - u ^ 2)) * u ^ p ≤ (2 * u ^ 2) * u ^ p :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hu.1.le _)
      _ = 2 * u ^ (p + 2) := by
          rw [mul_assoc, ← Real.rpow_natCast u 2, ← Real.rpow_add hu.1]; ring_nf
  have h2 : IntegrableOn (fun u : ℝ ↦ (-Real.log (1 - u ^ 2)) * u ^ p) (Ico (1 / 2) 1) := by
    let g : ℝ → ℝ := fun u ↦ (2 * max 1 ((1 / 2 : ℝ) ^ p)) * |u - 1| ^ (-1 / 2 : ℝ)
    have hg_oo : IntegrableOn g (Ioo (1 / 2) 1) := by
      dsimp only [IntegrableOn, g]
      simpa using ((TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
        (p := 1 / 2) (q := 1) (α := 0) (β := -1 / 2) (by norm_num) (by norm_num)).1.mono_set
        Ioo_subset_Ioc_self).const_mul (2 * max 1 ((1 / 2 : ℝ) ^ p))
    have hg_sing : IntegrableOn g ({1 / 2} : Set ℝ) :=
      integrableOn_singleton (hx := by simp)
    have hsub : IntegrableOn g (Ico (1 / 2) 1) := by
      refine (hg_sing.union hg_oo).mono_set fun u hu ↦ ?_
      rcases eq_or_lt_of_le hu.1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hu.2⟩
    refine hsub.mono' hm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ico fun u hu ↦ ?_
    have hu0 : 0 < u := by linarith [hu.1]
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hlog := neg_log_le_inv_mul_rpow_neg (a := 1 / 2) (by norm_num) h1u
    rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num] at hlog
    have hr1 : (1 - u ^ 2) ^ (-1 / 2 : ℝ) ≤ |u - 1| ^ (-1 / 2 : ℝ) := by
      refine Real.rpow_le_rpow_of_nonpos (abs_pos.2 (sub_ne_zero.2 hu.2.ne)) ?_ (by norm_num)
      rw [abs_of_neg (sub_neg.2 hu.2), neg_sub]; nlinarith [hu.1, hu.2]
    have hr2 : u ^ p ≤ max 1 ((1 / 2 : ℝ) ^ p) := by
      rcases le_or_gt p 0 with h | h
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hu.1 h).trans (le_max_right _ _)
      · exact (Real.rpow_le_one hu0.le hu.2.le h.le).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (neg_nonneg.2 (Real.log_nonpos h1u.le (by nlinarith [hu.1]))),
      abs_of_pos (Real.rpow_pos_of_pos hu0 _), show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at *
    calc (-Real.log (1 - u ^ 2)) * u ^ p
        ≤ (2 * |u - 1| ^ (-1 / 2 : ℝ)) * max 1 ((1 / 2 : ℝ) ^ p) :=
          mul_le_mul (hlog.trans (by gcongr)) hr2 (Real.rpow_nonneg hu0.le _) (by positivity)
      _ = (2 * max 1 ((1 / 2 : ℝ) ^ p)) * |u - 1| ^ (-1 / 2 : ℝ) := by ring
  have hI : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 := by
    ext u; simp only [mem_Ioo, mem_union, mem_Ico]
    constructor
    · intro hu
      rcases lt_or_ge u (1 / 2) with h | h
      · exact Or.inl ⟨hu.1, h⟩
      · exact Or.inr ⟨h, hu.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  rw [hI]; exact h1.union h2

lemma integrableOn_seriesIntegralJ {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    IntegrableOn (fun τ : ℝ ↦ (-Real.log |1 - τ ^ 2|) / τ ^ (1 + 2 * s)) (Set.Ioi 0) := by
  have hint1 :
      IntegrableOn (fun τ : ℝ ↦ (-Real.log |1 - τ ^ 2|) / τ ^ (1 + 2 * s)) (Ioo 0 1) := by
    refine (integrableOn_neg_log_one_sub_sq_mul_rpow (p := -(1 + 2 * s)) (by linarith)).congr_fun
      (fun τ hτ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [abs_of_pos (by nlinarith [hτ.1, hτ.2]), div_eq_mul_inv, Real.rpow_neg hτ.1.le]
  have hint2 : IntegrableOn (fun τ : ℝ ↦ (-Real.log |1 - τ ^ 2|) / τ ^ (1 + 2 * s)) (Ioi 1) := by
    have himg : Inv.inv '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
      ext τ; simp only [mem_image, mem_Ioo, mem_Ioi]
      exact ⟨fun ⟨u, ⟨hu0, hu1⟩, h⟩ ↦ h ▸ one_lt_inv₀ hu0 |>.2 hu1,
        fun hτ ↦ ⟨τ⁻¹, ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ hτ⟩, inv_inv τ⟩⟩
    have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt Inv.inv (-(u ^ 2)⁻¹) (Ioo 0 1) u := fun u hu ↦
      (hasDerivAt_inv hu.1.ne').hasDerivWithinAt
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv
      inv_injective.injOn]
    have h2a : IntegrableOn (fun u : ℝ ↦ 2 * Real.log u * u ^ (2 * s - 1)) (Ioo 0 1) := by
      have hpow : IntegrableOn (fun u : ℝ ↦ (2 * s⁻¹) * u ^ (s - 1)) (Ioo 0 1) :=
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
          (by linarith)).1.mono_set Ioo_subset_Ioc_self).const_mul _
      refine hpow.mono' ((Real.measurable_log.const_mul 2).mul
        (measurable_id.pow_const (2 * s - 1))).aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
      have hlog := neg_log_le_inv_mul_rpow_neg hs₀ hu.1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two,
        abs_of_nonpos (Real.log_nonpos hu.1.le hu.2.le),
        abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
      calc 2 * (-Real.log u) * u ^ (2 * s - 1)
          ≤ 2 * (s⁻¹ * u ^ (-s)) * u ^ (2 * s - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog two_pos.le)
              (Real.rpow_nonneg hu.1.le _)
        _ = (2 * s⁻¹) * u ^ (s - 1) := by
            rw [← mul_assoc 2 s⁻¹, mul_assoc (2 * s⁻¹), ← Real.rpow_add hu.1,
              show -s + (2 * s - 1) = s - 1 by ring]
    have h2b := integrableOn_neg_log_one_sub_sq_mul_rpow (p := 2 * s - 1) (by linarith)
    refine (h2a.add h2b).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hinv_eq : (u⁻¹) ^ 2 - 1 = (1 - u ^ 2) / u ^ 2 := by field_simp [hu0.ne']
    have hlog_eq : -Real.log |1 - (u⁻¹) ^ 2| = 2 * Real.log u + (-Real.log (1 - u ^ 2)) := by
      rw [abs_of_neg (by nlinarith [one_lt_inv₀ hu0 |>.2 hu.2]), neg_sub, hinv_eq,
        Real.log_div h1u.ne' (sq_pos_of_pos hu0).ne', Real.log_pow]; ring
    have hpow_eq : (u ^ 2)⁻¹ * ((u⁻¹) ^ (1 + 2 * s))⁻¹ = u ^ (2 * s - 1) := by
      rw [Real.inv_rpow hu0.le, inv_inv, ← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le,
        ← Real.rpow_add hu0]; congr 1; ring
    rw [Pi.add_apply, smul_eq_mul, abs_neg, abs_of_pos (inv_pos.2 (sq_pos_of_pos hu0)),
      hlog_eq, div_eq_mul_inv, mul_left_comm ((u ^ 2)⁻¹), hpow_eq]; ring
  have hsingle : IntegrableOn (fun τ : ℝ ↦ (-Real.log |1 - τ ^ 2|) / τ ^ (1 + 2 * s)) {1} :=
    integrableOn_singleton (hx := by simp)
  have hI : Ioi (0 : ℝ) = Ioo 0 1 ∪ {1} ∪ Ioi 1 := by
    ext τ; simp only [mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]
    constructor
    · intro hτ; rcases lt_trichotomy τ 1 with h | rfl | h <;> tauto
    · rintro ((⟨h, _⟩ | rfl) | h) <;> linarith
  rw [hI]; exact (hint1.union hsingle).union hint2

private lemma seriesIntegralJ_eq_Ioo_sub {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    seriesIntegralJ s =
      (∫ u in Ioo (0 : ℝ) 1,
        (-Real.log (1 - u ^ 2)) * (u ^ (-(1 + 2 * s)) + u ^ (2 * s - 1))) -
        1 / (2 * s ^ 2) := by
  have hint := integrableOn_seriesIntegralJ hs₀ hs₁
  have hsplit : seriesIntegralJ s =
      (∫ τ in Ioo (0 : ℝ) 1, (-Real.log (1 - τ ^ 2)) * τ ^ (-(1 + 2 * s))) +
      (∫ τ in Ioi (1 : ℝ), (-Real.log (τ ^ 2 - 1)) / τ ^ (1 + 2 * s)) := by
    rw [seriesIntegralJ, ← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union
      Ioc_disjoint_Ioi_same measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi zero_le_one)), integral_Ioc_eq_integral_Ioo]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      rw [abs_of_pos (by nlinarith [hτ.1, hτ.2]), div_eq_mul_inv, Real.rpow_neg hτ.1.le]
    · refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      rw [abs_of_neg (by nlinarith [mem_Ioi.1 hτ]), neg_sub]
  have himg : Inv.inv '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
    ext τ; simp only [mem_image, mem_Ioo, mem_Ioi]
    exact ⟨fun ⟨u, ⟨hu0, hu1⟩, h⟩ ↦ h ▸ one_lt_inv₀ hu0 |>.2 hu1,
      fun hτ ↦ ⟨τ⁻¹, ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ hτ⟩, inv_inv τ⟩⟩
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt Inv.inv (-(u ^ 2)⁻¹) (Ioo 0 1) u := fun u hu ↦
    (hasDerivAt_inv hu.1.ne').hasDerivWithinAt
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
    inv_injective.injOn (fun τ ↦ (-Real.log (τ ^ 2 - 1)) / τ ^ (1 + 2 * s))
  rw [himg] at hsub
  have h2_eq : ∫ τ in Ioi (1 : ℝ), (-Real.log (τ ^ 2 - 1)) / τ ^ (1 + 2 * s) =
      ∫ u in Ioo (0 : ℝ) 1, (2 * Real.log u * u ^ (2 * s - 1) +
        (-Real.log (1 - u ^ 2)) * u ^ (2 * s - 1)) := by
    rw [hsub]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hinv_eq : (u⁻¹) ^ 2 - 1 = (1 - u ^ 2) / u ^ 2 := by field_simp [hu0.ne']
    have hlog_eq : -Real.log ((u⁻¹) ^ 2 - 1) = 2 * Real.log u + (-Real.log (1 - u ^ 2)) := by
      rw [hinv_eq, Real.log_div h1u.ne' (sq_pos_of_pos hu0).ne', Real.log_pow]; ring
    have hpow_eq : (u ^ 2)⁻¹ * ((u⁻¹) ^ (1 + 2 * s))⁻¹ = u ^ (2 * s - 1) := by
      rw [Real.inv_rpow hu0.le, inv_inv, ← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le,
        ← Real.rpow_add hu0]; congr 1; ring
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.2 (sq_pos_of_pos hu0)), hlog_eq, div_eq_mul_inv,
      mul_left_comm ((u ^ 2)⁻¹), hpow_eq]; ring
  have h2a_int : IntegrableOn (fun u : ℝ ↦ 2 * Real.log u * u ^ (2 * s - 1)) (Ioo 0 1) := by
    have hpow : IntegrableOn (fun u : ℝ ↦ (2 * s⁻¹) * u ^ (s - 1)) (Ioo 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith)).1.mono_set Ioo_subset_Ioc_self).const_mul _
    refine hpow.mono' ((Real.measurable_log.const_mul 2).mul
      (measurable_id.pow_const (2 * s - 1))).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
    have hlog := neg_log_le_inv_mul_rpow_neg hs₀ hu.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two,
      abs_of_nonpos (Real.log_nonpos hu.1.le hu.2.le),
      abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
    calc 2 * (-Real.log u) * u ^ (2 * s - 1)
        ≤ 2 * (s⁻¹ * u ^ (-s)) * u ^ (2 * s - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog two_pos.le)
            (Real.rpow_nonneg hu.1.le _)
      _ = (2 * s⁻¹) * u ^ (s - 1) := by
          rw [← mul_assoc 2 s⁻¹, mul_assoc (2 * s⁻¹), ← Real.rpow_add hu.1,
            show -s + (2 * s - 1) = s - 1 by ring]
  have h2a_val : ∫ u in Ioo (0 : ℝ) 1, 2 * Real.log u * u ^ (2 * s - 1) = -1 / (2 * s ^ 2) := by
    let G : ℝ → ℝ := fun u ↦ u ^ (2 * s) * (Real.log u / s - 1 / (2 * s ^ 2))
    have hG_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
        HasDerivAt G (2 * Real.log u * u ^ (2 * s - 1)) u := fun u hu ↦ by
      have d1 : HasDerivAt (fun t : ℝ ↦ t ^ (2 * s)) (2 * s * u ^ (2 * s - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')
      have d2 : HasDerivAt (fun t : ℝ ↦ Real.log t / s - 1 / (2 * s ^ 2)) ((s * u)⁻¹) u :=
        ((Real.hasDerivAt_log hu.1.ne').div_const s).sub_const _ |>.congr_deriv (by
          field_simp [hs₀.ne', hu.1.ne'])
      refine (d1.mul d2).congr_deriv ?_
      have hpow : u ^ (2 * s) * u⁻¹ = u ^ (2 * s - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hu.1, ← sub_eq_add_neg]
      calc 2 * s * u ^ (2 * s - 1) * (Real.log u / s - 1 / (2 * s ^ 2)) +
            u ^ (2 * s) * (s * u)⁻¹
          = 2 * Real.log u * u ^ (2 * s - 1) - s⁻¹ * u ^ (2 * s - 1) +
            s⁻¹ * (u ^ (2 * s) * u⁻¹) := by field_simp [hs₀.ne', hu.1.ne']
        _ = 2 * Real.log u * u ^ (2 * s - 1) := by rw [hpow]; ring
    have hG_zero : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ht1 : Tendsto (fun u : ℝ ↦ Real.log u * u ^ (2 * s) / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_log_mul_rpow_nhdsGT_zero (by linarith : 0 < 2 * s)).div_const s
      have ht2 : Tendsto (fun u : ℝ ↦ u ^ (2 * s) / (2 * s ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h : Tendsto (fun u : ℝ ↦ u ^ (2 * s)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (2 * s))) :=
          ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 * s)).tendsto (0 : ℝ)).mono_left
            nhdsWithin_le_nhds
        simpa [Real.zero_rpow (by linarith : 2 * s ≠ 0)] using h.div_const (2 * s ^ 2)
      refine (ht1.sub ht2).congr (fun u ↦ ?_) |> fun h ↦ by simpa using h
      dsimp [G]; ring
    have hG_one : Tendsto G (𝓝[<] (1 : ℝ)) (𝓝 (-1 / (2 * s ^ 2))) := by
      have hc : ContinuousAt G 1 :=
        (continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul
          (((Real.continuousAt_log one_ne_zero).div_const s).sub continuousAt_const)
      have hval : G 1 = -1 / (2 * s ^ 2) := by simp [G, Real.log_one]; ring
      rw [← hval]; exact hc.continuousWithinAt.tendsto
    exact integral_Ioo_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hG_deriv h2a_int hG_zero hG_one
      |> fun h ↦ by simpa using h
  have h1_int := integrableOn_neg_log_one_sub_sq_mul_rpow (p := -(1 + 2 * s)) (by linarith)
  have h2b_int := integrableOn_neg_log_one_sub_sq_mul_rpow (p := 2 * s - 1) (by linarith)
  rw [hsplit, h2_eq, integral_add h2a_int h2b_int, h2a_val]
  have hsum := integral_add h1_int h2b_int
  have hcomb : (fun u : ℝ ↦ (-Real.log (1 - u ^ 2)) * u ^ (-(1 + 2 * s)) +
      (-Real.log (1 - u ^ 2)) * u ^ (2 * s - 1)) =
      fun u : ℝ ↦ (-Real.log (1 - u ^ 2)) * (u ^ (-(1 + 2 * s)) + u ^ (2 * s - 1)) := by
    ext u; ring
  rw [hcomb] at hsum
  rw [hsum]; ring

lemma seriesIntegralJ_one_half : seriesIntegralJ (1 / 2) = 0 := by
  have heq := seriesIntegralJ_eq_Ioo_sub (s := 1 / 2) (by norm_num) (by norm_num)
  have h1_int := integrableOn_neg_log_one_sub_sq_mul_rpow (p := -2) (by norm_num)
  have h2_int := integrableOn_neg_log_one_sub_sq_mul_rpow (p := 0) (by norm_num)
  have hint : IntegrableOn (fun u : ℝ ↦ (-Real.log (1 - u ^ 2)) * (u ^ (-2 : ℝ) + 1))
      (Ioo 0 1) := by
    refine (h1_int.add h2_int).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    simp [Real.rpow_zero]; ring
  let F : ℝ → ℝ := fun u ↦ (u⁻¹ - u) * Real.log (1 - u ^ 2) + 2 * u
  have hF_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F ((-Real.log (1 - u ^ 2)) * (u ^ (-2 : ℝ) + 1)) u := fun u hu ↦ by
    have hu0 : u ≠ 0 := hu.1.ne'
    have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have d1 : HasDerivAt (fun t : ℝ ↦ t⁻¹ - t) (-(u ^ 2)⁻¹ - 1) u :=
      (hasDerivAt_inv hu0).sub (hasDerivAt_id' u)
    have d2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t ^ 2)) (-2 * u / (1 - u ^ 2)) u := by
      have di : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u :=
        ((hasDerivAt_pow 2 u).const_sub 1).congr_deriv (by ring)
      exact (di.log h1u).congr_deriv (by ring)
    refine ((d1.mul d2).add ((hasDerivAt_id' u).const_mul 2)).congr_deriv ?_
    have hpow : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
      rw [Real.rpow_neg hu.1.le, Real.rpow_two]
    rw [hpow]
    field_simp [hu0, h1u]
    ring
  have hF_zero : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbd : ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖F u‖ ≤ 6 * u := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
      have hlog_bd :=
        abs_log_le_four_mul_abs_sub_one (x := 1 - u ^ 2) (by nlinarith [hu.1, hu.2])
      rw [show (1 - u ^ 2) - 1 = -(u ^ 2) by ring, abs_neg,
        abs_of_nonneg (sq_nonneg u)] at hlog_bd
      have hnn : 0 ≤ u⁻¹ - u := by
        have h1 : u ≤ 1 := by linarith [hu.2]
        have h2 : 1 ≤ u⁻¹ := (one_le_inv₀ hu.1).2 (by linarith [hu.2])
        exact sub_nonneg.2 (h1.trans h2)
      rw [Real.norm_eq_abs]
      calc |(u⁻¹ - u) * Real.log (1 - u ^ 2) + 2 * u|
          ≤ |(u⁻¹ - u) * Real.log (1 - u ^ 2)| + |2 * u| := abs_add_le _ _
        _ = (u⁻¹ - u) * |Real.log (1 - u ^ 2)| + 2 * u := by
            rw [abs_mul, abs_of_nonneg hnn, abs_of_nonneg (show 0 ≤ 2 * u by linarith [hu.1])]
        _ ≤ u⁻¹ * (4 * u ^ 2) + 2 * u := by
            have hm := mul_le_mul (sub_le_self _ hu.1.le) hlog_bd (abs_nonneg _)
              (inv_pos.2 hu.1).le
            linarith
        _ = 6 * u := by field_simp [hu.1.ne']; ring
    have ht : Tendsto (fun u : ℝ ↦ 6 * u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_const_mul (6 : ℝ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbd ht
  have hF_one : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 2) := by
    have hlim1 : Tendsto (fun u : ℝ ↦ (1 - u ^ 2) * Real.log (1 - u ^ 2) / u)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have ht : Tendsto (fun u : ℝ ↦ 1 - u ^ 2) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hcont : Continuous (fun u : ℝ ↦ (1 : ℝ) - u ^ 2) :=
            continuous_const.sub (continuous_pow 2)
          simpa using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one)] with u hu
          exact sub_pos.2 (by nlinarith [hu.1, hu.2])
      have hl : Tendsto (fun t : ℝ ↦ Real.log t * t ^ (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      have hc : Tendsto (fun u : ℝ ↦ (1 - u ^ 2) * Real.log (1 - u ^ 2))
          (𝓝[<] (1 : ℝ)) (𝓝 0) :=
        (hl.comp ht).congr (fun u ↦ by simp [Function.comp_apply, mul_comm])
      have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hdiv : Tendsto (fun u : ℝ ↦ (1 - u ^ 2) * Real.log (1 - u ^ 2) / u)
          (𝓝[<] (1 : ℝ)) (𝓝 (0 / 1)) :=
        (hc.div hid one_ne_zero).congr fun _ ↦ Pi.div_apply _ _ _
      simpa using hdiv
    have hlim2 : Tendsto (fun u : ℝ ↦ (2 : ℝ) * u) (𝓝[<] (1 : ℝ)) (𝓝 2) := by
      simpa using ((continuous_const_mul (2 : ℝ)).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    refine (hlim1.add hlim2).congr' ?_ |> fun h ↦ by simpa using h
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one)] with u hu
    dsimp [F]; field_simp [hu.1.ne']
  have hval :=
    integral_Ioo_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hF_deriv hint hF_zero hF_one
  have heq' : seriesIntegralJ (1 / 2) =
      (∫ u in Ioo (0 : ℝ) 1, (-Real.log (1 - u ^ 2)) * (u ^ (-2 : ℝ) + 1)) - 2 := by
    have hexp1 : -(1 + 2 * (1 / 2 : ℝ)) = -2 := by norm_num
    have hexp2 : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
    have hden : (1 : ℝ) / (2 * (1 / 2 : ℝ) ^ 2) = 2 := by norm_num
    rw [heq, hexp1, hexp2, hden]
    simp only [Real.rpow_zero]
  rw [heq', hval]; norm_num

lemma seriesIntegralJ_strictMonoOn :
    StrictMonoOn seriesIntegralJ (Ioo 0 1) := by
  intro s₁ hs₁ s₂ hs₂ h12
  rw [seriesIntegralJ_eq_Ioo_sub hs₁.1 hs₁.2, seriesIntegralJ_eq_Ioo_sub hs₂.1 hs₂.2]
  have hi : ∀ {s : ℝ}, 0 < s → s < 1 →
      IntegrableOn (fun u : ℝ ↦ (-Real.log (1 - u ^ 2)) * (u ^ (-(1 + 2 * s)) + u ^ (2 * s - 1)))
        (Ioo 0 1) := fun {s} hs0 hs1 ↦ by
    have h1 := integrableOn_neg_log_one_sub_sq_mul_rpow (p := -(1 + 2 * s)) (by linarith)
    have h2 := integrableOn_neg_log_one_sub_sq_mul_rpow (p := 2 * s - 1) (by linarith)
    exact (h1.add h2).congr_fun (fun u _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioo
  have hInt_le : ∫ u in Ioo (0 : ℝ) 1,
        (-Real.log (1 - u ^ 2)) * (u ^ (-(1 + 2 * s₁)) + u ^ (2 * s₁ - 1)) ≤
      ∫ u in Ioo (0 : ℝ) 1,
        (-Real.log (1 - u ^ 2)) * (u ^ (-(1 + 2 * s₂)) + u ^ (2 * s₂ - 1)) := by
    refine setIntegral_mono_on (hi hs₁.1 hs₁.2) (hi hs₂.1 hs₂.2) measurableSet_Ioo fun u hu ↦ ?_
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hlog_nn : 0 ≤ -Real.log (1 - u ^ 2) :=
      neg_nonneg.2 (Real.log_nonpos h1u.le (by nlinarith [hu.1]))
    refine mul_le_mul_of_nonneg_left ?_ hlog_nn
    have ha : u ^ (-2 * s₁) < u ^ (-2 * s₂) := by
      have heq1 : u ^ (-2 * s₁) = (u⁻¹) ^ (2 * s₁) := by
        rw [Real.inv_rpow hu.1.le, ← Real.rpow_neg hu.1.le, neg_mul]
      have heq2 : u ^ (-2 * s₂) = (u⁻¹) ^ (2 * s₂) := by
        rw [Real.inv_rpow hu.1.le, ← Real.rpow_neg hu.1.le, neg_mul]
      rw [heq1, heq2]
      exact Real.rpow_lt_rpow_of_exponent_lt (one_lt_inv₀ hu.1 |>.2 hu.2) (by linarith)
    have hmul : u ^ (-2 * s₁) * u ^ (2 * s₁) = 1 := by
      rw [← Real.rpow_add hu.1, neg_mul, neg_add_cancel, Real.rpow_zero]
    have hmul2 : u ^ (-2 * s₂) * u ^ (2 * s₂) = 1 := by
      rw [← Real.rpow_add hu.1, neg_mul, neg_add_cancel, Real.rpow_zero]
    have hinv_diff : (u ^ (-2 * s₁) + u ^ (2 * s₁)) ≤ u ^ (-2 * s₂) + u ^ (2 * s₂) := by
      have hsub : (u ^ (-2 * s₂) + u ^ (2 * s₂)) - (u ^ (-2 * s₁) + u ^ (2 * s₁)) =
          (u ^ (-2 * s₂) - u ^ (-2 * s₁)) * (1 - u ^ (2 * s₁) * u ^ (2 * s₂)) := by
        calc (u ^ (-2 * s₂) + u ^ (2 * s₂)) - (u ^ (-2 * s₁) + u ^ (2 * s₁))
            = u ^ (-2 * s₂) - u ^ (-2 * s₁) - u ^ (2 * s₁) * 1 + u ^ (2 * s₂) * 1 := by ring
          _ = u ^ (-2 * s₂) - u ^ (-2 * s₁) - u ^ (2 * s₁) * (u ^ (-2 * s₂) * u ^ (2 * s₂)) +
                u ^ (2 * s₂) * (u ^ (-2 * s₁) * u ^ (2 * s₁)) := by rw [hmul, hmul2]
          _ = (u ^ (-2 * s₂) - u ^ (-2 * s₁)) * (1 - u ^ (2 * s₁) * u ^ (2 * s₂)) := by ring
      have hp1 : u ^ (2 * s₁) < 1 := Real.rpow_lt_one hu.1.le hu.2 (by linarith [hs₁.1])
      have hp2 : u ^ (2 * s₂) < 1 := Real.rpow_lt_one hu.1.le hu.2 (by linarith [hs₂.1])
      have hp12 : 0 ≤ 1 - u ^ (2 * s₁) * u ^ (2 * s₂) := by
        nlinarith [hp1, hp2, Real.rpow_nonneg hu.1.le (2 * s₁),
          Real.rpow_nonneg hu.1.le (2 * s₂)]
      linarith [mul_nonneg (sub_nonneg.2 ha.le) hp12]
    have hl : u ^ (-(1 + 2 * s₁)) + u ^ (2 * s₁ - 1) =
        u⁻¹ * (u ^ (-2 * s₁) + u ^ (2 * s₁)) := by
      rw [show -(1 + 2 * s₁) = -1 + -2 * s₁ by ring, show 2 * s₁ - 1 = -1 + 2 * s₁ by ring,
        Real.rpow_add hu.1, Real.rpow_add hu.1, Real.rpow_neg_one]; ring
    have hr : u ^ (-(1 + 2 * s₂)) + u ^ (2 * s₂ - 1) =
        u⁻¹ * (u ^ (-2 * s₂) + u ^ (2 * s₂)) := by
      rw [show -(1 + 2 * s₂) = -1 + -2 * s₂ by ring, show 2 * s₂ - 1 = -1 + 2 * s₂ by ring,
        Real.rpow_add hu.1, Real.rpow_add hu.1, Real.rpow_neg_one]; ring
    rw [hl, hr]
    exact mul_le_mul_of_nonneg_left hinv_diff (inv_pos.2 hu.1).le
  have hlt : 1 / (2 * s₂ ^ 2) < 1 / (2 * s₁ ^ 2) :=
    one_div_lt_one_div_of_lt (mul_pos two_pos (sq_pos_of_pos hs₁.1))
      (by nlinarith [hs₁.1, hs₂.1])
  linarith

lemma seriesIntegralJ_neg_of_lt_half {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1 / 2) :
    seriesIntegralJ s < 0 := by
  have h := seriesIntegralJ_strictMonoOn ⟨hs₀, by linarith⟩ ⟨by norm_num, by norm_num⟩ hs₁
  rwa [seriesIntegralJ_one_half] at h

lemma seriesIntegralJ_nonneg_of_half_le {s : ℝ} (hs₀ : 1 / 2 ≤ s) (hs₁ : s < 1) :
    0 ≤ seriesIntegralJ s := by
  rcases eq_or_lt_of_le hs₀ with rfl | hgt
  · rw [seriesIntegralJ_one_half]
  · have h := seriesIntegralJ_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, hs₁⟩ hgt
    rw [seriesIntegralJ_one_half] at h
    exact h.le

/-- Uniqueness and sign characterization of a positive root of a strictly convex function `f`
with `f 0 = 0` on a convex set `S`. -/
lemma strictConvexOn_zero_root_unique {S : Set ℝ} (_hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ S f) (hf0 : f 0 = 0) {r : ℝ} (hrS : r ∈ S) (hr0 : 0 < r)
    (hfr : f r = 0) :
    (∀ γ ∈ Ioo 0 r, f γ < 0) ∧ (∀ γ ∈ S, r < γ → 0 < f γ) ∧
      sInf {γ : ℝ | γ ∈ S ∧ 0 < γ ∧ 0 ≤ f γ} = r := by
  have hlt : ∀ γ ∈ Ioo 0 r, f γ < 0 := fun γ hγ ↦ by
    let t : ℝ := γ / r
    have ht0 : 0 < t := div_pos hγ.1 hr0
    have ht1 : 0 < 1 - t := sub_pos.2 ((div_lt_one hr0).2 hγ.2)
    have hc := hf.2 h0 hrS hr0.ne ht1 ht0 (by ring)
    have harg : (1 - t) • (0 : ℝ) + t • r = γ := by
      rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ _ hr0.ne'
    rw [harg, hf0, hfr, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero] at hc
    exact hc
  have hgt : ∀ γ ∈ S, r < γ → 0 < f γ := fun γ hγ hrγ ↦ by
    have hγ0 : 0 < γ := hr0.trans hrγ
    let t : ℝ := r / γ
    have ht0 : 0 < t := div_pos hr0 hγ0
    have ht1 : 0 < 1 - t := sub_pos.2 ((div_lt_one hγ0).2 hrγ)
    have hc := hf.2 h0 hγ hγ0.ne ht1 ht0 (by ring)
    have harg : (1 - t) • (0 : ℝ) + t • γ = r := by
      rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ _ hγ0.ne'
    rw [harg, hfr, hf0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hc
    exact pos_of_mul_pos_right hc ht0.le
  have hsInf : sInf {γ : ℝ | γ ∈ S ∧ 0 < γ ∧ 0 ≤ f γ} = r := by
    refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.2.1.le⟩ ⟨hrS, hr0, hfr.ge⟩)
      (le_csInf ⟨r, hrS, hr0, hfr.ge⟩ fun γ hγ ↦ ?_)
    by_contra hlt_r
    exact absurd (hlt γ ⟨hγ.2.1, lt_of_not_ge hlt_r⟩) (not_lt.2 hγ.2.2)
  exact ⟨hlt, hgt, hsInf⟩

/-- Existence of a positive root for a continuous strictly convex function changing sign. -/
lemma exists_root_of_strictConvexOn {S : Set ℝ} (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ S f) (hcont : ContinuousOn f S) (hf0 : f 0 = 0)
    {γ₁ γ₂ : ℝ} (hγ₁S : γ₁ ∈ S) (hγ₁0 : 0 < γ₁) (hf1 : f γ₁ < 0)
    (hγ₂S : γ₂ ∈ S) (hγ₂0 : 0 < γ₂) (hf2 : 0 < f γ₂) :
    ∃ r ∈ S, 0 < r ∧ f r = 0 := by
  have h12 : γ₁ < γ₂ := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.1 hle) with rfl | h21
    · linarith
    · let t : ℝ := γ₂ / γ₁
      have hc := hf.2 h0 hγ₁S hγ₁0.ne (sub_pos.2 ((div_lt_one hγ₁0).2 h21))
        (div_pos hγ₂0 hγ₁0) (by ring)
      have harg : (1 - t) • (0 : ℝ) + t • γ₁ = γ₂ := by
        rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ _ hγ₁0.ne'
      rw [harg, hf0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hc
      have : t * f γ₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (div_pos hγ₂0 hγ₁0).le hf1.le
      linarith
  have hsub : Icc γ₁ γ₂ ⊆ S := hS.ordConnected.out hγ₁S hγ₂S
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc h12.le (hcont.mono hsub)
    ⟨hf1.le, hf2.le⟩
  exact ⟨r, hsub hr, hγ₁0.trans_le hr.1, hfr⟩

lemma exists_neg_of_hasDerivAt_neg {f : ℝ → ℝ} {d b : ℝ} (hf0 : f 0 = 0) (hb : 0 < b)
    (hd : HasDerivAt f d 0) (hd0 : d < 0) :
    ∃ γ ∈ Ioo 0 b, f γ < 0 := by
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.1 hd).2
  have hev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), slope f 0 γ < 0 := hlim.eventually (Iio_mem_nhds hd0)
  obtain ⟨γ, hγ1, hγ2⟩ := (hev.and (Ioo_mem_nhdsGT hb)).exists
  rw [slope_def_field, sub_zero, hf0, sub_zero] at hγ1
  exact ⟨γ, hγ2, neg_of_div_neg_left hγ1 hγ2.1.le⟩

lemma pos_of_strictConvexOn_deriv_nonneg {S : Set ℝ} {f : ℝ → ℝ} {d : ℝ}
    (hf : StrictConvexOn ℝ S f) (hf0 : f 0 = 0) (h0 : (0 : ℝ) ∈ S)
    (hd : HasDerivAt f d 0) (hd0 : 0 ≤ d) {γ : ℝ} (hγS : γ ∈ S) (hγ0 : 0 < γ)
    (hyS : γ / 2 ∈ S) : 0 < f γ := by
  let y := γ / 2
  have hy0 : 0 < y := half_pos hγ0
  have hyγ : y < γ := half_lt_self hγ0
  have hslope_le : d ≤ (f y - f 0) / y := by
    have hlim := (hasDerivAt_iff_tendsto_slope_left_right.1 hd).2
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hy0] with x hx
    rw [slope_def_field, sub_zero]
    let t : ℝ := x / y
    have hc := hf.convexOn.2 h0 hyS (sub_nonneg.2 ((div_le_one hy0).2 hx.2.le))
      (div_pos hx.1 hy0).le (by ring)
    have harg : (1 - t) • (0 : ℝ) + t • y = x := by
      rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ _ hy0.ne'
    rw [harg, smul_eq_mul, smul_eq_mul, hf0, mul_zero, zero_add] at hc
    rw [hf0, sub_zero, sub_zero, div_le_div_iff₀ hx.1 hy0]
    calc f x * y ≤ (x / y * f y) * y := mul_le_mul_of_nonneg_right hc hy0.le
      _ = f y * x := by field_simp [hy0.ne']
  have hstrict : (f y - f 0) / y < (f γ - f 0) / γ := by
    have hc := hf.2 h0 hγS hγ0.ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have harg : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • γ = y := by
      simp [y, smul_eq_mul]; ring
    rw [harg, hf0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hc
    rw [hf0, sub_zero, sub_zero, div_lt_div_iff₀ hy0 hγ0]
    have hy2 : 2 * y = γ := by dsimp [y]; ring
    calc f y * γ = f y * (2 * y) := by rw [hy2]
      _ < (1 / 2 * f γ) * (2 * y) := mul_lt_mul_of_pos_right hc (mul_pos two_pos hy0)
      _ = f γ * y := by ring
  have hpos : 0 < (f γ - f 0) / γ := lt_of_le_of_lt (hd0.trans hslope_le) hstrict
  rw [hf0, sub_zero] at hpos
  exact (div_pos_iff_of_pos_right hγ0).1 hpos

end Helpers

end Papers.arxiv_2501_08657
