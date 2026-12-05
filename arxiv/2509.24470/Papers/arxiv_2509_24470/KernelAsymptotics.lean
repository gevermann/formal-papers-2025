module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Duc Trong, Bui Thanh Duy, Nguyen Dang
   Minh, "A Source Identification Problem for the Bi-Parabolic Equation Containing a
   Poly-harmonic Operator", arXiv:2509.24470 (arXiv:2509.24470v1),
   https://arxiv.org/abs/2509.24470, DOI: https://doi.org/10.1016/j.bulsci.2025.103736.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24470.KernelAnalytic

import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Decay, Lipschitz Bounds, and Gamma Asymptotics of the Bi-Parabolic Kernel

This module formalizes the decay at infinity, countable `±α` level sets, `L¹(0, T)`-Lipschitz and
`O(ν⁻¹)` bounds, the asymptotic Gamma-function limit (`\label{H-lemma}`), and the singular
endpoint profile class `modelPsi` under standard Lean axioms for `arXiv:2509.24470v1`.

## Main declarations

- **Decay, countable level sets, and Lipschitz bounds**:
  `tendsto_biParabolicKernel_atTop_zero`, `tendsto_biParabolicKernel_atTop_zero_of_integrableOn`,
  `countable_abs_biParabolicKernel_eq_set`, `abs_biParabolicKernel_sub_le`,
  `abs_biParabolicKernel_le`, `mul_abs_biParabolicKernel_le`.
- **Asymptotic Gamma-function limit and example class**:
  `tendsto_rpow_mul_biParabolicKernel_atTop`,
  `tendsto_rpow_mul_biParabolicKernel_atTop_of_integrableOn`,
  `exists_two_sided_biParabolicKernel_bound`, `modelPsi`, `integrableOn_modelPsi`,
  `measure_supportTimeSet_modelPsi_pos`, `tendsto_modelPsi`, `abs_modelPsi_le`,
  `exists_rpow_mul_abs_biParabolicKernel_le`.

## Source correspondence

Formalizes kernel decay, Lipschitz bounds, and asymptotic estimates from `arXiv:2509.24470v1`
(`DDT-source_bulletin-Duy-04-09-20h30.tex`):
- Asymptotic decay as `ν → ∞` (Section 2, lines 300–318) and countable `±α` level sets (Section 3,
  lines 521–525).
- Kernel Lipschitz estimate `\label{Lipschitz}` (Section 4, lines 637–648) and upper bound
  `\label{H-upper-bound}` (Section 4, lines 700–711).
- Asymptotic kernel lemma `\label{H-lemma}` and remarks (Section 5, lines 738–768).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_24470

open MeasureTheory Set Filter
open scoped Topology ENNReal

section BoundsAndDecay

/-- Decay of `biParabolicKernel T ψ ν` to `0` as `ν → ∞` when `0 < T` and
`(T - s) * ψ s` is integrable on `(0, T)`. -/
theorem tendsto_biParabolicKernel_atTop_zero {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume) :
    Tendsto (biParabolicKernel T ψ) atTop (𝓝 0) := by
  change Tendsto (fun ν ↦ biParabolicKernel T ψ ν) atTop (𝓝 0)
  simp_rw [biParabolicKernel_eq_intervalIntegral hT.le]
  let F : ℝ → ℝ → ℝ := fun ν s ↦ Real.exp (-(T - s) * ν) * (T - s) * ψ s
  have hmeas : ∀ᶠ ν in atTop, AEStronglyMeasurable (F ν) (volume.restrict (Set.uIoc 0 T)) :=
    Filter.Eventually.of_forall fun ν ↦ by
      have h1 : Continuous fun s : ℝ ↦ Real.exp (-(T - s) * ν) := by fun_prop
      have h2 : AEStronglyMeasurable (fun s ↦ Real.exp (-(T - s) * ν) * ((T - s) * ψ s))
          (volume.restrict (Set.Ioo 0 T)) :=
        h1.aestronglyMeasurable.fun_mul hψ.aestronglyMeasurable
      have h2' : AEStronglyMeasurable (F ν) (volume.restrict (Set.Ioo 0 T)) :=
        h2.congr (Filter.Eventually.of_forall fun s ↦ by simp [F, mul_assoc])
      rw [Set.uIoc_of_le hT.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact h2'
  have hbound : ∀ᶠ ν in atTop,
      ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 T → ‖F ν s‖ ≤ |(T - s) * ψ s| := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ν hν
    filter_upwards with s hs
    rw [Set.uIoc_of_le hT.le] at hs
    have hnonpos : -(T - s) * ν ≤ 0 := by nlinarith [hs.2]
    have hexp : Real.exp (-(T - s) * ν) ≤ 1 := Real.exp_le_one_iff.mpr hnonpos
    rw [show F ν s = Real.exp (-(T - s) * ν) * ((T - s) * ψ s) by ring,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) hexp
  have hbound_int : IntervalIntegrable (fun s ↦ |(T - s) * ψ s|) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hψ.norm
  have hlim : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 T → Tendsto (fun ν ↦ F ν s) atTop (𝓝 0) := by
    have hne : ∀ᵐ s ∂volume, s ≠ T := by simp [ae_iff]
    filter_upwards [hne] with s hs_ne hs
    rw [Set.uIoc_of_le hT.le] at hs
    have hpos : 0 < T - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hs_ne)
    have ht1 : Tendsto (fun ν : ℝ ↦ -(T - s) * ν) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hpos) tendsto_id
    have ht2 : Tendsto (fun ν : ℝ ↦ Real.exp (-(T - s) * ν)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ht1
    simpa [F, mul_assoc] using ht2.mul_const ((T - s) * ψ s)
  have ht := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s ↦ |(T - s) * ψ s|) hmeas hbound hbound_int hlim
  simpa [F] using ht

/-- Decay of `biParabolicKernel T ψ ν` to `0` as `ν → ∞` when `0 < T` and `ψ` is
integrable on `(0, T)`. -/
theorem tendsto_biParabolicKernel_atTop_zero_of_integrableOn {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) :
    Tendsto (biParabolicKernel T ψ) atTop (𝓝 0) :=
  tendsto_biParabolicKernel_atTop_zero hT (IntegrableOn.mul_sub_of_Ioo hψ)

/-- For any `0 < T`, `ϑ` integrable on `(0, T)`, and `0 < α`, the level set
`{ν : ℝ | 0 ≤ ν ∧ |biParabolicKernel T ϑ ν| = α}` is countable. -/
theorem countable_abs_biParabolicKernel_eq_set {T : ℝ} (hT : 0 < T) {ϑ : ℝ → ℝ}
    (hϑ : IntegrableOn ϑ (Set.Ioo 0 T) volume) {α : ℝ} (hα : 0 < α) :
    {ν : ℝ | 0 ≤ ν ∧ |biParabolicKernel T ϑ ν| = α}.Countable := by
  have hφ := IntegrableOn.mul_sub_of_Ioo hϑ
  have han : AnalyticOnNhd ℝ (biParabolicKernel T ϑ) Set.univ :=
    analyticOnNhd_biParabolicKernel hT hφ
  have hlim : Tendsto (biParabolicKernel T ϑ) atTop (𝓝 0) :=
    tendsto_biParabolicKernel_atTop_zero hT hφ
  have hne : ∀ᶠ ν in atTop, |biParabolicKernel T ϑ ν| < α :=
    (hlim.abs.eventually (gt_mem_nhds (by simpa using hα)))
  obtain ⟨ν₀, hν₀⟩ := hne.exists
  have hpos_ne : biParabolicKernel T ϑ ν₀ - α ≠ 0 := by
    intro h
    have : |biParabolicKernel T ϑ ν₀| = α := by rw [sub_eq_zero.mp h, abs_of_pos hα]
    linarith
  have hneg_ne : biParabolicKernel T ϑ ν₀ + α ≠ 0 := by
    intro h
    have : |biParabolicKernel T ϑ ν₀| = α := by
      rw [eq_neg_of_add_eq_zero_left h, abs_neg, abs_of_pos hα]
    linarith
  have hsub : {ν : ℝ | 0 ≤ ν ∧ |biParabolicKernel T ϑ ν| = α} ⊆
      (⋃ n : ℕ, {ν ∈ Set.Icc (0 : ℝ) n | biParabolicKernel T ϑ ν - α = 0}) ∪
      (⋃ n : ℕ, {ν ∈ Set.Icc (0 : ℝ) n | biParabolicKernel T ϑ ν + α = 0}) := by
    intro ν ⟨h0, hν⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ν
    rcases abs_eq hα.le |>.mp hν with h1 | h1
    · exact Or.inl (Set.mem_iUnion.mpr ⟨n, ⟨h0, hn⟩, sub_eq_zero.mpr h1⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨n, ⟨h0, hn⟩, add_eq_zero_iff_eq_neg.mpr h1⟩)
  refine Set.Countable.mono hsub (Set.Countable.union ?_ ?_)
  · refine Set.countable_iUnion fun n ↦ ?_
    exact ((han.sub analyticOnNhd_const).finite_setOf_mem_and_eq_zero_of_isCompact
      isPreconnected_univ (Set.mem_univ ν₀) hpos_ne isCompact_Icc (Set.subset_univ _)).countable
  · refine Set.countable_iUnion fun n ↦ ?_
    exact ((han.add analyticOnNhd_const).finite_setOf_mem_and_eq_zero_of_isCompact
      isPreconnected_univ (Set.mem_univ ν₀) hneg_ne isCompact_Icc (Set.subset_univ _)).countable

/-- Lipschitz stability of `biParabolicKernel` in `ψ` with respect to
`l1DistOnIoo` for `0 < T`, integrable `ψ, ϑ` on `(0, T)`, and `0 ≤ ν`. -/
theorem abs_biParabolicKernel_sub_le {T : ℝ} (hT : 0 < T) {ψ ϑ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hϑ : IntegrableOn ϑ (Set.Ioo 0 T) volume) {ν : ℝ} (hν : 0 ≤ ν) :
    |biParabolicKernel T ψ ν - biParabolicKernel T ϑ ν| ≤ T * l1DistOnIoo T ψ ϑ := by
  rw [← biParabolicKernel_sub hT hψ hϑ ν, biParabolicKernel_def]
  have hint : IntegrableOn (fun s ↦ Real.exp (-(T - s) * ν) * (T - s) * (ψ s - ϑ s))
      (Set.Ioo 0 T) volume :=
    integrableOn_biParabolicKernel_integrand hT (IntegrableOn.mul_sub_of_Ioo (hψ.sub hϑ)) ν
  calc
    |∫ s in Set.Ioo 0 T, Real.exp (-(T - s) * ν) * (T - s) * (ψ s - ϑ s)|
        ≤ ∫ s in Set.Ioo 0 T, |Real.exp (-(T - s) * ν) * (T - s) * (ψ s - ϑ s)| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun s ↦ Real.exp (-(T - s) * ν) * (T - s) * (ψ s - ϑ s))
    _ ≤ ∫ s in Set.Ioo 0 T, T * |ψ s - ϑ s| := by
        refine setIntegral_mono_on hint.norm ((hψ.sub hϑ).norm.const_mul T)
          measurableSet_Ioo fun s hs ↦ ?_
        have hsub_nonneg : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
        have hsub_le : T - s ≤ T := by linarith [hs.1]
        have hexp_le : Real.exp (-(T - s) * ν) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hsub_nonneg]
        have hprod : Real.exp (-(T - s) * ν) * (T - s) ≤ 1 * T :=
          mul_le_mul hexp_le hsub_le hsub_nonneg zero_le_one
        calc
          Real.exp (-(T - s) * ν) * (T - s) * |ψ s - ϑ s|
              ≤ (1 * T) * |ψ s - ϑ s| := mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
          _ = T * |ψ s - ϑ s| := by ring
    _ = T * l1DistOnIoo T ψ ϑ := by
        rw [integral_const_mul, ← l1DistOnIoo_def]

/-- Pointwise bound `|biParabolicKernel T ψ ν| ≤ T * ∫ s in Set.Ioo 0 T, |ψ s|` for `0 < T`,
`ψ` integrable on `(0, T)`, and `0 ≤ ν`. -/
theorem abs_biParabolicKernel_le {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) {ν : ℝ} (hν : 0 ≤ ν) :
    |biParabolicKernel T ψ ν| ≤ T * ∫ s in Set.Ioo 0 T, |ψ s| := by
  have h := abs_biParabolicKernel_sub_le hT hψ
    (integrableOn_zero : IntegrableOn (0 : ℝ → ℝ) (Set.Ioo 0 T) volume) hν
  have h0 : biParabolicKernel T (fun _ ↦ 0) ν = 0 := by
    simpa [Pi.zero_def] using biParabolicKernel_zero_fun T ν
  rw [h0, sub_zero, l1DistOnIoo_def] at h
  simpa using h

/-- Decay upper bound `ν * |biParabolicKernel T ψ ν| ≤ Real.exp (-1) * ∫ s in Set.Ioo 0 T, |ψ s|`
for `0 < T`, `ψ` integrable on `(0, T)`, and `0 ≤ ν`. -/
theorem mul_abs_biParabolicKernel_le {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) {ν : ℝ} (hν : 0 ≤ ν) :
    ν * |biParabolicKernel T ψ ν| ≤ Real.exp (-1) * ∫ s in Set.Ioo 0 T, |ψ s| := by
  have hint := integrableOn_biParabolicKernel_integrand hT (IntegrableOn.mul_sub_of_Ioo hψ) ν
  have hy_bound : ∀ y : ℝ, y * Real.exp (-y) ≤ Real.exp (-1) := fun y ↦ by
    have h1 : y ≤ Real.exp (y - 1) := by linarith [Real.add_one_le_exp (y - 1)]
    calc
      y * Real.exp (-y) ≤ Real.exp (y - 1) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-1) := by
        rw [← Real.exp_add]
        congr 1
        ring
  rw [biParabolicKernel_def]
  nth_rw 1 [← abs_of_nonneg hν]
  rw [← abs_mul, ← integral_const_mul]
  calc
    |∫ s in Set.Ioo 0 T, ν * (Real.exp (-(T - s) * ν) * (T - s) * ψ s)|
        ≤ ∫ s in Set.Ioo 0 T, |ν * (Real.exp (-(T - s) * ν) * (T - s) * ψ s)| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun s ↦ ν * (Real.exp (-(T - s) * ν) * (T - s) * ψ s))
    _ ≤ ∫ s in Set.Ioo 0 T, Real.exp (-1) * |ψ s| := by
        refine setIntegral_mono_on (hint.const_mul ν).norm (hψ.norm.const_mul _)
          measurableSet_Ioo fun s hs ↦ ?_
        have hsub_nonneg : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
        have heq : |ν * (Real.exp (-(T - s) * ν) * (T - s) * ψ s)| =
            ((T - s) * ν * Real.exp (-((T - s) * ν))) * |ψ s| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hν, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg hsub_nonneg]
          ring_nf
        rw [heq]
        exact mul_le_mul_of_nonneg_right (hy_bound ((T - s) * ν)) (abs_nonneg _)
    _ = Real.exp (-1) * ∫ s in Set.Ioo 0 T, |ψ s| := integral_const_mul _ _

end BoundsAndDecay

section AsymptoticAndModel

private lemma quasiMeasurePreserving_sub_div {T x : ℝ} (hx : 0 < x) :
    QuasiMeasurePreserving (fun y : ℝ ↦ T - y / x)
      (volume.restrict (Set.Ioo 0 (x * T))) (volume.restrict (Set.Ioo 0 T)) := by
  have hqmp_smul : QuasiMeasurePreserving (fun y : ℝ ↦ (-x⁻¹) • y) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (neg_ne_zero.mpr (inv_ne_zero hx.ne'))
  have hqmp_add : QuasiMeasurePreserving (fun u : ℝ ↦ T + u) volume volume :=
    (measurePreserving_add_left volume T).quasiMeasurePreserving
  have hcomp : QuasiMeasurePreserving (fun y : ℝ ↦ T - y / x) volume volume := by
    have heq : (fun y : ℝ ↦ T - y / x) = (fun u : ℝ ↦ T + u) ∘ (fun y : ℝ ↦ (-x⁻¹) • y) := by
      ext y
      simp only [Function.comp_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [heq]
    exact hqmp_add.comp hqmp_smul
  refine hcomp.restrict fun y hy ↦ ?_
  refine ⟨sub_pos.mpr ?_, sub_lt_self T (div_pos hy.1 hx)⟩
  exact (div_lt_iff₀ hx).mpr (by simpa [mul_comm] using hy.2)

/-- Asymptotic Gamma-function limit for `biParabolicKernel T ψ`: if `0 < T`,
`0 < P`, `θ < 2`, `ψ` is a.e.-strongly measurable on `(0, T)`,
`τ ^ θ * ψ (T - τ) → p_T` as `τ → 0⁺`, and `|τ ^ θ * ψ (T - τ)| ≤ P` on `(0, T)`, then
`x ^ (2 - θ) * biParabolicKernel T ψ x → p_T * Real.Gamma (2 - θ)` as `x → ∞`. -/
theorem tendsto_rpow_mul_biParabolicKernel_atTop {T P θ p_T : ℝ} (hT : 0 < T) (hP : 0 < P)
    (hθ : θ < 2) {ψ : ℝ → ℝ}
    (hψMeas : AEStronglyMeasurable ψ (volume.restrict (Set.Ioo 0 T)))
    (hlim : Tendsto (fun τ ↦ τ ^ θ * ψ (T - τ)) (𝓝[>] 0) (𝓝 p_T))
    (hbound : ∀ τ ∈ Set.Ioo 0 T, |τ ^ θ * ψ (T - τ)| ≤ P) :
    Tendsto (fun x ↦ x ^ (2 - θ) * biParabolicKernel T ψ x) atTop
      (𝓝 (p_T * Real.Gamma (2 - θ))) := by
  let G : ℝ → ℝ → ℝ := fun x y ↦
    (Set.Ioo 0 (x * T)).indicator
      (fun y ↦ Real.exp (-y) * y ^ (1 - θ) * ((y / x) ^ θ * ψ (T - y / x))) y
  have heq_int : ∀ᶠ x in atTop,
      x ^ (2 - θ) * biParabolicKernel T ψ x = ∫ y in Set.Ioi 0, G x y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hcomp :
        ∫ s in (0 : ℝ)..T, Real.exp (-(T - s) * x) * (T - s) * ψ s =
          ∫ τ in (0 : ℝ)..T, Real.exp (-τ * x) * τ * ψ (T - τ) := by
      have hc := intervalIntegral.integral_comp_sub_left
        (fun τ ↦ Real.exp (-τ * x) * τ * ψ (T - τ)) T (a := 0) (b := T)
      simp only [sub_self, sub_zero, sub_sub_cancel] at hc
      exact hc
    have hdiv := intervalIntegral.integral_comp_div
      (f := fun τ ↦ Real.exp (-τ * x) * τ * ψ (T - τ)) (a := 0) (b := x * T) hx.ne'
    simp only [zero_div, mul_div_cancel_left₀ _ hx.ne', smul_eq_mul] at hdiv
    have hxT_nonneg : 0 ≤ x * T := mul_nonneg hx.le hT.le
    have hsub_eq :
        x ^ (2 - θ) * ∫ τ in (0 : ℝ)..T, Real.exp (-τ * x) * τ * ψ (T - τ) =
          ∫ y in (0 : ℝ)..(x * T),
            x ^ (2 - θ) * (x⁻¹ * (Real.exp (-(y / x) * x) * (y / x) * ψ (T - y / x))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hdiv,
        inv_mul_cancel_left₀ hx.ne']
    rw [biParabolicKernel_eq_intervalIntegral hT.le, hcomp, hsub_eq,
      intervalIntegral.integral_of_le hxT_nonneg, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    congr 1
    ext y
    by_cases hy : y ∈ Set.Ioo 0 (x * T)
    · have hy_pos : 0 < y := hy.1
      have hy_oi : y ∈ Set.Ioi (0 : ℝ) := hy.1
      simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hy_oi, G]
      rw [neg_mul, mul_comm (y / x) x, mul_div_cancel₀ _ hx.ne']
      have hrpow_id : x ^ (2 - θ) * (x⁻¹ * (y / x)) = x ^ (-θ) * y := by
        rw [div_eq_mul_inv, show x⁻¹ * (y * x⁻¹) = y * (x ^ (-(2 : ℝ))) by
          rw [Real.rpow_neg hx.le, Real.rpow_two]; ring]
        rw [← mul_assoc, mul_comm (x ^ (2 - θ)) y, mul_assoc, ← Real.rpow_add hx]
        ring_nf
      have hrpow_y : y = y ^ (1 - θ) * y ^ θ := by
        rw [← Real.rpow_add hy_pos, sub_add_cancel, Real.rpow_one]
      have hrpow_yx : x ^ (-θ) * y ^ θ = (y / x) ^ θ := by
        rw [Real.div_rpow hy_pos.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv, mul_comm]
      calc
        x ^ (2 - θ) * (x⁻¹ * (Real.exp (-y) * (y / x) * ψ (T - y / x)))
            = Real.exp (-y) * (x ^ (2 - θ) * (x⁻¹ * (y / x))) * ψ (T - y / x) := by ring
        _ = Real.exp (-y) * (x ^ (-θ) * y) * ψ (T - y / x) := by rw [hrpow_id]
        _ = Real.exp (-y) * (x ^ (-θ) * (y ^ (1 - θ) * y ^ θ)) * ψ (T - y / x) := by
              nth_rw 2 [hrpow_y]
        _ = Real.exp (-y) * y ^ (1 - θ) * (x ^ (-θ) * y ^ θ * ψ (T - y / x)) := by ring
        _ = Real.exp (-y) * y ^ (1 - θ) * ((y / x) ^ θ * ψ (T - y / x)) := by rw [hrpow_yx]
    · by_cases hy_oi : y ∈ Set.Ioi (0 : ℝ)
      · simp [G, hy, hy_oi]
      · have hy_not_ioo : y ∉ Set.Ioo 0 (x * T) := fun h ↦ hy_oi h.1
        simp [G, hy_oi, hy_not_ioo]
  have hG_meas : ∀ᶠ x in atTop,
      AEStronglyMeasurable (G x) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo]
    have hqmp := quasiMeasurePreserving_sub_div (T := T) hx
    have hψ_comp : AEStronglyMeasurable (fun y ↦ ψ (T - y / x))
        (volume.restrict (Set.Ioo 0 (x * T))) :=
      hψMeas.comp_quasiMeasurePreserving hqmp
    have hcont : Measurable fun y : ℝ ↦ Real.exp (-y) * y ^ (1 - θ) :=
      (Real.continuous_exp.comp continuous_neg).measurable.mul (measurable_id.pow_const _)
    have hpow : Measurable fun y : ℝ ↦ (y / x) ^ θ :=
      (measurable_id.div_const x).pow_const _
    have hprod : AEStronglyMeasurable
        (fun y ↦ Real.exp (-y) * y ^ (1 - θ) * ((y / x) ^ θ * ψ (T - y / x)))
        (volume.restrict (Set.Ioo 0 (x * T))) :=
      hcont.aestronglyMeasurable.fun_mul (hpow.aestronglyMeasurable.fun_mul hψ_comp)
    rwa [Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
  let bound : ℝ → ℝ := fun y ↦ P * (Real.exp (-y) * y ^ ((2 - θ) - 1))
  have hbound_int : IntegrableOn bound (Set.Ioi 0) volume :=
    (Real.GammaIntegral_convergent (by linarith : 0 < 2 - θ)).const_mul P
  have hG_bound : ∀ᶠ x in atTop,
      ∀ᵐ y ∂volume.restrict (Set.Ioi 0), ‖G x y‖ ≤ bound y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    by_cases hy_mem : y ∈ Set.Ioo 0 (x * T)
    · have hτ : y / x ∈ Set.Ioo 0 T :=
        ⟨div_pos hy_mem.1 hx, (div_lt_iff₀ hx).mpr (by simpa [mul_comm] using hy_mem.2)⟩
      have hb := hbound (y / x) hτ
      have hpre_pos : 0 < Real.exp (-y) * y ^ (1 - θ) :=
        mul_pos (Real.exp_pos (-y)) (Real.rpow_pos_of_pos hy_mem.1 (1 - θ))
      simp only [G, Set.indicator_of_mem hy_mem, Real.norm_eq_abs, bound]
      rw [abs_mul, abs_of_pos hpre_pos, show (2 - θ) - 1 = 1 - θ by ring]
      calc
        Real.exp (-y) * y ^ (1 - θ) * |(y / x) ^ θ * ψ (T - y / x)|
            ≤ Real.exp (-y) * y ^ (1 - θ) * P := mul_le_mul_of_nonneg_left hb hpre_pos.le
        _ = P * (Real.exp (-y) * y ^ (1 - θ)) := mul_comm _ _
    · simp only [G, Set.indicator_of_notMem hy_mem, norm_zero, bound]
      exact mul_nonneg hP.le (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.le _))
  have hG_lim : ∀ᵐ y ∂volume.restrict (Set.Ioi 0),
      Tendsto (fun x ↦ G x y) atTop (𝓝 (Real.exp (-y) * y ^ ((2 - θ) - 1) * p_T)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hdiv_lim : Tendsto (fun x : ℝ ↦ y / x) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop tendsto_id) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_pos hy hx
    have hcomp_lim : Tendsto (fun x : ℝ ↦ (y / x) ^ θ * ψ (T - y / x)) atTop (𝓝 p_T) :=
      hlim.comp hdiv_lim
    have hmain_lim : Tendsto
        (fun x : ℝ ↦ Real.exp (-y) * y ^ (1 - θ) * ((y / x) ^ θ * ψ (T - y / x)))
        atTop (𝓝 (Real.exp (-y) * y ^ ((2 - θ) - 1) * p_T)) := by
      rw [show (2 - θ) - 1 = 1 - θ by ring]
      exact tendsto_const_nhds.mul hcomp_lim
    refine hmain_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (y / T)] with x hx
    have hyxT : y < x * T := (div_lt_iff₀ hT).mp hx
    dsimp only [G]
    exact (Set.indicator_of_mem (show y ∈ Set.Ioo 0 (x * T) from ⟨hy, hyxT⟩)
      (fun y ↦ Real.exp (-y) * y ^ (1 - θ) * ((y / x) ^ θ * ψ (T - y / x)))).symm
  have ht := tendsto_integral_filter_of_dominated_convergence bound hG_meas hG_bound
    hbound_int hG_lim
  have hlim_eq :
      (∫ y in Set.Ioi 0, Real.exp (-y) * y ^ ((2 - θ) - 1) * p_T) =
        p_T * Real.Gamma (2 - θ) := by
    rw [integral_mul_const, Real.Gamma_eq_integral (by linarith : 0 < 2 - θ), mul_comm]
  rw [hlim_eq] at ht
  exact ht.congr' (heq_int.mono fun _ h ↦ h.symm)

/-- Specialization of `tendsto_rpow_mul_biParabolicKernel_atTop` assuming
`IntegrableOn ψ (Set.Ioo 0 T) volume`. -/
theorem tendsto_rpow_mul_biParabolicKernel_atTop_of_integrableOn {T P θ p_T : ℝ} (hT : 0 < T)
    (hP : 0 < P) (hθ : θ < 2) {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hlim : Tendsto (fun τ ↦ τ ^ θ * ψ (T - τ)) (𝓝[>] 0) (𝓝 p_T))
    (hbound : ∀ τ ∈ Set.Ioo 0 T, |τ ^ θ * ψ (T - τ)| ≤ P) :
    Tendsto (fun x ↦ x ^ (2 - θ) * biParabolicKernel T ψ x) atTop
      (𝓝 (p_T * Real.Gamma (2 - θ))) :=
  tendsto_rpow_mul_biParabolicKernel_atTop hT hP hθ hψ.aestronglyMeasurable hlim hbound

/-- Two-sided asymptotic bound for `|biParabolicKernel T ψ ν|` when `p_T ≠ 0`: there exists
`h₀ > 0` such that for all `ν ≥ h₀`,
`(1 / 2) * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)| ≤ |biParabolicKernel T ψ ν|` and
`|biParabolicKernel T ψ ν| ≤ 2 * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)|`. -/
theorem exists_two_sided_biParabolicKernel_bound {T P θ p_T : ℝ} (hT : 0 < T) (hP : 0 < P)
    (hθ : θ < 2) (hp : p_T ≠ 0) {ψ : ℝ → ℝ}
    (hψMeas : AEStronglyMeasurable ψ (volume.restrict (Set.Ioo 0 T)))
    (hlim : Tendsto (fun τ ↦ τ ^ θ * ψ (T - τ)) (𝓝[>] 0) (𝓝 p_T))
    (hbound : ∀ τ ∈ Set.Ioo 0 T, |τ ^ θ * ψ (T - τ)| ≤ P) :
    ∃ h₀ > 0, ∀ ν ≥ h₀,
      (1 / 2) * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)| ≤ |biParabolicKernel T ψ ν| ∧
      |biParabolicKernel T ψ ν| ≤ 2 * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)| := by
  let L : ℝ := |p_T * Real.Gamma (2 - θ)|
  have hL_pos : 0 < L := abs_pos.mpr
    (mul_ne_zero hp (Real.Gamma_pos_of_pos (by linarith)).ne')
  have ht := (tendsto_rpow_mul_biParabolicKernel_atTop hT hP hθ hψMeas hlim hbound).abs
  have h_ev : ∀ᶠ ν in atTop,
      (1 / 2) * L ≤ |ν ^ (2 - θ) * biParabolicKernel T ψ ν| ∧
      |ν ^ (2 - θ) * biParabolicKernel T ψ ν| ≤ 2 * L ∧ 0 < ν := by
    have h_low : ∀ᶠ ν in atTop, (1 / 2) * L < |ν ^ (2 - θ) * biParabolicKernel T ψ ν| :=
      ht.eventually (lt_mem_nhds (by linarith))
    have h_high : ∀ᶠ ν in atTop, |ν ^ (2 - θ) * biParabolicKernel T ψ ν| < 2 * L :=
      ht.eventually (gt_mem_nhds (by linarith))
    filter_upwards [h_low, h_high, eventually_gt_atTop (0 : ℝ)] with ν h1 h2 hν
    exact ⟨h1.le, h2.le, hν⟩
  obtain ⟨h₀, hh₀⟩ := eventually_atTop.mp (h_ev.and (eventually_ge_atTop (1 : ℝ)))
  have hh₀_pos : 0 < h₀ := by linarith [(hh₀ h₀ le_rfl).2]
  refine ⟨h₀, hh₀_pos, fun ν hν ↦ ?_⟩
  obtain ⟨⟨h_low, h_high, hν_pos⟩, _⟩ := hh₀ ν hν
  have hmul_abs : |ν ^ (2 - θ) * biParabolicKernel T ψ ν| =
      ν ^ (2 - θ) * |biParabolicKernel T ψ ν| := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hν_pos _)]
  rw [hmul_abs] at h_low h_high
  have hpow_pos : 0 < ν ^ (θ - 2) := Real.rpow_pos_of_pos hν_pos _
  have hcancel : ν ^ (θ - 2) * (ν ^ (2 - θ) * |biParabolicKernel T ψ ν|) =
      |biParabolicKernel T ψ ν| := by
    rw [← mul_assoc, ← Real.rpow_add hν_pos, show (θ - 2) + (2 - θ) = 0 by ring,
      Real.rpow_zero, one_mul]
  constructor
  · calc
      (1 / 2) * ν ^ (θ - 2) * L = ν ^ (θ - 2) * ((1 / 2) * L) := by ring
      _ ≤ ν ^ (θ - 2) * (ν ^ (2 - θ) * |biParabolicKernel T ψ ν|) :=
          mul_le_mul_of_nonneg_left h_low hpow_pos.le
      _ = |biParabolicKernel T ψ ν| := hcancel
  · calc
      |biParabolicKernel T ψ ν| = ν ^ (θ - 2) * (ν ^ (2 - θ) * |biParabolicKernel T ψ ν|) :=
          hcancel.symm
      _ ≤ ν ^ (θ - 2) * (2 * L) := mul_le_mul_of_nonneg_left h_high hpow_pos.le
      _ = 2 * ν ^ (θ - 2) * L := by ring

/-- Concrete family of admissible singular-endpoint time profiles
`t ↦ (T - t) ^ (-θ) * (b₀ + (T - t) * ξ t)`. -/
def modelPsi (T θ b₀ : ℝ) (ξ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (T - t) ^ (-θ) * (b₀ + (T - t) * ξ t)

/-- Definitional unfolding of `modelPsi`. -/
theorem modelPsi_def (T θ b₀ : ℝ) (ξ : ℝ → ℝ) (t : ℝ) :
    modelPsi T θ b₀ ξ t = (T - t) ^ (-θ) * (b₀ + (T - t) * ξ t) := by
  rfl

/-- For `0 < T`, `θ < 1`, and `ξ` measurable and bounded by `M` on `(0, T)`,
`modelPsi T θ b₀ ξ` is integrable on `(0, T)`. -/
theorem integrableOn_modelPsi {T θ b₀ M : ℝ} (hT : 0 < T) (hθ : θ < 1) {ξ : ℝ → ℝ}
    (hξMeas : AEStronglyMeasurable ξ (volume.restrict (Set.Ioo 0 T)))
    (hξBound : ∀ t ∈ Set.Ioo 0 T, |ξ t| ≤ M) :
    IntegrableOn (modelPsi T θ b₀ ξ) (Set.Ioo 0 T) volume := by
  have hmeas : AEStronglyMeasurable (modelPsi T θ b₀ ξ) (volume.restrict (Set.Ioo 0 T)) := by
    have h1 : Measurable fun t : ℝ ↦ (T - t) ^ (-θ) :=
      (continuous_const.sub continuous_id).measurable.pow_const _
    have h2 : AEStronglyMeasurable (fun t ↦ b₀ + (T - t) * ξ t)
        (volume.restrict (Set.Ioo 0 T)) :=
      aestronglyMeasurable_const.add
        ((continuous_const.sub continuous_id).aestronglyMeasurable.fun_mul hξMeas)
    exact h1.aestronglyMeasurable.fun_mul h2
  have hrpow : IntegrableOn (fun t ↦ (|b₀| + T * M) * (T - t) ^ (-θ)) (Set.Ioo 0 T) volume := by
    have hi : IntervalIntegrable (fun u : ℝ ↦ u ^ (-θ)) volume 0 T :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hisub : IntervalIntegrable (fun t : ℝ ↦ (T - t) ^ (-θ)) volume 0 T := by
      simpa using (hi.comp_sub_left T).symm
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le] at hisub
    exact hisub.const_mul (|b₀| + T * M)
  refine hrpow.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hsub_pos : 0 < T - t := sub_pos.mpr ht.2
  have hsub_le : T - t ≤ T := by linarith [ht.1]
  rw [modelPsi, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hsub_pos _)]
  have hb : |b₀ + (T - t) * ξ t| ≤ |b₀| + T * M := by
    calc
      |b₀ + (T - t) * ξ t| ≤ |b₀| + |(T - t) * ξ t| := abs_add_le _ _
      _ = |b₀| + (T - t) * |ξ t| := by rw [abs_mul, abs_of_pos hsub_pos]
      _ ≤ |b₀| + T * M :=
          add_le_add_right (mul_le_mul hsub_le (hξBound t ht) (abs_nonneg _) hT.le) _
  calc
    (T - t) ^ (-θ) * |b₀ + (T - t) * ξ t|
        ≤ (T - t) ^ (-θ) * (|b₀| + T * M) :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hsub_pos.le _)
    _ = (|b₀| + T * M) * (T - t) ^ (-θ) := mul_comm _ _

/-- For `0 < T`, `b₀ ≠ 0`, and `ξ` bounded by `M` (`0 ≤ M`) on `(0, T)`, the support
`supportTimeSet T (modelPsi T θ b₀ ξ)` has positive Lebesgue measure. -/
theorem measure_supportTimeSet_modelPsi_pos {T θ b₀ M : ℝ} (hT : 0 < T) (hb₀ : b₀ ≠ 0)
    {ξ : ℝ → ℝ} (hM : 0 ≤ M) (hξBound : ∀ t ∈ Set.Ioo 0 T, |ξ t| ≤ M) :
    0 < volume (supportTimeSet T (modelPsi T θ b₀ ξ)) := by
  let δ : ℝ := min T (|b₀| / (M + 1))
  have hδ_pos : 0 < δ := lt_min hT (div_pos (abs_pos.mpr hb₀) (by linarith))
  have hsub : Set.Ioo (T - δ) T ⊆ supportTimeSet T (modelPsi T θ b₀ ξ) := by
    intro t ht
    have ht_Ioo : t ∈ Set.Ioo 0 T := ⟨by linarith [ht.1, min_le_left T (|b₀| / (M + 1))], ht.2⟩
    rw [mem_supportTimeSet_iff]
    refine ⟨ht_Ioo.1, ht_Ioo.2, ?_⟩
    have hsub_pos : 0 < T - t := sub_pos.mpr ht.2
    have hsub_lt : T - t < δ := by linarith [ht.1]
    have hpow_ne : (T - t) ^ (-θ) ≠ 0 := (Real.rpow_pos_of_pos hsub_pos _).ne'
    have hlin_ne : b₀ + (T - t) * ξ t ≠ 0 := by
      have hterm : |(T - t) * ξ t| < |b₀| := by
        calc
          |(T - t) * ξ t| = (T - t) * |ξ t| := by rw [abs_mul, abs_of_pos hsub_pos]
          _ ≤ (T - t) * M := mul_le_mul_of_nonneg_left (hξBound t ht_Ioo) hsub_pos.le
          _ ≤ (T - t) * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hsub_pos.le
          _ < δ * (M + 1) := mul_lt_mul_of_pos_right hsub_lt (by linarith)
          _ ≤ (|b₀| / (M + 1)) * (M + 1) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
          _ = |b₀| := div_mul_cancel₀ _ (by linarith)
      intro hzero
      have heq : b₀ = -((T - t) * ξ t) := eq_neg_of_add_eq_zero_left hzero
      rw [heq, abs_neg] at hterm
      exact (lt_self_iff_false _).mp hterm
    rw [modelPsi]
    exact mul_ne_zero hpow_ne hlin_ne
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_sub_cancel]
  exact ENNReal.ofReal_pos.mpr hδ_pos

/-- Endpoint asymptotic limit `τ ^ θ * modelPsi T θ b₀ ξ (T - τ) → b₀` as `τ → 0⁺` for `0 < T`
and `ξ` bounded by `M` on `(0, T)`. -/
theorem tendsto_modelPsi {T θ b₀ M : ℝ} (hT : 0 < T) {ξ : ℝ → ℝ}
    (hξBound : ∀ t ∈ Set.Ioo 0 T, |ξ t| ≤ M) :
    Tendsto (fun τ ↦ τ ^ θ * modelPsi T θ b₀ ξ (T - τ)) (𝓝[>] 0) (𝓝 b₀) := by
  have heq : ∀ᶠ τ in 𝓝[>] 0,
      τ ^ θ * modelPsi T θ b₀ ξ (T - τ) = b₀ + τ * ξ (T - τ) := by
    have hIoo : Set.Ioo 0 T ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT hT
    filter_upwards [hIoo] with τ hτ
    rw [modelPsi, sub_sub_cancel, ← mul_assoc, ← Real.rpow_add hτ.1, add_neg_cancel,
      Real.rpow_zero, one_mul]
  refine Tendsto.congr' (Filter.EventuallyEq.symm heq) ?_
  have hzero : Tendsto (fun τ : ℝ ↦ τ * ξ (T - τ)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun τ : ℝ ↦ τ * M) ?_ (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    · have h1 : Tendsto (fun τ : ℝ ↦ τ * M) (𝓝[>] 0) (𝓝 (0 * M)) :=
        (continuous_id.mul continuous_const).continuousWithinAt
      simpa using h1
    · filter_upwards [Ioo_mem_nhdsGT hT] with τ hτ
      have hsub_mem : T - τ ∈ Set.Ioo 0 T := ⟨sub_pos.mpr hτ.2, by linarith [hτ.1]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hτ.1]
      exact mul_le_mul_of_nonneg_left (hξBound (T - τ) hsub_mem) hτ.1.le
  simpa using tendsto_const_nhds.add hzero

/-- Uniform bound `|τ ^ θ * modelPsi T θ b₀ ξ (T - τ)| ≤ |b₀| + T * M` for `τ ∈ (0, T)`. -/
theorem abs_modelPsi_le {T θ b₀ M : ℝ} {ξ : ℝ → ℝ} (hξBound : ∀ t ∈ Set.Ioo 0 T, |ξ t| ≤ M)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 T) :
    |τ ^ θ * modelPsi T θ b₀ ξ (T - τ)| ≤ |b₀| + T * M := by
  have hsub_mem : T - τ ∈ Set.Ioo 0 T := ⟨sub_pos.mpr hτ.2, by linarith [hτ.1]⟩
  have hT_nonneg : 0 ≤ T := (hτ.1.trans hτ.2).le
  rw [modelPsi, sub_sub_cancel, ← mul_assoc, ← Real.rpow_add hτ.1, add_neg_cancel,
    Real.rpow_zero, one_mul]
  calc
    |b₀ + τ * ξ (T - τ)| ≤ |b₀| + |τ * ξ (T - τ)| := abs_add_le _ _
    _ = |b₀| + τ * |ξ (T - τ)| := by rw [abs_mul, abs_of_pos hτ.1]
    _ ≤ |b₀| + T * M :=
        add_le_add_right
          (mul_le_mul hτ.2.le (hξBound (T - τ) hsub_mem) (abs_nonneg _) hT_nonneg) _

/-- Polynomial growth bound in the spectral radius parameter `r`: under the asymptotic kernel
hypotheses with `0 < σ` and `p_T ≠ 0`, there exist `c₀ > 0` and `z₁ > 0` such that for all
`r ≥ z₁`, `(r ^ (2 * σ * (2 - θ))) * |biParabolicKernel T ψ (r ^ (2 * σ))| ≤ 2 * c₀`. -/
theorem exists_rpow_mul_abs_biParabolicKernel_le {T P θ p_T σ : ℝ} (hT : 0 < T) (hP : 0 < P)
    (hθ : θ < 2) (hp : p_T ≠ 0) (hσ : 0 < σ) {ψ : ℝ → ℝ}
    (hψMeas : AEStronglyMeasurable ψ (volume.restrict (Set.Ioo 0 T)))
    (hlim : Tendsto (fun τ ↦ τ ^ θ * ψ (T - τ)) (𝓝[>] 0) (𝓝 p_T))
    (hbound : ∀ τ ∈ Set.Ioo 0 T, |τ ^ θ * ψ (T - τ)| ≤ P) :
    ∃ c₀ > 0, ∃ z₁ > 0, ∀ r ≥ z₁,
      (r ^ (2 * σ * (2 - θ))) * |biParabolicKernel T ψ (r ^ (2 * σ))| ≤ 2 * c₀ := by
  obtain ⟨h₀, hh₀, htwo⟩ :=
    exists_two_sided_biParabolicKernel_bound hT hP hθ hp hψMeas hlim hbound
  let c₀ : ℝ := |p_T * Real.Gamma (2 - θ)|
  have hc₀ : 0 < c₀ := abs_pos.mpr
    (mul_ne_zero hp (Real.Gamma_pos_of_pos (by linarith)).ne')
  let z₁ : ℝ := h₀ ^ (1 / (2 * σ))
  have hz₁ : 0 < z₁ := Real.rpow_pos_of_pos hh₀ _
  refine ⟨c₀, hc₀, z₁, hz₁, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hz₁.trans_le hr
  have hν_ge : h₀ ≤ r ^ (2 * σ) := by
    have hpow := Real.rpow_le_rpow hz₁.le hr (by positivity : 0 ≤ 2 * σ)
    have hz₁_pow : z₁ ^ (2 * σ) = h₀ := by
      simp only [z₁]
      rw [← Real.rpow_mul hh₀.le, one_div_mul_cancel (by positivity : 2 * σ ≠ 0),
        Real.rpow_one]
    rwa [hz₁_pow] at hpow
  have hupper := (htwo (r ^ (2 * σ)) hν_ge).2
  have hcancel : r ^ (2 * σ * (2 - θ)) * (r ^ (2 * σ)) ^ (θ - 2) = 1 := by
    rw [← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos,
      show 2 * σ * (2 - θ) + 2 * σ * (θ - 2) = 0 by ring, Real.rpow_zero]
  calc
    r ^ (2 * σ * (2 - θ)) * |biParabolicKernel T ψ (r ^ (2 * σ))|
        ≤ r ^ (2 * σ * (2 - θ)) * (2 * (r ^ (2 * σ)) ^ (θ - 2) * c₀) :=
          mul_le_mul_of_nonneg_left hupper (Real.rpow_nonneg hr_pos.le _)
    _ = 2 * c₀ * (r ^ (2 * σ * (2 - θ)) * (r ^ (2 * σ)) ^ (θ - 2)) := by ring
    _ = 2 * c₀ := by rw [hcancel, mul_one]

end AsymptoticAndModel

end Papers.arxiv_2509_24470

end
