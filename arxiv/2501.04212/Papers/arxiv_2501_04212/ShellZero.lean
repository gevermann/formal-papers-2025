module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04212.ShellExt

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical `ρ = 0` Proliferating-Shell Radial Cauchy Solver

This module constructs and verifies the canonical `ρ = 0` radial Cauchy solution `shellSolZero`
on `[0, +∞)` solving `v''(r) + (2 / r) v'(r) = f(v(r))` with `v(0) = σ̂` and `v'(0⁺) = 0` for
Junde Wu, Hao Xu, and Yuehong Zhuang, *Analysis of a nonlinear free boundary problem modeling the
radial growth of two-layer tumors* (`arXiv:2501.04212`).

## Main declarations

- `Papers.arxiv_2501_04212.shellSolZero`: canonical `ρ = 0` solution on `[0, +∞)` satisfying
  `v(0) = σ̂`, `v'(0⁺) = 0`, `σ̂ ≤ v(r)`, `C²((0, +∞))`, and uniqueness against
  `IsProliferatingIVP f σ₀ σHat 0 0 b v`.
- `Papers.arxiv_2501_04212.shellSolZero_isProliferatingIVP`: full verification that
  `shellSolZero` solves `IsProliferatingIVP f σ₀ σHat 0 0 b`.

## Source correspondence

- `main.tex`, Section 2 and
  Section 4.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2501_04212

/-- Canonical solution `v₀(r)` of `v'' + (2 / r) v' = fExt(v)` on `[0, +∞)` with `v₀(0) = σHat`
and `v₀'(0⁺) = 0`. -/
noncomputable def shellSolZero (f : ℝ → ℝ) (σ₀ σHat r : ℝ) : ℝ :=
  @dite _ (IsConsumptionRate f σ₀ ∧ 0 ≤ r) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_zero_volterra_sol_on_Icc h.1 h.2 σHat) r)
    (fun _ ↦ σHat)

theorem shellSolZero_def (f : ℝ → ℝ) (σ₀ σHat r : ℝ) :
    shellSolZero f σ₀ σHat r =
      @dite _ (IsConsumptionRate f σ₀ ∧ 0 ≤ r) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (exists_zero_volterra_sol_on_Icc h.1 h.2 σHat) r)
        (fun _ ↦ σHat) := rfl

private lemma shellSolZero_eq_on_Icc {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    {T : ℝ} (hT : 0 ≤ T) (σHat : ℝ) :
    EqOn (shellSolZero f σ₀ σHat)
      (Classical.choose (exists_zero_volterra_sol_on_Icc hf hT σHat)) (Icc 0 T) := by
  intro r hr
  have hr0 : 0 ≤ r := hr.1
  rw [shellSolZero_def, dite_eq_left ⟨hf, hr0⟩]
  set vT := Classical.choose (exists_zero_volterra_sol_on_Icc hf hT σHat)
  set vr := Classical.choose (exists_zero_volterra_sol_on_Icc hf hr0 σHat)
  have hvT := Classical.choose_spec (exists_zero_volterra_sol_on_Icc hf hT σHat)
  have hvr := Classical.choose_spec (exists_zero_volterra_sol_on_Icc hf hr0 σHat)
  exact (eq_of_zero_volterra_on_Icc hf hr0 hvr.1 (hvT.1.mono (Icc_subset_Icc_right hr.2)) hvr.2
    fun s hs ↦ hvT.2 s ⟨hs.1, hs.2.trans hr.2⟩) (right_mem_Icc.mpr hr0)

theorem continuousOn_shellSolZero {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) : ContinuousOn (shellSolZero f σ₀ σHat) (Ici 0) := by
  intro r hr
  have hr0 : 0 ≤ r := hr
  have hT : 0 ≤ r + 1 := by linarith
  have hvT := Classical.choose_spec (exists_zero_volterra_sol_on_Icc hf hT σHat)
  have heq : EqOn (shellSolZero f σ₀ σHat)
      (Classical.choose (exists_zero_volterra_sol_on_Icc hf hT σHat)) (Icc 0 (r + 1)) :=
    shellSolZero_eq_on_Icc hf hT σHat
  have hc : ContinuousWithinAt (shellSolZero f σ₀ σHat) (Icc 0 (r + 1)) r :=
    (hvT.1 r ⟨hr0, by linarith⟩).congr (fun s hs ↦ heq hs) (heq ⟨hr0, by linarith⟩)
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · exact hc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 0 + 1))
  · exact (hc.continuousAt (Icc_mem_nhds hr_pos (by linarith))).continuousWithinAt

@[simp]
theorem shellSolZero_at_zero {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) : shellSolZero f σ₀ σHat 0 = σHat := by
  have heq := shellSolZero_eq_on_Icc hf le_rfl σHat
  have hv := Classical.choose_spec (exists_zero_volterra_sol_on_Icc hf le_rfl σHat)
  rw [heq (left_mem_Icc.mpr le_rfl), hv.2 0 (left_mem_Icc.mpr le_rfl)]
  simp

theorem shellSolZero_eq_integral {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    shellSolZero f σ₀ σHat r =
      σHat + ∫ α in (0 : ℝ)..r, zeroVolterraRHS f σ₀ (shellSolZero f σ₀ σHat) α := by
  have hv := Classical.choose_spec (exists_zero_volterra_sol_on_Icc hf hr σHat)
  have heq := shellSolZero_eq_on_Icc hf hr σHat
  rw [heq (right_mem_Icc.mpr hr), hv.2 r (right_mem_Icc.mpr hr)]
  congr 1
  refine intervalIntegral.integral_congr fun α hα ↦ ?_
  rw [uIcc_of_le hr] at hα
  simp only [zeroVolterraRHS_def]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le zero_le_one] at hu
  have hαu : α * u ∈ Icc 0 r :=
    ⟨mul_nonneg hα.1 hu.1, (mul_le_mul hα.2 hu.2 hu.1 hr).trans_eq (mul_one r)⟩
  exact congrArg (fun x ↦ u ^ 2 * fExt f σ₀ x) (heq hαu).symm

theorem continuousOn_zeroVolterraRHS_shellSolZero {f : ℝ → ℝ} {σ₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (σHat : ℝ) :
    ContinuousOn (zeroVolterraRHS f σ₀ (shellSolZero f σ₀ σHat)) (Ici 0) := by
  intro r hr
  have hr0 : 0 ≤ r := hr
  have hT : 0 ≤ r + 1 := by linarith
  let w : ℝ → ℝ := fun s ↦ shellSolZero f σ₀ σHat (projIcc 0 (r + 1) hT s)
  have hw : Continuous w :=
    (continuousOn_shellSolZero hf σHat).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (projIcc 0 (r + 1) hT s).2.1
  have hcw := (continuous_zeroVolterraRHS hf hw).continuousOn r (mem_univ r)
  have heq : EqOn (zeroVolterraRHS f σ₀ (shellSolZero f σ₀ σHat)) (zeroVolterraRHS f σ₀ w)
      (Icc 0 (r + 1)) := fun s hs ↦ by
    simp only [zeroVolterraRHS_def]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    have hsu : s * u ∈ Icc 0 (r + 1) :=
      ⟨mul_nonneg hs.1 hu.1, (mul_le_mul hs.2 hu.2 hu.1 hT).trans_eq (mul_one _)⟩
    simp [w, projIcc_of_mem hT hsu]
  have hcIcc : ContinuousWithinAt (zeroVolterraRHS f σ₀ (shellSolZero f σ₀ σHat))
      (Icc 0 (r + 1)) r :=
    (hcw.mono (subset_univ _)).congr (fun s hs ↦ heq hs) (heq ⟨hr0, by linarith⟩)
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · exact hcIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 0 + 1))
  · exact (hcIcc.continuousAt (Icc_mem_nhds hr_pos (by linarith))).continuousWithinAt

theorem hasDerivWithinAt_shellSolZero {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt (shellSolZero f σ₀ σHat)
      (zeroVolterraRHS f σ₀ (shellSolZero f σ₀ σHat) r) (Ici 0) r := by
  have hT : 0 ≤ r + 1 := by linarith
  let w : ℝ → ℝ := fun s ↦ shellSolZero f σ₀ σHat (projIcc 0 (r + 1) hT s)
  have hw : Continuous w :=
    (continuousOn_shellSolZero hf σHat).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (projIcc 0 (r + 1) hT s).2.1
  have hgw := continuous_zeroVolterraRHS hf hw
  have hprim : HasDerivAt (fun x : ℝ ↦ σHat + ∫ α in (0 : ℝ)..x, zeroVolterraRHS f σ₀ w α)
      (zeroVolterraRHS f σ₀ w r) r :=
    (hgw.integral_hasStrictDerivAt 0 r).hasDerivAt.const_add σHat
  have hgw_eq : zeroVolterraRHS f σ₀ w r =
      zeroVolterraRHS f σ₀ (shellSolZero f σ₀ σHat) r := by
    simp only [zeroVolterraRHS_def]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    have hru : r * u ∈ Icc 0 (r + 1) :=
      ⟨mul_nonneg hr hu.1, (mul_le_mul (by linarith) hu.2 hu.1 hT).trans_eq (mul_one _)⟩
    simp [w, projIcc_of_mem hT hru]
  rw [hgw_eq] at hprim
  have heq : EqOn (shellSolZero f σ₀ σHat)
      (fun x ↦ σHat + ∫ α in (0 : ℝ)..x, zeroVolterraRHS f σ₀ w α) (Icc 0 (r + 1)) := by
    intro x hx
    rw [shellSolZero_eq_integral hf σHat hx.1]
    congr 1
    refine intervalIntegral.integral_congr fun α hα ↦ ?_
    rw [uIcc_of_le hx.1] at hα
    simp only [zeroVolterraRHS_def]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    have hαu : α * u ∈ Icc 0 (r + 1) :=
      ⟨mul_nonneg hα.1 hu.1, (mul_le_mul (hα.2.trans hx.2) hu.2 hu.1 hT).trans_eq (mul_one _)⟩
    simp [w, projIcc_of_mem hT hαu]
  have hdIcc := (hprim.hasDerivWithinAt.mono Icc_subset_Ici_self).congr heq (heq ⟨hr, by linarith⟩)
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · exact hdIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 0 + 1))
  · exact (hdIcc.hasDerivAt (Icc_mem_nhds hr_pos (by linarith))).hasDerivWithinAt

theorem shellSolZero_ge_sigmaHat {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    {σHat : ℝ} (hHat : σ₀ ≤ σHat) {r : ℝ} (hr : 0 ≤ r) :
    σHat ≤ shellSolZero f σ₀ σHat r := by
  by_contra hlt
  push Not at hlt
  set v := shellSolZero f σ₀ σHat
  have hv_zero : v 0 = σHat := shellSolZero_at_zero hf σHat
  have hcont : ContinuousOn v (Icc 0 r) :=
    (continuousOn_shellSolZero hf σHat).mono Icc_subset_Ici_self
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨r, right_mem_Icc.mpr hr⟩ hcont
  have hv_min : v r₀ < σHat := lt_of_le_of_lt (hmin (right_mem_Icc.mpr hr)) hlt
  have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀.1 fun h ↦ by
    rw [← h, hv_zero] at hv_min
    exact lt_irrefl _ hv_min
  obtain ⟨Mf, hMf0, hMf_lip, _⟩ := exists_lipschitz_fExt hf
  set S : Set ℝ := {s ∈ Icc 0 r | v s < σHat}
  have hrS : r ∈ S := ⟨right_mem_Icc.mpr hr, hlt⟩
  have hS_ne : S.Nonempty := ⟨r, hrS⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  set b : ℝ := sInf S
  have hb0 : 0 ≤ b := le_csInf hS_ne fun _ hs ↦ hs.1.1
  have hbr : b ≤ r := csInf_le hS_bdd hrS
  have hv_ge_left : ∀ s ∈ Ico 0 b, σHat ≤ v s := fun s hs ↦ by
    by_contra hs_lt
    push Not at hs_lt
    have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hbr⟩, hs_lt⟩
    have := csInf_le hS_bdd hsS
    linarith [hs.2]
  have hvb_le : v b ≤ σHat := by
    have hb_cl : b ∈ closure S := csInf_mem_closure hS_ne hS_bdd
    have hS_sub : S ⊆ Icc 0 r := fun _ hs ↦ hs.1
    have hcl_sub : closure S ⊆ Icc 0 r := isClosed_Icc.closure_subset_iff.mpr hS_sub
    have hcont_cl : ContinuousOn v (closure S) := hcont.mono hcl_sub
    have hlim : Tendsto v (𝓝[S] b) (𝓝 (v b)) :=
      (hcont_cl.continuousWithinAt hb_cl).mono_left (nhdsWithin_mono b subset_closure)
    have hne : (𝓝[S] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb_cl
    exact le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hs.2.le)
  have hvb_eq : v b = σHat := by
    apply le_antisymm hvb_le
    by_contra hvb_lt
    push Not at hvb_lt
    have hb_pos : 0 < b := lt_of_le_of_ne hb0 fun h ↦ by
      rw [← h, hv_zero] at hvb_lt
      exact lt_irrefl _ hvb_lt
    have hc_b : ContinuousWithinAt v (Icc 0 r) b := hcont b ⟨hb0, hbr⟩
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousWithinAt_iff.mp hc_b (σHat - v b) (by linarith)
    set s₀ : ℝ := max 0 (b - δ₀ / 2)
    have hs₀_mem : s₀ ∈ Icc 0 r := ⟨le_max_left _ _, (max_le hb0 (by linarith)).trans hbr⟩
    have hs₀_lt : s₀ < b := max_lt hb_pos (by linarith)
    have hs₀_dist : dist s₀ b < δ₀ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₀_lt), neg_sub]
      linarith [le_max_right 0 (b - δ₀ / 2)]
    have hvs₀ : v s₀ < σHat := by
      have hd := hball hs₀_mem hs₀_dist
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    linarith [hv_ge_left s₀ ⟨hs₀_mem.1, hs₀_lt⟩]
  have hb_lt_r : b < r := lt_of_le_of_ne hbr fun h ↦ by linarith [h ▸ hvb_eq]
  set δ : ℝ := 1 / (2 * (r + 1) * (Mf + 1))
  have hδ : 0 < δ := by positivity
  set T₁ : ℝ := min r (b + δ)
  have hb_lt_T₁ : b < T₁ := lt_min hb_lt_r (by linarith)
  have hT₁_le_r : T₁ ≤ r := min_le_left _ _
  have hcont_m : ContinuousOn (fun t ↦ max (σHat - v t) 0) (Icc b T₁) :=
    ContinuousOn.sup (continuousOn_const.sub (hcont.mono (Icc_subset_Icc hb0 hT₁_le_r)))
      continuousOn_const
  obtain ⟨t₀, ht₀, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨b, left_mem_Icc.mpr hb_lt_T₁.le⟩ hcont_m
  set M : ℝ := max (σHat - v t₀) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by
    obtain ⟨s₁, hs₁S, hs₁_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hb_lt_T₁
    have hs₁_ge : b ≤ s₁ := csInf_le hS_bdd hs₁S
    have hs₁_mem : s₁ ∈ Icc b T₁ := ⟨hs₁_ge, hs₁_lt.le⟩
    have h1 : 0 < σHat - v s₁ := sub_pos.mpr hs₁S.2
    exact lt_of_lt_of_le (h1.trans_le (le_max_left _ _)) (ht₀_max hs₁_mem)
  have hM_ge : ∀ t ∈ Icc b T₁, σHat - v t ≤ M := fun t ht ↦
    (le_max_left _ _).trans (ht₀_max ht)
  have hge_all : ∀ s ∈ Icc 0 T₁, -Mf * M ≤ fExt f σ₀ (v s) := fun s hs ↦ by
    by_cases hsb : s ≤ b
    · have hvs : σHat ≤ v s := by
        rcases eq_or_lt_of_le hsb with rfl | hslt
        · exact hvb_eq.ge
        · exact hv_ge_left s ⟨hs.1, hslt⟩
      have hf1 : 0 ≤ fExt f σ₀ (v s) := by
        rw [fExt_eq_of_ge (hHat.trans hvs)]
        exact hf.nonneg (hHat.trans hvs)
      have hneg : -Mf * M ≤ 0 := by nlinarith
      exact hneg.trans hf1
    · push Not at hsb
      by_cases hvs : σHat ≤ v s
      · have hf1 : 0 ≤ fExt f σ₀ (v s) := by
          rw [fExt_eq_of_ge (hHat.trans hvs)]
          exact hf.nonneg (hHat.trans hvs)
        have hneg : -Mf * M ≤ 0 := by nlinarith
        exact hneg.trans hf1
      · push Not at hvs
        have hs_mem : s ∈ Icc b T₁ := ⟨hsb.le, hs.2⟩
        have hdiff_le : fExt f σ₀ σHat - fExt f σ₀ (v s) ≤ Mf * M := by
          have h1 : |fExt f σ₀ σHat - fExt f σ₀ (v s)| ≤ Mf * |σHat - v s| := by
            simpa [Real.dist_eq, Real.coe_toNNReal _ hMf0] using hMf_lip.dist_le_mul σHat (v s)
          have h2 : |σHat - v s| = σHat - v s := abs_of_pos (sub_pos.mpr hvs)
          rw [h2] at h1
          exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left (hM_ge s hs_mem) hMf0))
        have hfHat : 0 ≤ fExt f σ₀ σHat := by
          rw [fExt_eq_of_ge hHat]; exact hf.nonneg hHat
        linarith
  have hcont_rhs := continuousOn_zeroVolterraRHS_shellSolZero hf σHat
  have hv_t₀ : v t₀ - σHat = ∫ α in b..t₀, zeroVolterraRHS f σ₀ v α := by
    have h0b : v b = σHat + ∫ α in (0 : ℝ)..b, zeroVolterraRHS f σ₀ v α :=
      shellSolZero_eq_integral hf σHat hb0
    have h0t₀ : v t₀ = σHat + ∫ α in (0 : ℝ)..t₀, zeroVolterraRHS f σ₀ v α :=
      shellSolZero_eq_integral hf σHat (hb0.trans ht₀.1)
    have hint1 : IntervalIntegrable (zeroVolterraRHS f σ₀ v) volume 0 b :=
      (hcont_rhs.mono fun _ (hx : _ ∈ Icc 0 b) ↦ hx.1).intervalIntegrable_of_Icc hb0
    have hint2 : IntervalIntegrable (zeroVolterraRHS f σ₀ v) volume b t₀ :=
      (hcont_rhs.mono fun _ (hx : _ ∈ Icc b t₀) ↦ hb0.trans hx.1).intervalIntegrable_of_Icc ht₀.1
    have hsum := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    linarith
  have hint_lower : -(1 / 6 : ℝ) * M ≤ ∫ α in b..t₀, zeroVolterraRHS f σ₀ v α := by
    have hconst : ∫ _ in b..t₀, (-r * Mf * M / 3 : ℝ) ≤ ∫ α in b..t₀, zeroVolterraRHS f σ₀ v α := by
      refine intervalIntegral.integral_mono_on ht₀.1 continuousOn_const.intervalIntegrable
        ((hcont_rhs.mono fun _ (hx : _ ∈ Icc b t₀) ↦
          hb0.trans hx.1).intervalIntegrable_of_Icc ht₀.1)
        fun α hα ↦ ?_
      have hα0 : 0 ≤ α := hb0.trans hα.1
      have hαT₁ : α ≤ T₁ := hα.2.trans ht₀.2
      have hαr : α ≤ r := hαT₁.trans hT₁_le_r
      have hcont_u : ContinuousOn (fun u : ℝ ↦ u ^ 2 * fExt f σ₀ (v (α * u))) (Icc 0 1) := by
        have hv_c : ContinuousOn (fun u : ℝ ↦ v (α * u)) (Icc 0 1) :=
          (continuousOn_shellSolZero hf σHat).comp (continuous_const.mul continuous_id).continuousOn
            fun u hu ↦ mul_nonneg hα0 hu.1
        have hf_c : ContinuousOn (fun u : ℝ ↦ fExt f σ₀ (v (α * u))) (Icc 0 1) :=
          (contDiff_fExt hf).continuous.comp_continuousOn hv_c
        exact (continuousOn_pow 2).mul hf_c
      have hin : ∫ u in (0 : ℝ)..1, u ^ 2 * (-Mf * M) ≤
          ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (v (α * u)) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (hcont_u.intervalIntegrable_of_Icc zero_le_one) fun u hu ↦
            mul_le_mul_of_nonneg_left (hge_all (α * u) ⟨mul_nonneg hα0 hu.1,
              (mul_le_mul hαT₁ hu.2 hu.1 (hb0.trans (ht₀.1.trans ht₀.2))).trans_eq (mul_one T₁)⟩)
              (sq_nonneg u)
      have heval_u : ∫ u in (0 : ℝ)..1, u ^ 2 * (-Mf * M) = -Mf * M / 3 := by
        rw [intervalIntegral.integral_mul_const, integral_pow]
        norm_num
        ring
      rw [heval_u] at hin
      calc (-r * Mf * M / 3 : ℝ) = r * (-Mf * M / 3) := by ring
        _ ≤ α * (-Mf * M / 3) := by
            have hneg : -Mf * M / 3 ≤ 0 := by nlinarith
            nlinarith
        _ ≤ α * ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (v (α * u)) :=
            mul_le_mul_of_nonneg_left hin hα0
    have hval : ∫ _ in b..t₀, (-r * Mf * M / 3 : ℝ) = (t₀ - b) * (-r * Mf * M / 3) := by
      simp [smul_eq_mul]; ring
    rw [hval] at hconst
    have htb : t₀ - b ≤ δ := by linarith [ht₀.2, min_le_right r (b + δ)]
    have hbound1 : -(1 / 6 : ℝ) * M ≤ (t₀ - b) * (-r * Mf * M / 3) := by
      have hpos1 : (t₀ - b) * (r * Mf / 3) ≤ δ * (r * Mf / 3) :=
        mul_le_mul_of_nonneg_right htb (by positivity)
      have hpos2 : δ * (r * Mf / 3) ≤ 1 / 6 := by
        have hr1 : r ≤ r + 1 := by linarith
        have hMf1 : Mf ≤ Mf + 1 := by linarith
        have hden : 0 < (r + 1) * (Mf + 1) := by positivity
        calc δ * (r * Mf / 3) = (r * Mf) / (6 * ((r + 1) * (Mf + 1))) := by
              dsimp [δ]; field_simp [hden.ne']; ring
          _ ≤ ((r + 1) * (Mf + 1)) / (6 * ((r + 1) * (Mf + 1))) := by
              gcongr
          _ = 1 / 6 := by field_simp [hden.ne']
      have hle := mul_le_mul_of_nonneg_right (hpos1.trans hpos2) hM_nn
      linarith
    exact hbound1.trans hconst
  have hM_le : M ≤ 1 / 6 * M := by
    have h1 : σHat - v t₀ ≤ 1 / 6 * M := by linarith
    exact max_le h1 (by positivity)
  linarith

theorem shellSolZero_deriv_eq_div_sq {f : ℝ → ℝ} {σ₀ : ℝ} (_hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {r : ℝ} (hr : 0 < r) :
    zeroVolterraRHS f σ₀ (shellSolZero f σ₀ σHat) r =
      (1 / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * fExt f σ₀ (shellSolZero f σ₀ σHat s) := by
  rw [zeroVolterraRHS_def]
  set v := shellSolZero f σ₀ σHat
  have h1 : r * ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (v (r * u)) =
      (1 / r ^ 2) * (r * ∫ u in (0 : ℝ)..1, (r * u) ^ 2 * fExt f σ₀ (v (r * u))) := by
    have h2 : ∫ u in (0 : ℝ)..1, (r * u) ^ 2 * fExt f σ₀ (v (r * u)) =
        r ^ 2 * ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (v (r * u)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      ring
    rw [h2]
    field_simp [hr.ne']
  rw [h1]
  congr 1
  have hcov := intervalIntegral.integral_comp_mul_left
    (fun s ↦ s ^ 2 * fExt f σ₀ (v s)) (a := (0 : ℝ)) (b := 1) hr.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hcov
  rw [hcov, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

theorem hasDerivAt_shellSolZero_pos {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (shellSolZero f σ₀ σHat)
      (zeroVolterraRHS f σ₀ (shellSolZero f σ₀ σHat) r) r :=
  (hasDerivWithinAt_shellSolZero hf σHat hr.le).hasDerivAt (Ici_mem_nhds hr)

theorem hasDerivAt_deriv_shellSolZero_pos {f : ℝ → ℝ} {σ₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (σHat : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (shellSolZero f σ₀ σHat))
      (fExt f σ₀ (shellSolZero f σ₀ σHat r) -
        2 / r * deriv (shellSolZero f σ₀ σHat) r) r := by
  set v := shellSolZero f σ₀ σHat
  have heq : ∀ x ∈ Ioi (0 : ℝ), deriv v x =
      (1 / x ^ 2) * ∫ s in (0 : ℝ)..x, s ^ 2 * fExt f σ₀ (v s) := fun x hx ↦ by
    rw [(hasDerivAt_shellSolZero_pos hf σHat hx).deriv]
    exact shellSolZero_deriv_eq_div_sq hf σHat hx
  let w : ℝ → ℝ := fun s ↦ if 0 ≤ s then s ^ 2 * fExt f σ₀ (v s) else 0
  have hw_cont : ContinuousOn w (Ici 0) := by
    have hc : ContinuousOn (fun s ↦ s ^ 2 * fExt f σ₀ (v s)) (Ici 0) :=
      (continuousOn_pow 2).mul
        ((contDiff_fExt hf).continuous.comp_continuousOn (continuousOn_shellSolZero hf σHat))
    exact hc.congr fun s hs ↦ ite_eq_left hs
  have hw_at : ContinuousAt w r := hw_cont.continuousAt (Ici_mem_nhds hr)
  have hw_int : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, w s) (w r) r := by
    have hsm : StronglyMeasurableAtFilter w (𝓝 r) volume := by
      obtain ⟨s, hs, hsm⟩ := ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin hw_cont
        measurableSet_Ici r
      rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hr)] at hs
      exact ⟨s, hs, hsm⟩
    exact intervalIntegral.integral_hasDerivAt_right
      ((hw_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr.le) hsm hw_at
  have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    convert h1.inv (pow_ne_zero 2 hr.ne') using 1
  have hprod := hinv.mul hw_int
  have hwr : w r = r ^ 2 * fExt f σ₀ (v r) := ite_eq_left hr.le
  have hderiv_val : deriv v r = (r ^ 2)⁻¹ * ∫ s in (0 : ℝ)..r, w s := by
    rw [heq r hr, one_div]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.le] at hs
    exact (ite_eq_left hs.1).symm
  have hcongr : ∀ x ∈ Ioi (0 : ℝ), deriv v x = (x ^ 2)⁻¹ * ∫ s in (0 : ℝ)..x, w s := fun x hx ↦ by
    rw [heq x hx, one_div]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx.le] at hs
    exact (ite_eq_left hs.1).symm
  refine (hprod.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hr) hcongr)).congr_deriv ?_
  rw [hwr, hderiv_val]
  field_simp [hr.ne']
  ring

theorem contDiffOn_shellSolZero_Ioi {f : ℝ → ℝ} {σ₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (σHat : ℝ) :
    ContDiffOn ℝ 2 (shellSolZero f σ₀ σHat) (Ioi 0) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun r hr ↦
      (hasDerivAt_shellSolZero_pos hf σHat hr).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  refine ⟨fun r hr ↦
      (hasDerivAt_deriv_shellSolZero_pos hf σHat hr).differentiableAt.differentiableWithinAt,
    ?_⟩
  have hderiv_eq : EqOn (derivWithin (deriv (shellSolZero f σ₀ σHat)) (Ioi 0))
      (fun r ↦ fExt f σ₀ (shellSolZero f σ₀ σHat r) -
        2 / r * deriv (shellSolZero f σ₀ σHat) r) (Ioi 0) := fun r hr ↦ by
    rw [derivWithin_of_isOpen isOpen_Ioi hr, (hasDerivAt_deriv_shellSolZero_pos hf σHat hr).deriv]
  refine ContinuousOn.congr ?_ hderiv_eq
  have hc_v : ContinuousOn (shellSolZero f σ₀ σHat) (Ioi 0) :=
    (continuousOn_shellSolZero hf σHat).mono Ioi_subset_Ici_self
  have hc_dv : ContinuousOn (deriv (shellSolZero f σ₀ σHat)) (Ioi 0) := by
    refine ContinuousOn.congr (continuousOn_zeroVolterraRHS_shellSolZero hf σHat |>.mono
      Ioi_subset_Ici_self) fun r hr ↦ (hasDerivAt_shellSolZero_pos hf σHat hr).deriv
  have hc_f : ContinuousOn (fun r ↦ fExt f σ₀ (shellSolZero f σ₀ σHat r)) (Ioi 0) :=
    (contDiff_fExt hf).continuous.comp_continuousOn hc_v
  have hc_2r : ContinuousOn (fun r : ℝ ↦ 2 / r) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun r hr ↦ hr.ne'
  exact hc_f.sub (hc_2r.mul hc_dv)

theorem shellSolZero_isProliferatingIVP {f : ℝ → ℝ} {σ₀ σHat b : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ ≤ σHat) (hb : 0 < b) :
    IsProliferatingIVP f σ₀ σHat 0 0 b (shellSolZero f σ₀ σHat) where
  rho_lt := hb
  continuousOn := (continuousOn_shellSolZero hf σHat).mono Ico_subset_Ici_self
  contDiffOn_Ioo := (contDiffOn_shellSolZero_Ioi hf σHat).mono Ioo_subset_Ioi_self
  ge_sigma0 r hr := hHat.trans (shellSolZero_ge_sigmaHat hf hHat hr.1)
  at_rho := shellSolZero_at_zero hf σHat
  derivWithin_rho := by
    have h0 := (hasDerivWithinAt_shellSolZero hf σHat le_rfl).mono
      (fun (_ : ℝ) (hx : _ ∈ Ico 0 b) ↦ hx.1)
    simpa [zeroVolterraRHS_def] using h0
  ode r hr := by
    rw [radialLaplacian_def, (hasDerivAt_deriv_shellSolZero_pos hf σHat hr.1).deriv,
      fExt_eq_of_ge (hHat.trans (shellSolZero_ge_sigmaHat hf hHat hr.1.le))]
    ring

theorem eq_shellSolZero_of_isProliferatingIVP {f : ℝ → ℝ} {σ₀ σHat b : ℝ} {v : ℝ → ℝ}
    (hf : IsConsumptionRate f σ₀) (hv : IsProliferatingIVP f σ₀ σHat 0 0 b v) :
    EqOn v (shellSolZero f σ₀ σHat) (Ico 0 b) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · rw [hv.at_rho, shellSolZero_at_zero hf]
  · set T : ℝ := r
    have hT : 0 < T := hr_pos
    have hT_lt : T < b := hr.2
    have hcont_v : ContinuousOn v (Icc 0 T) := hv.continuousOn.mono (Icc_subset_Ico_right hT_lt)
    have hv_deriv_eq : ∀ s ∈ Ioc 0 T,
        s ^ 2 * deriv v s = ∫ t in (0 : ℝ)..s, t ^ 2 * fExt f σ₀ (v t) := by
      have h_int_pair : ∀ ε s : ℝ, 0 < ε → ε ≤ s → s ≤ T →
          s ^ 2 * deriv v s - ε ^ 2 * deriv v ε =
            ∫ t in ε..s, t ^ 2 * fExt f σ₀ (v t) := by
        intro ε s hε0 hεs hsT
        rcases eq_or_lt_of_le hεs with rfl | hεs_lt
        · simp
        · have hsc_f : ContinuousOn (fun t ↦ t ^ 2 * fExt f σ₀ (v t)) (Icc ε s) :=
            (continuousOn_pow 2).mul ((contDiff_fExt hf).continuous.comp_continuousOn
              (hcont_v.mono (Icc_subset_Icc hε0.le hsT)))
          have hd_sq : ∀ t ∈ uIcc ε s,
              HasDerivAt (fun x ↦ x ^ 2 * deriv v x) (t ^ 2 * fExt f σ₀ (v t)) t := fun t ht ↦ by
            rw [uIcc_of_le hεs_lt.le] at ht
            have ht_mem : t ∈ Ioo 0 b :=
              ⟨lt_of_lt_of_le hε0 ht.1, lt_of_le_of_lt (ht.2.trans hsT) hT_lt⟩
            have h1 := hasDerivAt_sq_mul_deriv_of_contDiffOn isOpen_Ioo ht_mem ht_mem.1.ne'
              hv.contDiffOn_Ioo
            have hfe : f (v t) = fExt f σ₀ (v t) :=
              (fExt_eq_of_ge (hv.ge_sigma0 t (Ioo_subset_Ico_self ht_mem))).symm
            rw [hv.ode t ht_mem, hfe] at h1
            exact h1
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sq
            (hsc_f.intervalIntegrable_of_Icc hεs_lt.le)).symm
      set C : ℝ := T ^ 2 * deriv v T - ∫ t in (0 : ℝ)..T, t ^ 2 * fExt f σ₀ (v t)
      have hC_eq : ∀ ε ∈ Ioc 0 T,
          ε ^ 2 * deriv v ε = C + ∫ t in (0 : ℝ)..ε, t ^ 2 * fExt f σ₀ (v t) := fun ε hε ↦ by
        have hsc_T : ContinuousOn (fun t ↦ t ^ 2 * fExt f σ₀ (v t)) (Icc 0 T) :=
          (continuousOn_pow 2).mul ((contDiff_fExt hf).continuous.comp_continuousOn hcont_v)
        have hint1 : IntervalIntegrable (fun t ↦ t ^ 2 * fExt f σ₀ (v t)) volume 0 ε :=
          (hsc_T.mono (Icc_subset_Icc_right hε.2)).intervalIntegrable_of_Icc hε.1.le
        have hint2 : IntervalIntegrable (fun t ↦ t ^ 2 * fExt f σ₀ (v t)) volume ε T :=
          (hsc_T.mono (Icc_subset_Icc_left hε.1.le)).intervalIntegrable_of_Icc hε.2
        have hsum := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        have hT_int := h_int_pair ε T hε.1 hε.2 le_rfl
        dsimp [C]
        linarith
      have hC_zero : C = 0 := by
        by_contra hC0
        have hsc_T : ContinuousOn (fun t ↦ fExt f σ₀ (v t)) (Icc 0 T) :=
          (contDiff_fExt hf).continuous.comp_continuousOn hcont_v
        obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hsc_T
        have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 (left_mem_Icc.mpr hT.le))
        obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_v
        have hK₀_nn : 0 ≤ K₀ := (norm_nonneg _).trans (hK₀ 0 (left_mem_Icc.mpr hT.le))
        set B : ℝ := 2 * K₀ + M₀ / 6 * T ^ 2 + 1
        have hB : 0 < B := by positivity
        set ε : ℝ := min (T / 2) (|C| / (|C| / T + B))
        have hε_pos : 0 < ε := by
          have hCpos : 0 < |C| := abs_pos.mpr hC0
          exact lt_min (half_pos hT) (div_pos hCpos (by positivity))
        have hε_le_T : ε ≤ T := (min_le_left _ _).trans (by linarith)
        have hc_v' : ContinuousOn (deriv v) (Icc ε T) :=
          (hv.contDiffOn_Ioo.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).mono
            fun t ht ↦ ⟨lt_of_lt_of_le hε_pos ht.1, lt_of_le_of_lt ht.2 hT_lt⟩
        have hd_v : ∀ t ∈ Icc ε T, HasDerivAt v (deriv v t) t := fun t ht ↦
          hasDerivAt_of_contDiffOn_isOpen isOpen_Ioo hv.contDiffOn_Ioo
            ⟨lt_of_lt_of_le hε_pos ht.1, lt_of_le_of_lt ht.2 hT_lt⟩
        have hv_diff : v T - v ε = ∫ t in ε..T, deriv v t :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht ↦ hd_v t (by rw [uIcc_of_le hε_le_T] at ht; exact ht))
            (hc_v'.intervalIntegrable_of_Icc hε_le_T)).symm
        have hderiv_eq : ∀ t ∈ Icc ε T,
            deriv v t = C * t ^ (-2 : ℤ) +
              (1 / t ^ 2) * ∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x) := fun t ht ↦ by
          have ht_pos : 0 < t := lt_of_lt_of_le hε_pos ht.1
          have hct := hC_eq t ⟨ht_pos, ht.2⟩
          rw [zpow_neg, zpow_two]
          field_simp [ht_pos.ne']
          linarith
        have hc_inv2 : ContinuousOn (fun t : ℝ ↦ C * t ^ (-2 : ℤ)) (Icc ε T) :=
          continuousOn_const.mul (continuousOn_id.zpow₀ _ fun t ht ↦
            Or.inl (lt_of_lt_of_le hε_pos ht.1).ne')
        have hc_rem : ContinuousOn
            (fun t : ℝ ↦ (1 / t ^ 2) * ∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x)) (Icc ε T) := by
          have h1 : ContinuousOn (fun t : ℝ ↦ 1 / t ^ 2) (Icc ε T) :=
            continuousOn_const.div (continuousOn_pow 2) fun t ht ↦
              pow_ne_zero 2 (lt_of_lt_of_le hε_pos ht.1).ne'
          have h2 : ContinuousOn (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x))
              (Icc ε T) := by
            let g : ℝ → ℝ := fun x ↦ x ^ 2 * fExt f σ₀ (v (projIcc 0 T hT.le x))
            have hg : Continuous g := by
              have hvc : Continuous fun x : ℝ ↦ v (projIcc 0 T hT.le x) :=
                hcont_v.comp_continuous
                  (continuous_subtype_val.comp (continuous_projIcc (h := hT.le)))
                  fun _ ↦ Subtype.prop _
              have hfc := (contDiff_fExt hf).continuous.comp hvc
              exact (continuous_pow 2).mul hfc
            have hp : ContinuousOn (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, g x) (Icc ε T) :=
              (intervalIntegral.continuous_primitive (μ := volume)
                (fun a b ↦ hg.intervalIntegrable a b) 0).continuousOn
            refine hp.congr fun t ht ↦ intervalIntegral.integral_congr fun x hx ↦ ?_
            rw [uIcc_of_le (hε_pos.le.trans ht.1)] at hx
            simp [g, projIcc_of_mem hT.le ⟨hx.1, hx.2.trans ht.2⟩]
          exact h1.mul h2
        have hint_split : ∫ t in ε..T, deriv v t =
            (∫ t in ε..T, C * t ^ (-2 : ℤ)) +
              ∫ t in ε..T, (1 / t ^ 2) * ∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x) := by
          rw [← intervalIntegral.integral_add (hc_inv2.intervalIntegrable_of_Icc hε_le_T)
            (hc_rem.intervalIntegrable_of_Icc hε_le_T)]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le hε_le_T] at ht
          exact hderiv_eq t ht
        have hint_pow : ∫ t in ε..T, C * t ^ (-2 : ℤ) = C * (1 / ε - 1 / T) := by
          rw [intervalIntegral.integral_const_mul]
          have hderiv_inv : ∀ t ∈ uIcc ε T, HasDerivAt (fun x : ℝ ↦ -1 / x) (t ^ (-2 : ℤ)) t := by
            intro t ht
            rw [uIcc_of_le hε_le_T] at ht
            have ht_ne : t ≠ 0 := (lt_of_lt_of_le hε_pos ht.1).ne'
            have hd := (hasDerivAt_inv ht_ne).neg
            convert hd using 1
            · ext x; simp [neg_div]
            · rw [zpow_neg, zpow_two]; ring
          have hfi := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv
            ((continuousOn_id.zpow₀ _ fun t (ht : t ∈ Icc ε T) ↦
              Or.inl (lt_of_lt_of_le hε_pos ht.1).ne').intervalIntegrable_of_Icc hε_le_T)
          rw [hfi]
          ring
        have hint_rem_abs :
            |∫ t in ε..T, (1 / t ^ 2) * ∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x)| ≤
              M₀ / 6 * T ^ 2 := by
          have hle_pt : ∀ t ∈ Icc ε T,
              |(1 / t ^ 2) * ∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x)| ≤ M₀ / 3 * t := by
            intro t ht
            have ht0 : 0 ≤ t := hε_pos.le.trans ht.1
            have ht_pos : 0 < t := lt_of_lt_of_le hε_pos ht.1
            rw [abs_mul, abs_of_nonneg (by positivity)]
            have hin : |∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x)| ≤
                ∫ x in (0 : ℝ)..t, x ^ 2 * M₀ := by
              have hc_m : Continuous fun x : ℝ ↦ x ^ 2 * M₀ := by fun_prop
              calc |∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x)|
                  = ‖∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x)‖ := (Real.norm_eq_abs _).symm
                _ ≤ ∫ x in (0 : ℝ)..t, x ^ 2 * M₀ := by
                    refine intervalIntegral.norm_integral_le_of_norm_le ht0 ?_
                      (hc_m.intervalIntegrable _ _)
                    filter_upwards with x hx
                    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x)]
                    exact mul_le_mul_of_nonneg_left (hM₀ x ⟨hx.1.le, hx.2.trans ht.2⟩) (sq_nonneg x)
            have heval : ∫ x in (0 : ℝ)..t, x ^ 2 * M₀ = M₀ / 3 * t ^ 3 := by
              rw [intervalIntegral.integral_mul_const, integral_pow]
              ring
            rw [heval] at hin
            calc (1 / t ^ 2) * |∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x)|
                ≤ (1 / t ^ 2) * (M₀ / 3 * t ^ 3) :=
                  mul_le_mul_of_nonneg_left hin (by positivity)
              _ = M₀ / 3 * t := by field_simp [ht_pos.ne']
          have hc_mt : Continuous fun t : ℝ ↦ M₀ / 3 * t := by fun_prop
          have h1 : |∫ t in ε..T, (1 / t ^ 2) * ∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x)| ≤
              ∫ t in ε..T, M₀ / 3 * t := by
            calc |∫ t in ε..T, (1 / t ^ 2) * ∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x)|
                = ‖∫ t in ε..T, (1 / t ^ 2) * ∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x)‖ :=
                  (Real.norm_eq_abs _).symm
              _ ≤ ∫ t in ε..T, M₀ / 3 * t :=
                  intervalIntegral.norm_integral_le_of_norm_le hε_le_T
                    (Eventually.of_forall fun t ht ↦ by
                      rw [Real.norm_eq_abs]; exact hle_pt t ⟨ht.1.le, ht.2⟩)
                    (hc_mt.intervalIntegrable _ _)
          have h2 : ∫ t in ε..T, M₀ / 3 * t = M₀ / 6 * (T ^ 2 - ε ^ 2) := by
            rw [intervalIntegral.integral_const_mul, integral_id]
            ring
          rw [h2] at h1
          refine h1.trans ?_
          nlinarith [sq_nonneg ε]
        have hC_bound : |C| * (1 / ε - 1 / T) ≤ 2 * K₀ + M₀ / 6 * T ^ 2 := by
          have h1 : C * (1 / ε - 1 / T) = (v T - v ε) -
              ∫ t in ε..T, (1 / t ^ 2) * ∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x) := by
            linarith
          have h2 : |C| * (1 / ε - 1 / T) = |C * (1 / ε - 1 / T)| := by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hε_pos hε_le_T))]
          rw [h2, h1]
          have hv_abs : |v T - v ε| ≤ 2 * K₀ := by
            calc |v T - v ε| ≤ |v T| + |v ε| := abs_sub _ _
              _ ≤ K₀ + K₀ := add_le_add (hK₀ T (right_mem_Icc.mpr hT.le))
                    (hK₀ ε ⟨hε_pos.le, hε_le_T⟩)
              _ = 2 * K₀ := by ring
          have hsub_abs := abs_sub (v T - v ε)
            (∫ t in ε..T, (1 / t ^ 2) * ∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x))
          linarith
        have hε_small : ε ≤ |C| / (|C| / T + B) := min_le_right _ _
        have h_inv_ge : |C| / T + B ≤ |C| / ε := by
          rw [le_div_iff₀ hε_pos]
          have hpos_d : 0 < |C| / T + B := by positivity
          calc (|C| / T + B) * ε ≤ (|C| / T + B) * (|C| / (|C| / T + B)) :=
                mul_le_mul_of_nonneg_left hε_small hpos_d.le
            _ = |C| := by field_simp [hpos_d.ne']
        have hB_le : |C| * (1 / ε - 1 / T) ≥ B := by
          calc |C| * (1 / ε - 1 / T) = |C| / ε - |C| / T := by ring
            _ ≥ B := by linarith
        have hB_def : B = 2 * K₀ + M₀ / 6 * T ^ 2 + 1 := rfl
        linarith
      intro s hs
      have hs_eq := hC_eq s hs
      rw [hC_zero, zero_add] at hs_eq
      exact hs_eq
    have hv_vol : ∀ s ∈ Icc 0 T,
        v s = σHat + ∫ α in (0 : ℝ)..s, zeroVolterraRHS f σ₀ v α := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp [hv.at_rho]
      · have h_rhs_eq : ∀ t ∈ Ioc 0 s, deriv v t = zeroVolterraRHS f σ₀ v t := fun t ht ↦ by
          have ht_mem : t ∈ Ioc 0 T := ⟨ht.1, ht.2.trans hs.2⟩
          have h1 := hv_deriv_eq t ht_mem
          have ht_ne : t ≠ 0 := ht.1.ne'
          have hcov := intervalIntegral.integral_comp_mul_left
            (fun x ↦ x ^ 2 * fExt f σ₀ (v x)) (a := (0 : ℝ)) (b := 1) ht_ne
          simp only [mul_zero, mul_one, smul_eq_mul] at hcov
          have h2 : ∫ u in (0 : ℝ)..1, (t * u) ^ 2 * fExt f σ₀ (v (t * u)) =
              t ^ 2 * ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (v (t * u)) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun u _ ↦ ?_
            ring
          have h3 : ∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x) =
              t ^ 3 * ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (v (t * u)) := by
            calc ∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x)
                = t * (t⁻¹ * ∫ x in (0 : ℝ)..t, x ^ 2 * fExt f σ₀ (v x)) := by
                    field_simp [ht_ne]
              _ = t * (t ^ 2 * ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (v (t * u))) := by
                    rw [← hcov, h2]
              _ = t ^ 3 * ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (v (t * u)) := by ring
          rw [h3] at h1
          have h4 : deriv v t = t * ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (v (t * u)) := by
            have hsq : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_ne
            apply mul_left_cancel₀ hsq
            rw [h1]
            ring
          exact h4
        let v_ext : ℝ → ℝ := fun x ↦ v (projIcc 0 T hT.le x)
        have hv_ext_cont : Continuous v_ext :=
          hcont_v.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
            fun _ ↦ Subtype.prop _
        have hcont_rhs := continuous_zeroVolterraRHS hf hv_ext_cont
        have h_int_eq : ∀ ε ∈ Ioc 0 s,
            v s - v ε = ∫ α in ε..s, zeroVolterraRHS f σ₀ v α := fun ε hε ↦ by
          have hc_v' : ContinuousOn (deriv v) (Icc ε s) :=
            (hv.contDiffOn_Ioo.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).mono
              fun t ht ↦ ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt (ht.2.trans hs.2) hT_lt⟩
          have hd_v : ∀ t ∈ Icc ε s, HasDerivAt v (deriv v t) t := fun t ht ↦
            hasDerivAt_of_contDiffOn_isOpen isOpen_Ioo hv.contDiffOn_Ioo
              ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt (ht.2.trans hs.2) hT_lt⟩
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht ↦ hd_v t (by rw [uIcc_of_le hε.2] at ht; exact ht))
            (hc_v'.intervalIntegrable_of_Icc hε.2)
          rw [← hftc]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le hε.2] at ht
          exact h_rhs_eq t ⟨lt_of_lt_of_le hε.1 ht.1, ht.2⟩
        have h_rhs_congr : ∀ t ∈ Icc 0 s,
            zeroVolterraRHS f σ₀ v t = zeroVolterraRHS f σ₀ v_ext t := by
          intro t ht
          simp only [zeroVolterraRHS_def]
          congr 1
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [uIcc_of_le zero_le_one] at hu
          have htu : t * u ∈ Icc 0 T :=
            ⟨mul_nonneg ht.1 hu.1,
              (mul_le_mul (ht.2.trans hs.2) hu.2 hu.1 hT.le).trans_eq (mul_one T)⟩
          simp [v_ext, projIcc_of_mem hT.le htu]
        have hv_eq_diff : ∀ ε ∈ Ioo 0 s,
            |v s - σHat - ∫ α in (0 : ℝ)..s, zeroVolterraRHS f σ₀ v α| ≤
              |v ε - v 0| + |∫ α in (0 : ℝ)..ε, zeroVolterraRHS f σ₀ v α| := fun ε hε ↦ by
          have hint0ε : IntervalIntegrable (zeroVolterraRHS f σ₀ v) volume 0 ε := by
            refine (hcont_rhs.intervalIntegrable 0 ε).congr ?_
            intro t ht
            rw [uIoc_of_le hε.1.le] at ht
            exact (h_rhs_congr t ⟨ht.1.le, ht.2.trans hε.2.le⟩).symm
          have hintεs : IntervalIntegrable (zeroVolterraRHS f σ₀ v) volume ε s := by
            refine (hcont_rhs.intervalIntegrable ε s).congr ?_
            intro t ht
            rw [uIoc_of_le hε.2.le] at ht
            exact (h_rhs_congr t ⟨hε.1.le.trans ht.1.le, ht.2⟩).symm
          have hadd := intervalIntegral.integral_add_adjacent_intervals hint0ε hintεs
          have h1 : v s - v ε = ∫ α in ε..s, zeroVolterraRHS f σ₀ v α :=
            h_int_eq ε ⟨hε.1, hε.2.le⟩
          have h2 : v s - σHat - ∫ α in (0 : ℝ)..s, zeroVolterraRHS f σ₀ v α =
              (v ε - v 0) - ∫ α in (0 : ℝ)..ε, zeroVolterraRHS f σ₀ v α := by
            rw [hv.at_rho]
            linarith
          rw [h2]
          exact abs_sub _ _
        have h_rhs_bound : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε ∈ Ioo 0 s,
            |∫ α in (0 : ℝ)..ε, zeroVolterraRHS f σ₀ v α| ≤ C₀ * ε := by
          obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (hcont_rhs.continuousOn : ContinuousOn (zeroVolterraRHS f σ₀ v_ext) (Icc 0 s))
          have hC₀_nn : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0 (left_mem_Icc.mpr hs_pos.le))
          refine ⟨C₀, hC₀_nn, fun ε hε ↦ ?_⟩
          have heq_int : ∫ α in (0 : ℝ)..ε, zeroVolterraRHS f σ₀ v α =
              ∫ α in (0 : ℝ)..ε, zeroVolterraRHS f σ₀ v_ext α :=
            intervalIntegral.integral_congr fun α hα ↦ by
              rw [uIcc_of_le hε.1.le] at hα
              exact h_rhs_congr α ⟨hα.1, hα.2.trans hε.2.le⟩
          rw [heq_int]
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ε)
            (f := zeroVolterraRHS f σ₀ v_ext) (C := C₀) fun α hα ↦ by
            rw [uIoc_of_le hε.1.le] at hα
            exact hC₀ α ⟨hα.1.le, hα.2.trans hε.2.le⟩
          simpa [Real.norm_eq_abs, abs_of_nonneg hε.1.le] using hnorm
        obtain ⟨C₀, hC₀_nn, hC₀_bd⟩ := h_rhs_bound
        have h_zero : v s - σHat - ∫ α in (0 : ℝ)..s, zeroVolterraRHS f σ₀ v α = 0 := by
          by_contra hne
          set η : ℝ := |v s - σHat - ∫ α in (0 : ℝ)..s, zeroVolterraRHS f σ₀ v α|
          have hη : 0 < η := abs_pos.mpr hne
          have hc0 : ContinuousWithinAt v (Icc 0 T) 0 := hcont_v 0 (left_mem_Icc.mpr hT.le)
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hc0 (η / 2) (half_pos hη)
          set ε : ℝ := min (s / 2) (min (δ / 2) (η / (4 * (C₀ + 1))))
          have hε_pos : 0 < ε := lt_min (half_pos hs_pos) (lt_min (half_pos hδ) (by positivity))
          have hε_lt_s : ε < s := (min_le_left _ _).trans_lt (half_lt_self hs_pos)
          have hε_mem : ε ∈ Icc 0 T := ⟨hε_pos.le, hε_lt_s.le.trans hs.2⟩
          have hε_dist : dist ε 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
            exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
          have hv_lt : |v ε - v 0| < η / 2 := by
            simpa [Real.dist_eq] using hball hε_mem hε_dist
          have hint_lt : |∫ α in (0 : ℝ)..ε, zeroVolterraRHS f σ₀ v α| < η / 2 := by
            have h1 := hC₀_bd ε ⟨hε_pos, hε_lt_s⟩
            have h2 : ε ≤ η / (4 * (C₀ + 1)) :=
              (min_le_right _ _).trans (min_le_right _ _)
            have h3 : C₀ * ε ≤ C₀ * (η / (4 * (C₀ + 1))) := mul_le_mul_of_nonneg_left h2 hC₀_nn
            have h4 : C₀ * (η / (4 * (C₀ + 1))) < η / 2 := by
              have hC1 : 0 < C₀ + 1 := by positivity
              calc C₀ * (η / (4 * (C₀ + 1))) = (C₀ / (C₀ + 1)) * (η / 4) := by
                    field_simp [hC1.ne']
                _ ≤ 1 * (η / 4) := mul_le_mul_of_nonneg_right
                      ((div_le_one hC1).mpr (by linarith)) (by positivity)
                _ < η / 2 := by linarith
            exact h1.trans_lt (h3.trans_lt h4)
          linarith [hv_eq_diff ε ⟨hε_pos, hε_lt_s⟩]
        linarith
    exact eq_of_zero_volterra_on_Icc hf hT.le hcont_v
      ((continuousOn_shellSolZero hf σHat).mono Icc_subset_Ici_self) hv_vol
      (fun s hs ↦ shellSolZero_eq_integral hf σHat hs.1) (right_mem_Icc.mpr hT.le)

end Papers.arxiv_2501_04212
