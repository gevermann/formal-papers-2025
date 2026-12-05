/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Markou, "Opinion dynamics for an increasing population of agents. A symmetric continuous
agent model.", arXiv:2505.19791 (2025-05-26), https://arxiv.org/abs/2505.19791. Original paper
copyright (c) 2025 Ioannis Markou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2505_19791/README.md. -/

public import Papers.arxiv_2505_19791.MicroMoments

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Moving-Domain Integral Balance Laws and Population Pushforward

Measurable moving-domain integral balance laws (avoiding continuity on `X(t, N_t)` and strict
monotonicity on `N`), Fubini integration-by-parts helpers, and population pushforward integration
for `arXiv:2505.19791`.

## Main declarations

* `Papers.arxiv_2505_19791.intervalIntegral_smul_add_deriv_eq_sub`,
  `Papers.arxiv_2505_19791.intervalIntegral_mul_add_deriv_eq_sub`,
  `Papers.arxiv_2505_19791.norm_sq_sub_eq_two_mul_integral_inner`: Fubini integration-by-parts
  and inner-product norm-squared identities for integral primitives.
* `Papers.arxiv_2505_19791.map_population_eq_restrict_Ioc`,
  `Papers.arxiv_2505_19791.integral_Ioc_population_comp`: pushforward of
  `(b τ (N τ) * N τ) dτ` along `N` to Lebesgue measure on `(N 0, N t]` (even with plateaus).
* `Papers.arxiv_2505_19791.integral_movingBoundary_eq_sub_and_int`,
  `Papers.arxiv_2505_19791.integral_movingBoundary_eq_sub`,
  `Papers.arxiv_2505_19791.integral_movingAvg_eq_sub`: moving-domain integral balance laws
  for any `ContDiff ℝ 1` test map and classical consensus solution.

## Source correspondence

* Section 4: pushforward and integration-by-parts prerequisites for
  measurable boundary conditions `X(t, N_t)` and nondecreasing `N`.
* Section 5–6:
  `integral_movingBoundary_eq_sub`, `integral_movingAvg_eq_sub`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_19791

section FubiniIntegrationHelpers

/-- Banach-space Fubini integration-by-parts helper: if `A t - A a = ∫ r in a..t, g r` on `[a, b]`
and `w` is `C¹` on `[a, b]` with derivative `w'`, then
`w b • A b - w a • A a = ∫ r in a..b, (w' r • A r + w r • g r)`. -/
theorem intervalIntegral_smul_add_deriv_eq_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {w w' : ℝ → ℝ} {A g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hw_cont : ContinuousOn w (Icc a b))
    (hw_deriv : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hw'_cont : ContinuousOn w' (Icc a b)) (hg_int : IntegrableOn g (Ioc a b))
    (hA : ∀ t ∈ Icc a b, A t - A a = ∫ r in a..t, g r) :
    w b • A b - w a • A a = ∫ r in a..b, (w' r • A r + w r • g r) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have hw_int : IntegrableOn w' (Ioc a b) := hw'_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hwg_int : IntegrableOn (fun r ↦ w r • g r) (Ioc a b) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
    refine (hg_int.norm.const_mul M).mono'
      (((hw_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).smul
        hg_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM r (Ioc_subset_Icc_self hr)) (norm_nonneg _)
  have hprod_int : Integrable (S.indicator fun p : ℝ × ℝ ↦ w' p.1 • g p.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    refine ((hw_int.norm.mul_prod hg_int.norm).mono'
      ((hw_int.aestronglyMeasurable.comp_fst).smul (hg_int.aestronglyMeasurable.comp_snd))
      (ae_of_all _ fun p ↦ by
        change ‖w' p.1 • g p.2‖ ≤ ‖w' p.1‖ * ‖g p.2‖; rw [norm_smul])).indicator hS_meas
  have hinner_eq (σ : ℝ) (hσ : σ ∈ Ioc a b) :
      ∫ r in Ioc a b, (S.indicator fun p : ℝ × ℝ ↦ w' p.1 • g p.2) (σ, r) =
        w' σ • (A σ - A a) := by
    have hset : Ioc a b ∩ Iic σ = Ioc a σ := by
      ext r; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hσ.2⟩, h.2⟩⟩
    have hind : (fun r : ℝ ↦ (S.indicator fun p : ℝ × ℝ ↦ w' p.1 • g p.2) (σ, r)) =
        (Iic σ).indicator fun r ↦ w' σ • g r := by ext r; simp [S, Set.indicator_apply]
    rw [hind, setIntegral_indicator measurableSet_Iic, hset, integral_smul,
      ← intervalIntegral.integral_of_le hσ.1.le, hA σ (Ioc_subset_Icc_self hσ)]
  have houter_eq (r : ℝ) (hr : r ∈ Ioc a b) :
      ∫ σ in Ioc a b, (S.indicator fun p : ℝ × ℝ ↦ w' p.1 • g p.2) (σ, r) =
        (w b - w r) • g r := by
    have hset : Ioc a b ∩ Ici r = Icc r b := by
      ext σ; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hr.1.trans_le h.1, h.2⟩, h.1⟩⟩
    have hind : (fun σ : ℝ ↦ (S.indicator fun p : ℝ × ℝ ↦ w' p.1 • g p.2) (σ, r)) =
        (Ici r).indicator fun σ ↦ w' σ • g r := by ext σ; simp [S, Set.indicator_apply]
    have hftc : ∫ σ in r..b, w' σ = w b - w r :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2
        (hw_cont.mono (Icc_subset_Icc_left hr.1.le))
        (fun σ hσ ↦ (hw_deriv σ ⟨hr.1.le.trans hσ.1.le, hσ.2.le⟩).hasDerivAt
          (Icc_mem_nhds (hr.1.le.trans_lt hσ.1) hσ.2))
        ((hw'_cont.mono
          (by rw [uIcc_of_le hr.2]; exact Icc_subset_Icc_left hr.1.le)).intervalIntegrable)
    rw [hind, setIntegral_indicator measurableSet_Ici, hset,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm, integral_smul_const,
      ← intervalIntegral.integral_of_le hr.2, hftc]
  have hswap : ∫ σ in Ioc a b, w' σ • (A σ - A a) = ∫ r in Ioc a b, (w b - w r) • g r := by
    calc ∫ σ in Ioc a b, w' σ • (A σ - A a)
        = ∫ σ in Ioc a b, ∫ r in Ioc a b,
            (S.indicator fun p : ℝ × ℝ ↦ w' p.1 • g p.2) (σ, r) :=
          setIntegral_congr_fun measurableSet_Ioc fun σ hσ ↦ (hinner_eq σ hσ).symm
      _ = ∫ p, (S.indicator fun p : ℝ × ℝ ↦ w' p.1 • g p.2) p
            ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
          (integral_prod _ hprod_int).symm
      _ = ∫ r in Ioc a b, ∫ σ in Ioc a b,
            (S.indicator fun p : ℝ × ℝ ↦ w' p.1 • g p.2) (σ, r) :=
          integral_prod_symm _ hprod_int
      _ = ∫ r in Ioc a b, (w b - w r) • g r :=
          setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ houter_eq r hr
  have hconst_w' : ∫ σ in Ioc a b, w' σ • A a = (w b - w a) • A a := by
    have hftc : ∫ σ in a..b, w' σ = w b - w a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hw_cont
        (fun σ hσ ↦ (hw_deriv σ ⟨hσ.1.le, hσ.2.le⟩).hasDerivAt (Icc_mem_nhds hσ.1 hσ.2))
        ((hw'_cont.mono (by rw [uIcc_of_le hab])).intervalIntegrable)
    rw [integral_smul_const, ← intervalIntegral.integral_of_le hab, hftc]
  have hA_cont : ContinuousOn A (Icc a b) := by
    let g_ind : ℝ → E := (Ioc a b).indicator g
    have hg_ind : Integrable g_ind volume := (integrable_indicator_iff measurableSet_Ioc).2 hg_int
    let A_ext (t : ℝ) : E := A a + ∫ r in (a : ℝ)..t, g_ind r
    have hA_ext_c : Continuous A_ext := continuous_const.add
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hg_ind.intervalIntegrable) a)
    refine hA_ext_c.continuousOn.congr fun t ht ↦ ?_
    have heq : ∫ r in (a : ℝ)..t, g_ind r = ∫ r in (a : ℝ)..t, g r := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
        Set.indicator_of_mem (⟨hr.1, hr.2.trans ht.2⟩ : r ∈ Ioc a b) _
    dsimp only [A_ext]; rw [heq, ← hA t ht, add_sub_cancel]
  have hw'A_int : IntegrableOn (fun r ↦ w' r • A r) (Ioc a b) := by
    obtain ⟨MA, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
    refine (hw_int.norm.const_mul MA).mono'
      ((hw_int.aestronglyMeasurable).smul
        ((hA_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hMA r (Ioc_subset_Icc_self hr)) (abs_nonneg _)).trans
      (mul_comm _ _).le
  have hw'sub_int : IntegrableOn (fun σ ↦ w' σ • (A σ - A a)) (Ioc a b) := by
    have heq : (fun σ ↦ w' σ • (A σ - A a)) = fun σ ↦ w' σ • A σ - w' σ • A a :=
      funext fun σ ↦ smul_sub _ _ _
    rw [heq]; exact hw'A_int.sub (hw_int.smul_const (A a))
  have hwb_int : IntegrableOn (fun r ↦ w b • g r) (Ioc a b) := hg_int.smul (w b)
  have hsplit_lhs : ∫ σ in Ioc a b, w' σ • A σ =
      (∫ σ in Ioc a b, w' σ • (A σ - A a)) + ∫ σ in Ioc a b, w' σ • A a := by
    rw [← integral_add hw'sub_int (hw_int.smul_const (A a))]
    exact setIntegral_congr_fun measurableSet_Ioc fun σ _ ↦ by
      rw [smul_sub, sub_add_cancel]
  have hsplit_rhs : ∫ r in Ioc a b, (w b - w r) • g r =
      w b • (A b - A a) - ∫ r in Ioc a b, w r • g r := by
    have heq : (fun r ↦ (w b - w r) • g r) = fun r ↦ w b • g r - w r • g r :=
      funext fun r ↦ sub_smul _ _ _
    rw [heq, integral_sub hwb_int hwg_int, integral_smul,
      ← intervalIntegral.integral_of_le hab, hA b (right_mem_Icc.2 hab)]
  rw [intervalIntegral.integral_of_le hab, integral_add hw'A_int hwg_int, hsplit_lhs, hswap,
    hconst_w', hsplit_rhs, smul_sub, sub_smul]
  abel

/-- Scalar specialization of `intervalIntegral_smul_add_deriv_eq_sub`. -/
theorem intervalIntegral_mul_add_deriv_eq_sub {w w' A g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw_cont : ContinuousOn w (Icc a b))
    (hw_deriv : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hw'_cont : ContinuousOn w' (Icc a b)) (hg_int : IntegrableOn g (Ioc a b))
    (hA : ∀ t ∈ Icc a b, A t - A a = ∫ r in a..t, g r) :
    w b * A b - w a * A a = ∫ r in a..b, (w' r * A r + w r * g r) := by
  simpa only [smul_eq_mul] using
    intervalIntegral_smul_add_deriv_eq_sub hab hw_cont hw_deriv hw'_cont hg_int hA

/-- Integral inner-product chain rule: if `u t - u a = ∫ r in a..t, H r` on `[a, b]`, then
`‖u b‖ ^ 2 - ‖u a‖ ^ 2 = 2 * ∫ r in a..b, ⟪u r, H r⟫`. -/
theorem norm_sq_sub_eq_two_mul_integral_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {u H : ℝ → E}
    (hH_int : IntegrableOn H (Ioc a b)) (hu : ∀ t ∈ Icc a b, u t - u a = ∫ r in a..t, H r) :
    ‖u b‖ ^ 2 - ‖u a‖ ^ 2 = 2 * ∫ r in a..b, @inner ℝ _ _ (u r) (H r) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  let K (p : ℝ × ℝ) : ℝ := @inner ℝ _ _ (H p.1) (H p.2)
  have hH_norm : IntegrableOn (fun r ↦ ‖H r‖) (Ioc a b) := hH_int.norm
  have hK_int : Integrable K ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    refine (hH_norm.mul_prod hH_norm).mono' ?_ (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    · exact ((continuous_inner (𝕜 := ℝ) (E := E)).comp_aestronglyMeasurable
        ((hH_int.aestronglyMeasurable.comp_fst).prodMk
          (hH_int.aestronglyMeasurable.comp_snd)))
    · rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (H x) (H y)
  have hdiag : ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b)))
      {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    simp [measure_singleton]
  have hswap_S :
      ∫ p, S.indicator K p ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) =
      ∫ p, (Sᶜ).indicator K p ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    let μp := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))
    have h_symm : ∫ p, S.indicator K p ∂μp =
        ∫ p, ({p : ℝ × ℝ | p.1 ≤ p.2}).indicator K p ∂μp := by
      rw [integral_prod_symm _ (hK_int.indicator hS_meas)]
      have heq : (fun y : ℝ ↦ ∫ x : ℝ, (S.indicator K) (x, y) ∂(volume.restrict (Ioc a b))) =
          fun y : ℝ ↦ ∫ x : ℝ, (({p : ℝ × ℝ | p.1 ≤ p.2}).indicator K) (y, x)
            ∂(volume.restrict (Ioc a b)) := by
        ext y; congr 1; ext x
        simp only [S, Set.indicator_apply, mem_ofPred_eq, K, real_inner_comm]
      rw [heq, (integral_prod _ (hK_int.indicator
        (measurableSet_le measurable_fst measurable_snd))).symm]
    rw [h_symm]; refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 hdiag] with ⟨x, y⟩ hne
    simp only [Set.indicator_apply, S, mem_compl_iff, mem_ofPred_eq, not_le]
    have hne' : x ≠ y := by simpa using hne
    have hlt : x ≤ y ↔ x < y := ⟨fun h ↦ lt_of_le_of_ne h hne', le_of_lt⟩
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (hlt.1 h1)).elim
    · exact (h1 (hlt.2 h2)).elim
    · rfl
  have h_tot : ∫ p, K p ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) =
      ‖u b - u a‖ ^ 2 := by
    have hlin (x : ℝ) : ∫ y in Ioc a b, @inner ℝ _ _ (H x) (H y) =
        @inner ℝ _ _ (H x) (u b - u a) := by
      have hL := (innerSL ℝ (H x)).integral_comp_comm hH_int
      simp_rw [← intervalIntegral.integral_of_le hab] at hL
      rw [← hu b (right_mem_Icc.2 hab)] at hL
      rw [← intervalIntegral.integral_of_le hab]
      simpa only [innerSL_apply_apply, Function.comp_def] using hL
    have hlin2 : ∫ x in Ioc a b, @inner ℝ _ _ (H x) (u b - u a) =
        @inner ℝ _ _ (u b - u a) (u b - u a) := by
      have hL := (innerSL ℝ (u b - u a)).integral_comp_comm hH_int
      simp_rw [← intervalIntegral.integral_of_le hab] at hL
      rw [← hu b (right_mem_Icc.2 hab)] at hL
      rw [← intervalIntegral.integral_of_le hab]
      simpa only [innerSL_apply_apply, Function.comp_def, real_inner_comm] using hL
    rw [integral_prod K hK_int]; simp_rw [K, hlin]; rw [hlin2, real_inner_self_eq_norm_sq]
  have hS_eval :
      ∫ p, S.indicator K p ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) =
        ∫ σ in Ioc a b, @inner ℝ _ _ (u σ - u a) (H σ) := by
    rw [integral_prod _ (hK_int.indicator hS_meas)]
    refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ ↦ ?_
    have hset : Ioc a b ∩ Iic σ = Ioc a σ := by
      ext r; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hσ.2⟩, h.2⟩⟩
    have hind : (fun r : ℝ ↦ (S.indicator K) (σ, r)) =
        (Iic σ).indicator fun r ↦ @inner ℝ _ _ (H r) (H σ) := by
      ext r; simp [S, Set.indicator_apply, K, real_inner_comm]
    rw [hind, setIntegral_indicator measurableSet_Iic, hset]
    have hH_sub : IntegrableOn H (Ioc a σ) := hH_int.mono_set (Ioc_subset_Ioc_right hσ.2)
    have hL := (innerSL ℝ (H σ)).integral_comp_comm hH_sub
    simp_rw [← intervalIntegral.integral_of_le hσ.1.le] at hL
    rw [← hu σ (Ioc_subset_Icc_self hσ)] at hL
    rw [← intervalIntegral.integral_of_le hσ.1.le]
    simpa only [innerSL_apply_apply, Function.comp_def, real_inner_comm] using hL
  have hS_sum : 2 * ∫ σ in Ioc a b, @inner ℝ _ _ (u σ - u a) (H σ) = ‖u b - u a‖ ^ 2 := by
    have hadd := integral_add (hK_int.indicator hS_meas) (hK_int.indicator hS_meas.compl)
    have hpw : (fun p ↦ S.indicator K p + Sᶜ.indicator K p) = K := by
      ext p; simp [Set.indicator_apply]; split_ifs <;> ring
    rw [hpw, h_tot, ← hswap_S, ← two_mul, hS_eval] at hadd; linarith
  have hbase : 2 * ∫ r in Ioc a b, @inner ℝ _ _ (u a) (H r) =
      2 * @inner ℝ _ _ (u a) (u b - u a) := by
    have hL := (innerSL ℝ (u a)).integral_comp_comm hH_int
    simp_rw [← intervalIntegral.integral_of_le hab] at hL
    rw [← hu b (right_mem_Icc.2 hab)] at hL
    rw [← intervalIntegral.integral_of_le hab]
    simpa only [innerSL_apply_apply, Function.comp_def] using congrArg (2 * ·) hL
  have hu_sub_int : IntegrableOn (fun r ↦ @inner ℝ _ _ (u r - u a) (H r)) (Ioc a b) := by
    have hu_cont : ContinuousOn u (Icc a b) := by
      let H_ind : ℝ → E := (Ioc a b).indicator H
      have hH_ind : Integrable H_ind volume := (integrable_indicator_iff measurableSet_Ioc).2 hH_int
      let u_ext (t : ℝ) : E := u a + ∫ r in (a : ℝ)..t, H_ind r
      have hu_ext_c : Continuous u_ext := continuous_const.add
        (intervalIntegral.continuous_primitive (fun _ _ ↦ hH_ind.intervalIntegrable) a)
      refine hu_ext_c.continuousOn.congr fun t ht ↦ ?_
      have heq : ∫ r in (a : ℝ)..t, H_ind r = ∫ r in (a : ℝ)..t, H r := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
        exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
          Set.indicator_of_mem (⟨hr.1, hr.2.trans ht.2⟩ : r ∈ Ioc a b) _
      dsimp only [u_ext]; rw [heq, ← hu t ht, add_sub_cancel]
    obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu_cont.sub continuousOn_const)
    refine (hH_norm.const_mul Mu).mono' ?_ ?_
    · exact ((continuous_inner (𝕜 := ℝ) (E := E)).comp_aestronglyMeasurable
        (((hu_cont.sub continuousOn_const).mono Ioc_subset_Icc_self
          |>.aestronglyMeasurable measurableSet_Ioc).prodMk hH_int.aestronglyMeasurable))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (hMu r (Ioc_subset_Icc_self hr)) (norm_nonneg _))
  have hua_int : IntegrableOn (fun r ↦ @inner ℝ _ _ (u a) (H r)) (Ioc a b) := by
    have h1 : IntegrableOn (fun r ↦ (innerSL ℝ (u a)) (H r)) (Ioc a b) :=
      (innerSL ℝ (u a)).integrable_comp hH_int
    simpa only [innerSL_apply_apply] using h1
  have hcombine : ∫ r in a..b, @inner ℝ _ _ (u r) (H r) =
      (∫ r in Ioc a b, @inner ℝ _ _ (u r - u a) (H r)) +
        ∫ r in Ioc a b, @inner ℝ _ _ (u a) (H r) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_add hu_sub_int hua_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by simp [inner_sub_left]
  have hnorm : ‖u b‖ ^ 2 - ‖u a‖ ^ 2 = ‖u b - u a‖ ^ 2 + 2 * @inner ℝ _ _ (u a) (u b - u a) := by
    have h1 := norm_add_sq_real (u a) (u b - u a); rw [add_sub_cancel] at h1; linarith
  linarith

end FubiniIntegrationHelpers

section MovingDomainPushforward

variable {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}

private lemma intervalIntegral_deriv_population (hN : HasPopulationGrowth b N) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    ∫ τ in t₁..t₂, b τ (N τ) * N τ = N t₂ - N t₁ := by
  have hcontN : ContinuousOn N (Icc t₁ t₂) := hN.continuousOn.mono fun τ hτ ↦ ht₁.trans hτ.1
  have hcontd : ContinuousOn (fun τ ↦ b τ (N τ) * N τ) (uIcc t₁ t₂) := by
    rw [uIcc_of_le h12]
    exact (hN.continuousOn_rate.mul hN.continuousOn).mono fun τ hτ ↦ ht₁.trans hτ.1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12 hcontN
    (fun τ hτ ↦ hN.hasDerivAt (ht₁.trans_lt hτ.1)) hcontd.intervalIntegrable

private lemma populationGrowthInv_eq_on_N0 (hN : HasPopulationGrowth b N) {t : ℝ} (ht : 0 ≤ t)
    (hNt : N 0 < N t) :
    let τ_star := populationGrowthInv N (N 0)
    0 ≤ τ_star ∧ τ_star ≤ t ∧ N τ_star = N 0 := by
  intro τ_star
  refine ⟨populationGrowthInv_nonneg N (N 0), populationGrowthInv_le_of_lt N ht hNt, ?_⟩
  refine le_antisymm ?_ (hN.le_self (populationGrowthInv_nonneg N (N 0)))
  by_cases h0 : τ_star = 0
  · rw [h0]
  · have hpos : 0 < τ_star := lt_of_le_of_ne (populationGrowthInv_nonneg N (N 0)) (Ne.symm h0)
    let v : ℕ → ℝ := fun n ↦ max 0 (τ_star - 1 / ((n : ℝ) + 1))
    have hv_lim : Tendsto v atTop (𝓝 τ_star) := by
      have hsub : Tendsto (fun n : ℕ ↦ τ_star - 1 / ((n : ℝ) + 1)) atTop (𝓝 τ_star) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [v, max_eq_right hpos.le] using (tendsto_const_nhds (x := (0 : ℝ))).max hsub
    refine le_of_tendsto ((hN.continuousOn τ_star hpos.le).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
        (Eventually.of_forall fun _ ↦ le_max_left _ _))) (Eventually.of_forall fun n ↦ ?_)
    by_contra hgt; push Not at hgt
    exact (max_lt hpos (sub_lt_self _ (by positivity))).not_ge
      (populationGrowthInv_le_of_lt N (le_max_left _ _) hgt)

/-- Pushforward of the population influx measure `(b τ (N τ) * N τ) dτ` on `(0, t]` along `N`
equals Lebesgue measure restricted to `(N 0, N t]`, even if `N` has flat plateaus. -/
theorem map_population_eq_restrict_Ioc (hN : HasPopulationGrowth b N) {t : ℝ} (ht : 0 ≤ t) :
    ((volume.restrict (Ioc (0 : ℝ) t)).withDensity
      (fun τ ↦ ENNReal.ofReal (b τ (N τ) * N τ))).map N = volume.restrict (Ioc (N 0) (N t)) := by
  let N_cl : ℝ → ℝ := fun τ ↦ N (max τ 0)
  have hN_cl_cont : Continuous N_cl :=
    hN.continuousOn.comp_continuous (continuous_id.max continuous_const) fun τ ↦ le_max_right τ 0
  let ρ : ℝ → ℝ≥0∞ := fun τ ↦ ENNReal.ofReal (b τ (N τ) * N τ)
  let ρ_cl : ℝ → ℝ≥0∞ := fun τ ↦ ENNReal.ofReal (b (max τ 0) (N_cl τ) * N_cl τ)
  have hρ_cl_cont : Continuous ρ_cl := ENNReal.continuous_ofReal.comp
    ((hN.continuousOn_rate.comp_continuous (continuous_id.max continuous_const)
      fun τ ↦ le_max_right τ 0).mul hN_cl_cont)
  have hρ_ae : ρ =ᵐ[volume.restrict (Ioc (0 : ℝ) t)] ρ_cl :=
    (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by simp [ρ, ρ_cl, N_cl, max_eq_left hτ.1.le]
  have hρ_meas : AEMeasurable ρ (volume.restrict (Ioc (0 : ℝ) t)) :=
    hρ_cl_cont.measurable.aemeasurable.congr hρ_ae.symm
  let μ := (volume.restrict (Ioc (0 : ℝ) t)).withDensity ρ
  have hderiv_int : IntegrableOn (fun τ ↦ b τ (N τ) * N τ) (Ioc 0 t) :=
    ((hN.continuousOn_rate.mul hN.continuousOn).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hμ_tot : μ univ = ENNReal.ofReal (N t - N 0) := by
    rw [withDensity_apply' _ .univ, setLIntegral_univ]
    have hl : ∫⁻ τ in Ioc (0 : ℝ) t, ρ τ = ENNReal.ofReal (∫ τ in Ioc (0 : ℝ) t, b τ (N τ) * N τ) :=
      (ofReal_integral_eq_lintegral_ofReal hderiv_int ((ae_restrict_mem measurableSet_Ioc).mono
        fun τ hτ ↦ mul_nonneg (hN.rate_nonneg hτ.1.le) (hN.pos hτ.1.le).le)).symm
    rw [hl, ← intervalIntegral.integral_of_le ht, intervalIntegral_deriv_population hN le_rfl ht]
  have hfin_μ : IsFiniteMeasure μ := ⟨hμ_tot ▸ ENNReal.ofReal_lt_top⟩
  have hN_ae : N =ᵐ[μ] N_cl :=
    ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by
      dsimp [N_cl]; rw [max_eq_left hτ.1.le]).filter_mono
      (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _))
  have hN_aem : AEMeasurable N μ := hN_cl_cont.measurable.aemeasurable.congr hN_ae.symm
  have hmap_eq : μ.map N = μ.map N_cl := Measure.map_congr hN_ae
  have hfin_map : IsFiniteMeasure (μ.map N_cl) := Measure.isFiniteMeasure_map μ N_cl
  have hfin_Ioc : IsFiniteMeasure (volume.restrict (Ioc (N 0) (N t))) := ⟨by simp⟩
  rw [hmap_eq]
  refine Measure.ext_of_Iic _ _ fun u ↦ ?_
  rw [Measure.map_apply hN_cl_cont.measurable measurableSet_Iic,
    withDensity_apply _ (measurableSet_Iic.preimage hN_cl_cont.measurable),
    Measure.restrict_restrict (measurableSet_Iic.preimage hN_cl_cont.measurable),
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge u (N 0) with hu0 | hu0
  · have he1 : N_cl ⁻¹' Iic u ∩ Ioc 0 t = ∅ := eq_empty_of_forall_notMem fun τ hτ ↦
      hu0.not_ge ((hN.le_self hτ.2.1.le).trans (by simpa [N_cl, max_eq_left hτ.2.1.le] using hτ.1))
    have he2 : Iic u ∩ Ioc (N 0) (N t) = ∅ := eq_empty_of_forall_notMem fun s hs ↦
      hu0.not_ge (hs.2.1.le.trans hs.1)
    rw [he1, he2]; simp
  · rcases le_or_gt (N t) u with hut | hut
    · have hs1 : N_cl ⁻¹' Iic u ∩ Ioc 0 t = Ioc 0 t := inter_eq_right.2 fun τ hτ ↦ by
        change N (max τ 0) ≤ u; rw [max_eq_left hτ.1.le]
        exact (hN.monotoneOn hτ.1.le ht hτ.2).trans hut
      have hs2 : Iic u ∩ Ioc (N 0) (N t) = Ioc (N 0) (N t) := inter_eq_right.2 fun s hs ↦
        hs.2.trans hut
      rw [hs1, hs2, Real.volume_Ioc]
      simpa [μ, withDensity_apply' _ .univ] using hμ_tot
    · obtain ⟨hτ0, hτt, hNτ⟩ : 0 ≤ populationGrowthInv N u ∧ populationGrowthInv N u ≤ t ∧
          N (populationGrowthInv N u) = u := by
        rcases eq_or_lt_of_le hu0 with rfl | hu0_lt
        · exact populationGrowthInv_eq_on_N0 hN ht hut
        · obtain ⟨h1, _, h3, h4⟩ := populationGrowthInv_props_of_lt hN le_rfl ht hu0_lt hut
          exact ⟨h1.le, h3, h4⟩
      set τ_star := populationGrowthInv N u
      have hs1 : N_cl ⁻¹' Iic u ∩ Ioc 0 t = Ioc 0 τ_star := by
        ext τ; refine ⟨fun hτ ↦ ⟨hτ.2.1, ?_⟩, fun hτ ↦ ⟨?_, hτ.1, hτ.2.trans hτt⟩⟩
        · by_contra hgt; push Not at hgt
          obtain ⟨v, hv, hvt⟩ := exists_lt_of_csInf_lt (s := {v : ℝ | 0 ≤ v ∧ u < N v})
            ⟨t, ht, hut⟩ (by rw [← populationGrowthInv_def]; exact hgt)
          have hle : N v ≤ N τ := hN.monotoneOn hv.1 hτ.2.1.le hvt.le
          have hNu : N τ ≤ u := by simpa [N_cl, max_eq_left hτ.2.1.le] using hτ.1
          linarith [hv.2]
        · change N (max τ 0) ≤ u; rw [max_eq_left hτ.1.le, ← hNτ]
          exact hN.monotoneOn hτ.1.le hτ0 hτ.2
      have hs2 : Iic u ∩ Ioc (N 0) (N t) = Ioc (N 0) u := by
        ext s; exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hut.le⟩⟩
      rw [hs1, hs2, Real.volume_Ioc]
      have hderiv_sub : IntegrableOn (fun τ ↦ b τ (N τ) * N τ) (Ioc 0 τ_star) :=
        hderiv_int.mono_set (Ioc_subset_Ioc_right hτt)
      have hl : ∫⁻ τ in Ioc 0 τ_star, ρ τ =
          ENNReal.ofReal (∫ τ in Ioc 0 τ_star, b τ (N τ) * N τ) :=
        (ofReal_integral_eq_lintegral_ofReal hderiv_sub ((ae_restrict_mem measurableSet_Ioc).mono
          fun τ hτ ↦ mul_nonneg (hN.rate_nonneg hτ.1.le) (hN.pos hτ.1.le).le)).symm
      rw [hl, ← intervalIntegral.integral_of_le hτ0,
        intervalIntegral_deriv_population hN le_rfl hτ0, hNτ]

/-- Change-of-variables formula along `N` on `(N 0, N t]`: for any function `F : ℝ → ℝ → E` such
that `s ↦ F (populationGrowthInv N s) s` is a.e. strongly measurable on `Ioc (N 0) (N t)`,
`∫ s in (N 0)..N t, F (populationGrowthInv N s) s =
  ∫ τ in (0 : ℝ)..t, (b τ (N τ) * N τ) • F τ (N τ)`. -/
theorem integral_Ioc_population_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hN : HasPopulationGrowth b N) {t : ℝ} (ht : 0 ≤ t) (F : ℝ → ℝ → E)
    (hFm : AEStronglyMeasurable (fun s ↦ F (populationGrowthInv N s) s)
      (volume.restrict (Ioc (N 0) (N t)))) :
    ∫ s in (N 0)..N t, F (populationGrowthInv N s) s =
      ∫ τ in (0 : ℝ)..t, (b τ (N τ) * N τ) • F τ (N τ) := by
  let ρ : ℝ → ℝ≥0∞ := fun τ ↦ ENNReal.ofReal (b τ (N τ) * N τ)
  let N_cl : ℝ → ℝ := fun τ ↦ N (max τ 0)
  have hN_cl_cont : Continuous N_cl :=
    hN.continuousOn.comp_continuous (continuous_id.max continuous_const) fun τ ↦ le_max_right τ 0
  let ρ_cl : ℝ → ℝ≥0∞ := fun τ ↦ ENNReal.ofReal (b (max τ 0) (N_cl τ) * N_cl τ)
  have hρ_cl_cont : Continuous ρ_cl := ENNReal.continuous_ofReal.comp
    ((hN.continuousOn_rate.comp_continuous (continuous_id.max continuous_const)
      fun τ ↦ le_max_right τ 0).mul hN_cl_cont)
  have hρ_ae : ρ =ᵐ[volume.restrict (Ioc (0 : ℝ) t)] ρ_cl :=
    (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by simp [ρ, ρ_cl, N_cl, max_eq_left hτ.1.le]
  have hρ_aem : AEMeasurable ρ (volume.restrict (Ioc (0 : ℝ) t)) :=
    hρ_cl_cont.measurable.aemeasurable.congr hρ_ae.symm
  let μ := (volume.restrict (Ioc (0 : ℝ) t)).withDensity ρ
  have hN_ae : N =ᵐ[μ] N_cl :=
    ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by
      dsimp [N_cl]; rw [max_eq_left hτ.1.le]).filter_mono
      (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _))
  have hN_aem : AEMeasurable N μ := hN_cl_cont.measurable.aemeasurable.congr hN_ae.symm
  have hmap := map_population_eq_restrict_Ioc hN ht
  have hN0_le : N 0 ≤ N t := hN.monotoneOn le_rfl ht ht
  rw [intervalIntegral.integral_of_le hN0_le, intervalIntegral.integral_of_le ht, ← hmap,
    integral_map hN_aem (hmap ▸ hFm), integral_withDensity_eq_integral_toReal_smul₀
      hρ_aem (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
  have hnn : 0 ≤ b τ (N τ) * N τ := mul_nonneg (hN.rate_nonneg hτ.1.le) (hN.pos hτ.1.le).le
  rw [ENNReal.toReal_ofReal hnn]
  rcases eq_or_lt_of_le (hN.rate_nonneg hτ.1.le) with hb0 | hb_pos
  · simp [← hb0]
  · rw [populationGrowthInv_apply_of_pos_rate hN hτ.1.le hb_pos]

end MovingDomainPushforward

section MovingDomainBalance

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
  {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma continuous_commWeight_max' {Lψ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsLipschitzCommWeight ψ Lψ) : Continuous (fun r : ℝ ↦ ψ (max r 0)) := by
  rw [isLipschitzCommWeight_iff] at hψ
  exact (Metric.continuousOn_iff.2 fun r hr ε hε ↦ ⟨ε / (Lψ + 1),
    div_pos hε (by linarith [hψ.1]), fun r' hr' hd ↦ by
      rw [Real.dist_eq] at hd ⊢
      have hL : 0 < Lψ + 1 := by linarith [hψ.1]
      have hlip := hψ.2.2 r' (mem_Ici.1 hr') r (mem_Ici.1 hr)
      nlinarith [mul_le_mul_of_nonneg_left hd.le hψ.1, mul_div_cancel₀ ε hL.ne']⟩).comp_continuous
    (continuous_id.max continuous_const) fun r ↦ mem_Ici.2 (le_max_right r 0)

private lemma measurable_clamped_consensusKernelField (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_meas : Measurable (Function.uncurry x)) :
    let N_cl : ℝ → ℝ := fun τ ↦ N (max τ 0)
    let K_cl : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun τ s ↦
      (N_cl τ)⁻¹ • ∫ s', (if 0 < s' ∧ s' ≤ N_cl τ then
        ψ (max ‖x τ s' - x τ s‖ 0) • (x τ s' - x τ s) else 0) ∂volume
    Measurable (Function.uncurry K_cl) ∧
      ∀ {T : ℝ} {τ s : ℝ}, τ ∈ Icc 0 T → K_cl τ s = consensusKernelField ψ N x τ s := by
  intro N_cl K_cl
  have hN_cl_c : Continuous N_cl :=
    hN.continuousOn.comp_continuous (continuous_id.max continuous_const) fun τ ↦ le_max_right τ 0
  let H : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin d) := fun ⟨p, s'⟩ ↦
    if 0 < s' ∧ s' ≤ N_cl p.1 then ψ (max ‖x p.1 s' - x p.1 p.2‖ 0) • (x p.1 s' - x p.1 p.2)
    else 0
  have hH_meas : Measurable H := by
    have hc : MeasurableSet {q : (ℝ × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ N_cl q.1.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd
        (hN_cl_c.measurable.comp (measurable_fst.comp measurable_fst)))
    have hdiff := (hx_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
      (hx_meas.comp measurable_fst)
    exact (((continuous_commWeight_max' hψ).measurable.comp hdiff.norm).smul hdiff).ite hc
      measurable_const
  refine ⟨(hN_cl_c.measurable.comp measurable_fst).inv.smul
    hH_meas.stronglyMeasurable.integral_prod_right'.measurable, fun {T τ s} hτ ↦ ?_⟩
  have hNt : 0 ≤ N τ := (hN.pos hτ.1).le
  rw [consensusKernelField_def]
  simp only [K_cl, N_cl, max_eq_left hτ.1]
  congr 1; rw [intervalIntegral.integral_of_le hNt, ← integral_indicator measurableSet_Ioc]
  congr 1; ext s'; simp only [Set.indicator_apply, mem_Ioc]
  split_ifs
  · simp
  · simp

/-- Joint integrability and primitive balance law for the moving-boundary integral of any
`ContDiff ℝ 1` map `G` along a classical consensus solution on `[0, t] ⊆ [0, T]`. -/
theorem integral_movingBoundary_eq_sub_and_int {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {G : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let bdy : ℝ → F := fun τ ↦ (b τ (N τ) * N τ) • G τ (X τ (N τ))
    let fld : ℝ → F := fun τ ↦ ∫ s in (0 : ℝ)..N τ,
      fderiv ℝ (Function.uncurry G) (τ, x τ s) (1, consensusKernelField ψ N x τ s)
    IntegrableOn bdy (Ioc 0 t) ∧ IntegrableOn fld (Ioc 0 t) ∧
      ∀ u ∈ Icc 0 t,
        (∫ s in (0 : ℝ)..N u, G u (x u s)) - ∫ s in (0 : ℝ)..N 0, G 0 (x 0 s) =
          ∫ τ in (0 : ℝ)..u, (bdy τ + fld τ) := by
  have hx_m : Measurable (Function.uncurry x) :=
    ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx).1
  obtain ⟨M₀, hM₀, hM⟩ := hx.norm_le_bound
  obtain ⟨CK, hCK0, hCK⟩ := hx.norm_consensusKernelField_le hN hψ
  obtain ⟨hK_meas, hK_eq⟩ := measurable_clamped_consensusKernelField hN hψ hx_m
  let N_cl : ℝ → ℝ := fun τ ↦ N (max τ 0)
  let K_cl : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun τ s ↦
    (N_cl τ)⁻¹ • ∫ s', (if 0 < s' ∧ s' ≤ N_cl τ then
      ψ (max ‖x τ s' - x τ s‖ 0) • (x τ s' - x τ s) else 0) ∂volume
  let Φ : ℝ → ℝ → F := fun τ s ↦ fderiv ℝ (Function.uncurry G) (τ, x τ s) (1, K_cl τ s)
  have hΦ_sm : StronglyMeasurable (Function.uncurry Φ) := by
    have hcont : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)) ↦ fderiv ℝ (Function.uncurry G) p.1 p.2) :=
      ((hG.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
    have hmap : Measurable (fun q : ℝ × ℝ ↦
        (((q.1, Function.uncurry x q), ((1 : ℝ), Function.uncurry K_cl q)) :
          (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)))) :=
      (measurable_fst.prodMk hx_m).prodMk (measurable_const.prodMk hK_meas)
    exact hcont.stronglyMeasurable.comp_measurable hmap
  have hΦ_eq {τ s : ℝ} (hτ : τ ∈ Icc 0 T) :
      Φ τ s = fderiv ℝ (Function.uncurry G) (τ, x τ s) (1, consensusKernelField ψ N x τ s) := by
    dsimp only [Φ]; rw [show K_cl τ s = consensusKernelField ψ N x τ s from hK_eq hτ]
  have hcomp : IsCompact (Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M₀) :=
    isCompact_Icc.prod (isCompact_closedBall 0 M₀)
  obtain ⟨MG, hMG⟩ := hcomp.exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨Cφ, hCφ⟩ := hcomp.exists_bound_of_continuousOn
    (hG.continuous_fderiv one_ne_zero).continuousOn
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans
    (hCφ (0, 0) ⟨left_mem_Icc.2 (ht.1.trans ht.2), Metric.mem_closedBall_self hM₀⟩)
  have hΦ_bd {τ s : ℝ} (hτ : τ ∈ Icc 0 T) (hs : s ∈ Icc 0 (N τ)) :
      ‖Φ τ s‖ ≤ Cφ * max 1 CK := by
    rw [hΦ_eq hτ]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (hCφ (τ, x τ s) ⟨hτ, Metric.mem_closedBall.2 ((dist_zero_right _).trans_le (hM hτ hs))⟩)
      (by rw [Prod.norm_mk, norm_one]; exact max_le_max le_rfl (hCK hτ hs))
      (norm_nonneg _) hCφ0)
  let A (u : ℝ) : F := ∫ s in (0 : ℝ)..N u, G u (x u s)
  let bdy (τ : ℝ) : F := (b τ (N τ) * N τ) • G τ (X τ (N τ))
  let fld (τ : ℝ) : F := ∫ s in (0 : ℝ)..N τ,
    fderiv ℝ (Function.uncurry G) (τ, x τ s) (1, consensusKernelField ψ N x τ s)
  let g (τ : ℝ) : F := bdy τ + fld τ
  have hbdy_int : IntegrableOn bdy (Ioc 0 t) := by
    let bdy_cl : ℝ → F := fun τ ↦ (b (max τ 0) (N_cl τ) * N_cl τ) • G τ (x τ (N_cl τ))
    have hN_cl_c : Continuous N_cl :=
      hN.continuousOn.comp_continuous (continuous_id.max continuous_const) fun τ ↦ le_max_right τ 0
    have hb_cl_c : Continuous (fun τ ↦ b (max τ 0) (N_cl τ)) :=
      hN.continuousOn_rate.comp_continuous (continuous_id.max continuous_const)
        fun τ ↦ le_max_right τ 0
    have hx_cl_m : Measurable (fun τ ↦ x τ (N_cl τ)) :=
      hx_m.comp (measurable_id.prodMk hN_cl_c.measurable)
    have hbdy_sm : StronglyMeasurable bdy_cl :=
      ((hb_cl_c.mul hN_cl_c).measurable.stronglyMeasurable.smul
        (hG.continuous.stronglyMeasurable.comp_measurable (measurable_id.prodMk hx_cl_m)))
    have hbdy_ae : bdy =ᵐ[volume.restrict (Ioc 0 t)] bdy_cl :=
      (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
        simp only [bdy, bdy_cl, N_cl, max_eq_left hτ.1.le,
          ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx).2.2.2.1 τ hτT]
    obtain ⟨CB, hCB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hN.continuousOn_rate.mul hN.continuousOn).mono Icc_subset_Ici_self :
        ContinuousOn (fun τ ↦ b τ (N τ) * N τ) (Icc 0 T))
    refine (integrableOn_const (C := CB * MG) (hs := measure_Ioc_lt_top.ne)).mono'
      (hbdy_sm.aestronglyMeasurable.congr hbdy_ae.symm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
    have hX_norm : ‖X τ (N τ)‖ ≤ M₀ := by
      rw [← ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx).2.2.2.1 τ hτT]
      exact hM hτT ⟨(hN.pos hτT.1).le, le_rfl⟩
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hCB τ hτT) (hMG (τ, X τ (N τ))
      ⟨hτT, Metric.mem_closedBall.2 ((dist_zero_right _).trans_le hX_norm)⟩)
      (norm_nonneg _) ((norm_nonneg _).trans (hCB 0 (left_mem_Icc.2 (ht.1.trans ht.2))))
  have hfld_int : IntegrableOn fld (Ioc 0 t) := by
    have hN_cl_c : Continuous N_cl :=
      hN.continuousOn.comp_continuous (continuous_id.max continuous_const) fun τ ↦ le_max_right τ 0
    let Ψ_cl : ℝ × ℝ → F := fun ⟨τ, s⟩ ↦ if 0 < s ∧ s ≤ N_cl τ then Φ τ s else 0
    have hΨ_sm : StronglyMeasurable Ψ_cl :=
      hΦ_sm.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hN_cl_c.measurable.comp measurable_fst)))
        stronglyMeasurable_const
    let fld_cl : ℝ → F := fun τ ↦ ∫ s, Ψ_cl (τ, s) ∂volume
    have hfld_sm : StronglyMeasurable fld_cl := hΨ_sm.integral_prod_right'
    have hfld_ae : fld =ᵐ[volume.restrict (Ioc 0 t)] fld_cl :=
      (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
        dsimp only [fld, fld_cl]
        rw [intervalIntegral.integral_of_le (hN.pos hτ.1.le).le,
          ← integral_indicator measurableSet_Ioc]
        congr 1; ext s; simp only [Ψ_cl, Set.indicator_apply, mem_Ioc, N_cl, max_eq_left hτ.1.le]
        split_ifs <;> simp [hΦ_eq hτT]
    refine (integrableOn_const (C := N T * (Cφ * max 1 CK)) (hs := measure_Ioc_lt_top.ne)).mono'
      (hfld_sm.aestronglyMeasurable.congr hfld_ae.symm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
    have hNτ := hN.pos hτT.1
    dsimp only [fld]
    have hm : ‖∫ s in (0 : ℝ)..N τ,
        fderiv ℝ (Function.uncurry G) (τ, x τ s) (1, consensusKernelField ψ N x τ s)‖ ≤
        (Cφ * max 1 CK) * |N τ - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [uIoc_of_le hNτ.le] at hs
        rw [← hΦ_eq hτT]
        exact hΦ_bd hτT ⟨hs.1.le, hs.2⟩
    rw [sub_zero, abs_of_nonneg hNτ.le, mul_comm] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right
      (hN.monotoneOn hτT.1 (ht.1.trans ht.2) hτT.2) (by positivity))
  have hg_int : IntegrableOn g (Ioc 0 t) := hbdy_int.add hfld_int
  have hA_diff : ∀ u ∈ Icc 0 t, A u - A 0 = ∫ τ in (0 : ℝ)..u, g τ := fun u hu ↦ by
    have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    have hGu_int : IntervalIntegrable (fun s ↦ G u (x u s)) volume 0 (N u) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hN.pos hu.1).le]
      refine (integrableOn_const (C := MG) (hs := measure_Ioc_lt_top.ne)).mono'
        (hG.continuous.stronglyMeasurable.comp_measurable
          ((measurable_const (a := u)).prodMk (hx.measurable_slice u))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hMG (u, x u s)
        ⟨huT, Metric.mem_closedBall.2 ((dist_zero_right _).trans_le (hM huT ⟨hs.1.le, hs.2⟩))⟩
    have hG0_int : IntervalIntegrable (fun s ↦ G 0 (x 0 s)) volume 0 (N 0) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hN.zero_pos.le]
      refine (integrableOn_const (C := MG) (hs := measure_Ioc_lt_top.ne)).mono'
        (hG.continuous.stronglyMeasurable.comp_measurable
          ((measurable_const (a := (0 : ℝ))).prodMk
            (hx.measurable_slice 0))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hMG (0, x 0 s) ⟨left_mem_Icc.2 (ht.1.trans ht.2), Metric.mem_closedBall.2
        ((dist_zero_right _).trans_le (hM (left_mem_Icc.2 (ht.1.trans ht.2)) ⟨hs.1.le, hs.2⟩))⟩
    have hN0u : N 0 ≤ N u := hN.monotoneOn le_rfl hu.1 hu.1
    have hsplit_u : A u =
        (∫ s in (0 : ℝ)..N 0, G u (x u s)) + ∫ s in N 0..N u, G u (x u s) := by
      dsimp only [A]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hGu_int.mono_set (by
          rw [uIcc_of_le hN.zero_pos.le, uIcc_of_le (hN.pos hu.1).le]
          exact Icc_subset_Icc_right hN0u))
        (hGu_int.mono_set (by
          rw [uIcc_of_le hN0u, uIcc_of_le (hN.pos hu.1).le]
          exact Icc_subset_Icc_left hN.zero_pos.le))).symm
    have hG_init_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 (N 0))),
        G u (x u s) - G 0 (x 0 s) = ∫ τ in (0 : ℝ)..u, Φ τ s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne (N 0))]
        with s hs hsne
      have hs0N : s ∈ Ioo 0 (N 0) := ⟨hs.1, lt_of_le_of_ne hs.2 hsne⟩
      have hd : ∀ τ ∈ Icc 0 u, HasDerivWithinAt (fun v ↦ G v (x v s)) (Φ τ s) (Icc 0 u) τ :=
        fun τ hτ ↦ by
          have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans huT.2⟩
          rw [hΦ_eq hτT]
          have hfG := (hG.differentiable one_ne_zero (τ, x τ s)).hasFDerivAt
          have hcomp := (hfG.comp_hasFDerivWithinAt τ ((hasDerivWithinAt_id τ (Icc 0 u)).prodMk
            (hasDerivWithinAt_slice_on_Icc hN hx le_rfl huT.2 hs0N.1.le hs0N.2 τ hτ))
            ).hasDerivWithinAt
          simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hcomp
      have hint : IntervalIntegrable (fun τ ↦ Φ τ s) volume 0 u :=
        intervalIntegrable_of_hasDerivWithinAt_bound (Cφ * max 1 CK) le_rfl hu.1 le_rfl hd
          fun τ hτ ↦ hΦ_bd ⟨hτ.1, hτ.2.trans huT.2⟩
            ⟨hs0N.1.le, hs0N.2.le.trans (hN.monotoneOn le_rfl hτ.1 hτ.1)⟩
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
        (fun τ hτ ↦ (hd τ hτ).continuousWithinAt)
        (fun τ hτ ↦ (hd τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
        hint).symm
    have hG_inc_ae : ∀ᵐ s ∂(volume.restrict (Ioc (N 0) (N u))),
        G u (x u s) - G (populationGrowthInv N s) (x (populationGrowthInv N s) s) =
          ∫ τ in (populationGrowthInv N s)..u, Φ τ s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne (N u))]
        with s hs hsne
      have hsoo : s ∈ Ioo (N 0) (N u) := ⟨hs.1, lt_of_le_of_ne hs.2 hsne⟩
      obtain ⟨hτpos, _, hτu, hNτ⟩ := populationGrowthInv_props_of_lt hN le_rfl hu.1 hsoo.1 hsoo.2
      have hx_s : ∀ τ ∈ Icc (populationGrowthInv N s) u,
          HasDerivWithinAt (fun v ↦ x v s) (consensusKernelField ψ N x τ s)
            (Icc (populationGrowthInv N s) u) τ := fun τ hτ ↦
        (((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx).2.2.2.2.2 (s, τ)
          (by rw [mem_consensusDomain₂_iff]
              exact ⟨hsoo.1, hsoo.2.le.trans (hN.monotoneOn hu.1 (ht.1.trans ht.2) huT.2),
                hτ.1, hτ.2.trans huT.2⟩)).mono (Icc_subset_Icc_right huT.2)
      have hd : ∀ τ ∈ Icc (populationGrowthInv N s) u,
          HasDerivWithinAt (fun v ↦ G v (x v s)) (Φ τ s) (Icc (populationGrowthInv N s) u) τ :=
        fun τ hτ ↦ by
          have hτT : τ ∈ Icc 0 T := ⟨hτpos.le.trans hτ.1, hτ.2.trans huT.2⟩
          rw [hΦ_eq hτT]
          have hfG := (hG.differentiable one_ne_zero (τ, x τ s)).hasFDerivAt
          have hcomp := (hfG.comp_hasFDerivWithinAt τ ((hasDerivWithinAt_id τ
            (Icc (populationGrowthInv N s) u)).prodMk (hx_s τ hτ))).hasDerivWithinAt
          simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hcomp
      have hint : IntervalIntegrable (fun τ ↦ Φ τ s) volume (populationGrowthInv N s) u :=
        intervalIntegrable_of_hasDerivWithinAt_bound (Cφ * max 1 CK) le_rfl hτu le_rfl hd
          fun τ hτ ↦ hΦ_bd ⟨hτpos.le.trans hτ.1, hτ.2.trans huT.2⟩
            ⟨hN.zero_pos.le.trans hsoo.1.le,
              hNτ ▸ hN.monotoneOn hτpos.le (hτpos.le.trans hτ.1) hτ.1⟩
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτu
        (fun τ hτ ↦ (hd τ hτ).continuousWithinAt)
        (fun τ hτ ↦ (hd τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
        hint).symm
    have h_push : ∫ s in (N 0)..N u,
        G (populationGrowthInv N s) (x (populationGrowthInv N s) s) = ∫ τ in (0 : ℝ)..u, bdy τ := by
      have hm_inv : AEStronglyMeasurable
          (fun s ↦ G (populationGrowthInv N s) (x (populationGrowthInv N s) s))
          (volume.restrict (Ioc (N 0) (N u))) :=
        (hG.continuous.stronglyMeasurable.comp_measurable
          ((measurable_populationGrowthInv N).prodMk
            (hx_m.comp ((measurable_populationGrowthInv N).prodMk measurable_id)))
          ).aestronglyMeasurable
      have hp := integral_Ioc_population_comp hN hu.1
        (fun τ s ↦ G τ (x τ s)) hm_inv
      rw [hp]; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hu.1] at hτ
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans huT.2⟩
      simp only [bdy, ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx).2.2.2.1 τ hτT]
    let μu := volume.restrict (Ioc (0 : ℝ) u)
    let μN := volume.restrict (Ioc (0 : ℝ) (N u))
    let N_cl' : ℝ → ℝ := fun τ ↦ N (max τ 0)
    have hN_cl'_c : Continuous N_cl' :=
      hN.continuousOn.comp_continuous (continuous_id.max continuous_const) fun τ ↦ le_max_right τ 0
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < N_cl' p.1}
    have hS_meas : MeasurableSet S :=
      measurableSet_lt measurable_snd (hN_cl'_c.measurable.comp measurable_fst)
    have hS_int : Integrable (S.indicator fun p : ℝ × ℝ ↦ Φ p.1 p.2) (μu.prod μN) := by
      have : IsFiniteMeasure μu := ⟨by simp [μu]⟩
      have : IsFiniteMeasure μN := ⟨by simp [μN]⟩
      refine (integrable_const (Cφ * max 1 CK)).mono'
        ((hΦ_sm.aestronglyMeasurable.comp_measurable
          (measurable_fst.prodMk measurable_snd)).indicator hS_meas) ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with ⟨τ, s⟩ hp
      by_cases hpS : (τ, s) ∈ S
      · rw [Set.indicator_of_mem hpS]
        have hτT : τ ∈ Icc 0 T := ⟨hp.1.1.le, hp.1.2.trans huT.2⟩
        have hsN : s ≤ N τ := by
          have hs' : s < N (max τ 0) := hpS
          rw [max_eq_left hp.1.1.le] at hs'; exact hs'.le
        exact hΦ_bd hτT ⟨hp.2.1.le, hsN⟩
      · rw [Set.indicator_of_notMem hpS, norm_zero]; positivity
    have hFub_τs : ∫ p, S.indicator (fun p : ℝ × ℝ ↦ Φ p.1 p.2) p ∂(μu.prod μN) =
        ∫ τ in (0 : ℝ)..u, fld τ := by
      rw [integral_prod _ hS_int, intervalIntegral.integral_of_le hu.1]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans huT.2⟩
      have hset : Ioc 0 (N u) ∩ Iio (N τ) = Ioo 0 (N τ) := by
        ext s; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
          fun h ↦ ⟨⟨h.1, h.2.le.trans (hN.monotoneOn hτ.1.le hu.1 hτ.2)⟩, h.2⟩⟩
      have hind : (fun s : ℝ ↦ (S.indicator fun p : ℝ × ℝ ↦ Φ p.1 p.2) (τ, s)) =
          (Iio (N τ)).indicator (fun s ↦ Φ τ s) := by
        ext s; simp [S, Set.indicator_apply, N_cl', max_eq_left hτ.1.le]
      dsimp only [μN, fld]
      rw [hind, setIntegral_indicator measurableSet_Iio, hset,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (hN.pos hτ.1.le).le]
      exact intervalIntegral.integral_congr fun s _ ↦ hΦ_eq hτT
    have hFub_sτ : ∫ p, S.indicator (fun p : ℝ × ℝ ↦ Φ p.1 p.2) p ∂(μu.prod μN) =
        (∫ s in (0 : ℝ)..N 0, ∫ τ in (0 : ℝ)..u, Φ τ s) +
          ∫ s in (N 0)..N u, ∫ τ in (populationGrowthInv N s)..u, Φ τ s := by
      rw [integral_prod_symm _ hS_int]
      have hsplit_s : ∫ s in Ioc 0 (N u), (∫ τ in Ioc 0 u,
            (S.indicator fun p : ℝ × ℝ ↦ Φ p.1 p.2) (τ, s)) =
          (∫ s in Ioc 0 (N 0), ∫ τ in Ioc 0 u, (S.indicator fun p : ℝ × ℝ ↦ Φ p.1 p.2) (τ, s)) +
            ∫ s in Ioc (N 0) (N u),
              ∫ τ in Ioc 0 u, (S.indicator fun p : ℝ × ℝ ↦ Φ p.1 p.2) (τ, s) := by
        have hI : IntegrableOn (fun s ↦ ∫ τ in Ioc 0 u,
              (S.indicator fun p : ℝ × ℝ ↦ Φ p.1 p.2) (τ, s)) (Ioc 0 (N u)) :=
          hS_int.integral_prod_right
        rw [← setIntegral_union
          (disjoint_left.2 fun (_ : ℝ) (h1 : _ ∈ Ioc 0 (N 0)) (h2 : _ ∈ Ioc (N 0) (N u)) ↦
            h2.1.not_ge h1.2) measurableSet_Ioc
          (hI.mono_set (Ioc_subset_Ioc_right hN0u))
          (hI.mono_set (Ioc_subset_Ioc_left hN.zero_pos.le)),
          Ioc_union_Ioc_eq_Ioc hN.zero_pos.le hN0u]
      rw [hsplit_s, intervalIntegral.integral_of_le hN.zero_pos.le,
        intervalIntegral.integral_of_le hN0u]
      congr 1
      · refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [volume.ae_ne (N 0)] with s hsne hs
        have hlt : s < N 0 := lt_of_le_of_ne hs.2 hsne
        rw [intervalIntegral.integral_of_le hu.1]
        refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
        have hsτ : s < N_cl' τ := by
          simpa [N_cl', max_eq_left hτ.1.le] using hlt.trans_le (hN.le_self hτ.1.le)
        simp [S, hsτ]
      · refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [volume.ae_ne (N u)] with s hsne hs
        have hsoo : s ∈ Ioo (N 0) (N u) := ⟨hs.1, lt_of_le_of_ne hs.2 hsne⟩
        obtain ⟨_, _, hτu, _⟩ := populationGrowthInv_props_of_lt hN le_rfl hu.1 hsoo.1 hsoo.2
        have hset : Ioc 0 u ∩ Ioi (populationGrowthInv N s) = Ioc (populationGrowthInv N s) u := by
          ext τ; exact ⟨fun h ↦ ⟨h.2, h.1.2⟩,
            fun h ↦ ⟨⟨(populationGrowthInv_nonneg N s).trans_lt h.1, h.2⟩, h.1⟩⟩
        have hind : (fun τ : ℝ ↦ (S.indicator fun p : ℝ × ℝ ↦ Φ p.1 p.2) (τ, s)) =
            (Ioi (populationGrowthInv N s)).indicator (fun τ ↦ Φ τ s) := by
          ext τ; simp only [S, Set.indicator_apply, mem_ofPred_eq, mem_Ioi]
          rcases lt_or_ge τ 0 with hτ0 | hτ0
          · have h1 : ¬ s < N_cl' τ := by
              change ¬ s < N (max τ 0); rw [max_eq_right hτ0.le]; exact hsoo.1.not_gt
            have h2 : ¬ populationGrowthInv N s < τ :=
              not_lt.2 (hτ0.le.trans (populationGrowthInv_nonneg N s))
            simp [h1, h2]
          · have h_iff : s < N τ ↔ populationGrowthInv N s < τ := by
              constructor
              · intro hsN
                exact (hN.populationGrowthInv_lt_of_lt hτ0 hsN).resolve_right fun h0 ↦
                  hsoo.1.not_gt (h0 ▸ hsN)
              · intro hinv
                obtain ⟨v, hv, hvt⟩ := exists_lt_of_csInf_lt
                  (s := {v : ℝ | 0 ≤ v ∧ s < N v}) ⟨u, hu.1, hsoo.2⟩
                  (by rw [← populationGrowthInv_def]; exact hinv)
                exact hv.2.trans_le (hN.monotoneOn hv.1 hτ0 hvt.le)
            simp [N_cl', max_eq_left hτ0, h_iff]
        rw [hind, setIntegral_indicator measurableSet_Ioi, hset,
          ← intervalIntegral.integral_of_le hτu]
    have hint_diff1 : ∫ s in (0 : ℝ)..N 0, G u (x u s) - G 0 (x 0 s) =
        ∫ s in (0 : ℝ)..N 0, ∫ τ in (0 : ℝ)..u, Φ τ s := by
      rw [intervalIntegral.integral_of_le hN.zero_pos.le,
        intervalIntegral.integral_of_le hN.zero_pos.le]
      exact setIntegral_congr_ae measurableSet_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).1 hG_init_ae)
    have hint_diff2 : ∫ s in (N 0)..N u,
          (G u (x u s) - G (populationGrowthInv N s) (x (populationGrowthInv N s) s)) =
        ∫ s in (N 0)..N u, ∫ τ in (populationGrowthInv N s)..u, Φ τ s := by
      rw [intervalIntegral.integral_of_le hN0u, intervalIntegral.integral_of_le hN0u]
      exact setIntegral_congr_ae measurableSet_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).1 hG_inc_ae)
    have hGu_0 : IntervalIntegrable (fun s ↦ G u (x u s)) volume 0 (N 0) :=
      hGu_int.mono_set (by
        rw [uIcc_of_le hN.zero_pos.le, uIcc_of_le (hN.pos hu.1).le]
        exact Icc_subset_Icc_right hN0u)
    have hGu_inc : IntervalIntegrable (fun s ↦ G u (x u s)) volume (N 0) (N u) :=
      hGu_int.mono_set (by
        rw [uIcc_of_le hN0u, uIcc_of_le (hN.pos hu.1).le]
        exact Icc_subset_Icc_left hN.zero_pos.le)
    have hGinv_inc : IntervalIntegrable
        (fun s ↦ G (populationGrowthInv N s) (x (populationGrowthInv N s) s)) volume
          (N 0) (N u) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hN0u]
      refine (integrableOn_const (C := MG) (hs := measure_Ioc_lt_top.ne)).mono'
        (hG.continuous.stronglyMeasurable.comp_measurable
          ((measurable_populationGrowthInv N).prodMk
            (hx_m.comp ((measurable_populationGrowthInv N).prodMk measurable_id)))
          ).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne (N u))]
        with s hs hsne
      have hsoo : s ∈ Ioo (N 0) (N u) := ⟨hs.1, lt_of_le_of_ne hs.2 hsne⟩
      obtain ⟨hτp, _, hτu, hNτ⟩ := populationGrowthInv_props_of_lt hN le_rfl hu.1 hsoo.1 hsoo.2
      exact hMG (_, _) ⟨⟨hτp.le, hτu.trans huT.2⟩,
        Metric.mem_closedBall.2 ((dist_zero_right _).trans_le
          (hM ⟨hτp.le, hτu.trans huT.2⟩ ⟨hN.zero_pos.le.trans hsoo.1.le, hNτ.ge⟩))⟩
    rw [intervalIntegral.integral_sub hGu_0 hG0_int] at hint_diff1
    rw [intervalIntegral.integral_sub hGu_inc hGinv_inc] at hint_diff2
    have htot := congrArg₂ (· + ·) hint_diff1 hint_diff2
    rw [← hFub_sτ, hFub_τs, h_push] at htot
    have hadd_u : ∫ τ in (0 : ℝ)..u, g τ = (∫ τ in (0 : ℝ)..u, bdy τ) + ∫ τ in (0 : ℝ)..u, fld τ :=
      intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).2
          (hbdy_int.mono_set (Ioc_subset_Ioc_right hu.2)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).2
          (hfld_int.mono_set (Ioc_subset_Ioc_right hu.2)))
    rw [hsplit_u, hadd_u, ← htot]; dsimp only [A]; abel
  exact ⟨hbdy_int, hfld_int, hA_diff⟩

/-- Measurable moving-boundary integral identity on `[0, T]` (without continuity on `X` or strict
monotonicity on `N`):
`∫ s in 0..N t, G t (x t s) - ∫ s in 0..N 0, G 0 (x 0 s) = ∫ τ in 0..t, ...`. -/
theorem integral_movingBoundary_eq_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {G : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..N t, G t (x t s)) - ∫ s in (0 : ℝ)..N 0, G 0 (x 0 s) =
      ∫ τ in (0 : ℝ)..t, ((b τ (N τ) * N τ) • G τ (X τ (N τ)) +
        ∫ s in (0 : ℝ)..N τ,
          fderiv ℝ (Function.uncurry G) (τ, x τ s) (1, consensusKernelField ψ N x τ s)) :=
  (integral_movingBoundary_eq_sub_and_int hG hN hψ hx ht).2.2 t (right_mem_Icc.2 ht.1)

/-- Measurable moving-domain integral balance law: for any `ContDiff ℝ 1` map `G` and any
classical consensus solution `x` on `[0, T]` (with no continuity assumption on `X` and no strict
monotonicity assumption on `N`),
`(N t)⁻¹ • ∫ s in 0..N t, G t (x t s) = (N 0)⁻¹ • ∫ s in 0..N 0, G 0 (x 0 s) + ∫ τ in 0..t, ...`. -/
theorem integral_movingAvg_eq_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {G : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (N t)⁻¹ • ∫ s in (0 : ℝ)..N t, G t (x t s) =
      ((N 0)⁻¹ • ∫ s in (0 : ℝ)..N 0, G 0 (x 0 s)) +
        ∫ τ in (0 : ℝ)..t, (-b τ (N τ) • ((N τ)⁻¹ • ∫ s in (0 : ℝ)..N τ, G τ (x τ s)) +
          b τ (N τ) • G τ (X τ (N τ)) +
          (N τ)⁻¹ • ∫ s in (0 : ℝ)..N τ,
            fderiv ℝ (Function.uncurry G) (τ, x τ s) (1, consensusKernelField ψ N x τ s)) := by
  obtain ⟨hbdy_int, hfld_int, hA_diff⟩ := integral_movingBoundary_eq_sub_and_int hG hN hψ hx ht
  let A (u : ℝ) : F := ∫ s in (0 : ℝ)..N u, G u (x u s)
  let bdy (τ : ℝ) : F := (b τ (N τ) * N τ) • G τ (X τ (N τ))
  let fld (τ : ℝ) : F := ∫ s in (0 : ℝ)..N τ,
    fderiv ℝ (Function.uncurry G) (τ, x τ s) (1, consensusKernelField ψ N x τ s)
  have hg_int : IntegrableOn (fun τ ↦ bdy τ + fld τ) (Ioc 0 t) := hbdy_int.add hfld_int
  have hw_cont : ContinuousOn (fun τ ↦ (N τ)⁻¹) (Icc 0 t) :=
    (hN.continuousOn.mono Icc_subset_Ici_self).inv₀ fun τ hτ ↦ (hN.pos hτ.1).ne'
  have hw_deriv : ∀ τ ∈ Icc 0 t,
      HasDerivWithinAt (fun v ↦ (N v)⁻¹) (-b τ (N τ) * (N τ)⁻¹) (Icc 0 t) τ := fun τ hτ ↦ by
    have hN_d : HasDerivWithinAt N (b τ (N τ) * N τ) (Icc 0 t) τ := by
      rw [hasPopulationGrowth_iff] at hN; exact (hN.2.2.2 τ hτ.1).mono Icc_subset_Ici_self
    exact (hN_d.inv (hN.pos hτ.1).ne').congr_deriv (by field_simp [(hN.pos hτ.1).ne'])
  have hw'_cont : ContinuousOn (fun τ ↦ -b τ (N τ) * (N τ)⁻¹) (Icc 0 t) :=
    ((hN.continuousOn_rate.mono Icc_subset_Ici_self).neg).mul hw_cont
  have hibp := intervalIntegral_smul_add_deriv_eq_sub ht.1 hw_cont hw_deriv hw'_cont hg_int hA_diff
  rw [eq_add_of_sub_eq' hibp]
  refine congrArg ((N 0)⁻¹ • A 0 + ·) (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
  rw [uIcc_of_le ht.1] at hτ
  have hNτ := hN.pos hτ.1
  dsimp only [A, bdy, fld]
  rw [smul_add, smul_smul, ← smul_smul (-b τ (N τ)) (N τ)⁻¹,
    show (N τ)⁻¹ * (b τ (N τ) * N τ) = b τ (N τ) by field_simp [hNτ.ne']]
  module

end MovingDomainBalance

end Papers.arxiv_2505_19791
