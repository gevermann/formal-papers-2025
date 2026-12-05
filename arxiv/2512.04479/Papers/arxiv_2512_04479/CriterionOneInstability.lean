module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479 (v2),
   https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.CrackRegularity
public import Papers.arxiv_2512_04479.SecondOrderTaylor
public import Papers.arxiv_2512_04479.StabilityCore

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2512_04479.HardyCutoffs
import Papers.arxiv_2512_04479.StabilityGluing
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.Interval

/-!
# Criterion 1 Instability of Equilibria with an Internal Crack (Proposition 4.1)

Formalizes Proposition 4.1 (`\label{c1p1}`, `1D_Dissipation.tex`)
under standard Lean axioms: every equilibrium inverse deformation `h ∈ K ⊂ H²(0, λ)` with
nondegenerate cracks and an internal crack `[y₁, y₂] ⊆ B_h` (`y₁ < y₂`, `y₁, y₂ ∈ C_h`) is
unstable with respect to Criterion 1 (`¬ IsUnrestrictedLocalMin`), proved by constructing a
variation `η ∈ V_h^1` with `η' = 0` on `B_h` and `δ²E*_ε[λ, h; η, η] < 0` and applying Theorem 4.1
(`secondVariation_nonneg_of_isUnrestrictedLocalMin`).

## Main results

* `Papers.arxiv_2512_04479.exists_neg_secondVariation_admissibleOne_of_internal_crack`:
  Criterion 1 instability variation for any `C²` inverse potential `W_star` and any broken
  equilibrium with an internal crack.
* `Papers.arxiv_2512_04479.not_isUnrestrictedLocalMin_of_internal_crack`,
  `Papers.arxiv_2512_04479.not_isUnrestrictedLocalMin_of_exists_internal_crack`:
  Proposition 4.1, instability of any broken equilibrium with an internal crack
  under Criterion 1.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 4.2, Proposition 4.1 (`\label{c1p1}`, lines 594–623):
    `exists_neg_secondVariation_admissibleOne_of_internal_crack`,
    `not_isUnrestrictedLocalMin_of_internal_crack`,
    `not_isUnrestrictedLocalMin_of_exists_internal_crack`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

section CriterionOneInstability

variable {lam : ℝ}

private lemma secondVariationBilin_smul_right (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam)
    (c : ℝ) (h η₁ η₂ : BarH2 lam) :
    secondVariationBilin ε W_star hlam h η₁ (c • η₂) =
      c * secondVariationBilin ε W_star hlam h η₁ η₂ := by
  rw [secondVariationBilin_def, secondVariationBilin_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (invDefCurv_smul_ae c η₂),
    Measure.ae_ne volume lam] with y hy hne hyIoc
  rw [uIoc_of_le hlam.le] at hyIoc
  rw [hy ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩, invDefStrain_smul]; ring

private lemma hasWeakLineDerivOn_of_continuousOn_hasDerivAt {a b : ℝ} (hab : a < b)
    {u u' : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc a b))
    (hu'_cont : ContinuousOn u' (Icc a b))
    (hu_deriv : ∀ y ∈ Ioo a b, HasDerivAt u (u' y) y) :
    MemLp u' 2 (volume.restrict (Ioo a b)) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1 := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  have hmemLp_of_cont : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) →
      MemLp g 2 (volume.restrict (Ioo a b)) := fun g hg ↦ by
    obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine MemLp.of_bound ((hg.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) Cg ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hCg y (Ioo_subset_Icc_self hy)
  have hu_memLp := hmemLp_of_cont u hu_cont
  have hu'_memLp := hmemLp_of_cont u' hu'_cont
  refine ⟨hu'_memLp, TauCeti.hasWeakLineDerivOn_iff_testFunction.2
    ⟨inferInstance, IntegrableOn.locallyIntegrableOn (hu_memLp.integrable one_le_two),
      IntegrableOn.locallyIntegrableOn (hu'_memLp.integrable one_le_two), fun θ ↦ ?_⟩⟩
  have hθ_c1 : ContDiff ℝ 1 (θ : ℝ → ℝ) := θ.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hts := θ.tsupport_subset
  have hθa : (θ : ℝ → ℝ) a = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl a (hts hm).1
  have hθb : (θ : ℝ → ℝ) b = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl b (hts hm).2
  have hdθ_cont : Continuous (deriv (θ : ℝ → ℝ)) := hθ_c1.continuous_deriv le_rfl
  have hld_eq : ∀ y, lineDeriv ℝ (θ : ℝ → ℝ) y 1 = deriv (θ : ℝ → ℝ) y := fun y ↦
    (hθ_c1.differentiable one_ne_zero y).lineDeriv_eq_fderiv
  have hint_Ioo : ∀ g : ℝ → ℝ, (∀ y ∉ Ioo a b, g y = 0) →
      (∫ y, g y) = ∫ y in a..b, g y := fun g hg ↦ by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b) hg,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have h_out1 : ∀ y ∉ Ioo a b, lineDeriv ℝ (θ : ℝ → ℝ) y 1 • u y = 0 := fun y hy ↦ by
    rw [hld_eq]
    simp [Function.notMem_support.1 fun hm ↦ hy (hts (support_deriv_subset hm))]
  have h_out2 : ∀ y ∉ Ioo a b, (θ : ℝ → ℝ) y • u' y = 0 := fun y hy ↦ by
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hts hm)]
  rw [hint_Ioo _ h_out1, hint_Ioo _ h_out2]
  have hi1 : IntervalIntegrable (fun y ↦ u' y * (θ : ℝ → ℝ) y) volume a b :=
    (hu'_cont.mul hθ_c1.continuous.continuousOn).intervalIntegrable_of_Icc hab.le
  have hi2 : IntervalIntegrable (fun y ↦ u y * deriv (θ : ℝ → ℝ) y) volume a b :=
    (hu_cont.mul hdθ_cont.continuousOn).intervalIntegrable_of_Icc hab.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (hu_cont.mul hθ_c1.continuous.continuousOn)
    (fun y hy ↦ (hu_deriv y hy).mul (hθ_c1.differentiable one_ne_zero y).hasDerivAt)
    (hi1.add hi2)
  simp only [Pi.mul_apply, hθa, hθb, mul_zero, sub_self] at hftc
  have hlhs : ∫ y in a..b, lineDeriv ℝ (θ : ℝ → ℝ) y 1 • u y =
      ∫ y in a..b, u y * deriv (θ : ℝ → ℝ) y :=
    intervalIntegral.integral_congr fun y _ ↦ by rw [hld_eq, smul_eq_mul, mul_comm]
  have hrhs : ∫ y in a..b, (θ : ℝ → ℝ) y • u' y = ∫ y in a..b, u' y * (θ : ℝ → ℝ) y :=
    intervalIntegral.integral_congr fun y _ ↦ by rw [smul_eq_mul, mul_comm]
  rw [hlhs, hrhs]
  linarith [hftc, intervalIntegral.integral_add hi1 hi2]

private lemma integral_mul_invDefCurv_add_deriv_mul_strain
    (hlam : 0 < lam) (χ : BarH2 lam) {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ Icc 0 lam)
    {g g' : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc a b)) (hg'_cont : ContinuousOn g' (Icc a b))
    (hg_deriv : ∀ y ∈ Ioo a b, HasDerivAt g (g' y) y) :
    ∫ y in a..b, (g y * invDefCurv χ y + g' y * invDefStrain hlam χ y) =
      g b * invDefStrain hlam χ b - g a * invDefStrain hlam χ a := by
  let g'_ext : ℝ → ℝ := fun y ↦ g' (projIcc a b hab.le y)
  have hg'_ext_cont : Continuous g'_ext :=
    hg'_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun y ↦
      (projIcc a b hab.le y).2
  let g_ext : ℝ → ℝ := fun y ↦ g a + ∫ t in a..y, g'_ext t
  have hg_ext_deriv : ∀ y, HasDerivAt g_ext (g'_ext y) y := fun y ↦ by
    simpa [g_ext] using (intervalIntegral.integral_hasDerivAt_right
      (hg'_ext_cont.intervalIntegrable a y)
      (hg'_ext_cont.stronglyMeasurableAtFilter volume (𝓝 y))
      hg'_ext_cont.continuousAt).const_add (g a)
  have hg_ext_c1 : ContDiff ℝ 1 g_ext :=
    contDiff_one_iff_deriv.2 ⟨fun y ↦ (hg_ext_deriv y).differentiableAt,
      (funext fun y ↦ (hg_ext_deriv y).deriv) ▸ hg'_ext_cont⟩
  have hg_ext_eq : ∀ y ∈ Icc a b, g_ext y = g y := fun y hy ↦ by
    have hay : a ≤ y := hy.1
    have hcongr : ∫ t in a..y, g'_ext t = ∫ t in a..y, g' t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hay] at ht
        dsimp [g'_ext]; rw [projIcc_of_mem hab.le ⟨ht.1, ht.2.trans hy.2⟩]
    have hint_g' : IntervalIntegrable g' volume a y := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hay]
      exact (hg'_cont.mono (Icc_subset_Icc le_rfl hy.2)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hay
      (hg_cont.mono (Icc_subset_Icc le_rfl hy.2))
      (fun t ht ↦ hg_deriv t ⟨ht.1, ht.2.trans_le hy.2⟩) hint_g'
    dsimp [g_ext]; rw [hcongr, hftc]; ring
  have hsub_Ioo : Ioo a b ⊆ Ioo 0 lam := by
    rw [← interior_Icc (a := (0 : ℝ)) (b := lam)]
    exact isOpen_Ioo.subset_interior_iff.2 (Ioo_subset_Icc_self.trans hsub)
  have hweak_χ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (invDefStrain hlam χ) (invDefCurv χ) 1 := by
    have h0 := (TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder χ).mono
      (show (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo 0 lam, isOpen_Ioo⟩ from hsub_Ioo)
    exact (h0.congr_ae (ae_restrict_of_ae_restrict_of_subset hsub_Ioo
      (gradient_lowerOrder_ae_eq_invDefStrain hlam χ))).congr_ae_deriv
        (Eventually.of_forall fun y ↦ (invDefCurv_def χ y).symm)
  have hcurv_memLp : MemLp (invDefCurv χ) 2 (volume.restrict (Ioo a b)) :=
    (memLp_invDefCurv χ).mono_measure (Measure.restrict_mono hsub_Ioo le_rfl)
  have hibp := hweak_χ.integral_deriv_smul_eq_sub (hcurv_memLp.integrable one_le_two)
    (continuous_invDefStrain hlam χ).continuousOn EventuallyEq.rfl hab.le hg_ext_c1
  simp only [smul_eq_mul] at hibp
  have ha_mem : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hb_mem : b ∈ Icc a b := right_mem_Icc.2 hab.le
  rw [hg_ext_eq a ha_mem, hg_ext_eq b hb_mem] at hibp
  have hint1 : IntervalIntegrable (fun y ↦ g y * invDefCurv χ y) volume a b := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 ?_
    obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    have _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
    have hg_memLp : MemLp g 2 (volume.restrict (Ioo a b)) := by
      refine MemLp.of_bound ((hg_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) Cg ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact hCg y (Ioo_subset_Icc_self hy)
    exact hg_memLp.integrable_mul hcurv_memLp
  have hint2 : IntervalIntegrable (fun y ↦ g' y * invDefStrain hlam χ y) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      ((hg'_cont.mul (continuous_invDefStrain hlam χ).continuousOn).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
  have h1 : ∫ y in a..b, g y * invDefCurv χ y = ∫ y in a..b, g_ext y * invDefCurv χ y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hab.le] at hy; rw [hg_ext_eq y hy]
  have h2 : ∫ y in a..b, g' y * invDefStrain hlam χ y =
      ∫ y in a..b, deriv g_ext y * invDefStrain hlam χ y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hab.le] at hy
      rw [(hg_ext_deriv y).deriv]; dsimp [g'_ext]; rw [projIcc_of_mem hab.le hy]
  rw [intervalIntegral.integral_add hint1 hint2, h1, h2]
  linarith [hibp]

private lemma continuousOn_iteratedDerivWithin_two_of_isMeasureEquilibrium
    {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) :
    ContinuousOn (iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam)) (Icc 0 lam) := by
  have hc2 := contDiffOn_two_Icc_of_isMeasureEquilibrium hε hWs hlam hm
  have hc1 := hc2.derivWithin (uniqueDiffOn_Icc hlam) (m := 1) le_rfl
  have hc0 := hc1.continuousOn_derivWithin (uniqueDiffOn_Icc hlam) le_rfl
  have heq : iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) =
      derivWithin (derivWithin (invDefVal hlam h) (Icc 0 lam)) (Icc 0 lam) := by
    ext t; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  rwa [← heq] at hc0

private lemma hasDerivAt_invDefStrain_of_isMeasure
    {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) {y : ℝ} (hy : y ∈ Ioo 0 lam) :
    HasDerivAt (invDefStrain hlam h)
      (iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) y) y := by
  have hc2_Ioo : ContDiffOn ℝ 2 (invDefVal hlam h) (Ioo 0 lam) :=
    (contDiffOn_two_Icc_of_isMeasureEquilibrium hε hWs hlam hm).mono Ioo_subset_Icc_self
  have hc1_d : ContDiffOn ℝ 1 (deriv (invDefVal hlam h)) (Ioo 0 lam) :=
    hc2_Ioo.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl
  have hc1_strain : ContDiffOn ℝ 1 (invDefStrain hlam h) (Ioo 0 lam) :=
    hc1_d.congr fun t ht ↦ (hasDerivAt_invDefVal hlam h ht).deriv.symm
  have hnhds : deriv (invDefVal hlam h) =ᶠ[𝓝 y] invDefStrain hlam h :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
      (hasDerivAt_invDefVal hlam h ht).deriv
  have hd_strain : DifferentiableAt ℝ (invDefStrain hlam h) y :=
    (hc1_strain.contDiffAt (Ioo_mem_nhds hy.1 hy.2)).differentiableAt one_ne_zero
  rw [← iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h hy, iteratedDeriv_succ,
    iteratedDeriv_one, hnhds.deriv_eq]
  exact hd_strain.hasDerivAt

private lemma hasDerivAt_curv_on_good_Ioo
    {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) {a b : ℝ} (hG_sub : Ioo a b ⊆ goodSet hlam h)
    {y : ℝ} (hy : y ∈ Ioo a b) :
    HasDerivAt (iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam))
      ((ε ^ 2)⁻¹ * (invStress W_star (invDefStrain hlam h y) -
        duBoisReymondConst W_star hlam h μ)) y := by
  have hG_Ioo : Ioo a b ⊆ Ioo 0 lam := by
    rw [← interior_Icc (a := (0 : ℝ)) (b := lam)]
    exact isOpen_Ioo.subset_interior_iff.2
      (hG_sub.trans fun _ hz ↦ ((mem_goodSet_iff hlam h _).1 hz).1)
  have hc4 := contDiffOn_four_goodSet_of_isMeasureEquilibrium hε hWs hlam hm hG_sub
    isOpen_Ioo isPreconnected_Ioo
  have hd2_diff : DifferentiableAt ℝ (iteratedDeriv 2 (invDefVal hlam h)) y := by
    have hcd1 : ContDiffOn ℝ 2 (iteratedDeriv 2 (invDefVal hlam h)) (Ioo a b) := by
      have h1 := hc4.deriv_of_isOpen isOpen_Ioo (m := 3) le_rfl
      have h2 := h1.deriv_of_isOpen isOpen_Ioo (m := 2) le_rfl
      have heq2 : deriv (deriv (invDefVal hlam h)) = iteratedDeriv 2 (invDefVal hlam h) := by
        ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rwa [heq2] at h2
    exact (hcd1.contDiffAt (Ioo_mem_nhds hy.1 hy.2)).differentiableAt (by norm_num)
  have hnhds : iteratedDeriv 2 (invDefVal hlam h) =ᶠ[𝓝 y]
      iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds (hG_Ioo hy).1 (hG_Ioo hy).2) fun t ht ↦
      iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h ht
  have hd3 := iteratedDeriv_three_eq_on_goodSet hε hWs hlam hm hG_sub isOpen_Ioo
    isPreconnected_Ioo hy
  have h3_eq : deriv (iteratedDeriv 2 (invDefVal hlam h)) y =
      (ε ^ 2)⁻¹ * (invStress W_star (invDefStrain hlam h y) -
        duBoisReymondConst W_star hlam h μ) := by
    rw [← iteratedDeriv_succ (n := 2), ← hd3, inv_mul_cancel_left₀ (sq_pos_of_pos hε).ne']
  exact (hd2_diff.hasDerivAt.congr_of_eventuallyEq hnhds.symm).congr_deriv h3_eq

private lemma first_integral_on_good_Icc
    {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ)
    {a b y₀ : ℝ} (_hab : a < b) (hIcc : Icc a b ⊆ Icc 0 lam) (hG : Ioo a b ⊆ goodSet hlam h)
    (hy₀ : y₀ ∈ Icc a b) (hy₀H : invDefStrain hlam h y₀ = 0)
    (hy₀K : iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) y₀ = 0) :
    ∀ y ∈ Icc a b,
      (ε ^ 2 / 2) * iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) y ^ 2 =
        W_star (invDefStrain hlam h y) - W_star 0 -
          duBoisReymondConst W_star hlam h μ * invDefStrain hlam h y := by
  let H := invDefStrain hlam h
  let K₂ := iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam)
  let C₁ := duBoisReymondConst W_star hlam h μ
  let f : ℝ → ℝ := fun u ↦ W_star u - W_star 0 - C₁ * u
  let F : ℝ → ℝ := fun y ↦ (ε ^ 2 / 2) * K₂ y ^ 2 - f (H y)
  have hK₂_cont : ContinuousOn K₂ (Icc a b) :=
    (continuousOn_iteratedDerivWithin_two_of_isMeasureEquilibrium hε hWs hlam hm).mono hIcc
  have hH_cont : Continuous H := continuous_invDefStrain hlam h
  have hf_cont : Continuous f :=
    (hWs.continuous.sub continuous_const).sub (continuous_const.mul continuous_id)
  have hF_cont : ContinuousOn F (Icc a b) :=
    (continuousOn_const.mul (hK₂_cont.pow 2)).sub (hf_cont.comp hH_cont).continuousOn
  have hG_Ioo : Ioo a b ⊆ Ioo 0 lam := by
    rw [← interior_Icc (a := (0 : ℝ)) (b := lam)]
    exact isOpen_Ioo.subset_interior_iff.2 (Ioo_subset_Icc_self.trans hIcc)
  have hF_deriv : ∀ y ∈ Ioo a b, HasDerivAt F 0 y := fun y hy ↦ by
    have hdH := hasDerivAt_invDefStrain_of_isMeasure hε hWs hlam hm (hG_Ioo hy)
    have hdK := hasDerivAt_curv_on_good_Ioo hε hWs hlam hm hG hy
    have hdf : HasDerivAt f (invStress W_star (H y) - C₁) (H y) := by
      have h1 := ((hasDerivAt_W_star_invStress hWs (H y)).sub_const (W_star 0)).sub
        ((hasDerivAt_id (H y)).const_mul C₁)
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp only [mul_one])
    have hd1 : HasDerivAt (fun t ↦ (ε ^ 2 / 2) * K₂ t ^ 2)
        ((invStress W_star (H y) - C₁) * K₂ y) y := by
      have hpow := (hdK.pow 2).const_mul (ε ^ 2 / 2)
      refine hpow.congr_deriv ?_
      have hε2_ne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
      dsimp only [K₂, H, C₁]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [hε2_ne]
    exact ((hd1.sub (hdf.comp y hdH)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [K₂]; ring)
  have hFy₀ : F y₀ = 0 := by dsimp [F, f, H, K₂]; rw [hy₀H, hy₀K]; ring
  intro y hy
  have hFy_eq : F y = F y₀ := by
    rcases lt_trichotomy y y₀ with hlt | rfl | hgt
    · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hlt
        (hF_cont.mono (Icc_subset_Icc hy.1 hy₀.2))
        (fun t ht ↦ hF_deriv t ⟨hy.1.trans_lt ht.1, ht.2.trans_le hy₀.2⟩)
      have h0 := (div_eq_iff (sub_ne_zero.2 hlt.ne')).1 hsl.symm
      linarith
    · rfl
    · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hgt
        (hF_cont.mono (Icc_subset_Icc hy₀.1 hy.2))
        (fun t ht ↦ hF_deriv t ⟨hy₀.1.trans_lt ht.1, ht.2.trans_le hy.2⟩)
      have h0 := (div_eq_iff (sub_ne_zero.2 hgt.ne')).1 hsl.symm
      linarith
  dsimp only [F, f, H, K₂] at hFy_eq hFy₀
  linarith

private lemma exists_pos_max_root_on_good_Icc
    {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ)
    {a b : ℝ} (hab : a < b) (hIcc : Icc a b ⊆ Icc 0 lam) (hG : Ioo a b ⊆ goodSet hlam h)
    (haK : iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) a = 0)
    (hbK : iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) b = 0)
    (hfirst : ∀ y ∈ Icc a b,
      (ε ^ 2 / 2) * iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) y ^ 2 =
        W_star (invDefStrain hlam h y) - W_star 0 -
          duBoisReymondConst W_star hlam h μ * invDefStrain hlam h y) :
    ∃ u ∈ Icc a b, 0 < invDefStrain hlam h u ∧
      W_star (invDefStrain hlam h u) - W_star 0 -
        duBoisReymondConst W_star hlam h μ * invDefStrain hlam h u = 0 := by
  let H := invDefStrain hlam h
  let K₂ := iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam)
  obtain ⟨u, hu_mem, hu_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le)
    (continuous_invDefStrain hlam h).continuousOn
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hmid_pos : 0 < H ((a + b) / 2) :=
    ((mem_goodSet_iff_pos_of_mem_admissibleSet hlam
      ((isMeasureEquilibrium_def ε W_star hlam h μ).1 hm).1 _).1 (hG hmid)).2
  have hu_pos : 0 < H u := hmid_pos.trans_le (hu_max (Ioo_subset_Icc_self hmid))
  have huK : K₂ u = 0 := by
    rcases eq_or_lt_of_le hu_mem.1 with rfl | hua
    · exact haK
    · rcases eq_or_lt_of_le hu_mem.2 with rfl | hub
      · exact hbK
      · have hu_Ioo : u ∈ Ioo 0 lam :=
          ⟨lt_of_le_of_lt (hIcc (left_mem_Icc.2 hab.le)).1 hua,
            lt_of_lt_of_le hub (hIcc (right_mem_Icc.2 hab.le)).2⟩
        have hlmax : IsLocalMax H u := hu_max.isLocalMax (Icc_mem_nhds hua hub)
        have hd := hasDerivAt_invDefStrain_of_isMeasure hε hWs hlam hm hu_Ioo
        dsimp only [K₂]; rw [← hd.deriv]; exact hlmax.deriv_eq_zero
  have h0 := hfirst u hu_mem
  dsimp only [K₂] at huK
  rw [huK] at h0
  exact ⟨u, hu_mem, hu_pos, by linarith⟩

private lemma invStress_sub_duBoisReymondConst_ne_zero_of_root
    {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ)
    {r y₁ c : ℝ} (hry₁ : r < y₁) (hr_ge : 0 ≤ r) (hy₁_le : y₁ ≤ lam)
    (hG : Ioo r y₁ ⊆ goodSet hlam h)
    (hc_pos : 0 < c) (hrH : invDefStrain hlam h r = c)
    (hrK : iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) r = 0)
    (hy₁H : invDefStrain hlam h y₁ = 0) :
    invStress W_star c - duBoisReymondConst W_star hlam h μ ≠ 0 := by
  intro heq0
  have hC₁_eq : duBoisReymondConst W_star hlam h μ = invStress W_star c := by linarith
  let H := invDefStrain hlam h
  let K₂ := iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam)
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hG_Ioo : Ioo r y₁ ⊆ Ioo 0 lam := fun _ ht ↦ ⟨hr_ge.trans_lt ht.1, ht.2.trans_le hy₁_le⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := lam)).exists_bound_of_continuousOn
    (continuous_invDefStrain hlam h).continuousOn
  let M₀ : ℝ := max (max |M| |c|) 0
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := -M₀) (b := M₀)).exists_bound_of_continuousOn
    (continuous_invModulus hWs).continuousOn
  have hLip : ∀ t ∈ Ioo r y₁, |invStress W_star (H t) - invStress W_star c| ≤ |L| * |H t - c| := by
    intro t ht
    have htIcc : t ∈ Icc 0 lam := Ioo_subset_Icc_self (hG_Ioo ht)
    have hHt_mem : H t ∈ Icc (-M₀) M₀ := abs_le.1
      (((hM t htIcc).trans (le_abs_self M)).trans ((le_max_left _ _).trans (le_max_left _ _)))
    have hc_mem : c ∈ Icc (-M₀) M₀ :=
      abs_le.1 ((le_max_right |M| |c|).trans (le_max_left _ _))
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := invStress W_star) (f' := invModulus W_star) (s := Icc (-M₀) M₀) (C := |L|)
      (fun z _ ↦ (hasDerivAt_invStress_invModulus hWs z).hasDerivWithinAt)
      (fun z hz ↦ (Real.norm_eq_abs _ ▸ hL z hz).trans (le_abs_self L))
      (convex_Icc (-M₀) M₀) hc_mem hHt_mem
    simpa [Real.norm_eq_abs] using hmv
  let E : ℝ → ℝ := fun t ↦ (H t - c) ^ 2 + K₂ t ^ 2
  let C : ℝ := 1 + (ε ^ 2)⁻¹ * |L|
  have hE_cont : ContinuousOn E (Icc r y₁) := by
    have hH_c : ContinuousOn H (Icc r y₁) := (continuous_invDefStrain hlam h).continuousOn
    have hK_c : ContinuousOn K₂ (Icc r y₁) :=
      (continuousOn_iteratedDerivWithin_two_of_isMeasureEquilibrium hε hWs hlam hm).mono
        (Icc_subset_Icc hr_ge hy₁_le)
    exact ((hH_c.sub continuousOn_const).pow 2).add (hK_c.pow 2)
  have hd_E : ∀ t ∈ Ioo r y₁, HasDerivAt E
      (2 * (H t - c) * K₂ t +
        2 * K₂ t * ((ε ^ 2)⁻¹ * (invStress W_star (H t) - invStress W_star c))) t := by
    intro t ht
    have hdH := (hasDerivAt_invDefStrain_of_isMeasure hε hWs hlam hm (hG_Ioo ht)).sub_const c
    have hdK := hasDerivAt_curv_on_good_Ioo hε hWs hlam hm hG ht
    rw [hC₁_eq] at hdK
    exact ((hdH.pow 2).add (hdK.pow 2)).congr_deriv (by ring)
  have hE_bound : ∀ t ∈ Ioo r y₁, |deriv E t| ≤ C * E t := fun t ht ↦ by
    rw [(hd_E t ht).deriv]
    have h1 : |2 * (H t - c) * K₂ t| ≤ (H t - c) ^ 2 + K₂ t ^ 2 := by
      rw [abs_mul, abs_mul, Nat.abs_ofNat]
      nlinarith [sq_nonneg (|H t - c| - |K₂ t|), sq_abs (H t - c), sq_abs (K₂ t)]
    have h2 : |2 * K₂ t * ((ε ^ 2)⁻¹ * (invStress W_star (H t) - invStress W_star c))| ≤
        ((ε ^ 2)⁻¹ * |L|) * ((H t - c) ^ 2 + K₂ t ^ 2) := by
      rw [abs_mul, abs_mul, abs_mul, Nat.abs_ofNat, abs_of_pos (inv_pos.2 hε2_pos)]
      have hhk : 2 * |K₂ t| * |H t - c| ≤ (H t - c) ^ 2 + K₂ t ^ 2 := by
        nlinarith [sq_nonneg (|H t - c| - |K₂ t|), sq_abs (H t - c), sq_abs (K₂ t)]
      calc 2 * |K₂ t| * ((ε ^ 2)⁻¹ * |invStress W_star (H t) - invStress W_star c|)
          ≤ 2 * |K₂ t| * ((ε ^ 2)⁻¹ * (|L| * |H t - c|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hLip t ht) (inv_pos.2 hε2_pos).le) (by positivity)
        _ = ((ε ^ 2)⁻¹ * |L|) * (2 * |K₂ t| * |H t - c|) := by ring
        _ ≤ ((ε ^ 2)⁻¹ * |L|) * ((H t - c) ^ 2 + K₂ t ^ 2) :=
            mul_le_mul_of_nonneg_left hhk (by positivity)
    calc |2 * (H t - c) * K₂ t +
            2 * K₂ t * ((ε ^ 2)⁻¹ * (invStress W_star (H t) - invStress W_star c))|
        ≤ |2 * (H t - c) * K₂ t| +
            |2 * K₂ t * ((ε ^ 2)⁻¹ * (invStress W_star (H t) - invStress W_star c))| :=
          abs_add_le _ _
      _ ≤ ((H t - c) ^ 2 + K₂ t ^ 2) + ((ε ^ 2)⁻¹ * |L|) * ((H t - c) ^ 2 + K₂ t ^ 2) :=
          add_le_add h1 h2
      _ = C * E t := by dsimp [C, E]; ring
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-C * (t - r)) * E t
  have hφ_cont : ContinuousOn φ (Icc r y₁) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      |>.continuousOn).mul hE_cont
  have hd_exp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-C * (s - r)))
      (Real.exp (-C * (t - r)) * (-C)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -C * (s - r)) (-C) t := by
      simpa using ((hasDerivAt_id t).sub_const r).const_mul (-C)
    exact ((Real.hasDerivAt_exp _).comp t h1).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hφ_deriv : ∀ t ∈ interior (Icc r y₁), deriv φ t ≤ 0 := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hd_φ : HasDerivAt φ (Real.exp (-C * (t - r)) * (deriv E t - C * E t)) t := by
      have hd_Et : HasDerivAt E (deriv E t) t := (hd_E t ht).differentiableAt.hasDerivAt
      exact ((hd_exp t).mul hd_Et).congr_deriv (by ring)
    rw [hd_φ.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.2 (abs_le.1 (hE_bound t ht)).2)
  have hant := antitoneOn_of_deriv_nonpos (convex_Icc r y₁) hφ_cont
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact ((hd_exp t).mul (hd_E t ht)).differentiableAt.differentiableWithinAt)
    hφ_deriv (left_mem_Icc.2 hry₁.le) (right_mem_Icc.2 hry₁.le) hry₁.le
  have hEr0 : E r = 0 := by dsimp only [E, H, K₂]; rw [hrH, hrK]; ring
  have hφr0 : φ r = 0 := by simp [φ, hEr0]
  rw [hφr0] at hant
  have hnn : 0 ≤ φ y₁ := mul_nonneg (Real.exp_pos _).le (by dsimp [E]; positivity)
  have hφy₁0 : φ y₁ = 0 := le_antisymm hant hnn
  have hEy₁0 : E y₁ = 0 := (mul_eq_zero.1 hφy₁0).resolve_left (Real.exp_pos _).ne'
  have hH_eq_c : (H y₁ - c) ^ 2 = 0 := by
    dsimp [E] at hEy₁0
    nlinarith [sq_nonneg (H y₁ - c), sq_nonneg (K₂ y₁)]
  have hH_val : H y₁ = c := sub_eq_zero.1 (sq_eq_zero_iff.1 hH_eq_c)
  dsimp [H] at hH_val
  linarith [hy₁H, hH_val, hc_pos]

private lemma contDiff_two_quinticStep_sub_div {x₀ δ : ℝ} :
    ContDiff ℝ 2 fun y : ℝ ↦ quinticStep ((y - x₀) / δ) := by
  have h1 : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ quinticStep ((t - x₀) / δ))
      (quinticStepDeriv ((y - x₀) / δ) * δ⁻¹) y := fun y ↦ by
    have hin : HasDerivAt (fun t : ℝ ↦ (t - x₀) / δ) δ⁻¹ y := by
      simpa using ((hasDerivAt_id y).sub_const x₀).div_const δ
    exact (hasDerivAt_quinticStep ((y - x₀) / δ)).comp y hin
  have h2 : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ quinticStepDeriv ((t - x₀) / δ) * δ⁻¹)
      (quinticStepDeriv2 ((y - x₀) / δ) * δ⁻¹ * δ⁻¹) y := fun y ↦ by
    have hin : HasDerivAt (fun t : ℝ ↦ (t - x₀) / δ) δ⁻¹ y := by
      simpa using ((hasDerivAt_id y).sub_const x₀).div_const δ
    exact ((hasDerivAt_quinticStepDeriv ((y - x₀) / δ)).comp y hin).mul_const δ⁻¹
  have hd_cont : Continuous (fun t : ℝ ↦ quinticStepDeriv2 ((t - x₀) / δ) * δ⁻¹ * δ⁻¹) :=
    ((continuous_quinticStepDeriv2.comp
      ((continuous_id.sub continuous_const).div_const δ)).mul continuous_const).mul
      continuous_const
  have hc1 : ContDiff ℝ 1 (fun t : ℝ ↦ quinticStepDeriv ((t - x₀) / δ) * δ⁻¹) :=
    contDiff_one_iff_deriv.2 ⟨fun y ↦ (h2 y).differentiableAt,
      (funext fun y ↦ (h2 y).deriv) ▸ hd_cont⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun y ↦ (h1 y).differentiableAt, by simp,
    (funext fun y ↦ (h1 y).deriv) ▸ hc1⟩

private lemma exists_test_bump_at_zero (hlam : 0 < lam) {h : BarH2 lam}
    {y₁ y₂ s : ℝ} (hy₁ : 0 < y₁) (hy₁₂ : y₁ < y₂) (hy₂s : y₂ < s) (hs_le : s ≤ lam)
    (hgood : Ioo 0 y₁ ⊆ goodSet hlam h) (h0_not : (0 : ℝ) ∉ brokenSet hlam h) :
    ∃ ψ ∈ testSubmodule hlam,
      (∀ y ∈ brokenSet hlam h, invDefStrain hlam ψ y = 0) ∧
      invDefStrain hlam ψ 0 = 1 ∧
      invDefStrain hlam ψ y₁ = 0 ∧
      invDefStrain hlam ψ y₂ = 0 ∧
      invDefStrain hlam ψ s = 0 := by
  let q : ℝ → ℝ := fun y ↦ 1 - quinticStep (y / y₁)
  let g : ℝ → ℝ := fun y ↦ y * q y
  have hq_cd : ContDiff ℝ 2 q := contDiff_const.sub
    (by simpa only [sub_zero] using contDiff_two_quinticStep_sub_div (x₀ := 0) (δ := y₁))
  have hg_cd : ContDiff ℝ 2 g := contDiff_id.mul hq_cd
  have hd_q : ∀ y : ℝ, HasDerivAt q (-(quinticStepDeriv (y / y₁) * y₁⁻¹)) y := fun y ↦ by
    have hin : HasDerivAt (fun t : ℝ ↦ t / y₁) y₁⁻¹ y := by
      simpa using (hasDerivAt_id y).div_const y₁
    exact ((hasDerivAt_quinticStep (y / y₁)).comp y hin).const_sub 1
  have hd_g : ∀ y : ℝ,
      HasDerivAt g (q y + y * (-(quinticStepDeriv (y / y₁) * y₁⁻¹))) y := fun y ↦ by
    exact (((hasDerivAt_id y).mul (hd_q y)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp only [one_mul, id_eq])
  obtain ⟨ψ, hψ_val, hψ_strain, -⟩ := exists_barH2_of_contDiffOn_Icc hlam hg_cd.contDiffOn
  have hg0 : g 0 = 0 := by simp [g]
  have hglam : g lam = 0 := by
    have h1 : 1 ≤ lam / y₁ := (one_le_div hy₁).2 (hy₁₂.trans (hy₂s.trans_le hs_le)).le
    simp [g, q, quinticStep_eq_one_of_one_le h1]
  have hψ_mem : ψ ∈ testSubmodule hlam := by
    rw [mem_testSubmodule_iff, hψ_val 0 (left_mem_Icc.2 hlam.le),
      hψ_val lam (right_mem_Icc.2 hlam.le), hg0, hglam]
    exact ⟨rfl, rfl⟩
  have hzero_ge : ∀ y ∈ Icc y₁ lam, invDefStrain hlam ψ y = 0 := fun y hy ↦ by
    have hyIcc : y ∈ Icc 0 lam := ⟨hy₁.le.trans hy.1, hy.2⟩
    have hge1 : 1 ≤ y / y₁ := (one_le_div hy₁).2 hy.1
    rw [hψ_strain y hyIcc, (hd_g y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlam y hyIcc)]
    simp [q, quinticStep_eq_one_of_one_le hge1, quinticStepDeriv_eq_zero_of_one_le hge1]
  refine ⟨ψ, hψ_mem, fun y hyB ↦ ?_, ?_,
    hzero_ge y₁ ⟨le_rfl, (hy₁₂.trans (hy₂s.trans_le hs_le)).le⟩,
    hzero_ge y₂ ⟨hy₁₂.le, (hy₂s.trans_le hs_le).le⟩,
    hzero_ge s ⟨(hy₁₂.trans hy₂s).le, hs_le⟩⟩
  · have hyIcc := (mem_brokenSet_iff hlam h y).1 hyB |>.1
    have hy_not_Ioo : y ∉ Ioo 0 y₁ := fun hyIoo ↦
      disjoint_right.mp (disjoint_brokenSet_goodSet hlam h) (hgood hyIoo) hyB
    have hy_ge : y₁ ≤ y := by
      rcases eq_or_lt_of_le hyIcc.1 with rfl | hy_gt
      · exact absurd hyB h0_not
      · exact le_of_not_gt fun hlt ↦ hy_not_Ioo ⟨hy_gt, hlt⟩
    exact hzero_ge y ⟨hy_ge, hyIcc.2⟩
  · have h0Icc : (0 : ℝ) ∈ Icc 0 lam := left_mem_Icc.2 hlam.le
    rw [hψ_strain 0 h0Icc, (hd_g 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlam 0 h0Icc)]
    simp [q, quinticStep_eq_zero_of_le_zero le_rfl]

private lemma exists_test_bump_interior (hlam : 0 < lam) {h : BarH2 lam}
    {a_L r y₁ y₂ s : ℝ} (ha_ge : 0 ≤ a_L) (har : a_L < r) (hry₁ : r < y₁)
    (hy₁₂ : y₁ < y₂) (hy₂s : y₂ < s) (hs_le : s ≤ lam)
    (hgood : Ioo a_L y₁ ⊆ goodSet hlam h) :
    ∃ ψ ∈ testSubmodule hlam,
      (∀ y ∈ brokenSet hlam h, invDefStrain hlam ψ y = 0) ∧
      invDefStrain hlam ψ r = 1 ∧
      invDefStrain hlam ψ y₁ = 0 ∧
      invDefStrain hlam ψ y₂ = 0 ∧
      invDefStrain hlam ψ s = 0 := by
  let δ : ℝ := min (r - a_L) (y₁ - r) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.2 har) (sub_pos.2 hry₁))
  have hδ_left : a_L < r - δ := by
    have : δ ≤ (r - a_L) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hδ_right : r + δ < y₁ := by
    have : δ ≤ (y₁ - r) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  let q₁ : ℝ → ℝ := fun y ↦ quinticStep ((y - (r - δ)) / δ)
  let q₂ : ℝ → ℝ := fun y ↦ 1 - quinticStep ((y - r) / δ)
  let g : ℝ → ℝ := fun y ↦ (y - r) * (q₁ y * q₂ y)
  have hq₁_cd : ContDiff ℝ 2 q₁ := contDiff_two_quinticStep_sub_div
  have hq₂_cd : ContDiff ℝ 2 q₂ := contDiff_const.sub contDiff_two_quinticStep_sub_div
  have hg_cd : ContDiff ℝ 2 g := (contDiff_id.sub contDiff_const).mul (hq₁_cd.mul hq₂_cd)
  have hd_q₁ : ∀ y : ℝ, HasDerivAt q₁ (quinticStepDeriv ((y - (r - δ)) / δ) * δ⁻¹) y :=
    fun y ↦ by
      have hin : HasDerivAt (fun t : ℝ ↦ (t - (r - δ)) / δ) δ⁻¹ y := by
        simpa using ((hasDerivAt_id y).sub_const (r - δ)).div_const δ
      exact (hasDerivAt_quinticStep ((y - (r - δ)) / δ)).comp y hin
  have hd_q₂ : ∀ y : ℝ, HasDerivAt q₂ (-(quinticStepDeriv ((y - r) / δ) * δ⁻¹)) y :=
    fun y ↦ by
      have hin : HasDerivAt (fun t : ℝ ↦ (t - r) / δ) δ⁻¹ y := by
        simpa using ((hasDerivAt_id y).sub_const r).div_const δ
      exact ((hasDerivAt_quinticStep ((y - r) / δ)).comp y hin).const_sub 1
  have hd_g : ∀ y : ℝ, HasDerivAt g (1 * (q₁ y * q₂ y) + (y - r) *
      (quinticStepDeriv ((y - (r - δ)) / δ) * δ⁻¹ * q₂ y +
        q₁ y * (-(quinticStepDeriv ((y - r) / δ) * δ⁻¹)))) y := fun y ↦ by
    have hid : HasDerivAt (fun t : ℝ ↦ t - r) 1 y := by
      simpa using (hasDerivAt_id y).sub_const r
    exact hid.mul ((hd_q₁ y).mul (hd_q₂ y))
  obtain ⟨ψ, hψ_val, hψ_strain, -⟩ := exists_barH2_of_contDiffOn_Icc hlam hg_cd.contDiffOn
  have hy₁_lt_lam : y₁ < lam := hy₁₂.trans (hy₂s.trans_le hs_le)
  have hg_out : ∀ y : ℝ, y ≤ r - δ ∨ r + δ ≤ y → g y = 0 ∧ deriv g y = 0 := fun y hy ↦ by
    rcases hy with hle | hge
    · have hs0 : (y - (r - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      have hq10 : q₁ y = 0 := quinticStep_eq_zero_of_le_zero hs0
      have hdq10 : quinticStepDeriv ((y - (r - δ)) / δ) = 0 :=
        quinticStepDeriv_eq_zero_of_le_zero hs0
      refine ⟨by simp [g, hq10], ?_⟩
      rw [(hd_g y).deriv]
      simp [hq10, hdq10]
    · have hs1 : 1 ≤ (y - r) / δ := (one_le_div hδ).2 (by linarith)
      have hq20 : q₂ y = 0 := by simp [q₂, quinticStep_eq_one_of_one_le hs1]
      have hdq20 : quinticStepDeriv ((y - r) / δ) = 0 :=
        quinticStepDeriv_eq_zero_of_one_le hs1
      refine ⟨by simp [g, hq20], ?_⟩
      rw [(hd_g y).deriv]
      simp [hq20, hdq20]
  have h0_out : (0 : ℝ) ≤ r - δ := by linarith
  have hlam_out : r + δ ≤ lam := by linarith
  have hψ_mem : ψ ∈ testSubmodule hlam := by
    rw [mem_testSubmodule_iff, hψ_val 0 (left_mem_Icc.2 hlam.le),
      hψ_val lam (right_mem_Icc.2 hlam.le),
      (hg_out 0 (Or.inl h0_out)).1, (hg_out lam (Or.inr hlam_out)).1]
    exact ⟨rfl, rfl⟩
  have hstrain_out : ∀ y ∈ Icc 0 lam, y ≤ r - δ ∨ r + δ ≤ y → invDefStrain hlam ψ y = 0 :=
    fun y hyIcc hy_out ↦ by
      rw [hψ_strain y hyIcc,
        ((hd_g y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlam y hyIcc)),
        ← (hd_g y).deriv, (hg_out y hy_out).2]
  have hrIcc : r ∈ Icc 0 lam := ⟨ha_ge.trans har.le, (hry₁.trans hy₁_lt_lam).le⟩
  refine ⟨ψ, hψ_mem, fun y hyB ↦ ?_, ?_,
    hstrain_out y₁ ⟨(ha_ge.trans (har.trans hry₁).le), hy₁_lt_lam.le⟩ (Or.inr hδ_right.le),
    hstrain_out y₂ ⟨(ha_ge.trans (har.trans (hry₁.trans hy₁₂)).le),
      (hy₂s.trans_le hs_le).le⟩ (Or.inr (hδ_right.trans hy₁₂).le),
    hstrain_out s ⟨(ha_ge.trans (har.trans (hry₁.trans (hy₁₂.trans hy₂s))).le), hs_le⟩
      (Or.inr (hδ_right.trans (hy₁₂.trans hy₂s)).le)⟩
  · have hyIcc := (mem_brokenSet_iff hlam h y).1 hyB |>.1
    have hy_not_Ioo : y ∉ Ioo (r - δ) (r + δ) := fun hyIoo ↦
      disjoint_right.mp (disjoint_brokenSet_goodSet hlam h)
        (hgood ⟨hδ_left.trans hyIoo.1, hyIoo.2.trans hδ_right⟩) hyB
    have hy_out : y ≤ r - δ ∨ r + δ ≤ y := by
      by_contra hno; push Not at hno; exact hy_not_Ioo hno
    exact hstrain_out y hyIcc hy_out
  · rw [hψ_strain r hrIcc, (hd_g r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlam r hrIcc)]
    have hq1r : q₁ r = 1 := by
      dsimp [q₁]
      rw [show (r - (r - δ)) / δ = 1 by field_simp [hδ.ne']; ring]
      exact quinticStep_eq_one_of_one_le le_rfl
    have hq2r : q₂ r = 1 := by
      dsimp [q₂]
      rw [sub_self, zero_div, quinticStep_eq_zero_of_le_zero le_rfl, sub_zero]
    simp [hq1r, hq2r]

/-- **Proposition 4.1 (`\label{c1p1}`, Criterion 1 instability variation for internal cracks)**:
for any broken equilibrium `h` with nondegenerate cracks having an internal crack
`Icc y₁ y₂ ⊆ brokenSet hlam h` (`y₁ < y₂`, `y₁, y₂ ∈ crackFaces hlam h`), there exists
`η ∈ admissibleVariationsOne hlam h` with `η' = 0` on `brokenSet hlam h` and
`secondVariation ε W_star hlam h η < 0`. -/
theorem exists_neg_secondVariation_admissibleOne_of_internal_crack
    {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    {lam : ℝ} (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) (hnd : HasNondegenerateCracks hlam h)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ crackFaces hlam h) (hy₂ : y₂ ∈ crackFaces hlam h)
    (hy₁₂ : y₁ < y₂) (hcrack : Icc y₁ y₂ ⊆ brokenSet hlam h) :
    ∃ η ∈ admissibleVariationsOne hlam h,
      (∀ y ∈ brokenSet hlam h, invDefStrain hlam η y = 0) ∧
      secondVariation ε W_star hlam h η < 0 := by
  -- Step 1: Equilibrium measure `μ` and `C₁ < S*(0)`.
  obtain ⟨μ, hm⟩ := (isEquilibrium_iff_exists_measureEquilibrium ε hWs hlam h).1 heq
  let C₁ : ℝ := duBoisReymondConst W_star hlam h μ
  have hC₁_lt : C₁ < invStress W_star 0 :=
    duBoisReymondConst_lt_invStress_zero hε hWs hlam hm hnd ⟨y₁, hy₁⟩
  let H : ℝ → ℝ := invDefStrain hlam h
  let K₂ : ℝ → ℝ := iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam)
  have hy₁_Ioo : y₁ ∈ Ioo 0 lam := crackFaces_subset_Ioo hlam hnd hy₁
  have hy₂_Ioo : y₂ ∈ Ioo 0 lam := crackFaces_subset_Ioo hlam hnd hy₂
  have hy₁H : H y₁ = 0 := ((mem_crackFaces_iff hlam h y₁).1 hy₁).2.1
  have hy₂H : H y₂ = 0 := ((mem_crackFaces_iff hlam h y₂).1 hy₂).2.1
  have hy₁K : K₂ y₁ = 0 := iteratedDerivWithin_two_eq_zero_of_mem_brokenSet hε hWs hlam heq
    (crackFaces_subset_brokenSet hlam h hy₁)
  have hy₂K : K₂ y₂ = 0 := iteratedDerivWithin_two_eq_zero_of_mem_brokenSet hε hWs hlam heq
    (crackFaces_subset_brokenSet hlam h hy₂)
  -- Step 2: Maximal good components `(a_L, y₁)` and `(y₂, b_R)`.
  obtain ⟨α₁, hα₁, hα₁_sub, hor₁⟩ := (hasNondegenerateCracks_def hlam h).1 hnd y₁ hy₁
  have hGL : Ioo (y₁ - α₁) y₁ ⊆ goodSet hlam h := hor₁.elim (fun h ↦ h.2) fun ⟨_, hGR⟩ ↦ by
    let m := (y₁ + min (y₁ + α₁) y₂) / 2
    have hmin_gt : y₁ < min (y₁ + α₁) y₂ := lt_min (by linarith) hy₁₂
    have h1 : min (y₁ + α₁) y₂ ≤ y₁ + α₁ := min_le_left _ _
    have h2 : min (y₁ + α₁) y₂ ≤ y₂ := min_le_right _ _
    have hm_R : m ∈ Ioo y₁ (y₁ + α₁) := by dsimp [m]; exact ⟨by linarith, by linarith⟩
    have hm_c : m ∈ Icc y₁ y₂ := by dsimp [m]; exact ⟨by linarith, by linarith⟩
    exact False.elim
      (disjoint_right.mp (disjoint_brokenSet_goodSet hlam h) (hGR hm_R) (hcrack hm_c))
  obtain ⟨α₂, hα₂, hα₂_sub, hor₂⟩ := (hasNondegenerateCracks_def hlam h).1 hnd y₂ hy₂
  have hGR : Ioo y₂ (y₂ + α₂) ⊆ goodSet hlam h := hor₂.elim (fun ⟨_, hGL⟩ ↦ by
    let m := (max (y₂ - α₂) y₁ + y₂) / 2
    have hmax_lt : max (y₂ - α₂) y₁ < y₂ := max_lt (by linarith) hy₁₂
    have h1 : y₂ - α₂ ≤ max (y₂ - α₂) y₁ := le_max_left _ _
    have h2 : y₁ ≤ max (y₂ - α₂) y₁ := le_max_right _ _
    have hm_L : m ∈ Ioo (y₂ - α₂) y₂ := by dsimp [m]; exact ⟨by linarith, by linarith⟩
    have hm_c : m ∈ Icc y₁ y₂ := by dsimp [m]; exact ⟨by linarith, by linarith⟩
    exact False.elim
      (disjoint_right.mp (disjoint_brokenSet_goodSet hlam h) (hGL hm_L) (hcrack hm_c)))
    fun h ↦ h.2
  have hzL_mem : y₁ - α₁ / 2 ∈ Ioo (y₁ - α₁) y₁ := ⟨by linarith, by linarith⟩
  have hL_Icc_lo : 0 ≤ y₁ - 3 * α₁ / 4 :=
    (hα₁_sub (⟨by linarith, by linarith⟩ : y₁ - 3 * α₁ / 4 ∈ Ioo (y₁ - α₁) (y₁ + α₁))).1
  have hzL_Ioo : y₁ - α₁ / 2 ∈ Ioo 0 lam \ brokenSet hlam h :=
    ⟨⟨by linarith, by linarith [hy₁_Ioo.2]⟩,
      disjoint_right.mp (disjoint_brokenSet_goodSet hlam h) (hGL hzL_mem)⟩
  obtain ⟨a_L, b_L, ha_L_lt, hzL_lt_bL, hL_sub, ha_L_end, -, hL_max⟩ :=
    open_good_component hlam h hzL_Ioo
  have hb_L_eq : b_L = y₁ := by
    refine le_antisymm ?_ ?_
    · by_contra hgt; push Not at hgt
      exact (hL_sub ⟨ha_L_lt.trans (by linarith : y₁ - α₁ / 2 < y₁), hgt⟩).2
        (crackFaces_subset_brokenSet hlam h hy₁)
    · have hsub' : Ioo (y₁ - α₁) y₁ ⊆ Ioo 0 lam \ brokenSet hlam h := fun z hz ↦ by
        have hm0 : (y₁ - α₁ + z) / 2 ∈ Ioo (y₁ - α₁) (y₁ + α₁) :=
          ⟨by linarith [hz.1], by linarith [hz.2]⟩
        exact ⟨⟨(hα₁_sub hm0).1.trans_lt (by linarith [hz.1]), hz.2.trans hy₁_Ioo.2⟩,
          disjoint_right.mp (disjoint_brokenSet_goodSet hlam h) (hGL hz)⟩
      have hnotd : ¬ Disjoint (Ioo a_L b_L) (Ioo (y₁ - α₁) y₁) :=
        Set.not_disjoint_iff.2 ⟨y₁ - α₁ / 2, ⟨ha_L_lt, hzL_lt_bL⟩, hzL_mem⟩
      have hinc := hL_max (y₁ - α₁) y₁ hsub' hnotd
      by_contra hlt; push Not at hlt
      let m := (max (y₁ - α₁) b_L + y₁) / 2
      have hm_lt : max (y₁ - α₁) b_L < y₁ := max_lt (by linarith) hlt
      have hmax_l : y₁ - α₁ ≤ max (y₁ - α₁) b_L := le_max_left _ _
      have hmax_r : b_L ≤ max (y₁ - α₁) b_L := le_max_right _ _
      have hm_mem : m ∈ Ioo (y₁ - α₁) y₁ := by dsimp [m]; exact ⟨by linarith, by linarith⟩
      have hm_in := (hinc hm_mem).2
      dsimp [m] at hm_in
      linarith
  subst b_L
  have haL_lt_y₁ : a_L < y₁ := ha_L_lt.trans (by linarith)
  have haL_ge : 0 ≤ a_L := ha_L_end.elim (fun h0 ↦ h0.symm.le) fun hB ↦
    ((mem_brokenSet_iff hlam h a_L).1 hB).1.1
  have hL_good : Ioo a_L y₁ ⊆ goodSet hlam h := fun z hz ↦
    (mem_goodSet_iff hlam h z).2 ⟨Ioo_subset_Icc_self (hL_sub hz).1,
      fun h0 ↦ (hL_sub hz).2 ((mem_brokenSet_iff hlam h z).2
        ⟨Ioo_subset_Icc_self (hL_sub hz).1, h0⟩)⟩
  have haL_K : K₂ a_L = 0 := ha_L_end.elim
    (fun h0 ↦ by
      dsimp only [K₂]; rw [h0]; exact iteratedDeriv_two_zero_of_isEquilibrium hε hWs hlam heq)
    (fun hB ↦ iteratedDerivWithin_two_eq_zero_of_mem_brokenSet hε hWs hlam heq hB)
  have hzR_mem : y₂ + α₂ / 2 ∈ Ioo y₂ (y₂ + α₂) := ⟨by linarith, by linarith⟩
  have hR_Icc_hi : y₂ + 3 * α₂ / 4 ≤ lam :=
    (hα₂_sub (⟨by linarith, by linarith⟩ : y₂ + 3 * α₂ / 4 ∈ Ioo (y₂ - α₂) (y₂ + α₂))).2
  have hzR_Ioo : y₂ + α₂ / 2 ∈ Ioo 0 lam \ brokenSet hlam h :=
    ⟨⟨by linarith [hy₂_Ioo.1], by linarith⟩,
      disjoint_right.mp (disjoint_brokenSet_goodSet hlam h) (hGR hzR_mem)⟩
  obtain ⟨a_R, b_R, haR_lt_zR, hzR_lt_bR, hR_sub, -, hb_R_end, hR_max⟩ :=
    open_good_component hlam h hzR_Ioo
  have ha_R_eq : a_R = y₂ := by
    refine le_antisymm ?_ ?_
    · have hsub' : Ioo y₂ (y₂ + α₂) ⊆ Ioo 0 lam \ brokenSet hlam h := fun z hz ↦ by
        have hm1 : (z + (y₂ + α₂)) / 2 ∈ Ioo (y₂ - α₂) (y₂ + α₂) :=
          ⟨by linarith [hz.1], by linarith [hz.2]⟩
        exact ⟨⟨hy₂_Ioo.1.trans hz.1, lt_of_lt_of_le (by linarith [hz.2]) (hα₂_sub hm1).2⟩,
          disjoint_right.mp (disjoint_brokenSet_goodSet hlam h) (hGR hz)⟩
      have hnotd : ¬ Disjoint (Ioo a_R b_R) (Ioo y₂ (y₂ + α₂)) :=
        Set.not_disjoint_iff.2 ⟨y₂ + α₂ / 2, ⟨haR_lt_zR, hzR_lt_bR⟩, hzR_mem⟩
      have hinc := hR_max y₂ (y₂ + α₂) hsub' hnotd
      by_contra hlt; push Not at hlt
      let m := (y₂ + min (y₂ + α₂) a_R) / 2
      have hy₂_lt : y₂ < min (y₂ + α₂) a_R := lt_min (by linarith) hlt
      have hmin_l : min (y₂ + α₂) a_R ≤ y₂ + α₂ := min_le_left _ _
      have hmin_r : min (y₂ + α₂) a_R ≤ a_R := min_le_right _ _
      have hm_mem : m ∈ Ioo y₂ (y₂ + α₂) := by dsimp [m]; exact ⟨by linarith, by linarith⟩
      have hm_in := (hinc hm_mem).1; dsimp [m] at hm_in; linarith
    · by_contra hlt; push Not at hlt
      exact (hR_sub ⟨hlt, (by linarith : y₂ < y₂ + α₂ / 2).trans hzR_lt_bR⟩).2
        (crackFaces_subset_brokenSet hlam h hy₂)
  subst a_R
  have hy₂_lt_bR : y₂ < b_R := (by linarith : y₂ < y₂ + α₂ / 2).trans hzR_lt_bR
  have hbR_le : b_R ≤ lam := hb_R_end.elim (fun hl ↦ hl.le) fun hB ↦
    ((mem_brokenSet_iff hlam h b_R).1 hB).1.2
  have hR_good : Ioo y₂ b_R ⊆ goodSet hlam h := fun z hz ↦
    (mem_goodSet_iff hlam h z).2 ⟨Ioo_subset_Icc_self (hR_sub hz).1,
      fun h0 ↦ (hR_sub hz).2 ((mem_brokenSet_iff hlam h z).2
        ⟨Ioo_subset_Icc_self (hR_sub hz).1, h0⟩)⟩
  have hbR_K : K₂ b_R = 0 := hb_R_end.elim
    (fun hl ↦ by
      dsimp only [K₂]; rw [hl]; exact iteratedDeriv_two_lam_of_isEquilibrium hε hWs hlam heq)
    (fun hB ↦ iteratedDerivWithin_two_eq_zero_of_mem_brokenSet hε hWs hlam heq hB)
  -- Step 3: First integral on `[a_L, y₁]` and `[y₂, b_R]`.
  have hL_Icc : Icc a_L y₁ ⊆ Icc 0 lam := Icc_subset_Icc haL_ge hy₁_Ioo.2.le
  have hR_Icc : Icc y₂ b_R ⊆ Icc 0 lam := Icc_subset_Icc hy₂_Ioo.1.le hbR_le
  have hfirst_L := first_integral_on_good_Icc hε hWs hlam hm haL_lt_y₁ hL_Icc hL_good
    (right_mem_Icc.2 haL_lt_y₁.le) hy₁H hy₁K
  have hfirst_R := first_integral_on_good_Icc hε hWs hlam hm hy₂_lt_bR hR_Icc hR_good
    (left_mem_Icc.2 hy₂_lt_bR.le) hy₂H hy₂K
  -- Step 4: Minimal positive root `c`, attained at `r ∈ Ico a_L y₁` and `s ∈ Ioc y₂ b_R`,
  -- with `f'(c) < 0`.
  let f : ℝ → ℝ := fun u ↦ W_star u - W_star 0 - C₁ * u
  have hf_cont : Continuous f :=
    (hWs.continuous.sub continuous_const).sub (continuous_const.mul continuous_id)
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (invStress W_star u - C₁) u := fun u ↦ by
    have h1 := ((hasDerivAt_W_star_invStress hWs u).sub_const (W_star 0)).sub
      ((hasDerivAt_id u).const_mul C₁)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [mul_one])
  have hf_pos_near : ∃ δ₁ > 0, ∀ u ∈ Ioc 0 δ₁, 0 < f u := by
    have hsl := (hasDerivAt_iff_tendsto_slope.1 (hf_deriv 0)).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ hx ↦ Set.mem_compl_singleton_iff.2 (ne_of_gt hx))
    have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < slope f 0 u :=
      hsl.eventually (lt_mem_nhds (sub_pos.2 hC₁_lt))
    obtain ⟨δ₀, hδ₀, hδ₀_pos⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨δ₀ / 2, half_pos hδ₀, fun u ⟨hu0, hu_le⟩ ↦ ?_⟩
    have hmem : u ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu0]; linarith
    have hsl_pos : 0 < slope f 0 u := hδ₀_pos ⟨hmem, hu0⟩
    rw [slope_def_field, sub_zero] at hsl_pos
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, sub_zero] at hsl_pos
    exact (div_pos_iff_of_pos_right hu0).1 hsl_pos
  obtain ⟨δ₁, hδ₁, hf_pos_Ioc⟩ := hf_pos_near
  obtain ⟨u_L, huL_mem, huL_pos, huL_root⟩ := exists_pos_max_root_on_good_Icc hε hWs hlam hm
    haL_lt_y₁ hL_Icc hL_good haL_K hy₁K hfirst_L
  obtain ⟨u_R, huR_mem, huR_pos, huR_root⟩ := exists_pos_max_root_on_good_Icc hε hWs hlam hm
    hy₂_lt_bR hR_Icc hR_good hy₂K hbR_K hfirst_R
  let Z : Set ℝ := {u : ℝ | δ₁ ≤ u ∧ f u = 0}
  have hZ_closed : IsClosed Z := isClosed_Ici.inter (isClosed_eq hf_cont continuous_const)
  have huL_ge : δ₁ ≤ H u_L := by
    by_contra hlt; push Not at hlt
    linarith [hf_pos_Ioc (H u_L) ⟨huL_pos, hlt.le⟩, huL_root]
  have huR_ge : δ₁ ≤ H u_R := by
    by_contra hlt; push Not at hlt
    linarith [hf_pos_Ioc (H u_R) ⟨huR_pos, hlt.le⟩, huR_root]
  have huL_Z : H u_L ∈ Z := ⟨huL_ge, huL_root⟩
  have huR_Z : H u_R ∈ Z := ⟨huR_ge, huR_root⟩
  have hZ_bdd : BddBelow Z := ⟨δ₁, fun _ hz ↦ hz.1⟩
  let c : ℝ := sInf Z
  have hc_Z : c ∈ Z := hZ_closed.csInf_mem ⟨H u_L, huL_Z⟩ hZ_bdd
  have hc_pos : 0 < c := hδ₁.trans_le hc_Z.1
  have hc_root : f c = 0 := hc_Z.2
  have hc_le_L : c ≤ H u_L := csInf_le hZ_bdd huL_Z
  have hc_le_R : c ≤ H u_R := csInf_le hZ_bdd huR_Z
  have hf_pos_Ioo : ∀ u ∈ Ioo 0 c, 0 < f u := fun u hu ↦ by
    rcases le_or_gt u δ₁ with hle | hgt
    · exact hf_pos_Ioc u ⟨hu.1, hle⟩
    · by_contra hle0; push Not at hle0
      have h0_mem : (0 : ℝ) ∈ f '' Icc δ₁ u := intermediate_value_Icc' hgt.le hf_cont.continuousOn
        ⟨hle0, (hf_pos_Ioc δ₁ ⟨hδ₁, le_rfl⟩).le⟩
      obtain ⟨w, hw_mem, hw_eq⟩ := h0_mem
      have hwZ : w ∈ Z := ⟨hw_mem.1, hw_eq⟩
      linarith [csInf_le hZ_bdd hwZ, hw_mem.2, hu.2]
  have hfc_le : invStress W_star c - C₁ ≤ 0 := by
    have hsl := (hasDerivAt_iff_tendsto_slope.1 (hf_deriv c)).mono_left
      (nhdsWithin_mono c (s := Iio c) fun _ hx ↦ Set.mem_compl_singleton_iff.2 (ne_of_lt hx))
    have hev : ∀ᶠ u in 𝓝[<] c, slope f c u ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT hc_pos] with u hu
      rw [slope_def_field, hc_root, sub_zero]
      exact (div_nonpos_of_nonneg_of_nonpos (hf_pos_Ioo u hu).le (sub_neg.2 hu.2).le)
    exact le_of_tendsto hsl hev
  have huL_lt_y₁ : u_L < y₁ := by
    by_contra hle; push Not at hle
    have : u_L = y₁ := le_antisymm huL_mem.2 hle
    subst this; linarith [hy₁H, huL_pos]
  obtain ⟨r, hr_Icc_sub, hrH⟩ := intermediate_value_Icc' huL_lt_y₁.le
    (continuous_invDefStrain hlam h).continuousOn
    ⟨by rw [show invDefStrain hlam h y₁ = 0 from hy₁H]; exact hc_pos.le, hc_le_L⟩
  have hr_lt_y₁ : r < y₁ := by
    by_contra hle; push Not at hle
    have : r = y₁ := le_antisymm hr_Icc_sub.2 hle
    subst this; linarith [hy₁H, hrH, hc_pos]
  have hr_ge_aL : a_L ≤ r := huL_mem.1.trans hr_Icc_sub.1
  have hr_Icc : r ∈ Icc a_L y₁ := ⟨hr_ge_aL, hr_lt_y₁.le⟩
  have hrK : K₂ r = 0 := by
    have h0 := hfirst_L r hr_Icc; rw [hrH] at h0
    have hfc0 : f c = 0 := hc_root; dsimp [f] at hfc0; rw [hfc0] at h0
    exact sq_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left (by positivity))
  have hy₂_lt_uR : y₂ < u_R := by
    by_contra hle; push Not at hle
    have : u_R = y₂ := le_antisymm hle huR_mem.1
    subst this; linarith [hy₂H, huR_pos]
  obtain ⟨s, hs_Icc_sub, hsH⟩ := intermediate_value_Icc hy₂_lt_uR.le
    (continuous_invDefStrain hlam h).continuousOn
    ⟨by rw [show invDefStrain hlam h y₂ = 0 from hy₂H]; exact hc_pos.le, hc_le_R⟩
  have hy₂_lt_s : y₂ < s := by
    by_contra hle; push Not at hle
    have : s = y₂ := le_antisymm hle hs_Icc_sub.1
    subst this; linarith [hy₂H, hsH, hc_pos]
  have hs_le_bR : s ≤ b_R := hs_Icc_sub.2.trans huR_mem.2
  have hs_Icc : s ∈ Icc y₂ b_R := ⟨hy₂_lt_s.le, hs_le_bR⟩
  have hsK : K₂ s = 0 := by
    have h0 := hfirst_R s hs_Icc; rw [hsH] at h0
    have hfc0 : f c = 0 := hc_root; dsimp [f] at hfc0; rw [hfc0] at h0
    exact sq_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left (by positivity))
  have hr_good : Ioo r y₁ ⊆ goodSet hlam h := fun z hz ↦ hL_good ⟨hr_ge_aL.trans_lt hz.1, hz.2⟩
  have hr_ge0 : 0 ≤ r := haL_ge.trans hr_ge_aL
  have hs_le_lam : s ≤ lam := hs_le_bR.trans hbR_le
  have hfc_ne : invStress W_star c - C₁ ≠ 0 :=
    invStress_sub_duBoisReymondConst_ne_zero_of_root hε hWs hlam hm hr_lt_y₁ hr_ge0
      hy₁_Ioo.2.le hr_good hc_pos hrH hrK hy₁H
  have hfc_lt : invStress W_star c - C₁ < 0 := lt_of_le_of_ne hfc_le hfc_ne
  -- Step 5: Construct `φ ∈ testSubmodule hlam` by gluing across `(r, y₁)`, `(y₁, y₂)`, `(y₂, s)`.
  let a : Fin 3 → ℝ := ![r, y₁, y₂]
  let b : Fin 3 → ℝ := ![y₁, y₂, s]
  have hab : ∀ i, a i < b i := fun i ↦ by fin_cases i <;> assumption
  have hsub : ∀ i, Ioo (a i) (b i) ⊆ Ioo 0 lam := fun i z hz ↦ by
    fin_cases i
    · exact ⟨hr_ge0.trans_lt hz.1, hz.2.trans hy₁_Ioo.2⟩
    · exact ⟨hy₁_Ioo.1.trans hz.1, hz.2.trans hy₂_Ioo.2⟩
    · exact ⟨hy₂_Ioo.1.trans hz.1, hz.2.trans_le hs_le_lam⟩
  have hdisj : Pairwise fun i j ↦ Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, Fin.reduceFinMk, not_true_eq_false] at hij <;>
      dsimp [a, b] <;> refine Set.disjoint_left.2 fun z hz1 hz2 ↦ by linarith [hz1.1, hz1.2,
        hz2.1, hz2.2]
  let v''_good : ℝ → ℝ := fun y ↦ (ε ^ 2)⁻¹ * (invStress W_star (H y) - C₁)
  let v : Fin 3 → ℝ → ℝ := ![fun y ↦ H y - c, fun _ ↦ -c, fun y ↦ H y - c]
  let v' : Fin 3 → ℝ → ℝ := ![K₂, fun _ ↦ 0, K₂]
  let v'' : Fin 3 → ℝ → ℝ := ![v''_good, fun _ ↦ 0, v''_good]
  have hH_cont : Continuous H := continuous_invDefStrain hlam h
  have hK₂_cont : ContinuousOn K₂ (Icc 0 lam) :=
    continuousOn_iteratedDerivWithin_two_of_isMeasureEquilibrium hε hWs hlam hm
  have hv''_cont : Continuous v''_good :=
    continuous_const.mul (((continuous_invStress hWs).comp hH_cont).sub continuous_const)
  have hv_cont : ∀ i, ContinuousOn (v i) (Icc (a i) (b i)) := fun i ↦ by
    fin_cases i <;> [exact (hH_cont.sub continuous_const).continuousOn; exact continuousOn_const;
      exact (hH_cont.sub continuous_const).continuousOn]
  have hv'_cont : ∀ i, ContinuousOn (v' i) (Icc (a i) (b i)) := fun i ↦ by
    fin_cases i
    · exact hK₂_cont.mono (Icc_subset_Icc hr_ge0 hy₁_Ioo.2.le)
    · exact continuousOn_const
    · exact hK₂_cont.mono (Icc_subset_Icc hy₂_Ioo.1.le hs_le_lam)
  have hv_deriv : ∀ i, ∀ y ∈ Ioo (a i) (b i), HasDerivAt (v i) (v' i y) y := fun i y hy ↦ by
    fin_cases i
    · exact (hasDerivAt_invDefStrain_of_isMeasure hε hWs hlam hm (hsub 0 hy)).sub_const c
    · exact hasDerivAt_const y (-c)
    · exact (hasDerivAt_invDefStrain_of_isMeasure hε hWs hlam hm (hsub 2 hy)).sub_const c
  have hweak_all : ∀ i, MemLp (v'' i) 2 (volume.restrict (Ioo (a i) (b i))) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo (a i) (b i), isOpen_Ioo⟩ (v' i) (v'' i) 1 := by
    intro i
    fin_cases i
    · exact hasWeakLineDerivOn_of_continuousOn_hasDerivAt (hab 0) (hv'_cont 0)
        hv''_cont.continuousOn fun y hy ↦
        hasDerivAt_curv_on_good_Ioo hε hWs hlam hm hL_good ⟨hr_ge_aL.trans_lt hy.1, hy.2⟩
    · exact hasWeakLineDerivOn_of_continuousOn_hasDerivAt (hab 1) (hv'_cont 1)
        continuousOn_const fun y _ ↦ hasDerivAt_const y (0 : ℝ)
    · exact hasWeakLineDerivOn_of_continuousOn_hasDerivAt (hab 2) (hv'_cont 2)
        hv''_cont.continuousOn fun y hy ↦
        hasDerivAt_curv_on_good_Ioo hε hWs hlam hm hR_good ⟨hy.1, hy.2.trans_le hs_le_bR⟩
  have hbdy_v : ∀ θ : ℝ → ℝ, θ 0 = 0 → θ lam = 0 →
      (∑ i : Fin 3, (v i (b i) * θ (b i) - v i (a i) * θ (a i))) = 0 := fun θ _ _ ↦ by
    rw [Fin.sum_univ_three]; dsimp [a, b, v]
    rw [hy₁H, show H r = c from hrH, hy₂H, show H s = c from hsH]; ring
  have hbdy_v' : ∀ θ : ℝ → ℝ, θ 0 = 0 → θ lam = 0 →
      (∑ i : Fin 3, (v' i (b i) * θ (b i) - v' i (a i) * θ (a i))) = 0 := fun θ _ _ ↦ by
    rw [Fin.sum_univ_three]; dsimp [a, b, v']; rw [hy₁K, hrK, hy₂K, hsK]; ring
  obtain ⟨φ, hφ_in, hφ_out, hφ_curv⟩ := exists_barH2_piecewise_glue hlam a b hab hsub hdisj
    v v' v'' hv_cont hv'_cont hv_deriv (fun i ↦ (hweak_all i).1) (fun i ↦ (hweak_all i).2)
    hbdy_v hbdy_v'
  have hφ_mem : φ ∈ testSubmodule hlam := by
    rw [mem_testSubmodule_iff]
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hr_ge0 with rfl | hr_gt0
      · rw [(hφ_in 0 0 (left_mem_Icc.2 hr_lt_y₁.le)).1]; dsimp [v]; linarith [hrH]
      · refine (hφ_out 0 (left_mem_Icc.2 hlam.le) fun i hi ↦ ?_).1
        fin_cases i <;> dsimp [a, b] at hi <;> linarith [hi.1, hr_gt0, hy₁_Ioo.1, hy₂_Ioo.1]
    · rcases eq_or_lt_of_le hs_le_lam with hslam | hs_lt_lam
      · have hval_s := (hφ_in 2 s (right_mem_Icc.2 hy₂_lt_s.le)).1
        dsimp [v] at hval_s; rw [show H s = c from hsH, sub_self] at hval_s
        rwa [hslam] at hval_s
      · refine (hφ_out lam (right_mem_Icc.2 hlam.le) fun i hi ↦ ?_).1
        fin_cases i <;> dsimp [a, b] at hi <;> linarith [hi.2, hs_lt_lam, hy₁_Ioo.2, hy₂_Ioo.2]
  have hφ_broken : ∀ y ∈ brokenSet hlam h, invDefStrain hlam φ y = 0 := fun y hyB ↦ by
    have hyIcc : y ∈ Icc 0 lam := ((mem_brokenSet_iff hlam h y).1 hyB).1
    by_cases h0 : y ∈ Icc r y₁
    · rcases eq_or_lt_of_le h0.1 with h_eq | hry
      · rw [← h_eq, (hφ_in 0 r (left_mem_Icc.2 hr_lt_y₁.le)).2]; dsimp [v']; exact hrK
      · rcases eq_or_lt_of_le h0.2 with h_eq | hyy₁
        · rw [h_eq, (hφ_in 0 y₁ (right_mem_Icc.2 hr_lt_y₁.le)).2]; dsimp [v']; exact hy₁K
        · exact absurd hyB (disjoint_right.mp (disjoint_brokenSet_goodSet hlam h)
            (hr_good ⟨hry, hyy₁⟩))
    · by_cases h1 : y ∈ Icc y₁ y₂
      · exact (hφ_in 1 y h1).2
      · by_cases h2 : y ∈ Icc y₂ s
        · rcases eq_or_lt_of_le h2.1 with h_eq | hy₂y
          · rw [← h_eq, (hφ_in 2 y₂ (left_mem_Icc.2 hy₂_lt_s.le)).2]; dsimp [v']; exact hy₂K
          · rcases eq_or_lt_of_le h2.2 with h_eq | hys
            · rw [h_eq, (hφ_in 2 s (right_mem_Icc.2 hy₂_lt_s.le)).2]; dsimp [v']; exact hsK
            · exact absurd hyB (disjoint_right.mp (disjoint_brokenSet_goodSet hlam h)
                (hR_good ⟨hy₂y, hys.trans_le hs_le_bR⟩))
        · refine (hφ_out y hyIcc fun i hi ↦ ?_).2
          fin_cases i
          · exact h0 hi
          · exact h1 hi
          · exact h2 hi
  -- Unified evaluation of `secondVariationBilin ε W_star hlam h φ χ` for `χ` vanishing in strain
  -- at `y₁, y₂, s`.
  have hbilin_eval : ∀ χ : BarH2 lam,
      invDefStrain hlam χ y₁ = 0 → invDefStrain hlam χ y₂ = 0 → invDefStrain hlam χ s = 0 →
      secondVariationBilin ε W_star hlam h φ χ =
        -(invStress W_star c - C₁) * invDefStrain hlam χ r := by
    intro χ hχy₁ hχy₂ hχs
    rw [secondVariationBilin_def]
    let F_int : ℝ → ℝ := fun y ↦
      ε ^ 2 * invDefCurv φ y * invDefCurv χ y +
        invModulus W_star (H y) * invDefStrain hlam φ y * invDefStrain hlam χ y
    have hF_int : IntervalIntegrable F_int volume 0 lam :=
      ((intervalIntegrable_invDefCurv_mul hlam φ χ).const_mul (ε ^ 2) |>.congr
        fun _ _ ↦ by ring).add
        (((((continuous_invModulus hWs).comp hH_cont).mul (continuous_invDefStrain hlam φ)).mul
          (continuous_invDefStrain hlam χ)).intervalIntegrable 0 lam)
    have hsplit1 : ∫ y in (0 : ℝ)..lam, F_int y =
        (∫ y in (0 : ℝ)..r, F_int y) + (∫ y in r..y₁, F_int y) +
        (∫ y in y₁..y₂, F_int y) + (∫ y in y₂..s, F_int y) +
        (∫ y in s..lam, F_int y) := by
      have hI : ∀ {u w : ℝ}, u ∈ uIcc 0 lam → w ∈ uIcc 0 lam →
          IntervalIntegrable F_int volume u w := fun hu hw ↦
        hF_int.mono_set (uIcc_subset_uIcc hu hw)
      have hm_r : r ∈ uIcc 0 lam := uIcc_of_le hlam.le ▸ ⟨hr_ge0, (hr_lt_y₁.trans hy₁_Ioo.2).le⟩
      have hm_y₁ : y₁ ∈ uIcc 0 lam := uIcc_of_le hlam.le ▸ Ioo_subset_Icc_self hy₁_Ioo
      have hm_y₂ : y₂ ∈ uIcc 0 lam := uIcc_of_le hlam.le ▸ Ioo_subset_Icc_self hy₂_Ioo
      have hm_s : s ∈ uIcc 0 lam :=
        uIcc_of_le hlam.le ▸ ⟨(hy₂_Ioo.1.trans hy₂_lt_s).le, hs_le_lam⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (hI left_mem_uIcc hm_r)
          (hI hm_r right_mem_uIcc),
        ← intervalIntegral.integral_add_adjacent_intervals (hI hm_r hm_y₁)
          (hI hm_y₁ right_mem_uIcc),
        ← intervalIntegral.integral_add_adjacent_intervals (hI hm_y₁ hm_y₂)
          (hI hm_y₂ right_mem_uIcc),
        ← intervalIntegral.integral_add_adjacent_intervals (hI hm_y₂ hm_s)
          (hI hm_s right_mem_uIcc)]
      ring
    have hzero_piece : ∀ {u w : ℝ}, u ≤ w → Icc u w ⊆ Icc 0 lam →
        (∀ i, Disjoint (Ioo u w) (Ioo (a i) (b i)) ∨ v'' i = fun _ ↦ 0) →
        (∀ y ∈ Ioo u w, invDefStrain hlam φ y = 0) →
        ∫ y in u..w, F_int y = 0 := by
      intro u w huw hsub_uw hdisj_uw hstr_uw
      rcases eq_or_lt_of_le huw with rfl | hlt
      · exact intervalIntegral.integral_same
      · have hIoo_sub : Ioo u w ⊆ Ioo 0 lam := fun z hz ↦ by
          rw [← interior_Icc (a := (0 : ℝ)) (b := lam)]
          exact isOpen_Ioo.subset_interior_iff.2 (Ioo_subset_Icc_self.trans hsub_uw) hz
        have hcongr : ∫ y in u..w, F_int y = ∫ _ in u..w, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hφ_curv,
            Measure.ae_ne volume w] with y hcy hne hyIoc
          rw [uIoc_of_le hlt.le] at hyIoc
          have hyIoo : y ∈ Ioo u w := ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩
          have hcurv0 : invDefCurv φ y = 0 := by
            rw [hcy (hIoo_sub hyIoo)]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rcases hdisj_uw i with hd | hv0
            · simp [Set.disjoint_left.1 hd hyIoo]
            · split_ifs <;> simp [hv0]
          dsimp [F_int]; rw [hcurv0, hstr_uw y hyIoo]; ring
        rw [hcongr, intervalIntegral.integral_zero]
    have h0r_zero : ∫ y in (0 : ℝ)..r, F_int y = 0 := by
      refine hzero_piece hr_ge0 (Icc_subset_Icc le_rfl (hr_lt_y₁.trans hy₁_Ioo.2).le)
        (fun i ↦ Or.inl ?_)
        fun y hy ↦ (hφ_out y ⟨hy.1.le, hy.2.le.trans (hr_lt_y₁.trans hy₁_Ioo.2).le⟩ fun i hi ↦ ?_).2
      · fin_cases i <;> dsimp [a, b] <;> refine Set.disjoint_left.2 fun z hz1 hz2 ↦ by
          linarith [hz1.2, hz2.1, hr_lt_y₁, hy₁₂]
      · fin_cases i <;> dsimp [a, b] at hi <;> linarith [hi.1, hy.2, hr_lt_y₁, hy₁₂]
    have hy₁₂_zero : ∫ y in y₁..y₂, F_int y = 0 := by
      refine hzero_piece hy₁₂.le (Icc_subset_Icc hy₁_Ioo.1.le hy₂_Ioo.2.le) (fun i ↦ ?_)
        fun y hy ↦ (hφ_in 1 y (Ioo_subset_Icc_self hy)).2
      fin_cases i <;> [exact Or.inl (Set.disjoint_left.2 fun z hz1 hz2 ↦ by
          dsimp [a, b] at hz2; linarith [hz1.1, hz2.2]);
        exact Or.inr rfl;
        exact Or.inl (Set.disjoint_left.2 fun z hz1 hz2 ↦ by
          dsimp [a, b] at hz2; linarith [hz1.2, hz2.1])]
    have hs_lam_zero : ∫ y in s..lam, F_int y = 0 := by
      refine hzero_piece hs_le_lam (Icc_subset_Icc (hy₂_Ioo.1.trans hy₂_lt_s).le le_rfl)
        (fun i ↦ Or.inl ?_)
        fun y hy ↦ (hφ_out y ⟨(hy₂_Ioo.1.trans hy₂_lt_s).le.trans hy.1.le, hy.2.le⟩
          fun i hi ↦ ?_).2
      · fin_cases i <;> dsimp [a, b] <;> refine Set.disjoint_left.2 fun z hz1 hz2 ↦ by
          linarith [hz1.1, hz2.2, hy₁₂, hy₂_lt_s]
      · fin_cases i <;> dsimp [a, b] at hi <;> linarith [hi.2, hy.1, hy₁₂, hy₂_lt_s]
    let g : ℝ → ℝ := fun y ↦ invStress W_star (H y) - C₁
    let g' : ℝ → ℝ := fun y ↦ invModulus W_star (H y) * K₂ y
    have hg_cont : Continuous g :=
      ((continuous_invStress hWs).comp hH_cont).sub continuous_const
    have hg'_cont : ContinuousOn g' (Icc 0 lam) :=
      ((continuous_invModulus hWs).comp hH_cont).continuousOn.mul hK₂_cont
    have hg_deriv : ∀ y ∈ Ioo 0 lam, HasDerivAt g (g' y) y := fun y hy ↦
      ((hasDerivAt_invStress_invModulus hWs (H y)).comp y
        (hasDerivAt_invDefStrain_of_isMeasure hε hWs hlam hm hy)).sub_const C₁
    have hε2_ne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
    have hry₁_eval : ∫ y in r..y₁, F_int y =
        -(invStress W_star c - C₁) * invDefStrain hlam χ r := by
      have hsub_ry₁ : Icc r y₁ ⊆ Icc 0 lam := Icc_subset_Icc hr_ge0 hy₁_Ioo.2.le
      have hcongr : ∫ y in r..y₁, F_int y =
          ∫ y in r..y₁, (g y * invDefCurv χ y + g' y * invDefStrain hlam χ y) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hφ_curv,
          Measure.ae_ne volume y₁] with y hcy hne hyIoc
        rw [uIoc_of_le hr_lt_y₁.le] at hyIoc
        have hyIoo : y ∈ Ioo r y₁ := ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩
        have hyIoo0 : y ∈ Ioo 0 lam := ⟨hr_ge0.trans_lt hyIoo.1, hyIoo.2.trans hy₁_Ioo.2⟩
        have hcurv : invDefCurv φ y = v''_good y := by
          rw [hcy hyIoo0, Finset.sum_eq_single (0 : Fin 3)]
          · simp [a, b, v'', hyIoo.1, hyIoo.2]
          · intro j _ hj0
            exact ite_eq_right_iff.mpr fun hmem ↦
              absurd hmem (Set.disjoint_left.1 (hdisj hj0.symm) hyIoo)
          · intro hm0; exact absurd (Finset.mem_univ 0) hm0
        have hstr : invDefStrain hlam φ y = K₂ y := (hφ_in 0 y (Ioo_subset_Icc_self hyIoo)).2
        dsimp [F_int, g, g', v''_good]
        rw [hcurv, hstr, mul_inv_cancel_left₀ hε2_ne _]
      rw [hcongr, integral_mul_invDefCurv_add_deriv_mul_strain hlam χ hr_lt_y₁ hsub_ry₁
        hg_cont.continuousOn (hg'_cont.mono hsub_ry₁)
        fun y hy ↦ hg_deriv y ⟨hr_ge0.trans_lt hy.1, hy.2.trans hy₁_Ioo.2⟩]
      dsimp [g]; rw [hy₁H, show H r = c from hrH, hχy₁]; ring
    have hy₂s_eval : ∫ y in y₂..s, F_int y = 0 := by
      have hsub_y₂s : Icc y₂ s ⊆ Icc 0 lam := Icc_subset_Icc hy₂_Ioo.1.le hs_le_lam
      have hcongr : ∫ y in y₂..s, F_int y =
          ∫ y in y₂..s, (g y * invDefCurv χ y + g' y * invDefStrain hlam χ y) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hφ_curv,
          Measure.ae_ne volume s] with y hcy hne hyIoc
        rw [uIoc_of_le hy₂_lt_s.le] at hyIoc
        have hyIoo : y ∈ Ioo y₂ s := ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩
        have hyIoo0 : y ∈ Ioo 0 lam := ⟨hy₂_Ioo.1.trans hyIoo.1, hyIoo.2.trans_le hs_le_lam⟩
        have hcurv : invDefCurv φ y = v''_good y := by
          rw [hcy hyIoo0, Finset.sum_eq_single (2 : Fin 3)]
          · simp [a, b, v'', hyIoo.1, hyIoo.2]
          · intro j _ hj2
            exact ite_eq_right_iff.mpr fun hmem ↦
              absurd hmem (Set.disjoint_left.1 (hdisj hj2.symm) hyIoo)
          · intro hm2; exact absurd (Finset.mem_univ 2) hm2
        have hstr : invDefStrain hlam φ y = K₂ y := (hφ_in 2 y (Ioo_subset_Icc_self hyIoo)).2
        dsimp [F_int, g, g', v''_good]
        rw [hcurv, hstr, mul_inv_cancel_left₀ hε2_ne _]
      rw [hcongr, integral_mul_invDefCurv_add_deriv_mul_strain hlam χ hy₂_lt_s hsub_y₂s
        hg_cont.continuousOn (hg'_cont.mono hsub_y₂s)
        fun y hy ↦ hg_deriv y ⟨hy₂_Ioo.1.trans hy.1, hy.2.trans_le hs_le_lam⟩]
      dsimp [g]; rw [show H s = c from hsH, hy₂H, hχs, hχy₂]; ring
    change ∫ y in (0 : ℝ)..lam, F_int y = -(invStress W_star c - C₁) * invDefStrain hlam χ r
    rw [hsplit1, h0r_zero, hy₁₂_zero, hs_lam_zero, hry₁_eval, hy₂s_eval]
    ring
  have hφ_sv : secondVariation ε W_star hlam h φ = 0 := by
    rw [← secondVariationBilin_self, hbilin_eval φ
      (hφ_broken y₁ (crackFaces_subset_brokenSet hlam h hy₁))
      (hφ_broken y₂ (crackFaces_subset_brokenSet hlam h hy₂))
      (by rw [(hφ_in 2 s (right_mem_Icc.2 hy₂_lt_s.le)).2]; dsimp [v']; exact hsK),
      (hφ_in 0 r (left_mem_Icc.2 hr_lt_y₁.le)).2]
    dsimp [v']; rw [hrK, mul_zero]
  -- Step 6: Build test bump `ψ ∈ testSubmodule hlam` with `ψ'(r) = 1` and `ψ' = 0` on `brokenSet`.
  have hex_ψ : ∃ ψ ∈ testSubmodule hlam,
      (∀ y ∈ brokenSet hlam h, invDefStrain hlam ψ y = 0) ∧
      invDefStrain hlam ψ r = 1 ∧
      invDefStrain hlam ψ y₁ = 0 ∧
      invDefStrain hlam ψ y₂ = 0 ∧
      invDefStrain hlam ψ s = 0 := by
    rcases eq_or_lt_of_le hr_ge0 with rfl | hr_pos
    · have haL_0 : a_L = 0 := le_antisymm hr_ge_aL haL_ge; subst a_L
      exact exists_test_bump_at_zero hlam hy₁_Ioo.1 hy₁₂ hy₂_lt_s hs_le_lam hL_good fun h0B ↦
        by linarith [hrH, ((mem_brokenSet_iff hlam h 0).1 h0B).2, hc_pos]
    · have haL_lt_r : a_L < r := lt_of_le_of_ne hr_ge_aL fun heq ↦ by
        subst a_L
        rcases ha_L_end with rfl | hB
        · exact hr_pos.ne' rfl
        · linarith [hrH, ((mem_brokenSet_iff hlam h r).1 hB).2, hc_pos]
      exact exists_test_bump_interior hlam haL_ge haL_lt_r hr_lt_y₁ hy₁₂ hy₂_lt_s hs_le_lam
        hL_good
  obtain ⟨ψ, hψ_mem, hψ_broken, hψr, hψy₁, hψy₂, hψs⟩ := hex_ψ
  have hbilin_ψ : secondVariationBilin ε W_star hlam h φ ψ = -(invStress W_star c - C₁) := by
    rw [hbilin_eval ψ hψy₁ hψy₂ hψs, hψr, mul_one]
  -- Step 7: Combine `η := φ - τ • ψ` for small `τ > 0`.
  let A : ℝ := -(invStress W_star c - C₁); have hA_pos : 0 < A := by dsimp [A]; linarith [hfc_lt]
  let B : ℝ := secondVariation ε W_star hlam h ψ; let τ : ℝ := A / (|B| + 1)
  have hτ_pos : 0 < τ := div_pos hA_pos (by positivity)
  let η : BarH2 lam := φ + (-τ) • ψ
  have hη_mem_test : η ∈ testSubmodule hlam :=
    (testSubmodule hlam).add_mem hφ_mem ((testSubmodule hlam).smul_mem (-τ) hψ_mem)
  have hη_broken : ∀ y ∈ brokenSet hlam h, invDefStrain hlam η y = 0 := fun y hyB ↦ by
    dsimp [η]; rw [invDefStrain_add, invDefStrain_smul, hφ_broken y hyB, hψ_broken y hyB]; ring
  refine ⟨η, (mem_admissibleVariationsOne_iff hlam h η).2
    ⟨hη_mem_test, fun y hyB ↦ (hη_broken y hyB).ge⟩, hη_broken, ?_⟩
  dsimp [η]; rw [secondVariation_add ε hWs hlam, hφ_sv, secondVariationBilin_smul_right, hbilin_ψ,
    secondVariation_smul_right]
  have hτB_lt : τ * B < A := by
    have h1 : τ * B ≤ τ * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hτ_pos.le
    have h2 : τ * |B| < τ * (|B| + 1) := mul_lt_mul_of_pos_left (by linarith) hτ_pos
    have h3 : τ * (|B| + 1) = A := div_mul_cancel₀ A (by positivity); linarith
  have hcalc : 0 + 2 * (-τ * A) + (-τ) ^ 2 * B = τ * (-2 * A + τ * B) := by ring
  rw [hcalc]; exact mul_neg_of_pos_of_neg hτ_pos (by linarith)

/-- **Proposition 4.1 (`\label{c1p1}`, Criterion 1 instability of equilibria with an internal
crack)**: every broken equilibrium `h ∈ admissibleSet hlam` with nondegenerate cracks having an
internal crack `Icc y₁ y₂ ⊆ brokenSet hlam h` (`y₁ < y₂`, `y₁, y₂ ∈ crackFaces hlam h`) is not
an unrestricted local minimizer (`¬ IsUnrestrictedLocalMin ε W_star hlam h`). -/
theorem not_isUnrestrictedLocalMin_of_internal_crack
    {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    {lam : ℝ} (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) (hnd : HasNondegenerateCracks hlam h)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ crackFaces hlam h) (hy₂ : y₂ ∈ crackFaces hlam h)
    (hy₁₂ : y₁ < y₂) (hcrack : Icc y₁ y₂ ⊆ brokenSet hlam h) :
    ¬ IsUnrestrictedLocalMin ε W_star hlam h := by
  intro hmin
  obtain ⟨η, hη, hη', hneg⟩ :=
    exists_neg_secondVariation_admissibleOne_of_internal_crack hε hWs hlam heq hnd hy₁ hy₂ hy₁₂
      hcrack
  exact hneg.not_ge (secondVariation_nonneg_of_isUnrestrictedLocalMin hWs hlam hmin heq hη hη')

/-- Existential wrapper for Proposition 4.1: if `h` is an equilibrium with
nondegenerate cracks and possesses an internal crack `[y₁, y₂] ⊆ brokenSet hlam h` bounded by two
crack faces `y₁ < y₂`, then `h` is unstable subject to Criterion 1. -/
theorem not_isUnrestrictedLocalMin_of_exists_internal_crack
    {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    {lam : ℝ} (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) (hnd : HasNondegenerateCracks hlam h)
    (hint : ∃ y₁ y₂ : ℝ, y₁ ∈ crackFaces hlam h ∧ y₂ ∈ crackFaces hlam h ∧
      y₁ < y₂ ∧ Icc y₁ y₂ ⊆ brokenSet hlam h) :
    ¬ IsUnrestrictedLocalMin ε W_star hlam h := by
  obtain ⟨y₁, y₂, hy₁, hy₂, hy₁₂, hcrack⟩ := hint
  exact not_isUnrestrictedLocalMin_of_internal_crack hε hWs hlam heq hnd hy₁ hy₂ hy₁₂ hcrack

end CriterionOneInstability

end Papers.arxiv_2512_04479

end
