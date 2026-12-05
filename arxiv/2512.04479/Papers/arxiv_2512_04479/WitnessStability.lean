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

public import Papers.arxiv_2512_04479.BrokenWitnesses
public import Papers.arxiv_2512_04479.TranslationStability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Wirtinger
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Periodic
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Local Stability of the Concrete Broken Equilibrium Witnesses

Proofs that both closed-form broken equilibrium witnesses constructed in `BrokenWitnesses.lean`
are locally stable under irreversibility (`IsLocallyStable`), via Wirtinger's inequality and its
equality characterization (`TauCeti.integral_norm_sub_average_sq_le` and
`TauCeti.integral_norm_sub_average_sq_eq_iff`):

1. `isLocallyStable_rightEndCrackBar`: stability of `rightEndCrackBar` ($\lambda = 5$,
   $\omega = \pi / 8$, $\mathcal{B}_h = [4, 5]$, $\mathcal{G}_h = [0, 4)$), deduced from
   Theorem 4.2 (`isLocallyStable_of_pos_secondVariation_reduced`) by even reflection onto $[-4, 4]$.
2. `isLocallyStable_internalComponentBar`: stability of `internalComponentBar` ($\lambda = 6$,
   $\omega = \pi / 4$, $\mathcal{B}_h = [0, 1] \cup [5, 6]$, $\mathcal{G}_h = (1, 5)$), deduced
   from Theorem 4.4 (`isLocallyStable_of_perp_translationMode_pos_secondVariation`) directly on
   $[1, 5]$ using orthogonality against the translational zero mode.

## Main declarations

* `Papers.arxiv_2512_04479.isLocallyStable_rightEndCrackBar`.
* `Papers.arxiv_2512_04479.isLocallyStable_internalComponentBar`.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 4.3, Theorem 4.2 and Theorem 4.4, and Section
    5.3 (non-vacuity stability verification for broken equilibrium configurations `1A` and `2B`):
    `isLocallyStable_rightEndCrackBar`, `isLocallyStable_internalComponentBar`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

section WitnessStability

private lemma hasWeakLineDerivOn_invDefStrain {lam : ℝ} (hlam : 0 < lam) (v : BarH2 lam) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
      (invDefStrain hlam v) (invDefCurv v) 1 := by
  have h0 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
      (TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 lam 2 v))
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 lam 2 v)) 1 := by
    simpa using (TauCeti.W1p.hasWeakFDerivOn
      (TauCeti.Wkp.derivW1pL 0 lam 2 v)).hasWeakLineDerivOn (1 : ℝ)
  exact (h0.congr_ae (by
    rw [TauCeti.Wkp.value_derivW1pL]
    exact gradient_lowerOrder_ae_eq_invDefStrain hlam v)).congr_ae_deriv
    (by rw [funext (invDefCurv_def v)]; exact TauCeti.Wkp.gradient_derivW1pL_ae v)

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h, Measure.ae_ne volume b] with x hx hb hI
  rw [uIoc_of_le hab] at hI; exact hx ⟨hI.1, lt_of_le_of_ne hI.2 hb⟩

private lemma intervalIntegral_split3 {f : ℝ → ℝ} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a c) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ y in a..c, f y = (∫ y in a..b, f y) + ∫ y in b..c, f y := by
  have hb : b ∈ uIcc a c := uIcc_of_le (hab.trans hbc) ▸ ⟨hab, hbc⟩
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hb))
    (hf.mono_set (uIcc_subset_uIcc hb right_mem_uIcc))).symm

private lemma memLp_indicator_Ioo_invDefCurv {lam : ℝ} (v : BarH2 lam)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ lam) :
    MemLp ((Ioo a b).indicator (invDefCurv v)) 2 volume := by
  have hsub : Ioo a b ⊆ Ioo 0 lam := fun y hy ↦ ⟨ha.trans_lt hy.1, hy.2.trans_le hb⟩
  have hlp : MemLp (invDefCurv v) 2 (volume.restrict (Ioo a b)) :=
    (memLp_invDefCurv v).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hi1 : IntegrableOn (invDefCurv v) (Ioo a b) volume := hlp.integrable one_le_two
  have hi2 : IntegrableOn (fun y ↦ invDefCurv v y ^ 2) (Ioo a b) volume := hlp.integrable_sq
  have h_aesm : AEStronglyMeasurable ((Ioo a b).indicator (invDefCurv v)) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).2 hi1).aestronglyMeasurable
  have h_sq : Integrable (fun y ↦ ((Ioo a b).indicator (invDefCurv v) y) ^ 2) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).2 hi2).congr (Eventually.of_forall fun y ↦ by
      by_cases hy : y ∈ Ioo a b <;> simp [hy])
  exact (memLp_two_iff_integrable_sq h_aesm).2 h_sq

private lemma intervalIntegral_invDefCurv_sq_le {lam : ℝ} (hlam : 0 < lam) (v : BarH2 lam)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ lam) :
    ∫ y in a..b, invDefCurv v y ^ 2 ≤ ∫ y in (0 : ℝ)..lam, invDefCurv v y ^ 2 := by
  have hi := intervalIntegrable_invDefCurv_sq hlam v
  have h0a : 0 ≤ ∫ y in (0 : ℝ)..a, invDefCurv v y ^ 2 :=
    intervalIntegral.integral_nonneg ha fun _ _ ↦ sq_nonneg _
  have hbl : 0 ≤ ∫ y in b..lam, invDefCurv v y ^ 2 :=
    intervalIntegral.integral_nonneg hb fun _ _ ↦ sq_nonneg _
  have hs1 := intervalIntegral_split3 hi ha (hab.trans hb)
  have h_al : IntervalIntegrable (fun y ↦ invDefCurv v y ^ 2) volume a lam :=
    hi.mono_set (uIcc_subset_uIcc (uIcc_of_le hlam.le ▸ ⟨ha, hab.trans hb⟩) right_mem_uIcc)
  have hs2 := intervalIntegral_split3 h_al hab hb
  linarith

private lemma barH2_zero_of_strain_zero_Icc {lam : ℝ} (hlam : 0 < lam) {η : BarH2 lam}
    (h0 : invDefVal hlam η 0 = 0) (hstr : ∀ y ∈ Icc 0 lam, invDefStrain hlam η y = 0) :
    η = 0 := by
  refine invDefVal_injective hlam fun y hy ↦ ?_
  have hftc := integral_invDefStrain_eq_sub hlam η (left_mem_Icc.2 hlam.le) hy
  rw [h0, sub_zero] at hftc
  have hzero : ∫ t in (0 : ℝ)..y, invDefStrain hlam η t = 0 := by
    rw [intervalIntegral.integral_congr fun t ht ↦
      hstr t (uIcc_of_le hlam.le ▸
        uIcc_subset_uIcc (left_mem_uIcc (a := (0 : ℝ)) (b := lam))
          (uIcc_of_le hlam.le ▸ hy) ht),
      intervalIntegral.integral_zero]
  rw [← hftc, hzero, invDefVal_zero]

/-- **Non-vacuity stability of the right end-crack equilibrium witness** (`lam = 5`, `ω = pi / 8`,
cracked on `[4, 5]` and unbroken on `[0, 4)`): `rightEndCrackBar` satisfies
`IsLocallyStable 1 (smoothCrackInvPotential (Real.pi / 8)) (by norm_num) rightEndCrackBar`. -/
theorem isLocallyStable_rightEndCrackBar :
    IsLocallyStable 1 (smoothCrackInvPotential (Real.pi / 8)) (by norm_num) rightEndCrackBar := by
  have h5 : (0 : ℝ) < 5 := by norm_num
  let ω : ℝ := Real.pi / 8
  let W_star : ℝ → ℝ := smoothCrackInvPotential ω
  have hWs : ContDiff ℝ 2 W_star := contDiff_smoothCrackInvPotential ω
  refine isLocallyStable_of_pos_secondVariation_reduced one_pos hWs h5
    isEquilibrium_rightEndCrackBar hasNondegenerateCracks_rightEndCrackBar
    fun η hη hη_ne ↦ ?_
  by_contra hsv_le; push Not at hsv_le
  obtain ⟨hη_adm, hη_strB, hη_valB⟩ := (mem_reducedVariations_iff h5 rightEndCrackBar η).1 hη
  obtain ⟨hη0, _⟩ := (mem_testSubmodule_iff h5 η).1
    ((mem_admissibleVariations_iff h5 rightEndCrackBar η).1 hη_adm).1
  have h4B : (4 : ℝ) ∈ brokenSet h5 rightEndCrackBar := by
    rw [brokenSet_rightEndCrackBar]; norm_num
  have hη4_val : invDefVal h5 η 4 = 0 := hη_valB 4 h4B
  have hη4_str : invDefStrain h5 η 4 = 0 := hη_strB 4 h4B
  have hη_str45 : ∀ y ∈ Icc (4 : ℝ) 5, invDefStrain h5 η y = 0 := fun y hy ↦
    hη_strB y (brokenSet_rightEndCrackBar ▸ hy)
  have hmod : ∀ y ∈ Icc (0 : ℝ) 5,
      invModulus W_star (invDefStrain h5 rightEndCrackBar y) = -(Real.pi ^ 2 / 16) := by
    intro y hy
    have hle : invDefStrain h5 rightEndCrackBar y ≤ 1 / 2 := by
      rw [invDefStrain_rightEndCrackBar hy]
      split_ifs with h4
      · linarith [Real.cos_le_one (Real.pi * y / 4)]
      · norm_num
    rw [invModulus_smoothCrackInvPotential_of_le_half ω hle]
    dsimp [ω]; ring
  let u : ℝ → ℝ := invDefStrain h5 η
  let u' : ℝ → ℝ := invDefCurv η
  have hcurv_le : ∫ y in (0 : ℝ)..4, u' y ^ 2 ≤
      (Real.pi ^ 2 / 16) * ∫ y in (0 : ℝ)..4, u y ^ 2 := by
    have h1 : IntervalIntegrable (fun y ↦ 1 ^ 2 * u' y ^ 2) volume 0 5 :=
      (intervalIntegrable_invDefCurv_sq h5 η).const_mul (1 ^ 2)
    have h2 : IntervalIntegrable
        (fun y ↦ invModulus W_star (invDefStrain h5 rightEndCrackBar y) * u y ^ 2) volume 0 5 :=
      (((continuous_invModulus hWs).comp (continuous_invDefStrain h5 rightEndCrackBar)).mul
        ((continuous_invDefStrain h5 η).pow 2)).intervalIntegrable 0 5
    have hsv_eq : secondVariation 1 W_star h5 rightEndCrackBar η =
        (∫ y in (0 : ℝ)..5, u' y ^ 2) - (Real.pi ^ 2 / 16) * ∫ y in (0 : ℝ)..4, u y ^ 2 := by
      rw [secondVariation_def, intervalIntegral.integral_add h1 h2]
      have hc1 : ∫ y in (0 : ℝ)..5, 1 ^ 2 * u' y ^ 2 = ∫ y in (0 : ℝ)..5, u' y ^ 2 := by
        simp [one_pow]
      have hc2 : ∫ y in (0 : ℝ)..5,
            invModulus W_star (invDefStrain h5 rightEndCrackBar y) * u y ^ 2 =
          -(Real.pi ^ 2 / 16) * ∫ y in (0 : ℝ)..4, u y ^ 2 := by
        have hsp := intervalIntegral_split3 h2 (by norm_num : (0 : ℝ) ≤ 4) (by norm_num)
        have h04 : ∫ y in (0 : ℝ)..4,
              invModulus W_star (invDefStrain h5 rightEndCrackBar y) * u y ^ 2 =
            -(Real.pi ^ 2 / 16) * ∫ y in (0 : ℝ)..4, u y ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun y hy ↦ ?_
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at hy
          rw [hmod y ⟨hy.1, by linarith [hy.2]⟩]
        have h45 : ∫ y in (4 : ℝ)..5,
              invModulus W_star (invDefStrain h5 rightEndCrackBar y) * u y ^ 2 = 0 := by
          have h45' : ∫ y in (4 : ℝ)..5,
                invModulus W_star (invDefStrain h5 rightEndCrackBar y) * u y ^ 2 =
              ∫ _ in (4 : ℝ)..5, (0 : ℝ) :=
            intervalIntegral.integral_congr fun y hy ↦ by
              rw [uIcc_of_le (by norm_num : (4 : ℝ) ≤ 5)] at hy
              dsimp [u]; rw [hη_str45 y hy, zero_pow (by norm_num), mul_zero]
          rw [h45', intervalIntegral.integral_zero]
        linarith
      rw [hc1, hc2]; ring
    have hmono := intervalIntegral_invDefCurv_sq_le h5 η le_rfl (by norm_num : (0 : ℝ) ≤ 4)
      (by norm_num)
    linarith
  let g'₀ : ℝ → ℝ := (Ioo (0 : ℝ) 4).indicator u'
  let f' : ℝ → ℝ := fun y ↦ g'₀ y - g'₀ (-y)
  let g : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, f' t
  have hg'₀_lp : MemLp g'₀ 2 volume :=
    memLp_indicator_Ioo_invDefCurv η le_rfl (by norm_num)
  have hf'_lp : MemLp f' 2 volume :=
    hg'₀_lp.sub (hg'₀_lp.comp_measurePreserving (Measure.measurePreserving_neg volume))
  have hf'_int : IntervalIntegrable f' volume (-4) 4 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
      ((hf'_lp.restrict (Ioc (-4) 4)).integrable one_le_two)
  have hf'_loc : LocallyIntegrableOn f' (Ioo (-4) 4) volume :=
    IntegrableOn.locallyIntegrableOn ((hf'_lp.restrict (Ioo (-4) 4)).integrable one_le_two)
  have hg_eq : ∀ y ∈ Icc (-4 : ℝ) 4, g y = u |y| - u 0 := fun y hy ↦ by
    rcases le_or_gt 0 y with hy0 | hy0
    · have h_eq : ∫ t in (0 : ℝ)..y, f' t = ∫ t in (0 : ℝ)..y, u' t := by
        refine intervalIntegral_congr_Ioo hy0 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht04 : t ∈ Ioo (0 : ℝ) 4 := ⟨ht.1, ht.2.trans_le hy.2⟩
        have hnt : -t ∉ Ioo (0 : ℝ) 4 := fun hc ↦ by linarith [hc.1, ht.1]
        dsimp [f', g'₀]; simp [ht04, hnt]
      have hftc := integral_invDefCurv_eq_sub h5 η (left_mem_Icc.2 h5.le)
        ⟨hy0, by linarith [hy.2]⟩
      dsimp [g]; rw [h_eq, hftc, abs_of_nonneg hy0]
    · have hsym : ∫ t in (0 : ℝ)..y, f' t = -∫ t in y..0, f' t :=
        intervalIntegral.integral_symm y 0
      have hcomp := intervalIntegral.integral_comp_neg f' (a := 0) (b := -y)
      rw [neg_neg, neg_zero] at hcomp
      have h_eq : ∫ t in (0 : ℝ)..(-y), f' (-t) = -∫ t in (0 : ℝ)..(-y), u' t := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral_congr_Ioo (neg_pos.2 hy0).le ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht04 : t ∈ Ioo (0 : ℝ) 4 := ⟨ht.1, by linarith [ht.2, hy.1]⟩
        have hnt : -t ∉ Ioo (0 : ℝ) 4 := fun hc ↦ by linarith [hc.1, ht.1]
        dsimp [f', g'₀]; simp [ht04, hnt]
      have hftc := integral_invDefCurv_eq_sub h5 η (left_mem_Icc.2 h5.le)
        ⟨(neg_pos.2 hy0).le, by linarith [hy.1]⟩
      dsimp [g]; rw [hsym, ← hcomp, h_eq, hftc, abs_of_neg hy0]; ring
  have hgab : g (-4) = g 4 := by
    rw [hg_eq (-4) (left_mem_Icc.2 (by norm_num)), hg_eq 4 (right_mem_Icc.2 (by norm_num))]
    norm_num
  have hg_ac : AbsolutelyContinuousOnInterval g (-4) 4 :=
    hf'_int.absolutelyContinuousOnInterval_intervalIntegral' (by norm_num : (0 : ℝ) ∈ uIcc (-4) 4)
  have hg_cont : ContinuousOn g (Ioo (-4) 4) :=
    (((continuous_invDefStrain h5 η).comp continuous_abs).sub continuous_const).continuousOn.congr
      fun y hy ↦ hg_eq y (Ioo_subset_Icc_self hy)
  have hg_deriv : ∀ᵐ t, t ∈ uIoc (-4) 4 → HasDerivAt g (f' t) t :=
    (TauCeti.hasWeakLineDerivOn_intervalIntegral hf'_loc
      (by norm_num : (0 : ℝ) ∈ Ioo (-4) 4)).ae_hasDerivAt hg_cont EventuallyEq.rfl (by norm_num)
  have hg_avg : ⨍ y in (-4 : ℝ)..4, g y = -u 0 := by
    have hu_abs_int : IntervalIntegrable (fun y ↦ u |y|) volume (-4) 4 :=
      ((continuous_invDefStrain h5 η).comp continuous_abs).intervalIntegrable (-4) 4
    have hu_abs_0 : ∫ y in (-4 : ℝ)..4, u |y| = 0 := by
      have hsp := intervalIntegral_split3 hu_abs_int (by norm_num : (-4 : ℝ) ≤ 0) (by norm_num)
      have hL : ∫ y in (-4 : ℝ)..0, u |y| = ∫ y in (0 : ℝ)..4, u y := by
        have h1 : ∫ y in (-4 : ℝ)..0, u |y| = ∫ y in (-4 : ℝ)..0, u (-y) := by
          refine intervalIntegral.integral_congr fun y hy ↦ ?_
          rw [uIcc_of_le (by norm_num : (-4 : ℝ) ≤ 0)] at hy
          rw [abs_of_nonpos hy.2]
        have h2 := intervalIntegral.integral_comp_neg u (a := -4) (b := 0)
        rw [neg_zero, neg_neg] at h2; rw [h1, h2]
      have hR : ∫ y in (0 : ℝ)..4, u |y| = ∫ y in (0 : ℝ)..4, u y :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at hy; rw [abs_of_nonneg hy.1]
      have h04 : ∫ y in (0 : ℝ)..4, u y = 0 := by
        dsimp [u]
        rw [integral_invDefStrain_eq_sub h5 η (left_mem_Icc.2 h5.le) (by norm_num),
          hη4_val, hη0, sub_zero]
      linarith
    have hg_int_eq : ∫ y in (-4 : ℝ)..4, g y = -8 * u 0 := by
      have hcongr : ∫ y in (-4 : ℝ)..4, g y = ∫ y in (-4 : ℝ)..4, (u |y| - u 0) :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le (by norm_num : (-4 : ℝ) ≤ 4)] at hy; exact hg_eq y hy
      rw [hcongr, intervalIntegral.integral_sub hu_abs_int intervalIntegrable_const, hu_abs_0,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [setAverage_eq, uIoc_of_le (by norm_num : (-4 : ℝ) ≤ 4),
      Real.volume_real_Ioc_of_le (by norm_num),
      ← intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4), hg_int_eq, smul_eq_mul]
    ring
  have hg_sub_avg : ∀ y ∈ Icc (-4 : ℝ) 4, g y - ⨍ s in (-4 : ℝ)..4, g s = u |y| := fun y hy ↦ by
    rw [hg_eq y hy, hg_avg]; ring
  have hL2_u : ∫ y in (-4 : ℝ)..4, ‖g y - ⨍ s in (-4 : ℝ)..4, g s‖ ^ 2 =
      2 * ∫ y in (0 : ℝ)..4, u y ^ 2 := by
    have hcongr : ∫ y in (-4 : ℝ)..4, ‖g y - ⨍ s in (-4 : ℝ)..4, g s‖ ^ 2 =
        ∫ y in (-4 : ℝ)..4, u |y| ^ 2 :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le (by norm_num : (-4 : ℝ) ≤ 4)] at hy
        rw [hg_sub_avg y hy, Real.norm_eq_abs, sq_abs]
    have hci : IntervalIntegrable (fun y ↦ u |y| ^ 2) volume (-4) 4 :=
      (((continuous_invDefStrain h5 η).comp continuous_abs).pow 2).intervalIntegrable (-4) 4
    have hsp := intervalIntegral_split3 hci (by norm_num : (-4 : ℝ) ≤ 0) (by norm_num)
    have hL : ∫ y in (-4 : ℝ)..0, u |y| ^ 2 = ∫ y in (0 : ℝ)..4, u y ^ 2 := by
      have h1 : ∫ y in (-4 : ℝ)..0, u |y| ^ 2 = ∫ y in (-4 : ℝ)..0, u (-y) ^ 2 :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le (by norm_num : (-4 : ℝ) ≤ 0)] at hy; rw [abs_of_nonpos hy.2]
      have h2 := intervalIntegral.integral_comp_neg (fun z ↦ u z ^ 2) (a := -4) (b := 0)
      rw [neg_zero, neg_neg] at h2; rw [h1, h2]
    have hR : ∫ y in (0 : ℝ)..4, u |y| ^ 2 = ∫ y in (0 : ℝ)..4, u y ^ 2 :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at hy; rw [abs_of_nonneg hy.1]
    linarith
  have hL2_f' : ∫ y in (-4 : ℝ)..4, ‖f' y‖ ^ 2 = 2 * ∫ y in (0 : ℝ)..4, u' y ^ 2 := by
    have hsq_int : IntervalIntegrable (fun y ↦ ‖f' y‖ ^ 2) volume (-4) 4 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
        (((hf'_lp.restrict (Ioc (-4) 4)).integrable_sq).congr (Eventually.of_forall fun y ↦ by
          simp))
    have hsp := intervalIntegral_split3 hsq_int (by norm_num : (-4 : ℝ) ≤ 0) (by norm_num)
    have hL : ∫ y in (-4 : ℝ)..0, ‖f' y‖ ^ 2 = ∫ y in (0 : ℝ)..4, u' y ^ 2 := by
      have h1 : ∫ y in (-4 : ℝ)..0, ‖f' y‖ ^ 2 = ∫ y in (-4 : ℝ)..0, u' (-y) ^ 2 := by
        refine intervalIntegral_congr_Ioo (by norm_num) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hy04 : y ∉ Ioo (0 : ℝ) 4 := fun hc ↦ by linarith [hc.1, hy.2]
        have hny04 : -y ∈ Ioo (0 : ℝ) 4 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        dsimp [f', g'₀]; simp [hy04, hny04]
      have h2 := intervalIntegral.integral_comp_neg (fun z ↦ u' z ^ 2) (a := -4) (b := 0)
      rw [neg_zero, neg_neg] at h2; rw [h1, h2]
    have hR : ∫ y in (0 : ℝ)..4, ‖f' y‖ ^ 2 = ∫ y in (0 : ℝ)..4, u' y ^ 2 := by
      refine intervalIntegral_congr_Ioo (by norm_num) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hny04 : -y ∉ Ioo (0 : ℝ) 4 := fun hc ↦ by linarith [hc.1, hy.1]
      dsimp [f', g'₀]; simp [hy, hny04]
    linarith
  have hwirt := TauCeti.integral_norm_sub_average_sq_le (by norm_num : (-4 : ℝ) < 4) hg_ac
    hg_deriv hgab (hf'_lp.restrict (Ioc (-4) 4))
  rw [hL2_u, hL2_f'] at hwirt
  have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hconst_eq : (((4 : ℝ) - (-4)) / (2 * Real.pi)) ^ 2 = 16 / Real.pi ^ 2 := by
    field_simp; ring
  rw [hconst_eq] at hwirt
  have heq_wirt : ∫ y in (-4 : ℝ)..4, ‖g y - ⨍ s in (-4 : ℝ)..4, g s‖ ^ 2 =
      (((4 : ℝ) - (-4)) / (2 * Real.pi)) ^ 2 * ∫ y in (-4 : ℝ)..4, ‖f' y‖ ^ 2 := by
    rw [hL2_u, hL2_f', hconst_eq]
    have h1 : 2 * ∫ y in (0 : ℝ)..4, u y ^ 2 ≤
        (16 / Real.pi ^ 2) * (2 * ∫ y in (0 : ℝ)..4, u' y ^ 2) := hwirt
    have h2 : (16 / Real.pi ^ 2) * (2 * ∫ y in (0 : ℝ)..4, u' y ^ 2) ≤
        2 * ∫ y in (0 : ℝ)..4, u y ^ 2 := by
      have hpi2 : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      have hm := mul_le_mul_of_nonneg_left hcurv_le (show (0 : ℝ) ≤ 32 / Real.pi ^ 2 by positivity)
      have hlhs : (32 / Real.pi ^ 2) * ∫ y in (0 : ℝ)..4, u' y ^ 2 =
          (16 / Real.pi ^ 2) * (2 * ∫ y in (0 : ℝ)..4, u' y ^ 2) := by ring
      have hrhs : (32 / Real.pi ^ 2) * ((Real.pi ^ 2 / 16) * ∫ y in (0 : ℝ)..4, u y ^ 2) =
          2 * ∫ y in (0 : ℝ)..4, u y ^ 2 := by field_simp; ring
      linarith
    exact le_antisymm h1 h2
  obtain ⟨A, B, hAB⟩ := (TauCeti.integral_norm_sub_average_sq_eq_iff (by norm_num : (-4 : ℝ) < 4)
    hg_ac hg_deriv hgab (hf'_lp.restrict (Ioc (-4) 4))).1 heq_wirt
  have htrig : ∀ t ∈ Icc (-4 : ℝ) 4,
      u |t| = Real.cos (Real.pi * t / 4) * A + Real.sin (Real.pi * t / 4) * B := fun t ht ↦ by
    have ht' := hAB t ht
    rw [hg_sub_avg t ht, smul_eq_mul, smul_eq_mul] at ht'
    have harg : 2 * Real.pi * t / ((4 : ℝ) - (-4)) = Real.pi * t / 4 := by ring
    rwa [harg] at ht'
  have h2 := htrig 2 (by norm_num)
  have hm2 := htrig (-2) (by norm_num)
  have h4 := htrig 4 (by norm_num)
  rw [show |(2 : ℝ)| = 2 by norm_num, show Real.pi * 2 / 4 = Real.pi / 2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at h2
  rw [show |(-2 : ℝ)| = 2 by norm_num, show Real.pi * (-2) / 4 = -(Real.pi / 2) by ring,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two] at hm2
  have hB0 : B = 0 := by linarith
  rw [show |(4 : ℝ)| = 4 by norm_num, show Real.pi * 4 / 4 = Real.pi by ring,
    Real.cos_pi, Real.sin_pi, hB0] at h4
  dsimp [u] at h4; rw [hη4_str] at h4
  have hA0 : A = 0 := by linarith
  have hu_zero : ∀ y ∈ Icc (0 : ℝ) 5, invDefStrain h5 η y = 0 := fun y hy ↦ by
    rcases le_or_gt y 4 with hle4 | hgt4
    · have hty := htrig y ⟨by linarith [hy.1], hle4⟩
      rw [abs_of_nonneg hy.1, hA0, hB0, mul_zero, mul_zero, add_zero] at hty
      exact hty
    · exact hη_str45 y ⟨hgt4.le, hy.2⟩
  exact hη_ne (barH2_zero_of_strain_zero_Icc h5 hη0 hu_zero)

/-- **Non-vacuity stability of the floating internal-component equilibrium witness** (`lam = 6`,
`ω = pi / 4`, cracked on `[0, 1] ∪ [5, 6]` and unbroken on `(1, 5)`): `internalComponentBar`
satisfies
`IsLocallyStable 1 (smoothCrackInvPotential (Real.pi / 4)) (by norm_num) internalComponentBar`.
-/
theorem isLocallyStable_internalComponentBar :
    IsLocallyStable 1 (smoothCrackInvPotential (Real.pi / 4)) (by norm_num)
      internalComponentBar := by
  have h6 : (0 : ℝ) < 6 := by norm_num
  let ω : ℝ := Real.pi / 4
  let W_star : ℝ → ℝ := smoothCrackInvPotential ω
  have hWs : ContDiff ℝ 2 W_star := contDiff_smoothCrackInvPotential ω
  have heq : IsEquilibrium 1 W_star h6 internalComponentBar := isEquilibrium_internalComponentBar
  have hnd : HasNondegenerateCracks h6 internalComponentBar :=
    hasNondegenerateCracks_internalComponentBar
  let r : Fin 1 → ℝ := fun _ ↦ 1
  let s : Fin 1 → ℝ := fun _ ↦ 5
  have hrs : ∀ i : Fin 1, r i < s i := fun _ ↦ by norm_num
  have hdisj : Pairwise fun i j : Fin 1 ↦ Disjoint (Ioo (r i) (s i)) (Ioo (r j) (s j)) :=
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  have hsub : ∀ i : Fin 1, Ioo (r i) (s i) ⊆ goodSet h6 internalComponentBar := fun _ ↦ by
    rw [goodSet_internalComponentBar]
  have hcr : ∀ i : Fin 1,
      r i ∈ crackFaces h6 internalComponentBar ∧ s i ∈ crackFaces h6 internalComponentBar :=
    fun _ ↦ by rw [crackFaces_internalComponentBar]; simp [r, s]
  refine isLocallyStable_of_perp_translationMode_pos_secondVariation one_pos hWs h6 heq hnd
    r s hrs hdisj hsub hcr fun η hη hη_orth hη_ne ↦ ?_
  by_contra hsv_le; push Not at hsv_le
  obtain ⟨hη_adm, hη_strB, hη_valB⟩ := (mem_reducedVariations_iff h6 internalComponentBar η).1 hη
  obtain ⟨hη0, _⟩ := (mem_testSubmodule_iff h6 η).1
    ((mem_admissibleVariations_iff h6 internalComponentBar η).1 hη_adm).1
  have h1B : (1 : ℝ) ∈ brokenSet h6 internalComponentBar := by
    rw [brokenSet_internalComponentBar]; left; norm_num
  have h5B : (5 : ℝ) ∈ brokenSet h6 internalComponentBar := by
    rw [brokenSet_internalComponentBar]; right; norm_num
  have hη1_val : invDefVal h6 η 1 = 0 := hη_valB 1 h1B
  have hη5_val : invDefVal h6 η 5 = 0 := hη_valB 5 h5B
  have hη1_str : invDefStrain h6 η 1 = 0 := hη_strB 1 h1B
  have hη5_str : invDefStrain h6 η 5 = 0 := hη_strB 5 h5B
  have hη_str01 : ∀ y ∈ Icc (0 : ℝ) 1, invDefStrain h6 η y = 0 := fun y hy ↦
    hη_strB y (brokenSet_internalComponentBar ▸ Or.inl hy)
  have hη_str56 : ∀ y ∈ Icc (5 : ℝ) 6, invDefStrain h6 η y = 0 := fun y hy ↦
    hη_strB y (brokenSet_internalComponentBar ▸ Or.inr hy)
  have hmod : ∀ y ∈ Icc (0 : ℝ) 6,
      invModulus W_star (invDefStrain h6 internalComponentBar y) = -(Real.pi ^ 2 / 4) := by
    intro y hy
    have hle : invDefStrain h6 internalComponentBar y ≤ 1 / 2 := by
      rw [invDefStrain_internalComponentBar hy]
      split_ifs with h1 h5
      · norm_num
      · linarith [Real.neg_one_le_cos (Real.pi * (y - 1) / 2)]
      · norm_num
    rw [invModulus_smoothCrackInvPotential_of_le_half ω hle]
    dsimp [ω]; ring
  let u : ℝ → ℝ := invDefStrain h6 η
  let u' : ℝ → ℝ := invDefCurv η
  have hcurv_le : ∫ y in (1 : ℝ)..5, u' y ^ 2 ≤
      (Real.pi ^ 2 / 4) * ∫ y in (1 : ℝ)..5, u y ^ 2 := by
    have h1 : IntervalIntegrable (fun y ↦ 1 ^ 2 * u' y ^ 2) volume 0 6 :=
      (intervalIntegrable_invDefCurv_sq h6 η).const_mul (1 ^ 2)
    have h2 : IntervalIntegrable
        (fun y ↦ invModulus W_star (invDefStrain h6 internalComponentBar y) * u y ^ 2) volume 0 6 :=
      (((continuous_invModulus hWs).comp (continuous_invDefStrain h6 internalComponentBar)).mul
        ((continuous_invDefStrain h6 η).pow 2)).intervalIntegrable 0 6
    have hc1 : ∫ y in (0 : ℝ)..6, 1 ^ 2 * u' y ^ 2 = ∫ y in (0 : ℝ)..6, u' y ^ 2 := by
      simp [one_pow]
    have hc2 : ∫ y in (0 : ℝ)..6,
          invModulus W_star (invDefStrain h6 internalComponentBar y) * u y ^ 2 =
        -(Real.pi ^ 2 / 4) * ∫ y in (1 : ℝ)..5, u y ^ 2 := by
      have hsp1 := intervalIntegral_split3 h2 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
      have h2_16 : IntervalIntegrable
          (fun y ↦ invModulus W_star (invDefStrain h6 internalComponentBar y) * u y ^ 2)
          volume 1 6 :=
        h2.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ right_mem_uIcc)
      have hsp2 := intervalIntegral_split3 h2_16 (by norm_num : (1 : ℝ) ≤ 5) (by norm_num)
      have h01 : ∫ y in (0 : ℝ)..1,
            invModulus W_star (invDefStrain h6 internalComponentBar y) * u y ^ 2 = 0 := by
        have h01' : ∫ y in (0 : ℝ)..1,
              invModulus W_star (invDefStrain h6 internalComponentBar y) * u y ^ 2 =
            ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
          intervalIntegral.integral_congr fun y hy ↦ by
            rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
            dsimp [u]; rw [hη_str01 y hy, zero_pow (by norm_num), mul_zero]
        rw [h01', intervalIntegral.integral_zero]
      have h56 : ∫ y in (5 : ℝ)..6,
            invModulus W_star (invDefStrain h6 internalComponentBar y) * u y ^ 2 = 0 := by
        have h56' : ∫ y in (5 : ℝ)..6,
              invModulus W_star (invDefStrain h6 internalComponentBar y) * u y ^ 2 =
            ∫ _ in (5 : ℝ)..6, (0 : ℝ) :=
          intervalIntegral.integral_congr fun y hy ↦ by
            rw [uIcc_of_le (by norm_num : (5 : ℝ) ≤ 6)] at hy
            dsimp [u]; rw [hη_str56 y hy, zero_pow (by norm_num), mul_zero]
        rw [h56', intervalIntegral.integral_zero]
      have h15 : ∫ y in (1 : ℝ)..5,
            invModulus W_star (invDefStrain h6 internalComponentBar y) * u y ^ 2 =
          -(Real.pi ^ 2 / 4) * ∫ y in (1 : ℝ)..5, u y ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 5)] at hy
        rw [hmod y ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      linarith
    rw [secondVariation_def, intervalIntegral.integral_add h1 h2, hc1, hc2] at hsv_le
    have hmono := intervalIntegral_invDefCurv_sq_le h6 η (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 5) (by norm_num)
    linarith
  have hw15 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 1 5, isOpen_Ioo⟩ u u' 1 :=
    (hasWeakLineDerivOn_invDefStrain h6 η).mono
      (show Ioo (1 : ℝ) 5 ⊆ Ioo 0 6 from fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hu'_lp_oo : MemLp u' 2 (volume.restrict (Ioo 1 5)) :=
    (memLp_invDefCurv η).mono_measure (Measure.restrict_mono
      (show Ioo (1 : ℝ) 5 ⊆ Ioo 0 6 from fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      le_rfl)
  have hu'_int : IntegrableOn u' (Ioo 1 5) volume := hu'_lp_oo.integrable one_le_two
  have hac : AbsolutelyContinuousOnInterval u 1 5 :=
    hw15.absolutelyContinuousOnInterval hu'_int (continuous_invDefStrain h6 η).continuousOn
      EventuallyEq.rfl (by norm_num)
  have hae : ∀ᵐ t, t ∈ uIoc 1 5 → HasDerivAt u (u' t) t :=
    hw15.ae_hasDerivAt (continuous_invDefStrain h6 η).continuousOn EventuallyEq.rfl (by norm_num)
  have hu'_lp : MemLp u' 2 (volume.restrict (Ioc 1 5)) := by
    rwa [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (1 : ℝ)) (b := 5))]
  have h15_eq : u 1 = u 5 := by dsimp [u]; rw [hη1_str, hη5_str]
  have havg0 : ⨍ y in (1 : ℝ)..5, u y = 0 := by
    rw [setAverage_eq, uIoc_of_le (by norm_num : (1 : ℝ) ≤ 5),
      Real.volume_real_Ioc_of_le (by norm_num),
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 5),
      integral_invDefStrain_eq_sub h6 η (by norm_num) (by norm_num), hη5_val, hη1_val, sub_self,
      smul_zero]
  have hL2_u : ∫ y in (1 : ℝ)..5, ‖u y - ⨍ s in (1 : ℝ)..5, u s‖ ^ 2 =
      ∫ y in (1 : ℝ)..5, u y ^ 2 := by
    simp_rw [havg0, sub_zero, Real.norm_eq_abs, sq_abs]
  have hL2_u' : ∫ y in (1 : ℝ)..5, ‖u' y‖ ^ 2 = ∫ y in (1 : ℝ)..5, u' y ^ 2 := by
    simp [Real.norm_eq_abs]
  have hwirt := TauCeti.integral_norm_sub_average_sq_le (by norm_num : (1 : ℝ) < 5) hac hae
    h15_eq hu'_lp
  have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hconst_eq : (((5 : ℝ) - 1) / (2 * Real.pi)) ^ 2 = 4 / Real.pi ^ 2 := by
    field_simp; ring
  have heq_wirt : ∫ y in (1 : ℝ)..5, ‖u y - ⨍ s in (1 : ℝ)..5, u s‖ ^ 2 =
      (((5 : ℝ) - 1) / (2 * Real.pi)) ^ 2 * ∫ y in (1 : ℝ)..5, ‖u' y‖ ^ 2 := by
    rw [hL2_u, hL2_u', hconst_eq]
    have h1 : ∫ y in (1 : ℝ)..5, u y ^ 2 ≤ (4 / Real.pi ^ 2) * ∫ y in (1 : ℝ)..5, u' y ^ 2 := by
      rwa [hL2_u, hL2_u', hconst_eq] at hwirt
    have h2 : (4 / Real.pi ^ 2) * ∫ y in (1 : ℝ)..5, u' y ^ 2 ≤
        ∫ y in (1 : ℝ)..5, u y ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hcurv_le (show (0 : ℝ) ≤ 4 / Real.pi ^ 2 by positivity)
      have hrhs : (4 / Real.pi ^ 2) * ((Real.pi ^ 2 / 4) * ∫ y in (1 : ℝ)..5, u y ^ 2) =
          ∫ y in (1 : ℝ)..5, u y ^ 2 := by field_simp
      linarith
    exact le_antisymm h1 h2
  obtain ⟨A, B, hAB⟩ := (TauCeti.integral_norm_sub_average_sq_eq_iff (by norm_num : (1 : ℝ) < 5)
    hac hae h15_eq hu'_lp).1 heq_wirt
  have htrig : ∀ t ∈ Icc (1 : ℝ) 5,
      u t = Real.cos (Real.pi * t / 2) * A + Real.sin (Real.pi * t / 2) * B := fun t ht ↦ by
    have ht' := hAB t ht
    rw [havg0, sub_zero, smul_eq_mul, smul_eq_mul] at ht'
    have harg : 2 * Real.pi * t / ((5 : ℝ) - 1) = Real.pi * t / 2 := by ring
    rwa [harg] at ht'
  have hB0 : B = 0 := by
    have ht1 := htrig 1 (left_mem_Icc.2 (by norm_num))
    rw [show u 1 = 0 from hη1_str, show Real.pi * 1 / 2 = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add] at ht1
    exact ht1.symm
  have hu_cos : ∀ t ∈ Icc (1 : ℝ) 5, u t = A * Real.cos (Real.pi * t / 2) := fun t ht ↦ by
    rw [htrig t ht, hB0, mul_zero, add_zero, mul_comm]
  have hval_cos : ∀ y ∈ Icc (1 : ℝ) 5,
      invDefVal h6 η y = -(2 * A / Real.pi) * (1 - Real.cos (Real.pi * (y - 1) / 2)) :=
    fun y hy ↦ by
      have hftc := integral_invDefStrain_eq_sub h6 η (a := 1) (b := y) (by norm_num)
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [hη1_val, sub_zero] at hftc
      have hcongr : ∫ t in (1 : ℝ)..y, invDefStrain h6 η t =
          ∫ t in (1 : ℝ)..y, A * Real.cos (Real.pi * t / 2) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hy.1] at ht
          exact hu_cos t ⟨ht.1, ht.2.trans hy.2⟩
      let F : ℝ → ℝ := fun t ↦ (2 * A / Real.pi) * Real.sin (Real.pi * t / 2)
      have hderiv : ∀ t ∈ uIcc 1 y, HasDerivAt F (A * Real.cos (Real.pi * t / 2)) t := fun t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) t :=
          (((hasDerivAt_id t).const_mul Real.pi).div_const 2).congr_deriv (by ring)
        refine (((Real.hasDerivAt_sin (Real.pi * t / 2)).comp t hlin).const_mul
          (2 * A / Real.pi)).congr_deriv ?_
        field_simp
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t ↦ A * Real.cos (Real.pi * t / 2)).intervalIntegrable 1 y)
      have htrig_id : Real.sin (Real.pi * y / 2) = Real.cos (Real.pi * (y - 1) / 2) := by
        rw [show Real.pi * y / 2 = Real.pi * (y - 1) / 2 + Real.pi / 2 by ring,
          Real.sin_add_pi_div_two]
      rw [← hftc, hcongr, hint]
      dsimp [F]
      rw [show Real.pi * 1 / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one, htrig_id]
      ring
  have horth0 := hη_orth 0
  rw [integral_mul_unbrokenTranslationMode_eq] at horth0
  dsimp [r, s] at horth0
  have hcongr_orth : ∫ y in (1 : ℝ)..5, invDefVal h6 η y * invDefStrain h6 internalComponentBar y =
      -(A / (2 * Real.pi)) * ∫ y in (1 : ℝ)..5, (1 - Real.cos (Real.pi * (y - 1) / 2)) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 5)] at hy
    have hy6 : y ∈ Icc (0 : ℝ) 6 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [hval_cos y hy, invDefStrain_internalComponentBar hy6]
    rcases eq_or_lt_of_le hy.1 with rfl | hy1
    · rw [ite_eq_left le_rfl, show Real.pi * (1 - 1) / 2 = 0 by ring, Real.cos_zero]; ring
    · rw [ite_eq_right hy1.not_ge, ite_eq_left hy.2]; ring
  rw [hcongr_orth] at horth0
  have hint_pos : 0 < ∫ y in (1 : ℝ)..5, (1 - Real.cos (Real.pi * (y - 1) / 2)) ^ 2 := by
    refine intervalIntegral.integral_pos (by norm_num)
      (by fun_prop : Continuous fun y ↦ (1 - Real.cos (Real.pi * (y - 1) / 2)) ^ 2).continuousOn
      (fun _ _ ↦ sq_nonneg _) ⟨3, by norm_num, ?_⟩
    rw [show Real.pi * (3 - 1) / 2 = Real.pi by ring, Real.cos_pi]; norm_num
  have hA_coeff : -(A / (2 * Real.pi)) = 0 := (mul_eq_zero.1 horth0).resolve_right hint_pos.ne'
  have hA0 : A = 0 := by
    have : A / (2 * Real.pi) = 0 := by linarith
    exact (div_eq_zero_iff.1 this).resolve_right (mul_ne_zero two_ne_zero hpi_ne)
  have hu_zero : ∀ y ∈ Icc (0 : ℝ) 6, invDefStrain h6 η y = 0 := fun y hy ↦ by
    change u y = 0
    rcases le_or_gt y 1 with h1 | h1
    · exact hη_str01 y ⟨hy.1, h1⟩
    · rcases le_or_gt y 5 with h5 | h5
      · rw [hu_cos y ⟨h1.le, h5⟩, hA0, zero_mul]
      · exact hη_str56 y ⟨h5.le, hy.2⟩
  exact hη_ne (barH2_zero_of_strain_zero_Icc h6 hη0 hu_zero)

/-- Non-vacuity witness for `IsUnrestrictedLocalMin`: at `lam = 1`, `homogeneousBar` is a global
(hence unrestricted local) minimizer of `invEnergy 1 benchmarkInvPotential` on `admissibleSet`. -/
theorem homogeneousBar_isUnrestrictedLocalMin_unit :
    IsUnrestrictedLocalMin 1 benchmarkInvPotential zero_lt_one (homogeneousBar zero_lt_one) := by
  rw [isUnrestrictedLocalMin_def]
  refine ⟨homogeneousBar_mem_admissibleSet zero_lt_one, Set.univ, isOpen_univ, convex_univ,
    mem_univ _, fun g hg ↦ ?_⟩
  have h0 : invEnergy 1 benchmarkInvPotential zero_lt_one (homogeneousBar zero_lt_one) = 0 := by
    rw [invEnergy_def]
    have hcongr : (∫ y in (0 : ℝ)..1,
        (1 ^ 2 / 2 * invDefCurv (homogeneousBar zero_lt_one) y ^ 2 +
          benchmarkInvPotential (invDefStrain zero_lt_one (homogeneousBar zero_lt_one) y))) =
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
        (invDefCurv_homogeneousBar_ae zero_lt_one), Measure.ae_ne volume (1 : ℝ)]
        with y hy hne hyIoc
      rw [uIoc_of_le zero_le_one] at hyIoc
      rw [hy ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩, invDefStrain_homogeneousBar,
        benchmarkInvPotential_def]
      norm_num
    rw [hcongr, intervalIntegral.integral_zero]
  rw [h0, invEnergy_def]
  refine intervalIntegral.integral_nonneg zero_le_one fun y hy ↦ ?_
  rw [benchmarkInvPotential_def]
  have hcurv : 0 ≤ (1 : ℝ) ^ 2 / 2 * invDefCurv g y ^ 2 := by positivity
  have hstr : 0 ≤ invDefStrain zero_lt_one g y :=
    ((mem_admissibleSet_iff zero_lt_one g).1 hg.2).2.2 y hy
  have hpot : 0 ≤ invDefStrain zero_lt_one g y * (1 - invDefStrain zero_lt_one g y) ^ 2 :=
    mul_nonneg hstr (sq_nonneg _)
  linarith

end WitnessStability

end Papers.arxiv_2512_04479

end
