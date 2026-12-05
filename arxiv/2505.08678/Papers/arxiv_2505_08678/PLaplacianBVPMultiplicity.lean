module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "Critical point
   localization and multiplicity results in Banach spaces via Nehari manifold technique",
   arXiv:2505.08678, https://arxiv.org/abs/2505.08678, DOI:
   https://doi.org/10.1007/s00030-025-01185-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone
public import Papers.arxiv_2505_08678.DualityMapping
public import Papers.arxiv_2505_08678.NehariCone
public import Papers.arxiv_2505_08678.OneDimSobolev
public import Papers.arxiv_2505_08678.OneDimPLaplacian
public import Papers.arxiv_2505_08678.OneDimHarnack
public import Papers.arxiv_2505_08678.PLaplacianBVPSetup
public import Papers.arxiv_2505_08678.PLaplacianBVP

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Dynamics.FixedPoints.ANRIndex
import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Condition `(h2')`, Multiplicity, Oscillation Remarks, and Subquadratic Errata

This module completes the formalization of Section 4 of Radu Precup and Andrei Stan, *"Critical
point localization and multiplicity results in Banach spaces via Nehari manifold technique"*
(`arXiv:2505.08678`, lines 901–1087), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.«arxiv-2505.08678».hypH3_bvpEnergy_of_h2'_two_le`,
  `Papers.«arxiv-2505.08678».theorem_pa2_of_two_le`: verification of `(H3)` and `theorem_pa2` in
  the superquadratic regime `2 ≤ p` via `theorem_t1_strict_norm`.
* `Papers.«arxiv-2505.08678».not_hypH1BVP_and_hypH2PrimeBVP_of_two_le`: mutual incompatibility
  of `(h1)` and `(h2')` when `2 ≤ p`.
* `Papers.«arxiv-2505.08678».theorem_pa2_of_h1`, `Papers.«arxiv-2505.08678».theorem_pa2`:
  unconditional existence and conical shell localization under `(h1)` alone for all `1 < p < ∞`
  via Granas–Leray–Schauder fixed-point index additivity (`Dynamics.anrFixedPointIndex`),
  completing the unlabelled `(h1)+(h2')` theorem (`main.tex:917–923`) across all `1 < p < ∞`.
* `Papers.«arxiv-2505.08678».counterexample_proof_step_h2'_lt_two`: explicit disproof at `p = 3/2`
  of the subquadratic derivative bound `\tilde{h}'(γ) < 0` in `main.tex:949, 965–970`.
* `Papers.«arxiv-2505.08678».remark_nonmultiplicity_h2`,
  `Papers.«arxiv-2505.08678».not_hypH1BVP_pair_of_hypH2BVP`: failure of multiplicity under global
  `(h2)`.
* `Papers.«arxiv-2505.08678».theorem_multiplicity_pa2_part1`,
  `Papers.«arxiv-2505.08678».theorem_multiplicity_pa2_part2`,
  `Papers.«arxiv-2505.08678».theorem_multiplicity_pa2_part3`: finite, unbounded, and
  zero-accumulating multiplicity theorems under `(h1)` and `(h2')`.
* `Papers.«arxiv-2505.08678».remark_oscillation_atTop`,
  `Papers.«arxiv-2505.08678».remark_oscillation_zero`: oscillatory criteria at `∞` and `0+`.
* `Papers.«arxiv-2505.08678».nonvacuity_theorem_pa2`: joint non-vacuity witness at `p = 3/2`.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2505.08678`, lines
  901–1087).

-/

public section

noncomputable section

namespace Papers.arxiv_2505_08678

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Topology

/-! ### `(h1)` + `(h2')`, `Theorem pa2`, `2 ≤ p` incompatibility, and `1 < p < 2` counterexample -/

section Pa2AndErrata

local instance instIsFiniteMeasureUnitIntervalPa2 :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

private lemma one_lt_toReal_mult {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) : 1 < p.toReal := by
  simpa using ENNReal.toReal_strict_mono hp_top hp

private lemma toReal_pos_mult {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) : 0 < p.toReal :=
  zero_lt_one.trans (one_lt_toReal_mult hp hp_top)

private lemma p_ne_zero_mult {p : ℝ≥0∞} [Fact (1 ≤ p)] : p ≠ 0 :=
  (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'

/-- Verification of `(H3)` for `bvpEnergy p f` on `bvpCone p` under `(h1)` and `(h2')` when
`2 ≤ p.toReal`, under standard Lean axioms. -/
theorem hypH3_bvpEnergy_of_h2'_two_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hp2 : 2 ≤ p.toReal) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) (hf_mono : MonotoneOn f (Set.Ici 0))
    {β r R : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : 0 < r) (hrR : r < R)
    (h1 : HypH1BVP p f β r R) (h2' : HypH2PrimeBVP p f β r R) :
    HypH3 (bvpEnergy p f) (bvpCone p) r R := by
  have hp_gt : 1 < p.toReal := one_lt_toReal_mult hp hp_top
  have hβ0 : 0 ≤ β := hβ.1.le
  have hβ1 : β < 1 / 2 := hβ.2.trans (by norm_num)
  have hR_pos : 0 < R := hr.trans hrR
  have hphi_pos : 0 < harnackPhi p β := harnackPhi_pos_of_mem_Ioo p ⟨hβ.1, hβ1⟩
  have hphi_lt : harnackPhi p β < 1 / 2 := harnackPhi_lt_half hp hp_top ⟨hβ.1, hβ1⟩
  have ha_le : r * harnackPhi p β ≤ R := by nlinarith
  let m₀ : ℝ := sInf (deriv f '' Set.Icc (r * harnackPhi p β) R)
  have hPsi_pos : 0 < harnackPhiSqIntegral p β := harnackPhiSqIntegral_pos hp hp_top hβ0 hβ1
  obtain ⟨hf_c1, hm₀_gt⟩ := (hypH2PrimeBVP_iff p).mp h2'
  change (p.toReal - 1) * R ^ (p.toReal - 2) / (2 * harnackPhiSqIntegral p β) < m₀ at hm₀_gt
  have hm₀_pos : 0 < m₀ := by
    have hlow : 0 < (p.toReal - 1) * R ^ (p.toReal - 2) / (2 * harnackPhiSqIntegral p β) :=
      div_pos (mul_pos (sub_pos.mpr hp_gt) (Real.rpow_pos_of_pos hR_pos _)) (by linarith)
    linarith
  have hm₀_le : ∀ s ∈ Set.Icc (r * harnackPhi p β) R, m₀ ≤ deriv f s := fun s hs ↦ by
    have hcont_df : Continuous (deriv f) :=
      (hf_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact csInf_le (isCompact_Icc.image hcont_df).bddBelow ⟨s, hs, rfl⟩
  rw [hypH3_iff]
  intro u hu
  obtain ⟨hu_cone, hu_ne⟩ := hu
  rw [Set.mem_singleton_iff] at hu_ne
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let w := ‖u‖⁻¹ • u
  have hw_cone : w ∈ bvpCone p := (isProperConvexCone_bvpCone p).smul_mem (inv_nonneg.mpr hu_pos.le)
    hu_cone
  obtain ⟨hw_nn, hw_mono, hw_symm, hw_har⟩ := mem_bvpCone_iff.mp hw_cone
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  let hTilde : ℝ → ℝ := fun γ ↦ γ ^ (p.toReal - 1) - ∫ t in (0 : ℝ)..1,
    f (γ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
      d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)
  have hrel : ∀ σ : ℝ, 0 ≤ σ → deriv (rayEnergy (bvpEnergy p f) u) σ =
      ‖u‖ * hTilde (σ * ‖u‖) := fun σ hσ ↦
    deriv_rayEnergy_bvpEnergy_factor hp hp_top hf_cont hu_ne hσ
  have hr_pos : 0 < hTilde r := by
    have hdrv := deriv_rayEnergy_bvpEnergy_r_pos hp hp_top hf_cont hf_nonneg hf_mono hr h1
      hu_cone hu_ne
    rw [hrel (r / ‖u‖) (div_nonneg hr.le hu_pos.le), div_mul_cancel₀ _ hu_pos.ne'] at hdrv
    exact (mul_pos_iff_of_pos_left hu_pos).mp hdrv
  have hR_neg : hTilde R < 0 := by
    have hdrv := deriv_rayEnergy_bvpEnergy_R_neg hp hp_top hf_cont hf_nonneg hf_mono hβ0 hβ1
      hR_pos h1 hu_cone hu_ne
    rw [hrel (R / ‖u‖) (div_nonneg hR_pos.le hu_pos.le), div_mul_cancel₀ _ hu_pos.ne'] at hdrv
    exact (mul_neg_iff.mp hdrv).elim (fun h ↦ h.2) (fun h ↦ False.elim (lt_asymm h.1 hu_pos))
  have hcont : ContinuousOn hTilde (Set.Icc r R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g_param : Set.Icc r R → ℝ → ℝ := fun γ t ↦
      f (γ.1 * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
        d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)
    have hunc : Continuous (Function.uncurry g_param) := by
      have hw_c : Continuous (fun t : ℝ ↦ d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) :=
        (d1p0RepL p w).continuous.comp (continuous_projIcc (h := zero_le_one))
      exact (hf_cont.comp ((continuous_subtype_val.comp continuous_fst).mul
        (hw_c.comp continuous_snd))).mul (hw_c.comp continuous_snd)
    have hint_c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := (0 : ℝ)) hunc (continuous_const (y := (1 : ℝ)))
    have hpow_c : Continuous (fun γ : Set.Icc r R ↦ γ.1 ^ (p.toReal - 1)) :=
      continuous_subtype_val.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp_gt).le
    exact hpow_c.sub hint_c
  have hanti : StrictAntiOn hTilde (Set.Icc r R) := by
    intro γ₁ hγ₁ γ₂ hγ₂ hlt
    have hγ₁_pos : 0 < γ₁ := hr.trans_le hγ₁.1
    have hγ₂_pos : 0 < γ₂ := hr.trans_le (hγ₁.1.trans hlt.le)
    obtain ⟨ξ, ⟨hξ₁, hξ₂⟩, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (p.toReal - 1))
      (fun x : ℝ ↦ (p.toReal - 1) * x ^ (p.toReal - 2)) hlt
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (sub_pos.mpr hp_gt).le)
      fun x hx ↦ by
        have hx_pos : 0 < x := hγ₁_pos.trans hx.1
        have hd := (hasDerivAt_id x).rpow_const (p := p.toReal - 1) (Or.inl hx_pos.ne')
        refine hd.congr_deriv ?_
        have hexp : p.toReal - 1 - 1 = p.toReal - 2 := by ring
        rw [hexp, one_mul]; rfl
    have hξ_pos : 0 < ξ := hγ₁_pos.trans hξ₁
    have hξ_le : ξ ≤ R := hξ₂.le.trans hγ₂.2
    have hlhs_le : γ₂ ^ (p.toReal - 1) - γ₁ ^ (p.toReal - 1) ≤
        (p.toReal - 1) * R ^ (p.toReal - 2) * (γ₂ - γ₁) := by
      have hpow_le : ξ ^ (p.toReal - 2) ≤ R ^ (p.toReal - 2) :=
        Real.rpow_le_rpow hξ_pos.le hξ_le (sub_nonneg.mpr hp2)
      have hdiff_eq : γ₂ ^ (p.toReal - 1) - γ₁ ^ (p.toReal - 1) =
          (p.toReal - 1) * ξ ^ (p.toReal - 2) * (γ₂ - γ₁) := by
        rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hξ_eq
        exact hξ_eq.symm
      rw [hdiff_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (sub_pos.mpr hp_gt).le)
        (sub_pos.mpr hlt).le
    let F_diff : ℝ → ℝ := fun t ↦
      (f (γ₂ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) -
        f (γ₁ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t))) *
          d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)
    have hFd_cont : Continuous F_diff := by
      have hw_c := (d1p0RepL p w).continuous.comp (continuous_projIcc (h := zero_le_one))
      exact ((hf_cont.comp (continuous_const.mul hw_c)).sub
        (hf_cont.comp (continuous_const.mul hw_c))).mul hw_c
    have hFd_nn : ∀ t : ℝ, 0 ≤ F_diff t := fun t ↦ by
      have hwt_nn : 0 ≤ d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) := hw_nn _
      exact mul_nonneg (sub_nonneg.mpr (hf_mono (mul_nonneg hγ₁_pos.le hwt_nn)
        (mul_nonneg hγ₂_pos.le hwt_nn) (mul_le_mul_of_nonneg_right hlt.le hwt_nn))) hwt_nn
    have hFd_symm : ∀ t ∈ Set.Icc (0 : ℝ) 1, F_diff (1 - t) = F_diff t := fun t ht ↦ by
      have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hproj1 : Set.projIcc 0 1 zero_le_one (1 - t) =
          ⟨1 - (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1).1, sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ := by
        ext; simp [Set.projIcc_of_mem zero_le_one h1t]
      have hproj0 : Set.projIcc 0 1 zero_le_one t = ⟨t, ht⟩ := by
        ext; simp [Set.projIcc_of_mem zero_le_one ht]
      dsimp only [F_diff]
      rw [hproj1, hproj0, hw_symm ⟨t, ht⟩]
    have hFd_eq : ∫ t in (0 : ℝ)..1, F_diff t = 2 * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), F_diff t := by
      have hhalf_d : ∫ t in (1 / 2 : ℝ)..1, F_diff t =
          ∫ t in (0 : ℝ)..(1 / 2 : ℝ), F_diff t := by
        have hcongr : ∫ t in (1 / 2 : ℝ)..1, F_diff t =
            ∫ t in (1 / 2 : ℝ)..1, F_diff (1 - t) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
          exact (hFd_symm t ⟨by linarith [ht.1], ht.2⟩).symm
        rw [hcongr, intervalIntegral.integral_comp_sub_left F_diff (1 : ℝ)]
        norm_num
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hFd_cont.intervalIntegrable 0 (1 / 2) (μ := volume))
        (hFd_cont.intervalIntegrable (1 / 2) 1 (μ := volume)), hhalf_d]
      ring
    have hFd_β : ∫ t in β..(1 / 2 : ℝ), F_diff t ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), F_diff t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hFd_cont.intervalIntegrable 0 β (μ := volume))
        (hFd_cont.intervalIntegrable β (1 / 2) (μ := volume))]
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..β, F_diff t :=
        intervalIntegral.integral_nonneg hβ0 fun t _ ↦ hFd_nn t
      linarith
    have hlow_int : m₀ * (γ₂ - γ₁) * harnackPhiSqIntegral p β ≤
        ∫ t in β..(1 / 2 : ℝ), F_diff t := by
      rw [harnackPhiSqIntegral_def, ← intervalIntegral.integral_const_mul (m₀ * (γ₂ - γ₁))]
      refine intervalIntegral.integral_mono_on hβ1.le
        ((continuous_const.mul ((continuous_harnackPhi hp hp_top).pow 2)).intervalIntegrable
          β (1 / 2) (μ := volume))
        (hFd_cont.intervalIntegrable β (1 / 2) (μ := volume)) fun t ht ↦ ?_
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ0.trans ht.1, ht.2.trans (by norm_num)⟩
      have hβ_icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ0, hβ1.le.trans (by norm_num)⟩
      have hproj : Set.projIcc 0 1 zero_le_one t = ⟨t, ht_icc⟩ := by
        ext; simp [Set.projIcc_of_mem zero_le_one ht_icc]
      have hw_ge_β : harnackPhi p β ≤ d1p0RepL p w ⟨t, ht_icc⟩ := by
        have h1' := hw_har ⟨β, hβ_icc⟩ hβ1.le
        have h2'' := hw_mono ⟨β, hβ_icc⟩ ⟨t, ht_icc⟩ hβ1.le ht.2 ht.1
        nlinarith
      have hw_ge_t : harnackPhi p t ≤ d1p0RepL p w ⟨t, ht_icc⟩ := by
        have h1' := hw_har ⟨t, ht_icc⟩ ht.2
        nlinarith
      have hw_le_one : d1p0RepL p w ⟨t, ht_icc⟩ ≤ 1 := by
        have h1' := (le_abs_self _).trans (abs_d1p0RepL_le_norm w ⟨t, ht_icc⟩)
        linarith
      have hwt_pos : 0 < d1p0RepL p w ⟨t, ht_icc⟩ := hphi_pos.trans_le hw_ge_β
      have hx₁_mem : r * harnackPhi p β ≤ γ₁ * d1p0RepL p w ⟨t, ht_icc⟩ :=
        mul_le_mul hγ₁.1 hw_ge_β hphi_pos.le hγ₁_pos.le
      have hx₂_mem : γ₂ * d1p0RepL p w ⟨t, ht_icc⟩ ≤ R := by nlinarith [hγ₂.2]
      have hlt_x : γ₁ * d1p0RepL p w ⟨t, ht_icc⟩ < γ₂ * d1p0RepL p w ⟨t, ht_icc⟩ :=
        mul_lt_mul_of_pos_right hlt hwt_pos
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt_x
        hf_cont.continuousOn fun x _ ↦ (hf_c1.differentiable one_ne_zero x).hasDerivAt
      have hc_icc : c ∈ Set.Icc (r * harnackPhi p β) R :=
        ⟨hx₁_mem.trans hc_mem.1.le, hc_mem.2.le.trans hx₂_mem⟩
      have hmc : m₀ ≤ deriv f c := hm₀_le c hc_icc
      have hdiff_f : f (γ₂ * d1p0RepL p w ⟨t, ht_icc⟩) - f (γ₁ * d1p0RepL p w ⟨t, ht_icc⟩) =
          deriv f c * (γ₂ - γ₁) * d1p0RepL p w ⟨t, ht_icc⟩ := by
        rw [eq_div_iff (sub_pos.mpr hlt_x).ne'] at hc_eq
        linarith
      have hphi_sq : (harnackPhi p t) ^ 2 ≤ d1p0RepL p w ⟨t, ht_icc⟩ ^ 2 :=
        pow_le_pow_left₀ (harnackPhi_nonneg_of_mem_Icc p ⟨hβ0.trans ht.1, ht.2⟩) hw_ge_t 2
      dsimp only [F_diff]
      rw [hproj, hdiff_f]
      have hrhs_eq : deriv f c * (γ₂ - γ₁) * d1p0RepL p w ⟨t, ht_icc⟩ * d1p0RepL p w ⟨t, ht_icc⟩ =
          deriv f c * (γ₂ - γ₁) * d1p0RepL p w ⟨t, ht_icc⟩ ^ 2 := by ring
      rw [hrhs_eq]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hmc (sub_pos.mpr hlt).le) hphi_sq (sq_nonneg _)
        (mul_nonneg (hm₀_pos.le.trans hmc) (sub_pos.mpr hlt).le)
    have hmul_strict : (p.toReal - 1) * R ^ (p.toReal - 2) * (γ₂ - γ₁) <
        2 * (m₀ * (γ₂ - γ₁) * harnackPhiSqIntegral p β) := by
      have hdiv := (div_lt_iff₀ (by linarith : 0 < 2 * harnackPhiSqIntegral p β)).mp hm₀_gt
      have h1' := mul_lt_mul_of_pos_right hdiv (sub_pos.mpr hlt)
      linarith
    have hi2 : IntervalIntegrable (fun t ↦
        f (γ₂ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
          d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) volume 0 1 := by
      have hw_c := (d1p0RepL p w).continuous.comp (continuous_projIcc (h := zero_le_one))
      exact ((hf_cont.comp (continuous_const.mul hw_c)).mul hw_c).intervalIntegrable 0 1
        (μ := volume)
    have hi1 : IntervalIntegrable (fun t ↦
        f (γ₁ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
          d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) volume 0 1 := by
      have hw_c := (d1p0RepL p w).continuous.comp (continuous_projIcc (h := zero_le_one))
      exact ((hf_cont.comp (continuous_const.mul hw_c)).mul hw_c).intervalIntegrable 0 1
        (μ := volume)
    have hint_sub : (∫ t in (0 : ℝ)..1, f (γ₂ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
          d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) -
        (∫ t in (0 : ℝ)..1, f (γ₁ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
          d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) =
        ∫ t in (0 : ℝ)..1, F_diff t := by
      rw [← intervalIntegral.integral_sub hi2 hi1]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [F_diff]; ring
    dsimp only [hTilde]
    linarith
  obtain ⟨γ₀, hγ₀_mem, hγ₀_eq⟩ := intermediate_value_Icc' hrR.le hcont ⟨hR_neg.le, hr_pos.le⟩
  have hγ₀_oo : γ₀ ∈ Set.Ioo r R := by
    refine ⟨lt_of_le_of_ne hγ₀_mem.1 fun heq ↦ ?_, lt_of_le_of_ne hγ₀_mem.2 fun heq ↦ ?_⟩
    · rw [heq, hγ₀_eq] at hr_pos; exact lt_irrefl 0 hr_pos
    · rw [← heq, hγ₀_eq] at hR_neg; exact lt_irrefl 0 hR_neg
  refine ⟨γ₀ / ‖u‖, ⟨div_lt_div_of_pos_right hγ₀_oo.1 hu_pos,
    div_lt_div_of_pos_right hγ₀_oo.2 hu_pos⟩, ?_, ?_, ?_⟩
  · rw [hrel (γ₀ / ‖u‖) (div_pos (hr.trans hγ₀_oo.1) hu_pos).le, div_mul_cancel₀ _ hu_pos.ne',
      hγ₀_eq, mul_zero]
  · intro σ hσ
    have hσ_pos : 0 < σ := lt_of_lt_of_le (div_pos hr hu_pos) hσ.1
    have hσ_mem : σ * ‖u‖ ∈ Set.Icc r R :=
      ⟨(div_le_iff₀ hu_pos).mp hσ.1,
        (le_div_iff₀ hu_pos).mp (hσ.2.le.trans (div_le_div_of_nonneg_right hγ₀_oo.2.le hu_pos.le))⟩
    have hσ_lt : σ * ‖u‖ < γ₀ := (lt_div_iff₀ hu_pos).mp hσ.2
    have hh_pos : 0 < hTilde (σ * ‖u‖) := hγ₀_eq ▸ hanti hσ_mem hγ₀_mem hσ_lt
    rw [hrel σ hσ_pos.le]
    exact mul_pos hu_pos hh_pos
  · intro σ hσ
    have hσ_pos : 0 < σ := (div_pos (hr.trans hγ₀_oo.1) hu_pos).trans hσ.1
    have hσ_mem : σ * ‖u‖ ∈ Set.Icc r R :=
      ⟨(div_le_iff₀ hu_pos).mp (hσ.1.le.trans' (div_le_div_of_nonneg_right hγ₀_oo.1.le hu_pos.le)),
        (le_div_iff₀ hu_pos).mp hσ.2⟩
    have hγ₀_lt : γ₀ < σ * ‖u‖ := (div_lt_iff₀ hu_pos).mp hσ.1
    have hh_neg : hTilde (σ * ‖u‖) < 0 := hγ₀_eq ▸ hanti hγ₀_mem hσ_mem hγ₀_lt
    rw [hrel σ hσ_pos.le]
    exact mul_neg_of_pos_of_neg hu_pos hh_neg

/-- Proof of the `(h1) + (h2')` existence theorem in the regime `2 ≤ p.toReal` via
`theorem_t1_strict_norm`, under standard Lean axioms. -/
theorem theorem_pa2_of_two_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hp2 : 2 ≤ p.toReal) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) (hf_mono : MonotoneOn f (Set.Ici 0))
    {β r R : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : 0 < r) (hrR : r < R)
    (h1 : HypH1BVP p f β r R) (h2' : HypH2PrimeBVP p f β r R) :
    ∃ u ∈ bvpCone p, r < ‖u‖ ∧ ‖u‖ < R ∧ IsWeakBVPSol hp hp_top hf_cont u := by
  let : UniformConvexSpace (TauCeti.D1p0 volume unitIntervalOpen p) :=
    uniformConvexSpace_d1p0 hp hp_top
  have hβ0 : 0 ≤ β := hβ.1.le
  have hβ1 : β < 1 / 2 := hβ.2.trans (by norm_num)
  have hK : IsProperConvexCone (bvpCone p) := isProperConvexCone_bvpCone p
  have hK_ne := bvpCone_nondegenerate hp hp_top
  have hH1 : HypH1 (@nehariFixedPointOp (TauCeti.D1p0 volume unitIntervalOpen p) _ _
      (fun t : ℝ ↦ t ^ (p.toReal - 1)) (d1p0_isNormalizationFn hp hp_top)
      (surjective_inclusionInDoubleDual_d1p0 hp hp_top)
      (uniformConvexSpace_d1p0 hp hp_top).toIsLocallyUniformlyConvex
      (d1p0_dualitySetPhi_subsingleton hp hp_top) (bvpEnergy p f)) (bvpCone p) := by
    rw [← bvpSolutionOp_eq_nehariFixedPointOp hp hp_top hf_cont]
    exact hypH1_bvpSolutionOp hp hp_top hf_cont hf_nonneg hf_mono
  have hH3 : HypH3 (bvpEnergy p f) (bvpCone p) r R :=
    hypH3_bvpEnergy_of_h2'_two_le hp hp_top hp2 hf_cont hf_nonneg hf_mono hβ hr hrR h1 h2'
  have hne : (nehariConeAnnulus (bvpEnergy p f) (bvpCone p) r R).Nonempty :=
    nonempty_nehariConeAnnulus (contDiff_bvpEnergy hp hp_top hf_cont).differentiable_one
      hK hK_ne hr.le hH3
  have hf_pos : 0 < f (r * harnackPhi p β) := h2'.pos_at_r_mul_phi hp hp_top hf_nonneg hβ hr hrR
  have hH2 : HypH2 (@nehariFixedPointOp (TauCeti.D1p0 volume unitIntervalOpen p) _ _
      (fun t : ℝ ↦ t ^ (p.toReal - 1)) (d1p0_isNormalizationFn hp hp_top)
      (surjective_inclusionInDoubleDual_d1p0 hp hp_top)
      (uniformConvexSpace_d1p0 hp hp_top).toIsLocallyUniformlyConvex
      (d1p0_dualitySetPhi_subsingleton hp hp_top) (bvpEnergy p f)) (bvpEnergy p f)
      (bvpCone p) r R := by
    rw [← bvpSolutionOp_eq_nehariFixedPointOp hp hp_top hf_cont]
    exact hypH2_bvpSolutionOp_of_pos hp hp_top hf_cont hf_nonneg hf_mono hβ0 hβ1 hr hf_pos hne
  obtain ⟨u, hu_ann, hlo, hhi, hcrit⟩ := theorem_t1_strict_norm
    (d1p0_isNormalizationFn hp hp_top) (surjective_inclusionInDoubleDual_d1p0 hp hp_top)
    (d1p0_dualitySetPhi_subsingleton hp hp_top) (contDiff_bvpEnergy hp hp_top hf_cont)
    hK hK_ne hr hrR hH1 hH2 hH3
  rw [mem_coneAnnulus_iff] at hu_ann
  exact ⟨u, hu_ann.1, hlo, hhi, (isWeakBVPSol_iff_fderiv_bvpEnergy_eq_zero hp hp_top hf_cont).mpr
    hcrit⟩

/-- Mutual incompatibility of `(h1)` and `(h2')` in the superquadratic regime `2 ≤ p`: using
`tentD1p0` gives `1 / c_p ≤ 2 (p + 1)`, while `(h2')` and `Ψ < 1/24` give
`9 (p - 1) < f(r) / r^(p-1)`, contradicting `f(r) / r^(p-1) < 1 / c_p`, under standard Lean axioms.
-/
theorem not_hypH1BVP_and_hypH2PrimeBVP_of_two_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (hp2 : 2 ≤ p.toReal) {f : ℝ → ℝ} (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    {β r R : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : 0 < r) (hrR : r < R) :
    ¬ (HypH1BVP p f β r R ∧ HypH2PrimeBVP p f β r R) := by
  rintro ⟨h1, h2'⟩
  obtain ⟨h1_lo, _⟩ := (hypH1BVP_iff p).mp h1
  obtain ⟨hf_c1, _⟩ := (hypH2PrimeBVP_iff p).mp h2'
  have hp_gt : 1 < p.toReal := one_lt_toReal_mult hp hp_top
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  have hβ0 : 0 < β := hβ.1
  have hβ1 : β < 1 / 2 := hβ.2.trans (by norm_num)
  have hval_tent : ‖d1p0ValueL p (tentD1p0 p hp_top)‖ ^ p.toReal =
      (1 / 2 : ℝ) ^ p.toReal / (p.toReal + 1) := by
    let u := tentD1p0 p hp_top
    have hp0 : p ≠ 0 := p_ne_zero_mult
    have hpow := MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (d1p0ValueL p u)
    rw [← hpow]
    have hae :
        (fun t ↦ ‖d1p0ValueL p u t‖ ^ p.toReal) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
          fun t ↦ (min t (1 - t)) ^ p.toReal := by
      have hmem : ∀ᵐ t ∂volume.restrict (unitIntervalOpen : Set ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [coe_unitIntervalOpen]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [d1p0ValueL_ae_eq_d1p0RepL u, hmem] with t ht hm
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hm
      have hproj : Set.projIcc 0 1 zero_le_one t = ⟨t, ht_icc⟩ := by
        ext; simp [Set.projIcc_of_mem zero_le_one ht_icc]
      rw [ht, hproj, d1p0RepL_tentD1p0 hp_top,
        Real.norm_of_nonneg (le_min hm.1.le (by linarith [hm.2]))]
    rw [integral_congr_ae hae, coe_unitIntervalOpen, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hcont_m : Continuous (fun t : ℝ ↦ (min t (1 - t)) ^ p.toReal) :=
      (continuous_id.min (continuous_const.sub continuous_id)).rpow_const fun _ ↦ Or.inr hp_pos.le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_m.intervalIntegrable 0 (1 / 2) (μ := volume))
      (hcont_m.intervalIntegrable (1 / 2) 1 (μ := volume))
    rw [← hsplit]
    have hleft : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (min t (1 - t)) ^ p.toReal =
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t ^ p.toReal := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      rw [min_eq_left (by linarith [ht.2])]
    have hright : ∫ t in (1 / 2 : ℝ)..1, (min t (1 - t)) ^ p.toReal =
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t ^ p.toReal := by
      have h1' : ∫ t in (1 / 2 : ℝ)..1, (min t (1 - t)) ^ p.toReal =
          ∫ t in (1 / 2 : ℝ)..1, (1 - t) ^ p.toReal := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
        rw [min_eq_right (by linarith [ht.1])]
      rw [h1', intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ p.toReal) (1 : ℝ)]
      norm_num
    have hpow_int : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t ^ p.toReal =
        (1 / 2 : ℝ) ^ (p.toReal + 1) / (p.toReal + 1) := by
      have hint_t : IntervalIntegrable (fun t : ℝ ↦ t ^ p.toReal) volume 0 (1 / 2) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).intervalIntegrable 0 (1 / 2)
          (μ := volume)
      have hev : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun t : ℝ ↦ t ^ (p.toReal + 1) / (p.toReal + 1)) (x ^ p.toReal) x :=
        fun x _ ↦ by
          have hd := (Real.hasDerivAt_rpow_const (x := x) (p := p.toReal + 1)
            (Or.inr (by linarith))).div_const (p.toReal + 1)
          refine hd.congr_deriv ?_
          rw [add_sub_cancel_right]
          field_simp [(by linarith : p.toReal + 1 ≠ 0)]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hev hint_t,
        Real.zero_rpow (by linarith), zero_div, sub_zero]
    rw [hleft, hright, hpow_int]
    have hpow2 : (1 / 2 : ℝ) ^ (p.toReal + 1) = (1 / 2 : ℝ) ^ p.toReal * (1 / 2 : ℝ) :=
      Real.rpow_add_one (by norm_num) _
    rw [hpow2]
    ring
  have hlam_le : sobolevEigenvalue p ≤ (2 : ℝ) ^ p.toReal * (p.toReal + 1) := by
    have hbdd : BddBelow {q : ℝ | ∃ v : TauCeti.D1p0 volume unitIntervalOpen p,
        v ≠ 0 ∧ q = ‖v‖ ^ p.toReal / ‖d1p0ValueL p v‖ ^ p.toReal} :=
      ⟨0, by rintro _ ⟨v, _, rfl⟩; positivity⟩
    have hcs := csInf_le hbdd ⟨tentD1p0 p hp_top, tentD1p0_ne_zero hp_top, rfl⟩
    rw [← sobolevEigenvalue_def] at hcs
    rw [norm_tentD1p0 hp_top, Real.one_rpow, hval_tent] at hcs
    have h2p : (1 / 2 : ℝ) ^ p.toReal = ((2 : ℝ) ^ p.toReal)⁻¹ := by
      rw [one_div, Real.inv_rpow zero_le_two]
    rw [h2p, div_div_eq_mul_div, one_mul, div_inv_eq_mul, mul_comm (p.toReal + 1)] at hcs
    exact hcs
  have hcp_ge : (1 / 2 : ℝ) * (p.toReal + 1)⁻¹ ≤ sobolevConst p := by
    have hexp_neg : -(1 / p.toReal) ≤ 0 := by rw [neg_nonpos]; positivity
    have hmono := Real.rpow_le_rpow_of_nonpos (sobolevEigenvalue_pos hp_top) hlam_le hexp_neg
    rw [← sobolevConst_def, Real.mul_rpow (by positivity) (by positivity)] at hmono
    have h2_eval : ((2 : ℝ) ^ p.toReal) ^ (-(1 / p.toReal)) = 1 / 2 := by
      rw [Real.rpow_neg (by positivity), one_div, Real.rpow_rpow_inv zero_le_two hp_pos.ne']
      norm_num
    have hp1_le : (p.toReal + 1)⁻¹ ≤ (p.toReal + 1) ^ (-(1 / p.toReal)) := by
      rw [← Real.rpow_neg_one (p.toReal + 1)]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have h1div : 1 / p.toReal ≤ 1 := (div_le_one hp_pos).mpr hp_gt.le
      linarith
    rw [h2_eval] at hmono
    nlinarith
  have hinv_cp : 1 / sobolevConst p ≤ 2 * (p.toReal + 1) := by
    have hcp_pos : 0 < sobolevConst p := sobolevConst_pos hp_top
    rw [div_le_iff₀ hcp_pos]
    have hmul := mul_le_mul_of_nonneg_left hcp_ge (by positivity : (0 : ℝ) ≤ 2 * (p.toReal + 1))
    have heq : 2 * (p.toReal + 1) * ((1 / 2 : ℝ) * (p.toReal + 1)⁻¹) = 1 := by
      field_simp [(by linarith : p.toReal + 1 ≠ 0)]
    linarith
  have hphi_pos : 0 < harnackPhi p β := harnackPhi_pos_of_mem_Ioo p ⟨hβ.1, hβ1⟩
  have hphi_le : harnackPhi p β ≤ β := harnackPhi_le_self hp hp_top ⟨hβ0.le, hβ1.le⟩
  let a : ℝ := r * harnackPhi p β
  have ha_pos : 0 < a := mul_pos hr hphi_pos
  have ha_lt_r : a < r := by
    have hphi_lt : harnackPhi p β < 1 / 4 := hphi_le.trans_lt hβ.2
    dsimp only [a]; nlinarith
  have har_diff : (3 / 4 : ℝ) * r < r - a := by
    have hphi_lt : harnackPhi p β < 1 / 4 := hphi_le.trans_lt hβ.2
    dsimp only [a]; nlinarith
  have hPsi_lt : harnackPhiSqIntegral p β < 1 / 24 := harnackPhiSqIntegral_lt hp hp_top hβ0 hβ1.le
  have hPsi_pos : 0 < harnackPhiSqIntegral p β := harnackPhiSqIntegral_pos hp hp_top hβ0.le hβ1
  have hrR_pow : r ^ (p.toReal - 2) ≤ R ^ (p.toReal - 2) :=
    Real.rpow_le_rpow hr.le hrR.le (sub_nonneg.mpr hp2)
  have hlow_df : ∀ s ∈ Set.Icc a r, 12 * (p.toReal - 1) * r ^ (p.toReal - 2) < deriv f s := by
    intro s hs
    have hs_icc : s ∈ Set.Icc a R := ⟨hs.1, hs.2.trans hrR.le⟩
    have hderiv := h2'.lt_deriv (ha_lt_r.le.trans hrR.le) hs_icc
    have h12 : 12 * (p.toReal - 1) * r ^ (p.toReal - 2) <
        (p.toReal - 1) * R ^ (p.toReal - 2) / (2 * harnackPhiSqIntegral p β) := by
      rw [lt_div_iff₀ (by linarith)]
      have hprod : 12 * (2 * harnackPhiSqIntegral p β) < 1 := by linarith
      have hnum_pos : 0 < (p.toReal - 1) * r ^ (p.toReal - 2) :=
        mul_pos (sub_pos.mpr hp_gt) (Real.rpow_pos_of_pos hr _)
      calc
        12 * (p.toReal - 1) * r ^ (p.toReal - 2) * (2 * harnackPhiSqIntegral p β)
            = (12 * (2 * harnackPhiSqIntegral p β)) * ((p.toReal - 1) * r ^ (p.toReal - 2)) := by
              ring
        _ < 1 * ((p.toReal - 1) * r ^ (p.toReal - 2)) :=
            mul_lt_mul_of_pos_right hprod hnum_pos
        _ ≤ (p.toReal - 1) * R ^ (p.toReal - 2) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hrR_pow (sub_pos.mpr hp_gt).le
    linarith
  have hf_diff_ge : (r - a) * (12 * (p.toReal - 1) * r ^ (p.toReal - 2)) ≤ f r - f a := by
    have hcont_df : Continuous (deriv f) :=
      (hf_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hint_df : IntervalIntegrable (deriv f) volume a r :=
      hcont_df.intervalIntegrable a r (μ := volume)
    have hftc : ∫ s in a..r, deriv f s = f r - f a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hf_c1.differentiable one_ne_zero x).hasDerivAt) hint_df
    have hmono := intervalIntegral.integral_mono_on ha_lt_r.le
      (continuous_const.intervalIntegrable a r (μ := volume)) hint_df
      fun s hs ↦ (hlow_df s hs).le
    rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
    exact hmono
  have hfr_gt : 9 * (p.toReal - 1) < f r / r ^ (p.toReal - 1) := by
    have hfa_nn : 0 ≤ f a := hf_nonneg a ha_pos.le
    have hmul_pos : 0 < 12 * (p.toReal - 1) * r ^ (p.toReal - 2) :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr hp_gt)) (Real.rpow_pos_of_pos hr _)
    have h9 : 9 * (p.toReal - 1) * r ^ (p.toReal - 1) < f r := by
      have hrp : r * r ^ (p.toReal - 2) = r ^ (p.toReal - 1) := by
        have heq : p.toReal - 2 + 1 = p.toReal - 1 := by ring
        calc
          r * r ^ (p.toReal - 2) = r ^ (p.toReal - 2) * r := mul_comm _ _
          _ = r ^ (p.toReal - 2 + 1) := (Real.rpow_add_one hr.ne' _).symm
          _ = r ^ (p.toReal - 1) := by rw [heq]
      calc
        9 * (p.toReal - 1) * r ^ (p.toReal - 1)
            = (3 / 4 : ℝ) * r * (12 * (p.toReal - 1) * r ^ (p.toReal - 2)) := by
              calc
                9 * (p.toReal - 1) * r ^ (p.toReal - 1)
                    = 9 * (p.toReal - 1) * (r * r ^ (p.toReal - 2)) := by rw [hrp]
                _ = (3 / 4 : ℝ) * r * (12 * (p.toReal - 1) * r ^ (p.toReal - 2)) := by ring
        _ < (r - a) * (12 * (p.toReal - 1) * r ^ (p.toReal - 2)) :=
            mul_lt_mul_of_pos_right har_diff hmul_pos
        _ ≤ f r - f a := hf_diff_ge
        _ ≤ f r := by linarith
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos hr _)).mpr h9
  have h2_vs_9 : 2 * (p.toReal + 1) < 9 * (p.toReal - 1) := by linarith
  linarith [h1_lo]

private lemma isCompactAdmissibleMapHomotopyOn_cone {K : Type*} [TopologicalSpace K] [T2Space K]
    {H : ℝ → K → K} {V : Set K} (hV_open : IsOpen V)
    (hH_cont : ContinuousOn (fun p : ℝ × K ↦ H p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure V))
    (hH_comp : IsCompact (closure ((fun p : ℝ × K ↦ H p.1 p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ V))))
    (hH_no_front : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier V, H s x ≠ x) :
    Dynamics.IsCompactAdmissibleMapHomotopyOn H V := by
  refine ⟨hV_open, hH_cont.mono (Set.prod_mono_right subset_closure), hH_comp, ?_⟩
  let C : Set K := closure ((fun p : ℝ × K ↦ H p.1 p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ V))
  let K_cl : Set K := C ∩ closure V
  have hK_cl_comp : IsCompact K_cl := hH_comp.inter_right isClosed_closure
  let P : Set (ℝ × K) :=
    (Set.Icc (0 : ℝ) 1 ×ˢ K_cl) ∩ (fun p : ℝ × K ↦ (H p.1 p.2, p.2)) ⁻¹' diagonal K
  have hP_cont : ContinuousOn (fun p : ℝ × K ↦ (H p.1 p.2, p.2)) (Set.Icc (0 : ℝ) 1 ×ˢ K_cl) :=
    (hH_cont.mono (Set.prod_mono_right inter_subset_right)).prodMk continuousOn_snd
  have hP_closed : IsClosed P := hP_cont.preimage_isClosed_of_isClosed
    (isClosed_Icc.prod hK_cl_comp.isClosed) isClosed_diagonal
  have hP_comp : IsCompact P :=
    (isCompact_Icc.prod hK_cl_comp).of_isClosed_subset hP_closed inter_subset_left
  have hfix_eq : {x ∈ V | ∃ t ∈ Set.Icc (0 : ℝ) 1, H t x = x} = Prod.snd '' P := by
    ext x
    constructor
    · rintro ⟨hxV, t, ht, htx⟩
      have hxC : x ∈ C := subset_closure ⟨(t, x), ⟨ht, hxV⟩, htx⟩
      exact ⟨(t, x), ⟨⟨ht, hxC, subset_closure hxV⟩, htx⟩, rfl⟩
    · rintro ⟨⟨t, x'⟩, ⟨⟨ht, _, hx'_cl⟩, htx⟩, rfl⟩
      change H t x' = x' at htx
      have hx'_V : x' ∈ V := by
        by_contra hx'_notV
        have hx'_front : x' ∈ frontier V := ⟨hx'_cl, by rwa [hV_open.interior_eq]⟩
        exact hH_no_front t ht x' hx'_front htx
      exact ⟨hx'_V, t, ht, htx⟩
  exact hfix_eq ▸ hP_comp.image continuous_snd

/-- Unconditional existence and conical localization under `(h1)` alone for all `1 < p < ∞`,
proved via Granas–Leray–Schauder fixed-point index additivity (`Dynamics.anrFixedPointIndex`) on
`V_r ⊆ V_R` in `↥(bvpCone p)`, under standard Lean axioms. -/
theorem theorem_pa2_of_h1 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {β r R : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hr : 0 < r) (hrR : r < R) (h1 : HypH1BVP p f β r R) :
    ∃ u ∈ bvpCone p, r < ‖u‖ ∧ ‖u‖ < R ∧ IsWeakBVPSol hp hp_top hf_cont u := by
  have hβ0 : 0 ≤ β := hβ.1.le
  have hβ1 : β < 1 / 2 := hβ.2.trans (by norm_num)
  have hR_pos : 0 < R := hr.trans hrR
  let K := bvpCone p
  have hK : IsProperConvexCone K := isProperConvexCone_bvpCone p
  have hAR : TopologicalSpace.IsAbsoluteRetractForMetrizable ↥K :=
    TopologicalSpace.isAbsoluteRetractForMetrizable_of_convex
      (E := TauCeti.D1p0 volume unitIntervalOpen p) ⟨0, hK.zero_mem⟩ hK.convex
  have hANR : TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable ↥K :=
    hAR.isAbsoluteNeighborhoodRetractForMetrizable
  let T := bvpSolutionOp (p := p) hp hp_top hf_cont
  have hT_cc := bvpSolutionOp_completelyContinuous hp hp_top hf_cont
  have hT_maps := bvpSolutionOp_mapsTo_bvpCone hp hp_top hf_cont hf_nonneg hf_mono
  let T_K : ↥K → ↥K := fun u ↦ ⟨T u.1, hT_maps u.2⟩
  have hTK_cont : Continuous T_K :=
    (hT_cc.continuous.comp continuous_subtype_val).subtype_mk _
  let V_r : Set ↥K := {u : ↥K | ‖u.1‖ < r}
  let V_R : Set ↥K := {u : ↥K | ‖u.1‖ < R}
  let U_shell : Set ↥K := {u : ↥K | r < ‖u.1‖ ∧ ‖u.1‖ < R}
  have hVr_open : IsOpen V_r :=
    isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  have hVR_open : IsOpen V_R :=
    isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  have hUs_open : IsOpen U_shell :=
    (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)).inter hVR_open
  have hVr_sub : V_r ⊆ V_R := fun _ hu ↦ lt_trans hu hrR
  have hUs_sub : U_shell ⊆ V_R := fun _ hu ↦ hu.2
  have hdisj : Disjoint V_r U_shell := Set.disjoint_left.mpr fun x h1' h2' ↦ by
    change ‖x.1‖ < r at h1'
    change r < ‖x.1‖ ∧ ‖x.1‖ < R at h2'
    linarith
  have hVr_zero : (⟨0, hK.zero_mem⟩ : ↥K) ∈ V_r := by simpa [V_r] using hr
  have hVr_front : ∀ u ∈ frontier V_r, ‖u.1‖ = r := fun u hu ↦ by
    have hle : u ∈ {x : ↥K | ‖x.1‖ ≤ r} :=
      closure_minimal (fun _ hx ↦ le_of_lt hx)
        (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const) hu.1
    have hnlt : ¬ ‖u.1‖ < r := by
      have := hu.2
      rwa [hVr_open.interior_eq] at this
    exact le_antisymm hle (not_lt.mp hnlt)
  have hVR_front : ∀ u ∈ frontier V_R, ‖u.1‖ = R := fun u hu ↦ by
    have hle : u ∈ {x : ↥K | ‖x.1‖ ≤ R} :=
      closure_minimal (fun _ hx ↦ le_of_lt hx)
        (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const) hu.1
    have hnlt : ¬ ‖u.1‖ < R := by
      have := hu.2
      rwa [hVR_open.interior_eq] at this
    exact le_antisymm hle (not_lt.mp hnlt)
  have hVR_bdd : Bornology.IsBounded (((↑) : ↥K → TauCeti.D1p0 volume unitIntervalOpen p) '' V_R) :=
    (Metric.isBounded_ball (x := (0 : TauCeti.D1p0 volume unitIntervalOpen p)) (r := R)).subset
      (by
        rintro _ ⟨u, hu, rfl⟩
        change ‖u.1‖ < R at hu
        simpa [Metric.mem_ball, dist_zero_right] using hu)
  have hT_VR_comp : IsCompact (closure (T '' (((↑) : ↥K → _) '' V_R))) :=
    hT_cc.isCompact_closure_image hVR_bdd
  have hT_Vr_comp : IsCompact (closure (T '' (((↑) : ↥K → _) '' V_r))) :=
    hT_VR_comp.of_isClosed_subset isClosed_closure
      (closure_mono (image_mono (image_mono hVr_sub)))
  have isCompact_sub : ∀ {S : Set ↥K} {C : Set (TauCeti.D1p0 volume unitIntervalOpen p)},
      IsCompact C → (((↑) : ↥K → _) '' S) ⊆ C → IsCompact (closure S) := by
    intro S C hC hSC
    have hpre_closed : IsClosed (((↑) : ↥K → _) ⁻¹' C) :=
      hC.isClosed.preimage continuous_subtype_val
    have hpre_compact : IsCompact (((↑) : ↥K → _) ⁻¹' C) := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
      exact hC.inter_left hK.isClosed
    exact hpre_compact.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.image_subset_iff.mp hSC) hpre_closed)
  let H₁ : ℝ → ↥K → ↥K := fun s u ↦
    ⟨(max 0 s) • (T_K u).1, hK.smul_mem (le_max_left 0 s) (T_K u).2⟩
  have hH₁_cont : ContinuousOn (fun q : ℝ × ↥K ↦ H₁ q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure V_r) :=
    (((continuous_const.max continuous_fst).smul
      (continuous_subtype_val.comp (hTK_cont.comp continuous_snd))).subtype_mk _).continuousOn
  have hH₁_comp :
      IsCompact (closure ((fun q : ℝ × ↥K ↦ H₁ q.1 q.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ V_r))) := by
    let C₁ : Set (TauCeti.D1p0 volume unitIntervalOpen p) :=
      (fun q : ℝ × TauCeti.D1p0 volume unitIntervalOpen p ↦ q.1 • q.2) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ closure (T '' (((↑) : ↥K → _) '' V_r)))
    have hC₁ : IsCompact C₁ :=
      (isCompact_Icc.prod hT_Vr_comp).image (continuous_fst.smul continuous_snd)
    refine isCompact_sub hC₁ ?_
    rintro _ ⟨_, ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩, rfl⟩
    refine ⟨(s, T u.1), ⟨hs, subset_closure ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩⟩, ?_⟩
    simp [H₁, max_eq_right hs.1, T_K]
  have hH₁_no_front : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ frontier V_r, H₁ s u ≠ u := by
    intro s hs u hu_front hfix
    have hfix_val := congrArg Subtype.val hfix
    have hu_norm : ‖u.1‖ = r := hVr_front u hu_front
    have hTu_lt := norm_bvpSolutionOp_lt_of_norm_eq_r hp hp_top hf_cont hf_nonneg hf_mono hr h1
      u.2 hu_norm
    change ‖T u.1‖ < r at hTu_lt
    have hH1_norm : ‖(H₁ s u).1‖ = s * ‖T u.1‖ := by
      simp [H₁, T_K, max_eq_right hs.1, norm_smul, Real.norm_of_nonneg hs.1]
    have h1' : r = s * ‖T u.1‖ := by
      rw [hfix_val, hu_norm] at hH1_norm
      exact hH1_norm
    have h2' : s * ‖T u.1‖ ≤ 1 * ‖T u.1‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
    linarith
  have hH₁_adm := isCompactAdmissibleMapHomotopyOn_cone hVr_open hH₁_cont hH₁_comp hH₁_no_front
  have hidx_Vr : Dynamics.anrFixedPointIndex T_K V_r = 1 := by
    have heq0 : Set.EqOn (H₁ 0) (fun _ ↦ (⟨0, hK.zero_mem⟩ : ↥K)) V_r := fun _ _ ↦
      Subtype.ext (by simp [H₁])
    have heq1 : H₁ 1 = T_K := by funext u; exact Subtype.ext (by simp [H₁, T_K])
    rw [← heq1, ← Dynamics.anrFixedPointIndex_homotopy hANR hH₁_adm,
      Dynamics.anrFixedPointIndex_congr_eqOn heq0,
      Dynamics.anrFixedPointIndex_const_of_mem hANR hVr_open hVr_zero]
  let e₀ : ↥K := ⟨tentD1p0 p hp_top, tentD1p0_mem_bvpCone hp hp_top⟩
  have he₀_norm : ‖e₀.1‖ = 1 := norm_tentD1p0 hp_top
  let H₂ : ℝ → ↥K → ↥K := fun s u ↦
    ⟨(T_K u).1 + ((max 0 s) * (R + 1)) • e₀.1,
      hK.add_mem (T_K u).2 (hK.smul_mem (mul_nonneg (le_max_left 0 s) (by positivity)) e₀.2)⟩
  have hH₂_cont : ContinuousOn (fun q : ℝ × ↥K ↦ H₂ q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure V_R) :=
    (((continuous_subtype_val.comp (hTK_cont.comp continuous_snd)).add
      (((continuous_const.max continuous_fst).mul continuous_const).smul
        continuous_const)).subtype_mk _).continuousOn
  have hH₂_comp :
      IsCompact (closure ((fun q : ℝ × ↥K ↦ H₂ q.1 q.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ V_R))) := by
    let C₂ : Set (TauCeti.D1p0 volume unitIntervalOpen p) :=
      (fun q : ℝ × TauCeti.D1p0 volume unitIntervalOpen p ↦ q.2 + (q.1 * (R + 1)) • e₀.1) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ closure (T '' (((↑) : ↥K → _) '' V_R)))
    have hC₂ : IsCompact C₂ :=
      (isCompact_Icc.prod hT_VR_comp).image
        (continuous_snd.add ((continuous_fst.mul continuous_const).smul continuous_const))
    refine isCompact_sub hC₂ ?_
    rintro _ ⟨_, ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩, rfl⟩
    refine ⟨(s, T u.1), ⟨hs, subset_closure ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩⟩, ?_⟩
    simp [H₂, max_eq_right hs.1, T_K]
  have hH₂_no_front : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ frontier V_R, H₂ s u ≠ u := by
    intro s hs u hu_front hfix
    have hfix_val := congrArg Subtype.val hfix
    have hu_norm : ‖u.1‖ = R := hVR_front u hu_front
    have hTu_gt := lt_norm_bvpSolutionOp_of_norm_eq_R hp hp_top hf_cont hf_nonneg hf_mono
      hβ0 hβ1 hR_pos h1 u.2 hu_norm
    change R < ‖(T_K u).1‖ at hTu_gt
    have he_mem : ((max 0 s * (R + 1)) • e₀.1) ∈ bvpCone p :=
      hK.smul_mem (mul_nonneg (le_max_left 0 s) (by positivity)) e₀.2
    have hcone_le := norm_le_norm_add_of_mem_bvpCone hp hp_top (T_K u).2 he_mem
    have hH2_eq : ‖u.1‖ = ‖(H₂ s u).1‖ := congrArg norm hfix_val.symm
    change ‖u.1‖ = ‖(T_K u).1 + ((max 0 s) * (R + 1)) • e₀.1‖ at hH2_eq
    linarith
  have hH₂_adm := isCompactAdmissibleMapHomotopyOn_cone hVR_open hH₂_cont hH₂_comp hH₂_no_front
  have hH₂_no_VR : ∀ u ∈ V_R, H₂ 1 u ≠ u := by
    intro u hu hfix
    change ‖u.1‖ < R at hu
    have hfix_val := congrArg Subtype.val hfix
    have he_mem : ((max 0 (1 : ℝ) * (R + 1)) • e₀.1) ∈ bvpCone p :=
      hK.smul_mem (mul_nonneg (le_max_left 0 1) (by positivity)) e₀.2
    have hcone_le := norm_right_le_norm_add_of_mem_bvpCone hp hp_top (T_K u).2 he_mem
    have he_norm : ‖((max 0 (1 : ℝ)) * (R + 1)) • e₀.1‖ = R + 1 := by
      rw [max_eq_right zero_le_one, one_mul, norm_smul, Real.norm_of_nonneg (by positivity),
        he₀_norm, mul_one]
    have hH2_eq : ‖u.1‖ = ‖(H₂ 1 u).1‖ := congrArg norm hfix_val.symm
    change ‖u.1‖ = ‖(T_K u).1 + ((max 0 (1 : ℝ)) * (R + 1)) • e₀.1‖ at hH2_eq
    linarith
  have hidx_VR : Dynamics.anrFixedPointIndex T_K V_R = 0 := by
    have heq0 : H₂ 0 = T_K := by funext u; exact Subtype.ext (by simp [H₂, T_K])
    rw [← heq0, Dynamics.anrFixedPointIndex_homotopy hANR hH₂_adm,
      Dynamics.anrFixedPointIndex_eq_zero_of_no_fixedPoint hH₂_no_VR]
  have hTK_adm : Dynamics.IsCompactAdmissibleMapOn T_K V_R := by
    have heq0 : H₂ 0 = T_K := by funext u; exact Subtype.ext (by simp [H₂, T_K])
    rw [← heq0]
    exact hH₂_adm.at_mem ⟨le_rfl, zero_le_one⟩
  have hcov : {u ∈ V_R | T_K u = u} ⊆ V_r ∪ U_shell := by
    rintro u ⟨hu_VR, hfix⟩
    rcases lt_trichotomy ‖u.1‖ r with hlt | heq | hgt
    · exact Or.inl hlt
    · exfalso
      have hTu_lt := norm_bvpSolutionOp_lt_of_norm_eq_r hp hp_top hf_cont hf_nonneg hf_mono
        hr h1 u.2 heq
      change ‖T u.1‖ < r at hTu_lt
      have hTu_eq : T u.1 = u.1 := congrArg Subtype.val hfix
      rw [hTu_eq] at hTu_lt
      linarith
    · exact Or.inr ⟨hgt, hu_VR⟩
  have hadd := Dynamics.anrFixedPointIndex_additivity hANR hTK_adm hVr_open hUs_open
    hVr_sub hUs_sub hdisj hcov
  rw [hidx_VR, hidx_Vr] at hadd
  have hne_shell : Dynamics.anrFixedPointIndex T_K U_shell ≠ 0 := by linarith
  obtain ⟨u, hu_shell, hfix⟩ := Dynamics.exists_fixedPoint_of_anrFixedPointIndex_ne_zero hne_shell
  change r < ‖u.1‖ ∧ ‖u.1‖ < R at hu_shell
  have hTu_eq : T u.1 = u.1 := congrArg Subtype.val hfix
  exact ⟨u.1, u.2, hu_shell.1, hu_shell.2,
    (bvpSolutionOp_fixed_iff_isWeakBVPSol hp hp_top hf_cont).mp hTu_eq⟩

/-- **Unlabelled theorem (`main.tex:917–923`)**: under `(h1)` and `(h2')`, problem `\eqref{pa}`
has a weak solution `u ∈ bvpCone p` satisfying `r < ‖u‖ < R` for all `1 < p < ∞`, under
standard Lean axioms. -/
theorem theorem_pa2 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {β r R : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hr : 0 < r) (hrR : r < R) (h1 : HypH1BVP p f β r R) (h2' : HypH2PrimeBVP p f β r R) :
    ∃ u ∈ bvpCone p, r < ‖u‖ ∧ ‖u‖ < R ∧ IsWeakBVPSol hp hp_top hf_cont u := by
  rcases le_or_gt 2 p.toReal with hp2 | _
  · exact theorem_pa2_of_two_le hp hp_top hp2 hf_cont hf_nonneg hf_mono hβ hr hrR h1 h2'
  · exact theorem_pa2_of_h1 hp hp_top hf_cont hf_nonneg hf_mono hβ hr hrR h1

/-- **Refuted proof step (`main.tex:949, 965–970`) in the regime `1 < p < 2`**: at `p = 3/2`,
`f(t) = 3000 * t`, `β = 1/8`, `r = 10⁻⁸`, `R = 1`, and `w = tentD1p0 (3/2)`, all hypotheses of
`theorem_pa2` hold simultaneously, yet `(p - 1) * R^(p - 2) < (p - 1) * r^(p - 2)` and
`0 < deriv hTilde r` (`4750 > 0`), refuting `hTilde'(γ) < 0` on `[r, R]`, under standard Lean
axioms. -/
theorem counterexample_proof_step_h2'_lt_two :
    let p : ℝ≥0∞ := 3 / 2
    have : Fact (1 ≤ p) :=
      ⟨by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
        norm_num⟩
    have hp_top : p ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    let f : ℝ → ℝ := fun t ↦ 3000 * t
    let β : ℝ := 1 / 8
    let r : ℝ := 1 / 100000000
    let R : ℝ := 1
    let w := tentD1p0 p hp_top
    1 < p ∧ p ≠ ∞ ∧ p.toReal < 2 ∧ Continuous f ∧ (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) ∧
      MonotoneOn f (Set.Ici 0) ∧ β ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧ 0 < r ∧ r < R ∧
      HypH1BVP p f β r R ∧ HypH2PrimeBVP p f β r R ∧
      w ∈ bvpCone p ∧ ‖w‖ = 1 ∧
      (p.toReal - 1) * R ^ (p.toReal - 2) < (p.toReal - 1) * r ^ (p.toReal - 2) ∧
      0 < deriv (fun γ : ℝ ↦ γ ^ (p.toReal - 1) - ∫ t in (0 : ℝ)..1,
        f (γ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
          d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) r := by
  let p : ℝ≥0∞ := 3 / 2
  have h1le : Fact (1 ≤ p) :=
    ⟨by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
      norm_num⟩
  have hp : 1 < p := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
    norm_num
  have hp_top : p ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hp_toReal : p.toReal = 3 / 2 := by rw [ENNReal.toReal_div]; norm_num
  let f : ℝ → ℝ := fun t ↦ 3000 * t
  let β : ℝ := 1 / 8
  let r : ℝ := 1 / 100000000
  let R : ℝ := 1
  let w := tentD1p0 p hp_top
  obtain ⟨_, _, hf_cont, hf_nn, hf_mono, hβ, hr, hrR, h1, _, h2', _, _, _⟩ :=
    nonvacuity_pLaplacianBVPSetup
  have hp2 : p.toReal < 2 := by rw [hp_toReal]; norm_num
  have hr_half : r ^ (-(1 / 2 : ℝ)) = 10000 := by
    have hsq : r = (10000 : ℝ) ^ (-(2 : ℝ)) := by norm_num [r]
    rw [hsq, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpow_ineq : (p.toReal - 1) * R ^ (p.toReal - 2) <
      (p.toReal - 1) * r ^ (p.toReal - 2) := by
    rw [hp_toReal]
    have hR1 : R ^ ((3 / 2 : ℝ) - 2) = 1 := by simp [R]
    have hexp : (3 / 2 : ℝ) - 2 = -(1 / 2 : ℝ) := by norm_num
    rw [hR1, hexp, hr_half]
    norm_num
  have hint_w2 : ∫ t in (0 : ℝ)..1, (d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) ^ 2 =
      1 / 12 := by
    have heq : (fun t : ℝ ↦ (d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) ^ 2) =
        fun t ↦ (min (Set.projIcc 0 1 zero_le_one t).1
          (1 - (Set.projIcc 0 1 zero_le_one t).1)) ^ 2 := by
      funext t; rw [d1p0RepL_tentD1p0 hp_top]
    rw [heq]
    have hcongr : ∫ t in (0 : ℝ)..1,
          (min (Set.projIcc 0 1 zero_le_one t).1
            (1 - (Set.projIcc 0 1 zero_le_one t).1)) ^ 2 =
        ∫ t in (0 : ℝ)..1, (min t (1 - t)) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [Set.projIcc_of_mem zero_le_one ht]
    rw [hcongr]
    have hcont : Continuous (fun t : ℝ ↦ (min t (1 - t)) ^ 2) :=
      (continuous_id.min (continuous_const.sub continuous_id)).pow 2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 2) (μ := volume))
      (hcont.intervalIntegrable (1 / 2) 1 (μ := volume))]
    have hleft : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (min t (1 - t)) ^ 2 = 1 / 24 := by
      have h1' : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (min t (1 - t)) ^ 2 =
          ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t ^ 2 := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        rw [min_eq_left (by linarith [ht.2])]
      have hev : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x :=
        fun x _ ↦ by
          convert (hasDerivAt_pow 3 x).div_const (3 : ℝ) using 1; ring
      rw [h1', intervalIntegral.integral_eq_sub_of_hasDerivAt hev
        ((continuous_pow 2).intervalIntegrable 0 (1 / 2) (μ := volume))]
      norm_num
    have hright : ∫ t in (1 / 2 : ℝ)..1, (min t (1 - t)) ^ 2 = 1 / 24 := by
      have h1' : ∫ t in (1 / 2 : ℝ)..1, (min t (1 - t)) ^ 2 =
          ∫ t in (1 / 2 : ℝ)..1, (1 - t) ^ 2 := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
        rw [min_eq_right (by linarith [ht.1])]
      have hev : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x :=
        fun x _ ↦ by
          convert (hasDerivAt_pow 3 x).div_const (3 : ℝ) using 1; ring
      rw [h1', intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ 2) (1 : ℝ)]
      norm_num
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hev
        ((continuous_pow 2).intervalIntegrable 0 (1 / 2) (μ := volume))]
      norm_num
    rw [hleft, hright]
    norm_num
  have hfun_eq : (fun γ : ℝ ↦ γ ^ (p.toReal - 1) - ∫ t in (0 : ℝ)..1,
      f (γ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
        d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) =
      fun γ : ℝ ↦ γ ^ (1 / 2 : ℝ) - 250 * γ := by
    funext γ
    have h12 : p.toReal - 1 = 1 / 2 := by rw [hp_toReal]; norm_num
    have hint_eq : ∫ t in (0 : ℝ)..1,
        f (γ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
          d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) = 250 * γ := by
      have heq_in : (fun t : ℝ ↦ f (γ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
          d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) =
          fun t ↦ (3000 * γ) * (d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) ^ 2 := by
        funext t; dsimp only [f]; ring
      rw [heq_in, intervalIntegral.integral_const_mul, hint_w2]
      ring
    rw [h12, hint_eq]
  have hderiv_pos : 0 < deriv (fun γ : ℝ ↦ γ ^ (p.toReal - 1) - ∫ t in (0 : ℝ)..1,
      f (γ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
        d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) r := by
    rw [hfun_eq]
    have hd1 : HasDerivAt (fun γ : ℝ ↦ γ ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * r ^ (1 / 2 - 1 : ℝ)) r := by
      simpa [one_mul] using (hasDerivAt_id r).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hr.ne')
    have hd2 : HasDerivAt (fun γ : ℝ ↦ 250 * γ) 250 r := by
      simpa using (hasDerivAt_id r).const_mul (250 : ℝ)
    have hsub : HasDerivAt (fun γ : ℝ ↦ γ ^ (1 / 2 : ℝ) - 250 * γ)
        ((1 / 2 : ℝ) * r ^ (1 / 2 - 1 : ℝ) - 250) r :=
      hd1.sub hd2
    rw [hsub.deriv]
    have hexp : (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [hexp, hr_half]
    norm_num
  exact ⟨hp, hp_top, hp2, hf_cont, hf_nn, hf_mono, hβ, hr, hrR, h1, h2',
    tentD1p0_mem_bvpCone hp hp_top, norm_tentD1p0 hp_top, hpow_ineq, hderiv_pos⟩

end Pa2AndErrata

/-! ### Non-multiplicity under `(h2)`, multiplicity under `(h1)+(h2')`, and oscillation remarks -/

section MultiplicityAndOscillation

local instance instIsFiniteMeasureUnitIntervalMult :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

/-- **Remark on non-multiplicity (`main.tex:993–1016`)**: if `0 < R₁ < r₂ ≤ R₂`, `f r₂ / r₂^(p-1) <
1 / c_p`, and `(h2)` holds on `(0, R₂]`, then for every `u ∈ bvpCone p \ {0}`,
`0 < deriv (rayEnergy (bvpEnergy p f) u) (R₁ / ‖u‖)` (which contradicts the right-endpoint
condition `< 0` implied by `(h1)` on `(r₁, R₁)`), under standard Lean axioms. -/
theorem remark_nonmultiplicity_h2 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {β r₂ R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁r₂ : R₁ < r₂) (hr₂R₂ : r₂ ≤ R₂) (h1_2 : HypH1BVP p f β r₂ R₂)
    (h2_2 : HypH2BVP p f R₂)
    {u : TauCeti.D1p0 volume unitIntervalOpen p} (hu_cone : u ∈ bvpCone p) (hu_ne : u ≠ 0) :
    0 < deriv (rayEnergy (bvpEnergy p f) u) (R₁ / ‖u‖) := by
  have h1_2' := (hypH1BVP_iff p).mp h1_2
  have hlt_R₁ : f R₁ / R₁ ^ (p.toReal - 1) < 1 / sobolevConst p := by
    have hlt := ((hypH2BVP_iff p).mp h2_2)
      ⟨hR₁, hR₁r₂.le.trans hr₂R₂⟩ ⟨hR₁.trans hR₁r₂, hr₂R₂⟩ hR₁r₂
    exact hlt.trans h1_2'.1
  have h1_R1 : HypH1BVP p f β R₁ R₂ := (hypH1BVP_iff p).mpr ⟨hlt_R₁, h1_2'.2⟩
  exact deriv_rayEnergy_bvpEnergy_r_pos hp hp_top hf_cont hf_nonneg hf_mono hR₁ h1_R1
    hu_cone hu_ne

/-- Corollary of `remark_nonmultiplicity_h2`: two disjoint shells `0 < r₁ < R₁ < r₂ < R₂` cannot
both satisfy `(h1)` together with `(h2)` on `(0, R₂]`, under standard Lean axioms. -/
theorem not_hypH1BVP_pair_of_hypH2BVP {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {β r₁ R₁ r₂ R₂ : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr₁ : 0 < r₁) (hr₁R₁ : r₁ < R₁) (hR₁r₂ : R₁ < r₂)
    (hr₂R₂ : r₂ < R₂) (h2_2 : HypH2BVP p f R₂) :
    ¬ (HypH1BVP p f β r₁ R₁ ∧ HypH1BVP p f β r₂ R₂) := by
  rintro ⟨h1_1, h1_2⟩
  have hpos := remark_nonmultiplicity_h2 hp hp_top hf_cont hf_nonneg hf_mono (hr₁.trans hr₁R₁)
    hR₁r₂ hr₂R₂.le h1_2 h2_2 (tentD1p0_mem_bvpCone hp hp_top) (tentD1p0_ne_zero hp_top)
  have hneg := deriv_rayEnergy_bvpEnergy_R_neg hp hp_top hf_cont hf_nonneg hf_mono hβ.1.le
    (hβ.2.trans (by norm_num)) (hr₁.trans hr₁R₁) h1_1 (tentD1p0_mem_bvpCone hp hp_top)
    (tentD1p0_ne_zero hp_top)
  linarith

/-- **Multiplicity theorem `(1^0)` (`main.tex:1021–1033`)**: finitely many disjoint shells
satisfying `(h1)` and `(h2')` yield `m` distinct solutions in `bvpCone p` with strictly increasing
norms, under standard Lean axioms. -/
theorem theorem_multiplicity_pa2_part1 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 4))
    {m : ℕ} {r R : Fin m → ℝ}
    (hr_pos : ∀ k : Fin m, 0 < r k) (hrR : ∀ k : Fin m, r k < R k)
    (hR_lt : ∀ k : ℕ, ∀ hk : k + 1 < m, R ⟨k, Nat.lt_of_succ_lt hk⟩ < r ⟨k + 1, hk⟩)
    (h1 : ∀ k : Fin m, HypH1BVP p f β (r k) (R k))
    (h2' : ∀ k : Fin m, HypH2PrimeBVP p f β (r k) (R k)) :
    ∃ uStar : Fin m → TauCeti.D1p0 volume unitIntervalOpen p,
      (∀ k : Fin m, IsWeakBVPSol hp hp_top hf_cont (uStar k) ∧ uStar k ∈ bvpCone p ∧
        r k < ‖uStar k‖ ∧ ‖uStar k‖ < R k) ∧
      StrictMono (fun k : Fin m ↦ ‖uStar k‖) ∧ Function.Injective uStar := by
  have hex : ∀ k : Fin m, ∃ u : TauCeti.D1p0 volume unitIntervalOpen p,
      IsWeakBVPSol hp hp_top hf_cont u ∧ u ∈ bvpCone p ∧ r k < ‖u‖ ∧ ‖u‖ < R k := fun k ↦ by
    obtain ⟨u, hu_c, hlo, hhi, hsol⟩ := theorem_pa2 hp hp_top hf_cont hf_nonneg hf_mono hβ
      (hr_pos k) (hrR k) (h1 k) (h2' k)
    exact ⟨u, hsol, hu_c, hlo, hhi⟩
  choose uStar huStar using hex
  have hR_lt_r : ∀ {i j : Fin m}, i < j → R i < r j := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < j at hij
    induction j with
    | zero => exact absurd hij (Nat.not_lt_zero i)
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hij' | rfl
      · have hj' : j < m := Nat.lt_of_succ_lt hj
        exact ((ih hj' hij').trans (hrR ⟨j, hj'⟩)).trans (hR_lt j hj)
      · exact hR_lt i hj
  have hmono : StrictMono (fun k : Fin m ↦ ‖uStar k‖) := fun i j hij ↦
    ((huStar i).2.2.2.trans (hR_lt_r hij)).trans (huStar j).2.2.1
  have hinj : Function.Injective uStar := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hmono h).ne (congrArg norm hij)
    · exact (hmono h).ne' (congrArg norm hij)
  exact ⟨uStar, huStar, hmono, hinj⟩

/-- **Multiplicity theorem `(2^0)` (`main.tex:1035–1048`)**: an increasing unbounded sequence of
shells satisfying `(h1)` and `(h2')` yields a sequence of distinct solutions in `bvpCone p` with
`‖uStar k‖ → ∞`, under standard Lean axioms. -/
theorem theorem_multiplicity_pa2_part2 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 4))
    {r R : ℕ → ℝ}
    (hr_pos : ∀ k : ℕ, 0 < r k) (hrR : ∀ k : ℕ, r k < R k) (hR_lt : ∀ k : ℕ, R k < r (k + 1))
    (hr_tend : Tendsto r atTop atTop)
    (h1 : ∀ k : ℕ, HypH1BVP p f β (r k) (R k))
    (h2' : ∀ k : ℕ, HypH2PrimeBVP p f β (r k) (R k)) :
    ∃ uStar : ℕ → TauCeti.D1p0 volume unitIntervalOpen p,
      (∀ k : ℕ, IsWeakBVPSol hp hp_top hf_cont (uStar k) ∧ uStar k ∈ bvpCone p ∧
        r k < ‖uStar k‖ ∧ ‖uStar k‖ < R k) ∧
      StrictMono (fun k : ℕ ↦ ‖uStar k‖) ∧ Function.Injective uStar ∧
      Tendsto (fun k : ℕ ↦ ‖uStar k‖) atTop atTop := by
  have hex : ∀ k : ℕ, ∃ u : TauCeti.D1p0 volume unitIntervalOpen p,
      IsWeakBVPSol hp hp_top hf_cont u ∧ u ∈ bvpCone p ∧ r k < ‖u‖ ∧ ‖u‖ < R k := fun k ↦ by
    obtain ⟨u, hu_c, hlo, hhi, hsol⟩ := theorem_pa2 hp hp_top hf_cont hf_nonneg hf_mono hβ
      (hr_pos k) (hrR k) (h1 k) (h2' k)
    exact ⟨u, hsol, hu_c, hlo, hhi⟩
  choose uStar huStar using hex
  have hmono : StrictMono (fun k : ℕ ↦ ‖uStar k‖) := strictMono_nat_of_lt_succ fun k ↦
    ((huStar k).2.2.2.trans (hR_lt k)).trans (huStar (k + 1)).2.2.1
  have hinj : Function.Injective uStar := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hmono h).ne (congrArg norm hij)
    · exact (hmono h).ne' (congrArg norm hij)
  have htend : Tendsto (fun k : ℕ ↦ ‖uStar k‖) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (huStar k).2.2.1.le) hr_tend
  exact ⟨uStar, huStar, hmono, hinj, htend⟩

/-- **Multiplicity theorem `(3^0)` (`main.tex:1050–1063`)**: a decreasing zero-accumulating
sequence of shells satisfying `(h1)` and `(h2')` yields a sequence of distinct solutions in
`bvpCone p` with `r k < ‖uStar k‖ < R k` and `‖uStar k‖ → 0`, under standard Lean axioms. -/
theorem theorem_multiplicity_pa2_part3 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 4))
    {r R : ℕ → ℝ}
    (hR_pos : ∀ k : ℕ, 0 < R (k + 1)) (hR_lt : ∀ k : ℕ, R (k + 1) < r k)
    (hrR : ∀ k : ℕ, r k < R k) (hR_tend : Tendsto R atTop (𝓝 0))
    (h1 : ∀ k : ℕ, HypH1BVP p f β (r k) (R k))
    (h2' : ∀ k : ℕ, HypH2PrimeBVP p f β (r k) (R k)) :
    ∃ uStar : ℕ → TauCeti.D1p0 volume unitIntervalOpen p,
      (∀ k : ℕ, IsWeakBVPSol hp hp_top hf_cont (uStar k) ∧ uStar k ∈ bvpCone p ∧
        r k < ‖uStar k‖ ∧ ‖uStar k‖ < R k) ∧
      StrictAnti (fun k : ℕ ↦ ‖uStar k‖) ∧ Function.Injective uStar ∧
      Tendsto (fun k : ℕ ↦ ‖uStar k‖) atTop (𝓝 0) := by
  have hex : ∀ k : ℕ, ∃ u : TauCeti.D1p0 volume unitIntervalOpen p,
      IsWeakBVPSol hp hp_top hf_cont u ∧ u ∈ bvpCone p ∧ r k < ‖u‖ ∧ ‖u‖ < R k := fun k ↦ by
    obtain ⟨u, hu_c, hlo, hhi, hsol⟩ := theorem_pa2 hp hp_top hf_cont hf_nonneg hf_mono hβ
      ((hR_pos k).trans (hR_lt k)) (hrR k) (h1 k) (h2' k)
    exact ⟨u, hsol, hu_c, hlo, hhi⟩
  choose uStar huStar using hex
  have hanti : StrictAnti (fun k : ℕ ↦ ‖uStar k‖) := strictAnti_nat_of_succ_lt fun k ↦
    ((huStar (k + 1)).2.2.2.trans (hR_lt k)).trans (huStar k).2.2.1
  have hinj : Function.Injective uStar := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hanti h).ne (congrArg norm hij.symm)
    · exact (hanti h).ne' (congrArg norm hij.symm)
  have htend : Tendsto (fun k : ℕ ↦ ‖uStar k‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR_tend
      (fun _ ↦ norm_nonneg _) (fun k ↦ (huStar k).2.2.2.le)
  exact ⟨uStar, huStar, hanti, hinj, htend⟩

/-- **Oscillation remark towards `∞` (`main.tex:1067–1075`)**: using `EReal` `liminf`/`limsup` to
guard unbounded ratios, if `liminf_{τ → ∞} f(τ) / τ^(p-1) < 1 / c_p` and
`1 / (2 Φ ϕ(β)^(p-1)) < limsup_{τ → ∞} f(τ) / τ^(p-1)`, there exist sequences `0 < r k < R k <
r (k + 1)` with `r k → ∞` satisfying `(h1)` for every `k`, under standard Lean axioms. -/
theorem remark_oscillation_atTop {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hliminf : Filter.liminf (fun τ : ℝ ↦ ((f τ / τ ^ (p.toReal - 1) : ℝ) : EReal))
      Filter.atTop < (((1 : ℝ) / sobolevConst p : ℝ) : EReal))
    (hlimsup : (((1 : ℝ) /
        (2 * harnackPhiIntegral p β * harnackPhi p β ^ (p.toReal - 1)) : ℝ) : EReal) <
      Filter.limsup (fun τ : ℝ ↦ ((f τ / τ ^ (p.toReal - 1) : ℝ) : EReal)) Filter.atTop) :
    ∃ r R : ℕ → ℝ,
      (∀ k : ℕ, 0 < r k ∧ r k < R k ∧ R k < r (k + 1)) ∧
      Tendsto r atTop atTop ∧
      ∀ k : ℕ, HypH1BVP p f β (r k) (R k) := by
  have hβ0 : 0 ≤ β := hβ.1.le
  have hβ1 : β < 1 / 2 := hβ.2.trans (by norm_num)
  have hphi_pos : 0 < harnackPhi p β := harnackPhi_pos_of_mem_Ioo p ⟨hβ.1, hβ1⟩
  have hPhi_pos : 0 < harnackPhiIntegral p β := harnackPhiIntegral_pos hp hp_top hβ0 hβ1
  have hfreq_r := Filter.frequently_lt_of_liminf_lt (u := fun τ : ℝ ↦
    ((f τ / τ ^ (p.toReal - 1) : ℝ) : EReal)) (h := hliminf)
  have hfreq_R := Filter.frequently_lt_of_lt_limsup (u := fun τ : ℝ ↦
    ((f τ / τ ^ (p.toReal - 1) : ℝ) : EReal)) (h := hlimsup)
  have hex_r : ∀ M : ℝ, ∃ r : ℝ, M < r ∧ 0 < r ∧ f r / r ^ (p.toReal - 1) < 1 / sobolevConst p := by
    intro M
    obtain ⟨r, hr_lt, hr_gt⟩ := (hfreq_r.and_eventually (eventually_gt_atTop (max M 0))).exists
    exact ⟨r, (le_max_left M 0).trans_lt hr_gt, (le_max_right M 0).trans_lt hr_gt,
      EReal.coe_lt_coe_iff.mp hr_lt⟩
  have hex_R : ∀ r₀ : ℝ, 0 < r₀ →
      ∃ R : ℝ, r₀ < R ∧
        1 / (2 * harnackPhiIntegral p β) < f (R * harnackPhi p β) / R ^ (p.toReal - 1) := by
    intro r₀ hr₀
    obtain ⟨τ, hτ_lt, hτ_gt⟩ :=
      (hfreq_R.and_eventually (eventually_gt_atTop (r₀ * harnackPhi p β))).exists
    let R := τ / harnackPhi p β
    have hR_gt : r₀ < R := (lt_div_iff₀ hphi_pos).mpr hτ_gt
    have hR_pos : 0 < R := hr₀.trans hR_gt
    have hτ_eq : R * harnackPhi p β = τ := div_mul_cancel₀ _ hphi_pos.ne'
    have hpow_eq : τ ^ (p.toReal - 1) = R ^ (p.toReal - 1) * harnackPhi p β ^ (p.toReal - 1) := by
      rw [← hτ_eq]
      exact Real.mul_rpow hR_pos.le hphi_pos.le
    have hlt_real := EReal.coe_lt_coe_iff.mp hτ_lt
    have hphi_pow_pos : 0 < harnackPhi p β ^ (p.toReal - 1) := Real.rpow_pos_of_pos hphi_pos _
    have hmul := mul_lt_mul_of_pos_right hlt_real hphi_pow_pos
    have hlhs : 1 / (2 * harnackPhiIntegral p β * harnackPhi p β ^ (p.toReal - 1)) *
        harnackPhi p β ^ (p.toReal - 1) = 1 / (2 * harnackPhiIntegral p β) := by
      field_simp [hPhi_pos.ne', hphi_pow_pos.ne']
    have hrhs : f τ / τ ^ (p.toReal - 1) * harnackPhi p β ^ (p.toReal - 1) =
        f (R * harnackPhi p β) / R ^ (p.toReal - 1) := by
      rw [hτ_eq, hpow_eq]
      field_simp [hphi_pow_pos.ne', (Real.rpow_pos_of_pos hR_pos (p.toReal - 1)).ne']
    rw [hlhs, hrhs] at hmul
    exact ⟨R, hR_gt, hmul⟩
  let step : ℝ → Σ' (r R : ℝ), (0 < r ∧ r < R ∧ HypH1BVP p f β r R) := fun M ↦
    let r₀ := Classical.choose (hex_r M)
    have hr₀ := Classical.choose_spec (hex_r M)
    let R₀ := Classical.choose (hex_R r₀ hr₀.2.1)
    have hR₀ := Classical.choose_spec (hex_R r₀ hr₀.2.1)
    ⟨r₀, R₀, hr₀.2.1, hR₀.1, (hypH1BVP_iff p).mpr ⟨hr₀.2.2, hR₀.2⟩⟩
  let nextPair : ℕ → {q : ℝ × ℝ // 0 < q.1 ∧ q.1 < q.2 ∧ HypH1BVP p f β q.1 q.2} :=
    Nat.rec
      ⟨((step 0).1, (step 0).2.1), (step 0).2.2⟩
      fun k prev ↦
        let s := step (max prev.1.2 ((k : ℝ) + 1))
        ⟨(s.1, s.2.1), s.2.2⟩
  let r : ℕ → ℝ := fun k ↦ (nextPair k).1.1
  let R : ℕ → ℝ := fun k ↦ (nextPair k).1.2
  have hstep_gt : ∀ M : ℝ, M < (step M).1 := fun M ↦
    (Classical.choose_spec (hex_r M)).1
  have hr_ge_nat : ∀ k : ℕ, (k : ℝ) ≤ r k := fun k ↦ by
    cases k with
    | zero =>
      rw [Nat.cast_zero]
      exact (nextPair 0).2.1.le
    | succ k =>
      have hk := hstep_gt (max (nextPair k).1.2 ((k : ℝ) + 1))
      have hmax := le_max_right (nextPair k).1.2 ((k : ℝ) + 1)
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      change ((k + 1 : ℕ) : ℝ) ≤ (step (max (nextPair k).1.2 ((k : ℝ) + 1))).1
      linarith
  refine ⟨r, R, fun k ↦ ⟨(nextPair k).2.1, (nextPair k).2.2.1, ?_⟩,
    tendsto_atTop_mono hr_ge_nat tendsto_natCast_atTop_atTop, fun k ↦ (nextPair k).2.2.2⟩
  have hk := hstep_gt (max (nextPair k).1.2 ((k : ℝ) + 1))
  have hmax := le_max_left (nextPair k).1.2 ((k : ℝ) + 1)
  change R k < (step (max (nextPair k).1.2 ((k : ℝ) + 1))).1
  linarith

/-- **Oscillation remark towards `0+` (`main.tex:1076–1086`)**: using `EReal` `liminf`/`limsup` to
guard unbounded ratios, if `liminf_{τ → 0+} f(τ) / τ^(p-1) < 1 / c_p` and
`1 / (2 Φ ϕ(β)^(p-1)) < limsup_{τ → 0+} f(τ) / τ^(p-1)`, there exist sequences
`0 < R (k + 1) < r k < R k` with `R k → 0` satisfying `(h1)` for every `k`, under standard Lean
axioms. -/
theorem remark_oscillation_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hliminf : Filter.liminf (fun τ : ℝ ↦ ((f τ / τ ^ (p.toReal - 1) : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) < (((1 : ℝ) / sobolevConst p : ℝ) : EReal))
    (hlimsup : (((1 : ℝ) /
        (2 * harnackPhiIntegral p β * harnackPhi p β ^ (p.toReal - 1)) : ℝ) : EReal) <
      Filter.limsup (fun τ : ℝ ↦ ((f τ / τ ^ (p.toReal - 1) : ℝ) : EReal)) (𝓝[>] (0 : ℝ))) :
    ∃ r R : ℕ → ℝ,
      (∀ k : ℕ, 0 < R (k + 1) ∧ R (k + 1) < r k ∧ r k < R k) ∧
      Tendsto R atTop (𝓝 0) ∧
      ∀ k : ℕ, HypH1BVP p f β (r k) (R k) := by
  have hβ0 : 0 ≤ β := hβ.1.le
  have hβ1 : β < 1 / 2 := hβ.2.trans (by norm_num)
  have hphi_pos : 0 < harnackPhi p β := harnackPhi_pos_of_mem_Ioo p ⟨hβ.1, hβ1⟩
  have hPhi_pos : 0 < harnackPhiIntegral p β := harnackPhiIntegral_pos hp hp_top hβ0 hβ1
  have hfreq_r := Filter.frequently_lt_of_liminf_lt (u := fun τ : ℝ ↦
    ((f τ / τ ^ (p.toReal - 1) : ℝ) : EReal)) (h := hliminf)
  have hfreq_R := Filter.frequently_lt_of_lt_limsup (u := fun τ : ℝ ↦
    ((f τ / τ ^ (p.toReal - 1) : ℝ) : EReal)) (h := hlimsup)
  have hex_R : ∀ M : ℝ, 0 < M → ∃ R : ℝ, 0 < R ∧ R < M ∧
      1 / (2 * harnackPhiIntegral p β) < f (R * harnackPhi p β) / R ^ (p.toReal - 1) := by
    intro M hM
    obtain ⟨τ, hτ_lt, hτ_oo⟩ :=
      (hfreq_R.and_eventually (Ioo_mem_nhdsGT (mul_pos hM hphi_pos))).exists
    let R := τ / harnackPhi p β
    have hR_pos : 0 < R := div_pos hτ_oo.1 hphi_pos
    have hR_lt : R < M := (div_lt_iff₀ hphi_pos).mpr hτ_oo.2
    have hτ_eq : R * harnackPhi p β = τ := div_mul_cancel₀ _ hphi_pos.ne'
    have hpow_eq : τ ^ (p.toReal - 1) = R ^ (p.toReal - 1) * harnackPhi p β ^ (p.toReal - 1) := by
      rw [← hτ_eq]
      exact Real.mul_rpow hR_pos.le hphi_pos.le
    have hlt_real := EReal.coe_lt_coe_iff.mp hτ_lt
    have hphi_pow_pos : 0 < harnackPhi p β ^ (p.toReal - 1) := Real.rpow_pos_of_pos hphi_pos _
    have hmul := mul_lt_mul_of_pos_right hlt_real hphi_pow_pos
    have hlhs : 1 / (2 * harnackPhiIntegral p β * harnackPhi p β ^ (p.toReal - 1)) *
        harnackPhi p β ^ (p.toReal - 1) = 1 / (2 * harnackPhiIntegral p β) := by
      field_simp [hPhi_pos.ne', hphi_pow_pos.ne']
    have hrhs : f τ / τ ^ (p.toReal - 1) * harnackPhi p β ^ (p.toReal - 1) =
        f (R * harnackPhi p β) / R ^ (p.toReal - 1) := by
      rw [hτ_eq, hpow_eq]
      field_simp [hphi_pow_pos.ne', (Real.rpow_pos_of_pos hR_pos (p.toReal - 1)).ne']
    rw [hlhs, hrhs] at hmul
    exact ⟨R, hR_pos, hR_lt, hmul⟩
  have hex_r : ∀ R₀ : ℝ, 0 < R₀ →
      ∃ r : ℝ, 0 < r ∧ r < R₀ ∧ f r / r ^ (p.toReal - 1) < 1 / sobolevConst p := by
    intro R₀ hR₀
    obtain ⟨r, hr_lt, hr_oo⟩ := (hfreq_r.and_eventually (Ioo_mem_nhdsGT hR₀)).exists
    exact ⟨r, hr_oo.1, hr_oo.2, EReal.coe_lt_coe_iff.mp hr_lt⟩
  let step : ∀ M : ℝ, 0 < M → Σ' (r R : ℝ), (0 < r ∧ r < R ∧ R < M ∧ HypH1BVP p f β r R) :=
    fun M hM ↦
      let R₀ := Classical.choose (hex_R M hM)
      have hR₀ := Classical.choose_spec (hex_R M hM)
      let r₀ := Classical.choose (hex_r R₀ hR₀.1)
      have hr₀ := Classical.choose_spec (hex_r R₀ hR₀.1)
      ⟨r₀, R₀, hr₀.1, hr₀.2.1, hR₀.2.1, (hypH1BVP_iff p).mpr ⟨hr₀.2.2, hR₀.2.2⟩⟩
  let nextPair : ℕ → {q : ℝ × ℝ // 0 < q.1 ∧ q.1 < q.2 ∧ HypH1BVP p f β q.1 q.2} :=
    Nat.rec
      (let s := step 1 zero_lt_one
       ⟨(s.1, s.2.1), s.2.2.1, s.2.2.2.1, s.2.2.2.2.2⟩)
      fun k prev ↦
        let M : ℝ := min prev.1.1 (1 / ((k : ℝ) + 1))
        have hM : 0 < M := lt_min prev.2.1 (by positivity)
        let s := step M hM
        ⟨(s.1, s.2.1), s.2.2.1, s.2.2.2.1, s.2.2.2.2.2⟩
  let r : ℕ → ℝ := fun k ↦ (nextPair k).1.1
  let R : ℕ → ℝ := fun k ↦ (nextPair k).1.2
  have hstep_lt : ∀ M (hM : 0 < M), (step M hM).2.1 < M := fun M hM ↦ (step M hM).2.2.2.2.1
  have hR_succ_lt_r : ∀ k : ℕ, R (k + 1) < r k := fun k ↦ by
    have hk := hstep_lt (min (nextPair k).1.1 (1 / ((k : ℝ) + 1)))
      (lt_min (nextPair k).2.1 (by positivity))
    exact hk.trans_le (min_le_left _ _)
  have hR_succ_le_inv : ∀ k : ℕ, R (k + 1) ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hk := hstep_lt (min (nextPair k).1.1 (1 / ((k : ℝ) + 1)))
      (lt_min (nextPair k).2.1 (by positivity))
    exact (hk.trans_le (min_le_right _ _)).le
  have htend_succ : Tendsto (fun k : ℕ ↦ R (k + 1)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k ↦ ((nextPair (k + 1)).2.1.trans (nextPair (k + 1)).2.2.1).le)
      hR_succ_le_inv
  exact ⟨r, R, fun k ↦ ⟨(nextPair (k + 1)).2.1.trans (nextPair (k + 1)).2.2.1,
      hR_succ_lt_r k, (nextPair k).2.2.1⟩,
    (tendsto_add_atTop_iff_nat 1).mp htend_succ, fun k ↦ (nextPair k).2.2.2⟩

end MultiplicityAndOscillation

/-! ### Joint non-vacuity witness for `theorem_pa2` -/

section NonVacuity

/-- Joint non-vacuity witness at `p = 3/2`, `f(t) = 3000 * t`, `β = 1/8`, `r = 10⁻⁸`, `R = 1`:
all hypotheses of `theorem_pa2` hold simultaneously and produce a genuine weak solution
`u ∈ bvpCone (3/2)` with `10⁻⁸ < ‖u‖ < 1` and `IsWeakBVPSol ... u`, under standard Lean axioms. -/
theorem nonvacuity_theorem_pa2 :
    let p : ℝ≥0∞ := 3 / 2
    have : Fact (1 ≤ p) :=
      ⟨by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
        norm_num⟩
    let f : ℝ → ℝ := fun t ↦ 3000 * t
    let β : ℝ := 1 / 8
    let r : ℝ := 1 / 100000000
    let R : ℝ := 1
    ∃ hp : 1 < p, ∃ hp_top : p ≠ ∞, ∃ hf_cont : Continuous f,
      (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) ∧ MonotoneOn f (Set.Ici 0) ∧
      β ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧ 0 < r ∧ r < R ∧
      HypH1BVP p f β r R ∧ HypH2BVP p f R ∧ HypH2PrimeBVP p f β r R ∧
      ∃ u ∈ bvpCone p, r < ‖u‖ ∧ ‖u‖ < R ∧ IsWeakBVPSol hp hp_top hf_cont u := by
  let p : ℝ≥0∞ := 3 / 2
  have h1le : Fact (1 ≤ p) :=
    ⟨by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
      norm_num⟩
  let f : ℝ → ℝ := fun t ↦ 3000 * t
  let β : ℝ := 1 / 8
  let r : ℝ := 1 / 100000000
  let R : ℝ := 1
  obtain ⟨hp, hp_top, hf_cont, hf_nn, hf_mono, hβ, hr, hrR, h1, h2, h2', _, _, _⟩ :=
    nonvacuity_pLaplacianBVPSetup
  exact ⟨hp, hp_top, hf_cont, hf_nn, hf_mono, hβ, hr, hrR, h1, h2, h2',
    theorem_pa2 hp hp_top hf_cont hf_nn hf_mono hβ hr hrR h1 h2'⟩

end NonVacuity

end Papers.arxiv_2505_08678
