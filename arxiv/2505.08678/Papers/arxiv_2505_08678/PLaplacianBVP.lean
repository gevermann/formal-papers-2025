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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone
public import Papers.arxiv_2505_08678.DualityMapping
public import Papers.arxiv_2505_08678.NehariCone
public import Papers.arxiv_2505_08678.OneDimSobolev
public import Papers.arxiv_2505_08678.OneDimPLaplacian
public import Papers.arxiv_2505_08678.OneDimHarnack
public import Papers.arxiv_2505_08678.PLaplacianBVPSetup

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Existence and Shell Localization (`Theorem pa1`) for the 1D `p`-Laplacian BVP

This module formalizes the first existence and conical-shell localization result (`Theorem pa1`,
lines 675–899) in Section 4 of Radu Precup and Andrei Stan, *"Critical point localization and
multiplicity results in Banach spaces via Nehari manifold technique"* (`arXiv:2505.08678`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Condition `(h2')`, multiplicity,
oscillation remarks, and the subquadratic proof-step counterexample are formalized in
`PLaplacianBVPMultiplicity`.

## Main declarations

* `Papers.«arxiv-2505.08678».norm_le_norm_add_of_mem_bvpCone`,
  `Papers.«arxiv-2505.08678».norm_right_le_norm_add_of_mem_bvpCone`: monotonicity of the energetic
  norm on `bvpCone p`.
* `Papers.«arxiv-2505.08678».bvpSolutionOp_completelyContinuous`,
  `Papers.«arxiv-2505.08678».bvpSolutionOp_mapsTo_bvpCone`,
  `Papers.«arxiv-2505.08678».hypH1_bvpSolutionOp`: verification of `(H1)` on `bvpCone p`.
* `Papers.«arxiv-2505.08678».bvpDualNemytskii_pair_ge_of_mem_bvpCone`,
  `Papers.«arxiv-2505.08678».two_mul_phi_mul_le_norm_bvpSolutionOp_rpow`,
  `Papers.«arxiv-2505.08678».hypH2_bvpSolutionOp_of_pos`,
  `Papers.«arxiv-2505.08678».norm_bvpSolutionOp_lt_of_norm_eq_r`,
  `Papers.«arxiv-2505.08678».lt_norm_bvpSolutionOp_of_norm_eq_R`: Harnack pairing lower bound,
  verification of `(H2)`, and sphere compression/expansion bounds under `(h1)`.
* `Papers.«arxiv-2505.08678».pLaplacianDual_smul_left`,
  `Papers.«arxiv-2505.08678».deriv_rayEnergy_bvpEnergy`,
  `Papers.«arxiv-2505.08678».integral_d1p0RepL_le_sobolevConst`,
  `Papers.«arxiv-2505.08678».deriv_rayEnergy_bvpEnergy_r_pos`,
  `Papers.«arxiv-2505.08678».deriv_rayEnergy_bvpEnergy_R_neg`,
  `Papers.«arxiv-2505.08678».hypH3_bvpEnergy_of_h2`: verification of `(H3)` under `(h1)` + `(h2)`.
* `Papers.«arxiv-2505.08678».theorem_pa1`: existence and conical shell localization under `(h1)`
  and `(h2)` via `theorem_t1_strict_norm`.
* `Papers.«arxiv-2505.08678».nonvacuity_theorem_pa1`: explicit witness at `p = 3/2`.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2505.08678`, lines
  675–899), `\label{pa1}`.

-/

public section

noncomputable section

namespace Papers.arxiv_2505_08678

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Topology

/-! ### Norm monotonicity on the energetic Harnack cone `bvpCone` -/

section ConeMonotonicity

local instance instIsFiniteMeasureUnitIntervalBVP :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

private lemma one_lt_toReal_main {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) : 1 < p.toReal := by
  simpa using ENNReal.toReal_strict_mono hp_top hp

private lemma toReal_pos_main {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) : 0 < p.toReal :=
  zero_lt_one.trans (one_lt_toReal_main hp hp_top)

private lemma ae_nonneg_d1p0_first_half {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : TauCeti.D1p0 volume unitIntervalOpen p} (hu : u ∈ bvpCone p) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) (1 / 2)),
      0 ≤ ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) : ℝ → ℝ) t := by
  rw [mem_bvpCone_iff] at hu
  have hderiv_ae := ae_restrict_of_ae (ae_hasDerivAt_d1p0RepL u)
    (s := Set.Ioo (0 : ℝ) (1 / 2))
  filter_upwards [hderiv_ae, ae_restrict_mem measurableSet_Ioo] with t hderiv ht
  have ht_uIoc : t ∈ Set.uIoc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    exact ⟨ht.1, ht.2.le.trans (by norm_num)⟩
  have hslope : Tendsto
      (slope (fun r : ℝ ↦ d1p0RepL p u (Set.projIcc 0 1 zero_le_one r)) t)
      (𝓝[>] t)
      (𝓝 (((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) : ℝ → ℝ) t)) :=
    (hderiv ht_uIoc).tendsto_slope.mono_left (nhdsWithin_mono t fun _ hx ↦ ne_of_gt hx)
  have hev : ∀ᶠ s in 𝓝[>] t, 0 ≤ slope
      (fun r : ℝ ↦ d1p0RepL p u (Set.projIcc 0 1 zero_le_one r)) t s := by
    filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨(ht.1.trans hs.1).le, hs.2.le.trans (by norm_num)⟩
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩
    have hproj_s : Set.projIcc 0 1 zero_le_one s = ⟨s, hs_icc⟩ := by
      ext; simp [Set.projIcc_of_mem zero_le_one hs_icc]
    have hproj_t : Set.projIcc 0 1 zero_le_one t = ⟨t, ht_icc⟩ := by
      ext; simp [Set.projIcc_of_mem zero_le_one ht_icc]
    rw [slope_def_field, hproj_s, hproj_t]
    have hmono := hu.2.1 ⟨t, ht_icc⟩ ⟨s, hs_icc⟩ ht.2.le hs.2.le hs.1.le
    exact div_nonneg (sub_nonneg.mpr hmono) (sub_pos.mpr hs.1).le
  exact ge_of_tendsto hslope hev

private lemma ae_nonpos_d1p0_second_half {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : TauCeti.D1p0 volume unitIntervalOpen p} (hu : u ∈ bvpCone p) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (1 / 2 : ℝ) 1),
      ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) : ℝ → ℝ) t ≤ 0 := by
  rw [mem_bvpCone_iff] at hu
  have hderiv_ae := ae_restrict_of_ae (ae_hasDerivAt_d1p0RepL u)
    (s := Set.Ioo (1 / 2 : ℝ) 1)
  filter_upwards [hderiv_ae, ae_restrict_mem measurableSet_Ioo] with t hderiv ht
  have ht_uIoc : t ∈ Set.uIoc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans_lt ht.1, ht.2.le⟩
  have hslope : Tendsto
      (slope (fun r : ℝ ↦ d1p0RepL p u (Set.projIcc 0 1 zero_le_one r)) t)
      (𝓝[<] t)
      (𝓝 (((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) : ℝ → ℝ) t)) :=
    (hderiv ht_uIoc).tendsto_slope.mono_left (nhdsWithin_mono t fun _ hx ↦ ne_of_lt hx)
  have hev : ∀ᶠ s in 𝓝[<] t, slope
      (fun r : ℝ ↦ d1p0RepL p u (Set.projIcc 0 1 zero_le_one r)) t s ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1.le, (hs.2.trans ht.2).le⟩
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1.le, ht.2.le⟩
    have hproj_s : Set.projIcc 0 1 zero_le_one s = ⟨s, hs_icc⟩ := by
      ext; simp [Set.projIcc_of_mem zero_le_one hs_icc]
    have hproj_t : Set.projIcc 0 1 zero_le_one t = ⟨t, ht_icc⟩ := by
      ext; simp [Set.projIcc_of_mem zero_le_one ht_icc]
    rw [slope_def_field, hproj_s, hproj_t]
    let rs : Set.Icc (0 : ℝ) 1 := ⟨1 - s, sub_nonneg.mpr hs_icc.2, sub_le_self 1 hs_icc.1⟩
    let rt : Set.Icc (0 : ℝ) 1 := ⟨1 - t, sub_nonneg.mpr ht_icc.2, sub_le_self 1 ht_icc.1⟩
    have hmono := hu.2.1 rt rs (by dsimp only [rt]; linarith [ht.1])
      (by dsimp only [rs]; linarith [hs.1]) (by change 1 - t ≤ 1 - s; linarith [hs.2])
    have hsym_s := hu.2.2.1 ⟨s, hs_icc⟩
    have hsym_t := hu.2.2.1 ⟨t, ht_icc⟩
    have hge : d1p0RepL p u ⟨t, ht_icc⟩ ≤ d1p0RepL p u ⟨s, hs_icc⟩ := by
      calc
        d1p0RepL p u ⟨t, ht_icc⟩ = d1p0RepL p u rt := hsym_t.symm
        _ ≤ d1p0RepL p u rs := hmono
        _ = d1p0RepL p u ⟨s, hs_icc⟩ := hsym_s
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) (sub_neg.mpr hs.2).le
  exact le_of_tendsto hslope hev

private lemma intervalIntegrable_rpow_bvp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    IntervalIntegrable
      (fun t ↦ |(u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t| ^ p.toReal)
      volume a b := by
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  have hint : IntegrableOn (fun t ↦ |uLp t| ^ p.toReal) (Set.Ioo (0 : ℝ) 1) volume := by
    rw [IntegrableOn, ← coe_unitIntervalOpen]
    simpa only [Real.norm_eq_abs] using
      (Lp.memLp uLp).integrable_norm_rpow (zero_lt_one.trans hp).ne' hp_top
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact IntegrableOn.mono_set (IntegrableOn.congr_set_ae hint MeasureTheory.Ioo_ae_eq_Ioc.symm)
    (Set.Ioc_subset_Ioc ha hb)

/-- Monotonicity of the energetic norm on `bvpCone p`: if `u, v ∈ bvpCone p`, then `‖u‖ ≤ ‖u + v‖`,
under standard Lean axioms. -/
theorem norm_le_norm_add_of_mem_bvpCone {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {u v : TauCeti.D1p0 volume unitIntervalOpen p} (hu : u ∈ bvpCone p) (hv : v ∈ bvpCone p) :
    ‖u‖ ≤ ‖u + v‖ := by
  have hp_pos : 0 < p.toReal := toReal_pos_main hp hp_top
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  let vLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := v
  let uvLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u + v
  have huv_ae : (uvLp : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ uLp t + vLp t := by
    filter_upwards [Lp.coeFn_add uLp vLp] with t ht
    change (uLp + vLp) t = uLp t + vLp t
    simpa using ht
  have hint_u0 := intervalIntegrable_rpow_bvp hp hp_top u 0 (1 / 2) le_rfl (by norm_num)
    (by norm_num)
  have hint_u1 := intervalIntegrable_rpow_bvp hp hp_top u (1 / 2) 1 (by norm_num) (by norm_num)
    le_rfl
  have hint_uv0 := intervalIntegrable_rpow_bvp hp hp_top (u + v) 0 (1 / 2) le_rfl (by norm_num)
    (by norm_num)
  have hint_uv1 := intervalIntegrable_rpow_bvp hp hp_top (u + v) (1 / 2) 1 (by norm_num)
    (by norm_num) le_rfl
  have hfirst : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), |uLp t| ^ p.toReal ≤
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), |uvLp t| ^ p.toReal := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_u0 |>.congr_set_ae
        MeasureTheory.Ioo_ae_eq_Ioc)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_uv0 |>.congr_set_ae
        MeasureTheory.Ioo_ae_eq_Ioc) ?_
    have hsub : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 :=
      Set.Ioo_subset_Ioo_right (by norm_num)
    filter_upwards [ae_nonneg_d1p0_first_half hu, ae_nonneg_d1p0_first_half hv,
      ae_restrict_of_ae_restrict_of_subset hsub huv_ae] with t htu htv htuv
    have habs : |uLp t| ≤ |uvLp t| := by
      rw [htuv, abs_of_nonneg htu, abs_of_nonneg (add_nonneg htu htv)]
      linarith
    exact Real.rpow_le_rpow (abs_nonneg _) habs hp_pos.le
  have hsecond : ∫ t in (1 / 2 : ℝ)..1, |uLp t| ^ p.toReal ≤
      ∫ t in (1 / 2 : ℝ)..1, |uvLp t| ^ p.toReal := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_u1 |>.congr_set_ae
        MeasureTheory.Ioo_ae_eq_Ioc)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_uv1 |>.congr_set_ae
        MeasureTheory.Ioo_ae_eq_Ioc) ?_
    have hsub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
      Set.Ioo_subset_Ioo_left (by norm_num)
    filter_upwards [ae_nonpos_d1p0_second_half hu, ae_nonpos_d1p0_second_half hv,
      ae_restrict_of_ae_restrict_of_subset hsub huv_ae] with t htu htv htuv
    have habs : |uLp t| ≤ |uvLp t| := by
      rw [htuv, abs_of_nonpos htu, abs_of_nonpos (add_nonpos htu htv)]
      linarith
    exact Real.rpow_le_rpow (abs_nonneg _) habs hp_pos.le
  have hpow : ‖u‖ ^ p.toReal ≤ ‖u + v‖ ^ p.toReal := by
    rw [norm_rpow_eq_intervalIntegral_d1p0 hp_top u,
      norm_rpow_eq_intervalIntegral_d1p0 hp_top (u + v),
      ← intervalIntegral.integral_add_adjacent_intervals hint_u0 hint_u1,
      ← intervalIntegral.integral_add_adjacent_intervals hint_uv0 hint_uv1]
    exact add_le_add hfirst hsecond
  have hinv := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg u) _) hpow
    (by positivity : 0 ≤ 1 / p.toReal)
  rwa [one_div, Real.rpow_rpow_inv (norm_nonneg u) hp_pos.ne',
    Real.rpow_rpow_inv (norm_nonneg (u + v)) hp_pos.ne'] at hinv

/-- Right-hand monotonicity of the energetic norm on `bvpCone p`: if `u, v ∈ bvpCone p`, then
`‖v‖ ≤ ‖u + v‖`, under standard Lean axioms. -/
theorem norm_right_le_norm_add_of_mem_bvpCone {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {u v : TauCeti.D1p0 volume unitIntervalOpen p} (hu : u ∈ bvpCone p)
    (hv : v ∈ bvpCone p) :
    ‖v‖ ≤ ‖u + v‖ := by
  rw [add_comm]
  exact norm_le_norm_add_of_mem_bvpCone hp hp_top hv hu

end ConeMonotonicity

/-! ### Complete continuity, cone invariance `(H1)`, `(H2)`, and sphere estimates -/

section OperatorH1H2

local instance instIsFiniteMeasureUnitIntervalOp :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

/-- Complete continuity of `bvpSolutionOp hp hp_top hf : D_0^{1,p}(0, 1) → D_0^{1,p}(0, 1)`,
under standard Lean axioms. -/
theorem bvpSolutionOp_completelyContinuous {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {f : ℝ → ℝ} (hf : Continuous f) :
    IsCompletelyContinuous (bvpSolutionOp (p := p) hp hp_top hf) := by
  let : UniformConvexSpace (TauCeti.D1p0 volume unitIntervalOpen p) :=
    uniformConvexSpace_d1p0 hp hp_top
  let φ : ℝ → ℝ := fun t ↦ t ^ (p.toReal - 1)
  let hφ : IsNormalizationFn φ := d1p0_isNormalizationFn hp hp_top
  let h_refl := surjective_inclusionInDoubleDual_d1p0 hp hp_top
  let h_sv := d1p0_dualitySetPhi_subsingleton hp hp_top
  let G : C(Set.Icc (0 : ℝ) 1, ℝ) → TauCeti.D1p0 volume unitIntervalOpen p := fun g ↦
    @dualityInvPhi (TauCeti.D1p0 volume unitIntervalOpen p) _ _ φ hφ h_refl
      (uniformConvexSpace_d1p0 hp hp_top).toIsLocallyUniformlyConvex h_sv
      (cIccToDualD1p0 p (IntegralEquation.nemytskiiMap hf g))
  have hG_cont : Continuous G :=
    (pdm_inv_continuous hφ h_refl h_sv).comp
      ((cIccToDualD1p0 p).continuous.comp (IntegralEquation.continuous_nemytskiiMap hf))
  have hT_eq : bvpSolutionOp (p := p) hp hp_top hf = G ∘ d1p0RepL p := by
    funext u
    rw [bvpSolutionOp_def, bvpDualNemytskii_def, nemytskiiRep_def]
    rfl
  rw [isCompletelyContinuous_iff]
  refine ⟨hT_eq ▸ hG_cont.comp (d1p0RepL p).continuous, fun S hS ↦ ?_⟩
  have hK₀ : IsCompact (closure (d1p0RepL p '' S)) := isCompact_closure_d1p0RepL_image hp hS
  have himg_compact : IsCompact (G '' closure (d1p0RepL p '' S)) := hK₀.image hG_cont
  have hsub : bvpSolutionOp (p := p) hp hp_top hf '' S ⊆ G '' closure (d1p0RepL p '' S) := by
    rw [hT_eq, Set.image_comp]
    exact Set.image_mono subset_closure
  exact himg_compact.of_isClosed_subset isClosed_closure
    (closure_minimal hsub himg_compact.isClosed)

/-- Cone invariance `bvpSolutionOp ... (bvpCone p) ⊆ bvpCone p` when `f ≥ 0` and nondecreasing on
`[0, ∞)`, under standard Lean axioms. -/
theorem bvpSolutionOp_mapsTo_bvpCone {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) :
    Set.MapsTo (bvpSolutionOp (p := p) hp hp_top hf_cont) (bvpCone p) (bvpCone p) := by
  intro u hu
  obtain ⟨hu_nn, hu_mono, hu_symm, _⟩ := mem_bvpCone_iff.mp hu
  let v := bvpSolutionOp hp hp_top hf_cont u
  let g := nemytskiiRep hf_cont u
  have hJv : pLaplacianDual p hp hp_top v = cIccToDualD1p0 p g :=
    (pLaplacianDual_bvpSolutionOp hp hp_top hf_cont u).trans (bvpDualNemytskii_def p hf_cont u)
  have hg_nonneg : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ g t := fun t ↦ by
    rw [nemytskiiRep_apply]
    exact hf_nonneg _ (hu_nn t)
  have hg_symm : ∀ t : Set.Icc (0 : ℝ) 1,
      g ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = g t := fun t ↦ by
    rw [nemytskiiRep_apply, nemytskiiRep_apply, hu_symm t]
  have hg_mono : ∀ s t : Set.Icc (0 : ℝ) 1,
      s.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) → t.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) → s ≤ t → g s ≤ g t :=
    fun s t hs ht hst ↦ by
      rw [nemytskiiRep_apply, nemytskiiRep_apply]
      exact hf_mono (hu_nn s) (hu_nn t) (hu_mono s t hs.2.le ht.2.le hst)
  have hv_nonneg : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ d1p0RepL p v t :=
    d1p0RepL_nonneg_of_pLaplacianDual_eq_cIccToDualD1p0 hp hp_top hg_nonneg hJv
  have hv_symm : ∀ t : Set.Icc (0 : ℝ) 1,
      d1p0RepL p v ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = d1p0RepL p v t :=
    d1p0RepL_reflect_eq_of_pLaplacianDual_eq_cIccToDualD1p0 hp hp_top hg_symm hJv
  have hv_mono : ∀ s t : Set.Icc (0 : ℝ) 1,
      s.1 ≤ 1 / 2 → t.1 ≤ 1 / 2 → s ≤ t → d1p0RepL p v s ≤ d1p0RepL p v t :=
    fun s t _ ht hst ↦ d1p0RepL_monoOn_half_of_pLaplacianDual_eq hp hp_top hv_symm hg_nonneg hJv
      ht hst
  have hv_harnack : ∀ t : Set.Icc (0 : ℝ) 1, t.1 ≤ 1 / 2 →
      harnackPhi p t.1 * ‖v‖ ≤ d1p0RepL p v t := fun t ht ↦ by
    rw [harnackPhi_def]
    exact lemma_harnack hp hp_top hv_nonneg hv_symm hg_nonneg hg_mono hJv t ht
  rw [mem_bvpCone_iff]
  exact ⟨hv_nonneg, hv_mono, hv_symm, hv_harnack⟩

/-- Verification of `(H1)` for `bvpSolutionOp` on `bvpCone p`, under standard Lean axioms. -/
theorem hypH1_bvpSolutionOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) :
    HypH1 (bvpSolutionOp (p := p) hp hp_top hf_cont) (bvpCone p) := by
  rw [hypH1_iff]
  exact ⟨bvpSolutionOp_completelyContinuous hp hp_top hf_cont,
    bvpSolutionOp_mapsTo_bvpCone hp hp_top hf_cont hf_nonneg hf_mono⟩

/-- Lower bound for `⟨N_f(u), χ⟩` when `u, χ ∈ bvpCone p` and `β ∈ (0, 1/2)`:
`2 * ‖χ‖ * f (‖u‖ * ϕ(β)) * Φ ≤ bvpDualNemytskii p hf_cont u χ`, under standard Lean axioms. -/
theorem bvpDualNemytskii_pair_ge_of_mem_bvpCone {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) (hf_mono : MonotoneOn f (Set.Ici 0))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    {u χ : TauCeti.D1p0 volume unitIntervalOpen p} (hu : u ∈ bvpCone p) (hχ : χ ∈ bvpCone p) :
    2 * ‖χ‖ * f (‖u‖ * harnackPhi p β) * harnackPhiIntegral p β ≤
      bvpDualNemytskii p hf_cont u χ := by
  obtain ⟨hu_nn, hu_mono, hu_symm, hu_har⟩ := mem_bvpCone_iff.mp hu
  obtain ⟨hχ_nn, _, hχ_symm, hχ_har⟩ := mem_bvpCone_iff.mp hχ
  let F : ℝ → ℝ := fun t ↦
    f (d1p0RepL p u (Set.projIcc 0 1 zero_le_one t)) *
      d1p0RepL p χ (Set.projIcc 0 1 zero_le_one t)
  have hF_cont : Continuous F :=
    (hf_cont.comp ((d1p0RepL p u).continuous.comp continuous_projIcc)).mul
      ((d1p0RepL p χ).continuous.comp continuous_projIcc)
  have hF_nn : ∀ t : ℝ, 0 ≤ F t := fun t ↦
    mul_nonneg (hf_nonneg _ (hu_nn _)) (hχ_nn _)
  have hF_symm : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → F (1 - t) = F t := fun t ht ↦ by
    have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hproj1 : Set.projIcc 0 1 zero_le_one (1 - t) =
        ⟨1 - (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1).1, sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ := by
      ext; simp [Set.projIcc_of_mem zero_le_one h1t]
    have hproj0 : Set.projIcc 0 1 zero_le_one t = ⟨t, ht⟩ := by
      ext; simp [Set.projIcc_of_mem zero_le_one ht]
    dsimp only [F]
    rw [hproj1, hproj0, hu_symm ⟨t, ht⟩, hχ_symm ⟨t, ht⟩]
  have hint0 : IntervalIntegrable F volume 0 (1 / 2) :=
    hF_cont.intervalIntegrable 0 (1 / 2) (μ := volume)
  have hint1 : IntervalIntegrable F volume (1 / 2) 1 :=
    hF_cont.intervalIntegrable (1 / 2) 1 (μ := volume)
  have hint_0β : IntervalIntegrable F volume 0 β :=
    hF_cont.intervalIntegrable 0 β (μ := volume)
  have hint_βh : IntervalIntegrable F volume β (1 / 2) :=
    hF_cont.intervalIntegrable β (1 / 2) (μ := volume)
  have hhalf_eq : ∫ t in (1 / 2 : ℝ)..1, F t = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), F t := by
    have hcongr : ∫ t in (1 / 2 : ℝ)..1, F t = ∫ t in (1 / 2 : ℝ)..1, F (1 - t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      exact (hF_symm t ⟨by linarith [ht.1], ht.2⟩).symm
    rw [hcongr, intervalIntegral.integral_comp_sub_left F (1 : ℝ)]
    norm_num
  have hsplit1 : bvpDualNemytskii p hf_cont u χ = 2 * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), F t := by
    rw [bvpDualNemytskii_apply_eq_intervalIntegral hf_cont]
    change ∫ t in (0 : ℝ)..1, F t = 2 * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), F t
    rw [← intervalIntegral.integral_add_adjacent_intervals hint0 hint1, hhalf_eq]
    ring
  have hsplit2 : ∫ t in β..(1 / 2 : ℝ), F t ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), F t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0β hint_βh]
    have hnn_int : 0 ≤ ∫ t in (0 : ℝ)..β, F t :=
      intervalIntegral.integral_nonneg hβ0 fun t _ ↦ hF_nn t
    linarith
  have hphi_nn : 0 ≤ harnackPhi p β := harnackPhi_nonneg_of_mem_Icc p ⟨hβ0, hβ1.le⟩
  have hf_base_nn : 0 ≤ f (‖u‖ * harnackPhi p β) :=
    hf_nonneg _ (mul_nonneg (norm_nonneg _) hphi_nn)
  let c : ℝ := ‖χ‖ * f (‖u‖ * harnackPhi p β)
  have hc_nn : 0 ≤ c := mul_nonneg (norm_nonneg _) hf_base_nn
  have hmono_int : ∫ t in β..(1 / 2 : ℝ), c * harnackPhi p t ≤ ∫ t in β..(1 / 2 : ℝ), F t := by
    refine intervalIntegral.integral_mono_on hβ1.le
      ((continuous_const.mul (continuous_harnackPhi hp hp_top)).intervalIntegrable
        β (1 / 2) (μ := volume)) hint_βh fun t ht ↦ ?_
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ0.trans ht.1, ht.2.trans (by norm_num)⟩
    have hβ_icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ0, hβ1.le.trans (by norm_num)⟩
    have hproj_t : Set.projIcc 0 1 zero_le_one t = ⟨t, ht_icc⟩ := by
      ext; simp [Set.projIcc_of_mem zero_le_one ht_icc]
    have hu_t : ‖u‖ * harnackPhi p β ≤ d1p0RepL p u ⟨t, ht_icc⟩ := by
      have h1 := hu_har ⟨β, hβ_icc⟩ hβ1.le
      have h2 := hu_mono ⟨β, hβ_icc⟩ ⟨t, ht_icc⟩ hβ1.le ht.2 ht.1
      nlinarith
    have hχ_t : ‖χ‖ * harnackPhi p t ≤ d1p0RepL p χ ⟨t, ht_icc⟩ := by
      have h1 := hχ_har ⟨t, ht_icc⟩ ht.2
      nlinarith
    have hf_le : f (‖u‖ * harnackPhi p β) ≤ f (d1p0RepL p u ⟨t, ht_icc⟩) :=
      hf_mono (mul_nonneg (norm_nonneg _) hphi_nn) (hu_nn ⟨t, ht_icc⟩) hu_t
    have hφt_nn : 0 ≤ harnackPhi p t := harnackPhi_nonneg_of_mem_Icc p ⟨hβ0.trans ht.1, ht.2⟩
    dsimp only [c, F]
    rw [hproj_t]
    calc
      ‖χ‖ * f (‖u‖ * harnackPhi p β) * harnackPhi p t
          = f (‖u‖ * harnackPhi p β) * (‖χ‖ * harnackPhi p t) := by ring
      _ ≤ f (d1p0RepL p u ⟨t, ht_icc⟩) * d1p0RepL p χ ⟨t, ht_icc⟩ :=
          mul_le_mul hf_le hχ_t (mul_nonneg (norm_nonneg _) hφt_nn)
            (hf_nonneg _ (hu_nn ⟨t, ht_icc⟩))
  have hconst_int : ∫ t in β..(1 / 2 : ℝ), c * harnackPhi p t = c * harnackPhiIntegral p β := by
    rw [harnackPhiIntegral_def, intervalIntegral.integral_const_mul]
  rw [hconst_int] at hmono_int
  rw [hsplit1]
  have h1' : 2 * ‖χ‖ * f (‖u‖ * harnackPhi p β) * harnackPhiIntegral p β =
      2 * (c * harnackPhiIntegral p β) := by
    dsimp only [c]
    ring
  rw [h1']
  nlinarith

/-- Lower bound `2 * Φ * f (‖u‖ * ϕ(β)) ≤ ‖bvpSolutionOp hp hp_top hf_cont u‖ ^ (p.toReal - 1)`
for `u ∈ bvpCone p` and `β ∈ (0, 1/2)`, under standard Lean axioms. -/
theorem two_mul_phi_mul_le_norm_bvpSolutionOp_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) (hf_mono : MonotoneOn f (Set.Ici 0))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    {u : TauCeti.D1p0 volume unitIntervalOpen p} (hu : u ∈ bvpCone p) :
    2 * harnackPhiIntegral p β * f (‖u‖ * harnackPhi p β) ≤
      ‖bvpSolutionOp (p := p) hp hp_top hf_cont u‖ ^ (p.toReal - 1) := by
  let χ := tentD1p0 p hp_top
  have hχ_mem : χ ∈ bvpCone p := tentD1p0_mem_bvpCone hp hp_top
  have hχ_norm : ‖χ‖ = 1 := norm_tentD1p0 hp_top
  have hpair := bvpDualNemytskii_pair_ge_of_mem_bvpCone hp hp_top hf_cont hf_nonneg hf_mono
    hβ0 hβ1 hu hχ_mem
  rw [hχ_norm, mul_one] at hpair
  have hJ := pLaplacianDual_bvpSolutionOp hp hp_top hf_cont u
  have hop : bvpDualNemytskii p hf_cont u χ ≤
      ‖bvpSolutionOp hp hp_top hf_cont u‖ ^ (p.toReal - 1) := by
    rw [← hJ]
    calc
      pLaplacianDual p hp hp_top (bvpSolutionOp hp hp_top hf_cont u) χ
          ≤ ‖pLaplacianDual p hp hp_top (bvpSolutionOp hp hp_top hf_cont u) χ‖ := le_abs_self _
      _ ≤ ‖pLaplacianDual p hp hp_top (bvpSolutionOp hp hp_top hf_cont u)‖ * ‖χ‖ :=
          (pLaplacianDual p hp hp_top _).le_opNorm χ
      _ ≤ ‖bvpSolutionOp hp hp_top hf_cont u‖ ^ (p.toReal - 1) * 1 := by
          rw [hχ_norm]
          exact mul_le_mul_of_nonneg_right (norm_pLaplacianDual_le hp hp_top _) zero_le_one
      _ = ‖bvpSolutionOp hp hp_top hf_cont u‖ ^ (p.toReal - 1) := mul_one _
  linarith

/-- Verification of `(H2)` for `bvpSolutionOp` whenever `0 < f (r * ϕ(β))` and
`(nehariConeAnnulus (bvpEnergy p f) (bvpCone p) r R).Nonempty`, under standard Lean axioms. -/
theorem hypH2_bvpSolutionOp_of_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {β r R : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    (hr : 0 < r) (hf_pos : 0 < f (r * harnackPhi p β))
    (hne : (nehariConeAnnulus (bvpEnergy p f) (bvpCone p) r R).Nonempty) :
    HypH2 (bvpSolutionOp (p := p) hp hp_top hf_cont) (bvpEnergy p f) (bvpCone p) r R := by
  have hp_gt : 1 < p.toReal := one_lt_toReal_main hp hp_top
  have hpm1 : 0 < p.toReal - 1 := sub_pos.mpr hp_gt
  have hPhi : 0 < harnackPhiIntegral p β := harnackPhiIntegral_pos hp hp_top hβ0 hβ1
  have hphi_nn : 0 ≤ harnackPhi p β := harnackPhi_nonneg_of_mem_Icc p ⟨hβ0, hβ1.le⟩
  let δp : ℝ := 2 * harnackPhiIntegral p β * f (r * harnackPhi p β)
  have hδp : 0 < δp := by positivity
  let δ : ℝ := δp ^ (1 / (p.toReal - 1))
  have hδ : 0 < δ := Real.rpow_pos_of_pos hδp _
  rw [hypH2_iff_exists_pos_le hne]
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  rw [mem_nehariConeAnnulus_iff, mem_coneAnnulus_iff] at hu
  have hlow := two_mul_phi_mul_le_norm_bvpSolutionOp_rpow hp hp_top hf_cont hf_nonneg hf_mono
    hβ0 hβ1 hu.1.1
  have hf_le : f (r * harnackPhi p β) ≤ f (‖u‖ * harnackPhi p β) :=
    hf_mono (mul_nonneg hr.le hphi_nn) (mul_nonneg (norm_nonneg _) hphi_nn)
      (mul_le_mul_of_nonneg_right hu.1.2.1 hphi_nn)
  have hδp_le : δp ≤ ‖bvpSolutionOp hp hp_top hf_cont u‖ ^ (p.toReal - 1) := by
    have hmul : δp ≤ 2 * harnackPhiIntegral p β * f (‖u‖ * harnackPhi p β) :=
      mul_le_mul_of_nonneg_left hf_le (by positivity)
    exact hmul.trans hlow
  have hrpow := Real.rpow_le_rpow hδp.le hδp_le (by positivity : 0 ≤ 1 / (p.toReal - 1))
  have hlhs : δp ^ (1 / (p.toReal - 1)) = δ := rfl
  have hrhs : (‖bvpSolutionOp hp hp_top hf_cont u‖ ^ (p.toReal - 1)) ^ (1 / (p.toReal - 1)) =
      ‖bvpSolutionOp hp hp_top hf_cont u‖ := by
    rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hpm1.ne']
  rwa [hlhs, hrhs] at hrpow

/-- Norm contraction on the inner sphere: under the first inequality of `(h1)`, every `u ∈ K`
with `‖u‖ = r` satisfies `‖bvpSolutionOp ... u‖ < r`, under standard Lean axioms. -/
theorem norm_bvpSolutionOp_lt_of_norm_eq_r {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) (hf_mono : MonotoneOn f (Set.Ici 0))
    {β r R : ℝ} (hr : 0 < r) (h1 : HypH1BVP p f β r R)
    {u : TauCeti.D1p0 volume unitIntervalOpen p} (hu : u ∈ bvpCone p) (hnorm : ‖u‖ = r) :
    ‖bvpSolutionOp (p := p) hp hp_top hf_cont u‖ < r := by
  obtain ⟨hu_nn, _, _, _⟩ := mem_bvpCone_iff.mp hu
  have hp_gt : 1 < p.toReal := one_lt_toReal_main hp hp_top
  have hpm1 : 0 < p.toReal - 1 := sub_pos.mpr hp_gt
  let v := bvpSolutionOp hp hp_top hf_cont u
  have hv_norm : ‖pLaplacianDual p hp hp_top v‖ = ‖v‖ ^ (p.toReal - 1) := by
    rw [pLaplacianDual_eq_dualityMapPhi hp hp_top v, norm_dualityMapPhi]
  have hJv : pLaplacianDual p hp hp_top v = cIccToDualD1p0 p (nemytskiiRep hf_cont u) :=
    (pLaplacianDual_bvpSolutionOp hp hp_top hf_cont u).trans (bvpDualNemytskii_def p hf_cont u)
  have hg_norm : ‖nemytskiiRep hf_cont u‖ ≤ f r := by
    refine (ContinuousMap.norm_le _ (hf_nonneg r hr.le)).mpr fun t ↦ ?_
    rw [nemytskiiRep_apply, Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _ (hu_nn t))]
    have hut_le : d1p0RepL p u t ≤ r := by
      have h1' := (le_abs_self _).trans (abs_d1p0RepL_le_norm u t)
      linarith
    exact hf_mono (hu_nn t) hr.le hut_le
  have hpow_lt : ‖v‖ ^ (p.toReal - 1) < r ^ (p.toReal - 1) := by
    calc
      ‖v‖ ^ (p.toReal - 1) = ‖pLaplacianDual p hp hp_top v‖ := hv_norm.symm
      _ = ‖cIccToDualD1p0 p (nemytskiiRep hf_cont u)‖ := by rw [hJv]
      _ ≤ sobolevConst p * ‖nemytskiiRep hf_cont u‖ :=
          norm_cIccToDualD1p0_le_sobolevConst hp_top _
      _ ≤ sobolevConst p * f r := mul_le_mul_of_nonneg_left hg_norm (sobolevConst_pos hp_top).le
      _ < r ^ (p.toReal - 1) := h1.sobolevConst_mul_lt hp_top hr
  have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg v) _) hpow_lt
    (by positivity : 0 < 1 / (p.toReal - 1))
  rwa [one_div, Real.rpow_rpow_inv (norm_nonneg v) hpm1.ne',
    Real.rpow_rpow_inv hr.le hpm1.ne'] at hrpow

/-- Norm expansion on the outer sphere: under the second inequality of `(h1)`, every `u ∈ K`
with `‖u‖ = R` satisfies `R < ‖bvpSolutionOp ... u‖`, under standard Lean axioms. -/
theorem lt_norm_bvpSolutionOp_of_norm_eq_R {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) (hf_mono : MonotoneOn f (Set.Ici 0))
    {β r R : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) (hR : 0 < R) (h1 : HypH1BVP p f β r R)
    {u : TauCeti.D1p0 volume unitIntervalOpen p} (hu : u ∈ bvpCone p) (hnorm : ‖u‖ = R) :
    R < ‖bvpSolutionOp (p := p) hp hp_top hf_cont u‖ := by
  have hp_gt : 1 < p.toReal := one_lt_toReal_main hp hp_top
  have hpm1 : 0 < p.toReal - 1 := sub_pos.mpr hp_gt
  have hlow := two_mul_phi_mul_le_norm_bvpSolutionOp_rpow hp hp_top hf_cont hf_nonneg hf_mono
    hβ0 hβ1 hu
  rw [hnorm] at hlow
  have hlt : R ^ (p.toReal - 1) < ‖bvpSolutionOp hp hp_top hf_cont u‖ ^ (p.toReal - 1) :=
    (h1.lt_two_mul_phi_mul hp hp_top hβ0 hβ1 hR).trans_le hlow
  have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg hR.le _) hlt
    (by positivity : 0 < 1 / (p.toReal - 1))
  rwa [one_div, Real.rpow_rpow_inv hR.le hpm1.ne',
    Real.rpow_rpow_inv (norm_nonneg _) hpm1.ne'] at hrpow

end OperatorH1H2

/-! ### Ray derivative formula, `(H3)` under `(h1)+(h2)`, and `Theorem pa1` -/

section RayDerivativeAndPa1

local instance instIsFiniteMeasureUnitIntervalPa1 :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

/-- Positive homogeneity of `pLaplacianDual` in the first argument for `0 ≤ σ`:
`pLaplacianDual p hp hp_top (σ • u) v = σ ^ (p.toReal - 1) * pLaplacianDual p hp hp_top u v`,
under standard Lean axioms. -/
theorem pLaplacianDual_smul_left {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {σ : ℝ} (hσ : 0 ≤ σ) (u v : TauCeti.D1p0 volume unitIntervalOpen p) :
    pLaplacianDual p hp hp_top (σ • u) v =
      σ ^ (p.toReal - 1) * pLaplacianDual p hp hp_top u v := by
  have hp_gt : 1 < p.toReal := one_lt_toReal_main hp hp_top
  have hpm1 : 0 < p.toReal - 1 := sub_pos.mpr hp_gt
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · simp [Real.zero_rpow hpm1.ne', pLaplacianDual_zero]
  · rw [pLaplacianDual_def, pLaplacianDual_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
    filter_upwards [Lp.coeFn_smul σ uLp] with t ht
    have hsu : ((σ • u : TauCeti.D1p0 volume unitIntervalOpen p) :
        Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t = σ * uLp t := by
      change (σ • uLp) t = σ * uLp t
      simpa using ht
    change TauCeti.PDE.pLaplaceVec p.toReal
        (((σ • u : TauCeti.D1p0 volume unitIntervalOpen p) :
          Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t) *
        (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t =
      σ ^ (p.toReal - 1) * (TauCeti.PDE.pLaplaceVec p.toReal (uLp t) *
        (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t)
    rw [hsu, TauCeti.PDE.pLaplaceVec_def, TauCeti.PDE.pLaplaceVec_def, smul_eq_mul, smul_eq_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hσ_pos,
      Real.mul_rpow hσ_pos.le (abs_nonneg _)]
    have hpow : σ ^ (p.toReal - 2) * σ = σ ^ (p.toReal - 1) := by
      have heq : p.toReal - 2 + 1 = p.toReal - 1 := by ring
      rw [← Real.rpow_add_one hσ_pos.ne', heq]
    calc
      σ ^ (p.toReal - 2) * |uLp t| ^ (p.toReal - 2) * (σ * uLp t) *
          (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t
          = (σ ^ (p.toReal - 2) * σ) * (|uLp t| ^ (p.toReal - 2) * uLp t *
            (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t) := by ring
      _ = σ ^ (p.toReal - 1) * (|uLp t| ^ (p.toReal - 2) * uLp t *
            (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t) := by rw [hpow]

/-- Explicit derivative formula for `rayEnergy (bvpEnergy p f) u` at `σ ≥ 0`:
`α_u'(σ) = σ ^ (p - 1) * ‖u‖ ^ p - ∫_0^1 f(σ * u(t)) * u(t) dt`, under standard Lean axioms. -/
theorem deriv_rayEnergy_bvpEnergy {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (u : TauCeti.D1p0 volume unitIntervalOpen p)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    deriv (rayEnergy (bvpEnergy p f) u) σ =
      σ ^ (p.toReal - 1) * ‖u‖ ^ p.toReal -
        ∫ t in (0 : ℝ)..1,
          f (σ * d1p0RepL p u (Set.projIcc 0 1 zero_le_one t)) *
            d1p0RepL p u (Set.projIcc 0 1 zero_le_one t) := by
  rw [deriv_rayEnergy_of_contDiff (contDiff_bvpEnergy hp hp_top hf_cont),
    fderiv_bvpEnergy hp hp_top hf_cont, sub_apply,
    pLaplacianDual_smul_left hp hp_top hσ u u, pLaplacianDual_apply_self hp hp_top u,
    bvpDualNemytskii_apply_eq_intervalIntegral hf_cont]
  simp [map_smul, ContinuousMap.smul_apply, smul_eq_mul]

/-- Normalized ray-derivative factorization `α_u'(σ) = ‖u‖ * ((σ ‖u‖)^(p-1) - ∫_0^1 f(σ ‖u‖ w) w)`
for `u ≠ 0` and `σ ≥ 0`, where `w = ‖u‖⁻¹ • u`, under standard Lean axioms. -/
theorem deriv_rayEnergy_bvpEnergy_factor {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) {u : TauCeti.D1p0 volume unitIntervalOpen p}
    (hu_ne : u ≠ 0) {σ : ℝ} (hσ : 0 ≤ σ) :
    let w := ‖u‖⁻¹ • u
    deriv (rayEnergy (bvpEnergy p f) u) σ =
      ‖u‖ * ((σ * ‖u‖) ^ (p.toReal - 1) -
        ∫ t in (0 : ℝ)..1,
          f (σ * ‖u‖ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
            d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) := by
  have hp_gt : 1 < p.toReal := one_lt_toReal_main hp hp_top
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let w := ‖u‖⁻¹ • u
  rw [deriv_rayEnergy_bvpEnergy hp hp_top hf_cont u hσ]
  have hrpow_lhs : σ ^ (p.toReal - 1) * ‖u‖ ^ p.toReal =
      ‖u‖ * (σ * ‖u‖) ^ (p.toReal - 1) := by
    rw [Real.mul_rpow hσ hu_pos.le]
    have hup : ‖u‖ ^ p.toReal = ‖u‖ * ‖u‖ ^ (p.toReal - 1) := by
      have heq : (p.toReal - 1) + 1 = p.toReal := by ring
      calc
        ‖u‖ ^ p.toReal = ‖u‖ ^ ((p.toReal - 1) + 1) := by rw [heq]
        _ = ‖u‖ ^ (p.toReal - 1) * ‖u‖ := Real.rpow_add_one hu_pos.ne' _
        _ = ‖u‖ * ‖u‖ ^ (p.toReal - 1) := mul_comm _ _
    rw [hup]
    ring
  have hrpow_rhs :
      ∫ t in (0 : ℝ)..1, f (σ * d1p0RepL p u (Set.projIcc 0 1 zero_le_one t)) *
          d1p0RepL p u (Set.projIcc 0 1 zero_le_one t) =
        ‖u‖ * ∫ t in (0 : ℝ)..1, f (σ * ‖u‖ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
          d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hw_eq : d1p0RepL p u (Set.projIcc 0 1 zero_le_one t) =
        ‖u‖ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) := by
      dsimp only [w]
      rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hu_pos.ne', one_mul]
    rw [hw_eq]
    ring_nf
  rw [hrpow_lhs, hrpow_rhs]
  ring

/-- Bound `∫_0^1 w(t) dt ≤ sobolevConst p` for unit-norm `w ∈ bvpCone p`, under standard Lean
axioms. -/
theorem integral_d1p0RepL_le_sobolevConst {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {w : TauCeti.D1p0 volume unitIntervalOpen p} (hw : w ∈ bvpCone p) (hw_norm : ‖w‖ = 1) :
    ∫ t in (0 : ℝ)..1, d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) ≤ sobolevConst p := by
  rw [mem_bvpCone_iff] at hw
  have heq : ∫ t in (0 : ℝ)..1, d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) =
      ∫ t in Set.Ioo (0 : ℝ) 1, ‖d1p0ValueL p w t‖ := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [d1p0ValueL_ae_eq_d1p0RepL w] with t ht
    rw [ht, Real.norm_of_nonneg (hw.1 _)]
  have h1 : ∫ t in Set.Ioo (0 : ℝ) 1, ‖d1p0ValueL p w t‖ ≤ ‖d1p0ValueL p w‖ := by
    have h := MeasureTheory.Lp.integral_norm_le_mul_norm (d1p0ValueL p w)
    simp only [Measure.restrict_apply_univ, coe_unitIntervalOpen, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, ENNReal.one_rpow, ENNReal.toReal_one, one_mul] at h
    exact h
  have h2 := norm_d1p0ValueL_le_sobolevConst_mul_norm hp_top w
  rw [hw_norm, mul_one] at h2
  linarith

/-- Left-endpoint ray derivative positivity `0 < deriv (rayEnergy (bvpEnergy p f) u) (r / ‖u‖)`
under the first inequality of `(h1)`, under standard Lean axioms. -/
theorem deriv_rayEnergy_bvpEnergy_r_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {β r R : ℝ} (hr : 0 < r) (h1 : HypH1BVP p f β r R)
    {u : TauCeti.D1p0 volume unitIntervalOpen p} (hu_cone : u ∈ bvpCone p) (hu_ne : u ≠ 0) :
    0 < deriv (rayEnergy (bvpEnergy p f) u) (r / ‖u‖) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let w := ‖u‖⁻¹ • u
  have hw_cone : w ∈ bvpCone p := (isProperConvexCone_bvpCone p).smul_mem (inv_nonneg.mpr hu_pos.le)
    hu_cone
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hw_nn : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ d1p0RepL p w t := (mem_bvpCone_iff.mp hw_cone).1
  have hσ_nn : 0 ≤ r / ‖u‖ := div_nonneg hr.le hu_pos.le
  rw [deriv_rayEnergy_bvpEnergy_factor hp hp_top hf_cont hu_ne hσ_nn, div_mul_cancel₀ _ hu_pos.ne']
  have hint_w : IntervalIntegrable
      (fun t ↦ d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) volume 0 1 :=
    ((d1p0RepL p w).continuous.comp continuous_projIcc).intervalIntegrable 0 1 (μ := volume)
  have hint_fw : IntervalIntegrable
      (fun t ↦ f (r * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
        d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) volume 0 1 :=
    ((hf_cont.comp (continuous_const.mul ((d1p0RepL p w).continuous.comp continuous_projIcc))).mul
      ((d1p0RepL p w).continuous.comp continuous_projIcc)).intervalIntegrable 0 1 (μ := volume)
  have hint_le : ∫ t in (0 : ℝ)..1,
        f (r * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
          d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) ≤
      f r * ∫ t in (0 : ℝ)..1, d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one hint_fw
      (hint_w.const_mul (f r)) fun t _ ↦ ?_
    have hw_le : d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) ≤ 1 := by
      have h1' := (le_abs_self _).trans (abs_d1p0RepL_le_norm w (Set.projIcc 0 1 zero_le_one t))
      linarith
    have hrw_nn : 0 ≤ r * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) :=
      mul_nonneg hr.le (hw_nn _)
    have hrw_le : r * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) ≤ r := by nlinarith
    exact mul_le_mul_of_nonneg_right (hf_mono hrw_nn hr.le hrw_le) (hw_nn _)
  have hmul_le : f r * ∫ t in (0 : ℝ)..1, d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) ≤
      sobolevConst p * f r := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (integral_d1p0RepL_le_sobolevConst hp_top hw_cone hw_norm)
      (hf_nonneg r hr.le)
  have hlt := h1.sobolevConst_mul_lt hp_top hr
  exact mul_pos hu_pos (by linarith)

/-- Right-endpoint ray derivative negativity `deriv (rayEnergy (bvpEnergy p f) u) (R / ‖u‖) < 0`
under the second inequality of `(h1)`, under standard Lean axioms. -/
theorem deriv_rayEnergy_bvpEnergy_R_neg {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {β r R : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    (hR : 0 < R) (h1 : HypH1BVP p f β r R)
    {u : TauCeti.D1p0 volume unitIntervalOpen p} (hu_cone : u ∈ bvpCone p) (hu_ne : u ≠ 0) :
    deriv (rayEnergy (bvpEnergy p f) u) (R / ‖u‖) < 0 := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let w := ‖u‖⁻¹ • u
  have hw_cone : w ∈ bvpCone p := (isProperConvexCone_bvpCone p).smul_mem (inv_nonneg.mpr hu_pos.le)
    hu_cone
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hσ_nn : 0 ≤ R / ‖u‖ := div_nonneg hR.le hu_pos.le
  rw [deriv_rayEnergy_bvpEnergy_factor hp hp_top hf_cont hu_ne hσ_nn, div_mul_cancel₀ _ hu_pos.ne']
  have hR_pair := bvpDualNemytskii_pair_ge_of_mem_bvpCone hp hp_top hf_cont hf_nonneg hf_mono
    hβ0 hβ1 ((isProperConvexCone_bvpCone p).smul_mem hR.le hw_cone) hw_cone
  have hRw_norm : ‖R • w‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, hw_norm, mul_one]
  rw [hw_norm, hRw_norm, mul_one, bvpDualNemytskii_apply_eq_intervalIntegral hf_cont] at hR_pair
  have hge : 2 * harnackPhiIntegral p β * f (R * harnackPhi p β) ≤
      ∫ t in (0 : ℝ)..1, f (R * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
        d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) := by
    have h1' : ∫ t in (0 : ℝ)..1,
        f (d1p0RepL p (R • w) (Set.projIcc 0 1 zero_le_one t)) *
          d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) =
        ∫ t in (0 : ℝ)..1, f (R * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
          d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    linarith
  have hlt := h1.lt_two_mul_phi_mul hp hp_top hβ0 hβ1 hR
  exact mul_neg_of_pos_of_neg hu_pos (by linarith)

private lemma d1p0RepL_pos_on_Ioc_half {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : TauCeti.D1p0 volume unitIntervalOpen p} (hw_cone : w ∈ bvpCone p) (hw_norm : ‖w‖ = 1)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    0 < d1p0RepL p w ⟨t, ht.1.le, ht.2.trans (by norm_num)⟩ := by
  obtain ⟨_, hw_mono, _, hw_har⟩ := mem_bvpCone_iff.mp hw_cone
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · have hq : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have hphi : 0 < harnackPhi p (1 / 4) := harnackPhi_pos_of_mem_Ioo p ⟨by norm_num, by norm_num⟩
    have h1 := hw_har ⟨1 / 4, hq⟩ (by norm_num)
    have h2 := hw_mono ⟨1 / 4, hq⟩ ⟨1 / 2, ht.1.le, by norm_num⟩ (by norm_num) (by norm_num)
      (by change (1 / 4 : ℝ) ≤ 1 / 2; norm_num)
    rw [hw_norm, mul_one] at h1
    linarith
  · have hphi : 0 < harnackPhi p t := harnackPhi_pos_of_mem_Ioo p ⟨ht.1, ht_lt⟩
    have h1 := hw_har ⟨t, ht.1.le, ht.2.trans (by norm_num)⟩ ht.2
    rw [hw_norm, mul_one] at h1
    linarith

private lemma deriv_rayEnergy_factor_h {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) {u : TauCeti.D1p0 volume unitIntervalOpen p}
    (hu_ne : u ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    let w := ‖u‖⁻¹ • u
    let γ := σ * ‖u‖
    deriv (rayEnergy (bvpEnergy p f) u) σ =
      σ ^ (p.toReal - 1) * ‖u‖ ^ p.toReal *
        (1 - ∫ t in (0 : ℝ)..1,
          (f (γ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) / γ ^ (p.toReal - 1)) *
            d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let w := ‖u‖⁻¹ • u
  let γ := σ * ‖u‖
  have hγ_pos : 0 < γ := mul_pos hσ hu_pos
  have hγ_pow : γ ^ (p.toReal - 1) = σ ^ (p.toReal - 1) * ‖u‖ ^ (p.toReal - 1) :=
    Real.mul_rpow hσ.le hu_pos.le
  have hγ_pow_ne : γ ^ (p.toReal - 1) ≠ 0 := (Real.rpow_pos_of_pos hγ_pos _).ne'
  rw [deriv_rayEnergy_bvpEnergy_factor hp hp_top hf_cont hu_ne hσ.le]
  have hdiv_int :
      (∫ t in (0 : ℝ)..1,
          (f (γ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) / γ ^ (p.toReal - 1)) *
            d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) =
        (γ ^ (p.toReal - 1))⁻¹ *
          ∫ t in (0 : ℝ)..1, f (γ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
            d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hup : ‖u‖ ^ p.toReal = ‖u‖ * ‖u‖ ^ (p.toReal - 1) := by
    have heq : (p.toReal - 1) + 1 = p.toReal := by ring
    calc
      ‖u‖ ^ p.toReal = ‖u‖ ^ ((p.toReal - 1) + 1) := by rw [heq]
      _ = ‖u‖ ^ (p.toReal - 1) * ‖u‖ := Real.rpow_add_one hu_pos.ne' _
      _ = ‖u‖ * ‖u‖ ^ (p.toReal - 1) := mul_comm _ _
  have hcomm : σ ^ (p.toReal - 1) * ‖u‖ ^ p.toReal = ‖u‖ * γ ^ (p.toReal - 1) := by
    rw [hup, hγ_pow]
    ring
  dsimp only
  change ‖u‖ * (γ ^ (p.toReal - 1) -
      ∫ t in (0 : ℝ)..1, f (γ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
        d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) =
    σ ^ (p.toReal - 1) * ‖u‖ ^ p.toReal *
      (1 - ∫ t in (0 : ℝ)..1,
        (f (γ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) / γ ^ (p.toReal - 1)) *
          d1p0RepL p w (Set.projIcc 0 1 zero_le_one t))
  rw [hdiv_int, hcomm]
  calc
    ‖u‖ * (γ ^ (p.toReal - 1) -
        ∫ t in (0 : ℝ)..1, f (γ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
          d1p0RepL p w (Set.projIcc 0 1 zero_le_one t))
        = ‖u‖ * γ ^ (p.toReal - 1) * 1 -
          ‖u‖ * (γ ^ (p.toReal - 1) * (γ ^ (p.toReal - 1))⁻¹) *
            ∫ t in (0 : ℝ)..1, f (γ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
              d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) := by
          rw [mul_inv_cancel₀ hγ_pow_ne]; ring
    _ = ‖u‖ * γ ^ (p.toReal - 1) *
          (1 - (γ ^ (p.toReal - 1))⁻¹ *
            ∫ t in (0 : ℝ)..1, f (γ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) *
              d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) := by ring

/-- Verification of `(H3)` for `bvpEnergy p f` on `bvpCone p` under `(h1)` and `(h2)`,
under standard Lean axioms. -/
theorem hypH3_bvpEnergy_of_h2 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {β r R : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    (hr : 0 < r) (hrR : r < R) (h1 : HypH1BVP p f β r R) (h2 : HypH2BVP p f R) :
    HypH3 (bvpEnergy p f) (bvpCone p) r R := by
  have hp_pos : 0 < p.toReal := toReal_pos_main hp hp_top
  rw [hypH3_iff]
  intro u hu
  obtain ⟨hu_cone, hu_ne⟩ := hu
  rw [Set.mem_singleton_iff] at hu_ne
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let w := ‖u‖⁻¹ • u
  have hw_cone : w ∈ bvpCone p := (isProperConvexCone_bvpCone p).smul_mem (inv_nonneg.mpr hu_pos.le)
    hu_cone
  have hw_symm : ∀ t : Set.Icc (0 : ℝ) 1,
      d1p0RepL p w ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = d1p0RepL p w t :=
    (mem_bvpCone_iff.mp hw_cone).2.2.1
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  let h : ℝ → ℝ := fun γ ↦ 1 - ∫ t in (0 : ℝ)..1,
    (f (γ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) / γ ^ (p.toReal - 1)) *
      d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)
  have hrel : ∀ σ : ℝ, 0 < σ → deriv (rayEnergy (bvpEnergy p f) u) σ =
      σ ^ (p.toReal - 1) * ‖u‖ ^ p.toReal * h (σ * ‖u‖) := fun σ hσ ↦
    deriv_rayEnergy_factor_h hp hp_top hf_cont hu_ne hσ
  have hr_pos : 0 < h r := by
    have hdrv := deriv_rayEnergy_bvpEnergy_r_pos hp hp_top hf_cont hf_nonneg hf_mono hr h1
      hu_cone hu_ne
    have hσ : 0 < r / ‖u‖ := div_pos hr hu_pos
    rw [hrel (r / ‖u‖) hσ, div_mul_cancel₀ _ hu_pos.ne'] at hdrv
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hdrv
  have hR_neg : h R < 0 := by
    have hdrv := deriv_rayEnergy_bvpEnergy_R_neg hp hp_top hf_cont hf_nonneg hf_mono hβ0 hβ1
      (hr.trans hrR) h1 hu_cone hu_ne
    have hσ : 0 < R / ‖u‖ := div_pos (hr.trans hrR) hu_pos
    have hfac_pos : 0 < (R / ‖u‖) ^ (p.toReal - 1) * ‖u‖ ^ p.toReal :=
      mul_pos (Real.rpow_pos_of_pos hσ _) (Real.rpow_pos_of_pos hu_pos _)
    rw [hrel (R / ‖u‖) hσ, div_mul_cancel₀ _ hu_pos.ne'] at hdrv
    exact (mul_neg_iff.mp hdrv).elim (fun h' ↦ h'.2) (fun h' ↦ False.elim (lt_asymm h'.1 hfac_pos))
  have hcont : ContinuousOn h (Set.Icc r R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g_param : Set.Icc r R → ℝ → ℝ := fun γ t ↦
      (f (γ.1 * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) / γ.1 ^ (p.toReal - 1)) *
        d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)
    have hunc : Continuous (Function.uncurry g_param) := by
      have hγ_pos : ∀ γ : Set.Icc r R, γ.1 ^ (p.toReal - 1) ≠ 0 := fun γ ↦
        (Real.rpow_pos_of_pos (hr.trans_le γ.2.1) _).ne'
      have hf1 : Continuous (fun q : Set.Icc r R × ℝ ↦
          f (q.1.1 * d1p0RepL p w (Set.projIcc 0 1 zero_le_one q.2))) :=
        hf_cont.comp ((continuous_subtype_val.comp continuous_fst).mul
          ((d1p0RepL p w).continuous.comp (continuous_projIcc.comp continuous_snd)))
      have hf2 : Continuous (fun q : Set.Icc r R × ℝ ↦ q.1.1 ^ (p.toReal - 1)) :=
        (continuous_subtype_val.comp continuous_fst).rpow_const fun q ↦
          Or.inl (hr.trans_le q.1.2.1).ne'
      exact (hf1.div hf2 fun q ↦ hγ_pos q.1).mul
        ((d1p0RepL p w).continuous.comp (continuous_projIcc.comp continuous_snd))
    have hint_c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := (0 : ℝ)) hunc (continuous_const (y := (1 : ℝ)))
    exact continuous_const.sub hint_c
  have hanti : StrictAntiOn h (Set.Icc r R) := by
    intro γ₁ hγ₁ γ₂ hγ₂ hlt
    have hγ₁_pos : 0 < γ₁ := hr.trans_le hγ₁.1
    have hγ₂_pos : 0 < γ₂ := hr.trans_le (hγ₁.1.trans hlt.le)
    let d : ℝ → ℝ := fun t ↦
      (f (γ₂ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) / γ₂ ^ (p.toReal - 1) -
        f (γ₁ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) / γ₁ ^ (p.toReal - 1)) *
          d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)
    have hd_cont : Continuous d := by
      have hw_c := (d1p0RepL p w).continuous.comp (continuous_projIcc (h := zero_le_one))
      exact (((hf_cont.comp (continuous_const.mul hw_c)).div_const _).sub
        ((hf_cont.comp (continuous_const.mul hw_c)).div_const _)).mul hw_c
    have hd_symm : ∀ t ∈ Set.Icc (0 : ℝ) 1, d (1 - t) = d t := fun t ht ↦ by
      have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hproj1 : Set.projIcc 0 1 zero_le_one (1 - t) =
          ⟨1 - (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1).1, sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ := by
        ext; simp [Set.projIcc_of_mem zero_le_one h1t]
      have hproj0 : Set.projIcc 0 1 zero_le_one t = ⟨t, ht⟩ := by
        ext; simp [Set.projIcc_of_mem zero_le_one ht]
      dsimp only [d]
      rw [hproj1, hproj0, hw_symm ⟨t, ht⟩]
    have hdiff_eq : h γ₁ - h γ₂ = 2 * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), d t := by
      have hi1 : IntervalIntegrable (fun t ↦
          (f (γ₂ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) / γ₂ ^ (p.toReal - 1)) *
            d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) volume 0 1 := by
        have hw_c := (d1p0RepL p w).continuous.comp (continuous_projIcc (h := zero_le_one))
        exact (((hf_cont.comp (continuous_const.mul hw_c)).div_const _).mul
          hw_c).intervalIntegrable 0 1 (μ := volume)
      have hi2 : IntervalIntegrable (fun t ↦
          (f (γ₁ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) / γ₁ ^ (p.toReal - 1)) *
            d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) volume 0 1 := by
        have hw_c := (d1p0RepL p w).continuous.comp (continuous_projIcc (h := zero_le_one))
        exact (((hf_cont.comp (continuous_const.mul hw_c)).div_const _).mul
          hw_c).intervalIntegrable 0 1 (μ := volume)
      have hd_int : ∫ t in (0 : ℝ)..1, d t = h γ₁ - h γ₂ := by
        dsimp only [h, d]
        have hsub := intervalIntegral.integral_sub hi1 hi2
        have heq_f : (fun t ↦
            (f (γ₂ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) / γ₂ ^ (p.toReal - 1) -
              f (γ₁ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) / γ₁ ^ (p.toReal - 1)) *
                d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) = fun t ↦
            (f (γ₂ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) / γ₂ ^ (p.toReal - 1)) *
                d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) -
              (f (γ₁ * d1p0RepL p w (Set.projIcc 0 1 zero_le_one t)) / γ₁ ^ (p.toReal - 1)) *
                d1p0RepL p w (Set.projIcc 0 1 zero_le_one t) := by
          funext t; ring
        rw [heq_f, hsub]
        ring
      have hhalf_d : ∫ t in (1 / 2 : ℝ)..1, d t = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), d t := by
        have hcongr : ∫ t in (1 / 2 : ℝ)..1, d t = ∫ t in (1 / 2 : ℝ)..1, d (1 - t) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
          exact (hd_symm t ⟨by linarith [ht.1], ht.2⟩).symm
        rw [hcongr, intervalIntegral.integral_comp_sub_left d (1 : ℝ)]
        norm_num
      rw [← hd_int, ← intervalIntegral.integral_add_adjacent_intervals
        (hd_cont.intervalIntegrable 0 (1 / 2) (μ := volume))
        (hd_cont.intervalIntegrable (1 / 2) 1 (μ := volume)), hhalf_d]
      ring
    have hd_pos_ioc : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), 0 < d t := by
      intro t ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans (by norm_num)⟩
      have hproj : Set.projIcc 0 1 zero_le_one t = ⟨t, ht_icc⟩ := by
        ext; simp [Set.projIcc_of_mem zero_le_one ht_icc]
      have hwt_pos : 0 < d1p0RepL p w ⟨t, ht_icc⟩ :=
        d1p0RepL_pos_on_Ioc_half hw_cone hw_norm ht
      have hwt_le : d1p0RepL p w ⟨t, ht_icc⟩ ≤ 1 := by
        have h1' := (le_abs_self _).trans (abs_d1p0RepL_le_norm w ⟨t, ht_icc⟩)
        linarith
      have hx₁_mem : γ₁ * d1p0RepL p w ⟨t, ht_icc⟩ ∈ Set.Ioc 0 R :=
        ⟨mul_pos hγ₁_pos hwt_pos, by nlinarith [hγ₁.2, hγ₁_pos]⟩
      have hx₂_mem : γ₂ * d1p0RepL p w ⟨t, ht_icc⟩ ∈ Set.Ioc 0 R :=
        ⟨mul_pos hγ₂_pos hwt_pos, by nlinarith [hγ₂.2, hγ₂_pos]⟩
      have hglt := ((hypH2BVP_iff p).mp h2) hx₁_mem hx₂_mem (mul_lt_mul_of_pos_right hlt hwt_pos)
      have hfac_eq :
          (f (γ₂ * d1p0RepL p w ⟨t, ht_icc⟩) / γ₂ ^ (p.toReal - 1) -
            f (γ₁ * d1p0RepL p w ⟨t, ht_icc⟩) / γ₁ ^ (p.toReal - 1)) *
              d1p0RepL p w ⟨t, ht_icc⟩ =
            (f (γ₂ * d1p0RepL p w ⟨t, ht_icc⟩) /
                (γ₂ * d1p0RepL p w ⟨t, ht_icc⟩) ^ (p.toReal - 1) -
              f (γ₁ * d1p0RepL p w ⟨t, ht_icc⟩) /
                (γ₁ * d1p0RepL p w ⟨t, ht_icc⟩) ^ (p.toReal - 1)) *
              d1p0RepL p w ⟨t, ht_icc⟩ ^ p.toReal := by
        rw [Real.mul_rpow hγ₁_pos.le hwt_pos.le, Real.mul_rpow hγ₂_pos.le hwt_pos.le]
        have hwp : d1p0RepL p w ⟨t, ht_icc⟩ ^ p.toReal =
            d1p0RepL p w ⟨t, ht_icc⟩ ^ (p.toReal - 1) * d1p0RepL p w ⟨t, ht_icc⟩ := by
          have heq : (p.toReal - 1) + 1 = p.toReal := by ring
          calc
            d1p0RepL p w ⟨t, ht_icc⟩ ^ p.toReal
                = d1p0RepL p w ⟨t, ht_icc⟩ ^ ((p.toReal - 1) + 1) := by rw [heq]
            _ = d1p0RepL p w ⟨t, ht_icc⟩ ^ (p.toReal - 1) * d1p0RepL p w ⟨t, ht_icc⟩ :=
              Real.rpow_add_one hwt_pos.ne' _
        have hwp_ne : d1p0RepL p w ⟨t, ht_icc⟩ ^ (p.toReal - 1) ≠ 0 :=
          (Real.rpow_pos_of_pos hwt_pos _).ne'
        rw [hwp]
        field_simp [hwp_ne]
      dsimp only [d]
      rw [hproj, hfac_eq]
      exact mul_pos (sub_pos.mpr hglt) (Real.rpow_pos_of_pos hwt_pos _)
    have hint_pos : 0 < ∫ t in (0 : ℝ)..(1 / 2 : ℝ), d t :=
      intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1 / 2) hd_cont.continuousOn
        (fun t ht ↦ (hd_pos_ioc t ht).le) ⟨1 / 4, by constructor <;> norm_num,
          hd_pos_ioc (1 / 4) ⟨by norm_num, by norm_num⟩⟩
    linarith
  obtain ⟨γ₀, hγ₀_mem, hγ₀_eq⟩ := intermediate_value_Icc' hrR.le hcont
    ⟨hR_neg.le, hr_pos.le⟩
  have hγ₀_oo : γ₀ ∈ Set.Ioo r R := by
    refine ⟨lt_of_le_of_ne hγ₀_mem.1 fun heq ↦ ?_, lt_of_le_of_ne hγ₀_mem.2 fun heq ↦ ?_⟩
    · rw [heq, hγ₀_eq] at hr_pos; exact lt_irrefl 0 hr_pos
    · rw [← heq, hγ₀_eq] at hR_neg; exact lt_irrefl 0 hR_neg
  refine ⟨γ₀ / ‖u‖, ⟨div_lt_div_of_pos_right hγ₀_oo.1 hu_pos,
    div_lt_div_of_pos_right hγ₀_oo.2 hu_pos⟩, ?_, ?_, ?_⟩
  · have hσ : 0 < γ₀ / ‖u‖ := div_pos (hr.trans hγ₀_oo.1) hu_pos
    rw [hrel (γ₀ / ‖u‖) hσ, div_mul_cancel₀ _ hu_pos.ne', hγ₀_eq, mul_zero]
  · intro σ hσ
    have hσ_pos : 0 < σ := lt_of_lt_of_le (div_pos hr hu_pos) hσ.1
    have hσ_mem : σ * ‖u‖ ∈ Set.Icc r R :=
      ⟨(div_le_iff₀ hu_pos).mp hσ.1,
        (le_div_iff₀ hu_pos).mp (hσ.2.le.trans (div_le_div_of_nonneg_right hγ₀_oo.2.le hu_pos.le))⟩
    have hσ_lt : σ * ‖u‖ < γ₀ := (lt_div_iff₀ hu_pos).mp hσ.2
    have hh_pos : 0 < h (σ * ‖u‖) := hγ₀_eq ▸ hanti hσ_mem hγ₀_mem hσ_lt
    rw [hrel σ hσ_pos]
    exact mul_pos (by positivity) hh_pos
  · intro σ hσ
    have hσ_pos : 0 < σ := (div_pos (hr.trans hγ₀_oo.1) hu_pos).trans hσ.1
    have hσ_mem : σ * ‖u‖ ∈ Set.Icc r R :=
      ⟨(div_le_iff₀ hu_pos).mp (hσ.1.le.trans' (div_le_div_of_nonneg_right hγ₀_oo.1.le hu_pos.le)),
        (le_div_iff₀ hu_pos).mp hσ.2⟩
    have hγ₀_lt : γ₀ < σ * ‖u‖ := (div_lt_iff₀ hu_pos).mp hσ.1
    have hh_neg : h (σ * ‖u‖) < 0 := hγ₀_eq ▸ hanti hγ₀_mem hσ_mem hγ₀_lt
    rw [hrel σ hσ_pos]
    exact mul_neg_of_pos_of_neg (by positivity) hh_neg

/-- **Theorem `\ref{pa1}` (`main.tex:675–899`)**: under conditions `(h1)` and `(h2)`, problem
`\eqref{pa}` admits a weak solution `u ∈ bvpCone p` with `r < ‖u‖ < R`, under standard Lean
axioms. -/
theorem theorem_pa1 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {β r R : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hr : 0 < r) (hrR : r < R) (h1 : HypH1BVP p f β r R) (h2 : HypH2BVP p f R) :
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
    hypH3_bvpEnergy_of_h2 hp hp_top hf_cont hf_nonneg hf_mono hβ0 hβ1 hr hrR h1 h2
  have hne : (nehariConeAnnulus (bvpEnergy p f) (bvpCone p) r R).Nonempty :=
    nonempty_nehariConeAnnulus (contDiff_bvpEnergy hp hp_top hf_cont).differentiable_one
      hK hK_ne hr.le hH3
  have hf_pos : 0 < f (r * harnackPhi p β) := by
    have hphi_pos : 0 < harnackPhi p β := harnackPhi_pos_of_mem_Ioo p ⟨hβ.1, hβ1⟩
    have hphi_lt : harnackPhi p β < 1 / 2 := harnackPhi_lt_half hp hp_top ⟨hβ.1, hβ1⟩
    have hmem : r * harnackPhi p β ∈ Set.Ioc 0 R := ⟨mul_pos hr hphi_pos, by nlinarith⟩
    exact h2.pos_of_mem_Ioc hf_nonneg hmem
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

/-- Joint non-vacuity witness for `theorem_pa1` at `p = 3/2`, `f(t) = 3000 * t`, `β = 1/8`,
`r = 10⁻⁸`, `R = 1`, under standard Lean axioms. -/
theorem nonvacuity_theorem_pa1 :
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
      HypH1BVP p f β r R ∧ HypH2BVP p f R ∧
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
  obtain ⟨hp, hp_top, hf_cont, hf_nn, hf_mono, hβ, hr, hrR, h1, h2, _, _, _, _⟩ :=
    nonvacuity_pLaplacianBVPSetup
  exact ⟨hp, hp_top, hf_cont, hf_nn, hf_mono, hβ, hr, hrR, h1, h2,
    theorem_pa1 hp hp_top hf_cont hf_nn hf_mono hβ hr hrR h1 h2⟩

end RayDerivativeAndPa1

end Papers.arxiv_2505_08678
