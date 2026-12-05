module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, L. Estefania
   Murcia-Lozano, Nikolaos Pallikarakis, "Neumann series of Bessel functions in direct and
   inverse spherically symmetric transmission eigenvalue problems", arXiv:2507.16554 (v1),
   https://arxiv.org/abs/2507.16554v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SingularSturmLiouville.Basic
public import Papers.arxiv_2507_16554.Defs
public import Papers.arxiv_2507_16554.SturmLiouvilleBasis

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Liouville Transformation and Transmission Characteristic Function

This module develops the non-standard Liouville transformation and characteristic function `D₀(k)`
for the spherically symmetric interior transmission eigenvalue problem on `[0, 1]` under the
`C¹[0, 1] ∩ W^{2,2}(0, 1)` admissibility predicate `IsAdmissibleRefractiveIndex`.

## Main declarations

* `liouvilleDelta_pos`, `hasDerivWithinAt_liouvilleZeta`, `bijOn_liouvilleZeta`,
  `hasDerivWithinAt_liouvilleRadius`, `hasDerivAt_liouvilleRadius`: bijectivity and inverse
  derivative `dr/dζ = -1 / √(n(r(ζ)))` of `ζ(r) = ∫_r^1 √(n(t)) dt`.
* `memLp_liouvillePotentialOfRadius`, `memLp_liouvillePotential`: `L²` integrability of `p_r`, `p`.
* `isRadialTEPSol_radialTEPSol`, `isSturmLiouvilleSol_liouvillePullback`,
  `eq_radialTEPSol_of_isRadialTEPSol`: ODE equivalence and uniqueness on `[0, 1]`.
* `charFuncD0_eq_of_isRadialTEPSol`, `charFuncD0_zero`, `charFuncD0_conj`,
  `charFuncD0_eq_endpoint`, `charFuncD0_eq_fundamental`, `charFuncD0_eq_zero_iff`,
  `differentiable_charFuncD0`, `analyticOnNhd_charFuncD0`: properties of `D₀(k)`, entire
  analyticity, and Proposition `CharEq`.

## Source correspondence

* `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`
  (`arXiv:2507.16554v1`): Section 3 (`eq:MainSL`–`eq:NewCharEq`) and Section 4.2 (`inverseR`).

## Formalization Notes

* `eq:CharEq2` (line 281): omits the overall minus sign in front of `z(k, 0)` and `z'(k, 0)`;
  proved with the corrected sign in `charFuncD0_eq_endpoint`.
* Proposition `CharEq` (`eq:NewCharEq`, line 290): omits the prefactor `n(0)^{-1/4}` arising
  from `z'(k, δ) = -n(0)^{-1/4}`; proved with the exact prefactor in `charFuncD0_eq_fundamental`.
-/

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2507_16554

public section

/-! ### Liouville Transformation `ζ(r)` and Inverse Radius `r(ζ)` -/

/-- For an admissible refractive index `n`, `δ = ∫_0^1 √(n(t)) dt > 0`. -/
theorem liouvilleDelta_pos {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    0 < liouvilleDelta n :=
  liouvilleDelta_def n ▸ intervalIntegral.integral_pos zero_lt_one hn.continuousOn.sqrt
    (fun _ _ ↦ Real.sqrt_nonneg _)
    ⟨0, ⟨le_rfl, zero_le_one⟩, Real.sqrt_pos.mpr (hn.pos ⟨le_rfl, zero_le_one⟩)⟩

private lemma liouvilleZeta_eq_sub {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    EqOn (liouvilleZeta n) (fun r ↦ liouvilleDelta n - ∫ t in (0 : ℝ)..r, Real.sqrt (n t))
      (Icc 0 1) := fun r hr ↦ by
  have hint : IntervalIntegrable (fun t ↦ Real.sqrt (n t)) volume 0 1 :=
    hn.continuousOn.sqrt.intervalIntegrable_of_Icc zero_le_one
  have hr' : r ∈ uIcc (0 : ℝ) 1 := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hr
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left hr')) (hint.mono_set (uIcc_subset_uIcc_right hr'))
  rw [liouvilleZeta_def, liouvilleDelta_def]; linarith

/-- Continuity of `liouvilleZeta n` on `[0, 1]`. -/
theorem continuousOn_liouvilleZeta {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    ContinuousOn (liouvilleZeta n) (Icc 0 1) :=
  (continuousOn_const.sub (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
    intervalIntegral.continuousOn_primitive_interval'
      (hn.continuousOn.sqrt.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc)).congr
    (liouvilleZeta_eq_sub hn)

/-- Derivative `ζ'(r) = -√(n(r))` within `[0, 1]` for all `r ∈ [0, 1]`. -/
theorem hasDerivWithinAt_liouvilleZeta {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    HasDerivWithinAt (liouvilleZeta n) (-Real.sqrt (n r)) (Icc 0 1) r := by
  have hc := hn.continuousOn.sqrt; have : Fact (r ∈ Icc (0 : ℝ) 1) := ⟨hr⟩
  have h1 := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := r) (s := Icc 0 1)
    (t := Icc 0 1) ((hc.intervalIntegrable_of_Icc zero_le_one).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hr)))
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hc r hr)
  exact (((hasDerivWithinAt_const r (Icc (0 : ℝ) 1) (liouvilleDelta n)).sub h1).congr
    (fun _ hu ↦ liouvilleZeta_eq_sub hn hu) (liouvilleZeta_eq_sub hn hr)).congr_deriv (by ring)

/-- Interior derivative `ζ'(r) = -√(n(r))` for `r ∈ (0, 1)`. -/
theorem hasDerivAt_liouvilleZeta {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {r : ℝ} (hr : r ∈ Ioo 0 1) : HasDerivAt (liouvilleZeta n) (-Real.sqrt (n r)) r :=
  (hasDerivWithinAt_liouvilleZeta hn (Ioo_subset_Icc_self hr)).hasDerivAt
    (Icc_mem_nhds hr.1 hr.2)

/-- Strict antitonicity of `liouvilleZeta n` on `[0, 1]`. -/
theorem strictAntiOn_liouvilleZeta {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    StrictAntiOn (liouvilleZeta n) (Icc 0 1) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
  have hc := hn.continuousOn.sqrt
  have hint : IntervalIntegrable (fun t ↦ Real.sqrt (n t)) volume 0 1 :=
    hc.intervalIntegrable_of_Icc zero_le_one
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by rw [uIcc_of_le hlt.le, uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc hr₁.1 hr₂.2))
    (hint.mono_set (uIcc_subset_uIcc_right (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hr₂)))
  have hpos := intervalIntegral.integral_pos hlt (hc.mono (Icc_subset_Icc hr₁.1 hr₂.2))
    (fun _ _ ↦ Real.sqrt_nonneg _) ⟨r₁, ⟨le_rfl, hlt.le⟩, Real.sqrt_pos.mpr (hn.pos hr₁)⟩
  rw [liouvilleZeta_def, liouvilleZeta_def, ← hsplit]; linarith

/-- `liouvilleZeta n` maps `[0, 1]` bijectively onto `[0, δ]`. -/
theorem bijOn_liouvilleZeta {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    BijOn (liouvilleZeta n) (Icc 0 1) (Icc 0 (liouvilleDelta n)) := by
  have hanti := strictAntiOn_liouvilleZeta hn
  have hδ : liouvilleDelta n = liouvilleZeta n 0 := by rw [liouvilleDelta_def, liouvilleZeta_def]
  exact ⟨fun r hr ↦ ⟨liouvilleZeta_one n ▸ hanti.antitoneOn hr ⟨zero_le_one, le_rfl⟩ hr.2,
    hδ ▸ hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ hr hr.1⟩, hanti.injOn, fun ζ hζ ↦
    intermediate_value_Icc' zero_le_one (continuousOn_liouvilleZeta hn)
      (by rwa [liouvilleZeta_one, ← hδ])⟩

/-- Range containment `r(ζ) ∈ [0, 1]` for `ζ ∈ [0, δ]`. -/
theorem liouvilleRadius_mem_Icc {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {ζ : ℝ} (hζ : ζ ∈ Icc 0 (liouvilleDelta n)) : liouvilleRadius n ζ ∈ Icc 0 1 := by
  rw [liouvilleRadius_apply]
  obtain ⟨r, hr, rfl⟩ := (bijOn_liouvilleZeta hn).2.2 hζ
  exact Function.invFunOn_mem ⟨r, hr, rfl⟩

/-- Left inverse `r(ζ(r)) = r` for `r ∈ [0, 1]`. -/
theorem liouvilleRadius_leftInv {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {r : ℝ} (hr : r ∈ Icc 0 1) : liouvilleRadius n (liouvilleZeta n r) = r := by
  rw [liouvilleRadius_apply]
  exact (bijOn_liouvilleZeta hn).2.1 (Function.invFunOn_mem ⟨r, hr, rfl⟩) hr
    (Function.invFunOn_eq ⟨r, hr, rfl⟩)

/-- Right inverse `ζ(r(ζ)) = ζ` for `ζ ∈ [0, δ]`. -/
theorem liouvilleRadius_rightInv {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {ζ : ℝ} (hζ : ζ ∈ Icc 0 (liouvilleDelta n)) : liouvilleZeta n (liouvilleRadius n ζ) = ζ := by
  obtain ⟨r, hr, rfl⟩ := (bijOn_liouvilleZeta hn).2.2 hζ; rw [liouvilleRadius_leftInv hn hr]

/-- Boundary value `r(0) = 1`. -/
theorem liouvilleRadius_zero {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    liouvilleRadius n 0 = 1 :=
  liouvilleZeta_one n ▸ liouvilleRadius_leftInv hn ⟨zero_le_one, le_rfl⟩

/-- Boundary value `r(δ) = 0`. -/
theorem liouvilleRadius_delta {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    liouvilleRadius n (liouvilleDelta n) = 0 :=
  (show liouvilleDelta n = liouvilleZeta n 0 by rw [liouvilleDelta_def, liouvilleZeta_def]) ▸
    liouvilleRadius_leftInv hn ⟨le_rfl, zero_le_one⟩

/-- Strict antitonicity of `liouvilleRadius n` on `[0, δ]`. -/
theorem strictAntiOn_liouvilleRadius {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    StrictAntiOn (liouvilleRadius n) (Icc 0 (liouvilleDelta n)) := fun ζ₁ hζ₁ ζ₂ hζ₂ hlt ↦ by
  by_contra hle; push Not at hle
  rcases lt_or_eq_of_le hle with hgt | heq
  · have h1 := strictAntiOn_liouvilleZeta hn (liouvilleRadius_mem_Icc hn hζ₁)
      (liouvilleRadius_mem_Icc hn hζ₂) hgt
    rw [liouvilleRadius_rightInv hn hζ₁, liouvilleRadius_rightInv hn hζ₂] at h1; linarith
  · have h1 := congrArg (liouvilleZeta n) heq
    rw [liouvilleRadius_rightInv hn hζ₁, liouvilleRadius_rightInv hn hζ₂] at h1; linarith

/-- Continuity of `liouvilleRadius n` on `[0, δ]`. -/
theorem continuousOn_liouvilleRadius {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    ContinuousOn (liouvilleRadius n) (Icc 0 (liouvilleDelta n)) := by
  have hbij := bijOn_liouvilleZeta hn
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc (0 : ℝ) 1 ≃ Icc (0 : ℝ) (liouvilleDelta n) := hbij.equiv _
  have hsymm : Continuous e.symm := ((continuousOn_liouvilleZeta hn).mapsToRestrict
    hbij.mapsTo).continuous_symm_of_equiv_compact_to_t2
  rw [continuousOn_iff_continuous_domRestrict, show (Icc (0 : ℝ) (liouvilleDelta n)).domRestrict
    (liouvilleRadius n) = fun ζ ↦ (e.symm ζ).1 by
    ext ζ
    have he : e ⟨liouvilleRadius n ζ.1, liouvilleRadius_mem_Icc hn ζ.2⟩ = ζ :=
      Subtype.ext (liouvilleRadius_rightInv hn ζ.2)
    exact (congrArg Subtype.val (e.symm_apply_eq.mpr he.symm)).symm]
  exact hsymm.subtype_val

/-- Interior range containment `r(ζ) ∈ (0, 1)` for `ζ ∈ (0, δ)`. -/
theorem liouvilleRadius_mem_Ioo {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {ζ : ℝ} (hζ : ζ ∈ Ioo 0 (liouvilleDelta n)) : liouvilleRadius n ζ ∈ Ioo 0 1 := by
  have hm := liouvilleRadius_mem_Icc hn (Ioo_subset_Icc_self hζ)
  have hδ : liouvilleDelta n = liouvilleZeta n 0 := by rw [liouvilleDelta_def, liouvilleZeta_def]
  refine ⟨lt_of_le_of_ne hm.1 fun h0 ↦ ?_, lt_of_le_of_ne hm.2 fun h1 ↦ ?_⟩
  · have := congrArg (liouvilleZeta n) h0
    rw [liouvilleRadius_rightInv hn (Ioo_subset_Icc_self hζ), ← hδ] at this; exact hζ.2.ne this.symm
  · have := congrArg (liouvilleZeta n) h1
    rw [liouvilleRadius_rightInv hn (Ioo_subset_Icc_self hζ), liouvilleZeta_one] at this
    exact hζ.1.ne' this

/-- Inverse radius derivative `dr/dζ = -1 / √(n(r(ζ)))` within `[0, δ]` (`inverseR`). -/
theorem hasDerivWithinAt_liouvilleRadius {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {ζ : ℝ} (hζ : ζ ∈ Icc 0 (liouvilleDelta n)) :
    HasDerivWithinAt (liouvilleRadius n) (-1 / Real.sqrt (n (liouvilleRadius n ζ)))
      (Icc 0 (liouvilleDelta n)) ζ := by
  set r := liouvilleRadius n ζ; have hr := liouvilleRadius_mem_Icc hn hζ
  have hne : -Real.sqrt (n r) ≠ 0 := neg_ne_zero.mpr (Real.sqrt_pos.mpr (hn.pos hr)).ne'
  have hf : HasFDerivWithinAt (liouvilleZeta n)
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (-Real.sqrt (n r)) hne) : ℝ →L[ℝ] ℝ)
      (Icc 0 1) r := hasDerivWithinAt_liouvilleZeta hn hr
  refine (hf.of_local_left_inverse (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (continuousOn_liouvilleRadius hn ζ hζ)
    (eventually_mem_nhdsWithin.mono fun _ hy ↦ liouvilleRadius_mem_Icc hn hy)) hζ
    (eventually_mem_nhdsWithin.mono fun _ hy ↦
      liouvilleRadius_rightInv hn hy)).hasDerivWithinAt.congr_deriv ?_
  change (((ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (-Real.sqrt (n r)) hne)).symm : ℝ →L[ℝ] ℝ) 1) = -1 / Real.sqrt (n r)
  simp [inv_neg, neg_div, one_div]

/-- Interior inverse radius derivative `dr/dζ = -1 / √(n(r(ζ)))` for `ζ ∈ (0, δ)`. -/
theorem hasDerivAt_liouvilleRadius {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {ζ : ℝ} (hζ : ζ ∈ Ioo 0 (liouvilleDelta n)) :
    HasDerivAt (liouvilleRadius n) (-1 / Real.sqrt (n (liouvilleRadius n ζ))) ζ :=
  (hasDerivWithinAt_liouvilleRadius hn (Ioo_subset_Icc_self hζ)).hasDerivAt
    (Icc_mem_nhds hζ.1 hζ.2)

/-! ### Square-Integrability of the Liouville Potential `p ∈ L²(0, δ)` -/

private lemma ae_derivWithin_second_eq {n n2 : ℝ → ℝ}
    (hn2_lp : MemLp n2 2 (volume.restrict (Ioc 0 1)))
    (hn1_eq : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin n (Icc (0 : ℝ) 1) r =
      derivWithin n (Icc (0 : ℝ) 1) 0 + ∫ t in (0 : ℝ)..r, n2 t) :
    derivWithin (derivWithin n (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1)
      =ᵐ[volume.restrict (Ioc 0 1)] n2 := by
  have hae_vol : ∀ᵐ r ∂volume, r ∈ Ioo (0 : ℝ) 1 →
      derivWithin (derivWithin n (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) r = n2 r := by
    filter_upwards [(intervalIntegrable_of_memLp zero_le_one hn2_lp).ae_hasDerivAt_integral]
      with r hr_int hr
    have hder := (hr_int (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Ioo_subset_Icc_self hr)
      0 left_mem_uIcc).const_add (derivWithin n (Icc (0 : ℝ) 1) 0)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2), (hder.congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds hr.1 hr.2) fun x hx ↦ hn1_eq x hx)).deriv]
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hae_vol, compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with r hr_eq hr1 hr_ioc
  exact hr_eq ⟨hr_ioc.1, lt_of_le_of_ne hr_ioc.2 hr1⟩

/-- Square-integrability of `p_r` on `(0, 1)` for an admissible refractive index `n`. -/
theorem memLp_liouvillePotentialOfRadius {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    MemLp (liouvillePotentialOfRadius n) 2 (volume.restrict (Ioc 0 1)) := by
  obtain ⟨_, _, n2, hn2_lp, hn1_eq⟩ := isAdmissibleRefractiveIndex_iff.mp hn
  let inv4 : ℝ → ℝ := fun r ↦ (4 * n r ^ 2)⁻¹
  have hinv4_c : ContinuousOn inv4 (Icc 0 1) :=
    (continuousOn_const.mul (hn.continuousOn.pow 2)).inv₀
      fun r hr ↦ mul_ne_zero four_ne_zero (pow_ne_zero 2 (hn.pos hr).ne')
  have h1_ae : AEStronglyMeasurable (fun r ↦ n2 r * inv4 r) (volume.restrict (Ioc 0 1)) :=
    hn2_lp.aestronglyMeasurable.mul
      ((hinv4_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hinv4_c
  have h1_sq : Integrable (fun r ↦ (n2 r * inv4 r) ^ 2) (volume.restrict (Ioc 0 1)) := by
    refine (hn2_lp.integrable_sq.const_mul (C ^ 2)).mono' (h1_ae.pow 2)
      ((ae_restrict_iff' measurableSet_Ioc).mpr <| Eventually.of_forall fun r hr ↦ ?_)
    have hb : |inv4 r| ≤ C := by simpa [Real.norm_eq_abs] using hC r ⟨hr.1.le, hr.2⟩
    have hsq : (inv4 r) ^ 2 ≤ C ^ 2 := by
      nlinarith [abs_nonneg (inv4 r), abs_le.mp hb, sq_abs (inv4 r)]
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_comm (C ^ 2)]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have h2_c : ContinuousOn
      (fun r ↦ 5 * (derivWithin n (Icc (0 : ℝ) 1) r) ^ 2 / (16 * n r ^ 3)) (Icc 0 1) :=
    (continuousOn_const.mul (hn.continuousOn_derivWithin.pow 2)).div
      (continuousOn_const.mul (hn.continuousOn.pow 3)) fun r hr ↦
        mul_ne_zero (by norm_num) (pow_ne_zero 3 (hn.pos hr).ne')
  refine (memLp_congr_ae ?_).mp
    (((memLp_two_iff_integrable_sq h1_ae).mpr h1_sq).sub (memLp_of_continuousOn h2_c))
  filter_upwards [ae_derivWithin_second_eq hn2_lp hn1_eq] with r hr
  simp only [Pi.sub_apply, liouvillePotentialOfRadius_apply, inv4, div_eq_mul_inv] at hr ⊢
  rw [hr]

/-- Square-integrability of the transformed Sturm–Liouville potential `p(ζ) = p_r(r(ζ))` on
`(0, δ)` for an admissible refractive index `n`. -/
theorem memLp_liouvillePotential {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    MemLp (liouvillePotential n) 2 (volume.restrict (Ioc 0 (liouvilleDelta n))) := by
  set δ := liouvilleDelta n; have hδ := liouvilleDelta_pos hn
  let n1 : ℝ → ℝ := derivWithin n (Icc (0 : ℝ) 1); have hr_c := continuousOn_liouvilleRadius hn
  have hrm : MapsTo (liouvilleRadius n) (Icc 0 δ) (Icc 0 1) :=
    fun _ hζ ↦ liouvilleRadius_mem_Icc hn hζ
  have aem_of {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
      AEMeasurable (fun ζ ↦ f (liouvilleRadius n ζ)) (volume.restrict (Ioc 0 δ)) :=
    (((hf.comp hr_c hrm).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc).aemeasurable
  have hae_pot : liouvillePotential n =ᵐ[volume.restrict (Ioc 0 δ)]
      fun ζ ↦ deriv n1 (liouvilleRadius n ζ) / (4 * n (liouvilleRadius n ζ) ^ 2) -
        5 * n1 (liouvilleRadius n ζ) ^ 2 / (16 * n (liouvilleRadius n ζ) ^ 3) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton δ)] with ζ hζd hζ
    have hr_ioo := liouvilleRadius_mem_Ioo hn ⟨hζ.1, lt_of_le_of_ne hζ.2 hζd⟩
    rw [liouvillePotential_apply, liouvillePotentialOfRadius_apply]
    exact congrArg (fun d ↦ d / (4 * n (liouvilleRadius n ζ) ^ 2) -
        5 * n1 (liouvilleRadius n ζ) ^ 2 / (16 * n (liouvilleRadius n ζ) ^ 3))
      (derivWithin_of_mem_nhds (Icc_mem_nhds hr_ioo.1 hr_ioo.2))
  have hp_ae : AEStronglyMeasurable (liouvillePotential n) (volume.restrict (Ioc 0 δ)) :=
    ((((measurable_deriv n1).comp_aemeasurable
        (((hr_c.mono Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc).aemeasurable) |>.div
        ((aem_of hn.continuousOn).pow_const 2 |>.const_mul 4)).sub
      (((aem_of hn.continuousOn_derivWithin).pow_const 2 |>.const_mul 5).div
        ((aem_of hn.continuousOn).pow_const 3 |>.const_mul 16))).aestronglyMeasurable).congr
      hae_pot.symm
  have hp_rad_sq : IntervalIntegrable (fun r ↦ (liouvillePotentialOfRadius n r) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (memLp_liouvillePotentialOfRadius hn).integrable_sq
  have hcomp_int : IntervalIntegrable
      (fun r ↦ (-Real.sqrt (n r)) • (liouvillePotential n (liouvilleZeta n r)) ^ 2) volume 0 1 :=
    (hp_rad_sq.continuousOn_mul (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
      hn.continuousOn.sqrt.neg)).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr <|
      Eventually.of_forall fun r hr ↦ by
        simp only [smul_eq_mul, Pi.neg_apply, liouvillePotential_apply, liouvilleRadius_leftInv hn
          (Ioc_subset_Icc_self (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hr))])
  have h_iff := intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonpos
    (a := (0 : ℝ)) (b := 1) (g := fun ζ ↦ (liouvillePotential n ζ) ^ 2)
    (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ continuousOn_liouvilleZeta hn)
    (fun r hr ↦ hasDerivAt_liouvilleZeta hn (by simpa using hr))
    (fun _ _ ↦ neg_nonpos.mpr (Real.sqrt_nonneg _))
  rw [liouvilleZeta_one, show liouvilleZeta n 0 = δ by
    dsimp only [δ]; rw [liouvilleDelta_def, liouvilleZeta_def]] at h_iff
  exact (memLp_two_iff_integrable_sq hp_ae).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp (h_iff.mp hcomp_int).symm)

/-! ### Chain-Rule Equivalence and Uniqueness on `[0, 1]` -/

private lemma rpow_eq_quarter_pow {x : ℝ} (hx : 0 < x) {a : ℝ} {m : ℕ} (h : a = (m : ℝ) / 4) :
    Real.rpow x a = Real.rpow x (1 / 4 : ℝ) ^ m := by
  simp only [Real.rpow_eq_pow]
  rw [h, show (m : ℝ) / 4 = (1 / 4 : ℝ) * (m : ℝ) by ring, Real.rpow_mul hx.le, Real.rpow_natCast]

private lemma eq_quarter_pow_four {x : ℝ} (hx : 0 < x) : x = Real.rpow x (1 / 4 : ℝ) ^ 4 :=
  (Real.rpow_one x).symm.trans (rpow_eq_quarter_pow hx (by norm_num))

private lemma rpow_neg_quarter_eq {x : ℝ} (hx : 0 < x) :
    Real.rpow x (-(1 / 4 : ℝ)) = (Real.rpow x (1 / 4 : ℝ))⁻¹ := by
  rw [Real.rpow_eq_pow, Real.rpow_neg hx.le]; rfl

private lemma sqrt_eq_quarter_sq {x : ℝ} (hx : 0 < x) :
    Real.sqrt x = Real.rpow x (1 / 4 : ℝ) ^ 2 :=
  (Real.sqrt_eq_rpow x).trans (rpow_eq_quarter_pow hx (by norm_num))

private lemma rpow_quarter_sub_one {x : ℝ} (hx : 0 < x) :
    Real.rpow x ((1 / 4 : ℝ) - 1) = (Real.rpow x (1 / 4 : ℝ) ^ 3)⁻¹ := by
  rw [show ((1 / 4 : ℝ) - 1) = -(3 / 4 : ℝ) by norm_num, Real.rpow_eq_pow, Real.rpow_neg hx.le,
    ← Real.rpow_eq_pow, rpow_eq_quarter_pow hx (a := 3 / 4) (m := 3) (by norm_num)]

private lemma rpow_neg_quarter_sub_one {x : ℝ} (hx : 0 < x) :
    Real.rpow x (-(1 / 4 : ℝ) - 1) = (Real.rpow x (1 / 4 : ℝ) ^ 5)⁻¹ := by
  rw [show (-(1 / 4 : ℝ) - 1) = -(5 / 4 : ℝ) by norm_num, Real.rpow_eq_pow, Real.rpow_neg hx.le,
    ← Real.rpow_eq_pow, rpow_eq_quarter_pow hx (a := 5 / 4) (m := 5) (by norm_num)]

private lemma hasDerivWithinAt_rpow_const_comp {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    (p : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ Real.rpow (n t) p)
      (p * Real.rpow (n r) (p - 1) * derivWithin n (Icc (0 : ℝ) 1) r) (Icc 0 1) r :=
  ((Real.hasDerivAt_rpow_const (Or.inl (hn.pos hr).ne')).hasDerivWithinAt).comp r
    (hn.hasDerivWithinAt hr) (mapsTo_univ _ _)

private lemma hasDerivAt_rpow_comp_radius {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    (p : ℝ) {ζ : ℝ} (hζ : ζ ∈ Ioo 0 (liouvilleDelta n)) :
    HasDerivAt (fun s ↦ (Real.rpow (n (liouvilleRadius n s)) p : ℂ))
      (((p * Real.rpow (n (liouvilleRadius n ζ)) (p - 1) *
          derivWithin n (Icc (0 : ℝ) 1) (liouvilleRadius n ζ) *
          (-1 / Real.sqrt (n (liouvilleRadius n ζ))) : ℝ) : ℂ)) ζ := by
  have ht := liouvilleRadius_mem_Ioo hn hζ
  exact (((hasDerivWithinAt_rpow_const_comp hn p (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)).comp ζ (hasDerivAt_liouvilleRadius hn hζ)).ofReal_comp

private noncomputable def liouvilleW (n : ℝ → ℝ) (r : ℝ) : ℝ :=
  slPrimitive (liouvillePotential n) (liouvilleZeta n r) +
    derivWithin n (Icc (0 : ℝ) 1) r / (4 * Real.rpow (n r) (3 / 2 : ℝ))

private lemma ac_of_hasDerivWithinAt_Icc {f f' : ℝ → ℝ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hf_c : ContinuousOn f (Icc 0 1)) (hf'_c : ContinuousOn f' (Icc 0 1))
    (hf_d : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' u) (Icc 0 1) u) :
    AbsolutelyContinuousOnInterval f 0 r := by
  have hsub : uIcc (0 : ℝ) r ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
  have hf'_int : IntervalIntegrable f' volume 0 r :=
    (hf'_c.mono (uIcc_of_le hr.1 ▸ hsub)).intervalIntegrable_of_Icc hr.1
  refine (((LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
    (hf'_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr fun u hu ↦ ?_
  have hu1 : u ∈ Icc (0 : ℝ) 1 := hsub hu
  have hus : Icc (0 : ℝ) u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hu1.2
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu1.1 (hf_c.mono hus)
    (fun t ht ↦ (hf_d t (hus (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hu1.2))) ((hf'_c.mono hus).intervalIntegrable_of_Icc hu1.1)
  dsimp only [Pi.add_apply]; linarith

private lemma liouvilleW_eq_integral {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    liouvilleW n r = liouvilleW n 0 + ∫ u in (0 : ℝ)..r,
      (-(derivWithin n (Icc (0 : ℝ) 1) u) ^ 2 / (16 * Real.rpow (n u) (5 / 2 : ℝ))) := by
  obtain ⟨_, _, n2, hn2_lp, hn1_eq⟩ := isAdmissibleRefractiveIndex_iff.mp hn
  let n1 : ℝ → ℝ := derivWithin n (Icc (0 : ℝ) 1)
  have hn2_int := intervalIntegrable_of_memLp zero_le_one hn2_lp
  have hae_n2 := ae_derivWithin_second_eq hn2_lp hn1_eq
  set δ := liouvilleDelta n; set σ := slPrimitive (liouvillePotential n)
  have hδ := liouvilleDelta_pos hn
  have hp_int := intervalIntegrable_of_memLp hδ.le (memLp_liouvillePotential hn)
  have hsub01 : uIcc (0 : ℝ) r ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
  have hsub01' : uIcc (0 : ℝ) r ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hr.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hr.2
  let g : ℝ → ℝ := fun u ↦ (4 * Real.rpow (n u) (3 / 2 : ℝ))⁻¹
  let g' : ℝ → ℝ := fun u ↦ -(3 / 8 : ℝ) * n1 u / Real.rpow (n u) (5 / 2 : ℝ)
  have hg_c : ContinuousOn g (Icc 0 1) :=
    (continuousOn_const.mul (hn.continuousOn.rpow_const fun u hu ↦
      Or.inl (hn.pos hu).ne')).inv₀ fun u hu ↦
      mul_ne_zero four_ne_zero (Real.rpow_pos_of_pos (hn.pos hu) _).ne'
  have hg_d : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' u) (Icc 0 1) u := fun u hu ↦ by
    have hnu := hn.pos hu; have hqr := (Real.rpow_pos_of_pos hnu (1 / 4 : ℝ)).ne'
    refine (((hasDerivWithinAt_rpow_const_comp hn (3 / 2 : ℝ) hu).const_mul 4).inv
      (mul_ne_zero four_ne_zero (Real.rpow_pos_of_pos hnu _).ne')).congr_deriv ?_
    dsimp only [g']
    rw [rpow_eq_quarter_pow hnu (a := (3 / 2 : ℝ) - 1) (m := 2) (by norm_num),
      rpow_eq_quarter_pow hnu (a := 3 / 2) (m := 6) (by norm_num),
      rpow_eq_quarter_pow hnu (a := 5 / 2) (m := 10) (by norm_num)]
    field_simp; ring
  have hg'_c : ContinuousOn g' (Icc 0 1) := (continuousOn_const.mul hn.continuousOn_derivWithin).div
    (hn.continuousOn.rpow_const fun u hu ↦ Or.inl (hn.pos hu).ne')
    fun u hu ↦ (Real.rpow_pos_of_pos (hn.pos hu) _).ne'
  have hsub_u : uIoc (0 : ℝ) r ⊆ Ioc (0 : ℝ) 1 := uIoc_of_le hr.1 ▸ Ioc_subset_Ioc_right hr.2
  have hprod_int : n1 r * g r - n1 0 * g 0 = ∫ u in (0 : ℝ)..r, (n2 u * g u + n1 u * g' u) := by
    have hn1_ac : AbsolutelyContinuousOnInterval n1 0 r :=
      (((LipschitzWith.const (n1 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
        ((hn2_int.mono_set hsub01').absolutelyContinuousOnInterval_intervalIntegral
          left_mem_uIcc)).congr fun u hu ↦ (hn1_eq u (hsub01 hu)).symm
    rw [← hn1_ac.integral_deriv_mul_eq_sub (ac_of_hasDerivWithinAt_Icc hr hg_c hg'_c hg_d)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae_n2,
      compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with u hu hu1 hur
    have hu_ioc := hsub_u hur; have hu_nhds := Icc_mem_nhds hu_ioc.1 (lt_of_le_of_ne hu_ioc.2 hu1)
    rw [← derivWithin_of_mem_nhds hu_nhds, hu hu_ioc,
      ((hg_d u (Ioc_subset_Icc_self hu_ioc)).hasDerivAt hu_nhds).deriv]
  let fA : ℝ → ℝ :=
    fun u ↦ -Real.sqrt (n u) * (n2 u / (4 * n u ^ 2) - 5 * n1 u ^ 2 / (16 * n u ^ 3))
  have hσ_int_eq : σ (liouvilleZeta n r) - σ δ = ∫ u in (0 : ℝ)..r, fA u := by
    have hcomp := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
      (a := (0 : ℝ)) (b := r) (g := liouvillePotential n)
      ((continuousOn_liouvilleZeta hn).mono hsub01) (fun u hu ↦ hasDerivAt_liouvilleZeta hn
        (by rw [min_eq_left hr.1, max_eq_right hr.1] at hu; exact ⟨hu.1, hu.2.trans_le hr.2⟩))
      (fun _ _ ↦ neg_nonpos.mpr (Real.sqrt_nonneg _))
    have hsplit := intervalIntegral.integral_interval_sub_left (f := liouvillePotential n)
      (μ := volume) (a := (0 : ℝ)) (b := δ) (c := liouvilleZeta n r) hp_int
      (hp_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hδ.le ▸ (bijOn_liouvilleZeta hn).1 hr)))
    rw [intervalIntegral.integral_symm δ (liouvilleZeta n r)] at hsplit
    simp only [Function.comp_apply, smul_eq_mul] at hcomp
    rw [show σ (liouvilleZeta n r) - σ δ =
        ∫ u in (0 : ℝ)..r, (-Real.sqrt (n u) * liouvillePotential n (liouvilleZeta n u)) by
      dsimp only [σ]; rw [slPrimitive_def, hcomp, show liouvilleZeta n 0 = δ by
        dsimp only [δ]; rw [liouvilleDelta_def, liouvilleZeta_def]]; linarith]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae_n2] with u hu hur
    have hu_ioc := hsub_u hur
    rw [liouvillePotential_apply, liouvilleRadius_leftInv hn (Ioc_subset_Icc_self hu_ioc),
      liouvillePotentialOfRadius_apply]
    exact congrArg (fun d ↦ -Real.sqrt (n u) * (d / (4 * n u ^ 2) -
        5 * n1 u ^ 2 / (16 * n u ^ 3))) (hu hu_ioc)
  have hfA_int : IntervalIntegrable fA volume 0 r := by
    have hc1 : ContinuousOn (fun u ↦ -Real.sqrt (n u) / (4 * n u ^ 2)) (Icc 0 1) :=
      hn.continuousOn.sqrt.neg.div (continuousOn_const.mul (hn.continuousOn.pow 2)) fun u hu ↦
        mul_ne_zero four_ne_zero (pow_ne_zero 2 (hn.pos hu).ne')
    have hc2 : ContinuousOn (fun u ↦ -Real.sqrt (n u) * (5 * n1 u ^ 2 / (16 * n u ^ 3)))
        (Icc 0 1) :=
      hn.continuousOn.sqrt.neg.mul ((continuousOn_const.mul (hn.continuousOn_derivWithin.pow 2)).div
        (continuousOn_const.mul (hn.continuousOn.pow 3)) fun u hu ↦
          mul_ne_zero (by norm_num) (pow_ne_zero 3 (hn.pos hu).ne'))
    exact (((hn2_int.mono_set hsub01').mul_continuousOn (hc1.mono hsub01)).sub
      ((hc2.mono (uIcc_of_le hr.1 ▸ hsub01)).intervalIntegrable_of_Icc hr.1)).congr_uIoo
      fun u _ ↦ by dsimp only [fA, Pi.sub_apply, Pi.mul_apply]; ring
  have hfB_int : IntervalIntegrable (fun u ↦ n2 u * g u + n1 u * g' u) volume 0 r :=
    ((hn2_int.mono_set hsub01').mul_continuousOn (hg_c.mono hsub01)).add
      (((hn.continuousOn_derivWithin.mul hg'_c).mono
        (uIcc_of_le hr.1 ▸ hsub01)).intervalIntegrable_of_Icc hr.1)
  have hsum := congrArg₂ (· + ·) hσ_int_eq hprod_int
  rw [← intervalIntegral.integral_add hfA_int hfB_int] at hsum
  rw [show ∫ u in (0 : ℝ)..r, (fA u + (n2 u * g u + n1 u * g' u)) =
      ∫ u in (0 : ℝ)..r, (-(n1 u) ^ 2 / (16 * Real.rpow (n u) (5 / 2 : ℝ))) from
    intervalIntegral.integral_congr fun u hu ↦ by
      have hnu := hn.pos (hsub01 hu); have hq_ne := (Real.rpow_pos_of_pos hnu (1 / 4 : ℝ)).ne'
      have h2 := eq_quarter_pow_four hnu; dsimp only [fA, g, g']
      rw [sqrt_eq_quarter_sq hnu, rpow_eq_quarter_pow hnu (a := 3 / 2) (m := 6) (by norm_num),
        rpow_eq_quarter_pow hnu (a := 5 / 2) (m := 10) (by norm_num),
        show n u ^ 2 = (Real.rpow (n u) (1 / 4 : ℝ) ^ 4) ^ 2 by rw [← h2],
        show n u ^ 3 = (Real.rpow (n u) (1 / 4 : ℝ) ^ 4) ^ 3 by rw [← h2]]
      field_simp; ring] at hsum
  have h0eq : liouvilleW n 0 = σ δ + n1 0 * g 0 := by
    simp only [liouvilleW, liouvilleZeta_def, ← liouvilleDelta_def, g, div_eq_mul_inv]; rfl
  have hreq : liouvilleW n r = σ (liouvilleZeta n r) + n1 r * g r := by
    simp only [liouvilleW, g, div_eq_mul_inv]; rfl
  linarith

private lemma hasDerivWithinAt_liouvilleW {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (liouvilleW n)
      (-(derivWithin n (Icc (0 : ℝ) 1) r) ^ 2 / (16 * Real.rpow (n r) (5 / 2 : ℝ)))
      (Icc 0 1) r := by
  let fW' : ℝ → ℝ := fun u ↦
    -(derivWithin n (Icc (0 : ℝ) 1) u) ^ 2 / (16 * Real.rpow (n u) (5 / 2 : ℝ))
  have hfW'_c : ContinuousOn fW' (Icc 0 1) :=
    (hn.continuousOn_derivWithin.pow 2).neg.div
      (continuousOn_const.mul (hn.continuousOn.rpow_const fun u hu ↦ Or.inl (hn.pos hu).ne'))
      fun u hu ↦ mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (hn.pos hu) _).ne'
  have : Fact (r ∈ Icc (0 : ℝ) 1) := ⟨hr⟩
  have h1 := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := r) (s := Icc 0 1)
    (t := Icc 0 1) ((hfW'_c.intervalIntegrable_of_Icc zero_le_one).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hr)))
    (hfW'_c.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hfW'_c r hr)
  exact (h1.const_add (liouvilleW n 0)).congr
    (fun u hu ↦ liouvilleW_eq_integral hn hu) (liouvilleW_eq_integral hn hr)

private lemma liouvilleTransformedSol_eq_mul_slT (n : ℝ → ℝ) (k : ℂ) :
    liouvilleTransformedSol n k = fun ζ ↦
      -((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        slT (liouvilleDelta n) (liouvillePotential n) k ζ := by
  ext ζ; rw [liouvilleTransformedSol_apply, slT_def]; ring

private noncomputable def liouvilleTransformedQuasi (n : ℝ → ℝ) (k : ℂ) (ζ : ℝ) : ℂ :=
  let δ := liouvilleDelta n; let p := liouvillePotential n; let σ := slPrimitive p;
  -((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
    (slPhi δ p k δ * SingularSturmLiouville.fundSQuasi δ σ ζ (k ^ 2) -
      SingularSturmLiouville.fundCQuasi δ σ ζ (k ^ 2) * slS δ p k δ)

private lemma isSturmLiouvilleSol_liouvilleTransformedSol {n : ℝ → ℝ}
    (hn : IsAdmissibleRefractiveIndex n) (k : ℂ) :
    SingularSturmLiouville.IsSturmLiouvilleSol (liouvilleDelta n)
      (slPrimitive (liouvillePotential n)) (k ^ 2)
      (liouvilleTransformedSol n k) (liouvilleTransformedQuasi n k) := by
  have h2 := (isSturmLiouvilleSol_slT (liouvilleDelta_pos hn).le
    (memLp_liouvillePotential hn) k).smul (-((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ))
  rwa [show (-((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
      slT (liouvilleDelta n) (liouvillePotential n) k) = liouvilleTransformedSol n k by
      ext ζ; simp [liouvilleTransformedSol_eq_mul_slT],
    show (-((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) • fun x ↦
      slPhi (liouvilleDelta n) (liouvillePotential n) k (liouvilleDelta n) *
        SingularSturmLiouville.fundSQuasi (liouvilleDelta n)
          (slPrimitive (liouvillePotential n)) x (k ^ 2) -
      SingularSturmLiouville.fundCQuasi (liouvilleDelta n)
          (slPrimitive (liouvillePotential n)) x (k ^ 2) *
        slS (liouvilleDelta n) (liouvillePotential n) k (liouvilleDelta n)) =
      liouvilleTransformedQuasi n k by ext ζ; simp [liouvilleTransformedQuasi]] at h2

private lemma hasDerivWithinAt_liouvilleTransformedSol {n : ℝ → ℝ}
    (hn : IsAdmissibleRefractiveIndex n) (k : ℂ) {ζ : ℝ} (hζ : ζ ∈ Icc 0 (liouvilleDelta n)) :
    HasDerivWithinAt (liouvilleTransformedSol n k)
      ((slPrimitive (liouvillePotential n) ζ : ℂ) * liouvilleTransformedSol n k ζ +
        liouvilleTransformedQuasi n k ζ) (Icc 0 (liouvilleDelta n)) ζ :=
  hasDerivWithinAt_of_isSturmLiouvilleSol (memLp_liouvillePotential hn)
    (isSturmLiouvilleSol_liouvilleTransformedSol hn k) hζ

/-- Terminal condition `z(k, δ) = 0` for the transformed Sturm–Liouville solution. -/
@[simp]
theorem liouvilleTransformedSol_delta (n : ℝ → ℝ) (k : ℂ) :
    liouvilleTransformedSol n k (liouvilleDelta n) = 0 := by
  rw [liouvilleTransformedSol_apply]; ring

/-- Terminal derivative condition `z'(k, δ) = -n(0)^{-1/4}` within `[0, δ]`
(`eq:conditionsTransformed`). -/
theorem derivWithin_liouvilleTransformedSol_delta {n : ℝ → ℝ}
    (hn : IsAdmissibleRefractiveIndex n) (k : ℂ) :
    derivWithin (liouvilleTransformedSol n k) (Icc 0 (liouvilleDelta n)) (liouvilleDelta n) =
      -((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
  have hδ := liouvilleDelta_pos hn; have hp := memLp_liouvillePotential hn
  rw [liouvilleTransformedSol_eq_mul_slT, derivWithin_const_mul _
    (hasDerivWithinAt_slT hδ.le hp k ⟨hδ.le, le_rfl⟩).differentiableWithinAt,
    (slT_eq hδ hp k).2, mul_one]

/-- Initial value `radialTEPSol n k 0 = 0`. -/
@[simp]
theorem radialTEPSol_zero (n : ℝ → ℝ) (k : ℂ) :
    radialTEPSol n k 0 = 0 := by
  have hδ : liouvilleDelta n = liouvilleZeta n 0 := by rw [liouvilleDelta_def, liouvilleZeta_def]
  rw [radialTEPSol_apply, ← hδ, liouvilleTransformedSol_delta, zero_mul]

private lemma hasDerivWithinAt_radialTEPSol {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    (k : ℂ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    HasDerivWithinAt (radialTEPSol n k)
      (derivWithin (liouvilleTransformedSol n k) (Icc 0 (liouvilleDelta n)) (liouvilleZeta n r) *
          ((-Real.sqrt (n r) : ℝ) : ℂ) * ((Real.rpow (n r) (-(1 / 4 : ℝ)) : ℝ) : ℂ) +
        liouvilleTransformedSol n k (liouvilleZeta n r) *
          ((-derivWithin n (Icc (0 : ℝ) 1) r / (4 * Real.rpow (n r) (5 / 4 : ℝ)) : ℝ) : ℂ))
      (Icc 0 1) r := by
  have hζ_mem : liouvilleZeta n r ∈ Icc 0 (liouvilleDelta n) := (bijOn_liouvilleZeta hn).1 hr
  have hzw := hasDerivWithinAt_liouvilleTransformedSol hn k hζ_mem
  rw [← hzw.derivWithin (uniqueDiffOn_Icc (liouvilleDelta_pos hn) _ hζ_mem)] at hzw
  have hrpow : HasDerivWithinAt (fun t ↦ ((Real.rpow (n t) (-(1 / 4 : ℝ)) : ℝ) : ℂ))
      ((-derivWithin n (Icc (0 : ℝ) 1) r / (4 * Real.rpow (n r) (5 / 4 : ℝ)) : ℝ) : ℂ)
      (Icc 0 1) r := by
    refine (hasDerivWithinAt_rpow_const_comp hn (-(1 / 4 : ℝ)) hr).ofReal_comp.congr_deriv ?_
    have hnr := hn.pos hr; have hq_ne := (Real.rpow_pos_of_pos hnr (1 / 4 : ℝ)).ne'
    exact_mod_cast (by
      rw [rpow_neg_quarter_sub_one hnr, rpow_eq_quarter_pow hnr (a := 5 / 4) (m := 5) (by norm_num)]
      field_simp : -(1 / 4 : ℝ) * Real.rpow (n r) (-(1 / 4 : ℝ) - 1) *
        derivWithin n (Icc (0 : ℝ) 1) r =
        -derivWithin n (Icc (0 : ℝ) 1) r / (4 * Real.rpow (n r) (5 / 4 : ℝ)))
  refine (((hzw.scomp r (hasDerivWithinAt_liouvilleZeta hn hr) (bijOn_liouvilleZeta hn).1).mul
    hrpow).congr (fun t _ ↦ radialTEPSol_apply n k t) (radialTEPSol_apply n k r)).congr_deriv ?_
  simp only [Complex.real_smul, Complex.ofReal_neg, Function.comp_apply]; ring

private lemma derivWithin_radialTEPSol_eq {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    (k : ℂ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    derivWithin (radialTEPSol n k) (Icc 0 1) r =
      derivWithin (liouvilleTransformedSol n k) (Icc 0 (liouvilleDelta n)) (liouvilleZeta n r) *
        ((-Real.sqrt (n r) : ℝ) : ℂ) * ((Real.rpow (n r) (-(1 / 4 : ℝ)) : ℝ) : ℂ) +
      liouvilleTransformedSol n k (liouvilleZeta n r) *
        ((-derivWithin n (Icc (0 : ℝ) 1) r / (4 * Real.rpow (n r) (5 / 4 : ℝ)) : ℝ) : ℂ) :=
  (hasDerivWithinAt_radialTEPSol hn k hr).derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)

/-- Interval derivative of `radialTEPSol n k` at `r = 0` equals `1`. -/
theorem derivWithin_radialTEPSol_zero {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    (k : ℂ) : derivWithin (radialTEPSol n k) (Icc 0 1) 0 = 1 := by
  have hn0_pos := hn.pos ⟨le_rfl, zero_le_one⟩
  have hδ : liouvilleDelta n = liouvilleZeta n 0 := by rw [liouvilleDelta_def, liouvilleZeta_def]
  rw [derivWithin_radialTEPSol_eq hn k ⟨le_rfl, zero_le_one⟩, ← hδ,
    derivWithin_liouvilleTransformedSol_delta hn k, liouvilleTransformedSol_delta,
    zero_mul, add_zero]
  have hq_ne : Real.rpow (n 0) (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn0_pos _).ne'
  exact_mod_cast (by rw [rpow_neg_quarter_eq hn0_pos, sqrt_eq_quarter_sq hn0_pos]; field_simp :
    -Real.rpow (n 0) (-(1 / 4 : ℝ)) * (-Real.sqrt (n 0)) * Real.rpow (n 0) (-(1 / 4 : ℝ)) = 1)

/-- The Liouville-pulled-back function `radialTEPSol n k` solves the radial transmission
differential equation `y'' + k² n(r) y = 0` on `[0, 1]` with `y(0) = 0` and `y'(0) = 1`,
for every admissible refractive index `n`. -/
theorem isRadialTEPSol_radialTEPSol {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    (k : ℂ) : IsRadialTEPSol n k (radialTEPSol n k) := by
  refine isRadialTEPSol_iff.mpr ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, radialTEPSol_zero n k,
    derivWithin_radialTEPSol_zero hn k⟩
  · have h := hasDerivWithinAt_radialTEPSol hn k hr
    rwa [h.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)]
  · have hδ := liouvilleDelta_pos hn; have hp := memLp_liouvillePotential hn
    set σ := slPrimitive (liouvillePotential n)
    let g (t : ℝ) : ℂ := -((Real.rpow (n t) (1 / 4 : ℝ) : ℝ) : ℂ) *
      ((liouvilleW n t : ℂ) * liouvilleTransformedSol n k (liouvilleZeta n t) +
        liouvilleTransformedQuasi n k (liouvilleZeta n t))
    have h_eq : EqOn (derivWithin (radialTEPSol n k) (Icc 0 1)) g (Icc 0 1) := fun t ht ↦ by
      have hnt := hn.pos ht
      have hqt : ((Real.rpow (n t) (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hnt _).ne'
      have hζ := (bijOn_liouvilleZeta hn).1 ht
      rw [derivWithin_radialTEPSol_eq hn k ht,
        (hasDerivWithinAt_liouvilleTransformedSol hn k hζ).derivWithin (uniqueDiffOn_Icc hδ _ hζ)]
      dsimp only [g, liouvilleW]
      rw [sqrt_eq_quarter_sq hnt, rpow_neg_quarter_eq hnt,
        rpow_eq_quarter_pow hnt (a := 5 / 4) (m := 5) (by norm_num),
        rpow_eq_quarter_pow hnt (a := 3 / 2) (m := 6) (by norm_num)]
      push_cast; field_simp; ring
    have hnr := hn.pos hr; have hζ_mem := (bijOn_liouvilleZeta hn).1 hr
    refine (((hasDerivWithinAt_rpow_const_comp hn (1 / 4 : ℝ) hr).ofReal_comp.neg.mul
      (((hasDerivWithinAt_liouvilleW hn hr).ofReal_comp.mul
        ((hasDerivWithinAt_liouvilleTransformedSol hn k hζ_mem).scomp r
          (hasDerivWithinAt_liouvilleZeta hn hr) (bijOn_liouvilleZeta hn).1)).add
        ((hasDerivWithinAt_of_isSturmLiouvilleSol_quasi hp
          (isSturmLiouvilleSol_liouvilleTransformedSol hn k) hζ_mem).scomp r
          (hasDerivWithinAt_liouvilleZeta hn hr) (bijOn_liouvilleZeta hn).1))).congr
      (fun t ht ↦ by dsimp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply]; exact h_eq ht)
      (by dsimp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply]; exact h_eq hr)).congr_deriv
      ?_
    have hqc : ((Real.rpow (n r) (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hnr _).ne'
    have hW_eq : (liouvilleW n r : ℂ) = (σ (liouvilleZeta n r) : ℂ) +
        (((derivWithin n (Icc (0 : ℝ) 1) r : ℝ) : ℂ) /
          (4 * ((Real.rpow (n r) (1 / 4 : ℝ) : ℝ) : ℂ) ^ 6)) := by
      simp only [liouvilleW, rpow_eq_quarter_pow hnr (a := 3 / 2) (m := 6) (by norm_num)]
      push_cast; rfl
    simp only [Complex.real_smul, Complex.ofReal_neg, radialTEPSol_apply, Function.comp_apply,
      Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
    rw [hW_eq, rpow_quarter_sub_one hnr, sqrt_eq_quarter_sq hnr,
      rpow_eq_quarter_pow hnr (a := 5 / 2) (m := 10) (by norm_num), rpow_neg_quarter_eq hnr,
      show ((n r : ℝ) : ℂ) = ((Real.rpow (n r) (1 / 4 : ℝ) ^ 4 : ℝ) : ℂ) by
        exact_mod_cast eq_quarter_pow_four hnr]
    push_cast; field_simp; ring

/-- Any solution `y` of `y'' + k² n(r) y = 0` on `[0, 1]` pulls back via `liouvilleRadius n`
to a Carathéodory Sturm–Liouville solution `(zY, zYQ)` of `-z'' + p(ζ) z = k² z` on `[0, δ]`. -/
theorem isSturmLiouvilleSol_liouvillePullback {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {k : ℂ} {y : ℝ → ℂ}
    (hy1 : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt y (derivWithin y (Icc (0 : ℝ) 1) r) (Icc (0 : ℝ) 1) r)
    (hy2 : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (derivWithin y (Icc (0 : ℝ) 1)) (-k ^ 2 * (n r : ℂ) * y r)
        (Icc (0 : ℝ) 1) r) :
    SingularSturmLiouville.IsSturmLiouvilleSol (liouvilleDelta n)
      (slPrimitive (liouvillePotential n)) (k ^ 2)
      (fun ζ ↦ y (liouvilleRadius n ζ) *
        ((Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) : ℝ) : ℂ))
      (fun ζ ↦
        -((Real.rpow (n (liouvilleRadius n ζ)) (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
            derivWithin y (Icc (0 : ℝ) 1) (liouvilleRadius n ζ) +
          ((-derivWithin n (Icc (0 : ℝ) 1) (liouvilleRadius n ζ) /
              (4 * Real.rpow (n (liouvilleRadius n ζ)) (5 / 4 : ℝ)) : ℝ) : ℂ) *
            y (liouvilleRadius n ζ) -
          (slPrimitive (liouvillePotential n) ζ : ℂ) *
            (y (liouvilleRadius n ζ) *
              ((Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) : ℝ) : ℂ))) := by
  set δ := liouvilleDelta n; set σ := slPrimitive (liouvillePotential n)
  let n1 := derivWithin n (Icc (0 : ℝ) 1); let y1 := derivWithin y (Icc (0 : ℝ) 1)
  have hδ := liouvilleDelta_pos hn
  have hσ_c := continuousOn_slPrimitive hδ.le (memLp_liouvillePotential hn)
  set zY : ℝ → ℂ := fun ζ ↦
    y (liouvilleRadius n ζ) * ((Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) : ℝ) : ℂ)
  set zYQ : ℝ → ℂ := fun ζ ↦
    -((Real.rpow (n (liouvilleRadius n ζ)) (-(1 / 4 : ℝ)) : ℝ) : ℂ) * y1 (liouvilleRadius n ζ) +
      ((-n1 (liouvilleRadius n ζ) /
          (4 * Real.rpow (n (liouvilleRadius n ζ)) (5 / 4 : ℝ)) : ℝ) : ℂ) *
        y (liouvilleRadius n ζ) - (σ ζ : ℂ) * zY ζ
  have hrad_c := continuousOn_liouvilleRadius hn
  have hrad_m : MapsTo (liouvilleRadius n) (Icc 0 δ) (Icc 0 1) :=
    fun _ hζ ↦ liouvilleRadius_mem_Icc hn hζ
  have hy_c : ContinuousOn y (Icc 0 1) := fun r hr ↦ (hy1 r hr).continuousWithinAt
  have hdy_c : ContinuousOn y1 (Icc 0 1) := fun r hr ↦ (hy2 r hr).continuousWithinAt
  have hrpow_c (p : ℝ) : ContinuousOn (fun ζ ↦ (Real.rpow (n (liouvilleRadius n ζ)) p : ℂ))
      (Icc 0 δ) := Complex.continuous_ofReal.comp_continuousOn
    ((hn.continuousOn.comp hrad_c hrad_m).rpow_const fun _ hζ ↦ Or.inl (hn.pos (hrad_m hζ)).ne')
  have hzy_c : ContinuousOn zY (Icc 0 δ) := (hy_c.comp hrad_c hrad_m).mul (hrpow_c (1 / 4))
  have hzyQ_c : ContinuousOn zYQ (Icc 0 δ) :=
    (((hrpow_c (-(1 / 4))).neg.mul (hdy_c.comp hrad_c hrad_m)).add
      ((Complex.continuous_ofReal.comp_continuousOn ((hn.continuousOn_derivWithin.comp hrad_c
        hrad_m).neg.div (continuousOn_const.mul ((hn.continuousOn.comp hrad_c hrad_m).rpow_const
          (p := (5 / 4 : ℝ)) fun _ hζ ↦ Or.inl (hn.pos (hrad_m hζ)).ne')) fun _ hζ ↦
          mul_ne_zero four_ne_zero (Real.rpow_pos_of_pos (hn.pos (hrad_m hζ)) _).ne')).mul
        (hy_c.comp hrad_c hrad_m))).sub
      ((Complex.continuous_ofReal.comp_continuousOn hσ_c).mul hzy_c)
  have hzyQ_eq : ∀ ζ ∈ Icc 0 δ, zYQ ζ =
      -((Real.rpow (n (liouvilleRadius n ζ)) (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        y1 (liouvilleRadius n ζ) - (liouvilleW n (liouvilleRadius n ζ) : ℂ) * zY ζ := fun ζ hζ ↦ by
    have hnt := hn.pos (hrad_m hζ)
    have hqc : ((Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hnt _).ne'
    dsimp only [zYQ, zY, liouvilleW]
    rw [liouvilleRadius_rightInv hn hζ, rpow_eq_quarter_pow hnt (a := 5 / 4) (m := 5) (by norm_num),
      rpow_eq_quarter_pow hnt (a := 3 / 2) (m := 6) (by norm_num)]
    push_cast; field_simp; ring
  have hzy_d : ∀ ζ ∈ Ioo 0 δ, HasDerivAt zY ((σ ζ : ℂ) * zY ζ + zYQ ζ) ζ := fun ζ hζ ↦ by
    have ht_ioo := liouvilleRadius_mem_Ioo hn hζ; have htI := Ioo_subset_Icc_self ht_ioo
    have hnt := hn.pos htI
    have hy_comp : HasDerivAt (fun s ↦ y (liouvilleRadius n s))
        ((-1 / Real.sqrt (n (liouvilleRadius n ζ))) • y1 (liouvilleRadius n ζ)) ζ := by
      simpa [Function.comp_def] using ((hy1 (liouvilleRadius n ζ) htI).hasDerivAt
        (Icc_mem_nhds ht_ioo.1 ht_ioo.2)).scomp ζ (hasDerivAt_liouvilleRadius hn hζ)
    refine (hy_comp.mul (hasDerivAt_rpow_comp_radius hn (1 / 4 : ℝ) hζ)).congr_deriv ?_
    have hqc : ((Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hnt _).ne'
    dsimp only [zYQ, zY]; simp only [Complex.real_smul]
    rw [rpow_quarter_sub_one hnt, sqrt_eq_quarter_sq hnt, rpow_neg_quarter_eq hnt,
      rpow_eq_quarter_pow hnt (a := 5 / 4) (m := 5) (by norm_num)]
    push_cast; field_simp; ring
  have hzyQ_d : ∀ ζ ∈ Ioo 0 δ,
      HasDerivAt zYQ (-((σ ζ : ℂ) * zYQ ζ + ((σ ζ : ℂ) ^ 2 + k ^ 2) * zY ζ)) ζ := fun ζ hζ ↦ by
    have ht_ioo := liouvilleRadius_mem_Ioo hn hζ; have htI := Ioo_subset_Icc_self ht_ioo
    have ht_nhds := Icc_mem_nhds ht_ioo.1 ht_ioo.2; have hnt := hn.pos htI
    have hrd := hasDerivAt_liouvilleRadius hn hζ
    have hdy_comp : HasDerivAt (fun s ↦ y1 (liouvilleRadius n s))
        ((-1 / Real.sqrt (n (liouvilleRadius n ζ))) •
          (-k ^ 2 * (n (liouvilleRadius n ζ) : ℂ) * y (liouvilleRadius n ζ))) ζ := by
      simpa [Function.comp_def] using
        ((hy2 (liouvilleRadius n ζ) htI).hasDerivAt ht_nhds).scomp ζ hrd
    refine ((((hasDerivAt_rpow_comp_radius hn (-(1 / 4 : ℝ)) hζ).neg.mul hdy_comp).sub
      ((((hasDerivWithinAt_liouvilleW hn htI).hasDerivAt ht_nhds).comp ζ hrd).ofReal_comp.mul
        (hzy_d ζ hζ))).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hζ.1 hζ.2] with s hs
      dsimp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
      exact hzyQ_eq s (Ioo_subset_Icc_self hs)
    have hqc : ((Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hnt _).ne'
    have hW_eq : (liouvilleW n (liouvilleRadius n ζ) : ℂ) = (σ ζ : ℂ) +
        ((n1 (liouvilleRadius n ζ) : ℂ) /
          (4 * ((Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) : ℝ) : ℂ) ^ 6)) := by
      simp only [liouvilleW, liouvilleRadius_rightInv hn (Ioo_subset_Icc_self hζ),
        rpow_eq_quarter_pow hnt (a := 3 / 2) (m := 6) (by norm_num)]
      push_cast; rfl
    dsimp only [zYQ, zY]; simp only [Complex.real_smul, Function.comp_apply, Pi.neg_apply]
    rw [hW_eq, rpow_neg_quarter_sub_one hnt, sqrt_eq_quarter_sq hnt, rpow_neg_quarter_eq hnt,
      rpow_eq_quarter_pow hnt (a := 5 / 4) (m := 5) (by norm_num),
      rpow_eq_quarter_pow hnt (a := 5 / 2) (m := 10) (by norm_num),
      show ((n (liouvilleRadius n ζ) : ℝ) : ℂ) =
        ((Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) ^ 4 : ℝ) : ℂ) by
        exact_mod_cast eq_quarter_pow_four hnt]
    push_cast; field_simp; ring
  exact isSturmLiouvilleSol_of_hasDerivAt_Ioo hδ.le hσ_c hzy_c hzyQ_c hzy_d hzyQ_d

/-- Uniqueness of radial transmission ODE solutions on `[0, 1]`: any `y` satisfying
`IsRadialTEPSol n k y` agrees with `radialTEPSol n k` at every `r ∈ [0, 1]`. -/
theorem eq_radialTEPSol_of_isRadialTEPSol {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {k : ℂ} {y : ℝ → ℂ} (hy : IsRadialTEPSol n k y) {r : ℝ} (hr : r ∈ Icc 0 1) :
    y r = radialTEPSol n k r := by
  obtain ⟨hy1, hy2, hy0, hdy0⟩ := isRadialTEPSol_iff.mp hy
  set δ := liouvilleDelta n; set p := liouvillePotential n; set σ := slPrimitive p
  have hδ := liouvilleDelta_pos hn; have hp := memLp_liouvillePotential hn
  let zY : ℝ → ℂ := fun ζ ↦
    y (liouvilleRadius n ζ) * ((Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) : ℝ) : ℂ)
  let zYQ : ℝ → ℂ := fun ζ ↦
    -((Real.rpow (n (liouvilleRadius n ζ)) (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        derivWithin y (Icc (0 : ℝ) 1) (liouvilleRadius n ζ) +
      ((-derivWithin n (Icc (0 : ℝ) 1) (liouvilleRadius n ζ) /
          (4 * Real.rpow (n (liouvilleRadius n ζ)) (5 / 4 : ℝ)) : ℝ) : ℂ) *
        y (liouvilleRadius n ζ) - (σ ζ : ℂ) * zY ζ
  have hdiff := (isSturmLiouvilleSol_liouvillePullback hn hy1 hy2).sub
    (memLp_slPrimitive hδ.le hp) (isSturmLiouvilleSol_liouvilleTransformedSol hn k)
  have hd_val : (zY - liouvilleTransformedSol n k) δ = 0 := by
    simp only [Pi.sub_apply, zY]
    rw [liouvilleRadius_delta hn, hy0, zero_mul, liouvilleTransformedSol_delta, sub_self]
  have hd_qval : (zYQ - liouvilleTransformedQuasi n k) δ = 0 := by
    have hW := SingularSturmLiouville.fund_wronskian_eq_one hδ.le (memLp_slPrimitive hδ.le hp)
      ⟨hδ.le, le_rfl⟩ (k ^ 2)
    rw [← slPhi_apply δ p k δ, ← slS_apply δ p k δ] at hW
    simp only [Pi.sub_apply, zYQ, zY, liouvilleTransformedQuasi]
    rw [liouvilleRadius_delta hn, hy0, hdy0, mul_one, zero_mul, mul_zero]
    change -((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) + 0 - (σ δ : ℂ) * 0 -
      -((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        (slPhi δ p k δ * SingularSturmLiouville.fundSQuasi δ σ δ (k ^ 2) -
          SingularSturmLiouville.fundCQuasi δ σ δ (k ^ 2) * slS δ p k δ) = 0
    linear_combination ((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) * hW
  have hzy_eq : zY (liouvilleZeta n r) = liouvilleTransformedSol n k (liouvilleZeta n r) :=
    sub_eq_zero.mp (eq_zero_of_isSturmLiouvilleSol_right hδ.le hp hdiff hd_val hd_qval
      ((bijOn_liouvilleZeta hn).1 hr))
  dsimp only [zY] at hzy_eq; rw [liouvilleRadius_leftInv hn hr] at hzy_eq
  have hcancel : ((Real.rpow (n r) (1 / 4 : ℝ) : ℝ) : ℂ) *
      ((Real.rpow (n r) (-(1 / 4 : ℝ)) : ℝ) : ℂ) = 1 :=
    mod_cast (by rw [rpow_neg_quarter_eq (hn.pos hr)]
                 exact mul_inv_cancel₀ (Real.rpow_pos_of_pos (hn.pos hr) _).ne' :
      Real.rpow (n r) (1 / 4 : ℝ) * Real.rpow (n r) (-(1 / 4 : ℝ)) = 1)
  rw [radialTEPSol_apply, ← hzy_eq, mul_assoc, hcancel, mul_one]

/-! ### Characteristic Function `D₀(k)` and Proposition `CharEq` -/

/-- For any solution `y` satisfying `IsRadialTEPSol n k y`, the characteristic function equals
`D₀(k) = sinc(k) y'(1) - cos(k) y(1)` (`eq:CharEq`). -/
theorem charFuncD0_eq_of_isRadialTEPSol {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {k : ℂ} {y : ℝ → ℂ} (hy : IsRadialTEPSol n k y) :
    charFuncD0 n k = complexSinc k * derivWithin y (Icc 0 1) 1 - Complex.cos k * y 1 := by
  have hy1_eq := eq_radialTEPSol_of_isRadialTEPSol hn hy ⟨zero_le_one, le_rfl⟩
  rw [charFuncD0_apply,
    derivWithin_congr (fun r hr ↦ (eq_radialTEPSol_of_isRadialTEPSol hn hy hr).symm) hy1_eq.symm,
    hy1_eq]

/-- Vanishing at the origin: `D₀(0) = 0`. -/
theorem charFuncD0_zero {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    charFuncD0 n 0 = 0 := by
  have hd_w : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ ↦ (s : ℂ)) 1 (Icc 0 1) r :=
    fun r _ ↦ by simpa using (hasDerivAt_id r).hasDerivWithinAt.ofReal_comp
  have hdw_eq : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin (fun s : ℝ ↦ (s : ℂ)) (Icc 0 1) r = 1 :=
    fun r hr ↦ (hd_w r hr).derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)
  have hlin : IsRadialTEPSol n 0 (fun r : ℝ ↦ (r : ℂ)) :=
    isRadialTEPSol_iff.mpr ⟨fun r hr ↦ (hdw_eq r hr).symm ▸ hd_w r hr, fun r hr ↦ by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_mul]
      exact (hasDerivWithinAt_const r (Icc (0 : ℝ) 1) (1 : ℂ)).congr hdw_eq (hdw_eq r hr),
      by simp, hdw_eq 0 ⟨le_rfl, zero_le_one⟩⟩
  rw [charFuncD0_eq_of_isRadialTEPSol hn hlin, hdw_eq 1 ⟨zero_le_one, le_rfl⟩]; simp

/-- Left-endpoint value `z(k, 0) = n(0)^{-1/4} S(k, δ)` (`eq:ConditionsEquivalence`). -/
theorem liouvilleTransformedSol_zero (n : ℝ → ℝ) (k : ℂ) :
    liouvilleTransformedSol n k 0 =
      ((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        slS (liouvilleDelta n) (liouvillePotential n) k (liouvilleDelta n) := by
  rw [liouvilleTransformedSol_apply, slS_zero, slPhi_zero]; ring

/-- Left-endpoint interval derivative `z'(k, 0) = -n(0)^{-1/4} φ(k, δ)` within `[0, δ]`
(`eq:ConditionsEquivalence`). -/
theorem derivWithin_liouvilleTransformedSol_zero {n : ℝ → ℝ}
    (hn : IsAdmissibleRefractiveIndex n) (k : ℂ) :
    derivWithin (liouvilleTransformedSol n k) (Icc 0 (liouvilleDelta n)) 0 =
      -((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        slPhi (liouvilleDelta n) (liouvillePotential n) k (liouvilleDelta n) := by
  have hδ := liouvilleDelta_pos hn; have hp := memLp_liouvillePotential hn
  rw [liouvilleTransformedSol_eq_mul_slT, derivWithin_const_mul _
    (hasDerivWithinAt_slT hδ.le hp k ⟨le_rfl, hδ.le⟩).differentiableWithinAt,
    derivWithin_slT_zero hδ hp k]

/-- Endpoint representation of `D₀(k)` at `ζ = 0` (corrected `eq:CharEq2`, restoring the
overall minus sign). -/
theorem charFuncD0_eq_endpoint {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) (k : ℂ) :
    charFuncD0 n k =
      -((Complex.cos k / ((Real.rpow (n 1) (1 / 4 : ℝ) : ℝ) : ℂ) +
          ((derivWithin n (Icc (0 : ℝ) 1) 1 : ℝ) : ℂ) * complexSinc k /
            (4 * ((Real.rpow (n 1) (5 / 4 : ℝ) : ℝ) : ℂ))) *
          liouvilleTransformedSol n k 0 +
        ((Real.rpow (n 1) (1 / 4 : ℝ) : ℝ) : ℂ) * complexSinc k *
          derivWithin (liouvilleTransformedSol n k) (Icc 0 (liouvilleDelta n)) 0) := by
  have hn1_pos := hn.pos ⟨zero_le_one, le_rfl⟩
  rw [charFuncD0_apply, derivWithin_radialTEPSol_eq hn k ⟨zero_le_one, le_rfl⟩, radialTEPSol_apply,
    liouvilleZeta_one]
  have hqc : ((Real.rpow (n 1) (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hn1_pos _).ne'
  rw [mul_assoc (derivWithin (liouvilleTransformedSol n k) _ _), sqrt_eq_quarter_sq hn1_pos,
    rpow_neg_quarter_eq hn1_pos, rpow_eq_quarter_pow hn1_pos (a := 5 / 4) (m := 5) (by norm_num)]
  push_cast; field_simp; ring

/-- Proposition `CharEq` (corrected `eq:NewCharEq`, retaining the exact `n(0)^{-1/4}` prefactor):
`D₀(k) = n(0)^{-1/4} (a(k) φ(k, δ) + b(k) S(k, δ))`. -/
theorem charFuncD0_eq_fundamental {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) (k : ℂ) :
    charFuncD0 n k =
      ((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        (charCoeffA n k * slPhi (liouvilleDelta n) (liouvillePotential n) k (liouvilleDelta n) +
          charCoeffB n k * slS (liouvilleDelta n) (liouvillePotential n) k (liouvilleDelta n)) := by
  rw [charFuncD0_eq_endpoint hn k, derivWithin_liouvilleTransformedSol_zero hn k,
    liouvilleTransformedSol_zero, charCoeffA_apply, charCoeffB_apply]
  ring

/-- Eigenvalue characterization (`eq:NewCharEq`): `k` is a special transmission eigenvalue if and
only if `a(k) φ(k, δ) + b(k) S(k, δ) = 0`. -/
theorem charFuncD0_eq_zero_iff {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) (k : ℂ) :
    IsTransmissionEigenvalue n k ↔
      charCoeffA n k * slPhi (liouvilleDelta n) (liouvillePotential n) k (liouvilleDelta n) +
        charCoeffB n k *
          slS (liouvilleDelta n) (liouvillePotential n) k (liouvilleDelta n) = 0 := by
  have hc_ne : ((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hn.pos ⟨le_rfl, zero_le_one⟩) _).ne'
  rw [isTransmissionEigenvalue_iff, charFuncD0_eq_fundamental hn k, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hc_ne, fun h ↦ Or.inr h⟩

/-- Conjugate symmetry `D₀(k*) = D₀(k)*` for real admissible refractive indices `n`. -/
theorem charFuncD0_conj {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) (k : ℂ) :
    charFuncD0 n (starRingEnd ℂ k) = starRingEnd ℂ (charFuncD0 n k) := by
  have hδ := liouvilleDelta_pos hn; have hp := memLp_liouvillePotential hn
  have hδmem : liouvilleDelta n ∈ Icc 0 (liouvilleDelta n) := ⟨hδ.le, le_rfl⟩
  have hsinc_conj : complexSinc (starRingEnd ℂ k) = starRingEnd ℂ (complexSinc k) := by
    by_cases hk : k = 0
    · subst hk; simp
    · rw [complexSinc_of_ne_zero hk, complexSinc_of_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hk),
        map_div₀, Complex.sin_conj]
  rw [charFuncD0_eq_fundamental hn, charFuncD0_eq_fundamental hn,
    show charCoeffA n (starRingEnd ℂ k) = starRingEnd ℂ (charCoeffA n k) by
      simp only [charCoeffA_apply, map_mul, Complex.conj_ofReal, hsinc_conj],
    show charCoeffB n (starRingEnd ℂ k) = starRingEnd ℂ (charCoeffB n k) by
      simp only [charCoeffB_apply, map_neg, map_add, map_div₀, map_mul, map_ofNat,
        Complex.conj_ofReal, Complex.cos_conj, hsinc_conj],
    slPhi_conj hδ.le hp hδmem k, slS_conj hδ.le hp hδmem k]
  simp only [map_mul, map_add, Complex.conj_ofReal]

/-- Entire complex differentiability of the characteristic function `D₀(k)`. -/
theorem differentiable_charFuncD0 {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    Differentiable ℂ (charFuncD0 n) := by
  have hδ := liouvilleDelta_pos hn
  have hδmem : liouvilleDelta n ∈ Icc 0 (liouvilleDelta n) := ⟨hδ.le, le_rfl⟩
  rw [show charFuncD0 n = fun k ↦ ((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      (charCoeffA n k * slPhi (liouvilleDelta n) (liouvillePotential n) k (liouvilleDelta n) +
        charCoeffB n k * slS (liouvilleDelta n) (liouvillePotential n) k (liouvilleDelta n)) from
    funext (charFuncD0_eq_fundamental hn)]
  exact (((differentiable_charCoeffA n).mul
      (differentiable_slPhi hδ.le (memLp_liouvillePotential hn) hδmem)).add
    ((differentiable_charCoeffB n).mul
      (differentiable_slS hδ.le (memLp_liouvillePotential hn) hδmem))).const_mul _

/-- Entire analyticity of the characteristic function `D₀(k)` on `ℂ`. -/
theorem analyticOnNhd_charFuncD0 {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    AnalyticOnNhd ℂ (charFuncD0 n) univ :=
  fun k _ ↦ (differentiable_charFuncD0 hn).analyticAt k

end

end Papers.arxiv_2507_16554
