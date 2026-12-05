module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Molodyk, "On the Complexity of Bicycle
   Unitracks", arXiv:2510.10388, https://arxiv.org/abs/2510.10388. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10388.GraphsTheorem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Linear Growth of Horizontal Amplitude and Unbounded Arc Length (Theorems H and B)

Formalization of Section 6 ("Proof of Theorem `hor-ampl`") and **Theorem B** of Ivan Molodyk,
*On the Complexity of Bicycle Unitracks* (`arXiv:2510.10388`). For explicit counterexamples to the
positivity of `c_2` and to global `n ≥ 0` monotonicity when `r_0 > 1`, see
`Papers.«arxiv-2510.10388».AmplitudeCounterexamples`.

## Main declarations

* `leftMostX`, `rightMostX`: leftmost and rightmost horizontal coordinates `l_n = min x_n` and
  `r_n = max x_n`.
* `one_le_rightMostX_unitrackIter`, `rightMostX_unitrackIter_le_zero`: **Proposition `rightbounds`**
  (`1 ≤ r_n ≤ r_0`).
* `HasVerticalTangent`, `exists_verticalTangent_lt_one`,
  `hasVerticalTangent_of_x_eq_leftMostX`, `exists_index_forall_leftMost_hasVerticalTangent`:
  existence of a vertical tangency with `x_N(t_v) < 1` at the first non-graph iterate `γ_N`, and
  Section 6.2 Proposition establishing vertical tangency at every leftmost point of `γ_n` for
  `n ≥ N + 1`.
* `leftMostX_unitrackMap_le_sub_one_of_neg`, `exists_index_leftMostX_succ_le_sub_one`,
  `leftMostX_sub_unitrackMap_le_two`, `leftMostX_sub_succ_le_two`: **Corollary `lest1`**
  (`l_{n+1} ≤ l_n - 1` for `n ≥ N + 1`) and **Proposition `lest2`** (`l_n - l_{n+1} ≤ 2`).
* `horizontalAmplitude_unitrackIter_bounds`, `horizontalAmplitude_unitrackIter_tendsto_atTop`,
  `horizontalAmplitude_unitrackIter_monotone_from`,
  `horizontalAmplitude_unitrackIter_monotone_of_rightMostX_eq_one`: **Theorem `hor-ampl`
  (Theorem H)** — linear growth bounds `n - c_1 ≤ H(γ_n) ≤ 2n - c_2`, divergence to `+∞`,
  monotonicity from `N + 1`, and global `n ≥ 0` monotonicity when `r_0 = 1`.
* `curveLength_unitrackIter_tendsto_atTop`, `curveLength_unitrackIter_unbounded`: **Theorem B** —
  `Len(γ_n) → +∞` as `n → ∞`.

## Source correspondence

* Section 1, Theorem B: `curveLength_unitrackIter_tendsto_atTop`,
  `curveLength_unitrackIter_unbounded`
* Section 4 / 6, Theorem `hor-ampl` (Theorem H): `horizontalAmplitude_unitrackIter_bounds`,
  `horizontalAmplitude_unitrackIter_tendsto_atTop`,
  `horizontalAmplitude_unitrackIter_monotone_from`,
  `horizontalAmplitude_unitrackIter_monotone_of_rightMostX_eq_one`
* Section 6.1, Proposition `rightbounds`: `one_le_rightMostX_unitrackIter`,
  `rightMostX_unitrackIter_le_zero`
* Section 6.2, Vertical tangencies: `HasVerticalTangent`, `exists_verticalTangent_lt_one`,
  `hasVerticalTangent_of_x_eq_leftMostX`, `exists_index_forall_leftMost_hasVerticalTangent`
* Section 6.3, Corollary `lest1` and Proposition `lest2`:
  `exists_index_leftMostX_succ_le_sub_one`, `leftMostX_sub_succ_le_two`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2510_10388

/-! ### Leftmost and rightmost horizontal coordinates (`l_n` and `r_n`) -/

/-- Leftmost horizontal coordinate `l(γ) = min_{t ∈ [a, b]} x(t)`. -/
noncomputable def leftMostX (γ : PlanarCurve) : ℝ :=
  sInf (γ.x '' γ.domain)

/-- Rightmost horizontal coordinate `r(γ) = max_{t ∈ [a, b]} x(t)`. -/
noncomputable def rightMostX (γ : PlanarCurve) : ℝ :=
  sSup (γ.x '' γ.domain)

theorem leftMostX_def (γ : PlanarCurve) : leftMostX γ = sInf (γ.x '' γ.domain) := rfl

theorem rightMostX_def (γ : PlanarCurve) : rightMostX γ = sSup (γ.x '' γ.domain) := rfl

theorem horizontalAmplitude_eq_rightMostX_sub_leftMostX (γ : PlanarCurve) :
    horizontalAmplitude γ = rightMostX γ - leftMostX γ :=
  rfl

theorem leftMostX_le_x {γ : ImmersedPlanarCurve} {t : ℝ} (ht : t ∈ γ.domain) :
    leftMostX γ.1 ≤ γ.x t :=
  csInf_le (isCompact_Icc.image_of_continuousOn γ.continuousOn_x).bddBelow
    (mem_image_of_mem γ.1.x ht)

theorem x_le_rightMostX {γ : ImmersedPlanarCurve} {t : ℝ} (ht : t ∈ γ.domain) :
    γ.x t ≤ rightMostX γ.1 :=
  le_csSup (isCompact_Icc.image_of_continuousOn γ.continuousOn_x).bddAbove
    (mem_image_of_mem γ.1.x ht)

theorem exists_x_eq_leftMostX (γ : ImmersedPlanarCurve) :
    ∃ t ∈ γ.domain, γ.x t = leftMostX γ.1 :=
  (isCompact_Icc.image_of_continuousOn γ.continuousOn_x).sInf_mem
    ((nonempty_Icc.mpr γ.hab.le).image γ.1.x)

theorem exists_x_eq_rightMostX (γ : ImmersedPlanarCurve) :
    ∃ t ∈ γ.domain, γ.x t = rightMostX γ.1 :=
  (isCompact_Icc.image_of_continuousOn γ.continuousOn_x).sSup_mem
    ((nonempty_Icc.mpr γ.hab.le).image γ.1.x)

theorem planeX_unitTangent_le_one (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) :
    planeX (γ.unitTangent t) ≤ 1 := by
  have h1 : ‖γ.unitTangent t‖ ^ 2 = 1 := by
    rw [γ.norm_unitTangent ht, one_pow]
  rw [norm_sq_eq_planeX_sq_add_planeY_sq] at h1
  nlinarith [sq_nonneg (planeY (γ.unitTangent t))]

theorem neg_one_le_planeX_unitTangent (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) :
    -1 ≤ planeX (γ.unitTangent t) := by
  have h1 : ‖γ.unitTangent t‖ ^ 2 = 1 := by
    rw [γ.norm_unitTangent ht, one_pow]
  rw [norm_sq_eq_planeX_sq_add_planeY_sq] at h1
  nlinarith [sq_nonneg (planeY (γ.unitTangent t))]

/-- **Proposition `rightbounds` (lower bound)**: `1 ≤ r_n` for all `n ∈ ℕ`. -/
theorem one_le_rightMostX_unitrackIter (γ₀ : HorizontalUnitrack) (n : ℕ) :
    1 ≤ rightMostX (unitrackIter γ₀ n).toCurve.1 := by
  have h := x_le_rightMostX (unitrackIter γ₀ n).toCurve.b_mem_domain
  have hxb : (unitrackIter γ₀ n).toCurve.x (unitrackIter γ₀ n).toCurve.b = 1 :=
    (unitrackIter γ₀ n).x_b
  linarith

theorem rightMostX_unitrackMap_le (γ : HorizontalUnitrack) :
    rightMostX (unitrackMap γ).toCurve.1 ≤ rightMostX γ.toCurve.1 := by
  refine csSup_le ((nonempty_Icc.mpr γ.hab.le).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  change (unitrackMap γ).x t ≤ rightMostX γ.toCurve.1
  rw [unitrackMap_x]
  change γ.toCurve.x t + planeX (γ.toCurve.unitTangent t) - 1 ≤ rightMostX γ.toCurve.1
  have hTx := planeX_unitTangent_le_one γ.toCurve ht
  have hx := x_le_rightMostX (γ := γ.toCurve) ht
  linarith

/-- **Proposition `rightbounds` (upper bound)**: `r_n ≤ r_0` for all `n ∈ ℕ`. -/
theorem rightMostX_unitrackIter_le_zero (γ₀ : HorizontalUnitrack) (n : ℕ) :
    rightMostX (unitrackIter γ₀ n).toCurve.1 ≤ rightMostX γ₀.toCurve.1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [unitrackIter_succ]
    exact (rightMostX_unitrackMap_le (unitrackIter γ₀ n)).trans ih

/-- **Proposition `lest2` (all iterates)**: `l_n - l_{n+1} ≤ 2` for all `n ∈ ℕ`. -/
theorem leftMostX_sub_unitrackMap_le_two (γ : HorizontalUnitrack) :
    leftMostX γ.toCurve.1 - leftMostX (unitrackMap γ).toCurve.1 ≤ 2 := by
  have hle : leftMostX γ.toCurve.1 - 2 ≤ leftMostX (unitrackMap γ).toCurve.1 := by
    refine le_csInf ((nonempty_Icc.mpr γ.hab.le).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    change leftMostX γ.toCurve.1 - 2 ≤ (unitrackMap γ).x t
    rw [unitrackMap_x]
    change leftMostX γ.toCurve.1 - 2 ≤ γ.toCurve.x t + planeX (γ.toCurve.unitTangent t) - 1
    have ht' : t ∈ γ.toCurve.domain := ht
    have hTx := neg_one_le_planeX_unitTangent γ.toCurve ht'
    have hx := leftMostX_le_x (γ := γ.toCurve) ht'
    linarith
  linarith

theorem leftMostX_sub_succ_le_two (γ₀ : HorizontalUnitrack) (n : ℕ) :
    leftMostX (unitrackIter γ₀ n).toCurve.1 -
      leftMostX (unitrackIter γ₀ (n + 1)).toCurve.1 ≤ 2 := by
  rw [unitrackIter_succ]
  exact leftMostX_sub_unitrackMap_le_two (unitrackIter γ₀ n)

theorem rightMostX_sub_unitrackMap_le_one (γ : HorizontalUnitrack) :
    rightMostX γ.toCurve.1 - rightMostX (unitrackMap γ).toCurve.1 ≤ 1 := by
  obtain ⟨t, ht, hmax⟩ := exists_x_eq_rightMostX γ.toCurve
  by_cases hr1 : rightMostX γ.toCurve.1 ≤ 1
  · have h1 := one_le_rightMostX_unitrackIter γ 1
    rw [unitrackIter_succ, unitrackIter_zero] at h1
    linarith
  · push Not at hr1
    have hta : t ≠ γ.a := fun h ↦ by
      have hxa : γ.toCurve.x γ.a = 0 := γ.x_a
      linarith [h ▸ hmax]
    have htb : t ≠ γ.b := fun h ↦ by
      have hxb : γ.toCurve.x γ.b = 1 := γ.x_b
      linarith [h ▸ hmax]
    have ht_ioo : t ∈ Ioo γ.a γ.b :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
    have hloc : IsLocalMax γ.toCurve.x t := by
      filter_upwards [Icc_mem_nhds ht_ioo.1 ht_ioo.2] with u hu
      change γ.toCurve.x u ≤ γ.toCurve.x t
      rw [hmax]
      exact x_le_rightMostX hu
    have hderiv0 : deriv γ.toCurve.x t = 0 := hloc.deriv_eq_zero
    have hdw0 : derivWithin γ.toCurve.x γ.domain t = 0 := by
      have hd := (γ.toCurve.differentiableOn_x t ht).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds ht_ioo.1 ht_ioo.2)
      rwa [hd.deriv] at hderiv0
    have hTx0 : planeX (γ.unitTangent t) = 0 := by
      change planeX (‖γ.toCurve.vel t‖⁻¹ • γ.toCurve.vel t) = 0
      rw [planeX_smul, ← γ.toCurve.derivWithin_x ht]
      change ‖γ.toCurve.vel t‖⁻¹ * derivWithin γ.toCurve.x γ.domain t = 0
      rw [hdw0, mul_zero]
    have hphi_t : (unitrackMap γ).x t = rightMostX γ.toCurve.1 - 1 := by
      rw [unitrackMap_x, hTx0]
      change γ.toCurve.x t + 0 - 1 = _
      linarith
    have ht_map : t ∈ (unitrackMap γ).toCurve.domain := ht
    have hle := x_le_rightMostX (γ := (unitrackMap γ).toCurve) ht_map
    change (unitrackMap γ).x t ≤ rightMostX (unitrackMap γ).toCurve.1 at hle
    linarith

/-! ### Vertical tangencies and inductive left-shift -/

/-- A curve `γ` has a vertical tangent at `t ∈ γ.domain` if `x'(t) = 0`. -/
def HasVerticalTangent (γ : ImmersedPlanarCurve) (t : ℝ) : Prop :=
  t ∈ γ.domain ∧ derivWithin γ.x γ.domain t = 0

theorem HasVerticalTangent.planeX_unitTangent_eq_zero {γ : ImmersedPlanarCurve} {t : ℝ}
    (hv : HasVerticalTangent γ t) : planeX (γ.unitTangent t) = 0 := by
  rw [ImmersedPlanarCurve.unitTangent_def, planeX_smul, ← γ.derivWithin_x hv.1, hv.2, mul_zero]

/-- If `γ ∈ Y` is not a smooth graph on `[0, 1]`, then `x'(t)` must vanish at some point of
`[γ.a, γ.b]`. -/
private theorem exists_derivWithin_x_eq_zero_of_not_isSmoothGraph (γ : HorizontalUnitrack)
    (hng : ¬ ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval γ f) :
    ∃ t ∈ γ.domain, derivWithin γ.toCurve.x γ.domain t = 0 := by
  by_contra hall
  push Not at hall
  have hxpos : ∀ t ∈ γ.domain, 0 < derivWithin γ.toCurve.x γ.domain t := by
    have hcont : ContinuousOn (derivWithin γ.toCurve.x γ.domain) γ.domain :=
      (continuous_planeX.comp_continuousOn γ.toCurve.continuousOn_vel).congr fun u hu ↦
        γ.toCurve.derivWithin_x hu
    obtain ⟨t₀, ht₀_mem, ht₀_deriv⟩ := exists_deriv_eq_slope γ.toCurve.x γ.hab
      γ.toCurve.continuousOn_x (fun u hu ↦
        (γ.toCurve.differentiableOn_x u (Ioo_subset_Icc_self hu)).mono Ioo_subset_Icc_self)
    have ht₀_dom : t₀ ∈ γ.domain := Ioo_subset_Icc_self ht₀_mem
    have ht₀_dw : derivWithin γ.toCurve.x γ.domain t₀ =
        (γ.toCurve.x γ.b - γ.toCurve.x γ.a) / (γ.b - γ.a) := by
      have hd := ((γ.toCurve.differentiableOn_x t₀ ht₀_dom).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds ht₀_mem.1 ht₀_mem.2))
      change derivWithin γ.toCurve.x γ.toCurve.domain t₀ = _
      rw [← hd.deriv]
      exact ht₀_deriv
    have ht₀_pos : 0 < derivWithin γ.toCurve.x γ.domain t₀ := by
      rw [ht₀_dw]
      have hxb : γ.toCurve.x γ.b = 1 := γ.x_b
      have hxa : γ.toCurve.x γ.a = 0 := γ.x_a
      rw [hxb, hxa, sub_zero]
      exact div_pos zero_lt_one (sub_pos.mpr γ.hab)
    intro t ht
    by_contra hle
    push Not at hle
    have ht_neg : derivWithin γ.toCurve.x γ.domain t < 0 := lt_of_le_of_ne hle (hall t ht)
    rcases lt_trichotomy t t₀ with htt₀ | rfl | ht₀t
    · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc htt₀.le
        (hcont.mono (Icc_subset_Icc ht.1 ht₀_dom.2)) ⟨ht_neg.le, ht₀_pos.le⟩
      exact hall u ⟨ht.1.trans hu.1, hu.2.trans ht₀_dom.2⟩ hu0
    · linarith
    · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' ht₀t.le
        (hcont.mono (Icc_subset_Icc ht₀_dom.1 ht.2)) ⟨ht_neg.le, ht₀_pos.le⟩
      exact hall u ⟨ht₀_dom.1.trans hu.1, hu.2.trans ht.2⟩ hu0
  have hstrict : StrictMonoOn γ.toCurve.x γ.domain := by
    refine strictMonoOn_of_deriv_pos (convex_Icc γ.a γ.b) γ.toCurve.continuousOn_x fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have htd : t ∈ γ.domain := Ioo_subset_Icc_self ht
    have hd := ((γ.toCurve.differentiableOn_x t htd).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))
    rw [hd.deriv]
    exact hxpos t htd
  have himg : γ.toCurve.x '' γ.domain = Icc 0 1 := by
    have h1 := γ.toCurve.continuousOn_x.image_Icc_of_monotoneOn γ.hab.le hstrict.monotoneOn
    change γ.toCurve.x '' Icc γ.a γ.b = Icc 0 1
    have hxa : γ.toCurve.x γ.a = 0 := γ.x_a
    have hxb : γ.toCurve.x γ.b = 1 := γ.x_b
    simpa [hxa, hxb] using h1
  let xInv : ℝ → ℝ := Function.invFunOn γ.toCurve.x γ.domain
  have hmaps : MapsTo xInv (Icc 0 1) γ.domain := by
    intro u hu
    rw [← himg] at hu
    exact (surjOn_image γ.toCurve.x γ.domain).mapsTo_invFunOn hu
  have hright : ∀ u ∈ Icc (0 : ℝ) 1, γ.toCurve.x (xInv u) = u := by
    intro u hu
    rw [← himg] at hu
    exact (surjOn_image γ.toCurve.x γ.domain).rightInvOn_invFunOn hu
  have hleft : ∀ t ∈ γ.domain, xInv (γ.toCurve.x t) = t := fun t ht ↦
    hstrict.injOn.leftInvOn_invFunOn ht
  have hcont_inv : ContinuousOn xInv (Icc 0 1) := by
    have : CompactSpace γ.domain := isCompact_iff_compactSpace.mp isCompact_Icc
    let e : γ.domain ≃ Icc (0 : ℝ) 1 :=
      { toFun := fun t ↦ ⟨γ.toCurve.x t.1, by rw [← himg]; exact mem_image_of_mem _ t.2⟩
        invFun := fun u ↦ ⟨xInv u.1, hmaps u.2⟩
        left_inv := fun t ↦ Subtype.ext (hleft t.1 t.2)
        right_inv := fun u ↦ Subtype.ext (hright u.1 u.2) }
    have hc : Continuous e :=
      (continuousOn_iff_continuous_domRestrict.mp γ.toCurve.continuousOn_x).subtype_mk _
    let h := hc.homeoOfEquivCompactToT2
    exact continuousOn_iff_continuous_domRestrict.mpr
      (continuous_subtype_val.comp h.symm.continuous)
  have hderiv_inv : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt xInv (derivWithin γ.toCurve.x γ.domain (xInv u))⁻¹ (Icc 0 1) u := by
    intro u hu
    rw [hasDerivWithinAt_iff_tendsto_slope]
    let t := xInv u
    have ht : t ∈ γ.domain := hmaps hu
    have hsl : Tendsto (slope γ.toCurve.x t) (𝓝[γ.domain \ {t}] t)
        (𝓝 (derivWithin γ.toCurve.x γ.domain t)) :=
      hasDerivWithinAt_iff_tendsto_slope.mp (γ.toCurve.differentiableOn_x t ht).hasDerivWithinAt
    have hsl_inv : Tendsto (fun v ↦ (slope γ.toCurve.x t v)⁻¹) (𝓝[γ.domain \ {t}] t)
        (𝓝 (derivWithin γ.toCurve.x γ.domain t)⁻¹) :=
      hsl.inv₀ (hxpos t ht).ne'
    have htend : Tendsto xInv (𝓝[Icc (0 : ℝ) 1 \ {u}] u) (𝓝[γ.domain \ {t}] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(hcont_inv u hu).mono sdiff_subset, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u' hu'
      refine ⟨hmaps hu'.1, fun heq ↦ hu'.2 ?_⟩
      have h1 : γ.toCurve.x (xInv u') = γ.toCurve.x (xInv u) := by rw [heq]
      rwa [hright u' hu'.1, hright u hu] at h1
    refine (hsl_inv.comp htend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u' hu'
    simp only [Function.comp_apply, slope_def_field]
    rw [hright u' hu'.1, hright u hu, inv_div]
  have hcd_inv_nat : ∀ k : ℕ, ContDiffOn ℝ k xInv (Icc 0 1) := by
    intro k
    induction k with
    | zero => exact contDiffOn_zero.mpr hcont_inv
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
      refine ⟨fun u hu ↦ (hderiv_inv u hu).differentiableWithinAt,
        fun h ↦ absurd h (by simp), ?_⟩
      have hdx_cd : ContDiffOn ℝ ∞ (derivWithin γ.toCurve.x γ.domain) γ.domain :=
        (contDiff_planeX.comp_contDiffOn γ.toCurve.contDiffOn_vel).congr fun t ht ↦
          γ.toCurve.derivWithin_x ht
      have hcomp :
          ContDiffOn ℝ k (fun u ↦ (derivWithin γ.toCurve.x γ.domain (xInv u))⁻¹) (Icc 0 1) :=
        ((hdx_cd.inv fun t ht ↦ (hxpos t ht).ne').of_le (by simp)).comp ih hmaps
      exact hcomp.congr fun u hu ↦
        (hderiv_inv u hu).derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)
  have hcd_inv : ContDiffOn ℝ ∞ xInv (Icc 0 1) := contDiffOn_infty.mpr hcd_inv_nat
  apply hng
  refine ⟨γ.toCurve.y ∘ xInv, γ.toCurve.contDiffOn_y.comp hcd_inv hmaps, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [← himg]
    exact mem_image_of_mem _ ht
  · simp only [Function.comp_apply]
    change γ.toCurve.y t = γ.toCurve.y (xInv (γ.toCurve.x t))
    rw [hleft t ht]

/-- **Section 6.2 key lemma**: if `γ ∈ Y` is not a smooth graph on `[0, 1]`, then there exists
`t_v ∈ γ.domain` with `HasVerticalTangent γ.toCurve t_v` and `γ.x t_v < 1`. -/
theorem exists_verticalTangent_lt_one (γ : HorizontalUnitrack)
    (hng : ¬ ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval γ f) :
    ∃ t_v ∈ γ.domain, HasVerticalTangent γ.toCurve t_v ∧ γ.x t_v < 1 := by
  obtain ⟨t_r, ht_r, hderiv_r⟩ := exists_derivWithin_x_eq_zero_of_not_isSmoothGraph γ hng
  by_cases hxr : γ.x t_r < 1
  · exact ⟨t_r, ht_r, ⟨ht_r, hderiv_r⟩, hxr⟩
  · push Not at hxr
    have hb_mem : γ.b ∈ γ.toCurve.domain := γ.toCurve.b_mem_domain
    have hxb_vel : derivWithin γ.toCurve.x γ.domain γ.b = ‖γ.toCurve.vel γ.b‖ := by
      change derivWithin γ.toCurve.x γ.toCurve.domain γ.b = ‖γ.toCurve.vel γ.b‖
      rw [γ.toCurve.derivWithin_x hb_mem]
      have hvel : γ.toCurve.vel γ.b = ‖γ.toCurve.vel γ.b‖ • γ.toCurve.unitTangent γ.b := by
        rw [ImmersedPlanarCurve.unitTangent_def, smul_smul,
          mul_inv_cancel₀ (γ.toCurve.norm_vel_pos hb_mem).ne', one_smul]
      have hub : γ.toCurve.unitTangent γ.b = planePt 1 0 := γ.unitTangent_b
      conv_lhs => rw [hvel]
      rw [planeX_smul, hub, planeX_planePt, mul_one]
    have hxb_pos : 0 < derivWithin γ.toCurve.x γ.domain γ.b := by
      rw [hxb_vel]
      exact γ.toCurve.norm_vel_pos hb_mem
    have htr_lt_b : t_r < γ.b := lt_of_le_of_ne ht_r.2 fun h ↦ by
      rw [h] at hderiv_r
      exact hxb_pos.ne' hderiv_r
    have hcont_dx : ContinuousOn (derivWithin γ.toCurve.x γ.domain) γ.domain :=
      (continuous_planeX.comp_continuousOn γ.toCurve.continuousOn_vel).congr fun u hu ↦
        γ.toCurve.derivWithin_x hu
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
      (hcont_dx γ.b hb_mem) (derivWithin γ.toCurve.x γ.domain γ.b / 2)
      (half_pos hxb_pos)
    let t_l := γ.b - min (δ / 2) ((γ.b - t_r) / 2)
    have hmin_pos : 0 < min (δ / 2) ((γ.b - t_r) / 2) :=
      lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr htr_lt_b))
    have htr_lt_tl : t_r < t_l := by
      dsimp [t_l]
      linarith [min_le_right (δ / 2) ((γ.b - t_r) / 2)]
    have htl_lt_b : t_l < γ.b := by
      dsimp [t_l]
      linarith
    have htl_dom : t_l ∈ γ.domain := ⟨ht_r.1.trans htr_lt_tl.le, htl_lt_b.le⟩
    have hdx_pos_on : ∀ u ∈ Icc t_l γ.b, 0 < derivWithin γ.toCurve.x γ.domain u := by
      intro u hu
      have hud : u ∈ γ.domain := ⟨htl_dom.1.trans hu.1, hu.2⟩
      have hdist : dist u γ.b < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub]
        have hsub : γ.b - u ≤ γ.b - t_l := sub_le_sub_left hu.1 γ.b
        have htl_sub : γ.b - t_l = min (δ / 2) ((γ.b - t_r) / 2) := by dsimp [t_l]; ring
        linarith [min_le_left (δ / 2) ((γ.b - t_r) / 2)]
      have hlt := hδ_ball hud hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith [hlt.1]
    have hxl_lt_one : γ.x t_l < 1 := by
      have hstrict : StrictMonoOn γ.toCurve.x (Icc t_l γ.b) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc t_l γ.b)
          (γ.toCurve.continuousOn_x.mono fun u hu ↦ ⟨htl_dom.1.trans hu.1, hu.2⟩)
          fun u hu ↦ ?_
        rw [interior_Icc] at hu
        have hud : u ∈ γ.domain := ⟨htl_dom.1.trans hu.1.le, hu.2.le⟩
        have hd := ((γ.toCurve.differentiableOn_x u hud).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt htl_dom.1 hu.1) hu.2))
        rw [hd.deriv]
        exact hdx_pos_on u (Ioo_subset_Icc_self hu)
      have hlt := hstrict (left_mem_Icc.mpr htl_lt_b.le) (right_mem_Icc.mpr htl_lt_b.le) htl_lt_b
      have hxb : γ.toCurve.x γ.b = 1 := γ.x_b
      change γ.toCurve.x t_l < 1
      linarith
    have hsub_rl : Icc t_r t_l ⊆ γ.domain := fun u hu ↦ ⟨ht_r.1.trans hu.1, hu.2.trans htl_dom.2⟩
    obtain ⟨t_v, htv_mem, htv_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr htr_lt_tl.le)
      (γ.toCurve.continuousOn_x.mono hsub_rl)
    have htv_le_xl : γ.x t_v ≤ γ.x t_l := htv_min (right_mem_Icc.mpr htr_lt_tl.le)
    have htv_lt_one : γ.x t_v < 1 := lt_of_le_of_lt htv_le_xl hxl_lt_one
    have htv_ne_tr : t_v ≠ t_r := fun h ↦ by
      rw [h] at htv_lt_one
      linarith
    have htv_ne_tl : t_v ≠ t_l := fun h ↦ by
      rw [h] at htv_min
      have hd : HasDerivWithinAt γ.toCurve.x (derivWithin γ.toCurve.x γ.domain t_l)
          (Icc t_r t_l) t_l :=
        ((γ.toCurve.differentiableOn_x t_l htl_dom).hasDerivWithinAt).mono hsub_rl
      have hpos_l : 0 < derivWithin γ.toCurve.x γ.domain t_l :=
        hdx_pos_on t_l (left_mem_Icc.mpr htl_lt_b.le)
      have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds hpos_l)
      rw [eventually_nhdsWithin_iff] at hsl
      obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hsl
      let u := max ((t_r + t_l) / 2) (t_l - ε / 2)
      have hu_lt : u < t_l := max_lt (by linarith) (by linarith)
      have hu_gt : t_r < u := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hu_dist : dist u t_l < ε := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_lt.le), neg_sub]
        have : t_l - ε / 2 ≤ u := le_max_right _ _
        linarith
      have hslope_pos : 0 < slope γ.toCurve.x t_l u :=
        hε hu_dist ⟨⟨hu_gt.le, hu_lt.le⟩, hu_lt.ne⟩
      rw [slope_def_field, div_pos_iff] at hslope_pos
      have hmin_u : γ.toCurve.x t_l ≤ γ.toCurve.x u := htv_min ⟨hu_gt.le, hu_lt.le⟩
      rcases hslope_pos with ⟨_, hden⟩ | ⟨hnum, _⟩ <;> linarith
    have htv_ioo : t_v ∈ Ioo t_r t_l :=
      ⟨lt_of_le_of_ne htv_mem.1 (Ne.symm htv_ne_tr), lt_of_le_of_ne htv_mem.2 htv_ne_tl⟩
    have htv_dom : t_v ∈ γ.domain := hsub_rl htv_mem
    have hloc : IsLocalMin γ.toCurve.x t_v := by
      filter_upwards [Icc_mem_nhds htv_ioo.1 htv_ioo.2] with u hu
      exact htv_min hu
    have hderiv0 : deriv γ.toCurve.x t_v = 0 := hloc.deriv_eq_zero
    have hdw0 : derivWithin γ.toCurve.x γ.domain t_v = 0 := by
      have hd := (γ.toCurve.differentiableOn_x t_v htv_dom).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt ht_r.1 htv_ioo.1) (lt_of_lt_of_le htv_ioo.2 htl_dom.2))
      rwa [hd.deriv] at hderiv0
    exact ⟨t_v, htv_dom, ⟨htv_dom, hdw0⟩, htv_lt_one⟩

/-- When `leftMostX γ < 0`, every minimizer of `x` on `[γ.a, γ.b]` has a vertical tangent, and
`leftMostX (φ γ) ≤ leftMostX γ - 1`. -/
theorem leftMostX_unitrackMap_le_sub_one_of_neg (γ : HorizontalUnitrack)
    (hl_neg : leftMostX γ.toCurve.1 < 0) :
    leftMostX (unitrackMap γ).toCurve.1 ≤ leftMostX γ.toCurve.1 - 1 := by
  obtain ⟨t_m, htm_dom, htm_eq⟩ := exists_x_eq_leftMostX γ.toCurve
  have htm_ne_a : t_m ≠ γ.a := fun h ↦ by
    have hxa : γ.toCurve.x γ.a = 0 := γ.x_a
    linarith [h ▸ htm_eq]
  have htm_ne_b : t_m ≠ γ.b := fun h ↦ by
    have hxb : γ.toCurve.x γ.b = 1 := γ.x_b
    linarith [h ▸ htm_eq]
  have htm_ioo : t_m ∈ Ioo γ.a γ.b :=
    ⟨lt_of_le_of_ne htm_dom.1 (Ne.symm htm_ne_a), lt_of_le_of_ne htm_dom.2 htm_ne_b⟩
  have hloc : IsLocalMin γ.toCurve.x t_m := by
    filter_upwards [Icc_mem_nhds htm_ioo.1 htm_ioo.2] with u hu
    change γ.toCurve.x t_m ≤ γ.toCurve.x u
    rw [htm_eq]
    exact leftMostX_le_x hu
  have hderiv0 : deriv γ.toCurve.x t_m = 0 := hloc.deriv_eq_zero
  have hdw0 : derivWithin γ.toCurve.x γ.domain t_m = 0 := by
    have hd := (γ.toCurve.differentiableOn_x t_m htm_dom).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds htm_ioo.1 htm_ioo.2)
    rwa [hd.deriv] at hderiv0
  have hv : HasVerticalTangent γ.toCurve t_m := ⟨htm_dom, hdw0⟩
  have hphi_tm : (unitrackMap γ).x t_m = leftMostX γ.toCurve.1 - 1 := by
    rw [unitrackMap_x]
    change γ.toCurve.x t_m + planeX (γ.toCurve.unitTangent t_m) - 1 = _
    rw [hv.planeX_unitTangent_eq_zero]
    linarith
  have htm_map : t_m ∈ (unitrackMap γ).toCurve.domain := htm_dom
  have hle := leftMostX_le_x (γ := (unitrackMap γ).toCurve) htm_map
  change leftMostX (unitrackMap γ).toCurve.1 ≤ (unitrackMap γ).x t_m at hle
  linarith

/-- **Corollary `lest1`**: if `γ₀` is not trivial, there exists `N : ℕ` such that for all
`n ≥ N + 1`, `l_{n+1} ≤ l_n - 1` (and `l_n < 0`). -/
theorem exists_index_leftMostX_succ_le_sub_one (γ₀ : HorizontalUnitrack)
    (hnt : ¬ γ₀.IsTrivial) :
    ∃ N : ℕ, ∀ n ≥ N + 1,
      leftMostX (unitrackIter γ₀ n).toCurve.1 < 0 ∧
      leftMostX (unitrackIter γ₀ (n + 1)).toCurve.1 ≤
        leftMostX (unitrackIter γ₀ n).toCurve.1 - 1 := by
  have hnot_all : ¬ ∀ n : ℕ, ∃ f : ℝ → ℝ, IsSmoothGraphOnUnitInterval (unitrackIter γ₀ n) f :=
    fun hall ↦ hnt (isTrivial_of_forall_isSmoothGraph γ₀ hall)
  push Not at hnot_all
  obtain ⟨N, hN_ng⟩ := hnot_all
  obtain ⟨t_v, htv_dom, htv_vt, htv_lt1⟩ :=
    exists_verticalTangent_lt_one (unitrackIter γ₀ N) (fun ⟨f, hf⟩ ↦ hN_ng f hf)
  have hl_N1_neg : leftMostX (unitrackIter γ₀ (N + 1)).toCurve.1 < 0 := by
    have hphi_tv : (unitrackIter γ₀ (N + 1)).x t_v = (unitrackIter γ₀ N).x t_v - 1 := by
      rw [unitrackIter_succ, unitrackMap_x]
      change (unitrackIter γ₀ N).toCurve.x t_v +
        planeX ((unitrackIter γ₀ N).toCurve.unitTangent t_v) - 1 = _
      rw [htv_vt.planeX_unitTangent_eq_zero, add_zero]
      rfl
    have htv_N1 : t_v ∈ (unitrackIter γ₀ (N + 1)).toCurve.domain := by
      change t_v ∈ (unitrackIter γ₀ (N + 1)).domain
      rw [unitrackIter_domain]
      exact (unitrackIter_domain γ₀ N) ▸ htv_dom
    have hle := leftMostX_le_x (γ := (unitrackIter γ₀ (N + 1)).toCurve) htv_N1
    change leftMostX (unitrackIter γ₀ (N + 1)).toCurve.1 ≤ (unitrackIter γ₀ (N + 1)).x t_v at hle
    linarith
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    rw [Nat.add_zero]
    refine ⟨hl_N1_neg, ?_⟩
    rw [unitrackIter_succ]
    exact leftMostX_unitrackMap_le_sub_one_of_neg (unitrackIter γ₀ (N + 1)) hl_N1_neg
  | succ k ih =>
    have hprev := ih (by omega)
    have hneg_next : leftMostX (unitrackIter γ₀ (N + 1 + (k + 1))).toCurve.1 < 0 := by
      rw [← Nat.add_assoc]
      linarith [hprev.1, hprev.2]
    refine ⟨hneg_next, ?_⟩
    rw [unitrackIter_succ]
    exact leftMostX_unitrackMap_le_sub_one_of_neg _ hneg_next

/-! ### Theorem `hor-ampl` (Theorem H) and Theorem B -/

/-- **Theorem `hor-ampl` (Theorem H, monotonicity from `N + 1`)**: for every non-trivial
horizontal unitrack `γ₀`, there exists `M₀ : ℕ` such that `H(γ_n)` is non-decreasing for
`n ≥ M₀`. -/
theorem horizontalAmplitude_unitrackIter_monotone_from (γ₀ : HorizontalUnitrack)
    (hnt : ¬ γ₀.IsTrivial) :
    ∃ M₀ : ℕ, ∀ m n : ℕ, M₀ ≤ m → m ≤ n →
      horizontalAmplitude (unitrackIter γ₀ m).toCurve.1 ≤
        horizontalAmplitude (unitrackIter γ₀ n).toCurve.1 := by
  obtain ⟨N, hN⟩ := exists_index_leftMostX_succ_le_sub_one γ₀ hnt
  refine ⟨N + 1, fun m n hm hmn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
    refine (ih (by omega)).trans ?_
    rw [← Nat.add_assoc, horizontalAmplitude_eq_rightMostX_sub_leftMostX,
      horizontalAmplitude_eq_rightMostX_sub_leftMostX, unitrackIter_succ]
    have hr := rightMostX_sub_unitrackMap_le_one (unitrackIter γ₀ (m + k))
    have hl := (hN (m + k) (by omega)).2
    rw [unitrackIter_succ] at hl
    linarith

/-- **Theorem `hor-ampl` (Theorem H, linear growth bounds)**: for every non-trivial horizontal
unitrack `γ₀`, there exist constants `c_1 > 0` and `c_2 : ℝ` such that for all `n ∈ ℕ`,
`n - c_1 ≤ H(γ_n) ≤ 2n - c_2`. -/
theorem horizontalAmplitude_unitrackIter_bounds (γ₀ : HorizontalUnitrack)
    (hnt : ¬ γ₀.IsTrivial) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ ∀ n : ℕ,
      (n : ℝ) - c₁ ≤ horizontalAmplitude (unitrackIter γ₀ n).toCurve.1 ∧
      horizontalAmplitude (unitrackIter γ₀ n).toCurve.1 ≤ 2 * (n : ℝ) - c₂ := by
  obtain ⟨N, hN⟩ := exists_index_leftMostX_succ_le_sub_one γ₀ hnt
  let M₀ := N + 1
  let lM := leftMostX (unitrackIter γ₀ M₀).toCurve.1
  let r₀ := rightMostX γ₀.toCurve.1
  have hl_tail : ∀ k : ℕ,
      lM - 2 * (k : ℝ) ≤ leftMostX (unitrackIter γ₀ (M₀ + k)).toCurve.1 ∧
      leftMostX (unitrackIter γ₀ (M₀ + k)).toCurve.1 ≤ lM - (k : ℝ) := by
    intro k
    induction k with
    | zero => simp [lM]
    | succ k ih =>
      have h1 := (hN (M₀ + k) (by omega)).2
      have h2 := leftMostX_sub_succ_le_two γ₀ (M₀ + k)
      rw [← Nat.add_assoc M₀ k 1]
      push_cast
      refine ⟨by linarith [ih.1, h2], by linarith [ih.2, h1]⟩
  let c₁_tail : ℝ := (M₀ : ℝ) + lM - 1
  let c₂_tail : ℝ := 2 * (M₀ : ℝ) + lM - r₀
  let initSet : Finset ℕ := Finset.range M₀
  let margin₁ : ℝ := initSet.sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    (fun n ↦ (n : ℝ) - horizontalAmplitude (unitrackIter γ₀ n).toCurve.1)
  let margin₂ : ℝ := initSet.sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    (fun n ↦ horizontalAmplitude (unitrackIter γ₀ n).toCurve.1 - 2 * (n : ℝ))
  refine ⟨max 1 (max c₁_tail margin₁), min c₂_tail (-margin₂), by positivity, fun n ↦ ?_⟩
  by_cases hn : n < M₀
  · have hmem : n ∈ initSet := Finset.mem_range.mpr hn
    have hm₁ : (n : ℝ) - horizontalAmplitude (unitrackIter γ₀ n).toCurve.1 ≤ margin₁ :=
      Finset.le_sup' (fun k : ℕ ↦ (k : ℝ) - horizontalAmplitude (unitrackIter γ₀ k).toCurve.1) hmem
    have hm₂ : horizontalAmplitude (unitrackIter γ₀ n).toCurve.1 - 2 * (n : ℝ) ≤ margin₂ :=
      Finset.le_sup'
        (fun k : ℕ ↦ horizontalAmplitude (unitrackIter γ₀ k).toCurve.1 - 2 * (k : ℝ)) hmem
    refine ⟨?_, ?_⟩
    · have : margin₁ ≤ max 1 (max c₁_tail margin₁) :=
        (le_max_right c₁_tail margin₁).trans (le_max_right 1 _)
      linarith
    · have : min c₂_tail (-margin₂) ≤ -margin₂ := min_le_right _ _
      linarith
  · push Not at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hlt := hl_tail k
    have hr_low := one_le_rightMostX_unitrackIter γ₀ (M₀ + k)
    have hr_high := rightMostX_unitrackIter_le_zero γ₀ (M₀ + k)
    rw [horizontalAmplitude_eq_rightMostX_sub_leftMostX]
    push_cast
    refine ⟨?_, ?_⟩
    · have : c₁_tail ≤ max 1 (max c₁_tail margin₁) :=
        (le_max_left c₁_tail margin₁).trans (le_max_right 1 _)
      dsimp [c₁_tail] at this
      linarith [hlt.2]
    · have : min c₂_tail (-margin₂) ≤ c₂_tail := min_le_left _ _
      dsimp [c₂_tail, r₀] at this
      linarith [hlt.1]

/-- **Theorem `hor-ampl` (Theorem H, divergence to `+∞`)**: `H(γ_n) → +∞` as `n → ∞`. -/
theorem horizontalAmplitude_unitrackIter_tendsto_atTop (γ₀ : HorizontalUnitrack)
    (hnt : ¬ γ₀.IsTrivial) :
    Tendsto (fun n : ℕ ↦ horizontalAmplitude (unitrackIter γ₀ n).toCurve.1) atTop atTop := by
  obtain ⟨c₁, _, _, hb⟩ := horizontalAmplitude_unitrackIter_bounds γ₀ hnt
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) - c₁) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-c₁) tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono (fun n ↦ (hb n).1) hlin

/-- **Theorem B (divergence to `+∞`)**: For every non-trivial horizontal unitrack `γ₀`, the
arc length `Len(γ_n)` tends to `+∞` as `n → ∞`. -/
theorem curveLength_unitrackIter_tendsto_atTop (γ₀ : HorizontalUnitrack) (hnt : ¬ γ₀.IsTrivial) :
    Tendsto (fun n : ℕ ↦ (unitrackIter γ₀ n).curveLength) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ horizontalAmplitude_le_curveLength (unitrackIter γ₀ n).toCurve)
    (horizontalAmplitude_unitrackIter_tendsto_atTop γ₀ hnt)

/-- **Theorem B (unboundedness)**: For every non-trivial horizontal unitrack `γ₀`, the sequence
`Len(γ_n)` is unbounded above. -/
theorem curveLength_unitrackIter_unbounded (γ₀ : HorizontalUnitrack) (hnt : ¬ γ₀.IsTrivial) :
    ¬ BddAbove (Set.range fun n : ℕ ↦ (unitrackIter γ₀ n).curveLength) := by
  intro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((curveLength_unitrackIter_tendsto_atTop γ₀ hnt).eventually (eventually_gt_atTop B))
  have hle : (unitrackIter γ₀ n).curveLength ≤ B := hB ⟨n, rfl⟩
  linarith [hn n le_rfl]

/-- Any minimizer `t_m ∈ γ.domain` of `x` on a horizontal unitrack with `leftMostX γ < 0`
has a vertical tangent (`x'(t_m) = 0`). -/
theorem hasVerticalTangent_of_x_eq_leftMostX {γ : HorizontalUnitrack}
    (hl_neg : leftMostX γ.toCurve.1 < 0) {t_m : ℝ} (htm_dom : t_m ∈ γ.domain)
    (htm_eq : γ.x t_m = leftMostX γ.toCurve.1) : HasVerticalTangent γ.toCurve t_m := by
  have hxtm : γ.toCurve.x t_m = leftMostX γ.toCurve.1 := htm_eq
  have htm_ne_a : t_m ≠ γ.a := fun h ↦ by
    have hxa : γ.toCurve.x γ.a = 0 := γ.x_a
    linarith [h ▸ hxtm]
  have htm_ne_b : t_m ≠ γ.b := fun h ↦ by
    have hxb : γ.toCurve.x γ.b = 1 := γ.x_b
    linarith [h ▸ hxtm]
  have htm_ioo : t_m ∈ Ioo γ.a γ.b :=
    ⟨lt_of_le_of_ne htm_dom.1 (Ne.symm htm_ne_a), lt_of_le_of_ne htm_dom.2 htm_ne_b⟩
  have hloc : IsLocalMin γ.toCurve.x t_m := by
    filter_upwards [Icc_mem_nhds htm_ioo.1 htm_ioo.2] with u hu
    change γ.toCurve.x t_m ≤ γ.toCurve.x u
    rw [hxtm]
    exact leftMostX_le_x hu
  have hderiv0 : deriv γ.toCurve.x t_m = 0 := hloc.deriv_eq_zero
  have hdw0 : derivWithin γ.toCurve.x γ.domain t_m = 0 := by
    have hd := (γ.toCurve.differentiableOn_x t_m htm_dom).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds htm_ioo.1 htm_ioo.2)
    rwa [hd.deriv] at hderiv0
  exact ⟨htm_dom, hdw0⟩

/-- **Section 6.2 Proposition**: if `γ₀` is not trivial, there exists `N : ℕ` such that for all
`n ≥ N + 1`, every global minimizer `t_n ∈ (unitrackIter γ₀ n).domain` of `x_n` has a vertical
tangent. -/
theorem exists_index_forall_leftMost_hasVerticalTangent (γ₀ : HorizontalUnitrack)
    (hnt : ¬ γ₀.IsTrivial) :
    ∃ N : ℕ, ∀ n ≥ N + 1, ∀ t_n ∈ (unitrackIter γ₀ n).domain,
      (unitrackIter γ₀ n).x t_n = leftMostX (unitrackIter γ₀ n).toCurve.1 →
        HasVerticalTangent (unitrackIter γ₀ n).toCurve t_n := by
  obtain ⟨N, hN⟩ := exists_index_leftMostX_succ_le_sub_one γ₀ hnt
  exact ⟨N, fun n hn t_n htn_dom htn_eq ↦
    hasVerticalTangent_of_x_eq_leftMostX (hN n hn).1 htn_dom htn_eq⟩

/-- **Sharp global monotonicity when `r_0 = 1`**: if `rightMostX γ₀.toCurve.1 = 1`, then
`r_n = 1` for all `n ∈ ℕ`, `l_n` is non-increasing, and `H(γ_n)` is globally non-decreasing for all
`n ≥ 0`. -/
theorem horizontalAmplitude_unitrackIter_monotone_of_rightMostX_eq_one (γ₀ : HorizontalUnitrack)
    (hr0 : rightMostX γ₀.toCurve.1 = 1) :
    Monotone (fun n ↦ horizontalAmplitude (unitrackIter γ₀ n).toCurve.1) := by
  have hr_eq : ∀ n : ℕ, rightMostX (unitrackIter γ₀ n).toCurve.1 = 1 := fun n ↦
    le_antisymm ((rightMostX_unitrackIter_le_zero γ₀ n).trans_eq hr0)
      (one_le_rightMostX_unitrackIter γ₀ n)
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [horizontalAmplitude_eq_rightMostX_sub_leftMostX,
    horizontalAmplitude_eq_rightMostX_sub_leftMostX, hr_eq n, hr_eq (n + 1), unitrackIter_succ]
  have hl_le0 : leftMostX (unitrackIter γ₀ n).toCurve.1 ≤ 0 := by
    have h := leftMostX_le_x (γ := (unitrackIter γ₀ n).toCurve)
      (unitrackIter γ₀ n).toCurve.a_mem_domain
    have hxa : (unitrackIter γ₀ n).toCurve.x (unitrackIter γ₀ n).toCurve.a = 0 :=
      (unitrackIter γ₀ n).x_a
    linarith
  rcases eq_or_lt_of_le hl_le0 with hl0 | hl_neg
  · have hl_next : leftMostX (unitrackMap (unitrackIter γ₀ n)).toCurve.1 ≤ 0 := by
      have h := leftMostX_le_x (γ := (unitrackMap (unitrackIter γ₀ n)).toCurve)
        (unitrackMap (unitrackIter γ₀ n)).toCurve.a_mem_domain
      have hxa : (unitrackMap (unitrackIter γ₀ n)).toCurve.x
          (unitrackMap (unitrackIter γ₀ n)).toCurve.a = 0 :=
        (unitrackMap (unitrackIter γ₀ n)).x_a
      linarith
    linarith
  · have hl_next := leftMostX_unitrackMap_le_sub_one_of_neg (unitrackIter γ₀ n) hl_neg
    linarith

end Papers.arxiv_2510_10388
