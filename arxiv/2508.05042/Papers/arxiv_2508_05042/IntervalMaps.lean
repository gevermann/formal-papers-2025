module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Estaremi, M. S. Al Ghafri, "Composition
   operators on some semi-Hilbert spaces", arXiv:2508.05042 (v1),
   https://arxiv.org/abs/2508.05042v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2508_05042.Preliminaries

/-!
# Doubling and Tent Transformations on the Unit Interval

This module formalizes the measure-theoretic, Radon–Nikodym, conditional-expectation, and
composition-operator properties of the doubling map and the tent map on the canonical unit interval
`I = [0, 1]` equipped with Lebesgue probability measure `(volume : Measure I)`, in Lean with
standard axioms, supporting the concrete interval transformations studied in Section 3 of
Y. Estaremi and M. S. Al Ghafri, *Composition operators on some semi-Hilbert spaces*
(`arXiv:2508.05042v1`).

## Main declarations

* `Papers.arxiv_2508_05042.doublingMap`, `doublingLeft`, `doublingRight`: the doubling map
  `x ↦ 2 x` on `[0, 1/2]` and `x ↦ 2 x - 1` on `(1/2, 1]`, together with its two inverse branches
  `y ↦ y / 2` and `y ↦ (1 + y) / 2`.
* `Papers.arxiv_2508_05042.measurePreserving_doublingMap`, `hasBoundedCompositionOp_doublingMap`,
  `rnDensity_doublingMap_ae_eq_one`: measure preservation, `L²`-boundedness of precomposition, and
  almost-everywhere unit Radon–Nikodym density `h_φ = 1` for the doubling map.
* `Papers.arxiv_2508_05042.condExpQuotL2_doublingMap_ae_eq`,
  `condExpL2Op_doublingMap_ae_eq`, `weightedJacobian_doublingMap_ae_eq`,
  `condExpL2Op_doublingMap_ne_id`: explicit formulas for `E(f) ∘ φ⁻¹`, `E(f)`, and `J(u, φ)` for
  the doubling map, together with the concrete witness `1_{[0, 1/2]}` proving `E^φ ≠ I`.
* `Papers.arxiv_2508_05042.tentMap`, `tentLeft`, `tentRight`: the tent map `x ↦ 1 - 2 x` on
  `[0, 1/2]` and `x ↦ 2 x - 1` on `(1/2, 1]`, together with its two inverse branches
  `y ↦ (1 - y) / 2` and `y ↦ (1 + y) / 2`.
* `Papers.arxiv_2508_05042.measurePreserving_tentMap`, `hasBoundedCompositionOp_tentMap`,
  `rnDensity_tentMap_ae_eq_one`: measure preservation, `L²`-boundedness of precomposition, and
  almost-everywhere unit Radon–Nikodym density `h_φ = 1` for the tent map.
* `Papers.arxiv_2508_05042.condExpQuotL2_tentMap_ae_eq`, `condExpL2Op_tentMap_ae_eq`,
  `weightedJacobian_tentMap_ae_eq`, `condExpL2Op_tentMap_ne_id`: explicit formulas for
  `E(f) ∘ φ⁻¹`, `E(f)` (`(f(x) + f(1 - x)) / 2` almost everywhere on all of `I`), and `J(u, φ)`
  for the tent map, together with `E^φ ≠ I`.
* `Papers.arxiv_2508_05042.tentMap_condExp_neg_counterexample`: counterexample showing why the
  upper-half expression `(f(-x) + f(x)) / 2` cannot replace `(f(x) + f(1 - x)) / 2`.

## Source correspondence

* Section 3, Example 3.1 (`e.a.tex`, lines 630–656): definition of the doubling transformation on
  `[0, 1]`, Radon–Nikodym derivative `h = 1`, change-of-variables formula on preimages, Doob–Dynkin
  quotient `(E(f) ∘ φ⁻¹)(y) = (f(y / 2) + f((1 + y) / 2)) / 2`, and conditional expectation `E(f)`.
* Section 3, Example 3.2 (`e.a.tex`, lines 681–711): definition of the tent transformation on
  `[0, 1]`, Radon–Nikodym derivative `h = 1`, change-of-variables formula on preimages, Doob–Dynkin
  quotient `(E(f) ∘ φ⁻¹)(y) = (f((1 - y) / 2) + f((1 + y) / 2)) / 2`, and conditional expectation
  `E(f)`.

## Formalization Notes

* In Section 3, Example 3.2 (`e.a.tex`, line 709, `arXiv:2508.05042v1`), substituting
  `φ(x) = 2 x - 1` for `x ∈ (1/2, 1]` into `(E(f) ∘ φ⁻¹)(y) = (f((1 - y) / 2) + f((1 + y) / 2)) / 2`
  yields `(1 - (2 x - 1)) / 2 = 1 - x`, so `E(f)(x) = (f(1 - x) + f(x)) / 2` rather than
  `(f(-x) + f(x)) / 2`. Evaluated on `f = 1_{[0, 1]}`, the conditional expectation is `1` almost
  everywhere on `[0, 1]`, whereas `(1_{[0, 1]}(-x) + 1_{[0, 1]}(x)) / 2 = 1 / 2` for every
  `x ∈ (1/2, 1]` (`tentMap_condExp_neg_counterexample`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ContinuousLinearMap Set Filter
open scoped ENNReal unitInterval

namespace Papers.arxiv_2508_05042

/-! ### Private Two-Branch Measure Infrastructure on `(I, volume)` -/

private def unitHalf : I := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩

private theorem coe_unitHalf : (unitHalf : ℝ) = 1 / 2 := rfl

private theorem hasBoundedCompositionOp_of_measurePreserving {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ : X → X} (hφ : MeasurePreserving φ μ μ) :
    HasBoundedCompositionOp μ φ :=
  (hasBoundedCompositionOp_iff μ φ).mpr
    ⟨hφ.measurable, 1, ENNReal.one_ne_top, by simp [hφ.map_eq]⟩

private theorem rnDensity_ae_eq_one_of_measurePreserving {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {φ : X → X} (hφ : MeasurePreserving φ μ μ) :
    rnDensity μ φ =ᵐ[μ] 1 := by
  have hrn : (μ.map φ).rnDeriv μ =ᵐ[μ] 1 := by
    rw [hφ.map_eq]
    exact Measure.rnDeriv_self μ
  filter_upwards [hrn] with x hx
  change ((μ.map φ).rnDeriv μ x).toReal = 1
  rw [hx, Pi.one_apply, ENNReal.toReal_one]

private theorem hasBoundedCompositionOp_left_of_half_sum {l r : I → I}
    (hl : Measurable l)
    (hvol : (volume : Measure I) =
      (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map l + (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map r) :
    HasBoundedCompositionOp (volume : Measure I) l := by
  rw [hasBoundedCompositionOp_iff]
  refine ⟨hl, 2, ENNReal.ofNat_ne_top, Measure.le_iff.mpr fun s hs ↦ ?_⟩
  have hle : (2 : ℝ≥0∞)⁻¹ * (volume : Measure I).map l s ≤ (volume : Measure I) s := by
    conv_rhs => rw [hvol]
    simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]
    exact le_self_add
  calc (volume : Measure I).map l s
      = 2 * ((2 : ℝ≥0∞)⁻¹ * (volume : Measure I).map l s) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (volume : Measure I) s := mul_le_mul_right hle 2
    _ = ((2 : ℝ≥0∞) • (volume : Measure I)) s := by simp [smul_eq_mul]

private theorem hasBoundedCompositionOp_right_of_half_sum {l r : I → I}
    (hr : Measurable r)
    (hvol : (volume : Measure I) =
      (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map l + (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map r) :
    HasBoundedCompositionOp (volume : Measure I) r := by
  refine hasBoundedCompositionOp_left_of_half_sum (l := r) (r := l) hr ?_
  rw [add_comm]
  exact hvol

private theorem measurePreserving_of_two_branches {φ l r : I → I}
    (hφ : Measurable φ) (hl : Measurable l) (hr : Measurable r)
    (hvol : (volume : Measure I) =
      (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map l + (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map r)
    (hφl : φ ∘ l =ᵐ[volume] id) (hφr : φ ∘ r =ᵐ[volume] id) :
    MeasurePreserving φ (volume : Measure I) volume := by
  refine ⟨hφ, ?_⟩
  have hmap : (volume : Measure I).map φ =
      ((2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map l +
        (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map r).map φ := by
    conv_lhs => rw [hvol]
  rw [hmap, Measure.map_add _ _ hφ, Measure.map_smul, Measure.map_smul,
    Measure.map_map hφ hl, Measure.map_map hφ hr,
    Measure.map_congr hφl, Measure.map_congr hφr, Measure.map_id, ← add_smul]
  · have htwo : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
    rw [htwo, one_smul]
  all_goals exact hφ.aemeasurable

private theorem integrable_comp_branch {b : I → I}
    (hb : HasBoundedCompositionOp (volume : Measure I) b) (f : Lp ℂ 2 (volume : Measure I)) :
    Integrable (fun y ↦ f (b y)) (volume : Measure I) := by
  have hmem : MemLp (fun y ↦ f (b y)) 2 (volume : Measure I) :=
    (Lp.memLp (compOp (volume : Measure I) b hb f)).ae_eq (coeFn_compOp _ b hb f)
  exact hmem.integrable one_le_two

private theorem setIntegral_preimage_of_two_branches {φ l r : I → I}
    (hφ : Measurable φ) (hl : HasBoundedCompositionOp (volume : Measure I) l)
    (hr : HasBoundedCompositionOp (volume : Measure I) r)
    (hvol : (volume : Measure I) =
      (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map l + (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map r)
    (hφl : φ ∘ l =ᵐ[volume] id) (hφr : φ ∘ r =ᵐ[volume] id)
    (f : Lp ℂ 2 (volume : Measure I)) {s : Set I} (hs : MeasurableSet s) :
    ∫ x in φ ⁻¹' s, (f : I → ℂ) x ∂(volume : Measure I) =
      ∫ y in s, (2 : ℂ)⁻¹ * (f (l y) + f (r y)) ∂(volume : Measure I) := by
  let μ : Measure I := volume
  have hvol' : μ = (2 : ℝ≥0∞)⁻¹ • μ.map l + (2 : ℝ≥0∞)⁻¹ • μ.map r := hvol
  let F : I → ℂ := (φ ⁻¹' s).indicator (f : I → ℂ)
  have hf_int : Integrable (f : I → ℂ) μ := (Lp.memLp f).integrable one_le_two
  have hF_int : Integrable F μ := hf_int.indicator (hφ hs)
  have hF_int' : Integrable F ((2 : ℝ≥0∞)⁻¹ • μ.map l + (2 : ℝ≥0∞)⁻¹ • μ.map r) := by
    rwa [← hvol']
  rw [← integral_indicator (hφ hs)]
  change ∫ x, F x ∂μ = _
  conv_lhs => rw [hvol']
  rw [integral_add_measure hF_int'.left_of_add_measure hF_int'.right_of_add_measure,
    integral_smul_measure, integral_smul_measure,
    integral_map hl.measurable.aemeasurable
      (hF_int.aestronglyMeasurable.mono_ac hl.absolutelyContinuous),
    integral_map hr.measurable.aemeasurable
      (hF_int.aestronglyMeasurable.mono_ac hr.absolutelyContinuous)]
  have hFl : (fun y ↦ F (l y)) =ᵐ[μ] s.indicator (fun y ↦ f (l y)) := by
    filter_upwards [hφl] with y hy
    change (φ ⁻¹' s).indicator (f : I → ℂ) (l y) = s.indicator (fun y ↦ f (l y)) y
    have hmem : l y ∈ φ ⁻¹' s ↔ y ∈ s := by
      change φ (l y) ∈ s ↔ y ∈ s
      have hy' : φ (l y) = y := hy
      rw [hy']
    by_cases hys : y ∈ s
    · rw [indicator_of_mem (hmem.mpr hys), indicator_of_mem hys]
    · rw [indicator_of_notMem ( mt hmem.mp hys), indicator_of_notMem hys]
  have hFr : (fun y ↦ F (r y)) =ᵐ[μ] s.indicator (fun y ↦ f (r y)) := by
    filter_upwards [hφr] with y hy
    change (φ ⁻¹' s).indicator (f : I → ℂ) (r y) = s.indicator (fun y ↦ f (r y)) y
    have hmem : r y ∈ φ ⁻¹' s ↔ y ∈ s := by
      change φ (r y) ∈ s ↔ y ∈ s
      have hy' : φ (r y) = y := hy
      rw [hy']
    by_cases hys : y ∈ s
    · rw [indicator_of_mem (hmem.mpr hys), indicator_of_mem hys]
    · rw [indicator_of_notMem (mt hmem.mp hys), indicator_of_notMem hys]
  rw [integral_congr_ae hFl, integral_congr_ae hFr,
    integral_indicator hs, integral_indicator hs]
  have hl_int : IntegrableOn (fun y ↦ f (l y)) s μ := (integrable_comp_branch hl f).integrableOn
  have hr_int : IntegrableOn (fun y ↦ f (r y)) s μ := (integrable_comp_branch hr f).integrableOn
  have htoReal : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [htoReal, ← smul_add, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
    ← integral_add hl_int hr_int, ← integral_const_mul]

private theorem condExpQuotL2_ae_eq_of_two_branches {φ l r : I → I}
    (hφ_mp : MeasurePreserving φ (volume : Measure I) volume)
    (hl : HasBoundedCompositionOp (volume : Measure I) l)
    (hr : HasBoundedCompositionOp (volume : Measure I) r)
    (hvol : (volume : Measure I) =
      (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map l + (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map r)
    (hφl : φ ∘ l =ᵐ[volume] id) (hφr : φ ∘ r =ᵐ[volume] id)
    (f : Lp ℂ 2 (volume : Measure I)) :
    condExpQuotL2 (volume : Measure I) φ hφ_mp.measurable f =ᵐ[volume]
      fun y : I ↦ (2 : ℂ)⁻¹ * (f (l y) + f (r y)) := by
  let μ : Measure I := volume
  have hφ_op : HasBoundedCompositionOp μ φ := hasBoundedCompositionOp_of_measurePreserving hφ_mp
  have hrn1 : rnDensity μ φ =ᵐ[μ] 1 := rnDensity_ae_eq_one_of_measurePreserving hφ_mp
  have hquot_mem : MemLp (condExpQuotL2 μ φ hφ_mp.measurable f) 2 μ := by
    refine (memLp_rnDensity_mul_condExpQuotL2 hφ_op f).ae_eq ?_
    filter_upwards [hrn1] with x hx
    rw [hx, Pi.one_apply, Complex.ofReal_one, one_mul]
  have hquot_int : Integrable (condExpQuotL2 μ φ hφ_mp.measurable f) μ :=
    hquot_mem.integrable one_le_two
  have hrhs_int : Integrable (fun y : I ↦ (2 : ℂ)⁻¹ * (f (l y) + f (r y))) μ :=
    ((integrable_comp_branch hl f).add (integrable_comp_branch hr f)).const_mul (2 : ℂ)⁻¹
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ ↦ hquot_int.integrableOn)
    (fun s _ _ ↦ hrhs_int.integrableOn)
    fun s hs _ ↦ ?_
  have hmap_eq : μ.map φ = μ := hφ_mp.map_eq
  have hμs : μ.map φ s ≠ ∞ := by
    rw [hmap_eq]
    exact measure_ne_top μ s
  have hset := setIntegral_condExpQuotL2_map (μ := μ) hφ_mp.measurable f hs hμs
  rw [hmap_eq] at hset
  rw [hset]
  exact setIntegral_preimage_of_two_branches hφ_mp.measurable hl hr hvol hφl hφr f hs

private theorem weightedJacobian_ae_eq_of_two_branches {φ l r : I → I}
    (hφ_mp : MeasurePreserving φ (volume : Measure I) volume)
    (hl : HasBoundedCompositionOp (volume : Measure I) l)
    (hr : HasBoundedCompositionOp (volume : Measure I) r)
    (hvol : (volume : Measure I) =
      (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map l + (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map r)
    (hφl : φ ∘ l =ᵐ[volume] id) (hφr : φ ∘ r =ᵐ[volume] id)
    {u : I → ℝ} (hu : AEMeasurable u (volume : Measure I)) (hu_nn : 0 ≤ᵐ[volume] u) :
    weightedJacobian (volume : Measure I) φ u =ᵐ[volume]
      fun y : I ↦ (u (l y) + u (r y)) / 2 := by
  let μ : Measure I := volume
  let w : I → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (u y)
  let W : I → ℝ≥0∞ := fun y ↦ (2 : ℝ≥0∞)⁻¹ * w (l y) + (2 : ℝ≥0∞)⁻¹ * w (r y)
  have hw_meas : AEMeasurable w μ := hu.ennreal_ofReal
  have hwl_meas : AEMeasurable (fun y ↦ w (l y)) μ :=
    hw_meas.comp_quasiMeasurePreserving hl.quasiMeasurePreserving
  have hwr_meas : AEMeasurable (fun y ↦ w (r y)) μ :=
    hw_meas.comp_quasiMeasurePreserving hr.quasiMeasurePreserving
  have hW_meas : AEMeasurable W μ :=
    (hwl_meas.const_mul _).add (hwr_meas.const_mul _)
  have hmap_wd : (μ.withDensity w).map φ = μ.withDensity W := by
    have hvol' : μ = (2 : ℝ≥0∞)⁻¹ • μ.map l + (2 : ℝ≥0∞)⁻¹ • μ.map r := hvol
    ext s hs
    rw [Measure.map_apply hφ_mp.measurable hs, withDensity_apply _ (hφ_mp.measurable hs),
      withDensity_apply _ hs, ← lintegral_indicator (hφ_mp.measurable hs)]
    let G : I → ℝ≥0∞ := (φ ⁻¹' s).indicator w
    have hG_meas : AEMeasurable G μ := hw_meas.indicator (hφ_mp.measurable hs)
    change ∫⁻ x, G x ∂μ = _
    conv_lhs => rw [hvol']
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_map' (hG_meas.mono_ac hl.absolutelyContinuous) hl.measurable.aemeasurable,
      lintegral_map' (hG_meas.mono_ac hr.absolutelyContinuous) hr.measurable.aemeasurable]
    have hGl : (fun y ↦ G (l y)) =ᵐ[μ] s.indicator (fun y ↦ w (l y)) := by
      filter_upwards [hφl] with y hy
      change (φ ⁻¹' s).indicator w (l y) = s.indicator (fun y ↦ w (l y)) y
      have hmem : l y ∈ φ ⁻¹' s ↔ y ∈ s := by
        change φ (l y) ∈ s ↔ y ∈ s
        have hy' : φ (l y) = y := hy
        rw [hy']
      by_cases hys : y ∈ s
      · rw [indicator_of_mem (hmem.mpr hys), indicator_of_mem hys]
      · rw [indicator_of_notMem (mt hmem.mp hys), indicator_of_notMem hys]
    have hGr : (fun y ↦ G (r y)) =ᵐ[μ] s.indicator (fun y ↦ w (r y)) := by
      filter_upwards [hφr] with y hy
      change (φ ⁻¹' s).indicator w (r y) = s.indicator (fun y ↦ w (r y)) y
      have hmem : r y ∈ φ ⁻¹' s ↔ y ∈ s := by
        change φ (r y) ∈ s ↔ y ∈ s
        have hy' : φ (r y) = y := hy
        rw [hy']
      by_cases hys : y ∈ s
      · rw [indicator_of_mem (hmem.mpr hys), indicator_of_mem hys]
      · rw [indicator_of_notMem (mt hmem.mp hys), indicator_of_notMem hys]
    rw [lintegral_congr_ae hGl, lintegral_congr_ae hGr,
      lintegral_indicator hs, lintegral_indicator hs, smul_eq_mul, smul_eq_mul,
      ← lintegral_const_mul'' _ hwl_meas.restrict,
      ← lintegral_const_mul'' _ hwr_meas.restrict,
      ← lintegral_add_left' (hwl_meas.restrict.const_mul _)]
  have hrn_wd : ((μ.withDensity w).map φ).rnDeriv (μ.map φ) =ᵐ[μ] W := by
    rw [hmap_wd, hφ_mp.map_eq]
    exact Measure.rnDeriv_withDensity₀ μ hW_meas
  have hrn1 : rnDensity μ φ =ᵐ[μ] 1 := rnDensity_ae_eq_one_of_measurePreserving hφ_mp
  have hul_nn : ∀ᵐ y ∂μ, 0 ≤ u (l y) := hl.quasiMeasurePreserving.ae hu_nn
  have hur_nn : ∀ᵐ y ∂μ, 0 ≤ u (r y) := hr.quasiMeasurePreserving.ae hu_nn
  filter_upwards [hrn1, hrn_wd, hul_nn, hur_nn] with y hy1 hyw hyl hyr
  rw [weightedJacobian_def]
  dsimp only
  rw [hy1, Pi.one_apply, one_mul, hyw]
  change ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (u (l y)) +
    (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (u (r y))).toReal = (u (l y) + u (r y)) / 2
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hyl, ENNReal.toReal_ofReal hyr]
  ring

private theorem condExpL2Op_indicator_half_ne_of_two_branches {φ l r : I → I}
    (hφ_mp : MeasurePreserving φ (volume : Measure I) volume)
    (hl : HasBoundedCompositionOp (volume : Measure I) l)
    (hr : HasBoundedCompositionOp (volume : Measure I) r)
    (hvol : (volume : Measure I) =
      (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map l + (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map r)
    (hφl : φ ∘ l =ᵐ[volume] id) (hφr : φ ∘ r =ᵐ[volume] id)
    (hl_mem : ∀ y : I, l y ∈ Iic unitHalf)
    (hr_notMem : ∀ᵐ y ∂(volume : Measure I), r y ∉ Iic unitHalf) :
    let f : Lp ℂ 2 (volume : Measure I) :=
      indicatorConstLp 2 measurableSet_Iic
        (measure_ne_top (volume : Measure I) (Iic unitHalf)) (1 : ℂ)
    condExpL2Op (volume : Measure I) φ hφ_mp.measurable f ≠ f := by
  intro f heq
  let μ : Measure I := volume
  have hf_coe : (f : I → ℂ) =ᵐ[μ] (Iic unitHalf).indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hfl : (fun y ↦ (f : I → ℂ) (l y)) =ᵐ[μ] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hl.quasiMeasurePreserving.ae_eq_comp hf_coe] with y hy
    change ((f : I → ℂ) ∘ l) y = 1
    rw [hy, Function.comp_apply, indicator_of_mem (hl_mem y)]
  have hfr : (fun y ↦ (f : I → ℂ) (r y)) =ᵐ[μ] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hr.quasiMeasurePreserving.ae_eq_comp hf_coe, hr_notMem] with y hy hnot
    change ((f : I → ℂ) ∘ r) y = 0
    rw [hy, Function.comp_apply, indicator_of_notMem hnot]
  have hquot : condExpQuotL2 μ φ hφ_mp.measurable f =ᵐ[μ] fun _ ↦ (2 : ℂ)⁻¹ := by
    filter_upwards [condExpQuotL2_ae_eq_of_two_branches hφ_mp hl hr hvol hφl hφr f, hfl, hfr]
      with y hq hly hry
    rw [hq, hly, hry, add_zero, mul_one]
  have hcond : (condExpL2Op μ φ hφ_mp.measurable f : I → ℂ) =ᵐ[μ] fun _ ↦ (2 : ℂ)⁻¹ := by
    exact (condExpQuotL2_comp_ae_eq μ φ hφ_mp.measurable f).symm.trans
      (hφ_mp.quasiMeasurePreserving.ae_eq_comp hquot)
  have hae_false : ∀ᵐ x ∂μ, False := by
    have hsame : (fun _ : I ↦ (2 : ℂ)⁻¹) =ᵐ[μ] (Iic unitHalf).indicator (fun _ ↦ (1 : ℂ)) := by
      refine hcond.symm.trans ?_
      rw [heq]
      exact hf_coe
    filter_upwards [hsame] with x hx
    by_cases hxh : x ∈ Iic unitHalf
    · rw [indicator_of_mem hxh] at hx
      norm_num at hx
    · rw [indicator_of_notMem hxh] at hx
      norm_num at hx
  simp [μ, ae_iff] at hae_false

/-! ### Part 1: The Doubling Map on `(I, volume)` -/

/-- The doubling transformation on the unit interval `I = [0, 1]`, given by `2 x` on `[0, 1/2]`
and `2 x - 1` on `(1/2, 1]`. -/
def doublingMap (x : I) : I :=
  if h : (x : ℝ) ≤ 1 / 2 then
    ⟨2 * (x : ℝ), ⟨by linarith [x.2.1], by linarith⟩⟩
  else
    ⟨2 * (x : ℝ) - 1, ⟨by linarith, by linarith [x.2.2]⟩⟩

theorem doublingMap_def (x : I) :
    doublingMap x =
      if h : (x : ℝ) ≤ 1 / 2 then
        ⟨2 * (x : ℝ), ⟨by linarith [x.2.1], by linarith⟩⟩
      else
        ⟨2 * (x : ℝ) - 1, ⟨by linarith, by linarith [x.2.2]⟩⟩ := rfl

/-- Real-coercion formula for `doublingMap`. -/
theorem coe_doublingMap (x : I) :
    (doublingMap x : ℝ) = if (x : ℝ) ≤ 1 / 2 then 2 * (x : ℝ) else 2 * (x : ℝ) - 1 := by
  rw [doublingMap_def]
  split_ifs <;> rfl

/-- Value of `doublingMap` on `[0, 1/2]`. -/
theorem doublingMap_apply_le {x : I} (hx : (x : ℝ) ≤ 1 / 2) :
    doublingMap x = ⟨2 * (x : ℝ), ⟨by linarith [x.2.1], by linarith⟩⟩ := by
  rw [doublingMap_def]
  split_ifs
  rfl

/-- Value of `doublingMap` on `(1/2, 1]`. -/
theorem doublingMap_apply_gt {x : I} (hx : 1 / 2 < (x : ℝ)) :
    doublingMap x = ⟨2 * (x : ℝ) - 1, ⟨by linarith, by linarith [x.2.2]⟩⟩ := by
  have hnot : ¬ (x : ℝ) ≤ 1 / 2 := not_le.mpr hx
  rw [doublingMap_def]
  split_ifs
  rfl

@[grind =]
theorem coe_doublingMap_le {x : I} (hx : (x : ℝ) ≤ 1 / 2) :
    (doublingMap x : ℝ) = 2 * (x : ℝ) := by
  rw [doublingMap_apply_le hx]

@[grind =]
theorem coe_doublingMap_gt {x : I} (hx : 1 / 2 < (x : ℝ)) :
    (doublingMap x : ℝ) = 2 * (x : ℝ) - 1 := by
  rw [doublingMap_apply_gt hx]

/-- `doublingMap` is measurable on `I`. -/
@[fun_prop]
theorem measurable_doublingMap : Measurable doublingMap := by
  have hg : Measurable (fun x : I ↦ (doublingMap x : ℝ)) := by
    simp only [coe_doublingMap]
    exact Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
      (by fun_prop) (by fun_prop)
  exact hg.subtype_mk

/-- Left inverse branch `y ↦ y / 2` of `doublingMap`, mapping `I` onto `[0, 1/2]`. -/
def doublingLeft (y : I) : I :=
  ⟨(y : ℝ) / 2, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩

theorem doublingLeft_def (y : I) :
    doublingLeft y = ⟨(y : ℝ) / 2, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩ := rfl

@[simp, grind =]
theorem coe_doublingLeft (y : I) : (doublingLeft y : ℝ) = (y : ℝ) / 2 := rfl

@[continuity, fun_prop]
theorem continuous_doublingLeft : Continuous doublingLeft :=
  Continuous.subtype_mk (by fun_prop) _

@[fun_prop]
theorem measurable_doublingLeft : Measurable doublingLeft :=
  continuous_doublingLeft.measurable

/-- Right inverse branch `y ↦ (1 + y) / 2` of `doublingMap`, mapping `(0, 1]` onto `(1/2, 1]`. -/
def doublingRight (y : I) : I :=
  ⟨(1 + (y : ℝ)) / 2, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩

theorem doublingRight_def (y : I) :
    doublingRight y = ⟨(1 + (y : ℝ)) / 2, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩ := rfl

@[simp, grind =]
theorem coe_doublingRight (y : I) : (doublingRight y : ℝ) = (1 + (y : ℝ)) / 2 := rfl

@[continuity, fun_prop]
theorem continuous_doublingRight : Continuous doublingRight :=
  Continuous.subtype_mk (by fun_prop) _

@[fun_prop]
theorem measurable_doublingRight : Measurable doublingRight :=
  continuous_doublingRight.measurable

/-- `doublingLeft` is a global right inverse to `doublingMap`. -/
@[simp]
theorem doublingMap_doublingLeft (y : I) : doublingMap (doublingLeft y) = y := by
  have hy : (doublingLeft y : ℝ) ≤ 1 / 2 := by
    rw [coe_doublingLeft]
    linarith [y.2.2]
  ext
  rw [coe_doublingMap_le hy, coe_doublingLeft]
  ring

/-- `doublingRight` is a right inverse to `doublingMap` on `(0, 1]`. -/
theorem doublingMap_doublingRight {y : I} (hy : 0 < (y : ℝ)) :
    doublingMap (doublingRight y) = y := by
  have hy' : 1 / 2 < (doublingRight y : ℝ) := by
    rw [coe_doublingRight]
    linarith
  ext
  rw [coe_doublingMap_gt hy', coe_doublingRight]
  ring

/-- `doublingMap ∘ doublingRight` agrees with the identity almost everywhere on `(I, volume)`. -/
theorem doublingMap_comp_doublingRight_ae :
    doublingMap ∘ doublingRight =ᵐ[volume] id := by
  have h0 : (volume : Measure I) {(0 : I)} = 0 := measure_singleton (0 : I)
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) h0
  rw [mem_singleton_iff]
  by_contra hne
  have hpos : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 (Ne.symm (unitInterval.coe_ne_zero.mpr hne))
  exact hy (doublingMap_doublingRight hpos)

/-- Decomposition of Lebesgue measure on `I` into the average of the pushforwards along
`doublingLeft` and `doublingRight`. -/
theorem volume_eq_half_map_doublingLeft_add_doublingRight :
    (volume : Measure I) =
      (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map doublingLeft +
        (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map doublingRight := by
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_doublingLeft measurableSet_Iic,
    Measure.map_apply measurable_doublingRight measurableSet_Iic,
    _root_.unitInterval.volume_Iic]
  by_cases ha : (a : ℝ) ≤ 1 / 2
  · let b : I := ⟨2 * (a : ℝ), ⟨by linarith [a.2.1], by linarith⟩⟩
    have hleft : doublingLeft ⁻¹' Iic a = Iic b := by
      ext y
      simp only [mem_preimage, mem_Iic, ← Subtype.coe_le_coe, coe_doublingLeft, b]
      constructor <;> intro h <;> linarith
    have hright_sub : doublingRight ⁻¹' Iic a ⊆ {(0 : I)} := by
      intro y hy
      simp only [mem_preimage, mem_Iic, ← Subtype.coe_le_coe, coe_doublingRight] at hy
      rw [mem_singleton_iff]
      ext
      change (y : ℝ) = 0
      linarith [y.2.1]
    have hright : (volume : Measure I) (doublingRight ⁻¹' Iic a) = 0 :=
      measure_mono_null hright_sub (measure_singleton (0 : I))
    rw [hleft, hright, _root_.unitInterval.volume_Iic, mul_zero, add_zero]
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    change (a : ℝ) = 1 / 2 * (2 * (a : ℝ))
    ring
  · push Not at ha
    let c : I := ⟨2 * (a : ℝ) - 1, ⟨by linarith, by linarith [a.2.2]⟩⟩
    have hleft : doublingLeft ⁻¹' Iic a = univ := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true, ← Subtype.coe_le_coe, coe_doublingLeft]
      linarith [y.2.2]
    have hright : doublingRight ⁻¹' Iic a = Iic c := by
      ext y
      simp only [mem_preimage, mem_Iic, ← Subtype.coe_le_coe, coe_doublingRight, c]
      constructor <;> intro h <;> linarith
    rw [hleft, hright, measure_univ, _root_.unitInterval.volume_Iic, mul_one]
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hc_nn : 0 ≤ 2 * (a : ℝ) - 1 := by linarith
    rw [h2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) hc_nn)]
    congr 1
    change (a : ℝ) = 1 / 2 + 1 / 2 * (2 * (a : ℝ) - 1)
    ring

/-- `doublingLeft` induces a bounded composition operator on `L²(I)`. -/
theorem hasBoundedCompositionOp_doublingLeft :
    HasBoundedCompositionOp (volume : Measure I) doublingLeft :=
  hasBoundedCompositionOp_left_of_half_sum measurable_doublingLeft
    volume_eq_half_map_doublingLeft_add_doublingRight

/-- `doublingRight` induces a bounded composition operator on `L²(I)`. -/
theorem hasBoundedCompositionOp_doublingRight :
    HasBoundedCompositionOp (volume : Measure I) doublingRight :=
  hasBoundedCompositionOp_right_of_half_sum measurable_doublingRight
    volume_eq_half_map_doublingLeft_add_doublingRight

/-- `doublingLeft` is quasi-measure-preserving on `(I, volume)`. -/
theorem quasiMeasurePreserving_doublingLeft :
    QuasiMeasurePreserving doublingLeft (volume : Measure I) volume :=
  hasBoundedCompositionOp_doublingLeft.quasiMeasurePreserving

/-- `doublingRight` is quasi-measure-preserving on `(I, volume)`. -/
theorem quasiMeasurePreserving_doublingRight :
    QuasiMeasurePreserving doublingRight (volume : Measure I) volume :=
  hasBoundedCompositionOp_doublingRight.quasiMeasurePreserving

/-- The doubling map preserves Lebesgue measure on `I = [0, 1]`. -/
theorem measurePreserving_doublingMap :
    MeasurePreserving doublingMap (volume : Measure I) volume :=
  measurePreserving_of_two_branches measurable_doublingMap
    measurable_doublingLeft measurable_doublingRight
    volume_eq_half_map_doublingLeft_add_doublingRight
    (Filter.Eventually.of_forall doublingMap_doublingLeft)
    doublingMap_comp_doublingRight_ae

/-- The doubling map induces a bounded composition operator on `L²(I)`. -/
theorem hasBoundedCompositionOp_doublingMap :
    HasBoundedCompositionOp (volume : Measure I) doublingMap :=
  hasBoundedCompositionOp_of_measurePreserving measurePreserving_doublingMap

/-- The Radon–Nikodym density `h_φ` of `doublingMap` equals `1` almost everywhere on `I`. -/
theorem rnDensity_doublingMap_ae_eq_one :
    rnDensity (volume : Measure I) doublingMap =ᵐ[volume] 1 :=
  rnDensity_ae_eq_one_of_measurePreserving measurePreserving_doublingMap

/-- Change-of-variables formula for integrals over preimages under `doublingMap`. -/
theorem setIntegral_preimage_doublingMap (f : Lp ℂ 2 (volume : Measure I))
    {s : Set I} (hs : MeasurableSet s) :
    ∫ x in doublingMap ⁻¹' s, (f : I → ℂ) x ∂(volume : Measure I) =
      ∫ y in s, (2 : ℂ)⁻¹ * (f (doublingLeft y) + f (doublingRight y)) ∂(volume : Measure I) :=
  setIntegral_preimage_of_two_branches measurable_doublingMap
    hasBoundedCompositionOp_doublingLeft hasBoundedCompositionOp_doublingRight
    volume_eq_half_map_doublingLeft_add_doublingRight
    (Filter.Eventually.of_forall doublingMap_doublingLeft)
    doublingMap_comp_doublingRight_ae f hs

/-- Formula for the Doob–Dynkin conditional-expectation quotient `E(f) ∘ φ⁻¹` of `doublingMap`:
almost everywhere on `I`, `(E(f) ∘ φ⁻¹)(y) = (f(y / 2) + f((1 + y) / 2)) / 2`. -/
theorem condExpQuotL2_doublingMap_ae_eq (f : Lp ℂ 2 (volume : Measure I)) :
    condExpQuotL2 (volume : Measure I) doublingMap measurable_doublingMap f =ᵐ[volume]
      fun y : I ↦ (2 : ℂ)⁻¹ * (f (doublingLeft y) + f (doublingRight y)) :=
  condExpQuotL2_ae_eq_of_two_branches measurePreserving_doublingMap
    hasBoundedCompositionOp_doublingLeft hasBoundedCompositionOp_doublingRight
    volume_eq_half_map_doublingLeft_add_doublingRight
    (Filter.Eventually.of_forall doublingMap_doublingLeft)
    doublingMap_comp_doublingRight_ae f

/-- Formula for the conditional expectation `E^φ(f)` associated with `doublingMap`: almost
everywhere on `I`, `E^φ(f)(x) = (f(x) + f(x + 1/2)) / 2` for `x ≤ 1/2` and
`E^φ(f)(x) = (f(x - 1/2) + f(x)) / 2` for `x > 1/2`. -/
theorem condExpL2Op_doublingMap_ae_eq (f : Lp ℂ 2 (volume : Measure I)) :
    condExpL2Op (volume : Measure I) doublingMap measurable_doublingMap f =ᵐ[volume]
      fun x : I ↦
        if h : (x : ℝ) ≤ 1 / 2 then
          (2 : ℂ)⁻¹ * (f x + f ⟨(x : ℝ) + 1 / 2, ⟨by linarith [x.2.1], by linarith⟩⟩)
        else
          (2 : ℂ)⁻¹ * (f ⟨(x : ℝ) - 1 / 2, ⟨by linarith, by linarith [x.2.2]⟩⟩ + f x) := by
  have hcomp := measurePreserving_doublingMap.quasiMeasurePreserving.ae_eq_comp
    (condExpQuotL2_doublingMap_ae_eq f)
  filter_upwards [(condExpQuotL2_comp_ae_eq (volume : Measure I) doublingMap
    measurable_doublingMap f).symm, hcomp] with x h1 h2
  rw [h1, h2]
  change (2 : ℂ)⁻¹ * (f (doublingLeft (doublingMap x)) + f (doublingRight (doublingMap x))) = _
  split_ifs with hx
  · have hl : doublingLeft (doublingMap x) = x := by
      ext
      rw [coe_doublingLeft, coe_doublingMap_le hx]
      ring
    have hr : doublingRight (doublingMap x) =
        ⟨(x : ℝ) + 1 / 2, ⟨by linarith [x.2.1], by linarith⟩⟩ := by
      ext
      rw [coe_doublingRight, coe_doublingMap_le hx]
      ring
    rw [hl, hr]
  · have hx' : 1 / 2 < (x : ℝ) := not_le.mp hx
    have hl : doublingLeft (doublingMap x) =
        ⟨(x : ℝ) - 1 / 2, ⟨by linarith, by linarith [x.2.2]⟩⟩ := by
      ext
      rw [coe_doublingLeft, coe_doublingMap_gt hx']
      ring
    have hr : doublingRight (doublingMap x) = x := by
      ext
      rw [coe_doublingRight, coe_doublingMap_gt hx']
      ring
    rw [hl, hr]

/-- Weighted Radon–Nikodym Jacobian formula for `doublingMap` and any nonnegative a.e.-measurable
weight `u : I → ℝ`: `J(u, φ)(y) = (u(y / 2) + u((1 + y) / 2)) / 2` almost everywhere. -/
theorem weightedJacobian_doublingMap_ae_eq {u : I → ℝ}
    (hu : AEMeasurable u (volume : Measure I)) (hu_nn : 0 ≤ᵐ[volume] u) :
    weightedJacobian (volume : Measure I) doublingMap u =ᵐ[volume]
      fun y : I ↦ (u (doublingLeft y) + u (doublingRight y)) / 2 :=
  weightedJacobian_ae_eq_of_two_branches measurePreserving_doublingMap
    hasBoundedCompositionOp_doublingLeft hasBoundedCompositionOp_doublingRight
    volume_eq_half_map_doublingLeft_add_doublingRight
    (Filter.Eventually.of_forall doublingMap_doublingLeft)
    doublingMap_comp_doublingRight_ae hu hu_nn

/-- Pointwise adjoint formula for `C_{doublingMap}` on `L²(I)`. -/
theorem coeFn_adjoint_compOp_doublingMap (f : Lp ℂ 2 (volume : Measure I)) :
    (compOp (volume : Measure I) doublingMap hasBoundedCompositionOp_doublingMap).adjoint f
      =ᵐ[volume] fun y : I ↦ (2 : ℂ)⁻¹ * (f (doublingLeft y) + f (doublingRight y)) := by
  filter_upwards [coeFn_adjoint_compOp hasBoundedCompositionOp_doublingMap f,
    rnDensity_doublingMap_ae_eq_one, condExpQuotL2_doublingMap_ae_eq f] with y hadj hrn hq
  rw [hadj, hrn, Pi.one_apply, Complex.ofReal_one, one_mul, hq]

/-- The composition operator of `doublingMap` satisfies `C_φ^* ∘L C_φ = I` on `L²(I)`. -/
@[simp]
theorem adjoint_compOp_comp_compOp_doublingMap :
    (compOp (volume : Measure I) doublingMap hasBoundedCompositionOp_doublingMap).adjoint ∘L
      compOp (volume : Measure I) doublingMap hasBoundedCompositionOp_doublingMap =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure I)) := by
  rw [adjoint_compOp_comp_compOp]
  ext f
  filter_upwards [coeFn_realMulOp (volume : Measure I) _ _ f, rnDensity_doublingMap_ae_eq_one]
    with x hm hrn
  rw [hm, hrn, Pi.one_apply, Complex.ofReal_one, one_mul, id_apply]

/-- The composition operator of `doublingMap` satisfies `C_φ ∘L C_φ^* = E^φ` on `L²(I)`. -/
theorem compOp_comp_adjoint_compOp_doublingMap :
    compOp (volume : Measure I) doublingMap hasBoundedCompositionOp_doublingMap ∘L
      (compOp (volume : Measure I) doublingMap hasBoundedCompositionOp_doublingMap).adjoint =
      condExpL2Op (volume : Measure I) doublingMap measurable_doublingMap := by
  rw [compOp_comp_adjoint_compOp hasBoundedCompositionOp_doublingMap]
  ext f
  have hrn_comp : rnDensity (volume : Measure I) doublingMap ∘ doublingMap =ᵐ[volume] 1 :=
    measurePreserving_doublingMap.quasiMeasurePreserving.ae_eq_comp rnDensity_doublingMap_ae_eq_one
  filter_upwards [coeFn_realMulOp (volume : Measure I) _ _
    (condExpL2Op (volume : Measure I) doublingMap measurable_doublingMap f), hrn_comp]
    with x hm hrn
  rw [comp_apply, hm, hrn, Pi.one_apply, Complex.ofReal_one, one_mul]

/-- The indicator function of `[0, 1/2]` in `L²(I)` is not fixed by `condExpL2Op` of
`doublingMap`. -/
theorem condExpL2Op_doublingMap_indicator_half_ne :
    let f : Lp ℂ 2 (volume : Measure I) :=
      indicatorConstLp 2 measurableSet_Iic
        (measure_ne_top (volume : Measure I) (Iic (⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ : I)))
        (1 : ℂ)
    condExpL2Op (volume : Measure I) doublingMap measurable_doublingMap f ≠ f := by
  refine condExpL2Op_indicator_half_ne_of_two_branches measurePreserving_doublingMap
    hasBoundedCompositionOp_doublingLeft hasBoundedCompositionOp_doublingRight
    volume_eq_half_map_doublingLeft_add_doublingRight
    (Filter.Eventually.of_forall doublingMap_doublingLeft)
    doublingMap_comp_doublingRight_ae (fun y ↦ ?_) ?_
  · rw [mem_Iic, ← Subtype.coe_le_coe, coe_doublingLeft, coe_unitHalf]
    linarith [y.2.2]
  · have h0 : (volume : Measure I) {(0 : I)} = 0 := measure_singleton (0 : I)
    rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) h0
    have hy' : doublingRight y ∈ Iic unitHalf := not_not.mp hy
    rw [mem_Iic, ← Subtype.coe_le_coe, coe_doublingRight, coe_unitHalf] at hy'
    rw [mem_singleton_iff]
    ext
    change (y : ℝ) = 0
    linarith [y.2.1]

/-- The conditional expectation operator `E^φ` of `doublingMap` is not the identity on `L²(I)`. -/
theorem condExpL2Op_doublingMap_ne_id :
    condExpL2Op (volume : Measure I) doublingMap measurable_doublingMap ≠
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure I)) := by
  intro heq
  apply condExpL2Op_doublingMap_indicator_half_ne
  rw [heq, id_apply]

/-! ### Part 2: The Tent Map on `(I, volume)` -/

/-- The tent transformation on the unit interval `I = [0, 1]`, given by `1 - 2 x` on `[0, 1/2]`
and `2 x - 1` on `(1/2, 1]`. -/
def tentMap (x : I) : I :=
  if h : (x : ℝ) ≤ 1 / 2 then
    ⟨1 - 2 * (x : ℝ), ⟨by linarith, by linarith [x.2.1]⟩⟩
  else
    ⟨2 * (x : ℝ) - 1, ⟨by linarith, by linarith [x.2.2]⟩⟩

theorem tentMap_def (x : I) :
    tentMap x =
      if h : (x : ℝ) ≤ 1 / 2 then
        ⟨1 - 2 * (x : ℝ), ⟨by linarith, by linarith [x.2.1]⟩⟩
      else
        ⟨2 * (x : ℝ) - 1, ⟨by linarith, by linarith [x.2.2]⟩⟩ := rfl

/-- Real-coercion formula for `tentMap`. -/
theorem coe_tentMap (x : I) :
    (tentMap x : ℝ) = if (x : ℝ) ≤ 1 / 2 then 1 - 2 * (x : ℝ) else 2 * (x : ℝ) - 1 := by
  rw [tentMap_def]
  split_ifs <;> rfl

/-- Absolute-value representation `(tentMap x : ℝ) = |2 * x - 1|`. -/
theorem coe_tentMap_eq_abs (x : I) : (tentMap x : ℝ) = |2 * (x : ℝ) - 1| := by
  rw [coe_tentMap]
  split_ifs with hx
  · rw [abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_pos (by linarith)]

/-- Value of `tentMap` on `[0, 1/2]`. -/
theorem tentMap_apply_le {x : I} (hx : (x : ℝ) ≤ 1 / 2) :
    tentMap x = ⟨1 - 2 * (x : ℝ), ⟨by linarith, by linarith [x.2.1]⟩⟩ := by
  rw [tentMap_def]
  split_ifs
  rfl

/-- Value of `tentMap` on `(1/2, 1]`. -/
theorem tentMap_apply_gt {x : I} (hx : 1 / 2 < (x : ℝ)) :
    tentMap x = ⟨2 * (x : ℝ) - 1, ⟨by linarith, by linarith [x.2.2]⟩⟩ := by
  have hnot : ¬ (x : ℝ) ≤ 1 / 2 := not_le.mpr hx
  rw [tentMap_def]
  split_ifs
  rfl

@[grind =]
theorem coe_tentMap_le {x : I} (hx : (x : ℝ) ≤ 1 / 2) :
    (tentMap x : ℝ) = 1 - 2 * (x : ℝ) := by
  rw [tentMap_apply_le hx]

@[grind =]
theorem coe_tentMap_gt {x : I} (hx : 1 / 2 < (x : ℝ)) :
    (tentMap x : ℝ) = 2 * (x : ℝ) - 1 := by
  rw [tentMap_apply_gt hx]

/-- Symmetry invariance `tentMap (1 - x) = tentMap x` across `1 / 2`. -/
@[simp]
theorem tentMap_symm (x : I) : tentMap (unitInterval.symm x) = tentMap x := by
  ext
  rw [coe_tentMap_eq_abs, coe_tentMap_eq_abs, unitInterval.coe_symm_eq, ← abs_neg]
  congr 1
  ring

/-- `tentMap` is continuous on `I`. -/
@[continuity, fun_prop]
theorem continuous_tentMap : Continuous tentMap := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  have heq : ((↑) : I → ℝ) ∘ tentMap = fun x : I ↦ |2 * (x : ℝ) - 1| :=
    funext coe_tentMap_eq_abs
  rw [heq]
  fun_prop

/-- `tentMap` is measurable on `I`. -/
@[fun_prop]
theorem measurable_tentMap : Measurable tentMap :=
  continuous_tentMap.measurable

/-- Left inverse branch `y ↦ (1 - y) / 2` of `tentMap`, mapping `I` onto `[0, 1/2]`. -/
def tentLeft (y : I) : I :=
  ⟨(1 - (y : ℝ)) / 2, ⟨by linarith [y.2.2], by linarith [y.2.1]⟩⟩

theorem tentLeft_def (y : I) :
    tentLeft y = ⟨(1 - (y : ℝ)) / 2, ⟨by linarith [y.2.2], by linarith [y.2.1]⟩⟩ := rfl

@[simp, grind =]
theorem coe_tentLeft (y : I) : (tentLeft y : ℝ) = (1 - (y : ℝ)) / 2 := rfl

/-- `tentLeft` factors as `doublingLeft ∘ unitInterval.symm`. -/
theorem tentLeft_eq_doublingLeft_symm (y : I) :
    tentLeft y = doublingLeft (unitInterval.symm y) := by
  ext
  simp

@[continuity, fun_prop]
theorem continuous_tentLeft : Continuous tentLeft :=
  Continuous.subtype_mk (by fun_prop) _

@[fun_prop]
theorem measurable_tentLeft : Measurable tentLeft :=
  continuous_tentLeft.measurable

/-- Right inverse branch `y ↦ (1 + y) / 2` of `tentMap`, mapping `(0, 1]` onto `(1/2, 1]`. -/
def tentRight (y : I) : I :=
  ⟨(1 + (y : ℝ)) / 2, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩

theorem tentRight_def (y : I) :
    tentRight y = ⟨(1 + (y : ℝ)) / 2, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩ := rfl

@[simp, grind =]
theorem coe_tentRight (y : I) : (tentRight y : ℝ) = (1 + (y : ℝ)) / 2 := rfl

/-- `tentRight` coincides with `doublingRight`. -/
theorem tentRight_eq_doublingRight : tentRight = doublingRight := rfl

@[continuity, fun_prop]
theorem continuous_tentRight : Continuous tentRight :=
  continuous_doublingRight

@[fun_prop]
theorem measurable_tentRight : Measurable tentRight :=
  measurable_doublingRight

/-- `tentLeft` is a global right inverse to `tentMap`. -/
@[simp]
theorem tentMap_tentLeft (y : I) : tentMap (tentLeft y) = y := by
  have hy : (tentLeft y : ℝ) ≤ 1 / 2 := by
    rw [coe_tentLeft]
    linarith [y.2.1]
  ext
  rw [coe_tentMap_le hy, coe_tentLeft]
  ring

/-- `tentRight` is a right inverse to `tentMap` on `(0, 1]`. -/
theorem tentMap_tentRight {y : I} (hy : 0 < (y : ℝ)) :
    tentMap (tentRight y) = y := by
  have hy' : 1 / 2 < (tentRight y : ℝ) := by
    rw [coe_tentRight]
    linarith
  ext
  rw [coe_tentMap_gt hy', coe_tentRight]
  ring

/-- `tentMap ∘ tentRight` agrees with the identity almost everywhere on `(I, volume)`. -/
theorem tentMap_comp_tentRight_ae :
    tentMap ∘ tentRight =ᵐ[volume] id := by
  have h0 : (volume : Measure I) {(0 : I)} = 0 := measure_singleton (0 : I)
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) h0
  rw [mem_singleton_iff]
  by_contra hne
  have hpos : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 (Ne.symm (unitInterval.coe_ne_zero.mpr hne))
  exact hy (tentMap_tentRight hpos)

/-- Decomposition of Lebesgue measure on `I` into the average of the pushforwards along
`tentLeft` and `tentRight`. -/
theorem volume_eq_half_map_tentLeft_add_tentRight :
    (volume : Measure I) =
      (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map tentLeft +
        (2 : ℝ≥0∞)⁻¹ • (volume : Measure I).map tentRight := by
  have hleft_eq : tentLeft = doublingLeft ∘ unitInterval.symm :=
    funext tentLeft_eq_doublingLeft_symm
  rw [hleft_eq, ← Measure.map_map measurable_doublingLeft _root_.unitInterval.measurable_symm,
    _root_.unitInterval.measurePreserving_symm.map_eq, tentRight_eq_doublingRight]
  exact volume_eq_half_map_doublingLeft_add_doublingRight

/-- `tentLeft` induces a bounded composition operator on `L²(I)`. -/
theorem hasBoundedCompositionOp_tentLeft :
    HasBoundedCompositionOp (volume : Measure I) tentLeft :=
  hasBoundedCompositionOp_left_of_half_sum measurable_tentLeft
    volume_eq_half_map_tentLeft_add_tentRight

/-- `tentRight` induces a bounded composition operator on `L²(I)`. -/
theorem hasBoundedCompositionOp_tentRight :
    HasBoundedCompositionOp (volume : Measure I) tentRight :=
  hasBoundedCompositionOp_right_of_half_sum measurable_tentRight
    volume_eq_half_map_tentLeft_add_tentRight

/-- `tentLeft` is quasi-measure-preserving on `(I, volume)`. -/
theorem quasiMeasurePreserving_tentLeft :
    QuasiMeasurePreserving tentLeft (volume : Measure I) volume :=
  hasBoundedCompositionOp_tentLeft.quasiMeasurePreserving

/-- `tentRight` is quasi-measure-preserving on `(I, volume)`. -/
theorem quasiMeasurePreserving_tentRight :
    QuasiMeasurePreserving tentRight (volume : Measure I) volume :=
  hasBoundedCompositionOp_tentRight.quasiMeasurePreserving

/-- The tent map preserves Lebesgue measure on `I = [0, 1]`. -/
theorem measurePreserving_tentMap :
    MeasurePreserving tentMap (volume : Measure I) volume :=
  measurePreserving_of_two_branches measurable_tentMap
    measurable_tentLeft measurable_tentRight
    volume_eq_half_map_tentLeft_add_tentRight
    (Filter.Eventually.of_forall tentMap_tentLeft)
    tentMap_comp_tentRight_ae

/-- The tent map induces a bounded composition operator on `L²(I)`. -/
theorem hasBoundedCompositionOp_tentMap :
    HasBoundedCompositionOp (volume : Measure I) tentMap :=
  hasBoundedCompositionOp_of_measurePreserving measurePreserving_tentMap

/-- The Radon–Nikodym density `h_φ` of `tentMap` equals `1` almost everywhere on `I`. -/
theorem rnDensity_tentMap_ae_eq_one :
    rnDensity (volume : Measure I) tentMap =ᵐ[volume] 1 :=
  rnDensity_ae_eq_one_of_measurePreserving measurePreserving_tentMap

/-- Change-of-variables formula for integrals over preimages under `tentMap`. -/
theorem setIntegral_preimage_tentMap (f : Lp ℂ 2 (volume : Measure I))
    {s : Set I} (hs : MeasurableSet s) :
    ∫ x in tentMap ⁻¹' s, (f : I → ℂ) x ∂(volume : Measure I) =
      ∫ y in s, (2 : ℂ)⁻¹ * (f (tentLeft y) + f (tentRight y)) ∂(volume : Measure I) :=
  setIntegral_preimage_of_two_branches measurable_tentMap
    hasBoundedCompositionOp_tentLeft hasBoundedCompositionOp_tentRight
    volume_eq_half_map_tentLeft_add_tentRight
    (Filter.Eventually.of_forall tentMap_tentLeft)
    tentMap_comp_tentRight_ae f hs

/-- Formula for the Doob–Dynkin conditional-expectation quotient `E(f) ∘ φ⁻¹` of `tentMap`:
almost everywhere on `I`, `(E(f) ∘ φ⁻¹)(y) = (f((1 - y) / 2) + f((1 + y) / 2)) / 2`. -/
theorem condExpQuotL2_tentMap_ae_eq (f : Lp ℂ 2 (volume : Measure I)) :
    condExpQuotL2 (volume : Measure I) tentMap measurable_tentMap f =ᵐ[volume]
      fun y : I ↦ (2 : ℂ)⁻¹ * (f (tentLeft y) + f (tentRight y)) :=
  condExpQuotL2_ae_eq_of_two_branches measurePreserving_tentMap
    hasBoundedCompositionOp_tentLeft hasBoundedCompositionOp_tentRight
    volume_eq_half_map_tentLeft_add_tentRight
    (Filter.Eventually.of_forall tentMap_tentLeft)
    tentMap_comp_tentRight_ae f

/-- Formula for the conditional expectation `E^φ(f)` associated with `tentMap`: almost everywhere
on all of `I = [0, 1]`, `E^φ(f)(x) = (f(x) + f(1 - x)) / 2`. -/
theorem condExpL2Op_tentMap_ae_eq (f : Lp ℂ 2 (volume : Measure I)) :
    condExpL2Op (volume : Measure I) tentMap measurable_tentMap f =ᵐ[volume]
      fun x : I ↦
        (2 : ℂ)⁻¹ *
          (f x +
            f ⟨1 - (x : ℝ), ⟨unitInterval.one_sub_nonneg x, unitInterval.one_sub_le_one x⟩⟩) := by
  have hcomp := measurePreserving_tentMap.quasiMeasurePreserving.ae_eq_comp
    (condExpQuotL2_tentMap_ae_eq f)
  filter_upwards [(condExpQuotL2_comp_ae_eq (volume : Measure I) tentMap
    measurable_tentMap f).symm, hcomp] with x h1 h2
  rw [h1, h2]
  change (2 : ℂ)⁻¹ * (f (tentLeft (tentMap x)) + f (tentRight (tentMap x))) = _
  by_cases hx : (x : ℝ) ≤ 1 / 2
  · have hl : tentLeft (tentMap x) = x := by
      ext
      rw [coe_tentLeft, coe_tentMap_le hx]
      ring
    have hr : tentRight (tentMap x) =
        ⟨1 - (x : ℝ), ⟨unitInterval.one_sub_nonneg x, unitInterval.one_sub_le_one x⟩⟩ := by
      ext
      rw [coe_tentRight, coe_tentMap_le hx]
      ring
    rw [hl, hr]
  · have hx' : 1 / 2 < (x : ℝ) := not_le.mp hx
    have hl : tentLeft (tentMap x) =
        ⟨1 - (x : ℝ), ⟨unitInterval.one_sub_nonneg x, unitInterval.one_sub_le_one x⟩⟩ := by
      ext
      rw [coe_tentLeft, coe_tentMap_gt hx']
      ring
    have hr : tentRight (tentMap x) = x := by
      ext
      rw [coe_tentRight, coe_tentMap_gt hx']
      ring
    rw [hl, hr, add_comm]

/-- Equivalent formulation of `condExpL2Op_tentMap_ae_eq` using `unitInterval.symm`. -/
theorem condExpL2Op_tentMap_ae_eq_symm (f : Lp ℂ 2 (volume : Measure I)) :
    condExpL2Op (volume : Measure I) tentMap measurable_tentMap f =ᵐ[volume]
      fun x : I ↦ (2 : ℂ)⁻¹ * (f x + f (unitInterval.symm x)) :=
  condExpL2Op_tentMap_ae_eq f

/-- Weighted Radon–Nikodym Jacobian formula for `tentMap` and any nonnegative a.e.-measurable
weight `u : I → ℝ`: `J(u, φ)(y) = (u((1 - y) / 2) + u((1 + y) / 2)) / 2` almost everywhere. -/
theorem weightedJacobian_tentMap_ae_eq {u : I → ℝ}
    (hu : AEMeasurable u (volume : Measure I)) (hu_nn : 0 ≤ᵐ[volume] u) :
    weightedJacobian (volume : Measure I) tentMap u =ᵐ[volume]
      fun y : I ↦ (u (tentLeft y) + u (tentRight y)) / 2 :=
  weightedJacobian_ae_eq_of_two_branches measurePreserving_tentMap
    hasBoundedCompositionOp_tentLeft hasBoundedCompositionOp_tentRight
    volume_eq_half_map_tentLeft_add_tentRight
    (Filter.Eventually.of_forall tentMap_tentLeft)
    tentMap_comp_tentRight_ae hu hu_nn

/-- Pointwise adjoint formula for `C_{tentMap}` on `L²(I)`. -/
theorem coeFn_adjoint_compOp_tentMap (f : Lp ℂ 2 (volume : Measure I)) :
    (compOp (volume : Measure I) tentMap hasBoundedCompositionOp_tentMap).adjoint f
      =ᵐ[volume] fun y : I ↦ (2 : ℂ)⁻¹ * (f (tentLeft y) + f (tentRight y)) := by
  filter_upwards [coeFn_adjoint_compOp hasBoundedCompositionOp_tentMap f,
    rnDensity_tentMap_ae_eq_one, condExpQuotL2_tentMap_ae_eq f] with y hadj hrn hq
  rw [hadj, hrn, Pi.one_apply, Complex.ofReal_one, one_mul, hq]

/-- The composition operator of `tentMap` satisfies `C_φ^* ∘L C_φ = I` on `L²(I)`. -/
@[simp]
theorem adjoint_compOp_comp_compOp_tentMap :
    (compOp (volume : Measure I) tentMap hasBoundedCompositionOp_tentMap).adjoint ∘L
      compOp (volume : Measure I) tentMap hasBoundedCompositionOp_tentMap =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure I)) := by
  rw [adjoint_compOp_comp_compOp]
  ext f
  filter_upwards [coeFn_realMulOp (volume : Measure I) _ _ f, rnDensity_tentMap_ae_eq_one]
    with x hm hrn
  rw [hm, hrn, Pi.one_apply, Complex.ofReal_one, one_mul, id_apply]

/-- The composition operator of `tentMap` satisfies `C_φ ∘L C_φ^* = E^φ` on `L²(I)`. -/
theorem compOp_comp_adjoint_compOp_tentMap :
    compOp (volume : Measure I) tentMap hasBoundedCompositionOp_tentMap ∘L
      (compOp (volume : Measure I) tentMap hasBoundedCompositionOp_tentMap).adjoint =
      condExpL2Op (volume : Measure I) tentMap measurable_tentMap := by
  rw [compOp_comp_adjoint_compOp hasBoundedCompositionOp_tentMap]
  ext f
  have hrn_comp : rnDensity (volume : Measure I) tentMap ∘ tentMap =ᵐ[volume] 1 :=
    measurePreserving_tentMap.quasiMeasurePreserving.ae_eq_comp rnDensity_tentMap_ae_eq_one
  filter_upwards [coeFn_realMulOp (volume : Measure I) _ _
    (condExpL2Op (volume : Measure I) tentMap measurable_tentMap f), hrn_comp]
    with x hm hrn
  rw [comp_apply, hm, hrn, Pi.one_apply, Complex.ofReal_one, one_mul]

/-- The indicator function of `[0, 1/2]` in `L²(I)` is not fixed by `condExpL2Op` of `tentMap`. -/
theorem condExpL2Op_tentMap_indicator_half_ne :
    let f : Lp ℂ 2 (volume : Measure I) :=
      indicatorConstLp 2 measurableSet_Iic
        (measure_ne_top (volume : Measure I) (Iic (⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ : I)))
        (1 : ℂ)
    condExpL2Op (volume : Measure I) tentMap measurable_tentMap f ≠ f := by
  refine condExpL2Op_indicator_half_ne_of_two_branches measurePreserving_tentMap
    hasBoundedCompositionOp_tentLeft hasBoundedCompositionOp_tentRight
    volume_eq_half_map_tentLeft_add_tentRight
    (Filter.Eventually.of_forall tentMap_tentLeft)
    tentMap_comp_tentRight_ae (fun y ↦ ?_) ?_
  · rw [mem_Iic, ← Subtype.coe_le_coe, coe_tentLeft, coe_unitHalf]
    linarith [y.2.1]
  · have h0 : (volume : Measure I) {(0 : I)} = 0 := measure_singleton (0 : I)
    rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) h0
    have hy' : tentRight y ∈ Iic unitHalf := not_not.mp hy
    rw [mem_Iic, ← Subtype.coe_le_coe, coe_tentRight, coe_unitHalf] at hy'
    rw [mem_singleton_iff]
    ext
    change (y : ℝ) = 0
    linarith [y.2.1]

/-- The conditional expectation operator `E^φ` of `tentMap` is not the identity on `L²(I)`. -/
theorem condExpL2Op_tentMap_ne_id :
    condExpL2Op (volume : Measure I) tentMap measurable_tentMap ≠
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure I)) := by
  intro heq
  apply condExpL2Op_tentMap_indicator_half_ne
  rw [heq, id_apply]

/-- The constant-one indicator `1_I` in `L²(I)` is fixed by `condExpL2Op` of `tentMap`. -/
theorem condExpL2Op_tentMap_indicator_univ :
    condExpL2Op (volume : Measure I) tentMap measurable_tentMap
      (indicatorConstLp 2 MeasurableSet.univ
        (measure_ne_top (volume : Measure I) univ) (1 : ℂ)) =
    indicatorConstLp 2 MeasurableSet.univ
      (measure_ne_top (volume : Measure I) univ) (1 : ℂ) := by
  let f : Lp ℂ 2 (volume : Measure I) :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (volume : Measure I) univ) (1 : ℂ)
  have hf_ind : (f : I → ℂ) =ᵐ[volume] univ.indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hf : (f : I → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hf_ind] with x hx
    rw [hx, indicator_univ]
  have hf_symm : (fun x : I ↦ (f : I → ℂ) (unitInterval.symm x)) =ᵐ[volume] fun _ ↦ (1 : ℂ) :=
    _root_.unitInterval.measurePreserving_symm.quasiMeasurePreserving.ae_eq_comp hf
  refine Lp.ext ?_
  filter_upwards [condExpL2Op_tentMap_ae_eq_symm f, hf, hf_symm] with x hcond hx hxs
  change (condExpL2Op (volume : Measure I) tentMap measurable_tentMap f : I → ℂ) x =
    (f : I → ℂ) x
  rw [hcond, hx, hxs]
  norm_num

/-- Counterexample showing why `(f(-x) + f(x)) / 2` cannot replace `(f(x) + f(1 - x)) / 2` on
`(1/2, 1]` for `tentMap`: for the indicator `1_{[0, 1]}`, `(1_{[0, 1]}(-x) + 1) / 2 = 1 / 2` on
`(1/2, 1]`, whereas `condExpL2Op` of `1_I` equals `1` almost everywhere on `I`, so the piecewise
expression with `f(-x)` on `(1/2, 1]` is not almost-everywhere equal to `E^φ(1_I)`. -/
theorem tentMap_condExp_neg_counterexample :
    (∀ x ∈ Ioc (1 / 2 : ℝ) 1,
      (2 : ℂ)⁻¹ *
        ((fun t : ℝ ↦ if t ∈ Icc (0 : ℝ) 1 then (1 : ℂ) else 0) (-x) + 1) = (2 : ℂ)⁻¹) ∧
    (condExpL2Op (volume : Measure I) tentMap measurable_tentMap
      (indicatorConstLp 2 MeasurableSet.univ
        (measure_ne_top (volume : Measure I) univ) (1 : ℂ)) =ᵐ[volume]
      fun _ : I ↦ (1 : ℂ)) ∧
    ¬ ((condExpL2Op (volume : Measure I) tentMap measurable_tentMap
        (indicatorConstLp 2 MeasurableSet.univ
          (measure_ne_top (volume : Measure I) univ) (1 : ℂ)) : I → ℂ) =ᵐ[volume]
      fun x : I ↦
        if (x : ℝ) ≤ 1 / 2 then
          (2 : ℂ)⁻¹ *
            ((if (x : ℝ) ∈ Icc (0 : ℝ) 1 then (1 : ℂ) else 0) +
              (if 1 - (x : ℝ) ∈ Icc (0 : ℝ) 1 then (1 : ℂ) else 0))
        else
          (2 : ℂ)⁻¹ *
            ((if -(x : ℝ) ∈ Icc (0 : ℝ) 1 then (1 : ℂ) else 0) +
              (if (x : ℝ) ∈ Icc (0 : ℝ) 1 then (1 : ℂ) else 0))) := by
  let f : Lp ℂ 2 (volume : Measure I) :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (volume : Measure I) univ) (1 : ℂ)
  have hf_ind : (f : I → ℂ) =ᵐ[volume] univ.indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hcond1 : (condExpL2Op (volume : Measure I) tentMap measurable_tentMap f : I → ℂ)
      =ᵐ[volume] fun _ : I ↦ (1 : ℂ) := by
    change (condExpL2Op (volume : Measure I) tentMap measurable_tentMap
      (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (volume : Measure I) univ)
        (1 : ℂ)) : I → ℂ) =ᵐ[volume] _
    rw [condExpL2Op_tentMap_indicator_univ]
    filter_upwards [hf_ind] with x hx
    rw [hx, indicator_univ]
  refine ⟨fun x hx ↦ ?_, hcond1, fun hbad ↦ ?_⟩
  · have hnot : -x ∉ Icc (0 : ℝ) 1 := by
      intro hmem
      linarith [hx.1, hmem.1]
    simp [hnot]
  · have hsame := hcond1.symm.trans hbad
    rw [EventuallyEq, ae_iff] at hsame
    have hsub : Ioi unitHalf ⊆
        {x : I | (1 : ℂ) ≠
          if (x : ℝ) ≤ 1 / 2 then
            (2 : ℂ)⁻¹ *
              ((if (x : ℝ) ∈ Icc (0 : ℝ) 1 then (1 : ℂ) else 0) +
                (if 1 - (x : ℝ) ∈ Icc (0 : ℝ) 1 then (1 : ℂ) else 0))
          else
            (2 : ℂ)⁻¹ *
              ((if -(x : ℝ) ∈ Icc (0 : ℝ) 1 then (1 : ℂ) else 0) +
                (if (x : ℝ) ∈ Icc (0 : ℝ) 1 then (1 : ℂ) else 0))} := by
      intro x hx
      rw [mem_Ioi, ← Subtype.coe_lt_coe, coe_unitHalf] at hx
      change (1 : ℂ) ≠
        if (x : ℝ) ≤ 1 / 2 then
          (2 : ℂ)⁻¹ *
            ((if (x : ℝ) ∈ Icc (0 : ℝ) 1 then (1 : ℂ) else 0) +
              (if 1 - (x : ℝ) ∈ Icc (0 : ℝ) 1 then (1 : ℂ) else 0))
        else
          (2 : ℂ)⁻¹ *
            ((if -(x : ℝ) ∈ Icc (0 : ℝ) 1 then (1 : ℂ) else 0) +
              (if (x : ℝ) ∈ Icc (0 : ℝ) 1 then (1 : ℂ) else 0))
      split
      · next hle => linarith
      · have hneg : -(x : ℝ) ∉ Icc (0 : ℝ) 1 := fun hm ↦ by linarith [hm.1]
        have hmem : (x : ℝ) ∈ Icc (0 : ℝ) 1 := x.2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg,
          ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
        norm_num
    have hmeas0 : (volume : Measure I) (Ioi unitHalf) = 0 := measure_mono_null hsub hsame
    rw [_root_.unitInterval.volume_Ioi, coe_unitHalf] at hmeas0
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - 1 / 2) :=
      ENNReal.ofReal_pos.mpr (by norm_num)
    exact hpos.ne' hmeas0

end Papers.arxiv_2508_05042
