module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messoud Efendiev, Vitali Vougalter, "On the
   well-posedness of a certain model with the bi-Laplacian appearing in the Mathematical
   Biology", arXiv:2503.06811, https://arxiv.org/abs/2503.06811. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.06811/README.md.
-/

public import Papers.arxiv_2503_06811.LocalWellPosedness

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousOn
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Time-Stepping, Parabolic Gluing, Time-Shifting, and Arbitrary-Horizon Well-Posedness

This module establishes the time-restriction coherence, `H⁴(ℝ)` trace regularity, temporal gluing,
temporal shifting, and arbitrary finite-horizon existence and uniqueness of solutions to the
nonlocal bi-Laplacian reaction-diffusion problem `(1.1)`–`(1.2)` in Efendiev and Vougalter
(`arXiv:2503.06811`, Corollary 1.4):

1. **Restriction coherence and `H⁴(ℝ)` trace regularity**:
   * `restrictParabolicW142_rfl`, `restrictParabolicW142_zero`, and
     `restrictParabolicW142_restrictParabolicW142`.
   * `traceH4` and `h4ValueLp_traceH4`: every solution slice `parabolicTrace T hT w t` lies in
     `H⁴(ℝ)` (`SpaceH4`).
2. **Temporal gluing (`glueParabolicW142`)**:
   * Concatenates `u₁ : ParabolicW142 T₁` and `u₂ : ParabolicW142 T₂` with matching trace at `T₁`
     into `ParabolicW142 (T₁ + T₂)`, preserving `restrictParabolicW142`, `parabolicTrace`, and
     `IsBiLaplacianSolution`.
3. **Temporal shifting (`shiftParabolicW142`) and uniqueness splitting**:
   * `eq_of_restrict_and_shift` proves two elements agreeing on `[0, t₀]` and shifted `[t₀, S]`
     coincide on `[0, S]`, using `shiftParabolicW142` (`[t₀, S] ↦ [0, S - t₀]`).
4. **Arbitrary finite-horizon well-posedness (`exists_unique_isBiLaplacianSolution_of_pos`)**:
   * Inductively steps the `T`-independent contraction constant `contractionConst G l T a b < 1`
     to obtain unique solutions on `[0, S]` for every `S > 0`.

## Main declarations

* `Papers.«arxiv-2503.06811».restrictParabolicW142_rfl`,
  `Papers.«arxiv-2503.06811».restrictParabolicW142_restrictParabolicW142`
* `Papers.«arxiv-2503.06811».traceH4`, `Papers.«arxiv-2503.06811».h4ValueLp_traceH4`
* `Papers.«arxiv-2503.06811».glueParabolicW142`,
  `Papers.«arxiv-2503.06811».isBiLaplacianSolution_glueParabolicW142`
* `Papers.«arxiv-2503.06811».shiftParabolicW142`,
  `Papers.«arxiv-2503.06811».isBiLaplacianSolution_shiftParabolicW142`,
  `Papers.«arxiv-2503.06811».eq_of_restrict_and_shift`
* `Papers.«arxiv-2503.06811».exists_unique_isBiLaplacianSolution_of_pos`

## Source correspondence

* `main.tex` (Corollary 1.4 and time-stepping proof, lines
  394–401, 1061–1070).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_06811

private instance instIsFiniteMeasureTimeGluing (T : ℝ) : IsFiniteMeasure (timeMeasure T) :=
  isFiniteMeasure_timeMeasure T

/-! ### Section 1: Restriction coherence and `H⁴(ℝ)` trace regularity -/

private lemma restrictBochnerTimeL2_rfl {T : ℝ} (U : BochnerTimeL2 T) :
    restrictBochnerTimeL2 le_rfl U = U :=
  MeasureTheory.Lp.ext (coeFn_restrictBochnerTimeL2_ae le_rfl U)

private lemma restrictBochnerTimeL2_zero {T₁ T₂ : ℝ} (hT₁₂ : T₁ ≤ T₂) :
    restrictBochnerTimeL2 hT₁₂ (0 : BochnerTimeL2 T₂) = 0 := by
  apply MeasureTheory.Lp.ext
  filter_upwards [coeFn_restrictBochnerTimeL2_ae hT₁₂ (0 : BochnerTimeL2 T₂),
    MeasureTheory.Lp.coeFn_zero (MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) 2 (timeMeasure T₂)
      |>.filter_mono (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hT₁₂) le_rfl)),
    MeasureTheory.Lp.coeFn_zero (MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) 2 (timeMeasure T₁)]
    with t h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

private lemma restrictBochnerTimeL2_restrictBochnerTimeL2 {T₁ T₂ T₃ : ℝ} (h₁₂ : T₁ ≤ T₂)
    (h₂₃ : T₂ ≤ T₃) (U : BochnerTimeL2 T₃) :
    restrictBochnerTimeL2 h₁₂ (restrictBochnerTimeL2 h₂₃ U) =
      restrictBochnerTimeL2 (h₁₂.trans h₂₃) U := by
  apply MeasureTheory.Lp.ext
  have hle : timeMeasure T₁ ≤ timeMeasure T₂ :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_right h₁₂) le_rfl
  filter_upwards [coeFn_restrictBochnerTimeL2_ae h₁₂ (restrictBochnerTimeL2 h₂₃ U),
    (coeFn_restrictBochnerTimeL2_ae h₂₃ U).filter_mono (ae_mono hle),
    coeFn_restrictBochnerTimeL2_ae (h₁₂.trans h₂₃) U] with t ht1 ht2 ht3
  exact ht1.trans (ht2.trans ht3.symm)

/-- Restricting `u : ParabolicW142 T` to the full interval `[0, T]` is the identity. -/
@[simp]
theorem restrictParabolicW142_rfl {T : ℝ} (hT : 0 < T) (u : ParabolicW142 T) :
    restrictParabolicW142 hT le_rfl u = u := by
  apply ParabolicW142.ext <;> apply (bochnerSpaceTimeEquiv T).symm.injective <;>
    simp only [← parabolicValSlice_def, ← parabolicDx4Slice_def, ← parabolicDtSlice_def,
      parabolicValSlice_restrictParabolicW142, parabolicDx4Slice_restrictParabolicW142,
      parabolicDtSlice_restrictParabolicW142, restrictBochnerTimeL2_rfl]

/-- Restricting `0 : ParabolicW142 T₂` to `[0, T₁]` yields `0 : ParabolicW142 T₁`. -/
@[simp]
theorem restrictParabolicW142_zero {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂) :
    restrictParabolicW142 hT₁ hT₁₂ (0 : ParabolicW142 T₂) = 0 := by
  apply ParabolicW142.ext <;> apply (bochnerSpaceTimeEquiv T₁).symm.injective <;>
    simp only [← parabolicValSlice_def, ← parabolicDx4Slice_def, ← parabolicDtSlice_def,
      parabolicValSlice_restrictParabolicW142, parabolicDx4Slice_restrictParabolicW142,
      parabolicDtSlice_restrictParabolicW142, parabolicValSlice_zero, parabolicDx4Slice_zero,
      parabolicDtSlice_zero, restrictBochnerTimeL2_zero]

/-- Iterated time restrictions of `ParabolicW142` satisfy cocycle transitivity. -/
theorem restrictParabolicW142_restrictParabolicW142 {T₁ T₂ T₃ : ℝ} (hT₁ : 0 < T₁)
    (h₁₂ : T₁ ≤ T₂) (h₂₃ : T₂ ≤ T₃) (u : ParabolicW142 T₃) :
    restrictParabolicW142 hT₁ h₁₂ (restrictParabolicW142 (lt_of_lt_of_le hT₁ h₁₂) h₂₃ u) =
      restrictParabolicW142 hT₁ (h₁₂.trans h₂₃) u := by
  apply ParabolicW142.ext <;> apply (bochnerSpaceTimeEquiv T₁).symm.injective <;>
    simp only [← parabolicValSlice_def, ← parabolicDx4Slice_def, ← parabolicDtSlice_def,
      parabolicValSlice_restrictParabolicW142, parabolicDx4Slice_restrictParabolicW142,
      parabolicDtSlice_restrictParabolicW142, restrictBochnerTimeL2_restrictBochnerTimeL2]

private lemma memLp_pow4_trace_of_isBiLaplacianSolution {T : ℝ} {hT : 0 < T} {a b : ℝ}
    {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4}
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} {hF : ReactionAssumptions F k l h}
    {u₀ : SpaceH4} {w : ParabolicW142 T}
    (hsol : IsBiLaplacianSolution hT a b G hF u₀ w) (ha : 0 ≤ a)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    MemLp (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierLp (parabolicTrace T hT w t) p) 2
      (volume : Measure ℝ) := by
  have hfix : tauMap hT ha b G hF u₀ w = w :=
    (isBiLaplacianSolution_iff_fixedPoint hT ha b G hF u₀ w).mp hsol
  have htr : parabolicTrace T hT w t = tauValCurve ha b G hF u₀ w t := by
    conv_lhs => rw [← hfix]
    exact parabolicTrace_tauMap_eq hT ha b G hF u₀ w ht
  have hfour := realFourierLp_tauDx4Curve_eq_ae hT.le ha b G hF u₀ w ht
  refine (MeasureTheory.Lp.memLp (realFourierLp (tauDx4Curve ha b G hF u₀ w t))).ae_eq ?_
  filter_upwards [hfour] with p hp
  rw [htr]
  exact hp

/-- Any solution `w` of `(1.1)`–`(1.2)` on `[0, T]` has spatial trace `w(·, t) ∈ H⁴(ℝ)` at every
time `t ∈ [0, T]`. -/
def traceH4 {T : ℝ} {hT : 0 < T} {a b : ℝ}
    {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4}
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} {hF : ReactionAssumptions F k l h}
    {u₀ : SpaceH4} {w : ParabolicW142 T}
    (hsol : IsBiLaplacianSolution hT a b G hF u₀ w) (ha : 0 ≤ a)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : SpaceH4 :=
  h4OfFourier (realFourierLp (parabolicTrace T hT w t))
    (memLp_pow4_trace_of_isBiLaplacianSolution hsol ha ht)
    (hermitian_realFourierLp (parabolicTrace T hT w t))

/-- The `L²(ℝ)` value of `traceH4 hsol ha ht` coincides with `parabolicTrace T hT w t`. -/
theorem h4ValueLp_traceH4 {T : ℝ} {hT : 0 < T} {a b : ℝ}
    {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4}
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} {hF : ReactionAssumptions F k l h}
    {u₀ : SpaceH4} {w : ParabolicW142 T}
    (hsol : IsBiLaplacianSolution hT a b G hF u₀ w) (ha : 0 ≤ a)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    h4ValueLp (traceH4 hsol ha ht) = parabolicTrace T hT w t := by
  apply realFourierLp.injective
  rw [realFourierLp_eq_bochnerPlancherel]
  unfold traceH4
  exact bochnerFourier_h4ValueLp_h4OfFourier _ _ _

/-! ### Section 2: Temporal gluing (`glueParabolicW142`) -/

private abbrev tailMeasure (T₁ T₂ : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Ioc T₁ (T₁ + T₂))

private lemma timeMeasure_eq_Ioc (T : ℝ) :
    timeMeasure T = (volume : Measure ℝ).restrict (Set.Ioc 0 T) :=
  (timeMeasure_eq_restrict_Ioo T).trans (Measure.restrict_congr_set Ioo_ae_eq_Ioc)

private lemma timeMeasure_add_eq {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    timeMeasure (T₁ + T₂) = timeMeasure T₁ + tailMeasure T₁ T₂ := by
  have huni : Set.Ioc 0 T₁ ∪ Set.Ioc T₁ (T₁ + T₂) = Set.Ioc 0 (T₁ + T₂) :=
    Set.Ioc_union_Ioc_eq_Ioc hT₁ (le_add_of_nonneg_right hT₂)
  have hdisj : Disjoint (Set.Ioc 0 T₁) (Set.Ioc T₁ (T₁ + T₂)) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1.2 ht2.1
  rw [timeMeasure_eq_Ioc (T₁ + T₂), timeMeasure_eq_Ioc T₁, ← huni,
    Measure.restrict_union hdisj measurableSet_Ioc]

private lemma ae_add_timeMeasure {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {p : ℝ → Prop} (h1 : ∀ᵐ t ∂timeMeasure T₁, p t)
    (h2 : ∀ᵐ t ∂tailMeasure T₁ T₂, p t) :
    ∀ᵐ t ∂timeMeasure (T₁ + T₂), p t := by
  rw [timeMeasure_add_eq hT₁ hT₂, MeasureTheory.ae_add_measure_iff]
  exact ⟨h1, h2⟩

private lemma ae_split_timeMeasure {t₀ S : ℝ} (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ S)
    {p : ℝ → Prop} (h1 : ∀ᵐ t ∂timeMeasure t₀, p t)
    (h2 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc t₀ S)), p t) :
    ∀ᵐ t ∂timeMeasure S, p t := by
  have huni : Set.Ioc 0 t₀ ∪ Set.Ioc t₀ S = Set.Ioc 0 S :=
    Set.Ioc_union_Ioc_eq_Ioc ht₀ hle
  have hdisj : Disjoint (Set.Ioc 0 t₀) (Set.Ioc t₀ S) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1.2 ht2.1
  rw [timeMeasure_eq_Ioc S, ← huni, Measure.restrict_union hdisj measurableSet_Ioc,
    ← timeMeasure_eq_Ioc t₀, MeasureTheory.ae_add_measure_iff]
  exact ⟨h1, h2⟩

private lemma measurePreserving_sub_tail (T₁ T₂ : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ t - T₁) (tailMeasure T₁ T₂) (timeMeasure T₂) := by
  have hpre : (fun t : ℝ ↦ t - T₁) ⁻¹' Set.Ioc 0 T₂ = Set.Ioc T₁ (T₁ + T₂) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmp := (measurePreserving_sub_right (volume : Measure ℝ) T₁).restrict_preimage
    (s := Set.Ioc 0 T₂) measurableSet_Ioc
  rwa [hpre] at hmp

private def glueCurve (T₁ : ℝ) (U₁ U₂ : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))
    (t : ℝ) : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  if t ≤ T₁ then U₁ t else U₂ (t - T₁)

private lemma memLp_glueCurve {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (U₁ : BochnerTimeL2 T₁) (U₂ : BochnerTimeL2 T₂) :
    MemLp (glueCurve T₁ (⇑U₁) (⇑U₂)) 2 (timeMeasure (T₁ + T₂)) := by
  rw [timeMeasure_add_eq hT₁ hT₂, MeasureTheory.memLp_add_measure]
  refine ⟨?_, ?_⟩
  · have hae : (⇑U₁) =ᵐ[timeMeasure T₁] glueCurve T₁ (⇑U₁) (⇑U₂) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp [glueCurve, ht.2]
    exact (MeasureTheory.Lp.memLp U₁).ae_eq hae
  · have hae : (fun t : ℝ ↦ U₂ (t - T₁)) =ᵐ[tailMeasure T₁ T₂] glueCurve T₁ (⇑U₁) (⇑U₂) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp [glueCurve, not_le.mpr ht.1]
    exact ((MeasureTheory.Lp.memLp U₂).comp_measurePreserving
      (measurePreserving_sub_tail T₁ T₂)).ae_eq hae

private def glueBochnerTimeL2 {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (U₁ : BochnerTimeL2 T₁) (U₂ : BochnerTimeL2 T₂) : BochnerTimeL2 (T₁ + T₂) :=
  (memLp_glueCurve hT₁ hT₂ U₁ U₂).toLp (glueCurve T₁ (⇑U₁) (⇑U₂))

private lemma coeFn_glueBochnerTimeL2_left_ae {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (U₁ : BochnerTimeL2 T₁) (U₂ : BochnerTimeL2 T₂) :
    (glueBochnerTimeL2 hT₁ hT₂ U₁ U₂ : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[timeMeasure T₁]
      ⇑U₁ := by
  have h1 : (glueBochnerTimeL2 hT₁ hT₂ U₁ U₂ : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[
      timeMeasure T₁ + tailMeasure T₁ T₂] glueCurve T₁ (⇑U₁) (⇑U₂) := by
    rw [← timeMeasure_add_eq hT₁ hT₂]
    exact (memLp_glueCurve hT₁ hT₂ U₁ U₂).coeFn_toLp
  filter_upwards [(MeasureTheory.ae_add_measure_iff.mp h1).1,
    ae_restrict_mem measurableSet_Ioc] with t ht ht_mem
  exact ht.trans (by simp [glueCurve, ht_mem.2])

private lemma coeFn_glueBochnerTimeL2_right_ae {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (U₁ : BochnerTimeL2 T₁) (U₂ : BochnerTimeL2 T₂) :
    (glueBochnerTimeL2 hT₁ hT₂ U₁ U₂ : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[tailMeasure T₁ T₂]
      fun t : ℝ ↦ U₂ (t - T₁) := by
  have h1 : (glueBochnerTimeL2 hT₁ hT₂ U₁ U₂ : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[
      timeMeasure T₁ + tailMeasure T₁ T₂] glueCurve T₁ (⇑U₁) (⇑U₂) := by
    rw [← timeMeasure_add_eq hT₁ hT₂]
    exact (memLp_glueCurve hT₁ hT₂ U₁ U₂).coeFn_toLp
  filter_upwards [(MeasureTheory.ae_add_measure_iff.mp h1).2,
    ae_restrict_mem measurableSet_Ioc] with t ht ht_mem
  exact ht.trans (by simp [glueCurve, not_le.mpr ht_mem.1])

private lemma glueParabolicW142_ftc {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (u₁ : ParabolicW142 T₁) (u₂ : ParabolicW142 T₂)
    (hmatch : parabolicTrace T₁ hT₁ u₁ T₁ = parabolicTrace T₂ hT₂ u₂ 0) :
    ∀ᵐ t ∂timeMeasure (T₁ + T₂),
      glueBochnerTimeL2 hT₁.le hT₂.le (parabolicValSlice T₁ u₁) (parabolicValSlice T₂ u₂) t =
        parabolicTrace T₁ hT₁ u₁ 0 +
          ∫ r in (0 : ℝ)..t,
            glueBochnerTimeL2 hT₁.le hT₂.le (parabolicDtSlice T₁ u₁)
              (parabolicDtSlice T₂ u₂) r := by
  let U := glueBochnerTimeL2 hT₁.le hT₂.le (parabolicValSlice T₁ u₁) (parabolicValSlice T₂ u₂)
  let U_dt := glueBochnerTimeL2 hT₁.le hT₂.le (parabolicDtSlice T₁ u₁) (parabolicDtSlice T₂ u₂)
  have hU_dt_int : Integrable (⇑U_dt) (timeMeasure (T₁ + T₂)) :=
    (MeasureTheory.Lp.memLp U_dt).integrable (by norm_num)
  refine ae_add_timeMeasure hT₁.le hT₂.le ?_ ?_
  · filter_upwards [coeFn_glueBochnerTimeL2_left_ae hT₁.le hT₂.le (parabolicValSlice T₁ u₁)
        (parabolicValSlice T₂ u₂),
      ae_eq_parabolicTrace hT₁ u₁, ae_restrict_mem measurableSet_Ioc] with t hU htr ht
    have hsub : (⇑U_dt) =ᵐ[timeMeasure t] ⇑(parabolicDtSlice T₁ u₁) :=
      (coeFn_glueBochnerTimeL2_left_ae hT₁.le hT₂.le (parabolicDtSlice T₁ u₁)
        (parabolicDtSlice T₂ u₂)).filter_mono
        (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl))
    have hivl : ∫ r in (0 : ℝ)..t, U_dt r = ∫ r in (0 : ℝ)..t, parabolicDtSlice T₁ u₁ r := by
      rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
      exact integral_congr_ae hsub
    have hftc := parabolicTrace_sub_eq_integral hT₁ u₁ ⟨le_rfl, hT₁.le⟩ ⟨ht.1.le, ht.2⟩
    change U t = _
    rw [hU, htr, hivl, ← hftc, add_sub_cancel]
  · have hqmp := (measurePreserving_sub_tail T₁ T₂).quasiMeasurePreserving
    filter_upwards [coeFn_glueBochnerTimeL2_right_ae hT₁.le hT₂.le (parabolicValSlice T₁ u₁)
        (parabolicValSlice T₂ u₂),
      hqmp.ae (ae_eq_parabolicTrace hT₂ u₂), ae_restrict_mem measurableSet_Ioc] with t hU htr ht
    have hsub1 : (⇑U_dt) =ᵐ[timeMeasure T₁] ⇑(parabolicDtSlice T₁ u₁) :=
      coeFn_glueBochnerTimeL2_left_ae hT₁.le hT₂.le (parabolicDtSlice T₁ u₁)
        (parabolicDtSlice T₂ u₂)
    have hint1 : IntervalIntegrable (⇑U_dt) volume 0 T₁ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT₁.le]
      exact hU_dt_int.mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (le_add_of_nonneg_right hT₂.le)) le_rfl)
    have hint2 : IntervalIntegrable (⇑U_dt) volume T₁ t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
      exact hU_dt_int.mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc hT₁.le ht.2) le_rfl)
    have hivl1 : ∫ r in (0 : ℝ)..T₁, U_dt r = ∫ r in (0 : ℝ)..T₁, parabolicDtSlice T₁ u₁ r := by
      rw [intervalIntegral.integral_of_le hT₁.le, intervalIntegral.integral_of_le hT₁.le]
      exact integral_congr_ae hsub1
    have hsub2 : (⇑U_dt) =ᵐ[volume.restrict (Set.Ioc T₁ t)]
        fun r : ℝ ↦ parabolicDtSlice T₂ u₂ (r - T₁) :=
      (coeFn_glueBochnerTimeL2_right_ae hT₁.le hT₂.le (parabolicDtSlice T₁ u₁)
        (parabolicDtSlice T₂ u₂)).filter_mono
        (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl))
    have hivl2 : ∫ r in T₁..t, U_dt r = ∫ s in (0 : ℝ)..(t - T₁), parabolicDtSlice T₂ u₂ s := by
      rw [intervalIntegral.integral_of_le ht.1.le]
      rw [integral_congr_ae hsub2, ← intervalIntegral.integral_of_le ht.1.le]
      simpa only [sub_self] using intervalIntegral.integral_comp_sub_right
        (fun s ↦ parabolicDtSlice T₂ u₂ s) T₁ (a := T₁) (b := t)
    have hftc1' := parabolicTrace_sub_eq_integral hT₁ u₁ ⟨le_rfl, hT₁.le⟩ ⟨hT₁.le, le_rfl⟩
    have hftc2 := parabolicTrace_sub_eq_integral hT₂ u₂ ⟨le_rfl, hT₂.le⟩
      ⟨sub_nonneg.mpr ht.1.le, sub_le_iff_le_add'.mpr ht.2⟩
    change U t = _
    rw [hU, htr, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hivl1, hivl2,
      ← hftc1', ← hftc2, hmatch]
    abel

private lemma glueParabolicW142_four {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (u₁ : ParabolicW142 T₁) (u₂ : ParabolicW142 T₂) :
    ∀ᵐ t ∂timeMeasure (T₁ + T₂), ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp
          (glueBochnerTimeL2 hT₁.le hT₂.le (parabolicDx4Slice T₁ u₁)
            (parabolicDx4Slice T₂ u₂) t) p =
        (p : ℂ) ^ 4 * realFourierLp
          (glueBochnerTimeL2 hT₁.le hT₂.le (parabolicValSlice T₁ u₁)
            (parabolicValSlice T₂ u₂) t) p := by
  refine ae_add_timeMeasure hT₁.le hT₂.le ?_ ?_
  · filter_upwards [coeFn_glueBochnerTimeL2_left_ae hT₁.le hT₂.le (parabolicValSlice T₁ u₁)
        (parabolicValSlice T₂ u₂),
      coeFn_glueBochnerTimeL2_left_ae hT₁.le hT₂.le (parabolicDx4Slice T₁ u₁)
        (parabolicDx4Slice T₂ u₂),
      ae_fourier_parabolicDx4Slice T₁ u₁] with t h0 h4 hf
    rwa [h0, h4]
  · have hqmp := (measurePreserving_sub_tail T₁ T₂).quasiMeasurePreserving
    filter_upwards [coeFn_glueBochnerTimeL2_right_ae hT₁.le hT₂.le (parabolicValSlice T₁ u₁)
        (parabolicValSlice T₂ u₂),
      coeFn_glueBochnerTimeL2_right_ae hT₁.le hT₂.le (parabolicDx4Slice T₁ u₁)
        (parabolicDx4Slice T₂ u₂),
      hqmp.ae (ae_fourier_parabolicDx4Slice T₂ u₂)] with t h0 h4 hf
    rwa [h0, h4]

/-- Temporal gluing of `u₁ : ParabolicW142 T₁` and `u₂ : ParabolicW142 T₂` along a matching
`L²(ℝ)` trace `parabolicTrace T₁ hT₁ u₁ T₁ = parabolicTrace T₂ hT₂ u₂ 0`. -/
def glueParabolicW142 {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (u₁ : ParabolicW142 T₁) (u₂ : ParabolicW142 T₂)
    (hmatch : parabolicTrace T₁ hT₁ u₁ T₁ = parabolicTrace T₂ hT₂ u₂ 0) :
    ParabolicW142 (T₁ + T₂) :=
  parabolicW142OfBochner (add_pos hT₁ hT₂) (parabolicTrace T₁ hT₁ u₁ 0)
    (glueBochnerTimeL2 hT₁.le hT₂.le (parabolicValSlice T₁ u₁) (parabolicValSlice T₂ u₂))
    (glueBochnerTimeL2 hT₁.le hT₂.le (parabolicDx4Slice T₁ u₁) (parabolicDx4Slice T₂ u₂))
    (glueBochnerTimeL2 hT₁.le hT₂.le (parabolicDtSlice T₁ u₁) (parabolicDtSlice T₂ u₂))
    (glueParabolicW142_ftc hT₁ hT₂ u₁ u₂ hmatch)
    (glueParabolicW142_four hT₁ hT₂ u₁ u₂)

/-- Restricting `glueParabolicW142 hT₁ hT₂ u₁ u₂ hmatch` to `[0, T₁]` recovers `u₁`. -/
@[simp]
theorem restrictParabolicW142_glueParabolicW142 {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (u₁ : ParabolicW142 T₁) (u₂ : ParabolicW142 T₂)
    (hmatch : parabolicTrace T₁ hT₁ u₁ T₁ = parabolicTrace T₂ hT₂ u₂ 0) :
    restrictParabolicW142 hT₁ (le_add_of_nonneg_right hT₂.le)
        (glueParabolicW142 hT₁ hT₂ u₁ u₂ hmatch) = u₁ := by
  have hslice : ∀ (U₁ : BochnerTimeL2 T₁) (U₂ : BochnerTimeL2 T₂),
      restrictBochnerTimeL2 (le_add_of_nonneg_right hT₂.le)
        (glueBochnerTimeL2 hT₁.le hT₂.le U₁ U₂) = U₁ := fun U₁ U₂ ↦ by
    apply MeasureTheory.Lp.ext
    filter_upwards [coeFn_restrictBochnerTimeL2_ae (le_add_of_nonneg_right hT₂.le)
        (glueBochnerTimeL2 hT₁.le hT₂.le U₁ U₂),
      coeFn_glueBochnerTimeL2_left_ae hT₁.le hT₂.le U₁ U₂] with t h1 h2
    exact h1.trans h2
  apply ParabolicW142.ext <;> apply (bochnerSpaceTimeEquiv T₁).symm.injective
  · rw [← parabolicValSlice_def, ← parabolicValSlice_def,
      parabolicValSlice_restrictParabolicW142]
    unfold glueParabolicW142
    rw [parabolicValSlice_parabolicW142OfBochner]
    exact hslice _ _
  · rw [← parabolicDx4Slice_def, ← parabolicDx4Slice_def,
      parabolicDx4Slice_restrictParabolicW142]
    unfold glueParabolicW142
    rw [parabolicDx4Slice_parabolicW142OfBochner]
    exact hslice _ _
  · rw [← parabolicDtSlice_def, ← parabolicDtSlice_def,
      parabolicDtSlice_restrictParabolicW142]
    unfold glueParabolicW142
    rw [parabolicDtSlice_parabolicW142OfBochner]
    exact hslice _ _

private lemma parabolicTrace_glueParabolicW142_eq {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (u₁ : ParabolicW142 T₁) (u₂ : ParabolicW142 T₂)
    (hmatch : parabolicTrace T₁ hT₁ u₁ T₁ = parabolicTrace T₂ hT₂ u₂ 0) :
    Set.EqOn (parabolicTrace (T₁ + T₂) (add_pos hT₁ hT₂) (glueParabolicW142 hT₁ hT₂ u₁ u₂ hmatch))
      (fun t : ℝ ↦ if t ≤ T₁ then parabolicTrace T₁ hT₁ u₁ t
        else parabolicTrace T₂ hT₂ u₂ (t - T₁))
      (Set.Icc 0 (T₁ + T₂)) := by
  let w : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
    fun t ↦ if t ≤ T₁ then parabolicTrace T₁ hT₁ u₁ t else parabolicTrace T₂ hT₂ u₂ (t - T₁)
  have hw_cont1 : ContinuousOn w (Set.Icc 0 T₁) :=
    (continuousOn_parabolicTrace hT₁ u₁).congr fun t ht ↦ by simp [w, ht.2]
  have hw_cont2 : ContinuousOn w (Set.Icc T₁ (T₁ + T₂)) := by
    have hcont_shift : ContinuousOn (fun t : ℝ ↦ parabolicTrace T₂ hT₂ u₂ (t - T₁))
        (Set.Icc T₁ (T₁ + T₂)) :=
      (continuousOn_parabolicTrace hT₂ u₂).comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
    refine hcont_shift.congr fun t ht ↦ ?_
    dsimp only [w]
    by_cases hlt : t ≤ T₁
    · have hteq : t = T₁ := le_antisymm hlt ht.1
      simp [hteq, hmatch]
    · simp [hlt]
  have hw_cont : ContinuousOn w (Set.Icc 0 (T₁ + T₂)) := by
    have huni : Set.Icc 0 T₁ ∪ Set.Icc T₁ (T₁ + T₂) = Set.Icc 0 (T₁ + T₂) :=
      Set.Icc_union_Icc_eq_Icc hT₁.le (le_add_of_nonneg_right hT₂.le)
    rw [← huni]
    exact hw_cont1.union_of_isClosed hw_cont2 isClosed_Icc isClosed_Icc
  have hae : (parabolicValSlice (T₁ + T₂) (glueParabolicW142 hT₁ hT₂ u₁ u₂ hmatch) :
      ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) =ᵐ[timeMeasure (T₁ + T₂)] w := by
    unfold glueParabolicW142
    rw [parabolicValSlice_parabolicW142OfBochner]
    refine ae_add_timeMeasure hT₁.le hT₂.le ?_ ?_
    · filter_upwards [coeFn_glueBochnerTimeL2_left_ae hT₁.le hT₂.le (parabolicValSlice T₁ u₁)
          (parabolicValSlice T₂ u₂),
        ae_eq_parabolicTrace hT₁ u₁, ae_restrict_mem measurableSet_Ioc] with t h1 h2 hm
      exact h1.trans (h2.trans (by simp [w, hm.2]))
    · have hqmp := (measurePreserving_sub_tail T₁ T₂).quasiMeasurePreserving
      filter_upwards [coeFn_glueBochnerTimeL2_right_ae hT₁.le hT₂.le (parabolicValSlice T₁ u₁)
          (parabolicValSlice T₂ u₂),
        hqmp.ae (ae_eq_parabolicTrace hT₂ u₂), ae_restrict_mem measurableSet_Ioc] with t h1 h2 hm
      exact h1.trans (h2.trans (by simp [w, not_le.mpr hm.1]))
  exact parabolicTrace_eqOn_of_continuousOn (add_pos hT₁ hT₂) _ hw_cont hae

/-- Left-interval trace formula for `glueParabolicW142`. -/
theorem parabolicTrace_glueParabolicW142_left {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (u₁ : ParabolicW142 T₁) (u₂ : ParabolicW142 T₂)
    (hmatch : parabolicTrace T₁ hT₁ u₁ T₁ = parabolicTrace T₂ hT₂ u₂ 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) :
    parabolicTrace (T₁ + T₂) (add_pos hT₁ hT₂) (glueParabolicW142 hT₁ hT₂ u₁ u₂ hmatch) t =
      parabolicTrace T₁ hT₁ u₁ t := by
  have h := parabolicTrace_glueParabolicW142_eq hT₁ hT₂ u₁ u₂ hmatch (x := t)
    ⟨ht.1, ht.2.trans (le_add_of_nonneg_right hT₂.le)⟩
  simpa [ht.2] using h

/-- Right-interval trace formula for `glueParabolicW142`. -/
theorem parabolicTrace_glueParabolicW142_right {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (u₁ : ParabolicW142 T₁) (u₂ : ParabolicW142 T₂)
    (hmatch : parabolicTrace T₁ hT₁ u₁ T₁ = parabolicTrace T₂ hT₂ u₂ 0)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T₂) :
    parabolicTrace (T₁ + T₂) (add_pos hT₁ hT₂) (glueParabolicW142 hT₁ hT₂ u₁ u₂ hmatch) (T₁ + s) =
      parabolicTrace T₂ hT₂ u₂ s := by
  have h := parabolicTrace_glueParabolicW142_eq hT₁ hT₂ u₁ u₂ hmatch (x := T₁ + s)
    ⟨by linarith [hT₁.le, hs.1], by linarith [hs.2]⟩
  rw [h]
  dsimp only
  split_ifs with hle
  · have hs0 : s = 0 := by linarith [hs.1]
    rw [hs0, add_zero, hmatch]
  · rw [add_sub_cancel_left]

/-- Gluing a solution `u₁` on `[0, T₁]` and a solution `u₂` on `[0, T₂]` with matching `H⁴(ℝ)`
junction data yields a solution on `[0, T₁ + T₂]`. -/
theorem isBiLaplacianSolution_glueParabolicW142 {T₁ T₂ a : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (b : ℝ) {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4}
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} {hF : ReactionAssumptions F k l h}
    {u₀ u_mid : SpaceH4} {u₁ : ParabolicW142 T₁} {u₂ : ParabolicW142 T₂}
    (hsol₁ : IsBiLaplacianSolution hT₁ a b G hF u₀ u₁)
    (hmatch : parabolicTrace T₁ hT₁ u₁ T₁ = h4ValueLp u_mid)
    (hsol₂ : IsBiLaplacianSolution hT₂ a b G hF u_mid u₂) :
    IsBiLaplacianSolution (add_pos hT₁ hT₂) a b G hF u₀
      (glueParabolicW142 hT₁ hT₂ u₁ u₂
        (hmatch.trans
          ((hasInitialCondition_def hT₂ u₂ (h4ValueLp u_mid)).mp hsol₂.init_eq).symm)) := by
  let hmt :=
    hmatch.trans ((hasInitialCondition_def hT₂ u₂ (h4ValueLp u_mid)).mp hsol₂.init_eq).symm
  let u := glueParabolicW142 hT₁ hT₂ u₁ u₂ hmt
  have hval_l : (parabolicValSlice (T₁ + T₂) u : ℝ → _) =ᵐ[timeMeasure T₁]
      ⇑(parabolicValSlice T₁ u₁) := by
    unfold u glueParabolicW142; rw [parabolicValSlice_parabolicW142OfBochner]
    exact coeFn_glueBochnerTimeL2_left_ae hT₁.le hT₂.le _ _
  have hdx4_l : (parabolicDx4Slice (T₁ + T₂) u : ℝ → _) =ᵐ[timeMeasure T₁]
      ⇑(parabolicDx4Slice T₁ u₁) := by
    unfold u glueParabolicW142; rw [parabolicDx4Slice_parabolicW142OfBochner]
    exact coeFn_glueBochnerTimeL2_left_ae hT₁.le hT₂.le _ _
  have hdt_l : (parabolicDtSlice (T₁ + T₂) u : ℝ → _) =ᵐ[timeMeasure T₁]
      ⇑(parabolicDtSlice T₁ u₁) := by
    unfold u glueParabolicW142; rw [parabolicDtSlice_parabolicW142OfBochner]
    exact coeFn_glueBochnerTimeL2_left_ae hT₁.le hT₂.le _ _
  have hdx1_l : (parabolicDx1Slice (T₁ + T₂) u : ℝ → _) =ᵐ[timeMeasure T₁]
      ⇑(parabolicDx1Slice T₁ u₁) := by
    have hle : timeMeasure T₁ ≤ timeMeasure (T₁ + T₂) :=
      Measure.restrict_mono (Set.Ioc_subset_Ioc_right (le_add_of_nonneg_right hT₂.le)) le_rfl
    filter_upwards [hval_l, (ae_fourier_parabolicDx1Slice (T₁ + T₂) u).filter_mono (ae_mono hle),
      ae_fourier_parabolicDx1Slice T₁ u₁] with t hvt hfu hf1
    apply realFourierLp.injective; apply MeasureTheory.Lp.ext
    filter_upwards [hfu, hf1] with p hp1 hp2
    rw [hp1, hp2, hvt]
  have hqmp := (measurePreserving_sub_tail T₁ T₂).quasiMeasurePreserving
  have hval_r : (parabolicValSlice (T₁ + T₂) u : ℝ → _) =ᵐ[tailMeasure T₁ T₂]
      fun t : ℝ ↦ parabolicValSlice T₂ u₂ (t - T₁) := by
    unfold u glueParabolicW142; rw [parabolicValSlice_parabolicW142OfBochner]
    exact coeFn_glueBochnerTimeL2_right_ae hT₁.le hT₂.le _ _
  have hdx4_r : (parabolicDx4Slice (T₁ + T₂) u : ℝ → _) =ᵐ[tailMeasure T₁ T₂]
      fun t : ℝ ↦ parabolicDx4Slice T₂ u₂ (t - T₁) := by
    unfold u glueParabolicW142; rw [parabolicDx4Slice_parabolicW142OfBochner]
    exact coeFn_glueBochnerTimeL2_right_ae hT₁.le hT₂.le _ _
  have hdt_r : (parabolicDtSlice (T₁ + T₂) u : ℝ → _) =ᵐ[tailMeasure T₁ T₂]
      fun t : ℝ ↦ parabolicDtSlice T₂ u₂ (t - T₁) := by
    unfold u glueParabolicW142; rw [parabolicDtSlice_parabolicW142OfBochner]
    exact coeFn_glueBochnerTimeL2_right_ae hT₁.le hT₂.le _ _
  have hdx1_r : (parabolicDx1Slice (T₁ + T₂) u : ℝ → _) =ᵐ[tailMeasure T₁ T₂]
      fun t : ℝ ↦ parabolicDx1Slice T₂ u₂ (t - T₁) := by
    have hle : tailMeasure T₁ T₂ ≤ timeMeasure (T₁ + T₂) :=
      Measure.restrict_mono (Set.Ioc_subset_Ioc hT₁.le le_rfl) le_rfl
    filter_upwards [hval_r, (ae_fourier_parabolicDx1Slice (T₁ + T₂) u).filter_mono (ae_mono hle),
      hqmp.ae (ae_fourier_parabolicDx1Slice T₂ u₂)] with t hvt hfu hf2
    apply realFourierLp.injective; apply MeasureTheory.Lp.ext
    filter_upwards [hfu, hf2] with p hp1 hp2
    rw [hp1, hp2, hvt]
  refine ⟨?_, ?_⟩
  · apply (bochnerSpaceTimeEquiv (T₁ + T₂)).symm.injective
    simp only [map_add, map_neg, map_smul, symm_parabolicDx1, symm_nonlocalReactionSpaceTime,
      ← parabolicDtSlice_def, ← parabolicDx4Slice_def, ← parabolicValSlice_def]
    have hpde1 := congrArg (bochnerSpaceTimeEquiv T₁).symm hsol₁.pde_eq
    simp only [map_add, map_neg, map_smul, symm_parabolicDx1, symm_nonlocalReactionSpaceTime,
      ← parabolicDtSlice_def, ← parabolicDx4Slice_def, ← parabolicValSlice_def] at hpde1
    have hpde2 := congrArg (bochnerSpaceTimeEquiv T₂).symm hsol₂.pde_eq
    simp only [map_add, map_neg, map_smul, symm_parabolicDx1, symm_nonlocalReactionSpaceTime,
      ← parabolicDtSlice_def, ← parabolicDx4Slice_def, ← parabolicValSlice_def] at hpde2
    have hae1 : (parabolicDtSlice T₁ u₁ : ℝ → _) =ᵐ[timeMeasure T₁]
        ⇑(-parabolicDx4Slice T₁ u₁ + b • parabolicDx1Slice T₁ u₁ + a • parabolicValSlice T₁ u₁ +
          nonlocalReactionBochner T₁ G hF (parabolicValSlice T₁ u₁)) := by rw [hpde1]
    have hae2 : (parabolicDtSlice T₂ u₂ : ℝ → _) =ᵐ[timeMeasure T₂]
        ⇑(-parabolicDx4Slice T₂ u₂ + b • parabolicDx1Slice T₂ u₂ + a • parabolicValSlice T₂ u₂ +
          nonlocalReactionBochner T₂ G hF (parabolicValSlice T₂ u₂)) := by rw [hpde2]
    apply MeasureTheory.Lp.ext
    have hrhs_ae : (⇑(-parabolicDx4Slice (T₁ + T₂) u + b • parabolicDx1Slice (T₁ + T₂) u +
        a • parabolicValSlice (T₁ + T₂) u +
        nonlocalReactionBochner (T₁ + T₂) G hF (parabolicValSlice (T₁ + T₂) u))) =ᵐ[
        timeMeasure (T₁ + T₂)] fun t : ℝ ↦
        -parabolicDx4Slice (T₁ + T₂) u t + b • parabolicDx1Slice (T₁ + T₂) u t +
          a • parabolicValSlice (T₁ + T₂) u t +
          nonlocalReactionLp G hF (parabolicValSlice (T₁ + T₂) u t) := by
      filter_upwards [MeasureTheory.Lp.coeFn_add (-parabolicDx4Slice (T₁ + T₂) u +
            b • parabolicDx1Slice (T₁ + T₂) u + a • parabolicValSlice (T₁ + T₂) u)
            (nonlocalReactionBochner (T₁ + T₂) G hF (parabolicValSlice (T₁ + T₂) u)),
        coeFn_linearComb_bochner_ae a b (parabolicValSlice (T₁ + T₂) u)
          (parabolicDx4Slice (T₁ + T₂) u) (parabolicDx1Slice (T₁ + T₂) u),
        coeFn_nonlocalReactionBochner_ae (T₁ + T₂) G hF (parabolicValSlice (T₁ + T₂) u)]
        with t hadd hlin hnl
      rw [hadd, Pi.add_apply, hlin, hnl]
    have hsplit : (parabolicDtSlice (T₁ + T₂) u : ℝ → _) =ᵐ[timeMeasure (T₁ + T₂)]
        fun t : ℝ ↦ -parabolicDx4Slice (T₁ + T₂) u t + b • parabolicDx1Slice (T₁ + T₂) u t +
          a • parabolicValSlice (T₁ + T₂) u t +
          nonlocalReactionLp G hF (parabolicValSlice (T₁ + T₂) u t) := by
      refine ae_add_timeMeasure hT₁.le hT₂.le ?_ ?_
      · filter_upwards [hdt_l, hae1, hval_l, hdx4_l, hdx1_l,
          MeasureTheory.Lp.coeFn_add (-parabolicDx4Slice T₁ u₁ + b • parabolicDx1Slice T₁ u₁ +
              a • parabolicValSlice T₁ u₁)
            (nonlocalReactionBochner T₁ G hF (parabolicValSlice T₁ u₁)),
          coeFn_linearComb_bochner_ae a b (parabolicValSlice T₁ u₁) (parabolicDx4Slice T₁ u₁)
            (parabolicDx1Slice T₁ u₁),
          coeFn_nonlocalReactionBochner_ae T₁ G hF (parabolicValSlice T₁ u₁)]
          with t hdt h1 hv h4 hd1 hadd hlin hnl
        rw [hdt, h1, hadd, Pi.add_apply, hlin, hnl, hv, h4, hd1]
      · filter_upwards [hdt_r, hqmp.ae hae2, hval_r, hdx4_r, hdx1_r,
          hqmp.ae (MeasureTheory.Lp.coeFn_add (-parabolicDx4Slice T₂ u₂ +
              b • parabolicDx1Slice T₂ u₂ + a • parabolicValSlice T₂ u₂)
            (nonlocalReactionBochner T₂ G hF (parabolicValSlice T₂ u₂))),
          hqmp.ae (coeFn_linearComb_bochner_ae a b (parabolicValSlice T₂ u₂)
            (parabolicDx4Slice T₂ u₂) (parabolicDx1Slice T₂ u₂)),
          hqmp.ae (coeFn_nonlocalReactionBochner_ae T₂ G hF (parabolicValSlice T₂ u₂))]
          with t hdt h2 hv h4 hd1 hadd hlin hnl
        rw [hdt, h2, hadd, Pi.add_apply, hlin, hnl, hv, h4, hd1]
    exact hsplit.trans hrhs_ae.symm
  · rw [hasInitialCondition_def]
    rw [parabolicTrace_glueParabolicW142_left hT₁ hT₂ u₁ u₂ hmt ⟨le_rfl, hT₁.le⟩]
    exact (hasInitialCondition_def hT₁ u₁ (h4ValueLp u₀)).mp hsol₁.init_eq

/-! ### Section 3: Temporal shifting (`shiftParabolicW142`) and uniqueness splitting -/

private lemma measurePreserving_add_shift {t₀ S : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < S) :
    MeasurePreserving (fun s : ℝ ↦ t₀ + s) (timeMeasure (S - t₀))
      ((volume : Measure ℝ).restrict (Set.Ioc t₀ S)) := by
  let _ := ht₀; let _ := hlt
  have hpre : (fun s : ℝ ↦ t₀ + s) ⁻¹' Set.Ioc t₀ S = Set.Ioc 0 (S - t₀) := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmp := (measurePreserving_add_left (volume : Measure ℝ) t₀).restrict_preimage
    (s := Set.Ioc t₀ S) measurableSet_Ioc
  rwa [hpre] at hmp

private lemma restrict_tail_le_timeMeasure {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (S : ℝ) :
    (volume : Measure ℝ).restrict (Set.Ioc t₀ S) ≤ timeMeasure S :=
  Measure.restrict_mono (Set.Ioc_subset_Ioc_left ht₀) le_rfl

private def shiftBochnerTimeL2 {t₀ S : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < S)
    (U : BochnerTimeL2 S) : BochnerTimeL2 (S - t₀) :=
  (((MeasureTheory.Lp.memLp U).mono_measure
    (restrict_tail_le_timeMeasure ht₀ S)).comp_measurePreserving
    (measurePreserving_add_shift ht₀ hlt)).toLp (fun s : ℝ ↦ U (t₀ + s))

private lemma coeFn_shiftBochnerTimeL2_ae {t₀ S : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < S)
    (U : BochnerTimeL2 S) :
    (shiftBochnerTimeL2 ht₀ hlt U : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[timeMeasure (S - t₀)]
      fun s : ℝ ↦ U (t₀ + s) := by
  unfold shiftBochnerTimeL2
  exact (((MeasureTheory.Lp.memLp U).mono_measure
    (restrict_tail_le_timeMeasure ht₀ S)).comp_measurePreserving
    (measurePreserving_add_shift ht₀ hlt)).coeFn_toLp

private lemma shiftParabolicW142_ftc {t₀ S : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < S)
    (u : ParabolicW142 S) :
    ∀ᵐ s ∂timeMeasure (S - t₀),
      shiftBochnerTimeL2 ht₀ hlt (parabolicValSlice S u) s =
        parabolicTrace S (lt_of_le_of_lt ht₀ hlt) u t₀ +
          ∫ r in (0 : ℝ)..s, shiftBochnerTimeL2 ht₀ hlt (parabolicDtSlice S u) r := by
  have hS : 0 < S := lt_of_le_of_lt ht₀ hlt
  have hqmp := (measurePreserving_add_shift ht₀ hlt).quasiMeasurePreserving
  have htr_ae : ∀ᵐ s ∂timeMeasure (S - t₀),
      parabolicValSlice S u (t₀ + s) = parabolicTrace S hS u (t₀ + s) :=
    hqmp.ae ((ae_eq_parabolicTrace hS u).filter_mono
      (ae_mono (restrict_tail_le_timeMeasure ht₀ S)))
  filter_upwards [coeFn_shiftBochnerTimeL2_ae ht₀ hlt (parabolicValSlice S u), htr_ae,
    ae_restrict_mem measurableSet_Ioc] with s hs_val hs_tr hs_mem
  have hsub_dt : (⇑(shiftBochnerTimeL2 ht₀ hlt (parabolicDtSlice S u))) =ᵐ[
      volume.restrict (Set.Ioc 0 s)] fun r : ℝ ↦ parabolicDtSlice S u (t₀ + r) :=
    (coeFn_shiftBochnerTimeL2_ae ht₀ hlt (parabolicDtSlice S u)).filter_mono
      (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs_mem.2) le_rfl))
  have hivl : ∫ r in (0 : ℝ)..s, shiftBochnerTimeL2 ht₀ hlt (parabolicDtSlice S u) r =
      ∫ x in t₀..(t₀ + s), parabolicDtSlice S u x := by
    rw [intervalIntegral.integral_of_le hs_mem.1.le, integral_congr_ae hsub_dt,
      ← intervalIntegral.integral_of_le hs_mem.1.le]
    have hcomp := intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ parabolicDtSlice S u x)
      (-t₀) (a := (0 : ℝ)) (b := s)
    simp only [sub_neg_eq_add, zero_add] at hcomp
    simpa only [add_comm] using hcomp
  have hftc := parabolicTrace_sub_eq_integral hS u (s := t₀) (t := t₀ + s) ⟨ht₀, hlt.le⟩
    ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
  rw [hs_val, hs_tr, hivl, ← hftc, add_sub_cancel]

private lemma shiftParabolicW142_four {t₀ S : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < S)
    (u : ParabolicW142 S) :
    ∀ᵐ s ∂timeMeasure (S - t₀), ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (shiftBochnerTimeL2 ht₀ hlt (parabolicDx4Slice S u) s) p =
        (p : ℂ) ^ 4 * realFourierLp (shiftBochnerTimeL2 ht₀ hlt (parabolicValSlice S u) s) p := by
  have hqmp := (measurePreserving_add_shift ht₀ hlt).quasiMeasurePreserving
  filter_upwards [coeFn_shiftBochnerTimeL2_ae ht₀ hlt (parabolicValSlice S u),
    coeFn_shiftBochnerTimeL2_ae ht₀ hlt (parabolicDx4Slice S u),
    hqmp.ae ((ae_fourier_parabolicDx4Slice S u).filter_mono
      (ae_mono (restrict_tail_le_timeMeasure ht₀ S)))] with s h0 h4 hf
  rwa [h0, h4]

/-- Temporal shift of `u : ParabolicW142 S` from `[t₀, S]` to `[0, S - t₀]` for `0 ≤ t₀ < S`. -/
def shiftParabolicW142 {t₀ S : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < S) (u : ParabolicW142 S) :
    ParabolicW142 (S - t₀) :=
  parabolicW142OfBochner (sub_pos.mpr hlt) (parabolicTrace S (lt_of_le_of_lt ht₀ hlt) u t₀)
    (shiftBochnerTimeL2 ht₀ hlt (parabolicValSlice S u))
    (shiftBochnerTimeL2 ht₀ hlt (parabolicDx4Slice S u))
    (shiftBochnerTimeL2 ht₀ hlt (parabolicDtSlice S u))
    (shiftParabolicW142_ftc ht₀ hlt u)
    (shiftParabolicW142_four ht₀ hlt u)

/-- Trace formula for `shiftParabolicW142`: for `s ∈ [0, S - t₀]`,
`parabolicTrace (S - t₀) _ (shiftParabolicW142 ht₀ hlt u) s = parabolicTrace S _ u (t₀ + s)`. -/
theorem parabolicTrace_shiftParabolicW142 {t₀ S : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < S)
    (u : ParabolicW142 S) {s : ℝ} (hs : s ∈ Set.Icc 0 (S - t₀)) :
    parabolicTrace (S - t₀) (sub_pos.mpr hlt) (shiftParabolicW142 ht₀ hlt u) s =
      parabolicTrace S (lt_of_le_of_lt ht₀ hlt) u (t₀ + s) := by
  have hS : 0 < S := lt_of_le_of_lt ht₀ hlt
  have hcont : ContinuousOn (fun r : ℝ ↦ parabolicTrace S hS u (t₀ + r)) (Set.Icc 0 (S - t₀)) :=
    (continuousOn_parabolicTrace hS u).comp (continuous_const.add continuous_id).continuousOn
      fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hqmp := (measurePreserving_add_shift ht₀ hlt).quasiMeasurePreserving
  have hae : (parabolicValSlice (S - t₀) (shiftParabolicW142 ht₀ hlt u) :
      ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) =ᵐ[timeMeasure (S - t₀)]
      fun r : ℝ ↦ parabolicTrace S hS u (t₀ + r) := by
    unfold shiftParabolicW142
    rw [parabolicValSlice_parabolicW142OfBochner]
    exact (coeFn_shiftBochnerTimeL2_ae ht₀ hlt (parabolicValSlice S u)).trans
      (hqmp.ae ((ae_eq_parabolicTrace hS u).filter_mono
        (ae_mono (restrict_tail_le_timeMeasure ht₀ S))))
  exact parabolicTrace_eqOn_of_continuousOn (sub_pos.mpr hlt) _ hcont hae hs

/-- Shifting a solution `u : ParabolicW142 S` of `(1.1)`–`(1.2)` to `[0, S - t₀]` yields a
solution on `[0, S - t₀]` with initial datum `u_mid = u(·, t₀)`. -/
theorem isBiLaplacianSolution_shiftParabolicW142 {t₀ S a : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < S)
    (b : ℝ) {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4}
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} {hF : ReactionAssumptions F k l h}
    {u₀ u_mid : SpaceH4} {u : ParabolicW142 S}
    (hsol : IsBiLaplacianSolution (lt_of_le_of_lt ht₀ hlt) a b G hF u₀ u)
    (hmid : parabolicTrace S (lt_of_le_of_lt ht₀ hlt) u t₀ = h4ValueLp u_mid) :
    IsBiLaplacianSolution (sub_pos.mpr hlt) a b G hF u_mid (shiftParabolicW142 ht₀ hlt u) := by
  let u' := shiftParabolicW142 ht₀ hlt u
  have hqmp := (measurePreserving_add_shift ht₀ hlt).quasiMeasurePreserving
  have hle : (volume : Measure ℝ).restrict (Set.Ioc t₀ S) ≤ timeMeasure S :=
    restrict_tail_le_timeMeasure ht₀ S
  have hval_ae : (parabolicValSlice (S - t₀) u' : ℝ → _) =ᵐ[timeMeasure (S - t₀)]
      fun s : ℝ ↦ parabolicValSlice S u (t₀ + s) := by
    unfold u' shiftParabolicW142; rw [parabolicValSlice_parabolicW142OfBochner]
    exact coeFn_shiftBochnerTimeL2_ae ht₀ hlt _
  have hdx4_ae : (parabolicDx4Slice (S - t₀) u' : ℝ → _) =ᵐ[timeMeasure (S - t₀)]
      fun s : ℝ ↦ parabolicDx4Slice S u (t₀ + s) := by
    unfold u' shiftParabolicW142; rw [parabolicDx4Slice_parabolicW142OfBochner]
    exact coeFn_shiftBochnerTimeL2_ae ht₀ hlt _
  have hdt_ae : (parabolicDtSlice (S - t₀) u' : ℝ → _) =ᵐ[timeMeasure (S - t₀)]
      fun s : ℝ ↦ parabolicDtSlice S u (t₀ + s) := by
    unfold u' shiftParabolicW142; rw [parabolicDtSlice_parabolicW142OfBochner]
    exact coeFn_shiftBochnerTimeL2_ae ht₀ hlt _
  have hdx1_ae : (parabolicDx1Slice (S - t₀) u' : ℝ → _) =ᵐ[timeMeasure (S - t₀)]
      fun s : ℝ ↦ parabolicDx1Slice S u (t₀ + s) := by
    filter_upwards [hval_ae, ae_fourier_parabolicDx1Slice (S - t₀) u',
      hqmp.ae ((ae_fourier_parabolicDx1Slice S u).filter_mono (ae_mono hle))]
      with s hvs hfu hfS
    apply realFourierLp.injective; apply MeasureTheory.Lp.ext
    filter_upwards [hfu, hfS] with p hp1 hp2
    rw [hp1, hp2, hvs]
  refine ⟨?_, ?_⟩
  · apply (bochnerSpaceTimeEquiv (S - t₀)).symm.injective
    simp only [map_add, map_neg, map_smul, symm_parabolicDx1, symm_nonlocalReactionSpaceTime,
      ← parabolicDtSlice_def, ← parabolicDx4Slice_def, ← parabolicValSlice_def]
    have hpde := congrArg (bochnerSpaceTimeEquiv S).symm hsol.pde_eq
    simp only [map_add, map_neg, map_smul, symm_parabolicDx1, symm_nonlocalReactionSpaceTime,
      ← parabolicDtSlice_def, ← parabolicDx4Slice_def, ← parabolicValSlice_def] at hpde
    have haeS : (parabolicDtSlice S u : ℝ → _) =ᵐ[timeMeasure S]
        ⇑(-parabolicDx4Slice S u + b • parabolicDx1Slice S u + a • parabolicValSlice S u +
          nonlocalReactionBochner S G hF (parabolicValSlice S u)) := by rw [hpde]
    apply MeasureTheory.Lp.ext
    let rhsS := -parabolicDx4Slice S u + b • parabolicDx1Slice S u + a • parabolicValSlice S u
    let rhs' := -parabolicDx4Slice (S - t₀) u' + b • parabolicDx1Slice (S - t₀) u' +
      a • parabolicValSlice (S - t₀) u'
    filter_upwards [hdt_ae, hqmp.ae (haeS.filter_mono (ae_mono hle)),
      MeasureTheory.Lp.coeFn_add rhs'
        (nonlocalReactionBochner (S - t₀) G hF (parabolicValSlice (S - t₀) u')),
      coeFn_linearComb_bochner_ae a b (parabolicValSlice (S - t₀) u')
        (parabolicDx4Slice (S - t₀) u') (parabolicDx1Slice (S - t₀) u'),
      coeFn_nonlocalReactionBochner_ae (S - t₀) G hF (parabolicValSlice (S - t₀) u'),
      hqmp.ae ((MeasureTheory.Lp.coeFn_add rhsS
        (nonlocalReactionBochner S G hF (parabolicValSlice S u))).filter_mono (ae_mono hle)),
      hqmp.ae ((coeFn_linearComb_bochner_ae a b (parabolicValSlice S u) (parabolicDx4Slice S u)
          (parabolicDx1Slice S u)).filter_mono (ae_mono hle)),
      hqmp.ae ((coeFn_nonlocalReactionBochner_ae S G hF (parabolicValSlice S u)).filter_mono
          (ae_mono hle)),
      hval_ae, hdx4_ae, hdx1_ae]
      with s hdt hS_eq ha1 hl1 hc1 ha2 hl2 hc2 hvs h4s h1s
    rw [hdt, hS_eq, ha1, Pi.add_apply, hl1, hc1, ha2, Pi.add_apply, hl2, hc2, hvs, h4s, h1s]
  · rw [hasInitialCondition_def]
    rw [parabolicTrace_shiftParabolicW142 ht₀ hlt u ⟨le_rfl, (sub_pos.mpr hlt).le⟩, add_zero]
    exact hmid

private lemma bochner_eq_of_restrict_and_shift {t₀ S : ℝ} (ht₀ : 0 < t₀) (hlt : t₀ < S)
    {U V : BochnerTimeL2 S}
    (hres : restrictBochnerTimeL2 hlt.le U = restrictBochnerTimeL2 hlt.le V)
    (hsh : shiftBochnerTimeL2 ht₀.le hlt U = shiftBochnerTimeL2 ht₀.le hlt V) :
    U = V := by
  apply MeasureTheory.Lp.ext
  have hae_res : (⇑U) =ᵐ[timeMeasure t₀] ⇑V := by
    have h1 := coeFn_restrictBochnerTimeL2_ae hlt.le U
    have h2 := coeFn_restrictBochnerTimeL2_ae hlt.le V
    have h12 : (restrictBochnerTimeL2 hlt.le U : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[
        timeMeasure t₀] ⇑(restrictBochnerTimeL2 hlt.le V) := by rw [hres]
    exact h1.symm.trans (h12.trans h2)
  have hae_sh : (⇑U) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioc t₀ S)] ⇑V := by
    have hpre : (fun t : ℝ ↦ t - t₀) ⁻¹' Set.Ioc 0 (S - t₀) = Set.Ioc t₀ S := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hmp : MeasurePreserving (fun t : ℝ ↦ t - t₀)
        ((volume : Measure ℝ).restrict (Set.Ioc t₀ S)) (timeMeasure (S - t₀)) := by
      have hm := (measurePreserving_sub_right (volume : Measure ℝ) t₀).restrict_preimage
        (s := Set.Ioc 0 (S - t₀)) measurableSet_Ioc
      rwa [hpre] at hm
    have h1 := coeFn_shiftBochnerTimeL2_ae ht₀.le hlt U
    have h2 := coeFn_shiftBochnerTimeL2_ae ht₀.le hlt V
    have h12 : (shiftBochnerTimeL2 ht₀.le hlt U : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[
        timeMeasure (S - t₀)] ⇑(shiftBochnerTimeL2 ht₀.le hlt V) := by rw [hsh]
    have hshift_ae : (fun s : ℝ ↦ U (t₀ + s)) =ᵐ[timeMeasure (S - t₀)]
        fun s : ℝ ↦ V (t₀ + s) := h1.symm.trans (h12.trans h2)
    filter_upwards [hmp.quasiMeasurePreserving.ae hshift_ae] with t ht
    simpa only [add_sub_cancel] using ht
  exact ae_split_timeMeasure ht₀.le hlt.le hae_res hae_sh

/-- Two elements of `ParabolicW142 S` with equal restriction to `[0, t₀]` and equal shift to
`[0, S - t₀]` are equal on `[0, S]`. -/
theorem eq_of_restrict_and_shift {t₀ S : ℝ} (ht₀ : 0 < t₀) (hlt : t₀ < S)
    {u v : ParabolicW142 S}
    (hres : restrictParabolicW142 ht₀ hlt.le u = restrictParabolicW142 ht₀ hlt.le v)
    (hsh : shiftParabolicW142 ht₀.le hlt u = shiftParabolicW142 ht₀.le hlt v) :
    u = v := by
  have hres_val := congrArg (parabolicValSlice t₀) hres
  have hres_dx4 := congrArg (parabolicDx4Slice t₀) hres
  have hres_dt := congrArg (parabolicDtSlice t₀) hres
  rw [parabolicValSlice_restrictParabolicW142, parabolicValSlice_restrictParabolicW142] at hres_val
  rw [parabolicDx4Slice_restrictParabolicW142, parabolicDx4Slice_restrictParabolicW142] at hres_dx4
  rw [parabolicDtSlice_restrictParabolicW142, parabolicDtSlice_restrictParabolicW142] at hres_dt
  have hsh_val := congrArg (parabolicValSlice (S - t₀)) hsh
  have hsh_dx4 := congrArg (parabolicDx4Slice (S - t₀)) hsh
  have hsh_dt := congrArg (parabolicDtSlice (S - t₀)) hsh
  unfold shiftParabolicW142 at hsh_val hsh_dx4 hsh_dt
  rw [parabolicValSlice_parabolicW142OfBochner,
    parabolicValSlice_parabolicW142OfBochner] at hsh_val
  rw [parabolicDx4Slice_parabolicW142OfBochner,
    parabolicDx4Slice_parabolicW142OfBochner] at hsh_dx4
  rw [parabolicDtSlice_parabolicW142OfBochner,
    parabolicDtSlice_parabolicW142OfBochner] at hsh_dt
  apply ParabolicW142.ext
  · apply (bochnerSpaceTimeEquiv S).symm.injective
    rw [← parabolicValSlice_def, ← parabolicValSlice_def]
    exact bochner_eq_of_restrict_and_shift ht₀ hlt hres_val hsh_val
  · apply (bochnerSpaceTimeEquiv S).symm.injective
    rw [← parabolicDx4Slice_def, ← parabolicDx4Slice_def]
    exact bochner_eq_of_restrict_and_shift ht₀ hlt hres_dx4 hsh_dx4
  · apply (bochnerSpaceTimeEquiv S).symm.injective
    rw [← parabolicDtSlice_def, ← parabolicDtSlice_def]
    exact bochner_eq_of_restrict_and_shift ht₀ hlt hres_dt hsh_dt

/-! ### Section 4: Arbitrary-horizon existence and uniqueness -/

private lemma exists_unique_isBiLaplacianSolution_nat_step {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a)
    (b : ℝ) {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4} (hG : KernelAssumptions G)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (hqlt : contractionConst G l T a b < 1) :
    ∀ n : ℕ, ∀ (u₀ : SpaceH4) {S : ℝ} (hS : 0 < S), S ≤ ((n : ℝ) + 1) * T →
      ∃! w : ParabolicW142 S, IsBiLaplacianSolution hS a b G hF u₀ w := by
  intro n
  induction n with
  | zero =>
      intro u₀ S hS hST
      simp only [Nat.cast_zero, zero_add, one_mul] at hST
      have hqS : contractionConst G l S a b < 1 :=
        (contractionConst_le_of_le G hF.l_pos.le ha b hS.le hST).trans_lt hqlt
      exact (theorem_1_3_contraction_and_wellPosedness hS ha b hG hF u₀ hqS).2.1
  | succ n ih =>
      intro u₀ S hS hST
      by_cases hST_le : S ≤ T
      · have hqS : contractionConst G l S a b < 1 :=
          (contractionConst_le_of_le G hF.l_pos.le ha b hS.le hST_le).trans_lt hqlt
        exact (theorem_1_3_contraction_and_wellPosedness hS ha b hG hF u₀ hqS).2.1
      · have hTS : T < S := lt_of_not_ge hST_le
        have hsub : 0 < S - T := sub_pos.mpr hTS
        have hsub_le : S - T ≤ ((n : ℝ) + 1) * T := by
          push_cast at hST ⊢; linarith
        obtain ⟨w₁, hw₁, hw₁_uniq⟩ :=
          (theorem_1_3_contraction_and_wellPosedness hT ha b hG hF u₀ hqlt).2.1
        let u_mid : SpaceH4 := traceH4 hw₁ ha ⟨hT.le, le_rfl⟩
        have hmid_eq : parabolicTrace T hT w₁ T = h4ValueLp u_mid :=
          (h4ValueLp_traceH4 hw₁ ha ⟨hT.le, le_rfl⟩).symm
        obtain ⟨w₂, hw₂, hw₂_uniq⟩ := ih u_mid hsub hsub_le
        have hw₂_init : parabolicTrace (S - T) hsub w₂ 0 = h4ValueLp u_mid :=
          (hasInitialCondition_def hsub w₂ (h4ValueLp u_mid)).mp hw₂.init_eq
        let w_glue := glueParabolicW142 hT hsub w₁ w₂ (hmid_eq.trans hw₂_init.symm)
        have hglue_sol : IsBiLaplacianSolution (add_pos hT hsub) a b G hF u₀ w_glue :=
          isBiLaplacianSolution_glueParabolicW142 hT hsub b hw₁ hmid_eq hw₂
        let w : ParabolicW142 S :=
          restrictParabolicW142 hS (by linarith : S ≤ T + (S - T)) w_glue
        have hw_sol : IsBiLaplacianSolution hS a b G hF u₀ w :=
          IsBiLaplacianSolution.restrict hS (by linarith : S ≤ T + (S - T)) hglue_sol
        refine ⟨w, hw_sol, fun v hv ↦ ?_⟩
        have hv1 : restrictParabolicW142 hT hTS.le v = w₁ :=
          hw₁_uniq _ (hv.restrict hT hTS.le)
        have hw1' : restrictParabolicW142 hT hTS.le w = w₁ :=
          hw₁_uniq _ (hw_sol.restrict hT hTS.le)
        have hv_mid : parabolicTrace S hS v T = h4ValueLp u_mid := by
          rw [← parabolicTrace_restrictParabolicW142 hT hTS.le v ⟨hT.le, le_rfl⟩, hv1, hmid_eq]
        have hw_mid : parabolicTrace S hS w T = h4ValueLp u_mid := by
          rw [← parabolicTrace_restrictParabolicW142 hT hTS.le w ⟨hT.le, le_rfl⟩, hw1', hmid_eq]
        have hv2 : shiftParabolicW142 hT.le hTS v = w₂ :=
          hw₂_uniq _ (isBiLaplacianSolution_shiftParabolicW142 hT.le hTS b hv hv_mid)
        have hw2' : shiftParabolicW142 hT.le hTS w = w₂ :=
          hw₂_uniq _ (isBiLaplacianSolution_shiftParabolicW142 hT.le hTS b hw_sol hw_mid)
        exact eq_of_restrict_and_shift hT hTS (hv1.trans hw1'.symm) (hv2.trans hw2'.symm)

/-- Under the contraction hypotheses of Theorem 1.3 (`contractionConst G l T a b < 1`), problem
`(1.1)`–`(1.2)` admits a unique solution in `W^{1,(4,2)}(ℝ × [0, S])` for every finite horizon
`S > 0`. -/
theorem exists_unique_isBiLaplacianSolution_of_pos {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (b : ℝ)
    {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4} (hG : KernelAssumptions G)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (hqlt : contractionConst G l T a b < 1) {S : ℝ} (hS : 0 < S) :
    ∃! w : ParabolicW142 S, IsBiLaplacianSolution hS a b G hF u₀ w := by
  let n : ℕ := ⌊S / T⌋₊
  have hlt : S / T < (n : ℝ) + 1 := Nat.lt_floor_add_one (S / T)
  have hle : S ≤ ((n : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hlt |>.le
  exact exists_unique_isBiLaplacianSolution_nat_step hT ha b hG hF hqlt n u₀ hS hle

end Papers.arxiv_2503_06811
