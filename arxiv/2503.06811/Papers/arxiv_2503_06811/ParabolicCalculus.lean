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

public import Papers.arxiv_2503_06811.ReactionDuhamel
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Spatial Parabolic Calculus, Fourier Multiplier Laws, and Drift Derivative `∂_x u`

This module establishes the Bochner time-slice projections, the fourth-order spatial Fourier
multiplier law, and the first-order spatial weak derivative `∂_x u` on `W^{1,(4,2)}(ℝ × [0, T])`
(`ParabolicW142 T`) for the bi-Laplacian reaction-diffusion equation `(1.1)` (`\label{h}`) in
Efendiev and Vougalter (`arXiv:2503.06811`):

1. **Bochner time-slice projections**: `parabolicValSlice`, `parabolicDx4Slice`, and
   `parabolicDtSlice` mapping `ParabolicW142 T` into `L²((0, T]; L²(ℝ))`.
2. **Spatial fourth-derivative Fourier multiplier law**:
   * `ae_fourier_parabolicDx4Slice`: for `u ∈ W^{1,(4,2)}(ℝ × [0, T])`, for a.e. `t ∈ (0, T]`,
     `Φ_B(∂_x^4 u(·, t))(p) = p⁴ Φ_B(u(·, t))(p)` almost everywhere on `ℝ`.
3. **First spatial weak derivative `∂_x u`**:
   * `parabolicDx1Slice` and `parabolicDx1`: the first spatial weak derivative operator
     `∂_x u ∈ L²(ℝ × (0, T])`, its Fourier multiplier identity
     `Φ_B(∂_x u(·, t))(p) = i p Φ_B(u(·, t))(p)` (`ae_fourier_parabolicDx1Slice`), distributional
     weak derivative identity (`hasWeakDx1_parabolicDx1`), and interpolation norm bounds
     `‖∂_x u‖_{L²}² ≤ ‖u‖_{L²}² + ‖∂_x^4 u‖_{L²}²` (`\label{bupt12}`, `main.tex:694-706`,
     `966-976`).

## Source correspondence

* `main.tex`:
  * `\label{h}`: `parabolicDx1`, `hasWeakDx1_parabolicDx1`
  * `\label{d2udx2l2}`, `\label{up2t12}`: `ae_fourier_parabolicDx4Slice`
  * `\label{bupt12}` & lines 966–976: `ae_fourier_parabolicDx1Slice`,
    `norm_parabolicDx1Slice_sq_le_ae`, `norm_parabolicDx1_sq_le`
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace Papers.arxiv_2503_06811

/-! ### Section 1: Bochner time-slice projections -/

/-- Bochner `L²((0, T]; L²(ℝ))` slice curve of `u.val` for `u : ParabolicW142 T`. -/
def parabolicValSlice (T : ℝ) (u : ParabolicW142 T) : BochnerTimeL2 T :=
  (bochnerSpaceTimeEquiv T).symm u.val

/-- Bochner `L²((0, T]; L²(ℝ))` slice curve of `u.dx4` for `u : ParabolicW142 T`. -/
def parabolicDx4Slice (T : ℝ) (u : ParabolicW142 T) : BochnerTimeL2 T :=
  (bochnerSpaceTimeEquiv T).symm u.dx4

/-- Bochner `L²((0, T]; L²(ℝ))` slice curve of `u.dt` for `u : ParabolicW142 T`. -/
def parabolicDtSlice (T : ℝ) (u : ParabolicW142 T) : BochnerTimeL2 T :=
  (bochnerSpaceTimeEquiv T).symm u.dt

theorem parabolicValSlice_def (T : ℝ) (u : ParabolicW142 T) :
    parabolicValSlice T u = (bochnerSpaceTimeEquiv T).symm u.val := by
  unfold parabolicValSlice; rfl

theorem parabolicDx4Slice_def (T : ℝ) (u : ParabolicW142 T) :
    parabolicDx4Slice T u = (bochnerSpaceTimeEquiv T).symm u.dx4 := by
  unfold parabolicDx4Slice; rfl

theorem parabolicDtSlice_def (T : ℝ) (u : ParabolicW142 T) :
    parabolicDtSlice T u = (bochnerSpaceTimeEquiv T).symm u.dt := by
  unfold parabolicDtSlice; rfl

@[simp]
theorem bochnerSpaceTimeEquiv_parabolicValSlice (T : ℝ) (u : ParabolicW142 T) :
    bochnerSpaceTimeEquiv T (parabolicValSlice T u) = u.val :=
  (bochnerSpaceTimeEquiv T).apply_symm_apply u.val

@[simp]
theorem bochnerSpaceTimeEquiv_parabolicDx4Slice (T : ℝ) (u : ParabolicW142 T) :
    bochnerSpaceTimeEquiv T (parabolicDx4Slice T u) = u.dx4 :=
  (bochnerSpaceTimeEquiv T).apply_symm_apply u.dx4

@[simp]
theorem bochnerSpaceTimeEquiv_parabolicDtSlice (T : ℝ) (u : ParabolicW142 T) :
    bochnerSpaceTimeEquiv T (parabolicDtSlice T u) = u.dt :=
  (bochnerSpaceTimeEquiv T).apply_symm_apply u.dt

@[simp]
theorem norm_parabolicValSlice (T : ℝ) (u : ParabolicW142 T) :
    ‖parabolicValSlice T u‖ = ‖u.val‖ :=
  (bochnerSpaceTimeEquiv T).symm.norm_map u.val

@[simp]
theorem norm_parabolicDx4Slice (T : ℝ) (u : ParabolicW142 T) :
    ‖parabolicDx4Slice T u‖ = ‖u.dx4‖ :=
  (bochnerSpaceTimeEquiv T).symm.norm_map u.dx4

@[simp]
theorem norm_parabolicDtSlice (T : ℝ) (u : ParabolicW142 T) :
    ‖parabolicDtSlice T u‖ = ‖u.dt‖ :=
  (bochnerSpaceTimeEquiv T).symm.norm_map u.dt

@[simp]
theorem parabolicValSlice_zero (T : ℝ) : parabolicValSlice T 0 = 0 := by
  simp [parabolicValSlice]

@[simp]
theorem parabolicValSlice_add (T : ℝ) (u v : ParabolicW142 T) :
    parabolicValSlice T (u + v) = parabolicValSlice T u + parabolicValSlice T v := by
  simp [parabolicValSlice, map_add]

@[simp]
theorem parabolicValSlice_sub (T : ℝ) (u v : ParabolicW142 T) :
    parabolicValSlice T (u - v) = parabolicValSlice T u - parabolicValSlice T v := by
  change (bochnerSpaceTimeEquiv T).symm (u.val + -v.val) = _
  rw [map_add, map_neg, sub_eq_add_neg]; rfl

@[simp]
theorem parabolicValSlice_smul (T : ℝ) (c : ℝ) (u : ParabolicW142 T) :
    parabolicValSlice T (c • u) = c • parabolicValSlice T u := by
  simp [parabolicValSlice, map_smul]

@[simp]
theorem parabolicDx4Slice_zero (T : ℝ) : parabolicDx4Slice T 0 = 0 := by
  simp [parabolicDx4Slice]

@[simp]
theorem parabolicDx4Slice_add (T : ℝ) (u v : ParabolicW142 T) :
    parabolicDx4Slice T (u + v) = parabolicDx4Slice T u + parabolicDx4Slice T v := by
  simp [parabolicDx4Slice, map_add]

@[simp]
theorem parabolicDx4Slice_sub (T : ℝ) (u v : ParabolicW142 T) :
    parabolicDx4Slice T (u - v) = parabolicDx4Slice T u - parabolicDx4Slice T v := by
  change (bochnerSpaceTimeEquiv T).symm (u.dx4 + -v.dx4) = _
  rw [map_add, map_neg, sub_eq_add_neg]; rfl

@[simp]
theorem parabolicDx4Slice_smul (T : ℝ) (c : ℝ) (u : ParabolicW142 T) :
    parabolicDx4Slice T (c • u) = c • parabolicDx4Slice T u := by
  simp [parabolicDx4Slice, map_smul]

@[simp]
theorem parabolicDtSlice_zero (T : ℝ) : parabolicDtSlice T 0 = 0 := by
  simp [parabolicDtSlice]

@[simp]
theorem parabolicDtSlice_add (T : ℝ) (u v : ParabolicW142 T) :
    parabolicDtSlice T (u + v) = parabolicDtSlice T u + parabolicDtSlice T v := by
  simp [parabolicDtSlice, map_add]

@[simp]
theorem parabolicDtSlice_sub (T : ℝ) (u v : ParabolicW142 T) :
    parabolicDtSlice T (u - v) = parabolicDtSlice T u - parabolicDtSlice T v := by
  change (bochnerSpaceTimeEquiv T).symm (u.dt + -v.dt) = _
  rw [map_add, map_neg, sub_eq_add_neg]; rfl

@[simp]
theorem parabolicDtSlice_smul (T : ℝ) (c : ℝ) (u : ParabolicW142 T) :
    parabolicDtSlice T (c • u) = c • parabolicDtSlice T u := by
  simp [parabolicDtSlice, map_smul]

/-! ### Section 2: Spatial Fourier multiplier laws and first spatial derivative `∂_x u` -/

private lemma integrableOn_Ioo_of_bochnerTimeL2 (T : ℝ) (U : BochnerTimeL2 T) :
    IntegrableOn (⇑U) (Set.Ioo 0 T) (volume : Measure ℝ) := by
  let g : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) := ⇑U
  have hfin : IsFiniteMeasure (timeMeasure T) :=
    ⟨by rw [timeMeasure_eq_restrict_Ioo]; simp [Real.volume_Ioo]⟩
  have hint : Integrable g (timeMeasure T) :=
    (MeasureTheory.Lp.memLp U).integrable (by norm_num)
  rwa [timeMeasure_eq_restrict_Ioo T] at hint

private lemma integrable_mul_of_integrableOn_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Set.Ioo 0 T) volume)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Set.Ioo 0 T) :
    Integrable (fun t : ℝ ↦ η t • f t) (volume : Measure ℝ) := by
  obtain ⟨M, hM⟩ := hηc.exists_bound_of_continuous hη.continuous
  have hon : IntegrableOn (fun t : ℝ ↦ η t • f t) (Set.Ioo 0 T) volume := by
    refine (hf.norm.const_mul M).mono'
      (hη.continuous.aestronglyMeasurable.restrict.smul hf.aestronglyMeasurable)
      (.of_forall fun t ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)
  have hind : Integrable ((Set.Ioo 0 T).indicator fun t : ℝ ↦ η t • f t) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hon
  refine hind.congr (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioo 0 T
  · simp [ht]
  · have hη0 : η t = 0 := by
      by_contra hne
      exact ht (hηs (subset_tsupport η hne))
    simp [ht, hη0]

private lemma tensorTest_contDiff {ψ η : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ ψ z.1 * η z.2) :=
  (hψ.comp contDiff_fst).mul (hη.comp contDiff_snd)

private lemma tensorTest_hasCompactSupport {ψ η : ℝ → ℝ} (hψc : HasCompactSupport ψ)
    (hηc : HasCompactSupport η) :
    HasCompactSupport (fun z : ℝ × ℝ ↦ ψ z.1 * η z.2) := by
  refine HasCompactSupport.of_support_subset_isCompact (hψc.isCompact.prod hηc.isCompact) ?_
  intro z hz
  exact ⟨subset_tsupport ψ (left_ne_zero_of_mul hz),
    subset_tsupport η (right_ne_zero_of_mul hz)⟩

private lemma tensorTest_tsupport_subset {T : ℝ} (ψ : ℝ → ℝ) {η : ℝ → ℝ}
    (hηs : tsupport η ⊆ Set.Ioo 0 T) :
    tsupport (fun z : ℝ × ℝ ↦ ψ z.1 * η z.2) ⊆ Set.univ ×ˢ Set.Ioo 0 T := by
  have hsub : Function.support (fun z : ℝ × ℝ ↦ ψ z.1 * η z.2) ⊆
      Set.univ ×ˢ tsupport η := fun z hz ↦
    ⟨trivial, subset_tsupport η (right_ne_zero_of_mul hz)⟩
  exact (closure_minimal hsub (isClosed_univ.prod (isClosed_tsupport η))).trans
    (Set.prod_mono Subset.rfl hηs)

private def schwartzIterDeriv4 : 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) :=
  (SchwartzMap.derivCLM ℝ ℝ).comp
    ((SchwartzMap.derivCLM ℝ ℝ).comp
      ((SchwartzMap.derivCLM ℝ ℝ).comp (SchwartzMap.derivCLM ℝ ℝ)))

private lemma schwartzIterDeriv4_apply (φ : 𝓢(ℝ, ℝ)) :
    (schwartzIterDeriv4 φ : ℝ → ℝ) = iteratedDeriv 4 (φ : ℝ → ℝ) := by
  ext x
  change ((SchwartzMap.derivCLM ℝ ℝ) ((SchwartzMap.derivCLM ℝ ℝ)
    ((SchwartzMap.derivCLM ℝ ℝ) ((SchwartzMap.derivCLM ℝ ℝ) φ)))) x =
      iteratedDeriv 4 (φ : ℝ → ℝ) x
  have h1 : ⇑((SchwartzMap.derivCLM ℝ ℝ) φ) = deriv ⇑φ :=
    funext (SchwartzMap.derivCLM_apply ℝ φ)
  have h2 : ⇑((SchwartzMap.derivCLM ℝ ℝ) ((SchwartzMap.derivCLM ℝ ℝ) φ)) = deriv (deriv ⇑φ) :=
    (funext (SchwartzMap.derivCLM_apply ℝ _)).trans (congrArg deriv h1)
  have h3 : ⇑((SchwartzMap.derivCLM ℝ ℝ) ((SchwartzMap.derivCLM ℝ ℝ)
      ((SchwartzMap.derivCLM ℝ ℝ) φ))) = deriv (deriv (deriv ⇑φ)) :=
    (funext (SchwartzMap.derivCLM_apply ℝ _)).trans (congrArg deriv h2)
  rw [SchwartzMap.derivCLM_apply ℝ, h3]
  simp [iteratedDeriv_succ, iteratedDeriv_zero]

private lemma memLp_eta_timeMeasure (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) : MemLp η 2 (timeMeasure T) := by
  let ηS : 𝓢(ℝ, ℝ) := hηc.toSchwartzMap hη
  have heq : (ηS : ℝ → ℝ) = η := funext (HasCompactSupport.toSchwartzMap_toFun hηc hη)
  rw [← heq]
  exact (ηS.memLp 2 volume).restrict (Set.Ioc 0 T)

private lemma integral_bochner_mul_schwartz_tensor (T : ℝ) (U : BochnerTimeL2 T)
    (φ : 𝓢(ℝ, ℝ)) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Set.Ioo 0 T) :
    ∫ z, bochnerSpaceTimeEquiv T U z * (φ z.1 * η z.2) ∂spaceTimeMeasure T =
      ∫ t : ℝ, η t * ⟪φ.toLp 2, U t⟫_ℝ := by
  have hprod : MemLp (fun z : ℝ × ℝ ↦ φ z.1 * η z.2) 2 (spaceTimeMeasure T) := by
    rw [spaceTimeMeasure_def]
    exact (φ.memLp 2 volume).mul_prod (memLp_eta_timeMeasure T hη hηc)
  rw [integral_bochnerSpaceTimeEquiv_mul T U hprod, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have hinner_t : ∫ x : ℝ, U t x * (φ x * η t) = η t * ⟪φ.toLp 2, U t⟫_ℝ := by
    have hmul : (fun x : ℝ ↦ U t x * (φ x * η t)) = fun x : ℝ ↦ η t * (φ x * U t x) := by
      ext x; ring
    rw [hmul, integral_const_mul, MeasureTheory.L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 volume] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  by_cases ht : t ∈ Set.Ioc 0 T
  · rw [Set.indicator_of_mem ht, hinner_t]
  · have hη0 : η t = 0 := by
      by_contra hne
      exact ht (Ioo_subset_Ioc_self (hηs (subset_tsupport η hne)))
    simp [Set.indicator_of_notMem ht, hη0]

private lemma fourier_fourth_eq_of_forall_schwartz_compact
    {f₀ f₄ : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)}
    (hpair : ∀ φ : 𝓢(ℝ, ℝ), HasCompactSupport (φ : ℝ → ℝ) →
      ⟪(schwartzIterDeriv4 φ).toLp 2, f₀⟫_ℝ = ⟪φ.toLp 2, f₄⟫_ℝ) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp f₄ p = (p : ℂ) ^ 4 * realFourierLp f₀ p := by
  have hschwartz_real : ∀ φ : 𝓢(ℝ, ℝ),
      ⟪(schwartzIterDeriv4 φ).toLp 2, f₀⟫_ℝ = ⟪φ.toLp 2, f₄⟫_ℝ := by
    let P : Set 𝓢(ℝ, ℝ) :=
      {φ : 𝓢(ℝ, ℝ) | ⟪(schwartzIterDeriv4 φ).toLp 2, f₀⟫_ℝ = ⟪φ.toLp 2, f₄⟫_ℝ}
    have hclosed : IsClosed P :=
      isClosed_eq
        (continuous_inner.comp
          (((SchwartzMap.toLpCLM ℝ ℝ 2 volume).comp schwartzIterDeriv4).continuous.prodMk
            continuous_const))
        (continuous_inner.comp
          ((SchwartzMap.toLpCLM ℝ ℝ 2 volume).continuous.prodMk continuous_const))
    have hsub : {φ : 𝓢(ℝ, ℝ) | HasCompactSupport (φ : ℝ → ℝ)} ⊆ P :=
      fun φ hφc ↦ hpair φ hφc
    intro φ
    exact closure_minimal hsub hclosed (SchwartzMap.dense_hasCompactSupport φ)
  let d : ℝ → ℂ := fun p ↦ (p : ℂ) ^ 4 * realFourierLp f₀ p - realFourierLp f₄ p
  have hint_mul_d : ∀ φ : 𝓢(ℝ, ℝ),
      Integrable (fun p : ℝ ↦
        starRingEnd ℂ (MeasureTheory.bochnerFourier (fun x ↦ (φ x : ℂ)) p) * d p) volume ∧
      ∫ p : ℝ, starRingEnd ℂ (MeasureTheory.bochnerFourier (fun x ↦ (φ x : ℂ)) p) * d p = 0 := by
    intro φ
    have hiter_eq : ∀ i : ℕ, iteratedDeriv i (φ : ℝ → ℝ) =
        (((SchwartzMap.derivCLM ℝ ℝ)^[i] φ) : ℝ → ℝ) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
          ext x
          rw [iteratedDeriv_succ, Function.iterate_succ', Function.comp_apply,
            SchwartzMap.derivCLM_apply, ih]
    let wφ : SpaceH4 := h4OfContDiff φ (φ.smooth'.of_le (by decide)) fun i _ ↦ by
      rw [hiter_eq i]
      exact ((SchwartzMap.derivCLM ℝ ℝ)^[i] φ).memLp 2 volume
    have hw0 : h4ValueLp wφ = φ.toLp 2 :=
      MeasureTheory.Lp.ext ((coeFn_h4ValueLp_h4OfContDiff_ae _ _ _).trans
        (φ.coeFn_toLp 2 volume).symm)
    have hw4 : h4FourthDerivLp wφ = (schwartzIterDeriv4 φ).toLp 2 := by
      apply MeasureTheory.Lp.ext
      filter_upwards [coeFn_h4FourthDerivLp_h4OfContDiff_ae _ _ _,
        (schwartzIterDeriv4 φ).coeFn_toLp 2 volume] with x hx1 hx2
      rw [hx1, hx2, schwartzIterDeriv4_apply φ]
    have hfour_φ : (realFourierLp (h4ValueLp wφ) : ℝ → ℂ) =ᵐ[volume]
        MeasureTheory.bochnerFourier (fun x ↦ (φ x : ℂ)) := by
      rw [realFourierLp_def, hw0]
      have hφ_lp : φ.toLp 2 = (φ.memLp 2 volume).toLp (φ : ℝ → ℝ) :=
        MeasureTheory.Lp.ext ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
      rw [hφ_lp]
      exact ae_eq_paperFourierLp_realToComplexLp_of_integrable φ.integrable (φ.memLp 2 volume)
    have hfour_d4 : (realFourierLp (h4FourthDerivLp wφ) : ℝ → ℂ) =ᵐ[volume]
        fun p ↦ (p : ℂ) ^ 4 * MeasureTheory.bochnerFourier (fun x ↦ (φ x : ℂ)) p := by
      rw [realFourierLp_eq_bochnerPlancherel]
      filter_upwards [bochnerFourier_h4FourthDerivLp_ae wφ,
        (realFourierLp_eq_bochnerPlancherel (h4ValueLp wφ) ▸ hfour_φ)] with p hp1 hp2
      exact hp1.trans (congrArg ((p : ℂ) ^ 4 * ·) hp2)
    have hreal_to_c : ∀ g h : MeasureTheory.Lp ℝ 2 volume,
        ⟪realToComplexLp g, realToComplexLp h⟫_ℂ = (⟪g, h⟫_ℝ : ℂ) := by
      intro g h
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← Complex.ofRealCLM_apply,
        ← Complex.ofRealCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner g h)]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_realToComplexLp g, coeFn_realToComplexLp h] with x hxg hxh
      rw [hxg, hxh, Complex.ofRealCLM_apply, RCLike.inner_apply, RCLike.inner_apply,
        Complex.conj_ofReal, conj_trivial, Complex.ofReal_mul]
    have hpl0 : ⟪realFourierLp (h4FourthDerivLp wφ), realFourierLp f₀⟫_ℂ =
        (⟪h4FourthDerivLp wφ, f₀⟫_ℝ : ℂ) := by
      rw [realFourierLp_def, realFourierLp_def, paperFourierLp.inner_map_map, hreal_to_c]
    have hpl4 : ⟪realFourierLp (h4ValueLp wφ), realFourierLp f₄⟫_ℂ =
        (⟪h4ValueLp wφ, f₄⟫_ℝ : ℂ) := by
      rw [realFourierLp_def, realFourierLp_def, paperFourierLp.inner_map_map, hreal_to_c]
    have heq_c : ⟪realFourierLp (h4FourthDerivLp wφ), realFourierLp f₀⟫_ℂ =
        ⟪realFourierLp (h4ValueLp wφ), realFourierLp f₄⟫_ℂ := by
      rw [hpl0, hpl4, hw4, hw0, hschwartz_real φ]
    have hint1 : Integrable (fun p : ℝ ↦
        starRingEnd ℂ (MeasureTheory.bochnerFourier (fun x ↦ (φ x : ℂ)) p) *
          ((p : ℂ) ^ 4 * realFourierLp f₀ p)) volume := by
      refine (MeasureTheory.L2.integrable_inner (realFourierLp (h4FourthDerivLp wφ))
        (realFourierLp f₀)).congr ?_
      filter_upwards [hfour_d4] with p hp
      rw [RCLike.inner_apply, hp, map_mul, map_pow, Complex.conj_ofReal]
      ring
    have hint2 : Integrable (fun p : ℝ ↦
        starRingEnd ℂ (MeasureTheory.bochnerFourier (fun x ↦ (φ x : ℂ)) p) *
          realFourierLp f₄ p) volume := by
      refine (MeasureTheory.L2.integrable_inner (realFourierLp (h4ValueLp wφ))
        (realFourierLp f₄)).congr ?_
      filter_upwards [hfour_φ] with p hp
      rw [RCLike.inner_apply, hp, mul_comm]
    have hL : ⟪realFourierLp (h4FourthDerivLp wφ), realFourierLp f₀⟫_ℂ =
        ∫ p : ℝ, starRingEnd ℂ (MeasureTheory.bochnerFourier (fun x ↦ (φ x : ℂ)) p) *
          ((p : ℂ) ^ 4 * realFourierLp f₀ p) := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hfour_d4] with p hp
      rw [RCLike.inner_apply, hp, map_mul, map_pow, Complex.conj_ofReal]
      ring
    have hR : ⟪realFourierLp (h4ValueLp wφ), realFourierLp f₄⟫_ℂ =
        ∫ p : ℝ, starRingEnd ℂ (MeasureTheory.bochnerFourier (fun x ↦ (φ x : ℂ)) p) *
          realFourierLp f₄ p := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hfour_φ] with p hp
      rw [RCLike.inner_apply, hp, mul_comm]
    have hsub_eq : (fun p : ℝ ↦
          starRingEnd ℂ (MeasureTheory.bochnerFourier (fun x ↦ (φ x : ℂ)) p) * d p) =
        fun p : ℝ ↦
          starRingEnd ℂ (MeasureTheory.bochnerFourier (fun x ↦ (φ x : ℂ)) p) *
            ((p : ℂ) ^ 4 * realFourierLp f₀ p) -
          starRingEnd ℂ (MeasureTheory.bochnerFourier (fun x ↦ (φ x : ℂ)) p) *
            realFourierLp f₄ p := by
      ext p; dsimp only [d]; rw [mul_sub]
    refine ⟨hsub_eq ▸ hint1.sub hint2, ?_⟩
    rw [hsub_eq, integral_sub hint1 hint2, ← hL, ← hR, heq_c, sub_self]
  have hfreq_complex : ∀ ψ : 𝓢(ℝ, ℂ),
      ∫ p : ℝ, starRingEnd ℂ (MeasureTheory.bochnerFourier (ψ : ℝ → ℂ) p) * d p = 0 := by
    intro ψ
    let ψre : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM Complex.reCLM ψ
    let ψim : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM Complex.imCLM ψ
    have hψ_split : ∀ p : ℝ, MeasureTheory.bochnerFourier (ψ : ℝ → ℂ) p =
        MeasureTheory.bochnerFourier (fun x ↦ (ψre x : ℂ)) p +
          Complex.I * MeasureTheory.bochnerFourier (fun x ↦ (ψim x : ℂ)) p := by
      intro p
      rw [MeasureTheory.bochnerFourier_def, MeasureTheory.bochnerFourier_def,
        MeasureTheory.bochnerFourier_def, Complex.real_smul, Complex.real_smul, Complex.real_smul]
      have h1 : Integrable (fun x : ℝ ↦ Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) •
          (ψre x : ℂ)) volume := by
        refine (Complex.ofRealCLM.integrable_comp ψre.integrable).norm.mono' (by fun_prop)
          (.of_forall fun x ↦ ?_)
        rw [smul_eq_mul, norm_mul, Complex.norm_exp, Complex.ofRealCLM_apply]
        have hr : (-(⟪x, p⟫_ℝ : ℂ) * Complex.I).re = 0 := by simp [RCLike.inner_apply]
        rw [hr, Real.exp_zero, one_mul]
      have h2 : Integrable (fun x : ℝ ↦ Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) •
          (ψim x : ℂ)) volume := by
        refine (Complex.ofRealCLM.integrable_comp ψim.integrable).norm.mono' (by fun_prop)
          (.of_forall fun x ↦ ?_)
        rw [smul_eq_mul, norm_mul, Complex.norm_exp, Complex.ofRealCLM_apply]
        have hr : (-(⟪x, p⟫_ℝ : ℂ) * Complex.I).re = 0 := by simp [RCLike.inner_apply]
        rw [hr, Real.exp_zero, one_mul]
      have hfun : (fun x : ℝ ↦ Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • (ψ x : ℂ)) =
          fun x : ℝ ↦ Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • (ψre x : ℂ) +
            Complex.I * (Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • (ψim x : ℂ)) := by
        ext x
        have hx : ψ x = (ψre x : ℂ) + Complex.I * (ψim x : ℂ) := by
          change ψ x = ((ψ x).re : ℂ) + Complex.I * ((ψ x).im : ℂ)
          rw [mul_comm Complex.I, Complex.re_add_im]
        rw [hx]
        simp only [smul_eq_mul]
        ring
      rw [hfun, integral_add h1 (h2.const_mul Complex.I), integral_const_mul]
      ring
    have hfun_p :
        (fun p : ℝ ↦ starRingEnd ℂ (MeasureTheory.bochnerFourier (ψ : ℝ → ℂ) p) * d p) =
        fun p : ℝ ↦
          starRingEnd ℂ (MeasureTheory.bochnerFourier (fun x ↦ (ψre x : ℂ)) p) * d p -
          Complex.I *
            (starRingEnd ℂ (MeasureTheory.bochnerFourier (fun x ↦ (ψim x : ℂ)) p) * d p) := by
      ext p
      rw [hψ_split p, map_add, map_mul, Complex.conj_I]
      ring
    rw [hfun_p, integral_sub (hint_mul_d ψre).1 ((hint_mul_d ψim).1.const_mul Complex.I),
      integral_const_mul, (hint_mul_d ψre).2, (hint_mul_d ψim).2, mul_zero, sub_zero]
  have hloc_d : LocallyIntegrable d volume := by
    have hl0 : LocallyIntegrable (realFourierLp f₀) volume :=
      (MeasureTheory.Lp.memLp (realFourierLp f₀)).locallyIntegrable (by norm_num)
    have hl4 : LocallyIntegrable (realFourierLp f₄) volume :=
      (MeasureTheory.Lp.memLp (realFourierLp f₄)).locallyIntegrable (by norm_num)
    have hl_p4 : LocallyIntegrable (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierLp f₀ p) volume := by
      rw [locallyIntegrable_iff]
      intro K hK
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
        (Complex.continuous_ofReal.pow 4).continuousOn
      have hon0 : IntegrableOn (realFourierLp f₀) K volume := hl0.integrableOn_isCompact hK
      refine (hon0.norm.const_mul C).mono'
        (((Complex.continuous_ofReal.pow 4).aestronglyMeasurable.restrict).mul
          hon0.aestronglyMeasurable) ?_
      rw [ae_restrict_iff' hK.measurableSet]
      exact .of_forall fun p hp ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC p hp) (norm_nonneg _)
    exact hl_p4.sub hl4
  have hae_d : ∀ᵐ (p : ℝ) ∂(volume : Measure ℝ), d p = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc_d fun θ hθ hθc ↦ ?_
    let c : ℝ := (2 * Real.pi) ^ ((1 : ℝ) / 2)
    let χ_fn : ℝ → ℂ := fun y ↦ (c : ℂ) * (θ (2 * Real.pi * y) : ℂ)
    have hχ_cd : ContDiff ℝ ∞ χ_fn :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (hθ.comp (contDiff_const.mul contDiff_id)))
    have hχ_supp : HasCompactSupport χ_fn := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hθc.isCompact.image (by fun_prop : Continuous fun p : ℝ ↦ (2 * Real.pi)⁻¹ * p)) ?_
      intro y hy
      have hθy : θ (2 * Real.pi * y) ≠ 0 := by
        intro hz
        apply hy
        simp [χ_fn, hz]
      refine ⟨2 * Real.pi * y, subset_tsupport θ hθy, ?_⟩
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [hpi]
    let χ : 𝓢(ℝ, ℂ) := hχ_supp.toSchwartzMap hχ_cd
    let ψ : 𝓢(ℝ, ℂ) := 𝓕⁻ χ
    have hboch_ψ : ∀ p : ℝ, MeasureTheory.bochnerFourier (ψ : ℝ → ℂ) p = (θ p : ℂ) := by
      intro p
      rw [MeasureTheory.bochnerFourier_eq_smul_fourier, ← SchwartzMap.fourier_coe ψ,
        FourierInvPair.fourier_fourierInv_eq χ]
      have hχ_val : (χ : ℝ → ℂ) ((2 * Real.pi)⁻¹ • p) = χ_fn ((2 * Real.pi)⁻¹ * p) := by
        rw [HasCompactSupport.toSchwartzMap_toFun hχ_supp hχ_cd, smul_eq_mul]
      rw [hχ_val]
      dsimp only [χ_fn, c]
      have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hmul_p : 2 * Real.pi * ((2 * Real.pi)⁻¹ * p) = p :=
        mul_inv_cancel_left₀ hpi_pos.ne' p
      have hfin : (-(Module.finrank ℝ ℝ : ℝ) / 2) = -(1 : ℝ) / 2 := by simp
      rw [hmul_p, hfin, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.rpow_add hpi_pos]
      norm_num
    have hcongr_p : (fun p : ℝ ↦ θ p • d p) =
        fun p : ℝ ↦ starRingEnd ℂ (MeasureTheory.bochnerFourier (ψ : ℝ → ℂ) p) * d p := by
      ext p
      rw [hboch_ψ p, Complex.conj_ofReal, Complex.real_smul]
    rw [hcongr_p]
    exact hfreq_complex ψ
  filter_upwards [hae_d] with p hp
  exact (sub_eq_zero.mp hp).symm

private lemma memLp_mul_bounded {m : ℝ → ℂ} (hm : AEStronglyMeasurable m volume)
    (hb : ∀ p : ℝ, ‖m p‖ ≤ 1) (g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun p : ℝ ↦ m p * g p) 2 (volume : Measure ℝ) :=
  (MeasureTheory.Lp.memLp g).norm.mono'
    (hm.mul (MeasureTheory.Lp.aestronglyMeasurable g))
    (.of_forall fun p ↦ by
      change ‖m p * g p‖ ≤ ‖g p‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb p))

private def mulBoundedCLM (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume)
    (hb : ∀ p : ℝ, ‖m p‖ ≤ 1) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) →L[ℝ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_mul_bounded hm hb g).toLp (fun p ↦ m p * g p)
      map_add' := fun g₁ g₂ ↦ by
        apply MeasureTheory.Lp.ext
        filter_upwards [(memLp_mul_bounded hm hb (g₁ + g₂)).coeFn_toLp,
          MeasureTheory.Lp.coeFn_add
            ((memLp_mul_bounded hm hb g₁).toLp (fun p ↦ m p * g₁ p))
            ((memLp_mul_bounded hm hb g₂).toLp (fun p ↦ m p * g₂ p)),
          (memLp_mul_bounded hm hb g₁).coeFn_toLp,
          (memLp_mul_bounded hm hb g₂).coeFn_toLp,
          MeasureTheory.Lp.coeFn_add g₁ g₂] with p hp12 hpadd hp1 hp2 hg12
        rw [hp12, hpadd, Pi.add_apply, hp1, hp2, hg12, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ by
        apply MeasureTheory.Lp.ext
        filter_upwards [(memLp_mul_bounded hm hb (c • g)).coeFn_toLp,
          MeasureTheory.Lp.coeFn_smul c ((memLp_mul_bounded hm hb g).toLp (fun p ↦ m p * g p)),
          (memLp_mul_bounded hm hb g).coeFn_toLp,
          MeasureTheory.Lp.coeFn_smul c g] with p hpc hps hp hcg
        rw [RingHom.id_apply]
        change ((memLp_mul_bounded hm hb (c • g)).toLp (fun p ↦ m p * (c • g) p)) p = _
        rw [hpc, hps, Pi.smul_apply, hp, hcg, Pi.smul_apply, Complex.real_smul,
          Complex.real_smul, mul_left_comm] }
    1
    fun g ↦ by
      rw [one_mul, MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def]
      refine ENNReal.toReal_mono (MeasureTheory.Lp.eLpNorm_ne_top g) ?_
      refine eLpNorm_mono_ae (MeasureTheory.Lp.aestronglyMeasurable _) ?_
      filter_upwards [(memLp_mul_bounded hm hb g).coeFn_toLp] with p hp
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hp, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb p)

private lemma coeFn_mulBoundedCLM (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume)
    (hb : ∀ p : ℝ, ‖m p‖ ≤ 1) (g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (mulBoundedCLM m hm hb g : ℝ → ℂ) =ᵐ[volume] fun p ↦ m p * g p :=
  (memLp_mul_bounded hm hb g).coeFn_toLp

/-- **Spatial fourth-derivative Fourier multiplier law on `ParabolicW142 T`**: for almost every
`t ∈ (0, T]` and almost every `p ∈ ℝ`,
`realFourierLp (parabolicDx4Slice T u t) p = p⁴ * realFourierLp (parabolicValSlice T u t) p`. -/
theorem ae_fourier_parabolicDx4Slice (T : ℝ) (u : ParabolicW142 T) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (parabolicDx4Slice T u t) p =
        (p : ℂ) ^ 4 * realFourierLp (parabolicValSlice T u t) p := by
  let m0 : ℝ → ℂ := fun p ↦ (((1 + p ^ 4)⁻¹ * p ^ 4 : ℝ) : ℂ)
  let m4 : ℝ → ℂ := fun p ↦ (((1 + p ^ 4)⁻¹ : ℝ) : ℂ)
  have hp4_ne : ∀ p : ℝ, ((fun q : ℝ ↦ (1 : ℝ)) + fun q : ℝ ↦ q ^ 4) p ≠ 0 :=
    fun p ↦ ne_of_gt (add_pos_of_pos_of_nonneg one_pos (Even.pow_nonneg (by decide) p))
  have hm0_meas : AEStronglyMeasurable m0 volume :=
    (Complex.continuous_ofReal.comp
      (((continuous_const.add (continuous_pow 4)).inv₀ hp4_ne).mul
        (continuous_pow 4))).aestronglyMeasurable
  have hm4_meas : AEStronglyMeasurable m4 volume :=
    (Complex.continuous_ofReal.comp
      ((continuous_const.add (continuous_pow 4)).inv₀ hp4_ne)).aestronglyMeasurable
  have hm0_bound : ∀ p : ℝ, ‖m0 p‖ ≤ 1 := fun p ↦ by
    dsimp only [m0]
    have hpos : 0 < 1 + p ^ 4 := by positivity
    have hnn : 0 ≤ (1 + p ^ 4)⁻¹ * p ^ 4 := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    exact (inv_mul_le_iff₀ hpos).mpr (by linarith)
  have hm4_bound : ∀ p : ℝ, ‖m4 p‖ ≤ 1 := fun p ↦ by
    dsimp only [m4]
    have hpos : 0 < 1 + p ^ 4 := by positivity
    have hnn : 0 ≤ (1 + p ^ 4)⁻¹ := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    exact inv_le_one_of_one_le₀ (by linarith [ show 0 ≤ p ^ 4 by positivity ])
  let L0 : MeasureTheory.Lp ℝ 2 volume →L[ℝ] MeasureTheory.Lp ℂ 2 volume :=
    (mulBoundedCLM m0 hm0_meas hm0_bound).comp realFourierLp.toContinuousLinearMap
  let L4 : MeasureTheory.Lp ℝ 2 volume →L[ℝ] MeasureTheory.Lp ℂ 2 volume :=
    (mulBoundedCLM m4 hm4_meas hm4_bound).comp realFourierLp.toContinuousLinearMap
  let U₀ := parabolicValSlice T u
  let U₄ := parabolicDx4Slice T u
  let F : ℝ → MeasureTheory.Lp ℂ 2 volume := fun t ↦ L0 (U₀ t) - L4 (U₄ t)
  have hU₀_int : IntegrableOn (⇑U₀) (Set.Ioo 0 T) volume :=
    integrableOn_Ioo_of_bochnerTimeL2 T U₀
  have hU₄_int : IntegrableOn (⇑U₄) (Set.Ioo 0 T) volume :=
    integrableOn_Ioo_of_bochnerTimeL2 T U₄
  have hF_int : IntegrableOn F (Set.Ioo 0 T) volume :=
    (L0.integrable_comp hU₀_int).sub (L4.integrable_comp hU₄_int)
  have hae_F : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioo 0 T → F t = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hF_int.locallyIntegrableOn
      fun η hη hηc hηs ↦ ?_
    have hint_u0 : Integrable (fun t : ℝ ↦ η t • U₀ t) volume :=
      integrable_mul_of_integrableOn_Ioo hU₀_int hη hηc hηs
    have hint_u4 : Integrable (fun t : ℝ ↦ η t • U₄ t) volume :=
      integrable_mul_of_integrableOn_Ioo hU₄_int hη hηc hηs
    let f₀_η : MeasureTheory.Lp ℝ 2 volume := ∫ t : ℝ, η t • U₀ t
    let f₄_η : MeasureTheory.Lp ℝ 2 volume := ∫ t : ℝ, η t • U₄ t
    have hpair_η : ∀ φ : 𝓢(ℝ, ℝ), HasCompactSupport (φ : ℝ → ℝ) →
        ⟪(schwartzIterDeriv4 φ).toLp 2, f₀_η⟫_ℝ = ⟪φ.toLp 2, f₄_η⟫_ℝ := by
      intro φ hφc
      have hcomm0 : ⟪(schwartzIterDeriv4 φ).toLp 2, f₀_η⟫_ℝ =
          ∫ t : ℝ, η t * ⟪(schwartzIterDeriv4 φ).toLp 2, U₀ t⟫_ℝ := by
        change (innerSL ℝ ((schwartzIterDeriv4 φ).toLp 2)) (∫ t : ℝ, η t • U₀ t) = _
        rw [← ContinuousLinearMap.integral_comp_comm _ hint_u0]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [map_smul, smul_eq_mul, innerSL_apply_apply]
      have hcomm4 : ⟪φ.toLp 2, f₄_η⟫_ℝ = ∫ t : ℝ, η t * ⟪φ.toLp 2, U₄ t⟫_ℝ := by
        change (innerSL ℝ (φ.toLp 2)) (∫ t : ℝ, η t • U₄ t) = _
        rw [← ContinuousLinearMap.integral_comp_comm _ hint_u4]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [map_smul, smul_eq_mul, innerSL_apply_apply]
      rw [hcomm0, hcomm4,
        ← integral_bochner_mul_schwartz_tensor T U₀ (schwartzIterDeriv4 φ) hη hηc hηs,
        ← integral_bochner_mul_schwartz_tensor T U₄ φ hη hηc hηs,
        bochnerSpaceTimeEquiv_parabolicValSlice, bochnerSpaceTimeEquiv_parabolicDx4Slice]
      have hid4 : ∀ z : ℝ × ℝ,
          iteratedDeriv 4 (fun x ↦ φ x * η z.2) z.1 = (schwartzIterDeriv4 φ) z.1 * η z.2 := by
        intro z
        rw [schwartzIterDeriv4_apply]
        have hcomm : (fun x ↦ φ x * η z.2) = η z.2 • (φ : ℝ → ℝ) := by
          ext x; rw [Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [hcomm, iteratedDeriv_const_smul_field, smul_eq_mul, mul_comm]
      have hcongr : (fun z : ℝ × ℝ ↦ u.val z * ((schwartzIterDeriv4 φ) z.1 * η z.2)) =
          fun z : ℝ × ℝ ↦ u.val z * iteratedDeriv 4 (fun x ↦ φ x * η z.2) z.1 := by
        ext z; rw [hid4 z]
      rw [hcongr]
      exact u.hasWeakDx4 (fun z ↦ φ z.1 * η z.2) (tensorTest_contDiff φ.smooth' hη)
        (tensorTest_hasCompactSupport hφc hηc) (tensorTest_tsupport_subset φ hηs)
    have hfour_η := fourier_fourth_eq_of_forall_schwartz_compact hpair_η
    have hL_eq : L0 f₀_η = L4 f₄_η := by
      apply MeasureTheory.Lp.ext
      filter_upwards [coeFn_mulBoundedCLM m0 hm0_meas hm0_bound (realFourierLp f₀_η),
        coeFn_mulBoundedCLM m4 hm4_meas hm4_bound (realFourierLp f₄_η),
        hfour_η] with p hp0 hp4 hfp
      change (mulBoundedCLM m0 hm0_meas hm0_bound (realFourierLp f₀_η)) p =
        (mulBoundedCLM m4 hm4_meas hm4_bound (realFourierLp f₄_η)) p
      rw [hp0, hp4, hfp]
      dsimp only [m0, m4]
      push_cast
      ring
    have hint_L0 : Integrable (fun t : ℝ ↦ L0 (η t • U₀ t)) volume := L0.integrable_comp hint_u0
    have hint_L4 : Integrable (fun t : ℝ ↦ L4 (η t • U₄ t)) volume := L4.integrable_comp hint_u4
    have hsplit_F : (fun t : ℝ ↦ η t • F t) =
        fun t : ℝ ↦ L0 (η t • U₀ t) - L4 (η t • U₄ t) := by
      ext t
      dsimp only [F]
      rw [smul_sub, map_smul, map_smul]
    rw [hsplit_F, integral_sub hint_L0 hint_L4, L0.integral_comp_comm hint_u0,
      L4.integral_comp_comm hint_u4]
    exact sub_eq_zero.mpr hL_eq
  have hF0 : ∀ᵐ t ∂timeMeasure T, F t = 0 := by
    rw [timeMeasure_eq_restrict_Ioo T, ae_restrict_iff' measurableSet_Ioo]
    exact hae_F
  filter_upwards [hF0] with t ht
  have heq_t : L0 (U₀ t) = L4 (U₄ t) := sub_eq_zero.mp ht
  have hae_p : (L0 (U₀ t) : ℝ → ℂ) =ᵐ[volume] (L4 (U₄ t) : ℝ → ℂ) := by rw [heq_t]
  filter_upwards [hae_p,
    coeFn_mulBoundedCLM m0 hm0_meas hm0_bound (realFourierLp (U₀ t)),
    coeFn_mulBoundedCLM m4 hm4_meas hm4_bound (realFourierLp (U₄ t))] with p hpeq hp0 hp4
  change (mulBoundedCLM m0 hm0_meas hm0_bound (realFourierLp (U₀ t))) p =
    (mulBoundedCLM m4 hm4_meas hm4_bound (realFourierLp (U₄ t))) p at hpeq
  rw [hp0, hp4] at hpeq
  dsimp only [m0, m4] at hpeq
  have hm4_ne : (((1 + p ^ 4)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
  have hmul : (((1 + p ^ 4)⁻¹ : ℝ) : ℂ) * ((p : ℂ) ^ 4 * realFourierLp (U₀ t) p) =
      (((1 + p ^ 4)⁻¹ : ℝ) : ℂ) * realFourierLp (U₄ t) p := by
    calc (((1 + p ^ 4)⁻¹ : ℝ) : ℂ) * ((p : ℂ) ^ 4 * realFourierLp (U₀ t) p)
        = (((1 + p ^ 4)⁻¹ * p ^ 4 : ℝ) : ℂ) * realFourierLp (U₀ t) p := by push_cast; ring
      _ = (((1 + p ^ 4)⁻¹ : ℝ) : ℂ) * realFourierLp (U₄ t) p := hpeq
  exact (mul_left_cancel₀ hm4_ne hmul).symm

/-! ### Section 3: First spatial derivative `∂_x u` (`parabolicDx1Slice`, `parabolicDx1`) -/

private def dx1LowMult (p : ℝ) : ℂ :=
  if |p| ≤ 1 then Complex.I * (p : ℂ) else 0

private def dx1HighMult (p : ℝ) : ℂ :=
  if |p| ≤ 1 then 0 else Complex.I / (p : ℂ) ^ 3

private lemma aestronglyMeasurable_dx1LowMult :
    AEStronglyMeasurable dx1LowMult (volume : Measure ℝ) := by
  have hset : MeasurableSet {p : ℝ | |p| ≤ 1} :=
    measurableSet_le continuous_abs.measurable measurable_const
  exact ((continuous_const.mul Complex.continuous_ofReal).measurable.ite hset
    measurable_const).aestronglyMeasurable

private lemma aestronglyMeasurable_dx1HighMult :
    AEStronglyMeasurable dx1HighMult (volume : Measure ℝ) := by
  have hset : MeasurableSet {p : ℝ | |p| ≤ 1} :=
    measurableSet_le continuous_abs.measurable measurable_const
  exact (measurable_const.ite hset
    (measurable_const.div (Complex.continuous_ofReal.pow 3).measurable)).aestronglyMeasurable

private lemma norm_dx1LowMult_le (p : ℝ) : ‖dx1LowMult p‖ ≤ 1 := by
  dsimp only [dx1LowMult]
  split_ifs with hp
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hp
  · simp

private lemma norm_dx1HighMult_le (p : ℝ) : ‖dx1HighMult p‖ ≤ 1 := by
  dsimp only [dx1HighMult]
  split_ifs with hp
  · simp
  · push Not at hp
    rw [norm_div, Complex.norm_I, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_one_of_le₀ (one_le_pow₀ hp.le) (by positivity)

/-- Real-part inverse spatial Plancherel operator `L²(ℝ; ℂ) →L[ℝ] L²(ℝ; ℝ)`, acting as the exact
left and right inverse of `realFourierLp` on Hermitian-symmetric frequency profiles. -/
def invRealFourierCLM :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  (Complex.reCLM.compLpL 2 (volume : Measure ℝ)).comp
    (((MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm.toLinearEquiv.restrictScalars
      ℝ).toLinearIsometry
      (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm.isometry).toContinuousLinearMap

/-- `invRealFourierCLM` is norm-contractive: `‖invRealFourierCLM g‖ ≤ ‖g‖`. -/
theorem norm_invRealFourierCLM_le (g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    ‖invRealFourierCLM g‖ ≤ ‖g‖ := by
  let w := (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm g
  have hw_norm : ‖w‖ = ‖g‖ := (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm.norm_map g
  have hsq : ‖invRealFourierCLM g‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    change ‖(Complex.reCLM.compLpL 2 volume) w‖ ^ 2 ≤ ‖w‖ ^ 2
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    refine integral_mono_ae (MeasureTheory.Lp.memLp _).norm.integrable_sq
      (MeasureTheory.Lp.memLp _).norm.integrable_sq ?_
    filter_upwards [Complex.reCLM.coeFn_compLpL w] with x hx
    change ‖((Complex.reCLM.compLpL 2 volume) w) x‖ ^ 2 ≤ ‖w x‖ ^ 2
    rw [hx, Complex.reCLM_apply, Real.norm_eq_abs]
    exact sq_le_sq.mpr
      (by rw [abs_abs, abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm (w x))
  rw [← hw_norm]
  nlinarith [norm_nonneg (invRealFourierCLM g), norm_nonneg w]

private def dx1FromValCLM :
    MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  invRealFourierCLM.comp
    ((mulBoundedCLM dx1LowMult aestronglyMeasurable_dx1LowMult norm_dx1LowMult_le).comp
      realFourierLp.toContinuousLinearMap)

private def dx1FromDx4CLM :
    MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  invRealFourierCLM.comp
    ((mulBoundedCLM dx1HighMult aestronglyMeasurable_dx1HighMult norm_dx1HighMult_le).comp
      realFourierLp.toContinuousLinearMap)

/-- On any Hermitian-symmetric profile `g ∈ L²(ℝ; ℂ)` (`g(-p) = conj(g(p))` a.e.),
`realFourierLp (invRealFourierCLM g) = g`. -/
theorem realFourierLp_invRealFourierCLM_of_hermitian
    {g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)}
    (hsym : ∀ᵐ p ∂(volume : Measure ℝ), g (-p) = starRingEnd ℂ (g p)) :
    realFourierLp (invRealFourierCLM g) = g := by
  let w := (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm g
  have hre : (Complex.ofRealCLM.compLpL 2 volume) (invRealFourierCLM g) = w := by
    have hconj : ∀ h : MeasureTheory.Lp ℝ 2 volume,
        ∀ᵐ p ∂(volume : Measure ℝ),
          realFourierLp h (-p) = starRingEnd ℂ (realFourierLp h p) :=
      hermitian_realFourierLp
    let w_re : MeasureTheory.Lp ℝ 2 volume := (Complex.reCLM.compLpL 2 volume) w
    let w_im : MeasureTheory.Lp ℝ 2 volume := (Complex.imCLM.compLpL 2 volume) w
    have hw_decomp : w = (Complex.ofRealCLM.compLpL 2 volume) w_re +
        Complex.I • (Complex.ofRealCLM.compLpL 2 volume) w_im := by
      apply MeasureTheory.Lp.ext
      filter_upwards [
        MeasureTheory.Lp.coeFn_add ((Complex.ofRealCLM.compLpL 2 volume) w_re)
          (Complex.I • (Complex.ofRealCLM.compLpL 2 volume) w_im),
        Complex.ofRealCLM.coeFn_compLpL w_re,
        Complex.reCLM.coeFn_compLpL w,
        MeasureTheory.Lp.coeFn_smul Complex.I ((Complex.ofRealCLM.compLpL 2 volume) w_im),
        Complex.ofRealCLM.coeFn_compLpL w_im,
        Complex.imCLM.coeFn_compLpL w] with x hxadd hxre1 hxre2 hxsm hxim1 hxim2
      rw [hxadd, Pi.add_apply, hxre1, hxre2, hxsm, Pi.smul_apply, hxim1, hxim2,
        Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, smul_eq_mul, mul_comm Complex.I, Complex.re_add_im]
    have hg_eq : g = realFourierLp w_re + Complex.I • realFourierLp w_im := by
      have happ := congrArg (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ) hw_decomp
      rw [LinearIsometryEquiv.apply_symm_apply, map_add, map_smul,
        ← realFourierLp_eq_bochnerPlancherel, ← realFourierLp_eq_bochnerPlancherel] at happ
      exact happ
    have hw_im_zero : realFourierLp w_im = 0 := by
      apply MeasureTheory.Lp.ext
      have hneg_g : ∀ᵐ p ∂(volume : Measure ℝ),
          g (-p) = realFourierLp w_re (-p) + Complex.I * realFourierLp w_im (-p) := by
        have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
        have hae : (g : ℝ → ℂ) =ᵐ[volume]
            fun p ↦ realFourierLp w_re p + Complex.I * realFourierLp w_im p := by
          rw [hg_eq]
          filter_upwards [MeasureTheory.Lp.coeFn_add (realFourierLp w_re)
            (Complex.I • realFourierLp w_im),
            MeasureTheory.Lp.coeFn_smul Complex.I (realFourierLp w_im)] with p hp1 hp2
          rw [hp1, Pi.add_apply, hp2, Pi.smul_apply, smul_eq_mul]
        exact hqmp.ae_eq_comp hae
      have hpos_g : ∀ᵐ p ∂(volume : Measure ℝ),
          g p = realFourierLp w_re p + Complex.I * realFourierLp w_im p := by
        rw [hg_eq]
        filter_upwards [MeasureTheory.Lp.coeFn_add (realFourierLp w_re)
          (Complex.I • realFourierLp w_im),
          MeasureTheory.Lp.coeFn_smul Complex.I (realFourierLp w_im)] with p hp1 hp2
        rw [hp1, Pi.add_apply, hp2, Pi.smul_apply, smul_eq_mul]
      filter_upwards [hsym, hneg_g, hpos_g, hconj w_re, hconj w_im,
        MeasureTheory.Lp.coeFn_zero ℂ 2 volume] with p hp_sym hp_neg hp_pos hre_sym him_sym hz
      rw [hz, Pi.zero_apply]
      rw [hp_neg, hp_pos, hre_sym, him_sym, map_add, map_mul, Complex.conj_I] at hp_sym
      have hcancel : (2 * Complex.I) * starRingEnd ℂ (realFourierLp w_im p) = 0 := by
        linear_combination hp_sym
      have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      simpa using congrArg (starRingEnd ℂ) ((mul_eq_zero.mp hcancel).resolve_left hne)
    have hw_im0 : w_im = 0 :=
      realFourierLp.injective (hw_im_zero.trans (map_zero realFourierLp).symm)
    change (Complex.ofRealCLM.compLpL 2 volume) w_re = w
    rw [hw_decomp, hw_im0, map_zero, smul_zero, add_zero]
  rw [realFourierLp_eq_bochnerPlancherel, hre]
  exact (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).apply_symm_apply g

/-- Bochner `L²((0, T]; L²(ℝ))` first spatial weak derivative slice `t ↦ ∂_x u(·, t)` for
`u : ParabolicW142 T`. -/
def parabolicDx1Slice (T : ℝ) (u : ParabolicW142 T) : BochnerTimeL2 T :=
  (dx1FromValCLM.compLpL 2 (timeMeasure T)) (parabolicValSlice T u) +
    (dx1FromDx4CLM.compLpL 2 (timeMeasure T)) (parabolicDx4Slice T u)

/-- Space-time `L²(ℝ × (0, T])` first spatial weak derivative `∂_x u` for `u : ParabolicW142 T`
(`\label{h}`). -/
def parabolicDx1 (T : ℝ) (u : ParabolicW142 T) : MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T) :=
  bochnerSpaceTimeEquiv T (parabolicDx1Slice T u)

@[simp]
theorem parabolicDx1Slice_zero (T : ℝ) : parabolicDx1Slice T 0 = 0 := by
  simp only [parabolicDx1Slice, parabolicValSlice_zero, parabolicDx4Slice_zero, map_zero, add_zero]

@[simp]
theorem parabolicDx1Slice_add (T : ℝ) (u v : ParabolicW142 T) :
    parabolicDx1Slice T (u + v) = parabolicDx1Slice T u + parabolicDx1Slice T v := by
  simp only [parabolicDx1Slice, parabolicValSlice_add, parabolicDx4Slice_add, map_add]
  abel

@[simp]
theorem parabolicDx1Slice_sub (T : ℝ) (u v : ParabolicW142 T) :
    parabolicDx1Slice T (u - v) = parabolicDx1Slice T u - parabolicDx1Slice T v := by
  simp only [parabolicDx1Slice, parabolicValSlice_sub, parabolicDx4Slice_sub, map_sub]
  abel

@[simp]
theorem parabolicDx1Slice_smul (T : ℝ) (c : ℝ) (u : ParabolicW142 T) :
    parabolicDx1Slice T (c • u) = c • parabolicDx1Slice T u := by
  simp only [parabolicDx1Slice, parabolicValSlice_smul, parabolicDx4Slice_smul, map_smul, smul_add]

@[simp]
theorem parabolicDx1_zero (T : ℝ) : parabolicDx1 T 0 = 0 := by
  simp [parabolicDx1]

@[simp]
theorem parabolicDx1_add (T : ℝ) (u v : ParabolicW142 T) :
    parabolicDx1 T (u + v) = parabolicDx1 T u + parabolicDx1 T v := by
  simp [parabolicDx1, map_add]

@[simp]
theorem parabolicDx1_sub (T : ℝ) (u v : ParabolicW142 T) :
    parabolicDx1 T (u - v) = parabolicDx1 T u - parabolicDx1 T v := by
  simp [parabolicDx1, map_sub]

@[simp]
theorem parabolicDx1_smul (T : ℝ) (c : ℝ) (u : ParabolicW142 T) :
    parabolicDx1 T (c • u) = c • parabolicDx1 T u := by
  simp [parabolicDx1, map_smul]

@[simp]
theorem norm_parabolicDx1 (T : ℝ) (u : ParabolicW142 T) :
    ‖parabolicDx1 T u‖ = ‖parabolicDx1Slice T u‖ :=
  (bochnerSpaceTimeEquiv T).norm_map _

@[simp]
theorem symm_parabolicDx1 (T : ℝ) (u : ParabolicW142 T) :
    (bochnerSpaceTimeEquiv T).symm (parabolicDx1 T u) = parabolicDx1Slice T u := by
  unfold parabolicDx1
  exact (bochnerSpaceTimeEquiv T).symm_apply_apply _

/-- **Spatial first-derivative Fourier multiplier law on `ParabolicW142 T`**: for almost every
`t ∈ (0, T]` and almost every `p ∈ ℝ`,
`realFourierLp (parabolicDx1Slice T u t) p = i * p * realFourierLp (parabolicValSlice T u t) p`. -/
theorem ae_fourier_parabolicDx1Slice (T : ℝ) (u : ParabolicW142 T) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (parabolicDx1Slice T u t) p =
        Complex.I * (p : ℂ) * realFourierLp (parabolicValSlice T u t) p := by
  let L₀ := dx1FromValCLM.compLpL 2 (timeMeasure T)
  let L₄ := dx1FromDx4CLM.compLpL 2 (timeMeasure T)
  let M_low := mulBoundedCLM dx1LowMult aestronglyMeasurable_dx1LowMult norm_dx1LowMult_le
  let M_high := mulBoundedCLM dx1HighMult aestronglyMeasurable_dx1HighMult norm_dx1HighMult_le
  have hlow_sym : ∀ f : MeasureTheory.Lp ℝ 2 volume,
      ∀ᵐ p ∂(volume : Measure ℝ),
        (M_low (realFourierLp f)) (-p) = starRingEnd ℂ ((M_low (realFourierLp f)) p) := by
    intro f
    have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    filter_upwards [hqmp.ae_eq_comp (coeFn_mulBoundedCLM _ _ _ (realFourierLp f)),
      coeFn_mulBoundedCLM _ _ _ (realFourierLp f), hermitian_realFourierLp f] with p hp1 hp2 hfs
    dsimp only [Function.comp_apply] at hp1
    rw [hp1, hp2, hfs, map_mul]
    congr 1
    dsimp only [dx1LowMult]
    rw [abs_neg]
    split_ifs with hp
    · simp [Complex.conj_I, Complex.conj_ofReal]
    · simp
  have hhigh_sym : ∀ f : MeasureTheory.Lp ℝ 2 volume,
      ∀ᵐ p ∂(volume : Measure ℝ),
        (M_high (realFourierLp f)) (-p) = starRingEnd ℂ ((M_high (realFourierLp f)) p) := by
    intro f
    have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    filter_upwards [hqmp.ae_eq_comp (coeFn_mulBoundedCLM _ _ _ (realFourierLp f)),
      coeFn_mulBoundedCLM _ _ _ (realFourierLp f), hermitian_realFourierLp f] with p hp1 hp2 hfs
    dsimp only [Function.comp_apply] at hp1
    rw [hp1, hp2, hfs, map_mul]
    congr 1
    dsimp only [dx1HighMult]
    rw [abs_neg]
    split_ifs with hp
    · simp
    · rw [Complex.ofReal_neg, Odd.neg_pow (by decide : Odd 3), div_neg, map_div₀,
        Complex.conj_I, map_pow, Complex.conj_ofReal, neg_div]
  filter_upwards [
    MeasureTheory.Lp.coeFn_add (L₀ (parabolicValSlice T u)) (L₄ (parabolicDx4Slice T u)),
    dx1FromValCLM.coeFn_compLpL (parabolicValSlice T u),
    dx1FromDx4CLM.coeFn_compLpL (parabolicDx4Slice T u),
    ae_fourier_parabolicDx4Slice T u] with t ht_add ht0 ht4 hfour4
  have hslice_eq : parabolicDx1Slice T u t =
      dx1FromValCLM (parabolicValSlice T u t) + dx1FromDx4CLM (parabolicDx4Slice T u t) := by
    change (L₀ (parabolicValSlice T u) + L₄ (parabolicDx4Slice T u)) t = _
    rw [ht_add, Pi.add_apply, ht0, ht4]
  have hf_sum : realFourierLp (parabolicDx1Slice T u t) =
      M_low (realFourierLp (parabolicValSlice T u t)) +
        M_high (realFourierLp (parabolicDx4Slice T u t)) := by
    rw [hslice_eq, map_add]
    congr 1
    · exact realFourierLp_invRealFourierCLM_of_hermitian (hlow_sym _)
    · exact realFourierLp_invRealFourierCLM_of_hermitian (hhigh_sym _)
  rw [hf_sum]
  filter_upwards [
    MeasureTheory.Lp.coeFn_add (M_low (realFourierLp (parabolicValSlice T u t)))
      (M_high (realFourierLp (parabolicDx4Slice T u t))),
    coeFn_mulBoundedCLM _ _ _ (realFourierLp (parabolicValSlice T u t)),
    coeFn_mulBoundedCLM _ _ _ (realFourierLp (parabolicDx4Slice T u t)),
    hfour4] with p hp_add hp_low hp_high hp4
  rw [hp_add, Pi.add_apply, hp_low, hp_high, hp4]
  dsimp only [dx1LowMult, dx1HighMult]
  split_ifs with hp
  · ring
  · push Not at hp
    have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp (by linarith))
    field_simp [hp_ne]
    ring

/-- Pointwise-in-time interpolation inequality (`main.tex:967-975`): for almost every
`t ∈ (0, T]`,
`‖parabolicDx1Slice T u t‖² ≤ ‖parabolicValSlice T u t‖² + ‖parabolicDx4Slice T u t‖²`. -/
theorem norm_parabolicDx1Slice_sq_le_ae (T : ℝ) (u : ParabolicW142 T) :
    ∀ᵐ t ∂timeMeasure T,
      ‖parabolicDx1Slice T u t‖ ^ 2 ≤
        ‖parabolicValSlice T u t‖ ^ 2 + ‖parabolicDx4Slice T u t‖ ^ 2 := by
  filter_upwards [ae_fourier_parabolicDx1Slice T u, ae_fourier_parabolicDx4Slice T u]
    with t hdx1 hdx4
  rw [← norm_realFourierLp (parabolicDx1Slice T u t),
    ← norm_realFourierLp (parabolicValSlice T u t),
    ← norm_realFourierLp (parabolicDx4Slice T u t),
    ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
    ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
    ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
    ← integral_add (MeasureTheory.Lp.memLp _).norm.integrable_sq
      (MeasureTheory.Lp.memLp _).norm.integrable_sq]
  refine integral_mono_ae (MeasureTheory.Lp.memLp _).norm.integrable_sq
    ((MeasureTheory.Lp.memLp _).norm.integrable_sq.add
      (MeasureTheory.Lp.memLp _).norm.integrable_sq) ?_
  filter_upwards [hdx1, hdx4] with p hp1 hp4
  change ‖realFourierLp (parabolicDx1Slice T u t) p‖ ^ 2 ≤
    ‖realFourierLp (parabolicValSlice T u t) p‖ ^ 2 +
      ‖realFourierLp (parabolicDx4Slice T u t) p‖ ^ 2
  rw [hp1, hp4, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hp_interp : |p| ^ 2 ≤ 1 + (|p| ^ 4) ^ 2 := by
    by_cases h1 : |p| ≤ 1
    · have hle1 : |p| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg p) h1
      linarith [sq_nonneg (|p| ^ 4)]
    · push Not at h1
      have hle8 : |p| ^ 2 ≤ |p| ^ 8 := pow_le_pow_right₀ h1.le (by omega)
      have hp8 : (|p| ^ 4) ^ 2 = |p| ^ 8 := by ring
      linarith
  nlinarith [sq_nonneg ‖realFourierLp (parabolicValSlice T u t) p‖]

/-- Space-time `L²` interpolation inequality for `∂_x u` (`\label{bupt12}`, `main.tex:694-706`):
`‖parabolicDx1 T u‖² ≤ ‖u.val‖² + ‖u.dx4‖²`. -/
theorem norm_parabolicDx1_sq_le (T : ℝ) (u : ParabolicW142 T) :
    ‖parabolicDx1 T u‖ ^ 2 ≤ ‖u.val‖ ^ 2 + ‖u.dx4‖ ^ 2 := by
  rw [norm_parabolicDx1, ← norm_parabolicValSlice T u, ← norm_parabolicDx4Slice T u,
    ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
    ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
    ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
    ← integral_add (MeasureTheory.Lp.memLp _).norm.integrable_sq
      (MeasureTheory.Lp.memLp _).norm.integrable_sq]
  exact integral_mono_ae (MeasureTheory.Lp.memLp _).norm.integrable_sq
    ((MeasureTheory.Lp.memLp _).norm.integrable_sq.add
      (MeasureTheory.Lp.memLp _).norm.integrable_sq)
    (norm_parabolicDx1Slice_sq_le_ae T u)

/-- Distributional first-order spatial weak derivative identity for `parabolicDx1 T u`: against
every smooth compactly supported test function `φ` on `ℝ × ℝ`,
`∫ z, u.val z * ∂_x φ(z) = -∫ z, parabolicDx1 T u z * φ(z)`. -/
theorem hasWeakDx1_parabolicDx1 (T : ℝ) (u : ParabolicW142 T)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∫ z, u.val z * deriv (fun x ↦ φ (x, z.2)) z.1 ∂spaceTimeMeasure T =
      -∫ z, parabolicDx1 T u z * φ z ∂spaceTimeMeasure T := by
  have hmem_φ : MemLp φ 2 (spaceTimeMeasure T) := by
    let K := tsupport φ
    have hle : spaceTimeMeasure T ≤ (volume : Measure (ℝ × ℝ)) := by
      rw [spaceTimeMeasure_def, Measure.volume_eq_prod]
      exact Measure.prod_mono le_rfl Measure.restrict_le_self
    have hfin : Fact (spaceTimeMeasure T K < ⊤) :=
      ⟨lt_of_le_of_lt (hle K) hsupp.isCompact.measure_lt_top⟩
    obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hφ.continuous
    have hmemK : MemLp φ 2 ((spaceTimeMeasure T).restrict K) :=
      MemLp.of_bound hφ.continuous.aestronglyMeasurable.restrict C (.of_forall hC)
    have hind : K.indicator φ = φ := Set.indicator_eq_self.mpr fun z hz ↦ by
      by_contra hzK; exact hz (image_eq_zero_of_notMem_tsupport hzK)
    rw [← hind]
    exact (memLp_indicator_iff_restrict
      hsupp.isCompact.isClosed.measurableSet.nullMeasurableSet).mpr hmemK
  have hderiv_eq : (fun z : ℝ × ℝ ↦ deriv (fun x ↦ φ (x, z.2)) z.1) =
      fun z : ℝ × ℝ ↦ fderiv ℝ φ z (1, 0) := by
    ext ⟨x, t⟩
    have hd1 : DifferentiableAt ℝ φ (x, t) :=
      (hφ.of_le (by exact_mod_cast le_top)).differentiable one_ne_zero (x, t)
    have hd2 : HasFDerivAt (fun s : ℝ ↦ (s, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    simpa only [Function.comp_def, comp_apply, ContinuousLinearMap.inl_apply] using
      (hd1.hasFDerivAt.comp x hd2).hasDerivAt.deriv
  have hmem_dx1 : MemLp (fun z : ℝ × ℝ ↦ deriv (fun x ↦ φ (x, z.2)) z.1) 2
      (spaceTimeMeasure T) := by
    rw [hderiv_eq]
    let g := fun z : ℝ × ℝ ↦ fderiv ℝ φ z (1, 0)
    have hg_cont : Continuous g :=
      ((hφ.of_le (by exact_mod_cast le_top)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const
    have hg_supp : HasCompactSupport g :=
      (hsupp.fderiv ℝ).comp_left (g := fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0)) rfl
    let K := tsupport g
    have hle : spaceTimeMeasure T ≤ (volume : Measure (ℝ × ℝ)) := by
      rw [spaceTimeMeasure_def, Measure.volume_eq_prod]
      exact Measure.prod_mono le_rfl Measure.restrict_le_self
    have hfin : Fact (spaceTimeMeasure T K < ⊤) :=
      ⟨lt_of_le_of_lt (hle K) hg_supp.isCompact.measure_lt_top⟩
    obtain ⟨C, hC⟩ := hg_supp.exists_bound_of_continuous hg_cont
    have hmemK : MemLp g 2 ((spaceTimeMeasure T).restrict K) :=
      MemLp.of_bound hg_cont.aestronglyMeasurable.restrict C (.of_forall hC)
    have hind : K.indicator g = g := Set.indicator_eq_self.mpr fun z hz ↦ by
      by_contra hzK; exact hz (image_eq_zero_of_notMem_tsupport hzK)
    change MemLp g 2 (spaceTimeMeasure T)
    rw [← hind]
    exact (memLp_indicator_iff_restrict
      hg_supp.isCompact.isClosed.measurableSet.nullMeasurableSet).mpr hmemK
  rw [← bochnerSpaceTimeEquiv_parabolicValSlice T u, parabolicDx1,
    integral_bochnerSpaceTimeEquiv_mul T (parabolicValSlice T u) hmem_dx1,
    integral_bochnerSpaceTimeEquiv_mul T (parabolicDx1Slice T u) hmem_φ,
    ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_fourier_parabolicDx1Slice T u] with t hdx1_t
  let φt : ℝ → ℝ := fun x ↦ φ (x, t)
  have hφt_cd : ContDiff ℝ ∞ φt := hφ.comp (contDiff_id.prodMk contDiff_const)
  have hφt_supp : HasCompactSupport φt := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hsupp.isCompact.image continuous_fst) ?_
    intro x hx
    exact ⟨(x, t), subset_tsupport φ hx, rfl⟩
  let φS : 𝓢(ℝ, ℝ) := hφt_supp.toSchwartzMap hφt_cd
  have hφS_eq : (φS : ℝ → ℝ) = φt :=
    funext (HasCompactSupport.toSchwartzMap_toFun hφt_supp hφt_cd)
  let wφ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 := SchwartzMap.realToW1p φS
  let U₀t := parabolicValSlice T u t
  let U₁t := parabolicDx1Slice T u t
  have hLHS : ∫ x : ℝ, U₀t x * deriv (fun x ↦ φ (x, t)) x =
      (⟪(Complex.ofRealCLM.compLpL 2 volume) U₀t,
        TauCeti.W1p.dirDerivComplexLp wφ (1 : ℝ)⟫_ℂ).re := by
    rw [MeasureTheory.L2.inner_def, ← RCLike.re_to_complex,
      ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL U₀t,
      TauCeti.W1p.coeFn_dirDerivComplexLp_ae wφ (1 : ℝ),
      SchwartzMap.coeFn_gradient_realToW1p_ae φS] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, Complex.ofRealCLM_apply, RCLike.inner_apply, Complex.conj_ofReal,
      hφS_eq, gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    change U₀t x * deriv φt x = (fderiv ℝ φt x) 1 * U₀t x
    rw [← deriv, mul_comm]
  have hRHS : ∫ x : ℝ, U₁t x * φ (x, t) =
      (⟪(Complex.ofRealCLM.compLpL 2 volume) U₁t,
        TauCeti.W1p.toComplexLp wφ⟫_ℂ).re := by
    rw [MeasureTheory.L2.inner_def, ← RCLike.re_to_complex,
      ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL U₁t,
      SchwartzMap.toComplexLp_realToW1p_ae φS] with x hx1 hx2
    rw [hx1, hx2, Complex.ofRealCLM_apply, hφS_eq, RCLike.inner_apply, Complex.conj_ofReal,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    exact mul_comm (U₁t x) (φt x)
  have hpl_L : ⟪(Complex.ofRealCLM.compLpL 2 volume) U₀t,
        TauCeti.W1p.dirDerivComplexLp wφ (1 : ℝ)⟫_ℂ =
      ⟪realFourierLp U₀t,
        MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
          (TauCeti.W1p.dirDerivComplexLp wφ (1 : ℝ))⟫_ℂ := by
    rw [realFourierLp_eq_bochnerPlancherel, MeasureTheory.Lp.bochnerPlancherelEquivReal_def,
      MeasureTheory.Lp.inner_bochnerPlancherelEquiv]
  have hpl_R : ⟪(Complex.ofRealCLM.compLpL 2 volume) U₁t,
        TauCeti.W1p.toComplexLp wφ⟫_ℂ =
      ⟪realFourierLp U₁t,
        MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
          (TauCeti.W1p.toComplexLp wφ)⟫_ℂ := by
    rw [realFourierLp_eq_bochnerPlancherel, MeasureTheory.Lp.bochnerPlancherelEquivReal_def,
      MeasureTheory.Lp.inner_bochnerPlancherelEquiv]
  rw [hLHS, hRHS, hpl_L, hpl_R]
  have hfreq : ⟪realFourierLp U₀t,
        MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
          (TauCeti.W1p.dirDerivComplexLp wφ (1 : ℝ))⟫_ℂ =
      -⟪realFourierLp U₁t,
        MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
          (TauCeti.W1p.toComplexLp wφ)⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hdx1_t,
      TauCeti.W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae wφ (1 : ℝ)] with p hp1 hp2
    rw [hp1, hp2]
    simp only [RCLike.inner_apply, conj_trivial, one_mul, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  rw [hfreq, Complex.neg_re]

end Papers.arxiv_2503_06811
