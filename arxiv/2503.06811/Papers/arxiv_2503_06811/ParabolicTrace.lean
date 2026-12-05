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

public import Papers.arxiv_2503_06811.ParabolicCalculus

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Bochner Temporal Trace, Parabolic Synthesis, and Bi-Laplacian PDE Formulation

This module establishes the Bochner temporal weak derivative, continuous `C([0, T]; L²(ℝ))` trace,
initial-value condition, Bochner-to-`W^{1,(4,2)}` synthesis constructor, and the canonical PDE
solution predicate for `(1.1)`–`(1.2)` (`\label{h}`, `\label{ic}`) in Efendiev and Vougalter
(`arXiv:2503.06811`):

1. **Temporal weak derivative and continuous `L²(ℝ)` trace**:
   * `hasWeakLineDerivOn_parabolicSlice`: `t ↦ parabolicValSlice T u t` has weak derivative
     `t ↦ parabolicDtSlice T u t` in `L²(ℝ)` on `(0, T)`.
   * `parabolicTrace`: unique continuous representative in `C([0, T]; L²(ℝ))` agreeing a.e. on
     `(0, T]` with `parabolicValSlice T u` and satisfying the fundamental theorem of calculus
     `parabolicTrace T hT u t - parabolicTrace T hT u s = ∫ r in s..t, parabolicDtSlice T u r`.
   * `HasInitialCondition`: canonical `L²(ℝ)` trace initial condition `u(·, 0) = u₀` (`\label{ic}`),
     together with its intrinsic characterization `hasInitialCondition_iff_exists_continuousOn`.
2. **Bochner synthesis constructor (`parabolicW142OfBochner`)**:
   * Assembles `u ∈ W^{1,(4,2)}(ℝ × [0, T])` from Bochner curves `(U, U_dx4, U_dt)` satisfying
     `U(t) = u₀ + ∫_0^t U_dt(r) dr` a.e. and `Φ_B(U_dx4(t))(p) = p⁴ Φ_B(U(t))(p)` a.e., proving
     both distributional space-time weak derivative identities and `HasInitialCondition`.
3. **Bi-Laplacian reaction-diffusion solution predicate & time restriction**:
   * `IsBiLaplacianSolution`: genuine `W^{1,(4,2)}(ℝ × [0, T])` solution predicate for
     `(1.1)`–`(1.2)` (`\label{h}`, `\label{ic}`) and its pointwise a.e. space-time characterization
     `IsBiLaplacianSolution.ae_spaceTime_pde`.
   * `restrictParabolicW142`: restriction of `ParabolicW142 T₂` to `[0, T₁]` for `0 < T₁ ≤ T₂`,
     preserving `parabolicTrace` and `IsBiLaplacianSolution`.

## Source correspondence

* `main.tex`:
  * `\label{h}`, `\label{ic}`: `HasInitialCondition`, `IsBiLaplacianSolution`,
    `IsBiLaplacianSolution.ae_spaceTime_pde`
  * `\label{uxtl2}`, `\label{d2udx2l2}`, `\label{dudtl2}`: `parabolicW142OfBochner`
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal SchwartzMap Topology

namespace Papers.arxiv_2503_06811

/-! ### Section 1: Temporal weak derivative and continuous `L²(ℝ)` trace -/

private instance instIsFiniteMeasureTime (T : ℝ) : IsFiniteMeasure (timeMeasure T) :=
  ⟨by rw [timeMeasure_eq_restrict_Ioo]; simp [Real.volume_Ioo]⟩

private instance instSigmaFiniteSpaceTime (T : ℝ) : SigmaFinite (spaceTimeMeasure T) := by
  rw [spaceTimeMeasure_def]
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  infer_instance

private lemma integrableOn_Ioo_bochner (T : ℝ) (U : BochnerTimeL2 T) :
    IntegrableOn (⇑U) (Set.Ioo 0 T) (volume : Measure ℝ) := by
  let g : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) := ⇑U
  have hint : Integrable g (timeMeasure T) :=
    (MeasureTheory.Lp.memLp U).integrable (by norm_num)
  rwa [timeMeasure_eq_restrict_Ioo T] at hint

private lemma integrable_smul_of_tsupport_subset_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Set.Ioo 0 T) volume)
    {η : ℝ → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Set.Ioo 0 T) :
    Integrable (fun t : ℝ ↦ η t • f t) (volume : Measure ℝ) := by
  obtain ⟨M, hM⟩ := hηc.exists_bound_of_continuous hη
  have hon : IntegrableOn (fun t : ℝ ↦ η t • f t) (Set.Ioo 0 T) volume := by
    refine (hf.norm.const_mul M).mono'
      (hη.aestronglyMeasurable.restrict.smul hf.aestronglyMeasurable)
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

private lemma eq_of_forall_schwartz_compact_inner
    {w₁ w₂ : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)}
    (h : ∀ φ : 𝓢(ℝ, ℝ), HasCompactSupport (φ : ℝ → ℝ) →
      ⟪φ.toLp 2, w₁⟫_ℝ = ⟪φ.toLp 2, w₂⟫_ℝ) : w₁ = w₂ := by
  have hschwartz : ∀ φ : 𝓢(ℝ, ℝ), ⟪φ.toLp 2, w₁ - w₂⟫_ℝ = 0 := by
    let P : Set 𝓢(ℝ, ℝ) := {φ : 𝓢(ℝ, ℝ) | ⟪φ.toLp 2, w₁ - w₂⟫_ℝ = 0}
    have hclosed : IsClosed P :=
      isClosed_eq
        (continuous_inner.comp
          ((SchwartzMap.toLpCLM ℝ ℝ 2 volume).continuous.prodMk continuous_const))
        continuous_const
    have hsub : {φ : 𝓢(ℝ, ℝ) | HasCompactSupport (φ : ℝ → ℝ)} ⊆ P := fun φ hφc ↦ by
      change ⟪φ.toLp 2, w₁ - w₂⟫_ℝ = 0
      rw [inner_sub_right, h φ hφc, sub_self]
    intro φ
    exact closure_minimal hsub hclosed (SchwartzMap.dense_hasCompactSupport φ)
  have hall : ∀ g : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ), ⟪g, w₁ - w₂⟫_ℝ = 0 := by
    intro g
    refine DenseRange.induction_on (p := fun g ↦ ⟪g, w₁ - w₂⟫_ℝ = 0)
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top) g
      (isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const))
        continuous_const)
      hschwartz
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall (w₁ - w₂)))

/-- **Bochner temporal weak derivative on `ParabolicW142 T`**: the slice curve
`t ↦ parabolicValSlice T u t` has weak directional derivative `t ↦ parabolicDtSlice T u t` in
direction `1` on `(0, T)` in the Banach space `L²(ℝ)`. -/
theorem hasWeakLineDerivOn_parabolicSlice (T : ℝ) (u : ParabolicW142 T) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (⇑(parabolicValSlice T u)) (⇑(parabolicDtSlice T u)) (1 : ℝ) := by
  let U₀ := parabolicValSlice T u
  let U_dt := parabolicDtSlice T u
  have hU₀_int : IntegrableOn (⇑U₀) (Set.Ioo 0 T) volume := integrableOn_Ioo_bochner T U₀
  have hUdt_int : IntegrableOn (⇑U_dt) (Set.Ioo 0 T) volume := integrableOn_Ioo_bochner T U_dt
  rw [TauCeti.hasWeakLineDerivOn_iff hU₀_int.locallyIntegrableOn hUdt_int.locallyIntegrableOn]
  intro η hη hηc hηs
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
  have hdη_pt : ∀ t : ℝ, lineDeriv ℝ η t 1 = deriv η t := fun t ↦ by
    rw [(hη1.differentiable one_ne_zero t).lineDeriv_eq_fderiv, ← deriv]
  let ηS : 𝓢(ℝ, ℝ) := hηc.toSchwartzMap hη
  have hdη_cd : ContDiff ℝ ∞ (deriv η) := by
    rw [← funext (HasCompactSupport.toSchwartzMap_toFun hηc hη),
      ← funext (SchwartzMap.derivCLM_apply ℝ ηS)]
    exact ((SchwartzMap.derivCLM ℝ ℝ) ηS).smooth'
  have hdη_supp : HasCompactSupport (deriv η) := hηc.deriv
  have hdη_tsupp : tsupport (deriv η) ⊆ Set.Ioo 0 T := fun t ht ↦
    hηs (tsupport_deriv_subset ht)
  have hintL : Integrable (fun t : ℝ ↦ lineDeriv ℝ η t 1 • U₀ t) volume := by
    have hfun : (fun t : ℝ ↦ lineDeriv ℝ η t 1 • U₀ t) = fun t ↦ deriv η t • U₀ t :=
      funext fun t ↦ by rw [hdη_pt t]
    rw [hfun]
    exact integrable_smul_of_tsupport_subset_Ioo hU₀_int hdη_cd.continuous hdη_supp hdη_tsupp
  have hintR : Integrable (fun t : ℝ ↦ η t • U_dt t) volume :=
    integrable_smul_of_tsupport_subset_Ioo hUdt_int hη.continuous hηc hηs
  refine eq_of_forall_schwartz_compact_inner fun φ hφc ↦ ?_
  have hcommL : ⟪φ.toLp 2, ∫ t : ℝ, lineDeriv ℝ η t 1 • U₀ t⟫_ℝ =
      ∫ t : ℝ, deriv η t * ⟪φ.toLp 2, U₀ t⟫_ℝ := by
    change (innerSL ℝ (φ.toLp 2)) (∫ t : ℝ, lineDeriv ℝ η t 1 • U₀ t) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hintL]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [map_smul, hdη_pt t, smul_eq_mul, innerSL_apply_apply]
  have hcommR : ⟪φ.toLp 2, -∫ t : ℝ, η t • U_dt t⟫_ℝ =
      -∫ t : ℝ, η t * ⟪φ.toLp 2, U_dt t⟫_ℝ := by
    rw [inner_neg_right]
    congr 1
    change (innerSL ℝ (φ.toLp 2)) (∫ t : ℝ, η t • U_dt t) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hintR]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [map_smul, smul_eq_mul, innerSL_apply_apply]
  have htensor_mul : ∀ (V : BochnerTimeL2 T) (θ : ℝ → ℝ),
      ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Set.Ioo 0 T →
      ∫ z, bochnerSpaceTimeEquiv T V z * (φ z.1 * θ z.2) ∂spaceTimeMeasure T =
        ∫ t : ℝ, θ t * ⟪φ.toLp 2, V t⟫_ℝ := by
    intro V θ hθ hθc hθs
    let θS : 𝓢(ℝ, ℝ) := hθc.toSchwartzMap hθ
    have hθS : (θS : ℝ → ℝ) = θ := funext (HasCompactSupport.toSchwartzMap_toFun hθc hθ)
    have hθ_lp : MemLp θ 2 (timeMeasure T) := by
      rw [← hθS]; exact (θS.memLp 2 volume).restrict (Set.Ioc 0 T)
    have hprod : MemLp (fun z : ℝ × ℝ ↦ φ z.1 * θ z.2) 2 (spaceTimeMeasure T) := by
      rw [spaceTimeMeasure_def]; exact (φ.memLp 2 volume).mul_prod hθ_lp
    rw [integral_bochnerSpaceTimeEquiv_mul T V hprod, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    by_cases ht : t ∈ Set.Ioc 0 T
    · rw [Set.indicator_of_mem ht]
      have hmul : (fun x : ℝ ↦ V t x * (φ x * θ t)) = fun x : ℝ ↦ θ t * (φ x * V t x) := by
        ext x; ring
      rw [hmul, integral_const_mul, MeasureTheory.L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [φ.coeFn_toLp 2 volume] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    · have hθ0 : θ t = 0 := by
        by_contra hne
        exact ht (Ioo_subset_Ioc_self (hθs (subset_tsupport θ hne)))
      simp [Set.indicator_of_notMem ht, hθ0]
  rw [hcommL, hcommR,
    ← htensor_mul U₀ (deriv η) hdη_cd hdη_supp hdη_tsupp,
    ← htensor_mul U_dt η hη hηc hηs,
    bochnerSpaceTimeEquiv_parabolicValSlice, bochnerSpaceTimeEquiv_parabolicDtSlice]
  have hdt_prod : ∀ z : ℝ × ℝ, deriv (fun t ↦ φ z.1 * η t) z.2 = φ z.1 * deriv η z.2 :=
    fun z ↦ deriv_const_mul (φ z.1) (hη1.differentiable one_ne_zero z.2)
  have hcongr : (fun z : ℝ × ℝ ↦ u.val z * (φ z.1 * deriv η z.2)) =
      fun z : ℝ × ℝ ↦ u.val z * deriv (fun t ↦ φ z.1 * η t) z.2 := by
    ext z; rw [hdt_prod z]
  have hφ_cd : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ φ z.1 * η z.2) :=
    (φ.smooth'.comp contDiff_fst).mul (hη.comp contDiff_snd)
  have hφ_supp : HasCompactSupport (fun z : ℝ × ℝ ↦ φ z.1 * η z.2) :=
    HasCompactSupport.of_support_subset_isCompact (hφc.isCompact.prod hηc.isCompact) fun z hz ↦
      ⟨subset_tsupport φ (left_ne_zero_of_mul hz),
        subset_tsupport η (right_ne_zero_of_mul hz)⟩
  have hφ_tsupp : tsupport (fun z : ℝ × ℝ ↦ φ z.1 * η z.2) ⊆ Set.univ ×ˢ Set.Ioo 0 T := by
    have hs : Function.support (fun z : ℝ × ℝ ↦ φ z.1 * η z.2) ⊆ Set.univ ×ˢ tsupport η :=
      fun z hz ↦ ⟨trivial, subset_tsupport η (right_ne_zero_of_mul hz)⟩
    exact (closure_minimal hs (isClosed_univ.prod (isClosed_tsupport η))).trans
      (Set.prod_mono Subset.rfl hηs)
  rw [hcongr]
  exact u.hasWeakDt (fun z ↦ φ z.1 * η z.2) hφ_cd hφ_supp hφ_tsupp

/-- Canonical continuous representative in `C([0, T]; L²(ℝ))` of `u ∈ ParabolicW142 T` for
`0 < T`. -/
def parabolicTrace (T : ℝ) (_hT : 0 < T) (u : ParabolicW142 T) :
    ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  Classical.choose <|
    (hasWeakLineDerivOn_parabolicSlice T u).exists_continuousOn_ae_eq
      (integrableOn_Ioo_bochner T (parabolicDtSlice T u))

/-- `parabolicTrace T hT u` is continuous on `[0, T]` with values in `L²(ℝ)`. -/
theorem continuousOn_parabolicTrace {T : ℝ} (hT : 0 < T) (u : ParabolicW142 T) :
    ContinuousOn (parabolicTrace T hT u) (Set.Icc 0 T) :=
  (Classical.choose_spec <|
    (hasWeakLineDerivOn_parabolicSlice T u).exists_continuousOn_ae_eq
      (integrableOn_Ioo_bochner T (parabolicDtSlice T u))).1

/-- Almost everywhere on `(0, T]`, `parabolicValSlice T u` agrees with `parabolicTrace T hT u`. -/
theorem ae_eq_parabolicTrace {T : ℝ} (hT : 0 < T) (u : ParabolicW142 T) :
    (parabolicValSlice T u : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) =ᵐ[timeMeasure T]
      parabolicTrace T hT u := by
  have hspec := (Classical.choose_spec <|
    (hasWeakLineDerivOn_parabolicSlice T u).exists_continuousOn_ae_eq
      (integrableOn_Ioo_bochner T (parabolicDtSlice T u))).2
  let g : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) := ⇑(parabolicValSlice T u)
  change g =ᵐ[timeMeasure T] parabolicTrace T hT u
  rwa [timeMeasure_eq_restrict_Ioo T]

/-- Uniqueness of the continuous `L²(ℝ)` trace on `[0, T]`: any curve `w` continuous on `[0, T]`
that agrees a.e. on `(0, T]` with `parabolicValSlice T u` coincides everywhere on `[0, T]` with
`parabolicTrace T hT u`. -/
theorem parabolicTrace_eqOn_of_continuousOn {T : ℝ} (hT : 0 < T) (u : ParabolicW142 T)
    {w : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)}
    (hw : ContinuousOn w (Set.Icc 0 T))
    (hae : (parabolicValSlice T u : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[timeMeasure T] w) :
    Set.EqOn (parabolicTrace T hT u) w (Set.Icc 0 T) := by
  have hae_both : parabolicTrace T hT u =ᵐ[timeMeasure T] w :=
    (ae_eq_parabolicTrace hT u).symm.trans hae
  rw [timeMeasure_eq_restrict_Ioo T] at hae_both
  exact (Measure.eqOn_open_of_ae_eq hae_both isOpen_Ioo
    ((continuousOn_parabolicTrace hT u).mono Ioo_subset_Icc_self)
    (hw.mono Ioo_subset_Icc_self)).of_subset_closure
    (continuousOn_parabolicTrace hT u) hw Ioo_subset_Icc_self (closure_Ioo hT.ne).ge

/-- **Fundamental theorem of calculus for `parabolicTrace`**: for all `s, t ∈ [0, T]`,
`parabolicTrace T hT u t - parabolicTrace T hT u s = ∫ r in s..t, parabolicDtSlice T u r`. -/
theorem parabolicTrace_sub_eq_integral {T : ℝ} (hT : 0 < T) (u : ParabolicW142 T)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    parabolicTrace T hT u t - parabolicTrace T hT u s =
      ∫ r in s..t, parabolicDtSlice T u r := by
  have hspec := (Classical.choose_spec <|
    (hasWeakLineDerivOn_parabolicSlice T u).exists_continuousOn_ae_eq
      (integrableOn_Ioo_bochner T (parabolicDtSlice T u))).2
  exact ((hasWeakLineDerivOn_parabolicSlice T u).integral_eq_sub
    (integrableOn_Ioo_bochner T (parabolicDtSlice T u))
    (continuousOn_parabolicTrace hT u) hspec hs ht).symm

theorem parabolicTrace_zero {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    parabolicTrace T hT 0 t = 0 := by
  refine parabolicTrace_eqOn_of_continuousOn hT 0 continuousOn_const ?_ ht
  rw [parabolicValSlice_zero]
  exact MeasureTheory.Lp.coeFn_zero _ 2 (timeMeasure T)

theorem parabolicTrace_add {T : ℝ} (hT : 0 < T) (u v : ParabolicW142 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    parabolicTrace T hT (u + v) t = parabolicTrace T hT u t + parabolicTrace T hT v t := by
  refine parabolicTrace_eqOn_of_continuousOn hT (u + v)
    ((continuousOn_parabolicTrace hT u).add (continuousOn_parabolicTrace hT v)) ?_ ht
  rw [parabolicValSlice_add]
  filter_upwards [MeasureTheory.Lp.coeFn_add (parabolicValSlice T u) (parabolicValSlice T v),
    ae_eq_parabolicTrace hT u, ae_eq_parabolicTrace hT v] with s hs hu hv
  exact hs.trans (by rw [Pi.add_apply, hu, hv]; rfl)

theorem parabolicTrace_sub {T : ℝ} (hT : 0 < T) (u v : ParabolicW142 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    parabolicTrace T hT (u - v) t = parabolicTrace T hT u t - parabolicTrace T hT v t := by
  refine parabolicTrace_eqOn_of_continuousOn hT (u - v)
    ((continuousOn_parabolicTrace hT u).sub (continuousOn_parabolicTrace hT v)) ?_ ht
  rw [parabolicValSlice_sub]
  filter_upwards [MeasureTheory.Lp.coeFn_sub (parabolicValSlice T u) (parabolicValSlice T v),
    ae_eq_parabolicTrace hT u, ae_eq_parabolicTrace hT v] with s hs hu hv
  exact hs.trans (by rw [Pi.sub_apply, hu, hv]; rfl)

/-- Canonical initial condition `u(·, 0) = u₀` in `L²(ℝ)` (`\label{ic}`). -/
def HasInitialCondition {T : ℝ} (hT : 0 < T) (u : ParabolicW142 T)
    (u₀ : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) : Prop :=
  parabolicTrace T hT u 0 = u₀

theorem hasInitialCondition_def {T : ℝ} (hT : 0 < T) (u : ParabolicW142 T)
    (u₀ : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    HasInitialCondition hT u u₀ = (parabolicTrace T hT u 0 = u₀) := by
  unfold HasInitialCondition; rfl

/-- Intrinsic characterization of `HasInitialCondition` independent of representative choice. -/
theorem hasInitialCondition_iff_exists_continuousOn {T : ℝ} (hT : 0 < T) (u : ParabolicW142 T)
    (u₀ : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    HasInitialCondition hT u u₀ ↔
      ∃ w : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ),
        ContinuousOn w (Set.Icc 0 T) ∧
          (parabolicValSlice T u : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[timeMeasure T] w ∧
          w 0 = u₀ := by
  constructor
  · intro h
    exact ⟨parabolicTrace T hT u, continuousOn_parabolicTrace hT u, ae_eq_parabolicTrace hT u, h⟩
  · rintro ⟨w, hw, hae, hw0⟩
    unfold HasInitialCondition
    rw [parabolicTrace_eqOn_of_continuousOn hT u hw hae ⟨le_rfl, hT.le⟩, hw0]

/-! ### Section 2: Bochner-to-`W^{1,(4,2)}` synthesis constructor (`parabolicW142OfBochner`) -/

private lemma memLp_spaceTime_of_contDiff_compactSupport (T : ℝ) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) (hsupp : HasCompactSupport g) :
    MemLp g 2 (spaceTimeMeasure T) := by
  let K := tsupport g
  have hle : spaceTimeMeasure T ≤ (volume : Measure (ℝ × ℝ)) := by
    rw [spaceTimeMeasure_def, Measure.volume_eq_prod]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hfin : Fact (spaceTimeMeasure T K < ⊤) :=
    ⟨lt_of_le_of_lt (hle K) hsupp.isCompact.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hg
  have hmemK : MemLp g 2 ((spaceTimeMeasure T).restrict K) :=
    MemLp.of_bound hg.aestronglyMeasurable.restrict C (.of_forall hC)
  have hind : K.indicator g = g := Set.indicator_eq_self.mpr fun z hz ↦ by
    by_contra hzK; exact hz (image_eq_zero_of_notMem_tsupport hzK)
  rw [← hind]
  exact (memLp_indicator_iff_restrict
    hsupp.isCompact.isClosed.measurableSet.nullMeasurableSet).mpr hmemK

private lemma integrable_fst_lp_mul_compactSupport {T : ℝ}
    (v : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g) :
    Integrable (fun z : ℝ × ℝ ↦ v z.1 * g z) (spaceTimeMeasure T) := by
  let Kx : Set ℝ := Prod.fst '' tsupport g
  have hKx_comp : IsCompact Kx := hsupp.isCompact.image continuous_fst
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hg
  have hv_loc : LocallyIntegrable v volume :=
    (MeasureTheory.Lp.memLp v).locallyIntegrable (by norm_num)
  have hv_Kx : Integrable (Kx.indicator fun x : ℝ ↦ ‖v x‖) volume :=
    (integrable_indicator_iff hKx_comp.isClosed.measurableSet).mpr
      (hv_loc.integrableOn_isCompact hKx_comp).norm
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hdom : Integrable
      (fun z : ℝ × ℝ ↦ Kx.indicator (fun x : ℝ ↦ ‖v x‖) z.1 * C)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) :=
    hv_Kx.mul_prod (integrable_const C)
  rw [spaceTimeMeasure_def]
  refine hdom.mono'
    ((MeasureTheory.Lp.aestronglyMeasurable v).comp_fst.mul hg.aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs (v z.1)]
  by_cases hz : z ∈ tsupport g
  · have hzx : z.1 ∈ Kx := ⟨z, hz, rfl⟩
    rw [Set.indicator_of_mem hzx, Real.norm_eq_abs (v z.1)]
    exact mul_le_mul_of_nonneg_left (hC z) (abs_nonneg _)
  · have hgz : g z = 0 := image_eq_zero_of_notMem_tsupport hz
    rw [hgz, norm_zero, mul_zero]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
      (le_trans (norm_nonneg (g 0)) (hC 0))

private lemma integrable_spaceTime_lp_on_strip {T : ℝ}
    (w : MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T))
    {Kx : Set ℝ} (hKx : IsCompact Kx) :
    Integrable (fun z : ℝ × ℝ ↦ (Kx ×ˢ Set.univ).indicator (fun q ↦ ‖w q‖) z)
      (spaceTimeMeasure T) := by
  have hfin_t : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hmeas_strip : MeasurableSet (Kx ×ˢ (Set.univ : Set ℝ)) :=
    hKx.isClosed.measurableSet.prod MeasurableSet.univ
  have hind_mem : MemLp ((Kx ×ˢ Set.univ).indicator fun _ : ℝ × ℝ ↦ (1 : ℝ)) 2
      (spaceTimeMeasure T) := by
    refine memLp_indicator_const 2 hmeas_strip.nullMeasurableSet (1 : ℝ) (.inr ?_)
    rw [spaceTimeMeasure_def, Measure.prod_prod]
    exact ENNReal.mul_ne_top hKx.measure_lt_top.ne (measure_ne_top _ _)
  have hprod := (MeasureTheory.Lp.memLp w).norm.integrable_mul hind_mem
  refine hprod.congr (.of_forall fun z ↦ ?_)
  dsimp only
  by_cases hz : z ∈ Kx ×ˢ (Set.univ : Set ℝ)
  · simp [hz]
  · simp [hz]

/-- **Bochner synthesis constructor for `ParabolicW142 T`**: given `0 < T`, initial state
`u₀_lp ∈ L²(ℝ)`, and Bochner curves `U U_dx4 U_dt : BochnerTimeL2 T` satisfying
1. `U t = u₀_lp + ∫ r in 0..t, U_dt r` for a.e. `t ∈ (0, T]`, and
2. `realFourierLp (U_dx4 t) p = p⁴ * realFourierLp (U t) p` for a.e. `t ∈ (0, T]` and a.e. `p ∈ ℝ`,
assembles the corresponding element of `W^{1,(4,2)}(ℝ × [0, T])`. -/
def parabolicW142OfBochner {T : ℝ} (hT : 0 < T)
    (u₀_lp : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))
    (U U_dx4 U_dt : BochnerTimeL2 T)
    (hu_ftc : ∀ᵐ t ∂timeMeasure T, U t = u₀_lp + ∫ r in (0 : ℝ)..t, U_dt r)
    (hdx4_four : ∀ᵐ t ∂timeMeasure T, ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (U_dx4 t) p = (p : ℂ) ^ 4 * realFourierLp (U t) p) :
    ParabolicW142 T where
  val := bochnerSpaceTimeEquiv T U
  dx4 := bochnerSpaceTimeEquiv T U_dx4
  dt := bochnerSpaceTimeEquiv T U_dt
  hasWeakDx4 := fun φ hφ hsupp _hsub ↦ by
    have hmem_φ : MemLp φ 2 (spaceTimeMeasure T) :=
      memLp_spaceTime_of_contDiff_compactSupport T hφ.continuous hsupp
    have hmem_dx4 : MemLp (fun z : ℝ × ℝ ↦ iteratedDeriv 4 (fun x ↦ φ (x, z.2)) z.1) 2
        (spaceTimeMeasure T) := by
      let m : Fin 4 → ℝ × ℝ := fun _ ↦ (1, 0)
      have heq : (fun z : ℝ × ℝ ↦ iteratedDeriv 4 (fun x ↦ φ (x, z.2)) z.1) =
          fun z : ℝ × ℝ ↦ iteratedFDeriv ℝ 4 φ z m := by
        ext ⟨x, t⟩
        have hrec : ∀ n : ℕ, ∀ y : ℝ, iteratedDeriv n (fun s ↦ φ (s, t)) y =
            iteratedFDeriv ℝ n φ (y, t) (fun _ ↦ (1, 0)) := by
          intro n
          induction n with
          | zero => intro y; simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
          | succ n ih =>
              intro y
              rw [iteratedDeriv_succ]
              have hf : (fun s ↦ iteratedDeriv n (fun u ↦ φ (u, t)) s) =
                  fun s ↦ iteratedFDeriv ℝ n φ (s, t) (fun _ ↦ (1, 0)) := funext ih
              change deriv (fun s ↦ iteratedDeriv n (fun u ↦ φ (u, t)) s) y = _
              rw [hf]
              let mn : Fin n → ℝ × ℝ := fun _ ↦ (1, 0)
              have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ n φ) (y, t) :=
                hφ.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n) (y, t)
              have hd2 : HasFDerivAt (fun s : ℝ ↦ (s, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) y :=
                (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
              have hd3 :=
                (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ × ℝ) ℝ mn).hasFDerivAt
                  (x := iteratedFDeriv ℝ n φ (y, t))
              have hc := (hd3.comp y (hd1.hasFDerivAt.comp y hd2)).hasDerivAt.deriv
              exact hc.trans (by
                simp only [comp_apply, ContinuousMultilinearMap.apply_apply,
                  ContinuousLinearMap.inl_apply, iteratedFDeriv_succ_apply_left]; rfl)
        exact hrec 4 x
      rw [heq]
      have hcont : Continuous (fun z : ℝ × ℝ ↦ iteratedFDeriv ℝ 4 φ z m) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 ↦ ℝ × ℝ) ℝ m).continuous.comp
          ((hφ.of_le (by decide) : ContDiff ℝ 4 φ).continuous_iteratedFDeriv le_rfl)
      have hsupp4 : HasCompactSupport (fun z : ℝ × ℝ ↦ iteratedFDeriv ℝ 4 φ z m) :=
        (hsupp.iteratedFDeriv (𝕜 := ℝ) 4).comp_left
          (g := fun A : ContinuousMultilinearMap ℝ _ ℝ ↦ A m) rfl
      exact memLp_spaceTime_of_contDiff_compactSupport T hcont hsupp4
    rw [integral_bochnerSpaceTimeEquiv_mul T U hmem_dx4,
      integral_bochnerSpaceTimeEquiv_mul T U_dx4 hmem_φ]
    refine integral_congr_ae ?_
    filter_upwards [hdx4_four] with t ht4
    let φt : ℝ → ℝ := fun x ↦ φ (x, t)
    have hφt_cd : ContDiff ℝ ∞ φt := hφ.comp (contDiff_id.prodMk contDiff_const)
    have hφt_supp : HasCompactSupport φt :=
      HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_fst)
        fun x hx ↦ ⟨(x, t), subset_tsupport φ hx, rfl⟩
    let φS : 𝓢(ℝ, ℝ) := hφt_supp.toSchwartzMap hφt_cd
    have hφS_eq : (φS : ℝ → ℝ) = φt :=
      funext (HasCompactSupport.toSchwartzMap_toFun hφt_supp hφt_cd)
    have hiter_eq : ∀ i : ℕ, iteratedDeriv i (φS : ℝ → ℝ) =
        (((SchwartzMap.derivCLM ℝ ℝ)^[i] φS) : ℝ → ℝ) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
          ext x
          rw [iteratedDeriv_succ, Function.iterate_succ', Function.comp_apply,
            SchwartzMap.derivCLM_apply, ih]
    let wφ : SpaceH4 := h4OfContDiff φS (φS.smooth'.of_le (by decide)) fun i _ ↦ by
      rw [hiter_eq i]
      exact ((SchwartzMap.derivCLM ℝ ℝ)^[i] φS).memLp 2 volume
    have hLHS : ∫ x : ℝ, U t x * iteratedDeriv 4 (fun x ↦ φ (x, t)) x =
        ⟪realFourierLp (U t), realFourierLp (h4FourthDerivLp wφ)⟫_ℝ := by
      rw [realFourierLp.inner_map_map (U t) (h4FourthDerivLp wφ), MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_h4FourthDerivLp_h4OfContDiff_ae _ _ _] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, hφS_eq, mul_comm]
    have hRHS : ∫ x : ℝ, U_dx4 t x * φ (x, t) =
        ⟪realFourierLp (U_dx4 t), realFourierLp (h4ValueLp wφ)⟫_ℝ := by
      rw [realFourierLp.inner_map_map (U_dx4 t) (h4ValueLp wφ), MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_h4ValueLp_h4OfContDiff_ae _ _ _] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, hφS_eq, mul_comm]
    rw [hLHS, hRHS, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    have hw4_four : ∀ᵐ p ∂(volume : Measure ℝ),
        realFourierLp (h4FourthDerivLp wφ) p =
          (p : ℂ) ^ 4 * realFourierLp (h4ValueLp wφ) p := by
      rw [realFourierLp_eq_bochnerPlancherel, realFourierLp_eq_bochnerPlancherel]
      exact bochnerFourier_h4FourthDerivLp_ae wφ
    filter_upwards [ht4, hw4_four] with p hpU hpφ
    rw [Complex.inner, Complex.inner, hpU, hpφ, map_mul, map_pow, Complex.conj_ofReal]
    congr 1
    ring
  hasWeakDt := fun φ hφ hsupp hsub ↦ by
    have hUdt_int : IntegrableOn (⇑U_dt) (Set.Ioo 0 T) volume := integrableOn_Ioo_bochner T U_dt
    have hmem_φ : MemLp φ 2 (spaceTimeMeasure T) :=
      memLp_spaceTime_of_contDiff_compactSupport T hφ.continuous hsupp
    let φ_dt : ℝ × ℝ → ℝ := fun z ↦ deriv (fun s ↦ φ (z.1, s)) z.2
    have hφ_dt_eq : φ_dt = fun z : ℝ × ℝ ↦ fderiv ℝ φ z (0, 1) := by
      ext ⟨x, t⟩
      have hd1 : DifferentiableAt ℝ φ (x, t) :=
        (hφ.of_le (by exact_mod_cast le_top)).differentiable one_ne_zero (x, t)
      have hd2 : HasFDerivAt (fun s : ℝ ↦ (x, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
        (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
      simpa only [Function.comp_def, comp_apply, ContinuousLinearMap.inr_apply] using
        (hd1.hasFDerivAt.comp t hd2).hasDerivAt.deriv
    have hφ_dt_cont : Continuous φ_dt := by
      rw [hφ_dt_eq]
      exact ((hφ.of_le (by exact_mod_cast le_top)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const
    have hφ_dt_supp : HasCompactSupport φ_dt := by
      rw [hφ_dt_eq]
      exact (hsupp.fderiv ℝ).comp_left (g := fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) rfl
    have hmem_dt : MemLp φ_dt 2 (spaceTimeMeasure T) :=
      memLp_spaceTime_of_contDiff_compactSupport T hφ_dt_cont hφ_dt_supp
    have hφ_bdry0 : ∀ x : ℝ, φ (x, 0) = 0 := fun x ↦ by
      by_contra hne
      exact lt_irrefl (0 : ℝ) (hsub (subset_tsupport φ hne)).2.1
    have hφ_bdryT : ∀ x : ℝ, φ (x, T) = 0 := fun x ↦ by
      by_contra hne
      exact lt_irrefl T (hsub (subset_tsupport φ hne)).2.2
    have hmem_Φ' : ∀ t : ℝ, MemLp (fun x : ℝ ↦ φ_dt (x, t)) 2 volume := fun t ↦ by
      let ft : ℝ → ℝ := fun x ↦ φ_dt (x, t)
      have hc : Continuous ft :=
        hφ_dt_cont.comp (continuous_id.prodMk continuous_const)
      have hs : HasCompactSupport ft :=
        HasCompactSupport.of_support_subset_isCompact
          (hφ_dt_supp.isCompact.image continuous_fst)
          fun x hx ↦ ⟨(x, t), subset_tsupport φ_dt hx, rfl⟩
      let K := tsupport ft
      have hfin : Fact (volume K < ⊤) := ⟨hs.isCompact.measure_lt_top⟩
      obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
      have hmemK : MemLp ft 2 (volume.restrict K) :=
        MemLp.of_bound hc.aestronglyMeasurable.restrict C (.of_forall hC)
      have hind : K.indicator ft = ft :=
        Set.indicator_eq_self.mpr fun x hx ↦ by
          by_contra hxK; exact hx (image_eq_zero_of_notMem_tsupport (f := ft) hxK)
      change MemLp ft 2 volume
      rw [← hind]
      exact (memLp_indicator_iff_restrict
        hs.isCompact.isClosed.measurableSet.nullMeasurableSet).mpr hmemK
    let Φ' : ℝ → MeasureTheory.Lp ℝ 2 volume := fun t ↦ (hmem_Φ' t).toLp (fun x ↦ φ_dt (x, t))
    have hΦ'_inner : ∀ (v : MeasureTheory.Lp ℝ 2 volume) (t : ℝ),
        ⟪v, Φ' t⟫_ℝ = ∫ x : ℝ, v x * φ_dt (x, t) := by
      intro v t
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hmem_Φ' t).coeFn_toLp] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
    rw [integral_bochnerSpaceTimeEquiv_mul T U hmem_dt]
    have hsplit_t : ∫ t in Set.Ioc 0 T, ∫ x : ℝ, U t x * φ_dt (x, t) =
        (∫ t in Set.Ioc 0 T, ∫ x : ℝ, u₀_lp x * φ_dt (x, t)) +
          ∫ t in Set.Ioc 0 T, ∫ r in Set.Ioc 0 t, ∫ x : ℝ, U_dt r x * φ_dt (x, t) := by
      have hu0_int_t : Integrable (fun t : ℝ ↦ ∫ x : ℝ, u₀_lp x * φ_dt (x, t))
          (timeMeasure T) := by
        have h2d := integrable_fst_lp_mul_compactSupport (T := T) u₀_lp hφ_dt_cont hφ_dt_supp
        rw [spaceTimeMeasure_def] at h2d
        exact h2d.integral_prod_right
      have hprim_eq : ∀ᵐ t ∂timeMeasure T,
          ∫ x : ℝ, U t x * φ_dt (x, t) =
            (∫ x : ℝ, u₀_lp x * φ_dt (x, t)) +
              ∫ r in Set.Ioc 0 t, ∫ x : ℝ, U_dt r x * φ_dt (x, t) := by
        filter_upwards [hu_ftc, ae_restrict_mem measurableSet_Ioc] with t ht ht_mem
        rw [← hΦ'_inner (U t) t, ht, inner_add_left, hΦ'_inner u₀_lp t]
        congr 1
        have hint_ivl : IntervalIntegrable (⇑U_dt) volume 0 t :=
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hUdt_int).mono_set
            (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT.le]; exact ⟨ht_mem.1.le, ht_mem.2⟩))
        have hcomm : ⟪∫ r in (0 : ℝ)..t, U_dt r, Φ' t⟫_ℝ =
            ∫ r in (0 : ℝ)..t, ⟪U_dt r, Φ' t⟫_ℝ := by
          rw [real_inner_comm]
          change (innerSL ℝ (Φ' t)) (∫ r in (0 : ℝ)..t, U_dt r) = _
          rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hint_ivl]
          exact intervalIntegral.integral_congr fun r _ ↦ by
            rw [innerSL_apply_apply, real_inner_comm]
        rw [hcomm, intervalIntegral.integral_of_le ht_mem.1.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ hΦ'_inner (U_dt r) t
      have htotal_int : Integrable (fun t : ℝ ↦ ∫ x : ℝ, U t x * φ_dt (x, t)) (timeMeasure T) := by
        let gU : ℝ × ℝ → ℝ := ⇑(bochnerSpaceTimeEquiv T U)
        have h2d : Integrable (fun z ↦ gU z * φ_dt z) (spaceTimeMeasure T) :=
          (MeasureTheory.Lp.memLp (bochnerSpaceTimeEquiv T U)).integrable_mul hmem_dt
        rw [spaceTimeMeasure_def] at h2d
        refine h2d.integral_prod_right.congr ?_
        filter_upwards [ae_slice_bochnerSpaceTimeEquiv T U] with t ht
        refine integral_congr_ae ?_
        filter_upwards [ht] with x hx
        rw [← hx]
      have hprim_int : Integrable
          (fun t : ℝ ↦ ∫ r in Set.Ioc 0 t, ∫ x : ℝ, U_dt r x * φ_dt (x, t)) (timeMeasure T) := by
        refine (htotal_int.sub hu0_int_t).congr ?_
        filter_upwards [hprim_eq] with t ht
        change (∫ x : ℝ, U t x * φ_dt (x, t)) - (∫ x : ℝ, u₀_lp x * φ_dt (x, t)) = _
        linarith
      rw [integral_congr_ae hprim_eq, integral_add hu0_int_t hprim_int]
    have hterm0 : ∫ t in Set.Ioc 0 T, ∫ x : ℝ, u₀_lp x * φ_dt (x, t) = 0 := by
      have h2d := integrable_fst_lp_mul_compactSupport (T := T) u₀_lp hφ_dt_cont hφ_dt_supp
      have h2d' : Integrable (fun z : ℝ × ℝ ↦ u₀_lp z.1 * φ_dt z)
          ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) := by
        rwa [spaceTimeMeasure_def] at h2d
      rw [← integral_spaceTimeMeasure_eq T h2d, spaceTimeMeasure_def, integral_prod _ h2d']
      refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
      change (∫ t in Set.Ioc 0 T, u₀_lp x * φ_dt (x, t)) = 0
      have hpull : (∫ t in Set.Ioc 0 T, u₀_lp x * φ_dt (x, t)) =
          u₀_lp x * ∫ t in (0 : ℝ)..T, deriv (fun s ↦ φ (x, s)) t := by
        rw [intervalIntegral.integral_of_le hT.le, ← integral_const_mul]
      rw [hpull]
      have hx_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ φ (x, s)) :=
        hφ.comp (contDiff_const.prodMk contDiff_id)
      have hx_c1 : ContDiff ℝ 1 (fun s : ℝ ↦ φ (x, s)) := hx_cd.of_le (by exact_mod_cast le_top)
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun s _ ↦ hx_c1.differentiable one_ne_zero s)
        ((hx_c1.continuous_deriv le_rfl).intervalIntegrable 0 T),
        hφ_bdryT x, hφ_bdry0 x, sub_self, mul_zero]
    -- 3D Fubini on (spaceTimeMeasure T).prod (timeMeasure T)
    have hterm1 : ∫ t in Set.Ioc 0 T, ∫ r in Set.Ioc 0 t, ∫ x : ℝ, U_dt r x * φ_dt (x, t) =
        -∫ z, bochnerSpaceTimeEquiv T U_dt z * φ z ∂spaceTimeMeasure T := by
      let g_dt := bochnerSpaceTimeEquiv T U_dt
      let tri : Set ((ℝ × ℝ) × ℝ) := {q | q.1.2 ≤ q.2}
      have htri_meas : MeasurableSet tri :=
        measurableSet_le (measurable_snd.comp measurable_fst) measurable_snd
      let H3 : (ℝ × ℝ) × ℝ → ℝ :=
        tri.indicator fun q ↦ g_dt q.1 * φ_dt (q.1.1, q.2)
      let Kx : Set ℝ := Prod.fst '' tsupport φ_dt
      have hKx_comp : IsCompact Kx := hφ_dt_supp.isCompact.image continuous_fst
      obtain ⟨C, hC⟩ := hφ_dt_supp.exists_bound_of_continuous hφ_dt_cont
      have hdom_st := integrable_spaceTime_lp_on_strip g_dt hKx_comp
      have hdom_3 : Integrable
          (fun q : (ℝ × ℝ) × ℝ ↦
            (Kx ×ˢ Set.univ).indicator (fun z ↦ ‖g_dt z‖) q.1 * C)
          ((spaceTimeMeasure T).prod (timeMeasure T)) :=
        hdom_st.mul_prod (integrable_const C)
      have hH3_int : Integrable H3 ((spaceTimeMeasure T).prod (timeMeasure T)) := by
        have hH3_meas : AEStronglyMeasurable H3 ((spaceTimeMeasure T).prod (timeMeasure T)) :=
          ((MeasureTheory.Lp.aestronglyMeasurable g_dt).comp_fst.mul
            (hφ_dt_cont.comp ((continuous_fst.comp continuous_fst).prodMk
              continuous_snd)).aestronglyMeasurable).indicator htri_meas
        refine hdom_3.mono' hH3_meas (.of_forall fun q ↦ ?_)
        dsimp only [H3]
        by_cases hq_tri : q ∈ tri
        · rw [Set.indicator_of_mem hq_tri, norm_mul]
          by_cases hq_supp : (q.1.1, q.2) ∈ tsupport φ_dt
          · have hmem_strip : q.1 ∈ Kx ×ˢ (Set.univ : Set ℝ) :=
              ⟨⟨(q.1.1, q.2), hq_supp, rfl⟩, trivial⟩
            rw [Set.indicator_of_mem hmem_strip]
            exact mul_le_mul_of_nonneg_left (hC (q.1.1, q.2)) (norm_nonneg _)
          · have h0 : φ_dt (q.1.1, q.2) = 0 := image_eq_zero_of_notMem_tsupport hq_supp
            rw [h0, norm_zero, mul_zero]
            exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
              (le_trans (norm_nonneg (φ_dt 0)) (hC 0))
        · rw [Set.indicator_of_notMem hq_tri, norm_zero]
          exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
            (le_trans (norm_nonneg (φ_dt 0)) (hC 0))
      -- Integrate H3 in both orders
      have horder_t : ∫ q, H3 q ∂((spaceTimeMeasure T).prod (timeMeasure T)) =
          ∫ t in Set.Ioc 0 T, ∫ r in Set.Ioc 0 t, ∫ x : ℝ, U_dt r x * φ_dt (x, t) := by
        rw [integral_prod_symm H3 hH3_int]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        have hst_t : Integrable (fun z : ℝ × ℝ ↦ H3 (z, t)) (spaceTimeMeasure T) := by
          refine (hdom_st.mul_const C).mono'
            (((MeasureTheory.Lp.aestronglyMeasurable g_dt).mul
              (hφ_dt_cont.comp (continuous_fst.prodMk continuous_const)).aestronglyMeasurable
              ).indicator (measurableSet_le measurable_snd measurable_const))
            (.of_forall fun z ↦ ?_)
          dsimp only [H3]
          by_cases hzt : (z, t) ∈ tri
          · rw [Set.indicator_of_mem hzt, norm_mul]
            by_cases hzs : (z.1, t) ∈ tsupport φ_dt
            · have hm : z ∈ Kx ×ˢ (Set.univ : Set ℝ) := ⟨⟨(z.1, t), hzs, rfl⟩, trivial⟩
              rw [Set.indicator_of_mem hm]
              exact mul_le_mul_of_nonneg_left (hC (z.1, t)) (norm_nonneg _)
            · rw [image_eq_zero_of_notMem_tsupport hzs, norm_zero, mul_zero]
              exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
                (le_trans (norm_nonneg (φ_dt 0)) (hC 0))
          · rw [Set.indicator_of_notMem hzt, norm_zero]
            exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
              (le_trans (norm_nonneg (φ_dt 0)) (hC 0))
        rw [integral_spaceTimeMeasure_eq T hst_t]
        have hslice_eq : ∀ᵐ r ∂timeMeasure T,
            ∫ x : ℝ, H3 ((x, r), t) =
              (Set.Ioc 0 t).indicator (fun s ↦ ∫ x : ℝ, U_dt s x * φ_dt (x, t)) r := by
          filter_upwards [ae_slice_bochnerSpaceTimeEquiv T U_dt,
            ae_restrict_mem measurableSet_Ioc] with r hr hr_mem
          by_cases hrt : r ≤ t
          · have hmem_t : r ∈ Set.Ioc 0 t := ⟨hr_mem.1, hrt⟩
            rw [Set.indicator_of_mem hmem_t]
            refine integral_congr_ae ?_
            filter_upwards [hr] with x hx
            have hmem_tri : ((x, r), t) ∈ tri := hrt
            dsimp only [H3]
            rw [Set.indicator_of_mem hmem_tri, hx]
          · have hnot_t : r ∉ Set.Ioc 0 t := fun hm ↦ hrt hm.2
            rw [Set.indicator_of_notMem hnot_t]
            refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
            have hnot_tri : ((x, r), t) ∉ tri := hrt
            dsimp only [H3]
            rw [Set.indicator_of_notMem hnot_tri]; rfl
        rw [integral_congr_ae hslice_eq, integral_indicator measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc]
        have hinter : Set.Ioc 0 t ∩ Set.Ioc 0 T = Set.Ioc 0 t :=
          Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right ht.2)
        rw [hinter]
      have horder_zr : ∫ q, H3 q ∂((spaceTimeMeasure T).prod (timeMeasure T)) =
          -∫ z, g_dt z * φ z ∂spaceTimeMeasure T := by
        rw [integral_prod H3 hH3_int, ← integral_neg]
        refine integral_congr_ae ?_
        have hmem_zr : ∀ᵐ z ∂spaceTimeMeasure T, z.2 ∈ Set.Ioc 0 T := by
          rw [spaceTimeMeasure_def]
          exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [hmem_zr] with z hz
        have h_ind : ∫ t in Set.Ioc 0 T, H3 (z, t) =
            ∫ t in Set.Icc z.2 T ∩ Set.Ioc 0 T, g_dt z * φ_dt (z.1, t) := by
          rw [← Measure.restrict_restrict isClosed_Icc.measurableSet,
            ← integral_indicator isClosed_Icc.measurableSet]
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          dsimp only [H3]
          by_cases hzt : z.2 ≤ t
          · have hm1 : (z, t) ∈ tri := hzt
            have hm2 : t ∈ Set.Icc z.2 T := ⟨hzt, ht.2⟩
            rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
          · have hm1 : (z, t) ∉ tri := hzt
            have hm2 : t ∉ Set.Icc z.2 T := fun hm ↦ hzt hm.1
            rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
        have hset_eq : Set.Icc z.2 T ∩ Set.Ioc 0 T = Set.Icc z.2 T :=
          Set.inter_eq_left.mpr fun t ht ↦ ⟨lt_of_lt_of_le hz.1 ht.1, ht.2⟩
        rw [h_ind, hset_eq, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
          ← intervalIntegral.integral_of_le hz.2, intervalIntegral.integral_const_mul]
        have hx_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ φ (z.1, s)) :=
          hφ.comp (contDiff_const.prodMk contDiff_id)
        have hx_c1 : ContDiff ℝ 1 (fun s : ℝ ↦ φ (z.1, s)) :=
          hx_cd.of_le (by exact_mod_cast le_top)
        change g_dt z * ∫ t in z.2..T, deriv (fun s ↦ φ (z.1, s)) t = -(g_dt z * φ z)
        rw [intervalIntegral.integral_deriv_eq_sub
          (fun s _ ↦ hx_c1.differentiable one_ne_zero s)
          ((hx_c1.continuous_deriv le_rfl).intervalIntegrable z.2 T),
          hφ_bdryT z.1, zero_sub, mul_neg]
      exact horder_t.symm.trans horder_zr
    rw [hsplit_t, hterm0, zero_add, hterm1]

@[simp]
theorem val_parabolicW142OfBochner {T : ℝ} (hT : 0 < T)
    (u₀_lp : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))
    (U U_dx4 U_dt : BochnerTimeL2 T)
    (hu_ftc : ∀ᵐ t ∂timeMeasure T, U t = u₀_lp + ∫ r in (0 : ℝ)..t, U_dt r)
    (hdx4_four : ∀ᵐ t ∂timeMeasure T, ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (U_dx4 t) p = (p : ℂ) ^ 4 * realFourierLp (U t) p) :
    (parabolicW142OfBochner hT u₀_lp U U_dx4 U_dt hu_ftc hdx4_four).val =
      bochnerSpaceTimeEquiv T U := by
  unfold parabolicW142OfBochner; rfl

@[simp]
theorem dx4_parabolicW142OfBochner {T : ℝ} (hT : 0 < T)
    (u₀_lp : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))
    (U U_dx4 U_dt : BochnerTimeL2 T)
    (hu_ftc : ∀ᵐ t ∂timeMeasure T, U t = u₀_lp + ∫ r in (0 : ℝ)..t, U_dt r)
    (hdx4_four : ∀ᵐ t ∂timeMeasure T, ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (U_dx4 t) p = (p : ℂ) ^ 4 * realFourierLp (U t) p) :
    (parabolicW142OfBochner hT u₀_lp U U_dx4 U_dt hu_ftc hdx4_four).dx4 =
      bochnerSpaceTimeEquiv T U_dx4 := by
  unfold parabolicW142OfBochner; rfl

@[simp]
theorem dt_parabolicW142OfBochner {T : ℝ} (hT : 0 < T)
    (u₀_lp : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))
    (U U_dx4 U_dt : BochnerTimeL2 T)
    (hu_ftc : ∀ᵐ t ∂timeMeasure T, U t = u₀_lp + ∫ r in (0 : ℝ)..t, U_dt r)
    (hdx4_four : ∀ᵐ t ∂timeMeasure T, ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (U_dx4 t) p = (p : ℂ) ^ 4 * realFourierLp (U t) p) :
    (parabolicW142OfBochner hT u₀_lp U U_dx4 U_dt hu_ftc hdx4_four).dt =
      bochnerSpaceTimeEquiv T U_dt := by
  unfold parabolicW142OfBochner; rfl

@[simp]
theorem parabolicValSlice_parabolicW142OfBochner {T : ℝ} (hT : 0 < T)
    (u₀_lp : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))
    (U U_dx4 U_dt : BochnerTimeL2 T)
    (hu_ftc : ∀ᵐ t ∂timeMeasure T, U t = u₀_lp + ∫ r in (0 : ℝ)..t, U_dt r)
    (hdx4_four : ∀ᵐ t ∂timeMeasure T, ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (U_dx4 t) p = (p : ℂ) ^ 4 * realFourierLp (U t) p) :
    parabolicValSlice T (parabolicW142OfBochner hT u₀_lp U U_dx4 U_dt hu_ftc hdx4_four) = U := by
  rw [parabolicValSlice_def, val_parabolicW142OfBochner]
  exact (bochnerSpaceTimeEquiv T).symm_apply_apply U

@[simp]
theorem parabolicDx4Slice_parabolicW142OfBochner {T : ℝ} (hT : 0 < T)
    (u₀_lp : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))
    (U U_dx4 U_dt : BochnerTimeL2 T)
    (hu_ftc : ∀ᵐ t ∂timeMeasure T, U t = u₀_lp + ∫ r in (0 : ℝ)..t, U_dt r)
    (hdx4_four : ∀ᵐ t ∂timeMeasure T, ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (U_dx4 t) p = (p : ℂ) ^ 4 * realFourierLp (U t) p) :
    parabolicDx4Slice T (parabolicW142OfBochner hT u₀_lp U U_dx4 U_dt hu_ftc hdx4_four) =
      U_dx4 := by
  rw [parabolicDx4Slice_def, dx4_parabolicW142OfBochner]
  exact (bochnerSpaceTimeEquiv T).symm_apply_apply U_dx4

@[simp]
theorem parabolicDtSlice_parabolicW142OfBochner {T : ℝ} (hT : 0 < T)
    (u₀_lp : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))
    (U U_dx4 U_dt : BochnerTimeL2 T)
    (hu_ftc : ∀ᵐ t ∂timeMeasure T, U t = u₀_lp + ∫ r in (0 : ℝ)..t, U_dt r)
    (hdx4_four : ∀ᵐ t ∂timeMeasure T, ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (U_dx4 t) p = (p : ℂ) ^ 4 * realFourierLp (U t) p) :
    parabolicDtSlice T (parabolicW142OfBochner hT u₀_lp U U_dx4 U_dt hu_ftc hdx4_four) = U_dt := by
  rw [parabolicDtSlice_def, dt_parabolicW142OfBochner]
  exact (bochnerSpaceTimeEquiv T).symm_apply_apply U_dt

/-- Explicit evaluation of `parabolicTrace` on `parabolicW142OfBochner`: for every `t ∈ [0, T]`,
`parabolicTrace T hT u t = u₀_lp + ∫ r in 0..t, U_dt r`. -/
theorem parabolicTrace_parabolicW142OfBochner {T : ℝ} (hT : 0 < T)
    (u₀_lp : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))
    (U U_dx4 U_dt : BochnerTimeL2 T)
    (hu_ftc : ∀ᵐ t ∂timeMeasure T, U t = u₀_lp + ∫ r in (0 : ℝ)..t, U_dt r)
    (hdx4_four : ∀ᵐ t ∂timeMeasure T, ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (U_dx4 t) p = (p : ℂ) ^ 4 * realFourierLp (U t) p)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    parabolicTrace T hT (parabolicW142OfBochner hT u₀_lp U U_dx4 U_dt hu_ftc hdx4_four) t =
      u₀_lp + ∫ r in (0 : ℝ)..t, U_dt r := by
  have hUdt_int : IntegrableOn (⇑U_dt) (Set.Ioo 0 T) volume := integrableOn_Ioo_bochner T U_dt
  have hw_cont : ContinuousOn (fun s ↦ u₀_lp + ∫ r in (0 : ℝ)..s, U_dt r) (Set.Icc 0 T) :=
    continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        hUdt_int ⟨le_rfl, hT.le⟩)
  refine parabolicTrace_eqOn_of_continuousOn hT _ hw_cont ?_ ht
  rw [parabolicValSlice_parabolicW142OfBochner]
  exact hu_ftc

/-- `parabolicW142OfBochner` satisfies `HasInitialCondition` at `t = 0` with initial state
`u₀_lp`. -/
theorem hasInitialCondition_parabolicW142OfBochner {T : ℝ} (hT : 0 < T)
    (u₀_lp : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))
    (U U_dx4 U_dt : BochnerTimeL2 T)
    (hu_ftc : ∀ᵐ t ∂timeMeasure T, U t = u₀_lp + ∫ r in (0 : ℝ)..t, U_dt r)
    (hdx4_four : ∀ᵐ t ∂timeMeasure T, ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (U_dx4 t) p = (p : ℂ) ^ 4 * realFourierLp (U t) p) :
    HasInitialCondition hT
      (parabolicW142OfBochner hT u₀_lp U U_dx4 U_dt hu_ftc hdx4_four) u₀_lp := by
  unfold HasInitialCondition
  rw [parabolicTrace_parabolicW142OfBochner hT u₀_lp U U_dx4 U_dt hu_ftc hdx4_four ⟨le_rfl, hT.le⟩,
    intervalIntegral.integral_same, add_zero]

/-! ### Section 3: Bi-Laplacian reaction-diffusion solution predicate & time restriction -/

/-- Solution predicate for the nonlocal bi-Laplacian reaction-diffusion initial-value problem
`(1.1)`–`(1.2)` (`\label{h}`, `\label{ic}`) on `W^{1,(4,2)}(ℝ × [0, T])`:
`∂_t u = -∂_x^4 u + b ∂_x u + a u + ∫_ℝ G(x - y) F(u(y, t), y) dy` in `L²(ℝ × (0, T])` and
`u(·, 0) = u₀` in `L²(ℝ)`. -/
structure IsBiLaplacianSolution {T : ℝ} (hT : 0 < T) (a b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (u : ParabolicW142 T) : Prop where
  /-- Nonlocal reaction-diffusion PDE `\label{h}` in `L²(ℝ × (0, T])`. -/
  pde_eq :
    u.dt = -u.dx4 + b • parabolicDx1 T u + a • u.val + nonlocalReactionSpaceTime T G hF u
  /-- Initial condition `u(·, 0) = u₀` in `L²(ℝ)` (`\label{ic}`). -/
  init_eq : HasInitialCondition hT u (h4ValueLp u₀)

/-- Pointwise almost-everywhere space-time form of the bi-Laplacian PDE `(1.1)` (`\label{h}`). -/
theorem IsBiLaplacianSolution.ae_spaceTime_pde {T : ℝ} {hT : 0 < T} {a b : ℝ}
    {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4}
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} {hF : ReactionAssumptions F k l h}
    {u₀ : SpaceH4} {u : ParabolicW142 T}
    (hsol : IsBiLaplacianSolution hT a b G hF u₀ u) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure ℝ),
      u.dt (x, t) = -u.dx4 (x, t) + b * parabolicDx1 T u (x, t) + a * u.val (x, t) +
        ∫ y : ℝ, kernelVal G (x - y) * F (u.val (y, t)) y := by
  let rhs1 := -u.dx4 + b • parabolicDx1 T u + a • u.val
  have hae_eq : (u.dt : ℝ × ℝ → ℝ) =ᵐ[spaceTimeMeasure T]
      ⇑(rhs1 + nonlocalReactionSpaceTime T G hF u) := by
    rw [hsol.pde_eq]
  have hae_alg : (u.dt : ℝ × ℝ → ℝ) =ᵐ[(volume : Measure ℝ).prod (timeMeasure T)]
      fun z ↦ -u.dx4 z + b * parabolicDx1 T u z + a * u.val z +
        nonlocalReactionSpaceTime T G hF u z := by
    rw [← spaceTimeMeasure_def]
    filter_upwards [hae_eq,
      MeasureTheory.Lp.coeFn_add rhs1 (nonlocalReactionSpaceTime T G hF u),
      MeasureTheory.Lp.coeFn_add (-u.dx4 + b • parabolicDx1 T u) (a • u.val),
      MeasureTheory.Lp.coeFn_add (-u.dx4) (b • parabolicDx1 T u),
      MeasureTheory.Lp.coeFn_neg u.dx4,
      MeasureTheory.Lp.coeFn_smul b (parabolicDx1 T u),
      MeasureTheory.Lp.coeFn_smul a u.val] with z hz hadd1 hadd2 hadd3 hneg hsm1 hsm2
    rw [hz, hadd1, Pi.add_apply, hadd2, Pi.add_apply, hadd3, Pi.add_apply, hneg, Pi.neg_apply,
      hsm1, Pi.smul_apply, smul_eq_mul, hsm2, Pi.smul_apply, smul_eq_mul]
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_alg
  filter_upwards [Measure.ae_ae_of_ae_prod hswap,
    ae_slice_nonlocalReactionSpaceTime T G hF u] with t ht hconv
  filter_upwards [ht, hconv] with x hx hcx
  dsimp only [Prod.swap_prod_mk] at hx ⊢
  exact hx.trans (by rw [hcx])

/-- Restriction of a Bochner curve `U : BochnerTimeL2 T₂` to `[0, T₁]` for `T₁ ≤ T₂`. -/
def restrictBochnerTimeL2 {T₁ T₂ : ℝ} (hT₁₂ : T₁ ≤ T₂) (U : BochnerTimeL2 T₂) :
    BochnerTimeL2 T₁ :=
  have hle : timeMeasure T₁ ≤ timeMeasure T₂ :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_right hT₁₂) le_rfl
  ((MeasureTheory.Lp.memLp U).mono_measure hle).toLp (⇑U)

theorem coeFn_restrictBochnerTimeL2_ae {T₁ T₂ : ℝ} (hT₁₂ : T₁ ≤ T₂) (U : BochnerTimeL2 T₂) :
    (restrictBochnerTimeL2 hT₁₂ U : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[timeMeasure T₁] ⇑U := by
  unfold restrictBochnerTimeL2
  exact MemLp.coeFn_toLp
    ((MeasureTheory.Lp.memLp U).mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hT₁₂) le_rfl))

private lemma restrictParabolicW142_ftc {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂)
    (u : ParabolicW142 T₂) :
    ∀ᵐ t ∂timeMeasure T₁,
      restrictBochnerTimeL2 hT₁₂ (parabolicValSlice T₂ u) t =
        parabolicTrace T₂ (lt_of_lt_of_le hT₁ hT₁₂) u 0 +
          ∫ r in (0 : ℝ)..t, restrictBochnerTimeL2 hT₁₂ (parabolicDtSlice T₂ u) r := by
  have hT₂ : 0 < T₂ := lt_of_lt_of_le hT₁ hT₁₂
  have hle : timeMeasure T₁ ≤ timeMeasure T₂ :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_right hT₁₂) le_rfl
  let g1 : ℝ → MeasureTheory.Lp ℝ 2 volume :=
    ⇑(restrictBochnerTimeL2 hT₁₂ (parabolicDtSlice T₂ u))
  have hsub_dt : g1 =ᵐ[volume.restrict (Set.Ioo 0 T₁)] ⇑(parabolicDtSlice T₂ u) := by
    have h : g1 =ᵐ[timeMeasure T₁] ⇑(parabolicDtSlice T₂ u) :=
      coeFn_restrictBochnerTimeL2_ae hT₁₂ (parabolicDtSlice T₂ u)
    rwa [timeMeasure_eq_restrict_Ioo T₁] at h
  filter_upwards [coeFn_restrictBochnerTimeL2_ae hT₁₂ (parabolicValSlice T₂ u),
    (ae_eq_parabolicTrace hT₂ u).filter_mono (ae_mono hle),
    ae_restrict_mem measurableSet_Ioc] with t ht_val ht_tr ht_mem
  rw [ht_val, ht_tr]
  have hftc := parabolicTrace_sub_eq_integral hT₂ u ⟨le_rfl, hT₂.le⟩
    ⟨ht_mem.1.le, ht_mem.2.trans hT₁₂⟩
  have hivl : ∫ r in (0 : ℝ)..t, restrictBochnerTimeL2 hT₁₂ (parabolicDtSlice T₂ u) r =
      ∫ r in (0 : ℝ)..t, parabolicDtSlice T₂ u r := by
    rw [intervalIntegral.integral_of_le ht_mem.1.le,
      intervalIntegral.integral_of_le ht_mem.1.le]
    refine integral_congr_ae ?_
    change g1 =ᵐ[volume.restrict (Set.Ioc 0 t)] ⇑(parabolicDtSlice T₂ u)
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht_mem.2) hsub_dt
  rw [hivl, ← hftc, add_sub_cancel]

private lemma restrictParabolicW142_four {T₁ T₂ : ℝ} (hT₁₂ : T₁ ≤ T₂)
    (u : ParabolicW142 T₂) :
    ∀ᵐ t ∂timeMeasure T₁, ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (restrictBochnerTimeL2 hT₁₂ (parabolicDx4Slice T₂ u) t) p =
        (p : ℂ) ^ 4 * realFourierLp (restrictBochnerTimeL2 hT₁₂ (parabolicValSlice T₂ u) t) p := by
  have hle : timeMeasure T₁ ≤ timeMeasure T₂ :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_right hT₁₂) le_rfl
  filter_upwards [coeFn_restrictBochnerTimeL2_ae hT₁₂ (parabolicValSlice T₂ u),
    coeFn_restrictBochnerTimeL2_ae hT₁₂ (parabolicDx4Slice T₂ u),
    (ae_fourier_parabolicDx4Slice T₂ u).filter_mono (ae_mono hle)] with t ht0 ht4 hfour
  rwa [ht0, ht4]

/-- Restriction of `u ∈ ParabolicW142 T₂` to the subinterval `[0, T₁]` for `0 < T₁ ≤ T₂`. -/
def restrictParabolicW142 {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂)
    (u : ParabolicW142 T₂) : ParabolicW142 T₁ :=
  parabolicW142OfBochner hT₁ (parabolicTrace T₂ (lt_of_lt_of_le hT₁ hT₁₂) u 0)
    (restrictBochnerTimeL2 hT₁₂ (parabolicValSlice T₂ u))
    (restrictBochnerTimeL2 hT₁₂ (parabolicDx4Slice T₂ u))
    (restrictBochnerTimeL2 hT₁₂ (parabolicDtSlice T₂ u))
    (restrictParabolicW142_ftc hT₁ hT₁₂ u)
    (restrictParabolicW142_four hT₁₂ u)

@[simp]
theorem parabolicValSlice_restrictParabolicW142 {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂)
    (u : ParabolicW142 T₂) :
    parabolicValSlice T₁ (restrictParabolicW142 hT₁ hT₁₂ u) =
      restrictBochnerTimeL2 hT₁₂ (parabolicValSlice T₂ u) := by
  unfold restrictParabolicW142
  exact parabolicValSlice_parabolicW142OfBochner _ _ _ _ _ _ _

@[simp]
theorem parabolicDx4Slice_restrictParabolicW142 {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂)
    (u : ParabolicW142 T₂) :
    parabolicDx4Slice T₁ (restrictParabolicW142 hT₁ hT₁₂ u) =
      restrictBochnerTimeL2 hT₁₂ (parabolicDx4Slice T₂ u) := by
  unfold restrictParabolicW142
  exact parabolicDx4Slice_parabolicW142OfBochner _ _ _ _ _ _ _

@[simp]
theorem parabolicDtSlice_restrictParabolicW142 {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂)
    (u : ParabolicW142 T₂) :
    parabolicDtSlice T₁ (restrictParabolicW142 hT₁ hT₁₂ u) =
      restrictBochnerTimeL2 hT₁₂ (parabolicDtSlice T₂ u) := by
  unfold restrictParabolicW142
  exact parabolicDtSlice_parabolicW142OfBochner _ _ _ _ _ _ _

/-- Restricting `u ∈ ParabolicW142 T₂` to `[0, T₁]` preserves `parabolicTrace` on `[0, T₁]`. -/
theorem parabolicTrace_restrictParabolicW142 {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂)
    (u : ParabolicW142 T₂) {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) :
    parabolicTrace T₁ hT₁ (restrictParabolicW142 hT₁ hT₁₂ u) t =
      parabolicTrace T₂ (lt_of_lt_of_le hT₁ hT₁₂) u t := by
  have hT₂ : 0 < T₂ := lt_of_lt_of_le hT₁ hT₁₂
  have hle : timeMeasure T₁ ≤ timeMeasure T₂ :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_right hT₁₂) le_rfl
  refine parabolicTrace_eqOn_of_continuousOn hT₁ _
    ((continuousOn_parabolicTrace hT₂ u).mono (Set.Icc_subset_Icc_right hT₁₂)) ?_ ht
  rw [parabolicValSlice_restrictParabolicW142]
  exact (coeFn_restrictBochnerTimeL2_ae hT₁₂ _).trans
    ((ae_eq_parabolicTrace hT₂ u).filter_mono (ae_mono hle))

/-- Restricting a solution `u ∈ ParabolicW142 T₂` of `(1.1)`–`(1.2)` to `[0, T₁]` yields a
solution on `[0, T₁]`. -/
theorem IsBiLaplacianSolution.restrict {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂)
    {a b : ℝ} {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4}
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} {hF : ReactionAssumptions F k l h}
    {u₀ : SpaceH4} {u : ParabolicW142 T₂}
    (hsol : IsBiLaplacianSolution (lt_of_lt_of_le hT₁ hT₁₂) a b G hF u₀ u) :
    IsBiLaplacianSolution hT₁ a b G hF u₀ (restrictParabolicW142 hT₁ hT₁₂ u) := by
  have hle : timeMeasure T₁ ≤ timeMeasure T₂ :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_right hT₁₂) le_rfl
  refine ⟨?_, ?_⟩
  · apply (bochnerSpaceTimeEquiv T₁).symm.injective
    simp only [map_add, map_neg, map_smul, symm_parabolicDx1, symm_nonlocalReactionSpaceTime,
      ← parabolicDtSlice_def, ← parabolicDx4Slice_def, ← parabolicValSlice_def]
    have hpde₂ := congrArg (bochnerSpaceTimeEquiv T₂).symm hsol.pde_eq
    simp only [map_add, map_neg, map_smul, symm_parabolicDx1, symm_nonlocalReactionSpaceTime,
      ← parabolicDtSlice_def, ← parabolicDx4Slice_def, ← parabolicValSlice_def] at hpde₂
    have hae₂ : (parabolicDtSlice T₂ u : ℝ → _) =ᵐ[timeMeasure T₂]
        ⇑(-parabolicDx4Slice T₂ u + b • parabolicDx1Slice T₂ u +
          a • parabolicValSlice T₂ u +
          nonlocalReactionBochner T₂ G hF (parabolicValSlice T₂ u)) := by
      rw [hpde₂]
    let u₁ := restrictParabolicW142 hT₁ hT₁₂ u
    have hval_ae : (parabolicValSlice T₁ u₁ : ℝ → _) =ᵐ[timeMeasure T₁]
        ⇑(parabolicValSlice T₂ u) := by
      dsimp only [u₁]
      rw [parabolicValSlice_restrictParabolicW142]
      exact coeFn_restrictBochnerTimeL2_ae hT₁₂ _
    have hdx4_ae : (parabolicDx4Slice T₁ u₁ : ℝ → _) =ᵐ[timeMeasure T₁]
        ⇑(parabolicDx4Slice T₂ u) := by
      dsimp only [u₁]
      rw [parabolicDx4Slice_restrictParabolicW142]
      exact coeFn_restrictBochnerTimeL2_ae hT₁₂ _
    have hdt_ae : (parabolicDtSlice T₁ u₁ : ℝ → _) =ᵐ[timeMeasure T₁]
        ⇑(parabolicDtSlice T₂ u) := by
      dsimp only [u₁]
      rw [parabolicDtSlice_restrictParabolicW142]
      exact coeFn_restrictBochnerTimeL2_ae hT₁₂ _
    have hdx1_ae : (parabolicDx1Slice T₁ u₁ : ℝ → _) =ᵐ[timeMeasure T₁]
        ⇑(parabolicDx1Slice T₂ u) := by
      filter_upwards [hval_ae, ae_fourier_parabolicDx1Slice T₁ u₁,
        (ae_fourier_parabolicDx1Slice T₂ u).filter_mono (ae_mono hle)] with t hvt hf1 hf2
      apply realFourierLp.injective
      apply MeasureTheory.Lp.ext
      filter_upwards [hf1, hf2] with p hp1 hp2
      rw [hp1, hp2, hvt]
    apply MeasureTheory.Lp.ext
    let r1 := -parabolicDx4Slice T₁ u₁ + b • parabolicDx1Slice T₁ u₁ + a • parabolicValSlice T₁ u₁
    let r2 := -parabolicDx4Slice T₂ u + b • parabolicDx1Slice T₂ u + a • parabolicValSlice T₂ u
    filter_upwards [hdt_ae, hae₂.filter_mono (ae_mono hle),
      MeasureTheory.Lp.coeFn_add r1 (nonlocalReactionBochner T₁ G hF (parabolicValSlice T₁ u₁)),
      MeasureTheory.Lp.coeFn_add (-parabolicDx4Slice T₁ u₁ + b • parabolicDx1Slice T₁ u₁)
        (a • parabolicValSlice T₁ u₁),
      MeasureTheory.Lp.coeFn_add (-parabolicDx4Slice T₁ u₁) (b • parabolicDx1Slice T₁ u₁),
      MeasureTheory.Lp.coeFn_neg (parabolicDx4Slice T₁ u₁),
      MeasureTheory.Lp.coeFn_smul b (parabolicDx1Slice T₁ u₁),
      MeasureTheory.Lp.coeFn_smul a (parabolicValSlice T₁ u₁),
      coeFn_nonlocalReactionBochner_ae T₁ G hF (parabolicValSlice T₁ u₁),
      (MeasureTheory.Lp.coeFn_add r2
        (nonlocalReactionBochner T₂ G hF (parabolicValSlice T₂ u))).filter_mono (ae_mono hle),
      (MeasureTheory.Lp.coeFn_add (-parabolicDx4Slice T₂ u + b • parabolicDx1Slice T₂ u)
        (a • parabolicValSlice T₂ u)).filter_mono (ae_mono hle),
      (MeasureTheory.Lp.coeFn_add (-parabolicDx4Slice T₂ u)
        (b • parabolicDx1Slice T₂ u)).filter_mono (ae_mono hle),
      (MeasureTheory.Lp.coeFn_neg (parabolicDx4Slice T₂ u)).filter_mono (ae_mono hle),
      (MeasureTheory.Lp.coeFn_smul b (parabolicDx1Slice T₂ u)).filter_mono (ae_mono hle),
      (MeasureTheory.Lp.coeFn_smul a (parabolicValSlice T₂ u)).filter_mono (ae_mono hle),
      (coeFn_nonlocalReactionBochner_ae T₂ G hF (parabolicValSlice T₂ u)).filter_mono
        (ae_mono hle),
      hval_ae, hdx4_ae, hdx1_ae]
      with t hdt hpde ha1 ha2 ha3 hn1 hs1 hs2 hc1 hb1 hb2 hb3 hn2 ht1 ht2 hc2 hvt hdx4t hdx1t
    rw [hdt, hpde, ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply, hn1, Pi.neg_apply,
      hs1, Pi.smul_apply, hs2, Pi.smul_apply, hc1, hb1, Pi.add_apply, hb2, Pi.add_apply,
      hb3, Pi.add_apply, hn2, Pi.neg_apply, ht1, Pi.smul_apply, ht2, Pi.smul_apply, hc2,
      hvt, hdx4t, hdx1t]
  · unfold HasInitialCondition
    rw [parabolicTrace_restrictParabolicW142 hT₁ hT₁₂ u ⟨le_rfl, hT₁.le⟩]
    exact hsol.init_eq

end Papers.arxiv_2503_06811
