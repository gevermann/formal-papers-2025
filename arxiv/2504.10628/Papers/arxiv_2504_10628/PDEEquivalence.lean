module

public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Papers.arxiv_2504_10628.DuhamelOperator
public import Papers.arxiv_2504_10628.StripLifting
public import Papers.arxiv_2504_10628.StripSliceMeasurability

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Space-Time Duhamel Lifting and Sixth-Order Weak Spatial Derivative

This module establishes $L^2((0, T]; L^2(\mathbb{R}))$ Bochner membership of the physical-space
Duhamel slices (`memLp_duhamelUSlice`, `memLp_duhamelU6Slice`, `memLp_duhamelUtSlice`), lifts
them into $L^2(\mathbb{R} \times [0, T])$ via `liftSliceLp` (`duhamelU`, `duhamelU6`,
`duhamelUt`), and proves weak sixth-order spatial derivative compatibility (`weak_dx6_duhamelU`).

## Main declarations

* `memLp_duhamelUSlice`, `memLp_duhamelU6Slice`, `memLp_duhamelUtSlice` — $L^2((0, T];
  L^2(\mathbb{R}))$ Bochner regularity of the Duhamel slices.
* `duhamelU`, `duhamelU6`, `duhamelUt` — physical-space $L^2(\mathbb{R} \times [0, T])$ lifts
  of the Duhamel slices and their derivatives.
* `integral_mul_eq_re_integral_star_fourier1DRealLp`, `weak_dx6_duhamelU` — Plancherel pairing
  and weak sixth-order spatial derivative compatibility $\partial_x^6 u = u_6$ on the strip.

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`), Section 2:
  * `\label{uxtl2}`, `\label{dudtl2}`: `duhamelU`, `duhamelU6`, `duhamelUt`.
  * Weak sixth spatial derivative compatibility: `weak_dx6_duhamelU`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Bochner Measurability and $L^2([0, T]; L^2(\mathbb{R}))$ Bounds of Duhamel Slices -/

private lemma continuous_invFourierRealSlice : Continuous invFourierRealSlice := by
  let L : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    (Complex.reCLM.compLpL 2 (volume : Measure ℝ)).comp
      (fourier1DLp.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)
  have heq : invFourierRealSlice = fun g ↦ L g := by
    ext g
    rfl
  rw [heq]
  exact L.continuous

private lemma aestronglyMeasurable_duhamelUHat {a T : ℝ} (ha : 0 ≤ a)
    (b : ℝ) (G : ℝ → ℝ) (hG : Integrable G volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    (u₀ : SpaceH6) (v : W162 T) :
    AEStronglyMeasurable (fun t : ℝ ↦ duhamelUHat a b ha G hG hF T u₀ v t)
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have h1 : AEStronglyMeasurable (fun t : ℝ ↦ semigroupOp a b t ha (u0Hat u₀)) μ_t :=
    (continuous_semigroupOp_apply a b ha (u0Hat u₀)).aestronglyMeasurable
  let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1 }
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  let K : ℝ × ℝ → Lp ℂ 2 (volume : Measure ℝ) := fun p ↦
    semigroupOp a b (p.1 - p.2) ha (kernelMultOp G hG (forcingFourierSlice hF T v p.2))
  have hK : AEStronglyMeasurable K (μ_t.prod μ_t) := by
    have hforc : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ kernelMultOp G hG (forcingFourierSlice hF T v p.2)) (μ_t.prod μ_t) :=
      ((kernelMultOp G hG).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_forcingFourierSlice hF T v)).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hpair : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (p.1 - p.2, kernelMultOp G hG (forcingFourierSlice hF T v p.2)))
        (μ_t.prod μ_t) :=
      ((continuous_fst.sub continuous_snd).aestronglyMeasurable).prodMk hforc
    exact (continuous_semigroupOp_uncurry a b ha).comp_aestronglyMeasurable hpair
  have hint_prod : AEStronglyMeasurable (fun t : ℝ ↦ ∫ s : ℝ, S.indicator K (t, s) ∂μ_t) μ_t :=
    (hK.indicator hS).integral_prod_right'
  have hae : (fun t : ℝ ↦ ∫ s : ℝ, S.indicator K (t, s) ∂μ_t) =ᵐ[μ_t]
      fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, duhamelIntegrandU a b ha G hG hF T v t s := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
    have hsub : Set.Ioc 0 t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right ht.2
    have hset_eq : (fun s : ℝ ↦ S.indicator K (t, s)) =
        (Set.Ioc 0 t).indicator (fun s ↦ duhamelIntegrandU a b ha G hG hF T v t s) := by
      ext s
      by_cases hs : s ∈ Set.Ioc 0 t
      · have hs' : (t, s) ∈ S := hs
        simp [hs, hs', K, duhamelIntegrandU_def]
      · have hs' : (t, s) ∉ S := hs
        simp [hs, hs']
    dsimp only
    rw [hset_eq, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset hsub, intervalIntegral.integral_of_le ht.1.le]
  exact h1.add (hint_prod.congr hae)

private lemma aestronglyMeasurable_duhamelU6Hat {a T : ℝ} (ha : 0 ≤ a)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    AEStronglyMeasurable (fun t : ℝ ↦ duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t)
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have h1 : AEStronglyMeasurable (fun t : ℝ ↦ semigroupOp a b t ha (u0Dx6Hat u₀)) μ_t :=
    (continuous_semigroupOp_apply a b ha (u0Dx6Hat u₀)).aestronglyMeasurable
  let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1 }
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  let K : ℝ × ℝ → Lp ℂ 2 (volume : Measure ℝ) := fun p ↦
    semigroupOp a b (p.1 - p.2) ha
      (kernelDx6MultOp G G6 hG_int hG6 hG6_int (forcingFourierSlice hF T v p.2))
  have hK : AEStronglyMeasurable K (μ_t.prod μ_t) := by
    have hforc : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦
          kernelDx6MultOp G G6 hG_int hG6 hG6_int (forcingFourierSlice hF T v p.2))
        (μ_t.prod μ_t) :=
      ((kernelDx6MultOp G G6 hG_int hG6 hG6_int).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_forcingFourierSlice hF T v)).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hpair : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦
          (p.1 - p.2, kernelDx6MultOp G G6 hG_int hG6 hG6_int (forcingFourierSlice hF T v p.2)))
        (μ_t.prod μ_t) :=
      ((continuous_fst.sub continuous_snd).aestronglyMeasurable).prodMk hforc
    exact (continuous_semigroupOp_uncurry a b ha).comp_aestronglyMeasurable hpair
  have hint_prod : AEStronglyMeasurable (fun t : ℝ ↦ ∫ s : ℝ, S.indicator K (t, s) ∂μ_t) μ_t :=
    (hK.indicator hS).integral_prod_right'
  have hae : (fun t : ℝ ↦ ∫ s : ℝ, S.indicator K (t, s) ∂μ_t) =ᵐ[μ_t]
      fun t : ℝ ↦ ∫ s in (0 : ℝ)..t,
        duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v t s := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
    have hsub : Set.Ioc 0 t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right ht.2
    have hset_eq : (fun s : ℝ ↦ S.indicator K (t, s)) =
        (Set.Ioc 0 t).indicator
          (fun s ↦ duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v t s) := by
      ext s
      by_cases hs : s ∈ Set.Ioc 0 t
      · have hs' : (t, s) ∈ S := hs
        simp [hs, hs', K, duhamelIntegrandU6_def]
      · have hs' : (t, s) ∉ S := hs
        simp [hs, hs']
    dsimp only
    rw [hset_eq, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset hsub, intervalIntegral.integral_of_le ht.1.le]
  exact h1.add (hint_prod.congr hae)

private lemma aestronglyMeasurable_duhamelUtHat {a T : ℝ} (ha : 0 ≤ a)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    AEStronglyMeasurable (fun t : ℝ ↦ duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t)
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  have hu := aestronglyMeasurable_duhamelUHat ha b G hG_int hF u₀ v
  have hu6 := aestronglyMeasurable_duhamelU6Hat ha b G G6 hG_int hG6 hG6_int hF u₀ v
  have h1st : AEStronglyMeasurable
      (fun t : ℝ ↦ freqFirstOfPair (duhamelUHat a b ha G hG_int hF T u₀ v t)
        (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t))
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) :=
    (bddMultLp freqFirstMultSymbol continuous_freqFirstMultSymbol 1 zero_le_one
      norm_freqFirstMultSymbol_le).continuous.comp_aestronglyMeasurable (hu.sub hu6)
  have hker : AEStronglyMeasurable
      (fun t : ℝ ↦ kernelMultOp G hG_int (forcingFourierSlice hF T v t))
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) :=
    (kernelMultOp G hG_int).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_forcingFourierSlice hF T v)
  exact ((hu6.add (h1st.const_smul (b : ℂ))).add (hu.const_smul (a : ℂ))).add hker

private lemma norm_duhamelUHat_le {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G : ℝ → ℝ) (hG : Integrable G volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    (u₀ : SpaceH6) (v : W162 T) :
    ‖duhamelUHat a b ha G hG hF T u₀ v t‖ ≤
      Real.exp (a * T) * ‖u0Hat u₀‖ +
        Real.exp (a * T) * (∫ x : ℝ, |G x|) *
          ∫ s in (0 : ℝ)..T,
            (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖) := by
  rw [duhamelUHat_def]
  have h1 := norm_semigroupOp_le ha ht0 htT b (u0Hat u₀)
  have hdom : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (a * T) * (∫ x : ℝ, |G x|) *
        (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖)) volume 0 T :=
    (((intervalIntegrable_norm_stripSliceLp (ht0.trans htT) (W162.val v)).const_mul hF.k).add
      intervalIntegrable_const).const_mul _
  have hdom_t : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (a * T) * (∫ x : ℝ, |G x|) *
        (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖)) volume 0 t :=
    hdom.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht0 htT))
  have hint_t : ‖∫ s in (0 : ℝ)..t, duhamelIntegrandU a b ha G hG hF T v t s‖ ≤
      ∫ s in (0 : ℝ)..t, Real.exp (a * T) * (∫ x : ℝ, |G x|) *
        (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht0 ?_ hdom_t
    exact Eventually.of_forall fun s hs ↦
      norm_duhamelIntegrandU_le ha hs.1.le hs.2 htT b G hG hF v
  have hint_T :
      ∫ s in (0 : ℝ)..t, Real.exp (a * T) * (∫ x : ℝ, |G x|) *
        (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖) ≤
      ∫ s in (0 : ℝ)..T, Real.exp (a * T) * (∫ x : ℝ, |G x|) *
        (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖) := by
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le (ht0.trans htT)]
    refine setIntegral_mono_set hdom.1 ?_ (Eventually.of_forall fun _ h ↦ ⟨h.1, h.2.trans htT⟩)
    exact Eventually.of_forall fun s ↦ by
      have : 0 ≤ ∫ x : ℝ, |G x| := integral_nonneg fun _ ↦ abs_nonneg _
      have : 0 ≤ hF.k := hF.k_pos.le
      positivity
  calc ‖semigroupOp a b t ha (u0Hat u₀) +
          ∫ s in (0 : ℝ)..t, duhamelIntegrandU a b ha G hG hF T v t s‖
      ≤ ‖semigroupOp a b t ha (u0Hat u₀)‖ +
          ‖∫ s in (0 : ℝ)..t, duhamelIntegrandU a b ha G hG hF T v t s‖ := norm_add_le _ _
    _ ≤ Real.exp (a * T) * ‖u0Hat u₀‖ +
          ∫ s in (0 : ℝ)..T, Real.exp (a * T) * (∫ x : ℝ, |G x|) *
            (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖) := by
        linarith
    _ = _ := by rw [intervalIntegral.integral_const_mul]

private lemma norm_duhamelU6Hat_le {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    ‖duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t‖ ≤
      Real.exp (a * T) * ‖u0Dx6Hat u₀‖ +
        Real.exp (a * T) * (∫ x : ℝ, |G6 x|) *
          ∫ s in (0 : ℝ)..T,
            (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖) := by
  rw [duhamelU6Hat_def]
  have h1 := norm_semigroupOp_le ha ht0 htT b (u0Dx6Hat u₀)
  have hdom : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (a * T) * (∫ x : ℝ, |G6 x|) *
        (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖)) volume 0 T :=
    (((intervalIntegrable_norm_stripSliceLp (ht0.trans htT) (W162.val v)).const_mul hF.k).add
      intervalIntegrable_const).const_mul _
  have hdom_t : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (a * T) * (∫ x : ℝ, |G6 x|) *
        (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖)) volume 0 t :=
    hdom.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht0 htT))
  have hint_t : ‖∫ s in (0 : ℝ)..t,
        duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v t s‖ ≤
      ∫ s in (0 : ℝ)..t, Real.exp (a * T) * (∫ x : ℝ, |G6 x|) *
        (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht0 ?_ hdom_t
    exact Eventually.of_forall fun s hs ↦
      norm_duhamelIntegrandU6_le ha hs.1.le hs.2 htT b G G6 hG_int hG6 hG6_int hF v
  have hint_T :
      ∫ s in (0 : ℝ)..t, Real.exp (a * T) * (∫ x : ℝ, |G6 x|) *
        (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖) ≤
      ∫ s in (0 : ℝ)..T, Real.exp (a * T) * (∫ x : ℝ, |G6 x|) *
        (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖) := by
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le (ht0.trans htT)]
    refine setIntegral_mono_set hdom.1 ?_ (Eventually.of_forall fun _ h ↦ ⟨h.1, h.2.trans htT⟩)
    exact Eventually.of_forall fun s ↦ by
      have : 0 ≤ ∫ x : ℝ, |G6 x| := integral_nonneg fun _ ↦ abs_nonneg _
      have : 0 ≤ hF.k := hF.k_pos.le
      positivity
  calc ‖semigroupOp a b t ha (u0Dx6Hat u₀) +
          ∫ s in (0 : ℝ)..t, duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v t s‖
      ≤ ‖semigroupOp a b t ha (u0Dx6Hat u₀)‖ +
          ‖∫ s in (0 : ℝ)..t, duhamelIntegrandU6 a b ha G G6 hG_int hG6 hG6_int hF T v t s‖ :=
        norm_add_le _ _
    _ ≤ Real.exp (a * T) * ‖u0Dx6Hat u₀‖ +
          ∫ s in (0 : ℝ)..T, Real.exp (a * T) * (∫ x : ℝ, |G6 x|) *
            (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖) := by
        linarith
    _ = _ := by rw [intervalIntegral.integral_const_mul]

private lemma memLp_norm_stripSliceLp {T : ℝ} (f : Lp ℝ 2 (μStrip T)) :
    MemLp (fun s : ℝ ↦ ‖stripSliceLp T f s‖) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_stripSliceLp T f).norm]
  have heq : (fun s : ℝ ↦ ‖‖stripSliceLp T f s‖‖ ^ 2) =ᵐ[μ_t]
      fun s : ℝ ↦ ∫ x : ℝ, f (x, s) ^ 2 := by
    filter_upwards [ae_coeFn_stripSliceLp T f] with s hs
    rw [Real.norm_of_nonneg (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hs] with x hx
    simp [hx, Real.norm_eq_abs, stripSlice_def]
  exact ((Lp.memLp f).integrable_sq.integral_prod_right).congr heq.symm

theorem memLp_duhamelUSlice {a T : ℝ} (ha : 0 ≤ a)
    (b : ℝ) (G : ℝ → ℝ) (hG : Integrable G volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    (u₀ : SpaceH6) (v : W162 T) :
    MemLp (fun t : ℝ ↦ duhamelUSlice a b ha G hG hF T u₀ v t) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ duhamelUSlice a b ha G hG hF T u₀ v t) μ_t :=
    continuous_invFourierRealSlice.comp_aestronglyMeasurable
      (aestronglyMeasurable_duhamelUHat ha b G hG hF u₀ v)
  let C : ℝ := Real.exp (a * T) * ‖u0Hat u₀‖ +
    Real.exp (a * T) * (∫ x : ℝ, |G x|) *
      ∫ s in (0 : ℝ)..T, (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖)
  refine MemLp.of_bound hmeas C ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
  rw [norm_duhamelUSlice ha ht.1.le ht.2 b G hG hF u₀ v]
  exact norm_duhamelUHat_le ha ht.1.le ht.2 b G hG hF u₀ v

theorem memLp_duhamelU6Slice {a T : ℝ} (ha : 0 ≤ a)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    MemLp (fun t : ℝ ↦ duhamelU6Slice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ duhamelU6Slice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t) μ_t :=
    continuous_invFourierRealSlice.comp_aestronglyMeasurable
      (aestronglyMeasurable_duhamelU6Hat ha b G G6 hG_int hG6 hG6_int hF u₀ v)
  let C : ℝ := Real.exp (a * T) * ‖u0Dx6Hat u₀‖ +
    Real.exp (a * T) * (∫ x : ℝ, |G6 x|) *
      ∫ s in (0 : ℝ)..T, (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖)
  refine MemLp.of_bound hmeas C ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
  rw [norm_duhamelU6Slice ha ht.1.le ht.2 b G G6 hG_int hG6 hG6_int hF u₀ v]
  exact norm_duhamelU6Hat_le ha ht.1.le ht.2 b G G6 hG_int hG6 hG6_int hF u₀ v

theorem memLp_duhamelUtSlice {a T : ℝ} (ha : 0 ≤ a)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    MemLp (fun t : ℝ ↦ duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t) μ_t :=
    continuous_invFourierRealSlice.comp_aestronglyMeasurable
      (aestronglyMeasurable_duhamelUtHat ha b G G6 hG_int hG6 hG6_int hF u₀ v)
  let C₁ : ℝ := Real.exp (a * T) * ‖u0Hat u₀‖ +
    Real.exp (a * T) * (∫ x : ℝ, |G x|) *
      ∫ s in (0 : ℝ)..T, (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖)
  let C₆ : ℝ := Real.exp (a * T) * ‖u0Dx6Hat u₀‖ +
    Real.exp (a * T) * (∫ x : ℝ, |G6 x|) *
      ∫ s in (0 : ℝ)..T, (hF.k * ‖stripSliceLp T (W162.val v) s‖ + ‖hF.h_memLp.toLp hF.h‖)
  let C₀ : ℝ := C₆ + |b| * (C₁ + C₆) + |a| * C₁ + (∫ x : ℝ, |G x|) * ‖hF.h_memLp.toLp hF.h‖
  let dom : ℝ → ℝ :=
    fun t ↦ C₀ + (∫ x : ℝ, |G x|) * hF.k * ‖stripSliceLp T (W162.val v) t‖
  have hdom_mem : MemLp dom 2 μ_t :=
    (memLp_const C₀).add
      ((memLp_norm_stripSliceLp (W162.val v)).const_mul ((∫ x : ℝ, |G x|) * hF.k))
  refine hdom_mem.mono hmeas ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
  rw [norm_duhamelUtSlice ha ht.1.le ht.2 b G G6 hG_int hG6 hG6_int hF u₀ v, duhamelUtHat_def]
  have hu := norm_duhamelUHat_le ha ht.1.le ht.2 b G hG_int hF u₀ v
  have hu6 := norm_duhamelU6Hat_le ha ht.1.le ht.2 b G G6 hG_int hG6 hG6_int hF u₀ v
  have h1st := norm_freqFirstOfPair_le (duhamelUHat a b ha G hG_int hF T u₀ v t)
    (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t)
  have hker := (norm_kernelMultOp_le G hG_int (forcingFourierSlice hF T v t)).trans
    (mul_le_mul_of_nonneg_left (norm_forcingFourierSlice_le hF T v t)
      (integral_nonneg fun _ ↦ abs_nonneg _))
  have hsmul_b :
      ‖(b : ℂ) • freqFirstOfPair (duhamelUHat a b ha G hG_int hF T u₀ v t)
        (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t)‖ ≤ |b| * (C₁ + C₆) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h1st.trans (add_le_add hu hu6)) (abs_nonneg b)
  have hsmul_a : ‖(a : ℂ) • duhamelUHat a b ha G hG_int hF T u₀ v t‖ ≤ |a| * C₁ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg a)
  calc ‖duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t +
          (b : ℂ) • freqFirstOfPair (duhamelUHat a b ha G hG_int hF T u₀ v t)
            (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t) +
          (a : ℂ) • duhamelUHat a b ha G hG_int hF T u₀ v t +
          kernelMultOp G hG_int (forcingFourierSlice hF T v t)‖
      ≤ ‖duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t‖ +
          ‖(b : ℂ) • freqFirstOfPair (duhamelUHat a b ha G hG_int hF T u₀ v t)
            (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t)‖ +
          ‖(a : ℂ) • duhamelUHat a b ha G hG_int hF T u₀ v t‖ +
          ‖kernelMultOp G hG_int (forcingFourierSlice hF T v t)‖ := by
        linarith [norm_add_le
          (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t +
            (b : ℂ) • freqFirstOfPair (duhamelUHat a b ha G hG_int hF T u₀ v t)
              (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t) +
            (a : ℂ) • duhamelUHat a b ha G hG_int hF T u₀ v t)
          (kernelMultOp G hG_int (forcingFourierSlice hF T v t)),
          norm_add_le
            (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t +
              (b : ℂ) • freqFirstOfPair (duhamelUHat a b ha G hG_int hF T u₀ v t)
                (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t))
            ((a : ℂ) • duhamelUHat a b ha G hG_int hF T u₀ v t),
          norm_add_le
            (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t)
            ((b : ℂ) • freqFirstOfPair (duhamelUHat a b ha G hG_int hF T u₀ v t)
              (duhamelU6Hat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t))]
    _ ≤ C₆ + |b| * (C₁ + C₆) + |a| * C₁ +
          (∫ x : ℝ, |G x|) *
            (hF.k * ‖stripSliceLp T (W162.val v) t‖ + ‖hF.h_memLp.toLp hF.h‖) := by
        linarith
    _ = dom t := by dsimp only [dom, C₀]; ring
    _ ≤ ‖dom t‖ := Real.le_norm_self _

/-! ### 2. Physical-Space $L^2(\mathbb{R} \times [0, T])$ Duhamel Lifts
(`duhamelU`, `duhamelU6`, `duhamelUt`) -/

/-- Physical-space Duhamel image $u \in L^2(\mathbb{R} \times [0, T])$. -/
@[expose] def duhamelU {a T : ℝ} (ha : 0 ≤ a)
    (b : ℝ) (G : ℝ → ℝ) (hG : Integrable G volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    (u₀ : SpaceH6) (v : W162 T) : Lp ℝ 2 (μStrip T) :=
  liftSliceLp T (fun t ↦ duhamelUSlice a b ha G hG hF T u₀ v t)
    (memLp_duhamelUSlice ha b G hG hF u₀ v)

/-- Definitional unfolding of `duhamelU`. -/
theorem duhamelU_def {a T : ℝ} (ha : 0 ≤ a)
    (b : ℝ) (G : ℝ → ℝ) (hG : Integrable G volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    (u₀ : SpaceH6) (v : W162 T) :
    duhamelU ha b G hG hF u₀ v =
      liftSliceLp T (fun t ↦ duhamelUSlice a b ha G hG hF T u₀ v t)
        (memLp_duhamelUSlice ha b G hG hF u₀ v) :=
  rfl

/-- Physical-space sixth-derivative Duhamel image $\partial_x^6 u \in
L^2(\mathbb{R} \times [0, T])$. -/
@[expose] def duhamelU6 {a T : ℝ} (ha : 0 ≤ a)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) : Lp ℝ 2 (μStrip T) :=
  liftSliceLp T (fun t ↦ duhamelU6Slice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t)
    (memLp_duhamelU6Slice ha b G G6 hG_int hG6 hG6_int hF u₀ v)

/-- Definitional unfolding of `duhamelU6`. -/
theorem duhamelU6_def {a T : ℝ} (ha : 0 ≤ a)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    duhamelU6 ha b G G6 hG_int hG6 hG6_int hF u₀ v =
      liftSliceLp T (fun t ↦ duhamelU6Slice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t)
        (memLp_duhamelU6Slice ha b G G6 hG_int hG6 hG6_int hF u₀ v) :=
  rfl

/-- Physical-space time-derivative Duhamel image $\partial_t u \in
L^2(\mathbb{R} \times [0, T])$. -/
@[expose] def duhamelUt {a T : ℝ} (ha : 0 ≤ a)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) : Lp ℝ 2 (μStrip T) :=
  liftSliceLp T (fun t ↦ duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t)
    (memLp_duhamelUtSlice ha b G G6 hG_int hG6 hG6_int hF u₀ v)

/-- Definitional unfolding of `duhamelUt`. -/
theorem duhamelUt_def {a T : ℝ} (ha : 0 ≤ a)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    duhamelUt ha b G G6 hG_int hG6 hG6_int hF u₀ v =
      liftSliceLp T (fun t ↦ duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v t)
        (memLp_duhamelUtSlice ha b G G6 hG_int hG6 hG6_int hF u₀ v) :=
  rfl

/-! ### 3. Plancherel Pairing and Weak Spatial Sixth Derivative of `duhamelU` -/

theorem integral_mul_eq_re_integral_star_fourier1DRealLp
    (f : Lp ℝ 2 (volume : Measure ℝ)) {ψ : ℝ → ℝ} (hψ : Integrable ψ volume)
    (hψ₂ : MemLp ψ 2 volume) :
    ∫ x : ℝ, f x * ψ x =
      (∫ p : ℝ, star (fourier1DReal ψ p) * fourier1DRealLp f p).re := by
  let ψC : Lp ℂ 2 (volume : Measure ℝ) := Complex.ofRealCLM.compLp (hψ₂.toLp ψ)
  let fC : Lp ℂ 2 (volume : Measure ℝ) := Complex.ofRealCLM.compLp f
  have hplan := Lp.inner_bochnerPlancherelEquiv ψC fC
  rw [← MeasureTheory.Lp.bochnerPlancherelEquivReal_def, ← fourier1DLp_def] at hplan
  change ⟪fourier1DRealLp (hψ₂.toLp ψ), fourier1DRealLp f⟫_ℂ = ⟪ψC, fC⟫_ℂ at hplan
  rw [L2.inner_def, L2.inner_def] at hplan
  have hL : (∫ p : ℝ, inner ℂ (fourier1DRealLp (hψ₂.toLp ψ) p) (fourier1DRealLp f p)) =
      ∫ p : ℝ, star (fourier1DReal ψ p) * fourier1DRealLp f p := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourier1DRealLp_toLp hψ hψ₂] with p hp
    rw [hp, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  have hR : (∫ x : ℝ, inner ℂ (ψC x) (fC x)).re = ∫ x : ℝ, f x * ψ x := by
    have hre : (∫ x : ℝ, inner ℂ (ψC x) (fC x)).re =
        ∫ x : ℝ, (inner ℂ (ψC x) (fC x)).re := by
      have hint : Integrable (fun x : ℝ ↦ inner ℂ (ψC x) (fC x)) volume :=
        L2.integrable_inner ψC fC
      exact (Complex.reCLM.integral_comp_comm hint).symm
    rw [hre]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hψ₂.toLp ψ),
      Complex.ofRealCLM.coeFn_compLp f, hψ₂.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, h3, RCLike.inner_apply,
      Complex.conj_ofReal]
    simp [mul_comm]
  rw [← hL, hplan, hR]

theorem weak_dx6_duhamelU {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hsupp : HasCompactSupport φ) :
    ∫ p : ℝ × ℝ, (duhamelU ha b G hG_int hF u₀ v) p *
      iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1 ∂(μStrip T) =
    ∫ p : ℝ × ℝ, (duhamelU6 ha b G G6 hG_int hG6 hG6_int hF u₀ v) p * φ p ∂(μStrip T) := by
  have hd6_cont : Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1) := by
    have hcd : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun p : ℝ × ℝ ↦ iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1) := by
      have h1 : ∀ (n : ℕ) {g : ℝ × ℝ → ℝ}, ContDiff ℝ (↑(⊤ : ℕ∞)) g →
          ContDiff ℝ (↑(⊤ : ℕ∞))
            (fun p : ℝ × ℝ ↦ iteratedDeriv n (fun x : ℝ ↦ g (x, p.2)) p.1) := by
        intro n
        induction n with
        | zero => intro g hg; simpa [iteratedDeriv_zero] using hg
        | succ n ih =>
            intro g hg
            have hd : ContDiff ℝ (↑(⊤ : ℕ∞))
                (fun p : ℝ × ℝ ↦ deriv (fun x : ℝ ↦ g (x, p.2)) p.1) := by
              have heq : (fun p : ℝ × ℝ ↦ deriv (fun x : ℝ ↦ g (x, p.2)) p.1) =
                  fun p : ℝ × ℝ ↦ fderiv ℝ g p (1, 0) := by
                ext ⟨x, t⟩
                have hf := ((hg.differentiable (by simp)) (x, t)).hasFDerivAt
                have hg_line : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
                  (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
                exact (hf.comp_hasDerivAt x hg_line).deriv
              rw [heq]
              exact (hg.fderiv_right (m := (↑(⊤ : ℕ∞))) (by simp)).clm_apply contDiff_const
            simpa [iteratedDeriv_succ'] using ih hd
      exact h1 6 hφ
    exact hcd.continuous
  have hd6_supp :
      HasCompactSupport (fun p : ℝ × ℝ ↦ iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1) := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun ⟨x, t⟩ hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    have hzero : (fun y : ℝ ↦ φ (y, t)) =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen ((tsupport φ)ᶜ) := (isClosed_tsupport (f := φ)).isOpen_compl
      have hnhds : (fun y : ℝ ↦ (y, t)) ⁻¹' (tsupport φ)ᶜ ∈ 𝓝 x :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          (hopen.mem_nhds hnot)
      filter_upwards [hnhds] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hd0 : iteratedDeriv 6 (fun y : ℝ ↦ φ (y, t)) x = 0 := by
      rw [hzero.iteratedDeriv_eq]; simp
    exact hx hd0
  dsimp only [duhamelU, duhamelU6]
  rw [integral_liftSliceLp_mul hT _ _ hd6_cont hd6_supp,
    integral_liftSliceLp_mul hT _ _ hφ.continuous hsupp]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := T) hT]
  refine Eventually.of_forall fun t ht ↦ ?_
  let ψ : ℝ → ℝ := fun x ↦ φ (x, t)
  have hψ_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ :=
    hφ.comp (contDiff_id.prodMk contDiff_const)
  have hψ_supp : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hsupp.isCompact.image continuous_fst) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    exact ⟨(x, t), subset_tsupport φ hx, rfl⟩
  have hψ_int : Integrable ψ volume := hψ_smooth.continuous.integrable_of_hasCompactSupport hψ_supp
  have hψ_mem2 : MemLp ψ 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hψ_smooth.continuous.aestronglyMeasurable]
    exact (((continuous_pow 2).comp hψ_smooth.continuous.norm).integrable_of_hasCompactSupport
      (hψ_supp.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp)))
  have hψ6_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv 6 ψ) := by
    have h1 : ∀ (n : ℕ) {g : ℝ → ℝ}, ContDiff ℝ (↑(⊤ : ℕ∞)) g →
        ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv n g) := by
      intro n
      induction n with
      | zero => intro g hg; simpa [iteratedDeriv_zero] using hg
      | succ n ih =>
          intro g hg
          simpa [iteratedDeriv_succ'] using ih (contDiff_infty_iff_deriv.mp hg).2
    exact h1 6 hψ_smooth
  have hψ6_supp : HasCompactSupport (iteratedDeriv 6 ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    have hzero : ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport (f := ψ)).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hd0 : iteratedDeriv 6 ψ x = 0 := by rw [hzero.iteratedDeriv_eq]; simp
    exact hx hd0
  have hψ6_int : Integrable (iteratedDeriv 6 ψ) volume :=
    hψ6_smooth.continuous.integrable_of_hasCompactSupport hψ6_supp
  have hψ6_mem2 : MemLp (iteratedDeriv 6 ψ) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hψ6_smooth.continuous.aestronglyMeasurable]
    exact (((continuous_pow 2).comp hψ6_smooth.continuous.norm).integrable_of_hasCompactSupport
      (hψ6_supp.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp)))
  have hiter : HasWeakIterDeriv1D 6 ψ (iteratedDeriv 6 ψ) :=
    ContDiff.hasWeakIterDeriv1D (hψ_smooth.of_le (by simp))
  rw [integral_mul_eq_re_integral_star_fourier1DRealLp _ hψ6_int hψ6_mem2,
    integral_mul_eq_re_integral_star_fourier1DRealLp _ hψ_int hψ_mem2,
    fourier1DRealLp_duhamelUSlice ha ht.1.le ht.2 b G hG_int hF u₀ v,
    fourier1DRealLp_duhamelU6Slice ha ht.1.le ht.2 b G G6 hG_int hG6 hG6_int hF u₀ v]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_duhamelU6Hat_ae ha ht.1.le ht.2 b G G6 hG_int hG6 hG6_int hF u₀ v]
    with p hp
  rw [hp, fourier1DReal_of_hasWeakIterDeriv1D hψ_int hψ6_int hiter p]
  have hpow : (Complex.I * (p : ℂ)) ^ 6 = ((-p ^ 6 : ℝ) : ℂ) := by
    calc (Complex.I * (p : ℂ)) ^ 6 = (Complex.I ^ 2) ^ 3 * (p : ℂ) ^ 6 := by ring
      _ = (-1 : ℂ) ^ 3 * (p : ℂ) ^ 6 := by rw [Complex.I_sq]
      _ = ((-p ^ 6 : ℝ) : ℂ) := by push_cast; ring
  rw [hpow, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

end Papers.arxiv_2504_10628

end
