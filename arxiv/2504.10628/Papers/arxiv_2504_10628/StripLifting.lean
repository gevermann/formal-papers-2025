module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_10628.AssumptionsAndNemytskii
public import Papers.arxiv_2504_10628.FourierEstimates
public import Papers.arxiv_2504_10628.FunctionSpaces

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Isometric Lifting of $L^2([0, T]; L^2(\mathbb{R}))$ Curves

This module constructs the isometric lifting map `liftSliceLp` from Bochner square-integrable
curves $F : (0, T] \to L^2(\mathbb{R})$ into $L^2(\mathbb{R} \times [0, T])$ (`Lp ℝ 2 (μStrip T)`),
proves its slicewise $L^2$ norm identity and Fubini pairing formula, and provides the lifting
bridge for the Duhamel operator $t_{a,b}$.

## Main declarations

* `liftSliceLp`, `norm_sq_liftSliceLp`, `liftSliceLp_sub` — isometric lifting of
  `MemLp F 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T))` into `Lp ℝ 2 (μStrip T)`.

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`), Section 2:
  * Supporting space-time lifting for `\label{uxtl2}`,
    and `\label{duh}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Simple-Function Strip Lifting and Isometric Extension -/

/-- Indicator strip function $(x, t) \mapsto \mathbf{1}_E(t)\,g(x)$ on
$\mathbb{R} \times \mathbb{R}$ for $g \in L^2(\mathbb{R})$ and $E \subseteq \mathbb{R}$. -/
def indicatorStripFn (E : Set ℝ) (g : Lp ℝ 2 (volume : Measure ℝ)) (p : ℝ × ℝ) : ℝ :=
  E.indicator (fun _ ↦ g p.1) p.2

lemma aestronglyMeasurable_indicatorStripFn (T : ℝ) {E : Set ℝ} (hE : MeasurableSet E)
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    AEStronglyMeasurable (indicatorStripFn E g) (μStrip T) := by
  have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1) (μStrip T) :=
    (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h2 : MeasurableSet ((Prod.snd ⁻¹' E) : Set (ℝ × ℝ)) := measurable_snd hE
  have heq : indicatorStripFn E g = (Prod.snd ⁻¹' E).indicator (fun p : ℝ × ℝ ↦ g p.1) := by
    ext ⟨x, t⟩
    by_cases ht : t ∈ E <;> simp [indicatorStripFn, ht]
  rw [heq]
  exact h1.indicator h2

lemma memLp_indicatorStripFn (T : ℝ) {E : Set ℝ} (hE : MeasurableSet E)
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    MemLp (indicatorStripFn E g) 2 (μStrip T) := by
  rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_indicatorStripFn T hE g)]
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ g p.1 ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) p.2)
      ((volume : Measure ℝ).prod μ_t) := by
    have h1 : Integrable (fun x : ℝ ↦ g x ^ 2) volume := (Lp.memLp g).integrable_sq
    have h2 : Integrable (fun t : ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) t) μ_t :=
      (integrable_const (1 : ℝ)).indicator hE
    exact h1.mul_prod h2
  refine hint_prod.congr (.of_forall fun ⟨x, t⟩ ↦ ?_)
  by_cases ht : t ∈ E
  · simp [indicatorStripFn, ht]
  · simp [indicatorStripFn, ht]

/-- Element of $L^2(\mathbb{R} \times [0, T])$ representing `indicatorStripFn E g`. -/
def indicatorStripLp (T : ℝ) {E : Set ℝ} (hE : MeasurableSet E)
    (g : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℝ 2 (μStrip T) :=
  (memLp_indicatorStripFn T hE g).toLp (indicatorStripFn E g)

lemma coeFn_indicatorStripLp (T : ℝ) {E : Set ℝ} (hE : MeasurableSet E)
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    (⇑(indicatorStripLp T hE g) : ℝ × ℝ → ℝ) =ᵐ[μStrip T]
      fun p ↦ E.indicator (fun _ ↦ g p.1) p.2 :=
  (memLp_indicatorStripFn T hE g).coeFn_toLp

/-- Lift a simple function $s : \mathbb{R} \to L^2(\mathbb{R})$ into
$L^2(\mathbb{R} \times [0, T])$ by summing indicator strip lifts over its finite range. -/
def simpleStripLift (T : ℝ) (s : SimpleFunc ℝ (Lp ℝ 2 (volume : Measure ℝ))) :
    Lp ℝ 2 (μStrip T) :=
  ∑ g ∈ s.range, indicatorStripLp T (s.measurableSet_fiber g) g

lemma coeFn_simpleStripLift (T : ℝ) (s : SimpleFunc ℝ (Lp ℝ 2 (volume : Measure ℝ))) :
    (⇑(simpleStripLift T s) : ℝ × ℝ → ℝ) =ᵐ[μStrip T] fun p ↦ (s p.2) p.1 := by
  classical
  have hsum : (⇑(simpleStripLift T s) : ℝ × ℝ → ℝ) =ᵐ[μStrip T]
      fun p ↦ ∑ g ∈ s.range, (⇑(indicatorStripLp T (s.measurableSet_fiber g) g) : ℝ × ℝ → ℝ) p := by
    dsimp only [simpleStripLift]
    induction s.range using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero ℝ 2 (μStrip T)
    | @insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (indicatorStripLp T (s.measurableSet_fiber a) a)
          (∑ g ∈ S, indicatorStripLp T (s.measurableSet_fiber g) g), ih] with p h1 h2
        rw [h1, Pi.add_apply, h2]
  have hfib : ∀ g ∈ s.range,
      (⇑(indicatorStripLp T (s.measurableSet_fiber g) g) : ℝ × ℝ → ℝ) =ᵐ[μStrip T]
        fun p ↦ (s ⁻¹' {g}).indicator (fun _ ↦ g p.1) p.2 :=
    fun g _ ↦ coeFn_indicatorStripLp T (s.measurableSet_fiber g) g
  have hfib_all : ∀ᵐ p : ℝ × ℝ ∂(μStrip T), ∀ g ∈ s.range,
      (⇑(indicatorStripLp T (s.measurableSet_fiber g) g) : ℝ × ℝ → ℝ) p =
        (s ⁻¹' {g}).indicator (fun _ ↦ g p.1) p.2 :=
    (ae_ball_iff (Finset.countable_toSet s.range)).mpr hfib
  filter_upwards [hsum, hfib_all] with p hp hfg
  rw [hp]
  calc ∑ g ∈ s.range, (⇑(indicatorStripLp T (s.measurableSet_fiber g) g) : ℝ × ℝ → ℝ) p
      = ∑ g ∈ s.range, (s ⁻¹' {g}).indicator (fun _ ↦ g p.1) p.2 :=
        Finset.sum_congr rfl fun g hg ↦ hfg g hg
    _ = (s p.2) p.1 := by
        have hmem : s p.2 ∈ s.range := SimpleFunc.mem_range_self s p.2
        rw [Finset.sum_eq_single (s p.2)]
        · simp
        · intro g _ hne
          simp [Set.indicator_of_notMem, Ne.symm hne]
        · intro hnot
          exact False.elim (hnot hmem)

lemma memLp_simpleFunc_restrict (T : ℝ) (s : SimpleFunc ℝ (Lp ℝ 2 (volume : Measure ℝ))) :
    MemLp s 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
  refine MemLp.of_bound s.aestronglyMeasurable (∑ g ∈ s.range, ‖g‖) (.of_forall fun t ↦ ?_)
  have hmem : s t ∈ s.range := SimpleFunc.mem_range_self s t
  exact Finset.single_le_sum (fun g _ ↦ norm_nonneg g) hmem

/-- Embed a simple function $s : \mathbb{R} \to L^2(\mathbb{R})$ as an element of the Bochner
space $L^2((0, T]; L^2(\mathbb{R}))$. -/
abbrev simpleFuncToLp (T : ℝ) (s : SimpleFunc ℝ (Lp ℝ 2 (volume : Measure ℝ))) :
    Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) :=
  (memLp_simpleFunc_restrict T s).toLp s

lemma coe_eq_simpleFuncToLp_of_mk {T : ℝ}
    {sf : Lp.simpleFunc (Lp ℝ 2 (volume : Measure ℝ)) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T))}
    {s : SimpleFunc ℝ (Lp ℝ 2 (volume : Measure ℝ))}
    {hsm : AEStronglyMeasurable (⇑s) ((volume : Measure ℝ).restrict (Set.Ioc 0 T))}
    (hs : AEEqFun.mk ⇑s hsm =
      (sf : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T))).1) :
    (sf : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) =
      simpleFuncToLp T s := by
  apply Lp.ext
  have h1 : (⇑(sf : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) : ℝ → Lp ℝ 2 volume) =ᵐ[
      (volume : Measure ℝ).restrict (Set.Ioc 0 T)] s := by
    change (⇑((sf : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T))).1) : ℝ → Lp ℝ 2 volume) =ᵐ[_] s
    rw [← hs]
    exact AEEqFun.coeFn_mk _ _
  exact h1.trans (memLp_simpleFunc_restrict T s).coeFn_toLp.symm

lemma simpleFuncToLp_sub (T : ℝ)
    (s₁ s₂ : SimpleFunc ℝ (Lp ℝ 2 (volume : Measure ℝ))) :
    simpleFuncToLp T (s₁ - s₂) = simpleFuncToLp T s₁ - simpleFuncToLp T s₂ := by
  apply Lp.ext
  filter_upwards [(memLp_simpleFunc_restrict T (s₁ - s₂)).coeFn_toLp,
    Lp.coeFn_sub (simpleFuncToLp T s₁) (simpleFuncToLp T s₂),
    (memLp_simpleFunc_restrict T s₁).coeFn_toLp,
    (memLp_simpleFunc_restrict T s₂).coeFn_toLp] with t h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4]
  rfl

lemma norm_sq_simpleStripLift (T : ℝ)
    (s : SimpleFunc ℝ (Lp ℝ 2 (volume : Measure ℝ))) :
    ‖simpleStripLift T s‖ ^ 2 = ‖simpleFuncToLp T s‖ ^ 2 := by
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
  rw [← Lp.integral_norm_sq_eq_norm_sq (simpleStripLift T s),
    ← Lp.integral_norm_sq_eq_norm_sq (simpleFuncToLp T s)]
  have h1 : ∫ p : ℝ × ℝ, ‖simpleStripLift T s p‖ ^ 2 ∂(μStrip T) =
      ∫ p : ℝ × ℝ, ‖(s p.2) p.1‖ ^ 2 ∂((volume : Measure ℝ).prod μ_t) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_simpleStripLift T s] with p hp
    rw [hp]
  have h2 : ∫ p : ℝ × ℝ, ‖(s p.2) p.1‖ ^ 2 ∂((volume : Measure ℝ).prod μ_t) =
      ∫ t : ℝ, ∫ x : ℝ, ‖(s t) x‖ ^ 2 ∂volume ∂μ_t := by
    have hint : Integrable (fun p : ℝ × ℝ ↦ ‖(s p.2) p.1‖ ^ 2)
        ((volume : Measure ℝ).prod μ_t) := by
      have hmem := (Lp.memLp (simpleStripLift T s)).integrable_sq
      refine hmem.congr ?_
      filter_upwards [coeFn_simpleStripLift T s] with p hp
      simp [hp]
    rw [integral_prod_symm _ hint]
  have h3 : ∫ t : ℝ, ‖(simpleFuncToLp T s) t‖ ^ 2 ∂μ_t =
      ∫ t : ℝ, ∫ x : ℝ, ‖(s t) x‖ ^ 2 ∂volume ∂μ_t := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_simpleFunc_restrict T s).coeFn_toLp] with t ht
    rw [ht, ← Lp.integral_norm_sq_eq_norm_sq (s t)]
  rw [h1, h2, h3]

lemma norm_simpleStripLift (T : ℝ)
    (s : SimpleFunc ℝ (Lp ℝ 2 (volume : Measure ℝ))) :
    ‖simpleStripLift T s‖ = ‖simpleFuncToLp T s‖ := by
  have hsq := norm_sq_simpleStripLift T s
  nlinarith [norm_nonneg (simpleStripLift T s), norm_nonneg (simpleFuncToLp T s)]

lemma simpleStripLift_sub (T : ℝ)
    (s₁ s₂ : SimpleFunc ℝ (Lp ℝ 2 (volume : Measure ℝ))) :
    simpleStripLift T (s₁ - s₂) = simpleStripLift T s₁ - simpleStripLift T s₂ := by
  apply Lp.ext
  have hpair : ∀ g₁ ∈ s₁.range, ∀ g₂ ∈ s₂.range,
      ∀ᵐ p : ℝ × ℝ ∂(μStrip T), (⇑(g₁ - g₂) : ℝ → ℝ) p.1 = g₁ p.1 - g₂ p.1 := by
    intro g₁ _ g₂ _
    have hx := Lp.coeFn_sub g₁ g₂
    have hfst := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ).restrict (Set.Ioc 0 T))).ae_eq_comp hx
    filter_upwards [hfst] with p hp
    exact hp
  have hpair_all : ∀ᵐ p : ℝ × ℝ ∂(μStrip T),
      ∀ g₁ ∈ s₁.range, ∀ g₂ ∈ s₂.range, (⇑(g₁ - g₂) : ℝ → ℝ) p.1 = g₁ p.1 - g₂ p.1 := by
    refine (ae_ball_iff (Finset.countable_toSet s₁.range)).mpr fun g₁ hg₁ ↦ ?_
    refine (ae_ball_iff (Finset.countable_toSet s₂.range)).mpr fun g₂ hg₂ ↦ ?_
    exact hpair g₁ hg₁ g₂ hg₂
  filter_upwards [coeFn_simpleStripLift T (s₁ - s₂),
    Lp.coeFn_sub (simpleStripLift T s₁) (simpleStripLift T s₂),
    coeFn_simpleStripLift T s₁, coeFn_simpleStripLift T s₂, hpair_all] with p h1 h2 h3 h4 h5
  rw [h1, h2, Pi.sub_apply, h3, h4]
  exact h5 (s₁ p.2) (SimpleFunc.mem_range_self s₁ p.2) (s₂ p.2) (SimpleFunc.mem_range_self s₂ p.2)

lemma simpleStripLift_eq_of_toLp_eq (T : ℝ)
    (s₁ s₂ : SimpleFunc ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (heq : simpleFuncToLp T s₁ = simpleFuncToLp T s₂) :
    simpleStripLift T s₁ = simpleStripLift T s₂ := by
  have h0 : ‖simpleStripLift T s₁ - simpleStripLift T s₂‖ = 0 := by
    rw [← simpleStripLift_sub, norm_simpleStripLift, simpleFuncToLp_sub, heq, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Lifting map from simple functions in $L^2((0, T]; L^2(\mathbb{R}))$ into
$L^2(\mathbb{R} \times [0, T])$. -/
def lpSimpleFuncLift (T : ℝ)
    (sf : Lp.simpleFunc (Lp ℝ 2 (volume : Measure ℝ)) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) :
    Lp ℝ 2 (μStrip T) :=
  simpleStripLift T sf.2.choose

lemma lpSimpleFuncLift_eq (T : ℝ) (s : SimpleFunc ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (sf : Lp.simpleFunc (Lp ℝ 2 (volume : Measure ℝ)) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)))
    (hsf : (sf : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) = simpleFuncToLp T s) :
    lpSimpleFuncLift T sf = simpleStripLift T s := by
  apply simpleStripLift_eq_of_toLp_eq
  have hch : simpleFuncToLp T sf.2.choose =
      (sf : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) :=
    (coe_eq_simpleFuncToLp_of_mk sf.2.choose_spec).symm
  exact hch.trans hsf

lemma isometry_lpSimpleFuncLift (T : ℝ) :
    Isometry (lpSimpleFuncLift T) := by
  rw [isometry_iff_dist_eq]
  intro sf₁ sf₂
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  obtain ⟨s₁, hs₁⟩ := sf₁.2
  obtain ⟨s₂, hs₂⟩ := sf₂.2
  have hsf₁ : (sf₁ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) = simpleFuncToLp T s₁ :=
    coe_eq_simpleFuncToLp_of_mk hs₁
  have hsf₂ : (sf₂ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) = simpleFuncToLp T s₂ :=
    coe_eq_simpleFuncToLp_of_mk hs₂
  rw [lpSimpleFuncLift_eq T s₁ sf₁ hsf₁, lpSimpleFuncLift_eq T s₂ sf₂ hsf₂,
    ← simpleStripLift_sub, norm_simpleStripLift, simpleFuncToLp_sub, ← hsf₁, ← hsf₂]

/-- Isometric extension of `lpSimpleFuncLift` from simple functions to the full Bochner space
$L^2((0, T]; L^2(\mathbb{R})) \to L^2(\mathbb{R} \times [0, T])$. -/
def bochnerStripLift (T : ℝ)
    (Φ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) :
    Lp ℝ 2 (μStrip T) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  (Lp.simpleFunc.isDenseInducing ENNReal.ofNat_ne_top).extend (lpSimpleFuncLift T) Φ

lemma bochnerStripLift_coe_simpleFunc (T : ℝ)
    (sf : Lp.simpleFunc (Lp ℝ 2 (volume : Measure ℝ)) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) :
    bochnerStripLift T (sf : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) =
      lpSimpleFuncLift T sf := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact (Lp.simpleFunc.isDenseInducing ENNReal.ofNat_ne_top).extend_eq
    (isometry_lpSimpleFuncLift T).continuous sf

lemma continuous_bochnerStripLift (T : ℝ) :
    Continuous (bochnerStripLift T) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine (Lp.simpleFunc.isDenseInducing ENNReal.ofNat_ne_top).continuous_extend fun b ↦ ?_
  have hne : NeBot (comap (Subtype.val :
      Lp.simpleFunc (Lp ℝ 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) →
      Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) (𝓝 b)) := by
    refine Filter.comap_neBot fun U hU ↦ ?_
    obtain ⟨V, hVU, hVopen, hVb⟩ := mem_nhds_iff.mp hU
    obtain ⟨sf, hsfV⟩ :=
      DenseRange.exists_mem_open (Lp.simpleFunc.denseRange ENNReal.ofNat_ne_top) hVopen ⟨b, hVb⟩
    exact ⟨sf, hVU hsfV⟩
  have hcauchy : Cauchy (comap (Subtype.val :
      Lp.simpleFunc (Lp ℝ 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) →
      Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) (𝓝 b)) :=
    cauchy_nhds.comap' isometry_subtype_coe.isUniformInducing.comap_uniformity.le hne
  exact CompleteSpace.complete (hcauchy.map (isometry_lpSimpleFuncLift T).uniformContinuous)

lemma isometry_bochnerStripLift (T : ℝ) :
    Isometry (bochnerStripLift T) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  rw [isometry_iff_dist_eq]
  intro Φ₁ Φ₂
  have hcontL : Continuous (fun p :
      Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) ×
      Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) ↦
      dist (bochnerStripLift T p.1) (bochnerStripLift T p.2)) := by
    have hb := continuous_bochnerStripLift T
    fun_prop
  have hcontR : Continuous (fun p :
      Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) ×
      Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) ↦
      dist p.1 p.2) := by
    fun_prop
  have hdense := (Lp.simpleFunc.denseRange (E := Lp ℝ 2 (volume : Measure ℝ)) (p := 2)
    (μ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)) ENNReal.ofNat_ne_top).prodMap
    (Lp.simpleFunc.denseRange (E := Lp ℝ 2 (volume : Measure ℝ)) (p := 2)
      (μ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)) ENNReal.ofNat_ne_top)
  change (fun p ↦ dist (bochnerStripLift T p.1) (bochnerStripLift T p.2)) (Φ₁, Φ₂) =
    (fun p ↦ dist p.1 p.2) (Φ₁, Φ₂)
  refine hdense.induction_on (Φ₁, Φ₂) (isClosed_eq hcontL hcontR) fun ⟨sf₁, sf₂⟩ ↦ ?_
  dsimp only [Prod.map_apply]
  rw [bochnerStripLift_coe_simpleFunc, bochnerStripLift_coe_simpleFunc]
  exact (isometry_lpSimpleFuncLift T).dist_eq sf₁ sf₂

lemma bochnerStripLift_zero (T : ℝ) :
    bochnerStripLift T 0 = 0 := by
  have h0 : (0 : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) =
      ((0 : Lp.simpleFunc (Lp ℝ 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) :
        Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
          ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) := rfl
  rw [h0, bochnerStripLift_coe_simpleFunc, lpSimpleFuncLift_eq T (0 : SimpleFunc _ _) 0]
  · simp only [simpleStripLift, SimpleFunc.range_zero, Finset.sum_singleton]
    have h0_val : (⇑(0 : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume] 0 :=
      Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)
    have h0_fst := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ).restrict (Set.Ioc 0 T))).ae_eq_comp h0_val
    apply Lp.ext
    filter_upwards [coeFn_indicatorStripLp T
        ((0 : SimpleFunc ℝ (Lp ℝ 2 (volume : Measure ℝ))).measurableSet_fiber 0) 0,
      Lp.coeFn_zero ℝ 2 (μStrip T), h0_fst] with p h1 h2 h3
    rw [h1, h2, Pi.zero_apply]
    by_cases hp : p.2 ∈ (0 : SimpleFunc ℝ (Lp ℝ 2 (volume : Measure ℝ))) ⁻¹' {0} <;>
      simp
  · rw [← h0]
    apply Lp.ext
    filter_upwards [(memLp_simpleFunc_restrict T (0 : SimpleFunc _ _)).coeFn_toLp,
      Lp.coeFn_zero (Lp ℝ 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T))] with t h1 h2
    rw [h2, h1]
    rfl

lemma norm_bochnerStripLift (T : ℝ)
    (Φ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) :
    ‖bochnerStripLift T Φ‖ = ‖Φ‖ := by
  rw [← dist_zero_right, ← bochnerStripLift_zero T,
    (isometry_bochnerStripLift T).dist_eq, dist_zero_right]

lemma bochnerStripLift_sub (T : ℝ)
    (Φ₁ Φ₂ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) :
    bochnerStripLift T (Φ₁ - Φ₂) = bochnerStripLift T Φ₁ - bochnerStripLift T Φ₂ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let D : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) →
      Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) →
      Lp ℝ 2 (μStrip T) :=
    fun x y ↦ bochnerStripLift T (x - y) - (bochnerStripLift T x - bochnerStripLift T y)
  have hcont : Continuous (fun p :
      Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) ×
      Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) ↦
      D p.1 p.2) := by
    have hb := (isometry_bochnerStripLift T).continuous
    fun_prop
  have hdense := (Lp.simpleFunc.denseRange (E := Lp ℝ 2 (volume : Measure ℝ)) (p := 2)
    (μ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)) ENNReal.ofNat_ne_top).prodMap
    (Lp.simpleFunc.denseRange (E := Lp ℝ 2 (volume : Measure ℝ)) (p := 2)
      (μ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)) ENNReal.ofNat_ne_top)
  have hzero : D Φ₁ Φ₂ = 0 := by
    change (fun p ↦ D p.1 p.2) (Φ₁, Φ₂) = 0
    refine hdense.induction_on (Φ₁, Φ₂) (isClosed_eq hcont continuous_const) fun ⟨sf₁, sf₂⟩ ↦ ?_
    dsimp only [D, Prod.map_apply]
    obtain ⟨s₁, hs₁⟩ := sf₁.2
    obtain ⟨s₂, hs₂⟩ := sf₂.2
    have hsf₁ : (sf₁ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) = simpleFuncToLp T s₁ :=
      coe_eq_simpleFuncToLp_of_mk hs₁
    have hsf₂ : (sf₂ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) = simpleFuncToLp T s₂ :=
      coe_eq_simpleFuncToLp_of_mk hs₂
    let sf₁₂ : Lp.simpleFunc (Lp ℝ 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) :=
      (s₁ - s₂).toLp (memLp_simpleFunc_restrict T (s₁ - s₂))
    have hsf₁₂ : (sf₁₂ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) = simpleFuncToLp T (s₁ - s₂) :=
      coe_eq_simpleFuncToLp_of_mk rfl
    have hsub_eq : (sf₁ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) -
        (sf₂ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
          ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) =
        (sf₁₂ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2
          ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) := by
      rw [hsf₁, hsf₂, hsf₁₂, simpleFuncToLp_sub]
    rw [hsub_eq, bochnerStripLift_coe_simpleFunc, bochnerStripLift_coe_simpleFunc,
      bochnerStripLift_coe_simpleFunc, lpSimpleFuncLift_eq T s₁ sf₁ hsf₁,
      lpSimpleFuncLift_eq T s₂ sf₂ hsf₂, lpSimpleFuncLift_eq T (s₁ - s₂) sf₁₂ hsf₁₂,
      simpleStripLift_sub]
    exact sub_self _
  exact sub_eq_zero.mp hzero

/-! ### 2. Public `liftSliceLp` API and Fubini Pairing -/

/-- Isometric lift of a Bochner $L^2((0, T]; L^2(\mathbb{R}))$ curve into
$L^2(\mathbb{R} \times [0, T])$. -/
@[expose] def liftSliceLp (T : ℝ) (F : ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (hF : MemLp F 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) :
    Lp ℝ 2 (μStrip T) :=
  bochnerStripLift T (hF.toLp F)

/-- Exact $L^2(\mathbb{R} \times [0, T])$ squared-norm identity:
$\|\mathrm{lift}(F)\|_{L^2(\mathbb{R} \times [0, T])}^2 =
  \int_0^T \|F(t)\|_{L^2(\mathbb{R})}^2\,dt$. -/
theorem norm_sq_liftSliceLp {T : ℝ} (hT : 0 ≤ T) (F : ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (hF : MemLp F 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) :
    ‖liftSliceLp T F hF‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2 := by
  dsimp only [liftSliceLp]
  rw [norm_bochnerStripLift, ← Lp.integral_norm_sq_eq_norm_sq (hF.toLp F),
    intervalIntegral.integral_of_le hT]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with t ht
  rw [ht]

/-- Difference compatibility of `liftSliceLp`:
$\mathrm{lift}(F_1 - F_2) = \mathrm{lift}(F_1) - \mathrm{lift}(F_2)$. -/
theorem liftSliceLp_sub (T : ℝ) (F₁ F₂ : ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (hF₁ : MemLp F₁ 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T)))
    (hF₂ : MemLp F₂ 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) :
    liftSliceLp T (fun t ↦ F₁ t - F₂ t) (hF₁.sub hF₂) =
      liftSliceLp T F₁ hF₁ - liftSliceLp T F₂ hF₂ := by
  dsimp only [liftSliceLp]
  have htoLp : (hF₁.sub hF₂).toLp (fun t ↦ F₁ t - F₂ t) = hF₁.toLp F₁ - hF₂.toLp F₂ := by
    have h1 : (⇑((hF₁.sub hF₂).toLp (fun t ↦ F₁ t - F₂ t)) : ℝ → Lp ℝ 2 volume) =ᵐ[
        (volume : Measure ℝ).restrict (Set.Ioc 0 T)] fun t ↦ F₁ t - F₂ t :=
      (hF₁.sub hF₂).coeFn_toLp
    apply Lp.ext
    filter_upwards [h1, Lp.coeFn_sub (hF₁.toLp F₁) (hF₂.toLp F₂),
      hF₁.coeFn_toLp, hF₂.coeFn_toLp] with t h1' h2 h3 h4
    rw [h1', h2, Pi.sub_apply, h3, h4]
  rw [htoLp, bochnerStripLift_sub]

lemma hasCompactSupport_slice_fst {ψ : ℝ × ℝ → ℝ} (hψ_supp : HasCompactSupport ψ) (t : ℝ) :
    HasCompactSupport (fun x : ℝ ↦ ψ (x, t)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hψ_supp.isCompact.image continuous_fst) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  exact ⟨(x, t), subset_tsupport ψ hx, rfl⟩

lemma memLp_slice_fst {ψ : ℝ × ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (t : ℝ) :
    MemLp (fun x : ℝ ↦ ψ (x, t)) 2 (volume : Measure ℝ) := by
  have hcont : Continuous (fun x : ℝ ↦ ψ (x, t)) :=
    hψ_cont.comp (continuous_id.prodMk continuous_const)
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hsupp2 : HasCompactSupport (fun x : ℝ ↦ ‖ψ (x, t)‖ ^ 2) :=
    (hasCompactSupport_slice_fst hψ_supp t).comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp)
  exact (hcont.norm.pow 2).integrable_of_hasCompactSupport hsupp2

/-- Spatial $L^2(\mathbb{R})$ time-slice $x \mapsto \psi(x, t)$ of a continuous compactly
supported test function $\psi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
abbrev testSliceLp {ψ : ℝ × ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (t : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_slice_fst hψ_cont hψ_supp t).toLp (fun x ↦ ψ (x, t))

lemma memLp_testSliceLp (T : ℝ) {ψ : ℝ × ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) :
    MemLp (testSliceLp hψ_cont hψ_supp) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
  obtain ⟨M, hM⟩ := hψ_supp.isCompact.exists_bound_of_continuousOn hψ_cont.continuousOn
  have hsupp_x : ∀ t : ℝ, Function.support (fun x : ℝ ↦ ψ (x, t)) ⊆
      Prod.fst '' tsupport ψ := by
    intro t x hx
    exact ⟨(x, t), subset_tsupport ψ hx, rfl⟩
  let Kx : Set ℝ := Prod.fst '' tsupport ψ
  have hKx : IsCompact Kx := hψ_supp.isCompact.image continuous_fst
  let C : ℝ := max M 0 * Real.sqrt (volume.real Kx)
  have hbound : ∀ t : ℝ, ‖testSliceLp hψ_cont hψ_supp t‖ ≤ C := by
    intro t
    have hsq : ‖testSliceLp hψ_cont hψ_supp t‖ ^ 2 ≤ C ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (testSliceLp hψ_cont hψ_supp t)]
      have hcongr : ∫ x : ℝ, ‖testSliceLp hψ_cont hψ_supp t x‖ ^ 2 =
          ∫ x : ℝ, ‖ψ (x, t)‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_slice_fst hψ_cont hψ_supp t).coeFn_toLp] with x hx
        rw [hx]
      rw [hcongr]
      have hint_rhs : Integrable (fun x : ℝ ↦ Kx.indicator (fun _ ↦ max M 0 ^ 2) x) volume :=
        (integrableOn_const (hs := hKx.measure_lt_top.ne)).integrable_indicator
          hKx.measurableSet
      have hint_lhs : Integrable (fun x : ℝ ↦ ‖ψ (x, t)‖ ^ 2) volume :=
        ((memLp_slice_fst hψ_cont hψ_supp t).integrable_sq).congr (.of_forall fun _ ↦ by simp)
      calc ∫ x : ℝ, ‖ψ (x, t)‖ ^ 2
          ≤ ∫ x : ℝ, Kx.indicator (fun _ ↦ max M 0 ^ 2) x := by
            refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
            by_cases hx : x ∈ Function.support (fun y : ℝ ↦ ψ (y, t))
            · have hxt : (x, t) ∈ tsupport ψ := subset_tsupport ψ hx
              have hkx : x ∈ Kx := ⟨(x, t), hxt, rfl⟩
              rw [Set.indicator_of_mem hkx]
              have hm : ‖ψ (x, t)‖ ≤ max M 0 := (hM (x, t) hxt).trans (le_max_left M 0)
              nlinarith [norm_nonneg (ψ (x, t))]
            · rw [Function.notMem_support.mp hx, norm_zero, sq, mul_zero]
              exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
        _ = max M 0 ^ 2 * volume.real Kx := by
            rw [integral_indicator hKx.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
        _ = C ^ 2 := by
            dsimp only [C]
            rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hC : 0 ≤ C := mul_nonneg (le_max_right M 0) (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg (testSliceLp hψ_cont hψ_supp t)]
  have hmeas : AEStronglyMeasurable (testSliceLp hψ_cont hψ_supp) μ_t := by
    have hcont_t : Continuous (testSliceLp hψ_cont hψ_supp) := by
      rw [Metric.continuous_iff]
      intro t₀ ε hε
      let Kt : Set ℝ := (Prod.snd '' tsupport ψ) ∪ Set.Icc (t₀ - 1) (t₀ + 1)
      have hKt : IsCompact Kt :=
        (hψ_supp.isCompact.image continuous_snd).union isCompact_Icc
      let K : Set (ℝ × ℝ) := Kx ×ˢ Kt
      have hK : IsCompact K := hKx.prod hKt
      have hunif := hK.uniformContinuousOn_of_continuous hψ_cont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at hunif
      let R : ℝ := Real.sqrt (volume.real Kx) + 1
      have hR : 0 < R := by positivity
      obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / R) (div_pos hε hR)
      refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun t ht ↦ ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖testSliceLp hψ_cont hψ_supp t - testSliceLp hψ_cont hψ_supp t₀‖ ^ 2 ≤
          (ε / R) ^ 2 * volume.real Kx := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        have hcongr : ∫ x : ℝ,
            ‖(testSliceLp hψ_cont hψ_supp t - testSliceLp hψ_cont hψ_supp t₀) x‖ ^ 2 =
            ∫ x : ℝ, ‖ψ (x, t) - ψ (x, t₀)‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (testSliceLp hψ_cont hψ_supp t)
              (testSliceLp hψ_cont hψ_supp t₀),
            (memLp_slice_fst hψ_cont hψ_supp t).coeFn_toLp,
            (memLp_slice_fst hψ_cont hψ_supp t₀).coeFn_toLp] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
        rw [hcongr]
        have hint_rhs : Integrable (fun x : ℝ ↦ Kx.indicator (fun _ ↦ (ε / R) ^ 2) x) volume :=
          (integrableOn_const (hs := hKx.measure_lt_top.ne)).integrable_indicator
            hKx.measurableSet
        have hint_lhs : Integrable (fun x : ℝ ↦ ‖ψ (x, t) - ψ (x, t₀)‖ ^ 2) volume :=
          (((memLp_slice_fst hψ_cont hψ_supp t).sub
            (memLp_slice_fst hψ_cont hψ_supp t₀)).integrable_sq).congr
            (.of_forall fun _ ↦ by simp)
        calc ∫ x : ℝ, ‖ψ (x, t) - ψ (x, t₀)‖ ^ 2
            ≤ ∫ x : ℝ, Kx.indicator (fun _ ↦ (ε / R) ^ 2) x := by
              refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
              by_cases hkx : x ∈ Kx
              · rw [Set.indicator_of_mem hkx]
                have ht1 : |t - t₀| < 1 := by
                  simpa [Real.dist_eq] using (lt_min_iff.mp ht).2
                have ht_mem : t ∈ Kt :=
                  Or.inr ⟨by linarith [(abs_sub_lt_iff.mp ht1).2],
                    by linarith [(abs_sub_lt_iff.mp ht1).1]⟩
                have ht₀_mem : t₀ ∈ Kt := Or.inr ⟨by linarith, by linarith⟩
                have hdist_p : dist (x, t) (x, t₀) < δ := by
                  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
                  exact (lt_min_iff.mp ht).1
                have hval := hδ (x, t) ⟨hkx, ht_mem⟩ (x, t₀) ⟨hkx, ht₀_mem⟩ hdist_p
                rw [Real.dist_eq] at hval
                rw [Real.norm_eq_abs]
                nlinarith [abs_nonneg (ψ (x, t) - ψ (x, t₀)), div_nonneg hε.le hR.le]
              · have h1_zero : ψ (x, t) = 0 := by
                  by_contra hne
                  exact hkx (hsupp_x t (Function.mem_support.mpr hne))
                have h2_zero : ψ (x, t₀) = 0 := by
                  by_contra hne
                  exact hkx (hsupp_x t₀ (Function.mem_support.mpr hne))
                rw [h1_zero, h2_zero, sub_self, norm_zero, sq, mul_zero]
                exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
          _ = (ε / R) ^ 2 * volume.real Kx := by
              rw [integral_indicator hKx.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
      have hle_r : Real.sqrt (volume.real Kx) < R := by dsimp only [R]; linarith
      have hsq_lt : ‖testSliceLp hψ_cont hψ_supp t - testSliceLp hψ_cont hψ_supp t₀‖ ^ 2 <
          ε ^ 2 := by
        calc ‖testSliceLp hψ_cont hψ_supp t - testSliceLp hψ_cont hψ_supp t₀‖ ^ 2
            ≤ (ε / R) ^ 2 * volume.real Kx := hsq
          _ = (ε / R * Real.sqrt (volume.real Kx)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
          _ < ε ^ 2 := by
              have h1 : 0 ≤ ε / R * Real.sqrt (volume.real Kx) := by positivity
              have h2 : ε / R * Real.sqrt (volume.real Kx) < ε := by
                calc ε / R * Real.sqrt (volume.real Kx)
                    < ε / R * R := mul_lt_mul_of_pos_left hle_r (div_pos hε hR)
                  _ = ε := div_mul_cancel₀ ε hR.ne'
              nlinarith
      nlinarith [norm_nonneg (testSliceLp hψ_cont hψ_supp t - testSliceLp hψ_cont hψ_supp t₀)]
    exact hcont_t.aestronglyMeasurable
  exact MemLp.of_bound hmeas C (.of_forall hbound)

/-- Fubini pairing identity for `liftSliceLp` against any continuous compactly supported test
function $\psi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$:
$\int_{\mathbb{R}\times(0, T]} (\mathrm{lift}(F))(x, t)\,\psi(x, t)\,d(x, t) =
  \int_0^T \left(\int_{-\infty}^\infty (F(t))(x)\,\psi(x, t)\,dx\right) dt$. -/
theorem integral_liftSliceLp_mul {T : ℝ} (hT : 0 ≤ T) (F : ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (hF : MemLp F 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T)))
    {ψ : ℝ × ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ p : ℝ × ℝ, (liftSliceLp T F hF) p * ψ p ∂(μStrip T) =
      ∫ t in (0 : ℝ)..T, ∫ x : ℝ, (F t) x * ψ (x, t) := by
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  let Ψ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 μ_t :=
    (memLp_testSliceLp T hψ_cont hψ_supp).toLp (testSliceLp hψ_cont hψ_supp)
  have hψ_strip_mem : MemLp ψ 2 (μStrip T) := by
    rw [memLp_two_iff_integrable_sq_norm hψ_cont.aestronglyMeasurable]
    have hsupp2 : HasCompactSupport (fun p : ℝ × ℝ ↦ ‖ψ p‖ ^ 2) :=
      hψ_supp.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp)
    exact (hψ_cont.norm.pow 2).integrable_of_hasCompactSupport hsupp2
  let ψ_strip : Lp ℝ 2 (μStrip T) := hψ_strip_mem.toLp ψ
  have hcontL : Continuous (fun Φ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 μ_t ↦
      ∫ p : ℝ × ℝ, (bochnerStripLift T Φ) p * ψ p ∂(μStrip T)) := by
    have heq : (fun Φ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 μ_t ↦
        ∫ p : ℝ × ℝ, (bochnerStripLift T Φ) p * ψ p ∂(μStrip T)) =
        fun Φ ↦ ⟪ψ_strip, bochnerStripLift T Φ⟫_ℝ := by
      ext Φ
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hψ_strip_mem.coeFn_toLp] with p hp
      rw [hp, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [heq]
    have hb := (isometry_bochnerStripLift T).continuous
    fun_prop
  have hcontR : Continuous (fun Φ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 μ_t ↦
      ⟪Ψ, Φ⟫_ℝ) :=
    Continuous.inner continuous_const continuous_id
  have h_all : ∀ Φ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 μ_t,
      ∫ p : ℝ × ℝ, (bochnerStripLift T Φ) p * ψ p ∂(μStrip T) = ⟪Ψ, Φ⟫_ℝ := by
    intro Φ
    refine (Lp.simpleFunc.denseRange (E := Lp ℝ 2 (volume : Measure ℝ)) (p := 2)
      (μ := μ_t) ENNReal.ofNat_ne_top).induction_on Φ (isClosed_eq hcontL hcontR) fun sf ↦ ?_
    obtain ⟨s, hs⟩ := sf.2
    have hsf : (sf : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 μ_t) = simpleFuncToLp T s :=
      coe_eq_simpleFuncToLp_of_mk hs
    rw [bochnerStripLift_coe_simpleFunc, lpSimpleFuncLift_eq T s sf hsf, hsf]
    have hL : ∫ p : ℝ × ℝ, (simpleStripLift T s) p * ψ p ∂(μStrip T) =
        ∫ p : ℝ × ℝ, (s p.2) p.1 * ψ p ∂((volume : Measure ℝ).prod μ_t) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_simpleStripLift T s] with p hp
      rw [hp]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ (s p.2) p.1 * ψ p)
        ((volume : Measure ℝ).prod μ_t) := by
      have hmem_s : MemLp (fun p : ℝ × ℝ ↦ (s p.2) p.1) 2 (μStrip T) :=
        (Lp.memLp (simpleStripLift T s)).ae_eq (coeFn_simpleStripLift T s)
      exact hmem_s.integrable_mul hψ_strip_mem
    have hR : ⟪Ψ, simpleFuncToLp T s⟫_ℝ =
        ∫ t : ℝ, ∫ x : ℝ, (s t) x * ψ (x, t) ∂volume ∂μ_t := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_testSliceLp T hψ_cont hψ_supp).coeFn_toLp,
        (memLp_simpleFunc_restrict T s).coeFn_toLp] with t h1 h2
      rw [h1, h2, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_slice_fst hψ_cont hψ_supp t).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hL, integral_prod_symm _ hint_prod, hR]
  have h_applied := h_all (hF.toLp F)
  dsimp only [liftSliceLp]
  rw [h_applied, L2.inner_def, intervalIntegral.integral_of_le hT]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_testSliceLp T hψ_cont hψ_supp).coeFn_toLp, hF.coeFn_toLp] with t h1 h2
  rw [h1, h2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_slice_fst hψ_cont hψ_supp t).coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

end Papers.arxiv_2504_10628

end
