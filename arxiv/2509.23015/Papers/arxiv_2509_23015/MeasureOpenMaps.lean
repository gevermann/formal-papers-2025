module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Isabel Cortez, Till Hauser, "A note on
   the structural stability of almost one-to-one maps", arXiv:2509.23015 (v1),
   https://arxiv.org/abs/2509.23015v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23015.MeasureMaps

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Openness and Metrizable Semi-Openness of Probability Measure Pushforwards

This module formalizes under standard Lean axioms the Ditor–Eifler openness equivalence and
Glasner's metrizable semi-openness equivalence for probability measure pushforwards
$\mathcal{M}(\pi) : \mathcal{M}(X) \to \mathcal{M}(Y)$ (`measureMap`), cited in Theorem 1.1 of
María Isabel Cortez and Till Hauser, *"A note on the structural stability of almost one-to-one
maps"* (`arXiv:2509.23015v1`).

## Main declarations

* `Papers.arxiv_2509_23015.isOpenMap_measureMap_iff`: for a continuous surjection `π : X → Y`
  between compact Hausdorff Borel spaces, `measureMap π hπ_cont` is an open map if and only if `π`
  is an open map (Ditor–Eifler theorem).
* `Papers.arxiv_2509_23015.isSemiOpenMap_measureMap_iff_of_metrizable`: for a continuous
  surjection `π : X → Y` from a compact metrizable Borel space `X` onto a compact Hausdorff Borel
  space `Y`, `measureMap π hπ_cont` is semi-open if and only if `π` is semi-open (Glasner's
  theorem).

## Source correspondence

* `main.tex`, Section 1, Theorem 1.1 (`\mathcal{M}_o`,
  `\mathcal{M}_s^m`, lines 102–112): `isOpenMap_measureMap_iff` and
  `isSemiOpenMap_measureMap_iff_of_metrizable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_23015

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise

private lemma integrable_continuous_of_isFiniteMeasure {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (m : Measure X)
    [IsFiniteMeasure m] (f : C(X, ℝ)) : Integrable f m :=
  (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)

/-! ### Openness Equivalence for Probability Measure Pushforwards (Ditor–Eifler Theorem) -/

section OpenMap

private lemma isOpenMap_of_measureMap {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hopen : IsOpenMap (measureMap π hπ_cont)) :
    IsOpenMap π := by
  intro U hUo
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x₀, hx₀U, rfl⟩
  obtain ⟨f, hf_zero, hf_one, _⟩ :=
    exists_continuous_zero_one_of_isClosed hUo.isClosed_compl isClosed_singleton
      (Set.disjoint_singleton_right.mpr fun h ↦ h hx₀U)
  let 𝒰 : Set (RegularProbabilityMeasure X) := {μ | 0 < toWeakDual μ f}
  have h𝒰_open : IsOpen 𝒰 :=
    isOpen_lt continuous_const ((WeakDual.eval_continuous f).comp continuous_toWeakDual)
  have hx₀_mem : diracProbMeasure x₀ ∈ 𝒰 := by
    change 0 < toWeakDual (diracProbMeasure x₀) f
    rw [toWeakDual_diracProbMeasure, hf_one rfl]
    exact zero_lt_one
  let V : Set Y := diracProbMeasure ⁻¹' (measureMap π hπ_cont '' 𝒰)
  have hV_open : IsOpen V :=
    (hopen 𝒰 h𝒰_open).preimage continuous_diracProbMeasure
  have hy₀_V : π x₀ ∈ V := ⟨diracProbMeasure x₀, hx₀_mem, measureMap_diracProbMeasure π hπ_cont x₀⟩
  refine Filter.mem_of_superset (hV_open.mem_nhds hy₀_V) fun y hyV ↦ ?_
  obtain ⟨μ, hμ𝒰, hμ_eq⟩ := hyV
  have hμU_ne : μ.toMeasure U ≠ 0 := by
    intro hμU0
    have hae : (f : X → ℝ) =ᵐ[μ.toMeasure] fun _ ↦ (0 : ℝ) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hμU0
      by_contra hxU
      exact hx (hf_zero hxU)
    have hint0 : toWeakDual μ f = 0 := by
      rw [toWeakDual_apply, integral_congr_ae hae, integral_zero]
    exact (ne_of_gt hμ𝒰) hint0
  obtain ⟨x, hxU, hx_supp⟩ := nonempty_inter_support_of_measure_ne_zero μ hμU_ne
  have hπx_mem : π x ∈ ({y} : Set Y) := by
    rw [← support_diracProbMeasure y, ← hμ_eq, support_measureMap π hπ_cont μ]
    exact Set.mem_image_of_mem π hx_supp
  exact Set.mem_singleton_iff.mp hπx_mem ▸ Set.mem_image_of_mem π hxU

private lemma bddAbove_image_fiber {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] {π : X → Y}
    (f : C(X, ℝ)) (y : Y) : BddAbove (f '' (π ⁻¹' {y})) := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact (le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)

private lemma exists_fiber_eq_sSup {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (f : C(X, ℝ)) (y : Y) :
    ∃ x : X, π x = y ∧ f x = sSup (f '' (π ⁻¹' {y})) := by
  have hcomp : IsCompact (f '' (π ⁻¹' {y})) :=
    ((isClosed_singleton.preimage hπ_cont).isCompact).image f.continuous
  obtain ⟨x₀, hx₀⟩ := hπ_surj y
  have hne : (f '' (π ⁻¹' {y})).Nonempty := ⟨f x₀, x₀, hx₀, rfl⟩
  obtain ⟨x, hx_fib, hfx⟩ := hcomp.sSup_mem hne
  exact ⟨x, hx_fib, hfx⟩

private lemma upperSemicontinuous_fiberSupVal {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π) (f : C(X, ℝ)) :
    UpperSemicontinuous (fun y : Y ↦ sSup (f '' (π ⁻¹' {y}))) := by
  intro y b hb
  let K : Set X := {x : X | b ≤ f x}
  have hπK_closed : IsClosed (π '' K) :=
    ((isClosed_le continuous_const f.continuous).isCompact.image hπ_cont).isClosed
  have hy_not : y ∉ π '' K := by
    rintro ⟨x, hxK : b ≤ f x, rfl⟩
    have hb' : sSup (f '' (π ⁻¹' {π x})) < b := hb
    have hle : f x ≤ sSup (f '' (π ⁻¹' {π x})) :=
      le_csSup (bddAbove_image_fiber f (π x)) (Set.mem_image_of_mem f rfl)
    linarith
  refine Filter.mem_of_superset (hπK_closed.isOpen_compl.mem_nhds hy_not) fun z hz ↦ ?_
  change sSup (f '' (π ⁻¹' {z})) < b
  obtain ⟨x, hxz, hfx⟩ := exists_fiber_eq_sSup hπ_cont hπ_surj f z
  rw [← hfx]; by_contra hge; push Not at hge
  exact hz ⟨x, hge, hxz⟩

private noncomputable def fiberSupVal {X Y : Type*} [TopologicalSpace X]
    (π : X → Y) (f : C(X, ℝ)) (y : Y) : ℝ :=
  sSup (f '' (π ⁻¹' {y}))

private lemma le_fiberSupVal {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    (π : X → Y) (f : C(X, ℝ)) (x : X) :
    f x ≤ fiberSupVal π f (π x) :=
  le_csSup (bddAbove_image_fiber f (π x)) (Set.mem_image_of_mem f rfl)

private lemma norm_fiberSupVal_le {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (f : C(X, ℝ)) (y : Y) : |fiberSupVal π f y| ≤ ‖f‖ := by
  obtain ⟨x, _, hfx⟩ := exists_fiber_eq_sSup hπ_cont hπ_surj f y
  rw [fiberSupVal, ← hfx, ← Real.norm_eq_abs]
  exact f.norm_coe_le_norm x

private lemma integrable_fiberSupVal {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (m : Measure Y) [IsFiniteMeasure m] (f : C(X, ℝ)) :
    Integrable (fiberSupVal π f) m := by
  have hmeas : Measurable (fiberSupVal π f) :=
    (upperSemicontinuous_fiberSupVal hπ_cont hπ_surj f).measurable
  refine (integrable_const ‖f‖).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  simpa [Real.norm_eq_abs] using norm_fiberSupVal_le hπ_cont hπ_surj f y

private lemma fiberSupVal_comp_eq {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (g : C(Y, ℝ)) (y : Y) :
    fiberSupVal π (g.comp ⟨π, hπ_cont⟩) y = g y := by
  obtain ⟨x, hxy, hfx⟩ := exists_fiber_eq_sSup hπ_cont hπ_surj (g.comp ⟨π, hπ_cont⟩) y
  rw [fiberSupVal, ← hfx]
  simpa using congrArg g hxy

private lemma fiberSupVal_smul_of_pos {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    {c : ℝ} (hc : 0 < c) (f : C(X, ℝ)) (y : Y) :
    fiberSupVal π (c • f) y = c * fiberSupVal π f y := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hxy, hfx⟩ := exists_fiber_eq_sSup hπ_cont hπ_surj (c • f) y
    rw [fiberSupVal, ← hfx, ← hxy]
    exact mul_le_mul_of_nonneg_left (le_fiberSupVal π f x) hc.le
  · obtain ⟨x, hxy, hfx⟩ := exists_fiber_eq_sSup hπ_cont hπ_surj f y
    rw [fiberSupVal, ← hfx, ← hxy]
    exact le_fiberSupVal π (c • f) x

private lemma fiberSupVal_add_le {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (f₁ f₂ : C(X, ℝ)) (y : Y) :
    fiberSupVal π (f₁ + f₂) y ≤ fiberSupVal π f₁ y + fiberSupVal π f₂ y := by
  obtain ⟨x, hxy, hfx⟩ := exists_fiber_eq_sSup hπ_cont hπ_surj (f₁ + f₂) y
  rw [fiberSupVal, ← hfx, ← hxy]
  exact add_le_add (le_fiberSupVal π f₁ x) (le_fiberSupVal π f₂ x)

private lemma abs_fiberSupVal_sub_le_norm {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (f₁ f₂ : C(X, ℝ)) (y : Y) :
    |fiberSupVal π f₁ y - fiberSupVal π f₂ y| ≤ ‖f₁ - f₂‖ := by
  rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
  · have h := fiberSupVal_add_le hπ_cont hπ_surj (f₁ - f₂) f₂ y
    rw [sub_add_cancel] at h
    linarith [(le_abs_self _).trans (norm_fiberSupVal_le hπ_cont hπ_surj (f₁ - f₂) y)]
  · have h := fiberSupVal_add_le hπ_cont hπ_surj (f₂ - f₁) f₁ y
    rw [sub_add_cancel] at h
    have hbd := (le_abs_self _).trans (norm_fiberSupVal_le hπ_cont hπ_surj (f₂ - f₁) y)
    rw [norm_sub_rev] at hbd; linarith

private noncomputable def fiberSupFunctional {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (π : X → Y) (ν : RegularProbabilityMeasure Y) (f : C(X, ℝ)) : ℝ :=
  ∫ y, fiberSupVal π f y ∂ν.toMeasure

private lemma toWeakDual_le_fiberSupFunctional {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    {μ : RegularProbabilityMeasure X} {ν : RegularProbabilityMeasure Y}
    (hμ : measureMap π hπ_cont μ = ν) (f : C(X, ℝ)) :
    toWeakDual μ f ≤ fiberSupFunctional π ν f := by
  subst hμ
  have hmeas_sup : Measurable (fiberSupVal π f) :=
    (upperSemicontinuous_fiberSupVal hπ_cont hπ_surj f).measurable
  rw [fiberSupFunctional, toWeakDual_apply,
    show (measureMap π hπ_cont μ).toMeasure = μ.toMeasure.map π from rfl,
    integral_map hπ_cont.aemeasurable hmeas_sup.aestronglyMeasurable]
  exact integral_mono (integrable_continuous_of_isFiniteMeasure μ.toMeasure f)
    ((integrable_const ‖f‖).mono' (hmeas_sup.comp hπ_cont.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using norm_fiberSupVal_le hπ_cont hπ_surj f (π x)))
    (fun x ↦ le_fiberSupVal π f x)

private lemma abs_fiberSupFunctional_sub_le {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (ν : RegularProbabilityMeasure Y) (f₁ f₂ : C(X, ℝ)) :
    |fiberSupFunctional π ν f₁ - fiberSupFunctional π ν f₂| ≤ ‖f₁ - f₂‖ := by
  have heq : fiberSupFunctional π ν f₁ - fiberSupFunctional π ν f₂ =
      ∫ y, (fiberSupVal π f₁ y - fiberSupVal π f₂ y) ∂ν.toMeasure :=
    (integral_sub (integrable_fiberSupVal hπ_cont hπ_surj ν.toMeasure f₁)
      (integrable_fiberSupVal hπ_cont hπ_surj ν.toMeasure f₂)).symm
  rw [heq, ← Real.norm_eq_abs]
  calc
    ‖∫ y, (fiberSupVal π f₁ y - fiberSupVal π f₂ y) ∂ν.toMeasure‖
      ≤ ∫ y, ‖fiberSupVal π f₁ y - fiberSupVal π f₂ y‖ ∂ν.toMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _, ‖f₁ - f₂‖ ∂ν.toMeasure :=
        integral_mono
          (((integrable_fiberSupVal hπ_cont hπ_surj ν.toMeasure f₁).sub
            (integrable_fiberSupVal hπ_cont hπ_surj ν.toMeasure f₂)).norm)
          (integrable_const ‖f₁ - f₂‖) fun y ↦ by
            rw [Real.norm_eq_abs]; exact abs_fiberSupVal_sub_le_norm hπ_cont hπ_surj f₁ f₂ y
    _ = ‖f₁ - f₂‖ := by simp

private lemma exists_lift_attaining_fiberSupFunctional {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (ν : RegularProbabilityMeasure Y) (f₀ : C(X, ℝ)) :
    ∃ μ : RegularProbabilityMeasure X,
      measureMap π hπ_cont μ = ν ∧ toWeakDual μ f₀ = fiberSupFunctional π ν f₀ := by
  let N : C(X, ℝ) → ℝ := fiberSupFunctional π ν
  have hN_hom : ∀ c : ℝ, 0 < c → ∀ f : C(X, ℝ), N (c • f) = c * N f := by
    intro c hc f
    have hfun : fiberSupVal π (c • f) = fun y ↦ c * fiberSupVal π f y :=
      funext (fiberSupVal_smul_of_pos hπ_cont hπ_surj hc f)
    dsimp only [N, fiberSupFunctional]; rw [hfun, integral_const_mul]
  have hN_add : ∀ f₁ f₂ : C(X, ℝ), N (f₁ + f₂) ≤ N f₁ + N f₂ := by
    intro f₁ f₂; dsimp only [N, fiberSupFunctional]
    rw [← integral_add (integrable_fiberSupVal hπ_cont hπ_surj ν.toMeasure f₁)
      (integrable_fiberSupVal hπ_cont hπ_surj ν.toMeasure f₂)]
    exact integral_mono (integrable_fiberSupVal hπ_cont hπ_surj ν.toMeasure (f₁ + f₂))
      ((integrable_fiberSupVal hπ_cont hπ_surj ν.toMeasure f₁).add
        (integrable_fiberSupVal hπ_cont hπ_surj ν.toMeasure f₂))
      (fiberSupVal_add_le hπ_cont hπ_surj f₁ f₂)
  have hN_zero : N 0 = 0 := by
    have h2 := hN_hom 2 two_pos 0; rw [smul_zero] at h2; linarith
  have hN_neg_le : ∀ f : C(X, ℝ), -N (-f) ≤ N f := fun f ↦ by
    have h0 := hN_add f (-f); rw [add_neg_cancel, hN_zero] at h0; linarith
  have hspan : ∀ c : ℝ, c • f₀ = 0 → c • N f₀ = 0 := fun c hc ↦ by
    by_cases hc0 : c = 0
    · simp [hc0]
    · simp [(smul_eq_zero.mp hc).resolve_left hc0, hN_zero]
  let p₀ : C(X, ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' f₀ (N f₀) hspan
  have hp₀_le : ∀ x : p₀.domain, p₀ x ≤ N x := by
    rintro ⟨_, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LinearPMap.mkSpanSingleton'_apply]; change c * N f₀ ≤ N (c • f₀)
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · have hpos : 0 < -c := neg_pos.mpr hc_neg
      have h1 : N (c • f₀) = (-c) * N (-f₀) := by
        rw [show c • f₀ = (-c) • (-f₀) by simp, hN_hom (-c) hpos (-f₀)]
      linarith [mul_le_mul_of_nonneg_left (hN_neg_le f₀) hpos.le]
    · simp [hN_zero]
    · rw [hN_hom c hc_pos f₀]
  obtain ⟨Λ, hΛ_ext, hΛ_le⟩ := exists_extension_of_le_sublinear p₀ N hN_hom hN_add hp₀_le
  have hΛ_comp : ∀ g : C(Y, ℝ), Λ (g.comp ⟨π, hπ_cont⟩) = toWeakDual ν g := by
    intro g
    have h_upper : Λ (g.comp ⟨π, hπ_cont⟩) ≤ toWeakDual ν g := by
      have hfg : fiberSupVal π (g.comp ⟨π, hπ_cont⟩) = g :=
        funext (fiberSupVal_comp_eq hπ_cont hπ_surj g)
      exact (hΛ_le _).trans (by dsimp only [N, fiberSupFunctional]; rw [hfg, toWeakDual_apply])
    have h_lower : -Λ (g.comp ⟨π, hπ_cont⟩) ≤ -toWeakDual ν g := by
      have hneg_comp : (-g).comp ⟨π, hπ_cont⟩ = -(g.comp ⟨π, hπ_cont⟩) := rfl
      have hfg : fiberSupVal π ((-g).comp ⟨π, hπ_cont⟩) = ⇑(-g) :=
        funext (fiberSupVal_comp_eq hπ_cont hπ_surj (-g))
      calc
        -Λ (g.comp ⟨π, hπ_cont⟩)
          = Λ ((-g).comp ⟨π, hπ_cont⟩) := by rw [hneg_comp, map_neg]
        _ ≤ N ((-g).comp ⟨π, hπ_cont⟩) := hΛ_le _
        _ = -toWeakDual ν g := by
            dsimp only [N, fiberSupFunctional]
            rw [hfg, ← map_neg (toWeakDual ν) g, toWeakDual_apply]
    linarith
  have hΛ1 : Λ 1 = 1 := by
    have h1_comp : (1 : C(Y, ℝ)).comp ⟨π, hπ_cont⟩ = (1 : C(X, ℝ)) := rfl
    rw [← h1_comp, hΛ_comp 1]; simp
  have hΛ_nonneg : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ Λ f := by
    intro f hf
    have hfs_nonpos : ∀ y : Y, fiberSupVal π (-f) y ≤ 0 := fun y ↦ by
      obtain ⟨x, _, hfx⟩ := exists_fiber_eq_sSup hπ_cont hπ_surj (-f) y
      rw [fiberSupVal, ← hfx]; change -f x ≤ 0; linarith [show (0 : ℝ) ≤ f x from hf x]
    have hN_nonpos : N (-f) ≤ 0 := by
      dsimp only [N, fiberSupFunctional]
      exact (integral_mono (integrable_fiberSupVal hπ_cont hπ_surj ν.toMeasure (-f))
        (integrable_const 0) hfs_nonpos).trans_eq (integral_zero _ _)
    have hle := hΛ_le (-f); rw [map_neg] at hle; linarith
  obtain ⟨m, hm_prob, hm_reg, hm_int⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div Λ (by linarith) hΛ_nonneg
  let μ : RegularProbabilityMeasure X := ⟨⟨m, hm_prob⟩, hm_reg⟩
  have hμ_eval : ∀ f : C(X, ℝ), toWeakDual μ f = Λ f := fun f ↦ by
    change ∫ x, f x ∂m = Λ f; rw [hm_int f, hΛ1, div_one]
  refine ⟨μ, ?_, ?_⟩
  · apply toWeakDual_injective
    refine DFunLike.ext _ _ fun g ↦ ?_
    rw [toWeakDual_measureMap, hμ_eval, hΛ_comp]
  · rw [hμ_eval]
    have hmem : f₀ ∈ p₀.domain := Submodule.mem_span_singleton_self f₀
    exact (hΛ_ext ⟨f₀, hmem⟩).trans (LinearPMap.mkSpanSingleton'_apply_self f₀ (N f₀) hspan hmem)

private lemma continuous_fiberSup {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπ_open : IsOpenMap π) (f : C(X, ℝ)) :
    Continuous (fiberSupVal π f) := by
  rw [continuous_iff_lower_upperSemicontinuous]
  refine ⟨fun y b hb ↦ ?_, upperSemicontinuous_fiberSupVal hπ_cont hπ_surj f⟩
  have hne : (f '' (π ⁻¹' {y})).Nonempty := by obtain ⟨x, hx⟩ := hπ_surj y; exact ⟨f x, x, hx, rfl⟩
  obtain ⟨_, ⟨x₀, rfl : π x₀ = y, rfl⟩, hbx₀⟩ := exists_lt_of_lt_csSup hne hb
  let U : Set X := {x : X | b < f x}
  refine Filter.mem_of_superset
    ((hπ_open U (isOpen_lt continuous_const f.continuous)).mem_nhds ⟨x₀, hbx₀, rfl⟩) ?_
  rintro _ ⟨x, hxU : b < f x, rfl⟩
  exact lt_of_lt_of_le hxU (le_fiberSupVal π f x)

private noncomputable def fiberSup {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (π : X → Y) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπ_open : IsOpenMap π) (f : C(X, ℝ)) : C(Y, ℝ) :=
  ⟨fiberSupVal π f, continuous_fiberSup hπ_cont hπ_surj hπ_open f⟩

private lemma norm_sum_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : Fin n → ℝ) (f : Fin n → E) {M : ℝ} (hf : ∀ i, ‖f i‖ ≤ M) :
    ‖∑ i : Fin n, a i • f i‖ ≤ (∑ i : Fin n, |a i|) * M := by
  calc
    ‖∑ i : Fin n, a i • f i‖ ≤ ∑ i : Fin n, ‖a i • f i‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |a i| * ‖f i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, |a i| * M :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
    _ = (∑ i : Fin n, |a i|) * M := (Finset.sum_mul _ _ _).symm

private lemma convex_fiberEvalImage {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) {n : ℕ} (f : Fin n → C(X, ℝ))
    (ν : RegularProbabilityMeasure Y) :
    Convex ℝ ((fun (μ : RegularProbabilityMeasure X) (i : Fin n) ↦ toWeakDual μ (f i)) ''
      (measureMap π hπ_cont ⁻¹' {ν})) := by
  rintro _ ⟨μ₁, hμ₁ : measureMap π hπ_cont μ₁ = ν, rfl⟩
    _ ⟨μ₂, hμ₂ : measureMap π hπ_cont μ₂ = ν, rfl⟩ a b ha hb hab
  let w : Bool → ℝ≥0 := fun j ↦ if j then ⟨a, ha⟩ else ⟨b, hb⟩
  have hw1 : ∑ j : Bool, w j = 1 := by rw [Fintype.sum_bool]; apply Subtype.ext; exact hab
  let μs : Bool → RegularProbabilityMeasure X := fun j ↦ if j then μ₁ else μ₂
  let μ : RegularProbabilityMeasure X := finsetConvexComb Finset.univ w hw1 μs
  have hμ_fiber : measureMap π hπ_cont μ = ν := by
    rw [measureMap_finsetConvexComb]; apply toWeakDual_injective
    refine DFunLike.ext _ _ fun g ↦ ?_
    rw [toWeakDual_apply, toWeakDual_apply, integral_finsetConvexComb, Fintype.sum_bool]
    change a * ∫ y, g y ∂(measureMap π hπ_cont μ₁).toMeasure +
        b * ∫ y, g y ∂(measureMap π hπ_cont μ₂).toMeasure = ∫ y, g y ∂ν.toMeasure
    rw [hμ₁, hμ₂, ← add_mul, hab, one_mul]
  refine ⟨μ, hμ_fiber, ?_⟩; ext i
  change toWeakDual μ (f i) = a * toWeakDual μ₁ (f i) + b * toWeakDual μ₂ (f i)
  rw [toWeakDual_apply, toWeakDual_apply, toWeakDual_apply,
    integral_finsetConvexComb, Fintype.sum_bool]; rfl

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α]
    {s : Finset β} {g : β → α → ℝ} (hg : ∀ b ∈ s, Continuous (g b)) :
    Continuous (fun a : α ↦ ∑ b ∈ s, g b a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert b t hbt ih =>
    have hb : Continuous (g b) := hg b (Finset.mem_insert_self b t)
    have ht : Continuous (fun a : α ↦ ∑ c ∈ t, g c a) :=
      ih fun c hc ↦ hg c (Finset.mem_insert_of_mem hc)
    convert hb.add ht using 1; ext a; exact Finset.sum_insert hbt

private lemma exists_l1_fin_net {n : ℕ} {r : ℝ} (hr : 0 < r) :
    ∃ G : Finset (Fin n → ℝ),
      (∀ d ∈ G, ∑ i : Fin n, |d i| = 1) ∧
      ∀ c : Fin n → ℝ, ∑ i : Fin n, |c i| = 1 →
        ∃ d ∈ G, ∑ i : Fin n, |c i - d i| < r := by
  classical
  let S : Set (Fin n → ℝ) := {c : Fin n → ℝ | ∑ i : Fin n, |c i| = 1}
  have hsum_cont : Continuous (fun c : Fin n → ℝ ↦ ∑ i : Fin n, |c i|) :=
    continuous_sum_finset fun i _ ↦ (continuous_apply i).abs
  have hS_sub : S ⊆ Set.Icc (-1 : Fin n → ℝ) 1 := by
    intro c hc; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · exact neg_le_of_abs_le ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j))
        (Finset.mem_univ i)).trans_eq hc)
    · exact le_of_abs_le ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j))
        (Finset.mem_univ i)).trans_eq hc)
  have hS_comp : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (isClosed_eq hsum_cont continuous_const) hS_sub
  let ballL1 : (Fin n → ℝ) → Set (Fin n → ℝ) :=
    fun d ↦ {c : Fin n → ℝ | ∑ i : Fin n, |c i - d i| < r}
  have hball_open : ∀ d : Fin n → ℝ, IsOpen (ballL1 d) := fun d ↦
    isOpen_lt (continuous_sum_finset fun i _ ↦ ((continuous_apply i).sub continuous_const).abs)
      continuous_const
  obtain ⟨t, ht_cov⟩ := hS_comp.elim_finite_subcover (fun d : S ↦ ballL1 d.1)
    (fun d ↦ hball_open d.1)
    (fun c hc ↦ Set.mem_iUnion.mpr ⟨⟨c, hc⟩, by simp [ballL1, hr]⟩)
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro d hd; obtain ⟨d', _, rfl⟩ := Finset.mem_image.mp hd; exact d'.2
  · intro c hc
    have hmem := ht_cov hc; simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨d', hd't, hcd'⟩ := hmem
    exact ⟨d'.1, Finset.mem_image_of_mem Subtype.val hd't, hcd'⟩

private lemma exists_lift_in_closedCube_of_close {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    {n : ℕ} (f : Fin n → C(X, ℝ)) (μ₀ : RegularProbabilityMeasure X)
    {δ : ℝ} (hδ : 0 < δ) {ν : RegularProbabilityMeasure Y}
    (hclose : ∀ c : Fin n → ℝ, ∑ i : Fin n, |c i| = 1 →
      fiberSupFunctional π (measureMap π hπ_cont μ₀) (∑ i : Fin n, c i • f i) -
        fiberSupFunctional π ν (∑ i : Fin n, c i • f i) < δ / 2) :
    ∃ μ : RegularProbabilityMeasure X,
      measureMap π hπ_cont μ = ν ∧
        ∀ i : Fin n, |toWeakDual μ (f i) - toWeakDual μ₀ (f i)| ≤ δ / 2 := by
  let E : RegularProbabilityMeasure X → (Fin n → ℝ) := fun μ i ↦ toWeakDual μ (f i)
  have hE_cont : Continuous E :=
    continuous_pi fun i ↦ (WeakDual.eval_continuous (f i)).comp continuous_toWeakDual
  let a₀ : Fin n → ℝ := E μ₀
  let B : Set (Fin n → ℝ) := {a : Fin n → ℝ | ∀ i : Fin n, |a i - a₀ i| ≤ δ / 2}
  let Φ : Set (Fin n → ℝ) := E '' (measureMap π hπ_cont ⁻¹' {ν})
  by_contra hno
  have hdisj : Disjoint Φ B := by
    rw [Set.disjoint_left]; rintro _ ⟨μ, hμν, rfl⟩ hμB; exact hno ⟨μ, hμν, hμB⟩
  have hΦ_comp : IsCompact Φ :=
    ((isClosed_singleton.preimage (continuous_measureMap hπ_cont)).isCompact).image hE_cont
  have hΦ_conv : Convex ℝ Φ := convex_fiberEvalImage hπ_cont f ν
  have hB_closed : IsClosed B := by
    have hB_eq : B = ⋂ i : Fin n, {a : Fin n → ℝ | |a i - a₀ i| ≤ δ / 2} := by ext a; simp [B]
    rw [hB_eq]; exact isClosed_iInter fun i ↦
      isClosed_le (((continuous_apply i).sub continuous_const).abs) continuous_const
  have hB_conv : Convex ℝ B := by
    rintro a₁ ha₁ a₂ ha₂ u v hu hv huv i
    have hsplit : (u • a₁ + v • a₂) i - a₀ i = u * (a₁ i - a₀ i) + v * (a₂ i - a₀ i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        u * a₁ i + v * a₂ i - a₀ i = u * a₁ i + v * a₂ i - (u + v) * a₀ i := by rw [huv, one_mul]
        _ = u * (a₁ i - a₀ i) + v * (a₂ i - a₀ i) := by ring
    change |(u • a₁ + v • a₂) i - a₀ i| ≤ δ / 2; rw [hsplit]
    calc
      |u * (a₁ i - a₀ i) + v * (a₂ i - a₀ i)|
        ≤ |u * (a₁ i - a₀ i)| + |v * (a₂ i - a₀ i)| := abs_add_le _ _
      _ = u * |a₁ i - a₀ i| + v * |a₂ i - a₀ i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ ≤ u * (δ / 2) + v * (δ / 2) := add_le_add (mul_le_mul_of_nonneg_left (ha₁ i) hu)
          (mul_le_mul_of_nonneg_left (ha₂ i) hv)
      _ = (u + v) * (δ / 2) := (add_mul u v (δ / 2)).symm
      _ = δ / 2 := by rw [huv, one_mul]
  obtain ⟨L, u, v, hLu, huv, hvL⟩ :=
    geometric_hahn_banach_compact_closed hΦ_conv hΦ_comp hB_conv hB_closed hdisj
  let w : Fin n → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eq : ∀ x : Fin n → ℝ, L x = ∑ i : Fin n, w i * x i := by
    intro x; conv_lhs => rw [pi_eq_sum_univ x]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    congr 2; ext j; by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  let S_w : ℝ := ∑ i : Fin n, |w i|
  have hSw_pos : 0 < S_w := by
    have ha₀_B : a₀ ∈ B := fun i ↦ by simp [le_of_lt (half_pos hδ)]
    obtain ⟨μ_lift, hμ_lift⟩ := surjective_measureMap hπ_cont hπ_surj ν
    have hlt : L (E μ_lift) < L a₀ :=
      (hLu _ ⟨μ_lift, hμ_lift, rfl⟩).trans (huv.trans (hvL _ ha₀_B))
    by_contra hle; push Not at hle
    have hw_zero : ∀ i : Fin n, w i = 0 := fun i ↦ by
      have hi : |w i| ≤ S_w :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (w j)) (Finset.mem_univ i)
      exact abs_eq_zero.mp (le_antisymm (hi.trans hle) (abs_nonneg _))
    have h1 : L (E μ_lift) = 0 := by simp [hL_eq, hw_zero]
    have h2 : L a₀ = 0 := by simp [hL_eq, hw_zero]
    linarith
  let c : Fin n → ℝ := fun i ↦ w i / S_w
  have hc_norm : ∑ i : Fin n, |c i| = 1 := by
    have hcongr : ∑ i : Fin n, |c i| = (∑ i : Fin n, |w i|) / S_w := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]; rw [abs_div, abs_of_pos hSw_pos]
    rw [hcongr, div_self hSw_pos.ne']
  let fc : C(X, ℝ) := ∑ i : Fin n, c i • f i
  have heval_fc : ∀ μ : RegularProbabilityMeasure X, toWeakDual μ fc = (L (E μ)) / S_w := by
    intro μ
    have hfc_lin : toWeakDual μ fc = ∑ i : Fin n, c i * toWeakDual μ (f i) := by
      simp [fc, map_sum]
    rw [hfc_lin, hL_eq (E μ)]; simp only [c, E, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨μ_att, hμ_att_ν, hμ_att_eq⟩ :=
    exists_lift_attaining_fiberSupFunctional hπ_cont hπ_surj ν fc
  have hpν_lt : fiberSupFunctional π ν fc < u / S_w := by
    rw [← hμ_att_eq, heval_fc μ_att]
    exact div_lt_div_of_pos_right (hLu (E μ_att) ⟨μ_att, hμ_att_ν, rfl⟩) hSw_pos
  let b : Fin n → ℝ := fun i ↦ a₀ i - (if 0 ≤ c i then δ / 2 else -(δ / 2))
  have hb_B : b ∈ B := fun i ↦ by dsimp only [b]; split_ifs <;> simp [abs_of_pos (half_pos hδ)]
  have hLb_eq : (L b) / S_w = (∑ i : Fin n, c i * a₀ i) - δ / 2 := by
    rw [hL_eq b]
    have h1 : (∑ i : Fin n, w i * b i) / S_w = ∑ i : Fin n, c i * b i := by
      simp only [c, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ i : Fin n, c i * b i =
        (∑ i : Fin n, c i * a₀ i) - ∑ i : Fin n, |c i| * (δ / 2) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [b]; split_ifs with hci
      · rw [abs_of_nonneg hci]; ring
      · push Not at hci; rw [abs_of_neg hci]; ring
    rw [h1, h2, ← Finset.sum_mul, hc_norm, one_mul]
  have hv_lt_b : v / S_w < (∑ i : Fin n, c i * a₀ i) - δ / 2 :=
    hLb_eq ▸ div_lt_div_of_pos_right (hvL b hb_B) hSw_pos
  have ha₀_le_pν₀ : ∑ i : Fin n, c i * a₀ i ≤
      fiberSupFunctional π (measureMap π hπ_cont μ₀) fc := by
    have h1 : ∑ i : Fin n, c i * a₀ i = toWeakDual μ₀ fc := by simp [fc, a₀, E, map_sum]
    exact h1 ▸ toWeakDual_le_fiberSupFunctional hπ_cont hπ_surj rfl fc
  have huv_div : u / S_w < v / S_w := div_lt_div_of_pos_right huv hSw_pos
  linarith [hclose c hc_norm]

private lemma isOpenMap_measureMap_of_isOpenMap {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπ_open : IsOpenMap π) :
    IsOpenMap (measureMap π hπ_cont) := by
  intro 𝒰 h𝒰_open; rw [isOpen_iff_mem_nhds]
  rintro _ ⟨μ₀, hμ₀𝒰, rfl⟩
  let ν₀ : RegularProbabilityMeasure Y := measureMap π hπ_cont μ₀
  obtain ⟨n, f, δ, hδ, hball_sub⟩ :=
    exists_fin_weakStar_subset_of_mem_nhds (h𝒰_open.mem_nhds hμ₀𝒰)
  by_cases hn : n = 0
  · subst hn
    rw [Set.eq_univ_of_univ_subset fun μ _ ↦ hball_sub (fun i ↦ Fin.elim0 i),
      Set.image_univ, (surjective_measureMap hπ_cont hπ_surj).range_eq]
    exact Filter.univ_mem
  · let M : ℝ := (∑ i : Fin n, ‖f i‖) + 1
    have hM_pos : 0 < M := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (f i)]
    have hfi_le : ∀ i : Fin n, ‖f i‖ ≤ M := fun i ↦ by
      linarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j)) (Finset.mem_univ i)]
    obtain ⟨G, _, hG_net⟩ := exists_l1_fin_net (n := n) (by positivity : 0 < δ / (8 * M))
    let g_G : (Fin n → ℝ) → C(Y, ℝ) :=
      fun d ↦ fiberSup π hπ_cont hπ_surj hπ_open (∑ i : Fin n, d i • f i)
    let 𝒱 : Set (RegularProbabilityMeasure Y) :=
      ⋂ d ∈ G, {ν | |toWeakDual ν (g_G d) - toWeakDual ν₀ (g_G d)| < δ / 4}
    have h𝒱_open : IsOpen 𝒱 :=
      G.finite_toSet.isOpen_biInter fun d _ ↦ isOpen_lt
        ((((WeakDual.eval_continuous (g_G d)).comp continuous_toWeakDual).sub
          continuous_const).abs) continuous_const
    have hν₀_𝒱 : ν₀ ∈ 𝒱 := by
      simp only [𝒱, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, abs_zero]; intro _ _; linarith
    refine Filter.mem_of_superset (h𝒱_open.mem_nhds hν₀_𝒱) fun ν hν ↦ ?_
    have hclose : ∀ c : Fin n → ℝ, ∑ i : Fin n, |c i| = 1 →
        fiberSupFunctional π ν₀ (∑ i : Fin n, c i • f i) -
          fiberSupFunctional π ν (∑ i : Fin n, c i • f i) < δ / 2 := by
      intro c hc
      obtain ⟨d, hdG, hcd⟩ := hG_net c hc
      have hnorm_diff : ‖(∑ i : Fin n, c i • f i) - (∑ i : Fin n, d i • f i)‖ ≤ δ / 8 := by
        have hsub_sum : (∑ i : Fin n, c i • f i) - (∑ i : Fin n, d i • f i) =
            ∑ i : Fin n, (c i - d i) • f i := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (sub_smul (c i) (d i) (f i)).symm
        rw [hsub_sum]
        exact (norm_sum_smul_le (fun i ↦ c i - d i) f hfi_le).trans
          ((mul_le_mul_of_nonneg_right hcd.le hM_pos.le).trans_eq (by field_simp [hM_pos.ne']))
      have h1 := (abs_le.mp (abs_fiberSupFunctional_sub_le hπ_cont hπ_surj ν₀
        (∑ i : Fin n, c i • f i) (∑ i : Fin n, d i • f i))).2
      have h2 := (abs_le.mp (abs_fiberSupFunctional_sub_le hπ_cont hπ_surj ν
        (∑ i : Fin n, d i • f i) (∑ i : Fin n, c i • f i))).2
      rw [norm_sub_rev] at h2
      have h3 : fiberSupFunctional π ν₀ (∑ i : Fin n, d i • f i) -
          fiberSupFunctional π ν (∑ i : Fin n, d i • f i) < δ / 4 := by
        have hd_mem : |toWeakDual ν (g_G d) - toWeakDual ν₀ (g_G d)| < δ / 4 :=
          Set.mem_iInter₂.mp hν d hdG
        exact (abs_lt.mp hd_mem).1 |> fun hlt ↦ by
          change - (δ / 4) < fiberSupFunctional π ν (∑ i : Fin n, d i • f i) -
            fiberSupFunctional π ν₀ (∑ i : Fin n, d i • f i) at hlt
          linarith
      linarith
    obtain ⟨μ, hμν, hμ_cube⟩ :=
      exists_lift_in_closedCube_of_close hπ_cont hπ_surj f μ₀ hδ hclose
    exact ⟨μ, hball_sub fun i ↦ by linarith [hμ_cube i], hμν⟩

/-- **Ditor–Eifler Theorem**: for a continuous surjection `π : X → Y` between compact Hausdorff
Borel spaces, the induced pushforward map `measureMap π hπ_cont` on regular Borel probability
measures is an open map if and only if `π` is an open map. -/
theorem isOpenMap_measureMap_iff {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π) :
    IsOpenMap (measureMap π hπ_cont) ↔ IsOpenMap π :=
  ⟨isOpenMap_of_measureMap hπ_cont, isOpenMap_measureMap_of_isOpenMap hπ_cont hπ_surj⟩

end OpenMap

/-! ### Metrizable Semi-Openness Equivalence (Glasner's Theorem) -/

section SemiOpenMetrizable

private lemma exists_dense_openAtFibers_of_metrizable {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_semi : IsSemiOpenMap π) :
    ∃ Y₀ : Set Y, Dense Y₀ ∧
      ∀ y ∈ Y₀, ∀ U : Set X, IsOpen U → (U ∩ π ⁻¹' {y}).Nonempty → y ∈ interior (π '' U) := by
  obtain ⟨B, hB_cnt, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  let V_U : Set X → Set Y := fun U ↦ interior (π '' closure U) ∪ (π '' closure U)ᶜ
  have hV_open : ∀ U : Set X, IsOpen (V_U U) := fun U ↦
    isOpen_interior.union (isClosed_closure.isCompact.image hπ_cont).isClosed.isOpen_compl
  have hV_dense : ∀ U ∈ B, Dense (V_U U) := by
    intro U hUB; rw [dense_iff_inter_open]; intro W hWo hWne
    by_cases hsub : W ⊆ π '' closure U
    · have hU'o : IsOpen (U ∩ π ⁻¹' W) := (hB_basis.isOpen hUB).inter (hWo.preimage hπ_cont)
      have hU'ne : (U ∩ π ⁻¹' W).Nonempty := by
        obtain ⟨y₀, hy₀W⟩ := hWne; obtain ⟨x₀, hx₀_cl, rfl⟩ := hsub hy₀W
        obtain ⟨x₁, hx₁_pre, hx₁U⟩ :=
          mem_closure_iff.mp hx₀_cl (π ⁻¹' W) (hWo.preimage hπ_cont) hy₀W
        exact ⟨x₁, hx₁U, hx₁_pre⟩
      obtain ⟨z, hz⟩ := hπ_semi (U ∩ π ⁻¹' W) hU'o hU'ne
      obtain ⟨x, hxUW, hxz⟩ := interior_subset hz
      exact ⟨z, hxz ▸ hxUW.2, Or.inl
        (interior_mono (Set.image_mono (Set.inter_subset_left.trans subset_closure)) hz)⟩
    · obtain ⟨z, hzW, hz_not⟩ := Set.not_subset.mp hsub
      exact ⟨z, hzW, Or.inr hz_not⟩
  refine ⟨⋂ U ∈ B, V_U U, dense_biInter_of_isOpen (fun U _ ↦ hV_open U) hB_cnt hV_dense, ?_⟩
  intro y hy U hUo ⟨x, hxU, hxy⟩; subst hxy
  obtain ⟨W, hW_open, hxW, hW_cl_sub⟩ :=
    normal_exists_closure_subset isClosed_singleton hUo (Set.singleton_subset_iff.mpr hxU)
  obtain ⟨U₀, hU₀B, hxU₀, hU₀W⟩ := hB_basis.exists_subset_of_mem_open (hxW rfl) hW_open
  rcases Set.mem_iInter₂.mp hy U₀ hU₀B with hy_int | hy_not
  · exact interior_mono (Set.image_mono ((closure_mono hU₀W).trans hW_cl_sub)) hy_int
  · exact False.elim (hy_not (Set.mem_image_of_mem π (subset_closure hxU₀)))

private lemma continuousAt_fiberSupVal_of_openAtFiber {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    {y₀ : Y} (hy₀ : ∀ U : Set X, IsOpen U → (U ∩ π ⁻¹' {y₀}).Nonempty → y₀ ∈ interior (π '' U))
    (f : C(X, ℝ)) : ContinuousAt (fiberSupVal π f) y₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hne : (f '' (π ⁻¹' {y₀})).Nonempty := by
    obtain ⟨x, hx⟩ := hπ_surj y₀; exact ⟨f x, x, hx, rfl⟩
  obtain ⟨_, ⟨x₀, rfl : π x₀ = y₀, rfl⟩, hbx₀⟩ :=
    exists_lt_of_lt_csSup hne (sub_lt_self (fiberSupVal π f y₀) (half_pos hε))
  let U : Set X := {x : X | fiberSupVal π f (π x₀) - ε / 2 < f x}
  have hV_nhds : interior (π '' U) ∈ 𝓝 (π x₀) :=
    isOpen_interior.mem_nhds (hy₀ U (isOpen_lt continuous_const f.continuous) ⟨x₀, hbx₀, rfl⟩)
  let K : Set X := {x : X | fiberSupVal π f (π x₀) + ε / 2 ≤ f x}
  have hπK_closed : IsClosed (π '' K) :=
    ((isClosed_le continuous_const f.continuous).isCompact.image hπ_cont).isClosed
  have hy₀_not : π x₀ ∉ π '' K := by
    rintro ⟨x, hxK : fiberSupVal π f (π x₀) + ε / 2 ≤ f x, hxx₀⟩
    linarith [hxx₀ ▸ le_fiberSupVal π f x]
  refine Filter.mem_of_superset
    (Filter.inter_mem hV_nhds (hπK_closed.isOpen_compl.mem_nhds hy₀_not)) fun z ⟨hzV, hzK⟩ ↦ ?_
  change |fiberSupVal π f z - fiberSupVal π f (π x₀)| < ε; rw [abs_lt]; refine ⟨?_, ?_⟩
  · obtain ⟨x, hxU : fiberSupVal π f (π x₀) - ε / 2 < f x, rfl⟩ := interior_subset hzV
    linarith [le_fiberSupVal π f x]
  · obtain ⟨x, hxz, hfx⟩ := exists_fiber_eq_sSup hπ_cont hπ_surj f z
    change fiberSupVal π f z - fiberSupVal π f (π x₀) < ε
    rw [fiberSupVal, ← hfx]; by_contra hge; push Not at hge
    exact hzK ⟨x, by change fiberSupVal π f (π x₀) + ε / 2 ≤ f x; linarith, hxz⟩

private lemma integral_finsetConvexComb_dirac {Y ι : Type*}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (s : Finset ι) (w : ι → ℝ≥0) (hw : ∑ i ∈ s, w i = 1) (y : ι → Y) (h : Y → ℝ) :
    ∫ z, h z ∂(finsetConvexComb s w hw (fun i ↦ diracProbMeasure (y i))).toMeasure =
      ∑ i ∈ s, (w i : ℝ) * h (y i) := by
  classical
  have hsum : ∀ t : Finset ι,
      ∫ z, h z ∂(∑ i ∈ t, (w i : ℝ≥0∞) • Measure.dirac (y i)) =
        ∑ i ∈ t, (w i : ℝ) * h (y i) := by
    intro t; induction t using Finset.induction with
    | empty => simp
    | insert a u hau ih =>
      have hint_one : ∀ i : ι, Integrable h ((w i : ℝ≥0∞) • Measure.dirac (y i)) :=
        fun i ↦ (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
      have hint_sum : Integrable h (∑ i ∈ u, (w i : ℝ≥0∞) • Measure.dirac (y i)) := by
        clear hau ih; induction u using Finset.induction with
        | empty => simp
        | insert b v hbv ihv => rw [Finset.sum_insert hbv]; exact (hint_one b).add_measure ihv
      rw [Finset.sum_insert hau, Finset.sum_insert hau,
        integral_add_measure (hint_one a) hint_sum, ih, integral_smul_measure, integral_dirac]
      simp [smul_eq_mul]
  simpa [toMeasure_finsetConvexComb] using hsum s

private lemma isSemiOpenMap_measureMap_of_metrizable {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπ_semi : IsSemiOpenMap π) : IsSemiOpenMap (measureMap π hπ_cont) := by
  classical
  obtain ⟨Y₀, hY₀_dense, hY₀_openAt⟩ := exists_dense_openAtFibers_of_metrizable hπ_cont hπ_semi
  have hX₀_dense : Dense (π ⁻¹' Y₀) :=
    isSemiOpenMap_iff_forall_dense_preimage.mp hπ_semi Y₀ hY₀_dense
  intro 𝒰 h𝒰_open h𝒰_ne
  obtain ⟨μ₀, hμ₀𝒰, hμ₀_hull⟩ :=
    mem_closure_iff.mp (dense_diracConvexHull_of_dense hX₀_dense h𝒰_ne.some)
      𝒰 h𝒰_open h𝒰_ne.some_mem
  obtain ⟨m, α, x, hα1, hxX₀, hμ₀_eq⟩ := mem_diracConvexHull_iff.mp hμ₀_hull
  have hμ₀_comb : μ₀ = finsetConvexComb Finset.univ α hα1 (fun k ↦ diracProbMeasure (x k)) := by
    ext1; simpa [toMeasure_finsetConvexComb] using hμ₀_eq
  obtain ⟨n, f, δ, hδ, hball_sub⟩ :=
    exists_fin_weakStar_subset_of_mem_nhds (h𝒰_open.mem_nhds hμ₀𝒰)
  by_cases hn : n = 0
  · subst hn
    rw [Set.eq_univ_of_univ_subset fun μ _ ↦ hball_sub (fun i ↦ Fin.elim0 i),
      Set.image_univ, (surjective_measureMap hπ_cont hπ_surj).range_eq, interior_univ]
    exact ⟨measureMap π hπ_cont μ₀, trivial⟩
  · let y : Fin m → Y := fun k ↦ π (x k)
    let M : ℝ := (∑ i : Fin n, ‖f i‖) + 1
    have hM_pos : 0 < M := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (f i)]
    have hfi_le : ∀ i : Fin n, ‖f i‖ ≤ M := fun i ↦ by
      linarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j)) (Finset.mem_univ i)]
    obtain ⟨G, hG_norm, hG_net⟩ := exists_l1_fin_net (n := n) (by positivity : 0 < δ / (12 * M))
    let S : Finset Y := Finset.univ.image y
    obtain ⟨U_sep, hU_sep_open, hU_sep_disj⟩ := S.finite_toSet.t2_separation
    have hS_Y₀ : ∀ z ∈ S, z ∈ Y₀ := by
      intro z hz; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz; exact hxX₀ k
    have hex_V : ∀ z ∈ S, ∃ V : Set Y, IsOpen V ∧ z ∈ V ∧ closure V ⊆ U_sep z ∧
        ∀ d ∈ G, ∀ y' ∈ closure V,
          |fiberSupVal π (∑ i : Fin n, d i • f i) y' -
            fiberSupVal π (∑ i : Fin n, d i • f i) z| < δ / 12 := by
      intro z hzS
      have hcont_inter :
          (⋂ d ∈ G, {y' : Y | |fiberSupVal π (∑ i : Fin n, d i • f i) y' -
            fiberSupVal π (∑ i : Fin n, d i • f i) z| < δ / 12}) ∈ 𝓝 z := by
        rw [Filter.biInter_finset_mem]; intro d _
        exact Metric.tendsto_nhds.mp (continuousAt_fiberSupVal_of_openAtFiber hπ_cont hπ_surj
          (hY₀_openAt z (hS_Y₀ z hzS)) (∑ i : Fin n, d i • f i)) (δ / 12) (by positivity)
      obtain ⟨V, ⟨hzV, hVo⟩, hV_cl⟩ := (hasBasis_opens_closure z).mem_iff.mp
        (Filter.inter_mem ((hU_sep_open z).2.mem_nhds (hU_sep_open z).1) hcont_inter)
      exact ⟨V, hVo, hzV, hV_cl.trans Set.inter_subset_left,
        fun d hd y' hy' ↦ Set.mem_iInter₂.mp (hV_cl hy').2 d hd⟩
    choose V hVo hzV hV_sub_sep hV_osc using fun z : S ↦ hex_V z.1 z.2
    have hcl_disj : Pairwise fun z₁ z₂ : S ↦ Disjoint (closure (V z₁)) (closure (V z₂)) :=
      fun z₁ z₂ hne ↦ (hU_sep_disj z₁.2 z₂.2 (Subtype.coe_ne_coe.mpr hne)).mono
        (hV_sub_sep z₁) (hV_sub_sep z₂)
    have hUry : ∀ z : S, ∃ b : C(Y, ℝ), EqOn b 0 (V z)ᶜ ∧ EqOn b 1 {z.1} ∧
        ∀ y', b y' ∈ Set.Icc (0 : ℝ) 1 := fun z ↦
      exists_continuous_zero_one_of_isClosed (hVo z).isClosed_compl isClosed_singleton
        (Set.disjoint_singleton_right.mpr fun h ↦ h (hzV z))
    choose b hb_zero hb_one hb_Icc using hUry
    let g_low : (Fin n → ℝ) → C(Y, ℝ) := fun d ↦
      -ContinuousMap.const Y M +
        ∑ z : S, (fiberSupVal π (∑ i : Fin n, d i • f i) z.1 + M - δ / 12) • b z
    let ν₀ : RegularProbabilityMeasure Y := measureMap π hπ_cont μ₀
    have hν₀_comb : ν₀ = finsetConvexComb Finset.univ α hα1 (fun k ↦ diracProbMeasure (y k)) := by
      dsimp only [ν₀]; rw [hμ₀_comb, measureMap_finsetConvexComb]
      simp [y, measureMap_diracProbMeasure]
    have hfd_norm : ∀ c : Fin n → ℝ, ∑ i : Fin n, |c i| = 1 → ‖∑ i : Fin n, c i • f i‖ ≤ M :=
      fun c hc ↦ (norm_sum_smul_le c f hfi_le).trans_eq (by rw [hc, one_mul])
    have hg_apply : ∀ (d : Fin n → ℝ) (y' : Y), g_low d y' = -M +
        ∑ z : S, (fiberSupVal π (∑ i : Fin n, d i • f i) z.1 + M - δ / 12) * b z y' := by
      intro d y'
      simp only [g_low, ContinuousMap.add_apply, ContinuousMap.neg_apply,
        ContinuousMap.const_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
    have hg_le_sup : ∀ d ∈ G,
        ∀ y' : Y, g_low d y' ≤ fiberSupVal π (∑ i : Fin n, d i • f i) y' := by
      intro d hdG y'
      have hy'_ge : -M ≤ fiberSupVal π (∑ i : Fin n, d i • f i) y' :=
        (abs_le.mp ((norm_fiberSupVal_le hπ_cont hπ_surj _ y').trans
          (hfd_norm d (hG_norm d hdG)))).1
      by_cases hex : ∃ z : S, y' ∈ V z
      · obtain ⟨z₀, hz₀⟩ := hex
        have hother : ∀ z : S, z ≠ z₀ → b z y' = 0 := fun z hz ↦
          hb_zero z fun hyV ↦
            Set.disjoint_left.mp (hcl_disj hz) (subset_closure hyV) (subset_closure hz₀)
        have hsum_eq : (∑ z : S,
            (fiberSupVal π (∑ i : Fin n, d i • f i) z.1 + M - δ / 12) * b z y') =
            (fiberSupVal π (∑ i : Fin n, d i • f i) z₀.1 + M - δ / 12) * b z₀ y' :=
          Finset.sum_eq_single z₀ (fun z _ hz ↦ by rw [hother z hz, mul_zero])
            (fun hz₀_not ↦ False.elim (hz₀_not (Finset.mem_univ z₀)))
        have hosc := (abs_lt.mp (hV_osc z₀ d hdG y' (subset_closure hz₀))).1
        have h_at_1 : fiberSupVal π (∑ i : Fin n, d i • f i) z₀.1 - δ / 12 ≤
            fiberSupVal π (∑ i : Fin n, d i • f i) y' := by linarith
        have hconv : -M + (fiberSupVal π (∑ i : Fin n, d i • f i) z₀.1 + M - δ / 12) * b z₀ y' =
            (1 - b z₀ y') * (-M) +
              b z₀ y' * (fiberSupVal π (∑ i : Fin n, d i • f i) z₀.1 - δ / 12) := by ring
        have hle1 := mul_le_mul_of_nonneg_left hy'_ge (sub_nonneg.mpr (hb_Icc z₀ y').2)
        have hle2 := mul_le_mul_of_nonneg_left h_at_1 (hb_Icc z₀ y').1
        rw [hg_apply, hsum_eq, hconv]; linarith
      · push Not at hex
        have hzero : ∀ z : S, b z y' = 0 := fun z ↦ hb_zero z (hex z)
        rw [hg_apply]; simp only [hzero, mul_zero, Finset.sum_const_zero, add_zero]; linarith
    have hg_at_S : ∀ d : Fin n → ℝ, ∀ z : S,
        g_low d z.1 = fiberSupVal π (∑ i : Fin n, d i • f i) z.1 - δ / 12 := by
      intro d z₀
      have hother : ∀ z : S, z ≠ z₀ → b z z₀.1 = 0 := fun z hz ↦
        hb_zero z fun hzV' ↦
          Set.disjoint_left.mp (hcl_disj hz) (subset_closure hzV') (subset_closure (hzV z₀))
      have hsum_eq : (∑ z : S,
          (fiberSupVal π (∑ i : Fin n, d i • f i) z.1 + M - δ / 12) * b z z₀.1) =
          (fiberSupVal π (∑ i : Fin n, d i • f i) z₀.1 + M - δ / 12) * b z₀ z₀.1 :=
        Finset.sum_eq_single z₀ (fun z _ hz ↦ by rw [hother z hz, mul_zero])
          (fun h ↦ False.elim (h (Finset.mem_univ z₀)))
      have hb1 : b z₀ z₀.1 = 1 := hb_one z₀ rfl
      rw [hg_apply, hsum_eq, hb1, mul_one]; ring
    have hν₀_glow : ∀ d : Fin n → ℝ,
        toWeakDual ν₀ (g_low d) = fiberSupFunctional π ν₀ (∑ i : Fin n, d i • f i) - δ / 12 := by
      intro d
      have h1 : toWeakDual ν₀ (g_low d) =
          ∑ k : Fin m, (α k : ℝ) * (fiberSupVal π (∑ i : Fin n, d i • f i) (y k) - δ / 12) := by
        rw [hν₀_comb, toWeakDual_apply, integral_finsetConvexComb]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [toMeasure_diracProbMeasure, integral_dirac,
          hg_at_S d ⟨y k, Finset.mem_image_of_mem y (Finset.mem_univ k)⟩]
      have h2 : fiberSupFunctional π ν₀ (∑ i : Fin n, d i • f i) =
          ∑ k : Fin m, (α k : ℝ) * fiberSupVal π (∑ i : Fin n, d i • f i) (y k) := by
        rw [fiberSupFunctional, hν₀_comb]
        exact integral_finsetConvexComb_dirac Finset.univ α hα1 y _
      have hα_real : ∑ k : Fin m, (α k : ℝ) = 1 := by exact_mod_cast hα1
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα_real, one_mul] at h1
      linarith
    let 𝒱 : Set (RegularProbabilityMeasure Y) :=
      ⋂ d ∈ G, {ν | |toWeakDual ν (g_low d) - toWeakDual ν₀ (g_low d)| < δ / 6}
    have h𝒱_open : IsOpen 𝒱 :=
      G.finite_toSet.isOpen_biInter fun d _ ↦ isOpen_lt
        ((((WeakDual.eval_continuous (g_low d)).comp continuous_toWeakDual).sub
          continuous_const).abs) continuous_const
    have hν₀_𝒱 : ν₀ ∈ 𝒱 := by
      simp only [𝒱, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, abs_zero]; intro _ _; positivity
    refine ⟨ν₀, mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (h𝒱_open.mem_nhds hν₀_𝒱) fun ν hν ↦ ?_)⟩
    have hclose : ∀ c : Fin n → ℝ, ∑ i : Fin n, |c i| = 1 →
        fiberSupFunctional π ν₀ (∑ i : Fin n, c i • f i) -
          fiberSupFunctional π ν (∑ i : Fin n, c i • f i) < δ / 2 := by
      intro c hc
      obtain ⟨d, hdG, hcd⟩ := hG_net c hc
      have hnorm_diff : ‖(∑ i : Fin n, c i • f i) - (∑ i : Fin n, d i • f i)‖ ≤ δ / 12 := by
        have hsub_sum : (∑ i : Fin n, c i • f i) - (∑ i : Fin n, d i • f i) =
            ∑ i : Fin n, (c i - d i) • f i := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (sub_smul (c i) (d i) (f i)).symm
        rw [hsub_sum]
        exact (norm_sum_smul_le (fun i ↦ c i - d i) f hfi_le).trans
          ((mul_le_mul_of_nonneg_right hcd.le hM_pos.le).trans_eq (by field_simp [hM_pos.ne']))
      have h1 := (abs_le.mp (abs_fiberSupFunctional_sub_le hπ_cont hπ_surj ν₀
        (∑ i : Fin n, c i • f i) (∑ i : Fin n, d i • f i))).2
      have h2 := (abs_le.mp (abs_fiberSupFunctional_sub_le hπ_cont hπ_surj ν
        (∑ i : Fin n, d i • f i) (∑ i : Fin n, c i • f i))).2
      rw [norm_sub_rev] at h2
      have h_ν_glow_le : toWeakDual ν (g_low d) ≤
          fiberSupFunctional π ν (∑ i : Fin n, d i • f i) :=
        integral_mono (integrable_continuous_of_isFiniteMeasure ν.toMeasure (g_low d))
          (integrable_fiberSupVal hπ_cont hπ_surj ν.toMeasure _) (hg_le_sup d hdG)
      have hd_mem : -(δ / 6) < toWeakDual ν (g_low d) - toWeakDual ν₀ (g_low d) :=
        (abs_lt.mp (Set.mem_iInter₂.mp hν d hdG)).1
      linarith [hν₀_glow d]
    obtain ⟨μ, hμν, hμ_cube⟩ :=
      exists_lift_in_closedCube_of_close hπ_cont hπ_surj f μ₀ hδ hclose
    exact ⟨μ, hball_sub fun i ↦ by linarith [hμ_cube i], hμν⟩

/-- **Glasner's Theorem**: for a continuous surjection `π : X → Y` from a compact metrizable Borel
space `X` onto a compact Hausdorff Borel space `Y`, the induced pushforward map
`measureMap π hπ_cont` on regular Borel probability measures is semi-open if and only if `π` is
semi-open. -/
theorem isSemiOpenMap_measureMap_iff_of_metrizable {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π) :
    IsSemiOpenMap (measureMap π hπ_cont) ↔ IsSemiOpenMap π :=
  ⟨isSemiOpenMap_of_measureMap hπ_cont, isSemiOpenMap_measureMap_of_metrizable hπ_cont hπ_surj⟩

end SemiOpenMetrizable

end Papers.arxiv_2509_23015
