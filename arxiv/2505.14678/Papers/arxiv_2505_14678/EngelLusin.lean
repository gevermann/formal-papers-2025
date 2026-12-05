module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth Speight, Scott Zimmerman,
   "Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot
   Groups", arXiv:2505.14678v1, https://arxiv.org/abs/2505.14678. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.CurvePansuRademacher
public import PaperLib.Geometry.SubRiemannian.PansuRademacher
public import Papers.arxiv_2505_14678.EngelPliability
public import Papers.arxiv_2505_14678.PartialWhitney

import PaperLib.Geometry.SubRiemannian.HorizontalODE
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.Function.Jacobian.OneDim
import TauCeti.MeasureTheory.Function.Lusin

/-!
# Pansu Chain Rule, Lusin-Egorov Whitney Data, and Euclidean Pliability

This module establishes the technical prerequisites for directional $C^1_H$ Lusin approximation in
Gareth Speight and Scott Zimmerman, *Directional Pliability, Whitney Extension, and Lusin
Approximation for Curves in Carnot Groups* (`arXiv:2505.14678v1`), under standard Lean axioms:

- Equivalence of `IsEngelHorizontalCurve` and `IsHorizontalCurveOn` on `EngelGroup`, together with
  almost-everywhere compatibility of `horVelocity` and `engelHorVec`
  (`isEngelHorizontalCurve_iff_isHorizontalCurveOn`, `ae_horVelocity_eq_engelHorVec`).
- Global $C^1_H$ and Engel-horizontal criteria from continuous global curve Pansu derivatives
  (`isC1Horizontal_of_hasCurvePansuDeriv_univ`,
  `isEngelHorizontalCurve_of_hasCurvePansuDeriv_univ`).
- Exact distance along horizontal one-parameter subgroups (`dist_horizontalEmbed_smul`) and the
  Pansu chain rule for a Lipschitz curve composed with a monotone absolutely continuous time change
  (`ae_hasCurvePansuDerivWithinAt_of_lipschitz_comp_monotone`, including Equation (4.1)
  `\label{e-laststep}`).
- Compact Whitney-data extraction via Lusin's and Egorov's theorems
  (`exists_compact_whitneyData_of_ae_hasCurvePansuDeriv`).
- Pliability of abelian Euclidean Carnot groups `Multiplicative (EuclideanSpace ℝ (Fin n))` for
  `1 ≤ n` (`isPliableVector_euclideanSpace`, `isPliableGroup_euclideanSpace`).

Corollary 4.2, Theorem 4.3, and Theorem 1.2 are proved downstream in `EngelMain.lean`.

## Source correspondence

- `main.tex` (`arXiv:2505.14678v1`):
  - Section 4, proof of Theorem 4.3 (`\label{engellusin}`, lines 1137--1183, including
    `\label{e-laststep}`): `dist_horizontalEmbed_smul`,
    `ae_hasCurvePansuDerivWithinAt_of_lipschitz_comp_monotone`,
    `exists_compact_whitneyData_of_ae_hasCurvePansuDeriv`.
  - Section 4, proof of Theorem 1.2 (`\label{answerisno}`, classical Whitney extension on `ℝ` via
    Euclidean Carnot pliability, lines 1197--1201): `isPliableVector_euclideanSpace`,
    `isPliableGroup_euclideanSpace`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2505_14678

/-! ### 1. Equivalence of Horizontal Curve Representations on `EngelGroup` -/

/-- Compatibility of `IsEngelHorizontalCurve` (in second exponential coordinates) and the general
`CarnotGroup` horizontal curve predicate `IsHorizontalCurveOn` on `[a, b]` (`a ≤ b`). -/
theorem isEngelHorizontalCurve_iff_isHorizontalCurveOn {γ : ℝ → EngelGroup} {a b : ℝ}
    (hab : a ≤ b) :
    IsEngelHorizontalCurve γ a b ↔ IsHorizontalCurveOn γ a b := by
  have hcoords : HomogeneousGroup.coords ∘ γ = engelCoords ∘ γ :=
    funext fun t ↦ engelCoordsHomeomorph_apply (γ t)
  have hcoord_fun (i : Fin 4) :
      (fun t ↦ HomogeneousGroup.coords (γ t) i) = (fun t ↦ engelCoords (γ t) i) :=
    funext fun t ↦ congrFun (engelCoordsHomeomorph_apply (γ t)) i
  constructor
  · intro hγ
    obtain ⟨hAC, hae⟩ := (isEngelHorizontalCurve_iff hab).mp hγ
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [hcoord_fun i]
      exact ac_apply_of_ac hAC i
    · have hdiff : ∀ᵐ t ∂volume, ∀ i : Fin 4,
          t ∈ uIcc a b → DifferentiableAt ℝ (fun s ↦ (engelCoords ∘ γ) s i) t :=
        eventually_all.mpr fun i ↦ (ac_apply_of_ac hAC i).ae_differentiableAt
      have hae_u : ∀ᵐ t ∂volume, t ∈ Icc a b →
          deriv (fun s ↦ (γ s).c) t = (γ t).a * deriv (fun s ↦ (γ s).b) t ∧
          deriv (fun s ↦ (γ s).d) t =
            (1 / 2 : ℝ) * (γ t).a ^ 2 * deriv (fun s ↦ (γ s).b) t :=
        (ae_restrict_iff' measurableSet_Icc).mp hae
      filter_upwards [hae_u, hdiff] with t ht hdt hmem
      rw [uIcc_of_le hab] at hmem
      obtain ⟨hc', hd'⟩ := ht hmem
      refine ⟨engelHorVec (deriv (fun s ↦ (γ s).a) t) (deriv (fun s ↦ (γ s).b) t), ?_⟩
      rw [hcoords, engel_leftTransDiff_apply]
      have hpi : deriv (engelCoords ∘ γ) t = fun i ↦ deriv (fun s ↦ (engelCoords ∘ γ) s i) t :=
        (hasDerivAt_pi.2 fun i ↦ (hdt i (by rwa [uIcc_of_le hab])).hasDerivAt).deriv
      rw [hpi]
      ext i; fin_cases i
      · rfl
      · rfl
      · exact hc'
      · exact hd'
  · intro hγ
    rw [isEngelHorizontalCurve_iff hab]
    have hAC : AbsolutelyContinuousOnInterval (engelCoords ∘ γ) a b :=
      ac_pi_iff.mpr fun i ↦ by
        change AbsolutelyContinuousOnInterval (fun t ↦ engelCoords (γ t) i) a b
        rw [← hcoord_fun i]
        exact hγ.1 i
    refine ⟨hAC, ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    have hdiff : ∀ᵐ t ∂volume, ∀ i : Fin 4,
        t ∈ uIcc a b → DifferentiableAt ℝ (fun s ↦ (engelCoords ∘ γ) s i) t :=
      eventually_all.mpr fun i ↦ (ac_apply_of_ac hAC i).ae_differentiableAt
    filter_upwards [hγ.2, hdiff] with t ht hdt hmem
    have hu : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
    obtain ⟨v, hv⟩ := ht hu
    rw [hcoords, engel_leftTransDiff_apply] at hv
    have hpi : deriv (engelCoords ∘ γ) t = fun i ↦ deriv (fun s ↦ (engelCoords ∘ γ) s i) t :=
      (hasDerivAt_pi.2 fun i ↦ (hdt i hu).hasDerivAt).deriv
    have hfun := hpi.symm.trans hv
    have hb : deriv (fun s ↦ (γ s).b) t = v 1 := congrFun hfun 1
    have hc : deriv (fun s ↦ (γ s).c) t = (γ t).a * v 1 := congrFun hfun 2
    have hd : deriv (fun s ↦ (γ s).d) t = (1 / 2 : ℝ) * (γ t).a ^ 2 * v 1 := congrFun hfun 3
    rw [hb, hc, hd]
    exact ⟨rfl, rfl⟩

/-- On `[a, b]` (`a ≤ b`), the canonical horizontal velocity `horVelocity γ t` of an Engel
horizontal curve coincides almost everywhere with `engelHorVec (γ₁'(t)) (γ₂'(t))`. -/
theorem ae_horVelocity_eq_engelHorVec {γ : ℝ → EngelGroup} {a b : ℝ}
    (hγ : IsEngelHorizontalCurve γ a b) :
    ∀ᵐ t ∂volume, t ∈ Icc a b →
      horVelocity γ t = engelHorVec (deriv (fun s ↦ (γ s).a) t) (deriv (fun s ↦ (γ s).b) t) := by
  have hab : a ≤ b := hγ.1
  have hhor : IsHorizontalCurveOn γ a b :=
    (isEngelHorizontalCurve_iff_isHorizontalCurveOn hab).mp hγ
  have hAC : AbsolutelyContinuousOnInterval (engelCoords ∘ γ) a b := hγ.2.1
  have hcoords : HomogeneousGroup.coords ∘ γ = engelCoords ∘ γ :=
    funext fun t ↦ engelCoordsHomeomorph_apply (γ t)
  have hdiff : ∀ᵐ t ∂volume, ∀ i : Fin 4,
      t ∈ uIcc a b → DifferentiableAt ℝ (fun s ↦ (engelCoords ∘ γ) s i) t :=
    eventually_all.mpr fun i ↦ (ac_apply_of_ac hAC i).ae_differentiableAt
  have hae_ode := (ae_restrict_iff' measurableSet_Icc).mp ((isEngelHorizontalCurve_iff hab).mp hγ).2
  filter_upwards [(isHorizontalCurveOn_iff_horVelocity γ a b).mp hhor |>.2, hdiff, hae_ode]
    with t hvel hdt hode hmem
  obtain ⟨hc', hd'⟩ := hode hmem
  have hu : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
  apply injective_leftTransDiff (HomogeneousGroup.coords (γ t))
  rw [← hvel hu, hcoords, engel_leftTransDiff_apply]
  have hpi : deriv (engelCoords ∘ γ) t = fun i ↦ deriv (fun s ↦ (engelCoords ∘ γ) s i) t :=
    (hasDerivAt_pi.2 fun i ↦ (hdt i hu).hasDerivAt).deriv
  rw [hpi]
  ext i; fin_cases i
  · rfl
  · rfl
  · exact hc'
  · exact hd'

/-- Any curve `Γ : ℝ → G` admitting a continuous curve Pansu derivative `V : ℝ → 𝔤_1` everywhere on
`ℝ` is $C^1_H$ on every interval `I ⊆ ℝ` (`IsC1Horizontal I Γ`). -/
theorem isC1Horizontal_of_hasCurvePansuDeriv_univ
    {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {Γ : ℝ → G} {V : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))}
    (hV : Continuous V) (hΓ : ∀ t : ℝ, HasCurvePansuDerivWithinAt Γ (V t) Set.univ t)
    (I : Set ℝ) :
    IsC1Horizontal I Γ := by
  have hderiv : ∀ t : ℝ, HasDerivAt (HomogeneousGroup.coords ∘ Γ)
      (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (Γ t)) (V t)) t := fun t ↦ by
    simpa [hasDerivWithinAt_univ] using (hΓ t).hasDerivWithinAt_coords
  have hdiff : Differentiable ℝ (HomogeneousGroup.coords ∘ Γ) :=
    fun t ↦ (hderiv t).differentiableAt
  have hcd : ContDiff ℝ 1 (HomogeneousGroup.coords ∘ Γ) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hdiff, ?_⟩
    rw [show deriv (HomogeneousGroup.coords ∘ Γ) =
        fun t ↦ CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (Γ t)) (V t) from
      funext fun t ↦ (hderiv t).deriv]
    exact Continuous.clm_apply
      ((CarnotGroup.contDiff_leftTransDiff (G := G)).continuous.comp hdiff.continuous) hV
  exact ⟨hcd.contDiffOn, fun t _ ↦ ⟨V t, (hderiv t).hasDerivWithinAt⟩⟩

/-- Any curve `Γ : ℝ → EngelGroup` admitting a continuous curve Pansu derivative `V` everywhere on
`ℝ` is an Engel horizontal curve on `[a, b]` (`a ≤ b`). -/
theorem isEngelHorizontalCurve_of_hasCurvePansuDeriv_univ
    {Γ : ℝ → EngelGroup} {V : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hV : Continuous V) (hΓ : ∀ t : ℝ, HasCurvePansuDerivWithinAt Γ (V t) Set.univ t)
    {a b : ℝ} (hab : a ≤ b) :
    IsEngelHorizontalCurve Γ a b := by
  have hderiv : ∀ t : ℝ, HasDerivAt (engelCoords ∘ Γ)
      ![V t 0, V t 1, (Γ t).a * V t 1, (1 / 2 : ℝ) * (Γ t).a ^ 2 * V t 1] t := fun t ↦ by
    have hd : HasDerivAt (HomogeneousGroup.coords ∘ Γ)
        (CarnotGroup.leftTransDiff (G := EngelGroup) (HomogeneousGroup.coords (Γ t)) (V t)) t := by
      simpa [hasDerivWithinAt_univ] using (hΓ t).hasDerivWithinAt_coords
    have hcoords : HomogeneousGroup.coords ∘ Γ = engelCoords ∘ Γ :=
      funext fun s ↦ engelCoordsHomeomorph_apply (Γ s)
    rwa [hcoords, engel_leftTransDiff_apply] at hd
  have hpi : ∀ t i, HasDerivAt (fun s ↦ (engelCoords ∘ Γ) s i)
      (![V t 0, V t 1, (Γ t).a * V t 1, (1 / 2 : ℝ) * (Γ t).a ^ 2 * V t 1] i) t :=
    fun t i ↦ (hasDerivAt_pi.1 (hderiv t)) i
  have hV0 : Continuous (fun t ↦ V t 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hV
  have hV1 : Continuous (fun t ↦ V t 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hV
  exact isEngelHorizontalCurve_of_hasDerivAt hab hV0 hV1
    (fun t ↦ hpi t 0) (fun t ↦ hpi t 1) (fun t ↦ hpi t 2) (fun t ↦ hpi t 3)

/-! ### 2. Arc-Length Reparameterization and Pansu Chain Rule for Horizontal Curves -/

/-- Exact Carnot distance along a horizontal one-parameter subgroup ray:
`dist (horizontalEmbed (r₁ • V)) (horizontalEmbed (r₂ • V)) = |r₂ - r₁| * ‖V‖`. -/
theorem dist_horizontalEmbed_smul
    {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    (r₁ r₂ : ℝ) (V : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    dist (CarnotGroup.horizontalEmbed (r₁ • V)) (CarnotGroup.horizontalEmbed (r₂ • V)) =
      |r₂ - r₁| * ‖V‖ := by
  rw [CarnotGroup.dist_eq_homNorm, ← CarnotGroup.horizontalEmbed_neg, ← neg_smul,
    ← CarnotGroup.horizontalEmbed_add_smul, ← sub_eq_neg_add, CarnotGroup.homNorm_horizontalEmbed,
    norm_smul, Real.norm_eq_abs]

private theorem injOn_pos_deriv_of_monotoneOn {F : ℝ → ℝ} {a b : ℝ}
    (hmono : MonotoneOn F (Icc a b)) :
    InjOn F {t ∈ Ioo a b | DifferentiableAt ℝ F t ∧ 0 < deriv F t} := by
  have hlt : ∀ {t₁ t₂ : ℝ},
      t₁ ∈ {t ∈ Ioo a b | DifferentiableAt ℝ F t ∧ 0 < deriv F t} →
      t₂ ∈ {t ∈ Ioo a b | DifferentiableAt ℝ F t ∧ 0 < deriv F t} →
      t₁ < t₂ → F t₁ < F t₂ := by
    intro t₁ t₂ ht₁ ht₂ h12
    have hhd := ht₁.2.1.hasDerivAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp
        ((tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivAt_iff_tendsto_slope.mp hhd)).eventually
          (Metric.ball_mem_nhds 0 (half_pos ht₁.2.2))))
    let s : ℝ := min t₂ (t₁ + δ / 2)
    have hs_gt : t₁ < s := lt_min h12 (by linarith)
    have hs_le : s ≤ t₂ := min_le_left _ _
    have hs_dist : dist s t₁ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      have : s ≤ t₁ + δ / 2 := min_le_right _ _
      linarith
    have hsl := hδ hs_dist hs_gt.ne'
    rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs, slope_def_field] at hsl
    have hpos_q : 0 < (F s - F t₁) / (s - t₁) := by linarith [(abs_lt.mp hsl).1, ht₁.2.2]
    have hFs : F t₁ < F s :=
      sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hs_gt)).mp hpos_q)
    exact hFs.trans_le (hmono ⟨ht₁.1.1.le.trans hs_gt.le, hs_le.trans ht₂.1.2.le⟩
      (Ioo_subset_Icc_self ht₂.1) hs_le)
  intro t₁ ht₁ t₂ ht₂ heq
  rcases lt_trichotomy t₁ t₂ with h | rfl | h
  · exact absurd heq (hlt ht₁ ht₂ h).ne
  · rfl
  · exact absurd heq (hlt ht₂ ht₁ h).ne'

/-- **Pansu chain rule for a Lipschitz curve composed with a monotone absolutely continuous time
change**: if `φ : ℝ → G` is Lipschitz on `[0, T]`, `F : ℝ → ℝ` is monotone and absolutely
continuous on `[a, b]` mapping `[a, b]` into `[0, T]`, and `γ = φ ∘ F` on `[a, b]`, then for
almost every `t ∈ [a, b]`, `γ` is Pansu differentiable within `[a, b]` at `t` with derivative `0`
when `F'(t) = 0` and `F'(t) • deriv (piOne ∘ φ) (F t)` when `F'(t) > 0` (uniformly written as
`deriv F t • deriv (piOne ∘ φ) (F t)`). -/
theorem ae_hasCurvePansuDerivWithinAt_of_lipschitz_comp_monotone
    {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) {K : ℝ≥0}
    {φ : ℝ → G} (hφ : LipschitzOnWith K φ (Icc 0 T))
    {F : ℝ → ℝ} (hFAC : AbsolutelyContinuousOnInterval F a b)
    (hFmono : MonotoneOn F (Icc a b)) (hFmaps : MapsTo F (Icc a b) (Icc 0 T))
    {γ : ℝ → G} (hγ : EqOn γ (φ ∘ F) (Icc a b)) :
    ∀ᵐ t ∂volume, t ∈ Icc a b →
      HasCurvePansuDerivWithinAt γ
        (deriv F t • deriv (CarnotGroup.piOne ∘ φ) (F t)) (Icc a b) t := by
  by_cases heq : a = b
  · subst heq
    have hne : ∀ᵐ t ∂volume, t ∉ Icc a a := by simp [ae_iff, Icc_self, measure_singleton]
    filter_upwards [hne] with t ht hmem
    exact (ht hmem).elim
  have hlt : a < b := lt_of_le_of_ne hab heq
  have hφ_ae := CarnotGroup.ae_hasCurvePansuDerivAt_of_lipschitzOnWith hT hφ
  set D₀ : Set ℝ := {u ∈ Icc 0 T |
    ¬ HasCurvePansuDerivWithinAt φ (deriv (CarnotGroup.piOne ∘ φ) u) (Icc 0 T) u}
  have hD₀_null : volume D₀ = 0 := by
    have h : ∀ᵐ u ∂volume, u ∉ D₀ := by
      filter_upwards [hφ_ae] with u hu hmem
      exact hmem.2 (hu hmem.1)
    rw [ae_iff] at h
    have hset : {u : ℝ | ¬ u ∉ D₀} = D₀ := by ext u; simp
    rwa [hset] at h
  set N : Set ℝ := toMeasurable volume D₀
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume D₀
  have hN_null : volume N = 0 := by rw [measure_toMeasurable]; exact hD₀_null
  have hF_diff_ae : ∀ᵐ t ∂volume, t ∈ Ioo a b → DifferentiableAt ℝ F t := by
    filter_upwards [hFAC.ae_differentiableAt] with t ht hmem
    exact ht (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hmem)
  set M₀ : Set ℝ := {t ∈ Ioo a b | ¬ DifferentiableAt ℝ F t}
  have hM₀_null : volume M₀ = 0 := by
    have h : ∀ᵐ t ∂volume, t ∉ M₀ := by
      filter_upwards [hF_diff_ae] with t ht hmem
      exact hmem.2 (ht hmem.1)
    rw [ae_iff] at h
    have hset : {t : ℝ | ¬ t ∉ M₀} = M₀ := by ext t; simp
    rwa [hset] at h
  set M : Set ℝ := toMeasurable volume M₀
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable volume M₀
  have hM_null : volume M = 0 := by rw [measure_toMeasurable]; exact hM₀_null
  set P₀ : Set ℝ := (Ioo a b \ M) ∩ {t : ℝ | 0 < deriv F t}
  have hP₀_meas : MeasurableSet P₀ :=
    (measurableSet_Ioo.diff hM_meas).inter (measurable_deriv F measurableSet_Ioi)
  have hF_cont : ContinuousOn F (Icc a b) := by
    simpa [uIcc_of_le hab] using hFAC.continuousOn
  let F_cl (t : ℝ) : ℝ := F (max a (min b t))
  have hF_cl_cont : Continuous F_cl :=
    hF_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun t ↦
      ⟨le_max_left a _, max_le hab (min_le_left b t)⟩
  set S_bad : Set ℝ := P₀ ∩ F ⁻¹' N
  have hS_bad_meas : MeasurableSet S_bad := by
    have heq_bad : S_bad = P₀ ∩ F_cl ⁻¹' N := by
      ext t
      refine and_congr_right fun ht ↦ ?_
      have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht.1.1
      change F t ∈ N ↔ F (max a (min b t)) ∈ N
      rw [min_eq_right htIcc.2, max_eq_right htIcc.1]
    rw [heq_bad]
    exact hP₀_meas.inter (hF_cl_cont.measurable hN_meas)
  have hP₀_sub : P₀ ⊆ {t ∈ Ioo a b | DifferentiableAt ℝ F t ∧ 0 < deriv F t} := by
    intro t ⟨⟨htIoo, htM⟩, hpos⟩
    refine ⟨htIoo, ?_, hpos⟩
    by_contra hnd
    exact htM (subset_toMeasurable volume M₀ ⟨htIoo, hnd⟩)
  have hS_inj : InjOn F S_bad :=
    (injOn_pos_deriv_of_monotoneOn hFmono).mono (inter_subset_left.trans hP₀_sub)
  have hS_deriv : ∀ x ∈ S_bad, HasDerivWithinAt F (deriv F x) S_bad x :=
    fun x hx ↦ (hP₀_sub hx.1).2.1.hasDerivAt.hasDerivWithinAt
  have hS_null : volume S_bad = 0 := by
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      hS_bad_meas hS_deriv hS_inj (fun _ : ℝ ↦ (1 : ℝ))
    have himg_null : volume (F '' S_bad) = 0 :=
      measure_mono_null (image_subset_iff.mpr inter_subset_right) hN_null
    have hlhs : ∫ _ in F '' S_bad, (1 : ℝ) = 0 := by
      rw [setIntegral_const, Measure.real, himg_null, ENNReal.toReal_zero, zero_smul]
    rw [hlhs] at hjac
    simp only [smul_eq_mul, mul_one] at hjac
    have hint_F' : IntegrableOn (fun x ↦ |deriv F x|) S_bad volume := by
      have hint_Icc : IntegrableOn (deriv F) (Icc a b) volume :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hFAC.intervalIntegrable_deriv
      exact (hint_Icc.mono_set (inter_subset_left.trans
        (inter_subset_left.trans (sdiff_subset.trans Ioo_subset_Icc_self)))).norm
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x ↦ abs_nonneg (deriv F x)) hint_F').mp hjac.symm
    have hfalse : ∀ᵐ x ∂(volume.restrict S_bad), False := by
      filter_upwards [ae_restrict_mem hS_bad_meas, hae0] with x hx h0
      exact (abs_pos.mpr (hP₀_sub hx.1).2.2.ne').ne' h0
    simpa [ae_iff] using hfalse
  have hne_a : ∀ᵐ t ∂volume, t ≠ a := by simp [ae_iff, measure_singleton]
  have hne_b : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff, measure_singleton]
  have hnot_M : ∀ᵐ t ∂volume, t ∉ M := by
    rw [ae_iff]
    have hset : {t : ℝ | ¬ t ∉ M} = M := by ext t; simp
    rwa [hset]
  have hnot_S : ∀ᵐ t ∂volume, t ∉ S_bad := by
    rw [ae_iff]
    have hset : {t : ℝ | ¬ t ∉ S_bad} = S_bad := by ext t; simp
    rwa [hset]
  filter_upwards [hne_a, hne_b, hnot_M, hnot_S] with t hta htb htM htS htIcc
  have htIoo : t ∈ Ioo a b := ⟨lt_of_le_of_ne htIcc.1 hta.symm, lt_of_le_of_ne htIcc.2 htb⟩
  have hdiff_t : DifferentiableAt ℝ F t := by
    by_contra hnd
    exact htM (subset_toMeasurable volume M₀ ⟨htIoo, hnd⟩)
  have hderiv_nonneg : 0 ≤ deriv F t := by
    by_contra hneg
    push Not at hneg
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp
        ((tendsto_iff_norm_sub_tendsto_zero.mp
          (hasDerivAt_iff_tendsto_slope.mp hdiff_t.hasDerivAt)).eventually
            (Iio_mem_nhds (neg_pos.mpr hneg))))
    let s : ℝ := min b (t + δ / 2)
    have hs_gt : t < s := lt_min htIoo.2 (by linarith)
    have hs_dist : dist s t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      have : s ≤ t + δ / 2 := min_le_right _ _
      linarith
    have hsl := hδ hs_dist hs_gt.ne'
    rw [Real.norm_eq_abs, slope_def_field] at hsl
    have hq_neg : (F s - F t) / (s - t) < 0 := by linarith [(abs_lt.mp hsl).2]
    have hFs_lt : F s < F t := by
      by_contra hge
      push Not at hge
      have hnn : 0 ≤ (F s - F t) / (s - t) :=
        div_nonneg (sub_nonneg.mpr hge) (sub_pos.mpr hs_gt).le
      linarith
    have hsIcc : s ∈ Icc a b := ⟨htIcc.1.trans hs_gt.le, min_le_left _ _⟩
    exact lt_irrefl _ (hFs_lt.trans_le (hFmono htIcc hsIcc hs_gt.le))
  rcases hderiv_nonneg.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_smul, hasCurvePansuDerivWithinAt_def]
    have hhd0 : HasDerivWithinAt F 0 (Icc a b) t :=
      hzero ▸ hdiff_t.hasDerivAt.hasDerivWithinAt
    have hlimF : Tendsto (fun s ↦ (K : ℝ) * (|F s - F t| / |s - t|))
        (𝓝[Icc a b \ {t}] t) (𝓝 0) := by
      have hsl := tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivWithinAt_iff_tendsto_slope.mp hhd0)
      have hsl' : Tendsto (fun s ↦ |F s - F t| / |s - t|) (𝓝[Icc a b \ {t}] t) (𝓝 0) :=
        hsl.congr fun s ↦ by rw [sub_zero, slope_def_field, Real.norm_eq_abs, abs_div]
      simpa using hsl'.const_mul (K : ℝ)
    refine squeeze_zero' ?_ ?_ hlimF
    · filter_upwards [self_mem_nhdsWithin] with s _
      exact div_nonneg dist_nonneg (abs_nonneg _)
    · filter_upwards [self_mem_nhdsWithin] with s ⟨hsIcc, _⟩
      rw [smul_zero, CarnotGroup.horizontalEmbed_zero, hγ hsIcc, hγ htIcc, Function.comp_apply,
        Function.comp_apply, ← CarnotGroup.dist_mul_left (φ (F t)), mul_inv_cancel_left, mul_one,
        ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      simpa [Real.dist_eq] using hφ.dist_le_mul (F s) (hFmaps hsIcc) (F t) (hFmaps htIcc)
  · have htP₀ : t ∈ P₀ := ⟨⟨htIoo, htM⟩, hpos⟩
    have ht_notN : F t ∉ N := fun hFN ↦ htS ⟨htP₀, hFN⟩
    have ht_notD₀ : F t ∉ D₀ := fun hFD ↦ ht_notN (subset_toMeasurable volume D₀ hFD)
    have hpansu_φ : HasCurvePansuDerivWithinAt φ (deriv (CarnotGroup.piOne ∘ φ) (F t))
        (Icc 0 T) (F t) := by
      by_contra hnp
      exact ht_notD₀ ⟨hFmaps htIcc, hnp⟩
    set v := deriv (CarnotGroup.piOne ∘ φ) (F t)
    rw [hasCurvePansuDerivWithinAt_def]
    have hhdF : HasDerivWithinAt F (deriv F t) (Icc a b) t := hdiff_t.hasDerivAt.hasDerivWithinAt
    have hne_F : ∀ᶠ s in 𝓝[Icc a b \ {t}] t, F s ≠ F t := by
      have hsl := tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivWithinAt_iff_tendsto_slope.mp hhdF)
      filter_upwards [hsl.eventually (Iio_mem_nhds (half_pos hpos)),
        self_mem_nhdsWithin] with s hs ⟨_, hst⟩ hFeq
      rw [Real.norm_eq_abs, slope_def_field, hFeq, sub_self, zero_div, zero_sub,
        abs_neg, abs_of_pos hpos] at hs
      linarith
    have hmap_F : Tendsto F (𝓝[Icc a b \ {t}] t) (𝓝[Icc 0 T \ {F t}] (F t)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hF_cont t htIcc).mono sdiff_subset, ?_⟩
      filter_upwards [self_mem_nhdsWithin, hne_F] with s ⟨hsIcc, _⟩ hFs
      exact ⟨hFmaps hsIcc, hFs⟩
    have hterm1 : Tendsto
        (fun s ↦ (dist ((φ (F t))⁻¹ * φ (F s))
          (CarnotGroup.horizontalEmbed ((F s - F t) • v)) / |F s - F t|) *
          (|F s - F t| / |s - t|))
        (𝓝[Icc a b \ {t}] t) (𝓝 0) := by
      have hp1 : Tendsto (fun u ↦ dist ((φ (F t))⁻¹ * φ u)
          (CarnotGroup.horizontalEmbed ((u - F t) • v)) / |u - F t|)
          (𝓝[Icc 0 T \ {F t}] (F t)) (𝓝 0) := hpansu_φ
      have hp_comp := hp1.comp hmap_F
      have hslF : Tendsto (fun s ↦ |F s - F t| / |s - t|)
          (𝓝[Icc a b \ {t}] t) (𝓝 |deriv F t|) := by
        have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hhdF).norm
        exact hsl.congr fun s ↦ by rw [slope_def_field, Real.norm_eq_abs, abs_div]
      simpa using hp_comp.mul hslF
    have hterm2 : Tendsto
        (fun s ↦ (|F s - F t - (s - t) * deriv F t| / |s - t|) * ‖v‖)
        (𝓝[Icc a b \ {t}] t) (𝓝 0) := by
      have hsl := tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivWithinAt_iff_tendsto_slope.mp hhdF)
      have hsl' : Tendsto (fun s ↦ |F s - F t - (s - t) * deriv F t| / |s - t|)
          (𝓝[Icc a b \ {t}] t) (𝓝 0) := by
        refine hsl.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s ⟨_, hst⟩
        have hsub : s - t ≠ 0 := sub_ne_zero.mpr hst
        have halg : slope F t s - deriv F t = (F s - F t - (s - t) * deriv F t) / (s - t) := by
          rw [slope_def_field]; field_simp [hsub]
        rw [Real.norm_eq_abs, halg, abs_div]
      simpa using hsl'.mul_const ‖v‖
    refine squeeze_zero' ?_ ?_ (by simpa using hterm1.add hterm2)
    · filter_upwards [self_mem_nhdsWithin] with s _
      exact div_nonneg dist_nonneg (abs_nonneg _)
    · filter_upwards [self_mem_nhdsWithin, hne_F] with s ⟨hsIcc, _⟩ hFs
      have hFdiff_ne : |F s - F t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hFs)
      rw [hγ hsIcc, hγ htIcc, Function.comp_apply, Function.comp_apply, smul_smul]
      have htri : dist ((φ (F t))⁻¹ * φ (F s))
            (CarnotGroup.horizontalEmbed (((s - t) * deriv F t) • v)) ≤
          dist ((φ (F t))⁻¹ * φ (F s)) (CarnotGroup.horizontalEmbed ((F s - F t) • v)) +
            dist (CarnotGroup.horizontalEmbed ((F s - F t) • v))
              (CarnotGroup.horizontalEmbed (((s - t) * deriv F t) • v)) :=
        dist_triangle _ _ _
      have hray : dist (CarnotGroup.horizontalEmbed ((F s - F t) • v))
            (CarnotGroup.horizontalEmbed (((s - t) * deriv F t) • v)) =
          |F s - F t - (s - t) * deriv F t| * ‖v‖ := by
        rw [dist_horizontalEmbed_smul, abs_sub_comm]
      calc dist ((φ (F t))⁻¹ * φ (F s))
              (CarnotGroup.horizontalEmbed (((s - t) * deriv F t) • v)) / |s - t|
        _ ≤ (dist ((φ (F t))⁻¹ * φ (F s)) (CarnotGroup.horizontalEmbed ((F s - F t) • v)) +
              |F s - F t - (s - t) * deriv F t| * ‖v‖) / |s - t| := by
            rw [← hray]; exact div_le_div_of_nonneg_right htri (abs_nonneg _)
        _ = (dist ((φ (F t))⁻¹ * φ (F s)) (CarnotGroup.horizontalEmbed ((F s - F t) • v)) /
              |F s - F t|) * (|F s - F t| / |s - t|) +
            (|F s - F t - (s - t) * deriv F t| / |s - t|) * ‖v‖ := by
            rw [add_div, div_mul_div_cancel₀ hFdiff_ne, mul_div_right_comm]

/-! ### 3. Lusin + Egorov Compact Whitney-Data Extraction -/

private theorem lowerSemicontinuous_indicator_open_of_nonneg {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) {h : X → ℝ} (hh_cont : ContinuousOn h U)
    (hh_nn : ∀ x ∈ U, 0 ≤ h x) :
    LowerSemicontinuous (U.indicator h) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  by_cases hy : y < 0
  · have huniv : U.indicator h ⁻¹' Ioi y = Set.univ := by
      ext x; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]; exact hy.trans_le (hh_nn x hx)
      · rw [indicator_of_notMem hx]; exact hy
    rw [huniv]; exact isOpen_univ
  · push Not at hy
    have heq : U.indicator h ⁻¹' Ioi y = U ∩ h ⁻¹' Ioi y := by
      ext x; simp only [mem_preimage, mem_Ioi, mem_inter_iff]
      by_cases hx : x ∈ U
      · simp [hx]
      · simp [hx, not_lt.mpr hy]
    rw [heq]
    exact hh_cont.isOpen_inter_preimage hU isOpen_Ioi

private theorem measure_le_sdiff_add {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A B : Set X) : μ A ≤ μ (A \ B) + μ B :=
  (measure_mono fun x hx ↦ by by_cases h : x ∈ B; exacts [Or.inr h, Or.inl ⟨hx, h⟩]).trans
    (measure_union_le _ _)

/-- **Lusin + Egorov compact Whitney-data lemma**: given a curve `γ : ℝ → G` continuous on
`Icc a b`, a measurable set `S ⊆ Icc a b` of positive measure, a map `X : ℝ → 𝔤_1` strongly
measurable a.e. on `S` such that `HasCurvePansuDerivWithinAt γ (X t) (Icc a b) t` holds for almost
every `t ∈ S`, and `δ > 0`, there exists a compact subset `K ⊆ S` with
`volume (S \ K) < ENNReal.ofReal δ`, `ContinuousOn X K`, and
`Tendsto (whitneyRemainder K γ X) (𝓝[>] 0) (𝓝 0)`. -/
theorem exists_compact_whitneyData_of_ae_hasCurvePansuDeriv
    {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {a b : ℝ} {γ : ℝ → G} (hγ_cont : ContinuousOn γ (Icc a b))
    {S : Set ℝ} (hS_sub : S ⊆ Icc a b) (hS_meas : MeasurableSet S) (hS_pos : 0 < volume S)
    {X : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))}
    (hX_meas : AEStronglyMeasurable X volume)
    (hX_pansu : ∀ᵐ t ∂volume, t ∈ S → HasCurvePansuDerivWithinAt γ (X t) (Icc a b) t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K ⊆ S, IsCompact K ∧ 0 < volume K ∧ volume (S \ K) < ENNReal.ofReal δ ∧
      ContinuousOn X K ∧ Tendsto (whitneyRemainder K γ X) (𝓝[>] 0) (𝓝 0) := by
  have hS_lt_top : volume S < ⊤ :=
    (measure_mono hS_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hS_ne_top : volume S ≠ ⊤ := hS_lt_top.ne
  have hS_toReal_pos : 0 < (volume S).toReal := ENNReal.toReal_pos hS_pos.ne' hS_ne_top
  let δ₀ : ℝ := min δ ((volume S).toReal / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ (half_pos hS_toReal_pos)
  obtain ⟨K₁, hK₁_sub, hK₁_closed, hK₁_diff, hX_K₁⟩ :=
    hX_meas.exists_isClosed_measure_sdiff_lt_continuousOn hS_meas.nullMeasurableSet hS_ne_top
      (ENNReal.ofReal_pos.mpr (half_pos hδ₀_pos)).ne'
  have hK₁_meas : MeasurableSet K₁ := hK₁_closed.measurableSet
  have hK₁_Icc : K₁ ⊆ Icc a b := hK₁_sub.trans hS_sub
  have hK₁_ne_top : volume K₁ ≠ ⊤ := ne_top_of_le_ne_top hS_ne_top (measure_mono hK₁_sub)
  have hK₁_pos : 0 < volume K₁ := by
    by_contra hle0
    have h0 : volume K₁ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle0)
    have hS_le : volume S ≤ volume (S \ K₁) + volume K₁ := measure_le_sdiff_add volume S K₁
    rw [h0, add_zero] at hS_le
    have hlt_half : volume S < ENNReal.ofReal (δ₀ / 2) := hS_le.trans_lt hK₁_diff
    have hle_half : δ₀ / 2 < (volume S).toReal := by
      have : δ₀ ≤ (volume S).toReal / 2 := min_le_right _ _
      linarith
    have hle_enn : ENNReal.ofReal (δ₀ / 2) < volume S := by
      rw [← ENNReal.ofReal_toReal hS_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hS_toReal_pos).mpr hle_half
    exact lt_irrefl _ (hlt_half.trans hle_enn)
  have hK₁_nonempty : K₁.Nonempty := nonempty_of_measure_ne_zero hK₁_pos.ne'
  have : Nonempty K₁ := hK₁_nonempty.to_subtype
  have hγ_K₁ : ContinuousOn γ K₁ := hγ_cont.mono hK₁_Icc
  let U (k : ℕ) (t : K₁) : Set K₁ :=
    {τ : K₁ | 0 < |τ.1 - t.1| ∧ |τ.1 - t.1| < ((k : ℝ) + 1)⁻¹}
  let q (t : K₁) (τ : K₁) : ℝ :=
    min (dist (γ t.1) (γ τ.1 * CarnotGroup.horizontalEmbed ((t.1 - τ.1) • X τ.1)) / |τ.1 - t.1|) 1
  let g (k : ℕ) (τ : K₁) : ℝ := ⨆ t : K₁, (U k t).indicator (q t) τ
  have hbdd_g (k : ℕ) (τ : K₁) : BddAbove (range fun t : K₁ ↦ (U k t).indicator (q t) τ) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    by_cases hmem : τ ∈ U k t
    · rw [indicator_of_mem hmem]; exact min_le_right _ 1
    · rw [indicator_of_notMem hmem]; exact zero_le_one
  have hlsc_g (k : ℕ) : LowerSemicontinuous (g k) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    have heq : g k ⁻¹' Ioi y = ⋃ t : K₁, (U k t).indicator (q t) ⁻¹' Ioi y := by
      ext τ; simp only [mem_preimage, mem_Ioi, mem_iUnion, g]
      exact lt_ciSup_iff (hbdd_g k τ)
    rw [heq]
    refine isOpen_iUnion fun t ↦ ?_
    have hU_open : IsOpen (U k t) :=
      isOpen_Ioo.preimage (continuous_abs.comp (continuous_subtype_val.sub continuous_const))
    have hq_cont : ContinuousOn (q t) (U k t) := by
      have hγ_sub : Continuous (fun τ : K₁ ↦ γ τ.1) := hγ_K₁.comp_continuous continuous_subtype_val
        fun τ ↦ τ.2
      have hX_sub : Continuous (fun τ : K₁ ↦ X τ.1) := hX_K₁.comp_continuous continuous_subtype_val
        fun τ ↦ τ.2
      have hnum : Continuous (fun τ : K₁ ↦
          dist (γ t.1) (γ τ.1 * CarnotGroup.horizontalEmbed ((t.1 - τ.1) • X τ.1))) :=
        continuous_const.dist (hγ_sub.mul (CarnotGroup.continuous_horizontalEmbed.comp
          ((continuous_const.sub continuous_subtype_val).smul hX_sub)))
      have hden : Continuous (fun τ : K₁ ↦ |τ.1 - t.1|) :=
        continuous_abs.comp (continuous_subtype_val.sub continuous_const)
      exact continuous_min.comp_continuousOn ((hnum.continuousOn.div hden.continuousOn
        (fun τ (hτ : τ ∈ U k t) ↦ hτ.1.ne')).prodMk continuousOn_const)
    have hq_nn : ∀ τ ∈ U k t, 0 ≤ q t τ :=
      fun τ _ ↦ le_min (div_nonneg dist_nonneg (abs_nonneg _)) zero_le_one
    exact lowerSemicontinuous_iff_isOpen_preimage.mp
      (lowerSemicontinuous_indicator_open_of_nonneg hU_open hq_cont hq_nn) y
  classical
  let f (k : ℕ) (x : ℝ) : ℝ :=
    if hx : x ∈ K₁ then g k ⟨x, hx⟩ else 0
  have hf_meas : ∀ k, StronglyMeasurable (f k) := fun k ↦ by
    refine Measurable.stronglyMeasurable ?_
    have hgk_meas : Measurable (g k) := (hlsc_g k).measurable
    intro s hs
    by_cases h0 : (0 : ℝ) ∈ s
    · have hpre : f k ⁻¹' s = (Subtype.val '' (g k ⁻¹' s)) ∪ K₁ᶜ := by
        ext x; by_cases hx : x ∈ K₁
        · simp only [mem_preimage, f, hx, ↓reduceDIte, mem_union, mem_image, mem_compl_iff,
            not_true_eq_false, or_false]
          exact ⟨fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩, by rintro ⟨⟨_, _⟩, h, rfl⟩; exact h⟩
        · simp only [mem_preimage, f, hx, ↓reduceDIte, h0, mem_union, mem_compl_iff,
            not_false_eq_true, or_true]
      rw [hpre]
      exact (hK₁_meas.subtype_image (hgk_meas hs)).union hK₁_meas.compl
    · have hpre : f k ⁻¹' s = Subtype.val '' (g k ⁻¹' s) := by
        ext x; by_cases hx : x ∈ K₁
        · simp only [mem_preimage, f, hx, ↓reduceDIte, mem_image]
          exact ⟨fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩, by rintro ⟨⟨_, _⟩, h, rfl⟩; exact h⟩
        · simp only [mem_preimage, f, hx, ↓reduceDIte, h0, mem_image, false_iff]
          rintro ⟨⟨_, hx'⟩, _, rfl⟩
          exact hx hx'
      rw [hpre]
      exact hK₁_meas.subtype_image (hgk_meas hs)
  have hf_tendsto : ∀ᵐ x ∂volume, x ∈ K₁ → Tendsto (fun k ↦ f k x) atTop (𝓝 0) := by
    filter_upwards [hX_pansu] with x hx hxK₁
    have hp := (hx (hK₁_sub hxK₁)).mono_left
      (nhdsWithin_mono x (sdiff_subset_sdiff_left hK₁_Icc))
    rw [Metric.tendsto_nhds] at hp ⊢
    intro ε hε
    obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hp (ε / 2) (half_pos hε)))
    obtain ⟨N, hN⟩ := exists_nat_gt η₀⁻¹
    rw [eventually_atTop]
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk_lt : ((k : ℝ) + 1)⁻¹ < η₀ := by
      have hpos_k : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [inv_lt_comm₀ hpos_k hη₀_pos]
      have hkN : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      linarith
    have hfk_nn : 0 ≤ f k x := by
      simp only [f, hxK₁, ↓reduceDIte]
      obtain ⟨t₀⟩ := ‹Nonempty K₁›
      have h0 : 0 ≤ (U k t₀).indicator (q t₀) ⟨x, hxK₁⟩ := by
        by_cases hm : (⟨x, hxK₁⟩ : K₁) ∈ U k t₀
        · rw [indicator_of_mem hm]; exact le_min (div_nonneg dist_nonneg (abs_nonneg _)) zero_le_one
        · rw [indicator_of_notMem hm]
      exact h0.trans (le_ciSup (hbdd_g k ⟨x, hxK₁⟩) t₀)
    have hfk_le : f k x ≤ ε / 2 := by
      simp only [f, hxK₁, ↓reduceDIte]
      refine ciSup_le fun t ↦ ?_
      by_cases hm : (⟨x, hxK₁⟩ : K₁) ∈ U k t
      · rw [indicator_of_mem hm]
        have hdist_tx : dist t.1 x < η₀ := by
          rw [Real.dist_eq, abs_sub_comm]; exact hm.2.trans hk_lt
        have hp_t := hη₀ hdist_tx ⟨t.2, fun (heq : t.1 = x) ↦ hm.1.ne' (by simp [heq])⟩
        have hq_eq :
            dist (γ t.1) (γ x * CarnotGroup.horizontalEmbed ((t.1 - x) • X x)) / |x - t.1| =
              dist ((γ x)⁻¹ * γ t.1) (CarnotGroup.horizontalEmbed ((t.1 - x) • X x)) /
                |t.1 - x| := by
          rw [← CarnotGroup.dist_mul_left (γ x) ((γ x)⁻¹ * γ t.1), mul_inv_cancel_left,
            abs_sub_comm]
        have hnn_q : 0 ≤ dist ((γ x)⁻¹ * γ t.1)
            (CarnotGroup.horizontalEmbed ((t.1 - x) • X x)) / |t.1 - x| :=
          div_nonneg dist_nonneg (abs_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_q] at hp_t
        exact (min_le_left _ 1).trans (hq_eq.trans_lt hp_t).le
      · rw [indicator_of_notMem hm]; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hfk_nn]
    exact hfk_le.trans_lt (half_lt_self hε)
  obtain ⟨E, hE_sub, hE_meas, hE_vol, hE_unif⟩ :=
    MeasureTheory.tendstoUniformlyOn_of_ae_tendsto hf_meas stronglyMeasurable_const hK₁_meas
      hK₁_ne_top hf_tendsto (ENNReal.ofReal_pos.mpr (by positivity : 0 < δ₀ / 8))
  have hKE_meas : MeasurableSet (K₁ \ E) := hK₁_meas.diff hE_meas
  have hKE_ne_top : volume (K₁ \ E) ≠ ⊤ :=
    ne_top_of_le_ne_top hK₁_ne_top (measure_mono sdiff_subset)
  obtain ⟨K, hK_sub_KE, hK_closed, hK_diff⟩ :=
    hKE_meas.exists_isClosed_sdiff_lt hKE_ne_top
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < δ₀ / 8)).ne'
  have hK_sub_K₁ : K ⊆ K₁ := hK_sub_KE.trans sdiff_subset
  have hK_sub_S : K ⊆ S := hK_sub_K₁.trans hK₁_sub
  have hK_compact : IsCompact K :=
    isCompact_Icc.of_isClosed_subset hK_closed (hK_sub_K₁.trans hK₁_Icc)
  have hSK_lt_δ₀ : volume (S \ K) < ENNReal.ofReal δ₀ := by
    have hcov : S \ K ⊆ (S \ K₁) ∪ E ∪ ((K₁ \ E) \ K) := by
      intro x ⟨hxS, hxK⟩
      by_cases hxK₁ : x ∈ K₁
      · by_cases hxE : x ∈ E
        · exact Or.inl (Or.inr hxE)
        · exact Or.inr ⟨⟨hxK₁, hxE⟩, hxK⟩
      · exact Or.inl (Or.inl ⟨hxS, hxK₁⟩)
    calc volume (S \ K)
      _ ≤ volume ((S \ K₁) ∪ E ∪ ((K₁ \ E) \ K)) := measure_mono hcov
      _ ≤ volume (S \ K₁) + volume E + volume ((K₁ \ E) \ K) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ < ENNReal.ofReal (δ₀ / 2) + ENNReal.ofReal (δ₀ / 4) + ENNReal.ofReal (δ₀ / 8) := by
          have hE_lt : volume E < ENNReal.ofReal (δ₀ / 4) :=
            hE_vol.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
          exact ENNReal.add_lt_add (ENNReal.add_lt_add hK₁_diff hE_lt) hK_diff
      _ = ENNReal.ofReal (7 * δ₀ / 8) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ < ENNReal.ofReal δ₀ := (ENNReal.ofReal_lt_ofReal_iff hδ₀_pos).mpr (by linarith)
  have hK_pos : 0 < volume K := by
    by_contra hle0
    have h0 : volume K = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle0)
    have hS_le : volume S ≤ volume (S \ K) + volume K := measure_le_sdiff_add volume S K
    rw [h0, add_zero] at hS_le
    have hlt_δ₀ : volume S < ENNReal.ofReal δ₀ := hS_le.trans_lt hSK_lt_δ₀
    have hle_enn : ENNReal.ofReal δ₀ < volume S := by
      rw [← ENNReal.ofReal_toReal hS_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hS_toReal_pos).mpr
        ((min_le_right _ _).trans_lt (half_lt_self hS_toReal_pos))
    exact lt_irrefl _ (hlt_δ₀.trans hle_enn)
  refine ⟨K, hK_sub_S, hK_compact, hK_pos,
    hSK_lt_δ₀.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)),
    hX_K₁.mono hK_sub_K₁, ?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε_enn hε_enn
  let r : ℝ := if ε_enn = ⊤ then 1 / 2 else min (ε_enn.toReal / 2) (1 / 2)
  have hr_pos : 0 < r := by
    by_cases htop : ε_enn = ⊤
    · simp [r, htop]
    · simp only [r, htop, ↓reduceIte]
      exact lt_min (half_pos (ENNReal.toReal_pos hε_enn.ne' htop)) (by norm_num)
  have hr_lt_one : r < 1 := by
    by_cases htop : ε_enn = ⊤
    · simp [r, htop]; norm_num
    · simp only [r, htop, ↓reduceIte]
      exact (min_le_right _ _).trans_lt (by norm_num)
  have hr_le_enn : ENNReal.ofReal r ≤ ε_enn := by
    by_cases htop : ε_enn = ⊤
    · subst htop; exact le_top
    · simp only [r, htop, ↓reduceIte]
      calc ENNReal.ofReal (min (ε_enn.toReal / 2) (1 / 2))
        _ ≤ ENNReal.ofReal (ε_enn.toReal / 2) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ ≤ ENNReal.ofReal ε_enn.toReal :=
            ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
        _ = ε_enn := ENNReal.ofReal_toReal htop
  obtain ⟨k, hk_unif⟩ := (Metric.tendstoUniformlyOn_iff.mp hE_unif r hr_pos).exists
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)] with η hη
  refine (iSup₂_le fun τ hτK ↦ iSup₂_le fun t htK ↦ iSup_le fun h_int ↦ ?_).trans hr_le_enn
  have hτ_KE : τ ∈ K₁ \ E := hK_sub_KE hτK
  have hfk_lt : dist (0 : ℝ) (f k τ) < r := hk_unif τ hτ_KE
  rw [Real.dist_eq, zero_sub, abs_neg] at hfk_lt
  have hτK₁ : τ ∈ K₁ := hK_sub_K₁ hτK
  have htK₁ : t ∈ K₁ := hK_sub_K₁ htK
  have hmem_U : (⟨τ, hτK₁⟩ : K₁) ∈ U k ⟨t, htK₁⟩ := ⟨h_int.1, h_int.2.trans hη.2⟩
  have hq_le_fk : q ⟨t, htK₁⟩ ⟨τ, hτK₁⟩ ≤ f k τ := by
    simp only [f, hτK₁, ↓reduceDIte]
    have hind : q ⟨t, htK₁⟩ ⟨τ, hτK₁⟩ = (U k ⟨t, htK₁⟩).indicator (q ⟨t, htK₁⟩) ⟨τ, hτK₁⟩ :=
      (indicator_of_mem hmem_U (q ⟨t, htK₁⟩)).symm
    rw [hind]
    exact le_ciSup (hbdd_g k ⟨τ, hτK₁⟩) ⟨t, htK₁⟩
  have hq_lt_r : q ⟨t, htK₁⟩ ⟨τ, hτK₁⟩ < r :=
    (hq_le_fk.trans (le_abs_self _)).trans_lt hfk_lt
  have hquot_lt_one :
      dist (γ t) (γ τ * CarnotGroup.horizontalEmbed ((t - τ) • X τ)) / |τ - t| < 1 := by
    by_contra hge1
    push Not at hge1
    have hq1 : q ⟨t, htK₁⟩ ⟨τ, hτK₁⟩ = 1 := min_eq_right hge1
    linarith
  have hquot_le_r :
      dist (γ t) (γ τ * CarnotGroup.horizontalEmbed ((t - τ) • X τ)) / |τ - t| ≤ r := by
    have hq_eq : q ⟨t, htK₁⟩ ⟨τ, hτK₁⟩ =
        dist (γ t) (γ τ * CarnotGroup.horizontalEmbed ((t - τ) • X τ)) / |τ - t| :=
      min_eq_left hquot_lt_one.le
    exact (hq_eq ▸ hq_lt_r).le
  exact ENNReal.ofReal_le_ofReal hquot_le_r

/-! ### 4. Pliability of Euclidean Carnot Groups -/

/-- Every horizontal vector in an abelian Euclidean Carnot group
`Multiplicative (EuclideanSpace ℝ (Fin n))` (`1 ≤ n`) is pliable (cubic Hermite interpolation). -/
theorem isPliableVector_euclideanSpace {n : ℕ} [Fact (1 ≤ n)] (Y : EuclideanSpace ℝ (Fin n)) :
    IsPliableVector (G := Multiplicative (EuclideanSpace ℝ (Fin n))) Y := by
  rw [isPliableVector_iff_forall_pos]
  intro ε hε
  refine ⟨ε / 18, by positivity, fun z Z hZ hz ↦ ?_⟩
  let zE : EuclideanSpace ℝ (Fin n) := Multiplicative.toAdd z
  have hz_norm : ‖zE - Y‖ < ε / 18 := by
    have hdist : dist z (CarnotGroup.horizontalEmbed Y) = ‖zE - Y‖ := by
      change dist zE Y = ‖zE - Y‖
      exact dist_eq_norm zE Y
    rwa [← hdist]
  let A : EuclideanSpace ℝ (Fin n) := (3 : ℝ) • (zE - Y) - (Z - Y)
  let B : EuclideanSpace ℝ (Fin n) := (Z - Y) - (2 : ℝ) • (zE - Y)
  let p : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ t • Y + t ^ 2 • A + t ^ 3 • B
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Y + (2 * t) • A + (3 * t ^ 2) • B
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (v t) t := fun t ↦ by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
    have hpi : HasDerivAt (fun s : ℝ ↦ fun i : Fin n ↦
        s * Y i + s ^ 2 * A i + s ^ 3 * B i)
        (fun i : Fin n ↦ Y i + (2 * t) * A i + (3 * t ^ 2) * B i) t := by
      rw [hasDerivAt_pi]
      intro i
      have h1 : HasDerivAt (fun s : ℝ ↦ s * Y i) (1 * Y i) t := (hasDerivAt_id t).mul_const (Y i)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * A i) ((2 * t ^ (2 - 1)) * A i) t :=
        (hasDerivAt_pow 2 t).mul_const (A i)
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 * B i) ((3 * t ^ (3 - 1)) * B i) t :=
        (hasDerivAt_pow 3 t).mul_const (B i)
      exact ((h1.add h2).add h3).congr_deriv (by ring)
    have he := e.hasFDerivAt.comp_hasDerivAt t hpi
    exact (he.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      ext i; simp [p, e])).congr_deriv (by ext i; simp [v, e])
  have hv_cont : Continuous v := by fun_prop
  have hp_cont : Continuous p := Differentiable.continuous fun t ↦ (hp_deriv t).differentiableAt
  let γ : C1HorizontalCurve (Multiplicative (EuclideanSpace ℝ (Fin n))) 0 1 :=
    { toContinuousMap := ⟨fun t ↦ Multiplicative.ofAdd (p t.1),
        continuous_ofAdd.comp (hp_cont.comp continuous_subtype_val)⟩
      deriv := ⟨fun t ↦ v t.1, hv_cont.comp continuous_subtype_val⟩
      hasPansuDeriv' := fun _ t ↦ by
        rw [hasCurvePansuDerivWithinAt_def]
        have hhd := (hp_deriv t.1).hasDerivWithinAt (s := Icc 0 1)
        have hsl := tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivWithinAt_iff_tendsto_slope.mp hhd)
        refine hsl.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s ⟨hs, hst⟩
        have hsub : s - t.1 ≠ 0 := sub_ne_zero.mpr hst
        have hcl_t : max 0 (min 1 t.1) = t.1 := by rw [min_eq_right t.2.2, max_eq_right t.2.1]
        have hcl_s : max 0 (min 1 s) = s := by rw [min_eq_right hs.2, max_eq_right hs.1]
        dsimp only [ContinuousMap.coe_mk]
        simp only [hcl_t, hcl_s]
        have hd_eq : dist ((Multiplicative.ofAdd (p t.1))⁻¹ * Multiplicative.ofAdd (p s))
            (CarnotGroup.horizontalEmbed ((s - t.1) • v t.1)) =
            ‖p s - p t.1 - (s - t.1) • v t.1‖ := by
          change dist (-p t.1 + p s) ((s - t.1) • v t.1) = _
          rw [dist_eq_norm, neg_add_eq_sub]
        rw [hd_eq, slope_def_module, div_eq_inv_mul, ← Real.norm_eq_abs, ← norm_inv,
          ← norm_smul, smul_sub, smul_sub, smul_sub, inv_smul_smul₀ hsub] }
  refine ⟨γ, ⟨?_, ?_⟩, fun t ↦ ?_⟩
  · refine Prod.ext ?_ ?_
    · apply Multiplicative.toAdd.injective
      change p 0 = 0
      simp [p]
    · change v 0 = Y
      simp [v]
  · refine Prod.ext ?_ ?_
    · apply Multiplicative.toAdd.injective
      change p 1 = zE
      dsimp [p, A, B]
      module
    · change v 1 = Z
      dsimp [v, A, B]
      module
  · change ‖v t.1 - Y‖ < ε
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : t.1 ≤ 1 := t.2.2
    have h2t : |2 * t.1| ≤ 2 := by rw [abs_of_nonneg (by positivity)]; linarith
    have h3t2 : |3 * t.1 ^ 2| ≤ 3 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    have hA_norm : ‖A‖ ≤ 3 * ‖zE - Y‖ + ‖Z - Y‖ := by
      dsimp [A]
      calc ‖(3 : ℝ) • (zE - Y) - (Z - Y)‖
        _ ≤ ‖(3 : ℝ) • (zE - Y)‖ + ‖Z - Y‖ := norm_sub_le _ _
        _ = 3 * ‖zE - Y‖ + ‖Z - Y‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hB_norm : ‖B‖ ≤ ‖Z - Y‖ + 2 * ‖zE - Y‖ := by
      dsimp [B]
      calc ‖(Z - Y) - (2 : ℝ) • (zE - Y)‖
        _ ≤ ‖Z - Y‖ + ‖(2 : ℝ) • (zE - Y)‖ := norm_sub_le _ _
        _ = ‖Z - Y‖ + 2 * ‖zE - Y‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hv_sub : v t.1 - Y = (2 * t.1) • A + (3 * t.1 ^ 2) • B := by dsimp [v]; abel
    rw [hv_sub]
    calc ‖(2 * t.1) • A + (3 * t.1 ^ 2) • B‖
      _ ≤ ‖(2 * t.1) • A‖ + ‖(3 * t.1 ^ 2) • B‖ := norm_add_le _ _
      _ = |2 * t.1| * ‖A‖ + |3 * t.1 ^ 2| * ‖B‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2 * ‖A‖ + 3 * ‖B‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h2t (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h3t2 (norm_nonneg _))
      _ ≤ 2 * (3 * ‖zE - Y‖ + ‖Z - Y‖) + 3 * (‖Z - Y‖ + 2 * ‖zE - Y‖) := by linarith
      _ = 12 * ‖zE - Y‖ + 5 * ‖Z - Y‖ := by ring
      _ < 12 * (ε / 18) + 5 * (ε / 18) := by linarith
      _ < ε := by linarith

/-- Every Euclidean Carnot group `Multiplicative (EuclideanSpace ℝ (Fin n))` (`1 ≤ n`) is
pliable. -/
theorem isPliableGroup_euclideanSpace (n : ℕ) [Fact (1 ≤ n)] :
    IsPliableGroup (Multiplicative (EuclideanSpace ℝ (Fin n))) :=
  fun Y ↦ isPliableVector_euclideanSpace Y

end Papers.arxiv_2505_14678
