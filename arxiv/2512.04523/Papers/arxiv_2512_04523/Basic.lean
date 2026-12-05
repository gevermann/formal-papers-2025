module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Thomas Madden, Yang Zheng,
   "An accelerated proximal bundle method for convex optimization", arXiv:2512.04523 (v2),
   https://arxiv.org/abs/2512.04523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04523.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Foundations for Accelerated Proximal Bundle Methods

Core variational characterizations, proximal subproblem optimality equivalences, bundle model
constructions, and concrete two-cut finite-memory bundle models from Section 2 of Feng-Yi Liao,
Thomas Madden, and Yang Zheng, *An accelerated proximal bundle method for convex optimization*
(`arXiv:2512.04523v2`).

## Main declarations

* `Papers.«arxiv-2512.04523».mem_optSet_iff`,
  `Papers.«arxiv-2512.04523».eq_optVal_of_mem_optSet`,
  `Papers.«arxiv-2512.04523».optVal_le_of_mem_optSet`,
  `Papers.«arxiv-2512.04523».satisfiesDescentTest_iff_sub_le`:
  characterizations of global minimizers, optimal values, and the sufficient-decrease criterion.
* `Papers.«arxiv-2512.04523».mem_realSubdiff_iff`,
  `Papers.«arxiv-2512.04523».mem_realEpsSubdiff_iff`,
  `Papers.«arxiv-2512.04523».mem_realSubdiff_iff_eq_grad_of_hasLipschitzGrad`:
  subdifferential and $\varepsilon$-subdifferential characterizations.
* `Papers.«arxiv-2512.04523».isProxSubproblemMinimizer_iff_mem_realSubdiff`,
  `Papers.«arxiv-2512.04523».isProxSubproblemMinimizer_iff_exists_subgrad_step`,
  `Papers.«arxiv-2512.04523».prox_subproblem_quad_growth`,
  `Papers.«arxiv-2512.04523».IsProxSubproblemMinimizer.unique`:
  proximal subproblem optimality, implicit subgradient step equivalence, strong quadratic growth,
  and uniqueness.
* `Papers.«arxiv-2512.04523».twoCutModelMin`,
  `Papers.«arxiv-2512.04523».isProxSubproblemMinimizer_twoCutModelMin`,
  `Papers.«arxiv-2512.04523».isBundleModelSeq_twoCutModel`,
  `Papers.«arxiv-2512.04523».exists_isBundleModelSeq_extension`,
  `Papers.«arxiv-2512.04523».exists_bundleModelSeq_of_hasLipschitzGrad`,
  `Papers.«arxiv-2512.04523».exists_twoCutBundleModelSeq_nondegenerate`:
  concrete two-cut finite-memory under-estimator model with closed-form minimizer, finite-prefix
  extension, existence, and non-vacuity witness.

## Source correspondence

Read against `main.tex` (`arXiv:2512.04523v2`):

* `\label{eq:opt-pb}`: `mem_optSet_iff`, `eq_optVal_of_mem_optSet`, `optVal_le_of_mem_optSet`.
* `\label{eq:PPM-gradient}`: `isProxSubproblemMinimizer_iff_exists_subgrad_step`.
* `\label{eq:inexact-subdifferential}`: `mem_realSubdiff_iff`, `mem_realEpsSubdiff_iff`,
  `nonneg_of_mem_realEpsSubdiff`, `realEpsSubdiff_zero`.
* `\label{eq:PBM-trial-point}`, `\label{eq:subproblem}`:
  `isProxSubproblemMinimizer_iff_mem_realSubdiff`, `prox_subproblem_quad_growth`.
* `\label{eq:testing-bundle}`: `satisfiesDescentTest_iff_sub_le`.
* `\label{assump:bm}`: `exists_isBundleModelSeq_extension`.
* `\label{eq:finite-memory-models}`: `twoCutModelMin`, `isProxSubproblemMinimizer_twoCutModelMin`,
  `isBundleModelSeq_twoCutModel`, `exists_bundleModelSeq_of_hasLipschitzGrad`,
  `exists_twoCutBundleModelSeq_nondegenerate`.

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_04523

section OptSets

variable {E : Type*}

/-- Membership characterization for `optSet`. -/
@[simp]
theorem mem_optSet_iff {f : E → ℝ} {x : E} : x ∈ optSet f ↔ ∀ y : E, f x ≤ f y := by
  rw [optSet_def]
  simp [IsMinOn, IsMinFilter]

/-- At any global minimizer `xStar ∈ optSet f`, `f xStar = optVal f`. -/
theorem eq_optVal_of_mem_optSet {f : E → ℝ} {xStar : E} (hx : xStar ∈ optSet f) :
    f xStar = optVal f := by
  apply le_antisymm
  · have : Nonempty E := ⟨xStar⟩
    apply le_csInf (range_nonempty f)
    rintro _ ⟨y, rfl⟩
    exact mem_optSet_iff.mp hx y
  · exact csInf_le ⟨f xStar, by rintro _ ⟨y, rfl⟩; exact mem_optSet_iff.mp hx y⟩
      (mem_range_self xStar)

/-- Any global minimizer `xStar ∈ optSet f` gives `optVal f ≤ f x` for every `x : E`. -/
theorem optVal_le_of_mem_optSet {f : E → ℝ} {xStar : E} (hx : xStar ∈ optSet f) (x : E) :
    optVal f ≤ f x := by
  rw [← eq_optVal_of_mem_optSet hx]
  exact mem_optSet_iff.mp hx x

/-- Equivalent model-gap form of `SatisfiesDescentTest`:
`f zNext - fModel zNext ≤ (1 - β) * (f yₖ - fModel zNext)`. -/
theorem satisfiesDescentTest_iff_sub_le {f fModel : E → ℝ} {β : ℝ} {yₖ zNext : E} :
    SatisfiesDescentTest f fModel β yₖ zNext ↔
      f zNext - fModel zNext ≤ (1 - β) * (f yₖ - fModel zNext) := by
  rw [satisfiesDescentTest_iff]
  constructor <;> intro h <;> linarith

end OptSets

section Subdifferentials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Membership characterization for `realSubdiff`:
`s ∈ realSubdiff f x ↔ ∀ y, f x + ⟪s, y - x⟫ ≤ f y`. -/
@[simp]
theorem mem_realSubdiff_iff {f : E → ℝ} {x s : E} :
    s ∈ realSubdiff f x ↔ ∀ y : E, f x + ⟪s, y - x⟫ ≤ f y := by
  rw [realSubdiff_def, TauCeti.mem_subdifferential_coe_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · simpa only [innerₗ_apply_apply, real_inner_comm] using h y
  · simpa only [innerₗ_apply_apply, real_inner_comm] using h y

/-- Membership characterization for `realEpsSubdiff`:
`v ∈ realEpsSubdiff f ε x ↔ ∀ y, f x + ⟪v, y - x⟫ - ε ≤ f y`. -/
@[simp]
theorem mem_realEpsSubdiff_iff {f : E → ℝ} {ε : ℝ} {x v : E} :
    v ∈ realEpsSubdiff f ε x ↔ ∀ y : E, f x + ⟪v, y - x⟫ - ε ≤ f y := by
  rw [realEpsSubdiff_def, TauCeti.mem_epsSubdifferential_coe_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · simpa only [innerₗ_apply_apply, real_inner_comm] using h y
  · simpa only [innerₗ_apply_apply, real_inner_comm] using h y

/-- Any element of `realEpsSubdiff f ε x` forces `0 ≤ ε`. -/
theorem nonneg_of_mem_realEpsSubdiff {f : E → ℝ} {ε : ℝ} {x v : E} (hv : v ∈ realEpsSubdiff f ε x) :
    0 ≤ ε :=
  TauCeti.nonneg_of_mem_epsSubdifferential (innerₗ E) hv

/-- At `ε = 0`, `realEpsSubdiff f 0 x` coincides with `realSubdiff f x`. -/
@[simp]
theorem realEpsSubdiff_zero (f : E → ℝ) (x : E) :
    realEpsSubdiff f 0 x = realSubdiff f x :=
  TauCeti.epsSubdifferential_zero (innerₗ E) (fun z : E ↦ (f z : EReal)) x

/-- For a convex function `f` with Fréchet gradient `g`, `g x ∈ realSubdiff f x`. -/
theorem grad_mem_realSubdiff_of_convexOn {M : ℝ} {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g) (x : E) :
    g x ∈ realSubdiff f x :=
  mem_realSubdiff_iff.mpr fun y ↦ hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y

/-- For an `M`-smooth function `f` with Fréchet gradient `g`, any global subgradient
`s ∈ realSubdiff f x` equals `g x` (without requiring convexity of `f`). -/
theorem eq_grad_of_mem_realSubdiff_of_hasLipschitzGrad {M : ℝ} {f : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad M f g) {x s : E} (hs : s ∈ realSubdiff f x) :
    s = g x := by
  have hmin : IsMinOn (fun z ↦ f z - ⟪s, z⟫) univ x := by
    intro z _
    have hsub := mem_realSubdiff_iff.mp hs z
    rw [inner_sub_right] at hsub
    change f x - ⟪s, x⟫ ≤ f z - ⟪s, z⟫
    linarith
  have hLip : TauCeti.HasLipschitzGrad M (fun z ↦ f z - ⟪s, z⟫) (fun z ↦ g z - s) := by
    refine ⟨hsmooth.nonneg, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
    · have hlin : HasFDerivAt (fun w : E ↦ ⟪s, w⟫) (innerSL ℝ s) z := (innerSL ℝ s).hasFDerivAt
      have hsub := (hsmooth.hasFDerivAt z).sub hlin
      convert hsub using 1
      ext w
      simp
    · simpa only [sub_sub_sub_cancel_right] using hsmooth.lipschitz z₁ z₂
  have hzero := hLip.grad_eq_zero_of_isMin hmin
  exact (sub_eq_zero.mp hzero).symm

/-- For a convex function `f` with Fréchet gradient `g`, `realSubdiff f x = {g x}`. -/
theorem mem_realSubdiff_iff_eq_grad_of_hasLipschitzGrad {M : ℝ} {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g) {x s : E} :
    s ∈ realSubdiff f x ↔ s = g x :=
  ⟨eq_grad_of_mem_realSubdiff_of_hasLipschitzGrad hsmooth,
    fun hEq ↦ hEq ▸ grad_mem_realSubdiff_of_convexOn hconv hsmooth x⟩

end Subdifferentials

section ProxSubproblemNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Universal inequality characterization of `IsProxSubproblemMinimizer`. -/
@[simp]
theorem isProxSubproblemMinimizer_iff {φ : E → ℝ} {ρ : ℝ} {yₖ z : E} :
    IsProxSubproblemMinimizer φ ρ yₖ z ↔
      ∀ y : E, φ z + ρ / 2 * ‖z - yₖ‖ ^ 2 ≤ φ y + ρ / 2 * ‖y - yₖ‖ ^ 2 := by
  rw [isProxSubproblemMinimizer_def]
  simp [IsMinOn, IsMinFilter]

/-- Infimum-distance squared lower bound from pointwise minimizer bounds. -/
theorem le_mul_infDist_sq_of_forall_mem {S : Set E} (hne : S.Nonempty) (x₀ : E) {c r : ℝ}
    (hc : 0 < c) (hr : 0 ≤ r) (hpt : ∀ xStar ∈ S, r ≤ c * dist x₀ xStar ^ 2) :
    r ≤ c * Metric.infDist x₀ S ^ 2 := by
  obtain ⟨x₀Star, hx₀Star⟩ := hne
  have : Nonempty S := ⟨⟨x₀Star, hx₀Star⟩⟩
  have hsqrt_le : Real.sqrt (r / c) ≤ Metric.infDist x₀ S := by
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun ⟨xStar, hxStar⟩ ↦ ?_
    have hdiv_le : r / c ≤ dist x₀ xStar ^ 2 := (div_le_iff₀ hc).2 (by linarith [hpt xStar hxStar])
    exact (Real.sqrt_le_iff).2 ⟨dist_nonneg, hdiv_le⟩
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rw [Real.sq_sqrt (div_nonneg hr hc.le)] at hpow
  have hmul := (div_le_iff₀ hc).1 hpow
  linarith

end ProxSubproblemNormed

section ProxSubproblemInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact three-point quadratic expansion around `z`:
`‖y - yₖ‖ ^ 2 = ‖y - z‖ ^ 2 + 2 * ⟪z - yₖ, y - z⟫ + ‖z - yₖ‖ ^ 2`. -/
theorem norm_sub_sq_expand (y z yₖ : E) :
    ‖y - yₖ‖ ^ 2 = ‖y - z‖ ^ 2 + 2 * ⟪z - yₖ, y - z⟫ + ‖z - yₖ‖ ^ 2 := by
  have hdecomp : y - yₖ = (y - z) + (z - yₖ) := by abel
  rw [hdecomp, norm_add_sq_real, real_inner_comm]

/-- First-order optimality equivalence for the proximal subproblem: for convex `φ : E → ℝ` and
`0 < ρ`, `z` minimizes `y ↦ φ y + (ρ / 2) * ‖y - yₖ‖ ^ 2` if and only if
`ρ • (yₖ - z) ∈ realSubdiff φ z`. -/
theorem isProxSubproblemMinimizer_iff_mem_realSubdiff {φ : E → ℝ} (hconv : ConvexOn ℝ univ φ)
    {ρ : ℝ} (hρ : 0 < ρ) {yₖ z : E} :
    IsProxSubproblemMinimizer φ ρ yₖ z ↔ ρ • (yₖ - z) ∈ realSubdiff φ z := by
  rw [isProxSubproblemMinimizer_iff, mem_realSubdiff_iff]
  constructor
  · intro hmin y
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (1 - t) * φ z + t * φ y + ρ / 2 * ‖z - yₖ + t • (y - z)‖ ^ 2 ≥
          φ z + ρ / 2 * ‖z - yₖ‖ ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hcomb : (1 - t) • z + t • y = z + t • (y - z) := by module
      have hφ := hconv.2 (mem_univ z) (mem_univ y) (sub_nonneg.2 ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hφ
      have hm := hmin (z + t • (y - z))
      have hdiff : z + t • (y - z) - yₖ = z - yₖ + t • (y - z) := by abel
      rw [hdiff] at hm
      linarith
    have hlim_seq : ∀ᶠ t : ℝ in 𝓝[>] 0,
        φ z + ⟪ρ • (yₖ - z), y - z⟫ - ρ / 2 * ‖y - z‖ ^ 2 * t ≤ φ y := by
      filter_upwards [hev, Ioo_mem_nhdsGT zero_lt_one] with t hquad ht
      have hnorm : ‖z - yₖ + t • (y - z)‖ ^ 2 =
          ‖z - yₖ‖ ^ 2 + 2 * t * ⟪z - yₖ, y - z⟫ + t ^ 2 * ‖y - z‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.1.le, real_inner_smul_right]
        ring
      rw [hnorm] at hquad
      have hinner_neg : ⟪ρ • (yₖ - z), y - z⟫ = -ρ * ⟪z - yₖ, y - z⟫ := by
        have hneg : yₖ - z = -(z - yₖ) := by abel
        rw [hneg, smul_neg, inner_neg_left, real_inner_smul_left]
        ring
      rw [hinner_neg]
      have hmul : t * (φ z + -ρ * ⟪z - yₖ, y - z⟫ - ρ / 2 * ‖y - z‖ ^ 2 * t) ≤ t * φ y := by
        nlinarith
      exact le_of_mul_le_mul_left hmul ht.1
    have hcont : Tendsto (fun t : ℝ ↦ φ z + ⟪ρ • (yₖ - z), y - z⟫ - ρ / 2 * ‖y - z‖ ^ 2 * t)
        (𝓝[>] 0) (𝓝 (φ z + ⟪ρ • (yₖ - z), y - z⟫ - ρ / 2 * ‖y - z‖ ^ 2 * 0)) :=
      (by fun_prop : Continuous _).continuousWithinAt
    simpa using le_of_tendsto hcont hlim_seq
  · intro hsub y
    have h1 := hsub y
    have h2 := norm_sub_sq_expand y z yₖ
    have hinner : ⟪ρ • (yₖ - z), y - z⟫ = -ρ * ⟪z - yₖ, y - z⟫ := by
      have hneg : yₖ - z = -(z - yₖ) := by abel
      rw [hneg, smul_neg, inner_neg_left, real_inner_smul_left]
      ring
    rw [hinner] at h1
    nlinarith [sq_nonneg ‖y - z‖]

/-- Equivalent implicit subgradient step form of the proximal subproblem (`eq:PPM-gradient`):
for convex `φ : E → ℝ` and `0 < ρ`, `z` minimizes `y ↦ φ y + (ρ / 2) * ‖y - yₖ‖ ^ 2` if and only if
`∃ s ∈ realSubdiff φ z, z = yₖ - ρ⁻¹ • s`. -/
theorem isProxSubproblemMinimizer_iff_exists_subgrad_step {φ : E → ℝ} (hconv : ConvexOn ℝ univ φ)
    {ρ : ℝ} (hρ : 0 < ρ) {yₖ z : E} :
    IsProxSubproblemMinimizer φ ρ yₖ z ↔ ∃ s ∈ realSubdiff φ z, z = yₖ - ρ⁻¹ • s := by
  rw [isProxSubproblemMinimizer_iff_mem_realSubdiff hconv hρ]
  constructor
  · intro hs
    refine ⟨ρ • (yₖ - z), hs, ?_⟩
    rw [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    abel
  · rintro ⟨s, hs, rfl⟩
    have hEq : ρ • (yₖ - (yₖ - ρ⁻¹ • s)) = s := by
      rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    rwa [hEq]

/-- Strong quadratic growth around the proximal subproblem minimizer: for convex `φ : E → ℝ`,
`0 < ρ`, and `IsProxSubproblemMinimizer φ ρ yₖ z`,
`φ z + (ρ / 2) * ‖z - yₖ‖ ^ 2 + (ρ / 2) * ‖y - z‖ ^ 2 ≤ φ y + (ρ / 2) * ‖y - yₖ‖ ^ 2`. -/
theorem prox_subproblem_quad_growth {φ : E → ℝ} (hconv : ConvexOn ℝ univ φ)
    {ρ : ℝ} (hρ : 0 < ρ) {yₖ z : E} (hmin : IsProxSubproblemMinimizer φ ρ yₖ z) (y : E) :
    φ z + ρ / 2 * ‖z - yₖ‖ ^ 2 + ρ / 2 * ‖y - z‖ ^ 2 ≤ φ y + ρ / 2 * ‖y - yₖ‖ ^ 2 := by
  have hsub := mem_realSubdiff_iff.mp
    ((isProxSubproblemMinimizer_iff_mem_realSubdiff hconv hρ).mp hmin) y
  have h2 := norm_sub_sq_expand y z yₖ
  have hinner : ⟪ρ • (yₖ - z), y - z⟫ = -ρ * ⟪z - yₖ, y - z⟫ := by
    have hneg : yₖ - z = -(z - yₖ) := by abel
    rw [hneg, smul_neg, inner_neg_left, real_inner_smul_left]
    ring
  rw [hinner] at hsub
  nlinarith

/-- Uniqueness of the proximal subproblem minimizer for convex `φ` and `0 < ρ`. -/
theorem IsProxSubproblemMinimizer.unique {φ : E → ℝ} (hconv : ConvexOn ℝ univ φ)
    {ρ : ℝ} (hρ : 0 < ρ) {yₖ z₁ z₂ : E}
    (h1 : IsProxSubproblemMinimizer φ ρ yₖ z₁) (h2 : IsProxSubproblemMinimizer φ ρ yₖ z₂) :
    z₁ = z₂ := by
  have hg1 := prox_subproblem_quad_growth hconv hρ h1 z₂
  have hg2 := isProxSubproblemMinimizer_iff.mp h2 z₁
  have hsq : ρ / 2 * ‖z₂ - z₁‖ ^ 2 ≤ 0 := by linarith
  have hnorm0 : ‖z₂ - z₁‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm : ‖z₂ - z₁‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

end ProxSubproblemInner

section BundleModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem convexOn_affineInner (c : ℝ) (w z₀ : E) :
    ConvexOn ℝ univ (fun y : E ↦ c + ⟪w, y - z₀⟫) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb : a • x + b • y - z₀ = a • (x - z₀) + b • (y - z₀) := by
    calc a • x + b • y - z₀ = a • x + b • y - (a + b) • z₀ := by rw [hab, one_smul]
      _ = a • (x - z₀) + b • (y - z₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  simp only [hcomb, inner_add_right, real_inner_smul_right, smul_eq_mul]
  have hcab : c * (a + b) = c := by rw [hab, mul_one]
  linarith

/-- Convexity of the finite-memory two-cut model `twoCutModel f fPrev ρ yₖ zCurr vCurr`. -/
theorem convexOn_twoCutModel (f fPrev : E → ℝ) (ρ : ℝ) (yₖ zCurr vCurr : E) :
    ConvexOn ℝ univ (twoCutModel f fPrev ρ yₖ zCurr vCurr) :=
  (convexOn_affineInner (f zCurr) vCurr zCurr).sup
    (convexOn_affineInner (fPrev zCurr) (ρ • (yₖ - zCurr)) zCurr)

/-- Any sequence `(z, fModel)` built recursively from the tangent model at `z 0 = yₖ` and the
finite-memory two-cut update `twoCutModel` satisfies `IsBundleModelSeq` whenever `0 < ρ`. -/
theorem isBundleModelSeq_twoCutModel {f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {yₖ : E}
    {z : ℕ → E} {v : ℕ → E} {fModel : ℕ → E → ℝ}
    (hz0 : z 0 = yₖ)
    (hv : ∀ j : ℕ, v j ∈ realSubdiff f (z j))
    (hf0 : fModel 0 = fun y ↦ f (z 0) + ⟪v 0, y - z 0⟫)
    (hfSucc : ∀ j : ℕ, fModel (j + 1) = twoCutModel f (fModel j) ρ yₖ (z (j + 1)) (v (j + 1)))
    (hzSucc : ∀ j : ℕ, IsProxSubproblemMinimizer (fModel j) ρ yₖ (z (j + 1))) :
    IsBundleModelSeq f ρ yₖ z fModel := by
  have hconv : ∀ j : ℕ, ConvexOn ℝ univ (fModel j) := by
    intro j
    cases j with
    | zero =>
      rw [hf0]
      exact convexOn_affineInner (f (z 0)) (v 0) (z 0)
    | succ j =>
      rw [hfSucc j]
      exact convexOn_twoCutModel f (fModel j) ρ yₖ (z (j + 1)) (v (j + 1))
  have hlow : ∀ j : ℕ, ∀ y : E, fModel j y ≤ f y := by
    intro j
    induction j with
    | zero =>
      intro y
      rw [hf0]
      exact mem_realSubdiff_iff.mp (hv 0) y
    | succ j ih =>
      intro y
      rw [hfSucc j, twoCutModel_def]
      refine max_le (mem_realSubdiff_iff.mp (hv (j + 1)) y) ?_
      have hsub := (isProxSubproblemMinimizer_iff_mem_realSubdiff (hconv j) hρ).mp (hzSucc j)
      exact (mem_realSubdiff_iff.mp hsub y).trans (ih y)
  refine ⟨hz0, hconv, hzSucc, hlow, fun j ↦ ⟨v j, hv j, fun y ↦ ?_⟩, fun j y ↦ ?_⟩
  · cases j with
    | zero => rw [hf0]
    | succ j =>
      rw [hfSucc j, twoCutModel_def]
      exact le_max_left _ _
  · rw [hfSucc j, twoCutModel_def]
    exact le_max_right _ _

/-- Closed-form minimizer of the proximal subproblem
`y ↦ twoCutModel f fPrev ρ yₖ zCurr vCurr y + (ρ / 2) * ‖y - yₖ‖ ^ 2` for `0 < ρ`. -/
@[expose] def twoCutModelMin (f fPrev : E → ℝ) (ρ : ℝ) (yₖ zCurr vCurr : E) : E :=
  let sCurr := ρ • (yₖ - zCurr)
  let c₁ := f zCurr - ⟪vCurr, zCurr⟫
  let c₂ := fPrev zCurr - ⟪sCurr, zCurr⟫
  let u₀ := yₖ - ρ⁻¹ • vCurr
  let num := (c₂ + ⟪sCurr, u₀⟫) - (c₁ + ⟪vCurr, u₀⟫)
  let den := ρ⁻¹ * ‖vCurr - sCurr‖ ^ 2
  let lam := if den = 0 then (if num ≤ 0 then 0 else 1) else max 0 (min 1 (num / den))
  yₖ - ρ⁻¹ • ((1 - lam) • vCurr + lam • sCurr)

/-- Definitional unfolding of `twoCutModelMin`. -/
theorem twoCutModelMin_def (f fPrev : E → ℝ) (ρ : ℝ) (yₖ zCurr vCurr : E) :
    twoCutModelMin f fPrev ρ yₖ zCurr vCurr =
      let sCurr := ρ • (yₖ - zCurr)
      let c₁ := f zCurr - ⟪vCurr, zCurr⟫
      let c₂ := fPrev zCurr - ⟪sCurr, zCurr⟫
      let u₀ := yₖ - ρ⁻¹ • vCurr
      let num := (c₂ + ⟪sCurr, u₀⟫) - (c₁ + ⟪vCurr, u₀⟫)
      let den := ρ⁻¹ * ‖vCurr - sCurr‖ ^ 2
      let lam := if den = 0 then (if num ≤ 0 then 0 else 1) else max 0 (min 1 (num / den))
      yₖ - ρ⁻¹ • ((1 - lam) • vCurr + lam • sCurr) := rfl

private theorem twoCutLam_mem_Icc (num den : ℝ) :
    let lam := if den = 0 then (if num ≤ 0 then 0 else 1) else max 0 (min 1 (num / den))
    0 ≤ lam ∧ lam ≤ 1 := by
  dsimp only
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

private theorem max_eq_convexComb_of_sub {a₁ a₂ num den : ℝ} (hden : 0 ≤ den)
    (hdiff : a₂ - a₁ =
      num - (if den = 0 then (if num ≤ 0 then 0 else 1) else max 0 (min 1 (num / den))) * den) :
    max a₁ a₂ =
      (1 - (if den = 0 then (if num ≤ 0 then 0 else 1) else max 0 (min 1 (num / den)))) * a₁ +
        (if den = 0 then (if num ≤ 0 then 0 else 1) else max 0 (min 1 (num / den))) * a₂ := by
  rcases eq_or_lt_of_le hden with rfl | hden_pos
  · simp only [↓reduceIte, mul_zero, sub_zero] at hdiff ⊢
    by_cases hnum : num ≤ 0
    · simp only [hnum, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero]
      exact max_eq_left (by linarith)
    · simp only [hnum, ↓reduceIte, sub_self, zero_mul, one_mul, zero_add]
      exact max_eq_right (by linarith)
  · have hne : den ≠ 0 := hden_pos.ne'
    simp only [hne, ↓reduceIte] at hdiff ⊢
    rcases le_or_gt num 0 with hnum | hnum
    · have hdiv : num / den ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hden_pos.le
      have hlam : max 0 (min 1 (num / den)) = 0 := by
        rw [min_eq_right (by linarith), max_eq_left hdiv]
      rw [hlam] at hdiff ⊢
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact max_eq_left (by linarith)
    · rcases lt_or_ge num den with hlt | hle
      · have hdiv_pos : 0 < num / den := div_pos hnum hden_pos
        have hdiv_lt : num / den < 1 := (div_lt_one hden_pos).mpr hlt
        have hlam : max 0 (min 1 (num / den)) = num / den := by
          rw [min_eq_right hdiv_lt.le, max_eq_right hdiv_pos.le]
        rw [hlam, div_mul_cancel₀ num hne, sub_self] at hdiff
        have ha : a₁ = a₂ := by linarith
        rw [ha, max_self]
        ring
      · have hdiv_ge : 1 ≤ num / den := (one_le_div hden_pos).mpr hle
        have hlam : max 0 (min 1 (num / den)) = 1 := by
          rw [min_eq_left hdiv_ge, max_eq_right zero_le_one]
        rw [hlam, one_mul] at hdiff ⊢
        simp only [sub_self, zero_mul, zero_add]
        exact max_eq_right (by linarith)

private theorem affineInner_add_prox_eq (w : E) {ρ : ℝ} (hρ : 0 < ρ) (yₖ y : E) :
    ⟪w, y⟫ + ρ / 2 * ‖y - yₖ‖ ^ 2 =
      ⟪w, yₖ - ρ⁻¹ • w⟫ + ρ / 2 * ‖(yₖ - ρ⁻¹ • w) - yₖ‖ ^ 2 +
        ρ / 2 * ‖y - (yₖ - ρ⁻¹ • w)‖ ^ 2 := by
  set z₀ := yₖ - ρ⁻¹ • w
  have hnorm := norm_sub_sq_expand y z₀ yₖ
  have hz : z₀ - yₖ = -(ρ⁻¹ • w) := by dsimp [z₀]; abel
  have hinner : ⟪z₀ - yₖ, y - z₀⟫ = -ρ⁻¹ * (⟪w, y⟫ - ⟪w, z₀⟫) := by
    rw [hz, inner_neg_left, real_inner_smul_left, inner_sub_right]
    ring
  have hρinv : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
  rw [hnorm, hinner]
  linear_combination -(⟪w, y⟫ - ⟪w, z₀⟫) * hρinv

private theorem twoCutAffine_min {ρ : ℝ} (hρ : 0 < ρ) (yₖ g₁ g₂ : E) (c₁ c₂ : ℝ) :
    let u₀ := yₖ - ρ⁻¹ • g₁
    let num := (c₂ + ⟪g₂, u₀⟫) - (c₁ + ⟪g₁, u₀⟫)
    let den := ρ⁻¹ * ‖g₁ - g₂‖ ^ 2
    let lam := if den = 0 then (if num ≤ 0 then 0 else 1) else max 0 (min 1 (num / den))
    let yStar := yₖ - ρ⁻¹ • ((1 - lam) • g₁ + lam • g₂)
    ∀ y : E, max (c₁ + ⟪g₁, yStar⟫) (c₂ + ⟪g₂, yStar⟫) + ρ / 2 * ‖yStar - yₖ‖ ^ 2 ≤
      max (c₁ + ⟪g₁, y⟫) (c₂ + ⟪g₂, y⟫) + ρ / 2 * ‖y - yₖ‖ ^ 2 := by
  intro u₀ num den lam yStar y
  have hlam : 0 ≤ lam ∧ lam ≤ 1 := twoCutLam_mem_Icc num den
  rcases hlam with ⟨hlam0, hlam1⟩
  set w := (1 - lam) • g₁ + lam • g₂
  have hyStar_w : yStar = yₖ - ρ⁻¹ • w := rfl
  have hquad :
      (1 - lam) * (c₁ + ⟪g₁, y⟫) + lam * (c₂ + ⟪g₂, y⟫) + ρ / 2 * ‖y - yₖ‖ ^ 2 =
        (1 - lam) * (c₁ + ⟪g₁, yStar⟫) + lam * (c₂ + ⟪g₂, yStar⟫) +
          ρ / 2 * ‖yStar - yₖ‖ ^ 2 + ρ / 2 * ‖y - yStar‖ ^ 2 := by
    have hprox := affineInner_add_prox_eq w hρ yₖ y
    rw [← hyStar_w] at hprox
    have hwy : ⟪w, y⟫ = (1 - lam) * ⟪g₁, y⟫ + lam * ⟪g₂, y⟫ := by
      simp only [w, inner_add_left, real_inner_smul_left]
    have hwyStar : ⟪w, yStar⟫ = (1 - lam) * ⟪g₁, yStar⟫ + lam * ⟪g₂, yStar⟫ := by
      simp only [w, inner_add_left, real_inner_smul_left]
    rw [hwy, hwyStar] at hprox
    linarith
  have hyStar_u₀ : yStar = u₀ + (lam * ρ⁻¹) • (g₁ - g₂) := by
    dsimp [yStar, u₀]
    module
  have hdiff : (c₂ + ⟪g₂, yStar⟫) - (c₁ + ⟪g₁, yStar⟫) = num - lam * den := by
    rw [hyStar_u₀, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    have hsub : ⟪g₁, g₁ - g₂⟫ - ⟪g₂, g₁ - g₂⟫ = ‖g₁ - g₂‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    dsimp [num, den]
    linear_combination -(lam * ρ⁻¹) * hsub
  have hden : 0 ≤ den := mul_nonneg (inv_nonneg.mpr hρ.le) (sq_nonneg _)
  have hmax_star :
      max (c₁ + ⟪g₁, yStar⟫) (c₂ + ⟪g₂, yStar⟫) =
        (1 - lam) * (c₁ + ⟪g₁, yStar⟫) + lam * (c₂ + ⟪g₂, yStar⟫) :=
    max_eq_convexComb_of_sub hden hdiff
  have hcomb_y :
      (1 - lam) * (c₁ + ⟪g₁, y⟫) + lam * (c₂ + ⟪g₂, y⟫) ≤
        max (c₁ + ⟪g₁, y⟫) (c₂ + ⟪g₂, y⟫) := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (c₁ + ⟪g₁, y⟫) (c₂ + ⟪g₂, y⟫))
      (sub_nonneg.mpr hlam1)
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (c₁ + ⟪g₁, y⟫) (c₂ + ⟪g₂, y⟫)) hlam0
    linarith
  have hrem : 0 ≤ ρ / 2 * ‖y - yStar‖ ^ 2 := by positivity
  linarith

/-- For `0 < ρ`, `twoCutModelMin f fPrev ρ yₖ zCurr vCurr` globally minimizes the proximal
subproblem `y ↦ twoCutModel f fPrev ρ yₖ zCurr vCurr y + (ρ / 2) * ‖y - yₖ‖ ^ 2`. -/
theorem isProxSubproblemMinimizer_twoCutModelMin (f fPrev : E → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (yₖ zCurr vCurr : E) :
    IsProxSubproblemMinimizer (twoCutModel f fPrev ρ yₖ zCurr vCurr) ρ yₖ
      (twoCutModelMin f fPrev ρ yₖ zCurr vCurr) := by
  rw [isProxSubproblemMinimizer_iff]
  intro y
  rw [twoCutModelMin_def]
  have hcut1 : ∀ w : E, f zCurr + ⟪vCurr, w - zCurr⟫ = (f zCurr - ⟪vCurr, zCurr⟫) + ⟪vCurr, w⟫ :=
    fun w ↦ by rw [inner_sub_right]; ring
  have hcut2 : ∀ w : E,
      fPrev zCurr + ⟪ρ • (yₖ - zCurr), w - zCurr⟫ =
        (fPrev zCurr - ⟪ρ • (yₖ - zCurr), zCurr⟫) + ⟪ρ • (yₖ - zCurr), w⟫ :=
    fun w ↦ by rw [inner_sub_right]; ring
  simp only [twoCutModel_def, hcut1, hcut2]
  exact twoCutAffine_min hρ yₖ vCurr (ρ • (yₖ - zCurr)) (f zCurr - ⟪vCurr, zCurr⟫)
    (fPrev zCurr - ⟪ρ • (yₖ - zCurr), zCurr⟫) y

private def twoCutTail (f : E → ℝ) (g : E → E) (ρ : ℝ) (yₖ : E) (f₀ : E → ℝ) (z₁ : E) :
    ℕ → (E → ℝ) × E
  | 0 => (f₀, z₁)
  | m + 1 =>
    let st := twoCutTail f g ρ yₖ f₀ z₁ m
    (twoCutModel f st.1 ρ yₖ st.2 (g st.2), twoCutModelMin f st.1 ρ yₖ st.2 (g st.2))

/-- Any finite prefix `(zFin, fFin)` of length `N + 1` satisfying Assumption 1 (`assump:bm`)
and the subproblem optimality condition (`eq:PBM-trial-point`) on `0..N` extends via the
two-cut bundle update `twoCutModel` / `twoCutModelMin` to a full `IsBundleModelSeq` over `ℕ`. -/
theorem exists_isBundleModelSeq_extension {f : E → ℝ} {g : E → E} {M ρ : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g) (hρ : 0 < ρ)
    (yₖ : E) (N : ℕ) (zFin : ℕ → E) (fFin : ℕ → E → ℝ)
    (hz0 : zFin 0 = yₖ)
    (hconvFin : ∀ j ≤ N, ConvexOn ℝ univ (fFin j))
    (hminFin : ∀ j ≤ N, IsProxSubproblemMinimizer (fFin j) ρ yₖ (zFin (j + 1)))
    (hlowFin : ∀ j ≤ N, ∀ y : E, fFin j y ≤ f y)
    (hsubFin : ∀ j ≤ N, ∃ v ∈ realSubdiff f (zFin j),
      ∀ y : E, f (zFin j) + ⟪v, y - zFin j⟫ ≤ fFin j y)
    (haggFin : ∀ j < N, ∀ y : E,
      fFin j (zFin (j + 1)) + ⟪ρ • (yₖ - zFin (j + 1)), y - zFin (j + 1)⟫ ≤ fFin (j + 1) y) :
    ∃ (z : ℕ → E) (fModel : ℕ → E → ℝ),
      IsBundleModelSeq f ρ yₖ z fModel ∧
      (∀ j ≤ N + 1, z j = zFin j) ∧
      (∀ j ≤ N, fModel j = fFin j) := by
  let tail := twoCutTail f g ρ yₖ (fFin N) (zFin (N + 1))
  let fModel : ℕ → E → ℝ := fun j ↦ if j ≤ N then fFin j else (tail (j - N)).1
  let z : ℕ → E := fun j ↦ if j ≤ N + 1 then zFin j else (tail (j - (N + 1))).2
  have hf_add : ∀ m : ℕ, fModel (N + m) = (tail m).1 := by
    intro m
    cases m with
    | zero => simp [fModel, tail, twoCutTail]
    | succ k => simp [fModel, show ¬ (N + (k + 1) ≤ N) by omega]
  have hz_add : ∀ m : ℕ, z (N + 1 + m) = (tail m).2 := by
    intro m
    cases m with
    | zero => simp [z, tail, twoCutTail]
    | succ k => simp [z, show ¬ (N + 1 + (k + 1) ≤ N + 1) by omega]
  have hf_succ_ge : ∀ {j : ℕ}, N ≤ j →
      fModel (j + 1) = twoCutModel f (fModel j) ρ yₖ (z (j + 1)) (g (z (j + 1))) := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show N + m + 1 = N + (m + 1) by omega, hf_add (m + 1), hf_add m,
      show N + (m + 1) = N + 1 + m by omega, hz_add m]
    rfl
  have hconv_all : ∀ j : ℕ, ConvexOn ℝ univ (fModel j) := by
    intro j
    by_cases hj : j ≤ N
    · simp only [fModel, hj, ↓reduceIte]
      exact hconvFin j hj
    · obtain ⟨m, rfl⟩ : ∃ m, j = N + m + 1 := ⟨j - N - 1, by omega⟩
      rw [hf_succ_ge (by omega)]
      exact convexOn_twoCutModel f _ ρ yₖ _ _
  have hmin_all : ∀ j : ℕ, IsProxSubproblemMinimizer (fModel j) ρ yₖ (z (j + 1)) := by
    intro j
    by_cases hj : j ≤ N
    · have hj1 : j + 1 ≤ N + 1 := by omega
      simp only [fModel, z, hj, hj1, ↓reduceIte]
      exact hminFin j hj
    · obtain ⟨m, rfl⟩ : ∃ m, j = N + m + 1 := ⟨j - N - 1, by omega⟩
      rw [hf_succ_ge (by omega)]
      have hz2 : z (N + m + 1 + 1) =
          twoCutModelMin f (fModel (N + m)) ρ yₖ (z (N + m + 1)) (g (z (N + m + 1))) := by
        rw [show N + m + 1 + 1 = N + 1 + (m + 1) by omega, hz_add (m + 1), hf_add m,
          show N + m + 1 = N + 1 + m by omega, hz_add m]
        rfl
      rw [hz2]
      exact isProxSubproblemMinimizer_twoCutModelMin f _ hρ yₖ _ _
  have hlow_all : ∀ j : ℕ, ∀ y : E, fModel j y ≤ f y := by
    intro j
    induction j with
    | zero =>
      intro y
      simp only [fModel, Nat.zero_le, ↓reduceIte]
      exact hlowFin 0 (Nat.zero_le N) y
    | succ j ih =>
      intro y
      by_cases hj : j + 1 ≤ N
      · simp only [fModel, hj, ↓reduceIte]
        exact hlowFin (j + 1) hj y
      · have hj_ge : N ≤ j := by omega
        rw [hf_succ_ge hj_ge, twoCutModel_def]
        refine max_le (mem_realSubdiff_iff.mp
          (grad_mem_realSubdiff_of_convexOn hconv hsmooth (z (j + 1))) y) ?_
        have hsub := (isProxSubproblemMinimizer_iff_mem_realSubdiff (hconv_all j) hρ).mp
          (hmin_all j)
        exact (mem_realSubdiff_iff.mp hsub y).trans (ih y)
  have hsub_all : ∀ j : ℕ, ∃ v ∈ realSubdiff f (z j),
      ∀ y : E, f (z j) + ⟪v, y - z j⟫ ≤ fModel j y := by
    intro j
    by_cases hj : j ≤ N
    · have hj1 : j ≤ N + 1 := by omega
      simp only [fModel, z, hj, hj1, ↓reduceIte]
      exact hsubFin j hj
    · obtain ⟨m, rfl⟩ : ∃ m, j = N + m + 1 := ⟨j - N - 1, by omega⟩
      refine ⟨g (z (N + m + 1)),
        grad_mem_realSubdiff_of_convexOn hconv hsmooth (z (N + m + 1)), fun y ↦ ?_⟩
      rw [hf_succ_ge (by omega), twoCutModel_def]
      exact le_max_left _ _
  have hagg_all : ∀ j : ℕ, ∀ y : E,
      fModel j (z (j + 1)) + ⟪ρ • (yₖ - z (j + 1)), y - z (j + 1)⟫ ≤ fModel (j + 1) y := by
    intro j y
    by_cases hj : j < N
    · have hj0 : j ≤ N := hj.le
      have hj1 : j + 1 ≤ N := hj
      have hj1' : j + 1 ≤ N + 1 := by omega
      simp only [fModel, z, hj0, hj1, hj1', ↓reduceIte]
      exact haggFin j hj y
    · rw [hf_succ_ge (Nat.le_of_not_lt hj), twoCutModel_def]
      exact le_max_right _ _
  refine ⟨z, fModel, ⟨by simp [z, hz0], hconv_all, hmin_all, hlow_all, hsub_all, hagg_all⟩,
    fun j hj ↦ by simp [z, hj], fun j hj ↦ by simp [fModel, hj]⟩

private theorem isProxSubproblemMinimizer_affine (c : ℝ) (w : E) {ρ : ℝ} (hρ : 0 < ρ)
    (yₖ : E) :
    IsProxSubproblemMinimizer (fun y : E ↦ c + ⟪w, y - yₖ⟫) ρ yₖ (yₖ - ρ⁻¹ • w) := by
  rw [isProxSubproblemMinimizer_iff]
  intro y
  have hprox := affineInner_add_prox_eq w hρ yₖ y
  have hrem : 0 ≤ ρ / 2 * ‖y - (yₖ - ρ⁻¹ • w)‖ ^ 2 := by positivity
  have h1 : ⟪w, y - yₖ⟫ = ⟪w, y⟫ - ⟪w, yₖ⟫ := inner_sub_right w y yₖ
  have h2 : ⟪w, (yₖ - ρ⁻¹ • w) - yₖ⟫ = ⟪w, yₖ - ρ⁻¹ • w⟫ - ⟪w, yₖ⟫ :=
    inner_sub_right w (yₖ - ρ⁻¹ • w) yₖ
  linarith

private def twoCutIterState (f : E → ℝ) (g : E → E) (ρ : ℝ) (yₖ : E) :
    ℕ → E × (E → ℝ) × (E → ℝ)
  | 0 =>
    let f₀ : E → ℝ := fun y ↦ f yₖ + ⟪g yₖ, y - yₖ⟫
    (yₖ - ρ⁻¹ • g yₖ, f₀, f₀)
  | j + 1 =>
    let st := twoCutIterState f g ρ yₖ j
    let fNext := twoCutModel f st.2.2 ρ yₖ st.1 (g st.1)
    let zNext := twoCutModelMin f st.2.2 ρ yₖ st.1 (g st.1)
    (zNext, st.2.2, fNext)

/-- Existence of a concrete two-cut bundle model sequence `(z, fModel)` starting from the tangent
model `fModel 0 y = f yₖ + ⟪g yₖ, y - yₖ⟫` for any convex `M`-smooth function `f` with gradient
`g` and proximal parameter `0 < ρ`. -/
theorem exists_bundleModelSeq_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {M ρ : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g) (hρ : 0 < ρ)
    (yₖ : E) :
    ∃ (z : ℕ → E) (fModel : ℕ → E → ℝ),
      IsBundleModelSeq f ρ yₖ z fModel ∧ fModel 0 = (fun y ↦ f yₖ + ⟪g yₖ, y - yₖ⟫) := by
  let z : ℕ → E := fun j ↦ match j with
    | 0 => yₖ
    | k + 1 => (twoCutIterState f g ρ yₖ k).1
  let fModel : ℕ → E → ℝ := fun j ↦ (twoCutIterState f g ρ yₖ j).2.2
  refine ⟨z, fModel, isBundleModelSeq_twoCutModel hρ rfl
    (fun j ↦ grad_mem_realSubdiff_of_convexOn hconv hsmooth (z j)) rfl (fun _ ↦ rfl) ?_, rfl⟩
  intro j
  cases j with
  | zero => exact isProxSubproblemMinimizer_affine (f yₖ) (g yₖ) hρ yₖ
  | succ k =>
    exact isProxSubproblemMinimizer_twoCutModelMin f (twoCutIterState f g ρ yₖ k).2.2 hρ yₖ
      (twoCutIterState f g ρ yₖ k).1 (g (twoCutIterState f g ρ yₖ k).1)

/-- Convexity of the scaled quadratic `x ↦ (M / 2) * ‖x‖ ^ 2` for `0 ≤ M`. -/
theorem convexOn_half_mul_norm_sq {M : ℝ} (hM : 0 ≤ M) :
    ConvexOn ℝ univ (fun x : E ↦ (M / 2) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
      have h1 : a * ‖x‖ ^ 2 = a * (a + b) * ‖x‖ ^ 2 := by rw [hab, mul_one]
      have h2 : b * ‖y‖ ^ 2 = b * (a + b) * ‖y‖ ^ 2 := by rw [hab, mul_one]
      linarith
    have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
    linarith
  simp only [smul_eq_mul]
  nlinarith

/-- `M`-Lipschitz gradient of `x ↦ (M / 2) * ‖x‖ ^ 2` with gradient `x ↦ M • x` for `0 ≤ M`. -/
theorem hasLipschitzGrad_half_mul_norm_sq {M : ℝ} (hM : 0 ≤ M) :
    TauCeti.HasLipschitzGrad M (fun x : E ↦ (M / 2) * ‖x‖ ^ 2) (fun x : E ↦ M • x) := by
  refine ⟨hM, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_mul M
    convert hd using 1
    · ext z
      ring
    · ext w
      simp
  · rw [show M • x - M • y = M • (x - y) by simp [smul_sub], norm_smul, Real.norm_of_nonneg hM]

/-- Standing-hypothesis non-vacuity witness for the two-cut bundle model sequence: for any
`M > 0`, `ρ > 0`, and center `yₖ : E`, on `f x = (M / 2) * ‖x‖ ^ 2` with gradient
`g x = M • x`, all standing hypotheses hold jointly and there exist `z : ℕ → E` and
`fModel : ℕ → E → ℝ` with `IsBundleModelSeq f ρ yₖ z fModel` and
`fModel 0 = fun y ↦ f yₖ + ⟪g yₖ, y - yₖ⟫`. -/
theorem exists_twoCutBundleModelSeq_nondegenerate {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ)
    (yₖ : E) :
    let f : E → ℝ := fun x ↦ (M / 2) * ‖x‖ ^ 2
    let g : E → E := fun x ↦ M • x
    ConvexOn ℝ univ f ∧
    TauCeti.HasLipschitzGrad M f g ∧
    ∃ (z : ℕ → E) (fModel : ℕ → E → ℝ),
      IsBundleModelSeq f ρ yₖ z fModel ∧ fModel 0 = (fun y ↦ f yₖ + ⟪g yₖ, y - yₖ⟫) :=
  ⟨convexOn_half_mul_norm_sq hM.le, hasLipschitzGrad_half_mul_norm_sq hM.le,
    exists_bundleModelSeq_of_hasLipschitzGrad (convexOn_half_mul_norm_sq hM.le)
      (hasLipschitzGrad_half_mul_norm_sq hM.le) hρ yₖ⟩

end BundleModel

/-- Cumulative inner-plus-outer step count bound from a per-cycle upper bound `C`. -/
theorem sum_add_one_le_mul_of_forall_le {numNullSteps : ℕ → ℕ} {K : ℕ} {C : ℝ}
    (hinner : ∀ k ∈ range K, ((numNullSteps k + 1 : ℕ) : ℝ) ≤ C) :
    ((∑ k ∈ range K, (numNullSteps k + 1) : ℕ) : ℝ) ≤ (K : ℝ) * C := by
  push_cast
  calc ∑ k ∈ range K, ((numNullSteps k : ℝ) + 1)
      ≤ ∑ _k ∈ range K, C := sum_le_sum fun k hk ↦ by simpa using hinner k hk
    _ = (K : ℝ) * C := by simp [sum_const, nsmul_eq_mul]

end Papers.arxiv_2512_04523
