module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Albers, Lael Edwards-Costa, Serge
   Tabachnikov, "Outer length billiards on a large scale", arXiv:2510.08370,
   https://arxiv.org/abs/2510.08370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08370.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exterior Tangent Rays, Auxiliary Circle, and Outer Length Billiard Geometry

This module develops the differential and Euclidean plane geometry of exterior tangent rays,
the auxiliary tangent circle, and the outer length billiard reflection $F$ for a smooth strictly
convex planar oval $\gamma$ parameterized by its $2\pi$-periodic support function $p(\alpha)$.

## Main declarations

- `Papers.arxiv_2510_08370.SupportOval.supportGap`: support discrepancy function
  $\alpha \mapsto \langle A, (\cos\alpha, \sin\alpha) \rangle - p(\alpha)$ together with its first
  and second derivatives and Sturm-comparison lemmas (`sturm_comparison_deriv_neg`,
  `sturm_comparison_deriv_pos`).
- `Papers.arxiv_2510_08370.SupportOval.existsUnique_negTangentAngle`,
  `Papers.arxiv_2510_08370.SupportOval.negTangentAngle_spec`,
  `Papers.arxiv_2510_08370.SupportOval.negTangentAngle_unique`: existence and uniqueness of the
  negative exterior tangent angle $\alpha \in [0, 2\pi)$ for $A \notin \gamma.\mathrm{body}$.
- `Papers.arxiv_2510_08370.SupportOval.existsUnique_posTangentAngle`,
  `Papers.arxiv_2510_08370.SupportOval.posTangentAngle_spec`,
  `Papers.arxiv_2510_08370.SupportOval.posTangentAngle_unique`: existence and uniqueness of the
  positive exterior tangent angle $\alpha' \in (\alpha, \alpha + \pi)$ for
  $A \notin \gamma.\mathrm{body}$.
- `Papers.arxiv_2510_08370.SupportOval.sub_negTangentPt_eq`,
  `Papers.arxiv_2510_08370.SupportOval.posTangentPt_sub_eq`,
  `Papers.arxiv_2510_08370.SupportOval.tangentAngle_mem_Ioo`,
  `Papers.arxiv_2510_08370.SupportOval.auxCircleRadius_pos`,
  `Papers.arxiv_2510_08370.SupportOval.dist_auxCircleCenter_posTangentPt`: ray decompositions
  along the tangent segments and positivity of the interior angle and auxiliary circle radius.
- `Papers.arxiv_2510_08370.SupportOval.existsUnique_outTangentAngle`,
  `Papers.arxiv_2510_08370.SupportOval.outTangentAngle_spec`,
  `Papers.arxiv_2510_08370.SupportOval.outerLengthBilliard_ray_param`,
  `Papers.arxiv_2510_08370.SupportOval.negTangentPt_outerLengthBilliard`,
  `Papers.arxiv_2510_08370.SupportOval.auxCircle_negTangent_contact`,
  `Papers.arxiv_2510_08370.SupportOval.auxCircle_outTangent_contact`: existence and uniqueness of
  the outgoing tangent angle $\alpha'' \in (\alpha', \alpha' + \pi)$, forward ray parameterization
  of $F(A)$, tangency updates for $F(A)$, and equal-tangent-segment identities to the auxiliary
  circle.

## Source correspondence

- `Fourth_v3.tex` (`arXiv:2510.08370`, Section 1 lines 110–127,
  Section 2 lines 167–173 and 236–244, Section 5 lines 1062–1074 and 1115–1125): geometric
  construction of the outer length billiard reflection $F$ via the auxiliary circle tangent to
  $\gamma$ at $x'$ and to the ray $Ax$, outward normal angle parameterization
  $0 < \alpha' - \alpha < \pi$, and equal tangent segments from external points to the auxiliary
  circle.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology ConvexBody

namespace Papers.arxiv_2510_08370


namespace SupportOval

variable (γ : SupportOval)

/-! ### Support Discrepancy Function and Sturm Comparison -/

/-- Support discrepancy $\langle A, (\cos\alpha, \sin\alpha) \rangle - p(\alpha)$ measuring the
signed distance from $A$ to the supporting line of $\gamma$ with outward normal angle $\alpha$. -/
noncomputable def supportGap (A : EuclideanSpace ℝ (Fin 2)) (α : ℝ) : ℝ :=
  inner ℝ A (planarUnitVec α) - γ.support α

/-- Definitional unfolding of `SupportOval.supportGap`. -/
theorem supportGap_def (A : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    γ.supportGap A α = inner ℝ A (planarUnitVec α) - γ.support α := (rfl)

/-- $2\pi$-periodicity of `SupportOval.supportGap`. -/
theorem periodic_supportGap (A : EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (γ.supportGap A) (2 * Real.pi) := by
  intro α
  simp [supportGap_def, γ.periodic_support α]

/-- Continuity of `SupportOval.supportGap A`. -/
theorem continuous_supportGap (A : EuclideanSpace ℝ (Fin 2)) :
    Continuous (γ.supportGap A) := by
  have hp0 : ContDiff ℝ 0 γ.support := γ.contDiff_support.of_le zero_le_three
  have hdir : Continuous planarUnitVec :=
    Differentiable.continuous fun α ↦ (hasDerivAt_planarUnitVec α).differentiableAt
  exact (continuous_const.inner hdir).sub hp0.continuous

/-- First derivative of `supportGap`:
$\frac{d}{d\alpha}(\langle A, \mathrm{planarUnitVec}\ \alpha \rangle - p(\alpha)) =
\langle A - \gamma(\alpha), \mathrm{planarTangentVec}\ \alpha \rangle$. -/
theorem hasDerivAt_supportGap (A : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    HasDerivAt (γ.supportGap A)
      (inner ℝ (A - planarSupportCurve γ.support α) (planarTangentVec α)) α := by
  have hp1 : ContDiff ℝ 1 γ.support := γ.contDiff_support.of_le (by norm_num)
  have h1 := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) A).hasFDerivAt.comp_hasDerivAt
    α (hasDerivAt_planarUnitVec α)
  have h2 := (hp1.differentiable one_ne_zero α).hasDerivAt
  convert h1.sub h2 using 1
  · ext t
    simp [supportGap_def, InnerProductSpace.toDual_apply_apply]
  · rw [InnerProductSpace.toDual_apply_apply, inner_sub_left,
      γ.inner_planarSupportCurve_planarTangentVec α]

/-- Derivative formula for `SupportOval.supportGap A`. -/
theorem deriv_supportGap (A : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    deriv (γ.supportGap A) α = inner ℝ (A - planarSupportCurve γ.support α) (planarTangentVec α) :=
  (γ.hasDerivAt_supportGap A α).deriv

/-- $2\pi$-periodicity of `deriv (γ.supportGap A)`. -/
theorem periodic_deriv_supportGap (A : EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (deriv (γ.supportGap A)) (2 * Real.pi) := by
  intro α
  simp [deriv_supportGap, γ.periodic_planarSupportCurve α]

/-- Second derivative of `supportGap`:
$\frac{d^2}{d\alpha^2}(\langle A, \mathrm{planarUnitVec}\ \alpha \rangle - p(\alpha)) =
-\rho(\alpha) - \mathrm{supportGap}\ \gamma\ A\ \alpha$. -/
theorem hasDerivAt_deriv_supportGap (A : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    HasDerivAt (deriv (γ.supportGap A)) (-γ.radiusOfCurvature α - γ.supportGap A α) α := by
  have hp2 : ContDiff ℝ 2 γ.support := γ.contDiff_support.of_le (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv γ.support) := (contDiff_succ_iff_deriv.mp hp2).2.2
  have h1 := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) A).hasFDerivAt.comp_hasDerivAt
    α (hasDerivAt_planarTangentVec α)
  have h2 := (hd1.differentiable one_ne_zero α).hasDerivAt
  convert h1.sub h2 using 1
  · ext t
    rw [γ.deriv_supportGap A t, inner_sub_left, γ.inner_planarSupportCurve_planarTangentVec t]
    simp [InnerProductSpace.toDual_apply_apply]
  · rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, radiusOfCurvature_def,
      supportGap_def]
    ring

/-- Continuity of `deriv (γ.supportGap A)`. -/
theorem continuous_deriv_supportGap (A : EuclideanSpace ℝ (Fin 2)) :
    Continuous (deriv (γ.supportGap A)) :=
  Differentiable.continuous fun α ↦ (γ.hasDerivAt_deriv_supportGap A α).differentiableAt

/-- Sturm comparison on `(α₁, α₂)` of length `< π`: if `supportGap` vanishes at `α₁` and `α₂`,
then its derivative at `α₂` is strictly negative. -/
theorem sturm_comparison_deriv_neg (A : EuclideanSpace ℝ (Fin 2)) {α₁ α₂ : ℝ}
    (hpos : 0 < α₂ - α₁) (hlt : α₂ - α₁ < Real.pi)
    (hz₁ : γ.supportGap A α₁ = 0) (hz₂ : γ.supportGap A α₂ = 0) :
    deriv (γ.supportGap A) α₂ < 0 := by
  let W : ℝ → ℝ := fun α ↦
    deriv (γ.supportGap A) α * Real.sin (α - α₁) - γ.supportGap A α * Real.cos (α - α₁)
  have hW_deriv : ∀ α : ℝ, HasDerivAt W (-γ.radiusOfCurvature α * Real.sin (α - α₁)) α := by
    intro α
    have hshift : HasDerivAt (fun t : ℝ ↦ t - α₁) 1 α := (hasDerivAt_id' α).sub_const α₁
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t - α₁)) (Real.cos (α - α₁)) α := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (α - α₁)).comp α hshift
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t - α₁)) (-Real.sin (α - α₁)) α := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (α - α₁)).comp α hshift
    have hterm1 := (γ.hasDerivAt_deriv_supportGap A α).mul hsin
    have hterm2 := (γ.hasDerivAt_supportGap A α).mul hcos
    convert hterm1.sub hterm2 using 1
    rw [γ.deriv_supportGap A α]
    ring
  have hW_anti : StrictAntiOn W (Icc α₁ α₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc α₁ α₂)
      (Differentiable.continuous fun α ↦ (hW_deriv α).differentiableAt).continuousOn ?_
    intro α hα
    rw [interior_Icc] at hα
    rw [(hW_deriv α).deriv]
    have hsin_pos : 0 < Real.sin (α - α₁) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, hlt])
    have hρ : 0 < γ.radiusOfCurvature α := γ.radiusOfCurvature_pos α
    nlinarith
  have hltW : W α₂ < W α₁ :=
    hW_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hW1 : W α₁ = 0 := by simp [W, hz₁]
  have hW2 : W α₂ = deriv (γ.supportGap A) α₂ * Real.sin (α₂ - α₁) := by simp [W, hz₂]
  have hsin2 : 0 < Real.sin (α₂ - α₁) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  rw [hW1, hW2] at hltW
  nlinarith

/-- Symmetric Sturm comparison on `(α₁, α₂)` of length `< π`: if `supportGap` vanishes at `α₁`
and `α₂`, then its derivative at `α₁` is strictly positive. -/
theorem sturm_comparison_deriv_pos (A : EuclideanSpace ℝ (Fin 2)) {α₁ α₂ : ℝ}
    (hpos : 0 < α₂ - α₁) (hlt : α₂ - α₁ < Real.pi)
    (hz₁ : γ.supportGap A α₁ = 0) (hz₂ : γ.supportGap A α₂ = 0) :
    0 < deriv (γ.supportGap A) α₁ := by
  let W : ℝ → ℝ := fun α ↦
    deriv (γ.supportGap A) α * Real.sin (α - α₂) - γ.supportGap A α * Real.cos (α - α₂)
  have hW_deriv : ∀ α : ℝ, HasDerivAt W (-γ.radiusOfCurvature α * Real.sin (α - α₂)) α := by
    intro α
    have hshift : HasDerivAt (fun t : ℝ ↦ t - α₂) 1 α := (hasDerivAt_id' α).sub_const α₂
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t - α₂)) (Real.cos (α - α₂)) α := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (α - α₂)).comp α hshift
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t - α₂)) (-Real.sin (α - α₂)) α := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (α - α₂)).comp α hshift
    have hterm1 := (γ.hasDerivAt_deriv_supportGap A α).mul hsin
    have hterm2 := (γ.hasDerivAt_supportGap A α).mul hcos
    convert hterm1.sub hterm2 using 1
    rw [γ.deriv_supportGap A α]
    ring
  have hW_mono : StrictMonoOn W (Icc α₁ α₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc α₁ α₂)
      (Differentiable.continuous fun α ↦ (hW_deriv α).differentiableAt).continuousOn ?_
    intro α hα
    rw [interior_Icc] at hα
    rw [(hW_deriv α).deriv]
    have hsin_neg : Real.sin (α - α₂) < 0 := by
      have hp : 0 < Real.sin (α₂ - α) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.2]) (by linarith [hα.1, hlt])
      have harg : -(α - α₂) = α₂ - α := by ring
      have heq : Real.sin (α - α₂) = -Real.sin (α₂ - α) := by
        rw [← harg, Real.sin_neg, neg_neg]
      linarith
    have hρ : 0 < γ.radiusOfCurvature α := γ.radiusOfCurvature_pos α
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hρ) hsin_neg
  have hltW : W α₁ < W α₂ :=
    hW_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hW2 : W α₂ = 0 := by simp [W, hz₂]
  have hW1 : W α₁ = deriv (γ.supportGap A) α₁ * Real.sin (α₁ - α₂) := by simp [W, hz₁]
  have hsin1 : Real.sin (α₁ - α₂) < 0 := by
    have hp : 0 < Real.sin (α₂ - α₁) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
    have harg : -(α₁ - α₂) = α₂ - α₁ := by ring
    have heq : Real.sin (α₁ - α₂) = -Real.sin (α₂ - α₁) := by
      rw [← harg, Real.sin_neg, neg_neg]
    linarith
  rw [hW1, hW2] at hltW
  nlinarith

/-! ### Private Helpers for Root Isolation and Angle Shifting -/

private lemma neg_one_lt_cos_of_pos_lt_pi {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi) :
    -1 < Real.cos x := by
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
  have hsq := Real.cos_sq_add_sin_sq x
  nlinarith [sq_nonneg (Real.cos x + 1)]

private lemma exists_shift_mem_Ico_two_pi (a t : ℝ) :
    ∃ k : ℤ, t - k * (2 * Real.pi) ∈ Ico a (a + 2 * Real.pi) := by
  refine ⟨⌊(t - a) / (2 * Real.pi)⌋, ?_, ?_⟩
  · have h1 := Int.floor_le ((t - a) / (2 * Real.pi))
    have h2 : 0 < 2 * Real.pi := by positivity
    have h3 := (mul_le_mul_iff_of_pos_right h2).mpr h1
    rw [div_mul_cancel₀ _ h2.ne'] at h3
    linarith
  · have h1 := Int.lt_floor_add_one ((t - a) / (2 * Real.pi))
    have h2 : 0 < 2 * Real.pi := by positivity
    have h3 := (mul_lt_mul_iff_of_pos_right h2).mpr h1
    rw [div_mul_cancel₀ _ h2.ne'] at h3
    linarith

private lemma deriv_supportGap_ne_zero_of_pos_right {A : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a < b) (hza : γ.supportGap A a = 0) (hpos : ∀ t ∈ Ioc a b, 0 < γ.supportGap A t) :
    deriv (γ.supportGap A) a ≠ 0 := by
  intro hd0
  have h2 := (γ.hasDerivAt_deriv_supportGap A a).tendsto_slope_zero
  rw [hd0, hza] at h2
  have hρ : 0 < γ.radiusOfCurvature a := γ.radiusOfCurvature_pos a
  have hev := h2.eventually_lt_const (by linarith : -γ.radiusOfCurvature a - 0 < 0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let c := a + min (δ / 2) ((b - a) / 2)
  have hac : a < c := by
    have : 0 < min (δ / 2) ((b - a) / 2) := lt_min (by positivity) (by linarith)
    linarith
  have hcb : c < b := by
    have : min (δ / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
    linarith
  have hanti : StrictAntiOn (γ.supportGap A) (Icc a c) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a c)
      (γ.continuous_supportGap A).continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    have hdist : dist (t - a) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [ht.1])]
      have : min (δ / 2) ((b - a) / 2) ≤ δ / 2 := min_le_left _ _
      linarith [ht.2]
    have hsl := hball hdist (sub_ne_zero.mpr (by linarith [ht.1]))
    have hadd : a + (t - a) = t := add_sub_cancel a t
    rw [hadd, smul_eq_mul, sub_zero] at hsl
    have hinv : 0 < (t - a)⁻¹ := inv_pos.mpr (by linarith [ht.1])
    nlinarith
  have hlt := hanti ⟨le_rfl, hac.le⟩ ⟨hac.le, le_rfl⟩ hac
  have hpc := hpos c ⟨hac, hcb.le⟩
  linarith

private lemma deriv_supportGap_ne_zero_of_pos_left {A : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a < b) (hzb : γ.supportGap A b = 0) (hpos : ∀ t ∈ Ico a b, 0 < γ.supportGap A t) :
    deriv (γ.supportGap A) b ≠ 0 := by
  intro hd0
  have h2 := (γ.hasDerivAt_deriv_supportGap A b).tendsto_slope_zero
  rw [hd0, hzb] at h2
  have hρ : 0 < γ.radiusOfCurvature b := γ.radiusOfCurvature_pos b
  have hev := h2.eventually_lt_const (by linarith : -γ.radiusOfCurvature b - 0 < 0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let c := b - min (δ / 2) ((b - a) / 2)
  have hcb : c < b := by
    have : 0 < min (δ / 2) ((b - a) / 2) := lt_min (by positivity) (by linarith)
    linarith
  have hac : a < c := by
    have : min (δ / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
    linarith
  have hmono : StrictMonoOn (γ.supportGap A) (Icc c b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc c b)
      (γ.continuous_supportGap A).continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    have hdist : dist (t - b) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith [ht.2])]
      have : min (δ / 2) ((b - a) / 2) ≤ δ / 2 := min_le_left _ _
      linarith [ht.1]
    have hsl := hball hdist (sub_ne_zero.mpr (by linarith [ht.2]))
    have hadd : b + (t - b) = t := add_sub_cancel b t
    rw [hadd, smul_eq_mul, sub_zero] at hsl
    have hinv : (t - b)⁻¹ < 0 := inv_lt_zero.mpr (by linarith [ht.2])
    nlinarith
  have hlt := hmono ⟨le_rfl, hcb.le⟩ ⟨hcb.le, le_rfl⟩ hcb
  have hpc := hpos c ⟨hac.le, hcb⟩
  linarith

/-! ### Existence and Uniqueness of Exterior Tangent Angles -/

/-- A point $A$ lies outside `planarSupportBody γ.support γ.isPlanarSupportFun` iff
`γ.supportGap A` takes a strictly positive
value in at least one direction. -/
theorem not_mem_body_iff_exists_supportGap_pos {A : EuclideanSpace ℝ (Fin 2)} :
    A ∉ planarSupportBody γ.support γ.isPlanarSupportFun ↔ ∃ θ₀ : ℝ, 0 < γ.supportGap A θ₀ := by
  rw [mem_planarSupportBody]
  push Not
  simp only [supportGap_def, sub_pos]

/-- For every exterior point $A \notin \gamma.\mathrm{body}$, there exists a unique negative
tangent angle $\alpha \in [0, 2\pi)$ where $\langle A, (\cos\alpha, \sin\alpha) \rangle = p(\alpha)$
and $\langle A - \gamma(\alpha), (-\sin\alpha, \cos\alpha) \rangle > 0$. -/
theorem existsUnique_negTangentAngle {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    ∃! α ∈ Ico 0 (2 * Real.pi),
      inner ℝ A (planarUnitVec α) = γ.support α ∧
      0 < inner ℝ (A - planarSupportCurve γ.support α) (planarTangentVec α) := by
  obtain ⟨θ₀, hθ₀⟩ := (γ.not_mem_body_iff_exists_supportGap_pos).mp hA
  have hneg_pi : γ.supportGap A (θ₀ - Real.pi) < 0 := by
    have hper : θ₀ + Real.pi = (θ₀ - Real.pi) + 2 * Real.pi := by ring
    have h1 : γ.supportGap A (θ₀ - Real.pi) = γ.supportGap A (θ₀ + Real.pi) := by
      rw [hper, γ.periodic_supportGap A]
    rw [h1, supportGap_def, planarUnitVec_add_pi, inner_neg_right]
    rw [supportGap_def] at hθ₀
    linarith [γ.support_pos θ₀, γ.support_pos (θ₀ + Real.pi)]
  let S : Set ℝ := Icc (θ₀ - Real.pi) θ₀ ∩ {t | γ.supportGap A t = 0}
  have hS_ne : S.Nonempty := by
    have hmem : (0 : ℝ) ∈ Icc (γ.supportGap A (θ₀ - Real.pi)) (γ.supportGap A θ₀) :=
      ⟨hneg_pi.le, hθ₀.le⟩
    obtain ⟨t, ht1, ht2⟩ := intermediate_value_Icc (by linarith [Real.pi_pos])
      (γ.continuous_supportGap A).continuousOn hmem
    exact ⟨t, ht1, ht2⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_eq (γ.continuous_supportGap A) continuous_const)
  have hS_bdd : BddAbove S := ⟨θ₀, fun _ hx ↦ hx.1.2⟩
  set α₀ := sSup S
  have hα₀_mem : α₀ ∈ S := hS_closed.closure_eq ▸ csSup_mem_closure hS_ne hS_bdd
  have hα₀_lt : α₀ < θ₀ := by
    refine lt_of_le_of_ne hα₀_mem.1.2 ?_
    intro heq
    have h0 : γ.supportGap A θ₀ = 0 := heq ▸ hα₀_mem.2
    linarith [h0, hθ₀]
  have hpos_right : ∀ t ∈ Ioc α₀ θ₀, 0 < γ.supportGap A t := by
    intro t ht
    by_contra hle
    push Not at hle
    have hmem : (0 : ℝ) ∈ Icc (γ.supportGap A t) (γ.supportGap A θ₀) := ⟨hle, hθ₀.le⟩
    obtain ⟨s, hs1, hs2⟩ :=
      intermediate_value_Icc ht.2 (γ.continuous_supportGap A).continuousOn hmem
    have hs_in : s ∈ S := ⟨⟨hα₀_mem.1.1.trans (ht.1.le.trans hs1.1), hs1.2⟩, hs2⟩
    have hs_le : s ≤ α₀ := le_csSup hS_bdd hs_in
    linarith [ht.1, hs1.1]
  have hd_nonneg : 0 ≤ deriv (γ.supportGap A) α₀ := by
    rw [γ.deriv_supportGap A α₀]
    have hlim := (γ.hasDerivAt_supportGap A α₀).tendsto_slope_zero
    have hα₀_zero : γ.supportGap A α₀ = 0 := hα₀_mem.2
    rw [hα₀_zero] at hlim
    have hlim_pos :=
      hlim.mono_left (nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ht.ne'))
    refine ge_of_tendsto hlim_pos ?_
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨θ₀ - α₀, sub_pos.mpr hα₀_lt, fun s hdist hs_pos ↦ ?_⟩
    rw [mem_Ioi] at hs_pos
    change 0 ≤ s⁻¹ * (γ.supportGap A (α₀ + s) - 0)
    rw [sub_zero]
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hdist
    have hpos_t := hpos_right (α₀ + s) ⟨by linarith, by linarith⟩
    exact mul_nonneg (inv_nonneg.mpr hs_pos.le) hpos_t.le
  have hd_pos : 0 < deriv (γ.supportGap A) α₀ :=
    lt_of_le_of_ne hd_nonneg (Ne.symm (γ.deriv_supportGap_ne_zero_of_pos_right hα₀_lt
      hα₀_mem.2 hpos_right))
  obtain ⟨k, hk⟩ := exists_shift_mem_Ico_two_pi 0 α₀
  set α := α₀ - k * (2 * Real.pi)
  have hper_f : γ.supportGap A α = γ.supportGap A α₀ := by
    have := (γ.periodic_supportGap A).int_mul (-k) α₀
    simpa [α, sub_eq_add_neg, neg_mul] using this
  have hper_df : deriv (γ.supportGap A) α = deriv (γ.supportGap A) α₀ := by
    have := (γ.periodic_deriv_supportGap A).int_mul (-k) α₀
    simpa [α, sub_eq_add_neg, neg_mul] using this
  refine ⟨α, ⟨by simpa using hk, ?_, ?_⟩, ?_⟩
  · have h0 : γ.supportGap A α = 0 := hper_f.trans hα₀_mem.2
    rw [supportGap_def, sub_eq_zero] at h0
    exact h0
  · rw [← γ.deriv_supportGap A α, hper_df]
    exact hd_pos
  · intro β ⟨hβ_mem, hβ_supp, hβ_pos⟩
    have hβ_zero : γ.supportGap A β = 0 := by rw [supportGap_def, hβ_supp, sub_self]
    have hα_zero : γ.supportGap A α = 0 := hper_f.trans hα₀_mem.2
    have hβ_df : 0 < deriv (γ.supportGap A) β := by rwa [γ.deriv_supportGap A β]
    have hα_df : 0 < deriv (γ.supportGap A) α := by rwa [hper_df]
    by_contra hne
    have hpair : ∀ x y : ℝ, x ∈ Ico 0 (2 * Real.pi) → y ∈ Ico 0 (2 * Real.pi) →
        x < y → γ.supportGap A x = 0 → γ.supportGap A y = 0 →
        0 < deriv (γ.supportGap A) x → 0 < deriv (γ.supportGap A) y → False := by
      intro x y hx hy hxy hzx hzy hdx hdy
      by_cases hlt_pi : y - x < Real.pi
      · have hneg := γ.sturm_comparison_deriv_neg A (sub_pos.mpr hxy) hlt_pi hzx hzy
        linarith
      · push Not at hlt_pi
        let x' := x + 2 * Real.pi
        have hzx' : γ.supportGap A x' = 0 := by
          dsimp only [x']; rw [γ.periodic_supportGap A, hzx]
        have hdx' : 0 < deriv (γ.supportGap A) x' := by
          dsimp only [x']; rw [γ.periodic_deriv_supportGap A]; exact hdx
        by_cases heq_pi : y - x = Real.pi
        · have hyx : y = x + Real.pi := by linarith
          rw [hyx, supportGap_def, planarUnitVec_add_pi, inner_neg_right] at hzy
          rw [supportGap_def, sub_eq_zero] at hzx
          linarith [γ.support_pos x, γ.support_pos (x + Real.pi)]
        · have hgt_pi : Real.pi < y - x := lt_of_le_of_ne hlt_pi (Ne.symm heq_pi)
          have hpos' : 0 < x' - y := by dsimp only [x']; linarith [hx.1, hy.2]
          have hlt' : x' - y < Real.pi := by dsimp only [x']; linarith
          have hneg := γ.sturm_comparison_deriv_neg A hpos' hlt' hzy hzx'
          linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpair β α hβ_mem (by simpa using hk) hlt hβ_zero hα_zero hβ_df hα_df
    · exact hpair α β (by simpa using hk) hβ_mem hgt hα_zero hβ_zero hα_df hβ_df

/-- Specification of the negative exterior tangent angle `γ.negTangentAngle A` for
$A \notin \gamma.\mathrm{body}$. -/
theorem negTangentAngle_spec {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    γ.negTangentAngle A ∈ Ico 0 (2 * Real.pi) ∧
    inner ℝ A (planarUnitVec (γ.negTangentAngle A)) = γ.support (γ.negTangentAngle A) ∧
    0 < inner ℝ (A - γ.negTangentPt A) (planarTangentVec (γ.negTangentAngle A)) := by
  have hex := (γ.existsUnique_negTangentAngle hA).exists
  rw [negTangentPt_def, negTangentAngle_def]
  exact Classical.epsilon_spec hex

/-- Uniqueness of the negative exterior tangent angle in $[0, 2\pi)$ for
$A \notin \gamma.\mathrm{body}$. -/
theorem negTangentAngle_unique {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun)
    {α : ℝ} (hmem : α ∈ Ico 0 (2 * Real.pi))
    (hsupp : inner ℝ A (planarUnitVec α) = γ.support α)
    (hpos : 0 < inner ℝ (A - planarSupportCurve γ.support α) (planarTangentVec α)) :
    α = γ.negTangentAngle A := by
  obtain ⟨hmem₀, hsupp₀, hpos₀⟩ := γ.negTangentAngle_spec hA
  rw [negTangentPt_def] at hpos₀
  exact (γ.existsUnique_negTangentAngle hA).unique ⟨hmem, hsupp, hpos⟩ ⟨hmem₀, hsupp₀, hpos₀⟩

/-- For every exterior point $A \notin \gamma.\mathrm{body}$, there exists a unique positive
tangent angle $\alpha' \in (\alpha, \alpha + \pi)$, where
$\alpha = \gamma.\mathrm{negTangentAngle}\ A$, such that
$\langle A, (\cos\alpha', \sin\alpha') \rangle = p(\alpha')$ and
$\langle A - \gamma(\alpha'), (-\sin\alpha', \cos\alpha') \rangle < 0$. -/
theorem existsUnique_posTangentAngle {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    ∃! α' ∈ Ioo (γ.negTangentAngle A) (γ.negTangentAngle A + Real.pi),
      inner ℝ A (planarUnitVec α') = γ.support α' ∧
      inner ℝ (A - planarSupportCurve γ.support α') (planarTangentVec α') < 0 := by
  obtain ⟨_, hsupp_α, hpos_α⟩ := γ.negTangentAngle_spec hA
  rw [negTangentPt_def] at hpos_α
  set α := γ.negTangentAngle A
  have hz_α : γ.supportGap A α = 0 := by rw [supportGap_def, hsupp_α, sub_self]
  have hd_α : 0 < deriv (γ.supportGap A) α := by rwa [γ.deriv_supportGap A α]
  have hneg_pi : γ.supportGap A (α + Real.pi) < 0 := by
    rw [supportGap_def, planarUnitVec_add_pi, inner_neg_right, hsupp_α]
    linarith [γ.support_pos α, γ.support_pos (α + Real.pi)]
  have hlim := (γ.hasDerivAt_supportGap A α).tendsto_slope_zero
  rw [hz_α] at hlim
  have hev := hlim.eventually_const_lt
    (by linarith : (0 : ℝ) < inner ℝ (A - planarSupportCurve γ.support α) (planarTangentVec α))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let t₁ := α + min (δ / 2) (Real.pi / 2)
  have ht₁_gt : α < t₁ := by
    have : 0 < min (δ / 2) (Real.pi / 2) := lt_min (by positivity) (by positivity)
    linarith
  have ht₁_lt : t₁ < α + Real.pi := by
    have : min (δ / 2) (Real.pi / 2) ≤ Real.pi / 2 := min_le_right _ _
    linarith [Real.pi_pos]
  have ht₁_pos : 0 < γ.supportGap A t₁ := by
    have hdist : dist (t₁ - α) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      have : min (δ / 2) (Real.pi / 2) ≤ δ / 2 := min_le_left _ _
      linarith
    have hsl := hball hdist (sub_ne_zero.mpr (by linarith))
    have hadd : α + (t₁ - α) = t₁ := add_sub_cancel α t₁
    rw [hadd, smul_eq_mul, sub_zero] at hsl
    have hsub : 0 < t₁ - α := by linarith
    have hinv : 0 < (t₁ - α)⁻¹ := inv_pos.mpr hsub
    nlinarith
  let S : Set ℝ := Icc t₁ (α + Real.pi) ∩ {t | γ.supportGap A t = 0}
  have hS_ne : S.Nonempty := by
    obtain ⟨t, ht1, ht2⟩ := intermediate_value_Icc' (by linarith : t₁ ≤ α + Real.pi)
      (γ.continuous_supportGap A).continuousOn ⟨hneg_pi.le, ht₁_pos.le⟩
    exact ⟨t, ht1, ht2⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_eq (γ.continuous_supportGap A) continuous_const)
  have hS_bdd : BddBelow S := ⟨t₁, fun _ hx ↦ hx.1.1⟩
  set α' := sInf S
  have hα'_mem : α' ∈ S := hS_closed.closure_eq ▸ csInf_mem_closure hS_ne hS_bdd
  have hα'_gt_t₁ : t₁ < α' := by
    refine lt_of_le_of_ne hα'_mem.1.1 ?_
    intro heq
    have h0 : γ.supportGap A t₁ = 0 := heq ▸ hα'_mem.2
    linarith [h0, ht₁_pos]
  have hα'_lt_pi : α' < α + Real.pi := by
    refine lt_of_le_of_ne hα'_mem.1.2 ?_
    intro heq
    have h0 : γ.supportGap A (α + Real.pi) = 0 := heq ▸ hα'_mem.2
    linarith [h0, hneg_pi]
  have hpos_left : ∀ t ∈ Ico t₁ α', 0 < γ.supportGap A t := by
    intro t ht
    by_contra hle
    push Not at hle
    obtain ⟨s, hs1, hs2⟩ := intermediate_value_Icc' ht.1
      (γ.continuous_supportGap A).continuousOn ⟨hle, ht₁_pos.le⟩
    have hs_le : α' ≤ s :=
      csInf_le hS_bdd ⟨⟨hs1.1, hs1.2.trans (ht.2.le.trans hα'_mem.1.2)⟩, hs2⟩
    linarith [ht.2, hs1.2]
  have hd_nonpos : deriv (γ.supportGap A) α' ≤ 0 := by
    rw [γ.deriv_supportGap A α']
    have hlim' := (γ.hasDerivAt_supportGap A α').tendsto_slope_zero
    have hα'_zero : γ.supportGap A α' = 0 := hα'_mem.2
    rw [hα'_zero] at hlim'
    have hlim_neg :=
      hlim'.mono_left (nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Iio (0 : ℝ)) ↦ ht.ne))
    refine le_of_tendsto hlim_neg ?_
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨α' - t₁, sub_pos.mpr hα'_gt_t₁, fun s hdist hs_neg ↦ ?_⟩
    rw [mem_Iio] at hs_neg
    change s⁻¹ * (γ.supportGap A (α' + s) - 0) ≤ 0
    rw [sub_zero]
    rw [Real.dist_eq, sub_zero, abs_of_neg hs_neg] at hdist
    have hpos_t := hpos_left (α' + s) ⟨by linarith, by linarith⟩
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hs_neg.le) hpos_t.le
  have hd_neg : deriv (γ.supportGap A) α' < 0 :=
    lt_of_le_of_ne hd_nonpos (γ.deriv_supportGap_ne_zero_of_pos_left hα'_gt_t₁
      hα'_mem.2 hpos_left)
  refine ⟨α', ⟨⟨ht₁_gt.trans hα'_gt_t₁, hα'_lt_pi⟩, ?_, ?_⟩, ?_⟩
  · have h0 : γ.supportGap A α' = 0 := hα'_mem.2
    rw [supportGap_def, sub_eq_zero] at h0
    exact h0
  · rwa [← γ.deriv_supportGap A α']
  · intro β ⟨hβ_mem, hβ_supp, _⟩
    have hβ_zero : γ.supportGap A β = 0 := by rw [supportGap_def, hβ_supp, sub_self]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := γ.sturm_comparison_deriv_neg A (sub_pos.mpr hβ_mem.1)
        (by linarith [hβ_mem.2]) hz_α hβ_zero
      have h2 := γ.sturm_comparison_deriv_pos A (sub_pos.mpr hlt)
        (by linarith [hβ_mem.1, hα'_lt_pi]) hβ_zero hα'_mem.2
      linarith
    · have h1 := γ.sturm_comparison_deriv_neg A (sub_pos.mpr (ht₁_gt.trans hα'_gt_t₁))
        (by linarith [hα'_lt_pi]) hz_α hα'_mem.2
      have h2 := γ.sturm_comparison_deriv_pos A (sub_pos.mpr hgt)
        (by linarith [ht₁_gt, hα'_gt_t₁, hβ_mem.2]) hα'_mem.2 hβ_zero
      linarith

/-- Specification of the positive exterior tangent angle `γ.posTangentAngle A` for
$A \notin \gamma.\mathrm{body}$. -/
theorem posTangentAngle_spec {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    γ.posTangentAngle A ∈ Ioo (γ.negTangentAngle A) (γ.negTangentAngle A + Real.pi) ∧
    inner ℝ A (planarUnitVec (γ.posTangentAngle A)) = γ.support (γ.posTangentAngle A) ∧
    inner ℝ (A - γ.posTangentPt A) (planarTangentVec (γ.posTangentAngle A)) < 0 := by
  have hex := (γ.existsUnique_posTangentAngle hA).exists
  rw [posTangentPt_def, posTangentAngle_def]
  exact Classical.epsilon_spec hex

/-- Uniqueness of the positive exterior tangent angle in
$(\gamma.\mathrm{negTangentAngle}\ A, \gamma.\mathrm{negTangentAngle}\ A + \pi)$ for
$A \notin \gamma.\mathrm{body}$. -/
theorem posTangentAngle_unique {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun)
    {α' : ℝ} (hmem : α' ∈ Ioo (γ.negTangentAngle A) (γ.negTangentAngle A + Real.pi))
    (hsupp : inner ℝ A (planarUnitVec α') = γ.support α')
    (hneg : inner ℝ (A - planarSupportCurve γ.support α') (planarTangentVec α') < 0) :
    α' = γ.posTangentAngle A := by
  obtain ⟨hmem₀, hsupp₀, hneg₀⟩ := γ.posTangentAngle_spec hA
  rw [posTangentPt_def] at hneg₀
  exact (γ.existsUnique_posTangentAngle hA).unique ⟨hmem, hsupp, hneg⟩ ⟨hmem₀, hsupp₀, hneg₀⟩

/-! ### Ray Decomposition, Interior Angle, and Auxiliary Circle Radius -/

/-- Forward tangent ray decomposition from the negative tangency point $x = \gamma(\alpha)$ to $A$:
$A - x = |Ax| (-\sin\alpha, \cos\alpha)$ with $|Ax| > 0$. -/
theorem sub_negTangentPt_eq {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    A - γ.negTangentPt A = dist A (γ.negTangentPt A) • planarTangentVec (γ.negTangentAngle A) ∧
    0 < dist A (γ.negTangentPt A) := by
  obtain ⟨_, hsupp, hpos⟩ := γ.negTangentAngle_spec hA
  set α := γ.negTangentAngle A
  set s := inner ℝ (A - γ.negTangentPt A) (planarTangentVec α)
  have hdir : inner ℝ (A - γ.negTangentPt A) (planarUnitVec α) = 0 := by
    rw [inner_sub_left, hsupp, negTangentPt_def, inner_planarSupportCurve_planarUnitVec,
      sub_self]
  have hvec : A - γ.negTangentPt A = s • planarTangentVec α := by
    have hb := decom_basis α (A - γ.negTangentPt A)
    rw [hdir, zero_smul, zero_add] at hb
    exact hb
  have hdist : dist A (γ.negTangentPt A) = s := by
    rw [dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
      norm_planarTangentVec, mul_one]
  exact ⟨by rw [hdist]; exact hvec, by rw [hdist]; exact hpos⟩

/-- Forward tangent ray decomposition from $A$ to the positive tangency point
$x' = \gamma(\alpha')$: $x' - A = |Ax'| (-\sin\alpha', \cos\alpha')$ with $|Ax'| > 0$. -/
theorem posTangentPt_sub_eq {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    γ.posTangentPt A - A = dist A (γ.posTangentPt A) • planarTangentVec (γ.posTangentAngle A) ∧
    0 < dist A (γ.posTangentPt A) := by
  obtain ⟨_, hsupp, hneg⟩ := γ.posTangentAngle_spec hA
  set α' := γ.posTangentAngle A
  set s := -inner ℝ (A - γ.posTangentPt A) (planarTangentVec α')
  have hs_pos : 0 < s := neg_pos.mpr hneg
  have hdir : inner ℝ (A - γ.posTangentPt A) (planarUnitVec α') = 0 := by
    rw [inner_sub_left, hsupp, posTangentPt_def, inner_planarSupportCurve_planarUnitVec,
      sub_self]
  have hvec_sub : A - γ.posTangentPt A = (-s) • planarTangentVec α' := by
    have hb := decom_basis α' (A - γ.posTangentPt A)
    rw [hdir, zero_smul, zero_add] at hb
    simpa [s] using hb
  have hvec : γ.posTangentPt A - A = s • planarTangentVec α' := by
    calc γ.posTangentPt A - A = -(A - γ.posTangentPt A) := by abel
      _ = -((-s) • planarTangentVec α') := by rw [hvec_sub]
      _ = s • planarTangentVec α' := by module
  have hdist : dist A (γ.posTangentPt A) = s := by
    rw [dist_eq_norm, hvec_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos,
      norm_planarTangentVec, mul_one]
  exact ⟨by rw [hdist]; exact hvec, by rw [hdist]; exact hs_pos⟩

/-- The interior angle $\varphi = \pi - (\alpha' - \alpha)$ lies strictly in $(0, \pi)$. -/
theorem tangentAngle_mem_Ioo {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    γ.tangentAngle A ∈ Ioo 0 Real.pi := by
  obtain ⟨⟨hgt, hlt⟩, _, _⟩ := γ.posTangentAngle_spec hA
  rw [tangentAngle_def]
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of the auxiliary circle radius $R_C = |Ax'| \cot(\varphi / 2) > 0$. -/
theorem auxCircleRadius_pos {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    0 < γ.auxCircleRadius A := by
  obtain ⟨h0, hpi⟩ := γ.tangentAngle_mem_Ioo hA
  have htan : 0 < Real.tan (γ.tangentAngle A / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  rw [auxCircleRadius_def]
  exact div_pos (γ.posTangentPt_sub_eq hA).2 htan

/-- The auxiliary circle passes through the positive tangency point
$x' = \gamma.\mathrm{posTangentPt}\ A$ at distance $R_C = \gamma.\mathrm{auxCircleRadius}\ A$
from its center. -/
theorem dist_auxCircleCenter_posTangentPt {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    dist (γ.auxCircleCenter A) (γ.posTangentPt A) = γ.auxCircleRadius A := by
  rw [auxCircleCenter_def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (γ.auxCircleRadius_pos hA), norm_planarUnitVec, mul_one]

/-! ### Outgoing Tangent Angle, Outer Length Billiard Reflection, and Contact Points -/

private lemma supportGap_posTangentPt_div_strictAntiOn (A : EuclideanSpace ℝ (Fin 2)) :
    StrictAntiOn (fun θ ↦ γ.supportGap (γ.posTangentPt A) θ /
      (1 + Real.cos (θ - γ.posTangentAngle A)))
      (Ioo (γ.posTangentAngle A) (γ.posTangentAngle A + Real.pi)) := by
  set α' := γ.posTangentAngle A
  set x' := γ.posTangentPt A
  let denom : ℝ → ℝ := fun θ ↦ 1 + Real.cos (θ - α')
  let h : ℝ → ℝ := fun θ ↦ γ.supportGap x' θ / denom θ
  have hdenom_pos : ∀ θ ∈ Ioo α' (α' + Real.pi), 0 < denom θ := by
    intro θ hθ
    have hcos : -1 < Real.cos (θ - α') :=
      neg_one_lt_cos_of_pos_lt_pi (sub_pos.mpr hθ.1) (sub_lt_iff_lt_add'.mpr hθ.2)
    dsimp only [denom]
    linarith
  have hh_deriv : ∀ θ ∈ Ioo α' (α' + Real.pi),
      HasDerivAt h (inner ℝ (x' - planarSupportCurve γ.support θ)
        (planarTangentVec α' + planarTangentVec θ) / (denom θ) ^ 2) θ := by
    intro θ hθ
    have hshift : HasDerivAt (fun t : ℝ ↦ t - α') 1 θ := (hasDerivAt_id' θ).sub_const α'
    have hd_denom : HasDerivAt denom (-Real.sin (θ - α')) θ := by
      have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t - α')) (-Real.sin (θ - α')) θ := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cos (θ - α')).comp θ hshift
      convert (hasDerivAt_const θ 1).add hcos using 1
      ring
    have hd_div := (γ.hasDerivAt_supportGap x' θ).div hd_denom (hdenom_pos θ hθ).ne'
    convert hd_div using 1
    have hbasis : planarTangentVec α' + planarTangentVec θ =
        Real.sin (θ - α') • planarUnitVec θ + denom θ • planarTangentVec θ := by
      have hb := decom_basis θ (planarTangentVec α' + planarTangentVec θ)
      have h1 : inner ℝ (planarTangentVec α' + planarTangentVec θ) (planarUnitVec θ) =
          Real.sin (θ - α') := by
        rw [inner_add_left, inner_planarTangentVec_planarUnitVec,
          inner_planarTangentVec_planarUnitVec_self, add_zero]
      have h2 : inner ℝ (planarTangentVec α' + planarTangentVec θ) (planarTangentVec θ) =
          denom θ := by
        rw [inner_add_left, inner_planarTangentVec_planarTangentVec,
          inner_planarTangentVec_self, Real.cos_sub]
        dsimp only [denom]
        rw [Real.cos_sub]
        ring
      rw [h1, h2] at hb
      exact hb
    have hgap_inner : γ.supportGap x' θ =
        inner ℝ (x' - planarSupportCurve γ.support θ) (planarUnitVec θ) := by
      rw [supportGap_def, inner_sub_left, inner_planarSupportCurve_planarUnitVec γ.support θ]
    have hnum : inner ℝ (x' - planarSupportCurve γ.support θ)
        (planarTangentVec α' + planarTangentVec θ) =
        inner ℝ (x' - planarSupportCurve γ.support θ) (planarTangentVec θ) * denom θ -
          γ.supportGap x' θ * (-Real.sin (θ - α')) := by
      conv_lhs => rw [hbasis]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hgap_inner]
      ring
    rw [hnum]
  refine strictAntiOn_of_deriv_neg (convex_Ioo α' (α' + Real.pi)) ?_ ?_
  · refine ContinuousOn.div (γ.continuous_supportGap x').continuousOn ?_ ?_
    · exact continuous_const.add (Real.continuous_cos.comp (continuous_id.sub continuous_const))
        |>.continuousOn
    · intro θ hθ
      exact (hdenom_pos θ hθ).ne'
  · intro θ hθ
    rw [interior_Ioo] at hθ
    rw [(hh_deriv θ hθ).deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (hdenom_pos θ hθ))
    let φ : ℝ → ℝ := fun s ↦ inner ℝ (planarSupportCurve γ.support s - x')
      (planarTangentVec α' + planarTangentVec θ)
    have hφ_deriv : ∀ s : ℝ,
        HasDerivAt φ (γ.radiusOfCurvature s *
          inner ℝ (planarTangentVec s) (planarTangentVec α' + planarTangentVec θ)) s := by
      intro s
      have hd_pt : HasDerivAt (fun t : ℝ ↦ planarSupportCurve γ.support t - x')
          (γ.radiusOfCurvature s • planarTangentVec s) s :=
        (γ.hasDerivAt_planarSupportCurve s).sub_const x'
      have hd_in := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (planarTangentVec α' + planarTangentVec θ)).hasFDerivAt.comp_hasDerivAt s hd_pt
      convert hd_in using 1
      · ext t
        dsimp only [φ, Function.comp_def]
        rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      · rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_right, real_inner_comm]
    have hφ_mono : StrictMonoOn φ (Icc α' θ) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc α' θ)
        (Differentiable.continuous fun s ↦ (hφ_deriv s).differentiableAt).continuousOn ?_
      intro s hs
      rw [interior_Icc] at hs
      rw [(hφ_deriv s).deriv]
      have hcos_sum : inner ℝ (planarTangentVec s) (planarTangentVec α' + planarTangentVec θ) =
          2 * Real.cos (s - (α' + θ) / 2) * Real.cos ((θ - α') / 2) := by
        rw [inner_add_right, inner_planarTangentVec_planarTangentVec,
          inner_planarTangentVec_planarTangentVec]
        have h1 : s - α' = (s - (α' + θ) / 2) + (θ - α') / 2 := by ring
        have h2 : s - θ = (s - (α' + θ) / 2) - (θ - α') / 2 := by ring
        conv_lhs =>
          arg 1
          rw [h1, Real.cos_add]
        conv_lhs =>
          arg 2
          rw [h2, Real.cos_sub]
        ring
      rw [hcos_sum]
      have hc1 : 0 < Real.cos (s - (α' + θ) / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, hθ.2], by linarith [hs.2, hθ.2]⟩
      have hc2 : 0 < Real.cos ((θ - α') / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
      have hρ : 0 < γ.radiusOfCurvature s := γ.radiusOfCurvature_pos s
      positivity
    have hφ_lt : φ α' < φ θ := hφ_mono ⟨le_rfl, hθ.1.le⟩ ⟨hθ.1.le, le_rfl⟩ hθ.1
    have hφ0 : φ α' = 0 := by
      dsimp only [φ, x', α']
      rw [posTangentPt_def, sub_self, inner_zero_left]
    have hflip : inner ℝ (x' - planarSupportCurve γ.support θ)
        (planarTangentVec α' + planarTangentVec θ) = -φ θ := by
      dsimp only [φ]
      rw [← inner_neg_left, neg_sub]
    linarith

/-- Existence and uniqueness of the outgoing positive tangency angle
$\alpha'' \in (\alpha', \alpha' + \pi)$ for $A \notin \gamma.\mathrm{body}$. -/
theorem existsUnique_outTangentAngle {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    ∃! α'' ∈ Ioo (γ.posTangentAngle A) (γ.posTangentAngle A + Real.pi),
      inner ℝ (γ.auxCircleCenter A) (planarUnitVec α'') - γ.support α'' = -γ.auxCircleRadius A := by
  set α' := γ.posTangentAngle A
  set x' := γ.posTangentPt A
  set C := γ.auxCircleCenter A
  set R := γ.auxCircleRadius A
  have hR : 0 < R := γ.auxCircleRadius_pos hA
  let g : ℝ → ℝ := fun θ ↦ inner ℝ C (planarUnitVec θ) - γ.support θ + R
  have hg_eq : ∀ θ : ℝ, g θ = γ.supportGap x' θ + R * (1 + Real.cos (θ - α')) := by
    intro θ
    dsimp only [g, C, x', R]
    rw [auxCircleCenter_def, inner_add_left, real_inner_smul_left,
      inner_planarUnitVec_planarUnitVec, Real.cos_sub, supportGap_def]
    dsimp only [α']
    rw [Real.cos_sub]
    ring
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun θ ↦ γ.supportGap x' θ + R * (1 + Real.cos (θ - α'))) :=
      (γ.continuous_supportGap x').add
        (continuous_const.mul (continuous_const.add
          (Real.continuous_cos.comp (continuous_id.sub continuous_const))))
    convert h1 using 1
    exact funext hg_eq
  have hg_left : 0 < g α' := by
    rw [hg_eq α']
    dsimp only [x', α']
    rw [supportGap_def, posTangentPt_def, inner_planarSupportCurve_planarUnitVec, sub_self,
      sub_self,
      Real.cos_zero]
    linarith
  have hg_right : g (α' + Real.pi) < 0 := by
    dsimp only [g, C, R]
    rw [auxCircleCenter_def, planarUnitVec_add_pi, inner_neg_right, inner_add_left,
      real_inner_smul_left,
      posTangentPt_def, inner_planarSupportCurve_planarUnitVec, inner_planarUnitVec_self]
    dsimp only [α']
    linarith [γ.support_pos (γ.posTangentAngle A),
      γ.support_pos (γ.posTangentAngle A + Real.pi)]
  obtain ⟨α'', hα''_mem, hα''_eq⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos])
    hg_cont.continuousOn ⟨hg_right.le, hg_left.le⟩
  have hα''_ioo : α'' ∈ Ioo α' (α' + Real.pi) := by
    refine ⟨lt_of_le_of_ne hα''_mem.1 ?_, lt_of_le_of_ne hα''_mem.2 ?_⟩
    · intro heq; rw [← heq] at hα''_eq; linarith
    · intro heq; rw [heq] at hα''_eq; linarith
  refine ⟨α'', ⟨hα''_ioo, by dsimp only [g] at hα''_eq; linarith⟩, ?_⟩
  intro β ⟨hβ_mem, hβ_eq⟩
  have hanti := γ.supportGap_posTangentPt_div_strictAntiOn A
  have hdenom_pos : ∀ θ ∈ Ioo α' (α' + Real.pi), 0 < 1 + Real.cos (θ - α') := by
    intro θ hθ
    have hcos := neg_one_lt_cos_of_pos_lt_pi (sub_pos.mpr hθ.1) (sub_lt_iff_lt_add'.mpr hθ.2)
    linarith
  have hdiv_eq : ∀ θ ∈ Ioo α' (α' + Real.pi),
      inner ℝ C (planarUnitVec θ) - γ.support θ = -R →
      γ.supportGap x' θ / (1 + Real.cos (θ - α')) = -R := by
    intro θ hθ heq
    have hg0 : g θ = 0 := by dsimp only [g]; linarith
    rw [hg_eq θ] at hg0
    have hd := (hdenom_pos θ hθ).ne'
    rw [div_eq_iff hd]
    linarith
  have h1 := hdiv_eq β hβ_mem hβ_eq
  have h2 := hdiv_eq α'' hα''_ioo (by dsimp only [g] at hα''_eq; linarith)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hanti hβ_mem hα''_ioo hlt; linarith
  · have := hanti hα''_ioo hβ_mem hgt; linarith

/-- Specification of the outgoing positive tangency angle `γ.outTangentAngle A` for
$A \notin \gamma.\mathrm{body}$. -/
theorem outTangentAngle_spec {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    γ.outTangentAngle A ∈ Ioo (γ.posTangentAngle A) (γ.posTangentAngle A + Real.pi) ∧
    inner ℝ (γ.auxCircleCenter A) (planarUnitVec (γ.outTangentAngle A)) -
      γ.support (γ.outTangentAngle A) = -γ.auxCircleRadius A := by
  have hex := (γ.existsUnique_outTangentAngle hA).exists
  rw [outTangentAngle_def]
  exact Classical.epsilon_spec hex

/-- Uniqueness of the outgoing positive tangency angle in
$(\gamma.\mathrm{posTangentAngle}\ A, \gamma.\mathrm{posTangentAngle}\ A + \pi)$. -/
theorem outTangentAngle_unique {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun)
    {α'' : ℝ} (hmem : α'' ∈ Ioo (γ.posTangentAngle A) (γ.posTangentAngle A + Real.pi))
    (heq : inner ℝ (γ.auxCircleCenter A) (planarUnitVec α'') - γ.support α'' =
      -γ.auxCircleRadius A) :
    α'' = γ.outTangentAngle A := by
  obtain ⟨hmem₀, heq₀⟩ := γ.outTangentAngle_spec hA
  exact (γ.existsUnique_outTangentAngle hA).unique ⟨hmem, heq⟩ ⟨hmem₀, heq₀⟩

/-- Forward ray parameterization and tangency incidence properties of $F(A)$ for
$A \notin \gamma.\mathrm{body}$. -/
theorem outerLengthBilliard_ray_param {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    ∃ t : ℝ, 0 < t ∧
      γ.outerLengthBilliard A = γ.posTangentPt A + t • planarTangentVec (γ.posTangentAngle A) ∧
      γ.outerLengthBilliard A ∉ planarSupportBody γ.support γ.isPlanarSupportFun ∧
      inner ℝ (γ.outerLengthBilliard A) (planarUnitVec (γ.posTangentAngle A)) =
        γ.support (γ.posTangentAngle A) ∧
      inner ℝ (γ.outerLengthBilliard A) (planarUnitVec (γ.outTangentAngle A)) =
        γ.support (γ.outTangentAngle A) ∧
      0 < inner ℝ (γ.outerLengthBilliard A - γ.posTangentPt A)
        (planarTangentVec (γ.posTangentAngle A)) ∧
      inner ℝ (γ.outerLengthBilliard A - planarSupportCurve γ.support (γ.outTangentAngle A))
        (planarTangentVec (γ.outTangentAngle A)) < 0 := by
  set α' := γ.posTangentAngle A
  set α'' := γ.outTangentAngle A
  set t := (γ.support α'' - inner ℝ (planarSupportCurve γ.support α') (planarUnitVec α'')) /
    Real.sin (α'' - α')
  have hgt'' : α' < α'' := (γ.outTangentAngle_spec hA).1.1
  have hlt'' : α'' < α' + Real.pi := (γ.outTangentAngle_spec hA).1.2
  have hout_eq := (γ.outTangentAngle_spec hA).2
  have hsin_pos : 0 < Real.sin (α'' - α') :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hnum_eq : γ.support α'' - inner ℝ (planarSupportCurve γ.support α') (planarUnitVec α'') =
      γ.auxCircleRadius A * (1 + Real.cos (α'' - α')) := by
    rw [auxCircleCenter_def, inner_add_left, real_inner_smul_left, posTangentPt_def,
      inner_planarUnitVec_planarUnitVec, show α' - α'' = -(α'' - α') by ring,
      Real.cos_neg] at hout_eq
    change inner ℝ (planarSupportCurve γ.support α') (planarUnitVec α'') +
      γ.auxCircleRadius A * Real.cos (α'' - α') -
      γ.support α'' = -γ.auxCircleRadius A at hout_eq
    linarith
  have hcos_gt : -1 < Real.cos (α'' - α') :=
    neg_one_lt_cos_of_pos_lt_pi (by linarith) (by linarith)
  have ht_pos : 0 < t := by
    dsimp only [t]
    rw [hnum_eq]
    exact div_pos (mul_pos (γ.auxCircleRadius_pos hA) (by linarith)) hsin_pos
  have hF_eq : γ.outerLengthBilliard A = γ.posTangentPt A + t • planarTangentVec α' := by
    rw [outerLengthBilliard_def, posTangentPt_def]
  have hsupp_α' : inner ℝ (γ.outerLengthBilliard A) (planarUnitVec α') = γ.support α' := by
    rw [hF_eq, inner_add_left, real_inner_smul_left, posTangentPt_def,
      inner_planarSupportCurve_planarUnitVec,
      inner_planarTangentVec_planarUnitVec_self, mul_zero, add_zero]
  have hsupp_α'' : inner ℝ (γ.outerLengthBilliard A) (planarUnitVec α'') = γ.support α'' := by
    rw [hF_eq, inner_add_left, real_inner_smul_left, posTangentPt_def,
      inner_planarTangentVec_planarUnitVec]
    dsimp only [t]
    rw [div_mul_cancel₀ _ hsin_pos.ne']
    ring
  have hperp_α' :
      0 < inner ℝ (γ.outerLengthBilliard A - γ.posTangentPt A) (planarTangentVec α') := by
    rw [hF_eq, add_sub_cancel_left, real_inner_smul_left, inner_planarTangentVec_self,
      mul_one]
    exact ht_pos
  have hF_out : γ.outerLengthBilliard A ∉ planarSupportBody γ.support γ.isPlanarSupportFun := by
    rw [γ.not_mem_body_iff_exists_supportGap_pos]
    have hz : γ.supportGap (γ.outerLengthBilliard A) α' = 0 := by
      rw [supportGap_def, hsupp_α', sub_self]
    have hlim := (γ.hasDerivAt_supportGap (γ.outerLengthBilliard A) α').tendsto_slope_zero
    rw [hz] at hlim
    have hperp_pt : 0 < inner ℝ (γ.outerLengthBilliard A - planarSupportCurve γ.support α')
        (planarTangentVec α') := by
      rw [← posTangentPt_def]; exact hperp_α'
    have hev := hlim.eventually_const_lt hperp_pt
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨α' + δ / 2, ?_⟩
    have hdist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have hsl := hball hdist (Set.mem_compl_singleton_iff.mpr (by linarith : δ / 2 ≠ 0))
    change 0 < (δ / 2)⁻¹ * (γ.supportGap (γ.outerLengthBilliard A) (α' + δ / 2) - 0) at hsl
    rw [sub_zero] at hsl
    have hinv : 0 < (δ / 2)⁻¹ := inv_pos.mpr (by linarith)
    nlinarith
  have hperp_α'' :
      inner ℝ (γ.outerLengthBilliard A - planarSupportCurve γ.support α'')
        (planarTangentVec α'') < 0 := by
    rw [← γ.deriv_supportGap (γ.outerLengthBilliard A) α'']
    exact γ.sturm_comparison_deriv_neg (γ.outerLengthBilliard A) (α₁ := α') (α₂ := α'')
      (by linarith) (by linarith)
      (by rw [supportGap_def, hsupp_α', sub_self])
      (by rw [supportGap_def, hsupp_α'', sub_self])
  exact ⟨t, ht_pos, hF_eq, hF_out, hsupp_α', hsupp_α'', hperp_α', hperp_α''⟩

/-- The negative tangency point of $F(A)$ is the positive tangency point $x'$ of $A$. -/
theorem negTangentPt_outerLengthBilliard {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    γ.negTangentPt (γ.outerLengthBilliard A) = γ.posTangentPt A := by
  obtain ⟨_, _, _, hF_out, hsupp_α', _, hperp_α', _⟩ := γ.outerLengthBilliard_ray_param hA
  set α' := γ.posTangentAngle A
  obtain ⟨k, hk⟩ := exists_shift_mem_Ico_two_pi 0 α'
  set β := α' - k * (2 * Real.pi)
  have hpt_β : planarSupportCurve γ.support β = planarSupportCurve γ.support α' := by
    have := γ.periodic_planarSupportCurve.int_mul (-k) α'
    simpa [β, sub_eq_add_neg, neg_mul] using this
  have hdir_β : planarUnitVec β = planarUnitVec α' := by
    have := Function.Periodic.int_mul planarUnitVec_add_two_pi (-k) α'
    simpa [β, sub_eq_add_neg, neg_mul] using this
  have hperp_β : planarTangentVec β = planarTangentVec α' := by
    have := Function.Periodic.int_mul planarTangentVec_add_two_pi (-k) α'
    simpa [β, sub_eq_add_neg, neg_mul] using this
  have hsupp_β : γ.support β = γ.support α' := by
    have := γ.periodic_support.int_mul (-k) α'
    simpa [β, sub_eq_add_neg, neg_mul] using this
  have huniq := γ.negTangentAngle_unique hF_out (by simpa using hk)
    (by rw [hdir_β, hsupp_β]; exact hsupp_α')
    (by rw [hpt_β, hperp_β, ← posTangentPt_def]; exact hperp_α')
  rw [negTangentPt_def, ← huniq, hpt_β, posTangentPt_def]

/-- Modulo $2\pi$, `γ.negTangentAngle (γ.outerLengthBilliard A)` equals `γ.posTangentAngle A`. -/
theorem negTangentAngle_outerLengthBilliard_mod {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    ∃ k : ℤ, γ.negTangentAngle (γ.outerLengthBilliard A) =
      γ.posTangentAngle A + k * (2 * Real.pi) := by
  obtain ⟨_, _, _, hF_out, hsupp_α', _, hperp_α', _⟩ := γ.outerLengthBilliard_ray_param hA
  set α' := γ.posTangentAngle A
  obtain ⟨k, hk⟩ := exists_shift_mem_Ico_two_pi 0 α'
  set β := α' - k * (2 * Real.pi)
  have hpt_β : planarSupportCurve γ.support β = planarSupportCurve γ.support α' := by
    have := γ.periodic_planarSupportCurve.int_mul (-k) α'
    simpa [β, sub_eq_add_neg, neg_mul] using this
  have hdir_β : planarUnitVec β = planarUnitVec α' := by
    have := Function.Periodic.int_mul planarUnitVec_add_two_pi (-k) α'
    simpa [β, sub_eq_add_neg, neg_mul] using this
  have hperp_β : planarTangentVec β = planarTangentVec α' := by
    have := Function.Periodic.int_mul planarTangentVec_add_two_pi (-k) α'
    simpa [β, sub_eq_add_neg, neg_mul] using this
  have hsupp_β : γ.support β = γ.support α' := by
    have := γ.periodic_support.int_mul (-k) α'
    simpa [β, sub_eq_add_neg, neg_mul] using this
  have huniq := γ.negTangentAngle_unique hF_out (by simpa using hk)
    (by rw [hdir_β, hsupp_β]; exact hsupp_α')
    (by rw [hpt_β, hperp_β, ← posTangentPt_def]; exact hperp_α')
  refine ⟨-k, ?_⟩
  rw [← huniq]
  dsimp only [β]
  push_cast
  ring

/-- The positive tangency point of $F(A)$ is $\gamma(\alpha'')$ where
$\alpha'' = \gamma.\mathrm{outTangentAngle}\ A$. -/
theorem posTangentPt_outerLengthBilliard {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    γ.posTangentPt (γ.outerLengthBilliard A) =
      planarSupportCurve γ.support (γ.outTangentAngle A) := by
  obtain ⟨_, _, _, hF_out, _, hsupp_α'', _, hperp_α''⟩ := γ.outerLengthBilliard_ray_param hA
  obtain ⟨⟨hgt'', hlt''⟩, _⟩ := γ.outTangentAngle_spec hA
  obtain ⟨k, hk⟩ := γ.negTangentAngle_outerLengthBilliard_mod hA
  set α'' := γ.outTangentAngle A
  set β := α'' + k * (2 * Real.pi)
  have hpt_β : planarSupportCurve γ.support β = planarSupportCurve γ.support α'' :=
    γ.periodic_planarSupportCurve.int_mul k α''
  have hdir_β : planarUnitVec β = planarUnitVec α'' :=
    Function.Periodic.int_mul planarUnitVec_add_two_pi k α''
  have hperp_β : planarTangentVec β = planarTangentVec α'' :=
    Function.Periodic.int_mul planarTangentVec_add_two_pi k α''
  have hsupp_β : γ.support β = γ.support α'' := γ.periodic_support.int_mul k α''
  have hmem : β ∈ Ioo (γ.negTangentAngle (γ.outerLengthBilliard A))
      (γ.negTangentAngle (γ.outerLengthBilliard A) + Real.pi) := by
    rw [hk]
    dsimp only [β]
    exact ⟨by linarith, by linarith⟩
  have huniq := γ.posTangentAngle_unique hF_out hmem
    (by rw [hdir_β, hsupp_β]; exact hsupp_α'')
    (by rw [hpt_β, hperp_β]; exact hperp_α'')
  rw [posTangentPt_def, ← huniq, hpt_β]

/-- Contact and equal-tangent-segment identities for the auxiliary circle along the incoming
tangent line $Ax$: letting $u = C + R_C (\cos\alpha, \sin\alpha)$, $u$ lies on the auxiliary
circle and on the supporting line at $\alpha$, with $|Au| = |Ax'|$ and $|ux| = |Ax'| + |Ax|$. -/
theorem auxCircle_negTangent_contact {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    let u := γ.auxCircleCenter A + γ.auxCircleRadius A • planarUnitVec (γ.negTangentAngle A)
    dist (γ.auxCircleCenter A) u = γ.auxCircleRadius A ∧
    inner ℝ u (planarUnitVec (γ.negTangentAngle A)) = γ.support (γ.negTangentAngle A) ∧
    dist A u = dist A (γ.posTangentPt A) ∧
    dist u (γ.negTangentPt A) = dist A (γ.posTangentPt A) + dist A (γ.negTangentPt A) := by
  intro u
  set α := γ.negTangentAngle A
  set α' := γ.posTangentAngle A
  set φ := γ.tangentAngle A
  set x := γ.negTangentPt A
  set x' := γ.posTangentPt A
  set R := γ.auxCircleRadius A
  have hR : 0 < R := γ.auxCircleRadius_pos hA
  obtain ⟨hφ0, hφpi⟩ := γ.tangentAngle_mem_Ioo hA
  have hsin_half : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_half : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hR_tan : R * Real.sin (φ / 2) = dist A x' * Real.cos (φ / 2) := by
    have htan_ne : Real.tan (φ / 2) ≠ 0 :=
      (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)).ne'
    have hR_eq : R * Real.tan (φ / 2) = dist A x' := by
      dsimp only [R, φ, x']
      rw [auxCircleRadius_def, div_mul_cancel₀ _ htan_ne]
    rw [Real.tan_eq_sin_div_cos, mul_div_assoc', div_eq_iff hcos_half.ne'] at hR_eq
    linarith
  have hα'_α : α' - α = Real.pi - φ := by
    dsimp only [φ]
    rw [tangentAngle_def]
    ring
  have hsin_diff : Real.sin (α' - α) = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    rw [hα'_α, Real.sin_pi_sub]
    have : φ = 2 * (φ / 2) := by ring
    conv_lhs => rw [this]
    rw [Real.sin_two_mul]
  have hcos_diff : Real.cos (α' - α) = 2 * Real.sin (φ / 2) ^ 2 - 1 := by
    rw [hα'_α, Real.cos_pi_sub]
    have : φ = 2 * (φ / 2) := by ring
    conv_lhs => rw [this]
    rw [Real.cos_two_mul]
    have hsq := Real.sin_sq_add_cos_sq (φ / 2)
    linarith
  have hu_sub_A : u - A = dist A x' • planarTangentVec α := by
    have hx'A : x' - A = dist A x' • planarTangentVec α' := (γ.posTangentPt_sub_eq hA).1
    have hu_exp : u - A = (x' - A) + R • planarUnitVec α' + R • planarUnitVec α := by
      dsimp only [u, R, x', α]
      rw [auxCircleCenter_def]
      abel
    have hin_dir : inner ℝ (u - A) (planarUnitVec α) = 0 := by
      rw [hu_exp, hx'A, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_planarUnitVec_self, inner_planarUnitVec_planarUnitVec,
        inner_planarTangentVec_planarUnitVec]
      have harg : -(α' - α) = α - α' := by ring
      rw [← harg, Real.sin_neg, hsin_diff, hcos_diff]
      linear_combination (2 * Real.sin (φ / 2)) * hR_tan
    have hin_perp : inner ℝ (u - A) (planarTangentVec α) = dist A x' := by
      rw [hu_exp, hx'A, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_planarUnitVec_planarTangentVec,
        inner_planarTangentVec_planarTangentVec]
      have hdir_perp : inner ℝ (planarUnitVec α') (planarTangentVec α) = Real.sin (α' - α) := by
        rw [real_inner_comm, inner_planarTangentVec_planarUnitVec]
      rw [hdir_perp, hsin_diff, hcos_diff]
      linear_combination (2 * Real.cos (φ / 2)) * hR_tan +
        2 * dist A x' * Real.sin_sq_add_cos_sq (φ / 2)
    have hb := decom_basis α (u - A)
    rw [hin_dir, hin_perp, zero_smul, zero_add] at hb
    exact hb
  have hdist_Cu : dist (γ.auxCircleCenter A) u = R := by
    dsimp only [u, R, α]
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      norm_planarUnitVec, mul_one]
  have hinner_u : inner ℝ u (planarUnitVec α) = γ.support α := by
    have h0 : inner ℝ (u - A) (planarUnitVec α) = 0 := by
      rw [hu_sub_A, real_inner_smul_left, inner_planarTangentVec_planarUnitVec_self,
        mul_zero]
    rw [inner_sub_left] at h0
    linarith [(γ.negTangentAngle_spec hA).2.1]
  have hdist_Au : dist A u = dist A x' := by
    rw [dist_comm, dist_eq_norm, hu_sub_A, norm_smul, Real.norm_eq_abs,
      abs_of_pos (γ.posTangentPt_sub_eq hA).2, norm_planarTangentVec, mul_one]
  have hdist_ux : dist u x = dist A x' + dist A x := by
    have hAx : A - x = dist A x • planarTangentVec α := (γ.sub_negTangentPt_eq hA).1
    have hux : u - x = (dist A x' + dist A x) • planarTangentVec α := by
      calc u - x = (u - A) + (A - x) := by abel
        _ = dist A x' • planarTangentVec α + dist A x • planarTangentVec α := by rw [hu_sub_A, hAx]
        _ = (dist A x' + dist A x) • planarTangentVec α := by module
    have hpos_sum : 0 < dist A x' + dist A x :=
      add_pos (γ.posTangentPt_sub_eq hA).2 (γ.sub_negTangentPt_eq hA).2
    rw [dist_eq_norm, hux, norm_smul, Real.norm_eq_abs, abs_of_pos hpos_sum,
      norm_planarTangentVec, mul_one]
  exact ⟨hdist_Cu, hinner_u, hdist_Au, hdist_ux⟩

/-- Contact and equal-tangent-segment identities for the auxiliary circle along the outgoing
common tangent line: letting $v = C + R_C (\cos\alpha'', \sin\alpha'')$, $v$ lies on the auxiliary
circle and on the supporting line at $\alpha''$, with $|F(A)v| = |F(A)x'|$ and
$|v\gamma(\alpha'')| = |F(A)x'| + |F(A)\gamma(\alpha'')|$. -/
theorem auxCircle_outTangent_contact {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    let v := γ.auxCircleCenter A + γ.auxCircleRadius A • planarUnitVec (γ.outTangentAngle A)
    dist (γ.auxCircleCenter A) v = γ.auxCircleRadius A ∧
    inner ℝ v (planarUnitVec (γ.outTangentAngle A)) = γ.support (γ.outTangentAngle A) ∧
    dist (γ.outerLengthBilliard A) v = dist (γ.outerLengthBilliard A) (γ.posTangentPt A) ∧
    dist v (planarSupportCurve γ.support (γ.outTangentAngle A)) =
      dist (γ.outerLengthBilliard A) (γ.posTangentPt A) +
      dist (γ.outerLengthBilliard A) (planarSupportCurve γ.support (γ.outTangentAngle A)) := by
  intro v
  set α' := γ.posTangentAngle A
  set α'' := γ.outTangentAngle A
  set x' := γ.posTangentPt A
  set A' := γ.outerLengthBilliard A
  set R := γ.auxCircleRadius A
  have hR : 0 < R := γ.auxCircleRadius_pos hA
  obtain ⟨⟨hgt'', hlt''⟩, hout_eq⟩ := γ.outTangentAngle_spec hA
  obtain ⟨t, ht_pos, hF_eq, hF_out, _, hsupp_α'', _, hperp_α''⟩ :=
    γ.outerLengthBilliard_ray_param hA
  have hsin_pos : 0 < Real.sin (α'' - α') :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ht_rel : t * Real.sin (α'' - α') = R * (1 + Real.cos (α'' - α')) := by
    have h1 : inner ℝ A' (planarUnitVec α'') =
        inner ℝ x' (planarUnitVec α'') + t * Real.sin (α'' - α') := by
      dsimp only [A', x', α', α'']
      rw [hF_eq, inner_add_left, real_inner_smul_left,
        inner_planarTangentVec_planarUnitVec]
    have h2 : inner ℝ x' (planarUnitVec α'') + R * Real.cos (α'' - α') - γ.support α'' = -R := by
      dsimp only [x', R, α', α'']
      rw [auxCircleCenter_def, inner_add_left, real_inner_smul_left,
        inner_planarUnitVec_planarUnitVec, show α' - α'' = -(α'' - α') by ring,
        Real.cos_neg] at hout_eq
      exact hout_eq
    change inner ℝ A' (planarUnitVec α'') = γ.support α'' at hsupp_α''
    linarith
  have hv_sub_A' : v - A' = (-t) • planarTangentVec α'' := by
    have hv_exp : v - A' =
        R • planarUnitVec α' + R • planarUnitVec α'' - t • planarTangentVec α' := by
      dsimp only [v, A', R, α', α'']
      rw [auxCircleCenter_def, hF_eq]
      abel
    have hin_dir : inner ℝ (v - A') (planarUnitVec α'') = 0 := by
      rw [hv_exp, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_planarUnitVec_self, inner_planarUnitVec_planarUnitVec,
        show α' - α'' = -(α'' - α') by ring, Real.cos_neg, inner_planarTangentVec_planarUnitVec]
      linarith
    have hin_perp : inner ℝ (v - A') (planarTangentVec α'') = -t := by
      rw [hv_exp, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_planarUnitVec_planarTangentVec,
        inner_planarTangentVec_planarTangentVec, show α' - α'' = -(α'' - α') by ring,
        Real.cos_neg]
      have hdir_perp :
          inner ℝ (planarUnitVec α') (planarTangentVec α'') = -Real.sin (α'' - α') := by
        have harg : -(α'' - α') = α' - α'' := by ring
        rw [real_inner_comm, inner_planarTangentVec_planarUnitVec, ← harg, Real.sin_neg]
      rw [hdir_perp]
      have hpyth := Real.sin_sq_add_cos_sq (α'' - α')
      have hmul : (t * Real.sin (α'' - α')) * Real.cos (α'' - α') =
          (R * (1 + Real.cos (α'' - α'))) * Real.cos (α'' - α') :=
        congrArg (· * Real.cos (α'' - α')) ht_rel
      have hident : (-R * Real.sin (α'' - α') + R * 0 - t * Real.cos (α'' - α')) *
          Real.sin (α'' - α') = (-t) * Real.sin (α'' - α') := by
        calc (-R * Real.sin (α'' - α') + R * 0 - t * Real.cos (α'' - α')) * Real.sin (α'' - α')
            = -R * Real.sin (α'' - α') ^ 2 - (t * Real.sin (α'' - α')) * Real.cos (α'' - α') := by
                ring
          _ = -R * Real.sin (α'' - α') ^ 2 -
                (R * (1 + Real.cos (α'' - α'))) * Real.cos (α'' - α') := by
                rw [hmul]
          _ = -R * (Real.sin (α'' - α') ^ 2 + Real.cos (α'' - α') ^ 2) -
                R * Real.cos (α'' - α') := by
                ring
          _ = -R * (1 + Real.cos (α'' - α')) := by rw [hpyth]; ring
          _ = (-t) * Real.sin (α'' - α') := by linarith
      rw [mul_neg, ← neg_mul]
      exact mul_right_cancel₀ hsin_pos.ne' hident
    have hb := decom_basis α'' (v - A')
    rw [hin_dir, hin_perp, zero_smul, zero_add] at hb
    exact hb
  have hdist_Cv : dist (γ.auxCircleCenter A) v = R := by
    dsimp only [v, R, α'']
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      norm_planarUnitVec, mul_one]
  have hinner_v : inner ℝ v (planarUnitVec α'') = γ.support α'' := by
    have h0 : inner ℝ (v - A') (planarUnitVec α'') = 0 := by
      rw [hv_sub_A', real_inner_smul_left, inner_planarTangentVec_planarUnitVec_self,
        mul_zero]
    rw [inner_sub_left] at h0
    linarith
  have hdist_A'x' : dist A' x' = t := by
    dsimp only [A', x', α']
    rw [dist_eq_norm, hF_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      norm_planarTangentVec, mul_one]
  have hdist_A'v : dist A' v = dist A' x' := by
    rw [dist_comm, dist_eq_norm, hv_sub_A', norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos ht_pos, norm_planarTangentVec, mul_one, hdist_A'x']
  have hdist_vx'' : dist v (planarSupportCurve γ.support α'') =
      dist A' x' + dist A' (planarSupportCurve γ.support α'') := by
    have hpos_A' := γ.posTangentPt_outerLengthBilliard hA
    obtain ⟨k, hk⟩ := γ.negTangentAngle_outerLengthBilliard_mod hA
    have hsub_A' : planarSupportCurve γ.support α'' - A' =
        dist A' (planarSupportCurve γ.support α'') • planarTangentVec α'' := by
      have h1 := (γ.posTangentPt_sub_eq hF_out).1
      rw [hpos_A'] at h1
      have huniq : γ.posTangentAngle A' = α'' + k * (2 * Real.pi) := by
        refine (γ.posTangentAngle_unique hF_out ?_ ?_ ?_).symm
        · rw [hk]
          exact ⟨by linarith, by linarith⟩
        · rw [Function.Periodic.int_mul planarUnitVec_add_two_pi k α'',
            γ.periodic_support.int_mul k α'']
          exact hsupp_α''
        · rw [γ.periodic_planarSupportCurve.int_mul k α'',
            Function.Periodic.int_mul planarTangentVec_add_two_pi k α'']
          exact hperp_α''
      rw [huniq, Function.Periodic.int_mul planarTangentVec_add_two_pi k α''] at h1
      exact h1
    have hvx'' : v - planarSupportCurve γ.support α'' =
        (-(dist A' x' + dist A' (planarSupportCurve γ.support α''))) • planarTangentVec α'' := by
      calc v - planarSupportCurve γ.support α'' =
          (v - A') - (planarSupportCurve γ.support α'' - A') := by abel
        _ = (-t) • planarTangentVec α'' -
              dist A' (planarSupportCurve γ.support α'') • planarTangentVec α'' := by
            rw [hv_sub_A', hsub_A']
        _ = (-(dist A' x' + dist A' (planarSupportCurve γ.support α''))) •
              planarTangentVec α'' := by rw [hdist_A'x']; module
    have hpos_sum : 0 < dist A' x' + dist A' (planarSupportCurve γ.support α'') := by
      have hpos_d := (γ.posTangentPt_sub_eq hF_out).2
      rw [hpos_A'] at hpos_d
      exact add_pos (by linarith [hdist_A'x']) hpos_d
    rw [dist_eq_norm, hvx'', norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hpos_sum,
      norm_planarTangentVec, mul_one]
  exact ⟨hdist_Cv, hinner_v, hdist_A'v, hdist_vx''⟩

end SupportOval

end Papers.arxiv_2510_08370
