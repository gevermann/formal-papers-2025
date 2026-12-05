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

public import Papers.arxiv_2510_08370.TangentGeometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Generating Function of Outer Length Billiards

This module formalizes Section 2 (first half) of `arXiv:2510.08370`:

- `Papers.arxiv_2510_08370.SupportOval.tangentLen₁`,
  `Papers.arxiv_2510_08370.SupportOval.tangentLen₂`,
  `Papers.arxiv_2510_08370.SupportOval.tangentIntersect`, and
  `Papers.arxiv_2510_08370.SupportOval.generatingFun`: tangent segment lengths $|xA|$ and
  $|Ax'|$, intersection point of the positive tangent line at $\gamma(\alpha)$ with the negative
  tangent line at $\gamma(\alpha')$, and the generating function
  $H(\alpha, \alpha') = |xA| + |Ax'|$.
- `Papers.arxiv_2510_08370.SupportOval.hasDerivAt_generatingFun_left`,
  `Papers.arxiv_2510_08370.SupportOval.hasDerivAt_generatingFun_right`,
  `Papers.arxiv_2510_08370.SupportOval.hasDerivAt_deriv_generatingFun_right_left`,
  `Papers.arxiv_2510_08370.SupportOval.deriv_generatingFun_critical`,
  `Papers.arxiv_2510_08370.SupportOval.deriv_generatingFun_critical_iff_circle`, and
  `Papers.arxiv_2510_08370.SupportOval.deriv_generatingFun_critical_iff`: first and mixed second
  partial derivatives of $H$ (Lemma `lm:twist`, equation `eq:twist`), strict monotone twist
  $\partial_\alpha \partial_{\alpha'} H < 0$, and the bidirectional variational critical-point
  condition (equation `eq:gen`).
- `Papers.arxiv_2510_08370.SupportOval.arcLen`,
  `Papers.arxiv_2510_08370.SupportOval.arcLenInv`,
  `Papers.arxiv_2510_08370.SupportOval.arcGeneratingFun`,
  `Papers.arxiv_2510_08370.SupportOval.hasDerivAt_arcGeneratingFun_left`,
  `Papers.arxiv_2510_08370.SupportOval.hasDerivAt_arcGeneratingFun_right`,
  `Papers.arxiv_2510_08370.SupportOval.hasDerivAt_deriv_arcGeneratingFun_right_left`, and
  `Papers.arxiv_2510_08370.SupportOval.deriv_arcGeneratingFun_critical_iff`: arc-length
  parameterization $x(\alpha) = \int_0^\alpha \rho(t)\,dt$ with inverse $d\alpha/dx = k(\alpha)$,
  the exact arc-length partial derivatives of Lemma `lm:twist` (equation `eq:twist`), and the
  arc-length variational equivalence (equation `eq:gen`).

## Main declarations

- `Papers.arxiv_2510_08370.SupportOval.tangentIntersect`: intersection of tangent lines at
  normal angles $\alpha$ and $\alpha'$.
- `Papers.arxiv_2510_08370.SupportOval.generatingFun` and
  `Papers.arxiv_2510_08370.SupportOval.arcGeneratingFun`: generating function
  $H = |xA| + |Ax'|$ in normal-angle and arc-length coordinates.
- `Papers.arxiv_2510_08370.SupportOval.hasDerivAt_deriv_generatingFun_right_left` and
  `Papers.arxiv_2510_08370.SupportOval.hasDerivAt_deriv_arcGeneratingFun_right_left`:
  mixed second partial derivative of $H$ (`lm:twist`, `eq:twist`).
- `Papers.arxiv_2510_08370.SupportOval.deriv_generatingFun_critical_iff`,
  `Papers.arxiv_2510_08370.SupportOval.deriv_arcGeneratingFun_critical_iff`, and
  `Papers.arxiv_2510_08370.SupportOval.deriv_generatingFun_critical_iff_circle`: variational
  critical-point characterization (`eq:gen`).

## Source correspondence

- `Fourth_v3.tex` (`arXiv:2510.08370`, Section 2 lines 167–234:
  equations `eq:gen`, `eq:twist`, and Lemma `lm:twist`). See `InvariantAreaForm.lean` for
  Lemmas `lm:form` and `lm:fforminfty`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology ConvexBody

namespace Papers.arxiv_2510_08370

namespace SupportOval

variable (γ : SupportOval)

/-! ### Normal-Angle Intersection and Generating Function -/

/-- Forward tangent distance $s_1(\alpha, \alpha') = |xA|$ along the positive tangent ray at
$x = \gamma(\alpha)$ to its intersection $A$ with the tangent line at $x' = \gamma(\alpha')$. -/
noncomputable def tangentLen₁ (α α' : ℝ) : ℝ :=
  (γ.support α' - inner ℝ (planarSupportCurve γ.support α) (planarUnitVec α')) /
    Real.sin (α' - α)

/-- Definitional unfolding of `SupportOval.tangentLen₁`. -/
theorem tangentLen₁_def (α α' : ℝ) :
    γ.tangentLen₁ α α' =
      (γ.support α' - inner ℝ (planarSupportCurve γ.support α) (planarUnitVec α')) /
        Real.sin (α' - α) := (rfl)

/-- Backward tangent distance $s_2(\alpha, \alpha') = |Ax'|$ along the negative tangent ray at
$x' = \gamma(\alpha')$ to its intersection $A$ with the tangent line at $x = \gamma(\alpha)$. -/
noncomputable def tangentLen₂ (α α' : ℝ) : ℝ :=
  (γ.support α - inner ℝ (planarSupportCurve γ.support α') (planarUnitVec α)) /
    Real.sin (α' - α)

/-- Definitional unfolding of `SupportOval.tangentLen₂`. -/
theorem tangentLen₂_def (α α' : ℝ) :
    γ.tangentLen₂ α α' =
      (γ.support α - inner ℝ (planarSupportCurve γ.support α') (planarUnitVec α)) /
        Real.sin (α' - α) := (rfl)

/-- Intersection point $\Phi(\alpha, \alpha') = \gamma(\alpha) + s_1(\alpha, \alpha') e'(\alpha)$
of the positive tangent line at $\gamma(\alpha)$ and the negative tangent line at
$\gamma(\alpha')$. -/
noncomputable def tangentIntersect (α α' : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarSupportCurve γ.support α + γ.tangentLen₁ α α' • planarTangentVec α

/-- Definitional unfolding of `SupportOval.tangentIntersect`. -/
theorem tangentIntersect_def (α α' : ℝ) :
    γ.tangentIntersect α α' =
      planarSupportCurve γ.support α + γ.tangentLen₁ α α' • planarTangentVec α := (rfl)

/-- Generating function $H(\alpha, \alpha') = |xA| + |Ax'|$ in normal-angle coordinates. -/
noncomputable def generatingFun (α α' : ℝ) : ℝ :=
  γ.tangentLen₁ α α' + γ.tangentLen₂ α α'

/-- Definitional unfolding of `SupportOval.generatingFun`. -/
theorem generatingFun_def (α α' : ℝ) :
    γ.generatingFun α α' = γ.tangentLen₁ α α' + γ.tangentLen₂ α α' := (rfl)

private lemma eq_of_inner_planarUnitVec_eq {α α' : ℝ} (hsin : Real.sin (α' - α) ≠ 0)
    {u v : EuclideanSpace ℝ (Fin 2)}
    (h1 : inner ℝ u (planarUnitVec α) = inner ℝ v (planarUnitVec α))
    (h2 : inner ℝ u (planarUnitVec α') = inner ℝ v (planarUnitVec α')) : u = v := by
  have hw1 : inner ℝ (u - v) (planarUnitVec α) = 0 := by rw [inner_sub_left, h1, sub_self]
  have hw2 : inner ℝ (u - v) (planarUnitVec α') = 0 := by rw [inner_sub_left, h2, sub_self]
  have hdecom := decom_basis α (u - v)
  rw [hw1, zero_smul, zero_add] at hdecom
  have hproj : inner ℝ (u - v) (planarUnitVec α') =
      inner ℝ (u - v) (planarTangentVec α) * Real.sin (α' - α) := by
    conv_lhs => rw [hdecom]
    rw [real_inner_smul_left, inner_planarTangentVec_planarUnitVec]
  rw [hw2] at hproj
  have ht0 : inner ℝ (u - v) (planarTangentVec α) = 0 :=
    (mul_eq_zero.mp hproj.symm).resolve_right hsin
  rw [ht0, zero_smul] at hdecom
  exact sub_eq_zero.mp hdecom

/-- Symmetric representation of `tangentIntersect` from the positive tangency point
$\gamma(\alpha')$: $\Phi(\alpha, \alpha') = \gamma(\alpha') - s_2(\alpha, \alpha') e'(\alpha')$.
-/
theorem tangentIntersect_eq_sub {α α' : ℝ} (hsin : Real.sin (α' - α) ≠ 0) :
    γ.tangentIntersect α α' =
      planarSupportCurve γ.support α' - γ.tangentLen₂ α α' • planarTangentVec α' := by
  refine eq_of_inner_planarUnitVec_eq hsin ?_ ?_
  · rw [tangentIntersect_def, inner_add_left, real_inner_smul_left,
      inner_planarSupportCurve_planarUnitVec, inner_planarTangentVec_planarUnitVec_self,
      mul_zero, add_zero, inner_sub_left, real_inner_smul_left,
      inner_planarTangentVec_planarUnitVec, tangentLen₂_def]
    have hneg : Real.sin (α - α') = -Real.sin (α' - α) := by
      rw [show α - α' = -(α' - α) by ring, Real.sin_neg]
    rw [hneg, mul_neg, div_mul_cancel₀ _ hsin]
    ring
  · rw [tangentIntersect_def, inner_add_left, real_inner_smul_left,
      inner_planarTangentVec_planarUnitVec, tangentLen₁_def, div_mul_cancel₀ _ hsin,
      inner_sub_left, real_inner_smul_left, inner_planarSupportCurve_planarUnitVec,
      inner_planarTangentVec_planarUnitVec_self, mul_zero, sub_zero]
    ring

/-- Strict positivity of `tangentLen₁ α α'` for $0 < \alpha' - \alpha < \pi$. -/
theorem tangentLen₁_pos {α α' : ℝ} (hpos : 0 < α' - α) (hlt : α' - α < Real.pi) :
    0 < γ.tangentLen₁ α α' := by
  have hsin : 0 < Real.sin (α' - α) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  rw [tangentLen₁_def]
  refine div_pos ?_ hsin
  let h : ℝ → ℝ := fun s ↦ inner ℝ (planarSupportCurve γ.support s) (planarUnitVec α')
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (γ.radiusOfCurvature s * Real.sin (α' - s)) s := by
    intro s
    let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarUnitVec α')
    have hd := L.hasFDerivAt.comp_hasDerivAt s (γ.hasDerivAt_planarSupportCurve s)
    convert hd using 1
    · ext t; simp [h, L, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    · dsimp only [L]
      rw [map_smul, InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_comm,
        inner_planarTangentVec_planarUnitVec]
  have hh_mono : StrictMonoOn h (Icc α α') := by
    refine strictMonoOn_of_deriv_pos (convex_Icc α α')
      (Differentiable.continuous fun s ↦ (hh_deriv s).differentiableAt).continuousOn ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hh_deriv s).deriv]
    have hs_sin : 0 < Real.sin (α' - s) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.2]) (by linarith [hs.1, hlt])
    exact mul_pos (γ.radiusOfCurvature_pos s) hs_sin
  have hlt_h : h α < h α' := hh_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hα' : h α' = γ.support α' := inner_planarSupportCurve_planarUnitVec γ.support α'
  dsimp only [h] at hlt_h hα'
  linarith

/-- Strict positivity of `tangentLen₂ α α'` for $0 < \alpha' - \alpha < \pi$. -/
theorem tangentLen₂_pos {α α' : ℝ} (hpos : 0 < α' - α) (hlt : α' - α < Real.pi) :
    0 < γ.tangentLen₂ α α' := by
  have hsin : 0 < Real.sin (α' - α) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  rw [tangentLen₂_def]
  refine div_pos ?_ hsin
  let g : ℝ → ℝ := fun s ↦ inner ℝ (planarSupportCurve γ.support s) (planarUnitVec α)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (γ.radiusOfCurvature s * Real.sin (α - s)) s := by
    intro s
    let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarUnitVec α)
    have hd := L.hasFDerivAt.comp_hasDerivAt s (γ.hasDerivAt_planarSupportCurve s)
    convert hd using 1
    · ext t; simp [g, L, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    · dsimp only [L]
      rw [map_smul, InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_comm,
        inner_planarTangentVec_planarUnitVec]
  have hg_anti : StrictAntiOn g (Icc α α') := by
    refine strictAntiOn_of_deriv_neg (convex_Icc α α')
      (Differentiable.continuous fun s ↦ (hg_deriv s).differentiableAt).continuousOn ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hg_deriv s).deriv]
    have hs_sin : Real.sin (α - s) < 0 := by
      have hp : 0 < Real.sin (s - α) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2, hlt])
      rw [show α - s = -(s - α) by ring, Real.sin_neg]
      linarith
    exact mul_neg_of_pos_of_neg (γ.radiusOfCurvature_pos s) hs_sin
  have hlt_g : g α' < g α := hg_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hα : g α = γ.support α := inner_planarSupportCurve_planarUnitVec γ.support α
  dsimp only [g] at hlt_g hα
  linarith

/-- For an exterior point $A \notin \gamma.\mathrm{body}$ with $(\alpha, \alpha') =
(\gamma.\mathrm{negTangentAngle}\ A, \gamma.\mathrm{posTangentAngle}\ A)$,
`tangentLen₁ γ α α' = dist A (γ.negTangentPt A)`. -/
theorem tangentLen₁_negTangentPt {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    γ.tangentLen₁ (γ.negTangentAngle A) (γ.posTangentAngle A) = dist A (γ.negTangentPt A) := by
  set α := γ.negTangentAngle A
  set α' := γ.posTangentAngle A
  obtain ⟨⟨hgt, hlt⟩, hsupp', _⟩ := γ.posTangentAngle_spec hA
  have hsin : 0 < Real.sin (α' - α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hray := (γ.sub_negTangentPt_eq hA).1
  rw [negTangentPt_def] at hray
  have hA_eq : A = planarSupportCurve γ.support α +
      dist A (γ.negTangentPt A) • planarTangentVec α := by
    rw [negTangentPt_def]
    dsimp only [α]
    exact (eq_add_of_sub_eq hray).trans (add_comm _ _)
  have hin : inner ℝ A (planarUnitVec α') =
      inner ℝ (planarSupportCurve γ.support α) (planarUnitVec α') +
        dist A (γ.negTangentPt A) * Real.sin (α' - α) := by
    conv_lhs => rw [hA_eq]
    rw [inner_add_left, real_inner_smul_left, inner_planarTangentVec_planarUnitVec]
  rw [tangentLen₁_def, ← hsupp', hin]
  field_simp [hsin.ne']
  ring

/-- For an exterior point $A \notin \gamma.\mathrm{body}$,
`tangentIntersect γ (γ.negTangentAngle A) (γ.posTangentAngle A) = A`. -/
theorem tangentIntersect_negTangentPt {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    γ.tangentIntersect (γ.negTangentAngle A) (γ.posTangentAngle A) = A := by
  rw [tangentIntersect_def, γ.tangentLen₁_negTangentPt hA, ← negTangentPt_def,
    ← (γ.sub_negTangentPt_eq hA).1]
  abel

/-- For an exterior point $A \notin \gamma.\mathrm{body}$ with $(\alpha, \alpha') =
(\gamma.\mathrm{negTangentAngle}\ A, \gamma.\mathrm{posTangentAngle}\ A)$,
`tangentLen₂ γ α α' = dist A (γ.posTangentPt A)`. -/
theorem tangentLen₂_negTangentPt {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    γ.tangentLen₂ (γ.negTangentAngle A) (γ.posTangentAngle A) = dist A (γ.posTangentPt A) := by
  set α := γ.negTangentAngle A
  set α' := γ.posTangentAngle A
  obtain ⟨⟨hgt, hlt⟩, _, _⟩ := γ.posTangentAngle_spec hA
  have hsin : 0 < Real.sin (α' - α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hA_eq := γ.tangentIntersect_negTangentPt hA
  rw [γ.tangentIntersect_eq_sub hsin.ne'] at hA_eq
  have hray := (γ.posTangentPt_sub_eq hA).1
  rw [posTangentPt_def] at hray
  have hsub2 : dist A (γ.posTangentPt A) • planarTangentVec α' =
      planarSupportCurve γ.support α' - A := by
    dsimp only [α']
    rw [posTangentPt_def]
    exact hray.symm
  have hsmul : (γ.tangentLen₂ α α' - dist A (γ.posTangentPt A)) • planarTangentVec α' = 0 := by
    calc (γ.tangentLen₂ α α' - dist A (γ.posTangentPt A)) • planarTangentVec α'
        = γ.tangentLen₂ α α' • planarTangentVec α' -
            dist A (γ.posTangentPt A) • planarTangentVec α' := by module
      _ = (planarSupportCurve γ.support α' - A) -
            (planarSupportCurve γ.support α' - A) := by
          rw [hsub2, ← hA_eq]
          congr 1
          abel
      _ = 0 := sub_self _
  have hnorm := congrArg norm hsmul
  rw [norm_smul, Real.norm_eq_abs, norm_planarTangentVec, mul_one, norm_zero,
    abs_eq_zero] at hnorm
  exact sub_eq_zero.mp hnorm

/-- Evaluation of `generatingFun` at the exterior tangent angles of $A \notin \gamma.\mathrm{body}$:
$H(\alpha, \alpha') = |Ax| + |Ax'|$. -/
theorem generatingFun_negTangentPt {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    γ.generatingFun (γ.negTangentAngle A) (γ.posTangentAngle A) =
      dist A (γ.negTangentPt A) + dist A (γ.posTangentPt A) := by
  rw [generatingFun_def, γ.tangentLen₁_negTangentPt hA, γ.tangentLen₂_negTangentPt hA]

/-! ### Partial Derivatives of `tangentLen₁`, `tangentLen₂`, `tangentIntersect`, and `generatingFun`
-/

private lemma trig_rot_left (α α' : ℝ) :
    Real.cos (α' - α) • planarTangentVec α - Real.sin (α' - α) • planarUnitVec α =
      planarTangentVec α' := by
  ext i
  fin_cases i
  · simp only [planarTangentVec_def, planarUnitVec_def]
    simp [Real.cos_sub, Real.sin_sub]
    linear_combination -Real.sin α' * Real.cos_sq_add_sin_sq α
  · simp only [planarTangentVec_def, planarUnitVec_def]
    simp [Real.cos_sub, Real.sin_sub]
    linear_combination Real.cos α' * Real.cos_sq_add_sin_sq α

private lemma trig_rot_right (α α' : ℝ) :
    Real.cos (α' - α) • planarTangentVec α' + Real.sin (α' - α) • planarUnitVec α' =
      planarTangentVec α := by
  ext i
  fin_cases i
  · simp only [planarTangentVec_def, planarUnitVec_def]
    simp [Real.cos_sub, Real.sin_sub]
    linear_combination -Real.sin α * Real.cos_sq_add_sin_sq α'
  · simp only [planarTangentVec_def, planarUnitVec_def]
    simp [Real.cos_sub, Real.sin_sub]
    linear_combination Real.cos α * Real.cos_sq_add_sin_sq α'

/-- Partial derivative of `tangentLen₁` with respect to $\alpha$:
$\partial_\alpha s_1(\alpha, \alpha') =
-\rho(\alpha) + s_1(\alpha, \alpha') \cot(\alpha' - \alpha)$. -/
theorem hasDerivAt_tangentLen₁_left {α α' : ℝ} (hsin : Real.sin (α' - α) ≠ 0) :
    HasDerivAt (fun t ↦ γ.tangentLen₁ t α')
      (-γ.radiusOfCurvature α +
        γ.tangentLen₁ α α' * (Real.cos (α' - α) / Real.sin (α' - α))) α := by
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarUnitVec α')
  have hnum : HasDerivAt (fun t ↦ γ.support α' - inner ℝ (planarSupportCurve γ.support t)
      (planarUnitVec α')) (-γ.radiusOfCurvature α * Real.sin (α' - α)) α := by
    have hd := (hasDerivAt_const α (γ.support α')).sub
      (L.hasFDerivAt.comp_hasDerivAt α (γ.hasDerivAt_planarSupportCurve α))
    convert hd using 1
    · ext t; simp [L, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    · dsimp only [L]
      rw [map_smul, InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_comm,
        inner_planarTangentVec_planarUnitVec]
      ring
  have hden : HasDerivAt (fun t ↦ Real.sin (α' - t)) (-Real.cos (α' - α)) α := by
    have hshift : HasDerivAt (fun t : ℝ ↦ α' - t) (-1) α := (hasDerivAt_id' α).const_sub α'
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (α' - α)).comp α hshift
  have hquot := hnum.div hden hsin
  convert hquot using 1
  · funext t
    exact tangentLen₁_def γ t α'
  · rw [tangentLen₁_def]
    field_simp [hsin]
    ring

/-- Partial derivative of `tangentLen₂` with respect to $\alpha'$:
$\partial_{\alpha'} s_2(\alpha, \alpha') =
\rho(\alpha') - s_2(\alpha, \alpha') \cot(\alpha' - \alpha)$. -/
theorem hasDerivAt_tangentLen₂_right {α α' : ℝ} (hsin : Real.sin (α' - α) ≠ 0) :
    HasDerivAt (fun t ↦ γ.tangentLen₂ α t)
      (γ.radiusOfCurvature α' -
        γ.tangentLen₂ α α' * (Real.cos (α' - α) / Real.sin (α' - α))) α' := by
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarUnitVec α)
  have hnum : HasDerivAt (fun t ↦ γ.support α - inner ℝ (planarSupportCurve γ.support t)
      (planarUnitVec α)) (γ.radiusOfCurvature α' * Real.sin (α' - α)) α' := by
    have hd := (hasDerivAt_const α' (γ.support α)).sub
      (L.hasFDerivAt.comp_hasDerivAt α' (γ.hasDerivAt_planarSupportCurve α'))
    convert hd using 1
    · ext t; simp [L, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    · simp only [L, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_right, real_inner_comm (planarTangentVec α'),
        inner_planarTangentVec_planarUnitVec]
      have hneg : Real.sin (α - α') = -Real.sin (α' - α) := by
        rw [show α - α' = -(α' - α) by ring, Real.sin_neg]
      rw [hneg]
      ring
  have hden : HasDerivAt (fun t ↦ Real.sin (t - α)) (Real.cos (α' - α)) α' := by
    have hshift : HasDerivAt (fun t : ℝ ↦ t - α) 1 α' := (hasDerivAt_id' α').sub_const α
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (α' - α)).comp α' hshift
  have hquot := hnum.div hden hsin
  convert hquot using 1
  · funext t
    exact tangentLen₂_def γ α t
  · rw [tangentLen₂_def]
    field_simp [hsin]

/-- Partial derivative of `tangentLen₁` with respect to $\alpha'$:
$\partial_{\alpha'} s_1(\alpha, \alpha') = s_2(\alpha, \alpha') / \sin(\alpha' - \alpha)$. -/
theorem hasDerivAt_tangentLen₁_right {α α' : ℝ} (hsin : Real.sin (α' - α) ≠ 0) :
    HasDerivAt (fun t ↦ γ.tangentLen₁ α t)
      (γ.tangentLen₂ α α' / Real.sin (α' - α)) α' := by
  have hp1 : ContDiff ℝ 1 γ.support := γ.contDiff_support.of_le (by norm_num)
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarSupportCurve γ.support α)
  have hnum : HasDerivAt (fun t ↦ γ.support t - inner ℝ (planarSupportCurve γ.support α)
      (planarUnitVec t)) (deriv γ.support α' -
        inner ℝ (planarSupportCurve γ.support α) (planarTangentVec α')) α' := by
    have hp := (hp1.differentiable one_ne_zero α').hasDerivAt
    have hin := L.hasFDerivAt.comp_hasDerivAt α' (hasDerivAt_planarUnitVec α')
    convert hp.sub hin using 1
    · ext t; simp [L, InnerProductSpace.toDual_apply_apply]
    · simp [L, InnerProductSpace.toDual_apply_apply]
  have hden : HasDerivAt (fun t ↦ Real.sin (t - α)) (Real.cos (α' - α)) α' := by
    have hshift : HasDerivAt (fun t : ℝ ↦ t - α) 1 α' := (hasDerivAt_id' α').sub_const α
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (α' - α)).comp α' hshift
  have hquot := hnum.div hden hsin
  have hrel : (deriv γ.support α' -
      inner ℝ (planarSupportCurve γ.support α) (planarTangentVec α')) =
      γ.tangentLen₁ α α' * Real.cos (α' - α) + γ.tangentLen₂ α α' := by
    have hint := congrArg (fun v ↦ inner ℝ v (planarTangentVec α'))
      (γ.tangentIntersect_eq_sub hsin)
    rw [tangentIntersect_def, inner_add_left, real_inner_smul_left,
      inner_planarTangentVec_planarTangentVec, Real.cos_sub, inner_sub_left,
      real_inner_smul_left, γ.inner_planarSupportCurve_planarTangentVec α',
      inner_planarTangentVec_self, mul_one] at hint
    rw [Real.cos_sub]
    linarith
  convert hquot using 1
  · funext t
    exact tangentLen₁_def γ α t
  · rw [hrel, tangentLen₁_def]
    field_simp [hsin]
    ring

/-- Partial derivative of `tangentLen₂` with respect to $\alpha$:
$\partial_\alpha s_2(\alpha, \alpha') = -s_1(\alpha, \alpha') / \sin(\alpha' - \alpha)$. -/
theorem hasDerivAt_tangentLen₂_left {α α' : ℝ} (hsin : Real.sin (α' - α) ≠ 0) :
    HasDerivAt (fun t ↦ γ.tangentLen₂ t α')
      (-γ.tangentLen₁ α α' / Real.sin (α' - α)) α := by
  have hp1 : ContDiff ℝ 1 γ.support := γ.contDiff_support.of_le (by norm_num)
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarSupportCurve γ.support α')
  have hnum : HasDerivAt (fun t ↦ γ.support t - inner ℝ (planarSupportCurve γ.support α')
      (planarUnitVec t)) (deriv γ.support α -
        inner ℝ (planarSupportCurve γ.support α') (planarTangentVec α)) α := by
    have hp := (hp1.differentiable one_ne_zero α).hasDerivAt
    have hin := L.hasFDerivAt.comp_hasDerivAt α (hasDerivAt_planarUnitVec α)
    convert hp.sub hin using 1
    · ext t; simp [L, InnerProductSpace.toDual_apply_apply]
    · simp [L, InnerProductSpace.toDual_apply_apply]
  have hden : HasDerivAt (fun t ↦ Real.sin (α' - t)) (-Real.cos (α' - α)) α := by
    have hshift : HasDerivAt (fun t : ℝ ↦ α' - t) (-1) α := (hasDerivAt_id' α).const_sub α'
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (α' - α)).comp α hshift
  have hquot := hnum.div hden hsin
  have hrel : (deriv γ.support α -
      inner ℝ (planarSupportCurve γ.support α') (planarTangentVec α)) =
      -γ.tangentLen₁ α α' - γ.tangentLen₂ α α' * Real.cos (α' - α) := by
    have hint := congrArg (fun v ↦ inner ℝ v (planarTangentVec α))
      (γ.tangentIntersect_eq_sub hsin)
    rw [tangentIntersect_def, inner_add_left, real_inner_smul_left,
      γ.inner_planarSupportCurve_planarTangentVec α, inner_planarTangentVec_self, mul_one,
      inner_sub_left, real_inner_smul_left, inner_planarTangentVec_planarTangentVec] at hint
    linarith
  convert hquot using 1
  · funext t
    exact tangentLen₂_def γ t α'
  · rw [hrel, tangentLen₂_def]
    field_simp [hsin]
    ring

/-- Partial derivative of `tangentIntersect` with respect to $\alpha$:
$\partial_\alpha \Phi(\alpha, \alpha') = \frac{s_1(\alpha, \alpha')}{\sin(\alpha' - \alpha)}
e'(\alpha')$. -/
theorem hasDerivAt_tangentIntersect_left {α α' : ℝ} (hsin : Real.sin (α' - α) ≠ 0) :
    HasDerivAt (fun t ↦ γ.tangentIntersect t α')
      ((γ.tangentLen₁ α α' / Real.sin (α' - α)) • planarTangentVec α') α := by
  have hd := (γ.hasDerivAt_planarSupportCurve α).add
    ((γ.hasDerivAt_tangentLen₁_left hsin).smul (hasDerivAt_planarTangentVec α))
  convert hd using 1
  · funext t
    exact tangentIntersect_def γ t α'
  · have hvec : γ.radiusOfCurvature α • planarTangentVec α +
        (γ.tangentLen₁ α α' • -planarUnitVec α +
          (-γ.radiusOfCurvature α +
            γ.tangentLen₁ α α' * (Real.cos (α' - α) / Real.sin (α' - α))) • planarTangentVec α) =
        (γ.tangentLen₁ α α' / Real.sin (α' - α)) •
          (Real.cos (α' - α) • planarTangentVec α - Real.sin (α' - α) • planarUnitVec α) := by
      ext i
      fin_cases i
      · dsimp only
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hsin]
        ring
      · dsimp only
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hsin]
        ring
    rw [hvec, trig_rot_left]

/-- Partial derivative of `tangentIntersect` with respect to $\alpha'$:
$\partial_{\alpha'} \Phi(\alpha, \alpha') = \frac{s_2(\alpha, \alpha')}{\sin(\alpha' - \alpha)}
e'(\alpha)$. -/
theorem hasDerivAt_tangentIntersect_right {α α' : ℝ} (hsin : Real.sin (α' - α) ≠ 0) :
    HasDerivAt (fun t ↦ γ.tangentIntersect α t)
      ((γ.tangentLen₂ α α' / Real.sin (α' - α)) • planarTangentVec α) α' := by
  have hd := (γ.hasDerivAt_planarSupportCurve α').sub
    ((γ.hasDerivAt_tangentLen₂_right hsin).smul (hasDerivAt_planarTangentVec α'))
  have hfun : (fun t ↦ planarSupportCurve γ.support t -
      γ.tangentLen₂ α t • planarTangentVec t) =ᶠ[𝓝 α'] (fun t ↦ γ.tangentIntersect α t) := by
    have hcont : Continuous (fun t ↦ Real.sin (t - α)) :=
      Real.continuous_sin.comp (continuous_id.sub continuous_const)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hsin)] with t ht
    exact (γ.tangentIntersect_eq_sub ht).symm
  refine (hd.congr_of_eventuallyEq hfun.symm).congr_deriv ?_
  have hvec : γ.radiusOfCurvature α' • planarTangentVec α' -
      (γ.tangentLen₂ α α' • -planarUnitVec α' +
        (γ.radiusOfCurvature α' -
          γ.tangentLen₂ α α' * (Real.cos (α' - α) / Real.sin (α' - α))) • planarTangentVec α') =
      (γ.tangentLen₂ α α' / Real.sin (α' - α)) •
        (Real.cos (α' - α) • planarTangentVec α' + Real.sin (α' - α) • planarUnitVec α') := by
    ext i
    fin_cases i
    · dsimp only
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsin]
      ring
    · dsimp only
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsin]
      ring
  rw [hvec, trig_rot_right]

/-! ### Partial Derivatives of the Generating Function (Lemma `lm:twist` and Equation `eq:gen`) -/

private lemma half_pi_sub_sin_cos_ne_zero {θ : ℝ} (hpos : 0 < θ) (hlt : θ < Real.pi) :
    Real.sin ((Real.pi - θ) / 2) ≠ 0 ∧ Real.cos ((Real.pi - θ) / 2) ≠ 0 :=
  ⟨(Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne',
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'⟩

private lemma one_sub_cos_eq_two_cos_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.cos ((Real.pi - θ) / 2) ^ 2 := by
  conv_lhs =>
    rw [show θ = Real.pi - 2 * ((Real.pi - θ) / 2) by ring, Real.cos_pi_sub, Real.cos_two_mul]
  have hpyth := Real.sin_sq_add_cos_sq ((Real.pi - θ) / 2)
  linarith

private lemma sin_eq_two_sin_cos_half (θ : ℝ) :
    Real.sin θ = 2 * Real.sin ((Real.pi - θ) / 2) * Real.cos ((Real.pi - θ) / 2) := by
  conv_lhs =>
    rw [show θ = Real.pi - 2 * ((Real.pi - θ) / 2) by ring, Real.sin_pi_sub, Real.sin_two_mul]

private lemma one_sub_cos_div_sin_eq_inv_tan {θ : ℝ} (hpos : 0 < θ) (hlt : θ < Real.pi) :
    (1 - Real.cos θ) / Real.sin θ = (Real.tan ((Real.pi - θ) / 2))⁻¹ := by
  obtain ⟨hsin_half, hcos_half⟩ := half_pi_sub_sin_cos_ne_zero hpos hlt
  rw [one_sub_cos_eq_two_cos_sq, sin_eq_two_sin_cos_half, Real.tan_eq_sin_div_cos]
  field_simp [hsin_half, hcos_half]

private lemma one_sub_cos_div_sin_sq_eq {θ : ℝ} (hpos : 0 < θ) (hlt : θ < Real.pi) :
    (1 - Real.cos θ) / Real.sin θ ^ 2 = (2 * Real.sin ((Real.pi - θ) / 2) ^ 2)⁻¹ := by
  obtain ⟨hsin_half, hcos_half⟩ := half_pi_sub_sin_cos_ne_zero hpos hlt
  rw [one_sub_cos_eq_two_cos_sq, sin_eq_two_sin_cos_half]
  field_simp [hsin_half, hcos_half]

/-- First partial derivative of `generatingFun` with respect to $\alpha$ (Lemma `lm:twist`,
equation `eq:twist` #1):
$\partial_\alpha H(\alpha, \alpha') = -\rho(\alpha) - s_1(\alpha, \alpha') / \tan(\varphi / 2)$,
where $\varphi = \pi - (\alpha' - \alpha)$. -/
theorem hasDerivAt_generatingFun_left {α α' : ℝ} (hpos : 0 < α' - α) (hlt : α' - α < Real.pi) :
    HasDerivAt (fun t ↦ γ.generatingFun t α')
      (-γ.radiusOfCurvature α -
        γ.tangentLen₁ α α' / Real.tan ((Real.pi - (α' - α)) / 2)) α := by
  have hsin : Real.sin (α' - α) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  have hd := (γ.hasDerivAt_tangentLen₁_left hsin).add (γ.hasDerivAt_tangentLen₂_left hsin)
  convert hd using 1
  · funext t
    exact generatingFun_def γ t α'
  · have hid := one_sub_cos_div_sin_eq_inv_tan hpos hlt
    rw [div_eq_mul_inv, ← hid]
    ring

/-- First partial derivative of `generatingFun` with respect to $\alpha'$ (Lemma `lm:twist`,
equation `eq:twist` #2):
$\partial_{\alpha'} H(\alpha, \alpha') = \rho(\alpha') + s_2(\alpha, \alpha') / \tan(\varphi / 2)$,
where $\varphi = \pi - (\alpha' - \alpha)$. -/
theorem hasDerivAt_generatingFun_right {α α' : ℝ} (hpos : 0 < α' - α) (hlt : α' - α < Real.pi) :
    HasDerivAt (fun t ↦ γ.generatingFun α t)
      (γ.radiusOfCurvature α' +
        γ.tangentLen₂ α α' / Real.tan ((Real.pi - (α' - α)) / 2)) α' := by
  have hsin : Real.sin (α' - α) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  have hd := (γ.hasDerivAt_tangentLen₁_right hsin).add (γ.hasDerivAt_tangentLen₂_right hsin)
  convert hd using 1
  · funext t
    exact generatingFun_def γ α t
  · have hid := one_sub_cos_div_sin_eq_inv_tan hpos hlt
    rw [div_eq_mul_inv, ← hid]
    ring

/-- Mixed second partial derivative of `generatingFun` (Lemma `lm:twist`, equation `eq:twist` #3):
$\partial_\alpha \partial_{\alpha'} H(\alpha, \alpha') =
-\frac{s_1(\alpha, \alpha') + s_2(\alpha, \alpha')}{2 \sin^2(\varphi / 2)}$
with $\varphi = \pi - (\alpha' - \alpha)$. -/
theorem hasDerivAt_deriv_generatingFun_right_left {α α' : ℝ}
    (hpos : 0 < α' - α) (hlt : α' - α < Real.pi) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ γ.generatingFun t s) α')
      (-(γ.tangentLen₁ α α' + γ.tangentLen₂ α α') /
        (2 * Real.sin ((Real.pi - (α' - α)) / 2) ^ 2)) α := by
  have hsin : Real.sin (α' - α) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  let f : ℝ → ℝ := fun t ↦ γ.radiusOfCurvature α' +
    γ.tangentLen₂ t α' * ((1 - Real.cos (α' - t)) / Real.sin (α' - t))
  have hshift : HasDerivAt (fun t : ℝ ↦ α' - t) (-1) α := (hasDerivAt_id' α).const_sub α'
  have hnum : HasDerivAt (fun t ↦ 1 - Real.cos (α' - t)) (-Real.sin (α' - α)) α := by
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (α' - t)) (Real.sin (α' - α)) α := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (α' - α)).comp α hshift
    convert (hasDerivAt_const α 1).sub hcos using 1
    ring
  have hden : HasDerivAt (fun t ↦ Real.sin (α' - t)) (-Real.cos (α' - α)) α := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (α' - α)).comp α hshift
  have htrig : HasDerivAt (fun t ↦ (1 - Real.cos (α' - t)) / Real.sin (α' - t))
      (-(1 - Real.cos (α' - α)) / Real.sin (α' - α) ^ 2) α := by
    convert hnum.div hden hsin using 1
    have hpyth := Real.sin_sq_add_cos_sq (α' - α)
    field_simp [hsin]
    linarith
  have hf_deriv : HasDerivAt f
      (-(γ.tangentLen₁ α α' + γ.tangentLen₂ α α') *
        ((1 - Real.cos (α' - α)) / Real.sin (α' - α) ^ 2)) α := by
    have hd := (hasDerivAt_const α (γ.radiusOfCurvature α')).add
      ((γ.hasDerivAt_tangentLen₂_left hsin).mul htrig)
    convert hd using 1
    field_simp [hsin]
    ring
  have hev : f =ᶠ[𝓝 α] (fun t ↦ deriv (fun s ↦ γ.generatingFun t s) α') := by
    have hcont : Continuous (fun t : ℝ ↦ α' - t) := continuous_const.sub continuous_id
    have hmem : Ioo (0 : ℝ) Real.pi ∈ 𝓝 (α' - α) := isOpen_Ioo.mem_nhds ⟨hpos, hlt⟩
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hmem] with t ht
    dsimp only [f]
    have hid := one_sub_cos_div_sin_eq_inv_tan ht.1 ht.2
    dsimp only at hid
    rw [(γ.hasDerivAt_generatingFun_right ht.1 ht.2).deriv, div_eq_mul_inv (γ.tangentLen₂ t α'),
      ← hid]
  refine (hf_deriv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [one_sub_cos_div_sin_sq_eq hpos hlt]
  ring

/-- Strict monotone twist condition $\partial_\alpha \partial_{\alpha'} H(\alpha, \alpha') < 0$
for $0 < \alpha' - \alpha < \pi$. -/
theorem deriv_generatingFun_right_left_neg {α α' : ℝ}
    (hpos : 0 < α' - α) (hlt : α' - α < Real.pi) :
    deriv (fun t ↦ deriv (fun s ↦ γ.generatingFun t s) α') α < 0 := by
  rw [(γ.hasDerivAt_deriv_generatingFun_right_left hpos hlt).deriv]
  have hsum : 0 < γ.tangentLen₁ α α' + γ.tangentLen₂ α α' :=
    add_pos (γ.tangentLen₁_pos hpos hlt) (γ.tangentLen₂_pos hpos hlt)
  have hsin : 0 < Real.sin ((Real.pi - (α' - α)) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hsum) (by positivity)

/-- Variational critical-point condition (equation `eq:gen`): for $A \notin \gamma.\mathrm{body}$
with $(\alpha, \alpha', \alpha'') = (\mathrm{negTangentAngle}\ A, \mathrm{posTangentAngle}\ A,
\mathrm{outTangentAngle}\ A)$, $\alpha'$ is a critical point of
$\theta \mapsto H(\alpha, \theta) + H(\theta, \alpha'')$. -/
theorem deriv_generatingFun_critical {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    deriv (fun θ ↦
      γ.generatingFun (γ.negTangentAngle A) θ +
      γ.generatingFun θ (γ.outTangentAngle A)) (γ.posTangentAngle A) = 0 := by
  set α := γ.negTangentAngle A
  set α' := γ.posTangentAngle A
  set α'' := γ.outTangentAngle A
  obtain ⟨⟨hgt', hlt'⟩, _, _⟩ := γ.posTangentAngle_spec hA
  obtain ⟨⟨hgt'', hlt''⟩, hout_eq⟩ := γ.outTangentAngle_spec hA
  have hd1 := γ.hasDerivAt_generatingFun_right (sub_pos.mpr hgt') (by linarith)
  have hd2 := γ.hasDerivAt_generatingFun_left (sub_pos.mpr hgt'') (by linarith)
  have hterm1 : γ.radiusOfCurvature α' +
      γ.tangentLen₂ α α' / Real.tan ((Real.pi - (α' - α)) / 2) =
      γ.radiusOfCurvature α' + γ.auxCircleRadius A := by
    rw [γ.tangentLen₂_negTangentPt hA, ← tangentAngle_def, ← auxCircleRadius_def]
  have hterm2 : -γ.radiusOfCurvature α' -
      γ.tangentLen₁ α' α'' / Real.tan ((Real.pi - (α'' - α')) / 2) =
      -γ.radiusOfCurvature α' - γ.auxCircleRadius A := by
    set φ' := Real.pi - (α'' - α')
    have hsin_half : Real.sin (φ' / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by dsimp only [φ']; linarith)
        (by dsimp only [φ']; linarith)).ne'
    have hcos_half : Real.cos (φ' / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by dsimp only [φ']; linarith, by dsimp only [φ']; linarith⟩).ne'
    have hnum_eq : γ.support α'' - inner ℝ (planarSupportCurve γ.support α') (planarUnitVec α'') =
        γ.auxCircleRadius A * (1 + Real.cos (α'' - α')) := by
      rw [auxCircleCenter_def, inner_add_left, real_inner_smul_left, posTangentPt_def,
        inner_planarUnitVec_planarUnitVec, show α' - α'' = -(α'' - α') by ring,
        Real.cos_neg] at hout_eq
      change inner ℝ (planarSupportCurve γ.support α') (planarUnitVec α'') +
        γ.auxCircleRadius A * Real.cos (α'' - α') - γ.support α'' = -γ.auxCircleRadius A
        at hout_eq
      linarith
    have htan_eq : (1 + Real.cos (α'' - α')) / Real.sin (α'' - α') = Real.tan (φ' / 2) := by
      have hang : α'' - α' = Real.pi - 2 * (φ' / 2) := by dsimp only [φ']; ring
      rw [hang, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_two_mul, Real.sin_two_mul,
        Real.tan_eq_sin_div_cos]
      have hpyth := Real.sin_sq_add_cos_sq (φ' / 2)
      field_simp [hsin_half, hcos_half]
      linarith
    have htan_ne : Real.tan (φ' / 2) ≠ 0 :=
      (Real.tan_pos_of_pos_of_lt_pi_div_two (by dsimp only [φ']; linarith)
        (by dsimp only [φ']; linarith)).ne'
    have hs1_eq : γ.tangentLen₁ α' α'' = γ.auxCircleRadius A * Real.tan (φ' / 2) := by
      rw [tangentLen₁_def, hnum_eq, mul_div_assoc, htan_eq]
    rw [hs1_eq, mul_div_cancel_right₀ _ htan_ne]
  have hsum := (hd1.add hd2).deriv
  change deriv (fun θ ↦ γ.generatingFun α θ + γ.generatingFun θ α'') α' = _ at hsum
  rw [hsum, hterm1, hterm2]
  ring

private lemma tan_pi_sub_half_eq {D : ℝ} (hpos : 0 < D) (hlt : D < Real.pi) :
    Real.tan ((Real.pi - D) / 2) = (1 + Real.cos D) / Real.sin D := by
  have hsin : Real.sin D ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  have hcos : 1 - Real.cos D ≠ 0 := by
    nlinarith [Real.sin_sq_add_cos_sq D, sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos hlt)]
  have hinv := congrArg Inv.inv (one_sub_cos_div_sin_eq_inv_tan hpos hlt)
  rw [inv_inv, inv_div] at hinv
  rw [← hinv, div_eq_div_iff hcos hsin]
  linear_combination Real.sin_sq_add_cos_sq D

private lemma tangentIntersect_not_mem_body {α α' : ℝ}
    (hpos : 0 < α' - α) (hlt : α' - α < Real.pi) :
    γ.tangentIntersect α α' ∉ planarSupportBody γ.support γ.isPlanarSupportFun := by
  set A := γ.tangentIntersect α α'
  have hsupp : inner ℝ A (planarUnitVec α) = γ.support α := by
    dsimp only [A]
    rw [tangentIntersect_def, inner_add_left, real_inner_smul_left,
      inner_planarSupportCurve_planarUnitVec, inner_planarTangentVec_planarUnitVec_self,
      mul_zero, add_zero]
  have hperp : 0 < inner ℝ (A - planarSupportCurve γ.support α) (planarTangentVec α) := by
    dsimp only [A]
    rw [tangentIntersect_def, add_sub_cancel_left, real_inner_smul_left,
      inner_planarTangentVec_self, mul_one]
    exact γ.tangentLen₁_pos hpos hlt
  rw [γ.not_mem_body_iff_exists_supportGap_pos]
  have hz : γ.supportGap A α = 0 := by rw [supportGap_def, hsupp, sub_self]
  have hlim := (γ.hasDerivAt_supportGap A α).tendsto_slope_zero
  rw [hz] at hlim
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hlim.eventually_const_lt hperp))
  refine ⟨α + δ / 2, ?_⟩
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have hsl := hball hdist (Set.mem_compl_singleton_iff.mpr (by linarith : δ / 2 ≠ 0))
  change 0 < (δ / 2)⁻¹ * (γ.supportGap A (α + δ / 2) - 0) at hsl
  nlinarith [inv_pos.mpr (by linarith : 0 < δ / 2)]

private lemma tangentIntersect_angles {α α' : ℝ}
    (hpos : 0 < α' - α) (hlt : α' - α < Real.pi) :
    let A := γ.tangentIntersect α α'
    ∃ k : ℤ,
      γ.negTangentAngle A = α - k * (2 * Real.pi) ∧
      γ.posTangentAngle A = α' - k * (2 * Real.pi) ∧
      γ.tangentAngle A = Real.pi - (α' - α) ∧
      γ.auxCircleRadius A = γ.tangentLen₂ α α' / Real.tan ((Real.pi - (α' - α)) / 2) ∧
      γ.auxCircleCenter A =
        planarSupportCurve γ.support α' + γ.auxCircleRadius A • planarUnitVec α' := by
  intro A
  have hA_out := γ.tangentIntersect_not_mem_body hpos hlt
  have hsin : Real.sin (α' - α) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  set k : ℤ := ⌊α / (2 * Real.pi)⌋
  have hk : α - k * (2 * Real.pi) ∈ Ico 0 (2 * Real.pi) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    refine ⟨?_, ?_⟩
    · have := (mul_le_mul_iff_of_pos_right h2pi).mpr (Int.floor_le (α / (2 * Real.pi)))
      rw [div_mul_cancel₀ _ h2pi.ne'] at this; linarith
    · have := (mul_lt_mul_iff_of_pos_right h2pi).mpr (Int.lt_floor_add_one (α / (2 * Real.pi)))
      rw [div_mul_cancel₀ _ h2pi.ne'] at this; linarith
  set α₀ := α - k * (2 * Real.pi)
  set α'₀ := α' - k * (2 * Real.pi)
  have hshift_eq : ∀ t : ℝ, t - k * (2 * Real.pi) = t + (-k : ℤ) * (2 * Real.pi) := fun t ↦ by
    push_cast; ring
  have hpt₀ : planarSupportCurve γ.support α₀ = planarSupportCurve γ.support α := by
    dsimp only [α₀]; rw [hshift_eq]; exact γ.periodic_planarSupportCurve.int_mul (-k) α
  have hdir₀ : planarUnitVec α₀ = planarUnitVec α := by
    dsimp only [α₀]; rw [hshift_eq]; exact Function.Periodic.int_mul planarUnitVec_add_two_pi (-k) α
  have htan₀ : planarTangentVec α₀ = planarTangentVec α := by
    dsimp only [α₀]
    rw [hshift_eq]
    exact Function.Periodic.int_mul planarTangentVec_add_two_pi (-k) α
  have hsupp₀ : γ.support α₀ = γ.support α := by
    dsimp only [α₀]; rw [hshift_eq]; exact γ.periodic_support.int_mul (-k) α
  have hneg_eq : α₀ = γ.negTangentAngle A := by
    refine γ.negTangentAngle_unique hA_out hk ?_ ?_
    · rw [hdir₀, hsupp₀]
      rw [tangentIntersect_def, inner_add_left, real_inner_smul_left,
        inner_planarSupportCurve_planarUnitVec, inner_planarTangentVec_planarUnitVec_self,
        mul_zero, add_zero]
    · rw [hpt₀, htan₀]
      rw [tangentIntersect_def, add_sub_cancel_left, real_inner_smul_left,
        inner_planarTangentVec_self, mul_one]
      exact γ.tangentLen₁_pos hpos hlt
  have hpt'₀ : planarSupportCurve γ.support α'₀ = planarSupportCurve γ.support α' := by
    dsimp only [α'₀]; rw [hshift_eq]; exact γ.periodic_planarSupportCurve.int_mul (-k) α'
  have hdir'₀ : planarUnitVec α'₀ = planarUnitVec α' := by
    dsimp only [α'₀]
    rw [hshift_eq]
    exact Function.Periodic.int_mul planarUnitVec_add_two_pi (-k) α'
  have htan'₀ : planarTangentVec α'₀ = planarTangentVec α' := by
    dsimp only [α'₀]
    rw [hshift_eq]
    exact Function.Periodic.int_mul planarTangentVec_add_two_pi (-k) α'
  have hsupp'₀ : γ.support α'₀ = γ.support α' := by
    dsimp only [α'₀]; rw [hshift_eq]; exact γ.periodic_support.int_mul (-k) α'
  have hpos_eq : α'₀ = γ.posTangentAngle A := by
    refine γ.posTangentAngle_unique hA_out ?_ ?_ ?_
    · rw [← hneg_eq]; dsimp only [α₀, α'₀]; exact ⟨by linarith, by linarith⟩
    · rw [hdir'₀, hsupp'₀]
      rw [γ.tangentIntersect_eq_sub hsin, inner_sub_left, real_inner_smul_left,
        inner_planarSupportCurve_planarUnitVec, inner_planarTangentVec_planarUnitVec_self,
        mul_zero, sub_zero]
    · rw [hpt'₀, htan'₀]
      rw [γ.tangentIntersect_eq_sub hsin, sub_sub_cancel_left, inner_neg_left,
        real_inner_smul_left, inner_planarTangentVec_self, mul_one]
      exact neg_lt_zero.mpr (γ.tangentLen₂_pos hpos hlt)
  have htang : γ.tangentAngle A = Real.pi - (α' - α) := by
    rw [tangentAngle_def, ← hneg_eq, ← hpos_eq]; dsimp only [α₀, α'₀]; ring
  have hdist : dist A (γ.posTangentPt A) = γ.tangentLen₂ α α' := by
    rw [posTangentPt_def, ← hpos_eq, hpt'₀]
    dsimp only [A]
    rw [γ.tangentIntersect_eq_sub hsin, dist_comm, dist_eq_norm, sub_sub_cancel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (γ.tangentLen₂_pos hpos hlt),
      norm_planarTangentVec, mul_one]
  have hR : γ.auxCircleRadius A =
      γ.tangentLen₂ α α' / Real.tan ((Real.pi - (α' - α)) / 2) := by
    rw [auxCircleRadius_def, hdist, htang]
  have hC : γ.auxCircleCenter A =
      planarSupportCurve γ.support α' + γ.auxCircleRadius A • planarUnitVec α' := by
    rw [auxCircleCenter_def, posTangentPt_def, ← hpos_eq, hpt'₀, hdir'₀]
  exact ⟨k, hneg_eq.symm, hpos_eq.symm, htang, hR, hC⟩

/-- Variational circle-tangency characterization (equation `eq:gen`): for
$0 < \alpha' - \alpha < \pi$ and $0 < \alpha'' - \alpha' < \pi$, $\alpha'$ is a critical point of
$\theta \mapsto H(\alpha, \theta) + H(\theta, \alpha'')$ if and only if there exists a circle
centered at $\gamma(\alpha') + R e(\alpha')$ ($R > 0$) tangent to $\gamma$ at $\gamma(\alpha')$
and tangent to the tangent lines at $\gamma(\alpha)$ and $\gamma(\alpha'')$. -/
theorem deriv_generatingFun_critical_iff_circle {α α' α'' : ℝ}
    (hpos₁ : 0 < α' - α) (hlt₁ : α' - α < Real.pi)
    (hpos₂ : 0 < α'' - α') (hlt₂ : α'' - α' < Real.pi) :
    deriv (fun θ ↦ γ.generatingFun α θ + γ.generatingFun θ α'') α' = 0 ↔
      ∃ R > 0,
        let C := planarSupportCurve γ.support α' + R • planarUnitVec α'
        inner ℝ C (planarUnitVec α) - γ.support α = -R ∧
        inner ℝ C (planarUnitVec α'') - γ.support α'' = -R := by
  have hd1 := γ.hasDerivAt_generatingFun_right hpos₁ hlt₁
  have hd2 := γ.hasDerivAt_generatingFun_left hpos₂ hlt₂
  have hderiv : deriv (fun θ ↦ γ.generatingFun α θ + γ.generatingFun θ α'') α' =
      γ.tangentLen₂ α α' / Real.tan ((Real.pi - (α' - α)) / 2) -
        γ.tangentLen₁ α' α'' / Real.tan ((Real.pi - (α'' - α')) / 2) := by
    have hs := (hd1.add hd2).deriv
    change deriv (fun θ ↦ γ.generatingFun α θ + γ.generatingFun θ α'') α' = _ at hs
    rw [hs]; ring
  have hsin₁ : 0 < Real.sin (α' - α) := Real.sin_pos_of_pos_of_lt_pi hpos₁ hlt₁
  have hsin₂ : 0 < Real.sin (α'' - α') := Real.sin_pos_of_pos_of_lt_pi hpos₂ hlt₂
  have htan₁ : Real.tan ((Real.pi - (α' - α)) / 2) = (1 + Real.cos (α' - α)) / Real.sin (α' - α) :=
    tan_pi_sub_half_eq hpos₁ hlt₁
  have htan₂ : Real.tan ((Real.pi - (α'' - α')) / 2) =
      (1 + Real.cos (α'' - α')) / Real.sin (α'' - α') := tan_pi_sub_half_eq hpos₂ hlt₂
  have htan₁_pos : 0 < Real.tan ((Real.pi - (α' - α)) / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have htan₂_pos : 0 < Real.tan ((Real.pi - (α'' - α')) / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hcos₁_pos : 0 < 1 + Real.cos (α' - α) := by
    nlinarith [Real.sin_sq_add_cos_sq (α' - α), sq_pos_of_pos hsin₁]
  have hcos₂_pos : 0 < 1 + Real.cos (α'' - α') := by
    nlinarith [Real.sin_sq_add_cos_sq (α'' - α'), sq_pos_of_pos hsin₂]
  have hiff₁ : ∀ R : ℝ,
      inner ℝ (planarSupportCurve γ.support α' + R • planarUnitVec α') (planarUnitVec α) -
        γ.support α = -R ↔
      R = γ.tangentLen₂ α α' / Real.tan ((Real.pi - (α' - α)) / 2) := by
    intro R
    rw [inner_add_left, real_inner_smul_left, inner_planarUnitVec_planarUnitVec]
    have hmul : (γ.support α - inner ℝ (planarSupportCurve γ.support α') (planarUnitVec α)) =
        γ.tangentLen₂ α α' * Real.sin (α' - α) := by
      rw [tangentLen₂_def, div_mul_cancel₀ _ hsin₁.ne']
    rw [htan₁]
    constructor
    · intro h
      have heq : R * (1 + Real.cos (α' - α)) = γ.tangentLen₂ α α' * Real.sin (α' - α) := by
        linarith
      field_simp [hsin₁.ne', hcos₁_pos.ne']
      linarith
    · intro hR
      rw [hR] at *
      have heq : γ.tangentLen₂ α α' / ((1 + Real.cos (α' - α)) / Real.sin (α' - α)) *
          (1 + Real.cos (α' - α)) = γ.tangentLen₂ α α' * Real.sin (α' - α) := by
        field_simp [hsin₁.ne', hcos₁_pos.ne']
      linarith
  have hiff₂ : ∀ R : ℝ,
      inner ℝ (planarSupportCurve γ.support α' + R • planarUnitVec α') (planarUnitVec α'') -
        γ.support α'' = -R ↔
      R = γ.tangentLen₁ α' α'' / Real.tan ((Real.pi - (α'' - α')) / 2) := by
    intro R
    rw [inner_add_left, real_inner_smul_left, inner_planarUnitVec_planarUnitVec,
      show α' - α'' = -(α'' - α') by ring, Real.cos_neg]
    have hmul : (γ.support α'' - inner ℝ (planarSupportCurve γ.support α') (planarUnitVec α'')) =
        γ.tangentLen₁ α' α'' * Real.sin (α'' - α') := by
      rw [tangentLen₁_def, div_mul_cancel₀ _ hsin₂.ne']
    rw [htan₂]
    constructor
    · intro h
      have heq : R * (1 + Real.cos (α'' - α')) = γ.tangentLen₁ α' α'' * Real.sin (α'' - α') := by
        linarith
      field_simp [hsin₂.ne', hcos₂_pos.ne']
      linarith
    · intro hR
      rw [hR] at *
      have heq : γ.tangentLen₁ α' α'' / ((1 + Real.cos (α'' - α')) / Real.sin (α'' - α')) *
          (1 + Real.cos (α'' - α')) = γ.tangentLen₁ α' α'' * Real.sin (α'' - α') := by
        field_simp [hsin₂.ne', hcos₂_pos.ne']
      linarith
  rw [hderiv, sub_eq_zero]
  constructor
  · intro heq
    refine ⟨γ.tangentLen₂ α α' / Real.tan ((Real.pi - (α' - α)) / 2),
      div_pos (γ.tangentLen₂_pos hpos₁ hlt₁) htan₁_pos, (hiff₁ _).mpr rfl, (hiff₂ _).mpr heq⟩
  · rintro ⟨R, _, h1, h2⟩
    exact ((hiff₁ R).mp h1).symm.trans ((hiff₂ R).mp h2)

/-- Variational equivalence (equation `eq:gen`): for $0 < \alpha' - \alpha < \pi$ and
$0 < \alpha'' - \alpha' < \pi$, $\alpha'$ is a critical point of
$\theta \mapsto H(\alpha, \theta) + H(\theta, \alpha'')$ if and only if
$F(\Phi(\alpha, \alpha')) = \Phi(\alpha', \alpha'')$, i.e., $F(x, x') = (x', x'')$. -/
theorem deriv_generatingFun_critical_iff {α α' α'' : ℝ}
    (hpos₁ : 0 < α' - α) (hlt₁ : α' - α < Real.pi)
    (hpos₂ : 0 < α'' - α') (hlt₂ : α'' - α' < Real.pi) :
    deriv (fun θ ↦ γ.generatingFun α θ + γ.generatingFun θ α'') α' = 0 ↔
      γ.outerLengthBilliard (γ.tangentIntersect α α') = γ.tangentIntersect α' α'' := by
  set A := γ.tangentIntersect α α'
  have hA_out := γ.tangentIntersect_not_mem_body hpos₁ hlt₁
  obtain ⟨k, hneg, hpos, _, hR, hC⟩ := γ.tangentIntersect_angles hpos₁ hlt₁
  have hsin₂ : 0 < Real.sin (α'' - α') := Real.sin_pos_of_pos_of_lt_pi hpos₂ hlt₂
  have hshift : ∀ t : ℝ, t - k * (2 * Real.pi) = t + (-k : ℤ) * (2 * Real.pi) := fun t ↦ by
    push_cast; ring
  have hcrit_out : deriv (fun θ ↦ γ.generatingFun α θ + γ.generatingFun θ α'') α' = 0 ↔
      α'' - k * (2 * Real.pi) = γ.outTangentAngle A := by
    rw [γ.deriv_generatingFun_critical_iff_circle hpos₁ hlt₁ hpos₂ hlt₂]
    constructor
    · rintro ⟨R, _, h1, h2⟩
      have htan₁ : R = γ.tangentLen₂ α α' / Real.tan ((Real.pi - (α' - α)) / 2) := by
        have hsin₁ := Real.sin_pos_of_pos_of_lt_pi hpos₁ hlt₁
        have hcos₁ : 0 < 1 + Real.cos (α' - α) := by
          nlinarith [Real.sin_sq_add_cos_sq (α' - α), sq_pos_of_pos hsin₁]
        rw [inner_add_left, real_inner_smul_left, inner_planarUnitVec_planarUnitVec] at h1
        have hmul : γ.support α - inner ℝ (planarSupportCurve γ.support α') (planarUnitVec α) =
            γ.tangentLen₂ α α' * Real.sin (α' - α) := by
          rw [tangentLen₂_def, div_mul_cancel₀ _ hsin₁.ne']
        rw [tan_pi_sub_half_eq hpos₁ hlt₁]
        field_simp [hsin₁.ne', hcos₁.ne']; linarith
      have hR_eq : R = γ.auxCircleRadius A := htan₁.trans hR.symm
      rw [hR_eq, ← hC] at h2
      refine γ.outTangentAngle_unique hA_out ?_ ?_
      · rw [hpos]; exact ⟨by linarith, by linarith⟩
      · rw [hshift, Function.Periodic.int_mul planarUnitVec_add_two_pi (-k) α'',
          γ.periodic_support.int_mul (-k) α'']
        exact h2
    · intro hout
      refine ⟨γ.auxCircleRadius A, γ.auxCircleRadius_pos hA_out, ?_, ?_⟩
      · rw [← hC]
        have h := (γ.auxCircle_negTangent_contact hA_out).2.1
        rw [hneg, hshift, Function.Periodic.int_mul planarUnitVec_add_two_pi (-k) α,
          γ.periodic_support.int_mul (-k) α, inner_add_left, real_inner_smul_left,
          inner_planarUnitVec_self, mul_one] at h
        linarith
      · rw [← hC]
        have h := (γ.outTangentAngle_spec hA_out).2
        rw [← hout, hshift, Function.Periodic.int_mul planarUnitVec_add_two_pi (-k) α'',
          γ.periodic_support.int_mul (-k) α''] at h
        exact h
  rw [hcrit_out]
  constructor
  · intro hout
    rw [outerLengthBilliard_def, hpos, ← hout]
    have h1 : γ.support (α'' - k * (2 * Real.pi)) = γ.support α'' := by
      rw [hshift]; exact γ.periodic_support.int_mul (-k) α''
    have h2 : planarSupportCurve γ.support (α' - k * (2 * Real.pi)) =
        planarSupportCurve γ.support α' := by
      rw [hshift]; exact γ.periodic_planarSupportCurve.int_mul (-k) α'
    have h3 : planarUnitVec (α'' - k * (2 * Real.pi)) = planarUnitVec α'' := by
      rw [hshift]; exact Function.Periodic.int_mul planarUnitVec_add_two_pi (-k) α''
    have h4 : planarTangentVec (α' - k * (2 * Real.pi)) = planarTangentVec α' := by
      rw [hshift]; exact Function.Periodic.int_mul planarTangentVec_add_two_pi (-k) α'
    have hsin_shift : Real.sin ((α'' - k * (2 * Real.pi)) - (α' - k * (2 * Real.pi))) =
        Real.sin (α'' - α') := by ring_nf
    dsimp only
    rw [h1, h2, h3, h4, hsin_shift, tangentIntersect_def, tangentLen₁_def]
  · intro hF_eq
    set A' := γ.outerLengthBilliard A
    obtain ⟨_, _, _, hF_out, _, hsupp_out, _, hperp_out⟩ := γ.outerLengthBilliard_ray_param hA_out
    obtain ⟨m, hm⟩ := γ.negTangentAngle_outerLengthBilliard_mod hA_out
    have hm_eq : γ.negTangentAngle A' = α' + (m - k : ℤ) * (2 * Real.pi) := by
      rw [hm, hpos]; push_cast; ring
    have huniq₁ := γ.posTangentAngle_unique hF_out (α' := α'' + (m - k : ℤ) * (2 * Real.pi))
      (by rw [hm_eq]; exact ⟨by linarith, by linarith⟩)
      (by
        rw [Function.Periodic.int_mul planarUnitVec_add_two_pi (m - k) α'',
          γ.periodic_support.int_mul (m - k) α'']
        change inner ℝ A' (planarUnitVec α'') = γ.support α''
        rw [hF_eq, γ.tangentIntersect_eq_sub hsin₂.ne', inner_sub_left, real_inner_smul_left,
          inner_planarSupportCurve_planarUnitVec, inner_planarTangentVec_planarUnitVec_self,
          mul_zero, sub_zero])
      (by
        rw [γ.periodic_planarSupportCurve.int_mul (m - k) α'',
          Function.Periodic.int_mul planarTangentVec_add_two_pi (m - k) α'']
        change inner ℝ (A' - planarSupportCurve γ.support α'') (planarTangentVec α'') < 0
        rw [hF_eq, γ.tangentIntersect_eq_sub hsin₂.ne', sub_sub_cancel_left, inner_neg_left,
          real_inner_smul_left, inner_planarTangentVec_self, mul_one]
        exact neg_lt_zero.mpr (γ.tangentLen₂_pos hpos₂ hlt₂))
    have huniq₂ := γ.posTangentAngle_unique hF_out
      (α' := γ.outTangentAngle A + m * (2 * Real.pi))
      (by
        have hspec := (γ.outTangentAngle_spec hA_out).1
        rw [hm]
        exact ⟨by linarith [hspec.1], by linarith [hspec.2]⟩)
      (by
        rw [Function.Periodic.int_mul planarUnitVec_add_two_pi m (γ.outTangentAngle A),
          γ.periodic_support.int_mul m (γ.outTangentAngle A)]
        exact hsupp_out)
      (by
        rw [γ.periodic_planarSupportCurve.int_mul m (γ.outTangentAngle A),
          Function.Periodic.int_mul planarTangentVec_add_two_pi m (γ.outTangentAngle A)]
        exact hperp_out)
    have heq := huniq₁.trans huniq₂.symm
    push_cast at heq
    linarith

/-! ### Arc-Length Parameterization and Partial Derivatives (Lemma `lm:twist`, `eq:twist`) -/

/-- Arc-length coordinate $x(\alpha) = \int_0^\alpha \rho(t)\,dt$ along the oval $\gamma$. -/
noncomputable def arcLen (α : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..α, γ.radiusOfCurvature t

/-- Definitional unfolding of `SupportOval.arcLen`. -/
theorem arcLen_def (α : ℝ) : γ.arcLen α = ∫ t in (0 : ℝ)..α, γ.radiusOfCurvature t := (rfl)

/-- Derivative $\frac{dx}{d\alpha} = \rho(\alpha)$ of the arc-length parameter. -/
theorem hasDerivAt_arcLen (α : ℝ) : HasDerivAt γ.arcLen (γ.radiusOfCurvature α) α :=
  intervalIntegral.integral_hasDerivAt_right
    (γ.continuous_radiusOfCurvature.intervalIntegrable 0 α)
    (γ.continuous_radiusOfCurvature.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 α))
    γ.continuous_radiusOfCurvature.continuousAt

/-- Strict monotonicity of `SupportOval.arcLen`. -/
theorem strictMono_arcLen : StrictMono γ.arcLen :=
  strictMono_of_deriv_pos fun α ↦ by
    rw [(γ.hasDerivAt_arcLen α).deriv]; exact γ.radiusOfCurvature_pos α

private lemma exists_shift_mem_Icc_two_pi' (t : ℝ) :
    ∃ k : ℤ, t - k * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨⌊t / (2 * Real.pi)⌋, ?_, ?_⟩
  · have := (mul_le_mul_iff_of_pos_right h2pi).mpr (Int.floor_le (t / (2 * Real.pi)))
    rw [div_mul_cancel₀ _ h2pi.ne'] at this; linarith
  · have := (mul_lt_mul_iff_of_pos_right h2pi).mpr (Int.lt_floor_add_one (t / (2 * Real.pi)))
    rw [div_mul_cancel₀ _ h2pi.ne'] at this; linarith

/-- Surjectivity of `SupportOval.arcLen : ℝ → ℝ`. -/
theorem surjective_arcLen : Function.Surjective γ.arcLen := by
  obtain ⟨α₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr Real.two_pi_pos.le) γ.continuous_radiusOfCurvature.continuousOn
  set r₀ := γ.radiusOfCurvature α₀
  have hr₀ : 0 < r₀ := γ.radiusOfCurvature_pos α₀
  have hlow : ∀ t : ℝ, r₀ ≤ γ.radiusOfCurvature t := fun t ↦ by
    obtain ⟨k, hk⟩ := exists_shift_mem_Icc_two_pi' t
    have hper : γ.radiusOfCurvature (t - k * (2 * Real.pi)) = γ.radiusOfCurvature t := by
      have := γ.periodic_radiusOfCurvature.int_mul (-k) t
      simpa [sub_eq_add_neg, neg_mul] using this
    rw [← hper]
    exact hmin hk
  have hcont : Continuous γ.arcLen :=
    Differentiable.continuous fun α ↦ (γ.hasDerivAt_arcLen α).differentiableAt
  have h0 : γ.arcLen 0 = 0 := intervalIntegral.integral_same
  have htop : Tendsto γ.arcLen atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun α : ℝ ↦ r₀ * α) ?_
      (tendsto_id.const_mul_atTop hr₀)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope γ.arcLen (fun t ↦ γ.radiusOfCurvature t)
      hα hcont.continuousOn (fun t _ ↦ γ.hasDerivAt_arcLen t)
    rw [h0, sub_zero, sub_zero, eq_div_iff hα.ne'] at hc
    nlinarith [hlow c]
  have hbot : Tendsto γ.arcLen atBot atBot := by
    refine tendsto_atBot_mono' atBot (f₁ := fun α : ℝ ↦ r₀ * α) ?_
      (tendsto_id.const_mul_atBot hr₀)
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with α hα
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope γ.arcLen (fun t ↦ γ.radiusOfCurvature t)
      hα hcont.continuousOn (fun t _ ↦ γ.hasDerivAt_arcLen t)
    rw [h0, zero_sub, zero_sub, eq_div_iff (neg_pos.mpr hα).ne'] at hc
    nlinarith [hlow c]
  exact hcont.surjective htop hbot

/-- Inverse normal-angle parameterization $\alpha(x)$ of the arc-length coordinate $x$. -/
noncomputable def arcLenInv (x : ℝ) : ℝ :=
  (γ.strictMono_arcLen.orderIsoOfSurjective γ.arcLen γ.surjective_arcLen).symm x

@[simp]
theorem arcLen_arcLenInv (x : ℝ) : γ.arcLen (γ.arcLenInv x) = x :=
  (γ.strictMono_arcLen.orderIsoOfSurjective γ.arcLen γ.surjective_arcLen).apply_symm_apply x

@[simp]
theorem arcLenInv_arcLen (α : ℝ) : γ.arcLenInv (γ.arcLen α) = α :=
  (γ.strictMono_arcLen.orderIsoOfSurjective γ.arcLen γ.surjective_arcLen).symm_apply_apply α

theorem strictMono_arcLenInv : StrictMono γ.arcLenInv :=
  (γ.strictMono_arcLen.orderIsoOfSurjective γ.arcLen γ.surjective_arcLen).symm.strictMono

theorem continuous_arcLenInv : Continuous γ.arcLenInv :=
  (γ.strictMono_arcLen.orderIsoOfSurjective γ.arcLen γ.surjective_arcLen).symm.continuous

/-- Derivative identity $\frac{d\alpha}{dx} = \rho(\alpha(x))^{-1} = k(\alpha(x))$. -/
theorem hasDerivAt_arcLenInv (x : ℝ) :
    HasDerivAt γ.arcLenInv (γ.curvature (γ.arcLenInv x)) x := by
  rw [curvature_def]
  exact HasDerivAt.of_local_left_inverse γ.continuous_arcLenInv.continuousAt
    (γ.hasDerivAt_arcLen (γ.arcLenInv x)) (γ.radiusOfCurvature_pos _).ne'
    (Eventually.of_forall γ.arcLen_arcLenInv)

/-- Generating function $H(x, x')$ in arc-length coordinates $(x, x')$. -/
noncomputable def arcGeneratingFun (x x' : ℝ) : ℝ :=
  γ.generatingFun (γ.arcLenInv x) (γ.arcLenInv x')

/-- Definitional unfolding of `SupportOval.arcGeneratingFun`. -/
theorem arcGeneratingFun_def (x x' : ℝ) :
    γ.arcGeneratingFun x x' = γ.generatingFun (γ.arcLenInv x) (γ.arcLenInv x') := (rfl)

/-- Arc-length partial derivative $\partial_x H(x, x') = -k(x)|Ax|\cot(\varphi/2) - 1$
(Lemma `lm:twist`, equation `eq:twist` #1). -/
theorem hasDerivAt_arcGeneratingFun_left {x x' : ℝ}
    (hpos : 0 < γ.arcLenInv x' - γ.arcLenInv x) (hlt : γ.arcLenInv x' - γ.arcLenInv x < Real.pi) :
    HasDerivAt (fun t ↦ γ.arcGeneratingFun t x')
      (-γ.curvature (γ.arcLenInv x) * γ.tangentLen₁ (γ.arcLenInv x) (γ.arcLenInv x') /
        Real.tan ((Real.pi - (γ.arcLenInv x' - γ.arcLenInv x)) / 2) - 1) x := by
  have hc := (γ.hasDerivAt_generatingFun_left hpos hlt).comp x (γ.hasDerivAt_arcLenInv x)
  convert hc using 1
  · funext t
    exact arcGeneratingFun_def γ t x'
  · rw [curvature_def]
    field_simp [(γ.radiusOfCurvature_pos (γ.arcLenInv x)).ne']
    ring

/-- Arc-length partial derivative $\partial_{x'} H(x, x') = k(x')|Ax'|\cot(\varphi/2) + 1$
(Lemma `lm:twist`, equation `eq:twist` #2). -/
theorem hasDerivAt_arcGeneratingFun_right {x x' : ℝ}
    (hpos : 0 < γ.arcLenInv x' - γ.arcLenInv x) (hlt : γ.arcLenInv x' - γ.arcLenInv x < Real.pi) :
    HasDerivAt (fun t ↦ γ.arcGeneratingFun x t)
      (γ.curvature (γ.arcLenInv x') * γ.tangentLen₂ (γ.arcLenInv x) (γ.arcLenInv x') /
        Real.tan ((Real.pi - (γ.arcLenInv x' - γ.arcLenInv x)) / 2) + 1) x' := by
  have hc := (γ.hasDerivAt_generatingFun_right hpos hlt).comp x' (γ.hasDerivAt_arcLenInv x')
  convert hc using 1
  · funext t
    exact arcGeneratingFun_def γ x t
  · rw [curvature_def]
    field_simp [(γ.radiusOfCurvature_pos (γ.arcLenInv x')).ne']
    ring

/-- Mixed second partial derivative in arc-length coordinates
$\partial_x \partial_{x'} H(x, x') = -\frac{k(x) k(x') (|Ax| + |Ax'|)}{2 \sin^2(\varphi/2)}$
(Lemma `lm:twist`, equation `eq:twist` #3). -/
theorem hasDerivAt_deriv_arcGeneratingFun_right_left {x x' : ℝ}
    (hpos : 0 < γ.arcLenInv x' - γ.arcLenInv x) (hlt : γ.arcLenInv x' - γ.arcLenInv x < Real.pi) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ γ.arcGeneratingFun t s) x')
      (-(γ.curvature (γ.arcLenInv x) * γ.curvature (γ.arcLenInv x') *
          (γ.tangentLen₁ (γ.arcLenInv x) (γ.arcLenInv x') +
            γ.tangentLen₂ (γ.arcLenInv x) (γ.arcLenInv x'))) /
        (2 * Real.sin ((Real.pi - (γ.arcLenInv x' - γ.arcLenInv x)) / 2) ^ 2)) x := by
  set α' := γ.arcLenInv x'
  have hc := ((γ.hasDerivAt_deriv_generatingFun_right_left hpos hlt).comp x
    (γ.hasDerivAt_arcLenInv x)).const_mul (γ.curvature α')
  have hev : (fun t ↦ γ.curvature α' * deriv (fun s ↦ γ.generatingFun (γ.arcLenInv t) s) α') =ᶠ[𝓝 x]
      (fun t ↦ deriv (fun s ↦ γ.arcGeneratingFun t s) x') := by
    have hcont : Continuous (fun t : ℝ ↦ α' - γ.arcLenInv t) :=
      continuous_const.sub γ.continuous_arcLenInv
    have hmem : Ioo (0 : ℝ) Real.pi ∈ 𝓝 (α' - γ.arcLenInv x) :=
      isOpen_Ioo.mem_nhds ⟨hpos, hlt⟩
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hmem] with t ht
    rw [(γ.hasDerivAt_arcGeneratingFun_right ht.1 ht.2).deriv,
      (γ.hasDerivAt_generatingFun_right ht.1 ht.2).deriv, curvature_def]
    field_simp [(γ.radiusOfCurvature_pos α').ne']
    ring
  refine (hc.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  ring

/-- Arc-length variational equivalence (equation `eq:gen`): for arc-length parameters $x, x', x''$
with $0 < \alpha(x') - \alpha(x) < \pi$ and $0 < \alpha(x'') - \alpha(x') < \pi$, $x'$ is a
critical point of $s \mapsto H_{\mathrm{arc}}(x, s) + H_{\mathrm{arc}}(s, x'')$ if and only if
$F(\Phi(\alpha(x), \alpha(x'))) = \Phi(\alpha(x'), \alpha(x''))$. -/
theorem deriv_arcGeneratingFun_critical_iff {x x' x'' : ℝ}
    (hpos₁ : 0 < γ.arcLenInv x' - γ.arcLenInv x) (hlt₁ : γ.arcLenInv x' - γ.arcLenInv x < Real.pi)
    (hpos₂ : 0 < γ.arcLenInv x'' - γ.arcLenInv x')
    (hlt₂ : γ.arcLenInv x'' - γ.arcLenInv x' < Real.pi) :
    deriv (fun s ↦ γ.arcGeneratingFun x s + γ.arcGeneratingFun s x'') x' = 0 ↔
      γ.outerLengthBilliard (γ.tangentIntersect (γ.arcLenInv x) (γ.arcLenInv x')) =
        γ.tangentIntersect (γ.arcLenInv x') (γ.arcLenInv x'') := by
  set α := γ.arcLenInv x
  set α' := γ.arcLenInv x'
  set α'' := γ.arcLenInv x''
  have hd_arc :=
    (γ.hasDerivAt_arcGeneratingFun_right hpos₁ hlt₁).add
      (γ.hasDerivAt_arcGeneratingFun_left hpos₂ hlt₂)
  have hd_ang :=
    (γ.hasDerivAt_generatingFun_right hpos₁ hlt₁).add
      (γ.hasDerivAt_generatingFun_left hpos₂ hlt₂)
  have hcurv_pos : 0 < γ.curvature α' := by
    rw [curvature_def]; exact inv_pos.mpr (γ.radiusOfCurvature_pos α')
  have hderiv_arc := hd_arc.deriv
  change deriv (fun s ↦ γ.arcGeneratingFun x s + γ.arcGeneratingFun s x'') x' = _ at hderiv_arc
  have hderiv_ang := hd_ang.deriv
  change deriv (fun θ ↦ γ.generatingFun α θ + γ.generatingFun θ α'') α' = _ at hderiv_ang
  have hrel :
      deriv (fun s ↦ γ.arcGeneratingFun x s + γ.arcGeneratingFun s x'') x' =
        γ.curvature α' *
          deriv (fun θ ↦ γ.generatingFun α θ + γ.generatingFun θ α'') α' := by
    rw [hderiv_arc, hderiv_ang, curvature_def]
    field_simp [(γ.radiusOfCurvature_pos α').ne']
    ring
  rw [hrel, mul_eq_zero, or_iff_right hcurv_pos.ne']
  exact γ.deriv_generatingFun_critical_iff hpos₁ hlt₁ hpos₂ hlt₂

end SupportOval

end Papers.arxiv_2510_08370
