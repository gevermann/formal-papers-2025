module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Geometry-preserving
   Numerical Scheme for Riemannian Stochastic Differential Equations", arXiv:2504.12631v1,
   https://arxiv.org/abs/2504.12631v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12631.EmbeddedManifold

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Calculus.Gradient

/-!
# Geodesics and the Exponential Map on Embedded Manifolds

This module formalizes geodesics on the regular zero locus `zeroLocus h` of a `C³` constraint
map `h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ`, their characterization via vanishing
tangential acceleration, constant-speed preservation, manifold invariance along the first-order
geodesic ODE, global existence and uniqueness of geodesics, and the canonical exponential map
`geoExp`.

## Main declarations

* `IsGeodesicCurve`, `isGeodesicCurve_def`, `isGeodesicCurve_iff`: geodesic curve predicate on
  `zeroLocus h`.
* `IsGeodesicCurve.deriv_mem_tangentSpace`, `IsGeodesicCurve.norm_deriv_eq_const`,
  `isGeodesicCurve_iff_tangentProj_deriv_deriv_eq_zero`: tangency of velocity, constant speed,
  and equivalence with vanishing tangential acceleration.
* `geodesicRHS`: first-order ODE vector field `(x, v) ↦ (v, Π_x(v, v))` on the phase space.
* `geodesicRHS_mem_tangentSpace_of_convex`, `geodesicRHS_mem_zeroLocus_of_convex`,
  `geodesicRHS_mem_zeroLocus_of_Ioo`, `geodesicRHS_mem_zeroLocus_of_Icc`,
  `geodesicRHS_eqOn_of_isOpen`, `IsGeodesicCurve.eq_of_eq_zero`: manifold invariance and
  local/global uniqueness of geodesic trajectories.
* `IsRegularZeroLocus.exists_isGeodesicCurve`: global existence of geodesics for arbitrary initial
  data `(x₀, v₀)` with `x₀ ∈ zeroLocus h` and `v₀ ∈ tangentSpace h x₀` (without compactness of
  `zeroLocus h`).
* `geoCurve`, `geoExp`: canonical geodesic curve and exponential map together with rescaling,
  zero-vector, and distance-bound identities.

## Source correspondence

* Section 2.2 (Riemannian Geometry of Embedded Manifold) of Wang and Solo (arXiv:2504.12631v1).

## Formalization Notes

* None in this module.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2504_12631

/-! ### 1. Geodesic predicate and intrinsic characterization -/

section GeodesicPredicate

variable {n m : ℕ}

/-- A curve `γ : ℝ → EuclideanSpace ℝ (Fin (n + m))` is a **geodesic** on `zeroLocus h` if it
lies in `zeroLocus h` at all times, is twice differentiable, and satisfies the extrinsic geodesic
equation `γ''(t) = Π_{γ(t)}(γ'(t), γ'(t))`. -/
def IsGeodesicCurve (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin (n + m))) : Prop :=
  (∀ t, γ t ∈ zeroLocus h) ∧ Differentiable ℝ γ ∧ Differentiable ℝ (deriv γ) ∧
    ∀ t, deriv (deriv γ) t = secondFundamentalForm h (γ t) (deriv γ t) (deriv γ t)

/-- Definitional equality for `IsGeodesicCurve`. -/
theorem isGeodesicCurve_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin (n + m))) :
    IsGeodesicCurve h γ =
      ((∀ t, γ t ∈ zeroLocus h) ∧ Differentiable ℝ γ ∧ Differentiable ℝ (deriv γ) ∧
        ∀ t, deriv (deriv γ) t = secondFundamentalForm h (γ t) (deriv γ t) (deriv γ t)) := by
  rfl

/-- Logical equivalence unfolding `IsGeodesicCurve`. -/
theorem isGeodesicCurve_iff (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin (n + m))) :
    IsGeodesicCurve h γ ↔
      (∀ t, γ t ∈ zeroLocus h) ∧ Differentiable ℝ γ ∧ Differentiable ℝ (deriv γ) ∧
        ∀ t, deriv (deriv γ) t = secondFundamentalForm h (γ t) (deriv γ t) (deriv γ t) := by
  rfl

namespace IsGeodesicCurve

theorem mem_zeroLocus {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))} (hγ : IsGeodesicCurve h γ) (t : ℝ) :
    γ t ∈ zeroLocus h :=
  hγ.1 t

theorem differentiable {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))} (hγ : IsGeodesicCurve h γ) :
    Differentiable ℝ γ :=
  hγ.2.1

theorem differentiable_deriv {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))} (hγ : IsGeodesicCurve h γ) :
    Differentiable ℝ (deriv γ) :=
  hγ.2.2.1

theorem continuous {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))} (hγ : IsGeodesicCurve h γ) :
    Continuous γ :=
  hγ.differentiable.continuous

theorem continuous_deriv {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))} (hγ : IsGeodesicCurve h γ) :
    Continuous (deriv γ) :=
  hγ.differentiable_deriv.continuous

theorem deriv_deriv_eq {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))} (hγ : IsGeodesicCurve h γ) (t : ℝ) :
    deriv (deriv γ) t = secondFundamentalForm h (γ t) (deriv γ t) (deriv γ t) :=
  hγ.2.2.2 t

theorem hasDerivAt {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))} (hγ : IsGeodesicCurve h γ) (t : ℝ) :
    HasDerivAt γ (deriv γ t) t :=
  (hγ.differentiable t).hasDerivAt

theorem hasDerivAt_deriv {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))} (hγ : IsGeodesicCurve h γ) (t : ℝ) :
    HasDerivAt (deriv γ) (secondFundamentalForm h (γ t) (deriv γ t) (deriv γ t)) t := by
  rw [← hγ.deriv_deriv_eq t]
  exact (hγ.differentiable_deriv t).hasDerivAt

end IsGeodesicCurve

private lemma deriv_mem_tangentSpace_of_mem_zeroLocus
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))}
    (hloc : ∀ t, γ t ∈ zeroLocus h) (hd : Differentiable ℝ γ) (t : ℝ) :
    deriv γ t ∈ tangentSpace h (γ t) := by
  rw [mem_tangentSpace_iff]
  intro l
  rw [inner_gradient_left]
  by_cases hdiff : DifferentiableAt ℝ (fun y ↦ h y l) (γ t)
  · have hcomp : HasDerivAt (fun s ↦ h (γ s) l)
        (fderiv ℝ (fun y ↦ h y l) (γ t) (deriv γ t)) t :=
      hdiff.hasFDerivAt.comp_hasDerivAt t (hd t).hasDerivAt
    have hconst : (fun s ↦ h (γ s) l) = fun _ ↦ (0 : ℝ) := by
      ext s
      exact mem_zeroLocus_iff_forall.1 (hloc s) l
    have hzero : HasDerivAt (fun s ↦ h (γ s) l) 0 t := by
      rw [hconst]
      exact hasDerivAt_const t (0 : ℝ)
    exact hcomp.unique hzero
  · rw [fderiv_zero_of_not_differentiableAt hdiff, zero_apply]

/-- Along any geodesic `γ` on `zeroLocus h`, the velocity `γ'(t)` lies in `tangentSpace h (γ t)`.
-/
theorem IsGeodesicCurve.deriv_mem_tangentSpace
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))} (hγ : IsGeodesicCurve h γ) (t : ℝ) :
    deriv γ t ∈ tangentSpace h (γ t) :=
  deriv_mem_tangentSpace_of_mem_zeroLocus hγ.mem_zeroLocus hγ.differentiable t

/-- Along any geodesic `γ`, the squared speed `‖γ'(t)‖²` is constant. -/
theorem IsGeodesicCurve.norm_sq_deriv_const
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))} (hγ : IsGeodesicCurve h γ) (t : ℝ) :
    ‖deriv γ t‖ ^ 2 = ‖deriv γ 0‖ ^ 2 := by
  have hderiv : ∀ s, HasDerivAt (fun τ ↦ ‖deriv γ τ‖ ^ 2) 0 s := by
    intro s
    have h1 := (hγ.hasDerivAt_deriv s).norm_sq
    have h0 : inner ℝ (deriv γ s)
        (secondFundamentalForm h (γ s) (deriv γ s) (deriv γ s)) = 0 := by
      rw [real_inner_comm]
      exact inner_secondFundamentalForm_tangent (hγ.deriv_mem_tangentSpace s)
    rw [h0, mul_zero] at h1
    exact h1
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Along any geodesic `γ`, the speed `‖γ'(t)‖` is constant and equals `‖γ'(0)‖`. -/
theorem IsGeodesicCurve.norm_deriv_eq_const
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))} (hγ : IsGeodesicCurve h γ) (t : ℝ) :
    ‖deriv γ t‖ = ‖deriv γ 0‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hγ.norm_sq_deriv_const t)

/-- A twice-differentiable curve `γ` lying in `zeroLocus h` is a geodesic if and only if the
tangential projection of its acceleration vanishes identically: `(γ''(t))^⊤ = 0`. -/
theorem isGeodesicCurve_iff_tangentProj_deriv_deriv_eq_zero
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hr : IsRegularZeroLocus h)
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))}
    (hloc : ∀ t, γ t ∈ zeroLocus h) (hd1 : Differentiable ℝ γ)
    (hd2 : Differentiable ℝ (deriv γ)) :
    IsGeodesicCurve h γ ↔ ∀ t, tangentProj h (γ t) (deriv (deriv γ) t) = 0 := by
  constructor
  · intro hγ t
    rw [hγ.deriv_deriv_eq t]
    exact tangentProj_eq_zero_of_mem_normalSpace (secondFundamentalForm_mem_normalSpace _ _ _ _)
  · intro htan
    refine ⟨hloc, hd1, hd2, fun t ↦ ?_⟩
    have hnorm : normalProj h (γ t) (deriv (deriv γ) t) =
        secondFundamentalForm h (γ t) (deriv γ t) (deriv γ t) :=
      secondFundamentalForm_eq_normalProj_alongCurveAt
        (hr.contDiff.contDiffAt.of_le (by norm_num))
        (hr.zeroLocus_subset_fullRankLocus (hloc t))
        rfl (hd1 t).hasDerivAt (hd2 t).hasDerivAt
        (Filter.Eventually.of_forall fun s ↦ deriv_mem_tangentSpace_of_mem_zeroLocus hloc hd1 s)
    calc
      deriv (deriv γ) t
        = tangentProj h (γ t) (deriv (deriv γ) t) + normalProj h (γ t) (deriv (deriv γ) t) :=
          (tangentProj_add_normalProj h (γ t) (deriv (deriv γ) t)).symm
      _ = secondFundamentalForm h (γ t) (deriv γ t) (deriv γ t) := by
          rw [htan t, zero_add, hnorm]

end GeodesicPredicate

/-! ### 2. Geodesic ODE invariance and uniqueness -/

section GeodesicODE

variable {n m : ℕ}

/-- First-order geodesic ODE vector field `(x, v) ↦ (v, Π_x(v, v))` on phase space. -/
def geodesicRHS (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m))) :
    EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) :=
  (p.2, secondFundamentalForm h p.1 p.2 p.2)

theorem geodesicRHS_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m))) :
    geodesicRHS h p = (p.2, secondFundamentalForm h p.1 p.2 p.2) := by
  rfl

@[simp, grind =]
theorem geodesicRHS_apply (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m))) :
    geodesicRHS h p = (p.2, secondFundamentalForm h p.1 p.2 p.2) := by
  rfl

private lemma const_of_hasDerivWithinAt_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, HasDerivWithinAt f 0 s t) {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    f t = f t₀ := by
  have hbound : ‖f t - f t₀‖ ≤ 0 * ‖t - t₀‖ :=
    hs.norm_image_sub_le_of_norm_hasDerivWithin_le hf (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
  exact hbound

private lemma hasDerivWithinAt_geodesicRHS_fst
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m))}
    {s : Set ℝ} {t : ℝ} (hp : HasDerivWithinAt p (geodesicRHS h (p t)) s t) :
    HasDerivWithinAt (fun τ ↦ (p τ).1) (p t).2 s t :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n + m)))
    (EuclideanSpace ℝ (Fin (n + m)))).hasFDerivAt.comp_hasDerivWithinAt t hp

private lemma hasDerivWithinAt_geodesicRHS_snd
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m))}
    {s : Set ℝ} {t : ℝ} (hp : HasDerivWithinAt p (geodesicRHS h (p t)) s t) :
    HasDerivWithinAt (fun τ ↦ (p τ).2)
      (secondFundamentalForm h (p t).1 (p t).2 (p t).2) s t :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + m)))
    (EuclideanSpace ℝ (Fin (n + m)))).hasFDerivAt.comp_hasDerivWithinAt t hp

/-- Along any solution `p` of `p' = geodesicRHS h p` staying in `fullRankLocus h` on a convex set
`s` containing `t₀`, tangency `(p t₀).2 ∈ tangentSpace h (p t₀).1` propagates to all `t ∈ s`. -/
theorem geodesicRHS_mem_tangentSpace_of_convex
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hh : ContDiff ℝ 2 h)
    {p : ℝ → EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m))}
    {s : Set ℝ} (hs : Convex ℝ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hp : ∀ t ∈ s, HasDerivWithinAt p (geodesicRHS h (p t)) s t)
    (hfull : ∀ t ∈ s, (p t).1 ∈ fullRankLocus h)
    (htan0 : (p t₀).2 ∈ tangentSpace h (p t₀).1) :
    ∀ t ∈ s, (p t).2 ∈ tangentSpace h (p t).1 := by
  intro t ht
  rw [mem_tangentSpace_iff]
  intro l
  let ψ : ℝ → ℝ := fun τ ↦ inner ℝ (gradient (fun y ↦ h y l) (p τ).1) (p τ).2
  have hψ : ∀ τ ∈ s, HasDerivWithinAt ψ 0 s τ := by
    intro τ hτ
    have hx' := hasDerivWithinAt_geodesicRHS_fst (hp τ hτ)
    have hv' := hasDerivWithinAt_geodesicRHS_snd (hp τ hτ)
    have hg : HasFDerivAt (fun y ↦ gradient (fun y ↦ h y l) y)
        (fderiv ℝ (fun y ↦ gradient (fun y ↦ h y l) y) (p τ).1) (p τ).1 :=
      (((contDiffAt_pi.1 hh.contDiffAt l).gradient_right (m := 1) le_rfl).differentiableAt
        one_ne_zero).hasFDerivAt
    have hg' := hg.comp_hasDerivWithinAt τ hx'
    have hinner := hg'.inner ℝ hv'
    have hterm1 :
        inner ℝ (gradient (fun y ↦ h y l) (p τ).1)
            (secondFundamentalForm h (p τ).1 (p τ).2 (p τ).2) =
          - fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z l) y) (p τ).1 (p τ).2 (p τ).2 := by
      rw [real_inner_comm]
      exact inner_secondFundamentalForm_gradient (hfull τ hτ) l (p τ).2 (p τ).2
    have hterm2 :
        inner ℝ (fderiv ℝ (fun y ↦ gradient (fun y ↦ h y l) y) (p τ).1 (p τ).2) (p τ).2 =
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z l) y) (p τ).1 (p τ).2 (p τ).2 :=
      inner_fderiv_gradient_eq_fderiv_fderiv (fun y ↦ h y l) (p τ).1 (p τ).2 (p τ).2
    dsimp only [Function.comp_apply] at hinner
    rw [hterm1, hterm2, neg_add_cancel] at hinner
    exact hinner
  have heq : ψ t = ψ t₀ := const_of_hasDerivWithinAt_zero hs hψ ht ht₀
  have h0 : ψ t₀ = 0 := mem_tangentSpace_iff.1 htan0 l
  exact heq.trans h0

/-- Along any solution `p` of `p' = geodesicRHS h p` staying in `fullRankLocus h` on a convex set
`s` containing `t₀` with `(p t₀).1 ∈ zeroLocus h` and `(p t₀).2 ∈ tangentSpace h (p t₀).1`,
the curve `(p t).1` remains in `zeroLocus h` on all of `s`. -/
theorem geodesicRHS_mem_zeroLocus_of_convex
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hh : ContDiff ℝ 2 h)
    {p : ℝ → EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m))}
    {s : Set ℝ} (hs : Convex ℝ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hp : ∀ t ∈ s, HasDerivWithinAt p (geodesicRHS h (p t)) s t)
    (hfull : ∀ t ∈ s, (p t).1 ∈ fullRankLocus h)
    (hloc0 : (p t₀).1 ∈ zeroLocus h)
    (htan0 : (p t₀).2 ∈ tangentSpace h (p t₀).1) :
    ∀ t ∈ s, (p t).1 ∈ zeroLocus h := by
  have htan := geodesicRHS_mem_tangentSpace_of_convex hh hs ht₀ hp hfull htan0
  intro t ht
  rw [mem_zeroLocus_iff_forall]
  intro l
  let φ : ℝ → ℝ := fun τ ↦ h (p τ).1 l
  have hφ : ∀ τ ∈ s, HasDerivWithinAt φ 0 s τ := by
    intro τ hτ
    have hx' := hasDerivWithinAt_geodesicRHS_fst (hp τ hτ)
    have hf : HasFDerivAt (fun y ↦ h y l) (fderiv ℝ (fun y ↦ h y l) (p τ).1) (p τ).1 :=
      (contDiff_component hh l).differentiable (by norm_num) (p τ).1 |>.hasFDerivAt
    have hcomp := hf.comp_hasDerivWithinAt τ hx'
    have hzero : fderiv ℝ (fun y ↦ h y l) (p τ).1 (p τ).2 = 0 := by
      rw [← inner_gradient_left]
      exact mem_tangentSpace_iff.1 (htan τ hτ) l
    rw [hzero] at hcomp
    exact hcomp
  have heq : φ t = φ t₀ := const_of_hasDerivWithinAt_zero hs hφ ht ht₀
  exact heq.trans (mem_zeroLocus_iff_forall.1 hloc0 l)

/-- Along any solution `p` of `p' = geodesicRHS h p` on a convex set `s` staying in `zeroLocus h`
(or `fullRankLocus h` with tangent initial velocity), the speed `‖(p t).2‖` is constant. -/
theorem geodesicRHS_norm_deriv_eq_of_convex
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hh : ContDiff ℝ 2 h)
    {p : ℝ → EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m))}
    {s : Set ℝ} (hs : Convex ℝ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hp : ∀ t ∈ s, HasDerivWithinAt p (geodesicRHS h (p t)) s t)
    (hfull : ∀ t ∈ s, (p t).1 ∈ fullRankLocus h)
    (htan0 : (p t₀).2 ∈ tangentSpace h (p t₀).1) :
    ∀ t ∈ s, ‖(p t).2‖ = ‖(p t₀).2‖ := by
  have htan := geodesicRHS_mem_tangentSpace_of_convex hh hs ht₀ hp hfull htan0
  have hsq : ∀ t ∈ s, ‖(p t).2‖ ^ 2 = ‖(p t₀).2‖ ^ 2 := by
    intro t ht
    refine const_of_hasDerivWithinAt_zero (f := fun τ ↦ ‖(p τ).2‖ ^ 2) hs (fun τ hτ ↦ ?_) ht ht₀
    have hv' := (hasDerivWithinAt_geodesicRHS_snd (hp τ hτ)).norm_sq
    have h0 : inner ℝ (p τ).2 (secondFundamentalForm h (p τ).1 (p τ).2 (p τ).2) = 0 := by
      rw [real_inner_comm]
      exact inner_secondFundamentalForm_tangent (htan τ hτ)
    rw [h0, mul_zero] at hv'
    exact hv'
  intro t ht
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hsq t ht)

/-- Position displacement bound `dist (p t).1 (p t₀).1 ≤ |t - t₀| * ‖(p t₀).2‖` along a
geodesic ODE solution on a convex set `s`. -/
theorem geodesicRHS_dist_le_of_convex
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hh : ContDiff ℝ 2 h)
    {p : ℝ → EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m))}
    {s : Set ℝ} (hs : Convex ℝ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hp : ∀ t ∈ s, HasDerivWithinAt p (geodesicRHS h (p t)) s t)
    (hfull : ∀ t ∈ s, (p t).1 ∈ fullRankLocus h)
    (htan0 : (p t₀).2 ∈ tangentSpace h (p t₀).1) :
    ∀ t ∈ s, dist (p t).1 (p t₀).1 ≤ |t - t₀| * ‖(p t₀).2‖ := by
  have hnorm := geodesicRHS_norm_deriv_eq_of_convex hh hs ht₀ hp hfull htan0
  intro t ht
  have hbound : ‖(p t).1 - (p t₀).1‖ ≤ ‖(p t₀).2‖ * ‖t - t₀‖ :=
    hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ hasDerivWithinAt_geodesicRHS_fst (hp τ hτ))
      (fun τ hτ ↦ (hnorm τ hτ).le) ht₀ ht
  simpa [dist_eq_norm, Real.norm_eq_abs, mul_comm] using hbound

/-- Specialization of manifold invariance to an open interval `Ioo a b`. -/
theorem geodesicRHS_mem_zeroLocus_of_Ioo
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hh : ContDiff ℝ 2 h)
    {p : ℝ → EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m))}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hp : ∀ t ∈ Ioo a b, HasDerivAt p (geodesicRHS h (p t)) t)
    (hfull : ∀ t ∈ Ioo a b, (p t).1 ∈ fullRankLocus h)
    (hloc0 : (p t₀).1 ∈ zeroLocus h)
    (htan0 : (p t₀).2 ∈ tangentSpace h (p t₀).1) :
    ∀ t ∈ Ioo a b, (p t).1 ∈ zeroLocus h ∧ (p t).2 ∈ tangentSpace h (p t).1 := by
  have hp' : ∀ t ∈ Ioo a b, HasDerivWithinAt p (geodesicRHS h (p t)) (Ioo a b) t :=
    fun t ht ↦ (hp t ht).hasDerivWithinAt
  exact fun t ht ↦
    ⟨geodesicRHS_mem_zeroLocus_of_convex hh (convex_Ioo a b) ht₀ hp' hfull hloc0 htan0 t ht,
     geodesicRHS_mem_tangentSpace_of_convex hh (convex_Ioo a b) ht₀ hp' hfull htan0 t ht⟩

/-- Specialization of manifold invariance to a closed interval `Icc a b`. -/
theorem geodesicRHS_mem_zeroLocus_of_Icc
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hh : ContDiff ℝ 2 h)
    {p : ℝ → EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m))}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hp : ∀ t ∈ Icc a b, HasDerivAt p (geodesicRHS h (p t)) t)
    (hfull : ∀ t ∈ Icc a b, (p t).1 ∈ fullRankLocus h)
    (hloc0 : (p t₀).1 ∈ zeroLocus h)
    (htan0 : (p t₀).2 ∈ tangentSpace h (p t₀).1) :
    ∀ t ∈ Icc a b, (p t).1 ∈ zeroLocus h ∧ (p t).2 ∈ tangentSpace h (p t).1 := by
  have hp' : ∀ t ∈ Icc a b, HasDerivWithinAt p (geodesicRHS h (p t)) (Icc a b) t :=
    fun t ht ↦ (hp t ht).hasDerivWithinAt
  exact fun t ht ↦
    ⟨geodesicRHS_mem_zeroLocus_of_convex hh (convex_Icc a b) ht₀ hp' hfull hloc0 htan0 t ht,
     geodesicRHS_mem_tangentSpace_of_convex hh (convex_Icc a b) ht₀ hp' hfull htan0 t ht⟩

/-- Uniqueness of solutions to `p' = geodesicRHS h p` staying in `fullRankLocus h` on any open
connected set `s ⊆ ℝ`. -/
theorem geodesicRHS_eqOn_of_isOpen
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hh : ContDiff ℝ 3 h)
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m))}
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hp₁ : ∀ t ∈ s, HasDerivAt p₁ (geodesicRHS h (p₁ t)) t ∧ (p₁ t).1 ∈ fullRankLocus h)
    (hp₂ : ∀ t ∈ s, HasDerivAt p₂ (geodesicRHS h (p₂ t)) t ∧ (p₂ t).1 ∈ fullRankLocus h)
    (heq : p₁ t₀ = p₂ t₀) :
    EqOn p₁ p₂ s := by
  let Ueq : Set ℝ := {t ∈ s | p₁ t = p₂ t}
  let Une : Set ℝ := {t ∈ s | p₁ t ≠ p₂ t}
  have hUeq_open : IsOpen Ueq := by
    rw [Metric.isOpen_iff]
    intro τ ⟨hτs, hτeq⟩
    obtain ⟨K, U, hU, hLip⟩ :=
      (contDiffAt_geodesicRHS hh (hp₁ τ hτs).2).exists_lipschitzOnWith
    have hcont₁ : ContinuousAt p₁ τ := (hp₁ τ hτs).1.continuousAt
    have hcont₂ : ContinuousAt p₂ τ := (hp₂ τ hτs).1.continuousAt
    have hev₁ : ∀ᶠ t in 𝓝 τ, HasDerivAt p₁ (geodesicRHS h (p₁ t)) t ∧ p₁ t ∈ U := by
      filter_upwards [hs_open.mem_nhds hτs, hcont₁ hU] with t hts htU
      exact ⟨(hp₁ t hts).1, htU⟩
    have hev₂ : ∀ᶠ t in 𝓝 τ, HasDerivAt p₂ (geodesicRHS h (p₂ t)) t ∧ p₂ t ∈ U := by
      filter_upwards [hs_open.mem_nhds hτs, hcont₂ (hτeq ▸ hU)] with t hts htU
      exact ⟨(hp₂ t hts).1, htU⟩
    have hev_eq : p₁ =ᶠ[𝓝 τ] p₂ :=
      ODE_solution_unique_of_eventually (Filter.Eventually.of_forall fun _ ↦ hLip) hev₁ hev₂ hτeq
    have hev_s : ∀ᶠ t in 𝓝 τ, t ∈ s := hs_open.mem_nhds hτs
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev_s.and hev_eq)
    exact ⟨δ, hδ, fun t ht ↦ hball t (mem_ball.1 ht)⟩
  have hUne_open : IsOpen Une := by
    rw [isOpen_iff_mem_nhds]
    intro τ ⟨hτs, hτne⟩
    have hcont₁ : ContinuousAt p₁ τ := (hp₁ τ hτs).1.continuousAt
    have hcont₂ : ContinuousAt p₂ τ := (hp₂ τ hτs).1.continuousAt
    have hne_ev : ∀ᶠ t in 𝓝 τ, p₁ t ≠ p₂ t := by
      have hsub := (hcont₁.sub hcont₂).eventually (isOpen_ne.mem_nhds (sub_ne_zero.2 hτne))
      exact hsub.mono fun t ht ↦ sub_ne_zero.1 ht
    filter_upwards [hs_open.mem_nhds hτs, hne_ev] with t hts htne
    exact ⟨hts, htne⟩
  have hsub : s ⊆ Ueq ∪ Une := fun t ht ↦ by
    by_cases hpt : p₁ t = p₂ t
    · exact Or.inl ⟨ht, hpt⟩
    · exact Or.inr ⟨ht, hpt⟩
  intro t ht
  by_contra ht_ne
  have hne1 : (s ∩ Ueq).Nonempty := ⟨t₀, ht₀, ht₀, heq⟩
  have hne2 : (s ∩ Une).Nonempty := ⟨t, ht, ht, ht_ne⟩
  obtain ⟨τ, _, hτ1, hτ2⟩ := hs_conn Ueq Une hUeq_open hUne_open hsub hne1 hne2
  exact hτ2.2 hτ1.2

private lemma isGeodesicCurve_ode_pair
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))} (hr : IsRegularZeroLocus h)
    (hγ : IsGeodesicCurve h γ) (t : ℝ) :
    HasDerivAt (fun τ ↦ (γ τ, deriv γ τ))
      (geodesicRHS h (γ t, deriv γ t)) t ∧
      (γ t, deriv γ t).1 ∈ fullRankLocus h := by
  refine ⟨?_, hr.zeroLocus_subset_fullRankLocus (hγ.mem_zeroLocus t)⟩
  exact HasDerivAt.prodMk (hγ.hasDerivAt t) (hγ.hasDerivAt_deriv t)

/-- Global uniqueness of geodesics on `zeroLocus h`: two geodesics with identical initial position
and velocity at `0` agree everywhere on `ℝ`. -/
theorem IsGeodesicCurve.eq_of_eq_zero
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hr : IsRegularZeroLocus h)
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin (n + m))}
    (hγ₁ : IsGeodesicCurve h γ₁) (hγ₂ : IsGeodesicCurve h γ₂)
    (h0 : γ₁ 0 = γ₂ 0) (hv0 : deriv γ₁ 0 = deriv γ₂ 0) :
    γ₁ = γ₂ := by
  have heq := geodesicRHS_eqOn_of_isOpen hr.contDiff isOpen_univ isPreconnected_univ (mem_univ 0)
    (fun t _ ↦ isGeodesicCurve_ode_pair hr hγ₁ t)
    (fun t _ ↦ isGeodesicCurve_ode_pair hr hγ₂ t)
    (Prod.ext h0 hv0)
  ext t i
  exact congrArg (fun p ↦ p.1 i) (heq (mem_univ t))

end GeodesicODE

/-! ### 3. Global geodesic existence -/

section GeodesicExistence

variable {n m : ℕ}

private lemma exit_time_closedBall_forward {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : F → F} {z : F} {a L ε : ℝ} (ha : 0 < a) (hL : 0 < L) (hε : 0 < ε) (hLε : L * ε ≤ a / 2)
    (hV : ∀ y ∈ closedBall z a, ‖V y‖ ≤ L)
    {p : ℝ → F} (hp0 : p 0 ∈ closedBall z (a / 2))
    (hp : ∀ t ∈ Ioo (-ε) ε, HasDerivAt p (V (p t)) t) :
    ∀ t ∈ Ico 0 ε, p t ∈ closedBall z a := by
  by_contra hnot
  push Not at hnot
  obtain ⟨T₀, ⟨hT₀_nonneg, hT₀_lt⟩, hT₀_out⟩ := hnot
  rw [mem_closedBall, not_le] at hT₀_out
  let S : Set ℝ := {t ∈ Icc 0 T₀ | a ≤ dist (p t) z}
  have hT₀_mem : T₀ ∈ S := ⟨⟨hT₀_nonneg, le_rfl⟩, hT₀_out.le⟩
  have hsub : Icc 0 T₀ ⊆ Ioo (-ε) ε :=
    fun t ht ↦ ⟨lt_of_lt_of_le (neg_lt_zero.mpr hε) ht.1, lt_of_le_of_lt ht.2 hT₀_lt⟩
  have hp_cont : ContinuousOn p (Icc 0 T₀) :=
    fun t ht ↦ (hp t (hsub ht)).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S := by
    have hdist_cont : ContinuousOn (fun t ↦ dist (p t) z) (Icc 0 T₀) :=
      fun t ht ↦ (hp_cont t ht).dist continuousWithinAt_const
    exact hdist_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let τ : ℝ := sInf S
  have hτ_mem : τ ∈ S := hS_closed.csInf_mem ⟨T₀, hT₀_mem⟩ ⟨0, fun t ht ↦ ht.1.1⟩
  have hτ_nonneg : 0 ≤ τ := hτ_mem.1.1
  have hτ_le_T₀ : τ ≤ T₀ := hτ_mem.1.2
  have hτ_ge_a : a ≤ dist (p τ) z := hτ_mem.2
  have hτ_ne_zero : τ ≠ 0 := by
    intro h0
    rw [h0] at hτ_ge_a
    have : dist (p 0) z ≤ a / 2 := hp0
    linarith
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_nonneg (Ne.symm hτ_ne_zero)
  have hlt_a : ∀ s ∈ Ico 0 τ, dist (p s) z < a := by
    intro s ⟨hs0, hsτ⟩
    by_contra hs_ge
    push Not at hs_ge
    have hsS : s ∈ S := ⟨⟨hs0, hsτ.le.trans hτ_le_T₀⟩, hs_ge⟩
    have hbdd : BddBelow S := ⟨0, fun t (ht : t ∈ S) ↦ ht.1.1⟩
    exact (csInf_le hbdd hsS).not_gt hsτ
  have hτ_le_a : dist (p τ) z ≤ a := by
    by_contra hgt
    push Not at hgt
    have hτ_in : τ ∈ Ioo (-ε) ε := hsub hτ_mem.1
    have hdist_cont : ContinuousAt (fun t ↦ dist (p t) z) τ :=
      (hp τ hτ_in).continuousAt.dist continuousAt_const
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.eventually_nhds_iff_ball.1 (hdist_cont.eventually (Ioi_mem_nhds hgt))
    let s : ℝ := τ - min (τ / 2) (δ / 2)
    have hs_pos : 0 < s := by
      have : min (τ / 2) (δ / 2) ≤ τ / 2 := min_le_left _ _
      linarith
    have hs_lt : s < τ := by
      have : 0 < min (τ / 2) (δ / 2) := lt_min (half_pos hτ_pos) (half_pos hδ_pos)
      linarith
    have hs_ball : s ∈ ball τ δ := by
      rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt), neg_sub]
      have : min (τ / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      linarith
    exact (hlt_a s ⟨hs_pos.le, hs_lt⟩).not_ge (hδ (y := s) hs_ball).le
  have hclosed : ∀ s ∈ Icc 0 τ, p s ∈ closedBall z a := by
    intro s ⟨hs0, hsτ⟩
    rcases eq_or_lt_of_le hsτ with rfl | hlt
    · exact hτ_le_a
    · exact (hlt_a s ⟨hs0, hlt⟩).le
  have hp_within : ∀ s ∈ Icc 0 τ, HasDerivWithinAt p (V (p s)) (Icc 0 τ) s :=
    fun s hs ↦ (hp s (hsub ⟨hs.1, hs.2.trans hτ_le_T₀⟩)).hasDerivWithinAt
  have hdist_τ : dist (p τ) (p 0) ≤ L * τ := by
    have hnorm := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le hp_within
      (fun s hs ↦ hV (p s) (hclosed s hs)) (left_mem_Icc.mpr hτ_nonneg)
      (right_mem_Icc.mpr hτ_nonneg)
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg hτ_nonneg] using hnorm
  have hLτ_lt : L * τ < a / 2 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left (lt_of_le_of_lt hτ_le_T₀ hT₀_lt) hL) hLε
  have h0_le : dist (p 0) z ≤ a / 2 := hp0
  have htri : dist (p τ) z ≤ dist (p τ) (p 0) + dist (p 0) z := dist_triangle _ _ _
  linarith

private lemma exit_time_closedBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : F → F} {z : F} {a L ε : ℝ} (ha : 0 < a) (hL : 0 < L) (hε : 0 < ε) (hLε : L * ε ≤ a / 2)
    (hV : ∀ y ∈ closedBall z a, ‖V y‖ ≤ L)
    {p : ℝ → F} (hp0 : p 0 ∈ closedBall z (a / 2))
    (hp : ∀ t ∈ Ioo (-ε) ε, HasDerivAt p (V (p t)) t) :
    ∀ t ∈ Ioo (-ε) ε, p t ∈ closedBall z a := by
  intro t ht
  by_cases ht0 : 0 ≤ t
  · exact exit_time_closedBall_forward ha hL hε hLε hV hp0 hp t ⟨ht0, ht.2⟩
  · push Not at ht0
    let q : ℝ → F := fun τ ↦ p (-τ)
    have hW : ∀ y ∈ closedBall z a, ‖-V y‖ ≤ L := fun y hy ↦ by simpa using hV y hy
    have hq : ∀ τ ∈ Ioo (-ε) ε, HasDerivAt q (-V (q τ)) τ := by
      intro τ hτ
      have hneg : -τ ∈ Ioo (-ε) ε := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hc := (hp (-τ) hneg).scomp τ (hasDerivAt_neg τ)
      rw [neg_one_smul] at hc
      exact hc
    have hmem := exit_time_closedBall_forward ha hL hε hLε hW (by simpa [q] using hp0) hq (-t)
      ⟨by linarith, by linarith [ht.1]⟩
    simpa [q] using hmem

private lemma exists_local_geodesicRHS_on_compact
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hr : IsRegularZeroLocus h)
    {K : Set (EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)))}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hKsub : K ⊆ fullRankLocus h ×ˢ Set.univ) :
    ∃ ε₀ > (0 : ℝ), ∀ y ∈ K, ∃ p : ℝ → EuclideanSpace ℝ (Fin (n + m)) ×
        EuclideanSpace ℝ (Fin (n + m)),
      p 0 = y ∧ ∀ t ∈ Ioo (-ε₀) ε₀,
        HasDerivAt p (geodesicRHS h (p t)) t ∧ (p t).1 ∈ fullRankLocus h := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + m))
  have hpoint : ∀ z : K, ∃ a > (0 : ℝ), ∃ ε > (0 : ℝ),
      closedBall z.1 a ⊆ fullRankLocus h ×ˢ Set.univ ∧
      ∀ y ∈ closedBall z.1 (a / 2), ∃ p : ℝ → E × E, p 0 = y ∧
        ∀ t ∈ Ioo (-ε) ε, HasDerivAt p (geodesicRHS h (p t)) t ∧ p t ∈ closedBall z.1 a := by
    intro z
    have hz_open : z.1 ∈ fullRankLocus h ×ˢ (Set.univ : Set E) := hKsub z.2
    have hopen : IsOpen (fullRankLocus h ×ˢ (Set.univ : Set E)) :=
      hr.isOpen_fullRankLocus.prod isOpen_univ
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 hopen z.1 hz_open
    have hcont : ContinuousAt (geodesicRHS h) z.1 :=
      (hr.contDiffAt_geodesicRHS hz_open.1).continuousAt
    obtain ⟨η, hη, hη_bound⟩ := Metric.continuousAt_iff.1 hcont 1 zero_lt_one
    have hdiff := hr.contDiffAt_geodesicRHS (v := z.1.2) hz_open.1
    obtain ⟨r, hr_pos, ε₁, hε₁, hpl⟩ :=
      hdiff.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    let a : ℝ := min (δ / 2) (min (η / 2) r)
    have ha_pos : 0 < a := lt_min (half_pos hδ) (lt_min (half_pos hη) hr_pos)
    let L : ℝ := ‖geodesicRHS h z.1‖ + 1
    have hL_pos : 0 < L := by positivity
    let ε : ℝ := min ε₁ (a / (2 * L))
    have hε_pos : 0 < ε := lt_min hε₁ (by positivity)
    have ha_sub_δ : closedBall z.1 a ⊆ ball z.1 δ := by
      intro w hw
      rw [mem_closedBall] at hw
      rw [mem_ball]
      have : a ≤ δ / 2 := min_le_left _ _
      linarith
    have ha_sub_η : closedBall z.1 a ⊆ ball z.1 η := by
      intro w hw
      rw [mem_closedBall] at hw
      rw [mem_ball]
      have : a ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have ha_sub_r : closedBall z.1 (a / 2) ⊆ closedBall z.1 r := by
      refine closedBall_subset_closedBall ?_
      have : a ≤ r := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hV_bound : ∀ y ∈ closedBall z.1 a, ‖geodesicRHS h y‖ ≤ L := by
      intro y hy
      have hdist : dist (geodesicRHS h y) (geodesicRHS h z.1) < 1 := hη_bound (ha_sub_η hy)
      rw [dist_eq_norm] at hdist
      have htri := norm_le_norm_sub_add (geodesicRHS h y) (geodesicRHS h z.1)
      linarith
    have hLε : L * ε ≤ a / 2 := by
      calc
        L * ε ≤ L * (a / (2 * L)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le
        _ = a / 2 := by field_simp
    refine ⟨a, ha_pos, ε, hε_pos, ha_sub_δ.trans hδ_sub, fun y hy ↦ ?_⟩
    obtain ⟨p, hp0, hp⟩ := hpl y (ha_sub_r hy)
    have hε_le : ε ≤ ε₁ := min_le_left _ _
    have hp_sub : ∀ t ∈ Ioo (-ε) ε, HasDerivAt p (geodesicRHS h (p t)) t := fun t ht ↦
      hp t ⟨by linarith [ht.1, hε_le], by linarith [ht.2, hε_le]⟩
    refine ⟨p, hp0, fun t ht ↦ ⟨hp_sub t ht, ?_⟩⟩
    exact exit_time_closedBall ha_pos hL_pos hε_pos hLε hV_bound (hp0 ▸ hy) hp_sub t ht
  choose a ha ε hε hsub hloc using hpoint
  have hcover : K ⊆ ⋃ z : K, ball z.1 (a z / 2) := fun y hy ↦
    mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (half_pos (ha ⟨y, hy⟩))⟩
  obtain ⟨s, hs_cover⟩ := hK.elim_finite_subcover (fun z : K ↦ ball z.1 (a z / 2))
    (fun _ ↦ isOpen_ball) hcover
  obtain ⟨y₀, hy₀⟩ := hKne
  obtain ⟨z₀, hz₀s, _⟩ := mem_iUnion₂.1 (hs_cover hy₀)
  have hs_ne : s.Nonempty := ⟨z₀, hz₀s⟩
  let ε₀ : ℝ := s.inf' hs_ne ε
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hs_ne).2 fun z _ ↦ hε z
  refine ⟨ε₀, hε₀_pos, fun y hy ↦ ?_⟩
  obtain ⟨z, hzs, hyz⟩ := mem_iUnion₂.1 (hs_cover hy)
  obtain ⟨p, hp0, hp⟩ := hloc z y (ball_subset_closedBall hyz)
  have hε₀_le : ε₀ ≤ ε z := Finset.inf'_le ε hzs
  refine ⟨p, hp0, fun t ht ↦ ?_⟩
  have ht' : t ∈ Ioo (-ε z) (ε z) :=
    ⟨lt_of_le_of_lt (neg_le_neg hε₀_le) ht.1, lt_of_lt_of_le ht.2 hε₀_le⟩
  exact ⟨(hp t ht').1, (hsub z (hp t ht').2).1⟩

private lemma exists_geodesicRHS_Ioo_right
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hr : IsRegularZeroLocus h)
    {x₀ v₀ : EuclideanSpace ℝ (Fin (n + m))}
    (hx₀ : x₀ ∈ zeroLocus h) (hv₀ : v₀ ∈ tangentSpace h x₀) (T : ℝ) :
    ∃ a < (0 : ℝ), ∃ b > T,
      ∃ p : ℝ → EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)),
        p 0 = (x₀, v₀) ∧ ∀ t ∈ Ioo a b,
          HasDerivAt p (geodesicRHS h (p t)) t ∧ (p t).1 ∈ fullRankLocus h := by
  let E := EuclideanSpace ℝ (Fin (n + m))
  let T' : ℝ := max T 1
  have hT'_pos : 0 < T' := lt_of_lt_of_le zero_lt_one (le_max_right T 1)
  have hT_le_T' : T ≤ T' := le_max_left T 1
  let K : Set (E × E) := (zeroLocus h ∩ closedBall x₀ (T' * ‖v₀‖)) ×ˢ closedBall 0 ‖v₀‖
  have hK_compact : IsCompact K :=
    ((isCompact_closedBall x₀ (T' * ‖v₀‖)).inter_left hr.isClosed_zeroLocus).prod
      (isCompact_closedBall 0 ‖v₀‖)
  have h0_mem_K : (x₀, v₀) ∈ K := by
    refine ⟨⟨hx₀, ?_⟩, ?_⟩
    · rw [mem_closedBall, dist_self]
      positivity
    · rw [mem_closedBall, dist_zero_right]
  have hK_sub : K ⊆ fullRankLocus h ×ˢ Set.univ :=
    fun p hp ↦ ⟨hr.zeroLocus_subset_fullRankLocus hp.1.1, Set.mem_univ _⟩
  obtain ⟨ε₀, hε₀_pos, hstep⟩ :=
    exists_local_geodesicRHS_on_compact hr hK_compact ⟨(x₀, v₀), h0_mem_K⟩ hK_sub
  let δ : ℝ := ε₀ / 2
  have hδ_pos : 0 < δ := half_pos hε₀_pos
  have hsteps : ∀ k : ℕ, (k : ℝ) * δ ≤ T' →
      ∃ p : ℝ → E × E, p 0 = (x₀, v₀) ∧
        ∀ t ∈ Ioo (-δ) ((k : ℝ) * δ + δ),
          HasDerivAt p (geodesicRHS h (p t)) t ∧ (p t).1 ∈ fullRankLocus h := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨p, hp0, hp⟩ := hstep (x₀, v₀) h0_mem_K
      refine ⟨p, hp0, fun t ht ↦ hp t ?_⟩
      simp only [Nat.cast_zero, zero_mul, zero_add] at ht
      dsimp [δ] at ht
      exact ⟨by linarith [ht.1, hε₀_pos], by linarith [ht.2, hε₀_pos]⟩
    | succ k ih =>
      intro hk_le
      have hk_prev : (k : ℝ) * δ ≤ T' := by
        have hk_lt : (k : ℝ) * δ ≤ ((k + 1 : ℕ) : ℝ) * δ := by
          push_cast
          nlinarith [hδ_pos]
        exact hk_lt.trans hk_le
      obtain ⟨p, hp0, hp⟩ := ih hk_prev
      let tk : ℝ := (k : ℝ) * δ
      have htk_nonneg : 0 ≤ tk := by positivity
      have htk_mem : tk ∈ Ioo (-δ) (tk + δ) := ⟨by linarith, by linarith⟩
      have h0_mem : (0 : ℝ) ∈ Ioo (-δ) (tk + δ) := ⟨neg_lt_zero.mpr hδ_pos, by positivity⟩
      have hp_within : ∀ t ∈ Ioo (-δ) (tk + δ),
          HasDerivWithinAt p (geodesicRHS h (p t)) (Ioo (-δ) (tk + δ)) t :=
        fun t ht ↦ (hp t ht).1.hasDerivWithinAt
      have hfull_Ioo : ∀ t ∈ Ioo (-δ) (tk + δ), (p t).1 ∈ fullRankLocus h :=
        fun t ht ↦ (hp t ht).2
      have hloc_tk : (p tk).1 ∈ zeroLocus h := by
        have := geodesicRHS_mem_zeroLocus_of_convex (hr.contDiff.of_le (by norm_num))
          (convex_Ioo (-δ) (tk + δ)) h0_mem hp_within hfull_Ioo
          (hp0 ▸ hx₀) (hp0 ▸ hv₀) tk htk_mem
        exact this
      have htan_tk : (p tk).2 ∈ tangentSpace h (p tk).1 := by
        have := geodesicRHS_mem_tangentSpace_of_convex (hr.contDiff.of_le (by norm_num))
          (convex_Ioo (-δ) (tk + δ)) h0_mem hp_within hfull_Ioo (hp0 ▸ hv₀) tk htk_mem
        exact this
      have hnorm_tk : ‖(p tk).2‖ = ‖v₀‖ := by
        have := geodesicRHS_norm_deriv_eq_of_convex (hr.contDiff.of_le (by norm_num))
          (convex_Ioo (-δ) (tk + δ)) h0_mem hp_within hfull_Ioo (hp0 ▸ hv₀) tk htk_mem
        simpa [hp0] using this
      have hdist_tk : dist (p tk).1 x₀ ≤ T' * ‖v₀‖ := by
        have hd := geodesicRHS_dist_le_of_convex (hr.contDiff.of_le (by norm_num))
          (convex_Ioo (-δ) (tk + δ)) h0_mem hp_within hfull_Ioo (hp0 ▸ hv₀) tk htk_mem
        have htk_nonneg : 0 ≤ tk := by positivity
        rw [hp0, sub_zero, abs_of_nonneg htk_nonneg] at hd
        exact hd.trans (mul_le_mul_of_nonneg_right hk_prev (norm_nonneg v₀))
      have hptk_mem_K : p tk ∈ K :=
        ⟨⟨hloc_tk, hdist_tk⟩, by rw [mem_closedBall, dist_zero_right, hnorm_tk]⟩
      obtain ⟨q, hq0, hq⟩ := hstep (p tk) hptk_mem_K
      let qshift : ℝ → E × E := fun t ↦ q (t - tk)
      have hqshift : ∀ t ∈ Ioo (tk - ε₀) (tk + ε₀),
          HasDerivAt qshift (geodesicRHS h (qshift t)) t ∧ (qshift t).1 ∈ fullRankLocus h := by
        intro t ht
        have hs : t - tk ∈ Ioo (-ε₀) ε₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hc := (hq (t - tk) hs).1.scomp t ((hasDerivAt_id t).sub_const tk)
        rw [one_smul] at hc
        exact ⟨hc, (hq (t - tk) hs).2⟩
      have hJ_eq : EqOn p qshift (Ioo (tk - δ) (tk + δ)) := by
        refine geodesicRHS_eqOn_of_isOpen hr.contDiff isOpen_Ioo isPreconnected_Ioo
          (⟨by linarith, by linarith⟩ : tk ∈ Ioo (tk - δ) (tk + δ)) ?_ ?_ ?_
        · intro t ht
          have h0 : 0 ≤ tk := by positivity
          exact hp t ⟨by linarith [ht.1, h0], ht.2⟩
        · intro t ht
          dsimp [δ] at ht
          exact hqshift t ⟨by linarith [ht.1, hε₀_pos], by linarith [ht.2, hε₀_pos]⟩
        · simp [qshift, hq0]
      let pnext : ℝ → E × E := fun t ↦ if t < tk + δ then p t else qshift t
      have hpnext_eq_q : EqOn pnext qshift (Ioo (tk - δ) (tk + ε₀)) := by
        intro t ht
        dsimp [pnext]
        split_ifs with hlt
        · exact hJ_eq ⟨ht.1, hlt⟩
        · rfl
      refine ⟨pnext, ?_, fun t ht ↦ ?_⟩
      · have h0_lt : (0 : ℝ) < tk + δ := by positivity
        simp [pnext, h0_lt, hp0]
      · have hlim : ((k + 1 : ℕ) : ℝ) * δ + δ = tk + ε₀ := by
          push_cast
          dsimp [tk, δ]
          ring
        rw [hlim] at ht
        by_cases hlt : t < tk + δ
        · have hopen_nbhd : Ioo (-δ) (tk + δ) ∈ 𝓝 t := Ioo_mem_nhds ht.1 hlt
          have hev : pnext =ᶠ[𝓝 t] p := Filter.eventually_of_mem hopen_nbhd fun τ hτ ↦ by
            simp [pnext, hτ.2]
          have ht_in : t ∈ Ioo (-δ) (tk + δ) := ⟨ht.1, hlt⟩
          have hp_at := hp t ht_in
          have hpnext_at : pnext t = p t := by simp [pnext, hlt]
          rw [hpnext_at]
          exact ⟨hp_at.1.congr_of_eventuallyEq hev, hp_at.2⟩
        · push Not at hlt
          have ht_gt : tk - δ < t := by linarith
          have hopen_nbhd : Ioo (tk - δ) (tk + ε₀) ∈ 𝓝 t := Ioo_mem_nhds ht_gt ht.2
          have hev : pnext =ᶠ[𝓝 t] qshift :=
            Filter.eventually_of_mem hopen_nbhd fun τ hτ ↦ hpnext_eq_q hτ
          have ht_in : t ∈ Ioo (tk - ε₀) (tk + ε₀) := ⟨by linarith, ht.2⟩
          have hq_at := hqshift t ht_in
          have hpnext_at : pnext t = qshift t := hpnext_eq_q ⟨ht_gt, ht.2⟩
          rw [hpnext_at]
          exact ⟨hq_at.1.congr_of_eventuallyEq hev, hq_at.2⟩
  let N : ℕ := Nat.floor (T' / δ)
  have hN_le : (N : ℝ) * δ ≤ T' := by
    have h1 : (N : ℝ) ≤ T' / δ := Nat.floor_le (by positivity)
    exact (le_div_iff₀ hδ_pos).1 h1
  have hT_lt : T < (N : ℝ) * δ + δ := by
    have h1 : T' / δ < (N : ℝ) + 1 := Nat.lt_floor_add_one (T' / δ)
    have h2 : T' < ((N : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).1 h1
    linarith
  obtain ⟨p, hp0, hp⟩ := hsteps N hN_le
  exact ⟨-δ, neg_lt_zero.mpr hδ_pos, (N : ℝ) * δ + δ, hT_lt, p, hp0, hp⟩

private lemma exists_global_geodesicRHS
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hr : IsRegularZeroLocus h)
    {x₀ v₀ : EuclideanSpace ℝ (Fin (n + m))}
    (hx₀ : x₀ ∈ zeroLocus h) (hv₀ : v₀ ∈ tangentSpace h x₀) :
    ∃ p : ℝ → EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)),
      p 0 = (x₀, v₀) ∧ ∀ t : ℝ,
        HasDerivAt p (geodesicRHS h (p t)) t ∧ (p t).1 ∈ fullRankLocus h := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + m))
  have hpos_ex : ∀ k : ℕ, ∃ a < (0 : ℝ), ∃ b > (k : ℝ),
      ∃ p : ℝ → E × E, p 0 = (x₀, v₀) ∧ ∀ t ∈ Ioo a b,
        HasDerivAt p (geodesicRHS h (p t)) t ∧ (p t).1 ∈ fullRankLocus h :=
    fun k ↦ exists_geodesicRHS_Ioo_right hr hx₀ hv₀ (k : ℝ)
  choose a_pos ha_pos b_pos hb_pos p_pos hp_pos0 hp_pos using hpos_ex
  have hneg_raw : ∀ k : ℕ, ∃ a < (0 : ℝ), ∃ b > (k : ℝ),
      ∃ p : ℝ → E × E, p 0 = (x₀, -v₀) ∧ ∀ t ∈ Ioo a b,
        HasDerivAt p (geodesicRHS h (p t)) t ∧ (p t).1 ∈ fullRankLocus h :=
    fun k ↦ exists_geodesicRHS_Ioo_right hr hx₀ (Submodule.neg_mem _ hv₀) (k : ℝ)
  choose a_neg ha_neg b_neg hb_neg p_neg hp_neg0 hp_neg using hneg_raw
  let q_neg : ℕ → ℝ → E × E := fun k t ↦ ((p_neg k (-t)).1, -(p_neg k (-t)).2)
  have hq_neg0 : ∀ k, q_neg k 0 = (x₀, v₀) := fun k ↦ by
    simp [q_neg, hp_neg0 k]
  have hq_neg : ∀ k, ∀ t ∈ Ioo (-b_neg k) (-a_neg k),
      HasDerivAt (q_neg k) (geodesicRHS h (q_neg k t)) t ∧ (q_neg k t).1 ∈ fullRankLocus h := by
    intro k t ht
    have hnt : -t ∈ Ioo (a_neg k) (b_neg k) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hp_at := (hp_neg k (-t) hnt).1
    have h1 : HasDerivAt (fun τ ↦ (p_neg k (-τ)).1) (-(p_neg k (-t)).2) t := by
      have hc := ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt (-t) hp_at).scomp t
        (hasDerivAt_neg t)
      rw [neg_one_smul] at hc
      exact hc
    have h2 : HasDerivAt (fun τ ↦ -(p_neg k (-τ)).2)
        (secondFundamentalForm h (p_neg k (-t)).1 (-(p_neg k (-t)).2) (-(p_neg k (-t)).2)) t := by
      have hsnd := ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt (-t) hp_at).scomp
        t (hasDerivAt_neg t)
      have hneg := hsnd.neg
      have heq_d :
          -((-1 : ℝ) • secondFundamentalForm h (p_neg k (-t)).1 (p_neg k (-t)).2
            (p_neg k (-t)).2) =
            secondFundamentalForm h (p_neg k (-t)).1
              (-(p_neg k (-t)).2) (-(p_neg k (-t)).2) := by
        simp [map_neg, neg_apply]
      change HasDerivAt (fun τ ↦ -(p_neg k (-τ)).2)
          (-((-1 : ℝ) • secondFundamentalForm h (p_neg k (-t)).1 (p_neg k (-t)).2
            (p_neg k (-t)).2)) t at hneg
      rw [heq_d] at hneg
      exact hneg
    exact ⟨HasDerivAt.prodMk h1 h2, (hp_neg k (-t) hnt).2⟩
  let P : ℝ → E × E :=
    fun t ↦ if 0 ≤ t then p_pos (Nat.floor t + 1) t else q_neg (Nat.floor (-t) + 1) t
  have hP_pos_agree : ∀ N k : ℕ, k ≤ N → ∀ t, 0 ≤ t → t < (k : ℝ) →
      p_pos k t = p_pos N t := by
    intro N k hkN t ht0 htk
    have htN : t < (N : ℝ) := lt_of_lt_of_le htk (Nat.cast_le.mpr hkN)
    let a := max (a_pos k) (a_pos N)
    let b := min (b_pos k) (b_pos N)
    have ha_lt : a < 0 := max_lt (ha_pos k) (ha_pos N)
    have hb_gt_k : (k : ℝ) < b :=
      lt_min (hb_pos k) (lt_of_le_of_lt (Nat.cast_le.mpr hkN) (hb_pos N))
    have h0_mem : (0 : ℝ) ∈ Ioo a b := ⟨ha_lt, lt_of_le_of_lt (Nat.cast_nonneg k) hb_gt_k⟩
    have ht_mem : t ∈ Ioo a b := ⟨lt_of_lt_of_le ha_lt ht0, lt_trans htk hb_gt_k⟩
    refine geodesicRHS_eqOn_of_isOpen hr.contDiff isOpen_Ioo isPreconnected_Ioo h0_mem
      (fun τ hτ ↦ hp_pos k τ ⟨(le_max_left _ _).trans_lt hτ.1, hτ.2.trans_le (min_le_left _ _)⟩)
      (fun τ hτ ↦ hp_pos N τ ⟨(le_max_right _ _).trans_lt hτ.1, hτ.2.trans_le (min_le_right _ _)⟩)
      ((hp_pos0 k).trans (hp_pos0 N).symm) ht_mem
  have hP_neg_agree : ∀ N k : ℕ, k ≤ N → ∀ t, t < 0 → -(k : ℝ) < t →
      q_neg k t = q_neg N t := by
    intro N k hkN t ht0 htk
    let a := max (-b_neg k) (-b_neg N)
    let b := min (-a_neg k) (-a_neg N)
    have ha_lt : a < -(k : ℝ) := max_lt (neg_lt_neg (hb_neg k))
      (neg_lt_neg (lt_of_le_of_lt (Nat.cast_le.mpr hkN) (hb_neg N)))
    have hb_gt : 0 < b := lt_min (neg_pos.mpr (ha_neg k)) (neg_pos.mpr (ha_neg N))
    have h0_mem : (0 : ℝ) ∈ Ioo a b :=
      ⟨lt_of_lt_of_le ha_lt (neg_nonpos.mpr (Nat.cast_nonneg k)), hb_gt⟩
    have ht_mem : t ∈ Ioo a b := ⟨lt_trans ha_lt htk, lt_trans ht0 hb_gt⟩
    refine geodesicRHS_eqOn_of_isOpen hr.contDiff isOpen_Ioo isPreconnected_Ioo h0_mem
      (fun τ hτ ↦ hq_neg k τ ⟨(le_max_left _ _).trans_lt hτ.1, hτ.2.trans_le (min_le_left _ _)⟩)
      (fun τ hτ ↦ hq_neg N τ ⟨(le_max_right _ _).trans_lt hτ.1, hτ.2.trans_le (min_le_right _ _)⟩)
      ((hq_neg0 k).trans (hq_neg0 N).symm) ht_mem
  refine ⟨P, by simp [P, hp_pos0 1], fun t₀ ↦ ?_⟩
  let N : ℕ := Nat.floor |t₀| + 2
  have ht₀_abs_lt : |t₀| + 1 < (N : ℝ) := by
    have hfl : |t₀| < (Nat.floor |t₀| : ℝ) + 1 := Nat.lt_floor_add_one |t₀|
    push_cast [N]
    linarith
  have ht₀_mem : t₀ ∈ Ioo (-(N : ℝ)) (N : ℝ) := by
    rw [mem_Ioo]
    rcases abs_cases t₀ with ⟨habs, _⟩ | ⟨habs, _⟩ <;> constructor <;> linarith
  let QN : ℝ → E × E := fun t ↦ if 0 ≤ t then p_pos N t else q_neg N t
  let aJ : ℝ := max (a_pos N) (-b_neg N)
  let bJ : ℝ := min (b_pos N) (-a_neg N)
  have haJ_lt : aJ < 0 := max_lt (ha_pos N) (lt_of_lt_of_le (neg_lt_neg (hb_neg N))
    (neg_nonpos.mpr (Nat.cast_nonneg N)))
  have hbJ_gt : 0 < bJ := lt_min (lt_of_le_of_lt (Nat.cast_nonneg N) (hb_pos N))
    (neg_pos.mpr (ha_neg N))
  have hJ_eq : EqOn (p_pos N) (q_neg N) (Ioo aJ bJ) := by
    refine geodesicRHS_eqOn_of_isOpen hr.contDiff isOpen_Ioo isPreconnected_Ioo
      ⟨haJ_lt, hbJ_gt⟩
      (fun τ hτ ↦ hp_pos N τ ⟨(le_max_left _ _).trans_lt hτ.1, hτ.2.trans_le (min_le_left _ _)⟩)
      (fun τ hτ ↦ hq_neg N τ ⟨(le_max_right _ _).trans_lt hτ.1, hτ.2.trans_le (min_le_right _ _)⟩)
      ((hp_pos0 N).trans (hq_neg0 N).symm)
  have hP_eq_QN : EqOn P QN (Ioo (-(N : ℝ)) (N : ℝ)) := by
    intro t ht
    dsimp [P, QN]
    split_ifs with ht0
    · have hk_lt : Nat.floor t + 1 ≤ N := by
        have : Nat.floor t < N := (Nat.floor_lt ht0).2 ht.2
        omega
      refine hP_pos_agree N (Nat.floor t + 1) hk_lt t ht0 ?_
      push_cast
      exact Nat.lt_floor_add_one t
    · push Not at ht0
      have hk_lt : Nat.floor (-t) + 1 ≤ N := by
        have : Nat.floor (-t) < N := (Nat.floor_lt (neg_pos.mpr ht0).le).2 (by linarith [ht.1])
        omega
      refine hP_neg_agree N (Nat.floor (-t) + 1) hk_lt t ht0 ?_
      push_cast
      linarith [Nat.lt_floor_add_one (-t)]
  have hev_P_QN : P =ᶠ[𝓝 t₀] QN :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht₀_mem.1 ht₀_mem.2) fun t ht ↦ hP_eq_QN ht
  have hQN_at : HasDerivAt QN (geodesicRHS h (QN t₀)) t₀ ∧ (QN t₀).1 ∈ fullRankLocus h := by
    rcases lt_trichotomy t₀ 0 with hlt | rfl | hgt
    · have hnhds : Ioo (-b_neg N) 0 ∈ 𝓝 t₀ :=
        Ioo_mem_nhds (lt_trans (neg_lt_neg (hb_neg N)) ht₀_mem.1) hlt
      have hev : QN =ᶠ[𝓝 t₀] q_neg N := Filter.eventually_of_mem hnhds fun t ht ↦ by
        simp [QN, ht.2.not_ge]
      have ht₀_neg : t₀ ∈ Ioo (-b_neg N) (-a_neg N) :=
        ⟨lt_trans (neg_lt_neg (hb_neg N)) ht₀_mem.1, lt_trans hlt (neg_pos.mpr (ha_neg N))⟩
      have hq := hq_neg N t₀ ht₀_neg
      have hQeq : QN t₀ = q_neg N t₀ := by simp [QN, hlt.not_ge]
      rw [hQeq]
      exact ⟨hq.1.congr_of_eventuallyEq hev, hq.2⟩
    · have hnhds : Ioo aJ bJ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds haJ_lt hbJ_gt
      have hev : QN =ᶠ[𝓝 (0 : ℝ)] p_pos N := Filter.eventually_of_mem hnhds fun t ht ↦ by
        dsimp [QN]
        split_ifs with ht0
        · rfl
        · exact (hJ_eq ht).symm
      have hp0_in : (0 : ℝ) ∈ Ioo (a_pos N) (b_pos N) :=
        ⟨ha_pos N, lt_of_le_of_lt (Nat.cast_nonneg N) (hb_pos N)⟩
      have hp0_at := hp_pos N 0 hp0_in
      have hQeq : QN 0 = p_pos N 0 := by simp [QN]
      rw [hQeq]
      exact ⟨hp0_at.1.congr_of_eventuallyEq hev, hp0_at.2⟩
    · have hnhds : Ioo 0 (b_pos N) ∈ 𝓝 t₀ :=
        Ioo_mem_nhds hgt (lt_trans ht₀_mem.2 (lt_of_le_of_lt (Nat.cast_le.mpr le_rfl) (hb_pos N)))
      have hev : QN =ᶠ[𝓝 t₀] p_pos N := Filter.eventually_of_mem hnhds fun t ht ↦ by
        simp [QN, ht.1.le]
      have ht₀_pos : t₀ ∈ Ioo (a_pos N) (b_pos N) :=
        ⟨lt_trans (ha_pos N) hgt, lt_trans ht₀_mem.2 (hb_pos N)⟩
      have hp_at := hp_pos N t₀ ht₀_pos
      have hQeq : QN t₀ = p_pos N t₀ := by simp [QN, hgt.le]
      rw [hQeq]
      exact ⟨hp_at.1.congr_of_eventuallyEq hev, hp_at.2⟩
  rw [hP_eq_QN ht₀_mem]
  exact ⟨hQN_at.1.congr_of_eventuallyEq hev_P_QN, hQN_at.2⟩

/-- **Global existence of geodesics** on `zeroLocus h`: under `IsRegularZeroLocus h`, any
initial point `x₀ ∈ zeroLocus h` and tangent velocity `v₀ ∈ tangentSpace h x₀` determine a global
geodesic `γ : ℝ → EuclideanSpace ℝ (Fin (n + m))` with `γ 0 = x₀` and `γ'(0) = v₀`. -/
theorem IsRegularZeroLocus.exists_isGeodesicCurve
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hr : IsRegularZeroLocus h)
    {x₀ v₀ : EuclideanSpace ℝ (Fin (n + m))}
    (hx₀ : x₀ ∈ zeroLocus h) (hv₀ : v₀ ∈ tangentSpace h x₀) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin (n + m)),
      IsGeodesicCurve h γ ∧ γ 0 = x₀ ∧ deriv γ 0 = v₀ := by
  obtain ⟨p, hp0, hp⟩ := exists_global_geodesicRHS hr hx₀ hv₀
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + m)) := fun t ↦ (p t).1
  have hp_within : ∀ t ∈ Set.univ, HasDerivWithinAt p (geodesicRHS h (p t)) Set.univ t :=
    fun t _ ↦ (hp t).1.hasDerivWithinAt
  have hloc : ∀ t, γ t ∈ zeroLocus h := fun t ↦
    geodesicRHS_mem_zeroLocus_of_convex (hr.contDiff.of_le (by norm_num)) convex_univ
      (mem_univ 0) hp_within (fun s _ ↦ (hp s).2) (hp0 ▸ hx₀) (hp0 ▸ hv₀) t (mem_univ t)
  have hγ_deriv : ∀ t, HasDerivAt γ (p t).2 t := fun t ↦
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n + m)))
      (EuclideanSpace ℝ (Fin (n + m)))).hasFDerivAt.comp_hasDerivAt t (hp t).1
  have hderiv_eq : deriv γ = fun t ↦ (p t).2 := funext fun t ↦ (hγ_deriv t).deriv
  have hv_deriv : ∀ t, HasDerivAt (fun τ ↦ (p τ).2)
      (secondFundamentalForm h (γ t) (p t).2 (p t).2) t := fun t ↦
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + m)))
      (EuclideanSpace ℝ (Fin (n + m)))).hasFDerivAt.comp_hasDerivAt t (hp t).1
  refine ⟨γ, ⟨hloc, fun t ↦ (hγ_deriv t).differentiableAt, ?_, ?_⟩, ?_, ?_⟩
  · rw [hderiv_eq]
    exact fun t ↦ (hv_deriv t).differentiableAt
  · intro t
    rw [hderiv_eq]
    exact (hv_deriv t).deriv
  · simp [γ, hp0]
  · simp [hderiv_eq, hp0]

end GeodesicExistence

/-! ### 4. Canonical geodesic curve and exponential map -/

section CanonicalGeodesicAndExp

variable {n m : ℕ}

/-- The canonical **geodesic curve** `t ↦ γ_{x, v}(t)` starting at `x` with initial velocity `v`.
When `IsRegularZeroLocus h`, `x ∈ zeroLocus h`, and `v ∈ tangentSpace h x`, this is the unique
global geodesic with `γ(0) = x` and `γ'(0) = v`; outside that domain, it defaults to the
constant curve `t ↦ x`. -/
def geoCurve (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + m))) (t : ℝ) : EuclideanSpace ℝ (Fin (n + m)) := by
  classical
  exact if H : IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ v ∈ tangentSpace h x then
    Classical.choose (H.1.exists_isGeodesicCurve H.2.1 H.2.2) t
  else x

private lemma geoCurve_eq_choose {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x v : EuclideanSpace ℝ (Fin (n + m))}
    (H : IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ v ∈ tangentSpace h x) :
    geoCurve h x v = Classical.choose (H.1.exists_isGeodesicCurve H.2.1 H.2.2) := by
  ext t
  dsimp [geoCurve]
  split_ifs
  rfl

/-- Outside `IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ v ∈ tangentSpace h x`,
`geoCurve h x v` defaults to the constant curve `fun _ ↦ x`. -/
theorem geoCurve_eq_const {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x v : EuclideanSpace ℝ (Fin (n + m))}
    (H : ¬ (IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ v ∈ tangentSpace h x)) :
    geoCurve h x v = fun _ ↦ x := by
  ext t
  dsimp [geoCurve]
  split_ifs
  rfl

/-- Under `IsRegularZeroLocus h`, `x ∈ zeroLocus h`, and `v ∈ tangentSpace h x`, the canonical
curve `geoCurve h x v` is a geodesic. -/
theorem IsRegularZeroLocus.isGeodesicCurve_geoCurve
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hr : IsRegularZeroLocus h)
    {x v : EuclideanSpace ℝ (Fin (n + m))} (hx : x ∈ zeroLocus h) (hv : v ∈ tangentSpace h x) :
    IsGeodesicCurve h (geoCurve h x v) := by
  have H : IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ v ∈ tangentSpace h x := ⟨hr, hx, hv⟩
  rw [geoCurve_eq_choose H]
  exact (Classical.choose_spec (H.1.exists_isGeodesicCurve H.2.1 H.2.2)).1

/-- At `t = 0`, `geoCurve h x v 0 = x`. -/
@[simp, grind =]
theorem geoCurve_zero (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + m))) :
    geoCurve h x v 0 = x := by
  classical
  by_cases H : IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ v ∈ tangentSpace h x
  · rw [geoCurve_eq_choose H]
    exact (Classical.choose_spec (H.1.exists_isGeodesicCurve H.2.1 H.2.2)).2.1
  · rw [geoCurve_eq_const H]

/-- Under `IsRegularZeroLocus h`, `x ∈ zeroLocus h`, and `v ∈ tangentSpace h x`, the initial
velocity of `geoCurve h x v` at `t = 0` is `v`. -/
@[simp, grind =]
theorem deriv_geoCurve_zero {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hr : IsRegularZeroLocus h) {x v : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) (hv : v ∈ tangentSpace h x) :
    deriv (geoCurve h x v) 0 = v := by
  have H : IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ v ∈ tangentSpace h x := ⟨hr, hx, hv⟩
  rw [geoCurve_eq_choose H]
  exact (Classical.choose_spec (H.1.exists_isGeodesicCurve H.2.1 H.2.2)).2.2

/-- Every point on `geoCurve h x v` lies in `zeroLocus h` whenever `x ∈ zeroLocus h`. -/
theorem geoCurve_mem_zeroLocus {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + m))} (hx : x ∈ zeroLocus h)
    (v : EuclideanSpace ℝ (Fin (n + m))) (t : ℝ) :
    geoCurve h x v t ∈ zeroLocus h := by
  classical
  by_cases H : IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ v ∈ tangentSpace h x
  · exact (H.1.isGeodesicCurve_geoCurve H.2.1 H.2.2).mem_zeroLocus t
  · rw [geoCurve_eq_const H]
    exact hx

/-- The velocity of `geoCurve h x v` at any time `t` lies in `tangentSpace h (geoCurve h x v t)`.
-/
theorem deriv_geoCurve_mem_tangentSpace (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + m))) (t : ℝ) :
    deriv (geoCurve h x v) t ∈ tangentSpace h (geoCurve h x v t) := by
  classical
  by_cases H : IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ v ∈ tangentSpace h x
  · exact (H.1.isGeodesicCurve_geoCurve H.2.1 H.2.2).deriv_mem_tangentSpace t
  · rw [geoCurve_eq_const H, deriv_const']
    exact (tangentSpace h _).zero_mem

/-- Along `geoCurve h x v`, the speed `‖deriv (geoCurve h x v) t‖` equals `‖v‖`. -/
theorem norm_deriv_geoCurve {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hr : IsRegularZeroLocus h) {x v : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) (hv : v ∈ tangentSpace h x) (t : ℝ) :
    ‖deriv (geoCurve h x v) t‖ = ‖v‖ := by
  rw [(hr.isGeodesicCurve_geoCurve hx hv).norm_deriv_eq_const t, deriv_geoCurve_zero hr hx hv]

/-- First derivative of `geoCurve h x v` at `t`. -/
theorem hasDerivAt_geoCurve (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + m))) (t : ℝ) :
    HasDerivAt (geoCurve h x v) (deriv (geoCurve h x v) t) t := by
  classical
  by_cases H : IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ v ∈ tangentSpace h x
  · exact (H.1.isGeodesicCurve_geoCurve H.2.1 H.2.2).hasDerivAt t
  · rw [geoCurve_eq_const H, deriv_const']
    exact hasDerivAt_const t x

/-- Second derivative of `geoCurve h x v` at `t` equals the second fundamental form along
`geoCurve h x v`. -/
theorem hasDerivAt_deriv_geoCurve (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + m))) (t : ℝ) :
    HasDerivAt (deriv (geoCurve h x v))
      (secondFundamentalForm h (geoCurve h x v t) (deriv (geoCurve h x v) t)
        (deriv (geoCurve h x v) t)) t := by
  classical
  by_cases H : IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ v ∈ tangentSpace h x
  · exact (H.1.isGeodesicCurve_geoCurve H.2.1 H.2.2).hasDerivAt_deriv t
  · rw [geoCurve_eq_const H]
    have hderiv0 : deriv (fun _ : ℝ ↦ x) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin (n + m))) := by
      ext s i
      simp [deriv_const']
    rw [hderiv0]
    have h0 := hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin (n + m)))
    simpa only [map_zero, zero_apply] using h0

/-- Second derivative `deriv (deriv (geoCurve h x v)) t` equals the second fundamental form along
`geoCurve h x v`. -/
theorem deriv_deriv_geoCurve (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + m))) (t : ℝ) :
    deriv (deriv (geoCurve h x v)) t =
      secondFundamentalForm h (geoCurve h x v t) (deriv (geoCurve h x v) t)
        (deriv (geoCurve h x v) t) :=
  (hasDerivAt_deriv_geoCurve h x v t).deriv

/-- Any geodesic `γ` on a regular zero locus `zeroLocus h` equals `geoCurve h (γ 0) (deriv γ 0)`.
-/
theorem IsGeodesicCurve.eq_geoCurve {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))} (hγ : IsGeodesicCurve h γ)
    (hr : IsRegularZeroLocus h) :
    γ = geoCurve h (γ 0) (deriv γ 0) := by
  have hx0 : γ 0 ∈ zeroLocus h := hγ.mem_zeroLocus 0
  have hv0 : deriv γ 0 ∈ tangentSpace h (γ 0) := hγ.deriv_mem_tangentSpace 0
  exact hγ.eq_of_eq_zero hr (hr.isGeodesicCurve_geoCurve hx0 hv0)
    (geoCurve_zero h _ _).symm (deriv_geoCurve_zero hr hx0 hv0).symm

/-- Constant-curve geodesic for zero initial velocity: `geoCurve h x 0 t = x`. -/
@[simp, grind =]
theorem geoCurve_zero_vec (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) (t : ℝ) :
    geoCurve h x 0 t = x := by
  classical
  by_cases H : IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧
      (0 : EuclideanSpace ℝ (Fin (n + m))) ∈ tangentSpace h x
  · have hconst : IsGeodesicCurve h (fun _ ↦ x) := by
      refine ⟨fun _ ↦ H.2.1, differentiable_const x, ?_, ?_⟩
      · simp only [deriv_const']
        exact differentiable_const 0
      · intro s
        simp [deriv_const']
    have heq := hconst.eq_geoCurve H.1
    simp only [deriv_const'] at heq
    exact congrFun heq.symm t
  · rw [geoCurve_eq_const H]

/-- Velocity rescaling along geodesics: `geoCurve h x (c • v) t = geoCurve h x v (c * t)`. -/
theorem geoCurve_smul (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + m))) (c t : ℝ) :
    geoCurve h x (c • v) t = geoCurve h x v (c * t) := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases H : IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ v ∈ tangentSpace h x
    · have hgeo := H.1.isGeodesicCurve_geoCurve H.2.1 H.2.2
      let η : ℝ → EuclideanSpace ℝ (Fin (n + m)) := fun s ↦ geoCurve h x v (c * s)
      have hη_deriv : ∀ s, HasDerivAt η (c • deriv (geoCurve h x v) (c * s)) s := by
        intro s
        have hc_mul : HasDerivAt (fun τ ↦ c * τ) c s := by
          simpa using (hasDerivAt_id s).const_mul c
        exact (hgeo.hasDerivAt (c * s)).scomp s hc_mul
      have hη_deriv_eq : deriv η = fun s ↦ c • deriv (geoCurve h x v) (c * s) :=
        funext fun s ↦ (hη_deriv s).deriv
      have hη_dderiv : ∀ s, HasDerivAt (deriv η)
          (secondFundamentalForm h (η s) (deriv η s) (deriv η s)) s := by
        intro s
        rw [hη_deriv_eq]
        have hc_mul : HasDerivAt (fun τ ↦ c * τ) c s := by
          simpa using (hasDerivAt_id s).const_mul c
        have hcomp := (hgeo.hasDerivAt_deriv (c * s)).scomp s hc_mul
        have hsmul := hcomp.const_smul c
        have heq_d :
            c • (c • secondFundamentalForm h (η s) (deriv (geoCurve h x v) (c * s))
                (deriv (geoCurve h x v) (c * s))) =
              secondFundamentalForm h (η s) (c • deriv (geoCurve h x v) (c * s))
                (c • deriv (geoCurve h x v) (c * s)) := by
          simp [η, map_smul, smul_apply]
        rw [heq_d] at hsmul
        exact hsmul
      have hη_geo : IsGeodesicCurve h η := by
        refine ⟨fun s ↦ hgeo.mem_zeroLocus (c * s), fun s ↦ (hη_deriv s).differentiableAt,
          fun s ↦ (hη_dderiv s).differentiableAt, fun s ↦ (hη_dderiv s).deriv⟩
      have heq := hη_geo.eq_geoCurve H.1
      have hη0 : η 0 = x := by simp [η]
      have hdη0 : deriv η 0 = c • v := by
        rw [hη_deriv_eq]
        dsimp
        rw [mul_zero, deriv_geoCurve_zero H.1 H.2.1 H.2.2]
      rw [hη0, hdη0] at heq
      exact congrFun heq.symm t
    · have hnot : ¬ (IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ c • v ∈ tangentSpace h x) := by
        rintro ⟨hr, hx, hcv⟩
        refine H ⟨hr, hx, ?_⟩
        simpa [hc] using (tangentSpace h x).smul_mem c⁻¹ hcv
      rw [geoCurve_eq_const hnot, geoCurve_eq_const H]

/-- Distance traveled along a geodesic is bounded by speed times elapsed time:
`dist (geoCurve h x v t) x ≤ |t| * ‖v‖`. -/
theorem dist_geoCurve_le (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + m))) (t : ℝ) :
    dist (geoCurve h x v t) x ≤ |t| * ‖v‖ := by
  classical
  by_cases H : IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ v ∈ tangentSpace h x
  · have hbound : ‖geoCurve h x v t - geoCurve h x v 0‖ ≤ ‖v‖ * ‖t - 0‖ :=
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ _ ↦ (hasDerivAt_geoCurve h x v τ).hasDerivWithinAt)
        (fun τ _ ↦ (norm_deriv_geoCurve H.1 H.2.1 H.2.2 τ).le)
        (mem_univ 0) (mem_univ t)
    simpa [dist_eq_norm, geoCurve_zero, Real.norm_eq_abs, mul_comm] using hbound
  · rw [geoCurve_eq_const H, dist_self]
    positivity

/-- The Riemannian **exponential map** `exp_x(v) := γ_{x, v}(1)` on `zeroLocus h`. -/
def geoExp (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + m))) : EuclideanSpace ℝ (Fin (n + m)) :=
  geoCurve h x v 1

/-- Definitional unfolding of `geoExp`. -/
theorem geoExp_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + m))) :
    geoExp h x v = geoCurve h x v 1 := by
  rfl

/-- `geoExp h x v` lies in `zeroLocus h` whenever `x ∈ zeroLocus h`. -/
theorem geoExp_mem_zeroLocus {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + m))} (hx : x ∈ zeroLocus h)
    (v : EuclideanSpace ℝ (Fin (n + m))) :
    geoExp h x v ∈ zeroLocus h :=
  geoCurve_mem_zeroLocus hx v 1

/-- At the zero tangent vector, `geoExp h x 0 = x`. -/
@[simp, grind =]
theorem geoExp_zero (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    geoExp h x 0 = x := by
  simp [geoExp_def]

/-- Relation between the geodesic curve and the exponential map: `geoCurve h x v t = exp_x(t v)`.
-/
theorem geoCurve_eq_geoExp_smul (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + m))) (t : ℝ) :
    geoCurve h x v t = geoExp h x (t • v) := by
  rw [geoExp_def, geoCurve_smul, mul_one]

/-- Distance from `x` to `geoExp h x v` is at most `‖v‖`. -/
theorem dist_geoExp_le (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + m))) :
    dist (geoExp h x v) x ≤ ‖v‖ := by
  simpa [geoExp_def] using dist_geoCurve_le h x v 1

/-- Outside `IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ v ∈ tangentSpace h x`,
`geoExp h x v` defaults to `x`. -/
theorem geoExp_eq_self_of_notMem {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x v : EuclideanSpace ℝ (Fin (n + m))}
    (H : ¬ (IsRegularZeroLocus h ∧ x ∈ zeroLocus h ∧ v ∈ tangentSpace h x)) :
    geoExp h x v = x := by
  rw [geoExp_def, geoCurve_eq_const H]

end CanonicalGeodesicAndExp

end Papers.arxiv_2504_12631
