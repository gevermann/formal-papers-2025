module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Jonsson,
   "Differential Geometry on Pointwise Affine Spaces", arXiv:2509.06748,
   https://arxiv.org/abs/2509.06748. Original paper copyright (c) 2025 Dan Jonsson,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Papers.arxiv_2509_06748.ProductRules

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Sample Applications: Gradients, Affine Geodesics, Covariant Decompositions, and Koszul
Connections

Formalization of Section 9 of Dan Jonsson, *Differential Geometry on Pointwise Affine Spaces*
(`arXiv:2509.06748`), covering the gradient, affine geodesics, decompositions of $\nabla_u
\boldsymbol{v}$ and $\triangledown_u \boldsymbol{v}$ (Lemma `\label{lem:34}`, Proposition
`\label{prop:p29}`, Corollary `\label{cor:c34}`), covector-field derivative decompositions,
the Lie derivative and torsion identity, and the Koszul connection axioms.

## Main declarations (in `Papers.arxiv_2509_06748.Affine.Pointwise`)

* `gradient_unique_of_nondegenerate`, `bilinGradient`,
  `existsUnique_gradient_of_finiteDimensional`, `hilbertGradient`,
  `existsUnique_gradient_of_hilbert`: Section 9.1 gradient uniqueness and sharp existence theorems
  (finite-dimensional nondegenerate bilinear forms with additive directional derivative, and
  general Hilbert spaces for Fréchet differentiable functions).
* `IsAffineGeodesic`, `IsAffineGeodesic.hasCompleteVecOnVecDerivAt_zero`,
  `IsAffineGeodesic.completeVecOnVecDeriv_eq_zero`,
  `isAffineGeodesic_of_hasCompleteVecOnVecDerivAt_zero`,
  `isAffineGeodesic_of_isAffineFlat_of_hasCompleteVecOnVecDerivAt_zero`: Section 9.2 affine
  geodesics, forward characterization `\ref{eq:vanDer}`, and converses.
* `NormedPointwiseAffineSpace.tendsto_transition_plainDiff_quot`,
  `NormedPointwiseAffineSpace.hasReducedVecDerivAt_add_pseudoDeriv`,
  `NormedPointwiseAffineSpace.reducedVecDeriv_eq_plainDeriv_add_pseudoDeriv`,
  `NormedPointwiseAffineSpace.hasReducedOnVecDerivAt_add_pseudoDeriv`,
  `NormedPointwiseAffineSpace.reducedOnVecDeriv_eq_plainOnVecDeriv_add_pseudoDeriv`: Section 9.3
  decompositions (Lemma `\label{lem:34}`, Proposition `\label{prop:p29}`, Corollary
  `\label{cor:c34}`) on Banach spaces, with finite-dimensional `PointwiseAffineSpace` corollaries.
* `plainDeriv_eval_of_const`, `plainDeriv_eval_of_const_eq_mixed_sub_pseudoDeriv`,
  `plainOnVecDeriv_eval_canonical_of_const`: Section 9.4 covector decompositions (`\ref{eq:p41}`
  and `\ref{eq:c42}`).
* `lieDerivOnVec`, `lieDerivOnVec_eq_reducedOnVecDeriv_sub_torsionField`,
  `torsionField_eq_reducedOnVecDeriv_sub_lieDerivOnVec`: Section 9.5 Lie derivative `\ref{eq:6542}`
  and torsion identity.
* `reducedVecDerivAlong_const`, `IsKoszulConnection`, `reducedVecDerivAlong_isKoszulConnection`,
  `reducedOnVecDerivAlong_isKoszulConnection`, `plainDerivAlong_isKoszulConnection`,
  `plainOnVecDerivAlong_isKoszulConnection`, `reducedVecDerivAlong_eq_pseudoDerivField_iff`:
  Section 9.6 constant-field evaluation, Koszul connection axioms (1)–(3), and comparison with
  $\Delta_{\boldsymbol{u}}\boldsymbol{v}$.

## Source correspondence (`arXiv:2509.06748`)

* Section 9.1 (lines 1568–1596): `gradient_unique_of_nondegenerate`, `bilinGradient`,
  `bilinGradient_spec`, `existsUnique_gradient_of_finiteDimensional`, `hilbertGradient`,
  `hilbertGradient_spec`, `existsUnique_gradient_of_hilbert`.
* Section 9.2 (`\ref{eq:vanDer}`, lines 1598–1619): `IsAffineGeodesic`,
  `IsAffineGeodesic.hasCompleteVecOnVecDerivAt_zero`,
  `IsAffineGeodesic.completeVecOnVecDeriv_eq_zero`,
  `isAffineGeodesic_of_hasCompleteVecOnVecDerivAt_zero`,
  `isAffineGeodesic_of_isAffineFlat_of_hasCompleteVecOnVecDerivAt_zero`.
* Section 9.3 (`\label{lem:34}`, `\ref{eq:p30}`,
  `\ref{eq:c31-1}`, lines 1621–1688):
  `NormedPointwiseAffineSpace.tendsto_transition_plainDiff_quot`,
  `PointwiseAffineSpace.tendsto_transition_plainDiff_quot`,
  `NormedPointwiseAffineSpace.hasReducedVecDerivAt_add_pseudoDeriv`,
  `NormedPointwiseAffineSpace.reducedVecDeriv_eq_plainDeriv_add_pseudoDeriv`,
  `PointwiseAffineSpace.reducedVecDeriv_eq_plainDeriv_add_pseudoDeriv`,
  `NormedPointwiseAffineSpace.hasReducedOnVecDerivAt_add_pseudoDeriv`,
  `NormedPointwiseAffineSpace.reducedOnVecDeriv_eq_plainOnVecDeriv_add_pseudoDeriv`,
  `PointwiseAffineSpace.reducedOnVecDeriv_eq_plainOnVecDeriv_add_pseudoDeriv`.
* Section 9.4 (`\ref{eq:cuvf}`, `\ref{eq:p41}`, `\ref{eq:c42}`, lines 1689–1733):
  `plainDeriv_eval_of_const`, `plainDeriv_eval_of_const_eq_mixed_sub_pseudoDeriv`,
  `plainOnVecDeriv_eval_canonical_of_const`.
* Section 9.5 (`\ref{eq:6542}`, lines 1735–1768): `lieDerivOnVec`,
  `lieDerivOnVec_eq_reducedOnVecDeriv_sub_torsionField`,
  `torsionField_eq_reducedOnVecDeriv_sub_lieDerivOnVec`.
* Section 9.6 (`\label{subsec:s96}`, lines 1769–1831): `reducedVecDerivAlong_const`,
  `reducedOnVecDerivAlong_const`, `IsKoszulConnection`, `reducedVecDerivAlong_isKoszulConnection`,
  `reducedOnVecDerivAlong_isKoszulConnection`, `plainDerivAlong_isKoszulConnection`,
  `plainOnVecDerivAlong_isKoszulConnection`, `reducedVecDerivAlong_eq_pseudoDerivField_iff`.

## Formalization Notes

* Section 9.1 (lines 1569–1594) asserts existence of a gradient $\nabla\phi(x)$ for arbitrary
  scalar functions $\phi$ on any vector space with a nondegenerate bilinear form; existence
  requires linearity/regularity of $u \mapsto \partial_u\phi(x)$ and finite dimensionality (or
  Fréchet differentiability on a Hilbert space).
* Section 9.4 (`\ref{eq:cuvf}`, line 1694; Proposition `\ref{eq:p41}`, lines 1703–1722) inherits
  the `\ref{eq:c40}` discrepancy, conflating $\nabla\delta_u(\varphi(\boldsymbol{v}))$ with
  $\delta_u(\varphi(\boldsymbol{v}))$.
* Section 9.6 (lines 1814–1817) states that there is only one function satisfying Koszul
  axioms (1)–(3); uniqueness fails without further conditions (such as torsion-freeness and
  metric compatibility).
* Lines 1653 and 1675 print $U \subseteq V$ as a minor typographical reversal of $V \leq U$
  (compare line 1118).
-/

@[expose] public section

namespace Papers.arxiv_2509_06748.Affine.Pointwise

open Filter
open scoped Topology RealInnerProductSpace

/-! ### Section 9.1: The gradient -/

section Gradient

/-- Uniqueness of the gradient for any nondegenerate real bilinear form `B`: at most one vector
`g : V` satisfies `B g u = plainOnVecDeriv ℝ u ϕ x` for all `u : V`. -/
theorem gradient_unique_of_nondegenerate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (ϕ : V → ℝ) (x : V)
    {g₁ g₂ : V} (h₁ : ∀ u : V, B g₁ u = plainOnVecDeriv ℝ u ϕ x)
    (h₂ : ∀ u : V, B g₂ u = plainOnVecDeriv ℝ u ϕ x) : g₁ = g₂ := by
  refine sub_eq_zero.mp (hB.1 (g₁ - g₂) fun u ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, h₁ u, h₂ u, sub_self]

/-- Gradient of `ϕ : V → ℝ` at `x` with respect to a nondegenerate bilinear form `B` on a
finite-dimensional real vector space `V`, assuming `u ↦ plainOnVecDeriv ℝ u ϕ x` is additive. -/
noncomputable def bilinGradient {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (ϕ : V → ℝ) (x : V)
    (hadd : ∀ u₁ u₂ : V, plainOnVecDeriv ℝ (u₁ + u₂) ϕ x =
      plainOnVecDeriv ℝ u₁ ϕ x + plainOnVecDeriv ℝ u₂ ϕ x) : V :=
  (B.toDual hB).symm
    { toFun := fun u ↦ plainOnVecDeriv ℝ u ϕ x
      map_add' := hadd
      map_smul' := fun c u ↦ plainOnVecDeriv_smul_left c u ϕ x }

/-- Defining property of `bilinGradient`: `B (bilinGradient B hB ϕ x hadd) u = ∂_u ϕ(x)`. -/
theorem bilinGradient_spec {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (ϕ : V → ℝ) (x : V)
    (hadd : ∀ u₁ u₂ : V, plainOnVecDeriv ℝ (u₁ + u₂) ϕ x =
      plainOnVecDeriv ℝ u₁ ϕ x + plainOnVecDeriv ℝ u₂ ϕ x) (u : V) :
    B (bilinGradient B hB ϕ x hadd) u = plainOnVecDeriv ℝ u ϕ x :=
  LinearMap.BilinForm.apply_toDual_symm_apply _ u

/-- Sharp finite-dimensional existence and uniqueness of the gradient for a nondegenerate
bilinear form `B` when `u ↦ plainOnVecDeriv ℝ u ϕ x` is additive. -/
theorem existsUnique_gradient_of_finiteDimensional {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (ϕ : V → ℝ) (x : V)
    (hadd : ∀ u₁ u₂ : V, plainOnVecDeriv ℝ (u₁ + u₂) ϕ x =
      plainOnVecDeriv ℝ u₁ ϕ x + plainOnVecDeriv ℝ u₂ ϕ x) :
    ∃! g : V, ∀ u : V, B g u = plainOnVecDeriv ℝ u ϕ x :=
  ⟨bilinGradient B hB ϕ x hadd, bilinGradient_spec B hB ϕ x hadd,
    fun y hy ↦ gradient_unique_of_nondegenerate B hB ϕ x (g₁ := y) hy
      (bilinGradient_spec B hB ϕ x hadd)⟩

/-- Gradient of `ϕ : V → ℝ` at `x` on a real Hilbert space `V` (no finite-dimensionality
hypothesis), via the Fréchet–Riesz representation of `fderiv ℝ ϕ x`. -/
noncomputable def hilbertGradient {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (ϕ : V → ℝ) (x : V) : V :=
  (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ ϕ x)

/-- Defining property of `hilbertGradient`: for a Fréchet-differentiable function `ϕ` at `x`
on a Hilbert space `V`, `⟪hilbertGradient ϕ x, u⟫ = plainOnVecDeriv ℝ u ϕ x` for all `u`. -/
theorem hilbertGradient_spec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {ϕ : V → ℝ} {x : V} (hϕ : DifferentiableAt ℝ ϕ x) (u : V) :
    ⟪hilbertGradient ϕ x, u⟫ = plainOnVecDeriv ℝ u ϕ x := by
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • u) u 0 := by
    simpa only [zero_smul, add_zero, one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x
  have hf' : HasFDerivAt ϕ (fderiv ℝ ϕ x) (x + (0 : ℝ) • u) := by
    simpa only [zero_smul, add_zero] using hϕ.hasFDerivAt
  have hcomp : HasDerivAt (fun τ : ℝ ↦ ϕ (x + τ • u)) (fderiv ℝ ϕ x u) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe] using
      hf'.comp_hasDerivAt 0 hline
  calc
    ⟪hilbertGradient ϕ x, u⟫ =
        InnerProductSpace.toDual ℝ V ((InnerProductSpace.toDual ℝ V).symm (fderiv ℝ ϕ x)) u := rfl
    _ = fderiv ℝ ϕ x u := by simp
    _ = plainOnVecDeriv ℝ u ϕ x := hcomp.deriv.symm

/-- Sharp infinite-dimensional existence and uniqueness of the gradient on a real Hilbert space
for any Fréchet-differentiable scalar function `ϕ` at `x`. -/
theorem existsUnique_gradient_of_hilbert {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {ϕ : V → ℝ} {x : V} (hϕ : DifferentiableAt ℝ ϕ x) :
    ∃! g : V, ∀ u : V, ⟪g, u⟫ = plainOnVecDeriv ℝ u ϕ x := by
  refine ⟨hilbertGradient ϕ x, hilbertGradient_spec hϕ, fun g hg ↦ ?_⟩
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [hg u, hilbertGradient_spec hϕ u]

end Gradient

/-! ### Section 9.2: Affine geodesics -/

section AffineGeodesics

/-- A reparametrized curve `γ ∘ ξ : ℝ → B` is an affine geodesic on `SB` if `ξ : ℝ → (a, b)`
is strictly monotone and `γ ∘ ξ` has constant complete point-field derivative `v` along `1` at
every `x : ℝ`. -/
def IsAffineGeodesic {V VecV B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup VecV] [Module ℝ VecV] [AddTorsor VecV B]
    (SB : PointwiseAffineSpace ℝ V VecV B) {a b : ℝ}
    (γ : Set.Ioo a b → B) (ξ : ℝ → Set.Ioo a b) : Prop :=
  StrictMono ξ ∧ ∃ v : V, ∀ x : ℝ, HasCompletePointOnVecDerivAt SB (1 : ℝ) (γ ∘ ξ) x v

theorem isAffineGeodesic_def {V VecV B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup VecV] [Module ℝ VecV] [AddTorsor VecV B]
    (SB : PointwiseAffineSpace ℝ V VecV B) {a b : ℝ}
    (γ : Set.Ioo a b → B) (ξ : ℝ → Set.Ioo a b) :
    IsAffineGeodesic SB γ ξ ↔
      StrictMono ξ ∧ ∃ v : V, ∀ x : ℝ, HasCompletePointOnVecDerivAt SB (1 : ℝ) (γ ∘ ξ) x v :=
  Iff.rfl

/-- Forward geodesic equation: if `γ ∘ ξ` is an affine geodesic on `SB`, then
`HasCompleteVecOnVecDerivAt SBV 1 (fun t ↦ completePointOnVecDeriv SB 1 (γ ∘ ξ) t) x 0` holds
for every `x : ℝ` and any `SBV : PointwiseAffineSpace ℝ V VecV' V`. -/
theorem IsAffineGeodesic.hasCompleteVecOnVecDerivAt_zero {V VecV VecV' B : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup VecV] [Module ℝ VecV] [AddTorsor VecV B]
    [AddCommGroup VecV'] [Module ℝ VecV'] [AddTorsor VecV' V]
    {SB : PointwiseAffineSpace ℝ V VecV B} {SBV : PointwiseAffineSpace ℝ V VecV' V}
    {a b : ℝ} {γ : Set.Ioo a b → B} {ξ : ℝ → Set.Ioo a b}
    (h : IsAffineGeodesic SB γ ξ) (x : ℝ) :
    HasCompleteVecOnVecDerivAt SBV (1 : ℝ)
      (fun t ↦ completePointOnVecDeriv SB (1 : ℝ) (γ ∘ ξ) t) x 0 := by
  obtain ⟨_, v, hv⟩ := h
  have hpt : ∀ t : ℝ, completePointOnVecDeriv SB (1 : ℝ) (γ ∘ ξ) t = v :=
    fun t ↦ (hv t).completePointOnVecDeriv_eq
  rw [hasCompleteVecOnVecDerivAt_iff_tendsto]
  simp [hpt]

/-- Value form of the affine geodesic equation:
$\overline{\triangledown}_1(\dot{\overline{\triangledown}}_1 \overline{\boldsymbol{\gamma}})(x)
= 0$. -/
theorem IsAffineGeodesic.completeVecOnVecDeriv_eq_zero {V VecV VecV' B : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup VecV] [Module ℝ VecV] [AddTorsor VecV B]
    [AddCommGroup VecV'] [Module ℝ VecV'] [AddTorsor VecV' V]
    {SB : PointwiseAffineSpace ℝ V VecV B} {SBV : PointwiseAffineSpace ℝ V VecV' V}
    {a b : ℝ} {γ : Set.Ioo a b → B} {ξ : ℝ → Set.Ioo a b}
    (h : IsAffineGeodesic SB γ ξ) (x : ℝ) :
    completeVecOnVecDeriv SBV (1 : ℝ)
      (fun t ↦ completePointOnVecDeriv SB (1 : ℝ) (γ ∘ ξ) t) x = 0 :=
  (h.hasCompleteVecOnVecDerivAt_zero x).completeVecOnVecDeriv_eq

/-- Converse geodesic characterization on a normed pointwise affine space `SBV` whose diagonal
evaluation `y ↦ SBV.cframe y y` is injective: if `ξ` is strictly monotone, `γ ∘ ξ` has a
complete point derivative everywhere, and its velocity `w(t) = \dot{\overline{\triangledown}}_1
(γ ∘ ξ)(t)` satisfies `HasCompleteVecOnVecDerivAt SBV.toPointwiseAffineSpace 1 w t 0` for all
`t : ℝ`, then `γ ∘ ξ` is an affine geodesic on `SB`. -/
theorem isAffineGeodesic_of_hasCompleteVecOnVecDerivAt_zero {V VecV VecV' B : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup VecV] [Module ℝ VecV] [AddTorsor VecV B]
    [NormedAddCommGroup VecV'] [NormedSpace ℝ VecV'] [AddTorsor VecV' V]
    {SB : PointwiseAffineSpace ℝ V VecV B} {SBV : NormedPointwiseAffineSpace ℝ V VecV' V}
    {a b : ℝ} {γ : Set.Ioo a b → B} {ξ : ℝ → Set.Ioo a b}
    (hξ : StrictMono ξ)
    (hγ : ∀ t : ℝ, HasCompletePointOnVecDerivAt SB (1 : ℝ) (γ ∘ ξ) t
      (completePointOnVecDeriv SB (1 : ℝ) (γ ∘ ξ) t))
    (hw : ∀ t : ℝ, HasCompleteVecOnVecDerivAt SBV.toPointwiseAffineSpace (1 : ℝ)
      (fun s ↦ completePointOnVecDeriv SB (1 : ℝ) (γ ∘ ξ) s) t 0)
    (hinj : Function.Injective (fun y : V ↦ SBV.cframe y y)) :
    IsAffineGeodesic SB γ ξ := by
  let w : ℝ → V := fun s ↦ completePointOnVecDeriv SB (1 : ℝ) (γ ∘ ξ) s
  let g : ℝ → VecV' := fun s ↦ SBV.cframe (w s) (w s)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hwt := (hasCompleteVecOnVecDerivAt_iff_hasDerivAt SBV.toPointwiseAffineSpace
      1 w t 0).mp (hw t)
    have hcomp := (SBV.cframe (w t)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hwt
    have hcomp' : HasDerivAt
        (fun τ : ℝ ↦ (SBV.cframe (w t))
          (SBV.toPointwiseAffineSpace.transition (w t) (w (t + τ • 1)) (w (t + τ • 1)) - w t))
        0 0 := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, map_zero] using hcomp
    have heq :
        (fun τ : ℝ ↦ (SBV.cframe (w t))
          (SBV.toPointwiseAffineSpace.transition (w t) (w (t + τ • 1)) (w (t + τ • 1)) - w t)) =
        fun τ : ℝ ↦ g (t + τ) - g t := by
      ext τ
      simp only [smul_eq_mul, mul_one, map_sub,
        PointwiseAffineSpace.transition_apply,
        NormedPointwiseAffineSpace.toPointwiseAffineSpace_frame_apply,
        NormedPointwiseAffineSpace.toPointwiseAffineSpace_frame_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply, g]
    rw [heq] at hcomp'
    have hshift : HasDerivAt (fun τ : ℝ ↦ g (t + τ)) 0 0 := by
      simpa [sub_add_cancel] using hcomp'.add_const (g t)
    have hlin : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have hback := hshift.scomp_of_eq t hlin (sub_self t).symm
    simpa [Function.comp_def, add_sub_cancel] using hback
  have hg_const : ∀ t : ℝ, g t = g 0 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  refine ⟨hξ, w 0, fun t ↦ ?_⟩
  have hwt : w t = w 0 := hinj (hg_const t)
  rw [← hwt]
  exact hγ t

/-- Converse geodesic characterization when `SBV` is affine flat (holds without norming `VecV` or
`VecV'`). -/
theorem isAffineGeodesic_of_isAffineFlat_of_hasCompleteVecOnVecDerivAt_zero {V VecV VecV' B : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup VecV] [Module ℝ VecV] [AddTorsor VecV B]
    [AddCommGroup VecV'] [Module ℝ VecV'] [AddTorsor VecV' V]
    {SB : PointwiseAffineSpace ℝ V VecV B} {SBV : PointwiseAffineSpace ℝ V VecV' V}
    (hflat : SBV.IsAffineFlat) {a b : ℝ} {γ : Set.Ioo a b → B} {ξ : ℝ → Set.Ioo a b}
    (hξ : StrictMono ξ)
    (hγ : ∀ t : ℝ, HasCompletePointOnVecDerivAt SB (1 : ℝ) (γ ∘ ξ) t
      (completePointOnVecDeriv SB (1 : ℝ) (γ ∘ ξ) t))
    (hw : ∀ t : ℝ, HasCompleteVecOnVecDerivAt SBV (1 : ℝ)
      (fun s ↦ completePointOnVecDeriv SB (1 : ℝ) (γ ∘ ξ) s) t 0) :
    IsAffineGeodesic SB γ ξ := by
  let w : ℝ → V := fun s ↦ completePointOnVecDeriv SB (1 : ℝ) (γ ∘ ξ) s
  have hw_deriv : ∀ t : ℝ, HasDerivAt w 0 t := by
    intro t
    have hwt := (hasCompleteVecOnVecDerivAt_iff_hasDerivAt SBV 1 w t 0).mp (hw t)
    have heq : (fun τ : ℝ ↦ SBV.transition (w t) (w (t + τ • 1)) (w (t + τ • 1)) - w t) =
        fun τ : ℝ ↦ w (t + τ) - w t := by
      ext τ
      simp only [smul_eq_mul, mul_one, PointwiseAffineSpace.transition_apply,
        hflat (w (t + τ)) (w t), LinearEquiv.symm_apply_apply]
    rw [heq] at hwt
    have hshift : HasDerivAt (fun τ : ℝ ↦ w (t + τ)) 0 0 := by
      simpa [sub_add_cancel] using hwt.add_const (w t)
    have hlin : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have hback := hshift.scomp_of_eq t hlin (sub_self t).symm
    simpa [Function.comp_def, add_sub_cancel] using hback
  have hw_const : ∀ t : ℝ, w t = w 0 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv s).differentiableAt)
      (fun s ↦ (hw_deriv s).deriv) t 0
  refine ⟨hξ, w 0, fun t ↦ ?_⟩
  rw [← hw_const t]
  exact hγ t

end AffineGeodesics

/-! ### Section 9.3: Decomposition of $\nabla_u \boldsymbol{v}$ and $\triangledown_u \boldsymbol{v}$
-/

section ReducedDerivDecomposition

namespace NormedPointwiseAffineSpace

variable {K U VecU A : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup U] [NormedSpace K U] [CompleteSpace U]
  [NormedAddCommGroup VecU] [NormedSpace K VecU] [AddTorsor VecU A]

/-- Parallel transport of plain difference quotients on a Banach space `U`: if
`SA.dissociation (τ • u) w p → 0` for every `w : U` and `vField` has plain derivative `dv` along
`u` at `p`, then `τ ↦ p⁻¹ ∘ (p + \overline{τu}) (τ⁻¹ • (vField (p + \overline{τu}) - vField p))`
tends to `dv` along `𝓝[≠] 0`. -/
theorem tendsto_transition_plainDiff_quot (SA : NormedPointwiseAffineSpace K U VecU A)
    {u : U} {vField : A → U} {p : A} {dv : U}
    (hpt : ∀ w : U, Tendsto (fun τ : K ↦ SA.toPointwiseAffineSpace.dissociation (τ • u) w p)
      (𝓝[≠] 0) (𝓝 0))
    (hv : HasPlainDerivAt SA.toPointwiseAffineSpace u vField p dv) :
    Tendsto
      (fun τ : K ↦ SA.toPointwiseAffineSpace.transition p
        (SA.toPointwiseAffineSpace.step p (τ • u))
        (τ⁻¹ • (vField (SA.toPointwiseAffineSpace.step p (τ • u)) - vField p)))
      (𝓝[≠] 0) (𝓝 dv) := by
  obtain ⟨C, hC⟩ := SA.eventually_norm_ctransition_step_le hpt
  have h1 : Tendsto
      (fun τ : K ↦ (SA.ctransition p (SA.toPointwiseAffineSpace.step p (τ • u)) : U →L[K] U)
        (τ⁻¹ • (vField (SA.toPointwiseAffineSpace.step p (τ • u)) - vField p) - dv))
      (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hv0 : Tendsto
        (fun τ : K ↦
          τ⁻¹ • (vField (SA.toPointwiseAffineSpace.step p (τ • u)) - vField p) - dv)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa [sub_self] using hv.sub_const dv
    have hC_pos : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hv_small : ∀ᶠ τ : K in 𝓝[≠] 0,
        ‖τ⁻¹ • (vField (SA.toPointwiseAffineSpace.step p (τ • u)) - vField p) - dv‖ <
          ε / max C 1 := by
      simpa [dist_zero_right] using (Metric.tendsto_nhds.mp hv0) (ε / max C 1) (div_pos hε hC_pos)
    filter_upwards [hC, hv_small] with τ hτC hτv
    rw [dist_zero_right]
    calc
      ‖(SA.ctransition p (SA.toPointwiseAffineSpace.step p (τ • u)) : U →L[K] U)
          (τ⁻¹ • (vField (SA.toPointwiseAffineSpace.step p (τ • u)) - vField p) - dv)‖
          ≤ ‖(SA.ctransition p (SA.toPointwiseAffineSpace.step p (τ • u)) : U →L[K] U)‖ *
              ‖τ⁻¹ • (vField (SA.toPointwiseAffineSpace.step p (τ • u)) - vField p) - dv‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (max C 1) *
            ‖τ⁻¹ • (vField (SA.toPointwiseAffineSpace.step p (τ • u)) - vField p) - dv‖ :=
            mul_le_mul_of_nonneg_right (hτC.trans (le_max_left C 1)) (norm_nonneg _)
      _ < (max C 1) * (ε / max C 1) := by gcongr
      _ = ε := mul_div_cancel₀ _ (ne_of_gt hC_pos)
  have h2 : Tendsto
      (fun τ : K ↦ SA.toPointwiseAffineSpace.transition p
        (SA.toPointwiseAffineSpace.step p (τ • u)) dv)
      (𝓝[≠] 0) (𝓝 dv) := by
    simpa [PointwiseAffineSpace.dissociation_eq_transition_sub] using (hpt dv).add_const dv
  have hsum := h1.add h2
  simp only [zero_add] at hsum
  refine hsum.congr' (Eventually.of_forall fun τ ↦ ?_)
  simp [NormedPointwiseAffineSpace.ctransition_apply, map_sub]

/-- Decomposition of `HasReducedVecDerivAt` on a Banach space `U`: if
`SA.dissociation (τ • u) w p → 0` for all `w : U`, `HasPseudoDerivAt u (vField p) p dΔ`, and
`HasPlainDerivAt u vField p dv`, then `HasReducedVecDerivAt u vField p (dv + dΔ)`. -/
theorem hasReducedVecDerivAt_add_pseudoDeriv (SA : NormedPointwiseAffineSpace K U VecU A)
    {u : U} {vField : A → U} {p : A} {dv dΔ : U}
    (hpt : ∀ w : U, Tendsto (fun τ : K ↦ SA.toPointwiseAffineSpace.dissociation (τ • u) w p)
      (𝓝[≠] 0) (𝓝 0))
    (hv : HasPlainDerivAt SA.toPointwiseAffineSpace u vField p dv)
    (hΔ : SA.toPointwiseAffineSpace.HasPseudoDerivAt u (vField p) p dΔ) :
    HasReducedVecDerivAt SA.toPointwiseAffineSpace u vField p (dv + dΔ) := by
  have hq := SA.tendsto_transition_plainDiff_quot hpt hv
  have hsum := hq.add hΔ
  refine hsum.congr' (Eventually.of_forall fun τ ↦ ?_)
  simp only [reducedVecDiff_def, PointwiseAffineSpace.dissociation_eq_transition_sub, map_smul,
    map_sub, smul_sub]
  abel

/-- Decomposition of reduced vector-field derivatives on a Banach space `U`:
$\nabla_u \boldsymbol{v}(p) = \delta_u \boldsymbol{v}(p) + \Delta_u \boldsymbol{v}(p)$. -/
theorem reducedVecDeriv_eq_plainDeriv_add_pseudoDeriv
    (SA : NormedPointwiseAffineSpace K U VecU A) {u : U} {vField : A → U} {p : A}
    (hpt : ∀ w : U, Tendsto (fun τ : K ↦ SA.toPointwiseAffineSpace.dissociation (τ • u) w p)
      (𝓝[≠] 0) (𝓝 0))
    (hv : ∃ dv : U, HasPlainDerivAt SA.toPointwiseAffineSpace u vField p dv)
    (hΔ : ∃ dΔ : U, SA.toPointwiseAffineSpace.HasPseudoDerivAt u (vField p) p dΔ) :
    reducedVecDeriv SA.toPointwiseAffineSpace u vField p =
      plainDeriv SA.toPointwiseAffineSpace u vField p +
        SA.toPointwiseAffineSpace.pseudoDeriv u (vField p) p := by
  obtain ⟨dv, hdv⟩ := hv
  obtain ⟨dΔ, hdΔ⟩ := hΔ
  rw [hdv.plainDeriv_eq, hdΔ.pseudoDeriv_eq,
    (SA.hasReducedVecDerivAt_add_pseudoDeriv hpt hdv hdΔ).reducedVecDeriv_eq]

/-- Differentiable-space specialization of `reducedVecDeriv_eq_plainDeriv_add_pseudoDeriv` on a
Banach space `U`. -/
theorem IsDifferentiable.reducedVecDeriv_eq_plainDeriv_add_pseudoDeriv
    {SA : NormedPointwiseAffineSpace K U VecU A}
    (hSA : SA.toPointwiseAffineSpace.IsDifferentiable) {u : U} {vField : A → U} {p : A}
    (hv : ∃ dv : U, HasPlainDerivAt SA.toPointwiseAffineSpace u vField p dv) :
    reducedVecDeriv SA.toPointwiseAffineSpace u vField p =
      plainDeriv SA.toPointwiseAffineSpace u vField p +
        SA.toPointwiseAffineSpace.pseudoDeriv u (vField p) p :=
  SA.reducedVecDeriv_eq_plainDeriv_add_pseudoDeriv
    (fun w ↦ (hSA.hasPseudoDerivAt u w p).tendsto_dissociation_zero_within) hv
    (hSA.1 p u (vField p))

end NormedPointwiseAffineSpace

namespace NormedPointwiseAffineSpace

variable {K U VecU : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup U] [NormedSpace K U] [CompleteSpace U]
  [NormedAddCommGroup VecU] [NormedSpace K VecU] [AddTorsor VecU U]

/-- Decomposition of `HasReducedOnVecDerivAt` on a Banach space `U`. -/
theorem hasReducedOnVecDerivAt_add_pseudoDeriv (SA : NormedPointwiseAffineSpace K U VecU U)
    {u : U} {vField : U → U} {x : U} {dv dΔ : U}
    (hpt : ∀ w : U, Tendsto (fun τ : K ↦ SA.toPointwiseAffineSpace.dissociation (τ • u) w x)
      (𝓝[≠] 0) (𝓝 0))
    (hv : HasPlainOnVecDerivAt K u vField x dv)
    (hΔ : SA.toPointwiseAffineSpace.HasPseudoDerivAt u (vField x) x dΔ) :
    HasReducedOnVecDerivAt SA.toPointwiseAffineSpace u vField x (dv + dΔ) := by
  obtain ⟨C, hC⟩ := SA.eventually_norm_ctransition_step_le hpt
  have h1 : Tendsto
      (fun τ : K ↦ (SA.ctransition x (SA.toPointwiseAffineSpace.step x (τ • u)) : U →L[K] U)
        (τ⁻¹ • (vField (x + τ • u) - vField x) - dv))
      (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hv0 : Tendsto (fun τ : K ↦ τ⁻¹ • (vField (x + τ • u) - vField x) - dv)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa [sub_self] using hv.sub_const dv
    have hC_pos : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hv_small : ∀ᶠ τ : K in 𝓝[≠] 0,
        ‖τ⁻¹ • (vField (x + τ • u) - vField x) - dv‖ < ε / max C 1 := by
      simpa [dist_zero_right] using (Metric.tendsto_nhds.mp hv0) (ε / max C 1) (div_pos hε hC_pos)
    filter_upwards [hC, hv_small] with τ hτC hτv
    rw [dist_zero_right]
    calc
      ‖(SA.ctransition x (SA.toPointwiseAffineSpace.step x (τ • u)) : U →L[K] U)
          (τ⁻¹ • (vField (x + τ • u) - vField x) - dv)‖
          ≤ ‖(SA.ctransition x (SA.toPointwiseAffineSpace.step x (τ • u)) : U →L[K] U)‖ *
              ‖τ⁻¹ • (vField (x + τ • u) - vField x) - dv‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (max C 1) * ‖τ⁻¹ • (vField (x + τ • u) - vField x) - dv‖ :=
            mul_le_mul_of_nonneg_right (hτC.trans (le_max_left C 1)) (norm_nonneg _)
      _ < (max C 1) * (ε / max C 1) := by gcongr
      _ = ε := mul_div_cancel₀ _ (ne_of_gt hC_pos)
  have h2 : Tendsto
      (fun τ : K ↦ SA.toPointwiseAffineSpace.transition x
        (SA.toPointwiseAffineSpace.step x (τ • u)) dv)
      (𝓝[≠] 0) (𝓝 dv) := by
    simpa [PointwiseAffineSpace.dissociation_eq_transition_sub] using (hpt dv).add_const dv
  have hq : Tendsto
      (fun τ : K ↦ SA.toPointwiseAffineSpace.transition x
        (SA.toPointwiseAffineSpace.step x (τ • u)) (τ⁻¹ • (vField (x + τ • u) - vField x)))
      (𝓝[≠] 0) (𝓝 dv) := by
    have hsum := h1.add h2
    simp only [zero_add] at hsum
    refine hsum.congr' (Eventually.of_forall fun τ ↦ ?_)
    simp [NormedPointwiseAffineSpace.ctransition_apply, map_sub]
  have hsum := hq.add hΔ
  refine hsum.congr' (Eventually.of_forall fun τ ↦ ?_)
  simp only [onVecReducedDiff_def, PointwiseAffineSpace.dissociation_eq_transition_sub, map_smul,
    map_sub, smul_sub]
  abel

/-- Decomposition of reduced on-vector derivatives on a Banach space `U`:
$\triangledown_u \boldsymbol{v}(x) = \partial_u \boldsymbol{v}(x) + \Delta_u \boldsymbol{v}(x)$.
-/
theorem reducedOnVecDeriv_eq_plainOnVecDeriv_add_pseudoDeriv
    (SA : NormedPointwiseAffineSpace K U VecU U) {u : U} {vField : U → U} {x : U}
    (hpt : ∀ w : U, Tendsto (fun τ : K ↦ SA.toPointwiseAffineSpace.dissociation (τ • u) w x)
      (𝓝[≠] 0) (𝓝 0))
    (hv : ∃ dv : U, HasPlainOnVecDerivAt K u vField x dv)
    (hΔ : ∃ dΔ : U, SA.toPointwiseAffineSpace.HasPseudoDerivAt u (vField x) x dΔ) :
    reducedOnVecDeriv SA.toPointwiseAffineSpace u vField x =
      plainOnVecDeriv K u vField x + SA.toPointwiseAffineSpace.pseudoDeriv u (vField x) x := by
  obtain ⟨dv, hdv⟩ := hv
  obtain ⟨dΔ, hdΔ⟩ := hΔ
  rw [hdv.plainOnVecDeriv_eq, hdΔ.pseudoDeriv_eq,
    (SA.hasReducedOnVecDerivAt_add_pseudoDeriv hpt hdv hdΔ).reducedOnVecDeriv_eq]

end NormedPointwiseAffineSpace

namespace PointwiseAffineSpace

variable {K U VecU A : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [NormedAddCommGroup U] [NormedSpace K U] [FiniteDimensional K U]
  [NormedAddCommGroup VecU] [NormedSpace K VecU] [FiniteDimensional K VecU]

/-- Finite-dimensional parallel transport of plain difference quotients via `SA.toNormed`. -/
theorem tendsto_transition_plainDiff_quot [AddTorsor VecU A] (SA : PointwiseAffineSpace K U VecU A)
    {u : U} {vField : A → U} {p : A} {dv : U}
    (hpt : ∀ w : U, Tendsto (fun τ : K ↦ SA.dissociation (τ • u) w p) (𝓝[≠] 0) (𝓝 0))
    (hv : HasPlainDerivAt SA u vField p dv) :
    Tendsto
      (fun τ : K ↦ SA.transition p (SA.step p (τ • u))
        (τ⁻¹ • (vField (SA.step p (τ • u)) - vField p)))
      (𝓝[≠] 0) (𝓝 dv) := by
  have : CompleteSpace U := FiniteDimensional.completeSpace K U
  exact SA.toNormed.tendsto_transition_plainDiff_quot hpt hv

/-- Finite-dimensional decomposition of `reducedVecDeriv` into `plainDeriv` plus `pseudoDeriv`.
-/
theorem reducedVecDeriv_eq_plainDeriv_add_pseudoDeriv [AddTorsor VecU A]
    (SA : PointwiseAffineSpace K U VecU A) {u : U} {vField : A → U} {p : A}
    (hpt : ∀ w : U, Tendsto (fun τ : K ↦ SA.dissociation (τ • u) w p) (𝓝[≠] 0) (𝓝 0))
    (hv : ∃ dv : U, HasPlainDerivAt SA u vField p dv)
    (hΔ : ∃ dΔ : U, SA.HasPseudoDerivAt u (vField p) p dΔ) :
    reducedVecDeriv SA u vField p = plainDeriv SA u vField p + SA.pseudoDeriv u (vField p) p := by
  have : CompleteSpace U := FiniteDimensional.completeSpace K U
  exact SA.toNormed.reducedVecDeriv_eq_plainDeriv_add_pseudoDeriv hpt hv hΔ

/-- Finite-dimensional decomposition of `reducedOnVecDeriv` into `plainOnVecDeriv` plus
`pseudoDeriv`. -/
theorem reducedOnVecDeriv_eq_plainOnVecDeriv_add_pseudoDeriv [AddTorsor VecU U]
    (SA : PointwiseAffineSpace K U VecU U) {u : U} {vField : U → U} {x : U}
    (hpt : ∀ w : U, Tendsto (fun τ : K ↦ SA.dissociation (τ • u) w x) (𝓝[≠] 0) (𝓝 0))
    (hv : ∃ dv : U, HasPlainOnVecDerivAt K u vField x dv)
    (hΔ : ∃ dΔ : U, SA.HasPseudoDerivAt u (vField x) x dΔ) :
    reducedOnVecDeriv SA u vField x =
      plainOnVecDeriv K u vField x + SA.pseudoDeriv u (vField x) x := by
  have : CompleteSpace U := FiniteDimensional.completeSpace K U
  exact SA.toNormed.reducedOnVecDeriv_eq_plainOnVecDeriv_add_pseudoDeriv hpt hv hΔ

end PointwiseAffineSpace

end ReducedDerivDecomposition

/-! ### Section 9.4: Decomposition of derivatives of covector fields -/

section CovectorDecomposition

section AlgebraicCovector

variable {K U VecU A : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup U] [NormedSpace K U] [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU A]

/-- Literal covector identity for a constant vector field `fun _ ↦ v`: since `δ_u v = 0`,
`(δ_u φ(p)) v = δ_u (q ↦ φ q v) p`. -/
theorem plainDeriv_eval_of_const (SA : PointwiseAffineSpace K U VecU A)
    {u : U} {φ : A → StrongDual K U} {v : U} {p : A}
    (hφ : ∃ dφ : StrongDual K U, HasPlainDerivAt SA u φ p dφ) :
    (plainDeriv SA u φ p) v = plainDeriv SA u (fun q ↦ φ q v) p := by
  have h := plainDeriv_eval_bilin SA hφ ⟨0, hasPlainDerivAt_const SA u v p⟩
  simpa using h.symm

/-- On the canonical flat space `PointwiseAffineSpace.canonical K U`, for a constant vector field
`fun _ ↦ v`, `(∂_u φ(x)) v = ∂_u (y ↦ φ y v) x - φ(x)(Δ_u v(x))`. -/
theorem plainOnVecDeriv_eval_canonical_of_const {u : U} {φ : U → StrongDual K U} {v x : U}
    (hφ : ∃ dφ : StrongDual K U, HasPlainOnVecDerivAt K u φ x dφ) :
    (plainOnVecDeriv K u φ x) v =
      plainOnVecDeriv K u (fun y ↦ φ y v) x -
        (φ x) ((PointwiseAffineSpace.canonical K U).pseudoDeriv u v x) := by
  have h := plainOnVecDeriv_eval_bilin hφ ⟨0, hasPlainOnVecDerivAt_const u v x⟩
  simp only [plainOnVecDeriv_const, map_zero, zero_add] at h
  simp only [PointwiseAffineSpace.pseudoDeriv_canonical, map_zero, sub_zero, h]

end AlgebraicCovector

section NormedCovector

variable {K U VecU A : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup U] [NormedSpace K U] [CompleteSpace U]
  [NormedAddCommGroup VecU] [NormedSpace K VecU] [AddTorsor VecU A]

/-- Curved covector-pairing decomposition on a Banach space `U`: for a constant vector field
`fun _ ↦ v`, `(δ_u φ(p)) v = ∇δ_u (φ(v))(p) - φ(p)(Δ_u v(p))`. -/
theorem plainDeriv_eval_of_const_eq_mixed_sub_pseudoDeriv
    (SA : NormedPointwiseAffineSpace K U VecU A)
    {u : U} {φ : A → StrongDual K U} {v : U} {p : A}
    (hpt : ∀ w : U, Tendsto (fun τ : K ↦ SA.toPointwiseAffineSpace.dissociation (τ • u) w p)
      (𝓝[≠] 0) (𝓝 0))
    (hφ : ∃ dφ : StrongDual K U, HasPlainDerivAt SA.toPointwiseAffineSpace u φ p dφ)
    (hΔ : ∃ dΔ : U, SA.toPointwiseAffineSpace.HasPseudoDerivAt u v p dΔ) :
    (plainDeriv SA.toPointwiseAffineSpace u φ p) v =
      mixedReducedPlainDeriv SA.toPointwiseAffineSpace
          (ContinuousLinearMap.apply K (E' := U) K).flip u φ (fun _ ↦ v) p -
        (φ p) (SA.toPointwiseAffineSpace.pseudoDeriv u v p) := by
  obtain ⟨dΔ, hdΔ⟩ := hΔ
  have hv_red : HasReducedVecDerivAt SA.toPointwiseAffineSpace u (fun _ ↦ v) p (0 + dΔ) :=
    SA.hasReducedVecDerivAt_add_pseudoDeriv hpt
      (hasPlainDerivAt_const SA.toPointwiseAffineSpace u v p) hdΔ
  rw [zero_add] at hv_red
  have hmix := mixedReducedPlainDeriv_eval SA.toPointwiseAffineSpace hφ ⟨dΔ, hv_red⟩
  rw [hv_red.reducedVecDeriv_eq, ← hdΔ.pseudoDeriv_eq] at hmix
  exact eq_sub_of_add_eq' hmix.symm

end NormedCovector

end CovectorDecomposition

/-! ### Section 9.5: The Lie derivative $\mathcal{L}_{\boldsymbol{u}}\boldsymbol{v}$ and torsion
revisited -/

section LieDerivativeAndTorsion

/-- The Lie derivative $\mathcal{L}_{\boldsymbol{u}}\boldsymbol{v}(x) :=
\partial_{\boldsymbol{u}}\boldsymbol{v}(x) - \partial_{\boldsymbol{v}}\boldsymbol{u}(x)$
on a normed vector space `U`. -/
noncomputable def lieDerivOnVec (K : Type*) [NontriviallyNormedField K]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace K U]
    (uField vField : U → U) (x : U) : U :=
  plainOnVecDerivAlong K uField vField x - plainOnVecDerivAlong K vField uField x

section
variable {K U VecU : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup U] [NormedSpace K U]

theorem lieDerivOnVec_def (uField vField : U → U) (x : U) :
    lieDerivOnVec K uField vField x =
      plainOnVecDerivAlong K uField vField x - plainOnVecDerivAlong K vField uField x := rfl

theorem lieDerivOnVec_swap (uField vField : U → U) (x : U) :
    lieDerivOnVec K vField uField x = -lieDerivOnVec K uField vField x := by
  rw [lieDerivOnVec_def, lieDerivOnVec_def, neg_sub]

/-- Relation between the Lie derivative, reduced on-vector derivatives, and infinitesimal torsion
on a Banach space `U`: $\mathcal{L}_{\boldsymbol{u}}\boldsymbol{v}(x) =
\triangledown_{\boldsymbol{u}}\boldsymbol{v}(x) -
\triangledown_{\boldsymbol{v}}\boldsymbol{u}(x) - T_{\boldsymbol{u}\boldsymbol{v}}(x)$. -/
theorem lieDerivOnVec_eq_reducedOnVecDeriv_sub_torsionField [CompleteSpace U]
    [NormedAddCommGroup VecU] [NormedSpace K VecU] [AddTorsor VecU U]
    (SA : NormedPointwiseAffineSpace K U VecU U) (uField vField : U → U) (x : U)
    (hpt_u : ∀ w : U, Tendsto (fun τ : K ↦
      SA.toPointwiseAffineSpace.dissociation (τ • uField x) w x) (𝓝[≠] 0) (𝓝 0))
    (hpt_v : ∀ w : U, Tendsto (fun τ : K ↦
      SA.toPointwiseAffineSpace.dissociation (τ • vField x) w x) (𝓝[≠] 0) (𝓝 0))
    (huv : ∃ d : U, HasPlainOnVecDerivAt K (uField x) vField x d)
    (hvu : ∃ d : U, HasPlainOnVecDerivAt K (vField x) uField x d)
    (hΔu : ∃ d : U, SA.toPointwiseAffineSpace.HasPseudoDerivAt (uField x) (vField x) x d)
    (hΔv : ∃ d : U, SA.toPointwiseAffineSpace.HasPseudoDerivAt (vField x) (uField x) x d) :
    lieDerivOnVec K uField vField x =
      reducedOnVecDerivAlong SA.toPointwiseAffineSpace uField vField x -
        reducedOnVecDerivAlong SA.toPointwiseAffineSpace vField uField x -
          SA.toPointwiseAffineSpace.torsionField uField vField x := by
  have hu := SA.reducedOnVecDeriv_eq_plainOnVecDeriv_add_pseudoDeriv hpt_u huv hΔu
  have hv := SA.reducedOnVecDeriv_eq_plainOnVecDeriv_add_pseudoDeriv hpt_v hvu hΔv
  rw [lieDerivOnVec_def, plainOnVecDerivAlong_def, plainOnVecDerivAlong_def,
    reducedOnVecDerivAlong_def, reducedOnVecDerivAlong_def,
    PointwiseAffineSpace.torsionField_def, PointwiseAffineSpace.infinitesimalTorsion_def, hu, hv]
  abel

/-- Torsion recovered from reduced covariant derivatives and the Lie derivative on a Banach
space `U`: $T_{\boldsymbol{u}\boldsymbol{v}}(x) =
\triangledown_{\boldsymbol{u}}\boldsymbol{v}(x) -
\triangledown_{\boldsymbol{v}}\boldsymbol{u}(x) - \mathcal{L}_{\boldsymbol{u}}\boldsymbol{v}(x)$.
-/
theorem torsionField_eq_reducedOnVecDeriv_sub_lieDerivOnVec [CompleteSpace U]
    [NormedAddCommGroup VecU] [NormedSpace K VecU] [AddTorsor VecU U]
    (SA : NormedPointwiseAffineSpace K U VecU U) (uField vField : U → U) (x : U)
    (hpt_u : ∀ w : U, Tendsto (fun τ : K ↦
      SA.toPointwiseAffineSpace.dissociation (τ • uField x) w x) (𝓝[≠] 0) (𝓝 0))
    (hpt_v : ∀ w : U, Tendsto (fun τ : K ↦
      SA.toPointwiseAffineSpace.dissociation (τ • vField x) w x) (𝓝[≠] 0) (𝓝 0))
    (huv : ∃ d : U, HasPlainOnVecDerivAt K (uField x) vField x d)
    (hvu : ∃ d : U, HasPlainOnVecDerivAt K (vField x) uField x d)
    (hΔu : ∃ d : U, SA.toPointwiseAffineSpace.HasPseudoDerivAt (uField x) (vField x) x d)
    (hΔv : ∃ d : U, SA.toPointwiseAffineSpace.HasPseudoDerivAt (vField x) (uField x) x d) :
    SA.toPointwiseAffineSpace.torsionField uField vField x =
      reducedOnVecDerivAlong SA.toPointwiseAffineSpace uField vField x -
        reducedOnVecDerivAlong SA.toPointwiseAffineSpace vField uField x -
          lieDerivOnVec K uField vField x := by
  rw [lieDerivOnVec_eq_reducedOnVecDeriv_sub_torsionField SA uField vField x
    hpt_u hpt_v huv hvu hΔu hΔv]
  abel

end

end LieDerivativeAndTorsion

/-! ### Section 9.6: The Koszul connection and pseudo-derivatives -/

section KoszulConnection

/-- The Koszul connection axioms (1)–(3) for a directional derivative operator
`conn : (A → U) → (A → U) → (A → U)` paired with a scalar directional derivative
`δ : (A → U) → FieldOn A K → FieldOn A K`, restricted to regular scalar fields `RegK` and
regular vector fields `RegV`. -/
def IsKoszulConnection {K U A : Type*} [Field K] [AddCommGroup U] [Module K U]
    (conn : (A → U) → (A → U) → (A → U)) (δ : (A → U) → FieldOn A K → FieldOn A K)
    (RegK : FieldOn A K → Prop) (RegV : (A → U) → Prop) : Prop :=
  (∀ (ϕ : FieldOn A K) (u₁ u₂ vField : A → U), RegV vField →
    conn (ϕ • u₁ + u₂) vField = ϕ • conn u₁ vField + conn u₂ vField) ∧
  (∀ (c : K) (uField v₁ v₂ : A → U), RegV v₁ → RegV v₂ →
    conn uField (c • v₁ + v₂) = c • conn uField v₁ + conn uField v₂) ∧
  (∀ (ϕ : FieldOn A K) (vField : A → U), RegK ϕ → RegV vField →
    ∀ uField : A → U, conn uField (ϕ • vField) = ϕ • conn uField vField + δ uField ϕ • vField)

theorem isKoszulConnection_def {K U A : Type*} [Field K] [AddCommGroup U] [Module K U]
    (conn : (A → U) → (A → U) → (A → U)) (δ : (A → U) → FieldOn A K → FieldOn A K)
    (RegK : FieldOn A K → Prop) (RegV : (A → U) → Prop) :
    IsKoszulConnection conn δ RegK RegV ↔
      (∀ (ϕ : FieldOn A K) (u₁ u₂ vField : A → U), RegV vField →
        conn (ϕ • u₁ + u₂) vField = ϕ • conn u₁ vField + conn u₂ vField) ∧
      (∀ (c : K) (uField v₁ v₂ : A → U), RegV v₁ → RegV v₂ →
        conn uField (c • v₁ + v₂) = c • conn uField v₁ + conn uField v₂) ∧
      (∀ (ϕ : FieldOn A K) (vField : A → U), RegK ϕ → RegV vField →
        ∀ uField : A → U,
          conn uField (ϕ • vField) = ϕ • conn uField vField + δ uField ϕ • vField) := Iff.rfl

section
variable {K U VecU A : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup U] [NormedSpace K U]

/-- Constant vector-field evaluation of `reducedVecDerivAlong` on a Banach space `U`:
$\nabla_{\boldsymbol{u}} v(p) = \Delta_{\boldsymbol{u}} v(p)$ (covering basis fields
$\nabla_{\boldsymbol{e}_i}\boldsymbol{e}_j(x) = \Delta_{\boldsymbol{e}_i}\boldsymbol{e}_j(x)$).
-/
theorem reducedVecDerivAlong_const [CompleteSpace U]
    [NormedAddCommGroup VecU] [NormedSpace K VecU] [AddTorsor VecU A]
    (SA : NormedPointwiseAffineSpace K U VecU A) (uField : A → U) (v : U) (p : A)
    (hpt : ∀ w : U, Tendsto (fun τ : K ↦
      SA.toPointwiseAffineSpace.dissociation (τ • uField p) w p) (𝓝[≠] 0) (𝓝 0))
    (hΔ : ∃ dΔ : U, SA.toPointwiseAffineSpace.HasPseudoDerivAt (uField p) v p dΔ) :
    reducedVecDerivAlong SA.toPointwiseAffineSpace uField (fun _ ↦ v) p =
      SA.toPointwiseAffineSpace.pseudoDeriv (uField p) v p := by
  rw [reducedVecDerivAlong_def,
    SA.reducedVecDeriv_eq_plainDeriv_add_pseudoDeriv hpt
      ⟨0, hasPlainDerivAt_const SA.toPointwiseAffineSpace (uField p) v p⟩ hΔ,
    plainDeriv_const, zero_add]

/-- Constant vector-field evaluation of `reducedOnVecDerivAlong` on a Banach space `U`:
$\triangledown_{\boldsymbol{u}} v(x) = \Delta_{\boldsymbol{u}} v(x)$. -/
theorem reducedOnVecDerivAlong_const [CompleteSpace U]
    [NormedAddCommGroup VecU] [NormedSpace K VecU] [AddTorsor VecU U]
    (SA : NormedPointwiseAffineSpace K U VecU U) (uField : U → U) (v x : U)
    (hpt : ∀ w : U, Tendsto (fun τ : K ↦
      SA.toPointwiseAffineSpace.dissociation (τ • uField x) w x) (𝓝[≠] 0) (𝓝 0))
    (hΔ : ∃ dΔ : U, SA.toPointwiseAffineSpace.HasPseudoDerivAt (uField x) v x dΔ) :
    reducedOnVecDerivAlong SA.toPointwiseAffineSpace uField (fun _ ↦ v) x =
      SA.toPointwiseAffineSpace.pseudoDeriv (uField x) v x := by
  rw [reducedOnVecDerivAlong_def,
    SA.reducedOnVecDeriv_eq_plainOnVecDeriv_add_pseudoDeriv hpt
      ⟨0, hasPlainOnVecDerivAt_const (uField x) v x⟩ hΔ,
    plainOnVecDeriv_const, zero_add]

/-- `reducedVecDerivAlong SA` satisfies the Koszul connection axioms (1)–(3) on all directionally
differentiable vector fields (additive in `u`) and scalar fields. -/
theorem reducedVecDerivAlong_isKoszulConnection [AddCommGroup VecU] [Module K VecU]
    [AddTorsor VecU A] (SA : PointwiseAffineSpace K U VecU A) :
    IsKoszulConnection (reducedVecDerivAlong SA) (plainDerivAlong SA)
      (fun ϕ ↦ ∀ (p : A) (u : U), ∃ d : K, HasPlainDerivAt SA u ϕ p d)
      (fun vField ↦ (∀ (p : A) (u : U), ∃ d : U, HasReducedVecDerivAt SA u vField p d) ∧
        (∀ (p : A) (u₁ u₂ : U), reducedVecDeriv SA (u₁ + u₂) vField p =
          reducedVecDeriv SA u₁ vField p + reducedVecDeriv SA u₂ vField p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ϕ u₁ u₂ vField ⟨_, hadd⟩
    ext p
    exact reducedVecDerivAlong_linear_left SA vField p (hadd p) ϕ u₁ u₂
  · intro c uField v₁ v₂ ⟨hv₁, _⟩ ⟨hv₂, _⟩
    ext p
    exact reducedVecDerivAlong_linear_right SA uField c v₁ v₂ p
      (hv₁ p (uField p)).choose_spec.differentiableAt
      (hv₂ p (uField p)).choose_spec.differentiableAt
  · intro ϕ vField hϕ ⟨hv, _⟩ uField
    ext p
    exact (reducedVecDeriv_smul_field (hϕ p (uField p)) (hv p (uField p))).2

/-- `reducedOnVecDerivAlong SA` satisfies the Koszul connection axioms (1)–(3). -/
theorem reducedOnVecDerivAlong_isKoszulConnection [AddCommGroup VecU] [Module K VecU]
    [AddTorsor VecU U] (SA : PointwiseAffineSpace K U VecU U) :
    IsKoszulConnection (reducedOnVecDerivAlong SA) (plainOnVecDerivAlong K)
      (fun ϕ ↦ ∀ (x u : U), ∃ d : K, HasPlainOnVecDerivAt K u ϕ x d)
      (fun vField ↦ (∀ (x u : U), ∃ d : U, HasReducedOnVecDerivAt SA u vField x d) ∧
        (∀ (x u₁ u₂ : U), reducedOnVecDeriv SA (u₁ + u₂) vField x =
          reducedOnVecDeriv SA u₁ vField x + reducedOnVecDeriv SA u₂ vField x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ϕ u₁ u₂ vField ⟨_, hadd⟩
    ext x
    exact reducedOnVecDerivAlong_linear_left SA vField x (hadd x) ϕ u₁ u₂
  · intro c uField v₁ v₂ ⟨hv₁, _⟩ ⟨hv₂, _⟩
    ext x
    exact reducedOnVecDerivAlong_linear_right SA uField c v₁ v₂ x
      (hv₁ x (uField x)).choose_spec.differentiableAt
      (hv₂ x (uField x)).choose_spec.differentiableAt
  · intro ϕ vField hϕ ⟨hv, _⟩ uField
    ext x
    exact (reducedOnVecDeriv_smul_field (hϕ x (uField x)) (hv x (uField x))).2

/-- `plainDerivAlong SA` satisfies the Koszul connection axioms (1)–(3). -/
theorem plainDerivAlong_isKoszulConnection [AddCommGroup VecU] [Module K VecU]
    [AddTorsor VecU A] (SA : PointwiseAffineSpace K U VecU A) :
    IsKoszulConnection (plainDerivAlong SA) (plainDerivAlong SA)
      (fun ϕ ↦ ∀ (p : A) (u : U), ∃ d : K, HasPlainDerivAt SA u ϕ p d)
      (fun vField ↦ (∀ (p : A) (u : U), ∃ d : U, HasPlainDerivAt SA u vField p d) ∧
        (∀ (p : A) (u₁ u₂ : U), plainDeriv SA (u₁ + u₂) vField p =
          plainDeriv SA u₁ vField p + plainDeriv SA u₂ vField p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ϕ u₁ u₂ vField ⟨_, hadd⟩
    ext p
    exact plainDerivAlong_linear_left SA vField p (hadd p) ϕ u₁ u₂
  · intro c uField v₁ v₂ ⟨hv₁, _⟩ ⟨hv₂, _⟩
    ext p
    exact plainDerivAlong_linear_right SA uField c v₁ v₂ p
      (hv₁ p (uField p)).choose_spec.differentiableAt
      (hv₂ p (uField p)).choose_spec.differentiableAt
  · intro ϕ vField hϕ ⟨hv, _⟩ uField
    ext p
    obtain ⟨dϕ, hdϕ⟩ := hϕ p (uField p)
    obtain ⟨dv, hdv⟩ := hv p (uField p)
    have hsmul : HasPlainDerivAt SA (uField p) (ϕ • vField) p
        (ϕ p • dv + dϕ • vField p) :=
      hdϕ.bilin (ContinuousLinearMap.lsmul K K) hdv
    simpa [plainDerivAlong_def, hdϕ.plainDeriv_eq, hdv.plainDeriv_eq] using hsmul.plainDeriv_eq

/-- `plainOnVecDerivAlong K` satisfies the Koszul connection axioms (1)–(3). -/
theorem plainOnVecDerivAlong_isKoszulConnection :
    IsKoszulConnection (plainOnVecDerivAlong (U := U) K) (plainOnVecDerivAlong K)
      (fun ϕ ↦ ∀ (x u : U), ∃ d : K, HasPlainOnVecDerivAt K u ϕ x d)
      (fun vField ↦ (∀ (x u : U), ∃ d : U, HasPlainOnVecDerivAt K u vField x d) ∧
        (∀ (x u₁ u₂ : U), plainOnVecDeriv K (u₁ + u₂) vField x =
          plainOnVecDeriv K u₁ vField x + plainOnVecDeriv K u₂ vField x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ϕ u₁ u₂ vField ⟨_, hadd⟩
    ext x
    exact plainOnVecDerivAlong_linear_left K vField x (hadd x) ϕ u₁ u₂
  · intro c uField v₁ v₂ ⟨hv₁, _⟩ ⟨hv₂, _⟩
    ext x
    exact plainOnVecDerivAlong_linear_right K uField c v₁ v₂ x
      (hv₁ x (uField x)).choose_spec.differentiableAt
      (hv₂ x (uField x)).choose_spec.differentiableAt
  · intro ϕ vField hϕ ⟨hv, _⟩ uField
    ext x
    obtain ⟨dϕ, hdϕ⟩ := hϕ x (uField x)
    obtain ⟨dv, hdv⟩ := hv x (uField x)
    have h1 : HasPlainDerivAt (PointwiseAffineSpace.canonical K U) (uField x) ϕ x dϕ :=
      (hasPlainDerivAt_canonical_iff K (uField x) ϕ x dϕ).mpr hdϕ
    have h2 : HasPlainDerivAt (PointwiseAffineSpace.canonical K U) (uField x) vField x dv :=
      (hasPlainDerivAt_canonical_iff K (uField x) vField x dv).mpr hdv
    have hsmul := h1.bilin (ContinuousLinearMap.lsmul K K) h2
    have h3 : HasPlainOnVecDerivAt K (uField x) (ϕ • vField) x (ϕ x • dv + dϕ • vField x) :=
      (hasPlainDerivAt_canonical_iff K (uField x) (ϕ • vField) x _).mp hsmul
    simpa [plainOnVecDerivAlong_def, hdϕ.plainOnVecDeriv_eq, hdv.plainOnVecDeriv_eq] using
      h3.plainOnVecDeriv_eq

/-- Under covariant derivative decomposition on a Banach space `U`,
`∇_{uField} vField p = Δ_{uField} vField p` holds if and only if `δ_{uField} vField p = 0`. -/
theorem reducedVecDerivAlong_eq_pseudoDerivField_iff [CompleteSpace U]
    [NormedAddCommGroup VecU] [NormedSpace K VecU] [AddTorsor VecU A]
    (SA : NormedPointwiseAffineSpace K U VecU A) (uField vField : A → U) (p : A)
    (hpt : ∀ w : U, Tendsto (fun τ : K ↦
      SA.toPointwiseAffineSpace.dissociation (τ • uField p) w p) (𝓝[≠] 0) (𝓝 0))
    (hv : ∃ dv : U, HasPlainDerivAt SA.toPointwiseAffineSpace (uField p) vField p dv)
    (hΔ : ∃ dΔ : U, SA.toPointwiseAffineSpace.HasPseudoDerivAt (uField p) (vField p) p dΔ) :
    reducedVecDerivAlong SA.toPointwiseAffineSpace uField vField p =
        SA.toPointwiseAffineSpace.pseudoDerivField uField vField p ↔
      plainDerivAlong SA.toPointwiseAffineSpace uField vField p = 0 := by
  rw [reducedVecDerivAlong_def, plainDerivAlong_def, PointwiseAffineSpace.pseudoDerivField_def,
    SA.reducedVecDeriv_eq_plainDeriv_add_pseudoDeriv hpt hv hΔ, add_eq_right]

end

end KoszulConnection

end Papers.arxiv_2509_06748.Affine.Pointwise
