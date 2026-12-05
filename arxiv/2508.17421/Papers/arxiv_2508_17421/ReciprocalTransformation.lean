module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Colin Rogers and Adriana C. Briozzo,
"Moving boundary problems with Ermakov symmetry reduction: nonlinear superposition principle
and reciprocal transformation applications", arXiv:2508.17421,
https://arxiv.org/abs/2508.17421v2 (DOI: 10.46298/ocnmp.16483). Original paper copyright (c) 2025
Colin Rogers and Adriana C. Briozzo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2508_17421.EvolutionPDE

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Reciprocal Transformations and Compatibility Evolution PDE

Formalization of the conservation-law closure `(A1)`, classical reciprocal coordinate pairs `(A2)`,
inverse space-time differential identities `(A3)`, and compatibility evolution equation `(A4)` from
the Appendix ("Reciprocal Transformation: Application to Moving Boundary Problem", `lines 316–331`)
of Colin Rogers and Adriana C. Briozzo, *Moving boundary problems with Ermakov symmetry reduction:
nonlinear superposition principle and reciprocal transformation applications* (`arXiv:2508.17421v2`,
`OCNMP__3_.tex`).

## Main declarations

* `Papers.arxiv_2508_17421.reciprocalFlux`,
  `Papers.arxiv_2508_17421.partialT_eq_partialX_reciprocalFlux_iff`,
  `Papers.arxiv_2508_17421.isModulatedThirdOrderPDESolOn_neg_two_iff_reciprocalFlux`,
  `Papers.arxiv_2508_17421.IsReciprocalCoordinatePairOn`: conservation-law flux
  `-u_{xx} + (λ / 3) u^{-3} (t + a)^{-2}` and classical reciprocal coordinate pairs `(Xstar, Xinv)`.
* `Papers.arxiv_2508_17421.reciprocalInnerDeriv`,
  `Papers.arxiv_2508_17421.reciprocalTimeDrift`,
  `Papers.arxiv_2508_17421.partialX_Xinv_eq`,
  `Papers.arxiv_2508_17421.partialT_Xinv_eq`,
  `Papers.arxiv_2508_17421.IsReciprocalSpatialC2At`,
  `Papers.arxiv_2508_17421.IsReciprocalEvolutionPDESolOn`,
  `Papers.arxiv_2508_17421.isReciprocalEvolutionPDESolOn_of_modulatedThirdOrderPDE`,
  `Papers.arxiv_2508_17421.isReciprocalEvolutionPDESolOn_iff_modulatedThirdOrderPDE`: inverse
  partial derivatives and bidirectional compatibility evolution equation in reciprocal coordinates.

## Source correspondence

- `OCNMP__3_.tex`, Appendix (`lines 316–331`):
  - `\label{a1}` (`line 318`), `\label{a2}` (`line 322`):
    `Papers.arxiv_2508_17421.reciprocalFlux`,
    `Papers.arxiv_2508_17421.partialX_reciprocalFlux`,
    `Papers.arxiv_2508_17421.partialT_eq_partialX_reciprocalFlux_iff`,
    `Papers.arxiv_2508_17421.isModulatedThirdOrderPDESolOn_neg_two_iff_reciprocalFlux`,
    `Papers.arxiv_2508_17421.IsReciprocalCoordinatePairOn`.
  - Eqs. `(A3)`–`(A4)` (`lines 326–329`):
    `Papers.arxiv_2508_17421.reciprocalInnerDeriv`,
    `Papers.arxiv_2508_17421.reciprocalTimeDrift`,
    `Papers.arxiv_2508_17421.partialX_Xinv_eq`,
    `Papers.arxiv_2508_17421.partialX_inv_uStar_forward_eq`,
    `Papers.arxiv_2508_17421.reciprocalInnerDeriv_eq`,
    `Papers.arxiv_2508_17421.reciprocalInnerDeriv_forward_eq`,
    `Papers.arxiv_2508_17421.partialT_Xinv_eq`,
    `Papers.arxiv_2508_17421.IsReciprocalSpatialC2At`,
    `Papers.arxiv_2508_17421.IsReciprocalEvolutionPDESolOn`,
    `Papers.arxiv_2508_17421.isReciprocalEvolutionPDESolOn_of_modulatedThirdOrderPDE_sub`,
    `Papers.arxiv_2508_17421.isReciprocalEvolutionPDESolOn_of_modulatedThirdOrderPDE`,
    `Papers.arxiv_2508_17421.isReciprocalEvolutionPDESolOn_iff_modulatedThirdOrderPDE`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_17421

open Filter Set
open scoped Topology

/-! ### 1. Conservation-Law Closure and Classical Reciprocal Coordinate Pairs -/

/-- Conservation-law temporal flux `-u_{xx}(x, t) + (λ / 3) u(x, t)^{-3} (t + a)^{-2}` appearing in
the reciprocal differential `dx^* = u dx + [-u_{xx} + (λ / 3) u^{-3} (t + a)^{-2}] dt`. -/
noncomputable def reciprocalFlux (lam a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -partialXX u x t + (lam / 3) * (u x t) ^ (-3 : ℤ) * (t + a) ^ (-2 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.reciprocalFlux`. -/
theorem reciprocalFlux_def (lam a : ℝ) (u : ℝ → ℝ → ℝ) :
    reciprocalFlux lam a u = fun x t ↦
      -partialXX u x t + (lam / 3) * (u x t) ^ (-3 : ℤ) * (t + a) ^ (-2 : ℝ) := by rfl

@[simp, grind =] theorem reciprocalFlux_apply (lam a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    reciprocalFlux lam a u x t =
      -partialXX u x t + (lam / 3) * (u x t) ^ (-3 : ℤ) * (t + a) ^ (-2 : ℝ) := by rfl

/-- Expresses `Papers.arxiv_2508_17421.reciprocalFlux` as the negation of the spatial flux
`u_{xx}(x, t) - (λ / 3) (t + a)^{-2} u(x, t)^{-3}`. -/
theorem reciprocalFlux_eq_neg_spatialFlux (lam a : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    reciprocalFlux lam a u x t =
      -(partialXX u x t - (lam / 3) * (t + a) ^ (-2 : ℝ) * (u x t) ^ (-3 : ℤ)) := by
  rw [reciprocalFlux_apply]; ring

/-- Pointwise spatial `HasDerivAt` for `Papers.arxiv_2508_17421.reciprocalFlux` when `u(x, t) ≠ 0`
and `u` is spatially `C^3` at `(x, t)`. -/
theorem hasDerivAt_spatial_reciprocalFlux {lam a : ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hne : u x t ≠ 0) (hc3 : IsSpatiallyC3At u x t) :
    HasDerivAt (fun y ↦ reciprocalFlux lam a u y t)
      (-partialXXX u x t - lam * (t + a) ^ (-2 : ℝ) * (u x t) ^ (-4 : ℤ) * partialX u x t) x := by
  rw [isSpatiallyC3At_iff] at hc3
  have h1 : HasDerivAt (fun y ↦ partialXX u y t) (partialXXX u x t) x := by
    simpa only [partialXX_apply, partialXXX_apply] using hc3.2.2.hasDerivAt
  have hz : HasDerivAt ((fun z : ℝ ↦ z ^ (-3 : ℤ)) ∘ fun y ↦ u y t)
      (((-3 : ℤ) * (u x t) ^ (-3 - 1 : ℤ)) * deriv (fun y ↦ u y t) x) x :=
    (hasDerivAt_zpow (-3) (u x t) (Or.inl hne)).comp x hc3.1.hasDerivAt
  have h2 := (hz.const_mul (lam / 3)).mul_const ((t + a) ^ (-2 : ℝ))
  refine (h1.neg.add h2).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (reciprocalFlux_apply lam a u y t).symm) |>.congr_deriv ?_
  rw [show (-3 - 1 : ℤ) = -4 by norm_num, partialX_apply]; push_cast; ring

/-- Spatial partial derivative of `Papers.arxiv_2508_17421.reciprocalFlux` when `u(x, t) ≠ 0` and
`u` is spatially `C^3` at `(x, t)`. -/
theorem partialX_reciprocalFlux {lam a : ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hne : u x t ≠ 0) (hc3 : IsSpatiallyC3At u x t) :
    partialX (reciprocalFlux lam a u) x t =
      -partialXXX u x t - lam * (t + a) ^ (-2 : ℝ) * (u x t) ^ (-4 : ℤ) * partialX u x t := by
  rw [partialX_apply]; exact (hasDerivAt_spatial_reciprocalFlux hne hc3).deriv

/-- **Pointwise conservation-law closure.** Where `u(x, t) ≠ 0` and `u` is spatially `C^3` at
`(x, t)`, `u_t = ∂_x(reciprocalFlux λ a u)` is equivalent to
`u_t + u_{xxx} + λ (t + a)^{-2} u^{-4} u_x = 0`. -/
theorem partialT_eq_partialX_reciprocalFlux_iff {lam a : ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hne : u x t ≠ 0) (hc3 : IsSpatiallyC3At u x t) :
    partialT u x t = partialX (reciprocalFlux lam a u) x t ↔
      partialT u x t + partialXXX u x t +
        lam * (t + a) ^ (-2 : ℝ) * (u x t) ^ (-4 : ℤ) * partialX u x t = 0 := by
  rw [partialX_reciprocalFlux hne hc3]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Domain-level conservation-law equivalence.** Solving
`Papers.arxiv_2508_17421.IsModulatedThirdOrderPDESolOn` at `μ = -2` on `D` is equivalent to
positive shifted time, nonvanishing, temporal differentiability, spatial `C^3` regularity, and
`u_t = ∂_x(reciprocalFlux λ a u)` on `D`. -/
theorem isModulatedThirdOrderPDESolOn_neg_two_iff_reciprocalFlux {lam a : ℝ} {u : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} :
    IsModulatedThirdOrderPDESolOn lam a (-2) u D ↔
      ∀ p ∈ D, 0 < p.2 + a ∧ u p.1 p.2 ≠ 0 ∧ DifferentiableAt ℝ (fun τ ↦ u p.1 τ) p.2 ∧
        IsSpatiallyC3At u p.1 p.2 ∧
        partialT u p.1 p.2 = partialX (reciprocalFlux lam a u) p.1 p.2 := by
  rw [isModulatedThirdOrderPDESolOn_iff]
  exact forall₂_congr fun _ _ ↦ and_congr_right fun _ ↦ and_congr_right fun hne ↦
    and_congr_right fun _ ↦ and_congr_right fun hc3 ↦
      (partialT_eq_partialX_reciprocalFlux_iff hne hc3).symm

/-- Classical reciprocal coordinate transformation pair `(Xstar, Xinv)` between space-time domains
`D` and `DStar` associated with `(u, uStar)` and parameters `(λ, a)` as mutually inverse
Fréchet-differentiable coordinate maps with `∂_x Xstar = u`,
`∂_t Xstar = reciprocalFlux λ a u`, and `u^* = (u ∘ Xinv)⁻¹`. -/
def IsReciprocalCoordinatePairOn (lam a : ℝ) (u uStar Xstar Xinv : ℝ → ℝ → ℝ)
    (D DStar : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ D, (Xstar p.1 p.2, p.2) ∈ DStar ∧ Xinv (Xstar p.1 p.2) p.2 = p.1) ∧
  (∀ q ∈ DStar, (Xinv q.1 q.2, q.2) ∈ D ∧ Xstar (Xinv q.1 q.2) q.2 = q.1) ∧
  (∀ p ∈ D, DifferentiableAt ℝ (Function.uncurry Xstar) p) ∧
  (∀ q ∈ DStar, DifferentiableAt ℝ (Function.uncurry Xinv) q) ∧
  (∀ p ∈ D, DifferentiableAt ℝ (Function.uncurry u) p ∧ IsSpatiallyC2At u p.1 p.2) ∧
  (∀ p ∈ D, 0 < p.2 + a ∧ u p.1 p.2 ≠ 0 ∧ partialX Xstar p.1 p.2 = u p.1 p.2 ∧
    partialT Xstar p.1 p.2 = reciprocalFlux lam a u p.1 p.2) ∧
  (∀ q ∈ DStar, uStar q.1 q.2 = (u (Xinv q.1 q.2) q.2)⁻¹)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsReciprocalCoordinatePairOn`. -/
theorem isReciprocalCoordinatePairOn_def (lam a : ℝ) (u uStar Xstar Xinv : ℝ → ℝ → ℝ)
    (D DStar : Set (ℝ × ℝ)) :
    IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar =
      ((∀ p ∈ D, (Xstar p.1 p.2, p.2) ∈ DStar ∧ Xinv (Xstar p.1 p.2) p.2 = p.1) ∧
        (∀ q ∈ DStar, (Xinv q.1 q.2, q.2) ∈ D ∧ Xstar (Xinv q.1 q.2) q.2 = q.1) ∧
        (∀ p ∈ D, DifferentiableAt ℝ (Function.uncurry Xstar) p) ∧
        (∀ q ∈ DStar, DifferentiableAt ℝ (Function.uncurry Xinv) q) ∧
        (∀ p ∈ D, DifferentiableAt ℝ (Function.uncurry u) p ∧ IsSpatiallyC2At u p.1 p.2) ∧
        (∀ p ∈ D, 0 < p.2 + a ∧ u p.1 p.2 ≠ 0 ∧ partialX Xstar p.1 p.2 = u p.1 p.2 ∧
          partialT Xstar p.1 p.2 = reciprocalFlux lam a u p.1 p.2) ∧
        (∀ q ∈ DStar, uStar q.1 q.2 = (u (Xinv q.1 q.2) q.2)⁻¹)) := by rfl

@[grind =] theorem isReciprocalCoordinatePairOn_iff {lam a : ℝ}
    {u uStar Xstar Xinv : ℝ → ℝ → ℝ} {D DStar : Set (ℝ × ℝ)} :
    IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar ↔
      (∀ p ∈ D, (Xstar p.1 p.2, p.2) ∈ DStar ∧ Xinv (Xstar p.1 p.2) p.2 = p.1) ∧
      (∀ q ∈ DStar, (Xinv q.1 q.2, q.2) ∈ D ∧ Xstar (Xinv q.1 q.2) q.2 = q.1) ∧
      (∀ p ∈ D, DifferentiableAt ℝ (Function.uncurry Xstar) p) ∧
      (∀ q ∈ DStar, DifferentiableAt ℝ (Function.uncurry Xinv) q) ∧
      (∀ p ∈ D, DifferentiableAt ℝ (Function.uncurry u) p ∧ IsSpatiallyC2At u p.1 p.2) ∧
      (∀ p ∈ D, 0 < p.2 + a ∧ u p.1 p.2 ≠ 0 ∧ partialX Xstar p.1 p.2 = u p.1 p.2 ∧
        partialT Xstar p.1 p.2 = reciprocalFlux lam a u p.1 p.2) ∧
      (∀ q ∈ DStar, uStar q.1 q.2 = (u (Xinv q.1 q.2) q.2)⁻¹) := by rfl

/-- Reciprocal field relation `u^*(x^*, t^*) = (u(Xinv(x^*, t^*), t^*))⁻¹` at `q ∈ DStar`. -/
theorem IsReciprocalCoordinatePairOn.reciprocal_field_eq {lam a : ℝ}
    {u uStar Xstar Xinv : ℝ → ℝ → ℝ} {D DStar : Set (ℝ × ℝ)}
    (h : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {q : ℝ × ℝ} (hq : q ∈ DStar) : uStar q.1 q.2 = (u (Xinv q.1 q.2) q.2)⁻¹ :=
  h.2.2.2.2.2.2 q hq

/-- Forward reciprocal field identity `u^*(Xstar x t, t) = (u x t)⁻¹` for `(x, t) ∈ D`. -/
theorem IsReciprocalCoordinatePairOn.reciprocal_field_forward_eq {lam a : ℝ}
    {u uStar Xstar Xinv : ℝ → ℝ → ℝ} {D DStar : Set (ℝ × ℝ)}
    (h : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {p : ℝ × ℝ} (hp : p ∈ D) : uStar (Xstar p.1 p.2) p.2 = (u p.1 p.2)⁻¹ := by
  rw [h.reciprocal_field_eq (h.1 p hp).1, (h.1 p hp).2]

/-! ### 2. Inverse Differential and Reciprocal Compatibility Evolution PDE -/

/-- Chain rule along a differentiable curve `r ↦ (g₁ r, g₂ r)` for a Fréchet-differentiable
function `F : ℝ → ℝ → ℝ`. -/
theorem hasDerivAt_comp₂ {F : ℝ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {d₁ d₂ s : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (g₁ s, g₂ s))
    (hg₁ : HasDerivAt g₁ d₁ s) (hg₂ : HasDerivAt g₂ d₂ s) :
    HasDerivAt (fun r ↦ F (g₁ r) (g₂ r))
      (partialX F (g₁ s) (g₂ s) * d₁ + partialT F (g₁ s) (g₂ s) * d₂) s := by
  let L := fderiv ℝ (Function.uncurry F) (g₁ s, g₂ s)
  have hx : HasDerivAt (fun y ↦ F y (g₂ s)) (L (1, 0)) (g₁ s) := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
      hF.hasFDerivAt.comp_hasDerivAt (g₁ s)
        (HasDerivAt.prodMk (hasDerivAt_id (g₁ s)) (hasDerivAt_const (g₁ s) (g₂ s)))
  have ht : HasDerivAt (fun τ ↦ F (g₁ s) τ) (L (0, 1)) (g₂ s) := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
      hF.hasFDerivAt.comp_hasDerivAt (g₂ s)
        (HasDerivAt.prodMk (hasDerivAt_const (g₂ s) (g₁ s)) (hasDerivAt_id (g₂ s)))
  have hcomp : HasDerivAt (fun r ↦ F (g₁ r) (g₂ r)) (L (d₁, d₂)) s := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hF.hasFDerivAt.comp_hasDerivAt s (HasDerivAt.prodMk hg₁ hg₂)
  have hdecomp : (d₁, d₂) = d₁ • ((1 : ℝ), (0 : ℝ)) + d₂ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  refine hcomp.congr_deriv ?_
  rw [partialX_apply, hx.deriv, partialT_apply, ht.deriv, hdecomp, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]; ring

/-- Spatial slice `HasDerivAt` extracted from joint Fréchet differentiability of `uncurry F`. -/
theorem hasDerivAt_spatial_of_uncurry {F : ℝ → ℝ → ℝ} {x t : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, t)) :
    HasDerivAt (fun y ↦ F y t) (partialX F x t) x := by
  simpa only [id_eq, mul_one, mul_zero, add_zero] using
    hasDerivAt_comp₂ hF (hasDerivAt_id x) (hasDerivAt_const x t)

/-- Temporal slice `HasDerivAt` extracted from joint Fréchet differentiability of `uncurry F`. -/
theorem hasDerivAt_time_of_uncurry {F : ℝ → ℝ → ℝ} {x t : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, t)) :
    HasDerivAt (fun τ ↦ F x τ) (partialT F x t) t := by
  simpa only [id_eq, mul_zero, mul_one, zero_add] using
    hasDerivAt_comp₂ hF (hasDerivAt_const t x) (hasDerivAt_id t)

/-- Inner reciprocal spatial differential operator
`∂_{x^*}((1 / u^*) ∂_{x^*}(1 / u^*))` in reciprocal coordinates. -/
noncomputable def reciprocalInnerDeriv (uStar : ℝ → ℝ → ℝ) (xStar tStar : ℝ) : ℝ :=
  partialX (fun y τ ↦ (uStar y τ)⁻¹ * partialX (fun z s ↦ (uStar z s)⁻¹) y τ) xStar tStar

/-- Definitional unfolding of `Papers.arxiv_2508_17421.reciprocalInnerDeriv`. -/
theorem reciprocalInnerDeriv_def (uStar : ℝ → ℝ → ℝ) :
    reciprocalInnerDeriv uStar = fun xStar tStar ↦
      partialX (fun y τ ↦ (uStar y τ)⁻¹ * partialX (fun z s ↦ (uStar z s)⁻¹) y τ)
        xStar tStar := by rfl

@[simp, grind =] theorem reciprocalInnerDeriv_apply (uStar : ℝ → ℝ → ℝ) (xStar tStar : ℝ) :
    reciprocalInnerDeriv uStar xStar tStar =
      partialX (fun y τ ↦ (uStar y τ)⁻¹ * partialX (fun z s ↦ (uStar z s)⁻¹) y τ)
        xStar tStar := by rfl

/-- Temporal drift `∂_{x^*}((1 / u^*) ∂_{x^*}(1 / u^*)) - (λ / 3) (u^*)^4 (t^* + a)^{-2}` of the
inverse spatial coordinate `Xinv`. -/
noncomputable def reciprocalTimeDrift (lam a : ℝ) (uStar : ℝ → ℝ → ℝ) (xStar tStar : ℝ) : ℝ :=
  reciprocalInnerDeriv uStar xStar tStar -
    (lam / 3) * (uStar xStar tStar) ^ 4 * (tStar + a) ^ (-2 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.reciprocalTimeDrift`. -/
theorem reciprocalTimeDrift_def (lam a : ℝ) (uStar : ℝ → ℝ → ℝ) :
    reciprocalTimeDrift lam a uStar = fun xStar tStar ↦
      reciprocalInnerDeriv uStar xStar tStar -
        (lam / 3) * (uStar xStar tStar) ^ 4 * (tStar + a) ^ (-2 : ℝ) := by rfl

@[simp, grind =] theorem reciprocalTimeDrift_apply (lam a : ℝ) (uStar : ℝ → ℝ → ℝ)
    (xStar tStar : ℝ) :
    reciprocalTimeDrift lam a uStar xStar tStar =
      reciprocalInnerDeriv uStar xStar tStar -
        (lam / 3) * (uStar xStar tStar) ^ 4 * (tStar + a) ^ (-2 : ℝ) := by rfl

section InverseDifferentialAndEvolution

variable {lam a : ℝ} {u uStar Xstar Xinv : ℝ → ℝ → ℝ} {D DStar : Set (ℝ × ℝ)}

private lemma slice_spatial_mem_nhds (hopen : IsOpen DStar) {xStar tStar : ℝ}
    (hq : (xStar, tStar) ∈ DStar) : ∀ᶠ yStar in 𝓝 xStar, (yStar, tStar) ∈ DStar :=
  (continuous_id.prodMk continuous_const).continuousAt.eventually (hopen.mem_nhds hq)

private lemma slice_time_mem_nhds (hopen : IsOpen DStar) {xStar tStar : ℝ}
    (hq : (xStar, tStar) ∈ DStar) : ∀ᶠ τ in 𝓝 tStar, (xStar, τ) ∈ DStar :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually (hopen.mem_nhds hq)

/-- Nonvanishing `u^*(x^*, t^*) ≠ 0` on `DStar` for any reciprocal coordinate pair. -/
theorem IsReciprocalCoordinatePairOn.ne_zero_star
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {q : ℝ × ℝ} (hq : q ∈ DStar) : uStar q.1 q.2 ≠ 0 := by
  rw [hpair.reciprocal_field_eq hq]
  exact inv_ne_zero (hpair.2.2.2.2.2.1 _ (hpair.2.1 q hq).1).2.1

/-- **Spatial inverse derivative.** On open `DStar`, `∂_{x^*} Xinv = u^*` on `DStar`. -/
theorem partialX_Xinv_eq (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {q : ℝ × ℝ} (hq : q ∈ DStar) : partialX Xinv q.1 q.2 = uStar q.1 q.2 := by
  have hp : (Xinv q.1 q.2, q.2) ∈ D := (hpair.2.1 q hq).1
  have hcomp := hasDerivAt_comp₂ (hpair.2.2.1 _ hp)
    (hasDerivAt_spatial_of_uncurry (hpair.2.2.2.1 q hq)) (hasDerivAt_const q.1 q.2)
  have hev : id =ᶠ[𝓝 q.1] fun yStar ↦ Xstar (Xinv yStar q.2) q.2 := by
    filter_upwards [slice_spatial_mem_nhds hopen hq] with yStar hy using ((hpair.2.1 _ hy).2).symm
  have hid := (hcomp.congr_of_eventuallyEq hev).unique (hasDerivAt_id q.1)
  rw [(hpair.2.2.2.2.2.1 _ hp).2.2.1, mul_zero, add_zero] at hid; dsimp only at hid
  rw [hpair.reciprocal_field_eq hq]; exact eq_inv_of_mul_eq_one_right hid

private lemma hasDerivAt_spatial_Xinv (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {q : ℝ × ℝ} (hq : q ∈ DStar) : HasDerivAt (fun yStar ↦ Xinv yStar q.2) (uStar q.1 q.2) q.1 := by
  rw [← partialX_Xinv_eq hopen hpair hq]; exact hasDerivAt_spatial_of_uncurry (hpair.2.2.2.1 q hq)

private lemma hasDerivAt_spatial_inv_uStar (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {q : ℝ × ℝ} (hq : q ∈ DStar) :
    HasDerivAt (fun yStar ↦ (uStar yStar q.2)⁻¹)
      (uStar q.1 q.2 * partialX u (Xinv q.1 q.2) q.2) q.1 := by
  have hu_x : HasDerivAt (fun y ↦ u y q.2) (partialX u (Xinv q.1 q.2) q.2) (Xinv q.1 q.2) := by
    simpa only [partialX_apply] using
      ((isSpatiallyC2At_iff.mp (hpair.2.2.2.2.1 _ (hpair.2.1 q hq).1).2).1).hasDerivAt
  refine ((hu_x.comp q.1 (hasDerivAt_spatial_Xinv hopen hpair hq)).congr_deriv
    (mul_comm _ _)).congr_of_eventuallyEq ?_
  filter_upwards [slice_spatial_mem_nhds hopen hq] with yStar hy
  simp only [Function.comp_apply, hpair.reciprocal_field_eq (q := (yStar, q.2)) hy, inv_inv]

/-- Forward first spatial jet conversion at `(x, t) ∈ D`:
`∂_{x^*}(1 / u^*)(Xstar x t, t) = u(x, t)⁻¹ u_x(x, t)`. -/
theorem partialX_inv_uStar_forward_eq (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialX (fun z s ↦ (uStar z s)⁻¹) (Xstar p.1 p.2) p.2 =
      (u p.1 p.2)⁻¹ * partialX u p.1 p.2 := by
  rw [partialX_apply, (hasDerivAt_spatial_inv_uStar hopen hpair (hpair.1 p hp).1).deriv,
    hpair.reciprocal_field_forward_eq hp, (hpair.1 p hp).2]

/-- Pointwise spatial `HasDerivAt` of `(u^*)⁻¹ ∂_{x^*}(1 / u^*)` on open `DStar`. -/
theorem IsReciprocalCoordinatePairOn.hasDerivAt_reciprocalInnerDeriv_arg (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {q : ℝ × ℝ} (hq : q ∈ DStar) :
    HasDerivAt (fun y ↦ (uStar y q.2)⁻¹ * partialX (fun z s ↦ (uStar z s)⁻¹) y q.2)
      (uStar q.1 q.2 * partialXX u (Xinv q.1 q.2) q.2) q.1 := by
  have hu_xx : HasDerivAt (fun y ↦ partialX u y q.2)
      (partialXX u (Xinv q.1 q.2) q.2) (Xinv q.1 q.2) := by
    simpa only [partialX_apply, partialXX_apply] using
      ((isSpatiallyC2At_iff.mp (hpair.2.2.2.2.1 _ (hpair.2.1 q hq).1).2).2).hasDerivAt
  refine ((hu_xx.comp q.1 (hasDerivAt_spatial_Xinv hopen hpair hq)).congr_deriv
    (mul_comm _ _)).congr_of_eventuallyEq ?_
  filter_upwards [slice_spatial_mem_nhds hopen hq] with yStar hy
  simp only [Function.comp_apply, partialX_apply,
    (hasDerivAt_spatial_inv_uStar hopen hpair (q := (yStar, q.2)) hy).deriv, ← mul_assoc,
    inv_mul_cancel₀ (hpair.ne_zero_star (q := (yStar, q.2)) hy), one_mul]

/-- Second spatial jet conversion on open `DStar`:
`reciprocalInnerDeriv uStar x^* t^* = u^*(x^*, t^*) u_{xx}(Xinv(x^*, t^*), t^*)`. -/
theorem reciprocalInnerDeriv_eq (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {q : ℝ × ℝ} (hq : q ∈ DStar) :
    reciprocalInnerDeriv uStar q.1 q.2 = uStar q.1 q.2 * partialXX u (Xinv q.1 q.2) q.2 := by
  rw [reciprocalInnerDeriv_apply, partialX_apply]
  exact (hpair.hasDerivAt_reciprocalInnerDeriv_arg hopen hq).deriv

/-- Forward second spatial jet conversion at `(x, t) ∈ D`:
`reciprocalInnerDeriv uStar (Xstar x t) t = u(x, t)⁻¹ u_{xx}(x, t)`. -/
theorem reciprocalInnerDeriv_forward_eq (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    reciprocalInnerDeriv uStar (Xstar p.1 p.2) p.2 = (u p.1 p.2)⁻¹ * partialXX u p.1 p.2 := by
  rw [reciprocalInnerDeriv_eq hopen hpair (hpair.1 p hp).1,
    hpair.reciprocal_field_forward_eq hp, (hpair.1 p hp).2]

private lemma reciprocalTimeDrift_eq_neg_mul_reciprocalFlux (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {q : ℝ × ℝ} (hq : q ∈ DStar) :
    reciprocalTimeDrift lam a uStar q.1 q.2 =
      -uStar q.1 q.2 * reciprocalFlux lam a u (Xinv q.1 q.2) q.2 := by
  rw [reciprocalTimeDrift_apply, reciprocalInnerDeriv_eq hopen hpair hq,
    reciprocalFlux_apply, hpair.reciprocal_field_eq hq, zpow_neg, zpow_ofNat]; ring

/-- **Temporal inverse derivative.** On open `DStar`,
`∂_{t^*} Xinv = reciprocalTimeDrift λ a u^*` on `DStar`. -/
theorem partialT_Xinv_eq (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {q : ℝ × ℝ} (hq : q ∈ DStar) :
    partialT Xinv q.1 q.2 = reciprocalTimeDrift lam a uStar q.1 q.2 := by
  have hp : (Xinv q.1 q.2, q.2) ∈ D := (hpair.2.1 q hq).1
  have hcomp := hasDerivAt_comp₂ (hpair.2.2.1 _ hp)
    (hasDerivAt_time_of_uncurry (hpair.2.2.2.1 q hq)) (hasDerivAt_id q.2)
  have hev : (fun _ ↦ q.1) =ᶠ[𝓝 q.2] fun τ ↦ Xstar (Xinv q.1 τ) τ := by
    filter_upwards [slice_time_mem_nhds hopen hq] with τ hτ using ((hpair.2.1 _ hτ).2).symm
  have hzero := (hcomp.congr_of_eventuallyEq hev).unique (hasDerivAt_const q.2 q.1)
  dsimp only [id_eq] at hzero
  have h1 : partialX Xstar (Xinv q.1 q.2) q.2 = u (Xinv q.1 q.2) q.2 :=
    (hpair.2.2.2.2.2.1 _ hp).2.2.1
  have h2 : partialT Xstar (Xinv q.1 q.2) q.2 = reciprocalFlux lam a u (Xinv q.1 q.2) q.2 :=
    (hpair.2.2.2.2.2.1 _ hp).2.2.2
  rw [h1, h2, mul_one] at hzero
  have hne : u (Xinv q.1 q.2) q.2 ≠ 0 := (hpair.2.2.2.2.2.1 _ hp).2.1
  rw [reciprocalTimeDrift_eq_neg_mul_reciprocalFlux hopen hpair hq, hpair.reciprocal_field_eq hq]
  apply mul_left_cancel₀ hne
  calc u (Xinv q.1 q.2) q.2 * partialT Xinv q.1 q.2
      = -reciprocalFlux lam a u (Xinv q.1 q.2) q.2 := by linarith
    _ = u (Xinv q.1 q.2) q.2 *
          (-(u (Xinv q.1 q.2) q.2)⁻¹ * reciprocalFlux lam a u (Xinv q.1 q.2) q.2) := by
        rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hne, neg_one_mul]

private lemma hasDerivAt_time_Xinv (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {q : ℝ × ℝ} (hq : q ∈ DStar) :
    HasDerivAt (fun τ ↦ Xinv q.1 τ) (reciprocalTimeDrift lam a uStar q.1 q.2) q.2 := by
  rw [← partialT_Xinv_eq hopen hpair hq]; exact hasDerivAt_time_of_uncurry (hpair.2.2.2.1 q hq)

end InverseDifferentialAndEvolution

/-- Pointwise nonvanishing and second-order reciprocal spatial differentiability of `uStar` at
`(x^*, t^*)` ensuring `Papers.arxiv_2508_17421.reciprocalInnerDeriv uStar x^* t^*` is genuinely
differentiable. -/
def IsReciprocalSpatialC2At (uStar : ℝ → ℝ → ℝ) (xStar tStar : ℝ) : Prop :=
  uStar xStar tStar ≠ 0 ∧ DifferentiableAt ℝ (fun y ↦ uStar y tStar) xStar ∧
    DifferentiableAt ℝ
      (fun y ↦ (uStar y tStar)⁻¹ * partialX (fun z s ↦ (uStar z s)⁻¹) y tStar) xStar

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsReciprocalSpatialC2At`. -/
theorem isReciprocalSpatialC2At_def (uStar : ℝ → ℝ → ℝ) (xStar tStar : ℝ) :
    IsReciprocalSpatialC2At uStar xStar tStar =
      (uStar xStar tStar ≠ 0 ∧ DifferentiableAt ℝ (fun y ↦ uStar y tStar) xStar ∧
        DifferentiableAt ℝ
          (fun y ↦ (uStar y tStar)⁻¹ * partialX (fun z s ↦ (uStar z s)⁻¹) y tStar) xStar) := by
  rfl

@[grind =] theorem isReciprocalSpatialC2At_iff {uStar : ℝ → ℝ → ℝ} {xStar tStar : ℝ} :
    IsReciprocalSpatialC2At uStar xStar tStar ↔
      uStar xStar tStar ≠ 0 ∧ DifferentiableAt ℝ (fun y ↦ uStar y tStar) xStar ∧
        DifferentiableAt ℝ
          (fun y ↦ (uStar y tStar)⁻¹ * partialX (fun z s ↦ (uStar z s)⁻¹) y tStar) xStar := by
  rfl

/-- Classical solution predicate on `DStar ⊆ ℝ × ℝ` for the reciprocal evolution equation
`∂_{t^*} u^* = ∂_{x^*}[∂_{x^*}((1 / u^*) ∂_{x^*}(1 / u^*)) - (λ / 3) (u^*)^4 (t^* + a)^{-2}]`. -/
def IsReciprocalEvolutionPDESolOn (lam a : ℝ) (uStar : ℝ → ℝ → ℝ) (DStar : Set (ℝ × ℝ)) : Prop :=
  ∀ q ∈ DStar, 0 < q.2 + a ∧ IsReciprocalSpatialC2At uStar q.1 q.2 ∧
    DifferentiableAt ℝ (fun τ ↦ uStar q.1 τ) q.2 ∧
    DifferentiableAt ℝ (fun y ↦ reciprocalTimeDrift lam a uStar y q.2) q.1 ∧
    partialT uStar q.1 q.2 = partialX (reciprocalTimeDrift lam a uStar) q.1 q.2

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsReciprocalEvolutionPDESolOn`. -/
theorem isReciprocalEvolutionPDESolOn_def (lam a : ℝ) (uStar : ℝ → ℝ → ℝ)
    (DStar : Set (ℝ × ℝ)) :
    IsReciprocalEvolutionPDESolOn lam a uStar DStar =
      (∀ q ∈ DStar, 0 < q.2 + a ∧ IsReciprocalSpatialC2At uStar q.1 q.2 ∧
        DifferentiableAt ℝ (fun τ ↦ uStar q.1 τ) q.2 ∧
        DifferentiableAt ℝ (fun y ↦ reciprocalTimeDrift lam a uStar y q.2) q.1 ∧
        partialT uStar q.1 q.2 = partialX (reciprocalTimeDrift lam a uStar) q.1 q.2) := by rfl

@[grind =] theorem isReciprocalEvolutionPDESolOn_iff {lam a : ℝ} {uStar : ℝ → ℝ → ℝ}
    {DStar : Set (ℝ × ℝ)} :
    IsReciprocalEvolutionPDESolOn lam a uStar DStar ↔
      ∀ q ∈ DStar, 0 < q.2 + a ∧ IsReciprocalSpatialC2At uStar q.1 q.2 ∧
        DifferentiableAt ℝ (fun τ ↦ uStar q.1 τ) q.2 ∧
        DifferentiableAt ℝ (fun y ↦ reciprocalTimeDrift lam a uStar y q.2) q.1 ∧
        partialT uStar q.1 q.2 = partialX (reciprocalTimeDrift lam a uStar) q.1 q.2 := by rfl

/-- Subset monotonicity of `Papers.arxiv_2508_17421.IsReciprocalEvolutionPDESolOn`. -/
theorem IsReciprocalEvolutionPDESolOn.mono {lam a : ℝ} {uStar : ℝ → ℝ → ℝ}
    {D₁ D₂ : Set (ℝ × ℝ)} (h : IsReciprocalEvolutionPDESolOn lam a uStar D₂) (hsub : D₁ ⊆ D₂) :
    IsReciprocalEvolutionPDESolOn lam a uStar D₁ := fun q hq ↦ h q (hsub hq)

section ReciprocalEvolutionProofs

variable {lam a : ℝ} {u uStar Xstar Xinv : ℝ → ℝ → ℝ} {D DStar : Set (ℝ × ℝ)}

/-- Pointwise spatial `HasDerivAt` of `u^*` on open `DStar`. -/
theorem IsReciprocalCoordinatePairOn.hasDerivAt_spatial_uStar (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {q : ℝ × ℝ} (hq : q ∈ DStar) :
    HasDerivAt (fun yStar ↦ uStar yStar q.2)
      (-(uStar q.1 q.2) ^ 3 * partialX u (Xinv q.1 q.2) q.2) q.1 := by
  have hp : (Xinv q.1 q.2, q.2) ∈ D := (hpair.2.1 q hq).1
  have hne : u (Xinv q.1 q.2) q.2 ≠ 0 := (hpair.2.2.2.2.2.1 _ hp).2.1
  have hu_x : HasDerivAt (fun y ↦ u y q.2) (partialX u (Xinv q.1 q.2) q.2) (Xinv q.1 q.2) := by
    simpa only [partialX_apply] using
      ((isSpatiallyC2At_iff.mp (hpair.2.2.2.2.1 _ hp).2).1).hasDerivAt
  have hcomp : HasDerivAt (fun yStar ↦ u (Xinv yStar q.2) q.2)
      (partialX u (Xinv q.1 q.2) q.2 * uStar q.1 q.2) q.1 := by
    simpa only [Function.comp_def] using hu_x.comp q.1 (hasDerivAt_spatial_Xinv hopen hpair hq)
  have hinv := hcomp.inv hne
  have hev : (fun yStar ↦ uStar yStar q.2) =ᶠ[𝓝 q.1] fun yStar ↦ (u (Xinv yStar q.2) q.2)⁻¹ := by
    filter_upwards [slice_spatial_mem_nhds hopen hq] with yStar hy
      using hpair.reciprocal_field_eq (q := (yStar, q.2)) hy
  refine (hinv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hpair.reciprocal_field_eq hq, div_eq_mul_inv, ← inv_pow]; ring

private lemma hasDerivAt_time_uStar (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {q : ℝ × ℝ} (hq : q ∈ DStar) :
    HasDerivAt (fun τ ↦ uStar q.1 τ)
      ((uStar q.1 q.2) ^ 3 * partialX u (Xinv q.1 q.2) q.2 *
          reciprocalFlux lam a u (Xinv q.1 q.2) q.2 -
        (uStar q.1 q.2) ^ 2 * partialT u (Xinv q.1 q.2) q.2) q.2 := by
  have hp : (Xinv q.1 q.2, q.2) ∈ D := (hpair.2.1 q hq).1
  have hne : u (Xinv q.1 q.2) q.2 ≠ 0 := (hpair.2.2.2.2.2.1 _ hp).2.1
  have hinv := (hasDerivAt_comp₂ (hpair.2.2.2.2.1 _ hp).1
    (hasDerivAt_time_Xinv hopen hpair hq) (hasDerivAt_id q.2)).inv hne
  have hev : (fun τ ↦ uStar q.1 τ) =ᶠ[𝓝 q.2] fun τ ↦ (u (Xinv q.1 τ) τ)⁻¹ := by
    filter_upwards [slice_time_mem_nhds hopen hq] with τ hτ
      using hpair.reciprocal_field_eq (q := (q.1, τ)) hτ
  refine (hinv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [reciprocalTimeDrift_eq_neg_mul_reciprocalFlux hopen hpair hq,
    hpair.reciprocal_field_eq hq, div_eq_mul_inv, ← inv_pow]
  dsimp only [id_eq]; ring

private lemma hasDerivAt_spatial_reciprocalTimeDrift (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {q : ℝ × ℝ} (hq : q ∈ DStar) (hc3 : IsSpatiallyC3At u (Xinv q.1 q.2) q.2) :
    HasDerivAt (fun yStar ↦ reciprocalTimeDrift lam a uStar yStar q.2)
      ((uStar q.1 q.2) ^ 3 * partialX u (Xinv q.1 q.2) q.2 *
          reciprocalFlux lam a u (Xinv q.1 q.2) q.2 -
        (uStar q.1 q.2) ^ 2 * partialX (reciprocalFlux lam a u) (Xinv q.1 q.2) q.2) q.1 := by
  have hne : u (Xinv q.1 q.2) q.2 ≠ 0 := (hpair.2.2.2.2.2.1 _ (hpair.2.1 q hq).1).2.1
  have hf2_inner : HasDerivAt (fun y ↦ reciprocalFlux lam a u y q.2)
      (partialX (reciprocalFlux lam a u) (Xinv q.1 q.2) q.2) (Xinv q.1 q.2) := by
    rw [partialX_reciprocalFlux hne hc3]; exact hasDerivAt_spatial_reciprocalFlux hne hc3
  have hprod := (hpair.hasDerivAt_spatial_uStar hopen hq).neg.mul
    (hf2_inner.comp q.1 (hasDerivAt_spatial_Xinv hopen hpair hq))
  have hev : (fun yStar ↦ reciprocalTimeDrift lam a uStar yStar q.2) =ᶠ[𝓝 q.1]
      fun yStar ↦ -uStar yStar q.2 * reciprocalFlux lam a u (Xinv yStar q.2) q.2 := by
    filter_upwards [slice_spatial_mem_nhds hopen hq] with yStar hy
      using reciprocalTimeDrift_eq_neg_mul_reciprocalFlux hopen hpair (q := (yStar, q.2)) hy
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Function.comp_apply, Pi.neg_apply]; ring

/-- **Subdomain transfer from the modulated third-order PDE to the reciprocal evolution PDE.** -/
theorem isReciprocalEvolutionPDESolOn_of_modulatedThirdOrderPDE_sub {D₀ DStar₀ : Set (ℝ × ℝ)}
    (hopen : IsOpen DStar) (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    (hsub : DStar₀ ⊆ DStar) (hmap : ∀ q ∈ DStar₀, (Xinv q.1 q.2, q.2) ∈ D₀)
    (hu : IsModulatedThirdOrderPDESolOn lam a (-2) u D₀) :
    IsReciprocalEvolutionPDESolOn lam a uStar DStar₀ := by
  have hu' := isModulatedThirdOrderPDESolOn_neg_two_iff_reciprocalFlux.mp hu
  intro q hq₀
  have hq : q ∈ DStar := hsub hq₀
  obtain ⟨_, _, _, hc3, hcons⟩ := hu' (Xinv q.1 q.2, q.2) (hmap q hq₀)
  refine ⟨(hpair.2.2.2.2.2.1 _ (hpair.2.1 q hq).1).1,
    ⟨hpair.ne_zero_star hq, (hpair.hasDerivAt_spatial_uStar hopen hq).differentiableAt,
      (hpair.hasDerivAt_reciprocalInnerDeriv_arg hopen hq).differentiableAt⟩,
    (hasDerivAt_time_uStar hopen hpair hq).differentiableAt,
    (hasDerivAt_spatial_reciprocalTimeDrift hopen hpair hq hc3).differentiableAt, ?_⟩
  rw [partialT_apply, partialX_apply, (hasDerivAt_time_uStar hopen hpair hq).deriv,
    (hasDerivAt_spatial_reciprocalTimeDrift hopen hpair hq hc3).deriv, hcons]

/-- **Reciprocal compatibility evolution theorem** transferring
`Papers.arxiv_2508_17421.IsModulatedThirdOrderPDESolOn` at `μ = -2` to
`Papers.arxiv_2508_17421.IsReciprocalEvolutionPDESolOn`. -/
theorem isReciprocalEvolutionPDESolOn_of_modulatedThirdOrderPDE (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    (hu : IsModulatedThirdOrderPDESolOn lam a (-2) u D) :
    IsReciprocalEvolutionPDESolOn lam a uStar DStar :=
  isReciprocalEvolutionPDESolOn_of_modulatedThirdOrderPDE_sub hopen hpair Subset.rfl
    (fun q hq ↦ (hpair.2.1 q hq).1) hu

/-- **Bidirectional equivalence between the modulated third-order PDE (`μ = -2`) and the reciprocal
evolution PDE** for spatially `C^3` fields `u`. -/
theorem isReciprocalEvolutionPDESolOn_iff_modulatedThirdOrderPDE (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    (hc3 : ∀ p ∈ D, IsSpatiallyC3At u p.1 p.2) :
    IsReciprocalEvolutionPDESolOn lam a uStar DStar ↔
      IsModulatedThirdOrderPDESolOn lam a (-2) u D := by
  refine ⟨fun huStar ↦ ?_, isReciprocalEvolutionPDESolOn_of_modulatedThirdOrderPDE hopen hpair⟩
  rw [isModulatedThirdOrderPDESolOn_neg_two_iff_reciprocalFlux]
  intro p hp
  have hq : (Xstar p.1 p.2, p.2) ∈ DStar := (hpair.1 p hp).1
  have hpde := (huStar (Xstar p.1 p.2, p.2) hq).2.2.2.2
  have hc3_inv : IsSpatiallyC3At u (Xinv (Xstar p.1 p.2) p.2) p.2 := by
    rw [(hpair.1 p hp).2]; exact hc3 p hp
  rw [partialT_apply, partialX_apply, (hasDerivAt_time_uStar hopen hpair hq).deriv,
    (hasDerivAt_spatial_reciprocalTimeDrift hopen hpair hq hc3_inv).deriv,
    (hpair.1 p hp).2] at hpde
  exact ⟨(hpair.2.2.2.2.2.1 p hp).1, (hpair.2.2.2.2.2.1 p hp).2.1,
    (hasDerivAt_time_of_uncurry (hpair.2.2.2.2.1 p hp).1).differentiableAt, hc3 p hp,
    mul_left_cancel₀ (pow_ne_zero 2 (hpair.ne_zero_star hq)) (by linarith)⟩

end ReciprocalEvolutionProofs

end Papers.arxiv_2508_17421
