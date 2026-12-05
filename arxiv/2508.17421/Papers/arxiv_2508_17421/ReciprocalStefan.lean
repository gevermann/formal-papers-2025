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

public import Papers.arxiv_2508_17421.ReciprocalTransformation
public import Papers.arxiv_2508_17421.MovingBoundary

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Reciprocal Stefan Moving Boundary Problems and Similarity Coordinates

Formalization of the reciprocal Stefan moving boundary problem, the general reciprocal transfer
theorem, and the explicit similarity reciprocal coordinate construction from the Appendix
("Reciprocal Transformation: Application to Moving Boundary Problem", `lines 333–366`) of Colin
Rogers and Adriana C. Briozzo, *Moving boundary problems with Ermakov symmetry reduction: nonlinear
superposition principle and reciprocal transformation applications* (`arXiv:2508.17421v2`,
`OCNMP__3_.tex`).

## Main declarations

* `Papers.arxiv_2508_17421.reciprocalBoundaryFlux`,
  `Papers.arxiv_2508_17421.reciprocalBoundaryFlux_eq_at_inv`,
  `Papers.arxiv_2508_17421.reciprocalBoundaryFlux_eq`: cubic reciprocal boundary flux operator
  `∂_{x^*}((1 / u^*) ∂_{x^*}(1 / u^*)) (1 / u^*) - (λ / 3) (u^*)^3 (t^* + a)^{-2}` and its exact
  identity with `u_{xx} - (λ / 3) (t + a)^{-2} u^{-3}`.
* `Papers.arxiv_2508_17421.reciprocalStefanInteriorDomain`,
  `Papers.arxiv_2508_17421.IsReciprocalStefanMovingBoundarySol`,
  `Papers.arxiv_2508_17421.isReciprocalStefanMovingBoundarySol_of_isStefanMovingBoundarySol`:
  reciprocal space-time Stefan strip, classical solution predicate, and general transfer theorem
  from `Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`.
* `Papers.arxiv_2508_17421.profilePrimitive`,
  `Papers.arxiv_2508_17421.profilePrimitiveInv`,
  `Papers.arxiv_2508_17421.contDiffOn_profilePrimitiveInv`: profile antiderivative
  `∫_0^ξ Ψ(η) dη` and its smooth local inverse on `Set.range (profilePrimitive Ψ)`.
* `Papers.arxiv_2508_17421.similarityReciprocalCoord`,
  `Papers.arxiv_2508_17421.similarityReciprocalInv`,
  `Papers.arxiv_2508_17421.similarityReciprocalField`,
  `Papers.arxiv_2508_17421.similarityReciprocalDomain`,
  `Papers.arxiv_2508_17421.isReciprocalCoordinatePairOn_similarityReciprocalCoord`: explicit
  similarity reciprocal coordinate transformation `(Xstar, Xinv)` and verification of
  `Papers.arxiv_2508_17421.IsReciprocalCoordinatePairOn`.

## Source correspondence

- `OCNMP__3_.tex`, Appendix (`lines 333–366`):
  - Reciprocal Stefan boundary conditions and general transfer (`lines 335–344`, Eq. `(A5)`):
    `Papers.arxiv_2508_17421.reciprocalBoundaryFlux`,
    `Papers.arxiv_2508_17421.reciprocalBoundaryFlux_eq`,
    `Papers.arxiv_2508_17421.reciprocalStefanInteriorDomain`,
    `Papers.arxiv_2508_17421.IsReciprocalStefanMovingBoundarySol`,
    `Papers.arxiv_2508_17421.isReciprocalStefanMovingBoundarySol_of_isStefanMovingBoundarySol`.
  - Similarity reciprocal coordinate `x^*` (`lines 346–366`, Eqs. `(A6)`–`(A9)`):
    `Papers.arxiv_2508_17421.profilePrimitive`,
    `Papers.arxiv_2508_17421.profilePrimitiveInv`,
    `Papers.arxiv_2508_17421.similarityReciprocalCoord`,
    `Papers.arxiv_2508_17421.similarityReciprocalInv`,
    `Papers.arxiv_2508_17421.similarityReciprocalField`,
    `Papers.arxiv_2508_17421.similarityReciprocalDomain`,
    `Papers.arxiv_2508_17421.isReciprocalCoordinatePairOn_similarityReciprocalCoord`.
-/

public section

namespace Papers.arxiv_2508_17421

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Reciprocal Moving Boundary Problem and General Transfer Theorem -/

/-- Cubic reciprocal boundary flux operator
`∂_{x^*}((1 / u^*) ∂_{x^*}(1 / u^*)) (1 / u^*) - (λ / 3) (u^*)^3 (t^* + a)^{-2}` required by
`u^* = 1 / u`. -/
noncomputable def reciprocalBoundaryFlux (lam a : ℝ) (uStar : ℝ → ℝ → ℝ) (xStar tStar : ℝ) : ℝ :=
  reciprocalInnerDeriv uStar xStar tStar * (uStar xStar tStar)⁻¹ -
    (lam / 3) * (uStar xStar tStar) ^ 3 * (tStar + a) ^ (-2 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.reciprocalBoundaryFlux`. -/
theorem reciprocalBoundaryFlux_def (lam a : ℝ) (uStar : ℝ → ℝ → ℝ) :
    reciprocalBoundaryFlux lam a uStar = fun xStar tStar ↦
      reciprocalInnerDeriv uStar xStar tStar * (uStar xStar tStar)⁻¹ -
        (lam / 3) * (uStar xStar tStar) ^ 3 * (tStar + a) ^ (-2 : ℝ) := by rfl

@[simp, grind =] theorem reciprocalBoundaryFlux_apply (lam a : ℝ) (uStar : ℝ → ℝ → ℝ)
    (xStar tStar : ℝ) :
    reciprocalBoundaryFlux lam a uStar xStar tStar =
      reciprocalInnerDeriv uStar xStar tStar * (uStar xStar tStar)⁻¹ -
        (lam / 3) * (uStar xStar tStar) ^ 3 * (tStar + a) ^ (-2 : ℝ) := by rfl

/-- On open `DStar`, `Papers.arxiv_2508_17421.reciprocalBoundaryFlux` at `q = (x^*, t^*) ∈ DStar`
equals `u_{xx} - (λ / 3) (t^* + a)^{-2} u^{-3}` evaluated at `(Xinv(x^*, t^*), t^*)`. -/
theorem reciprocalBoundaryFlux_eq_at_inv {lam a : ℝ} {u uStar Xstar Xinv : ℝ → ℝ → ℝ}
    {D DStar : Set (ℝ × ℝ)} (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {q : ℝ × ℝ} (hq : q ∈ DStar) :
    reciprocalBoundaryFlux lam a uStar q.1 q.2 =
      partialXX u (Xinv q.1 q.2) q.2 -
        (lam / 3) * (q.2 + a) ^ (-2 : ℝ) * (u (Xinv q.1 q.2) q.2) ^ (-3 : ℤ) := by
  rw [reciprocalBoundaryFlux_apply, reciprocalInnerDeriv_eq hopen hpair hq,
    mul_right_comm, mul_inv_cancel₀ (hpair.ne_zero_star hq), one_mul,
    hpair.reciprocal_field_eq hq, zpow_neg, zpow_ofNat, inv_pow]; ring

/-- **Exact boundary flux transformation identity.** At any `(x, t) ∈ D` under an open-codomain
reciprocal coordinate pair,
`reciprocalBoundaryFlux λ a u^* (Xstar x t) t = u_{xx}(x, t) - (λ / 3) (t + a)^{-2} u(x, t)^{-3}`.
-/
theorem reciprocalBoundaryFlux_eq {lam a : ℝ} {u uStar Xstar Xinv : ℝ → ℝ → ℝ}
    {D DStar : Set (ℝ × ℝ)} (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    reciprocalBoundaryFlux lam a uStar (Xstar p.1 p.2) p.2 =
      partialXX u p.1 p.2 - (lam / 3) * (p.2 + a) ^ (-2 : ℝ) * (u p.1 p.2) ^ (-3 : ℤ) := by
  have hp1 := (isReciprocalCoordinatePairOn_iff.mp hpair).1 p hp
  rw [reciprocalBoundaryFlux_eq_at_inv hopen hpair hp1.1, hp1.2]

/-- Reciprocal space-time Stefan interior domain
`{(x^*, t^*) | 0 < t^* ∧ xStarZero(t^*) < x^* ∧ x^* < xStarMoving(t^*)}` bounded between the
reciprocal images `x^*|_{x = 0}` and `x^*|_{x = S(t)}`. -/
def reciprocalStefanInteriorDomain (xStarZero xStarMoving : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 < q.2 ∧ xStarZero q.2 < q.1 ∧ q.1 < xStarMoving q.2}

/-- Definitional unfolding of `Papers.arxiv_2508_17421.reciprocalStefanInteriorDomain`. -/
theorem reciprocalStefanInteriorDomain_def (xStarZero xStarMoving : ℝ → ℝ) :
    reciprocalStefanInteriorDomain xStarZero xStarMoving =
      {q : ℝ × ℝ | 0 < q.2 ∧ xStarZero q.2 < q.1 ∧ q.1 < xStarMoving q.2} := by rfl

@[simp, grind =] theorem mem_reciprocalStefanInteriorDomain_iff {xStarZero xStarMoving : ℝ → ℝ}
    {q : ℝ × ℝ} :
    q ∈ reciprocalStefanInteriorDomain xStarZero xStarMoving ↔
      0 < q.2 ∧ xStarZero q.2 < q.1 ∧ q.1 < xStarMoving q.2 := by rfl

/-- Classical solution predicate for the reciprocally associated Stefan moving boundary problem
(with repaired cubic exponent `(u^*)^3` in both boundary flux conditions). -/
def IsReciprocalStefanMovingBoundarySol (lam a Lm Pm H0 iExp jExp kExp S0 : ℝ)
    (S xStarZero xStarMoving : ℝ → ℝ) (uStar : ℝ → ℝ → ℝ) : Prop :=
  0 < a ∧ S 0 = S0 ∧ (∀ t > 0, 0 < S t ∧ DifferentiableAt ℝ S t) ∧
  (∀ t > 0, xStarZero t < xStarMoving t) ∧
  IsReciprocalEvolutionPDESolOn lam a uStar
    (reciprocalStefanInteriorDomain xStarZero xStarMoving) ∧
  (∀ t > 0, IsReciprocalSpatialC2At uStar (xStarMoving t) t ∧
    reciprocalBoundaryFlux lam a uStar (xStarMoving t) t = Lm * (S t) ^ iExp * deriv S t) ∧
  (∀ t > 0, (uStar (xStarMoving t) t)⁻¹ = Pm * (S t) ^ jExp) ∧
  (∀ t > 0, IsReciprocalSpatialC2At uStar (xStarZero t) t ∧
    reciprocalBoundaryFlux lam a uStar (xStarZero t) t = H0 * (t + a) ^ kExp)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsReciprocalStefanMovingBoundarySol`. -/
theorem isReciprocalStefanMovingBoundarySol_def (lam a Lm Pm H0 iExp jExp kExp S0 : ℝ)
    (S xStarZero xStarMoving : ℝ → ℝ) (uStar : ℝ → ℝ → ℝ) :
    IsReciprocalStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0
        S xStarZero xStarMoving uStar =
      (0 < a ∧ S 0 = S0 ∧ (∀ t > 0, 0 < S t ∧ DifferentiableAt ℝ S t) ∧
        (∀ t > 0, xStarZero t < xStarMoving t) ∧
        IsReciprocalEvolutionPDESolOn lam a uStar
          (reciprocalStefanInteriorDomain xStarZero xStarMoving) ∧
        (∀ t > 0, IsReciprocalSpatialC2At uStar (xStarMoving t) t ∧
          reciprocalBoundaryFlux lam a uStar (xStarMoving t) t = Lm * (S t) ^ iExp * deriv S t) ∧
        (∀ t > 0, (uStar (xStarMoving t) t)⁻¹ = Pm * (S t) ^ jExp) ∧
        (∀ t > 0, IsReciprocalSpatialC2At uStar (xStarZero t) t ∧
          reciprocalBoundaryFlux lam a uStar (xStarZero t) t = H0 * (t + a) ^ kExp)) := by rfl

@[grind =] theorem isReciprocalStefanMovingBoundarySol_iff
    {lam a Lm Pm H0 iExp jExp kExp S0 : ℝ} {S xStarZero xStarMoving : ℝ → ℝ}
    {uStar : ℝ → ℝ → ℝ} :
    IsReciprocalStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0
        S xStarZero xStarMoving uStar ↔
      0 < a ∧ S 0 = S0 ∧ (∀ t > 0, 0 < S t ∧ DifferentiableAt ℝ S t) ∧
      (∀ t > 0, xStarZero t < xStarMoving t) ∧
      IsReciprocalEvolutionPDESolOn lam a uStar
        (reciprocalStefanInteriorDomain xStarZero xStarMoving) ∧
      (∀ t > 0, IsReciprocalSpatialC2At uStar (xStarMoving t) t ∧
        reciprocalBoundaryFlux lam a uStar (xStarMoving t) t = Lm * (S t) ^ iExp * deriv S t) ∧
      (∀ t > 0, (uStar (xStarMoving t) t)⁻¹ = Pm * (S t) ^ jExp) ∧
      (∀ t > 0, IsReciprocalSpatialC2At uStar (xStarZero t) t ∧
        reciprocalBoundaryFlux lam a uStar (xStarZero t) t = H0 * (t + a) ^ kExp) := by rfl

section ReciprocalStefanTransfer

variable {lam a Lm Pm H0 iExp jExp kExp S0 : ℝ}
variable {S : ℝ → ℝ} {u uStar Xstar Xinv : ℝ → ℝ → ℝ} {D DStar : Set (ℝ × ℝ)}

/-- Strict monotonicity of `x ↦ Xstar x t` on `[0, S(t)]` when `[0, S(t)] × {t} ⊆ D` and `u > 0`
on `[0, S(t)]`. -/
theorem strictMonoOn_reciprocalCoord_of_pos
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    {t : ℝ} (hstrip : ∀ x ∈ Icc 0 (S t), (x, t) ∈ D) (hpos : ∀ x ∈ Icc 0 (S t), 0 < u x t) :
    StrictMonoOn (fun x ↦ Xstar x t) (Icc 0 (S t)) := by
  obtain ⟨_, _, hp3, _, _, hp6, _⟩ := isReciprocalCoordinatePairOn_iff.mp hpair
  have hd : ∀ x ∈ Icc 0 (S t), HasDerivAt (fun y ↦ Xstar y t) (u x t) x := fun x hx ↦
    (hasDerivAt_spatial_of_uncurry (hp3 _ (hstrip x hx))).congr_deriv
      (hp6 _ (hstrip x hx)).2.2.1
  exact strictMonoOn_of_deriv_pos (convex_Icc 0 (S t))
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
      have hmem := interior_Icc (a := 0) (b := S t) ▸ hx
      rw [(hd x (Ioo_subset_Icc_self hmem)).deriv]; exact hpos x (Ioo_subset_Icc_self hmem)

/-- Every point `q = (x^*, t^*)` in the reciprocal Stefan strip lies in `DStar` and maps via `Xinv`
into `Papers.arxiv_2508_17421.stefanInteriorDomain S`. -/
theorem mem_stefanInteriorDomain_inv_of_mem_reciprocalStefanInteriorDomain
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    (hS : ∀ t > 0, 0 < S t) (hstrip : ∀ t > 0, ∀ x ∈ Icc 0 (S t), (x, t) ∈ D) {q : ℝ × ℝ}
    (hq : q ∈ reciprocalStefanInteriorDomain (fun t ↦ Xstar 0 t) (fun t ↦ Xstar (S t) t)) :
    q ∈ DStar ∧ (Xinv q.1 q.2, q.2) ∈ stefanInteriorDomain S := by
  obtain ⟨hp1, _, hp3, _, _, _, _⟩ := isReciprocalCoordinatePairOn_iff.mp hpair
  obtain ⟨ht, hlt0, hltS⟩ := mem_reciprocalStefanInteriorDomain_iff.mp hq
  have hcont : ContinuousOn (fun y ↦ Xstar y q.2) (Icc 0 (S q.2)) := fun x hx ↦
    (hasDerivAt_spatial_of_uncurry (hp3 _ (hstrip q.2 ht x hx))).continuousAt.continuousWithinAt
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Ioo (hS q.2 ht).le hcont ⟨hlt0, hltS⟩
  have hx_D : (x, q.2) ∈ D := hstrip q.2 ht x (Ioo_subset_Icc_self hx_mem)
  have hq_eq : q = (Xstar x q.2, q.2) := Prod.ext hx_eq.symm rfl
  rw [hq_eq]; refine ⟨(hp1 _ hx_D).1, ?_⟩
  rw [(hp1 _ hx_D).2, mem_stefanInteriorDomain_iff]; exact ⟨ht, hx_mem.1, hx_mem.2⟩

/-- **General reciprocal transfer theorem for Stefan moving boundary problems.** -/
theorem isReciprocalStefanMovingBoundarySol_of_isStefanMovingBoundarySol (hopen : IsOpen DStar)
    (hpair : IsReciprocalCoordinatePairOn lam a u uStar Xstar Xinv D DStar)
    (hstrip : ∀ t > 0, ∀ x ∈ Icc 0 (S t), (x, t) ∈ D)
    (hpos : ∀ t > 0, ∀ x ∈ Icc 0 (S t), 0 < u x t)
    (hsol : IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u) :
    IsReciprocalStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S
      (fun t ↦ Xstar 0 t) (fun t ↦ Xstar (S t) t) uStar := by
  have hp1 := (isReciprocalCoordinatePairOn_iff.mp hpair).1
  have hS_pos : ∀ t > 0, 0 < S t := fun t ht ↦ hsol.boundary_pos ht
  have hmem : ∀ {q : ℝ × ℝ},
      q ∈ reciprocalStefanInteriorDomain (fun t ↦ Xstar 0 t) (fun t ↦ Xstar (S t) t) →
      q ∈ DStar ∧ (Xinv q.1 q.2, q.2) ∈ stefanInteriorDomain S := fun hq ↦
    mem_stefanInteriorDomain_inv_of_mem_reciprocalStefanInteriorDomain hpair hS_pos hstrip hq
  rw [isReciprocalStefanMovingBoundarySol_iff]
  refine ⟨hsol.pos_a, hsol.initial_boundary,
    fun t ht ↦ ⟨hsol.boundary_pos ht, hsol.differentiableAt_boundary ht⟩,
    fun t ht ↦ strictMonoOn_reciprocalCoord_of_pos hpair (hstrip t ht) (hpos t ht)
      ⟨le_rfl, (hS_pos t ht).le⟩ ⟨(hS_pos t ht).le, le_rfl⟩ (hS_pos t ht),
    isReciprocalEvolutionPDESolOn_of_modulatedThirdOrderPDE_sub hopen hpair
      (fun _ hq ↦ (hmem hq).1) (fun _ hq ↦ (hmem hq).2) hsol.pde_interior, ?_, ?_, ?_⟩
  · intro t ht
    have hpS : (S t, t) ∈ D := hstrip t ht (S t) ⟨(hS_pos t ht).le, le_rfl⟩
    have hqS : (Xstar (S t) t, t) ∈ DStar := (hp1 _ hpS).1
    refine ⟨?_, (reciprocalBoundaryFlux_eq hopen hpair hpS).trans (hsol.boundaryCondI ht)⟩
    rw [isReciprocalSpatialC2At_iff]
    exact ⟨hpair.ne_zero_star hqS, (hpair.hasDerivAt_spatial_uStar hopen hqS).differentiableAt,
      (hpair.hasDerivAt_reciprocalInnerDeriv_arg hopen hqS).differentiableAt⟩
  · intro t ht
    rw [hpair.reciprocal_field_forward_eq (hstrip t ht (S t) ⟨(hS_pos t ht).le, le_rfl⟩), inv_inv]
    exact hsol.boundaryCondII ht
  · intro t ht
    have hp0 : (0, t) ∈ D := hstrip t ht 0 ⟨le_rfl, (hS_pos t ht).le⟩
    have hq0 : (Xstar 0 t, t) ∈ DStar := (hp1 _ hp0).1
    refine ⟨?_, (reciprocalBoundaryFlux_eq hopen hpair hp0).trans (hsol.boundaryCondIII ht)⟩
    rw [isReciprocalSpatialC2At_iff]
    exact ⟨hpair.ne_zero_star hq0, (hpair.hasDerivAt_spatial_uStar hopen hq0).differentiableAt,
      (hpair.hasDerivAt_reciprocalInnerDeriv_arg hopen hq0).differentiableAt⟩

end ReciprocalStefanTransfer

/-! ### 2. Similarity Reciprocal Coordinate Construction (`profilePrimitive`) -/

/-- Antiderivative `∫ η in 0..ξ, Ψ η` of a profile `Ψ : ℝ → ℝ`. -/
noncomputable def profilePrimitive (Ψ : ℝ → ℝ) (ξ : ℝ) : ℝ := ∫ η in (0 : ℝ)..ξ, Ψ η

/-- Definitional unfolding of `Papers.arxiv_2508_17421.profilePrimitive`. -/
theorem profilePrimitive_def (Ψ : ℝ → ℝ) :
    profilePrimitive Ψ = fun ξ ↦ ∫ η in (0 : ℝ)..ξ, Ψ η := by rfl

@[simp, grind =] theorem profilePrimitive_apply (Ψ : ℝ → ℝ) (ξ : ℝ) :
    profilePrimitive Ψ ξ = ∫ η in (0 : ℝ)..ξ, Ψ η := by rfl

/-- Vanishing of `Papers.arxiv_2508_17421.profilePrimitive Ψ` at `0`. -/
@[grind =] theorem profilePrimitive_zero (Ψ : ℝ → ℝ) : profilePrimitive Ψ 0 = 0 := by
  rw [profilePrimitive_apply, intervalIntegral.integral_same]

/-- Strict derivative of `Papers.arxiv_2508_17421.profilePrimitive Ψ` when `Ψ` is continuous. -/
theorem hasStrictDerivAt_profilePrimitive {Ψ : ℝ → ℝ} (hcont : Continuous Ψ) (ξ : ℝ) :
    HasStrictDerivAt (profilePrimitive Ψ) (Ψ ξ) ξ := hcont.integral_hasStrictDerivAt 0 ξ

/-- Derivative of `Papers.arxiv_2508_17421.profilePrimitive Ψ` when `Ψ` is continuous. -/
theorem hasDerivAt_profilePrimitive {Ψ : ℝ → ℝ} (hcont : Continuous Ψ) (ξ : ℝ) :
    HasDerivAt (profilePrimitive Ψ) (Ψ ξ) ξ :=
  (hasStrictDerivAt_profilePrimitive hcont ξ).hasDerivAt

@[simp, grind =] theorem deriv_profilePrimitive {Ψ : ℝ → ℝ} (hcont : Continuous Ψ) (ξ : ℝ) :
    deriv (profilePrimitive Ψ) ξ = Ψ ξ := (hasDerivAt_profilePrimitive hcont ξ).deriv

/-- Smoothness (`ContDiff ℝ ∞`) of `Papers.arxiv_2508_17421.profilePrimitive Ψ` when `Ψ` is
smooth. -/
theorem contDiff_profilePrimitive {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) :
    ContDiff ℝ ∞ (profilePrimitive Ψ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun ξ ↦ (hasDerivAt_profilePrimitive hΨ.continuous ξ).differentiableAt, ?_⟩
  simpa only [funext (deriv_profilePrimitive hΨ.continuous)] using hΨ

/-- Strict monotonicity of `Papers.arxiv_2508_17421.profilePrimitive Ψ` when `Ψ` is continuous
and positive. -/
theorem strictMono_profilePrimitive {Ψ : ℝ → ℝ} (hcont : Continuous Ψ)
    (hpos : ∀ ξ : ℝ, 0 < Ψ ξ) : StrictMono (profilePrimitive Ψ) :=
  strictMono_of_deriv_pos fun ξ ↦ by rw [deriv_profilePrimitive hcont ξ]; exact hpos ξ

/-- Positivity `0 < profilePrimitive Ψ γ` for `0 < γ` when `Ψ` is continuous and positive. -/
theorem profilePrimitive_pos {Ψ : ℝ → ℝ} (hcont : Continuous Ψ)
    (hpos : ∀ ξ : ℝ, 0 < Ψ ξ) {gamma : ℝ} (hgamma : 0 < gamma) : 0 < profilePrimitive Ψ gamma := by
  simpa only [profilePrimitive_zero] using strictMono_profilePrimitive hcont hpos hgamma

/-- Openness of `Set.range (profilePrimitive Ψ)` when `Ψ` is continuous and positive. -/
theorem isOpen_range_profilePrimitive {Ψ : ℝ → ℝ} (hcont : Continuous Ψ)
    (hpos : ∀ ξ : ℝ, 0 < Ψ ξ) : IsOpen (Set.range (profilePrimitive Ψ)) :=
  (isOpenMap_of_hasStrictDerivAt (hasStrictDerivAt_profilePrimitive hcont)
    (fun ξ ↦ (hpos ξ).ne')).isOpen_range

/-- Inverse of `Papers.arxiv_2508_17421.profilePrimitive Ψ` on `Set.range (profilePrimitive Ψ)`
(returning `0` off the range). -/
noncomputable def profilePrimitiveInv (Ψ : ℝ → ℝ) (w : ℝ) : ℝ := by
  classical exact if hw : w ∈ Set.range (profilePrimitive Ψ) then hw.choose else 0

/-- Definitional unfolding of `Papers.arxiv_2508_17421.profilePrimitiveInv`. -/
theorem profilePrimitiveInv_def (Ψ : ℝ → ℝ) :
    profilePrimitiveInv Ψ = fun w ↦ by
      classical exact if hw : w ∈ Set.range (profilePrimitive Ψ) then hw.choose else 0 := by rfl

/-- Right-inverse identity `profilePrimitive Ψ (profilePrimitiveInv Ψ w) = w` on the range. -/
@[grind =] theorem profilePrimitive_profilePrimitiveInv {Ψ : ℝ → ℝ} {w : ℝ}
    (hw : w ∈ Set.range (profilePrimitive Ψ)) :
    profilePrimitive Ψ (profilePrimitiveInv Ψ w) = w := by
  classical simp only [profilePrimitiveInv, hw, ↓reduceDIte]; exact hw.choose_spec

/-- Left-inverse identity `profilePrimitiveInv Ψ (profilePrimitive Ψ ξ) = ξ` for positive `Ψ`. -/
@[grind =] theorem profilePrimitiveInv_profilePrimitive {Ψ : ℝ → ℝ}
    (hcont : Continuous Ψ) (hpos : ∀ ξ : ℝ, 0 < Ψ ξ) (ξ : ℝ) :
    profilePrimitiveInv Ψ (profilePrimitive Ψ ξ) = ξ :=
  (strictMono_profilePrimitive hcont hpos).injective (profilePrimitive_profilePrimitiveInv ⟨ξ, rfl⟩)

/-- Derivative of `Papers.arxiv_2508_17421.profilePrimitiveInv Ψ` at
`w ∈ Set.range (profilePrimitive Ψ)`. -/
theorem hasDerivAt_profilePrimitiveInv {Ψ : ℝ → ℝ} (hcont : Continuous Ψ)
    (hpos : ∀ ξ : ℝ, 0 < Ψ ξ) {w : ℝ} (hw : w ∈ Set.range (profilePrimitive Ψ)) :
    HasDerivAt (profilePrimitiveInv Ψ) ((Ψ (profilePrimitiveInv Ψ w))⁻¹) w := by
  let ξ := profilePrimitiveInv Ψ w
  have hlocal : HasStrictDerivAt (profilePrimitiveInv Ψ) ((Ψ ξ)⁻¹) w := by
    rw [← profilePrimitive_profilePrimitiveInv hw]
    exact (hasStrictDerivAt_profilePrimitive hcont ξ).to_local_left_inverse (hpos ξ).ne'
      (Filter.Eventually.of_forall fun η ↦ profilePrimitiveInv_profilePrimitive hcont hpos η)
  exact hlocal.hasDerivAt

/-- Differentiability of `Papers.arxiv_2508_17421.profilePrimitiveInv Ψ` at
`w ∈ Set.range (profilePrimitive Ψ)`. -/
theorem differentiableAt_profilePrimitiveInv {Ψ : ℝ → ℝ} (hcont : Continuous Ψ)
    (hpos : ∀ ξ : ℝ, 0 < Ψ ξ) {w : ℝ} (hw : w ∈ Set.range (profilePrimitive Ψ)) :
    DifferentiableAt ℝ (profilePrimitiveInv Ψ) w :=
  (hasDerivAt_profilePrimitiveInv hcont hpos hw).differentiableAt

/-- Smoothness (`ContDiffOn ℝ ∞`) of `Papers.arxiv_2508_17421.profilePrimitiveInv Ψ` on
`Set.range (profilePrimitive Ψ)` when `Ψ` is smooth and everywhere positive. -/
theorem contDiffOn_profilePrimitiveInv {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ ξ : ℝ, 0 < Ψ ξ) :
    ContDiffOn ℝ ∞ (profilePrimitiveInv Ψ) (Set.range (profilePrimitive Ψ)) := by
  have hopen := isOpen_range_profilePrimitive hΨ.continuous hpos
  have hdiff : DifferentiableOn ℝ (profilePrimitiveInv Ψ) (Set.range (profilePrimitive Ψ)) :=
    fun _ hw ↦ (differentiableAt_profilePrimitiveInv hΨ.continuous hpos hw).differentiableWithinAt
  rw [contDiffOn_infty]; intro n; induction n with
  | zero => exact contDiffOn_zero.mpr hdiff.continuousOn
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    refine ⟨hdiff, fun hω ↦ by simp at hω, ?_⟩
    exact (((hΨ.of_le (by simp)).comp_contDiffOn ih).inv fun _ _ ↦ (hpos _).ne').congr
      fun _ hw ↦ (hasDerivAt_profilePrimitiveInv hΨ.continuous hpos hw).deriv

/-- Reciprocal spatial coordinate map
`Xstar(x, t) = c₀ - ζ log(t + a) + ∫_0^{x / (t + a)^{1 / 3}} Ψ(η) dη`. -/
noncomputable def similarityReciprocalCoord (a zeta c₀ : ℝ) (Ψ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  c₀ - zeta * Real.log (t + a) + profilePrimitive Ψ (ermakovSimilarityVar a x t)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.similarityReciprocalCoord`. -/
theorem similarityReciprocalCoord_def (a zeta c₀ : ℝ) (Ψ : ℝ → ℝ) :
    similarityReciprocalCoord a zeta c₀ Ψ = fun x t ↦
      c₀ - zeta * Real.log (t + a) + profilePrimitive Ψ (ermakovSimilarityVar a x t) := by rfl

@[simp, grind =] theorem similarityReciprocalCoord_apply (a zeta c₀ : ℝ) (Ψ : ℝ → ℝ) (x t : ℝ) :
    similarityReciprocalCoord a zeta c₀ Ψ x t =
      c₀ - zeta * Real.log (t + a) + profilePrimitive Ψ (ermakovSimilarityVar a x t) := by rfl

/-- Explicit inverse spatial coordinate map
`Xinv(x^*, t^*) = (t^* + a)^{1 / 3} * profilePrimitiveInv Ψ (x^* - c₀ + ζ log(t^* + a))`. -/
noncomputable def similarityReciprocalInv (a zeta c₀ : ℝ) (Ψ : ℝ → ℝ) (xStar tStar : ℝ) : ℝ :=
  (tStar + a) ^ (1 / 3 : ℝ) * profilePrimitiveInv Ψ (xStar - c₀ + zeta * Real.log (tStar + a))

/-- Definitional unfolding of `Papers.arxiv_2508_17421.similarityReciprocalInv`. -/
theorem similarityReciprocalInv_def (a zeta c₀ : ℝ) (Ψ : ℝ → ℝ) :
    similarityReciprocalInv a zeta c₀ Ψ = fun xStar tStar ↦
      (tStar + a) ^ (1 / 3 : ℝ) *
        profilePrimitiveInv Ψ (xStar - c₀ + zeta * Real.log (tStar + a)) := by rfl

@[simp, grind =] theorem similarityReciprocalInv_apply (a zeta c₀ : ℝ) (Ψ : ℝ → ℝ)
    (xStar tStar : ℝ) :
    similarityReciprocalInv a zeta c₀ Ψ xStar tStar =
      (tStar + a) ^ (1 / 3 : ℝ) *
        profilePrimitiveInv Ψ (xStar - c₀ + zeta * Real.log (tStar + a)) := by rfl

/-- Reciprocal field `u^*(x^*, t^*) = (u(Xinv(x^*, t^*), t^*))⁻¹` for
`u = ermakovSimilarityAnsatz a Ψ`. -/
noncomputable def similarityReciprocalField (a zeta c₀ : ℝ) (Ψ : ℝ → ℝ) (xStar tStar : ℝ) : ℝ :=
  (ermakovSimilarityAnsatz a Ψ (similarityReciprocalInv a zeta c₀ Ψ xStar tStar) tStar)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2508_17421.similarityReciprocalField`. -/
theorem similarityReciprocalField_def (a zeta c₀ : ℝ) (Ψ : ℝ → ℝ) :
    similarityReciprocalField a zeta c₀ Ψ = fun xStar tStar ↦
      (ermakovSimilarityAnsatz a Ψ
        (similarityReciprocalInv a zeta c₀ Ψ xStar tStar) tStar)⁻¹ := by rfl

@[simp, grind =] theorem similarityReciprocalField_apply (a zeta c₀ : ℝ) (Ψ : ℝ → ℝ)
    (xStar tStar : ℝ) :
    similarityReciprocalField a zeta c₀ Ψ xStar tStar =
      (ermakovSimilarityAnsatz a Ψ
        (similarityReciprocalInv a zeta c₀ Ψ xStar tStar) tStar)⁻¹ := by rfl

/-- Reciprocal space-time domain
`{(x^*, t^*) | 0 < t^* + a ∧ x^* - c₀ + ζ log(t^* + a) ∈ Set.range (profilePrimitive Ψ)}`. -/
def similarityReciprocalDomain (a zeta c₀ : ℝ) (Ψ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 < q.2 + a ∧ q.1 - c₀ + zeta * Real.log (q.2 + a) ∈ Set.range (profilePrimitive Ψ)}

/-- Definitional unfolding of `Papers.arxiv_2508_17421.similarityReciprocalDomain`. -/
theorem similarityReciprocalDomain_def (a zeta c₀ : ℝ) (Ψ : ℝ → ℝ) :
    similarityReciprocalDomain a zeta c₀ Ψ =
      {q : ℝ × ℝ |
        0 < q.2 + a ∧
          q.1 - c₀ + zeta * Real.log (q.2 + a) ∈ Set.range (profilePrimitive Ψ)} := by rfl

@[simp, grind =] theorem mem_similarityReciprocalDomain_iff {a zeta c₀ : ℝ} {Ψ : ℝ → ℝ}
    {q : ℝ × ℝ} :
    q ∈ similarityReciprocalDomain a zeta c₀ Ψ ↔
      0 < q.2 + a ∧
        q.1 - c₀ + zeta * Real.log (q.2 + a) ∈ Set.range (profilePrimitive Ψ) := by rfl

/-- Openness of `Papers.arxiv_2508_17421.similarityReciprocalDomain` when `Ψ` is continuous and
everywhere positive. -/
theorem isOpen_similarityReciprocalDomain (a zeta c₀ : ℝ) {Ψ : ℝ → ℝ}
    (hcont : Continuous Ψ) (hpos : ∀ ξ : ℝ, 0 < Ψ ξ) :
    IsOpen (similarityReciprocalDomain a zeta c₀ Ψ) := by
  have h1 : IsOpen {q : ℝ × ℝ | 0 < q.2 + a} :=
    isOpen_lt continuous_const (continuous_snd.add continuous_const)
  have hcont_arg : ContinuousOn
      (fun q : ℝ × ℝ ↦ q.1 - c₀ + zeta * Real.log (q.2 + a)) {q : ℝ × ℝ | 0 < q.2 + a} :=
    (continuous_fst.continuousOn.sub continuousOn_const).add
      (continuousOn_const.mul (ContinuousOn.log (continuous_snd.continuousOn.add continuousOn_const)
        fun _ hq ↦ ne_of_gt hq))
  convert hcont_arg.isOpen_inter_preimage h1 (isOpen_range_profilePrimitive hcont hpos) using 1
  ext q; simp only [mem_similarityReciprocalDomain_iff, mem_inter_iff, mem_ofPred_eq, mem_preimage]

/-- Closed-strip containment: for `0 ≤ γ` and `0 < t + a`, every
`x^* ∈ [Xstar 0 t, Xstar (S t) t]` satisfies
`(x^*, t) ∈ Papers.arxiv_2508_17421.similarityReciprocalDomain`. -/
theorem closedStrip_subset_similarityReciprocalDomain {a zeta c₀ gamma t xStar : ℝ} {Ψ : ℝ → ℝ}
    (hcont : Continuous Ψ) (hgamma : 0 ≤ gamma) (ht : 0 < t + a)
    (hx : xStar ∈ Icc (similarityReciprocalCoord a zeta c₀ Ψ 0 t)
      (similarityReciprocalCoord a zeta c₀ Ψ (similarityMovingBoundary gamma a t) t)) :
    (xStar, t) ∈ similarityReciprocalDomain a zeta c₀ Ψ := by
  refine ⟨ht, ?_⟩
  have h0 : similarityReciprocalCoord a zeta c₀ Ψ 0 t - c₀ + zeta * Real.log (t + a) =
      profilePrimitive Ψ 0 := by
    rw [similarityReciprocalCoord_apply, ermakovSimilarityVar_zero_left]; ring
  have h1 : similarityReciprocalCoord a zeta c₀ Ψ (similarityMovingBoundary gamma a t) t - c₀ +
      zeta * Real.log (t + a) = profilePrimitive Ψ gamma := by
    rw [similarityReciprocalCoord_apply, ermakovSimilarityVar_similarityMovingBoundary ht]; ring
  have hmem : xStar - c₀ + zeta * Real.log (t + a) ∈
      Icc (profilePrimitive Ψ 0) (profilePrimitive Ψ gamma) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont_p : Continuous (profilePrimitive Ψ) :=
    continuous_iff_continuousAt.mpr fun ξ ↦ (hasDerivAt_profilePrimitive hcont ξ).continuousAt
  obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc hgamma hcont_p.continuousOn hmem
  exact ⟨ξ, hξ⟩

private lemma differentiableAt_time_add_const_uncurry (a : ℝ) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2 + a) p :=
  differentiableAt_snd.add (differentiableAt_const a)

private lemma differentiableAt_ermakovSimilarityVar_uncurry {a : ℝ} {p : ℝ × ℝ}
    (ht : 0 < p.2 + a) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ ermakovSimilarityVar a q.1 q.2) p := by
  have hfst : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1) p := differentiableAt_fst
  have hpow : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (q.2 + a) ^ (-1 / 3 : ℝ)) p :=
    (differentiableAt_time_add_const_uncurry a p).rpow_const (Or.inl ht.ne')
  refine (hfst.mul hpow).congr_of_eventuallyEq ?_
  filter_upwards [(differentiableAt_time_add_const_uncurry a p).continuousAt.eventually
    (lt_mem_nhds ht)] with q hq
  dsimp only [Pi.mul_apply]
  rw [ermakovSimilarityVar_apply, div_eq_mul_inv, ← Real.rpow_neg hq.le]
  congr 2; norm_num

private lemma partialX_similarityReciprocalCoord {a zeta c₀ : ℝ} {Ψ : ℝ → ℝ}
    (hcont : Continuous Ψ) {x t : ℝ} (ht : 0 < t + a) :
    partialX (similarityReciprocalCoord a zeta c₀ Ψ) x t = ermakovSimilarityAnsatz a Ψ x t := by
  have hvar : HasDerivAt (fun y ↦ ermakovSimilarityVar a y t) (1 / (t + a) ^ (1 / 3 : ℝ)) x := by
    simpa only [ermakovSimilarityVar_apply, id_eq] using
      (hasDerivAt_id x).div_const ((t + a) ^ (1 / 3 : ℝ))
  have hcomp : HasDerivAt (fun y ↦ profilePrimitive Ψ (ermakovSimilarityVar a y t))
      (Ψ (ermakovSimilarityVar a x t) * (1 / (t + a) ^ (1 / 3 : ℝ))) x := by
    simpa only [Function.comp_def] using
      (hasDerivAt_profilePrimitive hcont (ermakovSimilarityVar a x t)).comp x hvar
  have hadd : HasDerivAt (fun y ↦ similarityReciprocalCoord a zeta c₀ Ψ y t)
      (Ψ (ermakovSimilarityVar a x t) * (1 / (t + a) ^ (1 / 3 : ℝ))) x :=
    hcomp.const_add (c₀ - zeta * Real.log (t + a))
  rw [partialX_apply, hadd.deriv, ermakovSimilarityAnsatz_apply,
    show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg ht.le]; ring

private lemma partialT_similarityReciprocalCoord {lam zeta a c₀ : ℝ} {Ψ : ℝ → ℝ}
    (hΨ : IsZetaReducedSol lam zeta Ψ) (hcont : Continuous Ψ) {x t : ℝ} (ht : 0 < t + a) :
    partialT (similarityReciprocalCoord a zeta c₀ Ψ) x t =
      reciprocalFlux lam a (ermakovSimilarityAnsatz a Ψ) x t := by
  have hΨ' := isZetaReducedSol_iff.mp hΨ
  let ξ := ermakovSimilarityVar a x t
  have hshift : HasDerivAt (fun τ : ℝ ↦ τ + a) 1 t := by simpa using (hasDerivAt_id t).add_const a
  have hlog : HasDerivAt (fun τ ↦ c₀ - zeta * Real.log (τ + a)) (-zeta * (t + a)⁻¹) t :=
    (((hshift.log ht.ne').const_mul zeta).const_sub c₀).congr_deriv (by ring)
  have hrpow := (hshift.rpow_const (p := (-1 / 3 : ℝ)) (Or.inl ht.ne')).congr_deriv
    (by rw [show (-1 / 3 : ℝ) - 1 = -4 / 3 by norm_num]; ring :
      1 * (-1 / 3 : ℝ) * (t + a) ^ ((-1 / 3 : ℝ) - 1) = (-1 / 3 : ℝ) * (t + a) ^ (-4 / 3 : ℝ))
  have hvar : HasDerivAt (fun τ ↦ ermakovSimilarityVar a x τ)
      ((-1 / 3 : ℝ) * x * (t + a) ^ (-4 / 3 : ℝ)) t := by
    refine ((hrpow.const_mul x).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [hshift.continuousAt.eventually (lt_mem_nhds ht)] with τ hτ
    rw [ermakovSimilarityVar_apply, div_eq_mul_inv, ← Real.rpow_neg hτ.le]; congr 2; norm_num
  have hprim : HasDerivAt (fun τ ↦ profilePrimitive Ψ (ermakovSimilarityVar a x τ))
      (Ψ ξ * ((-1 / 3 : ℝ) * x * (t + a) ^ (-4 / 3 : ℝ))) t := by
    simpa only [Function.comp_def] using (hasDerivAt_profilePrimitive hcont ξ).comp t hvar
  have htot : HasDerivAt (fun τ ↦ similarityReciprocalCoord a zeta c₀ Ψ x τ)
      (-zeta * (t + a)⁻¹ + Ψ ξ * ((-1 / 3 : ℝ) * x * (t + a) ^ (-4 / 3 : ℝ))) t :=
    hlog.add hprim
  have hc2 : IsSpatiallyC2At (ermakovSimilarityAnsatz a Ψ) x t :=
    (isSpatiallyC2At_ermakovSimilarityAnsatz_iff ht).mpr ⟨(hΨ' ξ).2.1, (hΨ' ξ).2.2.1⟩
  have hzeta : deriv (deriv Ψ) ξ - (lam / 3) * (Ψ ξ) ^ (-3 : ℤ) = (1 / 3) * ξ * Ψ ξ + zeta := by
    linarith [(hΨ' ξ).2.2.2]
  have hpow : (t + a) ^ (-4 / 3 : ℝ) = (t + a)⁻¹ * ((t + a) ^ (1 / 3 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1; norm_num
  rw [partialT_apply, htot.deriv, reciprocalFlux_eq_neg_spatialFlux,
    spatialFlux_ermakovSimilarityAnsatz ht hc2, hzeta, hpow]
  dsimp only [ξ]
  rw [ermakovSimilarityVar_apply]
  ring

/-- **Explicit similarity reciprocal coordinate pair verification.** For any global `ζ`-reduced
solution `Ψ` (`Papers.arxiv_2508_17421.IsZetaReducedSol lam zeta Ψ`) that is everywhere positive
and any `a, c₀ : ℝ`, `similarityReciprocalCoord a zeta c₀ Ψ` and
`similarityReciprocalInv a zeta c₀ Ψ` form a genuine
`Papers.arxiv_2508_17421.IsReciprocalCoordinatePairOn` between `{p | 0 < p.2 + a}` and
`similarityReciprocalDomain a zeta c₀ Ψ`. -/
theorem isReciprocalCoordinatePairOn_similarityReciprocalCoord
    {lam zeta a c₀ : ℝ} {Ψ : ℝ → ℝ}
    (hΨ : IsZetaReducedSol lam zeta Ψ) (hpos : ∀ ξ : ℝ, 0 < Ψ ξ) :
    IsReciprocalCoordinatePairOn lam a (ermakovSimilarityAnsatz a Ψ)
      (similarityReciprocalField a zeta c₀ Ψ)
      (similarityReciprocalCoord a zeta c₀ Ψ)
      (similarityReciprocalInv a zeta c₀ Ψ)
      {p : ℝ × ℝ | 0 < p.2 + a} (similarityReciprocalDomain a zeta c₀ Ψ) := by
  have hΨ' := isZetaReducedSol_iff.mp hΨ
  have hdiffΨ : Differentiable ℝ Ψ := fun ξ ↦ (hΨ' ξ).2.1
  have hcontΨ : Continuous Ψ := hdiffΨ.continuous
  rw [isReciprocalCoordinatePairOn_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ rfl⟩
  · intro p hp
    have ht : 0 < p.2 + a := hp
    refine ⟨⟨ht, ⟨ermakovSimilarityVar a p.1 p.2, by rw [similarityReciprocalCoord_apply]; ring⟩⟩,
      ?_⟩
    rw [similarityReciprocalInv_apply, similarityReciprocalCoord_apply,
      show c₀ - zeta * Real.log (p.2 + a) + profilePrimitive Ψ (ermakovSimilarityVar a p.1 p.2) -
        c₀ + zeta * Real.log (p.2 + a) =
        profilePrimitive Ψ (ermakovSimilarityVar a p.1 p.2) by ring,
      profilePrimitiveInv_profilePrimitive hcontΨ hpos, ermakovSimilarityVar_apply,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos ht (1 / 3 : ℝ)).ne']
  · rintro q ⟨ht, hw⟩
    refine ⟨ht, ?_⟩
    rw [similarityReciprocalCoord_apply, similarityReciprocalInv_apply,
      mul_comm ((q.2 + a) ^ (1 / 3 : ℝ)), ermakovSimilarityVar_mul_rpow ht,
      profilePrimitive_profilePrimitiveInv hw]; ring
  · intro p hp
    have ht : 0 < p.2 + a := hp
    exact ((differentiableAt_const c₀).sub ((differentiableAt_const zeta).mul
      ((differentiableAt_time_add_const_uncurry a p).log ht.ne'))).add
      ((hasDerivAt_profilePrimitive hcontΨ _).differentiableAt.comp p
        (differentiableAt_ermakovSimilarityVar_uncurry ht))
  · rintro q ⟨ht, hw⟩
    have hpow : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ (r.2 + a) ^ (1 / 3 : ℝ)) q :=
      (differentiableAt_time_add_const_uncurry a q).rpow_const (Or.inl ht.ne')
    have harg : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ r.1 - c₀ + zeta * Real.log (r.2 + a)) q :=
      (differentiableAt_fst.sub (differentiableAt_const c₀)).add
        ((differentiableAt_const zeta).mul
          ((differentiableAt_time_add_const_uncurry a q).log ht.ne'))
    have hcomp : DifferentiableAt ℝ
        (fun r : ℝ × ℝ ↦ profilePrimitiveInv Ψ (r.1 - c₀ + zeta * Real.log (r.2 + a))) q := by
      simpa only [Function.comp_def] using
        (differentiableAt_profilePrimitiveInv hcontΨ hpos hw).comp q harg
    exact hpow.mul hcomp
  · intro p hp
    have ht : 0 < p.2 + a := hp
    have hfun : Function.uncurry (ermakovSimilarityAnsatz a Ψ) =
        fun q : ℝ × ℝ ↦ (q.2 + a) ^ (-1 / 3 : ℝ) * Ψ (ermakovSimilarityVar a q.1 q.2) := by
      funext q; exact ermakovSimilarityAnsatz_apply a Ψ q.1 q.2
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact ((differentiableAt_time_add_const_uncurry a p).rpow_const (Or.inl ht.ne')).mul
        ((hdiffΨ _).comp p (differentiableAt_ermakovSimilarityVar_uncurry ht))
    · rw [isSpatiallyC2At_ermakovSimilarityAnsatz_iff ht]; exact ⟨(hΨ' _).2.1, (hΨ' _).2.2.1⟩
  · intro p hp
    have ht : 0 < p.2 + a := hp
    refine ⟨ht, ?_, partialX_similarityReciprocalCoord hcontΨ ht,
      partialT_similarityReciprocalCoord hΨ hcontΨ ht⟩
    rw [ermakovSimilarityAnsatz_apply]
    exact mul_ne_zero (Real.rpow_pos_of_pos ht (-1 / 3 : ℝ)).ne' (hpos _).ne'

end Papers.arxiv_2508_17421
