module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jamróz and Rafał Kucharski,
   "Detection of coordinated fleet vehicles in route choice urban games. Part I. Inverse fleet
   assignment theory", arXiv:2506.22966 (v1), https://arxiv.org/abs/2506.22966. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2506_22966.Convexity
public import Papers.arxiv_2506_22966.InverseTheorem

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Link-Additive Travel Systems and Inverse Link-Flow Uniqueness

This module develops the calculus and inverse fleet assignment theory for separable and dependent
link-additive urban travel systems. We formalize linear dependence and independence of routes,
link-flow invariance of the myopic fleet objective, the explicit rank-one decomposition of the
route-delay Jacobian, characterizations of positive semidefiniteness and positive definiteness,
and inverse fleet link-flow uniqueness on networks with linearly dependent routes and weakly
interdependent link delays.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2506.22966»`:

* `Papers.«arxiv-2506.22966».RoutesLinearlyDependent`,
  `Papers.«arxiv-2506.22966».RoutesLinearlyIndependent`: kernel characterization of linearly
  dependent and linearly independent route sets, equivalence with
  `LinearIndependent ℝ (fun r α ↦ I r α)`, and linear dependence when the number of routes exceeds
  the number of links (`Papers.«arxiv-2506.22966».routesLinearlyDependent_of_card_lt`).
* `Papers.«arxiv-2506.22966».routeToLink_sub_eq_of_eq`,
  `Papers.«arxiv-2506.22966».fleetObj_depLinkRouteDelay_congr`,
  `Papers.«arxiv-2506.22966».fleetObj_indepLinkRouteDelay_congr`: link-flow invariance of residual
  HDV link flows and of the fleet objective.
* `Papers.«arxiv-2506.22966».diagLinkOp`,
  `Papers.«arxiv-2506.22966».hasFDerivAt_indepLinkDelayVec`,
  `Papers.«arxiv-2506.22966».fderiv_indepLinkDelayVec`,
  `Papers.«arxiv-2506.22966».isPosDefOp_fderiv_indepLinkDelayVec_iff`: diagonal Fréchet derivative
  of separable link delays and positive-definiteness criterion.
* `Papers.«arxiv-2506.22966».linkRankOneOp`,
  `Papers.«arxiv-2506.22966».hasFDerivAt_indepLinkRouteDelay`,
  `Papers.«arxiv-2506.22966».fderiv_indepLinkRouteDelay`,
  `Papers.«arxiv-2506.22966».inner_fderiv_indepLinkRouteDelay`,
  `Papers.«arxiv-2506.22966».inner_fderiv_indepLinkRouteDelay_nonneg`,
  `Papers.«arxiv-2506.22966».isPosDefOp_fderiv_indepLinkRouteDelay_iff`: rank-one link operators,
  explicit route-delay Jacobian, self-adjointness, positive semidefiniteness, and equivalence
  between positive definiteness and route linear independence.
* `Papers.«arxiv-2506.22966».routeToLink_eq_of_mem_localRouteFleetAssign_indepLinkRouteDelay`,
  `Papers.«arxiv-2506.22966».routeToLink_eq_of_mem_routeFleetAssign_indepLinkRouteDelay`,
  `Papers.«arxiv-2506.22966».routeToLink_eq_of_same_total_linkFlow`: inverse fleet link-flow
  uniqueness on networks with linearly dependent routes at prescribed total route flow or
  prescribed total link flow.
* `Papers.«arxiv-2506.22966».eq_of_mem_linkFleetAssign_sub`,
  `Papers.«arxiv-2506.22966».subsingleton_inverse_linkFleetAssign`: inverse link-flow uniqueness for
  dependent link-additive systems under positive-definite link-delay Jacobian.

## Source correspondence

Formalizes Section 3.2 (`\label{def_linkadditive}`, Proposition 26 `\label{Prop_SLF}`, Eq. (7)
`\label{eq_objlink}`, Proposition 27 `\label{Prop_grad}`, Theorem 28 `\label{th_inverselindep}`,
`\label{def_deplinkadd}`, Theorem 31 `\label{th_inverselinkadd}`, Corollary 32) and Appendix C.2
Proposition 51 (`\label{Prop_exceeds}`) of `arXiv:2506.22966v1` in
`namespace Papers.«arxiv-2506.22966»`:

* Definition 25 and Proposition 51 (`\label{Prop_exceeds}`): `RoutesLinearlyDependent`,
  `RoutesLinearlyIndependent`, `routesLinearlyIndependent_iff_linearIndependent`,
  `routesLinearlyDependent_of_card_lt`.
* Proposition 26 (`\label{Prop_SLF}`, `\label{eq_objlink}`): `fleetObj_indepLinkRouteDelay_eq`
  (in `Papers.«arxiv-2506.22966».Defs`), `routeToLink_sub_eq_of_eq`,
  `fleetObj_depLinkRouteDelay_congr`, `fleetObj_indepLinkRouteDelay_congr`,
  `fleetObj_sub_indepLinkRouteDelay_congr`.
* Proposition 27 (`\label{Prop_grad}`): `linkRankOneOp`, `hasFDerivAt_indepLinkRouteDelay`,
  `inner_fderiv_indepLinkRouteDelay`, `adjoint_fderiv_indepLinkRouteDelay`,
  `inner_fderiv_indepLinkRouteDelay_nonneg`, `isPosDefOp_fderiv_indepLinkRouteDelay_iff`.
* Theorem 28 (`\label{th_inverselindep}`):
  `not_isPosDefOp_fderiv_indepLinkRouteDelay_of_dependent`,
  `nonunique_inverse_linkFlow_const_delay`,
  `routeToLink_eq_of_mem_localRouteFleetAssign_indepLinkRouteDelay`,
  `routeToLink_eq_of_mem_routeFleetAssign_indepLinkRouteDelay`,
  `subsingleton_image_routeToLink_inverseCRVSet`, `routeToLink_eq_of_same_total_linkFlow`.
* Theorem 31 (`\label{th_inverselinkadd}`) and Corollary 32: `diagLinkOp`,
  `fderiv_indepLinkDelayVec`, `isPosDefOp_fderiv_indepLinkDelayVec_iff`,
  `eq_of_mem_linkFleetAssign_sub`, `subsingleton_inverse_linkFleetAssign`,
  `subsingleton_inverse_linkFleetAssign_indepLinkDelayVec`.
-/

@[expose] public section

namespace Papers.arxiv_2506_22966

open Filter Set WithLp
open scoped Topology

/-! ### 1. Linearly dependent vs. independent routes and link-flow invariance -/

section RouteDependence

variable {R A : Type*} [Fintype R] [Fintype A]

/-- Routes indexed by `R` with route-link matrix `I : Matrix R A ℝ` are linearly dependent if there
exists a nonzero vector `v : EuclideanSpace ℝ R` in the kernel of `routeToLink I`. -/
def RoutesLinearlyDependent (I : Matrix R A ℝ) : Prop :=
  ∃ v : EuclideanSpace ℝ R, v ≠ 0 ∧ routeToLink I v = 0

theorem routesLinearlyDependent_def (I : Matrix R A ℝ) :
    RoutesLinearlyDependent I = ∃ v : EuclideanSpace ℝ R, v ≠ 0 ∧ routeToLink I v = 0 := rfl

@[simp, grind =]
theorem routesLinearlyDependent_iff {I : Matrix R A ℝ} :
    RoutesLinearlyDependent I ↔ ∃ v : EuclideanSpace ℝ R, v ≠ 0 ∧ routeToLink I v = 0 := Iff.rfl

/-- Coordinate-sum characterization of `RoutesLinearlyDependent`: there exists `v ≠ 0` such that
`∑ r, v_r * I r α = 0` for every link `α`. -/
theorem routesLinearlyDependent_iff_sum {I : Matrix R A ℝ} :
    RoutesLinearlyDependent I ↔
      ∃ v : EuclideanSpace ℝ R, v ≠ 0 ∧ ∀ α : A, ∑ r : R, v.ofLp r * I r α = 0 := by
  rw [routesLinearlyDependent_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [PiLp.ext_iff]
  refine forall_congr' fun α ↦ ?_
  simp only [routeToLink_ofLp_apply, PiLp.zero_apply]
  exact ⟨fun h ↦ by simpa [mul_comm] using h, fun h ↦ by simpa [mul_comm] using h⟩

/-- Routes indexed by `R` with route-link matrix `I : Matrix R A ℝ` are linearly independent if
`routeToLink I` has trivial kernel (`routeToLink I v = 0 → v = 0`). -/
def RoutesLinearlyIndependent (I : Matrix R A ℝ) : Prop :=
  ∀ v : EuclideanSpace ℝ R, routeToLink I v = 0 → v = 0

theorem routesLinearlyIndependent_def (I : Matrix R A ℝ) :
    RoutesLinearlyIndependent I = ∀ v : EuclideanSpace ℝ R, routeToLink I v = 0 → v = 0 := rfl

@[simp, grind =]
theorem routesLinearlyIndependent_iff {I : Matrix R A ℝ} :
    RoutesLinearlyIndependent I ↔ ∀ v : EuclideanSpace ℝ R, routeToLink I v = 0 → v = 0 := Iff.rfl

/-- `RoutesLinearlyIndependent I` is equivalent to injectivity of `routeToLink I`. -/
theorem routesLinearlyIndependent_iff_injective {I : Matrix R A ℝ} :
    RoutesLinearlyIndependent I ↔ Function.Injective (routeToLink I) :=
  (injective_iff_map_eq_zero (routeToLink I)).symm

/-- Routes are linearly independent if and only if they are not linearly dependent. -/
theorem routesLinearlyIndependent_iff_not_dependent {I : Matrix R A ℝ} :
    RoutesLinearlyIndependent I ↔ ¬ RoutesLinearlyDependent I := by
  rw [routesLinearlyIndependent_iff, routesLinearlyDependent_iff]
  exact ⟨fun h ⟨v, hv, hker⟩ ↦ hv (h v hker), fun h v hker ↦ by
    by_contra hv
    exact h ⟨v, hv, hker⟩⟩

/-- Routes are linearly dependent if and only if they are not linearly independent. -/
theorem routesLinearlyDependent_iff_not_independent {I : Matrix R A ℝ} :
    RoutesLinearlyDependent I ↔ ¬ RoutesLinearlyIndependent I := by
  classical
  rw [routesLinearlyIndependent_iff_not_dependent, not_not]

/-- Equivalence between `RoutesLinearlyIndependent I` and `LinearIndependent ℝ` of the route rows
`fun r α ↦ I r α` in `A → ℝ`. -/
theorem routesLinearlyIndependent_iff_linearIndependent {I : Matrix R A ℝ} :
    RoutesLinearlyIndependent I ↔ LinearIndependent ℝ (fun r α ↦ I r α) := by
  rw [routesLinearlyIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h g hg r
    have hker : routeToLink I (toLp 2 g) = 0 := by
      ext α
      have hα := congrFun hg α
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hα
      rw [routeToLink_ofLp_apply, PiLp.zero_apply]
      simpa [mul_comm] using hα
    exact congrArg (fun v : EuclideanSpace ℝ R ↦ v.ofLp r) (h (toLp 2 g) hker)
  · intro h v hv
    ext r
    refine h (fun i ↦ v.ofLp i) ?_ r
    ext α
    have hα : (routeToLink I v).ofLp α = 0 := by simp [hv]
    rw [routeToLink_ofLp_apply] at hα
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa [mul_comm] using hα

/-- Equivalence between `RoutesLinearlyDependent I` and failure of `LinearIndependent ℝ` for the
route rows `fun r α ↦ I r α`. -/
theorem routesLinearlyDependent_iff_not_linearIndependent {I : Matrix R A ℝ} :
    RoutesLinearlyDependent I ↔ ¬ LinearIndependent ℝ (fun r α ↦ I r α) := by
  rw [routesLinearlyDependent_iff_not_independent, routesLinearlyIndependent_iff_linearIndependent]

/-- If the number of routes exceeds the number of links (`Fintype.card A < Fintype.card R`), then
the routes are linearly dependent. -/
theorem routesLinearlyDependent_of_card_lt (I : Matrix R A ℝ)
    (hcard : Fintype.card A < Fintype.card R) : RoutesLinearlyDependent I := by
  rw [routesLinearlyDependent_iff_not_linearIndependent]
  intro hli
  have hle : Fintype.card R ≤ Module.finrank ℝ (A → ℝ) := hli.fintype_card_le_finrank
  rw [Module.finrank_pi (R := ℝ)] at hle
  omega

/-- At a fixed total route flow `q`, two fleet route flows `f₁, f₂` with the same fleet link flow
induce the same residual HDV link flow `routeToLink I (q - f₁) = routeToLink I (q - f₂)`. -/
theorem routeToLink_sub_eq_of_eq (I : Matrix R A ℝ) (q : EuclideanSpace ℝ R)
    {f₁ f₂ : EuclideanSpace ℝ R} (hf : routeToLink I f₁ = routeToLink I f₂) :
    routeToLink I (q - f₁) = routeToLink I (q - f₂) := by
  rw [map_sub, map_sub, hf]

/-- At a fixed total route flow `q`, residual HDV link flows agree if and only if fleet link flows
agree. -/
theorem routeToLink_sub_eq_iff (I : Matrix R A ℝ) (q f₁ f₂ : EuclideanSpace ℝ R) :
    routeToLink I (q - f₁) = routeToLink I (q - f₂) ↔ routeToLink I f₁ = routeToLink I f₂ := by
  rw [map_sub, map_sub, sub_right_inj]

/-- In a dependent link-additive system, replacing `(h₁, f₁)` by `(h₂, f₂)` with identical HDV and
CRV link flows leaves `fleetObj` unchanged. -/
theorem fleetObj_depLinkRouteDelay_congr (I : Matrix R A ℝ) (lamHDV lamCRV : ℝ)
    (τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A) {h₁ h₂ f₁ f₂ : EuclideanSpace ℝ R}
    (hh : routeToLink I h₁ = routeToLink I h₂) (hf : routeToLink I f₁ = routeToLink I f₂) :
    fleetObj lamHDV lamCRV (depLinkRouteDelay I τ) h₁ f₁ =
      fleetObj lamHDV lamCRV (depLinkRouteDelay I τ) h₂ f₂ := by
  rw [fleetObj_depLinkRouteDelay_eq, fleetObj_depLinkRouteDelay_eq, hh, hf]

/-- In a separable link-additive system, replacing `(h₁, f₁)` by `(h₂, f₂)` with identical HDV and
CRV link flows leaves `fleetObj` unchanged. -/
theorem fleetObj_indepLinkRouteDelay_congr (I : Matrix R A ℝ) (lamHDV lamCRV : ℝ)
    (τ : A → ℝ → ℝ) {h₁ h₂ f₁ f₂ : EuclideanSpace ℝ R}
    (hh : routeToLink I h₁ = routeToLink I h₂) (hf : routeToLink I f₁ = routeToLink I f₂) :
    fleetObj lamHDV lamCRV (indepLinkRouteDelay I τ) h₁ f₁ =
      fleetObj lamHDV lamCRV (indepLinkRouteDelay I τ) h₂ f₂ := by
  rw [indepLinkRouteDelay_def]
  exact fleetObj_depLinkRouteDelay_congr I lamHDV lamCRV (indepLinkDelayVec τ) hh hf

/-- At fixed total route flow `q`, two fleet route flows `f₁, f₂` with identical link flows attain
the same link-additive objective value `fleetObj lamHDV lamCRV (indepLinkRouteDelay I τ) (q - fᵢ)
fᵢ`. -/
theorem fleetObj_sub_indepLinkRouteDelay_congr (I : Matrix R A ℝ) (lamHDV lamCRV : ℝ)
    (τ : A → ℝ → ℝ) (q : EuclideanSpace ℝ R) {f₁ f₂ : EuclideanSpace ℝ R}
    (hf : routeToLink I f₁ = routeToLink I f₂) :
    fleetObj lamHDV lamCRV (indepLinkRouteDelay I τ) (q - f₁) f₁ =
      fleetObj lamHDV lamCRV (indepLinkRouteDelay I τ) (q - f₂) f₂ :=
  fleetObj_indepLinkRouteDelay_congr I lamHDV lamCRV τ (routeToLink_sub_eq_of_eq I q hf) hf

end RouteDependence

/-! ### 2. Diagonal link-delay derivatives and rank-one Jacobian decomposition -/

section DiagLinkDerivative

variable {A : Type*}

/-- Diagonal continuous linear operator `(diagLinkOp d v)_α = d α * v_α` on link space
`EuclideanSpace ℝ A`. -/
noncomputable def diagLinkOp [Fintype A] (d : A → ℝ) :
    EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ A :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ toLp 2 (fun α ↦ d α * v.ofLp α)
      map_add' := fun u v ↦ by ext α; simp [mul_add]
      map_smul' := fun c v ↦ by ext α; simp [mul_left_comm] }

theorem diagLinkOp_def [Fintype A] (d : A → ℝ) (v : EuclideanSpace ℝ A) :
    diagLinkOp d v = toLp 2 (fun α ↦ d α * v.ofLp α) := rfl

@[simp, grind =]
theorem diagLinkOp_ofLp_apply [Fintype A] (d : A → ℝ) (v : EuclideanSpace ℝ A) (α : A) :
    (diagLinkOp d v).ofLp α = d α * v.ofLp α := rfl

/-- Bilinear inner-product expansion of `diagLinkOp d`. -/
theorem inner_diagLinkOp [Fintype A] (d : A → ℝ) (u v : EuclideanSpace ℝ A) :
    inner ℝ u (diagLinkOp d v) = ∑ α : A, d α * u.ofLp α * v.ofLp α := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, diagLinkOp_ofLp_apply]
  exact Finset.sum_congr rfl fun α _ ↦ by ring

/-- Quadratic form of `diagLinkOp d`. -/
theorem inner_self_diagLinkOp [Fintype A] (d : A → ℝ) (v : EuclideanSpace ℝ A) :
    inner ℝ v (diagLinkOp d v) = ∑ α : A, d α * (v.ofLp α) ^ 2 := by
  rw [inner_diagLinkOp]
  exact Finset.sum_congr rfl fun α _ ↦ by ring

/-- `diagLinkOp d` is self-adjoint on `EuclideanSpace ℝ A`. -/
theorem adjoint_diagLinkOp [Fintype A] (d : A → ℝ) : (diagLinkOp d).adjoint = diagLinkOp d := by
  ext v : 1
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_diagLinkOp, real_inner_comm, inner_diagLinkOp]
  exact Finset.sum_congr rfl fun α _ ↦ by ring

/-- A diagonal operator `diagLinkOp d` is positive definite if and only if every diagonal entry
`d α` is strictly positive. -/
theorem isPosDefOp_diagLinkOp_iff [Fintype A] {d : A → ℝ} :
    IsPosDefOp (diagLinkOp d) ↔ ∀ α : A, 0 < d α := by
  rw [isPosDefOp_iff]
  constructor
  · intro hpos α
    classical
    let e : EuclideanSpace ℝ A := EuclideanSpace.single α 1
    have he_ne : e ≠ 0 := fun h0 ↦ by
      have h1 : e.ofLp α = 0 := by simp [h0]
      simp [e] at h1
    have hinner := hpos e he_ne
    rw [inner_self_diagLinkOp] at hinner
    have hsum : ∑ β : A, d β * (e.ofLp β) ^ 2 = d α := by
      rw [Finset.sum_eq_single α]
      · simp [e]
      · intro β _ hβα; simp [e, hβα]
      · intro hmem; exact absurd (Finset.mem_univ α) hmem
    rwa [hsum] at hinner
  · intro hd v hv
    obtain ⟨α₀, hα₀⟩ : ∃ α₀ : A, v.ofLp α₀ ≠ 0 := by
      by_contra! hall
      exact hv (PiLp.ext hall)
    rw [inner_self_diagLinkOp]
    exact Finset.sum_pos' (fun α _ ↦ mul_nonneg (hd α).le (sq_nonneg _))
      ⟨α₀, Finset.mem_univ α₀, mul_pos (hd α₀) (sq_pos_of_ne_zero hα₀)⟩

/-- Explicit Fréchet derivative of `indepLinkDelayVec τ` at `a` when each coordinate link delay
`τ α` has scalar derivative `d α` at `a_α`. -/
theorem hasFDerivAt_indepLinkDelayVec [Fintype A] {τ : A → ℝ → ℝ} {d : A → ℝ}
    {a : EuclideanSpace ℝ A} (hτ : ∀ α : A, HasDerivAt (τ α) (d α) (a.ofLp α)) :
    HasFDerivAt (indepLinkDelayVec τ) (diagLinkOp d) a := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : A ↦ ℝ)
  have hcoord : ∀ α : A,
      HasFDerivAt (fun b : EuclideanSpace ℝ A ↦ τ α (b.ofLp α))
        (d α • EuclideanSpace.proj (𝕜 := ℝ) α) a := fun α ↦
    (hτ α).comp_hasFDerivAt a (EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt
  have hpi : HasFDerivAt (fun b : EuclideanSpace ℝ A ↦ fun α : A ↦ τ α (b.ofLp α))
      (ContinuousLinearMap.pi fun α : A ↦ d α • EuclideanSpace.proj (𝕜 := ℝ) α) a :=
    hasFDerivAt_pi.mpr hcoord
  have hcomp := (e.symm : (A → ℝ) →L[ℝ] EuclideanSpace ℝ A).hasFDerivAt.comp a hpi
  convert hcomp using 1
  · ext b α; simp [e, indepLinkDelayVec_ofLp_apply]
  · ext v α; simp [e]

/-- Explicit Fréchet derivative of `indepLinkDelayVec τ` in terms of `deriv (τ α) (a_α)`. -/
theorem hasFDerivAt_indepLinkDelayVec_of_differentiableAt [Fintype A] {τ : A → ℝ → ℝ}
    {a : EuclideanSpace ℝ A} (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) (a.ofLp α)) :
    HasFDerivAt (indepLinkDelayVec τ) (diagLinkOp fun α ↦ deriv (τ α) (a.ofLp α)) a :=
  hasFDerivAt_indepLinkDelayVec fun α ↦ (hτ α).hasDerivAt

/-- `indepLinkDelayVec τ` is differentiable at `a` when every `τ α` is differentiable at `a_α`. -/
theorem differentiableAt_indepLinkDelayVec [Finite A] {τ : A → ℝ → ℝ} {a : EuclideanSpace ℝ A}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) (a.ofLp α)) :
    DifferentiableAt ℝ (indepLinkDelayVec τ) a := by
  cases nonempty_fintype A
  exact (hasFDerivAt_indepLinkDelayVec_of_differentiableAt hτ).differentiableAt

/-- Diagonal representation of `fderiv ℝ (indepLinkDelayVec τ) a`. -/
theorem fderiv_indepLinkDelayVec [Fintype A] {τ : A → ℝ → ℝ} {a : EuclideanSpace ℝ A}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) (a.ofLp α)) :
    fderiv ℝ (indepLinkDelayVec τ) a = diagLinkOp (fun α ↦ deriv (τ α) (a.ofLp α)) :=
  (hasFDerivAt_indepLinkDelayVec_of_differentiableAt hτ).fderiv

/-- Coordinate evaluation of `fderiv ℝ (indepLinkDelayVec τ) a`. -/
theorem fderiv_indepLinkDelayVec_ofLp_apply [Finite A] {τ : A → ℝ → ℝ} {a : EuclideanSpace ℝ A}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) (a.ofLp α)) (v : EuclideanSpace ℝ A) (α : A) :
    (fderiv ℝ (indepLinkDelayVec τ) a v).ofLp α = deriv (τ α) (a.ofLp α) * v.ofLp α := by
  cases nonempty_fintype A
  rw [fderiv_indepLinkDelayVec hτ, diagLinkOp_ofLp_apply]

/-- For separable link delays `indepLinkDelayVec τ` differentiable at `a`, `fderiv ℝ
(indepLinkDelayVec τ) a` is positive definite if and only if `0 < deriv (τ α) (a_α)` for all `α`. -/
theorem isPosDefOp_fderiv_indepLinkDelayVec_iff [Fintype A] {τ : A → ℝ → ℝ}
    {a : EuclideanSpace ℝ A} (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) (a.ofLp α)) :
    IsPosDefOp (fderiv ℝ (indepLinkDelayVec τ) a) ↔ ∀ α : A, 0 < deriv (τ α) (a.ofLp α) := by
  rw [fderiv_indepLinkDelayVec hτ, isPosDefOp_diagLinkOp_iff]

end DiagLinkDerivative

section RankOneOperator

variable {R A : Type*} [Fintype R]

/-- Rank-one route-space operator `M_α` associated with link `α : A`:
`(linkRankOneOp I α v)_i = ∑ j, I i α * I j α * v_j`. -/
noncomputable def linkRankOneOp (I : Matrix R A ℝ) (α : A) :
    EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ toLp 2 (fun i ↦ ∑ j, I i α * I j α * v.ofLp j)
      map_add' := fun u v ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by ext i; simp [mul_left_comm, Finset.mul_sum] }

theorem linkRankOneOp_def (I : Matrix R A ℝ) (α : A) (v : EuclideanSpace ℝ R) :
    linkRankOneOp I α v = toLp 2 (fun i ↦ ∑ j, I i α * I j α * v.ofLp j) := rfl

@[simp, grind =]
theorem linkRankOneOp_ofLp_apply (I : Matrix R A ℝ) (α : A) (v : EuclideanSpace ℝ R) (i : R) :
    (linkRankOneOp I α v).ofLp i = ∑ j, I i α * I j α * v.ofLp j := rfl

/-- Each rank-one link operator `linkRankOneOp I α` equals its Hilbert-space adjoint. -/
@[simp]
theorem adjoint_linkRankOneOp (I : Matrix R A ℝ) (α : A) :
    (linkRankOneOp I α).adjoint = linkRankOneOp I α := by
  ext v : 1
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, linkRankOneOp_ofLp_apply]
  calc
    ∑ i, (∑ j, I i α * I j α * u.ofLp j) * v.ofLp i
        = ∑ i, ∑ j, I i α * I j α * u.ofLp j * v.ofLp i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ j, ∑ i, I i α * I j α * u.ofLp j * v.ofLp i := Finset.sum_comm
    _ = ∑ j, (∑ i, I j α * I i α * v.ofLp i) * u.ofLp j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Each rank-one link operator `linkRankOneOp I α` is self-adjoint. -/
theorem isSelfAdjoint_linkRankOneOp (I : Matrix R A ℝ) (α : A) :
    IsSelfAdjoint (linkRankOneOp I α) :=
  adjoint_linkRankOneOp I α

end RankOneOperator

section LinkJacobian

variable {R A : Type*} [Fintype R] [Fintype A]

/-- Chain-rule Fréchet derivative of `depLinkRouteDelay I τ` at `q`: if `τ` has derivative `Dτ` at
`routeToLink I q`, then `depLinkRouteDelay I τ` has derivative `Λ* ∘ Dτ ∘ Λ` at `q`. -/
theorem hasFDerivAt_depLinkRouteDelay (I : Matrix R A ℝ)
    {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A}
    {Dτ : EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ A}
    {q : EuclideanSpace ℝ R} (hτ : HasFDerivAt τ Dτ (routeToLink I q)) :
    HasFDerivAt (depLinkRouteDelay I τ)
      ((routeToLink I).adjoint.comp (Dτ.comp (routeToLink I))) q := by
  have heq : depLinkRouteDelay I τ =
      (routeToLink I).adjoint ∘ τ ∘ routeToLink I :=
    funext (depLinkRouteDelay_eq_adjoint I τ)
  rw [heq]
  exact (routeToLink I).adjoint.hasFDerivAt.comp q (hτ.comp q (routeToLink I).hasFDerivAt)

/-- Differentiability of `depLinkRouteDelay I τ` at `q` from differentiability of `τ` at
`routeToLink I q`. -/
theorem differentiableAt_depLinkRouteDelay (I : Matrix R A ℝ)
    {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A} {q : EuclideanSpace ℝ R}
    (hτ : DifferentiableAt ℝ τ (routeToLink I q)) :
    DifferentiableAt ℝ (depLinkRouteDelay I τ) q :=
  (hasFDerivAt_depLinkRouteDelay I hτ.hasFDerivAt).differentiableAt

/-- Explicit formula `fderiv ℝ (depLinkRouteDelay I τ) q = Λ* ∘ fderiv ℝ τ (Λ q) ∘ Λ`. -/
theorem fderiv_depLinkRouteDelay (I : Matrix R A ℝ)
    {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A} {q : EuclideanSpace ℝ R}
    (hτ : DifferentiableAt ℝ τ (routeToLink I q)) :
    fderiv ℝ (depLinkRouteDelay I τ) q =
      (routeToLink I).adjoint.comp ((fderiv ℝ τ (routeToLink I q)).comp (routeToLink I)) :=
  (hasFDerivAt_depLinkRouteDelay I hτ.hasFDerivAt).fderiv

/-- Inner-product identity `⟨u, fderiv ℝ (depLinkRouteDelay I τ) q v⟩ = ⟨Λ u, fderiv ℝ τ (Λ q) (Λ
v)⟩` relating route-space and link-space Jacobians. -/
theorem inner_fderiv_depLinkRouteDelay (I : Matrix R A ℝ)
    {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A} {q : EuclideanSpace ℝ R}
    (hτ : DifferentiableAt ℝ τ (routeToLink I q)) (u v : EuclideanSpace ℝ R) :
    inner ℝ u (fderiv ℝ (depLinkRouteDelay I τ) q v) =
      inner ℝ (routeToLink I u) (fderiv ℝ τ (routeToLink I q) (routeToLink I v)) := by
  rw [fderiv_depLinkRouteDelay I hτ, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Factored coordinate action `(linkRankOneOp I α v)_i = I i α * (routeToLink I v)_α`. -/
theorem linkRankOneOp_ofLp_eq_mul_routeToLink (I : Matrix R A ℝ) (α : A)
    (v : EuclideanSpace ℝ R) (i : R) :
    (linkRankOneOp I α v).ofLp i = I i α * (routeToLink I v).ofLp α := by
  rw [linkRankOneOp_ofLp_apply, routeToLink_ofLp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Bilinear inner-product identity `⟨u, linkRankOneOp I α v⟩ = (routeToLink I u)_α *
(routeToLink I v)_α`. -/
theorem inner_linkRankOneOp (I : Matrix R A ℝ) (α : A) (u v : EuclideanSpace ℝ R) :
    inner ℝ u (linkRankOneOp I α v) =
      (routeToLink I u).ofLp α * (routeToLink I v).ofLp α := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    linkRankOneOp_ofLp_eq_mul_routeToLink]
  calc
    ∑ i, I i α * (routeToLink I v).ofLp α * u.ofLp i
        = (∑ i, I i α * u.ofLp i) * (routeToLink I v).ofLp α := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (routeToLink I u).ofLp α * (routeToLink I v).ofLp α := by rw [← routeToLink_ofLp_apply]

/-- Quadratic form identity `⟨v, linkRankOneOp I α v⟩ = ((routeToLink I v)_α) ^ 2`. -/
@[simp, grind =]
theorem inner_self_linkRankOneOp (I : Matrix R A ℝ) (α : A) (v : EuclideanSpace ℝ R) :
    inner ℝ v (linkRankOneOp I α v) = ((routeToLink I v).ofLp α) ^ 2 := by
  rw [inner_linkRankOneOp, sq]

/-- Explicit Fréchet derivative `∑ α, d α • linkRankOneOp I α` of `indepLinkRouteDelay I τ` at `q`
when each link delay `τ α` has derivative `d α` at `(routeToLink I q)_α`. -/
theorem hasFDerivAt_indepLinkRouteDelay (I : Matrix R A ℝ) {τ : A → ℝ → ℝ} {d : A → ℝ}
    {q : EuclideanSpace ℝ R}
    (hτ : ∀ α : A, HasDerivAt (τ α) (d α) ((routeToLink I q).ofLp α)) :
    HasFDerivAt (indepLinkRouteDelay I τ) (∑ α : A, d α • linkRankOneOp I α) q := by
  rw [indepLinkRouteDelay_def]
  have hcomp := hasFDerivAt_depLinkRouteDelay I (hasFDerivAt_indepLinkDelayVec hτ)
  convert hcomp using 1
  ext v : 1
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_diagLinkOp, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_apply, real_inner_smul_right, inner_linkRankOneOp]
  ring

/-- Explicit Fréchet derivative of `indepLinkRouteDelay I τ` at `q` in terms of `deriv (τ α)`. -/
theorem hasFDerivAt_indepLinkRouteDelay_of_differentiableAt (I : Matrix R A ℝ) {τ : A → ℝ → ℝ}
    {q : EuclideanSpace ℝ R}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α)) :
    HasFDerivAt (indepLinkRouteDelay I τ)
      (∑ α : A, deriv (τ α) ((routeToLink I q).ofLp α) • linkRankOneOp I α) q :=
  hasFDerivAt_indepLinkRouteDelay I fun α ↦ (hτ α).hasDerivAt

/-- Differentiability of `indepLinkRouteDelay I τ` at `q` from differentiability of each link delay
`τ α` at `(routeToLink I q)_α`. -/
theorem differentiableAt_indepLinkRouteDelay (I : Matrix R A ℝ) {τ : A → ℝ → ℝ}
    {q : EuclideanSpace ℝ R}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α)) :
    DifferentiableAt ℝ (indepLinkRouteDelay I τ) q :=
  (hasFDerivAt_indepLinkRouteDelay_of_differentiableAt I hτ).differentiableAt

/-- Explicit rank-one sum formula for `fderiv ℝ (indepLinkRouteDelay I τ) q`. -/
theorem fderiv_indepLinkRouteDelay (I : Matrix R A ℝ) {τ : A → ℝ → ℝ} {q : EuclideanSpace ℝ R}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α)) :
    fderiv ℝ (indepLinkRouteDelay I τ) q =
      ∑ α : A, deriv (τ α) ((routeToLink I q).ofLp α) • linkRankOneOp I α :=
  (hasFDerivAt_indepLinkRouteDelay_of_differentiableAt I hτ).fderiv

/-- Bilinear inner-product identity for `fderiv ℝ (indepLinkRouteDelay I τ) q`. -/
theorem inner_fderiv_indepLinkRouteDelay_bilin (I : Matrix R A ℝ) {τ : A → ℝ → ℝ}
    {q : EuclideanSpace ℝ R}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α))
    (u v : EuclideanSpace ℝ R) :
    inner ℝ u (fderiv ℝ (indepLinkRouteDelay I τ) q v) =
      ∑ α : A, deriv (τ α) ((routeToLink I q).ofLp α) *
        ((routeToLink I u).ofLp α * (routeToLink I v).ofLp α) := by
  rw [fderiv_indepLinkRouteDelay I hτ, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_apply, real_inner_smul_right, inner_linkRankOneOp]

/-- Quadratic-form identity `⟨v, fderiv ℝ (indepLinkRouteDelay I τ) q v⟩ =
∑ α, deriv (τ α) ((routeToLink I q)_α) * ((routeToLink I v)_α) ^ 2`. -/
theorem inner_fderiv_indepLinkRouteDelay (I : Matrix R A ℝ) {τ : A → ℝ → ℝ}
    {q : EuclideanSpace ℝ R}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α))
    (v : EuclideanSpace ℝ R) :
    inner ℝ v (fderiv ℝ (indepLinkRouteDelay I τ) q v) =
      ∑ α : A, deriv (τ α) ((routeToLink I q).ofLp α) * ((routeToLink I v).ofLp α) ^ 2 := by
  rw [inner_fderiv_indepLinkRouteDelay_bilin I hτ]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [sq]

/-- The route-delay Jacobian `fderiv ℝ (indepLinkRouteDelay I τ) q` equals its adjoint. -/
theorem adjoint_fderiv_indepLinkRouteDelay (I : Matrix R A ℝ) {τ : A → ℝ → ℝ}
    {q : EuclideanSpace ℝ R}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α)) :
    (fderiv ℝ (indepLinkRouteDelay I τ) q).adjoint = fderiv ℝ (indepLinkRouteDelay I τ) q := by
  ext v : 1
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm,
    inner_fderiv_indepLinkRouteDelay_bilin I hτ, inner_fderiv_indepLinkRouteDelay_bilin I hτ]
  exact Finset.sum_congr rfl fun α _ ↦ by ring

/-- The route-delay Jacobian `fderiv ℝ (indepLinkRouteDelay I τ) q` is self-adjoint. -/
theorem isSelfAdjoint_fderiv_indepLinkRouteDelay (I : Matrix R A ℝ) {τ : A → ℝ → ℝ}
    {q : EuclideanSpace ℝ R}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α)) :
    IsSelfAdjoint (fderiv ℝ (indepLinkRouteDelay I τ) q) :=
  adjoint_fderiv_indepLinkRouteDelay I hτ

/-- Positive semidefiniteness of the route-delay Jacobian when every link delay has nonnegative
derivative `0 ≤ deriv (τ α) ((routeToLink I q)_α)`. -/
theorem inner_fderiv_indepLinkRouteDelay_nonneg (I : Matrix R A ℝ) {τ : A → ℝ → ℝ}
    {q : EuclideanSpace ℝ R}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α))
    (hd : ∀ α : A, 0 ≤ deriv (τ α) ((routeToLink I q).ofLp α)) (v : EuclideanSpace ℝ R) :
    0 ≤ inner ℝ v (fderiv ℝ (indepLinkRouteDelay I τ) q v) := by
  rw [inner_fderiv_indepLinkRouteDelay I hτ]
  exact Finset.sum_nonneg fun α _ ↦ mul_nonneg (hd α) (sq_nonneg _)

/-- Positive semidefiniteness of the route-delay Jacobian when every link delay has strictly
positive derivative `0 < deriv (τ α) ((routeToLink I q)_α)`. -/
theorem inner_fderiv_indepLinkRouteDelay_nonneg_of_pos (I : Matrix R A ℝ) {τ : A → ℝ → ℝ}
    {q : EuclideanSpace ℝ R}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α))
    (hd : ∀ α : A, 0 < deriv (τ α) ((routeToLink I q).ofLp α)) (v : EuclideanSpace ℝ R) :
    0 ≤ inner ℝ v (fderiv ℝ (indepLinkRouteDelay I τ) q v) :=
  inner_fderiv_indepLinkRouteDelay_nonneg I hτ (fun α ↦ (hd α).le) v

/-- Under strictly increasing link delays (`0 < deriv (τ α) ((routeToLink I q)_α)`), the route-delay
Jacobian `fderiv ℝ (indepLinkRouteDelay I τ) q` is positive definite if and only if the routes are
linearly independent. -/
theorem isPosDefOp_fderiv_indepLinkRouteDelay_iff (I : Matrix R A ℝ) {τ : A → ℝ → ℝ}
    {q : EuclideanSpace ℝ R}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α))
    (hd : ∀ α : A, 0 < deriv (τ α) ((routeToLink I q).ofLp α)) :
    IsPosDefOp (fderiv ℝ (indepLinkRouteDelay I τ) q) ↔ RoutesLinearlyIndependent I := by
  rw [isPosDefOp_iff, routesLinearlyIndependent_iff]
  constructor
  · intro hpos v hv_ker
    by_contra hv_ne
    have hlt := hpos v hv_ne
    rw [inner_fderiv_indepLinkRouteDelay I hτ, hv_ker] at hlt
    simp at hlt
  · intro hli v hv_ne
    have hlink_ne : routeToLink I v ≠ 0 := fun hker ↦ hv_ne (hli v hker)
    obtain ⟨α₀, hα₀⟩ : ∃ α₀ : A, (routeToLink I v).ofLp α₀ ≠ 0 := by
      by_contra! hall
      exact hlink_ne (PiLp.ext hall)
    rw [inner_fderiv_indepLinkRouteDelay I hτ]
    exact Finset.sum_pos' (fun α _ ↦ mul_nonneg (hd α).le (sq_nonneg _))
      ⟨α₀, Finset.mem_univ α₀, mul_pos (hd α₀) (sq_pos_of_ne_zero hα₀)⟩

end LinkJacobian

/-! ### 3. Inverse fleet assignment on linearly dependent routes and link-additive systems -/

section InverseLinkAdditive

variable {R A : Type*} [Fintype R] [Fintype A]

/-- Whenever `RoutesLinearlyDependent I` holds and each link delay `τ α` is differentiable at
`(routeToLink I q)_α`, the route-delay Jacobian `fderiv ℝ (indepLinkRouteDelay I τ) q` is not
positive definite (making a literal `IsPosDefOp` assumption vacuous on linearly dependent route
networks). -/
theorem not_isPosDefOp_fderiv_indepLinkRouteDelay_of_dependent {I : Matrix R A ℝ}
    (hdep : RoutesLinearlyDependent I) {τ : A → ℝ → ℝ} {q : EuclideanSpace ℝ R}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α)) :
    ¬ IsPosDefOp (fderiv ℝ (indepLinkRouteDelay I τ) q) := by
  rcases routesLinearlyDependent_iff.mp hdep with ⟨v, hv_ne, hv_ker⟩
  intro hpos
  have hlt := isPosDefOp_iff.mp hpos v hv_ne
  rw [inner_fderiv_indepLinkRouteDelay I hτ, hv_ker] at hlt
  simp at hlt

/-- Without `0 < deriv (τ α)`, `lamHDV < lamCRV` and smooth link delays do not suffice for optimal
CRV link-flow uniqueness: under constant delays `τ α x = 1` on `Fin 2` with identity incidence
`I = 1`, `lamHDV = 0 < 1 = lamCRV`, `qCRV = 10`, and `q = vec2 10 10`, both `vec2 10 0` and
`vec2 0 10` lie in `inverseCRVSet` with distinct CRV link flows. -/
theorem nonunique_inverse_linkFlow_const_delay :
    let τ : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    let I : Matrix (Fin 2) (Fin 2) ℝ := 1
    (∀ α, ContDiff ℝ ⊤ (τ α)) ∧
      vec2 10 0 ∈ inverseCRVSet 0 1 10 (indepLinkRouteDelay I τ) (vec2 10 10) ∧
      vec2 0 10 ∈ inverseCRVSet 0 1 10 (indepLinkRouteDelay I τ) (vec2 10 10) ∧
      routeToLink I (vec2 10 0) ≠ routeToLink I (vec2 0 10) := by
  intro τ I
  have hobj : ∀ h f : EuclideanSpace ℝ (Fin 2),
      fleetObj 0 1 (indepLinkRouteDelay I τ) h f = flowSum f := by
    intro h f
    rw [fleetObj_indepLinkRouteDelay_eq, routeToLink_one, routeToLink_one, flowSum_def]
    simp [τ]
  refine ⟨fun _ ↦ contDiff_const, ?_, ?_, ?_⟩
  · rw [mem_inverseCRVSet_iff, mem_routeFleetAssign_iff_forall]
    refine ⟨?_, ⟨?_, fun f' hf' ↦ ?_⟩⟩
    · rw [isNonnegFlow_iff, Fin.forall_fin_two]; simp
    · rw [mem_feasibleFlows_vec2_iff]; norm_num
    · rw [hobj, hobj, flowSum_vec2, (mem_feasibleFlows_iff.mp hf').2]; norm_num
  · rw [mem_inverseCRVSet_iff, mem_routeFleetAssign_iff_forall]
    refine ⟨?_, ⟨?_, fun f' hf' ↦ ?_⟩⟩
    · rw [isNonnegFlow_iff, Fin.forall_fin_two]; simp
    · rw [mem_feasibleFlows_vec2_iff]; norm_num
    · rw [hobj, hobj, flowSum_vec2, (mem_feasibleFlows_iff.mp hf').2]; norm_num
  · rw [routeToLink_one, routeToLink_one, ne_eq, vec2_eq_iff]
    norm_num

/-- Repaired inverse fleet assignment theorem for linearly dependent routes (local-minimizer form):
if `lamHDV < lamCRV` and every link delay `τ α` is differentiable with `0 < deriv (τ α)` at
`(routeToLink I q)_α`, then any two local fleet route minimizers `f₁, f₂` generating total route
flow `q` induce the same fleet link flow `routeToLink I f₁ = routeToLink I f₂`. -/
theorem routeToLink_eq_of_mem_localRouteFleetAssign_indepLinkRouteDelay (I : Matrix R A ℝ)
    {lamHDV lamCRV qCRV : ℝ} (hlam : lamHDV < lamCRV)
    {τ : A → ℝ → ℝ} {q f₁ f₂ : EuclideanSpace ℝ R}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α))
    (hd : ∀ α : A, 0 < deriv (τ α) ((routeToLink I q).ofLp α))
    (hf₁ : f₁ ∈ localRouteFleetAssign lamHDV lamCRV qCRV (indepLinkRouteDelay I τ) (q - f₁))
    (hf₂ : f₂ ∈ localRouteFleetAssign lamHDV lamCRV qCRV (indepLinkRouteDelay I τ) (q - f₂)) :
    routeToLink I f₁ = routeToLink I f₂ := by
  have ht := (differentiableAt_indepLinkRouteDelay I hτ).hasFDerivAt
  have hnonpos := nonpos_mul_inner_of_mem_localRouteFleetAssign_sub ht hf₁ hf₂
  have hquad_nonpos : inner ℝ (f₂ - f₁) (fderiv ℝ (indepLinkRouteDelay I τ) q (f₂ - f₁)) ≤ 0 := by
    by_contra! hpos
    exact (mul_pos (sub_pos.mpr hlam) hpos).not_ge hnonpos
  have hquad_zero :
      ∑ α : A, deriv (τ α) ((routeToLink I q).ofLp α) *
        ((routeToLink I (f₂ - f₁)).ofLp α) ^ 2 = 0 := by
    rw [← inner_fderiv_indepLinkRouteDelay I hτ]
    exact le_antisymm hquad_nonpos (inner_fderiv_indepLinkRouteDelay_nonneg_of_pos I hτ hd _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦
    mul_nonneg (hd α).le (sq_nonneg _)).mp hquad_zero
  have hsub_zero : routeToLink I (f₂ - f₁) = 0 := by
    ext α
    have hmul := hall α (Finset.mem_univ α)
    have hsq : ((routeToLink I (f₂ - f₁)).ofLp α) ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (hd α).ne'
    simpa using sq_eq_zero_iff.mp hsq
  rw [map_sub, sub_eq_zero] at hsub_zero
  exact hsub_zero.symm

/-- Repaired inverse fleet assignment theorem for linearly dependent routes (global-minimizer form):
if `lamHDV < lamCRV`, `∀ α, DifferentiableAt ℝ (τ α) ((routeToLink I q)_α)`, and
`∀ α, 0 < deriv (τ α) ((routeToLink I q)_α)`, then any two global fleet route minimizers `f₁, f₂`
generating total route flow `q` have identical CRV link flows and identical fleet objective
values. -/
theorem routeToLink_eq_of_mem_routeFleetAssign_indepLinkRouteDelay (I : Matrix R A ℝ)
    {lamHDV lamCRV qCRV : ℝ} (hlam : lamHDV < lamCRV)
    {τ : A → ℝ → ℝ} {q f₁ f₂ : EuclideanSpace ℝ R}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α))
    (hd : ∀ α : A, 0 < deriv (τ α) ((routeToLink I q).ofLp α))
    (hf₁ : f₁ ∈ routeFleetAssign lamHDV lamCRV qCRV (indepLinkRouteDelay I τ) (q - f₁))
    (hf₂ : f₂ ∈ routeFleetAssign lamHDV lamCRV qCRV (indepLinkRouteDelay I τ) (q - f₂)) :
    routeToLink I f₁ = routeToLink I f₂ ∧
      fleetObj lamHDV lamCRV (indepLinkRouteDelay I τ) (q - f₁) f₁ =
        fleetObj lamHDV lamCRV (indepLinkRouteDelay I τ) (q - f₂) f₂ := by
  have heq := routeToLink_eq_of_mem_localRouteFleetAssign_indepLinkRouteDelay I hlam hτ hd
    (routeFleetAssign_subset_localRouteFleetAssign _ _ _ _ _ hf₁)
    (routeFleetAssign_subset_localRouteFleetAssign _ _ _ _ _ hf₂)
  exact ⟨heq, fleetObj_sub_indepLinkRouteDelay_congr I lamHDV lamCRV τ q heq⟩

/-- Under `lamHDV < lamCRV` and strictly positive link-delay derivatives at `routeToLink I q`, the
set of CRV link flows arising from `inverseCRVSet` at `q` has at most one element. -/
theorem subsingleton_image_routeToLink_inverseCRVSet (I : Matrix R A ℝ)
    {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV) (qCRV : ℝ)
    {τ : A → ℝ → ℝ} {q : EuclideanSpace ℝ R}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α))
    (hd : ∀ α : A, 0 < deriv (τ α) ((routeToLink I q).ofLp α)) :
    (routeToLink I ''
      inverseCRVSet lamHDV lamCRV qCRV (indepLinkRouteDelay I τ) q).Subsingleton := by
  rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
  exact (routeToLink_eq_of_mem_routeFleetAssign_indepLinkRouteDelay I hlam hτ hd
    (mem_inverseCRVSet_iff.mp hf₁).2 (mem_inverseCRVSet_iff.mp hf₂).2).1

/-- Total-link-flow form of link-flow inverse uniqueness for local minimizers: if two total route
flows `q₁, q₂` induce the same total link flow `a` (`routeToLink I q₁ = a`, `routeToLink I q₂ = a`),
`lamHDV < lamCRV`, and `0 < deriv (τ α) (a_α)` for every differentiable link delay `τ α`, then any
`f₁ ∈ localRouteFleetAssign ... (q₁ - f₁)` and `f₂ ∈ localRouteFleetAssign ... (q₂ - f₂)` produce
the same CRV link flow `routeToLink I f₁ = routeToLink I f₂`. -/
theorem routeToLink_eq_of_same_total_linkFlow_local (I : Matrix R A ℝ)
    {lamHDV lamCRV qCRV : ℝ} (hlam : lamHDV < lamCRV)
    {τ : A → ℝ → ℝ} {q₁ q₂ f₁ f₂ : EuclideanSpace ℝ R} {a : EuclideanSpace ℝ A}
    (hq₁ : routeToLink I q₁ = a) (hq₂ : routeToLink I q₂ = a)
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) (a.ofLp α))
    (hd : ∀ α : A, 0 < deriv (τ α) (a.ofLp α))
    (hf₁ : f₁ ∈ localRouteFleetAssign lamHDV lamCRV qCRV (indepLinkRouteDelay I τ) (q₁ - f₁))
    (hf₂ : f₂ ∈ localRouteFleetAssign lamHDV lamCRV qCRV (indepLinkRouteDelay I τ) (q₂ - f₂)) :
    routeToLink I f₁ = routeToLink I f₂ := by
  have hτ₁ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q₁).ofLp α) := by
    simpa [hq₁] using hτ
  have hτ₂ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q₂).ofLp α) := by
    simpa [hq₂] using hτ
  let Dt : EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R :=
    ∑ α : A, deriv (τ α) (a.ofLp α) • linkRankOneOp I α
  have ht₁ : HasFDerivAt (indepLinkRouteDelay I τ) Dt q₁ := by
    simpa [Dt, hq₁] using hasFDerivAt_indepLinkRouteDelay_of_differentiableAt I hτ₁
  have ht₂ : HasFDerivAt (indepLinkRouteDelay I τ) Dt q₂ := by
    simpa [Dt, hq₂] using hasFDerivAt_indepLinkRouteDelay_of_differentiableAt I hτ₂
  have hdelay_eq : indepLinkRouteDelay I τ q₁ = indepLinkRouteDelay I τ q₂ := by
    ext r; simp [hq₁, hq₂]
  have hq_inner : inner ℝ (q₁ - q₂) (Dt (f₂ - f₁)) = 0 := by
    rw [sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [smul_apply, real_inner_smul_right, inner_linkRankOneOp, map_sub,
      hq₁, hq₂, sub_self, PiLp.zero_apply, zero_mul, mul_zero]
  have h1 := first_order_opt_sub_localRouteFleetAssign ht₁ hf₁
    (mem_localRouteFleetAssign_iff.mp hf₂).1
  have h2 := first_order_opt_sub_localRouteFleetAssign ht₂ hf₂
    (mem_localRouteFleetAssign_iff.mp hf₁).1
  rw [← hdelay_eq, (neg_sub f₂ f₁).symm, map_neg, inner_neg_left, inner_neg_right] at h2
  simp only [inner_add_left, real_inner_smul_left] at h1 h2
  have hcomb : (lamCRV - lamHDV) * inner ℝ (f₂ - f₁) (Dt (f₂ - f₁)) ≤ 0 := by
    have hdiff_f : (lamCRV - lamHDV) * inner ℝ f₁ (Dt (f₂ - f₁)) -
        (lamCRV - lamHDV) * inner ℝ f₂ (Dt (f₂ - f₁)) =
        -((lamCRV - lamHDV) * inner ℝ (f₂ - f₁) (Dt (f₂ - f₁))) := by
      rw [inner_sub_left]; ring
    have hdiff_q : lamHDV * inner ℝ q₁ (Dt (f₂ - f₁)) -
        lamHDV * inner ℝ q₂ (Dt (f₂ - f₁)) = 0 := by
      rw [← mul_sub, ← inner_sub_left, hq_inner, mul_zero]
    linarith
  have hquad_nonpos : inner ℝ (f₂ - f₁) (Dt (f₂ - f₁)) ≤ 0 := by
    by_contra! hpos
    exact (mul_pos (sub_pos.mpr hlam) hpos).not_ge hcomb
  have hDt_eq : Dt = fderiv ℝ (indepLinkRouteDelay I τ) q₁ := by
    simpa [Dt, hq₁] using (fderiv_indepLinkRouteDelay I hτ₁).symm
  rw [hDt_eq, inner_fderiv_indepLinkRouteDelay I hτ₁, hq₁] at hquad_nonpos
  have hquad_zero :
      ∑ α : A, deriv (τ α) (a.ofLp α) * ((routeToLink I (f₂ - f₁)).ofLp α) ^ 2 = 0 :=
    le_antisymm hquad_nonpos (Finset.sum_nonneg fun α _ ↦ mul_nonneg (hd α).le (sq_nonneg _))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦
    mul_nonneg (hd α).le (sq_nonneg _)).mp hquad_zero
  have hsub_zero : routeToLink I (f₂ - f₁) = 0 := by
    ext α
    have hsq : ((routeToLink I (f₂ - f₁)).ofLp α) ^ 2 = 0 :=
      (mul_eq_zero.mp (hall α (Finset.mem_univ α))).resolve_left (hd α).ne'
    simpa using sq_eq_zero_iff.mp hsq
  rw [map_sub, sub_eq_zero] at hsub_zero
  exact hsub_zero.symm

/-- Total-link-flow form of link-flow inverse uniqueness for global minimizers: if `routeToLink I
q₁ = a` and `routeToLink I q₂ = a`, `lamHDV < lamCRV`, and `0 < deriv (τ α) (a_α)` for every
differentiable link delay `τ α`, then any `f₁ ∈ routeFleetAssign ... (q₁ - f₁)` and `f₂ ∈
routeFleetAssign ... (q₂ - f₂)` induce the same CRV link flow `routeToLink I f₁ = routeToLink I
f₂`. -/
theorem routeToLink_eq_of_same_total_linkFlow (I : Matrix R A ℝ)
    {lamHDV lamCRV qCRV : ℝ} (hlam : lamHDV < lamCRV)
    {τ : A → ℝ → ℝ} {q₁ q₂ f₁ f₂ : EuclideanSpace ℝ R} {a : EuclideanSpace ℝ A}
    (hq₁ : routeToLink I q₁ = a) (hq₂ : routeToLink I q₂ = a)
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) (a.ofLp α))
    (hd : ∀ α : A, 0 < deriv (τ α) (a.ofLp α))
    (hf₁ : f₁ ∈ routeFleetAssign lamHDV lamCRV qCRV (indepLinkRouteDelay I τ) (q₁ - f₁))
    (hf₂ : f₂ ∈ routeFleetAssign lamHDV lamCRV qCRV (indepLinkRouteDelay I τ) (q₂ - f₂)) :
    routeToLink I f₁ = routeToLink I f₂ :=
  routeToLink_eq_of_same_total_linkFlow_local I hlam hq₁ hq₂ hτ hd
    (routeFleetAssign_subset_localRouteFleetAssign _ _ _ _ _ hf₁)
    (routeFleetAssign_subset_localRouteFleetAssign _ _ _ _ _ hf₂)

/-- First-order variational inequality for a link-space fleet minimizer
`φ ∈ linkFleetAssign I lamHDV lamCRV qCRV τ (a - φ)` at total link flow `a`: for every realizable
fleet link flow `φ' ∈ feasibleLinkFlows I qCRV`,
`0 ≤ lamCRV * ⟨φ' - φ, τ a⟩ + ⟨(lamCRV - lamHDV) • φ + lamHDV • a, Dτ (φ' - φ)⟩`. -/
theorem first_order_opt_sub_linkFleetAssign (I : Matrix R A ℝ) {lamHDV lamCRV qCRV : ℝ}
    {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A}
    {Dτ : EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ A}
    {a φ φ' : EuclideanSpace ℝ A} (hτ : HasFDerivAt τ Dτ a)
    (hφ : φ ∈ linkFleetAssign I lamHDV lamCRV qCRV τ (a - φ))
    (hφ' : φ' ∈ feasibleLinkFlows I qCRV) :
    0 ≤ lamCRV * inner ℝ (φ' - φ) (τ a) +
      inner ℝ ((lamCRV - lamHDV) • φ + lamHDV • a) (Dτ (φ' - φ)) := by
  obtain ⟨hφ_feas, hmin⟩ := mem_linkFleetAssign_iff.mp hφ
  let ψ : ℝ → ℝ := fun δ ↦ fleetObj lamHDV lamCRV τ (a - φ) (φ + δ • (φ' - φ))
  have hderiv : HasDerivAt ψ
      (lamCRV * inner ℝ (φ' - φ) (τ a) +
        inner ℝ ((lamCRV - lamHDV) • φ + lamHDV • a) (Dτ (φ' - φ))) 0 :=
    hasDerivAt_fleetObj_sub_line lamHDV lamCRV hτ φ (φ' - φ)
  have hslope_lim : Tendsto (slope ψ 0) (𝓝[>] 0)
      (𝓝 (lamCRV * inner ℝ (φ' - φ) (τ a) +
        inner ℝ ((lamCRV - lamHDV) • φ + lamHDV • a) (Dτ (φ' - φ)))) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsGT_le_nhdsNE 0)
  have hslope_nonneg : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ slope ψ 0 δ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hseg : φ + δ • (φ' - φ) ∈ feasibleLinkFlows I qCRV := by
      have hconv_eq : φ + δ • (φ' - φ) = (1 - δ) • φ + δ • φ' := by ext α; simp; ring
      rw [hconv_eq]
      exact convex_feasibleLinkFlows I qCRV hφ_feas hφ'
        (sub_nonneg.mpr hδ.2.le) hδ.1.le (sub_add_cancel 1 δ)
    have hle : ψ 0 ≤ ψ δ := by simpa [ψ] using isMinOn_iff.mp hmin (φ + δ • (φ' - φ)) hseg
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr hle) hδ.1.le
  exact ge_of_tendsto hslope_lim hslope_nonneg

/-- Variational inequality `(lamCRV - lamHDV) * ⟨φ₂ - φ₁, Dτ (φ₂ - φ₁)⟩ ≤ 0` for two optimal fleet
link flows `φ₁, φ₂` generating the same total link flow `a`. -/
theorem nonpos_mul_inner_of_mem_linkFleetAssign_sub (I : Matrix R A ℝ) {lamHDV lamCRV qCRV : ℝ}
    {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A}
    {Dτ : EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ A}
    {a φ₁ φ₂ : EuclideanSpace ℝ A} (hτ : HasFDerivAt τ Dτ a)
    (hφ₁ : φ₁ ∈ linkFleetAssign I lamHDV lamCRV qCRV τ (a - φ₁))
    (hφ₂ : φ₂ ∈ linkFleetAssign I lamHDV lamCRV qCRV τ (a - φ₂)) :
    (lamCRV - lamHDV) * inner ℝ (φ₂ - φ₁) (Dτ (φ₂ - φ₁)) ≤ 0 := by
  have h1 := first_order_opt_sub_linkFleetAssign I hτ hφ₁ (mem_linkFleetAssign_iff.mp hφ₂).1
  have h2 := first_order_opt_sub_linkFleetAssign I hτ hφ₂ (mem_linkFleetAssign_iff.mp hφ₁).1
  rw [(neg_sub φ₂ φ₁).symm, map_neg, inner_neg_left, inner_neg_right] at h2
  simp only [inner_add_left, real_inner_smul_left] at h1 h2
  have heq : (lamCRV - lamHDV) * inner ℝ φ₁ (Dτ (φ₂ - φ₁)) -
      (lamCRV - lamHDV) * inner ℝ φ₂ (Dτ (φ₂ - φ₁)) =
      -((lamCRV - lamHDV) * inner ℝ (φ₂ - φ₁) (Dτ (φ₂ - φ₁))) := by
    rw [inner_sub_left]; ring
  linarith

/-- Uniqueness of optimal fleet link flows generating total link flow `a`: if `lamHDV < lamCRV`,
`τ` has Fréchet derivative `Dτ` at `a`, and `IsPosDefOp Dτ`, then at most one `φ` satisfies
`φ ∈ linkFleetAssign I lamHDV lamCRV qCRV τ (a - φ)`. -/
theorem eq_of_mem_linkFleetAssign_sub (I : Matrix R A ℝ) {lamHDV lamCRV qCRV : ℝ}
    (hlam : lamHDV < lamCRV) {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A}
    {Dτ : EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ A}
    {a φ₁ φ₂ : EuclideanSpace ℝ A} (hτ : HasFDerivAt τ Dτ a) (hpos : IsPosDefOp Dτ)
    (hφ₁ : φ₁ ∈ linkFleetAssign I lamHDV lamCRV qCRV τ (a - φ₁))
    (hφ₂ : φ₂ ∈ linkFleetAssign I lamHDV lamCRV qCRV τ (a - φ₂)) :
    φ₁ = φ₂ := by
  by_contra hne
  have hprod_pos : 0 < (lamCRV - lamHDV) * inner ℝ (φ₂ - φ₁) (Dτ (φ₂ - φ₁)) :=
    mul_pos (sub_pos.mpr hlam) (isPosDefOp_iff.mp hpos (φ₂ - φ₁) (sub_ne_zero.mpr (Ne.symm hne)))
  exact hprod_pos.not_ge (nonpos_mul_inner_of_mem_linkFleetAssign_sub I hτ hφ₁ hφ₂)

/-- Inverse fleet assignment theorem for dependent link-additive systems: if `lamHDV < lamCRV`,
`DifferentiableAt ℝ τ a`, and `IsPosDefOp (fderiv ℝ τ a)`, then there exists at most one realizable
fleet link flow `aCRV` with `FlowLE aCRV a` and `aCRV ∈ linkFleetAssign I lamHDV lamCRV qCRV τ
(a - aCRV)`. -/
theorem subsingleton_inverse_linkFleetAssign (I : Matrix R A ℝ) {lamHDV lamCRV : ℝ}
    (hlam : lamHDV < lamCRV) (qCRV : ℝ)
    {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A} {a : EuclideanSpace ℝ A}
    (hτ : DifferentiableAt ℝ τ a) (hpos : IsPosDefOp (fderiv ℝ τ a)) :
    {aCRV : EuclideanSpace ℝ A |
      FlowLE aCRV a ∧ aCRV ∈ linkFleetAssign I lamHDV lamCRV qCRV τ (a - aCRV)}.Subsingleton :=
  fun _ h₁ _ h₂ ↦ eq_of_mem_linkFleetAssign_sub I hlam hτ.hasFDerivAt hpos h₁.2 h₂.2

/-- Separable link-space inverse uniqueness: if `lamHDV < lamCRV` and every coordinate link delay
`τ α` is differentiable at `a_α` with `0 < deriv (τ α) (a_α)`, then at most one realizable fleet
link flow `aCRV ≤ a` belongs to `linkFleetAssign I lamHDV lamCRV qCRV (indepLinkDelayVec τ)
(a - aCRV)`. -/
theorem subsingleton_inverse_linkFleetAssign_indepLinkDelayVec (I : Matrix R A ℝ)
    {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV) (qCRV : ℝ)
    {τ : A → ℝ → ℝ} {a : EuclideanSpace ℝ A}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) (a.ofLp α))
    (hd : ∀ α : A, 0 < deriv (τ α) (a.ofLp α)) :
    {aCRV : EuclideanSpace ℝ A |
      FlowLE aCRV a ∧
        aCRV ∈ linkFleetAssign I lamHDV lamCRV qCRV (indepLinkDelayVec τ)
          (a - aCRV)}.Subsingleton :=
  subsingleton_inverse_linkFleetAssign I hlam qCRV (differentiableAt_indepLinkDelayVec hτ)
    ((isPosDefOp_fderiv_indepLinkDelayVec_iff hτ).mpr hd)

end InverseLinkAdditive

end Papers.arxiv_2506_22966
