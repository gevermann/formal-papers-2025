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

public import Papers.arxiv_2506_22966.MultiUnit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Concrete Two-Unit and Multi-OD Network Topologies

This module formalizes the three concrete two-unit network topologies from Appendix C.4
(`\label{Fig_2rs}`) of `arXiv:2506.22966v1` under standard Lean axioms, applying the multi-unit
inverse assignment theory from `Papers.«arxiv-2506.22966».MultiUnit`:

1. **Restricted two-route two-unit network (`\label{Fig_2rs}` left)**: light vehicles (unit `0`)
   may traverse links `a` and `b`, whereas heavy vehicles (unit `1`) are restricted to link `b`.
   The `3 × 3` route-delay Jacobian fails ambient positive definiteness on `ℝ³`
   (`not_isPosDefOp_fderiv_restrictedTwoUnit`), yet satisfies unitwise zero-sum positive
   definiteness (`isMultiUnitZeroSumPosDefOp_restrictedTwoUnit`), yielding inverse uniqueness for
   `lamHDV < lamCRV` (`subsingleton_multiUnitInverseCRVSet_restrictedTwoUnit`).
2. **Three-link two-unit network (`\label{Fig_2rs}` middle)**: unit `0` uses `{a, b}` and unit `1`
   uses `{b, c}`; four routes share three links so ambient positive definiteness fails, while
   unitwise zero-sum positive definiteness and inverse uniqueness still hold whenever
   `0 < deriv (τ 0)`, `0 ≤ deriv (τ 1)`, and `0 < deriv (τ 2)`.
3. **Two-OD four-route network (`\label{Fig_2rs}` right)**: unit `0` serves OD `(0, 1)` via
   `{ac, bc}` and unit `1` serves OD `(0, 2)` via `{ad, bd}`. The routes are linearly dependent via
   `vec22 1 (-1) (-1) 1`, both the true Jacobian quadratic form `(γ₁ + γ₂)² (t_a' + t_b')` and the
   source's `(γ₁ + γ₂)² (t_c' + t_d')` vanish at `(1, -1, -1, 1)`, route-level inverse uniqueness
   fails under selfish `(0, 1)` routing with `quadBPR` delays, and link-level inverse uniqueness
   holds via `CRVUnit.subsingleton_image_routeToLink_multiUnitInverseCRVSet`.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2506.22966»`:

* `Papers.«arxiv-2506.22966».restrictedTwoUnitRoutes`,
  `Papers.«arxiv-2506.22966».restrictedTwoUnitSystem`, `Papers.«arxiv-2506.22966».vec21`,
  `Papers.«arxiv-2506.22966».restrictedTwoUnitIncidence`,
  `Papers.«arxiv-2506.22966».not_isPosDefOp_fderiv_restrictedTwoUnit`,
  `Papers.«arxiv-2506.22966».isMultiUnitZeroSumPosDefOp_restrictedTwoUnit`,
  `Papers.«arxiv-2506.22966».subsingleton_multiUnitInverseCRVSet_restrictedTwoUnit`:
  heavy-vehicle restricted two-unit network.
* `Papers.«arxiv-2506.22966».vec22`, `Papers.«arxiv-2506.22966».threeLinkTwoUnitSystem`,
  `Papers.«arxiv-2506.22966».threeLinkTwoUnitIncidence`,
  `Papers.«arxiv-2506.22966».not_isPosDefOp_fderiv_threeLinkTwoUnit`,
  `Papers.«arxiv-2506.22966».isMultiUnitZeroSumPosDefOp_threeLinkTwoUnit`,
  `Papers.«arxiv-2506.22966».subsingleton_multiUnitInverseCRVSet_threeLinkTwoUnit`: three-link
  two-unit network.
* `Papers.«arxiv-2506.22966».twoODTwoUnitSystem`,
  `Papers.«arxiv-2506.22966».twoODTwoUnitIncidence`,
  `Papers.«arxiv-2506.22966».routesLinearlyDependent_twoODTwoUnitIncidence`,
  `Papers.«arxiv-2506.22966».inner_fderiv_twoODTwoUnit_zeroSum`,
  `Papers.«arxiv-2506.22966».not_isMultiUnitZeroSumPosDefOp_twoODTwoUnit`,
  `Papers.«arxiv-2506.22966».twoODTwoUnit_selfish_nonunique_route_unique_link`: two-OD four-route
  network, zero-sum quadratic form identity, failure of route-level inverse uniqueness, and
  link-level inverse uniqueness.

## Source correspondence

Formalizes Appendix C.4 (`\label{Fig_2rs}`) of `arXiv:2506.22966v1` in
`namespace Papers.«arxiv-2506.22966»` under standard Lean axioms:

* Restricted two-unit network (`\label{Fig_2rs}` left): `restrictedTwoUnitRoutes`,
  `restrictedTwoUnitSystem`, `vec21`, `restrictedTwoUnitIncidence`,
  `isIncidenceMatrix_restrictedTwoUnitIncidence`, `routeToLink_restrictedTwoUnitIncidence`,
  `not_isPosDefOp_fderiv_restrictedTwoUnit`, `eq_vec21_of_unitFlowSum_zero`,
  `isMultiUnitZeroSumPosDefOp_restrictedTwoUnit`,
  `subsingleton_multiUnitInverseCRVSet_restrictedTwoUnit`.
* Three-link two-unit network (`\label{Fig_2rs}` middle): `vec22`,
  `eq_vec22_of_unitFlowSum_zero`, `threeLinkTwoUnitSystem`, `threeLinkTwoUnitIncidence`,
  `routeToLink_threeLinkTwoUnitIncidence`, `not_isPosDefOp_fderiv_threeLinkTwoUnit`,
  `isMultiUnitZeroSumPosDefOp_threeLinkTwoUnit`,
  `subsingleton_multiUnitInverseCRVSet_threeLinkTwoUnit`.
* Two-OD four-route network (`\label{Fig_2rs}` right): `twoODTwoUnitSystem`,
  `twoODTwoUnitIncidence`, `isIncidenceMatrix_twoODTwoUnitIncidence`,
  `routeToLink_twoODTwoUnitIncidence`, `routesLinearlyDependent_twoODTwoUnitIncidence`,
  `inner_fderiv_twoODTwoUnit_zeroSum`, `not_isMultiUnitZeroSumPosDefOp_twoODTwoUnit`,
  `twoODTwoUnit_selfish_nonunique_route_unique_link`.

## Formalization notes

* **Statement discrepancy in the two-OD example of Appendix C.4 (`\label{Fig_2rs}` right)**:
  1. For `u¹ = {ac, bc}` (`⟨0, 0⟩, ⟨0, 1⟩`) and `u² = {ad, bd}` (`⟨1, 0⟩, ⟨1, 1⟩`), the source
     asserts that the routes are linearly independent, that `g · ∇t g = (γ₁ + γ₂)² (t_c' + t_d')`,
     and that this quadratic form is strictly positive for all nonzero `g`. In fact, the four
     route-link incidence rows satisfy `r_{ac} - r_{bc} - r_{ad} + r_{bd} = 0`
     (`Papers.«arxiv-2506.22966».routesLinearlyDependent_twoODTwoUnitIncidence`), the multi-unit
     zero-sum quadratic form equals `(γ₁ + γ₂)² (t_a' + t_b')`
     (`Papers.«arxiv-2506.22966».inner_fderiv_twoODTwoUnit_zeroSum`), and at the nonzero
     multi-unit zero-sum direction `vec22 1 (-1) (-1) 1` (`γ₁ = 1, γ₂ = -1`) both
     `(γ₁ + γ₂)² (t_a' + t_b')` and `(γ₁ + γ₂)² (t_c' + t_d')` vanish, so
     `IsMultiUnitZeroSumPosDefOp` fails for every differentiable link-delay family
     (`Papers.«arxiv-2506.22966».not_isMultiUnitZeroSumPosDefOp_twoODTwoUnit`).
  2. Under selfish `(0, 1)` routing with `C^∞` strictly increasing strictly convex `quadBPR`
     delays, unit fleet sizes `qCRV = (50, 50)`, and total route flow `q = vec22 100 100 100 100`,
     both `vec22 50 0 0 50` and `vec22 0 50 50 0` belong to `multiUnitInverseCRVSet` (`≠`), while
     the induced CRV link-flow set is uniquely `{vec4 50 50 50 50}`
     (`Papers.«arxiv-2506.22966».twoODTwoUnit_selfish_nonunique_route_unique_link`).
-/

@[expose] public section

namespace Papers.arxiv_2506_22966

open Filter Set WithLp
open scoped Topology

/-! ### 1. Appendix C.4: Concrete two-unit network topologies -/

section TwoUnitNetworks

/-- Per-unit route index family for the heavy-vehicle restricted two-unit network: unit `0` has two
routes (`Fin 2`, links `a` and `b`) and unit `1` has one route (`Fin 1`, link `b` only). -/
abbrev restrictedTwoUnitRoutes (s : Fin 2) : Type := Fin (if s = 0 then 2 else 1)

/-- Each unit in `restrictedTwoUnitRoutes` has at least one available route (`2` or `1`). -/
scoped instance instNeZeroRestrictedTwoUnitRoutes (s : Fin 2) :
    NeZero (if s = 0 then 2 else 1) := by
  fin_cases s <;> exact inferInstance

/-- Two-unit `CRVUnit` system on a single OD pair `(0, 1)` where unit `0` (light vehicles) may use
both routes and unit `1` (heavy vehicles) is restricted to link `b`. -/
def restrictedTwoUnitSystem (q₁ q₂ : ℝ) (s : Fin 2) : CRVUnit (Fin 2) :=
  { origin := 0, dest := 1, qCRV := ![q₁, q₂] s, Routes := restrictedTwoUnitRoutes s }

theorem restrictedTwoUnitSystem_def (q₁ q₂ : ℝ) (s : Fin 2) :
    restrictedTwoUnitSystem q₁ q₂ s =
      { origin := 0, dest := 1, qCRV := ![q₁, q₂] s, Routes := restrictedTwoUnitRoutes s } := rfl

@[simp, grind =] theorem restrictedTwoUnitSystem_routes (q₁ q₂ : ℝ) (s : Fin 2) :
    (restrictedTwoUnitSystem q₁ q₂ s).Routes = restrictedTwoUnitRoutes s := rfl

/-- Finite route-set instance for `restrictedTwoUnitSystem`. -/
instance instFintypeRestrictedTwoUnitSystemRoutes (q₁ q₂ : ℝ) (s : Fin 2) :
    Fintype (restrictedTwoUnitSystem q₁ q₂ s).Routes :=
  inferInstanceAs (Fintype (restrictedTwoUnitRoutes s))

/-- Explicit constructor `(x, y, z)` for concatenated route flows in
`EuclideanSpace ℝ (Σ s : Fin 2, restrictedTwoUnitRoutes s)`. -/
def vec21 (x y z : ℝ) : EuclideanSpace ℝ (Σ s : Fin 2, restrictedTwoUnitRoutes s) :=
  toLp 2 fun p ↦ if p.1 = 0 then (if p.2.val = 0 then x else y) else z

theorem vec21_def (x y z : ℝ) :
    vec21 x y z = toLp 2 fun p ↦ if p.1 = 0 then (if p.2.val = 0 then x else y) else z := rfl

@[simp, grind =] theorem vec21_ofLp_00 (x y z : ℝ) : (vec21 x y z).ofLp ⟨0, 0⟩ = x := rfl
@[simp, grind =] theorem vec21_ofLp_01 (x y z : ℝ) : (vec21 x y z).ofLp ⟨0, 1⟩ = y := rfl
@[simp, grind =] theorem vec21_ofLp_10 (x y z : ℝ) : (vec21 x y z).ofLp ⟨1, 0⟩ = z := rfl

/-- Route-link incidence matrix for the restricted two-unit network (`a = 0, b = 1`). -/
def restrictedTwoUnitIncidence : Matrix (Σ s : Fin 2, restrictedTwoUnitRoutes s) (Fin 2) ℝ :=
  Matrix.of fun p α ↦
    if p.1 = 0 ∧ p.2.val = 0 then (if α = 0 then 1 else 0) else (if α = 1 then 1 else 0)

theorem restrictedTwoUnitIncidence_def :
    restrictedTwoUnitIncidence = Matrix.of fun p α ↦
      if p.1 = 0 ∧ p.2.val = 0 then (if α = 0 then 1 else 0) else (if α = 1 then 1 else 0) := rfl

/-- `restrictedTwoUnitIncidence` is a `{0, 1}` incidence matrix. -/
theorem isIncidenceMatrix_restrictedTwoUnitIncidence :
    IsIncidenceMatrix restrictedTwoUnitIncidence := by
  rw [isIncidenceMatrix_iff]; rintro ⟨s, r⟩ α
  by_cases hs : s = 0 ∧ r = 0 <;> fin_cases α <;> simp [restrictedTwoUnitIncidence, hs]

/-- Link-flow conversion `(q_{0,0}, q_{0,1} + q_{1,0})` on the restricted two-unit network. -/
theorem routeToLink_restrictedTwoUnitIncidence
    (q : EuclideanSpace ℝ (Σ s : Fin 2, restrictedTwoUnitRoutes s)) :
    routeToLink restrictedTwoUnitIncidence q =
      vec2 (q.ofLp ⟨0, 0⟩) (q.ofLp ⟨0, 1⟩ + q.ofLp ⟨1, 0⟩) := by
  ext α; rw [routeToLink_ofLp_apply, Fintype.sum_sigma, Fin.sum_univ_two]
  dsimp [restrictedTwoUnitRoutes]; rw [Fin.sum_univ_two, Fin.sum_univ_one]
  fin_cases α <;> simp [restrictedTwoUnitIncidence]

/-- On the restricted two-unit network, the `3 × 3` route-delay Jacobian is never positive
definite. -/
theorem not_isPosDefOp_fderiv_restrictedTwoUnit {τ : Fin 2 → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Σ s : Fin 2, restrictedTwoUnitRoutes s)}
    (hτ : ∀ α : Fin 2,
      DifferentiableAt ℝ (τ α) ((routeToLink restrictedTwoUnitIncidence q).ofLp α)) :
    ¬ IsPosDefOp (fderiv ℝ (indepLinkRouteDelay restrictedTwoUnitIncidence τ) q) :=
  not_isPosDefOp_fderiv_indepLinkRouteDelay_of_dependent
    (routesLinearlyDependent_of_card_lt restrictedTwoUnitIncidence (by decide)) hτ

/-- Every unitwise zero-sum perturbation `g` on the restricted two-unit network has the form
`vec21 γ (-γ) 0`. -/
theorem eq_vec21_of_unitFlowSum_zero
    {g : EuclideanSpace ℝ (Σ s : Fin 2, restrictedTwoUnitRoutes s)}
    (hg : ∀ s, unitFlowSum g s = 0) :
    g = vec21 (g.ofLp ⟨0, 0⟩) (-g.ofLp ⟨0, 0⟩) 0 := by
  have h0 : g.ofLp ⟨0, 0⟩ + g.ofLp ⟨0, 1⟩ = 0 := by
    have hs0 := hg 0; rw [unitFlowSum_def] at hs0
    dsimp [restrictedTwoUnitRoutes] at hs0; rwa [Fin.sum_univ_two] at hs0
  have h1 : g.ofLp ⟨1, 0⟩ = 0 := by
    have hs1 := hg 1; rw [unitFlowSum_def] at hs1
    dsimp [restrictedTwoUnitRoutes] at hs1; rwa [Fin.sum_univ_one] at hs1
  ext ⟨s, r⟩; revert r
  fin_cases s <;> (dsimp [restrictedTwoUnitRoutes]; intro r; fin_cases r <;> simp [vec21_def, h1])
  linarith

/-- Despite failing ambient positive definiteness, the restricted two-unit Jacobian satisfies
`IsMultiUnitZeroSumPosDefOp` whenever `0 < deriv (τ 0)` and `0 ≤ deriv (τ 1)`. -/
theorem isMultiUnitZeroSumPosDefOp_restrictedTwoUnit {τ : Fin 2 → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Σ s : Fin 2, restrictedTwoUnitRoutes s)}
    (h0 : DifferentiableAt ℝ (τ 0) (q.ofLp ⟨0, 0⟩))
    (h1 : DifferentiableAt ℝ (τ 1) (q.ofLp ⟨0, 1⟩ + q.ofLp ⟨1, 0⟩))
    (hd0 : 0 < deriv (τ 0) (q.ofLp ⟨0, 0⟩))
    (hd1 : 0 ≤ deriv (τ 1) (q.ofLp ⟨0, 1⟩ + q.ofLp ⟨1, 0⟩)) :
    IsMultiUnitZeroSumPosDefOp (fderiv ℝ (indepLinkRouteDelay restrictedTwoUnitIncidence τ) q) := by
  have hτ : ∀ α : Fin 2,
      DifferentiableAt ℝ (τ α) ((routeToLink restrictedTwoUnitIncidence q).ofLp α) := by
    intro α; rw [routeToLink_restrictedTwoUnitIncidence]; fin_cases α; · exact h0
    · exact h1
  rw [isMultiUnitZeroSumPosDefOp_iff]; intro g hg_ne hg_sum
  have hg_eq := eq_vec21_of_unitFlowSum_zero hg_sum
  have hγ_ne : g.ofLp ⟨0, 0⟩ ≠ 0 := fun hγ0 ↦ hg_ne <| by
    rw [hg_eq, hγ0, neg_zero]; ext ⟨s, r⟩; simp [vec21_def]
  rw [inner_fderiv_indepLinkRouteDelay restrictedTwoUnitIncidence hτ, Fin.sum_univ_two,
    routeToLink_restrictedTwoUnitIncidence q, routeToLink_restrictedTwoUnitIncidence g, hg_eq]
  simp only [vec2_ofLp_zero, vec2_ofLp_one, vec21_ofLp_00, vec21_ofLp_01, vec21_ofLp_10, add_zero,
    neg_sq]
  have hpos0 := mul_pos hd0 (sq_pos_of_ne_zero hγ_ne)
  have hnn1 := mul_nonneg hd1 (sq_nonneg (g.ofLp ⟨0, 0⟩))
  linarith

/-- Multi-OD inverse uniqueness on the restricted two-unit network for `lamHDV < lamCRV`. -/
theorem subsingleton_multiUnitInverseCRVSet_restrictedTwoUnit {lamHDV lamCRV : ℝ}
    (hlam : lamHDV < lamCRV) (q₁ q₂ : ℝ) {τ : Fin 2 → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Σ s : Fin 2, restrictedTwoUnitRoutes s)}
    (h0 : DifferentiableAt ℝ (τ 0) (q.ofLp ⟨0, 0⟩))
    (h1 : DifferentiableAt ℝ (τ 1) (q.ofLp ⟨0, 1⟩ + q.ofLp ⟨1, 0⟩))
    (hd0 : 0 < deriv (τ 0) (q.ofLp ⟨0, 0⟩))
    (hd1 : 0 ≤ deriv (τ 1) (q.ofLp ⟨0, 1⟩ + q.ofLp ⟨1, 0⟩)) :
    (multiUnitInverseCRVSet (R_s := restrictedTwoUnitRoutes) lamHDV lamCRV
      (fun s ↦ (restrictedTwoUnitSystem q₁ q₂ s).qCRV)
      (indepLinkRouteDelay restrictedTwoUnitIncidence τ) q).Subsingleton := by
  have hτ : ∀ α : Fin 2,
      DifferentiableAt ℝ (τ α) ((routeToLink restrictedTwoUnitIncidence q).ofLp α) := by
    intro α; rw [routeToLink_restrictedTwoUnitIncidence]; fin_cases α; · exact h0
    · exact h1
  exact CRVUnit.subsingleton_multiUnitInverseCRVSet (restrictedTwoUnitSystem q₁ q₂) hlam
    (differentiableAt_indepLinkRouteDelay restrictedTwoUnitIncidence hτ)
    (isMultiUnitZeroSumPosDefOp_restrictedTwoUnit h0 h1 hd0 hd1)

/-- Explicit constructor `(w, x, y, z)` for two-unit route flows in
`EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2)`. -/
def vec22 (w x y z : ℝ) : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2) :=
  toLp 2 fun p ↦ match p with | ⟨0, 0⟩ => w | ⟨0, 1⟩ => x | ⟨1, 0⟩ => y | ⟨1, 1⟩ => z

theorem vec22_def (w x y z : ℝ) :
    vec22 w x y z = toLp 2 fun p ↦ match p with
      | ⟨0, 0⟩ => w | ⟨0, 1⟩ => x | ⟨1, 0⟩ => y | ⟨1, 1⟩ => z := rfl

@[simp, grind =] theorem vec22_ofLp_00 (w x y z : ℝ) : (vec22 w x y z).ofLp ⟨0, 0⟩ = w := rfl
@[simp, grind =] theorem vec22_ofLp_01 (w x y z : ℝ) : (vec22 w x y z).ofLp ⟨0, 1⟩ = x := rfl
@[simp, grind =] theorem vec22_ofLp_10 (w x y z : ℝ) : (vec22 w x y z).ofLp ⟨1, 0⟩ = y := rfl
@[simp, grind =] theorem vec22_ofLp_11 (w x y z : ℝ) : (vec22 w x y z).ofLp ⟨1, 1⟩ = z := rfl

@[simp, grind =] theorem vec22_eq_iff {w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂ : ℝ} :
    vec22 w₁ x₁ y₁ z₁ = vec22 w₂ x₂ y₂ z₂ ↔ w₁ = w₂ ∧ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦ ⟨congrArg (fun v ↦ v.ofLp ⟨0, 0⟩) h, congrArg (fun v ↦ v.ofLp ⟨0, 1⟩) h,
    congrArg (fun v ↦ v.ofLp ⟨1, 0⟩) h, congrArg (fun v ↦ v.ofLp ⟨1, 1⟩) h⟩,
    by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩

@[simp, grind =] theorem unitFlowSum_vec22_zero (w x y z : ℝ) :
    unitFlowSum (vec22 w x y z) 0 = w + x := by simp [unitFlowSum_def, Fin.sum_univ_two]

@[simp, grind =] theorem unitFlowSum_vec22_one (w x y z : ℝ) :
    unitFlowSum (vec22 w x y z) 1 = y + z := by simp [unitFlowSum_def, Fin.sum_univ_two]

/-- Every unitwise zero-sum perturbation in `EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2)` has the form
`vec22 γ₁ (-γ₁) γ₂ (-γ₂)`. -/
theorem eq_vec22_of_unitFlowSum_zero {g : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2)}
    (hg : ∀ s, unitFlowSum g s = 0) :
    g = vec22 (g.ofLp ⟨0, 0⟩) (-g.ofLp ⟨0, 0⟩) (g.ofLp ⟨1, 0⟩) (-g.ofLp ⟨1, 0⟩) := by
  have h0 : g.ofLp ⟨0, 0⟩ + g.ofLp ⟨0, 1⟩ = 0 := by
    simpa [unitFlowSum_def, Fin.sum_univ_two] using hg 0
  have h1 : g.ofLp ⟨1, 0⟩ + g.ofLp ⟨1, 1⟩ = 0 := by
    simpa [unitFlowSum_def, Fin.sum_univ_two] using hg 1
  ext ⟨s, r⟩; fin_cases s <;> fin_cases r <;> simp <;> linarith

/-- Two-unit `CRVUnit` system for the three-link network `(a, b, c)` on OD pair `(0, 1)`. -/
def threeLinkTwoUnitSystem (q₁ q₂ : ℝ) (s : Fin 2) : CRVUnit (Fin 2) :=
  { origin := 0, dest := 1, qCRV := ![q₁, q₂] s, Routes := Fin 2 }

theorem threeLinkTwoUnitSystem_def (q₁ q₂ : ℝ) (s : Fin 2) :
    threeLinkTwoUnitSystem q₁ q₂ s =
      { origin := 0, dest := 1, qCRV := ![q₁, q₂] s, Routes := Fin 2 } := rfl

@[simp, grind =] theorem threeLinkTwoUnitSystem_routes (q₁ q₂ : ℝ) (s : Fin 2) :
    (threeLinkTwoUnitSystem q₁ q₂ s).Routes = Fin 2 := rfl

/-- Finite route-set instance for `threeLinkTwoUnitSystem`. -/
instance instFintypeThreeLinkTwoUnitSystemRoutes (q₁ q₂ : ℝ) (s : Fin 2) :
    Fintype (threeLinkTwoUnitSystem q₁ q₂ s).Routes :=
  inferInstanceAs (Fintype (Fin 2))

/-- Route-link incidence matrix for the three-link two-unit network (`a = 0, b = 1, c = 2`). -/
def threeLinkTwoUnitIncidence : Matrix (Σ _ : Fin 2, Fin 2) (Fin 3) ℝ :=
  Matrix.of fun p α ↦ match p, α with
    | ⟨0, 0⟩, 0 => 1 | ⟨0, 1⟩, 1 => 1 | ⟨1, 0⟩, 1 => 1 | ⟨1, 1⟩, 2 => 1 | _, _ => 0

theorem threeLinkTwoUnitIncidence_def :
    threeLinkTwoUnitIncidence = Matrix.of fun p α ↦ match p, α with
      | ⟨0, 0⟩, 0 => 1 | ⟨0, 1⟩, 1 => 1 | ⟨1, 0⟩, 1 => 1 | ⟨1, 1⟩, 2 => 1 | _, _ => 0 := rfl

/-- Link-flow conversion `(q_{0,0}, q_{0,1} + q_{1,0}, q_{1,1})` on the three-link network. -/
theorem routeToLink_threeLinkTwoUnitIncidence (q : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2)) :
    routeToLink threeLinkTwoUnitIncidence q =
      vec3 (q.ofLp ⟨0, 0⟩) (q.ofLp ⟨0, 1⟩ + q.ofLp ⟨1, 0⟩) (q.ofLp ⟨1, 1⟩) := by
  ext α; rw [routeToLink_ofLp_apply, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]; fin_cases α <;> simp [threeLinkTwoUnitIncidence]

/-- On the three-link two-unit network, `4` routes share `3` links so the `4 × 4` route-delay
Jacobian is never positive definite on `ℝ⁴`. -/
theorem not_isPosDefOp_fderiv_threeLinkTwoUnit {τ : Fin 3 → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2)}
    (hτ : ∀ α : Fin 3,
      DifferentiableAt ℝ (τ α) ((routeToLink threeLinkTwoUnitIncidence q).ofLp α)) :
    ¬ IsPosDefOp (fderiv ℝ (indepLinkRouteDelay threeLinkTwoUnitIncidence τ) q) :=
  not_isPosDefOp_fderiv_indepLinkRouteDelay_of_dependent
    (routesLinearlyDependent_of_card_lt threeLinkTwoUnitIncidence (by decide)) hτ

/-- On the three-link two-unit network, `IsMultiUnitZeroSumPosDefOp` holds whenever
`0 < deriv (τ 0)`, `0 ≤ deriv (τ 1)`, and `0 < deriv (τ 2)`. -/
theorem isMultiUnitZeroSumPosDefOp_threeLinkTwoUnit {τ : Fin 3 → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2)}
    (h0 : DifferentiableAt ℝ (τ 0) (q.ofLp ⟨0, 0⟩))
    (h1 : DifferentiableAt ℝ (τ 1) (q.ofLp ⟨0, 1⟩ + q.ofLp ⟨1, 0⟩))
    (h2 : DifferentiableAt ℝ (τ 2) (q.ofLp ⟨1, 1⟩))
    (hd0 : 0 < deriv (τ 0) (q.ofLp ⟨0, 0⟩)) (hd1 : 0 ≤ deriv (τ 1) (q.ofLp ⟨0, 1⟩ + q.ofLp ⟨1, 0⟩))
    (hd2 : 0 < deriv (τ 2) (q.ofLp ⟨1, 1⟩)) :
    IsMultiUnitZeroSumPosDefOp (fderiv ℝ (indepLinkRouteDelay threeLinkTwoUnitIncidence τ) q) := by
  have hτ : ∀ α : Fin 3,
      DifferentiableAt ℝ (τ α) ((routeToLink threeLinkTwoUnitIncidence q).ofLp α) := by
    intro α; rw [routeToLink_threeLinkTwoUnitIncidence]; fin_cases α
    · exact h0
    · exact h1
    · exact h2
  rw [isMultiUnitZeroSumPosDefOp_iff]; intro g hg_ne hg_sum
  have hg_eq := eq_vec22_of_unitFlowSum_zero hg_sum
  have hne : g.ofLp ⟨0, 0⟩ ≠ 0 ∨ g.ofLp ⟨1, 0⟩ ≠ 0 := by
    by_contra! hall
    exact hg_ne (by rw [hg_eq, hall.1, hall.2]; ext ⟨s, r⟩; fin_cases s <;> fin_cases r <;> simp)
  rw [inner_fderiv_indepLinkRouteDelay threeLinkTwoUnitIncidence hτ, Fin.sum_univ_three,
    routeToLink_threeLinkTwoUnitIncidence q, routeToLink_threeLinkTwoUnitIncidence g, hg_eq]
  simp only [vec3_ofLp_zero, vec3_ofLp_one, vec3_ofLp_two, vec22_ofLp_00, vec22_ofLp_01,
    vec22_ofLp_10, vec22_ofLp_11, neg_sq]
  have hb := mul_nonneg hd1 (sq_nonneg (-g.ofLp ⟨0, 0⟩ + g.ofLp ⟨1, 0⟩))
  rcases hne with hγ1 | hγ2
  · have ha := mul_pos hd0 (sq_pos_of_ne_zero hγ1)
    have hc := mul_nonneg hd2.le (sq_nonneg (g.ofLp ⟨1, 0⟩))
    linarith
  · have ha := mul_nonneg hd0.le (sq_nonneg (g.ofLp ⟨0, 0⟩))
    have hc := mul_pos hd2 (sq_pos_of_ne_zero hγ2)
    linarith

/-- Multi-OD inverse uniqueness on the three-link two-unit network for `lamHDV < lamCRV`. -/
theorem subsingleton_multiUnitInverseCRVSet_threeLinkTwoUnit {lamHDV lamCRV : ℝ}
    (hlam : lamHDV < lamCRV) (q₁ q₂ : ℝ) {τ : Fin 3 → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2)}
    (h0 : DifferentiableAt ℝ (τ 0) (q.ofLp ⟨0, 0⟩))
    (h1 : DifferentiableAt ℝ (τ 1) (q.ofLp ⟨0, 1⟩ + q.ofLp ⟨1, 0⟩))
    (h2 : DifferentiableAt ℝ (τ 2) (q.ofLp ⟨1, 1⟩))
    (hd0 : 0 < deriv (τ 0) (q.ofLp ⟨0, 0⟩)) (hd1 : 0 ≤ deriv (τ 1) (q.ofLp ⟨0, 1⟩ + q.ofLp ⟨1, 0⟩))
    (hd2 : 0 < deriv (τ 2) (q.ofLp ⟨1, 1⟩)) :
    (multiUnitInverseCRVSet (R_s := fun _ : Fin 2 ↦ Fin 2) lamHDV lamCRV
      (fun s ↦ (threeLinkTwoUnitSystem q₁ q₂ s).qCRV)
      (indepLinkRouteDelay threeLinkTwoUnitIncidence τ) q).Subsingleton := by
  have hτ : ∀ α : Fin 3,
      DifferentiableAt ℝ (τ α) ((routeToLink threeLinkTwoUnitIncidence q).ofLp α) := by
    intro α; rw [routeToLink_threeLinkTwoUnitIncidence]; fin_cases α
    · exact h0
    · exact h1
    · exact h2
  exact CRVUnit.subsingleton_multiUnitInverseCRVSet (threeLinkTwoUnitSystem q₁ q₂) hlam
    (differentiableAt_indepLinkRouteDelay threeLinkTwoUnitIncidence hτ)
    (isMultiUnitZeroSumPosDefOp_threeLinkTwoUnit h0 h1 h2 hd0 hd1 hd2)

/-- Two-OD `CRVUnit` system (`u¹` from `0` to `1` via `{ac, bc}`, `u²` from `0` to `2` via
`{ad, bd}`). -/
def twoODTwoUnitSystem (q₁ q₂ : ℝ) (s : Fin 2) : CRVUnit (Fin 3) :=
  { origin := 0, dest := match s with | 0 => 1 | 1 => 2, qCRV := ![q₁, q₂] s, Routes := Fin 2 }

theorem twoODTwoUnitSystem_def (q₁ q₂ : ℝ) (s : Fin 2) :
    twoODTwoUnitSystem q₁ q₂ s =
      { origin := 0, dest := match s with | 0 => 1 | 1 => 2,
        qCRV := ![q₁, q₂] s, Routes := Fin 2 } := rfl

@[simp, grind =] theorem twoODTwoUnitSystem_routes (q₁ q₂ : ℝ) (s : Fin 2) :
    (twoODTwoUnitSystem q₁ q₂ s).Routes = Fin 2 := rfl

/-- Finite route-set instance for `twoODTwoUnitSystem`. -/
instance instFintypeTwoODTwoUnitSystemRoutes (q₁ q₂ : ℝ) (s : Fin 2) :
    Fintype (twoODTwoUnitSystem q₁ q₂ s).Routes :=
  inferInstanceAs (Fintype (Fin 2))

/-- Route-link incidence matrix for the two-OD network with links `(a, b, c, d)` indexed by
`(0, 1, 2, 3)` and routes `⟨0, 0⟩: ac`, `⟨0, 1⟩: bc`, `⟨1, 0⟩: ad`, `⟨1, 1⟩: bd`. -/
def twoODTwoUnitIncidence : Matrix (Σ _ : Fin 2, Fin 2) (Fin 4) ℝ :=
  Matrix.of fun p α ↦ match p, α with
    | ⟨0, 0⟩, 0 => 1 | ⟨0, 0⟩, 2 => 1 | ⟨0, 1⟩, 1 => 1 | ⟨0, 1⟩, 2 => 1
    | ⟨1, 0⟩, 0 => 1 | ⟨1, 0⟩, 3 => 1 | ⟨1, 1⟩, 1 => 1 | ⟨1, 1⟩, 3 => 1
    | _, _ => 0

theorem twoODTwoUnitIncidence_def :
    twoODTwoUnitIncidence = Matrix.of fun p α ↦ match p, α with
      | ⟨0, 0⟩, 0 => 1 | ⟨0, 0⟩, 2 => 1 | ⟨0, 1⟩, 1 => 1 | ⟨0, 1⟩, 2 => 1
      | ⟨1, 0⟩, 0 => 1 | ⟨1, 0⟩, 3 => 1 | ⟨1, 1⟩, 1 => 1 | ⟨1, 1⟩, 3 => 1
      | _, _ => 0 := rfl

/-- `twoODTwoUnitIncidence` is a `{0, 1}` incidence matrix. -/
theorem isIncidenceMatrix_twoODTwoUnitIncidence : IsIncidenceMatrix twoODTwoUnitIncidence := by
  rw [isIncidenceMatrix_iff]
  rintro ⟨s, r⟩ α; fin_cases s <;> fin_cases r <;> fin_cases α <;> simp [twoODTwoUnitIncidence]

/-- Link-flow conversion `(q_{0,0} + q_{1,0}, q_{0,1} + q_{1,1}, q_{0,0} + q_{0,1},
q_{1,0} + q_{1,1})` on the two-OD network. -/
theorem routeToLink_twoODTwoUnitIncidence (q : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2)) :
    routeToLink twoODTwoUnitIncidence q =
      vec4 (q.ofLp ⟨0, 0⟩ + q.ofLp ⟨1, 0⟩) (q.ofLp ⟨0, 1⟩ + q.ofLp ⟨1, 1⟩)
        (q.ofLp ⟨0, 0⟩ + q.ofLp ⟨0, 1⟩) (q.ofLp ⟨1, 0⟩ + q.ofLp ⟨1, 1⟩) := by
  ext α
  rw [routeToLink_ofLp_apply, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  fin_cases α <;> simp [twoODTwoUnitIncidence]

/-- The four routes `{ac, bc, ad, bd}` of the two-OD network are linearly dependent, with nonzero
unitwise zero-sum kernel vector `vec22 1 (-1) (-1) 1`. -/
theorem routesLinearlyDependent_twoODTwoUnitIncidence :
    RoutesLinearlyDependent twoODTwoUnitIncidence := by
  rw [routesLinearlyDependent_iff]
  refine ⟨vec22 1 (-1) (-1) 1, fun h0 ↦ ?_, ?_⟩
  · have h1 : (vec22 1 (-1) (-1) 1).ofLp ⟨0, 0⟩ = 0 := by simp [h0]
    norm_num at h1
  · rw [routeToLink_twoODTwoUnitIncidence]; ext α; fin_cases α <;> simp

/-- Exact quadratic form of the two-OD route-delay Jacobian on any multi-unit zero-sum direction
`g = vec22 γ₁ (-γ₁) γ₂ (-γ₂)`: link perturbations on `c` and `d` cancel identically, leaving
`(γ₁ + γ₂) ^ 2 * (deriv (τ 0) (q_{0,0} + q_{1,0}) + deriv (τ 1) (q_{0,1} + q_{1,1}))`. -/
theorem inner_fderiv_twoODTwoUnit_zeroSum {τ : Fin 4 → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2)}
    (hτ : ∀ α : Fin 4,
      DifferentiableAt ℝ (τ α) ((routeToLink twoODTwoUnitIncidence q).ofLp α))
    (γ₁ γ₂ : ℝ) :
    let g := vec22 γ₁ (-γ₁) γ₂ (-γ₂)
    inner ℝ g (fderiv ℝ (indepLinkRouteDelay twoODTwoUnitIncidence τ) q g) =
      (γ₁ + γ₂) ^ 2 * (deriv (τ 0) (q.ofLp ⟨0, 0⟩ + q.ofLp ⟨1, 0⟩) +
        deriv (τ 1) (q.ofLp ⟨0, 1⟩ + q.ofLp ⟨1, 1⟩)) := by
  intro g
  rw [inner_fderiv_indepLinkRouteDelay twoODTwoUnitIncidence hτ, Fin.sum_univ_four,
    routeToLink_twoODTwoUnitIncidence q, routeToLink_twoODTwoUnitIncidence g]
  simp only [g, vec4_ofLp_zero, vec4_ofLp_one, vec4_ofLp_two, vec4_ofLp_three, vec22_ofLp_00,
    vec22_ofLp_01, vec22_ofLp_10, vec22_ofLp_11]
  ring

/-- At the nonzero multi-unit zero-sum direction `g = vec22 1 (-1) (-1) 1` (`γ₁ = 1, γ₂ = -1`),
both the true Jacobian quadratic form and `(γ₁ + γ₂) ^ 2 * (t_c' + t_d')` vanish, so
`IsMultiUnitZeroSumPosDefOp` fails for every differentiable link-delay family `τ`. -/
theorem not_isMultiUnitZeroSumPosDefOp_twoODTwoUnit {τ : Fin 4 → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2)}
    (hτ : ∀ α : Fin 4,
      DifferentiableAt ℝ (τ α) ((routeToLink twoODTwoUnitIncidence q).ofLp α)) :
    let g := vec22 1 (-1) (-1) 1
    g ≠ 0 ∧ (∀ s, unitFlowSum g s = 0) ∧
      inner ℝ g (fderiv ℝ (indepLinkRouteDelay twoODTwoUnitIncidence τ) q g) = 0 ∧
      ((1 : ℝ) + (-1)) ^ 2 *
        (deriv (τ 2) ((routeToLink twoODTwoUnitIncidence q).ofLp 2) +
          deriv (τ 3) ((routeToLink twoODTwoUnitIncidence q).ofLp 3)) = 0 ∧
      ¬ IsMultiUnitZeroSumPosDefOp
        (fderiv ℝ (indepLinkRouteDelay twoODTwoUnitIncidence τ) q) := by
  intro g
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have h1 : g.ofLp ⟨0, 0⟩ = 0 := by simp [h0]
    simp [g] at h1
  have hg_sum : ∀ s, unitFlowSum g s = 0 := fun s ↦ by fin_cases s <;> simp [g]
  have hquad0 : inner ℝ g (fderiv ℝ (indepLinkRouteDelay twoODTwoUnitIncidence τ) q g) = 0 := by
    have h := inner_fderiv_twoODTwoUnit_zeroSum hτ 1 (-1)
    have hge : vec22 1 (-1) (-1) (-(-1)) = g := by simp [g]
    dsimp at h; rw [hge] at h; rw [h]; ring
  refine ⟨hg_ne, hg_sum, hquad0, by ring, fun hpos ↦ ?_⟩
  exact (isMultiUnitZeroSumPosDefOp_iff.mp hpos g hg_ne hg_sum).ne' hquad0

private lemma mem_multiUnitRouteFleetAssign_twoOD_link50
    {q f : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2)}
    (hq_link : routeToLink twoODTwoUnitIncidence q = vec4 200 200 200 200)
    (hf_feas : f ∈ multiUnitFeasibleFlows (fun _ : Fin 2 ↦ Fin 2) ![50, 50])
    (hf_link : routeToLink twoODTwoUnitIncidence f = vec4 50 50 50 50) :
    f ∈ multiUnitRouteFleetAssign 0 1 ![50, 50]
      (indepLinkRouteDelay twoODTwoUnitIncidence (fun _ ↦ quadBPR)) (q - f) := by
  rw [mem_multiUnitRouteFleetAssign_iff_forall]; refine ⟨hf_feas, fun f' hf' ↦ ?_⟩
  have hh_link : routeToLink twoODTwoUnitIncidence (q - f) = vec4 150 150 150 150 := by
    rw [map_sub, hq_link, hf_link]; ext α; fin_cases α <;> norm_num
  have hsc := (strictConvexOn_singleLinkObj_of_lamCRV_pos le_rfl zero_lt_one
    (by norm_num : (0 : ℝ) ≤ 150) quadBPR_reg.2.1 quadBPR_reg.2.2.convexOn).convexOn
  let φ' := routeToLink twoODTwoUnitIncidence f'
  have hφ'_nn : ∀ α : Fin 4, φ'.ofLp α ∈ Ici (0 : ℝ) := fun α ↦
    isNonnegFlow_iff.mp (isIncidenceMatrix_twoODTwoUnitIncidence.isNonnegFlow_routeToLink hf'.1) α
  have hs0 : f'.ofLp ⟨0, 0⟩ + f'.ofLp ⟨0, 1⟩ = 50 := by
    simpa [unitFlowSum_def, Fin.sum_univ_two] using hf'.2 0
  have hs1 : f'.ofLp ⟨1, 0⟩ + f'.ofLp ⟨1, 1⟩ = 50 := by
    simpa [unitFlowSum_def, Fin.sum_univ_two] using hf'.2 1
  have hφ2 : φ'.ofLp 2 = 50 := by simp [φ', routeToLink_twoODTwoUnitIncidence, hs0]
  have hφ3 : φ'.ofLp 3 = 50 := by simp [φ', routeToLink_twoODTwoUnitIncidence, hs1]
  have hsum01 : (1 / 2 : ℝ) * φ'.ofLp 0 + (1 / 2 : ℝ) * φ'.ofLp 1 = 50 := by
    simp only [φ', routeToLink_twoODTwoUnitIncidence, vec4_ofLp_zero, vec4_ofLp_one]; linarith
  have hm := hsc.2 (hφ'_nn 0) (hφ'_nn 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hm; rw [hsum01] at hm
  rw [fleetObj_indepLinkRouteDelay_eq_sum, fleetObj_indepLinkRouteDelay_eq_sum, hh_link, hf_link,
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [vec4_ofLp_zero, vec4_ofLp_one, vec4_ofLp_two, vec4_ofLp_three]
  change singleLinkObj 0 1 quadBPR 150 50 + singleLinkObj 0 1 quadBPR 150 50 +
      singleLinkObj 0 1 quadBPR 150 50 + singleLinkObj 0 1 quadBPR 150 50 ≤
    singleLinkObj 0 1 quadBPR 150 (φ'.ofLp 0) + singleLinkObj 0 1 quadBPR 150 (φ'.ofLp 1) +
      singleLinkObj 0 1 quadBPR 150 (φ'.ofLp 2) + singleLinkObj 0 1 quadBPR 150 (φ'.ofLp 3)
  rw [hφ2, hφ3]; linarith

/-- Route-level non-uniqueness vs. repaired link-level uniqueness on the two-OD network: under
selfish `(0, 1)` routing, identical `C^∞` strictly increasing strictly convex delays `quadBPR`, unit
fleet sizes `qCRV = ![50, 50]` (`fun s ↦ (twoODTwoUnitSystem 50 50 s).qCRV`), and total route flow
`q = vec22 100 100 100 100`, both `vec22 50 0 0 50` and `vec22 0 50 50 0` belong to
`multiUnitInverseCRVSet` (`≠`), whereas the induced CRV link-flow set is `{vec4 50 50 50 50}`. -/
theorem twoODTwoUnit_selfish_nonunique_route_unique_link :
    let t := indepLinkRouteDelay twoODTwoUnitIncidence (fun _ : Fin 4 ↦ quadBPR)
    let q := vec22 100 100 100 100
    let qCRV := fun s ↦ (twoODTwoUnitSystem 50 50 s).qCRV
    (0 : ℝ) < 1 ∧ ContDiff ℝ ⊤ quadBPR ∧ StrictMonoOn quadBPR (Ici 0) ∧
      StrictConvexOn ℝ (Ici 0) quadBPR ∧
      vec22 50 0 0 50 ∈ multiUnitInverseCRVSet 0 1 qCRV t q ∧
      vec22 0 50 50 0 ∈ multiUnitInverseCRVSet 0 1 qCRV t q ∧
      vec22 50 0 0 50 ≠ vec22 0 50 50 0 ∧
      routeToLink twoODTwoUnitIncidence '' multiUnitInverseCRVSet 0 1 qCRV t q =
        {vec4 50 50 50 50} := by
  intro t q qCRV
  have hqCRV : qCRV = ![50, 50] := funext fun s ↦ by fin_cases s <;> rfl
  have hq_link : routeToLink twoODTwoUnitIncidence q = vec4 200 200 200 200 := by
    rw [routeToLink_twoODTwoUnitIncidence]; simp [q]; norm_num
  have hf1_link : routeToLink twoODTwoUnitIncidence (vec22 50 0 0 50) = vec4 50 50 50 50 := by
    rw [routeToLink_twoODTwoUnitIncidence]; simp
  have hf2_link : routeToLink twoODTwoUnitIncidence (vec22 0 50 50 0) = vec4 50 50 50 50 := by
    rw [routeToLink_twoODTwoUnitIncidence]; simp
  have hfeas : ∀ f : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 2),
      IsNonnegFlow (q - f) → IsNonnegFlow f →
      (∀ s, unitFlowSum f s = (![50, 50] : Fin 2 → ℝ) s) →
      routeToLink twoODTwoUnitIncidence f = vec4 50 50 50 50 →
      f ∈ multiUnitInverseCRVSet 0 1 qCRV t q := by
    intro f hqf hf hs hfl
    rw [hqCRV]
    exact ⟨hqf, mem_multiUnitRouteFleetAssign_twoOD_link50 hq_link ⟨hf, hs⟩ hfl⟩
  have hf1_inv := hfeas _ (isNonnegFlow_iff.mpr fun ⟨s, r⟩ ↦ by
      fin_cases s <;> fin_cases r <;> simp [q] <;> norm_num)
    (isNonnegFlow_iff.mpr fun ⟨s, r⟩ ↦ by fin_cases s <;> fin_cases r <;> simp)
    (fun s ↦ by fin_cases s <;> simp) hf1_link
  have hf2_inv := hfeas _ (isNonnegFlow_iff.mpr fun ⟨s, r⟩ ↦ by
      fin_cases s <;> fin_cases r <;> simp [q] <;> norm_num)
    (isNonnegFlow_iff.mpr fun ⟨s, r⟩ ↦ by fin_cases s <;> fin_cases r <;> simp)
    (fun s ↦ by fin_cases s <;> simp) hf2_link
  have hd200 : HasDerivAt quadBPR (2 * 200) 200 := by
    rw [quadBPR_def]; simpa [pow_one] using (hasDerivAt_pow 2 (200 : ℝ)).const_add 1
  have hsub :
      (routeToLink twoODTwoUnitIncidence ''
        multiUnitInverseCRVSet 0 1 qCRV t q).Subsingleton :=
    CRVUnit.subsingleton_image_routeToLink_multiUnitInverseCRVSet
      (twoODTwoUnitSystem 50 50) twoODTwoUnitIncidence zero_lt_one
      (τ := fun _ ↦ quadBPR) (q := q)
      (fun α ↦ by
        change DifferentiableAt ℝ quadBPR ((routeToLink twoODTwoUnitIncidence q).ofLp α)
        rw [hq_link]; fin_cases α <;> (dsimp; exact hd200.differentiableAt))
      (fun α ↦ by
        change 0 < deriv quadBPR ((routeToLink twoODTwoUnitIncidence q).ofLp α)
        rw [hq_link]; fin_cases α <;> (dsimp; rw [hd200.deriv]; norm_num))
  exact ⟨zero_lt_one, quadBPR_reg.1, quadBPR_reg.2.1, quadBPR_reg.2.2, hf1_inv, hf2_inv,
    by rw [ne_eq, vec22_eq_iff]; norm_num,
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨vec22 50 0 0 50, hf1_inv, hf1_link⟩,
      fun _ hφ ↦ hsub hφ ⟨vec22 50 0 0 50, hf1_inv, hf1_link⟩⟩⟩

end TwoUnitNetworks

end Papers.arxiv_2506_22966
