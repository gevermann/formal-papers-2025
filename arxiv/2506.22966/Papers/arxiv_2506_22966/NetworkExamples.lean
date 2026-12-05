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

public import Papers.arxiv_2506_22966.LinkAdditive

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Concrete Network Topologies, Interdependent Link Delays, and Signalized Intersections

This module formalizes the concrete network examples from Appendix C.1–C.3 of
`arXiv:2506.22966v1`, illustrating when route-level and link-level inverse fleet assignment
uniqueness hold or fail:

1. **Two-route network (`c-a-d` and `c-b-d`, Appendix C.1)**: incidence matrix
   `twoRouteIncidence`, linear independence of routes, explicit route-delay vector and Jacobian,
   positive definiteness (allowing common sections `c` and `d` to be void), and route-level
   inverse uniqueness for `lamHDV < lamCRV`.
2. **Network `'8'` (`a-c`, `a-d`, `b-c`, `b-d`, Appendix C.2)**: 4D flow constructor `vec4`,
   incidence matrix `network8Incidence`, kernel direction `vec4 1 (-1) (-1) 1`, linear dependence
   of routes, explicit delay vector and Jacobian row-sum identity `row₀ + row₃ = row₁ + row₂`,
   link-flow inverse uniqueness via repaired Theorem 28, and the two selfish `(0, 1)` subcases at
   total link flow `200` on each link (`q = (100, 100, 100, 100)` with multiple optimal CRV route
   flows vs. `q = (200, 0, 0, 200)` with unique optimal CRV route flow `(50, 0, 0, 50)`).
3. **Interdependent link delays and signalized intersections (Appendix C.3)**: cross-link affine
   delay model `interdepLinkDelay δ₁ δ₂`, link-space positive definiteness (`|δ₁ + δ₂| < 2`, and
   `δ₁ + δ₂ < 2` when `0 ≤ δ₁ + δ₂`), two-route zero-sum positive definiteness (`δ₁ + δ₂ < 2` for
   all `δ₁, δ₂`), separation at `(δ₁, δ₂) = (-2, -2)`, explicit inverse non-uniqueness at
   `(δ₁, δ₂) = (2, 1)` under the malicious strategy `(-1, 0)`, and differentiability, strict
   monotonicity, strict convexity, and link-space Jacobian positive definiteness of the
   Webster–Cobbe signalized intersection delay `websterDelay`.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2506.22966»`:

* `Papers.«arxiv-2506.22966».vec4`: explicit 4D Euclidean flow vector constructor and
  coordinate/simplex APIs.
* `Papers.«arxiv-2506.22966».twoRouteIncidence`,
  `Papers.«arxiv-2506.22966».routesLinearlyIndependent_twoRouteIncidence`,
  `Papers.«arxiv-2506.22966».indepLinkRouteDelay_twoRouteIncidence`,
  `Papers.«arxiv-2506.22966».fderiv_indepLinkRouteDelay_twoRouteIncidence`,
  `Papers.«arxiv-2506.22966».isPosDefOp_fderiv_twoRouteIncidence`,
  `Papers.«arxiv-2506.22966».subsingleton_inverseCRVSet_twoRouteIncidence`: two-route network
  analysis.
* `Papers.«arxiv-2506.22966».network8Incidence`,
  `Papers.«arxiv-2506.22966».routeToLink_network8Incidence_kernel`,
  `Papers.«arxiv-2506.22966».routesLinearlyDependent_network8Incidence`,
  `Papers.«arxiv-2506.22966».indepLinkRouteDelay_network8Incidence`,
  `Papers.«arxiv-2506.22966».fderiv_network8_row_sum`,
  `Papers.«arxiv-2506.22966».network8_selfish_case_a`,
  `Papers.«arxiv-2506.22966».network8_selfish_case_b`: Network `'8'` analysis and subcases (a)
  and (b).
* `Papers.«arxiv-2506.22966».interdepLinkDelay`, `Papers.«arxiv-2506.22966».interdepLinkJac`,
  `Papers.«arxiv-2506.22966».isPosDefOp_fderiv_interdepLinkDelay_iff`,
  `Papers.«arxiv-2506.22966».inner_fderiv_twoRoute_interdepLinkDelay_diff`,
  `Papers.«arxiv-2506.22966».isZeroSumPosDefOp_fderiv_twoRoute_interdepLinkDelay_iff`,
  `Papers.«arxiv-2506.22966».interdepLinkDelay_neg_two_zeroSumPosDef_not_posDef`,
  `Papers.«arxiv-2506.22966».nonunique_inverse_interdepLinkDelay_two_one`: interdependent link-delay
  model, zero-sum vs. link-space positive definiteness at `(-2, -2)`, and explicit inverse
  non-uniqueness counterexample at `δ₁ = 2, δ₂ = 1`.
* `Papers.«arxiv-2506.22966».websterDelay`,
  `Papers.«arxiv-2506.22966».differentiableAt_websterDelay`,
  `Papers.«arxiv-2506.22966».deriv_websterDelay_pos`,
  `Papers.«arxiv-2506.22966».strictMonoOn_websterDelay`,
  `Papers.«arxiv-2506.22966».strictConvexOn_websterDelay`,
  `Papers.«arxiv-2506.22966».isPosDefOp_fderiv_indepLinkDelayVec_websterDelay`: Webster–Cobbe
  signalized intersection delay model.

## Source correspondence

Formalizes Appendix C (`\label{Sec_Examples}`), Subsections C.1–C.3 (`\label{Sec_Net8}`) of
`arXiv:2506.22966v1` in `namespace Papers.«arxiv-2506.22966»`:

* Subsection C.1 (Two routes `c-a-d` and `c-b-d`):
  `Papers.«arxiv-2506.22966».twoRouteIncidence`,
  `Papers.«arxiv-2506.22966».isIncidenceMatrix_twoRouteIncidence`,
  `Papers.«arxiv-2506.22966».routesLinearlyIndependent_twoRouteIncidence`,
  `Papers.«arxiv-2506.22966».indepLinkRouteDelay_twoRouteIncidence`,
  `Papers.«arxiv-2506.22966».fderiv_indepLinkRouteDelay_twoRouteIncidence`,
  `Papers.«arxiv-2506.22966».isPosDefOp_fderiv_twoRouteIncidence`,
  `Papers.«arxiv-2506.22966».subsingleton_inverseCRVSet_twoRouteIncidence`.
* Subsection C.2 (`\label{Sec_Net8}`, Network `'8'`): `Papers.«arxiv-2506.22966».vec4`,
  `Papers.«arxiv-2506.22966».network8Incidence`,
  `Papers.«arxiv-2506.22966».isIncidenceMatrix_network8Incidence`,
  `Papers.«arxiv-2506.22966».routeToLink_network8Incidence_kernel`,
  `Papers.«arxiv-2506.22966».routesLinearlyDependent_network8Incidence`,
  `Papers.«arxiv-2506.22966».indepLinkRouteDelay_network8Incidence`,
  `Papers.«arxiv-2506.22966».fderiv_indepLinkRouteDelay_network8Incidence`,
  `Papers.«arxiv-2506.22966».fderiv_network8_row_sum`,
  `Papers.«arxiv-2506.22966».subsingleton_image_routeToLink_inverseCRVSet_network8`,
  `Papers.«arxiv-2506.22966».network8_selfish_case_a`,
  `Papers.«arxiv-2506.22966».network8_selfish_case_b`.
* Subsection C.3 (Interdependent link flows and Webster–Cobbe intersection delay):
  `Papers.«arxiv-2506.22966».interdepLinkDelay`,
  `Papers.«arxiv-2506.22966».interdepLinkJac`,
  `Papers.«arxiv-2506.22966».isPosDefOp_fderiv_interdepLinkDelay_iff`,
  `Papers.«arxiv-2506.22966».isPosDefOp_fderiv_interdepLinkDelay_iff_of_nonneg`,
  `Papers.«arxiv-2506.22966».depLinkRouteDelay_twoRoute_interdepLinkDelay`,
  `Papers.«arxiv-2506.22966».inner_fderiv_twoRoute_interdepLinkDelay_diff`,
  `Papers.«arxiv-2506.22966».isZeroSumPosDefOp_fderiv_twoRoute_interdepLinkDelay_iff`,
  `Papers.«arxiv-2506.22966».interdepLinkDelay_neg_two_zeroSumPosDef_not_posDef`,
  `Papers.«arxiv-2506.22966».nonunique_inverse_interdepLinkDelay_two_one`,
  `Papers.«arxiv-2506.22966».websterDelay`,
  `Papers.«arxiv-2506.22966».differentiableAt_websterDelay`,
  `Papers.«arxiv-2506.22966».deriv_websterDelay_pos`,
  `Papers.«arxiv-2506.22966».strictMonoOn_websterDelay`,
  `Papers.«arxiv-2506.22966».strictConvexOn_websterDelay`,
  `Papers.«arxiv-2506.22966».isPosDefOp_fderiv_indepLinkDelayVec_websterDelay`.
-/

@[expose] public section

namespace Papers.arxiv_2506_22966

open Filter Set WithLp
open scoped Topology

/-! ### 1. Four-coordinate Euclidean flow vectors -/

section Vec4

/-- Four-coordinate Euclidean flow vector `(w, x, y, z)` in `EuclideanSpace ℝ (Fin 4)` (indexed
with `(0, 1, 2, 3)` corresponding to links `(a, b, c, d)` or routes `(r₁, r₂, r₃, r₄)`). -/
def vec4 (w x y z : ℝ) : EuclideanSpace ℝ (Fin 4) := !₂[w, x, y, z]

theorem vec4_def (w x y z : ℝ) : vec4 w x y z = !₂[w, x, y, z] := rfl
@[simp, grind =] theorem vec4_ofLp_zero (w x y z : ℝ) : (vec4 w x y z).ofLp 0 = w := rfl
@[simp, grind =] theorem vec4_ofLp_one (w x y z : ℝ) : (vec4 w x y z).ofLp 1 = x := rfl
@[simp, grind =] theorem vec4_ofLp_two (w x y z : ℝ) : (vec4 w x y z).ofLp 2 = y := rfl
@[simp, grind =] theorem vec4_ofLp_three (w x y z : ℝ) : (vec4 w x y z).ofLp 3 = z := rfl

@[simp, grind =]
theorem vec4_eq_iff {w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂ : ℝ} :
    vec4 w₁ x₁ y₁ z₁ = vec4 w₂ x₂ y₂ z₂ ↔ w₁ = w₂ ∧ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦ ⟨congrArg (fun v ↦ v.ofLp 0) h, congrArg (fun v ↦ v.ofLp 1) h,
    congrArg (fun v ↦ v.ofLp 2) h, congrArg (fun v ↦ v.ofLp 3) h⟩,
    by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩

@[simp, grind =]
theorem flowSum_vec4 (w x y z : ℝ) : flowSum (vec4 w x y z) = w + x + y + z := by
  rw [flowSum_def, Fin.sum_univ_four, vec4_ofLp_zero, vec4_ofLp_one, vec4_ofLp_two,
    vec4_ofLp_three]

@[grind =]
theorem isNonnegFlow_vec4_iff {w x y z : ℝ} :
    IsNonnegFlow (vec4 w x y z) ↔ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  rw [isNonnegFlow_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp

@[grind =]
theorem mem_feasibleFlows_vec4_iff {qCRV w x y z : ℝ} :
    vec4 w x y z ∈ feasibleFlows (Fin 4) qCRV ↔
      (0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∧ w + x + y + z = qCRV := by
  rw [mem_feasibleFlows_iff, isNonnegFlow_vec4_iff, flowSum_vec4]

end Vec4

/-! ### 2. Appendix C.1: Two-route network (`c-a-d` and `c-b-d`) -/

section TwoRouteNetwork

/-- Route-link incidence matrix for the general two-route network with links `(a, b, c, d)` indexed
by `(0, 1, 2, 3)`: route `0` traverses `c-a-d` (`{0, 2, 3}`) and route `1` traverses `c-b-d`
(`{1, 2, 3}`). -/
def twoRouteIncidence : Matrix (Fin 2) (Fin 4) ℝ :=
  ![![1, 0, 1, 1], ![0, 1, 1, 1]]

theorem twoRouteIncidence_def :
    twoRouteIncidence = ![![1, 0, 1, 1], ![0, 1, 1, 1]] := rfl

/-- `twoRouteIncidence` is a `{0, 1}`-valued route-link incidence matrix. -/
theorem isIncidenceMatrix_twoRouteIncidence : IsIncidenceMatrix twoRouteIncidence := by
  rw [isIncidenceMatrix_iff]
  intro r α
  fin_cases r <;> fin_cases α <;> simp [twoRouteIncidence]

/-- Explicit link-flow vector `(q₀, q₁, q₀ + q₁, q₀ + q₁)` induced by route flow `q` on the
two-route network. -/
theorem routeToLink_twoRouteIncidence (q : EuclideanSpace ℝ (Fin 2)) :
    routeToLink twoRouteIncidence q =
      vec4 (q.ofLp 0) (q.ofLp 1) (q.ofLp 0 + q.ofLp 1) (q.ofLp 0 + q.ofLp 1) := by
  ext α
  rw [routeToLink_ofLp_apply, Fin.sum_univ_two]
  fin_cases α <;> simp [twoRouteIncidence]

/-- The two routes `c-a-d` and `c-b-d` are linearly independent. -/
theorem routesLinearlyIndependent_twoRouteIncidence :
    RoutesLinearlyIndependent twoRouteIncidence := by
  rw [routesLinearlyIndependent_iff]
  intro v hv
  rw [routeToLink_twoRouteIncidence] at hv
  have h0 : v.ofLp 0 = 0 := by simpa using congrArg (fun u ↦ u.ofLp 0) hv
  have h1 : v.ofLp 1 = 0 := by simpa using congrArg (fun u ↦ u.ofLp 1) hv
  ext r
  fin_cases r <;> simp [h0, h1]

/-- Explicit route travel-time vector `(τ_c(q₀ + q₁) + τ_d(q₀ + q₁)) • (1, 1) + (τ_a(q₀),
τ_b(q₁))` on the two-route network. -/
theorem indepLinkRouteDelay_twoRouteIncidence (τ : Fin 4 → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    indepLinkRouteDelay twoRouteIncidence τ q =
      (τ 2 (q.ofLp 0 + q.ofLp 1) + τ 3 (q.ofLp 0 + q.ofLp 1)) • vec2 1 1 +
        vec2 (τ 0 (q.ofLp 0)) (τ 1 (q.ofLp 1)) := by
  ext r
  rw [indepLinkRouteDelay_ofLp_apply, routeToLink_twoRouteIncidence, Fin.sum_univ_four]
  fin_cases r <;> simp [twoRouteIncidence] <;> ring

private theorem differentiableAt_links_twoRouteIncidence {τ : Fin 4 → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)}
    (h0 : DifferentiableAt ℝ (τ 0) (q.ofLp 0))
    (h1 : DifferentiableAt ℝ (τ 1) (q.ofLp 1))
    (h2 : DifferentiableAt ℝ (τ 2) (q.ofLp 0 + q.ofLp 1))
    (h3 : DifferentiableAt ℝ (τ 3) (q.ofLp 0 + q.ofLp 1)) :
    ∀ α : Fin 4, DifferentiableAt ℝ (τ α) ((routeToLink twoRouteIncidence q).ofLp α) := by
  intro α
  rw [routeToLink_twoRouteIncidence]
  fin_cases α
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Explicit Jacobian action of `indepLinkRouteDelay twoRouteIncidence τ` at `q`, decomposing into
the diagonal split-link terms `τ_a'(q₀)`, `τ_b'(q₁)` and the rank-one common-section term
`(τ_c'(q₀ + q₁) + τ_d'(q₀ + q₁)) • [[1, 1], [1, 1]]`. -/
theorem fderiv_indepLinkRouteDelay_twoRouteIncidence {τ : Fin 4 → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)}
    (h0 : DifferentiableAt ℝ (τ 0) (q.ofLp 0))
    (h1 : DifferentiableAt ℝ (τ 1) (q.ofLp 1))
    (h2 : DifferentiableAt ℝ (τ 2) (q.ofLp 0 + q.ofLp 1))
    (h3 : DifferentiableAt ℝ (τ 3) (q.ofLp 0 + q.ofLp 1))
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (indepLinkRouteDelay twoRouteIncidence τ) q v =
      vec2 (deriv (τ 0) (q.ofLp 0) * v.ofLp 0) (deriv (τ 1) (q.ofLp 1) * v.ofLp 1) +
        ((deriv (τ 2) (q.ofLp 0 + q.ofLp 1) + deriv (τ 3) (q.ofLp 0 + q.ofLp 1)) *
          (v.ofLp 0 + v.ofLp 1)) • vec2 1 1 := by
  have hτ := differentiableAt_links_twoRouteIncidence h0 h1 h2 h3
  rw [fderiv_indepLinkRouteDelay twoRouteIncidence hτ, sum_apply, Fin.sum_univ_four]
  ext r
  simp only [PiLp.add_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
    linkRankOneOp_ofLp_apply, routeToLink_twoRouteIncidence, Fin.sum_univ_two]
  fin_cases r <;> simp [twoRouteIncidence] <;> ring

/-- Positive definiteness of the two-route Jacobian whenever the split sections `a, b` have
strictly positive delay derivatives (`0 < deriv (τ 0) q₀`, `0 < deriv (τ 1) q₁`) and the (possibly
void) common sections `c, d` have nonnegative delay derivatives (`0 ≤ deriv (τ 2)`, `0 ≤ deriv
(τ 3)`). -/
theorem isPosDefOp_fderiv_twoRouteIncidence {τ : Fin 4 → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)}
    (h0 : DifferentiableAt ℝ (τ 0) (q.ofLp 0))
    (h1 : DifferentiableAt ℝ (τ 1) (q.ofLp 1))
    (h2 : DifferentiableAt ℝ (τ 2) (q.ofLp 0 + q.ofLp 1))
    (h3 : DifferentiableAt ℝ (τ 3) (q.ofLp 0 + q.ofLp 1))
    (hd0 : 0 < deriv (τ 0) (q.ofLp 0))
    (hd1 : 0 < deriv (τ 1) (q.ofLp 1))
    (hd2 : 0 ≤ deriv (τ 2) (q.ofLp 0 + q.ofLp 1))
    (hd3 : 0 ≤ deriv (τ 3) (q.ofLp 0 + q.ofLp 1)) :
    IsPosDefOp (fderiv ℝ (indepLinkRouteDelay twoRouteIncidence τ) q) := by
  have hτ := differentiableAt_links_twoRouteIncidence h0 h1 h2 h3
  rw [isPosDefOp_iff]
  intro v hv
  rw [inner_fderiv_indepLinkRouteDelay twoRouteIncidence hτ, Fin.sum_univ_four,
    routeToLink_twoRouteIncidence q, routeToLink_twoRouteIncidence v]
  simp only [vec4_ofLp_zero, vec4_ofLp_one, vec4_ofLp_two, vec4_ofLp_three]
  have hv_sq : 0 < (v.ofLp 0) ^ 2 ∨ 0 < (v.ofLp 1) ^ 2 := by
    by_cases hv0 : v.ofLp 0 = 0
    · right
      have hv1 : v.ofLp 1 ≠ 0 := fun h10 ↦ hv <| by
        ext r; fin_cases r <;> simp [hv0, h10]
      exact sq_pos_of_ne_zero hv1
    · exact Or.inl (sq_pos_of_ne_zero hv0)
  have hc_nonneg : 0 ≤ deriv (τ 2) (q.ofLp 0 + q.ofLp 1) * (v.ofLp 0 + v.ofLp 1) ^ 2 :=
    mul_nonneg hd2 (sq_nonneg _)
  have hd_nonneg : 0 ≤ deriv (τ 3) (q.ofLp 0 + q.ofLp 1) * (v.ofLp 0 + v.ofLp 1) ^ 2 :=
    mul_nonneg hd3 (sq_nonneg _)
  rcases hv_sq with hpos0 | hpos1
  · have ha : 0 < deriv (τ 0) (q.ofLp 0) * (v.ofLp 0) ^ 2 := mul_pos hd0 hpos0
    have hb : 0 ≤ deriv (τ 1) (q.ofLp 1) * (v.ofLp 1) ^ 2 := mul_nonneg hd1.le (sq_nonneg _)
    linarith
  · have ha : 0 ≤ deriv (τ 0) (q.ofLp 0) * (v.ofLp 0) ^ 2 := mul_nonneg hd0.le (sq_nonneg _)
    have hb : 0 < deriv (τ 1) (q.ofLp 1) * (v.ofLp 1) ^ 2 := mul_pos hd1 hpos1
    linarith

/-- Inverse fleet assignment uniqueness on the general two-route network `c-a-d` / `c-b-d` for
`lamHDV < lamCRV`. -/
theorem subsingleton_inverseCRVSet_twoRouteIncidence {lamHDV lamCRV : ℝ}
    (hlam : lamHDV < lamCRV) (qCRV : ℝ) {τ : Fin 4 → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)}
    (h0 : DifferentiableAt ℝ (τ 0) (q.ofLp 0))
    (h1 : DifferentiableAt ℝ (τ 1) (q.ofLp 1))
    (h2 : DifferentiableAt ℝ (τ 2) (q.ofLp 0 + q.ofLp 1))
    (h3 : DifferentiableAt ℝ (τ 3) (q.ofLp 0 + q.ofLp 1))
    (hd0 : 0 < deriv (τ 0) (q.ofLp 0))
    (hd1 : 0 < deriv (τ 1) (q.ofLp 1))
    (hd2 : 0 ≤ deriv (τ 2) (q.ofLp 0 + q.ofLp 1))
    (hd3 : 0 ≤ deriv (τ 3) (q.ofLp 0 + q.ofLp 1)) :
    (inverseCRVSet lamHDV lamCRV qCRV (indepLinkRouteDelay twoRouteIncidence τ) q).Subsingleton :=
  subsingleton_inverseCRVSet hlam qCRV
    (differentiableAt_indepLinkRouteDelay twoRouteIncidence
      (differentiableAt_links_twoRouteIncidence h0 h1 h2 h3))
    (isPosDefOp_fderiv_twoRouteIncidence h0 h1 h2 h3 hd0 hd1 hd2 hd3)

end TwoRouteNetwork

/-! ### 3. Appendix C.2: Network `'8'` (`a-c`, `a-d`, `b-c`, `b-d`) -/

section Network8

/-- Route-link incidence matrix for Network `'8'` with links `(a, b, c, d)` indexed by
`(0, 1, 2, 3)` and routes `0: a-c`, `1: a-d`, `2: b-c`, `3: b-d`. -/
def network8Incidence : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, 0, 1]]

theorem network8Incidence_def :
    network8Incidence = ![![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, 0, 1]] := rfl

/-- `network8Incidence` is a `{0, 1}`-valued route-link incidence matrix. -/
theorem isIncidenceMatrix_network8Incidence : IsIncidenceMatrix network8Incidence := by
  rw [isIncidenceMatrix_iff]
  intro r α
  fin_cases r <;> fin_cases α <;> simp [network8Incidence]

/-- Explicit link-flow conversion `(q₀ + q₁, q₂ + q₃, q₀ + q₂, q₁ + q₃)` on Network `'8'`. -/
theorem routeToLink_network8Incidence (q : EuclideanSpace ℝ (Fin 4)) :
    routeToLink network8Incidence q =
      vec4 (q.ofLp 0 + q.ofLp 1) (q.ofLp 2 + q.ofLp 3)
        (q.ofLp 0 + q.ofLp 2) (q.ofLp 1 + q.ofLp 3) := by
  ext α
  rw [routeToLink_ofLp_apply, Fin.sum_univ_four]
  fin_cases α <;> simp [network8Incidence]

/-- Kernel relation `r₀ - r₁ - r₂ + r₃ = 0` on Network `'8'`: `vec4 1 (-1) (-1) 1` induces zero
link flow on every link. -/
@[simp, grind =]
theorem routeToLink_network8Incidence_kernel :
    routeToLink network8Incidence (vec4 1 (-1) (-1) 1) = 0 := by
  rw [routeToLink_network8Incidence]
  ext α
  fin_cases α <;> simp

/-- Perturbing any route flow `q` by `ε • vec4 1 (-1) (-1) 1` leaves all Network `'8'` link flows
unchanged. -/
theorem routeToLink_network8Incidence_add_kernel (q : EuclideanSpace ℝ (Fin 4)) (ε : ℝ) :
    routeToLink network8Incidence (q + ε • vec4 1 (-1) (-1) 1) =
      routeToLink network8Incidence q := by
  rw [map_add, map_smul, routeToLink_network8Incidence_kernel, smul_zero, add_zero]

/-- The four routes of Network `'8'` are linearly dependent. -/
theorem routesLinearlyDependent_network8Incidence :
    RoutesLinearlyDependent network8Incidence := by
  rw [routesLinearlyDependent_iff]
  refine ⟨vec4 1 (-1) (-1) 1, ?_, routeToLink_network8Incidence_kernel⟩
  intro h0
  have h1 : (vec4 1 (-1) (-1) 1).ofLp 0 = 0 := by simp [h0]
  norm_num at h1

/-- Explicit route delay vector on Network `'8'`:
`(t_a(q₀ + q₁) + t_c(q₀ + q₂), t_a(q₀ + q₁) + t_d(q₁ + q₃), t_b(q₂ + q₃) + t_c(q₀ + q₂),
t_b(q₂ + q₃) + t_d(q₁ + q₃))`. -/
theorem indepLinkRouteDelay_network8Incidence (τ : Fin 4 → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) :
    indepLinkRouteDelay network8Incidence τ q =
      vec4 (τ 0 (q.ofLp 0 + q.ofLp 1) + τ 2 (q.ofLp 0 + q.ofLp 2))
        (τ 0 (q.ofLp 0 + q.ofLp 1) + τ 3 (q.ofLp 1 + q.ofLp 3))
        (τ 1 (q.ofLp 2 + q.ofLp 3) + τ 2 (q.ofLp 0 + q.ofLp 2))
        (τ 1 (q.ofLp 2 + q.ofLp 3) + τ 3 (q.ofLp 1 + q.ofLp 3)) := by
  ext r
  rw [indepLinkRouteDelay_ofLp_apply, routeToLink_network8Incidence, Fin.sum_univ_four]
  fin_cases r <;> simp [network8Incidence]

/-- Explicit `4 × 4` Jacobian action of `indepLinkRouteDelay network8Incidence τ` at `q`. -/
theorem fderiv_indepLinkRouteDelay_network8Incidence {τ : Fin 4 → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 4)}
    (hτ : ∀ α : Fin 4, DifferentiableAt ℝ (τ α) ((routeToLink network8Incidence q).ofLp α))
    (v : EuclideanSpace ℝ (Fin 4)) :
    let da := deriv (τ 0) (q.ofLp 0 + q.ofLp 1)
    let db := deriv (τ 1) (q.ofLp 2 + q.ofLp 3)
    let dc := deriv (τ 2) (q.ofLp 0 + q.ofLp 2)
    let dd := deriv (τ 3) (q.ofLp 1 + q.ofLp 3)
    fderiv ℝ (indepLinkRouteDelay network8Incidence τ) q v =
      vec4 ((da + dc) * v.ofLp 0 + da * v.ofLp 1 + dc * v.ofLp 2)
        (da * v.ofLp 0 + (da + dd) * v.ofLp 1 + dd * v.ofLp 3)
        (dc * v.ofLp 0 + (db + dc) * v.ofLp 2 + db * v.ofLp 3)
        (dd * v.ofLp 1 + db * v.ofLp 2 + (db + dd) * v.ofLp 3) := by
  intro da db dc dd
  rw [fderiv_indepLinkRouteDelay network8Incidence hτ, sum_apply, Fin.sum_univ_four]
  ext r
  simp only [PiLp.add_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
    linkRankOneOp_ofLp_apply, routeToLink_network8Incidence, Fin.sum_univ_four]
  fin_cases r <;> simp [network8Incidence, da, db, dc, dd] <;> ring

/-- Row-sum linear dependence of the Network `'8'` Jacobian: for every vector `v`, the sum of rows
`0` and `3` equals the sum of rows `1` and `2`. -/
theorem fderiv_network8_row_sum {τ : Fin 4 → ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 4)}
    (hτ : ∀ α : Fin 4, DifferentiableAt ℝ (τ α) ((routeToLink network8Incidence q).ofLp α))
    (v : EuclideanSpace ℝ (Fin 4)) :
    (fderiv ℝ (indepLinkRouteDelay network8Incidence τ) q v).ofLp 0 +
        (fderiv ℝ (indepLinkRouteDelay network8Incidence τ) q v).ofLp 3 =
      (fderiv ℝ (indepLinkRouteDelay network8Incidence τ) q v).ofLp 1 +
        (fderiv ℝ (indepLinkRouteDelay network8Incidence τ) q v).ofLp 2 := by
  rw [fderiv_indepLinkRouteDelay_network8Incidence hτ v]
  simp only [vec4_ofLp_zero, vec4_ofLp_one, vec4_ofLp_two, vec4_ofLp_three]
  ring

/-- Despite linear dependence of routes on Network `'8'`, whenever `lamHDV < lamCRV` and each link
delay derivative is strictly positive at `routeToLink network8Incidence q`, all optimal CRV route
flows in `inverseCRVSet` induce the same CRV link flow. -/
theorem subsingleton_image_routeToLink_inverseCRVSet_network8 {lamHDV lamCRV : ℝ}
    (hlam : lamHDV < lamCRV) (qCRV : ℝ) {τ : Fin 4 → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 4)}
    (hτ : ∀ α : Fin 4, DifferentiableAt ℝ (τ α) ((routeToLink network8Incidence q).ofLp α))
    (hd : ∀ α : Fin 4, 0 < deriv (τ α) ((routeToLink network8Incidence q).ofLp α)) :
    (routeToLink network8Incidence ''
      inverseCRVSet lamHDV lamCRV qCRV
        (indepLinkRouteDelay network8Incidence τ) q).Subsingleton :=
  subsingleton_image_routeToLink_inverseCRVSet network8Incidence hlam qCRV hτ hd

private lemma deriv_pos_at_200_of_strictMonoOn_convexOn {τ₀ : ℝ → ℝ}
    (hmono : StrictMonoOn τ₀ (Ici 0)) (hconv : ConvexOn ℝ (Ici 0) τ₀)
    (hdiff : DifferentiableAt ℝ τ₀ 200) :
    0 < deriv τ₀ 200 := by
  have hlt : τ₀ 100 < τ₀ 200 := hmono (by norm_num : (100 : ℝ) ∈ Ici 0)
    (by norm_num : (200 : ℝ) ∈ Ici 0) (by norm_num)
  have hsec_pos : 0 < (τ₀ 200 - τ₀ 100) / 100 := div_pos (sub_pos.mpr hlt) (by norm_num)
  have hlim : Tendsto (slope τ₀ 200) (𝓝[>] 200) (𝓝 (deriv τ₀ 200)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left (nhdsGT_le_nhdsNE 200)
  have hle : ∀ᶠ y in 𝓝[>] (200 : ℝ), (τ₀ 200 - τ₀ 100) / 100 ≤ slope τ₀ 200 y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have ht : 0 < y - 200 := sub_pos.mpr hy
    have hden : 0 < y - 100 := by linarith
    have hcomb := hconv.2 (show y ∈ Ici (0 : ℝ) by change 0 ≤ y; linarith)
      (by norm_num : (100 : ℝ) ∈ Ici 0)
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 100) hden.le)
      (div_nonneg ht.le hden.le)
      (by field_simp [hden.ne']; ring)
    have harg : (100 / (y - 100)) • y + ((y - 200) / (y - 100)) • (100 : ℝ) = 200 := by
      simp only [smul_eq_mul]
      field_simp [hden.ne']
      ring
    rw [harg] at hcomb
    simp only [smul_eq_mul] at hcomb
    have hmul : (y - 100) * τ₀ 200 ≤ 100 * τ₀ y + (y - 200) * τ₀ 100 := by
      have hm := mul_le_mul_of_nonneg_left hcomb hden.le
      calc
        (y - 100) * τ₀ 200 ≤
            (y - 100) * (100 / (y - 100) * τ₀ y + (y - 200) / (y - 100) * τ₀ 100) := hm
        _ = 100 * τ₀ y + (y - 200) * τ₀ 100 := by field_simp [hden.ne']
    have hlin : (y - 200) * (τ₀ 200 - τ₀ 100) ≤ 100 * (τ₀ y - τ₀ 200) := by linarith
    rw [slope_def_field]
    exact (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100) ht).mpr (by linarith)
  exact hsec_pos.trans_le (ge_of_tendsto hlim hle)

private lemma mem_routeFleetAssign_network8_of_link50 {τ₀ : ℝ → ℝ}
    (hmono : StrictMonoOn τ₀ (Ici 0)) (hconv : ConvexOn ℝ (Ici 0) τ₀)
    {q f : EuclideanSpace ℝ (Fin 4)}
    (hq_link : routeToLink network8Incidence q = vec4 200 200 200 200)
    (hf_feas : f ∈ feasibleFlows (Fin 4) 100)
    (hf_link : routeToLink network8Incidence f = vec4 50 50 50 50) :
    f ∈ routeFleetAssign 0 1 100 (indepLinkRouteDelay network8Incidence (fun _ ↦ τ₀)) (q - f) := by
  rw [mem_routeFleetAssign_iff_forall]
  refine ⟨hf_feas, fun f' hf' ↦ ?_⟩
  have hh_link : routeToLink network8Incidence (q - f) = vec4 150 150 150 150 := by
    rw [map_sub, hq_link, hf_link]
    ext α; fin_cases α <;> norm_num
  have hsc : ConvexOn ℝ (Ici 0) (singleLinkObj 0 1 τ₀ 150) :=
    (strictConvexOn_singleLinkObj_of_lamCRV_pos le_rfl zero_lt_one (by norm_num) hmono
      hconv).convexOn
  let φ' := routeToLink network8Incidence f'
  have hφ'_nonneg : ∀ α : Fin 4, φ'.ofLp α ∈ Ici (0 : ℝ) := fun α ↦
    isNonnegFlow_iff.mp
      (isIncidenceMatrix_network8Incidence.isNonnegFlow_routeToLink hf'.1) α
  have hsum01 : (1 / 2 : ℝ) * φ'.ofLp 0 + (1 / 2 : ℝ) * φ'.ofLp 1 = 50 := by
    have hsum := hf'.2
    rw [flowSum_def, Fin.sum_univ_four] at hsum
    simp only [φ', routeToLink_network8Incidence, vec4_ofLp_zero, vec4_ofLp_one]
    linarith
  have hsum23 : (1 / 2 : ℝ) * φ'.ofLp 2 + (1 / 2 : ℝ) * φ'.ofLp 3 = 50 := by
    have hsum := hf'.2
    rw [flowSum_def, Fin.sum_univ_four] at hsum
    simp only [φ', routeToLink_network8Incidence, vec4_ofLp_two, vec4_ofLp_three]
    linarith
  have hmid01 : singleLinkObj 0 1 τ₀ 150 50 ≤
      (1 / 2 : ℝ) * singleLinkObj 0 1 τ₀ 150 (φ'.ofLp 0) +
        (1 / 2 : ℝ) * singleLinkObj 0 1 τ₀ 150 (φ'.ofLp 1) := by
    have hm := hsc.2 (hφ'_nonneg 0) (hφ'_nonneg 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hm
    rwa [hsum01] at hm
  have hmid23 : singleLinkObj 0 1 τ₀ 150 50 ≤
      (1 / 2 : ℝ) * singleLinkObj 0 1 τ₀ 150 (φ'.ofLp 2) +
        (1 / 2 : ℝ) * singleLinkObj 0 1 τ₀ 150 (φ'.ofLp 3) := by
    have hm := hsc.2 (hφ'_nonneg 2) (hφ'_nonneg 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hm
    rwa [hsum23] at hm
  rw [fleetObj_indepLinkRouteDelay_eq_sum, fleetObj_indepLinkRouteDelay_eq_sum, hh_link, hf_link,
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [vec4_ofLp_zero, vec4_ofLp_one, vec4_ofLp_two, vec4_ofLp_three]
  change singleLinkObj 0 1 τ₀ 150 50 + singleLinkObj 0 1 τ₀ 150 50 +
      singleLinkObj 0 1 τ₀ 150 50 + singleLinkObj 0 1 τ₀ 150 50 ≤
    singleLinkObj 0 1 τ₀ 150 (φ'.ofLp 0) + singleLinkObj 0 1 τ₀ 150 (φ'.ofLp 1) +
      singleLinkObj 0 1 τ₀ 150 (φ'.ofLp 2) + singleLinkObj 0 1 τ₀ 150 (φ'.ofLp 3)
  linarith

/-- Network `'8'` subcase (a): for equal strictly increasing convex link delays `τ₀` differentiable
at `200`, selfish strategy `(0, 1)`, fleet size `qCRV = 100`, and route flow
`q = vec4 100 100 100 100` (giving total link flow `200` on every link), the unique optimal CRV link
flow is `vec4 50 50 50 50`, realized by all three distinct optimal CRV route flows
`vec4 50 0 0 50`, `vec4 0 50 50 0`, and `vec4 25 25 25 25`. -/
theorem network8_selfish_case_a {τ₀ : ℝ → ℝ}
    (hmono : StrictMonoOn τ₀ (Ici 0)) (hconv : ConvexOn ℝ (Ici 0) τ₀)
    (hdiff : DifferentiableAt ℝ τ₀ 200) :
    let t := indepLinkRouteDelay network8Incidence (fun _ ↦ τ₀)
    let q := vec4 100 100 100 100
    routeToLink network8Incidence q = vec4 200 200 200 200 ∧
      vec4 50 0 0 50 ∈ inverseCRVSet 0 1 100 t q ∧
      vec4 0 50 50 0 ∈ inverseCRVSet 0 1 100 t q ∧
      vec4 25 25 25 25 ∈ inverseCRVSet 0 1 100 t q ∧
      vec4 50 0 0 50 ≠ vec4 0 50 50 0 ∧
      vec4 50 0 0 50 ≠ vec4 25 25 25 25 ∧
      vec4 0 50 50 0 ≠ vec4 25 25 25 25 ∧
      routeToLink network8Incidence '' inverseCRVSet 0 1 100 t q = {vec4 50 50 50 50} := by
  intro t q
  have hq_link : routeToLink network8Incidence q = vec4 200 200 200 200 := by
    rw [routeToLink_network8Incidence]; simp [q]; norm_num
  have hf1_link : routeToLink network8Incidence (vec4 50 0 0 50) = vec4 50 50 50 50 := by
    rw [routeToLink_network8Incidence]; simp
  have hf2_link : routeToLink network8Incidence (vec4 0 50 50 0) = vec4 50 50 50 50 := by
    rw [routeToLink_network8Incidence]; simp
  have hf3_link : routeToLink network8Incidence (vec4 25 25 25 25) = vec4 50 50 50 50 := by
    rw [routeToLink_network8Incidence]; simp; norm_num
  have hf1_inv : vec4 50 0 0 50 ∈ inverseCRVSet 0 1 100 t q := by
    refine ⟨?_, mem_routeFleetAssign_network8_of_link50 hmono hconv hq_link ?_ hf1_link⟩
    · rw [isNonnegFlow_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two]
      simp [q]; norm_num
    · rw [mem_feasibleFlows_vec4_iff]; norm_num
  have hf2_inv : vec4 0 50 50 0 ∈ inverseCRVSet 0 1 100 t q := by
    refine ⟨?_, mem_routeFleetAssign_network8_of_link50 hmono hconv hq_link ?_ hf2_link⟩
    · rw [isNonnegFlow_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two]
      simp [q]; norm_num
    · rw [mem_feasibleFlows_vec4_iff]; norm_num
  have hf3_inv : vec4 25 25 25 25 ∈ inverseCRVSet 0 1 100 t q := by
    refine ⟨?_, mem_routeFleetAssign_network8_of_link50 hmono hconv hq_link ?_ hf3_link⟩
    · rw [isNonnegFlow_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two]
      simp [q]; norm_num
    · rw [mem_feasibleFlows_vec4_iff]; norm_num
  have hd200 : 0 < deriv τ₀ 200 := deriv_pos_at_200_of_strictMonoOn_convexOn hmono hconv hdiff
  have hsub := subsingleton_image_routeToLink_inverseCRVSet_network8 zero_lt_one 100
    (τ := fun _ ↦ τ₀) (q := q)
    (fun α ↦ by rw [hq_link]; fin_cases α <;> exact hdiff)
    (fun α ↦ by rw [hq_link]; fin_cases α <;> exact hd200)
  have himg : routeToLink network8Incidence '' inverseCRVSet 0 1 100 t q = {vec4 50 50 50 50} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨vec4 50 0 0 50, hf1_inv, hf1_link⟩, ?_⟩
    intro φ hφ
    exact hsub hφ ⟨vec4 50 0 0 50, hf1_inv, hf1_link⟩
  refine ⟨hq_link, hf1_inv, hf2_inv, hf3_inv, ?_, ?_, ?_, himg⟩ <;>
    (rw [ne_eq, vec4_eq_iff]; norm_num)

/-- Network `'8'` subcase (b): at route flow `q = vec4 200 0 0 200`, the total link flow is still
`vec4 200 200 200 200` and the unique optimal selfish CRV link flow is still `vec4 50 50 50 50`,
while nonnegativity of `q - f` forces `f₁ = f₂ = 0`, making `vec4 50 0 0 50` the unique optimal CRV
route flow (`inverseCRVSet 0 1 100 t (vec4 200 0 0 200) = {vec4 50 0 0 50}`). -/
theorem network8_selfish_case_b {τ₀ : ℝ → ℝ}
    (hmono : StrictMonoOn τ₀ (Ici 0)) (hconv : ConvexOn ℝ (Ici 0) τ₀)
    (hdiff : DifferentiableAt ℝ τ₀ 200) :
    let t := indepLinkRouteDelay network8Incidence (fun _ ↦ τ₀)
    let q := vec4 200 0 0 200
    routeToLink network8Incidence q = vec4 200 200 200 200 ∧
      routeToLink network8Incidence '' inverseCRVSet 0 1 100 t q = {vec4 50 50 50 50} ∧
      inverseCRVSet 0 1 100 t q = {vec4 50 0 0 50} := by
  intro t q
  have hq_link : routeToLink network8Incidence q = vec4 200 200 200 200 := by
    rw [routeToLink_network8Incidence]; simp [q]
  have hf_link : routeToLink network8Incidence (vec4 50 0 0 50) = vec4 50 50 50 50 := by
    rw [routeToLink_network8Incidence]; simp
  have hf_inv : vec4 50 0 0 50 ∈ inverseCRVSet 0 1 100 t q := by
    refine ⟨?_, mem_routeFleetAssign_network8_of_link50 hmono hconv hq_link ?_ hf_link⟩
    · rw [isNonnegFlow_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two]
      simp [q]; norm_num
    · rw [mem_feasibleFlows_vec4_iff]; norm_num
  have hd200 : 0 < deriv τ₀ 200 := deriv_pos_at_200_of_strictMonoOn_convexOn hmono hconv hdiff
  have hτ_q : ∀ α : Fin 4,
      DifferentiableAt ℝ ((fun _ : Fin 4 ↦ τ₀) α)
        ((routeToLink network8Incidence q).ofLp α) := by
    intro α; rw [hq_link]; fin_cases α <;> exact hdiff
  have hd_q : ∀ α : Fin 4,
      0 < deriv ((fun _ : Fin 4 ↦ τ₀) α) ((routeToLink network8Incidence q).ofLp α) := by
    intro α; rw [hq_link]; fin_cases α <;> exact hd200
  have hinv_eq : inverseCRVSet 0 1 100 t q = {vec4 50 0 0 50} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨hf_inv, fun f hf ↦ ?_⟩
    have hlink_eq : routeToLink network8Incidence f = vec4 50 50 50 50 := by
      have heq := (routeToLink_eq_of_mem_routeFleetAssign_indepLinkRouteDelay network8Incidence
        zero_lt_one hτ_q hd_q hf.2 hf_inv.2).1
      rwa [hf_link] at heq
    have hf_nonneg : IsNonnegFlow f := (mem_feasibleFlows_iff.mp (mem_routeFleetAssign_iff.mp
      hf.2).1).1
    have hf1_zero : f.ofLp 1 = 0 := by
      have hge : 0 ≤ f.ofLp 1 := isNonnegFlow_iff.mp hf_nonneg 1
      have hle : 0 ≤ (q - f).ofLp 1 := isNonnegFlow_iff.mp hf.1 1
      simp only [PiLp.sub_apply, q, vec4_ofLp_one] at hle
      linarith
    have hf2_zero : f.ofLp 2 = 0 := by
      have hge : 0 ≤ f.ofLp 2 := isNonnegFlow_iff.mp hf_nonneg 2
      have hle : 0 ≤ (q - f).ofLp 2 := isNonnegFlow_iff.mp hf.1 2
      simp only [PiLp.sub_apply, q, vec4_ofLp_two] at hle
      linarith
    rw [routeToLink_network8Incidence, vec4_eq_iff] at hlink_eq
    have hf0 : f.ofLp 0 = 50 := by linarith [hlink_eq.1]
    have hf3 : f.ofLp 3 = 50 := by linarith [hlink_eq.2.1]
    ext r
    fin_cases r <;> simp [hf0, hf1_zero, hf2_zero, hf3]
  refine ⟨hq_link, ?_, hinv_eq⟩
  rw [hinv_eq, Set.image_singleton, hf_link]

end Network8

/-! ### 4. Appendix C.3: Interdependent link flows and Webster–Cobbe signalized intersections -/

section InterdependentAndWebster

/-- Interdependent affine link-delay vector field on four links `(a, b, c, d)`:
`τ_a(a) = 1 + a₀ + δ₁ a₁`, `τ_b(a) = 1 + a₁ + δ₂ a₀`, `τ_c(a) = 1 + a₂`, `τ_d(a) = 1 + a₃`. -/
def interdepLinkDelay (δ₁ δ₂ : ℝ) (a : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  vec4 (1 + a.ofLp 0 + δ₁ * a.ofLp 1)
    (1 + a.ofLp 1 + δ₂ * a.ofLp 0)
    (1 + a.ofLp 2)
    (1 + a.ofLp 3)

theorem interdepLinkDelay_def (δ₁ δ₂ : ℝ) (a : EuclideanSpace ℝ (Fin 4)) :
    interdepLinkDelay δ₁ δ₂ a =
      vec4 (1 + a.ofLp 0 + δ₁ * a.ofLp 1)
        (1 + a.ofLp 1 + δ₂ * a.ofLp 0)
        (1 + a.ofLp 2)
        (1 + a.ofLp 3) := rfl

@[simp, grind =]
theorem interdepLinkDelay_ofLp_zero (δ₁ δ₂ : ℝ) (a : EuclideanSpace ℝ (Fin 4)) :
    (interdepLinkDelay δ₁ δ₂ a).ofLp 0 = 1 + a.ofLp 0 + δ₁ * a.ofLp 1 := rfl

@[simp, grind =]
theorem interdepLinkDelay_ofLp_one (δ₁ δ₂ : ℝ) (a : EuclideanSpace ℝ (Fin 4)) :
    (interdepLinkDelay δ₁ δ₂ a).ofLp 1 = 1 + a.ofLp 1 + δ₂ * a.ofLp 0 := rfl

@[simp, grind =]
theorem interdepLinkDelay_ofLp_two (δ₁ δ₂ : ℝ) (a : EuclideanSpace ℝ (Fin 4)) :
    (interdepLinkDelay δ₁ δ₂ a).ofLp 2 = 1 + a.ofLp 2 := rfl

@[simp, grind =]
theorem interdepLinkDelay_ofLp_three (δ₁ δ₂ : ℝ) (a : EuclideanSpace ℝ (Fin 4)) :
    (interdepLinkDelay δ₁ δ₂ a).ofLp 3 = 1 + a.ofLp 3 := rfl

/-- Constant Jacobian operator `[[1, δ₁, 0, 0], [δ₂, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]` of
`interdepLinkDelay δ₁ δ₂`. -/
noncomputable def interdepLinkJac (δ₁ δ₂ : ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ vec4 (v.ofLp 0 + δ₁ * v.ofLp 1) (δ₂ * v.ofLp 0 + v.ofLp 1)
        (v.ofLp 2) (v.ofLp 3)
      map_add' := fun u v ↦ by
        ext α; fin_cases α <;> simp <;> ring
      map_smul' := fun c v ↦ by
        ext α; fin_cases α <;> simp <;> ring }

theorem interdepLinkJac_def (δ₁ δ₂ : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    interdepLinkJac δ₁ δ₂ v =
      vec4 (v.ofLp 0 + δ₁ * v.ofLp 1) (δ₂ * v.ofLp 0 + v.ofLp 1) (v.ofLp 2) (v.ofLp 3) := rfl

/-- `interdepLinkDelay δ₁ δ₂` has Fréchet derivative `interdepLinkJac δ₁ δ₂` at every link flow
`a`. -/
theorem hasFDerivAt_interdepLinkDelay (δ₁ δ₂ : ℝ) (a : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (interdepLinkDelay δ₁ δ₂) (interdepLinkJac δ₁ δ₂) a := by
  have heq : interdepLinkDelay δ₁ δ₂ = fun b ↦ vec4 1 1 1 1 + interdepLinkJac δ₁ δ₂ b := by
    ext b α
    rw [PiLp.add_apply, interdepLinkDelay_def, interdepLinkJac_def]
    fin_cases α <;> simp <;> ring
  rw [heq]
  have h0 := (hasFDerivAt_const (vec4 1 1 1 1) a).fun_add (interdepLinkJac δ₁ δ₂).hasFDerivAt
  rwa [zero_add] at h0

/-- `interdepLinkDelay δ₁ δ₂` is everywhere differentiable on `EuclideanSpace ℝ (Fin 4)`. -/
theorem differentiable_interdepLinkDelay (δ₁ δ₂ : ℝ) :
    Differentiable ℝ (interdepLinkDelay δ₁ δ₂) :=
  fun a ↦ (hasFDerivAt_interdepLinkDelay δ₁ δ₂ a).differentiableAt

/-- Explicit Fréchet derivative `fderiv ℝ (interdepLinkDelay δ₁ δ₂) a = interdepLinkJac δ₁ δ₂`. -/
@[simp, grind =]
theorem fderiv_interdepLinkDelay (δ₁ δ₂ : ℝ) (a : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (interdepLinkDelay δ₁ δ₂) a = interdepLinkJac δ₁ δ₂ :=
  (hasFDerivAt_interdepLinkDelay δ₁ δ₂ a).fderiv

/-- Explicit symmetric part `[[1, (δ₁ + δ₂)/2, 0, 0], [(δ₁ + δ₂)/2, 1, 0, 0], [0, 0, 1, 0],
[0, 0, 0, 1]]` of `interdepLinkJac δ₁ δ₂`. -/
theorem symmPart_interdepLinkJac (δ₁ δ₂ : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    ((1 / 2 : ℝ) • (interdepLinkJac δ₁ δ₂ + (interdepLinkJac δ₁ δ₂).adjoint)) v =
      vec4 (v.ofLp 0 + ((δ₁ + δ₂) / 2) * v.ofLp 1)
        (((δ₁ + δ₂) / 2) * v.ofLp 0 + v.ofLp 1)
        (v.ofLp 2) (v.ofLp 3) := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [smul_apply, add_apply, real_inner_smul_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  simp only [interdepLinkJac_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_four, vec4_ofLp_zero, vec4_ofLp_one, vec4_ofLp_two, vec4_ofLp_three]
  ring

/-- Quadratic form of `fderiv ℝ (interdepLinkDelay δ₁ δ₂) a`. -/
theorem inner_fderiv_interdepLinkDelay (δ₁ δ₂ : ℝ) (a v : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ v (fderiv ℝ (interdepLinkDelay δ₁ δ₂) a v) =
      (v.ofLp 0) ^ 2 + (δ₁ + δ₂) * v.ofLp 0 * v.ofLp 1 + (v.ofLp 1) ^ 2 +
        (v.ofLp 2) ^ 2 + (v.ofLp 3) ^ 2 := by
  rw [fderiv_interdepLinkDelay, interdepLinkJac_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
    vec4_ofLp_zero, vec4_ofLp_one, vec4_ofLp_two, vec4_ofLp_three]
  ring

/-- On `EuclideanSpace ℝ (Fin 4)`, `fderiv ℝ (interdepLinkDelay δ₁ δ₂) a` is positive definite if
and only if `|δ₁ + δ₂| < 2`. -/
theorem isPosDefOp_fderiv_interdepLinkDelay_iff {δ₁ δ₂ : ℝ} (a : EuclideanSpace ℝ (Fin 4)) :
    IsPosDefOp (fderiv ℝ (interdepLinkDelay δ₁ δ₂) a) ↔ |δ₁ + δ₂| < 2 := by
  rw [isPosDefOp_iff, abs_lt]
  constructor
  · intro hpos
    have h1 : 0 < inner ℝ (vec4 1 (-1) 0 0)
        (fderiv ℝ (interdepLinkDelay δ₁ δ₂) a (vec4 1 (-1) 0 0)) := by
      refine hpos _ (fun h0 ↦ ?_)
      have hc := congrArg (fun v ↦ v.ofLp 0) h0
      norm_num at hc
    have h2 : 0 < inner ℝ (vec4 1 1 0 0)
        (fderiv ℝ (interdepLinkDelay δ₁ δ₂) a (vec4 1 1 0 0)) := by
      refine hpos _ (fun h0 ↦ ?_)
      have hc := congrArg (fun v ↦ v.ofLp 0) h0
      norm_num at hc
    rw [inner_fderiv_interdepLinkDelay] at h1 h2
    simp only [vec4_ofLp_zero, vec4_ofLp_one, vec4_ofLp_two, vec4_ofLp_three] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlow, hhigh⟩ v hv
    rw [inner_fderiv_interdepLinkDelay]
    let s : ℝ := (δ₁ + δ₂) / 2
    have hs_lt : s ^ 2 < 1 := by dsimp [s]; nlinarith
    have hdecomp :
        (v.ofLp 0) ^ 2 + (δ₁ + δ₂) * v.ofLp 0 * v.ofLp 1 + (v.ofLp 1) ^ 2 +
          (v.ofLp 2) ^ 2 + (v.ofLp 3) ^ 2 =
        (v.ofLp 0 + s * v.ofLp 1) ^ 2 + (1 - s ^ 2) * (v.ofLp 1) ^ 2 +
          (v.ofLp 2) ^ 2 + (v.ofLp 3) ^ 2 := by
      dsimp [s]; ring
    rw [hdecomp]
    by_contra! hle
    have h1s : 0 < 1 - s ^ 2 := sub_pos.mpr hs_lt
    have hnn0 : 0 ≤ (v.ofLp 0 + s * v.ofLp 1) ^ 2 := sq_nonneg _
    have hnn1 : 0 ≤ (1 - s ^ 2) * (v.ofLp 1) ^ 2 := mul_nonneg h1s.le (sq_nonneg _)
    have hnn2 : 0 ≤ (v.ofLp 2) ^ 2 := sq_nonneg _
    have hnn3 : 0 ≤ (v.ofLp 3) ^ 2 := sq_nonneg _
    have hprod1 : (1 - s ^ 2) * (v.ofLp 1) ^ 2 = 0 := by linarith
    have hv1 : v.ofLp 1 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod1).resolve_left h1s.ne')
    have hv0 : v.ofLp 0 = 0 := by
      have hv0_sq : (v.ofLp 0 + s * v.ofLp 1) ^ 2 = 0 := by linarith
      have hlin := sq_eq_zero_iff.mp hv0_sq
      rw [hv1, mul_zero, add_zero] at hlin
      exact hlin
    have hv2 : v.ofLp 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv3 : v.ofLp 3 = 0 := sq_eq_zero_iff.mp (by linarith)
    exact hv (by ext α; fin_cases α <;> simp [hv0, hv1, hv2, hv3])

/-- Under nonnegative cross-link spillover `0 ≤ δ₁ + δ₂`, positive definiteness of
`fderiv ℝ (interdepLinkDelay δ₁ δ₂) a` is equivalent to `δ₁ + δ₂ < 2`. -/
theorem isPosDefOp_fderiv_interdepLinkDelay_iff_of_nonneg {δ₁ δ₂ : ℝ} (hsum : 0 ≤ δ₁ + δ₂)
    (a : EuclideanSpace ℝ (Fin 4)) :
    IsPosDefOp (fderiv ℝ (interdepLinkDelay δ₁ δ₂) a) ↔ δ₁ + δ₂ < 2 := by
  rw [isPosDefOp_fderiv_interdepLinkDelay_iff, abs_of_nonneg hsum]

/-- Explicit two-route travel-time map induced by `interdepLinkDelay δ₁ δ₂` on
`twoRouteIncidence`. -/
theorem depLinkRouteDelay_twoRoute_interdepLinkDelay (δ₁ δ₂ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    depLinkRouteDelay twoRouteIncidence (interdepLinkDelay δ₁ δ₂) q =
      (2 + 2 * (q.ofLp 0 + q.ofLp 1)) • vec2 1 1 +
        vec2 (1 + q.ofLp 0 + δ₁ * q.ofLp 1) (1 + q.ofLp 1 + δ₂ * q.ofLp 0) := by
  ext r
  rw [depLinkRouteDelay_ofLp_apply, routeToLink_twoRouteIncidence, Fin.sum_univ_four]
  fin_cases r <;> simp [twoRouteIncidence] <;> ring

/-- Explicit Jacobian action `[[1, δ₁], [δ₂, 1]] + 2 • [[1, 1], [1, 1]]` on the two-route
interdependent link-delay system. -/
theorem fderiv_twoRoute_interdepLinkDelay (δ₁ δ₂ : ℝ)
    (q v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (depLinkRouteDelay twoRouteIncidence (interdepLinkDelay δ₁ δ₂)) q v =
      vec2 (v.ofLp 0 + δ₁ * v.ofLp 1) (δ₂ * v.ofLp 0 + v.ofLp 1) +
        (2 * (v.ofLp 0 + v.ofLp 1)) • vec2 1 1 := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [inner_fderiv_depLinkRouteDelay twoRouteIncidence
    (differentiable_interdepLinkDelay δ₁ δ₂ _), fderiv_interdepLinkDelay, interdepLinkJac_def,
    routeToLink_twoRouteIncidence u, routeToLink_twoRouteIncidence v]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
    Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    vec4_ofLp_zero, vec4_ofLp_one, vec4_ofLp_two, vec4_ofLp_three,
    vec2_ofLp_zero, vec2_ofLp_one]
  ring

/-- Along the feasible zero-sum direction `g = vec2 1 (-1)`, the common-link contributions cancel
and `⟨g, fderiv ℝ (depLinkRouteDelay twoRouteIncidence (interdepLinkDelay δ₁ δ₂)) q g⟩ =
2 - δ₁ - δ₂`. -/
theorem inner_fderiv_twoRoute_interdepLinkDelay_diff (δ₁ δ₂ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (vec2 1 (-1))
      (fderiv ℝ (depLinkRouteDelay twoRouteIncidence (interdepLinkDelay δ₁ δ₂)) q (vec2 1 (-1))) =
      2 - δ₁ - δ₂ := by
  rw [inner_fderiv_depLinkRouteDelay twoRouteIncidence
    (differentiable_interdepLinkDelay δ₁ δ₂ _), inner_fderiv_interdepLinkDelay,
    routeToLink_twoRouteIncidence]
  simp only [vec2_ofLp_zero, vec2_ofLp_one, vec4_ofLp_zero, vec4_ofLp_one, vec4_ofLp_two,
    vec4_ofLp_three]
  ring

/-- On the two-route reduction `depLinkRouteDelay twoRouteIncidence (interdepLinkDelay δ₁ δ₂)`,
positive definiteness on zero-sum feasible directions holds if and only if `δ₁ + δ₂ < 2` (for all
`δ₁, δ₂ : ℝ`). -/
theorem isZeroSumPosDefOp_fderiv_twoRoute_interdepLinkDelay_iff {δ₁ δ₂ : ℝ}
    (q : EuclideanSpace ℝ (Fin 2)) :
    IsZeroSumPosDefOp
      (fderiv ℝ (depLinkRouteDelay twoRouteIncidence (interdepLinkDelay δ₁ δ₂)) q) ↔
      δ₁ + δ₂ < 2 := by
  rw [isZeroSumPosDefOp_iff]
  constructor
  · intro hpos
    have hne : vec2 1 (-1) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun v ↦ v.ofLp 0) h0
      norm_num at hc
    have hsum : flowSum (vec2 1 (-1)) = 0 := by rw [flowSum_vec2]; ring
    have hlt := hpos (vec2 1 (-1)) hne hsum
    rw [inner_fderiv_twoRoute_interdepLinkDelay_diff] at hlt
    linarith
  · intro hlt g hg_ne hg_sum
    have hg1 : g.ofLp 1 = -g.ofLp 0 := by
      rw [flowSum_def, Fin.sum_univ_two] at hg_sum
      linarith
    have hg_eq : g = g.ofLp 0 • vec2 1 (-1) := by
      ext r; fin_cases r <;> simp [hg1]
    have hg0_ne : g.ofLp 0 ≠ 0 := fun h0 ↦ hg_ne <| by rw [hg_eq, h0, zero_smul]
    rw [hg_eq, map_smul, real_inner_smul_left, real_inner_smul_right,
      inner_fderiv_twoRoute_interdepLinkDelay_diff]
    have hsq : 0 < g.ofLp 0 * g.ofLp 0 := mul_self_pos.mpr hg0_ne
    nlinarith

/-- Whenever `lamHDV < lamCRV` and `δ₁ + δ₂ < 2`, `inverseCRVSet` is a subsingleton on the
two-route interdependent link-delay network. -/
theorem subsingleton_inverseCRVSet_twoRoute_interdepLinkDelay {lamHDV lamCRV δ₁ δ₂ : ℝ}
    (hlam : lamHDV < lamCRV) (hδ : δ₁ + δ₂ < 2) (qCRV : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (inverseCRVSet lamHDV lamCRV qCRV
      (depLinkRouteDelay twoRouteIncidence (interdepLinkDelay δ₁ δ₂)) q).Subsingleton :=
  subsingleton_inverseCRVSet_of_isZeroSumPosDefOp hlam qCRV
    (differentiableAt_depLinkRouteDelay twoRouteIncidence
      (differentiable_interdepLinkDelay δ₁ δ₂ _))
    ((isZeroSumPosDefOp_fderiv_twoRoute_interdepLinkDelay_iff q).mpr hδ)

/-- Distinction between zero-sum route positive definiteness and ambient link-space positive
definiteness at `(δ₁, δ₂) = (-2, -2)` (where `δ₁ + δ₂ = -4 < 2` yet `|δ₁ + δ₂| = 4 ≥ 2`): on
the two-route network, the quadratic form along `vec2 1 (-1)` is `6 > 0`, so the route-delay
Jacobian is `IsZeroSumPosDefOp` and `inverseCRVSet` is a subsingleton whenever `lamHDV < lamCRV`,
even though on ambient link space `EuclideanSpace ℝ (Fin 4)` the quadratic form along
`vec4 1 1 0 0` is `-2 < 0` and `fderiv ℝ (interdepLinkDelay (-2) (-2)) a` is not positive
definite. -/
theorem interdepLinkDelay_neg_two_zeroSumPosDef_not_posDef
    (q : EuclideanSpace ℝ (Fin 2)) (a : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ (vec2 1 (-1))
        (fderiv ℝ (depLinkRouteDelay twoRouteIncidence (interdepLinkDelay (-2) (-2))) q
          (vec2 1 (-1))) = 6 ∧
      IsZeroSumPosDefOp
        (fderiv ℝ (depLinkRouteDelay twoRouteIncidence (interdepLinkDelay (-2) (-2))) q) ∧
      (∀ {lamHDV lamCRV : ℝ}, lamHDV < lamCRV → ∀ qCRV : ℝ,
        (inverseCRVSet lamHDV lamCRV qCRV
          (depLinkRouteDelay twoRouteIncidence (interdepLinkDelay (-2) (-2))) q).Subsingleton) ∧
      inner ℝ (vec4 1 1 0 0) (fderiv ℝ (interdepLinkDelay (-2) (-2)) a (vec4 1 1 0 0)) = -2 ∧
      ¬ IsPosDefOp (fderiv ℝ (interdepLinkDelay (-2) (-2)) a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_fderiv_twoRoute_interdepLinkDelay_diff]
    norm_num
  · exact (isZeroSumPosDefOp_fderiv_twoRoute_interdepLinkDelay_iff q).mpr (by norm_num)
  · intro lamHDV lamCRV hlam qCRV
    exact subsingleton_inverseCRVSet_twoRoute_interdepLinkDelay hlam (by norm_num) qCRV q
  · rw [inner_fderiv_interdepLinkDelay]
    simp only [vec4_ofLp_zero, vec4_ofLp_one, vec4_ofLp_two, vec4_ofLp_three]
    norm_num
  · rw [isPosDefOp_fderiv_interdepLinkDelay_iff]
    norm_num

/-- Explicit failure of inverse fleet assignment uniqueness at `(δ₁, δ₂) = (2, 1)` (where
`δ₁ + δ₂ = 3 ≥ 2`): under the malicious strategy `(-1, 0)` (`lamHDV = -1 < 0 = lamCRV`) with fleet
size `qCRV = 2` and combined route flow `q = vec2 2 2`, both `vec2 2 0` and `vec2 0 2` belong to
`inverseCRVSet` with distinct route and link flows. -/
theorem nonunique_inverse_interdepLinkDelay_two_one :
    let t := depLinkRouteDelay twoRouteIncidence (interdepLinkDelay 2 1)
    let q := vec2 2 2
    vec2 2 0 ∈ inverseCRVSet (-1) 0 2 t q ∧
      vec2 0 2 ∈ inverseCRVSet (-1) 0 2 t q ∧
      vec2 2 0 ≠ vec2 0 2 ∧
      routeToLink twoRouteIncidence (vec2 2 0) ≠ routeToLink twoRouteIncidence (vec2 0 2) := by
  intro t q
  have ht_eval : ∀ u : EuclideanSpace ℝ (Fin 2),
      t u = vec2 (3 + 3 * u.ofLp 0 + 4 * u.ofLp 1) (3 + 3 * u.ofLp 0 + 3 * u.ofLp 1) := by
    intro u
    dsimp only [t]
    rw [depLinkRouteDelay_twoRoute_interdepLinkDelay]
    ext r; fin_cases r <;> simp <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_inverseCRVSet_iff, mem_routeFleetAssign_iff_forall]
    refine ⟨?_, ⟨?_, fun f' hf' ↦ ?_⟩⟩
    · rw [isNonnegFlow_iff, Fin.forall_fin_two]; simp [q]
    · rw [mem_feasibleFlows_vec2_iff]; norm_num
    · have hsum : f'.ofLp 0 + f'.ofLp 1 = 2 := by
        simpa [flowSum_def, Fin.sum_univ_two] using hf'.2
      rw [fleetObj_eq_sum, fleetObj_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two,
        ht_eval (q - vec2 2 0 + vec2 2 0), ht_eval (q - vec2 2 0 + f')]
      simp only [PiLp.sub_apply, PiLp.add_apply, q, vec2_ofLp_zero, vec2_ofLp_one]
      linarith
  · rw [mem_inverseCRVSet_iff, mem_routeFleetAssign_iff_forall]
    refine ⟨?_, ⟨?_, fun f' hf' ↦ ?_⟩⟩
    · rw [isNonnegFlow_iff, Fin.forall_fin_two]; simp [q]
    · rw [mem_feasibleFlows_vec2_iff]; norm_num
    · have hsum : f'.ofLp 0 + f'.ofLp 1 = 2 := by
        simpa [flowSum_def, Fin.sum_univ_two] using hf'.2
      have hf'0 : 0 ≤ f'.ofLp 0 := isNonnegFlow_iff.mp hf'.1 0
      rw [fleetObj_eq_sum, fleetObj_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two,
        ht_eval (q - vec2 0 2 + vec2 0 2), ht_eval (q - vec2 0 2 + f')]
      simp only [PiLp.sub_apply, PiLp.add_apply, q, vec2_ofLp_zero, vec2_ofLp_one]
      linarith
  · rw [ne_eq, vec2_eq_iff]; norm_num
  · rw [routeToLink_twoRouteIncidence, routeToLink_twoRouteIncidence, ne_eq, vec4_eq_iff]
    norm_num

/-- Webster–Cobbe signalized intersection delay model:
`d(x) = (9 / 10) * (c * (1 - lam) ^ 2 / (2 * (1 - lam * x)) + x ^ 2 / (2 * lam * s * x * (1 - x)))`
for cycle/saturation parameters `c, lam, s` and degree of saturation `x ∈ (0, 1)`. -/
noncomputable def websterDelay (c lam s x : ℝ) : ℝ :=
  (9 / 10) * (c * (1 - lam) ^ 2 / (2 * (1 - lam * x)) + x ^ 2 / (2 * lam * s * x * (1 - x)))

theorem websterDelay_def (c lam s x : ℝ) :
    websterDelay c lam s x =
      (9 / 10) *
        (c * (1 - lam) ^ 2 / (2 * (1 - lam * x)) + x ^ 2 / (2 * lam * s * x * (1 - x))) := rfl

private noncomputable def websterSmooth (c lam s x : ℝ) : ℝ :=
  (9 / 10) * ((c * (1 - lam) ^ 2 / 2) * (1 - lam * x)⁻¹ +
    (1 / (2 * lam * s)) * ((1 - x)⁻¹ - 1))

private lemma websterDelay_eq_websterSmooth {c lam s x : ℝ}
    (hlam : lam ≠ 0) (hs : s ≠ 0) (hx1 : 1 - x ≠ 0) (hlamx : 1 - lam * x ≠ 0) :
    websterDelay c lam s x = websterSmooth c lam s x := by
  rw [websterDelay_def, websterSmooth]
  field_simp [hlam, hs, hx1, hlamx]
  ring

private lemma hasDerivAt_inv_one_sub_mul {a x : ℝ} (hax : 1 - a * x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (1 - a * y)⁻¹) (a / (1 - a * x) ^ 2) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 - a * y) (-a) x := by
    convert (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul a) using 1
    ring
  convert hlin.fun_inv hax using 1
  ring

private lemma hasDerivAt_inv_sq_one_sub_mul {a x : ℝ} (hax : 1 - a * x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ a / (1 - a * y) ^ 2)
      (2 * a ^ 2 * (1 - a * x) / ((1 - a * x) ^ 2) ^ 2) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 - a * y) (-a) x := by
    convert (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul a) using 1
    ring
  have hpow : HasDerivAt (fun y : ℝ ↦ (1 - a * y) ^ 2) (2 * (1 - a * x) * (-a)) x := by
    convert hlin.fun_pow 2 using 1
    ring
  have hinv := (hpow.fun_inv (pow_ne_zero 2 hax)).const_mul a
  convert hinv using 1
  · ext y; rw [div_eq_mul_inv]
  · ring

private lemma hasDerivAt_websterDelay_of_mem_Ioo {c lam s x : ℝ}
    (hs : 0 < s) (hlam : lam ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (websterDelay c lam s)
      ((9 / 10) * ((c * (1 - lam) ^ 2 / 2) * (lam / (1 - lam * x) ^ 2) +
        (1 / (2 * lam * s)) * (1 / (1 - x) ^ 2))) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hlamx : 0 < 1 - lam * x := by nlinarith [hlam.1, hlam.2, hx.1, hx.2]
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 - lam * y)⁻¹) (lam / (1 - lam * x) ^ 2) x :=
    hasDerivAt_inv_one_sub_mul hlamx.ne'
  have h2 : HasDerivAt (fun y : ℝ ↦ (1 - y)⁻¹ - 1) (1 / (1 - x) ^ 2) x := by
    have h2' := (hasDerivAt_inv_one_sub_mul (a := 1) (by simpa using h1x.ne')).sub_const 1
    simpa using h2'
  have hsmooth : HasDerivAt (websterSmooth c lam s)
      ((9 / 10) * ((c * (1 - lam) ^ 2 / 2) * (lam / (1 - lam * x) ^ 2) +
        (1 / (2 * lam * s)) * (1 / (1 - x) ^ 2))) x :=
    ((h1.const_mul (c * (1 - lam) ^ 2 / 2)).add
      (h2.const_mul (1 / (2 * lam * s)))).const_mul (9 / 10)
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  have hy_lam : 0 < 1 - lam * y := by nlinarith [hlam.1, hlam.2, hy.1, hy.2]
  exact websterDelay_eq_websterSmooth hlam.1.ne' hs.ne' (sub_pos.mpr hy.2).ne' hy_lam.ne'

/-- On `Set.Ioo (0 : ℝ) 1`, `websterDelay c lam s` is differentiable at every saturation level `x`
when `0 < s` and `lam ∈ Set.Ioo 0 1`. -/
theorem differentiableAt_websterDelay (c : ℝ) {lam s x : ℝ} (hs : 0 < s)
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (websterDelay c lam s) x :=
  (hasDerivAt_websterDelay_of_mem_Ioo hs hlam hx).differentiableAt

/-- On `Set.Ioo (0 : ℝ) 1`, the derivative of `websterDelay c lam s` is strictly positive when
`0 < c`, `0 < s`, and `lam ∈ Set.Ioo 0 1`. -/
theorem deriv_websterDelay_pos {c lam s x : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (websterDelay c lam s) x := by
  rw [(hasDerivAt_websterDelay_of_mem_Ioo hs hlam hx).deriv]
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hlamx : 0 < 1 - lam * x := by nlinarith [hlam.1, hlam.2, hx.1, hx.2]
  have hlam0 : 0 < lam := hlam.1
  positivity

/-- `websterDelay c lam s` is strictly increasing on `Set.Ioo (0 : ℝ) 1` when `0 < c`, `0 < s`, and
`lam ∈ Set.Ioo 0 1`. -/
theorem strictMonoOn_websterDelay {c lam s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (websterDelay c lam s) (Ioo (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ fun x hx ↦ ?_
  · intro x hx
    exact (hasDerivAt_websterDelay_of_mem_Ioo hs hlam hx).continuousAt.continuousWithinAt
  · rw [interior_Ioo] at hx
    exact deriv_websterDelay_pos hc hs hlam hx

/-- `websterDelay c lam s` is strictly convex on `Set.Ioo (0 : ℝ) 1` when `0 < c`, `0 < s`, and
`lam ∈ Set.Ioo 0 1`. -/
theorem strictConvexOn_websterDelay {c lam s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    StrictConvexOn ℝ (Ioo (0 : ℝ) 1) (websterDelay c lam s) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioo 0 1) ?_ fun x hx ↦ ?_
  · intro y hy
    exact (hasDerivAt_websterDelay_of_mem_Ioo hs hlam hy).continuousAt.continuousWithinAt
  · have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hlamx : 0 < 1 - lam * x := by nlinarith [hlam.1, hlam.2, hx.1, hx.2]
    have hlam0 : 0 < lam := hlam.1
    have hd1 := hasDerivAt_inv_sq_one_sub_mul hlamx.ne'
    have hd2 : HasDerivAt (fun y : ℝ ↦ 1 / (1 - y) ^ 2)
        (2 * (1 - x) / ((1 - x) ^ 2) ^ 2) x := by
      simpa using hasDerivAt_inv_sq_one_sub_mul (a := 1) (by simpa using h1x.ne')
    have hd_comb : HasDerivAt
        (fun y : ℝ ↦ (9 / 10) * ((c * (1 - lam) ^ 2 / 2) * (lam / (1 - lam * y) ^ 2) +
          (1 / (2 * lam * s)) * (1 / (1 - y) ^ 2)))
        ((9 / 10) *
          ((c * (1 - lam) ^ 2 / 2) * (2 * lam ^ 2 * (1 - lam * x) / ((1 - lam * x) ^ 2) ^ 2) +
            (1 / (2 * lam * s)) * (2 * (1 - x) / ((1 - x) ^ 2) ^ 2))) x :=
      ((hd1.const_mul (c * (1 - lam) ^ 2 / 2)).add
        (hd2.const_mul (1 / (2 * lam * s)))).const_mul (9 / 10)
    have hd_eq : deriv (websterDelay c lam s) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (9 / 10) * ((c * (1 - lam) ^ 2 / 2) * (lam / (1 - lam * y) ^ 2) +
          (1 / (2 * lam * s)) * (1 / (1 - y) ^ 2)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hasDerivAt_websterDelay_of_mem_Ioo hs hlam hy).deriv
    change 0 < deriv (deriv (websterDelay c lam s)) x
    rw [(hd_comb.congr_of_eventuallyEq hd_eq).deriv]
    positivity

/-- Separable Webster–Cobbe intersection link delays have positive-definite link-space Jacobian on
`Set.Ioo (0 : ℝ) 1` across all links `α : A`. -/
theorem isPosDefOp_fderiv_indepLinkDelayVec_websterDelay {A : Type*} [Fintype A]
    {c lam s : A → ℝ} (hc : ∀ α, 0 < c α) (hs : ∀ α, 0 < s α)
    (hlam : ∀ α, lam α ∈ Ioo (0 : ℝ) 1) {a : EuclideanSpace ℝ A}
    (ha : ∀ α, a.ofLp α ∈ Ioo (0 : ℝ) 1) :
    IsPosDefOp
      (fderiv ℝ (indepLinkDelayVec fun α ↦ websterDelay (c α) (lam α) (s α)) a) := by
  have hdiff : ∀ α : A,
      DifferentiableAt ℝ (websterDelay (c α) (lam α) (s α)) (a.ofLp α) :=
    fun α ↦ (hasDerivAt_websterDelay_of_mem_Ioo (hs α) (hlam α) (ha α)).differentiableAt
  rw [isPosDefOp_fderiv_indepLinkDelayVec_iff hdiff]
  intro α
  exact deriv_websterDelay_pos (hc α) (hs α) (hlam α) (ha α)

/-- Link-space inverse fleet assignment uniqueness for networks with separable Webster–Cobbe
signalized intersection link delays on `Set.Ioo (0 : ℝ) 1` when `lamHDV < lamCRV`. -/
theorem subsingleton_inverse_linkFleetAssign_websterDelay {R A : Type*} [Fintype R] [Fintype A]
    (I : Matrix R A ℝ) {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV) (qCRV : ℝ)
    {c lam s : A → ℝ} (hc : ∀ α, 0 < c α) (hs : ∀ α, 0 < s α)
    (hlam_sig : ∀ α, lam α ∈ Ioo (0 : ℝ) 1) {a : EuclideanSpace ℝ A}
    (ha : ∀ α, a.ofLp α ∈ Ioo (0 : ℝ) 1) :
    {aCRV : EuclideanSpace ℝ A |
      FlowLE aCRV a ∧
        aCRV ∈ linkFleetAssign I lamHDV lamCRV qCRV
          (indepLinkDelayVec fun α ↦ websterDelay (c α) (lam α) (s α)) (a - aCRV)}.Subsingleton :=
  subsingleton_inverse_linkFleetAssign_indepLinkDelayVec I hlam qCRV
    (fun α ↦ differentiableAt_websterDelay (c α) (hs α) (hlam_sig α) (ha α))
    (fun α ↦ deriv_websterDelay_pos (hc α) (hs α) (hlam_sig α) (ha α))

end InterdependentAndWebster

end Papers.arxiv_2506_22966
