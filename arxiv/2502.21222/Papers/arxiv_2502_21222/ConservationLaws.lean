module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gert Heckman, "Exercises on the Kepler
   ellipses through a fixed point in space, after Otto Laporte", arXiv:2502.21222,
   https://arxiv.org/abs/2502.21222v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Familiar Conservation Laws for Central Forces and the Kepler Problem

This module formalizes Section 2 ("The familiar conservation laws") of Gert Heckman,
*Exercises on the Kepler ellipses through a fixed point in space, after Otto Laporte*
(`arXiv:2502.21222v1`), on the canonical three-dimensional Euclidean carrier
`EuclideanSpace ℝ (Fin 3)`.

We first equip `EuclideanSpace ℝ (Fin 3)` with an ergonomic cross-product interface
`EuclideanSpace.cross3` (lifting `Matrix.crossProduct` across `WithLp`), proving bilinearity,
anticommutativity, orthogonality, cyclic invariance of the scalar triple product, the vector
triple product identities, Lagrange's norm identity, collinearity characterization, continuity,
and the Leibniz product rule for differentiation.

In `namespace Dynamics`, we then formalize two-body parameters (`Dynamics.reducedMass`,
`Dynamics.gravCoupling`), general central, spherically symmetric, and Newtonian inverse-square
force fields (`Dynamics.centralForceField`, `Dynamics.sphericalForceField`,
`Dynamics.keplerForceField`), Newton's equation of motion (`Dynamics.IsNewtonSolution`,
`Dynamics.IsKeplerSolution`), conservation of angular momentum
(`Dynamics.angularMomentumVec_conserved`), planarity of motion in the orthogonal complement of
the angular momentum vector (`Dynamics.mem_orbitalPlane_of_isNewtonSolution`,
`Dynamics.finrank_orbitalPlane`), Kepler's second law of equal areas in equal times
(`Dynamics.integral_arealVelocity_eq`, `Dynamics.integral_arealVelocity_eq_of_sub_eq`), the
radial potential chain rule (`Dynamics.hasDerivAt_potential_comp_norm`), conservation of total
energy (`Dynamics.centralForceHamiltonian_conserved`, `Dynamics.keplerEnergy_conserved`) reusing
`TauCeti.centralForceHamiltonian`, and a concrete circular Kepler orbit witness
(`Dynamics.unitCircularOrbit`, `Dynamics.isKeplerSolution_unitCircularOrbit`).

## Main declarations

* `EuclideanSpace.cross3`, `EuclideanSpace.inner_cross3_eq`, `EuclideanSpace.cross3_cross3`,
  `EuclideanSpace.norm_cross3_sq`, `EuclideanSpace.cross3_eq_zero_iff_collinear`,
  `HasDerivAt.cross3`: three-dimensional Euclidean cross product and its algebraic, metric, and
  differential calculus laws.
* `Dynamics.reducedMass`, `Dynamics.gravCoupling`, `Dynamics.gravCoupling_div_reducedMass`:
  two-body reduced mass $\mu = m M / (m + M)$ and gravitational coupling $k = G m M$.
* `Dynamics.centralForceField`, `Dynamics.sphericalForceField`, `Dynamics.keplerForceField`,
  `Dynamics.IsNewtonSolution`, `Dynamics.IsKeplerSolution`: central, spherically symmetric, and
  inverse-square force fields and solutions of $\mu \ddot{\mathbf{r}} = \mathbf{F}(\mathbf{r})$.
* `Dynamics.momentumVec`, `Dynamics.angularMomentumVec`, `Dynamics.orbitalPlane`,
  `Dynamics.finrank_orbitalPlane`: linear momentum $\mathbf{p} = \mu \dot{\mathbf{r}}$, angular
  momentum $\mathbf{L} = \mathbf{r} \times \mathbf{p}$, and the two-dimensional orbital plane
  $\mathbf{L}^\perp$ for $\mathbf{L} \neq 0$.
* `Dynamics.hasDerivAt_angularMomentumVec_zero`, `Dynamics.angularMomentumVec_conserved`,
  `Dynamics.mem_orbitalPlane_of_isNewtonSolution`: conservation of angular momentum and planarity
  of motion in a general central force field.
* `Dynamics.norm_cross3_deriv_eq`, `Dynamics.integral_arealVelocity_eq`,
  `Dynamics.integral_arealVelocity_eq_of_sub_eq`: Kepler's second law
  $\frac{1}{2} \int_{t_0}^{t_1} |\mathbf{r} \times \dot{\mathbf{r}}|\, dt = L(t_1 - t_0)/(2\mu)$.
* `Dynamics.keplerEnergy`, `Dynamics.hasDerivAt_potential_comp_norm`,
  `Dynamics.hasDerivAt_centralForceHamiltonian_zero`, `Dynamics.centralForceHamiltonian_conserved`,
  `Dynamics.hasDerivAt_keplerEnergy_zero`, `Dynamics.keplerEnergy_conserved`: radial potential
  chain rule and conservation of total energy $H = p^2 / (2\mu) + V(r)$ and Kepler energy
  $H = p^2 / (2\mu) - k / r$.
* `Dynamics.unitCircularOrbit`, `Dynamics.isKeplerSolution_unitCircularOrbit`,
  `Dynamics.exists_noncollinear_negEnergy_keplerSolution`: concrete non-collinear negative-energy
  circular Kepler orbit in `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

* Section 2 (, lines 140–187 of `arXiv:2502.21222v1`):
  * Lines 148–155 (Newton's equation, inverse-square field, reduced mass, coupling constant):
    `Dynamics.reducedMass`, `Dynamics.gravCoupling`, `Dynamics.gravCoupling_div_reducedMass`,
    `Dynamics.keplerForceField`, `Dynamics.IsNewtonSolution`, `Dynamics.IsKeplerSolution`.
  * Lines 157–174 (general central force field, conservation of $\mathbf{L} = \mathbf{r} \times
    \mathbf{p}$, planar motion in $\mathbf{L}^\perp$, equal areas in equal times):
    `Dynamics.centralForceField`, `Dynamics.momentumVec`, `Dynamics.angularMomentumVec`,
    `Dynamics.orbitalPlane`, `Dynamics.finrank_orbitalPlane`,
    `Dynamics.hasDerivAt_angularMomentumVec_zero`, `Dynamics.angularMomentumVec_conserved`,
    `Dynamics.mem_orbitalPlane_of_isNewtonSolution`, `Dynamics.norm_cross3_deriv_eq`,
    `Dynamics.integral_arealVelocity_eq`, `Dynamics.integral_arealVelocity_eq_of_sub_eq`.
  * Lines 175–187 (spherically symmetric force field, potential chain rule, conservation of total
    energy $H = p^2 / (2\mu) + V(r)$, Newtonian specialization $V(r) = -k/r$):
    `Dynamics.sphericalForceField`, `Dynamics.keplerForceField_eq_sphericalForceField`,
    `Dynamics.hasDerivAt_potential_comp_norm`, `Dynamics.hasDerivAt_centralForceHamiltonian_zero`,
    `Dynamics.centralForceHamiltonian_conserved`, `Dynamics.keplerEnergy`,
    `Dynamics.hasDerivAt_keplerEnergy_zero`, `Dynamics.keplerEnergy_conserved`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_21222

open scoped InnerProductSpace Matrix

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma hasDerivAt_euclidean3_iff {f : ℝ → ℝ³} {f' : ℝ³} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f'.ofLp i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

/-! ### Three-dimensional Euclidean cross product -/

namespace EuclideanSpace

private lemma inner_eq_dotProduct (u v : ℝ³) : ⟪u, v⟫_ℝ = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- The three-dimensional Euclidean cross product `u × v` on `EuclideanSpace ℝ (Fin 3)`, defined
by lifting `Matrix.crossProduct` (`⨯₃`) across `WithLp`. -/
noncomputable def cross3 (u v : ℝ³) : ℝ³ :=
  WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)

/-- Definitional unfolding of `EuclideanSpace.cross3`. -/
theorem cross3_def (u v : ℝ³) : cross3 u v = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := rfl

@[simp, grind =]
theorem ofLp_cross3 (u v : ℝ³) : WithLp.ofLp (cross3 u v) = WithLp.ofLp u ⨯₃ WithLp.ofLp v := rfl

theorem cross3_apply (u v : ℝ³) (i : Fin 3) : cross3 u v i = (WithLp.ofLp u ⨯₃ WithLp.ofLp v) i :=
  rfl

theorem cross3_apply_zero (u v : ℝ³) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

theorem cross3_apply_one (u v : ℝ³) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

theorem cross3_apply_two (u v : ℝ³) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

@[simp, grind =]
theorem cross3_zero_left (u : ℝ³) : cross3 0 u = 0 := by ext i; simp

@[simp, grind =]
theorem cross3_zero_right (u : ℝ³) : cross3 u 0 = 0 := by ext i; simp

@[simp, grind =]
theorem cross3_self (u : ℝ³) : cross3 u u = 0 := by ext i; simp

/-- Anticommutativity of the three-dimensional cross product: `u × v = -(v × u)`. -/
theorem cross3_anticomm (u v : ℝ³) : cross3 u v = -cross3 v u := by
  rw [cross3_def, cross3_def, ← WithLp.toLp_neg, cross_anticomm]

/-- Left additivity of `EuclideanSpace.cross3`. -/
theorem cross3_add_left (u v w : ℝ³) : cross3 (u + v) w = cross3 u w + cross3 v w := by
  ext i; simp

/-- Right additivity of `EuclideanSpace.cross3`. -/
theorem cross3_add_right (u v w : ℝ³) : cross3 u (v + w) = cross3 u v + cross3 u w := by
  ext i; simp [map_add]

/-- Left subtraction linearity of `EuclideanSpace.cross3`. -/
theorem cross3_sub_left (u v w : ℝ³) : cross3 (u - v) w = cross3 u w - cross3 v w := by
  ext i; simp

/-- Right subtraction linearity of `EuclideanSpace.cross3`. -/
theorem cross3_sub_right (u v w : ℝ³) : cross3 u (v - w) = cross3 u v - cross3 u w := by
  ext i; simp [map_sub]

@[simp, grind =]
theorem cross3_smul_left (c : ℝ) (u v : ℝ³) : cross3 (c • u) v = c • cross3 u v := by
  ext i; simp

@[simp, grind =]
theorem cross3_smul_right (c : ℝ) (u v : ℝ³) : cross3 u (c • v) = c • cross3 u v := by
  ext i; simp [map_smul]

@[simp, grind =]
theorem cross3_neg_left (u v : ℝ³) : cross3 (-u) v = -cross3 u v := by ext i; simp

@[simp, grind =]
theorem cross3_neg_right (u v : ℝ³) : cross3 u (-v) = -cross3 u v := by ext i; simp [map_neg]

@[simp, grind =]
theorem inner_self_cross3 (u v : ℝ³) : ⟪u, cross3 u v⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct, ofLp_cross3, dot_self_cross]

@[simp, grind =]
theorem inner_cross3_self (u v : ℝ³) : ⟪v, cross3 u v⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct, ofLp_cross3, dot_cross_self]

@[simp, grind =]
theorem inner_cross3_left_self (u v : ℝ³) : ⟪cross3 u v, u⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_cross3]

@[simp, grind =]
theorem inner_cross3_right_self (u v : ℝ³) : ⟪cross3 u v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_cross3_self]

/-- Cyclic permutation invariance of the scalar triple product: `⟪u, v × w⟫ = ⟪v, w × u⟫`. -/
theorem inner_cross3_cyclic (u v w : ℝ³) : ⟪u, cross3 v w⟫_ℝ = ⟪v, cross3 w u⟫_ℝ := by
  simp only [inner_eq_dotProduct, ofLp_cross3]
  exact triple_product_permutation (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)

/-- Scalar triple-product adjointness identity: `⟪u, v × w⟫ = ⟪u × v, w⟫`. -/
theorem inner_cross3_eq (u v w : ℝ³) : ⟪u, cross3 v w⟫_ℝ = ⟪cross3 u v, w⟫_ℝ := by
  rw [inner_cross3_cyclic, inner_cross3_cyclic, real_inner_comm]

/-- Binet–Cauchy scalar quadruple-product identity:
`⟪u × v, w × x⟫ = ⟪u, w⟫ ⟪v, x⟫ - ⟪u, x⟫ ⟪v, w⟫`. -/
theorem inner_cross3_cross3 (u v w x : ℝ³) :
    ⟪cross3 u v, cross3 w x⟫_ℝ = ⟪u, w⟫_ℝ * ⟪v, x⟫_ℝ - ⟪u, x⟫_ℝ * ⟪v, w⟫_ℝ := by
  simp only [inner_eq_dotProduct, ofLp_cross3, cross_dot_cross]

/-- Right-associated Lagrange vector triple product identity:
`u × (v × w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w`. -/
theorem cross3_cross3 (u v w : ℝ³) : cross3 u (cross3 v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w := by
  ext i
  have h := congrFun (cross_cross_eq_smul_sub_smul' (WithLp.ofLp u) (WithLp.ofLp v)
    (WithLp.ofLp w)) i
  simpa [inner_eq_dotProduct, dotProduct_comm (WithLp.ofLp v) (WithLp.ofLp u)] using h

/-- Left-associated Lagrange vector triple product identity:
`(u × v) × w = ⟪u, w⟫ • v - ⟪v, w⟫ • u`. -/
theorem cross3_cross3_left (u v w : ℝ³) : cross3 (cross3 u v) w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by
  ext i
  have h := congrFun (cross_cross_eq_smul_sub_smul (WithLp.ofLp u) (WithLp.ofLp v)
    (WithLp.ofLp w)) i
  simpa [inner_eq_dotProduct] using h

/-- Lagrange's norm identity for the three-dimensional cross product:
`‖u × v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2`. -/
theorem norm_cross3_sq (u v : ℝ³) : ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cross3_cross3, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm v u]
  ring

/-- The cross product of two orthogonal vectors has norm equal to the product of their norms. -/
theorem norm_cross3_of_inner_eq_zero {u v : ℝ³} (h : ⟪u, v⟫_ℝ = 0) :
    ‖cross3 u v‖ = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_cross3_sq, h]
  ring

/-- Two vectors in `EuclideanSpace ℝ (Fin 3)` have vanishing cross product if and only if they
attain equality in the Cauchy–Schwarz inequality `⟪u, v⟫ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2`. -/
theorem cross3_eq_zero_iff_collinear {u v : ℝ³} :
    cross3 u v = 0 ↔ ⟪u, v⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_cross3_sq, sub_eq_zero, eq_comm]

/-- If `cross3 u v ≠ 0`, then the first factor `u` is nonzero. -/
theorem cross3_ne_zero_left_ne_zero {u v : ℝ³} (h : cross3 u v ≠ 0) : u ≠ 0 := by
  rintro rfl; exact h (cross3_zero_left v)

/-- If `cross3 u v ≠ 0`, then the second factor `v` is nonzero. -/
theorem cross3_ne_zero_right_ne_zero {u v : ℝ³} (h : cross3 u v ≠ 0) : v ≠ 0 := by
  rintro rfl; exact h (cross3_zero_right u)

end EuclideanSpace

/-- Continuity of the three-dimensional Euclidean cross product of two continuous maps. -/
theorem Continuous.cross3 {X : Type*} [TopologicalSpace X] {f g : X → ℝ³}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ EuclideanSpace.cross3 (f x) (g x)) := by
  have hfo (j : Fin 3) : Continuous (fun x ↦ (f x).ofLp j) :=
    (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hf)
  have hgo (j : Fin 3) : Continuous (fun x ↦ (g x).ofLp j) :=
    (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hg)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact ((hfo 1).mul (hgo 2)).sub ((hfo 2).mul (hgo 1))
  · exact ((hfo 2).mul (hgo 0)).sub ((hfo 0).mul (hgo 2))
  · exact ((hfo 0).mul (hgo 1)).sub ((hfo 1).mul (hgo 0))

/-- Continuity on a subset for the three-dimensional Euclidean cross product. -/
theorem ContinuousOn.cross3 {X : Type*} [TopologicalSpace X] {f g : X → ℝ³} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ EuclideanSpace.cross3 (f x) (g x)) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hf hg ⊢
  exact Continuous.cross3 hf hg

/-- Leibniz product rule for `EuclideanSpace.cross3` along differentiable curves. -/
theorem HasDerivAt.cross3 {f g : ℝ → ℝ³} {f' g' : ℝ³} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ EuclideanSpace.cross3 (f s) (g s))
      (EuclideanSpace.cross3 f' (g t) + EuclideanSpace.cross3 (f t) g') t := by
  have hfi := hasDerivAt_euclidean3_iff.mp hf
  have hgi := hasDerivAt_euclidean3_iff.mp hg
  refine hasDerivAt_euclidean3_iff.mpr fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, EuclideanSpace.cross3_apply_zero]
    exact (((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))).congr_deriv (by ring)
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, EuclideanSpace.cross3_apply_one]
    exact (((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))).congr_deriv (by ring)
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, EuclideanSpace.cross3_apply_two]
    exact (((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))).congr_deriv (by ring)

/-- Differentiability of the three-dimensional Euclidean cross product of differentiable curves. -/
theorem DifferentiableAt.cross3 {f g : ℝ → ℝ³} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    DifferentiableAt ℝ (fun s ↦ EuclideanSpace.cross3 (f s) (g s)) t :=
  (HasDerivAt.cross3 hf.hasDerivAt hg.hasDerivAt).differentiableAt

namespace EuclideanSpace

/-- Derivative of `EuclideanSpace.cross3` along curves differentiable at `t`. -/
theorem deriv_cross3 {f g : ℝ → ℝ³} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv (fun s ↦ cross3 (f s) (g s)) t = cross3 (deriv f t) (g t) + cross3 (f t) (deriv g t) :=
  (HasDerivAt.cross3 hf.hasDerivAt hg.hasDerivAt).deriv

end EuclideanSpace

/-! ### Newton's equations and the familiar conservation laws -/

namespace Dynamics

private lemma eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {I : Set ℝ} (hI : IsPreconnected I)
    (hg : ∀ s ∈ I, HasDerivAt g 0 s) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    g t = g t₀ := by
  have hbound := (Real.convex_iff_isPreconnected.2 hI).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun _ ↦ 0) (C := 0) (fun s hs ↦ (hg s hs).hasDerivWithinAt)
    (fun _ _ ↦ by simp) ht₀ ht
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using hbound))

/-! #### Two-body parameters -/

/-- The reduced mass `μ = m * M / (m + M)` for the relative motion of two bodies of masses
`m` and `M`. -/
noncomputable def reducedMass (m M : ℝ) : ℝ := m * M / (m + M)

theorem reducedMass_def (m M : ℝ) : reducedMass m M = m * M / (m + M) := rfl

/-- Symmetry of the reduced mass in the two particle masses. -/
theorem reducedMass_comm (m M : ℝ) : reducedMass m M = reducedMass M m := by
  rw [reducedMass_def, reducedMass_def, mul_comm m M, add_comm m M]

/-- The reduced mass of two strictly positive masses is strictly positive. -/
theorem reducedMass_pos {m M : ℝ} (hm : 0 < m) (hM : 0 < M) : 0 < reducedMass m M :=
  div_pos (mul_pos hm hM) (add_pos hm hM)

/-- The reduced mass is nonzero whenever both masses and their sum are nonzero. -/
theorem reducedMass_ne_zero {m M : ℝ} (hm : m ≠ 0) (hM : M ≠ 0) (hmM : m + M ≠ 0) :
    reducedMass m M ≠ 0 :=
  div_ne_zero (mul_ne_zero hm hM) hmM

/-- The Newtonian gravitational coupling constant `k = G * m * M`. -/
noncomputable def gravCoupling (G m M : ℝ) : ℝ := G * m * M

theorem gravCoupling_def (G m M : ℝ) : gravCoupling G m M = G * m * M := rfl

/-- Positivity of the gravitational coupling constant for positive `G`, `m`, and `M`. -/
theorem gravCoupling_pos {G m M : ℝ} (hG : 0 < G) (hm : 0 < m) (hM : 0 < M) :
    0 < gravCoupling G m M :=
  mul_pos (mul_pos hG hm) hM

/-- The ratio of the gravitational coupling constant `k = G m M` to the reduced mass
`μ = m M / (m + M)` equals `G * (m + M)`. -/
theorem gravCoupling_div_reducedMass {G m M : ℝ} (hm : m ≠ 0) (hM : M ≠ 0) (hmM : m + M ≠ 0) :
    gravCoupling G m M / reducedMass m M = G * (m + M) := by
  rw [div_eq_iff (reducedMass_ne_zero hm hM hmM), gravCoupling_def, reducedMass_def,
    mul_assoc G (m + M), mul_div_cancel₀ _ hmM, ← mul_assoc]

/-! #### Central, spherically symmetric, and Kepler force fields -/

/-- A general central force field `F(r) = (f(r) / ‖r‖) • r` on `EuclideanSpace ℝ (Fin 3)`
associated with a scalar radial-magnitude profile `f : ℝ³ → ℝ`. -/
noncomputable def centralForceField (f : ℝ³ → ℝ) (r : ℝ³) : ℝ³ := (f r / ‖r‖) • r

theorem centralForceField_def (f : ℝ³ → ℝ) : centralForceField f = fun r ↦ (f r / ‖r‖) • r := rfl

@[simp, grind =]
theorem centralForceField_apply (f : ℝ³ → ℝ) (r : ℝ³) : centralForceField f r = (f r / ‖r‖) • r :=
  rfl

/-- A spherically symmetric central force field `F(r) = (f(‖r‖) / ‖r‖) • r` on
`EuclideanSpace ℝ (Fin 3)` associated with a radial function `f : ℝ → ℝ`. -/
noncomputable def sphericalForceField (f : ℝ → ℝ) (r : ℝ³) : ℝ³ := (f ‖r‖ / ‖r‖) • r

theorem sphericalForceField_def (f : ℝ → ℝ) :
    sphericalForceField f = fun r ↦ (f ‖r‖ / ‖r‖) • r := rfl

@[simp, grind =]
theorem sphericalForceField_apply (f : ℝ → ℝ) (r : ℝ³) :
    sphericalForceField f r = (f ‖r‖ / ‖r‖) • r := rfl

/-- Every spherically symmetric force field is a central force field whose scalar coefficient
depends on position through the Euclidean norm. -/
theorem sphericalForceField_eq_centralForceField (f : ℝ → ℝ) (r : ℝ³) :
    sphericalForceField f r = centralForceField (fun q ↦ f ‖q‖) r := rfl

/-- The Newtonian inverse-square force field `F(r) = -(k / ‖r‖ ^ 3) • r` of the Kepler problem
with coupling constant `k`. -/
noncomputable def keplerForceField (k : ℝ) (r : ℝ³) : ℝ³ := -(k / ‖r‖ ^ 3) • r

theorem keplerForceField_def (k : ℝ) : keplerForceField k = fun r ↦ -(k / ‖r‖ ^ 3) • r := rfl

@[simp, grind =]
theorem keplerForceField_apply (k : ℝ) (r : ℝ³) : keplerForceField k r = -(k / ‖r‖ ^ 3) • r := rfl

/-- The Kepler inverse-square force field is the spherically symmetric force field with radial
profile `x ↦ -k / x ^ 2`. -/
theorem keplerForceField_eq_sphericalForceField (k : ℝ) (r : ℝ³) :
    keplerForceField k r = sphericalForceField (fun x ↦ -k / x ^ 2) r := by
  rw [keplerForceField_apply, sphericalForceField_apply, div_div, ← pow_succ, neg_div]

/-- The Kepler inverse-square force field is a central force field with profile
`q ↦ -k / ‖q‖ ^ 2`. -/
theorem keplerForceField_eq_centralForceField (k : ℝ) (r : ℝ³) :
    keplerForceField k r = centralForceField (fun q ↦ -k / ‖q‖ ^ 2) r :=
  keplerForceField_eq_sphericalForceField k r

/-! #### Newton's equation of motion -/

/-- A trajectory `r : ℝ → EuclideanSpace ℝ (Fin 3)` solves Newton's equation of motion
`μ • r''(t) = F(r(t))` away from the origin on a time set `I` if at every `t ∈ I` the position
`r t` is nonzero, `r` and `deriv r` are differentiable at `t`, and
`μ • deriv (deriv r) t = F (r t)`. -/
def IsNewtonSolution (μ : ℝ) (F : ℝ³ → ℝ³) (r : ℝ → ℝ³) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, r t ≠ 0 ∧ DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (deriv r) t ∧
    μ • deriv (deriv r) t = F (r t)

theorem isNewtonSolution_def (μ : ℝ) (F : ℝ³ → ℝ³) (r : ℝ → ℝ³) (I : Set ℝ) :
    IsNewtonSolution μ F r I =
      (∀ t ∈ I, r t ≠ 0 ∧ DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (deriv r) t ∧
        μ • deriv (deriv r) t = F (r t)) := rfl

@[simp, grind =]
theorem isNewtonSolution_iff {μ : ℝ} {F : ℝ³ → ℝ³} {r : ℝ → ℝ³} {I : Set ℝ} :
    IsNewtonSolution μ F r I ↔
      ∀ t ∈ I, r t ≠ 0 ∧ DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (deriv r) t ∧
        μ • deriv (deriv r) t = F (r t) := Iff.rfl

section NewtonProjections

variable {μ : ℝ} {F : ℝ³ → ℝ³} {r : ℝ → ℝ³} {I : Set ℝ}

/-- Position nonvanishing along a collision-free solution of Newton's equation. -/
theorem IsNewtonSolution.ne_zero (h : IsNewtonSolution μ F r I) {t : ℝ} (ht : t ∈ I) : r t ≠ 0 :=
  (h t ht).1

/-- Strict positivity of the radial distance along a solution of Newton's equation. -/
theorem IsNewtonSolution.norm_pos (h : IsNewtonSolution μ F r I) {t : ℝ} (ht : t ∈ I) :
    0 < ‖r t‖ :=
  norm_pos_iff.mpr (h.ne_zero ht)

/-- Nonvanishing of the radial distance along a solution of Newton's equation. -/
theorem IsNewtonSolution.norm_ne_zero (h : IsNewtonSolution μ F r I) {t : ℝ} (ht : t ∈ I) :
    ‖r t‖ ≠ 0 :=
  (h.norm_pos ht).ne'

/-- Differentiability of position along a solution of Newton's equation. -/
theorem IsNewtonSolution.differentiableAt (h : IsNewtonSolution μ F r I) {t : ℝ} (ht : t ∈ I) :
    DifferentiableAt ℝ r t :=
  (h t ht).2.1

/-- Differentiability of velocity along a solution of Newton's equation. -/
theorem IsNewtonSolution.differentiableAt_deriv (h : IsNewtonSolution μ F r I) {t : ℝ}
    (ht : t ∈ I) : DifferentiableAt ℝ (deriv r) t :=
  (h t ht).2.2.1

/-- Pointwise force equation `μ • deriv (deriv r) t = F (r t)` along a solution. -/
theorem IsNewtonSolution.eq_force (h : IsNewtonSolution μ F r I) {t : ℝ} (ht : t ∈ I) :
    μ • deriv (deriv r) t = F (r t) :=
  (h t ht).2.2.2

/-- Monotonicity of `Dynamics.IsNewtonSolution` under shrinking the time domain. -/
theorem IsNewtonSolution.mono {J : Set ℝ} (h : IsNewtonSolution μ F r I) (hJI : J ⊆ I) :
    IsNewtonSolution μ F r J :=
  fun t ht ↦ h t (hJI ht)

end NewtonProjections

/-- Every solution of Newton's equation in a spherically symmetric force field is a solution in
the corresponding central force field. -/
theorem IsNewtonSolution.centralForceField_of_sphericalForceField {μ : ℝ} {f : ℝ → ℝ}
    {r : ℝ → ℝ³} {I : Set ℝ} (h : IsNewtonSolution μ (sphericalForceField f) r I) :
    IsNewtonSolution μ (centralForceField (fun q ↦ f ‖q‖)) r I := h

/-- A trajectory `r : ℝ → EuclideanSpace ℝ (Fin 3)` is a solution of the Kepler problem with
reduced mass `μ` and coupling constant `k` on `I` if it solves Newton's equation for
`Dynamics.keplerForceField k`. -/
def IsKeplerSolution (μ k : ℝ) (r : ℝ → ℝ³) (I : Set ℝ) : Prop :=
  IsNewtonSolution μ (keplerForceField k) r I

theorem isKeplerSolution_def (μ k : ℝ) (r : ℝ → ℝ³) (I : Set ℝ) :
    IsKeplerSolution μ k r I = IsNewtonSolution μ (keplerForceField k) r I := rfl

@[simp, grind =]
theorem isKeplerSolution_iff {μ k : ℝ} {r : ℝ → ℝ³} {I : Set ℝ} :
    IsKeplerSolution μ k r I ↔
      ∀ t ∈ I, r t ≠ 0 ∧ DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (deriv r) t ∧
        μ • deriv (deriv r) t = -(k / ‖r t‖ ^ 3) • r t := Iff.rfl

/-- Every solution of the Kepler problem solves Newton's equation for `keplerForceField k`. -/
theorem IsKeplerSolution.isNewtonSolution {μ k : ℝ} {r : ℝ → ℝ³} {I : Set ℝ}
    (h : IsKeplerSolution μ k r I) : IsNewtonSolution μ (keplerForceField k) r I := h

/-- Every solution of the Kepler problem solves Newton's equation for the spherically symmetric
force field `sphericalForceField (fun x ↦ -k / x ^ 2)`. -/
theorem IsKeplerSolution.isNewtonSolution_sphericalForceField {μ k : ℝ} {r : ℝ → ℝ³} {I : Set ℝ}
    (h : IsKeplerSolution μ k r I) :
    IsNewtonSolution μ (sphericalForceField (fun x ↦ -k / x ^ 2)) r I := by
  have hfun : keplerForceField k = sphericalForceField (fun x ↦ -k / x ^ 2) :=
    funext (keplerForceField_eq_sphericalForceField k)
  exact hfun ▸ h.isNewtonSolution

/-- Every solution of the Kepler problem solves Newton's equation for the central force field
`centralForceField (fun q ↦ -k / ‖q‖ ^ 2)`. -/
theorem IsKeplerSolution.isNewtonSolution_centralForceField {μ k : ℝ} {r : ℝ → ℝ³} {I : Set ℝ}
    (h : IsKeplerSolution μ k r I) :
    IsNewtonSolution μ (centralForceField (fun q ↦ -k / ‖q‖ ^ 2)) r I :=
  h.isNewtonSolution_sphericalForceField.centralForceField_of_sphericalForceField

/-! #### Momentum, angular momentum, orbital plane, and Kepler's second law -/

/-- The linear momentum vector `p = μ • v` associated with reduced mass `μ` and velocity `v`. -/
noncomputable def momentumVec (μ : ℝ) (v : ℝ³) : ℝ³ := μ • v

theorem momentumVec_def (μ : ℝ) : momentumVec μ = fun v ↦ μ • v := rfl

@[simp, grind =]
theorem momentumVec_apply (μ : ℝ) (v : ℝ³) : momentumVec μ v = μ • v := rfl

/-- Along any solution of Newton's equation `μ • r''(t) = F(r(t))`, the time derivative of the
momentum vector `s ↦ momentumVec μ (deriv r s)` at `t ∈ I` equals the force `F (r t)`. -/
theorem IsNewtonSolution.hasDerivAt_momentumVec {μ : ℝ} {F : ℝ³ → ℝ³} {r : ℝ → ℝ³} {I : Set ℝ}
    (h : IsNewtonSolution μ F r I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ momentumVec μ (deriv r s)) (F (r t)) t := by
  refine (((h.differentiableAt_deriv ht).hasDerivAt).const_smul μ).congr_of_eventuallyEq
    (.of_forall fun _ ↦ rfl) |>.congr_deriv (h.eq_force ht)

/-- The angular momentum vector `L = r × p` of a particle at position `r` with momentum `p`. -/
noncomputable def angularMomentumVec (r p : ℝ³) : ℝ³ := EuclideanSpace.cross3 r p

theorem angularMomentumVec_def : angularMomentumVec = EuclideanSpace.cross3 := rfl

@[simp, grind =]
theorem angularMomentumVec_apply (r p : ℝ³) : angularMomentumVec r p = EuclideanSpace.cross3 r p :=
  rfl

/-- Squared length of the angular momentum vector:
`‖angularMomentumVec r p‖ ^ 2 = ‖r‖ ^ 2 * ‖p‖ ^ 2 - ⟪r, p⟫ ^ 2`. -/
theorem norm_angularMomentumVec_sq (r p : ℝ³) :
    ‖angularMomentumVec r p‖ ^ 2 = ‖r‖ ^ 2 * ‖p‖ ^ 2 - ⟪r, p⟫_ℝ ^ 2 := by
  rw [angularMomentumVec_apply, EuclideanSpace.norm_cross3_sq]

/-- Cross product of momentum with angular momentum:
`p × (r × p) = ‖p‖ ^ 2 • r - ⟪r, p⟫ • p`. -/
theorem cross3_momentum_angularMomentumVec (r p : ℝ³) :
    EuclideanSpace.cross3 p (angularMomentumVec r p) = ‖p‖ ^ 2 • r - ⟪r, p⟫_ℝ • p := by
  rw [angularMomentumVec_apply, EuclideanSpace.cross3_cross3, real_inner_self_eq_norm_sq,
    real_inner_comm p r]

/-- The orbital plane `(ℝ ∙ L)ᗮ` perpendicular to an angular momentum vector `L` in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def orbitalPlane (L : ℝ³) : Submodule ℝ ℝ³ := (ℝ ∙ L)ᗮ

theorem orbitalPlane_def (L : ℝ³) : orbitalPlane L = (ℝ ∙ L)ᗮ := rfl

@[simp, grind =]
theorem mem_orbitalPlane_iff {L x : ℝ³} : x ∈ orbitalPlane L ↔ ⟪L, x⟫_ℝ = 0 := by
  rw [orbitalPlane_def, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- For a nonzero angular momentum vector `L ≠ 0`, the orbital plane `orbitalPlane L` is a
two-dimensional real linear subspace of `EuclideanSpace ℝ (Fin 3)`. -/
theorem finrank_orbitalPlane {L : ℝ³} (hL : L ≠ 0) : Module.finrank ℝ (orbitalPlane L) = 2 := by
  have : Fact (Module.finrank ℝ ℝ³ = 2 + 1) := ⟨by simp⟩
  exact Submodule.finrank_orthogonal_span_singleton hL

/-- In any central force field, the angular momentum vector `L(s) = r(s) × (μ r'(s))` has zero
time derivative at every `t ∈ I` along a solution of Newton's equation. -/
theorem hasDerivAt_angularMomentumVec_zero {μ : ℝ} {f : ℝ³ → ℝ} {r : ℝ → ℝ³} {I : Set ℝ}
    (h : IsNewtonSolution μ (centralForceField f) r I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ angularMomentumVec (r s) (momentumVec μ (deriv r s))) 0 t := by
  have hr : HasDerivAt r (deriv r t) t := (h.differentiableAt ht).hasDerivAt
  have hp : HasDerivAt (fun s ↦ momentumVec μ (deriv r s)) (centralForceField f (r t)) t :=
    h.hasDerivAt_momentumVec ht
  simpa [angularMomentumVec_apply, momentumVec_apply, centralForceField_apply] using
    HasDerivAt.cross3 hr hp

/-- **Conservation of angular momentum.** Along a solution of Newton's equation in a central
force field on a preconnected time set `I`, the angular momentum vector `r(t) × (μ r'(t))` is
constant across all times in `I`. -/
theorem angularMomentumVec_conserved {μ : ℝ} {f : ℝ³ → ℝ} {r : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsPreconnected I) (h : IsNewtonSolution μ (centralForceField f) r I)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    angularMomentumVec (r t) (momentumVec μ (deriv r t)) =
      angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀)) :=
  eq_of_hasDerivAt_zero hI (fun _ hs ↦ hasDerivAt_angularMomentumVec_zero h hs) ht₀ ht

/-- **Planarity of central-force motion.** Along a solution of Newton's equation in a central
force field on a preconnected time set `I` containing `t₀`, both the position vector `r(t)` and
the momentum vector `μ • r'(t)` lie in `orbitalPlane L₀` for all `t ∈ I`, where
`L₀ = angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀))`. -/
theorem mem_orbitalPlane_of_isNewtonSolution {μ : ℝ} {f : ℝ³ → ℝ} {r : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsPreconnected I) (h : IsNewtonSolution μ (centralForceField f) r I)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    r t ∈ orbitalPlane (angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀))) ∧
      momentumVec μ (deriv r t) ∈
        orbitalPlane (angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀))) := by
  rw [← angularMomentumVec_conserved hI h ht₀ ht, mem_orbitalPlane_iff, mem_orbitalPlane_iff,
    angularMomentumVec_apply]
  exact ⟨EuclideanSpace.inner_cross3_left_self _ _, EuclideanSpace.inner_cross3_right_self _ _⟩

/-- Along a central-force trajectory with `0 < μ` on a preconnected time set `I`, the norm of
`r(t) × r'(t)` equals the constant `‖L₀‖ / μ`. -/
theorem norm_cross3_deriv_eq {μ : ℝ} (hμ : 0 < μ) {f : ℝ³ → ℝ} {r : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsPreconnected I) (h : IsNewtonSolution μ (centralForceField f) r I)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    ‖EuclideanSpace.cross3 (r t) (deriv r t)‖ =
      ‖angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀))‖ / μ := by
  have hcons := congrArg norm (angularMomentumVec_conserved hI h ht₀ ht)
  rw [angularMomentumVec_apply, momentumVec_apply, EuclideanSpace.cross3_smul_right, norm_smul,
    Real.norm_of_nonneg hμ.le] at hcons
  exact eq_div_of_mul_eq hμ.ne' (by simpa [mul_comm] using hcons)

/-- **Kepler's second law (areal velocity integral formula).** For `0 < μ` and any solution of
Newton's equation in a central force field on a preconnected time set `I`, the area swept out
between times `t₀, t₁ ∈ I` satisfies
`(1 / 2) * ∫ t in t₀..t₁, ‖r(t) × r'(t)‖ = ‖L(t₀)‖ * (t₁ - t₀) / (2 * μ)`. -/
theorem integral_arealVelocity_eq {μ : ℝ} (hμ : 0 < μ) {f : ℝ³ → ℝ} {r : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsPreconnected I) (h : IsNewtonSolution μ (centralForceField f) r I)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) :
    (1 / 2 : ℝ) * ∫ t in t₀..t₁, ‖EuclideanSpace.cross3 (r t) (deriv r t)‖ =
      ‖angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀))‖ * (t₁ - t₀) / (2 * μ) := by
  have huIcc : Set.uIcc t₀ t₁ ⊆ I :=
    (Real.convex_iff_isPreconnected.2 hI).ordConnected.uIcc_subset ht₀ ht₁
  have hcongr : Set.EqOn (fun t ↦ ‖EuclideanSpace.cross3 (r t) (deriv r t)‖)
      (fun _ ↦ ‖angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀))‖ / μ) (Set.uIcc t₀ t₁) :=
    fun t ht ↦ norm_cross3_deriv_eq hμ hI h ht₀ (huIcc ht)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Kepler's second law (equal areas in equal times).** Along a central-force solution with
`0 < μ` on a preconnected time set `I`, any two subintervals `[t₀, t₁]` and `[t₀', t₁']` with
endpoints in `I` and equal duration `t₁ - t₀ = t₁' - t₀'` sweep out equal areas. -/
theorem integral_arealVelocity_eq_of_sub_eq {μ : ℝ} (hμ : 0 < μ) {f : ℝ³ → ℝ} {r : ℝ → ℝ³}
    {I : Set ℝ} (hI : IsPreconnected I) (h : IsNewtonSolution μ (centralForceField f) r I)
    {t₀ t₁ t₀' t₁' : ℝ} (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) (ht₀' : t₀' ∈ I) (ht₁' : t₁' ∈ I)
    (hsub : t₁ - t₀ = t₁' - t₀') :
    (1 / 2 : ℝ) * ∫ t in t₀..t₁, ‖EuclideanSpace.cross3 (r t) (deriv r t)‖ =
      (1 / 2 : ℝ) * ∫ t in t₀'..t₁', ‖EuclideanSpace.cross3 (r t) (deriv r t)‖ := by
  rw [integral_arealVelocity_eq hμ hI h ht₀ ht₁, integral_arealVelocity_eq hμ hI h ht₀' ht₁',
    angularMomentumVec_conserved hI h ht₀ ht₀', hsub]

/-! #### Spherical symmetry and conservation of total energy -/

/-- Total mechanical energy `H = ‖p‖ ^ 2 / (2 * μ) - k / ‖r‖` of the Kepler problem with reduced
mass `μ` and coupling constant `k`, defined as a specialization of
`TauCeti.centralForceHamiltonian`. -/
noncomputable def keplerEnergy (μ k : ℝ) (r p : ℝ³) : ℝ :=
  TauCeti.centralForceHamiltonian μ (fun x ↦ -k / x) (r, p)

theorem keplerEnergy_def (μ k : ℝ) (r p : ℝ³) :
    keplerEnergy μ k r p = TauCeti.centralForceHamiltonian μ (fun x ↦ -k / x) (r, p) := rfl

@[simp, grind =]
theorem keplerEnergy_apply (μ k : ℝ) (r p : ℝ³) :
    keplerEnergy μ k r p = ‖p‖ ^ 2 / (2 * μ) - k / ‖r‖ := by
  rw [keplerEnergy_def, TauCeti.centralForceHamiltonian_apply, neg_div, sub_eq_add_neg]

/-- **Radial potential chain rule.** If `r t ≠ 0`, `HasDerivAt r r' t`, and the potential `V`
satisfies `HasDerivAt V (-f ‖r t‖) ‖r t‖`, then `s ↦ V ‖r s‖` has derivative
`-f ‖r t‖ * ⟪r t, r'⟫ / ‖r t‖` at `t`. -/
theorem hasDerivAt_potential_comp_norm {r : ℝ → ℝ³} {r' : ℝ³} {V f : ℝ → ℝ} {t : ℝ}
    (hr0 : r t ≠ 0) (hr : HasDerivAt r r' t) (hV : HasDerivAt V (-f ‖r t‖) ‖r t‖) :
    HasDerivAt (fun s ↦ V ‖r s‖) (-f ‖r t‖ * ⟪r t, r'⟫_ℝ / ‖r t‖) t := by
  have hnorm : HasDerivAt (fun s ↦ ‖r s‖) (‖r t‖⁻¹ * ⟪r t, r'⟫_ℝ) t := by
    simpa [Function.comp_def] using (TauCeti.hasFDerivAt_norm_of_ne hr0).comp_hasDerivAt t hr
  exact (hV.comp t hnorm).congr_deriv (by ring)

/-- Along a solution of Newton's equation in a spherically symmetric force field
`sphericalForceField f` with `μ ≠ 0` and potential `V` satisfying `V'(‖r s‖) = -f(‖r s‖)` on `I`,
the total energy `TauCeti.centralForceHamiltonian μ V (r s, momentumVec μ (deriv r s))` has zero
derivative at every `t ∈ I`. -/
theorem hasDerivAt_centralForceHamiltonian_zero {μ : ℝ} (hμ : μ ≠ 0) {f V : ℝ → ℝ} {r : ℝ → ℝ³}
    {I : Set ℝ} (h : IsNewtonSolution μ (sphericalForceField f) r I)
    (hV : ∀ s ∈ I, HasDerivAt V (-f ‖r s‖) ‖r s‖) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ TauCeti.centralForceHamiltonian μ V (r s, momentumVec μ (deriv r s)))
      0 t := by
  have hp : HasDerivAt (fun s ↦ momentumVec μ (deriv r s)) (sphericalForceField f (r t)) t :=
    h.hasDerivAt_momentumVec ht
  have hkin : HasDerivAt (fun s ↦ ‖momentumVec μ (deriv r s)‖ ^ 2 / (2 * μ))
      (f ‖r t‖ * ⟪r t, deriv r t⟫_ℝ / ‖r t‖) t := by
    have hsq : HasDerivAt (fun s ↦ ‖momentumVec μ (deriv r s)‖ ^ 2)
        (2 * ⟪momentumVec μ (deriv r t), sphericalForceField f (r t)⟫_ℝ) t := by
      refine ((hp.inner ℝ hp).congr_of_eventuallyEq
        (.of_forall fun s ↦ (real_inner_self_eq_norm_sq _).symm)).congr_deriv ?_
      rw [real_inner_comm (sphericalForceField f (r t))]
      ring
    refine (hsq.div_const (2 * μ)).congr_deriv ?_
    rw [momentumVec_apply, sphericalForceField_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (deriv r t) (r t)]
    field_simp [hμ]
  have hpot : HasDerivAt (fun s ↦ V ‖r s‖) (-f ‖r t‖ * ⟪r t, deriv r t⟫_ℝ / ‖r t‖) t :=
    hasDerivAt_potential_comp_norm (h.ne_zero ht) (h.differentiableAt ht).hasDerivAt (hV t ht)
  refine ((hkin.add hpot).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv (by ring)
  simp [TauCeti.centralForceHamiltonian_apply]

/-- **Conservation of total energy.** Along a solution of Newton's equation in a spherically
symmetric force field `sphericalForceField f` with `μ ≠ 0` on a preconnected time set `I`, any
potential `V` with `V'(‖r s‖) = -f(‖r s‖)` on `I` yields a conserved total energy
`TauCeti.centralForceHamiltonian μ V (r t, momentumVec μ (deriv r t))`. -/
theorem centralForceHamiltonian_conserved {μ : ℝ} (hμ : μ ≠ 0) {f V : ℝ → ℝ} {r : ℝ → ℝ³}
    {I : Set ℝ} (hI : IsPreconnected I) (h : IsNewtonSolution μ (sphericalForceField f) r I)
    (hV : ∀ s ∈ I, HasDerivAt V (-f ‖r s‖) ‖r s‖) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    TauCeti.centralForceHamiltonian μ V (r t, momentumVec μ (deriv r t)) =
      TauCeti.centralForceHamiltonian μ V (r t₀, momentumVec μ (deriv r t₀)) :=
  eq_of_hasDerivAt_zero hI (fun _ hs ↦ hasDerivAt_centralForceHamiltonian_zero hμ h hV hs) ht₀ ht

/-- Along any solution of the Kepler problem with `μ ≠ 0`, the Kepler energy
`s ↦ keplerEnergy μ k (r s) (momentumVec μ (deriv r s))` has zero time derivative on `I`. -/
theorem hasDerivAt_keplerEnergy_zero {μ k : ℝ} (hμ : μ ≠ 0) {r : ℝ → ℝ³} {I : Set ℝ}
    (h : IsKeplerSolution μ k r I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ keplerEnergy μ k (r s) (momentumVec μ (deriv r s))) 0 t := by
  have hsphere := h.isNewtonSolution_sphericalForceField
  refine hasDerivAt_centralForceHamiltonian_zero hμ hsphere (fun s hs ↦ ?_) ht
  simpa [neg_div] using TauCeti.hasDerivAt_kepler_potential k (hsphere.norm_ne_zero hs)

/-- **Conservation of Kepler energy.** Along any solution of the Kepler problem with `μ ≠ 0` on a
preconnected time set `I`, the total energy `keplerEnergy μ k (r t) (momentumVec μ (deriv r t))`
is conserved across all `t₀, t ∈ I`. -/
theorem keplerEnergy_conserved {μ k : ℝ} (hμ : μ ≠ 0) {r : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsPreconnected I) (h : IsKeplerSolution μ k r I)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    keplerEnergy μ k (r t) (momentumVec μ (deriv r t)) =
      keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)) :=
  eq_of_hasDerivAt_zero hI (fun _ hs ↦ hasDerivAt_keplerEnergy_zero hμ h hs) ht₀ ht

/-! #### Concrete circular Kepler solution witness -/

/-- The unit circular Kepler trajectory `t ↦ (cos t, sin t, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def unitCircularOrbit (t : ℝ) : ℝ³ := WithLp.toLp 2 ![Real.cos t, Real.sin t, 0]

theorem unitCircularOrbit_def (t : ℝ) :
    unitCircularOrbit t = WithLp.toLp 2 ![Real.cos t, Real.sin t, 0] := rfl

@[simp, grind =]
theorem ofLp_unitCircularOrbit (t : ℝ) :
    WithLp.ofLp (unitCircularOrbit t) = ![Real.cos t, Real.sin t, 0] := rfl

@[simp, grind =]
theorem norm_unitCircularOrbit (t : ℝ) : ‖unitCircularOrbit t‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Real.cos_sq_add_sin_sq]

/-- The unit circular orbit never visits the collision origin. -/
theorem unitCircularOrbit_ne_zero (t : ℝ) : unitCircularOrbit t ≠ 0 := by
  intro h
  have hnorm := norm_unitCircularOrbit t
  rw [h, norm_zero] at hnorm
  norm_num at hnorm

/-- Time derivative of `Dynamics.unitCircularOrbit`. -/
theorem hasDerivAt_unitCircularOrbit (t : ℝ) :
    HasDerivAt unitCircularOrbit (WithLp.toLp 2 ![-Real.sin t, Real.cos t, 0]) t := by
  refine hasDerivAt_euclidean3_iff.mpr fun i ↦ ?_
  fin_cases i
  · simpa using Real.hasDerivAt_cos t
  · simpa using Real.hasDerivAt_sin t
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- Velocity formula for `Dynamics.unitCircularOrbit`. -/
theorem deriv_unitCircularOrbit (t : ℝ) :
    deriv unitCircularOrbit t = WithLp.toLp 2 ![-Real.sin t, Real.cos t, 0] :=
  (hasDerivAt_unitCircularOrbit t).deriv

/-- Second time derivative of `Dynamics.unitCircularOrbit`. -/
theorem hasDerivAt_deriv_unitCircularOrbit (t : ℝ) :
    HasDerivAt (deriv unitCircularOrbit) (-unitCircularOrbit t) t := by
  rw [funext deriv_unitCircularOrbit]
  refine hasDerivAt_euclidean3_iff.mpr fun i ↦ ?_
  fin_cases i
  · simpa [unitCircularOrbit_def] using (Real.hasDerivAt_sin t).fun_neg
  · simpa [unitCircularOrbit_def] using Real.hasDerivAt_cos t
  · simpa [unitCircularOrbit_def] using hasDerivAt_const t (0 : ℝ)

/-- Acceleration formula for `Dynamics.unitCircularOrbit`. -/
theorem deriv_deriv_unitCircularOrbit (t : ℝ) :
    deriv (deriv unitCircularOrbit) t = -unitCircularOrbit t :=
  (hasDerivAt_deriv_unitCircularOrbit t).deriv

/-- `Dynamics.unitCircularOrbit` is a global solution of `IsKeplerSolution 1 1 · Set.univ`. -/
theorem isKeplerSolution_unitCircularOrbit : IsKeplerSolution 1 1 unitCircularOrbit Set.univ := by
  intro t _
  refine ⟨unitCircularOrbit_ne_zero t, (hasDerivAt_unitCircularOrbit t).differentiableAt,
    (hasDerivAt_deriv_unitCircularOrbit t).differentiableAt, ?_⟩
  rw [one_smul, deriv_deriv_unitCircularOrbit, keplerForceField_apply, norm_unitCircularOrbit]
  norm_num

/-- Angular momentum of `Dynamics.unitCircularOrbit` with unit reduced mass equals `(0, 0, 1)`. -/
theorem angularMomentumVec_unitCircularOrbit (t : ℝ) :
    angularMomentumVec (unitCircularOrbit t) (momentumVec 1 (deriv unitCircularOrbit t)) =
      WithLp.toLp 2 ![0, 0, 1] := by
  ext i
  rw [angularMomentumVec_apply, momentumVec_apply, one_smul, deriv_unitCircularOrbit]
  fin_cases i
  · simp [EuclideanSpace.cross3_apply_zero]
  · simp [EuclideanSpace.cross3_apply_one]
  · simp only [Fin.reduceFinMk, Fin.isValue]
    change Real.cos t * Real.cos t - Real.sin t * (-Real.sin t) = 1
    linarith [Real.cos_sq_add_sin_sq t]

/-- The unit circular Kepler orbit is non-collinear (`L ≠ 0`). -/
theorem angularMomentumVec_unitCircularOrbit_ne_zero (t : ℝ) :
    angularMomentumVec (unitCircularOrbit t) (momentumVec 1 (deriv unitCircularOrbit t)) ≠ 0 := by
  rw [angularMomentumVec_unitCircularOrbit]
  intro h
  have h2 := congrArg (fun x : ℝ³ ↦ x.ofLp 2) h
  norm_num at h2

/-- Total Kepler energy of `Dynamics.unitCircularOrbit` for `μ = 1`, `k = 1` equals `-1 / 2`. -/
theorem keplerEnergy_unitCircularOrbit (t : ℝ) :
    keplerEnergy 1 1 (unitCircularOrbit t) (momentumVec 1 (deriv unitCircularOrbit t)) =
      -1 / 2 := by
  have hv : ‖deriv unitCircularOrbit t‖ ^ 2 = 1 := by
    rw [deriv_unitCircularOrbit, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_three]
  rw [keplerEnergy_apply, momentumVec_apply, one_smul, hv, norm_unitCircularOrbit]
  norm_num

/-- The unit circular Kepler orbit has strictly negative energy `H = -1 / 2 < 0`. -/
theorem keplerEnergy_unitCircularOrbit_neg (t : ℝ) :
    keplerEnergy 1 1 (unitCircularOrbit t) (momentumVec 1 (deriv unitCircularOrbit t)) < 0 := by
  rw [keplerEnergy_unitCircularOrbit]
  norm_num

/-- Swept area of `Dynamics.unitCircularOrbit` over `[t₀, t₁]` equals `(t₁ - t₀) / 2`. -/
theorem integral_arealVelocity_unitCircularOrbit (t₀ t₁ : ℝ) :
    (1 / 2 : ℝ) * ∫ t in t₀..t₁,
        ‖EuclideanSpace.cross3 (unitCircularOrbit t) (deriv unitCircularOrbit t)‖ =
      (t₁ - t₀) / 2 := by
  have hL : ‖angularMomentumVec (unitCircularOrbit t₀)
      (momentumVec 1 (deriv unitCircularOrbit t₀))‖ = 1 := by
    rw [angularMomentumVec_unitCircularOrbit, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  rw [integral_arealVelocity_eq zero_lt_one isPreconnected_univ
    isKeplerSolution_unitCircularOrbit.isNewtonSolution_centralForceField
    (Set.mem_univ t₀) (Set.mem_univ t₁), hL]
  ring

/-- Non-vacuity witness: there exists a global solution of `IsKeplerSolution 1 1 · Set.univ` in
`EuclideanSpace ℝ (Fin 3)` with nonzero conserved angular momentum (`L ≠ 0`) and strictly negative
conserved energy (`H < 0`). -/
theorem exists_noncollinear_negEnergy_keplerSolution :
    ∃ r : ℝ → ℝ³,
      IsKeplerSolution 1 1 r Set.univ ∧
      angularMomentumVec (r 0) (momentumVec 1 (deriv r 0)) ≠ 0 ∧
      keplerEnergy 1 1 (r 0) (momentumVec 1 (deriv r 0)) < 0 :=
  ⟨unitCircularOrbit, isKeplerSolution_unitCircularOrbit,
    angularMomentumVec_unitCircularOrbit_ne_zero 0, keplerEnergy_unitCircularOrbit_neg 0⟩

end Dynamics

end Papers.arxiv_2502_21222
