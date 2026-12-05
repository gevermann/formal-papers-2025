module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuan-Cheng Chien, Ming-Hsuan Kang,
   "Spherical 2-Designs from Finite Group Orbits", arXiv:2508.12580,
   https://arxiv.org/abs/2508.12580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.RepresentationTheory.Maschke
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
public import TauCeti.Geometry.Sphere.LinearIsometry
public import PaperLib.NumericalAnalysis.SphericalDesign.Basic

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Spherical 2-Designs from Finite Group Orbits: Moment Conditions and Orthogonal Decomposition

Moment-based characterizations of spherical 1-designs and 2-designs arising as finite group
orbits in real inner product spaces, together with the orthogonal decomposition bijection:

1. **Orthogonal representations, orbit averages, and moment conditions**:
   `IsOrthogonalRep`, `IsOrbitOneDesign`, `secondMomentOp`, `IsOrbitTwoDesign`, the inner-product
   characterization `isOrbitTwoDesign_iff_inner`, the orbit-stabilizer average identity
   `orbit_average_eq_sum_orbit`, and equivalences with `Quadrature.IsSphericalDesign` on unit
   spheres via orthonormal bases (`isOrbitOneDesign_iff_isSphericalDesign_orbit`,
   `isOrbitTwoDesign_iff_isSphericalDesign_orbit`).
2. **Characterization of spherical 1-design spaces**:
   `forall_unit_isOrbitOneDesign_iff_no_trivial` showing that every unit vector generates a
   spherical 1-design orbit if and only if the representation has no nonzero fixed vectors.
3. **Disjoint subrepresentations and Schur cross-moment vanishing**:
   `IsInvariantSubspace`, `subrep`, `DisjointSubreps`, Maschke–Schur vanishing of equivariant
   maps `equivariant_linearMap_eq_zero_of_disjointSubreps`, and cross-moment vanishing
   `average_inner_mul_inner_eq_zero_of_disjointSubreps`.
4. **Combination, projection, and orthogonal decomposition bijection**:
   dimension-weighted combination `isOrbitTwoDesign_dimensionWeighted_add`, orthogonal projection
   norm and 2-design preservation (`norm_sq_orthogonalProjection_of_isOrbitTwoDesign`,
   `orthogonalProjection_ne_zero_of_isOrbitTwoDesign`, `isOrbitTwoDesign_orthogonalProjection`),
   and the explicit bijection `orthogonalDecompositionTwoDesignEquiv`.

## Main declarations

* `Papers.arxiv_2508_12580.IsOrthogonalRep`, `Papers.arxiv_2508_12580.IsOrbitOneDesign`,
  `Papers.arxiv_2508_12580.secondMomentOp`, `Papers.arxiv_2508_12580.IsOrbitTwoDesign`,
  `Papers.arxiv_2508_12580.isOrbitTwoDesign_iff_inner`.
* `Papers.arxiv_2508_12580.orbit_average_eq_sum_orbit`, `Papers.arxiv_2508_12580.repMulAction`,
  `Papers.arxiv_2508_12580.rep_orbit_average`, `Papers.arxiv_2508_12580.orbitPoints`,
  `Papers.arxiv_2508_12580.groupOrbitPoints`,
  `Papers.arxiv_2508_12580.isOrbitOneDesign_iff_isSphericalDesign_orbit`,
  `Papers.arxiv_2508_12580.isOrbitTwoDesign_iff_isSphericalDesign_orbit`,
  `Papers.arxiv_2508_12580.isOrbitOneDesign_iff_isSphericalDesign_group`,
  `Papers.arxiv_2508_12580.isOrbitTwoDesign_iff_isSphericalDesign_group`.
* `Papers.arxiv_2508_12580.forall_unit_isOrbitOneDesign_iff_no_trivial`.
* `Papers.arxiv_2508_12580.IsInvariantSubspace`, `Papers.arxiv_2508_12580.subrep`,
  `Papers.arxiv_2508_12580.DisjointSubreps`,
  `Papers.arxiv_2508_12580.equivariant_linearMap_eq_zero_of_disjointSubreps`,
  `Papers.arxiv_2508_12580.average_inner_mul_inner_eq_zero_of_disjointSubreps`.
* `Papers.arxiv_2508_12580.isOrbitTwoDesign_dimensionWeighted_add`,
  `Papers.arxiv_2508_12580.norm_sq_orthogonalProjection_of_isOrbitTwoDesign`,
  `Papers.arxiv_2508_12580.orthogonalProjection_ne_zero_of_isOrbitTwoDesign`,
  `Papers.arxiv_2508_12580.isOrbitTwoDesign_orthogonalProjection`,
  `Papers.arxiv_2508_12580.orthogonalDecompositionTwoDesignEquiv`.

## Source correspondence

* `main.tex` (`arXiv:2508.12580`, Section 3.1–3.2):
  * Moment conditions (Section 3.1): `IsOrthogonalRep`, `IsOrbitOneDesign`, `secondMomentOp`,
    `IsOrbitTwoDesign`, `isOrbitTwoDesign_iff_inner`, `orbit_average_eq_sum_orbit`,
    `isOrbitOneDesign_iff_isSphericalDesign_orbit`,
    `isOrbitTwoDesign_iff_isSphericalDesign_orbit`.
  * `\label{them:1-design}`: `forall_unit_isOrbitOneDesign_iff_no_trivial`.
  * Combination of disjoint components (Section 3.2):
    `equivariant_linearMap_eq_zero_of_disjointSubreps`,
    `average_inner_mul_inner_eq_zero_of_disjointSubreps`,
    `isOrbitTwoDesign_dimensionWeighted_add`.
  * Projection preserves 2-designs (Section 3.2):
    `norm_sq_orthogonalProjection_of_isOrbitTwoDesign`,
    `orthogonalProjection_ne_zero_of_isOrbitTwoDesign`, `isOrbitTwoDesign_orthogonalProjection`.
  * `\label{thm:orthogonaldecomposition}`: `orthogonalDecompositionTwoDesignEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric Module MonoidAlgebra
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2508_12580

/-! ### 1. Orthogonal Representations, Orbit Averages, and Moment Conditions -/

section OrthogonalRep

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A real representation `ρ` of a group `G` on an inner product space `V` is orthogonal if every
group element preserves the inner product. -/
def IsOrthogonalRep (ρ : Representation ℝ G V) : Prop :=
  ∀ (g : G) (u v : V), ⟪ρ g u, ρ g v⟫_ℝ = ⟪u, v⟫_ℝ

/-- Definitional unfolding of `IsOrthogonalRep`. -/
theorem isOrthogonalRep_def (ρ : Representation ℝ G V) :
    IsOrthogonalRep ρ = ∀ (g : G) (u v : V), ⟪ρ g u, ρ g v⟫_ℝ = ⟪u, v⟫_ℝ :=
  rfl

/-- Equivalence characterization of `IsOrthogonalRep`. -/
@[grind =]
theorem isOrthogonalRep_iff (ρ : Representation ℝ G V) :
    IsOrthogonalRep ρ ↔ ∀ (g : G) (u v : V), ⟪ρ g u, ρ g v⟫_ℝ = ⟪u, v⟫_ℝ :=
  Iff.rfl

/-- An orthogonal representation preserves inner products. -/
theorem IsOrthogonalRep.inner_apply {ρ : Representation ℝ G V} (hρ : IsOrthogonalRep ρ)
    (g : G) (u v : V) :
    ⟪ρ g u, ρ g v⟫_ℝ = ⟪u, v⟫_ℝ :=
  hρ g u v

/-- An orthogonal representation preserves norms. -/
theorem IsOrthogonalRep.norm_apply {ρ : Representation ℝ G V} (hρ : IsOrthogonalRep ρ)
    (g : G) (v : V) :
    ‖ρ g v‖ = ‖v‖ := by
  have hsq : ‖ρ g v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hρ g v v]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Each element of an orthogonal representation defines a linear isometry equivalence. -/
def IsOrthogonalRep.toLinearIsometryEquiv {ρ : Representation ℝ G V} (hρ : IsOrthogonalRep ρ)
    (g : G) : V ≃ₗᵢ[ℝ] V where
  toLinearEquiv :=
    { toFun := ρ g, invFun := ρ g⁻¹,
      left_inv := ρ.inv_self_apply g, right_inv := ρ.self_inv_apply g,
      map_add' := map_add (ρ g), map_smul' := map_smul (ρ g) }
  norm_map' v := hρ.norm_apply g v

end OrthogonalRep

section MomentDefs

variable {G V : Type*} [Group G] [Fintype G]

/-- The orbit of `v` under a finite group representation `ρ` satisfies the spherical 1-design
moment condition if its orbit sum vanishes. -/
def IsOrbitOneDesign [AddCommMonoid V] [Module ℝ V] (ρ : Representation ℝ G V) (v : V) : Prop :=
  ∑ g : G, ρ g v = 0

/-- Definitional unfolding of `IsOrbitOneDesign`. -/
theorem isOrbitOneDesign_def [AddCommMonoid V] [Module ℝ V] (ρ : Representation ℝ G V) (v : V) :
    IsOrbitOneDesign ρ v = (∑ g : G, ρ g v = 0) :=
  rfl

/-- Equivalence characterization of `IsOrbitOneDesign`. -/
@[grind =]
theorem isOrbitOneDesign_iff [AddCommMonoid V] [Module ℝ V] (ρ : Representation ℝ G V) (v : V) :
    IsOrbitOneDesign ρ v ↔ ∑ g : G, ρ g v = 0 :=
  Iff.rfl

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The second-moment operator `|G|⁻¹ ∑ g, (ρ g v)(ρ g v)ᵀ` associated with the `G`-orbit of `v`. -/
def secondMomentOp (ρ : Representation ℝ G V) (v : V) : V →ₗ[ℝ] V :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, LinearMap.smulRight (innerₗ V (ρ g v)) (ρ g v)

/-- Definitional unfolding of `secondMomentOp`. -/
theorem secondMomentOp_def (ρ : Representation ℝ G V) (v : V) :
    secondMomentOp ρ v =
      (Fintype.card G : ℝ)⁻¹ • ∑ g : G, LinearMap.smulRight (innerₗ V (ρ g v)) (ρ g v) :=
  rfl

@[simp]
theorem secondMomentOp_apply (ρ : Representation ℝ G V) (v w : V) :
    secondMomentOp ρ v w = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, ⟪ρ g v, w⟫_ℝ • ρ g v := by
  simp [secondMomentOp_def, LinearMap.sum_apply, LinearMap.smulRight_apply]

/-- Bilinear evaluation of `secondMomentOp ρ v`. -/
theorem inner_secondMomentOp_apply (ρ : Representation ℝ G V) (v u w : V) :
    ⟪u, secondMomentOp ρ v w⟫_ℝ =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪u, ρ g v⟫_ℝ * ⟪w, ρ g v⟫_ℝ := by
  rw [secondMomentOp_apply, inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [inner_smul_right, real_inner_comm (ρ g v) w, mul_comm]

/-- The orbit of `v` under `ρ` satisfies the spherical 2-design moment conditions if its orbit
sum vanishes and its second-moment operator equals `(finrank ℝ V)⁻¹ • id`. -/
def IsOrbitTwoDesign (ρ : Representation ℝ G V) (v : V) : Prop :=
  IsOrbitOneDesign ρ v ∧ secondMomentOp ρ v = (Module.finrank ℝ V : ℝ)⁻¹ • LinearMap.id

/-- Definitional unfolding of `IsOrbitTwoDesign`. -/
theorem isOrbitTwoDesign_def (ρ : Representation ℝ G V) (v : V) :
    IsOrbitTwoDesign ρ v =
      (IsOrbitOneDesign ρ v ∧ secondMomentOp ρ v = (Module.finrank ℝ V : ℝ)⁻¹ • LinearMap.id) :=
  rfl

/-- Equivalence characterization of `IsOrbitTwoDesign`. -/
@[grind =]
theorem isOrbitTwoDesign_iff (ρ : Representation ℝ G V) (v : V) :
    IsOrbitTwoDesign ρ v ↔
      IsOrbitOneDesign ρ v ∧ secondMomentOp ρ v = (Module.finrank ℝ V : ℝ)⁻¹ • LinearMap.id :=
  Iff.rfl

/-- Every spherical 2-design orbit is in particular a spherical 1-design orbit. -/
theorem IsOrbitTwoDesign.isOrbitOneDesign {ρ : Representation ℝ G V} {v : V}
    (h : IsOrbitTwoDesign ρ v) : IsOrbitOneDesign ρ v :=
  h.1

/-- Inner-product characterization of `IsOrbitTwoDesign`. -/
theorem isOrbitTwoDesign_iff_inner (ρ : Representation ℝ G V) (v : V) :
    IsOrbitTwoDesign ρ v ↔
      (∑ g : G, ρ g v = 0) ∧
        ∀ u w : V,
          (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪u, ρ g v⟫_ℝ * ⟪w, ρ g v⟫_ℝ =
            (Module.finrank ℝ V : ℝ)⁻¹ * ⟪u, w⟫_ℝ := by
  rw [isOrbitTwoDesign_iff, isOrbitOneDesign_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u w ↦ ?_, fun h ↦ ?_⟩
  · rw [← inner_secondMomentOp_apply, h]
    simp [inner_smul_right]
  · ext w
    apply ext_inner_left ℝ
    intro u
    rw [inner_secondMomentOp_apply, h u w]
    simp [inner_smul_right]

end MomentDefs

/-- Orbit-stabilizer average identity: the average of a function over a finite group `G` equals
its average over the orbit `MulAction.orbit G x`. -/
theorem orbit_average_eq_sum_orbit {G X E : Type*} [Group G] [Fintype G]
    [MulAction G X] [AddCommMonoid E] [Module ℝ E]
    (x : X) (f : X → E) [Fintype (MulAction.orbit G x)] :
    (Fintype.card G : ℝ)⁻¹ • ∑ g : G, f (g • x) =
      (Fintype.card (MulAction.orbit G x) : ℝ)⁻¹ • ∑ y : MulAction.orbit G x, f y.1 := by
  classical
  let g₀ : MulAction.orbit G x → G := fun y ↦ Classical.choose y.2
  have hg₀ : ∀ y : MulAction.orbit G x, g₀ y • x = y.1 := fun y ↦ Classical.choose_spec y.2
  let e : MulAction.orbit G x × MulAction.stabilizer G x ≃ G :=
    { toFun := fun p ↦ g₀ p.1 * p.2.1
      invFun := fun g ↦
        (⟨g • x, MulAction.mem_orbit x g⟩,
          ⟨(g₀ ⟨g • x, MulAction.mem_orbit x g⟩)⁻¹ * g, by
            rw [MulAction.mem_stabilizer_iff, mul_smul]
            calc (g₀ ⟨g • x, MulAction.mem_orbit x g⟩)⁻¹ • (g • x)
                = (g₀ ⟨g • x, MulAction.mem_orbit x g⟩)⁻¹ •
                    (g₀ ⟨g • x, MulAction.mem_orbit x g⟩ • x) := by rw [hg₀]
              _ = x := inv_smul_smul _ _⟩)
      left_inv := fun ⟨y, s⟩ ↦ by
        have hact : (g₀ y * s.1) • x = y.1 := by
          rw [mul_smul, MulAction.mem_stabilizer_iff.mp s.2, hg₀]
        have hy : (⟨(g₀ y * s.1) • x, MulAction.mem_orbit x (g₀ y * s.1)⟩ :
            MulAction.orbit G x) = y := Subtype.ext hact
        exact Prod.ext hy (Subtype.ext (by simp [hy]))
      right_inv := fun g ↦ mul_inv_cancel_left _ _ }
  have hsum : ∑ g : G, f (g • x) =
      Fintype.card (MulAction.stabilizer G x) • ∑ y : MulAction.orbit G x, f y.1 := by
    rw [← e.sum_comp (fun g ↦ f (g • x)), Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hconst : ∀ s : MulAction.stabilizer G x, f (e (y, s) • x) = f y.1 := fun s ↦ by
      simp only [e, Equiv.coe_fn_mk, mul_smul, MulAction.mem_stabilizer_iff.mp s.2, hg₀]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card G =
      Fintype.card (MulAction.orbit G x) * Fintype.card (MulAction.stabilizer G x) := by
    rw [← Fintype.card_congr e, Fintype.card_prod]
  have hstab_ne : (Fintype.card (MulAction.stabilizer G x) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [hsum, hcard, Nat.cast_mul, mul_inv, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_assoc,
    inv_mul_cancel₀ hstab_ne, mul_one]

/-- The multiplicative action of `G` on `V` induced by a linear representation `ρ`. -/
@[instance_reducible]
def repMulAction {G V : Type*} [Monoid G] [AddCommMonoid V] [Module ℝ V]
    (ρ : Representation ℝ G V) : MulAction G V :=
  MulAction.compHom V ρ

/-- Orbit-stabilizer average identity for a linear representation `ρ`. -/
theorem rep_orbit_average {G V E : Type*} [Group G] [Fintype G]
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid E] [Module ℝ E]
    (ρ : Representation ℝ G V) (v : V) (f : V → E)
    [Fintype (@MulAction.orbit G V (repMulAction ρ).toSMul v)] :
    (Fintype.card G : ℝ)⁻¹ • ∑ g : G, f (ρ g v) =
      (Fintype.card (@MulAction.orbit G V (repMulAction ρ).toSMul v) : ℝ)⁻¹ •
        ∑ y : @MulAction.orbit G V (repMulAction ρ).toSMul v, f y.1 :=
  @orbit_average_eq_sum_orbit G V E _ _ (repMulAction ρ) _ _ v f _

section SphereOrbit

variable {d : ℕ} {G V : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Enumeration of the distinct points of the `G`-orbit of a unit vector `v` on the
Euclidean unit sphere `S^d` via an orthonormal basis `b`. -/
def orbitPoints (ρ : Representation ℝ G V) (hρ : IsOrthogonalRep ρ)
    (b : OrthonormalBasis (Fin (d + 1)) ℝ V) (v : V) (hv : ‖v‖ = 1) :
    Fin (Nat.card (@MulAction.orbit G V (repMulAction ρ).toSMul v)) → Quadrature.UnitSphere d :=
  fun i ↦
    let _ : MulAction G V := repMulAction ρ
    let y := (@Finite.equivFin (MulAction.orbit G v)
      (Finite.finite_mulAction_orbit (M := G) v).to_subtype).symm i
    have hy : ‖y.1‖ = 1 := by
      rcases y.2 with ⟨g, hg⟩
      change ρ g v = y.1 at hg
      rw [← hg, hρ.norm_apply]
      exact hv
    b.repr.unitSphereEquiv ⟨y.1, mem_sphere_zero_iff_norm.mpr hy⟩

/-- Enumeration of the `G`-indexed orbit of a unit vector `v` on the Euclidean unit sphere `S^d`
via an orthonormal basis `b`. -/
def groupOrbitPoints (ρ : Representation ℝ G V) (hρ : IsOrthogonalRep ρ)
    (b : OrthonormalBasis (Fin (d + 1)) ℝ V) (v : V) (hv : ‖v‖ = 1) :
    Fin (Fintype.card G) → Quadrature.UnitSphere d :=
  fun i ↦
    let g := (Fintype.equivFin G).symm i
    b.repr.unitSphereEquiv ⟨ρ g v, mem_sphere_zero_iff_norm.mpr (by simpa [hρ.norm_apply] using hv)⟩

private lemma linearMap_eq_zero_of_totalDegree_le_one {d : ℕ}
    (L : MvPolynomial (Fin (d + 1)) ℝ →ₗ[ℝ] ℝ)
    (h0 : L 1 = 0) (h1 : ∀ i, L (MvPolynomial.X i) = 0)
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.totalDegree ≤ 1) :
    L P = 0 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hdeg : ∑ i : Fin (d + 1), m i ≤ 1 := by
    have hle := (MvPolynomial.le_totalDegree hm).trans hP
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
  have hmon : MvPolynomial.monomial m (P.coeff m) = P.coeff m • MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, smul_eq_mul]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with hd0 | hd1
  · have hm0 : m = 0 := Finsupp.ext fun i ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans hd0.le)
    rw [hm0, MvPolynomial.monomial_zero', map_one, h0, mul_zero]
  · obtain ⟨i, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, m i ≠ 0)
    have hmi : m i = 1 := by
      have hle := Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    have hm_single : m = Finsupp.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [hmi]
      · have hle := Finset.add_le_sum (f := fun k ↦ m k) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji)
        simp only [Finsupp.single_eq_of_ne hji]
        omega
    have hx : MvPolynomial.monomial (Finsupp.single i 1) (1 : ℝ) = MvPolynomial.X i := rfl
    rw [hm_single, hx, h1, mul_zero]

private lemma linearMap_eq_zero_of_totalDegree_le_two {d : ℕ}
    (L : MvPolynomial (Fin (d + 1)) ℝ →ₗ[ℝ] ℝ)
    (h0 : L 1 = 0) (h1 : ∀ i, L (MvPolynomial.X i) = 0)
    (h2 : ∀ i j, L (MvPolynomial.X i * MvPolynomial.X j) = 0)
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.totalDegree ≤ 2) :
    L P = 0 := by
  by_cases hP1 : P.totalDegree ≤ 1
  · exact linearMap_eq_zero_of_totalDegree_le_one L h0 h1 hP1
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hdeg : ∑ i : Fin (d + 1), m i ≤ 2 := by
    have hle := (MvPolynomial.le_totalDegree hm).trans hP
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
  have hmon : MvPolynomial.monomial m (P.coeff m) = P.coeff m • MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, smul_eq_mul]
  rcases lt_or_eq_of_le hdeg with hlt | hd2
  · have hdeg1 : (MvPolynomial.monomial m (1 : ℝ)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_monomial_le _ _).trans (by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        exact Nat.le_of_lt_succ hlt)
    rw [linearMap_eq_zero_of_totalDegree_le_one L h0 h1 hdeg1, mul_zero]
  · obtain ⟨i, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, m i ≠ 0)
    have hle_single : Finsupp.single i 1 ≤ m := by
      intro k
      by_cases hki : k = i
      · subst hki; simp; omega
      · simp [hki]
    let m' : Fin (d + 1) →₀ ℕ := m - Finsupp.single i 1
    have hm_split : m = Finsupp.single i 1 + m' := (add_tsub_cancel_of_le hle_single).symm
    have hsum' : ∑ k : Fin (d + 1), m' k = 1 := by
      have hadd : ∑ k : Fin (d + 1), (Finsupp.single i 1 + m' : Fin (d + 1) →₀ ℕ) k =
          (∑ k : Fin (d + 1), Finsupp.single i 1 k) + ∑ k : Fin (d + 1), m' k := by
        simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
      rw [← hm_split, hd2] at hadd
      rw [Finset.sum_eq_single i (fun k _ hk ↦ Finsupp.single_eq_of_ne hk)
        (fun h ↦ absurd (Finset.mem_univ i) h), Finsupp.single_eq_same] at hadd
      omega
    obtain ⟨j, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k, m' k ≠ 0)
    have hmj : m' j = 1 := by
      have hle := Finset.single_le_sum (f := fun k ↦ m' k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
      omega
    have hm'_single : m' = Finsupp.single j 1 := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [hmj]
      · have hle := Finset.add_le_sum (f := fun l ↦ m' l) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j) (Finset.mem_univ k) (Ne.symm hkj)
        simp only [Finsupp.single_eq_of_ne hkj]
        omega
    have hmon_mul : MvPolynomial.monomial m (1 : ℝ) = MvPolynomial.X i * MvPolynomial.X j := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        ← hm'_single, ← hm_split]
    rw [hmon_mul, h2, mul_zero]

private lemma sphereEval_average_orbit_eq_group
    (ρ : Representation ℝ G V) (hρ : IsOrthogonalRep ρ)
    (b : OrthonormalBasis (Fin (d + 1)) ℝ V) (v : V) (hv : ‖v‖ = 1)
    (P : MvPolynomial (Fin (d + 1)) ℝ) :
    (Nat.card (@MulAction.orbit G V (repMulAction ρ).toSMul v) : ℝ)⁻¹ *
        ∑ i, MvPolynomial.sphereEval P (orbitPoints ρ hρ b v hv i) =
      (Fintype.card G : ℝ)⁻¹ *
        ∑ k, MvPolynomial.sphereEval P (groupOrbitPoints ρ hρ b v hv k) := by
  classical
  let _ : MulAction G V := repMulAction ρ
  let _ : Finite (MulAction.orbit G v) := (Finite.finite_mulAction_orbit (M := G) v).to_subtype
  let _ : Fintype (MulAction.orbit G v) := Fintype.ofFinite _
  let φ : V → ℝ := fun w ↦ MvPolynomial.eval (fun j ↦ b.repr w j) P
  have horb : (Nat.card (MulAction.orbit G v) : ℝ)⁻¹ *
      ∑ i, MvPolynomial.sphereEval P (orbitPoints ρ hρ b v hv i) =
      (Fintype.card (MulAction.orbit G v) : ℝ)⁻¹ •
        ∑ y : MulAction.orbit G v, φ y.1 := by
    have hcard_eq : (Nat.card (MulAction.orbit G v) : ℝ)⁻¹ =
        (Fintype.card (MulAction.orbit G v) : ℝ)⁻¹ := by
      rw [Nat.card_eq_fintype_card]
    rw [hcard_eq, smul_eq_mul]
    congr 1
    rw [← (@Finite.equivFin (MulAction.orbit G v) _).symm.sum_comp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [orbitPoints, φ, MvPolynomial.sphereEval_apply]
  have hgrp : (Fintype.card G : ℝ)⁻¹ *
      ∑ k, MvPolynomial.sphereEval P (groupOrbitPoints ρ hρ b v hv k) =
      (Fintype.card G : ℝ)⁻¹ • ∑ g : G, φ (g • v) := by
    rw [smul_eq_mul, ← (Fintype.equivFin G).symm.sum_comp]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [groupOrbitPoints, φ, MvPolynomial.sphereEval_apply]
    rfl
  rw [horb, hgrp, orbit_average_eq_sum_orbit v φ]

private lemma isSphericalDesign_orbit_iff_group {t : ℕ}
    (ρ : Representation ℝ G V) (hρ : IsOrthogonalRep ρ)
    (b : OrthonormalBasis (Fin (d + 1)) ℝ V) (v : V) (hv : ‖v‖ = 1) :
    Quadrature.IsSphericalDesign d t (orbitPoints ρ hρ b v hv) ↔
      Quadrature.IsSphericalDesign d t (groupOrbitPoints ρ hρ b v hv) := by
  let _ : MulAction G V := repMulAction ρ
  let _ : Finite (MulAction.orbit G v) := (Finite.finite_mulAction_orbit (M := G) v).to_subtype
  have horb_ne : Nonempty (MulAction.orbit G v) := ⟨⟨v, 1, one_smul G v⟩⟩
  rw [Quadrature.isSphericalDesign_iff, Quadrature.isSphericalDesign_iff]
  refine ⟨fun h ↦ ⟨Fintype.card_pos, fun P hP ↦ ?_⟩, fun h ↦ ⟨Nat.card_pos, fun P hP ↦ ?_⟩⟩
  · rw [h.2 P hP, sphereEval_average_orbit_eq_group]
  · rw [h.2 P hP, ← sphereEval_average_orbit_eq_group]

private lemma integral_sphereEval_X {d : ℕ} (i : Fin (d + 1)) :
    ∫ y, MvPolynomial.sphereEval (MvPolynomial.X i) y ∂(Quadrature.sphereProbMeasure d) = 0 := by
  rw [Quadrature.sphereProbMeasure_def]
  have hcoe := TauCeti.Probability.integral_coe_uniformSphereMeasure
    (E := EuclideanSpace ℝ (Fin (d + 1)))
  have hint_vec : Integrable (fun y : Quadrature.UnitSphere d ↦
      (y : EuclideanSpace ℝ (Fin (d + 1))))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hclm := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_vec
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v i) hcoe
  simp only [PiLp.zero_apply] at hi
  have heval : (fun y : Quadrature.UnitSphere d ↦
      MvPolynomial.sphereEval (MvPolynomial.X i) y) = fun y ↦ y.1 i := by
    ext y; simp [MvPolynomial.sphereEval_apply]
  rw [heval]
  exact hclm.trans hi

private lemma integral_sphereEval_X_mul_X {d : ℕ} (i j : Fin (d + 1)) :
    ∫ y, MvPolynomial.sphereEval (MvPolynomial.X i * MvPolynomial.X j) y
      ∂(Quadrature.sphereProbMeasure d) =
      (if i = j then (1 : ℝ) else 0) / ((d + 1 : ℕ) : ℝ) := by
  rw [Quadrature.sphereProbMeasure_def]
  have hmom := TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  have heval : (fun y : Quadrature.UnitSphere d ↦
      MvPolynomial.sphereEval (MvPolynomial.X i * MvPolynomial.X j) y) =
      fun y : Quadrature.UnitSphere d ↦
        ⟪EuclideanSpace.single i (1 : ℝ), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ *
          ⟪EuclideanSpace.single j (1 : ℝ), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := by
    ext y
    simp [MvPolynomial.sphereEval_apply, EuclideanSpace.inner_single_left]
  rw [heval, hmom, EuclideanSpace.inner_single_left, PiLp.single_apply,
    finrank_euclideanSpace_fin]
  simp

private def sphereAvgDiffLinearMap {d N : ℕ} (x : Fin N → Quadrature.UnitSphere d) :
    MvPolynomial (Fin (d + 1)) ℝ →ₗ[ℝ] ℝ where
  toFun Q := (∫ y, MvPolynomial.sphereEval Q y ∂(Quadrature.sphereProbMeasure d)) -
    (N : ℝ)⁻¹ * ∑ k : Fin N, MvPolynomial.sphereEval Q (x k)
  map_add' Q₁ Q₂ := by
    have hi₁ : Integrable (MvPolynomial.sphereEval Q₁) (Quadrature.sphereProbMeasure d) :=
      (MvPolynomial.sphereEval Q₁).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi₂ : Integrable (MvPolynomial.sphereEval Q₂) (Quadrature.sphereProbMeasure d) :=
      (MvPolynomial.sphereEval Q₂).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hadd : ∀ y : Quadrature.UnitSphere d,
        MvPolynomial.sphereEval (Q₁ + Q₂) y =
          MvPolynomial.sphereEval Q₁ y + MvPolynomial.sphereEval Q₂ y := fun y ↦ by
      simp [MvPolynomial.sphereEval_apply]
    simp_rw [hadd]
    rw [integral_add hi₁ hi₂, Finset.sum_add_distrib]
    ring
  map_smul' r Q := by
    have hsmul : ∀ y : Quadrature.UnitSphere d,
        MvPolynomial.sphereEval (r • Q) y = r * MvPolynomial.sphereEval Q y := fun y ↦ by
      simp [MvPolynomial.sphereEval_apply]
    have hsum : ∑ k : Fin N, MvPolynomial.sphereEval (r • Q) (x k) =
        r * ∑ k : Fin N, MvPolynomial.sphereEval Q (x k) := by
      simp_rw [hsmul, ← Finset.mul_sum]
    have hint : ∫ y, MvPolynomial.sphereEval (r • Q) y ∂(Quadrature.sphereProbMeasure d) =
        r * ∫ y, MvPolynomial.sphereEval Q y ∂(Quadrature.sphereProbMeasure d) := by
      simp_rw [hsmul, ← smul_eq_mul (a := r)]
      rw [integral_smul, smul_eq_mul]
    rw [RingHom.id_apply, hint, hsum]
    ring

/-- Equivalence between the 1-design moment condition on a `G`-orbit and the spherical 1-design
property of the `G`-indexed orbit points in `Quadrature.UnitSphere d`. -/
theorem isOrbitOneDesign_iff_isSphericalDesign_group (ρ : Representation ℝ G V)
    (hρ : IsOrthogonalRep ρ) (b : OrthonormalBasis (Fin (d + 1)) ℝ V) (v : V) (hv : ‖v‖ = 1) :
    IsOrbitOneDesign ρ v ↔ Quadrature.IsSphericalDesign d 1 (groupOrbitPoints ρ hρ b v hv) := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have havg_X : ∀ i : Fin (d + 1),
      (Fintype.card G : ℝ)⁻¹ * ∑ k : Fin (Fintype.card G),
        MvPolynomial.sphereEval (MvPolynomial.X i) (groupOrbitPoints ρ hρ b v hv k) =
        (Fintype.card G : ℝ)⁻¹ * ⟪b i, ∑ g : G, ρ g v⟫_ℝ := fun i ↦ by
    rw [← (Fintype.equivFin G).symm.sum_comp, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [groupOrbitPoints, MvPolynomial.sphereEval_apply, b.repr_apply_apply]
  rw [isOrbitOneDesign_iff, Quadrature.isSphericalDesign_iff]
  constructor
  · intro hsum
    refine ⟨Fintype.card_pos, fun P hP ↦ ?_⟩
    have hL0 : sphereAvgDiffLinearMap (groupOrbitPoints ρ hρ b v hv) 1 = 0 := by
      simp [sphereAvgDiffLinearMap, integral_const]
    have hL1 : ∀ i, sphereAvgDiffLinearMap (groupOrbitPoints ρ hρ b v hv) (MvPolynomial.X i) = 0 :=
      fun i ↦ by
        dsimp only [sphereAvgDiffLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [integral_sphereEval_X (d := d), havg_X, hsum, inner_zero_right, mul_zero, sub_self]
    exact sub_eq_zero.mp (linearMap_eq_zero_of_totalDegree_le_one _ hL0 hL1 hP)
  · intro ⟨_, hdes⟩
    rw [← b.sum_repr' (∑ g : G, ρ g v)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := hdes (MvPolynomial.X i) (by simp [MvPolynomial.totalDegree_X])
    rw [integral_sphereEval_X (d := d), havg_X] at hi
    rw [(mul_eq_zero.mp hi.symm).resolve_left (inv_ne_zero hcard), zero_smul]

/-- Equivalence between the 1-design moment condition on a `G`-orbit and the spherical 1-design
property of the distinct orbit points in `Quadrature.UnitSphere d`. -/
theorem isOrbitOneDesign_iff_isSphericalDesign_orbit (ρ : Representation ℝ G V)
    (hρ : IsOrthogonalRep ρ) (b : OrthonormalBasis (Fin (d + 1)) ℝ V) (v : V) (hv : ‖v‖ = 1) :
    IsOrbitOneDesign ρ v ↔ Quadrature.IsSphericalDesign d 1 (orbitPoints ρ hρ b v hv) :=
  (isOrbitOneDesign_iff_isSphericalDesign_group ρ hρ b v hv).trans
    (isSphericalDesign_orbit_iff_group ρ hρ b v hv).symm

/-- Equivalence between the 2-design moment condition on a `G`-orbit and the spherical 2-design
property of the `G`-indexed orbit points in `Quadrature.UnitSphere d`. -/
theorem isOrbitTwoDesign_iff_isSphericalDesign_group (ρ : Representation ℝ G V)
    (hρ : IsOrthogonalRep ρ) (b : OrthonormalBasis (Fin (d + 1)) ℝ V) (v : V) (hv : ‖v‖ = 1) :
    IsOrbitTwoDesign ρ v ↔ Quadrature.IsSphericalDesign d 2 (groupOrbitPoints ρ hρ b v hv) := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hdim : Module.finrank ℝ V = d + 1 := by
    rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  have havg_XX : ∀ i j : Fin (d + 1),
      (Fintype.card G : ℝ)⁻¹ * ∑ k : Fin (Fintype.card G),
        MvPolynomial.sphereEval (MvPolynomial.X i * MvPolynomial.X j)
          (groupOrbitPoints ρ hρ b v hv k) =
        (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪b i, ρ g v⟫_ℝ * ⟪b j, ρ g v⟫_ℝ := fun i j ↦ by
    rw [← (Fintype.equivFin G).symm.sum_comp]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [groupOrbitPoints, MvPolynomial.sphereEval_apply, b.repr_apply_apply]
  constructor
  · intro h2des
    obtain ⟨h1, h2⟩ := (isOrbitTwoDesign_iff_inner ρ v).mp h2des
    rw [Quadrature.isSphericalDesign_iff]
    refine ⟨Fintype.card_pos, fun P hP ↦ ?_⟩
    have hL0 : sphereAvgDiffLinearMap (groupOrbitPoints ρ hρ b v hv) 1 = 0 := by
      simp [sphereAvgDiffLinearMap, integral_const]
    have hL1 : ∀ i, sphereAvgDiffLinearMap (groupOrbitPoints ρ hρ b v hv) (MvPolynomial.X i) = 0 :=
      fun i ↦ by
        have h1_des := (isOrbitOneDesign_iff_isSphericalDesign_group ρ hρ b v hv).mp h1
        have hi := ((Quadrature.isSphericalDesign_iff d 1 _).mp h1_des).2 (MvPolynomial.X i)
          (by simp [MvPolynomial.totalDegree_X])
        exact sub_eq_zero.mpr hi
    have hL2 : ∀ i j,
        sphereAvgDiffLinearMap (groupOrbitPoints ρ hρ b v hv)
          (MvPolynomial.X i * MvPolynomial.X j) = 0 := fun i j ↦ by
      dsimp only [sphereAvgDiffLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [integral_sphereEval_X_mul_X (d := d), havg_XX, h2 (b i) (b j), hdim,
        orthonormal_iff_ite.mp b.orthonormal i j]
      simp [div_eq_mul_inv, mul_comm]
    exact sub_eq_zero.mp (linearMap_eq_zero_of_totalDegree_le_two _ hL0 hL1 hL2 hP)
  · intro hdes
    have h1 : IsOrbitOneDesign ρ v :=
      (isOrbitOneDesign_iff_isSphericalDesign_group ρ hρ b v hv).mpr
        (Quadrature.IsSphericalDesign.mono hdes (by omega))
    rw [Quadrature.isSphericalDesign_iff] at hdes
    rw [isOrbitTwoDesign_iff_inner]
    refine ⟨(isOrbitOneDesign_iff ρ v).mp h1, fun u w ↦ ?_⟩
    have hbasis : ∀ i j : Fin (d + 1),
        (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪b i, ρ g v⟫_ℝ * ⟪b j, ρ g v⟫_ℝ =
          (Module.finrank ℝ V : ℝ)⁻¹ * (if i = j then 1 else 0) := fun i j ↦ by
      have hij := hdes.2 (MvPolynomial.X i * MvPolynomial.X j)
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]))
      rw [integral_sphereEval_X_mul_X (d := d), havg_XX] at hij
      rw [← hij, hdim, div_eq_mul_inv, mul_comm]
    conv_lhs => rw [← b.sum_repr' u, ← b.sum_repr' w]
    simp_rw [sum_inner, inner_smul_left, RCLike.conj_to_real, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ i j : Fin (d + 1),
        (Fintype.card G : ℝ)⁻¹ *
          ∑ g : G, (⟪b i, u⟫_ℝ * ⟪b i, ρ g v⟫_ℝ) * (⟪b j, w⟫_ℝ * ⟪b j, ρ g v⟫_ℝ) =
          (Module.finrank ℝ V : ℝ)⁻¹ * (⟪b i, u⟫_ℝ * ⟪b j, w⟫_ℝ * (if i = j then 1 else 0)) :=
      fun i j ↦ by
        have hmul : (Fintype.card G : ℝ)⁻¹ *
            ∑ g : G, (⟪b i, u⟫_ℝ * ⟪b i, ρ g v⟫_ℝ) * (⟪b j, w⟫_ℝ * ⟪b j, ρ g v⟫_ℝ) =
            ⟪b i, u⟫_ℝ * ⟪b j, w⟫_ℝ *
              ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪b i, ρ g v⟫_ℝ * ⟪b j, ρ g v⟫_ℝ) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          ring
        rw [hmul, hbasis i j]
        ring
    have hsum_eq : ∑ i : Fin (d + 1), ∑ g : G, ∑ j : Fin (d + 1),
        (Fintype.card G : ℝ)⁻¹ * ((⟪b i, u⟫_ℝ * ⟪b i, ρ g v⟫_ℝ) * (⟪b j, w⟫_ℝ * ⟪b j, ρ g v⟫_ℝ)) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (Module.finrank ℝ V : ℝ)⁻¹ * (⟪b i, u⟫_ℝ * ⟪b j, w⟫_ℝ * (if i = j then 1 else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]
      exact hterm i j
    rw [hsum_eq]
    simp only [← Finset.mul_sum]
    congr 1
    have hdiag : ∀ i : Fin (d + 1),
        (∑ j : Fin (d + 1), ⟪b i, u⟫_ℝ * ⟪b j, w⟫_ℝ * (if i = j then 1 else 0)) =
          ⟪b i, u⟫_ℝ * ⟪b i, w⟫_ℝ := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hdiag]
    conv_rhs => rw [← b.sum_repr' u]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real]

/-- Equivalence between the 2-design moment condition on a `G`-orbit and the spherical 2-design
property of the distinct orbit points in `Quadrature.UnitSphere d`. -/
theorem isOrbitTwoDesign_iff_isSphericalDesign_orbit (ρ : Representation ℝ G V)
    (hρ : IsOrthogonalRep ρ) (b : OrthonormalBasis (Fin (d + 1)) ℝ V) (v : V) (hv : ‖v‖ = 1) :
    IsOrbitTwoDesign ρ v ↔ Quadrature.IsSphericalDesign d 2 (orbitPoints ρ hρ b v hv) :=
  (isOrbitTwoDesign_iff_isSphericalDesign_group ρ hρ b v hv).trans
    (isSphericalDesign_orbit_iff_group ρ hρ b v hv).symm

end SphereOrbit

/-! ### 2. Characterization of Spherical 1-Design Spaces -/

/-- Every unit vector in a finite-dimensional real representation `ρ` of a finite group `G`
generates a spherical 1-design orbit if and only if `ρ` has no nonzero fixed vectors. -/
theorem forall_unit_isOrbitOneDesign_iff_no_trivial {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : Representation ℝ G V) :
    (∀ v : V, ‖v‖ = 1 → IsOrbitOneDesign ρ v) ↔
      (∀ v : V, (∀ g : G, ρ g v = v) → v = 0) := by
  constructor
  · intro h1 v hfix
    by_contra hv
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm hv
    have hsum := h1 (‖v‖⁻¹ • v) hu
    rw [isOrbitOneDesign_iff] at hsum
    have hterm : ∀ g : G, ρ g (‖v‖⁻¹ • v) = ‖v‖⁻¹ • v := fun g ↦ by rw [map_smul, hfix g]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ] at hsum
    have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hzero : ‖v‖⁻¹ • v = 0 := by
      rw [← Nat.cast_smul_eq_nsmul ℝ] at hsum
      exact (smul_eq_zero.mp hsum).resolve_left hcard
    rw [hzero, norm_zero] at hu
    exact zero_ne_one hu
  · intro hno v _hv
    rw [isOrbitOneDesign_iff]
    refine hno (∑ g : G, ρ g v) fun h ↦ ?_
    rw [map_sum]
    refine Fintype.sum_bijective (h * ·) (Group.mulLeft_bijective h) _ _ fun g ↦ ?_
    rw [map_mul]
    rfl

/-! ### 3. Disjoint Subrepresentations and Second Schur Cross-Moment Vanishing -/

section Subreps

variable {G V : Type*}

/-- A subspace `W` of `V` is `G`-invariant under `ρ` if `ρ g w ∈ W` for all `g : G` and `w : W`. -/
def IsInvariantSubspace [Monoid G] [AddCommMonoid V] [Module ℝ V]
    (ρ : Representation ℝ G V) (W : Submodule ℝ V) : Prop :=
  ∀ (g : G) (w : W), ρ g w.1 ∈ W

/-- Definitional unfolding of `IsInvariantSubspace`. -/
theorem isInvariantSubspace_def [Monoid G] [AddCommMonoid V] [Module ℝ V]
    (ρ : Representation ℝ G V) (W : Submodule ℝ V) :
    IsInvariantSubspace ρ W = ∀ (g : G) (w : W), ρ g w.1 ∈ W :=
  rfl

/-- Equivalence characterization of `IsInvariantSubspace`. -/
@[grind =]
theorem isInvariantSubspace_iff [Monoid G] [AddCommMonoid V] [Module ℝ V]
    (ρ : Representation ℝ G V) (W : Submodule ℝ V) :
    IsInvariantSubspace ρ W ↔ ∀ (g : G) (w : W), ρ g w.1 ∈ W :=
  Iff.rfl

/-- Restriction of a representation `ρ` to a `G`-invariant subspace `W`. -/
def subrep [Monoid G] [AddCommMonoid V] [Module ℝ V]
    (ρ : Representation ℝ G V) (W : Submodule ℝ V) (hW : IsInvariantSubspace ρ W) :
    Representation ℝ G W where
  toFun g := (ρ g).restrict (fun x hx ↦ hW g ⟨x, hx⟩)
  map_one' := by ext ⟨x, hx⟩; simp
  map_mul' g₁ g₂ := by ext ⟨x, hx⟩; simp

@[simp]
theorem coe_subrep_apply [Monoid G] [AddCommMonoid V] [Module ℝ V]
    (ρ : Representation ℝ G V) (W : Submodule ℝ V) (hW : IsInvariantSubspace ρ W)
    (g : G) (w : W) :
    (subrep ρ W hW g w : V) = ρ g w.1 :=
  rfl

/-- The subrepresentation of an orthogonal representation on an invariant subspace is orthogonal. -/
theorem IsOrthogonalRep.subrep [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ρ : Representation ℝ G V} (hρ : IsOrthogonalRep ρ)
    (W : Submodule ℝ V) (hW : IsInvariantSubspace ρ W) :
    IsOrthogonalRep (subrep ρ W hW) :=
  fun g u v ↦ hρ g u.1 v.1

/-- Two `G`-invariant subspaces have disjoint subrepresentations if no simple
`MonoidAlgebra ℝ G`-submodule of the first is `MonoidAlgebra ℝ G`-linearly isomorphic to a
simple `MonoidAlgebra ℝ G`-submodule of the second. -/
def DisjointSubreps [Group G] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ G V) (W₁ W₂ : Submodule ℝ V)
    (hW₁ : IsInvariantSubspace ρ W₁) (hW₂ : IsInvariantSubspace ρ W₂) : Prop :=
  ∀ (S₁ : Submodule (MonoidAlgebra ℝ G) (subrep ρ W₁ hW₁).asModule)
    (S₂ : Submodule (MonoidAlgebra ℝ G) (subrep ρ W₂ hW₂).asModule),
    IsSimpleModule (MonoidAlgebra ℝ G) S₁ →
    IsSimpleModule (MonoidAlgebra ℝ G) S₂ →
    ¬ Nonempty (S₁ ≃ₗ[MonoidAlgebra ℝ G] S₂)

/-- Definitional unfolding of `DisjointSubreps`. -/
theorem disjointSubreps_def [Group G] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ G V) (W₁ W₂ : Submodule ℝ V)
    (hW₁ : IsInvariantSubspace ρ W₁) (hW₂ : IsInvariantSubspace ρ W₂) :
    DisjointSubreps ρ W₁ W₂ hW₁ hW₂ =
      ∀ (S₁ : Submodule (MonoidAlgebra ℝ G) (subrep ρ W₁ hW₁).asModule)
        (S₂ : Submodule (MonoidAlgebra ℝ G) (subrep ρ W₂ hW₂).asModule),
        IsSimpleModule (MonoidAlgebra ℝ G) S₁ →
        IsSimpleModule (MonoidAlgebra ℝ G) S₂ →
        ¬ Nonempty (S₁ ≃ₗ[MonoidAlgebra ℝ G] S₂) :=
  rfl

/-- Equivalence characterization of `DisjointSubreps`. -/
@[grind =]
theorem disjointSubreps_iff [Group G] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ G V) (W₁ W₂ : Submodule ℝ V)
    (hW₁ : IsInvariantSubspace ρ W₁) (hW₂ : IsInvariantSubspace ρ W₂) :
    DisjointSubreps ρ W₁ W₂ hW₁ hW₂ ↔
      ∀ (S₁ : Submodule (MonoidAlgebra ℝ G) (subrep ρ W₁ hW₁).asModule)
        (S₂ : Submodule (MonoidAlgebra ℝ G) (subrep ρ W₂ hW₂).asModule),
        IsSimpleModule (MonoidAlgebra ℝ G) S₁ →
        IsSimpleModule (MonoidAlgebra ℝ G) S₂ →
        ¬ Nonempty (S₁ ≃ₗ[MonoidAlgebra ℝ G] S₂) :=
  Iff.rfl

/-- Symmetry of `DisjointSubreps`. -/
theorem DisjointSubreps.symm [Group G] [AddCommGroup V] [Module ℝ V]
    {ρ : Representation ℝ G V} {W₁ W₂ : Submodule ℝ V}
    {hW₁ : IsInvariantSubspace ρ W₁} {hW₂ : IsInvariantSubspace ρ W₂}
    (h : DisjointSubreps ρ W₁ W₂ hW₁ hW₂) :
    DisjointSubreps ρ W₂ W₁ hW₂ hW₁ :=
  fun S₂ S₁ hS₂ hS₁ ⟨e⟩ ↦ h S₁ S₂ hS₁ hS₂ ⟨e.symm⟩

/-- Every `MonoidAlgebra ℝ G`-linear map between disjoint subrepresentations is zero. -/
theorem equivariant_linearMap_eq_zero_of_disjointSubreps [Group G] [Finite G]
    [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V)
    {W₁ W₂ : Submodule ℝ V} {hW₁ : IsInvariantSubspace ρ W₁} {hW₂ : IsInvariantSubspace ρ W₂}
    (hdisj : DisjointSubreps ρ W₁ W₂ hW₁ hW₂)
    (f : (subrep ρ W₂ hW₂).asModule →ₗ[MonoidAlgebra ℝ G] (subrep ρ W₁ hW₁).asModule) :
    f = 0 := by
  by_contra hf
  have hcard : NeZero (Nat.card G : ℝ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨S₂, hS₂, hcomp⟩ := LinearMap.exists_ne_zero_of_sSup_eq_top hf _
    (IsSemisimpleModule.sSup_simples_eq_top (MonoidAlgebra ℝ G) (subrep ρ W₂ hW₂).asModule)
  have hS₂_simple : IsSimpleModule (MonoidAlgebra ℝ G) S₂ := hS₂
  let e := LinearEquiv.ofInjective (f ∘ₗ S₂.subtype) (LinearMap.injective_of_ne_zero hcomp)
  have hS₁_simple : IsSimpleModule (MonoidAlgebra ℝ G) (LinearMap.range (f ∘ₗ S₂.subtype)) :=
    IsSimpleModule.congr e.symm
  exact hdisj (LinearMap.range (f ∘ₗ S₂.subtype)) S₂ hS₁_simple hS₂_simple ⟨e.symm⟩

/-- Vanishing of the mixed second moment between orthogonal `G`-invariant subspaces with no
shared irreducible components. -/
theorem average_inner_mul_inner_eq_zero_of_disjointSubreps [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ρ : Representation ℝ G V)
    (hρ : IsOrthogonalRep ρ)
    {W₁ W₂ : Submodule ℝ V} {hW₁ : IsInvariantSubspace ρ W₁} {hW₂ : IsInvariantSubspace ρ W₂}
    (hdisj : DisjointSubreps ρ W₁ W₂ hW₁ hW₂)
    {x₁ x₂ u₁ u₂ : V} (hx₁ : x₁ ∈ W₁) (hx₂ : x₂ ∈ W₂) (hu₁ : u₁ ∈ W₁) (hu₂ : u₂ ∈ W₂) :
    (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪u₁, ρ g x₁⟫_ℝ * ⟪u₂, ρ g x₂⟫_ℝ = 0 := by
  have hx₂W₂ : ∀ g : G, ρ g x₂ ∈ W₂ := fun g ↦ hW₂ g ⟨x₂, hx₂⟩
  let T : W₂ →ₗ[ℝ] W₁ :=
    { toFun := fun y ↦
        ⟨(Fintype.card G : ℝ)⁻¹ • ∑ g : G, ⟪y.1, ρ g x₂⟫_ℝ • ρ g x₁,
          W₁.smul_mem _ (W₁.sum_mem fun g _ ↦ W₁.smul_mem _ (hW₁ g ⟨x₁, hx₁⟩))⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, inner_add_left, add_smul, Finset.sum_add_distrib, smul_add]
      map_smul' := fun r y ↦ Subtype.ext <| by
        simp only [Submodule.coe_smul, inner_smul_left, RCLike.conj_to_real, RingHom.id_apply,
          Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        congr 1
        ring }
  have hcomm : ∀ (h : G) (y : W₂),
      T (subrep ρ W₂ hW₂ h y) = subrep ρ W₁ hW₁ h (T y) := fun h y ↦ by
    apply Subtype.ext
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, coe_subrep_apply, map_smul, map_sum]
    congr 1
    refine (Fintype.sum_bijective (h * ·) (Group.mulLeft_bijective h) _ _ fun g ↦ ?_).symm
    have hinner : ⟪ρ h y.1, ρ (h * g) x₂⟫_ℝ = ⟪y.1, (⟨ρ g x₂, hx₂W₂ g⟩ : W₂).1⟫_ℝ := by
      rw [map_mul]; exact hρ h y.1 (ρ g x₂)
    rw [hinner, map_mul]
    rfl
  let Teq : (subrep ρ W₂ hW₂).asModule →ₗ[MonoidAlgebra ℝ G] (subrep ρ W₁ hW₁).asModule :=
    { toFun := fun y ↦ (subrep ρ W₁ hW₁).asModuleEquiv.symm (T ((subrep ρ W₂ hW₂).asModuleEquiv y))
      map_add' := fun y₁ y₂ ↦ by simp only [map_add]
      map_smul' := fun c y ↦ by
        simp only [RingHom.id_apply]
        induction c using MonoidAlgebra.induction_linear with
        | zero => simp only [zero_smul, map_zero]
        | add c₁ c₂ h₁ h₂ => simp only [add_smul, map_add, h₁, h₂]
        | single g r =>
          have h1 : (subrep ρ W₂ hW₂).asModuleEquiv (MonoidAlgebra.single g r • y) =
              r • subrep ρ W₂ hW₂ g ((subrep ρ W₂ hW₂).asModuleEquiv y) := by
            change Representation.asAlgebraHom (subrep ρ W₂ hW₂) (MonoidAlgebra.single g r)
              ((subrep ρ W₂ hW₂).asModuleEquiv y) = _
            rw [Representation.asAlgebraHom_single]
            rfl
          have h2 : MonoidAlgebra.single g r •
              (subrep ρ W₁ hW₁).asModuleEquiv.symm (T ((subrep ρ W₂ hW₂).asModuleEquiv y)) =
              (subrep ρ W₁ hW₁).asModuleEquiv.symm
                (r • subrep ρ W₁ hW₁ g (T ((subrep ρ W₂ hW₂).asModuleEquiv y))) := by
            apply (subrep ρ W₁ hW₁).asModuleEquiv.injective
            rw [LinearEquiv.apply_symm_apply]
            change Representation.asAlgebraHom (subrep ρ W₁ hW₁) (MonoidAlgebra.single g r)
              ((subrep ρ W₁ hW₁).asModuleEquiv
                ((subrep ρ W₁ hW₁).asModuleEquiv.symm (T ((subrep ρ W₂ hW₂).asModuleEquiv y)))) = _
            rw [Representation.asAlgebraHom_single, LinearEquiv.apply_symm_apply]
            rfl
          rw [h1, h2, map_smul, hcomm] }
  have hTeq0 : Teq = 0 := equivariant_linearMap_eq_zero_of_disjointSubreps ρ hdisj Teq
  have hT0 : T ⟨u₂, hu₂⟩ = 0 := by
    have h0 := congrArg (subrep ρ W₁ hW₁).asModuleEquiv
      (DFunLike.congr_fun hTeq0 ((subrep ρ W₂ hW₂).asModuleEquiv.symm ⟨u₂, hu₂⟩))
    simpa [Teq] using h0
  have hinner0 : ⟪((⟨u₁, hu₁⟩ : W₁) : V), (T ⟨u₂, hu₂⟩ : V)⟫_ℝ = 0 := by
    rw [congrArg Subtype.val hT0, Submodule.coe_zero, inner_zero_right]
  rw [← hinner0]
  simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
  rw [real_inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [real_inner_smul_right, mul_comm]

end Subreps

/-! ### 4. Combination, Projection, and Orthogonal Decomposition Bijection -/

section OrthogonalDecomposition

variable {G V : Type*} [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Dimension-weighted combination of spherical 2-design orbits in orthogonal `G`-invariant
subspaces with no shared irreducible subrepresentations yields a spherical 2-design orbit. -/
theorem isOrbitTwoDesign_dimensionWeighted_add [Fintype G]
    (ρ : Representation ℝ G V) (hρ : IsOrthogonalRep ρ)
    {W₁ W₂ : Submodule ℝ V} {hW₁ : IsInvariantSubspace ρ W₁} {hW₂ : IsInvariantSubspace ρ W₂}
    (horth : ∀ x ∈ W₁, ∀ y ∈ W₂, ⟪x, y⟫_ℝ = 0)
    (hsup : W₁ ⊔ W₂ = ⊤)
    (hdisj : DisjointSubreps ρ W₁ W₂ hW₁ hW₂)
    {x₁ : W₁} (hx₁_norm : ‖x₁‖ = 1) (hx₁_des : IsOrbitTwoDesign (subrep ρ W₁ hW₁) x₁)
    {x₂ : W₂} (hx₂_norm : ‖x₂‖ = 1) (hx₂_des : IsOrbitTwoDesign (subrep ρ W₂ hW₂) x₂) :
    let a := Real.sqrt ((Module.finrank ℝ W₁ : ℝ) / (Module.finrank ℝ V : ℝ))
    let b := Real.sqrt ((Module.finrank ℝ W₂ : ℝ) / (Module.finrank ℝ V : ℝ))
    ‖a • (x₁ : V) + b • (x₂ : V)‖ = 1 ∧ IsOrbitTwoDesign ρ (a • (x₁ : V) + b • (x₂ : V)) := by
  intro a b
  have hnt₁ : Nontrivial W₁ := ⟨⟨x₁, 0, fun h ↦ by simp [h] at hx₁_norm⟩⟩
  have hnt₂ : Nontrivial W₂ := ⟨⟨x₂, 0, fun h ↦ by simp [h] at hx₂_norm⟩⟩
  have hinf : W₁ ⊓ W₂ = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun z hz ↦ inner_self_eq_zero.mp (horth z hz.1 z hz.2)
  have hdimV : Module.finrank ℝ V = Module.finrank ℝ W₁ + Module.finrank ℝ W₂ := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rwa [hsup, hinf, finrank_top, finrank_bot, add_zero] at hgr
  have hdim₁_ne : (Module.finrank ℝ W₁ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := W₁)).ne'
  have hdim₂_ne : (Module.finrank ℝ W₂ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := W₂)).ne'
  have hdimV_ne : (Module.finrank ℝ V : ℝ) ≠ 0 := by rw [hdimV, Nat.cast_add]; positivity
  have ha_sq : a ^ 2 = (Module.finrank ℝ W₁ : ℝ) / (Module.finrank ℝ V : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = (Module.finrank ℝ W₂ : ℝ) / (Module.finrank ℝ V : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hab_sum : a ^ 2 + b ^ 2 = 1 := by
    rw [ha_sq, hb_sq, ← add_div, ← Nat.cast_add, ← hdimV, div_self hdimV_ne]
  have hx₁_val : ‖(x₁ : V)‖ = 1 := hx₁_norm
  have hx₂_val : ‖(x₂ : V)‖ = 1 := hx₂_norm
  have hnorm : ‖a • (x₁ : V) + b • (x₂ : V)‖ = 1 := by
    have hsq : ‖a • (x₁ : V) + b • (x₂ : V)‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hx₁_val, hx₂_val, mul_one, mul_one,
        inner_smul_left, inner_smul_right, horth x₁.1 x₁.2 x₂.1 x₂.2]
      nlinarith [sq_abs a, sq_abs b]
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg (a • (x₁ : V) + b • (x₂ : V))])
  refine ⟨hnorm, ?_⟩
  rw [isOrbitTwoDesign_iff_inner]
  refine ⟨?_, fun u w ↦ ?_⟩
  · have hs₁ : ∑ g : G, ρ g x₁.1 = 0 := by
      simpa using congrArg Subtype.val ((isOrbitOneDesign_iff _ _).mp hx₁_des.1)
    have hs₂ : ∑ g : G, ρ g x₂.1 = 0 := by
      simpa using congrArg Subtype.val ((isOrbitOneDesign_iff _ _).mp hx₂_des.1)
    simp_rw [map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hs₁, hs₂,
      smul_zero, add_zero]
  · obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := u))
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := w))
    have hinner_split : ∀ (z₁ z₂ : V) (_ : z₁ ∈ W₁) (_ : z₂ ∈ W₂) (g : G),
        ⟪z₁ + z₂, ρ g (a • (x₁ : V) + b • (x₂ : V))⟫_ℝ =
          a * ⟪z₁, ρ g x₁.1⟫_ℝ + b * ⟪z₂, ρ g x₂.1⟫_ℝ := fun z₁ z₂ hz₁ hz₂ g ↦ by
      rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        horth z₁ hz₁ (ρ g x₂.1) (hW₂ g x₂),
        real_inner_comm (ρ g x₁.1) z₂, horth (ρ g x₁.1) (hW₁ g x₁) z₂ hz₂]
      ring
    have hprod_sum : (Fintype.card G : ℝ)⁻¹ *
        ∑ g : G, ⟪u₁ + u₂, ρ g (a • (x₁ : V) + b • (x₂ : V))⟫_ℝ *
          ⟪w₁ + w₂, ρ g (a • (x₁ : V) + b • (x₂ : V))⟫_ℝ =
        a ^ 2 * ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪u₁, ρ g x₁.1⟫_ℝ * ⟪w₁, ρ g x₁.1⟫_ℝ) +
        a * b * ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪u₁, ρ g x₁.1⟫_ℝ * ⟪w₂, ρ g x₂.1⟫_ℝ) +
        b * a * ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪w₁, ρ g x₁.1⟫_ℝ * ⟪u₂, ρ g x₂.1⟫_ℝ) +
        b ^ 2 * ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪u₂, ρ g x₂.1⟫_ℝ * ⟪w₂, ρ g x₂.1⟫_ℝ) := by
      simp_rw [hinner_split u₁ u₂ hu₁ hu₂, hinner_split w₁ w₂ hw₁ hw₂]
      have hexp : ∀ g : G,
          (a * ⟪u₁, ρ g x₁.1⟫_ℝ + b * ⟪u₂, ρ g x₂.1⟫_ℝ) *
            (a * ⟪w₁, ρ g x₁.1⟫_ℝ + b * ⟪w₂, ρ g x₂.1⟫_ℝ) =
          a ^ 2 * (⟪u₁, ρ g x₁.1⟫_ℝ * ⟪w₁, ρ g x₁.1⟫_ℝ) +
          a * b * (⟪u₁, ρ g x₁.1⟫_ℝ * ⟪w₂, ρ g x₂.1⟫_ℝ) +
          b * a * (⟪w₁, ρ g x₁.1⟫_ℝ * ⟪u₂, ρ g x₂.1⟫_ℝ) +
          b ^ 2 * (⟪u₂, ρ g x₂.1⟫_ℝ * ⟪w₂, ρ g x₂.1⟫_ℝ) := fun g ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hm₁ : (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪u₁, ρ g x₁.1⟫_ℝ * ⟪w₁, ρ g x₁.1⟫_ℝ =
        (Module.finrank ℝ W₁ : ℝ)⁻¹ * ⟪u₁, w₁⟫_ℝ :=
      ((isOrbitTwoDesign_iff_inner _ _).mp hx₁_des).2 ⟨u₁, hu₁⟩ ⟨w₁, hw₁⟩
    have hm₂ : (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪u₂, ρ g x₂.1⟫_ℝ * ⟪w₂, ρ g x₂.1⟫_ℝ =
        (Module.finrank ℝ W₂ : ℝ)⁻¹ * ⟪u₂, w₂⟫_ℝ :=
      ((isOrbitTwoDesign_iff_inner _ _).mp hx₂_des).2 ⟨u₂, hu₂⟩ ⟨w₂, hw₂⟩
    rw [hprod_sum, hm₁, hm₂,
      average_inner_mul_inner_eq_zero_of_disjointSubreps ρ hρ hdisj x₁.2 x₂.2 hu₁ hw₂,
      average_inner_mul_inner_eq_zero_of_disjointSubreps ρ hρ hdisj x₁.2 x₂.2 hw₁ hu₂,
      ha_sq, hb_sq]
    have huw : ⟪u₁ + u₂, w₁ + w₂⟫_ℝ = ⟪u₁, w₁⟫_ℝ + ⟪u₂, w₂⟫_ℝ := by
      rw [inner_add_left, inner_add_right, inner_add_right, horth u₁ hu₁ w₂ hw₂,
        real_inner_comm w₁ u₂, horth w₁ hw₁ u₂ hu₂]
      ring
    rw [huw]
    change (Module.finrank ℝ W₁ : ℝ) / (Module.finrank ℝ V : ℝ) *
        ((Module.finrank ℝ W₁ : ℝ)⁻¹ * ⟪u₁, w₁⟫_ℝ) + _ + _ +
      (Module.finrank ℝ W₂ : ℝ) / (Module.finrank ℝ V : ℝ) *
        ((Module.finrank ℝ W₂ : ℝ)⁻¹ * ⟪u₂, w₂⟫_ℝ) = _
    field_simp [hdim₁_ne, hdim₂_ne, hdimV_ne]
    ring

private lemma orthogonalProjectionOnto_comm
    (ρ : Representation ℝ G V) (hρ : IsOrthogonalRep ρ)
    (W : Submodule ℝ V) (hW : IsInvariantSubspace ρ W) (g : G) (v : V) :
    W.orthogonalProjectionOnto (ρ g v) = subrep ρ W hW g (W.orthogonalProjectionOnto v) := by
  apply Subtype.ext
  rw [Submodule.coe_orthogonalProjectionOnto_apply, coe_subrep_apply,
    Submodule.coe_orthogonalProjectionOnto_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hW g (W.orthogonalProjectionOnto v)) fun u hu ↦ ?_
  rw [← map_sub, ← ρ.self_inv_apply g u, hρ g (v - W.starProjection v) (ρ g⁻¹ u)]
  exact W.starProjection_inner_eq_zero v (ρ g⁻¹ u) (hW g⁻¹ ⟨u, hu⟩)

private lemma inner_orthogonalProjectionOnto (W : Submodule ℝ V) (u : W) (v : V) :
    ⟪u, W.orthogonalProjectionOnto v⟫_ℝ = ⟪(u : V), v⟫_ℝ := by
  change ⟪(u : V), W.starProjection v⟫_ℝ = ⟪(u : V), v⟫_ℝ
  have h0 := W.starProjection_inner_eq_zero v u.1 u.2
  rw [inner_sub_left] at h0
  rw [real_inner_comm (u : V) (W.starProjection v), real_inner_comm (u : V) v] at *
  linarith

/-- Squared norm of the orthogonal projection of a spherical 2-design orbit generator onto a
`G`-invariant subspace `W`. -/
theorem norm_sq_orthogonalProjection_of_isOrbitTwoDesign [Fintype G]
    (ρ : Representation ℝ G V) (hρ : IsOrthogonalRep ρ)
    (W : Submodule ℝ V) (hW : IsInvariantSubspace ρ W)
    {v : V} (hv : ‖v‖ = 1) (hdes : IsOrbitTwoDesign ρ v) :
    ‖(W.orthogonalProjectionOnto v : V)‖ ^ 2 =
      (Module.finrank ℝ W : ℝ) / (Module.finrank ℝ V : ℝ) := by
  have hntV : Nontrivial V := ⟨⟨v, 0, fun h ↦ by simp [h] at hv⟩⟩
  have hdimV_ne : (Module.finrank ℝ V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := V)).ne'
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let w : W := W.orthogonalProjectionOnto v
  let bW : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
  have hparseval : ∀ g : G, ∑ i, ⟪bW i, subrep ρ W hW g w⟫_ℝ ^ 2 = ‖(w : V)‖ ^ 2 := fun g ↦ by
    have hnorm_g : ‖subrep ρ W hW g w‖ ^ 2 = ‖(w : V)‖ ^ 2 :=
      congrArg (· ^ 2) ((hρ.subrep W hW).norm_apply g w)
    rw [← hnorm_g, ← real_inner_self_eq_norm_sq]
    have hrep := bW.sum_repr' (subrep ρ W hW g w)
    have hinner_rep : ⟪subrep ρ W hW g w, subrep ρ W hW g w⟫_ℝ =
        ⟪∑ i, ⟪bW i, subrep ρ W hW g w⟫_ℝ • bW i, subrep ρ W hW g w⟫_ℝ := by
      nth_rw 1 [← hrep]
    rw [hinner_rep, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, sq]
  have hsum_eq : (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ∑ i, ⟪bW i, subrep ρ W hW g w⟫_ℝ ^ 2 = ‖(w : V)‖ ^ 2 := by
    simp_rw [hparseval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  have hswap : (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ∑ i, ⟪bW i, subrep ρ W hW g w⟫_ℝ ^ 2 =
      ∑ i, (Fintype.card G : ℝ)⁻¹ *
        ∑ g : G, ⟪(bW i : V), ρ g v⟫_ℝ * ⟪(bW i : V), ρ g v⟫_ℝ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [(orthogonalProjectionOnto_comm ρ hρ W hW g v).symm, inner_orthogonalProjectionOnto, sq]
  have hmom := ((isOrbitTwoDesign_iff_inner ρ v).mp hdes).2
  rw [← hsum_eq, hswap]
  have hterm : ∀ i : Fin (Module.finrank ℝ W),
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪(bW i : V), ρ g v⟫_ℝ * ⟪(bW i : V), ρ g v⟫_ℝ =
        (Module.finrank ℝ V : ℝ)⁻¹ := fun i ↦ by
    have h1 : ‖(bW i : V)‖ = 1 := bW.orthonormal.1 i
    rw [hmom (bW i : V) (bW i : V), real_inner_self_eq_norm_sq, h1, one_pow, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_eq_mul_inv]

/-- The orthogonal projection of a spherical 2-design orbit generator onto any nontrivial
`G`-invariant subspace is nonzero. -/
theorem orthogonalProjection_ne_zero_of_isOrbitTwoDesign [Fintype G]
    (ρ : Representation ℝ G V) (hρ : IsOrthogonalRep ρ)
    (W : Submodule ℝ V) [Nontrivial W] (hW : IsInvariantSubspace ρ W)
    {v : V} (hv : ‖v‖ = 1) (hdes : IsOrbitTwoDesign ρ v) :
    W.orthogonalProjectionOnto v ≠ 0 := by
  intro hw0
  have hntV : Nontrivial V := ⟨⟨v, 0, fun h ↦ by simp [h] at hv⟩⟩
  have hsq := norm_sq_orthogonalProjection_of_isOrbitTwoDesign ρ hρ W hW hv hdes
  rw [hw0] at hsq
  simp only [Submodule.coe_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hsq
  have hpos : (0 : ℝ) < (Module.finrank ℝ W : ℝ) / (Module.finrank ℝ V : ℝ) :=
    div_pos (Nat.cast_pos.mpr Module.finrank_pos) (Nat.cast_pos.mpr Module.finrank_pos)
  linarith

/-- Whenever the orthogonal projection `w` of a spherical 2-design orbit generator onto a
`G`-invariant subspace `W` is nonzero, `‖w‖⁻¹ • w` is a unit vector whose `G`-orbit is a
spherical 2-design in `W`. -/
theorem isOrbitTwoDesign_orthogonalProjection [Fintype G]
    (ρ : Representation ℝ G V) (hρ : IsOrthogonalRep ρ)
    (W : Submodule ℝ V) (hW : IsInvariantSubspace ρ W)
    {v : V} (hv : ‖v‖ = 1) (hdes : IsOrbitTwoDesign ρ v)
    (hw : W.orthogonalProjectionOnto v ≠ 0) :
    let w := W.orthogonalProjectionOnto v
    ‖‖(w : V)‖⁻¹ • w‖ = 1 ∧ IsOrbitTwoDesign (subrep ρ W hW) (‖(w : V)‖⁻¹ • w) := by
  intro w
  have hnorm_pos : 0 < ‖(w : V)‖ := norm_pos_iff.mpr fun h ↦ hw (Subtype.ext h)
  have hntW : Nontrivial W := ⟨⟨w, 0, hw⟩⟩
  have hdimW_ne : (Module.finrank ℝ W : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := W)).ne'
  have hntV : Nontrivial V := ⟨⟨v, 0, fun h ↦ by simp [h] at hv⟩⟩
  have hdimV_ne : (Module.finrank ℝ V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := V)).ne'
  have hw_val : ‖w‖ = ‖(w : V)‖ := rfl
  have hnorm1 : ‖‖(w : V)‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos), hw_val,
      inv_mul_cancel₀ hnorm_pos.ne']
  refine ⟨hnorm1, ?_⟩
  rw [isOrbitTwoDesign_iff_inner]
  refine ⟨?_, fun u₁ u₂ ↦ ?_⟩
  · have hsum_w : ∑ g : G, subrep ρ W hW g w = 0 := by
      have hcomm : ∑ g : G, subrep ρ W hW g w = W.orthogonalProjectionOnto (∑ g : G, ρ g v) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun g _ ↦ (orthogonalProjectionOnto_comm ρ hρ W hW g v).symm
      rw [hcomm, (isOrbitOneDesign_iff ρ v).mp hdes.1, map_zero]
    simp_rw [map_smul, ← Finset.smul_sum, hsum_w, smul_zero]
  · have hsq := norm_sq_orthogonalProjection_of_isOrbitTwoDesign ρ hρ W hW hv hdes
    have hmom := ((isOrbitTwoDesign_iff_inner ρ v).mp hdes).2 u₁.1 u₂.1
    have hterm : ∀ g : G,
        ⟪u₁, subrep ρ W hW g (‖(w : V)‖⁻¹ • w)⟫_ℝ * ⟪u₂, subrep ρ W hW g (‖(w : V)‖⁻¹ • w)⟫_ℝ =
          (‖(w : V)‖ ^ 2)⁻¹ * (⟪u₁.1, ρ g v⟫_ℝ * ⟪u₂.1, ρ g v⟫_ℝ) := fun g ↦ by
      rw [map_smul, inner_smul_right, inner_smul_right,
        ← orthogonalProjectionOnto_comm ρ hρ W hW g v, inner_orthogonalProjectionOnto,
        inner_orthogonalProjectionOnto]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hrearr : (Fintype.card G : ℝ)⁻¹ *
        ((‖(w : V)‖ ^ 2)⁻¹ * ∑ g : G, ⟪u₁.1, ρ g v⟫_ℝ * ⟪u₂.1, ρ g v⟫_ℝ) =
        (‖(w : V)‖ ^ 2)⁻¹ *
          ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪u₁.1, ρ g v⟫_ℝ * ⟪u₂.1, ρ g v⟫_ℝ) := by
      ring
    rw [hrearr, hmom, hsq, Submodule.coe_inner]
    field_simp [hdimW_ne, hdimV_ne]

private lemma sum_starProjection_eq_self {ι : Type*} [Fintype ι] (W : ι → Submodule ℝ V)
    (horth : ∀ i j : ι, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, ⟪x, y⟫_ℝ = 0)
    (hsup : iSup W = ⊤) (u : V) :
    ∑ i : ι, (W i).starProjection u = u := by
  classical
  symm
  rw [← sub_eq_zero]
  have horth_all : ∀ j : ι, ∀ y ∈ W j, ⟪u - ∑ i : ι, (W i).starProjection u, y⟫_ℝ = 0 := by
    intro j y hy
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_add_eq_sub_sub, inner_sub_left,
      (W j).starProjection_inner_eq_zero u y hy, zero_sub, neg_eq_zero, sum_inner]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact horth i j (Finset.ne_of_mem_erase hi) _ ((W i).starProjection_apply_mem u) y hy
  have hmem_inf : u - ∑ i : ι, (W i).starProjection u ∈ ⨅ j : ι, (W j)ᗮ := by
    rw [Submodule.mem_iInf]
    intro j y hy
    rw [real_inner_comm]
    exact horth_all j y hy
  have hinf_bot : (⨅ j : ι, (W j)ᗮ) = ⊥ := by
    ext x
    simp only [Submodule.mem_iInf, Submodule.mem_orthogonal, Submodule.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx j y _ ↦ by subst hx; exact inner_zero_right y⟩
    have htop : x ∈ (⊤ : Submodule ℝ V)ᗮ := by
      rw [← hsup, Submodule.mem_orthogonal]
      intro y hy
      induction hy using Submodule.iSup_induction' with
      | mem i z hz => exact hx i z hz
      | zero => exact inner_zero_left (𝕜 := ℝ) x
      | add z₁ z₂ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
    rw [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at htop
    exact htop
  rwa [hinf_bot, Submodule.mem_bot] at hmem_inf

/-- Additivity of `Module.finrank` over pairwise orthogonal subspaces spanning `V`. -/
theorem finrank_eq_sum_finrank_of_orthogonal {ι : Type*} [Fintype ι]
    (W : ι → Submodule ℝ V)
    (horth : ∀ i j : ι, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, ⟪x, y⟫_ℝ = 0)
    (hsup : iSup W = ⊤) :
    Module.finrank ℝ V = ∑ i : ι, Module.finrank ℝ (W i) := by
  classical
  let e : V ≃ₗ[ℝ] (Π i : ι, W i) :=
    { toFun := fun u i ↦ (W i).orthogonalProjectionOnto u
      invFun := fun y ↦ ∑ i : ι, (y i : V)
      left_inv := fun u ↦ by
        simp only [Submodule.coe_orthogonalProjectionOnto_apply]
        exact sum_starProjection_eq_self W horth hsup u
      right_inv := fun y ↦ by
        ext i
        dsimp only
        rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
        have hzero : ∑ j ∈ Finset.univ.erase i, (W i).orthogonalProjectionOnto (y j : V) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          refine Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal fun z hz ↦ ?_
          exact horth i j (Finset.ne_of_mem_erase hj).symm z hz (y j).1 (y j).2
        rw [hzero, add_zero]
      map_add' := fun u₁ u₂ ↦ by ext i; simp
      map_smul' := fun r u ↦ by ext i; simp }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]

/-- Dimension-weighted combination of spherical 2-design orbit generators across pairwise
orthogonal, disjoint `G`-invariant subspaces spanning `V` yields a spherical 2-design orbit. -/
theorem dimensionWeightedSum_isOrbitTwoDesign {ι : Type*} [Fintype ι] [Nonempty ι]
    [Fintype G] (ρ : Representation ℝ G V) (hρ : IsOrthogonalRep ρ)
    (W : ι → Submodule ℝ V) (hnt : ∀ i : ι, Nontrivial (W i))
    (hinv : ∀ i : ι, IsInvariantSubspace ρ (W i))
    (horth : ∀ i j : ι, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, ⟪x, y⟫_ℝ = 0)
    (hsup : iSup W = ⊤)
    (hdisj : ∀ i j : ι, i ≠ j → DisjointSubreps ρ (W i) (W j) (hinv i) (hinv j))
    (x : ∀ i : ι, { x : W i // ‖x‖ = 1 ∧ IsOrbitTwoDesign (subrep ρ (W i) (hinv i)) x }) :
    let v := ∑ i : ι,
      Real.sqrt ((Module.finrank ℝ (W i) : ℝ) / (Module.finrank ℝ V : ℝ)) • (x i).1.1
    ‖v‖ = 1 ∧ IsOrbitTwoDesign ρ v := by
  intro v
  have hdim_sum : Module.finrank ℝ V = ∑ i : ι, Module.finrank ℝ (W i) :=
    finrank_eq_sum_finrank_of_orthogonal W horth hsup
  have hdimW_pos : ∀ i : ι, 0 < Module.finrank ℝ (W i) := fun i ↦ by
    have : Nontrivial (W i) := hnt i
    exact Module.finrank_pos
  have hdimV_pos : 0 < Module.finrank ℝ V := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    rw [hdim_sum]
    exact Finset.sum_pos (fun i _ ↦ hdimW_pos i) ⟨i₀, Finset.mem_univ i₀⟩
  have hdimV_ne : (Module.finrank ℝ V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdimV_pos.ne'
  let a : ι → ℝ := fun i ↦ Real.sqrt ((Module.finrank ℝ (W i) : ℝ) / (Module.finrank ℝ V : ℝ))
  have ha_sq : ∀ i : ι, a i ^ 2 = (Module.finrank ℝ (W i) : ℝ) / (Module.finrank ℝ V : ℝ) :=
    fun i ↦ Real.sq_sqrt (by positivity)
  have hnorm_sq : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [v]
    rw [sum_inner]
    have hdiag : ∀ i : ι, ⟪a i • (x i).1.1, ∑ j : ι, a j • (x j).1.1⟫_ℝ = a i ^ 2 := fun i ↦ by
      classical
      rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hoff : ∑ j ∈ Finset.univ.erase i, ⟪a i • (x i).1.1, a j • (x j).1.1⟫_ℝ = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [inner_smul_left, inner_smul_right,
          horth i j (Finset.ne_of_mem_erase hj).symm _ (x i).1.2 _ (x j).1.2]
        simp
      have hxi_val : ‖((x i).1 : V)‖ = 1 := (x i).2.1
      rw [hoff, add_zero, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hxi_val]
      ring
    have hdiag' : ∀ i : ι,
        ⟪a i • (x i).1.1, ∑ j : ι, a j • (x j).1.1⟫_ℝ =
          (Module.finrank ℝ (W i) : ℝ) / (Module.finrank ℝ V : ℝ) :=
      fun i ↦ (hdiag i).trans (ha_sq i)
    have hsum_eq : ∑ i : ι, ⟪a i • (x i).1.1, ∑ j : ι, a j • (x j).1.1⟫_ℝ =
        ∑ i : ι, (Module.finrank ℝ (W i) : ℝ) / (Module.finrank ℝ V : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ hdiag' i
    rw [hsum_eq, ← Finset.sum_div, ← Nat.cast_sum, ← hdim_sum, div_self hdimV_ne]
  have hnorm1 : ‖v‖ = 1 := (sq_eq_one_iff.mp hnorm_sq).resolve_right (by linarith [norm_nonneg v])
  refine ⟨hnorm1, ?_⟩
  rw [isOrbitTwoDesign_iff_inner]
  refine ⟨?_, fun u w ↦ ?_⟩
  · dsimp only [v]
    simp_rw [map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.smul_sum]
    have hs : ∑ g : G, ρ g (x i).1.1 = 0 := by
      simpa using congrArg Subtype.val ((isOrbitOneDesign_iff _ _).mp (x i).2.2.1)
    rw [hs, smul_zero]
  · have hu_sum := sum_starProjection_eq_self W horth hsup u
    have hw_sum := sum_starProjection_eq_self W horth hsup w
    have hinner_proj : ∀ (z : V) (i : ι) (g : G),
        ⟪z, ρ g (x i).1.1⟫_ℝ = ⟪(W i).starProjection z, ρ g (x i).1.1⟫_ℝ := fun z i g ↦ by
      classical
      conv_lhs => rw [← sum_starProjection_eq_self W horth hsup z]
      rw [sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hoff : ∑ j ∈ Finset.univ.erase i, ⟪(W j).starProjection z, ρ g (x i).1.1⟫_ℝ = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        exact horth j i (Finset.ne_of_mem_erase hj) _ ((W j).starProjection_apply_mem z)
          _ (hinv i g (x i).1)
      rw [hoff, add_zero]
    have hexp : ∀ g : G,
        ⟪u, ρ g v⟫_ℝ * ⟪w, ρ g v⟫_ℝ =
          ∑ i : ι, ∑ j : ι, a i * a j *
            (⟪(W i).starProjection u, ρ g (x i).1.1⟫_ℝ *
              ⟪(W j).starProjection w, ρ g (x j).1.1⟫_ℝ) := fun g ↦ by
      dsimp only [v]
      simp_rw [map_sum, map_smul, inner_sum, inner_smul_right, hinner_proj u _ g,
        hinner_proj w _ g, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.mul_sum]
    have houter : ∀ i : ι,
        (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ∑ j : ι,
          a i * a j *
            (⟪(W i).starProjection u, ρ g (x i).1.1⟫_ℝ *
              ⟪(W j).starProjection w, ρ g (x j).1.1⟫_ℝ) =
          (Module.finrank ℝ V : ℝ)⁻¹ * ⟪(W i).starProjection u, (W i).starProjection w⟫_ℝ := by
      intro i
      classical
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hoff : ∑ j ∈ Finset.univ.erase i, (Fintype.card G : ℝ)⁻¹ *
          ∑ g : G, a i * a j *
            (⟪(W i).starProjection u, ρ g (x i).1.1⟫_ℝ *
              ⟪(W j).starProjection w, ρ g (x j).1.1⟫_ℝ) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hpull : (Fintype.card G : ℝ)⁻¹ *
            ∑ g : G, a i * a j *
              (⟪(W i).starProjection u, ρ g (x i).1.1⟫_ℝ *
                ⟪(W j).starProjection w, ρ g (x j).1.1⟫_ℝ) =
            a i * a j * ((Fintype.card G : ℝ)⁻¹ *
              ∑ g : G, ⟪(W i).starProjection u, ρ g (x i).1.1⟫_ℝ *
                ⟪(W j).starProjection w, ρ g (x j).1.1⟫_ℝ) := by
          rw [← Finset.mul_sum]; ring
        rw [hpull, average_inner_mul_inner_eq_zero_of_disjointSubreps ρ hρ
          (hdisj i j (Finset.ne_of_mem_erase hj).symm)
          (x i).1.2 (x j).1.2 ((W i).starProjection_apply_mem u)
          ((W j).starProjection_apply_mem w), mul_zero]
      rw [hoff, add_zero]
      have hpull : (Fintype.card G : ℝ)⁻¹ *
          ∑ g : G, a i * a i *
            (⟪(W i).starProjection u, ρ g (x i).1.1⟫_ℝ *
              ⟪(W i).starProjection w, ρ g (x i).1.1⟫_ℝ) =
          a i ^ 2 * ((Fintype.card G : ℝ)⁻¹ *
            ∑ g : G, ⟪(W i).starProjection u, ρ g (x i).1.1⟫_ℝ *
              ⟪(W i).starProjection w, ρ g (x i).1.1⟫_ℝ) := by
        rw [← Finset.mul_sum]; ring
      have hmom_i := ((isOrbitTwoDesign_iff_inner _ _).mp (x i).2.2).2
        ((W i).orthogonalProjectionOnto u) ((W i).orthogonalProjectionOnto w)
      have hdimWi_ne : (Module.finrank ℝ (W i) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (hdimW_pos i).ne'
      rw [hpull]
      change a i ^ 2 * ((Fintype.card G : ℝ)⁻¹ *
        ∑ g : G, ⟪((W i).orthogonalProjectionOnto u : W i),
          subrep ρ (W i) (hinv i) g (x i).1⟫_ℝ *
          ⟪((W i).orthogonalProjectionOnto w : W i),
            subrep ρ (W i) (hinv i) g (x i).1⟫_ℝ) = _
      rw [hmom_i, ha_sq i, Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.coe_orthogonalProjectionOnto_apply]
      field_simp [hdimWi_ne, hdimV_ne]
    simp_rw [houter, ← Finset.mul_sum]
    congr 1
    conv_rhs => rw [← hu_sum, ← hw_sum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    classical
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hoff : ∑ j ∈ Finset.univ.erase i,
        ⟪(W i).starProjection u, (W j).starProjection w⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exact horth i j (Finset.ne_of_mem_erase hj).symm _ ((W i).starProjection_apply_mem u)
        _ ((W j).starProjection_apply_mem w)
    rw [hoff, add_zero]

/-- Explicit bijection between unit spherical 2-design orbit generators in `V` and tuples of
unit spherical 2-design orbit generators in pairwise orthogonal, disjoint `G`-invariant subspaces
spanning `V`. -/
def orthogonalDecompositionTwoDesignEquiv {ι : Type*} [Fintype ι] [Nonempty ι] [Fintype G]
    (ρ : Representation ℝ G V) (hρ : IsOrthogonalRep ρ)
    (W : ι → Submodule ℝ V)
    (hnt : ∀ i : ι, Nontrivial (W i))
    (hinv : ∀ i : ι, IsInvariantSubspace ρ (W i))
    (horth : ∀ i j : ι, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, ⟪x, y⟫_ℝ = 0)
    (hsup : iSup W = ⊤)
    (hdisj : ∀ i j : ι, i ≠ j → DisjointSubreps ρ (W i) (W j) (hinv i) (hinv j)) :
    { v : V // ‖v‖ = 1 ∧ IsOrbitTwoDesign ρ v } ≃
      (∀ i : ι, { x : W i // ‖x‖ = 1 ∧ IsOrbitTwoDesign (subrep ρ (W i) (hinv i)) x }) :=
  have hdim_sum : Module.finrank ℝ V = ∑ i : ι, Module.finrank ℝ (W i) :=
    finrank_eq_sum_finrank_of_orthogonal W horth hsup
  have hdimW_pos : ∀ i : ι, 0 < Module.finrank ℝ (W i) := fun i ↦ by
    have : Nontrivial (W i) := hnt i
    exact Module.finrank_pos
  have hdimV_pos : 0 < Module.finrank ℝ V := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    rw [hdim_sum]
    exact Finset.sum_pos (fun i _ ↦ hdimW_pos i) ⟨i₀, Finset.mem_univ i₀⟩
  let a : ι → ℝ := fun i ↦ Real.sqrt ((Module.finrank ℝ (W i) : ℝ) / (Module.finrank ℝ V : ℝ))
  have ha_pos : ∀ i : ι, 0 < a i := fun i ↦
    Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (hdimW_pos i)) (Nat.cast_pos.mpr hdimV_pos))
  { toFun := fun v i ↦
      have : Nontrivial (W i) := hnt i
      have hw_ne : (W i).orthogonalProjectionOnto v.1 ≠ 0 :=
        orthogonalProjection_ne_zero_of_isOrbitTwoDesign ρ hρ (W i) (hinv i) v.2.1 v.2.2
      ⟨‖((W i).orthogonalProjectionOnto v.1 : V)‖⁻¹ • (W i).orthogonalProjectionOnto v.1,
        isOrbitTwoDesign_orthogonalProjection ρ hρ (W i) (hinv i) v.2.1 v.2.2 hw_ne⟩
    invFun := fun x ↦
      ⟨∑ i : ι, a i • (x i).1.1,
        dimensionWeightedSum_isOrbitTwoDesign ρ hρ W hnt hinv horth hsup hdisj x⟩
    left_inv := fun v ↦ by
      apply Subtype.ext
      dsimp only
      have hterm : ∀ i : ι,
          a i • (‖((W i).orthogonalProjectionOnto v.1 : V)‖⁻¹ •
            ((W i).orthogonalProjectionOnto v.1 : V)) = (W i).starProjection v.1 := fun i ↦ by
        have : Nontrivial (W i) := hnt i
        have hw_ne : (W i).orthogonalProjectionOnto v.1 ≠ 0 :=
          orthogonalProjection_ne_zero_of_isOrbitTwoDesign ρ hρ (W i) (hinv i) v.2.1 v.2.2
        have hnorm_pos : 0 < ‖((W i).orthogonalProjectionOnto v.1 : V)‖ :=
          norm_pos_iff.mpr fun h ↦ hw_ne (Subtype.ext h)
        have hsq := norm_sq_orthogonalProjection_of_isOrbitTwoDesign ρ hρ (W i) (hinv i)
          v.2.1 v.2.2
        have ha_eq : a i = ‖((W i).orthogonalProjectionOnto v.1 : V)‖ := by
          dsimp only [a]; rw [← hsq, Real.sqrt_sq hnorm_pos.le]
        rw [ha_eq, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul,
          Submodule.coe_orthogonalProjectionOnto_apply]
      calc ∑ i : ι, a i • (‖((W i).orthogonalProjectionOnto v.1 : V)‖⁻¹ •
            ((W i).orthogonalProjectionOnto v.1 : V))
          = ∑ i : ι, (W i).starProjection v.1 := Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = v.1 := sum_starProjection_eq_self W horth hsup v.1
    right_inv := fun x ↦ by
      classical
      ext i
      dsimp only
      have hproj : (W i).orthogonalProjectionOnto (∑ j : ι, a j • (x j).1.1) = a i • (x i).1 := by
        rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hoff : ∑ j ∈ Finset.univ.erase i,
            (W i).orthogonalProjectionOnto (a j • (x j).1.1) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [map_smul]
          have hmem : (x j).1.1 ∈ (W i)ᗮ := fun z hz ↦
            horth i j (Finset.ne_of_mem_erase hj).symm z hz _ (x j).1.2
          rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hmem, smul_zero]
        rw [hoff, add_zero, map_smul]
        change a i • (W i).orthogonalProjectionOnto ((x i).1 : V) = a i • (x i).1
        rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      have hxi_val : ‖((x i).1 : V)‖ = 1 := (x i).2.1
      have hnorm_proj :
          ‖((W i).orthogonalProjectionOnto (∑ j : ι, a j • (x j).1.1) : V)‖ = a i := by
        rw [hproj, Submodule.coe_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (ha_pos i),
          hxi_val, mul_one]
      rw [hnorm_proj, hproj, smul_smul, inv_mul_cancel₀ (ha_pos i).ne', one_smul] }

theorem orthogonalDecompositionTwoDesignEquiv_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    [Fintype G] (ρ : Representation ℝ G V) (hρ : IsOrthogonalRep ρ)
    (W : ι → Submodule ℝ V)
    (hnt : ∀ i : ι, Nontrivial (W i))
    (hinv : ∀ i : ι, IsInvariantSubspace ρ (W i))
    (horth : ∀ i j : ι, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, ⟪x, y⟫_ℝ = 0)
    (hsup : iSup W = ⊤)
    (hdisj : ∀ i j : ι, i ≠ j → DisjointSubreps ρ (W i) (W j) (hinv i) (hinv j))
    (v : { v : V // ‖v‖ = 1 ∧ IsOrbitTwoDesign ρ v }) (i : ι) :
    (orthogonalDecompositionTwoDesignEquiv ρ hρ W hnt hinv horth hsup hdisj v i : W i) =
      ‖((W i).orthogonalProjectionOnto v.1 : V)‖⁻¹ • (W i).orthogonalProjectionOnto v.1 :=
  rfl

theorem orthogonalDecompositionTwoDesignEquiv_symm_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    [Fintype G] (ρ : Representation ℝ G V) (hρ : IsOrthogonalRep ρ)
    (W : ι → Submodule ℝ V)
    (hnt : ∀ i : ι, Nontrivial (W i))
    (hinv : ∀ i : ι, IsInvariantSubspace ρ (W i))
    (horth : ∀ i j : ι, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, ⟪x, y⟫_ℝ = 0)
    (hsup : iSup W = ⊤)
    (hdisj : ∀ i j : ι, i ≠ j → DisjointSubreps ρ (W i) (W j) (hinv i) (hinv j))
    (x : ∀ i : ι, { x : W i // ‖x‖ = 1 ∧ IsOrbitTwoDesign (subrep ρ (W i) (hinv i)) x }) :
    ((orthogonalDecompositionTwoDesignEquiv ρ hρ W hnt hinv horth hsup hdisj).symm x : V) =
      ∑ i : ι, Real.sqrt ((Module.finrank ℝ (W i) : ℝ) / (Module.finrank ℝ V : ℝ)) • (x i).1.1 :=
  rfl

end OrthogonalDecomposition

end Papers.arxiv_2508_12580

end
