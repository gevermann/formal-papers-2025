module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peigen Cao, "Modules determined by their
   Newton polytopes", arXiv:2501.07310, https://arxiv.org/abs/2501.07310, DOI:
   https://doi.org/10.1016/j.jpaa.2026.108310. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.TauTilting.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Newton Polytopes of Finite-Length Modules

This module defines the real-embedded dimension vector `dimVectorReal`, the set of quotient
dimension vectors `quotientDimVectors`, the Newton polytope `newtonPolytope`, and the Euclidean
$\delta$-pairing `deltaPairing` inside `namespace Papers.arxiv_2501_07310` for finite-length left
modules over an arbitrary associative ring $\Lambda$ (in particular, for finite-dimensional
modules over a $k$-algebra $\Lambda$ or right modules over a $k$-algebra $A$ via
$\Lambda = A^{\mathrm{op}}$).

## Main declarations

* `Papers.arxiv_2501_07310.dimVectorReal`: real-valued dimension vector in
  `EuclideanSpace ℝ (Fin n)`, with `_def`, `_apply`, `_of_iso`, `_zero`, `_add_of_shortExact`,
  `_le_of_epi`, and `_nonneg`.
* `Papers.arxiv_2501_07310.quotientDimVectors`, `Papers.arxiv_2501_07310.newtonPolytope`:
  quotient dimension vectors and their convex hull in `EuclideanSpace ℝ (Fin n)`, with
  `quotientDimVectors_eq_submodule_quotient`, `zero_mem_quotientDimVectors`,
  `dimVectorReal_mem_quotientDimVectors`, `zero_mem_newtonPolytope`,
  `dimVectorReal_mem_newtonPolytope`, `dimVectorReal_mem_newtonPolytope_of_epi`,
  `convex_newtonPolytope`, `quotientDimVectors_of_iso`, and `newtonPolytope_of_iso`.
* `Papers.arxiv_2501_07310.mem_newtonPolytope_nonneg`,
  `Papers.arxiv_2501_07310.mem_newtonPolytope_le_dimVectorReal`,
  `Papers.arxiv_2501_07310.dimVector_eq_of_newtonPolytope_eq`: coordinate bounds and
  dimension-vector recovery.
* `Papers.arxiv_2501_07310.deltaPairing`, `Papers.arxiv_2501_07310.deltaPairing_eq_sum`,
  `Papers.arxiv_2501_07310.forall_inner_nonneg_newtonPolytope_iff`,
  `Papers.arxiv_2501_07310.forall_deltaPairing_nonneg_iff_of_newtonPolytope_eq`,
  `Papers.arxiv_2501_07310.weightedVec`, `Papers.arxiv_2501_07310.deltaPairing_weightedVec`,
  `Papers.arxiv_2501_07310.forall_weighted_pairing_nonneg_iff_of_newtonPolytope_eq`:
  inner-product and weighted $\delta$-pairing nonnegativity transfer across modules with equal
  Newton polytopes.

## Source correspondence

* `main.tex`:
  - Definition of Newton polytope (lines 214–216, 395): `quotientDimVectors`, `newtonPolytope`.
  - Dimension vector recovery from Newton polytope (line 222):
    `mem_newtonPolytope_le_dimVectorReal`, `dimVector_eq_of_newtonPolytope_eq`.
  - Inner product pairing $\delta(X)$ and nonnegativity transfer (line 378, proof of
    Theorem `\ref{thm:main}` (i)): `deltaPairing`, `forall_inner_nonneg_newtonPolytope_iff`,
    `forall_deltaPairing_nonneg_iff_of_newtonPolytope_eq`,
    `forall_weighted_pairing_nonneg_iff_of_newtonPolytope_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_07310

open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped ModuleCat ZeroObject

universe u

variable {Λ : Type u} [Ring Λ]

/-! ### 1. Real-Embedded Dimension Vectors -/

section DimVectorReal

/-- The real-embedded dimension vector of a finite-length left `Λ`-module `X` relative to a family
`S : Fin n → ModuleCat.{u} Λ`, viewed as a point of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def dimVectorReal {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) (X : ModuleCat.{u} Λ)
    [IsNoetherian Λ X] [IsArtinian Λ X] : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (dimVector S X i : ℝ))
lemma dimVectorReal_def {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) (X : ModuleCat.{u} Λ)
    [IsNoetherian Λ X] [IsArtinian Λ X] :
    dimVectorReal S X = (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (dimVector S X i : ℝ)) :=
  rfl
@[simp, grind =] lemma dimVectorReal_apply {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    (X : ModuleCat.{u} Λ) [IsNoetherian Λ X] [IsArtinian Λ X] (i : Fin n) :
    dimVectorReal S X i = (dimVector S X i : ℝ) := rfl

/-- Isomorphic finite-length modules have equal real-embedded dimension vectors. -/
theorem dimVectorReal_of_iso {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) {X Y : ModuleCat.{u} Λ}
    [IsNoetherian Λ X] [IsArtinian Λ X] [IsNoetherian Λ Y] [IsArtinian Λ Y] (e : X ≅ Y) :
    dimVectorReal S X = dimVectorReal S Y := by
  ext i; rw [dimVectorReal_apply, dimVectorReal_apply, dimVector_of_iso S e]

/-- The real-embedded dimension vector of the zero module is `0`. -/
@[simp, grind =] theorem dimVectorReal_zero {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    [IsNoetherian Λ (0 : ModuleCat.{u} Λ)] [IsArtinian Λ (0 : ModuleCat.{u} Λ)] :
    dimVectorReal S (0 : ModuleCat.{u} Λ) = 0 := by
  ext i; change dimVectorReal S (0 : ModuleCat.{u} Λ) i = 0
  rw [dimVectorReal_apply, dimVector_zero S]; simp

/-- Additivity of `dimVectorReal` along short exact sequences of finite-length modules. -/
theorem dimVectorReal_add_of_shortExact {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    {C : ShortComplex (ModuleCat.{u} Λ)} (hC : C.ShortExact)
    [IsNoetherian Λ C.X₁] [IsArtinian Λ C.X₁] [IsNoetherian Λ C.X₂] [IsArtinian Λ C.X₂]
    [IsNoetherian Λ C.X₃] [IsArtinian Λ C.X₃] :
    dimVectorReal S C.X₂ = dimVectorReal S C.X₁ + dimVectorReal S C.X₃ := by
  ext i; change dimVectorReal S C.X₂ i = dimVectorReal S C.X₁ i + dimVectorReal S C.X₃ i
  rw [dimVectorReal_apply, dimVectorReal_apply, dimVectorReal_apply,
    dimVector_add_of_shortExact S hC]; simp

/-- For an epimorphism `p : X ⟶ Y` between finite-length modules, `dimVectorReal S Y` is
coordinatewise bounded above by `dimVectorReal S X`. -/
theorem dimVectorReal_le_of_epi {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) {X Y : ModuleCat.{u} Λ}
    [IsNoetherian Λ X] [IsArtinian Λ X] [IsNoetherian Λ Y] [IsArtinian Λ Y]
    (p : X ⟶ Y) [Epi p] (i : Fin n) :
    dimVectorReal S Y i ≤ dimVectorReal S X i := by
  simp only [dimVectorReal_apply, Nat.cast_le]; exact dimVector_le_of_epi S p i

/-- Every coordinate of `dimVectorReal S X` is nonnegative. -/
theorem dimVectorReal_nonneg {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) (X : ModuleCat.{u} Λ)
    [IsNoetherian Λ X] [IsArtinian Λ X] (i : Fin n) : 0 ≤ dimVectorReal S X i := by
  simp only [dimVectorReal_apply]; exact Nat.cast_nonneg _

end DimVectorReal

/-! ### 2. Quotient Dimension Vectors and Newton Polytopes -/

section NewtonPolytope

/-- The set of real-embedded dimension vectors of all finite-length quotient modules of a
`Λ`-module `U` relative to `S : Fin n → ModuleCat.{u} Λ`. -/
def quotientDimVectors {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) (U : ModuleCat.{u} Λ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  { v | ∃ (X : ModuleCat.{u} Λ) (p : U ⟶ X), Epi p ∧
      ∃ (_ : IsNoetherian Λ X) (_ : IsArtinian Λ X), v = dimVectorReal S X }
lemma quotientDimVectors_def {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) (U : ModuleCat.{u} Λ) :
    quotientDimVectors S U =
      { v | ∃ (X : ModuleCat.{u} Λ) (p : U ⟶ X), Epi p ∧
          ∃ (_ : IsNoetherian Λ X) (_ : IsArtinian Λ X), v = dimVectorReal S X } := rfl
@[simp, grind =] lemma mem_quotientDimVectors_iff {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    (U : ModuleCat.{u} Λ) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ quotientDimVectors S U ↔
      ∃ (X : ModuleCat.{u} Λ) (p : U ⟶ X), Epi p ∧
        ∃ (_ : IsNoetherian Λ X) (_ : IsArtinian Λ X), v = dimVectorReal S X := Iff.rfl

/-- Membership in `quotientDimVectors S U` for an explicit finite-length quotient `p : U ⟶ X`. -/
lemma dimVectorReal_mem_quotientDimVectors_of_epi {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    {U X : ModuleCat.{u} Λ} [IsNoetherian Λ X] [IsArtinian Λ X] (p : U ⟶ X) [Epi p] :
    dimVectorReal S X ∈ quotientDimVectors S U :=
  ⟨X, p, inferInstance, inferInstance, inferInstance, rfl⟩

/-- `quotientDimVectors S U` coincides with the set of real-embedded dimension vectors of
submodule quotients `U ⧸ N` as `N` ranges over `Submodule Λ U`. -/
theorem quotientDimVectors_eq_submodule_quotient {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    (U : ModuleCat.{u} Λ) [IsNoetherian Λ U] [IsArtinian Λ U]
    (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ quotientDimVectors S U ↔
      ∃ N : Submodule Λ U, v = dimVectorReal S (ModuleCat.of Λ (U ⧸ N)) := by
  constructor
  · rintro ⟨X, p, hp, hXn, hXa, rfl⟩
    have hsurj : Function.Surjective p.hom := (ModuleCat.epi_iff_surjective p).mp hp
    exact ⟨LinearMap.ker p.hom,
      dimVectorReal_of_iso S (LinearMap.quotKerEquivOfSurjective p.hom hsurj).toModuleIso.symm⟩
  · rintro ⟨N, rfl⟩
    let p : U ⟶ ModuleCat.of Λ (U ⧸ N) := ModuleCat.ofHom N.mkQ
    have : Epi p := (ModuleCat.epi_iff_surjective p).mpr N.mkQ_surjective
    exact dimVectorReal_mem_quotientDimVectors_of_epi S p

/-- The zero vector belongs to `quotientDimVectors S U` (realized by the zero quotient). -/
theorem zero_mem_quotientDimVectors {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) (U : ModuleCat.{u} Λ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ quotientDimVectors S U := by
  have : Subsingleton (0 : ModuleCat.{u} Λ) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
  have : Epi (0 : U ⟶ (0 : ModuleCat.{u} Λ)) :=
    (ModuleCat.epi_iff_surjective _).mpr fun y ↦ ⟨0, Subsingleton.elim _ y⟩
  simpa only [dimVectorReal_zero S] using
    dimVectorReal_mem_quotientDimVectors_of_epi S (0 : U ⟶ (0 : ModuleCat.{u} Λ))

/-- `dimVectorReal S U` belongs to `quotientDimVectors S U` (realized by `𝟙 U`). -/
theorem dimVectorReal_mem_quotientDimVectors {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    (U : ModuleCat.{u} Λ) [IsNoetherian Λ U] [IsArtinian Λ U] :
    dimVectorReal S U ∈ quotientDimVectors S U :=
  dimVectorReal_mem_quotientDimVectors_of_epi S (𝟙 U)

/-- The **Newton polytope** of a left `Λ`-module `U` relative to `S : Fin n → ModuleCat.{u} Λ`:
the convex hull in `EuclideanSpace ℝ (Fin n)` of the dimension vectors of all finite-length
quotient modules of `U`. -/
def newtonPolytope {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) (U : ModuleCat.{u} Λ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (quotientDimVectors S U)
lemma newtonPolytope_def {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) (U : ModuleCat.{u} Λ) :
    newtonPolytope S U = convexHull ℝ (quotientDimVectors S U) := rfl

/-- The Newton polytope of `U` is convex. -/
theorem convex_newtonPolytope {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) (U : ModuleCat.{u} Λ) :
    Convex ℝ (newtonPolytope S U) :=
  convex_convexHull ℝ (quotientDimVectors S U)
/-- Every quotient dimension vector of `U` belongs to `newtonPolytope S U`. -/
theorem dimVectorReal_mem_newtonPolytope_of_epi {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    {U X : ModuleCat.{u} Λ} [IsNoetherian Λ X] [IsArtinian Λ X] (p : U ⟶ X) [Epi p] :
    dimVectorReal S X ∈ newtonPolytope S U :=
  subset_convexHull ℝ (quotientDimVectors S U) (dimVectorReal_mem_quotientDimVectors_of_epi S p)
/-- The dimension vector `dimVectorReal S U` belongs to `newtonPolytope S U`. -/
theorem dimVectorReal_mem_newtonPolytope {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    (U : ModuleCat.{u} Λ) [IsNoetherian Λ U] [IsArtinian Λ U] :
    dimVectorReal S U ∈ newtonPolytope S U :=
  subset_convexHull ℝ (quotientDimVectors S U) (dimVectorReal_mem_quotientDimVectors S U)
/-- The origin `0` belongs to `newtonPolytope S U`. -/
theorem zero_mem_newtonPolytope {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) (U : ModuleCat.{u} Λ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ newtonPolytope S U :=
  subset_convexHull ℝ (quotientDimVectors S U) (zero_mem_quotientDimVectors S U)

/-- Isomorphic modules have equal sets of quotient dimension vectors. -/
theorem quotientDimVectors_of_iso {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) {U V : ModuleCat.{u} Λ}
    (e : U ≅ V) : quotientDimVectors S U = quotientDimVectors S V := by
  ext v; simp only [mem_quotientDimVectors_iff]
  exact ⟨fun ⟨X, p, hp, hXn, hXa, h⟩ ↦ ⟨X, e.inv ≫ p, epi_comp e.inv p, hXn, hXa, h⟩,
    fun ⟨X, p, hp, hXn, hXa, h⟩ ↦ ⟨X, e.hom ≫ p, epi_comp e.hom p, hXn, hXa, h⟩⟩
/-- Isomorphic modules have the same Newton polytope. -/
theorem newtonPolytope_of_iso {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) {U V : ModuleCat.{u} Λ}
    (e : U ≅ V) : newtonPolytope S U = newtonPolytope S V := by
  rw [newtonPolytope_def, newtonPolytope_def, quotientDimVectors_of_iso S e]

end NewtonPolytope

/-! ### 3. Coordinate Bounds and Dimension-Vector Recovery -/

section DimVectorRecovery

/-- Every point `v` of `newtonPolytope S U` has nonnegative coordinates. -/
theorem mem_newtonPolytope_nonneg {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) {U : ModuleCat.{u} Λ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ newtonPolytope S U) (i : Fin n) : 0 ≤ v i :=
  convexHull_min
    (by rintro _ ⟨X, _, _, _, _, rfl⟩; exact dimVectorReal_nonneg S X i)
    (convex_halfSpace_ge (EuclideanSpace.projₗ (𝕜 := ℝ) i).isLinear (0 : ℝ)) hv

/-- Every point `v` of `newtonPolytope S U` satisfies `v i ≤ (dimVector S U i : ℝ)` for every
coordinate `i : Fin n`. -/
theorem mem_newtonPolytope_le_dimVectorReal {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    {U : ModuleCat.{u} Λ} [IsNoetherian Λ U] [IsArtinian Λ U] {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ newtonPolytope S U) (i : Fin n) : v i ≤ (dimVector S U i : ℝ) :=
  convexHull_min
    (by rintro _ ⟨X, p, hp, hXn, hXa, rfl⟩; exact dimVectorReal_le_of_epi S p i)
    (convex_halfSpace_le (EuclideanSpace.projₗ (𝕜 := ℝ) i).isLinear (dimVector S U i : ℝ)) hv

/-- Two finite-length `Λ`-modules with the same Newton polytope have the same dimension vector. -/
theorem dimVector_eq_of_newtonPolytope_eq {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    {U V : ModuleCat.{u} Λ} [IsNoetherian Λ U] [IsArtinian Λ U]
    [IsNoetherian Λ V] [IsArtinian Λ V]
    (hN : newtonPolytope S U = newtonPolytope S V) :
    dimVector S U = dimVector S V := by
  funext i
  have hUV : (dimVector S U i : ℝ) ≤ (dimVector S V i : ℝ) := by
    rw [← dimVectorReal_apply S U i]
    exact mem_newtonPolytope_le_dimVectorReal S (hN ▸ dimVectorReal_mem_newtonPolytope S U) i
  have hVU : (dimVector S V i : ℝ) ≤ (dimVector S U i : ℝ) := by
    rw [← dimVectorReal_apply S V i]
    exact mem_newtonPolytope_le_dimVectorReal S (hN.symm ▸ dimVectorReal_mem_newtonPolytope S V) i
  exact le_antisymm (Nat.cast_le.mp hUV) (Nat.cast_le.mp hVU)

end DimVectorRecovery

/-! ### 4. Inner-Product and Weighted $\delta$-Pairing Transfer -/

section DeltaPairing

/-- The Euclidean inner-product pairing `δ(X) = ⟪δ, dimVectorReal S X⟫_ℝ` between a stability
vector `δ : EuclideanSpace ℝ (Fin n)` and a finite-length module `X`. -/
noncomputable def deltaPairing {n : ℕ} (δ : EuclideanSpace ℝ (Fin n))
    (S : Fin n → ModuleCat.{u} Λ) (X : ModuleCat.{u} Λ)
    [IsNoetherian Λ X] [IsArtinian Λ X] : ℝ :=
  inner ℝ δ (dimVectorReal S X)
lemma deltaPairing_def {n : ℕ} (δ : EuclideanSpace ℝ (Fin n))
    (S : Fin n → ModuleCat.{u} Λ) (X : ModuleCat.{u} Λ)
    [IsNoetherian Λ X] [IsArtinian Λ X] :
    deltaPairing δ S X = inner ℝ δ (dimVectorReal S X) := rfl
@[simp, grind =] lemma deltaPairing_eq_sum {n : ℕ} (δ : EuclideanSpace ℝ (Fin n))
    (S : Fin n → ModuleCat.{u} Λ) (X : ModuleCat.{u} Λ)
    [IsNoetherian Λ X] [IsArtinian Λ X] :
    deltaPairing δ S X = ∑ i : Fin n, δ i * (dimVector S X i : ℝ) := by
  rw [deltaPairing_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, dimVectorReal_apply, mul_comm]

/-- Nonnegativity of `⟪δ, v⟫_ℝ` on the entire Newton polytope `newtonPolytope S U` is equivalent
to nonnegativity of `deltaPairing δ S X` on every finite-length quotient module `X` of `U`. -/
theorem forall_inner_nonneg_newtonPolytope_iff {n : ℕ} (δ : EuclideanSpace ℝ (Fin n))
    (S : Fin n → ModuleCat.{u} Λ) (U : ModuleCat.{u} Λ) :
    (∀ v ∈ newtonPolytope S U, 0 ≤ inner ℝ δ v) ↔
      (∀ (X : ModuleCat.{u} Λ) (p : U ⟶ X) [Epi p]
        [IsNoetherian Λ X] [IsArtinian Λ X], 0 ≤ deltaPairing δ S X) := by
  refine ⟨fun h X p _ _ _ ↦ h (dimVectorReal S X) (dimVectorReal_mem_newtonPolytope_of_epi S p),
    fun h v hv ↦ convexHull_min ?_ (convex_halfSpace_ge (innerSL ℝ δ).toLinearMap.isLinear 0) hv⟩
  rintro _ ⟨X, p, hp, hXn, hXa, rfl⟩
  exact h X p

/-- Two modules with the same Newton polytope satisfy the same quotient nonnegativity condition
for every stability vector `δ : EuclideanSpace ℝ (Fin n)`. -/
theorem forall_deltaPairing_nonneg_iff_of_newtonPolytope_eq {n : ℕ}
    (δ : EuclideanSpace ℝ (Fin n)) (S : Fin n → ModuleCat.{u} Λ)
    {U V : ModuleCat.{u} Λ} (hN : newtonPolytope S U = newtonPolytope S V) :
    (∀ (X : ModuleCat.{u} Λ) (p : U ⟶ X) [Epi p]
      [IsNoetherian Λ X] [IsArtinian Λ X], 0 ≤ deltaPairing δ S X) ↔
    (∀ (Y : ModuleCat.{u} Λ) (q : V ⟶ Y) [Epi q]
      [IsNoetherian Λ Y] [IsArtinian Λ Y], 0 ≤ deltaPairing δ S Y) := by
  rw [← forall_inner_nonneg_newtonPolytope_iff δ S U,
    ← forall_inner_nonneg_newtonPolytope_iff δ S V, hN]

/-- The Hadamard-weighted Euclidean vector `i ↦ δ i * w i` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def weightedVec {n : ℕ} (δ w : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ δ i * w i)
lemma weightedVec_def {n : ℕ} (δ w : Fin n → ℝ) :
    weightedVec δ w = (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ δ i * w i) := rfl
@[simp, grind =] lemma weightedVec_apply {n : ℕ} (δ w : Fin n → ℝ) (i : Fin n) :
    weightedVec δ w i = δ i * w i := rfl

/-- The weighted pairing `∑ i, δ i * w i * (dimVector S X i : ℝ)` equals
`deltaPairing (weightedVec δ w) S X`. -/
theorem deltaPairing_weightedVec {n : ℕ} (δ w : Fin n → ℝ)
    (S : Fin n → ModuleCat.{u} Λ) (X : ModuleCat.{u} Λ)
    [IsNoetherian Λ X] [IsArtinian Λ X] :
    deltaPairing (weightedVec δ w) S X = ∑ i : Fin n, δ i * w i * (dimVector S X i : ℝ) := by
  simp only [deltaPairing_eq_sum, weightedVec_apply]

/-- Two modules with the same Newton polytope satisfy the same weighted quotient nonnegativity
condition for every stability vector `δ : Fin n → ℝ` and every weight vector `w : Fin n → ℝ`. -/
theorem forall_weighted_pairing_nonneg_iff_of_newtonPolytope_eq {n : ℕ}
    (δ w : Fin n → ℝ) (S : Fin n → ModuleCat.{u} Λ)
    {U V : ModuleCat.{u} Λ} (hN : newtonPolytope S U = newtonPolytope S V) :
    (∀ (X : ModuleCat.{u} Λ) (p : U ⟶ X) [Epi p]
      [IsNoetherian Λ X] [IsArtinian Λ X],
      0 ≤ ∑ i : Fin n, δ i * w i * (dimVector S X i : ℝ)) ↔
    (∀ (Y : ModuleCat.{u} Λ) (q : V ⟶ Y) [Epi q]
      [IsNoetherian Λ Y] [IsArtinian Λ Y],
      0 ≤ ∑ i : Fin n, δ i * w i * (dimVector S Y i : ℝ)) := by
  simpa only [deltaPairing_weightedVec] using
    forall_deltaPairing_nonneg_iff_of_newtonPolytope_eq (weightedVec δ w) S hN

end DeltaPairing

end Papers.arxiv_2501_07310
