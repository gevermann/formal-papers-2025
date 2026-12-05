module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Mishra, "Foundations of Simplicial
   Complexes:From Geometric Independence to Realizations", arXiv:2512.01323 (v1),
   https://arxiv.org/abs/2512.01323v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Euclidean Space, Geometric Independence, $n$-Planes, and Affine Transformations

This module formalizes Section 2 of Sanjay Mishra,
*"Foundations of Simplicial Complexes:From Geometric Independence to Realizations"*
(`arXiv:2512.01323v1`), verified under standard Lean axioms. General affine and linear results are
stated over an arbitrary real vector space `E` (encompassing `EuclideanSpace ℝ (Fin m)`, `ℕ → ℝ`,
and `GeneralizedEuclideanSpace J`), paired with matrix and coordinate results on
`EuclideanSpace ℝ (Fin m)`.

## Main declarations

* `generalizedEuclideanSubmodule`, `GeneralizedEuclideanSpace`, `generalizedEuclideanEquivFinsupp`:
  the generalized Euclidean space $\mathbb{E}^J \subseteq \ell^\infty(J, \mathbb{R})$ of finitely
  supported real families with the supremum metric, linearly isomorphic to `J →₀ ℝ`.
* `affineIndependent_iff_linearIndependent_relative`, `relativeMatrix`, and
  `affineIndependent_iff_relativeMatrix_rank_eq`: relative-vector and matrix-rank characterizations
  of geometric independence (`AffineIndependent ℝ`).
* `affineSpan_range_eq_setOf_affineCombination`, `affineSpan_range_eq_setOf_basepoint_add`,
  `nPlaneParamEquiv`, `existsUnique_nPlane_containing`, and
  `mem_affineSpan_iff_existsUnique_mulVec`: characterizations, parameterization, uniqueness, and
  linear-system test for $n$-planes.
* `matrixLinearMap`, `matrixAffineMap`, `not_forall_matrixAffineMap_affineIndependent`,
  `affineIndependent_comp_affineEquiv`, `affineIndependent_matrixAffineMap_of_isUnit_det`, and
  `image_affineSpan_range_eq`: affine transformations and preservation of planes and geometric
  independence.

## Source correspondence

* `\label{d:[Finite-Dimensional Euclidean Space as Data Set}`, & `\label{d:Generalized Euclidean
  space}`
  (`arXiv:2512.01323v1`): `finrank_euclideanSpace_eq`, `not_finiteDimensional_seqSpace`,
  `generalizedEuclideanSubmodule`, `mem_generalizedEuclideanSubmodule`,
  `GeneralizedEuclideanSpace`, `generalizedEuclideanEquivFinsupp`,
  `generalizedEuclideanEquivFinsupp_apply`, `generalizedEuclideanEquivFinsupp_symm_apply`,
  `generalizedEuclideanSpace_dist_eq_ciSup`, `generalizedEuclideanSpace_exists_dist_eq_max`.
* `\label{t:Euclidean Space as Vector Space}`, & `\label{t:Euclidean Space as Topological Space}`
  (`arXiv:2512.01323v1`): `euclideanSpace_add_coord`, `euclideanSpace_smul_coord`,
  `euclideanSpace_norm_eq_sqrt_sum`, `euclideanSpace_dist_eq_norm_and_sqrt_sum`,
  `euclideanSpace_isOpen_iff_ball`.
* `\label{d:Geometrically Independent Set}`, &
  `\label{eg:Geometric and linear independence of the sets2}` (`arXiv:2512.01323v1`):
  `affineIndependent_iff_sum_eq_zero`, `linearIndependent_iff_sum_eq_zero`,
  `exampleCollinearPoints`, `not_affineIndependent_exampleCollinearPoints`,
  `exampleBasisTriangle`, `affineIndependent_exampleBasisTriangle`.
* `\label{t:Necessary and Sufficient Condition for GI of Set}`,
  & `\label{cor:More than one point set is GI}` (`arXiv:2512.01323v1`):
  `affineIndependent_iff_linearIndependent_relative`,
  `affineIndependent_set_iff_linearIndependent_relative`, `affineIndependent_one_point`,
  `affineIndependent_singleton`, `ne_iff_affineIndependent_pair`,
  `not_collinear_iff_affineIndependent_triple`,
  `not_collinear_and_notMem_affineSpan_iff_affineIndependent_quadruple`.
* `\label{wr:Determining the Geometric Independence of a Finite Set}` &
  `\label{eg:Example of a Geometrically Independent Set in R4}` (`arXiv:2512.01323v1`):
  `relativeMatrix`, `relativeMatrix_def`, `relativeMatrix_apply`,
  `affineIndependent_iff_relativeMatrix_rank_eq`,
  `not_affineIndependent_iff_relativeMatrix_rank_lt`, `le_of_affineIndependent_euclidean`,
  `exampleFivePointsR4`, `affineIndependent_exampleFivePointsR4`.
* `\label{d:n-plane spanned by a geometrically independent set}`, &
  `\label{wr:Determining whether a point lies on an $n$-plane and finding its equation}`
  (`arXiv:2512.01323v1`): `affineSpan_range_eq_setOf_affineCombination`,
  `existsUnique_affineWeights_of_mem_affineSpan`, `affineSpan_range_eq_setOf_basepoint_add`,
  `finrank_direction_affineSpan_eq`, `nPlaneParamEquiv`, `nPlaneParamEquiv_apply_coe`,
  `zero_mem_affineSpan_of_basepoint_eq_zero`, `zero_notMem_exampleLineR2`,
  `eq_affineSpan_of_subset_of_finrank_eq`, `existsUnique_nPlane_containing`,
  `linearIndependent_relative_iff_finrank_direction_eq`, `mem_affineSpan_iff_existsUnique_mulVec`,
  `examplePlaneContainmentR3`.
* `\label{t:Extending a Geometrically Independent Set}`, &
  `\label{eg:generation of New Geometrical Independent Set form Old}` (`arXiv:2512.01323v1`):
  `affineIndependent_cons_iff_notMem_affineSpan`, `affineIndependent_cons_of_notMem_affineSpan`,
  `affineIndependent_insert_of_notMem_affineSpan`,
  `affineIndependent_cons_iff_relativeMatrix_snoc_rank`, `exampleExtendedSetR3`.
* `\label{d:Matrix as a Linear Transformation}`, &
  `\label{t:Preservation of Plane during Affine Transformation}` (`arXiv:2512.01323v1`):
  `matrixLinearMap`, `matrixLinearMap_ofLp`, `matrixLinearMap_linear_and_zero`, `matrixAffineMap`,
  `matrixAffineMap_apply`, `collinear_image_affineMap`, `dist_affineMap_lineMap`,
  `dist_ratio_affineMap_lineMap`, `matrixAffineMap_zero_eq_zero_iff`,
  `not_forall_matrixAffineMap_affineIndependent`, `affineIndependent_comp_affineEquiv`,
  `affineIndependent_image_affineEquiv`, `affineIndependent_matrixAffineMap_iff_of_isUnit_det`,
  `affineIndependent_matrixAffineMap_of_isUnit_det`, `affineSubspace_map_affineSpan_range`,
  `image_affineSpan_range_eq`, `finrank_direction_affineSpan_comp_affineEquiv`.

## Formalization Notes

In `arXiv:2512.01323v1`, `\label{d:Affine Transformation on RN}` defines $T(a) = A a + b$ for any
real square matrix $A$, whereas
`\label{t:Preservation of Geometrically Independency during Affine Transformation}` states without
invertibility hypothesis that any affine transformation preserves geometric independence while
assuming $A$ invertible in its proof. `not_forall_matrixAffineMap_affineIndependent` gives a
counterexample in `EuclideanSpace ℝ (Fin 2)` with three distinct collinear image points, and
`affineIndependent_comp_affineEquiv` / `affineIndependent_matrixAffineMap_of_isUnit_det` formalize
the repaired invertible case.
-/

public section

namespace Papers.arxiv_2512_01323

open scoped BigOperators ENNReal Matrix

/-! ### Spaces and Fundamental Euclidean Structures -/

/-- Finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin m)` has dimension `m`. -/
theorem finrank_euclideanSpace_eq (m : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m :=
  finrank_euclideanSpace_fin

/-- The infinite sequence space `ℕ → ℝ` is not finite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_seqSpace : ¬ FiniteDimensional ℝ (ℕ → ℝ) := by
  intro h
  have hle := LinearIndependent.fintype_card_le_finrank (R := ℝ) (M := ℕ → ℝ)
    (b := fun i : Fin (Module.finrank ℝ (ℕ → ℝ) + 1) ↦ Pi.single (i : ℕ) (1 : ℝ))
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      simpa [Finset.sum_apply, Pi.single_apply, Fin.val_inj] using congr_fun hg (i : ℕ))
  simp at hle

/-- The submodule of `lp (fun _ : J ↦ ℝ) ∞` consisting of families with finite support. -/
@[expose]
def generalizedEuclideanSubmodule (J : Type*) : Submodule ℝ (lp (fun _ : J ↦ ℝ) ∞) where
  carrier := {x | (Function.support (x : J → ℝ)).Finite}
  zero_mem' := by change (Function.support (0 : J → ℝ)).Finite; simp
  add_mem' {x y} hx hy := (hx.union hy).subset (Function.support_add (x : J → ℝ) (y : J → ℝ))
  smul_mem' c {x} hx := hx.subset fun j hj ↦ by
    change c * (x : J → ℝ) j ≠ 0 at hj
    exact right_ne_zero_of_mul hj

@[simp]
theorem mem_generalizedEuclideanSubmodule {J : Type*} (x : lp (fun _ : J ↦ ℝ) ∞) :
    x ∈ generalizedEuclideanSubmodule J ↔ (Function.support (x : J → ℝ)).Finite :=
  Iff.rfl

/-- Generalized Euclidean space $\mathbb{E}^J$: finitely supported real families equipped with the
supremum metric inherited from `lp (fun _ : J ↦ ℝ) ∞`. -/
abbrev GeneralizedEuclideanSpace (J : Type*) : Type _ := ↥(generalizedEuclideanSubmodule J)

/-- Linear isomorphism between `GeneralizedEuclideanSpace J` and `J →₀ ℝ`. -/
@[expose]
noncomputable def generalizedEuclideanEquivFinsupp (J : Type*) :
    GeneralizedEuclideanSpace J ≃ₗ[ℝ] (J →₀ ℝ) where
  toFun x := Finsupp.ofSupportFinite (x.1 : J → ℝ) x.2
  invFun f := ⟨⟨(f : J → ℝ), by
    refine memℓp_infty
      (((f.support.finite_toSet.image fun j : J ↦ ‖f j‖).insert 0).bddAbove.mono ?_)
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ f.support
    · exact Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩
    · simp only [Finsupp.mem_support_iff, not_not] at hj; simp [hj]⟩, by
    refine f.support.finite_toSet.subset fun j hj ↦ ?_
    exact Finsupp.mem_support_iff.mpr hj⟩
  map_add' x y := by ext j; exact rfl
  map_smul' c x := by ext j; exact rfl
  left_inv x := by ext j; exact rfl
  right_inv f := by ext j; exact rfl

@[simp]
theorem generalizedEuclideanEquivFinsupp_apply {J : Type*}
    (x : GeneralizedEuclideanSpace J) (j : J) :
    generalizedEuclideanEquivFinsupp J x j = (x.1 : J → ℝ) j := rfl

@[simp]
theorem generalizedEuclideanEquivFinsupp_symm_apply {J : Type*} (f : J →₀ ℝ) (j : J) :
    (((generalizedEuclideanEquivFinsupp J).symm f).1 : J → ℝ) j = f j := rfl

/-- Distance in `GeneralizedEuclideanSpace J` is the coordinatewise supremum. -/
theorem generalizedEuclideanSpace_dist_eq_ciSup {J : Type*}
    (x y : GeneralizedEuclideanSpace J) :
    dist x y = ⨆ j : J, |(x.1 : J → ℝ) j - (y.1 : J → ℝ) j| := by
  change dist x.1 y.1 = _
  rw [dist_eq_norm, lp.norm_eq_ciSup]
  simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]

/-- For nonempty `J`, the supremum metric on `GeneralizedEuclideanSpace J` attains its maximum. -/
theorem generalizedEuclideanSpace_exists_dist_eq_max {J : Type*} [Nonempty J]
    (x y : GeneralizedEuclideanSpace J) :
    ∃ j : J, dist x y = |(x.1 : J → ℝ) j - (y.1 : J → ℝ) j| ∧
      ∀ k : J, |(x.1 : J → ℝ) k - (y.1 : J → ℝ) k| ≤ |(x.1 : J → ℝ) j - (y.1 : J → ℝ) j| := by
  classical
  let d : J → ℝ := fun k ↦ |(x.1 : J → ℝ) k - (y.1 : J → ℝ) k|
  have hfin : (Function.support d).Finite := ((x - y).2).subset fun k hk ↦ by
    intro hsub; exact hk (by simp [d, show (x.1 : J → ℝ) k - (y.1 : J → ℝ) k = 0 from hsub])
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨j, _, hjmax⟩ := (insert j₀ hfin.toFinset).exists_max_image d (Finset.insert_nonempty _ _)
  have hall : ∀ k : J, d k ≤ d j := fun k ↦ by
    by_cases hk : k ∈ hfin.toFinset
    · exact hjmax k (Finset.mem_insert_of_mem hk)
    · have hk0 : d k = 0 := by simpa [Set.Finite.mem_toFinset, Function.mem_support] using hk
      exact hk0.symm ▸ abs_nonneg _
  exact ⟨j, (generalizedEuclideanSpace_dist_eq_ciSup x y).trans <|
    le_antisymm (ciSup_le hall) (le_ciSup (f := d) ⟨d j, by rintro _ ⟨k, rfl⟩; exact hall k⟩ j),
    hall⟩

/-- Coordinatewise vector addition in `EuclideanSpace ℝ (Fin n)`. -/
theorem euclideanSpace_add_coord {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (x + y).ofLp i = x.ofLp i + y.ofLp i := rfl

/-- Coordinatewise scalar multiplication in `EuclideanSpace ℝ (Fin n)`. -/
theorem euclideanSpace_smul_coord {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (α • x).ofLp i = α * x.ofLp i := rfl

/-- Euclidean norm formula `‖x‖ = √(∑ i, x_i^2)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem euclideanSpace_norm_eq_sqrt_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ = √(∑ i : Fin n, (x.ofLp i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean metric formula `dist x y = ‖x - y‖ = √(∑ i, (x_i - y_i)^2)`. -/
theorem euclideanSpace_dist_eq_norm_and_sqrt_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y = ‖x - y‖ ∧ dist x y = √(∑ i : Fin n, (x.ofLp i - y.ofLp i) ^ 2) :=
  ⟨dist_eq_norm x y, by rw [dist_eq_norm, euclideanSpace_norm_eq_sqrt_sum]; rfl⟩

/-- Standard metric-ball characterization of open sets in `EuclideanSpace ℝ (Fin n)`. -/
theorem euclideanSpace_isOpen_iff_ball {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsOpen U ↔ ∀ x ∈ U, ∃ ε > 0, Metric.ball x ε ⊆ U :=
  Metric.isOpen_iff

/-! ### Subsection 2.1: Geometric Independence and Linear Independence -/

private lemma range_fin3_eq {α : Type*} (x y z : α) :
    Set.range ![x, y, z] = ({x, y, z} : Set α) := by
  ext p; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp,
    by rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩

section GeometricIndependence

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Geometric independence (`AffineIndependent ℝ`) of `(n + 1)` points is equivalent to triviality
of zero-sum linear relations `∑ i, t i = 0 → ∑ i, t i • a i = 0 → ∀ i, t i = 0`. -/
theorem affineIndependent_iff_sum_eq_zero {n : ℕ} (a : Fin (n + 1) → E) :
    AffineIndependent ℝ a ↔
      ∀ t : Fin (n + 1) → ℝ, ∑ i, t i = 0 → ∑ i, t i • a i = 0 → ∀ i, t i = 0 := by
  rw [affineIndependent_iff]
  refine ⟨fun h t ht₀ ht i ↦ h Finset.univ t ht₀ ht i (Finset.mem_univ i),
    fun h s w hw₀ hw i hi ↦ ?_⟩
  classical
  let t : Fin (n + 1) → ℝ := fun j ↦ if j ∈ s then w j else 0
  have ht₀ : ∑ j, t j = 0 := by simpa [t, Finset.sum_ite, Finset.filter_mem_eq_inter] using hw₀
  have ht : ∑ j, t j • a j = 0 := by
    have hsum : ∑ j, t j • a j = ∑ j ∈ s, w j • a j := by simp [t, ite_smul]
    rw [hsum, hw]
  simpa [t, hi] using h t ht₀ ht i

/-- Linear independence of `m` vectors via scalar combinations `∑ i, lam i • v i = 0`. -/
theorem linearIndependent_iff_sum_eq_zero {m : ℕ} (v : Fin m → E) :
    LinearIndependent ℝ v ↔ ∀ lam : Fin m → ℝ, ∑ i, lam i • v i = 0 → ∀ i, lam i = 0 :=
  Fintype.linearIndependent_iff

/-- Necessary and sufficient condition for geometric independence in terms of linear independence
of the relative vectors `a₁ - a₀, …, aₙ - a₀`. -/
theorem affineIndependent_iff_linearIndependent_relative {n : ℕ} (a : Fin (n + 1) → E) :
    AffineIndependent ℝ a ↔ LinearIndependent ℝ (fun i : Fin n ↦ a i.succ - a 0) := by
  rw [affineIndependent_iff_sum_eq_zero, linearIndependent_iff_sum_eq_zero]
  constructor
  · intro ha lam hlam i
    let t : Fin (n + 1) → ℝ := Fin.cons (-∑ j : Fin n, lam j) lam
    have ht₀ : ∑ k : Fin (n + 1), t k = 0 := by simp [t, Fin.sum_univ_succ]
    have ht : ∑ k : Fin (n + 1), t k • a k = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [t, Fin.cons_zero, Fin.cons_succ, neg_smul, Finset.sum_smul]
      have hrel : -∑ j : Fin n, lam j • a 0 + ∑ j : Fin n, lam j • a j.succ =
          ∑ j : Fin n, lam j • (a j.succ - a 0) := by
        simp only [smul_sub, Finset.sum_sub_distrib]; abel
      rw [hrel, hlam]
    simpa [t] using ha t ht₀ ht i.succ
  · intro hlin t ht₀ ht k
    have ht0_eq : t 0 = -∑ i : Fin n, t i.succ := by rw [Fin.sum_univ_succ] at ht₀; linarith
    have hrel : ∑ i : Fin n, t i.succ • (a i.succ - a 0) = 0 := by
      rw [Fin.sum_univ_succ, ht0_eq, neg_smul, Finset.sum_smul] at ht
      have heq : -∑ i : Fin n, t i.succ • a 0 + ∑ i : Fin n, t i.succ • a i.succ =
          ∑ i : Fin n, t i.succ • (a i.succ - a 0) := by
        simp only [smul_sub, Finset.sum_sub_distrib]; abel
      rwa [heq] at ht
    have hsucc : ∀ i : Fin n, t i.succ = 0 := hlin (fun i ↦ t i.succ) hrel
    exact Fin.cases (by simp [ht0_eq, hsucc]) hsucc k

/-- Set-indexed relative-vector criterion for geometric independence around `x₀ ∈ A`. -/
theorem affineIndependent_set_iff_linearIndependent_relative {A : Set E} {x₀ : E} (hx₀ : x₀ ∈ A) :
    AffineIndependent ℝ ((↑) : A → E) ↔
      LinearIndependent ℝ (fun x : ↥(A \ {x₀}) ↦ (x : E) - x₀) := by
  rw [affineIndependent_set_iff_linearIndependent_vsub ℝ hx₀]
  let e : ↥(A \ {x₀}) ≃ ↥((fun p : E ↦ p -ᵥ x₀) '' (A \ {x₀})) :=
    Equiv.Set.image (fun p : E ↦ p - x₀) (A \ {x₀}) (fun _ _ h ↦ sub_left_inj.mp h)
  exact (linearIndependent_equiv e).symm

/-- Every one-point family in `E` is geometrically independent. -/
theorem affineIndependent_one_point (a : Fin 1 → E) : AffineIndependent ℝ a :=
  (affineIndependent_iff_linearIndependent_relative a).mpr linearIndependent_empty_type

/-- Every singleton subset `{x}` in `E` is geometrically independent. -/
theorem affineIndependent_singleton (x : E) : AffineIndependent ℝ ((↑) : ({x} : Set E) → E) := by
  rw [affineIndependent_set_iff_linearIndependent_relative (Set.mem_singleton x)]
  have : IsEmpty ↥(({x} : Set E) \ {x}) := by simp
  exact linearIndependent_empty_type

/-- Two points in `E` are distinct if and only if they form a geometrically independent pair. -/
theorem ne_iff_affineIndependent_pair (x y : E) : x ≠ y ↔ AffineIndependent ℝ ![x, y] := by
  rw [affineIndependent_iff_linearIndependent_relative, linearIndependent_iff_sum_eq_zero]
  refine ⟨fun hxy lam hlam i ↦ ?_, fun hlin hxy ↦ ?_⟩
  · fin_cases i
    simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, smul_eq_zero,
      sub_eq_zero] at hlam
    exact hlam.resolve_right hxy.symm
  · subst hxy
    have h0 := hlin ![1] (by simp) 0
    norm_num at h0

/-- Three points in `E` are non-collinear iff `![x, y, z]` is geometrically independent. -/
theorem not_collinear_iff_affineIndependent_triple (x y z : E) :
    ¬ Collinear ℝ ({x, y, z} : Set E) ↔ AffineIndependent ℝ ![x, y, z] := by
  rw [← range_fin3_eq x y z, affineIndependent_iff_not_collinear]

end GeometricIndependence

/-- Three collinear points `(0, 0), (1, 0), (2, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def exampleCollinearPoints : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 0]]

/-- The collinear points `(0, 0), (1, 0), (2, 0)` in `EuclideanSpace ℝ (Fin 2)` are neither
geometrically independent nor have linearly independent relative vectors. -/
theorem not_affineIndependent_exampleCollinearPoints :
    ¬ AffineIndependent ℝ exampleCollinearPoints ∧
      ¬ LinearIndependent ℝ
        (fun i : Fin 2 ↦ exampleCollinearPoints i.succ - exampleCollinearPoints 0) := by
  refine ⟨fun ha ↦ ?_, fun hl ↦ ?_⟩
  · have h0 := (affineIndependent_iff_sum_eq_zero _).mp ha ![1, -2, 1]
      (by simp [Fin.sum_univ_three]; norm_num)
      (by ext r; fin_cases r <;> simp [exampleCollinearPoints, Fin.sum_univ_three]) 0
    norm_num at h0
  · have h0 := (linearIndependent_iff_sum_eq_zero _).mp hl ![2, -1]
      (by ext r; fin_cases r <;> simp [exampleCollinearPoints, Fin.sum_univ_two]) 0
    norm_num at h0

/-- The standard triangle `(0, 0), (1, 0), (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def exampleBasisTriangle : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- The triangle `(0, 0), (1, 0), (0, 1)` in `EuclideanSpace ℝ (Fin 2)` is geometrically
independent and its relative vectors are linearly independent. -/
theorem affineIndependent_exampleBasisTriangle :
    AffineIndependent ℝ exampleBasisTriangle ∧
      LinearIndependent ℝ
        (fun i : Fin 2 ↦ exampleBasisTriangle i.succ - exampleBasisTriangle 0) := by
  have hlin : LinearIndependent ℝ
      (fun i : Fin 2 ↦ exampleBasisTriangle i.succ - exampleBasisTriangle 0) := by
    rw [linearIndependent_iff_sum_eq_zero]; intro lam hlam i
    have h0 := congr_arg (fun v ↦ v.ofLp 0) hlam
    have h1 := congr_arg (fun v ↦ v.ofLp 1) hlam
    simp [exampleBasisTriangle, Fin.sum_univ_two] at h0 h1
    fin_cases i <;> simp [h0, h1]
  exact ⟨(affineIndependent_iff_linearIndependent_relative _).mpr hlin, hlin⟩

/-! ### Relative Matrix Criterion for Geometric Independence -/

/-- The `m × n` matrix whose `j`-th column is `a (j + 1) - a 0` in `EuclideanSpace ℝ (Fin m)`. -/
@[expose]
def relativeMatrix {m n : ℕ} (a : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r j ↦ (a j.succ).ofLp r - (a 0).ofLp r

theorem relativeMatrix_def {m n : ℕ} (a : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) :
    relativeMatrix a = Matrix.of fun r j ↦ (a j.succ).ofLp r - (a 0).ofLp r := rfl

@[simp]
theorem relativeMatrix_apply {m n : ℕ} (a : Fin (n + 1) → EuclideanSpace ℝ (Fin m))
    (r : Fin m) (j : Fin n) :
    relativeMatrix a r j = (a j.succ).ofLp r - (a 0).ofLp r := rfl

private lemma linearIndependent_relative_iff_cols {m n : ℕ}
    (a : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) :
    LinearIndependent ℝ (fun j : Fin n ↦ a j.succ - a 0) ↔
      LinearIndependent ℝ (relativeMatrix a).col := by
  have heq : (relativeMatrix a).col =
      (EuclideanSpace.equiv (Fin m) ℝ).toLinearEquiv ∘ (fun j : Fin n ↦ a j.succ - a 0) := rfl
  rw [heq]
  exact (LinearMap.linearIndependent_iff
    (EuclideanSpace.equiv (Fin m) ℝ).toLinearEquiv.toLinearMap
    (EuclideanSpace.equiv (Fin m) ℝ).toLinearEquiv.ker).symm

/-- Matrix rank criterion: `a` is geometrically independent iff `(relativeMatrix a).rank = n`. -/
theorem affineIndependent_iff_relativeMatrix_rank_eq {m n : ℕ}
    (a : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) :
    AffineIndependent ℝ a ↔ (relativeMatrix a).rank = n := by
  rw [affineIndependent_iff_linearIndependent_relative, linearIndependent_relative_iff_cols,
    Matrix.rank_eq_finrank_span_cols, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin, Set.finrank, eq_comm]

/-- Complementary rank criterion: `¬ AffineIndependent ℝ a` iff `(relativeMatrix a).rank < n`. -/
theorem not_affineIndependent_iff_relativeMatrix_rank_lt {m n : ℕ}
    (a : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) :
    ¬ AffineIndependent ℝ a ↔ (relativeMatrix a).rank < n := by
  rw [affineIndependent_iff_relativeMatrix_rank_eq]
  have hle : (relativeMatrix a).rank ≤ n := Matrix.rank_le_width (relativeMatrix a)
  omega

/-- Geometrically independent families of `(n + 1)` points in `EuclideanSpace ℝ (Fin m)` satisfy
`n ≤ m`. -/
theorem le_of_affineIndependent_euclidean {m n : ℕ}
    {a : Fin (n + 1) → EuclideanSpace ℝ (Fin m)} (ha : AffineIndependent ℝ a) : n ≤ m := by
  rw [← (affineIndependent_iff_relativeMatrix_rank_eq a).mp ha]
  exact Matrix.rank_le_height (relativeMatrix a)

/-- Five points `(1,1,1,1), (2,3,1,4), (3,5,2,1), (4,6,3,7), (5,9,6,3)` in `ℝ⁴`. -/
def exampleFivePointsR4 : Fin 5 → EuclideanSpace ℝ (Fin 4) :=
  ![WithLp.toLp 2 ![1, 1, 1, 1], WithLp.toLp 2 ![2, 3, 1, 4], WithLp.toLp 2 ![3, 5, 2, 1],
    WithLp.toLp 2 ![4, 6, 3, 7], WithLp.toLp 2 ![5, 9, 6, 3]]

/-- The five points `exampleFivePointsR4` in `EuclideanSpace ℝ (Fin 4)` are geometrically
independent with relative matrix rank `4`. -/
theorem affineIndependent_exampleFivePointsR4 :
    AffineIndependent ℝ exampleFivePointsR4 ∧ (relativeMatrix exampleFivePointsR4).rank = 4 := by
  have ha : AffineIndependent ℝ exampleFivePointsR4 := by
    rw [affineIndependent_iff_linearIndependent_relative, linearIndependent_iff_sum_eq_zero]
    intro lam hlam j
    have h0 := congr_arg (fun v ↦ v.ofLp 0) hlam; have h1 := congr_arg (fun v ↦ v.ofLp 1) hlam
    have h2 := congr_arg (fun v ↦ v.ofLp 2) hlam; have h3 := congr_arg (fun v ↦ v.ofLp 3) hlam
    simp [exampleFivePointsR4, Fin.sum_univ_four] at h0 h1 h2 h3
    fin_cases j <;> simp <;> linarith
  exact ⟨ha, (affineIndependent_iff_relativeMatrix_rank_eq exampleFivePointsR4).mp ha⟩

/-! ### Subsection 2.2: $n$-Planes and Extending Geometrically Independent Sets -/

section NPlanes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Affine-combination description of the $n$-plane `affineSpan ℝ (Set.range a)`. -/
theorem affineSpan_range_eq_setOf_affineCombination {n : ℕ} (a : Fin (n + 1) → E) :
    (affineSpan ℝ (Set.range a) : Set E) =
      {x : E | ∃ t : Fin (n + 1) → ℝ, ∑ i, t i = 1 ∧ x = ∑ i, t i • a i} := by
  ext x; simp only [SetLike.mem_coe, Set.mem_ofPred]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨t, ht1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
    exact ⟨t, ht1, Finset.univ.affineCombination_eq_linear_combination a t ht1⟩
  · rintro ⟨t, ht1, rfl⟩
    rw [← Finset.univ.affineCombination_eq_linear_combination a t ht1]
    exact affineCombination_mem_affineSpan ht1 a

/-- Uniqueness of affine weights on `affineSpan ℝ (Set.range a)` when `AffineIndependent ℝ a`. -/
theorem existsUnique_affineWeights_of_mem_affineSpan {n : ℕ} {a : Fin (n + 1) → E}
    (ha : AffineIndependent ℝ a) {x : E} (hx : x ∈ affineSpan ℝ (Set.range a)) :
    ∃! t : Fin (n + 1) → ℝ, ∑ i, t i = 1 ∧ x = ∑ i, t i • a i := by
  have hx' : x ∈ (affineSpan ℝ (Set.range a) : Set E) := hx
  rw [affineSpan_range_eq_setOf_affineCombination] at hx'
  obtain ⟨t, ht1, htx⟩ := hx'
  refine ⟨t, ⟨ht1, htx⟩, fun t' ⟨ht'1, ht'x⟩ ↦ funext fun i ↦ ?_⟩
  exact ha.eq_of_sum_eq_sum (s := Finset.univ) (ht'1.trans ht1.symm) (ht'x.symm.trans htx) i
    (Finset.mem_univ i)

/-- Basepoint-displacement description of `affineSpan ℝ (Set.range a)` through `a 0`. -/
theorem affineSpan_range_eq_setOf_basepoint_add {n : ℕ} (a : Fin (n + 1) → E) :
    (affineSpan ℝ (Set.range a) : Set E) =
      {x : E | ∃ s : Fin n → ℝ, x = a 0 + ∑ i : Fin n, s i • (a i.succ - a 0)} := by
  rw [affineSpan_range_eq_setOf_affineCombination]
  ext x; simp only [Set.mem_ofPred]
  constructor
  · rintro ⟨t, ht1, rfl⟩
    refine ⟨fun i ↦ t i.succ, ?_⟩
    have ht0 : t 0 = 1 - ∑ i : Fin n, t i.succ := by rw [Fin.sum_univ_succ] at ht1; linarith
    rw [Fin.sum_univ_succ, ht0, sub_smul, one_smul, Finset.sum_smul]
    simp only [smul_sub, Finset.sum_sub_distrib]; abel
  · rintro ⟨s, rfl⟩
    refine ⟨Fin.cons (1 - ∑ i : Fin n, s i) s, by simp [Fin.sum_univ_succ], ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, sub_smul, one_smul, Finset.sum_smul, smul_sub,
      Finset.sum_sub_distrib]
    abel

/-- The direction of the $n$-plane spanned by geometrically independent `a₀, …, aₙ` has
dimension `n`. -/
theorem finrank_direction_affineSpan_eq {n : ℕ} {a : Fin (n + 1) → E} (ha : AffineIndependent ℝ a) :
    Module.finrank ℝ (affineSpan ℝ (Set.range a)).direction = n := by
  rw [direction_affineSpan]; exact ha.finrank_vectorSpan (Fintype.card_fin (n + 1))

private lemma span_relative_eq_direction {n : ℕ} (a : Fin (n + 1) → E) :
    Submodule.span ℝ (Set.range fun i : Fin n ↦ a i.succ - a 0) =
      (affineSpan ℝ (Set.range a)).direction := by
  rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ a 0]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i.succ, rfl⟩
  · rintro _ ⟨k, rfl⟩; exact Fin.cases (by simp) (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) k

/-- Affine parameterization `(Fin n → ℝ) ≃ᵃ[ℝ] affineSpan ℝ (Set.range a)` of an $n$-plane. -/
noncomputable def nPlaneParamEquiv {n : ℕ} {a : Fin (n + 1) → E} (ha : AffineIndependent ℝ a) :
    (Fin n → ℝ) ≃ᵃ[ℝ] affineSpan ℝ (Set.range a) :=
  let bSpan := Module.Basis.span ((affineIndependent_iff_linearIndependent_relative a).mp ha)
  let eDir : (Fin n → ℝ) ≃ₗ[ℝ] (affineSpan ℝ (Set.range a)).direction :=
    bSpan.equivFun.symm.trans (LinearEquiv.ofEq _ _ (span_relative_eq_direction a))
  eDir.toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ ⟨a 0, mem_affineSpan ℝ (Set.mem_range_self 0)⟩)

@[simp]
theorem nPlaneParamEquiv_apply_coe {n : ℕ} {a : Fin (n + 1) → E}
    (ha : AffineIndependent ℝ a) (s : Fin n → ℝ) :
    (nPlaneParamEquiv ha s : E) = a 0 + ∑ i : Fin n, s i • (a i.succ - a 0) := by
  simp [nPlaneParamEquiv, Module.Basis.equivFun_symm_apply, Module.Basis.span_apply, add_comm]

/-- If `a 0 = 0`, then `0` lies in the $n$-plane `affineSpan ℝ (Set.range a)`. -/
theorem zero_mem_affineSpan_of_basepoint_eq_zero {n : ℕ} {a : Fin (n + 1) → E} (ha₀ : a 0 = 0) :
    (0 : E) ∈ affineSpan ℝ (Set.range a) :=
  ha₀ ▸ mem_affineSpan ℝ (Set.mem_range_self 0)

/-- Any affine subspace of finite direction dimension `n` containing `a₀, …, aₙ` equals
`affineSpan ℝ (Set.range a)`. -/
theorem eq_affineSpan_of_subset_of_finrank_eq {n : ℕ} {a : Fin (n + 1) → E}
    (ha : AffineIndependent ℝ a) {Q : AffineSubspace ℝ E}
    (hsub : Set.range a ⊆ (Q : Set E)) (hfd : FiniteDimensional ℝ Q.direction)
    (hdim : Module.finrank ℝ Q.direction = n) :
    Q = affineSpan ℝ (Set.range a) := by
  have hdir_eq : (affineSpan ℝ (Set.range a)).direction = Q.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le (affineSpan_le.mpr hsub))
      ((finrank_direction_affineSpan_eq ha).trans hdim.symm)
  exact ((AffineSubspace.eq_iff_direction_eq_of_mem
    (mem_affineSpan ℝ (Set.mem_range_self 0)) (hsub (Set.mem_range_self 0))).mpr hdir_eq).symm

/-- Uniqueness of the $n$-plane passing through `(n + 1)` geometrically independent points. -/
theorem existsUnique_nPlane_containing {n : ℕ} {a : Fin (n + 1) → E} (ha : AffineIndependent ℝ a) :
    ∃! Q : AffineSubspace ℝ E, Set.range a ⊆ (Q : Set E) ∧
      FiniteDimensional ℝ Q.direction ∧ Module.finrank ℝ Q.direction = n := by
  refine ⟨affineSpan ℝ (Set.range a), ⟨subset_affineSpan ℝ (Set.range a), ?_,
    finrank_direction_affineSpan_eq ha⟩, fun Q ⟨hsub, hfd, hdim⟩ ↦
      eq_affineSpan_of_subset_of_finrank_eq ha hsub hfd hdim⟩
  rw [← span_relative_eq_direction a]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Linear independence of `a₁ - a₀, …, aₙ - a₀` iff `affineSpan ℝ (Set.range a)` has
dimension `n`. -/
theorem linearIndependent_relative_iff_finrank_direction_eq {n : ℕ} (a : Fin (n + 1) → E) :
    LinearIndependent ℝ (fun i : Fin n ↦ a i.succ - a 0) ↔
      Module.finrank ℝ (affineSpan ℝ (Set.range a)).direction = n := by
  rw [← affineIndependent_iff_linearIndependent_relative, direction_affineSpan,
    affineIndependent_iff_finrank_vectorSpan_eq ℝ a (Fintype.card_fin (n + 1))]

/-- Extending a geometrically independent family `a` by `w` holds iff
`w ∉ affineSpan ℝ (Set.range a)`. -/
theorem affineIndependent_cons_iff_notMem_affineSpan {n : ℕ} {a : Fin (n + 1) → E}
    (ha : AffineIndependent ℝ a) (w : E) :
    AffineIndependent ℝ (Fin.cons w a) ↔ w ∉ affineSpan ℝ (Set.range a) := by
  constructor
  · intro hcons hw
    have hw' : w ∈ (affineSpan ℝ (Set.range a) : Set E) := hw
    rw [affineSpan_range_eq_setOf_affineCombination] at hw'
    obtain ⟨t, ht1, rfl⟩ := hw'
    let p : Fin (n + 2) → E := Fin.cons (∑ i, t i • a i) a
    let u : Fin (n + 2) → ℝ := Fin.cons (-1) t
    have hu0 : ∑ k : Fin (n + 2), u k = 0 := by simp [u, Fin.sum_univ_succ, ht1]
    have hu : ∑ k : Fin (n + 2), u k • p k = 0 := by simp [u, p, Fin.sum_univ_succ]; abel
    have h0 := (affineIndependent_iff_sum_eq_zero p).mp hcons u hu0 hu 0
    simp [u] at h0
  · intro hw
    let p : Fin (n + 2) → E := Fin.cons w a
    let e : Fin (n + 1) ≃ {y : Fin (n + 2) // y ≠ 0} :=
      { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun y ↦ y.1.pred y.2
        left_inv := fun i ↦ Fin.pred_succ i
        right_inv := fun y ↦ Subtype.ext (Fin.succ_pred y.1 y.2) }
    have hsub : AffineIndependent ℝ (fun x : {y : Fin (n + 2) // y ≠ 0} ↦ p x) :=
      (affineIndependent_equiv e).mp ha
    have himg : p '' {x : Fin (n + 2) | x ≠ 0} = Set.range a := by
      ext q; simp only [Set.mem_image, Set.mem_ofPred, Set.mem_range]
      refine ⟨fun ⟨k, hk, hq⟩ ↦ ⟨k.pred hk, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i.succ, Fin.succ_ne_zero i, hi⟩⟩
      rw [← Fin.succ_pred k hk] at hq
      exact hq
    exact AffineIndependent.affineIndependent_of_notMem_span (i := (0 : Fin (n + 2))) hsub
      (by simpa [p, himg] using hw)

/-- Extending a geometrically independent family `a` by an exterior point `w ∉ affineSpan`. -/
theorem affineIndependent_cons_of_notMem_affineSpan {n : ℕ} {a : Fin (n + 1) → E}
    (ha : AffineIndependent ℝ a) {w : E} (hw : w ∉ affineSpan ℝ (Set.range a)) :
    AffineIndependent ℝ (Fin.cons w a) :=
  (affineIndependent_cons_iff_notMem_affineSpan ha w).mpr hw

/-- Set-level formulation of extending a geometrically independent set by an exterior point. -/
theorem affineIndependent_insert_of_notMem_affineSpan {n : ℕ} {a : Fin (n + 1) → E}
    (ha : AffineIndependent ℝ a) {w : E} (hw : w ∉ affineSpan ℝ (Set.range a)) :
    AffineIndependent ℝ ((↑) : ↥(insert w (Set.range a)) → E) := by
  rw [← Fin.range_cons w a]
  exact (affineIndependent_cons_of_notMem_affineSpan ha hw).range

/-- Four points `x₀, x₁, x₂, x₃` in `E` are non-coplanar iff `![x₀, x₁, x₂, x₃]` is geometrically
independent. -/
theorem not_collinear_and_notMem_affineSpan_iff_affineIndependent_quadruple (x₀ x₁ x₂ x₃ : E) :
    ¬ Collinear ℝ ({x₀, x₁, x₂} : Set E) ∧ x₃ ∉ affineSpan ℝ ({x₀, x₁, x₂} : Set E) ↔
      AffineIndependent ℝ ![x₀, x₁, x₂, x₃] := by
  rw [not_collinear_iff_affineIndependent_triple, ← range_fin3_eq x₀ x₁ x₂]
  let σ : Fin 4 ≃ Fin 4 :=
    { toFun := Fin.lastCases 0 Fin.succ
      invFun := Fin.cases 3 Fin.castSucc
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  have hperm : (Fin.cons x₃ ![x₀, x₁, x₂]) ∘ σ = ![x₀, x₁, x₂, x₃] := by
    ext k; fin_cases k <;> rfl
  constructor
  · rintro ⟨h3, hx3⟩
    rw [← hperm, affineIndependent_equiv σ]
    exact affineIndependent_cons_of_notMem_affineSpan h3 hx3
  · intro h4
    have h3 : AffineIndependent ℝ ![x₀, x₁, x₂] := by
      have hsub : (![x₀, x₁, x₂, x₃] ∘ Fin.castSucc) = ![x₀, x₁, x₂] := by
        ext k; fin_cases k <;> rfl
      rw [← hsub]
      exact h4.comp_embedding Fin.castSuccEmb
    refine ⟨h3, (affineIndependent_cons_iff_notMem_affineSpan h3 x₃).mp ?_⟩
    exact (affineIndependent_equiv σ).mp (hperm.symm ▸ h4)

end NPlanes

/-- The `1`-plane through `(1, 0)` and `(0, 1)` in `EuclideanSpace ℝ (Fin 2)` misses the origin. -/
theorem zero_notMem_exampleLineR2 :
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    AffineIndependent ℝ a ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∉ affineSpan ℝ (Set.range a) := by
  intro a; refine ⟨(ne_iff_affineIndependent_pair _ _).mp fun h ↦ ?_, fun h0 ↦ ?_⟩
  · have hc := congr_arg (fun v ↦ v.ofLp 0) h; norm_num at hc
  · have h0' : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (affineSpan ℝ (Set.range a) : Set _) := h0
    rw [affineSpan_range_eq_setOf_basepoint_add] at h0'
    obtain ⟨s, hs⟩ := h0'
    have hc0 := congr_arg (fun v ↦ v.ofLp 0) hs; have hc1 := congr_arg (fun v ↦ v.ofLp 1) hs
    simp [a] at hc0 hc1; linarith

/-- Matrix working rule for $n$-plane membership: when `AffineIndependent ℝ a`, `w` lies on
`affineSpan ℝ (Set.range a)` iff `(relativeMatrix a).mulVec s = w - a 0` has a unique solution. -/
theorem mem_affineSpan_iff_existsUnique_mulVec {m n : ℕ}
    {a : Fin (n + 1) → EuclideanSpace ℝ (Fin m)} (ha : AffineIndependent ℝ a)
    (w : EuclideanSpace ℝ (Fin m)) :
    w ∈ affineSpan ℝ (Set.range a) ↔
      ∃! s : Fin n → ℝ, (relativeMatrix a).mulVec s = WithLp.ofLp w - WithLp.ofLp (a 0) := by
  have hlin := (affineIndependent_iff_linearIndependent_relative a).mp ha
  have heq : ∀ s : Fin n → ℝ,
      ((relativeMatrix a).mulVec s = WithLp.ofLp w - WithLp.ofLp (a 0)) ↔
        w = a 0 + ∑ j : Fin n, s j • (a j.succ - a 0) := fun s ↦ by
    have hmul : (relativeMatrix a).mulVec s =
        WithLp.ofLp (∑ j : Fin n, s j • (a j.succ - a 0)) := by
      ext r; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hmul]
    refine ⟨fun hs ↦ ?_, fun hw ↦ ?_⟩ <;> ext r
    · have hr := congr_fun hs r; simp only [Pi.sub_apply] at hr
      change w.ofLp r = (a 0).ofLp r + (∑ j : Fin n, s j • (a j.succ - a 0)).ofLp r; linarith
    · have hr := congr_arg (fun v ↦ v.ofLp r) hw
      change (∑ j : Fin n, s j • (a j.succ - a 0)).ofLp r = w.ofLp r - (a 0).ofLp r
      change w.ofLp r = (a 0).ofLp r + (∑ j : Fin n, s j • (a j.succ - a 0)).ofLp r at hr; linarith
  simp_rw [heq]
  refine ⟨fun hw ↦ ?_, fun ⟨s, hs, _⟩ ↦ ?_⟩
  · have hw' : w ∈ (affineSpan ℝ (Set.range a) : Set _) := hw
    rw [affineSpan_range_eq_setOf_basepoint_add] at hw'
    obtain ⟨s, hs⟩ := hw'
    refine ⟨s, hs, fun s' hs' ↦ funext fun j ↦ sub_eq_zero.mp ?_⟩
    refine (linearIndependent_iff_sum_eq_zero _).mp hlin (s' - s) ?_ j
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (add_left_cancel (hs'.symm.trans hs))
  · exact (Set.ext_iff.mp (affineSpan_range_eq_setOf_basepoint_add a) w).mpr ⟨s, hs⟩

/-- Concrete `2`-plane containment in `EuclideanSpace ℝ (Fin 3)` for `(1,0,0), (0,1,0), (0,0,1)`
and `w = (1/2, 1/2, 0)` with unique parameter `s = ![1/2, 0]`. -/
theorem examplePlaneContainmentR3 :
    let a : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]
    let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1 / 2, 0]
    AffineIndependent ℝ a ∧ w ∈ affineSpan ℝ (Set.range a) ∧
      (relativeMatrix a).mulVec ![(1 : ℝ) / 2, 0] = WithLp.ofLp w - WithLp.ofLp (a 0) := by
  intro a w
  have ha : AffineIndependent ℝ a := by
    rw [affineIndependent_iff_linearIndependent_relative, linearIndependent_iff_sum_eq_zero]
    intro lam hlam j
    have h1 := congr_arg (fun v ↦ v.ofLp 1) hlam; have h2 := congr_arg (fun v ↦ v.ofLp 2) hlam
    simp [a, Fin.sum_univ_two] at h1 h2; fin_cases j <;> simp [h1, h2]
  have hmul : (relativeMatrix a).mulVec ![(1 : ℝ) / 2, 0] = WithLp.ofLp w - WithLp.ofLp (a 0) := by
    ext r; fin_cases r <;> simp [a, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hw : w ∈ affineSpan ℝ (Set.range a) := by
    refine (mem_affineSpan_iff_existsUnique_mulVec ha w).mpr ⟨![(1 : ℝ) / 2, 0], hmul, ?_⟩
    intro s hs; ext j
    have h1 := congr_fun hs 1; have h2 := congr_fun hs 2
    simp [a, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h2
    fin_cases j <;> simp [h1, h2]
  exact ⟨ha, hw, hmul⟩

/-- Matrix rank criterion for extending a geometrically independent family `a` in
`EuclideanSpace ℝ (Fin m)` by appending the column `w - a 0`. -/
theorem affineIndependent_cons_iff_relativeMatrix_snoc_rank {m n : ℕ}
    {a : Fin (n + 1) → EuclideanSpace ℝ (Fin m)} (ha : AffineIndependent ℝ a)
    (w : EuclideanSpace ℝ (Fin m)) :
    AffineIndependent ℝ (Fin.cons w a) ↔
      (relativeMatrix (Fin.snoc a w)).rank = (relativeMatrix a).rank + 1 := by
  let σ : Fin (n + 2) ≃ Fin (n + 2) :=
    { toFun := Fin.cases (Fin.last (n + 1)) Fin.castSucc
      invFun := Fin.lastCases 0 Fin.succ
      left_inv := fun k ↦ Fin.cases (by simp) (fun _ ↦ by simp) k
      right_inv := fun k ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) k }
  have hcomp : Fin.snoc a w ∘ σ = Fin.cons w a :=
    funext (Fin.cases (by simp [σ]) (fun _ ↦ by simp [σ]))
  rw [← hcomp, affineIndependent_equiv σ, affineIndependent_iff_relativeMatrix_rank_eq,
    (affineIndependent_iff_relativeMatrix_rank_eq a).mp ha]

/-- Extending `(2, 3, 1), (3, 5, 2), (4, 4, 3)` by `w = (5, 6, 7)` in `EuclideanSpace ℝ (Fin 3)`
increases the relative matrix rank from `2` to `3`. -/
theorem exampleExtendedSetR3 :
    let a : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![2, 3, 1], WithLp.toLp 2 ![3, 5, 2], WithLp.toLp 2 ![4, 4, 3]]
    let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![5, 6, 7]
    AffineIndependent ℝ a ∧ w ∉ affineSpan ℝ (Set.range a) ∧
      (relativeMatrix (Fin.snoc a w)).rank = (relativeMatrix a).rank + 1 ∧
      AffineIndependent ℝ (Fin.cons w a) := by
  intro a w
  have ha : AffineIndependent ℝ a := by
    rw [affineIndependent_iff_linearIndependent_relative, linearIndependent_iff_sum_eq_zero]
    intro lam hlam j
    have h0 := congr_arg (fun v ↦ v.ofLp 0) hlam; have h1 := congr_arg (fun v ↦ v.ofLp 1) hlam
    simp [a, Fin.sum_univ_two] at h0 h1; fin_cases j <;> simp <;> linarith
  have hcons : AffineIndependent ℝ (Fin.cons w a) := by
    rw [affineIndependent_iff_linearIndependent_relative, linearIndependent_iff_sum_eq_zero]
    intro lam hlam j
    have h0 := congr_arg (fun v ↦ v.ofLp 0) hlam; have h1 := congr_arg (fun v ↦ v.ofLp 1) hlam
    have h2 := congr_arg (fun v ↦ v.ofLp 2) hlam
    simp [a, w, Fin.sum_univ_three] at h0 h1 h2; fin_cases j <;> simp <;> linarith
  exact ⟨ha, (affineIndependent_cons_iff_notMem_affineSpan ha w).mp hcons,
    (affineIndependent_cons_iff_relativeMatrix_snoc_rank ha w).mp hcons, hcons⟩

/-! ### Subsection 2.3: Affine Transformations and Preservation Theorems -/

/-- Linear transformation on `EuclideanSpace ℝ (Fin m)` induced by an `m × m` matrix `A`. -/
@[expose]
noncomputable def matrixLinearMap {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv.toLinearMap.comp
    (A.mulVecLin.comp (EuclideanSpace.equiv (Fin m) ℝ).toLinearEquiv.toLinearMap)

@[simp]
theorem matrixLinearMap_ofLp {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (matrixLinearMap A x).ofLp = A.mulVec x.ofLp := rfl

/-- Linearity and zero preservation of `matrixLinearMap A`. -/
theorem matrixLinearMap_linear_and_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (α β : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    matrixLinearMap A (α • x + β • y) = α • matrixLinearMap A x + β • matrixLinearMap A y ∧
      matrixLinearMap A 0 = 0 :=
  ⟨by simp, map_zero (matrixLinearMap A)⟩

/-- Affine transformation `T(x) = A x + b` on `EuclideanSpace ℝ (Fin N)`. -/
@[expose]
noncomputable def matrixAffineMap {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun x := matrixLinearMap A x + b
  linear := matrixLinearMap A
  map_vadd' p v := by simp only [vadd_eq_add, map_add]; abel

@[simp]
theorem matrixAffineMap_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (b x : EuclideanSpace ℝ (Fin N)) :
    matrixAffineMap A b x = matrixLinearMap A x + b := rfl

/-- Every affine map between real vector spaces preserves collinearity. -/
theorem collinear_image_affineMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (T : E →ᵃ[ℝ] F) {S : Set E} (hS : Collinear ℝ S) :
    Collinear ℝ (T '' S) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hS ⊢
  obtain ⟨p₀, v, hp⟩ := hS
  refine ⟨T p₀, T.linear v, ?_⟩
  rintro _ ⟨p, hpS, rfl⟩
  obtain ⟨r, rfl⟩ := hp p hpS
  exact ⟨r, by rw [T.map_vadd, LinearMap.map_smul]⟩

/-- Distance scaling along `AffineMap.lineMap x y` under an affine map `T`. -/
theorem dist_affineMap_lineMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ᵃ[ℝ] F) (x y : E) (t : ℝ) :
    dist (T (AffineMap.lineMap x y t)) (T x) = |t| * dist (T y) (T x) := by
  rw [T.apply_lineMap, AffineMap.lineMap_apply_module', dist_eq_norm, dist_eq_norm,
    add_sub_cancel_right, norm_smul, Real.norm_eq_abs]

/-- Injective affine maps preserve distance ratios along every straight line (`x ≠ y`). -/
theorem dist_ratio_affineMap_lineMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →ᵃ[ℝ] F} (hT : Function.Injective T)
    {x y : E} (hxy : x ≠ y) (t : ℝ) :
    dist (T (AffineMap.lineMap x y t)) (T x) / dist (T y) (T x) =
      dist (AffineMap.lineMap x y t) x / dist y x := by
  have h1 : dist (T y) (T x) ≠ 0 := dist_ne_zero.mpr (hT.ne hxy.symm)
  have h2 : dist y x ≠ 0 := dist_ne_zero.mpr hxy.symm
  have hid := dist_affineMap_lineMap (AffineMap.id ℝ E) x y t
  simp only [AffineMap.id_apply] at hid
  rw [dist_affineMap_lineMap T x y t, hid, mul_div_cancel_right₀ _ h1, mul_div_cancel_right₀ _ h2]

/-- `matrixAffineMap A b` fixes the origin if and only if `b = 0`. -/
theorem matrixAffineMap_zero_eq_zero_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N)) :
    matrixAffineMap A b 0 = 0 ↔ b = 0 := by simp

/-- Singular affine transformation counterexample: `A = [[1, 2], [0, 0]]` maps the geometrically
independent triangle `(0, 0), (1, 0), (0, 1)` to three distinct collinear points `(0, 0), (1, 0),
(2, 0)`, refuting unrestricted preservation of geometric independence. -/
theorem not_forall_matrixAffineMap_affineIndependent :
    let a := exampleBasisTriangle
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 0]]
    let b : EuclideanSpace ℝ (Fin 2) := 0
    AffineIndependent ℝ a ∧
      Set.ncard (Set.range (matrixAffineMap A b ∘ a)) = 3 ∧
      ¬ AffineIndependent ℝ (matrixAffineMap A b ∘ a) ∧
      ¬ AffineIndependent ℝ
        ((↑) : (matrixAffineMap A b '' Set.range a) → EuclideanSpace ℝ (Fin 2)) := by
  intro a A b
  have hcomp : matrixAffineMap A b ∘ a = exampleCollinearPoints := by
    ext i r; fin_cases i <;> fin_cases r <;>
      simp [a, A, b, exampleBasisTriangle, exampleCollinearPoints,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hinj : Function.Injective exampleCollinearPoints := fun i j hij ↦ by
    have h0 := congr_arg (fun v ↦ v.ofLp 0) hij
    fin_cases i <;> fin_cases j <;> simp [exampleCollinearPoints] at h0 ⊢
  refine ⟨affineIndependent_exampleBasisTriangle.1, ?_, ?_, ?_⟩
  · rw [hcomp, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [hcomp]; exact not_affineIndependent_exampleCollinearPoints.1
  · rw [← Set.range_comp, hcomp]; intro hset
    exact not_affineIndependent_exampleCollinearPoints.1
      (hset.comp_embedding ⟨Set.rangeFactorization exampleCollinearPoints,
        fun i j h ↦ hinj (congr_arg Subtype.val h)⟩)

/-- Invertible affine transformations (`AffineEquiv`) preserve and reflect geometric independence
of indexed families. -/
theorem affineIndependent_comp_affineEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {n : ℕ} (T : E ≃ᵃ[ℝ] F) (a : Fin (n + 1) → E) :
    AffineIndependent ℝ (T ∘ a) ↔ AffineIndependent ℝ a :=
  T.affineIndependent_iff

/-- Invertible affine transformations (`AffineEquiv`) preserve and reflect geometric independence
of point sets. -/
theorem affineIndependent_image_affineEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (T : E ≃ᵃ[ℝ] F) (S : Set E) :
    AffineIndependent ℝ ((↑) : (T '' S) → F) ↔ AffineIndependent ℝ ((↑) : S → E) :=
  T.affineIndependent_set_of_eq_iff

/-- When `IsUnit A.det`, `matrixAffineMap A b` preserves and reflects geometric independence. -/
theorem affineIndependent_matrixAffineMap_iff_of_isUnit_det {N n : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUnit A.det) (b : EuclideanSpace ℝ (Fin N))
    (a : Fin (n + 1) → EuclideanSpace ℝ (Fin N)) :
    AffineIndependent ℝ (matrixAffineMap A b ∘ a) ↔ AffineIndependent ℝ a := by
  refine (matrixAffineMap A b).affineIndependent_iff fun x y hxy ↦ WithLp.ofLp_injective 2 ?_
  have hmul : A.mulVec x.ofLp = A.mulVec y.ofLp := congr_arg WithLp.ofLp (add_right_cancel hxy)
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  calc
    x.ofLp = (A⁻¹ * A).mulVec x.ofLp := by rw [hinv, Matrix.one_mulVec]
    _ = A⁻¹.mulVec (A.mulVec y.ofLp) := by rw [← Matrix.mulVec_mulVec, hmul]
    _ = y.ofLp := by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- Repaired preservation theorem: when `IsUnit A.det`, `matrixAffineMap A b` preserves geometric
independence. -/
theorem affineIndependent_matrixAffineMap_of_isUnit_det {N n : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUnit A.det) (b : EuclideanSpace ℝ (Fin N))
    {a : Fin (n + 1) → EuclideanSpace ℝ (Fin N)} (ha : AffineIndependent ℝ a) :
    AffineIndependent ℝ (matrixAffineMap A b ∘ a) :=
  (affineIndependent_matrixAffineMap_iff_of_isUnit_det hA b a).mpr ha

/-- Every affine map sends `affineSpan ℝ (Set.range a)` to `affineSpan ℝ (Set.range (T ∘ a))`. -/
theorem affineSubspace_map_affineSpan_range {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {n : ℕ} (T : E →ᵃ[ℝ] F) (a : Fin (n + 1) → E) :
    (affineSpan ℝ (Set.range a)).map T = affineSpan ℝ (Set.range (T ∘ a)) := by
  rw [AffineSubspace.map_span, Set.range_comp]

/-- Set-image formulation: `T '' affineSpan ℝ (Set.range a) = affineSpan ℝ (Set.range (T ∘ a))`. -/
theorem image_affineSpan_range_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {n : ℕ} (T : E →ᵃ[ℝ] F) (a : Fin (n + 1) → E) :
    T '' (affineSpan ℝ (Set.range a) : Set E) = (affineSpan ℝ (Set.range (T ∘ a)) : Set F) := by
  rw [← AffineSubspace.coe_map, affineSubspace_map_affineSpan_range]

/-- Under an invertible affine transformation `T : E ≃ᵃ[ℝ] F`, the image of an $n$-plane is again
an $n$-plane of dimension `n`. -/
theorem finrank_direction_affineSpan_comp_affineEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {n : ℕ} (T : E ≃ᵃ[ℝ] F) {a : Fin (n + 1) → E}
    (ha : AffineIndependent ℝ a) :
    AffineIndependent ℝ (T ∘ a) ∧
      Module.finrank ℝ (affineSpan ℝ (Set.range (T ∘ a))).direction = n :=
  let hTa := (affineIndependent_comp_affineEquiv T a).mpr ha
  ⟨hTa, finrank_direction_affineSpan_eq hTa⟩

end Papers.arxiv_2512_01323

end
