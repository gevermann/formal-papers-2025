module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Yutong Yan, "The predicable
   dance of random walk: local limit theorems on finitely-generated abelian groups",
   arXiv:2507.00399 (v1), https://arxiv.org/abs/2507.00399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Affine Dimension of Subsets and Random Walks on $\mathbb{Z}^k$

This module develops the affine-dimension theory for subsets and probability distributions on
$\mathbb{Z}^k$ together with the finitely-generated abelian group structure and rank-to-dimension
transfer lemmas from Evan Randles and Yutong Yan, *"The predicable dance of random walk: local
limit theorems on finitely-generated abelian groups"*, `arXiv:2507.00399v1`.

## Main declarations

* `Papers.arxiv_2507_00399.intCastVec`: canonical coordinatewise embedding
  $\mathbb{Z}^k \hookrightarrow \mathbb{R}^k$, together with
  `Papers.arxiv_2507_00399.realLinearEquivOfIntAddEquiv` extending an automorphism of
  $\mathbb{Z}^k$ to an $\mathbb{R}$-linear equivalence of $\mathbb{R}^k$.
* `Papers.arxiv_2507_00399.IsRealSetOfDim`, `Papers.arxiv_2507_00399.IsIntSetOfDim`: affine
  dimension of nonempty subsets of $\mathbb{R}^k$ and $\mathbb{Z}^k$, together with `vectorSpan`
  and translated-span equivalences, translation and linear/automorphism invariance, uniqueness,
  dimension bounds, and full-dimensionality hyperplane-avoidance criteria.
* `Papers.arxiv_2507_00399.IsWalkOfDim`, `Papers.arxiv_2507_00399.IsGenuinelyFullDimWalk`:
  dimension and genuine full dimensionality of a probability mass function on $\mathbb{Z}^k$.
* `Papers.arxiv_2507_00399.fg_of_addSubgroup`,
  `Papers.arxiv_2507_00399.finite_torsion_of_fg`,
  `Papers.arxiv_2507_00399.exists_torsion_prod_free_equiv`,
  `Papers.arxiv_2507_00399.finrank_int_eq_zero_iff_finite`,
  `Papers.arxiv_2507_00399.finrank_eq_zero_iff_finite`,
  `Papers.arxiv_2507_00399.finrank_eq_of_finite_quotient`: structure and rank properties of
  finitely-generated additive abelian groups and their subgroups.
* `Papers.arxiv_2507_00399.isIntSetOfDim_snd_image_of_finrank_closure_eq`,
  `Papers.arxiv_2507_00399.isIntSetOfDim_snd_image_of_finrank_closure_sub_eq`: projection onto
  the free factor $\mathbb{Z}^k$ sends a subset generating a rank-$d$ difference subgroup to a
  $d$-dimensional subset of $\mathbb{Z}^k$.
* `Papers.arxiv_2507_00399.isIntSetOfDim_pair_std_basis_fin_two`: non-vacuity and sharpness
  benchmark showing $\{(1, 0), (0, 1)\} \subseteq \mathbb{Z}^2$ has affine dimension $1$.

## Source correspondence

* Definition 3.4: `IsRealSetOfDim`, `IsIntSetOfDim`, `IsWalkOfDim`,
  `IsGenuinelyFullDimWalk`, `isRealSetOfDim_iff_vectorSpan`,
  `isRealSetOfDim_iff_finrank_span_sub`, `isIntSetOfDim_self_iff`,
  `isIntSetOfDim_self_iff_forall_dotProduct_ne_const`.
* Theorem 3.5 (finite-index rank step): `finrank_eq_of_finite_quotient`.
* Lemma 4.8: `exists_torsion_prod_free_equiv`,
  `isIntSetOfDim_snd_image_of_finrank_closure_eq`,
  `isIntSetOfDim_snd_image_of_finrank_closure_sub_eq`.
-/

public section

namespace Papers.arxiv_2507_00399

open scoped Matrix

/-! ### Canonical embedding $\mathbb{Z}^k \hookrightarrow \mathbb{R}^k$ and linear extensions -/

/-- Canonical coordinatewise embedding of `ℤ^k` (`Fin k → ℤ`) into `ℝ^k` (`Fin k → ℝ`). -/
def intCastVec {k : ℕ} (z : Fin k → ℤ) : Fin k → ℝ :=
  fun i ↦ (z i : ℝ)

theorem intCastVec_def {k : ℕ} (z : Fin k → ℤ) :
    intCastVec z = fun i ↦ (z i : ℝ) := by
  rfl

@[simp, grind =]
theorem intCastVec_apply {k : ℕ} (z : Fin k → ℤ) (i : Fin k) :
    intCastVec z i = (z i : ℝ) := by
  rfl

/-- The coordinatewise embedding `intCastVec : (Fin k → ℤ) → (Fin k → ℝ)` is injective. -/
theorem intCastVec_injective (k : ℕ) : Function.Injective (intCastVec (k := k)) := by
  intro x y hxy
  ext i
  exact Int.cast_injective (congrFun hxy i)

@[simp, grind =]
theorem intCastVec_inj {k : ℕ} (x y : Fin k → ℤ) :
    intCastVec x = intCastVec y ↔ x = y :=
  (intCastVec_injective k).eq_iff

@[simp, grind =]
theorem intCastVec_zero (k : ℕ) : intCastVec (0 : Fin k → ℤ) = 0 := by ext i; simp

@[simp, grind =]
theorem intCastVec_add {k : ℕ} (x y : Fin k → ℤ) :
    intCastVec (x + y) = intCastVec x + intCastVec y := by ext i; simp

@[simp, grind =]
theorem intCastVec_neg {k : ℕ} (x : Fin k → ℤ) :
    intCastVec (-x) = -intCastVec x := by ext i; simp

@[simp, grind =]
theorem intCastVec_sub {k : ℕ} (x y : Fin k → ℤ) :
    intCastVec (x - y) = intCastVec x - intCastVec y := by ext i; simp

/-- `intCastVec` commutes with integer scalar multiplication. -/
@[grind =]
theorem intCastVec_zsmul {k : ℕ} (c : ℤ) (x : Fin k → ℤ) :
    intCastVec (c • x) = (c : ℝ) • intCastVec x := by ext i; simp

/-- `intCastVec` commutes with natural-number scalar multiplication. -/
@[grind =]
theorem intCastVec_nsmul {k : ℕ} (n : ℕ) (x : Fin k → ℤ) :
    intCastVec (n • x) = (n : ℝ) • intCastVec x := by ext i; simp

/-- `intCastVec` bundled as a `ℤ`-linear map `(Fin k → ℤ) →ₗ[ℤ] (Fin k → ℝ)`. -/
def intCastVecLinearMap (k : ℕ) : (Fin k → ℤ) →ₗ[ℤ] (Fin k → ℝ) where
  toFun := intCastVec
  map_add' := intCastVec_add
  map_smul' _ _ := by ext i; simp

@[simp, grind =]
theorem intCastVecLinearMap_apply (k : ℕ) (z : Fin k → ℤ) :
    intCastVecLinearMap k z = intCastVec z := by rfl

/-- `intCastVec` commutes with right translation on subsets of `ℤ^k`. -/
theorem intCastVec_image_add {k : ℕ} (S : Set (Fin k → ℤ)) (x₀ : Fin k → ℤ) :
    intCastVec '' ((· + x₀) '' S) = (· + intCastVec x₀) '' (intCastVec '' S) := by
  ext v
  simp only [Set.mem_image, exists_exists_and_eq_and, intCastVec_add]

/-- `intCastVec` commutes with right subtraction on subsets of `ℤ^k`. -/
theorem intCastVec_image_sub {k : ℕ} (S : Set (Fin k → ℤ)) (x₀ : Fin k → ℤ) :
    intCastVec '' ((· - x₀) '' S) = (· - intCastVec x₀) '' (intCastVec '' S) := by
  ext v
  simp only [Set.mem_image, exists_exists_and_eq_and, intCastVec_sub]

private def intAddEquivMatrix {k : ℕ} (Φ : (Fin k → ℤ) ≃+ (Fin k → ℤ)) :
    Matrix (Fin k) (Fin k) ℤ :=
  fun i j ↦ Φ (Pi.single j 1) i

private theorem intAddEquivMatrix_mulVec {k : ℕ} (Φ : (Fin k → ℤ) ≃+ (Fin k → ℤ))
    (z : Fin k → ℤ) : intAddEquivMatrix Φ *ᵥ z = Φ z := by
  have hz : z = ∑ j : Fin k, z j • Pi.single j (1 : ℤ) := by ext i; simp [Pi.single_apply]
  ext i
  conv_rhs => rw [hz, map_sum]
  simp_rw [map_zsmul]
  simp only [intAddEquivMatrix, Matrix.mulVec, dotProduct, Finset.sum_apply, zsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem intAddEquivMatrix_mul_symm {k : ℕ} (Φ : (Fin k → ℤ) ≃+ (Fin k → ℤ)) :
    intAddEquivMatrix Φ * intAddEquivMatrix Φ.symm = 1 := by
  ext i j
  have h := congrFun (intAddEquivMatrix_mulVec Φ (fun r ↦ intAddEquivMatrix Φ.symm r j)) i
  have hrhs : Φ (fun r ↦ intAddEquivMatrix Φ.symm r j) = Pi.single j 1 :=
    Φ.apply_symm_apply (Pi.single j 1)
  rw [hrhs] at h
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
    eq_comm] using h

/-- Extension of an additive group automorphism `Φ` of `ℤ^k` to an `ℝ`-linear equivalence of
`ℝ^k` with the same integer matrix in the standard coordinate basis. -/
noncomputable def realLinearEquivOfIntAddEquiv {k : ℕ}
    (Φ : (Fin k → ℤ) ≃+ (Fin k → ℤ)) : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
  let A : Matrix (Fin k) (Fin k) ℝ := (Int.castRingHom ℝ).mapMatrix (intAddEquivMatrix Φ)
  let B : Matrix (Fin k) (Fin k) ℝ := (Int.castRingHom ℝ).mapMatrix (intAddEquivMatrix Φ.symm)
  have hAB : A * B = 1 := by
    dsimp [A, B]
    rw [← map_mul, intAddEquivMatrix_mul_symm, map_one]
  have hBA : B * A = 1 := by
    have hsymm : intAddEquivMatrix Φ.symm * intAddEquivMatrix Φ = 1 := by
      simpa using intAddEquivMatrix_mul_symm Φ.symm
    dsimp [A, B]
    rw [← map_mul, hsymm, map_one]
  LinearEquiv.ofLinearMap
    (Matrix.toLin' A)
    (Matrix.toLin' B)
    (by rw [← Matrix.toLin'_mul, hAB, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, hBA, Matrix.toLin'_one])

@[simp, grind =]
theorem realLinearEquivOfIntAddEquiv_intCastVec {k : ℕ}
    (Φ : (Fin k → ℤ) ≃+ (Fin k → ℤ)) (z : Fin k → ℤ) :
    realLinearEquivOfIntAddEquiv Φ (intCastVec z) = intCastVec (Φ z) := by
  ext i
  change (((intAddEquivMatrix Φ).map (Int.castRingHom ℝ)).mulVec (intCastVec z)) i = (Φ z i : ℝ)
  have hcast := RingHom.map_mulVec (Int.castRingHom ℝ) (intAddEquivMatrix Φ) z i
  rw [intAddEquivMatrix_mulVec] at hcast
  exact hcast.symm

@[simp, grind =]
theorem realLinearEquivOfIntAddEquiv_symm_intCastVec {k : ℕ}
    (Φ : (Fin k → ℤ) ≃+ (Fin k → ℤ)) (z : Fin k → ℤ) :
    (realLinearEquivOfIntAddEquiv Φ).symm (intCastVec z) = intCastVec (Φ.symm z) := by
  apply (realLinearEquivOfIntAddEquiv Φ).injective
  simp

/-- For any characteristic-zero field `K`, the `K`-span of the coordinatewise cast of an integer
subset `Y ⊆ ℤ^k` has dimension equal to the `ℤ`-rank of `Submodule.span ℤ Y`. -/
theorem finrank_field_span_intCast_eq (K : Type*) [Field K] [CharZero K] {k : ℕ}
    (Y : Set (Fin k → ℤ)) :
    Module.finrank K (Submodule.span K ((fun z : Fin k → ℤ ↦ fun i ↦ (z i : K)) '' Y)) =
      Module.finrank ℤ (Submodule.span ℤ Y) := by
  set L : Submodule ℤ (Fin k → ℤ) := Submodule.span ℤ Y
  set b := Module.finBasis ℤ L
  let castLin : (Fin k → ℤ) →ₗ[ℤ] (Fin k → K) :=
    { toFun := fun z i ↦ (z i : K)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  let v : Fin (Module.finrank ℤ L) → (Fin k → K) := fun i ↦ castLin (b i : Fin k → ℤ)
  have hli_int : LinearIndependent ℤ (fun i ↦ (b i : Fin k → ℤ)) :=
    b.linearIndependent.map' L.subtype L.ker_subtype
  have hli_K : LinearIndependent K v :=
    (linearIndependent_algebraMap_comp_iff
      (R := ℤ) (S := K) (v := fun i ↦ (b i : Fin k → ℤ))).2 hli_int
  have hspan_b : Submodule.span ℤ (Set.range fun i ↦ (b i : Fin k → ℤ)) = L := by
    rw [Set.range_comp' Subtype.val b, ← L.coe_subtype, Submodule.span_image, b.span_eq,
      Submodule.map_subtype_top]
  have hspan_eq : Submodule.span K (castLin '' Y) = Submodule.span K (Set.range v) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨y, hy, rfl⟩
      have hyL : y ∈ Submodule.span ℤ (Set.range fun i ↦ (b i : Fin k → ℤ)) := by
        rw [hspan_b]
        exact Submodule.subset_span hy
      have himg := Submodule.apply_mem_span_image_of_mem_span castLin hyL
      rw [← Set.range_comp'] at himg
      exact Submodule.span_le_restrictScalars ℤ K _ himg
    · rintro _ ⟨i, rfl⟩
      exact Submodule.span_le_restrictScalars ℤ K _
        (Submodule.apply_mem_span_image_of_mem_span castLin (b i).2)
  change Module.finrank K (Submodule.span K (castLin '' Y)) = _
  rw [hspan_eq, finrank_span_eq_card hli_K, Fintype.card_fin]

/-- Real span of the `ℝ^k` embedding of an integer subset has the same rank as its `ℤ`-span. -/
theorem finrank_real_span_intCastVec_eq {k : ℕ} (Y : Set (Fin k → ℤ)) :
    Module.finrank ℝ (Submodule.span ℝ (intCastVec '' Y)) =
      Module.finrank ℤ (Submodule.span ℤ Y) :=
  finrank_field_span_intCast_eq ℝ Y

/-! ### Definition 3.4: Affine dimension of sets and random walks -/

/-- A subset `S ⊆ ℝ^k` is `d`-dimensional if `S` is nonempty and is contained in some
`d`-dimensional affine subspace `A` of `ℝ^k`, but in no proper affine subspace of `A`. -/
def IsRealSetOfDim {k : ℕ} (S : Set (Fin k → ℝ)) (d : ℕ) : Prop :=
  S.Nonempty ∧ ∃ A : AffineSubspace ℝ (Fin k → ℝ),
    S ⊆ (A : Set (Fin k → ℝ)) ∧ Module.finrank ℝ A.direction = d ∧
      ∀ B : AffineSubspace ℝ (Fin k → ℝ), S ⊆ (B : Set (Fin k → ℝ)) → ¬ B < A

theorem isRealSetOfDim_def {k : ℕ} (S : Set (Fin k → ℝ)) (d : ℕ) :
    IsRealSetOfDim S d ↔
      S.Nonempty ∧ ∃ A : AffineSubspace ℝ (Fin k → ℝ),
        S ⊆ (A : Set (Fin k → ℝ)) ∧ Module.finrank ℝ A.direction = d ∧
          ∀ B : AffineSubspace ℝ (Fin k → ℝ), S ⊆ (B : Set (Fin k → ℝ)) → ¬ B < A := by
  rfl

/-- A subset `S ⊆ ℝ^k` is `d`-dimensional if and only if `S` is nonempty and `vectorSpan ℝ S`
has dimension `d`, since `affineSpan ℝ S` is the unique minimal affine subspace containing `S`. -/
theorem isRealSetOfDim_iff_vectorSpan {k : ℕ} (S : Set (Fin k → ℝ)) (d : ℕ) :
    IsRealSetOfDim S d ↔ S.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ S) = d := by
  constructor
  · rintro ⟨hS, A, hSA, hdim, hmin⟩
    have hle : affineSpan ℝ S ≤ A := affineSpan_le.mpr hSA
    have hnotlt : ¬ affineSpan ℝ S < A := hmin (affineSpan ℝ S) (subset_affineSpan ℝ S)
    have heq : affineSpan ℝ S = A := hle.eq_of_not_lt hnotlt
    rw [← direction_affineSpan, heq]
    exact ⟨hS, hdim⟩
  · rintro ⟨hS, hdim⟩
    refine ⟨hS, affineSpan ℝ S, subset_affineSpan ℝ S, ?_, fun B hSB ↦ ?_⟩
    · rwa [direction_affineSpan]
    · exact not_lt_of_ge (affineSpan_le.mpr hSB)

/-- For any basepoint `x₀ ∈ S`, `S ⊆ ℝ^k` is `d`-dimensional if and only if the linear subspace
spanned by `S - x₀` has dimension `d`. -/
theorem isRealSetOfDim_iff_finrank_span_sub {k : ℕ} {S : Set (Fin k → ℝ)}
    {x₀ : Fin k → ℝ} (hx₀ : x₀ ∈ S) (d : ℕ) :
    IsRealSetOfDim S d ↔ Module.finrank ℝ (Submodule.span ℝ ((· - x₀) '' S)) = d := by
  rw [isRealSetOfDim_iff_vectorSpan, vectorSpan_eq_span_vsub_set_right ℝ hx₀]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨x₀, hx₀⟩, h⟩⟩

/-- Every `d`-dimensional subset of `ℝ^k` is nonempty. -/
theorem IsRealSetOfDim.nonempty {k d : ℕ} {S : Set (Fin k → ℝ)} (h : IsRealSetOfDim S d) :
    S.Nonempty :=
  h.1

/-- The affine dimension of a subset of `ℝ^k` is unique. -/
theorem IsRealSetOfDim.eq {k d₁ d₂ : ℕ} {S : Set (Fin k → ℝ)}
    (h₁ : IsRealSetOfDim S d₁) (h₂ : IsRealSetOfDim S d₂) : d₁ = d₂ := by
  rw [isRealSetOfDim_iff_vectorSpan] at h₁ h₂
  exact h₁.2.symm.trans h₂.2

/-- Every `d`-dimensional subset of `ℝ^k` satisfies `d ≤ k`. -/
theorem IsRealSetOfDim.le {k d : ℕ} {S : Set (Fin k → ℝ)} (h : IsRealSetOfDim S d) :
    d ≤ k := by
  rw [isRealSetOfDim_iff_vectorSpan] at h
  calc d = Module.finrank ℝ (vectorSpan ℝ S) := h.2.symm
    _ ≤ Module.finrank ℝ (Fin k → ℝ) := Submodule.finrank_le _
    _ = k := by simp

/-- A subset of `ℝ^k` is `0`-dimensional if and only if it is a singleton. -/
theorem isRealSetOfDim_zero_iff {k : ℕ} (S : Set (Fin k → ℝ)) :
    IsRealSetOfDim S 0 ↔ ∃ x₀, S = {x₀} := by
  constructor
  · intro h
    obtain ⟨x₀, hx₀⟩ := h.nonempty
    rw [isRealSetOfDim_iff_finrank_span_sub hx₀, Submodule.finrank_eq_zero,
      Submodule.span_eq_bot] at h
    refine ⟨x₀, Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr hx₀)⟩
    have hx0 : x - x₀ = 0 := h (x - x₀) ⟨x, hx, rfl⟩
    exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp hx0)
  · rintro ⟨x₀, rfl⟩
    rw [isRealSetOfDim_iff_finrank_span_sub (Set.mem_singleton x₀)]
    simp

/-- Affine dimension in `ℝ^k` is invariant under right translation. -/
theorem isRealSetOfDim_image_add_right {k : ℕ} (S : Set (Fin k → ℝ)) (v : Fin k → ℝ) (d : ℕ) :
    IsRealSetOfDim ((· + v) '' S) d ↔ IsRealSetOfDim S d := by
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS
    rw [isRealSetOfDim_iff_finrank_span_sub (Set.mem_image_of_mem (· + v) hx₀),
      isRealSetOfDim_iff_finrank_span_sub hx₀]
    have himg : (· - (x₀ + v)) '' ((· + v) '' S) = (· - x₀) '' S := by
      ext y
      simp only [Set.mem_image, exists_exists_and_eq_and, add_sub_add_right_eq_sub]
    rw [himg]
  · simp [IsRealSetOfDim, Set.not_nonempty_iff_eq_empty.mp hS]

/-- Affine dimension in `ℝ^k` is invariant under left translation. -/
theorem isRealSetOfDim_image_add_left {k : ℕ} (S : Set (Fin k → ℝ)) (v : Fin k → ℝ) (d : ℕ) :
    IsRealSetOfDim ((v + ·) '' S) d ↔ IsRealSetOfDim S d := by
  have hcomm : (v + ·) '' S = (· + v) '' S := by
    ext y
    simp [add_comm]
  rw [hcomm, isRealSetOfDim_image_add_right]

@[simp]
theorem isRealSetOfDim_image_sub_right {k : ℕ} (S : Set (Fin k → ℝ)) (v : Fin k → ℝ) (d : ℕ) :
    IsRealSetOfDim ((· - v) '' S) d ↔ IsRealSetOfDim S d := by
  have hsub : (· - v) '' S = (· + (-v)) '' S := by
    ext y
    simp [sub_eq_add_neg]
  rw [hsub, isRealSetOfDim_image_add_right]

/-- Affine dimension in `ℝ^k` is invariant under `ℝ`-linear equivalences. -/
@[simp, grind =]
theorem isRealSetOfDim_image_linearEquiv {k m : ℕ}
    (L : (Fin k → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) (S : Set (Fin k → ℝ)) (d : ℕ) :
    IsRealSetOfDim (L '' S) d ↔ IsRealSetOfDim S d := by
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS
    rw [isRealSetOfDim_iff_finrank_span_sub (Set.mem_image_of_mem L hx₀),
      isRealSetOfDim_iff_finrank_span_sub hx₀]
    have himg : (· - L x₀) '' (L '' S) = L.toLinearMap '' ((· - x₀) '' S) := by
      ext y
      simp only [Set.mem_image, exists_exists_and_eq_and, LinearEquiv.coe_coe, map_sub]
    rw [himg, ← LinearMap.map_span, LinearEquiv.finrank_map_eq]
  · simp [IsRealSetOfDim, Set.not_nonempty_iff_eq_empty.mp hS]

/-- A subset `S ⊆ ℝ^k` has full dimension `k` if and only if `S` is nonempty and is not
contained in any proper affine subspace of `ℝ^k`. -/
theorem isRealSetOfDim_self_iff {k : ℕ} (S : Set (Fin k → ℝ)) :
    IsRealSetOfDim S k ↔
      S.Nonempty ∧ ∀ A : AffineSubspace ℝ (Fin k → ℝ), S ⊆ (A : Set (Fin k → ℝ)) → A = ⊤ := by
  rw [isRealSetOfDim_iff_vectorSpan]
  constructor
  · rintro ⟨hS, hdim⟩
    refine ⟨hS, fun A hSA ↦ ?_⟩
    have htop : vectorSpan ℝ S = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      simpa using hdim
    have hspan_top : affineSpan ℝ S = ⊤ := by
      rw [← AffineSubspace.direction_eq_top_iff_of_nonempty (hS.mono (subset_affineSpan ℝ S)),
        direction_affineSpan]
      exact htop
    exact top_unique (hspan_top ▸ affineSpan_le.mpr hSA)
  · rintro ⟨hS, hall⟩
    have hspan_top : affineSpan ℝ S = ⊤ := hall (affineSpan ℝ S) (subset_affineSpan ℝ S)
    rw [← direction_affineSpan, hspan_top, AffineSubspace.direction_top]
    exact ⟨hS, by simp⟩

/-- A subset `S ⊆ ℤ^k` is `d`-dimensional if its canonical image `intCastVec '' S ⊆ ℝ^k` is
`d`-dimensional. -/
def IsIntSetOfDim {k : ℕ} (S : Set (Fin k → ℤ)) (d : ℕ) : Prop :=
  IsRealSetOfDim (intCastVec '' S) d

theorem isIntSetOfDim_def {k : ℕ} (S : Set (Fin k → ℤ)) (d : ℕ) :
    IsIntSetOfDim S d ↔ IsRealSetOfDim (intCastVec '' S) d := by
  rfl

theorem isIntSetOfDim_iff_vectorSpan {k : ℕ} (S : Set (Fin k → ℤ)) (d : ℕ) :
    IsIntSetOfDim S d ↔ S.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ (intCastVec '' S)) = d := by
  rw [isIntSetOfDim_def, isRealSetOfDim_iff_vectorSpan, Set.image_nonempty]

/-- For any `x₀ ∈ S`, `S ⊆ ℤ^k` is `d`-dimensional if and only if the real span of the embedded
difference set `S - x₀` has dimension `d`. -/
theorem isIntSetOfDim_iff_finrank_span_sub {k : ℕ} {S : Set (Fin k → ℤ)}
    {x₀ : Fin k → ℤ} (hx₀ : x₀ ∈ S) (d : ℕ) :
    IsIntSetOfDim S d ↔
      Module.finrank ℝ (Submodule.span ℝ (intCastVec '' ((· - x₀) '' S))) = d := by
  rw [isIntSetOfDim_def,
    isRealSetOfDim_iff_finrank_span_sub (Set.mem_image_of_mem intCastVec hx₀) d,
    intCastVec_image_sub]

/-- For any `x₀ ∈ S`, `S ⊆ ℤ^k` is `d`-dimensional if and only if the `ℤ`-submodule generated by
`S - x₀` in `ℤ^k` has rank `d`. -/
theorem isIntSetOfDim_iff_finrank_int_span_sub {k : ℕ} {S : Set (Fin k → ℤ)}
    {x₀ : Fin k → ℤ} (hx₀ : x₀ ∈ S) (d : ℕ) :
    IsIntSetOfDim S d ↔ Module.finrank ℤ (Submodule.span ℤ ((· - x₀) '' S)) = d := by
  rw [isIntSetOfDim_iff_finrank_span_sub hx₀ d, finrank_real_span_intCastVec_eq]

/-- Every `d`-dimensional subset of `ℤ^k` is nonempty. -/
theorem IsIntSetOfDim.nonempty {k d : ℕ} {S : Set (Fin k → ℤ)} (h : IsIntSetOfDim S d) :
    S.Nonempty := by
  simpa using IsRealSetOfDim.nonempty h

/-- The dimension of a subset of `ℤ^k` is unique. -/
theorem IsIntSetOfDim.eq {k d₁ d₂ : ℕ} {S : Set (Fin k → ℤ)}
    (h₁ : IsIntSetOfDim S d₁) (h₂ : IsIntSetOfDim S d₂) : d₁ = d₂ :=
  IsRealSetOfDim.eq h₁ h₂

/-- Every `d`-dimensional subset of `ℤ^k` satisfies `d ≤ k`. -/
theorem IsIntSetOfDim.le {k d : ℕ} {S : Set (Fin k → ℤ)} (h : IsIntSetOfDim S d) :
    d ≤ k :=
  IsRealSetOfDim.le h

/-- A subset of `ℤ^k` is `0`-dimensional if and only if it is a singleton. -/
theorem isIntSetOfDim_zero_iff {k : ℕ} (S : Set (Fin k → ℤ)) :
    IsIntSetOfDim S 0 ↔ ∃ x₀, S = {x₀} := by
  rw [isIntSetOfDim_def, isRealSetOfDim_zero_iff]
  constructor
  · rintro ⟨v₀, hv₀⟩
    have hmem : v₀ ∈ intCastVec '' S := hv₀ ▸ Set.mem_singleton v₀
    obtain ⟨x₀, hx₀, rfl⟩ := hmem
    refine ⟨x₀, Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr hx₀)⟩
    have himg : intCastVec x ∈ ({intCastVec x₀} : Set (Fin k → ℝ)) :=
      hv₀ ▸ Set.mem_image_of_mem intCastVec hx
    exact Set.mem_singleton_iff.mpr (intCastVec_injective k (Set.mem_singleton_iff.mp himg))
  · rintro ⟨x₀, rfl⟩
    exact ⟨intCastVec x₀, by simp⟩

/-- Dimension of a subset of `ℤ^k` is invariant under right translation. -/
theorem isIntSetOfDim_image_add_right {k : ℕ} (S : Set (Fin k → ℤ)) (v : Fin k → ℤ) (d : ℕ) :
    IsIntSetOfDim ((· + v) '' S) d ↔ IsIntSetOfDim S d := by
  rw [isIntSetOfDim_def, intCastVec_image_add, isRealSetOfDim_image_add_right,
    ← isIntSetOfDim_def]

/-- Dimension of a subset of `ℤ^k` is invariant under left translation. -/
theorem isIntSetOfDim_image_add_left {k : ℕ} (S : Set (Fin k → ℤ)) (v : Fin k → ℤ) (d : ℕ) :
    IsIntSetOfDim ((v + ·) '' S) d ↔ IsIntSetOfDim S d := by
  have hcomm : (v + ·) '' S = (· + v) '' S := by
    ext y
    simp [add_comm]
  rw [hcomm, isIntSetOfDim_image_add_right]

@[simp]
theorem isIntSetOfDim_image_sub_right {k : ℕ} (S : Set (Fin k → ℤ)) (v : Fin k → ℤ) (d : ℕ) :
    IsIntSetOfDim ((· - v) '' S) d ↔ IsIntSetOfDim S d := by
  rw [isIntSetOfDim_def, intCastVec_image_sub, isRealSetOfDim_image_sub_right,
    ← isIntSetOfDim_def]

/-- Dimension of a subset of `ℤ^k` is invariant under group automorphisms of `ℤ^k`. -/
@[simp, grind =]
theorem isIntSetOfDim_aut_iff {k : ℕ} (Φ : (Fin k → ℤ) ≃+ (Fin k → ℤ))
    (S : Set (Fin k → ℤ)) (d : ℕ) :
    IsIntSetOfDim (Φ '' S) d ↔ IsIntSetOfDim S d := by
  rw [isIntSetOfDim_def, isIntSetOfDim_def]
  have himg : intCastVec '' (Φ '' S) = realLinearEquivOfIntAddEquiv Φ '' (intCastVec '' S) := by
    ext v
    simp only [Set.mem_image, exists_exists_and_eq_and, realLinearEquivOfIntAddEquiv_intCastVec]
  rw [himg, isRealSetOfDim_image_linearEquiv]

/-- Full-dimensionality ($d = k$) of `S ⊆ ℤ^k` is equivalent to `S` being nonempty and not
contained in any proper affine subspace of `ℝ^k`. -/
theorem isIntSetOfDim_self_iff {k : ℕ} (S : Set (Fin k → ℤ)) :
    IsIntSetOfDim S k ↔
      S.Nonempty ∧
        ∀ A : AffineSubspace ℝ (Fin k → ℝ), intCastVec '' S ⊆ (A : Set (Fin k → ℝ)) → A = ⊤ := by
  rw [isIntSetOfDim_def, isRealSetOfDim_self_iff, Set.image_nonempty]

/-- Linear functional `v ↦ η ⬝ᵥ v` on `ℝ^k`. -/
private def dotProductLinear {k : ℕ} (η : Fin k → ℝ) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun v := dotProduct η v
  map_add' u v := dotProduct_add η u v
  map_smul' c v := by simp [dotProduct_smul]

/-- Hyperplane-avoidance characterization of genuine full dimensionality: `S ⊆ ℤ^k` is
`k`-dimensional if and only if `S` is nonempty and no nonzero covector `η ∈ ℝ^k` is constant
on `S`. -/
theorem isIntSetOfDim_self_iff_forall_dotProduct_ne_const {k : ℕ} (S : Set (Fin k → ℤ)) :
    IsIntSetOfDim S k ↔
      S.Nonempty ∧
        ∀ η : Fin k → ℝ, η ≠ 0 → ∀ c : ℝ, ¬ ∀ x ∈ S, dotProduct η (intCastVec x) = c := by
  constructor
  · intro hS
    refine ⟨hS.nonempty, fun η hη c hconst ↦ hη ?_⟩
    obtain ⟨x₀, hx₀⟩ := hS.nonempty
    have hle : Submodule.span ℝ (intCastVec '' ((· - x₀) '' S)) ≤
        LinearMap.ker (dotProductLinear η) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, intCastVec_sub]
      change dotProduct η (intCastVec x - intCastVec x₀) = 0
      rw [dotProduct_sub, hconst x hx, hconst x₀ hx₀, sub_self]
    have hdim := (isIntSetOfDim_iff_finrank_span_sub hx₀ k).mp hS
    have hspan_top : Submodule.span ℝ (intCastVec '' ((· - x₀) '' S)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      simpa using hdim
    have hker_top : LinearMap.ker (dotProductLinear η) = ⊤ := top_unique (hspan_top ▸ hle)
    have hself : dotProduct η η = 0 :=
      LinearMap.mem_ker.mp (hker_top ▸ Submodule.mem_top : η ∈ _)
    have hall : ∀ i : Fin k, η i * η i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (η j))).mp hself
        i (Finset.mem_univ i)
    ext i
    exact mul_self_eq_zero.mp (hall i)
  · rintro ⟨⟨x₀, hx₀⟩, havoid⟩
    rw [isIntSetOfDim_iff_finrank_span_sub hx₀]
    set W : Submodule ℝ (Fin k → ℝ) := Submodule.span ℝ (intCastVec '' ((· - x₀) '' S))
    suffices hW : W = ⊤ by
      rw [hW, finrank_top]
      simp
    by_contra hW_ne
    obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
      by_contra! hall
      exact hW_ne (eq_top_iff.mpr fun x _ ↦ hall x)
    obtain ⟨g, hgv, hgW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
    let η : Fin k → ℝ := fun i ↦ g (Pi.single i 1)
    have hg_eq (u : Fin k → ℝ) : g u = dotProduct η u := by
      have hu : u = ∑ i : Fin k, u i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hu, map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, η]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hη_ne : η ≠ 0 := by
      intro h0
      apply hgv
      rw [hg_eq, h0, zero_dotProduct]
    refine havoid η hη_ne (dotProduct η (intCastVec x₀)) fun x hx ↦ ?_
    have hmem : intCastVec (x - x₀) ∈ W :=
      Submodule.subset_span ⟨x - x₀, ⟨x, hx, rfl⟩, rfl⟩
    have hg0 : g (intCastVec (x - x₀)) = 0 := by
      have hm := Submodule.mem_map_of_mem (f := g) hmem
      rwa [hgW, Submodule.mem_bot] at hm
    rw [hg_eq, intCastVec_sub, dotProduct_sub, sub_eq_zero] at hg0
    exact hg0

/-- If `S ⊆ ℤ^k` is genuinely `k`-dimensional, no nonzero covector `η ∈ ℝ^k` is orthogonal to
`S - μ` for any shift `μ ∈ ℝ^k`. -/
theorem IsIntSetOfDim.exists_dotProduct_sub_ne_zero {k : ℕ} {S : Set (Fin k → ℤ)}
    (hS : IsIntSetOfDim S k) (μ : Fin k → ℝ) {η : Fin k → ℝ} (hη : η ≠ 0) :
    ∃ x ∈ S, dotProduct η (intCastVec x - μ) ≠ 0 := by
  by_contra! hall
  refine ((isIntSetOfDim_self_iff_forall_dotProduct_ne_const S).mp hS).2 η hη
    (dotProduct η μ) fun x hx ↦ ?_
  have hx0 := hall x hx
  rwa [dotProduct_sub, sub_eq_zero] at hx0

/-- A probability distribution `p` on `ℤ^k` drives a `d`-dimensional random walk if its support
`p.support ⊆ ℤ^k` is `d`-dimensional. -/
def IsWalkOfDim {k : ℕ} (p : PMF (Fin k → ℤ)) (d : ℕ) : Prop :=
  IsIntSetOfDim p.support d

theorem isWalkOfDim_def {k : ℕ} (p : PMF (Fin k → ℤ)) (d : ℕ) :
    IsWalkOfDim p d ↔ IsIntSetOfDim p.support d := by
  rfl

@[simp, grind =]
theorem isWalkOfDim_iff {k : ℕ} (p : PMF (Fin k → ℤ)) (d : ℕ) :
    IsWalkOfDim p d ↔ IsIntSetOfDim p.support d := by
  rfl

/-- A probability distribution `p` on `ℤ^k` drives a genuinely `k`-dimensional random walk if its
support has full dimension `k` in `ℝ^k`. -/
def IsGenuinelyFullDimWalk {k : ℕ} (p : PMF (Fin k → ℤ)) : Prop :=
  IsWalkOfDim p k

theorem isGenuinelyFullDimWalk_def {k : ℕ} (p : PMF (Fin k → ℤ)) :
    IsGenuinelyFullDimWalk p ↔ IsWalkOfDim p k := by
  rfl

@[simp, grind =]
theorem isGenuinelyFullDimWalk_iff {k : ℕ} (p : PMF (Fin k → ℤ)) :
    IsGenuinelyFullDimWalk p ↔ IsIntSetOfDim p.support k := by
  rfl

/-! ### Structure of FG abelian groups and Lemma 4.8 -/

section FGAbelianGroup

/-- Every subgroup of a finitely-generated additive abelian group is finitely generated. -/
theorem fg_of_addSubgroup {G : Type*} [AddCommGroup G] [AddGroup.FG G] (H : AddSubgroup G) :
    AddGroup.FG H := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr ‹AddGroup.FG G›
  have hsub : H.toIntSubmodule.FG := IsNoetherian.noetherian H.toIntSubmodule
  have hH : H.FG := Submodule.fg_toAddSubgroup hsub
  exact (AddGroup.fg_iff_addSubgroup_fg H).mpr hH

/-- The torsion subgroup of a finitely-generated additive abelian group is finite. -/
theorem finite_torsion_of_fg (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    Finite (AddCommGroup.torsion G) := by
  have := fg_of_addSubgroup (AddCommGroup.torsion G)
  refine AddCommGroup.finite_of_fg_isAddTorsion (AddCommGroup.torsion G) fun x ↦ ?_
  have hx : IsOfFinAddOrder (x : G) := x.2
  obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, Subtype.ext hn0⟩

/-- Structure isomorphism for finitely-generated additive abelian groups: `G` splits as the
product of its torsion subgroup and `ℤ^r`, where `r = Module.finrank ℤ G`. -/
theorem exists_torsion_prod_free_equiv (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    Nonempty (G ≃+ (AddCommGroup.torsion G) × (Fin (Module.finrank ℤ G) → ℤ)) := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr ‹AddGroup.FG G›
  let T : Submodule ℤ G := Submodule.torsion ℤ G
  let q : G →ₗ[ℤ] G ⧸ T := T.mkQ
  obtain ⟨f, hf⟩ := Module.projective_lifting_property q LinearMap.id T.mkQ_surjective
  have hqf (y : G ⧸ T) : q (f y) = y := by
    simpa using DFunLike.congr_fun hf y
  have hmem (x : G) : x - f (q x) ∈ T := by
    have hker : x - f (q x) ∈ LinearMap.ker q := by
      rw [LinearMap.mem_ker, map_sub, hqf, sub_self]
    rwa [Submodule.ker_mkQ] at hker
  let hsplit : G ≃+ T × (G ⧸ T) :=
    { toFun := fun x ↦ (⟨x - f (q x), hmem x⟩, q x)
      invFun := fun p ↦ p.1.1 + f p.2
      left_inv := fun x ↦ by simp
      right_inv := by
        rintro ⟨⟨t, ht⟩, y⟩
        have hqt : q t = 0 := by
          have hk : t ∈ LinearMap.ker q := by rwa [Submodule.ker_mkQ]
          exact LinearMap.mem_ker.mp hk
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (t + f y) - f (q (t + f y)) = t
          rw [map_add, hqt, zero_add, hqf, add_sub_cancel_right]
        · change q (t + f y) = y
          rw [map_add, hqt, zero_add, hqf]
      map_add' := fun x₁ x₂ ↦ by
        refine Prod.ext (Subtype.ext ?_) (map_add q x₁ x₂)
        change (x₁ + x₂) - f (q (x₁ + x₂)) = (x₁ - f (q x₁)) + (x₂ - f (q x₂))
        rw [map_add, map_add]
        abel }
  have hrank : Module.finrank ℤ (G ⧸ T) = Module.finrank ℤ G :=
    finrank_quotient_eq_of_le_torsion le_rfl
  let b : Module.Basis (Fin (Module.finrank ℤ (G ⧸ T))) ℤ (G ⧸ T) := Module.finBasis ℤ (G ⧸ T)
  let eIdx : (Fin (Module.finrank ℤ (G ⧸ T)) → ℤ) ≃+ (Fin (Module.finrank ℤ G) → ℤ) :=
    { toEquiv := Equiv.arrowCongr (finCongr hrank) (Equiv.refl ℤ)
      map_add' := fun _ _ ↦ by ext; rfl }
  let eQ : (G ⧸ T) ≃+ (Fin (Module.finrank ℤ G) → ℤ) := b.equivFun.toAddEquiv.trans eIdx
  have hT_eq : ∀ x : G, x ∈ T ↔ x ∈ AddCommGroup.torsion G := fun x ↦ by
    have := congrArg (x ∈ ·) Submodule.torsion_int
    exact Eq.to_iff this
  let eT : T ≃+ AddCommGroup.torsion G :=
    { toEquiv := Equiv.subtypeEquivRight hT_eq
      map_add' := fun _ _ ↦ rfl }
  exact ⟨hsplit.trans (eT.prodCongr eQ)⟩

/-- A finitely-generated additive abelian group has rank zero if and only if it is finite. -/
theorem finrank_int_eq_zero_iff_finite (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    Module.finrank ℤ G = 0 ↔ Finite G := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr ‹AddGroup.FG G›
  rw [Module.finrank_eq_zero_iff_isTorsion, ← isAddTorsion_iff_isTorsion_int]
  exact ⟨AddCommGroup.finite_of_fg_isAddTorsion G, fun _ x ↦ isOfFinAddOrder_of_finite x⟩

/-- A subgroup `H` of a finitely-generated additive abelian group has `ℤ`-rank `0` if and only if
`H` is finite. -/
theorem finrank_eq_zero_iff_finite {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (H : AddSubgroup G) :
    Module.finrank ℤ H = 0 ↔ Finite H := by
  have := fg_of_addSubgroup H
  exact finrank_int_eq_zero_iff_finite H

/-- A finite-index subgroup `H` of a finitely-generated additive abelian group `G` has the same
`ℤ`-rank as `G`. -/
theorem finrank_eq_of_finite_quotient {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (H : AddSubgroup G) (hfin : Finite (G ⧸ H)) :
    Module.finrank ℤ H = Module.finrank ℤ G := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr ‹AddGroup.FG G›
  set N : Submodule ℤ G := H.toIntSubmodule
  have hqfin : Finite (G ⧸ N) := hfin
  have hqtors : Module.IsTorsion ℤ (G ⧸ N) := by
    rw [← isAddTorsion_iff_isTorsion_int]
    intro x
    exact isOfFinAddOrder_of_finite x
  have hq0 : Module.finrank ℤ (G ⧸ N) = 0 := hqtors.finrank_eq_zero
  have hsum := N.finrank_quotient_add_finrank
  rw [hq0, zero_add] at hsum
  exact hsum

/-- Projecting a subset `X ⊆ G` containing `0` along an isomorphism
`ψ : G ≃+ Tor(G) × ℤ^k` onto `ℤ^k` produces a subset whose affine dimension equals the `ℤ`-rank of
the subgroup generated by `X`. -/
theorem isIntSetOfDim_snd_image_of_finrank_closure_eq {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    {k d : ℕ} (ψ : G ≃+ (AddCommGroup.torsion G) × (Fin k → ℤ))
    {X : Set G} (h0 : (0 : G) ∈ X) (hrank : Module.finrank ℤ (AddSubgroup.closure X) = d) :
    IsIntSetOfDim ((Prod.snd ∘ ψ) '' X) d := by
  have hfin_tor : Finite (AddCommGroup.torsion G) := finite_torsion_of_fg G
  set Y : Set (Fin k → ℤ) := (Prod.snd ∘ ψ) '' X
  have h0Y : (0 : Fin k → ℤ) ∈ Y := ⟨0, h0, by simp⟩
  have hY_sub : (· - (0 : Fin k → ℤ)) '' Y = Y := by simp
  rw [isIntSetOfDim_iff_finrank_int_span_sub h0Y, hY_sub]
  let π : G →ₗ[ℤ] (Fin k → ℤ) :=
    ((AddMonoidHom.snd (AddCommGroup.torsion G) (Fin k → ℤ)).comp ψ.toAddMonoidHom).toIntLinearMap
  set H : Submodule ℤ G := (AddSubgroup.closure X).toIntSubmodule
  have hH_span : H = Submodule.span ℤ X := by
    rw [← Submodule.toAddSubgroup_inj, Submodule.span_int_eq_addSubgroupClosure,
      AddSubgroup.toIntSubmodule_toAddSubgroup]
  have hmap_eq : H.map π = Submodule.span ℤ Y := by
    rw [hH_span, Submodule.map_span]
    rfl
  let f : H →ₗ[ℤ] (Fin k → ℤ) := π.domRestrict H
  have hrange : LinearMap.range f = Submodule.span ℤ Y := by
    rw [← hmap_eq]
    ext z
    simp [f]
  have hker_tor : LinearMap.ker f ≤ Submodule.torsion ℤ H := by
    intro u hu
    have hπu : (ψ (u : G)).2 = 0 := LinearMap.mem_ker.mp hu
    obtain ⟨n, hn_pos, hn_fst⟩ :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite (ψ (u : G)).1)
    have hψ_nsmul : ψ ((n • u : H) : G) = 0 := by
      change ψ (n • (u : G)) = 0
      rw [map_nsmul]
      exact Prod.ext hn_fst (by simp [hπu])
    have hu_nsmul : (n • u : H) = 0 := Subtype.ext (ψ.injective (by simpa using hψ_nsmul))
    exact ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩,
      by simpa [Submonoid.smul_def, natCast_zsmul] using hu_nsmul⟩
  calc Module.finrank ℤ (Submodule.span ℤ Y)
      = Module.finrank ℤ (LinearMap.range f) := by rw [hrange]
    _ = Module.finrank ℤ (H ⧸ LinearMap.ker f) :=
        (LinearEquiv.finrank_eq f.quotKerEquivRange).symm
    _ = Module.finrank ℤ H := finrank_quotient_eq_of_le_torsion hker_tor
    _ = d := hrank

/-- Translation-free form of `isIntSetOfDim_snd_image_of_finrank_closure_eq`: for any `x₀ ∈ S`,
the projection `(Prod.snd ∘ ψ) '' S` has dimension equal to the `ℤ`-rank of `⟨S - x₀⟩`. -/
theorem isIntSetOfDim_snd_image_of_finrank_closure_sub_eq {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] {k d : ℕ} (ψ : G ≃+ (AddCommGroup.torsion G) × (Fin k → ℤ))
    {S : Set G} {x₀ : G} (hx₀ : x₀ ∈ S)
    (hrank : Module.finrank ℤ (AddSubgroup.closure ((· - x₀) '' S)) = d) :
    IsIntSetOfDim ((Prod.snd ∘ ψ) '' S) d := by
  have h0 : (0 : G) ∈ (· - x₀) '' S := ⟨x₀, hx₀, sub_self x₀⟩
  have hsub := isIntSetOfDim_snd_image_of_finrank_closure_eq ψ h0 hrank
  have himg : (Prod.snd ∘ ψ) '' ((· - x₀) '' S) =
      (· - (ψ x₀).2) '' ((Prod.snd ∘ ψ) '' S) := by
    ext y
    simp only [Set.mem_image, Function.comp_apply, exists_exists_and_eq_and, map_sub,
      Prod.snd_sub]
  rwa [himg, isIntSetOfDim_image_sub_right] at hsub

end FGAbelianGroup

/-! ### Non-vacuity and sharpness benchmarks on $\mathbb{Z}^2$ -/

/-- The two-point standard-basis subset `{(1, 0), (0, 1)} ⊆ ℤ^2` is `1`-dimensional (and hence not
genuinely `2`-dimensional). -/
theorem isIntSetOfDim_pair_std_basis_fin_two :
    IsIntSetOfDim ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 2 → ℤ)) 1 := by
  let e₀ : Fin 2 → ℤ := Pi.single 0 1
  let e₁ : Fin 2 → ℤ := Pi.single 1 1
  rw [isIntSetOfDim_iff_finrank_span_sub
    (x₀ := e₁) (Set.mem_insert_of_mem _ (Set.mem_singleton _))]
  have hset : intCastVec '' ((· - e₁) '' ({e₀, e₁} : Set (Fin 2 → ℤ))) =
      {intCastVec (e₀ - e₁), 0} := by
    ext v
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨x, rfl | rfl, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (by simp)
    · rintro (rfl | rfl)
      · exact ⟨e₀ - e₁, ⟨e₀, Or.inl rfl, rfl⟩, rfl⟩
      · exact ⟨0, ⟨e₁, Or.inr rfl, sub_self _⟩, intCastVec_zero 2⟩
  rw [hset, Set.pair_comm, Submodule.span_insert_zero]
  have hne : intCastVec (e₀ - e₁) ≠ 0 := by
    intro h
    have h0 := congrFun (intCastVec_injective 2 (h.trans (intCastVec_zero 2).symm)) 0
    simp [e₀, e₁] at h0
  exact finrank_span_singleton hne

end Papers.arxiv_2507_00399
