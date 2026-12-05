module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Affine Hulls and
   Simplices: a Constructive Analysis", arXiv:2509.20633, https://arxiv.org/abs/2509.20633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20633.AffineHulls
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UniformSpace.Equiv

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplices, Regular Simplices, and Barycentric Equivalences (Section 2, part 2)

Formalization under standard Lean axioms of the second part of Section 2 of Douglas S. Bridges,
"Affine Hulls and Simplices: a Constructive Analysis" (`arXiv:2509.20633`), building on
`Papers.arxiv-2509.20633.AffineHulls`.

## Main declarations

- Simplices and faces: `simplex`, `simplexFace`, `simplexOppositeFace`, `simplexBarycenter`,
  `stdSimplex`, `stdSimplexFaceSlice`, `stdSimplexFaceSliceEquiv`.
- Regular $n$-simplex $\Sigma_n$: `regularSimplexApex`, `regularSimplexVertices`, `regularSimplex`,
  `regularSimplexBarycenter`, `isAffinelyIndependent_regularSimplexVertices`,
  `l2Norm_regularSimplexVertices_sub`, `exists_affineIsometryEquiv_regularSimplex_perm`,
  `simplexFace_congruent_regularSimplex`, `simplexOppositeFace_regularSimplex_last`,
  `regularSimplexBarycenter_eq`, `regularSimplexBarycenter_mem_openSegment`.
- Completeness, density, compactness: `isComplete_stdSimplex`, `stdSimplexSlice`,
  `stdSimplexSlice_eq_stdSimplex`, `stdSimplex_subset_closure_stdSimplexSlice`,
  `isCompact_stdSimplex`.
- Uniform bicontinuity and equivalences: `IsUniformlyBicontinuous`, `IsUniformlyBicontinuousOn`,
  `AreSimplicesEquivalent`, `barycentricCoordMap`, `barycentricAffineMap`,
  `barycentricAffHullEquiv`, `barycentricSimplexEquiv`, `simplexTransitionEquiv`,
  `isCompact_simplex`, `pos_infDist_simplexOppositeFace_iff`.
- Barycentric ratios and ray intersection: `sum_abs_cross_sub_le`, `sum_abs_div_sub_div_le`,
  `openStdSimplex`, `existsUnique_line_inter_oppositeFace`,
  `exists_delta_ray_mem_ball_inter_affHull`.

## Source correspondence

- Lines 507–554: `simplex`, `simplex_comp_equiv`, `simplexFace`, `simplexOppositeFace`,
  `simplexBarycenter`, `stdSimplex`, `stdSimplexFaceSlice`, `stdSimplexFaceSliceEquiv`.
- `\label{dd1}`, `\label{ee1}` (Regular simplex $\Sigma_n$, lines 555–590):
  `regularSimplexApex`, `regularSimplexVertices`, `regularSimplex`, `regularSimplexBarycenter`,
  `isAffinelyIndependent_regularSimplexVertices`, `l2Norm_regularSimplexVertices_sub`,
  `exists_affineIsometryEquiv_regularSimplex_perm`, `simplexFace_congruent_regularSimplex`,
  `simplexOppositeFace_regularSimplex_last`, `regularSimplexBarycenter_eq`,
  `regularSimplexBarycenter_mem_openSegment`.
- `\label{jul17l1}` (Lemma 3): `isComplete_stdSimplex`.
- `\label{jul07l2}` (Lemma 4): `stdSimplexSlice`, `stdSimplexSlice_eq_stdSimplex`,
  `stdSimplex_subset_closure_stdSimplexSlice`.
- `\label{jul17p1}` (Proposition 4): `isCompact_stdSimplex`.
- `\label{may29p1}` (Proposition 5): `IsUniformlyBicontinuous`, `IsUniformlyBicontinuousOn`,
  `barycentricCoordMap`, `barycentricAffineMap`, `barycentricAffHullEquiv`,
  `isUniformlyBicontinuousOn_barycentricCoordMap_affHull`.
- `\label{2507c1}` (Corollary 4): `AreSimplicesEquivalent`, `barycentricSimplexEquiv`,
  `isUniformlyBicontinuousOn_barycentricCoordMap_simplex`, `areSimplicesEquivalent_stdSimplex`.
- `\label{may30c1}` (Corollary 5): `simplexTransitionEquiv`,
  `areSimplicesEquivalent_of_isAffinelyIndependent`.
- `\label{jul17c1}` (Corollary 6): `isCompact_simplex`.
- `\label{jul23c1}` (Corollary 7): `pos_infDist_simplexOppositeFace_iff`.
- `\label{aug1}` (Lemma 5): `sum_abs_cross_sub_le`.
- `\label{aug2A}` (Lemma 6): `sum_abs_div_sub_div_le`.
- Lines 959–963: `openStdSimplex`.
- `\label{jul31l1}`, `\label{La4}` (Proposition 6):
  `existsUnique_line_inter_oppositeFace`, `exists_delta_ray_mem_ball_inter_affHull`.

## Formalization Notes

- Corollary 7 (`pos_infDist_simplexOppositeFace_iff`): the statement holds and is proved without
  extra assumptions. However, the converse step in its source proof (`\label{jul23c1}`,
  lines 877–882 of `arXiv:2509.20633`) uses
  $\|x - \sum_{k=1}^n \lambda_k a_k\| = \lambda_{n+1} \|a_{n+1}\|$, where
  $\sum_{k=1}^n \lambda_k a_k$ need not lie in $F$ and both sides vanish when $a_{n+1} = 0$. The
  explicit counterexample and constructive repair are formalized in
  `Papers/arxiv_2509_20633/RelativeInteriorPerturbations.lean` and documented in
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Finset Function Metric Set

namespace Papers.arxiv_2509_20633

section SimplicesAndRegularSimplex

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The $n$-simplex with vertices $a_1, \dots, a_{n+1}$ is $\mathsf{co}\{a_1, \dots, a_{n+1}\}$.
-/
def simplex {n : ℕ} (a : Fin (n + 1) → X) : Set X := convHull (Set.range a)

/-- Definitional unfolding of `simplex`. -/
theorem simplex_def {n : ℕ} (a : Fin (n + 1) → X) : simplex a = convHull (Set.range a) := rfl

@[simp] theorem simplex_eq_convexHull_range {n : ℕ} (a : Fin (n + 1) → X) :
    simplex a = convexHull ℝ (Set.range a) := by rw [simplex, convHull_eq_convexHull]

/-- The affine hull of `simplex a` equals the affine hull of its vertex set `Set.range a`. -/
theorem affHull_simplex {n : ℕ} (a : Fin (n + 1) → X) :
    affHull (simplex a) = affHull (Set.range a) := by rw [simplex, affHull_convHull]

/-- A point belongs to `simplex a` iff it is a convex combination of the vertices `a`. -/
theorem mem_simplex_iff {n : ℕ} (a : Fin (n + 1) → X) {x : X} :
    x ∈ simplex a ↔ ∃ l : Fin (n + 1) → ℝ, (∀ k, 0 ≤ l k) ∧ (∑ k, l k = 1) ∧
      x = ∑ k, l k • a k := by
  rw [simplex_eq_convexHull_range, convexHull_range_eq_exists_affineCombination]; constructor
  · rintro ⟨s, w, hw0, hw1, rfl⟩
    refine ⟨(s : Set (Fin (n + 1))).indicator w, fun k ↦ by by_cases hk : k ∈ s <;> simp [hk, hw0],
      by simp [Finset.sum_indicator_subset _ s.subset_univ, hw1], ?_⟩
    rw [Finset.affineCombination_indicator_subset w a s.subset_univ,
      Finset.univ.affineCombination_eq_linear_combination a _
        (by simp [Finset.sum_indicator_subset _ s.subset_univ, hw1])]
  · rintro ⟨l, hl0, hl1, rfl⟩
    exact ⟨Finset.univ, l, fun k _ ↦ hl0 k, hl1,
      Finset.univ.affineCombination_eq_linear_combination a l hl1⟩

/-- Reindexing the vertices by a permutation preserves affine independence. -/
theorem isAffinelyIndependent_comp_equiv {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) (σ : Equiv.Perm (Fin (n + 1))) :
    IsAffinelyIndependent (a ∘ σ) := by
  rw [isAffinelyIndependent_iff_affineIndependent] at ha ⊢
  exact (affineIndependent_equiv σ).mpr ha

/-- Reindexing the vertices by a permutation leaves `simplex a` unchanged. -/
theorem simplex_comp_equiv {n : ℕ} (a : Fin (n + 1) → X) (σ : Equiv.Perm (Fin (n + 1))) :
    simplex (a ∘ σ) = simplex a := by
  simp [simplex_eq_convexHull_range, σ.surjective.range_comp]

/-- The face of a simplex spanned by the subset of vertices indexed by `s`. -/
def simplexFace {n : ℕ} (a : Fin (n + 1) → X) (s : Finset (Fin (n + 1))) : Set X :=
  convHull (a '' (s : Set (Fin (n + 1))))

/-- Definitional unfolding of `simplexFace`. -/
theorem simplexFace_def {n : ℕ} (a : Fin (n + 1) → X) (s : Finset (Fin (n + 1))) :
    simplexFace a s = convHull (a '' (s : Set (Fin (n + 1)))) := rfl

@[simp] theorem simplexFace_eq_convexHull {n : ℕ} (a : Fin (n + 1) → X)
    (s : Finset (Fin (n + 1))) :
    simplexFace a s = convexHull ℝ (a '' (s : Set (Fin (n + 1)))) := by
  rw [simplexFace, convHull_eq_convexHull]

/-- A face of `m + 1` vertices equals the `m`-simplex on the order-embedded vertex subtuple. -/
theorem simplexFace_eq_simplex_orderEmbOfFin {n m : ℕ} (a : Fin (n + 1) → X)
    {s : Finset (Fin (n + 1))} (hs : #s = m + 1) :
    simplexFace a s = simplex (a ∘ s.orderEmbOfFin hs) := by
  rw [simplexFace_eq_convexHull, simplex_eq_convexHull_range, Set.range_comp,
    Finset.range_orderEmbOfFin]

/-- Any `m + 1`-element subtuple of an affinely independent family `a` is affinely
independent. -/
theorem isAffinelyIndependent_face {n m : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {s : Finset (Fin (n + 1))} (hs : #s = m + 1) :
    IsAffinelyIndependent (a ∘ s.orderEmbOfFin hs) := by
  rw [isAffinelyIndependent_iff_affineIndependent] at ha ⊢
  exact ha.comp_embedding (s.orderEmbOfFin hs).toEmbedding

/-- The facet of `simplex a` opposite to the vertex `a k`. -/
def simplexOppositeFace {n : ℕ} (a : Fin (n + 1) → X) (k : Fin (n + 1)) : Set X :=
  convHull (a '' {j : Fin (n + 1) | j ≠ k})

/-- Definitional unfolding of `simplexOppositeFace`. -/
theorem simplexOppositeFace_def {n : ℕ} (a : Fin (n + 1) → X) (k : Fin (n + 1)) :
    simplexOppositeFace a k = convHull (a '' {j : Fin (n + 1) | j ≠ k}) := rfl

/-- The facet opposite to `a k` coincides with `simplexFace a ({k}ᶜ)`. -/
theorem simplexOppositeFace_eq_simplexFace {n : ℕ} (a : Fin (n + 1) → X) (k : Fin (n + 1)) :
    simplexOppositeFace a k = simplexFace a ({k}ᶜ) := by
  rw [simplexOppositeFace, simplexFace]; congr 2; ext j; simp

/-- Every opposite facet `simplexOppositeFace a k` is a subset of `simplex a`. -/
theorem simplexOppositeFace_subset_simplex {n : ℕ} (a : Fin (n + 1) → X) (k : Fin (n + 1)) :
    simplexOppositeFace a k ⊆ simplex a := by
  rw [simplexOppositeFace, simplex, convHull_eq_convexHull, convHull_eq_convexHull]
  exact convexHull_mono (Set.image_subset_range _ _)

/-- For affinely independent `a` and convex weights `l`, `∑ j, l j • a j` lies in the facet
opposite `a k` iff `l k = 0`. -/
theorem mem_simplexOppositeFace_iff_coord_zero {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {k : Fin (n + 1)} {l : Fin (n + 1) → ℝ}
    (hl0 : ∀ j, 0 ≤ l j) (hl1 : ∑ j, l j = 1) :
    (∑ j, l j • a j) ∈ simplexOppositeFace a k ↔ l k = 0 := by
  classical
  rw [simplexOppositeFace, convHull_eq_convexHull]; constructor
  · intro hx
    have hx_span := convexHull_subset_affineSpan _ hx
    rw [← Finset.univ.affineCombination_eq_linear_combination a l hl1] at hx_span
    exact (isAffinelyIndependent_iff_affineIndependent a).mp ha
      |>.eq_zero_of_affineCombination_mem_affineSpan hl1 hx_span (Finset.mem_univ k) (by simp)
  · intro hlk
    have hsum_ne : ∑ j ∈ Finset.univ.erase k, l j = 1 := by
      have := Finset.add_sum_erase Finset.univ l (Finset.mem_univ k); linarith
    have hrepr : ∑ j, l j • a j = ∑ j ∈ Finset.univ.erase k, l j • a j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ l j • a j) (Finset.mem_univ k), hlk,
        zero_smul, zero_add]
    rw [hrepr]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hl0 j) hsum_ne fun j hj ↦
      subset_convexHull ℝ _ ⟨j, (Finset.mem_erase.mp hj).1, rfl⟩

/-- The barycentre of `simplex a`, namely $\frac{1}{n + 1} \sum_{k=1}^{n+1} a_k$. -/
def simplexBarycenter {n : ℕ} (a : Fin (n + 1) → X) : X :=
  ∑ k : Fin (n + 1), (1 / (n + 1 : ℝ)) • a k

/-- Definitional unfolding of `simplexBarycenter`. -/
theorem simplexBarycenter_def {n : ℕ} (a : Fin (n + 1) → X) :
    simplexBarycenter a = ∑ k : Fin (n + 1), (1 / (n + 1 : ℝ)) • a k := rfl

/-- The barycentre `simplexBarycenter a` belongs to `simplex a`. -/
theorem simplexBarycenter_mem_simplex {n : ℕ} (a : Fin (n + 1) → X) :
    simplexBarycenter a ∈ simplex a := by
  rw [mem_simplex_iff]
  refine ⟨fun _ ↦ 1 / (n + 1 : ℝ), fun _ ↦ by positivity, ?_, rfl⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
    Nat.cast_add, Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)

/-- The standard $n$-simplex $\Delta_n = \mathsf{co}\{e_1, \dots, e_{n+1}\}$ in
$\mathbb{R}^{n+1}$. -/
def stdSimplex (n : ℕ) : Set (Fin (n + 1) → ℝ) := simplex (stdBasis (n + 1))

/-- Definitional unfolding of `stdSimplex`. -/
theorem stdSimplex_def (n : ℕ) : stdSimplex n = simplex (stdBasis (n + 1)) := rfl

@[simp] theorem mem_stdSimplex_iff {n : ℕ} {l : Fin (n + 1) → ℝ} :
    l ∈ stdSimplex n ↔ (∀ k, 0 ≤ l k) ∧ ∑ k, l k = 1 := by
  rw [stdSimplex, mem_simplex_iff]; constructor
  · rintro ⟨c, hc0, hc1, rfl⟩; rw [repr_stdBasis]; exact ⟨hc0, hc1⟩
  · rintro ⟨hl0, hl1⟩; exact ⟨l, hl0, hl1, (repr_stdBasis l).symm⟩

/-- The standard basis `stdBasis (n + 1)` of $\mathbb{R}^{n+1}$ is affinely independent. -/
theorem isAffinelyIndependent_stdBasis (n : ℕ) : IsAffinelyIndependent (stdBasis (n + 1)) := by
  rw [isAffinelyIndependent_def, Fintype.linearIndependent_iff]
  intro c hc i
  have := congrFun hc i.castSucc
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    stdBasis_apply, Fin.castSucc_inj] at this
  simpa [Fin.castSucc_ne_last i] using this

/-- The affine hull of `stdSimplex n` is the hyperplane
$\{\lambda : \mathrm{Fin}\,(n + 1) \to \mathbb{R} \mid \sum_k \lambda_k = 1\}$. -/
theorem affHull_stdSimplex (n : ℕ) :
    affHull (stdSimplex n) = {l : Fin (n + 1) → ℝ | ∑ k, l k = 1} := by
  ext l
  rw [stdSimplex, affHull_simplex, affHull_eq_affineSpan, SetLike.mem_coe,
    mem_affineSpan_iff_eq_affineCombination ℝ (Fin (n + 1) → ℝ)]
  constructor
  · rintro ⟨s, w, hw, rfl⟩
    rw [Finset.affineCombination_eq_linear_combination s _ w hw]
    simp only [Set.mem_ofPred_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have hsum : ∀ x ∈ s, (∑ k : Fin (n + 1), w x * stdBasis (n + 1) x k) = w x := fun x _ ↦ by
      simp [stdBasis_apply]
    rw [Finset.sum_congr rfl hsum, hw]
  · intro hl; exact ⟨Finset.univ, l, hl, by
      rw [Finset.univ.affineCombination_eq_linear_combination _ l hl, repr_stdBasis]⟩

/-- The facet of `stdSimplex n` opposite to the last standard basis vector $e_{n+1}$,
consisting of $\lambda \in \Delta_n$ with $\lambda_{n+1} = 0$ (empty when $n = 0$). -/
def stdSimplexFaceSlice (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  simplexOppositeFace (stdBasis (n + 1)) (Fin.last n)

/-- Definitional unfolding of `stdSimplexFaceSlice`. -/
theorem stdSimplexFaceSlice_def (n : ℕ) :
    stdSimplexFaceSlice n = simplexOppositeFace (stdBasis (n + 1)) (Fin.last n) := rfl

/-- A vector `l` belongs to `stdSimplexFaceSlice n` iff `l ∈ stdSimplex n` and
`l (Fin.last n) = 0`. -/
theorem mem_stdSimplexFaceSlice_iff {n : ℕ} {l : Fin (n + 1) → ℝ} :
    l ∈ stdSimplexFaceSlice n ↔ l ∈ stdSimplex n ∧ l (Fin.last n) = 0 := by
  constructor
  · intro hl
    have hl_mem := simplexOppositeFace_subset_simplex (stdBasis (n + 1)) (Fin.last n) hl
    obtain ⟨hl0, hl1⟩ := mem_stdSimplex_iff.mp hl_mem
    refine ⟨hl_mem, ?_⟩
    rw [← mem_simplexOppositeFace_iff_coord_zero (isAffinelyIndependent_stdBasis n) hl0 hl1,
      repr_stdBasis]; exact hl
  · rintro ⟨hl_mem, hlast⟩
    obtain ⟨hl0, hl1⟩ := mem_stdSimplex_iff.mp hl_mem
    rw [stdSimplexFaceSlice, ← repr_stdBasis l]
    exact (mem_simplexOppositeFace_iff_coord_zero (isAffinelyIndependent_stdBasis n) hl0 hl1).mpr
      hlast

/-- `stdSimplexFaceSlice (n + 1)` is the image of `stdSimplex n` under zero-extension
`Fin.snoc · 0`. -/
theorem stdSimplexFaceSlice_eq_image_snoc (n : ℕ) :
    stdSimplexFaceSlice (n + 1) =
      (fun x : Fin (n + 1) → ℝ ↦ Fin.snoc x 0) '' (stdSimplex n) := by
  refine Set.ext fun l ↦ ?_; rw [mem_stdSimplexFaceSlice_iff, mem_stdSimplex_iff]; constructor
  · rintro ⟨⟨hl0, hl1⟩, hlast⟩
    refine ⟨fun i : Fin (n + 1) ↦ l i.castSucc, ?_, ?_⟩
    · rw [mem_stdSimplex_iff]
      refine ⟨fun i ↦ hl0 i.castSucc, ?_⟩
      rw [Fin.sum_univ_castSucc, hlast, add_zero] at hl1; exact hl1
    · ext k; refine Fin.lastCases (by simp [hlast]) (fun i ↦ by simp) k
  · rintro ⟨x, hx, rfl⟩; rw [mem_stdSimplex_iff] at hx
    refine ⟨⟨fun k ↦ Fin.lastCases (by simp) (fun i ↦ by simpa using hx.1 i) k, ?_⟩, by simp⟩
    rw [Fin.sum_univ_castSucc]; simp [hx.2]

/-- Explicit equivalence between `stdSimplex n` and the embedded facet
`stdSimplexFaceSlice (n + 1)` via zero-extension `Fin.snoc · 0`. -/
def stdSimplexFaceSliceEquiv (n : ℕ) : stdSimplex n ≃ stdSimplexFaceSlice (n + 1) where
  toFun x := ⟨Fin.snoc x.1 0, (stdSimplexFaceSlice_eq_image_snoc n).symm ▸ ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨fun i ↦ y.1 i.castSucc, by
    have hy := mem_stdSimplexFaceSlice_iff.mp y.2
    obtain ⟨hy0, hy1⟩ := mem_stdSimplex_iff.mp hy.1
    rw [mem_stdSimplex_iff]
    refine ⟨fun i ↦ hy0 i.castSucc, ?_⟩
    rw [Fin.sum_univ_castSucc, hy.2, add_zero] at hy1; exact hy1⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ by simp
  right_inv y := Subtype.ext <| funext fun k ↦ by
    refine Fin.lastCases ?_ (fun _ ↦ by simp) k; simp [(mem_stdSimplexFaceSlice_iff.mp y.2).2]

@[simp] theorem stdSimplexFaceSliceEquiv_apply (n : ℕ) (x : stdSimplex n) :
    (stdSimplexFaceSliceEquiv n x : Fin (n + 2) → ℝ) = Fin.snoc x.1 0 := rfl

@[simp] theorem stdSimplexFaceSliceEquiv_symm_apply (n : ℕ)
    (y : stdSimplexFaceSlice (n + 1)) :
    ((stdSimplexFaceSliceEquiv n).symm y : Fin (n + 1) → ℝ) = fun i ↦ y.1 i.castSucc := rfl

/-- The apex $v_{n+1} = \frac{1}{n}(1 + \sqrt{n + 1})\sum_{k=1}^n e_k$ of the regular
$n$-simplex $\Sigma_n \subset \mathbb{R}^n$ (zero when $n = 0$ by totalized division). -/
def regularSimplexApex (n : ℕ) : Fin n → ℝ := fun _ ↦ (1 / (n : ℝ)) * (1 + Real.sqrt (n + 1))

/-- Definitional unfolding of `regularSimplexApex`. -/
theorem regularSimplexApex_def (n : ℕ) :
    regularSimplexApex n = fun _ ↦ (1 / (n : ℝ)) * (1 + Real.sqrt (n + 1)) := rfl

/-- Expresses `regularSimplexApex n` as a scalar multiple of the sum of the standard basis of
$\mathbb{R}^n$. -/
theorem regularSimplexApex_eq_smul_sum (n : ℕ) :
    regularSimplexApex n =
      ((1 / (n : ℝ)) * (1 + Real.sqrt (n + 1))) • ∑ k : Fin n, stdBasis n k := by
  ext i; have hsum : (∑ k : Fin n, stdBasis n k) i = 1 := by simp [stdBasis_apply]
  simp [regularSimplexApex, hsum]

/-- The $n+1$ vertices $(e_1, \dots, e_n, v_{n+1})$ of the regular $n$-simplex $\Sigma_n$ in
$\mathbb{R}^n$. -/
def regularSimplexVertices (n : ℕ) : Fin (n + 1) → (Fin n → ℝ) :=
  Fin.snoc (stdBasis n) (regularSimplexApex n)

/-- Definitional unfolding of `regularSimplexVertices`. -/
theorem regularSimplexVertices_def (n : ℕ) :
    regularSimplexVertices n = Fin.snoc (stdBasis n) (regularSimplexApex n) := rfl

@[simp] theorem regularSimplexVertices_castSucc (n : ℕ) (k : Fin n) :
    regularSimplexVertices n k.castSucc = stdBasis n k := by simp [regularSimplexVertices]

@[simp] theorem regularSimplexVertices_last (n : ℕ) :
    regularSimplexVertices n (Fin.last n) = regularSimplexApex n := by
  simp [regularSimplexVertices]

/-- The regular $n$-simplex $\Sigma_n = \mathsf{co}\{e_1, \dots, e_n, v_{n+1}\}$ in
$\mathbb{R}^n$. -/
def regularSimplex (n : ℕ) : Set (Fin n → ℝ) := simplex (regularSimplexVertices n)

/-- Definitional unfolding of `regularSimplex`. -/
theorem regularSimplex_def (n : ℕ) : regularSimplex n = simplex (regularSimplexVertices n) := rfl

/-- The barycentre $b_n$ of the regular $n$-simplex $\Sigma_n$. -/
def regularSimplexBarycenter (n : ℕ) : Fin n → ℝ :=
  simplexBarycenter (regularSimplexVertices n)

/-- Definitional unfolding of `regularSimplexBarycenter`. -/
theorem regularSimplexBarycenter_def (n : ℕ) :
    regularSimplexBarycenter n = simplexBarycenter (regularSimplexVertices n) := rfl

/-- For $n \ge 1$, the vertices of the regular $n$-simplex $\Sigma_n$ are affinely independent. -/
theorem isAffinelyIndependent_regularSimplexVertices {n : ℕ} (hn : 0 < n) :
    IsAffinelyIndependent (regularSimplexVertices n) := by
  rw [isAffinelyIndependent_def, Fintype.linearIndependent_iff]; intro c hc
  set s := ∑ k : Fin n, c k
  let α : ℝ := (1 / (n : ℝ)) * (1 + Real.sqrt (n + 1))
  have hsum_eq : ∀ j : Fin n, c j = α * s := fun j ↦ by
    have hj := congrFun hc j
    simp only [regularSimplexVertices_castSucc, regularSimplexVertices_last, Finset.sum_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis_apply, regularSimplexApex_def, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ← Finset.sum_mul, Pi.zero_apply] at hj
    rw [Finset.sum_ite_eq_of_mem Finset.univ j c (Finset.mem_univ j)] at hj; linarith
  have hs_zero : s = 0 := by
    have htot : s = (n : ℝ) * (α * s) := by
      calc s = ∑ j : Fin n, c j := rfl
        _ = ∑ _j : Fin n, α * s := Finset.sum_congr rfl fun j _ ↦ hsum_eq j
        _ = (n : ℝ) * (α * s) := by simp
    have hn_alpha : (n : ℝ) * α = 1 + Real.sqrt (n + 1) := by
      dsimp [α]; field_simp [(Nat.cast_ne_zero.mpr hn.ne')]
    rw [← mul_assoc, hn_alpha] at htot
    have hsqrt_pos : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  intro j; rw [hsum_eq j, hs_zero, mul_zero]

/-- For $n \ge 1$, the pairwise Euclidean ($L^2$) edge lengths of the regular $n$-simplex
$\Sigma_n$ equal $\sqrt{2}$. -/
theorem l2Norm_regularSimplexVertices_sub {n : ℕ} (hn : 0 < n) {i j : Fin (n + 1)} (hij : i ≠ j) :
    l2Norm (regularSimplexVertices n i - regularSimplexVertices n j) = Real.sqrt 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let α : ℝ := (1 / (n : ℝ)) * (1 + Real.sqrt (n + 1))
  have hα_n : (n : ℝ) * α = 1 + Real.sqrt (n + 1) := by dsimp [α]; field_simp [hn_pos.ne']
  have hapex_sq (q' : Fin n) : ∑ r : Fin n, (α - (if r = q' then 1 else 0)) ^ 2 = 2 := by
    calc ∑ r : Fin n, (α - (if r = q' then 1 else 0)) ^ 2
        = (α - 1) ^ 2 + ∑ r ∈ Finset.univ.erase q', α ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q')]
          simp only [↓reduceIte, add_right_inj]
          exact Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_erase.mp hr).1]
      _ = (α - 1) ^ 2 + ((n : ℝ) - 1) * α ^ 2 := by
          simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ q'),
            Finset.card_univ, Fintype.card_fin, Nat.cast_sub hn]
      _ = ((n : ℝ) * α) ^ 2 / n - 2 * ((n : ℝ) * α) / n + 1 := by field_simp [hn_pos.ne']; ring
      _ = ((1 + Real.sqrt (n + 1)) ^ 2 - 2 * (1 + Real.sqrt (n + 1))) / n + 1 := by
          rw [hα_n]; ring
      _ = ((1 + 2 * Real.sqrt (n + 1) + (n + 1 : ℝ)) - 2 - 2 * Real.sqrt (n + 1)) / n + 1 := by
          rw [add_sq, one_pow, mul_one, Real.sq_sqrt (by positivity)]; ring
      _ = 2 := by field_simp [hn_pos.ne']; ring
  rw [l2Norm_def]; simp only [Pi.sub_apply]; refine congrArg Real.sqrt ?_
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact absurd rfl hij
    | cast q' => simpa [regularSimplexVertices_last, regularSimplexVertices_castSucc,
        regularSimplexApex_def, stdBasis_apply, α] using hapex_sq q'
  | cast p' =>
    cases j using Fin.lastCases with
    | last =>
      have hsub : ∀ r : Fin n, (stdBasis n p' r - regularSimplexApex n r) ^ 2 =
          (α - (if r = p' then 1 else 0)) ^ 2 := fun r ↦ by
        simp only [stdBasis_apply, regularSimplexApex_def, α]; ring
      simp only [regularSimplexVertices_castSucc, regularSimplexVertices_last, hsub]
      exact hapex_sq p'
    | cast q' =>
      have hpq' : p' ≠ q' := fun h ↦ hij (by simp [h])
      simp only [regularSimplexVertices_castSucc, stdBasis_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p'),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq'.symm, Finset.mem_univ q'⟩)]
      have hzero : ∑ r ∈ (Finset.univ.erase p').erase q',
          ((if r = p' then (1 : ℝ) else 0) - (if r = q' then 1 else 0)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hrq := (Finset.mem_erase.mp hr).1
          have hrp := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [hrp, hrq]
      simp [hpq', hpq'.symm, hzero]; norm_num

/-- For $n \ge 1$, every vertex permutation $\sigma$ of the regular $n$-simplex $\Sigma_n$
extends to an affine isometry equivalence of `EuclideanSpace ℝ (Fin n)` sending
`WithLp.toLp 2 (regularSimplexVertices n i)` to
`WithLp.toLp 2 (regularSimplexVertices n (σ i))`. -/
theorem exists_affineIsometryEquiv_regularSimplex_perm {n : ℕ} (hn : 0 < n)
    (σ : Equiv.Perm (Fin (n + 1))) :
    ∃ Φ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ i : Fin (n + 1),
        Φ (WithLp.toLp 2 (regularSimplexVertices n i)) =
          WithLp.toLp 2 (regularSimplexVertices n (σ i)) := by
  let eLp : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
  let v : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ eLp (regularSimplexVertices n i)
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ v k.castSucc - v (Fin.last n)
  let e' : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ v (σ k.castSucc) - v (σ (Fin.last n))
  have hdist : ∀ i j : Fin (n + 1), ‖v (σ i) - v (σ j)‖ = ‖v i - v j‖ := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · have h1 : ‖v (σ i) - v (σ j)‖ =
          l2Norm (regularSimplexVertices n (σ i) - regularSimplexVertices n (σ j)) := by
        rw [← l2Norm_eq_euclideanNorm]; rfl
      have h2 : ‖v i - v j‖ =
          l2Norm (regularSimplexVertices n i - regularSimplexVertices n j) := by
        rw [← l2Norm_eq_euclideanNorm]; rfl
      rw [h1, h2, l2Norm_regularSimplexVertices_sub hn (σ.injective.ne hij),
        l2Norm_regularSimplexVertices_sub hn hij]
  have hli : LinearIndependent ℝ e := by
    have he_comp : e = eLp ∘ (fun k : Fin n ↦
        regularSimplexVertices n k.castSucc - regularSimplexVertices n (Fin.last n)) :=
      funext fun k ↦ (map_sub eLp _ _).symm
    rw [he_comp]
    exact (isAffinelyIndependent_regularSimplexVertices hn).map' eLp.toLinearMap eLp.ker
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range e) := (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin])).ge
  let B : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := Module.Basis.mk hli htop
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := B.constr ℝ e'
  have hB : ∀ k, B k = e k := fun k ↦ by simp [B]
  have hL_basis : ∀ k, L (e k) = e' k := fun k ↦ by rw [← hB]; simp [L]
  have hinner : ∀ k j : Fin n,
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (e' k) (e' j) =
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (e k) (e j) := fun k j ↦ by
    have hpol (x y : EuclideanSpace ℝ (Fin n)) :
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ x y = (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) / 2 := by
      rw [norm_sub_sq_real]; ring
    rw [hpol, hpol, hdist k.castSucc (Fin.last n), hdist j.castSucc (Fin.last n),
      show ‖e' k - e' j‖ = ‖e k - e j‖ from by
        simpa [e, e', sub_sub_sub_cancel_right] using hdist k.castSucc j.castSucc]
  have hL_norm : ∀ x : EuclideanSpace ℝ (Fin n), ‖L x‖ = ‖x‖ := fun x ↦ by
    have hx := B.sum_repr x
    have hLx : L x = ∑ k : Fin n, B.repr x k • e' k := by
      conv_lhs => rw [← hx]
      simp [map_sum, map_smul, hB, hL_basis]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← @real_inner_self_eq_norm_sq,
      ← @real_inner_self_eq_norm_sq]
    conv_rhs => rw [← hx]
    rw [hLx]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hB,
      hinner]
  let L_iso : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (⟨L, hL_norm⟩ : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)).toLinearIsometryEquiv
      rfl
  let Φ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (AffineIsometryEquiv.vaddConst ℝ (v (Fin.last n))).symm.trans
      (L_iso.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (v (σ (Fin.last n)))))
  refine ⟨Φ, fun i ↦ ?_⟩
  change L (v i - v (Fin.last n)) + v (σ (Fin.last n)) = v (σ i)
  cases i using Fin.lastCases with
  | last => simp
  | cast k => rw [show v k.castSucc - v (Fin.last n) = e k from rfl, hL_basis]; simp [e']

/-- For $n \ge 1$, any two $m$-faces of $\Sigma_n$ are congruent: for any vertex subsets $s, t$
with $\#s = \#t = m + 1$, there exists an affine isometry equivalence of
`EuclideanSpace ℝ (Fin n)` mapping the $L^2$-embedded face
`simplexFace (regularSimplexVertices n) s` onto that of
`simplexFace (regularSimplexVertices n) t`. -/
theorem simplexFace_congruent_regularSimplex {n m : ℕ} (hn : 0 < n)
    {s t : Finset (Fin (n + 1))} (hs : #s = m + 1) (ht : #t = m + 1) :
    ∃ Φ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n),
      Φ '' ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm ''
        simplexFace (regularSimplexVertices n) s) =
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm ''
        simplexFace (regularSimplexVertices n) t := by
  classical
  let e1 : s ≃ t := Fintype.equivOfCardEq (by simp [hs, ht])
  have hcard_c : Fintype.card ↥(s : Set (Fin (n + 1)))ᶜ =
      Fintype.card ↥(t : Set (Fin (n + 1)))ᶜ := by
    simp only [Fintype.card_ofFinset, Set.mem_compl_iff, Finset.mem_coe]
    have h1 : (Finset.univ.filter fun x ↦ x ∉ s) = sᶜ := by ext x; simp
    have h2 : (Finset.univ.filter fun x ↦ x ∉ t) = tᶜ := by ext x; simp
    rw [h1, h2, Finset.card_compl, Finset.card_compl, hs, ht]
  let e2 : ↥(s : Set (Fin (n + 1)))ᶜ ≃ ↥(t : Set (Fin (n + 1)))ᶜ := Fintype.equivOfCardEq hcard_c
  let σ : Equiv.Perm (Fin (n + 1)) :=
    (Equiv.Set.sumCompl (s : Set (Fin (n + 1)))).symm.trans
      ((Equiv.sumCongr e1 e2).trans (Equiv.Set.sumCompl (t : Set (Fin (n + 1)))))
  have hσ_image : σ '' (s : Set (Fin (n + 1))) = (t : Set (Fin (n + 1))) := by
    ext j; constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [σ, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hi,
        Equiv.sumCongr_apply, Sum.map_inl]
      exact (e1 ⟨i, hi⟩).2
    · intro hj
      refine ⟨(e1.symm ⟨j, hj⟩).1, (e1.symm ⟨j, hj⟩).2, ?_⟩
      simp only [σ, Equiv.trans_apply,
        Equiv.Set.sumCompl_symm_apply_of_mem (e1.symm ⟨j, hj⟩).2, Equiv.sumCongr_apply,
        Sum.map_inl, Subtype.coe_eta, Equiv.apply_symm_apply]
      rfl
  obtain ⟨Φ, hΦ⟩ := exists_affineIsometryEquiv_regularSimplex_perm hn σ
  refine ⟨Φ, ?_⟩
  let fLp : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  have hfLp : ∀ x, fLp x = WithLp.toLp 2 x := fun _ ↦ rfl
  rw [simplexFace_eq_convexHull, simplexFace_eq_convexHull,
    show ⇑(WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm = ⇑fLp from rfl,
    LinearMap.image_convexHull, LinearMap.image_convexHull,
    show ⇑Φ = ⇑Φ.toAffineEquiv.toAffineMap from rfl,
    AffineMap.image_convexHull]
  congr 1; ext y
  simp only [Set.mem_image, hfLp]
  constructor
  · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
    exact ⟨regularSimplexVertices n (σ i), ⟨σ i, hσ_image ▸ Set.mem_image_of_mem σ hi, rfl⟩,
      (hΦ i).symm⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    rw [← hσ_image] at hj; obtain ⟨i, hi, rfl⟩ := hj
    exact ⟨_, ⟨regularSimplexVertices n i, ⟨i, hi, rfl⟩, rfl⟩, hΦ i⟩

/-- The face of $\Sigma_n$ opposite $v_{n+1}$ equals $\mathsf{co}\{e_1, \dots, e_n\}$. -/
theorem simplexOppositeFace_regularSimplex_last (n : ℕ) :
    simplexOppositeFace (regularSimplexVertices n) (Fin.last n) =
      convHull (Set.range (stdBasis n)) := by
  rw [simplexOppositeFace, convHull_eq_convexHull, convHull_eq_convexHull]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]; constructor
  · rintro ⟨j, hj, rfl⟩; obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hj; exact ⟨i, by simp [← hi]⟩
  · rintro ⟨i, rfl⟩; exact ⟨i.castSucc, Fin.castSucc_ne_last i, by simp⟩

/-- For $n \ge 1$, expresses the barycentre `regularSimplexBarycenter n` as a convex combination
of the apex $v_{n+1}$ and the centroid $\frac{1}{n}\sum_{k=1}^n e_k$ of the opposite facet. -/
theorem regularSimplexBarycenter_eq {n : ℕ} (hn : 0 < n) :
    regularSimplexBarycenter n =
      (1 / (n + 1 : ℝ)) • regularSimplexApex n +
        (1 - 1 / (n + 1 : ℝ)) • ((1 / (n : ℝ)) • ∑ k : Fin n, stdBasis n k) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [regularSimplexBarycenter, simplexBarycenter, Fin.sum_univ_castSucc,
    regularSimplexVertices_last]
  simp_rw [regularSimplexVertices_castSucc, ← Finset.smul_sum]
  rw [add_comm _ ((1 / (n + 1 : ℝ)) • regularSimplexApex n), smul_smul,
    show (1 - 1 / (n + 1 : ℝ)) * (1 / (n : ℝ)) = 1 / (n + 1 : ℝ) from by
      field_simp [hn_ne, hn1_ne]; ring]

/-- For $n \ge 1$, `regularSimplexBarycenter n` lies on the open segment between
`regularSimplexApex n` and the opposite-facet centroid $\frac{1}{n}\sum_{k=1}^n e_k$. -/
theorem regularSimplexBarycenter_mem_openSegment {n : ℕ} (hn : 0 < n) :
    regularSimplexBarycenter n ∈
      openSegment ℝ (regularSimplexApex n) ((1 / (n : ℝ)) • ∑ k : Fin n, stdBasis n k) := by
  rw [regularSimplexBarycenter_eq hn]
  refine ⟨1 / (n + 1 : ℝ), 1 - 1 / (n + 1 : ℝ), by positivity, ?_, by ring, rfl⟩
  have : (1 : ℝ) < n + 1 := by exact_mod_cast Nat.succ_lt_succ hn
  rwa [sub_pos, div_lt_one (by positivity)]

end SimplicesAndRegularSimplex

section CompletenessDensityCompactness

/-- For every $n : \mathbb{N}$, `stdSimplex n` is a complete subset of $\mathbb{R}^{n+1}$. -/
theorem isComplete_stdSimplex (n : ℕ) : IsComplete (stdSimplex n) := by
  have hclosed : IsClosed (stdSimplex n) := by
    have heq : stdSimplex n =
        (⋂ k : Fin (n + 1), {l : Fin (n + 1) → ℝ | 0 ≤ l k}) ∩
          {l : Fin (n + 1) → ℝ | ∑ k, l k = 1} := by ext l; simp [mem_stdSimplex_iff]
    rw [heq]
    exact IsClosed.inter (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k))
      (isClosed_eq (by fun_prop) continuous_const)
  exact hclosed.isComplete

/-- The set of convex combinations $(1 - t) e_{n+1} + t x$ with $0 \le t \le 1$ and
$x \in$ `stdSimplexFaceSlice n` inside $\mathbb{R}^{n+1}$ (representing the join of $e_{n+1}$
with the embedded facet $\Delta_{n-1}$ for $n \ge 1$, and empty when $n = 0$). -/
def stdSimplexSlice (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {v | ∃ (t : ℝ) (x : Fin (n + 1) → ℝ), 0 ≤ t ∧ t ≤ 1 ∧ x ∈ stdSimplexFaceSlice n ∧
    v = (1 - t) • stdBasis (n + 1) (Fin.last n) + t • x}

/-- Definitional unfolding of `stdSimplexSlice`. -/
theorem stdSimplexSlice_def (n : ℕ) :
    stdSimplexSlice n = {v | ∃ (t : ℝ) (x : Fin (n + 1) → ℝ),
      0 ≤ t ∧ t ≤ 1 ∧ x ∈ stdSimplexFaceSlice n ∧
        v = (1 - t) • stdBasis (n + 1) (Fin.last n) + t • x} := rfl

/-- For every $n : \mathbb{N}$, `stdSimplexSlice n` is a subset of `stdSimplex n`. -/
theorem stdSimplexSlice_subset_stdSimplex (n : ℕ) : stdSimplexSlice n ⊆ stdSimplex n := by
  rintro v ⟨t, x, ht0, ht1, hx, rfl⟩
  have hconv : Convex ℝ (stdSimplex n) := by
    rw [stdSimplex, simplex_eq_convexHull_range]; exact convex_convexHull ℝ _
  have he : stdBasis (n + 1) (Fin.last n) ∈ stdSimplex n := by
    rw [stdSimplex, simplex_eq_convexHull_range]; exact subset_convexHull ℝ _ (Set.mem_range_self _)
  exact hconv he (mem_stdSimplexFaceSlice_iff.mp hx).1 (sub_nonneg.mpr ht1) ht0 (by ring)

/-- For every $n \ge 1$, `stdSimplexSlice n` equals `stdSimplex n`. -/
theorem stdSimplexSlice_eq_stdSimplex {n : ℕ} (hn : 0 < n) :
    stdSimplexSlice n = stdSimplex n := by
  refine Subset.antisymm (stdSimplexSlice_subset_stdSimplex n) fun l hl ↦ ?_
  obtain ⟨hl0, hl1⟩ := mem_stdSimplex_iff.mp hl
  let t : ℝ := 1 - l (Fin.last n)
  have ht0 : 0 ≤ t := by
    dsimp [t]; rw [sub_nonneg, ← hl1]
    exact Finset.single_le_sum (fun j _ ↦ hl0 j) (Finset.mem_univ (Fin.last n))
  have ht1 : t ≤ 1 := by dsimp [t]; linarith [hl0 (Fin.last n)]
  rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
  · obtain ⟨i₀⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨0, stdBasis (n + 1) i₀.castSucc, le_rfl, zero_le_one, ?_, ?_⟩
    · rw [mem_stdSimplexFaceSlice_iff, mem_stdSimplex_iff]
      refine ⟨⟨fun j ↦ ?_, ?_⟩, stdBasis_apply_ne (Fin.castSucc_ne_last i₀).symm⟩
      · simp [stdBasis_apply]; split_ifs <;> norm_num
      · simp [stdBasis_apply]
    · have hlast : l (Fin.last n) = 1 := by linarith
      have hzero : ∀ j : Fin n, l j.castSucc = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hl0 i.castSucc).mp
          (by rw [Fin.sum_univ_castSucc] at hl1; linarith) j (Finset.mem_univ j)
      ext k; refine Fin.lastCases (by simp [hlast]) (fun i ↦ by simp [hzero i]) k
  · let x : Fin (n + 1) → ℝ := fun k ↦ if k = Fin.last n then 0 else l k / t
    refine ⟨t, x, ht0, ht1, ?_, ?_⟩
    · rw [mem_stdSimplexFaceSlice_iff, mem_stdSimplex_iff]
      refine ⟨⟨fun k ↦ by dsimp [x]; split_ifs; exacts [le_rfl, div_nonneg (hl0 k) ht0], ?_⟩,
        by simp [x]⟩
      rw [Fin.sum_univ_castSucc]; simp only [x, ↓reduceIte, add_zero]
      have hcast : ∀ i : Fin n,
          (if i.castSucc = Fin.last n then 0 else l i.castSucc / t) = l i.castSucc / t :=
        fun i ↦ by simp [Fin.castSucc_ne_last i]
      simp_rw [hcast, ← Finset.sum_div]
      have hsum_cast : ∑ i : Fin n, l i.castSucc = t := by
        rw [Fin.sum_univ_castSucc] at hl1; dsimp [t]; linarith
      rw [hsum_cast, div_self ht_pos.ne']
    · ext k; refine Fin.lastCases (by simp [t, x]) (fun i ↦ ?_) k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply,
        Fin.castSucc_ne_last i, ↓reduceIte, mul_zero, zero_add, x]
      field_simp [ht_pos.ne']

/-- For every $n \ge 1$, `stdSimplex n` is contained in the closure of `stdSimplexSlice n`
(so `stdSimplexSlice n` is dense in `stdSimplex n`). -/
theorem stdSimplex_subset_closure_stdSimplexSlice {n : ℕ} (hn : 0 < n) :
    stdSimplex n ⊆ closure (stdSimplexSlice n) := by
  rw [stdSimplexSlice_eq_stdSimplex hn]; exact subset_closure

/-- For every $n \ge 1$, the closure of `stdSimplexSlice n` equals `stdSimplex n`. -/
theorem closure_stdSimplexSlice {n : ℕ} (hn : 0 < n) :
    closure (stdSimplexSlice n) = stdSimplex n := by
  rw [stdSimplexSlice_eq_stdSimplex hn]; exact (isComplete_stdSimplex n).isClosed.closure_eq

/-- For every $n : \mathbb{N}$, `stdSimplex n` is a compact subset of $\mathbb{R}^{n+1}$. -/
theorem isCompact_stdSimplex (n : ℕ) : IsCompact (stdSimplex n) := by
  rw [stdSimplex, simplex_eq_convexHull_range]
  exact (Set.finite_range (stdBasis (n + 1))).isCompact_convexHull ℝ

end CompletenessDensityCompactness

section UniformBicontinuityAndEquivalences

/-- A map $f : \alpha \to \beta$ is uniformly bicontinuous if it is bijective and both $f$ and its
inverse are uniformly continuous. -/
def IsUniformlyBicontinuous {α β : Type*} [UniformSpace α] [UniformSpace β] (f : α → β) : Prop :=
  ∃ g : β → α, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
    UniformContinuous f ∧ UniformContinuous g

/-- Definitional unfolding of `IsUniformlyBicontinuous`. -/
theorem isUniformlyBicontinuous_def {α β : Type*} [UniformSpace α] [UniformSpace β]
    (f : α → β) :
    IsUniformlyBicontinuous f ↔
      ∃ g : β → α, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
        UniformContinuous f ∧ UniformContinuous g := Iff.rfl

/-- A map `f : α → β` is uniformly bicontinuous iff it is the underlying map of a uniform
equivalence `α ≃ᵤ β`. -/
theorem isUniformlyBicontinuous_iff_uniformEquiv {α β : Type*} [UniformSpace α] [UniformSpace β]
    (f : α → β) :
    IsUniformlyBicontinuous f ↔ ∃ e : α ≃ᵤ β, (e : α → β) = f := by
  constructor
  · rintro ⟨g, hleft, hright, hf, hg⟩; exact ⟨⟨⟨f, g, hleft, hright⟩, hf, hg⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.symm, e.left_inv, e.right_inv, e.uniformContinuous, e.symm.uniformContinuous⟩

/-- A map $f : \alpha \to \beta$ is a uniformly bicontinuous bijection from $S \subseteq \alpha$
onto $T \subseteq \beta$. -/
def IsUniformlyBicontinuousOn {α β : Type*} [UniformSpace α] [UniformSpace β]
    (f : α → β) (S : Set α) (T : Set β) : Prop :=
  Set.BijOn f S T ∧ UniformContinuousOn f S ∧
    ∃ g : β → α, Set.BijOn g T S ∧ Set.LeftInvOn g f S ∧ Set.RightInvOn g f T ∧
      UniformContinuousOn g T

/-- Definitional unfolding of `IsUniformlyBicontinuousOn`. -/
theorem isUniformlyBicontinuousOn_def {α β : Type*} [UniformSpace α] [UniformSpace β]
    (f : α → β) (S : Set α) (T : Set β) :
    IsUniformlyBicontinuousOn f S T ↔
      Set.BijOn f S T ∧ UniformContinuousOn f S ∧
        ∃ g : β → α, Set.BijOn g T S ∧ Set.LeftInvOn g f S ∧ Set.RightInvOn g f T ∧
          UniformContinuousOn g T := Iff.rfl

private theorem isUniformlyBicontinuousOn_of_uniformEquiv {α β : Type*} [UniformSpace α]
    [UniformSpace β] [Nonempty α] {S : Set α} {T : Set β} (f : α → β) (e : S ≃ᵤ T)
    (he : ∀ x : S, (e x : β) = f x.1) : IsUniformlyBicontinuousOn f S T := by
  classical
  let g : β → α := fun y ↦ if hy : y ∈ T then (e.symm ⟨y, hy⟩).1 else Classical.arbitrary α
  have hg_eq : ∀ {y} (hy : y ∈ T), g y = (e.symm ⟨y, hy⟩).1 := fun hy ↦ by simp [g, hy]
  have hf_mem : ∀ {z : α} (hz : z ∈ S), f z ∈ T := fun {z} hz ↦ by
    rw [← he ⟨z, hz⟩]; exact (e ⟨z, hz⟩).2
  refine ⟨⟨fun x hx ↦ hf_mem hx, fun x hx y hy hxy ↦ ?_,
    fun y hy ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, by
      rw [← he (e.symm ⟨y, hy⟩)]; exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩⟩,
    ?_, g, ⟨fun y hy ↦ by rw [hg_eq hy]; exact (e.symm ⟨y, hy⟩).2,
      fun x hx y hy hxy ↦ by
        rw [hg_eq hx, hg_eq hy] at hxy
        exact congrArg Subtype.val (e.symm.injective (Subtype.ext hxy)),
      fun x hx ↦ ⟨f x, hf_mem hx, by
        rw [hg_eq (hf_mem hx), show (⟨f x, hf_mem hx⟩ : T) = e ⟨x, hx⟩ from
          Subtype.ext (he ⟨x, hx⟩).symm]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩⟩,
    fun x hx ↦ by
      rw [hg_eq (hf_mem hx), show (⟨f x, hf_mem hx⟩ : T) = e ⟨x, hx⟩ from
        Subtype.ext (he ⟨x, hx⟩).symm]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩),
    fun y hy ↦ by
      rw [hg_eq hy, ← he (e.symm ⟨y, hy⟩)]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩), ?_⟩
  · have h_eq : (e ⟨x, hx⟩ : β) = (e ⟨y, hy⟩ : β) := by rw [he ⟨x, hx⟩, he ⟨y, hy⟩, hxy]
    exact congrArg Subtype.val (e.injective (Subtype.ext h_eq))
  · rw [uniformContinuousOn_iff_restrict, show S.domRestrict f = Subtype.val ∘ e from
      funext fun x ↦ (he x).symm]
    exact uniformContinuous_subtype_val.comp e.uniformContinuous
  · rw [uniformContinuousOn_iff_restrict, show T.domRestrict g = Subtype.val ∘ e.symm from
      funext fun y ↦ hg_eq y.2]
    exact uniformContinuous_subtype_val.comp e.symm.uniformContinuous

/-- Barycentric coordinate evaluation $f_n(\lambda) = \sum_{k=1}^{n+1} \lambda_k a_k$. -/
def barycentricCoordMap {X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ}
    (a : Fin (n + 1) → X) (l : Fin (n + 1) → ℝ) : X := ∑ k : Fin (n + 1), l k • a k

/-- Definitional unfolding of `barycentricCoordMap`. -/
theorem barycentricCoordMap_def {X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ}
    (a : Fin (n + 1) → X) (l : Fin (n + 1) → ℝ) :
    barycentricCoordMap a l = ∑ k : Fin (n + 1), l k • a k := rfl

/-- The linear map `barycentricCoordMap a` packaged as an affine map `(Fin (n + 1) → ℝ) →ᵃ[ℝ] X`,
sending `stdBasis (n + 1) k` to `a k`. -/
def barycentricAffineMap {X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ}
    (a : Fin (n + 1) → X) : (Fin (n + 1) → ℝ) →ᵃ[ℝ] X where
  toFun := barycentricCoordMap a
  linear :=
    { toFun := barycentricCoordMap a
      map_add' := fun _ _ ↦ by simp [barycentricCoordMap, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [barycentricCoordMap, Finset.smul_sum, mul_smul] }
  map_vadd' := fun _ _ ↦ by simp [barycentricCoordMap, add_smul, Finset.sum_add_distrib]

@[simp] theorem barycentricAffineMap_apply {X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ}
    (a : Fin (n + 1) → X) (l : Fin (n + 1) → ℝ) :
    barycentricAffineMap a l = barycentricCoordMap a l := rfl

section NormedBarycentric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For any vertex tuple `a : Fin (n + 1) → X` in a real normed space, `barycentricCoordMap a`
is globally Lipschitz with a positive constant `K1`. -/
theorem barycentricCoordMap_lipschitz {n : ℕ} (a : Fin (n + 1) → X) :
    ∃ K1 : ℝ, 0 < K1 ∧ ∀ l m : Fin (n + 1) → ℝ,
      ‖barycentricCoordMap a l - barycentricCoordMap a m‖ ≤ K1 * ‖l - m‖ := by
  let K1 : ℝ := (∑ k : Fin (n + 1), ‖a k‖) + 1
  refine ⟨K1, by positivity, fun l m ↦ ?_⟩
  calc ‖barycentricCoordMap a l - barycentricCoordMap a m‖
      = ‖∑ k : Fin (n + 1), (l k - m k) • a k‖ := by
        simp [barycentricCoordMap, Finset.sum_sub_distrib, sub_smul]
    _ ≤ ∑ k : Fin (n + 1), |l k - m k| * ‖a k‖ := (norm_sum_le _ _).trans (by
        simp [norm_smul, Real.norm_eq_abs])
    _ ≤ ∑ k : Fin (n + 1), ‖a k‖ * ‖l - m‖ := Finset.sum_le_sum fun k _ ↦ by
        rw [mul_comm (‖a k‖)]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (l - m) k) (norm_nonneg _)
    _ = (∑ k : Fin (n + 1), ‖a k‖) * ‖l - m‖ := by rw [← Finset.sum_mul]
    _ ≤ K1 * ‖l - m‖ := by gcongr; linarith

/-- If `a : Fin (n + 1) → X` is affinely independent, then `barycentricCoordMap a` satisfies a
positive reverse-Lipschitz bound on the hyperplane $\{\lambda \mid \sum_k \lambda_k = 1\}$. -/
theorem exists_bilipschitz_barycentricCoordMap {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) :
    ∃ K2 : ℝ, 0 < K2 ∧ ∀ l m : Fin (n + 1) → ℝ, ∑ k, l k = 1 → ∑ k, m k = 1 →
      ‖l - m‖ ≤ K2 * ‖barycentricCoordMap a l - barycentricCoordMap a m‖ := by
  let u := fun z : Fin n → ℝ ↦ ∑ k : Fin n, z k • (a k.castSucc - a (Fin.last n))
  let uL : (Fin n → ℝ) →ₗ[ℝ] X :=
    { toFun := u
      map_add' := fun _ _ ↦ by simp only [u, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [u, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hu_inj : LinearMap.ker uL = ⊥ := LinearMap.ker_eq_bot.mpr (by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz; ext k; exact Fintype.linearIndependent_iff.mp ha z hz k)
  obtain ⟨K, _, hK⟩ := uL.exists_antilipschitzWith hu_inj
  let K2 : ℝ := max (1 : ℝ) (n : ℝ) * (K : ℝ) + 1
  refine ⟨K2, by positivity, fun l m hl hm ↦ ?_⟩
  let z : Fin n → ℝ := fun k ↦ l k.castSucc - m k.castSucc
  have hdiff : barycentricCoordMap a l - barycentricCoordMap a m = uL z := by
    simpa [barycentricCoordMap, uL, u, z] using sum_sub_sum_eq_sum_sub_last a hl hm
  have hz_norm : ‖z‖ ≤ (K : ℝ) * ‖uL z‖ := by simpa [dist_zero_right] using hK.le_mul_dist z 0
  have hlast : |l (Fin.last n) - m (Fin.last n)| ≤ (n : ℝ) * ‖z‖ := by
    have hsum_last : l (Fin.last n) - m (Fin.last n) = -∑ k : Fin n, z k := by
      rw [Fin.sum_univ_castSucc] at hl hm; simp only [z, Finset.sum_sub_distrib]; linarith
    rw [hsum_last, abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (l1Norm_le_card_mul_norm z)
  have hlm_norm : ‖l - m‖ ≤ max (1 : ℝ) (n : ℝ) * ‖z‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simpa [Real.norm_eq_abs] using hlast.trans (by gcongr; exact le_max_right 1 (n : ℝ))
    · exact (norm_le_pi_norm z i).trans
        (le_mul_of_one_le_left (norm_nonneg z) (le_max_left 1 (n : ℝ)))
  calc ‖l - m‖ ≤ max (1 : ℝ) (n : ℝ) * ‖z‖ := hlm_norm
    _ ≤ max (1 : ℝ) (n : ℝ) * ((K : ℝ) * ‖uL z‖) := by gcongr
    _ = (max (1 : ℝ) (n : ℝ) * (K : ℝ)) * ‖barycentricCoordMap a l - barycentricCoordMap a m‖ := by
        rw [hdiff, mul_assoc]
    _ ≤ K2 * ‖barycentricCoordMap a l - barycentricCoordMap a m‖ := by gcongr; linarith

/-- For affinely independent $a_1, \dots, a_{n+1}$ in a real normed space, `barycentricCoordMap a`
induces a uniform equivalence between `affHull (stdSimplex n)` and `affHull (Set.range a)`. -/
def barycentricAffHullEquiv {n : ℕ} {a : Fin (n + 1) → X} (ha : IsAffinelyIndependent a) :
    (affHull (stdSimplex n)) ≃ᵤ (affHull (Set.range a)) := by
  classical
  have hsum1 : ∀ l : affHull (stdSimplex n), ∑ k, l.1 k = 1 := fun l ↦
    (Set.ext_iff.mp (affHull_stdSimplex n) l.1).mp l.2
  have hmem_aff (l : affHull (stdSimplex n)) :
      barycentricCoordMap a l.1 ∈ affHull (Set.range a) := by
    rw [affHull_eq_affineSpan, barycentricCoordMap,
      ← Finset.univ.affineCombination_eq_linear_combination a l.1 (hsum1 l)]
    exact affineCombination_mem_affineSpan (hsum1 l) a
  let invFun : affHull (Set.range a) → affHull (stdSimplex n) := fun x ↦
    let l := Classical.choose (existsUnique_barycentricCoords_of_mem_affHull ha x.2).exists
    have hl := Classical.choose_spec (existsUnique_barycentricCoords_of_mem_affHull ha x.2).exists
    ⟨l, (Set.ext_iff.mp (affHull_stdSimplex n) l).mpr hl.1⟩
  have hright_val : ∀ x, barycentricCoordMap a (invFun x).1 = x.1 := fun x ↦
    (Classical.choose_spec (existsUnique_barycentricCoords_of_mem_affHull ha x.2).exists).2.symm
  refine
    { toFun := fun l ↦ ⟨barycentricCoordMap a l.1, hmem_aff l⟩
      invFun := invFun
      left_inv := fun l ↦ Subtype.ext ((existsUnique_barycentricCoords_of_mem_affHull ha
        (hmem_aff l)).unique (Classical.choose_spec
          (existsUnique_barycentricCoords_of_mem_affHull ha (hmem_aff l)).exists) ⟨hsum1 l, rfl⟩)
      right_inv := fun x ↦ Subtype.ext (hright_val x)
      uniformContinuous_toFun := by
        obtain ⟨K1, hK1_pos, hK1⟩ := barycentricCoordMap_lipschitz a
        refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε / K1, div_pos hε hK1_pos, ?_⟩
        intro l m hlm; rw [Subtype.dist_eq, dist_eq_norm] at hlm ⊢
        calc ‖barycentricCoordMap a l.1 - barycentricCoordMap a m.1‖
            ≤ K1 * ‖l.1 - m.1‖ := hK1 l.1 m.1
          _ < K1 * (ε / K1) := by gcongr
          _ = ε := by field_simp [hK1_pos.ne']
      uniformContinuous_invFun := by
        obtain ⟨K2, hK2_pos, hK2⟩ := exists_bilipschitz_barycentricCoordMap ha
        refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε / K2, div_pos hε hK2_pos, ?_⟩
        intro x y hxy; rw [Subtype.dist_eq, dist_eq_norm] at hxy ⊢
        calc ‖(invFun x).1 - (invFun y).1‖
            ≤ K2 * ‖barycentricCoordMap a (invFun x).1 - barycentricCoordMap a (invFun y).1‖ :=
              hK2 _ _ (hsum1 (invFun x)) (hsum1 (invFun y))
          _ = K2 * ‖x.1 - y.1‖ := by rw [hright_val x, hright_val y]
          _ < K2 * (ε / K2) := by gcongr
          _ = ε := by field_simp [hK2_pos.ne'] }

@[simp] theorem barycentricAffHullEquiv_apply {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) (l : affHull (stdSimplex n)) :
    (barycentricAffHullEquiv ha l : X) = barycentricCoordMap a l.1 := rfl

/-- For affinely independent $a_1, \dots, a_{n+1}$ in a real normed space, `barycentricCoordMap a`
is uniformly bicontinuous from `affHull (stdSimplex n)` onto `affHull (Set.range a)`. -/
theorem isUniformlyBicontinuousOn_barycentricCoordMap_affHull {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) :
    IsUniformlyBicontinuousOn (barycentricCoordMap a)
      (affHull (stdSimplex n)) (affHull (Set.range a)) :=
  isUniformlyBicontinuousOn_of_uniformEquiv (barycentricCoordMap a)
    (barycentricAffHullEquiv ha) (fun _ ↦ rfl)

/-- Two subsets (in particular, two $n$-simplices in real normed spaces) in uniform spaces are
equivalent if there exists a uniformly bicontinuous bijection between them. -/
def AreSimplicesEquivalent {Y Z : Type*} [UniformSpace Y] [UniformSpace Z]
    (S : Set Y) (S' : Set Z) : Prop := Nonempty (S ≃ᵤ S')

/-- Definitional unfolding of `AreSimplicesEquivalent`. -/
theorem areSimplicesEquivalent_def {Y Z : Type*} [UniformSpace Y] [UniformSpace Z]
    (S : Set Y) (S' : Set Z) :
    AreSimplicesEquivalent S S' ↔ Nonempty (S ≃ᵤ S') := Iff.rfl

/-- In nonempty uniform spaces, `AreSimplicesEquivalent S S'` holds iff there exists a map
`f : Y → Z` that is uniformly bicontinuous from `S` onto `S'`. -/
theorem areSimplicesEquivalent_iff_exists_isUniformlyBicontinuousOn {Y Z : Type*}
    [UniformSpace Y] [UniformSpace Z] [Nonempty Y] [Nonempty Z] (S : Set Y) (S' : Set Z) :
    AreSimplicesEquivalent S S' ↔ ∃ f : Y → Z, IsUniformlyBicontinuousOn f S S' := by
  classical
  constructor
  · rintro ⟨e⟩
    let f : Y → Z := fun y ↦ if hy : y ∈ S then (e ⟨y, hy⟩).1 else Classical.arbitrary Z
    exact ⟨f, isUniformlyBicontinuousOn_of_uniformEquiv f e (fun x ↦ by simp [f, x.2])⟩
  · rintro ⟨f, hbij, hf_uc, g, hbij_g, hleft, hright, hg_uc⟩
    exact ⟨⟨⟨fun y ↦ ⟨f y.1, hbij.mapsTo y.2⟩, fun z ↦ ⟨g z.1, hbij_g.mapsTo z.2⟩,
        fun y ↦ Subtype.ext (hleft y.2), fun z ↦ Subtype.ext (hright z.2)⟩,
      (uniformContinuousOn_iff_restrict.mp hf_uc).subtype_mk _,
      (uniformContinuousOn_iff_restrict.mp hg_uc).subtype_mk _⟩⟩

/-- For affinely independent $a_1, \dots, a_{n+1}$ in a real normed space, restricting
`barycentricCoordMap a` yields a uniform equivalence from `stdSimplex n` onto `simplex a`. -/
def barycentricSimplexEquiv {n : ℕ} {a : Fin (n + 1) → X} (ha : IsAffinelyIndependent a) :
    (stdSimplex n) ≃ᵤ (simplex a) := by
  classical
  let eAff := barycentricAffHullEquiv ha
  have hmap : ∀ l ∈ stdSimplex n, barycentricCoordMap a l ∈ simplex a := fun l hl ↦ by
    obtain ⟨hl0, hl1⟩ := mem_stdSimplex_iff.mp hl
    exact (mem_simplex_iff a).mpr ⟨l, hl0, hl1, rfl⟩
  have hinv_map : ∀ x : simplex a,
      (eAff.symm ⟨x.1, convHull_subset_affHull _ x.2⟩).1 ∈ stdSimplex n := fun x ↦ by
    obtain ⟨l, hl0, hl1, hxl⟩ := (mem_simplex_iff a).mp x.2
    have hl_aff : l ∈ affHull (stdSimplex n) :=
      (Set.ext_iff.mp (affHull_stdSimplex n) l).mpr hl1
    have hval : eAff.symm ⟨x.1, convHull_subset_affHull _ x.2⟩ = ⟨l, hl_aff⟩ := by
      have hx_eq : (⟨x.1, convHull_subset_affHull _ x.2⟩ : affHull (Set.range a)) =
          eAff ⟨l, hl_aff⟩ := Subtype.ext hxl
      rw [hx_eq, eAff.symm_apply_apply]
    rw [congrArg Subtype.val hval, mem_stdSimplex_iff]
    exact ⟨hl0, hl1⟩
  let toFun : stdSimplex n → simplex a := fun l ↦ ⟨barycentricCoordMap a l.1, hmap l.1 l.2⟩
  let invFun : simplex a → stdSimplex n :=
    fun x ↦ ⟨(eAff.symm ⟨x.1, convHull_subset_affHull _ x.2⟩).1, hinv_map x⟩
  have hleft : Function.LeftInverse invFun toFun := fun l ↦ Subtype.ext (by
    change (eAff.symm ⟨barycentricCoordMap a l.1, _⟩).1 = l.1
    rw [show (⟨barycentricCoordMap a l.1, convHull_subset_affHull (Set.range a)
        (hmap l.1 l.2)⟩ : affHull (Set.range a)) = eAff ⟨l.1, subset_affHull l.2⟩ from rfl,
      eAff.symm_apply_apply])
  have hright : Function.RightInverse invFun toFun := fun x ↦ Subtype.ext (by
    change barycentricCoordMap a (eAff.symm ⟨x.1, convHull_subset_affHull _ x.2⟩).1 = x.1
    exact congrArg Subtype.val (eAff.apply_symm_apply ⟨x.1, convHull_subset_affHull _ x.2⟩))
  have huc_to : UniformContinuous toFun :=
    (uniformContinuous_subtype_val.comp (eAff.uniformContinuous.comp
      (uniformContinuous_subtype_val.subtype_mk (f := Subtype.val)
        (fun l : stdSimplex n ↦ subset_affHull l.2)))).subtype_mk _
  have huc_inv : UniformContinuous invFun :=
    (uniformContinuous_subtype_val.comp (eAff.symm.uniformContinuous.comp
      (uniformContinuous_subtype_val.subtype_mk (f := Subtype.val)
        (fun x : simplex a ↦ convHull_subset_affHull _ x.2)))).subtype_mk _
  exact ⟨⟨toFun, invFun, hleft, hright⟩, huc_to, huc_inv⟩

@[simp] theorem barycentricSimplexEquiv_apply {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) (l : stdSimplex n) :
    (barycentricSimplexEquiv ha l : X) = barycentricCoordMap a l.1 := rfl

/-- For affinely independent `a : Fin (n + 1) → X` in a real normed space,
`barycentricCoordMap a` is uniformly bicontinuous from `stdSimplex n` onto `simplex a`. -/
theorem isUniformlyBicontinuousOn_barycentricCoordMap_simplex {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) :
    IsUniformlyBicontinuousOn (barycentricCoordMap a) (stdSimplex n) (simplex a) :=
  isUniformlyBicontinuousOn_of_uniformEquiv (barycentricCoordMap a)
    (barycentricSimplexEquiv ha) (fun _ ↦ rfl)

/-- Every $n$-simplex `simplex a` with affinely independent vertices in a real normed space is
equivalent to `stdSimplex n`. -/
theorem areSimplicesEquivalent_stdSimplex {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) : AreSimplicesEquivalent (stdSimplex n) (simplex a) :=
  ⟨barycentricSimplexEquiv ha⟩

/-- Explicit uniform equivalence between two $n$-simplices `simplex a` and `simplex a'` with
affinely independent vertices (in possibly different real normed spaces), sending
$\sum \lambda_k a_k$ to $\sum \lambda_k a'_k$. -/
def simplexTransitionEquiv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {a : Fin (n + 1) → X} {a' : Fin (n + 1) → Y}
    (ha : IsAffinelyIndependent a) (ha' : IsAffinelyIndependent a') : (simplex a) ≃ᵤ (simplex a') :=
  (barycentricSimplexEquiv ha).symm.trans (barycentricSimplexEquiv ha')

/-- For $\lambda \in \Delta_n$, `simplexTransitionEquiv ha ha'` maps $\sum_k \lambda_k a_k$ to
$\sum_k \lambda_k a'_k$. -/
theorem simplexTransitionEquiv_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {a : Fin (n + 1) → X} {a' : Fin (n + 1) → Y}
    (ha : IsAffinelyIndependent a) (ha' : IsAffinelyIndependent a')
    {l : Fin (n + 1) → ℝ} (hl : l ∈ stdSimplex n) :
    (simplexTransitionEquiv ha ha' ⟨∑ k, l k • a k,
      (mem_simplex_iff a).mpr ⟨l, (mem_stdSimplex_iff.mp hl).1,
        (mem_stdSimplex_iff.mp hl).2, rfl⟩⟩ : Y) = ∑ k, l k • a' k := by
  have h1 : (⟨∑ k, l k • a k, (mem_simplex_iff a).mpr ⟨l, (mem_stdSimplex_iff.mp hl).1,
      (mem_stdSimplex_iff.mp hl).2, rfl⟩⟩ : simplex a) =
      barycentricSimplexEquiv ha ⟨l, hl⟩ := Subtype.ext (by simp [barycentricCoordMap])
  rw [simplexTransitionEquiv, UniformEquiv.trans_apply, h1, UniformEquiv.symm_apply_apply]
  simp [barycentricCoordMap]

/-- Any two $n$-simplices `simplex a` and `simplex a'` with affinely independent vertices in
(possibly different) real normed spaces are equivalent. -/
theorem areSimplicesEquivalent_of_isAffinelyIndependent {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} {a : Fin (n + 1) → X}
    {a' : Fin (n + 1) → Y} (ha : IsAffinelyIndependent a) (ha' : IsAffinelyIndependent a') :
    AreSimplicesEquivalent (simplex a) (simplex a') := ⟨simplexTransitionEquiv ha ha'⟩

/-- Every $n$-simplex `simplex a` with affinely independent vertices in a real normed space is
compact (for every $n : \mathbb{N}$). -/
theorem isCompact_simplex {n : ℕ} {a : Fin (n + 1) → X} (ha : IsAffinelyIndependent a) :
    IsCompact (simplex a) := by
  let e := barycentricSimplexEquiv ha
  have hrange : Set.range (fun l : stdSimplex n ↦ (e l : X)) = simplex a := by
    ext x; constructor
    · rintro ⟨l, rfl⟩; exact (e l).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  have : CompactSpace (stdSimplex n) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex n)
  simpa [hrange] using isCompact_univ.image (continuous_subtype_val.comp e.continuous)

/-- For $n \ge 1$, affinely independent $a_1, \dots, a_{n+1}$ in a real normed space, and
$x = \sum_k \lambda_k a_k$ with $\lambda \in \Delta_n$, the distance from $x$ to the facet
opposite $a_\nu$ is positive iff $\lambda_\nu > 0$. -/
theorem pos_infDist_simplexOppositeFace_iff {n : ℕ} (hn : 0 < n) {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) (ν : Fin (n + 1)) {l : Fin (n + 1) → ℝ}
    (hl : l ∈ stdSimplex n) :
    0 < Metric.infDist (∑ k, l k • a k) (simplexOppositeFace a ν) ↔ 0 < l ν := by
  obtain ⟨hl0, hl1⟩ := mem_stdSimplex_iff.mp hl
  have hF_ne : (simplexOppositeFace a ν).Nonempty := by
    have hne : ∃ j : Fin (n + 1), j ≠ ν := by
      rcases eq_or_ne (0 : Fin (n + 1)) ν with h0 | h0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by
          have : (1 : ℕ) = 0 := congrArg Fin.val (h.trans h0.symm); omega⟩
      · exact ⟨0, h0⟩
    obtain ⟨j, hj⟩ := hne
    rw [simplexOppositeFace, convHull_eq_convexHull]
    exact ⟨a j, subset_convexHull ℝ _ ⟨j, hj, rfl⟩⟩
  have hF_closed : IsClosed (simplexOppositeFace a ν) := by
    rw [simplexOppositeFace, convHull_eq_convexHull]
    exact ((Set.finite_range a).subset (Set.image_subset_range _ _)).isCompact_convexHull ℝ
      |>.isClosed
  constructor
  · intro hdist
    refine lt_of_le_of_ne (hl0 ν) fun hzero ↦ ?_
    have hxF : (∑ k, l k • a k) ∈ simplexOppositeFace a ν :=
      (mem_simplexOppositeFace_iff_coord_zero ha hl0 hl1).mpr hzero.symm
    linarith [Metric.infDist_zero_of_mem hxF]
  · intro hpos
    have hx_not_F : (∑ k, l k • a k) ∉ simplexOppositeFace a ν := fun hxF ↦ by
      linarith [(mem_simplexOppositeFace_iff_coord_zero ha hl0 hl1).mp hxF]
    exact (hF_closed.notMem_iff_infDist_pos hF_ne).mp hx_not_F

end NormedBarycentric

end UniformBicontinuityAndEquivalences

section BarycentricRatioAndRayIntersection

/-- For $n : \mathbb{N}$, $\lambda \in \Delta_n$, and $\mu \in \mathbb{R}^{n+1}$,
$\sum_{k=1}^n |\mu_k (1 - \lambda_{n+1}) - \lambda_k (1 - \mu_{n+1})| \le
2 \sum_{k=1}^{n+1} |\mu_k - \lambda_k|$. -/
theorem sum_abs_cross_sub_le {n : ℕ} {l : Fin (n + 1) → ℝ} (hl : l ∈ stdSimplex n)
    (m : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, |m k.castSucc * (1 - l (Fin.last n)) - l k.castSucc * (1 - m (Fin.last n))| ≤
      2 * ∑ k : Fin (n + 1), |m k - l k| := by
  obtain ⟨hl0, hl1⟩ := mem_stdSimplex_iff.mp hl
  have hlast_le : l (Fin.last n) ≤ 1 :=
    hl1 ▸ Finset.single_le_sum (fun j _ ↦ hl0 j) (Finset.mem_univ (Fin.last n))
  have hterm : ∀ k : Fin n,
      |m k.castSucc * (1 - l (Fin.last n)) - l k.castSucc * (1 - m (Fin.last n))| ≤
        2 * |m k.castSucc - l k.castSucc| + l k.castSucc * |m (Fin.last n) - l (Fin.last n)| := by
    intro k
    rw [show m k.castSucc * (1 - l (Fin.last n)) - l k.castSucc * (1 - m (Fin.last n)) =
        (1 - l (Fin.last n)) * (m k.castSucc - l k.castSucc) +
          l k.castSucc * (m (Fin.last n) - l (Fin.last n)) from by ring]
    have h1 : |(1 - l (Fin.last n)) * (m k.castSucc - l k.castSucc)| ≤
        2 * |m k.castSucc - l k.castSucc| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hlast_le)]
      exact mul_le_mul_of_nonneg_right (by linarith [hl0 (Fin.last n)]) (abs_nonneg _)
    have h2 : |l k.castSucc * (m (Fin.last n) - l (Fin.last n))| =
        l k.castSucc * |m (Fin.last n) - l (Fin.last n)| := by
      rw [abs_mul, abs_of_nonneg (hl0 k.castSucc)]
    exact (abs_add_le _ _).trans (by linarith)
  have hsum_cast : ∑ k : Fin n, l k.castSucc ≤ 1 := by
    rw [Fin.sum_univ_castSucc] at hl1; linarith [hl0 (Fin.last n)]
  calc ∑ k : Fin n, |m k.castSucc * (1 - l (Fin.last n)) - l k.castSucc * (1 - m (Fin.last n))|
      ≤ ∑ k : Fin n, (2 * |m k.castSucc - l k.castSucc| +
          l k.castSucc * |m (Fin.last n) - l (Fin.last n)|) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 2 * ∑ k : Fin n, |m k.castSucc - l k.castSucc| +
          (∑ k : Fin n, l k.castSucc) * |m (Fin.last n) - l (Fin.last n)| := by
        simp [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    _ ≤ 2 * ∑ k : Fin n, |m k.castSucc - l k.castSucc| +
          1 * |m (Fin.last n) - l (Fin.last n)| := by gcongr
    _ ≤ 2 * (∑ k : Fin n, |m k.castSucc - l k.castSucc| + |m (Fin.last n) - l (Fin.last n)|) := by
        linarith [abs_nonneg (m (Fin.last n) - l (Fin.last n))]
    _ = 2 * ∑ k : Fin (n + 1), |m k - l k| := by rw [Fin.sum_univ_castSucc]

/-- For $n : \mathbb{N}$, $\lambda \in \Delta_n$ with $\lambda_{n+1} < 1$, $\theta > 0$, and
$\mu \in \mathbb{R}^{n+1}$ satisfying $|1 - \mu_{n+1}| \ge \theta (1 - \lambda_{n+1})$, we have
$\sum_{k=1}^n \left|\frac{\mu_k}{1 - \mu_{n+1}} - \frac{\lambda_k}{1 - \lambda_{n+1}}\right|
\le \frac{2}{\theta (1 - \lambda_{n+1})^2} \sum_{k=1}^{n+1} |\mu_k - \lambda_k|$. -/
theorem sum_abs_div_sub_div_le {n : ℕ} {l : Fin (n + 1) → ℝ} (hl : l ∈ stdSimplex n)
    (hlast : l (Fin.last n) < 1) {θ : ℝ} (hθ0 : 0 < θ)
    {m : Fin (n + 1) → ℝ} (hm : θ * (1 - l (Fin.last n)) ≤ |1 - m (Fin.last n)|) :
    ∑ k : Fin n, |m k.castSucc / (1 - m (Fin.last n)) - l k.castSucc / (1 - l (Fin.last n))| ≤
      2 / (θ * (1 - l (Fin.last n)) ^ 2) * ∑ k : Fin (n + 1), |m k - l k| := by
  have h1l_pos : 0 < 1 - l (Fin.last n) := sub_pos.mpr hlast
  have h1m_pos : 0 < |1 - m (Fin.last n)| := lt_of_lt_of_le (mul_pos hθ0 h1l_pos) hm
  have h1m_ne : 1 - m (Fin.last n) ≠ 0 := abs_pos.mp h1m_pos
  have hrewrite : ∀ k : Fin n,
      |m k.castSucc / (1 - m (Fin.last n)) - l k.castSucc / (1 - l (Fin.last n))| =
        |m k.castSucc * (1 - l (Fin.last n)) - l k.castSucc * (1 - m (Fin.last n))| /
          (|1 - m (Fin.last n)| * (1 - l (Fin.last n))) := fun k ↦ by
    rw [div_sub_div _ _ h1m_ne h1l_pos.ne', abs_div, abs_mul, abs_of_pos h1l_pos]
    congr 2; ring
  simp_rw [hrewrite, ← Finset.sum_div]
  have hnum := sum_abs_cross_sub_le hl m
  have hden : θ * (1 - l (Fin.last n)) ^ 2 ≤ |1 - m (Fin.last n)| * (1 - l (Fin.last n)) := by
    calc θ * (1 - l (Fin.last n)) ^ 2 = (θ * (1 - l (Fin.last n))) * (1 - l (Fin.last n)) := by ring
      _ ≤ |1 - m (Fin.last n)| * (1 - l (Fin.last n)) := mul_le_mul_of_nonneg_right hm h1l_pos.le
  calc (∑ k : Fin n, |m k.castSucc * (1 - l (Fin.last n)) - l k.castSucc * (1 - m (Fin.last n))|) /
        (|1 - m (Fin.last n)| * (1 - l (Fin.last n)))
      ≤ (2 * ∑ k : Fin (n + 1), |m k - l k|) / (|1 - m (Fin.last n)| * (1 - l (Fin.last n))) :=
        div_le_div_of_nonneg_right hnum (mul_pos h1m_pos h1l_pos).le
    _ ≤ (2 * ∑ k : Fin (n + 1), |m k - l k|) / (θ * (1 - l (Fin.last n)) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 2 / (θ * (1 - l (Fin.last n)) ^ 2) * ∑ k : Fin (n + 1), |m k - l k| := by ring

/-- The open standard $n$-simplex $\Delta_n^+ = \{\lambda \in \Delta_n \mid \forall k,\,
\lambda_k > 0\}$. -/
def openStdSimplex (n : ℕ) : Set (Fin (n + 1) → ℝ) := {l ∈ stdSimplex n | ∀ k, 0 < l k}

/-- Definitional unfolding of `openStdSimplex`. -/
theorem openStdSimplex_def (n : ℕ) : openStdSimplex n = {l ∈ stdSimplex n | ∀ k, 0 < l k} := rfl

@[simp] theorem mem_openStdSimplex_iff {n : ℕ} {l : Fin (n + 1) → ℝ} :
    l ∈ openStdSimplex n ↔ (∀ k, 0 < l k) ∧ ∑ k, l k = 1 := by
  simp only [openStdSimplex, Set.mem_ofPred_eq, mem_stdSimplex_iff]
  exact ⟨fun ⟨⟨_, h1⟩, hpos⟩ ↦ ⟨hpos, h1⟩, fun ⟨hpos, h1⟩ ↦ ⟨⟨fun k ↦ (hpos k).le, h1⟩, hpos⟩⟩

section RayIntersection

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For affinely independent $a_1, \dots, a_{n+1}$ in a real normed space,
$F = \mathsf{co}\{a_1, \dots, a_n\}$, and $c = \sum_k \lambda_k a_k$ with $\lambda \in \Delta_n$
and $\lambda_{n+1} < 1$ (without requiring $\lambda_{n+1} > 0$), there is a unique intersection
point $y$ of the line $a_{n+1} + \mathbb{R}(c - a_{n+1})$ with $F$. -/
theorem existsUnique_line_inter_oppositeFace {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {l : Fin (n + 1) → ℝ} (hl : l ∈ stdSimplex n)
    (hlast_lt : l (Fin.last n) < 1) :
    let F := simplexOppositeFace a (Fin.last n)
    let c := ∑ k, l k • a k
    ∃! y : X, (∃ t : ℝ, y = a (Fin.last n) + t • (c - a (Fin.last n))) ∧ y ∈ F := by
  classical
  intro F c
  let b := ∑ k : Fin n, (l k.castSucc / (1 - l (Fin.last n))) • a k.castSucc
  obtain ⟨hl0, hl1⟩ := mem_stdSimplex_iff.mp hl
  have h1l_pos : 0 < 1 - l (Fin.last n) := sub_pos.mpr hlast_lt
  have hcast : ∑ k : Fin n, l k.castSucc = 1 - l (Fin.last n) := by
    rw [Fin.sum_univ_castSucc] at hl1; linarith
  have hline_eval : a (Fin.last n) + (1 / (1 - l (Fin.last n))) • (c - a (Fin.last n)) = b := by
    have hc_eq :
        c = l (Fin.last n) • a (Fin.last n) + ∑ k : Fin n, l k.castSucc • a k.castSucc := by
      dsimp [c]; rw [Fin.sum_univ_castSucc, add_comm]
    rw [show a (Fin.last n) + (1 / (1 - l (Fin.last n))) • (c - a (Fin.last n)) =
        (1 - 1 / (1 - l (Fin.last n))) • a (Fin.last n) + (1 / (1 - l (Fin.last n))) • c from by
      module, hc_eq, smul_add, smul_smul, ← add_assoc, ← add_smul, Finset.smul_sum]
    rw [show (1 - 1 / (1 - l (Fin.last n)) + 1 / (1 - l (Fin.last n)) * l (Fin.last n)) = 0 from
      by field_simp [h1l_pos.ne']; ring, zero_smul, zero_add]
    dsimp [b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]; congr 1; ring
  have hbF : b ∈ F := by
    dsimp [b, F]; rw [simplexOppositeFace, convHull_eq_convexHull]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ div_nonneg (hl0 k.castSucc) h1l_pos.le)
      (by rw [← Finset.sum_div, hcast, div_self h1l_pos.ne']) fun k _ ↦
        subset_convexHull ℝ _ ⟨k.castSucc, Fin.castSucc_ne_last k, rfl⟩
  refine ⟨b, ⟨⟨1 / (1 - l (Fin.last n)), hline_eval.symm⟩, hbF⟩, ?_⟩
  rintro y ⟨⟨t, hy_line⟩, hyF⟩
  obtain ⟨η, hη0, hη1, hy_eta⟩ :=
    (mem_simplex_iff a).mp (simplexOppositeFace_subset_simplex a (Fin.last n) hyF)
  have hη_last : η (Fin.last n) = 0 := by
    rw [← mem_simplexOppositeFace_iff_coord_zero ha hη0 hη1, ← hy_eta]; exact hyF
  let ξ : Fin (n + 1) → ℝ := Fin.snoc (fun k : Fin n ↦ t * l k.castSucc)
    (1 - t + t * l (Fin.last n))
  have hξ_sum : ∑ k, ξ k = 1 := by
    rw [Fin.sum_univ_castSucc]; simp only [ξ, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum,
      hcast]; ring
  have hy_xi : y = ∑ k, ξ k • a k := by
    rw [hy_line, show a (Fin.last n) + t • (c - a (Fin.last n)) =
      (1 - t) • a (Fin.last n) + t • c from by module]
    dsimp [c]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [ξ, Fin.snoc_castSucc, Fin.snoc_last, smul_add, Finset.smul_sum, smul_smul, add_smul]
    module
  have h_eq_coords : η = ξ := by_contra fun hne ↦
    sum_smul_ne_of_ne_of_sum_eq_one ha hne hη1 hξ_sum (hy_eta.symm.trans hy_xi)
  have ht_eq : 1 - t + t * l (Fin.last n) = 0 := by
    simpa [ξ, hη_last] using (congrFun h_eq_coords (Fin.last n)).symm
  have ht_val : t = 1 / (1 - l (Fin.last n)) := eq_div_of_mul_eq h1l_pos.ne' (by linarith)
  rw [hy_line, ht_val, hline_eval]

/-- For affinely independent $a_1, \dots, a_{n+1}$ in a real normed space, $\lambda \in \Delta_n$
with $0 < \lambda_{n+1} < 1$, $c = \sum_k \lambda_k a_k$,
$b = \sum_{k=1}^n \frac{\lambda_k}{1 - \lambda_{n+1}} a_k$, $F$ the facet opposite $a_{n+1}$, and
$r > 0$, there exists $\delta > 0$ such that for all $\xi \in \mathbb{R}^{n+1}$ with
$\sum_k \xi_k = 1$ and $\|\sum_k \xi_k a_k - c\| < \delta$, we have $0 < \xi_{n+1} < 1$ and
$\sum_{k=1}^n \frac{\xi_k}{1 - \xi_{n+1}} a_k \in B_X(b, r) \cap \mathsf{aff}(F)$. -/
theorem exists_delta_ray_mem_ball_inter_affHull {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {l : Fin (n + 1) → ℝ} (hl : l ∈ stdSimplex n)
    (hlast_pos : 0 < l (Fin.last n)) (hlast_lt : l (Fin.last n) < 1) {r : ℝ} (hr : 0 < r) :
    let F := simplexOppositeFace a (Fin.last n)
    let c := ∑ k, l k • a k
    let b := ∑ k : Fin n, (l k.castSucc / (1 - l (Fin.last n))) • a k.castSucc
    ∃ δ > 0, ∀ ξ : Fin (n + 1) → ℝ, ∑ k, ξ k = 1 →
      ‖∑ k, ξ k • a k - c‖ < δ →
        0 < ξ (Fin.last n) ∧ ξ (Fin.last n) < 1 ∧
          (∑ k : Fin n, (ξ k.castSucc / (1 - ξ (Fin.last n))) • a k.castSucc) ∈
            Metric.ball b r ∩ affHull F := by
  intro F c b
  obtain ⟨_, hl1⟩ := mem_stdSimplex_iff.mp hl
  have h1l_pos : 0 < 1 - l (Fin.last n) := sub_pos.mpr hlast_lt
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n + 1) ↦ ‖a k‖) + 1
  have hM_pos : 0 < M := by
    have := le_trans (norm_nonneg (a 0)) (Finset.le_sup' (fun k ↦ ‖a k‖) (Finset.mem_univ 0))
    linarith
  have hM_ge : ∀ k : Fin (n + 1), ‖a k‖ ≤ M := fun k ↦
    (Finset.le_sup' (fun j ↦ ‖a j‖) (Finset.mem_univ k)).trans (by linarith)
  let ε : ℝ := (1 / 2 : ℝ) * min (l (Fin.last n))
    (min (1 - l (Fin.last n)) ((1 - l (Fin.last n)) ^ 2 * r / (2 * M)))
  have hε_pos : 0 < ε := by
    dsimp [ε]; exact mul_pos (by norm_num) (lt_min hlast_pos (lt_min h1l_pos (by positivity)))
  obtain ⟨δ, hδ_pos, hδ1, _⟩ := exists_delta_l1Norm_and_norm_sub ha hε_pos
  refine ⟨δ, hδ_pos, fun ξ hξ1 hxc ↦ ?_⟩
  have hsum_abs : ∑ k, |ξ k - l k| < ε := hδ1 ξ l hξ1 hl1 hxc
  have hlast_abs : |ξ (Fin.last n) - l (Fin.last n)| < ε := lt_of_le_of_lt
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (ξ j - l j)) (Finset.mem_univ (Fin.last n)))
    hsum_abs
  have hε_le1 : ε ≤ (1 / 2 : ℝ) * l (Fin.last n) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have hε_le2 : ε ≤ (1 / 2 : ℝ) * (1 - l (Fin.last n)) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hε_le3 : ε ≤ (1 / 2 : ℝ) * ((1 - l (Fin.last n)) ^ 2 * r / (2 * M)) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hξ_pos : 0 < ξ (Fin.last n) := by
    have := (abs_lt.mp (hlast_abs.trans_le hε_le1)).1; linarith
  have hξ_lt : ξ (Fin.last n) < 1 := by
    have := (abs_lt.mp (hlast_abs.trans_le hε_le2)).2; linarith
  have h1ξ_pos : 0 < 1 - ξ (Fin.last n) := sub_pos.mpr hξ_lt
  have hθ_bound : (1 / 2 : ℝ) * (1 - l (Fin.last n)) ≤ |1 - ξ (Fin.last n)| := by
    rw [abs_of_pos h1ξ_pos]; have := (abs_lt.mp (hlast_abs.trans_le hε_le2)).2; linarith
  refine ⟨hξ_pos, hξ_lt, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (∑ k : Fin n, (ξ k.castSucc / (1 - ξ (Fin.last n))) • a k.castSucc) - b =
        ∑ k : Fin n, (ξ k.castSucc / (1 - ξ (Fin.last n)) -
          l k.castSucc / (1 - l (Fin.last n))) • a k.castSucc := by
      simp [b, Finset.sum_sub_distrib, sub_smul]
    have hlemma6 := sum_abs_div_sub_div_le hl hlast_lt (by norm_num : (0 : ℝ) < 1 / 2) hθ_bound
    calc ‖(∑ k : Fin n, (ξ k.castSucc / (1 - ξ (Fin.last n))) • a k.castSucc) - b‖
        = ‖∑ k : Fin n, (ξ k.castSucc / (1 - ξ (Fin.last n)) -
            l k.castSucc / (1 - l (Fin.last n))) • a k.castSucc‖ := by rw [hsub]
      _ ≤ ∑ k : Fin n, |ξ k.castSucc / (1 - ξ (Fin.last n)) -
            l k.castSucc / (1 - l (Fin.last n))| * M :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hM_ge k.castSucc)
              (abs_nonneg _))
      _ = M * ∑ k : Fin n, |ξ k.castSucc / (1 - ξ (Fin.last n)) -
            l k.castSucc / (1 - l (Fin.last n))| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ M * (2 / ((1 / 2 : ℝ) * (1 - l (Fin.last n)) ^ 2) * ∑ k, |ξ k - l k|) := by gcongr
      _ < M * (2 / ((1 / 2 : ℝ) * (1 - l (Fin.last n)) ^ 2) * ε) := by gcongr
      _ ≤ M * (2 / ((1 / 2 : ℝ) * (1 - l (Fin.last n)) ^ 2) *
            ((1 / 2 : ℝ) * ((1 - l (Fin.last n)) ^ 2 * r / (2 * M)))) := by gcongr
      _ = r := by field_simp [h1l_pos.ne', hM_pos.ne']
  · rw [affHull_eq_affineSpan]
    let w : Fin n → ℝ := fun k ↦ ξ k.castSucc / (1 - ξ (Fin.last n))
    have hw_sum : ∑ k : Fin n, w k = 1 := by
      dsimp [w]; rw [← Finset.sum_div]
      have hcast : ∑ k : Fin n, ξ k.castSucc = 1 - ξ (Fin.last n) := by
        rw [Fin.sum_univ_castSucc] at hξ1; linarith
      rw [hcast, div_self h1ξ_pos.ne']
    have hmem := affineCombination_mem_affineSpan hw_sum (fun k : Fin n ↦ a k.castSucc)
    rw [Finset.univ.affineCombination_eq_linear_combination _ w hw_sum] at hmem
    refine affineSpan_mono ℝ ?_ hmem
    rintro _ ⟨k, rfl⟩
    dsimp [F]; rw [simplexOppositeFace, convHull_eq_convexHull]
    exact subset_convexHull ℝ _ ⟨k.castSucc, Fin.castSucc_ne_last k, rfl⟩

end RayIntersection

end BarycentricRatioAndRayIntersection

end Papers.arxiv_2509_20633
