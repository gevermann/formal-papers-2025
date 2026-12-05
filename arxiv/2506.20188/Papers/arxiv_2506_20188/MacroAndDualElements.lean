module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2506_20188.DualAndPiola
public import Papers.arxiv_2506_20188.ReferenceCells

/-!
# Macroelement Sub-Cell Splits, `P1-iso-P2`, and Barycentric Dual Elements

This module formalizes the macroelement sub-cell splits, the
`P1-iso-P2` macroelement, the barycentric dual grid, and
degree-0 and degree-1 scalar-valued barycentric dual elements from Section 2.1 of
`arXiv:2506.20188` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_20188.mkFin2Triangle`, `Papers.arxiv_2506_20188.baryWeights2D`,
  `Papers.arxiv_2506_20188.TriSplit`, `Papers.arxiv_2506_20188.IsTriangleSubdivision`,
  `Papers.arxiv_2506_20188.refineTriSplit`, `Papers.arxiv_2506_20188.IsPiecewiseAffineOn`.
* `Papers.arxiv_2506_20188.uniformTriSplit`, `Papers.arxiv_2506_20188.barycentricTriSplit`,
  `Papers.arxiv_2506_20188.powellSabin12TriSplit`.
* `Papers.arxiv_2506_20188.p1IsoP2BasisGen`, `Papers.arxiv_2506_20188.p1IsoP2Space`,
  `Papers.arxiv_2506_20188.p1IsoP2TriangleElement`.
* `Papers.arxiv_2506_20188.barycentricSub6`, `Papers.arxiv_2506_20188.starMesh`,
  `Papers.arxiv_2506_20188.barycentricRefineStar`, `Papers.arxiv_2506_20188.dualStarCell`,
  `Papers.arxiv_2506_20188.dualStarEmbeddedCell`,
  `Papers.arxiv_2506_20188.barycentricDualP0Element`,
  `Papers.arxiv_2506_20188.barycentricDualP1Element`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement
open scoped Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. 2D Simplices, Barycentric Weights, and Triangle Subdivisions -/

section SubdivisionFramework

/-- Signed twice-area determinant of three points in `ℝ²`. -/
@[expose] def triDet2D (p₀ p₁ p₂ : Fin 2 → ℝ) : ℝ :=
  (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)

@[simp, grind =] theorem triDet2D_apply (p₀ p₁ p₂ : Fin 2 → ℝ) :
    triDet2D p₀ p₁ p₂ = (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) := rfl

/-- Construct an `Affine.Triangle ℝ (Fin 2 → ℝ)` from three non-collinear vertices in `ℝ²`. -/
@[expose] noncomputable def mkFin2Triangle (p₀ p₁ p₂ : Fin 2 → ℝ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    Affine.Triangle ℝ (Fin 2 → ℝ) where
  points i := match i with | 0 => p₀ | 1 => p₁ | 2 => p₂
  independent := by
    rw [affineIndependent_iff_of_fintype ℝ]
    intro w hw hsum i
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw p₀,
      Finset.weightedVSubOfPoint_apply] at hsum
    have h0 := congrFun hsum 0; have h1 := congrFun hsum 1
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, vsub_eq_sub,
      smul_eq_mul, Pi.zero_apply] at h0 h1
    rw [Fin.sum_univ_three] at hw h0 h1; dsimp at h0 h1
    have hw1 : w 1 = 0 := (mul_eq_zero.mp (by
      linear_combination (p₂ 1 - p₀ 1) * h0 - (p₂ 0 - p₀ 0) * h1)).resolve_right hdet
    have hw2 : w 2 = 0 := (mul_eq_zero.mp (by
      linear_combination (p₁ 0 - p₀ 0) * h1 - (p₁ 1 - p₀ 1) * h0)).resolve_right hdet
    fin_cases i
    · dsimp; linarith
    · exact hw1
    · exact hw2

@[simp] theorem mkFin2Triangle_points_zero (p₀ p₁ p₂ : Fin 2 → ℝ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    (mkFin2Triangle p₀ p₁ p₂ hdet).points 0 = p₀ := rfl

@[simp] theorem mkFin2Triangle_points_one (p₀ p₁ p₂ : Fin 2 → ℝ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    (mkFin2Triangle p₀ p₁ p₂ hdet).points 1 = p₁ := rfl

@[simp] theorem mkFin2Triangle_points_two (p₀ p₁ p₂ : Fin 2 → ℝ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    (mkFin2Triangle p₀ p₁ p₂ hdet).points 2 = p₂ := rfl

/-- Exact barycentric coordinates `(w₀, w₁, w₂)` of `x` with respect to `(p₀, p₁, p₂)` in `ℝ²`. -/
@[expose] noncomputable def baryWeights2D (p₀ p₁ p₂ x : Fin 2 → ℝ) : Fin 3 → ℝ
  | 0 => 1 - ((x 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (x 1 - p₀ 1) * (p₂ 0 - p₀ 0)) / triDet2D p₀ p₁ p₂ -
      ((p₁ 0 - p₀ 0) * (x 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (x 0 - p₀ 0)) / triDet2D p₀ p₁ p₂
  | 1 => ((x 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (x 1 - p₀ 1) * (p₂ 0 - p₀ 0)) / triDet2D p₀ p₁ p₂
  | 2 => ((p₁ 0 - p₀ 0) * (x 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (x 0 - p₀ 0)) / triDet2D p₀ p₁ p₂

/-- The three barycentric weights sum to `1`. -/
theorem sum_baryWeights2D (p₀ p₁ p₂ x : Fin 2 → ℝ) :
    ∑ i : Fin 3, baryWeights2D p₀ p₁ p₂ x i = 1 := by
  rw [Fin.sum_univ_three]; simp only [baryWeights2D]; ring

/-- Every `x : Fin 2 → ℝ` equals the affine combination of `(p₀, p₁, p₂)` with `baryWeights2D`. -/
theorem affineCombination_baryWeights2D {p₀ p₁ p₂ : Fin 2 → ℝ}
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0)
    (x : Fin 2 → ℝ) :
    Finset.univ.affineCombination ℝ (mkFin2Triangle p₀ p₁ p₂ hdet).points
      (baryWeights2D p₀ p₁ p₂ x) = x := by
  have hk : ∀ k : Fin 2,
      (Finset.univ.affineCombination ℝ (mkFin2Triangle p₀ p₁ p₂ hdet).points
        (baryWeights2D p₀ p₁ p₂ x)) k = x k := by
    intro k
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_baryWeights2D p₀ p₁ p₂ x)]
    have hdet' : triDet2D p₀ p₁ p₂ ≠ 0 := hdet
    fin_cases k
    · simp only [Fin.zero_eta, Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mkFin2Triangle_points_zero, mkFin2Triangle_points_one,
        mkFin2Triangle_points_two, baryWeights2D]
      field_simp [hdet']; rw [triDet2D_apply]; ring
    · simp only [Fin.mk_one, Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mkFin2Triangle_points_zero, mkFin2Triangle_points_one,
        mkFin2Triangle_points_two, baryWeights2D]
      field_simp [hdet']; rw [triDet2D_apply]; ring
  exact funext hk

private theorem forall_fin3_Icc_iff {w : Fin 3 → ℝ} (hsum : ∑ i : Fin 3, w i = 1) :
    (∀ i : Fin 3, w i ∈ Set.Icc 0 1) ↔ 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2 := by
  rw [Fin.sum_univ_three] at hsum
  simp only [Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true, Set.mem_Icc]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0.1, h1.1, h2.1⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩⟩

private theorem forall_fin3_Ioo_iff {w : Fin 3 → ℝ} (hsum : ∑ i : Fin 3, w i = 1) :
    (∀ i : Fin 3, w i ∈ Set.Ioo 0 1) ↔ 0 < w 0 ∧ 0 < w 1 ∧ 0 < w 2 := by
  rw [Fin.sum_univ_three] at hsum
  simp only [Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true, Set.mem_Ioo]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0.1, h1.1, h2.1⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩⟩

/-- Membership in `(mkFin2Triangle p₀ p₁ p₂ hdet).closedInterior` via barycentric weights. -/
theorem mem_mkFin2Triangle_closedInterior_iff {p₀ p₁ p₂ x : Fin 2 → ℝ}
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    x ∈ (mkFin2Triangle p₀ p₁ p₂ hdet).closedInterior ↔
      0 ≤ baryWeights2D p₀ p₁ p₂ x 0 ∧
        0 ≤ baryWeights2D p₀ p₁ p₂ x 1 ∧ 0 ≤ baryWeights2D p₀ p₁ p₂ x 2 := by
  conv_lhs => rw [← affineCombination_baryWeights2D hdet x]
  rw [(mkFin2Triangle p₀ p₁ p₂ hdet).affineCombination_mem_closedInterior_iff
    (sum_baryWeights2D p₀ p₁ p₂ x)]
  exact forall_fin3_Icc_iff (sum_baryWeights2D p₀ p₁ p₂ x)

/-- Membership in `(mkFin2Triangle p₀ p₁ p₂ hdet).interior` via barycentric weights. -/
theorem mem_mkFin2Triangle_interior_iff {p₀ p₁ p₂ x : Fin 2 → ℝ}
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    x ∈ (mkFin2Triangle p₀ p₁ p₂ hdet).interior ↔
      0 < baryWeights2D p₀ p₁ p₂ x 0 ∧
        0 < baryWeights2D p₀ p₁ p₂ x 1 ∧ 0 < baryWeights2D p₀ p₁ p₂ x 2 := by
  conv_lhs => rw [← affineCombination_baryWeights2D hdet x]
  rw [(mkFin2Triangle p₀ p₁ p₂ hdet).affineCombination_mem_interior_iff
    (sum_baryWeights2D p₀ p₁ p₂ x)]
  exact forall_fin3_Ioo_iff (sum_baryWeights2D p₀ p₁ p₂ x)

/-- Any `Affine.Triangle ℝ (Fin 2 → ℝ)` has nonzero vertex determinant. -/
theorem det_triangle_points_ne_zero (T : Affine.Triangle ℝ (Fin 2 → ℝ)) :
    triDet2D (T.points 0) (T.points 1) (T.points 2) ≠ 0 := by
  intro h0; rw [triDet2D_apply] at h0
  let u0 := T.points 1 0 - T.points 0 0; let u1 := T.points 1 1 - T.points 0 1
  let v0 := T.points 2 0 - T.points 0 0; let v1 := T.points 2 1 - T.points 0 1
  have hdep : ∀ a b : ℝ, a * u0 + b * v0 = 0 → a * u1 + b * v1 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab0 hab1
    have hind := (affineIndependent_iff_of_fintype ℝ T.points).mp T.independent ![-a - b, a, b]
    have hw : ∑ i : Fin 3, (![-a - b, a, b] : Fin 3 → ℝ) i = 0 := by
      rw [Fin.sum_univ_three]; simp; ring
    have hsum : Finset.univ.weightedVSub T.points (![-a - b, a, b] : Fin 3 → ℝ) = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (T.points 0),
        Finset.weightedVSubOfPoint_apply]
      ext k; fin_cases k
      · simpa [Fin.sum_univ_three, u0, v0] using hab0
      · simpa [Fin.sum_univ_three, u1, v1] using hab1
    exact ⟨by simpa using hind hw hsum 1, by simpa using hind hw hsum 2⟩
  have h1 := hdep (-v1) u1 (by linear_combination -h0) (by ring)
  have h2 := hdep v0 (-u0) (by ring) (by linear_combination -h0)
  have hp10 : T.points 1 = T.points 0 := by
    ext k; fin_cases k <;> simp <;> linarith [h1.2, h2.2]
  exact absurd (T.independent.injective hp10) (by decide)

/-- Barycentric weights of `x : Fin 2 → ℝ` with respect to an arbitrary `Affine.Triangle`. -/
@[expose] noncomputable def triWeights (T : Affine.Triangle ℝ (Fin 2 → ℝ))
    (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  baryWeights2D (T.points 0) (T.points 1) (T.points 2) x

@[simp, grind =] theorem triWeights_apply (T : Affine.Triangle ℝ (Fin 2 → ℝ))
    (x : Fin 2 → ℝ) (i : Fin 3) :
    triWeights T x i = baryWeights2D (T.points 0) (T.points 1) (T.points 2) x i := rfl

theorem sum_triWeights (T : Affine.Triangle ℝ (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    ∑ i : Fin 3, triWeights T x i = 1 := sum_baryWeights2D _ _ _ x

private theorem eq_mkFin2Triangle (T : Affine.Triangle ℝ (Fin 2 → ℝ)) :
    T = mkFin2Triangle (T.points 0) (T.points 1) (T.points 2)
      (det_triangle_points_ne_zero T) := by ext i; fin_cases i <;> rfl

theorem affineCombination_triWeights (T : Affine.Triangle ℝ (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    Finset.univ.affineCombination ℝ T.points (triWeights T x) = x := by
  conv_lhs => rw [eq_mkFin2Triangle T]
  exact affineCombination_baryWeights2D (det_triangle_points_ne_zero T) x

theorem mem_closedInterior_iff_triWeights (T : Affine.Triangle ℝ (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    x ∈ T.closedInterior ↔
      0 ≤ triWeights T x 0 ∧ 0 ≤ triWeights T x 1 ∧ 0 ≤ triWeights T x 2 := by
  conv_lhs => rw [eq_mkFin2Triangle T]
  exact mem_mkFin2Triangle_closedInterior_iff (det_triangle_points_ne_zero T)

theorem mem_interior_iff_triWeights (T : Affine.Triangle ℝ (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    x ∈ T.interior ↔
      0 < triWeights T x 0 ∧ 0 < triWeights T x 1 ∧ 0 < triWeights T x 2 := by
  conv_lhs => rw [eq_mkFin2Triangle T]
  exact mem_mkFin2Triangle_interior_iff (det_triangle_points_ne_zero T)

/-- An indexed family of `n` triangles in `ℝ²`. -/
abbrev TriSplit (n : ℕ) := Fin n → Affine.Triangle ℝ (Fin 2 → ℝ)

/-- `S : TriSplit n` subdivides `K ⊆ ℝ²` if closed sub-triangles cover `K` with disjoint
interiors. -/
@[expose] def IsTriangleSubdivision {n : ℕ} (K : Set (Fin 2 → ℝ)) (S : TriSplit n) : Prop :=
  (⋃ k, (S k).closedInterior) = K ∧ Pairwise fun i j ↦ Disjoint (S i).interior (S j).interior

/-- Refining each triangle `S q` by `R q : TriSplit k` yields a `TriSplit (m * k)`. -/
@[expose] def refineTriSplit {m k : ℕ} (_S : TriSplit m) (R : Fin m → TriSplit k) :
    TriSplit (m * k) :=
  fun idx ↦ R (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

@[simp, grind =] theorem refineTriSplit_apply {m k : ℕ} (S : TriSplit m)
    (R : Fin m → TriSplit k) (q : Fin m) (r : Fin k) :
    refineTriSplit S R (finProdFinEquiv (q, r)) = R q r := by simp [refineTriSplit]

/-- Refinement preserves `IsTriangleSubdivision` when sub-triangle interiors stay inside coarse
interiors. -/
theorem isTriangleSubdivision_refineTriSplit {m k : ℕ} {K : Set (Fin 2 → ℝ)} {S : TriSplit m}
    (hS : IsTriangleSubdivision K S) (R : Fin m → TriSplit k)
    (hR : ∀ q, IsTriangleSubdivision (S q).closedInterior (R q))
    (hR_int : ∀ q r, (R q r).interior ⊆ (S q).interior) :
    IsTriangleSubdivision K (refineTriSplit S R) := by
  refine ⟨?_, ?_⟩
  · ext x; simp only [Set.mem_iUnion, refineTriSplit]
    constructor
    · rintro ⟨idx, hx⟩; rw [← hS.1, Set.mem_iUnion]
      refine ⟨(finProdFinEquiv.symm idx).1, ?_⟩
      rw [← (hR _).1, Set.mem_iUnion]; exact ⟨(finProdFinEquiv.symm idx).2, hx⟩
    · intro hx; rw [← hS.1, Set.mem_iUnion] at hx; rcases hx with ⟨q, hxq⟩
      rw [← (hR q).1, Set.mem_iUnion] at hxq; rcases hxq with ⟨r, hxr⟩
      exact ⟨finProdFinEquiv (q, r), by simpa using hxr⟩
  · intro i j hij
    rcases eq_or_ne (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 with hq | hq
    · have hr : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 :=
        fun hr ↦ hij (finProdFinEquiv.symm.injective (Prod.ext hq hr))
      simpa only [refineTriSplit, hq] using (hR (finProdFinEquiv.symm i).1).2 hr
    · exact (hS.2 hq).mono (hR_int _ _) (hR_int _ _)

/-- A scalar function on `ℝ²` is affine on `s` if it equals `x ↦ c + a * x 0 + b * x 1` on `s`. -/
@[expose] def IsAffineOn2D (s : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∃ c a b : ℝ, ∀ x ∈ s, f x = c + a * x 0 + b * x 1

/-- A scalar function on `ℝ²` is piecewise affine on `S : TriSplit n` if it is affine on each
closed sub-triangle. -/
@[expose] def IsPiecewiseAffineOn {n : ℕ} (S : TriSplit n) (f : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ k : Fin n, IsAffineOn2D (S k).closedInterior f

private theorem isPiecewiseAffineOn_span {n : ℕ} {S : TriSplit n} {G : Set ((Fin 2 → ℝ) → ℝ)}
    (hG : ∀ g ∈ G, IsPiecewiseAffineOn S g) {f : (Fin 2 → ℝ) → ℝ}
    (hf : f ∈ Submodule.span ℝ G) : IsPiecewiseAffineOn S f := by
  refine Submodule.span_induction hG (fun _ ↦ ⟨0, 0, 0, fun _ _ ↦ by simp⟩) ?_ ?_ hf
  · intro u v _ _ hu hv k; rcases hu k with ⟨c₁, a₁, b₁, h₁⟩; rcases hv k with ⟨c₂, a₂, b₂, h₂⟩
    exact ⟨c₁ + c₂, a₁ + a₂, b₁ + b₂, fun x hx ↦ by
      simp only [Pi.add_apply, h₁ x hx, h₂ x hx]; ring⟩
  · intro r u _ hu k; rcases hu k with ⟨c, a, b, h⟩
    exact ⟨r * c, r * a, r * b, fun x hx ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, h x hx]; ring⟩

end SubdivisionFramework

/-! ### 2. Macroelement Sub-Cell Splits of `refTriangle` (`fig:subcells`) -/

section MacroSplits

/-- Uniform 4-triangle split of `refTriangle` (`fig:subcells`, left). -/
noncomputable def uniformTriSplit : TriSplit 4
  | 0 => mkFin2Triangle ![0, 0] ![1 / 2, 0] ![0, 1 / 2] (by norm_num)
  | 1 => mkFin2Triangle ![1, 0] ![1 / 2, 1 / 2] ![1 / 2, 0] (by norm_num)
  | 2 => mkFin2Triangle ![0, 1] ![0, 1 / 2] ![1 / 2, 1 / 2] (by norm_num)
  | 3 => mkFin2Triangle ![1 / 2, 1 / 2] ![0, 1 / 2] ![1 / 2, 0] (by norm_num)

private theorem uniformTriSplit_closedInterior_iff (k : Fin 4) (x : Fin 2 → ℝ) :
    x ∈ (uniformTriSplit k).closedInterior ↔ match k with
      | 0 => 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 / 2
      | 1 => 1 / 2 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1
      | 2 => 0 ≤ x 0 ∧ 1 / 2 ≤ x 1 ∧ x 0 + x 1 ≤ 1
      | 3 => x 0 ≤ 1 / 2 ∧ x 1 ≤ 1 / 2 ∧ 1 / 2 ≤ x 0 + x 1 := by
  fin_cases k
  all_goals
    simp only [uniformTriSplit, mem_mkFin2Triangle_closedInterior_iff, baryWeights2D, triDet2D,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- `uniformTriSplit` is a valid triangle subdivision of `refTriangle`. -/
theorem isTriangleSubdivision_uniformTriSplit :
    IsTriangleSubdivision refTriangle uniformTriSplit := by
  refine ⟨?_, ?_⟩
  · ext x; simp only [Set.mem_iUnion, uniformTriSplit_closedInterior_iff, mem_refTriangle_iff]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k <;> dsimp at hk <;> exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hx0, hx1, hsum⟩
      by_cases h0 : x 0 + x 1 ≤ 1 / 2
      · exact ⟨0, hx0, hx1, h0⟩
      · by_cases h1 : 1 / 2 ≤ x 0
        · exact ⟨1, h1, hx1, hsum⟩
        · by_cases h2 : 1 / 2 ≤ x 1
          · exact ⟨2, hx0, h2, hsum⟩
          · exact ⟨3, by linarith, by linarith, by linarith⟩
  · intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    all_goals
      simp only [uniformTriSplit, mem_mkFin2Triangle_interior_iff, baryWeights2D, triDet2D,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hxi hxj
      norm_num at hxi hxj; linarith

/-- Barycentric 3-triangle split of `refTriangle` (`fig:subcells`, center). -/
noncomputable def barycentricTriSplit : TriSplit 3
  | 0 => mkFin2Triangle ![1 / 3, 1 / 3] ![1, 0] ![0, 1] (by norm_num)
  | 1 => mkFin2Triangle ![0, 0] ![1 / 3, 1 / 3] ![0, 1] (by norm_num)
  | 2 => mkFin2Triangle ![0, 0] ![1, 0] ![1 / 3, 1 / 3] (by norm_num)

private theorem barycentricTriSplit_closedInterior_iff (k : Fin 3) (x : Fin 2 → ℝ) :
    x ∈ (barycentricTriSplit k).closedInterior ↔ match k with
      | 0 => x 0 + x 1 ≤ 1 ∧ 1 - x 0 - x 1 ≤ x 0 ∧ 1 - x 0 - x 1 ≤ x 1
      | 1 => 0 ≤ x 0 ∧ x 0 ≤ 1 - x 0 - x 1 ∧ x 0 ≤ x 1
      | 2 => 0 ≤ x 1 ∧ x 1 ≤ 1 - x 0 - x 1 ∧ x 1 ≤ x 0 := by
  fin_cases k
  all_goals
    simp only [barycentricTriSplit, mem_mkFin2Triangle_closedInterior_iff, baryWeights2D,
      triDet2D, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- `barycentricTriSplit` is a valid triangle subdivision of `refTriangle`. -/
theorem isTriangleSubdivision_barycentricTriSplit :
    IsTriangleSubdivision refTriangle barycentricTriSplit := by
  refine ⟨?_, ?_⟩
  · ext x; simp only [Set.mem_iUnion, barycentricTriSplit_closedInterior_iff, mem_refTriangle_iff]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k <;> dsimp at hk <;> exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hx0, hx1, hsum⟩
      rcases le_total (1 - x 0 - x 1) (x 0) with h01 | h10
      · rcases le_total (1 - x 0 - x 1) (x 1) with h02 | h20
        · exact ⟨0, hsum, h01, h02⟩
        · exact ⟨2, hx1, h20, h20.trans h01⟩
      · rcases le_total (x 0) (x 1) with h12 | h21
        · exact ⟨1, hx0, h10, h12⟩
        · exact ⟨2, hx1, h21.trans h10, h21⟩
  · intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    all_goals
      simp only [barycentricTriSplit, mem_mkFin2Triangle_interior_iff, baryWeights2D, triDet2D,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hxi hxj
      norm_num at hxi hxj; linarith

/-- Powell–Sabin 12-triangle split of `refTriangle` (`fig:subcells`, right). -/
noncomputable def powellSabin12TriSplit : TriSplit 12
  | 0 => mkFin2Triangle ![0, 0] ![1 / 2, 0] ![1 / 4, 1 / 4] (by norm_num)
  | 1 => mkFin2Triangle ![0, 0] ![0, 1 / 2] ![1 / 4, 1 / 4] (by norm_num)
  | 2 => mkFin2Triangle ![1 / 3, 1 / 3] ![1 / 2, 0] ![1 / 4, 1 / 4] (by norm_num)
  | 3 => mkFin2Triangle ![1 / 3, 1 / 3] ![0, 1 / 2] ![1 / 4, 1 / 4] (by norm_num)
  | 4 => mkFin2Triangle ![1, 0] ![1 / 2, 0] ![1 / 2, 1 / 4] (by norm_num)
  | 5 => mkFin2Triangle ![1, 0] ![1 / 2, 1 / 2] ![1 / 2, 1 / 4] (by norm_num)
  | 6 => mkFin2Triangle ![1 / 3, 1 / 3] ![1 / 2, 0] ![1 / 2, 1 / 4] (by norm_num)
  | 7 => mkFin2Triangle ![1 / 3, 1 / 3] ![1 / 2, 1 / 2] ![1 / 2, 1 / 4] (by norm_num)
  | 8 => mkFin2Triangle ![0, 1] ![0, 1 / 2] ![1 / 4, 1 / 2] (by norm_num)
  | 9 => mkFin2Triangle ![0, 1] ![1 / 2, 1 / 2] ![1 / 4, 1 / 2] (by norm_num)
  | 10 => mkFin2Triangle ![1 / 3, 1 / 3] ![0, 1 / 2] ![1 / 4, 1 / 2] (by norm_num)
  | 11 => mkFin2Triangle ![1 / 3, 1 / 3] ![1 / 2, 1 / 2] ![1 / 4, 1 / 2] (by norm_num)

private def refBary (x : Fin 2 → ℝ) : Fin 3 → ℝ
  | 0 => 1 - x 0 - x 1 | 1 => x 0 | 2 => x 1

private def ps12Perm : Fin 12 → Fin 3 × Fin 3 × Fin 3
  | 0 | 2 => (2, 1, 0) | 1 | 3 => (1, 2, 0) | 4 | 6 => (2, 0, 1)
  | 5 | 7 => (0, 2, 1) | 8 | 10 => (1, 0, 2) | 9 | 11 => (0, 1, 2)

private def ps12Outer : Fin 12 → Bool
  | 0 | 1 | 4 | 5 | 8 | 9 => true | _ => false

private theorem ps12_closedInterior_iff (k : Fin 12) (x : Fin 2 → ℝ) :
    x ∈ (powellSabin12TriSplit k).closedInterior ↔
      0 ≤ refBary x (ps12Perm k).1 ∧ refBary x (ps12Perm k).1 ≤ refBary x (ps12Perm k).2.1 ∧
        if ps12Outer k then 1 / 2 ≤ refBary x (ps12Perm k).2.2
        else refBary x (ps12Perm k).2.1 ≤ refBary x (ps12Perm k).2.2 ∧
          refBary x (ps12Perm k).2.2 ≤ 1 / 2 := by
  fin_cases k
  all_goals
    simp only [powellSabin12TriSplit, mem_mkFin2Triangle_closedInterior_iff, baryWeights2D,
      triDet2D, ps12Perm, ps12Outer, refBary, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    constructor <;> intro h
    · first | exact ⟨by linarith, by linarith, by linarith⟩
            | exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩

private theorem ps12_interior_iff (k : Fin 12) (x : Fin 2 → ℝ) :
    x ∈ (powellSabin12TriSplit k).interior ↔
      0 < refBary x (ps12Perm k).1 ∧ refBary x (ps12Perm k).1 < refBary x (ps12Perm k).2.1 ∧
        if ps12Outer k then 1 / 2 < refBary x (ps12Perm k).2.2
        else refBary x (ps12Perm k).2.1 < refBary x (ps12Perm k).2.2 ∧
          refBary x (ps12Perm k).2.2 < 1 / 2 := by
  fin_cases k
  all_goals
    simp only [powellSabin12TriSplit, mem_mkFin2Triangle_interior_iff, baryWeights2D,
      triDet2D, ps12Perm, ps12Outer, refBary, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    constructor <;> intro h
    · first | exact ⟨by linarith, by linarith, by linarith⟩
            | exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩

private theorem ps12_sum_bary (k : Fin 12) (x : Fin 2 → ℝ) :
    refBary x (ps12Perm k).1 + refBary x (ps12Perm k).2.1 + refBary x (ps12Perm k).2.2 = 1 := by
  fin_cases k <;> simp [ps12Perm, refBary] <;> ring

private theorem ps12_perm_strict_unique {i j : Fin 12} {x : Fin 2 → ℝ}
    (hi : refBary x (ps12Perm i).1 < refBary x (ps12Perm i).2.1 ∧
      refBary x (ps12Perm i).2.1 < refBary x (ps12Perm i).2.2)
    (hj : refBary x (ps12Perm j).1 < refBary x (ps12Perm j).2.1 ∧
      refBary x (ps12Perm j).2.1 < refBary x (ps12Perm j).2.2) :
    ps12Perm i = ps12Perm j := by
  have hmax : ∀ k : Fin 12, refBary x (ps12Perm k).1 < refBary x (ps12Perm k).2.2 →
      refBary x (ps12Perm k).2.1 < refBary x (ps12Perm k).2.2 →
      ∀ m : Fin 3, m ≠ (ps12Perm k).2.2 → refBary x m < refBary x (ps12Perm k).2.2 := by
    intro k h1 h2 m hm; fin_cases k <;> fin_cases m <;> simp_all [ps12Perm]
  have hmin : ∀ k : Fin 12, refBary x (ps12Perm k).1 < refBary x (ps12Perm k).2.1 →
      refBary x (ps12Perm k).1 < refBary x (ps12Perm k).2.2 →
      ∀ m : Fin 3, m ≠ (ps12Perm k).1 → refBary x (ps12Perm k).1 < refBary x m := by
    intro k h1 h2 m hm; fin_cases k <;> fin_cases m <;> simp_all [ps12Perm]
  have h2 : (ps12Perm i).2.2 = (ps12Perm j).2.2 := by
    by_contra h; exact lt_asymm (hmax i (hi.1.trans hi.2) hi.2 _ (Ne.symm h))
      (hmax j (hj.1.trans hj.2) hj.2 _ h)
  have h0 : (ps12Perm i).1 = (ps12Perm j).1 := by
    by_contra h; exact lt_asymm (hmin i hi.1 (hi.1.trans hi.2) _ (Ne.symm h))
      (hmin j hj.1 (hj.1.trans hj.2) _ h)
  have hsum : ∀ k : Fin 12, (ps12Perm k).1.1 + (ps12Perm k).2.1.1 + (ps12Perm k).2.2.1 = 3 := by
    intro k; fin_cases k <;> decide
  have h1 : (ps12Perm i).2.1 = (ps12Perm j).2.1 := by
    have si := hsum i; have sj := hsum j; rw [h0, h2] at si; ext; omega
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- `powellSabin12TriSplit` is a valid triangle subdivision of `refTriangle`. -/
theorem isTriangleSubdivision_powellSabin12TriSplit :
    IsTriangleSubdivision refTriangle powellSabin12TriSplit := by
  refine ⟨?_, ?_⟩
  · ext x; simp only [Set.mem_iUnion, ps12_closedInterior_iff, mem_refTriangle_iff]
    constructor
    · rintro ⟨k, hk⟩; have hsum := ps12_sum_bary k x
      fin_cases k <;> dsimp [ps12Perm, ps12Outer, refBary] at hk hsum ⊢ <;>
        exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hx0, hx1, hsum⟩
      let w0 := 1 - x 0 - x 1
      have pick : ∀ (ko ki : Fin 12), ps12Outer ko = true → ps12Outer ki = false →
          ps12Perm ki = ps12Perm ko → 0 ≤ refBary x (ps12Perm ko).1 →
          refBary x (ps12Perm ko).1 ≤ refBary x (ps12Perm ko).2.1 →
          refBary x (ps12Perm ko).2.1 ≤ refBary x (ps12Perm ko).2.2 →
          ∃ k : Fin 12, 0 ≤ refBary x (ps12Perm k).1 ∧
            refBary x (ps12Perm k).1 ≤ refBary x (ps12Perm k).2.1 ∧
            if ps12Outer k then 1 / 2 ≤ refBary x (ps12Perm k).2.2
            else refBary x (ps12Perm k).2.1 ≤ refBary x (ps12Perm k).2.2 ∧
              refBary x (ps12Perm k).2.2 ≤ 1 / 2 := by
        intro ko ki ho hi hp h1 h2 h3
        rcases le_total (1 / 2) (refBary x (ps12Perm ko).2.2) with hge | hle
        · exact ⟨ko, h1, h2, by norm_num [ho, hge]⟩
        · exact ⟨ki, by rw [hp]; exact h1, by rw [hp]; exact h2,
            by norm_num [hi, hp]; exact ⟨h3, hle⟩⟩
      rcases le_total w0 (x 0) with h01 | h10
      · rcases le_total (x 0) (x 1) with h12 | h21
        · exact pick 9 11 rfl rfl rfl (by dsimp [ps12Perm, refBary, w0] at *; linarith) h01 h12
        · rcases le_total w0 (x 1) with h02 | h20
          · exact pick 5 7 rfl rfl rfl (by dsimp [ps12Perm, refBary, w0] at *; linarith) h02 h21
          · exact pick 4 6 rfl rfl rfl hx1 h20 h01
      · rcases le_total w0 (x 1) with h02 | h20
        · exact pick 8 10 rfl rfl rfl hx0 h10 h02
        · rcases le_total (x 0) (x 1) with h12 | h21
          · exact pick 1 3 rfl rfl rfl hx0 h12 h20
          · exact pick 0 2 rfl rfl rfl hx1 h21 h10
  · intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
    rw [ps12_interior_iff] at hxi hxj
    have hchain : ∀ k : Fin 12,
        (0 < refBary x (ps12Perm k).1 ∧ refBary x (ps12Perm k).1 < refBary x (ps12Perm k).2.1 ∧
          if ps12Outer k then 1 / 2 < refBary x (ps12Perm k).2.2
          else refBary x (ps12Perm k).2.1 < refBary x (ps12Perm k).2.2 ∧
            refBary x (ps12Perm k).2.2 < 1 / 2) →
        refBary x (ps12Perm k).1 < refBary x (ps12Perm k).2.1 ∧
          refBary x (ps12Perm k).2.1 < refBary x (ps12Perm k).2.2 := by
      intro k ⟨h1, h2, h3⟩; have hsum := ps12_sum_bary k x
      split_ifs at h3 with ho
      · exact ⟨h2, by linarith⟩
      · exact ⟨h2, h3.1⟩
    have hp := ps12_perm_strict_unique (hchain i hxi) (hchain j hxj)
    have ho : ps12Outer i = ps12Outer j := by
      rcases hxi with ⟨_, _, hi3⟩; rcases hxj with ⟨_, _, hj3⟩
      rcases hi_o : ps12Outer i with _ | _ <;> rcases hj_o : ps12Outer j with _ | _
      · rfl
      · simp only [hi_o, hj_o, Bool.false_eq_true, ↓reduceIte] at hi3 hj3
        rw [hp] at hi3; linarith
      · simp only [hi_o, hj_o, Bool.false_eq_true, ↓reduceIte] at hi3 hj3
        rw [hp] at hi3; linarith
      · rfl
    exact hij ((by decide : ∀ a b : Fin 12, ps12Perm a = ps12Perm b →
      ps12Outer a = ps12Outer b → a = b) i j hp ho)

end MacroSplits

/-! ### 3. The `P1-iso-P2` Macroelement on `triangleCell` -/

section P1IsoP2

/-- The six Lagrange nodes of `P1-iso-P2` on `triangleCell`: 3 vertices and 3 edge midpoints. -/
noncomputable def p1IsoP2Nodes : Fin 6 → (Fin 2 → ℝ)
  | 0 => ![0, 0] | 1 => ![1, 0] | 2 => ![0, 1]
  | 3 => ![1 / 2, 1 / 2] | 4 => ![0, 1 / 2] | 5 => ![1 / 2, 0]

/-- The six continuous piecewise-linear hat generators of `P1-iso-P2` on `uniformTriSplit`. -/
def p1IsoP2BasisGen : Fin 6 → (Fin 2 → ℝ) → ℝ
  | 0 => fun x ↦ max 0 (1 - 2 * x 0 - 2 * x 1)
  | 1 => fun x ↦ max 0 (2 * x 0 - 1)
  | 2 => fun x ↦ max 0 (2 * x 1 - 1)
  | 3 => fun x ↦ max 0 (min (2 * x 0) (min (2 * x 1) (2 * x 0 + 2 * x 1 - 1)))
  | 4 => fun x ↦ max 0 (min (2 * (1 - x 0 - x 1)) (min (2 * x 1) (1 - 2 * x 0)))
  | 5 => fun x ↦ max 0 (min (2 * (1 - x 0 - x 1)) (min (2 * x 0) (1 - 2 * x 1)))

/-- Every `P1-iso-P2` hat basis generator is continuous on `ℝ²`. -/
theorem continuous_p1IsoP2BasisGen (j : Fin 6) : Continuous (p1IsoP2BasisGen j) := by
  have hx0 : Continuous (fun x : Fin 2 → ℝ ↦ x 0) := continuous_apply 0
  have hx1 : Continuous (fun x : Fin 2 → ℝ ↦ x 1) := continuous_apply 1
  fin_cases j <;> dsimp [p1IsoP2BasisGen] <;> fun_prop

/-- Nodal Kronecker delta property `p1IsoP2BasisGen j (p1IsoP2Nodes i) = δ_{ij}`. -/
theorem p1IsoP2BasisGen_eval (i j : Fin 6) :
    p1IsoP2BasisGen j (p1IsoP2Nodes i) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [p1IsoP2BasisGen, p1IsoP2Nodes] <;> norm_num

private lemma max_min3_r {a b c : ℝ} (h1 : c ≤ a) (h2 : c ≤ b) (h3 : 0 ≤ c) :
    max 0 (min a (min b c)) = c := by rw [min_eq_right h2, min_eq_right h1, max_eq_right h3]

private lemma max_min3_m {a b c : ℝ} (h1 : b ≤ c) (h2 : b ≤ a) (h3 : 0 ≤ b) :
    max 0 (min a (min b c)) = b := by rw [min_eq_left h1, min_eq_right h2, max_eq_right h3]

private lemma max_min3_l {a b c : ℝ} (h1 : a ≤ b) (h2 : a ≤ c) (h3 : 0 ≤ a) :
    max 0 (min a (min b c)) = a := by rw [min_eq_left (le_min h1 h2), max_eq_right h3]

private lemma max_min3_z {a b c : ℝ} (h1 : c ≤ b) (h2 : c ≤ a) (h3 : c ≤ 0) :
    max 0 (min a (min b c)) = 0 := by rw [min_eq_right h1, min_eq_right h2, max_eq_left h3]

/-- Every `P1-iso-P2` hat basis generator is affine on each sub-triangle of `uniformTriSplit`. -/
theorem isPiecewiseAffineOn_p1IsoP2BasisGen (j : Fin 6) :
    IsPiecewiseAffineOn uniformTriSplit (p1IsoP2BasisGen j) := by
  intro k; simp only [IsAffineOn2D, uniformTriSplit_closedInterior_iff]
  fin_cases j <;> fin_cases k <;> dsimp [p1IsoP2BasisGen]
  · exact ⟨1, -2, -2, fun x hx ↦ by rw [max_eq_right (by linarith)]; ring⟩
  · exact ⟨0, 0, 0, fun x hx ↦ by rw [max_eq_left (by linarith)]; ring⟩
  · exact ⟨0, 0, 0, fun x hx ↦ by rw [max_eq_left (by linarith)]; ring⟩
  · exact ⟨0, 0, 0, fun x hx ↦ by rw [max_eq_left (by linarith)]; ring⟩
  · exact ⟨0, 0, 0, fun x hx ↦ by rw [max_eq_left (by linarith)]; ring⟩
  · exact ⟨-1, 2, 0, fun x hx ↦ by rw [max_eq_right (by linarith)]; ring⟩
  · exact ⟨0, 0, 0, fun x hx ↦ by rw [max_eq_left (by linarith)]; ring⟩
  · exact ⟨0, 0, 0, fun x hx ↦ by rw [max_eq_left (by linarith)]; ring⟩
  · exact ⟨0, 0, 0, fun x hx ↦ by rw [max_eq_left (by linarith)]; ring⟩
  · exact ⟨0, 0, 0, fun x hx ↦ by rw [max_eq_left (by linarith)]; ring⟩
  · exact ⟨-1, 0, 2, fun x hx ↦ by rw [max_eq_right (by linarith)]; ring⟩
  · exact ⟨0, 0, 0, fun x hx ↦ by rw [max_eq_left (by linarith)]; ring⟩
  · exact ⟨0, 0, 0, fun x hx ↦ by rw [max_min3_z (by linarith) (by linarith) (by linarith)]; ring⟩
  · exact ⟨0, 0, 2, fun x hx ↦ by rw [max_min3_m (by linarith) (by linarith) (by linarith)]; ring⟩
  · exact ⟨0, 2, 0, fun x hx ↦ by rw [max_min3_l (by linarith) (by linarith) (by linarith)]; ring⟩
  · exact ⟨-1, 2, 2, fun x hx ↦ by
      rw [max_min3_r (by linarith) (by linarith) (by linarith)]; ring⟩
  · exact ⟨0, 0, 2, fun x hx ↦ by rw [max_min3_m (by linarith) (by linarith) (by linarith)]; ring⟩
  · exact ⟨0, 0, 0, fun x hx ↦ by rw [max_min3_z (by linarith) (by linarith) (by linarith)]; ring⟩
  · exact ⟨2, -2, -2, fun x hx ↦ by
      rw [max_min3_l (by linarith) (by linarith) (by linarith)]; ring⟩
  · exact ⟨1, -2, 0, fun x hx ↦ by
      rw [max_min3_r (by linarith) (by linarith) (by linarith)]; ring⟩
  · exact ⟨0, 2, 0, fun x hx ↦ by rw [max_min3_m (by linarith) (by linarith) (by linarith)]; ring⟩
  · exact ⟨2, -2, -2, fun x hx ↦ by
      rw [max_min3_l (by linarith) (by linarith) (by linarith)]; ring⟩
  · exact ⟨0, 0, 0, fun x hx ↦ by rw [max_min3_z (by linarith) (by linarith) (by linarith)]; ring⟩
  · exact ⟨1, 0, -2, fun x hx ↦ by
      rw [max_min3_r (by linarith) (by linarith) (by linarith)]; ring⟩

/-- The 6-dimensional `P1-iso-P2` macroelement function space on `triangleCell`. -/
@[expose] def p1IsoP2Space : Submodule ℝ ((Fin 2 → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range p1IsoP2BasisGen)

theorem p1IsoP2Space_def :
    p1IsoP2Space = Submodule.span ℝ (Set.range p1IsoP2BasisGen) := rfl

/-- Every function in `p1IsoP2Space` is continuous on `ℝ²`. -/
theorem continuous_of_mem_p1IsoP2Space {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ p1IsoP2Space) :
    Continuous f := by
  refine Submodule.span_induction ?_ continuous_zero (fun _ _ _ _ h1 h2 ↦ h1.add h2)
    (fun c _ _ h ↦ continuous_const.mul h) hf
  rintro _ ⟨j, rfl⟩; exact continuous_p1IsoP2BasisGen j

/-- Every function in `p1IsoP2Space` is piecewise affine on `uniformTriSplit`. -/
theorem isPiecewiseAffineOn_of_mem_p1IsoP2Space {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ p1IsoP2Space) :
    IsPiecewiseAffineOn uniformTriSplit f :=
  isPiecewiseAffineOn_span
    (by rintro _ ⟨j, rfl⟩; exact isPiecewiseAffineOn_p1IsoP2BasisGen j) hf

/-- Nodal evaluation at `nodes` is bijective on `Submodule.span ℝ (Set.range gen)` whenever `gen`
satisfies Kronecker delta duality `gen j (nodes i) = δ_{ij}`. -/
theorem bijective_nodal_eval_span {n : ℕ} {X : Type*} (nodes : Fin n → X)
    (gen : Fin n → X → ℝ) (hdelta : ∀ i j : Fin n, gen j (nodes i) = if i = j then 1 else 0) :
    Function.Bijective
      (fun (p : Submodule.span ℝ (Set.range gen)) (i : Fin n) ↦ p.1 (nodes i)) := by
  have hexp : ∀ f ∈ Submodule.span ℝ (Set.range gen),
      f = ∑ j : Fin n, f (nodes j) • gen j := by
    intro f hf
    refine Submodule.span_induction ?_ (by ext x; simp) ?_ ?_ hf
    · rintro _ ⟨k, rfl⟩; ext x; rw [Finset.sum_apply]; simp [Pi.smul_apply, smul_eq_mul, hdelta]
    · intro _ _ _ _ h1 h2; ext x; conv_lhs => rw [Pi.add_apply, h1, h2]
      simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib]
    · intro c _ _ hg; ext x; conv_lhs => rw [Pi.smul_apply, hg]
      simp [Finset.sum_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  refine ⟨fun p q hpq ↦ Subtype.ext ?_, fun v ↦ ?_⟩
  · rw [hexp p.1 p.2, hexp q.1 q.2]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show p.1 (nodes j) = q.1 (nodes j) from congrFun hpq j]
  · refine ⟨⟨∑ j : Fin n, v j • gen j,
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩,
      funext fun i ↦ ?_⟩
    change (∑ j : Fin n, v j • gen j) (nodes i) = v i
    rw [Finset.sum_apply]; simp [Pi.smul_apply, smul_eq_mul, hdelta]

/-- The 6-DOF `P1-iso-P2` macroelement on `triangleCell`. -/
@[expose] noncomputable def p1IsoP2TriangleElement : CiarletElement 2 ℝ where
  cell := triangleCell
  space := p1IsoP2Space
  dual :=
    { dim := 6
      dofs := fun i ↦
        { toFun := fun p ↦ p.1 (p1IsoP2Nodes i)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      evalBijective := bijective_nodal_eval_span p1IsoP2Nodes p1IsoP2BasisGen p1IsoP2BasisGen_eval
      entityOf := ![.v0, .v1, .v2, .e0, .e1, .e2]
      dof_local := fun i _ _ heq ↦ by
        fin_cases i
        · exact heq ⟨rfl, rfl⟩
        · exact heq ⟨rfl, rfl⟩
        · exact heq ⟨rfl, rfl⟩
        · exact heq (by
            refine mem_triangleEntitySet_e0.mpr ⟨?_, ?_, ?_⟩ <;>
              simp [p1IsoP2Nodes]; norm_num)
        · exact heq (by
            refine mem_triangleEntitySet_e1.mpr ⟨?_, ?_, ?_⟩ <;>
              simp [p1IsoP2Nodes]; norm_num)
        · exact heq (by
            refine mem_triangleEntitySet_e2.mpr ⟨?_, ?_, ?_⟩ <;>
              simp [p1IsoP2Nodes]; norm_num) }

/-- `p1IsoP2Space` has dimension `6`. -/
theorem finrank_p1IsoP2Space : Module.finrank ℝ p1IsoP2Space = 6 :=
  p1IsoP2TriangleElement.dual.finrank_space

/-- The nodal basis functions of `p1IsoP2TriangleElement` coincide with `p1IsoP2BasisGen`. -/
theorem p1IsoP2TriangleElement_basisFun (j : Fin 6) :
    (p1IsoP2TriangleElement.dual.basisFun ⟨j.1, j.2⟩).1 = p1IsoP2BasisGen j := by
  have heq : p1IsoP2TriangleElement.dual.basisFun ⟨j.1, j.2⟩ =
      ⟨p1IsoP2BasisGen j, Submodule.subset_span ⟨j, rfl⟩⟩ := by
    apply p1IsoP2TriangleElement.dual.evalEquiv.injective
    ext i
    rw [CiarletDualBasis.evalEquiv_apply, CiarletDualBasis.dofs_basisFun,
      CiarletDualBasis.evalEquiv_apply]
    exact (p1IsoP2BasisGen_eval i j).symm
  exact congrArg Subtype.val heq

end P1IsoP2

/-! ### 4. Barycentric Dual Grid and Degree-0 / Degree-1 Dual Elements -/

section BarycentricDualElements

private def sub6Order : Fin 6 → Fin 3 × Fin 3 × Fin 3
  | 0 => (2, 1, 0) | 1 => (1, 2, 0) | 2 => (2, 0, 1)
  | 3 => (0, 2, 1) | 4 => (1, 0, 2) | 5 => (0, 1, 2)

private theorem det_barycentricSub6_ne_zero (T : Affine.Triangle ℝ (Fin 2 → ℝ)) (k : Fin 6) :
    let o := sub6Order k
    let v₀ := T.points o.2.2
    let v₁ := (1 / 2 : ℝ) • (T.points o.2.2 + T.points o.2.1)
    let v₂ := (1 / 3 : ℝ) • (T.points o.1 + T.points o.2.1 + T.points o.2.2)
    (v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0) ≠ 0 := by
  have hd := det_triangle_points_ne_zero T
  rw [triDet2D_apply] at hd
  fin_cases k <;> dsimp [sub6Order]
  · convert mul_ne_zero (by norm_num : (1 / 6 : ℝ) ≠ 0) hd using 1; ring
  · convert mul_ne_zero (by norm_num : (-1 / 6 : ℝ) ≠ 0) hd using 1; ring
  · convert mul_ne_zero (by norm_num : (-1 / 6 : ℝ) ≠ 0) hd using 1; ring
  · convert mul_ne_zero (by norm_num : (1 / 6 : ℝ) ≠ 0) hd using 1; ring
  · convert mul_ne_zero (by norm_num : (1 / 6 : ℝ) ≠ 0) hd using 1; ring
  · convert mul_ne_zero (by norm_num : (-1 / 6 : ℝ) ≠ 0) hd using 1; ring

/-- General 6-triangle barycentric refinement of an arbitrary `Affine.Triangle ℝ (Fin 2 → ℝ)`. -/
noncomputable def barycentricSub6 (T : Affine.Triangle ℝ (Fin 2 → ℝ)) : TriSplit 6 :=
  fun k ↦
    let o := sub6Order k
    mkFin2Triangle (T.points o.2.2)
      ((1 / 2 : ℝ) • (T.points o.2.2 + T.points o.2.1))
      ((1 / 3 : ℝ) • (T.points o.1 + T.points o.2.1 + T.points o.2.2))
      (det_barycentricSub6_ne_zero T k)

private theorem barycentricSub6_weights (T : Affine.Triangle ℝ (Fin 2 → ℝ))
    (k : Fin 6) (x : Fin 2 → ℝ) :
    ∃ α : Fin 3 → ℝ, (∑ j, α j = 1) ∧
      Finset.univ.affineCombination ℝ (barycentricSub6 T k).points α = x ∧
      α 0 = triWeights T x (sub6Order k).2.2 - triWeights T x (sub6Order k).2.1 ∧
      α 1 = 2 * (triWeights T x (sub6Order k).2.1 - triWeights T x (sub6Order k).1) ∧
      α 2 = 3 * triWeights T x (sub6Order k).1 := by
  have hsum := sum_triWeights T x; rw [Fin.sum_univ_three] at hsum
  have hα : ∑ j : Fin 3, ![triWeights T x (sub6Order k).2.2 - triWeights T x (sub6Order k).2.1,
      2 * (triWeights T x (sub6Order k).2.1 - triWeights T x (sub6Order k).1),
      3 * triWeights T x (sub6Order k).1] j = 1 := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    fin_cases k <;> dsimp only [sub6Order] <;> linarith
  refine ⟨_, hα, ?_, rfl, rfl, rfl⟩
  calc Finset.univ.affineCombination ℝ (barycentricSub6 T k).points _
      = ∑ i, _ • (barycentricSub6 T k).points i :=
        Finset.affineCombination_eq_linear_combination _ _ _ hα
    _ = ∑ i, triWeights T x i • T.points i := by
        ext c; fin_cases k <;> simp [barycentricSub6, sub6Order, Fin.sum_univ_three] <;> ring
    _ = Finset.univ.affineCombination ℝ T.points (triWeights T x) :=
        (Finset.affineCombination_eq_linear_combination _ _ _ (sum_triWeights T x)).symm
    _ = x := affineCombination_triWeights T x

private theorem barycentricSub6_closedInterior_iff (T : Affine.Triangle ℝ (Fin 2 → ℝ))
    (k : Fin 6) (x : Fin 2 → ℝ) :
    x ∈ (barycentricSub6 T k).closedInterior ↔
      0 ≤ triWeights T x (sub6Order k).1 ∧
        triWeights T x (sub6Order k).1 ≤ triWeights T x (sub6Order k).2.1 ∧
        triWeights T x (sub6Order k).2.1 ≤ triWeights T x (sub6Order k).2.2 := by
  rcases barycentricSub6_weights T k x with ⟨α, hα, hx, h0, h1, h2⟩
  conv_lhs => rw [← hx]
  rw [(barycentricSub6 T k).affineCombination_mem_closedInterior_iff hα,
    forall_fin3_Icc_iff hα, h0, h1, h2]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private theorem barycentricSub6_interior_iff (T : Affine.Triangle ℝ (Fin 2 → ℝ))
    (k : Fin 6) (x : Fin 2 → ℝ) :
    x ∈ (barycentricSub6 T k).interior ↔
      0 < triWeights T x (sub6Order k).1 ∧
        triWeights T x (sub6Order k).1 < triWeights T x (sub6Order k).2.1 ∧
        triWeights T x (sub6Order k).2.1 < triWeights T x (sub6Order k).2.2 := by
  rcases barycentricSub6_weights T k x with ⟨α, hα, hx, h0, h1, h2⟩
  conv_lhs => rw [← hx]
  rw [(barycentricSub6 T k).affineCombination_mem_interior_iff hα,
    forall_fin3_Ioo_iff hα, h0, h1, h2]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private theorem barycentricSub6_interior_subset (T : Affine.Triangle ℝ (Fin 2 → ℝ)) (k : Fin 6) :
    (barycentricSub6 T k).interior ⊆ T.interior := by
  intro x hx; rw [barycentricSub6_interior_iff] at hx; rw [mem_interior_iff_triWeights]
  fin_cases k <;> simp only [sub6Order] at hx <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- `barycentricSub6 T` is a valid triangle subdivision of `T.closedInterior`. -/
theorem isTriangleSubdivision_barycentricSub6 (T : Affine.Triangle ℝ (Fin 2 → ℝ)) :
    IsTriangleSubdivision T.closedInterior (barycentricSub6 T) := by
  refine ⟨?_, ?_⟩
  · ext x; simp only [Set.mem_iUnion, barycentricSub6_closedInterior_iff]
    rw [mem_closedInterior_iff_triWeights]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k <;> simp only [sub6Order] at hk
      all_goals exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hw0, hw1, hw2⟩
      rcases le_total (triWeights T x 0) (triWeights T x 1) with h01 | h10
      · rcases le_total (triWeights T x 1) (triWeights T x 2) with h12 | h21
        · exact ⟨5, hw0, h01, h12⟩
        · rcases le_total (triWeights T x 0) (triWeights T x 2) with h02 | h20
          · exact ⟨3, hw0, h02, h21⟩
          · exact ⟨2, hw2, h20, h01⟩
      · rcases le_total (triWeights T x 0) (triWeights T x 2) with h02 | h20
        · exact ⟨4, hw1, h10, h02⟩
        · rcases le_total (triWeights T x 1) (triWeights T x 2) with h12 | h21
          · exact ⟨1, hw1, h12, h20⟩
          · exact ⟨0, hw2, h21, h10⟩
  · intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
    rw [barycentricSub6_interior_iff] at hxi hxj
    fin_cases i <;> fin_cases j <;> simp only [sub6Order] at hxi hxj <;>
      first | exact absurd rfl hij | linarith

/-- The diamond star domain `{x | |x 0| + |x 1| ≤ 1}` around `![0, 0]`. -/
@[expose] def starDomain : Set (Fin 2 → ℝ) := {x | |x 0| + |x 1| ≤ 1}

@[simp, grind =] theorem mem_starDomain_iff {x : Fin 2 → ℝ} :
    x ∈ starDomain ↔ |x 0| + |x 1| ≤ 1 := Iff.rfl

/-- Four-triangle star mesh around the central vertex `![0, 0]`. -/
noncomputable def starMesh : TriSplit 4
  | 0 => mkFin2Triangle ![0, 0] ![1, 0] ![0, 1] (by norm_num)
  | 1 => mkFin2Triangle ![0, 0] ![0, 1] ![-1, 0] (by norm_num)
  | 2 => mkFin2Triangle ![0, 0] ![-1, 0] ![0, -1] (by norm_num)
  | 3 => mkFin2Triangle ![0, 0] ![0, -1] ![1, 0] (by norm_num)

private theorem starMesh_closedInterior_iff (q : Fin 4) (x : Fin 2 → ℝ) :
    x ∈ (starMesh q).closedInterior ↔ match q with
      | 0 => 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1
      | 1 => x 0 ≤ 0 ∧ 0 ≤ x 1 ∧ -x 0 + x 1 ≤ 1
      | 2 => x 0 ≤ 0 ∧ x 1 ≤ 0 ∧ -x 0 - x 1 ≤ 1
      | 3 => 0 ≤ x 0 ∧ x 1 ≤ 0 ∧ x 0 - x 1 ≤ 1 := by
  fin_cases q
  all_goals
    simp only [starMesh, mem_mkFin2Triangle_closedInterior_iff, baryWeights2D, triDet2D,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- `starMesh` is a valid triangle subdivision of `starDomain`. -/
theorem isTriangleSubdivision_starMesh : IsTriangleSubdivision starDomain starMesh := by
  refine ⟨?_, ?_⟩
  · ext x; simp only [Set.mem_iUnion, starMesh_closedInterior_iff, mem_starDomain_iff]
    constructor
    · rintro ⟨q, hq⟩; fin_cases q <;> dsimp at hq
      · rw [abs_of_nonneg hq.1, abs_of_nonneg hq.2.1]; exact hq.2.2
      · rw [abs_of_nonpos hq.1, abs_of_nonneg hq.2.1]; linarith
      · rw [abs_of_nonpos hq.1, abs_of_nonpos hq.2.1]; linarith
      · rw [abs_of_nonneg hq.1, abs_of_nonpos hq.2.1]; linarith
    · intro hx
      rcases le_total 0 (x 0) with hx0 | hx0 <;> rcases le_total 0 (x 1) with hx1 | hx1
      · rw [abs_of_nonneg hx0, abs_of_nonneg hx1] at hx; exact ⟨0, hx0, hx1, hx⟩
      · rw [abs_of_nonneg hx0, abs_of_nonpos hx1] at hx; exact ⟨3, hx0, hx1, by linarith⟩
      · rw [abs_of_nonpos hx0, abs_of_nonneg hx1] at hx; exact ⟨1, hx0, hx1, by linarith⟩
      · rw [abs_of_nonpos hx0, abs_of_nonpos hx1] at hx; exact ⟨2, hx0, hx1, by linarith⟩
  · intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    all_goals
      simp only [starMesh, mem_mkFin2Triangle_interior_iff, baryWeights2D, triDet2D,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hxi hxj
      norm_num at hxi hxj; linarith

/-- The 24-triangle barycentric refinement of `starMesh` (`fig:barycentric-refinement`). -/
noncomputable def barycentricRefineStar : TriSplit 24 :=
  refineTriSplit starMesh (fun q ↦ barycentricSub6 (starMesh q))

/-- `barycentricRefineStar` is a valid triangle subdivision of `starDomain`. -/
theorem isTriangleSubdivision_barycentricRefineStar :
    IsTriangleSubdivision starDomain barycentricRefineStar :=
  isTriangleSubdivision_refineTriSplit isTriangleSubdivision_starMesh
    (fun q ↦ barycentricSub6 (starMesh q)) (fun _ ↦ isTriangleSubdivision_barycentricSub6 _)
    (fun q k ↦ barycentricSub6_interior_subset (starMesh q) k)

/-- The octagonal barycentric dual cell around `![0, 0]`. -/
@[expose] def dualStarCell : Set (Fin 2 → ℝ) :=
  {x | 2 * |x 0| + |x 1| ≤ 1 ∧ |x 0| + 2 * |x 1| ≤ 1}

@[simp, grind =] theorem mem_dualStarCell_iff {x : Fin 2 → ℝ} :
    x ∈ dualStarCell ↔ 2 * |x 0| + |x 1| ≤ 1 ∧ |x 0| + 2 * |x 1| ≤ 1 := Iff.rfl

/-- `dualStarCell` is convex. -/
theorem convex_dualStarCell : Convex ℝ dualStarCell := by
  intro x hx y hy a b ha hb hab
  simp only [mem_dualStarCell_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  have habx0 : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have habx1 : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩

private def dualStarSubPair : Fin 8 → Fin 4 × Fin 6
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
  | 4 => (2, 0) | 5 => (2, 1) | 6 => (3, 0) | 7 => (3, 1)

/-- The 8 barycentric sub-triangles of `barycentricRefineStar` adjacent to `![0, 0]`. -/
noncomputable def dualStarSubTri : TriSplit 8 :=
  fun m ↦ barycentricRefineStar (finProdFinEquiv (dualStarSubPair m))

private theorem dualStarSubTri_closedInterior_iff (m : Fin 8) (x : Fin 2 → ℝ) :
    x ∈ (dualStarSubTri m).closedInterior ↔ match m with
      | 0 => 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ 2 * x 0 + x 1 ≤ 1
      | 1 => 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 0 + 2 * x 1 ≤ 1
      | 2 => 0 ≤ -x 0 ∧ -x 0 ≤ x 1 ∧ -x 0 + 2 * x 1 ≤ 1
      | 3 => 0 ≤ x 1 ∧ x 1 ≤ -x 0 ∧ -2 * x 0 + x 1 ≤ 1
      | 4 => 0 ≤ -x 1 ∧ -x 1 ≤ -x 0 ∧ -2 * x 0 - x 1 ≤ 1
      | 5 => 0 ≤ -x 0 ∧ -x 0 ≤ -x 1 ∧ -x 0 - 2 * x 1 ≤ 1
      | 6 => 0 ≤ x 0 ∧ x 0 ≤ -x 1 ∧ x 0 - 2 * x 1 ≤ 1
      | 7 => 0 ≤ -x 1 ∧ -x 1 ≤ x 0 ∧ 2 * x 0 - x 1 ≤ 1 := by
  fin_cases m
  all_goals
    dsimp [dualStarSubTri, dualStarSubPair, barycentricRefineStar]
    rw [refineTriSplit_apply, barycentricSub6_closedInterior_iff]
    simp only [sub6Order, triWeights, starMesh, baryWeights2D, triDet2D,
      mkFin2Triangle_points_zero, mkFin2Triangle_points_one, mkFin2Triangle_points_two]
    constructor <;> rintro ⟨h0, h1, h2⟩ <;> norm_num at h0 h1 h2 ⊢ <;>
      exact ⟨by linarith, by linarith, by linarith⟩

/-- The 8 sub-triangles adjacent to `![0, 0]` subdivide `dualStarCell`. -/
theorem isTriangleSubdivision_dualStarSubTri :
    IsTriangleSubdivision dualStarCell dualStarSubTri := by
  refine ⟨?_, ?_⟩
  · ext x; simp only [Set.mem_iUnion, dualStarSubTri_closedInterior_iff, mem_dualStarCell_iff]
    constructor
    · rintro ⟨m, hm⟩; fin_cases m <;> dsimp at hm
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        exact ⟨hm.2.2, by linarith⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        exact ⟨by linarith, hm.2.2⟩
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        exact ⟨by linarith, hm.2.2⟩
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        exact ⟨by linarith, by linarith⟩
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        exact ⟨by linarith, by linarith⟩
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        exact ⟨by linarith, by linarith⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        exact ⟨by linarith, by linarith⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      rcases le_total 0 (x 0) with hx0 | hx0 <;> rcases le_total 0 (x 1) with hx1 | hx1
      · rw [abs_of_nonneg hx0, abs_of_nonneg hx1] at h1 h2
        rcases le_total (x 1) (x 0) with hle | hle
        · exact ⟨0, hx1, hle, h1⟩
        · exact ⟨1, hx0, hle, h2⟩
      · rw [abs_of_nonneg hx0, abs_of_nonpos hx1] at h1 h2
        rcases le_total (x 0) (-x 1) with hle | hle
        · exact ⟨6, hx0, hle, by linarith⟩
        · exact ⟨7, by linarith, hle, by linarith⟩
      · rw [abs_of_nonpos hx0, abs_of_nonneg hx1] at h1 h2
        rcases le_total (-x 0) (x 1) with hle | hle
        · exact ⟨2, by linarith, hle, by linarith⟩
        · exact ⟨3, hx1, hle, by linarith⟩
      · rw [abs_of_nonpos hx0, abs_of_nonpos hx1] at h1 h2
        rcases le_total (-x 1) (-x 0) with hle | hle
        · exact ⟨4, by linarith, hle, by linarith⟩
        · exact ⟨5, by linarith, hle, by linarith⟩
  · intro i j hij
    have hinj : Function.Injective (fun m ↦ finProdFinEquiv (dualStarSubPair m)) :=
      finProdFinEquiv.injective.comp (by
        intro a b hab; fin_cases a <;> fin_cases b <;> cases hab <;> rfl)
    exact isTriangleSubdivision_barycentricRefineStar.2 (hinj.ne hij)

/-- The 8 outer vertices of the octagonal dual cell `dualStarCell`. -/
noncomputable def dualStarVertex : Fin 8 → (Fin 2 → ℝ)
  | 0 => ![1 / 2, 0] | 1 => ![1 / 3, 1 / 3] | 2 => ![0, 1 / 2] | 3 => ![-1 / 3, 1 / 3]
  | 4 => ![-1 / 2, 0] | 5 => ![-1 / 3, -1 / 3] | 6 => ![0, -1 / 2] | 7 => ![1 / 3, -1 / 3]

/-- Every outer vertex of `dualStarCell` belongs to `dualStarCell`. -/
theorem dualStarVertex_mem (k : Fin 8) : dualStarVertex k ∈ dualStarCell := by
  fin_cases k <;> simp [dualStarCell, dualStarVertex] <;> norm_num

/-- Sub-entities of the octagonal barycentric dual cell: 8 vertices, 8 edges, and 1 face. -/
inductive DualStarEntity where
  | v (k : Fin 8) | e (k : Fin 8) | f0
  deriving DecidableEq, Repr

/-- Equivalence enumerating the 17 sub-entities of `DualStarEntity`. -/
def dualStarEntityEquiv : DualStarEntity ≃ Fin 8 ⊕ Fin 8 ⊕ Unit where
  toFun | .v k => Sum.inl k | .e k => Sum.inr (Sum.inl k) | .f0 => Sum.inr (Sum.inr ())
  invFun | Sum.inl k => .v k | Sum.inr (Sum.inl k) => .e k | Sum.inr (Sum.inr ()) => .f0
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with k | k | ⟨⟩ <;> rfl

instance instFintypeDualStarEntity : Fintype DualStarEntity :=
  Fintype.ofEquiv _ dualStarEntityEquiv.symm

/-- Geometric subset of `ℝ²` for each sub-entity of `dualStarEmbeddedCell`. -/
@[expose] noncomputable def dualStarEntitySet : DualStarEntity → Set (Fin 2 → ℝ)
  | .v k => {dualStarVertex k}
  | .e k => segment ℝ (dualStarVertex k) (dualStarVertex (k + 1))
  | .f0 => dualStarCell

/-- Topological dimension of each sub-entity of `dualStarEmbeddedCell`. -/
@[expose] def dualStarEntityDim : DualStarEntity → ℕ
  | .v _ => 0 | .e _ => 1 | .f0 => 2

/-- Closure sub-entity finset of each sub-entity of `dualStarEmbeddedCell`. -/
@[expose] def dualStarClosureSet : DualStarEntity → Finset DualStarEntity
  | .v k => {.v k}
  | .e k => {.v k, .v (k + 1), .e k}
  | .f0 => Finset.univ

/-- The octagonal barycentric dual cell around `![0, 0]` as an `EmbeddedPolytopeCell 2 2`. -/
@[expose] noncomputable def dualStarEmbeddedCell : EmbeddedPolytopeCell 2 2 where
  dim_le := le_rfl
  refCell := dualStarCell
  Entity := DualStarEntity
  entitySet := dualStarEntitySet
  entityDim := dualStarEntityDim
  entitySet_subset e := by
    cases e with
    | v k => exact Set.singleton_subset_iff.mpr (dualStarVertex_mem k)
    | e k =>
      exact convex_dualStarCell.segment_subset (dualStarVertex_mem k) (dualStarVertex_mem _)
    | f0 => exact Set.Subset.rfl
  entityDim_le e := by cases e <;> simp [dualStarEntityDim]
  closureSet := dualStarClosureSet
  mem_closureSet_self e := by cases e <;> simp [dualStarClosureSet]
  closureSet_subset e e' he' := by
    cases e with
    | v k => simp only [dualStarClosureSet, Finset.mem_singleton] at he'; rw [he']
    | e k =>
      simp only [dualStarClosureSet, Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl | rfl
      · exact Set.singleton_subset_iff.mpr (left_mem_segment ℝ _ _)
      · exact Set.singleton_subset_iff.mpr (right_mem_segment ℝ _ _)
      · exact Set.Subset.rfl
    | f0 =>
      cases e' with
      | v k => exact Set.singleton_subset_iff.mpr (dualStarVertex_mem k)
      | e k =>
        exact convex_dualStarCell.segment_subset (dualStarVertex_mem k) (dualStarVertex_mem _)
      | f0 => exact Set.Subset.rfl
  entityDim_lt_of_mem_closureSet_ne e e' he' hne := by
    cases e with
    | v k =>
      simp only [dualStarClosureSet, Finset.mem_singleton] at he'
      exact absurd he' hne
    | e k =>
      simp only [dualStarClosureSet, Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl | rfl
      · simp [dualStarEntityDim]
      · simp [dualStarEntityDim]
      · exact absurd rfl hne
    | f0 =>
      cases e' with
      | v _ | e _ => simp [dualStarEntityDim]
      | f0 => exact absurd rfl hne
  closureSet_trans e e' e'' h1 h2 := by
    cases e with
    | v k =>
      simp only [dualStarClosureSet, Finset.mem_singleton] at h1
      rwa [h1] at h2
    | e k =>
      simp only [dualStarClosureSet, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      · simp only [dualStarClosureSet, Finset.mem_singleton] at h2
        simp [dualStarClosureSet, h2]
      · simp only [dualStarClosureSet, Finset.mem_singleton] at h2
        simp [dualStarClosureSet, h2]
      · exact h2
    | f0 => simp [dualStarClosureSet]

/-- Piecewise-constant basis generator on `dualStarCell`. -/
noncomputable def dualP0BasisGen : Fin 1 → (Fin 2 → ℝ) → ℝ :=
  fun _ ↦ Set.indicator dualStarCell (fun _ ↦ (1 : ℝ))

/-- Degree-0 barycentric dual space on `dualStarCell`. -/
@[expose] noncomputable def dualP0Space : Submodule ℝ ((Fin 2 → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range dualP0BasisGen)

/-- On every barycentric sub-triangle of `dualStarCell`, `dualP0BasisGen 0` agrees with `1`. -/
theorem dualP0BasisGen_eq_one_on_subTri (m : Fin 8) {x : Fin 2 → ℝ}
    (hx : x ∈ (dualStarSubTri m).closedInterior) : dualP0BasisGen 0 x = 1 := by
  have hx' : x ∈ dualStarCell := by
    rw [← isTriangleSubdivision_dualStarSubTri.1]; exact Set.mem_iUnion.mpr ⟨m, hx⟩
  simp [dualP0BasisGen, hx']

/-- Degree-0 scalar-valued barycentric dual finite element on `dualStarEmbeddedCell`. -/
@[expose] noncomputable def barycentricDualP0Element : DirectElement 2 2 ℝ where
  cell := dualStarEmbeddedCell
  space := dualP0Space
  dual :=
    { dim := 1
      dofs := fun _ ↦
        { toFun := fun p ↦ p.1 ![0, 0], map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      evalBijective :=
        bijective_nodal_eval_span (fun _ ↦ ![0, 0]) dualP0BasisGen (fun i j ↦ by
          fin_cases i; fin_cases j; simp [dualP0BasisGen, dualStarCell])
      entityOf := fun _ ↦ .f0
      dof_local := fun _ _ _ heq ↦ heq (by simp [dualStarEmbeddedCell, dualStarEntitySet,
        dualStarCell]) }

/-- The 9 vertices of the barycentrically refined star lying in `dualStarCell`. -/
noncomputable def baryStarVert : Fin 9 → (Fin 2 → ℝ)
  | 0 => ![0, 0] | 1 => ![1 / 2, 0] | 2 => ![0, 1 / 2] | 3 => ![-1 / 2, 0] | 4 => ![0, -1 / 2]
  | 5 => ![1 / 3, 1 / 3] | 6 => ![-1 / 3, 1 / 3] | 7 => ![-1 / 3, -1 / 3] | 8 => ![1 / 3, -1 / 3]

private def edgeHat (u v : ℝ) : ℝ :=
  max 0 (min (2 * u - 2 * |v|) (2 - 2 * u - 4 * |v|))

private def quadHat (u v : ℝ) : ℝ :=
  max 0 (3 * min (1 - u - v) (min u v))

/-- Continuous piecewise-linear `P1` hat basis functions on the barycentrically refined star
associated with the 9 vertices in `dualStarCell`. -/
noncomputable def baryStarHat : Fin 9 → (Fin 2 → ℝ) → ℝ
  | 0 => fun x ↦ max 0 (min (1 - 2 * |x 0| - |x 1|) (1 - |x 0| - 2 * |x 1|))
  | 1 => fun x ↦ edgeHat (x 0) (x 1)
  | 2 => fun x ↦ edgeHat (x 1) (x 0)
  | 3 => fun x ↦ edgeHat (-x 0) (x 1)
  | 4 => fun x ↦ edgeHat (-x 1) (x 0)
  | 5 => fun x ↦ quadHat (x 0) (x 1)
  | 6 => fun x ↦ quadHat (-x 0) (x 1)
  | 7 => fun x ↦ quadHat (-x 0) (-x 1)
  | 8 => fun x ↦ quadHat (x 0) (-x 1)

/-- Every barycentric `P1` hat function `baryStarHat r` is continuous on `ℝ²`. -/
theorem continuous_baryStarHat (r : Fin 9) : Continuous (baryStarHat r) := by
  have hx0 : Continuous (fun x : Fin 2 → ℝ ↦ x 0) := continuous_apply 0
  have hx1 : Continuous (fun x : Fin 2 → ℝ ↦ x 1) := continuous_apply 1
  fin_cases r <;> dsimp [baryStarHat, edgeHat, quadHat] <;> fun_prop

/-- Kronecker delta property of `baryStarHat` at the 9 vertices `baryStarVert`. -/
theorem baryStarHat_eval (q r : Fin 9) :
    baryStarHat r (baryStarVert q) = if q = r then 1 else 0 := by
  fin_cases q <;> fin_cases r <;> simp [baryStarHat, edgeHat, quadHat, baryStarVert] <;> norm_num

private lemma edgeHat_z0 {u v : ℝ} (h : u ≤ 0) : edgeHat u v = 0 :=
  max_eq_left ((min_le_left _ _).trans (by linarith [abs_nonneg v]))

private lemma edgeHat_z1 {u v : ℝ} (hv : 0 ≤ v) (h : u ≤ v) : edgeHat u v = 0 :=
  max_eq_left ((min_le_left _ _).trans (by rw [abs_of_nonneg hv]; linarith))

private lemma edgeHat_z2 {u v : ℝ} (hv : v ≤ 0) (h : u ≤ -v) : edgeHat u v = 0 :=
  max_eq_left ((min_le_left _ _).trans (by rw [abs_of_nonpos hv]; linarith))

private lemma edgeHat_p1 {u v : ℝ} (hv : 0 ≤ v) (h1 : v ≤ u) (h2 : 2 * u + v ≤ 1) :
    edgeHat u v = 2 * u - 2 * v := by
  rw [edgeHat, abs_of_nonneg hv, min_eq_left (by linarith), max_eq_right (by linarith)]

private lemma edgeHat_p2 {u v : ℝ} (hv : v ≤ 0) (h1 : -v ≤ u) (h2 : 2 * u - v ≤ 1) :
    edgeHat u v = 2 * u + 2 * v := by
  rw [edgeHat, abs_of_nonpos hv, min_eq_left (by linarith), max_eq_right (by linarith)]; ring

private lemma quadHat_z {u v : ℝ} (h : u ≤ 0 ∨ v ≤ 0) : quadHat u v = 0 := by
  rcases h with hu | hv
  · exact max_eq_left (by linarith [min_le_right (1 - u - v) (min u v), min_le_left u v])
  · exact max_eq_left (by linarith [min_le_right (1 - u - v) (min u v), min_le_right u v])

private lemma quadHat_pu {u v : ℝ} (hu : 0 ≤ u) (h1 : u ≤ v) (h2 : u + 2 * v ≤ 1) :
    quadHat u v = 3 * u := by
  rw [quadHat, min_eq_left h1, min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma quadHat_pv {u v : ℝ} (hv : 0 ≤ v) (h1 : v ≤ u) (h2 : 2 * u + v ≤ 1) :
    quadHat u v = 3 * v := by
  rw [quadHat, min_eq_right h1, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Every barycentric `P1` hat function `baryStarHat r` is affine on each sub-triangle of
`dualStarSubTri`. -/
theorem isPiecewiseAffineOn_baryStarHat (r : Fin 9) :
    IsPiecewiseAffineOn dualStarSubTri (baryStarHat r) := by
  intro m
  fin_cases r
  · fin_cases m <;> simp only [IsAffineOn2D, dualStarSubTri_closedInterior_iff, baryStarHat]
    · exact ⟨1, -2, -1, fun x hx ↦ by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          min_eq_left (by linarith), max_eq_right (by linarith)]; ring⟩
    · exact ⟨1, -1, -2, fun x hx ↦ by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          min_eq_right (by linarith), max_eq_right (by linarith)]; ring⟩
    · exact ⟨1, 1, -2, fun x hx ↦ by
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
          min_eq_right (by linarith), max_eq_right (by linarith)]; ring⟩
    · exact ⟨1, 2, -1, fun x hx ↦ by
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
          min_eq_left (by linarith), max_eq_right (by linarith)]; ring⟩
    · exact ⟨1, 2, 1, fun x hx ↦ by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
          min_eq_left (by linarith), max_eq_right (by linarith)]; ring⟩
    · exact ⟨1, 1, 2, fun x hx ↦ by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
          min_eq_right (by linarith), max_eq_right (by linarith)]; ring⟩
    · exact ⟨1, -1, 2, fun x hx ↦ by
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
          min_eq_right (by linarith), max_eq_right (by linarith)]; ring⟩
    · exact ⟨1, -2, 1, fun x hx ↦ by
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
          min_eq_left (by linarith), max_eq_right (by linarith)]; ring⟩
  · fin_cases m <;> simp only [IsAffineOn2D, dualStarSubTri_closedInterior_iff, baryStarHat]
    all_goals try exact ⟨0, 0, 0, fun x hx ↦ by rw [edgeHat_z0 (by linarith)]; ring⟩
    · exact ⟨0, 2, -2, fun x hx ↦ by
        rw [edgeHat_p1 (by linarith) (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, 0, 0, fun x hx ↦ by rw [edgeHat_z1 (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, 0, 0, fun x hx ↦ by rw [edgeHat_z2 (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, 2, 2, fun x hx ↦ by
        rw [edgeHat_p2 (by linarith) (by linarith) (by linarith)]; ring⟩
  · fin_cases m <;> simp only [IsAffineOn2D, dualStarSubTri_closedInterior_iff, baryStarHat]
    all_goals try exact ⟨0, 0, 0, fun x hx ↦ by rw [edgeHat_z0 (by linarith)]; ring⟩
    · exact ⟨0, 0, 0, fun x hx ↦ by rw [edgeHat_z1 (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, -2, 2, fun x hx ↦ by
        rw [edgeHat_p1 (by linarith) (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, 2, 2, fun x hx ↦ by
        rw [edgeHat_p2 (by linarith) (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, 0, 0, fun x hx ↦ by rw [edgeHat_z2 (by linarith) (by linarith)]; ring⟩
  · fin_cases m <;> simp only [IsAffineOn2D, dualStarSubTri_closedInterior_iff, baryStarHat]
    all_goals try exact ⟨0, 0, 0, fun x hx ↦ by rw [edgeHat_z0 (by linarith)]; ring⟩
    · exact ⟨0, 0, 0, fun x hx ↦ by rw [edgeHat_z1 (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, -2, -2, fun x hx ↦ by
        rw [edgeHat_p1 (by linarith) (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, -2, 2, fun x hx ↦ by
        rw [edgeHat_p2 (by linarith) (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, 0, 0, fun x hx ↦ by rw [edgeHat_z2 (by linarith) (by linarith)]; ring⟩
  · fin_cases m <;> simp only [IsAffineOn2D, dualStarSubTri_closedInterior_iff, baryStarHat]
    all_goals try exact ⟨0, 0, 0, fun x hx ↦ by rw [edgeHat_z0 (by linarith)]; ring⟩
    · exact ⟨0, 0, 0, fun x hx ↦ by rw [edgeHat_z2 (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, 2, -2, fun x hx ↦ by
        rw [edgeHat_p2 (by linarith) (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, -2, -2, fun x hx ↦ by
        rw [edgeHat_p1 (by linarith) (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, 0, 0, fun x hx ↦ by rw [edgeHat_z1 (by linarith) (by linarith)]; ring⟩
  · fin_cases m <;> simp only [IsAffineOn2D, dualStarSubTri_closedInterior_iff, baryStarHat]
    all_goals try exact ⟨0, 0, 0, fun x hx ↦ by rw [quadHat_z (Or.inl (by linarith))]; ring⟩
    all_goals try exact ⟨0, 0, 0, fun x hx ↦ by rw [quadHat_z (Or.inr (by linarith))]; ring⟩
    · exact ⟨0, 0, 3, fun x hx ↦ by
        rw [quadHat_pv (by linarith) (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, 3, 0, fun x hx ↦ by
        rw [quadHat_pu (by linarith) (by linarith) (by linarith)]; ring⟩
  · fin_cases m <;> simp only [IsAffineOn2D, dualStarSubTri_closedInterior_iff, baryStarHat]
    all_goals try exact ⟨0, 0, 0, fun x hx ↦ by rw [quadHat_z (Or.inl (by linarith))]; ring⟩
    all_goals try exact ⟨0, 0, 0, fun x hx ↦ by rw [quadHat_z (Or.inr (by linarith))]; ring⟩
    · exact ⟨0, -3, 0, fun x hx ↦ by
        rw [quadHat_pu (by linarith) (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, 0, 3, fun x hx ↦ by
        rw [quadHat_pv (by linarith) (by linarith) (by linarith)]; ring⟩
  · fin_cases m <;> simp only [IsAffineOn2D, dualStarSubTri_closedInterior_iff, baryStarHat]
    all_goals try exact ⟨0, 0, 0, fun x hx ↦ by rw [quadHat_z (Or.inl (by linarith))]; ring⟩
    all_goals try exact ⟨0, 0, 0, fun x hx ↦ by rw [quadHat_z (Or.inr (by linarith))]; ring⟩
    · exact ⟨0, 0, -3, fun x hx ↦ by
        rw [quadHat_pv (by linarith) (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, -3, 0, fun x hx ↦ by
        rw [quadHat_pu (by linarith) (by linarith) (by linarith)]; ring⟩
  · fin_cases m <;> simp only [IsAffineOn2D, dualStarSubTri_closedInterior_iff, baryStarHat]
    all_goals try exact ⟨0, 0, 0, fun x hx ↦ by rw [quadHat_z (Or.inl (by linarith))]; ring⟩
    all_goals try exact ⟨0, 0, 0, fun x hx ↦ by rw [quadHat_z (Or.inr (by linarith))]; ring⟩
    · exact ⟨0, 3, 0, fun x hx ↦ by
        rw [quadHat_pu (by linarith) (by linarith) (by linarith)]; ring⟩
    · exact ⟨0, 0, -3, fun x hx ↦ by
        rw [quadHat_pv (by linarith) (by linarith) (by linarith)]; ring⟩

/-- The 5 evaluation nodes of the degree-1 barycentric dual element in `dualStarCell`. -/
noncomputable def dualP1Nodes : Fin 5 → (Fin 2 → ℝ)
  | 0 => ![0, 0] | 1 => ![1 / 2, 0] | 2 => ![0, 1 / 2] | 3 => ![-1 / 2, 0] | 4 => ![0, -1 / 2]

/-- The 5 Buffa–Christiansen degree-1 dual basis functions built as linear combinations of the
continuous `P1` hat functions `baryStarHat` on the barycentrically refined grid. -/
noncomputable def dualP1BasisGen : Fin 5 → (Fin 2 → ℝ) → ℝ
  | 0 => baryStarHat 0 -
      (1 / 3 : ℝ) • (baryStarHat 5 + baryStarHat 6 + baryStarHat 7 + baryStarHat 8)
  | 1 => baryStarHat 1 + (2 / 3 : ℝ) • (baryStarHat 5 + baryStarHat 8)
  | 2 => baryStarHat 2 + (2 / 3 : ℝ) • (baryStarHat 5 + baryStarHat 6)
  | 3 => baryStarHat 3 + (2 / 3 : ℝ) • (baryStarHat 6 + baryStarHat 7)
  | 4 => baryStarHat 4 + (2 / 3 : ℝ) • (baryStarHat 7 + baryStarHat 8)

/-- Every degree-1 dual basis function `dualP1BasisGen j` is continuous on `ℝ²`. -/
theorem continuous_dualP1BasisGen (j : Fin 5) : Continuous (dualP1BasisGen j) := by
  have hc := continuous_baryStarHat
  fin_cases j <;> dsimp [dualP1BasisGen] <;> fun_prop

/-- Nodal Kronecker delta property `dualP1BasisGen j (dualP1Nodes i) = δ_{ij}`. -/
theorem dualP1BasisGen_eval (i j : Fin 5) :
    dualP1BasisGen j (dualP1Nodes i) = if i = j then 1 else 0 := by
  have hnode : ∀ k : Fin 5, dualP1Nodes k = baryStarVert ⟨k.1, by omega⟩ := fun k ↦ by
    fin_cases k <;> rfl
  rw [hnode i]; fin_cases i <;> fin_cases j <;> simp [dualP1BasisGen, baryStarHat_eval]

/-- The 5-dimensional degree-1 barycentric dual function space on `dualStarCell`. -/
@[expose] noncomputable def dualP1Space : Submodule ℝ ((Fin 2 → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range dualP1BasisGen)

/-- Every function in `dualP1Space` is continuous on `ℝ²`. -/
theorem continuous_of_mem_dualP1Space {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ dualP1Space) :
    Continuous f := by
  refine Submodule.span_induction ?_ continuous_zero (fun _ _ _ _ h1 h2 ↦ h1.add h2)
    (fun c _ _ h ↦ continuous_const.mul h) hf
  rintro _ ⟨j, rfl⟩; exact continuous_dualP1BasisGen j

/-- Every function in `dualP1Space` is piecewise affine on `dualStarSubTri`. -/
theorem isPiecewiseAffineOn_of_mem_dualP1Space {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ dualP1Space) :
    IsPiecewiseAffineOn dualStarSubTri f := by
  have hs : ∀ r : Fin 9, baryStarHat r ∈ Submodule.span ℝ (Set.range baryStarHat) :=
    fun r ↦ Submodule.subset_span ⟨r, rfl⟩
  have hgen : ∀ j : Fin 5, IsPiecewiseAffineOn dualStarSubTri (dualP1BasisGen j) := by
    intro j
    have hmem : dualP1BasisGen j ∈ Submodule.span ℝ (Set.range baryStarHat) := by
      fin_cases j <;> dsimp [dualP1BasisGen]
      · exact Submodule.sub_mem _ (hs 0) (Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.add_mem _ (Submodule.add_mem _ (hs 5) (hs 6)) (hs 7)) (hs 8)))
      · exact Submodule.add_mem _ (hs 1) (Submodule.smul_mem _ _
          (Submodule.add_mem _ (hs 5) (hs 8)))
      · exact Submodule.add_mem _ (hs 2) (Submodule.smul_mem _ _
          (Submodule.add_mem _ (hs 5) (hs 6)))
      · exact Submodule.add_mem _ (hs 3) (Submodule.smul_mem _ _
          (Submodule.add_mem _ (hs 6) (hs 7)))
      · exact Submodule.add_mem _ (hs 4) (Submodule.smul_mem _ _
          (Submodule.add_mem _ (hs 7) (hs 8)))
    exact isPiecewiseAffineOn_span
      (by rintro _ ⟨r, rfl⟩; exact isPiecewiseAffineOn_baryStarHat r) hmem
  exact isPiecewiseAffineOn_span (by rintro _ ⟨j, rfl⟩; exact hgen j) hf

/-- Degree-1 scalar-valued barycentric dual finite element on `dualStarEmbeddedCell`. -/
@[expose] noncomputable def barycentricDualP1Element : DirectElement 2 2 ℝ where
  cell := dualStarEmbeddedCell
  space := dualP1Space
  dual :=
    { dim := 5
      dofs := fun i ↦
        { toFun := fun p ↦ p.1 (dualP1Nodes i)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      evalBijective := bijective_nodal_eval_span dualP1Nodes dualP1BasisGen dualP1BasisGen_eval
      entityOf := ![.f0, .v 0, .v 2, .v 4, .v 6]
      dof_local := fun i _ _ heq ↦ by
        fin_cases i
        · exact heq (by simp [dualStarEmbeddedCell, dualStarEntitySet, dualStarCell, dualP1Nodes])
        · exact heq (by
            simp [dualStarEmbeddedCell, dualStarEntitySet, dualStarVertex, dualP1Nodes])
        · exact heq (by
            simp [dualStarEmbeddedCell, dualStarEntitySet, dualStarVertex, dualP1Nodes])
        · exact heq (by
            simp [dualStarEmbeddedCell, dualStarEntitySet, dualStarVertex, dualP1Nodes])
        · exact heq (by
            simp [dualStarEmbeddedCell, dualStarEntitySet, dualStarVertex, dualP1Nodes]) }

/-- `dualP1Space` has dimension `5`. -/
theorem finrank_dualP1Space : Module.finrank ℝ dualP1Space = 5 := by
  have h := Module.finrank_eq_card_basis barycentricDualP1Element.dual.basisFunBasis
  rw [Fintype.card_fin] at h
  exact h

private lemma edgeHat_on_cell {u v : ℝ} (h : 2 * |u| + |v| ≤ 1) :
    edgeHat u v = max 0 (2 * u - 2 * |v|) := by
  have hu : u ≤ |u| := le_abs_self u; rw [edgeHat, min_eq_left (by linarith)]

private lemma quadHat_on_cell {u v : ℝ} (h1 : 2 * |u| + |v| ≤ 1) :
    quadHat u v = 3 * max 0 (min u v) := by
  rcases le_total 0 (min u v) with h | h
  · have hu : 0 ≤ u := h.trans (min_le_left u v)
    have hv : 0 ≤ v := h.trans (min_le_right u v)
    rw [abs_of_nonneg hu, abs_of_nonneg hv] at h1
    rw [quadHat, min_eq_right (min_le_of_left_le (by linarith)),
      max_eq_right (by linarith), max_eq_right h]
  · rw [quadHat, max_eq_left (by linarith [min_le_right (1 - u - v) (min u v)]),
      max_eq_left h, mul_zero]

private lemma edgeHat_plus_quads (u v : ℝ) :
    max 0 (2 * u - 2 * |v|) + 2 * max 0 (min u v) + 2 * max 0 (min u (-v)) = max 0 (2 * u) := by
  rcases le_total 0 u with hu | hu
  · rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv, min_eq_right (by linarith : -v ≤ u),
        max_eq_left (by linarith : -v ≤ 0), mul_zero, add_zero]
      rcases le_total u v with h | h
      · rw [max_eq_left (by linarith), min_eq_left h, max_eq_right hu,
          max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), min_eq_right h, max_eq_right hv,
          max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos hv, min_eq_right (by linarith : v ≤ u),
        max_eq_left (by linarith : v ≤ 0), mul_zero, add_zero]
      rcases le_total u (-v) with h | h
      · rw [max_eq_left (by linarith), min_eq_left h, max_eq_right hu,
          max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), min_eq_right h, max_eq_right (by linarith : 0 ≤ -v),
          max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith [abs_nonneg v]), max_eq_left ((min_le_left _ _).trans hu),
      max_eq_left ((min_le_left _ _).trans hu), max_eq_left (by linarith)]; ring

private lemma sum_four_quad_mins (u v : ℝ) :
    max 0 (min u v) + max 0 (min (-u) v) + max 0 (min (-u) (-v)) + max 0 (min u (-v)) =
      min |u| |v| := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv, max_eq_right (le_min hu hv),
      max_eq_left ((min_le_left _ _).trans (by linarith)),
      max_eq_left ((min_le_left _ _).trans (by linarith)),
      max_eq_left ((min_le_right _ _).trans (by linarith))]; ring
  · rw [abs_of_nonneg hu, abs_of_nonpos hv, max_eq_left ((min_le_right _ _).trans hv),
      max_eq_left ((min_le_left _ _).trans (by linarith)),
      max_eq_left ((min_le_left _ _).trans (by linarith)),
      max_eq_right (le_min hu (by linarith))]; ring
  · rw [abs_of_nonpos hu, abs_of_nonneg hv, max_eq_left ((min_le_left _ _).trans hu),
      max_eq_right (le_min (by linarith) hv),
      max_eq_left ((min_le_right _ _).trans (by linarith)),
      max_eq_left ((min_le_left _ _).trans hu)]; ring
  · rw [abs_of_nonpos hu, abs_of_nonpos hv, max_eq_left ((min_le_left _ _).trans hu),
      max_eq_left ((min_le_right _ _).trans hv),
      max_eq_right (le_min (by linarith) (by linarith)),
      max_eq_left ((min_le_left _ _).trans hu)]; ring

private lemma min_sub_min_eq (u v : ℝ) :
    min (1 - 2 * u - v) (1 - u - 2 * v) - min u v = 1 - 2 * u - 2 * v := by
  rcases le_total u v with h | h
  · rw [min_eq_right (by linarith), min_eq_left h]; ring
  · rw [min_eq_left (by linarith), min_eq_right h]; ring

private lemma dualP1BasisGen_on_cell {x : Fin 2 → ℝ} (hx : x ∈ dualStarCell) :
    dualP1BasisGen 0 x = 1 - 2 * |x 0| - 2 * |x 1| ∧
      dualP1BasisGen 1 x = max 0 (2 * x 0) ∧ dualP1BasisGen 2 x = max 0 (2 * x 1) ∧
      dualP1BasisGen 3 x = max 0 (-2 * x 0) ∧ dualP1BasisGen 4 x = max 0 (-2 * x 1) := by
  rcases hx with ⟨h1, h2⟩
  have h1' : 2 * |-x 0| + |x 1| ≤ 1 := by simpa using h1
  have h1'' : 2 * |x 0| + |-x 1| ≤ 1 := by simpa using h1
  have h1''' : 2 * |-x 0| + |-x 1| ≤ 1 := by simpa using h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [dualP1BasisGen, baryStarHat]
    rw [max_eq_right (le_min (by linarith) (by linarith)),
      quadHat_on_cell h1, quadHat_on_cell h1', quadHat_on_cell h1''', quadHat_on_cell h1'']
    linarith [sum_four_quad_mins (x 0) (x 1), min_sub_min_eq |x 0| |x 1|]
  · dsimp [dualP1BasisGen, baryStarHat]
    rw [edgeHat_on_cell h1, quadHat_on_cell h1, quadHat_on_cell h1'']
    linarith [edgeHat_plus_quads (x 0) (x 1)]
  · dsimp [dualP1BasisGen, baryStarHat]
    have h21 : 2 * |x 1| + |x 0| ≤ 1 := by linarith
    rw [edgeHat_on_cell h21, quadHat_on_cell h1, quadHat_on_cell h1']
    have he := edgeHat_plus_quads (x 1) (x 0)
    have hm1 : min (x 1) (x 0) = min (x 0) (x 1) := min_comm _ _
    have hm2 : min (x 1) (-x 0) = min (-x 0) (x 1) := min_comm _ _
    rw [hm1, hm2] at he; linarith
  · dsimp [dualP1BasisGen, baryStarHat]
    rw [edgeHat_on_cell h1', quadHat_on_cell h1', quadHat_on_cell h1''']
    have he := edgeHat_plus_quads (-x 0) (x 1)
    have hn : 2 * -x 0 = -2 * x 0 := by ring
    rw [hn] at he ⊢; linarith
  · dsimp [dualP1BasisGen, baryStarHat]
    have h21 : 2 * |-x 1| + |x 0| ≤ 1 := by simpa [add_comm] using h2
    rw [edgeHat_on_cell h21, quadHat_on_cell h1''', quadHat_on_cell h1'']
    have he := edgeHat_plus_quads (-x 1) (x 0)
    have hm1 : min (-x 1) (-x 0) = min (-x 0) (-x 1) := min_comm _ _
    have hm2 : min (-x 1) (x 0) = min (x 0) (-x 1) := min_comm _ _
    have hn : 2 * -x 1 = -2 * x 1 := by ring
    rw [hm1, hm2, hn] at he; rw [hn]; linarith

/-- `dualP1Space` reproduces every global affine function `x ↦ c + a * x 0 + b * x 1` on
`dualStarCell`. -/
theorem exists_mem_dualP1Space_eqOn_affine (c a b : ℝ) :
    ∃ g ∈ dualP1Space, ∀ x ∈ dualStarCell, g x = c + a * x 0 + b * x 1 := by
  let g : (Fin 2 → ℝ) → ℝ :=
    c • dualP1BasisGen 0 + (c + a / 2) • dualP1BasisGen 1 +
      (c + b / 2) • dualP1BasisGen 2 + (c - a / 2) • dualP1BasisGen 3 +
      (c - b / 2) • dualP1BasisGen 4
  have hg : g ∈ dualP1Space := by
    have hs : ∀ j : Fin 5, dualP1BasisGen j ∈ dualP1Space :=
      fun j ↦ Submodule.subset_span ⟨j, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hs 0)) (Submodule.smul_mem _ _ (hs 1)))
      (Submodule.smul_mem _ _ (hs 2))) (Submodule.smul_mem _ _ (hs 3)))
      (Submodule.smul_mem _ _ (hs 4))
  refine ⟨g, hg, fun x hx ↦ ?_⟩
  rcases dualP1BasisGen_on_cell hx with ⟨h0, h1, h2, h3, h4⟩
  dsimp [g]; rw [h0, h1, h2, h3, h4]
  have h1d : ∀ d t : ℝ, c * (-2 * |t|) + (c + d / 2) * max 0 (2 * t) +
      (c - d / 2) * max 0 (-2 * t) = d * t := by
    intro d t
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos ht, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  linear_combination h1d a (x 0) + h1d b (x 1)

end BarycentricDualElements

end Papers.arxiv_2506_20188
