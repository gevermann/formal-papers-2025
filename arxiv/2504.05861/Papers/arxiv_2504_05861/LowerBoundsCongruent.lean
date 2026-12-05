module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs
public import Mathlib.Topology.MetricSpace.Isometry

import Papers.arxiv_2504_05861.LowerBoundsLines
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Lower Bounds: Congruent Regular Tetrahedra and Cubes (`arXiv:2504.05861`)

This module formalizes Lemma 5.3(c) from Section 5 of `arXiv:2504.05861`: constructing
$K_{2,2}$-free bipartite intersection graphs with $\Omega(n^{4/3})$ edges using congruent regular
tetrahedra or congruent non-axis-aligned cubes in $\mathbb{R}^3$.

## Main definitions

* `IsCongruent`: congruence of subsets of `EuclideanSpace ℝ (Fin d)` via an `IsometryEquiv`.
* `IsRegularTetrahedron`: a regular tetrahedron of positive side length `M` in `ℝ³`.
* `stdCube3`, `IsCongruentCube`: the standard cube `[0, M]³` and its rigid isometric copies.

## Main results

* `lem_K22_c_tetrahedra`: Lemma 5.3(c) for congruent regular tetrahedra in $\mathbb{R}^3$.
* `lem_K22_c_cubes`: Lemma 5.3(c) for congruent rotated cubes in $\mathbb{R}^3$.
-/

public section

namespace Papers.arxiv_2504_05861

open SimpleGraph

/-- Two subsets of `ℝ^d` are **congruent** if one is the image of the other under a rigid
isometry (`IsometryEquiv`) of `EuclideanSpace ℝ (Fin d)`. -/
def IsCongruent {d : ℕ} (S T : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d), T = φ '' S

/-- A **regular tetrahedron** of side length `M > 0` in `ℝ³` is the convex hull of four vertices
whose pairwise Euclidean distances all equal `M`. -/
def IsRegularTetrahedron (M : ℝ) (T : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  0 < M ∧ ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3),
    (∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = M) ∧ T = geomSimplex v

/-- The standard axis-aligned cube `[0, M]³` in `ℝ³`. -/
@[expose] def stdCube3 (M : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ M}

/-- A **congruent cube** of side length `M > 0` in `ℝ³` is an isometric image of `[0, M]³`. -/
def IsCongruentCube (M : ℝ) (T : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  0 < M ∧ IsCongruent (stdCube3 M) T

private abbrev mkE3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Rigid isometry of `ℝ³` from an orthogonal 3×3 matrix with orthonormal rows `r0, r1, r2`
and a translation vector `b`. -/
private noncomputable def affineIsom3
    (r0 r1 r2 b : Fin 3 → ℝ)
    (h00 : r0 0 ^ 2 + r0 1 ^ 2 + r0 2 ^ 2 = 1)
    (h11 : r1 0 ^ 2 + r1 1 ^ 2 + r1 2 ^ 2 = 1)
    (h22 : r2 0 ^ 2 + r2 1 ^ 2 + r2 2 ^ 2 = 1)
    (h01 : r0 0 * r1 0 + r0 1 * r1 1 + r0 2 * r1 2 = 0)
    (h02 : r0 0 * r2 0 + r0 1 * r2 1 + r0 2 * r2 2 = 0)
    (h12 : r1 0 * r2 0 + r1 1 * r2 1 + r1 2 * r2 2 = 0) :
    EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) := by
  let fwd : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    mkE3 (r0 0 * x 0 + r0 1 * x 1 + r0 2 * x 2 + b 0)
         (r1 0 * x 0 + r1 1 * x 1 + r1 2 * x 2 + b 1)
         (r2 0 * x 0 + r2 1 * x 1 + r2 2 * x 2 + b 2)
  let inv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦
    mkE3 (r0 0 * (y 0 - b 0) + r1 0 * (y 1 - b 1) + r2 0 * (y 2 - b 2))
         (r0 1 * (y 0 - b 0) + r1 1 * (y 1 - b 1) + r2 1 * (y 2 - b 2))
         (r0 2 * (y 0 - b 0) + r1 2 * (y 1 - b 1) + r2 2 * (y 2 - b 2))
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![r0, r1, r2]
  have hMMt : M * M.transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination h00
    · linear_combination h01
    · linear_combination h02
    · linear_combination h01
    · linear_combination h11
    · linear_combination h12
    · linear_combination h02
    · linear_combination h12
    · linear_combination h22
  have hMtM : M.transpose * M = 1 := mul_eq_one_comm.mp hMMt
  have hcol : ∀ i j : Fin 3,
      r0 i * r0 j + r1 i * r1 j + r2 i * r2 j = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun hMtM i) j
    simpa [M, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using h
  refine
    { toFun := fwd
      invFun := inv
      left_inv := fun x ↦ by
        ext i
        have c0 := hcol i 0; have c1 := hcol i 1; have c2 := hcol i 2
        fin_cases i <;> simp [fwd, inv] <;> simp at c0 c1 c2
        · linear_combination x 0 * c0 + x 1 * c1 + x 2 * c2
        · linear_combination x 0 * c0 + x 1 * c1 + x 2 * c2
        · linear_combination x 0 * c0 + x 1 * c1 + x 2 * c2
      right_inv := fun y ↦ by
        ext i
        fin_cases i <;> simp [fwd, inv]
        · linear_combination (y 0 - b 0) * h00 + (y 1 - b 1) * h01 + (y 2 - b 2) * h02
        · linear_combination (y 0 - b 0) * h01 + (y 1 - b 1) * h11 + (y 2 - b 2) * h12
        · linear_combination (y 0 - b 0) * h02 + (y 1 - b 1) * h12 + (y 2 - b 2) * h22
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, fwd, mkE3,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
        have c00 := hcol 0 0; have c11 := hcol 1 1; have c22 := hcol 2 2
        have c01 := hcol 0 1; have c02 := hcol 0 2; have c12 := hcol 1 2
        simp only [↓reduceIte, Fin.reduceEq] at c00 c11 c22 c01 c02 c12
        linear_combination (x 0 - y 0) ^ 2 * c00 + (x 1 - y 1) ^ 2 * c11 +
          (x 2 - y 2) ^ 2 * c22 + 2 * (x 0 - y 0) * (x 1 - y 1) * c01 +
          2 * (x 0 - y 0) * (x 2 - y 2) * c02 + 2 * (x 1 - y 1) * (x 2 - y 2) * c12 }

private lemma affineIsom3_apply
    (r0 r1 r2 b : Fin 3 → ℝ) (h00 h11 h22 h01 h02 h12) (x : EuclideanSpace ℝ (Fin 3)) :
    affineIsom3 r0 r1 r2 b h00 h11 h22 h01 h02 h12 x =
      mkE3 (r0 0 * x 0 + r0 1 * x 1 + r0 2 * x 2 + b 0)
           (r1 0 * x 0 + r1 1 * x 1 + r1 2 * x 2 + b 1)
           (r2 0 * x 0 + r2 1 * x 1 + r2 2 * x 2 + b 2) := rfl

/-- Affine map underlying `affineIsom3`, showing it commutes with `convexHull`. -/
private noncomputable def affineIsom3AffineMap (r0 r1 r2 b : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun x ↦
      mkE3 (r0 0 * x 0 + r0 1 * x 1 + r0 2 * x 2 + b 0)
           (r1 0 * x 0 + r1 1 * x 1 + r1 2 * x 2 + b 1)
           (r2 0 * x 0 + r2 1 * x 1 + r2 2 * x 2 + b 2)
    linear :=
      { toFun := fun x ↦
          mkE3 (r0 0 * x 0 + r0 1 * x 1 + r0 2 * x 2)
               (r1 0 * x 0 + r1 1 * x 1 + r1 2 * x 2)
               (r2 0 * x 0 + r2 1 * x 1 + r2 2 * x 2)
        map_add' := fun x y ↦ by
          ext i; fin_cases i <;> simp [mkE3] <;> ring
        map_smul' := fun c x ↦ by
          ext i; fin_cases i <;> simp [mkE3] <;> ring }
    map_vadd' := fun x y ↦ by
      ext i; fin_cases i <;> simp [mkE3] <;> ring }

private lemma affineIsom3_image_geomSimplex
    (r0 r1 r2 b : Fin 3 → ℝ) (h00 h11 h22 h01 h02 h12)
    (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    affineIsom3 r0 r1 r2 b h00 h11 h22 h01 h02 h12 '' geomSimplex v =
      geomSimplex (affineIsom3 r0 r1 r2 b h00 h11 h22 h01 h02 h12 ∘ v) := by
  have hfn : (affineIsom3 r0 r1 r2 b h00 h11 h22 h01 h02 h12 :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      (affineIsom3AffineMap r0 r1 r2 b :
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) := rfl
  change _ '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range _)
  rw [hfn, Set.range_comp]
  exact (affineIsom3AffineMap r0 r1 r2 b).image_convexHull (Set.range v)

/-- Standard regular tetrahedron of side length `M > 0`, resting on edge `[(0,0,0), (M,0,0)]`
in the halfspace `z ≤ 0`. -/
noncomputable def stdRegTetVerts (M : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![mkE3 0 0 0,
    mkE3 M 0 0,
    mkE3 (M / 2) (M / 2) (-M / Real.sqrt 2),
    mkE3 (M / 2) (-M / 2) (-M / Real.sqrt 2)]

private lemma stdRegTetVerts_dist {M : ℝ} (hM : 0 < M) {i j : Fin 4} (hij : i ≠ j) :
    dist (stdRegTetVerts M i) (stdRegTetVerts M j) = M := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2 : Real.sqrt 2 ≠ 0 := by positivity
  have hinner : ∑ k : Fin 3, ‖(stdRegTetVerts M i - stdRegTetVerts M j) k‖ ^ 2 = M ^ 2 := by
    have hsq : ∀ (a b c : ℝ),
        ‖(mkE3 a b c) 0‖ ^ 2 + ‖(mkE3 a b c) 1‖ ^ 2 + ‖(mkE3 a b c) 2‖ ^ 2 =
        a ^ 2 + b ^ 2 + c ^ 2 := by
      intro a b c; simp [Real.norm_eq_abs, sq_abs]
    have hsub : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ),
        mkE3 a₁ b₁ c₁ - mkE3 a₂ b₂ c₂ = mkE3 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
      intro a₁ b₁ c₁ a₂ b₂ c₂; ext k; fin_cases k <;> simp [mkE3]
    have hv0 : stdRegTetVerts M ⟨0, by omega⟩ = mkE3 0 0 0 := rfl
    have hv1 : stdRegTetVerts M ⟨1, by omega⟩ = mkE3 M 0 0 := rfl
    have hv2 : stdRegTetVerts M ⟨2, by omega⟩ = mkE3 (M / 2) (M / 2) (-M / Real.sqrt 2) := rfl
    have hv3 : stdRegTetVerts M ⟨3, by omega⟩ = mkE3 (M / 2) (-M / 2) (-M / Real.sqrt 2) := rfl
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp only [hv0, hv1, hv2, hv3, hsub, hsq]
         field_simp [hrt2]; nlinarith [hsq2])
  rw [hinner, Real.sqrt_sq hM.le]

private lemma isRegularTetrahedron_of_eq_geomSimplex {M : ℝ} (hM : 0 < M)
    (φ : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : S = geomSimplex (φ ∘ stdRegTetVerts M)) :
    IsRegularTetrahedron M S := by
  refine ⟨hM, φ ∘ stdRegTetVerts M, fun i j hij ↦ ?_, hS⟩
  rw [Function.comp_apply, Function.comp_apply, φ.dist_eq]
  exact stdRegTetVerts_dist hM hij

private lemma stdRegTet_isRegular {M : ℝ} (hM : 0 < M) :
    IsRegularTetrahedron M (geomSimplex (stdRegTetVerts M)) :=
  ⟨hM, stdRegTetVerts M, fun _ _ hij ↦ stdRegTetVerts_dist hM hij, rfl⟩

/-- Characterizing the slice `z = 0` of `convexHull ℝ (Set.range v)` when all vertices have `z ≥ 0`
and only vertex `0` has `z = 0`. -/
private lemma convexHull_slice_z_zero_vertex {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv0 : v 0 2 = 0) (hv_pos : ∀ k : Fin 4, k ≠ 0 → 0 < v k 2)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ convexHull ℝ (Set.range v)) (hxz : x 2 = 0) :
    x = v 0 := by
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw_nonneg, hw_sum, rfl⟩ := hx
  have hzero : ∀ i ∈ s, i ≠ 0 → w i = 0 := by
    intro i hi hne
    by_contra hwi
    have hpos : 0 < w i := lt_of_le_of_ne (hw_nonneg i hi) (Ne.symm hwi)
    have hterm : 0 < w i * v i 2 := mul_pos hpos (hv_pos i hne)
    have hsum_pos : 0 < ∑ j ∈ s, w j * v j 2 := by
      refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨i, hi, hterm⟩
      by_cases hj0 : j = 0
      · subst hj0; simp [hv0]
      · exact mul_nonneg (hw_nonneg j hj) (hv_pos j hj0).le
    have hcoord : (s.affineCombination ℝ v w) 2 = ∑ j ∈ s, w j * v j 2 := by
      rw [Finset.affineCombination_eq_linear_combination s v w hw_sum]
      simp [Finset.sum_apply, smul_eq_mul]
    linarith
  have hw0 : (0 : Fin 4) ∈ s ∧ w 0 = 1 := by
    by_cases h0s : (0 : Fin 4) ∈ s
    · refine ⟨h0s, ?_⟩
      have : ∑ i ∈ s, w i = w 0 := Finset.sum_eq_single 0
        (fun i hi hne ↦ hzero i hi hne) (fun h ↦ absurd h0s h)
      linarith
    · exfalso
      have : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi ↦ hzero i hi (fun h ↦ h0s (h ▸ hi))
      linarith
  rw [Finset.affineCombination_eq_linear_combination s v w hw_sum,
    Finset.sum_eq_single 0 (fun i hi hne ↦ by rw [hzero i hi hne, zero_smul])
      (fun h ↦ absurd hw0.1 h), hw0.2, one_smul]

/-- Characterizing the slice `z = 0` of `convexHull ℝ (Set.range v)` when vertices `0, 1` have
`z = 0` and vertices `2, 3` have `z < 0`. -/
private lemma convexHull_slice_z_zero_edge {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv0 : v 0 2 = 0) (hv1 : v 1 2 = 0) (hv2 : v 2 2 < 0) (hv3 : v 3 2 < 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ convexHull ℝ (Set.range v)) (hxz : x 2 = 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • v 0 + t • v 1 := by
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw_nonneg, hw_sum, rfl⟩ := hx
  have hzero : ∀ i ∈ s, i ≠ 0 → i ≠ 1 → w i = 0 := by
    intro i hi h0 h1
    by_contra hwi
    have hpos : 0 < w i := lt_of_le_of_ne (hw_nonneg i hi) (Ne.symm hwi)
    have hvi : v i 2 < 0 := by
      fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | assumption
    have hterm : w i * v i 2 < 0 := mul_neg_of_pos_of_neg hpos hvi
    have hsum_neg : ∑ j ∈ s, w j * v j 2 < 0 := by
      have hpos' : 0 < ∑ j ∈ s, -(w j * v j 2) := by
        refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨i, hi, by linarith⟩
        fin_cases j
        · simp [hv0]
        · simp [hv1]
        · change 0 ≤ -(w 2 * v 2 2)
          nlinarith [hw_nonneg 2 hj, hv2]
        · change 0 ≤ -(w 3 * v 3 2)
          nlinarith [hw_nonneg 3 hj, hv3]
      rw [Finset.sum_neg_distrib] at hpos'
      linarith
    have hcoord : (s.affineCombination ℝ v w) 2 = ∑ j ∈ s, w j * v j 2 := by
      rw [Finset.affineCombination_eq_linear_combination s v w hw_sum]
      simp [Finset.sum_apply, smul_eq_mul]
    linarith
  let w0 : ℝ := if (0 : Fin 4) ∈ s then w 0 else 0
  let w1 : ℝ := if (1 : Fin 4) ∈ s then w 1 else 0
  have hw0_nn : 0 ≤ w0 := by
    dsimp only [w0]; split_ifs with h
    · exact hw_nonneg 0 h
    · exact le_rfl
  have hw1_nn : 0 ≤ w1 := by
    dsimp only [w1]; split_ifs with h
    · exact hw_nonneg 1 h
    · exact le_rfl
  have hsum01 : w0 + w1 = 1 := by
    have hdecomp : ∑ i ∈ s, w i = w0 + w1 := by
      have : ∑ i ∈ s, w i = ∑ i ∈ (Finset.univ : Finset (Fin 4)), if i ∈ s then w i else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext i; simp
      rw [this, Fin.sum_univ_four]
      have h2 : (if (2 : Fin 4) ∈ s then w 2 else 0) = 0 := by
        split_ifs with h
        · exact hzero 2 h (by decide) (by decide)
        · rfl
      have h3 : (if (3 : Fin 4) ∈ s then w 3 else 0) = 0 := by
        split_ifs with h
        · exact hzero 3 h (by decide) (by decide)
        · rfl
      rw [h2, h3]; simp [w0, w1]
    linarith
  refine ⟨w1, hw1_nn, by linarith, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination s v w hw_sum]
  have hlin : ∑ i ∈ s, w i • v i = w0 • v 0 + w1 • v 1 := by
    have : ∑ i ∈ s, w i • v i =
        ∑ i ∈ (Finset.univ : Finset (Fin 4)), if i ∈ s then w i • v i else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext i; simp
    rw [this, Fin.sum_univ_four]
    have h2 : (if (2 : Fin 4) ∈ s then w 2 • v 2 else 0) = 0 := by
      split_ifs with h
      · rw [hzero 2 h (by decide) (by decide), zero_smul]
      · rfl
    have h3 : (if (3 : Fin 4) ∈ s then w 3 • v 3 else 0) = 0 := by
      split_ifs with h
      · rw [hzero 3 h (by decide) (by decide), zero_smul]
      · rfl
    rw [h2, h3, add_zero, add_zero]
    have h0' : (if (0 : Fin 4) ∈ s then w 0 • v 0 else 0) = w0 • v 0 := by
      dsimp only [w0]; split_ifs <;> simp
    have h1' : (if (1 : Fin 4) ∈ s then w 1 • v 1 else 0) = w1 • v 1 := by
      dsimp only [w1]; split_ifs <;> simp
    rw [h0', h1']
  rw [hlin, show w0 = 1 - w1 by linarith]

/-- Common clipping helper: given integer Elekes points and lines in `ℝ²`, there exists a single
length `M > 0` and segments `[u_j, v_j]` of exact length `M` on line `j` covering every incident
point `p_i`. -/
private lemma exists_clipped_elekes_segments (m : ℕ) (hm : 1 ≤ m) :
    ∃ (px py : Fin m → ℤ) (la lb lc : Fin m → ℤ) (M : ℝ)
      (ux uy vx vy : Fin m → ℝ),
      0 < M ∧
      (∀ i₁ i₂, px i₁ = px i₂ → py i₁ = py i₂ → i₁ = i₂) ∧
      (∀ j, la j ≠ 0 ∨ lb j ≠ 0) ∧
      (∀ j₁ j₂,
        ({p : Fin 2 → ℝ | (la j₁ : ℝ) * p 0 + (lb j₁ : ℝ) * p 1 = (lc j₁ : ℝ)}) =
        ({p : Fin 2 → ℝ | (la j₂ : ℝ) * p 0 + (lb j₂ : ℝ) * p 1 = (lc j₂ : ℝ)}) →
        j₁ = j₂) ∧
      (∀ j, (vx j - ux j) ^ 2 + (vy j - uy j) ^ 2 = M ^ 2) ∧
      (∀ i j,
        (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
          (px i : ℝ) = (1 - t) * ux j + t * vx j ∧
          (py i : ℝ) = (1 - t) * uy j + t * vy j) ↔
        la j * px i + lb j * py i = lc j) ∧
      ((1 / 16 : ℝ) ^ ((4 : ℝ) / 3)) * (m : ℝ) ^ ((4 : ℝ) / 3) ≤
        ((((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m))).filter
          fun p ↦ la p.2 * px p.1 + lb p.2 * py p.1 = lc p.2).card : ℝ) := by
  obtain ⟨px, py, la, lb, lc, hp_inj, hne0, hL_inj, _, hinc⟩ := exists_elekes_int_grid m hm
  let R : ℝ := (Finset.univ.sup fun i : Fin m ↦ (px i).natAbs + (py i).natAbs : ℕ) + 2
  let M : ℝ := 4 * R + 2
  have hM_pos : 0 < M := by positivity
  let norm2 : Fin m → ℝ := fun j ↦ (la j : ℝ) ^ 2 + (lb j : ℝ) ^ 2
  have hnorm2_pos : ∀ j : Fin m, 0 < norm2 j := by
    intro j
    rcases hne0 j with h | h
    · have : (la j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h; dsimp only [norm2]; positivity
    · have : (lb j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h; dsimp only [norm2]; positivity
  let dx : Fin m → ℝ := fun j ↦ -(lb j : ℝ) / Real.sqrt (norm2 j)
  let dy : Fin m → ℝ := fun j ↦ (la j : ℝ) / Real.sqrt (norm2 j)
  let bx : Fin m → ℝ := fun j ↦ (lc j : ℝ) * (la j : ℝ) / norm2 j
  let by_ : Fin m → ℝ := fun j ↦ (lc j : ℝ) * (lb j : ℝ) / norm2 j
  let ux : Fin m → ℝ := fun j ↦ bx j - (M / 2) * dx j
  let uy : Fin m → ℝ := fun j ↦ by_ j - (M / 2) * dy j
  let vx : Fin m → ℝ := fun j ↦ bx j + (M / 2) * dx j
  let vy : Fin m → ℝ := fun j ↦ by_ j + (M / 2) * dy j
  refine ⟨px, py, la, lb, lc, M, ux, uy, vx, vy, hM_pos, hp_inj, hne0, hL_inj, ?_, ?_, hinc⟩
  · intro j
    have hsq : (Real.sqrt (norm2 j)) ^ 2 = norm2 j := Real.sq_sqrt (hnorm2_pos j).le
    have hrt : Real.sqrt (norm2 j) ≠ 0 := (Real.sqrt_pos.mpr (hnorm2_pos j)).ne'
    have hunit : dx j ^ 2 + dy j ^ 2 = 1 := by
      dsimp only [dx, dy, norm2] at *
      field_simp [hrt]; nlinarith [hsq]
    dsimp only [ux, uy, vx, vy]
    linear_combination M ^ 2 * hunit
  · intro i j
    have hnorm : norm2 j ≠ 0 := (hnorm2_pos j).ne'
    have hrt : Real.sqrt (norm2 j) ≠ 0 := (Real.sqrt_pos.mpr (hnorm2_pos j)).ne'
    have hsq : (Real.sqrt (norm2 j)) ^ 2 = norm2 j := Real.sq_sqrt (hnorm2_pos j).le
    constructor
    · rintro ⟨t, _, _, htx, hty⟩
      have hlin : (la j : ℝ) * (px i : ℝ) + (lb j : ℝ) * (py i : ℝ) = (lc j : ℝ) := by
        rw [htx, hty]
        dsimp only [ux, uy, vx, vy, bx, by_, dx, dy, norm2] at *
        field_simp [hnorm, hrt]
        ring
      exact_mod_cast hlin
    · intro hinc_ij
      have hinc_r : (la j : ℝ) * (px i : ℝ) + (lb j : ℝ) * (py i : ℝ) = (lc j : ℝ) := by
        exact_mod_cast hinc_ij
      set s := (px i : ℝ) * dx j + (py i : ℝ) * dy j
      have hpx_eq : (px i : ℝ) = bx j + s * dx j := by
        dsimp only [s, bx, dx, dy]
        rw [← hinc_r]
        field_simp [hnorm, hrt]
        ring_nf; rw [hsq]; dsimp only [norm2]; ring
      have hpy_eq : (py i : ℝ) = by_ j + s * dy j := by
        dsimp only [s, by_, dx, dy]
        rw [← hinc_r]
        field_simp [hnorm, hrt]
        ring_nf; rw [hsq]; dsimp only [norm2]; ring
      have hunit : dx j ^ 2 + dy j ^ 2 = 1 := by
        dsimp only [dx, dy, norm2] at *; field_simp [hrt]; nlinarith [hsq]
      have hdx_le : |dx j| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (dy j)]
      have hdy_le : |dy j| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (dx j)]
      have hxy_le : |(px i : ℝ)| + |(py i : ℝ)| ≤ R := by
        have h1 : (px i).natAbs + (py i).natAbs ≤
            Finset.univ.sup fun i' : Fin m ↦ (px i').natAbs + (py i').natAbs :=
          Finset.le_sup (f := fun i' : Fin m ↦ (px i').natAbs + (py i').natAbs)
            (Finset.mem_univ i)
        have ha : |(px i : ℝ)| = ((px i).natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have hb : |(py i : ℝ)| = ((py i).natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [ha, hb]; dsimp only [R]
        have : (((px i).natAbs + (py i).natAbs : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h1
        push_cast at this; linarith
      have hs_abs : |s| ≤ M / 2 := by
        calc |s| ≤ |(px i : ℝ) * dx j| + |(py i : ℝ) * dy j| := abs_add_le _ _
          _ = |(px i : ℝ)| * |dx j| + |(py i : ℝ)| * |dy j| := by rw [abs_mul, abs_mul]
          _ ≤ |(px i : ℝ)| * 1 + |(py i : ℝ)| * 1 := by
              nlinarith [abs_nonneg (px i : ℝ), abs_nonneg (py i : ℝ)]
          _ ≤ R := by linarith
          _ ≤ M / 2 := by dsimp only [M]; linarith [show (0 : ℝ) ≤ R by positivity]
      have hs_b := abs_le.mp hs_abs
      refine ⟨(s + M / 2) / M, div_nonneg (by linarith) hM_pos.le, ?_, ?_, ?_⟩
      · rw [div_le_one hM_pos]; linarith
      · dsimp only [ux, vx]; rw [hpx_eq]; field_simp [hM_pos.ne']; ring
      · dsimp only [uy, vy]; rw [hpy_eq]; field_simp [hM_pos.ne']; ring

private noncomputable def tetRedIso (x y : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) :=
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  affineIsom3
    ![1 / Real.sqrt 3, 0, Real.sqrt 2 / Real.sqrt 3]
    ![0, 1, 0]
    ![Real.sqrt 2 / Real.sqrt 3, 0, -1 / Real.sqrt 3]
    ![x, y, 0]
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]; field_simp [hrt3]; nlinarith [hsq2, hsq3])
    (by norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]; field_simp [hrt3]; nlinarith [hsq2, hsq3])
    (by norm_num)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]; ring)
    (by norm_num)

private noncomputable def tetBlueIsoSeg {M ux uy vx vy : ℝ} (hM : 0 < M)
    (hlen : (vx - ux) ^ 2 + (vy - uy) ^ 2 = M ^ 2) :
    EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) :=
  let cx : ℝ := (vx - ux) / M
  let cy : ℝ := (vy - uy) / M
  have hunit : cx ^ 2 + cy ^ 2 = 1 := by
    dsimp only [cx, cy]; field_simp [hM.ne']; exact hlen
  affineIsom3
    ![cx, -cy, 0]
    ![cy, cx, 0]
    ![0, 0, 1]
    ![ux, uy, 0]
    (by simp; nlinarith [hunit])
    (by simp; nlinarith [hunit])
    (by norm_num)
    (by simp; ring)
    (by simp)
    (by simp)

private noncomputable def tetBlueIsoIdle (M : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) :=
  affineIsom3
    ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] ![0, 0, -2 * M]
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Lemma 5.3(c) — Congruent regular tetrahedra** (`lem:K22`, `main.tex:851`): there exists a
constant `c > 0` such that for every `n ≥ 2`, there exist `n` red/blue congruent regular tetrahedra
in `ℝ³` (of common side length `M > 0`, all congruent to a single regular tetrahedron) whose
bipartite intersection graph is `K_{2,2}`-free and has at least `c * n^{4/3}` edges. -/
theorem lem_K22_c_tetrahedra :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (n₁ n₂ : ℕ) (_ : n₁ + n₂ = n) (M : ℝ)
        (R : Fin n₁ → Set (EuclideanSpace ℝ (Fin 3)))
        (B : Fin n₂ → Set (EuclideanSpace ℝ (Fin 3))),
        0 < M ∧
        (∀ i, IsRegularTetrahedron M (R i)) ∧
        (∀ j, IsRegularTetrahedron M (B j)) ∧
        (∀ i, IsCongruent (geomSimplex (stdRegTetVerts M)) (R i)) ∧
        (∀ j, IsCongruent (geomSimplex (stdRegTetVerts M)) (B j)) ∧
        IsK22Free (bipartiteIntersectionGraph R B) ∧
        c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤
          ((bipartiteIntersectionGraph R B).edgeSet.ncard : ℝ) := by
  refine ⟨(1 / 48 : ℝ) ^ ((4 : ℝ) / 3), by positivity, fun n hn ↦ ?_⟩
  let m : ℕ := n / 2
  have hm : 1 ≤ m := by omega
  obtain ⟨px, py, la, lb, lc, M, ux, uy, vx, vy, hM, hp_inj, hne0, hL_inj, hlen, hseg, hinc⟩ :=
    exists_clipped_elekes_segments m hm
  let n₁ : ℕ := m
  let n₂ : ℕ := n - m
  have hn12 : n₁ + n₂ = n := by omega
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let redIso : Fin n₁ → (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) := fun i ↦
    tetRedIso (px i : ℝ) (py i : ℝ)
  let blueIso : Fin n₂ → (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) := fun j ↦
    if hj : j.1 < m then tetBlueIsoSeg hM (hlen ⟨j.1, hj⟩) else tetBlueIsoIdle M
  let R : Fin n₁ → Set (EuclideanSpace ℝ (Fin 3)) := fun i ↦
    redIso i '' geomSimplex (stdRegTetVerts M)
  let B : Fin n₂ → Set (EuclideanSpace ℝ (Fin 3)) := fun j ↦
    blueIso j '' geomSimplex (stdRegTetVerts M)
  have hR_img : ∀ i, R i = geomSimplex (redIso i ∘ stdRegTetVerts M) := fun i ↦ by
    dsimp only [R, redIso, tetRedIso]
    exact affineIsom3_image_geomSimplex _ _ _ _ _ _ _ _ _ _ (stdRegTetVerts M)
  have hB_img : ∀ j, B j = geomSimplex (blueIso j ∘ stdRegTetVerts M) := fun j ↦ by
    dsimp only [B, blueIso]; split_ifs
    · dsimp only [tetBlueIsoSeg]
      exact affineIsom3_image_geomSimplex _ _ _ _ _ _ _ _ _ _ (stdRegTetVerts M)
    · dsimp only [tetBlueIsoIdle]
      exact affineIsom3_image_geomSimplex _ _ _ _ _ _ _ _ _ _ (stdRegTetVerts M)
  let projZ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hR_v0 : ∀ i : Fin n₁, (redIso i ∘ stdRegTetVerts M) 0 = mkE3 (px i : ℝ) (py i : ℝ) 0 := by
    intro i; ext r; fin_cases r <;> simp [redIso, tetRedIso, affineIsom3_apply, stdRegTetVerts,
      mkE3]
  have hR_vpos : ∀ (i : Fin n₁) (k : Fin 4), k ≠ 0 → 0 < (redIso i ∘ stdRegTetVerts M) k 2 := by
    intro i k hk
    fin_cases k
    · exact absurd rfl hk
    · change 0 < (redIso i ∘ stdRegTetVerts M) 1 2
      have hval : (redIso i ∘ stdRegTetVerts M) 1 2 = Real.sqrt 2 / Real.sqrt 3 * M := by
        simp [stdRegTetVerts, redIso, tetRedIso, affineIsom3_apply, mkE3]
      rw [hval]; positivity
    · change 0 < (redIso i ∘ stdRegTetVerts M) 2 2
      have hval : (redIso i ∘ stdRegTetVerts M) 2 2 =
          Real.sqrt 2 / Real.sqrt 3 * (M / 2) + -1 / Real.sqrt 3 * (-M / Real.sqrt 2) := by
        simp [stdRegTetVerts, redIso, tetRedIso, affineIsom3_apply, mkE3]
      have h1 : Real.sqrt 2 / Real.sqrt 3 * (M / 2) + -1 / Real.sqrt 3 * (-M / Real.sqrt 2) =
          M * Real.sqrt 2 / Real.sqrt 3 := by
        field_simp [hrt2, hrt3]; nlinarith [hsq2]
      rw [hval, h1]; positivity
    · change 0 < (redIso i ∘ stdRegTetVerts M) 3 2
      have hval : (redIso i ∘ stdRegTetVerts M) 3 2 =
          Real.sqrt 2 / Real.sqrt 3 * (M / 2) + -1 / Real.sqrt 3 * (-M / Real.sqrt 2) := by
        simp [stdRegTetVerts, redIso, tetRedIso, affineIsom3_apply, mkE3]
      have h1 : Real.sqrt 2 / Real.sqrt 3 * (M / 2) + -1 / Real.sqrt 3 * (-M / Real.sqrt 2) =
          M * Real.sqrt 2 / Real.sqrt 3 := by
        field_simp [hrt2, hrt3]; nlinarith [hsq2]
      rw [hval, h1]; positivity
  have hR_z : ∀ (i : Fin n₁) (x : EuclideanSpace ℝ (Fin 3)), x ∈ R i → 0 ≤ x 2 := by
    intro i x hx
    rw [hR_img] at hx
    exact convexHull_range_le_linear _ projZ (fun k ↦ by
      by_cases hk : k = 0
      · subst hk; change 0 ≤ (redIso i ∘ stdRegTetVerts M) 0 2; rw [hR_v0]; simp
      · exact (hR_vpos i k hk).le) hx
  have hR_z0 : ∀ (i : Fin n₁) (x : EuclideanSpace ℝ (Fin 3)),
      x ∈ R i → x 2 = 0 → x = mkE3 (px i : ℝ) (py i : ℝ) 0 := by
    intro i x hx hxz
    rw [hR_img] at hx
    have hx_eq := convexHull_slice_z_zero_vertex (by rw [hR_v0]; simp) (hR_vpos i) hx hxz
    rwa [hR_v0] at hx_eq
  have hnegM : -M / Real.sqrt 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg 2)
  have hposM : 0 ≤ M / Real.sqrt 2 := by positivity
  have hB_z : ∀ (j : Fin n₂) (x : EuclideanSpace ℝ (Fin 3)), x ∈ B j → x 2 ≤ 0 := by
    intro j x hx
    rw [hB_img] at hx
    exact convexHull_range_linear_le _ projZ (fun k ↦ by
      change (blueIso j (stdRegTetVerts M k)) 2 ≤ 0
      dsimp only [blueIso]
      split_ifs <;>
        (fin_cases k <;>
          simp [tetBlueIsoSeg, tetBlueIsoIdle, stdRegTetVerts, affineIsom3_apply, mkE3] <;>
          linarith)) hx
  have hRB_iff : ∀ (i : Fin n₁) (j : Fin n₂),
      (R i ∩ B j).Nonempty ↔
        ∃ hj : j.1 < m, la ⟨j.1, hj⟩ * px i + lb ⟨j.1, hj⟩ * py i = lc ⟨j.1, hj⟩ := by
    intro i j
    constructor
    · rintro ⟨x, hxR, hxB⟩
      have hz0 : x 2 = 0 := le_antisymm (hB_z j x hxB) (hR_z i x hxR)
      have hx_eq : x = mkE3 (px i : ℝ) (py i : ℝ) 0 := hR_z0 i x hxR hz0
      by_cases hj : j.1 < m
      · refine ⟨hj, ?_⟩
        rw [hB_img] at hxB
        have hv0 : (blueIso j ∘ stdRegTetVerts M) 0 = mkE3 (ux ⟨j.1, hj⟩) (uy ⟨j.1, hj⟩) 0 := by
          ext r; fin_cases r <;>
            simp [blueIso, hj, tetBlueIsoSeg, affineIsom3_apply, stdRegTetVerts, mkE3]
        have hv1 : (blueIso j ∘ stdRegTetVerts M) 1 = mkE3 (vx ⟨j.1, hj⟩) (vy ⟨j.1, hj⟩) 0 := by
          ext r; fin_cases r <;>
            simp [blueIso, hj, tetBlueIsoSeg, affineIsom3_apply, stdRegTetVerts, mkE3] <;>
            field_simp [hM.ne'] <;> ring
        have hv2 : (blueIso j ∘ stdRegTetVerts M) 2 2 < 0 := by
          have hval : (blueIso j ∘ stdRegTetVerts M) 2 2 = -M / Real.sqrt 2 := by
            simp [stdRegTetVerts, blueIso, hj, tetBlueIsoSeg, affineIsom3_apply, mkE3]
          rw [hval]
          exact div_neg_of_neg_of_pos (by linarith) (by positivity)
        have hv3 : (blueIso j ∘ stdRegTetVerts M) 3 2 < 0 := by
          have hval : (blueIso j ∘ stdRegTetVerts M) 3 2 = -M / Real.sqrt 2 := by
            simp [stdRegTetVerts, blueIso, hj, tetBlueIsoSeg, affineIsom3_apply, mkE3]
          rw [hval]
          exact div_neg_of_neg_of_pos (by linarith) (by positivity)
        obtain ⟨t, ht0, ht1, ht_eq⟩ := convexHull_slice_z_zero_edge
          (by rw [hv0]; simp) (by rw [hv1]; simp) hv2 hv3 hxB hz0
        rw [hx_eq, hv0, hv1] at ht_eq
        refine (hseg i ⟨j.1, hj⟩).mp ⟨t, ht0, ht1, ?_, ?_⟩
        · simpa [mkE3] using congrFun (congrArg WithLp.ofLp ht_eq) 0
        · simpa [mkE3] using congrFun (congrArg WithLp.ofLp ht_eq) 1
      · exfalso
        rw [hB_img] at hxB
        have hlt : x 2 ≤ -2 * M := convexHull_range_linear_le _ projZ (fun k ↦ by
          change (blueIso j (stdRegTetVerts M k)) 2 ≤ -2 * M
          fin_cases k <;>
            simp [blueIso, hj, tetBlueIsoIdle, affineIsom3_apply, stdRegTetVerts, mkE3] <;>
            linarith) hxB
        linarith
    · rintro ⟨hj, hinc_ij⟩
      obtain ⟨t, ht0, ht1, htx, hty⟩ := (hseg i ⟨j.1, hj⟩).mpr hinc_ij
      refine ⟨mkE3 (px i : ℝ) (py i : ℝ) 0, ?_, ?_⟩
      · rw [hR_img]
        apply subset_convexHull
        refine ⟨0, ?_⟩
        ext r; fin_cases r <;>
          simp [redIso, tetRedIso, affineIsom3_apply, stdRegTetVerts, mkE3]
      · rw [hB_img]
        have hv0 : mkE3 (ux ⟨j.1, hj⟩) (uy ⟨j.1, hj⟩) 0 ∈
            geomSimplex (blueIso j ∘ stdRegTetVerts M) := by
          apply subset_convexHull; refine ⟨0, ?_⟩
          ext r; fin_cases r <;>
            simp [blueIso, hj, tetBlueIsoSeg, affineIsom3_apply, stdRegTetVerts, mkE3]
        have hv1 : mkE3 (vx ⟨j.1, hj⟩) (vy ⟨j.1, hj⟩) 0 ∈
            geomSimplex (blueIso j ∘ stdRegTetVerts M) := by
          apply subset_convexHull; refine ⟨1, ?_⟩
          ext r; fin_cases r <;>
            simp [blueIso, hj, tetBlueIsoSeg, affineIsom3_apply, stdRegTetVerts, mkE3] <;>
            field_simp [hM.ne'] <;> ring
        have hp_eq : mkE3 (px i : ℝ) (py i : ℝ) 0 =
            (1 - t) • mkE3 (ux ⟨j.1, hj⟩) (uy ⟨j.1, hj⟩) 0 +
            t • mkE3 (vx ⟨j.1, hj⟩) (vy ⟨j.1, hj⟩) 0 := by
          ext r; fin_cases r <;> simp [mkE3, htx, hty]
        rw [hp_eq]
        exact convex_convexHull ℝ _ hv0 hv1 (by linarith) ht0 (by ring)
  refine ⟨n₁, n₂, hn12, M, R, B, hM,
    fun i ↦ isRegularTetrahedron_of_eq_geomSimplex hM (redIso i) (hR_img i),
    fun j ↦ isRegularTetrahedron_of_eq_geomSimplex hM (blueIso j) (hB_img j),
    fun i ↦ ⟨redIso i, rfl⟩, fun j ↦ ⟨blueIso j, rfl⟩, ?_, ?_⟩
  · rw [bipartiteIntersectionGraph_eq_bipartiteGraph, isK22Free_bipartiteGraph_iff]
    intro i₁ i₂ j₁ j₂ hi hj h11 h12 h21 h22
    obtain ⟨hj1, e11⟩ := (hRB_iff i₁ j₁).mp h11
    obtain ⟨hj2, e12⟩ := (hRB_iff i₁ j₂).mp h12
    obtain ⟨_, e21⟩ := (hRB_iff i₂ j₁).mp h21
    obtain ⟨_, e22⟩ := (hRB_iff i₂ j₂).mp h22
    let jj₁ : Fin m := ⟨j₁.1, hj1⟩
    let jj₂ : Fin m := ⟨j₂.1, hj2⟩
    have hjj : jj₁ ≠ jj₂ := fun h ↦ hj (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    have h1nz : (la jj₁ : ℝ) ≠ 0 ∨ (lb jj₁ : ℝ) ≠ 0 :=
      (hne0 jj₁).elim (fun h ↦ Or.inl (Int.cast_ne_zero.mpr h))
        (fun h ↦ Or.inr (Int.cast_ne_zero.mpr h))
    have h2nz : (la jj₂ : ℝ) ≠ 0 ∨ (lb jj₂ : ℝ) ≠ 0 :=
      (hne0 jj₂).elim (fun h ↦ Or.inl (Int.cast_ne_zero.mpr h))
        (fun h ↦ Or.inr (Int.cast_ne_zero.mpr h))
    have hLne : ({p : Fin 2 → ℝ | (la jj₁ : ℝ) * p 0 + (lb jj₁ : ℝ) * p 1 = (lc jj₁ : ℝ)}) ≠
        ({p : Fin 2 → ℝ | (la jj₂ : ℝ) * p 0 + (lb jj₂ : ℝ) * p 1 = (lc jj₂ : ℝ)}) :=
      fun h ↦ hjj (hL_inj jj₁ jj₂ h)
    have hpeq := line2D_inter_subsingleton h1nz h2nz hLne
      (p₁ := ![(px i₁ : ℝ), (py i₁ : ℝ)]) (p₂ := ![(px i₂ : ℝ), (py i₂ : ℝ)])
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact_mod_cast e11)
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact_mod_cast e12)
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact_mod_cast e21)
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact_mod_cast e22)
    have h0 : (px i₁ : ℝ) = (px i₂ : ℝ) := congrFun hpeq 0
    have h1 : (py i₁ : ℝ) = (py i₂ : ℝ) := congrFun hpeq 1
    exact hi (hp_inj i₁ i₂ (Int.cast_injective h0) (Int.cast_injective h1))
  · classical
    rw [bipartiteIntersectionGraph_eq_bipartiteGraph, bipartiteGraph_edgeSet_ncard]
    let incSet := (((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m))).filter
      fun p ↦ la p.2 * px p.1 + lb p.2 * py p.1 = lc p.2)
    let emb : Fin m × Fin m → Fin n₁ × Fin n₂ := fun ⟨i, j⟩ ↦ (i, ⟨j.1, by omega⟩)
    have hemb_inj : Set.InjOn emb incSet := by
      rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      simp only [emb, Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext h.2)
    have hemb_mem : ∀ p ∈ incSet, emb p ∈
        (((Finset.univ : Finset (Fin n₁)) ×ˢ (Finset.univ : Finset (Fin n₂))).filter
          fun q ↦ (R q.1 ∩ B q.2).Nonempty) := by
      rintro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, emb]
      exact (hRB_iff i ⟨j.1, by omega⟩).mpr ⟨j.2, (Finset.mem_filter.mp hij).2⟩
    have hcard_le := Finset.card_le_card_of_injOn emb hemb_mem hemb_inj
    have hn_le_3m : (n : ℝ) ≤ 3 * (m : ℝ) := by
      have : n ≤ 3 * m := by omega
      exact_mod_cast this
    have h48_le : (1 / 48 : ℝ) * (n : ℝ) ≤ (1 / 16 : ℝ) * (m : ℝ) := by linarith only [hn_le_3m]
    calc (1 / 48 : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3)
        = ((1 / 48 : ℝ) * (n : ℝ)) ^ ((4 : ℝ) / 3) :=
          (Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)).symm
      _ ≤ ((1 / 16 : ℝ) * (m : ℝ)) ^ ((4 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) h48_le (by norm_num)
      _ = (1 / 16 : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((4 : ℝ) / 3) :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)
      _ ≤ (incSet.card : ℝ) := hinc
      _ ≤ _ := by exact_mod_cast hcard_le

/-- **Lemma 5.3(c) — Congruent non-axis-aligned cubes** (`lem:K22`, `main.tex:851`): there exists a
constant `c > 0` such that for every `n ≥ 2`, there exist `n` red/blue congruent cubes of common
side length `M > 0` in `ℝ³` whose bipartite intersection graph is `K_{2,2}`-free and has at least
`c * n^{4/3}` edges. -/
theorem lem_K22_c_cubes :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (n₁ n₂ : ℕ) (_ : n₁ + n₂ = n) (M : ℝ)
        (R : Fin n₁ → Set (EuclideanSpace ℝ (Fin 3)))
        (B : Fin n₂ → Set (EuclideanSpace ℝ (Fin 3))),
        0 < M ∧
        (∀ i, IsCongruentCube M (R i)) ∧
        (∀ j, IsCongruentCube M (B j)) ∧
        IsK22Free (bipartiteIntersectionGraph R B) ∧
        c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤
          ((bipartiteIntersectionGraph R B).edgeSet.ncard : ℝ) := by
  refine ⟨(1 / 48 : ℝ) ^ ((4 : ℝ) / 3), by positivity, fun n hn ↦ ?_⟩
  let m : ℕ := n / 2
  have hm : 1 ≤ m := by omega
  obtain ⟨px, py, la, lb, lc, M, ux, uy, vx, vy, hM, hp_inj, hne0, hL_inj, hlen, hseg, hinc⟩ :=
    exists_clipped_elekes_segments m hm
  let n₁ : ℕ := m
  let n₂ : ℕ := n - m
  have hn12 : n₁ + n₂ = n := by omega
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrt6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let redIso : Fin n₁ → (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) := fun i ↦
    affineIsom3
      ![1 / Real.sqrt 2, -1 / Real.sqrt 2, 0]
      ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -2 / Real.sqrt 6]
      ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
      ![(px i : ℝ), (py i : ℝ), 0]
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]; field_simp [hrt2]; nlinarith [hsq2])
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]; field_simp [hrt6]; nlinarith [hsq6])
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]; field_simp [hrt3]; nlinarith [hsq3])
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]; ring)
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]; ring)
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]; ring)
  let blueIso : Fin n₂ → (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) := fun j ↦
    if hj : j.1 < m then
      let jj : Fin m := ⟨j.1, hj⟩
      let cx : ℝ := (vx jj - ux jj) / M
      let cy : ℝ := (vy jj - uy jj) / M
      have hunit : cx ^ 2 + cy ^ 2 = 1 := by
        dsimp only [cx, cy]; field_simp [hM.ne']; exact hlen jj
      affineIsom3
        ![cx, -cy / Real.sqrt 2, cy / Real.sqrt 2]
        ![cy, cx / Real.sqrt 2, -cx / Real.sqrt 2]
        ![0, -1 / Real.sqrt 2, -1 / Real.sqrt 2]
        ![ux jj, uy jj, 0]
        (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons]; field_simp [hrt2]; ring_nf; rw [hsq2]
            linear_combination 2 * hunit)
        (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons]; field_simp [hrt2]; ring_nf; rw [hsq2]
            linear_combination 2 * hunit)
        (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons]; field_simp [hrt2]; rw [hsq2]; ring)
        (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons]; field_simp [hrt2]; rw [hsq2]; ring)
        (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons]; ring)
        (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons]; ring)
    else
      affineIsom3
        ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] ![0, 0, -2 * M]
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let R : Fin n₁ → Set (EuclideanSpace ℝ (Fin 3)) := fun i ↦ redIso i '' stdCube3 M
  let B : Fin n₂ → Set (EuclideanSpace ℝ (Fin 3)) := fun j ↦ blueIso j '' stdCube3 M
  have hRB_iff : ∀ (i : Fin n₁) (j : Fin n₂),
      (R i ∩ B j).Nonempty ↔
        ∃ hj : j.1 < m, la ⟨j.1, hj⟩ * px i + lb ⟨j.1, hj⟩ * py i = lc ⟨j.1, hj⟩ := by
    intro i j
    constructor
    · rintro ⟨x, ⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
      have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2
      have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2
      have haz : 0 ≤ redIso i a 2 := by
        have heq : redIso i a 2 =
            (Real.sqrt 3)⁻¹ * a 0 + (Real.sqrt 3)⁻¹ * a 1 + (Real.sqrt 3)⁻¹ * a 2 := by
          simp [redIso, affineIsom3_apply, mkE3]
        rw [heq]
        have ha0' := ha0.1; have ha1' := ha1.1; have ha2' := ha2.1
        positivity
      by_cases hj : j.1 < m
      · refine ⟨hj, ?_⟩
        have hbz : blueIso j b 2 ≤ 0 := by
          have heq : blueIso j b 2 = -1 / Real.sqrt 2 * b 1 + -1 / Real.sqrt 2 * b 2 := by
            simp [blueIso, hj, affineIsom3_apply, mkE3]
          rw [heq]
          have hneg : -1 / Real.sqrt 2 ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg 2)
          have hb1' := hb1.1; have hb2' := hb2.1
          nlinarith
        have hzeq : redIso i a 2 = blueIso j b 2 := congrFun (congrArg WithLp.ofLp hba.symm) 2
        have haz0 : redIso i a 2 = 0 := le_antisymm (hzeq.trans_le hbz) haz
        have hbz0 : blueIso j b 2 = 0 := hzeq.symm.trans haz0
        have haz0' : (Real.sqrt 3)⁻¹ * a 0 + (Real.sqrt 3)⁻¹ * a 1 + (Real.sqrt 3)⁻¹ * a 2 = 0 := by
          simpa [redIso, affineIsom3_apply, mkE3] using haz0
        have hbz0' : -1 / Real.sqrt 2 * b 1 + -1 / Real.sqrt 2 * b 2 = 0 := by
          simpa [blueIso, hj, affineIsom3_apply, mkE3] using hbz0
        have ha_sum : a 0 + a 1 + a 2 = 0 := by
          have : (a 0 + a 1 + a 2) / Real.sqrt 3 = 0 := by
            calc (a 0 + a 1 + a 2) / Real.sqrt 3
                = (Real.sqrt 3)⁻¹ * a 0 + (Real.sqrt 3)⁻¹ * a 1 + (Real.sqrt 3)⁻¹ * a 2 := by
                  ring
              _ = 0 := haz0'
          exact (div_eq_zero_iff.mp this).resolve_right hrt3
        have ha0z : a 0 = 0 := by linarith
        have ha1z : a 1 = 0 := by linarith
        have ha2z : a 2 = 0 := by linarith
        have hb_sum : b 1 + b 2 = 0 := by
          have : (b 1 + b 2) / Real.sqrt 2 = 0 := by
            calc (b 1 + b 2) / Real.sqrt 2
                = -(-1 / Real.sqrt 2 * b 1 + -1 / Real.sqrt 2 * b 2) := by ring
              _ = 0 := by rw [hbz0', neg_zero]
          exact (div_eq_zero_iff.mp this).resolve_right hrt2
        have hb1z : b 1 = 0 := by linarith
        have hb2z : b 2 = 0 := by linarith
        have hx0 : (vx ⟨j.1, hj⟩ - ux ⟨j.1, hj⟩) / M * b 0 + ux ⟨j.1, hj⟩ = (px i : ℝ) := by
          have h := congrFun (congrArg WithLp.ofLp hba) 0
          simpa [redIso, blueIso, hj, affineIsom3_apply, mkE3, ha0z, ha1z, ha2z, hb1z, hb2z] using h
        have hx1 : (vy ⟨j.1, hj⟩ - uy ⟨j.1, hj⟩) / M * b 0 + uy ⟨j.1, hj⟩ = (py i : ℝ) := by
          have h := congrFun (congrArg WithLp.ofLp hba) 1
          simpa [redIso, blueIso, hj, affineIsom3_apply, mkE3, ha0z, ha1z, ha2z, hb1z, hb2z] using h
        refine (hseg i ⟨j.1, hj⟩).mp ⟨b 0 / M, div_nonneg hb0.1 hM.le,
          (div_le_one hM).mpr hb0.2, ?_, ?_⟩
        · rw [← hx0]; field_simp [hM.ne']; ring
        · rw [← hx1]; field_simp [hM.ne']; ring
      · exfalso
        have hbz : blueIso j b 2 ≤ -M := by
          have heq : blueIso j b 2 = b 2 + -(2 * M) := by
            simp [blueIso, hj, affineIsom3_apply, mkE3]
          linarith
        have hzeq : redIso i a 2 = blueIso j b 2 := congrFun (congrArg WithLp.ofLp hba.symm) 2
        linarith
    · rintro ⟨hj, hinc_ij⟩
      obtain ⟨t, ht0, ht1, htx, hty⟩ := (hseg i ⟨j.1, hj⟩).mpr hinc_ij
      refine ⟨mkE3 (px i : ℝ) (py i : ℝ) 0, ?_, ?_⟩
      · refine ⟨mkE3 0 0 0, fun k ↦ by fin_cases k <;> simp [hM.le], ?_⟩
        ext r; fin_cases r <;> simp [redIso, affineIsom3_apply, mkE3]
      · refine ⟨mkE3 (t * M) 0 0, fun k ↦ by
          fin_cases k
          · change 0 ≤ t * M ∧ t * M ≤ M; exact ⟨by positivity, by nlinarith⟩
          · change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ M; exact ⟨le_rfl, hM.le⟩
          · change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ M; exact ⟨le_rfl, hM.le⟩, ?_⟩
        ext r; fin_cases r
        · change blueIso j (mkE3 (t * M) 0 0) 0 = (px i : ℝ)
          have heq : blueIso j (mkE3 (t * M) 0 0) 0 =
              (vx ⟨j.1, hj⟩ - ux ⟨j.1, hj⟩) / M * (t * M) + ux ⟨j.1, hj⟩ := by
            simp [blueIso, hj, affineIsom3_apply, mkE3]
          rw [heq, htx]; field_simp [hM.ne']; ring
        · change blueIso j (mkE3 (t * M) 0 0) 1 = (py i : ℝ)
          have heq : blueIso j (mkE3 (t * M) 0 0) 1 =
              (vy ⟨j.1, hj⟩ - uy ⟨j.1, hj⟩) / M * (t * M) + uy ⟨j.1, hj⟩ := by
            simp [blueIso, hj, affineIsom3_apply, mkE3]
          rw [heq, hty]; field_simp [hM.ne']; ring
        · simp [blueIso, hj, affineIsom3_apply, mkE3]
  refine ⟨n₁, n₂, hn12, M, R, B, hM, fun i ↦ ⟨hM, redIso i, rfl⟩,
    fun j ↦ ⟨hM, blueIso j, rfl⟩, ?_, ?_⟩
  · rw [bipartiteIntersectionGraph_eq_bipartiteGraph, isK22Free_bipartiteGraph_iff]
    intro i₁ i₂ j₁ j₂ hi hj h11 h12 h21 h22
    obtain ⟨hj1, e11⟩ := (hRB_iff i₁ j₁).mp h11
    obtain ⟨hj2, e12⟩ := (hRB_iff i₁ j₂).mp h12
    obtain ⟨_, e21⟩ := (hRB_iff i₂ j₁).mp h21
    obtain ⟨_, e22⟩ := (hRB_iff i₂ j₂).mp h22
    let jj₁ : Fin m := ⟨j₁.1, hj1⟩
    let jj₂ : Fin m := ⟨j₂.1, hj2⟩
    have hjj : jj₁ ≠ jj₂ := fun h ↦ hj (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    have h1nz : (la jj₁ : ℝ) ≠ 0 ∨ (lb jj₁ : ℝ) ≠ 0 :=
      (hne0 jj₁).elim (fun h ↦ Or.inl (Int.cast_ne_zero.mpr h))
        (fun h ↦ Or.inr (Int.cast_ne_zero.mpr h))
    have h2nz : (la jj₂ : ℝ) ≠ 0 ∨ (lb jj₂ : ℝ) ≠ 0 :=
      (hne0 jj₂).elim (fun h ↦ Or.inl (Int.cast_ne_zero.mpr h))
        (fun h ↦ Or.inr (Int.cast_ne_zero.mpr h))
    have hLne : ({p : Fin 2 → ℝ | (la jj₁ : ℝ) * p 0 + (lb jj₁ : ℝ) * p 1 = (lc jj₁ : ℝ)}) ≠
        ({p : Fin 2 → ℝ | (la jj₂ : ℝ) * p 0 + (lb jj₂ : ℝ) * p 1 = (lc jj₂ : ℝ)}) :=
      fun h ↦ hjj (hL_inj jj₁ jj₂ h)
    have hpeq := line2D_inter_subsingleton h1nz h2nz hLne
      (p₁ := ![(px i₁ : ℝ), (py i₁ : ℝ)]) (p₂ := ![(px i₂ : ℝ), (py i₂ : ℝ)])
      (by simpa using (show (la jj₁ : ℝ) * (px i₁ : ℝ) + (lb jj₁ : ℝ) * (py i₁ : ℝ) = (lc jj₁ : ℝ)
        by exact_mod_cast e11))
      (by simpa using (show (la jj₂ : ℝ) * (px i₁ : ℝ) + (lb jj₂ : ℝ) * (py i₁ : ℝ) = (lc jj₂ : ℝ)
        by exact_mod_cast e12))
      (by simpa using (show (la jj₁ : ℝ) * (px i₂ : ℝ) + (lb jj₁ : ℝ) * (py i₂ : ℝ) = (lc jj₁ : ℝ)
        by exact_mod_cast e21))
      (by simpa using (show (la jj₂ : ℝ) * (px i₂ : ℝ) + (lb jj₂ : ℝ) * (py i₂ : ℝ) = (lc jj₂ : ℝ)
        by exact_mod_cast e22))
    have h0 : (px i₁ : ℝ) = (px i₂ : ℝ) := congrFun hpeq 0
    have h1 : (py i₁ : ℝ) = (py i₂ : ℝ) := congrFun hpeq 1
    exact hi (hp_inj i₁ i₂ (Int.cast_injective h0) (Int.cast_injective h1))
  · classical
    rw [bipartiteIntersectionGraph_eq_bipartiteGraph, bipartiteGraph_edgeSet_ncard]
    let incSet := (((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m))).filter
      fun p ↦ la p.2 * px p.1 + lb p.2 * py p.1 = lc p.2)
    let emb : Fin m × Fin m → Fin n₁ × Fin n₂ := fun ⟨i, j⟩ ↦ (i, ⟨j.1, by omega⟩)
    have hemb_inj : Set.InjOn emb incSet := by
      rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      simp only [emb, Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext h.2)
    have hemb_mem : ∀ p ∈ incSet, emb p ∈
        (((Finset.univ : Finset (Fin n₁)) ×ˢ (Finset.univ : Finset (Fin n₂))).filter
          fun q ↦ (R q.1 ∩ B q.2).Nonempty) := by
      rintro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, emb]
      exact (hRB_iff i ⟨j.1, by omega⟩).mpr ⟨j.2, (Finset.mem_filter.mp hij).2⟩
    have hcard_le := Finset.card_le_card_of_injOn emb hemb_mem hemb_inj
    have hn_le_3m : (n : ℝ) ≤ 3 * (m : ℝ) := by
      have : n ≤ 3 * m := by omega
      exact_mod_cast this
    have h48_le : (1 / 48 : ℝ) * (n : ℝ) ≤ (1 / 16 : ℝ) * (m : ℝ) := by linarith only [hn_le_3m]
    calc (1 / 48 : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3)
        = ((1 / 48 : ℝ) * (n : ℝ)) ^ ((4 : ℝ) / 3) :=
          (Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)).symm
      _ ≤ ((1 / 16 : ℝ) * (m : ℝ)) ^ ((4 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) h48_le (by norm_num)
      _ = (1 / 16 : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((4 : ℝ) / 3) :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)
      _ ≤ (incSet.card : ℝ) := hinc
      _ ≤ _ := by exact_mod_cast hcard_le

end Papers.arxiv_2504_05861
