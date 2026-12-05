module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Yu, Jiabao Jin, Xiaoyao Zhong, Peng
   Cheng, Lei Chen, Zhitao Shen, Jingkuan Song, Hengtao Shen, Xuemin Lin, "Approximate Nearest
   Neighbor Search of Large Scale Vectors on Distributed Storage", arXiv:2510.17326,
   https://arxiv.org/abs/2510.17326. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for DSANN and Point Aggregation Graphs

This module formalizes the foundational definitions and basic structural properties from
*Approximate Nearest Neighbor Search of Large Scale Vectors on Distributed Storage*
(`arXiv:2510.17326`), covering Section 2 (Table 1, Definitions 1–2, Equation (1)),
Section 4.1 (Definitions 3–4), and Section 4.3 (Definition 5).

## Main definitions

- `sqEuclideanDist`: squared Euclidean distance `δ(x, y) = dist x y ^ 2` on
  `EuclideanSpace ℝ (Fin d)` (Table 1, `main.tex:281-284`).
- `IsNearestNeighbor`: exact Nearest Neighbor Search (Definition 1, `def:nns`, `main.tex:304-308`).
- `IsApproxNearestNeighbor`: `(1 + ε)`-Approximate Nearest Neighbor Search
  (Definition 2, `def:anns`, `main.tex:315-322`).
- `IsKNearestNeighbors` and `recallAtK`: exact `k`-nearest neighbor sets and `Recall@k`
  (Section 2.1, Equation (1), `eq:recall`, `main.tex:324-334`).
- `IsProximityGraph`: Proximity Graph (PG) w.r.t. threshold `θ`
  (Definition 3, `def:pg`, `main.tex:482-490`).
- `IsPointAggregationGraph`: Point Aggregation Graph (PAG) extending a PG on `Xa ⊆ X`
  with aggregation radius `r` (Definition 4, `def:pag`, `main.tex:492-502`).
- `RngOccludes`: Relative Neighborhood Graph occlusion relation
  (Definition 5, `def:rng`, `main.tex:832-839`).

## Main results

- `exists_isNearestNeighbor`, `exists_isKNearestNeighbors`: existence of exact `1`-NN and `k`-NN
  sets in finite Euclidean datasets.
- `recallAtK_eq_div_k`, `recallAtK_le_one`, `recallAtK_eq_one_iff`: Equation (1) and bounds for
  `Recall@k`.
- `IsPointAggregationGraph.partitionList_disjoint`, `biUnion_partitionList_eq_sdiff`,
  `sum_card_partitionList`, `connected_of_isPointAggregationGraph`,
  `isPointAggregationGraph_ofAssignment`: canonical partition decomposition, connectivity transfer,
  and construction equivalence for Point Aggregation Graphs.
-/

public section

namespace Papers.arxiv_2510_17326

/-! ### Squared Euclidean Distance (Table 1, `main.tex:281-284`) -/

section Distance

variable {d : ℕ}

/-- The squared Euclidean distance `δ(x, y) = ‖x - y‖²` between vectors in `E^d`
(Table 1, `main.tex:281-284`). -/
noncomputable def sqEuclideanDist (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dist x y ^ 2

/-- Squared Euclidean distance equals the square of the Euclidean metric distance. -/
theorem sqEuclideanDist_eq_dist_sq (x y : EuclideanSpace ℝ (Fin d)) :
    sqEuclideanDist x y = dist x y ^ 2 := by
  rfl

/-- Squared Euclidean distance equals the squared Euclidean norm of the difference. -/
theorem sqEuclideanDist_eq_norm_sq (x y : EuclideanSpace ℝ (Fin d)) :
    sqEuclideanDist x y = ‖x - y‖ ^ 2 := by
  rw [sqEuclideanDist_eq_dist_sq, dist_eq_norm]

/-- Coordinate expansion `δ(x, y) = ∑ i, (x i - y i)²` in `E^d`. -/
theorem sqEuclideanDist_eq_sum (x y : EuclideanSpace ℝ (Fin d)) :
    sqEuclideanDist x y = ∑ i : Fin d, (x i - y i) ^ 2 := by
  rw [sqEuclideanDist_eq_dist_sq, EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

/-- Squared Euclidean distance is nonnegative. -/
@[simp]
theorem sqEuclideanDist_nonneg (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sqEuclideanDist x y :=
  sq_nonneg (dist x y)

/-- Squared Euclidean distance from a point to itself is zero. -/
@[simp]
theorem sqEuclideanDist_self (x : EuclideanSpace ℝ (Fin d)) :
    sqEuclideanDist x x = 0 := by
  simp [sqEuclideanDist_eq_dist_sq]

/-- Squared Euclidean distance is symmetric. -/
theorem sqEuclideanDist_comm (x y : EuclideanSpace ℝ (Fin d)) :
    sqEuclideanDist x y = sqEuclideanDist y x := by
  simp [sqEuclideanDist_eq_dist_sq, dist_comm]

/-- Squared Euclidean distance vanishes iff the two vectors coincide. -/
theorem sqEuclideanDist_eq_zero {x y : EuclideanSpace ℝ (Fin d)} :
    sqEuclideanDist x y = 0 ↔ x = y := by
  rw [sqEuclideanDist_eq_dist_sq, sq_eq_zero_iff, dist_eq_zero]

/-- Recovering Euclidean distance as the square root of squared Euclidean distance. -/
theorem sqrt_sqEuclideanDist (x y : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (sqEuclideanDist x y) = dist x y := by
  rw [sqEuclideanDist_eq_dist_sq, Real.sqrt_sq dist_nonneg]

/-- Non-strict order equivalence between squared Euclidean distance and Euclidean distance. -/
theorem sqEuclideanDist_le_iff_dist_le {x y x' y' : EuclideanSpace ℝ (Fin d)} :
    sqEuclideanDist x y ≤ sqEuclideanDist x' y' ↔ dist x y ≤ dist x' y' := by
  rw [sqEuclideanDist_eq_dist_sq, sqEuclideanDist_eq_dist_sq]
  exact sq_le_sq₀ dist_nonneg dist_nonneg

/-- Strict order equivalence between squared Euclidean distance and Euclidean distance. -/
theorem sqEuclideanDist_lt_iff_dist_lt {x y x' y' : EuclideanSpace ℝ (Fin d)} :
    sqEuclideanDist x y < sqEuclideanDist x' y' ↔ dist x y < dist x' y' := by
  rw [sqEuclideanDist_eq_dist_sq, sqEuclideanDist_eq_dist_sq]
  constructor
  · intro h
    by_contra hge
    push Not at hge
    exact not_lt.mpr (sq_le_sq₀ dist_nonneg dist_nonneg |>.mpr hge) h
  · intro h
    nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := x') (y := y')]

end Distance

/-! ### Nearest Neighbor Search & Recall@k (Definitions 1–2, Equation (1), `main.tex:304-334`) -/

section NearestNeighbors

variable {d : ℕ}

/-- **Nearest Neighbor Search (NNS)** (Definition 1, `def:nns`, `main.tex:304-308`):
`xp` is a closest vector to query `xq` in the finite dataset `X ⊆ E^d`. -/
def IsNearestNeighbor (X : Finset (EuclideanSpace ℝ (Fin d)))
    (xq xp : EuclideanSpace ℝ (Fin d)) : Prop :=
  xp ∈ X ∧ ∀ x ∈ X, sqEuclideanDist xp xq ≤ sqEuclideanDist x xq

/-- Characterization of `IsNearestNeighbor` (Definition 1). -/
theorem isNearestNeighbor_iff {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq xp : EuclideanSpace ℝ (Fin d)} :
    IsNearestNeighbor X xq xp ↔
      xp ∈ X ∧ ∀ x ∈ X, sqEuclideanDist xp xq ≤ sqEuclideanDist x xq :=
  Iff.rfl

/-- A nearest neighbor belongs to the dataset `X`. -/
theorem IsNearestNeighbor.mem {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq xp : EuclideanSpace ℝ (Fin d)} (h : IsNearestNeighbor X xq xp) : xp ∈ X :=
  h.1

/-- A nearest neighbor minimizes squared Euclidean distance to `xq` over `X`. -/
theorem IsNearestNeighbor.le {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq xp : EuclideanSpace ℝ (Fin d)} (h : IsNearestNeighbor X xq xp)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    sqEuclideanDist xp xq ≤ sqEuclideanDist x xq :=
  h.2 x hx

/-- Characterization of `IsNearestNeighbor` in terms of Euclidean distance `dist`. -/
theorem isNearestNeighbor_iff_dist {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq xp : EuclideanSpace ℝ (Fin d)} :
    IsNearestNeighbor X xq xp ↔ xp ∈ X ∧ ∀ x ∈ X, dist xp xq ≤ dist x xq := by
  unfold IsNearestNeighbor
  constructor <;> rintro ⟨hmem, hle⟩
  · exact ⟨hmem, fun x hx ↦ sqEuclideanDist_le_iff_dist_le.mp (hle x hx)⟩
  · exact ⟨hmem, fun x hx ↦ sqEuclideanDist_le_iff_dist_le.mpr (hle x hx)⟩

/-- Any two nearest neighbors of `xq` in `X` have the same squared distance to `xq`. -/
theorem IsNearestNeighbor.sqDist_eq {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq xp₁ xp₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : IsNearestNeighbor X xq xp₁) (h₂ : IsNearestNeighbor X xq xp₂) :
    sqEuclideanDist xp₁ xq = sqEuclideanDist xp₂ xq :=
  le_antisymm (h₁.le h₂.mem) (h₂.le h₁.mem)

/-- Every nonempty finite dataset in `E^d` contains a nearest neighbor of any query `xq`. -/
theorem exists_isNearestNeighbor {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty)
    (xq : EuclideanSpace ℝ (Fin d)) :
    ∃ xp, IsNearestNeighbor X xq xp := by
  obtain ⟨xp, hmem, hmin⟩ := X.exists_min_image (fun x ↦ sqEuclideanDist x xq) hX
  exact ⟨xp, hmem, hmin⟩

/-- If the query `xq` itself belongs to `X`, then `xq` is a nearest neighbor of `xq`. -/
theorem isNearestNeighbor_self {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq : EuclideanSpace ℝ (Fin d)} (hq : xq ∈ X) :
    IsNearestNeighbor X xq xq :=
  ⟨hq, fun x _ ↦ by rw [sqEuclideanDist_self]; exact sqEuclideanDist_nonneg x xq⟩

/-- If `xq ∈ X`, then `xq` is the unique nearest neighbor of `xq` in `X`. -/
theorem IsNearestNeighbor.eq_self_of_mem {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq xp : EuclideanSpace ℝ (Fin d)} (hq : xq ∈ X) (h : IsNearestNeighbor X xq xp) :
    xp = xq := by
  have h0 : sqEuclideanDist xp xq ≤ 0 := by
    simpa [sqEuclideanDist_self] using h.le hq
  exact sqEuclideanDist_eq_zero.mp (le_antisymm h0 (sqEuclideanDist_nonneg xp xq))

/-- **Approximate Nearest Neighbor Search (ANNS)** (Definition 2, `def:anns`, `main.tex:315-322`):
`xp ∈ X` satisfies `δ(xp, xq) ≤ (1 + ε) δ(xr, xq)` for every exact nearest neighbor `xr` of `xq`
in `X`. -/
def IsApproxNearestNeighbor (X : Finset (EuclideanSpace ℝ (Fin d)))
    (xq xp : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : Prop :=
  xp ∈ X ∧ ∀ xr, IsNearestNeighbor X xq xr →
    sqEuclideanDist xp xq ≤ (1 + ε) * sqEuclideanDist xr xq

/-- Characterization of `IsApproxNearestNeighbor` (Definition 2). -/
theorem isApproxNearestNeighbor_iff {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq xp : EuclideanSpace ℝ (Fin d)} {ε : ℝ} :
    IsApproxNearestNeighbor X xq xp ε ↔
      xp ∈ X ∧ ∀ xr, IsNearestNeighbor X xq xr →
        sqEuclideanDist xp xq ≤ (1 + ε) * sqEuclideanDist xr xq :=
  Iff.rfl

/-- An approximate nearest neighbor belongs to the dataset `X`. -/
theorem IsApproxNearestNeighbor.mem {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq xp : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (h : IsApproxNearestNeighbor X xq xp ε) :
    xp ∈ X :=
  h.1

/-- Distance guarantee of an approximate nearest neighbor relative to any exact nearest neighbor. -/
theorem IsApproxNearestNeighbor.le {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq xp xr : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (h : IsApproxNearestNeighbor X xq xp ε) (hr : IsNearestNeighbor X xq xr) :
    sqEuclideanDist xp xq ≤ (1 + ε) * sqEuclideanDist xr xq :=
  h.2 xr hr

/-- Existential characterization of `IsApproxNearestNeighbor` matching Definition 2's
"where `xr` is the closest vector to `xq` in `X`". -/
theorem isApproxNearestNeighbor_iff_exists {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq xp : EuclideanSpace ℝ (Fin d)} {ε : ℝ} :
    IsApproxNearestNeighbor X xq xp ε ↔
      xp ∈ X ∧ ∃ xr, IsNearestNeighbor X xq xr ∧
        sqEuclideanDist xp xq ≤ (1 + ε) * sqEuclideanDist xr xq := by
  constructor
  · intro h
    obtain ⟨xr, hxr⟩ := exists_isNearestNeighbor ⟨xp, h.mem⟩ xq
    exact ⟨h.mem, xr, hxr, h.le hxr⟩
  · rintro ⟨hmem, xr, hxr, hle⟩
    refine ⟨hmem, fun xr' hxr' ↦ ?_⟩
    rw [hxr'.sqDist_eq hxr]
    exact hle

/-- Every exact nearest neighbor is an `ε`-approximate nearest neighbor for any `ε ≥ 0`. -/
theorem IsNearestNeighbor.isApproxNearestNeighbor {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq xp : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (h : IsNearestNeighbor X xq xp) (hε : 0 ≤ ε) :
    IsApproxNearestNeighbor X xq xp ε := by
  refine ⟨h.mem, fun xr hxr ↦ ?_⟩
  rw [h.sqDist_eq hxr]
  have hnn : 0 ≤ sqEuclideanDist xr xq := sqEuclideanDist_nonneg xr xq
  nlinarith

/-- Monotonicity of `IsApproxNearestNeighbor` in the approximation parameter `ε`. -/
theorem IsApproxNearestNeighbor.mono {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq xp : EuclideanSpace ℝ (Fin d)} {ε₁ ε₂ : ℝ}
    (h : IsApproxNearestNeighbor X xq xp ε₁) (hε : ε₁ ≤ ε₂) :
    IsApproxNearestNeighbor X xq xp ε₂ := by
  refine ⟨h.mem, fun xr hxr ↦ ?_⟩
  have h1 := h.le hxr
  have hnn : 0 ≤ sqEuclideanDist xr xq := sqEuclideanDist_nonneg xr xq
  nlinarith

/-- At `ε = 0`, approximate nearest neighbor search reduces to exact nearest neighbor search. -/
theorem isApproxNearestNeighbor_zero_iff {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq xp : EuclideanSpace ℝ (Fin d)} :
    IsApproxNearestNeighbor X xq xp 0 ↔ IsNearestNeighbor X xq xp := by
  constructor
  · intro h
    obtain ⟨xr, hxr⟩ := exists_isNearestNeighbor ⟨xp, h.mem⟩ xq
    have hle : sqEuclideanDist xp xq ≤ sqEuclideanDist xr xq := by
      simpa using h.le hxr
    exact ⟨h.mem, fun x hx ↦ hle.trans (hxr.le hx)⟩
  · intro h
    exact h.isApproxNearestNeighbor le_rfl

/-- Characterization of `IsApproxNearestNeighbor` via Euclidean distance `dist` for `0 ≤ ε`. -/
theorem isApproxNearestNeighbor_iff_dist {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq xp : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 ≤ ε) :
    IsApproxNearestNeighbor X xq xp ε ↔
      xp ∈ X ∧ ∀ xr, IsNearestNeighbor X xq xr →
        dist xp xq ≤ Real.sqrt (1 + ε) * dist xr xq := by
  unfold IsApproxNearestNeighbor
  have h1ε : 0 ≤ 1 + ε := by linarith
  constructor <;> rintro ⟨hmem, hle⟩
  · refine ⟨hmem, fun xr hxr ↦ ?_⟩
    have hsq := hle xr hxr
    rw [sqEuclideanDist_eq_dist_sq, sqEuclideanDist_eq_dist_sq] at hsq
    have hmul : (Real.sqrt (1 + ε) * dist xr xq) ^ 2 = (1 + ε) * dist xr xq ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1ε]
    rw [← hmul] at hsq
    exact (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp hsq
  · refine ⟨hmem, fun xr hxr ↦ ?_⟩
    have hd := hle xr hxr
    rw [sqEuclideanDist_eq_dist_sq, sqEuclideanDist_eq_dist_sq]
    have hsq := (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mpr hd
    rwa [mul_pow, Real.sq_sqrt h1ε] at hsq

/-- Exact `k`-nearest neighbor set `R̃` of query `xq` in dataset `X` (`main.tex:324-330`):
`R ⊆ X`, `|R| = k`, and every point in `R` is at least as close to `xq` as every point in
`X \ R`. -/
def IsKNearestNeighbors (X : Finset (EuclideanSpace ℝ (Fin d)))
    (xq : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (R : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  R ⊆ X ∧ R.card = k ∧ ∀ x ∈ R, ∀ y ∈ X \ R, sqEuclideanDist x xq ≤ sqEuclideanDist y xq

/-- Characterization of `IsKNearestNeighbors`. -/
theorem isKNearestNeighbors_iff {X R : Finset (EuclideanSpace ℝ (Fin d))}
    {xq : EuclideanSpace ℝ (Fin d)} {k : ℕ} :
    IsKNearestNeighbors X xq k R ↔
      R ⊆ X ∧ R.card = k ∧ ∀ x ∈ R, ∀ y ∈ X \ R, sqEuclideanDist x xq ≤ sqEuclideanDist y xq :=
  Iff.rfl

/-- Every exact `k`-nearest neighbor set is a subset of `X`. -/
theorem IsKNearestNeighbors.subset {X R : Finset (EuclideanSpace ℝ (Fin d))}
    {xq : EuclideanSpace ℝ (Fin d)} {k : ℕ} (h : IsKNearestNeighbors X xq k R) :
    R ⊆ X :=
  h.1

/-- Every exact `k`-nearest neighbor set has cardinality `k`. -/
theorem IsKNearestNeighbors.card {X R : Finset (EuclideanSpace ℝ (Fin d))}
    {xq : EuclideanSpace ℝ (Fin d)} {k : ℕ} (h : IsKNearestNeighbors X xq k R) :
    R.card = k :=
  h.2.1

/-- Every point inside an exact `k`-NN set is no farther from `xq` than any point outside it. -/
theorem IsKNearestNeighbors.le {X R : Finset (EuclideanSpace ℝ (Fin d))}
    {xq : EuclideanSpace ℝ (Fin d)} {k : ℕ} (h : IsKNearestNeighbors X xq k R)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ R) (hy : y ∈ X \ R) :
    sqEuclideanDist x xq ≤ sqEuclideanDist y xq :=
  h.2.2 x hx y hy

/-- For `k = 1`, singleton `{xp}` is an exact `1`-nearest neighbor set iff `xp` is an exact
nearest neighbor. -/
theorem isKNearestNeighbors_one_iff {X : Finset (EuclideanSpace ℝ (Fin d))}
    {xq xp : EuclideanSpace ℝ (Fin d)} :
    IsKNearestNeighbors X xq 1 {xp} ↔ IsNearestNeighbor X xq xp := by
  classical
  constructor
  · rintro ⟨hsub, -, hle⟩
    refine ⟨hsub (Finset.mem_singleton_self xp), fun x hx ↦ ?_⟩
    by_cases hxp : x = xp
    · subst hxp; exact le_rfl
    · exact hle xp (Finset.mem_singleton_self xp) x (Finset.mem_sdiff.mpr ⟨hx, by simpa using hxp⟩)
  · intro h
    refine ⟨Finset.singleton_subset_iff.mpr h.mem, Finset.card_singleton xp, ?_⟩
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx]
    exact h.le (Finset.mem_sdiff.mp hy).1

/-- For any `k ≤ |X|`, an exact `k`-nearest neighbor set of `xq` in `X` exists. -/
theorem exists_isKNearestNeighbors {X : Finset (EuclideanSpace ℝ (Fin d))}
    (xq : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ X.card) :
    ∃ R, IsKNearestNeighbors X xq k R := by
  classical
  induction k with
  | zero =>
    exact ⟨∅, Finset.empty_subset X, Finset.card_empty, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
  | succ k ih =>
    obtain ⟨R, hsub, hcard, hle⟩ := ih (Nat.le_of_succ_le hk)
    have hrem : (X \ R).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, hcard]
      omega
    obtain ⟨z, hz_mem, hz_min⟩ := (X \ R).exists_min_image (fun y ↦ sqEuclideanDist y xq) hrem
    have hzX : z ∈ X := (Finset.mem_sdiff.mp hz_mem).1
    have hzR : z ∉ R := (Finset.mem_sdiff.mp hz_mem).2
    refine ⟨insert z R, Finset.insert_subset hzX hsub, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hzR, hcard]
    · intro x hx y hy
      have hy_sdiff : y ∈ X \ R := by
        rw [Finset.mem_sdiff] at hy ⊢
        exact ⟨hy.1, fun hyR ↦ hy.2 (Finset.mem_insert_of_mem hyR)⟩
      rcases Finset.mem_insert.mp hx with rfl | hxR
      · exact hz_min y hy_sdiff
      · exact hle x hxR y hy_sdiff

/-- **Recall@k** (Equation (1), `eq:recall`, `main.tex:331-334`):
`Recall@k = |R ∩ R̃| / |R̃|` for retrieved set `R` and exact `k`-nearest neighbor set `R̃`. -/
noncomputable def recallAtK {α : Type*} [DecidableEq α] (R R_exact : Finset α) : ℝ :=
  ((R ∩ R_exact).card : ℝ) / (R_exact.card : ℝ)

/-- Equation (1) (`eq:recall`, `main.tex:333`): when `|R̃| = k`,
`Recall@k = |R ∩ R̃| / k`. -/
theorem recallAtK_eq_div_k {α : Type*} [DecidableEq α] {R R_exact : Finset α} {k : ℕ}
    (hk : R_exact.card = k) :
    recallAtK R R_exact = ((R ∩ R_exact).card : ℝ) / (k : ℝ) := by
  simp [recallAtK, hk]

/-- `Recall@k` is always nonnegative. -/
theorem recallAtK_nonneg {α : Type*} [DecidableEq α] (R R_exact : Finset α) :
    0 ≤ recallAtK R R_exact := by
  unfold recallAtK
  positivity

/-- `Recall@k` is always at most `1`. -/
theorem recallAtK_le_one {α : Type*} [DecidableEq α] (R R_exact : Finset α) :
    recallAtK R R_exact ≤ 1 := by
  unfold recallAtK
  by_cases h0 : R_exact.card = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (R_exact.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right

/-- Enlarging the returned candidate set cannot decrease `Recall@k`. -/
@[gcongr]
theorem recallAtK_mono {α : Type*} [DecidableEq α] {R₁ R₂ R_exact : Finset α}
    (h : R₁ ⊆ R₂) :
    recallAtK R₁ R_exact ≤ recallAtK R₂ R_exact := by
  unfold recallAtK
  gcongr

/-- Exact retrieval of a nonempty ground-truth set yields `Recall@k = 1`. -/
theorem recallAtK_self {α : Type*} [DecidableEq α] {R_exact : Finset α}
    (hne : R_exact.Nonempty) :
    recallAtK R_exact R_exact = 1 := by
  unfold recallAtK
  have hpos : (R_exact.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  rw [Finset.inter_self, div_self hpos]

/-- For a nonempty ground-truth set `R_exact` and a result set `R` of equal cardinality,
`Recall@k = 1` iff `R = R_exact`. -/
theorem recallAtK_eq_one_iff {α : Type*} [DecidableEq α] {R R_exact : Finset α}
    (hne : R_exact.Nonempty) (hcard : R.card = R_exact.card) :
    recallAtK R R_exact = 1 ↔ R = R_exact := by
  constructor
  · intro h1
    unfold recallAtK at h1
    have hpos : (R_exact.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    have hEqNat : (R ∩ R_exact).card = R_exact.card := by
      exact_mod_cast (div_eq_one_iff_eq hpos).mp h1
    have hsub : R_exact ⊆ R := by
      have hInterEq : R ∩ R_exact = R_exact :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right hEqNat.ge
      intro x hx
      rw [← hInterEq] at hx
      exact (Finset.mem_inter.mp hx).1
    exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  · rintro rfl
    exact recallAtK_self hne

end NearestNeighbors

/-! ### Proximity Graph and Point Aggregation Graph (Definitions 3–4, `main.tex:482-502`) -/

section Graphs

variable {d : ℕ}

/-- **Proximity Graph (PG)** (Definition 3, `def:pg`, `main.tex:482-490`):
a simple graph `G` whose vertex set is the finite dataset `X ⊆ E^d` such that every edge
`uv ∈ E` satisfies `δ(u, v) ≤ θ`. -/
def IsProximityGraph (X : Finset (EuclideanSpace ℝ (Fin d))) (θ : ℝ)
    (G : SimpleGraph X) : Prop :=
  ∀ u v : X, G.Adj u v → sqEuclideanDist u.1 v.1 ≤ θ

/-- Characterization of `IsProximityGraph` by its edge-length condition. -/
theorem isProximityGraph_iff {X : Finset (EuclideanSpace ℝ (Fin d))} {θ : ℝ}
    {G : SimpleGraph X} :
    IsProximityGraph X θ G ↔ ∀ u v : X, G.Adj u v → sqEuclideanDist u.1 v.1 ≤ θ :=
  Iff.rfl

/-- Every edge of a proximity graph w.r.t. `θ` has squared Euclidean length at most `θ`. -/
theorem IsProximityGraph.adj_sqDist_le {X : Finset (EuclideanSpace ℝ (Fin d))} {θ : ℝ}
    {G : SimpleGraph X} (hG : IsProximityGraph X θ G) {u v : X} (hadj : G.Adj u v) :
    sqEuclideanDist u.1 v.1 ≤ θ :=
  hG u v hadj

/-- Monotonicity of `IsProximityGraph` in the distance threshold `θ`. -/
theorem IsProximityGraph.mono {X : Finset (EuclideanSpace ℝ (Fin d))} {θ₁ θ₂ : ℝ}
    {G : SimpleGraph X} (hG : IsProximityGraph X θ₁ G) (hθ : θ₁ ≤ θ₂) :
    IsProximityGraph X θ₂ G :=
  fun u v hadj ↦ (hG u v hadj).trans hθ

/-- The edgeless graph on `X` is a proximity graph for any threshold `θ`. -/
theorem isProximityGraph_bot (X : Finset (EuclideanSpace ℝ (Fin d))) (θ : ℝ) :
    IsProximityGraph X θ (⊥ : SimpleGraph X) :=
  fun _ _ h ↦ h.elim

/-- For `θ ≥ 0`, `IsProximityGraph X θ G` is equivalent to `dist u v ≤ √θ` on every edge. -/
theorem isProximityGraph_iff_dist {X : Finset (EuclideanSpace ℝ (Fin d))} {θ : ℝ}
    (hθ : 0 ≤ θ) {G : SimpleGraph X} :
    IsProximityGraph X θ G ↔ ∀ u v : X, G.Adj u v → dist u.1 v.1 ≤ Real.sqrt θ := by
  unfold IsProximityGraph
  constructor <;> intro h u v hadj
  · have hsq := h u v hadj
    rw [sqEuclideanDist_eq_dist_sq] at hsq
    rw [← Real.sq_sqrt hθ] at hsq
    exact (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg θ)).mp hsq
  · have hd := h u v hadj
    rw [sqEuclideanDist_eq_dist_sq]
    have hsq := (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg θ)).mpr hd
    rwa [Real.sq_sqrt hθ] at hsq

/-- **Point Aggregation Graph (PAG)** (Definition 4, `def:pag`, `main.tex:492-502`):
given dataset `X`, aggregation subset `Xa ⊆ X`, proximity graph `Gp` on `Xa` w.r.t. `θ`,
and aggregation radius `r`, a graph `G` on `X` extends `Gp` on `Xa`, bounds every cross-edge
by `δ(u, v) ≤ r`, and attaches every residual vertex `v ∈ X \ Xa` via a unique incident edge
in `E \ E^a` to an aggregation vertex in `Xa`. -/
structure IsPointAggregationGraph (X Xa : Finset (EuclideanSpace ℝ (Fin d)))
    (θ r : ℝ) (Gp : SimpleGraph Xa) (G : SimpleGraph X) : Prop where
  /-- Aggregation points form a subset `Xa ⊆ X`. -/
  subset : Xa ⊆ X
  /-- `Gp` is a proximity graph on `Xa` w.r.t. threshold `θ`. -/
  isProximityGraph : IsProximityGraph Xa θ Gp
  /-- The induced subgraph of `G` on `Xa` coincides with `Gp`. -/
  adj_agg_iff : ∀ (u v : X) (hu : u.1 ∈ Xa) (hv : v.1 ∈ Xa),
    G.Adj u v ↔ Gp.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
  /-- Every cross-edge between `Xa` and `X \ Xa` has squared distance at most `r`. -/
  adj_cross_dist_le : ∀ u v : X, u.1 ∈ Xa → v.1 ∉ Xa → G.Adj u v →
    sqEuclideanDist u.1 v.1 ≤ r
  /-- Every residual vertex has a unique incident edge in `G` (i.e., in `E \ E^a`). -/
  existsUnique_adj_residual : ∀ v : X, v.1 ∉ Xa → ∃! u : X, G.Adj u v
  /-- Every neighbor of a residual vertex in `G` is an aggregation vertex in `Xa`. -/
  adj_residual_mem_agg : ∀ u v : X, v.1 ∉ Xa → G.Adj u v → u.1 ∈ Xa

namespace IsPointAggregationGraph

variable {X Xa : Finset (EuclideanSpace ℝ (Fin d))} {θ r : ℝ}
  {Gp : SimpleGraph Xa} {G : SimpleGraph X}

/-- No edge in a PAG connects two residual vertices. -/
theorem not_adj_residual_residual (h : IsPointAggregationGraph X Xa θ r Gp G)
    {u v : X} (hu : u.1 ∉ Xa) (hv : v.1 ∉ Xa) : ¬ G.Adj u v :=
  fun hadj ↦ hu (h.adj_residual_mem_agg u v hv hadj)

/-- The unique aggregation point `a ∈ Xa` to which a residual vertex `v ∈ X \ Xa` is
aggregated in the PAG `G`. -/
noncomputable def aggParent (h : IsPointAggregationGraph X Xa θ r Gp G)
    (v : X) (hv : v.1 ∉ Xa) : Xa :=
  ⟨(h.existsUnique_adj_residual v hv).choose.1,
    h.adj_residual_mem_agg _ v hv (h.existsUnique_adj_residual v hv).choose_spec.1⟩

/-- The chosen aggregation parent is adjacent to the residual vertex in `G`. -/
theorem aggParent_adj (h : IsPointAggregationGraph X Xa θ r Gp G)
    (v : X) (hv : v.1 ∉ Xa) :
    G.Adj ⟨(h.aggParent v hv).1, h.subset (h.aggParent v hv).2⟩ v := by
  simpa [aggParent] using (h.existsUnique_adj_residual v hv).choose_spec.1

/-- Uniqueness of the aggregation parent: any neighbor of residual vertex `v` equals
`h.aggParent v hv`. -/
theorem aggParent_eq_of_adj (h : IsPointAggregationGraph X Xa θ r Gp G)
    {u v : X} (hv : v.1 ∉ Xa) (hadj : G.Adj u v) :
    (h.aggParent v hv).1 = u.1 := by
  have heq : u = (h.existsUnique_adj_residual v hv).choose :=
    (h.existsUnique_adj_residual v hv).choose_spec.2 u hadj
  simpa [aggParent] using congrArg Subtype.val heq.symm

/-- Every residual vertex lies within squared distance `r` of its aggregation parent. -/
theorem aggParent_sqDist_le (h : IsPointAggregationGraph X Xa θ r Gp G)
    (v : X) (hv : v.1 ∉ Xa) :
    sqEuclideanDist (h.aggParent v hv).1 v.1 ≤ r :=
  h.adj_cross_dist_le ⟨(h.aggParent v hv).1, h.subset (h.aggParent v hv).2⟩ v
    (h.aggParent v hv).2 hv (h.aggParent_adj v hv)

/-- The residual partition list `L(a)` of an aggregation point `a ∈ Xa`: all residual vectors
`x ∈ X \ Xa` adjacent to `a` in `G`. -/
noncomputable def partitionList (h : IsPointAggregationGraph X Xa θ r Gp G)
    (a : Xa) : Finset (EuclideanSpace ℝ (Fin d)) :=
  by
    classical
    exact (X \ Xa).filter (fun x ↦ ∃ hx : x ∈ X, G.Adj ⟨a.1, h.subset a.2⟩ ⟨x, hx⟩)

/-- Membership characterization for the residual partition list `h.partitionList a`. -/
theorem mem_partitionList_iff (h : IsPointAggregationGraph X Xa θ r Gp G)
    {a : Xa} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ h.partitionList a ↔
      ∃ hx : x ∈ X, x ∉ Xa ∧ G.Adj ⟨a.1, h.subset a.2⟩ ⟨x, hx⟩ := by
  classical
  unfold partitionList
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hxX, hxXa⟩, ⟨_, hadj⟩⟩
    exact ⟨hxX, hxXa, hadj⟩
  · rintro ⟨hxX, hxXa, hadj⟩
    exact ⟨⟨hxX, hxXa⟩, ⟨hxX, hadj⟩⟩

/-- Every residual point in `h.partitionList a` satisfies `δ(a, x) ≤ r`. -/
theorem sqDist_le_of_mem_partitionList (h : IsPointAggregationGraph X Xa θ r Gp G)
    {a : Xa} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ h.partitionList a) :
    sqEuclideanDist a.1 x ≤ r := by
  obtain ⟨hxX, hxXa, hadj⟩ := h.mem_partitionList_iff.mp hx
  exact h.adj_cross_dist_le ⟨a.1, h.subset a.2⟩ ⟨x, hxX⟩ a.2 hxXa hadj

/-- Distinct aggregation points have disjoint residual partition lists. -/
theorem partitionList_disjoint (h : IsPointAggregationGraph X Xa θ r Gp G)
    {a₁ a₂ : Xa} (hne : a₁ ≠ a₂) :
    Disjoint (h.partitionList a₁) (h.partitionList a₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨hxX, hxXa, hadj₁⟩ := h.mem_partitionList_iff.mp hx₁
  obtain ⟨_, _, hadj₂⟩ := h.mem_partitionList_iff.mp hx₂
  have h1 := h.aggParent_eq_of_adj (v := ⟨x, hxX⟩) hxXa hadj₁
  have h2 := h.aggParent_eq_of_adj (v := ⟨x, hxX⟩) hxXa hadj₂
  exact hne (Subtype.ext (h1.symm.trans h2))

/-- The disjoint union of all residual partition lists equals the entire residual set `X \ Xa`. -/
theorem biUnion_partitionList_eq_sdiff (h : IsPointAggregationGraph X Xa θ r Gp G) :
    Finset.univ.biUnion (fun a : Xa ↦ h.partitionList a) = X \ Xa := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, h.mem_partitionList_iff,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨_, hxX, hxXa, _⟩
    exact ⟨hxX, hxXa⟩
  · rintro ⟨hxX, hxXa⟩
    exact ⟨h.aggParent ⟨x, hxX⟩ hxXa, hxX, hxXa, h.aggParent_adj ⟨x, hxX⟩ hxXa⟩

/-- Exact cardinality conservation: the sum of all residual partition list sizes equals
`|X \ Xa| = |X| - |Xa|`. -/
theorem sum_card_partitionList (h : IsPointAggregationGraph X Xa θ r Gp G) :
    ∑ a : Xa, (h.partitionList a).card = (X \ Xa).card := by
  rw [← h.biUnion_partitionList_eq_sdiff]
  exact (Finset.card_biUnion fun a₁ _ a₂ _ hne ↦ h.partitionList_disjoint hne).symm

/-- Connectivity transfer: if the underlying proximity graph `Gp` on `Xa` is connected,
then the full Point Aggregation Graph `G` on `X` is connected. -/
theorem connected_of_isPointAggregationGraph (h : IsPointAggregationGraph X Xa θ r Gp G)
    (hConn : Gp.Connected) : G.Connected := by
  have : Nonempty Xa := hConn.nonempty
  have : Nonempty X := ⟨⟨(Classical.arbitrary Xa).1, h.subset (Classical.arbitrary Xa).2⟩⟩
  have hReachAgg : ∀ u v : Xa,
      G.Reachable ⟨u.1, h.subset u.2⟩ ⟨v.1, h.subset v.2⟩ := by
    intro u v
    obtain ⟨w⟩ := hConn u v
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      have hadj : G.Adj ⟨a.1, h.subset a.2⟩ ⟨b.1, h.subset b.2⟩ :=
        (h.adj_agg_iff ⟨a.1, h.subset a.2⟩ ⟨b.1, h.subset b.2⟩ a.2 b.2).mpr hab
      exact hadj.reachable.trans ih
  have hToAgg : ∀ v : X, ∃ a : Xa, G.Reachable v ⟨a.1, h.subset a.2⟩ := by
    intro v
    by_cases hv : v.1 ∈ Xa
    · exact ⟨⟨v.1, hv⟩, SimpleGraph.Reachable.refl v⟩
    · refine ⟨h.aggParent v hv, ?_⟩
      exact (G.symm.symm _ _ (h.aggParent_adj v hv)).reachable
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨au, hu⟩ := hToAgg u
  obtain ⟨av, hv⟩ := hToAgg v
  exact (hu.trans (hReachAgg au av)).trans hv.symm

end IsPointAggregationGraph

/-- Construct a graph on `X` from a proximity graph `Gp` on `Xa ⊆ X` and an aggregation
assignment `assign` mapping each residual vertex in `X \ Xa` to an aggregation vertex in `Xa`. -/
def pagGraphOfAssignment {X Xa : Finset (EuclideanSpace ℝ (Fin d))}
    (Gp : SimpleGraph Xa) (assign : { v : X // v.1 ∉ Xa } → Xa) : SimpleGraph X where
  Adj u v :=
    (∃ (hu : u.1 ∈ Xa) (hv : v.1 ∈ Xa), Gp.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
    (∃ (hu : u.1 ∈ Xa) (hv : v.1 ∉ Xa), (assign ⟨v, hv⟩).1 = u.1) ∨
    (∃ (hu : u.1 ∉ Xa) (hv : v.1 ∈ Xa), (assign ⟨u, hu⟩).1 = v.1)
  symm := by
    refine ⟨fun u v h ↦ ?_⟩
    rcases h with ⟨hu, hv, hadj⟩ | ⟨hu, hv, heq⟩ | ⟨hu, hv, heq⟩
    · exact Or.inl ⟨hv, hu, Gp.symm.symm _ _ hadj⟩
    · exact Or.inr (Or.inr ⟨hv, hu, heq⟩)
    · exact Or.inr (Or.inl ⟨hv, hu, heq⟩)
  loopless := by
    refine ⟨fun u h ↦ ?_⟩
    rcases h with ⟨hu, _, hadj⟩ | ⟨hu, hnu, _⟩ | ⟨hnu, hu, _⟩
    · exact Gp.loopless.irrefl ⟨u.1, hu⟩ hadj
    · exact hnu hu
    · exact hnu hu

/-- Cross-edge characterization for `pagGraphOfAssignment`: an aggregation vertex `u ∈ Xa`
is adjacent to a residual vertex `v ∉ Xa` iff `assign v = u`. -/
theorem pagGraphOfAssignment_adj_cross_iff {X Xa : Finset (EuclideanSpace ℝ (Fin d))}
    {Gp : SimpleGraph Xa} {assign : { v : X // v.1 ∉ Xa } → Xa}
    {u v : X} (hu : u.1 ∈ Xa) (hv : v.1 ∉ Xa) :
    (pagGraphOfAssignment Gp assign).Adj u v ↔ (assign ⟨v, hv⟩).1 = u.1 := by
  constructor
  · rintro (⟨_, hv', _⟩ | ⟨_, _, heq⟩ | ⟨hnu, _, _⟩)
    · exact (hv hv').elim
    · exact heq
    · exact (hnu hu).elim
  · intro heq
    exact Or.inr (Or.inl ⟨hu, hv, heq⟩)

/-- Any residual-to-aggregation assignment bounded by squared distance `r` produces a valid
Point Aggregation Graph (Definition 4). -/
theorem isPointAggregationGraph_ofAssignment {X Xa : Finset (EuclideanSpace ℝ (Fin d))}
    {θ r : ℝ} {Gp : SimpleGraph Xa} (hsub : Xa ⊆ X) (hGp : IsProximityGraph Xa θ Gp)
    (assign : { v : X // v.1 ∉ Xa } → Xa)
    (hrad : ∀ v : { v : X // v.1 ∉ Xa }, sqEuclideanDist (assign v).1 v.1.1 ≤ r) :
    IsPointAggregationGraph X Xa θ r Gp (pagGraphOfAssignment Gp assign) where
  subset := hsub
  isProximityGraph := hGp
  adj_agg_iff u v hu hv := by
    constructor
    · rintro (⟨_, _, hadj⟩ | ⟨_, hnv, _⟩ | ⟨hnu, _, _⟩)
      · exact hadj
      · exact (hnv hv).elim
      · exact (hnu hu).elim
    · intro hadj
      exact Or.inl ⟨hu, hv, hadj⟩
  adj_cross_dist_le u v hu hv hadj := by
    rcases hadj with ⟨_, hv', _⟩ | ⟨_, _, heq⟩ | ⟨hnu, _, _⟩
    · exact (hv hv').elim
    · rw [← heq]
      exact hrad ⟨v, hv⟩
    · exact (hnu hu).elim
  existsUnique_adj_residual v hv := by
    let a := assign ⟨v, hv⟩
    refine ⟨⟨a.1, hsub a.2⟩, Or.inr (Or.inl ⟨a.2, hv, rfl⟩), ?_⟩
    intro u hadj
    rcases hadj with ⟨_, hv', _⟩ | ⟨_, _, heq⟩ | ⟨_, hv', _⟩
    · exact (hv hv').elim
    · exact Subtype.ext heq.symm
    · exact (hv hv').elim
  adj_residual_mem_agg u v hv hadj := by
    rcases hadj with ⟨_, hv', _⟩ | ⟨hu, _, _⟩ | ⟨_, hv', _⟩
    · exact (hv hv').elim
    · exact hu
    · exact (hv hv').elim

end Graphs

/-! ### RNG-based Occlusion Rules (Definition 5, `def:rng`, `main.tex:832-839`) -/

section RngRules

variable {d : ℕ}

/-- **RNG-based occlusion rule** (Definition 5, `def:rng`, `main.tex:832-839`):
given residual point `xr`, aggregation point `xa1` occludes aggregation point `xa2` iff
`δ(xa1, xr) < δ(xa2, xr)` and `δ(xa1, xa2) < δ(xa2, xr)`. -/
def RngOccludes (xr xa1 xa2 : EuclideanSpace ℝ (Fin d)) : Prop :=
  sqEuclideanDist xa1 xr < sqEuclideanDist xa2 xr ∧
  sqEuclideanDist xa1 xa2 < sqEuclideanDist xa2 xr

/-- Characterization of `RngOccludes` (Definition 5). -/
theorem rngOccludes_iff {xr xa1 xa2 : EuclideanSpace ℝ (Fin d)} :
    RngOccludes xr xa1 xa2 ↔
      sqEuclideanDist xa1 xr < sqEuclideanDist xa2 xr ∧
      sqEuclideanDist xa1 xa2 < sqEuclideanDist xa2 xr :=
  Iff.rfl

/-- Equivalence between squared-distance and Euclidean-distance formulations of `RngOccludes`. -/
theorem rngOccludes_iff_dist {xr xa1 xa2 : EuclideanSpace ℝ (Fin d)} :
    RngOccludes xr xa1 xa2 ↔
      dist xa1 xr < dist xa2 xr ∧ dist xa1 xa2 < dist xa2 xr := by
  unfold RngOccludes
  rw [sqEuclideanDist_lt_iff_dist_lt, sqEuclideanDist_lt_iff_dist_lt]

/-- If `xa1` occludes `xa2` w.r.t. `xr`, then `xa1` is strictly closer to `xr` than `xa2`. -/
theorem RngOccludes.sqDist_lt {xr xa1 xa2 : EuclideanSpace ℝ (Fin d)}
    (h : RngOccludes xr xa1 xa2) :
    sqEuclideanDist xa1 xr < sqEuclideanDist xa2 xr :=
  h.1

/-- If `xa1` occludes `xa2` w.r.t. `xr`, then `xa1` and `xa2` are closer to each other than
`xa2` is to `xr`. -/
theorem RngOccludes.between_lt {xr xa1 xa2 : EuclideanSpace ℝ (Fin d)}
    (h : RngOccludes xr xa1 xa2) :
    sqEuclideanDist xa1 xa2 < sqEuclideanDist xa2 xr :=
  h.2

/-- RNG occlusion is irreflexive. -/
theorem rngOccludes_irrefl (xr xa : EuclideanSpace ℝ (Fin d)) :
    ¬ RngOccludes xr xa xa :=
  fun h ↦ lt_irrefl _ h.1

/-- RNG occlusion is asymmetric. -/
theorem rngOccludes_asymm {xr xa1 xa2 : EuclideanSpace ℝ (Fin d)}
    (h : RngOccludes xr xa1 xa2) : ¬ RngOccludes xr xa2 xa1 :=
  fun h' ↦ lt_asymm h.1 h'.1

end RngRules

end Papers.arxiv_2510_17326

end
