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
public import Papers.arxiv_2504_05861.SimplexEncoding

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.3: 3D Simplex, Triangle, Segment, and Plücker Line Geometry

Zero-degeneracy 3D geometric characterizations supporting the `D = 4` (`O*(n^{10/7})`)
semi-algebraic encoding of 3D simplices and polyhedra (`cor:3hop:simplices`, `main.tex:468-479`).

## Main results

* `geomSimplex3_inter_iff`: exact vertex/edge-facet reduction for 3D tetrahedron intersection.
* `seg3_inter_seg3_iff`, `seg3_inter_tri3_iff`: zero-degeneracy segment-segment and
  segment-triangle intersection equivalences.
* `line3_inter_tri3_iff_plucker`: Plücker orientation characterization of line-triangle crossing.
* `decodedLine_lineCode`, `plucker_lineCode`: 4D chart encoding of 3D lines.
-/

namespace Papers.arxiv_2504_05861

public section

/-! ### 2. 3D Vector Algebra, Segments, Triangles, and Exact Geometric Equivalences -/

/-- Standard dot product in `ℝ^3`. -/
@[expose] def dot3 (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- Standard cross product in `ℝ^3`. -/
@[expose] def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k ↦ match k with
    | 0 => a 1 * b 2 - a 2 * b 1
    | 1 => a 2 * b 0 - a 0 * b 2
    | 2 => a 0 * b 1 - a 1 * b 0

/-- Scalar triple product `det3 a b c = dot3 (cross3 a b) c` in `ℝ^3`. -/
@[expose] def det3 (a b c : Fin 3 → ℝ) : ℝ := dot3 (cross3 a b) c

/-- Coordinate difference vector `x - y` for points `x, y ∈ ℝ^3`. -/
@[expose] def sub3 (x y : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ := fun c ↦ x c - y c

/-- Unnormalized normal vector `(w 1 - w 0) × (w 2 - w 0)` of a 3D triangle `w`. -/
@[expose] def triNormal (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  cross3 (sub3 (w 1) (w 0)) (sub3 (w 2) (w 0))

/-- Signed height `⟨triNormal w, x - w 0⟩` of `x` relative to the plane of triangle `w`. -/
@[expose] def triHeight (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dot3 (triNormal w) (sub3 x (w 0))

/-- Closed line segment between `p` and `q` in `ℝ^3`. -/
@[expose] def seg3 (p q : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (Set.range ![p, q])

/-- Closed geometric triangle with vertices `w : Fin 3 → ℝ^3`. -/
@[expose] def tri3 (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (Set.range w)

/-- Affine line passing through `p` and `q` in `ℝ^3`. -/
@[expose] def line3 (p q : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ t : ℝ, ∀ c : Fin 3, x c = (1 - t) * p c + t * q c}

lemma mem_seg3_iff (p q x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ seg3 p q ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ c : Fin 3, x c = (1 - t) * p c + t * q c := by
  rw [seg3, mem_convexHull_range_fin_iff]
  constructor
  · rintro ⟨w, hnn, hsum, hcoord⟩
    rw [Fin.sum_univ_two] at hsum
    refine ⟨w 1, hnn 1, by linarith [hnn 0], fun c ↦ ?_⟩
    have hc := hcoord c
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
    rw [show w 0 = 1 - w 1 by linarith] at hc
    linarith
  · rintro ⟨t, ht0, ht1, hcoord⟩
    refine ⟨![1 - t, t], fun i ↦ ?_, ?_, fun c ↦ ?_⟩
    · fin_cases i <;> simp <;> linarith
    · rw [Fin.sum_univ_two]; simp
    · rw [Fin.sum_univ_two]; simp [hcoord c]

lemma mem_tri3_iff (w : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ tri3 w ↔
      ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
        ∀ c : Fin 3, x c = μ₀ * w 0 c + μ₁ * w 1 c + μ₂ * w 2 c := by
  rw [tri3, mem_convexHull_range_fin_iff]
  constructor
  · rintro ⟨μ, hnn, hsum, hcoord⟩
    rw [Fin.sum_univ_three] at hsum
    refine ⟨μ 0, μ 1, μ 2, hnn 0, hnn 1, hnn 2, hsum, fun c ↦ ?_⟩
    have hc := hcoord c
    rw [Fin.sum_univ_three] at hc
    exact hc.symm
  · rintro ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, hcoord⟩
    refine ⟨![μ₀, μ₁, μ₂], fun i ↦ ?_, ?_, fun c ↦ ?_⟩
    · fin_cases i <;> assumption
    · rw [Fin.sum_univ_three]; simpa using hsum
    · rw [Fin.sum_univ_three]; exact (hcoord c).symm

lemma left_mem_seg3 (p q : EuclideanSpace ℝ (Fin 3)) : p ∈ seg3 p q := by
  rw [mem_seg3_iff]; exact ⟨0, le_rfl, zero_le_one, fun c ↦ by ring⟩

lemma right_mem_seg3 (p q : EuclideanSpace ℝ (Fin 3)) : q ∈ seg3 p q := by
  rw [mem_seg3_iff]; exact ⟨1, zero_le_one, le_rfl, fun c ↦ by ring⟩

lemma seg3_subset_tri3 (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    seg3 (w i) (w j) ⊆ tri3 w := by
  apply convexHull_mono
  rintro x ⟨k, rfl⟩
  fin_cases k
  · exact ⟨i, rfl⟩
  · exact ⟨j, rfl⟩

lemma dot3_self_pos_of_ne_zero {a : Fin 3 → ℝ} (ha : a ≠ 0) : 0 < dot3 a a := by
  have hne : ∃ c : Fin 3, a c ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  rcases hne with ⟨c, hc⟩
  dsimp only [dot3]
  match c, hc with
  | 0, hc => nlinarith [sq_pos_of_ne_zero hc, sq_nonneg (a 1), sq_nonneg (a 2)]
  | 1, hc => nlinarith [sq_pos_of_ne_zero hc, sq_nonneg (a 0), sq_nonneg (a 2)]
  | 2, hc => nlinarith [sq_pos_of_ne_zero hc, sq_nonneg (a 0), sq_nonneg (a 1)]

lemma lagrange_cross3 (e₁ e₂ v : Fin 3 → ℝ) (c : Fin 3) :
    dot3 (cross3 e₁ e₂) (cross3 e₁ e₂) * v c -
      dot3 (cross3 e₁ e₂) v * cross3 e₁ e₂ c =
    dot3 (cross3 e₂ (cross3 e₁ e₂)) v * e₁ c +
      dot3 (cross3 (cross3 e₁ e₂) e₁) v * e₂ c := by
  fin_cases c <;> simp [dot3, cross3] <;> ring

lemma triHeight_mem_tri3 {w : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ tri3 w) : triHeight w x = 0 := by
  rw [mem_tri3_iff] at hx
  obtain ⟨μ₀, μ₁, μ₂, _, _, _, hsum, hcoord⟩ := hx
  have hx0 := hcoord 0; have hx1 := hcoord 1; have hx2 := hcoord 2
  have hμ₀ : μ₀ = 1 - μ₁ - μ₂ := by linarith
  simp only [triHeight, triNormal, dot3, cross3, sub3, hx0, hx1, hx2, hμ₀]
  ring

lemma triHeight_line3 (w : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (p q x : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hx : ∀ c : Fin 3, x c = (1 - t) * p c + t * q c) :
    triHeight w x = (1 - t) * triHeight w p + t * triHeight w q := by
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
  simp only [triHeight, dot3, sub3, hx0, hx1, hx2]
  ring

/-- Exact halfspace characterization of membership in a non-degenerate triangle `tri3 w`. -/
lemma mem_tri3_of_normal_ne_zero {w : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hN : triNormal w ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ tri3 w ↔
      triHeight w x = 0 ∧
      0 ≤ dot3 (cross3 (triNormal w) (sub3 (w 2) (w 1))) (sub3 x (w 1)) ∧
      0 ≤ dot3 (cross3 (triNormal w) (sub3 (w 0) (w 2))) (sub3 x (w 2)) ∧
      0 ≤ dot3 (cross3 (triNormal w) (sub3 (w 1) (w 0))) (sub3 x (w 0)) := by
  let N := triNormal w
  let D := dot3 N N
  have hD : 0 < D := dot3_self_pos_of_ne_zero hN
  let ν₀ := dot3 (cross3 N (sub3 (w 2) (w 1))) (sub3 x (w 1))
  let ν₁ := dot3 (cross3 N (sub3 (w 0) (w 2))) (sub3 x (w 2))
  let ν₂ := dot3 (cross3 N (sub3 (w 1) (w 0))) (sub3 x (w 0))
  have hsum_ν : ν₀ + ν₁ + ν₂ = D := by
    simp only [ν₀, ν₁, ν₂, D, N, triNormal, dot3, cross3, sub3]
    ring
  have hcoord_ν : ∀ c : Fin 3,
      ν₀ * w 0 c + ν₁ * w 1 c + ν₂ * w 2 c = D * x c - triHeight w x * N c := by
    intro c
    match c with
    | 0 => simp only [ν₀, ν₁, ν₂, D, N, triHeight, triNormal, dot3, cross3, sub3]; ring
    | 1 => simp only [ν₀, ν₁, ν₂, D, N, triHeight, triNormal, dot3, cross3, sub3]; ring
    | 2 => simp only [ν₀, ν₁, ν₂, D, N, triHeight, triNormal, dot3, cross3, sub3]; ring
  constructor
  · intro hx
    have hht : triHeight w x = 0 := triHeight_mem_tri3 hx
    rw [mem_tri3_iff] at hx
    obtain ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, hco⟩ := hx
    have hx0 := hco 0; have hx1 := hco 1; have hx2 := hco 2
    have hμ₀ : μ₀ = 1 - μ₁ - μ₂ := by linarith
    have heq₀ : ν₀ = μ₀ * D := by
      simp only [ν₀, D, N, triNormal, dot3, cross3, sub3, hx0, hx1, hx2, hμ₀]
      ring
    have heq₁ : ν₁ = μ₁ * D := by
      simp only [ν₁, D, N, triNormal, dot3, cross3, sub3, hx0, hx1, hx2, hμ₀]
      ring
    have heq₂ : ν₂ = μ₂ * D := by
      simp only [ν₂, D, N, triNormal, dot3, cross3, sub3, hx0, hx1, hx2, hμ₀]
      ring
    exact ⟨hht, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hht, hν₀, hν₁, hν₂⟩
    rw [mem_tri3_iff]
    refine ⟨ν₀ / D, ν₁ / D, ν₂ / D, div_nonneg hν₀ hD.le, div_nonneg hν₁ hD.le,
      div_nonneg hν₂ hD.le, ?_, fun c ↦ ?_⟩
    · rw [← add_div, ← add_div, hsum_ν, div_self hD.ne']
    · have hc := hcoord_ν c
      rw [hht, zero_mul, sub_zero] at hc
      have hmul : D * (ν₀ / D * w 0 c + ν₁ / D * w 1 c + ν₂ / D * w 2 c) = D * x c := by
        field_simp [hD.ne']
        linarith
      exact mul_left_cancel₀ hD.ne' hmul.symm

/-- Generic 1-step affine support reduction on `Fin (k + 1)`: if `∑ c_i = 0`, `∑ c_i v_i = 0`,
and `c ≠ 0`, then every point in `convexHull (range v)` lies in some facet `v ∘ i.succAbove`. -/
lemma mem_convexHull_facet_of_affine_dep {k : ℕ}
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin 3))
    {c : Fin (k + 1) → ℝ} (hc_ne : c ≠ 0) (hc_sum : ∑ i, c i = 0)
    (hc_vec : ∀ d : Fin 3, ∑ i, c i * v i d = 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ i₀ : Fin (k + 1), x ∈ convexHull ℝ (Set.range (v ∘ i₀.succAbove)) := by
  classical
  rw [mem_convexHull_range_fin_iff] at hx
  obtain ⟨w, hw_nn, hw_sum, hw_co⟩ := hx
  -- If some weight is already 0, drop that vertex directly.
  by_cases hzero : ∃ i₀ : Fin (k + 1), w i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    refine ⟨i₀, ?_⟩
    rw [mem_convexHull_range_fin_iff]
    refine ⟨fun j ↦ w (i₀.succAbove j), fun j ↦ hw_nn _, ?_, fun d ↦ ?_⟩
    · have hsplit := Fin.sum_univ_succAbove (fun i ↦ w i) i₀
      linarith
    · have hsplit := Fin.sum_univ_succAbove (fun i ↦ w i * v i d) i₀
      have hco := hw_co d
      rw [hi₀, zero_mul, zero_add] at hsplit
      simpa [Function.comp] using hsplit.symm.trans hco
  push Not at hzero
  have hw_pos : ∀ i, 0 < w i := fun i ↦ lt_of_le_of_ne (hw_nn i) (Ne.symm (hzero i))
  -- Negate `c` if needed so `∃ i, 0 < c i`.
  have hex_pos : ∃ c' : Fin (k + 1) → ℝ,
      (∃ i, 0 < c' i) ∧ (∑ i, c' i = 0) ∧ (∀ d : Fin 3, ∑ i, c' i * v i d = 0) := by
    have hne : ∃ i, c i ≠ 0 := by
      by_contra hall; push Not at hall; exact hc_ne (funext hall)
    rcases hne with ⟨i, hi⟩
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · refine ⟨fun j ↦ -c j, ⟨i, neg_pos.mpr hlt⟩, ?_, fun d ↦ ?_⟩
      · simp [hc_sum]
      · simp [Finset.sum_neg_distrib, hc_vec d]
    · exact ⟨c, ⟨i, hgt⟩, hc_sum, hc_vec⟩
  obtain ⟨c', ⟨ip, hip⟩, hc'_sum, hc'_vec⟩ := hex_pos
  let Spos : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ 0 < c' i
  have hSpos_ne : Spos.Nonempty := ⟨ip, Finset.mem_filter.mpr ⟨Finset.mem_univ ip, hip⟩⟩
  obtain ⟨i₀, hi₀S, hi₀_min⟩ := Finset.exists_min_image Spos (fun i ↦ w i / c' i) hSpos_ne
  have hc'i₀ : 0 < c' i₀ := (Finset.mem_filter.mp hi₀S).2
  let t : ℝ := w i₀ / c' i₀
  have ht_pos : 0 < t := div_pos (hw_pos i₀) hc'i₀
  let w' : Fin (k + 1) → ℝ := fun i ↦ w i - t * c' i
  have hw'i₀ : w' i₀ = 0 := by
    dsimp only [w', t]
    rw [div_mul_cancel₀ _ hc'i₀.ne', sub_self]
  have hw'_nn : ∀ i, 0 ≤ w' i := by
    intro i
    dsimp only [w']
    by_cases hci : 0 < c' i
    · have hle : t ≤ w i / c' i := hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)
      have hmul : t * c' i ≤ w i := (le_div_iff₀ hci).mp hle
      linarith
    · push Not at hci
      have : t * c' i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hci
      linarith [hw_nn i]
  have hw'_sum : ∑ i, w' i = 1 := by
    dsimp only [w']
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, hc'_sum, mul_zero, sub_zero]
  have hw'_co : ∀ d : Fin 3, ∑ i, w' i * v i d = x d := by
    intro d
    have hsub : ∀ i, w' i * v i d = w i * v i d - t * (c' i * v i d) := fun i ↦ by
      dsimp only [w']; ring
    simp_rw [hsub]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw_co d, hc'_vec d, mul_zero, sub_zero]
  refine ⟨i₀, ?_⟩
  rw [mem_convexHull_range_fin_iff]
  refine ⟨fun j ↦ w' (i₀.succAbove j), fun j ↦ hw'_nn _, ?_, fun d ↦ ?_⟩
  · have hsplit := Fin.sum_univ_succAbove (fun i ↦ w' i) i₀
    linarith
  · have hsplit := Fin.sum_univ_succAbove (fun i ↦ w' i * v i d) i₀
    have hco := hw'_co d
    rw [hw'i₀, zero_mul, zero_add] at hsplit
    simpa [Function.comp] using hsplit.symm.trans hco

/-- Degenerate triangle (`triNormal w = 0`) is the union of its 3 edges. -/
lemma mem_tri3_of_normal_eq_zero {w : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hN : triNormal w = 0) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ tri3 w ↔ ∃ i j : Fin 3, x ∈ seg3 (w i) (w j) := by
  constructor
  · intro hx
    have hdep : ∃ c : Fin 3 → ℝ, c ≠ 0 ∧ (∑ i, c i = 0) ∧
        ∀ d : Fin 3, ∑ i, c i * w i d = 0 := by
      let e₁ := sub3 (w 1) (w 0)
      let e₂ := sub3 (w 2) (w 0)
      by_cases he₁ : e₁ = 0
      · refine ⟨fun i ↦ match i with | 0 => -1 | 1 => 1 | 2 => 0, ?_, ?_, fun d ↦ ?_⟩
        · intro h; have := congrFun h 1; norm_num at this
        · rw [Fin.sum_univ_three]; norm_num
        · rw [Fin.sum_univ_three]
          have hd : w 1 d - w 0 d = 0 := congrFun he₁ d
          change (-1 : ℝ) * w 0 d + 1 * w 1 d + 0 * w 2 d = 0
          linarith
      · have hex : ∃ k : Fin 3, e₁ k ≠ 0 := by
          by_contra h; push Not at h; exact he₁ (funext h)
        obtain ⟨k, hk⟩ := hex
        refine ⟨fun i ↦ match i with | 0 => e₁ k - e₂ k | 1 => e₂ k | 2 => -e₁ k,
          ?_, ?_, fun d ↦ ?_⟩
        · intro h; have := congrFun h 2; change -e₁ k = 0 at this; exact hk (neg_eq_zero.mp this)
        · rw [Fin.sum_univ_three]; change (e₁ k - e₂ k) + e₂ k + -e₁ k = 0; ring
        · rw [Fin.sum_univ_three]
          have hcross : e₁ k * e₂ d = e₂ k * e₁ d := by
            have h0 := congrFun hN 0; have h1 := congrFun hN 1; have h2 := congrFun hN 2
            simp only [triNormal, cross3, Pi.zero_apply] at h0 h1 h2
            dsimp only [e₁, e₂]
            match k, d with
            | 0, 0 | 1, 1 | 2, 2 => ring
            | 0, 1 | 1, 0 => linarith
            | 0, 2 | 2, 0 => linarith
            | 1, 2 | 2, 1 => linarith
          change (e₁ k - e₂ k) * w 0 d + e₂ k * w 1 d + -e₁ k * w 2 d = 0
          dsimp only [e₁, e₂, sub3] at hcross ⊢
          linarith
    obtain ⟨c, hc_ne, hc_sum, hc_vec⟩ := hdep
    obtain ⟨i₀, hi₀⟩ := mem_convexHull_facet_of_affine_dep w hc_ne hc_sum hc_vec hx
    refine ⟨i₀.succAbove 0, i₀.succAbove 1, ?_⟩
    have hrange : Set.range (w ∘ i₀.succAbove) =
        Set.range ![w (i₀.succAbove 0), w (i₀.succAbove 1)] := by
      ext y; simp only [Set.mem_range, Function.comp]
      constructor
      · rintro ⟨j, rfl⟩; fin_cases j
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rintro ⟨j, rfl⟩; fin_cases j
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    simpa only [seg3, ← hrange] using hi₀
  · rintro ⟨i, j, hx⟩
    exact seg3_subset_tri3 w i j hx

/-- Signed volume determinant of a 3D tetrahedron `u : Fin 4 → EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def tetDet (u : Fin 4 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  det3 (sub3 (u 1) (u 0)) (sub3 (u 2) (u 0)) (sub3 (u 3) (u 0))

/-- Exact 4-halfspace membership criterion for a non-degenerate 3D tetrahedron (`tetDet u ≠ 0`). -/
lemma mem_geomSimplex3_of_det_ne_zero {u : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hΔ : tetDet u ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    let e₁ := sub3 (u 1) (u 0)
    let e₂ := sub3 (u 2) (u 0)
    let e₃ := sub3 (u 3) (u 0)
    let ν₁ := dot3 (cross3 e₂ e₃) (sub3 x (u 0))
    let ν₂ := dot3 (cross3 e₃ e₁) (sub3 x (u 0))
    let ν₃ := dot3 (cross3 e₁ e₂) (sub3 x (u 0))
    let ν₀ := tetDet u - ν₁ - ν₂ - ν₃
    x ∈ geomSimplex u ↔
      (0 < tetDet u ∧ 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧ 0 ≤ ν₂ ∧ 0 ≤ ν₃) ∨
      (tetDet u < 0 ∧ ν₀ ≤ 0 ∧ ν₁ ≤ 0 ∧ ν₂ ≤ 0 ∧ ν₃ ≤ 0) := by
  intro e₁ e₂ e₃ ν₁ ν₂ ν₃ ν₀
  have hco_ν : ∀ c : Fin 3,
      ν₀ * u 0 c + ν₁ * u 1 c + ν₂ * u 2 c + ν₃ * u 3 c = tetDet u * x c := by
    intro c
    match c with
    | 0 => simp only [ν₀, ν₁, ν₂, ν₃, tetDet, det3, dot3, cross3, e₁, e₂, e₃, sub3]; ring
    | 1 => simp only [ν₀, ν₁, ν₂, ν₃, tetDet, det3, dot3, cross3, e₁, e₂, e₃, sub3]; ring
    | 2 => simp only [ν₀, ν₁, ν₂, ν₃, tetDet, det3, dot3, cross3, e₁, e₂, e₃, sub3]; ring
  constructor
  · intro hx
    rw [mem_geomSimplex_iff] at hx
    obtain ⟨lam, hnn, hsum, hco⟩ := hx
    rw [Fin.sum_univ_four] at hsum
    have hx0 := hco 0; have hx1 := hco 1; have hx2 := hco 2
    rw [Fin.sum_univ_four] at hx0 hx1 hx2
    have hlam₀ : lam 0 = 1 - lam 1 - lam 2 - lam 3 := by linarith
    have h1 : ν₁ = lam 1 * tetDet u := by
      simp only [ν₁, tetDet, det3, dot3, cross3, e₂, e₃, sub3, ← hx0, ← hx1, ← hx2, hlam₀]; ring
    have h2 : ν₂ = lam 2 * tetDet u := by
      simp only [ν₂, tetDet, det3, dot3, cross3, e₁, e₃, sub3, ← hx0, ← hx1, ← hx2, hlam₀]; ring
    have h3 : ν₃ = lam 3 * tetDet u := by
      simp only [ν₃, tetDet, det3, dot3, cross3, e₁, e₂, sub3, ← hx0, ← hx1, ← hx2, hlam₀]; ring
    have h0 : ν₀ = lam 0 * tetDet u := by dsimp only [ν₀]; rw [h1, h2, h3, hlam₀]; ring
    rcases lt_or_gt_of_ne hΔ with hneg | hpos
    · right
      exact ⟨hneg, by nlinarith [hnn 0], by nlinarith [hnn 1],
        by nlinarith [hnn 2], by nlinarith [hnn 3]⟩
    · left
      exact ⟨hpos, by nlinarith [hnn 0], by nlinarith [hnn 1],
        by nlinarith [hnn 2], by nlinarith [hnn 3]⟩
  · intro h
    rw [mem_geomSimplex_iff]
    refine ⟨fun i ↦ match i with
      | 0 => ν₀ / tetDet u | 1 => ν₁ / tetDet u | 2 => ν₂ / tetDet u | 3 => ν₃ / tetDet u,
      fun i ↦ ?_, ?_, fun c ↦ ?_⟩
    · rcases h with ⟨hp, h0, h1, h2, h3⟩ | ⟨hn, h0, h1, h2, h3⟩
      · match i with
        | 0 => exact div_nonneg h0 hp.le
        | 1 => exact div_nonneg h1 hp.le
        | 2 => exact div_nonneg h2 hp.le
        | 3 => exact div_nonneg h3 hp.le
      · match i with
        | 0 => exact div_nonneg_of_nonpos h0 hn.le
        | 1 => exact div_nonneg_of_nonpos h1 hn.le
        | 2 => exact div_nonneg_of_nonpos h2 hn.le
        | 3 => exact div_nonneg_of_nonpos h3 hn.le
    · rw [Fin.sum_univ_four]
      have : ν₀ + ν₁ + ν₂ + ν₃ = tetDet u := by dsimp only [ν₀]; ring
      change ν₀ / tetDet u + ν₁ / tetDet u + ν₂ / tetDet u + ν₃ / tetDet u = 1
      field_simp [hΔ]
      linarith
    · rw [Fin.sum_univ_four]
      change ν₀ / tetDet u * u 0 c + ν₁ / tetDet u * u 1 c +
          ν₂ / tetDet u * u 2 c + ν₃ / tetDet u * u 3 c = x c
      have hmul : tetDet u * (ν₀ / tetDet u * u 0 c + ν₁ / tetDet u * u 1 c +
          ν₂ / tetDet u * u 2 c + ν₃ / tetDet u * u 3 c) = tetDet u * x c := by
        field_simp [hΔ]
        exact hco_ν c
      exact mul_left_cancel₀ hΔ hmul

/-- Degenerate tetrahedron (`tetDet u = 0`) is the union of its 4 triangular facets. -/
lemma mem_geomSimplex3_of_det_eq_zero {u : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hΔ : tetDet u = 0) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ geomSimplex u ↔ ∃ i : Fin 4, x ∈ tri3 (u ∘ i.succAbove) := by
  constructor
  · intro hx
    let e₁ := sub3 (u 1) (u 0)
    let e₂ := sub3 (u 2) (u 0)
    let e₃ := sub3 (u 3) (u 0)
    let N := cross3 e₁ e₂
    have hdep : ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ (∑ i, c i = 0) ∧
        ∀ d : Fin 3, ∑ i, c i * u i d = 0 := by
      by_cases hN : N = 0
      · by_cases he₁ : e₁ = 0
        · refine ⟨fun i ↦ match i with | 0 => -1 | 1 => 1 | 2 => 0 | 3 => 0,
            ?_, ?_, fun d ↦ ?_⟩
          · intro h; have := congrFun h 1; norm_num at this
          · rw [Fin.sum_univ_four]; norm_num
          · rw [Fin.sum_univ_four]
            have hd : u 1 d - u 0 d = 0 := congrFun he₁ d
            change (-1 : ℝ) * u 0 d + 1 * u 1 d + 0 * u 2 d + 0 * u 3 d = 0
            linarith
        · have hex : ∃ k : Fin 3, e₁ k ≠ 0 := by
            by_contra h; push Not at h; exact he₁ (funext h)
          obtain ⟨k, hk⟩ := hex
          refine ⟨fun i ↦ match i with | 0 => e₁ k - e₂ k | 1 => e₂ k | 2 => -e₁ k | 3 => 0,
            ?_, ?_, fun d ↦ ?_⟩
          · intro h; have := congrFun h 2; change -e₁ k = 0 at this; exact hk (neg_eq_zero.mp this)
          · rw [Fin.sum_univ_four]; change (e₁ k - e₂ k) + e₂ k + -e₁ k + 0 = 0; ring
          · rw [Fin.sum_univ_four]
            have hcross : e₁ k * e₂ d = e₂ k * e₁ d := by
              have h0 := congrFun hN 0; have h1 := congrFun hN 1; have h2 := congrFun hN 2
              simp only [N, cross3, Pi.zero_apply] at h0 h1 h2
              match k, d with
              | 0, 0 | 1, 1 | 2, 2 => ring
              | 0, 1 | 1, 0 => linarith
              | 0, 2 | 2, 0 => linarith
              | 1, 2 | 2, 1 => linarith
            change (e₁ k - e₂ k) * u 0 d + e₂ k * u 1 d + -e₁ k * u 2 d + 0 * u 3 d = 0
            dsimp only [e₁, e₂, sub3] at hcross ⊢; linarith
      · let D := dot3 N N
        have hD : 0 < D := dot3_self_pos_of_ne_zero hN
        let a₁ := dot3 (cross3 e₂ N) e₃
        let a₂ := dot3 (cross3 N e₁) e₃
        refine ⟨fun i ↦ match i with | 0 => D - a₁ - a₂ | 1 => a₁ | 2 => a₂ | 3 => -D,
          ?_, ?_, fun d ↦ ?_⟩
        · intro h; have := congrFun h 3; change -D = 0 at this; linarith
        · rw [Fin.sum_univ_four]; change (D - a₁ - a₂) + a₁ + a₂ + -D = 0; ring
        · rw [Fin.sum_univ_four]
          have hlag := lagrange_cross3 e₁ e₂ e₃ d
          have hdot0 : dot3 N e₃ = 0 := hΔ
          dsimp only [D, N, a₁, a₂, e₁, e₂, e₃, sub3] at hlag hdot0 ⊢
          rw [hdot0, zero_mul, sub_zero] at hlag
          change (dot3 (cross3 (sub3 (u 1) (u 0)) (sub3 (u 2) (u 0)))
              (cross3 (sub3 (u 1) (u 0)) (sub3 (u 2) (u 0))) -
            dot3 (cross3 (sub3 (u 2) (u 0)) (cross3 (sub3 (u 1) (u 0)) (sub3 (u 2) (u 0))))
              (sub3 (u 3) (u 0)) -
            dot3 (cross3 (cross3 (sub3 (u 1) (u 0)) (sub3 (u 2) (u 0))) (sub3 (u 1) (u 0)))
              (sub3 (u 3) (u 0))) * u 0 d +
            dot3 (cross3 (sub3 (u 2) (u 0)) (cross3 (sub3 (u 1) (u 0)) (sub3 (u 2) (u 0))))
              (sub3 (u 3) (u 0)) * u 1 d +
            dot3 (cross3 (cross3 (sub3 (u 1) (u 0)) (sub3 (u 2) (u 0))) (sub3 (u 1) (u 0)))
              (sub3 (u 3) (u 0)) * u 2 d +
            -dot3 (cross3 (sub3 (u 1) (u 0)) (sub3 (u 2) (u 0)))
              (cross3 (sub3 (u 1) (u 0)) (sub3 (u 2) (u 0))) * u 3 d = 0
          linarith
    obtain ⟨c, hc_ne, hc_sum, hc_vec⟩ := hdep
    exact mem_convexHull_facet_of_affine_dep u hc_ne hc_sum hc_vec hx
  · rintro ⟨i, hx⟩
    exact convexHull_mono (Set.range_comp_subset_range _ _) hx

/-- Support-reduction characterization of tetrahedron intersection in `ℝ^3` (`main.tex:469-471`),
holding unconditionally for ALL (possibly degenerate) tetrahedra. -/
lemma geomSimplex3_inter_iff (u v : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    (geomSimplex u ∩ geomSimplex v).Nonempty ↔
      (∃ a : Fin 4, u a ∈ geomSimplex v) ∨
      (∃ b : Fin 4, v b ∈ geomSimplex u) ∨
      (∃ a₁ a₂ b₀ : Fin 4, (seg3 (u a₁) (u a₂) ∩ tri3 (v ∘ b₀.succAbove)).Nonempty) ∨
      (∃ b₁ b₂ a₀ : Fin 4, (tri3 (u ∘ a₀.succAbove) ∩ seg3 (v b₁) (v b₂)).Nonempty) := by
  classical
  constructor
  · intro hne
    let Good (k : ℕ) : Prop :=
      ∃ (lam μ : Fin 4 → ℝ), (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ μ j) ∧
        (∑ i, lam i = 1) ∧ (∑ j, μ j = 1) ∧
        (∀ c : Fin 3, ∑ i, lam i * u i c = ∑ j, μ j * v j c) ∧
        (Finset.univ.filter fun i : Fin 4 ↦ 0 < lam i).card +
          (Finset.univ.filter fun j : Fin 4 ↦ 0 < μ j).card = k
    have hex : ∃ k, Good k := by
      rcases hne with ⟨x, hxu, hxv⟩
      rw [mem_geomSimplex_iff] at hxu hxv
      obtain ⟨lam, hlamn, hlams, hlamc⟩ := hxu
      obtain ⟨μ, hμn, hμs, hμc⟩ := hxv
      exact ⟨_, lam, μ, hlamn, hμn, hlams, hμs, fun c ↦ (hlamc c).trans (hμc c).symm, rfl⟩
    let kMin := Nat.find hex
    obtain ⟨lam, μ, hlamn, hμn, hlams, hμs, hco, hkEq⟩ := Nat.find_spec hex
    let A : Finset (Fin 4) := Finset.univ.filter fun i ↦ 0 < lam i
    let B : Finset (Fin 4) := Finset.univ.filter fun j ↦ 0 < μ j
    have hAB_le5 : A.card + B.card ≤ 5 := by
      by_contra hgt
      push Not at hgt
      -- Build linear map `L : (A ⊕ B → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)` and find a nonzero kernel vector.
      let L : (A ⊕ B → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
        { toFun := fun δ r ↦
            match r with
            | ⟨0, _⟩ => ∑ a : A, δ (Sum.inl a)
            | ⟨1, _⟩ => ∑ b : B, δ (Sum.inr b)
            | ⟨2, _⟩ => (∑ a : A, δ (Sum.inl a) * u a.1 0) - ∑ b : B, δ (Sum.inr b) * v b.1 0
            | ⟨3, _⟩ => (∑ a : A, δ (Sum.inl a) * u a.1 1) - ∑ b : B, δ (Sum.inr b) * v b.1 1
            | ⟨4, _⟩ => (∑ a : A, δ (Sum.inl a) * u a.1 2) - ∑ b : B, δ (Sum.inr b) * v b.1 2
          map_add' := fun δ₁ δ₂ ↦ by
            funext r
            fin_cases r <;> simp [add_mul, Finset.sum_add_distrib] <;> ring
          map_smul' := fun s δ ↦ by
            funext r
            fin_cases r <;>
              simp [smul_eq_mul, mul_assoc, Finset.mul_sum, mul_sub] }
      have hnot_inj : ¬ Function.Injective L := by
        intro hinj
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_sum, Fintype.card_coe,
          Fintype.card_coe, Fintype.card_fin] at hle
        omega
      have hex_ker : ∃ δ : A ⊕ B → ℝ, δ ≠ 0 ∧ L δ = 0 := by
        by_contra h
        push Not at h
        apply hnot_inj
        intro x y hxy
        have h0 : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
        by_contra hne
        exact h (x - y) (sub_ne_zero.mpr hne) h0
      obtain ⟨δ₀, hδ₀ne, hLδ₀⟩ := hex_ker
      have hex_pos : ∃ δ : A ⊕ B → ℝ, (∃ z, 0 < δ z) ∧ L δ = 0 := by
        have hne : ∃ z, δ₀ z ≠ 0 := by
          by_contra h; push Not at h; exact hδ₀ne (funext h)
        rcases hne with ⟨z, hz⟩
        rcases lt_or_gt_of_ne hz with hlt | hgt'
        · exact ⟨-δ₀, ⟨z, by simp [hlt]⟩, by rw [map_neg, hLδ₀, neg_zero]⟩
        · exact ⟨δ₀, ⟨z, hgt'⟩, hLδ₀⟩
      obtain ⟨δ, ⟨zp, hzp⟩, hLδ⟩ := hex_pos
      let w0 : A ⊕ B → ℝ := Sum.elim (fun a ↦ lam a.1) (fun b ↦ μ b.1)
      have hw0_pos : ∀ z : A ⊕ B, 0 < w0 z := by
        rintro (a | b)
        · exact (Finset.mem_filter.mp a.2).2
        · exact (Finset.mem_filter.mp b.2).2
      let Spos : Finset (A ⊕ B) := Finset.univ.filter fun z ↦ 0 < δ z
      have hSpos_ne : Spos.Nonempty := ⟨zp, Finset.mem_filter.mpr ⟨Finset.mem_univ zp, hzp⟩⟩
      obtain ⟨z₀, hz₀S, hz₀_min⟩ := Finset.exists_min_image Spos (fun z ↦ w0 z / δ z) hSpos_ne
      have hδz₀ : 0 < δ z₀ := (Finset.mem_filter.mp hz₀S).2
      let t : ℝ := w0 z₀ / δ z₀
      have ht_pos : 0 < t := div_pos (hw0_pos z₀) hδz₀
      let lam' : Fin 4 → ℝ := fun i ↦ if hi : i ∈ A then lam i - t * δ (Sum.inl ⟨i, hi⟩) else 0
      let μ' : Fin 4 → ℝ := fun j ↦ if hj : j ∈ B then μ j - t * δ (Sum.inr ⟨j, hj⟩) else 0
      have hlam'_nn : ∀ i, 0 ≤ lam' i := by
        intro i
        dsimp only [lam']
        split_ifs with hi
        · by_cases hpos : 0 < δ (Sum.inl ⟨i, hi⟩)
          · have hle : t ≤ lam i / δ (Sum.inl ⟨i, hi⟩) :=
              hz₀_min _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
            linarith [(le_div_iff₀ hpos).mp hle]
          · push Not at hpos
            have : t * δ (Sum.inl ⟨i, hi⟩) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hpos
            linarith [hlamn i]
        · exact le_rfl
      have hμ'_nn : ∀ j, 0 ≤ μ' j := by
        intro j
        dsimp only [μ']
        split_ifs with hj
        · by_cases hpos : 0 < δ (Sum.inr ⟨j, hj⟩)
          · have hle : t ≤ μ j / δ (Sum.inr ⟨j, hj⟩) :=
              hz₀_min _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
            linarith [(le_div_iff₀ hpos).mp hle]
          · push Not at hpos
            have : t * δ (Sum.inr ⟨j, hj⟩) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hpos
            linarith [hμn j]
        · exact le_rfl
      have hlam_off : ∀ i, i ∉ A → lam i = 0 := fun i hi ↦ by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact le_antisymm hi (hlamn i)
      have hμ_off : ∀ j, j ∉ B → μ j = 0 := fun j hj ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact le_antisymm hj (hμn j)
      have hL0 : ∑ a : A, δ (Sum.inl a) = 0 := congrFun hLδ 0
      have hL1 : ∑ b : B, δ (Sum.inr b) = 0 := congrFun hLδ 1
      have hlam'_sum : ∑ i, lam' i = 1 := by
        have h1 : ∑ i : Fin 4, lam' i = ∑ i ∈ A, lam' i :=
          (Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ by simp [lam', hi]).symm
        have h2 : ∑ i : Fin 4, lam i = ∑ i ∈ A, lam i :=
          (Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ hlam_off i hi).symm
        rw [h1, ← Finset.sum_attach A]
        have h3 : ∑ a ∈ A.attach, lam' a.1 = ∑ a : A, (lam a.1 - t * δ (Sum.inl a)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_; simp [lam', a.2]
        rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, hL0, mul_zero, sub_zero]
        have h4 : ∑ a : A, lam a.1 = ∑ i ∈ A, lam i := Finset.sum_attach A (fun i ↦ lam i)
        linarith
      have hμ'_sum : ∑ j, μ' j = 1 := by
        have h1 : ∑ j : Fin 4, μ' j = ∑ j ∈ B, μ' j :=
          (Finset.sum_subset (Finset.subset_univ B) fun j _ hj ↦ by simp [μ', hj]).symm
        have h2 : ∑ j : Fin 4, μ j = ∑ j ∈ B, μ j :=
          (Finset.sum_subset (Finset.subset_univ B) fun j _ hj ↦ hμ_off j hj).symm
        rw [h1, ← Finset.sum_attach B]
        have h3 : ∑ b ∈ B.attach, μ' b.1 = ∑ b : B, (μ b.1 - t * δ (Sum.inr b)) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_; simp [μ', b.2]
        rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, hL1, mul_zero, sub_zero]
        have h4 : ∑ b : B, μ b.1 = ∑ j ∈ B, μ j := Finset.sum_attach B (fun j ↦ μ j)
        linarith
      have hco' : ∀ c : Fin 3, ∑ i, lam' i * u i c = ∑ j, μ' j * v j c := by
        intro c
        have hLc : (∑ a : A, δ (Sum.inl a) * u a.1 c) - ∑ b : B, δ (Sum.inr b) * v b.1 c = 0 := by
          fin_cases c
          · exact congrFun hLδ 2
          · exact congrFun hLδ 3
          · exact congrFun hLδ 4
        have hL_eq : ∑ i, lam' i * u i c =
            (∑ i, lam i * u i c) - t * ∑ a : A, δ (Sum.inl a) * u a.1 c := by
          have h1 : ∑ i : Fin 4, lam' i * u i c = ∑ i ∈ A, lam' i * u i c :=
            (Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ by simp [lam', hi]).symm
          have h2 : ∑ i : Fin 4, lam i * u i c = ∑ i ∈ A, lam i * u i c :=
            (Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ by simp [hlam_off i hi]).symm
          rw [h1, ← Finset.sum_attach A]
          have h3 : ∑ a ∈ A.attach, lam' a.1 * u a.1 c =
              ∑ a : A, (lam a.1 * u a.1 c - t * (δ (Sum.inl a) * u a.1 c)) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_; simp only [lam', a.2, ↓reduceDIte]; ring
          rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, h2]
          congr 1; exact Finset.sum_attach A (fun i ↦ lam i * u i c)
        have hR_eq : ∑ j, μ' j * v j c =
            (∑ j, μ j * v j c) - t * ∑ b : B, δ (Sum.inr b) * v b.1 c := by
          have h1 : ∑ j : Fin 4, μ' j * v j c = ∑ j ∈ B, μ' j * v j c :=
            (Finset.sum_subset (Finset.subset_univ B) fun j _ hj ↦ by simp [μ', hj]).symm
          have h2 : ∑ j : Fin 4, μ j * v j c = ∑ j ∈ B, μ j * v j c :=
            (Finset.sum_subset (Finset.subset_univ B) fun j _ hj ↦ by simp [hμ_off j hj]).symm
          rw [h1, ← Finset.sum_attach B]
          have h3 : ∑ b ∈ B.attach, μ' b.1 * v b.1 c =
              ∑ b : B, (μ b.1 * v b.1 c - t * (δ (Sum.inr b) * v b.1 c)) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_; simp only [μ', b.2, ↓reduceDIte]; ring
          rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, h2]
          congr 1; exact Finset.sum_attach B (fun j ↦ μ j * v j c)
        have hLc' : ∑ a : A, δ (Sum.inl a) * u a.1 c = ∑ b : B, δ (Sum.inr b) * v b.1 c := by
          linarith
        rw [hLc'] at hL_eq
        linarith [hco c]
      let A' : Finset (Fin 4) := Finset.univ.filter fun i ↦ 0 < lam' i
      let B' : Finset (Fin 4) := Finset.univ.filter fun j ↦ 0 < μ' j
      have hA'sub : A' ⊆ A := fun i hi ↦ by
        have hpos : 0 < lam' i := (Finset.mem_filter.mp hi).2
        by_contra hnot; simp [lam', hnot] at hpos
      have hB'sub : B' ⊆ B := fun j hj ↦ by
        have hpos : 0 < μ' j := (Finset.mem_filter.mp hj).2
        by_contra hnot; simp [μ', hnot] at hpos
      have hstrict : A'.card + B'.card < A.card + B.card := by
        rcases z₀ with a₀ | b₀
        · have hnot : a₀.1 ∉ A' := by
            intro hmem
            have hpos : 0 < lam' a₀.1 := (Finset.mem_filter.mp hmem).2
            have h0 : lam' a₀.1 = 0 := by
              simp only [lam', a₀.2, ↓reduceDIte, t, w0, Sum.elim_inl]
              rw [div_mul_cancel₀ _ hδz₀.ne', sub_self]
            linarith
          have hltA : A'.card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hA'sub, fun heq ↦ hnot (heq.symm ▸ a₀.2)⟩)
          have hleB : B'.card ≤ B.card := Finset.card_le_card hB'sub
          omega
        · have hnot : b₀.1 ∉ B' := by
            intro hmem
            have hpos : 0 < μ' b₀.1 := (Finset.mem_filter.mp hmem).2
            have h0 : μ' b₀.1 = 0 := by
              simp only [μ', b₀.2, ↓reduceDIte, t, w0, Sum.elim_inr]
              rw [div_mul_cancel₀ _ hδz₀.ne', sub_self]
            linarith
          have hltB : B'.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hB'sub, fun heq ↦ hnot (heq.symm ▸ b₀.2)⟩)
          have hleA : A'.card ≤ A.card := Finset.card_le_card hA'sub
          omega
      have hgood' : Good (A'.card + B'.card) :=
        ⟨lam', μ', hlam'_nn, hμ'_nn, hlam'_sum, hμ'_sum, hco', rfl⟩
      have hmin := Nat.find_min hex (show A'.card + B'.card < kMin by
        change A'.card + B'.card < Nat.find hex
        rw [← hkEq]
        exact hstrict)
      exact hmin hgood'
    -- Now `A.card ≥ 1`, `B.card ≥ 1`, and `A.card + B.card ≤ 5`!
    have hA_pos : 1 ≤ A.card := by
      by_contra h0
      have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
      have : ∑ i : Fin 4, lam i = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hnot : i ∉ A := by simp [hA0]
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (hlamn i)
      linarith
    have hB_pos : 1 ≤ B.card := by
      by_contra h0
      have hB0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
      have : ∑ j : Fin 4, μ j = 0 := Finset.sum_eq_zero fun j _ ↦ by
        have hnot : j ∉ B := by simp [hB0]
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (hμn j)
      linarith
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun c ↦ ∑ i, lam i * u i c
    have hx_v : ∀ c : Fin 3, ∑ j, μ j * v j c = x c := fun c ↦ (hco c).symm
    have hlam_off : ∀ i, i ∉ A → lam i = 0 := fun i hi ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hlamn i)
    have hμ_off : ∀ j, j ∉ B → μ j = 0 := fun j hj ↦ by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact le_antisymm hj (hμn j)
    by_cases hA1 : A.card = 1
    · obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hA1
      have hlama : lam a = 1 := by
        have : ∑ i : Fin 4, lam i = ∑ i ∈ A, lam i :=
          (Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ hlam_off i hi).symm
        rw [haEq, Finset.sum_singleton] at this; linarith
      left; refine ⟨a, ?_⟩
      rw [mem_geomSimplex_iff]
      refine ⟨μ, hμn, hμs, fun c ↦ ?_⟩
      have h1 : ∑ i : Fin 4, lam i * u i c = ∑ i ∈ A, lam i * u i c :=
        (Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ by simp [hlam_off i hi]).symm
      rw [haEq, Finset.sum_singleton, hlama, one_mul] at h1
      linarith [hco c]
    by_cases hB1 : B.card = 1
    · obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp hB1
      have hμb : μ b = 1 := by
        have : ∑ j : Fin 4, μ j = ∑ j ∈ B, μ j :=
          (Finset.sum_subset (Finset.subset_univ B) fun j _ hj ↦ hμ_off j hj).symm
        rw [hbEq, Finset.sum_singleton] at this; linarith
      right; left; refine ⟨b, ?_⟩
      rw [mem_geomSimplex_iff]
      refine ⟨lam, hlamn, hlams, fun c ↦ ?_⟩
      have h1 : ∑ j : Fin 4, μ j * v j c = ∑ j ∈ B, μ j * v j c :=
        (Finset.sum_subset (Finset.subset_univ B) fun j _ hj ↦ by simp [hμ_off j hj]).symm
      rw [hbEq, Finset.sum_singleton, hμb, one_mul] at h1
      linarith [hco c]
    -- Otherwise `A.card ≥ 2`, `B.card ≥ 2`, `A.card + B.card ≤ 5`, so one side has card 2 and the
    -- other has card `≤ 3`.
    rcases (show (A.card = 2 ∧ B.card ≤ 3) ∨ (B.card = 2 ∧ A.card ≤ 3) by omega) with
      ⟨hA2, hB3⟩ | ⟨hB2, hA3⟩
    · obtain ⟨a₁, a₂, ha_ne, hAeq⟩ := Finset.card_eq_two.mp hA2
      have hBex : ∃ b₀ : Fin 4, b₀ ∉ B := by
        by_contra hall; push Not at hall
        have : B = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ, Fintype.card_fin] at hB3; omega
      obtain ⟨b₀, hb₀⟩ := hBex
      right; right; left; refine ⟨a₁, a₂, b₀, x, ?_, ?_⟩
      · rw [mem_seg3_iff]
        have hsA : lam a₁ + lam a₂ = 1 := by
          have : ∑ i : Fin 4, lam i = ∑ i ∈ A, lam i :=
            (Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ hlam_off i hi).symm
          rw [hAeq, Finset.sum_pair ha_ne] at this; linarith
        refine ⟨lam a₂, hlamn a₂, by linarith [hlamn a₁], fun c ↦ ?_⟩
        have h1 : ∑ i : Fin 4, lam i * u i c = ∑ i ∈ A, lam i * u i c :=
          (Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ by simp [hlam_off i hi]).symm
        rw [hAeq, Finset.sum_pair ha_ne] at h1
        change ∑ i : Fin 4, lam i * u i c = _
        rw [h1, show lam a₁ = 1 - lam a₂ by linarith]
      · rw [tri3, mem_convexHull_range_fin_iff]
        refine ⟨fun j ↦ μ (b₀.succAbove j), fun j ↦ hμn _, ?_, fun c ↦ ?_⟩
        · have hsp := Fin.sum_univ_succAbove μ b₀
          rw [hμ_off b₀ hb₀, zero_add] at hsp; linarith
        · have hsp := Fin.sum_univ_succAbove (fun j ↦ μ j * v j c) b₀
          rw [hμ_off b₀ hb₀, zero_mul, zero_add] at hsp
          simpa [Function.comp] using hsp.symm.trans (hx_v c)
    · obtain ⟨b₁, b₂, hb_ne, hBeq⟩ := Finset.card_eq_two.mp hB2
      have hAex : ∃ a₀ : Fin 4, a₀ ∉ A := by
        by_contra hall; push Not at hall
        have : A = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ, Fintype.card_fin] at hA3; omega
      obtain ⟨a₀, ha₀⟩ := hAex
      right; right; right; refine ⟨b₁, b₂, a₀, x, ?_, ?_⟩
      · rw [tri3, mem_convexHull_range_fin_iff]
        refine ⟨fun i ↦ lam (a₀.succAbove i), fun i ↦ hlamn _, ?_, fun c ↦ ?_⟩
        · have hsp := Fin.sum_univ_succAbove lam a₀
          rw [hlam_off a₀ ha₀, zero_add] at hsp; linarith
        · have hsp := Fin.sum_univ_succAbove (fun i ↦ lam i * u i c) a₀
          rw [hlam_off a₀ ha₀, zero_mul, zero_add] at hsp
          exact hsp.symm
      · rw [mem_seg3_iff]
        have hsB : μ b₁ + μ b₂ = 1 := by
          have : ∑ j : Fin 4, μ j = ∑ j ∈ B, μ j :=
            (Finset.sum_subset (Finset.subset_univ B) fun j _ hj ↦ hμ_off j hj).symm
          rw [hBeq, Finset.sum_pair hb_ne] at this; linarith
        refine ⟨μ b₂, hμn b₂, by linarith [hμn b₁], fun c ↦ ?_⟩
        have h1 : ∑ j : Fin 4, μ j * v j c = ∑ j ∈ B, μ j * v j c :=
          (Finset.sum_subset (Finset.subset_univ B) fun j _ hj ↦ by simp [hμ_off j hj]).symm
        rw [hBeq, Finset.sum_pair hb_ne] at h1
        change ∑ i : Fin 4, lam i * u i c = _
        rw [hco c, h1, show μ b₁ = 1 - μ b₂ by linarith]
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩ | ⟨a₁, a₂, b₀, x, hx1, hx2⟩ | ⟨b₁, b₂, a₀, x, hx1, hx2⟩)
    · exact ⟨u a, subset_convexHull ℝ _ ⟨a, rfl⟩, ha⟩
    · exact ⟨v b, hb, subset_convexHull ℝ _ ⟨b, rfl⟩⟩
    · refine ⟨x, convexHull_mono ?_ hx1, convexHull_mono (Set.range_comp_subset_range _ _) hx2⟩
      rintro y ⟨k, rfl⟩; fin_cases k
      · exact ⟨a₁, rfl⟩
      · exact ⟨a₂, rfl⟩
    · refine ⟨x, convexHull_mono (Set.range_comp_subset_range _ _) hx1, convexHull_mono ?_ hx2⟩
      rintro y ⟨k, rfl⟩; fin_cases k
      · exact ⟨b₁, rfl⟩
      · exact ⟨b₂, rfl⟩

/-- Signed cross-plane functionals separating two segments in `ℝ^3`. -/
@[expose] def segPlane (a b : EuclideanSpace ℝ (Fin 3)) (c : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dot3 (cross3 (sub3 b a) (Pi.single c 1)) (sub3 x a)

lemma segPlane_mem_seg3 {a b x : EuclideanSpace ℝ (Fin 3)} (c : Fin 3)
    (hx : x ∈ seg3 a b) : segPlane a b c x = 0 := by
  rw [mem_seg3_iff] at hx
  obtain ⟨t, _, _, hco⟩ := hx
  have hx0 := hco 0; have hx1 := hco 1; have hx2 := hco 2
  fin_cases c <;>
    simp only [segPlane, dot3, cross3, sub3, Pi.single_apply, hx0, hx1, hx2] <;> norm_num <;> ring

lemma segPlane_line3 (a b p q x : EuclideanSpace ℝ (Fin 3)) (c : Fin 3) (t : ℝ)
    (hx : ∀ k : Fin 3, x k = (1 - t) * p k + t * q k) :
    segPlane a b c x = (1 - t) * segPlane a b c p + t * segPlane a b c q := by
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
  fin_cases c <;>
    simp only [segPlane, dot3, cross3, sub3, Pi.single_apply, hx0, hx1, hx2] <;> norm_num <;> ring

lemma opposite_sign_param {y_p y_q : ℝ}
    (hopp : (y_p < 0 ∧ 0 ≤ y_q) ∨ (y_p ≤ 0 ∧ 0 < y_q) ∨
      (0 < y_p ∧ y_q ≤ 0) ∨ (0 ≤ y_p ∧ y_q < 0))
    {t : ℝ} (h0 : (1 - t) * y_p + t * y_q = 0) : 0 ≤ t ∧ t ≤ 1 := by
  have h1 : t * (y_q - y_p) = -y_p := by linarith
  have h2 : (1 - t) * (y_q - y_p) = y_q := by linarith
  rcases hopp with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · have hd : 0 < y_q - y_p := by linarith
    exact ⟨by nlinarith, by nlinarith⟩
  · have hd : 0 < y_q - y_p := by linarith
    exact ⟨by nlinarith, by nlinarith⟩
  · have hd : y_q - y_p < 0 := by linarith
    exact ⟨by nlinarith, by nlinarith⟩
  · have hd : y_q - y_p < 0 := by linarith
    exact ⟨by nlinarith, by nlinarith⟩

/-- Exact zero-degeneracy equivalence for intersection of two segments `seg3 p q` and `seg3 a b`
in `ℝ^3`. -/
lemma seg3_inter_seg3_iff (p q a b : EuclideanSpace ℝ (Fin 3)) :
    (seg3 p q ∩ seg3 a b).Nonempty ↔
      p ∈ seg3 a b ∨ q ∈ seg3 a b ∨ a ∈ seg3 p q ∨ b ∈ seg3 p q ∨
      ∃ c : Fin 3, (line3 p q ∩ seg3 a b).Nonempty ∧
        ((segPlane a b c p < 0 ∧ 0 ≤ segPlane a b c q) ∨
         (segPlane a b c p ≤ 0 ∧ 0 < segPlane a b c q) ∨
         (0 < segPlane a b c p ∧ segPlane a b c q ≤ 0) ∨
         (0 ≤ segPlane a b c p ∧ segPlane a b c q < 0)) := by
  constructor
  · rintro ⟨x, hxpq, hxab⟩
    by_cases hp : p ∈ seg3 a b; · exact Or.inl hp
    by_cases hq : q ∈ seg3 a b; · exact Or.inr (Or.inl hq)
    by_cases ha : a ∈ seg3 p q; · exact Or.inr (Or.inr (Or.inl ha))
    by_cases hb : b ∈ seg3 p q; · exact Or.inr (Or.inr (Or.inr (Or.inl hb)))
    rw [mem_seg3_iff] at hxpq hxab
    obtain ⟨t, ht0, ht1, hxt⟩ := hxpq
    obtain ⟨s, hs0, hs1, hxs⟩ := hxab
    have ht_gt0 : 0 < t := lt_of_le_of_ne ht0 fun h ↦ hp (by
      have hxp : x = p := by ext k; rw [hxt k, ← h]; ring
      rw [← hxp, mem_seg3_iff]; exact ⟨s, hs0, hs1, hxs⟩)
    have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 fun h ↦ hq (by
      have hxq : x = q := by ext k; rw [hxt k, h]; ring
      rw [← hxq, mem_seg3_iff]; exact ⟨s, hs0, hs1, hxs⟩)
    have hs_gt0 : 0 < s := lt_of_le_of_ne hs0 fun h ↦ ha (by
      have hxa : x = a := by ext k; rw [hxs k, ← h]; ring
      rw [← hxa, mem_seg3_iff]; exact ⟨t, ht0, ht1, hxt⟩)
    have hs_lt1 : s < 1 := lt_of_le_of_ne hs1 fun h ↦ hb (by
      have hxb : x = b := by ext k; rw [hxs k, h]; ring
      rw [← hxb, mem_seg3_iff]; exact ⟨t, ht0, ht1, hxt⟩)
    by_cases hsep : ∃ c : Fin 3, segPlane a b c p ≠ segPlane a b c q
    · obtain ⟨c, hc⟩ := hsep
      right; right; right; right; refine ⟨c, ⟨x, ⟨t, hxt⟩, ?_⟩, ?_⟩
      · rw [mem_seg3_iff]; exact ⟨s, hs0, hs1, hxs⟩
      · have h0 : (1 - t) * segPlane a b c p + t * segPlane a b c q = 0 := by
          rw [← segPlane_line3 a b p q x c t hxt]
          exact segPlane_mem_seg3 c ((mem_seg3_iff a b x).mpr ⟨s, hs0, hs1, hxs⟩)
        rcases lt_trichotomy (segPlane a b c p) 0 with hlt | heq | hgt
        · left; exact ⟨hlt, by nlinarith⟩
        · rcases lt_or_gt_of_ne (heq ▸ hc) with hqpos | hqneg
          · right; left; exact ⟨by linarith, by linarith⟩
          · right; right; right; exact ⟨by linarith, by linarith⟩
        · right; right; left; exact ⟨hgt, by nlinarith⟩
    · -- All 3 cross-plane functionals vanish at `p` and `q`: collinear with `a, b`!
      push Not at hsep
      exfalso
      have hzero_p : ∀ c : Fin 3, segPlane a b c p = 0 := by
        intro c
        have h0 : (1 - t) * segPlane a b c p + t * segPlane a b c q = 0 := by
          rw [← segPlane_line3 a b p q x c t hxt]
          exact segPlane_mem_seg3 c ((mem_seg3_iff a b x).mpr ⟨s, hs0, hs1, hxs⟩)
        rw [hsep c] at h0; linarith [hsep c]
      have hzero_q : ∀ c : Fin 3, segPlane a b c q = 0 := fun c ↦ (hsep c).symm.trans (hzero_p c)
      have hab_ne : a ≠ b := by
        intro hEq; subst hEq
        apply ha
        have hxa : x = a := by ext k; rw [hxs k]; ring
        rw [← hxa, mem_seg3_iff]; exact ⟨t, ht0, ht1, hxt⟩
      have hexk : ∃ k : Fin 3, b k - a k ≠ 0 := by
        by_contra hall; push Not at hall
        exact hab_ne (by ext k; linarith [hall k])
      obtain ⟨k, hk⟩ := hexk
      let α : ℝ := (p k - a k) / (b k - a k)
      let β : ℝ := (q k - a k) / (b k - a k)
      have hcol : ∀ (z : EuclideanSpace ℝ (Fin 3)) (γ : ℝ),
          (∀ c : Fin 3, segPlane a b c z = 0) → γ = (z k - a k) / (b k - a k) →
          ∀ j : Fin 3, z j = (1 - γ) * a j + γ * b j := by
        intro z γ hz hγ j
        have hcross : (b k - a k) * (z j - a j) = (z k - a k) * (b j - a j) := by
          have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
          simp only [segPlane, dot3, cross3, sub3, Pi.single_apply] at h0 h1 h2
          norm_num at h0 h1 h2
          match k, j with
          | 0, 0 | 1, 1 | 2, 2 => ring
          | 0, 1 | 1, 0 => linarith
          | 0, 2 | 2, 0 => linarith
          | 1, 2 | 2, 1 => linarith
        rw [hγ]
        have hmul : (b k - a k) * z j =
            (b k - a k) * ((1 - (z k - a k) / (b k - a k)) * a j +
              (z k - a k) / (b k - a k) * b j) := by
          field_simp [hk]; linarith
        exact mul_left_cancel₀ hk hmul
      have hp_col := hcol p α hzero_p rfl
      have hq_col := hcol q β hzero_q rfl
      have hα_out : α < 0 ∨ 1 < α := by
        by_contra h; push Not at h
        exact hp ((mem_seg3_iff a b p).mpr ⟨α, h.1, h.2, hp_col⟩)
      have hβ_out : β < 0 ∨ 1 < β := by
        by_contra h; push Not at h
        exact hq ((mem_seg3_iff a b q).mpr ⟨β, h.1, h.2, hq_col⟩)
      have hcomb : (1 - t) * α + t * β = s := by
        have hkx := (hxt k).symm.trans (hxs k)
        have hkp := hp_col k; have hkq := hq_col k
        have : ((1 - t) * α + t * β - s) * (b k - a k) = 0 := by nlinarith
        have := (mul_eq_zero.mp this).resolve_right hk
        linarith
      -- Since `s ∈ (0, 1)` lies between `α` and `β`, one is `< 0` and the other is `> 1`,
      -- forcing `a ∈ seg3 p q`!
      rcases hα_out with hα0 | hα1 <;> rcases hβ_out with hβ0 | hβ1
      · nlinarith
      · apply ha
        rw [mem_seg3_iff]
        refine ⟨-α / (β - α), div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith), fun j ↦ ?_⟩
        rw [hp_col j, hq_col j]
        field_simp [show β - α ≠ 0 by linarith]; ring
      · apply ha
        rw [mem_seg3_iff]
        refine ⟨α / (α - β), div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith), fun j ↦ ?_⟩
        rw [hp_col j, hq_col j]
        field_simp [show α - β ≠ 0 by linarith]; ring
      · nlinarith
  · rintro (hp | hq | ha | hb | ⟨c, ⟨x, ⟨t, hxt⟩, hxab⟩, hopp⟩)
    · exact ⟨p, left_mem_seg3 p q, hp⟩
    · exact ⟨q, right_mem_seg3 p q, hq⟩
    · exact ⟨a, ha, left_mem_seg3 a b⟩
    · exact ⟨b, hb, right_mem_seg3 a b⟩
    · have h0 : (1 - t) * segPlane a b c p + t * segPlane a b c q = 0 := by
        rw [← segPlane_line3 a b p q x c t hxt]
        exact segPlane_mem_seg3 c hxab
      obtain ⟨ht0, ht1⟩ := opposite_sign_param hopp h0
      exact ⟨x, (mem_seg3_iff p q x).mpr ⟨t, ht0, ht1, hxt⟩, hxab⟩

/-- Exact zero-degeneracy equivalence for intersection of a segment `seg3 p q` and a triangle
`tri3 w` in `ℝ^3` (`main.tex:472-475`). -/
lemma seg3_inter_tri3_iff (p q : EuclideanSpace ℝ (Fin 3))
    (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (seg3 p q ∩ tri3 w).Nonempty ↔
      p ∈ tri3 w ∨ q ∈ tri3 w ∨
      ((line3 p q ∩ tri3 w).Nonempty ∧
        ((triHeight w p < 0 ∧ 0 ≤ triHeight w q) ∨
         (triHeight w p ≤ 0 ∧ 0 < triHeight w q) ∨
         (0 < triHeight w p ∧ triHeight w q ≤ 0) ∨
         (0 ≤ triHeight w p ∧ triHeight w q < 0))) ∨
      ∃ i j : Fin 3, (seg3 p q ∩ seg3 (w i) (w j)).Nonempty := by
  constructor
  · rintro ⟨x, hxpq, hxw⟩
    by_cases hp : p ∈ tri3 w; · exact Or.inl hp
    by_cases hq : q ∈ tri3 w; · exact Or.inr (Or.inl hq)
    rw [mem_seg3_iff] at hxpq
    obtain ⟨t, ht0, ht1, hxt⟩ := hxpq
    have ht_gt0 : 0 < t := lt_of_le_of_ne ht0 fun h ↦ hp (by
      have : x = p := by ext k; rw [hxt k, ← h]; ring
      rwa [← this])
    have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 fun h ↦ hq (by
      have : x = q := by ext k; rw [hxt k, h]; ring
      rwa [← this])
    by_cases hht : triHeight w p ≠ triHeight w q
    · right; right; left
      refine ⟨⟨x, ⟨t, hxt⟩, hxw⟩, ?_⟩
      have h0 : (1 - t) * triHeight w p + t * triHeight w q = 0 := by
        rw [← triHeight_line3 w p q x t hxt]
        exact triHeight_mem_tri3 hxw
      rcases lt_trichotomy (triHeight w p) 0 with hlt | heq | hgt
      · left; exact ⟨hlt, by nlinarith⟩
      · rcases lt_or_gt_of_ne (heq ▸ hht) with hqpos | hqneg
        · right; left; exact ⟨by linarith, by linarith⟩
        · right; right; right; exact ⟨by linarith, by linarith⟩
      · right; right; left; exact ⟨hgt, by nlinarith⟩
    · -- Coplanar or degenerate triangle: find a boundary-edge crossing!
      push Not at hht
      right; right; right
      by_cases hN : triNormal w = 0
      · obtain ⟨i, j, hxij⟩ := (mem_tri3_of_normal_eq_zero hN x).mp hxw
        exact ⟨i, j, x, (mem_seg3_iff p q x).mpr ⟨t, ht0, ht1, hxt⟩, hxij⟩
      · -- Non-degenerate coplanar triangle: `triHeight w p = triHeight w q = 0`.
        have hht_p : triHeight w p = 0 := by
          have h0 : (1 - t) * triHeight w p + t * triHeight w q = 0 := by
            rw [← triHeight_line3 w p q x t hxt]
            exact triHeight_mem_tri3 hxw
          rw [hht] at h0; linarith
        have hht_q : triHeight w q = 0 := hht.symm.trans hht_p
        let N := triNormal w
        let μ : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun k z ↦
          match k with
          | 0 => dot3 (cross3 N (sub3 (w 2) (w 1))) (sub3 z (w 1))
          | 1 => dot3 (cross3 N (sub3 (w 0) (w 2))) (sub3 z (w 2))
          | 2 => dot3 (cross3 N (sub3 (w 1) (w 0))) (sub3 z (w 0))
        have hμ_aff : ∀ (k : Fin 3) (s : ℝ) (z : EuclideanSpace ℝ (Fin 3)),
            (∀ c : Fin 3, z c = (1 - s) * p c + s * x c) →
            μ k z = (1 - s) * μ k p + s * μ k x := by
          intro k s z hz
          have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2
          fin_cases k <;> simp only [μ, dot3, sub3, hz0, hz1, hz2] <;> ring
        have hμ_x : ∀ k : Fin 3, 0 ≤ μ k x := by
          have hmem := (mem_tri3_of_normal_ne_zero hN x).mp hxw
          intro k; fin_cases k <;> [exact hmem.2.1; exact hmem.2.2.1; exact hmem.2.2.2]
        have hμ_p_neg : ∃ k : Fin 3, μ k p < 0 := by
          by_contra hall; push Not at hall
          exact hp ((mem_tri3_of_normal_ne_zero hN p).mpr ⟨hht_p, hall 0, hall 1, hall 2⟩)
        let Sneg : Finset (Fin 3) := Finset.univ.filter fun k ↦ μ k p < 0
        have hSneg_ne : Sneg.Nonempty := by
          obtain ⟨k, hk⟩ := hμ_p_neg
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
        let root (k : Fin 3) : ℝ := (-μ k p) / (μ k x - μ k p)
        obtain ⟨k₀, hk₀S, hk₀_max⟩ := Finset.exists_max_image Sneg root hSneg_ne
        have hμk₀ : μ k₀ p < 0 := (Finset.mem_filter.mp hk₀S).2
        have hden_pos : 0 < μ k₀ x - μ k₀ p := by linarith [hμ_x k₀]
        let s₀ : ℝ := root k₀
        have hs₀_pos : 0 < s₀ := div_pos (by linarith) hden_pos
        have hs₀_le1 : s₀ ≤ 1 := (div_le_one hden_pos).mpr (by linarith [hμ_x k₀])
        let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun c ↦ (1 - s₀) * p c + s₀ * x c
        have hy_pq : y ∈ seg3 p q := by
          rw [mem_seg3_iff]
          refine ⟨s₀ * t, by positivity, by nlinarith, fun c ↦ ?_⟩
          change (1 - s₀) * p c + s₀ * x c = _
          rw [hxt c]; ring
        have hy_ht : triHeight w y = 0 := by
          have := triHeight_line3 w p q y (s₀ * t) (fun c ↦ by
            change (1 - s₀) * p c + s₀ * x c = _; rw [hxt c]; ring)
          rw [this, hht_p, hht_q]; ring
        have hμy_nn : ∀ k : Fin 3, 0 ≤ μ k y := by
          intro k
          rw [hμ_aff k s₀ y (fun _ ↦ rfl)]
          by_cases hkn : μ k p < 0
          · have hle : root k ≤ s₀ := hk₀_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkn⟩)
            have hdk : 0 < μ k x - μ k p := by linarith [hμ_x k]
            have hmul : -μ k p ≤ s₀ * (μ k x - μ k p) := (div_le_iff₀ hdk).mp hle
            linarith
          · push Not at hkn
            have := hμ_x k
            nlinarith
        have hμy_k₀ : μ k₀ y = 0 := by
          rw [hμ_aff k₀ s₀ y (fun _ ↦ rfl)]
          dsimp only [s₀, root]
          field_simp [hden_pos.ne']
          ring
        -- Since `y ∈ tri3 w` with `μ k₀ y = 0`, `y` lies on the edge opposite vertex `k₀`!
        have hD : 0 < dot3 N N := dot3_self_pos_of_ne_zero hN
        have hsum_μy : μ 0 y + μ 1 y + μ 2 y = dot3 N N := by
          simp only [μ, N, triNormal, dot3, cross3, sub3]
          ring
        have hco_μy : ∀ c : Fin 3,
            μ 0 y * w 0 c + μ 1 y * w 1 c + μ 2 y * w 2 c = dot3 N N * y c := by
          intro c
          have hraw : μ 0 y * w 0 c + μ 1 y * w 1 c + μ 2 y * w 2 c =
              dot3 N N * y c - triHeight w y * N c := by
            match c with
            | 0 => simp only [μ, N, triHeight, triNormal, dot3, cross3, sub3]; ring
            | 1 => simp only [μ, N, triHeight, triNormal, dot3, cross3, sub3]; ring
            | 2 => simp only [μ, N, triHeight, triNormal, dot3, cross3, sub3]; ring
          rw [hraw, hy_ht, zero_mul, sub_zero]
        match k₀, hμy_k₀ with
        | 0, hμ0 =>
          refine ⟨1, 2, y, hy_pq, (mem_seg3_iff (w 1) (w 2) y).mpr
            ⟨μ 2 y / dot3 N N, div_nonneg (hμy_nn 2) hD.le,
              (div_le_one hD).mpr (by linarith [hμy_nn 1]), fun c ↦ ?_⟩⟩
          have hc := hco_μy c; rw [hμ0, zero_mul, zero_add] at hc
          have h1 : μ 1 y = dot3 N N - μ 2 y := by linarith
          rw [h1] at hc
          apply mul_left_cancel₀ hD.ne'
          field_simp [hD.ne']; linarith
        | 1, hμ1 =>
          refine ⟨0, 2, y, hy_pq, (mem_seg3_iff (w 0) (w 2) y).mpr
            ⟨μ 2 y / dot3 N N, div_nonneg (hμy_nn 2) hD.le,
              (div_le_one hD).mpr (by linarith [hμy_nn 0]), fun c ↦ ?_⟩⟩
          have hc := hco_μy c; rw [hμ1, zero_mul, add_zero] at hc
          have h1 : μ 0 y = dot3 N N - μ 2 y := by linarith
          rw [h1] at hc
          apply mul_left_cancel₀ hD.ne'
          field_simp [hD.ne']; linarith
        | 2, hμ2 =>
          refine ⟨0, 1, y, hy_pq, (mem_seg3_iff (w 0) (w 1) y).mpr
            ⟨μ 1 y / dot3 N N, div_nonneg (hμy_nn 1) hD.le,
              (div_le_one hD).mpr (by linarith [hμy_nn 0]), fun c ↦ ?_⟩⟩
          have hc := hco_μy c; rw [hμ2, zero_mul, add_zero] at hc
          have h1 : μ 0 y = dot3 N N - μ 1 y := by linarith
          rw [h1] at hc
          apply mul_left_cancel₀ hD.ne'
          field_simp [hD.ne']; linarith
  · rintro (hp | hq | ⟨⟨x, ⟨t, hxt⟩, hxw⟩, hopp⟩ | ⟨i, j, x, hxpq, hxij⟩)
    · exact ⟨p, left_mem_seg3 p q, hp⟩
    · exact ⟨q, right_mem_seg3 p q, hq⟩
    · have h0 : (1 - t) * triHeight w p + t * triHeight w q = 0 := by
        rw [← triHeight_line3 w p q x t hxt]
        exact triHeight_mem_tri3 hxw
      obtain ⟨ht0, ht1⟩ := opposite_sign_param hopp h0
      exact ⟨x, (mem_seg3_iff p q x).mpr ⟨t, ht0, ht1, hxt⟩, hxw⟩
    · exact ⟨x, hxpq, seg3_subset_tri3 w i j hxij⟩

/-- Plücker orientation characterization of `(line3 p q ∩ tri3 w).Nonempty` whenever `p` and `q`
have distinct heights relative to `tri3 w` (`triHeight w p ≠ triHeight w q`). -/
lemma line3_inter_tri3_iff_plucker {w : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    {p q : EuclideanSpace ℝ (Fin 3)} (hht : triHeight w p ≠ triHeight w q) :
    (line3 p q ∩ tri3 w).Nonempty ↔
      (triHeight w p < triHeight w q ∧
        0 ≤ det3 (sub3 (w 1) (w 0)) (sub3 p (w 0)) (sub3 q p) ∧
        0 ≤ det3 (sub3 (w 2) (w 1)) (sub3 p (w 1)) (sub3 q p) ∧
        0 ≤ det3 (sub3 (w 0) (w 2)) (sub3 p (w 2)) (sub3 q p)) ∨
      (triHeight w q < triHeight w p ∧
        det3 (sub3 (w 1) (w 0)) (sub3 p (w 0)) (sub3 q p) ≤ 0 ∧
        det3 (sub3 (w 2) (w 1)) (sub3 p (w 1)) (sub3 q p) ≤ 0 ∧
        det3 (sub3 (w 0) (w 2)) (sub3 p (w 2)) (sub3 q p) ≤ 0) := by
  have hN : triNormal w ≠ 0 := by
    intro h0; apply hht; simp [triHeight, h0, dot3]
  let N := triNormal w
  let D := dot3 N N
  have hD : 0 < D := dot3_self_pos_of_ne_zero hN
  let h := triHeight w q - triHeight w p
  have hh : h ≠ 0 := sub_ne_zero.mpr hht.symm
  let tStar := -triHeight w p / h
  let yStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun c ↦ (1 - tStar) * p c + tStar * q c
  have hyStar_ht : triHeight w yStar = 0 := by
    rw [triHeight_line3 w p q yStar tStar (fun _ ↦ rfl)]
    dsimp only [tStar, h]; field_simp [hh]; ring
  have hyStar_uniq : ∀ x ∈ line3 p q, triHeight w x = 0 → x = yStar := by
    rintro x ⟨t, hxt⟩ hx0
    have h1 := triHeight_line3 w p q x t hxt
    rw [hx0] at h1
    have ht_eq : t = tStar := by
      dsimp only [tStar, h]
      apply mul_left_cancel₀ hh
      field_simp [hh]; linarith
    ext c; rw [hxt c, ht_eq]
  have hid0 : h * dot3 (cross3 N (sub3 (w 1) (w 0))) (sub3 yStar (w 0)) =
      D * det3 (sub3 (w 1) (w 0)) (sub3 p (w 0)) (sub3 q p) := by
    have hmul : ∀ c : Fin 3, h * (yStar c - w 0 c) =
        triHeight w q * (p c - w 0 c) - triHeight w p * (q c - w 0 c) := fun c ↦ by
      change h * ((1 - tStar) * p c + tStar * q c - w 0 c) = _
      dsimp only [tStar, h]; field_simp [hh]; ring
    have hlhs : h * dot3 (cross3 N (sub3 (w 1) (w 0))) (sub3 yStar (w 0)) =
        dot3 (cross3 N (sub3 (w 1) (w 0)))
          (fun c ↦ triHeight w q * (p c - w 0 c) - triHeight w p * (q c - w 0 c)) := by
      simp only [dot3, sub3, ← hmul]; ring
    rw [hlhs]
    simp only [D, N, triHeight, triNormal, det3, dot3, cross3, sub3]
    ring
  have hid1 : h * dot3 (cross3 N (sub3 (w 2) (w 1))) (sub3 yStar (w 1)) =
      D * det3 (sub3 (w 2) (w 1)) (sub3 p (w 1)) (sub3 q p) := by
    have hmul : ∀ c : Fin 3, h * (yStar c - w 1 c) =
        triHeight w q * (p c - w 1 c) - triHeight w p * (q c - w 1 c) := fun c ↦ by
      change h * ((1 - tStar) * p c + tStar * q c - w 1 c) = _
      dsimp only [tStar, h]; field_simp [hh]; ring
    have hlhs : h * dot3 (cross3 N (sub3 (w 2) (w 1))) (sub3 yStar (w 1)) =
        dot3 (cross3 N (sub3 (w 2) (w 1)))
          (fun c ↦ triHeight w q * (p c - w 1 c) - triHeight w p * (q c - w 1 c)) := by
      simp only [dot3, sub3, ← hmul]; ring
    rw [hlhs]
    simp only [D, N, triHeight, triNormal, det3, dot3, cross3, sub3]
    ring
  have hid2 : h * dot3 (cross3 N (sub3 (w 0) (w 2))) (sub3 yStar (w 2)) =
      D * det3 (sub3 (w 0) (w 2)) (sub3 p (w 2)) (sub3 q p) := by
    have hmul : ∀ c : Fin 3, h * (yStar c - w 2 c) =
        triHeight w q * (p c - w 2 c) - triHeight w p * (q c - w 2 c) := fun c ↦ by
      change h * ((1 - tStar) * p c + tStar * q c - w 2 c) = _
      dsimp only [tStar, h]; field_simp [hh]; ring
    have hlhs : h * dot3 (cross3 N (sub3 (w 0) (w 2))) (sub3 yStar (w 2)) =
        dot3 (cross3 N (sub3 (w 0) (w 2)))
          (fun c ↦ triHeight w q * (p c - w 2 c) - triHeight w p * (q c - w 2 c)) := by
      simp only [dot3, sub3, ← hmul]; ring
    rw [hlhs]
    simp only [D, N, triHeight, triNormal, det3, dot3, cross3, sub3]
    ring
  have hiff_y : (line3 p q ∩ tri3 w).Nonempty ↔ yStar ∈ tri3 w := by
    constructor
    · rintro ⟨x, hxl, hxw⟩
      rwa [hyStar_uniq x hxl (triHeight_mem_tri3 hxw)] at hxw
    · exact fun hy ↦ ⟨yStar, ⟨tStar, fun _ ↦ rfl⟩, hy⟩
  rw [hiff_y, mem_tri3_of_normal_ne_zero hN]
  have hmul_pos_iff : ∀ {a b : ℝ}, h * a = D * b → 0 < h → (0 ≤ a ↔ 0 ≤ b) :=
    fun {a b} heq hh0 ↦
      ⟨fun ha ↦ nonneg_of_mul_nonneg_right (by linarith [mul_nonneg hh0.le ha]) hD,
       fun hb ↦ nonneg_of_mul_nonneg_right (by linarith [mul_nonneg hD.le hb]) hh0⟩
  have hmul_neg_iff : ∀ {a b : ℝ}, h * a = D * b → h < 0 → (0 ≤ a ↔ b ≤ 0) :=
    fun {a b} heq hh0 ↦
      ⟨fun ha ↦ nonpos_of_mul_nonpos_right
          (by linarith [mul_nonpos_of_nonpos_of_nonneg hh0.le ha]) hD,
       fun hb ↦ nonneg_of_mul_nonpos_right
          (by linarith [mul_nonpos_of_nonneg_of_nonpos hD.le hb]) hh0⟩
  rcases lt_or_gt_of_ne hht with hlt | hgt
  · have hh_pos : 0 < h := by dsimp only [h]; linarith
    constructor
    · rintro ⟨_, h1, h2, h0⟩
      exact Or.inl ⟨hlt, (hmul_pos_iff hid0 hh_pos).mp h0,
        (hmul_pos_iff hid1 hh_pos).mp h1, (hmul_pos_iff hid2 hh_pos).mp h2⟩
    · rintro (⟨_, h0, h1, h2⟩ | ⟨hbad, _⟩)
      · exact ⟨hyStar_ht, (hmul_pos_iff hid1 hh_pos).mpr h1,
          (hmul_pos_iff hid2 hh_pos).mpr h2, (hmul_pos_iff hid0 hh_pos).mpr h0⟩
      · linarith
  · have hh_neg : h < 0 := by dsimp only [h]; linarith
    constructor
    · rintro ⟨_, h1, h2, h0⟩
      exact Or.inr ⟨hgt, (hmul_neg_iff hid0 hh_neg).mp h0,
        (hmul_neg_iff hid1 hh_neg).mp h1, (hmul_neg_iff hid2 hh_neg).mp h2⟩
    · rintro (⟨hbad, _⟩ | ⟨_, h0, h1, h2⟩)
      · linarith
      · exact ⟨hyStar_ht, (hmul_neg_iff hid1 hh_neg).mpr h1,
          (hmul_neg_iff hid2 hh_neg).mpr h2, (hmul_neg_iff hid0 hh_neg).mpr h0⟩

/-! ### 3. 4D Line Charts & Primitive Semi-Algebraic Relations in `ℝ^4` -/

/-- Embedding of a point `x ∈ ℝ^3` into `ℝ^4` by appending a zero fourth coordinate. -/
@[expose] def emb3 (x : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  fun k ↦ match k with | 0 => x 0 | 1 => x 1 | 2 => x 2 | 3 => 0

/-- Encoding of a 3D halfspace `(n, offset)` as a point in `ℝ^4`. -/
@[expose] def hsPt (n : Fin 3 → ℝ) (offset : ℝ) : Fin 4 → ℝ :=
  fun k ↦ match k with | 0 => n 0 | 1 => n 1 | 2 => n 2 | 3 => offset

/-- 4D chart encoding of the line through `p, q ∈ ℝ^3` along coordinate `c : Fin 3`. -/
@[expose] noncomputable def lineCode (c : Fin 3) (p q : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  let c₁ := c.succAbove 0
  let c₂ := c.succAbove 1
  let m₁ := (q c₁ - p c₁) / (q c - p c)
  let m₂ := (q c₂ - p c₂) / (q c - p c)
  fun k ↦ match k with
    | 0 => m₁
    | 1 => p c₁ - m₁ * p c
    | 2 => m₂
    | 3 => p c₂ - m₂ * p c

/-- Direction vector of the 3D line encoded by `z ∈ ℝ^4` in coordinate chart `c`. -/
@[expose] def dirVec (c : Fin 3) (z : Fin 4 → ℝ) : Fin 3 → ℝ :=
  match c with
  | 0 => fun k ↦ match k with | 0 => 1 | 1 => z 0 | 2 => z 2
  | 1 => fun k ↦ match k with | 0 => z 0 | 1 => 1 | 2 => z 2
  | 2 => fun k ↦ match k with | 0 => z 0 | 1 => z 2 | 2 => 1

/-- Base point on the coordinate hyperplane `x_c = 0` for the line encoded by `z ∈ ℝ^4`. -/
@[expose] def basePt (c : Fin 3) (z : Fin 4 → ℝ) : Fin 3 → ℝ :=
  match c with
  | 0 => fun k ↦ match k with | 0 => 0 | 1 => z 1 | 2 => z 3
  | 1 => fun k ↦ match k with | 0 => z 1 | 1 => 0 | 2 => z 3
  | 2 => fun k ↦ match k with | 0 => z 1 | 1 => z 3 | 2 => 0

/-- 3D affine line decoded from `z ∈ ℝ^4` in coordinate chart `c`. -/
@[expose] def decodedLine (c : Fin 3) (z : Fin 4 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x (c.succAbove 0) = z 0 * x c + z 1 ∧ x (c.succAbove 1) = z 2 * x c + z 3}

private lemma fin3_succAbove_00 : (0 : Fin 3).succAbove 0 = 1 := by decide
private lemma fin3_succAbove_10 : (1 : Fin 3).succAbove 0 = 0 := by decide
private lemma fin3_succAbove_20 : (2 : Fin 3).succAbove 0 = 0 := by decide
private lemma fin3_succAbove_01 : (0 : Fin 3).succAbove 1 = 2 := by decide
private lemma fin3_succAbove_11 : (1 : Fin 3).succAbove 1 = 2 := by decide
private lemma fin3_succAbove_21 : (2 : Fin 3).succAbove 1 = 1 := by decide

lemma decodedLine_lineCode {c : Fin 3} {p q : EuclideanSpace ℝ (Fin 3)} (hne : p c ≠ q c) :
    decodedLine c (lineCode c p q) = line3 p q := by
  have hd : q c - p c ≠ 0 := sub_ne_zero.mpr hne.symm
  ext x
  simp only [decodedLine, line3, lineCode, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(x c - p c) / (q c - p c), fun k ↦ ?_⟩
    match c, k with
    | 0, 0 | 1, 1 | 2, 2 => field_simp [hd]; ring
    | 0, 1 => simp only [fin3_succAbove_00] at h1; rw [h1]; field_simp [hd]; ring
    | 0, 2 => simp only [fin3_succAbove_01] at h2; rw [h2]; field_simp [hd]; ring
    | 1, 0 => simp only [fin3_succAbove_10] at h1; rw [h1]; field_simp [hd]; ring
    | 1, 2 => simp only [fin3_succAbove_11] at h2; rw [h2]; field_simp [hd]; ring
    | 2, 0 => simp only [fin3_succAbove_20] at h1; rw [h1]; field_simp [hd]; ring
    | 2, 1 => simp only [fin3_succAbove_21] at h2; rw [h2]; field_simp [hd]; ring
  · rintro ⟨t, hxt⟩
    have hc := hxt c; have h1 := hxt (c.succAbove 0); have h2 := hxt (c.succAbove 1)
    constructor
    · rw [h1, hc]; field_simp [hd]; ring
    · rw [h2, hc]; field_simp [hd]; ring

lemma plucker_lineCode {c : Fin 3} {a b p q : EuclideanSpace ℝ (Fin 3)} (hne : a c ≠ b c) :
    det3 (sub3 b a) (sub3 p a) (sub3 q p) =
      (b c - a c) * det3 (dirVec c (lineCode c a b))
        (fun i ↦ p i - basePt c (lineCode c a b) i) (sub3 q p) := by
  have hd : b c - a c ≠ 0 := sub_ne_zero.mpr hne.symm
  match c with
  | 0 =>
    simp only [det3, dot3, cross3, sub3, dirVec, basePt, lineCode,
      fin3_succAbove_00, fin3_succAbove_01]
    field_simp [hd]; ring
  | 1 =>
    simp only [det3, dot3, cross3, sub3, dirVec, basePt, lineCode,
      fin3_succAbove_10, fin3_succAbove_11]
    field_simp [hd]; ring
  | 2 =>
    simp only [det3, dot3, cross3, sub3, dirVec, basePt, lineCode,
      fin3_succAbove_20, fin3_succAbove_21]
    field_simp [hd]; ring

lemma mem_seg3_of_ne_iff {a b : EuclideanSpace ℝ (Fin 3)} (hab : a ≠ b)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ seg3 a b ↔
      (∃ c : Fin 3, a c ≠ b c ∧ x ∈ decodedLine c (lineCode c a b)) ∧
      0 ≤ dot3 (sub3 b a) (sub3 x a) ∧ 0 ≤ dot3 (sub3 a b) (sub3 x b) := by
  have hD : 0 < dot3 (sub3 b a) (sub3 b a) :=
    dot3_self_pos_of_ne_zero fun h ↦ hab (by
      ext k; have hk := congrFun h k; dsimp only [sub3, Pi.zero_apply] at hk; linarith)
  constructor
  · intro hx
    have ⟨c, hc⟩ : ∃ c : Fin 3, a c ≠ b c := by
      by_contra hall; push Not at hall; exact hab (by ext k; exact hall k)
    rw [mem_seg3_iff] at hx
    obtain ⟨t, ht0, ht1, hxt⟩ := hx
    refine ⟨⟨c, hc, ?_⟩, ?_, ?_⟩
    · rw [decodedLine_lineCode hc]; exact ⟨t, hxt⟩
    · have hval : dot3 (sub3 b a) (sub3 x a) = t * dot3 (sub3 b a) (sub3 b a) := by
        simp only [dot3, sub3, hxt 0, hxt 1, hxt 2]; ring
      rw [hval]; exact mul_nonneg ht0 hD.le
    · have hval : dot3 (sub3 a b) (sub3 x b) = (1 - t) * dot3 (sub3 b a) (sub3 b a) := by
        simp only [dot3, sub3, hxt 0, hxt 1, hxt 2]; ring
      rw [hval]; exact mul_nonneg (by linarith) hD.le
  · rintro ⟨⟨c, hc, hxline⟩, h1, h2⟩
    rw [decodedLine_lineCode hc] at hxline
    obtain ⟨t, hxt⟩ := hxline
    have hval1 : dot3 (sub3 b a) (sub3 x a) = t * dot3 (sub3 b a) (sub3 b a) := by
      simp only [dot3, sub3, hxt 0, hxt 1, hxt 2]; ring
    have hval2 : dot3 (sub3 a b) (sub3 x b) = (1 - t) * dot3 (sub3 b a) (sub3 b a) := by
      simp only [dot3, sub3, hxt 0, hxt 1, hxt 2]; ring
    rw [mem_seg3_iff]
    exact ⟨t, by nlinarith, by nlinarith, hxt⟩

lemma dot3_eq_sum (a b : Fin 3 → ℝ) :
    dot3 a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := rfl

lemma cross3_zero (a b : Fin 3 → ℝ) : cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
lemma cross3_one (a b : Fin 3 → ℝ) : cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
lemma cross3_two (a b : Fin 3 → ℝ) : cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

lemma det3_eq_dot3_cross3 (a b c : Fin 3 → ℝ) : det3 a b c = dot3 (cross3 a b) c := rfl

lemma sub3_coord (x y : EuclideanSpace ℝ (Fin 3)) (c : Fin 3) : sub3 x y c = x c - y c := rfl

lemma triNormal_eq_cross3 (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    triNormal w = cross3 (sub3 (w 1) (w 0)) (sub3 (w 2) (w 0)) := rfl

lemma triHeight_eq_dot3 (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    triHeight w x = dot3 (triNormal w) (sub3 x (w 0)) := rfl

lemma triHeight_of_triNormal_eq_zero {w : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (h0 : triNormal w = 0) (x : EuclideanSpace ℝ (Fin 3)) : triHeight w x = 0 := by
  simp [triHeight, h0, dot3]

lemma triNormal_ne_zero_vertices_ne {w : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hN : triNormal w ≠ 0) : w 0 ≠ w 1 ∧ w 1 ≠ w 2 ∧ w 2 ≠ w 0 := by
  refine ⟨fun h ↦ hN ?_, fun h ↦ hN ?_, fun h ↦ hN ?_⟩
  · ext k; fin_cases k <;> simp [triNormal, cross3, sub3, h]
  · ext k; fin_cases k <;> simp [triNormal, cross3, sub3, h] <;> ring
  · ext k; fin_cases k <;> simp [triNormal, cross3, sub3, h]

lemma seg3_eq_convexHull (p q : EuclideanSpace ℝ (Fin 3)) :
    seg3 p q = convexHull ℝ (Set.range ![p, q]) := rfl

lemma tri3_eq_convexHull (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    tri3 w = convexHull ℝ (Set.range w) := rfl

lemma segPlane_eq_dot3 (a b : EuclideanSpace ℝ (Fin 3)) (c : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    segPlane a b c x = dot3 (cross3 (sub3 b a) (Pi.single c 1)) (sub3 x a) := rfl

lemma emb3_zero (x : EuclideanSpace ℝ (Fin 3)) : emb3 x 0 = x 0 := rfl
lemma emb3_one (x : EuclideanSpace ℝ (Fin 3)) : emb3 x 1 = x 1 := rfl
lemma emb3_two (x : EuclideanSpace ℝ (Fin 3)) : emb3 x 2 = x 2 := rfl
lemma emb3_three (x : EuclideanSpace ℝ (Fin 3)) : emb3 x 3 = 0 := rfl
lemma emb3_castSucc (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : emb3 x k.castSucc = x k := by
  fin_cases k <;> rfl

lemma hsPt_zero (n : Fin 3 → ℝ) (offset : ℝ) : hsPt n offset 0 = n 0 := rfl
lemma hsPt_one (n : Fin 3 → ℝ) (offset : ℝ) : hsPt n offset 1 = n 1 := rfl
lemma hsPt_two (n : Fin 3 → ℝ) (offset : ℝ) : hsPt n offset 2 = n 2 := rfl
lemma hsPt_three (n : Fin 3 → ℝ) (offset : ℝ) : hsPt n offset 3 = offset := rfl

lemma dirVec_zero_coord (z : Fin 4 → ℝ) (k : Fin 3) :
    dirVec 0 z k = match k with | 0 => 1 | 1 => z 0 | 2 => z 2 := rfl
lemma dirVec_one_coord (z : Fin 4 → ℝ) (k : Fin 3) :
    dirVec 1 z k = match k with | 0 => z 0 | 1 => 1 | 2 => z 2 := rfl
lemma dirVec_two_coord (z : Fin 4 → ℝ) (k : Fin 3) :
    dirVec 2 z k = match k with | 0 => z 0 | 1 => z 2 | 2 => 1 := rfl

lemma basePt_zero_coord (z : Fin 4 → ℝ) (k : Fin 3) :
    basePt 0 z k = match k with | 0 => 0 | 1 => z 1 | 2 => z 3 := rfl
lemma basePt_one_coord (z : Fin 4 → ℝ) (k : Fin 3) :
    basePt 1 z k = match k with | 0 => z 1 | 1 => 0 | 2 => z 3 := rfl
lemma basePt_two_coord (z : Fin 4 → ℝ) (k : Fin 3) :
    basePt 2 z k = match k with | 0 => z 1 | 1 => z 3 | 2 => 0 := rfl

lemma mem_decodedLine_iff (c : Fin 3) (z : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ decodedLine c z ↔
      x (c.succAbove 0) = z 0 * x c + z 1 ∧ x (c.succAbove 1) = z 2 * x c + z 3 := Iff.rfl

end

end Papers.arxiv_2504_05861
