module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nivasch, "On the complexity of the
   free space of a translating box in R^3", arXiv:2510.22386, https://arxiv.org/abs/2510.22386.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22386.SceneGeometry

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometry of Fully-Parallel Convex Polygons and the Unit Square Robot

This module develops the convex-geometric API of `FullyParallelPolygon` and constructs the
canonical `unitSquarePolygon` (`main.tex:82–99, 282–340`):

* Exact half-plane (H-)representation `body2D_eq_halfPlanes` and interior characterization
  `mem_interior_body2D_iff`.
* Monotone edge-direction lemma `det2_edgeVec_pos` and the common inward-cone direction lemma
  `exists_common_inward_dir` for any two vertices of a fully-parallel `2k`-gon (`k ≥ 3`).
* Parallel-slice pushing lemmas `vertex_slice_push` and `edge_slice_push` proving that sliding
  by any distance `t ∈ (0, d)` along edge `i` pushes touching obstacle features into the interior.
* Conversion `FullyParallelPolygon.toRobot : ConvexPolyhedralRobot` and the canonical unit square
  `unitSquarePolygon` (showing that a square has no three mutually non-parallel edges).
-/

public section

namespace Papers.arxiv_2510_22386

open Set

namespace FullyParallelPolygon

private lemma sub_mod_eq {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + n - b) % n = if b ≤ a then a - b else a + n - b := by
  split_ifs with h
  · rw [show a + n - b = (a - b) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma add_mod_eq {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · conv_lhs => rw [show a + b = (a + b - n) + n by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma sum_point2_apply {ι : Type*} (s : Finset ι) (f : ι → Point2) (k : Fin 2) :
    (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-- Cyclic previous vertex index `i - 1 (mod 2k)`. -/
def prevIdx (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) : Fin (2 * P.halfSides) :=
  ⟨(i.val + 2 * P.halfSides - 1) % (2 * P.halfSides), Nat.mod_lt _ (by have := P.hk; omega)⟩

theorem nextIdx_prevIdx (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    P.nextIdx (P.prevIdx i) = i := by
  ext
  simp only [nextIdx_eq, prevIdx]
  have hk := P.hk
  have hi := i.isLt
  rw [sub_mod_eq hi (by omega)]
  split_ifs with h
  · rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
  · rw [show i.val + 2 * P.halfSides - 1 + 1 = 2 * P.halfSides by omega, Nat.mod_self]
    omega

theorem prevIdx_nextIdx (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    P.prevIdx (P.nextIdx i) = i := by
  ext
  simp only [nextIdx_eq, prevIdx]
  have hk := P.hk
  have hi := i.isLt
  by_cases h : i.val + 1 < 2 * P.halfSides
  · rw [Nat.mod_eq_of_lt h]
    have : i.val + 1 + 2 * P.halfSides - 1 = i.val + 2 * P.halfSides := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.val + 1 = 2 * P.halfSides := by omega
    rw [heq, Nat.mod_self, zero_add]
    have hlt : 2 * P.halfSides - 1 < 2 * P.halfSides := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

theorem oppIdx_oppIdx (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    P.oppIdx (P.oppIdx i) = i := by
  ext
  simp only [oppIdx_eq]
  have hk := P.hk
  have hi := i.isLt
  rw [Nat.mod_add_mod, show i.val + P.halfSides + P.halfSides = i.val + 2 * P.halfSides by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem oppIdx_nextIdx (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    P.oppIdx (P.nextIdx i) = P.nextIdx (P.oppIdx i) := by
  ext
  simp only [oppIdx_eq, nextIdx_eq, Nat.mod_add_mod]
  congr 1; omega

theorem strictConvex_edgeVec (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    0 < det2 (P.edgeVec i) (P.edgeVec (P.nextIdx i)) := by
  have h2 : P.nextIdx (P.nextIdx i) =
      ⟨(i.val + 2) % (2 * P.halfSides), Nat.mod_lt _ (by have := P.hk; omega)⟩ := by
    ext; simp [nextIdx_eq, Nat.mod_add_mod, add_assoc]
  rw [edgeVec_eq_sub, edgeVec_eq_sub, h2]
  exact P.strictConvex i

theorem edgeVec_oppIdx (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    ∃ c : ℝ, 0 < c ∧ P.edgeVec (P.oppIdx i) = (-c) • P.edgeVec i := by
  rcases P.oppositeParallel i with ⟨c, hc, hEq⟩
  refine ⟨c, hc, ?_⟩
  have h1 : P.nextIdx (P.oppIdx i) =
      ⟨(i.val + P.halfSides + 1) % (2 * P.halfSides), Nat.mod_lt _ (by have := P.hk; omega)⟩ := by
    ext; simp [nextIdx_eq, oppIdx_eq, Nat.mod_add_mod]
  rw [edgeVec_eq_sub, h1]
  exact hEq

/-- The centroid of the `2k` vertices of `P` lies strictly inside every edge half-plane. -/
noncomputable def centroid2D (P : FullyParallelPolygon) : Point2 :=
  ((2 * P.halfSides : ℝ)⁻¹) • ∑ j : Fin (2 * P.halfSides), P.verts j

theorem centroid2D_mem_body2D (P : FullyParallelPolygon) : P.centroid2D ∈ P.body2D := by
  have hk : (0 : ℝ) < 2 * P.halfSides := by
    have := P.hk; positivity
  have hmem := (convex_convexHull ℝ (Set.range P.verts)).sum_mem
    (t := Finset.univ) (w := fun _ : Fin (2 * P.halfSides) => (2 * P.halfSides : ℝ)⁻¹)
    (z := P.verts)
    (fun _ _ => by positivity)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat, mul_inv_cancel₀ hk.ne'])
    (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)
  rw [centroid2D, Finset.smul_sum]
  exact hmem

theorem det2_edgeVec_centroid2D_pos (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    0 < det2 (P.edgeVec i) (P.centroid2D - P.verts i) := by
  have hk : (0 : ℝ) < 2 * P.halfSides := by have := P.hk; positivity
  have hdecomp : P.centroid2D - P.verts i =
      ((2 * P.halfSides : ℝ)⁻¹) • ∑ j : Fin (2 * P.halfSides), (P.verts j - P.verts i) := by
    rw [centroid2D, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ (2 * P.halfSides), smul_smul, Nat.cast_mul,
      Nat.cast_ofNat, inv_mul_cancel₀ hk.ne', one_smul]
  rw [hdecomp]
  have hlin : det2 (P.edgeVec i)
      (((2 * P.halfSides : ℝ)⁻¹) • ∑ j : Fin (2 * P.halfSides), (P.verts j - P.verts i)) =
      ((2 * P.halfSides : ℝ)⁻¹) * ∑ j : Fin (2 * P.halfSides),
        det2 (P.edgeVec i) (P.verts j - P.verts i) := by
    rw [det2_eq_coords]
    simp only [PiLp.smul_apply, smul_eq_mul, sum_point2_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [det2_eq_coords]
    ring
  rw [hlin]
  apply mul_pos (inv_pos.mpr hk)
  refine Finset.sum_pos' (fun j _ => P.leftOfEdge i j) ⟨P.oppIdx i, Finset.mem_univ _, ?_⟩
  have hk2 := P.hk
  have hi := i.isLt
  have hji : P.oppIdx i ≠ i := by
    intro h; have hv := congrArg Fin.val h; simp only [oppIdx_eq] at hv
    rw [add_mod_eq hi (by omega)] at hv; split_ifs at hv <;> omega
  have hjni : (P.oppIdx i).val ≠ (i.val + 1) % (2 * P.halfSides) := by
    simp only [oppIdx_eq]
    rw [add_mod_eq hi (by omega), add_mod_eq hi (by omega)]
    split_ifs <;> omega
  exact P.strictLeftOfEdge i (P.oppIdx i) hji hjni

/-- Every `x` lying on the closed half-planes of all edges lies in `P.body2D` (H-representation). -/
theorem body2D_eq_halfPlanes (P : FullyParallelPolygon) :
    P.body2D = {q : Point2 | ∀ i : Fin (2 * P.halfSides),
      0 ≤ det2 (P.edgeVec i) (q - P.verts i)} := by
  ext q
  constructor
  · intro hq i
    have hcvx : Convex ℝ {x : Point2 | 0 ≤ det2 (P.edgeVec i) (x - P.verts i)} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, det2_eq_coords, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul] at hx hy ⊢
      have hv0 : P.verts i 0 = a * P.verts i 0 + b * P.verts i 0 := by
        linear_combination -P.verts i 0 * hab
      have hv1 : P.verts i 1 = a * P.verts i 1 + b * P.verts i 1 := by
        linear_combination -P.verts i 1 * hab
      have hlin : P.edgeVec i 0 * (a * x 1 + b * y 1 - P.verts i 1) -
          P.edgeVec i 1 * (a * x 0 + b * y 0 - P.verts i 0) =
          a * (P.edgeVec i 0 * (x 1 - P.verts i 1) - P.edgeVec i 1 * (x 0 - P.verts i 0)) +
          b * (P.edgeVec i 0 * (y 1 - P.verts i 1) - P.edgeVec i 1 * (y 0 - P.verts i 0)) := by
        linear_combination -P.edgeVec i 0 * hv1 + P.edgeVec i 1 * hv0
      rw [hlin]; nlinarith
    exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact P.leftOfEdge i j) hcvx hq
  · intro hq
    by_cases hqc : q = P.centroid2D
    · exact hqc ▸ P.centroid2D_mem_body2D
    -- Ray from `c = P.centroid2D` through `q` hits a boundary edge `i*` at `t* ≥ 1`.
    let c := P.centroid2D
    let d := q - c
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hqc
    -- At least one edge `i` has `det2 (P.edgeVec i) d < 0` (by `oppositeParallel` and
    -- linear independence of `edgeVec 0, edgeVec 1`).
    have hex_neg : ∃ i : Fin (2 * P.halfSides), det2 (P.edgeVec i) d < 0 := by
      by_contra hall; push Not at hall
      have hall0 : ∀ i : Fin (2 * P.halfSides), det2 (P.edgeVec i) d = 0 := by
        intro i
        rcases P.edgeVec_oppIdx i with ⟨c0, hc0, hEq⟩
        have h1 : 0 ≤ det2 (P.edgeVec i) d := hall i
        have h2 : 0 ≤ det2 (P.edgeVec (P.oppIdx i)) d := hall (P.oppIdx i)
        have h3 : det2 (P.edgeVec (P.oppIdx i)) d = (-c0) * det2 (P.edgeVec i) d := by
          rw [hEq]; simp only [det2_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
        rw [h3] at h2
        nlinarith
      let i0 : Fin (2 * P.halfSides) := ⟨0, by have := P.hk; omega⟩
      have hsc : 0 < det2 (P.edgeVec i0) (P.edgeVec (P.nextIdx i0)) := P.strictConvex_edgeVec i0
      have h0 := hall0 i0
      have h1 := hall0 (P.nextIdx i0)
      apply hd_ne
      apply point2_ext
      · have : det2 (P.edgeVec i0) (P.edgeVec (P.nextIdx i0)) * d 0 = 0 := by
          simp only [det2_eq_coords] at h0 h1 ⊢
          linear_combination P.edgeVec (P.nextIdx i0) 0 * h0 - P.edgeVec i0 0 * h1
        exact (mul_eq_zero.mp this).resolve_left hsc.ne'
      · have : det2 (P.edgeVec i0) (P.edgeVec (P.nextIdx i0)) * d 1 = 0 := by
          simp only [det2_eq_coords] at h0 h1 ⊢
          linear_combination P.edgeVec (P.nextIdx i0) 1 * h0 - P.edgeVec i0 1 * h1
        exact (mul_eq_zero.mp this).resolve_left hsc.ne'
    let negIdx : Finset (Fin (2 * P.halfSides)) :=
      Finset.univ.filter fun i => det2 (P.edgeVec i) d < 0
    have hneg_ne : negIdx.Nonempty := by
      rcases hex_neg with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let ratio : Fin (2 * P.halfSides) → ℝ :=
      fun i => det2 (P.edgeVec i) (c - P.verts i) / (-det2 (P.edgeVec i) d)
    obtain ⟨iStar, hiStar_mem, hiStar_min⟩ := Finset.exists_min_image negIdx ratio hneg_ne
    have hiStar_neg : det2 (P.edgeVec iStar) d < 0 := (Finset.mem_filter.mp hiStar_mem).2
    let tStar : ℝ := ratio iStar
    have hdet_lin : ∀ (i : Fin (2 * P.halfSides)) (t : ℝ),
        det2 (P.edgeVec i) (c + t • d - P.verts i) =
          det2 (P.edgeVec i) (c - P.verts i) + t * det2 (P.edgeVec i) d := by
      intro i t; simp only [det2_eq_coords, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      ring
    have htStar_ge_one : 1 ≤ tStar := by
      have h1 : 0 ≤ det2 (P.edgeVec iStar) (q - P.verts iStar) := hq iStar
      have hqeq : q = c + (1 : ℝ) • d := by simp [d]
      rw [hqeq, hdet_lin, one_mul] at h1
      dsimp only [tStar, ratio]
      rw [one_le_div (by linarith)]
      linarith
    have htStar_pos : 0 < tStar := by linarith
    let x : Point2 := c + tStar • d
    have hx_all : ∀ i : Fin (2 * P.halfSides), 0 ≤ det2 (P.edgeVec i) (x - P.verts i) := by
      intro i
      rw [hdet_lin]
      by_cases hneg : det2 (P.edgeVec i) d < 0
      · have hle : tStar ≤ ratio i :=
          hiStar_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩)
        have hpos : 0 < -det2 (P.edgeVec i) d := by linarith
        have hmul := (le_div_iff₀ hpos).mp hle
        linarith
      · have hpos_c := P.det2_edgeVec_centroid2D_pos i
        have hge : 0 ≤ det2 (P.edgeVec i) d := not_lt.mp hneg
        nlinarith
    have hx_zero : det2 (P.edgeVec iStar) (x - P.verts iStar) = 0 := by
      rw [hdet_lin]
      have hne : -det2 (P.edgeVec iStar) d ≠ 0 := by linarith
      have hmul : tStar * det2 (P.edgeVec iStar) d =
          -det2 (P.edgeVec iStar) (c - P.verts iStar) := by
        dsimp only [tStar, ratio]
        rw [div_mul_eq_mul_div, mul_comm, div_eq_iff hne]
        ring
      linarith
    -- Show `x ∈ segment ℝ (P.verts iStar) (P.verts (P.nextIdx iStar))` using `hx_all` at
    -- `prevIdx iStar` and `nextIdx iStar`!
    have hx_on_edge : x ∈ segment ℝ (P.verts iStar) (P.verts (P.nextIdx iStar)) := by
      have he_ne := P.edgeVec_ne_zero iStar
      have hc : ∃ k : Fin 2, P.edgeVec iStar k ≠ 0 := by
        by_contra hall; push Not at hall
        exact he_ne (point2_ext (hall 0) (hall 1))
      rcases hc with ⟨k, hk⟩
      let s : ℝ := (x - P.verts iStar) k / P.edgeVec iStar k
      have hx_eq : x - P.verts iStar = s • P.edgeVec iStar := by
        simp only [det2_eq_coords, PiLp.sub_apply] at hx_zero
        fin_cases k <;>
          (apply point2_ext <;>
            simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul, s] at hk ⊢ <;>
            field_simp [hk]; linarith)
      have hs0 : 0 ≤ s := by
        have hprev := hx_all (P.prevIdx iStar)
        have hnp := P.nextIdx_prevIdx iStar
        have hsub : x - P.verts (P.prevIdx iStar) =
            P.edgeVec (P.prevIdx iStar) + s • P.edgeVec iStar := by
          have : P.verts iStar - P.verts (P.prevIdx iStar) = P.edgeVec (P.prevIdx iStar) := by
            simp only [edgeVec_eq_sub, hnp]
          calc x - P.verts (P.prevIdx iStar)
              = (P.verts iStar - P.verts (P.prevIdx iStar)) + (x - P.verts iStar) := by abel
            _ = P.edgeVec (P.prevIdx iStar) + s • P.edgeVec iStar := by rw [this, hx_eq]
        rw [hsub] at hprev
        have hcalc : det2 (P.edgeVec (P.prevIdx iStar))
            (P.edgeVec (P.prevIdx iStar) + s • P.edgeVec iStar) =
            s * det2 (P.edgeVec (P.prevIdx iStar)) (P.edgeVec iStar) := by
          simp only [det2_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hcalc] at hprev
        have hsc' : 0 < det2 (P.edgeVec (P.prevIdx iStar)) (P.edgeVec iStar) := by
          simpa [hnp] using P.strictConvex_edgeVec (P.prevIdx iStar)
        nlinarith
      have hs1 : s ≤ 1 := by
        have hnext := hx_all (P.nextIdx iStar)
        have hsub : x - P.verts (P.nextIdx iStar) = (s - 1) • P.edgeVec iStar := by
          have : P.verts iStar - P.verts (P.nextIdx iStar) = -P.edgeVec iStar := by
            simp only [edgeVec_eq_sub]; abel
          calc x - P.verts (P.nextIdx iStar)
              = (x - P.verts iStar) + (P.verts iStar - P.verts (P.nextIdx iStar)) := by abel
            _ = s • P.edgeVec iStar + (-P.edgeVec iStar) := by rw [hx_eq, this]
            _ = (s - 1) • P.edgeVec iStar := by module
        rw [hsub] at hnext
        have hcalc : det2 (P.edgeVec (P.nextIdx iStar)) ((s - 1) • P.edgeVec iStar) =
            (1 - s) * det2 (P.edgeVec iStar) (P.edgeVec (P.nextIdx iStar)) := by
          simp only [det2_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hcalc] at hnext
        have hsc' : 0 < det2 (P.edgeVec iStar) (P.edgeVec (P.nextIdx iStar)) :=
          P.strictConvex_edgeVec iStar
        nlinarith
      rw [segment_eq_image']
      refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
      change P.verts iStar + s • P.edgeVec iStar = x
      rw [← hx_eq]; abel
    have hx_body : x ∈ P.body2D :=
      (convex_convexHull ℝ (Set.range P.verts)).segment_subset
        (subset_convexHull ℝ (Set.range P.verts) ⟨iStar, rfl⟩)
        (subset_convexHull ℝ (Set.range P.verts) ⟨P.nextIdx iStar, rfl⟩) hx_on_edge
    have hq_comb : q = (1 - tStar⁻¹) • c + tStar⁻¹ • x := by
      simp only [x, d]
      rw [smul_add, smul_smul, inv_mul_cancel₀ htStar_pos.ne', one_smul]
      module
    rw [hq_comb]
    exact (convex_convexHull ℝ _) P.centroid2D_mem_body2D hx_body
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ htStar_ge_one))
      (inv_nonneg.mpr htStar_pos.le) (by ring)

/-- Characterization of the open 2D interior of `P.body2D` by strict edge inequalities. -/
theorem mem_interior_body2D_iff (P : FullyParallelPolygon) {p : Point2} :
    p ∈ interior P.body2D ↔ ∀ i : Fin (2 * P.halfSides),
      0 < det2 (P.edgeVec i) (p - P.verts i) := by
  constructor
  · intro hp i
    rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨ε, hε, hball⟩
    have hge : 0 ≤ det2 (P.edgeVec i) (p - P.verts i) := by
      rw [P.body2D_eq_halfPlanes] at *; exact interior_subset hp i
    by_contra hle; push Not at hle
    have h0 : det2 (P.edgeVec i) (p - P.verts i) = 0 := le_antisymm hle hge
    -- Step slightly outward perpendicular to `P.edgeVec i`.
    let nOut : Point2 := mkPoint2 (P.edgeVec i 1) (-P.edgeVec i 0)
    have hn_pos : 0 < ‖nOut‖ := by
      rw [norm_pos_iff]
      intro hz
      apply P.edgeVec_ne_zero i
      have h0' := congrArg (· 0) hz
      have h1' := congrArg (· 1) hz
      simp only [nOut, mkPoint2_zero, mkPoint2_one, PiLp.zero_apply] at h0' h1'
      exact point2_ext (neg_eq_zero.mp h1') h0'
    let q : Point2 := p + (ε / (2 * ‖nOut‖)) • nOut
    have hq_ball : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_eq_norm, show q - p = (ε / (2 * ‖nOut‖)) • nOut by simp [q],
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have : ε / (2 * ‖nOut‖) * ‖nOut‖ = ε / 2 := by field_simp [hn_pos.ne']
      linarith
    have hq_mem : q ∈ P.body2D := interior_subset (hball hq_ball)
    rw [P.body2D_eq_halfPlanes] at hq_mem
    have hq_i := hq_mem i
    have hdet_q : det2 (P.edgeVec i) (q - P.verts i) =
        -(ε / (2 * ‖nOut‖)) * (P.edgeVec i 0 ^ 2 + P.edgeVec i 1 ^ 2) := by
      have : q - P.verts i = (p - P.verts i) + (ε / (2 * ‖nOut‖)) • nOut := by simp [q]; abel
      rw [this]
      simp only [det2_eq_coords, nOut, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkPoint2_zero, mkPoint2_one] at h0 ⊢
      linear_combination h0
    have hsq_pos : 0 < P.edgeVec i 0 ^ 2 + P.edgeVec i 1 ^ 2 := by
      by_contra hle'; push Not at hle'
      have h00 : P.edgeVec i 0 = 0 := by
        nlinarith [sq_nonneg (P.edgeVec i 0), sq_nonneg (P.edgeVec i 1)]
      have h01 : P.edgeVec i 1 = 0 := by
        nlinarith [sq_nonneg (P.edgeVec i 0), sq_nonneg (P.edgeVec i 1)]
      exact P.edgeVec_ne_zero i (point2_ext h00 h01)
    rw [hdet_q] at hq_i
    have hneg : -(ε / (2 * ‖nOut‖)) * (P.edgeVec i 0 ^ 2 + P.edgeVec i 1 ^ 2) < 0 := by
      have : 0 < ε / (2 * ‖nOut‖) := by positivity
      nlinarith
    linarith
  · intro hp
    rw [P.body2D_eq_halfPlanes]
    let U : Set Point2 := ⋂ i : Fin (2 * P.halfSides),
      {q : Point2 | 0 < det2 (P.edgeVec i) (q - P.verts i)}
    have hUopen : IsOpen U := isOpen_iInter_of_finite fun i => by
      have hcont : Continuous (fun q : Point2 => det2 (P.edgeVec i) (q - P.verts i)) := by
        simp only [det2_eq_coords, PiLp.sub_apply]
        exact (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).sub continuous_const)).sub
          (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).sub continuous_const))
      exact isOpen_lt continuous_const hcont
    have hUsub : U ⊆ {q : Point2 | ∀ i, 0 ≤ det2 (P.edgeVec i) (q - P.verts i)} :=
      fun q hq i => (Set.mem_iInter.mp hq i).le
    exact mem_interior.mpr ⟨U, hUsub, hUopen, Set.mem_iInter.mpr hp⟩

/-- Every vertex `P.verts i` is an extreme point of `P.body2D`. -/
theorem verts_mem_extremePoints (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    P.verts i ∈ P.body2D.extremePoints ℝ := by
  refine ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, fun x hx y hy hmem => ?_⟩
  rw [P.body2D_eq_halfPlanes] at hx hy
  rw [openSegment_eq_image] at hmem
  rcases hmem with ⟨θ, ⟨hθ0, hθ1⟩, hθeq⟩
  have hzero : ∀ j : Fin (2 * P.halfSides),
      det2 (P.edgeVec j) (P.verts i - P.verts j) = 0 →
      det2 (P.edgeVec j) (x - P.verts j) = 0 ∧ det2 (P.edgeVec j) (y - P.verts j) = 0 := by
    intro j hj
    have hx' := hx j
    have hy' := hy j
    have hcomb : det2 (P.edgeVec j) (P.verts i - P.verts j) =
        (1 - θ) * det2 (P.edgeVec j) (x - P.verts j) +
        θ * det2 (P.edgeVec j) (y - P.verts j) := by
      rw [← hθeq]
      simp only [det2_eq_coords, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [hj] at hcomb
    exact ⟨by nlinarith, by nlinarith⟩
  have h1 := hzero i (by simp [det2_eq_coords])
  have h2 := hzero (P.prevIdx i) (by
    have hnp := P.nextIdx_prevIdx i
    have : P.verts i - P.verts (P.prevIdx i) = P.edgeVec (P.prevIdx i) := by
      simp only [edgeVec_eq_sub, hnp]
    rw [this]; simp only [det2_eq_coords]; ring)
  have hsc : 0 < det2 (P.edgeVec (P.prevIdx i)) (P.edgeVec i) := by
    simpa [P.nextIdx_prevIdx i] using P.strictConvex_edgeVec (P.prevIdx i)
  have hsolve : ∀ z : Point2,
      det2 (P.edgeVec i) (z - P.verts i) = 0 →
      det2 (P.edgeVec (P.prevIdx i)) (z - P.verts (P.prevIdx i)) = 0 → z = P.verts i := by
    intro z hz1 hz2
    have hz2' : det2 (P.edgeVec (P.prevIdx i)) (z - P.verts i) = 0 := by
      have hsub : z - P.verts (P.prevIdx i) =
          P.edgeVec (P.prevIdx i) + (z - P.verts i) := by
        have hnp := P.nextIdx_prevIdx i
        have : P.verts i - P.verts (P.prevIdx i) = P.edgeVec (P.prevIdx i) := by
          simp only [edgeVec_eq_sub, hnp]
        rw [← this]; abel
      rw [hsub] at hz2
      have hlin : det2 (P.edgeVec (P.prevIdx i)) (P.edgeVec (P.prevIdx i) + (z - P.verts i)) =
          det2 (P.edgeVec (P.prevIdx i)) (z - P.verts i) := by
        simp only [det2_eq_coords, PiLp.add_apply]; ring
      linarith
    apply point2_ext
    · have : det2 (P.edgeVec (P.prevIdx i)) (P.edgeVec i) * (z 0 - P.verts i 0) = 0 := by
        simp only [det2_eq_coords, PiLp.sub_apply] at hz1 hz2' ⊢
        linear_combination P.edgeVec i 0 * hz2' - P.edgeVec (P.prevIdx i) 0 * hz1
      linarith [(mul_eq_zero.mp this).resolve_left hsc.ne']
    · have : det2 (P.edgeVec (P.prevIdx i)) (P.edgeVec i) * (z 1 - P.verts i 1) = 0 := by
        simp only [det2_eq_coords, PiLp.sub_apply] at hz1 hz2' ⊢
        linear_combination P.edgeVec i 1 * hz2' - P.edgeVec (P.prevIdx i) 1 * hz1
      linarith [(mul_eq_zero.mp this).resolve_left hsc.ne']
  exact hsolve x h1.1 h2.1

/-- **Monotone edge-direction lemma**: for every edge `i` and every step `1 ≤ m < k`,
`det2 (P.edgeVec i) (P.edgeVec (i + m)) > 0`. -/
theorem det2_edgeVec_pos (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides))
    (m : ℕ) (hm1 : 1 ≤ m) (hmk : m < P.halfSides) :
    0 < det2 (P.edgeVec i)
      (P.edgeVec ⟨(i.val + m) % (2 * P.halfSides), Nat.mod_lt _ (by have := P.hk; omega)⟩) := by
  have hk := P.hk
  -- Prove by strong induction on `m` using our 8-line Cramer's rule contradiction!
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases hm0 : m' = 0
    · subst hm0
      exact P.strictConvex_edgeVec i
    · have hprev : 0 < det2 (P.edgeVec i)
          (P.edgeVec ⟨(i.val + m') % (2 * P.halfSides), Nat.mod_lt _ (by omega)⟩) :=
        ih (by omega) (by omega)
      set j1 : Fin (2 * P.halfSides) := ⟨(i.val + m') % (2 * P.halfSides), Nat.mod_lt _ (by omega)⟩
      set j2 : Fin (2 * P.halfSides) :=
        ⟨(i.val + (m' + 1)) % (2 * P.halfSides), Nat.mod_lt _ (by omega)⟩
      have hj2 : j2 = P.nextIdx j1 := by
        ext; simp [j1, j2, nextIdx_eq, Nat.mod_add_mod, add_assoc]
      have hD : 0 < det2 (P.edgeVec j1) (P.edgeVec j2) := by
        rw [hj2]; exact P.strictConvex_edgeVec j1
      by_contra hle; push Not at hle
      -- Cramer's rule: `D • (-u_i) = (-det2 u_i u_{j2}) • u_{j1} + (det2 u_i u_{j1}) • u_{j2}`.
      let α : ℝ := -det2 (P.edgeVec i) (P.edgeVec j2)
      let β : ℝ := det2 (P.edgeVec i) (P.edgeVec j1)
      have hα : 0 ≤ α := by dsimp only [α]; linarith
      have hβ : 0 < β := hprev
      have hcramer : det2 (P.edgeVec j1) (P.edgeVec j2) • (-P.edgeVec i) =
          α • P.edgeVec j1 + β • P.edgeVec j2 := by
        apply point2_ext <;>
          simp only [det2_eq_coords, α, β, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
            smul_eq_mul] <;>
          ring
      -- Apply `leftOfEdge j1 (oppIdx i)` and `leftOfEdge j2 (oppIdx i)`.
      let z : Point2 := P.verts (P.oppIdx i) - P.verts j2
      have h1 : 0 ≤ det2 (P.edgeVec j1) z := by
        have h : 0 ≤ det2 (P.edgeVec j1) (P.verts (P.oppIdx i) - P.verts j1) :=
          P.leftOfEdge j1 (P.oppIdx i)
        have hsub : P.verts (P.oppIdx i) - P.verts j1 = P.edgeVec j1 + z := by
          have : P.verts j2 - P.verts j1 = P.edgeVec j1 := by rw [hj2]; rfl
          rw [← this]; simp only [z]; abel
        rw [hsub] at h
        have hlin : det2 (P.edgeVec j1) (P.edgeVec j1 + z) = det2 (P.edgeVec j1) z := by
          simp only [det2_eq_coords, PiLp.add_apply]; ring
        linarith
      have h2 : 0 ≤ det2 (P.edgeVec j2) z := P.leftOfEdge j2 (P.oppIdx i)
      have hcomb : 0 ≤ det2 (α • P.edgeVec j1 + β • P.edgeVec j2) z := by
        have hlin : det2 (α • P.edgeVec j1 + β • P.edgeVec j2) z =
            α * det2 (P.edgeVec j1) z + β * det2 (P.edgeVec j2) z := by
          simp only [det2_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hlin]; nlinarith
      rw [← hcramer] at hcomb
      have hneg_det : det2 (P.edgeVec i) z ≤ 0 := by
        have hlin : det2 (det2 (P.edgeVec j1) (P.edgeVec j2) • (-P.edgeVec i)) z =
            -det2 (P.edgeVec j1) (P.edgeVec j2) * det2 (P.edgeVec i) z := by
          simp only [det2_eq_coords, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
        rw [hlin] at hcomb
        nlinarith
      rcases P.edgeVec_oppIdx i with ⟨c, hc, hEq⟩
      have hopp_le : det2 (P.edgeVec (P.oppIdx i)) (P.verts j2 - P.verts (P.oppIdx i)) ≤ 0 := by
        have : P.verts j2 - P.verts (P.oppIdx i) = -z := by simp [z]
        rw [this, hEq]
        have hlin : det2 ((-c) • P.edgeVec i) (-z) = c * det2 (P.edgeVec i) z := by
          simp only [det2_eq_coords, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
        rw [hlin]; nlinarith
      -- Contradict `strictLeftOfEdge (oppIdx i) j2`!
      have hi := i.isLt
      have hj2_ne1 : j2 ≠ P.oppIdx i := by
        intro heq; have hv := congrArg Fin.val heq
        simp only [j2, oppIdx_eq] at hv
        rw [add_mod_eq hi (by omega), add_mod_eq hi (by omega)] at hv
        split_ifs at hv <;> omega
      have hj2_ne2 : j2.val ≠ ((P.oppIdx i).val + 1) % (2 * P.halfSides) := by
        simp only [j2, oppIdx_eq, Nat.mod_add_mod]
        rw [add_assoc i.val P.halfSides 1, add_mod_eq hi (by omega), add_mod_eq hi (by omega)]
        split_ifs <;> omega
      have hstrict := P.strictLeftOfEdge (P.oppIdx i) j2 hj2_ne1 hj2_ne2
      have hstrict' : 0 < det2 (P.edgeVec (P.oppIdx i)) (P.verts j2 - P.verts (P.oppIdx i)) :=
        hstrict
      linarith

/-- **Common inward-cone direction lemma** (used in Lemma 9 for `k ≥ 3`): for any two vertices
`a, b` of a fully-parallel `2k`-gon with `k ≥ 3`, there exist a nonzero vector `w : Point2`,
signs `s_a, s_b ∈ {1, -1}`, and `δ > 0` such that `P.verts a + (t * s_a) • w ∈ interior P.body2D`
and `P.verts b + (t * s_b) • w ∈ interior P.body2D` for all `t ∈ Ioo 0 δ`. -/
theorem exists_common_inward_dir (P : FullyParallelPolygon) (hk3 : 3 ≤ P.halfSides)
    (a b : Fin (2 * P.halfSides)) :
    ∃ (w : Point2) (sa sb : ℝ) (δ : ℝ),
      w ≠ 0 ∧ (sa = 1 ∨ sa = -1) ∧ (sb = 1 ∨ sb = -1) ∧ 0 < δ ∧
      ∀ t ∈ Ioo 0 δ,
        P.verts a + (t * sa) • w ∈ interior P.body2D ∧
        P.verts b + (t * sb) • w ∈ interior P.body2D := by
  have hk := P.hk
  -- Pick `r < P.halfSides` with `r ≠ a.val % k` and `r ≠ b.val % k` (exists since `k ≥ 3`).
  have hex_r : ∃ r : ℕ, r < P.halfSides ∧ r ≠ a.val % P.halfSides ∧ r ≠ b.val % P.halfSides := by
    by_cases h0 : 0 ≠ a.val % P.halfSides ∧ 0 ≠ b.val % P.halfSides
    · exact ⟨0, by omega, h0.1, h0.2⟩
    by_cases h1 : 1 ≠ a.val % P.halfSides ∧ 1 ≠ b.val % P.halfSides
    · exact ⟨1, by omega, h1.1, h1.2⟩
    exact ⟨2, by omega, by omega, by omega⟩
  rcases hex_r with ⟨r, hrk, hra, hrb⟩
  let rIdx : Fin (2 * P.halfSides) := ⟨r, by omega⟩
  let w : Point2 := P.edgeVec (P.prevIdx rIdx) + P.edgeVec rIdx
  have hw_ne : w ≠ 0 := by
    intro h0
    have hsc : 0 < det2 (P.edgeVec (P.prevIdx rIdx)) (P.edgeVec rIdx) := by
      simpa [P.nextIdx_prevIdx rIdx] using P.strictConvex_edgeVec (P.prevIdx rIdx)
    have hdet0 : det2 (P.edgeVec (P.prevIdx rIdx)) w = 0 := by rw [h0]; simp [det2_eq_coords]
    have hcalc : det2 (P.edgeVec (P.prevIdx rIdx)) w =
        det2 (P.edgeVec (P.prevIdx rIdx)) (P.edgeVec rIdx) := by
      simp only [w, det2_eq_coords, PiLp.add_apply]; ring
    linarith
  -- Helper: for ANY vertex `vIdx` with `r ≠ vIdx.val % k`, there is `s ∈ {1, -1}` such that
  -- `det2 (P.edgeVec vIdx) (s • w) > 0` AND `det2 (P.edgeVec (P.prevIdx vIdx)) (s • w) > 0`!
  have cone_hit : ∀ vIdx : Fin (2 * P.halfSides), r ≠ vIdx.val % P.halfSides →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        0 < det2 (P.edgeVec vIdx) (s • w) ∧
        0 < det2 (P.edgeVec (P.prevIdx vIdx)) (s • w) := by
    intro vIdx hrv
    -- Compute step distance `m` from `vIdx` to `rIdx` mod `2k`.
    let m : ℕ := (r + 2 * P.halfSides - vIdx.val) % (2 * P.halfSides)
    have hv := vIdx.isLt
    have hm_eq : m = if vIdx.val ≤ r then r - vIdx.val else r + 2 * P.halfSides - vIdx.val :=
      sub_mod_eq (by omega) hv
    have hmod_ne : m ≠ 0 ∧ m ≠ P.halfSides := by
      have hvmod : vIdx.val % P.halfSides =
          if vIdx.val < P.halfSides then vIdx.val else vIdx.val - P.halfSides := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · conv_lhs => rw [show vIdx.val = (vIdx.val - P.halfSides) + P.halfSides by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hvmod] at hrv
      split_ifs at hrv hm_eq <;> omega
    have hm_lt : m < 2 * P.halfSides := Nat.mod_lt _ (by omega)
    have hr_eq : rIdx = ⟨(vIdx.val + m) % (2 * P.halfSides), Nat.mod_lt _ (by omega)⟩ := by
      ext; simp only [rIdx]
      rw [add_mod_eq hv hm_lt]
      split_ifs at hm_eq ⊢ <;> omega
    have hpr_eq : P.prevIdx rIdx =
        ⟨(vIdx.val + (m - 1)) % (2 * P.halfSides), Nat.mod_lt _ (by omega)⟩ := by
      ext; simp only [prevIdx, rIdx]
      rw [sub_mod_eq (by omega) (by omega), add_mod_eq hv (by omega)]
      split_ifs at hm_eq ⊢ <;> omega
    have hdet_nonneg_opp : ∀ (j idx : Fin (2 * P.halfSides)) (step : ℕ),
        1 ≤ step → step < P.halfSides →
        idx = ⟨(j.val + step) % (2 * P.halfSides), Nat.mod_lt _ (by omega)⟩ →
        0 < det2 (P.edgeVec j) (P.edgeVec idx) := fun j idx step h1 h2 heq =>
      heq ▸ P.det2_edgeVec_pos j step h1 h2
    rcases lt_or_gt_of_ne hmod_ne.2 with hmlt | hmgt
    · -- `1 ≤ m < k`: take `s = 1`!
      refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · rw [one_smul]
        have h2 : 0 < det2 (P.edgeVec vIdx) (P.edgeVec rIdx) :=
          hdet_nonneg_opp vIdx rIdx m (by omega) hmlt hr_eq
        have h1 : 0 ≤ det2 (P.edgeVec vIdx) (P.edgeVec (P.prevIdx rIdx)) := by
          by_cases hm1 : m = 1
          · have : P.prevIdx rIdx = vIdx := by
              rw [hpr_eq, hm1]; ext; simp [Nat.mod_eq_of_lt hv]
            rw [this]; simp only [det2_eq_coords]; ring_nf; exact le_rfl
          · exact (hdet_nonneg_opp vIdx (P.prevIdx rIdx) (m - 1) (by omega) (by omega) hpr_eq).le
        have hadd : det2 (P.edgeVec vIdx) w =
            det2 (P.edgeVec vIdx) (P.edgeVec (P.prevIdx rIdx)) +
            det2 (P.edgeVec vIdx) (P.edgeVec rIdx) := by
              simp only [w, det2_eq_coords, PiLp.add_apply]; ring
        linarith
      · rw [one_smul]
        have hpr_step : P.prevIdx rIdx =
            ⟨((P.prevIdx vIdx).val + m) % (2 * P.halfSides), Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only [prevIdx, rIdx]
          rw [sub_mod_eq (by omega) (by omega), sub_mod_eq hv (by omega),
            add_mod_eq (by split_ifs <;> omega) hm_lt]
          split_ifs at hm_eq ⊢ <;> omega
        have h1 : 0 < det2 (P.edgeVec (P.prevIdx vIdx)) (P.edgeVec (P.prevIdx rIdx)) :=
          hdet_nonneg_opp (P.prevIdx vIdx) (P.prevIdx rIdx) m (by omega) hmlt hpr_step
        have h2 : 0 ≤ det2 (P.edgeVec (P.prevIdx vIdx)) (P.edgeVec rIdx) := by
          by_cases hmk1 : m + 1 = P.halfSides
          · have : rIdx = P.oppIdx (P.prevIdx vIdx) := by
              ext; simp only [rIdx, oppIdx_eq, prevIdx]
              rw [sub_mod_eq hv (by omega), add_mod_eq (by split_ifs <;> omega) (by omega)]
              split_ifs at hm_eq ⊢ <;> omega
            rw [this]
            rcases P.edgeVec_oppIdx (P.prevIdx vIdx) with ⟨c, _, hEq⟩
            rw [hEq]; simp only [det2_eq_coords, PiLp.smul_apply,
              smul_eq_mul]; ring_nf; exact le_rfl
          · have hr_step : rIdx =
                ⟨((P.prevIdx vIdx).val + (m + 1)) % (2 * P.halfSides),
                  Nat.mod_lt _ (by omega)⟩ := by
              ext; simp only [prevIdx, rIdx]
              rw [sub_mod_eq hv (by omega), add_mod_eq (by split_ifs <;> omega) (by omega)]
              split_ifs at hm_eq ⊢ <;> omega
            exact (hdet_nonneg_opp (P.prevIdx vIdx) rIdx (m + 1) (by omega) (by omega) hr_step).le
        have hadd : det2 (P.edgeVec (P.prevIdx vIdx)) w =
            det2 (P.edgeVec (P.prevIdx vIdx)) (P.edgeVec (P.prevIdx rIdx)) +
            det2 (P.edgeVec (P.prevIdx vIdx)) (P.edgeVec rIdx) := by
          simp only [w, det2_eq_coords, PiLp.add_apply]; ring
        linarith
    · -- `k < m < 2k`: take `s = -1`! Use `edgeVec_oppIdx` to flip signs!
      refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · have hstep : 1 ≤ m - P.halfSides ∧ m - P.halfSides < P.halfSides := by omega
        have hop_r : P.oppIdx rIdx =
            ⟨(vIdx.val + (m - P.halfSides)) % (2 * P.halfSides), Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only [oppIdx_eq, rIdx]
          rw [add_mod_eq (by omega) (by omega), add_mod_eq hv (by omega)]
          split_ifs at hm_eq ⊢ <;> omega
        have hop_pr : P.oppIdx (P.prevIdx rIdx) =
            ⟨(vIdx.val + (m - P.halfSides - 1)) % (2 * P.halfSides), Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only [oppIdx_eq, prevIdx, rIdx]
          rw [sub_mod_eq (by omega) (by omega), add_mod_eq (by split_ifs <;> omega) (by omega),
            add_mod_eq hv (by omega)]
          split_ifs at hm_eq ⊢ <;> omega
        rcases P.edgeVec_oppIdx rIdx with ⟨c1, hc1, hEq1⟩
        rcases P.edgeVec_oppIdx (P.prevIdx rIdx) with ⟨c2, hc2, hEq2⟩
        have hpos1 : 0 < det2 (P.edgeVec vIdx) (P.edgeVec (P.oppIdx rIdx)) :=
          hdet_nonneg_opp vIdx (P.oppIdx rIdx) (m - P.halfSides) hstep.1 hstep.2 hop_r
        have hnn2 : 0 ≤ det2 (P.edgeVec vIdx) (P.edgeVec (P.oppIdx (P.prevIdx rIdx))) := by
          by_cases hm1 : m - P.halfSides = 1
          · have : P.oppIdx (P.prevIdx rIdx) = vIdx := by
              rw [hop_pr, hm1]; ext; simp [Nat.mod_eq_of_lt hv]
            rw [this]; simp only [det2_eq_coords]; ring_nf; exact le_rfl
          · exact (hdet_nonneg_opp vIdx (P.oppIdx (P.prevIdx rIdx)) (m - P.halfSides - 1)
              (by omega) (by omega) hop_pr).le
        have hd1 : det2 (P.edgeVec vIdx) (P.edgeVec (P.oppIdx rIdx)) =
            (-c1) * det2 (P.edgeVec vIdx) (P.edgeVec rIdx) := by
          rw [hEq1]; simp only [det2_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
        have hd2 : det2 (P.edgeVec vIdx) (P.edgeVec (P.oppIdx (P.prevIdx rIdx))) =
            (-c2) * det2 (P.edgeVec vIdx) (P.edgeVec (P.prevIdx rIdx)) := by
          rw [hEq2]; simp only [det2_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
        have hneg1 : det2 (P.edgeVec vIdx) (P.edgeVec rIdx) < 0 := by nlinarith
        have hnp2 : det2 (P.edgeVec vIdx) (P.edgeVec (P.prevIdx rIdx)) ≤ 0 := by nlinarith
        have hadd : det2 (P.edgeVec vIdx) ((-1 : ℝ) • w) =
            -det2 (P.edgeVec vIdx) (P.edgeVec (P.prevIdx rIdx)) -
            det2 (P.edgeVec vIdx) (P.edgeVec rIdx) := by
          simp only [w, det2_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        linarith
      · have hstep : 1 ≤ m - P.halfSides ∧ m - P.halfSides < P.halfSides := by omega
        have hop_pr : P.oppIdx (P.prevIdx rIdx) =
            ⟨((P.prevIdx vIdx).val + (m - P.halfSides)) % (2 * P.halfSides),
              Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only [oppIdx_eq, prevIdx, rIdx]
          rw [sub_mod_eq (by omega) (by omega), add_mod_eq (by split_ifs <;> omega) (by omega),
            sub_mod_eq hv (by omega), add_mod_eq (by split_ifs <;> omega) (by omega)]
          split_ifs at hm_eq ⊢ <;> omega
        rcases P.edgeVec_oppIdx rIdx with ⟨c1, hc1, hEq1⟩
        rcases P.edgeVec_oppIdx (P.prevIdx rIdx) with ⟨c2, hc2, hEq2⟩
        have hpos2 :
            0 < det2 (P.edgeVec (P.prevIdx vIdx)) (P.edgeVec (P.oppIdx (P.prevIdx rIdx))) :=
          hdet_nonneg_opp (P.prevIdx vIdx) (P.oppIdx (P.prevIdx rIdx)) (m - P.halfSides)
            hstep.1 hstep.2 hop_pr
        have hnn1 : 0 ≤ det2 (P.edgeVec (P.prevIdx vIdx)) (P.edgeVec (P.oppIdx rIdx)) := by
          by_cases hmk1 : m - P.halfSides + 1 = P.halfSides
          · have : P.oppIdx rIdx = P.oppIdx (P.prevIdx vIdx) := by
              ext; simp only [oppIdx_eq, prevIdx, rIdx]
              rw [add_mod_eq (by omega) (by omega), sub_mod_eq hv (by omega),
                add_mod_eq (by split_ifs <;> omega) (by omega)]
              split_ifs at hm_eq ⊢ <;> omega
            rw [this]
            rcases P.edgeVec_oppIdx (P.prevIdx vIdx) with ⟨c, _, hEq⟩
            rw [hEq]; simp only [det2_eq_coords, PiLp.smul_apply,
              smul_eq_mul]; ring_nf; exact le_rfl
          · have hop_r' : P.oppIdx rIdx =
                ⟨((P.prevIdx vIdx).val + (m - P.halfSides + 1)) % (2 * P.halfSides),
                  Nat.mod_lt _ (by omega)⟩ := by
              ext; simp only [oppIdx_eq, prevIdx, rIdx]
              rw [add_mod_eq (by omega) (by omega), sub_mod_eq hv (by omega),
                add_mod_eq (by split_ifs <;> omega) (by omega)]
              split_ifs at hm_eq ⊢ <;> omega
            exact (hdet_nonneg_opp (P.prevIdx vIdx) (P.oppIdx rIdx) (m - P.halfSides + 1)
              (by omega) (by omega) hop_r').le
        have hd1 : det2 (P.edgeVec (P.prevIdx vIdx)) (P.edgeVec (P.oppIdx rIdx)) =
            (-c1) * det2 (P.edgeVec (P.prevIdx vIdx)) (P.edgeVec rIdx) := by
          rw [hEq1]; simp only [det2_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
        have hd2 : det2 (P.edgeVec (P.prevIdx vIdx)) (P.edgeVec (P.oppIdx (P.prevIdx rIdx))) =
            (-c2) * det2 (P.edgeVec (P.prevIdx vIdx)) (P.edgeVec (P.prevIdx rIdx)) := by
          rw [hEq2]; simp only [det2_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
        have hnp1 : det2 (P.edgeVec (P.prevIdx vIdx)) (P.edgeVec rIdx) ≤ 0 := by nlinarith
        have hneg2 : det2 (P.edgeVec (P.prevIdx vIdx)) (P.edgeVec (P.prevIdx rIdx)) < 0 := by
          nlinarith
        have hadd : det2 (P.edgeVec (P.prevIdx vIdx)) ((-1 : ℝ) • w) =
            -det2 (P.edgeVec (P.prevIdx vIdx)) (P.edgeVec (P.prevIdx rIdx)) -
            det2 (P.edgeVec (P.prevIdx vIdx)) (P.edgeVec rIdx) := by
          simp only [w, det2_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        linarith
  obtain ⟨sa, hsa, ha1, ha2⟩ := cone_hit a hra
  obtain ⟨sb, hsb, hb1, hb2⟩ := cone_hit b hrb
  -- Choose `δ > 0` small enough that all non-incident edge inequalities stay strictly positive.
  have exists_delta : ∀ (vIdx : Fin (2 * P.halfSides)) (s : ℝ),
      0 < det2 (P.edgeVec vIdx) (s • w) → 0 < det2 (P.edgeVec (P.prevIdx vIdx)) (s • w) →
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, P.verts vIdx + (t * s) • w ∈ interior P.body2D := by
    intro vIdx s hs1 hs2
    have hper : ∀ i : Fin (2 * P.halfSides), ∃ δi > 0, ∀ t ∈ Ioo 0 δi,
        0 < det2 (P.edgeVec i) (P.verts vIdx + (t * s) • w - P.verts i) := by
      intro i
      have hlin : ∀ t, det2 (P.edgeVec i) (P.verts vIdx + (t * s) • w - P.verts i) =
          det2 (P.edgeVec i) (P.verts vIdx - P.verts i) + t * det2 (P.edgeVec i) (s • w) := by
        intro t
        simp only [det2_eq_coords, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]; ring
      by_cases hi1 : i = vIdx
      · subst hi1
        refine ⟨1, zero_lt_one, fun t ht => ?_⟩
        rw [hlin, sub_self]; simp only [det2_eq_coords, PiLp.zero_apply, mul_zero, sub_self,
          zero_add]
        exact mul_pos ht.1 hs1
      · by_cases hi2 : i = P.prevIdx vIdx
        · subst hi2
          refine ⟨1, zero_lt_one, fun t ht => ?_⟩
          rw [hlin]
          have h0 : det2 (P.edgeVec (P.prevIdx vIdx))
              (P.verts vIdx - P.verts (P.prevIdx vIdx)) = 0 := by
            have hnp := P.nextIdx_prevIdx vIdx
            have : P.verts vIdx - P.verts (P.prevIdx vIdx) = P.edgeVec (P.prevIdx vIdx) := by
              simp only [edgeVec_eq_sub, hnp]
            rw [this]; simp only [det2_eq_coords]; ring
          rw [h0, zero_add]
          exact mul_pos ht.1 hs2
        · have hne_next : vIdx.val ≠ (i.val + 1) % (2 * P.halfSides) := by
            intro heq
            apply hi2
            have : vIdx = P.nextIdx i := Fin.ext heq
            rw [this, P.prevIdx_nextIdx]
          have hpos : 0 < det2 (P.edgeVec i) (P.verts vIdx - P.verts i) :=
            P.strictLeftOfEdge i vIdx (Ne.symm hi1) hne_next
          let M : ℝ := |det2 (P.edgeVec i) (s • w)| + 1
          refine ⟨det2 (P.edgeVec i) (P.verts vIdx - P.verts i) / (2 * M), by positivity,
            fun t ht => ?_⟩
          rw [hlin]
          have h1 : t * |det2 (P.edgeVec i) (s • w)| <
              det2 (P.edgeVec i) (P.verts vIdx - P.verts i) / 2 := by
            have hMpos : 0 < M := by positivity
            have hle : t * |det2 (P.edgeVec i) (s • w)| ≤ t * M :=
              mul_le_mul_of_nonneg_left (by linarith) ht.1.le
            have hlt : t * M < det2 (P.edgeVec i) (P.verts vIdx - P.verts i) / (2 * M) * M :=
              mul_lt_mul_of_pos_right ht.2 hMpos
            have hsimp : det2 (P.edgeVec i) (P.verts vIdx - P.verts i) / (2 * M) * M =
                det2 (P.edgeVec i) (P.verts vIdx - P.verts i) / 2 := by field_simp [hMpos.ne']
            linarith
          have habs : -(t * |det2 (P.edgeVec i) (s • w)|) ≤ t * det2 (P.edgeVec i) (s • w) := by
            nlinarith [neg_abs_le (det2 (P.edgeVec i) (s • w)), ht.1]
          linarith
    choose δf hδpos hδok using hper
    let Sδ : Finset ℝ := Finset.univ.image δf
    have hSδ_ne : Sδ.Nonempty :=
      ⟨δf ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let δ : ℝ := Sδ.min' hSδ_ne
    have hδp : 0 < δ := by
      rcases Finset.mem_image.mp (Finset.min'_mem Sδ hSδ_ne) with ⟨i, _, hi⟩
      dsimp only [δ]; rw [← hi]; exact hδpos i
    refine ⟨δ, hδp, fun t ht => (P.mem_interior_body2D_iff).mpr fun i => ?_⟩
    have hle : δ ≤ δf i := Finset.min'_le Sδ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact hδok i t ⟨ht.1, lt_of_lt_of_le ht.2 hle⟩
  obtain ⟨δa, hδa, hoka⟩ := exists_delta a sa ha1 ha2
  obtain ⟨δb, hδb, hokb⟩ := exists_delta b sb hb1 hb2
  refine ⟨w, sa, sb, min δa δb, hw_ne, hsa, hsb, lt_min hδa hδb, fun t ht =>
    ⟨hoka t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩,
     hokb t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩⟩⟩

/-- **Non-parallel edge slice pushing** (`main.tex:338`): for any edge `i` with unit direction
`u = (P.edgeLen i)⁻¹ • P.edgeVec i` and `d = P.minOppEdgeLen i`, and any non-parallel edge `j`
(`j ≠ i`, `j ≠ P.oppIdx i`), moving any open-edge point `r ∈ openSegment (e_j)` along `u` by
distance `t ∈ Ioo 0 d` (in the inward sign `s_j ∈ {1, -1}` depending only on `i, j`) enters
`interior P.body2D`. -/
theorem edge_slice_push (P : FullyParallelPolygon) (i j : Fin (2 * P.halfSides))
    (hji : j ≠ i) (hjopp : j ≠ P.oppIdx i) :
    let u : Point2 := (P.edgeLen i)⁻¹ • P.edgeVec i
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ r ∈ openSegment ℝ (P.verts j) (P.verts (P.nextIdx j)),
      ∀ t ∈ Ioo 0 (P.minOppEdgeLen i), r + (t * s) • u ∈ interior P.body2D := by
  intro u
  have hlen_pos : 0 < P.edgeLen i := P.edgeLen_pos i
  have hdet_ne : det2 (P.edgeVec j) u ≠ 0 := by
    have hu_eq : det2 (P.edgeVec j) u = (P.edgeLen i)⁻¹ * det2 (P.edgeVec j) (P.edgeVec i) := by
      simp only [u, det2_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hu_eq]
    apply mul_ne_zero (inv_ne_zero hlen_pos.ne')
    have hk := P.hk
    have hi := i.isLt
    have hj := j.isLt
    let m : ℕ := (j.val + 2 * P.halfSides - i.val) % (2 * P.halfSides)
    have hm_eq : m = if i.val ≤ j.val then j.val - i.val else j.val + 2 * P.halfSides - i.val :=
      sub_mod_eq hj hi
    have hm_ne0 : m ≠ 0 := by
      intro h0; apply hji; ext; split_ifs at hm_eq <;> omega
    have hm_nek : m ≠ P.halfSides := by
      intro hk0; apply hjopp; ext; simp only [oppIdx_eq]
      rw [add_mod_eq hi (by omega)]
      split_ifs at hm_eq ⊢ <;> omega
    have hm_lt : m < 2 * P.halfSides := Nat.mod_lt _ (by omega)
    have hj_eq : j = ⟨(i.val + m) % (2 * P.halfSides), Nat.mod_lt _ (by omega)⟩ := by
      ext
      change j.val = (i.val + m) % (2 * P.halfSides)
      rw [add_mod_eq hi hm_lt]; split_ifs at hm_eq ⊢ <;> omega
    rcases lt_or_gt_of_ne hm_nek with hlt | hgt
    · have hpos := hj_eq ▸ P.det2_edgeVec_pos i m (by omega) hlt
      have : det2 (P.edgeVec j) (P.edgeVec i) = -det2 (P.edgeVec i) (P.edgeVec j) := by
        simp only [det2_eq_coords]; ring
      linarith
    · have hop_eq : P.oppIdx j =
          ⟨(i.val + (m - P.halfSides)) % (2 * P.halfSides), Nat.mod_lt _ (by omega)⟩ := by
        ext; simp only [oppIdx_eq]
        rw [add_mod_eq hj (by omega), add_mod_eq hi (by omega)]
        split_ifs at hm_eq ⊢ <;> omega
      have hpos := hop_eq ▸ P.det2_edgeVec_pos i (m - P.halfSides) (by omega) (by omega)
      rcases P.edgeVec_oppIdx j with ⟨c, hc, hEq⟩
      rw [hEq] at hpos
      have hlin : det2 (P.edgeVec i) ((-c) • P.edgeVec j) =
          c * det2 (P.edgeVec j) (P.edgeVec i) := by
        simp only [det2_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hlin] at hpos
      nlinarith
  let s : ℝ := if 0 < det2 (P.edgeVec j) u then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
  have hsu_pos : 0 < det2 (P.edgeVec j) (s • u) := by
    dsimp only [s]
    split_ifs with h
    · simpa using h
    · have hneg : det2 (P.edgeVec j) u < 0 := lt_of_le_of_ne (not_lt.mp h) hdet_ne
      simp only [det2_eq_coords, PiLp.smul_apply, smul_eq_mul] at hneg ⊢; linarith
  refine ⟨s, hs, fun r hr t ht => ?_⟩
  have hr_body : r ∈ P.body2D :=
    (convex_convexHull ℝ (Set.range P.verts)).segment_subset
      (subset_convexHull ℝ (Set.range P.verts) ⟨j, rfl⟩)
      (subset_convexHull ℝ (Set.range P.verts) ⟨P.nextIdx j, rfl⟩)
      (openSegment_subset_segment ℝ _ _ hr)
  -- Every edge `m ≠ j` satisfies `0 < det2 (P.edgeVec m) (r - P.verts m)`!
  have hr_strict : ∀ m : Fin (2 * P.halfSides), m ≠ j →
      0 < det2 (P.edgeVec m) (r - P.verts m) := by
    intro m hm
    rw [openSegment_eq_image] at hr
    rcases hr with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hlin : det2 (P.edgeVec m)
        ((1 - θ) • P.verts j + θ • P.verts (P.nextIdx j) - P.verts m) =
        (1 - θ) * det2 (P.edgeVec m) (P.verts j - P.verts m) +
        θ * det2 (P.edgeVec m) (P.verts (P.nextIdx j) - P.verts m) := by
      simp only [det2_eq_coords, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [hlin]
    have hge1 : 0 ≤ det2 (P.edgeVec m) (P.verts j - P.verts m) := P.leftOfEdge m j
    have hge2 : 0 ≤ det2 (P.edgeVec m) (P.verts (P.nextIdx j) - P.verts m) :=
      P.leftOfEdge m (P.nextIdx j)
    by_cases h1 : j.val = (m.val + 1) % (2 * P.halfSides)
    · have hk := P.hk
      have hm' := m.isLt
      have hj' := j.isLt
      have hnext_ne1 : P.nextIdx j ≠ m := by
        intro heq
        have hj'' : j = P.nextIdx m := Fin.ext h1
        have hnm : P.nextIdx (P.nextIdx m) = m := hj'' ▸ heq
        have hv := congrArg Fin.val hnm
        simp only [nextIdx_eq, Nat.mod_add_mod] at hv
        rw [add_assoc m.val 1 1, add_mod_eq hm' (by omega)] at hv
        split_ifs at hv <;> omega
      have hnext_ne2 : (P.nextIdx j).val ≠ (m.val + 1) % (2 * P.halfSides) := by
        intro heq; rw [← h1] at heq
        have hv : (j.val + 1) % (2 * P.halfSides) = j.val := heq
        rw [add_mod_eq hj' (by omega)] at hv
        split_ifs at hv <;> omega
      have hpos2 : 0 < det2 (P.edgeVec m) (P.verts (P.nextIdx j) - P.verts m) :=
        P.strictLeftOfEdge m (P.nextIdx j) hnext_ne1 hnext_ne2
      nlinarith
    · have hpos1 : 0 < det2 (P.edgeVec m) (P.verts j - P.verts m) :=
        P.strictLeftOfEdge m j hm.symm h1
      nlinarith
  have hr_zero_j : det2 (P.edgeVec j) (r - P.verts j) = 0 := by
    rw [openSegment_eq_image] at hr
    rcases hr with ⟨θ, _, rfl⟩
    have hsub : (1 - θ) • P.verts j + θ • P.verts (P.nextIdx j) - P.verts j =
        θ • P.edgeVec j := by simp only [edgeVec_eq_sub]; module
    rw [hsub]; simp only [det2_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
  -- Apply `P.slice_length_ge i hr_body` to obtain `[qBot, qTop] ⊆ P.body2D` on the `u`-line of `r`.
  obtain ⟨qBot, qTop, L, hqBot, hqTop, hLd, hcol, hdiff⟩ := P.slice_length_ge i hr_body
  have hu_ne : u ≠ 0 := smul_ne_zero (inv_ne_zero hlen_pos.ne') (P.edgeVec_ne_zero i)
  have hcol_ex : ∃ α : ℝ, qBot - r = α • u := by
    have hc : ∃ k : Fin 2, u k ≠ 0 := by
      by_contra hall; push Not at hall; exact hu_ne (point2_ext (hall 0) (hall 1))
    rcases hc with ⟨k, hk⟩
    refine ⟨(qBot - r) k / u k, ?_⟩
    simp only [det2_eq_coords, PiLp.sub_apply] at hcol
    fin_cases k <;>
      (apply point2_ext <;>
        simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul] at hk ⊢ <;>
        field_simp [hk]; linarith)
  rcases hcol_ex with ⟨α, hα⟩
  have hqBot_eq : qBot = r + α • u := by rw [← hα]; abel
  have hqTop_eq : qTop = r + (α + L) • u := by
    have : qTop = qBot + L • u := by rw [← hdiff]; abel
    rw [this, hqBot_eq, add_assoc, ← add_smul]
  -- Pick the endpoint `qFar ∈ {qBot, qTop}` at distance `≥ L ≥ d` from `r` in direction `s • u`.
  have hex_far : ∃ (qFar : Point2) (distFar : ℝ), qFar ∈ P.body2D ∧ P.minOppEdgeLen i ≤ distFar ∧
      qFar = r + (distFar * s) • u := by
    have hqB_j : 0 ≤ det2 (P.edgeVec j) (qBot - P.verts j) :=
      (P.body2D_eq_halfPlanes ▸ hqBot) j
    have hqT_j : 0 ≤ det2 (P.edgeVec j) (qTop - P.verts j) :=
      (P.body2D_eq_halfPlanes ▸ hqTop) j
    have hdB : det2 (P.edgeVec j) (qBot - P.verts j) = α * det2 (P.edgeVec j) u := by
      have : qBot - P.verts j = (r - P.verts j) + α • u := by rw [hqBot_eq]; abel
      rw [this]; simp only [det2_eq_coords, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at hr_zero_j ⊢
      linear_combination hr_zero_j
    have hdT : det2 (P.edgeVec j) (qTop - P.verts j) = (α + L) * det2 (P.edgeVec j) u := by
      have : qTop - P.verts j = (r - P.verts j) + (α + L) • u := by rw [hqTop_eq]; abel
      rw [this]; simp only [det2_eq_coords, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at hr_zero_j ⊢
      linear_combination hr_zero_j
    rcases hs with hs1 | hs1
    · rw [hs1, one_smul] at hsu_pos
      have hαnn : 0 ≤ α := by rw [hdB] at hqB_j; nlinarith
      exact ⟨qTop, α + L, hqTop, by linarith, by rw [hs1, mul_one]; exact hqTop_eq⟩
    · rw [hs1] at hsu_pos
      have hu_neg : det2 (P.edgeVec j) u < 0 := by
        have hneg : det2 (P.edgeVec j) ((-1 : ℝ) • u) = -det2 (P.edgeVec j) u := by
          simp only [det2_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
        linarith
      have hαLnp : α + L ≤ 0 := by rw [hdT] at hqT_j; nlinarith
      exact ⟨qBot, -α, hqBot, by linarith, by rw [hs1]; simpa [neg_mul] using hqBot_eq⟩
  rcases hex_far with ⟨qFar, distFar, hqFar, hdist_ge, hqFar_eq⟩
  have hdist_pos : 0 < distFar := lt_of_lt_of_le (P.minOppEdgeLen_pos i) hdist_ge
  let lam : ℝ := t / distFar
  have hlam0 : 0 < lam := div_pos ht.1 hdist_pos
  have hlam1 : lam < 1 := (div_lt_one hdist_pos).mpr (lt_of_lt_of_le ht.2 hdist_ge)
  have hcomb : r + (t * s) • u = (1 - lam) • r + lam • qFar := by
    rw [hqFar_eq, smul_add]
    have hsm : lam • (distFar * s) • u = (t * s) • u := by
      rw [smul_smul]
      congr 1
      dsimp only [lam]; field_simp [hdist_pos.ne']
    rw [hsm]; module
  rw [P.mem_interior_body2D_iff]
  intro m
  by_cases hm : m = j
  · rw [hm]
    have hsub : r + (t * s) • u - P.verts j = (r - P.verts j) + t • (s • u) := by
      rw [mul_smul]; abel
    rw [hsub]
    have hcalc : det2 (P.edgeVec j) ((r - P.verts j) + t • (s • u)) =
        det2 (P.edgeVec j) (r - P.verts j) + t * det2 (P.edgeVec j) (s • u) := by
      simp only [det2_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hcalc, hr_zero_j, zero_add]
    exact mul_pos ht.1 hsu_pos
  · rw [hcomb]
    have hlin : det2 (P.edgeVec m) ((1 - lam) • r + lam • qFar - P.verts m) =
        (1 - lam) * det2 (P.edgeVec m) (r - P.verts m) +
        lam * det2 (P.edgeVec m) (qFar - P.verts m) := by
      simp only [det2_eq_coords, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [hlin]
    have h1 := hr_strict m hm
    have h2 := (P.body2D_eq_halfPlanes ▸ hqFar) m
    nlinarith

/-- The `i`-th boundary edge of `P` embedded in `{y = 0} ⊆ Point3`. -/
@[expose] noncomputable def robotEdge (P : FullyParallelPolygon)
    (i : Fin (2 * P.halfSides)) : RobotEdge :=
  ⟨embedXZ (P.verts i), embedXZ (P.verts (P.nextIdx i)), fun h => by
    apply P.edgeVec_ne_zero i
    have h0 := congrArg (· 0) h
    have h2 := congrArg (· 2) h
    simp only [embedXZ_apply_zero, embedXZ_apply_two] at h0 h2
    rw [edgeVec_eq_sub, point2_ext h0 h2, sub_self]⟩

@[simp] theorem robotEdge_a (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    (P.robotEdge i).a = embedXZ (P.verts i) := rfl

@[simp] theorem robotEdge_b (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    (P.robotEdge i).b = embedXZ (P.verts (P.nextIdx i)) := rfl

theorem robotEdge_dir (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    (P.robotEdge i).dir = embedXZ (P.edgeVec i) := by
  apply point3_ext <;> simp [RobotEdge.dir_eq_sub, robotEdge, edgeVec_eq_sub]

/-- The unique 2D face of `P` lying in `{y = 0} ⊆ Point3` with normal `e1`. -/
noncomputable def robotFace (P : FullyParallelPolygon) : RobotFace :=
  let embL : Point2 →ₗ[ℝ] Point3 :=
    { toFun := embedXZ
      map_add' := fun x y => by apply point3_ext <;> simp
      map_smul' := fun c x => by apply point3_ext <;> simp  }
  have hemb_cont : Continuous embL := LinearMap.continuous_of_finiteDimensional embL
  have hnorm_emb : ∀ a b : Point2, ‖embedXZ a - embedXZ b‖ = ‖a - b‖ := fun a b => by
    have hsq : ‖embedXZ a - embedXZ b‖ ^ 2 = ‖a - b‖ ^ 2 := by
      rw [norm_sq_point3, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, embedXZ_apply_zero,
        embedXZ_apply_one, embedXZ_apply_two,
        PiLp.sub_apply, sub_zero]
      ring
    nlinarith [norm_nonneg (embedXZ a - embedXZ b), norm_nonneg (a - b)]
  { toSet := P.body3D
    relint := embedXZ '' interior P.body2D
    normal := e1
    hnormal := fun h => by simpa  using congrArg (· 1) h
    origin := 0
    subset_plane := by
      rintro _ ⟨q, _, rfl⟩
      rw [sub_zero, inner_point3]; simp
    relint_subset := Set.image_mono interior_subset
    relint_open := by
      rintro _ ⟨p, hp, rfl⟩
      rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨ε, hε, hball⟩
      refine ⟨ε, hε, fun q hqplane hdist => ?_⟩
      have hq1 : q 1 = 0 := by
        rw [sub_zero, inner_point3] at hqplane
        simp only [e1_zero, e1_one, e1_two, zero_mul,
          one_mul,
          zero_add, add_zero] at hqplane
        exact hqplane
      let q2 : Point2 := mkPoint2 (q 0) (q 2)
      have hq_eq : q = embedXZ q2 :=
        point3_ext (by simp [q2]) (by simpa  using hq1) (by simp [q2])
      have hq2_ball : q2 ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, dist_eq_norm, ← hnorm_emb, ← hq_eq]; exact hdist
      exact hq_eq ▸ ⟨q2, hball hq2_ball, rfl⟩
    isCompact := ((Set.finite_range P.verts).isCompact_convexHull ℝ).image hemb_cont
    convex_relint := ((convex_convexHull ℝ _).interior).linear_image embL }

theorem robotFace_toSet (P : FullyParallelPolygon) : P.robotFace.toSet = P.body3D := by rfl

theorem robotFace_relint (P : FullyParallelPolygon) :
    P.robotFace.relint = embedXZ '' interior P.body2D := by rfl

theorem robotFace_normal (P : FullyParallelPolygon) : P.robotFace.normal = e1 := by rfl

theorem robotFace_origin (P : FullyParallelPolygon) : P.robotFace.origin = 0 := by rfl

/-- Convert a `FullyParallelPolygon P` into a `ConvexPolyhedralRobot` lying in `{y = 0}`. -/
noncomputable def toRobot (P : FullyParallelPolygon) : ConvexPolyhedralRobot := by
  classical
  let verts3 : Finset Point3 := Finset.univ.image fun i => embedXZ (P.verts i)
  let edges3 : Finset RobotEdge := Finset.univ.image P.robotEdge
  let embL : Point2 →ₗ[ℝ] Point3 :=
    { toFun := embedXZ
      map_add' := fun x y => by apply point3_ext <;> simp
      map_smul' := fun c x => by apply point3_ext <;> simp  }
  have hemb_cont : Continuous embL := LinearMap.continuous_of_finiteDimensional embL
  have hnorm_emb : ∀ a b : Point2, ‖embedXZ a - embedXZ b‖ = ‖a - b‖ := fun a b => by
    have hsq : ‖embedXZ a - embedXZ b‖ ^ 2 = ‖a - b‖ ^ 2 := by
      rw [norm_sq_point3, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, embedXZ_apply_zero,
        embedXZ_apply_one, embedXZ_apply_two,
        PiLp.sub_apply, sub_zero]
      ring
    nlinarith [norm_nonneg (embedXZ a - embedXZ b), norm_nonneg (a - b)]
  let face3 : RobotFace := P.robotFace
  have hbody_hull : P.body3D = convexHull ℝ (verts3 : Set Point3) := by
    have h1 : (verts3 : Set Point3) = embL.toAffineMap '' Set.range P.verts := by
      ext x; simp [verts3, embL]
    rw [h1, ← embL.toAffineMap.image_convexHull]
    rfl
  have hfront_edges : P.body3D \ (embedXZ '' interior P.body2D) ⊆
      ⋃ e ∈ (edges3 : Set RobotEdge), e.toSet := by
    rintro _ ⟨⟨q, hq, rfl⟩, hnotint⟩
    have hqn : q ∉ interior P.body2D := fun h => hnotint ⟨q, h, rfl⟩
    rw [P.mem_interior_body2D_iff] at hqn
    push Not at hqn
    rcases hqn with ⟨m, hm_le⟩
    have hq_hp : ∀ j, 0 ≤ det2 (P.edgeVec j) (q - P.verts j) := by
      rw [P.body2D_eq_halfPlanes] at hq; exact hq
    have hm_zero : det2 (P.edgeVec m) (q - P.verts m) = 0 := le_antisymm hm_le (hq_hp m)
    -- Express `q = P.verts m + t • P.edgeVec m` and show `t ∈ [0, 1]`.
    have hev_ne : P.edgeVec m ≠ 0 := P.edgeVec_ne_zero m
    have hcol : ∃ t : ℝ, q - P.verts m = t • P.edgeVec m := by
      by_cases h0 : P.edgeVec m 0 ≠ 0
      · refine ⟨(q - P.verts m) 0 / P.edgeVec m 0, point2_ext ?_ ?_⟩
        · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [h0]
        · simp only [det2_eq_coords] at hm_zero
          simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
      · push Not at h0
        have h1 : P.edgeVec m 1 ≠ 0 := fun h1 => hev_ne (point2_ext h0 h1)
        refine ⟨(q - P.verts m) 1 / P.edgeVec m 1, point2_ext ?_ ?_⟩
        · simp only [det2_eq_coords, h0, zero_mul, zero_sub, neg_eq_zero] at hm_zero
          have hq0 : (q - P.verts m) 0 = 0 := (mul_eq_zero.mp hm_zero).resolve_left h1
          simp [hq0, h0]
        · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [h1]
    rcases hcol with ⟨t, ht_eq⟩
    have hq_eq : q = P.verts m + t • P.edgeVec m := by rw [← ht_eq]; abel
    have ht0 : 0 ≤ t := by
      have hp := hq_hp (P.prevIdx m)
      have hdiff : q - P.verts (P.prevIdx m) =
          P.edgeVec (P.prevIdx m) + t • P.edgeVec m := by
        have hpv : P.edgeVec (P.prevIdx m) = P.verts m - P.verts (P.prevIdx m) := by
          rw [edgeVec_eq_sub, P.nextIdx_prevIdx]
        rw [hq_eq, hpv]; abel
      rw [hdiff] at hp
      have hcalc : det2 (P.edgeVec (P.prevIdx m))
          (P.edgeVec (P.prevIdx m) + t • P.edgeVec m) =
          t * det2 (P.edgeVec (P.prevIdx m)) (P.edgeVec m) := by
        simp only [det2_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hcalc] at hp
      have hpos : 0 < det2 (P.edgeVec (P.prevIdx m)) (P.edgeVec m) := by
        simpa [P.nextIdx_prevIdx] using P.strictConvex_edgeVec (P.prevIdx m)
      nlinarith
    have ht1 : t ≤ 1 := by
      have hn := hq_hp (P.nextIdx m)
      have hdiff : q - P.verts (P.nextIdx m) = (t - 1) • P.edgeVec m := by
        rw [hq_eq, edgeVec_eq_sub]; module
      rw [hdiff] at hn
      have hcalc : det2 (P.edgeVec (P.nextIdx m)) ((t - 1) • P.edgeVec m) =
          (1 - t) * det2 (P.edgeVec m) (P.edgeVec (P.nextIdx m)) := by
        simp only [det2_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hcalc] at hn
      have hpos : 0 < det2 (P.edgeVec m) (P.edgeVec (P.nextIdx m)) := P.strictConvex_edgeVec m
      nlinarith
    refine Set.mem_iUnion₂.mpr ⟨P.robotEdge m, Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩), ?_⟩
    rw [RobotEdge.toSet_eq_segment, segment_eq_image']
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    change embL (P.verts m) + t • (embL (P.verts (P.nextIdx m)) - embL (P.verts m)) = embL q
    rw [← map_sub, ← map_smul, ← map_add]
    congr 1; exact hq_eq.symm
  refine
    { body := P.body3D
      isCompact := ((Set.finite_range P.verts).isCompact_convexHull ℝ).image hemb_cont
      convex := (convex_convexHull ℝ _).linear_image embL
      vertices := verts3
      edges := edges3
      faces := {face3}
      body_eq_convexHull := hbody_hull
      vertices_extreme := ?_
      edges_subset := ?_
      faces_subset := ?_
      edge_verts_mem := ?_
      face_frontier_subset_edges := ?_
      frontier_subset_features := ?_
      face_local_shift := ?_
      edge_local_shift := ?_ }
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    have hex := P.verts_mem_extremePoints i
    refine ⟨⟨P.verts i, hex.1, rfl⟩, fun y hy z hz hmem => ?_⟩
    rcases hy with ⟨y2, hy2, rfl⟩
    rcases hz with ⟨z2, hz2, rfl⟩
    rw [openSegment_eq_image] at hmem
    rcases hmem with ⟨θ, hθ, hθeq⟩
    have h2 : P.verts i ∈ openSegment ℝ y2 z2 := by
      rw [openSegment_eq_image]
      refine ⟨θ, hθ, ?_⟩
      apply point2_ext
      · simpa  using congrArg (· 0) hθeq
      · simpa  using congrArg (· 2) hθeq
    exact congrArg embedXZ (hex.2 hy2 hz2 h2)
  · intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    have hsub : segment ℝ (P.verts i) (P.verts (P.nextIdx i)) ⊆ P.body2D :=
      (convex_convexHull ℝ (Set.range P.verts)).segment_subset
        (subset_convexHull ℝ (Set.range P.verts) ⟨i, rfl⟩)
        (subset_convexHull ℝ (Set.range P.verts) ⟨P.nextIdx i, rfl⟩)
    change segment ℝ (embL.toAffineMap (P.verts i)) (embL.toAffineMap (P.verts (P.nextIdx i))) ⊆
      embL.toAffineMap '' P.body2D
    rw [← image_segment (𝕜 := ℝ) embL.toAffineMap]
    exact Set.image_mono hsub
  · intro F hF
    rw [Finset.mem_singleton.mp hF, show face3.toSet = P.body3D from P.robotFace_toSet]
  · intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
      Finset.mem_image_of_mem _ (Finset.mem_univ (P.nextIdx i))⟩
  · intro F hF
    rw [Finset.mem_singleton.mp hF]
    exact hfront_edges
  · intro x hx
    have hxB : x ∈ P.body3D :=
      (((Set.finite_range P.verts).isCompact_convexHull ℝ).image hemb_cont).isClosed.frontier_subset
        hx
    by_cases hrel : x ∈ face3.relint
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨face3, Finset.mem_coe.mpr (Finset.mem_singleton_self _),
        hrel⟩)
    · rcases Set.mem_iUnion₂.mp (hfront_edges ⟨hxB, hrel⟩) with ⟨e, he, hxe⟩
      by_cases hopen : x ∈ e.openSet
      · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, hopen⟩))
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨i, _, rfl⟩
        rw [RobotEdge.toSet_eq_segment, segment_eq_image'] at hxe
        rcases hxe with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hbd : t = 0 ∨ t = 1 := by
          by_contra hne; push Not at hne
          apply hopen
          rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image']
          exact ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm hne.1), lt_of_le_of_ne ht1 hne.2⟩, rfl⟩
        rcases hbd with rfl | rfl
        · exact Or.inl (Or.inl (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [robotEdge]⟩)))
        · exact Or.inl (Or.inl (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨P.nextIdx i, Finset.mem_univ _, by simp [robotEdge]⟩)))
  · intro F hF b₀ hb₀
    rw [Finset.mem_singleton.mp hF] at hb₀ ⊢
    rcases hb₀ with ⟨p₀, hp₀, rfl⟩
    rcases Metric.isOpen_iff.mp isOpen_interior p₀ hp₀ with ⟨ε, hε, hball⟩
    refine ⟨ε / 2, half_pos hε, fun b u hb hbb hu_orth hu_norm => ?_⟩
    rcases hb with ⟨q, _, rfl⟩
    have hu1 : u 1 = 0 := by
      rw [show face3.normal = e1 from P.robotFace_normal, inner_point3] at hu_orth
      simpa  using hu_orth
    let u2 : Point2 := mkPoint2 (u 0) (u 2)
    have hu_eq : u = embedXZ u2 :=
      point3_ext (by simp [u2]) (by simpa  using hu1) (by simp [u2])
    have hbu_eq : embedXZ q + u = embedXZ (q + u2) := by
      rw [hu_eq]; exact (embL.map_add q u2).symm
    rw [hbu_eq]
    refine ⟨q + u2, interior_subset (hball ?_), rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖q - p₀‖ < ε / 2 := by rw [← hnorm_emb]; exact hbb
    have h2 : ‖u2‖ < ε / 2 := by
      have : ‖embedXZ u2 - embedXZ 0‖ = ‖u2 - 0‖ := hnorm_emb u2 0
      simp only [sub_zero] at this
      have he0 : embedXZ 0 = 0 := embL.map_zero
      rw [he0, sub_zero, ← hu_eq] at this
      linarith
    calc ‖q + u2 - p₀‖ = ‖(q - p₀) + u2‖ := by congr 1; abel
      _ ≤ ‖q - p₀‖ + ‖u2‖ := norm_add_le _ _
      _ < ε := by linarith
  · intro e he b₀ hb₀
    rcases Finset.mem_image.mp he with ⟨m, _, rfl⟩
    rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hb₀
    rcases hb₀ with ⟨θ, ⟨hθ0, hθ1⟩, hb₀_def⟩
    let p₀ : Point2 := P.verts m + θ • P.edgeVec m
    have hb₀_eq : b₀ = embedXZ p₀ := by
      rw [← hb₀_def]
      change embL (P.verts m) + θ • (embL (P.verts (P.nextIdx m)) - embL (P.verts m)) = embL p₀
      rw [← map_sub, ← map_smul, ← map_add]; rfl
    rw [hb₀_eq]
    have hpos_j : ∀ j : Fin (2 * P.halfSides), j ≠ m →
        0 < det2 (P.edgeVec j) (p₀ - P.verts j) := by
      intro j hjm
      have hlin : det2 (P.edgeVec j) (p₀ - P.verts j) =
          (1 - θ) * det2 (P.edgeVec j) (P.verts m - P.verts j) +
          θ * det2 (P.edgeVec j) (P.verts (P.nextIdx m) - P.verts j) := by
        simp only [p₀, edgeVec_eq_sub, det2_eq_coords, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply,
          smul_eq_mul]; ring
      rw [hlin]
      have hle1 : 0 ≤ det2 (P.edgeVec j) (P.verts m - P.verts j) := P.leftOfEdge j m
      have hle2 : 0 ≤ det2 (P.edgeVec j) (P.verts (P.nextIdx m) - P.verts j) :=
        P.leftOfEdge j (P.nextIdx m)
      by_cases hm_next : m.val = (j.val + 1) % (2 * P.halfSides)
      · have hnm_ne_j : P.nextIdx m ≠ j := by
          intro h; have := congrArg Fin.val h
          simp only [nextIdx_eq] at this
          have hk := P.hk; have hj := j.isLt; have hm := m.isLt
          have hstep : (m.val + 1) % (2 * P.halfSides) = (j.val + 2) % (2 * P.halfSides) := by
            rw [hm_next, Nat.mod_add_mod]
          rw [hstep] at this
          by_cases hlt : j.val + 2 < 2 * P.halfSides
          · rw [Nat.mod_eq_of_lt hlt] at this; omega
          · rw [show j.val + 2 = (j.val + 2 - 2 * P.halfSides) + 2 * P.halfSides by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this; omega
        have hnm_ne_nj : (P.nextIdx m).val ≠ (j.val + 1) % (2 * P.halfSides) := by
          rw [← hm_next]
          intro h
          have hk := P.hk; have hm := m.isLt
          simp only [nextIdx_eq] at h
          by_cases hlt : m.val + 1 < 2 * P.halfSides
          · rw [Nat.mod_eq_of_lt hlt] at h; omega
          · rw [show m.val + 1 = 2 * P.halfSides by omega, Nat.mod_self] at h; omega
        have hgt2 : 0 < det2 (P.edgeVec j) (P.verts (P.nextIdx m) - P.verts j) :=
          P.strictLeftOfEdge j (P.nextIdx m) hnm_ne_j hnm_ne_nj
        nlinarith
      · have hgt1 : 0 < det2 (P.edgeVec j) (P.verts m - P.verts j) :=
          P.strictLeftOfEdge j m hjm.symm hm_next
        nlinarith
    let J : Finset (Fin (2 * P.halfSides)) := Finset.univ.filter (· ≠ m)
    have hJne : J.Nonempty := ⟨P.nextIdx m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      intro h; have := congrArg Fin.val h; simp only [nextIdx_eq] at this
      have hk := P.hk; have hm := m.isLt
      by_cases hlt : m.val + 1 < 2 * P.halfSides
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · rw [show m.val + 1 = 2 * P.halfSides by omega, Nat.mod_self] at this; omega⟩⟩
    let Sδ : Finset ℝ := J.image fun j =>
      det2 (P.edgeVec j) (p₀ - P.verts j) / (4 * (‖P.edgeVec j‖ + 1) * (P.edgeLen m + 1))
    let r : ℝ := Sδ.min' (hJne.image _)
    have hr_pos : 0 < r := by
      rcases Finset.mem_image.mp (Finset.min'_mem Sδ (hJne.image _)) with ⟨j, hj, hjEq⟩
      dsimp only [r]; rw [← hjEq]
      exact div_pos (hpos_j j (Finset.mem_filter.mp hj).2) (by
        have := P.edgeLen_pos m; positivity)
    refine ⟨r, hr_pos, fun b s hb hbb hs => ?_⟩
    rcases hb with ⟨q, hq, rfl⟩
    have hdir_eq : embedXZ (P.verts (P.nextIdx m)) - embedXZ (P.verts m) = embL (P.edgeVec m) :=
      (embL.map_sub _ _).symm
    change embedXZ q + s • (embedXZ (P.verts (P.nextIdx m)) - embedXZ (P.verts m)) ∈ P.body3D
    rw [hdir_eq]
    have hsum_eq : embedXZ q + s • embL (P.edgeVec m) = embedXZ (q + s • P.edgeVec m) := by
      change embL q + s • embL (P.edgeVec m) = embL (q + s • P.edgeVec m)
      rw [map_add, map_smul]
    rw [hsum_eq]
    refine ⟨q + s • P.edgeVec m, ?_, rfl⟩
    rw [P.body2D_eq_halfPlanes]
    intro j
    by_cases hjm : j = m
    · rw [hjm]
      have hcalc : det2 (P.edgeVec m) (q + s • P.edgeVec m - P.verts m) =
          det2 (P.edgeVec m) (q - P.verts m) := by
        simp only [det2_eq_coords, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      rw [hcalc]
      exact (P.body2D_eq_halfPlanes ▸ hq) m
    · have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm⟩
      have hr_le : r ≤ det2 (P.edgeVec j) (p₀ - P.verts j) /
          (4 * (‖P.edgeVec j‖ + 1) * (P.edgeLen m + 1)) :=
        Finset.min'_le Sδ _ (Finset.mem_image_of_mem _ hjJ)
      have hdist2 : ‖q + s • P.edgeVec m - p₀‖ < r * (P.edgeLen m + 1) := by
        have hqp : ‖q - p₀‖ < r := by rw [← hnorm_emb]; exact hbb
        calc ‖q + s • P.edgeVec m - p₀‖ = ‖(q - p₀) + s • P.edgeVec m‖ := by congr 1; abel
          _ ≤ ‖q - p₀‖ + ‖s • P.edgeVec m‖ := norm_add_le _ _
          _ = ‖q - p₀‖ + |s| * P.edgeLen m := by rw [norm_smul, Real.norm_eq_abs]; rfl
          _ < r + r * P.edgeLen m := by nlinarith [P.edgeLen_pos m]
          _ = r * (P.edgeLen m + 1) := by ring
      have hdet_diff : |det2 (P.edgeVec j) (q + s • P.edgeVec m - p₀)| ≤
          2 * ‖P.edgeVec j‖ * ‖q + s • P.edgeVec m - p₀‖ := by
        set u := P.edgeVec j; set w := q + s • P.edgeVec m - p₀
        have hu0 : |u 0| ≤ ‖u‖ := PiLp.norm_apply_le u 0
        have hu1 : |u 1| ≤ ‖u‖ := PiLp.norm_apply_le u 1
        have hw0 : |w 0| ≤ ‖w‖ := PiLp.norm_apply_le w 0
        have hw1 : |w 1| ≤ ‖w‖ := PiLp.norm_apply_le w 1
        calc |det2 u w| = |u 0 * w 1 - u 1 * w 0| := rfl
          _ ≤ |u 0| * |w 1| + |u 1| * |w 0| := by rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
          _ ≤ ‖u‖ * ‖w‖ + ‖u‖ * ‖w‖ := add_le_add
              (mul_le_mul hu0 hw1 (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hu1 hw0 (abs_nonneg _) (norm_nonneg _))
          _ = 2 * ‖u‖ * ‖w‖ := by ring
      rw [show det2 (P.edgeVec j) (q + s • P.edgeVec m - P.verts j) =
          det2 (P.edgeVec j) (p₀ - P.verts j) + det2 (P.edgeVec j) (q + s • P.edgeVec m - p₀) by
          simp only [det2_eq_coords, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul]; ring]
      have hden_pos : 0 < 4 * (‖P.edgeVec j‖ + 1) * (P.edgeLen m + 1) := by
        have := P.edgeLen_pos m; positivity
      have hmul_le : r * (4 * (‖P.edgeVec j‖ + 1) * (P.edgeLen m + 1)) ≤
          det2 (P.edgeVec j) (p₀ - P.verts j) := by
        have h1 := mul_le_mul_of_nonneg_right hr_le hden_pos.le
        rwa [div_mul_cancel₀ _ hden_pos.ne'] at h1
      have hbound : 2 * ‖P.edgeVec j‖ * ‖q + s • P.edgeVec m - p₀‖ ≤
          det2 (P.edgeVec j) (p₀ - P.verts j) := by
        have hle1 : 2 * ‖P.edgeVec j‖ * ‖q + s • P.edgeVec m - p₀‖ ≤
            2 * (‖P.edgeVec j‖ + 1) * (r * (P.edgeLen m + 1)) := by
          nlinarith [norm_nonneg (P.edgeVec j), norm_nonneg (q + s • P.edgeVec m - p₀)]
        nlinarith [P.edgeLen_pos m]
      linarith [(abs_le.mp (hdet_diff.trans hbound)).1]

theorem toRobot_body (P : FullyParallelPolygon) : P.toRobot.body = P.body3D := by rfl
theorem toRobot_faces (P : FullyParallelPolygon) : P.toRobot.faces = {P.robotFace} := by rfl

theorem mem_toRobot_vertices (P : FullyParallelPolygon) (x : Point3) :
    x ∈ P.toRobot.vertices ↔ ∃ i : Fin (2 * P.halfSides), embedXZ (P.verts i) = x := by
  classical
  simp [toRobot]

theorem mem_toRobot_edges (P : FullyParallelPolygon) (e : RobotEdge) :
    e ∈ P.toRobot.edges ↔ ∃ i : Fin (2 * P.halfSides), P.robotEdge i = e := by
  classical
  simp [toRobot]

/-- Canonical unit square `[0, 1] × {0} × [0, 1]` as a `FullyParallelPolygon` (`k = 2`). -/
@[expose] noncomputable def unitSquarePolygon : FullyParallelPolygon where
  halfSides := 2
  hk := le_rfl
  verts := ![mkPoint2 0 0, mkPoint2 1 0, mkPoint2 1 1, mkPoint2 0 1]
  strictConvex := fun i => by fin_cases i <;> simp [det2_eq_coords]
  leftOfEdge := fun i j => by fin_cases i <;> fin_cases j <;> simp [det2_eq_coords]
  strictLeftOfEdge := fun i j hji hjni => by
    fin_cases i <;> fin_cases j <;>
      (try exact absurd rfl hji) <;> (try exact absurd rfl hjni) <;> simp [det2_eq_coords]
  oppositeParallel := fun i =>
    ⟨1, zero_lt_one, by fin_cases i <;> (apply point2_ext <;> simp)⟩

theorem unitSquarePolygon_verts_eq (i : Fin (2 * unitSquarePolygon.halfSides)) :
    unitSquarePolygon.verts i =
      ![mkPoint2 0 0, mkPoint2 1 0, mkPoint2 1 1, mkPoint2 0 1] i := rfl

theorem unitSquarePolygon_body3D : unitSquarePolygon.body3D = unitSquareBody := by
  ext p
  simp only [body3D_eq_image, body2D_eq_halfPlanes, mem_unitSquareBody_iff, mem_image,
    mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h0 := hq ⟨0, by decide⟩; have h1 := hq ⟨1, by decide⟩
    have h2 := hq ⟨2, by decide⟩; have h3 := hq ⟨3, by decide⟩
    simp [edgeVec_eq_sub, nextIdx_eq, unitSquarePolygon, det2_eq_coords] at h0 h1 h2 h3
    simp only [embedXZ_apply_zero, embedXZ_apply_one, embedXZ_apply_two]
    exact ⟨⟨by linarith, by linarith⟩, trivial, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hx0, hx1⟩, hy, ⟨hz0, hz1⟩⟩
    refine ⟨mkPoint2 (p 0) (p 2), fun i => ?_,
      point3_ext (by simp) (by simpa using hy.symm) (by simp)⟩
    fin_cases i <;> simp [edgeVec_eq_sub, nextIdx_eq, unitSquarePolygon,
      det2_eq_coords] <;> linarith

/-- The canonical unit square robot `ConvexPolyhedralRobot`. -/
@[expose] noncomputable def unitSquareRobot : ConvexPolyhedralRobot := unitSquarePolygon.toRobot

theorem unitSquareRobot_eq_toRobot : unitSquareRobot = unitSquarePolygon.toRobot := rfl
theorem unitSquarePolygon_halfSides : unitSquarePolygon.halfSides = 2 := rfl

theorem unitSquarePolygon_edgeLen (i : Fin (2 * unitSquarePolygon.halfSides)) :
    unitSquarePolygon.edgeLen i = 1 := by
  have hsq : unitSquarePolygon.edgeLen i ^ 2 = 1 := by
    rw [edgeLen_eq_norm, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    fin_cases i <;> simp [edgeVec_eq_sub, nextIdx_eq, unitSquarePolygon, Fin.sum_univ_two]
  nlinarith [unitSquarePolygon.edgeLen_pos i]

/-- Every edge of `unitSquareRobot` is parallel to either `e0` or `e2`; hence no triple of
contacts of `unitSquareRobot` can involve three mutually non-parallel edges! -/
theorem unitSquareRobot_not_three_nonparallel_edges {scene : ObstacleScene}
    (O₁ O₂ O₃ : GenericContactSpec unitSquareRobot scene) :
    ¬ InvolvesThreeNonparallelEdges O₁ O₂ O₃ := by
  intro h
  rcases involvesThreeNonparallelEdges_iff.mp h with
    ⟨e₁, he₁, _, _, e₂, he₂, _, _, e₃, he₃, _, _, _, _, _, h12, h13, h23⟩
  have hdir : ∀ e ∈ unitSquareRobot.edges,
      (e.dir 1 = 0 ∧ e.dir 2 = 0) ∨ (e.dir 0 = 0 ∧ e.dir 1 = 0) := by
    intro e he
    simp only [unitSquareRobot, toRobot, Finset.mem_image] at he
    rcases he with ⟨i, _, rfl⟩
    fin_cases i
    · left; constructor <;> simp [RobotEdge.dir_eq_sub, robotEdge, unitSquarePolygon, nextIdx_eq]
    · right; constructor <;> simp [RobotEdge.dir_eq_sub, robotEdge, unitSquarePolygon, nextIdx_eq]
    · left; constructor <;> simp [RobotEdge.dir_eq_sub, robotEdge, unitSquarePolygon, nextIdx_eq]
    · right; constructor <;> simp [RobotEdge.dir_eq_sub, robotEdge, unitSquarePolygon, nextIdx_eq]
  have hparX : ∀ a b : Point3, (a 1 = 0 ∧ a 2 = 0) → (b 1 = 0 ∧ b 2 = 0) → AreParallel3 a b :=
    fun a b ha hb => point3_ext (by simp [ha.1, ha.2]) (by simp [ha.2, hb.2]) (by simp [ha.1, hb.1])
  have hparZ : ∀ a b : Point3, (a 0 = 0 ∧ a 1 = 0) → (b 0 = 0 ∧ b 1 = 0) → AreParallel3 a b :=
    fun a b ha hb => point3_ext (by simp [ha.2, hb.2]) (by simp [ha.1, hb.1]) (by simp [ha.1, ha.2])
  rcases hdir e₁ he₁ with h1 | h1 <;> rcases hdir e₂ he₂ with h2 | h2 <;>
    rcases hdir e₃ he₃ with h3 | h3 <;>
    first
      | exact h12 (hparX _ _ h1 h2) | exact h13 (hparX _ _ h1 h3) | exact h23 (hparX _ _ h2 h3)
      | exact h12 (hparZ _ _ h1 h2) | exact h13 (hparZ _ _ h1 h3) | exact h23 (hparZ _ _ h2 h3)

end FullyParallelPolygon

end Papers.arxiv_2510_22386
