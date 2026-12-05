module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumaiya Malik, Reyan Ahmed, Md. Manzurul
   Hasan, "Online Facility Assignments on Polygons", arXiv:2504.04556,
   https://arxiv.org/abs/2504.04556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Geometry.Polygon.Basic
public import Papers.arxiv_2504_04556.Defs

import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.LinearAlgebra.AffineSpace.MidpointZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_04556.Triangle

/-!
# Online Facility Assignment on a Regular `N`-Sided Polygon (Section 5)

This module formalizes Section 5 (*Facility assignment on N-Side Polygon*, `main.tex:512-592`) of
*Online Facility Assignments on Polygons* (`arXiv:2504.04556`).

## Main definitions

- `Papers.arxiv_2504_04556.regularPolygonRadius`: circumradius `d / (2 * sin (π / n))` of a
  regular `n`-gon of side length `d`.
- `Papers.arxiv_2504_04556.regularPolygon`: canonical regular `n`-gon of side length `d` in
  `EuclideanSpace ℝ (Fin 2)` as a `Polygon (EuclideanSpace ℝ (Fin 2)) n`.
- `Papers.arxiv_2504_04556.regularPolygonInstance`: Euclidean unit-capacity OFA instance on
  `(regularPolygon n d).boundary ℝ`.
- `Papers.arxiv_2504_04556.regularPolygonPerimeterInstance`: intrinsic perimeter-metric
  unit-capacity OFA instance on `AddCircle (n * d)`.

## Main results

- `Papers.arxiv_2504_04556.cyclic_lower_bound_of_midpoint`: shared `2n - 1` lower-bound
  construction for any `n`-facility cyclic metric space with side length `d`.
- `Papers.arxiv_2504_04556.lemma3_polygon_opt_lower_bound_false` and
  `Papers.arxiv_2504_04556.lemma3_polygon_opt_lower_bound_false_strict_interior`: formal
  disproofs of Lemma 3 (`main.tex:526-532`).
- `Papers.arxiv_2504_04556.theorem4_literal_scale_dependent_bound_false`: formal refutation of
  the literal scale-dependent typo `2d + n - 1` in Theorem 4 (`main.tex:544`), paired with
  `Papers.arxiv_2504_04556.regularPolygon_scale_invariant`.
- `Papers.arxiv_2504_04556.theorem4_polygon_lower_bound`,
  `Papers.arxiv_2504_04556.theorem4_polygon_lower_bound_strict`, and
  `Papers.arxiv_2504_04556.theorem4_polygon_perimeter_lower_bound`: repaired Theorem 4
  (`main.tex:541-585`), proving the competitive ratio lower bound `2n - 1` for every `n ≥ 3` and
  side length `d > 0` (both exact and tie-breaking-independent).
-/

public section

namespace Papers.arxiv_2504_04556

/-! ### Regular `n`-Gon Geometric Carrier and Distance Formulas -/

/-- Circumradius `d / (2 * sin (π / n))` of a regular `n`-sided polygon of side length `d`. -/
noncomputable def regularPolygonRadius (n : ℕ) (d : ℝ) : ℝ :=
  d / (2 * Real.sin (Real.pi / n))

/-- Canonical regular `n`-sided polygon of side length `d` in `ℝ²`, with vertices at angles
`2 * π * k / n` on the circle of radius `regularPolygonRadius n d`. -/
noncomputable def regularPolygon (n : ℕ) (d : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) n where
  vertices := fun k ↦
    let R := regularPolygonRadius n d
    let θ := 2 * Real.pi * (k.1 : ℝ) / (n : ℝ)
    !₂[R * Real.cos θ, R * Real.sin θ]

/-- Euclidean unit-capacity OFA instance on the vertices and boundary of a regular `n`-gon of
side length `d`. -/
noncomputable def regularPolygonInstance (n : ℕ) (d : ℝ) :
    FacilityInstance (EuclideanSpace ℝ (Fin 2)) n where
  pos := (regularPolygon n d).vertices
  cap := fun _ ↦ 1
  domain := (regularPolygon n d).boundary ℝ

/-- Intrinsic perimeter-metric unit-capacity OFA instance on `AddCircle (n * d)` with `n` equally
spaced facilities at arc spacing `d`. -/
noncomputable def regularPolygonPerimeterInstance (n : ℕ) (d : ℝ) :
    FacilityInstance (AddCircle ((n : ℝ) * d)) n where
  pos := fun k ↦ (((k.1 : ℝ) * d : ℝ) : AddCircle ((n : ℝ) * d))
  cap := fun _ ↦ 1
  domain := Set.univ

private lemma dist_euclid2_sq' (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [PiLp.sub_apply]

private lemma val_finRotate {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (finRotate n i).1 = if i.1 + 1 = n then 0 else i.1 + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [coe_finRotate]
  by_cases h : i = Fin.last m
  · subst h; simp
  · have hne : i.1 ≠ m := fun h' ↦ h (Fin.ext h')
    simp [h, hne]

/-- For `n ≥ 3`, `0 < sin (π / n)`. -/
theorem sin_pi_div_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.sin (Real.pi / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  apply Real.sin_pos_of_pos_of_lt_pi (div_pos hpi hn_pos)
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  exact (div_lt_iff₀ hn_pos).mpr (by nlinarith)

/-- For `n ≥ 3` and `d > 0`, the circumradius `regularPolygonRadius n d` is positive. -/
theorem regularPolygonRadius_pos {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : 0 < d) :
    0 < regularPolygonRadius n d := by
  unfold regularPolygonRadius
  have hs := sin_pi_div_pos hn
  positivity

/-- Exact chord-length formula between any two vertices `i, j` of `regularPolygon n d`. -/
theorem regularPolygon_dist_vertices {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : 0 < d) (i j : Fin n) :
    dist ((regularPolygon n d).vertices i) ((regularPolygon n d).vertices j) =
      2 * regularPolygonRadius n d *
        |Real.sin (Real.pi * ((i.1 : ℝ) - (j.1 : ℝ)) / (n : ℝ))| := by
  let R := regularPolygonRadius n d
  have hR : 0 < R := regularPolygonRadius_pos hn hd
  let θi := 2 * Real.pi * (i.1 : ℝ) / (n : ℝ)
  let θj := 2 * Real.pi * (j.1 : ℝ) / (n : ℝ)
  let α := Real.pi * ((i.1 : ℝ) - (j.1 : ℝ)) / (n : ℝ)
  have h2α : θi - θj = 2 * α := by
    simp only [θi, θj, α]; ring
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_euclid2_sq']
  have htrig :
      (R * Real.cos θi - R * Real.cos θj) ^ 2 + (R * Real.sin θi - R * Real.sin θj) ^ 2 =
        (2 * R * |Real.sin α|) ^ 2 := by
    have hcs_i := Real.cos_sq_add_sin_sq θi
    have hcs_j := Real.cos_sq_add_sin_sq θj
    have hsub : Real.cos (θi - θj) = Real.cos θi * Real.cos θj + Real.sin θi * Real.sin θj :=
      Real.cos_sub θi θj
    have hcs_α := Real.cos_sq_add_sin_sq α
    have h2 : Real.cos (2 * α) = Real.cos α ^ 2 - Real.sin α ^ 2 := Real.cos_two_mul' α
    rw [h2α] at hsub
    rw [mul_pow, mul_pow, sq_abs]
    nlinarith
  simpa [regularPolygon, R, θi, θj, α] using htrig

/-- Exact chord length in terms of cyclic vertex step
`k = min (Nat.dist i j) (n - Nat.dist i j)`. -/
theorem regularPolygon_dist_eq_sin_min {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : 0 < d) (i j : Fin n) :
    let m := Nat.dist i.1 j.1
    let k := min m (n - m)
    dist ((regularPolygon n d).vertices i) ((regularPolygon n d).vertices j) =
      2 * regularPolygonRadius n d * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by
  intro m k
  rw [regularPolygon_dist_vertices hn hd i j]
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm_lt : m < n := by
    simp only [m, Nat.dist]
    have hi := i.2; have hj := j.2; omega
  have habs_m : |(i.1 : ℝ) - (j.1 : ℝ)| = (m : ℝ) := by
    simp only [m, Nat.dist]
    rcases le_total i.1 j.1 with hij | hji
    · have hsub : i.1 - j.1 = 0 := Nat.sub_eq_zero_of_le hij
      rw [hsub, zero_add, abs_of_nonpos (by
        have : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hij
        linarith)]
      rw [Nat.cast_sub hij]; ring
    · have hsub : j.1 - i.1 = 0 := Nat.sub_eq_zero_of_le hji
      rw [hsub, add_zero, abs_of_nonneg (by
        have : (j.1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hji
        linarith)]
      rw [Nat.cast_sub hji]
  have hsin_abs :
      |Real.sin (Real.pi * ((i.1 : ℝ) - (j.1 : ℝ)) / (n : ℝ))| =
        Real.sin (Real.pi * (m : ℝ) / (n : ℝ)) := by
    have hm0 : 0 ≤ Real.pi * (m : ℝ) / (n : ℝ) := by positivity
    have hmpi : Real.pi * (m : ℝ) / (n : ℝ) ≤ Real.pi := by
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_lt.le
      rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (m : ℝ) / (n : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hm0 hmpi
    rcases le_total (j.1 : ℝ) (i.1 : ℝ) with hji | hij
    · have hEq : (i.1 : ℝ) - (j.1 : ℝ) = (m : ℝ) := by
        rw [← habs_m, abs_of_nonneg (sub_nonneg.mpr hji)]
      rw [hEq, abs_of_nonneg hsin_nonneg]
    · have hEq : (i.1 : ℝ) - (j.1 : ℝ) = -(m : ℝ) := by
        have := habs_m; rw [abs_of_nonpos (sub_nonpos.mpr hij)] at this; linarith
      rw [hEq, show Real.pi * -(m : ℝ) / (n : ℝ) = -(Real.pi * (m : ℝ) / (n : ℝ)) by ring,
        Real.sin_neg, abs_neg, abs_of_nonneg hsin_nonneg]
  rw [hsin_abs]
  by_cases hhalf : m ≤ n - m
  · have hk : k = m := min_eq_left hhalf
    rw [hk]
  · have hk : k = n - m := min_eq_right (le_of_not_ge hhalf)
    rw [hk, Nat.cast_sub hm_lt.le]
    have hangle : Real.pi * ((n : ℝ) - (m : ℝ)) / (n : ℝ) =
        Real.pi - Real.pi * (m : ℝ) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hangle, Real.sin_pi_sub]

/-- Any two adjacent vertices of `regularPolygon n d` (`Nat.dist i j = 1` or `n - 1`) are at
distance `d`. -/
theorem regularPolygon_dist_adjacent {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : 0 < d) {i j : Fin n}
    (hadj : Nat.dist i.1 j.1 = 1 ∨ Nat.dist i.1 j.1 = n - 1) :
    dist ((regularPolygon n d).vertices i) ((regularPolygon n d).vertices j) = d := by
  rw [regularPolygon_dist_eq_sin_min hn hd i j]
  have hk : min (Nat.dist i.1 j.1) (n - Nat.dist i.1 j.1) = 1 := by omega
  rw [hk, Nat.cast_one, mul_one]
  unfold regularPolygonRadius
  have hs : Real.sin (Real.pi / (n : ℝ)) ≠ 0 := (sin_pi_div_pos hn).ne'
  field_simp [hs]

/-- Every pair of distinct vertices of `regularPolygon n d` has distance at least `d`. -/
theorem regularPolygon_dist_ge_side {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : 0 < d) {i j : Fin n}
    (hne : i ≠ j) :
    d ≤ dist ((regularPolygon n d).vertices i) ((regularPolygon n d).vertices j) := by
  rw [regularPolygon_dist_eq_sin_min hn hd i j]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : 0 < Nat.dist i.1 j.1 := by
    simp only [Nat.dist]
    have hne' : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    omega
  have hm_lt : Nat.dist i.1 j.1 < n := by
    simp only [Nat.dist]; have hi := i.2; have hj := j.2; omega
  let k := min (Nat.dist i.1 j.1) (n - Nat.dist i.1 j.1)
  have hk1 : 1 ≤ k := by omega
  have h2k : 2 * k ≤ n := by omega
  have hpi_le : Real.pi / (n : ℝ) ≤ Real.pi * (k : ℝ) / (n : ℝ) := by
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rw [div_le_div_iff_of_pos_right hn_pos]
    nlinarith [Real.pi_pos]
  have hpi_half : Real.pi * (k : ℝ) / (n : ℝ) ≤ Real.pi / 2 := by
    have h2k' : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hsin_le : Real.sin (Real.pi / (n : ℝ)) ≤ Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [div_pos Real.pi_pos hn_pos], le_trans hpi_le hpi_half⟩
      ⟨by linarith [div_pos Real.pi_pos hn_pos], hpi_half⟩ hpi_le
  have hR : 0 < regularPolygonRadius n d := regularPolygonRadius_pos hn hd
  have hside : d = 2 * regularPolygonRadius n d * Real.sin (Real.pi / (n : ℝ)) := by
    unfold regularPolygonRadius
    have hs : Real.sin (Real.pi / (n : ℝ)) ≠ 0 := (sin_pi_div_pos hn).ne'
    field_simp [hs]
  calc d = 2 * regularPolygonRadius n d * Real.sin (Real.pi / (n : ℝ)) := hside
    _ ≤ 2 * regularPolygonRadius n d * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsin_le (by positivity)

/-- Every pair of non-adjacent distinct vertices of `regularPolygon n d` has distance strictly
greater than `d`. -/
theorem regularPolygon_dist_gt_side {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : 0 < d) {i j : Fin n}
    (h1 : 2 ≤ Nat.dist i.1 j.1) (h2 : Nat.dist i.1 j.1 ≤ n - 2) :
    d < dist ((regularPolygon n d).vertices i) ((regularPolygon n d).vertices j) := by
  rw [regularPolygon_dist_eq_sin_min hn hd i j]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let k := min (Nat.dist i.1 j.1) (n - Nat.dist i.1 j.1)
  have hk2 : 2 ≤ k := by omega
  have h2k : 2 * k ≤ n := by omega
  have hpi_lt : Real.pi / (n : ℝ) < Real.pi * (k : ℝ) / (n : ℝ) := by
    have hk2' : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    rw [div_lt_div_iff_of_pos_right hn_pos]
    nlinarith [Real.pi_pos]
  have hpi_half : Real.pi * (k : ℝ) / (n : ℝ) ≤ Real.pi / 2 := by
    have h2k' : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hsin_lt : Real.sin (Real.pi / (n : ℝ)) < Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) :=
    Real.strictMonoOn_sin
      ⟨by linarith [div_pos Real.pi_pos hn_pos], le_trans hpi_lt.le hpi_half⟩
      ⟨by linarith [div_pos Real.pi_pos hn_pos], hpi_half⟩ hpi_lt
  have hR : 0 < regularPolygonRadius n d := regularPolygonRadius_pos hn hd
  have hside : d = 2 * regularPolygonRadius n d * Real.sin (Real.pi / (n : ℝ)) := by
    unfold regularPolygonRadius
    have hs : Real.sin (Real.pi / (n : ℝ)) ≠ 0 := (sin_pi_div_pos hn).ne'
    field_simp [hs]
  calc d = 2 * regularPolygonRadius n d * Real.sin (Real.pi / (n : ℝ)) := hside
    _ < 2 * regularPolygonRadius n d * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) :=
        mul_lt_mul_of_pos_left hsin_lt (by positivity)

/-- Distance from the closing-edge midpoint `M = midpoint ℝ (v_{n-1}) (v_0)` to every vertex of
`regularPolygon n d`: exact `d / 2` to `v_0` and `v_{n-1}`, and strictly `> d / 2` to all
other vertices. -/
theorem regularPolygon_midpoint_dist {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : 0 < d) :
    let poly := regularPolygon n d
    let lastV : Fin n := ⟨n - 1, by omega⟩
    let zeroV : Fin n := ⟨0, by omega⟩
    let M := midpoint ℝ (poly lastV) (poly zeroV)
    dist M (poly zeroV) = d / 2 ∧
    dist M (poly lastV) = d / 2 ∧
    ∀ j : Fin n, j ≠ zeroV → j ≠ lastV → d / 2 < dist M (poly j) := by
  intro poly lastV zeroV M
  have hdist0 : dist (poly lastV) (poly zeroV) = d := by
    apply regularPolygon_dist_adjacent hn hd
    right
    simp only [lastV, zeroV, Nat.dist]
    omega
  have hM0 : dist M (poly zeroV) = d / 2 := by
    rw [dist_midpoint_right, hdist0, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hMlast : dist M (poly lastV) = d / 2 := by
    rw [dist_midpoint_left, hdist0, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  refine ⟨hM0, hMlast, fun j hj0 hjlast ↦ ?_⟩
  let R := regularPolygonRadius n d
  have hR : 0 < R := regularPolygonRadius_pos hn hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let φ : ℝ := Real.pi / (n : ℝ)
  have hφ_pos : 0 < φ := div_pos Real.pi_pos hn_pos
  have hφ_lt_half : φ < Real.pi / 2 := by
    have h2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
    rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hcosφ_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ_lt_half⟩
  -- Express `M` coordinates as `(R * cos φ * cos (-φ), R * cos φ * sin (-φ))`.
  have h2last : 2 * Real.pi * ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 2 * Real.pi - 2 * φ := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    simp only [φ]
    field_simp [hn_pos.ne']
  have hMx : M 0 = R * Real.cos φ ^ 2 := by
    have hcos2 : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := Real.cos_two_mul φ
    simp only [M, midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      poly, regularPolygon, lastV, zeroV, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one,
      Matrix.cons_val_zero]
    rw [h2last, Real.cos_two_pi_sub, hcos2]
    dsimp only [R]
    ring
  have hMy : M 1 = -(R * Real.sin φ * Real.cos φ) := by
    have hsin2 : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := Real.sin_two_mul φ
    simp only [M, midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      poly, regularPolygon, lastV, zeroV, Nat.cast_zero, mul_zero, zero_div, Real.sin_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h2last, Real.sin_two_pi_sub, hsin2]
    dsimp only [R]
    ring
  -- Compute `dist M (poly j) ^ 2` via angle `ψ = (2 * j + 1) * φ`.
  let θj : ℝ := 2 * Real.pi * (j.1 : ℝ) / (n : ℝ)
  let ψ : ℝ := θj + φ
  have hcos_lt : Real.cos ψ < Real.cos φ := by
    have hj_ge : 1 ≤ j.1 := by
      have : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h); omega
    have hj_le : j.1 ≤ n - 2 := by
      have : j.1 ≠ n - 1 := fun h ↦ hjlast (Fin.ext h); have := j.2; omega
    have hψ_eq : ψ = ((2 * (j.1 : ℝ) + 1) * Real.pi) / (n : ℝ) := by
      simp only [ψ, θj, φ]; ring
    have hψ_ge : 3 * φ ≤ ψ := by
      have : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hj_ge
      have h1 : ψ = (2 * (j.1 : ℝ) + 1) * φ := by simp only [ψ, θj, φ]; ring
      rw [h1]
      nlinarith [hφ_pos]
    have hψ_le : ψ ≤ 2 * Real.pi - 3 * φ := by
      have : (j.1 : ℝ) ≤ (n : ℝ) - 2 := by
        have h' : (j.1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hj_le
        rwa [Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_ofNat] at h'
      rw [hψ_eq]; simp only [φ]
      have h1 : 2 * Real.pi - 3 * (Real.pi / (n : ℝ)) =
          ((2 * (n : ℝ) - 3) * Real.pi) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [h1, div_le_div_iff_of_pos_right hn_pos]
      nlinarith [Real.pi_pos]
    by_cases hpi : ψ ≤ Real.pi
    · exact Real.strictAntiOn_cos ⟨hφ_pos.le, by linarith⟩ ⟨by linarith, hpi⟩ (by linarith)
    · push Not at hpi
      rw [← Real.cos_two_pi_sub ψ]
      exact Real.strictAntiOn_cos ⟨hφ_pos.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hsq : (d / 2) ^ 2 < dist M (poly j) ^ 2 := by
    have hd2 : d / 2 = R * Real.sin φ := by
      simp only [R, regularPolygonRadius, φ]
      have hs : Real.sin (Real.pi / (n : ℝ)) ≠ 0 := (sin_pi_div_pos hn).ne'
      field_simp [hs]
    rw [dist_euclid2_sq', hMx, hMy, hd2]
    have hpy0 : (poly j) 0 = R * Real.cos θj := by
      simp [poly, regularPolygon, R, θj]
    have hpy1 : (poly j) 1 = R * Real.sin θj := by
      simp [poly, regularPolygon, R, θj]
    rw [hpy0, hpy1]
    have hcs_φ := Real.cos_sq_add_sin_sq φ
    have hcs_θ := Real.cos_sq_add_sin_sq θj
    have hcos_add : Real.cos ψ = Real.cos θj * Real.cos φ - Real.sin θj * Real.sin φ :=
      Real.cos_add θj φ
    have hexpand :
        (R * Real.cos φ ^ 2 - R * Real.cos θj) ^ 2 +
            (-(R * Real.sin φ * Real.cos φ) - R * Real.sin θj) ^ 2 -
            (R * Real.sin φ) ^ 2 =
          2 * R ^ 2 * Real.cos φ * (Real.cos φ - Real.cos ψ) := by
      rw [hcos_add]
      have hsub1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 - 1 = 0 := by linarith
      have hsub2 : Real.cos θj ^ 2 + Real.sin θj ^ 2 - 1 = 0 := by linarith
      calc (R * Real.cos φ ^ 2 - R * Real.cos θj) ^ 2 +
              (-(R * Real.sin φ * Real.cos φ) - R * Real.sin θj) ^ 2 -
              (R * Real.sin φ) ^ 2
          = 2 * R ^ 2 * Real.cos φ *
              (Real.cos φ - (Real.cos θj * Real.cos φ - Real.sin θj * Real.sin φ)) +
            (R ^ 2 * Real.cos φ ^ 2 - R ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2 - 1) +
            R ^ 2 * (Real.cos θj ^ 2 + Real.sin θj ^ 2 - 1) := by ring
        _ = 2 * R ^ 2 * Real.cos φ *
              (Real.cos φ - (Real.cos θj * Real.cos φ - Real.sin θj * Real.sin φ)) := by
            rw [hsub1, hsub2]; ring
    have hpos : 0 < 2 * R ^ 2 * Real.cos φ * (Real.cos φ - Real.cos ψ) := by
      have hdiff : 0 < Real.cos φ - Real.cos ψ := sub_pos.mpr hcos_lt
      positivity
    linarith
  nlinarith [dist_nonneg (x := M) (y := poly j)]

/-! ### Shared `2n - 1` Lower Bound Construction for Cyclic `n`-Facility Configurations -/

/-- Shared lower-bound theorem for any unit-capacity `n`-facility metric configuration (`n ≥ 3`)
with adjacent spacing `d > 0`, minimum pairwise distance `≥ d`, and a closing-edge midpoint `mid`
at distance `d / 2` from facilities `0` and `n - 1` (and `≥ d / 2` from all others): the greedy
algorithm incurs exact competitive ratio `2 * n - 1`. -/
theorem cyclic_lower_bound_of_midpoint {M : Type*} [PseudoMetricSpace M] {n : ℕ} (hn : 3 ≤ n)
    {inst : FacilityInstance M n} {d : ℝ} (hd : 0 < d)
    (hcap : ∀ f : Fin n, inst.cap f = 1)
    (hpos_dom : ∀ f : Fin n, inst.pos f ∈ inst.domain)
    (hadj : ∀ k : Fin n, ∀ hk : k.1 + 1 < n,
      dist (inst.pos k) (inst.pos ⟨k.1 + 1, hk⟩) = d)
    (hge : ∀ f₁ f₂ : Fin n, f₁ ≠ f₂ → d ≤ dist (inst.pos f₁) (inst.pos f₂))
    {mid : M} (hmid_dom : mid ∈ inst.domain)
    (hmid0 : dist mid (inst.pos ⟨0, by omega⟩) = d / 2)
    (hmidLast : dist mid (inst.pos ⟨n - 1, by omega⟩) = d / 2)
    (hmidGe : ∀ f : Fin n, d / 2 ≤ dist mid (inst.pos f)) :
    ∃ (cust : Fin n → M) (g : Fin n → Fin n),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      optCost inst cust = d / 2 ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = (2 * (n : ℝ) - 1) * optCost inst cust ∧
      assignmentCost inst cust g / optCost inst cust = 2 * (n : ℝ) - 1 := by
  let zeroV : Fin n := ⟨0, by omega⟩
  let lastV : Fin n := ⟨n - 1, by omega⟩
  let cust : Fin n → M := fun i ↦
    if h0 : i.1 = 0 then mid else inst.pos ⟨i.1 - 1, by omega⟩
  let g : Fin n → Fin n := id
  let o : Fin n → Fin n := fun i ↦
    if h0 : i.1 = 0 then lastV else ⟨i.1 - 1, by omega⟩
  have htot : inst.totalCap = n := by
    rw [FacilityInstance.totalCap_eq_sum]
    simp [hcap]
  have hval : IsValidInput inst cust := by
    refine IsValidInput.mk (fun i ↦ ?_) (by rw [htot])
    simp only [cust]
    split_ifs
    · exact hmid_dom
    · exact hpos_dom _
  have hg_feas : IsFeasibleAssignment inst g :=
    (isFeasibleAssignment_iff_injective_of_cap_one hcap g).mpr Function.injective_id
  have hg : IsGreedyAssignment inst cust g := by
    refine IsGreedyAssignment.mk hg_feas (fun i f hf ↦ ?_)
    have hprev := (isAvailableBefore_iff_of_cap_one hcap g i f).mp hf
    by_cases h0 : i.1 = 0
    · have hi0 : i = zeroV := Fin.ext h0
      simp only [cust, g, id_eq, h0, ↓reduceDIte]
      rw [hi0, hmid0]
      exact hmidGe f
    · simp only [cust, g, id_eq, h0, ↓reduceDIte]
      have hne_prev : (⟨i.1 - 1, by omega⟩ : Fin n) ≠ f := by
        have hlt : (⟨i.1 - 1, by omega⟩ : Fin n) < i := by
          rw [Fin.lt_def]; dsimp; omega
        exact hprev ⟨i.1 - 1, by omega⟩ hlt
      have hi_eq : (⟨(⟨i.1 - 1, by omega⟩ : Fin n).1 + 1, by dsimp; omega⟩ : Fin n) = i := by
        ext; dsimp; omega
      have hstep : dist (inst.pos ⟨i.1 - 1, by omega⟩) (inst.pos i) = d := by
        have h := hadj ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
        rwa [hi_eq] at h
      rw [hstep]
      exact hge _ f hne_prev
  have ho_inj : Function.Injective o := by
    intro a b hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [o, ha, hb, ↓reduceDIte] at hab
      have hval := congrArg Fin.val hab
      dsimp [lastV] at hval
      omega
    · simp only [o, ha, hb, ↓reduceDIte] at hab
      have hval := congrArg Fin.val hab
      dsimp [lastV] at hval
      omega
    · simp only [o, ha, hb, ↓reduceDIte] at hab
      have hval := congrArg Fin.val hab
      dsimp at hval
      exact Fin.ext (by omega)
  have ho_feas : IsFeasibleAssignment inst o :=
    (isFeasibleAssignment_iff_injective_of_cap_one hcap o).mpr ho_inj
  have hcost_o : assignmentCost inst cust o = d / 2 := by
    rw [assignmentCost_eq_sum]
    rw [Finset.sum_eq_single zeroV]
    · simp only [cust, o, zeroV, ↓reduceDIte]
      exact hmidLast
    · intro i _ hne
      have h0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp only [cust, o, h0, ↓reduceDIte, dist_self]
    · intro hmem
      exact absurd (Finset.mem_univ zeroV) hmem
  have hopt_eq : optCost inst cust = d / 2 := by
    apply le_antisymm
    · rw [← hcost_o]; exact optCost_le ho_feas
    · apply le_optCost hval.le_totalCap
      intro o' _
      rw [assignmentCost_eq_sum]
      calc d / 2 ≤ dist (cust zeroV) (inst.pos (o' zeroV)) := by
            simp only [cust, zeroV, ↓reduceDIte]
            exact hmidGe (o' zeroV)
        _ ≤ ∑ i : Fin n, dist (cust i) (inst.pos (o' i)) :=
            Finset.single_le_sum (f := fun i : Fin n ↦ dist (cust i) (inst.pos (o' i)))
              (fun _ _ ↦ dist_nonneg) (Finset.mem_univ zeroV)
  have hcost_g : assignmentCost inst cust g = (2 * (n : ℝ) - 1) * (d / 2) := by
    rw [assignmentCost_eq_sum]
    have hpt : ∀ i : Fin n,
        dist (cust i) (inst.pos (g i)) = if i = zeroV then d / 2 else d := by
      intro i
      by_cases h0 : i = zeroV
      · subst h0
        simp only [cust, g, id_eq, zeroV, ↓reduceDIte, ↓reduceIte]
        exact hmid0
      · have h0' : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        simp only [cust, g, id_eq, h0, h0', ↓reduceDIte, ↓reduceIte]
        have hi_eq : (⟨(⟨i.1 - 1, by omega⟩ : Fin n).1 + 1, by dsimp; omega⟩ : Fin n) = i := by
          ext; dsimp; omega
        have h := hadj ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
        rwa [hi_eq] at h
    simp_rw [hpt]
    rw [Finset.sum_ite, Finset.filter_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_singleton, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun i : Fin n ↦ ¬ i = zeroV)).card = n - 1 := by
      have hEq : Finset.univ.filter (fun i : Fin n ↦ ¬ i = zeroV) =
          (Finset.univ : Finset (Fin n)).erase zeroV := by
        ext i; simp
      rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ zeroV), Finset.card_univ, Fintype.card_fin]
    rw [hcard, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    ring
  refine ⟨cust, g, hval, hg, hopt_eq, by rw [hopt_eq]; positivity, by rw [hcost_g, hopt_eq], ?_⟩
  rw [hcost_g, hopt_eq]
  have hne : d / 2 ≠ 0 := by positivity
  field_simp [hne]

/-! ### Theorem 4: Repaired `2n - 1` Lower Bound and Refutation of Literal `2d + n - 1` -/

/-- Theorem 4 (Repaired Lower Bound `2n - 1`, `main.tex:541-585`): on a regular `n`-sided polygon
(`n ≥ 3`) of side length `d > 0` with unit capacities, the greedy algorithm has competitive ratio
at least `2 * n - 1` (achieved exactly by a valid `n`-customer input sequence). -/
theorem theorem4_polygon_lower_bound {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : 0 < d) :
    let inst := regularPolygonInstance n d
    ∃ (cust : Fin n → EuclideanSpace ℝ (Fin 2)) (g : Fin n → Fin n),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      optCost inst cust = d / 2 ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = (2 * (n : ℝ) - 1) * optCost inst cust ∧
      assignmentCost inst cust g / optCost inst cust = 2 * (n : ℝ) - 1 := by
  intro inst
  let poly := regularPolygon n d
  let lastV : Fin n := ⟨n - 1, by omega⟩
  let zeroV : Fin n := ⟨0, by omega⟩
  have hmid := regularPolygon_midpoint_dist hn hd
  have hmid_mem : midpoint ℝ (poly lastV) (poly zeroV) ∈ inst.domain := by
    have h := midpoint_edge_mem_boundary poly lastV
    have hrot : finRotate n lastV = zeroV := by
      ext
      rw [val_finRotate (by omega)]
      dsimp only [lastV, zeroV]
      simp [show n - 1 + 1 = n by omega]
    simpa [inst, regularPolygonInstance, poly, hrot] using h
  refine cyclic_lower_bound_of_midpoint hn hd (fun _ ↦ rfl)
    (fun f ↦ vertex_mem_boundary poly f) ?_ (fun _ _ hne ↦ regularPolygon_dist_ge_side hn hd hne)
    hmid_mem hmid.1 hmid.2.1 ?_
  · intro k hk
    apply regularPolygon_dist_adjacent hn hd
    left
    simp only [Nat.dist]
    omega
  · intro f
    by_cases h0 : f = zeroV
    · rw [h0]; exact hmid.1.ge
    · by_cases hl : f = lastV
      · rw [hl]; exact hmid.2.1.ge
      · exact (hmid.2.2 f h0 hl).le

/-- Corollary of Theorem 4 (`main.tex:541-585`): any competitive ratio `ρ` of the greedy
algorithm on a regular `n`-gon (`n ≥ 3`, `d > 0`) satisfies `2 * n - 1 ≤ ρ`. -/
theorem theorem4_polygon_competitive_ge {n : ℕ} (hn : 3 ≤ n) {d ρ : ℝ} (hd : 0 < d)
    (hcomp : IsCompetitive (regularPolygonInstance n d) ρ) :
    2 * (n : ℝ) - 1 ≤ ρ := by
  obtain ⟨cust, g, hval, hg, _, hopt_pos, hcost, _⟩ := theorem4_polygon_lower_bound hn hd
  exact hcomp.le_of_witness hval hg hopt_pos hcost.ge

/-- Tie-breaking-independent strengthening of Theorem 4 (`main.tex:541-585`): for every `n ≥ 3`,
`d > 0`, and `ε > 0`, there exists a valid `n`-customer sequence on `(regularPolygon n d).boundary`
whose **unique** (strict) greedy assignment satisfies
`((2 * n - 1) - ε) * optCost < assignmentCost`. -/
theorem theorem4_polygon_lower_bound_strict {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) :
    let inst := regularPolygonInstance n d
    ∃ (cust : Fin n → EuclideanSpace ℝ (Fin 2)) (g : Fin n → Fin n),
      IsValidInput inst cust ∧
      IsStrictGreedyAssignment inst cust g ∧
      0 < optCost inst cust ∧
      ((2 * (n : ℝ) - 1) - ε) * optCost inst cust < assignmentCost inst cust g := by
  intro inst
  let poly := regularPolygon n d
  let zeroV : Fin n := ⟨0, by omega⟩
  let oneV : Fin n := ⟨1, by omega⟩
  let lastV : Fin n := ⟨n - 1, by omega⟩
  let M := midpoint ℝ (poly lastV) (poly zeroV)
  have hmid := regularPolygon_midpoint_dist hn hd
  -- Compute strict positive gap `gap_M` from `M` to all non-endpoint vertices.
  let nonEnd : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j ≠ zeroV ∧ j ≠ lastV)
  have hnonEnd_ne : nonEnd.Nonempty := ⟨oneV, by
    simp only [nonEnd, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by intro h; have := congrArg Fin.val h; dsimp [oneV, zeroV] at this; omega,
           by intro h; have := congrArg Fin.val h; dsimp [oneV, lastV] at this; omega⟩⟩
  obtain ⟨jMin, hjMin_mem, hjMin_le⟩ :=
    nonEnd.exists_min_image (fun j ↦ dist M (poly j)) hnonEnd_ne
  have hjMin_props : jMin ≠ zeroV ∧ jMin ≠ lastV := (Finset.mem_filter.mp hjMin_mem).2
  have hgap_pos : 0 < dist M (poly jMin) - d / 2 :=
    sub_pos.mpr (hmid.2.2 jMin hjMin_props.1 hjMin_props.2)
  -- Choose perturbation `δ > 0` small enough for strict greedy AND ratio `> 2n - 1 - ε`.
  let Rbound : ℝ := 4 * (2 * (n : ℝ) + 1)
  have hRbound_pos : 0 < Rbound := by positivity
  let δ : ℝ := min (min (d / 8) ((dist M (poly jMin) - d / 2) / 2)) (ε * d / Rbound)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_d8 : δ ≤ d / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_le_gap : δ ≤ (dist M (poly jMin) - d / 2) / 2 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_le_eps : δ ≤ ε * d / Rbound := min_le_right _ _
  have hδd_le : δ / d ≤ 1 / 8 := (div_le_iff₀ hd).mpr (by linarith)
  let t₀ : ℝ := 1 / 2 + δ / d
  let t₁ : ℝ := δ / d
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by simp only [t₀]; linarith⟩
  have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by simp only [t₁]; linarith⟩
  let p₀ : EuclideanSpace ℝ (Fin 2) := poly.edgePath ℝ lastV t₀
  let p₁ : EuclideanSpace ℝ (Fin 2) := poly.edgePath ℝ zeroV t₁
  have hp₀_mem : p₀ ∈ poly.boundary ℝ := edgePath_mem_boundary poly lastV ht₀_mem
  have hp₁_mem : p₁ ∈ poly.boundary ℝ := edgePath_mem_boundary poly zeroV ht₁_mem
  have hrot_last : finRotate n lastV = zeroV := by
    ext
    rw [val_finRotate (by omega)]
    dsimp only [lastV, zeroV]
    simp [show n - 1 + 1 = n by omega]
  have hrot_zero : finRotate n zeroV = oneV := by
    ext
    rw [val_finRotate (by omega)]
    dsimp only [zeroV, oneV]
    simp [show (0 : ℕ) + 1 ≠ n by omega]
  have hp₀_eq : p₀ = AffineMap.lineMap (poly lastV) (poly zeroV) t₀ := by
    simp [p₀, Polygon.edgePath, hrot_last]
  have hp₁_eq : p₁ = AffineMap.lineMap (poly zeroV) (poly oneV) t₁ := by
    simp [p₁, Polygon.edgePath, hrot_zero]
  have hd_last_zero : dist (poly lastV) (poly zeroV) = d := by
    apply regularPolygon_dist_adjacent hn hd
    right; simp only [lastV, zeroV, Nat.dist]; omega
  have hd_zero_one : dist (poly zeroV) (poly oneV) = d := by
    apply regularPolygon_dist_adjacent hn hd
    left; simp only [zeroV, oneV, Nat.dist]
  have hd_p₀_0 : dist p₀ (poly zeroV) = d / 2 - δ := by
    rw [hp₀_eq, dist_lineMap_right, hd_last_zero,
      Real.norm_of_nonneg (by linarith [ht₀_mem.2])]
    simp only [t₀]; field_simp [hd.ne']; ring
  have hd_p₀_last : dist p₀ (poly lastV) = d / 2 + δ := by
    rw [hp₀_eq, dist_lineMap_left, hd_last_zero, Real.norm_of_nonneg ht₀_mem.1]
    simp only [t₀]; field_simp [hd.ne']
  have hd_p₀_other : ∀ j : Fin n, j ≠ zeroV → j ≠ lastV → d / 2 - δ < dist p₀ (poly j) := by
    intro j hj0 hjl
    have hp₀M : dist p₀ M = δ := by
      have hM_eq : M = AffineMap.lineMap (poly lastV) (poly zeroV) (1 / 2 : ℝ) := by
        rw [one_div]
        exact (lineMap_inv_two (poly lastV) (poly zeroV)).symm
      rw [hp₀_eq, hM_eq, dist_lineMap_lineMap, hd_last_zero, Real.dist_eq]
      have hsub : t₀ - 1 / 2 = δ / d := by simp [t₀]
      rw [hsub, abs_of_nonneg (by positivity)]
      field_simp [hd.ne']
    have htri := dist_triangle M p₀ (poly j)
    rw [dist_comm M p₀, hp₀M] at htri
    have hmin : dist M (poly jMin) ≤ dist M (poly j) :=
      hjMin_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, hjl⟩)
    linarith
  have hd_p₁_0 : dist p₁ (poly zeroV) = δ := by
    rw [hp₁_eq, dist_lineMap_left, hd_zero_one, Real.norm_of_nonneg ht₁_mem.1]
    simp only [t₁]; field_simp [hd.ne']
  have hd_p₁_1 : dist p₁ (poly oneV) = d - δ := by
    rw [hp₁_eq, dist_lineMap_right, hd_zero_one, Real.norm_of_nonneg (by linarith [ht₁_mem.2])]
    simp only [t₁]; field_simp [hd.ne']
  -- Strict closeness of `p₁` to `poly oneV` over every `j ≥ 2` (`j = lastV` or `2 ≤ j ≤ n - 2`).
  have hd_p₁_gt : ∀ j : Fin n, j ≠ zeroV → j ≠ oneV → dist p₁ (poly oneV) < dist p₁ (poly j) := by
    intro j hj0 hj1
    by_cases hjl : j = lastV
    · subst hjl
      -- Exact y-reflection: `poly oneV` and `poly lastV` share x-coord and opposite y-coord.
      have hsq : dist p₁ (poly oneV) ^ 2 < dist p₁ (poly lastV) ^ 2 := by
        let R := regularPolygonRadius n d
        have hR : 0 < R := regularPolygonRadius_pos hn hd
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        let θ : ℝ := 2 * Real.pi / (n : ℝ)
        have hθ_pos : 0 < θ := by positivity
        have hθ_lt_pi : θ < Real.pi := by
          have h2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
          simp only [θ]; rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
        have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
        have h2last : 2 * Real.pi * ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 2 * Real.pi - θ := by
          rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
          simp only [θ]; field_simp [hn_pos.ne']
        have h1x : (poly oneV) 0 = R * Real.cos θ := by
          simp [poly, regularPolygon, oneV, R, θ]
        have h1y : (poly oneV) 1 = R * Real.sin θ := by
          simp [poly, regularPolygon, oneV, R, θ]
        have hlastx : (poly lastV) 0 = R * Real.cos θ := by
          simp only [poly, regularPolygon, lastV, R, Matrix.cons_val_zero]
          rw [h2last, Real.cos_two_pi_sub]
        have hlasty : (poly lastV) 1 = -(R * Real.sin θ) := by
          simp only [poly, regularPolygon, lastV, R, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [h2last, Real.sin_two_pi_sub]; ring
        have h0y : (poly zeroV) 1 = 0 := by
          simp [poly, regularPolygon, zeroV]
        have hp₁y : p₁ 1 = t₁ * (R * Real.sin θ) := by
          rw [hp₁_eq, AffineMap.lineMap_apply_module]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0y, h1y, mul_zero, zero_add]
        rw [dist_euclid2_sq', dist_euclid2_sq', h1x, hlastx, h1y, hlasty, hp₁y]
        have ht₁_pos : 0 < t₁ := by positivity
        have hpos : 0 < 4 * t₁ * (R * Real.sin θ) ^ 2 := by positivity
        nlinarith
      nlinarith [dist_nonneg (x := p₁) (y := poly oneV), dist_nonneg (x := p₁) (y := poly lastV)]
    · -- Non-adjacent vertex: `dist (poly zeroV) (poly j) > d`, apply triangle inequality!
      have hdist_gt : d < dist (poly zeroV) (poly j) := by
        apply regularPolygon_dist_gt_side hn hd
        · simp only [Nat.dist, zeroV]
          have h0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have h1 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
          omega
        · simp only [Nat.dist, zeroV]
          have hl : j.1 ≠ n - 1 := fun h ↦ hjl (Fin.ext h)
          have hj := j.2
          omega
      have htri := dist_triangle (poly zeroV) p₁ (poly j)
      rw [dist_comm (poly zeroV) p₁, hd_p₁_0] at htri
      linarith
  -- Construct customer sequence, strict greedy assignment `g = id`, and offline assignment `o`.
  let cust : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i.1 = 0 then p₀ else if i.1 = 1 then p₁ else poly ⟨i.1 - 1, by omega⟩
  let g : Fin n → Fin n := id
  let o : Fin n → Fin n := fun i ↦
    if i.1 = 0 then lastV else ⟨i.1 - 1, by omega⟩
  have hval : IsValidInput inst cust := by
    refine IsValidInput.mk (fun i ↦ ?_) (by simp [inst, regularPolygonInstance])
    simp only [cust]
    split_ifs
    · exact hp₀_mem
    · exact hp₁_mem
    · exact vertex_mem_boundary poly _
  have hg_feas : IsFeasibleAssignment inst g :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) g).mpr Function.injective_id
  have hsg : IsStrictGreedyAssignment inst cust g := by
    refine IsStrictGreedyAssignment.mk hg_feas (fun i f hf hne ↦ ?_)
    have hprev := (isAvailableBefore_iff_of_cap_one (fun _ ↦ rfl) g i f).mp hf
    by_cases h0 : i.1 = 0
    · have hi0 : i = zeroV := Fin.ext h0
      rw [hi0] at hne ⊢
      simp only [cust, g, id_eq, zeroV, ↓reduceIte]
      change dist p₀ (poly zeroV) < dist p₀ (poly f)
      rw [hd_p₀_0]
      by_cases hfl : f = lastV
      · rw [hfl, hd_p₀_last]; linarith
      · exact hd_p₀_other f hne hfl
    · by_cases h1 : i.1 = 1
      · have hi1 : i = oneV := Fin.ext h1
        have hf0 : f ≠ zeroV := by
          have hlt : zeroV < i := by rw [Fin.lt_def]; dsimp [zeroV]; omega
          exact (hprev zeroV hlt).symm
        rw [hi1] at hne ⊢
        simp only [cust, g, id_eq, oneV, (show (1 : ℕ) ≠ 0 by decide), ↓reduceIte]
        exact hd_p₁_gt f hf0 hne
      · -- For `i.1 ≥ 2`, `cust i = poly (i - 1)`, `g i = i`, and every available `f ≠ i` has
        -- `f.1 ≥ i.1 + 1` (as `0..i-1` are filled), so `Nat.dist (i - 1) f ∈ [2, n - 2]`.
        have hf_ge : i.1 < f.1 := by
          by_contra hle
          push Not at hle
          have hlt : f < i := lt_of_le_of_ne (Fin.le_def.mpr hle) hne
          exact hprev f hlt rfl
        simp only [cust, g, id_eq, h0, h1, ↓reduceIte]
        change dist (poly ⟨i.1 - 1, by omega⟩) (poly i) < dist (poly ⟨i.1 - 1, by omega⟩) (poly f)
        have hstep : dist (poly ⟨i.1 - 1, by omega⟩) (poly i) = d := by
          apply regularPolygon_dist_adjacent hn hd
          left; simp only [Nat.dist]; omega
        rw [hstep]
        apply regularPolygon_dist_gt_side hn hd
        · simp only [Nat.dist]; omega
        · simp only [Nat.dist]; have := f.2; omega
  -- Evaluate `optCost` bounds and `assignmentCost inst cust g`.
  have ho_inj : Function.Injective o := by
    intro a b hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [o, ha, hb, ↓reduceIte] at hab
      have hval := congrArg Fin.val hab; dsimp [lastV] at hval; omega
    · simp only [o, ha, hb, ↓reduceIte] at hab
      have hval := congrArg Fin.val hab; dsimp [lastV] at hval; omega
    · simp only [o, ha, hb, ↓reduceIte] at hab
      have hval := congrArg Fin.val hab; dsimp at hval; exact Fin.ext (by omega)
  have ho_feas : IsFeasibleAssignment inst o :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) o).mpr ho_inj
  have hcost_o : assignmentCost inst cust o = d / 2 + 2 * δ := by
    rw [assignmentCost_eq_sum]
    have hpt : ∀ i : Fin n,
        dist (cust i) (inst.pos (o i)) =
          (if i = zeroV then d / 2 + δ else 0) + (if i = oneV then δ else 0) := by
      intro i
      by_cases h0 : i = zeroV
      · subst h0
        have h01 : zeroV ≠ oneV := by
          intro h; have := congrArg Fin.val h; dsimp [zeroV, oneV] at this; omega
        simp only [cust, o, zeroV, ↓reduceIte, h01, add_zero]
        exact hd_p₀_last
      · by_cases h1 : i = oneV
        · subst h1
          have h10 : (1 : ℕ) ≠ 0 := by decide
          simp only [cust, o, oneV, h0, h10, ↓reduceIte, zero_add]
          exact hd_p₁_0
        · have h0' : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have h1' : i.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
          simp only [cust, o, h0, h1, h0', h1', ↓reduceIte, add_zero]
          exact dist_self _
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hcost_g : assignmentCost inst cust g = (2 * (n : ℝ) - 1) * (d / 2) - 2 * δ := by
    rw [assignmentCost_eq_sum]
    have hpt : ∀ i : Fin n,
        dist (cust i) (inst.pos (g i)) =
          d + (if i = zeroV then -(d / 2 + δ) else 0) + (if i = oneV then -δ else 0) := by
      intro i
      by_cases h0 : i = zeroV
      · subst h0
        have h01 : zeroV ≠ oneV := by
          intro h; have := congrArg Fin.val h; dsimp [zeroV, oneV] at this; omega
        simp only [cust, g, id_eq, zeroV, ↓reduceIte, h01, add_zero]
        change dist p₀ (poly zeroV) = d + -(d / 2 + δ)
        rw [hd_p₀_0]; ring
      · by_cases h1 : i = oneV
        · subst h1
          have h10 : (1 : ℕ) ≠ 0 := by decide
          simp only [cust, g, id_eq, oneV, h0, h10, ↓reduceIte, add_zero]
          change dist p₁ (poly oneV) = d + -δ
          rw [hd_p₁_1]; ring
        · have h0' : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have h1' : i.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
          simp only [cust, g, id_eq, h0, h1, h0', h1', ↓reduceIte, add_zero]
          change dist (poly ⟨i.1 - 1, by omega⟩) (poly i) = d
          apply regularPolygon_dist_adjacent hn hd
          left; simp only [Nat.dist]; omega
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hopt_ge : d / 2 - δ ≤ optCost inst cust := by
    apply le_optCost hval.le_totalCap
    intro o' _
    rw [assignmentCost_eq_sum]
    calc d / 2 - δ ≤ dist (cust zeroV) (inst.pos (o' zeroV)) := by
          simp only [cust, zeroV, ↓reduceIte]
          change d / 2 - δ ≤ dist p₀ (poly (o' zeroV))
          by_cases hf0 : o' zeroV = zeroV
          · rw [hf0, hd_p₀_0]
          · by_cases hfl : o' zeroV = lastV
            · rw [hfl, hd_p₀_last]; linarith
            · exact (hd_p₀_other (o' zeroV) hf0 hfl).le
      _ ≤ ∑ i : Fin n, dist (cust i) (inst.pos (o' i)) :=
          Finset.single_le_sum (f := fun i : Fin n ↦ dist (cust i) (inst.pos (o' i)))
            (fun _ _ ↦ dist_nonneg) (Finset.mem_univ zeroV)
  have hopt_pos : 0 < optCost inst cust := by linarith
  have hopt_le : optCost inst cust ≤ d / 2 + 2 * δ := by
    rw [← hcost_o]; exact optCost_le ho_feas
  refine ⟨cust, g, hval, hsg, hopt_pos, ?_⟩
  rw [hcost_g]
  by_cases hpos : 0 ≤ (2 * (n : ℝ) - 1) - ε
  · have hmul :
        ((2 * (n : ℝ) - 1) - ε) * optCost inst cust ≤
          ((2 * (n : ℝ) - 1) - ε) * (d / 2 + 2 * δ) :=
      mul_le_mul_of_nonneg_left hopt_le hpos
    have hδ_bound : (4 * (n : ℝ) + 2) * δ ≤ ε * d / 2 := by
      have h1 : δ * Rbound ≤ ε * d := (le_div_iff₀ hRbound_pos).mp hδ_le_eps
      have h2 : Rbound = 2 * (4 * (n : ℝ) + 2) := by simp only [Rbound]; ring
      nlinarith
    have h4n : ((2 * (n : ℝ) - 1) - ε) * (d / 2 + 2 * δ) <
        (2 * (n : ℝ) - 1) * (d / 2) - 2 * δ := by
      nlinarith only [hδ_bound, hδ_pos, hε, hd]
    linarith
  · push Not at hpos
    have hneg : ((2 * (n : ℝ) - 1) - ε) * optCost inst cust < 0 :=
      mul_neg_of_neg_of_pos hpos hopt_pos
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos_g : 0 < (2 * (n : ℝ) - 1) * (d / 2) - 2 * δ := by
      nlinarith only [hn3, hd, hδ_le_d8]
    linarith only [hneg, hpos_g]

/-- Theorem 4 (`main.tex:541-585`) in the intrinsic perimeter metric on `AddCircle (n * d)`. -/
theorem theorem4_polygon_perimeter_lower_bound {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : 0 < d) :
    let inst := regularPolygonPerimeterInstance n d
    ∃ (cust : Fin n → AddCircle ((n : ℝ) * d)) (g : Fin n → Fin n),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      optCost inst cust = d / 2 ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = (2 * (n : ℝ) - 1) * optCost inst cust ∧
      assignmentCost inst cust g / optCost inst cust = 2 * (n : ℝ) - 1 := by
  intro inst
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < (n : ℝ) * d := mul_pos hn_pos hd
  let zeroV : Fin n := ⟨0, by omega⟩
  let lastV : Fin n := ⟨n - 1, by omega⟩
  let M : AddCircle ((n : ℝ) * d) := ((((n : ℝ) - 1 / 2) * d : ℝ) : AddCircle ((n : ℝ) * d))
  have hgrid : ∀ a b : Fin n,
      dist (inst.pos a) (inst.pos b) =
        min |(a.1 : ℝ) - (b.1 : ℝ)| ((n : ℝ) - |(a.1 : ℝ) - (b.1 : ℝ)|) * d := by
    intro a b
    have hlt : |(a.1 : ℝ) - (b.1 : ℝ)| ≤ (n : ℝ) := by
      have ha : (a.1 : ℝ) < (n : ℝ) := by exact_mod_cast a.2
      have hb : (b.1 : ℝ) < (n : ℝ) := by exact_mod_cast b.2
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.1,
        Nat.cast_nonneg (α := ℝ) b.1]
    rcases le_total (b.1 : ℝ) (a.1 : ℝ) with hba | hab
    · have h0 : 0 ≤ (a.1 : ℝ) * d - (b.1 : ℝ) * d := by nlinarith
      have hle : (a.1 : ℝ) * d - (b.1 : ℝ) * d ≤ (n : ℝ) * d := by
        rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hlt; nlinarith
      dsimp only [inst, regularPolygonPerimeterInstance]
      rw [addCircle_dist_coe_eq_min hL h0 hle, abs_of_nonneg (sub_nonneg.mpr hba)]
      have h1 : (a.1 : ℝ) * d - (b.1 : ℝ) * d = ((a.1 : ℝ) - (b.1 : ℝ)) * d := by ring
      have h2 : (n : ℝ) * d - ((a.1 : ℝ) * d - (b.1 : ℝ) * d) =
          ((n : ℝ) - ((a.1 : ℝ) - (b.1 : ℝ))) * d := by ring
      rw [h2, h1, ← min_mul_of_nonneg _ _ hd.le]
    · rw [dist_comm]
      have h0 : 0 ≤ (b.1 : ℝ) * d - (a.1 : ℝ) * d := by nlinarith
      have hle : (b.1 : ℝ) * d - (a.1 : ℝ) * d ≤ (n : ℝ) * d := by
        rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hlt; nlinarith
      dsimp only [inst, regularPolygonPerimeterInstance]
      rw [addCircle_dist_coe_eq_min hL h0 hle, abs_of_nonpos (sub_nonpos.mpr hab)]
      have h1 : (b.1 : ℝ) * d - (a.1 : ℝ) * d = -((a.1 : ℝ) - (b.1 : ℝ)) * d := by ring
      have h2 : (n : ℝ) * d - ((b.1 : ℝ) * d - (a.1 : ℝ) * d) =
          ((n : ℝ) - -((a.1 : ℝ) - (b.1 : ℝ))) * d := by ring
      rw [h2, h1, ← min_mul_of_nonneg _ _ hd.le]
  have hM_dist : ∀ f : Fin n,
      dist M (inst.pos f) =
        min (((n : ℝ) - 1 / 2) - (f.1 : ℝ)) ((f.1 : ℝ) + 1 / 2) * d := by
    intro f
    have hf : (f.1 : ℝ) ≤ (n : ℝ) - 1 := by
      have h' : f.1 ≤ n - 1 := by omega
      have h'' : (f.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h'
      rwa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h''
    have h0 : 0 ≤ ((n : ℝ) - 1 / 2) * d - (f.1 : ℝ) * d := by nlinarith
    have hle : ((n : ℝ) - 1 / 2) * d - (f.1 : ℝ) * d ≤ (n : ℝ) * d := by
      nlinarith [Nat.cast_nonneg (α := ℝ) f.1]
    dsimp only [M, inst, regularPolygonPerimeterInstance]
    rw [addCircle_dist_coe_eq_min hL h0 hle]
    have h1 : ((n : ℝ) - 1 / 2) * d - (f.1 : ℝ) * d = (((n : ℝ) - 1 / 2) - (f.1 : ℝ)) * d := by
      ring
    have h2 : (n : ℝ) * d - (((n : ℝ) - 1 / 2) * d - (f.1 : ℝ) * d) =
        ((f.1 : ℝ) + 1 / 2) * d := by ring
    rw [h2, h1, ← min_mul_of_nonneg _ _ hd.le]
  refine cyclic_lower_bound_of_midpoint hn hd (fun _ ↦ rfl) (fun _ ↦ Set.mem_univ _) ?_ ?_
    (Set.mem_univ M) ?_ ?_ ?_
  · intro k hk
    rw [hgrid k ⟨k.1 + 1, hk⟩]
    have hsub : |(k.1 : ℝ) - ((k.1 + 1 : ℕ) : ℝ)| = 1 := by
      rw [Nat.cast_add, Nat.cast_one, show (k.1 : ℝ) - ((k.1 : ℝ) + 1) = -1 by ring, abs_neg,
        abs_one]
    rw [hsub, min_eq_left (by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith), one_mul]
  · intro f₁ f₂ hne
    rw [hgrid f₁ f₂]
    have hdiff_ge : (1 : ℝ) ≤ |(f₁.1 : ℝ) - (f₂.1 : ℝ)| := by
      have hne' : f₁.1 ≠ f₂.1 := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast hlt))]
        have : (f₁.1 : ℝ) + 1 ≤ (f₂.1 : ℝ) := by exact_mod_cast hlt
        linarith
      · rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast hgt))]
        have : (f₂.1 : ℝ) + 1 ≤ (f₁.1 : ℝ) := by exact_mod_cast hgt
        linarith
    have hdiff_le : |(f₁.1 : ℝ) - (f₂.1 : ℝ)| ≤ (n : ℝ) - 1 := by
      have h1 : (f₁.1 : ℝ) ≤ (n : ℝ) - 1 := by
        have h' : (f₁.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show f₁.1 ≤ n - 1 by omega)
        rwa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h'
      have h2 : (f₂.1 : ℝ) ≤ (n : ℝ) - 1 := by
        have h' : (f₂.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show f₂.1 ≤ n - 1 by omega)
        rwa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h'
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) f₁.1,
        Nat.cast_nonneg (α := ℝ) f₂.1]
    have hmin_ge : 1 ≤ min |(f₁.1 : ℝ) - (f₂.1 : ℝ)| ((n : ℝ) - |(f₁.1 : ℝ) - (f₂.1 : ℝ)|) :=
      le_min hdiff_ge (by linarith)
    nlinarith
  · rw [hM_dist zeroV]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [zeroV, Nat.cast_zero, sub_zero, zero_add]
    rw [min_eq_right (by linarith)]; ring
  · rw [hM_dist lastV]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlast : ((lastV.1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      dsimp only [lastV]; rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    rw [hlast]
    have h1 : (n : ℝ) - 1 / 2 - ((n : ℝ) - 1) = 1 / 2 := by ring
    rw [h1, min_eq_left (by linarith)]; ring
  · intro f
    rw [hM_dist f]
    have hf : (f.1 : ℝ) ≤ (n : ℝ) - 1 := by
      have h' : (f.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show f.1 ≤ n - 1 by omega)
      rwa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h'
    have hmin : (1 / 2 : ℝ) ≤ min (((n : ℝ) - 1 / 2) - (f.1 : ℝ)) ((f.1 : ℝ) + 1 / 2) :=
      le_min (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) f.1])
    nlinarith

/-- Scale invariance of the competitive ratio on regular `n`-gons: scaling side length `d > 0`
does not change `IsCompetitive`. -/
theorem regularPolygon_scale_invariant {n : ℕ} (hn : 3 ≤ n) {d ρ : ℝ} (hd : 0 < d) :
    IsCompetitive (regularPolygonInstance n d) ρ ↔
      IsCompetitive (regularPolygonInstance n 1) ρ := by
  have hscale_vertex : ∀ (s : ℝ) (k : Fin n),
      (regularPolygon n s).vertices k = s • (regularPolygon n 1).vertices k := by
    intro s k
    ext j
    fin_cases j <;>
      simp [regularPolygon, regularPolygonRadius, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hscale_bdry : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      x ∈ (regularPolygon n 1).boundary ℝ → s • x ∈ (regularPolygon n s).boundary ℝ := by
    intro s x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, t, ht, rfl⟩
    refine Set.mem_iUnion.mpr ⟨i, t, ht, ?_⟩
    simp only [AffineMap.lineMap_apply_module]
    change (1 - t) • (regularPolygon n s).vertices i +
        t • (regularPolygon n s).vertices (finRotate n i) =
      s • ((1 - t) • (regularPolygon n 1).vertices i +
        t • (regularPolygon n 1).vertices (finRotate n i))
    rw [hscale_vertex s i, hscale_vertex s (finRotate n i), smul_add, smul_comm s (1 - t),
      smul_comm s t]
  have hscale_bdry_inv : ∀ (s : ℝ), 0 < s → ∀ (x : EuclideanSpace ℝ (Fin 2)),
      x ∈ (regularPolygon n s).boundary ℝ → s⁻¹ • x ∈ (regularPolygon n 1).boundary ℝ := by
    intro s hs x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, t, ht, rfl⟩
    refine Set.mem_iUnion.mpr ⟨i, t, ht, ?_⟩
    simp only [AffineMap.lineMap_apply_module]
    change (1 - t) • (regularPolygon n 1).vertices i +
        t • (regularPolygon n 1).vertices (finRotate n i) =
      s⁻¹ • ((1 - t) • (regularPolygon n s).vertices i +
        t • (regularPolygon n s).vertices (finRotate n i))
    rw [hscale_vertex s i, hscale_vertex s (finRotate n i), smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> field_simp [hs.ne']
  have hdist_smul : ∀ (s : ℝ), 0 < s → ∀ (x y : EuclideanSpace ℝ (Fin 2)),
      dist (s • x) (s • y) = s * dist x y := by
    intro s hs x y
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
  have htransfer : ∀ (s₁ s₂ : ℝ), 0 < s₁ → 0 < s₂ →
      IsCompetitive (regularPolygonInstance n s₁) ρ →
      IsCompetitive (regularPolygonInstance n s₂) ρ := by
    intro s₁ s₂ hs₁ hs₂ hcomp
    refine IsCompetitive.mk (fun m cust g hval hg ↦ ?_)
    let c : ℝ := s₁ / s₂
    have hc_pos : 0 < c := div_pos hs₁ hs₂
    let cust' : Fin m → EuclideanSpace ℝ (Fin 2) := fun i ↦ c • cust i
    have hpos_eq : ∀ f : Fin n, (regularPolygonInstance n s₁).pos f =
        c • (regularPolygonInstance n s₂).pos f := by
      intro f
      change (regularPolygon n s₁).vertices f = c • (regularPolygon n s₂).vertices f
      rw [hscale_vertex s₁ f, hscale_vertex s₂ f, smul_smul]
      have : c * s₂ = s₁ := div_mul_cancel₀ s₁ hs₂.ne'
      rw [this]
    have hval' : IsValidInput (regularPolygonInstance n s₁) cust' := by
      refine IsValidInput.mk (fun i ↦ ?_) (by
        have h := hval.le_totalCap
        simpa [regularPolygonInstance] using h)
      have h1 := hscale_bdry_inv s₂ hs₂ (cust i) (hval.mem_domain i)
      have h2 := hscale_bdry s₁ (s₂⁻¹ • cust i) h1
      rwa [smul_smul, show s₁ * s₂⁻¹ = c by rfl] at h2
    have hg_feas' : IsFeasibleAssignment (regularPolygonInstance n s₁) g :=
      IsFeasibleAssignment.mk (fun f ↦ hg.feasible.load_le f)
    have hg' : IsGreedyAssignment (regularPolygonInstance n s₁) cust' g := by
      refine IsGreedyAssignment.mk hg_feas' (fun i f hf ↦ ?_)
      have hf2 : IsAvailableBefore (regularPolygonInstance n s₂) g i f :=
        (isAvailableBefore_iff (regularPolygonInstance n s₂) g i f).mpr
          ((isAvailableBefore_iff (regularPolygonInstance n s₁) g i f).mp hf)
      have hle := hg.dist_le i f hf2
      simp only [cust', hpos_eq]
      rw [hdist_smul c hc_pos, hdist_smul c hc_pos]
      exact mul_le_mul_of_nonneg_left hle hc_pos.le
    have hbound := hcomp.cost_le hval' hg'
    obtain ⟨o, ho, hopt⟩ := exists_optAssignment (regularPolygonInstance n s₂) cust hval.le_totalCap
    have ho' : IsFeasibleAssignment (regularPolygonInstance n s₁) o :=
      IsFeasibleAssignment.mk (fun f ↦ ho.load_le f)
    have hcost_g' : assignmentCost (regularPolygonInstance n s₁) cust' g =
        c * assignmentCost (regularPolygonInstance n s₂) cust g := by
      rw [assignmentCost_eq_sum, assignmentCost_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp only [cust', hpos_eq]
      exact hdist_smul c hc_pos _ _
    have hcost_o' : assignmentCost (regularPolygonInstance n s₁) cust' o =
        c * assignmentCost (regularPolygonInstance n s₂) cust o := by
      rw [assignmentCost_eq_sum, assignmentCost_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp only [cust', hpos_eq]
      exact hdist_smul c hc_pos _ _
    have hopt_le' : optCost (regularPolygonInstance n s₁) cust' ≤
        c * optCost (regularPolygonInstance n s₂) cust := by
      rw [← hopt, ← hcost_o']
      exact optCost_le ho'
    have hρ_nonneg : 0 ≤ ρ := by
      have h3 := theorem4_polygon_competitive_ge hn hs₁ hcomp
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hmul : c * assignmentCost (regularPolygonInstance n s₂) cust g ≤
        c * (ρ * optCost (regularPolygonInstance n s₂) cust) := by
      calc c * assignmentCost (regularPolygonInstance n s₂) cust g
          = assignmentCost (regularPolygonInstance n s₁) cust' g := hcost_g'.symm
        _ ≤ ρ * optCost (regularPolygonInstance n s₁) cust' := hbound
        _ ≤ ρ * (c * optCost (regularPolygonInstance n s₂) cust) :=
            mul_le_mul_of_nonneg_left hopt_le' hρ_nonneg
        _ = c * (ρ * optCost (regularPolygonInstance n s₂) cust) := by ring
    exact le_of_mul_le_mul_left hmul hc_pos
  exact ⟨htransfer d 1 hd one_pos, htransfer 1 d one_pos hd⟩

/-- Refutation of the literal scale-dependent statement `2d + n - 1` of Theorem 4 (`main.tex:544`):
for `n = 3` and any `d > 2` (for instance `d = 10`, where `2 * d + 3 - 1 = 22`), every greedy
assignment on the regular `3`-gon of side length `d` is `5`-competitive, so `2 * d + 3 - 1`
strictly exceeds the true competitive ratio `5`. -/
theorem theorem4_literal_scale_dependent_bound_false {d : ℝ} (hd : 2 < d) :
    IsCompetitive (regularPolygonInstance 3 d) 5 ∧
      (5 : ℝ) < 2 * d + (3 : ℝ) - 1 := by
  refine ⟨?_, by linarith⟩
  have hd_pos : 0 < d := by linarith
  refine IsCompetitive.mk (fun m cust g hval hg ↦ ?_)
  obtain ⟨o, ho, hopt⟩ := exists_optAssignment (regularPolygonInstance 3 d) cust hval.le_totalCap
  rw [← hopt]
  refine equidistant_three_greedy_le_five_mul_opt (l := 1) (S := d) (fun _ ↦ rfl) ?_ hg ho
  intro f₁ f₂ hne
  apply regularPolygon_dist_adjacent (by decide : 3 ≤ 3) hd_pos
  fin_cases f₁ <;> fin_cases f₂ <;> first | exact absurd rfl hne | (left; decide) | (right; decide)

/-! ### Formal Disproofs of Lemma 3 (`main.tex:526-532`) -/

/-- Strengthened disproof of Lemma 3 (`main.tex:526-532`): even when all `n` customers are
pairwise distinct and lie strictly in the open interior of edges, `optCost < d / 2`. -/
theorem lemma3_polygon_opt_lower_bound_false_strict_interior {n : ℕ} (hn : 3 ≤ n) {d : ℝ}
    (hd : 0 < d) :
    let inst := regularPolygonInstance n d
    let poly := regularPolygon n d
    ∃ cust : Fin n → EuclideanSpace ℝ (Fin 2),
      IsValidInput inst cust ∧
      Function.Injective cust ∧
      (∀ (i f : Fin n), cust i ≠ inst.pos f) ∧
      (∀ i : Fin n, ∃ (e : Fin n) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 ∧
        cust i = poly.edgePath ℝ e t) ∧
      optCost inst cust < d / 2 := by
  intro inst poly
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let t : ℝ := 1 / (4 * (n : ℝ))
  have ht_pos : 0 < t := by positivity
  have ht_lt_quarter : t < 1 / 4 := by
    simp only [t]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let cust : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ poly.edgePath ℝ i t
  have hrot_adj : ∀ i : Fin n, Nat.dist i.1 (finRotate n i).1 = 1 ∨
      Nat.dist i.1 (finRotate n i).1 = n - 1 := by
    intro i
    rw [val_finRotate (by omega)]
    split_ifs with hlast
    · right
      have hi : i.1 = n - 1 := by omega
      simp only [Nat.dist, hi]; omega
    · left; simp only [Nat.dist]; omega
  have hdist_own : ∀ i : Fin n, dist (cust i) (inst.pos i) = t * d := by
    intro i
    have hc : cust i = AffineMap.lineMap (inst.pos i) (inst.pos (finRotate n i)) t := rfl
    rw [hc, dist_lineMap_left, Real.norm_of_nonneg ht_pos.le]
    change t * dist ((regularPolygon n d).vertices i)
        ((regularPolygon n d).vertices (finRotate n i)) = t * d
    rw [regularPolygon_dist_adjacent hn hd (hrot_adj i)]
  have hdist_other : ∀ (i f : Fin n), f ≠ i → d / 2 < dist (cust i) (inst.pos f) := by
    intro i f hne
    have htri := dist_triangle (inst.pos i) (cust i) (inst.pos f)
    have hge : d ≤ dist (inst.pos i) (inst.pos f) :=
      regularPolygon_dist_ge_side hn hd hne.symm
    rw [dist_comm (inst.pos i) (cust i), hdist_own i] at htri
    nlinarith
  have hval : IsValidInput inst cust := IsValidInput.mk
    (fun i ↦ edgePath_mem_boundary poly i ⟨ht_pos.le, by linarith⟩)
    (by simp [inst, regularPolygonInstance])
  have hinj : Function.Injective cust := by
    intro i j hij
    by_contra hne
    have hgt := hdist_other i j (Ne.symm hne)
    rw [hij, hdist_own j] at hgt
    nlinarith
  have hne_pos : ∀ (i f : Fin n), cust i ≠ inst.pos f := by
    intro i f hEq
    by_cases hf : f = i
    · have h := hdist_own i
      rw [hEq, hf, dist_self] at h
      nlinarith [mul_pos ht_pos hd]
    · have h := hdist_other i f hf
      rw [hEq, dist_self] at h
      linarith
  have hfeas : IsFeasibleAssignment inst id :=
    (isFeasibleAssignment_iff_injective_of_cap_one (fun _ ↦ rfl) id).mpr Function.injective_id
  have hcost : assignmentCost inst cust id = d / 4 := by
    rw [assignmentCost_eq_sum]
    have hterm : ∀ i : Fin n, dist (cust i) (inst.pos (id i)) = t * d := fun i ↦ hdist_own i
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [t]
    field_simp [hn_pos.ne']
  refine ⟨cust, hval, hinj, hne_pos, fun i ↦ ⟨i, t, ⟨ht_pos, by linarith⟩, rfl⟩, ?_⟩
  have hle : optCost inst cust ≤ d / 4 := by rw [← hcost]; exact optCost_le hfeas
  linarith

/-- Disproof of Lemma 3 (`main.tex:526-532`): for every `n ≥ 3` and `d > 0`, the universal lower
bound `Cost_OPT(I) ≥ d / 2` over valid `n`-customer sequences on `regularPolygonInstance n d` is
false. -/
theorem lemma3_polygon_opt_lower_bound_false {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : 0 < d) :
    ¬ (∀ cust : Fin n → EuclideanSpace ℝ (Fin 2),
        IsValidInput (regularPolygonInstance n d) cust →
        d / 2 ≤ optCost (regularPolygonInstance n d) cust) := by
  intro hall
  obtain ⟨cust, hval, _, _, _, hlt⟩ :=
    lemma3_polygon_opt_lower_bound_false_strict_interior hn hd
  linarith [hall cust hval]

/-- Standing-hypothesis non-vacuity witness for Section 5 (regular octagon `n = 8`, side `d = 2`,
matching the `8`-sided example in `main.tex:550`). -/
theorem lemma3_polygon_standing_hyps_nonvacuous :
    let inst := regularPolygonInstance 8 2
    ∃ (cust : Fin 8 → EuclideanSpace ℝ (Fin 2)) (g : Fin 8 → Fin 8),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = 15 * optCost inst cust := by
  obtain ⟨cust, g, hval, hg, _, hopt_pos, hcost, _⟩ :=
    theorem4_polygon_lower_bound (n := 8) (by decide) (d := 2) (by norm_num)
  have h15 : (2 * ((8 : ℕ) : ℝ) - 1) = 15 := by norm_num
  rw [h15] at hcost
  exact ⟨cust, g, hval, hg, hopt_pos, hcost⟩

end Papers.arxiv_2504_04556
