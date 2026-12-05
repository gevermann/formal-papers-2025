module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iwan Praton, Weiran Zeng, "Amicable
   Triangle and Rectangles on the Integer Lattice", arXiv:2503.20458,
   https://arxiv.org/abs/2503.20458. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20458.Defs
public import Papers.arxiv_2503_20458.SqrtSums

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integer Side Lengths of Amicable Lattice Polygons

This module proves, under standard Lean axioms, that every amicable pair of simple lattice
polygons in $\mathbb{R}^2$ has integer side lengths, together with its specializations to lattice
triangles and lattice rectangles:

* **Rationality of lattice polygon area (`polygonArea_mem_rat_of_isLatticePolygon`)**: via the
  shoelace determinant formula on $\mathbb{Z}^2$, the enclosed area of any simple lattice polygon
  is a rational number (in fact a half-integer).
* **Integer side lengths from rational perimeter
  (`integer_side_lengths_of_isLatticePolygon_of_perimeter_mem_rat`)**: each edge length of a lattice
  polygon is the square root of a natural number, so rationality of the perimeter forces every
  edge length to be a natural number.
* **Amicable lattice polygons (`amicable_lattice_polygon_integer_side_lengths`)**: if two simple
  lattice polygons are amicable, then both polygons have natural-number side lengths.
* **Triangles and rectangles (`isHeronianTriangle_of_amicable_lattice_triangles`,
  `exists_nat_sides_of_amicable_lattice_rectangles`)**: amicable lattice triangles are Heronian,
  and amicable lattice rectangles have strictly positive natural-number side lengths `(a, b)` and
  `(x, y)` satisfying `a * b = 2 * (x + y)` and `2 * (a + b) = x * y`.
* **Concrete witnesses**: the amicable lattice triangles `amicableTriangleA` (side lengths
  `9, 15, 12`, area `54`, perimeter `36`) and `amicableTriangleB` (side lengths `25, 3, 26`,
  area `36`, perimeter `54`), and the amicable lattice rectangles `latticeRectangle 1 34` and
  `latticeRectangle 7 10`.

## Main declarations

* `Papers.arxiv_2503_20458.polygonArea_mem_rat_of_isLatticePolygon`
* `Papers.arxiv_2503_20458.integer_side_lengths_of_isLatticePolygon_of_perimeter_mem_rat`
* `Papers.arxiv_2503_20458.amicable_lattice_polygon_integer_side_lengths`
* `Papers.arxiv_2503_20458.isHeronianTriangle_of_amicable_lattice_triangles`
* `Papers.arxiv_2503_20458.exists_nat_sides_of_amicable_lattice_rectangles`
* `Papers.arxiv_2503_20458.amicableTriangleA`, `Papers.arxiv_2503_20458.amicableTriangleB`

## Source correspondence

* `main.tex`:
  - Section *Triangles*, Lemma 2:
    `polygonArea_mem_rat_of_isLatticePolygon`,
    `integer_side_lengths_of_isLatticePolygon_of_perimeter_mem_rat`,
    `amicable_lattice_polygon_integer_side_lengths`.
  - Section *Triangles*, paragraph following Lemma 2 and Theorem 1 witness pair:
    `isHeronianTriangle_of_amicable_lattice_triangles`, `amicableTriangleA`, `amicableTriangleB`.
  - Section *Rectangles*, opening paragraph:
    `exists_nat_sides_of_amicable_lattice_rectangles`.
-/

@[expose] public section

open scoped EuclideanGeometry

namespace Papers.arxiv_2503_20458

/-! ### General lattice polygons -/

section LatticePolygons

/-- The enclosed Lebesgue area of any simple lattice polygon in $\mathbb{R}^2$ is rational. -/
theorem polygonArea_mem_rat_of_isLatticePolygon
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hS : poly.IsSimple ℝ) (hL : poly.IsLatticePolygon) :
    polygonArea poly ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  choose z hz using Polygon.isLatticePolygon_iff.mp hL
  let detSum : ℤ := ∑ i : Fin n, Polygon.intDet2 (z i) (z (finRotate n i))
  have hsigned : poly.signedArea EuclideanGeometry.stdPlaneOrientation = 2⁻¹ * (detSum : ℝ) := by
    rw [Polygon.signedArea_stdPlaneOrientation_eq_sum_det]
    congr 1
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdet := Polygon.intDet2_cast_eq_stdPlaneOrientation_areaForm (z i) (z (finRotate n i))
    rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, ← hz i, ← hz (finRotate n i)]
      at hdet
    exact hdet.symm
  refine ⟨(|detSum| : ℚ) / 2, ?_⟩
  rw [polygonArea_eq_abs_signedArea hS, hsigned, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  push_cast
  ring

private lemma exists_nat_edgeLength_eq_sqrt_of_isLatticePolygon
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hL : poly.IsLatticePolygon) :
    ∃ a : Fin n → ℕ, ∀ i : Fin n, poly.edgeLength i = Real.sqrt (a i) := by
  choose z hz using Polygon.isLatticePolygon_iff.mp hL
  have hsq : ∀ m : ℤ, ((m.natAbs : ℝ) ^ 2) = (m : ℝ) ^ 2 := fun m ↦ by simp [sq_abs]
  refine ⟨fun i ↦
    (z i 0 - z (finRotate n i) 0).natAbs ^ 2 +
      (z i 1 - z (finRotate n i) 1).natAbs ^ 2, fun i ↦ ?_⟩
  refine (Real.sqrt_sq (poly.edgeLength_nonneg i)).symm.trans (congrArg Real.sqrt ?_)
  rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    hz i, hz (finRotate n i)]
  simp only [PiLp.sub_apply, AlgebraicGeometry.intToEuclidean_apply]
  push_cast
  rw [hsq, hsq]
  push_cast
  ring

/-- If a lattice polygon in $\mathbb{R}^2$ has rational perimeter, then every edge length is a
natural number. -/
theorem integer_side_lengths_of_isLatticePolygon_of_perimeter_mem_rat
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hL : poly.IsLatticePolygon) (hP : poly.perimeter ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∀ i : Fin n, ∃ k : ℕ, poly.edgeLength i = k := by
  obtain ⟨a, ha⟩ := exists_nat_edgeLength_eq_sqrt_of_isLatticePolygon hL
  have hsum :
      (∑ i ∈ (Finset.univ : Finset (Fin n)), ((1 : ℚ) : ℝ) * Real.sqrt (a i)) ∈
        Set.range (Rat.cast : ℚ → ℝ) := by
    simpa [Polygon.perimeter_def, ha] using hP
  have hnat := exists_natCast_eq_sqrt_of_sum_rat_mul_sqrt_mem_rat
    Finset.univ (fun _ ↦ 1) a (fun _ _ ↦ zero_lt_one) hsum
  intro i
  rw [ha i]
  exact hnat i (Finset.mem_univ i)

/-- Every amicable pair of simple lattice polygons in $\mathbb{R}^2$ has natural-number side
lengths. -/
theorem amicable_lattice_polygon_integer_side_lengths
    {n m : ℕ}
    {p : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hpS : p.IsSimple ℝ) (hqS : q.IsSimple ℝ)
    (hpL : p.IsLatticePolygon) (hqL : q.IsLatticePolygon)
    (ham : AreAmicablePolygons p q) :
    (∀ i : Fin n, ∃ k : ℕ, p.edgeLength i = k) ∧
      (∀ j : Fin m, ∃ k : ℕ, q.edgeLength j = k) := by
  obtain ⟨_, hpq, hqp⟩ := areAmicablePolygons_iff.mp ham
  have hpP : p.perimeter ∈ Set.range (Rat.cast : ℚ → ℝ) :=
    hqp ▸ polygonArea_mem_rat_of_isLatticePolygon hqS hqL
  have hqP : q.perimeter ∈ Set.range (Rat.cast : ℚ → ℝ) :=
    hpq ▸ polygonArea_mem_rat_of_isLatticePolygon hpS hpL
  exact ⟨integer_side_lengths_of_isLatticePolygon_of_perimeter_mem_rat hpL hpP,
    integer_side_lengths_of_isLatticePolygon_of_perimeter_mem_rat hqL hqP⟩

end LatticePolygons

/-! ### Specializations to lattice triangles and lattice rectangles -/

section Specializations

private lemma exists_natCast_perimeter_of_nat_edgeLengths
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : ∀ i : Fin n, ∃ k : ℕ, poly.edgeLength i = k) :
    ∃ P : ℕ, poly.perimeter = P := by
  choose k hk using h
  refine ⟨∑ i : Fin n, k i, ?_⟩
  rw [Polygon.perimeter_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hk i

/-- Every pair of amicable lattice triangles in $\mathbb{R}^2$ consists of Heronian triangles. -/
theorem isHeronianTriangle_of_amicable_lattice_triangles
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL₁ : IsLatticeTriangle T₁) (hL₂ : IsLatticeTriangle T₂)
    (ham : AreAmicableTriangles T₁ T₂) :
    IsHeronianTriangle T₁ ∧ IsHeronianTriangle T₂ := by
  obtain ⟨hsides₁, hsides₂⟩ := amicable_lattice_polygon_integer_side_lengths
    T₁.toPolygon_isSimple T₂.toPolygon_isSimple
    (isLatticeTriangle_iff.mp hL₁) (isLatticeTriangle_iff.mp hL₂)
    ((areAmicableTriangles_def T₁ T₂).mp ham)
  obtain ⟨_, hvol₁, hvol₂⟩ := (areAmicableTriangles_iff T₁ T₂).mp ham
  obtain ⟨A₁, hP₂⟩ := exists_natCast_perimeter_of_nat_edgeLengths hsides₂
  obtain ⟨A₂, hP₁⟩ := exists_natCast_perimeter_of_nat_edgeLengths hsides₁
  exact ⟨isHeronianTriangle_iff.mpr ⟨hsides₁, A₁, hvol₁.trans hP₂⟩,
    isHeronianTriangle_iff.mpr ⟨hsides₂, A₂, hvol₂.trans hP₁⟩⟩

/-- Any pair of amicable lattice rectangles `R₁, R₂` in $\mathbb{R}^2$ has strictly positive
natural-number adjacent side lengths `a, b` and `x, y` satisfying `a * b = 2 * (x + y)` and
`2 * (a + b) = x * y`. -/
theorem exists_nat_sides_of_amicable_lattice_rectangles
    {R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hL₁ : IsLatticeRectangle R₁) (hL₂ : IsLatticeRectangle R₂)
    (ham : AreAmicableRectangles R₁ R₂) :
    ∃ a b x y : ℕ,
      0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y ∧
      R₁.edgeLength 0 = a ∧ R₁.edgeLength 1 = b ∧
      R₂.edgeLength 0 = x ∧ R₂.edgeLength 1 = y ∧
      a * b = 2 * (x + y) ∧ 2 * (a + b) = x * y := by
  obtain ⟨hR₁, hPoly₁⟩ := isLatticeRectangle_iff.mp hL₁
  obtain ⟨hR₂, hPoly₂⟩ := isLatticeRectangle_iff.mp hL₂
  obtain ⟨hsides₁, hsides₂⟩ := amicable_lattice_polygon_integer_side_lengths
    hR₁.isSimple hR₂.isSimple hPoly₁ hPoly₂ ((areAmicableRectangles_def R₁ R₂).mp ham)
  obtain ⟨a, ha⟩ := hsides₁ 0
  obtain ⟨b, hb⟩ := hsides₁ 1
  obtain ⟨x, hx⟩ := hsides₂ 0
  obtain ⟨y, hy⟩ := hsides₂ 1
  have ha_pos : 0 < a := Nat.cast_pos.mp (ha ▸ hR₁.edgeLength_pos_zero)
  have hb_pos : 0 < b := Nat.cast_pos.mp (hb ▸ hR₁.edgeLength_pos_one)
  have hx_pos : 0 < x := Nat.cast_pos.mp (hx ▸ hR₂.edgeLength_pos_zero)
  have hy_pos : 0 < y := Nat.cast_pos.mp (hy ▸ hR₂.edgeLength_pos_one)
  obtain ⟨_, harea₁, harea₂⟩ := areAmicableRectangles_iff.mp ham
  have hab_real : (a : ℝ) * (b : ℝ) = 2 * ((x : ℝ) + (y : ℝ)) := by
    rw [← ha, ← hb, ← hx, ← hy, ← hR₁.polygonArea_eq, ← hR₂.perimeter_eq]
    exact harea₁
  have hxy_real : (x : ℝ) * (y : ℝ) = 2 * ((a : ℝ) + (b : ℝ)) := by
    rw [← ha, ← hb, ← hx, ← hy, ← hR₂.polygonArea_eq, ← hR₁.perimeter_eq]
    exact harea₂
  have hab_nat : a * b = 2 * (x + y) := by exact_mod_cast hab_real
  have hxy_nat : 2 * (a + b) = x * y := by exact_mod_cast hxy_real.symm
  exact ⟨a, b, x, y, ha_pos, hb_pos, hx_pos, hy_pos, ha, hb, hx, hy, hab_nat, hxy_nat⟩

end Specializations

/-! ### Concrete witnesses and sanity checks -/

section ConcreteWitnesses

/-- Companion lattice triangle with vertices `(0, 0)`, `(0, 9)`, `(12, 0)` and side lengths
`(9, 15, 12)`. -/
noncomputable def amicableTriangleA : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[0, 9], !₂[12, 0]], by
    rw [← EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]
    simp only [vsub_eq_sub, EuclideanGeometry.stdPlaneOrientation_areaForm_apply,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num⟩

/-- Definitional unfolding of `amicableTriangleA`. -/
theorem amicableTriangleA_def :
    amicableTriangleA = ⟨![!₂[0, 0], !₂[0, 9], !₂[12, 0]], amicableTriangleA.independent⟩ := rfl

/-- Vertex `0` of `amicableTriangleA` is `(0, 0)`. -/
@[simp, grind =]
theorem amicableTriangleA_zero : amicableTriangleA.points 0 = !₂[0, 0] := rfl

/-- Vertex `1` of `amicableTriangleA` is `(0, 9)`. -/
@[simp, grind =]
theorem amicableTriangleA_one : amicableTriangleA.points 1 = !₂[0, 9] := rfl

/-- Vertex `2` of `amicableTriangleA` is `(12, 0)`. -/
@[simp, grind =]
theorem amicableTriangleA_two : amicableTriangleA.points 2 = !₂[12, 0] := rfl

/-- Companion lattice triangle with vertices `(0, 0)`, `(24, 7)`, `(24, 10)` and side lengths
`(25, 3, 26)`. -/
noncomputable def amicableTriangleB : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[24, 7], !₂[24, 10]], by
    rw [← EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]
    simp only [vsub_eq_sub, EuclideanGeometry.stdPlaneOrientation_areaForm_apply,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num⟩

/-- Definitional unfolding of `amicableTriangleB`. -/
theorem amicableTriangleB_def :
    amicableTriangleB = ⟨![!₂[0, 0], !₂[24, 7], !₂[24, 10]], amicableTriangleB.independent⟩ := rfl

/-- Vertex `0` of `amicableTriangleB` is `(0, 0)`. -/
@[simp, grind =]
theorem amicableTriangleB_zero : amicableTriangleB.points 0 = !₂[0, 0] := rfl

/-- Vertex `1` of `amicableTriangleB` is `(24, 7)`. -/
@[simp, grind =]
theorem amicableTriangleB_one : amicableTriangleB.points 1 = !₂[24, 7] := rfl

/-- Vertex `2` of `amicableTriangleB` is `(24, 10)`. -/
@[simp, grind =]
theorem amicableTriangleB_two : amicableTriangleB.points 2 = !₂[24, 10] := rfl

private lemma eq_intToEuclidean_of_coords (p : EuclideanSpace ℝ (Fin 2)) (x y : ℤ)
    (hx : p 0 = x) (hy : p 1 = y) :
    p = AlgebraicGeometry.intToEuclidean 2 ![x, y] := by
  ext j
  fin_cases j
  · simpa [AlgebraicGeometry.intToEuclidean_apply] using hx
  · simpa [AlgebraicGeometry.intToEuclidean_apply] using hy

/-- `amicableTriangleA` is a lattice triangle. -/
theorem isLatticeTriangle_amicableTriangleA : IsLatticeTriangle amicableTriangleA := by
  rw [isLatticeTriangle_iff, Polygon.isLatticePolygon_iff]
  intro i
  fin_cases i
  · exact ⟨![0, 0], eq_intToEuclidean_of_coords (amicableTriangleA.points 0) 0 0
      (by simp) (by simp)⟩
  · exact ⟨![0, 9], eq_intToEuclidean_of_coords (amicableTriangleA.points 1) 0 9
      (by simp) (by simp)⟩
  · exact ⟨![12, 0], eq_intToEuclidean_of_coords (amicableTriangleA.points 2) 12 0
      (by simp) (by simp)⟩

/-- `amicableTriangleB` is a lattice triangle. -/
theorem isLatticeTriangle_amicableTriangleB : IsLatticeTriangle amicableTriangleB := by
  rw [isLatticeTriangle_iff, Polygon.isLatticePolygon_iff]
  intro i
  fin_cases i
  · exact ⟨![0, 0], eq_intToEuclidean_of_coords (amicableTriangleB.points 0) 0 0
      (by simp) (by simp)⟩
  · exact ⟨![24, 7], eq_intToEuclidean_of_coords (amicableTriangleB.points 1) 24 7
      (by simp) (by simp)⟩
  · exact ⟨![24, 10], eq_intToEuclidean_of_coords (amicableTriangleB.points 2) 24 10
      (by simp) (by simp)⟩

private lemma triangle_edgeLength_eq_of_sq {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (i : Fin 3) (k : ℝ) (hk : 0 ≤ k)
    (hsq : (T.toPolygon i 0 - T.toPolygon (finRotate 3 i) 0) ^ 2 +
      (T.toPolygon i 1 - T.toPolygon (finRotate 3 i) 1) ^ 2 = k ^ 2) :
    T.toPolygon.edgeLength i = k := by
  refine (sq_eq_sq₀ (T.toPolygon.edgeLength_nonneg i) hk).mp ?_
  rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsq

/-- Side `0` of `amicableTriangleA` has length `9`. -/
@[simp, grind =]
theorem edgeLength_amicableTriangleA_zero : amicableTriangleA.toPolygon.edgeLength 0 = 9 := by
  refine triangle_edgeLength_eq_of_sq 0 9 (by norm_num) ?_
  change (amicableTriangleA.points 0 0 - amicableTriangleA.points 1 0) ^ 2 +
    (amicableTriangleA.points 0 1 - amicableTriangleA.points 1 1) ^ 2 = 9 ^ 2
  simp only [amicableTriangleA_zero, amicableTriangleA_one, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Side `1` of `amicableTriangleA` has length `15`. -/
@[simp, grind =]
theorem edgeLength_amicableTriangleA_one : amicableTriangleA.toPolygon.edgeLength 1 = 15 := by
  refine triangle_edgeLength_eq_of_sq 1 15 (by norm_num) ?_
  change (amicableTriangleA.points 1 0 - amicableTriangleA.points 2 0) ^ 2 +
    (amicableTriangleA.points 1 1 - amicableTriangleA.points 2 1) ^ 2 = 15 ^ 2
  simp only [amicableTriangleA_one, amicableTriangleA_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Side `2` of `amicableTriangleA` has length `12`. -/
@[simp, grind =]
theorem edgeLength_amicableTriangleA_two : amicableTriangleA.toPolygon.edgeLength 2 = 12 := by
  refine triangle_edgeLength_eq_of_sq 2 12 (by norm_num) ?_
  change (amicableTriangleA.points 2 0 - amicableTriangleA.points 0 0) ^ 2 +
    (amicableTriangleA.points 2 1 - amicableTriangleA.points 0 1) ^ 2 = 12 ^ 2
  simp only [amicableTriangleA_two, amicableTriangleA_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- The perimeter of `amicableTriangleA` equals `36`. -/
@[simp, grind =]
theorem perimeter_amicableTriangleA : amicableTriangleA.toPolygon.perimeter = 36 := by
  rw [Polygon.perimeter_def, Fin.sum_univ_three, edgeLength_amicableTriangleA_zero,
    edgeLength_amicableTriangleA_one, edgeLength_amicableTriangleA_two]
  norm_num

/-- The area of `amicableTriangleA` equals `54`. -/
@[simp, grind =]
theorem volume_amicableTriangleA : amicableTriangleA.volume = 54 := by
  rw [← Affine.Triangle.abs_signedArea_toPolygon_eq_volume EuclideanGeometry.stdPlaneOrientation,
    Polygon.signedArea_three]
  change |2⁻¹ * EuclideanGeometry.stdPlaneOrientation.areaForm
    (amicableTriangleA.points 1 -ᵥ amicableTriangleA.points 0)
    (amicableTriangleA.points 2 -ᵥ amicableTriangleA.points 0)| = 54
  simp only [vsub_eq_sub, amicableTriangleA_zero, amicableTriangleA_one, amicableTriangleA_two,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Side `0` of `amicableTriangleB` has length `25`. -/
@[simp, grind =]
theorem edgeLength_amicableTriangleB_zero : amicableTriangleB.toPolygon.edgeLength 0 = 25 := by
  refine triangle_edgeLength_eq_of_sq 0 25 (by norm_num) ?_
  change (amicableTriangleB.points 0 0 - amicableTriangleB.points 1 0) ^ 2 +
    (amicableTriangleB.points 0 1 - amicableTriangleB.points 1 1) ^ 2 = 25 ^ 2
  simp only [amicableTriangleB_zero, amicableTriangleB_one, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Side `1` of `amicableTriangleB` has length `3`. -/
@[simp, grind =]
theorem edgeLength_amicableTriangleB_one : amicableTriangleB.toPolygon.edgeLength 1 = 3 := by
  refine triangle_edgeLength_eq_of_sq 1 3 (by norm_num) ?_
  change (amicableTriangleB.points 1 0 - amicableTriangleB.points 2 0) ^ 2 +
    (amicableTriangleB.points 1 1 - amicableTriangleB.points 2 1) ^ 2 = 3 ^ 2
  simp only [amicableTriangleB_one, amicableTriangleB_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Side `2` of `amicableTriangleB` has length `26`. -/
@[simp, grind =]
theorem edgeLength_amicableTriangleB_two : amicableTriangleB.toPolygon.edgeLength 2 = 26 := by
  refine triangle_edgeLength_eq_of_sq 2 26 (by norm_num) ?_
  change (amicableTriangleB.points 2 0 - amicableTriangleB.points 0 0) ^ 2 +
    (amicableTriangleB.points 2 1 - amicableTriangleB.points 0 1) ^ 2 = 26 ^ 2
  simp only [amicableTriangleB_two, amicableTriangleB_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- The perimeter of `amicableTriangleB` equals `54`. -/
@[simp, grind =]
theorem perimeter_amicableTriangleB : amicableTriangleB.toPolygon.perimeter = 54 := by
  rw [Polygon.perimeter_def, Fin.sum_univ_three, edgeLength_amicableTriangleB_zero,
    edgeLength_amicableTriangleB_one, edgeLength_amicableTriangleB_two]
  norm_num

/-- The area of `amicableTriangleB` equals `36`. -/
@[simp, grind =]
theorem volume_amicableTriangleB : amicableTriangleB.volume = 36 := by
  rw [← Affine.Triangle.abs_signedArea_toPolygon_eq_volume EuclideanGeometry.stdPlaneOrientation,
    Polygon.signedArea_three]
  change |2⁻¹ * EuclideanGeometry.stdPlaneOrientation.areaForm
    (amicableTriangleB.points 1 -ᵥ amicableTriangleB.points 0)
    (amicableTriangleB.points 2 -ᵥ amicableTriangleB.points 0)| = 36
  simp only [vsub_eq_sub, amicableTriangleB_zero, amicableTriangleB_one, amicableTriangleB_two,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- `amicableTriangleA` and `amicableTriangleB` form a pair of amicable lattice triangles. -/
theorem areAmicableTriangles_amicableTriangleA_amicableTriangleB :
    AreAmicableTriangles amicableTriangleA amicableTriangleB := by
  rw [areAmicableTriangles_iff, areCongruentTriangles_iff_side_multiset,
    triangleSideMultiset_def, triangleSideMultiset_def, edgeLength_amicableTriangleA_zero,
    edgeLength_amicableTriangleA_one, edgeLength_amicableTriangleA_two,
    edgeLength_amicableTriangleB_zero, edgeLength_amicableTriangleB_one,
    edgeLength_amicableTriangleB_two, volume_amicableTriangleA, volume_amicableTriangleB,
    perimeter_amicableTriangleA, perimeter_amicableTriangleB]
  refine ⟨fun h ↦ ?_, rfl, rfl⟩
  have hmem : (9 : ℝ) ∈ (↑[(25 : ℝ), 3, 26] : Multiset ℝ) :=
    h ▸ (by simp only [Multiset.mem_coe, List.mem_cons, true_or] :
      (9 : ℝ) ∈ (↑[(9 : ℝ), 15, 12] : Multiset ℝ))
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
  norm_num at hmem

/-- Sanity check: `amicableTriangleA` and `amicableTriangleB` are Heronian triangles via
`isHeronianTriangle_of_amicable_lattice_triangles`. -/
theorem isHeronianTriangle_amicableTriangleA_and_B :
    IsHeronianTriangle amicableTriangleA ∧ IsHeronianTriangle amicableTriangleB :=
  isHeronianTriangle_of_amicable_lattice_triangles
    isLatticeTriangle_amicableTriangleA
    isLatticeTriangle_amicableTriangleB
    areAmicableTriangles_amicableTriangleA_amicableTriangleB

/-- Sanity check: `latticeRectangle 1 34` has rational enclosed area. -/
theorem polygonArea_mem_rat_latticeRectangle_one_34 :
    polygonArea (latticeRectangle 1 34) ∈ Set.range (Rat.cast : ℚ → ℝ) :=
  polygonArea_mem_rat_of_isLatticePolygon
    isLatticeRectangle_one_34.1.isSimple isLatticeRectangle_one_34.2

/-- Sanity check: `latticeRectangle 1 34` has natural-number side lengths via
`integer_side_lengths_of_isLatticePolygon_of_perimeter_mem_rat`. -/
theorem integer_side_lengths_latticeRectangle_one_34 :
    ∀ i : Fin 4, ∃ k : ℕ, (latticeRectangle 1 34).edgeLength i = k :=
  integer_side_lengths_of_isLatticePolygon_of_perimeter_mem_rat
    isLatticeRectangle_one_34.2
    ⟨70, by rw [perimeter_latticeRectangle 1 34]; norm_num⟩

/-- Sanity check: `latticeRectangle 1 34` and `latticeRectangle 7 10` satisfy the natural-number
amicable rectangle system via `exists_nat_sides_of_amicable_lattice_rectangles`. -/
theorem exists_nat_sides_latticeRectangle_one_34_seven_10 :
    ∃ a b x y : ℕ,
      0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y ∧
      (latticeRectangle 1 34).edgeLength 0 = a ∧ (latticeRectangle 1 34).edgeLength 1 = b ∧
      (latticeRectangle 7 10).edgeLength 0 = x ∧ (latticeRectangle 7 10).edgeLength 1 = y ∧
      a * b = 2 * (x + y) ∧ 2 * (a + b) = x * y :=
  exists_nat_sides_of_amicable_lattice_rectangles
    isLatticeRectangle_one_34
    (isLatticeRectangle_latticeRectangle (by norm_num) (by norm_num))
    areAmicableRectangles_one_34_seven_10

end ConcreteWitnesses

end Papers.arxiv_2503_20458
