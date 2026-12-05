module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Green, Yadunand Sreelesh, Saanvi
   Arora, "Enumeration formulas for (3, 6)-fullerenes", arXiv:2501.09170 (v3),
   https://arxiv.org/abs/2501.09170, DOI: https://doi.org/10.61091/ars167-01. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Regular Hexagonal Tiling of the Euclidean Plane and Its Isometries

This module formalizes the regular hexagonal tiling of the Euclidean plane of side length `1`
and the Euclidean isometries used in Sections 2, 3, 5, and 6 of Green, Sreelesh, and Arora
(`arXiv:2501.09170v3`) to represent `(3, 6)`-fullerenes as orbifold quotients and analyze 3-fold
rotational and mirror symmetries.

## Main Definitions

- `Plane`: the two-dimensional Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
- `HexCoord`: axial integer coordinates `(u, v) : ℤ × ℤ` indexing hexagon centers, where
  `(0, 1)` steps due North by `√3` and `(1, 0)` steps 60 degrees clockwise from due North
  (SW to NE) by `√3`.
- `hexCenter`: embeds `HexCoord` into `Plane`.
- `HexGridVertex`, `hexVertexPoint`, `hexGridGraph`: the vertices of the side-length-`1` regular
  hexagonal tiling (two sublattice vertices per fundamental cell) and its 3-regular unit-distance
  adjacency graph.
- `hexTranslate`, `hexHalfTurn`, `hexRot60`, `hexRot120`, `hexReflectVertical`: concrete
  Euclidean isometries `Plane ≃ᵢ Plane` preserving the hexagon center lattice and inducing
  graph automorphisms of `hexGridGraph`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2501_09170

/-! ### Euclidean Plane, Axial Coordinates, and Hexagon Centers -/

/-- The two-dimensional Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Axial integer coordinates `(u, v)` indexing the hexagons of the regular hexagonal tiling,
where `(0, 1)` points due North and `(1, 0)` points 60 degrees clockwise from due North. -/
abbrev HexCoord := ℤ × ℤ

/-- Construct a point in `Plane` from its horizontal and vertical Cartesian coordinates. -/
noncomputable def mkPlane (x y : ℝ) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x else y)

@[simp]
theorem mkPlane_apply_zero (x y : ℝ) : mkPlane x y 0 = x := rfl

@[simp]
theorem mkPlane_apply_one (x y : ℝ) : mkPlane x y 1 = y := rfl

/-- Lattice step due North between adjacent hexagon centers in a vertical column. -/
noncomputable def hexAxisN : Plane := mkPlane 0 (Real.sqrt 3)

/-- Lattice step 60 degrees clockwise from due North (SW to NE) between adjacent hexagon
centers. -/
noncomputable def hexAxisNE : Plane := mkPlane (3 / 2) (Real.sqrt 3 / 2)

/-- Center in `Plane` of the regular hexagon with axial coordinates `c = (u, v)`. -/
noncomputable def hexCenter (c : HexCoord) : Plane :=
  (c.1 : ℝ) • hexAxisNE + (c.2 : ℝ) • hexAxisN

@[simp]
theorem hexAxisN_apply_zero : hexAxisN 0 = 0 := rfl

@[simp]
theorem hexAxisN_apply_one : hexAxisN 1 = Real.sqrt 3 := rfl

@[simp]
theorem hexAxisNE_apply_zero : hexAxisNE 0 = 3 / 2 := rfl

@[simp]
theorem hexAxisNE_apply_one : hexAxisNE 1 = Real.sqrt 3 / 2 := rfl

@[simp]
theorem hexCenter_apply_zero (c : HexCoord) :
    hexCenter c 0 = (3 / 2 : ℝ) * (c.1 : ℝ) := by
  simp [hexCenter]
  ring

@[simp]
theorem hexCenter_apply_one (c : HexCoord) :
    hexCenter c 1 = (Real.sqrt 3 / 2 : ℝ) * (c.1 : ℝ) + Real.sqrt 3 * (c.2 : ℝ) := by
  simp [hexCenter]
  ring

@[simp]
theorem hexCenter_zero : hexCenter (0, 0) = 0 := by
  simp [hexCenter]

theorem hexCenter_add (c₁ c₂ : HexCoord) :
    hexCenter (c₁.1 + c₂.1, c₁.2 + c₂.2) = hexCenter c₁ + hexCenter c₂ := by
  ext i
  fin_cases i <;> simp <;> ring

theorem hexCenter_sub (c₁ c₂ : HexCoord) :
    hexCenter (c₁.1 - c₂.1, c₁.2 - c₂.2) = hexCenter c₁ - hexCenter c₂ := by
  ext i
  fin_cases i <;> simp <;> ring

theorem hexCenter_neg (c : HexCoord) :
    hexCenter (-c.1, -c.2) = -hexCenter c := by
  ext i
  fin_cases i
  · simp
  · simp; ring

theorem hexCenter_smul_int (n : ℤ) (c : HexCoord) :
    hexCenter (n * c.1, n * c.2) = n • hexCenter c := by
  ext i
  fin_cases i
  · simp; ring
  · simp; ring

/-- Distinct axial coordinates determine distinct hexagon centers in `Plane`. -/
theorem hexCenter_injective : Function.Injective hexCenter := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  have h0 : hexCenter (u₁, v₁) 0 = hexCenter (u₂, v₂) 0 := congrArg (fun p => p 0) h
  have h1 : hexCenter (u₁, v₁) 1 = hexCenter (u₂, v₂) 1 := congrArg (fun p => p 1) h
  simp only [hexCenter_apply_zero, hexCenter_apply_one] at h0 h1
  have huR : (u₁ : ℝ) = (u₂ : ℝ) := by linarith
  have hu : u₁ = u₂ := Int.cast_injective huR
  rw [huR] at h1
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have hvR : (v₁ : ℝ) = (v₂ : ℝ) := mul_left_cancel₀ hsqrt (by linarith)
  have hv : v₁ = v₂ := Int.cast_injective hvR
  exact Prod.ext hu hv

/-- Exact squared Euclidean norm of `hexCenter c` in terms of its axial coordinates. -/
theorem norm_sq_hexCenter (c : HexCoord) :
    ‖hexCenter c‖ ^ 2 = 3 * ((c.1 : ℝ) ^ 2 + (c.1 : ℝ) * (c.2 : ℝ) + (c.2 : ℝ) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [hexCenter_apply_zero, hexCenter_apply_one]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    ((3 / 2 : ℝ) * (c.1 : ℝ)) ^ 2 +
        ((Real.sqrt 3 / 2 : ℝ) * (c.1 : ℝ) + Real.sqrt 3 * (c.2 : ℝ)) ^ 2
      = (9 / 4 : ℝ) * (c.1 : ℝ) ^ 2 +
          Real.sqrt 3 ^ 2 * ((1 / 4 : ℝ) * (c.1 : ℝ) ^ 2 +
            (c.1 : ℝ) * (c.2 : ℝ) + (c.2 : ℝ) ^ 2) := by ring
    _ = 3 * ((c.1 : ℝ) ^ 2 + (c.1 : ℝ) * (c.2 : ℝ) + (c.2 : ℝ) ^ 2) := by
          rw [hsq]
          ring

/-- No hexagon center lies at unit distance from the origin. -/
theorem norm_sq_hexCenter_ne_one (c : HexCoord) : ‖hexCenter c‖ ^ 2 ≠ 1 := by
  rw [norm_sq_hexCenter]
  intro h
  have hZ : (3 : ℤ) * (c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2) = 1 := by
    exact_mod_cast h
  omega

/-! ### Vertices and 3-Regular Graph of the Hexagonal Tiling -/

/-- Northeast vertex offset `(1/2, √3/2)` relative to a hexagon center. -/
noncomputable def hexVertexOffset0 : Plane := mkPlane (1 / 2) (Real.sqrt 3 / 2)

/-- Northwest vertex offset `(-1/2, √3/2)` relative to a hexagon center. -/
noncomputable def hexVertexOffset1 : Plane := mkPlane (-1 / 2) (Real.sqrt 3 / 2)

@[simp]
theorem hexVertexOffset0_apply_zero : hexVertexOffset0 0 = 1 / 2 := rfl

@[simp]
theorem hexVertexOffset0_apply_one : hexVertexOffset0 1 = Real.sqrt 3 / 2 := rfl

@[simp]
theorem hexVertexOffset1_apply_zero : hexVertexOffset1 0 = -1 / 2 := rfl

@[simp]
theorem hexVertexOffset1_apply_one : hexVertexOffset1 1 = Real.sqrt 3 / 2 := rfl

theorem norm_sq_hexVertexOffset0 : ‖hexVertexOffset0‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [hexVertexOffset0_apply_zero, hexVertexOffset0_apply_one]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2 : ℝ) ^ 2 = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
    _ = 1 := by rw [hsq]; norm_num

theorem norm_hexVertexOffset0 : ‖hexVertexOffset0‖ = 1 := by
  have h := norm_sq_hexVertexOffset0
  nlinarith [norm_nonneg hexVertexOffset0]

theorem norm_sq_hexVertexOffset1 : ‖hexVertexOffset1‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [hexVertexOffset1_apply_zero, hexVertexOffset1_apply_one]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2 : ℝ) ^ 2 = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
    _ = 1 := by rw [hsq]; norm_num

theorem norm_hexVertexOffset1 : ‖hexVertexOffset1‖ = 1 := by
  have h := norm_sq_hexVertexOffset1
  nlinarith [norm_nonneg hexVertexOffset1]

/-- Combinatorial vertex index `(c, b)` of the hexagonal tiling: `false` selects the NE vertex
`hexCenter c + (1/2, √3/2)` and `true` selects the NW vertex `hexCenter c + (-1/2, √3/2)`. -/
abbrev HexGridVertex := HexCoord × Bool

/-- Embedding of `HexGridVertex` as the vertices of the regular hexagonal tiling in `Plane`. -/
noncomputable def hexVertexPoint (v : HexGridVertex) : Plane :=
  hexCenter v.1 + if v.2 then hexVertexOffset1 else hexVertexOffset0

@[simp]
theorem hexVertexPoint_false (c : HexCoord) :
    hexVertexPoint (c, false) = hexCenter c + hexVertexOffset0 := rfl

@[simp]
theorem hexVertexPoint_true (c : HexCoord) :
    hexVertexPoint (c, true) = hexCenter c + hexVertexOffset1 := rfl

@[simp]
theorem hexVertexPoint_apply_zero (v : HexGridVertex) :
    hexVertexPoint v 0 = (3 / 2 : ℝ) * (v.1.1 : ℝ) + if v.2 then -1 / 2 else 1 / 2 := by
  cases hb : v.2 <;> simp [hexVertexPoint, hb]

@[simp]
theorem hexVertexPoint_apply_one (v : HexGridVertex) :
    hexVertexPoint v 1 =
      (Real.sqrt 3 / 2 : ℝ) * (v.1.1 : ℝ) + Real.sqrt 3 * (v.1.2 : ℝ) + Real.sqrt 3 / 2 := by
  cases hb : v.2 <;> simp [hexVertexPoint, hb]

/-- Distinct `HexGridVertex` indices map to distinct points of `Plane`. -/
theorem hexVertexPoint_injective : Function.Injective hexVertexPoint := by
  intro ⟨⟨u₁, v₁⟩, b₁⟩ ⟨⟨u₂, v₂⟩, b₂⟩ h
  have h0 : hexVertexPoint ((u₁, v₁), b₁) 0 = hexVertexPoint ((u₂, v₂), b₂) 0 :=
    congrArg (fun p => p 0) h
  have h1 : hexVertexPoint ((u₁, v₁), b₁) 1 = hexVertexPoint ((u₂, v₂), b₂) 1 :=
    congrArg (fun p => p 1) h
  simp only [hexVertexPoint_apply_zero, hexVertexPoint_apply_one] at h0 h1
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at h0
      have hZ : (3 : ℤ) * u₁ + 1 = 3 * u₂ - 1 := by
        exact_mod_cast (show (3 : ℝ) * (u₁ : ℝ) + 1 = 3 * (u₂ : ℝ) - 1 by linarith)
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte] at h0
      have hZ : (3 : ℤ) * u₁ - 1 = 3 * u₂ + 1 := by
        exact_mod_cast (show (3 : ℝ) * (u₁ : ℝ) - 1 = 3 * (u₂ : ℝ) + 1 by linarith)
      omega
    · rfl
  subst hb
  have huR : (u₁ : ℝ) = (u₂ : ℝ) := by
    cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h0 <;> linarith
  have hu : u₁ = u₂ := Int.cast_injective huR
  rw [huR] at h1
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have hvR : (v₁ : ℝ) = (v₂ : ℝ) := mul_left_cancel₀ hsqrt (by linarith)
  have hv : v₁ = v₂ := Int.cast_injective hvR
  exact Prod.ext (Prod.ext hu hv) rfl

/-- Every vertex of the hexagonal tiling lies at Euclidean distance `1` from the center of its
associated fundamental hexagon. -/
theorem norm_hexVertexPoint_sub_hexCenter (v : HexGridVertex) :
    ‖hexVertexPoint v - hexCenter v.1‖ = 1 := by
  cases hb : v.2
  · simp [hexVertexPoint, hb, norm_hexVertexOffset0]
  · simp [hexVertexPoint, hb, norm_hexVertexOffset1]

/-- No hexagon center coincides with a vertex of the hexagonal tiling. -/
theorem hexCenter_ne_hexVertexPoint (w : HexCoord) (v : HexGridVertex) :
    hexCenter w ≠ hexVertexPoint v := by
  intro h
  have hdist : ‖hexVertexPoint v - hexCenter v.1‖ ^ 2 = 1 := by
    rw [norm_hexVertexPoint_sub_hexCenter, one_pow]
  rw [← h, ← hexCenter_sub] at hdist
  exact norm_sq_hexCenter_ne_one (w.1 - v.1.1, w.2 - v.1.2) hdist

/-- The canonical 3-regular infinite hexagonal grid graph on `HexGridVertex`, where two vertices
are adjacent iff their embeddings in `Plane` are at Euclidean distance `1`. -/
noncomputable def hexGridGraph : SimpleGraph HexGridVertex where
  Adj x y := ‖hexVertexPoint x - hexVertexPoint y‖ = 1
  symm := ⟨fun _ _ h => by rwa [norm_sub_rev]⟩
  loopless := ⟨fun x h => by simp at h⟩

private lemma norm_sq_hexVertexPoint_sub_eq_one_iff_false_true (c₁ c₂ : HexCoord) :
    ‖hexVertexPoint (c₁, false) - hexVertexPoint (c₂, true)‖ ^ 2 = 1 ↔
      c₂ = c₁ ∨ c₂ = (c₁.1 + 1, c₁.2) ∨ c₂ = (c₁.1 + 1, c₁.2 - 1) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, hexVertexPoint_apply_zero, hexVertexPoint_apply_one,
    Bool.false_eq_true, ↓reduceIte]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set du : ℤ := c₂.1 - c₁.1
  set dv : ℤ := c₂.2 - c₁.2
  have hdu : (du : ℝ) = (c₂.1 : ℝ) - (c₁.1 : ℝ) := by simp [du]
  have hdv : (dv : ℝ) = (c₂.2 : ℝ) - (c₁.2 : ℝ) := by simp [dv]
  have halg :
      ((3 / 2 : ℝ) * (c₁.1 : ℝ) + 1 / 2 - ((3 / 2 : ℝ) * (c₂.1 : ℝ) + -1 / 2)) ^ 2 +
        ((Real.sqrt 3 / 2 : ℝ) * (c₁.1 : ℝ) + Real.sqrt 3 * (c₁.2 : ℝ) + Real.sqrt 3 / 2 -
          ((Real.sqrt 3 / 2 : ℝ) * (c₂.1 : ℝ) + Real.sqrt 3 * (c₂.2 : ℝ) + Real.sqrt 3 / 2)) ^ 2 =
      ((3 * (du : ℝ) - 2) ^ 2 + 3 * ((du : ℝ) + 2 * (dv : ℝ)) ^ 2) / 4 := by
    calc
      ((3 / 2 : ℝ) * (c₁.1 : ℝ) + 1 / 2 - ((3 / 2 : ℝ) * (c₂.1 : ℝ) + -1 / 2)) ^ 2 +
          ((Real.sqrt 3 / 2 : ℝ) * (c₁.1 : ℝ) + Real.sqrt 3 * (c₁.2 : ℝ) + Real.sqrt 3 / 2 -
            ((Real.sqrt 3 / 2 : ℝ) * (c₂.1 : ℝ) + Real.sqrt 3 * (c₂.2 : ℝ) +
              Real.sqrt 3 / 2)) ^ 2
        = ((3 * (du : ℝ) - 2) ^ 2 +
            Real.sqrt 3 ^ 2 * ((du : ℝ) + 2 * (dv : ℝ)) ^ 2) / 4 := by
              rw [hdu, hdv]; ring
      _ = ((3 * (du : ℝ) - 2) ^ 2 + 3 * ((du : ℝ) + 2 * (dv : ℝ)) ^ 2) / 4 := by
            rw [hsq]
  rw [halg]
  constructor
  · intro h
    have hZ : (3 * du - 2) ^ 2 + 3 * (du + 2 * dv) ^ 2 = 4 := by
      exact_mod_cast (show ((3 * (du : ℝ) - 2) ^ 2 + 3 * ((du : ℝ) + 2 * (dv : ℝ)) ^ 2) = 4 by
        linarith)
    have hnonneg : 0 ≤ 3 * (du + 2 * dv) ^ 2 := by positivity
    have hsq_le : (3 * du - 2) ^ 2 ≤ 4 := by linarith
    have hlin_bounds : -2 ≤ 3 * du - 2 ∧ 3 * du - 2 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    rcases c₁ with ⟨u₁, v₁⟩
    rcases c₂ with ⟨u₂, v₂⟩
    dsimp [du, dv] at hZ hlin_bounds
    have hu_cases : u₂ = u₁ ∨ u₂ = u₁ + 1 := by omega
    rcases hu_cases with rfl | rfl
    · left
      have hv_sq : (v₂ - v₁) ^ 2 = 0 := by nlinarith
      have hv_eq : v₂ = v₁ := by nlinarith
      rw [hv_eq]
    · right
      have hv_sq : (1 + 2 * (v₂ - v₁)) ^ 2 = 1 := by nlinarith
      have hv_lin : 1 + 2 * (v₂ - v₁) = 1 ∨ 1 + 2 * (v₂ - v₁) = -1 := by
        have hfac : (1 + 2 * (v₂ - v₁) - 1) * (1 + 2 * (v₂ - v₁) + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; omega
        · right; omega
      rcases hv_lin with h1 | h2
      · left; congr 1; omega
      · right; congr 1; omega
  · rintro (rfl | rfl | rfl)
    · simp [du, dv]; norm_num
    · simp [du, dv]; norm_num
    · simp [du, dv]; norm_num

/-- Combinatorial characterization of adjacency in `hexGridGraph`: each vertex has degree `3`. -/
theorem hexGridGraph_adj_iff (x y : HexGridVertex) :
    hexGridGraph.Adj x y ↔
      (x.2 = false ∧ y.2 = true ∧
        (y.1 = x.1 ∨ y.1 = (x.1.1 + 1, x.1.2) ∨ y.1 = (x.1.1 + 1, x.1.2 - 1))) ∨
      (x.2 = true ∧ y.2 = false ∧
        (y.1 = x.1 ∨ y.1 = (x.1.1 - 1, x.1.2) ∨ y.1 = (x.1.1 - 1, x.1.2 + 1))) := by
  dsimp [hexGridGraph]
  have hsq_iff : ‖hexVertexPoint x - hexVertexPoint y‖ = 1 ↔
      ‖hexVertexPoint x - hexVertexPoint y‖ ^ 2 = 1 := by
    constructor
    · intro h; rw [h, one_pow]
    · intro h; nlinarith [norm_nonneg (hexVertexPoint x - hexVertexPoint y)]
  rw [hsq_iff]
  rcases x with ⟨c₁, b₁⟩
  rcases y with ⟨c₂, b₂⟩
  cases b₁ <;> cases b₂
  · simp only [Bool.false_eq_true, false_and, true_and, or_false]
    rw [iff_false]
    have hdiff : hexVertexPoint (c₁, false) - hexVertexPoint (c₂, false) =
        hexCenter (c₁.1 - c₂.1, c₁.2 - c₂.2) := by
      rw [hexVertexPoint_false, hexVertexPoint_false, hexCenter_sub]
      abel
    rw [hdiff]
    exact norm_sq_hexCenter_ne_one _
  · simp only [Bool.false_eq_true, false_and, or_false, true_and]
    exact norm_sq_hexVertexPoint_sub_eq_one_iff_false_true c₁ c₂
  · simp only [Bool.true_eq_false, false_and, false_or, true_and]
    rw [norm_sub_rev, norm_sq_hexVertexPoint_sub_eq_one_iff_false_true c₂ c₁]
    rcases c₁ with ⟨u₁, v₁⟩
    rcases c₂ with ⟨u₂, v₂⟩
    constructor
    · rintro (h | h | h)
      · left; exact h.symm
      · right; left
        have hu : u₁ = u₂ + 1 := congrArg Prod.fst h
        have hv : v₁ = v₂ := congrArg Prod.snd h
        ext <;> simp <;> omega
      · right; right
        have hu : u₁ = u₂ + 1 := congrArg Prod.fst h
        have hv : v₁ = v₂ - 1 := congrArg Prod.snd h
        ext <;> simp <;> omega
    · rintro (h | h | h)
      · left; exact h.symm
      · right; left
        have hu : u₂ = u₁ - 1 := congrArg Prod.fst h
        have hv : v₂ = v₁ := congrArg Prod.snd h
        ext <;> simp <;> omega
      · right; right
        have hu : u₂ = u₁ - 1 := congrArg Prod.fst h
        have hv : v₂ = v₁ + 1 := congrArg Prod.snd h
        ext <;> simp <;> omega
  · simp only [Bool.true_eq_false, false_and, and_false, or_false]
    rw [iff_false]
    have hdiff : hexVertexPoint (c₁, true) - hexVertexPoint (c₂, true) =
        hexCenter (c₁.1 - c₂.1, c₁.2 - c₂.2) := by
      rw [hexVertexPoint_true, hexVertexPoint_true, hexCenter_sub]
      abel
    rw [hdiff]
    exact norm_sq_hexCenter_ne_one _

/-- Any Euclidean isometry of `Plane` intertwined with a bijection of `HexGridVertex` induces a
graph automorphism of `hexGridGraph`. -/
noncomputable def hexGridGraphIsoOfEquiv (φ : Plane ≃ᵢ Plane) (e : HexGridVertex ≃ HexGridVertex)
    (he : ∀ v : HexGridVertex, φ (hexVertexPoint v) = hexVertexPoint (e v)) :
    hexGridGraph ≃g hexGridGraph where
  toEquiv := e
  map_rel_iff' {x y} := by
    dsimp [hexGridGraph]
    rw [← he x, ← he y, ← dist_eq_norm, ← dist_eq_norm, φ.dist_eq]

@[simp]
theorem hexGridGraphIsoOfEquiv_apply (φ : Plane ≃ᵢ Plane) (e : HexGridVertex ≃ HexGridVertex)
    (he : ∀ v : HexGridVertex, φ (hexVertexPoint v) = hexVertexPoint (e v)) (v : HexGridVertex) :
    hexGridGraphIsoOfEquiv φ e he v = e v := rfl

@[simp]
theorem hexGridGraphIsoOfEquiv_symm_apply (φ : Plane ≃ᵢ Plane) (e : HexGridVertex ≃ HexGridVertex)
    (he : ∀ v : HexGridVertex, φ (hexVertexPoint v) = hexVertexPoint (e v)) (v : HexGridVertex) :
    (hexGridGraphIsoOfEquiv φ e he).symm v = e.symm v := rfl

/-! ### Euclidean Isometries Preserving the Hexagonal Tiling -/

/-- A bijection `e : Plane ≃ Plane` preserving squared coordinate differences is an
isometry. -/
theorem isometry_of_coord_norm_sq (e : Plane ≃ Plane)
    (h : ∀ x y : Plane,
      (e x 0 - e y 0) ^ 2 + (e x 1 - e y 1) ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :
    Isometry e :=
  Isometry.of_dist_eq fun x y => by
    change dist (e x) (e y) = dist x y
    have hsq : dist (e x) (e y) ^ 2 = dist x y ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simpa [Real.dist_eq] using h x y
    have h1 : 0 ≤ dist (e x) (e y) := dist_nonneg
    have h2 : 0 ≤ dist x y := dist_nonneg
    nlinarith

private lemma image_univ_eq_of_lifts {α β : Type*} (f : β → β) (g : α → β)
    (hfwd : ∀ a, ∃ a', f (g a) = g a') (hsurj : ∀ a, ∃ a', f (g a') = g a) :
    f '' (g '' Set.univ) = g '' Set.univ := by
  ext x
  simp only [Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact (hfwd a).imp fun _ h => h.symm
  · rintro ⟨a, rfl⟩; obtain ⟨a', ha'⟩ := hsurj a; exact ⟨g a', ⟨a', rfl⟩, ha'⟩

private lemma bijOn_of_image_eq (φ : Plane ≃ᵢ Plane) {α : Type*} (g : α → Plane)
    (him : φ '' (g '' Set.univ) = g '' Set.univ) :
    Set.BijOn φ (g '' Set.univ) (g '' Set.univ) :=
  ⟨fun _ hx => him ▸ Set.mem_image_of_mem _ hx, φ.injective.injOn, him.ge⟩

/-! #### 1. Lattice Translations -/

/-- Lattice translation `x ↦ x + hexCenter w` of `Plane`. -/
noncomputable def hexTranslate (w : HexCoord) : Plane ≃ᵢ Plane where
  toEquiv := Equiv.addRight (hexCenter w)
  isometry_toFun := isometry_of_coord_norm_sq (Equiv.addRight (hexCenter w)) fun x y => by
    simp only [Equiv.coe_addRight, PiLp.add_apply]
    ring

@[simp]
theorem hexTranslate_apply (w : HexCoord) (x : Plane) :
    hexTranslate w x = x + hexCenter w := rfl

@[simp]
theorem hexTranslate_symm_apply (w : HexCoord) (x : Plane) :
    (hexTranslate w).symm x = x - hexCenter w :=
  sub_eq_add_neg x (hexCenter w)

theorem hexTranslate_hexCenter (w c : HexCoord) :
    hexTranslate w (hexCenter c) = hexCenter (c.1 + w.1, c.2 + w.2) := by
  rw [hexTranslate_apply, hexCenter_add]

theorem hexTranslate_image_hexCenter (w : HexCoord) :
    hexTranslate w '' (hexCenter '' Set.univ) = hexCenter '' Set.univ :=
  image_univ_eq_of_lifts (hexTranslate w) hexCenter
    (fun c => ⟨(c.1 + w.1, c.2 + w.2), hexTranslate_hexCenter w c⟩)
    (fun c => ⟨(c.1 - w.1, c.2 - w.2), by
      rw [hexTranslate_hexCenter]; congr 1; ext <;> simp⟩)

theorem hexTranslate_bijOn_hexCenter (w : HexCoord) :
    Set.BijOn (hexTranslate w) (hexCenter '' Set.univ) (hexCenter '' Set.univ) :=
  bijOn_of_image_eq (hexTranslate w) hexCenter (hexTranslate_image_hexCenter w)

theorem hexTranslate_hexVertexPoint (w : HexCoord) (v : HexGridVertex) :
    hexTranslate w (hexVertexPoint v) = hexVertexPoint ((v.1.1 + w.1, v.1.2 + w.2), v.2) := by
  cases hb : v.2 <;>
    simp [hexTranslate_apply, hexVertexPoint, hb, hexCenter_add, add_comm, add_left_comm]

theorem hexTranslate_image_hexVertexPoint (w : HexCoord) :
    hexTranslate w '' (hexVertexPoint '' Set.univ) = hexVertexPoint '' Set.univ :=
  image_univ_eq_of_lifts (hexTranslate w) hexVertexPoint
    (fun v => ⟨((v.1.1 + w.1, v.1.2 + w.2), v.2), hexTranslate_hexVertexPoint w v⟩)
    (fun v => ⟨((v.1.1 - w.1, v.1.2 - w.2), v.2), by
      rw [hexTranslate_hexVertexPoint]; congr 1; ext <;> simp⟩)

/-- Graph automorphism of `hexGridGraph` induced by `hexTranslate w`. -/
noncomputable def hexTranslateGraphIso (w : HexCoord) : hexGridGraph ≃g hexGridGraph :=
  hexGridGraphIsoOfEquiv (hexTranslate w)
    { toFun := fun v => ((v.1.1 + w.1, v.1.2 + w.2), v.2)
      invFun := fun v => ((v.1.1 - w.1, v.1.2 - w.2), v.2)
      left_inv := fun v => by ext <;> simp
      right_inv := fun v => by ext <;> simp }
    (hexTranslate_hexVertexPoint w)

/-! #### 2. 180-Degree Rotations (Half-Turns) Around Hexagon Centers -/

/-- Underlying bijection of `Plane` for the 180-degree rotation around `hexCenter w`. -/
noncomputable def hexHalfTurnEquiv (w : HexCoord) : Plane ≃ Plane where
  toFun x := (2 : ℝ) • hexCenter w - x
  invFun x := (2 : ℝ) • hexCenter w - x
  left_inv x := sub_sub_cancel ((2 : ℝ) • hexCenter w) x
  right_inv x := sub_sub_cancel ((2 : ℝ) • hexCenter w) x

/-- 180-degree rotation `x ↦ 2 • hexCenter w - x` around the center of hexagon `w`. -/
noncomputable def hexHalfTurn (w : HexCoord) : Plane ≃ᵢ Plane where
  toEquiv := hexHalfTurnEquiv w
  isometry_toFun := isometry_of_coord_norm_sq (hexHalfTurnEquiv w) fun x y => by
    simp only [hexHalfTurnEquiv, Equiv.coe_fn_mk, PiLp.sub_apply, PiLp.smul_apply]
    ring

@[simp]
theorem hexHalfTurn_apply (w : HexCoord) (x : Plane) :
    hexHalfTurn w x = (2 : ℝ) • hexCenter w - x := rfl

theorem hexHalfTurn_involutive (w : HexCoord) : Function.Involutive (hexHalfTurn w) :=
  fun x => sub_sub_cancel ((2 : ℝ) • hexCenter w) x

@[simp]
theorem hexHalfTurn_symm (w : HexCoord) : (hexHalfTurn w).symm = hexHalfTurn w := rfl

theorem hexHalfTurn_hexCenter (w c : HexCoord) :
    hexHalfTurn w (hexCenter c) = hexCenter (2 * w.1 - c.1, 2 * w.2 - c.2) := by
  ext i
  fin_cases i <;> simp <;> ring

theorem hexHalfTurn_image_hexCenter (w : HexCoord) :
    hexHalfTurn w '' (hexCenter '' Set.univ) = hexCenter '' Set.univ :=
  image_univ_eq_of_lifts (hexHalfTurn w) hexCenter
    (fun c => ⟨(2 * w.1 - c.1, 2 * w.2 - c.2), hexHalfTurn_hexCenter w c⟩)
    (fun c => ⟨(2 * w.1 - c.1, 2 * w.2 - c.2), by
      rw [hexHalfTurn_hexCenter]; congr 1; ext <;> simp⟩)

theorem hexHalfTurn_bijOn_hexCenter (w : HexCoord) :
    Set.BijOn (hexHalfTurn w) (hexCenter '' Set.univ) (hexCenter '' Set.univ) :=
  bijOn_of_image_eq (hexHalfTurn w) hexCenter (hexHalfTurn_image_hexCenter w)

theorem hexHalfTurn_hexVertexPoint (w : HexCoord) (v : HexGridVertex) :
    hexHalfTurn w (hexVertexPoint v) =
      hexVertexPoint ((2 * w.1 - v.1.1, 2 * w.2 - v.1.2 - 1), !v.2) := by
  rcases v with ⟨⟨u, k⟩, b⟩
  cases b <;> ext i <;> fin_cases i <;> simp <;> ring

theorem hexHalfTurn_image_hexVertexPoint (w : HexCoord) :
    hexHalfTurn w '' (hexVertexPoint '' Set.univ) = hexVertexPoint '' Set.univ :=
  image_univ_eq_of_lifts (hexHalfTurn w) hexVertexPoint
    (fun v => ⟨_, hexHalfTurn_hexVertexPoint w v⟩)
    (fun v => ⟨((2 * w.1 - v.1.1, 2 * w.2 - v.1.2 - 1), !v.2), by
      rw [hexHalfTurn_hexVertexPoint]; congr 1; ext <;> simp; omega⟩)

/-- Graph automorphism of `hexGridGraph` induced by the 180-degree rotation `hexHalfTurn w`. -/
noncomputable def hexHalfTurnGraphIso (w : HexCoord) : hexGridGraph ≃g hexGridGraph :=
  hexGridGraphIsoOfEquiv (hexHalfTurn w)
    { toFun := fun v => ((2 * w.1 - v.1.1, 2 * w.2 - v.1.2 - 1), !v.2)
      invFun := fun v => ((2 * w.1 - v.1.1, 2 * w.2 - v.1.2 - 1), !v.2)
      left_inv := fun v => by ext <;> simp; omega
      right_inv := fun v => by ext <;> simp; omega }
    (hexHalfTurn_hexVertexPoint w)

/-- The unique fixed point of `hexHalfTurn w` in `Plane` is `hexCenter w`. -/
theorem hexHalfTurn_fixedPoint_iff (w : HexCoord) (x : Plane) :
    hexHalfTurn w x = x ↔ x = hexCenter w := by
  constructor
  · intro h
    ext i
    have hi : ((2 : ℝ) • hexCenter w - x) i = x i := congrArg (fun p => p i) h
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi
    linarith
  · rintro rfl
    ext i
    simp only [hexHalfTurn_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- No 180-degree rotation around a hexagon center fixes any vertex of the hexagonal tiling. -/
theorem hexHalfTurn_no_fixedPoint_in_hexVertexPoint (w : HexCoord) {x : Plane}
    (hx : x ∈ hexVertexPoint '' Set.univ) :
    hexHalfTurn w x ≠ x := by
  intro hfix
  rw [hexHalfTurn_fixedPoint_iff] at hfix
  rcases hx with ⟨v, -, rfl⟩
  exact hexCenter_ne_hexVertexPoint w v hfix.symm

/-! #### 3. 60-Degree and 120-Degree Clockwise Rotations Around the Origin -/

/-- Underlying bijection of `Plane` for the 60-degree clockwise rotation around `(0, 0)`. -/
noncomputable def hexRot60Equiv : Plane ≃ Plane where
  toFun x := mkPlane
    ((1 / 2 : ℝ) * x 0 + (Real.sqrt 3 / 2 : ℝ) * x 1)
    (-(Real.sqrt 3 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1)
  invFun x := mkPlane
    ((1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2 : ℝ) * x 1)
    ((Real.sqrt 3 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1)
  left_inv x := by
    ext i
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, mkPlane_apply_zero, mkPlane_apply_one]
      calc
        _ = (1 / 4 + Real.sqrt 3 ^ 2 / 4) * x 0 := by ring
        _ = x 0 := by rw [hsq]; norm_num
    · simp only [Fin.mk_one, Fin.isValue, mkPlane_apply_zero, mkPlane_apply_one]
      calc
        _ = (1 / 4 + Real.sqrt 3 ^ 2 / 4) * x 1 := by ring
        _ = x 1 := by rw [hsq]; norm_num
  right_inv x := by
    ext i
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, mkPlane_apply_zero, mkPlane_apply_one]
      calc
        _ = (1 / 4 + Real.sqrt 3 ^ 2 / 4) * x 0 := by ring
        _ = x 0 := by rw [hsq]; norm_num
    · simp only [Fin.mk_one, Fin.isValue, mkPlane_apply_zero, mkPlane_apply_one]
      calc
        _ = (1 / 4 + Real.sqrt 3 ^ 2 / 4) * x 1 := by ring
        _ = x 1 := by rw [hsq]; norm_num

/-- 60-degree clockwise rotation around the origin `(0, 0)`, sending `hexAxisN ↦ hexAxisNE`
and `hexCenter (u, v) ↦ hexCenter (u + v, -u)`. -/
noncomputable def hexRot60 : Plane ≃ᵢ Plane where
  toEquiv := hexRot60Equiv
  isometry_toFun := isometry_of_coord_norm_sq hexRot60Equiv fun x y => by
    simp only [hexRot60Equiv, Equiv.coe_fn_mk, mkPlane_apply_zero, mkPlane_apply_one]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc
      ((1 / 2 : ℝ) * x 0 + Real.sqrt 3 / 2 * x 1 -
          ((1 / 2 : ℝ) * y 0 + Real.sqrt 3 / 2 * y 1)) ^ 2 +
        (-(Real.sqrt 3 / 2 : ℝ) * x 0 + 1 / 2 * x 1 -
          (-(Real.sqrt 3 / 2 : ℝ) * y 0 + 1 / 2 * y 1)) ^ 2
        = (1 / 4 + Real.sqrt 3 ^ 2 / 4) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
      _ = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by rw [hsq]; norm_num

@[simp]
theorem hexRot60_apply_zero (x : Plane) :
    hexRot60 x 0 = (1 / 2 : ℝ) * x 0 + (Real.sqrt 3 / 2 : ℝ) * x 1 := rfl

@[simp]
theorem hexRot60_apply_one (x : Plane) :
    hexRot60 x 1 = -(Real.sqrt 3 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1 := rfl

theorem hexRot60_hexAxisN : hexRot60 hexAxisN = hexAxisNE := by
  ext i
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> simp <;> linarith

theorem hexRot60_hexAxisNE : hexRot60 hexAxisNE = hexAxisNE - hexAxisN := by
  ext i
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> simp <;> linarith

theorem hexRot60_hexCenter (c : HexCoord) :
    hexRot60 (hexCenter c) = hexCenter (c.1 + c.2, -c.1) := by
  ext i
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, hexRot60_apply_zero, hexCenter_apply_zero,
      hexCenter_apply_one, Int.cast_add]
    calc
      _ = (3 / 4 + Real.sqrt 3 ^ 2 / 4) * (c.1 : ℝ) +
            (Real.sqrt 3 ^ 2 / 2) * (c.2 : ℝ) := by ring
      _ = _ := by rw [hsq]; ring
  · simp only [Fin.mk_one, Fin.isValue, hexRot60_apply_one, hexCenter_apply_zero,
      hexCenter_apply_one, Int.cast_add, Int.cast_neg]
    ring

theorem hexRot60_symm_hexCenter (c : HexCoord) :
    hexRot60.symm (hexCenter c) = hexCenter (-c.2, c.1 + c.2) := by
  apply hexRot60.injective
  rw [hexRot60.apply_symm_apply, hexRot60_hexCenter]
  congr 1
  ext <;> simp

theorem hexRot60_image_hexCenter :
    hexRot60 '' (hexCenter '' Set.univ) = hexCenter '' Set.univ :=
  image_univ_eq_of_lifts hexRot60 hexCenter
    (fun c => ⟨(c.1 + c.2, -c.1), hexRot60_hexCenter c⟩)
    (fun c => ⟨(-c.2, c.1 + c.2), by
      rw [hexRot60_hexCenter]; congr 1; ext <;> simp⟩)

theorem hexRot60_bijOn_hexCenter :
    Set.BijOn hexRot60 (hexCenter '' Set.univ) (hexCenter '' Set.univ) :=
  bijOn_of_image_eq hexRot60 hexCenter hexRot60_image_hexCenter

theorem hexRot60_hexVertexPoint_false (c : HexCoord) :
    hexRot60 (hexVertexPoint (c, false)) = hexVertexPoint ((c.1 + c.2 + 1, -c.1 - 1), true) := by
  ext i
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, hexRot60_apply_zero, hexVertexPoint_apply_zero,
      hexVertexPoint_apply_one, Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_one]
    calc
      _ = (3 / 4 + Real.sqrt 3 ^ 2 / 4) * (c.1 : ℝ) +
            (Real.sqrt 3 ^ 2 / 2) * (c.2 : ℝ) + (1 / 4 + Real.sqrt 3 ^ 2 / 4) := by ring
      _ = _ := by rw [hsq]; ring
  · simp only [Fin.mk_one, Fin.isValue, hexRot60_apply_one, hexVertexPoint_apply_zero,
      hexVertexPoint_apply_one, Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_one,
      Int.cast_sub, Int.cast_neg]
    ring

theorem hexRot60_hexVertexPoint_true (c : HexCoord) :
    hexRot60 (hexVertexPoint (c, true)) = hexVertexPoint ((c.1 + c.2, -c.1), false) := by
  ext i
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, hexRot60_apply_zero, hexVertexPoint_apply_zero,
      hexVertexPoint_apply_one, Bool.false_eq_true, ↓reduceIte, Int.cast_add]
    calc
      _ = (3 / 4 + Real.sqrt 3 ^ 2 / 4) * (c.1 : ℝ) +
            (Real.sqrt 3 ^ 2 / 2) * (c.2 : ℝ) + (-1 / 4 + Real.sqrt 3 ^ 2 / 4) := by ring
      _ = _ := by rw [hsq]; ring
  · simp only [Fin.mk_one, Fin.isValue, hexRot60_apply_one, hexVertexPoint_apply_zero,
      hexVertexPoint_apply_one, ↓reduceIte, Int.cast_add, Int.cast_neg]
    ring

theorem hexRot60_image_hexVertexPoint :
    hexRot60 '' (hexVertexPoint '' Set.univ) = hexVertexPoint '' Set.univ :=
  image_univ_eq_of_lifts hexRot60 hexVertexPoint
    (fun ⟨c, b⟩ => by
      cases b
      · exact ⟨_, hexRot60_hexVertexPoint_false c⟩
      · exact ⟨_, hexRot60_hexVertexPoint_true c⟩)
    (fun ⟨⟨u, k⟩, b⟩ => by
      cases b
      · exact ⟨((-k, u + k), true), by rw [hexRot60_hexVertexPoint_true]; congr 1; ext <;> simp⟩
      · exact ⟨((-k - 1, u + k), false), by
          rw [hexRot60_hexVertexPoint_false]; congr 1; ext <;> simp; omega⟩)

/-- Graph automorphism of `hexGridGraph` induced by the 60-degree clockwise rotation `hexRot60`. -/
noncomputable def hexRot60GraphIso : hexGridGraph ≃g hexGridGraph :=
  hexGridGraphIsoOfEquiv hexRot60
    { toFun := fun v =>
        if v.2 then ((v.1.1 + v.1.2, -v.1.1), false)
        else ((v.1.1 + v.1.2 + 1, -v.1.1 - 1), true)
      invFun := fun v =>
        if v.2 then ((-v.1.2 - 1, v.1.1 + v.1.2), false)
        else ((-v.1.2, v.1.1 + v.1.2), true)
      left_inv := fun ⟨⟨u, k⟩, b⟩ => by
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, and_true] <;>
          constructor <;> omega
      right_inv := fun ⟨⟨u, k⟩, b⟩ => by
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, and_true] <;>
          constructor <;> omega }
    (fun ⟨c, b⟩ => by
      cases b
      · exact hexRot60_hexVertexPoint_false c
      · exact hexRot60_hexVertexPoint_true c)

/-- 120-degree clockwise rotation around the origin `(0, 0)`, defined as `hexRot60.trans hexRot60`
and sending `hexCenter (u, v) ↦ hexCenter (v, -u - v)`. -/
noncomputable def hexRot120 : Plane ≃ᵢ Plane :=
  hexRot60.trans hexRot60

theorem hexRot120_hexCenter (c : HexCoord) :
    hexRot120 (hexCenter c) = hexCenter (c.2, -c.1 - c.2) := by
  simp only [hexRot120, IsometryEquiv.trans_apply, hexRot60_hexCenter]
  congr 1
  ext <;> simp
  omega

theorem hexRot120_trans_hexRot60 :
    hexRot120.trans hexRot60 = hexHalfTurn (0, 0) := by
  ext x i
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, hexRot120, IsometryEquiv.trans_apply,
      hexRot60_apply_zero, hexRot60_apply_one, hexHalfTurn_apply, hexCenter_zero, smul_zero,
      zero_sub, PiLp.neg_apply]
    calc
      _ = (1 / 8 - 3 / 8 * Real.sqrt 3 ^ 2) * x 0 +
            (3 / 8 - 1 / 8 * Real.sqrt 3 ^ 2) * Real.sqrt 3 * x 1 := by ring
      _ = _ := by rw [hsq]; ring
  · simp only [Fin.mk_one, Fin.isValue, hexRot120, IsometryEquiv.trans_apply,
      hexRot60_apply_zero, hexRot60_apply_one, hexHalfTurn_apply, hexCenter_zero, smul_zero,
      zero_sub, PiLp.neg_apply]
    calc
      _ = (1 / 8 - 3 / 8 * Real.sqrt 3 ^ 2) * x 1 +
            (-3 / 8 + 1 / 8 * Real.sqrt 3 ^ 2) * Real.sqrt 3 * x 0 := by ring
      _ = _ := by rw [hsq]; ring

theorem hexRot120_image_hexCenter :
    hexRot120 '' (hexCenter '' Set.univ) = hexCenter '' Set.univ := by
  have hcoe : (hexRot120 : Plane → Plane) = hexRot60 ∘ hexRot60 := rfl
  rw [hcoe, Set.image_comp, hexRot60_image_hexCenter, hexRot60_image_hexCenter]

theorem hexRot120_bijOn_hexCenter :
    Set.BijOn hexRot120 (hexCenter '' Set.univ) (hexCenter '' Set.univ) :=
  bijOn_of_image_eq hexRot120 hexCenter hexRot120_image_hexCenter

theorem hexRot120_image_hexVertexPoint :
    hexRot120 '' (hexVertexPoint '' Set.univ) = hexVertexPoint '' Set.univ := by
  have hcoe : (hexRot120 : Plane → Plane) = hexRot60 ∘ hexRot60 := rfl
  rw [hcoe, Set.image_comp, hexRot60_image_hexVertexPoint, hexRot60_image_hexVertexPoint]

/-- Graph automorphism of `hexGridGraph` induced by the 120-degree clockwise rotation
`hexRot120`. -/
noncomputable def hexRot120GraphIso : hexGridGraph ≃g hexGridGraph :=
  hexRot60GraphIso.trans hexRot60GraphIso

/-! #### 4. Vertical Mirror Reflection -/

/-- Underlying bijection of `Plane` for reflection across the vertical line `x₀ = 0`. -/
noncomputable def hexReflectVerticalEquiv : Plane ≃ Plane where
  toFun x := mkPlane (-x 0) (x 1)
  invFun x := mkPlane (-x 0) (x 1)
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

/-- Reflection across the vertical line `x₀ = 0` bisecting the spine column `u = 0`, sending
`hexCenter (u, v) ↦ hexCenter (-u, u + v)`. -/
noncomputable def hexReflectVertical : Plane ≃ᵢ Plane where
  toEquiv := hexReflectVerticalEquiv
  isometry_toFun := isometry_of_coord_norm_sq hexReflectVerticalEquiv fun x y => by
    simp only [hexReflectVerticalEquiv, Equiv.coe_fn_mk, mkPlane_apply_zero, mkPlane_apply_one]
    ring

@[simp]
theorem hexReflectVertical_apply_zero (x : Plane) :
    hexReflectVertical x 0 = -x 0 := rfl

@[simp]
theorem hexReflectVertical_apply_one (x : Plane) :
    hexReflectVertical x 1 = x 1 := rfl

theorem hexReflectVertical_involutive : Function.Involutive hexReflectVertical := by
  intro x
  ext i
  fin_cases i <;> simp

@[simp]
theorem hexReflectVertical_symm : hexReflectVertical.symm = hexReflectVertical := rfl

theorem hexReflectVertical_hexCenter (c : HexCoord) :
    hexReflectVertical (hexCenter c) = hexCenter (-c.1, c.1 + c.2) := by
  ext i
  fin_cases i <;> simp; ring

theorem hexReflectVertical_image_hexCenter :
    hexReflectVertical '' (hexCenter '' Set.univ) = hexCenter '' Set.univ :=
  image_univ_eq_of_lifts hexReflectVertical hexCenter
    (fun c => ⟨(-c.1, c.1 + c.2), hexReflectVertical_hexCenter c⟩)
    (fun c => ⟨(-c.1, c.1 + c.2), by
      rw [hexReflectVertical_hexCenter]; congr 1; ext <;> simp⟩)

theorem hexReflectVertical_bijOn_hexCenter :
    Set.BijOn hexReflectVertical (hexCenter '' Set.univ) (hexCenter '' Set.univ) :=
  bijOn_of_image_eq hexReflectVertical hexCenter hexReflectVertical_image_hexCenter

theorem hexReflectVertical_hexVertexPoint (v : HexGridVertex) :
    hexReflectVertical (hexVertexPoint v) =
      hexVertexPoint ((-v.1.1, v.1.1 + v.1.2), !v.2) := by
  rcases v with ⟨⟨u, k⟩, b⟩
  cases b <;> ext i <;> fin_cases i <;> simp <;> ring

theorem hexReflectVertical_image_hexVertexPoint :
    hexReflectVertical '' (hexVertexPoint '' Set.univ) = hexVertexPoint '' Set.univ :=
  image_univ_eq_of_lifts hexReflectVertical hexVertexPoint
    (fun v => ⟨_, hexReflectVertical_hexVertexPoint v⟩)
    (fun v => ⟨((-v.1.1, v.1.1 + v.1.2), !v.2), by
      rw [hexReflectVertical_hexVertexPoint]; congr 1; ext <;> simp⟩)

/-- Graph automorphism of `hexGridGraph` induced by the vertical reflection
`hexReflectVertical`. -/
noncomputable def hexReflectVerticalGraphIso : hexGridGraph ≃g hexGridGraph :=
  hexGridGraphIsoOfEquiv hexReflectVertical
    { toFun := fun v => ((-v.1.1, v.1.1 + v.1.2), !v.2)
      invFun := fun v => ((-v.1.1, v.1.1 + v.1.2), !v.2)
      left_inv := fun v => by ext <;> simp
      right_inv := fun v => by ext <;> simp }
    (hexReflectVertical_hexVertexPoint)

end Papers.arxiv_2501_09170

end
