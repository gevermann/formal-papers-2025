module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phapaengmuang Sukkasem, Supanut Chaidee,
   Watit Khokthong, "An Algorithm for Illuminating $n$ Nonoverlapping Circular Discs' Boundaries
   on the Plane with Application to Tree Stem Illumination Problem", arXiv:2503.20440,
   https://arxiv.org/abs/2503.20440, DOI:
   https://doi.org/10.2306/scienceasia1513-1874.2025.s018. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Polygon.Basic
public import Papers.arxiv_2503_20440.HalfPlaneDuality

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex Polygon Structure and 4-gon to 6-gon Bounds (`arXiv:2503.20440`)

This module proves the parallelogram observation (`main.tex:224`), **Lemma 3**
(`\Llabel{feasibleconvex}`, `main.tex:236-242`), and the structural bounds ($4 \le n \le 6$) of
**Theorem 2** (`main.tex:257-271`), reusing `Cslib.Polyhedra.IsHPolytope`,
`Cslib.Polyhedra.IsPolytope`, and `Mathlib`'s `Polygon`.

## Main results

* `slab_inter_slab_eq_parallelogram` and `slab_inter_slab_isPolytope`: the intersection of two
  slabs from three non-collinear nonoverlapping circular discs is a nondegenerate parallelogram.
* `feasibleRegion_isHPolytope` and `feasibleRegion_isPolytope` (**Lemma 3**): the feasible region
  is a compact convex polytope in `Plane`.
* `feasibleRegion_ncard_extremePoints_eq_activeFacets`: the number of vertices (extreme points) of
  `feasibleRegion C₁ C₂ C₃` equals the number of active (facet-defining) slab half-planes.
* `feasibleRegion_four_le_ncard_extremePoints_le_six` and
  `feasibleRegion_exists_polygon_four_to_six` (**Theorem 2** bounds): the feasible region of three
  pairwise nonoverlapping non-collinear circular discs has between 4 and 6 vertices, realized by a
  cyclic `Polygon Plane n` (`4 ≤ n ≤ 6`) with nondegenerate vertices whose convex hull equals
  `feasibleRegion C₁ C₂ C₃`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_20440

noncomputable section

/-! ### Six Half-Planes of `feasibleRegion` -/

/-- The six unit outward normals of the six half-planes defining `feasibleRegion C₁ C₂ C₃`:
indices `0, 1` for `slab C₁ C₂` (`+u₁₂, -u₁₂`), `2, 3` for `slab C₂ C₃` (`+u₂₃, -u₂₃`), and
`4, 5` for `slab C₃ C₁` (`+u₃₁, -u₃₁`). -/
def feasibleNormal (C₁ C₂ C₃ : CircularDisc) : Fin 6 → Plane
  | ⟨0, _⟩ => unitDir C₁.center C₂.center
  | ⟨1, _⟩ => -unitDir C₁.center C₂.center
  | ⟨2, _⟩ => unitDir C₂.center C₃.center
  | ⟨3, _⟩ => -unitDir C₂.center C₃.center
  | ⟨4, _⟩ => unitDir C₃.center C₁.center
  | ⟨5, _⟩ => -unitDir C₃.center C₁.center

/-- The six right-hand-side offsets `c i` such that `feasibleRegion C₁ C₂ C₃` equals
`{x | ∀ i : Fin 6, ⟪x, feasibleNormal C₁ C₂ C₃ i⟫ ≤ feasibleOffset C₁ C₂ C₃ i}`. -/
def feasibleOffset (C₁ C₂ C₃ : CircularDisc) : Fin 6 → ℝ
  | ⟨0, _⟩ => ⟪C₂.center, unitDir C₁.center C₂.center⟫ - C₂.radius
  | ⟨1, _⟩ => -(⟪C₁.center, unitDir C₁.center C₂.center⟫ + C₁.radius)
  | ⟨2, _⟩ => ⟪C₃.center, unitDir C₂.center C₃.center⟫ - C₃.radius
  | ⟨3, _⟩ => -(⟪C₂.center, unitDir C₂.center C₃.center⟫ + C₂.radius)
  | ⟨4, _⟩ => ⟪C₁.center, unitDir C₃.center C₁.center⟫ - C₁.radius
  | ⟨5, _⟩ => -(⟪C₃.center, unitDir C₃.center C₁.center⟫ + C₃.radius)

@[simp]
theorem feasibleNormal_zero (C₁ C₂ C₃ : CircularDisc) :
    feasibleNormal C₁ C₂ C₃ 0 = unitDir C₁.center C₂.center := by rfl

@[simp]
theorem feasibleNormal_one (C₁ C₂ C₃ : CircularDisc) :
    feasibleNormal C₁ C₂ C₃ 1 = -unitDir C₁.center C₂.center := by rfl

@[simp]
theorem feasibleNormal_two (C₁ C₂ C₃ : CircularDisc) :
    feasibleNormal C₁ C₂ C₃ 2 = unitDir C₂.center C₃.center := by rfl

@[simp]
theorem feasibleNormal_three (C₁ C₂ C₃ : CircularDisc) :
    feasibleNormal C₁ C₂ C₃ 3 = -unitDir C₂.center C₃.center := by rfl

@[simp]
theorem feasibleNormal_four (C₁ C₂ C₃ : CircularDisc) :
    feasibleNormal C₁ C₂ C₃ 4 = unitDir C₃.center C₁.center := by rfl

@[simp]
theorem feasibleNormal_five (C₁ C₂ C₃ : CircularDisc) :
    feasibleNormal C₁ C₂ C₃ 5 = -unitDir C₃.center C₁.center := by rfl

@[simp]
theorem feasibleOffset_zero (C₁ C₂ C₃ : CircularDisc) :
    feasibleOffset C₁ C₂ C₃ 0 = ⟪C₂.center, unitDir C₁.center C₂.center⟫ - C₂.radius := by rfl

@[simp]
theorem feasibleOffset_one (C₁ C₂ C₃ : CircularDisc) :
    feasibleOffset C₁ C₂ C₃ 1 = -(⟪C₁.center, unitDir C₁.center C₂.center⟫ + C₁.radius) := by rfl

@[simp]
theorem feasibleOffset_two (C₁ C₂ C₃ : CircularDisc) :
    feasibleOffset C₁ C₂ C₃ 2 = ⟪C₃.center, unitDir C₂.center C₃.center⟫ - C₃.radius := by rfl

@[simp]
theorem feasibleOffset_three (C₁ C₂ C₃ : CircularDisc) :
    feasibleOffset C₁ C₂ C₃ 3 = -(⟪C₂.center, unitDir C₂.center C₃.center⟫ + C₂.radius) := by rfl

@[simp]
theorem feasibleOffset_four (C₁ C₂ C₃ : CircularDisc) :
    feasibleOffset C₁ C₂ C₃ 4 = ⟪C₁.center, unitDir C₃.center C₁.center⟫ - C₁.radius := by rfl

@[simp]
theorem feasibleOffset_five (C₁ C₂ C₃ : CircularDisc) :
    feasibleOffset C₁ C₂ C₃ 5 = -(⟪C₃.center, unitDir C₃.center C₁.center⟫ + C₃.radius) := by rfl

/-- Exact 6-half-plane membership characterization of `feasibleRegion C₁ C₂ C₃`. -/
theorem mem_feasibleRegion_iff_fin6 {C₁ C₂ C₃ : CircularDisc}
    (h12 : C₁.center ≠ C₂.center) (h23 : C₂.center ≠ C₃.center) (h13 : C₁.center ≠ C₃.center)
    {x : Plane} :
    x ∈ feasibleRegion C₁ C₂ C₃ ↔
      ∀ i : Fin 6, ⟪x, feasibleNormal C₁ C₂ C₃ i⟫ ≤ feasibleOffset C₁ C₂ C₃ i := by
  rw [mem_feasibleRegion_iff, slab_comm C₁ C₃,
    mem_slab_inner_iff h12, mem_slab_inner_iff h23, mem_slab_inner_iff h13.symm]
  constructor
  · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩ i
    fin_cases i
    · exact h1b
    · simp only [feasibleNormal, feasibleOffset, inner_neg_right]; linarith
    · exact h2b
    · simp only [feasibleNormal, feasibleOffset, inner_neg_right]; linarith
    · exact h3b
    · simp only [feasibleNormal, feasibleOffset, inner_neg_right]; linarith
  · intro hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    have h3 := hall 3
    have h4 := hall 4
    have h5 := hall 5
    simp only [feasibleNormal_zero, feasibleOffset_zero, feasibleNormal_one, feasibleOffset_one,
      feasibleNormal_two, feasibleOffset_two, feasibleNormal_three, feasibleOffset_three,
      feasibleNormal_four, feasibleOffset_four, feasibleNormal_five, feasibleOffset_five,
      inner_neg_right] at h0 h1 h2 h3 h4 h5
    exact ⟨⟨by linarith, h0⟩, ⟨by linarith, h2⟩, ⟨by linarith, h4⟩⟩

/-- Every vector `feasibleNormal C₁ C₂ C₃ i` is a unit vector. -/
theorem norm_feasibleNormal {C₁ C₂ C₃ : CircularDisc}
    (h12 : C₁.center ≠ C₂.center) (h23 : C₂.center ≠ C₃.center) (h13 : C₁.center ≠ C₃.center)
    (i : Fin 6) : ‖feasibleNormal C₁ C₂ C₃ i‖ = 1 := by
  fin_cases i
  · exact norm_unitDir h12
  · simp only [feasibleNormal, norm_neg, norm_unitDir h12]
  · exact norm_unitDir h23
  · simp only [feasibleNormal, norm_neg, norm_unitDir h23]
  · exact norm_unitDir h13.symm
  · simp only [feasibleNormal, norm_neg, norm_unitDir h13.symm]

/-- Any two unit directions from distinct edges of a non-degenerate triangle have nonzero `det2`. -/
theorem det2_unitDir_edges_ne_zero {c₁ c₂ c₃ : Plane}
    (haff : AffineIndependent ℝ ![c₁, c₂, c₃]) :
    det2 (unitDir c₁ c₂) (unitDir c₂ c₃) ≠ 0 ∧
      det2 (unitDir c₂ c₃) (unitDir c₃ c₁) ≠ 0 ∧
      det2 (unitDir c₃ c₁) (unitDir c₁ c₂) ≠ 0 := by
  have h1 := det2_unitDir_ne_zero (affineIndependent_swap₁₂ haff)
  have h2 := det2_unitDir_ne_zero (affineIndependent_swap₁₂ (affineIndependent_cycle haff))
  have h3 := det2_unitDir_ne_zero (affineIndependent_swap₁₂
    (affineIndependent_cycle (affineIndependent_cycle haff)))
  rw [unitDir_symm c₁ c₂, det2_neg_left, neg_ne_zero] at h1
  rw [unitDir_symm c₂ c₃, det2_neg_left, neg_ne_zero] at h2
  rw [unitDir_symm c₃ c₁, det2_neg_left, neg_ne_zero] at h3
  exact ⟨h1, h2, h3⟩

/-- All six outward normals `feasibleNormal C₁ C₂ C₃ i` are pairwise distinct when the centers are
non-collinear. -/
theorem feasibleNormal_injective {C₁ C₂ C₃ : CircularDisc}
    (h12 : C₁.center ≠ C₂.center) (h23 : C₂.center ≠ C₃.center) (h13 : C₁.center ≠ C₃.center)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    Function.Injective (feasibleNormal C₁ C₂ C₃) := by
  obtain ⟨hd12, hd23, hd31⟩ := det2_unitDir_edges_ne_zero haff
  have hne_neg (u : Plane) (hu : ‖u‖ = 1) : u ≠ -u := by
    intro h
    have h2 : (2 : ℝ) • u = 0 := by
      have : u + u = 0 := by nth_rw 2 [h]; simp
      simpa [two_smul] using this
    have hu0 : u = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hu0, norm_zero] at hu
    norm_num at hu
  have hne_det {u v : Plane} (h : det2 u v ≠ 0) : u ≠ v ∧ u ≠ -v := by
    refine ⟨fun heq ↦ h (by rw [heq, det2_self]), fun heq ↦ h (by rw [heq, det2_neg_left,
      det2_self, neg_zero])⟩
  have hn12 := hne_det hd12
  have hn23 := hne_det hd23
  have hn31 := hne_det hd31
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [feasibleNormal] at hij
  all_goals first
    | rfl
    | exact absurd hij (hne_neg _ (norm_unitDir h12))
    | exact absurd hij.symm (hne_neg _ (norm_unitDir h12))
    | exact absurd hij (hne_neg _ (norm_unitDir h23))
    | exact absurd hij.symm (hne_neg _ (norm_unitDir h23))
    | exact absurd hij (hne_neg _ (norm_unitDir h13.symm))
    | exact absurd hij.symm (hne_neg _ (norm_unitDir h13.symm))
    | exact absurd hij hn12.1
    | exact absurd hij hn12.2
    | exact absurd hij.symm hn12.1
    | exact absurd hij.symm hn12.2
    | exact absurd (neg_inj.mp hij) hn12.1
    | exact absurd (neg_inj.mp hij).symm hn12.1
    | exact absurd (neg_eq_iff_eq_neg.mp hij) hn12.2
    | exact absurd (neg_eq_iff_eq_neg.mp hij.symm) hn12.2
    | exact absurd hij hn23.1
    | exact absurd hij hn23.2
    | exact absurd hij.symm hn23.1
    | exact absurd hij.symm hn23.2
    | exact absurd (neg_inj.mp hij) hn23.1
    | exact absurd (neg_inj.mp hij).symm hn23.1
    | exact absurd (neg_eq_iff_eq_neg.mp hij) hn23.2
    | exact absurd (neg_eq_iff_eq_neg.mp hij.symm) hn23.2
    | exact absurd hij hn31.1
    | exact absurd hij hn31.2
    | exact absurd hij.symm hn31.1
    | exact absurd hij.symm hn31.2
    | exact absurd (neg_inj.mp hij) hn31.1
    | exact absurd (neg_inj.mp hij).symm hn31.1
    | exact absurd (neg_eq_iff_eq_neg.mp hij) hn31.2
    | exact absurd (neg_eq_iff_eq_neg.mp hij.symm) hn31.2

/-- The radical center satisfies all six half-plane inequalities strictly. -/
theorem radicalCenter_strict_feasibleOffset {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃) (h13 : Nonoverlapping C₁ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    ∀ i : Fin 6,
      ⟪radicalCenter C₁ C₂ C₃, feasibleNormal C₁ C₂ C₃ i⟫ < feasibleOffset C₁ C₂ C₃ i := by
  set o := radicalCenter C₁ C₂ C₃
  obtain ⟨heq12, heq23⟩ := laguerreDistance_radicalCenter haff
  have heq31 : laguerreDistance o C₃ = laguerreDistance o C₁ := (heq12.trans heq23).symm
  have hb12 := inner_strict_bounds_of_laguerreDistance_eq h12 heq12
  have hb23 := inner_strict_bounds_of_laguerreDistance_eq h23 heq23
  have hb31 := inner_strict_bounds_of_laguerreDistance_eq h13.symm heq31
  have hshift (A B : CircularDisc) (hne : A.center ≠ B.center) :
      ⟪B.center, unitDir A.center B.center⟫ - ⟪A.center, unitDir A.center B.center⟫ =
        dist A.center B.center := by
    rw [← inner_sub_left, ← dist_smul_unitDir hne, real_inner_smul_left,
      inner_self_unitDir hne, mul_one]
  have hs12 := hshift C₁ C₂ h12.center_ne
  have hs23 := hshift C₂ C₃ h23.center_ne
  have hs31 := hshift C₃ C₁ h13.center_ne.symm
  rw [inner_sub_left] at hb12 hb23 hb31
  intro i
  fin_cases i
  · simp only [feasibleNormal, feasibleOffset]; linarith
  · simp only [feasibleNormal, feasibleOffset, inner_neg_right]; linarith
  · simp only [feasibleNormal, feasibleOffset]; linarith
  · simp only [feasibleNormal, feasibleOffset, inner_neg_right]; linarith
  · simp only [feasibleNormal, feasibleOffset]; linarith
  · simp only [feasibleNormal, feasibleOffset, inner_neg_right]; linarith

/-! ### Parallelogram Observation (`main.tex:224`) and Lemma 3 (`main.tex:236-242`) -/

/-- **Parallelogram observation** (`main.tex:224`): the intersection of two slabs `slab C₁ C₂`
and `slab C₂ C₃` from three non-collinear nonoverlapping circular discs is the nondegenerate
parallelogram equal to the convex hull of its four distinct corner vertices. -/
theorem slab_inter_slab_eq_parallelogram {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    let u := unitDir C₁.center C₂.center
    let v := unitDir C₂.center C₃.center
    let a₁ := ⟪C₁.center, u⟫ + C₁.radius
    let a₂ := ⟪C₂.center, u⟫ - C₂.radius
    let b₁ := ⟪C₂.center, v⟫ + C₂.radius
    let b₂ := ⟪C₃.center, v⟫ - C₃.radius
    let p₀₀ := solveInner2 u v a₁ b₁
    let p₁₀ := solveInner2 u v a₂ b₁
    let p₁₁ := solveInner2 u v a₂ b₂
    let p₀₁ := solveInner2 u v a₁ b₂
    slab C₁ C₂ ∩ slab C₂ C₃ = convexHull ℝ ({p₀₀, p₁₀, p₁₁, p₀₁} : Set Plane) ∧
      p₁₀ - p₀₀ = p₁₁ - p₀₁ ∧ p₀₁ - p₀₀ = p₁₁ - p₁₀ ∧
      det2 (p₁₀ - p₀₀) (p₀₁ - p₀₀) ≠ 0 := by
  have hdet : det2 (unitDir C₁.center C₂.center) (unitDir C₂.center C₃.center) ≠ 0 :=
    (det2_unitDir_edges_ne_zero haff).1
  set u := unitDir C₁.center C₂.center
  set v := unitDir C₂.center C₃.center
  set a₁ := ⟪C₁.center, u⟫ + C₁.radius
  set a₂ := ⟪C₂.center, u⟫ - C₂.radius
  set b₁ := ⟪C₂.center, v⟫ + C₂.radius
  set b₂ := ⟪C₃.center, v⟫ - C₃.radius
  have ha_lt : a₁ < a₂ := by
    have hd : ⟪C₂.center, u⟫ - ⟪C₁.center, u⟫ = dist C₁.center C₂.center := by
      rw [← inner_sub_left, ← dist_smul_unitDir h12.center_ne, real_inner_smul_left,
        inner_self_unitDir h12.center_ne, mul_one]
    linarith [h12.radius_add_lt_dist]
  have hb_lt : b₁ < b₂ := by
    have hd : ⟪C₃.center, v⟫ - ⟪C₂.center, v⟫ = dist C₂.center C₃.center := by
      rw [← inner_sub_left, ← dist_smul_unitDir h23.center_ne, real_inner_smul_left,
        inner_self_unitDir h23.center_ne, mul_one]
    linarith [h23.radius_add_lt_dist]
  set p₀₀ := solveInner2 u v a₁ b₁
  set p₁₀ := solveInner2 u v a₂ b₁
  set p₁₁ := solveInner2 u v a₂ b₂
  set p₀₁ := solveInner2 u v a₁ b₂
  have hpara1 : p₁₀ - p₀₀ = p₁₁ - p₀₁ := by
    apply eq_of_inner_eq_of_det2_ne_zero hdet
    · rw [inner_sub_left, inner_sub_left, inner_solveInner2_left hdet, inner_solveInner2_left hdet,
        inner_solveInner2_left hdet, inner_solveInner2_left hdet]
    · rw [inner_sub_left, inner_sub_left, inner_solveInner2_right hdet,
        inner_solveInner2_right hdet, inner_solveInner2_right hdet, inner_solveInner2_right hdet]
      ring
  have hpara2 : p₀₁ - p₀₀ = p₁₁ - p₁₀ := by
    apply eq_of_inner_eq_of_det2_ne_zero hdet
    · rw [inner_sub_left, inner_sub_left, inner_solveInner2_left hdet, inner_solveInner2_left hdet,
        inner_solveInner2_left hdet, inner_solveInner2_left hdet]
      ring
    · rw [inner_sub_left, inner_sub_left, inner_solveInner2_right hdet,
        inner_solveInner2_right hdet, inner_solveInner2_right hdet, inner_solveInner2_right hdet]
  have hdet_p : det2 (p₁₀ - p₀₀) (p₀₁ - p₀₀) ≠ 0 := by
    have he1 : p₁₀ - p₀₀ = -((a₂ - a₁) / det2 u v) • rot90 v := by
      apply eq_of_inner_eq_of_det2_ne_zero hdet
      · rw [inner_sub_left, inner_solveInner2_left hdet, inner_solveInner2_left hdet,
          real_inner_smul_left, ← det2_eq_inner_rot90, det2_comm v u]
        field_simp [hdet]
      · rw [inner_sub_left, inner_solveInner2_right hdet, inner_solveInner2_right hdet,
          sub_self, real_inner_smul_left, inner_rot90_left, mul_zero]
    have he2 : p₀₁ - p₀₀ = ((b₂ - b₁) / det2 u v) • rot90 u := by
      apply eq_of_inner_eq_of_det2_ne_zero hdet
      · rw [inner_sub_left, inner_solveInner2_left hdet, inner_solveInner2_left hdet,
          sub_self, real_inner_smul_left, inner_rot90_left, mul_zero]
      · rw [inner_sub_left, inner_solveInner2_right hdet, inner_solveInner2_right hdet,
          real_inner_smul_left, ← det2_eq_inner_rot90]
        field_simp [hdet]
    have hdet_rot : det2 (rot90 v) (rot90 u) = -det2 u v := by
      rw [det2_eq_coords, det2_eq_coords, rot90_apply_zero, rot90_apply_one,
        rot90_apply_zero, rot90_apply_one]
      ring
    rw [he1, he2, det2_smul_left, det2_smul_right, hdet_rot]
    have hne1 : a₂ - a₁ ≠ 0 := (sub_pos.mpr ha_lt).ne'
    have hne2 : b₂ - b₁ ≠ 0 := (sub_pos.mpr hb_lt).ne'
    have hcalc : -((a₂ - a₁) / det2 u v) * ((b₂ - b₁) / det2 u v * -det2 u v) =
        (a₂ - a₁) * (b₂ - b₁) / det2 u v := by
      field_simp [hdet]
    rw [hcalc]
    exact div_ne_zero (mul_ne_zero hne1 hne2) hdet
  refine ⟨?_, hpara1, hpara2, hdet_p⟩
  apply Set.Subset.antisymm
  · intro x ⟨hx1, hx2⟩
    obtain ⟨hxa1, hxa2⟩ := (mem_slab_inner_iff h12.center_ne).mp hx1
    obtain ⟨hxb1, hxb2⟩ := (mem_slab_inner_iff h23.center_ne).mp hx2
    set s := (⟪x, u⟫ - a₁) / (a₂ - a₁)
    set t := (⟪x, v⟫ - b₁) / (b₂ - b₁)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hxa1) (sub_pos.mpr ha_lt).le
    have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr ha_lt)).mpr (by linarith)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxb1) (sub_pos.mpr hb_lt).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hb_lt)).mpr (by linarith)
    have hxu : ⟪x, u⟫ = (1 - s) * a₁ + s * a₂ := by
      have : s * (a₂ - a₁) = ⟪x, u⟫ - a₁ := div_mul_cancel₀ _ (sub_pos.mpr ha_lt).ne'
      linarith
    have hxv : ⟪x, v⟫ = (1 - t) * b₁ + t * b₂ := by
      have : t * (b₂ - b₁) = ⟪x, v⟫ - b₁ := div_mul_cancel₀ _ (sub_pos.mpr hb_lt).ne'
      linarith
    have hcomb : x =
        ((1 - s) * (1 - t)) • p₀₀ + (s * (1 - t)) • p₁₀ +
          (s * t) • p₁₁ + ((1 - s) * t) • p₀₁ := by
      apply eq_of_inner_eq_of_det2_ne_zero hdet
      · simp only [p₀₀, p₁₀, p₁₁, p₀₁, inner_add_left, real_inner_smul_left,
          inner_solveInner2_left hdet]
        linarith
      · simp only [p₀₀, p₁₀, p₁₁, p₀₁, inner_add_left, real_inner_smul_left,
          inner_solveInner2_right hdet]
        linarith
    have hconv := convex_convexHull ℝ ({p₀₀, p₁₀, p₁₁, p₀₁} : Set Plane)
    have hm00 : p₀₀ ∈ convexHull ℝ ({p₀₀, p₁₀, p₁₁, p₀₁} : Set Plane) :=
      subset_convexHull ℝ _ (by simp)
    have hm10 : p₁₀ ∈ convexHull ℝ ({p₀₀, p₁₀, p₁₁, p₀₁} : Set Plane) :=
      subset_convexHull ℝ _ (by simp)
    have hm11 : p₁₁ ∈ convexHull ℝ ({p₀₀, p₁₀, p₁₁, p₀₁} : Set Plane) :=
      subset_convexHull ℝ _ (by simp)
    have hm01 : p₀₁ ∈ convexHull ℝ ({p₀₀, p₁₀, p₁₁, p₀₁} : Set Plane) :=
      subset_convexHull ℝ _ (by simp)
    have hbot : (1 - s) • p₀₀ + s • p₁₀ ∈ convexHull ℝ ({p₀₀, p₁₀, p₁₁, p₀₁} : Set Plane) :=
      hconv hm00 hm10 (by linarith) hs0 (by ring)
    have htop : (1 - s) • p₀₁ + s • p₁₁ ∈ convexHull ℝ ({p₀₀, p₁₀, p₁₁, p₀₁} : Set Plane) :=
      hconv hm01 hm11 (by linarith) hs0 (by ring)
    have hmid : (1 - t) • ((1 - s) • p₀₀ + s • p₁₀) + t • ((1 - s) • p₀₁ + s • p₁₁) ∈
        convexHull ℝ ({p₀₀, p₁₀, p₁₁, p₀₁} : Set Plane) :=
      hconv hbot htop (by linarith) ht0 (by ring)
    have heq : (1 - t) • ((1 - s) • p₀₀ + s • p₁₀) + t • ((1 - s) • p₀₁ + s • p₁₁) = x := by
      rw [hcomb]
      module
    rwa [← heq]
  · refine convexHull_min ?_ ((convex_slab C₁ C₂).inter (convex_slab C₂ C₃))
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rw [Set.mem_inter_iff, mem_slab_inner_iff h12.center_ne, mem_slab_inner_iff h23.center_ne]
    rcases hp with rfl | rfl | rfl | rfl
    · rw [inner_solveInner2_left hdet, inner_solveInner2_right hdet]
      exact ⟨⟨le_rfl, ha_lt.le⟩, ⟨le_rfl, hb_lt.le⟩⟩
    · rw [inner_solveInner2_left hdet, inner_solveInner2_right hdet]
      exact ⟨⟨ha_lt.le, le_rfl⟩, ⟨le_rfl, hb_lt.le⟩⟩
    · rw [inner_solveInner2_left hdet, inner_solveInner2_right hdet]
      exact ⟨⟨ha_lt.le, le_rfl⟩, ⟨hb_lt.le, le_rfl⟩⟩
    · rw [inner_solveInner2_left hdet, inner_solveInner2_right hdet]
      exact ⟨⟨le_rfl, ha_lt.le⟩, ⟨hb_lt.le, le_rfl⟩⟩

/-- The intersection of two non-parallel slabs is a compact convex polytope. -/
theorem slab_inter_slab_isPolytope {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    Cslib.Polyhedra.IsPolytope (slab C₁ C₂ ∩ slab C₂ C₃) := by
  have hpara := (slab_inter_slab_eq_parallelogram h12 h23 haff).1
  rw [hpara]
  exact Cslib.Polyhedra.isPolytope_convexHull (by simp)

/-- The intersection of two non-parallel slabs is bounded. -/
theorem slab_inter_slab_isBounded {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    Bornology.IsBounded (slab C₁ C₂ ∩ slab C₂ C₃) :=
  (slab_inter_slab_isPolytope h12 h23 haff).isBounded

/-- The feasible region of three pairwise nonoverlapping non-collinear circular discs is bounded. -/
theorem feasibleRegion_isBounded {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    Bornology.IsBounded (feasibleRegion C₁ C₂ C₃) :=
  (slab_inter_slab_isBounded h12 h23 haff).subset fun _ hx ↦
    ⟨(mem_feasibleRegion_iff.mp hx).1, (mem_feasibleRegion_iff.mp hx).2.1⟩

/-- **Lemma 3** (`\Llabel{feasibleconvex}`, `main.tex:236-242`, H-polytope form): the feasible
region of three pairwise nonoverlapping non-collinear circular discs is a bounded intersection of
finitely many closed half-planes (`Cslib.Polyhedra.IsHPolytope`). -/
theorem feasibleRegion_isHPolytope {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃) (h13 : Nonoverlapping C₁ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    Cslib.Polyhedra.IsHPolytope (feasibleRegion C₁ C₂ C₃) := by
  refine ⟨feasibleRegion_isBounded h12 h23 haff,
    Set.range (fun i : Fin 6 ↦ halfPlaneAffine (feasibleNormal C₁ C₂ C₃ i)
      (feasibleOffset C₁ C₂ C₃ i)),
    Set.finite_range _, ?_⟩
  ext x
  rw [mem_feasibleRegion_iff_fin6 h12.center_ne h23.center_ne h13.center_ne, Set.mem_ofPred_eq]
  simp only [Set.forall_mem_range, halfPlaneAffine_apply, sub_nonpos]

/-- **Lemma 3** (`\Llabel{feasibleconvex}`, `main.tex:236-242`, V-polytope / convex polygon form):
the feasible region is a compact convex polytope (`Cslib.Polyhedra.IsPolytope`), obtained from the
Weyl–Minkowski equivalence `Cslib.Polyhedra.isHPolytope_iff_isVPolytope`. -/
theorem feasibleRegion_isPolytope {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃) (h13 : Nonoverlapping C₁ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    Cslib.Polyhedra.IsPolytope (feasibleRegion C₁ C₂ C₃) :=
  (Cslib.Polyhedra.isHPolytope_iff_isVPolytope.mp
    (feasibleRegion_isHPolytope h12 h23 h13 haff))

/-- Every feasible region of three pairwise nonoverlapping non-collinear circular discs is compact.
-/
theorem feasibleRegion_isCompact {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃) (h13 : Nonoverlapping C₁ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    IsCompact (feasibleRegion C₁ C₂ C₃) :=
  (feasibleRegion_isPolytope h12 h23 h13 haff).isCompact

/-! ### Farkas No-Triangle Theorem and Theorem 2 Bounds (`main.tex:257-271`) -/

/-- Strict triangle inequality for non-collinear points in `Plane`. -/
private theorem dist_lt_dist_add_dist_of_affineIndependent {c₁ c₂ c₃ : Plane}
    (haff : AffineIndependent ℝ ![c₁, c₂, c₃]) :
    dist c₁ c₂ < dist c₂ c₃ + dist c₃ c₁ := by
  have hdet : det2 (c₃ - c₂) (c₁ - c₃) ≠ 0 := by
    have h0 := (affineIndependent_iff_det2_ne_zero c₁ c₂ c₃).mp haff
    have heq : det2 (c₃ - c₂) (c₁ - c₃) = det2 (c₂ - c₁) (c₃ - c₁) := by
      rw [det2_eq_coords, det2_eq_coords]
      simp only [PiLp.sub_apply]
      ring
    rwa [heq]
  have hlag := inner_sq_add_det2_sq (c₃ - c₂) (c₁ - c₃)
  have hsq_pos : 0 < det2 (c₃ - c₂) (c₁ - c₃) ^ 2 := sq_pos_of_ne_zero hdet
  have hlt_inner : ⟪c₃ - c₂, c₁ - c₃⟫ < ‖c₃ - c₂‖ * ‖c₁ - c₃‖ := by
    have hprod : 0 ≤ ‖c₃ - c₂‖ * ‖c₁ - c₃‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [sq_nonneg (⟪c₃ - c₂, c₁ - c₃⟫ - ‖c₃ - c₂‖ * ‖c₁ - c₃‖)]
  have hsub : c₁ - c₂ = (c₃ - c₂) + (c₁ - c₃) := by abel
  have hnorm_sq : ‖c₁ - c₂‖ ^ 2 < (‖c₃ - c₂‖ + ‖c₁ - c₃‖) ^ 2 := by
    rw [hsub, norm_add_sq_real]
    nlinarith
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev c₂ c₃, norm_sub_rev c₃ c₁]
  nlinarith [norm_nonneg (c₁ - c₂), norm_nonneg (c₃ - c₂), norm_nonneg (c₁ - c₃)]

/-- Key Farkas-duality contradiction: the three positive-orientation half-planes `{0, 2, 4}`
cannot alone cut out `feasibleRegion C₁ C₂ C₃` for pairwise nonoverlapping non-collinear discs. -/
private theorem not_activeFacets_eq_even {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃) (h13 : Nonoverlapping C₁ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    activeFacetIndices (feasibleNormal C₁ C₂ C₃) (feasibleOffset C₁ C₂ C₃) ≠ {0, 2, 4} := by
  intro hAeq
  set n := feasibleNormal C₁ C₂ C₃
  set c := feasibleOffset C₁ C₂ C₃
  set o := radicalCenter C₁ C₂ C₃
  have ho := radicalCenter_strict_feasibleOffset h12 h23 h13 haff
  have hnorm := norm_feasibleNormal h12.center_ne h23.center_ne h13.center_ne
  have hF_eq : {x : Plane | ∀ i ∈ ({0, 2, 4} : Set (Fin 6)), ⟪x, n i⟫ ≤ c i} =
      {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i} := by
    rw [← hAeq]
    exact inter_activeFacetIndices_eq ho hnorm
  set d₁₂ := dist C₁.center C₂.center
  set d₂₃ := dist C₂.center C₃.center
  set d₃₁ := dist C₃.center C₁.center
  set u₁₂ := unitDir C₁.center C₂.center
  set u₂₃ := unitDir C₂.center C₃.center
  set u₃₁ := unitDir C₃.center C₁.center
  have hd₁₂ : 0 < d₁₂ := h12.dist_pos
  have hd₂₃ : 0 < d₂₃ := h23.dist_pos
  have hd₃₁ : 0 < d₃₁ := h13.symm.dist_pos
  have hsum_u : d₁₂ • u₁₂ + d₂₃ • u₂₃ + d₃₁ • u₃₁ = 0 := by
    rw [dist_smul_unitDir h12.center_ne, dist_smul_unitDir h23.center_ne,
      dist_smul_unitDir h13.center_ne.symm]
    abel
  have hsum_inner : ∀ x : Plane,
      d₁₂ * ⟪x, u₁₂⟫ + d₂₃ * ⟪x, u₂₃⟫ + d₃₁ * ⟪x, u₃₁⟫ = 0 := fun x ↦ by
    have h0 : ⟪x, d₁₂ • u₁₂ + d₂₃ • u₂₃ + d₃₁ • u₃₁⟫ = 0 := by rw [hsum_u, inner_zero_right]
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right] at h0
    exact h0
  have hsig_pos : 0 < d₁₂ * c 0 + d₂₃ * c 2 + d₃₁ * c 4 := by
    have h0 := ho 0
    have h2 := ho 2
    have h4 := ho 4
    have hso := hsum_inner o
    simp only [feasibleNormal_zero, feasibleNormal_two, feasibleNormal_four] at h0 h2 h4
    nlinarith
  obtain ⟨hdet12, hdet23, hdet31⟩ := det2_unitDir_edges_ne_zero haff
  have hd12_sq : d₁₂ ^ 2 = ‖C₂.center - C₁.center‖ ^ 2 := by
    simp only [d₁₂, dist_eq_norm, norm_sub_rev]
  have hd23_sq : d₂₃ ^ 2 = ‖C₃.center - C₂.center‖ ^ 2 := by
    simp only [d₂₃, dist_eq_norm, norm_sub_rev]
  have hd31_sq : d₃₁ ^ 2 = ‖C₁.center - C₃.center‖ ^ 2 := by
    simp only [d₃₁, dist_eq_norm, norm_sub_rev]
  -- Vertex `v₃ = L₀ ∩ L₂` satisfies inequality `i = 5`.
  have hD3 : 0 ≤ (d₃₁ ^ 2 - d₁₂ ^ 2 - d₂₃ ^ 2) + 2 * d₁₂ * C₂.radius +
      2 * (d₂₃ - d₃₁) * C₃.radius := by
    set v := solveInner2 u₁₂ u₂₃ (c 0) (c 2)
    have hv0 : ⟪v, u₁₂⟫ = c 0 := inner_solveInner2_left hdet12 _ _
    have hv2 : ⟪v, u₂₃⟫ = c 2 := inner_solveInner2_right hdet12 _ _
    have hv4 : ⟪v, u₃₁⟫ < c 4 := by
      have hsv := hsum_inner v; rw [hv0, hv2] at hsv; nlinarith
    have hvA : v ∈ {x : Plane | ∀ i ∈ ({0, 2, 4} : Set (Fin 6)), ⟪x, n i⟫ ≤ c i} := by
      intro i hi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl | rfl
      · exact hv0.le
      · exact hv2.le
      · exact hv4.le
    have hvF : v ∈ {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i} := hF_eq ▸ hvA
    have hv5 := hvF 5
    simp only [n, c, feasibleNormal_five, feasibleOffset_five, inner_neg_right] at hv5
    have hmul : 0 ≤ d₃₁ * (⟪v, u₃₁⟫ - (⟪C₃.center, u₃₁⟫ + C₃.radius)) :=
      mul_nonneg hd₃₁.le (by linarith)
    have hsv := hsum_inner v; rw [hv0, hv2] at hsv
    have hdu31 : d₃₁ * ⟪v, u₃₁⟫ = -(d₁₂ * c 0 + d₂₃ * c 2) := by linarith
    have hid_centers :
        -(d₁₂ * ⟪C₂.center, u₁₂⟫ + d₂₃ * ⟪C₃.center, u₂₃⟫ + d₃₁ * ⟪C₃.center, u₃₁⟫) =
          (d₃₁ ^ 2 - d₁₂ ^ 2 - d₂₃ ^ 2) / 2 := by
      have h1 : d₁₂ * ⟪C₂.center, u₁₂⟫ = ⟪C₂.center, C₂.center - C₁.center⟫ := by
        rw [← inner_smul_right, dist_smul_unitDir h12.center_ne]
      have h2 : d₂₃ * ⟪C₃.center, u₂₃⟫ = ⟪C₃.center, C₃.center - C₂.center⟫ := by
        rw [← inner_smul_right, dist_smul_unitDir h23.center_ne]
      have h3 : d₃₁ * ⟪C₃.center, u₃₁⟫ = ⟪C₃.center, C₁.center - C₃.center⟫ := by
        rw [← inner_smul_right, dist_smul_unitDir h13.center_ne.symm]
      rw [h1, h2, h3, hd12_sq, hd23_sq, hd31_sq, norm_sub_sq_real, norm_sub_sq_real,
        norm_sub_sq_real, inner_sub_right, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm C₁.center C₂.center, real_inner_comm C₂.center C₃.center,
        real_inner_comm C₁.center C₃.center]
      ring
    simp only [c, feasibleOffset_zero, feasibleOffset_two] at hdu31
    linarith
  -- Vertex `v₁ = L₂ ∩ L₄` satisfies inequality `i = 1`.
  have hD1 : 0 ≤ (d₁₂ ^ 2 - d₂₃ ^ 2 - d₃₁ ^ 2) + 2 * d₂₃ * C₃.radius +
      2 * (d₃₁ - d₁₂) * C₁.radius := by
    set v := solveInner2 u₂₃ u₃₁ (c 2) (c 4)
    have hv2 : ⟪v, u₂₃⟫ = c 2 := inner_solveInner2_left hdet23 _ _
    have hv4 : ⟪v, u₃₁⟫ = c 4 := inner_solveInner2_right hdet23 _ _
    have hv0 : ⟪v, u₁₂⟫ < c 0 := by
      have hsv := hsum_inner v; rw [hv2, hv4] at hsv; nlinarith
    have hvA : v ∈ {x : Plane | ∀ i ∈ ({0, 2, 4} : Set (Fin 6)), ⟪x, n i⟫ ≤ c i} := by
      intro i hi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl | rfl
      · exact hv0.le
      · exact hv2.le
      · exact hv4.le
    have hvF : v ∈ {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i} := hF_eq ▸ hvA
    have hv1 := hvF 1
    simp only [n, c, feasibleNormal_one, feasibleOffset_one, inner_neg_right] at hv1
    have hmul : 0 ≤ d₁₂ * (⟪v, u₁₂⟫ - (⟪C₁.center, u₁₂⟫ + C₁.radius)) :=
      mul_nonneg hd₁₂.le (by linarith)
    have hsv := hsum_inner v; rw [hv2, hv4] at hsv
    have hdu12 : d₁₂ * ⟪v, u₁₂⟫ = -(d₂₃ * c 2 + d₃₁ * c 4) := by linarith
    have hid_centers :
        -(d₂₃ * ⟪C₃.center, u₂₃⟫ + d₃₁ * ⟪C₁.center, u₃₁⟫ + d₁₂ * ⟪C₁.center, u₁₂⟫) =
          (d₁₂ ^ 2 - d₂₃ ^ 2 - d₃₁ ^ 2) / 2 := by
      have h1 : d₂₃ * ⟪C₃.center, u₂₃⟫ = ⟪C₃.center, C₃.center - C₂.center⟫ := by
        rw [← inner_smul_right, dist_smul_unitDir h23.center_ne]
      have h2 : d₃₁ * ⟪C₁.center, u₃₁⟫ = ⟪C₁.center, C₁.center - C₃.center⟫ := by
        rw [← inner_smul_right, dist_smul_unitDir h13.center_ne.symm]
      have h3 : d₁₂ * ⟪C₁.center, u₁₂⟫ = ⟪C₁.center, C₂.center - C₁.center⟫ := by
        rw [← inner_smul_right, dist_smul_unitDir h12.center_ne]
      rw [h1, h2, h3, hd12_sq, hd23_sq, hd31_sq, norm_sub_sq_real, norm_sub_sq_real,
        norm_sub_sq_real, inner_sub_right, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm C₁.center C₂.center, real_inner_comm C₂.center C₃.center]
      ring
    simp only [c, feasibleOffset_two, feasibleOffset_four] at hdu12
    linarith
  -- Vertex `v₂ = L₄ ∩ L₀` satisfies inequality `i = 3`.
  have hD2 : 0 ≤ (d₂₃ ^ 2 - d₃₁ ^ 2 - d₁₂ ^ 2) + 2 * d₃₁ * C₁.radius +
      2 * (d₁₂ - d₂₃) * C₂.radius := by
    set v := solveInner2 u₃₁ u₁₂ (c 4) (c 0)
    have hv4 : ⟪v, u₃₁⟫ = c 4 := inner_solveInner2_left hdet31 _ _
    have hv0 : ⟪v, u₁₂⟫ = c 0 := inner_solveInner2_right hdet31 _ _
    have hv2 : ⟪v, u₂₃⟫ < c 2 := by
      have hsv := hsum_inner v; rw [hv4, hv0] at hsv; nlinarith
    have hvA : v ∈ {x : Plane | ∀ i ∈ ({0, 2, 4} : Set (Fin 6)), ⟪x, n i⟫ ≤ c i} := by
      intro i hi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl | rfl
      · exact hv0.le
      · exact hv2.le
      · exact hv4.le
    have hvF : v ∈ {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i} := hF_eq ▸ hvA
    have hv3 := hvF 3
    simp only [n, c, feasibleNormal_three, feasibleOffset_three, inner_neg_right] at hv3
    have hmul : 0 ≤ d₂₃ * (⟪v, u₂₃⟫ - (⟪C₂.center, u₂₃⟫ + C₂.radius)) :=
      mul_nonneg hd₂₃.le (by linarith)
    have hsv := hsum_inner v; rw [hv4, hv0] at hsv
    have hdu23 : d₂₃ * ⟪v, u₂₃⟫ = -(d₃₁ * c 4 + d₁₂ * c 0) := by linarith
    have hid_centers :
        -(d₃₁ * ⟪C₁.center, u₃₁⟫ + d₁₂ * ⟪C₂.center, u₁₂⟫ + d₂₃ * ⟪C₂.center, u₂₃⟫) =
          (d₂₃ ^ 2 - d₃₁ ^ 2 - d₁₂ ^ 2) / 2 := by
      have h1 : d₃₁ * ⟪C₁.center, u₃₁⟫ = ⟪C₁.center, C₁.center - C₃.center⟫ := by
        rw [← inner_smul_right, dist_smul_unitDir h13.center_ne.symm]
      have h2 : d₁₂ * ⟪C₂.center, u₁₂⟫ = ⟪C₂.center, C₂.center - C₁.center⟫ := by
        rw [← inner_smul_right, dist_smul_unitDir h12.center_ne]
      have h3 : d₂₃ * ⟪C₂.center, u₂₃⟫ = ⟪C₂.center, C₃.center - C₂.center⟫ := by
        rw [← inner_smul_right, dist_smul_unitDir h23.center_ne]
      rw [h1, h2, h3, hd12_sq, hd23_sq, hd31_sq, norm_sub_sq_real, norm_sub_sq_real,
        norm_sub_sq_real, inner_sub_right, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm C₁.center C₂.center, real_inner_comm C₂.center C₃.center]
      ring
    simp only [c, feasibleOffset_four, feasibleOffset_zero] at hdu23
    linarith
  set A_t := d₂₃ + d₃₁ - d₁₂
  set B_t := d₃₁ + d₁₂ - d₂₃
  set C_t := d₁₂ + d₂₃ - d₃₁
  have hAt : 0 < A_t := by
    have := dist_lt_dist_add_dist_of_affineIndependent haff; linarith
  have hBt : 0 < B_t := by
    have := dist_lt_dist_add_dist_of_affineIndependent (affineIndependent_cycle haff); linarith
  have hCt : 0 < C_t := by
    have := dist_lt_dist_add_dist_of_affineIndependent
      (affineIndependent_cycle (affineIndependent_cycle haff)); linarith
  set s₁ := d₁₂ - C₁.radius - C₂.radius
  set s₂ := d₂₃ - C₂.radius - C₃.radius
  set s₃ := d₃₁ - C₃.radius - C₁.radius
  have hs₁ : 0 < s₁ := by linarith [h12.radius_add_lt_dist]
  have hs₂ : 0 < s₂ := by linarith [h23.radius_add_lt_dist]
  have hs₃ : 0 < s₃ := by linarith [h13.symm.radius_add_lt_dist]
  have hcomb :
      B_t * ((d₁₂ ^ 2 - d₂₃ ^ 2 - d₃₁ ^ 2) + 2 * d₂₃ * C₃.radius +
          2 * (d₃₁ - d₁₂) * C₁.radius) +
        C_t * ((d₂₃ ^ 2 - d₃₁ ^ 2 - d₁₂ ^ 2) + 2 * d₃₁ * C₁.radius +
          2 * (d₁₂ - d₂₃) * C₂.radius) +
        A_t * ((d₃₁ ^ 2 - d₁₂ ^ 2 - d₂₃ ^ 2) + 2 * d₁₂ * C₂.radius +
          2 * (d₂₃ - d₃₁) * C₃.radius) =
      -(A_t * B_t * s₁ + B_t * C_t * s₂ + C_t * A_t * s₃) := by
    simp only [A_t, B_t, C_t, s₁, s₂, s₃]
    ring
  have hlhs : 0 ≤ B_t * ((d₁₂ ^ 2 - d₂₃ ^ 2 - d₃₁ ^ 2) + 2 * d₂₃ * C₃.radius +
          2 * (d₃₁ - d₁₂) * C₁.radius) +
        C_t * ((d₂₃ ^ 2 - d₃₁ ^ 2 - d₁₂ ^ 2) + 2 * d₃₁ * C₁.radius +
          2 * (d₁₂ - d₂₃) * C₂.radius) +
        A_t * ((d₃₁ ^ 2 - d₁₂ ^ 2 - d₂₃ ^ 2) + 2 * d₁₂ * C₂.radius +
          2 * (d₂₃ - d₃₁) * C₃.radius) := by
    nlinarith
  have hrhs : 0 < A_t * B_t * s₁ + B_t * C_t * s₂ + C_t * A_t * s₃ := by
    have p1 : 0 < A_t * B_t * s₁ := mul_pos (mul_pos hAt hBt) hs₁
    have p2 : 0 < B_t * C_t * s₂ := mul_pos (mul_pos hBt hCt) hs₂
    have p3 : 0 < C_t * A_t * s₃ := mul_pos (mul_pos hCt hAt) hs₃
    linarith
  linarith

/-- Swapping `C₂` and `C₃` shows `{1, 3, 5}` cannot be the active facet set either. -/
private theorem not_activeFacets_eq_odd {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃) (h13 : Nonoverlapping C₁ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    activeFacetIndices (feasibleNormal C₁ C₂ C₃) (feasibleOffset C₁ C₂ C₃) ≠ {1, 3, 5} := by
  intro hAeq
  apply not_activeFacets_eq_even h13 h23.symm h12 (affineIndependent_swap₂₃ haff)
  let σ : Fin 6 → Fin 6
    | ⟨0, _⟩ => 5
    | ⟨1, _⟩ => 4
    | ⟨2, _⟩ => 3
    | ⟨3, _⟩ => 2
    | ⟨4, _⟩ => 1
    | ⟨5, _⟩ => 0
  have hn_eq : ∀ i : Fin 6, feasibleNormal C₁ C₃ C₂ i = feasibleNormal C₁ C₂ C₃ (σ i) := by
    intro i
    fin_cases i
    · simp only [σ, feasibleNormal]; exact unitDir_symm C₃.center C₁.center
    · simp only [σ, feasibleNormal]; rw [unitDir_symm C₃.center C₁.center, neg_neg]
    · simp only [σ, feasibleNormal]; exact unitDir_symm C₂.center C₃.center
    · simp only [σ, feasibleNormal]; rw [unitDir_symm C₂.center C₃.center, neg_neg]
    · simp only [σ, feasibleNormal]; exact unitDir_symm C₁.center C₂.center
    · simp only [σ, feasibleNormal]; rw [unitDir_symm C₁.center C₂.center, neg_neg]
  have hc_eq : ∀ i : Fin 6, feasibleOffset C₁ C₃ C₂ i = feasibleOffset C₁ C₂ C₃ (σ i) := by
    intro i
    fin_cases i
    · simp only [σ, feasibleOffset]; rw [unitDir_symm C₃.center C₁.center, inner_neg_right]; ring
    · simp only [σ, feasibleOffset]; rw [unitDir_symm C₃.center C₁.center, inner_neg_right]; ring
    · simp only [σ, feasibleOffset]; rw [unitDir_symm C₂.center C₃.center, inner_neg_right]; ring
    · simp only [σ, feasibleOffset]; rw [unitDir_symm C₂.center C₃.center, inner_neg_right]; ring
    · simp only [σ, feasibleOffset]; rw [unitDir_symm C₁.center C₂.center, inner_neg_right]; ring
    · simp only [σ, feasibleOffset]; rw [unitDir_symm C₁.center C₂.center, inner_neg_right]; ring
  have hF_swap :
      {x : Plane | ∀ j : Fin 6, ⟪x, feasibleNormal C₁ C₃ C₂ j⟫ ≤ feasibleOffset C₁ C₃ C₂ j} =
      {x : Plane | ∀ j : Fin 6, ⟪x, feasibleNormal C₁ C₂ C₃ j⟫ ≤ feasibleOffset C₁ C₂ C₃ j} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [← mem_feasibleRegion_iff_fin6 h13.center_ne h23.center_ne.symm h12.center_ne,
      ← mem_feasibleRegion_iff_fin6 h12.center_ne h23.center_ne h13.center_ne,
      feasibleRegion_comm₂₃]
  ext i
  rw [mem_activeFacetIndices_iff]
  have hset :
      {x : Plane | (∀ j : Fin 6, ⟪x, feasibleNormal C₁ C₃ C₂ j⟫ ≤ feasibleOffset C₁ C₃ C₂ j) ∧
        ⟪x, feasibleNormal C₁ C₃ C₂ i⟫ = feasibleOffset C₁ C₃ C₂ i} =
      {x : Plane | (∀ j : Fin 6, ⟪x, feasibleNormal C₁ C₂ C₃ j⟫ ≤ feasibleOffset C₁ C₂ C₃ j) ∧
        ⟪x, feasibleNormal C₁ C₂ C₃ (σ i)⟫ = feasibleOffset C₁ C₂ C₃ (σ i)} := by
    ext x
    rw [hn_eq i, hc_eq i]
    have hx : (∀ j : Fin 6, ⟪x, feasibleNormal C₁ C₃ C₂ j⟫ ≤ feasibleOffset C₁ C₃ C₂ j) ↔
        (∀ j : Fin 6, ⟪x, feasibleNormal C₁ C₂ C₃ j⟫ ≤ feasibleOffset C₁ C₂ C₃ j) := by
      simpa using Set.ext_iff.mp hF_swap x
    exact and_congr_left' hx
  rw [hset, ← mem_activeFacetIndices_iff, hAeq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases i <;> decide

/-- Helper for ruling out mixed-sign 3-element subsets: if `c = p • a + q • b` with `p, q > 0`
and `det2 a b ≠ 0`, then `w = -(a + b)` is a nonzero recession ray for `{a, b, c}`. -/
private theorem exists_ray_of_pos_comb {a b c : Plane}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hdet : det2 a b ≠ 0)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : c = p • a + q • b) :
    ∃ w : Plane, w ≠ 0 ∧ ⟪w, a⟫ ≤ 0 ∧ ⟪w, b⟫ ≤ 0 ∧ ⟪w, c⟫ ≤ 0 := by
  have hne : a + b ≠ 0 := by
    intro h0
    apply hdet
    have hb_eq : b = -a := eq_neg_of_add_eq_zero_right h0
    rw [hb_eq, det2_neg_right, det2_self, neg_zero]
  have hcs : -1 ≤ ⟪a, b⟫ := by
    have := abs_real_inner_le_norm a b
    rw [ha, hb, mul_one] at this
    exact (abs_le.mp this).1
  refine ⟨-(a + b), neg_ne_zero.mpr hne, ?_, ?_, ?_⟩
  · rw [inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, ha, real_inner_comm a b]
    linarith
  · rw [inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, hb]
    linarith
  · rw [hc, inner_add_right, inner_smul_right, inner_smul_right]
    have hwa : ⟪-(a + b), a⟫ ≤ 0 := by
      rw [inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, ha, real_inner_comm a b]
      linarith
    have hwb : ⟪-(a + b), b⟫ ≤ 0 := by
      rw [inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, hb]
      linarith
    nlinarith

/-- For three pairwise nonoverlapping non-collinear circular discs, the active facet set of
`feasibleRegion C₁ C₂ C₃` cannot have cardinality 3 (no triangular feasible region). -/
private theorem ncard_activeFacets_ne_three {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃) (h13 : Nonoverlapping C₁ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    (activeFacetIndices (feasibleNormal C₁ C₂ C₃) (feasibleOffset C₁ C₂ C₃)).ncard ≠ 3 := by
  classical
  set n := feasibleNormal C₁ C₂ C₃
  set c := feasibleOffset C₁ C₂ C₃
  set A : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ i ∈ activeFacetIndices n c
  have hA_ncard : (activeFacetIndices n c).ncard = A.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext i; simp [A]
  rw [hA_ncard]
  have ho := radicalCenter_strict_feasibleOffset h12 h23 h13 haff
  have hnorm := norm_feasibleNormal h12.center_ne h23.center_ne h13.center_ne
  have hbdd : Bornology.IsBounded {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i} := by
    have heq : {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i} = feasibleRegion C₁ C₂ C₃ := by
      ext x; exact (mem_feasibleRegion_iff_fin6 h12.center_ne h23.center_ne h13.center_ne).symm
    rw [heq]
    exact feasibleRegion_isBounded h12 h23 haff
  intro hcard3
  have hnot_opp : ∀ i j : Fin 6, i ∈ A → j ∈ A → n i + n j ≠ 0 := by
    intro i j hiA hjA hopp
    have hne_ij : i ≠ j := by
      intro h; subst h
      have h2 : (2 : ℝ) • n i = 0 := by simpa [two_smul] using hopp
      have h0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
      have hni : ‖n i‖ = 1 := hnorm i
      rw [h0, norm_zero] at hni; norm_num at hni
    have hex_k : ∃ k ∈ A, k ≠ i ∧ k ≠ j := by
      by_contra hno; push Not at hno
      have hsub : A ⊆ {i, j} := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne; push Not at hne; exact hne.2 (hno k hk hne.1)
      have hle : A.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    obtain ⟨k, hkA, hki, hkj⟩ := hex_k
    have hA_eq : A = {i, j, k} := by
      have hsub : ({i, j, k} : Finset (Fin 6)) ⊆ A := by
        intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> assumption
      have hcard_ijk : ({i, j, k} : Finset (Fin 6)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hkj.symm]
        simp [hne_ij, hki.symm]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    set w0 := rot90 (n i)
    have hw0_ne : w0 ≠ 0 := rot90_ne_zero fun h ↦ by
      have hni : ‖n i‖ = 1 := hnorm i
      rw [h, norm_zero] at hni; norm_num at hni
    have hray_ok : ∃ w : Plane, w ≠ 0 ∧ ⟪w, n i⟫ ≤ 0 ∧ ⟪w, n j⟫ ≤ 0 ∧ ⟪w, n k⟫ ≤ 0 := by
      have hnj : n j = -n i := eq_neg_of_add_eq_zero_right hopp
      by_cases hk_le : ⟪w0, n k⟫ ≤ 0
      · exact ⟨w0, hw0_ne, by rw [inner_rot90_left],
          by rw [hnj, inner_neg_right, inner_rot90_left, neg_zero], hk_le⟩
      · exact ⟨-w0, neg_ne_zero.mpr hw0_ne, by rw [inner_neg_left, inner_rot90_left, neg_zero],
          by rw [hnj, inner_neg_left, inner_neg_right, inner_rot90_left, neg_zero, neg_zero],
          by rw [inner_neg_left]; linarith⟩
    obtain ⟨w, hw_ne, hwi, hwj, hwk⟩ := hray_ok
    refine no_recession_ray ho hnorm hbdd hw_ne fun m hm ↦ ?_
    have hmA : m ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
    rw [hA_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmA
    rcases hmA with hmA | hmA | hmA <;> rw [hmA] <;> assumption
  have hno01 : ¬ (0 ∈ A ∧ 1 ∈ A) := fun ⟨h0, h1⟩ ↦ hnot_opp 0 1 h0 h1 (by simp [n])
  have hno23 : ¬ (2 ∈ A ∧ 3 ∈ A) := fun ⟨h2, h3⟩ ↦ hnot_opp 2 3 h2 h3 (by simp [n])
  have hno45 : ¬ (4 ∈ A ∧ 5 ∈ A) := fun ⟨h4, h5⟩ ↦ hnot_opp 4 5 h4 h5 (by simp [n])
  have hkill_triple : ∀ (a b d : Fin 6), A = {a, b, d} →
      (∃ p q : ℝ, 0 < p ∧ 0 < q ∧ det2 (n a) (n b) ≠ 0 ∧ n d = p • n a + q • n b) → False := by
    rintro a b d hA_eq ⟨p, q, hp, hq, hdet, hcomb⟩
    obtain ⟨w, hw_ne, hwa, hwb, hwd⟩ :=
      exists_ray_of_pos_comb (hnorm a) (hnorm b) hdet hp hq hcomb
    refine no_recession_ray ho hnorm hbdd hw_ne fun m hm ↦ ?_
    have hmA : m ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
    rw [hA_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmA
    rcases hmA with hmA | hmA | hmA <;> rw [hmA] <;> assumption
  set d₁₂ := dist C₁.center C₂.center
  set d₂₃ := dist C₂.center C₃.center
  set d₃₁ := dist C₃.center C₁.center
  have hd₁₂ : 0 < d₁₂ := h12.dist_pos
  have hd₂₃ : 0 < d₂₃ := h23.dist_pos
  have hd₃₁ : 0 < d₃₁ := h13.symm.dist_pos
  have hsum_u : d₁₂ • unitDir C₁.center C₂.center + d₂₃ • unitDir C₂.center C₃.center +
      d₃₁ • unitDir C₃.center C₁.center = 0 := by
    rw [dist_smul_unitDir h12.center_ne, dist_smul_unitDir h23.center_ne,
      dist_smul_unitDir h13.center_ne.symm]
    abel
  obtain ⟨hdet12, hdet23, hdet31⟩ := det2_unitDir_edges_ne_zero haff
  -- Pigeonhole across the 3 pairs `{0,1}`, `{2,3}`, `{4,5}`: each pair must meet `A`.
  have hpair_le : ∀ x y : Fin 6, ¬ (x ∈ A ∧ y ∈ A) → (A ∩ {x, y}).card ≤ 1 := by
    intro x y hno
    by_contra hgt; push Not at hgt
    have hxy : x ≠ y := by
      intro h; subst h
      have h1 : (A ∩ {x, x}).card ≤ 1 := by
        simpa using Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := {x}))
      omega
    have heq : A ∩ {x, y} = {x, y} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [Finset.card_pair hxy]; omega)
    exact hno ⟨(Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self x {y})).1,
      (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1⟩
  have h01 : 0 ∈ A ∨ 1 ∈ A := by
    by_contra h; push Not at h
    have hunion : A = (A ∩ {2, 3}) ∪ (A ∩ {4, 5}) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx; fin_cases x <;> simp_all
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hle := calc A.card = ((A ∩ {2, 3}) ∪ (A ∩ {4, 5})).card := by rw [← hunion]
      _ ≤ (A ∩ {2, 3}).card + (A ∩ {4, 5}).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := add_le_add (hpair_le 2 3 hno23) (hpair_le 4 5 hno45)
    omega
  have h23_mem : 2 ∈ A ∨ 3 ∈ A := by
    by_contra h; push Not at h
    have hunion : A = (A ∩ {0, 1}) ∪ (A ∩ {4, 5}) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx; fin_cases x <;> simp_all
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hle := calc A.card = ((A ∩ {0, 1}) ∪ (A ∩ {4, 5})).card := by rw [← hunion]
      _ ≤ (A ∩ {0, 1}).card + (A ∩ {4, 5}).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := add_le_add (hpair_le 0 1 hno01) (hpair_le 4 5 hno45)
    omega
  have h45_mem : 4 ∈ A ∨ 5 ∈ A := by
    by_contra h; push Not at h
    have hunion : A = (A ∩ {0, 1}) ∪ (A ∩ {2, 3}) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx; fin_cases x <;> simp_all
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hle := calc A.card = ((A ∩ {0, 1}) ∪ (A ∩ {2, 3})).card := by rw [← hunion]
      _ ≤ (A ∩ {0, 1}).card + (A ∩ {2, 3}).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := add_le_add (hpair_le 0 1 hno01) (hpair_le 2 3 hno23)
    omega
  have heq_triple : ∀ a b d : Fin 6, a ≠ b → a ≠ d → b ≠ d →
      a ∈ A → b ∈ A → d ∈ A → A = {a, b, d} := by
    intro a b d hab had hbd ha hb hd
    have hsub : ({a, b, d} : Finset (Fin 6)) ⊆ A := by
      intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> assumption
    have hcard_abd : ({a, b, d} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbd]
      simp [hab, had]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hset_of_finset : ∀ a b d : Fin 6, A = {a, b, d} →
      activeFacetIndices n c = {a, b, d} := by
    intro a b d hEq
    ext i
    have hi : i ∈ activeFacetIndices n c ↔ i ∈ A := by simp [A]
    rw [hi, hEq]
    simp
  rcases h01 with h0 | h1 <;> rcases h23_mem with h2 | h3 <;> rcases h45_mem with h4 | h5
  · exact not_activeFacets_eq_even h12 h23 h13 haff
      (hset_of_finset 0 2 4 (heq_triple 0 2 4 (by decide) (by decide) (by decide) h0 h2 h4))
  · refine hkill_triple 0 2 5 (heq_triple 0 2 5 (by decide) (by decide) (by decide) h0 h2 h5)
      ⟨d₁₂ / d₃₁, d₂₃ / d₃₁, div_pos hd₁₂ hd₃₁, div_pos hd₂₃ hd₃₁, hdet12, ?_⟩
    have h1 : d₃₁ • (-unitDir C₃.center C₁.center) =
        d₁₂ • unitDir C₁.center C₂.center + d₂₃ • unitDir C₂.center C₃.center := by
      rw [smul_neg]; exact (eq_neg_of_add_eq_zero_left hsum_u).symm
    have h2 : -unitDir C₃.center C₁.center =
        d₃₁⁻¹ • (d₁₂ • unitDir C₁.center C₂.center + d₂₃ • unitDir C₂.center C₃.center) := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hd₃₁.ne', one_smul]
    simp only [n, feasibleNormal_zero, feasibleNormal_two, feasibleNormal_five]
    rw [h2, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  · refine hkill_triple 4 0 3 (heq_triple 4 0 3 (by decide) (by decide) (by decide) h4 h0 h3)
      ⟨d₃₁ / d₂₃, d₁₂ / d₂₃, div_pos hd₃₁ hd₂₃, div_pos hd₁₂ hd₂₃, hdet31, ?_⟩
    have h1 : d₂₃ • (-unitDir C₂.center C₃.center) =
        d₃₁ • unitDir C₃.center C₁.center + d₁₂ • unitDir C₁.center C₂.center := by
      rw [smul_neg]
      symm
      apply eq_neg_of_add_eq_zero_left
      calc d₃₁ • unitDir C₃.center C₁.center + d₁₂ • unitDir C₁.center C₂.center +
            d₂₃ • unitDir C₂.center C₃.center
          = d₁₂ • unitDir C₁.center C₂.center + d₂₃ • unitDir C₂.center C₃.center +
            d₃₁ • unitDir C₃.center C₁.center := by abel
        _ = 0 := hsum_u
    have h2 : -unitDir C₂.center C₃.center =
        d₂₃⁻¹ • (d₃₁ • unitDir C₃.center C₁.center + d₁₂ • unitDir C₁.center C₂.center) := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hd₂₃.ne', one_smul]
    simp only [n, feasibleNormal_four, feasibleNormal_zero, feasibleNormal_three]
    rw [h2, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  · refine hkill_triple 3 5 0 (heq_triple 3 5 0 (by decide) (by decide) (by decide) h3 h5 h0)
      ⟨d₂₃ / d₁₂, d₃₁ / d₁₂, div_pos hd₂₃ hd₁₂, div_pos hd₃₁ hd₁₂,
        by simp only [n, feasibleNormal_three, feasibleNormal_five, det2_neg_left, det2_neg_right,
          neg_neg]; exact hdet23, ?_⟩
    have h1 : d₁₂ • unitDir C₁.center C₂.center =
        d₂₃ • (-unitDir C₂.center C₃.center) + d₃₁ • (-unitDir C₃.center C₁.center) := by
      rw [smul_neg, smul_neg]
      have : d₁₂ • unitDir C₁.center C₂.center +
          (d₂₃ • unitDir C₂.center C₃.center + d₃₁ • unitDir C₃.center C₁.center) = 0 := by
        simpa [add_assoc] using hsum_u
      calc d₁₂ • unitDir C₁.center C₂.center
          = -(d₂₃ • unitDir C₂.center C₃.center + d₃₁ • unitDir C₃.center C₁.center) :=
            eq_neg_of_add_eq_zero_left this
        _ = -(d₂₃ • unitDir C₂.center C₃.center) + -(d₃₁ • unitDir C₃.center C₁.center) := by abel
    have h2 : unitDir C₁.center C₂.center =
        d₁₂⁻¹ • (d₂₃ • (-unitDir C₂.center C₃.center) +
          d₃₁ • (-unitDir C₃.center C₁.center)) := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hd₁₂.ne', one_smul]
    simp only [n, feasibleNormal_three, feasibleNormal_five, feasibleNormal_zero]
    rw [h2, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  · refine hkill_triple 2 4 1 (heq_triple 2 4 1 (by decide) (by decide) (by decide) h2 h4 h1)
      ⟨d₂₃ / d₁₂, d₃₁ / d₁₂, div_pos hd₂₃ hd₁₂, div_pos hd₃₁ hd₁₂, hdet23, ?_⟩
    have h1 : d₁₂ • (-unitDir C₁.center C₂.center) =
        d₂₃ • unitDir C₂.center C₃.center + d₃₁ • unitDir C₃.center C₁.center := by
      rw [smul_neg]
      symm
      apply eq_neg_of_add_eq_zero_left
      calc d₂₃ • unitDir C₂.center C₃.center + d₃₁ • unitDir C₃.center C₁.center +
            d₁₂ • unitDir C₁.center C₂.center
          = d₁₂ • unitDir C₁.center C₂.center + d₂₃ • unitDir C₂.center C₃.center +
            d₃₁ • unitDir C₃.center C₁.center := by abel
        _ = 0 := hsum_u
    have h2 : -unitDir C₁.center C₂.center =
        d₁₂⁻¹ • (d₂₃ • unitDir C₂.center C₃.center + d₃₁ • unitDir C₃.center C₁.center) := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hd₁₂.ne', one_smul]
    simp only [n, feasibleNormal_two, feasibleNormal_four, feasibleNormal_one]
    rw [h2, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  · refine hkill_triple 5 1 2 (heq_triple 5 1 2 (by decide) (by decide) (by decide) h5 h1 h2)
      ⟨d₃₁ / d₂₃, d₁₂ / d₂₃, div_pos hd₃₁ hd₂₃, div_pos hd₁₂ hd₂₃,
        by simp only [n, feasibleNormal_five, feasibleNormal_one, det2_neg_left, det2_neg_right,
          neg_neg]; exact hdet31, ?_⟩
    have h1 : d₂₃ • unitDir C₂.center C₃.center =
        d₃₁ • (-unitDir C₃.center C₁.center) + d₁₂ • (-unitDir C₁.center C₂.center) := by
      rw [smul_neg, smul_neg]
      have : d₂₃ • unitDir C₂.center C₃.center +
          (d₃₁ • unitDir C₃.center C₁.center + d₁₂ • unitDir C₁.center C₂.center) = 0 := by
        calc d₂₃ • unitDir C₂.center C₃.center +
              (d₃₁ • unitDir C₃.center C₁.center + d₁₂ • unitDir C₁.center C₂.center)
            = d₁₂ • unitDir C₁.center C₂.center + d₂₃ • unitDir C₂.center C₃.center +
              d₃₁ • unitDir C₃.center C₁.center := by abel
          _ = 0 := hsum_u
      calc d₂₃ • unitDir C₂.center C₃.center
          = -(d₃₁ • unitDir C₃.center C₁.center + d₁₂ • unitDir C₁.center C₂.center) :=
            eq_neg_of_add_eq_zero_left this
        _ = -(d₃₁ • unitDir C₃.center C₁.center) + -(d₁₂ • unitDir C₁.center C₂.center) := by abel
    have h2 : unitDir C₂.center C₃.center =
        d₂₃⁻¹ • (d₃₁ • (-unitDir C₃.center C₁.center) +
          d₁₂ • (-unitDir C₁.center C₂.center)) := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hd₂₃.ne', one_smul]
    simp only [n, feasibleNormal_five, feasibleNormal_one, feasibleNormal_two]
    rw [h2, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  · refine hkill_triple 1 3 4 (heq_triple 1 3 4 (by decide) (by decide) (by decide) h1 h3 h4)
      ⟨d₁₂ / d₃₁, d₂₃ / d₃₁, div_pos hd₁₂ hd₃₁, div_pos hd₂₃ hd₃₁,
        by simp only [n, feasibleNormal_one, feasibleNormal_three, det2_neg_left, det2_neg_right,
          neg_neg]; exact hdet12, ?_⟩
    have h1 : d₃₁ • unitDir C₃.center C₁.center =
        d₁₂ • (-unitDir C₁.center C₂.center) + d₂₃ • (-unitDir C₂.center C₃.center) := by
      rw [smul_neg, smul_neg]
      calc d₃₁ • unitDir C₃.center C₁.center
          = -(d₁₂ • unitDir C₁.center C₂.center + d₂₃ • unitDir C₂.center C₃.center) :=
            eq_neg_of_add_eq_zero_right hsum_u
        _ = -(d₁₂ • unitDir C₁.center C₂.center) + -(d₂₃ • unitDir C₂.center C₃.center) := by abel
    have h2 : unitDir C₃.center C₁.center =
        d₃₁⁻¹ • (d₁₂ • (-unitDir C₁.center C₂.center) +
          d₂₃ • (-unitDir C₂.center C₃.center)) := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hd₃₁.ne', one_smul]
    simp only [n, feasibleNormal_one, feasibleNormal_three, feasibleNormal_four]
    rw [h2, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  · exact not_activeFacets_eq_odd h12 h23 h13 haff
      (hset_of_finset 1 3 5 (heq_triple 1 3 5 (by decide) (by decide) (by decide) h1 h3 h5))

/-- For three pairwise nonoverlapping non-collinear circular discs, the number of extreme points
of `feasibleRegion C₁ C₂ C₃` equals the number of active (facet-defining) half-planes among the
six slab-bounding half-planes. -/
theorem feasibleRegion_ncard_extremePoints_eq_activeFacets {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃) (h13 : Nonoverlapping C₁ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    ((feasibleRegion C₁ C₂ C₃).extremePoints ℝ).ncard =
      (activeFacetIndices (feasibleNormal C₁ C₂ C₃) (feasibleOffset C₁ C₂ C₃)).ncard := by
  have hF_eq : {x : Plane | ∀ i : Fin 6, ⟪x, feasibleNormal C₁ C₂ C₃ i⟫ ≤
      feasibleOffset C₁ C₂ C₃ i} = feasibleRegion C₁ C₂ C₃ := by
    ext x; exact (mem_feasibleRegion_iff_fin6 h12.center_ne h23.center_ne h13.center_ne).symm
  have hP := feasibleRegion_isPolytope h12 h23 h13 haff
  rw [← hF_eq]
  exact ncard_extremePoints_eq_ncard_activeFacets
    (radicalCenter_strict_feasibleOffset h12 h23 h13 haff)
    (norm_feasibleNormal h12.center_ne h23.center_ne h13.center_ne)
    (feasibleNormal_injective h12.center_ne h23.center_ne h13.center_ne haff)
    (hF_eq ▸ hP)

/-- **Theorem 2 (bounds)** (`main.tex:257-271`): for any three pairwise nonoverlapping circular
discs with non-collinear centers, the feasible region has between 4 and 6 vertices (extreme
points). -/
theorem feasibleRegion_four_le_ncard_extremePoints_le_six {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃) (h13 : Nonoverlapping C₁ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    4 ≤ ((feasibleRegion C₁ C₂ C₃).extremePoints ℝ).ncard ∧
      ((feasibleRegion C₁ C₂ C₃).extremePoints ℝ).ncard ≤ 6 := by
  rw [feasibleRegion_ncard_extremePoints_eq_activeFacets h12 h23 h13 haff]
  have hF_eq : {x : Plane | ∀ i : Fin 6, ⟪x, feasibleNormal C₁ C₂ C₃ i⟫ ≤
      feasibleOffset C₁ C₂ C₃ i} = feasibleRegion C₁ C₂ C₃ := by
    ext x; exact (mem_feasibleRegion_iff_fin6 h12.center_ne h23.center_ne h13.center_ne).symm
  have hge3 : 3 ≤ (activeFacetIndices (feasibleNormal C₁ C₂ C₃)
      (feasibleOffset C₁ C₂ C₃)).ncard :=
    three_le_ncard_activeFacets
      (radicalCenter_strict_feasibleOffset h12 h23 h13 haff)
      (norm_feasibleNormal h12.center_ne h23.center_ne h13.center_ne)
      (hF_eq.symm ▸ feasibleRegion_isBounded h12 h23 haff)
  have hne3 := ncard_activeFacets_ne_three h12 h23 h13 haff
  have hle6 : (activeFacetIndices (feasibleNormal C₁ C₂ C₃)
      (feasibleOffset C₁ C₂ C₃)).ncard ≤ 6 := by
    classical
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    exact (Finset.card_le_univ _).trans (by simp)
  exact ⟨by omega, hle6⟩

/-- **Lemma 3 & Theorem 2 (cyclic polygon representation)** (`main.tex:236-242, 257-271`):
for any three pairwise nonoverlapping non-collinear circular discs, there exists `n` with
`4 ≤ n ≤ 6` and a `Polygon Plane n` in strict angular cyclic order around the radical center,
with nondegenerate pairwise distinct vertices, whose vertices are precisely the extreme points of
`feasibleRegion C₁ C₂ C₃` and whose convex hull equals `feasibleRegion C₁ C₂ C₃`. -/
theorem feasibleRegion_exists_polygon_four_to_six {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃) (h13 : Nonoverlapping C₁ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    ∃ (n : ℕ) (_ : NeZero n) (poly : Polygon Plane n),
      4 ≤ n ∧ n ≤ 6 ∧
      Function.Injective poly.vertices ∧
      poly.HasNondegenerateVertices ℝ ∧
      Set.range poly.vertices = (feasibleRegion C₁ C₂ C₃).extremePoints ℝ ∧
      convexHull ℝ (Set.range poly.vertices) = feasibleRegion C₁ C₂ C₃ := by
  classical
  set F := feasibleRegion C₁ C₂ C₃
  have hP := feasibleRegion_isPolytope h12 h23 h13 haff
  have hbounds := feasibleRegion_four_le_ncard_extremePoints_le_six h12 h23 h13 haff
  set V : Finset Plane := hP.finite_extremePoints.toFinset
  have hV_card : V.card = (F.extremePoints ℝ).ncard :=
    (Set.ncard_eq_toFinset_card _ hP.finite_extremePoints).symm
  set n := V.card
  have hn4 : 4 ≤ n := hV_card ▸ hbounds.1
  have hn6 : n ≤ 6 := hV_card ▸ hbounds.2
  have hn_ne : NeZero n := ⟨by omega⟩
  set o := radicalCenter C₁ C₂ C₃
  let ang (v : Plane) : ℝ := Complex.arg ⟨(v - o) 0, (v - o) 1⟩
  have ho_in : o ∈ F := interior_subset (radicalCenter_mem_interior_feasibleRegion h12 h23 h13 haff)
  have hang_inj : Set.InjOn ang (V : Set Plane) := by
    intro v₁ hv₁ v₂ hv₂ hang_eq
    have hv₁' : v₁ ∈ F.extremePoints ℝ := hP.finite_extremePoints.mem_toFinset.mp hv₁
    have hv₂' : v₂ ∈ F.extremePoints ℝ := hP.finite_extremePoints.mem_toFinset.mp hv₂
    have hne_o : ∀ v ∈ F.extremePoints ℝ, v ≠ o := by
      intro v hv heq
      subst heq
      obtain ⟨r, hr_pos, hr_sub⟩ :=
        Metric.isOpen_iff.mp isOpen_interior o
          (radicalCenter_mem_interior_feasibleRegion h12 h23 h13 haff)
      let e := (r / 2) • mkPlane 1 0
      have he_norm : ‖e‖ = r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have h1 : ‖mkPlane 1 0‖ = 1 := by
          have hsq : ‖mkPlane 1 0‖ ^ 2 = 1 := by rw [norm_sq_plane_eq]; simp
          nlinarith [norm_nonneg (mkPlane 1 0)]
        rw [h1, mul_one]
      have hplus : o + e ∈ F := interior_subset (hr_sub (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, he_norm]; linarith))
      have hminus : o - e ∈ F := interior_subset (hr_sub (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, he_norm]; linarith))
      have hopen : o ∈ openSegment ℝ (o + e) (o - e) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
      have heq0 := hv.2 hplus hminus hopen
      have he0 : e = 0 := by simpa using congrArg (· - o) heq0
      rw [he0, norm_zero] at he_norm
      linarith
    set z₁ : ℂ := ⟨(v₁ - o) 0, (v₁ - o) 1⟩
    set z₂ : ℂ := ⟨(v₂ - o) 0, (v₂ - o) 1⟩
    have hz₁_ne : z₁ ≠ 0 := by
      intro h0; apply hne_o v₁ hv₁'; apply sub_eq_zero.mp
      ext k; fin_cases k
      · exact congrArg Complex.re h0
      · exact congrArg Complex.im h0
    have hz₂_ne : z₂ ≠ 0 := by
      intro h0; apply hne_o v₂ hv₂'; apply sub_eq_zero.mp
      ext k; fin_cases k
      · exact congrArg Complex.re h0
      · exact congrArg Complex.im h0
    have hnorm_z : ∀ v : Plane, ‖(⟨(v - o) 0, (v - o) 1⟩ : ℂ)‖ = ‖v - o‖ := fun v ↦ by
      have hsq : ‖(⟨(v - o) 0, (v - o) 1⟩ : ℂ)‖ ^ 2 = ‖v - o‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_plane_eq]; ring
      nlinarith [norm_nonneg (⟨(v - o) 0, (v - o) 1⟩ : ℂ), norm_nonneg (v - o)]
    have hz_ray := (Complex.arg_eq_arg_iff hz₁_ne hz₂_ne).mp hang_eq
    have hdir : (‖v₂ - o‖ / ‖v₁ - o‖) • (v₁ - o) = v₂ - o := by
      have hz1 : ‖z₁‖ = ‖v₁ - o‖ := hnorm_z v₁
      have hz2 : ‖z₂‖ = ‖v₂ - o‖ := hnorm_z v₂
      rw [hz1, hz2] at hz_ray
      ext k
      fin_cases k
      · simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
        simpa [z₁, z₂] using congrArg Complex.re hz_ray
      · simp only [PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
        simpa [z₁, z₂] using congrArg Complex.im hz_ray
    set r := ‖v₂ - o‖ / ‖v₁ - o‖
    have hr_pos : 0 < r := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_o v₂ hv₂')))
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_o v₁ hv₁')))
    rcases lt_trichotomy r 1 with hr_lt | hr_eq | hr_gt
    · have hopen : v₂ ∈ openSegment ℝ o v₁ := by
        refine ⟨1 - r, r, by linarith, hr_pos, by ring, ?_⟩
        have hv2_eq : v₂ = o + r • (v₁ - o) := by rw [hdir]; abel
        rw [hv2_eq]; module
      exact absurd (hv₂'.2 ho_in hv₁'.1 hopen).symm (hne_o v₂ hv₂')
    · rw [hr_eq, one_smul] at hdir
      have hadd := congrArg (· + o) hdir
      simpa using hadd
    · have hopen : v₁ ∈ openSegment ℝ o v₂ := by
        refine ⟨1 - 1 / r, 1 / r, sub_pos.mpr ((div_lt_one hr_pos).mpr hr_gt),
          div_pos one_pos hr_pos, by ring, ?_⟩
        have hv2_eq : v₂ = o + r • (v₁ - o) := by rw [hdir]; abel
        rw [hv2_eq]
        have hinv : 1 / r * r = 1 := one_div_mul_cancel hr_pos.ne'
        calc (1 - 1 / r) • o + (1 / r) • (o + r • (v₁ - o))
            = (1 - 1 / r * r) • o + (1 / r * r) • v₁ := by module
          _ = (0 : ℝ) • o + (1 : ℝ) • v₁ := by rw [hinv, sub_self]
          _ = v₁ := by simp
      exact absurd (hv₁'.2 ho_in hv₂'.1 hopen).symm (hne_o v₁ hv₁')
  let leSub : {x // x ∈ V} → {x // x ∈ V} → Prop := fun x y ↦ ang x.1 ≤ ang y.1
  have htrans : IsTrans {x // x ∈ V} leSub := ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩
  have htot : Std.Total leSub := ⟨fun x y ↦ le_total (ang x.1) (ang y.1)⟩
  have hanti : Std.Antisymm leSub := ⟨fun x y hxy hyx ↦
    Subtype.ext (hang_inj x.2 y.2 (le_antisymm hxy hyx))⟩
  let L : List {x // x ∈ V} := @Finset.sort _ (Finset.univ : Finset {x // x ∈ V}) leSub _
    htrans hanti htot
  have hL_len : L.length = n := by
    simp only [L, Finset.length_sort, Finset.card_univ, Fintype.card_coe, n]
  have hL_nodup : L.Nodup := @Finset.sort_nodup _ (Finset.univ : Finset {x // x ∈ V}) leSub _
    htrans hanti htot
  let poly : Polygon Plane n := ⟨fun i ↦ (L[i.val]'(by omega)).1⟩
  have hpoly_inj : Function.Injective poly.vertices := by
    intro i j hij
    have hsub : L[i.val]'(by omega) = L[j.val]'(by omega) := Subtype.ext hij
    have hval := (List.Nodup.getElem_inj_iff hL_nodup).mp hsub
    exact Fin.ext hval
  have hpoly_range : Set.range poly.vertices = F.extremePoints ℝ := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact hP.finite_extremePoints.mem_toFinset.mp (L[i.val]'(by omega)).2
    · intro hx
      have hxV : x ∈ V := hP.finite_extremePoints.mem_toFinset.mpr hx
      have hmemL : (⟨x, hxV⟩ : {y // y ∈ V}) ∈ L := by
        simp [L, Finset.mem_sort]
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmemL
      exact ⟨⟨k, by omega⟩, congrArg Subtype.val hget⟩
  have hpoly_nondeg : poly.HasNondegenerateVertices ℝ := by
    intro i
    have hne01 : i ≠ i + 1 := by
      intro h
      have h1 : (1 : Fin n) = 0 := by simpa using congrArg (· - i) h.symm
      have hval := congrArg Fin.val h1
      simp only [Fin.val_one', Fin.val_zero] at hval
      have : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
      omega
    have hne02 : i ≠ i + 2 := by
      intro h
      have h2 : (2 : Fin n) = 0 := by simpa using congrArg (· - i) h.symm
      have hval := congrArg Fin.val h2
      have h2val : ((2 : Fin n) : ℕ) = 2 := by
        change 2 % n = 2
        exact Nat.mod_eq_of_lt (by omega)
      rw [h2val, Fin.val_zero] at hval
      omega
    have hne12 : i + 1 ≠ i + 2 := by
      intro h
      have h12 : (1 : Fin n) = 2 := add_left_cancel h
      have hval := congrArg Fin.val h12
      have h1val : ((1 : Fin n) : ℕ) = 1 := by
        change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
      have h2val : ((2 : Fin n) : ℕ) = 2 := by
        change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
      omega
    have hm : ∀ k : Fin n, poly k ∈ F.extremePoints ℝ := fun k ↦ by
      rw [← hpoly_range]; exact ⟨k, rfl⟩
    exact affineIndependent_of_three_extremePoints (hm i) (hm (i + 1)) (hm (i + 2))
      (hpoly_inj.ne hne01) (hpoly_inj.ne hne02) (hpoly_inj.ne hne12)
  refine ⟨n, hn_ne, poly, hn4, hn6, hpoly_inj, hpoly_nondeg, hpoly_range, ?_⟩
  rw [hpoly_range, ← hP.eq_convexHull_extremePoints]

end

end Papers.arxiv_2503_20440
