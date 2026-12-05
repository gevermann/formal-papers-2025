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

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2503_20440.Defs

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slab Illumination, Objective Arcs, and Laguerre Geometry (`arXiv:2503.20440`)

This module proves the illumination theorems and Laguerre/Voronoi geometric results of
Sections 2–3 of Sukkasem–Chaidee–Khokthong (`arXiv:2503.20440`):

* **Lemma 1** (`\Llabel{illuminate}`, `main.tex:184-190`): tangent outer half-plane
  characterization of single-disc illumination (`illuminates_iff_mem_outerHalfPlane`,
  `illuminates_of_mem_outerHalfPlane`).
* **Single-point and three-point illumination remarks** (`main.tex:162, 219, 435`): no single
  point illuminates antipodal boundary points (`not_illuminates_antipodal`), while three points
  suffice to illuminate the entire boundary (`exists_three_points_illuminate_boundary`).
* **Lemma 2** (`\Llabel{slabillumination}`, `main.tex:209-215`): any point in `slab C₁ C₂`
  illuminates both intersection points unobstructed by both discs
  (`slab_illuminates_intersectionPoints`, `mem_slab_iff_illuminates_intersectionPoints`).
* **Objective arc minor-arc characterization** (`main.tex:219`): for non-collinear centers, the
  central angle is strictly less than $\pi$ (`angle_segmentIntersectionPoints_lt_pi`), and the
  conic definition agrees with the angle-sum characterization (`mem_objectiveArc_iff_angle_add`).
* **Theorem 1** (`\Tlabel{feasible}`, `main.tex:244-250`): any point in `feasibleRegion C₁ C₂ C₃`
  illuminates all three objective arcs unobstructed by all three discs
  (`feasibleRegion_illuminates_all_objectiveArcs`).
* **Laguerre radical center, Voronoi remark (`main.tex:283`), and 3D paraboloid lift duality
  (`main.tex:170`)**: `radicalCenter_mem_interior_feasibleRegion`,
  `voronoiBisector_eq_slabMiddleLine`, `voronoiVertex_mem_feasibleRegion`, and
  `laguerreLift_lowerHull_iff`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_20440

noncomputable section

/-! ### 2D Determinant and Linear Solver Utilities -/

/-- Two-dimensional signed determinant (cross product) `det2 u v = u₀ v₁ - u₁ v₀ = ⟪rot90 u, v⟫`. -/
def det2 (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

theorem det2_eq_inner_rot90 (u v : Plane) : det2 u v = ⟪rot90 u, v⟫ := by
  rw [det2, inner_plane_eq, rot90_apply_zero, rot90_apply_one]
  ring

theorem det2_eq_coords (u v : Plane) : det2 u v = u 0 * v 1 - u 1 * v 0 := by rfl

theorem det2_rot90_right (u d : Plane) : det2 u (rot90 d) = ⟪d, u⟫ := by
  rw [det2, rot90_apply_zero, rot90_apply_one, inner_plane_eq]
  ring

theorem det2_comm (u v : Plane) : det2 u v = -det2 v u := by
  simp only [det2]
  ring

@[simp]
theorem det2_self (u : Plane) : det2 u u = 0 := by
  simp only [det2]
  ring

theorem det2_smul_left (c : ℝ) (u v : Plane) : det2 (c • u) v = c * det2 u v := by
  simp only [det2, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det2_smul_right (c : ℝ) (u v : Plane) : det2 u (c • v) = c * det2 u v := by
  simp only [det2, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det2_add_left (u₁ u₂ v : Plane) : det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  simp only [det2, PiLp.add_apply]
  ring

theorem det2_add_right (u v₁ v₂ : Plane) : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp only [det2, PiLp.add_apply]
  ring

theorem det2_sub_left (u₁ u₂ v : Plane) : det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by
  simp only [det2, PiLp.sub_apply]
  ring

theorem det2_sub_right (u v₁ v₂ : Plane) : det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by
  simp only [det2, PiLp.sub_apply]
  ring

theorem det2_neg_left (u v : Plane) : det2 (-u) v = -det2 u v := by
  simp only [det2, PiLp.neg_apply]
  ring

theorem det2_neg_right (u v : Plane) : det2 u (-v) = -det2 u v := by
  simp only [det2, PiLp.neg_apply]
  ring

/-- Lagrange's identity in `Plane`: `⟪u, v⟫² + (det2 u v)² = ‖u‖² ‖v‖²`. -/
theorem inner_sq_add_det2_sq (u v : Plane) :
    ⟪u, v⟫ ^ 2 + det2 u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_plane_eq, det2, norm_sq_plane_eq, norm_sq_plane_eq]
  ring

/-- Cramer's expansion in `Plane` when `det2 u v ≠ 0`. -/
theorem cramer_plane {u v : Plane} (hdet : det2 u v ≠ 0) (w : Plane) :
    w = (det2 w v / det2 u v) • u + (det2 u w / det2 u v) • v := by
  have hdet' : u 0 * v 1 - u 1 * v 0 ≠ 0 := hdet
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue, det2]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet']
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue, det2]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet']
    ring

/-- Explicit solution to the 2×2 inner-product system `⟪x, u⟫ = a`, `⟪x, v⟫ = b`. -/
def solveInner2 (u v : Plane) (a b : ℝ) : Plane :=
  (b / det2 u v) • rot90 u - (a / det2 u v) • rot90 v

theorem inner_solveInner2_left {u v : Plane} (hdet : det2 u v ≠ 0) (a b : ℝ) :
    ⟪solveInner2 u v a b, u⟫ = a := by
  rw [solveInner2, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_rot90_left, mul_zero, zero_sub, ← det2_eq_inner_rot90, det2_comm v u]
  field_simp [hdet]

theorem inner_solveInner2_right {u v : Plane} (hdet : det2 u v ≠ 0) (a b : ℝ) :
    ⟪solveInner2 u v a b, v⟫ = b := by
  rw [solveInner2, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_rot90_left, mul_zero, sub_zero, ← det2_eq_inner_rot90]
  field_simp [hdet]

/-- Uniqueness of solutions to `⟪x, u⟫ = a`, `⟪x, v⟫ = b` when `det2 u v ≠ 0`. -/
theorem eq_solveInner2_of_inner_eq {u v x : Plane} (hdet : det2 u v ≠ 0) {a b : ℝ}
    (ha : ⟪x, u⟫ = a) (hb : ⟪x, v⟫ = b) : x = solveInner2 u v a b := by
  have h1 : ⟪x - solveInner2 u v a b, u⟫ = 0 := by
    rw [inner_sub_left, ha, inner_solveInner2_left hdet, sub_self]
  have h2 : ⟪x - solveInner2 u v a b, v⟫ = 0 := by
    rw [inner_sub_left, hb, inner_solveInner2_right hdet, sub_self]
  have hzero : x - solveInner2 u v a b = 0 := by
    set d := x - solveInner2 u v a b
    have hcr := cramer_plane hdet d
    have hinner0 : ⟪d, d⟫ = 0 := by
      calc ⟪d, d⟫ = ⟪d, (det2 d v / det2 u v) • u + (det2 u d / det2 u v) • v⟫ := by
            nth_rw 2 [hcr]
        _ = (det2 d v / det2 u v) * ⟪d, u⟫ + (det2 u d / det2 u v) * ⟪d, v⟫ := by
            rw [inner_add_right, inner_smul_right, inner_smul_right]
        _ = 0 := by rw [h1, h2]; ring
    have hnorm : ‖d‖ ^ 2 = 0 := by rw [← real_inner_self_eq_norm_sq, hinner0]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  exact sub_eq_zero.mp hzero

/-- Two points in `Plane` with equal inner products against two linearly independent vectors are
equal. -/
theorem eq_of_inner_eq_of_det2_ne_zero {u v x y : Plane} (hdet : det2 u v ≠ 0)
    (hu : ⟪x, u⟫ = ⟪y, u⟫) (hv : ⟪x, v⟫ = ⟪y, v⟫) : x = y := by
  have hx := eq_solveInner2_of_inner_eq hdet hu hv
  have hy := eq_solveInner2_of_inner_eq (x := y) hdet rfl rfl
  exact hx.trans hy.symm

/-- Three points `c₁, c₂, c₃` in `Plane` are affinely independent iff
`det2 (c₂ - c₁) (c₃ - c₁) ≠ 0`. -/
theorem affineIndependent_iff_det2_ne_zero (c₁ c₂ c₃ : Plane) :
    AffineIndependent ℝ ![c₁, c₂, c₃] ↔ det2 (c₂ - c₁) (c₃ - c₁) ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![c₁, c₂, c₃] (0 : Fin 3)]
  constructor
  · intro hli hdet
    have hdep : ¬ LinearIndependent ℝ
        (fun i : {x : Fin 3 // x ≠ 0} ↦ ![c₁, c₂, c₃] i -ᵥ ![c₁, c₂, c₃] 0) := by
      intro h
      let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
      let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
      have hne : i₁ ≠ i₂ := by decide
      have hv1 : ![c₁, c₂, c₃] i₁ -ᵥ ![c₁, c₂, c₃] 0 = c₂ - c₁ := rfl
      have hv2 : ![c₁, c₂, c₃] i₂ -ᵥ ![c₁, c₂, c₃] 0 = c₃ - c₁ := rfl
      by_cases hu : c₂ - c₁ = 0
      · have := h.ne_zero i₁
        exact this hu
      · have hzero : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • (c₂ - c₁) + b • (c₃ - c₁) = 0 := by
          by_cases h0 : (c₂ - c₁) 0 ≠ 0
          · refine ⟨-((c₃ - c₁) 0), (c₂ - c₁) 0, Or.inr h0, ?_⟩
            ext k
            fin_cases k
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
                Fin.zero_eta, Fin.isValue]
              ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
                Fin.mk_one, Fin.isValue]
              have : (c₂ - c₁) 0 * (c₃ - c₁) 1 - (c₂ - c₁) 1 * (c₃ - c₁) 0 = 0 := hdet
              linarith
          · push Not at h0
            have h1 : (c₂ - c₁) 1 ≠ 0 := by
              intro h1
              apply hu
              ext k
              fin_cases k <;> simp [h0, h1]
            refine ⟨-((c₃ - c₁) 1), (c₂ - c₁) 1, Or.inr h1, ?_⟩
            ext k
            fin_cases k
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
                Fin.zero_eta, Fin.isValue]
              have : (c₂ - c₁) 0 * (c₃ - c₁) 1 - (c₂ - c₁) 1 * (c₃ - c₁) 0 = 0 := hdet
              linarith
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
                Fin.mk_one, Fin.isValue]
              ring
        rcases hzero with ⟨a, b, hab, hcomb⟩
        let g : {x : Fin 3 // x ≠ 0} → ℝ := fun j ↦ if j = i₁ then a else b
        have hsum : ∑ j ∈ ({i₁, i₂} : Finset {x : Fin 3 // x ≠ 0}),
            g j • (![c₁, c₂, c₃] j -ᵥ ![c₁, c₂, c₃] 0) = 0 := by
          rw [Finset.sum_pair hne]
          simp only [g, ↓reduceIte, hne.symm, hv1, hv2, hcomb]
        have hcoef := Fintype.linearIndependent_iff.mp h
          (fun j ↦ if j = i₁ then a else b)
        have hall : ∑ j : {x : Fin 3 // x ≠ 0},
            g j • (![c₁, c₂, c₃] j -ᵥ ![c₁, c₂, c₃] 0) = 0 := by
          have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i₁, i₂} := by
            ext ⟨j, hj⟩
            fin_cases j <;> simp [i₁, i₂] at hj ⊢
          rw [huniv]
          exact hsum
        have hga : a = 0 := by simpa [g] using hcoef hall i₁
        have hgb : b = 0 := by simpa [g, hne.symm] using hcoef hall i₂
        rcases hab with ha | hb
        · exact ha hga
        · exact hb hgb
    exact hdep hli
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro g hsum
    let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i₁, i₂} := by
      ext ⟨j, hj⟩
      fin_cases j <;> simp [i₁, i₂] at hj ⊢
    have hne : i₁ ≠ i₂ := by decide
    rw [huniv, Finset.sum_pair hne] at hsum
    have hcomb : g i₁ • (c₂ - c₁) + g i₂ • (c₃ - c₁) = 0 := hsum
    have hg1 : g i₁ = 0 := by
      have h0 : det2 (g i₁ • (c₂ - c₁) + g i₂ • (c₃ - c₁)) (c₃ - c₁) = 0 := by
        rw [hcomb]
        simp [det2]
      rw [det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hdet
    have hg2 : g i₂ = 0 := by
      have h0 : det2 (c₂ - c₁) (g i₁ • (c₂ - c₁) + g i₂ • (c₃ - c₁)) = 0 := by
        rw [hcomb]
        simp [det2]
      rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right hdet
    intro ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj
    · exact hg1
    · exact hg2

/-- Unit direction vectors from a non-collinear triple have nonzero 2D determinant. -/
theorem det2_unitDir_ne_zero {c₁ c₂ c₃ : Plane}
    (haff : AffineIndependent ℝ ![c₁, c₂, c₃]) :
    det2 (unitDir c₁ c₂) (unitDir c₁ c₃) ≠ 0 := by
  have hdet : det2 (c₂ - c₁) (c₃ - c₁) ≠ 0 :=
    (affineIndependent_iff_det2_ne_zero c₁ c₂ c₃).mp haff
  have h12 : c₁ ≠ c₂ := by
    intro heq
    apply hdet
    simp [heq, det2]
  have h13 : c₁ ≠ c₃ := by
    intro heq
    apply hdet
    simp [heq, det2]
  intro h0
  apply hdet
  rw [← dist_smul_unitDir h12, ← dist_smul_unitDir h13, det2_smul_left, det2_smul_right, h0,
    mul_zero, mul_zero]

/-- Cyclic permutation preserves affine independence of three points in `Plane`. -/
theorem affineIndependent_cycle {c₁ c₂ c₃ : Plane}
    (haff : AffineIndependent ℝ ![c₁, c₂, c₃]) :
    AffineIndependent ℝ ![c₂, c₃, c₁] := by
  rw [affineIndependent_iff_det2_ne_zero] at haff ⊢
  have heq : det2 (c₃ - c₂) (c₁ - c₂) = det2 (c₂ - c₁) (c₃ - c₁) := by
    simp only [det2, PiLp.sub_apply]
    ring
  rw [heq]
  exact haff

/-- Swapping the first two points preserves affine independence in `Plane`. -/
theorem affineIndependent_swap₁₂ {c₁ c₂ c₃ : Plane}
    (haff : AffineIndependent ℝ ![c₁, c₂, c₃]) :
    AffineIndependent ℝ ![c₂, c₁, c₃] := by
  rw [affineIndependent_iff_det2_ne_zero] at haff ⊢
  have heq : det2 (c₁ - c₂) (c₃ - c₂) = -det2 (c₂ - c₁) (c₃ - c₁) := by
    simp only [det2, PiLp.sub_apply]
    ring
  rw [heq]
  exact neg_ne_zero.mpr haff

/-- Swapping the last two points preserves affine independence in `Plane`. -/
theorem affineIndependent_swap₂₃ {c₁ c₂ c₃ : Plane}
    (haff : AffineIndependent ℝ ![c₁, c₂, c₃]) :
    AffineIndependent ℝ ![c₁, c₃, c₂] := by
  rw [affineIndependent_iff_det2_ne_zero] at haff ⊢
  rw [det2_comm]
  exact neg_ne_zero.mpr haff

/-! ### Lemma 1 (`\Llabel{illuminate}`, `main.tex:184-190`) and Single-Disc Remarks -/

/-- **Lemma 1** (`\Llabel{illuminate}`, `main.tex:184-186`): if `p ∈ C.boundary` and `q` lies in
the closed outer half-plane bounded by the tangent line to `C` at `p`, then `p` is illuminated by
`q`. -/
theorem illuminates_of_mem_outerHalfPlane {C : CircularDisc} {p q : Plane}
    (hp : p ∈ C.boundary) (hq : q ∈ outerHalfPlane C p) : Illuminates C p q := by
  rw [illuminates_iff]
  refine ⟨hp, ?_⟩
  have hseg : segment ℝ p q ⊆ outerHalfPlane C p :=
    (convex_outerHalfPlane C p).segment_subset (self_mem_outerHalfPlane C p) hq
  exact (disjoint_outerHalfPlane_openDisc hp).mono_left hseg

/-- Stronger geometric form of Lemma 1: for `p ∈ C.boundary` and `q ∈ outerHalfPlane C p`, the
closed segment `[p, q]` meets the closed disc `C.closedDisc` at most at `{p}`. -/
theorem segment_inter_closedDisc_subset_of_mem_outerHalfPlane {C : CircularDisc} {p q : Plane}
    (hp : p ∈ C.boundary) (hq : q ∈ outerHalfPlane C p) :
    segment ℝ p q ∩ C.closedDisc ⊆ {p} := by
  intro x ⟨hxseg, hxcl⟩
  have hxH : x ∈ outerHalfPlane C p :=
    (convex_outerHalfPlane C p).segment_subset (self_mem_outerHalfPlane C p) hq hxseg
  have hnorm : ‖p - C.center‖ = C.radius := C.norm_sub_center_of_mem_boundary hp
  have hexp : ‖x - C.center‖ ^ 2 =
      C.radius ^ 2 + 2 * ⟪x - p, p - C.center⟫ + ‖x - p‖ ^ 2 := by
    have hsplit : x - C.center = (p - C.center) + (x - p) := by abel
    rw [hsplit, norm_add_sq_real, real_inner_comm, hnorm]
  have hle : ‖x - C.center‖ ≤ C.radius := by
    simpa [CircularDisc.mem_closedDisc_iff, dist_eq_norm] using hxcl
  have hsq : ‖x - C.center‖ ^ 2 ≤ C.radius ^ 2 := by nlinarith [norm_nonneg (x - C.center)]
  have hinner : 0 ≤ ⟪x - p, p - C.center⟫ := mem_outerHalfPlane_iff.mp hxH
  have hxp0 : ‖x - p‖ = 0 := by nlinarith [sq_nonneg ‖x - p‖, norm_nonneg (x - p)]
  rw [Set.mem_singleton_iff]
  exact sub_eq_zero.mp (norm_eq_zero.mp hxp0)

/-- Full equivalence form of **Lemma 1** (`\Llabel{illuminate}`, `main.tex:184-190`): for any
boundary point `p ∈ C.boundary`, `p` is illuminated by `q` iff `q` lies in `outerHalfPlane C p`. -/
theorem illuminates_iff_mem_outerHalfPlane {C : CircularDisc} {p q : Plane}
    (hp : p ∈ C.boundary) : Illuminates C p q ↔ q ∈ outerHalfPlane C p := by
  constructor
  · intro hill
    have hdisj := (illuminates_iff.mp hill).2
    rw [mem_outerHalfPlane_iff]
    by_contra hlt
    push Not at hlt
    have hqp : q - p ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at hlt
      exact lt_irrefl 0 hlt
    have hnorm_pos : 0 < ‖q - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hqp)
    set s := (-⟪q - p, p - C.center⟫) / ‖q - p‖ ^ 2
    have hs_pos : 0 < s := div_pos (neg_pos.mpr hlt) hnorm_pos
    set t := min (1 / 2 : ℝ) s
    have ht_pos : 0 < t := lt_min (by norm_num) hs_pos
    have ht_le_one : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    have ht_le_s : t ≤ s := min_le_right _ _
    set x : Plane := (1 - t) • p + t • q
    have hx_seg : x ∈ segment ℝ p q := ⟨1 - t, t, by linarith, ht_pos.le, by ring, rfl⟩
    have hx_sub : x - C.center = (p - C.center) + t • (q - p) := by
      simp only [x]
      module
    have hnorm_p : ‖p - C.center‖ = C.radius := C.norm_sub_center_of_mem_boundary hp
    have hexp : ‖x - C.center‖ ^ 2 =
        C.radius ^ 2 + t * (2 * ⟪q - p, p - C.center⟫ + t * ‖q - p‖ ^ 2) := by
      rw [hx_sub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
        inner_smul_right, real_inner_comm (p - C.center), hnorm_p]
      ring
    have hts : t * ‖q - p‖ ^ 2 ≤ -⟪q - p, p - C.center⟫ := by
      have := mul_le_mul_of_nonneg_right ht_le_s hnorm_pos.le
      rwa [div_mul_cancel₀ _ hnorm_pos.ne'] at this
    have hneg : 2 * ⟪q - p, p - C.center⟫ + t * ‖q - p‖ ^ 2 < 0 := by linarith
    have hsq_lt : ‖x - C.center‖ ^ 2 < C.radius ^ 2 := by
      nlinarith [mul_neg_of_pos_of_neg ht_pos hneg]
    have hx_ball : x ∈ C.openDisc := by
      rw [CircularDisc.mem_openDisc_iff, dist_eq_norm]
      nlinarith [norm_nonneg (x - C.center), C.radius_pos]
    exact Set.disjoint_left.mp hdisj hx_seg hx_ball
  · exact illuminates_of_mem_outerHalfPlane hp

/-- Remark (`main.tex:219, 435`): no single illuminating point `q` can illuminate two antipodal
points `p` and `2 • C.center - p` on `C.boundary` (hence one point cannot illuminate half the
boundary of a circular disc). -/
theorem not_illuminates_antipodal {C : CircularDisc} {p q : Plane}
    (hp : p ∈ C.boundary) :
    ¬ (Illuminates C p q ∧ Illuminates C (2 • C.center - p) q) := by
  have hp' : 2 • C.center - p ∈ C.boundary := by
    rw [CircularDisc.mem_boundary_iff, dist_eq_norm]
    have hsub : 2 • C.center - p - C.center = -(p - C.center) := by module
    rw [hsub, norm_neg, C.norm_sub_center_of_mem_boundary hp]
  rintro ⟨h1, h2⟩
  rw [illuminates_iff_mem_outerHalfPlane hp, mem_outerHalfPlane_iff] at h1
  rw [illuminates_iff_mem_outerHalfPlane hp', mem_outerHalfPlane_iff] at h2
  have h1' : C.radius ^ 2 ≤ ⟪q - C.center, p - C.center⟫ := by
    have hsub : q - p = (q - C.center) - (p - C.center) := by abel
    rw [hsub, inner_sub_left, real_inner_self_eq_norm_sq,
      C.norm_sub_center_of_mem_boundary hp] at h1
    linarith
  have h2' : C.radius ^ 2 ≤ -⟪q - C.center, p - C.center⟫ := by
    have hsub1 : q - (2 • C.center - p) = (q - C.center) + (p - C.center) := by module
    have hsub2 : 2 • C.center - p - C.center = -(p - C.center) := by module
    rw [hsub1, hsub2, inner_neg_right, inner_add_left, real_inner_self_eq_norm_sq,
      C.norm_sub_center_of_mem_boundary hp] at h2
    linarith
  nlinarith [C.radius_pos]

/-- Remark (`main.tex:162, 219, 297`): three illuminating points outside `C.closedDisc` suffice to
illuminate the entire boundary of any circular disc `C`. -/
theorem exists_three_points_illuminate_boundary (C : CircularDisc) :
    ∃ q₁ q₂ q₃ : Plane,
      q₁ ∉ C.closedDisc ∧ q₂ ∉ C.closedDisc ∧ q₃ ∉ C.closedDisc ∧
      ∀ p ∈ C.boundary, Illuminates C p q₁ ∨ Illuminates C p q₂ ∨ Illuminates C p q₃ := by
  let q₁ : Plane := C.center + (3 * C.radius) • mkPlane 1 0
  let q₂ : Plane := C.center + (3 * C.radius) • mkPlane (-1) 1
  let q₃ : Plane := C.center + (3 * C.radius) • mkPlane (-1) (-1)
  have hr : 0 < C.radius := C.radius_pos
  have hq₁ : q₁ ∉ C.closedDisc := by
    rw [CircularDisc.mem_closedDisc_iff, dist_eq_norm]
    have hsub : q₁ - C.center = (3 * C.radius) • mkPlane 1 0 := by simp [q₁]
    have hsq : ‖q₁ - C.center‖ ^ 2 = 9 * C.radius ^ 2 := by
      rw [hsub, norm_sq_plane_eq]
      simp [PiLp.smul_apply]
      ring
    nlinarith [norm_nonneg (q₁ - C.center)]
  have hq₂ : q₂ ∉ C.closedDisc := by
    rw [CircularDisc.mem_closedDisc_iff, dist_eq_norm]
    have hsub : q₂ - C.center = (3 * C.radius) • mkPlane (-1) 1 := by simp [q₂]
    have hsq : ‖q₂ - C.center‖ ^ 2 = 18 * C.radius ^ 2 := by
      rw [hsub, norm_sq_plane_eq]
      simp [PiLp.smul_apply]
      ring
    nlinarith [norm_nonneg (q₂ - C.center)]
  have hq₃ : q₃ ∉ C.closedDisc := by
    rw [CircularDisc.mem_closedDisc_iff, dist_eq_norm]
    have hsub : q₃ - C.center = (3 * C.radius) • mkPlane (-1) (-1) := by simp [q₃]
    have hsq : ‖q₃ - C.center‖ ^ 2 = 18 * C.radius ^ 2 := by
      rw [hsub, norm_sq_plane_eq]
      simp [PiLp.smul_apply]
      ring
    nlinarith [norm_nonneg (q₃ - C.center)]
  refine ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, fun p hp ↦ ?_⟩
  rw [illuminates_iff_mem_outerHalfPlane hp, illuminates_iff_mem_outerHalfPlane hp,
    illuminates_iff_mem_outerHalfPlane hp, mem_outerHalfPlane_iff, mem_outerHalfPlane_iff,
    mem_outerHalfPlane_iff]
  set x := (p - C.center) 0
  set y := (p - C.center) 1
  have hxy : x ^ 2 + y ^ 2 = C.radius ^ 2 := by
    have := C.norm_sub_center_of_mem_boundary hp
    rw [← norm_sq_plane_eq, this]
  have heval (v : Plane) :
      ⟪C.center + (3 * C.radius) • v - p, p - C.center⟫ =
        3 * C.radius * (v 0 * x + v 1 * y) - C.radius ^ 2 := by
    have hsub : C.center + (3 * C.radius) • v - p =
        (3 * C.radius) • v - (p - C.center) := by abel
    rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      C.norm_sub_center_of_mem_boundary hp, inner_plane_eq]
  rw [heval (mkPlane 1 0), heval (mkPlane (-1) 1), heval (mkPlane (-1) (-1))]
  simp only [mkPlane_apply_zero, mkPlane_apply_one]
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨h1, h2, h3⟩
  have hx1 : 3 * x < C.radius := by nlinarith
  have hx2 : 3 * (-x + y) < C.radius := by nlinarith
  have hx3 : 3 * (-x - y) < C.radius := by nlinarith
  have h_abs_x : -C.radius < 3 * x := by linarith
  have h_y_hi : 3 * y < 2 * C.radius := by linarith
  have h_y_lo : -(2 * C.radius) < 3 * y := by linarith
  nlinarith

/-! ### Lemma 2 (`\Llabel{slabillumination}`, `main.tex:209-215`) -/

/-- Every point of `C₁.closedDisc` lies in the outer half-plane of `C₂` at
`segmentIntersectionPoint C₂ C₁` when `C₁` and `C₂` are nonoverlapping. -/
theorem closedDisc_subset_outerHalfPlane_other {C₁ C₂ : CircularDisc}
    (h : Nonoverlapping C₁ C₂) :
    C₁.closedDisc ⊆ outerHalfPlane C₂ (segmentIntersectionPoint C₂ C₁) := by
  intro p hp
  rw [mem_outerHalfPlane_segmentIntersectionPoint_symm_iff h.center_ne]
  have hnorm : ‖p - C₁.center‖ ≤ C₁.radius := by
    simpa [CircularDisc.mem_closedDisc_iff, dist_eq_norm] using hp
  have hcs : ⟪p - C₁.center, unitDir C₁.center C₂.center⟫ ≤ C₁.radius := by
    calc ⟪p - C₁.center, unitDir C₁.center C₂.center⟫
        ≤ ‖p - C₁.center‖ * ‖unitDir C₁.center C₂.center‖ := real_inner_le_norm _ _
      _ = ‖p - C₁.center‖ := by rw [norm_unitDir h.center_ne, mul_one]
      _ ≤ C₁.radius := hnorm
  linarith [h.radius_add_lt_dist]

/-- **Lemma 2** (`\Llabel{slabillumination}`, `main.tex:209-215`): any point `q ∈ slab C₁ C₂`
illuminates both intersection points `segmentIntersectionPoint C₁ C₂` and
`segmentIntersectionPoint C₂ C₁`, unobstructed by both discs `C₁` and `C₂`. -/
theorem slab_illuminates_intersectionPoints {C₁ C₂ : CircularDisc}
    (h : Nonoverlapping C₁ C₂) {q : Plane} (hq : q ∈ slab C₁ C₂) :
    IlluminatesAmong {C₁, C₂} C₁ (segmentIntersectionPoint C₁ C₂) q ∧
      IlluminatesAmong {C₁, C₂} C₂ (segmentIntersectionPoint C₂ C₁) q := by
  have hp1 : segmentIntersectionPoint C₁ C₂ ∈ C₁.boundary :=
    segmentIntersectionPoint_mem_boundary h.center_ne
  have hp2 : segmentIntersectionPoint C₂ C₁ ∈ C₂.boundary :=
    segmentIntersectionPoint_mem_boundary h.center_ne.symm
  obtain ⟨hq1, hq2⟩ := mem_slab_outerHalfPlane_iff.mp hq
  have hp1_in_H2 : segmentIntersectionPoint C₁ C₂ ∈
      outerHalfPlane C₂ (segmentIntersectionPoint C₂ C₁) :=
    closedDisc_subset_outerHalfPlane_other h (C₁.boundary_subset_closedDisc hp1)
  have hp2_in_H1 : segmentIntersectionPoint C₂ C₁ ∈
      outerHalfPlane C₁ (segmentIntersectionPoint C₁ C₂) :=
    closedDisc_subset_outerHalfPlane_other h.symm (C₂.boundary_subset_closedDisc hp2)
  rw [illuminatesAmong_iff, illuminatesAmong_iff]
  refine ⟨⟨hp1, ?_⟩, ⟨hp2, ?_⟩⟩
  · intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with hD | hD
    · rw [hD]
      exact (illuminates_iff.mp (illuminates_of_mem_outerHalfPlane hp1 hq1)).2
    · rw [hD]
      exact (disjoint_outerHalfPlane_openDisc hp2).mono_left
        ((convex_outerHalfPlane C₂ _).segment_subset hp1_in_H2 hq2)
  · intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with hD | hD
    · rw [hD]
      exact (disjoint_outerHalfPlane_openDisc hp1).mono_left
        ((convex_outerHalfPlane C₁ _).segment_subset hp2_in_H1 hq1)
    · rw [hD]
      exact (illuminates_iff.mp (illuminates_of_mem_outerHalfPlane hp2 hq2)).2

/-- Equivalence form of **Lemma 2** (`\Llabel{slabillumination}`, `main.tex:209-215`): a point `q`
lies in `slab C₁ C₂` iff it illuminates both intersection points `segmentIntersectionPoint C₁ C₂`
and `segmentIntersectionPoint C₂ C₁`. -/
theorem mem_slab_iff_illuminates_intersectionPoints {C₁ C₂ : CircularDisc}
    (h : Nonoverlapping C₁ C₂) {q : Plane} :
    q ∈ slab C₁ C₂ ↔
      Illuminates C₁ (segmentIntersectionPoint C₁ C₂) q ∧
        Illuminates C₂ (segmentIntersectionPoint C₂ C₁) q := by
  have hp1 := segmentIntersectionPoint_mem_boundary h.center_ne
  have hp2 := segmentIntersectionPoint_mem_boundary h.center_ne.symm
  rw [illuminates_iff_mem_outerHalfPlane hp1, illuminates_iff_mem_outerHalfPlane hp2,
    mem_slab_outerHalfPlane_iff]

/-! ### Objective Arc Minor-Arc Angle Characterization (`main.tex:219`) -/

/-- For three discs with non-collinear centers, the central angle between the two edge
intersection points on `C₁` is strictly less than $\pi$ (so the objective arc has length strictly
less than half the boundary circumference, `main.tex:219`). -/
theorem angle_segmentIntersectionPoints_lt_pi {C₁ C₂ C₃ : CircularDisc}
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    InnerProductGeometry.angle
      (segmentIntersectionPoint C₁ C₂ - C₁.center)
      (segmentIntersectionPoint C₁ C₃ - C₁.center) < Real.pi := by
  have hdet_u : det2 (unitDir C₁.center C₂.center) (unitDir C₁.center C₃.center) ≠ 0 :=
    det2_unitDir_ne_zero haff
  have h12 : C₁.center ≠ C₂.center := by
    intro heq
    apply (affineIndependent_iff_det2_ne_zero _ _ _).mp haff
    simp [heq, det2]
  have h13 : C₁.center ≠ C₃.center := by
    intro heq
    apply (affineIndependent_iff_det2_ne_zero _ _ _).mp haff
    simp [heq, det2]
  rw [segmentIntersectionPoint_sub_center, segmentIntersectionPoint_sub_center,
    InnerProductGeometry.angle_smul_smul C₁.radius_ne_zero]
  set u := unitDir C₁.center C₂.center
  set v := unitDir C₁.center C₃.center
  have hle : InnerProductGeometry.angle u v ≤ Real.pi := InnerProductGeometry.angle_le_pi u v
  refine lt_of_le_of_ne hle ?_
  intro hpi
  have hcos : Real.cos (InnerProductGeometry.angle u v) = -1 := by
    rw [hpi, Real.cos_pi]
  rw [InnerProductGeometry.cos_angle, norm_unitDir h12, norm_unitDir h13, mul_one, div_one] at hcos
  have hlag := inner_sq_add_det2_sq u v
  rw [hcos, norm_unitDir h12, norm_unitDir h13] at hlag
  have hdet0 : det2 u v = 0 := by nlinarith
  exact hdet_u hdet0

/-- For unit vectors `u, v` in `Plane`, `Real.sin (InnerProductGeometry.angle u v) = |det2 u v|`. -/
private theorem sin_angle_eq_abs_det2 {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.sin (InnerProductGeometry.angle u v) = |det2 u v| := by
  have hsin_nn : 0 ≤ Real.sin (InnerProductGeometry.angle u v) :=
    InnerProductGeometry.sin_angle_nonneg u v
  have hcos : Real.cos (InnerProductGeometry.angle u v) = ⟪u, v⟫ := by
    rw [InnerProductGeometry.cos_angle, hu, hv, mul_one, div_one]
  have hsq : Real.sin (InnerProductGeometry.angle u v) ^ 2 = |det2 u v| ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)
    have h2 := inner_sq_add_det2_sq u v
    rw [hcos] at h1
    rw [hu, hv] at h2
    rw [sq_abs]
    linarith
  nlinarith [abs_nonneg (det2 u v)]

/-- Exact angle-sum characterization of the objective arc (`main.tex:219`): for non-collinear
centers and `p ∈ C₁.boundary`, `p ∈ objectiveArc C₁ C₂ C₃` iff the central angles from `p - c₁` to
the two intersection endpoints sum to the central angle between the endpoints (strictly `< π`). -/
theorem mem_objectiveArc_iff_angle_add {C₁ C₂ C₃ : CircularDisc}
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center])
    {p : Plane} (hp : p ∈ C₁.boundary) :
    p ∈ objectiveArc C₁ C₂ C₃ ↔
      InnerProductGeometry.angle (p - C₁.center) (segmentIntersectionPoint C₁ C₂ - C₁.center) +
          InnerProductGeometry.angle (p - C₁.center) (segmentIntersectionPoint C₁ C₃ - C₁.center) =
        InnerProductGeometry.angle (segmentIntersectionPoint C₁ C₂ - C₁.center)
          (segmentIntersectionPoint C₁ C₃ - C₁.center) := by
  have hdet_u : det2 (unitDir C₁.center C₂.center) (unitDir C₁.center C₃.center) ≠ 0 :=
    det2_unitDir_ne_zero haff
  have h12 : C₁.center ≠ C₂.center := by
    intro heq
    apply (affineIndependent_iff_det2_ne_zero _ _ _).mp haff
    simp [heq, det2]
  have h13 : C₁.center ≠ C₃.center := by
    intro heq
    apply (affineIndependent_iff_det2_ne_zero _ _ _).mp haff
    simp [heq, det2]
  set u := unitDir C₁.center C₂.center
  set v := unitDir C₁.center C₃.center
  set w := C₁.radius⁻¹ • (p - C₁.center)
  have hu : ‖u‖ = 1 := norm_unitDir h12
  have hv : ‖v‖ = 1 := norm_unitDir h13
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr C₁.radius_nonneg),
      C₁.norm_sub_center_of_mem_boundary hp, inv_mul_cancel₀ C₁.radius_ne_zero]
  have hp_eq : p - C₁.center = C₁.radius • w := by
    simp only [w, smul_smul, mul_inv_cancel₀ C₁.radius_ne_zero, one_smul]
  have hang_wu : InnerProductGeometry.angle (p - C₁.center)
      (segmentIntersectionPoint C₁ C₂ - C₁.center) = InnerProductGeometry.angle u w := by
    rw [hp_eq, segmentIntersectionPoint_sub_center,
      InnerProductGeometry.angle_smul_smul C₁.radius_ne_zero, InnerProductGeometry.angle_comm]
  have hang_wv : InnerProductGeometry.angle (p - C₁.center)
      (segmentIntersectionPoint C₁ C₃ - C₁.center) = InnerProductGeometry.angle w v := by
    rw [hp_eq, segmentIntersectionPoint_sub_center,
      InnerProductGeometry.angle_smul_smul C₁.radius_ne_zero]
  have hang_uv : InnerProductGeometry.angle (segmentIntersectionPoint C₁ C₂ - C₁.center)
      (segmentIntersectionPoint C₁ C₃ - C₁.center) = InnerProductGeometry.angle u v := by
    rw [segmentIntersectionPoint_sub_center, segmentIntersectionPoint_sub_center,
      InnerProductGeometry.angle_smul_smul C₁.radius_ne_zero]
  rw [hang_wu, hang_wv, hang_uv]
  have hlt_pi : InnerProductGeometry.angle u v < Real.pi := by
    rw [← hang_uv]
    exact angle_segmentIntersectionPoints_lt_pi haff
  have hid_cos (x : Plane) (hx : ‖x‖ = 1) :
      ⟪u, x⟫ * ⟪x, v⟫ - det2 u x * det2 x v = ⟪u, v⟫ := by
    have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by rw [← norm_sq_plane_eq, hx, one_pow]
    rw [inner_plane_eq, inner_plane_eq, inner_plane_eq, det2, det2]
    linear_combination (u 0 * v 0 + u 1 * v 1) * hxsq
  have hid_sin (x : Plane) (hx : ‖x‖ = 1) :
      det2 u x * ⟪x, v⟫ + ⟪u, x⟫ * det2 x v = det2 u v := by
    have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by rw [← norm_sq_plane_eq, hx, one_pow]
    rw [inner_plane_eq, inner_plane_eq, det2, det2, det2]
    linear_combination (u 0 * v 1 - u 1 * v 0) * hxsq
  have hdir : ∀ x : Plane, ‖x‖ = 1 →
      (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • u + b • v) →
      InnerProductGeometry.angle u x + InnerProductGeometry.angle x v =
        InnerProductGeometry.angle u v := by
    rintro x hx ⟨a, b, ha, hb, hxeq⟩
    have hdux : det2 u x = b * det2 u v := by
      rw [hxeq, det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add]
    have hdxv : det2 x v = a * det2 u v := by
      rw [hxeq, det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero]
    have hcos_eq :
        Real.cos (InnerProductGeometry.angle u x + InnerProductGeometry.angle x v) =
          Real.cos (InnerProductGeometry.angle u v) := by
      rw [Real.cos_add, InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
        InnerProductGeometry.cos_angle, sin_angle_eq_abs_det2 hu hx, sin_angle_eq_abs_det2 hx hv]
      simp only [hu, hv, hx, mul_one, div_one]
      rw [← abs_mul, hdux, hdxv,
        show b * det2 u v * (a * det2 u v) = (a * b) * det2 u v ^ 2 by ring,
        abs_of_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)),
        show a * b * det2 u v ^ 2 = det2 u x * det2 x v by rw [hdux, hdxv]; ring]
      exact hid_cos x hx
    have hsin_pos :
        0 < Real.sin (InnerProductGeometry.angle u x + InnerProductGeometry.angle x v) := by
      rw [Real.sin_add, sin_angle_eq_abs_det2 hu hx, sin_angle_eq_abs_det2 hx hv,
        InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle]
      simp only [hu, hv, hx, mul_one, div_one]
      rw [hdux, hdxv, abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg ha]
      have hfactor :
          b * |det2 u v| * ⟪x, v⟫ + ⟪u, x⟫ * (a * |det2 u v|) =
            |det2 u v| * (b * ⟪x, v⟫ + a * ⟪u, x⟫) := by ring
      rw [hfactor]
      have hval : b * ⟪x, v⟫ + a * ⟪u, x⟫ = 1 := by
        have h1 := hid_sin x hx
        rw [hdux, hdxv] at h1
        have h2 : (b * ⟪x, v⟫ + a * ⟪u, x⟫) * det2 u v = 1 * det2 u v := by linarith
        exact mul_right_cancel₀ hdet_u h2
      rw [hval, mul_one]
      exact abs_pos.mpr hdet_u
    have hsum_nn : 0 ≤ InnerProductGeometry.angle u x + InnerProductGeometry.angle x v :=
      add_nonneg (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_nonneg _ _)
    have hsum_le_pi :
        InnerProductGeometry.angle u x + InnerProductGeometry.angle x v ≤ Real.pi := by
      by_contra hgt
      push Not at hgt
      have hle2 :
          InnerProductGeometry.angle u x + InnerProductGeometry.angle x v ≤ 2 * Real.pi := by
        linarith [InnerProductGeometry.angle_le_pi u x, InnerProductGeometry.angle_le_pi x v]
      have hsin_np :
          Real.sin (InnerProductGeometry.angle u x + InnerProductGeometry.angle x v) ≤ 0 := by
        have hshift :
            Real.sin (InnerProductGeometry.angle u x + InnerProductGeometry.angle x v) =
              -Real.sin (InnerProductGeometry.angle u x + InnerProductGeometry.angle x v -
                Real.pi) := by
          rw [Real.sin_sub_pi, neg_neg]
        rw [hshift]
        exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      linarith
    exact Real.injOn_cos ⟨hsum_nn, hsum_le_pi⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hcos_eq
  constructor
  · intro hp_arc
    rcases (mem_objectiveArc_iff.mp hp_arc).2 with ⟨a, b, ha, hb, heq⟩
    apply hdir w hw
    refine ⟨a, b, ha, hb, ?_⟩
    rw [segmentIntersectionPoint_sub_center, segmentIntersectionPoint_sub_center] at heq
    have hscaled : C₁.radius • w = C₁.radius • (a • u + b • v) := by
      rw [← hp_eq, heq]
      module
    exact smul_right_injective Plane C₁.radius_ne_zero hscaled
  · intro hang_eq
    rw [mem_objectiveArc_iff]
    refine ⟨hp, det2 w v / det2 u v, det2 u w / det2 u v, ?_, ?_, ?_⟩
    · have hcos := congrArg Real.cos hang_eq
      rw [Real.cos_add, InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
        InnerProductGeometry.cos_angle, sin_angle_eq_abs_det2 hu hw,
        sin_angle_eq_abs_det2 hw hv] at hcos
      simp only [hu, hv, hw, mul_one, div_one] at hcos
      have hprod_nn : 0 ≤ det2 u w * det2 w v := by
        have h1 := hid_cos w hw
        have habs : |det2 u w| * |det2 w v| = det2 u w * det2 w v := by linarith
        rw [← habs]
        exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hab_nn : 0 ≤ (det2 w v / det2 u v) * (det2 u w / det2 u v) := by
        rw [div_mul_div_comm, mul_comm (det2 w v)]
        exact div_nonneg hprod_nn (mul_self_nonneg _)
      by_contra ha_lt
      push Not at ha_lt
      have hb_le : det2 u w / det2 u v ≤ 0 := by
        by_contra hb_gt
        push Not at hb_gt
        nlinarith [mul_neg_of_neg_of_pos ha_lt hb_gt]
      have hneg_w : -w = (-(det2 w v / det2 u v)) • u + (-(det2 u w / det2 u v)) • v := by
        have hcr := cramer_plane hdet_u w
        conv_lhs => rw [hcr]
        module
      have hang_neg := hdir (-w) (by rw [norm_neg, hw])
        ⟨-(det2 w v / det2 u v), -(det2 u w / det2 u v), by linarith, by linarith, hneg_w⟩
      rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_left] at hang_neg
      linarith
    · have hcos := congrArg Real.cos hang_eq
      rw [Real.cos_add, InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
        InnerProductGeometry.cos_angle, sin_angle_eq_abs_det2 hu hw,
        sin_angle_eq_abs_det2 hw hv] at hcos
      simp only [hu, hv, hw, mul_one, div_one] at hcos
      have hprod_nn : 0 ≤ det2 u w * det2 w v := by
        have h1 := hid_cos w hw
        have habs : |det2 u w| * |det2 w v| = det2 u w * det2 w v := by linarith
        rw [← habs]
        exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hab_nn : 0 ≤ (det2 w v / det2 u v) * (det2 u w / det2 u v) := by
        rw [div_mul_div_comm, mul_comm (det2 w v)]
        exact div_nonneg hprod_nn (mul_self_nonneg _)
      by_contra hb_lt
      push Not at hb_lt
      have ha_le : det2 w v / det2 u v ≤ 0 := by
        by_contra ha_gt
        push Not at ha_gt
        nlinarith [mul_neg_of_pos_of_neg ha_gt hb_lt]
      have hneg_w : -w = (-(det2 w v / det2 u v)) • u + (-(det2 u w / det2 u v)) • v := by
        have hcr := cramer_plane hdet_u w
        conv_lhs => rw [hcr]
        module
      have hang_neg := hdir (-w) (by rw [norm_neg, hw])
        ⟨-(det2 w v / det2 u v), -(det2 u w / det2 u v), by linarith, by linarith, hneg_w⟩
      rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_left] at hang_neg
      linarith
    · rw [hp_eq, segmentIntersectionPoint_sub_center, segmentIntersectionPoint_sub_center]
      have hcr := cramer_plane hdet_u w
      conv_lhs => rw [hcr]
      module

/-! ### Theorem 1 (`\Tlabel{feasible}`, `main.tex:244-250`) -/

/-- Any point `q ∈ feasibleRegion C₁ C₂ C₃` illuminates every point `p ∈ objectiveArc C₁ C₂ C₃`,
unobstructed by all three discs `C₁, C₂, C₃`. -/
theorem feasibleRegion_illuminates_objectiveArc_left {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h13 : Nonoverlapping C₁ C₃)
    {q : Plane} (hq : q ∈ feasibleRegion C₁ C₂ C₃)
    {p : Plane} (hp : p ∈ objectiveArc C₁ C₂ C₃) :
    IlluminatesAmong {C₁, C₂, C₃} C₁ p q := by
  rcases mem_objectiveArc_iff.mp hp with ⟨hp_bnd, a, b, ha, hb, hp_eq⟩
  have hq12 : q ∈ slab C₁ C₂ := (mem_feasibleRegion_iff.mp hq).1
  have hq13 : q ∈ slab C₁ C₃ := (mem_feasibleRegion_iff.mp hq).2.2
  -- First show `q ∈ outerHalfPlane C₁ p` so `C₁` does not obstruct `[p, q]`.
  have hab_ge_one : 1 ≤ a + b := by
    have htri : ‖p - C₁.center‖ ≤
        ‖a • (segmentIntersectionPoint C₁ C₂ - C₁.center)‖ +
          ‖b • (segmentIntersectionPoint C₁ C₃ - C₁.center)‖ := by
      rw [hp_eq]
      exact norm_add_le _ _
    rw [C₁.norm_sub_center_of_mem_boundary hp_bnd, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      C₁.norm_sub_center_of_mem_boundary (segmentIntersectionPoint_mem_boundary h12.center_ne),
      C₁.norm_sub_center_of_mem_boundary (segmentIntersectionPoint_mem_boundary h13.center_ne)]
      at htri
    nlinarith [C₁.radius_pos]
  have hq_H12 : C₁.radius ≤ ⟪q - C₁.center, unitDir C₁.center C₂.center⟫ :=
    (mem_slab_iff h12.center_ne).mp hq12 |>.1
  have hq_H13 : C₁.radius ≤ ⟪q - C₁.center, unitDir C₁.center C₃.center⟫ :=
    (mem_slab_iff h13.center_ne).mp hq13 |>.1
  have hq_Hp : q ∈ outerHalfPlane C₁ p := by
    rw [mem_outerHalfPlane_iff]
    have hsub : q - p = (q - C₁.center) - (p - C₁.center) := by abel
    rw [hsub, inner_sub_left, real_inner_self_eq_norm_sq,
      C₁.norm_sub_center_of_mem_boundary hp_bnd, hp_eq,
      segmentIntersectionPoint_sub_center, segmentIntersectionPoint_sub_center,
      inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
    have hterm1 : a * (C₁.radius * C₁.radius) ≤
        a * (C₁.radius * ⟪q - C₁.center, unitDir C₁.center C₂.center⟫) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_H12 C₁.radius_nonneg) ha
    have hterm2 : b * (C₁.radius * C₁.radius) ≤
        b * (C₁.radius * ⟪q - C₁.center, unitDir C₁.center C₃.center⟫) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_H13 C₁.radius_nonneg) hb
    nlinarith [C₁.radius_pos]
  -- Now verify `[p, q]` avoids `C₁.openDisc`, `C₂.openDisc`, and `C₃.openDisc`.
  rw [illuminatesAmong_iff]
  refine ⟨hp_bnd, ?_⟩
  intro D hD
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
  rcases hD with hD | hD | hD
  · rw [hD]
    exact (illuminates_iff.mp (illuminates_of_mem_outerHalfPlane hp_bnd hq_Hp)).2
  · rw [hD]
    have hp_H2 : p ∈ outerHalfPlane C₂ (segmentIntersectionPoint C₂ C₁) :=
      closedDisc_subset_outerHalfPlane_other h12 (C₁.boundary_subset_closedDisc hp_bnd)
    exact (disjoint_outerHalfPlane_openDisc
      (segmentIntersectionPoint_mem_boundary h12.center_ne.symm)).mono_left
      ((convex_outerHalfPlane C₂ _).segment_subset hp_H2 (mem_slab_outerHalfPlane_iff.mp hq12).2)
  · rw [hD]
    have hp_H3 : p ∈ outerHalfPlane C₃ (segmentIntersectionPoint C₃ C₁) :=
      closedDisc_subset_outerHalfPlane_other h13 (C₁.boundary_subset_closedDisc hp_bnd)
    exact (disjoint_outerHalfPlane_openDisc
      (segmentIntersectionPoint_mem_boundary h13.center_ne.symm)).mono_left
      ((convex_outerHalfPlane C₃ _).segment_subset hp_H3
        (mem_slab_outerHalfPlane_iff.mp hq13).2)

/-- **Theorem 1** (`\Tlabel{feasible}`, `main.tex:244-250`): any point `q` in the feasible region
of three pairwise nonoverlapping circular discs `C₁, C₂, C₃` illuminates all three objective arcs,
unobstructed by all three discs. -/
theorem feasibleRegion_illuminates_all_objectiveArcs {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃) (h13 : Nonoverlapping C₁ C₃)
    {q : Plane} (hq : q ∈ feasibleRegion C₁ C₂ C₃) :
    (∀ p ∈ objectiveArc C₁ C₂ C₃, IlluminatesAmong {C₁, C₂, C₃} C₁ p q) ∧
      (∀ p ∈ objectiveArc C₂ C₁ C₃, IlluminatesAmong {C₁, C₂, C₃} C₂ p q) ∧
      (∀ p ∈ objectiveArc C₃ C₁ C₂, IlluminatesAmong {C₁, C₂, C₃} C₃ p q) := by
  have hS12 : ({C₂, C₁, C₃} : Set CircularDisc) = {C₁, C₂, C₃} := by
    ext D; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hS3 : ({C₃, C₁, C₂} : Set CircularDisc) = {C₁, C₂, C₃} := by
    ext D; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨fun p hp ↦ feasibleRegion_illuminates_objectiveArc_left h12 h13 hq hp, ?_, ?_⟩
  · intro p hp
    have hq' : q ∈ feasibleRegion C₂ C₁ C₃ := by rwa [← feasibleRegion_comm₁₂]
    have h := feasibleRegion_illuminates_objectiveArc_left h12.symm h23 hq' hp
    rwa [hS12] at h
  · intro p hp
    have hq' : q ∈ feasibleRegion C₃ C₁ C₂ := by
      rw [feasibleRegion_cycle, feasibleRegion_cycle] at hq
      exact hq
    have h := feasibleRegion_illuminates_objectiveArc_left h13.symm h23.symm hq' hp
    rwa [hS3] at h

/-! ### Laguerre Radical Center, Voronoi Remark (`main.tex:283`), and 3D Lifting (`main.tex:170`) -/

/-- The radical center (Laguerre Voronoi vertex) of three discs `C₁, C₂, C₃`: the unique point
with equal Laguerre power distance to `C₁, C₂, C₃` when their centers are non-collinear. -/
def radicalCenter (C₁ C₂ C₃ : CircularDisc) : Plane :=
  solveInner2 (C₂.center - C₁.center) (C₃.center - C₁.center)
    ((‖C₂.center‖ ^ 2 - C₂.radius ^ 2 - (‖C₁.center‖ ^ 2 - C₁.radius ^ 2)) / 2)
    ((‖C₃.center‖ ^ 2 - C₃.radius ^ 2 - (‖C₁.center‖ ^ 2 - C₁.radius ^ 2)) / 2)

/-- Helper expressing `laguerreDistance p C₁ = laguerreDistance p C₂` as an inner-product equation.
-/
theorem laguerreDistance_eq_iff (C₁ C₂ : CircularDisc) (p : Plane) :
    laguerreDistance p C₁ = laguerreDistance p C₂ ↔
      2 * ⟪p, C₂.center - C₁.center⟫ =
        ‖C₂.center‖ ^ 2 - C₂.radius ^ 2 - (‖C₁.center‖ ^ 2 - C₁.radius ^ 2) := by
  rw [laguerreDistance_eq, laguerreDistance_eq, dist_eq_norm, dist_eq_norm,
    norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- For three discs with non-collinear centers, `radicalCenter C₁ C₂ C₃` has equal Laguerre power
distance to all three discs. -/
theorem laguerreDistance_radicalCenter {C₁ C₂ C₃ : CircularDisc}
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    laguerreDistance (radicalCenter C₁ C₂ C₃) C₁ =
        laguerreDistance (radicalCenter C₁ C₂ C₃) C₂ ∧
      laguerreDistance (radicalCenter C₁ C₂ C₃) C₂ =
        laguerreDistance (radicalCenter C₁ C₂ C₃) C₃ := by
  have hdet : det2 (C₂.center - C₁.center) (C₃.center - C₁.center) ≠ 0 :=
    (affineIndependent_iff_det2_ne_zero _ _ _).mp haff
  have h12 : laguerreDistance (radicalCenter C₁ C₂ C₃) C₁ =
      laguerreDistance (radicalCenter C₁ C₂ C₃) C₂ := by
    rw [laguerreDistance_eq_iff, radicalCenter, inner_solveInner2_left hdet]
    ring
  have h13 : laguerreDistance (radicalCenter C₁ C₂ C₃) C₁ =
      laguerreDistance (radicalCenter C₁ C₂ C₃) C₃ := by
    rw [laguerreDistance_eq_iff, radicalCenter, inner_solveInner2_right hdet]
    ring
  exact ⟨h12, h12.symm.trans h13⟩

/-- Uniqueness of the radical center for non-collinear centers. -/
theorem eq_radicalCenter_of_laguerreDistance_eq {C₁ C₂ C₃ : CircularDisc}
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) {o : Plane}
    (h12 : laguerreDistance o C₁ = laguerreDistance o C₂)
    (h23 : laguerreDistance o C₂ = laguerreDistance o C₃) :
    o = radicalCenter C₁ C₂ C₃ := by
  have hdet : det2 (C₂.center - C₁.center) (C₃.center - C₁.center) ≠ 0 :=
    (affineIndependent_iff_det2_ne_zero _ _ _).mp haff
  have e12 := (laguerreDistance_eq_iff C₁ C₂ o).mp h12
  have e13 := (laguerreDistance_eq_iff C₁ C₃ o).mp (h12.trans h23)
  exact eq_solveInner2_of_inner_eq hdet (by linarith) (by linarith)

/-- Any point with equal Laguerre power distance to two nonoverlapping discs lies strictly inside
both bounding half-planes of their slab `slab C₁ C₂`. -/
theorem inner_strict_bounds_of_laguerreDistance_eq {C₁ C₂ : CircularDisc}
    (h : Nonoverlapping C₁ C₂) {o : Plane}
    (heq : laguerreDistance o C₁ = laguerreDistance o C₂) :
    C₁.radius < ⟪o - C₁.center, unitDir C₁.center C₂.center⟫ ∧
      ⟪o - C₁.center, unitDir C₁.center C₂.center⟫ <
        dist C₁.center C₂.center - C₂.radius := by
  have hd : 0 < dist C₁.center C₂.center := h.dist_pos
  have hgap : 0 < dist C₁.center C₂.center - C₁.radius - C₂.radius := by
    linarith [h.radius_add_lt_dist]
  have hval : 2 * dist C₁.center C₂.center * ⟪o - C₁.center, unitDir C₁.center C₂.center⟫ =
      dist C₁.center C₂.center ^ 2 + C₁.radius ^ 2 - C₂.radius ^ 2 := by
    have hdiff : laguerreDistance o C₁ - laguerreDistance o C₂ = 0 := sub_eq_zero.mpr heq
    rw [laguerreDistance_eq, laguerreDistance_eq, dist_eq_norm, dist_eq_norm] at hdiff
    have hnorm2 : ‖o - C₂.center‖ ^ 2 =
        ‖o - C₁.center‖ ^ 2 -
          2 * (dist C₁.center C₂.center * ⟪o - C₁.center, unitDir C₁.center C₂.center⟫) +
          dist C₁.center C₂.center ^ 2 := by
      have hsplit : o - C₂.center = (o - C₁.center) - dist C₁.center C₂.center •
          unitDir C₁.center C₂.center := by
        rw [dist_smul_unitDir h.center_ne]
        abel
      rw [hsplit, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hd.le,
        norm_unitDir h.center_ne, mul_one, inner_smul_right]
    linarith
  constructor
  · have hpos : 0 < (dist C₁.center C₂.center - C₁.radius - C₂.radius) *
        (dist C₁.center C₂.center - C₁.radius + C₂.radius) :=
      mul_pos hgap (by linarith [C₂.radius_pos])
    nlinarith
  · have hpos : 0 < (dist C₁.center C₂.center - C₁.radius - C₂.radius) *
        (dist C₁.center C₂.center + C₁.radius - C₂.radius) :=
      mul_pos hgap (by linarith [C₁.radius_pos])
    nlinarith

/-- For three pairwise nonoverlapping discs with non-collinear centers, the radical center lies in
the topological interior of `feasibleRegion C₁ C₂ C₃`. -/
theorem radicalCenter_mem_interior_feasibleRegion {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃) (h13 : Nonoverlapping C₁ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    radicalCenter C₁ C₂ C₃ ∈ interior (feasibleRegion C₁ C₂ C₃) := by
  set o := radicalCenter C₁ C₂ C₃
  obtain ⟨heq12, heq23⟩ := laguerreDistance_radicalCenter haff
  have heq13 : laguerreDistance o C₁ = laguerreDistance o C₃ := heq12.trans heq23
  have hb12 := inner_strict_bounds_of_laguerreDistance_eq h12 heq12
  have hb23 := inner_strict_bounds_of_laguerreDistance_eq h23 heq23
  have hb13 := inner_strict_bounds_of_laguerreDistance_eq h13 heq13
  let openSlab (A B : CircularDisc) : Set Plane :=
    {x | A.radius < ⟪x - A.center, unitDir A.center B.center⟫} ∩
      {x | ⟪x - A.center, unitDir A.center B.center⟫ < dist A.center B.center - B.radius}
  have hopen : ∀ A B : CircularDisc, IsOpen (openSlab A B) := fun A B ↦
    (isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)).inter
      (isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const) continuous_const)
  have hsub : ∀ A B : CircularDisc, A.center ≠ B.center → openSlab A B ⊆ slab A B := by
    intro A B hne x hx
    rw [mem_slab_iff hne]
    exact ⟨hx.1.le, hx.2.le⟩
  have hU_open : IsOpen (openSlab C₁ C₂ ∩ openSlab C₂ C₃ ∩ openSlab C₁ C₃) :=
    ((hopen C₁ C₂).inter (hopen C₂ C₃)).inter (hopen C₁ C₃)
  have hU_sub : openSlab C₁ C₂ ∩ openSlab C₂ C₃ ∩ openSlab C₁ C₃ ⊆ feasibleRegion C₁ C₂ C₃ := by
    intro x hx
    rw [mem_feasibleRegion_iff]
    exact ⟨hsub C₁ C₂ h12.center_ne hx.1.1, hsub C₂ C₃ h23.center_ne hx.1.2,
      hsub C₁ C₃ h13.center_ne hx.2⟩
  exact mem_interior.mpr ⟨_, hU_sub, hU_open, ⟨⟨hb12, hb23⟩, hb13⟩⟩

/-- Every feasible region of three pairwise nonoverlapping non-collinear discs has nonempty
interior. -/
theorem interior_feasibleRegion_nonempty {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃) (h13 : Nonoverlapping C₁ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]) :
    (interior (feasibleRegion C₁ C₂ C₃)).Nonempty :=
  ⟨radicalCenter C₁ C₂ C₃, radicalCenter_mem_interior_feasibleRegion h12 h23 h13 haff⟩

/-- Voronoi remark (`main.tex:283`): for two circular discs of equal radius and distinct centers,
the Voronoi perpendicular bisector coincides with the middle line of `slab C₁ C₂`. -/
theorem voronoiBisector_eq_slabMiddleLine {C₁ C₂ : CircularDisc}
    (hne : C₁.center ≠ C₂.center) (hr : C₁.radius = C₂.radius) :
    {q : Plane | dist q C₁.center = dist q C₂.center} = slabMiddleLine C₁ C₂ := by
  ext q
  rw [Set.mem_ofPred_eq, mem_slabMiddleLine_iff]
  have hd : 0 < dist C₁.center C₂.center := dist_pos.mpr hne
  have hsq : dist q C₁.center = dist q C₂.center ↔
      dist q C₁.center ^ 2 = dist q C₂.center ^ 2 := by
    constructor
    · intro h; rw [h]
    · intro h; nlinarith [dist_nonneg (x := q) (y := C₁.center),
        dist_nonneg (x := q) (y := C₂.center)]
  rw [hsq, dist_eq_norm, dist_eq_norm]
  have hnorm2 : ‖q - C₂.center‖ ^ 2 =
      ‖q - C₁.center‖ ^ 2 -
        2 * (dist C₁.center C₂.center * ⟪q - C₁.center, unitDir C₁.center C₂.center⟫) +
        dist C₁.center C₂.center ^ 2 := by
    have hsplit : q - C₂.center =
        (q - C₁.center) - dist C₁.center C₂.center • unitDir C₁.center C₂.center := by
      rw [dist_smul_unitDir hne]
      abel
    rw [hsplit, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hd.le,
      norm_unitDir hne, mul_one, inner_smul_right]
  rw [hnorm2, hr]
  constructor
  · intro h
    have hmul : 2 * dist C₁.center C₂.center * ⟪q - C₁.center, unitDir C₁.center C₂.center⟫ =
        dist C₁.center C₂.center * dist C₁.center C₂.center := by linarith
    have hdiv : 2 * ⟪q - C₁.center, unitDir C₁.center C₂.center⟫ = dist C₁.center C₂.center :=
      mul_left_cancel₀ hd.ne' (by linarith)
    linarith
  · intro h
    have : 2 * ⟪q - C₁.center, unitDir C₁.center C₂.center⟫ = dist C₁.center C₂.center := by
      linarith
    nlinarith

/-- Voronoi remark (`main.tex:283`): for three equal-radius pairwise nonoverlapping circular discs
with non-collinear centers, any Voronoi vertex (equidistant from the three centers) lies in the
interior of `feasibleRegion C₁ C₂ C₃`, hence in `feasibleRegion C₁ C₂ C₃`. -/
theorem voronoiVertex_mem_feasibleRegion {C₁ C₂ C₃ : CircularDisc}
    (h12 : Nonoverlapping C₁ C₂) (h23 : Nonoverlapping C₂ C₃) (h13 : Nonoverlapping C₁ C₃)
    (haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center])
    (hr12 : C₁.radius = C₂.radius) (hr23 : C₂.radius = C₃.radius)
    {v : Plane} (hd12 : dist v C₁.center = dist v C₂.center)
    (hd23 : dist v C₂.center = dist v C₃.center) :
    v ∈ feasibleRegion C₁ C₂ C₃ := by
  have hl12 : laguerreDistance v C₁ = laguerreDistance v C₂ := by
    rw [laguerreDistance_eq, laguerreDistance_eq, hd12, hr12]
  have hl23 : laguerreDistance v C₂ = laguerreDistance v C₃ := by
    rw [laguerreDistance_eq, laguerreDistance_eq, hd23, hr23]
  have hv_eq : v = radicalCenter C₁ C₂ C₃ :=
    eq_radicalCenter_of_laguerreDistance_eq haff hl12 hl23
  rw [hv_eq]
  exact interior_subset (radicalCenter_mem_interior_feasibleRegion h12 h23 h13 haff)

/-- 3D paraboloid lifting duality (`main.tex:170`): for any family of discs `G` and any point
`o : Plane`, a site `G i` minimizes the Laguerre power distance at `o` iff the lifted 3D point
`laguerreLift (G i)` minimizes the linear lower-hull support functional
`z ↦ z 2 - 2 (o 0 * z 0 + o 1 * z 1)` among all lifted points `laguerreLift (G j)`. -/
theorem laguerreLift_lowerHull_iff {ι : Type*} (G : ι → CircularDisc) (o : Plane) (i : ι) :
    o ∈ closedLaguerreVoronoiCell G i ↔
      ∀ j : ι,
        (laguerreLift (G i) 2 - 2 * (o 0 * laguerreLift (G i) 0 + o 1 * laguerreLift (G i) 1)) ≤
          (laguerreLift (G j) 2 - 2 * (o 0 * laguerreLift (G j) 0 + o 1 * laguerreLift (G j) 1)) :=
  by
  simp only [mem_closedLaguerreVoronoiCell_iff]
  refine forall_congr' fun j ↦ ?_
  have hi := laguerreLift_height_eq o (G i)
  have hj := laguerreLift_height_eq o (G j)
  have hci : o 0 * laguerreLift (G i) 0 + o 1 * laguerreLift (G i) 1 = ⟪o, (G i).center⟫ := by
    rw [inner_plane_eq, laguerreLift_apply_zero, laguerreLift_apply_one]
  have hcj : o 0 * laguerreLift (G j) 0 + o 1 * laguerreLift (G j) 1 = ⟪o, (G j).center⟫ := by
    rw [inner_plane_eq, laguerreLift_apply_zero, laguerreLift_apply_one]
  rw [hci, hcj]
  constructor <;> intro h <;> linarith

end

end Papers.arxiv_2503_20440
