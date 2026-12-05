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

public import Papers.arxiv_2510_22386.CubeDefs
public import Papers.arxiv_2510_22386.AffineRobot

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7 (Part 2): Theorem 4 (Cubical and Parallelepiped Robots)

This module formalizes the parametric-plane arguments of Sections 7.1–7.3 of `arXiv:2510.22386` and
proves **Theorem 4** (`\label{thm_box_wo_one_case}`, `main.tex:105–107`):

* `card_unitCube_triple_contacts_wo_three_nonparallel_edges_explicit`: explicit quadratic bound in
  `(scene.vertexCount, scene.edgeCount, scene.faceCount)` for the unit cube `unitCubeRobot`.
* `card_unitCube_triple_contacts_wo_three_nonparallel_edges`: `O(n²)` bound for `unitCubeRobot`
  under `HasLinearFeatureComplexity cE cF`.
* `card_parallelepiped_triple_contacts_wo_three_nonparallel_edges`: affine-invariant `O(n²)` bound
  for any translating box or parallelepiped `unitCubeRobot.mapAffine φ` (`main.tex:70, 344`).
-/

namespace Papers.arxiv_2510_22386

open Set

private lemma convex_triangle_relint_cube (T : ObstacleTriangle) : Convex ℝ T.relint := by
  rintro _ ⟨u₁, v₁, w₁, hu₁, hv₁, hw₁, hs₁, rfl⟩ _ ⟨u₂, v₂, w₂, hu₂, hv₂, hw₂, hs₂, rfl⟩
    a b ha hb hab
  have hpos : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < a * x + b * y := fun hx hy => by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · nlinarith [lt_of_le_of_ne ha (Ne.symm ha0)]
  refine ⟨a * u₁ + b * u₂, a * v₁ + b * v₂, a * w₁ + b * w₂, hpos hu₁ hu₂, hpos hv₁ hv₂,
    hpos hw₁ hw₂, by linear_combination a * hs₁ + b * hs₂ + hab, ?_⟩
  module

private lemma ncard_biUnion_const_le_c {ι α : Type*} (s : Finset ι) (F : ι → Set α) (C : ℕ)
    (hfin : ∀ i ∈ s, (F i).Finite) (hcard : ∀ i ∈ s, (F i).ncard ≤ C) :
    (⋃ i ∈ (s : Set ι), F i).Finite ∧ (⋃ i ∈ (s : Set ι), F i).ncard ≤ s.card * C := by
  classical
  have hsum : (⋃ i ∈ (s : Set ι), F i).Finite ∧
      (⋃ i ∈ (s : Set ι), F i).ncard ≤ ∑ i ∈ s, (F i).ncard := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        have hfa := hfin a (Finset.mem_insert_self a s)
        have hih := ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
          (fun i hi => hcard i (Finset.mem_insert_of_mem hi))
        have hEq : (⋃ i ∈ ((insert a s : Finset ι) : Set ι), F i) =
            F a ∪ ⋃ i ∈ (s : Set ι), F i := by ext x; simp
        rw [hEq, Finset.sum_insert ha]
        exact ⟨hfa.union hih.1, (Set.ncard_union_le _ _).trans (Nat.add_le_add_left hih.2 _)⟩
  refine ⟨hsum.1, hsum.2.trans ?_⟩
  calc ∑ i ∈ s, (F i).ncard ≤ ∑ _i ∈ s, C := Finset.sum_le_sum hcard
    _ = s.card * C := by rw [Finset.sum_const, smul_eq_mul]

private lemma det3_edge_axes_ne_zero {scene : ObstacleScene}
    (hgp : InGeneralPosition unitCubeRobot scene) {ax₁ ax₂ : Fin 3} (hne : ax₁ ≠ ax₂)
    {eC : ObstacleEdge} (heC : eC ∈ scene.allEdges) :
    inner ℝ (cross3 eC.dir (cubeAxisVec ax₁)) (cubeAxisVec ax₂) ≠ 0 := by
  have hcases : ax₂ = axisNext ax₁ ∨ ax₂ = axisPrev ax₁ := by
    fin_cases ax₁ <;> fin_cases ax₂ <;> simp  at hne ⊢
  rcases hcases with rfl | rfl
  · have htr := hgp.edge_not_parallel_robotFace eC heC (cubeFace (axisPrev ax₁) 0)
      ((mem_unitCubeRobot_faces _).mpr ⟨axisPrev ax₁, 0, rfl⟩)
    have hcalc : inner ℝ (cross3 eC.dir (cubeAxisVec ax₁)) (cubeAxisVec (axisNext ax₁)) =
        eC.dir (axisPrev ax₁) := by
      fin_cases ax₁ <;>
        simp [inner_point3]
    rw [hcalc]
    simpa [inner_cubeAxisVec] using htr
  · have htr := hgp.edge_not_parallel_robotFace eC heC (cubeFace (axisNext ax₁) 0)
      ((mem_unitCubeRobot_faces _).mpr ⟨axisNext ax₁, 0, rfl⟩)
    have hcalc : inner ℝ (cross3 eC.dir (cubeAxisVec ax₁)) (cubeAxisVec (axisPrev ax₁)) =
        -eC.dir (axisNext ax₁) := by
      fin_cases ax₁ <;>
        simp [inner_point3]
    rw [hcalc]
    exact neg_ne_zero.mpr (by simpa [inner_cubeAxisVec] using htr)

/-- Generic segment builder for any affine parameterization `Φ : Point2 → Point3` of the form
`Φ pt = v0 + pt 0 • dirX - pt 1 • u₃` with `‖u₃‖ = 1` on `Ioo 0 1 × Ioo 0 1`, for a vertex contact
`(p, T)`. -/
private lemma cube_vertex_seg_on_unitSquare {v0 dirX u₃ p : Point3} {T : ObstacleTriangle}
    (hu3_norm : ‖u₃‖ = 1) (hden : inner ℝ T.normal u₃ ≠ 0) :
    let Φ : Point2 → Point3 := fun pt => v0 + pt 0 • dirX - pt 1 • u₃
    let J : Set Point2 := {pt | pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo (0 : ℝ) 1 ∧ p + Φ pt ∈ T.relint}
    let sl : ℝ := inner ℝ T.normal dirX / inner ℝ T.normal u₃
    let ic : ℝ := inner ℝ T.normal (p + v0 - T.a) / inner ℝ T.normal u₃
    J.Nonempty → ∃ s : NonverticalSegment, s.slope = sl ∧ s.intercept = ic ∧ s.openSet = J := by
  intro Φ J sl ic hne
  have hline : ∀ pt ∈ J, pt 1 = sl * pt 0 + ic := fun pt hpt => by
    have hpl : inner ℝ T.normal (p + Φ pt - T.a) = 0 :=
      T.toSet_subset_plane (T.relint_subset_toSet hpt.2.2)
    have hsub : p + Φ pt - T.a = (p + v0 - T.a) + pt 0 • dirX - pt 1 • u₃ := by
      dsimp only [Φ]; abel
    rw [hsub, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right] at hpl
    dsimp only [sl, ic]; field_simp [hden]; linarith
  have hcvx : Convex ℝ J := by
    intro p₁ hp₁ p₂ hp₂ α β hα hβ hαβ
    refine ⟨(convex_Ioo 0 1) hp₁.1 hp₂.1 hα hβ hαβ, (convex_Ioo 0 1) hp₁.2.1 hp₂.2.1 hα hβ hαβ, ?_⟩
    have hcomb : p + Φ (α • p₁ + β • p₂) = α • (p + Φ p₁) + β • (p + Φ p₂) := by
      have h1 := congrArg (· • (p + v0)) hαβ; rw [one_smul, add_smul] at h1
      dsimp only [Φ]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc p + (v0 + (α * p₁ 0 + β * p₂ 0) • dirX - (α * p₁ 1 + β * p₂ 1) • u₃)
          = (p + v0) + (α * p₁ 0 + β * p₂ 0) • dirX - (α * p₁ 1 + β * p₂ 1) • u₃ := by abel
        _ = (α • (p + v0) + β • (p + v0)) +
              (α * p₁ 0 + β * p₂ 0) • dirX - (α * p₁ 1 + β * p₂ 1) • u₃ := by rw [h1]
        _ = α • (p + (v0 + p₁ 0 • dirX - p₁ 1 • u₃)) +
              β • (p + (v0 + p₂ 0 • dirX - p₂ 1 • u₃)) := by module
    rw [hcomb]; exact convex_triangle_relint_cube T hp₁.2.2 hp₂.2.2 hα hβ hαβ
  have hbdd : ∃ R : ℝ, ∀ pt ∈ J, |pt 0| ≤ R :=
    ⟨1, fun pt hpt => abs_le.mpr ⟨by linarith [hpt.1.1], hpt.1.2.le⟩⟩
  have hopen : ∀ pt ∈ J, ∃ δ > 0, ∀ x : ℝ, |x - pt 0| < δ → mkPoint2 x (sl * x + ic) ∈ J := by
    intro pt hpt
    rcases T.relint_open_in_plane hpt.2.2 with ⟨ρ, hρ, hopenT⟩
    let K : ℝ := ‖dirX‖ + |sl| + 1
    have hKpos : 0 < K := by dsimp only [K]; positivity
    have hpt1 : pt 1 = sl * pt 0 + ic := hline pt hpt
    let my : ℝ := min (pt 1) (1 - pt 1)
    have hmy : 0 < my := lt_min hpt.2.1.1 (sub_pos.mpr hpt.2.1.2)
    let δ : ℝ := min (min (pt 0) (1 - pt 0)) (min my ρ / K)
    have hδ : 0 < δ :=
      lt_min (lt_min hpt.1.1 (sub_pos.mpr hpt.1.2)) (div_pos (lt_min hmy hρ) hKpos)
    refine ⟨δ, hδ, fun x hx => ?_⟩
    let pt' : Point2 := mkPoint2 x (sl * x + ic)
    have hdy : pt' 1 - pt 1 = sl * (x - pt 0) := by simp only [pt', mkPoint2_one, hpt1]; ring
    have hx_x : |x - pt 0| < min (pt 0) (1 - pt 0) := lt_of_lt_of_le hx (min_le_left _ _)
    have hx_K : |x - pt 0| * K < min my ρ := by
      have h1 : |x - pt 0| < min my ρ / K := lt_of_lt_of_le hx (min_le_right _ _)
      have h2 := mul_lt_mul_of_pos_right h1 hKpos
      rwa [div_mul_cancel₀ _ hKpos.ne'] at h2
    have hdy_lt : |pt' 1 - pt 1| < my := by
      rw [hdy, abs_mul]
      have h1 : |sl| * |x - pt 0| ≤ |x - pt 0| * K := by
        dsimp only [K]; nlinarith [abs_nonneg (x - pt 0), norm_nonneg dirX]
      linarith [min_le_left my ρ]
    have hstep : ‖Φ pt' - Φ pt‖ < ρ := by
      have hdiff : Φ pt' - Φ pt = (x - pt 0) • dirX - (pt' 1 - pt 1) • u₃ := by
        dsimp only [Φ, pt']; simp only [mkPoint2_zero]; module
      rw [hdiff]
      calc ‖(x - pt 0) • dirX - (pt' 1 - pt 1) • u₃‖
          ≤ ‖(x - pt 0) • dirX‖ + ‖(pt' 1 - pt 1) • u₃‖ := norm_sub_le _ _
        _ = |x - pt 0| * ‖dirX‖ + |pt' 1 - pt 1| := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu3_norm, mul_one]
        _ ≤ |x - pt 0| * K := by
            rw [hdy, abs_mul]; dsimp only [K]; nlinarith [abs_nonneg (x - pt 0)]
        _ < ρ := lt_of_lt_of_le hx_K (min_le_right my ρ)
    have hxa := abs_lt.mp (lt_of_lt_of_le hx_x (min_le_left _ _))
    have hxb := abs_lt.mp (lt_of_lt_of_le hx_x (min_le_right _ _))
    have hy1 := abs_lt.mp (lt_of_lt_of_le hdy_lt (min_le_left _ _))
    have hy2 := abs_lt.mp (lt_of_lt_of_le hdy_lt (min_le_right _ _))
    refine ⟨⟨by simp only [mkPoint2_zero]; linarith, by simp only [mkPoint2_zero]; linarith⟩,
      ⟨by linarith, by linarith⟩, ?_⟩
    apply hopenT
    · change inner ℝ T.normal (p + Φ pt' - T.a) = 0
      have hsub : p + Φ pt' - T.a = (p + v0 - T.a) + x • dirX - (sl * x + ic) • u₃ := by
        dsimp only [Φ, pt']; simp only [mkPoint2_zero, mkPoint2_one]; abel
      rw [hsub, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right]
      dsimp only [sl, ic]; field_simp [hden]; ring
    · rw [show p + Φ pt' - (p + Φ pt) = Φ pt' - Φ pt by abel]; exact hstep
  exact exists_nonverticalSegment_of_open_convex_line hne hline hcvx hbdd hopen

/-- Generic segment builder for any affine parameterization `Φ pt = v0 + pt 0 • dirX - pt 1 • u₃`
on `Ioo 0 1 × Ioo 0 1`, for an edge contact `(eB, eC)`. -/
private lemma cube_edge_seg_on_unitSquare {scene : ObstacleScene}
    (hgp : InGeneralPosition unitCubeRobot scene)
    {v0 dirX u₃ : Point3} (hu3_norm : ‖u₃‖ = 1)
    {eB : RobotEdge} (heB : eB ∈ unitCubeRobot.edges)
    {eC : ObstacleEdge} (heC : eC ∈ scene.allEdges)
    (hden : inner ℝ (cross3 eC.dir eB.dir) u₃ ≠ 0) :
    let Φ : Point2 → Point3 := fun pt => v0 + pt 0 • dirX - pt 1 • u₃
    let n3 : Point3 := cross3 eC.dir eB.dir
    let J : Set Point2 := {pt | pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo (0 : ℝ) 1 ∧
      (((· + Φ pt) '' eB.openSet) ∩ eC.openSet).Nonempty}
    let sl : ℝ := inner ℝ n3 dirX / inner ℝ n3 u₃
    let ic : ℝ := inner ℝ n3 (v0 - (eC.a - eB.a)) / inner ℝ n3 u₃
    J.Nonempty → ∃ s : NonverticalSegment, s.slope = sl ∧ s.intercept = ic ∧ s.openSet = J := by
  intro Φ n3 J sl ic hne
  have hden' : inner ℝ n3 u₃ ≠ 0 := hden
  let O : GenericContactSpec unitCubeRobot scene := .edge eB heB eC heC
  have hO := realizesStrictContact_props hgp O
  have hline : ∀ pt ∈ J, pt 1 = sl * pt 0 + ic := fun pt hpt => by
    have hpl : inner ℝ (contactNormal O) (Φ pt) = contactOffset O :=
      realizesClosedContact_mem_plane (RealizesStrictContact.toClosed (O := O) hpt.2.2)
    change inner ℝ n3 (Φ pt) = inner ℝ n3 (eC.a - eB.a) at hpl
    dsimp only [Φ] at hpl
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right] at hpl
    have hsub : inner ℝ n3 (v0 - (eC.a - eB.a)) = inner ℝ n3 v0 - inner ℝ n3 (eC.a - eB.a) :=
      inner_sub_right _ _ _
    dsimp only [sl, ic]; rw [hsub]; field_simp [hden']; linarith
  have hcvx : Convex ℝ J := by
    intro p₁ hp₁ p₂ hp₂ α β hα hβ hαβ
    refine ⟨(convex_Ioo 0 1) hp₁.1 hp₂.1 hα hβ hαβ, (convex_Ioo 0 1) hp₁.2.1 hp₂.2.1 hα hβ hαβ, ?_⟩
    have haff : Φ (α • p₁ + β • p₂) = α • Φ p₁ + β • Φ p₂ := by
      have h1 := congrArg (· • v0) hαβ; rw [one_smul, add_smul] at h1
      dsimp only [Φ]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc v0 + (α * p₁ 0 + β * p₂ 0) • dirX - (α * p₁ 1 + β * p₂ 1) • u₃
          = (α • v0 + β • v0) + (α * p₁ 0 + β * p₂ 0) • dirX -
              (α * p₁ 1 + β * p₂ 1) • u₃ := by rw [h1]
        _ = α • (v0 + p₁ 0 • dirX - p₁ 1 • u₃) + β • (v0 + p₂ 0 • dirX - p₂ 1 • u₃) := by module
    rw [haff]; exact hO.1 hp₁.2.2 hp₂.2.2 hα hβ hαβ
  have hbdd : ∃ R : ℝ, ∀ pt ∈ J, |pt 0| ≤ R :=
    ⟨1, fun pt hpt => abs_le.mpr ⟨by linarith [hpt.1.1], hpt.1.2.le⟩⟩
  have hopen : ∀ pt ∈ J, ∃ δ > 0, ∀ x : ℝ, |x - pt 0| < δ → mkPoint2 x (sl * x + ic) ∈ J := by
    intro pt hpt
    rcases hO.2.2 (Φ pt) hpt.2.2 with ⟨ρ, hρ, hopenO⟩
    let K : ℝ := ‖dirX‖ + |sl| + 1
    have hKpos : 0 < K := by dsimp only [K]; positivity
    have hpt1 : pt 1 = sl * pt 0 + ic := hline pt hpt
    let my : ℝ := min (pt 1) (1 - pt 1)
    have hmy : 0 < my := lt_min hpt.2.1.1 (sub_pos.mpr hpt.2.1.2)
    let δ : ℝ := min (min (pt 0) (1 - pt 0)) (min my ρ / K)
    have hδ : 0 < δ :=
      lt_min (lt_min hpt.1.1 (sub_pos.mpr hpt.1.2)) (div_pos (lt_min hmy hρ) hKpos)
    refine ⟨δ, hδ, fun x hx => ?_⟩
    let pt' : Point2 := mkPoint2 x (sl * x + ic)
    have hdy : pt' 1 - pt 1 = sl * (x - pt 0) := by simp only [pt', mkPoint2_one, hpt1]; ring
    have hx_x : |x - pt 0| < min (pt 0) (1 - pt 0) := lt_of_lt_of_le hx (min_le_left _ _)
    have hx_K : |x - pt 0| * K < min my ρ := by
      have h1 : |x - pt 0| < min my ρ / K := lt_of_lt_of_le hx (min_le_right _ _)
      have h2 := mul_lt_mul_of_pos_right h1 hKpos
      rwa [div_mul_cancel₀ _ hKpos.ne'] at h2
    have hdy_lt : |pt' 1 - pt 1| < my := by
      rw [hdy, abs_mul]
      have h1 : |sl| * |x - pt 0| ≤ |x - pt 0| * K := by
        dsimp only [K]; nlinarith [abs_nonneg (x - pt 0), norm_nonneg dirX]
      linarith [min_le_left my ρ]
    have hstep : ‖Φ pt' - Φ pt‖ < ρ := by
      have hdiff : Φ pt' - Φ pt = (x - pt 0) • dirX - (pt' 1 - pt 1) • u₃ := by
        dsimp only [Φ, pt']; simp only [mkPoint2_zero]; module
      rw [hdiff]
      calc ‖(x - pt 0) • dirX - (pt' 1 - pt 1) • u₃‖
          ≤ ‖(x - pt 0) • dirX‖ + ‖(pt' 1 - pt 1) • u₃‖ := norm_sub_le _ _
        _ = |x - pt 0| * ‖dirX‖ + |pt' 1 - pt 1| := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu3_norm, mul_one]
        _ ≤ |x - pt 0| * K := by
            rw [hdy, abs_mul]; dsimp only [K]; nlinarith [abs_nonneg (x - pt 0)]
        _ < ρ := lt_of_lt_of_le hx_K (min_le_right my ρ)
    have hxa := abs_lt.mp (lt_of_lt_of_le hx_x (min_le_left _ _))
    have hxb := abs_lt.mp (lt_of_lt_of_le hx_x (min_le_right _ _))
    have hy1 := abs_lt.mp (lt_of_lt_of_le hdy_lt (min_le_left _ _))
    have hy2 := abs_lt.mp (lt_of_lt_of_le hdy_lt (min_le_right _ _))
    refine ⟨⟨by simp only [mkPoint2_zero]; linarith, by simp only [mkPoint2_zero]; linarith⟩,
      ⟨by linarith, by linarith⟩, ?_⟩
    apply hopenO (Φ pt') _ hstep
    change inner ℝ n3 (Φ pt') = inner ℝ n3 (eC.a - eB.a)
    have hsub : Φ pt' = v0 + x • dirX - (sl * x + ic) • u₃ := by
      dsimp only [Φ, pt']; simp only [mkPoint2_zero, mkPoint2_one]
    rw [hsub, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right]
    have hsub2 : inner ℝ n3 (v0 - (eC.a - eB.a)) = inner ℝ n3 v0 - inner ℝ n3 (eC.a - eB.a) :=
      inner_sub_right _ _ _
    dsimp only [sl, ic]; rw [hsub2]; field_simp [hden']; ring
  exact exists_nonverticalSegment_of_open_convex_line hne hline hcvx hbdd hopen

/-- Unified envelope-intersection bound on `[0, 1]²` for ANY injective affine parameterization
`Φ pt = v0 + pt 0 • dirX - pt 1 • cubeAxisVec axSlide` whose points in `Ioo 0 1 × Ioo 0 1`
strictly realize `O₁`:
- Case 1 (two distinct cube vertices `p₁ ≠ p₂`): `≤ 40 * scene.faceCount` via **Lemma 5**. -/
private lemma card_cube_param_two_vertices_le {scene : ObstacleScene}
    (hgp : InGeneralPosition unitCubeRobot scene)
    {v0 dirX : Point3} {axSlide : Fin 3}
    {O₁ : GenericContactSpec unitCubeRobot scene}
    (hO1_not_v : ∀ p hp T hT, O₁ ≠ .vertex p hp T hT)
    (hΦ_inj : Function.Injective (fun pt : Point2 => v0 + pt 0 • dirX - pt 1 • cubeAxisVec axSlide))
    (hΦ_O1 : ∀ pt : Point2, pt 0 ∈ Ioo (0 : ℝ) 1 → pt 1 ∈ Ioo (0 : ℝ) 1 →
      RealizesStrictContact O₁ (v0 + pt 0 • dirX - pt 1 • cubeAxisVec axSlide))
    {p₁ p₂ : Point3} (hp₁ : p₁ ∈ unitCubeRobot.vertices) (hp₂ : p₂ ∈ unitCubeRobot.vertices)
    (hp12 : p₁ ≠ p₂) :
    let Φ : Point2 → Point3 := fun pt => v0 + pt 0 • dirX - pt 1 • cubeAxisVec axSlide
    let S : Set Point3 := {v | IsFreePlacement unitCubeRobot.body scene v ∧
      (∃ pt : Point2, pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo (0 : ℝ) 1 ∧ Φ pt = v) ∧
      (∃ T₂ ∈ scene.allFaces, p₁ + v ∈ T₂.relint) ∧
      (∃ T₃ ∈ scene.allFaces, p₂ + v ∈ T₃.relint)}
    S.Finite ∧ S.ncard ≤ 40 * scene.faceCount := by
  classical
  intro Φ S
  let u₃ : Point3 := cubeAxisVec axSlide
  have hu3_norm : ‖u₃‖ = 1 := norm_cubeAxisVec axSlide
  have hu3_ne : u₃ ≠ 0 := cubeAxisVec_ne_zero axSlide
  have hT_u3 : ∀ T ∈ scene.allFaces, inner ℝ T.normal u₃ ≠ 0 := fun T hT => by
    have h := hgp.face_not_parallel_robotEdge T hT (cubeEdge axSlide 0 0)
      ((mem_unitCubeRobot_edges _).mpr ⟨axSlide, 0, 0, rfl⟩)
    rwa [cubeEdge_dir] at h
  let Jof (p : Point3) (T : ObstacleTriangle) : Set Point2 :=
    {pt | pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo (0 : ℝ) 1 ∧ p + Φ pt ∈ T.relint}
  have hFfin := scene.finite_allFaces
  let Ffin : Finset ObstacleTriangle := hFfin.toFinset
  let dummySeg : NonverticalSegment := ⟨0, 1, 0, 0, zero_lt_one⟩
  let toSeg (p : Point3) (T : ObstacleTriangle) : NonverticalSegment :=
    if h : T ∈ scene.allFaces ∧ (Jof p T).Nonempty then
      (cube_vertex_seg_on_unitSquare (v0 := v0) (dirX := dirX) (u₃ := u₃) (p := p) (T := T)
        hu3_norm (hT_u3 T h.1) h.2).choose
    else dummySeg
  let Sof (p : Point3) : Finset NonverticalSegment :=
    (Ffin.filter fun T => (Jof p T).Nonempty).image (toSeg p)
  have hS_card : ∀ p, (Sof p).card ≤ scene.faceCount := fun p => by
    rw [ObstacleScene.faceCount_eq_ncard, Set.ncard_eq_toFinset_card _ hFfin]
    exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hS_mem : ∀ p s, s ∈ Sof p → ∃ T ∈ scene.allFaces,
      s.slope = inner ℝ T.normal dirX / inner ℝ T.normal u₃ ∧
      s.intercept = inner ℝ T.normal (p + v0 - T.a) / inner ℝ T.normal u₃ ∧
      s.openSet = Jof p T := by
    intro p s hs
    rcases Finset.mem_image.mp hs with ⟨T, hTf, rfl⟩
    rcases Finset.mem_filter.mp hTf with ⟨hTF, hJne⟩
    have hT : T ∈ scene.allFaces := hFfin.mem_toFinset.mp hTF
    refine ⟨T, hT, ?_⟩
    simp only [toSeg, hT, hJne, and_self, ↓reduceDIte]
    exact (cube_vertex_seg_on_unitSquare hu3_norm (hT_u3 T hT) hJne).choose_spec
  have hS_disj : ∀ p, PairwiseOpenDisjointSegs (Sof p) := by
    intro p s₁ hs₁ s₂ hs₂ hne
    rcases hS_mem p s₁ hs₁ with ⟨T₁, hT₁, hsl1, hin1, hO₁⟩
    rcases hS_mem p s₂ hs₂ with ⟨T₂, hT₂, hsl2, hin2, hO₂⟩
    rw [Set.disjoint_left]; intro pt hp1 hp2
    rw [hO₁] at hp1; rw [hO₂] at hp2
    have hTeq : T₁ = T₂ := by
      by_contra hTne
      exact Set.disjoint_left.mp (scene.allFaces_relint_disjoint hT₁ hT₂ hTne) hp1.2.2 hp2.2.2
    subst hTeq
    have hopen_eq : s₁.openSet = s₂.openSet := hO₁.trans hO₂.symm
    have hIoo : Ioo s₁.xLeft s₁.xRight = Ioo s₂.xLeft s₂.xRight := by
      ext x; constructor <;> intro hx
      · have hm : mkPoint2 x (s₁.eval x) ∈ s₁.openSet := ⟨by simpa using hx, by simp⟩
        rw [hopen_eq] at hm; simpa using hm.1
      · have hm : mkPoint2 x (s₂.eval x) ∈ s₂.openSet := ⟨by simpa using hx, by simp⟩
        rw [← hopen_eq] at hm; simpa using hm.1
    have hLx : s₁.xLeft = s₂.xLeft := by
      have h1 := congrArg sInf hIoo; rwa [csInf_Ioo s₁.hx, csInf_Ioo s₂.hx] at h1
    have hRx : s₁.xRight = s₂.xRight := by
      have h1 := congrArg sSup hIoo; rwa [csSup_Ioo s₁.hx, csSup_Ioo s₂.hx] at h1
    exact hne (NonverticalSegment.ext hLx hRx (hsl1.trans hsl2.symm) (hin1.trans hin2.symm))
  have hno : ∀ s₁ ∈ Sof p₁, ∀ s₂ ∈ Sof p₂, (s₁.toSet ∩ s₂.toSet).Subsingleton := by
    intro s₁ hs₁ s₂ hs₂
    apply subsingleton_inter_of_openSet_subsingleton
    rcases hS_mem p₁ s₁ hs₁ with ⟨T₁, hT₁, _, _, hO₁⟩
    rcases hS_mem p₂ s₂ hs₂ with ⟨T₂, hT₂, _, _, hO₂⟩
    intro q₁ hq₁ q₂ hq₂
    have hq1a : q₁ ∈ Jof p₁ T₁ := hO₁ ▸ hq₁.1
    have hq1b : q₁ ∈ Jof p₂ T₂ := hO₂ ▸ hq₁.2
    have hq2a : q₂ ∈ Jof p₁ T₁ := hO₁ ▸ hq₂.1
    have hq2b : q₂ ∈ Jof p₂ T₂ := hO₂ ▸ hq₂.2
    let O₂ : GenericContactSpec unitCubeRobot scene := .vertex p₁ hp₁ T₁ hT₁
    let O₃ : GenericContactSpec unitCubeRobot scene := .vertex p₂ hp₂ T₂ hT₂
    have h23 : O₂ ≠ O₃ := by
      intro h; simp only [O₂, O₃, GenericContactSpec.vertex.injEq] at h; exact hp12 h.1
    have hsub := hgp.three_strict_generic_unique O₁ O₂ O₃ (hO1_not_v _ _ _ _)
      (hO1_not_v _ _ _ _) h23
    exact hΦ_inj (hsub ⟨hΦ_O1 q₁ hq1a.1 hq1a.2.1, hq1a.2.2, hq1b.2.2⟩
      ⟨hΦ_O1 q₂ hq2a.1 hq2a.2.1, hq2a.2.2, hq2b.2.2⟩)
  have hS_sub : S ⊆ Φ '' OpenEnvelopeIntersections (Sof p₁) (Sof p₂) := by
    intro v ⟨hfree, ⟨pt, hx, hy, hveq⟩, ⟨T₂, hT₂, h2⟩, ⟨T₃, hT₃, h3⟩⟩
    subst hveq; refine ⟨pt, ?_, rfl⟩
    have hseg : ∀ p (T : ObstacleTriangle) (hT : T ∈ scene.allFaces),
        pt ∈ Jof p T → ∃ s ∈ Sof p, pt ∈ s.toSet := fun p T hT hpt => by
      refine ⟨toSeg p T, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨hFfin.mem_toFinset.mpr hT, ⟨pt, hpt⟩⟩), ?_⟩
      have hne : (Jof p T).Nonempty := ⟨pt, hpt⟩
      simp only [toSeg, hT, hne, and_self, ↓reduceDIte]
      exact NonverticalSegment.openSet_subset_toSet _
        ((cube_vertex_seg_on_unitSquare hu3_norm (hT_u3 T hT) hne).choose_spec.2.2.symm ▸ hpt)
    have hon : ∀ p (hp : p ∈ unitCubeRobot.vertices),
        (∃ s ∈ Sof p, pt ∈ s.toSet) → OnOpenEnvelope (Sof p) pt := fun p hp hmem => by
      rcases cube_vertex_slide_segment hp axSlide with ⟨hs_dir, hseg_p⟩
      rcases hs_dir with hs1 | hsm1
      · left; refine ⟨hmem, fun s hs' hpx => ?_⟩
        by_contra hlt; push Not at hlt
        rcases hS_mem p s hs' with ⟨T', hT', _, _, hopen⟩
        let pt' : Point2 := mkPoint2 (pt 0) (s.eval (pt 0))
        have hpt'_J : pt' ∈ Jof p T' := hopen ▸ ⟨by simpa [pt'] using hpx, by simp [pt']⟩
        have hpt'1 : pt' 1 = s.eval (pt 0) := mkPoint2_one _ _
        have hτ : pt 1 - pt' 1 ∈ Ioo (0 : ℝ) 1 :=
          ⟨by rw [hpt'1]; exact sub_pos.mpr hlt, by linarith [hy.2, hpt'_J.2.1.1]⟩
        have hnf := not_free_of_vertex_slide_segment hT' hpt'_J.2.2 hu3_ne (hT_u3 T' hT')
          (Or.inl rfl) (by simpa only [hs1] using hseg_p) hτ
        have heq : Φ pt' - ((pt 1 - pt' 1) * 1) • u₃ = Φ pt := by
          dsimp only [Φ, pt', u₃]; simp only [mkPoint2_zero, mkPoint2_one, mul_one]; module
        exact hnf (heq.symm ▸ hfree)
      · right; refine ⟨hmem, fun s hs' hpx => ?_⟩
        by_contra hlt; push Not at hlt
        rcases hS_mem p s hs' with ⟨T', hT', _, _, hopen⟩
        let pt' : Point2 := mkPoint2 (pt 0) (s.eval (pt 0))
        have hpt'_J : pt' ∈ Jof p T' := hopen ▸ ⟨by simpa [pt'] using hpx, by simp [pt']⟩
        have hpt'1 : pt' 1 = s.eval (pt 0) := mkPoint2_one _ _
        have hτ : pt' 1 - pt 1 ∈ Ioo (0 : ℝ) 1 :=
          ⟨by rw [hpt'1]; exact sub_pos.mpr hlt, by linarith [hpt'_J.2.1.2, hy.1]⟩
        have hnf := not_free_of_vertex_slide_segment hT' hpt'_J.2.2 hu3_ne (hT_u3 T' hT')
          (Or.inr rfl) (by simpa only [hsm1] using hseg_p) hτ
        have heq : Φ pt' - ((pt' 1 - pt 1) * (-1)) • u₃ = Φ pt := by
          dsimp only [Φ, pt', u₃]; simp only [mkPoint2_zero, mkPoint2_one]; module
        exact hnf (heq.symm ▸ hfree)
    rcases hseg p₁ T₂ hT₂ ⟨hx, hy, h2⟩ with ⟨s₁, hs₁, hpt1⟩
    rcases hseg p₂ T₃ hT₃ ⟨hx, hy, h3⟩ with ⟨s₂, hs₂, hpt2⟩
    exact ⟨⟨s₁, hs₁, s₂, hs₂, hpt1, hpt2⟩,
      hon p₁ hp₁ ⟨s₁, hs₁, hpt1⟩, hon p₂ hp₂ ⟨s₂, hs₂, hpt2⟩⟩
  have hEfin := finite_openEnvelopeIntersections_of_subsingleton hno
  have hEcard := card_openEnvelopeIntersections_two_nonintersecting (hS_disj p₁) (hS_disj p₂) hno
  rw [← Finset.coe_union, Set.ncard_coe_finset] at hEcard
  refine ⟨(hEfin.image Φ).subset hS_sub, ?_⟩
  have h1 := (Set.ncard_le_ncard hS_sub (hEfin.image Φ)).trans (Set.ncard_image_le hEfin)
  have h2 : (Sof p₁ ∪ Sof p₂).card ≤ 2 * scene.faceCount := by
    have := Finset.card_union_le (Sof p₁) (Sof p₂)
    have ha := hS_card p₁; have hb := hS_card p₂; omega
  omega

/-- Unified envelope-intersection bound on `[0, 1]²` for ANY injective affine parameterization
`Φ pt = v0 + pt 0 • dirX - pt 1 • cubeAxisVec axSlide` whose points in `Ioo 0 1 × Ioo 0 1`
strictly realize `O₁`:
- Case 2 (one vertex `p₁` + one edge `cubeEdge ax₃ u₃' v₃'` with `ax₃ ≠ axSlide`):
  `≤ 24 * scene.faceCount + 10 * scene.edgeCount` via **Lemma 6**. -/
private lemma card_cube_param_vertex_edge_le {scene : ObstacleScene}
    (hgp : InGeneralPosition unitCubeRobot scene)
    {v0 dirX : Point3} {axSlide : Fin 3}
    {O₁ : GenericContactSpec unitCubeRobot scene}
    (hO1_not_v : ∀ p hp T hT, O₁ ≠ .vertex p hp T hT)
    (hO1_not_e : ∀ ax' u' v' eC heC, ax' ≠ axSlide →
      O₁ ≠ .edge (cubeEdge ax' u' v') ((mem_unitCubeRobot_edges _).mpr ⟨ax', u', v', rfl⟩) eC heC)
    (hΦ_inj : Function.Injective (fun pt : Point2 => v0 + pt 0 • dirX - pt 1 • cubeAxisVec axSlide))
    (hΦ_O1 : ∀ pt : Point2, pt 0 ∈ Ioo (0 : ℝ) 1 → pt 1 ∈ Ioo (0 : ℝ) 1 →
      RealizesStrictContact O₁ (v0 + pt 0 • dirX - pt 1 • cubeAxisVec axSlide))
    {p₁ : Point3} (hp₁ : p₁ ∈ unitCubeRobot.vertices)
    {ax₃ : Fin 3} (hax₃ : ax₃ ≠ axSlide) (u₃' v₃' : Fin 2) :
    let Φ : Point2 → Point3 := fun pt => v0 + pt 0 • dirX - pt 1 • cubeAxisVec axSlide
    let S : Set Point3 := {v | IsFreePlacement unitCubeRobot.body scene v ∧
      (∃ pt : Point2, pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo (0 : ℝ) 1 ∧ Φ pt = v) ∧
      (∃ T₂ ∈ scene.allFaces, p₁ + v ∈ T₂.relint) ∧
      (∃ eC₃ ∈ scene.allEdges,
        (((· + v) '' (cubeEdge ax₃ u₃' v₃').openSet) ∩ eC₃.openSet).Nonempty)}
    S.Finite ∧ S.ncard ≤ 24 * scene.faceCount + 10 * scene.edgeCount := by
  classical
  intro Φ S
  let u₃ : Point3 := cubeAxisVec axSlide
  let e₃ : RobotEdge := cubeEdge ax₃ u₃' v₃'
  have he₃ : e₃ ∈ unitCubeRobot.edges := (mem_unitCubeRobot_edges _).mpr ⟨ax₃, u₃', v₃', rfl⟩
  have hu3_norm : ‖u₃‖ = 1 := norm_cubeAxisVec axSlide
  have hu3_ne : u₃ ≠ 0 := cubeAxisVec_ne_zero axSlide
  have hT_u3 : ∀ T ∈ scene.allFaces, inner ℝ T.normal u₃ ≠ 0 := fun T hT => by
    have h := hgp.face_not_parallel_robotEdge T hT (cubeEdge axSlide 0 0)
      ((mem_unitCubeRobot_edges _).mpr ⟨axSlide, 0, 0, rfl⟩)
    rwa [cubeEdge_dir] at h
  have hE_u3 : ∀ eC ∈ scene.allEdges, inner ℝ (cross3 eC.dir e₃.dir) u₃ ≠ 0 := fun eC heC => by
    rw [show e₃.dir = cubeAxisVec ax₃ from cubeEdge_dir ax₃ u₃' v₃']
    exact det3_edge_axes_ne_zero hgp hax₃ heC
  let J₁ (T : ObstacleTriangle) : Set Point2 :=
    {pt | pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo (0 : ℝ) 1 ∧ p₁ + Φ pt ∈ T.relint}
  let J₂ (eC : ObstacleEdge) : Set Point2 :=
    {pt | pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo (0 : ℝ) 1 ∧
      (((· + Φ pt) '' e₃.openSet) ∩ eC.openSet).Nonempty}
  have hFfin := scene.finite_allFaces
  have hEfin := scene.finite_allEdges
  let Ffin : Finset ObstacleTriangle := hFfin.toFinset
  let Efin : Finset ObstacleEdge := hEfin.toFinset
  let dummySeg : NonverticalSegment := ⟨0, 1, 0, 0, zero_lt_one⟩
  let toSeg1 (T : ObstacleTriangle) : NonverticalSegment :=
    if h : T ∈ scene.allFaces ∧ (J₁ T).Nonempty then
      (cube_vertex_seg_on_unitSquare (v0 := v0) (dirX := dirX) (u₃ := u₃) (p := p₁) (T := T)
        hu3_norm (hT_u3 T h.1) h.2).choose
    else dummySeg
  let toSeg2 (eC : ObstacleEdge) : NonverticalSegment :=
    if h : eC ∈ scene.allEdges ∧ (J₂ eC).Nonempty then
      (cube_edge_seg_on_unitSquare hgp (v0 := v0) (dirX := dirX) (u₃ := u₃) hu3_norm he₃ h.1
        (hE_u3 eC h.1) h.2).choose
    else dummySeg
  let S₁ : Finset NonverticalSegment := (Ffin.filter fun T => (J₁ T).Nonempty).image toSeg1
  let S₂ : Finset NonverticalSegment := (Efin.filter fun e => (J₂ e).Nonempty).image toSeg2
  have hS1_card : S₁.card ≤ scene.faceCount := by
    rw [ObstacleScene.faceCount_eq_ncard, Set.ncard_eq_toFinset_card _ hFfin]
    exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hS2_card : S₂.card ≤ scene.edgeCount := by
    rw [ObstacleScene.edgeCount_eq_ncard, Set.ncard_eq_toFinset_card _ hEfin]
    exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hS1_mem : ∀ s ∈ S₁, ∃ T ∈ scene.allFaces,
      s.slope = inner ℝ T.normal dirX / inner ℝ T.normal u₃ ∧
      s.intercept = inner ℝ T.normal (p₁ + v0 - T.a) / inner ℝ T.normal u₃ ∧
      s.openSet = J₁ T := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨T, hTf, rfl⟩
    rcases Finset.mem_filter.mp hTf with ⟨hTF, hJne⟩
    have hT : T ∈ scene.allFaces := hFfin.mem_toFinset.mp hTF
    refine ⟨T, hT, ?_⟩
    simp only [toSeg1, hT, hJne, and_self, ↓reduceDIte]
    exact (cube_vertex_seg_on_unitSquare hu3_norm (hT_u3 T hT) hJne).choose_spec
  have hS2_mem : ∀ s ∈ S₂, ∃ eC ∈ scene.allEdges, s.openSet = J₂ eC := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨eC, hEf, rfl⟩
    rcases Finset.mem_filter.mp hEf with ⟨hEF, hJne⟩
    have heC : eC ∈ scene.allEdges := hEfin.mem_toFinset.mp hEF
    refine ⟨eC, heC, ?_⟩
    simp only [toSeg2, heC, hJne, and_self, ↓reduceDIte]
    exact (cube_edge_seg_on_unitSquare hgp hu3_norm he₃ heC (hE_u3 eC heC) hJne).choose_spec.2.2
  have hS1_disj : PairwiseOpenDisjointSegs S₁ := by
    intro s₁ hs₁ s₂ hs₂ hne
    rcases hS1_mem s₁ hs₁ with ⟨T₁, hT₁, hsl1, hin1, hO₁⟩
    rcases hS1_mem s₂ hs₂ with ⟨T₂, hT₂, hsl2, hin2, hO₂⟩
    rw [Set.disjoint_left]; intro pt hp1 hp2
    rw [hO₁] at hp1; rw [hO₂] at hp2
    have hTeq : T₁ = T₂ := by
      by_contra hTne
      exact Set.disjoint_left.mp (scene.allFaces_relint_disjoint hT₁ hT₂ hTne) hp1.2.2 hp2.2.2
    subst hTeq
    have hopen_eq : s₁.openSet = s₂.openSet := hO₁.trans hO₂.symm
    have hIoo : Ioo s₁.xLeft s₁.xRight = Ioo s₂.xLeft s₂.xRight := by
      ext x; constructor <;> intro hx
      · have hm : mkPoint2 x (s₁.eval x) ∈ s₁.openSet := ⟨by simpa using hx, by simp⟩
        rw [hopen_eq] at hm; simpa using hm.1
      · have hm : mkPoint2 x (s₂.eval x) ∈ s₂.openSet := ⟨by simpa using hx, by simp⟩
        rw [← hopen_eq] at hm; simpa using hm.1
    have hLx : s₁.xLeft = s₂.xLeft := by
      have h1 := congrArg sInf hIoo; rwa [csInf_Ioo s₁.hx, csInf_Ioo s₂.hx] at h1
    have hRx : s₁.xRight = s₂.xRight := by
      have h1 := congrArg sSup hIoo; rwa [csSup_Ioo s₁.hx, csSup_Ioo s₂.hx] at h1
    exact hne (NonverticalSegment.ext hLx hRx (hsl1.trans hsl2.symm) (hin1.trans hin2.symm))
  have hno : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (s₁.toSet ∩ s₂.toSet).Subsingleton := by
    intro s₁ hs₁ s₂ hs₂
    apply subsingleton_inter_of_openSet_subsingleton
    rcases hS1_mem s₁ hs₁ with ⟨T₁, hT₁, _, _, hO₁⟩
    rcases hS2_mem s₂ hs₂ with ⟨eC₃, heC₃, hO₂⟩
    intro q₁ hq₁ q₂ hq₂
    have hq1a : q₁ ∈ J₁ T₁ := hO₁ ▸ hq₁.1
    have hq1b : q₁ ∈ J₂ eC₃ := hO₂ ▸ hq₁.2
    have hq2a : q₂ ∈ J₁ T₁ := hO₁ ▸ hq₂.1
    have hq2b : q₂ ∈ J₂ eC₃ := hO₂ ▸ hq₂.2
    let O₂ : GenericContactSpec unitCubeRobot scene := .vertex p₁ hp₁ T₁ hT₁
    let O₃ : GenericContactSpec unitCubeRobot scene := .edge e₃ he₃ eC₃ heC₃
    have hsub := hgp.three_strict_generic_unique O₁ O₂ O₃ (hO1_not_v _ _ _ _)
      (hO1_not_e ax₃ u₃' v₃' eC₃ heC₃ hax₃) (by simp [O₂, O₃])
    exact hΦ_inj (hsub ⟨hΦ_O1 q₁ hq1a.1 hq1a.2.1, hq1a.2.2, hq1b.2.2⟩
      ⟨hΦ_O1 q₂ hq2a.1 hq2a.2.1, hq2a.2.2, hq2b.2.2⟩)
  have hS_sub : S ⊆ Φ '' OpenEnvelopeIntersections S₁ S₂ := by
    intro v ⟨hfree, ⟨pt, hx, hy, hveq⟩, ⟨T₂, hT₂, h2⟩, ⟨eC₃, heC₃, h3⟩⟩
    subst hveq; refine ⟨pt, ?_, rfl⟩
    have hseg1 : ∃ s₁ ∈ S₁, pt ∈ s₁.toSet := by
      refine ⟨toSeg1 T₂, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨hFfin.mem_toFinset.mpr hT₂, ⟨pt, ⟨hx, hy, h2⟩⟩⟩), ?_⟩
      have hne : (J₁ T₂).Nonempty := ⟨pt, ⟨hx, hy, h2⟩⟩
      simp only [toSeg1, hT₂, hne, and_self, ↓reduceDIte]
      exact NonverticalSegment.openSet_subset_toSet _
        ((cube_vertex_seg_on_unitSquare hu3_norm (hT_u3 T₂ hT₂) hne).choose_spec.2.2.symm ▸
          ⟨hx, hy, h2⟩)
    have hseg2 : ∃ s₂ ∈ S₂, pt ∈ s₂.toSet := by
      refine ⟨toSeg2 eC₃, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨hEfin.mem_toFinset.mpr heC₃, ⟨pt, ⟨hx, hy, h3⟩⟩⟩), ?_⟩
      have hne : (J₂ eC₃).Nonempty := ⟨pt, ⟨hx, hy, h3⟩⟩
      simp only [toSeg2, heC₃, hne, and_self, ↓reduceDIte]
      exact NonverticalSegment.openSet_subset_toSet _
        ((cube_edge_seg_on_unitSquare hgp hu3_norm he₃ heC₃ (hE_u3 eC₃ heC₃)
          hne).choose_spec.2.2.symm ▸ ⟨hx, hy, h3⟩)
    have hon1 : OnOpenEnvelope S₁ pt := by
      rcases cube_vertex_slide_segment hp₁ axSlide with ⟨hs_dir, hseg_p⟩
      rcases hs_dir with hs1 | hsm1
      · left; refine ⟨hseg1, fun s hs' hpx => ?_⟩
        by_contra hlt; push Not at hlt
        rcases hS1_mem s hs' with ⟨T', hT', _, _, hopen⟩
        let pt' : Point2 := mkPoint2 (pt 0) (s.eval (pt 0))
        have hpt'_J : pt' ∈ J₁ T' := hopen ▸ ⟨by simpa [pt'] using hpx, by simp [pt']⟩
        have hpt'1 : pt' 1 = s.eval (pt 0) := mkPoint2_one _ _
        have hτ : pt 1 - pt' 1 ∈ Ioo (0 : ℝ) 1 :=
          ⟨by rw [hpt'1]; exact sub_pos.mpr hlt, by linarith [hy.2, hpt'_J.2.1.1]⟩
        have hnf := not_free_of_vertex_slide_segment hT' hpt'_J.2.2 hu3_ne (hT_u3 T' hT')
          (Or.inl rfl) (by simpa only [hs1] using hseg_p) hτ
        have heq : Φ pt' - ((pt 1 - pt' 1) * 1) • u₃ = Φ pt := by
          dsimp only [Φ, pt', u₃]; simp only [mkPoint2_zero, mkPoint2_one, mul_one]; module
        exact hnf (heq.symm ▸ hfree)
      · right; refine ⟨hseg1, fun s hs' hpx => ?_⟩
        by_contra hlt; push Not at hlt
        rcases hS1_mem s hs' with ⟨T', hT', _, _, hopen⟩
        let pt' : Point2 := mkPoint2 (pt 0) (s.eval (pt 0))
        have hpt'_J : pt' ∈ J₁ T' := hopen ▸ ⟨by simpa [pt'] using hpx, by simp [pt']⟩
        have hpt'1 : pt' 1 = s.eval (pt 0) := mkPoint2_one _ _
        have hτ : pt' 1 - pt 1 ∈ Ioo (0 : ℝ) 1 :=
          ⟨by rw [hpt'1]; exact sub_pos.mpr hlt, by linarith [hpt'_J.2.1.2, hy.1]⟩
        have hnf := not_free_of_vertex_slide_segment hT' hpt'_J.2.2 hu3_ne (hT_u3 T' hT')
          (Or.inr rfl) (by simpa only [hsm1] using hseg_p) hτ
        have heq : Φ pt' - ((pt' 1 - pt 1) * (-1)) • u₃ = Φ pt := by
          dsimp only [Φ, pt', u₃]; simp only [mkPoint2_zero, mkPoint2_one]; module
        exact hnf (heq.symm ▸ hfree)
    have hon2 : OnOpenEnvelope S₂ pt := by
      rcases cube_edge_slide_to_faceRelint hax₃ u₃' v₃' with
        ⟨third, side₃, s_dir, _, _, hs_dir, _, hpush⟩
      have hFmem : cubeFace third side₃ ∈ unitCubeRobot.faces :=
        (mem_unitCubeRobot_faces _).mpr ⟨third, side₃, rfl⟩
      rcases hs_dir with rfl | rfl
      · left; refine ⟨hseg2, fun s hs' hpx => ?_⟩
        by_contra hlt; push Not at hlt
        rcases hS2_mem s hs' with ⟨eC', heC', hopen⟩
        let pt' : Point2 := mkPoint2 (pt 0) (s.eval (pt 0))
        have hpt'_J : pt' ∈ J₂ eC' := hopen ▸ ⟨by simpa [pt'] using hpx, by simp [pt']⟩
        have hpt'1 : pt' 1 = s.eval (pt 0) := mkPoint2_one _ _
        have hτ : pt 1 - pt' 1 ∈ Ioo (0 : ℝ) 1 :=
          ⟨by rw [hpt'1]; exact sub_pos.mpr hlt, by linarith [hy.2, hpt'_J.2.1.1]⟩
        rcases hpt'_J.2.2 with ⟨c₀, ⟨b₀, hb₀, hbv⟩, hc₀⟩
        have htr : inner ℝ (cubeFace third side₃).normal eC'.dir ≠ 0 :=
          hgp.edge_not_parallel_robotFace eC' heC' (cubeFace third side₃) hFmem
        have hsum : (b₀ + ((pt 1 - pt' 1) * 1) • u₃) + Φ pt = c₀ := by
          have hbv' : b₀ + Φ pt' = c₀ := hbv
          have heq : Φ pt = Φ pt' - ((pt 1 - pt' 1) * 1) • u₃ := by
            dsimp only [Φ, pt', u₃]; simp only [mkPoint2_zero, mkPoint2_one, mul_one]; module
          rw [heq, ← hbv']; abel
        exact not_free_of_faceRelint_hits_edge hFmem (hpush b₀ hb₀ _ hτ) heC' hc₀ hsum htr hfree
      · right; refine ⟨hseg2, fun s hs' hpx => ?_⟩
        by_contra hlt; push Not at hlt
        rcases hS2_mem s hs' with ⟨eC', heC', hopen⟩
        let pt' : Point2 := mkPoint2 (pt 0) (s.eval (pt 0))
        have hpt'_J : pt' ∈ J₂ eC' := hopen ▸ ⟨by simpa [pt'] using hpx, by simp [pt']⟩
        have hpt'1 : pt' 1 = s.eval (pt 0) := mkPoint2_one _ _
        have hτ : pt' 1 - pt 1 ∈ Ioo (0 : ℝ) 1 :=
          ⟨by rw [hpt'1]; exact sub_pos.mpr hlt, by linarith [hpt'_J.2.1.2, hy.1]⟩
        rcases hpt'_J.2.2 with ⟨c₀, ⟨b₀, hb₀, hbv⟩, hc₀⟩
        have htr : inner ℝ (cubeFace third side₃).normal eC'.dir ≠ 0 :=
          hgp.edge_not_parallel_robotFace eC' heC' (cubeFace third side₃) hFmem
        have hsum : (b₀ + ((pt' 1 - pt 1) * (-1)) • u₃) + Φ pt = c₀ := by
          have hbv' : b₀ + Φ pt' = c₀ := hbv
          have heq : Φ pt = Φ pt' - ((pt' 1 - pt 1) * (-1)) • u₃ := by
            dsimp only [Φ, pt', u₃]; simp only [mkPoint2_zero, mkPoint2_one]; module
          rw [heq, ← hbv']; abel
        exact not_free_of_faceRelint_hits_edge hFmem (hpush b₀ hb₀ _ hτ) heC' hc₀ hsum htr hfree
    rcases hseg1 with ⟨s₁, hs₁, hp₁'⟩
    rcases hseg2 with ⟨s₂, hs₂, hp₂'⟩
    exact ⟨⟨s₁, hs₁, s₂, hs₂, hp₁', hp₂'⟩, hon1, hon2⟩
  have hEfin_int := finite_openEnvelopeIntersections_of_subsingleton hno
  have hEcard := card_openEnvelopeIntersections_one_nonintersecting hS1_disj hno
  refine ⟨(hEfin_int.image Φ).subset hS_sub, ?_⟩
  have h1 := (Set.ncard_le_ncard hS_sub (hEfin_int.image Φ)).trans (Set.ncard_image_le hEfin_int)
  omega

private lemma cubeFace_param_inj (ax : Fin 3) (side : Fin 2) (q : Point3) :
    Function.Injective (fun pt : Point2 =>
      (q - bitVal side • cubeAxisVec ax) + pt 0 • (-cubeAxisVec (axisNext ax)) -
        pt 1 • cubeAxisVec (axisPrev ax)) := by
  intro p₁ p₂ h
  have h1 := congrArg (fun z : Point3 => z (axisNext ax)) h
  have h2 := congrArg (fun z : Point3 => z (axisPrev ax)) h
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
    cubeAxisVec_apply_self, cubeAxisVec_apply_ne (axisNext_ne ax),
    cubeAxisVec_apply_ne (axisPrev_ne ax), cubeAxisVec_apply_ne (axisNext_ne_axisPrev ax),
    cubeAxisVec_apply_ne (axisNext_ne_axisPrev ax).symm] at h1 h2
  exact point2_ext (by linarith) (by linarith)

private lemma cubeFace_param_realizes {scene : ObstacleScene}
    (ax : Fin 3) (side : Fin 2) {q : Point3} (hq : q ∈ scene.allVertices)
    {pt : Point2} (hx : pt 0 ∈ Ioo (0 : ℝ) 1) (hy : pt 1 ∈ Ioo (0 : ℝ) 1) :
    RealizesStrictContact
      (.face (cubeFace ax side) ((mem_unitCubeRobot_faces _).mpr ⟨ax, side, rfl⟩) q hq)
      ((q - bitVal side • cubeAxisVec ax) + pt 0 • (-cubeAxisVec (axisNext ax)) -
        pt 1 • cubeAxisVec (axisPrev ax)) := by
  let f : Point3 := bitVal side • cubeAxisVec ax + pt 0 • cubeAxisVec (axisNext ax) +
    pt 1 • cubeAxisVec (axisPrev ax)
  refine ⟨f, ⟨?_, ?_, ?_⟩, by dsimp only [f]; module⟩
  · simp [f, cubeAxisVec_apply_self, cubeAxisVec_apply_ne (axisNext_ne ax).symm,
      cubeAxisVec_apply_ne (axisPrev_ne ax).symm]
  · simp [f, cubeAxisVec_apply_self, cubeAxisVec_apply_ne (axisNext_ne ax),
      cubeAxisVec_apply_ne (axisNext_ne_axisPrev ax), hx]
  · simp [f, cubeAxisVec_apply_self, cubeAxisVec_apply_ne (axisPrev_ne ax),
      cubeAxisVec_apply_ne (axisNext_ne_axisPrev ax).symm, hy]

private lemma cubeEdge_param_inj {scene : ObstacleScene}
    (hgp : InGeneralPosition unitCubeRobot scene)
    (ax : Fin 3) (u v : Fin 2) {eC₁ : ObstacleEdge} (heC₁ : eC₁ ∈ scene.allEdges) :
    Function.Injective (fun pt : Point2 =>
      (eC₁.a - (cubeEdge ax u v).a) + pt 0 • eC₁.dir - pt 1 • cubeAxisVec ax) := by
  have hcr : cross3 eC₁.dir (cubeAxisVec ax) ≠ 0 := by
    have h := hgp.edge_not_parallel_robotEdge eC₁ heC₁ (cubeEdge ax u v)
      ((mem_unitCubeRobot_edges _).mpr ⟨ax, u, v, rfl⟩)
    rwa [cubeEdge_dir] at h
  intro p₁ p₂ h
  have hsub : (p₁ 0 - p₂ 0) • eC₁.dir - (p₁ 1 - p₂ 1) • cubeAxisVec ax = 0 := by
    have h0 := sub_eq_zero.mpr h
    calc (p₁ 0 - p₂ 0) • eC₁.dir - (p₁ 1 - p₂ 1) • cubeAxisVec ax
        = ((eC₁.a - (cubeEdge ax u v).a) + p₁ 0 • eC₁.dir - p₁ 1 • cubeAxisVec ax) -
            ((eC₁.a - (cubeEdge ax u v).a) + p₂ 0 • eC₁.dir - p₂ 1 • cubeAxisVec ax) := by module
      _ = 0 := h0
  have hsub_c : ∀ k : Fin 3, (p₁ 0 - p₂ 0) * eC₁.dir k = (p₁ 1 - p₂ 1) * cubeAxisVec ax k :=
    fun k => by
      have hk := congrArg (fun z : Point3 => z k) hsub
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hk; linarith
  have h1 : (p₁ 0 - p₂ 0) • cross3 eC₁.dir (cubeAxisVec ax) = 0 := by
    apply point3_ext <;>
      simp only [PiLp.smul_apply, smul_eq_mul, cross3_zero, cross3_one, cross3_two,
        PiLp.zero_apply]
    · linear_combination cubeAxisVec ax 2 * hsub_c 1 - cubeAxisVec ax 1 * hsub_c 2
    · linear_combination cubeAxisVec ax 0 * hsub_c 2 - cubeAxisVec ax 2 * hsub_c 0
    · linear_combination cubeAxisVec ax 1 * hsub_c 0 - cubeAxisVec ax 0 * hsub_c 1
  have hx : p₁ 0 = p₂ 0 := sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hcr)
  have hy : p₁ 1 = p₂ 1 := by
    rw [hx, sub_self, zero_smul, zero_sub, neg_eq_zero] at hsub
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (cubeAxisVec_ne_zero ax))
  exact point2_ext hx hy

private lemma cubeEdge_param_realizes {scene : ObstacleScene}
    (ax : Fin 3) (u v : Fin 2) {eC₁ : ObstacleEdge} (heC₁ : eC₁ ∈ scene.allEdges)
    {pt : Point2} (hx : pt 0 ∈ Ioo (0 : ℝ) 1) (hy : pt 1 ∈ Ioo (0 : ℝ) 1) :
    RealizesStrictContact
      (.edge (cubeEdge ax u v) ((mem_unitCubeRobot_edges _).mpr ⟨ax, u, v, rfl⟩) eC₁ heC₁)
      ((eC₁.a - (cubeEdge ax u v).a) + pt 0 • eC₁.dir - pt 1 • cubeAxisVec ax) := by
  refine ⟨eC₁.a + pt 0 • eC₁.dir, ⟨(cubeEdge ax u v).a + pt 1 • cubeAxisVec ax, ?_, by abel⟩, ?_⟩
  · rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image']
    exact ⟨pt 1, hy, by
      change (cubeEdge ax u v).a + pt 1 • (cubeEdge ax u v).dir = _
      rw [cubeEdge_dir]⟩
  · rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image']; exact ⟨pt 0, hx, rfl⟩

private lemma card_vvv_faces_of_gp_cube (B : ConvexPolyhedralRobot) (scene : ObstacleScene)
    (hgp : InGeneralPosition B scene) :
    (TripleVertexContactPlacements B scene).Finite ∧
    (TripleVertexContactPlacements B scene).ncard ≤
      4000 * B.vertices.card ^ 3 * scene.faceCount ^ 2 := by
  classical
  have hptgp := inGeneralPosition_implies_polyhedralTripleGP hgp
  let triples := B.vertices ×ˢ (B.vertices ×ˢ B.vertices)
  let Piece (t : Point3 × Point3 × Point3) : Set Point3 :=
    {v | IsFreePlacement B.body scene v ∧
      t.1 ∈ B.vertices ∧ t.2.1 ∈ B.vertices ∧ t.2.2 ∈ B.vertices ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      ∃ T₀ ∈ scene.allFaces, ∃ T₁ ∈ scene.allFaces, ∃ T₂ ∈ scene.allFaces,
        T₀ ≠ T₁ ∧ T₀ ≠ T₂ ∧ T₁ ≠ T₂ ∧
        t.1 + v ∈ T₀.relint ∧ t.2.1 + v ∈ T₁.relint ∧ t.2.2 + v ∈ T₂.relint}
  have hcov : TripleVertexContactPlacements B scene ⊆ ⋃ t ∈ (triples : Set _), Piece t := by
    rintro v ⟨hfree, p₀, p₁, p₂, hp₀, hp₁, hp₂, T₀, T₁, T₂, hT₀, hT₁, hT₂,
      h01, h02, h12, hT01, hT02, hT12, hr0, hr1, hr2⟩
    refine Set.mem_iUnion₂.mpr ⟨(p₀, p₁, p₂),
      Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp₀, Finset.mem_product.mpr ⟨hp₁, hp₂⟩⟩), ?_⟩
    exact ⟨hfree, hp₀, hp₁, hp₂, h01, h02, h12, T₀, hT₀, T₁, hT₁, T₂, hT₂, hT01, hT02, hT12,
      hr0, hr1, hr2⟩
  have hPiece_le : ∀ t ∈ triples,
      (Piece t).Finite ∧ (Piece t).ncard ≤ 4000 * scene.faceCount ^ 2 := by
    intro t _
    by_cases hvalid : t.1 ∈ B.vertices ∧ t.2.1 ∈ B.vertices ∧ t.2.2 ∈ B.vertices ∧
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
    · rcases hvalid with ⟨hp₀, hp₁, hp₂, h01, h02, h12⟩
      let B' : TriangularRobot :=
        ⟨t.1, t.2.1, t.2.2, cross3_ne_zero_of_extremePoints
          (B.vertices_extreme t.1 hp₀) (B.vertices_extreme t.2.1 hp₁)
          (B.vertices_extreme t.2.2 hp₂) h01 h02 h12⟩
      have hB'sub : B'.body ⊆ B.body := by
        rw [TriangularRobot.body_eq_convexHull, B.body_eq_convexHull]
        exact convexHull_mono (by rintro x (rfl | rfl | rfl) <;> assumption)
      have hsub : Piece t ⊆ TriangularTripleVertexPlacements B' scene := by
        rintro v ⟨hfree, _, _, _, _, _, _, rest⟩
        exact ⟨hfree.mono hB'sub, rest⟩
      have hb := card_triangular_triple_vertex_contacts_faces B' scene
        (hptgp t.1 t.2.1 t.2.2 hp₀ hp₁ hp₂ h01 h02 h12)
      exact ⟨hb.1.subset hsub, (Set.ncard_le_ncard hsub hb.1).trans hb.2⟩
    · have hemp : Piece t = ∅ := by
        ext v; simp only [mem_empty_iff_false, iff_false]; rintro ⟨_, h1, h2, h3, h4, h5, h6, _⟩
        exact hvalid ⟨h1, h2, h3, h4, h5, h6⟩
      rw [hemp]; simp
  have hU := ncard_biUnion_const_le_c triples Piece (4000 * scene.faceCount ^ 2)
    (fun t ht => (hPiece_le t ht).1) (fun t ht => (hPiece_le t ht).2)
  refine ⟨hU.1.subset hcov, (Set.ncard_le_ncard hcov hU.1).trans (hU.2.trans ?_)⟩
  have hcard : triples.card = B.vertices.card ^ 3 := by
    simp only [triples, Finset.card_product]; ring
  rw [hcard]; ring_nf; exact le_rfl

public section

/-- **Theorem 4 (Explicit Feature-Count Form)** (`\label{thm_box_wo_one_case}`, `main.tex:105–107`):
For the translating unit cube robot `unitCubeRobot = [0, 1]³` amidst polyhedral obstacles in
general position, the set of triple contacts not involving three mutually non-parallel edges of the
cube is finite and bounded quadratically in `(n, |E|, |F|)`. -/
theorem card_unitCube_triple_contacts_wo_three_nonparallel_edges_explicit (scene : ObstacleScene)
    (hgp : InGeneralPosition unitCubeRobot scene) :
    (TripleContactPlacementsWoThreeNonparallelEdges unitCubeRobot scene).Finite ∧
    (TripleContactPlacementsWoThreeNonparallelEdges unitCubeRobot scene).ncard ≤
      96 * scene.edgeCount ^ 2 +
      72 * scene.vertexCount ^ 2 +
      144 * scene.vertexCount * scene.edgeCount +
      4000 * 8 ^ 3 * scene.faceCount ^ 2 +
      15360 * scene.vertexCount * scene.faceCount +
      192 * scene.vertexCount * (24 * scene.faceCount + 10 * scene.edgeCount) +
      30720 * scene.edgeCount * scene.faceCount +
      768 * scene.edgeCount * (24 * scene.faceCount + 10 * scene.edgeCount) := by
  classical
  have hPar := card_unitCube_parallel_edge_contacts scene hgp
  have hTwoF := card_unitCube_two_nonpar_faces scene hgp
  have hFParE := card_unitCube_face_and_par_edge scene hgp
  have hVVV := card_vvv_faces_of_gp_cube unitCubeRobot scene hgp
  have hVVV_le : (TripleVertexContactPlacements unitCubeRobot scene).ncard ≤
      4000 * 8 ^ 3 * scene.faceCount ^ 2 := by
    have hpow : unitCubeRobot.vertices.card ^ 3 ≤ 8 ^ 3 :=
      Nat.pow_le_pow_left unitCubeRobot_vertices_card_le 3
    exact hVVV.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow))
  have hVfin := scene.finite_allVertices
  have hEfin := scene.finite_allEdges
  let Vfin : Finset Point3 := hVfin.toFinset
  let Efin : Finset ObstacleEdge := hEfin.toFinset
  have hVcard : Vfin.card = scene.vertexCount := by
    rw [ObstacleScene.vertexCount_eq_ncard, Set.ncard_eq_toFinset_card _ hVfin]
  have hEcard : Efin.card = scene.edgeCount := by
    rw [ObstacleScene.edgeCount_eq_ncard, Set.ncard_eq_toFinset_card _ hEfin]
  let CV : Finset (Fin 2 × Fin 2 × Fin 2) := Finset.univ
  -- Section 7.1 (a): `(face (ax, side, q), vertex p₁, vertex p₂)` (`p₁ ≠ p₂`):
  let IdxFV := (Finset.univ : Finset (Fin 3 × Fin 2)) ×ˢ (Vfin ×ˢ (CV ×ˢ CV))
  let SFV (idx : (Fin 3 × Fin 2) × Point3 × (Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) :
      Set Point3 :=
    let ax := idx.1.1; let side := idx.1.2; let q := idx.2.1
    let p₁ := cubeVert idx.2.2.1.1 idx.2.2.1.2.1 idx.2.2.1.2.2
    let p₂ := cubeVert idx.2.2.2.1 idx.2.2.2.2.1 idx.2.2.2.2.2
    if q ∈ scene.allVertices ∧ p₁ ≠ p₂ then
      {v | IsFreePlacement unitCubeRobot.body scene v ∧
        (∃ pt : Point2, pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo (0 : ℝ) 1 ∧
          (q - bitVal side • cubeAxisVec ax) + pt 0 • (-cubeAxisVec (axisNext ax)) -
            pt 1 • cubeAxisVec (axisPrev ax) = v) ∧
        (∃ T₂ ∈ scene.allFaces, p₁ + v ∈ T₂.relint) ∧
        (∃ T₃ ∈ scene.allFaces, p₂ + v ∈ T₃.relint)}
    else ∅
  have hperFV : ∀ idx ∈ IdxFV, (SFV idx).Finite ∧ (SFV idx).ncard ≤ 40 * scene.faceCount := by
    rintro ⟨⟨ax, side⟩, q, ⟨i1, j1, k1⟩, ⟨i2, j2, k2⟩⟩ hidx
    dsimp only [SFV]
    split_ifs with h
    · exact card_cube_param_two_vertices_le hgp
        (O₁ := .face (cubeFace ax side) ((mem_unitCubeRobot_faces _).mpr ⟨ax, side, rfl⟩) q h.1)
        (fun _ _ _ _ => by simp) (cubeFace_param_inj ax side q)
        (fun pt hx hy => cubeFace_param_realizes ax side h.1 hx hy)
        ((mem_unitCubeRobot_vertices _).mpr ⟨i1, j1, k1, rfl⟩)
        ((mem_unitCubeRobot_vertices _).mpr ⟨i2, j2, k2, rfl⟩) h.2
    · simp
  let AllFV : Set Point3 := ⋃ idx ∈ (IdxFV : Set _), SFV idx
  have hUFV := ncard_biUnion_const_le_c IdxFV SFV (40 * scene.faceCount)
    (fun i hi => (hperFV i hi).1) (fun i hi => (hperFV i hi).2)
  have hFV_le : AllFV.ncard ≤ 15360 * scene.vertexCount * scene.faceCount := by
    refine hUFV.2.trans ?_
    have hc : IdxFV.card = 384 * scene.vertexCount := by
      simp only [IdxFV, CV, Finset.card_product, Finset.card_univ, Fintype.card_fin,
        Fintype.card_prod, hVcard]; ring
    rw [hc]; ring_nf; exact le_rfl
  -- Section 7.1 (b): `(face (ax, side, q), vertex p₁, perp edge (ax, u, v'))`:
  let IdxFE := (Finset.univ : Finset (Fin 3 × Fin 2)) ×ˢ
    (Vfin ×ˢ (CV ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2))))
  let SFE (idx : (Fin 3 × Fin 2) × Point3 × (Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
      Set Point3 :=
    let ax := idx.1.1; let side := idx.1.2; let q := idx.2.1
    let p₁ := cubeVert idx.2.2.1.1 idx.2.2.1.2.1 idx.2.2.1.2.2
    let u := idx.2.2.2.1; let v' := idx.2.2.2.2
    if q ∈ scene.allVertices then
      {v | IsFreePlacement unitCubeRobot.body scene v ∧
        (∃ pt : Point2, pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo (0 : ℝ) 1 ∧
          (q - bitVal side • cubeAxisVec ax) + pt 0 • (-cubeAxisVec (axisNext ax)) -
            pt 1 • cubeAxisVec (axisPrev ax) = v) ∧
        (∃ T₂ ∈ scene.allFaces, p₁ + v ∈ T₂.relint) ∧
        (∃ eC₃ ∈ scene.allEdges,
          (((· + v) '' (cubeEdge ax u v').openSet) ∩ eC₃.openSet).Nonempty)}
    else ∅
  have hperFE : ∀ idx ∈ IdxFE,
      (SFE idx).Finite ∧ (SFE idx).ncard ≤ 24 * scene.faceCount + 10 * scene.edgeCount := by
    rintro ⟨⟨ax, side⟩, q, ⟨i1, j1, k1⟩, ⟨u, v'⟩⟩ hidx
    dsimp only [SFE]
    split_ifs with hq
    · exact card_cube_param_vertex_edge_le hgp
        (O₁ := .face (cubeFace ax side) ((mem_unitCubeRobot_faces _).mpr ⟨ax, side, rfl⟩) q hq)
        (fun _ _ _ _ => by simp) (fun _ _ _ _ _ _ => by simp)
        (cubeFace_param_inj ax side q)
        (fun pt hx hy => cubeFace_param_realizes ax side hq hx hy)
        ((mem_unitCubeRobot_vertices _).mpr ⟨i1, j1, k1, rfl⟩) (axisPrev_ne ax).symm u v'
    · simp
  let AllFE : Set Point3 := ⋃ idx ∈ (IdxFE : Set _), SFE idx
  have hUFE := ncard_biUnion_const_le_c IdxFE SFE (24 * scene.faceCount + 10 * scene.edgeCount)
    (fun i hi => (hperFE i hi).1) (fun i hi => (hperFE i hi).2)
  have hFE_le : AllFE.ncard ≤
      192 * scene.vertexCount * (24 * scene.faceCount + 10 * scene.edgeCount) := by
    refine hUFE.2.trans ?_
    have hc : IdxFE.card = 192 * scene.vertexCount := by
      simp only [IdxFE, CV, Finset.card_product, Finset.card_univ, Fintype.card_fin,
        Fintype.card_prod, hVcard]; ring
    rw [hc]
  -- Section 7.2 (a): `(edge (ax, u, v'), eC₁, vertex p₁, vertex p₂)` (`p₁ ≠ p₂`):
  let CE : Finset (Fin 3 × Fin 2 × Fin 2) := Finset.univ
  let IdxEV := CE ×ˢ (Efin ×ˢ (CV ×ˢ CV))
  let SEV (idx : (Fin 3 × Fin 2 × Fin 2) × ObstacleEdge ×
      (Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) : Set Point3 :=
    let ax := idx.1.1; let u := idx.1.2.1; let v' := idx.1.2.2; let eC₁ := idx.2.1
    let p₁ := cubeVert idx.2.2.1.1 idx.2.2.1.2.1 idx.2.2.1.2.2
    let p₂ := cubeVert idx.2.2.2.1 idx.2.2.2.2.1 idx.2.2.2.2.2
    if eC₁ ∈ scene.allEdges ∧ p₁ ≠ p₂ then
      {v | IsFreePlacement unitCubeRobot.body scene v ∧
        (∃ pt : Point2, pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo (0 : ℝ) 1 ∧
          (eC₁.a - (cubeEdge ax u v').a) + pt 0 • eC₁.dir - pt 1 • cubeAxisVec ax = v) ∧
        (∃ T₂ ∈ scene.allFaces, p₁ + v ∈ T₂.relint) ∧
        (∃ T₃ ∈ scene.allFaces, p₂ + v ∈ T₃.relint)}
    else ∅
  have hperEV : ∀ idx ∈ IdxEV, (SEV idx).Finite ∧ (SEV idx).ncard ≤ 40 * scene.faceCount := by
    rintro ⟨⟨ax, u, v'⟩, eC₁, ⟨i1, j1, k1⟩, ⟨i2, j2, k2⟩⟩ hidx
    dsimp only [SEV]
    split_ifs with h
    · exact card_cube_param_two_vertices_le hgp
        (O₁ := .edge (cubeEdge ax u v') ((mem_unitCubeRobot_edges _).mpr ⟨ax, u, v', rfl⟩) eC₁ h.1)
        (fun _ _ _ _ => by simp) (cubeEdge_param_inj hgp ax u v' h.1)
        (fun pt hx hy => cubeEdge_param_realizes ax u v' h.1 hx hy)
        ((mem_unitCubeRobot_vertices _).mpr ⟨i1, j1, k1, rfl⟩)
        ((mem_unitCubeRobot_vertices _).mpr ⟨i2, j2, k2, rfl⟩) h.2
    · simp
  let AllEV : Set Point3 := ⋃ idx ∈ (IdxEV : Set _), SEV idx
  have hUEV := ncard_biUnion_const_le_c IdxEV SEV (40 * scene.faceCount)
    (fun i hi => (hperEV i hi).1) (fun i hi => (hperEV i hi).2)
  have hEV_le : AllEV.ncard ≤ 30720 * scene.edgeCount * scene.faceCount := by
    refine hUEV.2.trans ?_
    have hc : IdxEV.card = 768 * scene.edgeCount := by
      simp only [IdxEV, CE, CV, Finset.card_product, Finset.card_univ, Fintype.card_fin,
        Fintype.card_prod, hEcard]; ring
    rw [hc]; ring_nf; exact le_rfl
  -- Section 7.2 (b): `(edge (ax, u, v'), eC₁, vertex p₁, non-parallel edge (ax₃, u₃, v₃))`:
  let IdxEE := CE ×ˢ (Efin ×ˢ (CV ×ˢ CE))
  let SEE (idx : (Fin 3 × Fin 2 × Fin 2) × ObstacleEdge ×
      (Fin 2 × Fin 2 × Fin 2) × (Fin 3 × Fin 2 × Fin 2)) : Set Point3 :=
    let ax := idx.1.1; let u := idx.1.2.1; let v' := idx.1.2.2; let eC₁ := idx.2.1
    let p₁ := cubeVert idx.2.2.1.1 idx.2.2.1.2.1 idx.2.2.1.2.2
    let ax₃ := idx.2.2.2.1; let u₃ := idx.2.2.2.2.1; let v₃ := idx.2.2.2.2.2
    if eC₁ ∈ scene.allEdges ∧ ax₃ ≠ ax then
      {v | IsFreePlacement unitCubeRobot.body scene v ∧
        (∃ pt : Point2, pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo (0 : ℝ) 1 ∧
          (eC₁.a - (cubeEdge ax u v').a) + pt 0 • eC₁.dir - pt 1 • cubeAxisVec ax = v) ∧
        (∃ T₂ ∈ scene.allFaces, p₁ + v ∈ T₂.relint) ∧
        (∃ eC₃ ∈ scene.allEdges,
          (((· + v) '' (cubeEdge ax₃ u₃ v₃).openSet) ∩ eC₃.openSet).Nonempty)}
    else ∅
  have hperEE : ∀ idx ∈ IdxEE,
      (SEE idx).Finite ∧ (SEE idx).ncard ≤ 24 * scene.faceCount + 10 * scene.edgeCount := by
    rintro ⟨⟨ax, u, v'⟩, eC₁, ⟨i1, j1, k1⟩, ⟨ax₃, u₃, v₃⟩⟩ hidx
    dsimp only [SEE]
    split_ifs with h
    · exact card_cube_param_vertex_edge_le hgp
        (O₁ := .edge (cubeEdge ax u v') ((mem_unitCubeRobot_edges _).mpr ⟨ax, u, v', rfl⟩) eC₁ h.1)
        (fun _ _ _ _ => by simp)
        (fun ax' u' v'' eC' heC' hne heq => by
          simp only [GenericContactSpec.edge.injEq] at heq
          have hpar : AreParallel3 (cubeEdge ax u v').dir (cubeEdge ax' u' v'').dir := by
            rw [heq.1]; exact (cubeEdge_parallel_iff ax' ax' u' v'' u' v'').mpr rfl
          exact hne ((cubeEdge_parallel_iff ax ax' u v' u' v'').mp hpar).symm)
        (cubeEdge_param_inj hgp ax u v' h.1)
        (fun pt hx hy => cubeEdge_param_realizes ax u v' h.1 hx hy)
        ((mem_unitCubeRobot_vertices _).mpr ⟨i1, j1, k1, rfl⟩) h.2 u₃ v₃
    · simp
  let IdxEE' := IdxEE.filter fun idx => idx.2.2.2.1 ≠ idx.1.1
  have hUEE' := ncard_biUnion_const_le_c IdxEE' SEE (24 * scene.faceCount + 10 * scene.edgeCount)
    (fun i hi => (hperEE i (Finset.mem_filter.mp hi).1).1)
    (fun i hi => (hperEE i (Finset.mem_filter.mp hi).1).2)
  let AllEE' : Set Point3 := ⋃ idx ∈ (IdxEE' : Set _), SEE idx
  have hEE_le : AllEE'.ncard ≤
      768 * scene.edgeCount * (24 * scene.faceCount + 10 * scene.edgeCount) := by
    refine hUEE'.2.trans ?_
    have hc : IdxEE'.card = 768 * scene.edgeCount := by
      let AxPairs : Finset (Fin 3 × Fin 3) :=
        (Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p => p.2 ≠ p.1
      have hAx : AxPairs.card = 6 := by decide
      let Bits7 : Finset (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) := Finset.univ
      have hBits : Bits7.card = 128 := by
        simp only [Bits7, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hbij : IdxEE'.card = (Efin ×ˢ (AxPairs ×ˢ Bits7)).card := by
        refine Finset.card_bij (fun idx _ =>
          (idx.2.1, ((idx.1.1, idx.2.2.2.1),
            (idx.1.2.1, idx.1.2.2, idx.2.2.1.1, idx.2.2.1.2.1, idx.2.2.1.2.2,
             idx.2.2.2.2.1, idx.2.2.2.2.2)))) ?_ ?_ ?_
        · intro idx hidx
          rcases Finset.mem_filter.mp hidx with ⟨h1, hne⟩
          have he : idx.2.1 ∈ Efin := (Finset.mem_product.mp (Finset.mem_product.mp h1).2).1
          exact Finset.mem_product.mpr ⟨he, Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, Finset.mem_univ _⟩⟩
        · intro a _ b _ h
          rcases a with ⟨⟨a1, a2, a3⟩, ae, ⟨a4, a5, a6⟩, ⟨a7, a8, a9⟩⟩
          rcases b with ⟨⟨b1, b2, b3⟩, be, ⟨b4, b5, b6⟩, ⟨b7, b8, b9⟩⟩
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
        · rintro ⟨e, ⟨⟨a1, a7⟩, ⟨a2, a3, a4, a5, a6, a8, a9⟩⟩⟩ h
          rcases Finset.mem_product.mp h with ⟨he, h2⟩
          rcases Finset.mem_product.mp h2 with ⟨hax, _⟩
          rcases Finset.mem_filter.mp hax with ⟨_, hne⟩
          exact ⟨((a1, a2, a3), e, (a4, a5, a6), (a7, a8, a9)),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_product.mpr ⟨he, Finset.mem_product.mpr
                ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩, hne⟩, rfl⟩
      rw [hbij, Finset.card_product, Finset.card_product, hAx, hBits, hEcard]; ring
    rw [hc]
  -- Cover `TripleContactPlacementsWoThreeNonparallelEdges unitCubeRobot scene` by the 8 sets:
  let BigU : Set Point3 :=
    ParallelEdgeTripleContacts unitCubeRobot scene ∪
    CubeTwoNonparFaceContacts scene ∪
    CubeFaceAndParEdgeContacts scene ∪
    TripleVertexContactPlacements unitCubeRobot scene ∪
    AllFV ∪ AllFE ∪ AllEV ∪ AllEE'
  have hcov : TripleContactPlacementsWoThreeNonparallelEdges unitCubeRobot scene ⊆ BigU := by
    rintro v ⟨hfree, O₁, O₂, O₃, h12, h13, h23, hnot3np, r1, r2, r3⟩
    -- Helper: extract parametric point for a face contact `(cubeFace ax side, q)`:
    have face_pt : ∀ {ax side q}, q ∈ (· + v) '' (cubeFace ax side).relint →
        ∃ pt : Point2, pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo (0 : ℝ) 1 ∧
          (q - bitVal side • cubeAxisVec ax) + pt 0 • (-cubeAxisVec (axisNext ax)) -
            pt 1 • cubeAxisVec (axisPrev ax) = v := by
      intro ax side q ⟨f, hf, hfv⟩
      refine ⟨mkPoint2 (f (axisNext ax)) (f (axisPrev ax)), by simpa using hf.2.1,
        by simpa using hf.2.2, ?_⟩
      simp only [mkPoint2_zero, mkPoint2_one]
      have hdecomp : f = bitVal side • cubeAxisVec ax +
          f (axisNext ax) • cubeAxisVec (axisNext ax) +
          f (axisPrev ax) • cubeAxisVec (axisPrev ax) := by
        rw [← hf.1]; exact point3_decomp_axis ax f
      have hfv' : f + v = q := hfv
      have hv_eq : v = q - f := by rw [← hfv']; abel
      conv_rhs => rw [hv_eq, hdecomp]
      module
    -- Helper: extract parametric point for an edge contact `(cubeEdge ax u v', eC)`:
    have edge_pt : ∀ {ax u v'} {eC : ObstacleEdge},
        (((· + v) '' (cubeEdge ax u v').openSet) ∩ eC.openSet).Nonempty →
        ∃ pt : Point2, pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo (0 : ℝ) 1 ∧
          (eC.a - (cubeEdge ax u v').a) + pt 0 • eC.dir - pt 1 • cubeAxisVec ax = v := by
      intro ax u v' eC ⟨c, ⟨b, hb, hbv⟩, hc⟩
      rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hb
      rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hc
      rcases hb with ⟨t, ht, rfl⟩; rcases hc with ⟨s, hs, rfl⟩
      refine ⟨mkPoint2 s t, by simpa using hs, by simpa using ht, ?_⟩
      simp only [mkPoint2_zero, mkPoint2_one]
      have hdir : (cubeEdge ax u v').b - (cubeEdge ax u v').a = cubeAxisVec ax :=
        cubeEdge_dir ax u v'
      rw [hdir] at hbv
      have hbv' : (cubeEdge ax u v').a + t • cubeAxisVec ax + v = eC.a + s • eC.dir := hbv
      calc eC.a - (cubeEdge ax u v').a + s • eC.dir - t • cubeAxisVec ax
          = (eC.a + s • eC.dir) - ((cubeEdge ax u v').a + t • cubeAxisVec ax) := by abel
        _ = v := by rw [← hbv']; abel
    -- Helper: two parallel faces cannot both be strictly realized at `v`:
    have no_par_faces : ∀ {ax : Fin 3} {s₁ s₂ : Fin 2} {q₁ q₂ : Point3}
        {hq₁ : q₁ ∈ scene.allVertices} {hq₂ : q₂ ∈ scene.allVertices},
        GenericContactSpec.face (cubeFace ax s₁) ((mem_unitCubeRobot_faces _).mpr ⟨ax, s₁, rfl⟩)
          q₁ hq₁ ≠
        GenericContactSpec.face (cubeFace ax s₂) ((mem_unitCubeRobot_faces _).mpr ⟨ax, s₂, rfl⟩)
          q₂ hq₂ →
        q₁ ∈ (· + v) '' (cubeFace ax s₁).relint →
        q₂ ∈ (· + v) '' (cubeFace ax s₂).relint → False := by
      intro ax s₁ s₂ q₁ q₂ hq₁ hq₂ hne ⟨f₁, hf₁, hfv₁⟩ ⟨f₂, hf₂, hfv₂⟩
      by_cases hqq : q₁ = q₂
      · subst hqq
        have hsne : s₁ ≠ s₂ := fun h => by subst h; exact hne rfl
        have h1 : f₁ ax + v ax = q₁ ax := by
          have := congrArg (fun p : Point3 => p ax) hfv₁; simpa using this
        have h2 : f₂ ax + v ax = q₁ ax := by
          have := congrArg (fun p : Point3 => p ax) hfv₂; simpa using this
        rw [hf₁.1] at h1; rw [hf₂.1] at h2
        exact hsne (bitVal_injective (by linarith))
      · have hdist := hgp.distinct_verts_distinct_face_plane (cubeFace ax s₁)
          ((mem_unitCubeRobot_faces _).mpr ⟨ax, s₁, rfl⟩) (cubeFace ax s₂)
          ((mem_unitCubeRobot_faces _).mpr ⟨ax, s₂, rfl⟩)
          ((cubeFace_parallel_iff ax ax s₁ s₂).mpr rfl) q₁ hq₁ q₂ hq₂ hqq
        apply hdist
        simp only [cubeFace_normal, cubeFace_origin, inner_cubeAxisVec, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul,
          cubeAxisVec_apply_self, mul_one]
        have h1 : f₁ ax + v ax = q₁ ax := by
          have := congrArg (fun p : Point3 => p ax) hfv₁; simpa using this
        have h2 : f₂ ax + v ax = q₂ ax := by
          have := congrArg (fun p : Point3 => p ax) hfv₂; simpa using this
        rw [hf₁.1] at h1; rw [hf₂.1] at h2; linarith
    -- Helper: place any triple with a face contact `(F₁, q₁)` into `BigU`:
    have mk_face : ∀ {F₁ hF₁ q₁ hq₁} {A B : GenericContactSpec unitCubeRobot scene},
        GenericContactSpec.face F₁ hF₁ q₁ hq₁ ≠ A →
        GenericContactSpec.face F₁ hF₁ q₁ hq₁ ≠ B → A ≠ B →
        RealizesStrictContact (.face F₁ hF₁ q₁ hq₁) v →
        RealizesStrictContact A v → RealizesStrictContact B v → v ∈ BigU := by
      intro F₁ hF₁ q₁ hq₁ A B hFA hFB hAB rF rA rB
      rcases (mem_unitCubeRobot_faces F₁).mp hF₁ with ⟨ax, side, rfl⟩
      -- Helper if one of `A, B` is a face:
      have handle_face : ∀ {F₂ hF₂ q₂ hq₂} {C : GenericContactSpec unitCubeRobot scene},
          GenericContactSpec.face (cubeFace ax side) hF₁ q₁ hq₁ ≠ .face F₂ hF₂ q₂ hq₂ →
          GenericContactSpec.face (cubeFace ax side) hF₁ q₁ hq₁ ≠ C →
          GenericContactSpec.face F₂ hF₂ q₂ hq₂ ≠ C →
          RealizesStrictContact (.face F₂ hF₂ q₂ hq₂) v → RealizesStrictContact C v → v ∈ BigU := by
        intro F₂ hF₂ q₂ hq₂ C h12' h13' h23' rF2 rC
        rcases (mem_unitCubeRobot_faces F₂).mp hF₂ with ⟨ax₂, side₂, rfl⟩
        by_cases hax : ax = ax₂
        · subst hax; exact absurd rF2 (fun h => no_par_faces h12' rF h)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            ⟨hfree, ax, ax₂, side, side₂, q₁, q₂, hq₁, hq₂, C, hax, h13', h23', rF, rF2, rC⟩))))))
      -- Helper if one of `A, B` is an edge parallel to `cubeFace ax side`:
      have handle_par_edge : ∀ {ax₂ u v' eC heC} {C : GenericContactSpec unitCubeRobot scene},
          ax ≠ ax₂ →
          GenericContactSpec.face (cubeFace ax side) hF₁ q₁ hq₁ ≠ C →
          GenericContactSpec.edge (cubeEdge ax₂ u v')
            ((mem_unitCubeRobot_edges _).mpr ⟨ax₂, u, v', rfl⟩) eC heC ≠ C →
          RealizesStrictContact (.edge (cubeEdge ax₂ u v')
            ((mem_unitCubeRobot_edges _).mpr ⟨ax₂, u, v', rfl⟩) eC heC) v →
          RealizesStrictContact C v → v ∈ BigU := by
        intro ax₂ u v' eC heC C hax h13' h23' rE rC
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ⟨hfree, ax, ax₂, side, u, v', q₁, hq₁, eC, heC, C, hax, h13', h23', rF, rE, rC⟩)))))
      -- Helper for `(face, vertex, perp edge)`:
      have handle_fve : ∀ {p : Point3} {hp : p ∈ unitCubeRobot.vertices}
          {T : ObstacleTriangle} {hT : T ∈ scene.allFaces}
          {u v' : Fin 2} {eC : ObstacleEdge} {heC : eC ∈ scene.allEdges},
          p + v ∈ T.relint →
          (((· + v) '' (cubeEdge ax u v').openSet) ∩ eC.openSet).Nonempty → v ∈ BigU := by
        intro p hp T hT u v' eC heC rV rE
        rcases (mem_unitCubeRobot_vertices p).mp hp with ⟨i1, j1, k1, rfl⟩
        rcases face_pt rF with ⟨pt, hx, hy, hveq⟩
        refine Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr
          ⟨((ax, side), q₁, (i1, j1, k1), (u, v')), Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hVfin.mem_toFinset.mpr hq₁,
              Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩), ?_⟩)))
        simp only [SFE, hq₁, ↓reduceIte, mem_ofPred_eq]
        exact ⟨hfree, ⟨pt, hx, hy, hveq⟩, ⟨T, hT, rV⟩, ⟨eC, heC, rE⟩⟩
      cases A with
      | face F₂ hF₂ q₂ hq₂ => exact handle_face hFA hFB hAB rA rB
      | vertex p₂ hp₂ T₂ hT₂ =>
          cases B with
          | face F₃ hF₃ q₃ hq₃ => exact handle_face hFB hFA hAB.symm rB rA
          | vertex p₃ hp₃ T₃ hT₃ =>
              rcases (mem_unitCubeRobot_vertices p₂).mp hp₂ with ⟨i1, j1, k1, rfl⟩
              rcases (mem_unitCubeRobot_vertices p₃).mp hp₃ with ⟨i2, j2, k2, rfl⟩
              have hpne : cubeVert i1 j1 k1 ≠ cubeVert i2 j2 k2 := by
                intro heq
                have rA' : cubeVert i2 j2 k2 + v ∈ T₂.relint := heq ▸ rA
                have hTne : T₂ ≠ T₃ := fun h => by subst h; exact hAB (by simp [heq])
                exact Set.disjoint_left.mp (scene.allFaces_relint_disjoint hT₂ hT₃ hTne) rA' rB
              rcases face_pt rF with ⟨pt, hx, hy, hveq⟩
              refine Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                ⟨((ax, side), q₁, (i1, j1, k1), (i2, j2, k2)),
                  Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
                    Finset.mem_product.mpr ⟨hVfin.mem_toFinset.mpr hq₁,
                      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩), ?_⟩))))
              simp only [SFV, hq₁, eq_true hpne, and_self, ↓reduceIte, mem_ofPred_eq]
              exact ⟨hfree, ⟨pt, hx, hy, hveq⟩, ⟨T₂, hT₂, rA⟩, ⟨T₃, hT₃, rB⟩⟩
          | edge e₃ he₃ eC₃ heC₃ =>
              rcases (mem_unitCubeRobot_edges e₃).mp he₃ with ⟨ax₃, u₃, v₃, rfl⟩
              by_cases hax : ax = ax₃
              · subst hax; exact handle_fve (hp := hp₂) (hT := hT₂) (heC := heC₃) rA rB
              · exact handle_par_edge hax hFA hAB.symm rB rA
      | edge e₂ he₂ eC₂ heC₂ =>
          rcases (mem_unitCubeRobot_edges e₂).mp he₂ with ⟨ax₂, u₂, v₂, rfl⟩
          by_cases hax2 : ax = ax₂
          · subst hax2
            cases B with
            | face F₃ hF₃ q₃ hq₃ => exact handle_face hFB hFA hAB.symm rB rA
            | vertex p₃ hp₃ T₃ hT₃ => exact handle_fve (hp := hp₃) (hT := hT₃) (heC := heC₂) rB rA
            | edge e₃ he₃ eC₃ heC₃ =>
                rcases (mem_unitCubeRobot_edges e₃).mp he₃ with ⟨ax₃, u₃, v₃, rfl⟩
                by_cases hax3 : ax = ax₃
                · subst hax3
                  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
                    ⟨hfree, _, _, _, hAB, hFA.symm, hFB.symm, rA, rB, rF,
                      cubeEdge ax u₂ v₂, he₂, eC₂, heC₂, cubeEdge ax u₃ v₃, he₃, eC₃, heC₃,
                      rfl, rfl, (cubeEdge_parallel_iff ax ax u₂ v₂ u₃ v₃).mpr rfl⟩))))))
                · exact handle_par_edge hax3 hFA hAB.symm rB rA
          · exact handle_par_edge hax2 hFB hAB rA rB
    -- Helper: place `(edge, vertex, vertex)` into `AllEV`:
    have mk_EVV : ∀ {eB : RobotEdge} {heB : eB ∈ unitCubeRobot.edges}
        {eC : ObstacleEdge} {heC : eC ∈ scene.allEdges}
        {p₂ : Point3} {hp₂ : p₂ ∈ unitCubeRobot.vertices}
        {T₂ : ObstacleTriangle} {hT₂ : T₂ ∈ scene.allFaces}
        {p₃ : Point3} {hp₃ : p₃ ∈ unitCubeRobot.vertices}
        {T₃ : ObstacleTriangle} {hT₃ : T₃ ∈ scene.allFaces},
        GenericContactSpec.vertex p₂ hp₂ T₂ hT₂ ≠ GenericContactSpec.vertex p₃ hp₃ T₃ hT₃ →
        RealizesStrictContact (.edge eB heB eC heC) v →
        RealizesStrictContact (.vertex p₂ hp₂ T₂ hT₂) v →
        RealizesStrictContact (.vertex p₃ hp₃ T₃ hT₃) v → v ∈ BigU := by
      intro eB heB eC heC p₂ hp₂ T₂ hT₂ p₃ hp₃ T₃ hT₃ hneV rE rV2 rV3
      rcases (mem_unitCubeRobot_edges eB).mp heB with ⟨ax, u, v', rfl⟩
      rcases (mem_unitCubeRobot_vertices p₂).mp hp₂ with ⟨i1, j1, k1, rfl⟩
      rcases (mem_unitCubeRobot_vertices p₃).mp hp₃ with ⟨i2, j2, k2, rfl⟩
      have hpne : cubeVert i1 j1 k1 ≠ cubeVert i2 j2 k2 := by
        intro heq
        have rV2' : cubeVert i2 j2 k2 + v ∈ T₂.relint := heq ▸ rV2
        have hTne : T₂ ≠ T₃ := fun h => by subst h; exact hneV (by simp [heq])
        exact Set.disjoint_left.mp (scene.allFaces_relint_disjoint hT₂ hT₃ hTne) rV2' rV3
      rcases edge_pt rE with ⟨pt, hx, hy, hveq⟩
      refine Or.inl (Or.inr (Set.mem_iUnion₂.mpr
        ⟨((ax, u, v'), eC, (i1, j1, k1), (i2, j2, k2)),
          Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_product.mpr ⟨hEfin.mem_toFinset.mpr heC,
              Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩), ?_⟩))
      simp only [SEV, heC, eq_true hpne, and_self, ↓reduceIte, mem_ofPred_eq]
      exact ⟨hfree, ⟨pt, hx, hy, hveq⟩, ⟨T₂, hT₂, rV2⟩, ⟨T₃, hT₃, rV3⟩⟩
    -- Helper: place `(edge, edge, vertex)` into `ParallelEdge ∪ AllEE'`:
    have mk_EEV : ∀ {e₁ : RobotEdge} {he₁ : e₁ ∈ unitCubeRobot.edges}
        {eC₁ : ObstacleEdge} {heC₁ : eC₁ ∈ scene.allEdges}
        {e₂ : RobotEdge} {he₂ : e₂ ∈ unitCubeRobot.edges}
        {eC₂ : ObstacleEdge} {heC₂ : eC₂ ∈ scene.allEdges}
        {p₃ : Point3} {hp₃ : p₃ ∈ unitCubeRobot.vertices}
        {T₃ : ObstacleTriangle} {hT₃ : T₃ ∈ scene.allFaces},
        GenericContactSpec.edge e₁ he₁ eC₁ heC₁ ≠ GenericContactSpec.edge e₂ he₂ eC₂ heC₂ →
        RealizesStrictContact (.edge e₁ he₁ eC₁ heC₁) v →
        RealizesStrictContact (.edge e₂ he₂ eC₂ heC₂) v →
        RealizesStrictContact (.vertex p₃ hp₃ T₃ hT₃) v → v ∈ BigU := by
      intro e₁ he₁ eC₁ heC₁ e₂ he₂ eC₂ heC₂ p₃ hp₃ T₃ hT₃ hneE rE1 rE2 rV3
      rcases (mem_unitCubeRobot_edges e₁).mp he₁ with ⟨ax₁, u₁, v₁, rfl⟩
      rcases (mem_unitCubeRobot_edges e₂).mp he₂ with ⟨ax₂, u₂, v₂, rfl⟩
      rcases (mem_unitCubeRobot_vertices p₃).mp hp₃ with ⟨i1, j1, k1, rfl⟩
      by_cases hax : ax₂ = ax₁
      · subst hax
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨hfree, _, _, _, hneE, by simp, by simp, rE1, rE2, rV3,
            cubeEdge ax₂ u₁ v₁, he₁, eC₁, heC₁, cubeEdge ax₂ u₂ v₂, he₂, eC₂, heC₂,
            rfl, rfl, (cubeEdge_parallel_iff ax₂ ax₂ u₁ v₁ u₂ v₂).mpr rfl⟩))))))
      · rcases edge_pt rE1 with ⟨pt, hx, hy, hveq⟩
        refine Or.inr (Set.mem_iUnion₂.mpr
          ⟨((ax₁, u₁, v₁), eC₁, (i1, j1, k1), (ax₂, u₂, v₂)),
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_product.mpr ⟨hEfin.mem_toFinset.mpr heC₁,
                Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩, hax⟩), ?_⟩)
        simp only [SEE, heC₁, eq_true hax, and_self, ↓reduceIte, mem_ofPred_eq]
        exact ⟨hfree, ⟨pt, hx, hy, hveq⟩, ⟨T₃, hT₃, rV3⟩, ⟨eC₂, heC₂, rE2⟩⟩
    cases O₁ with
    | face F₁ hF₁ q₁ hq₁ => exact mk_face h12 h13 h23 r1 r2 r3
    | vertex p₁ hp₁ T₁ hT₁ =>
        cases O₂ with
        | face F₂ hF₂ q₂ hq₂ => exact mk_face h12.symm h23 h13 r2 r1 r3
        | vertex p₂ hp₂ T₂ hT₂ =>
            cases O₃ with
            | face F₃ hF₃ q₃ hq₃ => exact mk_face h13.symm h23.symm h12 r3 r1 r2
            | edge e₃ he₃ eC₃ heC₃ => exact mk_EVV h12 r3 r1 r2
            | vertex p₃ hp₃ T₃ hT₃ =>
                have hvp_ne : ∀ {p q : Point3} {hp : p ∈ unitCubeRobot.vertices}
                    {hq : q ∈ unitCubeRobot.vertices} {T S : ObstacleTriangle}
                    {hT : T ∈ scene.allFaces} {hS : S ∈ scene.allFaces},
                    GenericContactSpec.vertex p hp T hT ≠ GenericContactSpec.vertex q hq S hS →
                    p + v ∈ T.relint → q + v ∈ S.relint → p ≠ q ∧ T ≠ S := by
                  intro p q hp hq T S hT hS hne hpT hqS
                  have hpq : p ≠ q := by
                    intro he; subst he
                    have hTS : T ≠ S := fun h => by subst h; exact hne rfl
                    exact Set.disjoint_left.mp (scene.allFaces_relint_disjoint hT hS hTS) hpT hqS
                  refine ⟨hpq, fun hTS => ?_⟩
                  subst hTS
                  have h1 : inner ℝ T.normal (p + v - T.a) = 0 :=
                    T.toSet_subset_plane (T.relint_subset_toSet hpT)
                  have h2 : inner ℝ T.normal (q + v - T.a) = 0 :=
                    T.toSet_subset_plane (T.relint_subset_toSet hqS)
                  apply hgp.chord_not_parallel_face p hp q hq hpq T hT
                  have hsub : q - p = (q + v - T.a) - (p + v - T.a) := by abel
                  rw [hsub, inner_sub_right, h2, h1, sub_self]
                have h12' := hvp_ne h12 r1 r2
                have h13' := hvp_ne h13 r1 r3
                have h23' := hvp_ne h23 r2 r3
                exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                  ⟨hfree, p₁, p₂, p₃, hp₁, hp₂, hp₃, T₁, T₂, T₃, hT₁, hT₂, hT₃,
                    h12'.1, h13'.1, h23'.1, h12'.2, h13'.2, h23'.2, r1, r2, r3⟩))))
        | edge e₂ he₂ eC₂ heC₂ =>
            cases O₃ with
            | face F₃ hF₃ q₃ hq₃ => exact mk_face h13.symm h23.symm h12 r3 r1 r2
            | vertex p₃ hp₃ T₃ hT₃ => exact mk_EVV h13 r2 r1 r3
            | edge e₃ he₃ eC₃ heC₃ => exact mk_EEV h23 r2 r3 r1
    | edge e₁ he₁ eC₁ heC₁ =>
        cases O₂ with
        | face F₂ hF₂ q₂ hq₂ => exact mk_face h12.symm h23 h13 r2 r1 r3
        | vertex p₂ hp₂ T₂ hT₂ =>
            cases O₃ with
            | face F₃ hF₃ q₃ hq₃ => exact mk_face h13.symm h23.symm h12 r3 r1 r2
            | vertex p₃ hp₃ T₃ hT₃ => exact mk_EVV h23 r1 r2 r3
            | edge e₃ he₃ eC₃ heC₃ => exact mk_EEV h13 r1 r3 r2
        | edge e₂ he₂ eC₂ heC₂ =>
            cases O₃ with
            | face F₃ hF₃ q₃ hq₃ => exact mk_face h13.symm h23.symm h12 r3 r1 r2
            | vertex p₃ hp₃ T₃ hT₃ => exact mk_EEV h12 r1 r2 r3
            | edge e₃ he₃ eC₃ heC₃ =>
                simp only [involvesThreeNonparallelEdges_edge, not_and, not_not] at hnot3np
                by_cases h12p : AreParallel3 e₁.dir e₂.dir
                · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
                    ⟨hfree, _, _, _, h12, h13, h23, r1, r2, r3, e₁, he₁, eC₁, heC₁, e₂, he₂,
                      eC₂, heC₂, rfl, rfl, h12p⟩))))))
                · by_cases h13p : AreParallel3 e₁.dir e₃.dir
                  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
                      ⟨hfree, _, _, _, h13, h12, h23.symm, r1, r3, r2, e₁, he₁, eC₁, heC₁, e₃, he₃,
                        eC₃, heC₃, rfl, rfl, h13p⟩))))))
                  · have h23p : AreParallel3 e₂.dir e₃.dir := hnot3np h12p h13p
                    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
                      ⟨hfree, _, _, _, h23, h12.symm, h13.symm, r2, r3, r1, e₂, he₂, eC₂, heC₂,
                        e₃, he₃, eC₃, heC₃, rfl, rfl, h23p⟩))))))
  have hBigFin : BigU.Finite :=
    ((((((hPar.1.union hTwoF.1).union hFParE.1).union hVVV.1).union hUFV.1).union hUFE.1).union
      hUEV.1).union hUEE'.1
  refine ⟨hBigFin.subset hcov, ?_⟩
  have h0 := Set.ncard_le_ncard hcov hBigFin
  dsimp only [BigU] at h0
  have h1 := Set.ncard_union_le
    (ParallelEdgeTripleContacts unitCubeRobot scene ∪ CubeTwoNonparFaceContacts scene ∪
      CubeFaceAndParEdgeContacts scene ∪ TripleVertexContactPlacements unitCubeRobot scene ∪
      AllFV ∪ AllFE ∪ AllEV) AllEE'
  have h2 := Set.ncard_union_le
    (ParallelEdgeTripleContacts unitCubeRobot scene ∪ CubeTwoNonparFaceContacts scene ∪
      CubeFaceAndParEdgeContacts scene ∪ TripleVertexContactPlacements unitCubeRobot scene ∪
      AllFV ∪ AllFE) AllEV
  have h3 := Set.ncard_union_le
    (ParallelEdgeTripleContacts unitCubeRobot scene ∪ CubeTwoNonparFaceContacts scene ∪
      CubeFaceAndParEdgeContacts scene ∪ TripleVertexContactPlacements unitCubeRobot scene ∪
      AllFV) AllFE
  have h4 := Set.ncard_union_le
    (ParallelEdgeTripleContacts unitCubeRobot scene ∪ CubeTwoNonparFaceContacts scene ∪
      CubeFaceAndParEdgeContacts scene ∪ TripleVertexContactPlacements unitCubeRobot scene) AllFV
  have h5 := Set.ncard_union_le
    (ParallelEdgeTripleContacts unitCubeRobot scene ∪ CubeTwoNonparFaceContacts scene ∪
      CubeFaceAndParEdgeContacts scene) (TripleVertexContactPlacements unitCubeRobot scene)
  have h6 := Set.ncard_union_le
    (ParallelEdgeTripleContacts unitCubeRobot scene ∪ CubeTwoNonparFaceContacts scene)
    (CubeFaceAndParEdgeContacts scene)
  have h7 := Set.ncard_union_le
    (ParallelEdgeTripleContacts unitCubeRobot scene) (CubeTwoNonparFaceContacts scene)
  have hP := hPar.2; have hT := hTwoF.2; have hFP := hFParE.2
  omega

/-- **Theorem 4** (`\label{thm_box_wo_one_case}`, `main.tex:105–107`):
Let `B = unitCubeRobot` (`[0, 1]³`) be the translating unit cube amidst polyhedral obstacles in
general position with `n` vertices and linear feature complexity (`|E| ≤ cE * n`, `|F| ≤ cF * n`).
Then the number of triple contacts *not* involving three mutually non-parallel edges of `B` is
`O(n²)`. -/
theorem card_unitCube_triple_contacts_wo_three_nonparallel_edges (cE cF : ℕ) :
    ∃ C : ℕ, ∀ scene : ObstacleScene,
      InGeneralPosition unitCubeRobot scene →
      scene.HasLinearFeatureComplexity cE cF →
      (TripleContactPlacementsWoThreeNonparallelEdges unitCubeRobot scene).Finite ∧
      (TripleContactPlacementsWoThreeNonparallelEdges unitCubeRobot scene).ncard ≤
        C * scene.vertexCount ^ 2 := by
  refine ⟨96 * cE ^ 2 + 72 + 144 * cE + 4000 * 8 ^ 3 * cF ^ 2 + 15360 * cF +
    192 * (24 * cF + 10 * cE) + 30720 * cE * cF + 768 * cE * (24 * cF + 10 * cE),
    fun scene hgp ⟨hE, hF⟩ => ?_⟩
  have hexp := card_unitCube_triple_contacts_wo_three_nonparallel_edges_explicit scene hgp
  refine ⟨hexp.1, hexp.2.trans ?_⟩
  set n := scene.vertexCount
  set E := scene.edgeCount
  set F := scene.faceCount
  have hEsq : E ^ 2 ≤ cE ^ 2 * n ^ 2 := by
    calc E ^ 2 = E * E := sq E
      _ ≤ (cE * n) * (cE * n) := Nat.mul_le_mul hE hE
      _ = cE ^ 2 * n ^ 2 := by ring
  have hFsq : F ^ 2 ≤ cF ^ 2 * n ^ 2 := by
    calc F ^ 2 = F * F := sq F
      _ ≤ (cF * n) * (cF * n) := Nat.mul_le_mul hF hF
      _ = cF ^ 2 * n ^ 2 := by ring
  have hEF : E * F ≤ cE * cF * n ^ 2 := by
    calc E * F ≤ (cE * n) * (cF * n) := Nat.mul_le_mul hE hF
      _ = cE * cF * n ^ 2 := by ring
  have hnE : n * E ≤ cE * n ^ 2 := by
    calc n * E ≤ n * (cE * n) := Nat.mul_le_mul_left n hE
      _ = cE * n ^ 2 := by ring
  have hnF : n * F ≤ cF * n ^ 2 := by
    calc n * F ≤ n * (cF * n) := Nat.mul_le_mul_left n hF
      _ = cF * n ^ 2 := by ring
  have hlin1 : n * (24 * F + 10 * E) ≤ (24 * cF + 10 * cE) * n ^ 2 := by
    have : n * (24 * F + 10 * E) = 24 * (n * F) + 10 * (n * E) := by ring
    rw [this]
    calc 24 * (n * F) + 10 * (n * E)
        ≤ 24 * (cF * n ^ 2) + 10 * (cE * n ^ 2) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hnF) (Nat.mul_le_mul_left _ hnE)
      _ = (24 * cF + 10 * cE) * n ^ 2 := by ring
  have hlin2 : E * (24 * F + 10 * E) ≤ cE * (24 * cF + 10 * cE) * n ^ 2 := by
    have : E * (24 * F + 10 * E) = 24 * (E * F) + 10 * E ^ 2 := by ring
    rw [this]
    calc 24 * (E * F) + 10 * E ^ 2
        ≤ 24 * (cE * cF * n ^ 2) + 10 * (cE ^ 2 * n ^ 2) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hEF) (Nat.mul_le_mul_left _ hEsq)
      _ = cE * (24 * cF + 10 * cE) * n ^ 2 := by ring
  have h1 := Nat.mul_le_mul_left 96 hEsq
  have h3 := Nat.mul_le_mul_left 144 hnE
  have h4 := Nat.mul_le_mul_left (4000 * 8 ^ 3) hFsq
  have h5 := Nat.mul_le_mul_left 15360 hnF
  have h6 := Nat.mul_le_mul_left 192 hlin1
  have h7 := Nat.mul_le_mul_left 30720 hEF
  have h8 := Nat.mul_le_mul_left 768 hlin2
  calc 96 * E ^ 2 + 72 * n ^ 2 + 144 * n * E + 4000 * 8 ^ 3 * F ^ 2 + 15360 * n * F +
        192 * n * (24 * F + 10 * E) + 30720 * E * F + 768 * E * (24 * F + 10 * E)
      = 96 * E ^ 2 + 72 * n ^ 2 + 144 * (n * E) + 4000 * 8 ^ 3 * F ^ 2 + 15360 * (n * F) +
        192 * (n * (24 * F + 10 * E)) + 30720 * (E * F) + 768 * (E * (24 * F + 10 * E)) := by ring
    _ ≤ 96 * (cE ^ 2 * n ^ 2) + 72 * n ^ 2 + 144 * (cE * n ^ 2) +
        4000 * 8 ^ 3 * (cF ^ 2 * n ^ 2) + 15360 * (cF * n ^ 2) +
        192 * ((24 * cF + 10 * cE) * n ^ 2) + 30720 * (cE * cF * n ^ 2) +
        768 * (cE * (24 * cF + 10 * cE) * n ^ 2) := by omega
    _ = (96 * cE ^ 2 + 72 + 144 * cE + 4000 * 8 ^ 3 * cF ^ 2 + 15360 * cF +
        192 * (24 * cF + 10 * cE) + 30720 * cE * cF + 768 * cE * (24 * cF + 10 * cE)) *
        n ^ 2 := by ring

/-- **Theorem 4 (Affine-Invariant Parallelepiped Form)** (`main.tex:70, 105–107, 344`):
By affine invariance, for *any* affine equivalence `φ : Point3 ≃ᵃ[ℝ] Point3`, the number of triple
contacts of any translating cube, box, or parallelepiped `unitCubeRobot.mapAffine φ` not involving
three mutually non-parallel edges is `O(n²)` with a universal constant independent of `φ` and
`scene`. -/
theorem card_parallelepiped_triple_contacts_wo_three_nonparallel_edges (cE cF : ℕ) :
    ∃ C : ℕ, ∀ (φ : Point3 ≃ᵃ[ℝ] Point3) (scene : ObstacleScene),
      InGeneralPosition (unitCubeRobot.mapAffine φ) scene →
      scene.HasLinearFeatureComplexity cE cF →
      (TripleContactPlacementsWoThreeNonparallelEdges (unitCubeRobot.mapAffine φ) scene).Finite ∧
      (TripleContactPlacementsWoThreeNonparallelEdges (unitCubeRobot.mapAffine φ) scene).ncard ≤
        C * scene.vertexCount ^ 2 := by
  rcases card_unitCube_triple_contacts_wo_three_nonparallel_edges cE cF with ⟨C, hC⟩
  refine ⟨C, fun φ scene hgp hlin => ?_⟩
  let scene' := scene.mapAffine φ.symm
  have hgp' : InGeneralPosition unitCubeRobot scene' := by
    have h := hgp.mapAffine φ.symm
    rwa [ConvexPolyhedralRobot.mapAffine_symm_mapAffine] at h
  have hlin' : scene'.HasLinearFeatureComplexity cE cF := by
    rw [ObstacleScene.hasLinearFeatureComplexity_iff]
    dsimp only [scene']
    rw [ObstacleScene.vertexCount_mapAffine, ObstacleScene.edgeCount_mapAffine,
      ObstacleScene.faceCount_mapAffine]
    exact hlin
  have hres := hC scene' hgp' hlin'
  have hImg := tripleContactPlacementsWoThreeNonparallelEdges_mapAffine φ.symm
    (unitCubeRobot.mapAffine φ) scene
  rw [ConvexPolyhedralRobot.mapAffine_symm_mapAffine] at hImg
  have hFin : (TripleContactPlacementsWoThreeNonparallelEdges (unitCubeRobot.mapAffine φ)
      scene).Finite := by
    have h1 : (φ.symm.linear '' TripleContactPlacementsWoThreeNonparallelEdges
        (unitCubeRobot.mapAffine φ) scene).Finite := hImg ▸ hres.1
    exact Set.Finite.of_finite_image h1 (φ.symm.linear.injective.injOn)
  have hCard : (TripleContactPlacementsWoThreeNonparallelEdges (unitCubeRobot.mapAffine φ)
      scene).ncard =
      (TripleContactPlacementsWoThreeNonparallelEdges unitCubeRobot scene').ncard := by
    change _ = (TripleContactPlacementsWoThreeNonparallelEdges unitCubeRobot
      (scene.mapAffine φ.symm)).ncard
    rw [hImg]
    exact (Set.ncard_image_of_injective _ φ.symm.linear.injective).symm
  have hv : scene'.vertexCount = scene.vertexCount := ObstacleScene.vertexCount_mapAffine _ _
  exact ⟨hFin, by rw [hCard, ← hv]; exact hres.2⟩

end

end Papers.arxiv_2510_22386
