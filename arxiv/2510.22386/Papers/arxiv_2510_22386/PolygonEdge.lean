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

public import Papers.arxiv_2510_22386.PolygonSlide

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 5.1 and 6: Edge-Contact Parametric Plane Strip Bounds

This module formalizes the edge-contact parametric-plane strip argument of Sections 5.1 and 6 of
`arXiv:2510.22386`:

* `card_edge_two_vertices_strip_le`: strip bound (`≤ 40 * scene.faceCount`) for
  `(edge i, vertex a, vertex b)` placements (`a ≠ b`) via **Lemma 5**.
* `card_edge_vertex_nonpar_edge_strip_le`: strip bound
  (`≤ 24 * scene.faceCount + 10 * scene.edgeCount`) for `(edge i, vertex a, non-parallel edge k)`
  placements via **Lemma 6**.
-/

namespace Papers.arxiv_2510_22386

open Set

private lemma convex_triangle_relint (T : ObstacleTriangle) : Convex ℝ T.relint := by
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

private lemma cross3_smul_r (a : Point3) (c : ℝ) (b : Point3) :
    cross3 a (c • b) = c • cross3 a b := by
  apply point3_ext <;>
    simp only [cross3_zero, cross3_one, cross3_two,       PiLp.smul_apply, smul_eq_mul] <;>
    ring

private lemma edgeParam_injective {eB : RobotEdge} {eC : ObstacleEdge} {u₃ : Point3}
    (hcr : cross3 eC.dir u₃ ≠ 0) :
    Function.Injective (fun pt : Point2 => (eC.a + pt 0 • eC.dir) - (eB.a + pt 1 • u₃)) := by
  intro p₁ p₂ h
  have hsub : (p₁ 0 - p₂ 0) • eC.dir - (p₁ 1 - p₂ 1) • u₃ = 0 := by
    have h0 := sub_eq_zero.mpr h
    calc (p₁ 0 - p₂ 0) • eC.dir - (p₁ 1 - p₂ 1) • u₃
        = ((eC.a + p₁ 0 • eC.dir) - (eB.a + p₁ 1 • u₃)) -
            ((eC.a + p₂ 0 • eC.dir) - (eB.a + p₂ 1 • u₃)) := by module
      _ = 0 := h0
  have hsub_c : ∀ k : Fin 3, (p₁ 0 - p₂ 0) * eC.dir k = (p₁ 1 - p₂ 1) * u₃ k := fun k => by
    have hk := congrArg (fun z : Point3 => z k) hsub
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hk
    linarith
  have h1 : (p₁ 0 - p₂ 0) • cross3 eC.dir u₃ = 0 := by
    apply point3_ext <;>
      simp only [PiLp.smul_apply, smul_eq_mul, cross3_zero, cross3_one, cross3_two,
        PiLp.zero_apply]
    · linear_combination u₃ 2 * hsub_c 1 - u₃ 1 * hsub_c 2
    · linear_combination u₃ 0 * hsub_c 2 - u₃ 2 * hsub_c 0
    · linear_combination u₃ 1 * hsub_c 0 - u₃ 0 * hsub_c 1
  have hx : p₁ 0 = p₂ 0 := sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hcr)
  have hu3_ne : u₃ ≠ 0 := by
    intro h0; apply hcr; rw [h0]
    apply point3_ext <;> simp
  have hy : p₁ 1 = p₂ 1 := by
    rw [hx, sub_self, zero_smul, zero_sub, neg_eq_zero] at hsub
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu3_ne)
  exact point2_ext hx hy

private lemma edgeParam_realizes_O1 (P : FullyParallelPolygon) {scene : ObstacleScene}
    (i : Fin (2 * P.halfSides)) {eC₁ : ObstacleEdge} (heC₁ : eC₁ ∈ scene.allEdges)
    {pt : Point2} (hs : pt 0 ∈ Ioo (0 : ℝ) 1) (ht : pt 1 ∈ Ioo 0 (P.edgeLen i)) :
    let u₃ : Point3 := embedXZ ((P.edgeLen i)⁻¹ • P.edgeVec i)
    let Ψ : Point2 → Point3 := fun p => (eC₁.a + p 0 • eC₁.dir) - ((P.robotEdge i).a + p 1 • u₃)
    RealizesStrictContact
      (.edge (P.robotEdge i) ((P.mem_toRobot_edges _).mpr ⟨i, rfl⟩) eC₁ heC₁) (Ψ pt) := by
  intro u₃ Ψ
  have hlen_pos : 0 < P.edgeLen i := P.edgeLen_pos i
  have he1_u3 : (P.robotEdge i).dir = P.edgeLen i • u₃ := by
    dsimp only [u₃]
    rw [P.robotEdge_dir i, embedXZ_smul, smul_smul, mul_inv_cancel₀ hlen_pos.ne', one_smul]
  refine ⟨eC₁.a + pt 0 • eC₁.dir, ⟨(P.robotEdge i).a + pt 1 • u₃, ?_, by dsimp only [Ψ]; abel⟩, ?_⟩
  · rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image']
    refine ⟨pt 1 / P.edgeLen i, ⟨div_pos ht.1 hlen_pos, (div_lt_one hlen_pos).mpr ht.2⟩, ?_⟩
    change (P.robotEdge i).a + (pt 1 / P.edgeLen i) • (P.robotEdge i).dir =
      (P.robotEdge i).a + pt 1 • u₃
    rw [he1_u3, smul_smul, div_mul_cancel₀ _ hlen_pos.ne']
  · rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image']
    exact ⟨pt 0, hs, rfl⟩

public section

/-- Strip bound for `(edge i, vertex a, vertex b)` placements (`a ≠ b`) in the parametric plane
of `O₁ = (robotEdge i, eC₁)` via **Lemma 5** (`≤ 40 * scene.faceCount`). -/
theorem card_edge_two_vertices_strip_le (P : FullyParallelPolygon) {scene : ObstacleScene}
    (hgp : InGeneralPosition P.toRobot scene)
    (i : Fin (2 * P.halfSides)) (eC₁ : ObstacleEdge) (heC₁ : eC₁ ∈ scene.allEdges)
    (a b : Fin (2 * P.halfSides)) (hab : a ≠ b) (tLo : ℝ) :
    let u₂ : Point2 := (P.edgeLen i)⁻¹ • P.edgeVec i
    let u₃ : Point3 := embedXZ u₂
    let d : ℝ := P.minOppEdgeLen i
    let Ψ : Point2 → Point3 := fun pt =>
      (eC₁.a + pt 0 • eC₁.dir) - ((P.robotEdge i).a + pt 1 • u₃)
    let S : Set Point3 :=
      {v | IsFreePlacement P.toRobot.body scene v ∧
        (∃ pt : Point2, pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo 0 (P.edgeLen i) ∧
          pt 1 ∈ Ioo tLo (tLo + d) ∧ Ψ pt = v) ∧
        (∃ T₂ ∈ scene.allFaces, embedXZ (P.verts a) + v ∈ T₂.relint) ∧
        (∃ T₃ ∈ scene.allFaces, embedXZ (P.verts b) + v ∈ T₃.relint)}
    S.Finite ∧ S.ncard ≤ 40 * scene.faceCount := by
  classical
  intro u₂ u₃ d Ψ S
  have hlen_pos : 0 < P.edgeLen i := P.edgeLen_pos i
  have hd_pos : 0 < d := P.minOppEdgeLen_pos i
  have hu2_norm : ‖u₂‖ = 1 := by
    dsimp only [u₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlen_pos)]
    exact inv_mul_cancel₀ hlen_pos.ne'
  have hu3_norm : ‖u₃‖ = 1 := by rw [norm_embedXZ, hu2_norm]
  have hu3_ne : u₃ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu3_norm]; norm_num)
  have he1_u3 : (P.robotEdge i).dir = P.edgeLen i • u₃ := by
    dsimp only [u₃, u₂]
    rw [P.robotEdge_dir i, embedXZ_smul, smul_smul, mul_inv_cancel₀ hlen_pos.ne', one_smul]
  have hcr_ne : cross3 eC₁.dir u₃ ≠ 0 := by
    have h := hgp.edge_not_parallel_robotEdge eC₁ heC₁ (P.robotEdge i)
      ((P.mem_toRobot_edges _).mpr ⟨i, rfl⟩)
    rw [he1_u3, cross3_smul_r] at h
    intro h0; rw [h0, smul_zero] at h; exact h rfl
  have hΨ_inj : Function.Injective Ψ := edgeParam_injective hcr_ne
  have hT_u3_ne : ∀ T ∈ scene.allFaces, inner ℝ T.normal u₃ ≠ 0 := fun T hT => by
    have htr := hgp.face_not_parallel_robotEdge T hT (P.robotEdge i)
      ((P.mem_toRobot_edges _).mpr ⟨i, rfl⟩)
    rw [he1_u3, inner_smul_right] at htr
    exact (mul_ne_zero_iff.mp htr).2
  let Jof (m : Fin (2 * P.halfSides)) (T : ObstacleTriangle) : Set Point2 :=
    {pt | pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo 0 (P.edgeLen i) ∧ pt 1 ∈ Ioo tLo (tLo + d) ∧
      embedXZ (P.verts m) + Ψ pt ∈ T.relint}
  let slopeOf (T : ObstacleTriangle) : ℝ := inner ℝ T.normal eC₁.dir / inner ℝ T.normal u₃
  let intOf (m : Fin (2 * P.halfSides)) (T : ObstacleTriangle) : ℝ :=
    inner ℝ T.normal (embedXZ (P.verts m) + eC₁.a - (P.robotEdge i).a - T.a) /
      inner ℝ T.normal u₃
  have hJ_seg : ∀ (m : Fin (2 * P.halfSides)) (T : ObstacleTriangle), T ∈ scene.allFaces →
      (Jof m T).Nonempty →
      ∃ s : NonverticalSegment, s.slope = slopeOf T ∧ s.intercept = intOf m T ∧
        s.openSet = Jof m T := by
    intro m T hT hne
    have hden := hT_u3_ne T hT
    have hline : ∀ pt ∈ Jof m T, pt 1 = slopeOf T * pt 0 + intOf m T := fun pt hpt => by
      have hpl : inner ℝ T.normal (embedXZ (P.verts m) + Ψ pt - T.a) = 0 :=
        T.toSet_subset_plane (T.relint_subset_toSet hpt.2.2.2)
      have hsub : embedXZ (P.verts m) + Ψ pt - T.a =
          (embedXZ (P.verts m) + eC₁.a - (P.robotEdge i).a - T.a) +
            pt 0 • eC₁.dir - pt 1 • u₃ := by dsimp only [Ψ]; abel
      rw [hsub, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right] at hpl
      dsimp only [slopeOf, intOf]; field_simp [hden]; linarith
    have hcvx : Convex ℝ (Jof m T) := by
      intro p₁ hp₁ p₂ hp₂ α β hα hβ hαβ
      have hΨaff : Ψ (α • p₁ + β • p₂) = α • Ψ p₁ + β • Ψ p₂ := by
        have h1 := congrArg (· • (eC₁.a - (P.robotEdge i).a)) hαβ
        rw [one_smul, add_smul] at h1
        dsimp only [Ψ]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc (eC₁.a + (α * p₁ 0 + β * p₂ 0) • eC₁.dir) -
              ((P.robotEdge i).a + (α * p₁ 1 + β * p₂ 1) • u₃)
            = (eC₁.a - (P.robotEdge i).a) +
                (α * p₁ 0 + β * p₂ 0) • eC₁.dir - (α * p₁ 1 + β * p₂ 1) • u₃ := by abel
          _ = (α • (eC₁.a - (P.robotEdge i).a) + β • (eC₁.a - (P.robotEdge i).a)) +
                (α * p₁ 0 + β * p₂ 0) • eC₁.dir - (α * p₁ 1 + β * p₂ 1) • u₃ := by rw [h1]
          _ = α • ((eC₁.a + p₁ 0 • eC₁.dir) - ((P.robotEdge i).a + p₁ 1 • u₃)) +
                β • ((eC₁.a + p₂ 0 • eC₁.dir) - ((P.robotEdge i).a + p₂ 1 • u₃)) := by module
      refine ⟨(convex_Ioo 0 1) hp₁.1 hp₂.1 hα hβ hαβ,
        (convex_Ioo 0 (P.edgeLen i)) hp₁.2.1 hp₂.2.1 hα hβ hαβ,
        (convex_Ioo tLo (tLo + d)) hp₁.2.2.1 hp₂.2.2.1 hα hβ hαβ, ?_⟩
      rw [hΨaff]
      have hcomb : embedXZ (P.verts m) + (α • Ψ p₁ + β • Ψ p₂) =
          α • (embedXZ (P.verts m) + Ψ p₁) + β • (embedXZ (P.verts m) + Ψ p₂) := by
        have h1 := congrArg (· • embedXZ (P.verts m)) hαβ; rw [one_smul, add_smul] at h1
        calc embedXZ (P.verts m) + (α • Ψ p₁ + β • Ψ p₂)
            = (α • embedXZ (P.verts m) + β • embedXZ (P.verts m)) +
                (α • Ψ p₁ + β • Ψ p₂) := by rw [h1]
          _ = α • (embedXZ (P.verts m) + Ψ p₁) + β • (embedXZ (P.verts m) + Ψ p₂) := by module
      rw [hcomb]
      exact convex_triangle_relint T hp₁.2.2.2 hp₂.2.2.2 hα hβ hαβ
    have hbdd : ∃ R : ℝ, ∀ pt ∈ Jof m T, |pt 0| ≤ R :=
      ⟨1, fun pt hpt => abs_le.mpr ⟨by linarith [hpt.1.1], hpt.1.2.le⟩⟩
    have hopen : ∀ pt ∈ Jof m T, ∃ δ > 0, ∀ x : ℝ, |x - pt 0| < δ →
        mkPoint2 x (slopeOf T * x + intOf m T) ∈ Jof m T := by
      intro pt hpt
      rcases T.relint_open_in_plane hpt.2.2.2 with ⟨ρ, hρ, hopenT⟩
      let K : ℝ := ‖eC₁.dir‖ + |slopeOf T| + 1
      have hKpos : 0 < K := by dsimp only [K]; positivity
      have hpt1 : pt 1 = slopeOf T * pt 0 + intOf m T := hline pt hpt
      let my : ℝ := min (min (pt 1) (P.edgeLen i - pt 1)) (min (pt 1 - tLo) (tLo + d - pt 1))
      have hmy : 0 < my := lt_min (lt_min hpt.2.1.1 (sub_pos.mpr hpt.2.1.2))
        (lt_min (sub_pos.mpr hpt.2.2.1.1) (sub_pos.mpr hpt.2.2.1.2))
      let δ : ℝ := min (min (pt 0) (1 - pt 0)) (min my ρ / K)
      have hδ : 0 < δ :=
        lt_min (lt_min hpt.1.1 (sub_pos.mpr hpt.1.2)) (div_pos (lt_min hmy hρ) hKpos)
      refine ⟨δ, hδ, fun x hx => ?_⟩
      let pt' : Point2 := mkPoint2 x (slopeOf T * x + intOf m T)
      have hdy : pt' 1 - pt 1 = slopeOf T * (x - pt 0) := by
        simp only [pt', mkPoint2_one, hpt1]; ring
      have hx_x : |x - pt 0| < min (pt 0) (1 - pt 0) := lt_of_lt_of_le hx (min_le_left _ _)
      have hx_K : |x - pt 0| * K < min my ρ := by
        have h1 : |x - pt 0| < min my ρ / K := lt_of_lt_of_le hx (min_le_right _ _)
        have h2 := mul_lt_mul_of_pos_right h1 hKpos
        rwa [div_mul_cancel₀ _ hKpos.ne'] at h2
      have hdy_lt : |pt' 1 - pt 1| < my := by
        rw [hdy, abs_mul]
        have h1 : |slopeOf T| * |x - pt 0| ≤ |x - pt 0| * K := by
          dsimp only [K]; nlinarith [abs_nonneg (x - pt 0), norm_nonneg eC₁.dir]
        linarith [min_le_left my ρ]
      have hstep : ‖Ψ pt' - Ψ pt‖ < ρ := by
        have hdiff : Ψ pt' - Ψ pt = (x - pt 0) • eC₁.dir - (pt' 1 - pt 1) • u₃ := by
          dsimp only [Ψ, pt']; simp only [mkPoint2_zero]; module
        rw [hdiff]
        calc ‖(x - pt 0) • eC₁.dir - (pt' 1 - pt 1) • u₃‖
            ≤ ‖(x - pt 0) • eC₁.dir‖ + ‖(pt' 1 - pt 1) • u₃‖ := norm_sub_le _ _
          _ = |x - pt 0| * ‖eC₁.dir‖ + |pt' 1 - pt 1| := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu3_norm, mul_one]
          _ ≤ |x - pt 0| * K := by
              rw [hdy, abs_mul]; dsimp only [K]; nlinarith [abs_nonneg (x - pt 0)]
          _ < ρ := lt_of_lt_of_le hx_K (min_le_right my ρ)
      have hxa := abs_lt.mp (lt_of_lt_of_le hx_x (min_le_left _ _))
      have hxb := abs_lt.mp (lt_of_lt_of_le hx_x (min_le_right _ _))
      have hy1 := abs_lt.mp (lt_of_lt_of_le hdy_lt ((min_le_left _ _).trans (min_le_left _ _)))
      have hy2 := abs_lt.mp (lt_of_lt_of_le hdy_lt ((min_le_left _ _).trans (min_le_right _ _)))
      have hy3 := abs_lt.mp (lt_of_lt_of_le hdy_lt ((min_le_right _ _).trans (min_le_left _ _)))
      have hy4 := abs_lt.mp (lt_of_lt_of_le hdy_lt ((min_le_right _ _).trans (min_le_right _ _)))
      refine ⟨⟨by simp only [mkPoint2_zero]; linarith,
          by simp only [mkPoint2_zero]; linarith⟩,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
      apply hopenT
      · change inner ℝ T.normal (embedXZ (P.verts m) + Ψ pt' - T.a) = 0
        have hsub : embedXZ (P.verts m) + Ψ pt' - T.a =
            (embedXZ (P.verts m) + eC₁.a - (P.robotEdge i).a - T.a) +
              x • eC₁.dir - (slopeOf T * x + intOf m T) • u₃ := by
          dsimp only [Ψ, pt']; simp only [mkPoint2_zero, mkPoint2_one]; abel
        rw [hsub, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right]
        dsimp only [slopeOf, intOf]; field_simp [hden]; ring
      · rw [show embedXZ (P.verts m) + Ψ pt' - (embedXZ (P.verts m) + Ψ pt) = Ψ pt' - Ψ pt by abel]
        exact hstep
    exact exists_nonverticalSegment_of_open_convex_line hne hline hcvx hbdd hopen
  have hFfin := scene.finite_allFaces
  let Ffin : Finset ObstacleTriangle := hFfin.toFinset
  let dummySeg : NonverticalSegment := ⟨0, 1, 0, 0, zero_lt_one⟩
  let toSeg (m : Fin (2 * P.halfSides)) (T : ObstacleTriangle) : NonverticalSegment :=
    if h : T ∈ scene.allFaces ∧ (Jof m T).Nonempty then (hJ_seg m T h.1 h.2).choose
    else dummySeg
  let S_of (m : Fin (2 * P.halfSides)) : Finset NonverticalSegment :=
    (Ffin.filter fun T => (Jof m T).Nonempty).image (toSeg m)
  have hS_card : ∀ m, (S_of m).card ≤ scene.faceCount := fun m => by
    rw [ObstacleScene.faceCount_eq_ncard, Set.ncard_eq_toFinset_card _ hFfin]
    exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hS_mem : ∀ m s, s ∈ S_of m → ∃ T ∈ scene.allFaces,
      s.slope = slopeOf T ∧ s.intercept = intOf m T ∧ s.openSet = Jof m T := by
    intro m s hs
    rcases Finset.mem_image.mp hs with ⟨T, hTf, rfl⟩
    rcases Finset.mem_filter.mp hTf with ⟨hTF, hJne⟩
    have hT : T ∈ scene.allFaces := hFfin.mem_toFinset.mp hTF
    refine ⟨T, hT, ?_⟩
    simp only [toSeg, hT, hJne, and_self, ↓reduceDIte]
    exact (hJ_seg m T hT hJne).choose_spec
  have hS_disj : ∀ m, PairwiseOpenDisjointSegs (S_of m) := by
    intro m s₁ hs₁ s₂ hs₂ hne
    rcases hS_mem m s₁ hs₁ with ⟨T₁, hT₁, hsl1, hin1, hO₁⟩
    rcases hS_mem m s₂ hs₂ with ⟨T₂, hT₂, hsl2, hin2, hO₂⟩
    rw [Set.disjoint_left]
    intro pt hp1 hp2
    rw [hO₁] at hp1; rw [hO₂] at hp2
    have hTeq : T₁ = T₂ := by
      by_contra hTne
      exact Set.disjoint_left.mp (scene.allFaces_relint_disjoint hT₁ hT₂ hTne)
        hp1.2.2.2 hp2.2.2.2
    subst hTeq
    have hopen_eq : s₁.openSet = s₂.openSet := hO₁.trans hO₂.symm
    have hsl : s₁.slope = s₂.slope := hsl1.trans hsl2.symm
    have hin : s₁.intercept = s₂.intercept := hin1.trans hin2.symm
    have hIoo : Ioo s₁.xLeft s₁.xRight = Ioo s₂.xLeft s₂.xRight := by
      ext x; constructor <;> intro hx
      · have hmem : mkPoint2 x (s₁.eval x) ∈ s₁.openSet := ⟨by simpa using hx, by simp⟩
        rw [hopen_eq] at hmem; simpa using hmem.1
      · have hmem : mkPoint2 x (s₂.eval x) ∈ s₂.openSet := ⟨by simpa using hx, by simp⟩
        rw [← hopen_eq] at hmem; simpa using hmem.1
    have hLx : s₁.xLeft = s₂.xLeft := by
      have h1 := congrArg sInf hIoo; rwa [csInf_Ioo s₁.hx, csInf_Ioo s₂.hx] at h1
    have hRx : s₁.xRight = s₂.xRight := by
      have h1 := congrArg sSup hIoo; rwa [csSup_Ioo s₁.hx, csSup_Ioo s₂.hx] at h1
    exact hne (NonverticalSegment.ext hLx hRx hsl hin)
  have hno : ∀ s₁ ∈ S_of a, ∀ s₂ ∈ S_of b, (s₁.toSet ∩ s₂.toSet).Subsingleton := by
    intro s₁ hs₁ s₂ hs₂
    apply subsingleton_inter_of_openSet_subsingleton
    rcases hS_mem a s₁ hs₁ with ⟨T₁, hT₁, _, _, hO₁⟩
    rcases hS_mem b s₂ hs₂ with ⟨T₂, hT₂, _, _, hO₂⟩
    intro p₁ hp₁ p₂ hp₂
    have hp1a : p₁ ∈ Jof a T₁ := hO₁ ▸ hp₁.1
    have hp1b : p₁ ∈ Jof b T₂ := hO₂ ▸ hp₁.2
    have hp2a : p₂ ∈ Jof a T₁ := hO₁ ▸ hp₂.1
    have hp2b : p₂ ∈ Jof b T₂ := hO₂ ▸ hp₂.2
    let O₁ : GenericContactSpec P.toRobot scene :=
      .edge (P.robotEdge i) ((P.mem_toRobot_edges _).mpr ⟨i, rfl⟩) eC₁ heC₁
    let O₂ : GenericContactSpec P.toRobot scene :=
      .vertex (embedXZ (P.verts a)) ((P.mem_toRobot_vertices _).mpr ⟨a, rfl⟩) T₁ hT₁
    let O₃ : GenericContactSpec P.toRobot scene :=
      .vertex (embedXZ (P.verts b)) ((P.mem_toRobot_vertices _).mpr ⟨b, rfl⟩) T₂ hT₂
    have h23 : O₂ ≠ O₃ := by
      intro h; simp only [O₂, O₃, GenericContactSpec.vertex.injEq] at h
      have hvab : P.verts a = P.verts b := embedXZ_injective h.1
      by_cases hnext : b.val = (a.val + 1) % (2 * P.halfSides)
      · have hb_eq : b = P.nextIdx a := Fin.ext hnext
        rw [hb_eq] at hvab
        exact P.edgeVec_ne_zero a (by simp [FullyParallelPolygon.edgeVec_eq_sub, hvab])
      · have hpos := P.strictLeftOfEdge a b hab.symm hnext
        rw [← hvab, sub_self] at hpos; simp [det2_eq_coords] at hpos
    have hsub := hgp.three_strict_generic_unique O₁ O₂ O₃ (by simp [O₁, O₂]) (by simp [O₁, O₃]) h23
    have h1 : RealizesStrictContact O₁ (Ψ p₁) ∧ RealizesStrictContact O₂ (Ψ p₁) ∧
        RealizesStrictContact O₃ (Ψ p₁) :=
      ⟨edgeParam_realizes_O1 P i heC₁ hp1a.1 hp1a.2.1, hp1a.2.2.2, hp1b.2.2.2⟩
    have h2 : RealizesStrictContact O₁ (Ψ p₂) ∧ RealizesStrictContact O₂ (Ψ p₂) ∧
        RealizesStrictContact O₃ (Ψ p₂) :=
      ⟨edgeParam_realizes_O1 P i heC₁ hp2a.1 hp2a.2.1, hp2a.2.2.2, hp2b.2.2.2⟩
    exact hΨ_inj (hsub h1 h2)
  have hS_sub : S ⊆ Ψ '' OpenEnvelopeIntersections (S_of a) (S_of b) := by
    intro v ⟨hfree, ⟨pt, hs, ht, hptI, hveq⟩, ⟨T₂, hT₂, h2⟩, ⟨T₃, hT₃, h3⟩⟩
    subst hveq
    refine ⟨pt, ?_, rfl⟩
    have hpt_a : pt ∈ Jof a T₂ := ⟨hs, ht, hptI, h2⟩
    have hpt_b : pt ∈ Jof b T₃ := ⟨hs, ht, hptI, h3⟩
    have hseg_a : ∃ s₁ ∈ S_of a, pt ∈ s₁.toSet := by
      refine ⟨toSeg a T₂, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨hFfin.mem_toFinset.mpr hT₂, ⟨pt, hpt_a⟩⟩), ?_⟩
      have hne_a : (Jof a T₂).Nonempty := ⟨pt, hpt_a⟩
      simp only [toSeg, hT₂, hne_a, and_self, ↓reduceDIte]
      exact NonverticalSegment.openSet_subset_toSet _
        ((hJ_seg a T₂ hT₂ hne_a).choose_spec.2.2.symm ▸ hpt_a)
    have hseg_b : ∃ s₂ ∈ S_of b, pt ∈ s₂.toSet := by
      refine ⟨toSeg b T₃, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨hFfin.mem_toFinset.mpr hT₃, ⟨pt, hpt_b⟩⟩), ?_⟩
      have hne_b : (Jof b T₃).Nonempty := ⟨pt, hpt_b⟩
      simp only [toSeg, hT₃, hne_b, and_self, ↓reduceDIte]
      exact NonverticalSegment.openSet_subset_toSet _
        ((hJ_seg b T₃ hT₃ hne_b).choose_spec.2.2.symm ▸ hpt_b)
    have hon_env : ∀ (m : Fin (2 * P.halfSides)), (∃ s ∈ S_of m, pt ∈ s.toSet) →
        OnOpenEnvelope (S_of m) pt := by
      intro m hmem
      rcases P.vertex_slice_segment i m with ⟨s_dir, hs_dir, hseg2⟩
      have hseg3 : ∀ τ ∈ Icc 0 d, embedXZ (P.verts m) + (τ * s_dir) • u₃ ∈ P.toRobot.body :=
        fun τ hτ => by
          rw [P.toRobot_body]
          exact ⟨P.verts m + (τ * s_dir) • u₂, hseg2 τ hτ, by rw [embedXZ_add, embedXZ_smul]⟩
      rcases hs_dir with rfl | rfl
      · -- `s_dir = 1`: `Ψ pt = Ψ pt' - (pt 1 - pt' 1) • u₃`, so `pt` is on LOWER envelope.
        left; refine ⟨hmem, fun s hs' hx => ?_⟩
        by_contra hlt; push Not at hlt
        rcases hS_mem m s hs' with ⟨T', hT', _, _, hopen⟩
        let pt' : Point2 := mkPoint2 (pt 0) (s.eval (pt 0))
        have hpt'_open : pt' ∈ s.openSet := ⟨by simpa [pt'] using hx, by simp [pt']⟩
        have hpt'_J : pt' ∈ Jof m T' := hopen ▸ hpt'_open
        have hpt'1 : pt' 1 = s.eval (pt 0) := mkPoint2_one _ _
        have hτ : pt 1 - pt' 1 ∈ Ioo 0 d :=
          ⟨by rw [hpt'1]; exact sub_pos.mpr hlt, by linarith [hptI.2, hpt'_J.2.2.1.1]⟩
        have hnf := not_free_of_vertex_slide_segment hT' hpt'_J.2.2.2 hu3_ne (hT_u3_ne T' hT')
          (Or.inl rfl) hseg3 hτ
        have heq : Ψ pt' - ((pt 1 - pt' 1) * 1) • u₃ = Ψ pt := by
          dsimp only [Ψ, pt']; simp only [mkPoint2_zero, mkPoint2_one, mul_one]; module
        exact hnf (heq.symm ▸ hfree)
      · -- `s_dir = -1`: `Ψ pt = Ψ pt' - ((pt' 1 - pt 1) * (-1)) • u₃`, so UPPER envelope.
        right; refine ⟨hmem, fun s hs' hx => ?_⟩
        by_contra hlt; push Not at hlt
        rcases hS_mem m s hs' with ⟨T', hT', _, _, hopen⟩
        let pt' : Point2 := mkPoint2 (pt 0) (s.eval (pt 0))
        have hpt'_open : pt' ∈ s.openSet := ⟨by simpa [pt'] using hx, by simp [pt']⟩
        have hpt'_J : pt' ∈ Jof m T' := hopen ▸ hpt'_open
        have hpt'1 : pt' 1 = s.eval (pt 0) := mkPoint2_one _ _
        have hτ : pt' 1 - pt 1 ∈ Ioo 0 d :=
          ⟨by rw [hpt'1]; exact sub_pos.mpr hlt, by linarith [hpt'_J.2.2.1.2, hptI.1]⟩
        have hnf := not_free_of_vertex_slide_segment hT' hpt'_J.2.2.2 hu3_ne (hT_u3_ne T' hT')
          (Or.inr rfl) hseg3 hτ
        have heq : Ψ pt' - ((pt' 1 - pt 1) * (-1)) • u₃ = Ψ pt := by
          dsimp only [Ψ, pt']; simp only [mkPoint2_zero, mkPoint2_one]; module
        exact hnf (heq.symm ▸ hfree)
    rcases hseg_a with ⟨s₁, hs₁, hp₁⟩
    rcases hseg_b with ⟨s₂, hs₂, hp₂⟩
    exact ⟨⟨s₁, hs₁, s₂, hs₂, hp₁, hp₂⟩,
      hon_env a ⟨s₁, hs₁, hp₁⟩, hon_env b ⟨s₂, hs₂, hp₂⟩⟩
  have hEfin := finite_openEnvelopeIntersections_of_subsingleton hno
  have hEcard := card_openEnvelopeIntersections_two_nonintersecting (hS_disj a) (hS_disj b) hno
  rw [← Finset.coe_union, Set.ncard_coe_finset] at hEcard
  refine ⟨(hEfin.image Ψ).subset hS_sub, ?_⟩
  have h1 := (Set.ncard_le_ncard hS_sub (hEfin.image Ψ)).trans (Set.ncard_image_le hEfin)
  have h2 : (S_of a ∪ S_of b).card ≤ 2 * scene.faceCount := by
    have := Finset.card_union_le (S_of a) (S_of b)
    have ha := hS_card a; have hb := hS_card b; omega
  omega

/-- Strip bound for `(edge i, vertex a, non-parallel edge k)` placements (`k ≠ i`, `k ≠ oppIdx i`)
in the parametric plane of `O₁ = (robotEdge i, eC₁)` via **Lemma 6**
(`≤ 24 * scene.faceCount + 10 * scene.edgeCount`). -/
theorem card_edge_vertex_nonpar_edge_strip_le (P : FullyParallelPolygon)
    {scene : ObstacleScene} (hgp : InGeneralPosition P.toRobot scene)
    (i : Fin (2 * P.halfSides)) (eC₁ : ObstacleEdge) (heC₁ : eC₁ ∈ scene.allEdges)
    (a k : Fin (2 * P.halfSides)) (hki : k ≠ i) (hkopp : k ≠ P.oppIdx i) (tLo : ℝ) :
    let u₂ : Point2 := (P.edgeLen i)⁻¹ • P.edgeVec i
    let u₃ : Point3 := embedXZ u₂
    let d : ℝ := P.minOppEdgeLen i
    let Ψ : Point2 → Point3 := fun pt =>
      (eC₁.a + pt 0 • eC₁.dir) - ((P.robotEdge i).a + pt 1 • u₃)
    let S : Set Point3 :=
      {v | IsFreePlacement P.toRobot.body scene v ∧
        (∃ pt : Point2, pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo 0 (P.edgeLen i) ∧
          pt 1 ∈ Ioo tLo (tLo + d) ∧ Ψ pt = v) ∧
        (∃ T₂ ∈ scene.allFaces, embedXZ (P.verts a) + v ∈ T₂.relint) ∧
        (∃ eC₃ ∈ scene.allEdges,
          (((· + v) '' (P.robotEdge k).openSet) ∩ eC₃.openSet).Nonempty)}
    S.Finite ∧ S.ncard ≤ 24 * scene.faceCount + 10 * scene.edgeCount := by
  classical
  intro u₂ u₃ d Ψ S
  have hlen_pos : 0 < P.edgeLen i := P.edgeLen_pos i
  have hd_pos : 0 < d := P.minOppEdgeLen_pos i
  have hu2_norm : ‖u₂‖ = 1 := by
    dsimp only [u₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlen_pos)]
    exact inv_mul_cancel₀ hlen_pos.ne'
  have hu3_norm : ‖u₃‖ = 1 := by rw [norm_embedXZ, hu2_norm]
  have hu3_ne : u₃ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu3_norm]; norm_num)
  have he1_u3 : (P.robotEdge i).dir = P.edgeLen i • u₃ := by
    dsimp only [u₃, u₂]
    rw [P.robotEdge_dir i, embedXZ_smul, smul_smul, mul_inv_cancel₀ hlen_pos.ne', one_smul]
  have hcr_ne : cross3 eC₁.dir u₃ ≠ 0 := by
    have h := hgp.edge_not_parallel_robotEdge eC₁ heC₁ (P.robotEdge i)
      ((P.mem_toRobot_edges _).mpr ⟨i, rfl⟩)
    rw [he1_u3, cross3_smul_r] at h
    intro h0; rw [h0, smul_zero] at h; exact h rfl
  have hΨ_inj : Function.Injective Ψ := edgeParam_injective hcr_ne
  have hFmem : P.robotFace ∈ P.toRobot.faces := by
    rw [P.toRobot_faces]; exact Finset.mem_singleton_self _
  have hT_u3_ne : ∀ T ∈ scene.allFaces, inner ℝ T.normal u₃ ≠ 0 := fun T hT => by
    have htr := hgp.face_not_parallel_robotEdge T hT (P.robotEdge i)
      ((P.mem_toRobot_edges _).mpr ⟨i, rfl⟩)
    rw [he1_u3, inner_smul_right] at htr
    exact (mul_ne_zero_iff.mp htr).2
  -- Key nonverticality for edge-edge contact `(robotEdge k, eC₃)` in the `Ψ`-plane:
  have hdet_ek_u3_ne : det2 (P.edgeVec k) u₂ ≠ 0 := by
    intro h0
    have hpar : AreParallel3 (P.robotEdge i).dir (P.robotEdge k).dir := by
      rw [P.robotEdge_dir i, P.robotEdge_dir k]
      have hdetik : det2 (P.edgeVec i) (P.edgeVec k) = 0 := by
        have : det2 (P.edgeVec k) u₂ = -(P.edgeLen i)⁻¹ * det2 (P.edgeVec i) (P.edgeVec k) := by
          dsimp only [u₂]; simp only [det2_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this] at h0
        exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (inv_ne_zero hlen_pos.ne'))
      apply point3_ext
      · simp
      · simp only [cross3_one, embedXZ_apply_zero,         embedXZ_apply_two, PiLp.zero_apply]
        simp only [det2_eq_coords] at hdetik; linarith
      · simp
    rcases (P.robotEdge_parallel_iff i k).mp hpar with rfl | rfl
    · exact hki rfl
    · exact hkopp rfl
  have hE3_u3_ne : ∀ eC₃ ∈ scene.allEdges,
      inner ℝ (cross3 eC₃.dir (P.robotEdge k).dir) u₃ ≠ 0 := fun eC₃ heC₃ => by
    have htr := hgp.edge_not_parallel_robotFace eC₃ heC₃ P.robotFace hFmem
    rw [P.robotFace_normal, inner_point3] at htr
    have heC1_ne : eC₃.dir 1 ≠ 0 := by simpa  using htr
    have hcalc : inner ℝ (cross3 eC₃.dir (P.robotEdge k).dir) u₃ =
        -(det2 (P.edgeVec k) u₂) * eC₃.dir 1 := by
      rw [P.robotEdge_dir k]
      simp only [cross3_zero, cross3_one, cross3_two, inner_point3, det2_eq_coords, u₃,
        embedXZ_apply_zero, embedXZ_apply_one, embedXZ_apply_two
        ]
      ring
    rw [hcalc]
    exact mul_ne_zero (neg_ne_zero.mpr hdet_ek_u3_ne) heC1_ne
  -- Affine identity for `Ψ`:
  have hΨaff : ∀ p₁ p₂ : Point2, ∀ α β : ℝ, α + β = 1 →
      Ψ (α • p₁ + β • p₂) = α • Ψ p₁ + β • Ψ p₂ := fun p₁ p₂ α β hαβ => by
    have h1 := congrArg (· • (eC₁.a - (P.robotEdge i).a)) hαβ
    rw [one_smul, add_smul] at h1
    dsimp only [Ψ]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc (eC₁.a + (α * p₁ 0 + β * p₂ 0) • eC₁.dir) -
          ((P.robotEdge i).a + (α * p₁ 1 + β * p₂ 1) • u₃)
        = (eC₁.a - (P.robotEdge i).a) +
            (α * p₁ 0 + β * p₂ 0) • eC₁.dir - (α * p₁ 1 + β * p₂ 1) • u₃ := by abel
      _ = (α • (eC₁.a - (P.robotEdge i).a) + β • (eC₁.a - (P.robotEdge i).a)) +
            (α * p₁ 0 + β * p₂ 0) • eC₁.dir - (α * p₁ 1 + β * p₂ 1) • u₃ := by rw [h1]
      _ = α • ((eC₁.a + p₁ 0 • eC₁.dir) - ((P.robotEdge i).a + p₁ 1 • u₃)) +
            β • ((eC₁.a + p₂ 0 • eC₁.dir) - ((P.robotEdge i).a + p₂ 1 • u₃)) := by module
  -- Family 1: vertex contacts `(p_a, T₂)` (pairwise open-disjoint).
  let J₁ (T : ObstacleTriangle) : Set Point2 :=
    {pt | pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo 0 (P.edgeLen i) ∧ pt 1 ∈ Ioo tLo (tLo + d) ∧
      embedXZ (P.verts a) + Ψ pt ∈ T.relint}
  let slope1 (T : ObstacleTriangle) : ℝ := inner ℝ T.normal eC₁.dir / inner ℝ T.normal u₃
  let int1 (T : ObstacleTriangle) : ℝ :=
    inner ℝ T.normal (embedXZ (P.verts a) + eC₁.a - (P.robotEdge i).a - T.a) /
      inner ℝ T.normal u₃
  have hJ1_seg : ∀ T ∈ scene.allFaces, (J₁ T).Nonempty →
      ∃ s : NonverticalSegment, s.slope = slope1 T ∧ s.intercept = int1 T ∧
        s.openSet = J₁ T := by
    intro T hT hne
    have hden := hT_u3_ne T hT
    have hline : ∀ pt ∈ J₁ T, pt 1 = slope1 T * pt 0 + int1 T := fun pt hpt => by
      have hpl : inner ℝ T.normal (embedXZ (P.verts a) + Ψ pt - T.a) = 0 :=
        T.toSet_subset_plane (T.relint_subset_toSet hpt.2.2.2)
      have hsub : embedXZ (P.verts a) + Ψ pt - T.a =
          (embedXZ (P.verts a) + eC₁.a - (P.robotEdge i).a - T.a) +
            pt 0 • eC₁.dir - pt 1 • u₃ := by dsimp only [Ψ]; abel
      rw [hsub, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right] at hpl
      dsimp only [slope1, int1]; field_simp [hden]; linarith
    have hcvx : Convex ℝ (J₁ T) := by
      intro p₁ hp₁ p₂ hp₂ α β hα hβ hαβ
      refine ⟨(convex_Ioo 0 1) hp₁.1 hp₂.1 hα hβ hαβ,
        (convex_Ioo 0 (P.edgeLen i)) hp₁.2.1 hp₂.2.1 hα hβ hαβ,
        (convex_Ioo tLo (tLo + d)) hp₁.2.2.1 hp₂.2.2.1 hα hβ hαβ, ?_⟩
      rw [hΨaff p₁ p₂ α β hαβ]
      have hcomb : embedXZ (P.verts a) + (α • Ψ p₁ + β • Ψ p₂) =
          α • (embedXZ (P.verts a) + Ψ p₁) + β • (embedXZ (P.verts a) + Ψ p₂) := by
        have h1 := congrArg (· • embedXZ (P.verts a)) hαβ; rw [one_smul, add_smul] at h1
        calc embedXZ (P.verts a) + (α • Ψ p₁ + β • Ψ p₂)
            = (α • embedXZ (P.verts a) + β • embedXZ (P.verts a)) +
                (α • Ψ p₁ + β • Ψ p₂) := by rw [h1]
          _ = α • (embedXZ (P.verts a) + Ψ p₁) + β • (embedXZ (P.verts a) + Ψ p₂) := by module
      rw [hcomb]; exact convex_triangle_relint T hp₁.2.2.2 hp₂.2.2.2 hα hβ hαβ
    have hbdd : ∃ R : ℝ, ∀ pt ∈ J₁ T, |pt 0| ≤ R :=
      ⟨1, fun pt hpt => abs_le.mpr ⟨by linarith [hpt.1.1], hpt.1.2.le⟩⟩
    have hopen : ∀ pt ∈ J₁ T, ∃ δ > 0, ∀ x : ℝ, |x - pt 0| < δ →
        mkPoint2 x (slope1 T * x + int1 T) ∈ J₁ T := by
      intro pt hpt
      rcases T.relint_open_in_plane hpt.2.2.2 with ⟨ρ, hρ, hopenT⟩
      let K : ℝ := ‖eC₁.dir‖ + |slope1 T| + 1
      have hKpos : 0 < K := by dsimp only [K]; positivity
      have hpt1 : pt 1 = slope1 T * pt 0 + int1 T := hline pt hpt
      let my : ℝ := min (min (pt 1) (P.edgeLen i - pt 1)) (min (pt 1 - tLo) (tLo + d - pt 1))
      have hmy : 0 < my := lt_min (lt_min hpt.2.1.1 (sub_pos.mpr hpt.2.1.2))
        (lt_min (sub_pos.mpr hpt.2.2.1.1) (sub_pos.mpr hpt.2.2.1.2))
      let δ : ℝ := min (min (pt 0) (1 - pt 0)) (min my ρ / K)
      have hδ : 0 < δ :=
        lt_min (lt_min hpt.1.1 (sub_pos.mpr hpt.1.2)) (div_pos (lt_min hmy hρ) hKpos)
      refine ⟨δ, hδ, fun x hx => ?_⟩
      let pt' : Point2 := mkPoint2 x (slope1 T * x + int1 T)
      have hdy : pt' 1 - pt 1 = slope1 T * (x - pt 0) := by
        simp only [pt', mkPoint2_one, hpt1]; ring
      have hx_x : |x - pt 0| < min (pt 0) (1 - pt 0) := lt_of_lt_of_le hx (min_le_left _ _)
      have hx_K : |x - pt 0| * K < min my ρ := by
        have h1 : |x - pt 0| < min my ρ / K := lt_of_lt_of_le hx (min_le_right _ _)
        have h2 := mul_lt_mul_of_pos_right h1 hKpos
        rwa [div_mul_cancel₀ _ hKpos.ne'] at h2
      have hdy_lt : |pt' 1 - pt 1| < my := by
        rw [hdy, abs_mul]
        have h1 : |slope1 T| * |x - pt 0| ≤ |x - pt 0| * K := by
          dsimp only [K]; nlinarith [abs_nonneg (x - pt 0), norm_nonneg eC₁.dir]
        linarith [min_le_left my ρ]
      have hstep : ‖Ψ pt' - Ψ pt‖ < ρ := by
        have hdiff : Ψ pt' - Ψ pt = (x - pt 0) • eC₁.dir - (pt' 1 - pt 1) • u₃ := by
          dsimp only [Ψ, pt']; simp only [mkPoint2_zero]; module
        rw [hdiff]
        calc ‖(x - pt 0) • eC₁.dir - (pt' 1 - pt 1) • u₃‖
            ≤ ‖(x - pt 0) • eC₁.dir‖ + ‖(pt' 1 - pt 1) • u₃‖ := norm_sub_le _ _
          _ = |x - pt 0| * ‖eC₁.dir‖ + |pt' 1 - pt 1| := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu3_norm, mul_one]
          _ ≤ |x - pt 0| * K := by
              rw [hdy, abs_mul]; dsimp only [K]; nlinarith [abs_nonneg (x - pt 0)]
          _ < ρ := lt_of_lt_of_le hx_K (min_le_right my ρ)
      have hxa := abs_lt.mp (lt_of_lt_of_le hx_x (min_le_left _ _))
      have hxb := abs_lt.mp (lt_of_lt_of_le hx_x (min_le_right _ _))
      have hy1 := abs_lt.mp (lt_of_lt_of_le hdy_lt ((min_le_left _ _).trans (min_le_left _ _)))
      have hy2 := abs_lt.mp (lt_of_lt_of_le hdy_lt ((min_le_left _ _).trans (min_le_right _ _)))
      have hy3 := abs_lt.mp (lt_of_lt_of_le hdy_lt ((min_le_right _ _).trans (min_le_left _ _)))
      have hy4 := abs_lt.mp (lt_of_lt_of_le hdy_lt ((min_le_right _ _).trans (min_le_right _ _)))
      refine ⟨⟨by simp only [mkPoint2_zero]; linarith,
          by simp only [mkPoint2_zero]; linarith⟩,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
      apply hopenT
      · change inner ℝ T.normal (embedXZ (P.verts a) + Ψ pt' - T.a) = 0
        have hsub : embedXZ (P.verts a) + Ψ pt' - T.a =
            (embedXZ (P.verts a) + eC₁.a - (P.robotEdge i).a - T.a) +
              x • eC₁.dir - (slope1 T * x + int1 T) • u₃ := by
          dsimp only [Ψ, pt']; simp only [mkPoint2_zero, mkPoint2_one]; abel
        rw [hsub, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right]
        dsimp only [slope1, int1]; field_simp [hden]; ring
      · rw [show embedXZ (P.verts a) + Ψ pt' - (embedXZ (P.verts a) + Ψ pt) = Ψ pt' - Ψ pt by abel]
        exact hstep
    exact exists_nonverticalSegment_of_open_convex_line hne hline hcvx hbdd hopen
  -- Family 2: non-parallel edge contacts `(robotEdge k, eC₃)` (may intersect within S₂).
  let J₂ (eC₃ : ObstacleEdge) : Set Point2 :=
    {pt | pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo 0 (P.edgeLen i) ∧ pt 1 ∈ Ioo tLo (tLo + d) ∧
      (((· + Ψ pt) '' (P.robotEdge k).openSet) ∩ eC₃.openSet).Nonempty}
  let n3 (eC₃ : ObstacleEdge) : Point3 := cross3 eC₃.dir (P.robotEdge k).dir
  let slope2 (eC₃ : ObstacleEdge) : ℝ := inner ℝ (n3 eC₃) eC₁.dir / inner ℝ (n3 eC₃) u₃
  let int2 (eC₃ : ObstacleEdge) : ℝ :=
    inner ℝ (n3 eC₃) ((eC₁.a - (P.robotEdge i).a) - (eC₃.a - (P.robotEdge k).a)) /
      inner ℝ (n3 eC₃) u₃
  have hJ2_seg : ∀ eC₃ ∈ scene.allEdges, (J₂ eC₃).Nonempty →
      ∃ s : NonverticalSegment, s.slope = slope2 eC₃ ∧ s.intercept = int2 eC₃ ∧
        s.openSet = J₂ eC₃ := by
    intro eC₃ heC₃ hne
    have hden : inner ℝ (n3 eC₃) u₃ ≠ 0 := hE3_u3_ne eC₃ heC₃
    let O₃ : GenericContactSpec P.toRobot scene :=
      .edge (P.robotEdge k) ((P.mem_toRobot_edges _).mpr ⟨k, rfl⟩) eC₃ heC₃
    have hO3_props := realizesStrictContact_props hgp O₃
    have hline : ∀ pt ∈ J₂ eC₃, pt 1 = slope2 eC₃ * pt 0 + int2 eC₃ := fun pt hpt => by
      have hpl : inner ℝ (contactNormal O₃) (Ψ pt) = contactOffset O₃ :=
        realizesClosedContact_mem_plane (RealizesStrictContact.toClosed (O := O₃) hpt.2.2.2)
      change inner ℝ (n3 eC₃) (Ψ pt) = inner ℝ (n3 eC₃) (eC₃.a - (P.robotEdge k).a) at hpl
      have hsub : Ψ pt = (eC₁.a - (P.robotEdge i).a) + pt 0 • eC₁.dir - pt 1 • u₃ := by
        dsimp only [Ψ]; abel
      rw [hsub, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right] at hpl
      have hsub2 : inner ℝ (n3 eC₃) ((eC₁.a - (P.robotEdge i).a) - (eC₃.a - (P.robotEdge k).a)) =
          inner ℝ (n3 eC₃) (eC₁.a - (P.robotEdge i).a) -
            inner ℝ (n3 eC₃) (eC₃.a - (P.robotEdge k).a) := inner_sub_right _ _ _
      dsimp only [slope2, int2]; rw [hsub2]; field_simp [hden]; linarith
    have hcvx : Convex ℝ (J₂ eC₃) := by
      intro p₁ hp₁ p₂ hp₂ α β hα hβ hαβ
      refine ⟨(convex_Ioo 0 1) hp₁.1 hp₂.1 hα hβ hαβ,
        (convex_Ioo 0 (P.edgeLen i)) hp₁.2.1 hp₂.2.1 hα hβ hαβ,
        (convex_Ioo tLo (tLo + d)) hp₁.2.2.1 hp₂.2.2.1 hα hβ hαβ, ?_⟩
      rw [hΨaff p₁ p₂ α β hαβ]
      exact hO3_props.1 hp₁.2.2.2 hp₂.2.2.2 hα hβ hαβ
    have hbdd : ∃ R : ℝ, ∀ pt ∈ J₂ eC₃, |pt 0| ≤ R :=
      ⟨1, fun pt hpt => abs_le.mpr ⟨by linarith [hpt.1.1], hpt.1.2.le⟩⟩
    have hopen : ∀ pt ∈ J₂ eC₃, ∃ δ > 0, ∀ x : ℝ, |x - pt 0| < δ →
        mkPoint2 x (slope2 eC₃ * x + int2 eC₃) ∈ J₂ eC₃ := by
      intro pt hpt
      rcases hO3_props.2.2 (Ψ pt) hpt.2.2.2 with ⟨ρ, hρ, hopenO3⟩
      let K : ℝ := ‖eC₁.dir‖ + |slope2 eC₃| + 1
      have hKpos : 0 < K := by dsimp only [K]; positivity
      have hpt1 : pt 1 = slope2 eC₃ * pt 0 + int2 eC₃ := hline pt hpt
      let my : ℝ := min (min (pt 1) (P.edgeLen i - pt 1)) (min (pt 1 - tLo) (tLo + d - pt 1))
      have hmy : 0 < my := lt_min (lt_min hpt.2.1.1 (sub_pos.mpr hpt.2.1.2))
        (lt_min (sub_pos.mpr hpt.2.2.1.1) (sub_pos.mpr hpt.2.2.1.2))
      let δ : ℝ := min (min (pt 0) (1 - pt 0)) (min my ρ / K)
      have hδ : 0 < δ :=
        lt_min (lt_min hpt.1.1 (sub_pos.mpr hpt.1.2)) (div_pos (lt_min hmy hρ) hKpos)
      refine ⟨δ, hδ, fun x hx => ?_⟩
      let pt' : Point2 := mkPoint2 x (slope2 eC₃ * x + int2 eC₃)
      have hdy : pt' 1 - pt 1 = slope2 eC₃ * (x - pt 0) := by
        simp only [pt', mkPoint2_one, hpt1]; ring
      have hx_x : |x - pt 0| < min (pt 0) (1 - pt 0) := lt_of_lt_of_le hx (min_le_left _ _)
      have hx_K : |x - pt 0| * K < min my ρ := by
        have h1 : |x - pt 0| < min my ρ / K := lt_of_lt_of_le hx (min_le_right _ _)
        have h2 := mul_lt_mul_of_pos_right h1 hKpos
        rwa [div_mul_cancel₀ _ hKpos.ne'] at h2
      have hdy_lt : |pt' 1 - pt 1| < my := by
        rw [hdy, abs_mul]
        have h1 : |slope2 eC₃| * |x - pt 0| ≤ |x - pt 0| * K := by
          dsimp only [K]; nlinarith [abs_nonneg (x - pt 0), norm_nonneg eC₁.dir]
        linarith [min_le_left my ρ]
      have hstep : ‖Ψ pt' - Ψ pt‖ < ρ := by
        have hdiff : Ψ pt' - Ψ pt = (x - pt 0) • eC₁.dir - (pt' 1 - pt 1) • u₃ := by
          dsimp only [Ψ, pt']; simp only [mkPoint2_zero]; module
        rw [hdiff]
        calc ‖(x - pt 0) • eC₁.dir - (pt' 1 - pt 1) • u₃‖
            ≤ ‖(x - pt 0) • eC₁.dir‖ + ‖(pt' 1 - pt 1) • u₃‖ := norm_sub_le _ _
          _ = |x - pt 0| * ‖eC₁.dir‖ + |pt' 1 - pt 1| := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu3_norm, mul_one]
          _ ≤ |x - pt 0| * K := by
              rw [hdy, abs_mul]; dsimp only [K]; nlinarith [abs_nonneg (x - pt 0)]
          _ < ρ := lt_of_lt_of_le hx_K (min_le_right my ρ)
      have hxa := abs_lt.mp (lt_of_lt_of_le hx_x (min_le_left _ _))
      have hxb := abs_lt.mp (lt_of_lt_of_le hx_x (min_le_right _ _))
      have hy1 := abs_lt.mp (lt_of_lt_of_le hdy_lt ((min_le_left _ _).trans (min_le_left _ _)))
      have hy2 := abs_lt.mp (lt_of_lt_of_le hdy_lt ((min_le_left _ _).trans (min_le_right _ _)))
      have hy3 := abs_lt.mp (lt_of_lt_of_le hdy_lt ((min_le_right _ _).trans (min_le_left _ _)))
      have hy4 := abs_lt.mp (lt_of_lt_of_le hdy_lt ((min_le_right _ _).trans (min_le_right _ _)))
      refine ⟨⟨by simp only [mkPoint2_zero]; linarith,
          by simp only [mkPoint2_zero]; linarith⟩,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
      apply hopenO3 (Ψ pt') _ hstep
      change inner ℝ (n3 eC₃) (Ψ pt') = inner ℝ (n3 eC₃) (eC₃.a - (P.robotEdge k).a)
      have hsub : Ψ pt' = (eC₁.a - (P.robotEdge i).a) + x • eC₁.dir -
          (slope2 eC₃ * x + int2 eC₃) • u₃ := by
        dsimp only [Ψ, pt']; simp only [mkPoint2_zero, mkPoint2_one]; abel
      rw [hsub, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right]
      have hsub2 : inner ℝ (n3 eC₃) ((eC₁.a - (P.robotEdge i).a) - (eC₃.a - (P.robotEdge k).a)) =
          inner ℝ (n3 eC₃) (eC₁.a - (P.robotEdge i).a) -
            inner ℝ (n3 eC₃) (eC₃.a - (P.robotEdge k).a) := inner_sub_right _ _ _
      dsimp only [slope2, int2]; rw [hsub2]; field_simp [hden]; ring
    exact exists_nonverticalSegment_of_open_convex_line hne hline hcvx hbdd hopen
  -- Build finite segment families `S₁` (faces) and `S₂` (edges):
  have hFfin := scene.finite_allFaces
  have hEfin := scene.finite_allEdges
  let Ffin : Finset ObstacleTriangle := hFfin.toFinset
  let Efin : Finset ObstacleEdge := hEfin.toFinset
  let dummySeg : NonverticalSegment := ⟨0, 1, 0, 0, zero_lt_one⟩
  let toSeg1 (T : ObstacleTriangle) : NonverticalSegment :=
    if h : T ∈ scene.allFaces ∧ (J₁ T).Nonempty then (hJ1_seg T h.1 h.2).choose else dummySeg
  let toSeg2 (eC₃ : ObstacleEdge) : NonverticalSegment :=
    if h : eC₃ ∈ scene.allEdges ∧ (J₂ eC₃).Nonempty then (hJ2_seg eC₃ h.1 h.2).choose else dummySeg
  let S₁ : Finset NonverticalSegment := (Ffin.filter fun T => (J₁ T).Nonempty).image toSeg1
  let S₂ : Finset NonverticalSegment := (Efin.filter fun e => (J₂ e).Nonempty).image toSeg2
  have hS1_card : S₁.card ≤ scene.faceCount := by
    rw [ObstacleScene.faceCount_eq_ncard, Set.ncard_eq_toFinset_card _ hFfin]
    exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hS2_card : S₂.card ≤ scene.edgeCount := by
    rw [ObstacleScene.edgeCount_eq_ncard, Set.ncard_eq_toFinset_card _ hEfin]
    exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hS1_mem : ∀ s ∈ S₁, ∃ T ∈ scene.allFaces,
      s.slope = slope1 T ∧ s.intercept = int1 T ∧ s.openSet = J₁ T := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨T, hTf, rfl⟩
    rcases Finset.mem_filter.mp hTf with ⟨hTF, hJne⟩
    have hT : T ∈ scene.allFaces := hFfin.mem_toFinset.mp hTF
    refine ⟨T, hT, ?_⟩
    simp only [toSeg1, hT, hJne, and_self, ↓reduceDIte]
    exact (hJ1_seg T hT hJne).choose_spec
  have hS2_mem : ∀ s ∈ S₂, ∃ eC₃ ∈ scene.allEdges,
      s.slope = slope2 eC₃ ∧ s.intercept = int2 eC₃ ∧ s.openSet = J₂ eC₃ := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨eC₃, hEf, rfl⟩
    rcases Finset.mem_filter.mp hEf with ⟨hEF, hJne⟩
    have heC₃ : eC₃ ∈ scene.allEdges := hEfin.mem_toFinset.mp hEF
    refine ⟨eC₃, heC₃, ?_⟩
    simp only [toSeg2, heC₃, hJne, and_self, ↓reduceDIte]
    exact (hJ2_seg eC₃ heC₃ hJne).choose_spec
  have hS1_disj : PairwiseOpenDisjointSegs S₁ := by
    intro s₁ hs₁ s₂ hs₂ hne
    rcases hS1_mem s₁ hs₁ with ⟨T₁, hT₁, hsl1, hin1, hO₁⟩
    rcases hS1_mem s₂ hs₂ with ⟨T₂, hT₂, hsl2, hin2, hO₂⟩
    rw [Set.disjoint_left]
    intro pt hp1 hp2
    rw [hO₁] at hp1; rw [hO₂] at hp2
    have hTeq : T₁ = T₂ := by
      by_contra hTne
      exact Set.disjoint_left.mp (scene.allFaces_relint_disjoint hT₁ hT₂ hTne)
        hp1.2.2.2 hp2.2.2.2
    subst hTeq
    have hopen_eq : s₁.openSet = s₂.openSet := hO₁.trans hO₂.symm
    have hsl : s₁.slope = s₂.slope := hsl1.trans hsl2.symm
    have hin : s₁.intercept = s₂.intercept := hin1.trans hin2.symm
    have hIoo : Ioo s₁.xLeft s₁.xRight = Ioo s₂.xLeft s₂.xRight := by
      ext x; constructor <;> intro hx
      · have hmem : mkPoint2 x (s₁.eval x) ∈ s₁.openSet := ⟨by simpa using hx, by simp⟩
        rw [hopen_eq] at hmem; simpa using hmem.1
      · have hmem : mkPoint2 x (s₂.eval x) ∈ s₂.openSet := ⟨by simpa using hx, by simp⟩
        rw [← hopen_eq] at hmem; simpa using hmem.1
    have hLx : s₁.xLeft = s₂.xLeft := by
      have h1 := congrArg sInf hIoo; rwa [csInf_Ioo s₁.hx, csInf_Ioo s₂.hx] at h1
    have hRx : s₁.xRight = s₂.xRight := by
      have h1 := congrArg sSup hIoo; rwa [csSup_Ioo s₁.hx, csSup_Ioo s₂.hx] at h1
    exact hne (NonverticalSegment.ext hLx hRx hsl hin)
  have hno : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (s₁.toSet ∩ s₂.toSet).Subsingleton := by
    intro s₁ hs₁ s₂ hs₂
    apply subsingleton_inter_of_openSet_subsingleton
    rcases hS1_mem s₁ hs₁ with ⟨T₁, hT₁, _, _, hO₁⟩
    rcases hS2_mem s₂ hs₂ with ⟨eC₃, heC₃, _, _, hO₂⟩
    intro p₁ hp₁ p₂ hp₂
    have hp1a : p₁ ∈ J₁ T₁ := hO₁ ▸ hp₁.1
    have hp1b : p₁ ∈ J₂ eC₃ := hO₂ ▸ hp₁.2
    have hp2a : p₂ ∈ J₁ T₁ := hO₁ ▸ hp₂.1
    have hp2b : p₂ ∈ J₂ eC₃ := hO₂ ▸ hp₂.2
    let O₁ : GenericContactSpec P.toRobot scene :=
      .edge (P.robotEdge i) ((P.mem_toRobot_edges _).mpr ⟨i, rfl⟩) eC₁ heC₁
    let O₂ : GenericContactSpec P.toRobot scene :=
      .vertex (embedXZ (P.verts a)) ((P.mem_toRobot_vertices _).mpr ⟨a, rfl⟩) T₁ hT₁
    let O₃ : GenericContactSpec P.toRobot scene :=
      .edge (P.robotEdge k) ((P.mem_toRobot_edges _).mpr ⟨k, rfl⟩) eC₃ heC₃
    have h13 : O₁ ≠ O₃ := by
      intro h; simp only [O₁, O₃, GenericContactSpec.edge.injEq] at h
      have hpar : AreParallel3 (P.robotEdge i).dir (P.robotEdge k).dir := by
        rw [h.1]; apply point3_ext <;>
          simp only [cross3_zero, cross3_one, cross3_two,             PiLp.zero_apply,
            mul_comm, sub_self]
      rcases (P.robotEdge_parallel_iff i k).mp hpar with rfl | rfl
      · exact hki rfl
      · exact hkopp rfl
    have hsub := hgp.three_strict_generic_unique O₁ O₂ O₃ (by simp [O₁, O₂]) h13 (by simp [O₂, O₃])
    have h1 : RealizesStrictContact O₁ (Ψ p₁) ∧ RealizesStrictContact O₂ (Ψ p₁) ∧
        RealizesStrictContact O₃ (Ψ p₁) :=
      ⟨edgeParam_realizes_O1 P i heC₁ hp1a.1 hp1a.2.1, hp1a.2.2.2, hp1b.2.2.2⟩
    have h2 : RealizesStrictContact O₁ (Ψ p₂) ∧ RealizesStrictContact O₂ (Ψ p₂) ∧
        RealizesStrictContact O₃ (Ψ p₂) :=
      ⟨edgeParam_realizes_O1 P i heC₁ hp2a.1 hp2a.2.1, hp2a.2.2.2, hp2b.2.2.2⟩
    exact hΨ_inj (hsub h1 h2)
  -- Show `S ⊆ Ψ '' OpenEnvelopeIntersections S₁ S₂`!
  have hS_sub : S ⊆ Ψ '' OpenEnvelopeIntersections S₁ S₂ := by
    intro v ⟨hfree, ⟨pt, hs, ht, hptI, hveq⟩, ⟨T₂, hT₂, h2⟩, ⟨eC₃, heC₃, h3⟩⟩
    subst hveq
    refine ⟨pt, ?_, rfl⟩
    have hpt1 : pt ∈ J₁ T₂ := ⟨hs, ht, hptI, h2⟩
    have hpt2 : pt ∈ J₂ eC₃ := ⟨hs, ht, hptI, h3⟩
    have hseg1 : ∃ s₁ ∈ S₁, pt ∈ s₁.toSet := by
      refine ⟨toSeg1 T₂, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨hFfin.mem_toFinset.mpr hT₂, ⟨pt, hpt1⟩⟩), ?_⟩
      have hne1 : (J₁ T₂).Nonempty := ⟨pt, hpt1⟩
      simp only [toSeg1, hT₂, hne1, and_self, ↓reduceDIte]
      exact NonverticalSegment.openSet_subset_toSet _
        ((hJ1_seg T₂ hT₂ hne1).choose_spec.2.2.symm ▸ hpt1)
    have hseg2 : ∃ s₂ ∈ S₂, pt ∈ s₂.toSet := by
      refine ⟨toSeg2 eC₃, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨hEfin.mem_toFinset.mpr heC₃, ⟨pt, hpt2⟩⟩), ?_⟩
      have hne2 : (J₂ eC₃).Nonempty := ⟨pt, hpt2⟩
      simp only [toSeg2, heC₃, hne2, and_self, ↓reduceDIte]
      exact NonverticalSegment.openSet_subset_toSet _
        ((hJ2_seg eC₃ heC₃ hne2).choose_spec.2.2.symm ▸ hpt2)
    have hon1 : OnOpenEnvelope S₁ pt := by
      rcases P.vertex_slice_segment i a with ⟨s_dir, hs_dir, hseg_a⟩
      have hseg3 : ∀ τ ∈ Icc 0 d, embedXZ (P.verts a) + (τ * s_dir) • u₃ ∈ P.toRobot.body :=
        fun τ hτ => by
          rw [P.toRobot_body]
          exact ⟨P.verts a + (τ * s_dir) • u₂, hseg_a τ hτ, by rw [embedXZ_add, embedXZ_smul]⟩
      rcases hs_dir with rfl | rfl
      · left; refine ⟨hseg1, fun s hs' hx => ?_⟩
        by_contra hlt; push Not at hlt
        rcases hS1_mem s hs' with ⟨T', hT', _, _, hopen⟩
        let pt' : Point2 := mkPoint2 (pt 0) (s.eval (pt 0))
        have hpt'_open : pt' ∈ s.openSet := ⟨by simpa [pt'] using hx, by simp [pt']⟩
        have hpt'_J : pt' ∈ J₁ T' := hopen ▸ hpt'_open
        have hpt'1 : pt' 1 = s.eval (pt 0) := mkPoint2_one _ _
        have hτ : pt 1 - pt' 1 ∈ Ioo 0 d :=
          ⟨by rw [hpt'1]; exact sub_pos.mpr hlt, by linarith [hptI.2, hpt'_J.2.2.1.1]⟩
        have hnf := not_free_of_vertex_slide_segment hT' hpt'_J.2.2.2 hu3_ne (hT_u3_ne T' hT')
          (Or.inl rfl) hseg3 hτ
        have heq : Ψ pt' - ((pt 1 - pt' 1) * 1) • u₃ = Ψ pt := by
          dsimp only [Ψ, pt']; simp only [mkPoint2_zero, mkPoint2_one, mul_one]; module
        exact hnf (heq.symm ▸ hfree)
      · right; refine ⟨hseg1, fun s hs' hx => ?_⟩
        by_contra hlt; push Not at hlt
        rcases hS1_mem s hs' with ⟨T', hT', _, _, hopen⟩
        let pt' : Point2 := mkPoint2 (pt 0) (s.eval (pt 0))
        have hpt'_open : pt' ∈ s.openSet := ⟨by simpa [pt'] using hx, by simp [pt']⟩
        have hpt'_J : pt' ∈ J₁ T' := hopen ▸ hpt'_open
        have hpt'1 : pt' 1 = s.eval (pt 0) := mkPoint2_one _ _
        have hτ : pt' 1 - pt 1 ∈ Ioo 0 d :=
          ⟨by rw [hpt'1]; exact sub_pos.mpr hlt, by linarith [hpt'_J.2.2.1.2, hptI.1]⟩
        have hnf := not_free_of_vertex_slide_segment hT' hpt'_J.2.2.2 hu3_ne (hT_u3_ne T' hT')
          (Or.inr rfl) hseg3 hτ
        have heq : Ψ pt' - ((pt' 1 - pt 1) * (-1)) • u₃ = Ψ pt := by
          dsimp only [Ψ, pt']; simp only [mkPoint2_zero, mkPoint2_one]; module
        exact hnf (heq.symm ▸ hfree)
    have hon2 : OnOpenEnvelope S₂ pt := by
      rcases P.edge_slice_push i k hki hkopp with ⟨s_dir, hs_dir, hpush⟩
      rcases hs_dir with rfl | rfl
      · left; refine ⟨hseg2, fun s hs' hx => ?_⟩
        by_contra hlt; push Not at hlt
        rcases hS2_mem s hs' with ⟨eC', heC', _, _, hopen⟩
        let pt' : Point2 := mkPoint2 (pt 0) (s.eval (pt 0))
        have hpt'_open : pt' ∈ s.openSet := ⟨by simpa [pt'] using hx, by simp [pt']⟩
        have hpt'_J : pt' ∈ J₂ eC' := hopen ▸ hpt'_open
        have hpt'1 : pt' 1 = s.eval (pt 0) := mkPoint2_one _ _
        have hτ : pt 1 - pt' 1 ∈ Ioo 0 d :=
          ⟨by rw [hpt'1]; exact sub_pos.mpr hlt, by linarith [hptI.2, hpt'_J.2.2.1.1]⟩
        rcases hpt'_J.2.2.2 with ⟨c₀, ⟨b₀, hb₀, hbv⟩, hc₀⟩
        rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image] at hb₀
        rcases hb₀ with ⟨θ, hθ, hb₀_eq⟩
        let r : Point2 := (1 - θ) • P.verts k + θ • P.verts (P.nextIdx k)
        have hr_open : r ∈ openSegment ℝ (P.verts k) (P.verts (P.nextIdx k)) := by
          rw [openSegment_eq_image]; exact ⟨θ, hθ, rfl⟩
        have hb₀_emb : b₀ = embedXZ r := by
          rw [← hb₀_eq]; dsimp only [r]
          rw [FullyParallelPolygon.robotEdge_a, FullyParallelPolygon.robotEdge_b,
            embedXZ_add, embedXZ_smul, embedXZ_smul]
        have hb'_rel : b₀ + ((pt 1 - pt' 1) * 1) • u₃ ∈ P.robotFace.relint := by
          rw [P.robotFace_relint, hb₀_emb, ← embedXZ_smul, ← embedXZ_add]
          exact ⟨r + ((pt 1 - pt' 1) * 1) • u₂, hpush r hr_open _ hτ, rfl⟩
        have htr : inner ℝ P.robotFace.normal eC'.dir ≠ 0 :=
          hgp.edge_not_parallel_robotFace eC' heC' P.robotFace hFmem
        have hsum : (b₀ + ((pt 1 - pt' 1) * 1) • u₃) + Ψ pt = c₀ := by
          have hbv' : b₀ + Ψ pt' = c₀ := hbv
          have heq : Ψ pt = Ψ pt' - ((pt 1 - pt' 1) * 1) • u₃ := by
            dsimp only [Ψ, pt']; simp only [mkPoint2_zero, mkPoint2_one, mul_one]; module
          rw [heq, ← hbv']; abel
        exact not_free_of_faceRelint_hits_edge hFmem hb'_rel heC' hc₀ hsum htr hfree
      · right; refine ⟨hseg2, fun s hs' hx => ?_⟩
        by_contra hlt; push Not at hlt
        rcases hS2_mem s hs' with ⟨eC', heC', _, _, hopen⟩
        let pt' : Point2 := mkPoint2 (pt 0) (s.eval (pt 0))
        have hpt'_open : pt' ∈ s.openSet := ⟨by simpa [pt'] using hx, by simp [pt']⟩
        have hpt'_J : pt' ∈ J₂ eC' := hopen ▸ hpt'_open
        have hpt'1 : pt' 1 = s.eval (pt 0) := mkPoint2_one _ _
        have hτ : pt' 1 - pt 1 ∈ Ioo 0 d :=
          ⟨by rw [hpt'1]; exact sub_pos.mpr hlt, by linarith [hpt'_J.2.2.1.2, hptI.1]⟩
        rcases hpt'_J.2.2.2 with ⟨c₀, ⟨b₀, hb₀, hbv⟩, hc₀⟩
        rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image] at hb₀
        rcases hb₀ with ⟨θ, hθ, hb₀_eq⟩
        let r : Point2 := (1 - θ) • P.verts k + θ • P.verts (P.nextIdx k)
        have hr_open : r ∈ openSegment ℝ (P.verts k) (P.verts (P.nextIdx k)) := by
          rw [openSegment_eq_image]; exact ⟨θ, hθ, rfl⟩
        have hb₀_emb : b₀ = embedXZ r := by
          rw [← hb₀_eq]; dsimp only [r]
          rw [FullyParallelPolygon.robotEdge_a, FullyParallelPolygon.robotEdge_b,
            embedXZ_add, embedXZ_smul, embedXZ_smul]
        have hb'_rel : b₀ + ((pt' 1 - pt 1) * (-1)) • u₃ ∈ P.robotFace.relint := by
          rw [P.robotFace_relint, hb₀_emb, ← embedXZ_smul, ← embedXZ_add]
          exact ⟨r + ((pt' 1 - pt 1) * (-1)) • u₂, hpush r hr_open _ hτ, rfl⟩
        have htr : inner ℝ P.robotFace.normal eC'.dir ≠ 0 :=
          hgp.edge_not_parallel_robotFace eC' heC' P.robotFace hFmem
        have hsum : (b₀ + ((pt' 1 - pt 1) * (-1)) • u₃) + Ψ pt = c₀ := by
          have hbv' : b₀ + Ψ pt' = c₀ := hbv
          have heq : Ψ pt = Ψ pt' - ((pt' 1 - pt 1) * (-1)) • u₃ := by
            dsimp only [Ψ, pt']; simp only [mkPoint2_zero, mkPoint2_one]; module
          rw [heq, ← hbv']; abel
        exact not_free_of_faceRelint_hits_edge hFmem hb'_rel heC' hc₀ hsum htr hfree
    rcases hseg1 with ⟨s₁, hs₁, hp₁⟩
    rcases hseg2 with ⟨s₂, hs₂, hp₂⟩
    exact ⟨⟨s₁, hs₁, s₂, hs₂, hp₁, hp₂⟩, hon1, hon2⟩
  have hEfin_int := finite_openEnvelopeIntersections_of_subsingleton hno
  have hEcard := card_openEnvelopeIntersections_one_nonintersecting hS1_disj hno
  refine ⟨(hEfin_int.image Ψ).subset hS_sub, ?_⟩
  have h1 := (Set.ncard_le_ncard hS_sub (hEfin_int.image Ψ)).trans (Set.ncard_image_le hEfin_int)
  omega


end

end Papers.arxiv_2510_22386
